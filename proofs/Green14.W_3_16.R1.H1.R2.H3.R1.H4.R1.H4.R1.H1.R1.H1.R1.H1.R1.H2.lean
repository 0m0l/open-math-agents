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

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000010000040004000000000000000000000000001, 0x104b0018410000000000000000000000000) :=
(br 121
(br 88
(br 134
(br 102
(k 9 16 0x1167387389716e33c23cb54dc2ec4b8b315e978629de183494106ae9512d4284d30eb3142ec4b8af16eaba3e1ce246678b995e2ec15e54ab624a5444955915916d2bd1514a778b694320c302b28b2aa22a23a84c9175b45b4b547c890a125e928b51314cc2e5172bc2b2578932dc19e3c91e28e11e594f711727c45c9711725e27c619ce26639ccf50c27c5b8cf12e43c9f96616a5442d4629ce2c69283094a9b8308578f26589895124a24a2285789f8af4549bab22da5647514a779360f22fe7b8a993e3bc2cc4f9722e62b28b8a39172e4418a99ee1eebf95e1de4dca3026d531de2e4af11e738878b91514dc54cef10f1724d85c89b09b42ce70c524c22c478779ce4dc43caf5fc43c2bc459de518458932cc1726995747cb7034d252ca9d84daae18a7387396a27e11e9da2a0c524a4d91f2bc23e5788f294cf53c2bcb284791f06d0f209e5047d0ea0ae5a95ea385793e27e3bc679330c143c9714711e1022f8a895d15e52ca0a4a1d422c3094a2bab288f92e14323e5a96524a4f9ee18a24a5744f2a2116b6845aae50415c22c4498a25c518449322bcb504998a2c62e84c87912622aca2ca1f47539ce30b70b34bc28d4f16d0b75951f14f1ce4bc8f89e29e18645d6d1334c4a08c7aca578b896d32a57454c5096a11634c5798a49412ec7aca0a62ba314b72e44dca327d2b)
(br 117
(k 8 13 0x9e17c17ca11961124dc93284a71534b54f0d31964f89745c4b45cd1751c2ccad89f04f4dc95a7e0b69652b223d2d12e9b97e09b1968b8c326225c5388b92b51c45ca3a9e5785282a56532c294a38cb2fc29c4789715e2fcb514f0c12bc4f88f0af2fce51170af4ac5fa2a7b83c87d1125a9652fc13e2fd651d4bf16a5044ad4f27629e919174545c848cbf2ec22c14ea789e2b222c8b91e08f13ca91172565785a97e6282dc53a5628e5f986738698464cb0af2944baca14a619850a71951d4bf0511021263e85fa4617ea386908956420ca52d414c57519027916738259521525f85c95e28cc506194a14a5f8618d308f2fc448d22ca28ea8852869574b93951f)
(k 9 17 0x9fa4a2dc4f83088d43c314cf32c498ae8c539c12e73834c930eace86d8a932c53d810cb1ce3483e9428a895849a1e4cce504589728411e45ae62a426e2fc67a662dc5c4f72ba2a24fc5fa4a29ccb29428c0ba5385396e16e29c831de6983088d32c4b84bc9f2ec4bc4cd1908311923c690b5146718349121a65388c99667a7614e14633d6d0b54e4ca877a66266b28ada4a0b73bc9f8e70f74acab92f50458cbc94129a4fc43d25091a4aa88454ef0fa39456d250d31634eca74cd311250a191f2d412e5a9c6272928cb1de9d9795648b821e7bac62e2ab9411335343943953114a14e698cf1312fd890bb17d4c52f13f56438c5f83155724a2b28a8b74c42ed1f02da5e47cf711545d730bb0db294b78ac8ea1b65a8a908b2a25b4ad92b2b222eb793b314564989ca2825449da2aa388a8d309dab26284d9172461ecbf12536cef53caf0ac93a16519e3683686a0971e4468811762285f8fa2ca4ea4a13a1765f94a13a0c4229512da5f4b28b71b44f95e1a4508598af4ed1505b95e2842bc918b72744688f883294284ef10204b95e2842bc5094e45c6d45429c5f84489d2bc29d1f394d30790da23e276679171de698369471161127795e11606922cb709334c4e4af394c52e439c28c5d83695e11947c8b51cb58478af14e5287789697e32c26d5b0af17ea193f2161635cd1f0349368782bc8b11f25c2bcbb1ca71897947465592562e60974fcaf14705dac69793f0e54ace70a393a65a6221e47c978b31de2322dca38af14c2ec5b91f28e718738b74ac29c4b8b711f4aca54ecc3)))
(br 139
(br 122
(k 9 19 0x1246d97636450c49c8f1661f422c8d32c2ccb911f1de13a196458fa1160d24c91e0cb22c830cd0ce0fa5d96617614a618bf0bf186778b50973343bc22c7d2bc4503e86a1d615e5daa64f84e8990fa6dae208332c32c30cab2d447c5648f25c25c6589f1424e825d5907332cd90c30b520cb70c09b25c86188d85707927c93b164cc15c9992e6684785c4cd2dc538b513a6d90219a2320f28091e0fa2ecef0479b63886d8958ef11e5b91219a494a193620c53819cbb2cc1f42bd4f0d62cc5b451d4f2864dc8f08139c49c23c8d29c24e2b8831d64fc49d3315e4f99612e2362465a53f1155642ed45494bf2a430c22c57a8618635824c711362243597627e4b430d4d2ca5151f14336c2960b952d4309f55c8d92e28604f1c48f2ec4fd1f1521062a4af2fce50b6ab60af67436c4fc8b5a55915e56c918668bf61cb1ada0975659916960422d7130aa18a98db4dc1635b5432b6a082fc710af2852d1570abad22dab595654c16e5f8a71de2bd5b02915317e388a10a156d714f521)
(br 147
(k 7 12 0x28a15a1b2a7b220c553d850e7165286578548478a92ca1825155d53ccb1668086095e23c738bb166a18b714e17623c29cd909b39c22c26cdb2bd4f1431822cc6146098a08f53ca186c94ea2857956658528a19b20b9ab25798a2ccef4f4314a086d8564e72cc5784b4c529c3145491ea785289991e0a7a96a29662bc23c2054f15e629961b205f36461a8a7786c8459962bc2ec8f50d19)
(br 117
(k 8 16 0x25a29c112628db16e2ec8f16d09729c599422b253c9f9960db15e478a10af1ce29d4f0a104191e409960b55bc26c21c204b732d3f05b0ce16e2f8d30b523c2dccb53c4e4b794b29c2ad2f0a7a725798a16e314538972cd3d09f0a52cc39cc50b34bc1669789193e508a78c532c30c3e8cb15725e6295e958658b312323c5a4af0b929c46817caf14e23c5d9ca14e29c811262744dc9756426e5394a51c3044bad61161a653a4624612e0c54e48b5ccaf4f42cc73ab62ae1061667897329456ca7b1e48c25d474ac0a72948118a18a368a905da9e7285d8cb11e25c53a8a44a3e06591e2bc3e94a0d61962a48f2d423cad83ea9ea28918788cb14e23c41902294574ab9451e2458608da2a51f0c117614a659660f20b7204c10b923e45847a963c4548af31519)
(k 9 16 0x9297625c6d8878a91164984f8ef12e6c82b4388890d629c5fa3e23e7785f89350cd30d90e61a620c4791613e23c5f93a17e6d820c9f21e5486990f2ec4653332c2a44f48b3142941148f8c29b69e850c50a7a3691508f2a422cc516e2fc5d94a3bc2dca90da11e26c8f88b0ef2ecadab222a2fc9585d9a6b585f8b49de1425d8d351d5305088b1252a5710da152ad92f2343146449295218a9c89c91e12317e479767295e1ca2ec4e862862a8647caf14312547c3bc5798a69820ca536434cad34d5d1663151f1ce191204d913a059b22302a19b2c28918e71b4594a182f8b714e2fd1f1ce13d2b46452b36434cc53954505746d47c5988f86d15e2fd8103388a6c847cd320414329c439a62dc5f88f3942bc5f8b32ec067102539a617327ac095e6288a8a18c56140f26c8a28d922c579cac8a9e23e9097207929c47c9717e2bc7785fc56cbf8a9a3e9e901514778a291f49447d2b1192b6b996e2c64ac6588f9161814f4579ca5b477a8e13d15d28615d55d3d47c50ccb22c4fc12e8c8bb47c5389ea86408ab89713d43cb30459964d85d95b2322328f8a5136778578ef1665fab261847c225255cc314929724044fc608d315e24a3157111f15e3a8ae8da2253d0738cb15240459ab615a12e9ea861b2176739de1de36430ce70d92cc22ccb4ac57434c7ba562ba9ea3e15244a8a1ce2cc23c9299147c28e578e726c2bc80ab616e13e8f8e74dd6313f09f91627e9b92b27c4ad330ef46c2a647c9f12632cd302f8b3196959ee2562241168f8ef2b436c6191e0a12049b0812cc970909de47c23cb8a7a2e2958a995257ada16627c11e658b9a3e1ee23cb309f15b604a1202ae8478b92021f48f8478b9204204b30da5b84d84f99611a7b8314cb21c32ce71de1de4f48088091e5b827c7917659ae216d2e20bab28da0a5136b89de47c314cb09e9232d24591e5784048f16926c6d82348f0c5224cb08f2cca953ccd))))
(br 138
(k 9 17 0x4bc879572d62b2938f708da4a2a4ad96e24624ab8862892ae249c5093153c67433d4153d3332c5fa620fa62832d4f1362fc28e48cbf3d5252a44c4514a8959615430928d31524d82bd312fc6d04d8bf1ea30c9729e50c26c2dd250f553ca18ce141136989ee59a7e05ba9e4d89f8e70c6a62172335250cf3d54f05c53f4c48ca822b661966020cf54fccf50c5390209b0fa988618ad1d62463dc9b12f464ad8bf1310d92e475a9e59827e24c9b11a98873a3254aba0931652a433457ae25742bc6d0cd204f704e9d60ab4bca91332bce70a91262bcbf0609ee2e42a67b85aaae6682cccd172a582dceb1725f834c5f86a9f8408af4bc9f4ac0e74bd2b0cd1413d49f0bf1ea5484bc9f8f74ac5396656d210f515e25e5f87b8939964cc1b45495d2fd31058d473d49d88782bc66a1eb9996928908978af33c2fd3f13b1734c4f70cb12115e204f549d430659ee15e538498af27c5b8668af1ea9f85797e959b612e55c6989893329e668870d30973340faa7a62262939421421335b49299a49c274c31a451ca18a1a664fd3321e4fc8d8a118aa7863d4f2d29585494149c29c1e446ca95c531046ca7266504a913a13a5c49f55c2fc50ca0a6631433498a4a1724c866942262284c30b91511147d1b44cca0a42578a286280ae3e99a4da9e19a21e4da621364c49996d49c4c4c303ea6224e4cca398653d190b4a9e46c334974ace70af066a6209f1f4af5c45042cd315740af1f4469760692bccd2a428649495b222845051920408134d3315e5c9b212e1332746c84b9333348114f49c5c51b04e99e2fc188d919c236b895e11b114bb0a32b62b299a420cd234ac88d96e12346c9997e274a93d4ef)
(br 133
(k 9 17 0xc504f98ab5821d6b3d45ad2512523e43c9e82e99e2fc49d4f14f3d5591ee04f494a08c512547c106408a93d4b7020cd91eac392517e21ead94a224cd0fa3ac5c81f5450cd47c5ca9e14b564bea8628629e998498da2dd310cd4dc26c05d33c47cb722c6984dccf1cccd17262866838c8b0bf2d4f115d0a122c83266528ad9010bf53c17e738873149b8ad9372d45f5430cd47c21ca5075a6e286718668a547c50c32d4f515572a42fc5049f067ae24c854a660cf4cc8104097133c548c322cf508b0cd3ac39c6709b116264c1033902174a915b186528404eb0a50e73ad1f0c34f433455c6743c43c47c719ce45873a8629e7ba8a1723346192e171264264a91027a9669f88f8618669ce2a53f11f29c4cc5f53f0f129453c4cd912dc9f053c5749f2dc5499a9b92f0b515d4945c8334b314e1f452a8a1962953b15d29e294b88a94c4f705c9ee5fa5617e27e4bd430b525ead8ae94d0f127a52861a5a8f873820ca54ed2b48423c4bc9386193f23cad9c60b924e3ad8b13323d370a289f88b3d46199ea182949391e4ec4d8d91822ec69a9e2869586c86789916e7a839c9926c39ceb0832e443c5b9860833d4a51265985bcb714d27a5145c90e2d62dc5d9ea2d6758b58b530c3ac348ba1a649822cae9062ba5a8a72951f0ac8890e726d3727628a4ece312f24c2969e927276a789da4a1cea1873a562de49c75a3e24e3aca9314e5)
(br 135
(k 9 16 0x49c2654511f27a61852a9e1e29b86184b99a10e528c196e9285486696e16e5188131453cb28a517951453cb518619a9b822c53c2a48b20d4515e0a922cc5186988629454f45293e4945c45c4b33345c48b09b1866082fd251864b84b8cd1b44c48f9252045a853d1f0cb19e314aba621962241f4928c54c4cd10e1964d898a6e5489e23e4dc659a69f8274cb24e26e152988933140cb2ba3e88b1a698a8a1964ec4b92727a15d4ed37040a9e28a998458a31a6ae85348b38c7d28aae8938f753ccb15d4eca94c412e5096a04dca932c5fa6253c4ba4a528a28575311f44c8b506584f0a91ec8f15327c4ba4a0ea4942dcb54f4cd0cb1c61c626d31053ca91ec8f07d2fcaf36c0b32e4d927626e145574b31632bac585f8c153d3d0619664dc4f52715e53d7913d166ad89d85188b2e4618af31430c25caf49416634cb917e15d1726c83c9ce5389e8a7a4a578294549593649285794e152184930a739c9b0e30d911c5f986988a35745748b15b5449e94513a17e4b94d08b1725ad2704594f20c5a94a14a9d8458b5ac64c49393b30c22c9395b27657a3e72822cd915e30c5acbc95b26630c5acb8a6219a39d4f5144cc4584591f29461a9a0a75141b4528af30d3d0529861726c8bf09893d514cd05d9863345513708fa8a53c9894e6982ecb90a89b234ca56155d15d0bf4c49e8ea0619c6988458528cd1a6ae822caf5c54f09dabac2849851a9e2bc4c48b186a68538b8a9e30d3d0cd14e29e29ca9186a298a1a60b321d272dc698a714625c23e538da274b90a71065285f85c9a63086c93b4cc18aa793b2645345e53d2bc2762b4b99ce2bc8f986728a88c51660cd2bca106695e34d59136159334a514f2e251cb48aeab2544a58bf4c45645c4bd9312a2a393f2966186688da3e294698b594b30d45494ef)
(br 141
(k 9 16 0x2fe262578f70b49732dc5585b9862bd1f05b98629c5f8204f508f10227a8f99a23e9d96a11216e9582bd1f4f447cf517e56ca548423e1cea2925053a3e53cc519e458da18a1ce6685791f14e5b8494af2fc2bc5b92f1ee29d310e313115e738928ab47c47cb705b871a8a7a9250a524a5797e26223c39c9b09b4948f8bf33d3f09d96a25a7aa4254820c4ba3e23ea983d45d14f2944997e05d4fc5f99e29c5ac529ee12553c25d1f13d11f3dcb71694fc294bf4ac2945acf70f72dc19a7b9264ec50aba16e33d23123484b308f05297e978478a72bc53cb70e329e4ad4705797e51c5ba7e19a19a718246718fa578b317e67829e5497e29cf5059a9e29d2736c09297e7a91e1ea49cb313b31413f3d4bf14e1864eccf05391e116629ce16693a7a0bf3ac7a92f1ee9584b92f09b33c9385f92b14e7385f8eb0bf2e4f74c42baa385f8a714739c494b288925c30c7a932b482dc2242e93b25c314a95a483053d8f14f2dc3155d2e43ac29cbf5ac9385f9ea1062d4a55cc186a994f083294759274b51f3944f44ac5351f3d48b39462a7a5142ac5f94b1f4534628668c5204b88e56456b08929c314314891caa083d48913f515332ba0a296ea988908952caea4a071a96438cf0ce08310c2bcc52dc20d2714e1062ec578932fc10e6293134d4f054a624944d89299a2e24954f0ea10219a4eca914a62853ca949c29a989ca0d929425c9d9522fc22c9317129c5c47d0d326d4514f266266ab85144096e1164949733453829ce52fcf517418a2ad770a0a9e5b82765ba9e4f47aa7e16e4fcaf16f2da7389e9452a24844ed5d29c4f45bd4f2d64c453d6d14f2bd2748cef)
(k 9 16 0x5654f0bf2d43d49924615e4988a1122942dc5a93153c262a798a3d45f95209f3ac2464f8ad3355d0eb34c2d6458992462a46d022cf518a2d4a90a7116c282a4c51b42a47b8bf0d329d45123152ae8a69532ba2a65b8ae9460cd14a45ad229a9193e95826e4ac8b17eb593312b30c2249b91f0af1e42bc3c93e1435644f96d0a15742953d23e938669525a833ca72662fc26c56ca508b2bcb561429c5649f8bb15e8f92b24eb691636c29c47c8b4b42d293a7a14e2fca93d52106689316e1d6628f514a1d6618a747c9b890a5e18647ca295d0b5a3e9fa4e0f522c62a4659855d1f26e1d625e4955939c5b8678ac9ce2dc3a84794a30a6c8679ea9382b29390e2945c8753dc1668f8af0b326e5f94b05f96629c57a5e0b33ac24a54a9e152989ee13111f514f728e172a593707b95747c6294e2bc739162de2ba9795728a4cc21c538b7266a78e726e17e2a6758b915e14a988a93dc1452e4759eea593e9587a8af13315e4ad4f0ae92e5f86593b0a7a5e578979eaa384cc3d4bf54caea6e1374cc4ccaf1ea1ea9596e29e29e5389d8518bb16a968409ea6783d4a92bc2955d49c266578a78a5196a2850ccb49c2942a4cb4c4f736c0b908b49c4ac9d18223e6988aa2813a13a99972a283690e2a84b927116282a599e518bf0452ec2fca917d274f506991628c4ccbb0b7274c307d151494af0a8a4a57475069051a9649cf512629e4944195724e19e999b208a20412e408931123389d2ec4cc2ec9d17e5482053108347cd315e529de8c8e5)))))))
(br 76
(br 128
(k 9 15 0x7d2746086090d18a30c45c7b9ae18a30c8f0f733c8b0314d70af1ae608d311f30c6791627822e6b8c315e146679162fc5908b96e434698979862fc630609d60c35147a8758f55643915918a48c61a4e18a2fc0b69a8851ea1c9461ae49c9a8a114e2ac14e7592713528a6b8ac92e6089f99e0a335cc517413b28d3522e4fc9b94f25614f3ac4289b92e28cbf09a9d62bcf72dc9f04d9ee1ae978d75145787ba6a608851ea29423cb50d72dc2948680d64194a35c214439d65b87a95e5f84d8a51d629624c518979ce6b8bf314a905095926c4298a4d5271450a73144993516e758a29ae18a528f51352bc4bc4bcaf12e21c9a88b857a4e24e8f83152716e73ab20a54bd4b30c46c4b82085b8e75142dd5926a16e529d635c13a7584b8eb2d446ca914b28cf5046a72524ac845cf54f41ed352bcbf0b523616a458f7052a4e35ca314b27e16a939ea21a5247b9592bccf2cc2ca5b92f1ee0d218a979ae1a67a89799e25a33caf0578a78b73acbf057a9e514cf033a5e7a8b28bf1822ca578a798a02e95234a925142a42dd533d42dc629426ba3604d95e2fd4f26e9182dcbf14e27c7b92f09327618a979ae135304af0d70852bccf4341525f86b95e1ae598d30a29ae608c545cdb)
(br 120
(k 8 16 0x35c8f892854a9e35cbf15d3341a6668d74dc4554327a051a3e4f8d70a28eb47c6b97e33435c8794b19a9294327a9a84f84f96e33c6b8618d719a4949ea6a40833c4f90f52c5185689b1426691619a142464d718629c2a26692f2bc5acbf07197e54a5612543c38c51487232678eb1ae0d95153d043d354f4a18438eb14a8f9150c319e8cab20fa19e4548cab229446cd72565184e895aae4dc21457a3e236968932fcb304389318234d4b0872566182dc34cad15e8f88f13653c2dcae96d4dc0d722cd91361124f91f0d69299a08c9863654b0a1304b304098624a35ccd18297896866a3e166578930c25fa2e1252bc276334cf13b0cf55ca79472245395e0ea509ae26a93838ccd17e97a3629e0af35d4713e4bd2b0959ae3344acaf24e8b8284d72b23353702bd3d24e71860a9e1829b85797e8781a4cf04d99e0ca538a51121d4af05b06795257a5a17e294850d721e45c93464db)
(br 96
(br 138
(k 7 13 0x36d272bc538599ee2049782dd3b0a4a4e7383e95e8c9170bf0af24e8c95215e16d2bcdb1022da17240a5e2fc33429caf2a52b059a9215e39d190e72563586698a2849f16d12b0af38c5b94f17e6685f97221e2567b8b94ec204c34341725f8a495703a95e39d4f1426687388b96f27e48c35e3ea66578d95640b91464cd495644e98614b0a3564668db1852bd490b992eb686154950c2751949cef)
(br 114
(k 8 15 0x47cb749c2dc759360d6558878b789b434af15d2cc498db146438538a310e738126758a353c8f96e25c3ac938a91b61ee36c972bc1266d8ef02795e49cf726c7d08f9b21d61068f96e1d6738ab01e4e710e7b90f27a4bca706910e50c9f0279ee4d88f92ea283bc7192b52c8f94514b28c25a574a28fa204bea5e61816653caf4bc2bcef1ee16638c6294f49c13b2bd7306b166a495b12753c0ca53cb34f50f0e71271b2438968d926d370a78fa2cc9e93748c3bc3151926e8b81c65787d4644d88c98616691a861363ac29e6c96650c26ce313d30d0b56453c4cd5d06913c4b94928a3e83e84f20c4484b95d2042ac598da7b825c652ba1b4b2a7a26e0e325d0f1de48c27627a3226eae843a2eac8ae81f4e715ea38738972040fa538e316649a5e21a53c12e3e92618638c690b75941a429c935245249b93d25673a9611917d4dca18ef39c16e7ba3e0d638c779161123dcaf49cb9)
(k 9 18 0x5b8bf3ac3ac7d06949c2fc4d8a72bc464d704493e2a42bcdb1b453ca583492f17e468a30bf12e15e758c35b404b6a46935d0d04f95e0e4b90d70b715e9583686919a4f8a48369421f46b9b616e27c45aba3a830a5c87d0ea3346d1792a42a42a45d2b20ea6d8935242507589b0bf1ac1a4d70ac952434a71945241492a48bad656435c579b6328fa22e5c88a11709f16c6d0369ce5994913d0b6408db0e72a447c691b209747c5f848caca3e4f83648717224e75a3eac8f725e05b5254b2cc24c5389b17e38ca91192e22328ba861ae2fc2cce70e33348f88c90b22e2e2409ee11711a54d4917297a56256464db1154514f17e16c564af1c60b31f4930bf23e43c938358519263e8a794529c45c8fab214f2563e99aa48256a595919ab8859a1a1592bc6697e208348af126274719512e4594ae877a921d615e938a4986ac847c59ab235d3d13d10f5657908b12b1f41de22caf1792dc5e49f224cd1d409717e8f97213d47cc306b2b28f91636cbc90d0b952429247cb918650c868d727c524a91a41d630d5928a9682928788956421e5193d17e5c8f72bc2cc186a490e166578d73646512707d30ca78d727a50a6a0d213d1a52b0959165c822e4090f0e32bd490ac9ce9685c862172498a12cc35c9e89595e45cac857a1e15e8c9b622e17e28428425c5d1a50b0e71724e91927c2de52c4b8d22e42e4810f28696a11717d1a616c2dc8b52c2053d0670b722c3e89e040a1e27c674bc4344f8e60ca519722a40ce42d191ac3a9021f42e84f39c4596629c4d81a48b1020d26d96e0fa51a4e09e296205171b62fc1cc6d93e0e622c46cb73bc27c4986d9165485091913e518458b9146869ae2b222c978a588709329c13cb72cc868498a796e6d82794b2fc2fc54ce72a4eb06d93e23e6b84f942156738292548ab1a4738932fc57447d0d0ef1f4b7334c5)))
(br 108
(k 8 18 0xba5b8fa335910cd1460fa28d4930c28c5985d1c414ea48872a63949e87131426a6b94321e4ac53c16661a1e515252460c315e598f725e8f85699a0ef6143bc40a921169a8a58c32924bcb346d51028a8da7a598859ea0e2568e30ca599174f4ad8e21ca27cf528616622d2b14b524528a4825ca48528f2238ca1f43888f9464098627a50c959170e22bc569a60650ba23e53c9594a1f4812dc35c35d2f14647c9e90f10b21e45cc3117294c509e85298621643cc5204cd5c44f44f4e514928e4fd250d74ac1526286b9861865986454b27a3347a8812dd1713f22e335230c892f4ac9b8728814943942dc813d4102618c55250b051a9227e2047799a8aa8218a2bc3144582053d12f4acc315e0979ea4f4c318d1708b9152bc628c316e4f814a3d4af08d4d4ae8a3102668ad1562dcef0428878af294c32cca1)
(br 140
(k 9 17 0x3d433cb90cf1724f8a996e1463dcb30f616e1ec4f8853143bc8b88b8ef21c2150f09d1468f843c8508b90a28d1f4f4c30f514552c5195d23e3dc9e9ae08730c30ca30a335c2a4c51ee7380960c6529862cc4f8184a52fc9d0a38a515e619c615e4983bc1b63494a9d89d8e735c4981f4e328647ca789b1ae5788a9573d4cf09d99e3ac14e2b2739d62a65298a02290a0b46b1461463e845d2f3d43d4870a51e4c308d94b3d4d72057113b08f3145b92f12e2fc47c4acd317e5c89b0bf23e21e5988f9de61a3e3bc5b85c97e36c5a89f1661c64bc5651f17e3bcc30878bf30c5c98a4283153b03bc879ca978a30cf3dc5f9724988f89f14e2dc9b8499ee7583d92f1b62cca28c535c2e435c4b99e2fc25cc314f0db1cc510c32142cc6d8ef21a8a95e0c356433ca30b310e21a519721726b8f70b928a5f84098a73aa20e712630cb68678bf2744109d1524ed4507598a15d2fd451864282fc412bc26c5f82b4cf2a434c5f96e19e2fcb50cf1812ba6b89f0a92fcc508ba7a5ac5f9861521525f8ad0db1525a8c234853caf0db51c9188117e0d71acb70bf15e3944082fd652dc9d0429ca1d6518a90a935c2a52709d1ce574813142fc979863e85b85799e15e1664ea5e1ca5187784ba2e5f8b8893ada12b18436d49594b53d541)
(k 9 17 0x13d2d48d84590f23eac8628458cf1ae5a90e3ac33c970b71ae33c958879de13d3bcac91721cd30ef13e1a68f8d728c27a678d33dc24c8f849a2e3d4859630d711724c8f89a91755c8b08fa2e454f70ef11f4ad1b33434c0dab493d26a5184d46121c7b8458813344f44f49591f5745750d4e48591719a7a8590fa2945a88bb0a10a4085aa1a1026294964431434c35c6999a8b90f15e08d0da6988d9462bcef069a2e7b8519660af334628f727d8128408127d690f725e5994909aa4aa585249293527d370c33941462fd351473bc2d49a9372b6ca9450af1422b259a4a28a53c8f9ca0a752c9798a8789a86696917e39ca5a5629253cef46c0f64bc59a9e0ef2cd490af0f72cd4326a4ac19a5086695e4fa2a1124ac30c5b8e709335ca314b64418a51ab22bc4dc33c970ab39c314b71ae2bccd08ab0e08a6687283090a1263eaca234528d73dc24c738b510a2bcbf4355105299e1251ea5699a2d44bc528db19a62855824a454ad3349399e19a6b81f4cf0cf4ec5c4d71713ac9398aa4833cd70a194f2bca285198a3ac5a89292b22e6b84e8d71c60ae87892a8a3acbf08a9c642cf55c471036c1a54b08b24c5198a494d71450b69de6293749c24e35c6919e5a8519d613a33c9396e14f28635c8686b9ee6795e0fa18a30235c690af0c0882758fa9296d28a22a7197e14945c524f70b543419e208ef4542b430af22564951b0b18fa2b4bc88f2bccd504a9))))))
(br 82
(br 120
(k 9 20 0x112047a2e5b8d7334334539210cd35c678d619a48445c4521c30d2b08fa2e11930ca70a74ac484d719e978a311f0448810811125b84795e6685095915e43a2e28c16e33c2a6b6a3e4492b4848b17e12f24a52c4bd2b0959568b98a28c9086797604792114632916224b7034a3e27e428932d42628791b09fa9e0d2ae8fa24a95896a661ae515170d72d4bf2a447c5a92547c9b87d14e4ac2243497e256508d74d423e40a3224a4ad711351ae4bc43cbf2a438c5f92b2322842fc95a3e11654aba0852fc8f88725613647ccd06699e2fc61a1621e97a7e19e29c808c317e35c9ba421a630c26e359ae0d730c5a8bb26e9781429b8a2a3e4082b4a15742253533423e698a718623e8088f9ae9084289325a25a5497e8b93e0b6274428438679460b6214cd2044982295e1021462d84090a24c6115d0934d452c813641845786b0ce2dc53887284142958714841462dd5315315eac845c8787b236a997e0f69086791a11619e6c89342ca92cc0bb17e99895a6e2bd190548af1765c4aea329782768c99e9181f4af0af2dd270cf0bf29e29c690cf5941423492d045a8e579ae14e9387b040a325741f53125697a3606b96e348bb17e1ec3345d8bf4bc9686b88caca4981a46b8598bf1ec97ad249caf45c33c59857a3224a2d45d9c60b32ed4f0a993125e57965126514bf43cdb)
(br 128
(k 9 15 0x8f89095e4ac20d170668d26289988b8cd20c334af11f0af45ccb14b25e628d727c2bc27c5787615e718ab2cc19a16e4b8d22ec1c623c3e8d20f69e95e12e35d530af1172cc62a5e1ae29c9f36c2745d85cc9195e3e8579060fa2ec5f8cd4cc2eca70cb1064345d8434b73344845a90d33c21a6b8658d213e6789099a5791614527eb281f51b11b22c17e3da2ecc822e578bb17e2c95313ec28998d70d729c9785fa2e908668cf17613a5fa1a6d912224cb2164496e33c5d8578349ae6286b94532c7a97e29e1a4b708f33c610a297eca8418af18ac3865810e9f8db3154f17e2282fc4cccb184418af10b3141762dd3310624642cc515e47c370db0bf16630899a7e484455e414f36cc50a788335cb71662ec52c909963e86d86d93e23e32c6b8ce48ca593733c3146b862a3e3dc9f0590fa4ac2cc7921c8b0cb1b63341f4f72bc47c2dccf1842dc57a662fd6b0f519a1193dccb19e1966b81e49f08a24d1f2d42425b8a79b61ee4849788f2bc2bcb30b71ae5a8bb0f528a5f852c8b25e2fcc50cb0e625c5b86593e2fc3dd1f0bf2bccd45ca9)
(br 108
(br 152
(k 8 13 0x256234a90b713d3bd7114b19a9f853a6a2cc29e4587b266234e506ba7a52d53072a9e9783995326a4fcc302bd5307d28cb308b05496e2cd4b14e15e9e9de15d26e49d4b0831869e8af394177574e515d54c4f81065caba3e82a4614cc539ee2ba30c4f4e54bd1908d26a2ee52c669de0fa4ccb715e4f5770f67285796615d15d4f47927e3342cd3530c136ac97124a4d41746287d1ac2cc4d52514e7b87b9421526693e1ca29c3955d4bd0f07d09f08322c3088f90f30d350b7041a4a9a9332a4574618a109f4cc45a7e4ad0b)
(k 9 16 0x852cc25e778a9a962969f8f70d716e3bd2b1f45926a0b913a2ec428fa574e504f9063bc28c2bd2b1f4574c30853944509d9ee35c48c8d90b21e16e27d2b52c1ca5cab22325789a99a4587790f13510f14f4d4574cf11e598a3866a6a778598ef10f4d57107790f1ac4787d2a58b14b0fa10f52c52d4f62c9e88f3941522e48b9ee28c2ecef1353353318422e1863c8f72365385d8c316e718cb04f2863bc9b38c778cf10f29c22cd319a2ec61829cb91768b88591732c6b15909f0cb514679ee0f66683d91649c43c9b97624e5196610b13e658cf0ac8fa22e7b93d0f227a35ca990b22c5396e21e0a946c8b33446c1528d916256928458a743c46c958fa29e4950b14b0f5564c08458a29ee5643cb222a69ea2e5c8599431ea0f29292b1255645c51f06b8cf1e53d03919a29c4f10f08f21e1cd4b1a649c668d66190629630d172a65c422c27a9642cb714f23e458ef1e4549ae11647849d192564f8a9847a16438549171812e22c99a1172ec9b92323e34c93ab20ce2e24f88f4bcc50545190ef2e47911b6042e45b9513dc52c978f715143c8b84bd1929e4ad7164421e604b922eac8d48b8b226683c88b8e5256a58778a593e4fc878d61ae2367790f22e22eacb060fa4ac479431a633c6b8559967b83150f335614cc8111f0d712b3dc87887a6a19a8f93e0614f422cf70c30c249d0f08b33446c2050f2144d4bb0790fa5796614f46c9791f08b334ef045a9e5c466893a6a24a7b8b8a5e18a334810af16946c35d4b1ee9585d8c33d45c42acb32a6116618619024bd3d45ca1))
(br 92
(k 9 17 0x3947a886855c8f9169a8978bf14e72aa22a428661861a3e216b587baba0d347c5f88f9ae8b845a1a9085988f8ef22ca10cf1de1ee4ad51072a1e98893a4213743cbd92125645ca897e59425e2cd1b1162a225c778d34ac33d230bf42c1de90a2e4985f88c9de4bc93897a2e484f50ef0b30309caa888b8e20c2459ea1a412b26a4590d1848b87124c22c598ef30a434850869261de11612e6bb2a14e2fce51528f8619ea9088221a11621c214ef10435c47cd34842d52f0413dca162c4ec3e8548b6214394931f4bf11f394bf21a2ccb508920417e5aa42102484a712109335d170a311e45842c8b054d2147c42a2e1168688b89711629ce534c13e4848794e5084e88c90d2d42d4b30b514e908909a66789e83c94e38c1ca9e93a0a727c9f90f1c6a584f8b333c27c29c4e89747c55ccf24e27a6ba420e554455d3109f4848697e619060499de22ca310d4c4508810879de07922d0d22e698538ac8a327cbb1312745840f2459254c4a93140d34847b92f28411927c585175949890d2422a4779260a11cab292163c27c9086b92117e2850d04993a77854461921214e50bf12654aae21a26277852c97a1a43d4f2b625e39486a3223271a7613e0c33bd1916117e8b8a105fa2e908cf3d533)
(br 144
(k 7 12 0xaf1761961ea5d94e19635c7d0869ee15e6b827c831024bd1f2d44bc938d726e9988698611623c9f92f095a3e4f895a668591e4dc6d847916116578b325e27c35c939de1867a8b182bc895b4c28eb05595e9e8830c33d51f45c33c0c22da96a1a3d4a189ca6e9989d93713332c4cc931373bc2fd2b11b47d5d0d70d74ec938f523e5a85b8f713335c95896a3e8584dc2fcf55b42bd1f0f529a5b477b220bf4dd6145ca9)
(k 9 18 0x67836cd764442d590db1c62cc8f9760aba667b87b9060f66d9960cb2248f8693346286584cc9d9968c88c98a08cb2250d3b23e678f504e8c5464d719a2869d8f527e4acb509da36a785d88c97e31497a4a0719ee658c51252fd33067a323dd2313b0cf49438cb547c24a5d8c51968b82fc62a4a4643bd3b14f16a28c7b86124a8fa1e38ae21ee1124789f09391e358939b633c6287b89f2966b85a88b3342dc2a6349b64cc11e6596a1665d88798a9d8858d73d41ea5f8cf05f9ea1ee2fcd721e33467b1623c24c968bb0f72164ac8b8cd32c42c4aceb29e35cbf0d71967aa6626e54c928938a9a763d4658934644647b1250b31ae7a92b46c196b28bf1ae8b9b6308af0af0bf0bb3d46789d89f2bc434cb1f424e7b8bb13e35c494c51252fd170450f617e5d8c2093aca7b8d713e1ea5f8cf2d422e6283e99e2d45d88b84ea1e5f8d20bb32c5f92542c715841ec32c690f742c9d8f504185991a17e3d89f09d2bc5d8c543c1151b0bb3d421465a160d71ee4186795e3151f49404ba1e5b91f14f24a579962ba1962bc9b92f4342152507baae2bd1b09fa368f865a161061ec27c42c6107313e359961965d841a3e2bd0f2fc2ae21e434cb4cc13e659b647c1cc4b95e6786793710f51c47c57a4e628fa11f314498af1663dc2bc478468f72cc24c578338d26289b33c15e348628f211e18a8788d52c2bc7b0b70f66d8358c527ccb0db16e07d3dccf2b226c4f9762361ee8f89f3343145da1645a6254951))))))
(br 52
(br 84
(br 109
(k 9 16 0x1232564bc3d53310a07b9aea58af0af27626c654d70b55b425ab09ea9982925a99e14e5d8cb18a5052706b92752435ccb32aae85b8cf51412e9992f1761d65b84ccd733c4ccaf14f0bb3acf71410d7136678bb18a93aca8c8758779574cc7b85a877a669f87b89f11e9d84b93f33c51c9f8ef48c2d4314d717630424ccd4bc35c4d9490d7464a18558cf0f612e4088310a15e439c614138c668a73bd2745421c2d49711e3dc3bcb708f07d38c5095e16e4185b8af4ac19e578eb1ea538438eb15e13f3d4b72fc13a13a4596e1167b8b508714222cc50b729c15a4b85b97e679ae8d8758929ae4549a98a3ac5f9632b22bc24ab4a9e26c4b28a1962bc49835a56668464af3941427794f26a1262ec4fcb7594404bf25e394f506b9962ec0a791e5baca7a82dcf52fc6114f23232c464d707b0f521d4349d1705da4a0c54dc9a8b509f15e18a50a4a6689293646439419e29e4f95e9284f98a13e2ec498bf4d53113124aa2877865a3216a9ba760c54dc4dd3129e20c2d4e30c51362bcef49d0f)
(br 103
(k 8 16 0xbb09f43c398972365f87297622c43cc54c44c41ccc51494952f24208b1360e54dc8f97614922ca708d94e5aa4e4384689712607b1f4a19ee47c4bc22d591e4524a710e0e34548fa4257846d4b0629022c649892ab20e31de3c82b5491ac9fa969888a89b3dc2929297e29624a7b83154b1ee4dca184591ea488a9de2fd611850af2928a90d484b90b51492041192d48b08b13e628cb52c9784fd2f24c454b70468b71ccbf04091624c2d4b7484d706290223c15a4088f18a2982047b1f4498b090d03bc7d2dd4110d3148b01cc8127c4349323e2fc4b96a1721728a8ad08f2fc47cb51840ba24c35cb722d011330932d48d88b484cd)
(br 79
(k 9 17 0x25e52c42c2bd0f4fc22cef12b21e53853a1a1169087588a9ae3347a838ab2205170d70cd454c28458cd3147a8669263dd31039102ac898a4618a22e929155845744c5450d7454c1071a2a48c7aa42228434c10c52841c86287104d2849359411645d652dc22c328668651f4314450bb1ae5a85da8a2dc7aa9a07d24a5f85fac2284a5822c388d6284439ae1c66686751f48423e3289d0a72b4c14d4b905798a32c504bf15d0bf0bf2e457a1e17e868629169885c84d835a1e9988b304e50cd0a59ae4585095e3ac5d8509ee26c9085c8c51363ac5f85f99a1e27182e8c105d3144d95eac813a5f8e32e47b85099a3045d89d8cd10b494d70d719a5a8718668c135c8b4d41426b88b0cd3dc2749708b1768f86b8cd2ac878ef0f512135c669ce19a7582d4cd176314e32041824ac2747a9ae4846b07a8d6808789312b26c8e317611f334f70530fa12e5a97e5baa61ae0fa174cb13722a2147a8b54849789a9ee1963045389097623e0ba659164645aab223210ea592f3141749a9210cb404cd0b926a2ac608909761762326b98a1065383d4cd0f2484cb2042b24dc871374843148099a3dd2308b1962c26b86ba621ae8c853a9e19a1ea908f747cb749c02519a299310cb1763ea2a2fc4584cc5f91f0fa5c85c9ae1824d53108b5140a62b83e8d621645845926668878b719a1062e48b45c650eb39448422e484b722c5f92f090a46999ea0d71312fc9d0af38c978b18e33345d86b8b91413345d9ee1312fc38ccd48d250851d617e7a92f12526a454f729c8d)
(k 9 17 0x21c758bb06106e6584553124e3389e1f438d250999c6a9898a564fc14151c999c61c64da5e1ee4583352547c564ef0ac9de32d172bc0cd1f4af1361c65c8b50af0af22e0e69f9ee47ccb1de4b83bd150b90a995e2e4f75ac7a84088708b29623c5d31447c24a6695e119494b91ea10252c52c871955042bd2f315470af1729a89f8184973dcb535c504314314831ea4d44399a0731ac45c2b86b2164d85790e13620c4391f18428e2ec612b247809e8b91e214711313c41f44388d275252fc45c32cab17609e47ca711711629c4bc9735c2ec27e629ae3348f0979ae14e15a8a9822ec628cd2821ae998458d745caf08694e334628bb0cd32d0f1210c53341728a8c535c5d9de4986b88a8b919a5784194e14e5d829c2ec9b31408e5d8eb304304728a1a6a0c1564c52bc3147199a11625c4d9ae4384589984789e21c810cd0f7204458fa22c668cb5cc4ac46959204564f51368b845c8f0c22b23e84791626c5d16d504204b51210c51746688b0e326e7b84b96aa383dc831c69a9561ae17208a6088798a538658c250432c558af33426c658bb0f529c7788ca1e19a57a2e14243c6696a087314388a122c93029c830f6266479c626c5597e738454329821d665817221e989273646b13f3ac20c8704f10d0f21944fd1523c4547a9de0308e68d8b527e1de4590e6b83590f1de29cc152c0af4ad1526e21426a6b9ea1ae5aa422ca3040bb1f45095e4fc9388f38c2bc394b910a2d492a3e11e12e1063e89392122caf32cf70ab0184cb23c429d62424188b8eb25c3ac871210832428b81068da4a9888da027a87a96a1063ac1cc8729c2d423c308b511a399ae5f8b090b1252560c159459501047d6525c808fa1ee928d63293516111713725645a027a87b96a0d61ee2bd6145450435c22a3091e4dc95ac26c877829a1a47c4acb508b40493334b7))))
(br 120
(k 9 14 0x21c9792119e2324f4c305d05aa3e90850a7a6b846c8b8d31824b8ab33414229d1712112f30c499ae9588d91f19a05393a9a85b93f15e33cb50b52852121e08fa561352bc8929e6684383299a10e53ab20894d45aa428b91621e21c6b84486ba3253d170eb3045a89d11f53c8c93721d5906b8eb16a43a56047d175643045d8ba40895b1e22e49a5e18635c5a8759125f84282051722447c2251728445d4905085798a8ba562e645c23e5ba9e2d6a48e32564688592b29223e4ad172d40e32352508d1895251f1494ad353341428f849c618bf4d5012924ac49c9b92b2d48aa424f8494af08a9965b8d30909ae678a79760ea494bf053a6a32c668539760b745c45cbb0bb43d2528417e758a7a4e0fa27ccd029caf0ab5251b22e2ba525190a71122748135c49c33d1504da2a5785da2e24c4ea8615e27c5392716e45c6b9425a85089f07d2bc4dcb70af2625f84f4b535c4049894326e4589b8d71454ad17304db)
(br 108
(k 9 14 0x2e4f70b70b93dd1f0d752c2bccd08f88f2e44594125c628419825b84288f9826296111f304478852e43149d2ac2dc34c458f725e5c89e92f2e26283c85c9026094e17257a2e2b413f1f4b910a1821e49d10b1354dc4c5270b91868791908c8f295861840972256628ad12b3051752c1029585ca2e174aca5e15e35c6784c5252e4f708a91706bac29a9021721648d15a6693e17213a2048a9820b73049885c98a08a5786293a3c91715e29cc097250425c21ca70a73144d982127314988439824ea7a15e5685385385b9820fa4f84d49f4c4b90c12ac1f46084c5352e49d02e48b2044f88509f2e24e98a18256a960a7304575310c15c52f04586293e4099a7784f45688c91e15aa1a821361361f41e4c32dc30cab1762bd3105b8872740f2989362bcc509d09d2ac810a6887aba09f1e445ad2605311314f44f46290e181131534b72ca2bcf72e42343dcaf15a23e0f2629430fa5c84f8ac88b25d31304e5)
(br 128
(k 8 12 0x24228a2b49f26a1b63346d21a22c32c22c9096e2b2614a28f536c2dcbf2740cd45c3350d0cd4ac9798a18a18a8b9b60469a649c7b93e22c5d8658d31766da6a17609f2eccd0b730cf528429c3e8c30750e716e9f87d0ca565352bc2742b29a8ea8f88ba8a242228ac98a4588b59461969117154234918ea08fa8a2845d1452dd530a294945c90a4e14214e758539ae2bc998a2a2e242564c34d42745384992316e5648b3149f0d706b81948945c8b59427cc51534cc54c284d71f445d4536cc1)
(br 92
(br 144
(k 8 15 0x5796a394478bf1de9e89e8ef3d4116959351de3d56113f1dead85cd3509a8eb22c42ad23942bcb547c0fa6144996a29a728f52d651d490204449ae39c27cbf2d41264499e13a2fc5398629a5b8678bf1863948511a86828614e9ea6ab48b49ca26a5a89f9432924354b42c4f445840a3e23e24c9f0af17e27c9b8ae93d47d3504596a4283bd5930a72825c7788f30c4984f9562fc12e8f96e2c6539ea8b86b8f7067a862867a897a56408af0cf0cf25e7192b12b16e50ca49ae4d49f1ad12723429c4788712e2bc4cc9309727d4312f43450d2316d16d35d2b3bd15)
(k 9 17 0x6688a88d916958b695d0cd4d422d490792051707919a77814ccd1ee8682964388f99a4581c69189311e668b710e4f8669de29613e4586b8e51a633cb51172ec33c4b82d4e543c18a8b97646c3bcac9a6438b1a9e23cb1a2e53cd71562dd0d14f34c568699de16e34c558ad4ac24c568ab46ccd2045f853c57452467a4a19ea688543453c69a2e19a1492151751419a8b959454811150678d72045b9654348b93e394f76044fca784087a887292a58204d31ae2dc7915e10227ea4a7a102368409ee2fd1709e86b9028ba6a0cd314a789e94b17e8b83348f3d431452ca143c8c8468cd26a8a9de12648c5b82d433c7952c4ac4dcd721e3bccd2042887782046b52c7112508a99a959ee1ea5f93eb08868e508127c498458ef0a69166284b98612e13a619ca2b23bccf09d1ca4f8f21de4344f897024c9d27c878cf12b34c434ef0ef11e27ce552c27c4e8e50539a686a5e1169e8d609d12e4f8a4887a6a7784e89f1562dc4cc930b757427cbb394bf11514e28a4584d8933941e4728bb22a4f9ee9882ac811ae30c43c7b96e156668bf05ba3e2bc2dd0d11b21a6b90f22c02f8b525d1f12f11f18a2f90f29c21cd71364088f93d1ae15d2dcc50871aea586b99a458bf45c12b35d4b0bf1ce4ac1169aa6e8592305fa6e8785cca78bf4d4ae8c32568f86b8a4a6e19a454a114b25e628524a2aba33a9aa3e8b85949a99a30c5387916a1369785a9ee2fd0d27c4c45b91719a27a9d89f29e5641f4458a711f0fa8b83e8b796945d350a4a2e22a8a26209f4c49b84faf253cb0a6a28aa4a1e14e2dc558559160cd45c9f31431466a1a0c321ea497309f2bd153bc26c2ac5a8ad0bb2bc930c51de17e988618f747c45cbb27c47cac8b521e43447caca2e21a9883c92f30c97394c1))
(br 140
(k 0 0 0x0)
(br 96
(k 9 17 0x1ee4d85b98611f4ac4d8a71ae53c334af22c08922c22ccd0af2d51f1ca16a95a4202049735cb509592e2bc7d0b722cdb08b17e25c29c5089d2dc558988a126c246b58c514e579de16d0c327c97a5612e25e958d736c36c9787d14e9884f8ad13a2ac4d8a107d2bc1cc4ac9f13a61825d2115e21ca594e77a2a2ae1ce9f8a191f05a4b714e8f8d722c97a4211631847d211b45f8658d717e52432d3f13153c4d5430335594d461a3e1d633461a421ce2fc2352f2423dd2b27c0b525c56a4e24e3e82dd2726c47cc33950b04d8af2d43953314e11f27cc309329613e47d5922c3344f44dcb726c5789994f4c4db04f89e91629caf0a113e6184c54526c30c5087d334ef43c1263aca794524ea58a7ab21593ad1f17e26e28a959b629e514ac9d62ca66a3e29e47cef11f3145941c54f35c1c43354550c35c29c8f9d69b8b4836d3723e33422c6d5945954111f11f314b294f26eac9120da484a16745cc136618af564b183bcaf23ea78939d608d6a4939ae11a2844f8ad0ef4549399a19a27c5685d9862ee93a8a2b22b245826cab2041de26c5f8d71749f18551d535241ae36d3729e1b627c578c31ae959270939aea195958424c558bb08b31417c9d0cb49c4b822cb717e4d82ecc524e57893a8608129c5689b30c50c2bceb29e5084988908922c5099a15d3ac458a78bf46c1cd3f1690815cd2709696e30c498bf52c284cd35d3d45c4d4538161224972dc538908db28436c9d0cd2ac40829c811ae22c5f8af16a4984e8a730c4b13e08b09b2d49f04cc9f1ee6d95e2043ac5784589f4ec4b85fa624540fa4b99a5b84d88b9d6334ab0af1ae1365b986a988a853d1545c454c30bf1862bd3508a9023e88b2342fc458af12e22e53cae93126c38cc33950d)
(k 7 12 0x27a4dc938cd19619624c5b88b92721a6d86693e5a85a9762e68f89ea2e4bc5796a16a4f8ef21a26a3a98607393e13e758d74ac2bc7592f1ee86822e66ada30c5b8a4a4e77a2a0c30a72d4810c33bc30c9f061a365b88b11f2ec2ec4f8a71ae0974d44098623e4dcb745cf5))))))))
(br 58
(br 120
(k 8 15 0x4f51f26e53c5643ac18a559ae2b25b83e95930c81135081136a48893351717e0c32048a823e5b99a1ae408bb2b21ae6196a2fd2104084099a2fc44a2e484508da16e0fa9590f06b0fa8b9171757d0fa575951269784e8b51829a82e824e61a9635c8f92b1ad3112b28c30c6b8892fc4fc23e4489baca6295d16a4d4234569b213522447cc515a204c133430c5f91916a524668408b53146c86588b90629c5f982ac89a88fa024ac2d53722a9093e15e49c2b50f06b93a3ac2bd312fc5b82b4af2ec524cd10219a14332caf0cd204334659ae5a845cbb0af32c2dcd72845642d4a9a6a15d35d150b527c2248b12f45c0e25a88914235d65304db)
(br 128
(k 8 14 0x11f14c8b93e2dccd1ae13e658bf0d71ce32c23e5b99a2acb504f8b330c274cb04fa6a6986989a85b93e6196a09f434c509a98634cf505baca54c35c9f25e6d94222e28447c565170af36c8b0db1b4116224cd1865649f0db18616647d3109d0630db13c891f45744c4448aa4f85785791645c61ab29a8af166574909170af19693859986ac8654ac8935746552119513e9a8aa15e0aa6b84f9863185783ca4e52c8b1171352cc908fa5a8669490af2cc6d86d314c1)
(br 108
(k 8 16 0xae850982284ab0f5274568af09d1151708d15a30450a921023042dcad13c2b46691713a0f545c669022c86686086b93a285174d419a2b450a2e3189a8f70408a14d44c4b72326189a8ad18a1ee50a4a13a43c6684098a1ae6091922c35c7b8458c310266861a5e9582dc9d12f2847d04ea321ae958f515a33460a2e4f85092f0a152c15a9a856a2a668a593a16d2049a98210a15e5098a182ac9de25e1822ec5784b92f30ca111b24e3d44d8af2b42dc609ee13e0fa609465644548b99a1ee0c31e4978a99ee4b8a30a32141f52727409f30c5190a6296615e49c32cf507d2342753110f0b34bc52c7904093aac8a330c1c426c8124e2bc9887d314e5)
(k 9 17 0x1ea10b0a3574998b522e27cb70b72b4d70b51ae5785196616a5d82dc739272049791708135c59827c97a561ce868959de8a8718578814f53503e90228e45c40a864f42051f13e7a98614345c5b4e7097196232518a71f439c5b43e9ee4f49085bab28f84b8b32842364583e912505270c522ab6ad623e49c3943953b4641f5152d42329386d9de998b29b63992623e4fada4547293553c4545087d4c40a12cc458728fa43927262538939ca5a8ef1491de3e893a1e48422c4d4b547c46444a2a29d5901129398aac829d272cc0928c8939123e83e94247d172bc47c71859902102658a71350824e85649f11f27a12cac8b72cc7282d8e7196408aa10f079284658e752c1023c9ca0f29e872a5e28d3104b09d5641468a902b684844385a89e2bc491463e9860792844f57908713e8c88f91211f624a09790630bf36d651195342ca449792569a8a784088b47c5faba3e85990b0a74dc15e29d1714927d1f17e22e22e5a89d09f2042d54909d54c18a40aba8cab207384f2d4b312727c2bcdb09393e15e6daca4856d0a71461b6458538cb27c4e84e8fa23450a627588d91f0aea7a15eb0a2e464224292449950895e53518a18a8c8fa08936d650ef0b30893bc525191f5150db27a102115174890f71245953d524224b28c31b42d427d151b6ae85085a90e27c618934856d0931662fc27d350a73bc458db04f90262a626b82b477986166458b294945c3e8811350a7a6a46c3bc6ba2e4584f8931162989a838d3528c7d22422e22e4590f27c558a30fa62827d3109f0fa778bea5608127d4f0ef0af50cc312b45d15334c1))))
(br 70
(br 92
(br 139
(k 8 17 0x19a4f40ef1acf511210234c578ab1ae9e8d6739363d4368a111216e2c99ac081b226d45112c09ee1ea978bf0369564bc6b8821b20f27a85594221c5fac20f719ac08a22d217d524ab0579d658c7a8ad4d40f69ab2a61416e7aa2a4bd210f526a3dc1b2558d70f22fd610d91a61565153d1ee2fd8113517e34d211c41ae8a8eb06b926102a4b625342dd6927a1ee2745249e8bf24c4acd914947d450ad19a28a5fa6a23e9085f8932920fa6c8a1584c1)
(k 9 21 0x92898a7e24a47c2a5315145142ec66966ae8928929665154914513128a9f8a2a923049f05f8a919a15260949514ef0bb1451421866ca9607d2042bd25142668a78c3266334c10c30a129c45a7a9a86b8f70af33424cab2962560a74d4cd39cbf1ee218ab32a5353110a3d427e5253149447c7a9250cf2b4810a11eab085152b26a6095210a19a3dd250b74d49785b8a73d4b3045aba26a2922fcaea625393329e0bc94f5253118229e99a8a14e4bc5f9333d4ef46c47c1b4408408584813352b0408b73347589d14b30425cbf176296538608f29a86686ba662ec5248b14e4993e125262a482fd31256a2892aa617e9f84c46b05ba626688717e9a826a66902b085b87b9ae29ca114f0654cc9a98254813c7907922c4b8871760cf53c53d253343346093e29297822c53a8a494f72cd0b093a7a1868f81568f8b34d44d5732c226aad89e9de52495a3614e0e6619ea9087a8f70f514906329d310811f44c49fa4a1ae164a107d304525212a426629caf102152978bf4ac242164409312a46d12721e1262bc6b8bf1869f82fd312dc495230d71c61765fa6a1ea90855c7b88735c4cccd16e0e6a79211332fc29d2f4ac9f0cf1ee0f733d2524e24a978a798214229e3e9ae0af3dca712f1273acc32cc52c5241a6988f22845794e0fa4382dca72fc284cd0a748424c3049f14b54c97a661ea2ec5149d087304c33bd151251122ca1a6285251ae7b82994b1e44952f17e3049086b86091225e958b293629630457a9e18220877a4216e1824997e166166928929ae2fc1825b8a1126a78879432564bca73dd1512b18634c39ca897e13a3883c90216e2fc619822bc4aca14d50d))
(br 96
(k 9 15 0x16e48c45848c7d041a565248f93e0fa8b86b91f1b438c14916668a5a1a1de2363aca315e17343c6c8a330cae93f29e43c8b1de9e8f717e16127a186598869c61c6998890c316656b2a2a88f85da4229e30ce30bb1c65f8858619c6a588b859a9e574988813dc194890af24c7d09894f5c423e4981f4930d6858bb22c42c87a661de27c859861762e29ea2e224cd4d452c27cbf12b2621ce7784086b1124f99a14b4c49592f0ef3343bd2113143450cb330c4346694f45c28c5789b0989de408a18669de17e2dd3109596e524d72a42a477a1a1421961ce7b8d61ee2b8af1760571eea7926598fa8a8618618af4344dc61893a3e4c44386192e2a88791611f2dc30ce706ca4e4389315d26c26c5497e0f74d4af08f96e3dc578970af49c2dc4b97e4bd651f4e525e4b8a90a94ac2dd4f10216e2fce52fc3e85f93e14b27d2b1ee17e978e54cc1b23e9de29e3bc35c77a964584585489f1de99a1e07d0a9404a4979334978729ee8f86ca7a02f8893352b0cb1b21b2a49ae1a9334a4a3e08739c35c9323e22c26c7d40447c458b31ae9ea2e1761de43d3d0b321c15a778d952c0d66693e13651d2f30d45)
(br 84
(k 9 15 0x16e1f425c4785ba7e47c4f9961ce5582dc7d2cc3dc5f94525e5d847cb31762fc870c082dc7d1634c4f732c2cc4c453282484718a723e67829c3e99e978999410414948797e57845c45827966a58af10e21a46c24a4d50b06526a8b8eb1463c86727e8a88b925262a285086ca6239c92a36a596e12b2ac5684b8cb2bcf71454bc15e2dc3ea3e5f9ae23e0ef2568d94f041a2e9fa9601cc610fa5ba360d70fa98a160e68b80732dd1b22a989c61172dd012fc17e8b93f0f222c4f8af32c27e27e358bf32d2125e7a825d3f13e58c22e7791f13f4046452b11f26e23647d2b59442c8b89fa3e9289892b13b4953506b25627e4ac30a620b64945852b1f5152dc08322c22d4f1de23c53c8ba360fa07d15c8b4fc225252dcf510f23e0cb4fc7b90f29e85843c6b4542dd011c61ee0f51951704b9ea4592623e1164991533cb3025c75a7e58cf509732c4d45591713147cf70809ea8d89891b11b4cc8b9ce5f84051b11b07b33d252420b28fa328bf16623c50a2e6542622cc454d42cc2fa4d4310a7a565258d4c44c4225251444cd2107d0da50850a2e8a853d1b22a24c2024845311e9992509345cf52bccd)
(k 8 16 0xb727c6786b8c20b2144b72b43d4bb0a72041c44ac9e91b23e7a9862361ea2bc5384cc712b49f12f0f546c619ca3bd310fa1863644f4ad04f95a438598711b21f4a308115a979e215a448bf11515a9080552b42eca727c894042cc5186592e35c5b88909722c5784945da1e2dc1f5170498fa22443c8b88b96e329024f86187a89fa2a3e85782c949102102184b7454ef0b7025c7d2dc518c315e958a29de458618a19169a80ca4784f8fa408af08f3c5173649085149f11622eb2a026687a8cd0ab0a330c35c5599a458698fa3e8e64944286d1160ab45c45d152ec47c409866685d9ee1372ed2f27c15e658bb0f530c2bc7b99a16e30c8522a59828cbb0af1ea669de0a5a6a2aa1a08218629c3349f1de19a5786685795693a6a12b39c7b91724e3bd1508b8bb0fa0b24599a2dc176578a19153bc4788711727cc309f0af2cc4088b29cf5484a1))))
(br 120
(k 8 15 0x6da1e4dc21e5da5e1b65b85094614516a6784e8c12dc51442c8732c19e26ca908b13610e3e96645cc549c24a8b92b0b548429c908929192564f895a5e23c678d62862cc6592b21c5198628632ca327a4ac908ab12e8f86da9e236a388da7e14e9b85b89f10e47c90a2e186979d60a14fca78cf12b46428c9593e1534f44fa3e1522d48da5e23224cdb0438b54ac4fc4f89595d4bca9135256518938a3256598608b716a6da2a16a16a8fa4225618a274d912f2845151f11f4846da2e6b828cb524e53c4fcb7045a3ea2850a6a11f2d49708f96e49d1b09711f24c4d8ad0b510a314a105d8c510a3655324e4fa2e23610646c49a3e314cf04bcc393e2a858c552cc2b45085992e8d83e8c330416626d251375251743ccd)
(br 108
(br 98
(k 7 13 0xe711649c17632a2e1cc698938450452e46187313f1de43c6b4f42827791735c5646b8ba2c2564136ac8539265c85ca8a3c8698c309f12b30c13e5c8ab0872a4d70873bc8b12b11b3bc9b8b91cc23256c609720c34f49ba7687830461a1e93a962825446714209e4786994f21c3049f2e4398538399560e64f9ae0ac93e428790e66183989d1f42a49b4bc1de1265b966116214ab0b91512ec9f08b176508778e611722c8d8732a4cd)
(k 9 19 0xcd2147a9561861ae27c3d497146668a490a5989387d1ea1466196e22e24e26cb30cb29c26c14e438551361f43d54562c1f4d70d74ccb70a319e45c9f90f23e12558559067b169e828d3312e21d2f0b09ea3c9864e89d87b89b8f733c1f48a90e1164b99a3d40fa6686688a8f52cc3d48f0cd1cc9dac219a939191425b83e8322458731ac2e8a32dc0b322c4189b14223d1b06558c46d3f33424a67a5e24a7b9ae1ae08b3d4cd1366595215926c9788a8668aa5088b9865d822e47c971462922928f94e2dc4550f13e61859825c7d13a28c5390e22e2749f1352862923e91f14661a4e07d52c7b92f05394f25e2e8539eea293d35cc111715d2dc5ecc315612e24642c931361de4b9231e4116a5a9e5984f0ef1ae33c9ea8621e1deac8d61de51ac22ba1563956128a7b87284592515628d4b05591628d35072ab24642cd0f25c2ccbb0b326a24a8cabaa881667a917286be98522a053a86be9cac88b4925292574a6854c21ebea925988f8573949984bca73bd5114f02b822a924392b14313d4b1171ca10ea4ab2296156398d64cc45c9588b8ae256858a2aa67b847d4914d62d3d6048511913b2c65646b88f95914f39495b0228428c4b843ce5565514945642b2b09492ba22a2a25e10e54445045565450a92b2a68fa1450cf3d5510fa11b5449aa4a21646d3307d4542927ab221ea8b80932151b51415642a2e0f628d350a91f42369a90f22e2145511f19e1568b9ea1ae46d1560429e85833d1516e35c478651ea9984f89aab22a52504513e35c4fd151f561334b9))
(br 92
(br 154
(k 8 13 0x9f0a933c47cc094921c25c21cc139c1823c92622e7a843cc30d3142558a498233c46c8b9ae9e839c21ca7304508d706090e498499a61ae1e4cf0d71ce29c43c930a933c7a8d314235a960cf4f4778545731875641b5691272b51f11f4dc2d4a11ea908778d70a7a165b8908c11de53ce70c127c2ec3d4a730c26e4f4a7961262524c11668794616e12e1ae859262842ac3d9266b84b9463bc932ec531122ac7193e06b8a64f99e112106216999262acb71542cc9e8a325638c28cab07d30424c4cc9288b0e71266b93e24a548499562988a1ce1263d82993e12e6b89f95628c35c73a3e13e5096a09f33c5189296e0da8b9ea13e1173d4b708b266524d709f1462d4e72b4cd)
(br 190
(k 9 14 0x8589299e16e4592f0c50d749472862a9e0f735c92a664f8628d709f2b4718b30b325cc305a9862864dccf21a4cc19a458e52a26285a8cf0a719e6288b95630a908f70c354549053a1614e618a910f16e3bc974848b2a49f8539662b44b8ef33c2cca34ec8508b8778f715d45c854543684f85588f1de668979862dcc50959ae3dc7196a186256524d7494a10a70ef33c292cda1e35c3bc4cc8b8779aebb89fa562b829c7b256d683d83da1e0f68bb120cd27e8a8ca9985d98a21e45820cd745c7288796a4f85a853cb522e2b8e50ef21a2e68b98a15d464a190d4cc515494bc21c3dca712e28645c9f02cccd55c62842a1a5b84ad174bc434a49571ee6b90f42c93052d2b2924fcc321649c34ccf067a164ac7799a2861a667a4213e1065b8a745cf50939de28c28ce50779433952f256292394f712f25630c9285d98a3944acf74340c53bca70c53948687298616618aa796a1664fd2543c29ea8861d4b17628c7b94e15299866a56494728a192b4850b079256a284396a176629821ac35ccd3222b213721ce52c617666b0218218262a5e1ca3d521053cc14acf745ce7)
(br 166
(k 8 14 0x10d26ccf0669365b8970a916a0d72d49f1c612e3bc8516e508c083dc8796a16a50b4a2422858552430ce50b506b98a4bc31497a2e09f22e5a90621e35c5a859a2e2bae616a314f72322429e93128a5985b8669ee9583348b22e778459aeab8aba660d70b543c7b13e4bc4c50b07b13e8ca924985484f98112b24c655510f71ae908a38ab52430ca12d45748b9210c1524618ca1176542d457156524850b718627c28cd339430434c5d89f4bc5085584593e2dc4799a3022ad3d0619422a4793151f0719860b316e6688945c42cd310b33cf5)
(br 202
(k 9 16 0x494891ee4cc628a10629335649e95d2d29785a99e0d712e1e49309316c508f60da24c2d4498aa16c4bca58cd1426284d05b16a315150c539445cf527c2846288f89e98a2d8a885195a2d4f530c3d45a8b698a17656466a4a4f44c44186d0e54cd5d39c1ae3d90d25612615ccd3149319ebb9595cc3dc778b754c10f24c778d75dc5086790f1ed5710f26654c5a8cf0931ec1eca74ec54cf50a9a4a2d4498cf0ae0ab176a987b45c484a747c18a4c49316a494a28f527a24234c24cc1564678998e50b4a2a90aa29784784294e26c2d41b4f525c0da7a88523e2d4870629a627a5d9421de35c8f90f28cc3097176043a8ac099a28c7b8b98629ca58c9fab23049088b892a8a9e89096a24aa885a890aa211b2d42a90a3156d39c150cf0bb26646435cc52564f8ad14622e1312a4cf1312ac8506194e4f45848c99e45cf50d706d10655821c4f956628f509f38c2ac4945b10a5d8538538da38c2b88318a6187a89712127c5699e8f843cb514e0833dc2d51f18a1068793e0a2b0258490895a962b69eaee8b89186796a19a8b841a1e3d84ad9b1ea9984358b1513141de698a31ee25c8794e21a99890a2e979262ba544a28908c08832665754503eae69896d10f1334655163c394628cd24ab48668539822a29098148c0f2728ef242435470a710d28c668bb0e3484232a29821ca4344f5173155939c45)
(k 9 15 0x24a24aa48ae9255644ac92ad24f4b68b48c796b3bcae83ca92a286189f3942ba5498a14f2ec878e511734c7788f8e721e35ca306195d1a65384398a33d4b1590ac93e8a9252ba7b8a78a79de4341ee86aba13624d1714522e7a8ad0f712639d2b33581098829a92498669ce5b41ce7788c9664c55904faba5a4c50cd1ca3151f30423e9e96d2ba26e215851ea2d28aa421ce1c619ea192b454958ef6144547aab243d151ce3d54929c4556906b14625e628a488fa424ac4bc90aa25a8a49eab686140d68f9265a8e51ea4589588791623ed2921524c096a21434c33a4f4ac94e23ec098a728538cf2328aaba0570931ce19ac08873155d30a3e8524bb1ca16c718f50a70c51ee8787ba5e27c9304994e7786687297618ac08629827388a8539a60872cc9f90d2d422c5a99a3027a99ea782a4a3a924fc868e70e754447cab17311f246ae88faa223eac8f527c1ee9dac29283947790a146256729ce1ce62843d591de8a89e9ea12b51cc0a4a6187384990610e2424aca325eb68f50b53941945b49596a3d5151211ea6185b87398624c7aa7a16d47c24d19169083604e50932568aaba10e0bb29c61a5e1863053d19a62810f47d491ca1ce95b0208699a614ac9ce33c62aa2584584f503d285250b5ad)))))
(br 96
(k 9 18 0x13e2ec4b88b12f07292613e8a9ee3bca705d99625c314b70a716a1561164f99616622c3bca185f5492d4a7862916ac9ce11f2d42d43f196196539155b43bc1ce32d492d432ca7154870db4c52707b92639814f1de51a32224659ce36c8714e2dc25c4d49c988931f45b41cc4f8f75143dd3112e22c3e84f91509f3145b08ca8a13e314db16a65853898a6a097232a28a31142a48b98a09f29c34d174543e9260fa14946d6d1952da4ad150448fa9a85186292614e8aa6226613e95825ca73bc24d2f1954f54539cd7022ca924c5182cc9313a28c670d70bb16628c2745f39c5243e8b54bc8704b54f26c6b86b9ce0be5996e0450e742c4f14607b24c4f50b16f27a28c4f48b89e738739451267b872a428f94e24226a9382326b87ba3ea295945c2324c55924236c8b053a6247c86853d1f45ce50a4a3e4ac4ace72d49f3ac39439497035d0b4d42dce51ac23e7282387339c1cd351350eb27c2cc35a1e6594e12e1ca4d8e72ec5641ad351464e87396a0ef12f464989ce27d1530c1de4b82293e17615a7183e8d626a449ce13e6588b87d09b0fa2292618610e27ce7146328a4a3e08a2241767384f9ee1868f822926988658a99ce24c8f827cbb23e15a4988a23e93a924f5450ab16e25632c4348b05f0ca5c51727c27c9b0438964f493314cd)
(k 9 23 0x32c6186a12e2664ec6189ea4e9a8aa0be21c4f84493d45c17c5b89f30c0b74dc8f8e61f428ccd07d14e4f49735c335272d443477877873a1a6686183acb7079146618aa186668b54ac2ed4945419a9a8454c323ea888bac213728cb70479863353d04e9862d48f9a67a86d92f12f1ce5650f12e28c494f70e718a1ee2b8972cc0d639c24a7b8ba13ccf1465d813c4598a2ac315310c52cc19e728c52ec1b698a8a0fa0778fa628b62b273873ada2142cd4523e2848749c29c4b8870ac99621cb50a725e36c39c8f31439c2b8bb2dc2ec3e93e7588b8e72167a8868db13e3d43e96e24c4f8a09531263d4db23e0d627b2208b24c24c4ed4136c5d08b0b71f47a8db04196e8d90e2623146d8f51e416c266a58e65687791f2cc1f436cf52d43bca99410a74c44f94611610e7389d94624c8f99e16a514126a087331450828cb34c47aa5e2920b63d45096e908f703e916274242515174fc3c849d1721aa58a09ee0678fa7ba16659ae18a24c4b8cf10b07789752d1719e47c25c45c5150b1de4f8cf23eab88f8eb0eb42c62885877a2e33d4b61c29e7a91f18a93916142494584b543c16e33d0f1ae21e26c4f0b527c47c8709f10c9386291608b23c1ac4593e2cc4385996e51ac608b35c778b316d33c278970b50c521618a8f9161ce758a623c12e8b90b32c5847306516a2c27a96e0678e71cd331d618a45823cf545d710cf14922cad0cf16e19639c438b709b33c4f1421664ba1e9f8498cf02787333c22c872b439cf51560fa21628a449ea1163296e24a5247392b23e33cb508719e62a361660134612cd414543e91f19628409732c4f88a928738559963284785257132c38c65b02584434931530ba508ae830a9a5651f2d4f7334a9)))))))))))
(br 115
(br 88
(br 97
(br 109
(k 8 18 0x21e3bca30a120c4d84083a8409c6508304812cc4d89f88da1e21a72860899274830a114320c1ccb310138c38c9b1e4970cb1661f441824cb30fa24e4548311524e4d93a26626c4347d2d43bc20c9d2ec25ea189da56106838e31364b84983bc9d1f46584bc7d1de4d94633850c204ef28c8d88327e25c28ce529c10f54c7d0e21cc5189393a25c24e3e9425788d89fa0e29648c8d93f19638c6709b1761ac20c3589b19c26c4c9c617d0f031498906878718a117c4d92e0f5284af22c24c3981c5230eb41c8d88395a4584e8930868ce458af1f41153ac45927274832fc5bc2b472a362ceaf8b8abe59c56a362364092121a25d430568e346d3b11b4cc2364348a95e3341ca8d91624651891a6625d4711922a7788d8e54bc4047a83aa7a12e4182bd4317e728b1a322b517050cf54048d96314720458d0d41c19a408b8a8a3144c51509e89e25c51aba22a314275254344f4e543c8f)
(br 119
(k 8 15 0x57aae1ca2dd3324e1264ad0f10f2564084084ad0f22a49d7d087ae2ac88b89d14652c9391505da8a87a6a21e24e578a30811d22e4bb0c42bc879cac885b90f04d8932ec41ab22864ad2114324e72893892a1e13b494bb10f3948155c9793b08141c938a994b43c334c512b4847288c92b454a1a8ebd8928cd24e19a43cc528a09a95e558a113624c22e33a8a5d89589995e8a89394612672a722b652c4e54317626a2bc4ea762e64ece54340b65184e8a343c434879271ca4d84653b1ca454af0ad95e958d38a3b262dc5194b0a32568790722d23)
(br 114
(k 8 12 0x50c48d2b25e24628c4ad351768f8a191f49c47cb712b23e4985985393f15e9585188f14e8f8458b714e24c3ac9191e5f828d2326d0d11f041a6a26c49a8609355c58d4325e95819e5d89b11e4184597e4ac8fa468b84949e96614e8f89b0bd963604ae8ab8b72ba4581acafb024cc6715d4bc6746092f0358b722c5389713aa2a9695a1e1462ec9a8b747cbc93d2ce50d650338bb50d2312312e25625c7931454cb3a6227a17e26d3108123e2fcf52d51b)
(k 9 17 0x14226a4e84d4bb13a2bc8d12513a3e828cb924ab284c88d12e0e941c5b9062464d8bf45413a5b8579d25944c926314234750f503e8ea4bc6291f4ac3044b8c520c0fa5a97645450d0712f19cbb04199e23d2312e23e75875a5611f4ad4b09592e9f85b5471532ed2713f1651155649d13154459d2d43d0d15a13617646c8319623c20c670ea176568514ac9964348ca1e11a4bc5d875a3e2c648d0f4ac17c95886a1e41c20ccf05f23e43c8714e05f4ac8792e9aa2e4082ec8f9391592ae5049aaf28384e5075b42da55d0724e4eca5a0216a4d420d1b23e12e3349c88d976838c54f40b72fc5785795f4d456c17c934fc32c418bf47c2d45f8af51d1b0af48c19a5753f17e2bd1911f11b2fc334af0af4e49f85a9390a13352105b8e920c4992e09747c234af2ec25c19c4b8be40a0e0aba7a9a97659c4e8970b752d4518158c12e9a8498b7296caa621b2ae84d86589b06738d6313d4ecb509d176928988af27a62a1e958a390f26a2fe32c928af4ac28c92a3e19a5645d92515943cb1a0e26a26a1f46589b4ac7524e20e26a8f93f29609e8789d96326a52d2b1352da9383a99a495650cb0339967183e88123c3acb18bb16d335071360d22563e97e5a841c51ca107148c5b8d219a0965a9020e24c8989230eb12c2bc6924e334750338d23698a86852c5f9074d42fc4d4af0c55145150f23e9582b4cb13621e9591f11e4095912b3ac24c658cf20e15e5d82bdaf19ead86593f20e8fa468b91611f4042652b091a662027584d52b20248c4051f21aa581065f9d62b491a2a11e2328aa4e4e8435390a5916959273644d4458ab899a5621a8a84ac734949d43c4344cc9791727e47d2b11f21a4188a94543c1d69585ba3e9a92e11723e808ad08fa029a8988ea22e92826292853a6aa5a1e0e64b88093521e9389589aa1e2b515304b3))))
(br 117
(br 95
(k 8 15 0xa94ac29c43a6a48426a9585a8c610672a1a2661ca2e85aa6a286286a395748c9f09f13624e4349936cae8b529e11e999b61b64cd2112b1ca4852307296550c594ae8e548d0d08328e4cc3992327c2242749f10e9a8ea09d1f44cc4e9b6264ac96606d1769182749f20c16a918c616a29c8f91b26a7284e8b91ca9982e96607326c5949d0f20ea478478939664c84e9066db5211b36c3992b17321aa388691b4d428e41d0d05349c8588387324e6d92b26a28e8daa629e14f5749393723c29c8c973256ab8cb10d2aea388f88f4e45cd1b48c39419d352cc8b09910d22c53cae8b52669a92109891622a4c8b527c22cb30449322ba45845a6223cdb04115d4c45c85a91272aa213a13a1cc454792624f84f81cc9f1f44796a0fa27cb308f39427c234448e60b61cc59a56394a909ba1a46c398868a924e42c790b2a9e29eb99372ae5049c95d48c202938e52cc46c3c85a9525752b22cb7)
(k 9 18 0x12f22e53c4bc9715e08f2566d917264674ac5d96621c17cbb1f45b81550129c4788351447c1f50710625699895854875404a712b45c4acb34d4c105f15e8a813d23d0b13d2cc9891b08b47c4f49891b14b47cae8a929c29d2b3040ea4791f21a8b9ca0838972ecdb06b2621434f41548929e4791f136728a92d45c86d841cb714e868a904da1a4f48310d1164cc9195e0b736c25c6094e1232a62791621a5782665789654a5609715d09741c8b48414e5786708b25c4c83396a86846c831565489f94325e21aa79b6a3821a27854a5e47d2b13d20cb312b15e2dca984589312e1164d8ab02595257a4215949c4992f2162ba8f9660a7136858459522a69189792e182959b611647c9585ba9e29e5383c96a2bd0d40415e15e459361364184793221c4ac4d92615e4b8479561331ac23c8b0579164d96e286286859172662364852b29c1364f50b10b26453d332564bcb30a387929d1f394c50a70b50a747c225434045992b08b4c45651705988a4ac1a8554642d453a0e16a0a319c5093341c4491723e2cc4d9762e49f09785f26c4191f0b721a075242458f723d3914714710610648d0d22c5442f89ca7e23cdb11b27e5494e21a4e451c4088353d71048c499161822464590610648d0d29c2a4458b725e4b8810a725e4d82647514e0be419b69588593518717148c2d50b28a10b29d1553c8b8a19ea14f5c51908a8c155c1acb724216e29d0d119242a19174ac54c418a9a7251c95895a6614e51d430b528d0702594e51c5149a90624c91a3e4f86d90d15127c1f4c122e5d99a14f45c47ca7a562562ec47c8a93a28cb312b4fc10226c4988d17c27a1a21a2b648d390b49264f52b1062424ac4ecb30fc2be959231062f91614e07329c2dc7d4045d8832a40f548459a0245c8f15f25614157d4324615222e3c90628c5cc47ca312623e9191629e45d0706724e45d3327ccb))
(br 122
(br 103
(k 7 13 0x8308f38c5d93310103e976918409062b51748c7194323e4fc2050b12108142d71081123484a3aa6044976514b8a468b848c71aae2ae9288b907106858aba660fa4e8a74d49f0bb14620451d233bc2744c89a8fa1e440842c8116748c29d352425196622e47c23c11e13aa1aae4184d84e906a084e9592650b08b29c28c42cab4cce5)
(k 9 19 0x1161525786b08b95e5084593311938c41c7327c41c22c519de4e8970578fa284930890e322cad05f0a11743a89d02f8ce3e9060fa0ef146188612646d8458d225646c5590b1ee4cc9f23616e3988391e25cdb09f2c6519020ab27c568bb45c13e8589f9262b44f84f9165387336c20caf08b91b20e20c8b12e2bcab09f09f3bc8b87787d11627d2b2ec27c5d877a3614e6d96e28d350db20e1631168397647c36d1716328e8d8538bea665052b48445c4648596e0db23c3c94e14f23c4d836c8f1564f8fa13e1cc9908328c26453c999069581f483234a933420cb30a907907d4840a4509024f824224c7d36c4388907d2a4bb1ca5a827c4506d88a4584f84592326646c9d484075484db14708d4048b2bc1b623641c8b916ab89313e29d3509988d845a6a0d26d93a0e6228e21241f461036c8b13a1f4712d426a3895a04faae9a8ba13e1b62ac4e84922c4d8ea024a2e458b3234bb06709f0be236718fa29c11aa389f2024c83e8bb0ce27c8094722c3bc36c47a2e1768d89905da9ea388ba6a11e9993a12113136c8391626446c8f2d41cc08b51c7d20cb72a411650c4183594e4cd1b26e4bc9382ed1b1265044949b1669191f13314348c50d1b0db23647a2e7297e13a1f41763a88d0a44ac4f8a30a336c2ecb311413a4ac8b17611629cb30349272749f04f28d3510110608f404a30cd24e4f8b509d2cc2465f81f49d27cbb48427c2744789393e6d921181296958928929164cca099a13a27c56a2e0ce5a90229e11645427d0b0bb41c266859022f28d8fa0939023ea2e17e22c2fd3306745c404a712123c8d17909fa324591708128e3e93a1262ec8091709b1164f52b12123cb52a4cb))
(br 102
(br 79
(k 9 18 0x6d85186c8fa86857499aa69585da2e2461f50f15d48cdb28621e77857523065a1e54a560cb5751f11f1792a4988cb42c4cc42c7d20429eab8a7256838918cb45d45045a160e354c41c1750d55c21ea9a56a78c8a6612b38c8586938c8391608a36895a6607943c5b0ea21a092859ee10b114718e65385590d12732d174d414e26695a16266839171545940d434a6a14620e45d6526a2dc6d0250694d45d08b84ab880d23e82685d224250db2e23ca1a2041461746d0fa6546b4ae8448ba40829c83b0e304266838a72ac5a52b4d42846549a8f2b88aa13210b36c368f22ba32c518fa1411f43ca8e2b2264465475c42e83688b0db1e50d05c8d22b53513104591e2b43e8522e4504a3204454941f428c810a307d1072ad674644948c91713229d0d05da1a28c094530fa4481e44945b36c8f09ba4a4cc42d4f07d4ac1e4a74c424c3e82ea2e29c478992840ea519968a86088693126e47c9591722c10d22c9596352ca88e610620e4ec6d820c8105d38d0b0e324c959170a99c62dd2322c23291841d0b54c41d0f25639a7e12642c8787316c25638c54cdb1cd3304d9b611f22d0b26650c2464599693885849c8b36c5592e123256464878ab1745b95e6282da5e45d0a45e4b713724a50c8693604acb75c479102c885486b0f2988408bc8d2121174548fa628718f721e0f23994e069174264e328428c5593323cb5)
(k 9 18 0x448448449463a8790a72dc4d47d10f2641f428c8f12e14ca110d2243589b10d1f4bb1151414342ed2520c2ec51a1e21e1d53f097146455350b516e1363e8499962ac43a5613643c498ab09b32c21d2b45c114ad2042c68d85da4615a6588f9261362645b88f08328c1f449c3156316347c8313148c114bb38c0ea4799609b16e5da16868bc82844d96a5d83e8a31764485d8918bb19644a720d241851c8931521046caf38c8588f9562ec1c62be2f94e20e26a8d95e156298fa0ba205170a107529ccb04f15e5b817c21cbb4d4579650bb2d462926959160cb20c20c1751b11b095a364195e25c2fa95885ae23993931429c1465388da5643428d9120c44a6a0ab20c53c959961064d8a34543229f96a0e614e8588302787324c4348f32c073174a707d10e6088f1352bc23c4988332ce308310e2245a91528d0f2a42dc28414c890ea1f44584b91a14546c9b2ec26a4542251b2ec9308da2a176929460af11543c29d3527226a5694624d23057a7646c46cad89b43c29d2b13512626a5195a14e3a814e418ba26c1062291e12656a8a0974d425d252ec4e49590f314e33bc22a4d88a92e1463dc5b94f24e20e9f84b892a0e53c518a19ee1ee28d230b749d4720c11e4588a9ee0ea49ca34e426452cb187326c508ab1269586294524a2a64d85b05b4541d4a312e13228c3bc971631ee4d96e13625d2b43c1124b89307520c2247d2ec1321464d8751f44b85d9161571de878879360ea9c851a862ec26c4f4991262a52b22449428d0f28443c9291e578204450bc92e23c08a47902b2836a8a12e8a85ba6a56823c7508b8ea224ad0fa15a58c8b13f2164ac4fc792a258c2869f9ee23c83056916242a385692e2c695a3625657823c7511520ca329cdb))
(br 87
(k 9 19 0x485331232364d446d33071a1a9289f8458ab4349991b10f2369a96a3944ad1505fa2a4945a9b698886846c284db0bf4d52525624a7283e9254cd3112545cbb04ac62a6648c86836d0d2d5315b4236988a09b621e45836d311523949594e1462ac8d8db4cc8bac612341c9585d8ef256a08990bb46c1768394107d28e9595610715743431539236928a938c38ca710714646c718e52d42a438d3f1074d4908e54cc22c608608ef2245388f36d3b090a024343051721e0e622c5fa1a48441d350e54942fd1748ca989188ba4aa189a8419de395330ef36cbb018c4d55317420d2316e0fa6d97629c2a65f8728bf48c5c9369584f9171164cc6d850cbb21e434e516a4988a8db11533ca318a0468cf18a4055748cb18f706295348d2b1570a90ea6084fa4a2e45a84592328e628db43c43521027cc54841f4a92b618a778ac89b43456ca9a6a0714353b1252ed0738d4f0ef0bf48c2465f97622e4181f4bf56c0ea5f8bb50c2ed3b02987d13e5d88f4cc4ec9995626a4545a94628e1de5da3605b52122cc510d4d44853313212104b0ea8691b22cb538d27)
(k 9 17 0x4b89f11b2fc22a5487514722cd914611b1f4458752ec2ec2fd233944344589f32c43c2eccb0ef46c85a4a0bb4344350f23627c4fca910f4542365f9151152ed2b0bb19e06748c5b93f46c879ca418728cb2d43dc1528788697e454b512e11523ca31ca6d85380ce54a9615748c418e30e6879161ca4b8918a946c21e3983c8858672362fc750792a48b0691f44b96a628598ab09f32c458629c6141116598b509f4fc908e513d1de4651720432c1f4aea1646c28c404a791671855d3d45c2fcb54d421632c2cc8b30432cc50cb27c32ca30b338c15259855cb322c658a316a6782748b1c65f850ca90a32cc728b511627cbb48c1152ec7d1161ee8b8598ef1413943956510f45448d1733c504b71450678fa8a8869433945b85d8a38bb22c8597e19e48d1720c2a428a91a2e43490854a2a6585148b17e2466c8a316e4c82642b9161325489f2d40b542c8691922c8782465a90b2fc2cca1952338e514625cdb11711b0d28091b56ce513e485230ac89ba462cca942c2627285736c3942a50b20c719162ba2829f89f1660db2a4719160fa3c8a1a2e3384588d8db3949715313146ca18e30349166d8972d4c526d2709d05993a92853cb34d4276368b308127c9584ac4093e2cd452420710a6a7813a91aae43c9591b49456a6a09f4d495881166485330b1aae0e20e291935142a28931232b29286745cbb18505d8fa216a793e57446d3521a21608a4d4569768b81f49f13a9285d89d26a599b21311f4a308f8e22742ec9997e1232fc4ba2e14653899394264598a7314b9))))))
(br 52
(br 128
(br 98
(k 7 14 0x5586196e24e24e30422c919166d9d65b84f93a1b6304ab09385faa67598e4c8a70759160db3acc10db27c3acc712f12331d2728428422c4387d1866d8e92ec284af0b70c70b736c5f9d627c5384d9762bc8510b1232164585cc9328e979670bf52c24c24d0b11732c42ccf1e417e91891aba4389f92b28a4cc26eae93117d13f29eae9d68582649b2668784c4eb48c6551736ca9)
(k 9 20 0x13a4d88b8ad2bc2bc991d619514e7585f8cf2bc5b5272a436c524c111a0db3045b8851864c8c726cc136c498cf1092ec5b8458bb2fc4288708549c16e5f842a7a06542cdb25e759521364246195a28417e2ecdb0e931c1ac5685691e1e4538b89271f44c9820ba3ac0fa638f218e9e87197e0eb24c8708b10721e21663a12216758849820bf424bb36ca9115450eb15e16e30c284284849b65d82e89d17d2b4c704e92620c478b714e1b65687591a60a8a2a8750458bb12609d2fc6b8ca1f42fc6b90e0d729c35c7d2dca915a08d17e27a6b9526584e8eb31c1ae548c706515a274bf2bc1166b84f86d9ae6585649393a5f85698e4485785d8b735ca102a86d0af15d33e879b647c459421d24698608b1127581948b35c2845483e93113135c50916a78234918931b63e95e0af1f46ba6615e32a36cd745c2ac4f93d29c38c8f8ad10f36c4e88d0af0ca4598660a6a0671164e84e8db32c6785698e26a1b64e9561ae2ec2ec9f09d31cb704297e2dc990619160eb30c106a789f2ec27c479166d83e89092f30c24c55a2e30a4850931ca10b712622e1b65b91e16e4b87b8db27c27c9b04d98e558a708b07e4c420c539b65d86395a26254c0e4870872b44d48d0851c6a38759322ac132a388592327c4393515a4c4db08b0eb1ccb72fc05f24c479ee4f424d211352fc2fc2fd231264f86389336c24e48c8b2121f4b714d1274248b956659527a848c4f8db2ec224c7021912578930bb1961326395a15a5b84e97e15a3c83dc9796e13a0c212e4e99626c274ad36c5787b96709193a4583088b13a5b97e08b08b4d44397e1b63e84195a26cbb14708748c8599e27a26652ccb1b622c932a423e2dcc712e2ac5784793661857447c9f3ac9985b8ab2649889390f2bc1f5170af1760932643e96e0fa549ae17b4ac2b5230ad32cc3304e5))
(br 96
(br 114
(k 8 12 0x4cc5c875a469b85d8db50c35c5c9454ac32c5ca3e0db53c48c574833ac54cd70ab12ea2a4a12628a9598615949c35cac95e30ca28498eb26a5ca7a18624c24cb50c326430cab09710e3dc499312a42fc4389316e2ac448b53ac24c25cab132176549728d824c959862562e4b715227c2a4af0549b624cd709995265a1e0b70b74dc559d620c359430bb0a93ad1f1962249f12e0bb36d4f1521b65689988359c4992105d9729e9ae1520f724cb94ad0b)
(br 138
(k 8 14 0x26209f4c4d719a262618ef13128a12625d5d13e26257a56186114408af49442c718cb53c3bc13e9895a13123ce31121d2334908db41d950db1c620413a6d89730c14e548c324c4acc70bb12619ab193ebf853cc70ef1024c49098615e1564099a2f20e31763e88f2bc989521261968b8c335c12e6b8ab1764c42acaf27c8d023d0f4cca0917524cd08792b3bcc305599a1026189f1b68386d93b0cd2045149f15e19a30c71ab292866a6e0812ec2ec9f0779762e29595ea782a46d8ef13e57a62a9830d7315a1ae2d461a6222ead8575331c630c5751b26213352461953246b6898ab67786b8439c632d4f1630ef2ec27cd74dd27)
(br 98
(k 8 15 0x1c61767785b89910e6d86d98e126093334db1064f86d99613e24c35c8b07d21c4c8a72a45b4c2a4626422c930bb54c4cca0a565480cd24c8b14d2dd2b57414e4983996e25629cab1b429c548ab20452410e75a5613222c8321e6385790f1ae1165d9de10e2867590f0cd2ec9884cc9d10622c1cca90b7264d736d1b0cd17e1495745251b15d204989520cd27c5d8eb0419161324789e88b284264a91260e64f9ae6d89f8408a943c36c204cd2ec43c66a7a16e4ccb94ac27c9598e8584f849996152458e30e61761d24bc75aba4f420422d5d3342e4a94ac35c24d2b1d6a982eccd10e2acef0a104caba5b8ab07d2ec4f84c99a0893347590216d22c668a98fa3aca936d0709f1963ac5588b13336c1522045397623c3a8b8a1e15e49c5c93e9185c85d92b3ac5785753d2b23a52720c4bc2a4d713e2ec5c4ca9592fa668758bb2bc21e278bb13e2a4b924d17)
(br 146
(k 8 14 0xcd15742c8d8eb15e3a487843d5335c48c25cb914310f2e55929e2bc514ac99a1767584097d2d2574a79ae8b88390f08b52c5da16a989dae622e4ad4306697699829cb915e23c5f88348c35c2eccd32c2e642d3513548c42d5314b11e35d171174aceb27c50c3a8e31712120c31d55d19a56414266a6a5153d05c56955c1d430d6959c52d5965412e1cc5d8718c3176a48448831b4224848c35757d0d71313ac5754f07d10643d594d422c3e8718ad2044508591e1d6448478bf2741b4a11d44b08f15943c9185da1221e4483ac8919a8382b48393e2669586ba1e1ae5d8b88d72fd0b12b08f43c5d9c6a99b60cd10f266849120e625c9d12b22c3352314e2360e627c4199a4c44ecd711b28aa18a989713a0fa46a6608920427c45424bb05d95629c56884887ab221ea79312bce30ac8732bc4e85091613a234458810e65d92309d1025a4a730cef)
(br 154
(k 8 15 0xa91431732be958a29de9982ecd71d61264842ecef2e4a70a715e2ec29cd722c0e67191f19619695986276186958959d649c31cad0c72e422c6d9ae5a848c8b14e0fa438cd29610e53a9e718524bb1269982e23e93153cdb0579c65a89e8cd32c14b4c44c49738c6b8a71de19a8f85d8a72f69598687812e3e820c44916ae8ea1d62ba6b8b91941f41c624ca915aa788a08b14336cd72b23ac0d66ba621562fc639725a85486b91627c6682b4418932a443c9f2e4a718529299a161720fa2e55d0ae8a922ceb08b2bc17e4f87d15624c27c811529986d89d1de13a1d48b30c24c176ac9721de618909d61d622cbf17933453c9d9594f453c7529c614bc86da7a5aa0e32a564619450c31ae468a797125611a3e9d61ae5156919a49c564be83ad5928ac28286a2b0a564aeb425a4b912717123458c618eb56415a61a8a1711d4569273342b4b95240bb5dc654c335c2bceb0cd53c43d594f517)
(k 9 14 0x45ca713a9589590914e2924e93e18638cef0991026d8618db1161165ba1e0972040b64088b27c5389d2ec176b88469c62e45395209f2fc524ab14e1de5c83e88b11e4c4498a72a413a5d89393e1de5384f877a1e42c7593e8b87789f2ec639724c4204574be97295b520bb17ea982a5091493344e8c312c30ca75c44505d98611e25c5489f04548c499721b6126618a922e10e12e4994e66822a12234ad0eb0b916747c478a11d68b8988ae9428485b84e9560da509861865242295a1de0f23dc4393e22e4b8778a113e5d89ea56538aa07b95a4090f08110b1cc5f5431074cc3ac932464f86b87486b8eb4f45f86ba96458b90931d64fa560cb35c35c35cc324e4586b95e15624c9593e9084f88597e0d695835a1e12b24c43996097186a489915e7184095a638a4885a6210f49ce326e2925752b1311275255316d14914248425cd71d440a7a0d74c483898aba24e9b835c4495d4853d65411295907081292a984493749c1753d10938d8536cb5))))))
(br 144
(br 116
(k 7 12 0x3dcbb11531c2ec9a95e15e2ecb90579422725b44e48d08d52515172126204453342bc9d05799a22c6502ed4f2742753b19a30c8509397e22c8d99a2e49397620e5585d99605fa364ecbb13649c5798e08b27c5d8cb09a9164ccab35c14e5785784e97622c4cc275272dc4b85393e2a62365d90e6b9b60db10722cbb30cb5)
(br 84
(k 8 16 0x2fc5d9d62bc2ed270acaf2a7810e5d94e5c8758579721d68d9274cc06ba2e388758389ae458ca1c64dc5e5071f45084e8652e41722294e9a81f45f8a14242e4930fa3d99a2e4e30cd1722eca708b2fc58c84a0e49c9f0839169c85c89f0bb29c5090e0e331c5d92726c126b694f10e26c5d85ca769583982e8298bf2ec54ccf16e4584392e6b96a15d2829b850ada0e2868ca9272da564574eb13f20e2bccd5e43ac578cb1ae27e2bccd53c29eb695d19a9581f4bb16d32c6384dab23ac668284538ba23caf5251508b1261c621c5c9390b54ac7114e0b512d2148708b14221cab11a5d8b896935c31c4e88b10a2d4668328851c6274bf1422e45394927c2fc31c4f9c62ac31c4599a2e49c8d714e4785d8b511526aa789a96946c11a9ea125b84088bafa1842052707d2345f446ae24e41268b94f5a411c45c8f1ae9e829d790bb45d3532cf5)
(k 9 19 0x728a693d0b73d4bb0e525c2ec730d71543d4a68ca0d712720e6da7a13d1ed6d17d56431c6ba9a29a29a9e9ca5a85d8b72345f425ca696a1d45799a1864ec9385d84e96e6b8cd0b71361ec12661a720f622e42d4f4f5090cb24c9d9271091168f841d7311f4f47198626cbb05d29e30c5b857a7695841c3d99a2dc6390915e49c9f0bb08121c26c20430d070e64b8a79162bcdb0811365b89f35cb50b512620e6184f96e32c13e6689d09d15eb18f72ec12626cb515e45c6198e8a827431c4f9165583a89a8fa2341567791f0ef24c5d083926a789c87127cbb02eada5c4be96a19a4786d8970a71865d86198e12e27ab48a398e848b52dcf52842746b83c8cd2046384e84acef10229e45cc70bb29c850c7155850a713a1d62a8e31764f84085d93e328408c309f0a713e5d86b92e2bc7b0c31264284d849a562365f8e331cb50bb0812149c8830b1a2e6382747116a4f8b73d413e48c64c930d75f51709b2d445cab0bf4cc4ccb709712623c55c22e9e8f62fc5a52b274c3394b9)))
(br 152
(k 9 16 0xad18609f30c4f9164297625c30cc70c71e431c7d0d714910b2dc55822ca4a1648c9f26c22cc308590f26c1363e92e0f2499b65a88d0ad0e50ad4942fc8b26c3e84d9866c85d84d95a408728bb24a8487a832a409450f73d4c70b50a9b2ab687524a51431c6d36c1ea6d9decc82ecdb06396e2ec61a8aae858cc318e8694212b46c46cbb061a363142b4b514f2ba9598e27c0bf48c5d8b530c5787b9192ac3dc970bb2664f9ca0af14926a638a738c31c3dc9f2ec31c2d47930c1864d8af13e72a1e0810c71e42ed491453dc9f42c2d415e5a8a72b27587b95621e618558619ca1864da5e18e1ca42849a6a1265a97e869721364245789a9ae0cf22c558b531426c26ccb14116a629ca12b1741744ac932ec3147a88a95e7185d93618a75a5e0a72125b85399e0f532c4d95a1c65785a97209b2d45689ea121c66798e0ca3d433cb535c23c4d84d8af0cb15e9986b93d29c97926628f22162120e65597614f1454248d16a718c50ab33c4d47b07a8b538cb7042c83234a70ab26c3ac99855d1948c8f8658eb17684852d4342c21a728b518a38d5916d17438cb716d1c438c53a6a4f97e5c89f09f53432ccf16e09a19ea6b6a1c6558a493f19e2e95d12620cbb0bf2ac1262285d0fa6588d0cb534e509308d97e4dce51c60bf2d52b14eca85f82e96a13623ccf1942fc3aca71762d465a6a09b2d45384d8fa2bc67a2a15a234a388f0a72125b85b89331c29a8493e19655846891af227cac94913f26a5b97e7a9ee22a1f47a84987186726c9332cb511526a1425a93e1261ec4f83d96a23cad03e99627c24cb52ac57812e7a9962127188b2dc1365689f29c2dc8a89316a6b85a8a72361168589b2fc0652162165a97e458848ae9164d47d15a20c2d44248110920ca10ad24cbb04590b10f3949b10f216a785a8ca90221e4997d35c1266b88f4cc13e478758f65384783390f15d3949b1f4c536ca9)
(br 160
(k 9 20 0x8b17131c36c5584e97ec08af06db025682b4ab1843d4164e54240ef18ea3841a5612e6ba320b74649f15e2b4cd08a8ca981314991762125691210d2242256d2d411631c5a84e8b53945c4bf18a4c82d509112868e22fa3d48113d06ba164f48390d5e42da41cbb0d74ac9e86d89b38c2fc9e99e1ee868e25242f2a78498ad13a33c5d86690e19a5fa3219d42485ace0fa3ad2b5144dc67427e6b8db5f435d5d4648684dd8d086ac619a6b8eb6546354f0b3a32a2af231aa4a2a15d49c6bb2a5b4a297e0bb4648709610e23c2f29393632a6b9b61b64988c8eb0b6a4e4d84393d2465784588735c464931042641ec413341b6c0a922924089782e9ae3ac1c643a9608b25657a7a2461d6a297e25a3ac6053d16d49c4dd1536c7131423224e9b89b9d64ac3ad0d276ca93d29226e4ac7b92322e46432d1b1194ec1b63dd190bf48c9588ca2e42c42d7921a75b0217e232a795b2ce4ad4502e94d2ba6253d424e52a42a42c82ca8a0822b446c8b952b68549170b29e91510939413a2ca4a13e2742fa4e9ca13a628ae99a0af136628d719a1f442866a8a13630866a2a54a3204d98a2dc6b8c34646689d204d9030c711271ae1865fb2a0d7434612d416a4c885334408be8434b56549d0b71b6275450418d893e6686c9361762d4c30b5136117204cd6041868b907236524af057a2e9c98a03090a31c2aa8a0b549c6b85d99a2bc452b4e9)
(br 184
(k 8 19 0x33c5a8bf1150e516a8495a31416a23e33d0951c9a8870bb15721cbb2fc2ece518a32c2bccf48c3d4438eb4f40f6a3a5e18a49827c4f4c713253cf50994547287189b2d43ac4590932c679ee17d3d422e7ab2a2d4464e522a2869a89aa562763d53d0d7314db2a42744c84398a2b44d85f93535c3950936418a6189d1352d44d8d73a42741ae6287116a1aea48a186b8629ca1f48aa320e295865a927581f4c71ae29c5b8a496a7a95213a13a8c98613322a2d42d51b08f15a8b9526685583c89a98656835d252743346189d314e907a8e516a3890d24a8490232a2ba2a41867491f654b5195514574168aa302655250b510b17674a6a0db176928c713a5145486380f4cd2a4c09392d53d019d2b1174f5950cd27a5a98a29e2ba62ad21d431c4e93512b2a43a91a16e03745cc707d2ec5a9ea508196508568bb16e292408bf3d43346588a39410e508eb1ae26c7a96a548d913242461)
(br 80
(k 9 17 0x4093d10f02ea7a5b438c8ba9a2c96a1b42ed5d0a696a86862826c872d42053d0cd06b52c5504096a514f72e431c5d8498bb22c3383e83d1852da27aa19b60b50910e12624ca59162bc8d99a16a4389d08b849a1e4591b13a6d98a22e36c9595d2927b85a95d27a534be822c35c972d45d28a2744684a19a1967b88b1ae9a95245430c868a48beada176aea2a08d454550b56542e42dc6d9aec285c8cd14930d4509d15d154810810bb1026d88d8af116a4853cd715e334619de0da2d49f0d745c86a4a7481ee2c98e1769289e86d21a574b69b63a88b8cb169292668a71166686693e21c938eb09b2ecb502b4b525621e9e99a9a84088716d19a8a897926274d713d2da116ae89e9070f62045d86d8cd27c4996a2562769e8af29cc50c519a1765393d09782e99a958bb1362b49ea2e19699a8a1b60c223419c7d31c2d4b73d412e27a5a90e27a2a49d15e24a3149e8a5a6a18e4f8f21321e457854a361d64799a06d1022a8264c73142d4a908ba567a862a1a4952f02aa8a494f72e422ea28cd13d22e41c54cb51173d4810f513d176a68ad26ea98f509eaa69c897a8a63952494514549850b4902929de27a50c176a28b51ea40821c6ba7a549b61b615b2da63a8aae892897a9a86a1229a20e18e45d1f5740cb31c4f90715e9a84f90f434b50ad21ab6861446a922ba6390d15d4d49c8a4ada8a8604d71722764accd13b30d253a5a1)
(k 8 16 0x759b63dc45c8706596a35c2d4cd0bb51435c6698aa486b8524d71747b9361ae05d35cdb0870e536c36d1b13a758659ee8c84291b0c527a728338a5a361867285d84295231c46d3511b58c968619353953d0670e319cbb12e42c9f04311719d6321e18672ab24382a51b11b45c38cb533427c678b50a92ec214c709b394539ee5c8564be96a1642b24f4b51c42245a9ca8484e85d90e2345483989f04f4e514e43c8509f1563393518a194872e42e85c8e30cf2ac638a93dc08a2142a8f72e4cd3640853642564f9252ec639722342ecad12501949f3dc8d97209f22cc515a6682365c9b21866389711618e569362742745c8ad35ce9))))))))
(br 76
(br 128
(br 109
(k 8 17 0xa90eb06b952328752fc35c3a93a25c11e4e96521e61850d0931c21e4e84e9160bf35ca91850c3594c116d1821823a9592123d4af0c310b424c74f431c578b316e428c50c110b2fc6184ba16182879ae1864e86b86ba1e3e8878c321cc5052c3150f2a4d71ee31d6506baca3a88508b18e4d8215650ea09d604b687d25e2ba1f4b6a0e2b29190d31453c95a8a7581d460aca6142a46542430c27422ca925e4cc8397e7aaa606b8a91943aaca12f3d4c318e214a307594f3144e4c306d30457823ceb0af35c2bc4e98631d8103ada9674a498d15d5e40c5574d715e30c63b025c4a095921a13618a6b8559820d6578ae98e16e28c57986b28fa14342c22c4d8c1256878c714f1367589598645d450c33d421e618c7424e5)
(k 9 15 0x1273ac3ad452123d438c578cf1f4518638848f50fa28ce530c3ac0b25a98e3948685a8590fa214b30214eb49c3e84b98662ab20fa514eb2126085649b0c73acb51ea1d66b842cb533c21c28c7196a434bf04da1604d9caac8ac90e2fc979d66281ae5a8c521a23e639d61ca5184d9c6a38ba0b30b531c28c63a162fd0918a4cc1ca598a598a6b8999ea15e9582d4b307516a638e521a11625663a3e2ae256a5862a1e16a63a2e1ca9998618a43423cc711f10b0b347d4b0c13dcac9ca23e0e547d4b1165648398628ceb24c30c30cc71ae0ea7590903a9664ac62875842cb5424c70628b50fa3d52b18e618b21d62fc6b95213a1f45a9094344ec4ec0f22cd593ad271ee21e4f458cd713d4dcb38a342c30d1f1450eb1f43c8f74ace52dc16616a4d8868868ea2d44295e16662ada13a182274518ae96a4356d30c1ee14f31c86a4e28d6d29675849c609ca11626c29ceb0e6628758e50a72745790a1ca24e1ccc715e45c598c30452148696aac82a5271461d42a46290a166146758ac936136579ca3e8758a303896616421ccf09b2a4868bf1465a85a8ea2ce52c618619467289f8b50ea60a120e547c45c5497e17e55c51861ab65986196e07315b52c9396a3dc26caf0b328ccf3d523))
(br 96
(br 114
(k 8 15 0x10e2ba4f50b2cd2704648f53c24eb99660be2bc53821d5d2cd370c545c46493a867588d8ca204a310f2cc498518598b70a716eae89e15d24a8591f52ceb0eb0519ae5395212629e6d92e06daba598ab49c30a59ab224a2a44b9272bc7d07d07d097464a716547c1f45651924cc312b061a3242cb310f29c36c4f46c96e3142cc930650fa2cca90b329cd70b307b966938a723e4ac3dc8f959574314539524bc42ca7a9675a8a02986b0eb224858da5745a89e1461862ba7590b256278fa04988a3dc7d25c4b45e4450452baac8a3a9a48c4ac4bafa328628318ca53c9593d1b42d87b08125ca7032a16358594812242252303d08a49a96087314978598653dc2ac8949cb9)
(k 9 16 0xc7314314b90b95146186d99a19a10261a2a109204668ea0eb1de3285c98a1028a857840857ada146669b63ac36c8b0928fa454c709ea4a848ea1d6314a91251231de6186d8939de5786397218e758a919d47055963334a7861a76097334468fa5144f42a44099a41830c8321c2ca668b313329e4f4524b55b45495e05b99a3a8833ac0fa0fa4086d0ef52c670b31945a9729585f8cd1460754acab0c50ea07518a8ca4e6d8328a14244acaf0358ca2d42252b18a48cb90f70870bf90e6287549c1d4af0195592e545212598a18bf16645c2fd1908111248ca3a3e19a45c6d8a941c3345c89d4ac4fc8b92b29ceb27c3bc8b92b36224aa884ad5159462893a2a24e2b236d250cd1d4498494c319a224334495592e42247520449d150b92d5c1093aca49410e93893986408af6641665a8a3040ab292849a8a09ea16598439c69382e57d28a29649852c3291516a40ab222aa39862ca2568a82ea4e494af0629c666818a2d4b321c25c455271261c64accd2bc1d4939866da9211f24a4ac9e98622aa7845a8a0fa2846299a0ea84ae222a49c24e3e98a2bc329092a50f1450820d60d60b554cdb1145ba16364538890b709d166166858a75145189e87d4f5091b4b895d10242d6536c13d36d452a4424ae8b92d4650b924c29228440ada22445c54c9322e42420a7a4649b89e85b90285828c891944e9b60eb18624c4594b54c9ea56b28ea0db2964e83ea1629c4ac52cae9660fa778ae9b65b85c90214e66a4a1530b742c8b0a924c102a28450ea0a1152b68ba1042a4cd0b71f4db314d7))
(br 160
(k 9 19 0x51d811ca314ca8825141d42ca3aa921744289f3343348108b8c55c49283157142c16e209ca19aa49076441ca10e1c4c50c55b45a9ae0e22da394413ac3143151b49c20e6b8bf0b313638c8724e25e46c839d6a28678598bf104af0595492b4a28c5082669520750b3574411ca166408b7040ae222e7282049596e2cd0b081525910cd020aca33c650cd26eca846cd71d628652527041334c50eb24e4288394f24e33d4514922e434e52a47d1ea0eb31467848ceb1465f8758cf26c2745f95e10e2fc518729b6618718cf04d8eb08735ca90a93944098a1d64e9670eb3dd4508504e8cf2a42fe9398e30d451271d56d05196522a5149d0c50f716e2bc51b027285f8408c0902574e536c3952f0672fcc51462dc48c48c8133c33cf7087274a91f40b73ac918979864ac9d3d40831751524a1263d44f8da1714942e24f8a94547d099b024547510a12638c678a904595a308d751410a46c511526299a8c8214832561566689f0db2b454c3dc4ea322ce8594f0d941d45059a1646c6186692b4ec46d45494102669270c72dc364b313a628184cd2d4e906ba7a0b718e22e6182e8c315a31d1b4f460537061a7aa19ca27ab699d0499231945b9476d40bf58c4f8759aeb28cd4340db35c2cc8128e2b53d067a2e4fd0726e1ca8696a16d20e20e868c0a6e1ae51c59c389b69e96aca81ca618619b633c5993a0cf20423c6b9ca36c27a408e530cb5027c6d2745a8a32fc204cd06687d12333d912861b6ca92d0cd286b6ae27a85587793d2b42b4594cd2bc1acb313d26e41c77820a1a5b85a96504d96a5953d31c7502dd4f3d42fd5b51509)
(br 168
(k 9 16 0x33c9d895824d6d10443443ce5102ac98651416e20893102236a29ae10221427cc50ea6682bc2d0750bf1ca16e599ae33c33caf16d2ca5144092530c9d06b8da195494ad1951d44294533436c8d90f11625c4aceb097394c546433c364518b530c2d462936186a289284e8db12ea29ae0da16354c2fc6108b4352b10b35c2ac5193e669d21252bc4092b010e36a4a28895902668a310f09d42cb502d1850812b2b288a8684090f21442c56461a1e1266b84b94951443c852cc38c2049196607599a408b3434c50c53bc09b28c43d2f30c4bc8f9d648c2922468c986438a592b042a1e9792331421d0b1ee729721b63345b8598409b607a27c1d44356d20459b6a1b6b296a1ae4fc4fcbf15336d851de0d713e2e56519413f0ca8f96636d45066ae25753f48c868868ba18d0b948ca5a1a21aa9a8e0579c6a385d2362ccef0619de11a5996e19a2cc2e8ad13a40830ca11662745f85d36c27c30cdb14f186598ea0b20a136c81166434b549421621cd714b33c2462048730c30c8792328c2e89d851a4642d590b3186978db39509)
(br 80
(k 8 16 0x5344245d03097d1b43e85a96917525030c6736446c338810c73dcb90f71b63348313e4286b89284f46da4a5a4b694d31d091863a8204778fa28a49cc70c75b45b4b499a8a828cc319a7a86684998e0c31b42506c9860613644098e428618ea3d45a84f5651ae0c717435cdb1462c82c9ea27a5b46d2ba2da31c36cb505a9b61021b4c74f430d5d1d414655c36d3931c4f86d9862725984ec8daba77a4a8481ac8514e18e18e18e2c90a27cf7126081334779ea5cb020ea16927cb1aca84884ada21a2047d0eb514c701c46c8815947530c1b26190a0af214cd02d10d27a4acc71ae524668812d410a1b48110f2dc4997213e2e428cd7102614f564419a2e8458f21862c82e87a2d44bc753142bc33438caf0c215e429251d6638d70409b261830c638fa3a8b518a3d571)
(k 9 22 0x7d464d7394c50e66d8f71462cc5a95233c36cc706795231c8708511628c394c726c29618a4cd4516e6b8c73643644645690e232518629b6618558b71490fa514a933431430c7d0c50452b45b99a08a6b9d20ad30c598b719e13a2a4d73d42cc4f4750b73343d4ad09d3941ae5988f0be5a8558ad0c72cc274439591b628cc31ae3886b8668f52dc0e638cb531c394ad22509030c8743c4b877a124b42ad1b0970972d4e5072a962cc959d62362ace912b10b2362144d99e7b847c43cd71de7289f19a524599460ce27c3dc8d8878ce0ce3dd2b21417c369ca126126728891c63e87298a08588a3695a1c60f72cd0b1d61ecb531cb90619c62bc7a86392b2ac6b89b1461869985a8c746c31c629d607927422a4e87187aaa63aca91461d6274610ea5f8598e50c315a3944fa8a6c8518bf1d25a822a4683e9ca2b4d905b509514e30eb27438d250f713a5a84e50917e3a98e04130c3e9450a926c5a8928650bf55cb690d424274518ad3d4cf0b3315230849660ea23ea298e22a514bf1ea3ac2ccd70d9166212568e913d2563a54530c3ac25cc3314930c7038cf51d61f4bf1ca35ca91662125a81ca4e851a4a8491930c1ae5498a6d82dc22c6c89d0a29b6628b516628c2d35c27a0b3146168ca13a628850ea6c89ea326187289718a13a28cc304531c2cc2745198621ca78e336430c9b1f442c8d89591721a46cab1862dc5188595a15692827c9f8fa2b515047a925a8518b21d24287533447c315191191463e8cd3ac10e4e8a31ae2a45246b99a13a679ea07130c5683896607a5b833c598d71c4b51253350920571))))))
(br 70
(br 96
(br 146
(k 8 15 0x2cc71aa63597e5988927c5fc87a2e21e77843cb3156a487791719c2248786d20c2fc2fcef16622e186778725c4bb0b311b2bc43cc309f10e13e5c97613e7588799a1864c42eccd1d6b88654669760d64f89d35c41c42cd70b93ac42d4f4ad350eb059a1643d591ae30ce50eb0cd10722d2b0eb15d12e8491519630cc702b9762741ece30aea124484495622c4ad4f0bb27cef0c33954709f1462a23a81ee50a5618651aba22a4242fc959ee38c50ae21095c49d04f2b41f48b8a89665d85787319a13e2ccbb1714ad350eb0bb2bce548c236518a113a146598c712b1860ce8486198e106458da10619c878d71162ec3aa6a1767282ec598a622c7593e5b84249f14609f09f1cc458d60e651a162b42dc4f8cb07328c8910b1ae4b81cceb2124e86ba2a16e22e858f73342cca381e4c32b4959c6146146848c309f2e46b87785c93e3587b8a34f412e778b316e35d2f12b1de20c3e81491645ccd2ec81)
(br 114
(k 7 10 0x4ac3e952209d607d46cd747c47c3ac7d1ae858938459d619611e758d742c2966ba1ea78af05da362622ac2a4b313e7590f07d21e57a660ab1f48f94509335c1569b9d68b828c6506b1765683c859a5e21c5155d12f2ec90a5614648d31065564c3)
(br 154
(k 8 15 0x8b4047d27a4ac17e3dc7d4c45983e83e88fa024393d262938ca839a622244f9ae17914245845a62668838bb2e4564809212463e843c7d38c9595e2963dd450bf19f1d252c7d35c1768790b10f1f5311591661463e885a62758508a908322ccd1793125ca9e09f16619a3e88791b2e475a561d651485a860af27ca38d725643c4847d41c21e598578fa35c4fa022b21f4958878ad2e446cd704faf2669de9986b8142749ae292938fa14b17e24cd75144f44f5713ac1663a5271d6ac827c508be1763e83a912668564194569763aca48ab166e09728b8958e312b22a1c68798e23e8b88f89713a38c5190208b4acd70750e67781f4509163bd0703a98e3bc459312b44ac2b51732c22a65843a463a4b319f19f45c2bce9404c3)
(k 9 18 0x4accd0fa0b903ea1e669525644fc22c4cd2b3345c93e30c202b8a1212e0bb5648b2461432ec334cb1d622c8493e05d63c919592a517194424a498e1ee29e5747d0971761f480a2e059aba398811768483988130c30c31c4faba0c313e23c811ae8b8508811f54909187330c13e638b342430d17176368a488f8e31ae1ac1de358a65c8778a90a9256718931f430cbb166758c31342ec7d5e4524e3099af2c283c8521ae2088f84fb0a38ae20b31c6335711092ac24ca94c41661668f92b0b317e4f90724c2acd910f38c10e25d2b0b327cbb0810d64eb520a94fc43c718bf2cc30c574bf45c30d2b4040d62fcb906b30c408f710e5688a1de29e2566b8ef22c1ac9f03e9de0fa54a6608722c4ac879234ccb30a18b34fc4082fce32a45d8d4871a6277a120779561665249f15a48c549763646a4b893a07d5650145c21c3585d99a2ccc319545045054ab224c778b3102a486b87195e3bc2bd2b6142a4778b32461769baf20e32bd310a912b1de6b9210524892a49099a2b235c989660a33bc3bccd0ef35c2dc55a7e0bb2a52b10215e9086b9852cc7d15724220e4dc988813349f4cc5245f54524656429274a4e29224ccd45c2562b2778815248393130d15))))
(br 80
(k 9 15 0x2a906428428a6424b90fa22c518870bb26c454af11715217621e5988d9093bca30eb14605d51445d1524a5da5e2e44385991b11628ce935c7793508b484424e308b1763695e0af3bc38c4988b4842bd1729c1741ea718852bc9f02fa5617638c3593e24cab10922a4848108513e5c87a87195e5499a22a0fa2c690a4e0aa5c8cd0484b71f4eb0af1151de26c15e8a90f38c454579663e88a9d6a783e94f0e32368a88a8c242d7914f17d0cd4d491a8a15b48d2708522a27aa29d6061166549213d413c3389f11e49a2e28a334308eb1ea0eb1669589b1f49888b4941ac2044f13d097a7a27827a8a27a9c854a9a7a82793959428c598869761d69ca4a2420be21c338c23a827c4bd473d4575450a1a8e9285495a16624d3955d0931c45418e8a99a35c2a87504599a17649c550e635d3502f9ae0be6684593e1d47d0d722a4cd3106b1ee21c66a8a19a929961460bb2e4851d23342a874a2a484484f50a308f3d4458a705189e63831c6b0f528c8a8e919c9312f06b24a4acc714b29a8688686b202b3824e638d69e87794615e748544f5484b711f0e2929153bc3bc810c74fca48779164ac22c63a4216324a51885242868cb51c2f29e94d0850e945c86aca0a35947515b45428c74a4a515230a310e11b47c5450720250d21049c554f4959b206b274908639b228d4b07b33411f4ac9eac635c56851a0249ce94d4c3)
(br 92
(k 8 14 0x8f16e668850ce0aa494e916521e2ba564286745c2cd33019d2b286a28fa14531c6682ac4b8ad1148549421e9590d24a298a73dc1b46c84d847a2e668e909714e7b87b9528d8b28f510f4cc9585d90b0d713a334204bb27d2507912e3aca710f1ae25c3dcbb14e5985985993a61aa22ba11b4ccef09f1643687b9661362ba4098e0639028d90f52419c3c8cd2a42bc25d0d0d72cc3dc5f89f2ec55ca384d8e343cc7494574408a92b41f452c9d8bb43c1811f54f42c43c5b88129c2f2538a90a757455a361b26186195a9aa621632369a9472724ac152a38a78578a730aa197626a9c89f2562984184e53514c14c9f67445c2ec5482ec7b47c58d3d4d49595626a13b58c298579562ec8327227c5a52b075a0e25661855a2ebe9ea4bd21)
(br 84
(k 9 17 0x55c659ea4242e84486599139435d4928c1ae16e449ea6687a95a0eb28c1e4d70450ca0fa22c833341e451845ccb0fa7a83e99a4cd49212b892b1962563e90f3345685f9ae10f1f443caf1ae2b417e45a8aa78850d717e1ee3e88795e728256578a309f38c85a9e3ad1501895e878831763d95e2b440a6a214a281147926a1763688335c0f2176979ae728a397122a27a3345fa56102a28e53aca7018a3622a95817e8a94e7b92724647c32c2fca742cf51ae4ad1510a256758af163176938f724614553c5f8ad42c58c565151ee2b2a69230bf46cf508a9ae2ed0f043cd757435d4d3953309f9ee08331d4d14d334728bf0bf0bf2dc51cbb18e1d697a8a43433c638bf19aae81761c6a39eabc9812ba2b53d4253108daf22c68a8718cd1152ecaf09e91b3345da761152665788a90e938a38bb13914e5f83ea2a116669d62ba2f202ed5d104eb6155924e4285f86689197ea7847a2e11b2fc5da660ab26a3e88b14e45c45d7132cf52129088581ec418418a722ceb1330eb35c849561373ac859462127197e2b41062fcd70fa5d85d87188b2122125b891a2e29cbf10b2b4f502ed2326a266558459d65f87d16e5781ca5b8578eb2669a97e16e7a85fb0a17e266c29765984587a94e1ca614a2aba1ea48c8787aa4e9988f85f9ea98829c5d0f51e4d705f1ae2fc2e9230fa8b9960651ca1f4848ba08f0fa728af48c2bd470a721451452c7d24e4c53533d01)
(k 8 13 0x15a0cd1250b3455310cd184793a43882a8f51ca0c72ac9735cab10f32c5196e748b31860aa5d9020f50bb14c979124d52109d89e8524d73a47a90230d8105510925e21255912212408c3484084a1a3685391527c8916622c408c35449d12b05b8fa15628c6520407d2dc810812ac53a8a4d4109136388389aea295a0ae9169582bc9f4d427c9a90915a638849de434424e50c714e574868c307d2665749f4553105586194e408bf061ab23881cab88e217e3955128a8493a6c86585d8ac97e15665849cd727c8691230d01)))))
(br 64
(br 96
(br 97
(k 8 16 0x20c274a316622c2b4454b31763349314e1962565990725c28c2ec31cad274958e30932cc28ca706514e4b8db2ce20c9593a4c4464b30d720e4ac454b324c5385a9670db2cc9743c10e598ab15a10e4849d1d233431ca347c2f0ad0ad0ad2ec6c8e316a438b716310f0e643843946484a703994e558519160fa0ea5392e27821cab07308752c1ad1527422a878eb1761cc669261b62365a85a8a723e3948c9961b61ae5aa0e23641d2f12b45c0ea5a89d43c9717c0d71763e92b1072564193a17628c5991614656856a4614655843c43946539de22a0e51d48a86528c394b50c714622c3588a86d9667185a92321cad0e32ac4b85988708d9ca519b209e21c59921059d1b3943950f12e484a31193ac28d1529c8f)
(br 117
(k 8 15 0x1669587310e1665d8978449766b88327445821c2ccd74bc458b72a41172ec5490e22c176439662ad1f01f4db35c908e51192cc176598e51168f94610e07e35d3f11f3942ccbb29c1ae0d72254f36c35c5d8b511f1464490e1120e6539160751172367283a88c9ca22d1f1172564194e2ec9308b0d708929c870a724c0da5388b1264195211f29cab13c12621cb316a22445824d4b1661ae398bb29c21c10e29cd731422c539ca1262ec16c87114329521062cc729072ac5f12108b29c32c494db22e22c5a8b918e11724ca716e21654c998a72e64c44dd3d2ace523c19a22484a4a05d88f4945388942c9091753c57c2d444a9664c22484a760bb2cc424831942252310916aa197347c2ba3dca7266246928a993345c518599b68c8a18b30b352c988db19a4842d51f4ac36c574a31522ec2ec4599a26a5392141c9f)
(br 107
(k 9 20 0x4ac48454c399160cd2624592e85884925116658839460a707d22429c5d16a518a716a15c8a9462244b8c62de43c2786712e9d829d1b1cc2d86b07d16729c830ef09e2cc8b05d1530a343ca18524894bd1b11f25e43d3b097a363984ed0f53cbb10922e41c1751b143314cb0970b3116ab88f8a9aae5bca79761168d825cb310687a16438908b394607d1524488f12122c28c8346c2244848d9762744789f54c1de44a9609f15245a1610f09d3bc5497623c4fa660bb29d2b07493a28c28c9f2ccb70879664fc19a87a661314f4908cd22c4cd5308aa56a582f91723ea18a313f10f4ac22c95a2e41ca18668a34cccb0a594317ca09090a5a1e8b8a590f47c2cc52cb195343d4f10f4cc478458838974cc9f42c9305da8a02f92623d4545c27ca282d91e494266518aa24c53165149514ae91724a4583589d055224b505497624c8c8a7a1e45427c5a8934cc50d254c42ec5189309322c22c6291245ccd12505e176464a90ae1ac3a88a819ca310eb291228a3145189722c22a5191e08925cb50b29125b8931070e943c4492b2741262e9663e89e89ea8a0664b52253d5944f525424db)
(k 9 22 0x1c61943586d90b09f2ec558cb1168b96d0b6916a089091f09f23e4f5592d427c5a84197622e558a30a62a88f92f16645c1d44588c88c9c6224a313ab184dcab39453c8fa1e3e8558ad0b327c12e599262ec1d29a8e528c1352ac5990613528c2cc972ec3dc448934ac28d0f0bb119574e50a31762cc28d350a34854f1f41943586d176194b323e20c4acab20e4f8a785d842c9598a5990727c0ae4b8599763290e08753c7b8fa13e448ad04f966478728729762366384bcbb21e5994692827cb30ab0d613c47a163dc4484b8ab24c25cc70e521e5184b9c65a8628930b31062b4bb0932a44780ce879661669591b25c12b25cb331c5645d8acac61664cc95a8a55a2e12b46c2d446c6d0a942cf703993e5985487338c38d0f12526a2b421c859ca1cca30e50b314618c14650c4f90e38c4f0f61ac28cf71942a87306522406b1cc9f2ac0a18daa78730d618c870aa43c832ec1ee2f8a30f61e43287325ca72e423c21e358a30b92ec9f01d4972dc25c5d95615649843d1508720c3a8778830ea5b88792523ca31f44dc3dd2b27e13e778b705193e23d070a493e87821ca312621e478fa1762423bd3312b26250c9f09893e8792e10727c27d1507d22a4185c5154ac25c4fa1e11e50cad53c28c20c7792b2ec4384f91e13e2165b92e13e568358731064fc2f88712e23cab4945307d15a13e358418ad11e7184f92609f146b28a922441c564b70fa20e4acab09f2a4c509f0a23a91612636c5684ac932ac1964f9768b99a0e20e226e1c4870a74f4568732d41b620c21c8f8a327c2d50f59489032aca5c8b884f8ef27ad48b951443c27c2ea8a2e4448aa27a2d4718ad0ca65531036c7d5b444844833244a7a6d89f594988ea3424f45fd3130a1b6b294507519ab48ae851a62334568875c427c2fa328b51de449470875c55949509))))
(br 116
(k 8 18 0x31ccd0bb30c3352707d28c33545125035cbb4ac26a6ba9e41c30c9b1f4350635810c0a4ac296d174256ae8c365435c49c7d11f30c36d8116e32cd716631c4d8baa285c4575211f4ca8b8a8a9a8aa05b8fa32a2ca3e94f2ec604b30cf07d5945ba2a19616e6d82de3983ea9ec097610f29c45933302598959075054535c51527274328334bb16629c2ec669864c48509a8aa33489051a621762469898628a1769888b13a6b82822290b5149985151b30c30cb8a2e09345c7789f1945951508b4d4cd2b410643ccd09399a2149f1272cc618a704b98609f22c43d1b1566684d89f1869397612126c9d3146841145159518a186bea6259418a2ec5183390ac393310725a42d4512d25631d651332ca2566291718eb18a28ef125524ae89ea2e1462ec56aca8d8999171570bb5fc2cd0f28e29e95a4a16631d453dd8107909f2ba98a6a09697662866a925f453d35484b9)
(br 108
(k 9 16 0x13a26c31d090c535c0e61f4d72dc49cbb04ac730a321428d2712e4e84f04e8e520e4290e0a72147930c26ccd12708f2eca592b10a5146b0f220e438b69454f420e58d0d28cc302ec55174314790c321c2ec7d11b28cd70ab12b31c42c3e91b07b0beb19372eccd0868ea4f4a88778619660b330c3e8869765b8d098e1866693d4950928451453c6288b14266823ccd1768b82e94e0e33345d8c51423e8174bb19a4380fa8a8c535cb69455041491f44599a4d8a28465411ca314a58f71f4ac86299a19ac8a4e5484f4a2b2a49418a2a8855f4b29350a303d5642a872822ab2428428f20479ca21e5989f14d3304296638c214730f725c8d8bb0e528ca710d08512e5987290e6189a8229352569299a0ca84aa217629e3bca31520671862298a0ca35845c650aa0aa4d49591b49421a92a1266816632a4a594395453dc2ec55c518a7394958728ce236278958e51ac4948d99a0e315c53d2b2be4cca39ee42b020aa24a0970e528d250b4a28928ac94610b27c42d593943dd450b32a428ccd11410e728f710729e519451171942a4c5595811f4b9)
(br 92
(br 144
(k 8 15 0x20c6283d8a320e5a81e9764ac2ecae98d07b1631765ab0a30a9586b90725618e2ec8d879315c50b513e47823c53ada7a85d8d71ea5185d867b0a2da7a90a22886811b4f4c322e22822a9eb49513942ec564ae866aa22ba8d89fa1a14e9e87931425e5d84b883976a88b693e51ca99512764cc95ada6b98112f13e20e6b92b574435592d44dcac84fa5a16a29c41a7a7a8969caca82d210a61a1a72937044a1a35c7184fa565a842d5110a838ac9433d442c7190709f3d44ec859ae4ad495f414c53c9b91b2ec61c9f11f39441c1665aaa26b83d94e0a62366b94605aa366b9691ca9e88f88f9ea1ca9e9372ad35)
(br 152
(k 8 16 0xb484256d2a25745646b2d49e8638a95143c8a31813159510d0f75145195d0f2061a7a083186c0aba16b5a728c692b514cf33427c9714613e2acf70cd1564988512b51c31cc5125565c50acaba60458c8d90915ab696a23614e7585195118a29cc30f70b5314ab39430c214790998f26783c9c60f2628868e513e13627cc71ac16a2b49327a4947194616631c495593dd951145449f9090b324a2b4a28851520b5564c71e42d4958eb24a978618c728c214a48cf0c7494f70e317613e2d50b08f4348499a0b51e466866b0262afa27a31c5d82d4931e44b83c93e16a126618e314e5180a638c9f1ec498ab2562dc2d4ad33535)
(k 9 18 0x33858d2b1e4a493d0a327a9a85a8a718a43c2d4d70b510a1b4a90fac886b8a93428d8538c8a8a19a9a92518ab48684a2afa10a2d5653dc515090c309f06bb4e09f3ad7f0eb50c8da961661cc8710f2369796a13e166438a59ca0833948dace1861e44f0c30e521c3ca5e4b877855ce50a75644248da5e27c872ec23e86933135176618729de27c599461662d4f717d1471ae9285b8434b51ed352364cc48d0915a06d2b442a7e21a958849de66aa210f1ae5a84f90f25a1367298e1ae398216639ca42424c558ce1cc18e42a3616a75a7a12b26cbb0728ad55c4b455ce515a0e2b18a1a125d842d5710950cc71352468d8368e515243c8f10f21419e29ca90e525c0628ce59a1e2acb50228da214728ad96a314c715219c8488a0e25a86505a9525688d90a2367286b91b4d4bb4f442c3148495143c2ace509710a1cd1b10f1ca46cc752c0fa1b45a89f12e21841c919760fa7188798633826e638bb42ce556487063899a6a3bc95a364344d415a54a36ae94f10b10b21a4ad25022a1a7591b5442c612e868c71ec5688f2d446c6b8bb10f2c642a2e22e49423cb51de24a86a126686684f47a98e84863884a1a395251494cc0453d4cd0fab688696a12641c23c7793547cc30ef166126728ca09aa3e7294e11246c1ca4494926a8f8a711b3bc2762eca9b2a878879266b9460e52567588312e2dc25623ca788331c93072aae194a790f0c74ac9b0cd10a2a45a89715671841895a1e598a304990f23e6386693e5d83288b9360852ec568a913324c55aae678a73dd81)))
(br 84
(br 152
(k 9 18 0x368cd2121f432ca284254531c4245a9ea2282286b8f20f29e8d6a5e2826d98a0fa1365d8cf16a1d66286283896a4f43144d0a3114d708d98e7a9096548598a2ec7b853a1e46c514eb09f2d436d1508591b2d4539ea16a8486d8328f226622c9798a3d40e26d8790ca5a88a8f528cd70d708a0c2328c51ea0ca5a8998c543c09a41a1266afa10f35c5a87d1ee3d42d4cd4d431c35cbb0cd14e9a8851ea14e14e35c388961ae47836d6d4247a823c5d26a668ca8fa5a87a2fa0db424958679491b614e85822cdb2ecd705d1f4114cd095afa7a96a0ba4242eceb2fa334a48be9ea3281e4679ae0ce5d85a99a09599a5a8bb3dd150cb2158d11504988b514cd10a2d42d5350a76548485a83dd7d32c16e27c51afa6681e4a75144249b3d41b646c85a8a33c8a867b2a2ec3353535cad0a093336c5b8cf1761e41762360f2679360db114c56b41b65da1218a6baba1361f5590a73022e8174d71963150d0cb0679364588791b29c7a8c084535c1750916a9e828cd74d4e5)
(br 80
(k 7 14 0x6b86b85188b2ec7d06b8fa0be5d93d3ac21e438959262b46b84993e6696a51428c958fa638eb28a2cc5b8a71760a32dc669ae8a8a1843c6baca41c21da12429ea1215a13a1652e28b8fa27a848718932d4c71950b74245a9ae7a88505d0da4f41d68b8a72e21695d0cd2d4c5)
(br 144
(k 7 12 0x19a4f4b686b9ea2e24545b410ada628b8a2a4d47d022ceb53c3ad1716aac84293613e20c6b9ea27a2d46d4d74247117d09f174c68629ae0fa5d91516a4d43281953518e2565a87a4486b83dc2a6d298a3e827cc5564133694c53345d1852d435cf50f55f549)
(br 184
(k 8 15 0x42c50c6b89794e9589b11b3ac7a828cf51ea8588b4ac978a19593dc3352312b43c3bcc553c3345aa7a1ea35d1f14f022a8a5653d06747c29c5da5619a4aceb0db09333427cc73d51705b4db1160fa438a323e6b90907a90936c27d4323e1ee9e87a93528ccb1171d60ad0e31f4f542415cb531c2da8f8c8897a3e6b99e27a29e10e8f845a566b98a3884544ad4517675819cbb1963145a93535c5158105153d3ad5901154518abe8286a093346c23c56a2eb2856a6a454cd12b14633435d1f1f42fa8586ba3608b1ee6584999a2b5173d549050446d155b4654c527a6b8565151ca314176728c51463e9d615925a8b8b73d519)
(k 9 16 0x28a56a6611e1f4b518a6685d9d611b3d42b4cd35c51432c5a9ea7282ec5d0651f4bb194db0d70ca67aca1ae9a83e96e31c4f4cd0eb07d1433acdb1462124381e84b15a668668518cd1f45b49e87a6b96a11e1f41e85b88d95a668a58859175645698e10e4248b91b35c19a84ada03d2d435cb703d31d3d3d41743e8669b63943986690e21e0fa8b93605d1f4d73148907b84511618a5147d3ac5a852c36cc50a32ec4e8fa6b8a286794699842d4f18e0cb4ac728d745cf508f9762da56450cdb0ad0bb1cd3d21a35cb50a396331c568d73d432c6b8cf395091c408a0a29ca314db0b718a2e8fa6b84ac43a8a22e9e8a313a14e8d8a987d25650cf726675863863a2e4cc36cd70cb2cc53cb73d51904787d1ae668174bb19a19a658655140a352c7d0b515a224cd4d419a19a998a70cd21c9e8ba6286d8a58db1463e8174c53349b095895a6a7b8c513a18a8d9d629e2d4998d705f0db32c47a2e334f552414c1ae2ccdb464095a8a4382ed450e5314db27a28c5a9ae13d35c8c87290e9385d89798a232729d61684642ec3153726c53ce31de0c54654349c1768c90d0c55b42da6291222aa482ec871460bb464b294928628a959b61125bb226b84f8b711531c65821cb522417c23ce5116629d63e845c56832d2b0cf2566b8a1a165a90d5942d4a4a2a1810da1ec89314a299a0db19e2256d1954340db1953d33a17686aca1767294542541)))))
(k 9 21 0x83aba2ba35c05f2ecd70a48fa61ada4f4b510a0ba1d45b8b514930d1506d26645c5a8493140fa4d84348391551c2146389722a9598613d0c54ad950fa7585a8eb27c10b1cca589713d46c9396a32a758838b528c28d1535c5508b22a30c314ab10a1ae2faa499507d57445d3d2d427a5a9154d4cd0544b735c558b30a8b2a54c454a330c23661ada31c1862d51b22e9e9ea15119a92813d35cb72742b4c7141334f50bb394176a88a89ea24a2a28699a4b4176a88c71ca35d6508baca9e8b388b9255643953d0e554c4f4bb08731c86841d871566d86390d1466681b6b2a7a394869aec082ecc0ada2fac292d2b22da9ea425a835c28ccb195334274c35440db186928d719a13ebe99554461c658c71ae56d8517d4c436c36c3a849a1ea986ba2ed08b1abe4fd3d05d9634f48fa424dc1d50d10d0cd38c5bd3d13e2b5315b4b50c30a590b2dc619ae21e638ad05d21a0e24f4db2ec66ad20658c336c3c830d3d2ae1e4c71d41e4ad19aae84e85b93d0ba2a8155a12ec1555151419a2a26b8ad0cd2d56d08331c35c618c75f42febea8a7a85b4751ae33436d250b527c1b6619250db2ec6684ccd722e5a89f0bb4358108fa7a50cc70669861866b9eab294284919))))))
(br 96
(k 9 17 0x4d49096e1de538ab08b08b48448ce504f36c53cc72bc22c5585e18c5589336c2ecaf07316e538c73ac0a70ab28ce518e27ceb0a72820a629ceb063a4a534a48fa0fa9395e0a615e3e84994e27cd71541f459436824c8b485412ba4541b42bc9f4cc27ca75b40279466d8fa12628c8b02dc4989e3e86325c22c479151794d49f03715e8b89a89f0a33bca733459428cdb05b8ab594538928ab1aeae8da4850910906dada49c3686d8c71045c50959420e2fd65654594b896d4541f52107d189524bca6a4e93106d86d8c6b28b322a0b329c2cc7d09f18eb28638db30d6d0894940a629c550ef0d745c928929d624a13e998a629c8909a8db1548a9863659508798631419c49a2a0a34553316f13e11e29a4a1863ea621995944f41b644a4aae921424a115d18612636d6506d8da0da454276928c314e9a8aaca892859845a6a24cc30af45422c479ae9884584cc619175945e55d2926d8448a48929a99a08a5a43693d424ad15d0499669e82ba6ba7a44847cc72562a64f84b92122a57836caf4ec36d2705d07b36cd71210ad5244995d03913e2cca109225631c89059a4236c49d49154875b41263c8b31b60db18e1c86d8509263cada3941248b30c2ac1384796621c25c9a8a71ca27836c1cc930972dc25cc713c36c4aceb18c891351120928086ba42242b6821c490bf36c49a9213a2889a8e2458fa14e05d5249713d23c5247293e15e2fc758a491e4545bca58c310f11546caf24c7908b0c4388a4893285310ad0bca7a1aeb6a4245c0a249966121146a790727c08712e22cd74f4db424b5)
(br 108
(k 7 16 0x4242cc5f8e61863885fa8249c13a0aa5985535cb6a82424668b21263083084fa4a24a63a6224a3886b87111b24a98a6a5685b8388b75941c4e51f421a394b698649c49cad19a4c48505189798624c35d352cc146778979565d89f098895a4a4d92722e11524a978978f21c643829946618ae9652ae8498e5084d83885930c14ca119a1f4c5)
(k 9 18 0x6da7a9084f44f4db484435512dc2d4cb08b0af08f90d31ceb0659ca4350910b15624c8b2d44f822c538b73d4db1ae8081ae4bd2118e5a95d09ea4221ce52825d8938b52fc35c1ae9e8a6a866d8bc96d31c4850d10d5447a9653348c8c50931372ac47c36d3d30c4e4b30c72dc14e518af13a29e50c9c98eb289e9650bc8a6278c34943bc53836d690bb18e7a8aa0eb2dc8b89f07596e50cdb0d72cc4f46d9252fa0d736d6530c6d08918e23c45c9716627cb56642ae6d8978719b661861a4a18e27c7b8a7951151494db2ec36cad9968689289e8919665d83bca31766189e9a114f24c6d861a8e10b494a3aae4c4c75742ec3ac4d87d2123d4db0f52ac0fa7a89198a578498f50c53acb72ac4489b21224c4b89d0a728c5785d8732d44dc53c7d14f3bc8f839a564f44cc932dc25c9f35c4547a9662ba0aa8a8455232cc9a8939de0bb3bc8b9ea20e1367a8ef1c61f41f475a560ae0ae7a8e30a323c93a8618a869b61762d42d5630b551d0930c574236579272d48b84ac5526a454c305798645ca79d623e30c45c7d22a5e445d4f3d413d55cf52fa25ea695d424c74841462ac26cb312e6b8b515e0a31ea25c23ceb21e6d88f890a7a4e88f8932d42d44b89d1b628d3514d2c649ca593506b2d45189b434c30af31435c6293e07d0394d44844d8f211f4acf530c3d54f09b1813ac3ac30d3d5b43ad4f13d16d4bd270f709e9d63c8c30eb16e97a625a82cc65a4e36c498ab0388aa19c4798612129a7a8891f4a7a2e1b62caad8ab06d8da979571434345a52110d27a484b5424c7404a1))))))))
(br 109
(br 88
(br 122
(br 103
(k 8 17 0x22c15a2643e89891e2864c483454f71271462ecef18b08f20c0c67284b90612e80849c970cd404b48ba264479ca458478ce196578448939065da862c6398a596616a2c611e7281e4cd4048b08b1cc22c478892ec26c5395e9185d859a8699a2e07d4bc28c3988f3dc4547b8f21465a85199a1351f447aae0cd51cb190122c04193e40ac69384184848f1c455cc28fa26a449768385c499a2e1769188b8a320416a40a4e0a094613e26c97204204790810c4f746420c50c4e82799a0ad58ca320420445ae225c28c3dc58c8b14325e5190213f1ee40ae20d21c49d12e4f84188b09f5fc1062748b146b1a6a26a80850c4593609726c6b14f13a38c939060d6538b3040a9614f38c971462748f39422c1c48f0291f423c892ed0b)
(br 101
(k 7 13 0x10b04f94542d2713508097e17e4cd474fd1b045a8e24646ca717e28e1129e95e1262745ba561162748308b2b493a2e11611719c2748320247822d01106548b55fc4f0308830fa5495f16a2f84d8930c223ca708349c12caf0538be2bca33dc2364583e93f2fc4f9271ee28d07)
(br 102
(k 8 18 0x8f28641cad12e20e16a3c91527c16e398791461464ba5606b27c2ca8089f1de45c45c8389a4784648091508341c2251723d4707d4ac46c938ef28c13e13e3489a09f5347d08db025a4599314ac0f42683e93d1a5012dca90b7027d4d1f4408a72565b4b29413dc2be9593f29e28d6528e409270ab534b4a0e102779176b45784084188b1533dc9908145c3bc3bd1b0811321ccf722e54ae233a20eac844a825442faa89694acbc811e45a0e2bc9391750ca7849ca7040a86839170892bc4044dc8b91222e1754f23d6d08391e1128b8bc96e2853d0acb523ea4216e45c28c13c9741c22e28e83a7e15a51d4f29c0b722cbb28e28c41c5694e7784c8a796e45c7b825d1b1ee2a45194e9589289ba1648c99883a562167b883a4e12741ca727c45c45d2b2bd35)
(br 95
(k 9 23 0x8b0ce0b551ceb20223627e50c9195728e52c2751722d7114720e1e477885a024b8b895e11e1f422c691175c4bb1072361232163390722c998eb1f41a49908b23c4b87307d24e3c855c939165947127c42c38c8594349c8a823c8b45c4f50703e91651d1b20c10759c23d251f42ae338ab8e2124288611570ce41c6922cbb12308d87358c830710928ce3e89b91e24a4197620e4f93a23641c8ba0220213e3e82e255c83a4a389060c25b8388a3a4a1848f294a911707141c28e8d92f11748c8391e2cc45c7d04f883976388ad13d40537045c4f28216345c8dada2a28a8e20931c4ad50d210931631d40ba4c9061272742e8f20f249cad0af07327c5d8fa1e2264558931060c24b87915e1320ce4595227898861a0e20e92839a6e53c5453324e48c808b38b4a4a1769e838a868baae1d628e27ca90f22365794e9a820c3892e06955c7913a4cc23ca915e3ac27457823cc325c4988d8f229659c2744794150c59c595434f417d4f22d170a591612e478eb4dc0f28da5e28a50450d6549ce5)
(k 9 17 0x8d93753c48c1843aa4658c498b353c58d372868b91e0fa11216a22c9717c2462da6754f2c69091e10610629e4947d23ca941c14322c498890e624655c8f05f0d21cca92c68393e0751162243ea2e57816c22d2308f25caf89f50c25c5492123245c83a9e1421461cca091e25d3708b0a127c41c4b9231254dc2254123c5f13b22e22e2ae13d1b53c11ea78be0be29e47a0e4184482f9069588c82d45cc7d116a7a3623248c5093e7184787d12e599ee0a08fa25d0711214153c4f8be2bd27022d2153c95883a4a45416e3e89712612e2dc8b46c20c458895041f53311b11b1692bc93a864cc59a2e20e5042bd1723c22c998a51460fa4f84547d2745989307d22424a47906549de0959360a11c42052f106838b306720e5392e051d43394971d61cc458bb0eb0692ec3988b1468391e15108f2b4a313a20e5d9de27e41c4784089d12b25c908e509723d2f10720c2ec48ca33bc1de839165b8918a193d08f395172bcc3)))))
(br 87
(br 135
(k 8 16 0x334919330478cb30c74830ce358c8ba7a272b394712e5f848cb184baa65fae63bc32c4499a24628e186b1aae71a4a1c61de38c36ab21153353346454c434ef10d38c48d3d49c53410d112a999aac8ab95358d3709999626e77a761860b52244999a0c354c518fa9582d64597e2d66585a93632a2d47d11e32a16e9a91513a17e4b88f1ca618ca85aafa534a8a662b20cd4cc9b14738cb482a5a51635a53f0e3545254c41851f4a921a24e8b8c293925a182a693d2d40733a43e8d3614450658fa22c114b50b894a11e868ba0fa54aca1b42d45504ed0d26e2e28c92b27ab28508da3a85f8478e91421c636ae21f428e369460fac28c28d31d222814a4793112cb49521372ec998e328ea985f8a317154cac957435251310449a655cef0b99de3e89193332c246ab93d1461f428d5338c25c498b2aa695a6a11226c9384589311e5f8d33954f)
(k 9 16 0x15749c2ae93a2a1de1413bd1520246471a661311868a81f461a2a2d429d353ac728a7a4a0893bc72a4216e86a561ca2ec27e53c4055733c479c6086a6e55c989473acbf22a2de15227d1916d146146ac84faa68a829d154ac9e9de10d38c4c4e522a93a461964d422412c9b14229c65a5625629d390455310fa4d8a115338c9f1151251f4bb12b14e908e506594a4d491a025a9324799a6691e999270bb4dc23c7112708f2ec7d03a99a1f4494939767784ba560b5334a112b11e658928b50cb1d4262609ca14728c72a564d833501256394a7434f707506694f50c28447a469e8cf12315750d271271271d5630bf12707d2fd4314224a4797606d4f432c4f45954f50c5f9332949a8cf4042240fa6194f5a52b0c087550c30ca714f4dc53c49a5614f22cac87b16549cbf05da9e1265f85f986479ca8b85f92b07527425629c29d3145451d251b419ca902fd2b1d52105a5174ac9d9274d412b4bc9397e256558928cb48d6308b0929de14aa78fa1de49ca79d208ba9e49cbf50c0fa5fa561165083d88911635822c9738c3dc8b8750bf4548f2ec55ca782a4cb11e4ac538bf034a7a9089d94f594a54051b))
(br 101
(k 9 21 0x21a5a85a91615d2d50f1271a51824948aa1e988878e60b711e22d3119e7b827d271eea2833887853a6234873033a4e45c7b85153143c5d10b0c543d2508b22e14724a0ce629154c50f0e619e7b8fa1272fc838f72d4a90679ee49c1ccbf0c10be8a9495310a95150f27414e21e8a83e8810f267a625182fc1f54511639839a2e0d2a6234840a8a30819c5fa3626226246c95aba4f471aba224ab89f15c9ba9e26e8c9162460614c5714cc13351c9fae24dd2543c2dc67a0e45c24645841a0e08b2026788308f45c20cbf46c0aea790120e2324f415ca3a9e41c8b0408894f5170c54ac51d3303da8e1752543d45024a8791e988b893b33c8c9ee548878b710f16ea288393e28a43c9d0a293a5f8f70409168ca4e03a5475c50f26e1315c4959ee41c41c1169da1e3dd190459029394629c43c43d3b08b11949c4dc93a1e5b82dca3a4e7b87b86729c19cbf0691c626c20c499472fc1a4cf14e17e959194c4b52941024e8569160f22749b08793a26d3f063034a8e4587b08b09d21a879360b51cc932fc6084344e84f49d59d0f10f2dc28a4ea2e4788c94629cc3127056a4ea7883a8e24e9b91708f4fc1f41e44d47509620c408735fc23c6124e7b89393e0792d24f44f05487513c8a8c22c63dc7313724e4f8a391713e2327b88916c46c23cc128d0f01cd0f04f0e67b9362a44fc8d8832464581e50f0e622c91830a3611646d3d23c22c9f2dccd)
(br 73
(k 8 14 0x539ee42c778bf0398711125d8308398bb4c44e91716a5f8458a731422c3dcd30892ed3b2940b51464f8a7294274bf08f1360bb43d4714e3dd311f41661432b4a745c45c398a3176478a38a74bc51c3e95727c5148f2a620c9da862a69584790f38c2954f0e31064b8174791061ec3e827c794ec3094e7b89989911621e13e7b8958ae9d91709925c3dc6993622a46ca704b94a0fa294a710f4d420c8798aa79de6680ce62a0e2cc11715ca70a709741c5d8bea7834d074fc18a83a5e20e2ec7291e11e394232479072ec53d2b08f29cf708f07d41c334a725e4f829c518973146689992b20e4f84e8f72824cc8b976779d6055d2b20c9728e2624ac25c95aae0c525c6738c43c9590d10f20c2745d91e0ce9f88aa424d50712b08350c17c50a0e8b8878bb1467787283c9a612e668a329c1cc4583884593a12b2b4730f227a879a61162b21f50f2d417c4187125c15c2363892e29d312fcc3)
(br 150
(k 8 12 0x8314620e2864191620e49ca70718fa2b45393e15218a808e523c41c5392716a24e5b88f2842b42cd3728621e9e85d9c619e11e87a3220cbb0bb27427ca10a12d4518a741d3b1450a923cbf0c51191674f4869795643942cd0f514394504c508b16e6088b90b2fc54c53d231c6878729ee3481f4938479165489393a2d46994a2849b0c514a20e518bb08da0e8b840a8a3948b1322ae4e89aa4e21a2748cab2202a284587911e50ce507313a24652ca18b3a16459a65f813a5face38c564515632e613a9da0e21e38c42d6716628e4841a55928a83a7a5b846423d0728ca730c26e5a90713e18a30450ce51769392f1855149ca0e2942acc510729c7291e14f2324dcbb3dc27634d0714e2be4e44bd010c123c5da6e2721a6538a994726c5988f10727c23c50976a796e0a3a0ec094b24e2ecb893912726e46ce52fceb)
(br 80
(k 9 19 0xa70bb45c29c8b9072d42a84588151420c838ef0a74e429d010a30a725d2b11723cc5020c4ece325c38c9f28a4f88314525c92a0e20e46cef09745c22c612ec5984b87b29c22e4b8b31de12e0ba4594e21a43c9f02e9062cc4ac9713e758978f721e9d9a623ca50eb0459170b34bcbb21e4b822cbb27c2ec2eceb22e5ba4e20e20e75814683a6e49c718832dc0e322ca53bc7d08b88f31420c698f71de2dceb24e0f220e4593e4d8808ab1ee1171cd0f0552ec51817422c6929415a8ba6a22e629330ef0ad45d250890d25a8b791743c1b49925c22c7b853d432c61f4294eb24a26507036932878719370fa41c2992f01f8571e44087b3dc5e41e50f1ee3496a20e11650d571915952727c21a9390b10d27c106908a3a6a10649d0d41c8b852890a0e808a30970f210728c891329594e668538778a745c0a323c23d3f58c5d820c8f3ac9384344e91e9d90f41c146538a2a0e2b85381164091e8390f17c13d43c959252862ae8588388f45d4504850721a4ac5f11e758598a311e0f271a6211e43c5992b1c64fc97a7625e20e87a4e4b8604b993b03eac651c87902484868b193b4950726221e598809c624a4c4ef0758d305f25c55c734bc9f89f906146778a68a293a10628c39ac60732753b43d2b2dcc3)
(k 8 17 0x20246429c29c3aa5e1de91838c8949c25d2b14308f29d150a740423c71a326682645954f3350f0ef0b70a33350f10f1de67822c47901334879ee3e829cef30c3dc9b83e8f714e958959353bc50c77a4e7582043087913a2244199e34c48c628d307299e34c831124584b94e1a610f33c832d412e2dc5a9061c45689f2ec29c8790d143171152418a097121e4790d464464c516f28656820e4b8ea23641c8b10721ea284f9073150109711e4349911e22cae92126a3a89a9151544dc23d071de50c434a72941cc4598a1212dcb5224cd0670d620c27c3bcb722c33c8f09f08093e418bb11b1ee2ec8f08391e5599a0f711611e3a99a20e19c9398a1ee5a94e3e83bd2f24e1de7b84048f1a69b89e8c526e538a787b94e27c27cef50c1ac29cf71de95827c8316e23c6284194e839d6056a1e0e24350723c9387789d20e4ac4b96e1d634ca730c69)))))))
(br 82
(br 120
(br 135
(k 8 14 0x1272fc6795233438c66ae2256618b3b0a2247192b1762a86ba36494185310bb1f41c64dc46cd72ec494c722c30c668a297680942135644ce89a8610e22a5310b5614654575312a651c175455b42fc9889598635d0109722e35d1914559493040ae22e2b681d249a56ae84bd5d2ca9b82ed714642ec236d2abaa78958ef0518fa20cd711e2565995214f3bc8085da564c45cc1c4a130d354ec49c6b835c992620ae38c5da9e2568b8678d722ca909fa4a2a438ca38bb53d71167142276958b397e1de1865f8a98a338c7d0a12cc53c959ae0a11a5314d4af)
(k 9 17 0x51ca786189da5e0974fc4bd4b3d429cb8a5a2bcef0bb246575370b714e25c9b87a93b51c6ba662fe594a38778e34ecb192d15e938574ef0409de7a84089f98e9d8338bf2a457a560c30b71862bd2325e75a020c2a4e26249c4fd4f2bc2029f9ea4b44c49312529e3d5472fc29c1eaa78e32dc4844c55d2fc2bc224a72ba95a5e1421265f8568cd2bc598b704b99a12e9d85096e15e538aba6229e54cf52ecef0448bf2ec8089d8af166a78ae9351029892733c1764b8b711e16a1762b4970bb15a45942116678509862fc2da594595191a52d067a862cc4495314657825cc30a9224224b50c32742bc4b8832ae17c54cef2ec274274a90ea1065d97e7a9ae8d8778598bb28453c202a7ad2464af0d72fc50d2709284495257853c891027a892a8a2864995d25aa0857841919142a787aace29e5f8e90bb08327e6b93949452c8da0216a2ec5f85f84520cbb11e176679ea34c33c478d72bc102b899a0ad4fc8c8bf51423267a4ea1850853845942638bb17e214968d3123286578808d733d375941cc3d458d734ac1ae678bb2e6a189082f9192a4930bf4cc5c44092b34c284b1850ae6aea5e12e1d225a595190f52842848c95e5387a9252da4e82848c8c249895a02132204214409422bc1eab694d48428451433ad29a92750cc345c31c18e4785f85da2eb28cf0a94bd43054a0255d4f0ad30a9b88b875a6e28a45d2b0a753c5b9272842b45d875a6e969310b707d2fc5fc810cf2c64dc9882a4bf26a8084d54f27c564811a417ea186789f4fc2a4358814dd8713128620254a5e0a72ae504c70c74bd2b3d50b))
(br 116
(k 9 20 0x9d10705110229c80a8a12f485272ec49cb50bb34c514289010e224a759212fc2ec20472872aca5398612b14e27c879a640416a5b92710a22c890538c348c7592f21a2c620ea789f1514bc35d3742c7785cd4f0971dea2a362c693835c8b24e879765085d8b50bf0bf404538cf0792666b875a2e0d341c2ecd70bf53c8d8e216a508808a116a87aca25e2a2242698a992b3ac28563116838508619d68b841d4f25e8d8a78395015144591716a87ae617e18622cbb10127443c4582747d0ce30cbb35c1de619d61073acb555c46c0b543cbf19eab8d72163bd3124c31410a728ef15a67846cef25e1273bc9f1270ef4bca72ec24c4e833a361e43bc4991628c46cb535c4641d68c8d22844ad0d0ef48cb704e91b2ec53c28cd717617677916176998679321ca34cb304f9760d26b96a256266598d74bd0f0a716e35c8691b30c30c30ca303c9466288518516e4e84f82049d236a08a08a154412350458c832024d46912613e509161165cc59543282a785954f13e5383e9514bc3bc58c9f30cbb06193e0a12ecd714e5aa0e9d8394394bb4ac24a19eb2aa24ac5915a30c678d714e13a0fa38976b88b286b851544b0b0a1765085f830d3d2ec5692b48457cb98d715333d3546c5048c8bf49c35c504cf26e0b329c99a5e30d010b7a5655c9c93316149d0d0a70a11862cceb1012fc58c2b53d0bf39459a9e17e6b84e4d733c50d2745c24a9c8999531a61ac5d8890bb35c678e258435c5da0249c4ac99845ae249c494791ca988869428795e0a095ea78ac94b2666189994349c15635c7d1162d41aeb294e27653c6b95e2822829894f2fc35d1714126293825ca730d1b09d22e35c224af4ac24e33c8b8ce24e7286791628d2313e0a725c1aea286ba4e4e8478e61ae5a8a342c0d713cb509d28a3989f10a22c35ca292e16a938a788b9062d48585f92648c998b33942d4859460735943d89f1664ccaf43ccb)
(br 128
(br 84
(br 139
(k 8 13 0xbf10a23c33c32ca79ca654335570cb2ce4ad4509999642a8217e10a1f4cb1661961962254f16623c2cccd66c6b95e3d42fc4257305b13f4dc4788350c2fc4d89fa869182fd4f52c218bf1061f86b0831ae49873084ae6a5b3e28623c674b6855857a867a94532c4f4bf0891695cd2b16f10a23d4f46c1694fd4326e52c9584fc732da1964194f5cc46c29e65a864ac9325d65050c93266cf823caf46c838f21ac5f89b0fa1ec2fc735cc24c2fd7325c09b1cd451262cc850b73d52f13f18e4cc31431d430e64cc970c712e2cc930638bf3d420c3999621e25c9346d0b)
(k 9 19 0x1ea32c35c930f5196448398232478e265846d6514532c890d212e20e65849aca4b47b5042cc5b8f219622426c638e21963d85b8f218e49a9e16616c8709894533c63832d1b35c4ed191d62a6464f708da763ad231571674b45e54541c35c4189888386946c2d97607b10627c4397642816d2d31433c25cb70b711e51c518d712e87867a0e3dccb14508790a9689b8e33d41464289b1ea2389712d1ea2d8719232366598ea785d8d72321eca09210870e3504478b30f68d95e0bb35c13e9698a2bc43c28a87a1665a663e829e8d94524641c7597e3dc11e21c42a8a24c598b72768783d46b0692dc1e4af13a24c24c8391b146629ae08593643c9310b1d62d824d4f2bc4298e09327a50c2dc628bf53c6b85995e8d8a2a1e28a8599e4c87b86ba1e23c18a2a64fa8a3ac7a819c931466ba0e0499ae4c45053b3144299e1074eccd05053b41c1a443d3b1ea6b96e1ae2824795e20e2dc5794109f89733d1b32c33c27c5790b38c4d8831ae23c35c8799611266821e9191b32c4182b89199e42c8f08f1066b96e11e20e1a49f10f35c758cf08f0cf32d1b21662a9e458a9849824d4f2562b93b0c750c3daca0fa4f89198b5842fcc5256362b3943143296ceaca2e25947b01acc7594594f720ea087a336be8a187d2cea684484c9069e89d8b2896a7e27c8588943c2ec224c70cf0ca6292617e2c642c4ac62aca878cf13f28229e85a3641ccb51446c7b9071534f42bea093f4ac4fc95aca558638a78b38cf2fc33cb728e11e1f42fc7b31d1b05ba9e19e6394748c17e18e4788311619c1965f8cd25c2fcb719e9fa161335845954b28e27eb387194f28e9681c56128e9c8a7a8a0cb515310b391e31659d612629ea1e0cb594668611762caa98cf04da1e9e9ee27a514a08cf13e28aa9a0e3483e83ea0e2cc3d49b0c70c719e4d8b320e49826d6522431453cc728629e578b396647816696ac611e25c73266224bf4bd09))
(br 80
(k 9 17 0x43cc708f0c326d1713d2bc1e48b06108912f2144bc184575c44f842a6e1061d85b8e65d8618bb3ac24c24cc321212e21c990c323c9b855ce31ae32c479162e22242e22e8f25398e0e6478a70f26384c90a0d62148b1844584298e35c1cc3588345c0bea794e28a4f97612b31ccb09f2cc1a44ac8387a15331c793158504f5432462127198e117614cb0a71165d89e986578b210f11635c5389f07342c1aea7a2e5d8790691861aea790b0a28f24f9230cb1ae5ac61a1e638618a7a2e57a6a1ee15e25cd70a712f1aea78398832dc25e2b92e25e428af13e5d89790730c2ecc50759094ac2f284a8612f45ca99ae12f09750da52a64d441c9f10713ec2a9e27a35cb983c84f92e2bc458ad50cc313d4dcc74840d61a4c713d35c695170a3a5610aa1b2a061156a69950d24f5070578a74ac4794f030a36719215c44d8bea6e12f21422e3c86547911e2cae21899a1090af11e668c345c4aceb1654dc4dd0b0693dc1e40f2348cd12c154c30b18d230a1e1662dc7baa61692bc594a78af31c4d8b70e330c31cc50a71c6214bb4bc2bc3352f2ad0d)
(k 9 17 0x54c14e9698e1845f8850499ae31c9d0bf2cc2fc8485fa2e2ccaf0c71652bccf0628c325c0fa6795e28c2fc8506187a17e2144f4c308533caf6641650f4a293d24c4252d0428bf4b42149c926cc8c0885047a7a215992bc2146131c2fc1cd090c20e6978a2b324e82bc3d0bf0cf2fc6b95e1e8a35944258909714631c84aa628a0f484a1610a15e6784a12e1cc9d0cf17e126638c2c28b20c70cf2bc4ea2e13d2bcc313b18607a57853c9335c25c4acaf1a50f14312613a7aa169a83992d1531e424c9718e28c12e3c95e2142765bca98851e443c9727242ccf0639ae09329c478bf25a618cf16630a1a14614e07d29c2c9261c44d86931c568978d711927a87849a5618e43c4587a92e8b9860a731c45d390b735caf0a72142745b96618e2764b83e8f528c4987a90a12e568b30b31c65799e72858c3aca721235cc714f21233c4ccd72bc27a5797e0f615e29c8508b24cbb0d7212514cb09f95e4e45d9332122363e9ea0d731c678bf06b9091ec2468b90f23653d6513e578718a70a745c998a99ae5d82dc9d1462ce5146b98e0f62368597630b0a08597631c6b82750b45cf517e14e2fc5d92622e42ccb0d719627435d3b43c1e42ca34a1e1ec4f95e9a850c50ca70af1f42bd8b1a462c4ec7aa865352f08f2a65585183e9762bc45c85857976458668bb4cc2ec8592f29cd74840a72fcaf0cf35c0f643caf06ba9ec489f216658274a715620c5f84bd1b38c42c8d9ae5d8674979671568482bd432cea78b9a8a0b2a2e42c9335c19c48c1ae8ba72578d22ca0d21ed171ae0d2a789193e42ccb10921621242c8b10b126538a18459268b9ea1432caa78f514f5348531ce51571560cf4ecb709d2fc5d87b89310a13a214b717e978638499766b84cd2f14345c29d2b1332fc4bce311735c4aceb12b26627697a1e1ca33d230852acaf43489)))
(br 84
(br 144
(k 7 13 0x7782ec419de1767ba9e2c23bc979414ac2fc418bb12b3bd3d31c5f8831de256a18a1a8e1433d41a45fa9e4bcbb034a7aa9ea992f2826b8a38598bf0d25d8a9857a829583496a53c57aa632aa09ae1763da7a8d9371410bb0abb2aa0a7a4dc50d2f1ea8b84788513d13d35ccb1634b50b0d70831a44243148b24c35d5710a14f35c5f8bb3d45e446cd7256314a08ab32d07)
(br 152
(k 8 14 0x24e07124c24d335cc504cb3dc9d8459de2fa7a8918af1de1ee13e71a7609f3dd3317d32cf715d3bc5785fa7a246638be83e9ee979454ac1ee7a8ef49d0904f4f729aa08a0a4e6586592672831ccb4ac24cbb08b06588a348458c21965a9ae24a29e9e97d06397613a5faa617e979ea1094ac458d72bd1b09f19d28a1ee4199629e29a7a93d1166b82fc7d1ee20d2b0c724c53c5f89f2ed0b0bf0930c72768492515e9782d4b5a7611e4ed0924a11e22c33c7d2bd8906b1060832d49309322c26e9d8b62bc9f21608b09b33c38cc50d619e9989390617e4e8a327c498b89672c648c38c4d89e9160c28483e92310638d4f1262d4691452042049293ec48424a793724a29e4d53f0b4a9ece8d227a6b94d05d5150b32d0f)
(br 160
(br 56
(k 8 14 0x49a0e1322bcd746c7583e92b4ec314214bb41c232498c21264b50b65427a50c5b4d76544648393758c5f4eb29e8b84b450c9585da7a498b08e32bd95143675091432ae20e9d8d72d42ec3dc9d8af4ac21235d2b46c42c5c51b4f415e9582f9ae8b8939174dc2e26586b95e2369d88da4e8caca09f2ec2ec41cc70a9a0e46ccf4ec4f48c93b19e19e19d1b2bc1a42ccaf35d250419764ec19e5992607d2ecaf16a27635c49c6b9ee45c45caf21265859d171d610a8d9092fce5)
(k 9 18 0x10705d1a447816d074b4448478cf1763bc224d71362cc930449ae1ae9288387b9232253909b8fa7287183e9122cc49a566585152317616c7d19e116658c510e2253b0a30bb20c851260c548ca2a5a03595e5d8cd0e333c2bc4188735c20c3e81f57127a6799616e38c9297e12632cc507d07d2ec32cd72560f6308832242642bc7d2cd1b13710720c20c65a7a3944f4bb24a09732c49a568581ac4595e1ec1ec6447d32c2bcb307b24c4b45790e1262cc850b717624e5f90612735c758b2a9e2c692ac210624c0f4498ab106658af225170449ae20c21cc717618e2ca2fcbb21422446cc50672363bcbb0ef4ad3b07d0d22145f9ca1761f41ae4492b594728b30892fcaf1430ae93f1acd70f71c62fc83246106b892b071916729968c88210624c8b89d85f82c9263985f85ba2e4182fc8323d9504c8af04ca764b4c51643088c90a4386688f15e26c8b04288b5cc3222c68ca76b384988310a9587791953c18a59d07232bca8a12608f2dc8b0852d41ae3595e32c890b317e23645c9e8cf2bc41c6b88399e3dc1a4c51de2bc20d1b4ec2243989d90a20c4f4359ae65a4a0850cb1ad1917e2cc32c8f1196443029e88508f28a11671a322c819c85584e514408f4f441c5b0fab08c512508da4a22e49d192561ae72a7a27c4f50b20e6582ed190679ae4ac394f720e6586ba16c884d80e9962cc678bb2141f410627c3d12b20e6b855a7a659124b481))
(br 176
(k 9 16 0x45ccb1760d623d0f117256558a9832d0f5944f9ae0d21ae658f542c26c3284f8cb0cd196214f71ac0d24f90f08313e43ccb38c21e27c7d2ec0fa6590b0f64487a0cb16a1ee41a364ac2ec8da461f431c31cbb19e8488d9de0d223c598628b50fa6588525a87833d6510a3d5175c433c0fab289f21665844976728246849962ec3492d06589d89593b176b18e31f46906b8d29682cc7b24d891ea13b32c2fce519e1264785fa3218e2fc1acf74e446c4cc9d11933c44844a2e24cd704397e224bb05b0d233a35c9da6608932ca312687aca16a2ec5988791920e2d8678bf1269681753b12623c5f8d217623cf554c6744f52d16607a958bb12d35c32ce50c724c32c6385f9767aa1630845ccb15e394424bb0af3ac2769592503eae208a49c3e94319e34a120e3126c3a0e24a6b81f5714649f09c8af1094ac2ecf50c71766b89ca4a8b84cd1749c49c91a3228627a8b92b24a48c52c93a3235cf70692564f4424a7ae22666b884a4a2e28ca1e24a0b555ce517629653cab9ae2e22bd2b0418fa3487b46d650bb1763e9ae2d51b1de1de848f708d9ae4244ed254cc3bc6b8f74ad7109da660691ae5d85797ec68b896a29e9284ed2b27a84a1e41c43c838b505aa123499d1095c42ecab12535d390af21e4cc1f51b16a424e554c2fc4992d06927a65825cbf17655cf542c71)
(k 8 16 0xf511e8589f21e7b8e313d20e27ccf2762ec1ae0d742ccb0cb16c9d83e93e1ec3d2245147aa5a214348224cb09f31c394e30451ca27ccf07d0b28d254d3b166214bb46462825ccb20e3bc478b31091ca464cf18e3143d4729ae388214b30e3176b18f50f70cb35c4eccf1768c833c5da3232c7d02da321a4c50f513d0f535d1b26628611e8da4643c3dc8b91b13b43c5f8a59ae9596329e52d171174cc918578f508318e4c87a96a8d824c57a9e8783e90f2464ac928a7a329d82e8e522e33d091a43dc2d50f0878fa0fa95a124f84fc5793a6b86b99e8d8a1a121ae7585d9de0b546cf70598bf4647192321249533063a362366b9091ee9582653d15d1ae674b693d4ac0d26b8af4642bc84a4a87aa61d645c494a7a1232c7b12b07198e2fc5da3210a5a8b385f45c3ad2509d92b13f2ba4ad6d2ae6b895a7a56492a1e2562cc5f89b1de50c96a1221217e8b8b53d52f1c571)))))
(br 132
(br 76
(k 8 15 0x24c4192d1447a84f52d12f25653d5117e0bf4ac1854f50c7290d0bf4ad410e54f4931412bc348308e53d450433c730c45909315e15e062ae8f55045050d0af394890591661127a9021ea15e15e618c739418e72aba13ace834895a5e8681ed851ca49486aa221a558979020ef1c616657a1a09727257a4a17e30cf513913a18431ce550c25c2ccaf17e1852b5c4710cd03d4f42d418a3d885a561a4596140f4750b181ea562c86054717330220457a569e9270b9a7a6449392f4e59906442d507664590c08c09022bd991369e9252a28780e63485b0be1e98e34c18a7a0d23c8610c322c094cd57419a30d9114d31c30d51434a1)
(k 9 19 0xd21764985599616a6745596105396a2ec3d8419651ea5b8d20d250c2ad3d32c23c6599a408348ab0ab03595e8696a1847128a4bc0d6b2830a7ac886285a84f8a25784ace521a498289961ca1265d849a1a30833c77907164559ea0cb2dc5d902a889e817e30aca276caa1a21a2c8cb0668bb13e9d9022bc2ca409eaa083c8a30ef22e578578a0afa574c28638a09532bd3d1a4504579562560bf5cd0d15e9782ed41062a829589f12b4bd3b0ab1ca65823d3d2a64bcf54842d42d46445561ca285a8a9b02514a687a20e0d230e54c3d0c2b286754f5a42ec3da9a09734c5d85d8af0f55110751412451432c730611ec3d03d0795141d6458503d96a15e44a5e08f4bca69454c44c443cd0a7a04b5654f49299d0f58115114d584958cd28a12f51c9596917622e6550f28a9e85d90f495c10bb15f10760416e5da1e9e84f4692d58506907b4bc792043341ccbb20e4f431c9b12e3988910629c1ecbb1a412432c27ceb0bb45c778d24c48b0638554f44f4eb055094750551c40d2b09311e44f44bccd0cd1e43104b83a98e3c83ca0e2ec9281d4b71c61c65d8719861542eca70eb22d3d0bb3348157427e958ef2860f74ac41a7a0d32d5070b716a31413e4b9861e8638c313d04b94e24d614ac33429cc320c4ac196959275848394327c69095b2250c53d794bc5e418ea18aea56286bc96914f4f4692ec32ca98348af4ac979569081ecb518a2dc6384f9762bc4ac4f92e30c47852cb2a5651c988c68618c751d611175a431c7bac618e594d0849a620ea185612d287830d610c210f58483aa649d391a40941ec23c3d853892348b60af30c71166ce8478af2ac3bc29a5a4ef262a789b14341c878249694ac9c84d9075952f434a1))
(k 9 18 0x61843cc35c40b69d8428c508530c6bb02b28698c705994e428c54b415954c61b027a82fc639262bc24c38ca798e728394c325a3c8638613dc0d29d8f533c408e210a25a618978214a71ae618c519e0b6a9a762ba30a2c90d05aa1e3dce50612a63947b16d25a978478d717e17e388f759493061985144979650f64341c4e52bd5108692b1ae1c6728854ec4346541854506135d5d0478c2302389ca08217e35c458c2b287b9075443bc8391b4ec9308db024341043dce50e51c41c50d5449395e0e638c249813d419e38d3b0e53d481504538831ae23c65a3648c9385b8958a785796a4ccd746d530286459ae15e5aa360d2938f607aa36958bc90d53ca19374bc2ec1f47a85da1a9788b0eb19a49c6b8f67786b88da5e49c779860a3a8635d3d11e2bc778a78c517616658cd7186cd87aa5e1ae4bd3745c49c9789b1734ac54cf727c33428e4fd890cd4f4335531a424c4b84b94e2ecc30618d2314638bb11e7582ec69186938236a7b12126a988f0bb30cd70758498a730d8709335c3ac314c354c55d2727c54c5d9562723d45452d4bd0705f1ae04f4f55f0d72864f8838f74ac29e959634fc27a6b8c323c2c6ab8d720e97a1650931))))))
(br 52
(br 96
(br 114
(k 8 17 0x9b8a493326e26e8594322e3dc9b11b08743c869c614f26c1f53721a50ccb09f13329227d0f10f48d31071a4e1269883e98e21e25c9b10e0e321e4789322e49cad1762dc4f98619610e71a760f726c5b89592720c4dc8f17e1065584797601f4f723d492a44ac933ac116418c3045a9e4b50b1acb795d314224f72d49b14b23c2247b92e276ca8bb0bb12e568314a4887a023dc4b8fa11e204bb2a411e569260c52d45d88f152236568934c421a7b89b9430ad52449a164f9ae1ee1128b83dd0d08913624d175bc434970b2a1a938389012a41c630c9393b25c38c3e95208f0f6549ee0a64cc719120974ac9343caf)
(br 147
(k 9 16 0x4249f11614c1d63bc8905320456a6616a4cc630ad15e26c4589730c2d4619c61de50c2245088b38c5944f9332fc41c2bc4fa8653c9b84b8af3bc13aa48ab0af25c4f97ecd9760bb4b45784e8a112327c2ecc341c30cad083a1619c41c8b15e06b594f726c31c4f8af1ee6585f8af38d631560fc8b2164f88758c758838ce21604fa9262ac614958c8909938cbf14903758c339ee25c25c509760972d44d8c32b40c527c61afe4b4508ad3bc8312d09d2fc4f4c290d38c0ea7187b906a78718c2a2e658658e30a1a5a5f8339de2124f98a19626277886a9e14f434e34d427a8ba8a21a29277865a628aa8e106032aba9eac654c99883a9220ea19370b715e8685783e92e2a44fa2a16e12e2625483a9424183e8830838ea4caa613e6183ea669a81eca18a19322048909f27427425d0730c53c6188312d27c5255342c1064b89f3dc2244ba665a805722d5316e2984e9431423d8548265492fc779061de41c9f0674ccc535c2fc292a784589b4dc2bc5d9de16f5250754c292a9a962a62a66ba7632c58c2fc1ac85ac61d48b0a3ac66389d92e21a11283aa62a65d906142176b38a589ea926b827a9d9672f29a83a8a993aa4a0e14b35c77a6229627d0d30c1962dd4f09d116838629de15751c8597e28a4ec5f8cb22428e4495e17e5da4604347d25c1ec4b936264b510e13629e6395208730cad176097424bf09b12e26e4395e7184087b09730c4d84b9de12e5f8b709b08925caf10d26e52467077a1a4c49b8bf0c526c9f4cd0f)
(br 169
(k 9 20 0x11e29e51c152a798e8782d45149715227d090ab11675a0e2fc42c838548ad43c59487a6a6b8b98830ad23c838e31ae7b827c30d0f41c7188392e4bc38cf709f31c22c879ae28a2ac4c87d0ad30c9991e1ae5faae2a44589f20e2128695d3144c87d09d30c16e27c4bb2a92861883a8a9a85d8c51d624a18a41c8b1321f4d7133514618bc9852c2435091074d5651090b1986b284dd6526625c929350fa484279ae24a594eb1d416d485092625a819a868a949458c3aa124c4b68aea8a09b2ba2a5092e22128688384993e13e879164cc434993144bc4f90f2d42c66b89f1de5153555ca110f16d28a8392f1de05098614227cbb0932a50f25e1de8d8438c30d353cb1a0e0752643e9ee668a293606193e8790721626d5909b4c44d44d5310bca62928c5125334c28b18cd266b281f4c5266045ad6d2aae1541cc46c9726621e7896ab69ae23618e3dd4514142c9b94b21a4842967b9374cceb5244349186b835d4f2c61525944f5095b4c50bb1d49a94516a17661a1e2124fc87a1632a0a935c5aada3bca2a3606527c274bb0bb314274d70ea18a514a11372d4eb4b43dc9790f10609299aa796718e3dc3dd3723c29e87866a1a7783dc1ac4ba1e958224b710e24a10e6293e778778f714f43c8f424256849c60d60ab20220d83424264848b53dc25c4f926137404eb1c68384046b08f24ca196710f3bc2ec43c6b126958e330c0b746c4f825cb541c830bb14c53c8385da1e4584b8bb30c314930878d624d3335d3b08706b96a23cb29ee38c5a4869de1ee91847848d2b38c264ac9313bc4da2a27a1ee2fc7795a1121ccd708f1ee0f66b9760e6165424b19311ac6b8bf4ad1b066a6a1263c47524a2d43dca906b9264ac4789b1ee4b816e4789f14c918479265d88692b1360a69ba2a1de6182b49312e23c04525c8a8ea4c81f8b588e1162988f21ce343caf)
(br 37
(k 9 17 0x830f62c653c849310b71d5251715143bc558b293e0e65b8a7839a126398a16e27c6185b897514550cd26235d350988832dc458eb13125c13ab99ae27cb504f884a421ae9a96a11226a4e8bb4942dc5a8d718e25d6505523c5c49aa8a04d334638eb0eb2dc134419ae20e106879361d65a98a0972422784c8da3aaae20e2ec5494327a408e32ec9e97e50c17684a0e2864247559458d3507320e5a822883986102a78c551453ca18ef0bb41ceb09d0c738c7889e94320e629362865cc4fc5aada2da9988d94353cd74b412e4d810675a0e26c9f0731c65f84aceb31c1d61d69993e20e5587b87b9de4d8a798e1764ac8394f25c20e418d32c638cbf6ac19ab99631c626d3d0c708312e41cb505523c18e4795a04712e838e315a5d8358bb27c2ecef30c4c42044b84493e9992b12b30cc584188da9e2ca998c35cc4c4aba860ba2ca3a830d1b2663dc55d0b0f720ca196a0bf46c8798ab69aea483d85a87b25c25cab045cc71ee43ca90972ac8f1092fc1121ec9735c4cc8793e11e1424b89f30ccb10f0ab3dc2ad070cb08918a31c830833dc9f04f9567784b8671c60fa7b97607b8ca43d6528a15427c9d107156628558ea47820cab0ef27c2650f0918830b6286b193e25d0733443c23c418e34242c62d486a12838b18cd1a638d2b2dc11223c4193e31c41cb709f4aceb05490250c5d8b714320e4f84f8b712e999ae9d81ec3891e1e423c8b14211e11e9288b1d428456a6a20208f3dc6b2645a823c7b13e2644da2a0650ea2425691e18e459c60654d41c632aca24a22cb28ea0ca1d4530aa1493c44b96a0670ed15224af)
(k 9 20 0x1452743c88f09d1f421cad08ba6a5b4988989860a14c453d65574848ea21230c550578d60ab4ec46c9d15a11e27c618e355cbb0af22427475061a1e15e4490b32c1d413ea18752ec5683a93a50a4a19a2ec22c92a1e1428488382ca1e916495430fa6b82d89d0bb14241cae8879524587d4042ba448ea628205950992245689d05d93a26c1b4a11122b5450af19413a5483105492e5d8d720c8095630c8f0a92dc25c549362124c84ecbb16e4484583593245c958479761326b8892bc1ae424a92746509d1122846d08b95256aca0ab152458a106b9020aaa28a14244c8ba08b92f19d4708b93a2a42a5092ec958ae93b11b5ccd70399062ec284284a91266b8ba14208b174a91763350f08b88b3ac0d646c9f90721e4591735c2dc5099a0da28443ca94241740ba5483d35c32932b298a0872761866b94209a5686b8af22425c12e4486b0f45689d0aa1ae2e90206721eb284c9ae2043c49d0ba1884186b8ba9096a0c34ec43c578d72d4ac94f0a913a75830c8312642c42c879169886188b1522645699a9a823d710cd2ac5784955d1422745783a15a4942b4929ae1427588d88da4a578358a117e0626b85f9d65a85598a13266a920c34ec186568890ab26565010b20e269864789696e53c29e8d95eb28929d645c5950928459441916142628da16d1576553f29e2fc45caf4842bc2fc6544190b35c99156274568758d72d416a418ad30c15e6194218618616a4b8af43c8588b4c5351d53d)))))
(br 84
(br 154
(k 8 17 0x17e5245083893b2925d83e82ec59494789011f44ec6b14224d0f1274544ec92a360fa49c508cb2b28b95e51453c43c9f12621e928a74c427c21ca71960bb58450a0e0a722c4191707d09f22c4e99629e4396e27e10621d4f12614e4f98e04caa61cc4193346c538939072629189f9c64042741c4bb06b4051713309913eb184fc8b404438bb0872b50b2fcf504f9070bb29c7d07d2dc27c83083a424948d841d0142cbf3ac42c8d82f838c7d27c9c92b1432b487ac211b22e3dc2164f98e0c73dc8713d29c27d272d47a9426684e82ac4f93a9985592e50c3183e85d8e61012645d8ab16e1cd530bb2846584ca8629c8b06583296e8088593e45427cf709f29c5d90621e2ec5789f24c58c27ab198e1065b85b90107310663aa60c22745383096aa185397609d3c43884ea1648454d012fc31c9321cd7)
(br 178
(br 120
(k 7 11 0x50c8319e4584393a878718a12bd2720208b32d3b05fa027584dc53d0f22e578a12ec2dc2025f835a2e41853d0b2464f83398e29e4dcbb3d411e1424389916a27a21ca72d49f9532ce14e7a85aa4e4585f8bb20d1b049a3253cb692509350c1754945c27a678bb19549417e6796a0ca4989d43cd7)
(br 128
(k 9 16 0x126a7a1e5781f54f46c85917065823c9321e638bb17e22a8a18e0bf1ac538930f72ec853ac5e45e4cb4246b86b866a1e19a8b8bf14e5f8bb2cea7891a12578eb11726e6685796e176a18419ae2582dc7b90f21624cd713611e848cd54c59c5784999a2ec2bcb70b3a7e2128591e17632d4307311e087ac65b89322cd74f443c53d1b13b22d5328624c50c7908b11e2647335c2bc859362c24f422c6b07b59c4ec790cb24c5847d0bf13b2ec8f42427a84a8a16e22e5699a678ca0eb15e16e5cc579ae26c7192b1f422c53c7d10f2bccb091a125f88b8eb214569ca06baa650d0908745c35ceb10f2762167591712b4255d10b25e45c26d4310f1d6958d627e19e19e638bf13e8786b97622e918919d6b984c8524d72fc27e6b9172ac264a71171ec1cc8494308f10e6699e13b424759268d98a27e12614e22c4c88f3dc5585d8a796e25c4c8ab35d1b26e21216e8da5e1ee9184fd1b15a4bc9b97e0652fc539371ae17e5d88487d31d0b0710651611f49196e0b731cad0872fc2fc2fca726458cab0cd15a498478b715a24cbb45cf5)
(br 160
(k 8 14 0x1ae46c9282691b10b4949baf226e72892a2a22a163494958fa2b485a9206b9768d8eb0cb3dc35c9315a8c84fa5666a9646c959ae27a93895895a36758335490a49ae8ba4a24e91819aa4a6e495150cd2928586289397633c6586593608db029e82e9ee6b94546419509204a4a928b84dada5852b05da9258537057a3635c1063299a3ad3d13d236918655611614dca4a1611708333485ac660445c8d8c553c4fd3b4944dc2b46ba928a89ea1217617633cd710a24c628579c632c1ae7b8eb17618a2fd2b1ac1ae638bf19e4d87b94f20d1910453c4ad1b22e42c38c42d37038d616351949c464464a7a3649c4951713b4dc654b4a562c6859ae16d27624d2b0f722e2563950b4f44ad9d42471)
(br 184
(k 9 16 0x874f4b511b11713d46c8596e7a8a4a2a08f0bb21cf529e33d4305b84a2d52b0d70b718a9283153d45c46c8b8eb1ae22e35c8d90e5a815a8d9170ad2d4830b70f72b4870d71f4459ea08d96a9589b0cd18a9284f4c524a6ba1e508b688d9ea4ed1909fa122bc4252522e12621e9d8af1ee45d2b2324f433c9d884a1e2122ecf704397632c638cf1ee57884a2ea784bd1905da3214b4644399e8d8a1a2e14b46424d4f43c8583e84b0c510e24d534acd70bf15727e24d1b2464bc274498bb45c1765a86515a32cf73d4710b681ea7a3d4b50cd43c22e95847a1e6288d8668cb43d2b1d65a8559ea25643d1510f42c35cb18eb08f3d51714b4cd49095a2e22e524d71173d47588ba4616a5250b212a18678a11962369d8eb0a104d604ca86535c236659ea425250d71532da9583354f3ac3ad3d12b24a9d84ac654242366b846d4b3dc27d2313d45cf55840c742543065a129585849294f2da2e9ae18e7a87a9174f47112f087b2a4f44f58135c37a6ba9e23643d6d14b0d753c5392f4ec3dcf546481)
(k 9 16 0x17624ceb276049a9e21e9d887a12c28e2286236464d75b412e31d0919e0bb3ad1911716746cd702ec8f1c4628a999335c66a1e9e84f4cb0d72329da4a15e2dc23cbb0d72741ee958c292543c3dc3dcd71d69b89594f45c21253c9d8d743c43c6ba2e9e96a51445c4ac9e91735c8486b89ea128785384ad0f35d1b314a103350f16a359390bf2ec21c5b89335c2565aa8608789a2369da4a47843897045a3625c25d2b09421292a1e1968a8fa11e2461764196e176499393d43346696a26c57a1e106638a985b96a6b89293e23623c5a9372ec46c4fc87a7a1ae9b8758871ae53d1709f32a1ed2731409321cb517610e25c494832dc21cc54ac2dc23cbb3d4a110912627c4dcbb27617645cf5025a122bc24c4393b4f50f0ab1ee1ac4f89335c43c628bf97635d2708514304da7a87a1221e9d821462a1e4552713b13b4f4a7a5619e1165a81ac5d8c554c87126454d717f12609354cd73d42112309d49c85849cbb3dc6b893a2e4ac24e2fc6b89343c858f754c42424cd710f4ec42d4333d8d17313d43c494d71ea1ea8a89e8d745c1ad274e47105d90a11e328538e32d416a63a562123acb7087a1227c939960658b74acb510f2564f99a0f72865a8a497608a9989335c42c2dc424f72166b835ca76c4f527a1f45a83ea326b8a712e24cb50b527d2b08b0872d4314499ae0e21f5091368784254318a16a7589e89e96a6b97608705d2844ec7118119e62b7a6b41f462b62929151271d642835cb707d32cf50843dc4acb712713a24e7b99621e2665248b95335ca199e1271d63e88313723c508958b5109194d72ed8d20433426e4eccd24a879170a70e321c8c8639361196354349c24e3895e0f721e4092706124e8a92535c46c858af14226c335271330ca1ee5a89335d4f1172162dc2667b90b0832dc6113354c9186b85f17e23d1b05390e20c4fa4e4e4f52b561)))))
(br 190
(br 147
(k 7 13 0x20e5248582ed0b3d427d3b1ab2ae4c421eb0a7613120c839ea2768c93758c22a7b8a4a82484778909ea284a493b27c9789da82838a0a362323d51750c13628242ccb1ec1ec990bb18a0a66590a14e31427cad0e526c508f52053309b94f32c32d191372329d94316729e5855709f14e2dc29ccb3d420c65a6291832d4509b2d42866590a30aa48af12f2844bc56856a167a8a49ca13631cb0931314e3)
(k 9 16 0x11b216b087aa2e46442d3108d94e43c579414ac22c24d1709598e32c5da161ea2bd1b10b12687ac620e20ecd8538cb42c42d2525e1de22d410d71ea8ba8618e1ea5d85799a50462887916718538d711e262c496a16a97850a1615c2b54131c20c5144793611e668409ae6587b8d71961ae20cb716a18e4d84188f335150a716a5d82e86596e06d08a479762b4134b549432c6b8858b705f32cad17625e11e29c4195a668a490b2d4f51844ec2d4514ad142454cd04b95a1ae5b9ea22a578851ee3287a93a214538204429ee13723c23d43274eb05591e11e3d8929165785795a16a3d4a108116a22cd72ec2ac20c4285a92e5b93f25c4d85591e16aa788aa827b8af0b711e878669090f72bc7b0af27ccb04196a48c614989c610a284abb2a2564c442a8a2564ec4ed3713b15e98a2a14e25c5588593e13e45c833d4c706718e21e848a70a714f31d1709da1229cef0c722e4aceb00e8212044c86393e6b98a2588c84f8bb05d8e26bae20e2604cb0af1d606ba9ec0a324ec3ad45212a0845cbb0bb35c46c8789f0d7424425173144b8459092bc1941946b996174b70f52b501394126478a78b09414ec1c64fa622768098a14e18a4ed010b213b514ad33431549043cc515a98936214494b389b11e5b4ac94f092a12a2841d09236629430f722a2d43144d91543c56a626587292509da12628a70b52b44d90e2761cc1ee478792ae26d3308f0730c55048113e22c5044b89f50ccb0c50c5504729266b84d822c9b49422c4d9ca1ca5689294e13b50c852bccf))
(br 46
(br 162
(k 8 13 0x2fca09431ca276628a10b18cb08b42d31087ac649c8b887a166283c98e4d88b8838a728579654cda1eb6aae19eb98a0a7662821687a622161c696933404bf071985394538a10e55e4b704b5790c524d010c220429ca131d090c2a76808932f2202b9880942205092924c4bb14341c958a711e3bcc508098a9c8525012fc50c5093127c728b709da125d9d60cb08db42b683153b655010c20b898a8790218a1e44051b2842028385b94e3bc718cb22ccd)
(k 9 17 0x93884854c4fac25252710b14e6b96ac2863843a4e2126789397e32c14d3b09f16143c8c8650b266865a6210e2a61844cca18f133c7d09f2843984388b29cd71310cb38c7b9360cf2846698ea09530ab1ccd708b2fd1b0a13bc3bc32d0749c4ac8090748c32ca484394224c4085086686b9bd40493a9208b53c99a76a981f52f4c50f12725e505173141074858518a404855b450435c5ba027285f8a715625c212508f6264284659260e24d85f8a121c49c50ceb2142361ae459422e632d090e20d714e40853d091ae11b35d0f285811090bb21e1426baa63026550b5842fc6047597635d410671ae19685845a1e9898a16e08f3145f985424314bb0c516a4d8af054c6291648478873694c29ae32842c9b11e26215335c93a3629e54d0f0eb42c8b0d726453c49a2e2f2849ca9e8ca8136578cb6352712746449c29a9219524eb09493ac9d84cc29cbb2bc5c4c513b2dc43ccb19513624cb54c41ae21c4989f584635793342c29393b161655850335712044ed2117619a5781969995e988989e21312bc7109f0e33c49089989b4c45da4e2364ec45d432666bada8a843c810c514e2aca12822d2658a7838d813c414ca11811c4af0f703398a2fd0f17139432c22ccf2bc4ccbb0bb46d3111919a1432ed1b1422c28384fa629d8a483dc3dc5d85f99ea486795e11665ac63986548589b1cc8a90f4c43153b18115e2364c4c2a9232c46d3b13b08b46c5350c55c6354910b236c098532a1ee9da666b835c5398a0d7314ab13e2dc5788597e1233dc454af2eceb13d077a7632c2aeb398527e6786b94219e52d0b10b1c69e8858ab0f61146113b0cf2bc5ccbb1aea9ac21534fc3bc7ba7627e29c5cc91a760e553ccb4c44ed39043d3127c9790b55d7142525))
(br 202
(br 10
(k 9 17 0x13b13b24c24d2b09324aa590f58c93884a7e5ac9d91b296718718c708f58c629061de4bc5f8af50c33c5d8b715e99843ce308791e1ed3309918a49862a1220e1ae77906a989391715341c54c5fa622325cc4d8a9a0e2fd2f041a0e49c8ba8610e8588c9251c62868b90b5044ec9892f12541c4cd1912f17e2bd431432ae575370bb15e3ac8785da4aa98778aba2ea088e21221e31c579363ac1f4cd0808fa7a87aa16125605070c57b11515305faa6494452b41144c8930f5176308da1ea2a62a68a9764e85f8bb51413b264c71de26c6b84784d2845f98a18a11e3aca297626c8513b18a15e989011ae136a282b4af4944299e398279070a12dc5382ed0727e27e5391716e3948791e0e31768a871a4a394af0af3bc394429450e54b45849896d3d46297e0bb4ec4584ec87214578a711e67a460af33c2bc988758679ae2bc66ae619eb089d85b8cf2bc66aae8a831d612b22dc564bb3d44ec92927214214574ad394f7093898a123350f03d936142498a0a0e9782790f25c2b29795d2c253814e40a5e19a879ae1ea0e25052d2fc50c335072122326b93133cb5)
(k 9 18 0x31c45d7b08f35c5eccd0d71d64f86ba2a22e7288a9ee14e2b44d8eb2d4878e313621e6b8eb3145d8ad19a18a1369894320e5a8388cd45472aae0b518e2ec24a5d90118e75aae4289e85053d424b495928a3940e21aebc96a93a5a2360ad3346b93114e5a87d11e19e10722c9f10728e13e6791e43c5044f9ae29cc507d14e2c64784789f20c38d4713143c27c8a84396a6b8438d72b4c70458871266b87591e11e4f8504c5424bb4ec23680820cb515a08723c49a2e1f427c9e89329cc707d0e21215840e27b90722eac883ad24793d08f24c27c788b0aa6779760ab8e2565251211c63c4308a75b4988b496140423c80821c6b214538994f4bf3d429c8087104793a5d829cbb21419e9283c4bb127585152624047d14126249cad03e99e6b851c878d72c24c51531c10e4e8a71c6404bf0aca4a7288a99a5780f478a8a27656856835d610ad4c53b06ba76b68b8a5a5a8af06baba41c6692d2845c49e88113d282b088d8389614f41c52b20e2c24089d91b1168c92608324c3e86389f1c44087b4c45a443c8bada5098a2121363ad451ae2bc0472b450a8a6687d4040fa50c6b9374b49886baba72856820cb71266b89e89308f54cc70458a996e4e8e32fc2dcbb11b1694c4b0846d714f44b8ad42c22a5d849d2d31c31d6d085ad25849897e3349f3d42d))
(br 214
(k 9 19 0x27a0b28488da7624e4051b4847790f53c8387892149c851532b275841c71425850ca4c421e21e6795914145caf02ed814f4a98613ac15d33c7d42525059040ac2929412026685a5432da1d6788cd0cf4c42bc98a822829ca2a2821962bc2bcbb60443c848af4c449c848aea625f9ca0404bb2143889b8ca1848f136176538564bb2d25848085d8d629c7d2622d466829c1c4b55b429cbb2625684f90722e11e27c9332c4c454c9ea0218421c41c9f2ec18498a4a08748c46c9913e7197e7a88494724e10751c41c9f22a3025b49d976495410638eb51c8da6210933c8b9ca09b27d0f033d0932c32ccd1d621e9d875917524c292d4043ac8131449c23c758c53943ad3108ba8225ebc961142615091090652fc658a71767a828221e659011428496910f20246c83aa66293b0cb14918a4ed8549c328af09310154c49c6393e2a65a8cb09f2ecf55b4404b0829e5baa627c54cc73d43d445018e8daa67ab0a2c2314bc94149c4243084f94149cb505d96e328809ca16a13a5f8c526c404a095e968212659caae89988ba8616d2b4b515d3c4b8941056aba988c54542d)
(k 9 21 0x728cd1254246b8c50c70d71de6787a8c49967b84ec9f28e3d4a70ef2da25635d1b232628658c545459c778bf0cb33c27c4998a87825c4599e3147a8b488b24d0b4c45241168385a93b5b4ac909216c28a4a2a4f424c524438a493e48cac9761855649e8e2176b48a70610ad24c53af27aa420cd262bc9a5071292c08aeb3a1767a84d953236312176a99693d41841c55319e83ada18e9e89e85398e4281ae8790b15341cc51070d743d6d15e1ae3d4bb27a2148b06b86293143c7b895976ae9ca1d63d46b90f0cb22c2da6b98a18a2a6ae93d4258516708b32c22ccd1764bc41c9d92f21650ccf10919a87a8a08b0eb41d452ce212216459332467a8459ca1ca4c4a2a1e0eb262a498a5fa0205f9d69582929297e4545a85d93d2d27a8a79968d867a461152bd0f09d0d71068d867a1e9385f83588359ca192b196859e211b574232ae893a0e659570d0aba9d8a9ada5cd9d0cb4c4d89995145143ad075a44c58915d26209346485a8ac0883866a8abc9490c717e32c850cb0f7216c0898ad2624bc9ca17ec683bd6d1075152d058cbd92320eb698a33442a7a1631733ad8105d9ae9d8af2623146693d28a9286296d2d45e44644da62176a28cd45541)))))))
(br 116
(br 90
(k 8 18 0x9ea8646c3c50f14e08b1e24389f2742b44394e314184bb5245086283589b1065f841976ab88583384e9ca4390f32c46c9995321e57a4e10f21678ab221e09b1ec4593a13e32d0b19515e48c5250b1f5310c712b196879074ec50c9f94b2c64cc15621d3f25e13a264bf46c5751921a18e46d1504ea3693831843a3622e9992710627ca701f4ab1429784e97e5d81849d0bb4844b8459420be418509212250704e9e217621c4c8e6284318832660f1594b09128785d8878b297e48498a9221e65a166b8538831760bb29c26c41a828387292e20e4f82627293628483850976126538509060fa284418a724649c9f31c26c498a72bc0af2244d8a629c50cbb09b4cc318730bb284419ae2362324c90d1410e28384596542c25a8d919292282838c0a4a438b72fceb063a5e1ae3584c89312e5f85f95e12646442ceb2464f86b9074541c49898a12e0d64f883a5e20c4bcd72ecc3)
(k 9 17 0x49c2eceb0d31491451b47597632d250fa5940552ec6387d35c154af4d442c04f90a5f90e45426ce549c47a2a7797614e4f89b1151ca5b8929421de5585b8e525669820e458e527c558b28b2a92928b72fceb15301c465594bb0aba864cd2507315629c9399614e6388783c4650e2185652fc2365948597624a45c8797e2dc989ca6b85c5250ca23619e8b8a75f43025f54921a5643c48089f08554d851140fa9883d94e5842fa8ba428a8a788b9d649c879ca22e12b1ae8d86ba2ea09150d73c44ec4cd4f43c2eca1594af27431c4b9011262bc494bb0fa6182665b92535c2dc839a61ae6785b8c72ac35c938b729c29292825c651d61844290f0f12bd6524e202a297e2846193213a2841211172ca80a9e4293524e578908af4542bce508b872a4e454c71a64d94511b4c45042045f521262729850aa10259515099a4228498a6a6b8958a28550d31211848529c31d01063a027282fc611ca498428408651070c24848522a3948f24e284bb0bf11b29c7795e6195a1412624d84584290722e22c8f14e0a71de5d84597e4e8539360f2394990c09012644ec9d2dceb0b714e12727cbb30cc5))
(br 120
(br 90
(k 8 18 0xc719e8c831c454d73ac5fa561153ad2724214e1c62925f89399659ca1a8e15e958bb05793a2862bc5588b22419ca18af4fc8914222c12e44a8e2f8438892fc5d86253f29c284465652621122ca3da92979ae17612e1f44f489044a7a4e8449326b99e8d8668c317625e1ea9f8af35c4188c9490b718e2ec891492846108918e25c5d8a7106a787a86115e5f8418cd09d0af29c4c9ae2fccf1650f550ca780f66b89b58c61943142a4a4e8b822c9597e2ec2ed2f0f533c3349383e850a6e4aca49ea4f8a48cb14213e2fd6325698a1610612e658419ae24e4f86b89386193a6588510e10e2144595e2762bc9f1c425c27a4b9ae13a579120d626620cd71271865f93224c59c2bca48624c49b0d709713e20d2b12b126658274d753c2748d8a62362748911b186718938d722c4d871949073274af2850f)
(k 9 17 0x5911910a46ca710621e45c8908927c42c8c98e232558a78831351ea7783694e1ea6b96e08b92730c4b827c779866b88b1a65390f19e1ae21e9e84ccd7224202618d729c1ae8d90b0d740487a9e1ea21e6b99627a4553108121e4d96e0e223c4489b08935c69853c8f1ae26cb70c3236494cb2bc6142ca2c9ea5242029ba6a4ac1269a8499652650f10b48429e7a93506ba7a524a1aca8d83890f49430c2bd0121e4ac6ba2e0d719435d6510a4497e0908d729e478e211614c29e35ca4aca4786ba8644853cd74ac4f47a84495749423d0f153454ef06b8ef1d6448af29c0fa9a84591b3d424c53071494224672fcbb2744dc638a78b746c9390f05d9d618680a2e137274af0ab0d72dc46cb18879ae5d88787d22e5785d89e95ea789ba4e216668878879ae0fa57a629a85b8cb61415e6191710643d4f28648c9793711b3bc27d2b1d60d753c668eb45cbb0bb11733465857a1e448758b4a9e30c988cd27a53a4a14f2dc30c53a4a16e87a8a0c708f2ec4b92d0c322c1265d93a8b829cc31a629e22e3bc8f2ed1b1370c729c4dca78a72dd0b3d4a1))
(br 140
(k 7 16 0x2baa08214e51e4698cd1d627c61872a822824b4b719a628a71492bd810f511502ad4145c8798a20229c8760431c792d2b88418c21c41841c63883117eb88c50f25a9320cf0f43a831cc3085089394af19a1ca12e4c9ea8087a85f80f4710f5184cf0928f528a6799a19a8a831c6140444932a096126256881)
(br 128
(k 9 17 0xe5524bb15632c5b8bf0bb16e3286590f0971764fa6a0e52125d95e14e11e398870b70909335f4a293e4d4bb1352acf510a11b2141b4751692420d323c5b8c27a87a90e14314caf2b41860651e4bf19e6986191e3944d8594604c34f4678e52bc53cc70f526a2145590f13e26a0fa4b86110a5b841cf50e625c5b95a10a4f46b93518625caf04d4c31d64245789a9ea4b8298870d622c478891843ac1acf5214bf2741240e624cc71091d6458852ac2ac4293a2a61066392b09d916136429ca274b70eb09e1d6638f21a618e6794e629321865145789a96e10e4d46689a9762e816e6ba6a27a618cd6542dc4e89f1ae08f21e6195e0af58c6b94f09708495e2787a4d4579490b2434128e618627a538ab15a368b1821a9e42479594c70a787596eb288b89b21e41cc321269835cc714926a5789d32c750b7066a6e8382bab4a0e5381b4aea0e20cbb1690f22746684e96e13e24c6b836829aa6478832ed4f03c94e21c08310e848e6274b70832ed2b08696e1b49b31419a568ab09714e11e6b88393e5d82e88593e30c45cad1394d4c708dad245c848b213a1d409713c614d4b709f08b2ac2ac4f8e213e2ac8f08f13e4f4a708f30c30cad04197618e2ec731a64e44f4972dd213d4a1)
(br 132
(br 76
(k 7 13 0x34c6d095251250d30a192b0f4c71b40f4c51d47a8094594c287a2c96a15319e5a8c70e31252d4c509d2fc434e50b51ca5781646287a508e213b09d2247a9561710da394f510d314b70e52bc5b4b513d4ac9e89e96a34c2d49f3144b89e95e18a4e8b889d3d4728e2a0822831ca70c71a65b8ea1ea4489d2e239461)
(k 9 18 0x1ea10f20e35c4cd6d21a1ad5948685daa643c6bac20d752cb089d4f4810a25a82dc256b284ba7a5a9021b4ae90d0bb17e2bc6528aa084344993d2765a8cb30a13a282be9ea9082d50d06b9161b45d8b716a27c4e8cb504c50908cb0f65a88f10b29c4f99a1766641745b81756d2045d9ea1d421e9e98a27a2ec65857d3d31454ca19eac28be8958eaae87b8bb0bb173574eb08150c3e85db0a928b683aa4a24ab4a1a107063a72d68c2a56b28d6b2a18a9284e8d32dc928579963a8cd18e18e13e29c8b19a274c54345d823cc519625c42cc715618a1d44b96e2ed5d1021a604f8da5384f96e1d4c705b8da618bb3d56106b8ba32c8697d038afa58c4e90f0ea13eca812429c5d0718baa985b85a09e93843c2d274210a1925174b28879076b43d20434a2e81083d6b53d5842c96a16120425643d3d286cc8d6986368a7883ac25b44f4b1a7a5e54f12350d992d56504eaca1849c9532d286831d3d2764355d09e9d62ca3e853ceb1d42dc5d877986bf89ea861841d5694941ae584bc96a1072dc6d0b5434b4887aba17628636a4aca850cae8a1a7a928aa27a10f35c4baa61aea582a62e90214b20422e40a7a102a9aca4354f0b513d32c6384a1532d4638aac285d83984f95627a43c8f13d29c6d05954328e2a69c85bc83a9e9eb3229e10e2dd532be08b2ec53cb55958513a2c89590721e31c4ea1a62b022de0ba204caada5f4286b6a1a0ae91e538479de13a5b8d715d49c5d98a1de2ec6b8f707d43d2505b8bb15462a8a0b711e9e96128a126be8b09027aa6227a4bc41cc309f0b693a478498ba5d89593d2ac41cbe86b8bb1869e92b2dc27e23645d7307557d3d1072c29681eaaf89eae66b86b87513ebf84f4f558c868af9234ad6d2fa5a95d484a1))
(k 8 13 0xa7a1615d19aa7a2e9e8938c33bc2ec93a0e22e9b897a364dd6d11b574938a1a161ae49d170859ae17642d2715ec284cc618e36a41ae309275b449d63276be89e86b90b0d745c57a9e4ec4f4bca4e20e9ba6a21627a8391719a2bc45c20d0735c41c9b87195e93871a76ca96a14f0d745ca998e2366682dd4f27a29ea9891a2e5d92f12f14317629d1730c4f84f93d09f27a5d89e98654c9a8b51630fa29ca782e96abc8c2a7227e246ab847a8626aa784fa4e27e23d3d0b554d6141cf5))))))))
(br 76
(br 122
(k 9 18 0x30d6516a28434d8506653d35c59a824acb50b334c0592754130c6682d4d735c3e8a33344e86b99e29c2dc679561ae598388a130d812045942bc599390b735c24c5398650866a822fc2fc711b41025b8224d72d4698a0842d4135cc33942b416a0b32d48b99e19e6b9022fc2d4c314114581039a8216e0599eea08a0a2e678c317e5a8c216d0da5699a1ca19e16a7286d146408bf1c51901ad0b334a908d92f2fc46d1503297e8583699a14b19e38c2d46b9eea088b93f14e6189f93e061a964fc812829586188146c2041cc4096a11e668a94bd1914307196a13a33c8597e0bf274c31c42a466a5613a17e3885d0ea308a285ba56186a194f19a40a122857104fc22ca2a165488593a11b274eb2fc464f708589f2a434ca096e2b455a0e07946c2cceb4bc2164589745c27a9785fa8227caf03093a2fc538971560b711624d0b0651144e87d2a446c5b96617e579ae1d614683839a2e28a16e14e579072969792309727c9d08384ba5e4e97e08b46c27ce509d45c838a335cc310b22e2bccf40449c4188ba0235c6985399a17e67845449c43a365f85f96e2366682f84197e114499ae33d53099857a8653c2bccf1662fc59126b8a2e38c45cef11748c2dd01256a0852c2755714e6b94714314e17151c6b8c28b86ba5622a7786b85aa2e3bd190308a745d2330c1530d751ca7a7a53429d2b46c2365b8c32b2778b8a322c628250c6129e2e2a28a7a4e26667840a9a565171011ae2d44995297853877a2a4ac3bd232021153bce327c4041654f44e9374049797e26e07553cbf08b12ea195a33c2fc34d3725e16a678a2851a5e28a67ace4f92b42cf1)
(br 87
(k 9 17 0x24a3948a90f3a41ed01026c5fa2e395410ad06b35d1b21e14f1ec1ec651ca8095215a618a10868329ee10f49ce33047881534ec891c613e2e87549d49304388f145454c4343c4a988a5a90111527c20b0a2024283c8609273050f22e46424c448c31c421e229e23281b4a11492e2608ea0ca49c4b83588a5450d46c652fc8790a45c56a02434404c71861d450871875304410478a719e9d8f11860f143d27455655b438c6787513e0ca1d4f10f134c43d510929272ca879392fc1c623c1c61ad0f2fc598ea1128a87283943a965464f722a21e4bce319449c448da25e8b98226a25e8796522e80810e71a4e4648690109d2fc4047111e29cc356402893a5b9511e26b8a086b9e22cc43c43ce314f14135d2510f13e35c1ed251413951916529e4d5012a4cf13524a508878a120249c8c83a9c661854824d0f2324bc8d9e22ca43d272fc21e2249a8594d73dc6512b24c46443c93a6a45c7503aaa635c358f74941950115312b4ec112338a48ea93a2a1ee1173dc4b844a46b7849a1e38c14138d6510f5252701ed191aca9394c11f42247888b871ae2928850a12d458c2846b8509c6878a7050a1e9186091b49c4f4494f145d3513545435c7894102b52510a288da1d45aa320891651f42487912b08f4544d8e31141d45d0958891c63aa6a494c1142a483e8369824549a952035a2a21e7198229c448850ea8699a07a1ae38c6d1825c45c47117121a21aa083dd852e20e2a0a5630438c44942089284188711829e96a18627a112358751c6608548e2182c28ca08925c3dc4b8e233406b1c5652a49c8368778f71d43dc6b12f29ca149424e869252a20e2878939c64f4e513d0b227a3285f9520653044507528c678e50cf1f425c9d40509)
(br 73
(k 9 18 0x5683dc7195a20c95a3625e46c53a2a2361d4c711929e18e95a1e18231d0d0539ee0a143cc742c4ac53856a868b8629de668434c703a91212f31ca12d4538b317e1942cc404c7182a288784bd6d30a31d5314e2fc41c6689b43443c54c87a0e0c754c778bf14e95851a02146b4841826ca94048b99ea7820e43aa642c8b8ef50c17e95866a8e0b25090f0a93053d31414e43cc519e31c19e2d459a9e439ca8494126c4187113a1f42b45499a28c678538cd1d43dcb308392e1d4bf01e4b30eaa981f535107224a33042023c49d1523289782a4a4aa6152a7854a7a20251a1e4342a51909d12f282548a115d28c202204a943c3d90b41c29667822d3d43d170a922e28c879de62887825c53a8a858a318e2ac568b308690b22e23c7d3043143150b424e535c404434609ae4bc0ab314404c141c5aa3218a334a70c12cc10e5a8509ae2a659835d2f31454c2798e29d2b0d711729c598c108f0729365a83d94e63a9e1522ccef3ac274274b30a73344346685f8874646396a0ea1b4a294212b1d432a121354ac3151905f0a898a8783e94221e6ba0e1ae4bcc71073bc42c285071ae5394618e2fc4ad1b0a31662fc5b45b4d70c75fd2b12b38c7785f8d752435d0d43c1426085098a282424608a12d45684e91e16a5fa0ea9821a5992e4646394322e18e538a288694543c8491735ce50e317e0a131ca713f0bf4bd1b09717e284284a71660be2fd2b45c4bc6391735c29c424a112f2d49a850a7e2fd070569ae284424b50f10e2598c543c4d4ef4f4c3)
(k 9 17 0xa903e952678d308f21a28a3e8a988f13e9298213a304b314e08a4ac4f8a089f48c5950f3143bc2a45690213e20c4484491e608879e216e31c7ba82668919070cf43c7b8a710f1de41c27cc116e29d0921c1de41c41c9ea12a0a4e18e41c20227c8f2dc4dc314ef2ac538959667587781f50710120c7784b9c65b843cc525e518978ef21e568919271de5398622e2de4fd0710f2cc274bf1de0548fa8085f8b319415221d070873bcc50478b753c598ef1cc514434c530c314638c11d509062a0e4f4a18a709ea1e61853d0f21c21e849de3dd3b09aa8e10751453965404404c5062982729393ac1ca548859e23ac5b4b2a1293a5a0f130c0bf464a7a822a44128a17e0fa2ccf10f126c5a8c70e50412724398a1e26188149c8082a441099a563942a54731427427cd305f10e5f86389597e13b2a5070bf48c5650d0bf20e1656043ea6e8598a80821c61882308629020d613a3e9e275809b3c4b708b9e2538ab1b414e11b13d42c8316442c9b3c43c47d5c462878a82524868813348516d16d0a728cc316e1f40da25cc70c7256ccb224046b90d2dc34c41c9398635ca306b82da5629cc72ad0913d08489f1cc4b9275b4a485188207313c7d3040c1224c13acc713e3aa121826b8608a398e3e8174893346181d4b31811ae5b8c10d718e3e8cd15a85812e61a1235c3e94e92855858c751c6334c329e07d0e627c4b8ea6b861a4e9a827c2f8c71642242c87a4341d4f70859022e8868d613e7184486b886912848205093dc424e30c71842d0308970f431c4b8b21744f82e8d61e4cd2d43046390b1eea2822c3c8ba03d1644bc1e4754350919a05d20c2d85f10e28c458849070d7236a490d1cc3d80e8f26080f46b83db0a5445b50d05f0e62e887424b531419a7185b8d616e448668a29a613e6394e1d462842c3e8b33ad01214a1))))
(br 64
(br 116
(k 8 19 0x5b8839270cf2cc25a8796e4e885b2a8792f2845509d24c438859d65d88598617645c9da2a19413e758c08175492ca3e88d90b08d8aa5da8a50a4a21e23643d3b394494067a82494a394f46c8b90f35c4f83e9451669393a30ccb0a710e26c508c3214154216605452848907784289d2ec2ecb312d2dc2eca73ac49c9b10b0933ad310b330cc503ac4e8a34ec1acc30a31863e8b60d71f43950f1361d61f5330b330c35d1724c1461f4d71866598220e43c43813a5d88b982394d707326222c729864992d142214ad)
(br 120
(k 9 18 0x182274538a113748cc32562ec525331122320f54552f2b44bca90ad48c66896982284ef02dcf522a6b8609de2b52712314749c5686196a284669c627e2564e8618b73d45b4ad16a908b19590b53ac305451455942241766189d1d6928978c32d4b294226e9688ca4e1421425a99a21452c16a2b4891266386389d11614e568b530c2b4cd0b308b35c6699e7aa2e0e32dc4788ba5e25e2ca1ea2751730c75861a4e5385b8b31822ecef19e24a1730e625e2b85ad3d26253c92aa65b9ea3042a69292f2ca5d828ca70972ec3d49d30c4fca08c332c679ae8d830c6994e2ec478978c125c14232d4f1311ea19a56a6e1312b49ba7a5b89884584f8cd38c51a6e4f44fd431314bc608a18e327ab88b38989c650d6308f2ec1a62da9f9633d458c9fa620b54fccd4acc70b509788524e4c4b527c4d8bb15267a1616532c49c608ad5144c4498fa4ec2b446c978552d46082ecc1514cd031c4ba624985a99633427a2a9452ca494a105506b2d4850929962ca5249330432c9292b098a2a7793a61827a50875276455af0ad1452a4514a113d2565ab2a126126a2aca16a2b46099a08a1943a91524a05f46cb517452c9586184eaca9d8458aea765489daae2ca30d4909d28a594a116c093335650cf5149284949d30ccb35d0f)
(br 96
(k 9 18 0x7b88789735ca916e1524782cd2f11e518ab10721e438b293a3e87786687d2ae4fd0713d1ae274519ee928878ef0c53348b07288c98a5489d08b27ceb13f25e2cc15a6b89f166878ef1c66187b84493e4bc3bc27cf70d491e5a4358a98fa8383bc7d16695a4a2ca2cc28c59a864c4750bb514194a2a1e8488b8728a313e2ec5a9d621c16cc301749b2dc558758b628c548fa11e27c5c47528a2d5094b438c5989d18a16621e41c5311617696817692822aca478831252cc41d2d4245b051a4a6b87e0b317c45c13c9b16638c53c87071966166a792e05f25c55cc313621d2b43c12e22a6196626c7188b91e9784f8ad1361cc3e82deb08ea2d5091d615628c51c670c32ec0fa2fa561865690f21c1562ec7d25d0700fa3aaca8494507d16a9885988f09b3942d49f3ac54c8a99a7b81f52b18a1d6a7841a8621e7186191e26cc7022cc50ea08a729150b445ccd0aa4c442c7b815d3343c2a88599a454838a61312328a96528a1e4c310f17605d28d191663e851945424d724c31425d250b516613a2cc9f1c613a35825cb324cc30e30ea24c4e89b91210b4252b2763e842c971462244e84f98a4d88d8958c30c346c971461864244f8cd43c2b44f84fa1e93a0e0c30c343ca784acb54242a4cd10b12530cb325d1704c49b1462ca66a1e27c27cc310f4dc8f09708325612528a4b936848a78e61ca9389285488f15ab299a24e1f44782cd2b424873dc0ea43c1cc8796a849450359162d417c7d143425271091414945a8734c4c71333143e8892a42a4830f621c6180e2498890ae5491607b9262f90f2b415287936126598a082d84b8554f4494a943c3993a0fa2d47292528c08ba82629522825184d9ee1ec61854a162b44f0cd1251f4628751864789d82cc9742c9f35ccb)
(br 84
(br 122
(k 8 16 0x11712f3dc4f95a2ac4b827c8f0832245696e163116424a314d2a618122565073274b70b70b741c9f35c10641c6b93e25c4ac20cb09ae23cb742c35c5940c2a991e22857131242978b2a162ca15c8582593124297a5620e49c1c52123226e858518ce4f8718a350c5086b10b38c5392b27c3dc95a8e12613e5192104e8e2b09ae1464ac5388928e35c6707b9071464f85b8be4184212f17d4c48c9ee1ee1c692a2a0fa0961c63ea5e17c47a3613e2966ba16286143126b288f35c41a2eb885391520e09f45483a4a49c54c97a360734bd1716b14b4944953722e8595a6380a14bcb735c8588310b16e35cad2cc24c3dc8f29e27e0ae46c8b9aeb089188f5c41468392727c16e9f87291e27c2be95810d5f35c35ce525c14c9f8999ae9b893a462c65c52d42ccb)
(k 9 17 0x6285d94e428a10cb166196168a110f1193142850b1334553126c232a0863822d0b24e62a622cc43a8a2b251453a76087a626586598e28418e11531c5d82285d3145b1429390e3e85392b05093e20c4984f90a638b307d2dc11e1ee539451664282790b11e27c1f50728417c932ec29c5a8b710a729d6196045242499413142ec628b62ca14324d2f454504b511721e5082dc594ad6443945d0cb31450424c32ce56444651b13ac08b29955c4394a091222a31422a922854516516e634ca85d8e22dc2f10b14c175071125a9450b888ca8241d3b0a118a2e8328e510f3149391722ab290b16c504678a11661ca5b89a1952852112b14949414695895a1e22e9baca25609b43d3328629e9ba162c620c51a0e26628c9f32c7d06516a2964cc9792b1d6628e5072996284f705d07a09d0ad33d4132c62a3614942c4cc8d93727e27ccb2ae2829da4a1263dc85a2a1252922850b0c553c14d2850b2d42848b43d3135c33c284b50b280f4b714e27c4c52f2d4a294209f4ec6505a90e35c3292608724ce52ec27a0626b9a116505714e5a90b13eb08b084189710e5a87a5085b126514c70c702589e0ab2d4a28be95831d2b26c1949293e20e5c49e89294d27a8589f1715944c54543c236558b722e7289290f28a5041c44493139416a3944ac65584b89410a31c42d4895944f9ae65a1208388a3152521e45421e21ea29172b4194b31492662928ba2a19e27c8784b8ad20cb50479ae1ae22c531631ec8d98a4982683d1461de16a8782d5070791ee87871a124f8266136298f22d43998a6b8ba1c624c31c6b2b4a10a0a8a59424a638d742c24c24d6512538c13c459123282c6a088a42c19447823c8488a42cd705b8ca87aca2c2939ee04b9ae859410b892e10b0c2449aeb296a1ae53c5c50f1412169f88f10f27cc532ccd))
(k 9 18 0x6384489e8850a1a0e42c4989f22e2e99a19535c551530cd24e8590e18e41c5b8551ae19a4f9865a84e81648b25e1ae2999a29c05d164cd2d453422eb68b50b4c313b0732d42d5271d633427d950b514e978435952e61de9586bada618aa6284586b96a41c41c29c5f1ae27e478ef30c2fa8396d4bc4b49f3d40751ee27ea687b8bed2828d6d4bcb51de0d2a0e2da8596a4f80e4d71eac2820e61a1a3d42d5171deca8fa16516714e6385b99e2acf510d0a30d62ce3e85953d35c31d433d410624ccf1aeab8504f54ecb50b70a096535cb506b96a5599608324cbb0a30a335c35ccb3344ac7334c658988a74f4a18ea638cd07305d1546681e8491f4bb1661a628c27a216b08ea3684797633443c9d30c1b4a282a1075149e855ac20f2175310d427c6855361429c7b8a38978c34ac2dcd73ac2cd4301e8731d4bb01d4c7176d68fa3341121e466ad26146b466aba1966b466861ae6a8851943186c088592f4f4554940bb13c9704f25613d2626387320c4387b1865ba1e29c530be14e534a89654bc4aca78a70c2aa62ed0712f49c7193e1535846549f8ca98143c97a7a2fa838c090f2e69889eaca2fa5949ea4a09e21ea9895a162a69f85d8be27a3d89f614d72d40c754c31d271a64f8a289f30c54c9781e44b94e2745a98616a66a8e13e2a65b8b31862ca2accd18e5b422eb6a7a18ea2a5616a16e16e518b51cc598b79860732dc2247b89ea5854cc714622d270c30c328c970b5334d73d4a142422e27c619ea56919)))))
(br 96
(k 9 18 0x14632c5588f1162764cc23d0f22c8a9335645956d09a91514ccd07b45c11eb2a125784d4cb2924e813e4196623cc31710b34d52d0878669ee18a8490714c2281ec4f91246c8591613a8b81043930c93046caf0d714930d154c430c35c9312532c30c24d312bc96a6a29218699ada0c324e22d353341b430c4985788f22c41c8ba921262299ab295a1ae0cc35c5b08b9252ca2788b09715c39449a5e57813ca31266587588b9272bcab10f1de32c9392125a4e82caae89724a4492d15e848fa0b307d30c9309389265872851a161266189f1d64384c43e89d32cd7038c8914332c5fada0aa24cb31191c61c68784b97e45d5905535c166248ab11924c518fa12612e24a6257828657849a7a15e96a428496a1490a496a21690b4a242629952ba0972d5330b4266ca95d09f2d453050cb509f3ac3ad2505aa5e8b8838b9a2e40441c93a8620e92986ca8aa24a04fa1e46c15c792463bd3524e6185b8d715e43cb54c411224c478da4941c6ae9862d449c224d720e27c53442d3d2d461a428485b418c2792552418c20e9393b13d3502796e2bc084c70c4891f4a1)
(br 120
(k 8 13 0xbb13e08b1861549f014d0f23645cc32bc14c57845c9335cbb1646595e4b89b13e9884b89f15429a2c85fa6a32cae8fa59430c65a765a817e7a8cb2748516922a2d23d52525a4f422d650935745f4ae8b5484ad0d705515c65456a5e0b553c2d5271d63d90b08b90f2d44d44d50f0af49c2d5951ec2d50b0590c8a6a5a88d9175256533442c4584794929c909ea19a1ea4587aa4a29c9f22424ea78f50b70fa99887a4a45c1d6214b71a62bc45cc729c0c442c658aa35cb50c0a2e43c27c618874d40c63e89f2d429c57aca1354949e892a1e4059510b1a645d0b13e1f47791710e6184f9767a8520a19ae4b89293623d3118f12112b4949a887a76ca8618c713e15a92a620fa26e4c59549c30c5951713d48428c4fa6a0a731d0b3d43906b96a0418a64bcb54c42096504110f30c4f9314941544053b15e49c928eb06ba1e98b2a17611e4042bd1730c8588b86b98614c9392131cf5164a1)
(br 80
(k 9 18 0x20e618a998e4ac5b45b49b12e4f430ccf9915942cd2512554412e8598ac3863825c9b314b284783d30c545254bc2cc224c718a55828cd71c61cc29c4f4c311e4e87aa5e25635c1cc891c65a809e49cc71545784793a2562d47314c594594d729e35d3d083126959430f529cc71662a63d4a19862d26059509b4c46049c9632d292814c538ab31c698a33146d66434c518618eb09742c6d17610b3ac4998e27c13d43ca79a927641d815942e663873146314618b30732ec5585d8fa92aba16313e4bc4bc9d2ec25e27cbb1072ac25e5d96eb28b305790f176b28b2a5e6983d89f32c5945786996e2ca50ca6976ca827612e97a0e3ac25e49a1e12e93897a2eb298620e43c27c3d8c361c262caa5e5a8978730ab11e29d6308916c4b85a8e262a1a11b50c1f4d70d73dc9391726e212838638b99ae9e8958b19864dc3dd3b24e20e6b897849d0730c4ad0b4fc3dc8590727d9511b18645cd285aa9a4f445c35cc310b1865389f12f13e638618d72d56d13d1d62c611ec09ae1d622e6bada49c9db2a0a75b42ecd718e27c5cc31d6d3ac5b45b4c724c51c3ad3d276ae84b8bb45c1d6a99561735b52f077ada6945da5a8498a1de23642cd707d41c9b88b95e26e93a6a0bb42493841c35d6d42499aa60b7a8648c9c93f25607357d3d41c779862a24252f05da121ae26a8393d2862bcc303353c53d2f46c30c578b316e2ed173d5210638791560dab6a1214f35c29e859d653826c5750728c43cd330c1ae6186195e0c25393903d0a330c4b83c83d2dc2dc53a5e07a1b4af0ae9466b8ae90d27a55a12b286b8af10d146658518af12e184c31f42dc69885ac609d0fa8780f50f22eb18639ae6180f261a1e2bd310b715ea7a6a0839462bcc309745c2bc6b8a310734c9b96e0ab1b425e8489f4848d8a68558ae8b90b12f0ae27ca703685924297897a362864d50728e33e26d1730cc73d501)
(k 6 11 0x2922927a82999a654ae87aa6a09f2ac2ac513143942ac712d43dca387b25e31428c42cc510716aa987b2d4778d72166689f24c18a498af3947a84bcf540521)))))))))
(br 103
(br 88
(br 119
(k 8 17 0x698669714d420cc323251434cc517339434c41cbb0f70a9465450b8a8a8d90d0a508b30c3dcbb2369286998a106728d20459a64f99a2ed5912314b28669a8a1863e88705d8619a612e718d25286989717630c7197217628ea2a62296938699271862941a4a2a329d8568e546d1f15b043966a582b4cd1ec4b88b024a4194627ca291548c729364ec294459762465581e4e50ce22c5182e852a9e204bb1568d82ec8d08d08322c4086b29453d5910e1724d84d88314a988464a51064353b34cd904554b09f4cca30ab1232ccf70c31c6458971070c350c545332ec4cc30d23394f5)
(br 123
(k 8 17 0x1ca5d8d350c4353720e14a22e8c90d20e4dc49d4f05290720d3b0458bb294b94b40734349089b2a65d87284da0e918a188b9764195e0d350c9b84597e41c2164f8e513134c8d93619a26d0d0bf4d4d912728a26221a4c4e526a27226c5691929421e3c89d2e4d90a91161e45293533419a232529711524c4868a7a6a07926c41887394d90b6ab96620e2cc5c48a85d96623447871106b8a2e2e29f820c56966408a1a6a4dc728a196d282908458a18bb27d0748c2ecb88a794345c26e9f84cae226a2cd5322e4f82f2418811412f2478b350c14322c8f14613a1e4b353c23d373950b3d43d450c8b0f50b9a4e2021065d9353d5431432bc99a2e13615e45a1a13323c448528ab1f44c42ed152664949b2a41767a90b11746c1467aa6627e3d43d5354c43d4298ab49c5147d0ad12728c872cccb)
(br 113
(k 9 16 0x9389690f09747c9d94a334334ac90128e578878ce4e42d68f931045a3e494af057a1e6593b1ea15e47c919250af2d42e2788cd3d414e348cb11f25c5794a8c8538b514f4dc3d45292e34d0b27c3344d8295310d34ec25cf510f3349f15a46c810af11649c6984fc9f05394b27cab92758d0b0af08b42d01055c85a8a8f82d645a8a6584c49f2bd0f09ea1e8da6a13515a19a34c4c93e8f84d90f12728c69a5a2027a96613532c1acaf23e2e4408a916616a3349f09f11e2ccf50cd2b40ab2bc9f31521012e41a7610120d2727225a11665a1e0971a69d93e5282469391661825c9f09c96327ca3a3e4048799a0c524a3686692322ca192328e276b1a0e4c441c48d3b53c4b93e28e9f84d86708b20c20d3949c2b24fa5e1062c649c20d5751c548b194f0d34ec9193e8f89895915722c29d2743caf4342245188f28223e20cb526629c09947c8b14e1471c43d8811064b98611b25c25c5194a9d82a52d18614e30d3b11f29487041a4e30c9b04193113613638a4626249d0f2bc11f1272648b12713247c0d64ca7e52c49c8f9064b8a342c998af3d4e5)
(br 133
(k 9 19 0x29426a9e8691312b427c458a353ca70ac9a654d3710d1caa18a0a0e2cc22e9e94316341c3942cc8ba7a27aad8728b326e8084da1a41d2712316b394a2886ab217e2642ccad4d41a4a5102618294a716650c619074ec27c34d0f1765ca5a1a62ec204204564a1a6a4f99a10615a2e4d345c2aca910f15a5988b8b330c4f4e509f19a4f8a54d46188b0fa30c56a6a4093f06999a30d170cd0d34dd0d0730a628ca90a5083186c09ca4eca73349e94f24eae84188f2045f8409721ac618622d8152528bb5144d43f16a1174f4838ad30c28c598a510d30c5aa4e968ac8b92620b908128d272629a92502e90727c8090f1172b4cd08b0834345998618643c4189f2d422c514c33944d0cd22e09f242668c32d4334c50cd43418a6695221a92821d272467283589e90648c4349089734c22c4197614534ce508b11e6194a34a3e21a4848b89f1312ec22ea284483e88126c4795217622e8793a1525a89394652890893a6a43813a569022d4c332c2e4205070832fc45c8389a97622e0811f4bb4950d21e2b443c1025d9365c42948309a8f2569661761765284da625484d85f89d2e40baa791526a668348459364d48b94a0a61148b95a21a49c52a0e4f820c8b13649c50cc3394d90bb24e13327c2664f833ac65c480aae29d3503983c52326220cb194322c5c49727d3f0b31351352c65c4bb20c2e22285da6a808ad0a50ab28a9a8418975c49f09ba662e22cc8b15a25c8145c27e41850c831231024dc8f5048f84687913a5981148311e22e618ab13606190649d1f0a192320d4f26e1324d91613a24e3c96611e9982d4c31364baae08f28c30c9726649ca7394f5)
(k 9 16 0x48c14e998c326259853a7a166bf89a8b34dc0b914a13a6196627a8090d5cc30c5d8a99a62cc4653359c2e41a6a293b29424659a4ead82d53b2669ba5a2761ca4d88b97604e897394bf30c4cd3700f25b9365c48ca6615b2dc262ada4a15722c6748c26a988e546c14ead9194ecb336448cad8539a62628d93b069a6629d372bc15e5183da760bf3949f85f91661845821cc34ecad8bb2cc2a42e4988a7276334b30e512e29cc346c22c5749ca7654cac85ba8a2762ccb919a1ca8d8c334d1f09b13f04f2943d8a32a44fcaf0a710d1f45793e10d14b276988a5ac69f84fc9b48c8b04f4b3a46528ad95e4cc18a91a8a8b88b89d916514c313d0a55153509d8c322ca288b93a28a24a186408a722e52a32234294ad0fa599961762467a85da3614a276548519ea658c31a6156202918a7a8615748ca18831462666593e5788f8f524618a20c5d8418478d29197623e1a4d350c8b19615e24e558cb047a465d93e14627c59ccb0f52ec6985a8814b420caf4cc58c2bc69a9e8d8454af23629466952908ab8a90ab18647c22caf4842bd1b1a6a984784793305f2bcb1a4632c404a988f8f52ec4041eaa191f06723cbb48c30c5595e32c0c54852326a8d91623634c274ad091a8a11e6189b1965d850c6189b34c23e5da464cc8dac61b2668f52041ac4d8cd1961962ec5595e54a2e1861869c828ca3a462bc30c8b15618649ccb20c1b49c9a60cb4ec4d41b53b30c30c4eccb4cc564d343c49c9d8ab03ea4e6593e06d0711f44508b2244ec9999613b15b544af0a395e99a4a1332bc9da2a19a081454459512463e9b22d4bb43507)))))
(br 82
(br 119
(k 9 20 0x14b0ab34c458bb2d656ca18a58671761a69f9274ec34c9f8c348c1cc448bb46c2e428cab12e2fc9d97625e56a3627625e5c822d3b3950d0a945c0ae408a0859a2e176839522a25050d4b42629ea3e0a30e2549121561728d92318690834d3b22e2766191f0ad1168d89293308b20e46c92a7621a6191f2ece90830b31d2729320d351c51c672e27890a13330c50c998831865d8e31e20f148ca188305d936998729c629e514d30b9242618448bc8c34cc71a1296827d4b0569a68d88d97615a46d430b91323c4e30c707334d230698712627489924261a3e106232116399762322e4789070e2274c30c310622499a120732ad1b05f17622c2ec6717327ca38e528623e419a613e20c398419a671a76348308e50ad212116212a08c33946b9320e69081764493d089242a0a12349310225091845d8851c4544265091e41762cc611160c24c410e59a82728d713e54819c7ba8e31c908a912e35c4bc46c4ed313dc1cd212ec0e247c97aa24844395a5c88b8598ad1732ed1b15730c46d2311b0ce34c518971072ed3308b1a64cc909231ee13a83a760e2484ab861a628f9d21332768c94320e46c1a41f4891451c4bb0a94c46b9e24987283954110912eb88102699868f9322128b844a0e26690869819cd313aa389f069a424cca897622e9a9721161124f82250722e5d85d9ae789ea24e1ca1ee4f8a352c4dc9b074a0e1ca5453b11645c1aca9899a5e25e51a125d88ba8609f2cc2ccad48c22c39451a465584cc728830e547cb317221256897899a125d82cd4515a2e517147176839a60c21ae1662ed412625483c8a90c40990f259ae2cc8a88bb14b3c58507d0b335c2ed311641d25d92f19c35ca9a6a171504ad14b15634c91902059a827b83587929eb08849461667492f0e92040824c9314f4e546cd9)
(br 133
(br 108
(k 8 13 0x15d0599334dca79ca1169a852c7ba6e549072fa4dc413221ca41c45d252a4704495911641067a8a2a4acc8e92baa082cc59053c7a8b229eae96613e9f8274f507d53ce51455117f15d1641842c98e09f32aaea7e1862cc50c8b4d42ec4d952988598599761765c85c96120c61443d171ae22e22e9bac22c29f8598d74d458447952328418599ae07d644e50d71645c9ea13e0fa638bb1ae838505251611ca9b85da0e1ca4fce926c810c309b2ec26c6b0bb1025985491e13e2ec8309b43cf1)
(br 122
(k 7 12 0xc71162cc4f8bb063ac69a89faa25c814638a7a72816a40a2e2826384588127a729124c428c2c8ad1320ab22cb30558ce22422c518d6146224428e225e21c6109711234830c991463c9ca80822d1716616a30c51851a6a2cc5f93e2ecf1)
(br 101
(k 7 13 0x83176908ac85da424f47b8a33944f9129192e879431012cc99887ac64b9412662cc5589b39412e908b335c4845f9761ae11e35d3307358c58c631667b849c41d6356c5d90f28c1c650cbf1465149f2a41cc4b88503e9025d8a312729e0690e24f4c30b24b89d1660fa518b094f1125d9ca28a0fa5d8a327ce9)
(br 66
(k 8 15 0x4ca0229ca08809e2939430809412a440a8a286434c30c31851d28b830d411274050d0b09025c80b244a0263827c813c440449d4128653c4f8bb10138ca90539372c2939cab2815a5c8e92044b58508ba02504a79312a4ae827ce91761765c9014344f5211cac08808bb20c23d0148459890886a022645698e27c1365d902574564bc9412c27284089f0ad2ba599010b34342ac5997613d286ca8ad29e40521143394e9056cb30b34dc264e320e938598e35144847290153ca908312127c549e2ab87285c88693e3955105a8bb20c5989f15a39521132102394a908b0bb20c2a4ab24628c59a0221e40414e4093e2b2908ab952788ae8a94c51f0a914e41c53c8788313e2b4b305da7a2b5211314fc2e4990a9044a4228c8b0a92cd01044a0241c71817cbb2a42a49f434504808e314e7288785993d1567289ea0227c394ad05f10623e728409665d9d21312a453d213c53b)
(k 9 15 0x5594623c30e839060b398622c831526b835c8353c41d370568c741c7288309929c30cd71ac22c55d0d10731c35ce508f2a55b0a921a2042648693d394569c60878d635ca9040a124846ba7a0b74f44c89095a5c8548ad2422646ba0e1022a4204bb2b6788549891060d62a4990aa0e5264459860c71ac8909f2b5014b486a5e3941f4c711628a1724587891e0d6979a635c1463595618e2ec43c6394613e698e629e1cac5a461462b48398605598e808c31a620430c8b0d343c6b8a78ad3955b1210e90b91869091645c7284088b51461c9f0c335c830831ca71a3e17221ab084f48b18680824e9e952a0835cb915230d21054a02202ad880a6e8486142fca94048693226e152809e22620b74045683345a90630d3d13e908719212a42d46989713213e54854a0286840483080906a18549c67285c89920e2127184795220e7898e9d83945d9d23343a51718e42434c4f8459ae31c568459ca1d22e4bb48423c909520e60e620c4490722c5652308b30d011850bb4842ec41a2e2da28ac292127c2ac20cbb0c734d5d3c427e548830a927d3147c69)))))
(br 123
(k 9 16 0xa28408831ae5588690f2123d4578a92340713951921a4244da8222e2b85044d9b24f8136395414648684da862323949097f21a5594f4bc22e4190114623c4645da6e20255890849840a42212484a91d25d9530bb4d42a4639568381f4e9055a5a5488c850cbb5c4a294b27cbf0809262bc2ecf51b2749011ea1ea3651904fa325053112542571119173404ab1730d927ca088525aa286ca6e59a460a311620c20d432ec1512e44485195221a0fa3593e5d8558548b92ecc741d3b045a022b42bcd709b06935c5f9ca1b29a85481acab1466b87291e24283aa613650c5489697e8b85d8485430a18d28b93641c81091a86242405070839364793131c4c44c5531535143954f0710a9a864387d0f21762b44c4a920208b2a4e5242428d755c2152d12f1ae43c808ad2bc20453c9eaa6262978358729aea08a093519c878a88a9a62569b259a361165043091b061464458a28fa6c847857224e52424341714c49290f0e5464d911a5988d93110d2362dc276869212bc21e8d9660b33954b22c9989d84ed0d28a72855a364d47d08ca4e8b9d214b45c59a1214329e8d8ab24e21e45d4b16328609339492a363484fc691469d8839711ae27e24c8b88b8e6348349029983490706946d890650fa262928b8a6629e80917234286808869014ec2028ba3623645c848e226e22e8ca6621a27a5c4710652aeb0893a3240aca13f594909192362ca8b86b91924e2668d893a2e4ece520e21a92a825499625a31c9086389f3d411e40896a1a25aa893102c91e1ea56a421ea2ecb32e422e4284991674831c930c74b47a83d5092cc9a93221e28220456a2e22c41ca393915a6389f26a6c84248f4ecd3)
(br 113
(k 9 19 0x4b88b051a9e4fd4b46c579ca4e53f28e29c6985495e131334c702b8993951b0c715e9b846d3f12e9989891b49c27c7290d24e44a124bc48cb91e2030c5728e29c7910e45832c8b4fc24c5648527a52cc703495b1e4af09915713d4fc25cbf15e5489f9661322969f98e8d8aca6e0af4fc63a5e80849ce50e62026383c95e127404b89530e5504a90af27627a4bc989273951b10608b24c7a84595e32c9f46409755d1b0a29272651913127c2bc54931022d572a44f4811462bc6988939509034ce5264831720ab96a4f9e20c89ca435511523c5391812e24c4ad47c4044f858c9192f26e4f854a0220256880a6a63828c9793e2b44186395724e80aa615210241848ca915e4fa1a838638e512708755c59952204204990b33c42ccb91590b34f455d010a31063c53120e17e28c6693143493054886a12808598c230c4086393f26a5ca5a146099424214b91e245863a36102464a288dae208b58c8da625487287297155c638a352d1f0789160e2849310ad8b32649796b08b2245ac6b40405b1c509266548334a946caf10108b1572d4938a5a4a4cc52c9e89eaae16b25d3f42417e3e93324a22d452a409e1e42d87313625ca90a928c8132d0f)
(br 135
(k 9 17 0x12503a4632d6b189e919102618931467286c8539ca2a53f09f09e9b2464c313d24d1708109f0d722cd905f2a4b306385ca6e314748969464d89697e1b22125cd2f2cc56c17622c812dd1f08b13623e63a0e69825d3f2121d286822d5b0e54dcd308116313a45aca7289f20c16a5490d24c4346993528c56cc72a613716c0b69794e1464e48b19659847c6b859a12a989790919a25e548e910122d0d0b54d4bb13123240486828ce547c4f886a0e26263835d312022b44bca5a3247c4d43989a98e54d3d085334b330d3b04da2e19a8688c9ca2960ce4dc9d87e27c4b4465514bc234b72cc3942bcb312616635d3b28c59c1315658b2e2464848f223214e7293552c4249890d1ca5f82bce5166749962762765989f13713e394598a320e4d9a62b60cd1668caa64c47482fca925e3a50d26a5da660669661664c4e90c31969e86694e1090e94c4cb62d7109e99619698a8a518834f441ae229c4f4c313b2cc16e9da8a13d5c54b1731065d829d3d32d1f065a6213132c4c4e95c4146658b347c5d97e11628c4d8808a309ab129893d19a23e4f48084c9463c4c304d8852a4438992fd7159c28a334c707d28a4ec65a6a838618bf08b9d21e44ccbf126658bb0bb1252621528690132c9b08088b9d26590d17e41898832ce92046394e2ba2766690d41c690930518d331c9893647c418bf14e23e4f4749962621d2b28cd12728ea9a1a19651426d5345c31c9388d16e29c658672ae59ab69181234fccb4f44381ccbf26c66848d3f52c4cd2f09b54c51824cad14e35c4ec670968b756c4f4aba3e13d2bc6c9aea986b9861b252d352cc2625194b13126c54caea0e2c22a6b8901262334619661362cd2f31c62cb98d719a2fc1866b8809532cc24c2cd451c4204c54f45345c46ba7a3c52f06ba7a584809d28b86b861a3e1522042fce95c430c84ac227a3a45f8498971465492f4c431c28ccb16630d013951b)
(k 9 20 0xe91ca458f516a2754b50cc304191606b0939867490122c598b50e927422ca9126a59330748a950caf32c2664d881116266419760594c322d4b06ca7a55890a5a2fc57a361e228c2bc968f12a430c919d227648d010d728e408d315911624e176204968569ea6985daae2bc2bc5d93ea18cb2ec618b50e634c1568089f224388ad8f20bb2244fa1217627cf10bb3a42e4428699ea32c8148c15611226c359165d82ac8135c25a348794051b12d12d2ec7a8d708527c2ec931962bd330cb0968c68d8af13e22ca98498af50c5042ed5715e2ac164cb48ca94842ec1aead95346c6584d8cb0ae99a1762bd210f23a48b48c1f43349b1969984dc5f97613617e32c9f11e24c45a462ac4045f8bb1ae3351b2a41847892134c2664191b0cb1431acbb11b35c2466593e1a6569028b828c939571414ec8b03893e5d851a6632c2b22fccb2420bf1334bd41133484bb2a44e4484b934c49c48ca315623e6985c89d8853a4bb19640a1a13b26e5d82ec56811c7d27d3b25e51846ca32a65583388d97627c569212026185689f06c9462764988b2ec46d0150c0be15e425671b23ea722244788107d2324f8b3936282569460c328d0109f15a4e48099a202202519391e417696861a022ac9c8ad95e11649a4291827aa095a15a908f10a30f21ac978ce46cd331d07))))))
(br 52
(br 113
(k 9 19 0x6688696a0af2b466a4212152c438bf394628334810669024c4ef056ac6236a386292d43c115390a48d61e53108a8c50cd2d481262c098e1072c611a5692345419a53d0724e25cb5042ac62b50b23614d2d42c627cb56551f484b906693e20463845881020c810fa4f89714e63827c879020811f4448a731c3344f4c724229c8b4fcb511a7888d8871850da3949f29215a394ef09f8e227e8c827c8ca7e789490a5a1272ae243415aa08f10b89e22b4cd172639320af09715e2649f2b44589792119a6390d4040fa6285398e22c21c788671165389906390e3e90a1948a933099314728968978faa08b549c1ed3b10f10e13f51c4f455ca4a5e28a5fa1e2923c89988da9256a620fa0ce2928790e27e27c8d8d62fc21c5f93d24a4c4ad58409746c235152b521099a0e43d392e4202a491b1ca11621e7287293224a53a7a2761ac0ba8793647c5589fa3697832829d3d25e5648518a3c845851c8515a53a4257831d3d05d07121cc50c51941acb524a15e08b47c4090f20221c46d414f4e50b50ca394628f213e0b8aae2046b1311e4809410c521ce5097116a98a70b518a9fa9612e2dc51c3943956b4c51f08748c4052d2fc11f1c492ae20e209662877a4ab08e55642b44988b485090a3a822042022b56508b204650ad0a49792b43ea8213e2c93921e8a82e4810a48c7204ad13225c24c6109f17d2b5212d429222d0127ea281026393e43cc5334a9)
(br 133
(br 91
(k 7 13 0xf703d51735d4b27e20e6388ba1e1522b44d8909ae18e8784f5011413a47b92139445c9b86ba1e2ac204ad08b152808e60728a66b87b98b23c4849b2ed530730bb2a486883a4226e72a661528088f22c338ad11f39422c7311f2ec4c41d2809ca1b44093f12d4843950d26c1d2204e515265a4616a12e458458bb1092d412e458a716499a2e0919164c8b515a728728da0da3950d20c3d45a89913a21a668879212e4d3)
(k 9 18 0x12f4cc4ccc519629235d432a4314cd0f12d42a450d0110634c6394e2241163d8459061125d8851161ac630e6266c98cb0a59164193e22e2e4418cd1673d4d30cb098a7e2d45c92104f97e7b91609f3dcbb11727e484cd50c17e4585d93618e2d4970c72425383a450d674fc2fd2f0e952c3c86b19a13280872a424f98609918a5f8c708699a484a714313317617e26c5daa631c530a708b136628e65484187113f4c49096a2ead60ab22c5c41525c8629363d53108522a9081c4a912e264748d92622e93e05d5c422a47cb948415f2a4bea92989760cd27c27cb513a4842d4594bf1492e226c5d24245826d272a4f10619e24c42a46591f2ec2a4c7038ac25c8618788e2172988cb2d50f0574cd18e62a023955904d8c319a2ecf10d709706b1064f8cb3c4484a72d4334e905393e30c3a4ab1361d26b8439761e49d04f9d2484ad09b3642d6b385a89b14930c53b020e630c4188f3dc478cd0f21ec9f0cd35c5d8ad45c2b430d0f106116a1a7e14931d3109b18127c4b8669ae8684ec850b508d4554914d2fa6b8d2a3e4b5212e41760bb35c9d3a41acb51b2314e50ad05327c878bb0c527a176478ad136292399ae29e2b423d3d13d2ad1f09f41c1ae1729d89fa629b82e4d725c66a8613e2ac2aca49ae27aaf8e515a0e6a584d826c7323e538cb43d6312521a1962c2559ee22a9084dc8789726c7919a9995240826c659372864f854a021962a50f09b91f1373c49f0a958c33454a024586690713624e23e788b94f447d311674dc4c54309b18a3350131c1d22a5630cd404604b943432c5d9011434b521109101167424ad0cb286618b504049b21ca9084a963a49ea3e1322d4f539523))
(br 123
(k 8 17 0x9b8b3a0e1673d4549de1722a49b0b913f3348f0cd3a4395310cd1721ca2a4908c715e1528090f26c2a42acb919a5f8484459531ca3bcab35c2fc3942b4ef24245c9b19a2d49346c286729170e906d23d2108f5cc1ea4249b59c1ca569060f548426ce52fc3341127aa42838638748a941c808e524220e848548a2a1277a760931de1aea98b927435c779150ef494439ca49424c9b141455492a42a44c49b31c90826d2729e8b854953242578cd1171172a4ad0bf0a941cb546cbb044a124344c450c49842a664e818c9d23426c2dcd917640889202728b98bb22c49425c7d14322c4684045d88b49c1cca18a0a6622d3122a24c9b09b12e23c1943e91a4544cc930e522cd713f10224a3294b424a912108b10d24ca92d4cb0ad2623a443c2d5210ef1028b8205170ad3bc90b0221e98887a1a5c845c813342b50107a87a98e484ad16a8485a8cd125424808b9264d3)
(br 119
(k 8 17 0x24c4c44d8ad16e7285c8c51166b87489b212a2a4a9985f9ca4544ed532a42a4851120d707d4eca9234266969721073a428e24cbf0839267488496e13640a664e89293333425e5c917276335430204b90fa224e906b8ba26ca9093274215210932fc2424b99a8d9760b89368d85591623649a4615a4542125697622c214e519a19a628669e208c95a728cd2642920bb2e4f51ca9089997e1e42e5231022649d30c1e25d8cd066a323a44d95a0e928a568f113a61817e389410f54844088f2b415a4492533509010a5389f3a4c30ab424c50429452ec3d52109092323e7a86687aa428a9452b40f22151523e434a28c54e42ed312e4d3)
(k 9 19 0x1430c309319639a6612730c264658a90b529c4da9654c5591624257815290a662ce5f8cd2ec10258c8b0ab5cc2022d49291624a408e61161cc5f976102659330bb14b32d4314730d1b11709d25a5f85488b97e0810e62eaa6548630a94cc2fc2fd33394424c726c54d1f46c41813d4243953117e4d91f46c9307491b0c74c48693691847cac9529d8578394b72122bc2128b8e52fc9d14b17e4f8989012b458c4d839a1248c31435c39ac64ec45d234f44ec4f406b3154b4050907291552d310a726c930d74cc0792b54b59c0f2494af56412e26d3308b48cbf2a40811265489ea2e435091e25a9960bf19647c869492024f86d10d16a2b4810bf1ae52c35d1b1968b826415a989724051f31c264809ca618b0897a6e15925e408e926c1c4bf23e09d36474ae20a73a452459d2312f434b917e1d27287493e9885787495a13e66a0269a1e17650c2eca0a6611633449849a7a8d85c8af23617224c2ac5d93e13e1cca92365a86582e5431a632cb505f96a2ad1b22c1a69989993e19654a2a0bb27c2ec5597234c28615911291aae5d855a4e459ea90899857a461212a435c908ad2ad1b0f534d530af2c626c2ecc319654c48c4e8668c516a2425c862a12698b08891b2ab848cc32bc658a38bb2464051b22c2ac2745c97632d330b914e33434d6311b35c4d83c93a06b2ec6588b27c3d4749092b4810af0af32c156978bf0d6494bb14550c4244f4d719a4851b2a5170a09612426185c8b08cd43cd30bf24265a1a1d24845a890a022b40919d25693627a8792119a8d9431394ec26c66848cb9212a286696a10a19a5a85aa129d9151ea5d84984190215a2e44c89d4ec22a23a361d210d3a43c921215230811212e4b530c28a7492f0ad2b69c8908ad48c4bd0f236404d331d07)))))
(br 76
(br 120
(k 8 13 0x11a0b3514450d717422ea28ca186514878d715e9283e90a27a35d350929662b226a3e8539466184d4b32bc9d03ea76514878202b293621e8a94526a0e21c62cc7d21d270b335ca902d15e5a84f88588597e2cd351c60a793e8582cd0b47c6ba7e0970c327c22c8342d170a309f2fcef3d434c5f8b524aa88f522e24e4581cc4ba1643d3f10b34c26c11271a6a5793e0af05395e878b19169191728615e47c879c613e22d0b31c29c38cbf09f34c5b91b3bccd)
(br 128
(k 8 15 0x1a62760da28a8f84531c5b12e1ca5784b87195e515090e512e1664bcaf3d40e684844871859a368495e2120ca57ab21c629625c22cc32468b83387310b0b2458870f25982e8671464389708722c3ca1645c7b9ca7a96a15e0c35641644348b0592cd090b33d4b50fa1b4930858a496605d42d173d46387a95e4348504388542c072a4628c8549c9b10b34c21c4da3611f14b2162d9ca6186190b45c31c34c63aba838499ae62846c8507ba464d85685190a26d0b127212136858b316c27a4bc7ba12498499ae156286429231665789788d90e1161ca4393549ca28394af42448c1e4af26c27a9d89e9074249338ca9)
(br 160
(k 8 14 0xcd16d2bc938619ae166918ab1367b8c30b334c146669de38cf50929de394394e34ec38c41c8da765b485945041c7d2bc2141c62d8fa4388ca8a9384fcad15e42ccd11720e4ec859ae548928928e5604a28618e524e6288c90d23620c45c86a1635ccd3a41ca1ca1ae3ea4a2b51b0a783e9ca8d9273bc3dd451ea1de1f43dcb348c2b45f851a465147a8d318683835d8f0bf18e24e514a7966b587a92548c1667a8b2a4a3a4b742c2922088119a8a9b219135a0ce20c6b92609f41d650930cd4353b3144f485845d3d21a499ca18ea284e440a0e5a838886aca394af09e9ca6c8a98e305b8a31ae3345fa163dd4f0b30c34f5170d3266778728ef1ae9b9073d509)
(br 168
(k 9 17 0x5f93743c6c8428d338c578d70d93dc19a458930cd13e42a1a11f21a4f8b51262bc428b20c342c30c56a1e21e6b8af1ee72827c579d21165c84f9ae9a828d150669721722d93e24c4d4af1ca2146d04f8e60d930c8485a9722bd0f0b94e44d4d70e92963651b0af2121265c9ee1b2114364e526a2d45ca16214b30a38d933446cd712546424c494c2a3e364328979ca8484e8629a65c9de0b9194629091ca17218a778398b92748689726a2125185c96a1de6b8518d73951f07798a4d4728b324c21a4f88a9232cc2e5351ca0e526a599ee46caf03e88a10b1149a91b13543cb30494b31950d02790f2cc7b8ad0f72bce50849664d4ef364710849661160f71865a88b2cc30c3a5353bc930b539417269839966434518424b31de42c9d0ad3343bc3dcb322c728b608b16628a878ef2e44d8cd1ca428c2186424334718b325a34cb90c309d0732d50919a1160d65a86692e34c439728f8a386190d43c4d8cd10d424314ef0f71de568599ae11930c7b9ca4982cc7d1ca1ca2cc4b8ab19435cb719a6c85c89f04dc869252ccb928a878e521481)
(k 9 19 0x424428a93343e88713603589193616a598a6a1619a7190a8788315a0733343593e5c85982798e23e15a698f73346399a3bc598a90be9d8668e61663e831d25424728858e513e2a4568a321c25a5c9091ca4d8b6116214728970b90ef2147491921c3945a8d628c47c3e885334c307b8ad2e40d65c8f60d32e48710910a4d87791707b43ccd0e529611f166878ef20e438a308b3a46698649851861a660ef46c59885a1e28c998f70fcd7043c8520e618c887135c35c6182a52522a598fa186669b20ef1ca918570f71664f8778a330c2cc292569de394d30a5a3e394e309a93e2b435d1709f58c22e9e8f726a50c9695928a72a167a86b843cc307d136a48b29452926b9b20931b24d45ab224948688510f524cd09b0ab15a6690f1ae74828d3b1ae8c8232599ee246778e314916e859ea0b529e7a8cd05b1ea9290d42445446435c7190b2a46285693615a618820499ae5488f9b21b261a8a1361ca24cd704d8c343caf0af38c1c657a323e87b8569de38c22e5fa167a89190b1ee22e42d4f0b34ec3d4ef0f53643d4930729b28682c69d95d23617338c91a72518a79474bc194629651862d54b1252b415aa58a33d438c28cf515e4389f8d70fa21cbf47d091c571)))))
(br 70
(br 92
(k 9 17 0xd31b213d43c8509b2ec1ae8d8879172eca90930d71252150f1761de478f51061644f99a21e2b663843d6345c7794f13e236a386688b35ce908508514c5593b09b2768a85da9e35c53c6baca0b34f4a192551442cb19473d4f70ef109216358549ee568698a7053cd321442d153dc0a2459d21265f8274c30878389169a84ea924350b10d0e24bc858f72ec1c4e327c13a2ed0f10a47c7b846c712bc718409ea59aa20f514442d071de45c41d0f56434cbf1c48d88784590a668388418bb1ac3388595a15aa188f4f410246c85a2a59442d353a42b446cb19474d49c840a1e2b22bc2cd3b4945fd650ef1661ac859eaad85981ac779434f46689f03ca1e598598ef3a48109f1c45310b0bf45c548409d246c3a5071663bcab08788d874a1630cd90f24089a8bf1c41768b90724c579aeb08718408ad292638bf9473bc598a91330d30f748d3b0bb46c54c2154942c48c86a1e1c62cc43cc70bf4fd1f0b721e48caf4940b314c5389197e5150f1450a2a1e8597f47c2ed1b05150f24c8f8af38c34d47043c832928591b23e2bcd717f3bd3509d8a926a8588792f1ae26ca796616315e549c626642d0d10b31c1b230d0b15e38d270e31a6778568d746c2928591b0b31f4499ee8aa621261a62ac8fa0e38c8d8ada1621638d3b01569d95a4e422c8d899a765d90a10748c8d93b1c657b0a1c61ee2ec851071c6618a493324c59c2ad4929e8b834d0712338caf4542cc41cd30c31a69c82b6a1a0e47c598a18852767788f2ec1c43dc8391f2ac2cd2f27c0ef34c550be93534c792b4454e33d521)
(br 102
(k 8 14 0x5d9170bb31c57845c779761ea5b87a9352bca31f49f07d2ec3d4d710608527c518b211f2dc89204f113d034d071c6449173d44291548424c2164190f13e30c494b32041364f90a2bce90e91154c4408f20af22490a0212616c38c8f89f43c16c87a8e23e2c88795e2429c8598a31162bc2bd1b35c24c46c8fa8a2bd012a424c28c2fc55a1617e6193e29c4781e49f26c27d471234e446c5188b9332acd7057986418164c70593bc28a77883a2e409352ecd9)
(k 9 19 0x16607128cc31362bc4389a81c4bf30c204d72ca14d0af4d531102729b213e4489d849471136ac82dc49881604d705549c2fa2bd150638b32045f8af495313a44c42dc5109a97e394715141641de0c328c9f3c46ba0e1768f8f702c85f986204d909f1e45988942c3dc5f9211128b9ea1ea14e4089b90d262728730f51024848688f8f515e729120f222440a8a2a22052542416678859a020e347c5d8b34ec2cc2ed452146c89290712517e13f43c5d89f1024047d10e8f8328bf1c6b2838c7d1020b71f416e3ea3e246598b623e2f9ca28a49a120a70a7212879254f41f45391b166438878b32369783e89aab28392108488d93329e989662241f48090941cf72bc2fc7b88f84596e1cd0b0d90d92fca309d8b613117e4788b14621c9e9b25d84792612f1ee5d95e21e2e83995621ca78bf05d17e4f50b1268f93308d835a7a4588709e9d8879463dc4ec5b1311ee5796610b4c44c48bace072a625954124a7b8928869170e60e69288222e13355c734d44f48114b081135404f722e3eb0223e46c2d64fc6b0f251d3d514cb35ca913507a8af4046b9513941e450498849826a3e848e60533dc8495e21280880885a4a202a28a721ca901aca1afa7a88517d3948aa420af202729351ae3883886b8c220e638a70f52462164c4e54249a848d0927c184a91090f521235c613bc0e2848658bb0f27aa2e6c84942cc988f711f424d72a44289b1ea408202505951862a80d743c8f8c3574e509f42d313a4ad)))
(br 92
(br 144
(k 7 16 0x6988f89738c6183d8f6a4a5e47c8b9a648c2d4c324e20e48cc718509a2151b2b41a6569ee15a1ee428668ad47cc6a160b629c4581ee5a95a08f9a656a8e498971641568f893a0e25c7786384595614c569c61ea7b826e7198e3dc4ba5e4f8185350da26a5681ec931ee5a8ad92f1562464ed15214bb0a91262ec8a830d0b1ee21662a762d4d7)
(br 152
(k 7 13 0x9290f1de24a7b93513522c25cc51490b313326cf70f74347188aa8e2b2216548b324a30c45a9231c4cd0d26c4cc9743c2928a9de4285390b10f2cc4ec3a50b15a4f8859a61162ac4b9c61c677a3e0f748c9791f0599ee8d88d87b26626c1eca713525e7185990d30c48c5d94b11f4ec9993e878d717f26a35c9988513345435cc53bc93)
(br 192
(k 9 14 0x1de2cca92cc8b9471c635c77a3621635c7196a0e31b446d0b1de638569a62166194d2b22ce8584daa61529aa1e1c646c29c54a1ea388d9ae21245c4ed0f2ed3d08790b2465d8e311f11f17685887a36638935148516e878671672ec24cd72cc2b4ef14b0bb1162d8b50c73d419cd927c18e878b310f2a6176a4a1621616687a4641c9a8ef5648706393e51cb1a0e46c31c4b91b45c24cd723c878b70ef0ae12e8790a1c62cc424bb1a63bc6b827d3b13613642a0e3d822c7b0d92a438c971361ae8f8f504b9762ac8509f13656a16668598ab2ca10d0a915cbb4ec2ac5d93e08a27d331531ae8d8a98ab050cbb26c5715a698479630b312d14c559760b34dd0f15a176a28599ae859ee0f6136126ad83d94e25d0f0ada1e418878b31de25c214b2ab65d89b95b2b44f88784ed0f2cc2cc42d252ec2ec458639860da8593e21e3bc8594e28e4b88595ac383bc7b92323642c4f97623eb194715a5588d866925114be94d09717646c32aca6b8638919332ec698839862faa48618ef27c5990b514e9)
(k 8 16 0x1164387919a19a5593e2dc126418d912e748b18e31ee3388509f20e45c7b87b8d33bd470cd0d616a1acf71071f41ee4989b13e42cb306c8ca74976049a7a2b692966055565190cd25a52cc50b34d446442ace14e26ce943c194314b292624a4d449a762d4d70ef0bb30cb284ba1618656c4949aa16878618ef51c19a8487927c2924f9070d945c27d47176176424ef2ac4fc9a91729222e499aed4871892a1646c30a8792514d46c1f442a16455490b510f21492a2e0bb214ef04f9663bcf50d7176b2b1a18e27c2a463a1659c2ce35a1e2168b827d433dc29e8591b23c21e639d21ea3345d8e911521446d353bc16cd72b42961c64d4930f73d4b50c33641eccd1761a61a64ed0723e30c918494d91ee12e4286b42c27c790bb43d0d07b8cd27c2324989f13610a6ca1e13e42cbb0a713e24cd70a191923e5a9490cd4947ab1a598878f72b425e3654712e35c668424cd2b419aa29351454bcbb3bd51))))
(br 84
(k 8 13 0x2ec8518a4555915a21ea28ac9ca1ee4ccf7216568a4a164ccb30a724d0f0e339448c4990b2ec2ec3dcad13d514394c532d310a28269162eca08b549c8708789713e0e5314598b61666c84d8358b65da4e32c7d0e311f42c1e50716647c5b27e46c7b95a1231c65692608d966498989c60ad46d1f43c136599b26682d4b289785b494711ca0fa19644825c449965a832cb511416a4489e90d594651650b60fa65a4ac085d89e9ca0e25a94550420e4349310f2e22b442ce532c43426c3e9333956509f9961969e8f719a92856d0f2e22b44f9654b56110b07319a8f8929960e632cb514b0b315a5a9260cb1f4e54c5090d90599b207d3644712f43c4b88f92f2ac28c9b46c498a290711720e20e424a34cc879431ee1b28d97606698a2cc8b0b343c2ccd917626c3648487d19a558398b68582ca3e9ee13d1091ad6507d133594f70f22285cd4b2864cc4c4a315c21e3dd631354cc59a1627c4252132cd7)
(k 9 18 0x29c5589f10f10f4c49b214146618a59ae12728ca59173d441c87a7a9e8e53bc9394612728d4b07b1c44b83d455225090d90d93bc728794bc28c7aa3248432c6c8c718a30c5d90e09389b14535c24a518e6214b33644245998e21e394b71767b85b8909762361668788793112c12349c858b65d88326c2cc4b8464b3514728658928e51de2d89d90f24cbb13b4542cc32cbb08a96642d332dcd73a49d0b309f3d45d80cb27ca31f4538b30a389f2145998a20c28cbb30c3d48904289d13e878449062ec9b01b247cef2423d4a30b710e2ed071153a49d09d45cd73c40ce3588f14632c2ac659ae11924c870909ae32c25e1cc9092625e438d70399062ec5f4d714d10e42ce52ca4fccb424890b321415632d070b1845a7e2cc5193e0d68ba1651c4cc659ae0870fa7289e9ae3c4a39127a96a0b634c458b715608f12e0e64f8a33c409f45c28d0b3c4216789067a81949f11e4283288924cb508596622c4b9471062ace91b266821661a8a21e42d310c321c30c43c85a624b49b08d9de43c34c8390f1ee1e45b0599214cc514839864289a91545c6051f3348486690b3d4ad))))))))
(br 133
(br 97
(br 107
(br 64
(k 8 15 0x1564bad2256bea5e25650c4856f27c41d6112f26c4ac58c4d9074bd6712f52c264f504da568785c8c14f4304304c71a622c3141ea4ea962959114b26484895845cad52cb906710924c2d49a9729e89d85ca3e26a3149321232d211ac644a48c12ce16716ac89724d4172c8a960b5424304b30d32842644998e4d44d44d5172e53d13d1727283054d0ea2844ad1513d39447d354848712e34c23d5726622e9387a87a91ea5abe0c723d6f05aa96278a49171172ba9e85693d59c5253125687813d170b939443d2b47c11749456a9647c8392b27c19c5384c8a704f26d1712e24c2d48f05f2cc1cc4acd327c364c50c13952f0508cb2d42e4c513d3942e515484790d311e11e8b850c9708b23d5715727c364698ab89727c47a9618211e728bb49c2ec6082954128a524d304ac9711c8696513eaf898a9697857cad15f45c34d2b47ce9)
(k 9 16 0x21e21e5f82fc9711649cb30bf24e8688f90f25e3a4e509912e09b1ac1e5712cea583ca7a6386c8a589710e6389f1d4a11491ca5c86c97e3a413e3495a0f22e4394e90b92fc3050d2340ce8b82f90f17e5744b91629211627a4b93323e728f52cc45c7321a1ca1d4c726423c7481a49d15a6083a9423152124c10f3053d13e080a1e50d7f2de45c838b591b28632c58c25c9f55c83ace47c870710d316a4c827c71364bf0348ad47c5fa4212727c5f9d29a86085992b17e434d91ca0da19c3c84e9661cc1b44f10f12b2fc4eca592b2ae499164349903d47523e6984c9164f8b885c53d2ce584e50879329590d2422889389790f4ac56c4f49aa9613e36a2e0b522d2102fc8b49c69a1a13a18222c95847a824c84d93e2b4e51a41b23992718213e49c8f92b16543c8b0a598217649c8b4341ccb304d9825845684c93a7291a5b89891f21a1b23c90114215d067132638a09ca27cd921a0a159d014bc1172824c92b394ae9354f41572849e91e47c568cb0a10a12d42847904f2ec7109b27a80a422fc22c16e3589f1b223c389ca0e21ca6c92e29625c2848b34c1a4b509591647cbb3a4a5))
(br 101
(k 8 15 0x1210485071464cc9721e9585089584ba7a8782fa3e16e4ac6090627a4788745c43c24e60a2e53851858a1e5683045591f2be838bf1025f9e24049d14213f5a4c112b12b5a4a504099a9986687117e468a325c4348087498226a434a30bf4c42fc9709725a8fa4e27e4242e26c8f22744d4a492b304256609461b25fa1e4f813e4055727e27a8f92e15a27c95a662fe4052708499a1e44acd92ce1e2ac8a29620cd27a4b8b091e19a4f9828796613d1211d24789ea7e27cb392b23e22e56490ade1d28d92e12e2dc12e74a1a5242046094e47d270a728c28c2053d43ce5)
(br 113
(k 9 16 0x10d0a59cabf8a589697e8082e24b93e16a25c8b15a19a27c568a192b1b2918bb95b2cea585693d0b6bf98e06916e63ac618e5fd271210a4a822824792b31c5883c92729c4f9ca9f85b81e4908cd0909454ac72a460f2a4a7e63aae27e4848682386708121c2948f1670995250109310e524e531c21cbf25616a25a0da394a489918719c3c88e638bf27d0124a4c4ae94921a2624f8394c74fc16c66885296c384054b49c5f94e0ce55a5e1230a2aaea598e12331c8f1062fc4b8284971d6116bf85c4d917263809e63a96b193e12e2964392f16e13e908c10d90972e4968c10811572dc55d6b14aa58a2a46638b139455c31d3f0a189098e59c9717eb49634ad1f031d4327cb182d92129297858cc713e8f8bfa6a2c68683349f15631c27d634fd070b117e182438525570bf1313353f13f52c978524bf0854bc55ca293529a66a564f8a484f94923e575571574bc1b247c60a6a4bd6704f50955c514ab8ce4bd2b05892e19a4f84b97e29d3f2cc29a26a9e91f14527a95ace5242569a82d5275249794558c48c959592c24c456466a3e0f2a492d4fc1824bca730260c60d1f1833644fd1552cc70931270812023054b08f19c2652f1ac55c9793e10a538970d920215923c4985992e296539823c86c89398223e5249589f2e4304a721c2ae9e92523e29cb13950f)
(br 117
(k 8 15 0x15f22e2ae45d1f1a331c5246b3a4aea0e8f94b4fca18565492fc3343594331c9f09f0a093e4fc27c8341cada2e04f9d24fcac88306093e668b141c5fa1abf826645caba0e4f883a86484598bf6341eaa19572b617e8f9172c24f57112d2b624243429cb347c5b8c7047d3527c4784f4c75245f827ca529247c9aa428382922850727a6387a96697a0220223e5c88b96252414e3043053f0b914a63a3e18e5988b92f2dd3d0a70c131d4309f9172946082869f94e27c81584e5)
(k 9 16 0x5749398248c4b9493c46089d06b16c204ab05cabe3c8974bc29478899286304204b9246518508359e26689d94927a2be9793f26a02d9023c46b19ab1835949182558ada4656896860b2a908b18284d90ad3c4cd25e0469b2338b91632864089b28cbb0ab04b9823c8508850a1364364990a1584cd0559e228a2acc117b15658d5f07325d2f05ed3b57429491ac65181425aac690a5612623c6089d0c12d40ea978a513d13d49d210f528c669420498ea2425289a92e5089ea463c8114791462945a93280805ba7e6c8711324049f21e13e8b89f916b3858c7290d4bc5f85f90d07a9ca4352f056a5e2b24b50f06b25e7a98e25e9dace27a29243cad0972fd1729c05b86caca9f93e5244fcb285b9b24597e57c13d5ad3f31c24c29c4c425ca69424998e18e59d6f0c714e8b84f8d92fd2f027e5393e2ca638c096e508979b225ea484295d13e5f829c9f18e9da1e95828cbf21a3944184f856a7e4843953d17e25e9590d29c2a252c369210972c424c969027290d4bc9d94d3262d29f8b399158c58d0f25a15aa593e5b80d65693d10f4ac60ca595b2fc58c8796716727ea589ea5a4196e4582de4ba5e14b27c4195a2965f8a745c20235823c5b8d60d65189aa42568568408d65389f8918b726a5689914c142298728d62b53d13d2ce4bc4bd6f4acc747c13a2c56314223e9589184b8919412fcafa5623c09eb182c54527a5f887049a56b68f511e5653f22c5b4a284989091e4ad6308f2ec17647841a562dd1f0830b789323ea29631ea9585291e2f85b88f2b48113f11f4ac58ca2a0214a909590a70a2a564f4a4942242479594bcc741cd3)))))
(br 91
(br 113
(k 8 15 0x55c3d53f18e4bc2fceb09298e4d8a5ac28384c9a66393e09f34d3f24e2a62d28f93f18e5484089f0a949d2158c24eb1b1a17b2ba6395709f0c74dd4b14b4fc4fd270bf3ad7f09f91b07aae24b97e1626985a8d348446c6990223634c938732cc0a952c3c93d1842e4939324845a84389fa7a8498e56834cb909f972424bf13d14f34d370973260a52d6425694fc5189fac68f84853f55c48c909370f517297891a3e63a561d628c1622952713e0972949688709fa4e54c439ea27e7597e54825c992cc0ca5490916a6089f88493e6984f84c47a8ea1f4528990f29f89f89916a5fc91a4e27a16c9ba5e63a0224e0a092e9391b36409e9399634c25a608cb23c404c701fa6e2b226e564c11e4584265011829e860a4224e3d45c8a72c53f05293b17226c62a6e4f86c8868b952c52cc10d95742e4a94bc2a2304a28a92644843054b18e29e518fa1823224ca4e2d428cb8951242848308979022c4a547ce5)
(br 117
(k 8 12 0xa5834d1717eb893114f4944ec49a0e09726c27c63a0e48c538548428a143463a6e5d8a79314fcbf13541c23c4b4bf14251896a464cd2743425a45a420b290a5f85fa0e2843048f2a425a9b8ad9372fc56d2f2cc0994dc9b1592424f5070992cc4f859a5e63a021364bc126628d3276a7880a5a3d445c49cb30c553d7f0b31464cc6995b29c998d34b47493d12d52c4292326c47a7e2022a54f0b34bc53d3b12f3d5373942ae2849d92d1564dd3314b0a5afe558b08f527a53d3714b5bc52c9f093a5a4844f97ea982044ed0d13c23c5f91645c4f9a612f2844bcf50731eaa784f898a5e498bf2ccd7)
(br 123
(k 9 17 0x13b09fa5a16332c2fcb35fd3d0549ea27e2125689989faba5494132c868c713e9889988b9969282cd3d098966a58699ea48c394b8898ac63d53f0a70a73d49f16525a3d4bf0b30f54d46389b0b33945f4cb1232fd250418d329c504bf17686ace1761ea32ce50b312109aa62be8be0a50fa3d45f3944c4a086596622c5f4c123c8311724269859b0e2fc2042cc4d9170a922e4c48309e97f2cd352b420c998c13954b098a7e1964fcab8d92cca98668b8a7a8b8529ca87823cbb17e172a5a1aa7827c4cd3f2a653d7f13b2ec638498c70b3a7e4f9230cb4856341c29e142848a7a8ab28394831522ac4d8e54cc0fc834fccb08483f53cc382cd0928a55aae0a762c418a10831a69f9ea1064fcb28b2aba55d6f1630831465349f8b64cc4fc9716f34c9f15d2ae13eb18b793f34ca782f9469d84c4a28699ea9f86587aace1ea98ac616558c9897e16214514a419b22244d8a907d17b2cccb17e2c6b2a9e16359c8386b0fa53c2624996709f34d3f041a7e65a76a08424d90a28b91454247a95327d6f2ae28a28ab2884b3a177364b199a2ceab8a09573d53f03d56727d3148c29c26c729261631aca785594e27c16c5f61c4b82ba98a82518a894f2ba55cb30b32fa69a5e1b2135364294cb4c42c4614b9262a281523a54f204588588b95146086754f1b25153133413d604514cb284284c095d2ae2a4a516a24c6c8284a90d79425848105094aceaca848106ae9d2284538aea621ca6585388353d3b43d2b)
(br 105
(br 122
(k 7 11 0x9ea3e1729f853a56978cd1464f866829c8d27c8106b93ea9819aa793e1b240450a7e9a85f9012560a7adea990127e4ad1f0519b22e52f2cc494848b19092b45a90131c29e6c8b908f13f2648089f4dc2045c90147c2e24c8b94bce5)
(k 9 17 0x1621068f8434672844d4f10591166c8508b1029d6758c9293d45c4c84c8e916229d2b05895d1ca53a1e16327a8f8a7a0e43c8b51416616695a5e22c478c70f125e4f84aca14fc2c4788a10ad142a593747c2ec438749422c50f0991629ea7611f11f48447ca7a2eb189b93b29e2de8f88f93d25e8b84c48b2fd2b1250968da266c293f16f2b29a96625a29e50a2e23e23e3a52b22e45a1e11f4842889907b08b1943688554417c2144991f29c5646b11e408a78368ad47c2988fa7a0c225c8fa56589ca5c827a59a1e27a8f88113e16947d670a5075099294b31022d4b2a5e11f12543c43d452cd530730a7a7a14ea291f11f1d44f49596a4085847517e368959160508f222ca50c225cb345c27a8f93b1961329b851443d5d4f52b0b396647c9ba5e6388fa422562b45a82051f1265c89b840a3e40425e35a5612647d3d264e54241acae94b53c978e90cb0beb396126e4084e97e21e47c1d21cc364bb43c2e54f22c274bf0bf59c1b44ca5e95840853972274204a517e86897845c8113c4591f48408a8f26c9312024b4bf04c8a553c9895314b3165bc4ca6e74895a420e62dea5a3e21a0994ad6f25a45c90a5e4f852c3c92f3644f82acb914a0da5690211a8485d85d93a1e415a348c20f25a85686d13a294b93a42e449822cd9126a8856a824c9013941d28796f13e2de1845084954b0ce43c7347c29e30a7610622c43c870874bc514810ad2fcd913b0a13644ea2a10e204cb07514a969666b824d0d13120c4048692b12643cd70879020b524cb39370539266b93eb2827cd714f24c8b1661172045ec8b4ac6b96310d4056916308312b2248096327eb493e0a2a56b49012cc58c908b31ae4354b045a5625658c9f1012cd230971762ca80a6e0ae9064f85a90287a3e0812e420499202434850848b52043a4788b11024f84f8814842c50d32ccd))
(br 107
(k 9 20 0x185242a595d47c9f1ea9388f22c1cd172de06c8f507a91e54916a591f2ceab8479570ce5bc8fa36052a6a4582943655b11e459ca8788b88f95622e22e1ca22e9395713d2a48f24247c8b0929310e6a593e41808f1b27283297e4191722c6584f43c22d2b58c08143c9b01ba3e13129e9393b1a409e9b9b208f15abf89b93e4ad5702e4749ca404958d213752cd943c20424e4f95729e1320bf49cab93e8f83587517e15d0f0e50a52a48f1a452c2fd1f12543cd920c27c23c24e2197e14c27ac617e569ea29613eab91f21e39916a981574dc8f54c1422a48f08745c83095a422a64ad3d1162ae74a3e1529784ac8b1532a50f2ec2a445c45ca92a65588b30e25e0e6132454a905b3952b08b8992a5530e512b1634d4172a99ca3153d15d2fc8b43c4f82aea9827a5fd533948ba3e4593121a27d4b24c20c4d89a9421964e85f92f46c1568f846824d4b23e3d4990a09ea9397e4582428da3e4bc4f9371cc294234184a91cc1cc8106e08119c83073152304990a51522344c89e1020c2132549262c24c4419b21cc8b43cb3026d4b1ca478a59664ac2cc398bb10213ca994b26a2a48ba1e0e523d6710f22e0e65999a11723d2112529e978264468932ccbf0988ab966a589092d1b24189327d33)
(k 9 17 0x4da6e1ea8089f95624e918939764ac136918919164bd6312506c93e47d5d1631ea49c4da8251827e58d3d3d43e8972462e4930bb11f4ac20d0f07d04ad0925c9324e4f86c8e939433453c6710910129440852a1e4b8bb072a123d455926548ad89710f4ec438ab31c25c20d0f08309eb068793704b90653c5d93718343d172565488789e12e43c3150931c730bb1091091520c713ccd1cc7289f0cd13e27e5a84fa6a3948343c838958a90f14fc729562ce4fd2711b0a08b520d3f09e152959212fd6313710910721e4dccd14545c9393e0cd2ce4f9312129584b8939029089393b43417e256bb9652c65fa1e4dc4dd6708d564a5109484202529312824dd2712707317e9f96312b4dc8d8b093724a45c5352b43ccd2a443c49ce93953303349ea7e3950f09a880a7e1d2728ce43d2709f09f2129090d07493e729762de53c2a484a1e27d2b08093d20e4dd2711f13627c9f99a1633353112113149d0931d2304ac56902399270fa10a0ca0f24695212e5699a11a24e4090e21e5884dc28a4ea1e3388794510f20c998e626e6381cc5f18e10a2788f2aca52cccb))))))
(br 85
(br 107
(br 82
(k 7 13 0x2cc8b1271ec838972661763383d90734c404b18599b234cc705998e34ccb16a204d32660c65482a480ac6638639ea6c8992424b4808b9152598639420ce17c5984c95249a5e12e20e45841c8b34c2a4908b91b225e4c96608b9a63345f10e1162790227a09e90827a1a45c334b320d1f0a90419165c8931b234c3649709995212e909171a66586588b9332a65488b2d48f05b1ea2cc8f8930a931cbf)
(k 9 21 0xcb2a431c3688a952484a10a49422a4c516a2ae1763352b2962cc2a44accd21a21aa58959d248432cb347c9982f8cb2968b8568b918a1320fcc705f1b41c419c8d13d264a90c72cd2f09d25e5f81768b95218c8f24c47c30e55d4b2fe292282a2ade5b49b88f89e88f9724385c9ee07e21ccd1d21a63a49e92121a32c4346599a21c5f0cd1723647493e1d247abe27a4486b2d4264cd1d23645089d0a91b26284585511f2d4b92d212b6454513d2ae4dc7a92b25e484749caa684945d8aa364126508971967a8cd22a224728c50a098a25e3349e93151472872a125484f854a3e5a8ba0a91ac9e85497632c2a4b9084a7a152978ba15223c848b9029a764f9ee1ca748b884fa4a2a4ae99a46b421a627a7b8a08e91721eea583a52f11e28a8f8661d22a44f0cb15225e7b8b94f4450e91724252102a45c8be1964b84ac5f2642786c93e2299a1a62ba5149293d0a923cf704ea4a74827ccb3342ece523434c5c8509091520be8b869a562b4cd04591e10654c4f0d34dcaf86993e7b82e51707d39413e4e99674aca09eb024c4a29520fa448a08d93347483e94528431c629321d2538598c7054c9e8a65498a92828a63921284494cd0a932d0911f0d25a8bac78a58e90a12565382cc874944accd21219a4ad3312b4841332a42e50d3dc59c872423a48f133133334172999ee1d6598e90691423d4730cd11a394d327c2c68b8b30b929c2847a963176928b51252628488493b29206729c7a9423645c9a620e2847a9254cd2f5f48105093e364574a582629295d52cbf17617e9993b052c9f3dd6f5fc2764f84c95d16abf8b326693854d672c64cc93a3632c0f652cbf45c54c998bf41c3646689986b2e4a58a985499a7b8928b53a490aae27a0c71521d521132152668a89b22e56909f3a45449b9632fc54d2d47d35))
(br 123
(k 8 13 0x658970759ca19a6587e41c49c2a4d918234c8391e1332c665821ccb4fc8390616634cb1a5e14e1ca9b8699634bcbb066854a12294cb2462126381021ca4984994ac98a49466384d85d94eb18b28aeaee21a9d81b4a758cd34bd2b1532569193628c2fa48d2b14c5d8830bb0bb4aca70c719a83849c832be28ca99d62cc29c3347aa6e59cd327c29626a939335fc59c3354b5249f564a0afeb187a95a15a4985489d14631ca51532c626ab39760f55c43656348c54c2b24fafe2b537099a82262b19234acbf)
(k 9 17 0xa34bc5093f0bf5144d851a4e0bf54c519ea2a64048d850a7e6688f90148c19c4b828cab851a4e4f84b9528f88d8408e61661521ea59899a4e8084f95a23e958e525d1708702ce519ea3353327c14680854a7e4b84b84ba7e95a0e2464ac4aca31412ce4fd63084851a464d52727cbf07882fa12408bf02ba8fabeb18a329427e8fa4623e23e14a3355f17eb189f96608d3349890914691a5608929c8485fa8245c29421c9321248c0d25499a4d53f4040be102629494fc519ca1461468488499a1ca4d85252724628c14684a3eb193e639961594244bc8491b29c29cf512f2e42cc9594a0a3405370f52123385c8a523c0874f447d4b4244bcb912f08fa122f92e04b996958ad33447c658958729968493527d1711f25e25e25e514731464f52b12b17c1cd370f1265091029793f24228d2b12b051a568f8be394a511f10914e979ea26e21225e5289f27e9590e63812e8f99a31c11631c0be4b8a747d2b51423cf541cd313b10921ca584b946276334d3061ca321d630a31632fe28242443a0293893a7e5f859c9f0ce4fc69a5e27e182338bf12e53823c97a0219a4fa0e7186397f0c721a5f91f032815481224832b24fc66860aa619a99a0e12541ce318e2ba4c4bf0a48b541c638f524a4c459afabf93e15227652cab8e31592428f95324617e9393e15327c5993745d8d04bc9f2fc47cc722eb88538f50a722411653a4e56c26c294b326a9b89895d11f48c4353715d2669a8a52fc2fd2f09f8f52cc2f89e94e1128f8529532fcc71490c54849a89f88fa6a4f84855317e2426998e83a0214e0be26e53a7e1824789f25e1a620d17394eb)))
(k 9 17 0x2cc4183952f16319ca70a324c4f95929c409373340ce9585296625d3108f99a1b24b40f65287326a8f93e8b8262b591614e4f91726e08b284b309f27647ccd43c2ec404404a1335070a720e36445c8399a4b4870bb0a72b459853a5612672849a1e07b15a6c92d09347d17083176146878e51b226e9d90e5c8224a909b11287866846a4e1ccb309b8a74fc8691e044952204a747c05491ea294a21e668f545c4ac870929760fa1365392b26e8785994345c4dc5d89ba1e9983c8a7169294d30f524e5193e23e2b4b18a72562a48687a8cd1631469389183e8894dc5097620c9f41ccb019d1f25e4f83c89d16323614a8795221c2a4275314ac2624e8f54d447d210a50bb27c6992745c49d0d32c24c9a90d25a5c97e0d90869b25c82ecb309d27c2ec4f95215a9a9ea5f809f4aca526e4b429d3128410e2fcb936429ca28a54ecd304ad071065d84d90e14255c498f52cc24c5094e66843ca90a94ac29d0d08124e8b87a84c55d2825297e256438438ad25643cb332cf70bf04b97e8f90704f841d3f2428f97e26a22c5285f93e8689a91f2a50122e2d25fc939070bf0d327c23e5f8934350110210147ca922e5384d9011ee2022027a843a3e5f825cbf0cd45c7bae259829cb3046d4f13e4dc27d1734d1f3941ee41ca788f0f525a5f8fa0f52fd3310d2d413e8f93712e8b976758628699721a6988d90a532c27c658b309f1962cca73341463646290e18a19a8792e34c6584f8ce23d1f04352d1423d4a718a3648f82a4a732c3d48f88725d270a71014844fc9f0cb1a62b53516311e86a0e1521ea4849a90e12e29c9f04f9ea3e841a6208716a8789709f34ca512712e4dc8f9d609f364b92fce3))))
(br 97
(br 139
(br 117
(k 9 17 0x32c52c99464232a99332965ccef2c247c1d23049316625e4e9335fc18292874a1a1d21d29290d1943051f0e908132c2bc830af0673bca70972e614b2e6918f68fa7a27a32c265490a10812c51f3d416157cb98be0bf92e418c0ada5cd1f13f2dc162868cb29c29cef0419162d43050d2bc5cc609590a73347493e83a8e1d21949287485c57315e598579969e8585732ae54c5953d41c0639d22d54b1622bd3d20e8fa7228e19a3bc608f5524869192464f423d530af11e2fe538a28cd2422feac93547c2bc77a8ead9762322b67a84b88f4f40b12bd3d48c0b123c23cb91829e85c91f2b67a90d24a0e924c4ea321d211e5cac27781d4c113d10e1263bc43ac25cc4e9021825852115b15e47cb115b23e264589ea53824cc1119294cb39418e1e42e49d09d2844384e9e214221c598710b513e4ca1208724cc155c13a3bc6b0ef3d427cb310e10e6096e2d214e609961ca3bc514a6a3e07d4d47295e2a691812e2f8ef55c65a9629a0fa57877a962ccb72c4514304578bb0b71824988f94a29c59a1214210e8f85095e182538b32c42bcc504b8a71628f8b71de5ca7a09f534930a69265b8bb1621025f44990e5081624988e16e16e49a961724f8fa1622ca5b98a2bc2c423e498be4b8b79490f524cab849a3e2bcb305c89f1ac778b315e25ca54bc29c508284c107d1424c9e2166408538cb1425899a10e2dc5784b8b50832644bcb314a14231d1f0811420f25989a9821c49f0a694a2dcef0832bc93083083284658ef08347c11a418e52bcb13a52b)
(br 119
(k 9 15 0xb79062fc4bc3d4b119a5d85b8304cd27aaba1e13d43c6689e9764581822c450a8a3d55752c20c19cf50a70b119ce517612645ab2b09763d4832bc2ec9f0e52fc1ca5fab61062bd2b55c32a2049d14a2b28f8a28f52c54b50c22c30420ca52bcad8a11475242ae56976938ac92d1590e528e5653d2c22b4728f6b792b2bca28ac97325645812b2c4f522c13ab8a3e3045852d52c2ac61d5b0c14b44b4850ad2852748c14b0852ed8115f27a5651f1092bc0f6908a15ed4302fd470909ae2fc8b11f52c53a8626c55ae60e217e1d25789793e5285d9361761765790f24c2844989f20424c8394321c15e21d7b1434e44f94b51d5305094941cb9861d3928a52ca4a8628a8f8b98a290229429d1f4bd2b10712b2da584a109f47c57a46698274a1162232296a492b43c43c851ea14e0f648452c878d628a3d52b0b92fc9d1cc43ce5073334212668e91620b15ec60ab23d42863d94949caf16d12b5cc5244993660424c7b145214214a5a5a0cd2b226458af6579a612748420559232424484c115f2e434ca4a5e15e3d4b12ed33)
(br 107
(br 64
(k 8 17 0x2ca29ca11730e66c88d9ea1a68fa5e2c64847a8cb1b2a5841c8b1212ec6c98a09b2ec5349094232c7a8908c129d3d13d0f50f53644f46caba2787aa42161364610a12423051505709d119256194d917c27d151150e632d0f18a43c8b0ce1cc3d85090627c5389e1427a8628d922a47a961963645089f49c790d30f51b2a587882dd2b1326c852cd90b0a9649972c88364b092552c2c26ca563d47906983ca666c8a5a92b3834cb91ea0ce13a6985ba96264479b29e822d4b08b294cb11f1ea908d62962dc22c23e2b8228be11c47c4f0ce16d4b50c126af9432ec2ca508a58a18be6c83389789ea489793e6982dd2b43c067274539426044f44f56520e6c8278a5a5e16a479ea8d89f8398d952ccb21c454136a198e18e8d88d89327e4582b49312129cd30a58a68f26c94a26a4948a810c9359411649a9215a24d1f0b08ab2e4838651326c84594ab18498529b2b68304d949ce9)
(k 9 16 0x72926364b284998228e7888a1eaa68978a598a3a4a38f55f42d4629422961b29991b0a69b295869a3e28422cf52dc2964f47a90e2023c4bf16a3a5351951ca21a32d4729a1d2364728cb5f4b293d11f49451c51ccb27a525451471427a88784aca10d6a58d90b927e2864f9d227e8f8c08b918232d3d06c90e2369e9ea172364bf4d41351e2a59161b22e48f8a134c6086988b1b45d82fc9d0b65990d0ad13a7296e468728bb0a111e3d4c710f0be4582b57d2421963c93e09f22c6297e18e16a4589f0f623c65863a3623e5da8e15a47c50c4f47aa7e25615f17d3d31c50d1f12b43c870cb27c52c6b0b19262b42e4d913d29c939d209927c5c8ad16a5fa6a1011827286993e2ec7a88496321e49c2fc4c8b934c2fd1b22cb71a44ad4b24c9e9270264932743ca3248425e499215f41c49087942429c24c9940415a2ec9316a304f10932961665f9b2147147484c707327ca113d1b21262ec539e22d40fa4398225a568438b30874f421c9f285351631614b425a24d632641a4f10b560449cd90d91828489591b3d421ca12dc7506c8a71766389f09313a23e5d8b54844bc2854b1321ca22c63a0214223e69a4214d284339b23c85a84e9e222c638791764f43944bc22d4b50422cf136452cb920223e908d61a65f8508d924e04f1e22b8698d61b28f927126458b53a4a5))
(k 8 17 0xbb09b1635cc9797e1028d84252f12f58c4bd4508146c53410250a8a5ba560b1a5621c9f8be11f54c4aca3a864055f0d626c871532565b91609d25c5248715a2ed2f08b14706051f2052b25c156a3a7e28e9999623e34c47c69a8e12f4ad6317653854c9f89f8a1a3eb18a3af615d61c47d634acd311f48cab858a365f88f12327e5784244ac2e4bf17622c4bc6715eb193934d0d0bf96911aab8428810c12b23c92117e9993e838b309794d14e509631390bb58c2ed5704f5011ec13a909631631026692f2ed4308093950c9f824d3f2feb1936272558a19231592ad53096ac62bc58d1f080a3e57d4327e5fd5b0cd1d258c5d97f15e8d84b89b04b94226417c8112f26ccd05a8ae90d294274699021025586996e978d62ba424a28978a5404b08c11e42bc57d1f04b94297a7a0b09265a9d295a0e52cc7))))
(br 119
(k 9 16 0x34c75a8626c03aa8e4e4a190e75a5628aad94218e4ac565472b6028cc74aca38af5b4ac8484a13ad4314749d730870ae286788b91622422c52b3d407d4fc8f94b4ac4ad5d24e0929454ec812ba2ba296162aea8a8f8589ea2bd4707494a4ec4e87584948a95eac830a764c84993b2c452c4c9153d42a2574a51628fae210e2b24985f93d1843a8ac92728a4e8e9099304e54643a46082753b0c14946291513b24a454ca88aaee1d2b68b79215641d2b08b118293ae618a96a8e1c60b795e588c75cc8c89697e2767485898272a1a1514e45654707b266bda8e5acad8ad8ab0b68f699a724ec4f95e22c1ea1ea9683d4508ea908b7a8a575470f54e4d30508af5bd2b0204e95149d98e0a34e45789a8ad4b44fa4e8389d82048747c4ecb9840b029e88f9462a25f85753d09d2564ed7314611e1465b8cd14e34c4ea3e58858827a58ab28f88513b23e499320cd1ec8a92b13922caf14d0b12be54c4396164427463a9629651893ace508668a313d4ec4e89a9312b24ecaf3c428c438bf27a96852c4f53b29c47ce311f27459c4ed3d14b5e43348a9275ccb111524e27a9d95e0e54f52d3050f)
(br 113
(k 9 14 0x41c31c87023d4716755cc733420e6396d256908bf67c9f0b1132365270b10bf15929a394b1434435350b114d26a4f48b0a191686a4202b91e4593b10e46cb313515733449c8718714755d2131c0d228e5889f11a9089e9392762349398e54c2c50d41caf1211ca15a4ac4790d2845345093266890ab24f4c71212862124849e8b8a326392b12127c790b6a1a588598a58f228e9389cab22369e8a193d4845894e0673945783392b2cc3984c93e2721b29589f22cbf4fc3ac728b327e2ce17626450aae172758285574fc9f027d571ca2b8ab8e521caf20e15e5b8508792622123657109917228487159304c747c2bc16647ab22f64d972a3ab246cb592b31c2cca71791664f847cb507127c598a711f31d4b0b30b322c4f48f96b2b21274d56731c4f45791f3945152b21c26256424e96827926728bb23c5992b1572bc304a72c44fc27caf0b129a4784f94e2564385cca715e49cb303cb0e2728493f23652c61cae935534a298e6680d24f9722bc808a50b515e1b4b10d92cc10a338458b32bc992fd0f)
(k 9 19 0xf602dd5d22ce547c4f49b21a31c4ec31d6729c2bc5085f8ce13e53824c9b14e6385f8872dd2b0588cd43ca194d2820da3d5210a72422668790221a9a82845f85f96347ca38498bf57c8b0bf23e8688694e24257a5624215e21a87857a3e21c49cbf22c49c3c8bf0bf4ac2bd211190f23641c4c128c9f32c5bc26c5d96a16a5788504f4d443c515630a14acb38565354047918111e1424ac574d90930ea29cc127215e809211e53d0b98a72b69d896a862ca9c89392d272574851594942650114eac8c11592725c8ad24e285350d950429c478b1abe4d459d0f13b47d3d24251858c8487d14e5089904d902102b0852942434d908496327a50a42404cd07d14216313ea281422fa6a5d9020814d4ad1272343649910d2424282848f89f13624c692d4e931d0713108f0a6a1e5049094328a2bcc7093242a98bf10f4d5071664fd1b12d16e09f2fca709f17e6584ac55c256af97317c57906a38b793923cc70ab97e51c27451cbf4ac2564354329c4acb714349c2dccb4fc1d22e49f1622962a2574a5a1a2fc9f8e551c27c8f0bf09d304408b114209d27c8b21c5645f93d2bc4d427d0d04c97e13e668b11469593d29c19a8c85391927e1262ed2b3a42ec80ab24f4c747ceb))))
(br 117
(br 105
(k 7 13 0x1070a74344bc538d60ea5394e2fb025146b2e6958a7a8e27ca105c8be27c10249889145274a108d13e539ae12b234b996621a5cc4f8f112b14e5090a14e35c598a7a8e39435c9f4b44845c89594241caf0908a593e5086683949d14e348a113f294578498a727ce913914f4ac4f8af2c4cb)
(br 145
(k 7 15 0x1572bc0f1594851422661369093d2bc9fa6e1533346083a45892615e484c139457cb896f2ec2de1f4c118a499ca51c2c49d0b12ec3952126c51c2bce54dc2c44f4bb11a27ca709b09314e3d54b4ad4f09e8a14e44e4b10af4ac2c4959022125d823cbb121284a90908c08c24e8931527285084e9d22c49093e658728cd12b3d4508968589ca15e9c92b314ef)
(br 89
(k 7 11 0x14f24a2e26591905c5570f557c5057317c2c4658c127c1ee4b92f2a6a7a56a0942a988d0a94f49589e94b5149b83a95627a9785c93e9c83a49d03c93a29c5091a0993d40fc2f91a4986083593a1cc45aa61522852f0811322843c8c127cd7)
(br 153
(k 7 12 0x1ae58423ca08608e90e932c7bac241d0d0e50a0a0e6b95b10727d730608e91ee33458a1a778b992627474ae672a821aea98b11761821626584e9ae4f94504eaa61d233541162ada3218154c1ca47aca504604b127e2ca584af0d72725052119a2ca28e96858996aca6e0cb274bf8499810c5a965cd573bc9b852c9d09d4255f0972de54caf9372bd2b)
(k 9 16 0x4b41623a93641c26e9c89f2844b4ef25612d26c4f8ef2ec11526c7507d2c4af0a11761423e88f3d4112b283c4908a14dd2d0ab3d4579ae3022749b8609092ec1de35cbb4b42ed5716f13e2ecf508913a52c9b8b117625c6b07a9de7b822422c6b1527a8359962a65084dc6b4e435c9f09f2c427d2b0484549ea6b8c194b53cac8b156c4ac478959961824f9ee08b35c4088f07a9ae7786b94b27c13e6b8f62c43dc4f93d4aca75cc73065a7a316a784653f56c2c26595b29e2386bb0e27a8d83949fa7a27c62c5851927e27cd713f25ead85849d4342046b88f3946b8cb27a1789f2423d54f52c1ae4642c44689918a1ae7aa9e29e27e6ba7aa590716c51c4644f99656c394ef25c0d66b8ef19646d2b4f5571ae584a395f13d25eb594f08f1873bc5892f56c470629de27c478b628e2b697851cd72ae7791b2ac27c8391b15b28e55ca78b14ac0a94bc58a563944f8d62567792ec98bf94713f2de61c5d89fa8ead8ef16518b0a950445a7a4342de9e93f28a1527aab62c2a59ae0bb56cc58ef10725c2bcd7136a78c38a12962aeaf862cca8d74bc5355f29e314b0aca182578588a12be2bea59ea95aa60be18e9c8a794e23c41c478a727c28e54cc51ea4d44f9de57ccd1822bc7493d18a15e4d8668be153314ef296958338a593e21a9c86055f4accb03148f182ad83a4c516211916cc10b13bd4f13d29c314588c14ac4845488132ce50330f5116304cd0cd072aa69082a4af22d3d0cd1424845b13d0b62e4668d62424f479139242394e916f1ca1ea5487a98b1414653f0a098923c46a9e1e21b49f52cd75cc93)))))
(br 123
(k 9 19 0x564a2a3221a2828c8b9820ce549c848a39ea10672ae6348b31194cd4b11929653c266a09663d82854b0a93d4a291a0cd1ea30820d45266468af24e589961414656311954c28a5991f059a8a1ec66a9e18b2cc41a1211f13e425711090b127aa28869725353912521ca3a9612516153d4b0669812e261428ac2a12a597b47d630a52c24353334c20cbb11f14e2ae364b30a1166644b90a72ec6589b1531665284bcb91621622ca5c98b34c594cd14f172d18a68c589918520ca51852e423e364a519a59aa63165953312f1562ec65936a2852cd31661728c9410b1081162284d30a516259899040966166508ab2e42cd335145149b60453c5285399a06b2e4669021623345151f0c724c2c4a10c2a8a5c9612cc55ca293613e284a097623e334278bf2ad631532c657841817eb98e658cab26622c1562a85596a49815eb29564cc9b0a285094a2d850854d852056316521cd313d14f504a29962fa28a2349794a584b342409f2821b4cd2cc2ccc70af22c0be2bc4f98e504830cd26c25c41976166659ea9585c8bf0bf23c28a7792729c29cbb0bf0bb17e8488490e294579270bf3d48308315e3bc8f88f17621c2fd2722c23c5d8ef0732fc9316705894a0be668b947c59cbf34c13a5f83947d0bb2852b1de4d81b2528f528a8c89387a91a5053d0c5ac651525060a962ac9ea3e3160e662ccd10e26c43c8f97214a848669ea9596691859450ae62cc3644f4b913d3bc8085c897966172365634ad45092ac61829e859d2b404302c9887ae631680880ac654d4f334196b98930ab58caf065a7a2cd2716517227a53ca2a0215211a80ae21012a56114f27a4ad530b9a0253d2f046a7a9089e859a9e508598a7971494b994d0b34acb13d51b)
(br 119
(k 7 12 0x9bab25145588495eb091926e2664bd2b29e0cd27a2c52b24c284f512b0cd53c4f4f556c4ac832ec5644dd0915622d4b0304a2a9e8788799a073565331ea2ac57a4627a1b25042cd2d35c498959b22c435cad2cc4986b976a282e52d26c5049e95e0b33642ed4514510f2cd570bb2bccd049a9e5ccb38a115d28a95820ca528a3153d0c52bd091710932ec2fce50418d254ca79ae4bc1429793d09b2c52b3d51b)
(br 107
(k 9 16 0x73504cb25e27d330f63062964845fa6627c8303d48360c8b045867266658af2c64984583a5332045d865ab658c9b03a490a822ec9b92f4cc2ed5b2c622cab07b14227c43c4591a2324dca0a665985d9650bb4b44989b54c57c5f8a0884a6647c17e45966a5824c8b32c3646589b1160732848d08b594a9a1e039a8222cab2bc0a118c578a2a1e9789314118266824c50aa69e9332ed2b06b13d2c659c2bcab29ed584197617626459cab5141472fdab25a2ec8f91611625a359830af2ec4f4394bf15e4985784594d4fd1f62cc2a4a59cb286cae61e25942ac97ae68f89f92f4dc1128f9420ca394b78b9a324986c83da3e23e4489f93a5bc27c4194e13e4547292606e5043384f22d4f0e50812e460889142132284b542428427c598e553c40892ace1422053d5154b163163282b0853a6e27ca2a6623e9a942a596114b5749cb1206929a408c15942852f0a117624c5791f2c2a985c849aca54c4c8a114b21e13c811714bc13c9f15ea78364ad0d92cc448c15041327284ca8230421c8914214e224b542424c27ca10675041b29790f19647c815152b34c1421a6839024b45786c8f50832ec20ccb0bf2cc394659a62bc8d0b50e625a2849b0832ec30252ca6ae653ccb1a63489f8a297e43c9e895a961eab986993f21e5089e9212bc2bca7a5aa985a53d0f55cc21c41aa61ea19d4b0f5334404bf0bb58c09e4d815e4d9ea58d7309b43c5d89f9560f522cbf1cc5353314d27e2bc668bf13a102439a6b284f41cccd2425488114b2de11e6693f0b32fcd9034a7a9684189593d2ac6995ea08284c88c8a8a156a08508b33d42acaf4ac2cc2e6408b31cc364969412e653cd315e9e8578f51362cd014bd1b)
(k 8 13 0x14e4b44f4cb2c429c434bf08b4dc6052b2e42cc4389f10d24ccd0868a14ac5f85099612f29cb342432c2854f12b20caf0aea0229e58c4252325e23e58ccd2ec2ec97a561534249191f0b7a46256a98be46c9795608489ea9e348a791a1065894546c2fc234bb1351ea46caf13e2b253cc748c42466880ab299996116196106a991b53c33447d6708fa5640858942a2963172b28b12664bc20d535641165c90e142564116a2ac628e2a645a9e2c64e4c729458c4382851b53c4344ac8117c5f85bd5347c22d4542446c9586d2b258caf34d07)))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000040004000010000000000000000000001, 0x100104b0018410000000000000000000000000) :=
(br 115
(br 160
(br 140
(br 134
(k 8 13 0x13f2ba5153109d15e61825c5d8388575391f4cd0659d64ea8a2283acbb5942465f82ec81851b2ab198653c2c66199515e9d85da62334750910c23ac19aa39864ec28e5499e15217e309760d21529c8712a43489713b274cf19a2a21a4915140ee488bb08133c45875840a8a12e9d88b1842766589d99e54aca1455949c8659393dd172945743cc9c8be2dc246488459e64796f0b29225f833c46c8b26c46ca509b3dc2724785f3aca908da623ac97046d3f1ee4bc7719e2dc48c4887523c2567b91727ccd05488909c9e623c6905d1b41d4b722c25422c6930caf3142a417e9892228c1dc4882e86d0ea4c99a2ec4e85f89d90729e479370cb2b64dd1b13e7586795e17e1372fceb057936678b88b8b1a669450bf5747d0ef03ea0e4bd7303391e3bc9f88395ead8b30af2545149d30d15)
(br 64
(k 9 17 0x9b01fa5623cb311716619cf32a40c29596e25626c6d93e1d626c5992e0294612a419ceb2cc4f92209f4ac2ac5993b0939662ac7d22e22c910959ee938730ab4ad330b33cc4581dc799272cc970b31e64ace307d1165b84856313b2cc3bcf328cf507988a2667a88b0ab1d42cc5b98a16616e958fa7598222e4942cc7d256514d912f05f22a7581d4eb53c49c4a87d27c0be938770fa0a64f9220752444aa6226c1c422c3f13b18419c7d0ea28a43827a2e5281aca51451f44d822c9f0ea989de5d8b78308734844fc294a349c1ea294a336c13e3aca1a4e958244c11d61855d0910a311e528f304f92226c532a413a938c127e0c22664e9d62567ba2e2425148b9761462769391702faba23c4f9d60aea7e308e622e4ec349451e61e619cc52a45d91665822e4fc4cc28d6f2a62a2718bb236b88ad4ec40d4729446c9f8f712e2665d8baa06988af883266122122a18489525641167788aaa63e8c53cc2445195a2944fc4c50324213aa1a8e9385194704193a7988b12e7a99e04389e4888f11522e4ac9d13f2562742746749c20e47a0622e22c116af8a3a0e4ad030e619e4e9b214346c998399d613a13c45a4e45412247a0611640cef30420c50ccf13638c17d2b0753bcbb10725e2062ecef1b65186c88f05f4fc4ac7311b2562752f19e3141756525cc3)
(br 85
(k 9 16 0xc528a28aac88a86591e494628778e3196bc96549c3bc818954c418c4a92130c4ac17e9393e24e779ea2b20891ea4954718a255ad099122055564950da1857d29a2060faacaca1c8938eb28a3149f1861b40d26192214528e5f9b225c951960891d4a298218a66845026248867254bf07597e8a88b9961c6454cd0579e61369f854c7d1124f901314a90cb0fa106254c30f533451cac98a0b7afa7a861166314188ea908ba0ef5649c84483e9451153cd5918a5482a4668da95822ca9664b887790327eae84cc798b3a2a33a62ab2908ad8f708aa663acb893e06d4ac5c4e340c3ac25c6d24e25e7a9661ee4fc1823652709f3acb317528a4550357457449c5797e17e3046d1862ba1b47d3bc2564cc4516722a9d9750455944ac2669393e629523161f43ad671595d42564593307d27cf50f50971d4b30eb2b262a42b58a28b19071e646d212662424f89393128a2623349f09f3d52b0579e63d4959de0ae99aa2861a2a81a8e25822e2a48199aa28549212068a89504aa62314af1070c52cceb1170cd4bc2bd2b1de7a92622a18a7582627b9032a449caf0991714948a8ad3344549c9d62442d1250bf3ac3acc55942ec488cb242334f509b15e3d49506693206d3347598a19a45822cbb254136628cd11e2546124abe87583346d04799a3047d5741b4910830eb1f44591b07d49c11e4f91b256668bb07d244a90489762a495514db)
(br 113
(k 9 17 0x2444b246246988779862dc7511233446c45855294286668ea1442a8990fa15d1d43487d5c40eaaeb327a84ad5d15d36d6507a93a928669712766284c8cd514310750fa2642a83a982116308db3d55d0f5494574c504587d5c46c82a8d9664a50991b225c5d8a55144e88a12e2bc6693d0750b8ac6668a1a761f40bf244348ea98aea2ba1f5451271b640d6507d2e2654669454946d1591276542eca503ea76578ae8bb12e49cc30973144dc30d2b19e1869d84790125693a8a1332cc778db2764dc2bd2f0b32ce50d2b0ef1b64ad273d495040c8f16693819647a4ea29312ca17e33c2dc5f8cf1f423c8b09f8c26594a07d27c11ea292228a4183092b10622438aea6685f8b315e10e669592760995749991b36c53448c95a8a2369d8672629f8a9851d594fcb28b2a561b64fc2fd2b57527314a90c524a2ae2542bd591950af4947518a15e15eba8fa24643a4e0750953cd751274942755918a618578bb1461823e89d05da464ac8b051ade2ec6112b25c286be97549c1d4518890faae9ea02eafa2b2928551c44486d0fa2fa3a8c533521)
(br 57
(k 9 17 0x9f996958459861865d8918f333c30c958c140c16645d3b0f332c45c4f9d61464cc304eb22e3dcdb11716626648cf513b4fc27ceb2756f0c313650c8f136818f30eb2fc6d8759664fc7b8b78599ee1665d85d9315cc5bc808cf176a782ecb350c9ca460eb276598599760912fc47a024e5331632763ac30d010a54e507075aa258c59cc795f4cd2b54c32c2546d8579522ba48841aa6b18a98a92ec9f85fa063cc2be668eb066ac6978a8a7e316b68afa6295a360af1763dc3ad5d2669584794d0f515353436b32262c183d55d2649d9b60eb2fc578c140c6641767a8cb57436ca519e8b89288719e31418a75898a2aae93b2cc2bc5d8b315d45c8186085789f2ecdb254202ba93b079a622945793b31465498898aba8a86588193e2669599a0914c4114bb254294a796d2b22369d86da2ab29521761d64cd2b0529764accd0a89763148aa760a54ec314cd27c7984f8cb0950ee5d92b0af22c23cdb3d5214dc1f412b334364bb0993047d0d209b1f4610c51ea488a557430c2fd2b0c317e2942e9222564b86184897e3ccd90c10db2fc9f12b09f1dc294bf22e1672fc612ec2444ea024a89991b1e619a8186d33c45c4fc999070bf40c8bac63cc2fc6293f1b2958b986717640c2948b4e4294658ae97e8088085da723cccf2a545)
(k 9 19 0x22ccd18228c5484bcc3262514678ef2ec0da5d8c512a5784d9371de798568618cd19e4d8448d619e6589d9de27e3bc67a8a1e875845a622625d97e18619ab795b2862423bcaf12b3dc0ba7792155c3bd070cd51c4ccad97128e9f90628a3dc2e88928e254970b30ea0eb1868a92514a2467aae21ea2951712b07d2cc45893a2e40d9908b28a26c619151ea32c26c25cc30753d4b3048d4d5147aa2e24e24ea28be9ea1ea514c34ac9505290e1b43b8308e217e33c3045f8cf5147d1652ce2cd150348b749c5792a54820c459ea0b73d4518ea0e2ac8a50951261dc51c8b08b2dc6918d03aa66ba91529a3ea424e8678cd1532cc1221f4db11546c6681f5152362ce51c7540c3104b94a2065bc66a4636d170670286419226d89f3ac6c84899a16636c970cf07d36ca311711748c938919664588a8938a54dc30d1b19a1d625d4540d5d0b791b3344cc6691b0b330446cdb5740c45798677830c970cb49c30c8b95e15e6d86d859ab632cf70971868d816cbf0af30c1ac8b0af36c294cf40c9502e97e28a6d89314509b33c45276819330b61224e4b313646c5f8eb1b65285f85f96636d1516e1d6608528938eb45ccb051c8b236a29153341d646cdb0830fa8b84b91b1e63b88d828aba3398a54845881a8e16640c3dcdb20c6583a9d6116206a393a0db14c3e86593a2063ac938f722c9f0668c358d1b0f50f732c5f8c312e28c5485f8a92bcf34848f))))))
(br 116
(k 9 17 0x1031761372cc4dcbf25685850cbb14617e958cf46c26a4a89193a28ccb04e88717ea295f21a11640c19e548458e683ae23b8cf21a5d89d51523107171434958518bb15a98a360958ef2ed1b21640d250a92d48b84e8a2a4614548d0d0b88b88fa4e4bb1469283ea3613e0ce628cf45c2ec9591712b49448cc503ba1a6585fcbb14633d1b22c23c3bd1b13e1968696a9d885815a4ac670812a48b46c3e8518bf2d446c65a2e12545c8191e1021c43493a9394a24640c92811e818cf48c48d071232064fc25c41cbb4ad0b5144c4778c506d2fc4c4cf46c8b842d5312528a4e88f09297e17ea2a0610e32c958a315a1968b89597617667a36939360db1462564a85d85595f4ac6da621069da360b524a608bf40c10698855a5645d350bf13b25646c679768688da0e5781028387324aa984f48f2560b523d0115a8b82ec6ca46a2820425d3545c495032ac36c8386089715e418bf09312a30457849caf20c2bcaf92727e4589390e95883820caf25e958819365d833cbb11621c5195a8d8b183985792d2ec2bc8b0af4ac4b896a024a8a3040d5928a36a4a0d2204a512b17611e1f547071404b5434c3)
(br 108
(k 9 17 0x27a1760bb2953d2aa9d94516e14349cbf11707d46c8a90730c4d4cd0ab24627a50d1b2161ca08e1d49541c4f51504c84f48a8ba6181cc5522c9512b08da56b89431f4ae830c1751b20ce50a7a5615530d0705d05d2548ba7a22e5288a99a40822c88ca95932224430c5d0ea11e2944e8718fa2cc8118131a10b2ac8d8b311e204e56b431693a6a92814a9e8729861f46694546c2ec49d1b19a9b89ba1604d477922938a519a1f51b2169287291b41d790730732fc3949f8528728728ee4884d8559224a85291e308918834dc5785d2fcaf93f1ee458418a908b16340c951cd1b05f8f746c2664a8e695826c3b85f8cd20c47a3693895873039a9e0e66788f0479225f8c20e646c9a8a28e34ac6685d94a45a161351433941752b46cc30bb16e2fc40c4ac255031cd2311e216938478419523bc5f84192b2aa22a363e81cd0b03a9ca2464d88f0fa8da4a15e2544d8668c217e6185483092a30c9a9221662069b84a91e3e82a4bf1351cd1b45531)
(br 128
(k 9 15 0x4e88b21a18650c2747719e4a8cf196458c30bf09d30c65a2e24645cc511719630d0d05310730d152443e89792b59c1747d0bf4dc6594306195e47a2e03ea2e394bb42c11685852a2e93ad21160e65f8cf1172ac2fd0d0911f42accb0af23c27ecc8aaa4e246665032a6398ab19623d17065b3254d150cf17e17e75a1a22a2fc50d2719648ab20479168b8518ae9762bc7d5a48906793548c25472a165a486af224e1232bca292a43422e918bf24e092394f505d13a17e45a8a1463eb320ba11e729151ea2d49107d0b50479ca4887a84d95e49c45b329199e1220ba5a98a4c82cd1511536c9588a85652330d351450da8b88b94526e72881aba05fa56458b50eb30c116959ca2fe2fc256619ca22a6785fa2e5784c94609216a488579125da1a11e48d274e426e132245152fc2fd0704389b08f3acbf09a97e918a542c22c98a1a0a294a5f86d95e4ed1708714a3acb50bf15e5b88a8459361225a88691522e0be23d271f422a869d621a5144ed0b24e2e68b94a6589b8e314726e8a885a6a41c0d252a1a0a551493a2e1365b45793109aa9e4ec988fa1225a851c4d5311f4a548ccf09996641c6d92d25648c0e69588f0ab49d0b0ab0af23d1713113625c3ccaf0a51741a4959d61b50d314a9)
(br 144
(br 68
(k 8 14 0x3988e1762bc6b1563143ad1b07332c3688699a518a918a2fc09f1545486d2dcaf02a8f528cc103b8af28c2bc550af16c5d065946304398af23c7d08a8aa0ab1d64187d07d27cc50554d413e6682d84f95e1cc7d13608128ceb1d41569392a1152bc1968a9460fa5d8973d41b612e3686d8ab1c64f95e1032bc519362a64dc958bb1c62568187990321633c9f8a34348d99a1e61d4f54945309b2aa12a0d25289b03b8ef36c2055f334bb07549c5782ec718779460cf46c5b91e0e66599a26c5788a9ea7983d5890a932c2a4528af0ea5ba561462ec9f90324e09e57a725a84a90315913b1d440ca52bc2bc5f8aa276434690bf13b4ac294831e60d25d89dab23985289e9372aa478c549c1ee51c79871a4e5790b1f449c8b8f319e4d8958868b524a8189ba7a45c19e7193d2568584f4ef1c64949b92b46ccd0c517d1d41d462a5619a8688194a7588b92b12b1e69b8e33d48b)
(k 9 18 0x9a8f512526a3e9150ba24a40830c9d25479842c9f22a51c8f0f31867287a8950cb09f23c9d15e1167282dc9d2ec16c3d45d9161ea798af1f559027ceb19a9a83e83e93e629152a43345f85b8cd23c9a8ea115564136578aa15e6686691e2062eca503eaaa15e6689990b21a38c6593e19653c77899a6e41c718772ec27c938ce9252ac3d492abea38868335954948a88a9ea7981ea83ace53c14ac6a864349299e19e2fc5d87d0af3345a88b1c616a2bc66a1a9c88a84fa2e4dc8d9574f44f4cf11b5bca783ea2a0d64f50b62c54c9d92b15342c2ac830bb38c4550359c1ca1f4af0b625c4e83d54721645846d3d20e6191e0c34f433d6f19d51c3350b50d691a433a62866a2a4d423662ada27a52849c454eb4dc528c513738c07d554eb41c2ec52a7a27a2946294f3342aa8587596346d2b6a4868779370a516a8685d88341d590ef11714a1f4af0af4349f88b1ee2faa3a72548e220641ca78528aa8fa75892a4e3341534950326e28649c2950730c4344f485a4e39449d555b413e8390d27a394aa9d62163ac3e90d53c2ec3e9ea08b1c43b88f21a1f4cd1631331c683820d0307a9255f4bb51c54d551373cc728aa85a9c6206928619ca3dd0d066a4a41ca1a16ac8d21c636c53c6283e93e7592715513e1f4cd12a2d420c3e94a26a1372552709a8fa7585596a5d8a1826cb54dcf32a579))
(br 156
(k 0 0 0x0)
(br 152
(k 9 17 0x1e64ed37072ade116a58a59ee1862fd032ba25d0d0578b53bc86867a9e32d150cb15617e81982136304528409d625c5d86d90d19608b2acbf12721aa78e32449aa162c61d623d2712b3043044aceb12e0e6578cf09b0e3256399761d62eccb46c42c26ce5206928678c31968aad22860af51c5f84d9761769e8a28a28ee2bc5f99e0bb33c515470bb0e2204578833949a83cc9d9163acc5435231691034bc79857a7e3ac3ccf70cb2962ec6d8eb49c0ee2ea761de33a5f97327a99820d0324e0db4bc9b9ee0f326c196d49229f82e8910fa33879ad23087b93b15349c99847a065aa2a0cc93f3145f8b6a8e8693d26649d2b09b18a0ee25c1dc4fc3b89e17c9103e9062449f05f07d27c9b0f72fd2b086851276276718814ac6794a18a18a3045f8f74ac9e8bb26e458958a999e25665865827d2b26cab0ab04f9564da6e135244bf0ab12253426cf317e1e6679c62ba58caa91e938136a990316f10353c7326e43471a9a1962ec630718c65f82454f136136b18bb33d2314f0974fc4784797e11e2fa5750d15b2ac6a5373dc16aa785a9361f4671828aa1632c6d17e13632c950914d426c4887989b20c4b98a17e4fd5508f17e5282fc9b1225d8478479062ac0be4d4ab1e626caa97e3e85d8488ee24c419ca07112e16e3e8b1906ad82547d15e9993d4ac1745f84989b08691e26cf32561964898a1069a83b84195e26c1a42e8e64a84785790619a4d82ea2a28c2542fc914d47d09b0eb174489ca2983cc3149f936308778f317e3e84183e95eaa8418731ee27e99a5610618a758a5394450ab0ab1ca4783947724c1dc4092e28c0be23ccb19e2fc7309b2ecb514d13f42c36c2293558c4a8a509b17e0712fc4d8933ace50bf19c26c18ab195538c2465f8cf42c4dc5190b3dc9107198a3dcf315b0cb26eb987b97e4f47190b2ec56c718f74ac8b46ca9)
(k 8 15 0x7589e98627a8b8bca4e1274d4b8a4a8ba969296329e0e2a293b17927a7589a89aaf293a161ca2469a8918e21762aa9aa2e49c4949aa0626a85ab21251251142744f8974d4710a44d515047a2e18a42d2513d49c494729451861f51b1992064947295d5648ab5212d31ad68479ca574174ac86d236cc82e292a3612349c66a7a1ea24a46c21d274f50b0e541d790e506b0f52545d0fa1487987988a8a93222e23c9b85d9c645411620cc512a23c3ea760af116bc8bc8fa4ac4ac5548728611621d3d09b90e8a8e29389a91533426a388958fa166a28c53aca9047a0627a8b88ba6a494565150419528d8858aea2e46c8a8af9174d4454a93344ec6693524426e8a97924a1565e45e4e30ab3150b2aa50c2ad170690a95b4668558fa2f292857a8624a48a361525748f49c4ac22d992ba08145c5950313e3a8b512b08b13eaaa6a0ba549d625626a26a4f93f42c77857827c472ac47a2e12a205153d489))))))))
(br 154
(br 116
(k 9 16 0x21a1760fa22c6322e408cf17e09598222e658cf20422c5da3643843a024e411629d0b24a28a8f8818574dc0ae9ba2a26e14e15a6790232d1b0cf23e14e8a83e89546c928e60cb17e39839a6e5a88d8518a7206ae895a1623633c8b0cb08b2fc568a747c29c6596a494ab4c424429a39839a7657cb89161f45fa3607d1450d05721cbb17120446c4c45129a53ca290d03ba1a27a8d89114627d3b10228a4399612732c9ba2e20e36422d0d0919761cc9995208b2625da3625c2a46ca160e61ac389462cccf29428c1165d8a319e86833d0d12424a819171b63984c4831251254c4bb05aae21cc4397e0bb4ed5119e8d85f8039ad65fa628d9162d49991720e5595e0aa07d2acaf021c7d27c488931512b4494a52ec33c5593125c598a32e423e256a2a0226622c5152341c1cc2048fa8a0e64ed2b0a14f5150bb26628c2562567790717e81846a7a2562cd5b13347d1524a558b904ccab5bc9d92710212258c80b168b81dc5fac641c55857a2e2b2818518bb20e40c41caf4ec17e8194b4ac4b44ad510ce1764593f206a2825c47c77272b98bf25693a1a0cb27a47d5108715e45c5fc98abe47d2b0c114650c8f95a12d5fc9595541c1162455116a5f85395514719e23e9d95541c57c21d1f12e26257a561062e53d04acab22cbf0b297628cad12b32d6946cc3)
(br 128
(k 9 18 0x2ba33cf514a4c47586789897e9b86193704f1f47a8760573aca70235311cc490608e642c93a8a11632c538528a733d0d04b94a19e295311270db43cc30c151443c909ea718568bf2743ac3d4e30a5434304574e31f415e718f529c8b847d5d2c624447ceb24e5591205398214e48af208b14ebc97e2fa38cbb09712229cc31a44ec15e07d22ca7304518bf0a51225da6e2762bc8792738c23ecc8a716a1f447ceb122454939561d6294294cf4342fc4b8a316e32c2bc8188b14649c67a6e13a2489783e8c310333c5faa628647c42cc11d6a2840c8b08b3ac598db19e9b8e60319d65f85f94a33c5789743415e9d86090e2e25f89d9860af22c27ca333ce31e48786b2861c69890d55c55d4f07705f8ba458c124430c4894f32c0ce4aaba091274a994315638c8fa6609093a49d570f22bc274c11563e841c659561964e85fa6e4351704eade54c59d450c3435150eb27a304578608ee538d2ac8528eb0c31221165a8af97e12267aa6186518af11f10e1767588395b23e22c5a8a330c579560ab2d42d4af0b514e7585fa9e16a2ed1709595e2d45187717e124c34342d424e5294616a6185a92717e2ae6192b14e579c69c8558459c620c59848aba1475c4ca8538e34c4a2838c558fa1a45c599069274999ea1ea1c63e83e90e07d3d4a713a2ad79304145664c124e8b845847c8b57c0ba459561562baa2a2e28e868318ab4c409a1e48b0e24382e94e5f8a986322e21cb50b503995d5146311514a1f886a2e07e53cbc93317345c9d08b0a7a1e3184fa7649ce304fa4e2d413e3e9ea5599622e4c4a78658a510b4dc5592204593714638d6b29e0e68b94a29d3b0a79c69389390e0e241caf33ca9)
(br 144
(k 9 19 0x4a89706095e10251ca317958c22ccf1561565f91212e3c8b183aa3638cf514a2ac22d632241c6aaab219a1f423666a6629e659172a42bc28d5528e5c90617e22428c438975541823343e8b52242aca951c3d0ab0f223622e53ca920d7105190338c3351f10b33c2acbf19629e2e475a0e45c9f0e32069c833d530c14dc8d8b317e30c9c8b939408da3e41c719861429c84a97e2f2608b493932c690830cb27cb88409ca17958d1b2723c87a93d0679ea1ea57a6622c938609371c6a787196a4486581d6ac93d14a448d4af20ab19ebc9ea9985d84b8c1225170cb284988508a39592ec3c9391ca6186196a1c82dcaf12e274518e52e59905f9071c67a8aaa7a1769b8b32fc718f50e350c839372c62a65bc719372ec20462da93955914227a565310859271125d85c4ce97619e42c41d336a4a928ee489e9250cb0bb1160e65fa367a881a4e11b29485a2e1ea45c22e9ea4e4384f492a3645caf0858ef1964590722e6689288d90b38c1d5471f40ef2aa2fc58c831a53d1ca544a3986b4859861a0e5cc284ef08920e7a82247a9c6a785a88d98653d316242ac41ce34e42ec5f89716e2cc2ec9d28e4e45784e8b722e4f84e897394b955c116448609691122a45f88f8a9334830691310795a4830a38ea3d4892b213151ca90870ea1ea44aaa7184c49ea3647c1d415e28d1b224acaaa398304eb186728182729311061ca3ca36564549022f25545e4e5123072a365189d9c614639903224ac8a94dc0349166690338c408eb27c40d3909c99a3ac7288b16a13e23e44982558b929c41c2ce4c483956c489d26e09d51c2acbb2a62d645d3713127d69055a62ac8565854e515)
(br 108
(k 9 17 0x13d10307199a8694e57425686853a6614eaea7612b13b434a721e2ec85a9e1765145785d8af53c29c4f51b2aa42c5e50d11b14e8f82ad0b21a9599a45855895a1a59caa88d92b2069e8869675145e44890f1cc9588b1462ed632460915150d19a8f85bd1f21a9d9860cf42c818752be435250a710d1c66185192226e5147190e3342740836a45d25424e5f85f9860aa3b9222088b90d24e22c0e355c55cb343cc30af45411455d25186668e209114e878618cd14e24e81a1a18638d1f13319a85af213a2944344f50f30c1a44084f8e2235170c32dc494a30c3244246468a629cb956445c9291f0bb16628c45d2b2e44ac8f95610f49421e9590622c8f9c61862bd150c30c31d40e2494832f2284cd0cd17930c911792340ee469032e50d4e41cc0bb1cd1b4ac9190f09588197e2ec7315617e15a55a364885f8518ab0e60ab2448b12e3a85f85d84f97e2e90628456a4a1764dc13d2ec8b46c15a459c62dca50ab1c608b1dc5789f2841c43c88b08b156ab89122a15e5752b0e309591686a9e4199a12e5c815a8dabe2369d82b4a333c19a46d3b0399226786794a2765ca0621a276319c60ee122398b92aca70ab11f1cc1cd0f05f92a1ca10612a8fa7a1ca5f8ba38c0c65343b4ad1b067a1e19e8da460ba8ce22c5d55f0952bd2b08b38c256978cf1dc0ee4888b2fd0d30d31)
(k 9 18 0x12232c8a90d15621e4348a89123e61886848a165f82048314e11524c7d122608398cb23e27c8790b12e10b27c47c539d61f46184f92e24cc112b11b30c8a90b2f2116ae8ae996494bb045a361794f47313e454af5a41968685d50d22a53d0d18614599102b88b9aa639440d37042c7538c5ad1b065a369d88db0e1463044eccd5742169d8578ad38d2509303a9822e88d857a1e3989f0752fd955a42a24544ac7324ab488da1e19686abe53428c4b89f09f2bc21e538af3d454c9133c1ca8d8b185f88f98632c57a3627822cbf19a86885887a8a0e62fd1b0bf4349108d13e28c27c2b9229b82a2af8318575c51b11b1cca2831a1a0e546c9b90d33ca704fa8e16a304668af5c4679c6bc8f20e343c5b8af0ee28c32c9f1f40b31f571454630931222882167195322a4344dc718418a346c87aba1c64f8b51f53b0f5027c7d32c910b53345795613e2ac1c63e96a28c244cb10f2cccf08a8468912ac6785593e2dc2bce31f4bf028c830ce27c5daba1c6a789391b4342fc2051f08590d2fc6714632c910679c630427a5289132d0f0f70830b519e3dcbf15d32d1b21a51d570af8ab47c5794f13e43447d0f10f42c244398b595e5f85751b21eb4a564586d8b319626e21e3051b0e34353b08110d1694accd27a38c38c32d1b2be4ec28d0b3d42367a88313e60846ce32bc6315f2fc0bf1749115e28ccf29ca90bf02acbf2449d8bb0bf55d2513b1462aca709f09f2069d95f53c184668910a72bccf0730a31228689d8a348cc32e44ec55841cab09319c508a51170bf55c9f0ef2b4bb03e849c770ce6197627d2b14e20610e5d9222cc244122af97e2bceb0ab92b2ec4487939424440c8728c38c48cef0a747c29d0d09f4ac4cd1733539)))))
(br 172
(br 116
(k 9 19 0x8c90f3bc55a662624cc969451721869393740c08f49c8f90730c0ef40cc326c4b4ab29686852d27266658a79311032a6939250ef45426665865a4a24a5d8b543c839b61862e45584552715343cb30671de4fc548b350c12530c2fc2bcab4c430d0d13a5151512549c14e5ca1e8183bc579314548c851d0d49c4350721e6da5e2322ecd91964489514a67919173125465471534cc9e8a2a022b621c4fcc315e8aa4e2a63144e892a6e514868b90b34540bb10d19cef1668c9868182ec93a1a7b8b190305d90330d2f1034cc06199e4aa1a96a0e13a15e28c2bd03304538b30bb33c4345299614a5ca1e2a605290641ca78b52ec232458459766186197286812a6189f2ec458ab3bd1f4ec4946d84e93711e9382cc45a4e9f8494b794a4dd3b04795336d31059aa61464798611528c28c5151549c879de0b343cb90628bb49c29e9ba760bf4c553027cbb2945f8b5a4ea28778bf30c3644eca313b2ec1145290e264b940c2948a8b508b24e17692a8a13232c91022c22cbb5ac36d4f14e1b65a94a9d85189297619e529721272e24ec910a693b19ca314d23e2c69d97613628c4588aa4e4fccf30d0d48c57429d232660bb21d2514f0a7ade40c8f04597e2049e8cf54c23ca693707baa64dc7727a3989f88f26c26cab4c428e9293d206059a9ea993f4c53b10d06d0d92ae28ea29514343dc8149440d3127e5c89890317f17f2cd2509d36c2be98a7e28a4dc47a7a26e33c6585297e0bb2fcb9136362a7a1a93a1624e24c2fc5ca0613d2325284b97226e4ecc510d2fc42cc12cc5585f9b613a2de5484949d0bf1232448ca1a24643a4e4dccb10d07d25a204a912d1154049d17225c9b0bf08f3144dcdb17217236cab21a578364554c120c136409192442ac30553404364808578ce22c404b512e868b930d17)
(br 128
(br 140
(k 8 13 0x658559d613a266a9862aba2a6b88628da0c154c5d89d254b30c1123574b886d09115e3049515612aa29b60eb4dca382ad531c69382ce99a8e61855899aa638c9ba762a62944789b92a2a662a4681849c61897157274574bb114488a289d0c4315710da13a0e630c6d89724e274c1255170eb27607d1b4ab05d14a4786193a38c458c10fa2ed531332467183e95611e5285d89722a0a49d3d429e45c3e9ea575370c30f53044e92a08b4dca98ab31521)
(br 156
(k 7 11 0x8b9869191f22c5189b95e15e8a88b484628a528a1c6579ad1f43144547d43448c22e9395e0f23ad210a2916434c306908f1e426cc33940724689b0fa5d88688b32c4510d04c90d2fc8d3943e8c31224583e8e5112244bb146ae848d03062a061c44517d08b40c49c890791dc1e49f48409f134791121f452a1a26e11e8b847a422ac40d0d394b5)
(k 9 18 0xe349c9ba8a1273941828b9ea1ca275814f4c08a30e62749387289530caea7a302368c51821f448a461d68f82952f11719e32c5fa4e5345d5230b88e54bc23c5aa161ca49c26c9ba0650d230b79272d430ce515e2cc55c9d45d3d14517e8f833d0d0728c50cf54d030679ca29c4ecb543452a4608f3950f0b547c4fc728db3d53107d0b515726c618a98c326e1d6869ca13e314af1343149d89d0c32625a86295ece8274c30c340ca50c104f8b5116a989baba3989704f03e9821b697ade52c305370f325c8f12303ba46609c616d30c9d3d5211e40ee182598af45c6d86092a0f20f240cc11d62444a89709e91f1e41b43c9861e6988951cd53045d331e632c733d4c124e244818619d62ed450771ea27c818db0452644a93a13d4cc9792712a5580c4794351510709d22e36d5502ec6b14550d1712f3944bd55097ace555150a74dc2548a88b1ca302aaa461c69382744509d09d116149ca25e48c9394a24e45c48cc3254ae91e9e845d4547c3942949d0c31962fceb0c349c4dc8f82fd0319630c71a4e1167586192725d450728cf534af43440c368244c557415e8189708b2ec36c9125422c9b9ca0cb2447285294e0c524e5d4529164547943443c3948785f95e8691523e618608fa988608af04e94f3d47283d45d1262dc9522c3d47d0cb0bb1f4a50c112aae81f4c11968a8608529272fc4785588f26e678559968b86794e24e5bc2fca1aa61ea5587a9c611686849ce321a11e4e8579764a847967394c348469040d2f2a62ce9b8aea460e6aa9430578eb2167290f22a47a7a19e4550d23e27a11e9b8e321a938254af22a2d41764345a8cb4eca514f08191e9b8aa94338c5591f04d99e86a4e0a522c5384aaba7586588b12e07d26e38c5d12a574c10c112a5a84dd6708f53c8f94333cf548489)))
(br 108
(k 9 18 0x11525a4cc4545292d47c988aa94525a4e5270879e627a5752f23e9284950f27a4c443d1f48c26c9888a92553c2e4e30bb2fd0b043ca512a9893d0a54e42ac2cd3d45427d074fc27ab79250928820a51053d70456c33461a3e50c5fa8a20e0a511e9eaa64e48a89d84117e0bb30d0751411eae8814944f43cc6689147cab6446a49ca6e04aa7a2fc8398611e3ccaf10745430d251073347101dd250672cc47b0a0671548109e96623c4f85d8ee529728b848c9787984a9768b852a3e21e49d554f41761161dcf345d4507107133426c45c1f4bb6142750f114205ad10f10f1f55d4942ec5ca6219a1021f4668af0cd136479e60e291a2a778b18574b929414a3e84d09f21e1860fa5d97227442d5127d570b929c614539e622822ca888a9c81f5a91a92ec2e4f305535a389020b9116304a890248a4a0a70ba59847a1e49c19a7985ca1e14a5da2e14a08a1e42eb0a09b55c5390292a7a033a460f348d2521eae8459529889b84c53728a9190b13143c51471a4e4a814e9e99a30c62d251452cc54c6684a98698a2a8182751712e264458a716e2fc2465392725e14e8b99a08b20c25e279766184c49b15e3025d428e20e9d94b6552d10f4c4c309913b4b5550bb0618ba19c91136a292a0599223223c8af1f43880f24f99a2bc879391744088193a1162bc4e98609f1f42bc912a25d82e89d15509f4e47d17d20c2743e8d21e42507d1361162bcc3055d5151c51cf707943c49c8795e0e34ed393340fa3184ba760ba559760724e88a92891891ac6276598338c31232bcbb13b1461764d8ab1663894b0c324a8184ed0f0670bf30c3c8af4bc93a621760fa4949b09b3350b4550d03b89d1864c4274b91029185ca160c30d21e430c7748c8592f14e2642fc48c7729e2043ca4e0ba2bc5d89792330d254342044e90d0c32e41864e83c97292a1e08b176c884195e27a50cc310d0d61861225590614a4388213a23cb945ce5)
(br 144
(br 121
(k 8 14 0x26628e9b95126e6a4b68d497e9996f45c17e81a4a1de14e2ed3724aaa8e313f0f524a0ee668e21865f86691212e2745d9721ea75a3e1d63345c8a51ca1c6aa833cb915654cb78939c62fd2509514a2d43acbf24a8fa160d22a6494598e22aa54c89081061a7632c8f1532ac0fa3893a16d4bd8b47c2545588f8cb1a44797d4c51508b15d6544a8458af5d47295522a2622e45445799a9289297e2622bc758b91c61d65f94e15e09a2987116e2ec519121f4cd17e0fa4d96a07747c5f8b98bf15e50c8fa5e38cc34341122548b0a51f45f4529470a194a9985e5331031432958306914a57d6d09549d9530c5349b94345c25c33c9529c60c60cbb14e1865186593a9288f96f0c31165756311755c2da8f9761864b87d146608cb12a3ac5783e9760fa294a905d9864ea667a88f861a6209d47c53a7649454d3345519)
(br 114
(k 6 12 0x2ed231d611e9783ad4749c8383dcdb4945c87594e24a4ec5c85ca8641d0b0af0eb172298b514e99893923143246349860894cc494f7143182858558629d642c5bcc317517)
(br 93
(k 8 16 0x8d12e1cc40a4a09b49c5791624a2e47d14f24a4cca51073d415ea392730c48cb522e08330c32c450fa1251f4a50f56642e46647d1ea45d8512508945d550f50fa45c464c325420425c892d43909991f45c4c48b1951f42bc5c89d09d1f4a886591608b6552d29442c8baaa23e14a465952aa0ee5c93930c3dc968458b7a5a3dc692a24e4b5045a7603f20e50c7116f32d173d56d0812547190721a12a9b858cb50fa2bc896543ac544b56141129b8812621126150d2320e612e388d25286191721aaa86088914a4b47b931041a76578c34941022947122e554b90718fa45c45d330b941c45d3b3d44f0890fa53c1368696a26e41c8ca661274cc3dc22d274ec4ed0320e067a1a448ab42d2516f12554d1707d19522c8b89b8e36144c4b525445c2950712513a8c98608a204529722624ec99898a8e2de8b9eaab892820ec5a665593b2724c42ce8c88929e4c44cc599ea26c4c4bf54c2d46193943515)
(k 9 16 0x434c522a276988998e314633525045b0627e85933061aa6272479430af2e51709521a2e54d55422c5551715529c15e9ca4abf81ea8b9524543c8858e310322a9ca625e48cae224619e1ee9d8e328647ca711f2469988b12d2764fca193342c22c4ecaf30c55422d1f0c341ca18b945d6307b92e28c578298970532bc818eb4cc2bc818a315632c5f8fa1d638c5f8cb1274648f9070ab42c81862b321274948590355c8b057a3224a8393310d25c41ceb131454c30b90a309d99e2e462a06868eb1252ac7194ea384345f9371964552708b47c36c55a0e24e2e4b301cc60a66598f715e22c4d8999568b820e6091f09d32d1711651ceb09715e19a9988f9464ec7b9c629e19a22c334a708b14e5285783499a5aa8e14722d5105c8cd14a15e5aa8e998b89394944351513345d032747190d08b08b3154d09529a3188722a0e35c42bd152d42bd7136c658f524e2e475a660ee5386689d063434628e30eb2e465b060f54543150d19621a4e86297228e9b8e34ec1124584598a3d44a829a662065a865a2a6784cd191964dc8394345d2308a84594a2ac7185f8e32d4608a34c455455c4dafe93847d2721c758bc8148d218a4085a8a50ee29c8aa626684d89d94a3ac08b2768695554ccd13b38c8912519a28cb942c9f))))
(br 140
(br 139
(k 9 17 0x10228a19640a1e0ba25c4e9e61d6b48a28cd2d23684e92a43414532c59a1e2547a8bf09f334294f307993e628628db2e629c5fac6548b287782d9025482aca93d404532ca95140aa33a4a5d847ccd21e3cc0da339630450da254968e25d8af06d89f3343cceb10d2bc79145286658eb27c1b68791e2ac27d0d2c603698a36d630e232c3d50f20c2947a84f98a33c868ce28a50c3153312d22cf30229022ac869765482055d1345c8aea1a6282a8fa18a3682e41548f3143e86a17425a574511021542e94a1564b42ed0d2542047ba4a48b220a50690ba398529ea5489d84f479152a285d88f54c2645485491e9b88a1452a4629561e6314a28da1ee1b4b90a927413d22cf315e13ab1860d452ec2750f09d2449507988a58c878bb13a1ee4b42e94a2441d68f92a86b6226e1762a67a94326e3156304092a48899877848a3e5d8b18cea285585da6ec684fd1f1763dc2ed3324e4f89995b27a47c4f48b28610224e4389115e629e60c31ea408a28b7902116a991e8798211e3d4578eb0db3345d84e93332c1024f8c59e60e2494bb1225584785299e1e65f87998a33414a678c527c4b4558812ec334928f526465430ca52455303c94a2ba6292d43571)
(br 163
(k 8 16 0x15619a29cae8ae8f514e51429d312a41ea54927254e318612215e7985395d186ca8174912ba529852ca0bb53caea2a14e454a795d1e45e54506294e264294c3066986a2895057a764c4aea2aa8a1a1024355318629c7190d2942958526e186a28538388388d25299a0a530d6508f2624cd150c322a6084d8ae857a665584c89ba9ead89988b29e9d85798662a060ee5188b38c28ccf09b40c28a66ab62065589197e24e7993b1510914941f55d2ec2ec5c85d8cf38d3308b0a2ab64ece30812ec3d49d0af2acc10678812e224e9da4613a2a2ae88109fb16b8af628a5450d30cef1372760a20fa8a8818f73144aa1a16e32c5450d182a285293304889e09e29c8b2de668a68669327b88a9460fa2444a95e19a30c8684caa632d0f23c574488434c34ec4c92510329c29cca8409865744ed2560c1f46682887d276528951eab89c607d4cc4cc910cd18a304489322a2928a72acdb)
(k 9 16 0x558ef13319ea986193304a9c61569984c8a71866d922b18778cd0999de38cbb0e32664fcf704c92230ceb5c40bb38c910993148aa1a060966136548bb38c2b6a9a6616624a719b68785bc8aa3e4342444545c477856caf146869226185794e13f2cc77857865a7e488db4cd630a70a1aa618a7190d16b58c5c4ad8ef30c9140d652de38c8a8a72e220e45525029d7f4fd1f08194eb18818819de0c12cc518cb0cb5c51f4cc22abf91f49c9f12d12723e40c8b22a07d40c6d8a29de99850c22b0a1de408b31035c4454db4941022450d2e213a244459de20e2550330cbb0c310327e32c61a8a36c4cc8f9432b6266598b28bb53d530b317632c778a75bc204b910319619628ca717622a2a2b294530ca7a1a87a7613f27453c8f88f0cd15e9993113aa98458af0cd4fce30cf196408a6915102254314e302a83492a478618cd38c1864a93a18692afa18627633c658d25292214d2444a8a50914550d09e9792ba5385391619623e4587d1455e447d3b24412259877a0611665ad612212a7789e937574244672644fca2898a9a2d69d93e12251447d4d10d4ecc304fa762766d86d8cb0ef4ec5c92299ac60a2a064583e84594a2550d1534cc1722bc40a069281450d19e618a688b25e53c928c336cbb48c2ec3ac7b9321ee4589da1e49427462851a4a2ec38cc149c182938eb30c33c3ad4512e2ec2ba2ec9530cb2822c55ca95ac22d5d08b24422cae8fa53c2eca89865286182cd3b4bca289da628a85785794e2646182a51f2467598a868ad9270bf14e2ed3721e26e26e574478629725c456c8aa1aa7a4624a544998a750c494a188794e05799e868b92a6a79374ed031030a7916938a317e2ba22cbb14e21e2ec4384a9221c6579821452044e85d93b3d45785f94a1765c88f4cc1165189d15e92851897a2a40c2bc4ea4e14621a4d88b2ecc33bcf3)))
(br 152
(k 9 18 0x1020a22946791e19a2ec579725d420c5c88b0c3204e509c83c9ca2ed4d13314e7985daba4ed370db15b2664ecb9847a9ea989988f3d415e2d43bca72b632c692ad150a7aa69683cc939de2cc2fa2ba56d3748c4dd3b09797e266a7aa638d0349429697897a7628e968718a785d9c629e4789b13b4dc5fa5a4bca6a061ca1c654c33cc307714d22c22d7939424472b2a32a3ea8e1c64e45fb2a57c63ccaaea28667858d752aea6a8e16e2063ac8f394654bb2d419551c5d93918c4e4ab12f33d2549c53c5752514a1864945f8ad99e5450304b94e5752f3cc28e548f349d4753c7717233ca72ba19e6198a019c695349119e2fa3149f2d45749694a2ec40c578579e62ed2505b98a56c53cbf0af16a6795d24a0d24ec679867284883ac529e63c96317618672aa29185a8a719e30c65a2a8685584f9330d2a9a3e0a7a4a818e502d53d1363956f2064788a8a712532c2542b67986794e928ca96a19e8a94d26c136679ca19aa7a1a15d4ecf50cb19e1964585798629c1a4ca8659520d2408ae8f21164fccf2d42e455034ae20aa40aaa1235c415e348b88f2868b304e5235c4db20621a67a4a1e62ba30d230cb19e5753f3d4e343c09f08f3cd532cc20429c5fa6e818315030f52cce30c504898a4086288194ecc97226e3d418ce32a66d89509385a8ba99a9286299e3c85fb3a07965492a5a4550d05389a1369291508a1365a8599ea2e41e4a50e21024689295522a3689512414e81817e9f89b27c48833891434b505c4cb18c4355f18223cdb08197e17e6d8a78bf0bf2d50d3ac304971031025d8d224e3d454c23c294e312a55454cf5136c18caa1a3e89392d04f98a3e8a52445d4a782785f89b27c204349226287191f0c548d5d13d1d626c488ab25414d1e662a9eaa8ae93f3d48b04793d0c61224fc6749c5d8a690d09140d2309147c36d0f2d44fc19e96a1a47ca703ea1a14f23cf515d2ad152a50b)
(k 7 13 0x55d033325d822b0a3146d03bc5993720633976ae81f4488452ec52a1a1663c83cd0d0b3a46818ef048c9392527c4512543448cef314af079a1a2ba8f92310d43c9f83ac9f15d24c86a2e6682bc929121a44c87939430c335250e5294a3)))))))
(br 184
(br 140
(br 157
(k 9 19 0x2ad5756c9f94718a13aa885449d30c99859aea4bc6d98653c5393318a408918ef23c534658618f5275211034c420662a72494102658bb013e51a464787593332c32cf31769085287d1332462ed1709d2dc47c4b517204b30cb4fc45cab0bb3bc18aa7866a863bc5d88b93332cdb5bc3d47585d8438771cc23d6512e28cc3040c4591e14f204f333c5785190330c28c618b31524e8a799a0e229e4097614f1e63ac8f08130c5183acc317631447ca32cc7329408123e6189d24a958ef0c313a59847cc32663ac9291e5b843d2b1de23ca796f0ef4ccdb54c1162eca518a14619618a45ad6758af0a3097116b5852aa2668334a76542ec7d0c5062a72669322a25d4578a899a15e0fa98866aa28a8668c52942956553c5d454d2d11f4e51711f24254443c8f8a8ac62062952d5941769692a23e5457509719a62862a722a247ca3847ab62bc3e89d454c343426266833ca70a71b633c4348f0bb484c350c50d7312104594a2049f9868f818686943242c389e8c336c998a1a4a658b58a5246494ef46c2bc668294cd0cd3d46589529c6288d90309f3145d8cd49433c9883088f14e2dc33ca329424640caf14a628529960ea206628a5335330529761764886d8f22743bc9f91b19c15e5d93f1cc47c4351b25c0af36d1b27e3bccd30ce3)
(k 9 20 0x1570c350c9583e9430ef55c5ad2b4c41f54f1ea1d653c9286292530c22a988eb24ab58409ea13330c4cc3e8e30f747d310c33aca792513908f4f4988ad22ca512b26253c30d1f0579de998a69ea5baa613a21e8688189ca1e24253455a5646c9299a22a27a4e4999031152ca8dac6494c305393e13e408a78718cb4cda5087b4a86853d531561768692a08b20615e999c6266478549561333dc971034342063c87d334c514f06195629d7d2de25630d0d455310bb0cd11f2ae54cbb4ac38cf711f50c3bd0f12d25648417e6daca8d9eaa386d90d0fa14a23c8687d2eac89debd8408e64fc4552b09d2cc2ec8d87309538cdb14d4342568a9331b62bd39052a9a0ea6daca6182bce318662ac649410d3ccaf53c4544542ea3a99a5385f8bb2942ec8d92a15e3ccc50ef16621e6d852a360af2941f5154342ec6c92a314c30bb2aea7a6217614a36d3307d3146685991f09d10246d2b1b66186d92b0cd22aa896d2642745f8be91ea79d60a92fc51ca719e2ba4c8668af17e9284fc9721e1de5184a95e1de6698617e3354f3d52f02a48f294868b79670fa31454447c4ccef256a98a990261897a1a2ce27a668a8a668dac64944cc4f42bc8f0cd11ea686686691e92aa625e50d0d1021651f49e93aa78ae8b7a1a2ae574e30a791e9980e636c7185791ea98aea1a52b4a13338c40c7b91e1c657857ade1e640857a1a628b3857575534a98baa868da6211b286a69211470519eea1aba2fa5d438c7baba2de56d1b4c45741ccaf1029f89d3d423c36c23ca308f4f49fade29e0e622cbf1862ec27c5bc8f26c30c9d0c34ac2ec8154c17e50cdb46c286a794d23e869d6918b18eb1ea2b65bc9c89ea9e50c8f0f52743aca789f986408628619020eb24cf50c53341767a87799a3ad230cf08f097274c3103176a784799a186334eb0eb19a5694aa98b1875a7215ea78cd43517))
(br 116
(k 9 20 0xa995342c42d3f0734acbea2a5349287ba5e24a216a9a0625654d1f21e077a06a9a4627e206a38495034bc42d2b092a069186da1e4d897823d2f21e9892522e57847c87aa62748b94a1634bc4bc9b2661363e92510b57c12285aa6266495230cf0e216a2294a2bd1b14f08154c9184ad5324a29a11e9ca2e52822d2b24649409a4086d2457d13d19e14a659510cb454aa92546c54c8a96f0ef46c8b95e9d89c832c2d53929416a529769d89da4a8683dd1512540c51d0f2361769794d12f0cb47c40d2513b46c4950d2942944ed1b21c24a4ac5ad0b19536c1f445aa60814954714a12b43c8fa9a9890d099a5e9c89c9254ec9109c90d29419eb58a7266136152528cf1f492a6291a8a1694bc5150d04bd6327e8d8ad8a2a56495030a28609de97aa68a8a28b1a1a8f84cc4bd0345440c1ccdb46d3112f5340734c45d91554c11639a8a28a1326da3629a8688148c50c8a891a1a3bc56c868ef40c28a81897a1a9582c6b9a1a2b49f85da568fa7624a4e48693d45cc3)
(br 128
(k 9 16 0x25a7595d29e21e4bc85a8a48448c578a59361d448c9694a10d2d419e9198aa983ac3149b4343ac61aa6478758c151425c27caf0ea246529c613612322c8f1233ac48cc328a72a621821764e8af09fa4228a5ad1f12140c4ad0f11f095aa690a9e458a7a2a29608b1cceb22a43c4b87195e5388f88b07311f22d2b1b63944ad030a9a563950f30c23e53d6f2a65151712115340c3ad1f21e1d6859170514c34549694f2744bc9892d12145451d1f22e478a28a5216718f2b4830d3b1ea22e979330f54ac8f89192f23eaa827a8b91f09d48cc32aa302a78eb0fa2464acf56641ca8f88f96e36c6652b0f50eb1eaa9a4633286a5a13a4b43e90d2f21e54d10d14509d2aa7593d0453d5994549913f08d15e918859d64ec45d3325e07d28e23cf54b44bc4b52b51445c1f44b45152b32c979ea2bc48d4f1891434f44f5454ed0f13d2a61d617e7a8a9a9e978aa93d4cc3ac2cd3d4ad150bb14716a2952d266574aa94d29e4ec75a3e0e32bc22c38848ce31f422c692fa7a8c481c48b0e32ecf51362babcaa627647cab08f89a2944f45793b45c998450fa4e8ae8479164f45593314e75a4212b42c22d4d12b18916953c5f5794843d51f22aa98a9a6629c33cb50a70db0e43b8695bca98cf1f40e49516a0fa4684d84d98a234578f21363d452915065a9e2286796a3891e2064bc4553313342c3d51f2ac2162ae91818c7d14e879ea1365a822d0f294e34c4a9)
(br 144
(k 9 14 0x1c629a256aa8ea95b022953d29e186a19d629e24a5547133453c8a8cd58c27a46d1722a2368f92b115236a99ea1251c41c429c65a369e87294d1ea45446d5d24a50a7615340c2bce31034ac8f88f85da5e0ea608cb46c30422cbb42d310a312b2066184c5032bc4f423d313ac27ad487d27415e4950338c5284c4a5131494728eb46c27a7596d0818eb3147551c5a85a93e21a528294af3cc434e54c450c39479a6247cc35e47908d08d4c41f4551311842d42947d19a5086d133050a7a0bf23c6784798a9892b54c25e4ad3127628e7583894a1d63ea1a0c32d4629c63c87588b11533454cbb11f27a7185783b99a2d454c868e322c434e51c43ac81881a9ebc819e8196a3ac2bd15176395311a53913d0fa5544f4eb25612d12f27eaa841a7a1969585aa868d89ea2e7a87aa761170bb4ed3d13d3344cc54ceb2769584accd2d445c45d3d16a7a8e20cd54c19a85af2106272a997923c47da90af19a3d4e353c3168a84da162162164588596a4544acbca66a985a8831154cc23d2325e47c4cd39176b783150b10326c579c61162ae246ae976352998a707aa4647c528539ee7983b8bf1365a85d8919e6aa87b9334ad1b4c4a9)
(br 152
(br 108
(k 8 18 0x2bd530a540c4786683397622a3c92d15e8685784514a7191b15d12b434818ab85d8cf19a868e315e918a523e1828791b28a38c9133d5743457a4657c46d532564fc9d9470e343c46d1f073073434a289542d6b22c28c24ca3a0638c1ccab0c13cc3045785299a9d84a94521a9194e12b2ac5990321e46c1228da4625640c730af2363e847839a365285492b23648ccd09592225655a169985982292340c38d0f05f9ca4fc2552b46c40c28e3aa4643c46c2343aa4643ce5434c3)
(br 84
(k 9 16 0x13f3ccb5a469994325a4fc97a8a28ea693b40c3cc3bd331151361152d49d8ab91647a06a98e30339330e60ab51c8128a1565152f0a74ed151c6958b3811aa7899ade4792b48c5a82546291e18a67899a5611e5aaa612655827ca788b13629c5145588a958a792b3d45a9020a7266a283eaa611e5a8ae865a6655a2a14f22c22d3f20671a1621614d304538b53d475a3e2ba0fa998658db17633cb532a0710fa1a451cf332c3ccb315e0792d4510cb1161c4cf31448c6695d16a2ec95842d2b28e659ea10b4fc9681147306d93f32c998ce256968fa394234c10b9a462468f819c9113685842d4f2aea391619a1ea608cf29d4504d8b536c4b471a6629c23ce55bd0f12327a42c9d91f0608fa14a3dccd19e1761de45a462463dcbf574454458bf07d4fc9592332c4ec7b8cf1e60e6858bc99615d1de7aa46394a70528e528a9195f0e31de9d92b27e332a989fa169989794d25655c5e485a964cca186585299e9f8b989f8bf42d5f12b122a9836d0f0be3bc1225297e9185d8e30db32d3b2d51b)
(k 9 17 0x3145a8228314451453948f40c2aea992f28e92881851d2528a7182296a0ef24a2291e04da46b79ca8783bce314a394a9a3e022cbf2867292528a91810622a06398cb0e51224fc458db2d415e17e728cf48cef46c14a28e5a8c54bc5150b29e18a28e7585f94a28c5bcaf0b533c116629ca1d6a2a462a651caba4a19652c296a395715e40cbf08b5152d434206494cd136858aea7a53c9295b1ca57cb793b28e8791f08f19a5bc408668af2851512f22a14f43d0312f54c1568a9534ac4bd250c11763ad1f12b12b2ec22ceb42c6902548198629d2f27632c36d0b46d6910d1233148f9450bb061115250cd21a235151252fa23440d531254343354518a368e5091a06454256869250aa03d19e86a1e0fa8a8338b722a3695e0c327622c97845a06868918e621a494e32d41b47197615b40c919ca3483ccc525e40c2d499886861aa62294545471840d154941030f31b640c9b51ca693b0db53c4bd2b4342062cd2f38c4ad4543c2cc3354504523c2ae47aa6395230e311e3951f1e539)))
(k 6 11 0x21a21e9ea764ed454ac96a1a0aa1f43aa7227248c8d9174f42563b8b3454c309598651416e23d0f23645c5448da8a9e94a0af4545294553c2469e88a85290d45c4350f07348d39334d9))))))
(br 166
(br 144
(k 9 18 0x2bc0ab4c4c51f44e88d11b061196ba9852aa09b4c4b504596a66838c334ab1c42ac4921a254c56042ec6588b84588d9969894a2625a9550454046909593a2ec2bc45c9731414f24d17554246434c326653ce52e425e5c8434c514a988f20c507d2e45aa7649c2aa2a87516a6691205798232d7514a0fa21a529523940e353c83895a4e4348905da7a668958954c4b510d2562a480aba0919129e90112353c8f8db45c4c4608f230d8912b038986186348bb29430c8d29e0c3295330fa5541864b8733142e40fa4588194a2565aa9e44b3224e13b5b4da85547d0af404e31555bc5ca9e14f38c8da7a1662aaa788da8627a838cca3e13d0bb2e4a5196b689e9b619680a2e5742869e8554692c683851d7d4ac7182769e8ee1011a5071c6d383a8a50952aa12a498b713d294691cc40449d5532c5ec3997261ad20cd38c0eb41ca791e2da719314bc15e618aea5e3141a54f434394629720cd1164786295220241d5310728c5a8678518af30c0d2528c332d0d09396a28c33493aaa71b0e1273143948f9d63346183488f9125a8618604710c26295d0fa2d5312ac1814f498aa614a14a315474342bc2bcb512722ce340d3902a8658d253c9519a095a9e608cd1f4262798798d23cc4f13155cb688fa560ba4a8db2463a93917611f0974bc91aea55d010c151cc3054cc3196b68b6b2a2da4e8cd1728b849d171d657585009523c3e8832bc691460d25d8970f2274c305d8af30c9689d1968b832d1753c2243cc6691b09511e23e8d87d30c11461a1a21a658d20d24e916528668af1520f24b8669310ab1c646c66a8e21a5ad3b093a8eae9160b32e422d5321aa7823c5cb3255d1731519)
(br 140
(br 134
(k 8 15 0x3e84d9b225c364bb095b5254461d9127428e5795d2c69186245aca3645d0b2a566d93912751cc3093aea5b861861aea1167591732c1166c8890db24430d512ec75049d171d422e659d619e578b904c5751313649c8ea618a28b297628a618678d95d47d0d426c7589899e24e3acc315113133caf05316e5d825cc3097122186578ba0e433d230618c61d4bb0bb24cd925433ca90ce152658eb16628c27cb70612ec2ecdb1270d2ae9162762444aceb15e1225d89d2726182bd3153c17633c244c35949ca2e5284885d22e0690691748b29422c1227991e2dc22ca93ac0d622d172bc4e45b8a92642568b8751322449709508f15e7589730cc5)
(br 84
(k 9 19 0x5d84dcb7a62628a392a1b62eca3a8a14a4e81b651c9b49c1a448ca3a8a13e2e99a2da1f4af062a02758912642543142ec62a6225431455a4e3347d19128e11e1cd230d246c28a8a19131423c3994a18a988c2ae8404878f32762ba959470a312c7d04b2ac574cd0e336c3083347d53c304a394f2ec659ea18a48c11b294295231b69884f8515141a4eb0c528e262528629d63e8628693355d0145315743cceb24e4a93b0919475740631f55d30448ccd3d44e8599de95aae36c8193f38c26271a3e1663bd270e354c2949d0659ea515230ef15e256176779c63ac6d93f4dc1c620c9f0a51447311f46c838558c52b61663bcb4a8a4dc8da76b582cc3148f16e272668918f333c5d847aca2742ecf554c11e1d93f1b651c49c9d51419e809310cf23c7b840c8f51d3753c8b15310333c2ccf506594a478398c11964a85cd5331426e5289d91e14a6689519927662ade0cf08b0fa5d94a48c498db514097174c51b612636c950cd3d4ab0950658615a4a527517)
(k 9 16 0xc88f50c89454ac18a958e36643bcc8aae274514e922c0fa7a8304f52ac304eb0ab3341f4b90990f2628a28970bb1b25c8cd1960e69b94a19a3dc7589723c3ac9d45c3d449c48cf52645284c9d6bc82a84c8a317636c2442ec19cc122d2704591ea7848c8b3ac16e4c99a3a8668559b65145c89198a24d1708f1ea1cc5584889a1a4a2855172619463045d8b71d61c65d4c319a0941a8a28c108f3acc50c52e4182258608cc9463345da4619a304b728e7a8fa0511ea1a42a9161161543493109892722c910993ac3aca51d422c668690913ac2ad031666283a87a932334610418ea3bc32ca50288eb1d48191e1b6294b317219a36cc530c05523cc50db11e3a8a994a8b83a132132348551ea19628c45cb90a346c2dc458cb0f723c22d311a4a50478ce22c3c8b907311e22c6099a1821ccd908b294116338db1d21c65b8551825d838d3128c1de21c458933046784f87321e51c51c83334518349767a8fa095a5e5b8264c119a28c5d92b48c5584f95151c22c8b90359427c22e669161567589731412e7a83993212e2ed2b36c751155d0758e311e7a92728a1760672dcc10bb364578fa16615e8181f4c11cc19cbb53c4b8364678fa3085b93a12311b0ec2ec678e61d655aba1ea4b8bb38c819311d649c3988d86d9564dd3b5ac20636d5d2464787593a1760cf23c8192b54c2cc39a8a11e40c3b1272754f22c25c1d649d5320636c25d1b23c5d88f8ae85797695887a7e28a81881a3639821c5b9763641ccaf12e49ce30af28e0ba6c8bb2ac51c5b834a464e9861260731d64989e94aa983aca520649c8f12b2c6918918294731262ad1f0f321e2ed5b16940545055ad65144ec47a46b78528bb28a9b86a4931895149d45c95)))
(br 128
(k 8 14 0x11f18628a1ca61a1e28e2568fa9eb4933132186748a287aa3e3aca78c30e31869187594536c81af221625e879330cf15e30c5a4f545d3d11f18a14f1f42455d0ae8fa999d208f22ce502bd3740c3155d02acbb26685a56266312a9855a568f84cc6d9032ba718b3903256a2a1e54826d0f0e51d28f9869884ac72a3e20e47c2bd2b31454c32c8f17628a718af43c4dc0e6a288f294ae8479531569da2e0ab3945d8af30d390a50a52a433c6593b33d5d2bd4f3143152b17947ca91316248b1892241b69da2e23e4c8c30658cf29ec08c098625647d453a433c9583ad1f314578658fa256394519861766c43e9794bc30c3952b2640d6528af0af30d174e50d)
(br 156
(k 8 16 0x1b61452e42e49e8d22ac514d945c23c29e3e85da2e5c845a8a8784ac7194a3351f0cf1d23145aa064aca2a2e334514529723ac30a95a4e28a40d232b608fb228ba9e22e9b89b8ef19e51495a620ef2e42e4514e94ac6945a9454c50f5742064c44ac9ba8a38d2304c4db1de478aa88f27aa98a292712b5743dd3308192b4c54f38c25a25645a625aa1e27e4ad1f0a514f5bc9b94545ca9050a2e4c42b61369ba0653c8f91e1765c8314b941ce509894a11a12f4c48f94a23e959862640c31766ca8a25e49d311f428a5286c92636d1708b05c9b222b0a13128e618839761868f8989b633cb512b1d45acc08b51d632c5c8db55449c25e5d8f723e959171727283dd2b23e16a979173150d)
(k 9 17 0x27a04ad6d05d2550d4ec12246d0d206a284ad3b11f514e51031ca9e98633451451c8192a47c8b8c094f4f4ae82c68698612343416a86b0a0914345792a09530d454ec9eaa2748514e50e54dc1dcd91d215e1b61162ae9994753c3149b27a2d48f2a43992b050c9ba46728729de0db5bc6a4f3244e5574a992b4cc6a46a467a4627a9d91610324424c4889b2ec9596a0b723c5792f1330a279af25483bc958e52a5890cf206256548919333942467292b0e6619b20c3394b946c1b2b386197206c8cb276b791e0ef1f44d8a3176256619723a55d0d90c15149509998906727c7d15d08f4cd6f14722c5a9520a92ce7787284d8c35e55d0b54ac6da360a79b629e819330b39de40c8b0db57453cb58b54aca905d9526c9c6878554a909b3647493307b92a1522be9995d2ac0e6458bea9e29e99a8a2ba2d4459c6958a297912a1767484f95217687853c8f09f38ccf40c21e27c13e3e83e916a28a291a1c4a90a930429e5492a09b256548f26d8b942c2ec2460ce5d9362448b16e095a5e8d84892b48c9390f10f15e51c4ad7316f1dc4d9ca6181a4c509b0af14726cc52d42d4cf1b24ac7914f196c48918a510f11e0e617c9119e4acb50b514aa7823c913147286585788794732d2309f42c2d651c629361c648ca524e67862a561226c91654853ca51ca314b943531)))))
(br 128
(k 8 14 0x14a548aea4655d1711715e8188ba5622e4ed0f4f48f84c8a38eb28acc90d1d22a43942a50d4ed2d1454546194543c38d3d26e2064f52f13d4acae830d0349c3d43d5370e5152a2a2e2ba14545c959528aad211f26e0c343c938868e547d2d51c2a415ea79274348fa5e29e29e51d0d1869188faba0c343471aaabc82641f4c514a9681744794a1f4a90731568b89384b84ba2e1f4b994713b36c45ca3a5654a8a28e1e69586da2e48d5d46415612f1b5452ec518479ca1520db2a51716a52850d0310348c4f8e52561568ba4e11e24e558e32bc2568f9190f348ceb04ac6d2a6559450ab2a6ae82d44523c40ce30ab12b30ea29531c6548e54ed39)
(br 140
(k 9 17 0x1952f23146547982052b4ecae866462902625175149e88b85da763d5250b692527a514810f50a75145295203e9023a93928a2ad99052a8e4ed850a2ad62a6514f306d94e9d86d9861e69989da4a2769c89da4627297a5614761424ea3952133133514a91396153b07d12514e3ac61a7613b4f4b920428e6793b48d030cca7a25a9d9431434ac228f50ad664879023154516f2a6929ad07d4e46643653961449c9d839a3e528871d61b63e83e9563144e88f5147a9528b854cf309912d30c19eb5a4ea383a8a545c13a61a5e22ea1830a7686b4228a28a51c9f0759029d8a793b48c978a284b54f2c6a38a2a460992742ecc32c69d822d5d2762ba53a6e8685149b8baa1a15e62a460cf43462a7614aa189d9d215ea38758a2a8eb3a06075a6e9d85bd3b26e53d6d14a1374ed530a19862ba7593b4bc4ed450812ba2869593b3d43ac6189948cdb5444340fa14a14a228998da818959160a5256a295215d5150d54cf30a198627a9394f1ea6d88f8db14314f12d30c92a564084955361428a959521b6b383e915067a4a618b91633140c32055307d2e47194a14e38ca91335150316b0a717624e1b65d9863a84545d98612b22d6b54430d454353b0b928a28a4f55d12b2a4b38b392727649495853cf34f5032a62562c66195324e57497943435230ab2ba53ca184092516b15623c910913142042048f08f2a4ae94a3d55312d2e42d6ada1a1521331e62a47d63c6d8bf2a53321e658eb05f364204388a90ce5d8568cb11e48836c3995243448a761b20ce54916528938b91b6368548c110d2945d12717230c2445d88f90d22ca511e9183ac8112e2ec548479b611e919ea2c643c294f314336c3cd233154545d91)
(k 8 18 0x13e1b43149289f0c339495a4626e93872a3e12313e228af123394498911233351704eccc88aa2a1a43c4ac1d50d4945150310f4e55122a10d24aa889690222a5495d13924a8189589b9394b4e568424a2055121a39589137137674a1a2e01753d30a2a5174e48791b24a18729e4dd450ea8691560451483af26c8968454a91ca47c28a2e4930b90b95745494a36d174e569051d4f22e578929721250819172569e95520436446cbb575691694b4116529521528a82ec48a2a86a76051972172ae8ad91f23c41c8f95614a54a769c840d3d21e14a2750d2ba09b2ec4e891454548aea72a29d2025661a4a4f5693a4c1))))))))
(br 121
(br 184
(br 108
(br 138
(k 7 14 0x12f13f47c3bd311029789893d4cc276aca3e0fa2045ba324ac2851754c56427e988a9a5e27a8b8a9a3e4792b15c53c958a993945c7314f23e23e998818e223e45c9992b25c4fc5b8974c41543388b98210277839a625d8204c334d450af1391474c4aca3e1767795616e29e166a092f14e16655c538a933d310b74ac4ac504999313bd1902a4b74c51f22e8d88992b22e464f1)
(k 9 18 0x43cf5045cbb30c528e31a24fd1f22e14e71854d0f5cc45d6d3d55904fd0f22e7a93b56c27687a861662ae7289f90f19e11f2dc873448b81ccd13dd1311f4ac50c44cf722e1ee95a820b744c959e222622e969332060cd53ca391746c51d2f081a3e0bb44c539de22625c9d8cd15e9793325a1a21de7a8e514715d4bc344b754c394538b31a271a1e18b1132a64bd1f51423ce502dd1f25e478cb14e7a86695350c2947a9661862dc7a84ea1e334d145d591590ef10f3453b1454cc54ce50a9a1e968878ef10f29d2f0b74ac166a2a4614e46d030a291f3444b9551ca89aa212343c819e29e830d1f2760c31de728a399e1ca7b8b730a25eb28f10f723e1de5da8a89844c5b83999aa296505595e7284794a28a12a509e28b82264ab0a27a7896543d3911f1230ef1472e68f916a2877afa54c16e8f825ce34fc978a999e85819e4789d1564a8668cf0669667b87b8cf3443444b8a92dd4509d08b38c6194a1a230c678f7395130ef0a91de7a8b3147182294e50cd55468825d7d1524e8950951cd0f0ab9760950cd2a5572bc09b48d570778b3136ab94a67816687a9e3bc8f12f29625639869a9e1a21de6790348ca70419161849583e99a29e51453c23e3e8ba284f50cd1e4d10610f22ece507a91a2bc5286914f20ca9068a3e1ea4ed0f1ccb714f0cf08b294e52560e6254669a27ba369883dd4f11f196958879860b30b330d535742cc8f88f12e51c538c313b26287a0614e53c898d284595223d31133574ef1131392a65349e9868b854d171de22625a98896a7628ea08989335f44c55d077a7654c8ba7aca84f5171a24cd8511753c23e9d8b19862363447789d4c57525422e22e61a264ec4ed0359421e4b4919412cc54c4e99e2de54d171534bc11b4c4bb28248c979de0c345d2b3d519))
(br 140
(br 122
(k 7 15 0x898b7a2e22e50c50d212a252c57423c3996a15e539174bc45d5323c4e8ab12f21e7191b49446ca1a9e29e28e53a6211e2ac4bce313a2a68ba825f88112115e16e24213aa394d254535030ab96e458b347c54d0f15323e0bb54d4715314a5949d45c4bc2749794b62c11e5184393a2bd530bb15e719de6182ad1732c2041cc47a4215e47c879c60abafa9093a12f52c4b88f976778b79230974bcdb147031274043afa418972748140ccf)
(br 137
(k 7 13 0x1172dd0f1ee968971f4c34f4a093128657843d8728e9d8a1aae1a245ccb14f17e09d3bcc31ee0af2fc968ab9868b86199e1c66594a08b1528b865aba27c574db5942c69c9510bb4b42bd6f0af46c36c50d2d43c2bcb29ee1ee1568b90f32c28e678ef4ed250af16e43c2ae7790f30c2563bc1dcb355c2563eaca5f846ca9a76594cf1962424acf745416e18622caf4ac126879b61ee22c11e2052d54c2bcab45cc5)
(br 117
(k 7 10 0x12e55c15ea897e12b0ab3448730c478b31a24b84ac91aa25f84acf10a8a760b34ed594348d94e8f8b70951964f4b5254a795947c5f0c31964589e94a27a27a5795331429e628a9a7a2b29996e8b822a4eafa17e25ebe91f184518ad88fa86564a792b5bd4b2724c4a192d1414cc4cd1f4344b42569697ea985f94146cf7)
(br 97
(k 8 16 0x27a10343d4729627a55c4f48faa652d1712550c28e81847d531e28b851d253442a64e8a39c677a6614625c5d8d311f28638caf21e2e65ed57296978266a991b47c4aca31760ba57839822d1f0812dd5328e3bc51d0d0a323c3bce329420c9993a2d655caf94329614a9790326620662aea04eaa68f84eaae2bc51d0f4553104aa5e29c34c818a195e5f8ad96e0909032bd47166204908952bc47857a1a55c8b8811dc1031c6a395e438a98b322e5b85794e8f8a393125a34451c98a0613a5991743c54c574a991521a16a9ca3e1764555711f2a6819deb184a8999531163448d95716640ccf16e07712e0ee538b743421a3b9c62cc6892b0b315e1dc2dc9710ea9a3e147434b991f1663450f0b509d1472d4674a54342bce33bd3b)
(k 9 15 0x8f917274778998a3a0613a4ad1f0db23c1ccc554c176478ef20647d1b08f8d213927a4a8ba244564a89251b63e89792b2a4f105f92f594ba89796a16aa0897a2a0bf2948aa7213951c22ca53145d55943423633c5350d1a42ec5a456ca9a365788d8b3245950f70af51cbaa5a1a647c97869a1e15629a26ca915322cf710325a47ca308b20621a9982e94e5798a0f71734bd4123e1961f45ba9e13a8782e95e02bd1f5dcabaa61de1de274af51c4350f4cc21e868878ab4bca745421ece91f15754c0a92fda50b728e2bd950e35d47d0cf1ee43c8f9161a6434a710d0a91f42dc9590d11f2048b0a915e478d293a19e17647c7d17e2ae99a360af4ccba9c615e34c8d94e3488788682fc678f765416e8f95b69471aa643d3314e9694a98843d151533148f84e9de1665386588685ba42698970999961966d8b30d329d0f0434cb43c698bb12b2dd47036ca734d2f1470b72ecef08690632c0815d45b0692d42ec771f453c81a9e788b30693bcbe83494f4348b14716e1deab8970d30ef244ab916b5853d5b1c63bc5dd1f4cc34c1de54922928478e312116a8694e6794a1a62360ee8689091616ea98a90cb4ad1f11f3144bc8188da3e23e7888faa61c66d82ea8fa9e1c647d3309f0f6294b50952641e45287d12a53a1a6782b25a89926653d0d15236d0f0d30bb434ef2bd3b)))))
(br 84
(br 120
(k 7 14 0x4b41034954522e4ad1f2425288fab2276a788a88aa7622e8f8645652aa6290325618aa789788fa76aab525e52529a4b447d2111f564af11713b47ceb10f12553c4842ed2d22a4945042952522e2aa959211254b4af0a9a4a4b49089092d28a8ba3e5f84a887a2a6085049295e21e5f84596e658ab8af0bf15ea391731513)
(br 128
(k 7 12 0x898539234bc44cf709d92a1662552b24625a4b4cf22ea284aaaa898678af15328a8b98a19a5aa8204789d3d4b714a2bd1f12f12353c4bd4511b4ec505331450bf4ad5d0b747c16e9f9452664bc9d8cd2d2aaa2a0fa4ec99853a5e2fc254539ee0b751426d1b14e38ccf08d9531568f867a4613b46c629233dc2dc67a1644c8b4c42542aa7aa2e22e529330e31ea5388b88fa6629d150cd2d521)
(k 9 17 0x12506893f4b5130d124a3351711345425e4fcf50f528e8f87591f24a1594fc9793b3d5a90f501ed2550c1553bc7d2daa088da5abc91744c3ac77860a564943053b1171173045288b9412fd130579172666091516a29492a3e2264ac8f93b2fa38ccb06933c7112f089a2e15e46c598e33bc71038a4a50ccf335211250a2a4a4788fa562ac718bc838c9506b11f38d2509f2ac38ce53444948f44d3913311551c24aa394d47c5f892a5e2564bc48cef0a394a3dc8a9ee25c5287343c5b88a9d61de7a833d252bc9d14ebe875a46688879035cc95822d0324aa7889abe4fc25d2f0b711f3bc494bf14e53c14f33d0323e2fc33cbb48c53c5f99613a7a86d91692a7e36cb583ba9e33c7d0cd12f2264d9a219653a1ea3848c5ba1e51d3312528214f196a389299e2dc690cd24a47d2f0a3a4a7a8b192f29d150970cf17e53853a8e4ac47cb742d4505fa3e17e2ae9993b1254bc958578b747c494a383ea9e7aa2a25a17e8f85b99e8588a9ee17e25c2fd471ee0b72fc77136282958314f722c4949d91f3451354c4bc32c51c5199e27e5b8a094715e344f71de0ef5743154117e345571574bd131251254fc4fc7d0733448593347c3064fc7b84b8f69293314e9089192f13327e3bc72a8e14622cf70e553c968cf17e478cf09b4fccb0bb3d460caf51c8592f4943dc1964d8cd51c8f9a228e4cc6894d25c1ca47c7793f29e48c8b0e5574174d155c2444d8c11ea32c4bcd129d0f38c2cc5d8ab0cd2bc23e4cc53ccd2bc2765989993622a5799eab8719412fc1364cccf10b07333c8b0ef25e43ccd04889b33c87a4a216206a097e21e6892e1de1a28784b89b33c5f8a793314f56c4ed0f48ca704baae2bc7a8a792d15e67841a3e14a1534fc7a8e65f88f9330cd42d0f13b19e55c55c53a1e9196e21617e4cc394cf19a3086794a14f3344a8cf22c1264d9a227653853a2a0a553c9691f494f746d31)))
(br 76
(k 9 15 0x40d6905d564236619a62282293a126758cd51426c0ee3885d30c3dceb3941b426ce50e51a66188f9d62343e8228e55141262290d335390732547a9a22063d44bd1312f4b443440c4bd2d5e43d43bd791f42904990d3ac0ee40ce530c08aa289344c4ec2dc4533434c7d11325445c33c7d0ba116669ea6888687192b2f23e95ea08c0844d2f13d6654516a1d6628174b522e304f505aa460f54f52f23eac89d90d1330a988a8f822a5e4f4604be8da435590595454bc47c57a7e2e6958c0a7a2842d425d4513a4f4f513d2aaacb328a834c2dceb11423e608a313abc8af1790c11ccc092a2d4664f506d6252d07d069a8a228951ea2d5414043392d144699391f4311160ba1e86d0c21a407d28a1a4310da9292d0940fa30c8985219a44d7903ac7d21e608971a610f5e4cd5144f40e62bd0d3046788b9a64a88a15e504114ac845a2645d451594f50103699a50815e188fa43415e1a633d0108b95eac8fa2285641dc692bc368610e64a8619428a82e82299a2442fc692d4f1)
(br 52
(br 120
(k 7 14 0x3ba4214aa2a3e53c4851310318a2553d1250a545c23c4ec9510323e0d347d171874ed25095454979b63149f91f0af17e959652069eb5212545c5551f0af21e9e8aaa9a2560ba90a2a50ad208f9429292b29a504a291562421e89853d472ca8b89e9130bb0ee52a3e9c84a82552f1551f4af16e11356457a3e33c254a29152828b8a692d15945c8694529501)
(br 156
(k 8 13 0x14744c44c11f4f52314f51c8b24aa28a3848a8a8a855845a26226478f754c1ee2ece538c1a6a2a1e1dca68f71dcc525e2dc51cc313354c5f83c94f33caf0629151dc9289794e2dcd308b3950d075886a265293d1135b4434cd05d91e54c2d91e1f4af21a24a3948b0872d471038a4a44c669560e22541c4b538c4944942eceb19a558c28e5256b78579532942e68f8578ee3947ba1a38ca1115067a2a2fd531534945285f8cf1ca2e62fcaf434494e34c521)
(br 172
(k 8 17 0x9d04952f296c59552de23e62caa97944da92862e6a98658a725e3ac61857af20bf51d2d28686889847c898e351ca5b1611eb79551131c62769285f9eaa98718f51252fc67a8613638c678774347123e5b92525e3262c692a8e55c5754f11f2969984784949f29e4e8fa3dc47c7794b11354c7b9332ac1ee8f847d03226a990f22c25e4545cca19ee43c45547494488b98819362fcc30929ee186a39160cf45443c8b53d0d04a836a4214729e3b8f22450d27a23ca70972963dc85861a3e0c339429c9724a8788797671a625142ac168aa8478fa30c0f547d2122c3d453d1545c5553d54c254e304f8f717e2aa8b93d54c4556f13d38c9d11525ea285743ba3e23e7b94f14f4c445453c8f91629d230cd0f29791743501)
(k 9 18 0x46c81889aba12e28e3dd1b5548688995e1ca294eb0578ba27404da8a2ea1a4842bcef14540c52c818fa228ad14515434c1a6918e625c25ce307d274a50450e324a2a651c8b14b29c19e91a9e1a652a1a628a588191f30caf881aa628e40d25133206918618cf11e27c5b8f712e459ca988cd0c505f8c14b5450a70a511f1f54518a25a48c8b43490a0211f1c412eaa8f51c4274b714a8f8388bf1ac2dc9e92f14a1eaa391e226a19861531c450d554940529252bcc312534c32c699168f8aa9de5086092511625e8daba1472765092f29c23ea985b92b21e858ad834d5315353d1f06745445471a7620685a4a23eab88f90f1454bc4bcab10f38ca714f069a2a14e8791351447d5351c3941cc8108f12e2744a84b87307343c8110f1de5b88a0818e6d394a1de2949f90f5ec294cb047d5325e8d85b91e28aa38778bf2ac136678ef0971823b9022e9869888a91323611b4c456c8596544c44d214fc3bc90aae24a46d4f1311314952f11324240c2fd0b236a3a8204b8d623e558618eb23c17ca99250bf18632c5293a15e668c59163885cd531ea4f447c66861a2627e65ade5089e89e9ea8da42515170c309089729c12130d1b28a242a991611b29c61a068f85b92f2fc40c47d5314546c6d99e19e2bc5ba7e2264bc9588fa8a16f44ca7897a8a9e850d2b5051740569))))
(br 60
(br 156
(k 7 12 0x508a38a1434a511e38c21a5a91514aac8668d311324aa988789589594e7b92510f19687a4a2be5394f0af2fd471450ef17e9290f4cd0d12508698a49455d0f2bc5f41752508a19e529462267294538c2cc5d4344f8350aa1b49e8a987d674a2a2a9884c475a1a1532764784da1a1133dc4348f23e98a4a22633444ce538cb285f866a1a0cb3348f1c65a816e228869ca4687d0aa0f70e327c7788a23ccd514d1)
(k 9 21 0x1a6a289da7a0551863886188f08d9a6528cb285211820e54f44ec5ad5347c54d0b0c519ebe86189d8a146c55d534541de2a6678a72044b4be8a723ca7a8e14a5742fc47cc325c25c9b04514a3985198a15325caf38c40c47cc312f3ac40d2d22aa2a6221e11612e68a264544c52522e66825c81916262ae847c8b33c4ec40d4729c9f825ca719a97846c8aa62a7866861881a7aa286694a8b82a88b8552369e9a28082a681869a3e92889a5a25a19a92a8a2262a614a5f8e224a44c8a93a2261c4e3038a4a4545a8a54352115330465438c81a4a0a544d531631252950d1255d4aa8550c30c3294e5053a4647c47c574f74944957511f55419e2450d39417d40d252744944944ba2618a85872a1e7189a27e266494f721e21e8191f4b48aa6224222a4f45552154c16a47c97a4253498a1a22a4344352f51416e8b8bf1861349d12138c2941165aa42cea02ac822cae89289e84ba26ca88994a6188d839a2657a4211b47c899d653c6689088f92554c4949d1214b4494e327aac8a393319a49497a1a17347c3ad2d5140cd27c4e9a219a3e8ab9363ac20c2b9861961868f9a61363aca70d114e34c66a662688a2464bc5751323e242508a3a5a0d11064cc758a399a4b445515a50e333ada808355d4515e22851d532b6564aba06ca8a9896933514551730cb5f4a38a99c627e8d851d3343419ab98bba06a28a2a5a92824a4d8a709b22c4957309311e22d4f434a98a11c614b4352d31411b55c9310d25a2ae8989307743d4b09d28455c344a125c574a9a3e10f4344348fa8e2468d88faa6819ca988a291f246294344858a2a0648c89a5a25a25e33447d3308b295450f725e17344d4525a98a1a2262d4ac8435592952140579))
(k 8 13 0x11e528c2508294a12b24a84ac8f8ee5bca982bca1434294bf1f41f4e30da23e1eea99030578aa2ec28c6107d3344891e1de4942bd1f08d2fc7b8a72ac4bc4bd4f14f3dcb984a99e25a34c57a1e266176a397e0f73148aa568681f49118a24a3685da8a394e34c48f14628433c5193e1dc2848d07315e2d4a50a716e3086d0c516a4885783b8914342851706d36c294b31041142263e98a4945a8610910c51dc5d11f2262fc1f50d294484a10a28ee1465991abc9e210e1c63ac951861ca50819d451f4514d30878f7284cd1130fa518668a12d4d1)))))))
(br 160
(br 119
(br 108
(k 8 16 0x1533453f49525296555470a348caba262469e859a6e22638c2dca3a4a4dd312661133d4a69374ac2c630458ccf44c15c899662bd2702e8d60cd1748f0cd2cc2a47d1551794942dce517d1264a9234c51b058ca3a4a5d844d2507d3d4b715e0951029e9668b81f45d08a254ae85488227a2ec5789b16346d311312ad150cf1252621d44a9361792a49291512a14649c8d90e8982044a97634c204ae88b33c9889395d12e45c5d9661765f42e9524884a95e0b319e17533c7d20425c4a9c62bc5d85b88f57445cab3d519)
(k 9 16 0xa395122a49d2322e46c9e92b1131594548d8af13d2f29393755c5a4549594ec4f486857a9e4ec93a061325e4449ea15221a8193b0951ca0fa668a956446c434af0a90b52725541c634952578aa8a90692549344c1a46689ea4e818898459c67aaf215930c5d8554af334728552bc668c116a1c628e3b8cf27a4584790d08b33c970f507199a928e50ab455691a421a22a6695e22aab8b52062b69d9523884d91b3345bd3b24e26e5450349423c44d0d45422c950e326e19a40c6793d22cf50af1163d51715710d40c32a66a760551ac1557d3d423c1d50d2bcb502e8552bc818655272d42065a8ea534ba8929ea33a30286a2a3e912908484930b19767a93b055a420bb3351b40c334929522769c8176558993d4a1854cf508b514a1aae0fa8d83ea76899a21862bc2668195725649c1dc6688b16e2bc3350346c40c55d9d17e8a838c22c950af3148aaae495132a421a48c929131a4ceab21332265493d4ec5a4f54c42cc33c5d8d32442ccc321a13111b5e5450bb30c4c5151454342cc2cd454ec5aaae2262269d92610d55c988ad91e57898830d334ec55caf24a4559d02ed2755c6188f0908fa2a424e4792a0fa8d8a7a1a5782bc8f0af4349ba7627659ae62c626c46caf0915142bd3b0cf28a2bca3a4e13133c5791e24e51451d0d30d0309524e204574518ae9332ec4b825c4098216a67a4e71824e3e9c6266478af0e32ec24e608bb22e59ade13328c9389108f12a5d8998e3176574c115ea984cc5d91e0fa718bf4dc45c24e3b88712e2bcc10af2fc5a862d2712a0ea909312ecab3d519))
(br 123
(k 9 21 0x15302454b2c692a1a988869ca10d44c44d3711338c1f4bf4844851708b10d45d0111721a1d6196938aa867a4a89a4221a25a938cd28a286899a224224a9288b44c758cd22a113484b528a3050d090a1a51449d250da21a608fa55412f2d43b94524a8689d91e32cd16246283451312125a868c50af19692af24488692d11340425a808628cd4ec770bf1223481ca759a244c668bf24c4549391725657855d0d29e4eca19371894acc12644b48b896a2624a4b4578910af4ec2d41a4c53ac2d49299a8689da2a2b249c65419d2bccb12655c96af28997504a85f8a399624d7944d551132d4565154844ac2d42bd2b46c236968c549c315230690cd1dc658af12686857a2e226aa86288a16e624434a7b5222e66a2a15e15e9d84989144c9540433c434bf1a215e32c68a4a36ca989f88a4acae84ad1b27eba85751b2a642d550cf1960914ec7717e55c4ac869471b69684b50d2fa46caf2466281c52d1d61364ed1b046a1a4892339446c1a45d8db4ec2fa8699624c1f4af455312a444c28a8988b8ab315011ca153405552862ae9b92511704999a9592d0cd4950d11311332c9d8951ca0cb49472a1a908478ab242435154e43041668a8a28bf2ecb2a2621a4884f94f16613e23cafa261175941f52b166a28ae9211d6ab8ae84d89143495a62498272b9a1a0873145fa5624e8b88993155c44c93a42578ba91529e51490859a6e2562bc4795d2424cceb17f29e515170bf15e242478ae99e8986d89595634450d1724223c23d5d49ccb46426ca78a921624ea9898a362268c849c7511354c858a293724a48d3f23668832c5992227c4d898885a4a6686595e14533457857a265b85b8af46c44d234ac42ce508f0cd2cca19190b6966594558cb44c50caf45cd9)
(br 103
(k 9 18 0x5cc8d90b15738c5cc38ccd1362dabe95916e8692308db0e5142cc57a0692816e98a362da90881a4a5655b02546284ea625796e1525f44ed0d0d95646d92e8985a51b2b24649089f9961213348ca7618746c4b93f44c46444d5308c86b62c4cd43116908e527e7a844d19236394d94dc1ad2bc2fd1b2f6ab8869310af2764c51b2269f840aa612521a6684384ea467a8af40c15e8c91b21a11b1dcdb5dc23648c7aa7e44c4c49da1a9b8578899a23144fcb313f2266d8898d15ec7289d93109b2bc2768d86944d0d2dd4f0669130d219a449194ec224f51214b42a5031193643c47188a8b9a1a16681857a32bb8598bf1ca48471aae21a9b95d25a364872ae4dc2ecd11ca2ae868ab8bf40c3909b2624341868195b23c9b89fa264b82d8898b31214dd3b13327e28cf51134b44fcd902d96650d03205591311ea2bc4c4514e30bb4dca7aae91857844d3b25c316484973d42269d90d4dc53d2d0bf40c38c86890a6e53d5736d2f09da3228c989ea2bc9699938c4e9151e246c0cb464719135748d9a204553b16cb30db10122cf50f52766884648111b344ac9b21c657aa61c61a21454b5312e689832c418ce0fa578db116a7865a6e0339965493b15e62833820c6727416ca91164dcb34fc42c46cd939450c143274f51962bd1905db5689a422324f420411e41a1646c2ec23c9e916918db53c15e5ccf113111ea782b24ea32a299613a204908f150d0349c564c084e88108150c459ea2320d67aaae4b4202bc9211134c53f12114f49c26d1b0d944c32d311213d4d10908b489945422ca8a327a8939964b44642a5311e257857a366d8e517312316f46c96a9e55ca2831aab95e15296a622666184c4af32c272b192104a95e6591b44d0d098a9e26223633291a9e29e4c51923c236a78af43417b53c8f21a4184e83d49d46432c811e2435430cb0cd50d5b40d47)
(br 139
(k 9 17 0x8183b86191eac881a8e22640cdb0c30d14dc23cab16626650cbb3d41662e644ca1b2234559059ab247847a8e6c84bc4fd130d666866859a263d4a18be49825c8c9661192cc50c24d132ec62b420cd24cd30d304e86e22da132c304758cd18a1665d82ed5350c58c6c90305da063d4cd4dc3045d8cd0bb28a938a2916434759961361123aca199669ab205d8ee7a8cd1d62cc4045bd4f17629e59880a2650d2748c9f0a783354324c9b0eb19a95830d59176898435131dc62c8689d32c24c44cbb19624a4349e8f50cb4646c8ba478629210c109b62cb6a263e9560be1dc9d0c532c46c95aaa1211dc419e21e2a186694f2261e2b693923258d0d11310d2de65886a86176a791ea38628a391924247846a1a1962ec7718b11e50c8693a2b611a4d92b0ee788789b209926c53ca92e63651b48c51c9593d09b5bc494959e20ab956c595532c152a7a361332548a9251ca86849cf11964654336caf0aca5a55ca593f22a2ec9ea5e4b49093324a2ae53c4051b48caf0bb0ab14f434494f116946caf1960e296a8e2462ae65a8a28e2021746893220655d1905595e28e69a726181e2c5851d4f434af0bb46c9b94536c44c78945236498ac9191211030950c1575334643056927e9b815ea3a32a982ed19514242b49011245744b8af07d344993d4bf09705f14f14f1dc2f8e629e4642f8d91524083b93a3e829ea98e62664084dcf521626e8089b8cb4cd8b27c196b7895a365783e97e0eb32cab8938cb0f124d891531327a88084cd214dca2890aa63c5591334e42428d9532723c4af5544649b9392366286c8a90409b23d4970758be4e875a3622c5f96608d24c32d1315b2e655cb28c31dc2252d14f2264ac8c95e8688d88c9d61362244054f14f464af0d14b49b893846545176458275193ac464af13f4dccb04dc95404578d108b2642baa3a327a88c88c9ea10268889a6e2bcd923cb7)
(br 95
(k 9 15 0x89097266ac895aee2b21215651355c12e869330eb15e53d1b216b581b5131131134c45154f55c4557736c1dc898a89d621c264f548c25c8d846c7319689832c692722a4eb0973d4b703a8fa23c5da464ac90836c9b09f48d3140c40c9588188690b4c49b32c48c8596b16e4384950310d13140d2313132c4fd452440b2aba4355727e25c7744c4c49090121644c2b68182d4db1232ec60aba133274a8975485191215a4f54dc484868448f526207d2251310b226b484a895a2624a6d84e9a24c80c538c655252ca8995e4b4a90b2a263ad1b4fc2269f90d22a9c836cf54654709715e2aea894f2620e67a8e30aba7e25caba1a57886a5a34426244c7757421a57a4227e22a909ea24a4c48694f26e818e55642bc40cf51d61d69b89f95d28a4dc7a89b9d640c98aae918758819ea2064c47a9131dc5448693129e21a9b846d3f38c90aae24a44c7589295e27a7a87a951226ab92e6d85486184957b242554af434186868f534424a15646caca1a484af1d615255d311ea9f8ac886952728594a789b24c4fcb297b2425449295e21a4852d11912e7a9b61652bd2b51d2f)
(k 9 15 0x10d0a920636c7a91e1524484fd5915236c9b0db4ac4ac0cd434e30db53c62871a56bb8ac8ac95625c899863b871871a5640c7290e071a1a6d846ce310d18a30d134fc72838d5b1ea90aae2464c43d4cd16a3146192b04e9b640c11aa7a1a4d84fd0d3463326d82ad1b4ad131572724ac4351923621a4ac8d8db4fc4c4e5066a1a4652138d4708a99611532d250e30cb51cc51132662ca5589d44d470548ab51d1b4ac48c4cca3a56bd846c89a565655313f27c3c4a187d11b1132a53122a0bb2ad1936c53c29e4a92532ca1a060b9b2a898565732061f5250e33d423d1505cd131e2669571eaaa850cc10ab1c6618cb465211ca9384ac898f10d909d3d43b88d906af85d89d32c5f1c62a62aa4c52b07d484628e52bc19c278549c627c2a43e8c52bc4ac898899315e438c1f5471663642bc91a02b98be9f84b4f144c404cb2569f895ade04585f44d3f232a2832cf113a2cc2752b27c4c49587d1e25784fc4ba26464e35fc3d46d88c91b34438cb2871a364545e50b4fc46ce5089a8e5947190b4ad4f08c99615e1965495d11654c4fc9f44c46cd10669521ea68a9e2363ac9689d10b22cb31ca4786c88d83643999a44c75aae9f844c9084da1a9f9962a69d84c53f3d40b32a60e69f8eeab89884caaa7a853d2b0d14fcd917c91a7644c8c8aea1a26649d531ca2b69084948c9b6b28cb0eb4fc4841b65da3242cf523c4948086693b4343051913b1571dc9f92714625d130a8a321a280898a167a8929193649f4dcb7))))))
(br 172
(br 108
(br 138
(k 7 11 0x23e13b47d4f0ab4c40ea1e4450c8a7e27e3e9252042ec4b92a598262998788fa9f95218547cada8a4cc9f9ea28aa189cae603b95e2cd8111e05d255914f44e49ea9e8b88f8810f508133c30d1f5142cca194f14547c8f09f14e5585588f4c410253c7d2e50307d2ba26c4b891174aa8aa8fa0fa5391724a408988929311311747d0b91548f0f52ac4c42048f29e3a8998ab2a62bc2ec8f254ef)
(br 146
(k 8 14 0x971ec1466785788b2ecef0678f63dcb3067881152779220c32447784887533c28e3a8578ba19e7b8f67281d45da5e03da5e689662ec344970d133c698af56c344a954c24ec395b06908f56c5d0bd8b330c5c8d314e979ca19a0d25d8d33bd0f041a4e43c4dc30d0f1723dc4dca7a4e0ea5d9ca10f54cbd95d0fa548878cf24e0732dc56d0f12733d530b33dc1d4978ab26e5f55d1a668a1610e12f29d2312e1731a262d770b913d2453714526e4b85c87b19625e5594e26ea9a3e09f2a629d1f49c1f42757d0911969b8458cf186a98a983b97213a938f634c4bca743d0318509b9451dc1f4b9102ae8e501f4b911427a3b902172204f50f52a42e4e56042e4408e513a4dd4f08fa8a0eeae82e95d2ac2aca913d23c23ce513d0ee3d4816440ea3345c88327c3c83a92e0ea4c81c93a186698a734517)
(k 9 18 0xef22e18545c8781235747d2e4a524e9b8528114b91dc7199112a244a50e23455d0ea045aba615031a2a2a3e30a25ea9aaa0e508f916688ea2a422e0d2458a95747294a1ca4a8a991707d14a45c72b22a282545d0fa5141165c94ac2872aaa8984eca70c302eaa27a8950c588722c5393729433ccd47d452d25cc578b72ca2e46684788104596e34c5d972528669a20c155c9f8b726614e658609762bcf545c2548f8a50b31a216650c9545caaa4e14317611e5b88b45ce501ccd1254aa82be4a877aaa8f84aa5e2e68bb2a59449ce509512739449c5d9de12e116618a995e2dd170ef3445d09191f22c49c8b986254a544c6445c85c8979332548b86990322e4fd5d6543bc5382e4a540c1025ca2ec289389b18668829c951333bc654d155457565053a465bc719530d14dc22c4a89ba768f84fca996640c8ba5e7a89786192f40c45c970b78e35ec4d8d149ce543d3d047a265549b88989b9ca2a67b853ce543cb301767a8aa96e16e61a1e33c33c8fa263dc6452754cd111311349c44cf70c32bc2a49ba1e9f8a980bb23cb364429cd116e2bd3d13d0bb3453706896e28a7ba26095644548a29a28fa2e96854c4fc77a264dc71aba2baba8a99371527a84dd03344aa819e898ef54c9b92a09f17213a67a06555230f70919362465c9a24cc618a739407d44d5d32a057986898a7394aa91f49c0e52e42e5031522543988f6649f82ec9b94a25447cf557439481852abac5868afa1ea5549b84a9de1a24dc619ca4e824e52ce532abd8a92ba0b9394a50e53d455d3f38d0f0d1068b2a819750d155425c87887aba7a8254831ea5d53f42d31)))
(br 120
(br 140
(k 8 14 0x53d3b14f1869686d33ca395e5494f17e27697899a1e16617e33d2d0a92bd5336c36c99b0a0ee6b451caf23e0af54c93a5a26615e5f85f98a47ca945c45c2868b9260b71d62ec23c750698bb1669b9168ba3e32d5d09f14724e67875a3e1b44ec8f86088f99e32d2725449c244c559448c27c27cb91532fc87a6e2862a29ba66ae80d2315372e433c8ba8a26e9e89ba4613d3ad1f02298a1b64aa4ec288b90f0b299e938a18af0a7315470af1d62a693a3e54a0624e16a28697830ccf4ec19e93a6e0d23ac9d92aba89b9472764cc54c9da3e24e4ec8191f2d59508fa4e1271a4956144b451c9693362cbc89b966276a1833c2dcd316a34a3e52856d3311f4ec47c65a4e2cc30cbea868aa420a747c19e91a8e23e9682e54712d5151721e17612e274b918a1724889b14a2d44549694b30c25d3b4bc45c5387d0eb17e4884e97212222c22c9d0a91f45394a23e33cb54dd0d)
(k 9 16 0xea22618a15e2951f40c22c5754543429e86a2a0bf26e4353910d455171a42bc9f8912ba44c28a5f8cf434a903128a057a1a8a8fa0ea9ea3e4a99e246578bf0b543c2468688688b10d40d1f51444c4f52336c24686a2a22a8b8d20ba554a90a40754341545a8bf47c4a88fa2a24e30d131a5210574c514a2d47d06d2443a88f8a525a4a82a6938eb08b2951f14d1175150d0c505fa2e53d2d22a2d5132a425a4a89684aa1aa293212a0af254991029eb220c325e5142fd1f246869852ba11f2261168190d4b428e40d1f14f434a98ba5483a86d92a1753d05d485791170979b640d3d113574a68c2a8a28a27e19e91822e29c7719ea2a6e1175152f03ba3e8a8d286857491a062cca992f081a3e938db0b31b6898938488b19764fc458669a608a578ee206a9a2e18516aa394525e25eaa8578d5a3e8ba1a9c84a812f30d750db0a72dd551d42fc8b8c327412e5388b0fa5285f8cf254690a50e5214041031a60aa4b94a30a4e8d209d2fc2ec698c54e47d0911b411f15e1b5211555509ba0617e8ba8a27e17e2cc5751747c0fa8fa4250d15123047d452ca36a069e82747709fb2a3e81149d1a41145f8668d31f54508b0fa28c17e348512742494a244244c5434b9))
(br 128
(br 134
(k 8 19 0x33c19a30cd314ea28bb2469d95727e016eae91666a8a29a29c519d69b8276758cd5155547c13f25c5155d1768fa2609b8bb47d4545c26c528cd14e30c57a5e2e62764fca78619174bd554540cd47d37089044a3e4dc294f72d41f42d4894553b1852ea1a2aa89514a4553f09b8cf1ee4585794e19e5ccc30cd4fc690c319a97a422ba0f219e4a8668cb12a45897986ba89094a0c31032bcca8d262830d2f455311211732b629ca7a5e25e898b712f2aa7b8aba6e04b3443446186194ec38358c35aca78e298526eaea3e09b9763b83baae32c578c345d39)
(k 9 16 0x4c96636c54d190a70b349c5788c9232fd030cd1ea4f44dc55d3d272a28aaa4e0c540c668999ea47d5345c14f4bcdb0db48c9387a96604ea7622ca2a7e8f86da320e61569e92707a956a985789e9ea2d48f0f54dc30c2dd192751708b14516a47827a9197e47c515174dc45c9391f15e558938cf5f42fc1a52324e4ea064a86d93f13d2769b89b9392324550309d23e4648aaa622e08a4ea8a0c319a2bd171192fa45c9ba0620645c618bf54c1141ad170fa264db1cc2bc22c4f8af17e4bd030991169f86691930a454335450b34f5172ac6d1391371169c95347c2d5134fca293d0b345444c45467a466d89192746426e4c52313905f9d63d53728a54c66a3e29e13e8f92349c2a647c8f33d030f50b526e2444b85da8a26e53c9e89112e6682ecf52548f066a6e0f54dd3d2de0f54dc2dd1f54c73059a7a1ea9b84dd191868f89c99a55a2eae891844a2e1128988983989d26e8b881a463c89b91723e1172d43343ac9396a8faca23eaa82ec7ba2e13745c5f9a6a28514bb0932d451a269c84e8b284e8e32d4790698fa1c436a8a255193440c34bc7927e49c9d86916922a13f20cf51192fca58528b72742324e9432e6ba834873555531130b515e2dc9d14e16a93afa18615b4ec3451f0cf08347cf508f9332dcbf54c44c2fc4ccaf9a22551f0cf0b549ccb5bc22eb795e4785351f2662da9c93f13944c2d48aab615e47c9505faa652cf509522a3d5312ac5d424e3ac66aaa24eba84594a8f8398eb1b627e3acb708b33c22cb197617e4e9ea0678a7224998793d57d0528752fcbe8eb24e3350315d16a29455c5f4a73d53b4dc34461865857a4e4bc49aaa1272bc4992a19e4dd3b0af055d232bc8b0a71ee6584fa765a891857a5e1169f84a92f4ccf538d21))
(br 140
(br 134
(k 8 16 0x33c53a3e19e2de6990f2dca796e14e59a2a2c63b8ba96f2f62a2c392e8f9574ec7b91717b0a896a30cca8d14ec29d4551c0698c329ca38b747cab85796f22a2948f99e9d8f748433c29e7788aa8e818a799543d3114f0c515e43c930ef29eab824c7d15e18f2bca74c42e6a7a3e2c634c87965296244c30a711534ca5853a1e2ec3b8ad91f22a55cb292e9da5e1030f732d7532a1452a247d9d2ca528529852ea2a2b2a760c5136244d312e2745d857c79294b91530b91468f89715d45c47cf716e75a6e14f4ec9888b9d6114244ba9860da1d654c9115e0b754c1d4af1e429c619462a4c50758ea25e9d94714730c2296a1915945a94a26214e2cc71a76ca8a382950f4ec54d175152d)
(br 144
(k 9 15 0x18621c3bc4ccaf51c2bc778bf55c2668f8ef25c44cf714745c1f41f47ba4a1461a449455294b90af2ae25e7791f061aea2d54d115266495471473dc50d172743bc989252b649cab13144c2bccb06591e11e999312754712753423c59834c9d3bcab85ca4e9d80973d4cf13e1869392f0c32bc9d50d7d14712516a3453b29613b2bd330cf1ee9684ed752662668a833d3b17d32c4cc9db3a9293a26651cab0f52660b333d3b23e5cade08f9573d53122e17e8f9732b6969031ee2e656d17226a385f49292f2eab996d49c1868fa762ae15b4ec7a90333c4bcbf14725e13a9395e2ae7b892a2ea185dd5127656c12eab8f728e45d8b2fa99aa62be06dade50c59a76678575750a73d432a50cf52d42d4d124aa88968b51967b85bcbb26244c5c877a7614e81a8e1ea2baca96d2ae1ea22e758b70d34ec13a678b715632d270a52e57504b8a717e7598517236a3e0a7294ba88f84b97e33cf505d8bf19e7a8971ee2948f05d81d5572fc518cf12e7a8b727416e2fd533ac40d270a52e5334dc49c534af12716a24e4d8b9099a4e1b63bc4596a57aea24e1165a85a9ee4cc9689381d5270e65a95ed28989432762764dcb512f24c15e3a8c347c2664bc538f723e5aa5aca896828c7b15e9d85a8af2e64b4a709d09d4eccb4941f49992d07d2ec4b85a9331863492a17626e48c4f1371deb6833ca34bc3bc2bd2f26e5384cccf1de12e4cd1f0af4bd573d4e3)
(br 129
(k 9 15 0xaf06d18a1062cc9893a0cb27459902678a3859a761ea98a1e09d2cc1472743b4c4ef12715b43c33c9d11727c48cbf1791667794324645834551274274eb1512e49385ca1e8f85f89ea2e2ee679571cd45067a8e2764c50f09d2ca9388b8bd95f2e69394715f0a9254bb12728e544970969172a4910a924e3449d5148f051d1f1de4954526645cab043a4643cab85acb995b21e53caba7a116a1923087a7a9684f4b9296176a2a4a8bb1621e22e2ca93a8619e2864cc9391e28e2ed0f14745d4f11725a53c3153d2ae2b6999312fc34461843c7b10f1ac5d99e2ac25c1e4cf14730c49d3122c5441cc55aee1d48b97e28e4c4d347c157544a2a3e53c21d4714f49c9d8d38af12e53ca3a6677aa62b60ee9e8244374cc575510ce09f132a88659168f80d6a98a8aba5f94721c1d65f8b325c61ca38a331e5fc4789f27653ca702ec8b47c3d42e52514a1d4bf0f51724949993e27a25ceb45c27c32d1f12e9386583b8cb1664084d9a21964e87a9822e44c45c9a61a62ec7a94512e4c4bf43c4c42ecc11a21a65c8558b92fc478b33bd37)
(br 119
(k 8 13 0x1721529884a91eb693326e51461a4e18699893a6ebc89995e2043a8af6944a9154c459aae0a9294c28b50a92bc9294567434a528494cf1863448f28a1522d64b8bb1754cc63d6f1516159d093186494b34ec0e34ec7724e0b93448f1272cc2cc931272bd730e326233c2d467a7634c2ac7185d9022745a9861865148706d12a578408a91372ec204d32941a6528a8a2a3444889d14508b34c579ad1b4b947c0bb2a52523e2a62f253c2ed5151c5785194e25c8ba661162ec1acab85f8974cd8b0812ba2a51f0a897647a6e05caba518a91534cd2f15312a186ae82ac81099aba7195313a608bb04089f30453cbf22a29ca94c4f5)
(k 9 15 0x27c13c5d8eb2fc1763b88b08b4dc5199e21e4b48f96e05d99e8f93b10f1dd2712525c4dc2e498a3e16f53d2d3dc2ca8f9250a92543acb512516a5141c63a8f21b44a99616a498878f72ae5d8a94b455d27059a5a9283b92d2545a8b2834d0f19e9d8ea0ea13a5c81d49d30c30c9516a8faa668889822d2721e1527b89396a65887ae61334dc25d2f0cf29c5b9ea14f2665b86793b16e3064ed0f4dc4bc878af25c53c7a8998e32bd47059a5a50c1525792d38c55a4e12d53c23d3728624e2bce33dd5308f25e2bc9d9130af43c938478a71ee4cca79275bc48c9391351449cab0971cc43c4b457a4e5cc48c939ee3d41669389f4ece35ecdb1272ae16653c9ea5a28e7a84b8b747c326ada6612512550c9195b32c49d571ea21e9989e82448f56d2d0a9a7a4cc30d432b68fa8a24a11e3b8ada6616e11647a7a27a48c929331cc4f4b293a24a56d4515253c2fd472969684b8bb47c56d3354c4f42a52d12d51ca589293d5144f445a3e0cb64d332ac56ca18314d313a9e8af25e494b962c1ea978b2847ceb514898af4f419653c8f0cb12d13a9e9662bd2715b29e44c7a8ada3ea98698499a25cade08f8b297634d4529414547c59a7a21c478b725a54ceb0bb19613e254bf0bf5b4539ea14534c369732ca344b94dd17)))))
(br 144
(br 92
(k 8 18 0x454d31544cc31615e8fa5e47c9b9176543e8aa9299a038a4a6686a0e63343d0530898aa3b81897e1460e613e3e99a1a40c4af0578d31545f8e2928518f222857852d95077a2e668aaaa847ccd1347288f8458cd15eca97d10d03d8ee11625cd11128f812e5bd9547d732fa1462b64b89f1a69d84f88f99e2fc8b92740d251171362063bc24a5793627c5309730c3347d03d8892bc1a49729c51a2a13e2241669d8ee45c579ca3682bd1711508b15e2289bafa2a9ea22e47c689331172bc11723e69b2a26e8180e6caa3e4ec392fa0aa5f47b4941ee5f5255d43bc494bf0fa097a4a5f8691de2285fa2e1362065f9868a82fc2fc7755c3bd3b0bb2bc4ed2739414c3888b10e20c55c8a8f20e21a4730710d2555233d49d0699121765f8538c355c2fc930a708b1863b95b4ec30cf505fa3e3d43dc69a4a8b8678c307107147ca897e29d0305fa064dc3d51f4cca5)
(br 68
(k 8 15 0x22645c998d114e3bc33c898cb17e9283452747c0cf26c810cf1ee1828ba260d316e408cf1a28f89291f2fc1b6b986d9a214333cf517e17e61d1323d5307794712d4fd1311311ead851cf50f554d1f11f3ac44c8fa4e5581b65a99e2fc4b9573944aa261969384b95316a6684fd1725e27c778a7075abe29c99a3e33cf512d1ea44ca5066a3e25c2ecef24e2fd030d15f53713b0af12522c1061ccb715e23e678bf2d436c8f12724a15322c92b063e89387d23e68a2608333ccd38c0ba2e9552064589b8ef294cd14e14a0a715f47d3b28e9295e2fc40c3482788b12a3bcaf1760973bc1164b99e2069b8348752dccd17e5a85b8753441d45b8918bb1a65785794a29c5f8fa12f2bc8193615e22c5f8399a211f276a396f0733dc4ba4a898538d13ad0d)
(br 52
(k 9 14 0x8991e47c72833c8fa8ec587285aa2623e81a6e226226495472764bc9993719a718678c30fa29c5f84b915494a393f2bc8984b9863b86792a1c65a8a59ca868898ef1255bc9292ea38bf62c2acf547ca1955045ca3a4a0ee8fae619e7a8929132fd5312528e56c9986682ec771b632cf545c7b8cf4dc20c18624e5aada0f63dd2544c44d5b26e50ce30654aba3e494af26e0cd1dcef1ee0ee30ccf0c326d0d1c424a50c50d1f2aaa982d4bf0ee1ee4d8eb19a9b8a3ade16a54c6189ba8e71823e4b9c623ec58abaa685855430d2d42c8189fa2652c3353713754c91829cc30cd1dc4da5e86af22ea11e2747d15d22c928a71031255cc2069297e1132bc6791f17e6188f9ea23e998b991f19e3d48b54c49c4d8a723e15e26c7719628e4cca98a72fc44d3708b1373bcf52ac29c618619a61a630c9193625eb98a392510314a8585792a5f844d5f2e68a8618a5a4a72a1a0cb1862bc5d8a74942bc619275d405d13a61a26728f538d31)
(k 9 15 0x2ed2502bc6691e28e3dc9b494aa89514a388921f46745547d3445f4898678cb3d42067a93b1d644d3708f9864dc40ccb0af2fc8f0ada263d49b92f38c4ec399031d68683b89293643423c4e96a2fc6749290d38c5291508189e17eab8cf0be93a54d153d4711131270a325a859c612744c44ce354c56c9d09293a47d031272269b83ac532b64bc81a1abc84d8bf0e330c27429d0312726e6584dd0d34d2510b12d15e61aaa22630ce507d2948a8a9854d0351c40c57aae25c718a70c14dcf54c41d68f85a92621d1f12e12e3b88695532c44c6591f6741f49314c274518b54b44ec30d1f21a9784b8733d428c23e5188f92e898f511714e2fceb09b34d5b09b8d31d47a8a99272d41f4988c19573d49d09b435033447902e8cb44c4092705787d09321a3886792d1759525449c1f4204b544c44d0d61421a9889b09b49c75aea2261965a9315541f43bc678e266814caf25e5792d276278278e349c11e2ea2619e40c51caf25a4d893843a264b4390688da3343e86792d1747b12710315e4dd3129d2512d0e22625f94a27e344818b68bf09e23eab8819de388a9913254304658b720444c5391f1e42043b8d113323e2665585f8db0cb295371c5173d413a45c7112a2041c47d0a993a1f531454a9))))
(br 152
(br 52
(k 8 13 0x898a3a2a454579de47cae847c47d0f29e77b325c8db0859724bc4944589d5dc2e49708aa5eab848d0f0b94bc3954709995651d1f0e549d9940c40d3f0998c6a9e5cc152caa4a8a88191f42c28e47d2544c15e33c5ba2a44c7298621620629e4fa3e3dc8b54c48c8f843c778c197e245034940da4a95d2722ad3f11354c928878bf10f24a4fa065483c9a62ba608fa21e1233bd1f10342c42c608cb3d48b0d32161026090f0f52a4a74dc1de25e72a4a4fc15e728bb12e22cc304cd8f186394539253bc28e4594b30ce50e52a44f8929b64fd7b43c29e54a167186555d12309732a5799e4a8b90af294a713f13f4b451d0f30c2a434c4d94e13625e43d7330c5cc6998d53d1509b12f26e3bcd327e1527b87b9d620648caf3144bc51d0f39428e4dd230e543c858ae94f3dc8b13b2061eeba8af048a9640c57a5a09d15ebaa2a57452c52c81a5a25cba9152ba3c84545d09699eca95d2a443d394950d)
(k 9 18 0x47c47d0305750b49c42ca92a62a64dc5cb4aae9951035d51f14d09f9c63bd5d44cc517332a20657433c755d461a1a21a68830c66877861a061a2a98cb204578f223e09140d371c62ad5d02bd3b12e334790af40c2bd7532a86847d532ea57432c5785790329d7d0af65465440ca9afa0f73150d244a949423e778db27e11331477952aa848d3725e1160f755cd119e24a578c344c1e429cc11861a25ca1e21a4944dd0f40ce509524a3948684a82555d116899751ca1960a532d0d10d2bca989992f2b681a4a54881a4609295d2ea528952a42a55547c1f423e32c7d29408a408714942908115149434ca527232a103495391f415e818a5139434ca8e20ae97d1b52507a1343e85f95d15491081272aa97214b4bc23e9297540c3bc9788f89791f1143a97d10d51d031031de2bca548c4347b9ca5544342955d0cb0cb63c7295d25e2664350349426e9f8e35550f15d09d9a2728578a9a3e32d250c35f454c9faaa898f2ce843c125036642bc1d5251a62ec5189112a8688683aa26254e50e5344206938818d12a68f86887ba4a89872852a7e17e4949fa6e27e4aa1e19e11672819e4a94eca925125116528d118a869520bf54c3947b93727e898a9a3e27e15b38ce543c4dc4dcc515349472a0605b98aa784dc5349414ca707b98aad887a060a953c53829caf40ccf09286d26c4e87d2ea3acd1434794b48a88582fc5b8fa29d1f11f1c40faa989987d2751507d07d4fc19d5d1ca0ae2ba9993f4dc4a81c95722a4ea1e10327e8584590b15e55d5311f19e918394548ef38c60cd11034dc4bc81aba878408519470c355d5314e575151e4f5))
(k 9 16 0x11f0bb15e17e81953494114b2b322aa3153f081afa5988a84dc6d166295252260d34945286444526e628b297e8b93f6145b424e62881a4629aa28be933455850af664ef13b062a7a4dc929651730929a6a785ba7a1765fa3e8b8244eb1a69f8ce8c530a7781234946d2ec17e5d94a04514a3e9a612324a47cd33143bca340d5d022917053c710f222a3e494c503c814d253344529a2fc7d14704b16e2283dd7d4946d1571462eca543411315745c8198a2fc45cd31e4534529123024c8518af1132646d3943d422419a44a7a818969322e439428a61a5a23e7a8ca9728785153d48c1568f94508faa63165d8e54b4224728ae9ea25aa29654bd13065a1e14530d0304ca3e8983a9ea0ab11e7a87aa3e13e40ccd28a44853a1e48caf94f26e32a8f8cf40c24681aca13a7a9729281d51f0619371728f9034941e4668449ca1a612e23c9d1763351f24aa28132728ba1f44e94516a96a1a1471862e43354516a8f85c85c9a60f761c4dd2f14d1a6595451252accd05c94e4f447c9f3ad170ab17293827c54a4a1650fa5485492aa285f9453ac22c4984a9527287792526e594a304f91f12616e51b1607d4b4832d513061aaa2263b8b92ca334595450b92264353b05ca4a0eaad95512a5151f066a3e5a826d1314533426d5b12a30ccb43c0a32acc30c354c9b90d1434ec17e5151f22e434eb0e514617e9297281a72688c1)))))))
(br 178
(br 128
(k 9 16 0x22d0d26e9e9a21b445a1a1b468b52664790334d15a48911b26418abc9520751ea9e80d28b8eab48a95744f4ccaaa050c451e468a2e2d2cc8b4a362760678bf5cc51d3747c30c1e4a54bd79435450cc8c56043324c8528f22288988189191b1b662af211b23e4594a14f1f5890450a518a14f2951f22d691272d4a90bb23e2f21e4b52d268851c628146a3923264750a329411652952bc9894352d02a4a720657449c50ca9256256aea2eb4897b128a86183ad0348c11a4dd3f1e25145145152f40c5152b47c4fc818e326e54c95a4e05aaa62fcd112d0f74ac9f11f5742a43155d0ab1525a83c4b71c62bc6591616a68a7e145344459b68987893705b8bf2954512b57413e4587896f152578bf0ab3dd131450f73344787534451c4acb730c15eb993d2aa50c7892b49d174e422c8b84b495b3245c7d0d4a724c845ccb0eb24e8f85151722649c7705b91722c49c9f3d445c48c9f1b412c11e93a465f449a0628a26e759b6ae848823ca507109f1e4b51141e2348a5314122628dac28228578d229d2b1226286d14f08f33ca511b15640c5d8cf1f427c18a45a9ea98a28a2aa619e9c9320da13e3eaba14740c14a9caa65a8478bf19e29c2945b8f515ea3853a5e1d67b9b611624e24e9c91e16e3985b9e28b9520c89994b4498fa0a9132a28790a91f41f4e311e2287534519)
(br 140
(br 104
(k 7 16 0x1d615638c932064ec4b49ca4e3e851c49b5248c7917636423ca90a21912744382fc9d5446109d264246438879471ac4982744b90e2a275a3e12e20c4989b4346d0b710319c3988190f1a649c758b9976d4867a7216e5cca902fd2b6449c84217628e4e8d95447d514450c30d91f40fa4789d49c1f513038c7d13a6c8823ac751270792b49d86d12340d25)
(br 134
(k 8 13 0x25616e9b92f1914ec5e54f0b90cf10351d330f74ac9b89988da9e29cab853a8e2e650d0f0a54dd3b04ba3e2bc40c8f97e2667b9d60772668f90f30d510a38479173ac30d3b15153c75075aa64bc096c8a763326254f2952d05d8910fa17e17ec893a1332dc7b93729e3228b9a61226297225613a34c4dc678c213a7ba661ee43c6791f22c33d4f0919a6538cb17623c788a915d2459134225d1729429c2dca5a6e116544f71893228b89197e75816e8f91614a8b94730d45)
(k 9 16 0x2060b54b49993d24a4e5531914ac40ca191f1334ac36cb510323e4ad5324aa8849d0313a788628a513a113294f11393ac7aa2e1d625e4f84fa9e16e9d86293924a93822d1f5141691d5ad0c56643e85da8a0cb22d390b935a92a2e0fa1d41135447d4941f5450eb27644ca298a276a18a19e26d89c8eb0af1d662850ccf4ec1f54f1272e43ac9da2a0f11d51712729e9294540c6d09f11f1d627c4bd1311f3d55109f29e4bc47cb5a9a1452267b92f48d910d912612614a4791628a8f8515992d21b4c108fa7a11652a7a14aa193362cb785b93d54c22c8f1433c44cc27ac1a46a2b228b88f85453713743c54d1f13326e4e51729443c9309f1452fc27a758f517228a5fa3e33d230f528aa386784591e93a0620608f24d1308d9d6a7846c9593328ea885fa5e45cf51171d678824ceb0f12947aa8a19e2ac644c5236939b6ae88b9152f228a3acc51793d449c28aa3a064bc36c7a8c516aa985156b26695855cc52da11b40cb553417e4dca515629a478b514d31408b2947315627462a8a8b81aceb2261b6332cfa8a0ba6c836d7926614a8b8b51731f48f12b14a7186288b0fa2d4ab4e5a1047d454ac2a6958b518a9689395325eae8a78a28959c6ae895a360af12e3dcdb54d4d0a6a4e2768d827d2713229c54d33276a2854d2749503035a8a0ba0c2528b51cc23c5f85ba8aa982e88b2ac23d2545d911452a628a295171451172952d093a2e928758695745140ee678bf2945a92508f4ed033c4a9)))
(k 9 18 0x18610f23e348cd574751131b630a81849ca52264bca911f4ec27e5b94311319aae8db0bf2a5174941768b953554a6897a8a09d9b692a2a12d22a2d44c84fd0d494a2b1229e47c17e27c698af4fd1510d49451c50d2540cb90d48cd1ca22417e4e84dcb7095a8e5f8cf1eed4972a287510d13f25ec49130b93d5251454b4d107a91354c5c8a992b4b48aad215d12f34444c97a5692887a06226729b2a881d50324a2a57914715d4dc2fd2b0a734c5d9721967589f0b92fc1f45c8873445785c9868f93b0788af11f29d3d26e4ad2724a0e55b42845f8c54f40da72aaa256a1830ce508b0daa281b53d362aea3e3026c816e2ed272e52509f0ae8459ca5ca8a14e75a6e11e4dc5b4ab14730c2ad271720d34f41f56d286a2866927494d10c50c2a3e5cc770a72244dcbf0af50c57493a4a78a2e14509ea8a4fccd3440da45d2727e574f10d14ed0f14506d3c41b29588b8da47c4790f22c45c494b912b18545c4527c2dc5f98516a6d824a4bcdb23e17e8b9e20bf45c628a52e427d2b57409322cc522e2ec5a8bf19e15e619ca07145ca909591760451c2d4e35b427c9b99a0cd38c38d810b71cd5311717e558928cf17e5c8978cf2862fc3951f51450c558731426d9a28982769f9174946d9450b944c0da5c92f23e3dd2b45539)))
(br 140
(br 90
(k 8 17 0x11f4ec9793d24e23e435790cf4e4c488faa221e33d5d1270b724e8f8759262ea614af1f444c95868a7649c44c93a422a42bc9d922ca850c8914723c388618fa2a87593b0cb10333c40c9f24440c4ec8f30c20649da92bc2763e8938f12bc4889d8eb24e81845ceb16e2bc2bc48a4e8fb2a0c33bc7b83a91f0f12068695eb68622944ac2728b9271de8f89e93724e818a927622e2048f8a968438c678af50c4ecb1a1a32a17547cc305b9121f4a513b5b45bc71a4e44d211172562768688131421a5787199e32cf11a419e8191724204fa3e759131c630c4ac8d9531c647cb70c323c36c8199eca867a760e649c5295e53c1b649ca392a1b65484391f28e8189394f45c914b422c2dc619de12e16e4088f916958af13e23e51c57a0611e2dc9388d877af23092a2a42dc778af36c13e7189526e23e49c4b9432044790333cf5)
(br 139
(k 8 17 0x8112d3dc9187596e49c49caf0f70eb47c18851c5f1161868f88a31208a2a93a186878b787d2dd4513d2ea49cbb12e2cc3122a93a12e399435142265d8d318632c599561d62dc5d92715e102514c323c166ab8ada5a15e6c861a3ea982dceb4dc30c75a1a4a82a91f1b25c857823c4f8f715e65b1650c8685147592d32d1f1661964b4b497616e5c85788f92d5a45990127a434c305a49511f6454524e2e65154f15b166789b25285489f0b930a0814b44f88f644f70c12dc2a4af14f0f71a69684596e1d68f89f2062bd9931447c6d8a387332c51c2dc7d286608a38cb23e4085b86c90251cc30d92e4f5)
(br 97
(k 7 14 0x10f0ee21c48481a8e1c6242a3a4e09528e434af054caf22c24e40caf2545994a21c21c8147d3112a44ca19271a25ec59893852a3e81832d2128a3d444c93af63145989893b24e8190210e25cbb88fa4ea983387714325d0d33c21c3392715723e4ed4515f51c2ec19c9d2941742746925423c458a315e7a9de2264ec3bc57aae15e1212ed5712e49d1f0cb1de4354711f1533bc4c50d43cb7)
(k 9 18 0x1061ee2d9371b24ec8786c8f50b65b823c789534b449cf536c10e4a8b30939025b8a913e9581d49d8f533c878a395e8185149d1752544c4811727783045da8a6241d4a299e2f252a1a1820ee6283b84a89310e60aae0c10aaa2814634c9f4acc512a2951f0ab93e3bc6788728e21e93a0620633c33ca91a453c8f8558a33bc9785453724e6d90f02ed375442ec6710611e3c99e7a8598f50f75149382dc8f1c61de5ca621a62dc23e5b9660a8867294b927d2b1453c4d95741768f88f9ee126169514b68c7923152baa3e51d2b1570cf2a68f93d28e4dc20457d1f49c4ed0f40c49c5b847a8e2a67b9b62064ec33d570b747d0d0409b22c6a39de19e1823ad2316e51d1f0779a649867a063e8cb0b713127c43891075a4651d1f0f723e3b85b92621e49ca3a06628478cf2545282ec6596328a49c75a3e20662834c5ba560be498cb0cb484f71211e2a38d20a3a0628e958ef2944c451c47ca394aa29726c88791f28e16e91877a6e0ef23e6089f1969585d8cf1226d9eaae832d1f1ea2424344a8f533c24e4f88d95312740ccf0f7206439222dc2a440c91095484af09f0339272dc49cf747c3146595e9586585da1a36d0f11b24e2dc2ec256409b212a60847d912f2544f55b4ef19115d2046458515d15625cbb11f1de12e7194f10d4dc40cf50b61722748333c3bc2dcf519143cc104aa1a2949b8f51c61eea2996242254af12716e21a678f715e62aae1de51c3bc95a6e21a3bd0f34d6b22c3642a49882dc7b88b4b5131d6ca86cada0f220440c7b8ef20c2dc7b92712d44c3dceb25413e758b916eaf8548d90730ce2ec5485496e1ee2ec2e45d8766c84f88734c451f434c49c951d66da8a13116e4d8eb5d41e45d4d91d4d1))))
(br 156
(k 9 16 0x145574d11550c34bc8f8a548447ca2a56055a3e2d4a793e28e19e8f91e3bc33c30cef1e29387791f2bc2ac2acb51e290a060a3a664ad2112b19e3bc33d474bc9b89596e18a514578aa880a8e2dcc30af3ac24ca388d0bb514528b996e554b91834dd1f09595f4cc18a958909960c52e51f5744acae9a251cf74342e44a8a921a29e13e39457a3e185334256b598a7b91628e55c3154f3bc67853c8b18414a24eb595e2d6678779451caa3849caf17628ca596e618658cf0a93dc692dc8b1d62441f49d9466285b98611608b315311864a8ab94f26e51c9785da3e3bc93a8a14730ce55741de2bc9f85799e2e68fa424dcb50959ee2da2c63dd452624a8438cf1862ac2ec519de0ba4f8b93941e47508319e5a87794536cd144c14a5c8f1051966262818ae85198a2bcef1141034c54f2a426e3bd3115e38c9509524e44c53d311230b94c49b8295310a52e51f5744c46295328a549162063bcc309791f5743154f14730d0d0629de4c440cc28d31143bca913136c2bc9511f43461a6621a5aa1e15608f5bc68a264ac23ea79132e42955311f29ea28a3a1a0b915f23c9b9762ac6d8c314f077334558c334cef14543c2cc528284cd34c2949b9552265d8a28b31721a67588f9332ec89926101294cb11f2025549b875a5649d2327c29e47c8991e4ac394334b52ac2ad011213c462830d0129e8683bcc524228e729725789995525647c4dc78a0220247889a1a61c4ac9513730a23e95a8a26e5bc728950e654d3d2dd17)
(br 144
(k 8 17 0x5288b8e311b3bc23c8b85a942345130af07b9a289a1a0d162c44d0d4ac8f9122ea0894ac23c50a2619a8f90d2d47282a489294434228b512745c8d91243443587186575891a444c4aaaad4833c4344584ba36528d16a4aaa620b6b52ca8d4b0a19a5a821ac491f2d69d8c4a2631293912302aab922b65b444d176640d14349eb12554989991e445c6886118609393d25e6049999aaa95d1556645ecc31541cc8b8d31863e8698c3143394350c3069394c288a0b71eed491713b33ca52e45b427cb90658d147c938689deb5828e3490133c959550694bc5b8899de0d22dd1f0aa8a55ec5c8f20d215e4a8a532cc32ba054d6d334758d147ca389f84fda95551315516d44c97a020d2186478b915646d3d45d69)
(br 120
(k 5 9 0xa78d2618b52f22f2869011522a2a291701f5792a52d)
(br 128
(k 8 18 0xc325a098aba294628cd1372ba7b8a299e40d3110d2ba21aa2a3e4b48b08faba7a8514a7a1a23e81a66bc8c322e0d35e47a87519a688262ae93f05753122d4f08698a999851ea10d46c818a7a3e4bc998f55157918645c3acd16a47909514ac488f881a3612a868628f512d2064354f5e447c4fca52aa3d58912d1572dc46c435793dc4b440d3147d3310d10311b434cf0cf4fc434af095a6229ea985ba8a2f23150d47c2942950d12b25444d2d3dc8b0f512a68862a2e54823e6792a16e22e4a86899e9e87a8a50fa54853d8943489)
(k 9 19 0xb4846c47cb73d43e87aa7616a66912394a285e43e9122d52d01a625c4ea8a61445434b90a992b4b49187a89e9a22a6a2a360e52669e95d43cd904789d40c19e45a360c522ca994514a2a67a88f9ca11634c67a36ae84dd03116116ab8a7ae61163dc678af32d0d15d0ae94f11440c0ee608cf5749b19a3d54518a3e88d9862e63943951f0ea0ea508f525a1a633c4ba0668846c57a56216a9867a0615b46cef1452f687852a1a11f3bc46c8596e24e55c8f99e23e254f70cb23e3d49f57455cae8778a295d43d790aba1ea7851a4e2ae779c63d4b994f0af54c53cb9a0611b5ad2b47c4ac6649daba1968688695d5e4f716b09129e8785154f4342bd1351c2dc8692b206859160fa19e25e4a8ef2064d84f9d633447c48d1b3d4d1053c7baba8d83dd1b4ac15e33c4b93746c5bb3249c47c578679031ee2dc57b52918ae8cc8af3bc7290343c32c2bc65957256d4a1a1562dc4b4cf21e858ae88793740c40cef07aa068f9531572a63bd1b11b1ea47cd11032ae2bd0d12d42d794cca906994a1021de434a530c47cd12aa09d91f294c31a22bce508f893114604d10aba1a529750931422bcc505bae62bc688758931a2ab8c7a3e294619cabc8778c512b145574314ef05539468a3e2bd992e453c4acf719e1a212d2dd2b47c0e6958a91ca12a778678549de3942dd2b53c4ac999ee1533dc1dc54cad92b1a65b8cf53cd146c0bea9e77a360b599eb994747d030ef07d0e667867a363dc5b8af48c22c26e9994f07d574ef17d40c15e7190330d0f36531))))))))))
(br 109
(br 154
(br 116
(k 9 18 0x12e2bc29428e9395e45c32ca71244f41dc493bc5048b97e2c64eca2ae22ae09215e4b8a74bc4dd450eb28a5f93b1130923ac9da0ea88778491962be5f89ea769882491315124412a2495e6788b8cf13729e2fc0da8999e3bc44c4b84695922a48a2e5788b88b8ef34c6085799e9d85cc772bc9595914e8b8b71592fc4ec518bb3bc8398618224467833c7d186284bb5143bc3bcaf28e29e8b90717e40ceb0d314640c244af12e2ec6794a0338d2234af14a29c4e48b0609de418579761592bc5292e14a1449f08b91b2bc5d99e24a1a22e176778658b329c9787299e1a625caf0eb2fc4ec1769391b11b33c8094a19e4ac779272bc2bc539d609110133c7d0b722c22caf44c1f45283953d564a0857a028ba6e2024ec8d9070af2266794554c45c4dc2bd1744c45ceb0bf0eb2ed4f0ef514938808b9a66544ab90353427c55cef17e2881dc489de1de4f8aca6e49c8b8a794e22e2a2778d31514dcaf4ec2ec9c92714a67a1a2b829e25d132662269199e46c33d5704f89344c3b88689725653c8d95e12e59833d1b2065fa5e12e25e6193b13e2fc4b4cf41c0c241c15e808a510615e8986192e3b94f12215e5fa1a21a67a2e12b2bc488ad16641c5d8578771422b42bcbb0af4ec6596e0bb41c4ecaf27c2ca898a2a76122968cb33c60ca28cf2fd371cc2ec1dccf17e11714e5288b8aaa163bc8aab24889d88ba564bc4950310349c4dd151631271229ba365788185649149d4510b0bf46c5b895a5e49c20d173ac59c9783b9733bc20d2b01dd2b3bc53a2e25622a778999590931162bd0145c939032165f98678833d1b2462362762ecef13b4ac2668b9962fcaf0bf1dea290703b8b39a625c8b84498232caf02252f2bd3f0b522e2b45da6e1031cc4f87d41c16c34c9987d1dc1f44b4952bc2bc910890ee6599e13b2442ecaf3bd13081a4641c8a91b22625c4ecef09ba26579173acab)
(br 156
(k 8 17 0x53c30d2b286454234eb5145788b9072f22844586584c83bab267ace0ee2ac29e3999e22c5fa8a89883861a1e0e68988999ea9844d1709909943c678d312222c5fa268bae61a62954529e0cb14e578bf51c7589580ee8bae628cb717e256879868688682dca388b2bd130bb30ce30af17344c838a78c0aaa50c668a3a4aa98929551860e616e284af24e8985e507334e3125295210459c609699e0cf1549f27e898a297e3dc7302a883a8a3dc735649388692d3ac28e8990124e4ac15689aa60aa21e44959113284e32860755650d2bc51429cab15e13e22427c448ea2ac5183c9262842f23a8452642bc7143444c49cef1ee0773dd070af43c539c6669a208b9274cd2b14712715e87a4a0a719e2fd4750c2e292a42286818448879c6142494615a951c2844ecd31129989292b5450d08197e1632442fca7ab2578578cf4eca28488a714330c29c8b146528eb404f1)
(br 84
(br 120
(k 7 11 0x3e86b2760fa92835a7a0af32d2b13b1ea1ea6585213b33cb30a7082aa82fceb0952bc6749294a0fa908909ea44833c87a7651475832d2b24a9389e92721eac845c7d0b72ecf564415e19ea78fa13d2bc8b8d21d6489450bf3d41f42cccf29501)
(k 9 17 0x9f08393e4b4d10d11c60fa2241c63e9a245d130ab0d145ccb2bc13e6584dcd12bcb705d84e90627c1f4730d28984ea4e244528579d61a2a297e0339962bd1333c13a1d6a397e0bf46c7196e14a7b8a709d0cd0d2718348890f27a8418d11cc3e81964e8fa5593e0af1c441ca5049ce3274274b71f4418b3055c458e20e2419152744687b1125f976908ab87a96e13a5350f0d11c65784194e2fc0b71ee5282fc6744c4899625e43c93893a8e1967b8a38a71762448da6e33a8a95e28e25c2bd3709bb06454bf0bf29d0306594e2bc51cbf16e7a8c609e91649ccb17615e3d4d104e95e122398859ea26e8197e0e2244344831032fc9f04acb73d4ab8af3dc5106894f3dc1668d93743c71a7624e4541a28a871a4e5f85f92f4f425e898bf206a38971ee5586681ec9d2bc0fa658e20bf1f49110f10f32c9d822ce30af29d030818af2344ba2627a4889a26e1224f51b20651c7b881a1621e2c621e8d99628e81a26c099e98838c1f54544c758388598e625445c7d3d453c9991729415545c9992b1ac32d431662461568b8fa29e44d0f13d29e50ccf60451419ea28b894a898819d6a0853867a2643c3d55d10f53c26e8991698845c1f4344f54ac45c839570faa08a2a9e22e38c7aa7ac5889844ccb5145ba2645c919ea0fa578879235f43ac19eb8a2655889899a8aa0ace07d19ec58d10af276b38a097e9b83e93d29e9087a8878bf4ac9e9372cc22c4f8578ab32c38ccf1212fc38ca74c5a90eb1173d42647aaa616654d3b0cf44c12a348578a719e3e84594a3d4e312b12b20e3e859a7a22641d672ac2a62754f11312353c8b1412ac53a62c482ad070af1ea1a45287d1569089ba1629e8794504597e1f4234d10f52dc11a3e89112e678a28cf06795e3e8f51224c82829794d2bc20667a0e1664b8bf2ad135e501))
(br 76
(k 9 17 0x20e2fc89095912254af0bf24c24c5787d5943ad571572062bc66b222f24352d14509d2f23e8a2849334ac82747d04e84960422a4e8fa57843d5909213a3e98607344c4549d12ea283e8af2b2758115452aa2b286857af2284cd5444ac1248313e7a9a21ca49412a7a8710fa5441f48a83ea823d49d151092669a20710ea1f4a1955345595a440c968af07d30c17333d13039a264ad4527a5541f54f5c41f4515713ac5c44e8493d4488618eb13a1862cc4e9431042bc758c31c62747d089956514399220911042e84917e7ab0210309d42c8b9ea1ea578a9a76107454eb07353c13f54cae9562c654cb7afa89825d1318143ce30454c11f475a1ac48878619171573d49d0c315e8a89b95638c45c8aa1a0ab9eab989790d20e43cc32062ce50d5d48c45d4525c41cab21e2de578bf0772dc2ac4fcaf33c41c978cf54c34c7a89f95e40d3709d18222c4b90338c5148aa1a89ab218612e28a0c11dc67a06868999c60fa4e8978e6898a790f0c11a61a61e4cf122395134b412e5f8733d40f51cd2d0c309e5781cd0752cae8a110740d235e50111b1121ea225251251eaa78aa8348cd29eb8a1a2163d48796f22a2bc3d4894ac0ea254af0cf1f42bd3b0752444bceb0cf3d501059d6319a4aca294f1eab88809a6508618cd14211b335250a1515510692020af0a31f4a12026181f4892027586791b17e7a814901244225276644dcaa90b27a19e42c5f9ea21697903081a16938c8822e578ea448f546c0d28d8f54948a8224cd08919a578b343c49c3d50b21e1ea66942b4843d371ea10f09159c6b1669e84f99114f43d0d28612f43c8baaa22e21e2fc1dd1730c2fceb09511a2745f87d3d501564f1)
(br 68
(k 9 17 0x670f51dc3028995e554d10af051d7957d1b15f4dc15e689560af2acf511b1675151704a95e678d619e38c19a688cf46d430499820bc9252ecc12ac22e2a92233c2ac9f1f456424c579031225a89514a868ce87d0f505555446c578578ab2bc5544c9d846cf53ac6b11305d3d4a11790ea669590fa0aa11b4acf50f53ad453443122f2579a213b344cd075564488a54355101d4f515eaa89b8bf2b42fc8397620e1552f2aa9791ea22ecca8e3a855517394545594dc570bb14629c4f89b90727633d530ec2f25544f85399a28e528e50a51cc5e4a14dc4905d9420e68983584dd1327c1ace52bc7581ead499d4dc4dd7924a3e9561421692853b05d8579a22dc539427a8eb0a116e33d1313705ba7e8392f1132766785d897156778bf1ac5a45d8aa8f51d6cc8fa8d85d840c7529a2866799a15ea78aca7609ba06554af1f415e3bc678d613e3e93b07b16e50a2612725e578669de24a50ccf0fa2dc539ea71a422a60e6508509c61420f5124d122e29d670735541ea718899563e8538a78518a71132bd371f425ca9aaa226116399531242bc3e9560a315e33c608fa0fab39c615e454878558cb45c59d331070bf0b72bd1722c45cd11ac33c19e7a9c61c6a2a86ac83a87d0d113b1a24cd8115953ca095e244564eb0cf2950d4042ce80927117202958a08a08af53d0d14124e43d5511749410d3bd4f0af4944eca7a563ac46cf554428451ca78fa4052107790f19e2bc2fc7a9431433bc67a2e2a249d251f446c5f8eb1de42c286678ef17e8b89e90b49c2bd0f22c40c28d2714a2c60ea8199a25645d450cf3d4a75a4f1)
(br 60
(k 9 17 0xaf28ec1ae6306818c60bf38c53861ade3a81d50f206a883ea2a11b43c77a760bf544f50cb17e85851d0f24e3d48d9152162266543a93b0eb13aa2897a6228a668c39450531d4f5544d10d122650ccf22e11314a1867a87d15545c9293a1d61a2899172061cc8aa6e0ad24a555511ca33ca3a3609720e49cc309f2bc18c7d1033d4e3484494b884b94543c27c4ba1a24a4187512f2a22c681817e81aa287a465449393b07b44c81ae21a493887a062ea868919036758338c4ec578939967b82fc67871a1e8189342c42cf5077455310879c61cc8a98217e33c40c1c4659071a233c9f0d117e3a93a18644c5787a8af27ce316f107544aa8f74dc4c4e54845148b94b0970af30d6f0fa0d28a88ba062761a24b9570a72de5795d13a17e81a6e24644c44c57a2e4550d10d16e13a2dccb1172fc4347a96627644d531531531f5071131134548ba8a1a615e6783595d2de33cbf145345371cc20648caf2164348789194a21e6184690319e0f64ba2671a02ac8668c31d62e64b44b49f44c5159d0ea2aa44cf50af10f1a411325c8d95e23615e879c63dd9d11b14613744c97923236b994209733a898b9a363dc9310f24e10f2bca8ae6d58858afac6394a39ea1371d4858544bf29e878b88898cd29653d0f25e71844d0f51c1c653c7518351d2708793ea6a0698846cd5a622627a9650f540c2bd2d33c3d412e8394b12f1cc9393a20e0cf51d5340c4b46585794715a818f719e9b8898b19061ee988eb0c30ad32c5f9ea25a3d4e511333d1b09f0ea2bc2bd3124e2e620e969863067a85799e71a421a22bc40c7a92e14240c89a6e14a10353caf1d62668988999e2264ba1a09e40c19e8190f2bc48cf50579168987a845a2630c9738c18c34c8389716e32c8b0a312e67822d1357432c5fa6612d51428c533442ce8790730c7340579)
(k 9 17 0x318ab07d4949e8302bd97317b40c6308e5f8af0e330c5388b1d455855855a362e871840d3d2fc8991510f42c7307d22a43c8587a9134945393e0e624c45860d0f1d46095f0bf2accb0ef0aea364ac9b87d43c8aa76988419071de16e2bc538538c325c2747184f97e4584b88b1cc750bf12f38c77ae20b7a264e9152a626e8dabe1de9d84189305d94228e9884f9c6458970cb29cab48459caa93d0fa2568586183a8bb0bf43c958d628e3e90313d2564dc25c5b8bf1d50b6a4a18578ef16e24e53887a16494a10c3454f10b71762748789717e32c0aaa6ed49e226e16e2aa2e9e22b4a1196a3846d471c442c1e2aa942b78a1aca216a08a1a2a14e12e388a115a0e24984b9069e8a38713051709d0fa3944884544f493a26b788aaa62a68582dc9d1969b83b865a1643d0d0f514e32cf712f10b30c6592324e0af43d031032ec24cc115626e49c5b88195e24e65a262269d9c69884583d47507525c49aaa08b07b2741ec7716e3e84590626e274972ec19a719530838fa116718830e63a89d8f74dc106388cb0fa5593e3952110f1275548b8b3a160c343c59d272469e89993d53c554f510f1031968588590f38d373c415e4e860855d4f2ec3c4cb22c32c87aba1961f541043c9d1f53304c52115d48c8b2fc2dc6594e25e25c43c8997e21e5b8a28e341c43d3b30c2ec2ec898c321a3b83b98215e6588693d1e2514bf0bf3951740559)))))))
(br 160
(br 139
(br 140
(k 8 15 0x19a7a84b8c15cc3d4af0f532c4a87aaca1d66286789193959d3b24a5fc5954f23c4ac479260da658b38813d42fc5985d91e1763d481ace39a8a0cb22c818bb1d62bc0a932c818f5514810cf2de4f47362c5bcb190304cd4544c668eb23c40ccb06691e0a25d9ea0ee4f4af0770a54f4488bb1454044fc5793b33c734dc19c32c57b16033926c593b3144a875857a4e3356f11315e15a66a4a0ad3165bd211227a86282cc913d5991072fe2763348f13b24c33c7b996176664f5514ab099ac62ca758cd2762caa28608cd32c1769d99e2bd0d)
(br 116
(k 7 14 0x25a4f4cf28e4345aaca5d44a8409372366285644492751c4d90b27a928579071471dc5653d55422650d8b21a42c4356f0ab4f423c49cbf46c830ef266578c32363ac2bc9724e26e7793b19c5fa5603d29419652a7614a8982bc9530c1864aaaa315011650d34f496834ca55d42ba9eaaa5682fd1b07730c40d3709d2bc4d85f8c323c08f204eb2565582fcc30af3ac2bd3b434e5)
(br 156
(k 7 12 0x398eb19a34d450931328681dd0d2bcd10b2a2621ab38578cd28a92875a0e4acab14f22651475892a069b853d6f13b44c83ace2ceab8cb0bf4ac8194f5142fc7b8af13b33c4ece51168682bd6529e5153740421a59480937256a28b29122d45789d95715e59555147494f1)
(k 9 18 0x12286832c4783ba5e4898b0488e559d450bf3c42aa3ba662ba4cc8193f0772fc57a6e25e3c45749fa6e6784ea7a808ae98211e3942aab79371c5210274928a522a5d89295a08f53ce51c423c2b41ea388ad14a478479ca908909151f4b3b522862e2898a2a9e2869e81ec40c7a92a358255630cd40c8f08f2bace8b2a8613a1b47d4dc13a5b8af1962fd2b40411e9e885a4a60ad21ea23c8d82e91b05797619c8f344404929e222a3d47d1255145349288d4342ec9b8ad11524a788a298209506b2bc50cd319a9b86d4041ea1e84907a9762e8928da28a4a8a389e847a2a5d8ce8f5404553456908a955154404af1454acaa9a220c568973d44884f4809ea4584dd3d202528c56644f433d0d2d42444f43ad8b14744c48956226555450368fa2944a8cc9a280815e4952114a5d86683d4d123452a021766084a93d245370951a286ab2448cc833c7312e28a6090624a555590939451594944a8a2889304124f519d471222b4564d49ca2b22b24885744913a514f515908188aa28689ea3145147a9cacca0213a12e2bd2b0a2a562869ba8e0e2568c11cab488087a87aa0220c56a2a1ea448b510119e2343d489254f126449c15e9297617628e92a36176a28909455545152b0ab13b46ca290608a93d28ec595611319d450bb46c19c8f11320cd10a78eb0d62cca2857a26206529769b8389ca24427622a66a6e2764e89b94f1964ed450b35bc2bd2b0af28a15ea7a3626e26e46d4f2da12b2bd3b0e522a4e89b8a544c44ca792b26e24c2253b515a914f2263358903e9132bc2ce81899996a2b328088082bc8d0af33cbb1362262d2579272fc2fd2b3c4a9))))
(br 133
(k 8 17 0x7484e93229a938394689327a983055c7726571044c3ea5e4c92b4b40ce9399631e3d408f4bc4ba064b47aae21d649c53d3f1432264349593f4b43b8938b890159c9fa061011a27aa6e28e499324acb388f10d4bd2d047a5aa398f12e4dc49981013a9293d49ca513721a23ceb16730d030489e21324e9eaaf97e07d16a2649f1a230c49827cacabe13e5484988f0ee21a5f8d12642a54d4b457c146688e512e4c9ea15f49c519968383485492b4b42a4cb04792644857c72ab27a89691b26e4342de54cf555c499327b92e40c3d4bb12260449d2d15932c56921027d593d45d921052a62819571c427a53c86b52788668a297639448af20f522c8d897404484808cd2262027a85a8bb344890808e53d49391309d3449912720613124492907226338a2aae13e0b52446726e226b899615746c81a0225a44cbb1ca54824aa284ea4e529133a4cf)
(br 145
(br 103
(k 8 15 0x54a3262a622627291505488b4c483a8a2324ec7d1192d44c9221072366588ca7640d27167040d474c4cb09894f40c22c988eeab85f8519072066596549c4c4514a90a949d2d03495243426e8d9d221a8393913946446c868e540441d034eca50a794525e4ec939762761dcd3196898224989010c6a6e8ca766687182551b226a1844c951dc4548c89b89b8cb28653d4723620271aca1e2928fa0fa2341f45291b594264aca4a3950d09b12a24a3e8ac8ee9895e08b40456423d2115d404891662fa98813a83a4244c80af20e566440cf1264244244b51460b551c5193e2e20cea39760ce56823c8b0911f501464f5)
(k 9 20 0x1ca0f53dc7714649c9f0be1ea41c8f27e7a96d1c61dc988f72264ac3ac89aa225e44d6312f08d44c658e559c3953f1372263955714749caf1271960ee2b22b8ab88b27ca3a6e28e55c989271d613a7a8c5a06978b1a361ea8397e18120ea39733bc1ca20c5713f20627e658ce22a40c8d8a31ea9383348f08f3d4f712741c1162bd4f11e4fc1ccbf12727e9689e9965b849cb706910d3acbf12740c3d4f708da4e24ea39371372365b8f72bc990f50989ee44caf19624e3d507081a4e2bc838f50f510326c5791324e9b97e5589e822c833d4568c78911ea1ea1ea51afa0671e25791a4c823caf0f558cab3bd830e30b746c19d030e32a6898b38988ab0e91dc4c8e355c3ad471ea08f2642fca191309938c671031c6232898ee11923d39089a2a22a4956514722646d5529e394a90e309944c9caae5782ca8c8a92bc2a52d04547d13a578cd25a4c88c9ea5ba5e0711c62624d8952bc599450ee081464719ea1ea959ee1c623218c868f12bc1eca91d211608f174af1e20ba8691b0f5234990f5236559deb88514771ea0ab91e44c7720611e7a8cb41c9f92706887191316f1dc9924e97893a7e25e9b85d8c4a024481c697a269c8809ee24e2e65945da5e25e7aa325787a8673bc1452ed071074042ece32664fc9384c428c669ea8c9ee0cd3d4ef27c44c25a748a2a723bc8c8969323b8254891522645cd191ca57827d3709f49ccb0718611028c93d20241cf52dd4d08a91b1de578b38a18e33dc3dc3dc572ee9b91e1153dc9f29e08f176758bd95729e8993308ca6e8d877877a367188d9ee5b8338f71ca9f87b8e31de9382ec9389ba024f8b185d91e4f58f12b2dc718ef0f516e3bcf741d3b))
(br 151
(br 103
(k 8 18 0x13f2c6b3a2a2945a85aaca0694549ca1a21a928929310773444d8912744dcb8a368985589c85b29eb996726e484e311349c26cf70264cd15e1d298a363bc93aae22606716ea28a520e5d8a31392bc44ce311349441d271ee21a8d9214b41dc34c1dca6acec391b15a23680a6e2364dc5490125d131462264dc51a9e12ea182ec338ee16cb310d2367784cd13236718a1a4e2e60a323d371de7b9074ec264908891134045bc778779462bc4cc93a264dd1912141cf5053ce343446d3d14f1794852509297e23671a621c64943d4bf59c5f47185fa1aa189392141c27c448b49015644042fc255012ac28e8091e46ca91312b42a4234448fa6887a8b285b07322a578f54044893222a5153944d03)
(br 157
(k 8 16 0x11e4e87a8eb2ac2a430cd12324b85d9c62069b861a1a2421c68691b01acbb40c484e34dc454eb155086aae2acbb0bb25c454aaa6e2ae25c25cab9862d25ed371a2808b39554e41523e81f4bb2541f4d10c4aae4e50d27d130a8afa27e7896f1c6484868774acaf07729e1121764f8e95ec9f1765791b1dc2ec8f2660d24ba2612e0ee8d96612b2cceb13f2367187589741cb70b31c69385d84ba663c4a29370772aa86825d1920e434930bb2662ace30ab1e24dc2946295546d3d3bc4844849b9a929e4789091b38c564ef2561a28383452511b5542e28da62132868b195525621a80912c488a9214e4f7)
(br 175
(k 8 16 0x778a8aca4b8f712128a435070971ee23ccd05f8b2a6e8d84f8b98b2a365d8449261154353344c4cd271633dcaf08d8998bb2bc49a262cc3b91b55444d3727a226579250694c4bf24e2267589b9ee17625c7b8c312677aae2261e24f48d9432bc44c9297e226938b394521a838869ee968898899a2484938b704f901345072322327b8404992322bc2663ba262323997e7a83ac13a7a8c31d6478a89225f8ab0bf27c4dcaf07492e0d11ac5f89b855a263b95e22a1562fd1327c17e8a84553744c8f1671675149ba0e5d8838bf24c3c43350d4cd03)
(k 9 20 0x1ee25a938ee3ac0e625c7744c3bc334f71d62d841c971de3ac728cd1ee4981a2358e309522a22a2350d09509d4549f51d131ee26e8d886a562ce07a4aa022442268691b2d47295e0bf10113e49caf25415e6885784897e30d014542b52509f2d472a061c623c4e8f11a27a84b423cb5a0627d1312b3d445490866a361a22d23e9a22a56727a28e2ec95a4a2b24950d0d12d465495896ace4f45f4d105d947654d316a4aa262067a859cd11367595e20e1312b255c454b293959caf2ba898c516693893907071a069884992d016cbb1f5030ab9762a4838e622a22a869252bc48a2615e40ceb09d3d4bf0ab89c99a3b9650e32565792d1ea7b8498519ea244ef2ac272454869032363485b95215e16ca591b23c2bc5492e2721392024354715a2dd132fc4e4ef04ba367b84b9650eb29e44c25cb9a36578719ea8c844c434f12bc8c847a363bc5f9d2086a3246cf704a92538c9c91b2bc514435193bc3d48d9032fc244344af1de2dc4b4f72a422646caf28a4345b88daae236819d22882ca8a95e8992125a46c81a8e0e32bc8191b55c46c9581f49f44c2bc771a444d3911b013ea38fa2544895e3d5134644b838ca90af4647a88ca4a7b844c3e8b52bc819451d6748245571ea7795622a12e8d849425c1ad152023b84aa7a152468912bc334689ea315130b515e40c28e5789728a13a2bd15122315130b518a758488b512e7a97e1d633419cf53bc2ae6685e4c119a5788c9ea7b932b884c4b51132365ccaf1ca31430d4507716a3143bd1b15e2729392155c4048983b9071ee4988991b2dc4341528086194a4f4a8a265d444c9596a1395cc869215547295e18846c938911864a8a512751472a06095a0e33493232226294868e52bc41c2a51b40d650af20e3a428a31513404a1a5a1a2171335193d54d))))
(k 9 17 0x26e8188c89892121a4948a875a3249d3708c8b9ad22b4aa8e54dc1ca90a9e20d1b2dd5326e28d0126e34c77074a1a579430cd14a598568e526e464e310132c07746c8692e59c2864b92121aaba064cc27a92896aca30e30e27c4b90134c1d2aea369b93909c9a6b3a2611940d2733c5548a85785988311623cb72ae2ce0d22e289a624b89884b94f11912eb39c68192733c95a7e21a20219722c4b96e9f89f91924c7a9010c54fc971c64f418a4ba9e16e5d8af88692e3b8be1552021865d8d146c2553916727e4e52d0c149416e808b3976294a90a2aa25942be8ca2a8691e1c6165465391034dc3ad2b24a24a8a8a28b3aa69393e23644c286272b3a2681881a1a122938f533d0716b16b2ac2f65449c8bb38c2bc464970aaabeab8b74cc55d3d44c2444b85549724c5b82cd571552dc9390615a1a6488ee18257822486a3212224cb50d25a42d4a907d16a2bce91375144f43b89b9632bd250e9554bb46c1192dc90aa29584f4bb0ab49cb3875aa64fc9588daa22a28693941cef10705da428682e654b5241d151250e329e9886595e3bc90a3620e4040e3196989251de54a362364949892b4344048a92522453c95a42c48869214e4f7)))))
(br 172
(br 133
(k 9 18 0x86a2e48c176a88b5151434d112510722e8983ba9e908176938c32263b86792725e869d213345c9e93724e43c679e210f1ee52c9ba6220e44d210c149c4dca597e33c53a6224e898a5a0e4f424e9890f38c41c9b9763489905289b9ee29c5b89f90f2264dccf1530a538c9b97e989522f221a9b84c85baf2899e29684dca30534e32de9893d0e951478898a6e53c3c4cd43c2dc4dc5fabe1e24dccf05294d2a52d06745d2704d93a2ba9b90d13119a689452427b99626e1e42fe9b85553748ca393f05fa4697825c5d8d267a6227a7884f4b70f12fc6792544c2624183c4bf51c4c45f91320e50c9f1312ed1522e22e13a27e9ea464cc22545404f51371e214e27e7193749c4dc9f023d2509f4c4cb12753c4b83b8ca91726c4ba6e87849d3d0c3494968a9860c751524e9714c49087492524ea28af8eb18607552c1a5374c45152743428a93886a5a484f112725a494908c194a718a28f145cbf043c43ca538c8684b92754d3110151413e2ed311e2404f51270ee20c38d4f0e350ccd33d03)
(br 145
(br 122
(k 8 18 0x23216f1c64cc33cf74649f0204aea323c89885c51954c9e952605471372ae7283dc54c519528c90322a19e8b9072ecaa8898f720e2bc728792a629c81a8e27e45d150ef4cc3bc839ee47851d2f22641c4cd312ac27689838aaa41c1c5432624e88189f17633c55428cbb4cc22ce51193dd3705f5474642dcbb1ee71a4228e4bc27cef029d474647510304c95e274478a1916a3881ac6678bb08d0479762323399e8b8bc86794322e8c9067884cd6326229e4dc9896d51cb295529a0f24c440a5a494a293d34427a14e3326891e50c3e9125344e872a6215622a3c88a93a15e8182bcd109d30c5b8cf1cc1f46799a03c96d2ba3a91e1f42bc6689d1c48b0b72ec4ec5589b87933ca34842741761565faa60f222c7719a09f3345399e908aaa2a24272853a7a3482fc4ea7a4c845d710668f21eea1867a6e2ed5d0718f21a43347117d2245289b9751f433d434842ec9546501)
(br 129
(k 8 15 0x15710d59d2f27e45c4954524e0af2e6979270834fca71332ce45c2bc5f94e4d8538539254bc87b160ee51c51c9889e98647a1e1dc2f2a395eb38a714727e0775f56733c4352718b45ccb153125121262a995e45c4ccbf15333c53811e98a1e2ae4f8a713125e5785185399a2bccf16514e93a1a24214e5287719625a4fcaf11945c9390f3c54f02ba9e3ba8e978670d111c518531471a245c8f2bc65853d1729c93827265849d3355d5f09f4c43185393d69c5746892514e5585395f4bc5749922e5fa6e13e1862b8a70a74bc8784f50114e47830d5127a2fcbb09e9865e423d2f22e19aa790f13b27d4713b28a3449092733d07)
(br 101
(k 8 15 0x13f22a1529b8f12bc2de578bf0b533d2714713949c19c0ea47a725544649121a57822a4856f23c86a028b851c9093914e9388c9212fc4fcab93314749ccf0aa85799e5bd274342bc116678b74fd0138c4ec4e52719a838a592719e518608cd14f0a94c49e8d12024e8a2854a62d385149d6641d2548cd1152758b0cea9e98ae22e29e9392ca454ae874a8a13a8bade0b524a748a315e33449c9d8b515e679012628682e2928b8aaa9889f0ee2ae6792728a2ba808aa88f16a4c539101534e3045a724548694f3c50f)
(br 87
(k 8 17 0x3889527438c548aaa721228c8a1aa629c3501a280a4244d4324a24e8ca6e1cc559392a643c71937344aa844d394048a89ba421c65951909d12138d4311c4dc398ab0ee38c24a4da2608b38d0f0879166888992a29c255194c412a22c22a8093926d433c42aa809132322324855303a889aca8c9012ac4042a2b29754648792d24a7189b84b59938cba9254c422690887a624048a93a24e45422e80a424b4f11f43dc51c4aa322622e68ca5e0f746537066a8e778c393324a4bc7ba2a25e4fc3c57914753c30cbb12f4951303953129a1329e9c64544c5390e327a68868aa622a78a1e2de0aaa26b794f404a18485470cd2029e9254dc27e9ea3208d404f145c8f12109b8cf4843992f5bc45cbb19a2ae93925061a428a84bd214b41a4969153c4394395270e6334545251769884ed4d0ea5941a4b294a2543bd154650d)
(k 9 17 0x16f43d3126e14d2ce87a1a45c8389ba9e24aa289898627218229a304bb2be8789c8144a792516a5da5e57c19c992dc2fd3712141c8b88aa4e8985d449ce324e33ce31794f44354f43c495131ee9890712712741c5951322e2ca869d23c444c83a421173ac21eb993d0b720467a262423c47498610f5345390d4c444c21e71a6212224e3ca1a0a7a1a33c87a62248f12723a89a0b318638c68a1e29e8b84789f44c1c6a794e2d89e90d24e0c33a48b8c12724850714a17e2e22fc5b9c629c7b8cf1569886788793929e698e311626229a749172ec2dcf10e349d131dd2d11713e3dc5b9130d124a53c9899e0791d4a70891060832dccf08330c4c4ab10f22e4dc2ed0709892244c22c7b94a678ab0aea1e45cc323c41c4c8670a64f8b192129c41c20e539de1e238ca290d26e6789619e2ec618b739420ca193720e38d271a40bb41c7b88f020d072ec7b99e52852a1e09f244ef0b715d1e25150f0bb21ebd96f09f21eaba2620e38c77a4e1de23c9390730c7708f0b79d628ca70ef4fc9b83348f1d638c3acef27e5b87793e0ef27c9fa4e27e7b8868b329e14e9b86690d3bc718c9a2628ccf0c30a28f14f4868772cc899310aa97628c4f8b753d0f16d3b)))))
(br 139
(br 120
(k 8 13 0x14726ea280ce9983b8af2dc434cf105391ea08f2ed210cf4b459ca397326e25a33a999131a6a3a6e4bc770a7a6eb489b89fa76bf829c57a869382baa190351c51c4ecd35bc4b4a3a661668799e8c83d4c8aaa8a823293a8e594aa83ba5a4e4232528af33c4ed153a409540c57a3229c4ec8c8a195e2cccf1652342348189326c44c5797e26e484469ea2262269c9192962269d8515031ea52c9d89da1a9b8819132764e5210bb1822442ec6713a34d331dd01)
(br 134
(k 7 13 0x1ee58ca1841a768c833a2bcc2a4a49c969a2a38878b192251c5daca45420c226b79ca4949b95e4b4a58eb13a25d471551068a89d8cf43c4e496922748514478af1769d94b1554e455c2fd0f0973dc2fcbb0479134e4af4bd01)
(k 9 19 0x27212f3ad3d09e92d24a9789caca13d4bd4d44c4f4969194fc44c8ca8e24a3ad4b05a49da5e44cc5a7a21e21e2ec9dace24ebf8819252fe59d4719527a80a322c611e13a97a02a182644088f1271f42a4954644654306d494d11430f54bd5507315540419a6891e1a29e9434e5450a291e2d42664f489a8a4e50124e4b451ce9242cc8879391551552722ec4e503196908b99d251496a660a28ee58d3316533d194ec7594b26643c44ca19332bc15e449253046594d0e94b4a28a187a8cd4cc58d131a68c85d93309095e514969a612ea58eb11319c879a211e48474a72044cb19764794f0772bd190d14e41b45da4281a8e1d228e1d6748bb40c6885d83955d3a41d2b9a1e9d8a3a262aa9983ad032269ca7a0af0d12ba9e99a27e40d1318b5144f42249e95e1122bc4cd3d334a289d1212ecf509e9a628a8194b2c69d89d8a28a5224a79650cd276276528e62ea484af13330629cf546444c16e23c7495544cb98d1286578cd4e5014dc1de28e1552ed3327231459a6e29e418998f53952102acaf4cd3d13941c1de1ca4cc8f14729e3d49b96d089394af13733d2128a28a9e92d44c2769e8999131134dce513d26ea389390615e2ac2bc19cab3942aa394af23d3912726e87843d3b24e8a9d20b2ae6898515554cc5953729e2aa57c879730b31a63d5370ab166554479374cc26e47844c694bc7493a9e84b9332761eaa584789d906a79730c52ac44cb993b2ea9ba428085793b1675146583b8a7077137514731f44f45d5372cc1cce91473143ac3056514a3145c57513b0911969ba8a4785d8668668af4043389097617654867906478a3902514f517113b0ea4cc4891351c4ec578f5404418998b2a261335b4f5067514bb16349cab4656f)))
(br 157
(k 9 18 0x24229c29d37090878a8ea193d29e494cf24e8184547183d55d0fa2953728a8092d24e494f71de0ef0d138d2704857d322286af8a7a5a28693a06678b29151c697893a6e16e7584485d87119657832ca51a4758978658e51a471a6226e29c4ca0229e9c8909253442864dc658e3485273dd0d050ccf0479e2a78bf8b397f33ce304797f38ca7a7e4dd0325e0975449b867a4e15e718789274cc2ad473bc2ec4b9272dd1909ea4e0e349ca7a724dc30c93a5a15208b29ccd1461a25d8af89727e244c329e0792a21cd0d0bb2064f53713f54c5584b8bb38d7f16328a8082ecc351d190668bb464618668f7344728f549507098aae5543c4c30c355c558fa494b98ab2ec5b85aa6e2024e4d12bc26e57855857a6e2d4bb27c132578c30ab90d2bcd125c26e3449e8868e6578b334d2f28e08c92525e5d9535ec08b61c9fa9e4942ecc312e34503071a5a4dc4baae838a79870ee2ce2fa6996e1514355f0818b3a66338bb0af1332745a8559762dc7709f34c23c808d125d2f13312e40c514d31212bc4c49d1252662425a8d15f440c9293312271881a1aa38688c3a0619d0716f16f2425a8969323453733c06893eab93912213eb795e22c16e908988f555caa9452722a2978a3a4a0972745cd6f17338c305454ccbb0af12e9f815ec996f51c3443b92e699de8985b8aa847ae68a8a693d15515545454d3d44c4dc3c4688e94f48f1011d259868a0e978898b9a5e9c85b85a8d14dc3954f2aa4f4435394b441c4f4ef26e9385953715126e3c56b1a223c9e85cd5321a6183c4a2ae632c59a6626ea7a3205a8d144c5985a9de53c9d0be973206ca8e52fe554a7a6e2268a8b988991632a8c8d129e3950d4c50f)
(br 129
(k 8 15 0x50c8689693907730d47345751471867a87a9c61c64cc4f96a908999514949e84e8a7454d124a4543449295607b3453714f24a344bb151176304970d12d425c478f130c14c4f4d112526cd344caf1012721c6909331214941d55127a0e327a789370e34c44c478aa22724c5010f12024c49744c17354d570c324aa2861a1a1ea4b8a7454bf0bf20243429c9887199a11e50cf548428e868578ab38d2713907a9a21f50124e1a298a2629e13e9884fac62ec68a4a6783948aa260a7255011a21869c92721a29a29c53cf50f53445d91518690827d514950703a9e227a6889e9d21861a283a0220251c4da1a1452fd250cd4dc16a4953719e4f432a9b936988788990f117e9984789b08f41c4ccbf30c9284b89295e6889884ca026784f84d8ee18c4f47895e1cc5f89899e5aa260994e4988898d10cf17e2bd312d42645a92a39433c68a8a2965452538d0f)
(k 9 18 0x1e457468a9629639a6213d24a7199a19a4944953754d0f26653c8a9210e3266778c307b1662d46889b0928e91f4619760558fa5d85b1824f83585a976264b715f0b7534558c11323982ccbf0e69984c43996a3446194d1564ba261c617e27a8793944c2fcf12429384788797e10d3bc5f4718bf0b543c2fc4b8ef2be9e94f44c90aae29c43cf709923243468a0e19a06696a718990b330d0f0b529c908669de0f73bc3bcc34540ce8787712e0bb43c4b8d127d1305f07d13230d0f2423bcbf15315648430d4d41d7324c09726e5cc4d8cf54d0f15353c2a6908488868c32624955743c43c53a3219943d3338c4048c8b9a2aa18b3953071a1e9994349c344909d629a24a9993d0b517113272a720b53c57b14754c1ca9ca1a2722d4998971952aa495670a3ad2a9a2a2c64f537061a021ca9c87496745430c72a621514c4bea4a24a8682ed512fa5345a93127268aae16a344998548ab061a2a868d11cad384a8a922a2025553d0c322a2d53165428e55a4a15551c6194f21a13e53c9fa324944e53108a91e4e4989254f468ae21861f4bc89ca6612a5a85a9a2a6b1e0f22d44dc6d0809392323695622a1d29295220272892a1ab2a26578619391ee13d43d2714b1a2485070bb20e484eb0bc9e2266548cf1331c6152a98a9a6e2c6558a98a990f33c24a5d91e2a65b9021c65bd710a53c51927221e32aa884caca29e4ccb299e74a2696854c574f71d68a8f11ca4042aa2bd151ee1074547b8cf27c4fc4ccf7068a0e2dc5f9d6808839ca9085186682ace30cd54c9f3dc50ceb2028c8574f115222a2a5190e530c0ce7896a1865b8464af33c27cd144cf5))))))
(br 184
(br 139
(k 9 20 0x29a578e54cd0d10d5bd3929e136a188aa565548d88d820d1b2742aa9d8a51cac08a78ab4e53d1632764e489a4a7486681dccd4342a46695611e0994351512ab69a213b23c3987919613d27634a9e1765486053d4e41131ea478a11969e9560e21767a85a54324a0758c31ea38861942b4a7a3487946d2109c8af59c44d6511332c5d54f25a25a53cf50cb22640c9683a89ea265789e9d62c6b28a688995e226b2889a5a4ac65ade0c544d9916f14b3dca39ea5589d89d8b385d9869ca8e50c58c9ca9a29a57ceb0a3a72a786299a196aea1a8c8698618eb1543c94d152595450cd14d4842269f94b0af1767aa7a0992322a474a7a1d2aa89f81525791e9e9554856f00d290aaa26427a8a9523a4a6ade4e88983d53d29e4656f2422aa53c9d6643945945289d10f25e8aad227a10325c7aa5e4eca9514066a2a54aaa514a682fd3f286534a292b1672869dad21320aa2554f28a2946682ec2fc9d1a4579993d42bc294469ea514669529e82aa57a7653c529d28d813b6049992b3a54d19a1a43c887a8a86a021334e492915036a4a1a633451cbb3065bcb2a7242ca13521472849cad20da29e4cc495691a48a8822760fa9289d92f25622a92ad21155a54529a4b429045aaa2948a92f256264a2a020a395e1767a89d99e9292115522a8092d2a44849c849853c89a06ae9251a54ec5787aaca12e1ea47a9a25696a8e0c2a725944ed2515d3d42bd2d51c7703ba9a2944aa0224a2ba52cf50f55944949c94d40c50caf1674b4cf4641dc5948994f4948c8578b29229c82454f24a6781dd255544ed153a4f1)
(br 151
(br 116
(k 8 14 0x1863ac49461a2603ea1e48d311de262a78558ee2dc878fa25c4ca2617e3bcc31d6ab80fa27d13262878a385088aaa2435573bc2d46192e1de5392614f14f4f416a5fa6223c34ca746ca19250c31472d2928295255448c8a3a625349ca26226494455394342a22a6928fa2d45fa1e57816a52a562bc2e61332ecab2bc5bcd30b716f1dccf01dc992dd0f44c2dceb10f15e2ae89a362361dc9e9de23653a7604b9863b94f11326c9e8186b3a7a1869290d11b246495312fc236494af2625382a8c10c126c4b83e97e2d49ea1e50d03)
(br 140
(k 8 19 0x3dc53846ca722a38d310973bc1ee66a9e30c43d13089a1eb288997e14b1a616cb705996e878779511132dc9708f13359c46cb328638c8783b8b744ccf048a3653a7610f30c0ce548910cf16e24427ca52ed130b73aca385a94e3dd2d44cb797d28654c4b51b18f4c47187321a4ec7881d4a6a364ac718a89eeba8618a78a715130c9507d434a509c8ea50ca784d8e61861225d91e122558619e20a1a5a6194f435650f129a2721266693b38c388718e62acb501f4b393144c7b9562a251c95a3612a788a9a1a23c9e8a71312ca226a897e8a8b381d4991f44794314a0f144c5d94314e38d6319a2a69d94f1ee9295e16e2366188d83b99a7189194e04baa251ccd3bc2a2578611223ac38cb511507d244a92fc2265799e16a334928a73dcf5)
(k 9 17 0x14e143575210a2850aba14a314a2925435730a51f4f72d50d21e12662925092a1aa2aae5f9230a55f4a695d18a17ea285fa4a81a62594514899254b421e51531344495510a187d07d5552113b494404a528a334494a28ce90124a8a9a205ba0242ca394229e45444d471c6578878bf40c678a997d23631a71a76988236405551ca2954f0539134052d113454186b594f4f453c859150aaaae5acae97320627a38d3b30c42c5794e98898a4a08a8bf44d2505508f19a53c928ea2553d0aea9e29492a42788d2b484c50313143c23436a421a28a84ed0d0f721e11e8aa6213140c95a9e3c84544a9a253c434478791453c4c344c3dc4c50316748c2d698a2a0e34c49593b43c2ec57857af22843894f44c694e41391d4d1024c9d0ab2da4e51327a68a2a13e515250754347a8454454692bc0751a5a930c758348348971d44aa26182a28910cf17e2d43e89515751428a898af4957912d0fa6a4a2942056af29293d21a2d4cd0cc8912569e9131134948a9ea7881f4274f511544d5529e22622a22a5faaab68368951ea394664975141e478a9a1e23d460a7a809321a94546a5552723444ad1b21604f9c6818f711527a19e2fc7196a12ea78539ee8d824cce93b454818f534433c29caf0bf3d5231034940ce46cf510329c498f742d3107190317e2bd310af4944c44c50325a68898a768781a41368a89721651d2509d2bc0ba8a89d8fa254d14c5130c51ea19e25a5b90f1f444d330bf4843d444c579674cd150f50994cd3d11b11b3347a94e2aa5941f54529a28a968f53450113d2260a39571f5134944ec2fcaf4542069292d2941223e9ea1ea5a8a73c4a9)))
(br 133
(k 7 15 0x4e9ea0f20c654a6227a45496a065444acf108b1d69088a9d206746c40ca932c4840a9245034c4968989360d34fd130789327a89f9d26785a53d1010994ad4519a4947494f07191e196549360f2618b388f25a5f8930e340c670cd1671963393e09f3a44789b19a3b82fc1dce32442749b33c40c9704799619623c9b09d5fca78b49425ba6287823c24a658e609510223cf513a2de46ccb2a5312a2264f7)
(br 157
(k 9 17 0x10d1334649f89886993f13f2bc9996e29a53c4e53359c1d24e97d16f14534c998988e95f4ab0bb23c16c999c612e4cd0d51d130e35bc458bb07725d7707761c116529d20ee5784348f03ba26748869c61c623247a8621a50c74996a38a796e14a0a54854f15e538262a79d22623a58914f5a55708f1d232c38ca70e944c59a7e8d84b88f13151ccb84ba868c92124a28eb39c62fe26634447a8e1dc28e8cace89814a868b3afa4f4a2943236a394e12144d5f14312559d5704ba260a54344657d23c20d531132ae3b89090d38c464a70a505750c8693146d4f40c14a3a51b21a1332de455310994f47496619a0a8ae6998d109730cb34642645451904995327c59aae12630caf04548c96a2649f12e3b8a295306895e8688c8b529421a419865ba560c30e92fe9e90d2625b826647a32a38aa8b7a624348c9a226226274874a7a28e1222d5330af345191dc3a45951909d2369893953c0ae5b8af4accb12b1524c425c3b8d129eab8a7b0e1a2132aa94f1454f44f51b51c4aca78a393222ce9047a8e46ca9a3226653c3a4991e24f44ad6925a2369889894f2a44c53914534446d192dd1343c5bc789530a715551c43443cf123238cb70e923215e9291e2a2a1a46078a8e8c8989c616e9ea560bb12e7185485d89738c86a42152689510a90a9494999e228a494999514e424a1d4f121a18a9c9322fa2a2718a39e259c4ccb72a68c8a895713113f4949c90d51c434498af2de515333a51314f12519e1e21e2b4a7a21e689212a4a887913d21a4c812298aea0e2484b50b526653ca517553453ccaaa22a27a8a9a4a8c85dc7724a4f423d6714e74a367782568686693143d3923606894f21e48d8925645492a625485a92514e10d2bd3948422c5389940424222a2e615e3d4b399624a77a364ac46c5289138d312a43450d6a4f7)
(k 9 19 0x29e04e44595ebc8d32baa38b744c4848c92d3ac4848c9ea1033a5450464e30e333547050caf0a90a92bc32ce94c466a361d23350d0cb4654f0a1931464f50a70b1a626584643c86e2369f85395e132ab8ab8a715e54a9e818578b78cb067196b1865a7e3d5471472ed1333c27a534af25a28e44cc3055ca283094b157574819ca28e92a62bc8d11e44b49e8cd05126c8189693e1166589697e0e538cab95e28d470cb14667827c528b532c818a38e355c59c7191333c578ce067106658af2dd312a422a4944e94526551054a4a2ca2a53d0a9514515793c455ca288f14538c2fab394b2be28aab8a2ade988a28a294278a7211624a29e4584f54f26698a8a07d49467a262365a8993a50f10d0cd49444d3926213243427e4f453aa28a92113304891e9ea322325485086691e50d39099a8e5bcc09394c4af13116f28e8c88ca2a28e9089885f9523488987191b4648a8d1264f53bc38c68848a36404908a511b3ac4b42bc5e52d2569887a9a226248496a025488092526422c688af131494669152869c8b1899a6227e27e4c433d43574f51252043ac3d5435943d477464f7)))))
(br 178
(br 139
(k 9 16 0x28a7a866a069b8668af4bc1a69b8ab2362bd3b5a4664286cc9ea3941a4a504da8a1c4a911e528c30688ea6682ad370a940ca292b3d47515e30c66872a8a137394a5081a6e2a4f51a56911312b30c7a9329e811b224348ea2d22a4349ea9e897aaac490d115067820ccf50d252264044dd4529ab492d3c40a54f53b08313b0a7a062749794a14a75a7a4543ead21568683ea5a748228a50d11ac5085bc68a7a0af2e6b7a2641ca192523c40c2fc5d96f27e33c11e728b52bd1309b34414e818bb15e7582268095e66a6e06999e23d1303a54744c44c44c755b43495e19e3dc1d46895e668b6a4e1a229ceb07516a1b4910a922619a234d1122225452ac2dc11466b0a24a614cf09fa26142615371134955d11328a1012446d2fcf14e40cb2953b0af44c7587598a3d46646887a8a533280822ca915e25a898eb1ead0857434a26244b6a729b8294a91ee2ec608d114362c4b8be17662ccf12b43cce82f94f0a533d6705494a478679ea4085f85f8fa21e2ec5f93959c2fcf50548bb11622864567294cf04523c730a90b1b224090127262a8a20e2725389b19e49c5f84b4cf0979a64b8bf44c1d41d5912442d4549ea1ea1d41ac6d2bcab1430c130c75853d2d1d44b4910a1b2262832c4992d644a5024475534a795e868408751822a45146d0a725a48925061a8e5a85f9330bf34c9694a0ee2265f83494523cbb03392d27625a4794a26ccf0a521a578a38678bb534578204ad514f53c519)
(br 145
(k 8 14 0x3021c63a9d6604899322941c6bc8fa14a53836986344899432ce3a4cf0cf2fc3a433d0353c312a78e9186838a68991d240d0f4f44b42965352f5e40fa2954d28ec4a1a454051d133446195e8a853d1303e8a794a8689ba66a285150d30c2d515113494e9013295913454669a20993c5250c310d53c929d2c4aa21ca8998abc93b2644dc3ac33d136a466aba3a44ecb513b4cc44d250e530c3a444d5d08b15e4950f0a124a29c6d2867885088922a2d54720e2b4ab15326e5b4a18a11041868a91e11e11e2acaf28616a5099a27627e2851338c08a47a8a68a7214349c49c2a449c7507d2d54d0eb15144c93abe579071273dc2a224ea390d2365788094a14e32d4f28a67846d270c324e8385f90729c49caf12751c29e528a795e67a060a34bc9b8a9061a5e4dd4d15d152a28578a6b32a19ea1d618614f2ec5a94a8383e95e29e40cbd82bd4759c4350717b4dccf1911434e5274ed19)
(br 157
(k 9 17 0x869150969ca4c872896a1a5744b421a72a2646d5110109595f11343c9baa286a8a15e09ba26ae8c312b18686aa28a93d24a748a28434435552e6a8a2a4f4929a22a22a287886b12788a2862a265491630d4f4b4c344cae853a563c450c4055d2a65549fa361868a89ea4e07d4544053d286a2846cb719e9284050f25649c83925304a884b47d1150cf2ba2ec61a26a2857a7a22646d2513d294e912f05b9434acaa9374549392d24a68ad21a514758c53a1a21aa693d30a30a9294f07d34454c6342952d33c29e67a9a4ac54c718a6a264ad2f096aa68782dd534f443c95867acea2861824d53176b19850a51c42d4689850a54354d41d9113d30a185494314a90a9186a68fa21e14e4957b0a954c38d2b13d614a50838cf5eca992b51413750d453442a4f55a443c29ea18b718a23c4cd2f0bb33c29e47a1e40887883b3a0eaa18b534443c7584f8b729432c29e87a6e5783e99e8680af1f4d14543a87590721e20e3aa1a21e628daa8a3224a51450c1a283aa64785cc47a0e27e67a2649c44d6f09119a19a838eb14707711e979032bc938f72ac4b497883a32167465032aa50c9589fa4a49c7b9c611e55454d1914d4ad0f10f3c539)
(k 8 17 0x579531555b4668f50b493257d45057b1659cab054d472c65547ab329ba2a23643c2aa9694d44c2068a889aa2a29d20a9a26748f54942062a289a4a5345a54525a7881d46914a34466a7a28a236494e925a3457921a19a29a2ed132aa1a29e846d4f075057a1a2a49918a29453af20ea087a8a52d0d5e4a69863452d011281a8a688af455010c31a20cd2a4146514eb155334d1454152314698b5264728c32661e2ae83a8468751ac508b519a68a261e241d274e411e89889936136938a9a9e0ab49c2d9131532d4910b5152434a7878a4e3481a63aa26b688782d9272a48694a1470992fd1310d41c5394f1ee2ac93083aa640424d392ba4aceb1531a24344982448117e57426cd11e225d131532565747b90d53c7703447529e2646d0fa53449ca694f4344e4b5152494434a52bc09b3dccc96733c49c538a31223dc3dccf12eae8a93d519))))
(br 139
(k 9 18 0x4788d87ab12274a926e0e22546881c4a93942a44dc958927aad20a93d49921a5144b412a95857a6e2ac2069bad20a54353325ac09d23c42a46882aa6895e16d51c68a260ea66a6e19e254628a528e3dd0d0899ca1d25a8c519a5582ec8d08f2554511329e5141cc479ee0cd28a5599e1761ccb71034dc5545553714a15623ce52bc16e3b83944aae6579470bb30c224244bb23c4dccf435010a294743434c959554ccf14e460427a41c890ab1ca89b12112808c48f208922641c750698bb2264494a2267282bd1b4f4224a95a4113314ab1e2206a7878aaa9ca420914b47a90f2e652c9193906596a8988f1222da939563c4668479675145282bac488f3c4f517319686a8e2720ab4844b481b32a398a0af276b7834d39176a28b4a6e2067884fccf25e514959373d5011230eb0cb49cab019ca9122559ea1963d48112366448c34d2d514a1849caf434f705d8cf126156658af62c26e4896d14acc93b17533232d6f4f519)
(br 133
(k 7 12 0x1e227a28a30c899d23d44f4f125aa889685484ca5a3a4a2a6e29ebc92f4b415296ad22542ed4541c5150f1451233d4cf0ab9812dd0d4042aeb4865b0219e302898cb0a149c8925a40d211031ea4b486833c939962066050f1ee09b2d468a5a1ee49822c3e92f2dc3dc8d91e25cf52a432c40d813a531)
(br 145
(k 9 18 0x8693214221e9d93313b4f465883a06748838bc8f144d2d13d0892d4d10818f20793949102dc7d3d4a90c32948696d0749ca254868890f52a5810eb226605a90c31472a53d07d27a27a19e7a93214a4f48917927a74b128088d9530b3a1e27c778fa33c23c9ea061ea5542bd0334453c7a9032d440d3315e8694514215753d031962de968728b70b79ca678af1eeb98f50b3a5a1368184595e13e7a95216e61840c86a8e68af20bea0633d4f3a446c87832c728f220250af24ec33d030f716e40cf55753107d26220216a15eb685090d294c2912c489898a394aa8c490d332404aa84fa623ca4225e15e0e34bc9f88f30c3445baf21a267832cb71452855d44c1425d85528e25e17647986838999ee0e32bc515730af4ecef06191e4c44c54513130249ca29c63c50f0f128a41c4c4a2a6e81a720679223345b9961860ce65a8a1de3dc5b0c519e4fc9b89f24e818b78cf1ee2d4bc95e20610722c818773149d8af12b12232c5d53103eb0a5d53b0cf40cb50cb18619e81a8a2682ed791ee29e6786247d07b93e51c9397632c3dc5e547143404cf12b2655d0e319e15d5e5472d44bcc33d519)
(br 157
(k 9 17 0xd113d12d12f59cae9ee202678ef46c958c4a1e988f12a4314898a510112b29e14a869121e5891ca90844d0d54410125a3c495b12c093216d2563952120e2a29690f081a364bc14f22c514d12a52d0c51ca908c34045b49e8f528a78ad205bd674bc7793f13355c4c54744c40c3bd13256908528b992b1224bd0d3dc2a6aa8f128a21a9892b30a878688b6a4243d27055a2653c8792741d390a789b94f27e5b84c94f33ca3897a662a24c4ef44c7590312d41c4b4998aeaa24e426653c912569893d13329e554af04e8fa5289887289530a435512d50f13349ce91690be92a4359514a057a1ac48b3a5a69459d8d1515b4b50a896f27c6192b5d441c868968a3a1aca88161443c7789751430c4e4a8a1a4c8254578fa1de9884ac7d5d4668778cd12e16e5d8a18bb255451751d4d113720e67cc384acef19c27d271135bc2449709724e9f88090d26221aa8a1e21e156779272bc114244b514a1d4244990228af2a47d14525422c8121a344cf5ac16aa38a398a2ea9e96f53c4c44fc33d4726e49d6b10153c3bcc33d519)
(k 8 15 0x15115d44cae9d23453155c908989521a22625aa7214f2d461a320c31d4998d11271a24e44e443438d7346474a621c69096a2a4244989ca5783c93903e9525e4a795d139345310d128a4e551143485030839de28a11e89a1e3dc1d27793913943c44c9ca1a24e90aae21e44c3450121a1a225472a7248443c90886a4e11e7588c93914a2d472a2614f16a8c9211192ea4050d46d8f2bc4e47489c8d1236808878cf1392bd0d13920e90a061889893911b4844e50d13943c404991391133447288da422724c50d10d43caf1131132bc869d20528cd1862d468a269c8579074843443ca62b989384cc8f2022624ba1e29e9084a8b521a4c49c8e52bd0328430c236099152ca8cf44d015e426e74aa214a9c9210898950bb49c52849c9530d9508092a6894f06194aba8bc98a8c8808915552d0334f724e22646d472c615e618618e31ee958a94649e88ca0204b98628652ccf4642a4d14c4f5))))))))))
(br 133
(br 154
(br 103
(br 128
(k 8 13 0xe91ea124938488990faac87a9122a4529e210324423e458a33d428c7d1130a0b127a9124c447c244394f52641ea448be1323eab225a25a32d131074ec9895227644c47cc3196749560831127a8a90a90892d41e43b88922ca507d2642a48990e12722c4b98671848c3ca3e32c9684494a106988c30a325a25cac88b0f220ebc9ea0b689a3e2547734c818699161164b83e9ea1ea5183b89f12a5a93212e4c44c48f92d24420e52a761962ed132a413745c8fa26294659573a473)
(br 135
(k 7 11 0x8f8f509b9ea9285e55347c2e57f56447d670b31a69b9b20e330d3d1791724dd4311f15209ab487aab212247c4e90305151f20c7962c1a23981cc6898622c9d26e6c8a28c08a19b22dc832765ca6212a27a27ac58d627a3d45c9661ea3e8254a8ad60b355c28d6727a5158713b0a89127aaba2ae3657147c14a22e7a8c35a45484c9723641869e8e31b23d55950cf1)
(br 114
(k 6 10 0x6045482cc93a4a35a4a59859a9e1669bab20f55046897950cd923e0c31dc2ad13083ad29d840a3e7486184e8b384e9664dd253643d48923e3a5511131791e521)
(k 9 16 0x62c8fa82484488e92621a68f8cb44c40c9894a0b632c6c94f21c1e438c89132504224f11311166c99a11f112788791510a34dc495411e26c83ca627a86c90308b484988e91e23344897208da62274791322f25c8689252621254c5790989a628c44cab236a08a88ab2e4d90b91464c4bca42091282698a33a4ad08923e4dcd927653d511135041f4274364ab3d4619a2116122788d125a505590a52a429466a4203eaa2529411135644888391f30ce908329e3dd3105f8ab1c41dc5326e4b44c4ad2e4bb022e419b22b42b4e919a8981a28987915239a6213236444c788e926221a6c8e619a5148f93117c2a93e152264668f11d23e86c84e84f9c62ed131e2438bc88f97623e749860a18aba3e4183448327428a4f8ab264d91c613e1328f9e27a83d4ad2862f217e9893d2ac32c6c91f46c0ee32d3127a2b47a90212a2264c4ab2fa02a89a988ad204e913d0c89327a9e21061e44c8f1274915c432c22c7a8a09524f4ab019c774c4811121b2102918a58e65f4e90953524c49d0992e45643a53d1ea788a98cb0e953c868c5851996988a892526253c2a4cb29c40c51a86067494ab92d38c28ca782ac8b0939565187197eb48938789ea9689689899a698c58a319691a3e2d24b4505171963d47ba264f84c8b909940c5e498a821b228ce90d945c1466c9a214614a34c791892f221ccd13a9095a1ea25a368274698748da0da5fad248d1f1411854b53306d17e48ccb0bf11f19a4f4544f52247483b9172e4659e25d88683351f0d63d4a190d2242866685b9162424e89111f2ecb910324e30e2e51f19614e7a89d9ee98822ca516a2867a8911724f42250d3c4544a08f50b947c990b4a3e2ec488a33a453c4c47ba860a0a4e6591729e9290d09393a2ac7890d2fc2dc1ccab16722e49cbb0d128d130670f50bb55ca187a8ce0ce5fad227e61c518ab8ce2dd230f14b44c52747cd920d63))))
(br 123
(k 8 14 0x46cd11b214a74959069a7632c758419ea98a7634c6c8cb0659b23b8f50cd3442840f27a9122846c99a3acd1182a882dc3d4c1196448659d22a4294689b2a08658659521067a853ccb15a74a624082cc6887a97e32cd90d31591a25f9322b26083483b8d11166ca6218210e68860d311965f819ccb17e6c9524e84ec9693a46c1964e91b17e54a422aa1341066c89893e12b17c2cc9f30428c364adaa668895a1e5b883887906106689760989d20eeaca761a296820ca52266c9a610e16e27e2f91a1525381f853cb31763188792627e438ee21e51996398598838831ea55c598933044c4cd03b93e41cbb13110e658599b21ea0833640fab19ea1b86c88b0d21dc4992d1ea898968d949c4c4eb2fcab)
(br 113
(k 9 18 0x12507a9824c824a59ab20992ccf12021432cd311312e45649530c30ccd14628212e28521028d5512ea7825d2147c830d10b9484ad08712d34ce508b12e30d010688c323e438f10c34046741c30c1ca4ba4234480866a1e32c770518eb21e4c4d10ab25e66887881a4a344cb0d90a39d62d4ab0eb0ab25c2ad0321e0ab58c87946668879030ce65a3e19a1470ee66878a6e26e25ca51473ad1f34c9f13b151242aa8a195a3948092f1310a798230d01098a96ca85a9560f518c558c320632d3f276938618cd1720c35a4c10f51961e2ca92f564182788c319ab8865aa22a268861840c7960c0d231ae219a32ca917298a1e039a1e3ac9899a34c9f29c48c4183b8834fc13a9f8a316c504a792e18236451cf10608be4c85c9a29b83ad2d0d332c4fd3b41c07513c5c844ace21c9b880966968688ee26221ca11320e6294568a10872e4d9054895166609ea9786c8529a63ac9f0d12b21a25c8c10b92b2294d307b05c9a26992b24e9882e4d324e12e61a4217278a3e5b878a5a3044b9690a540c7a8d21693ac3ac8192d1e43c4609eab881f4469ea3aca90969d61b48983ea3e4484f84049391f3ac899121ea25c659031e43c449d0156412e49c29d0118ca907a93e0c118ca908332c13e3a84048b11a2b44f8c681a62c1828229cc113e13e548973d449827ceb11249d1f26443c22d630753062644dd413d430c3067a932a28a087153c60ca08c34c430d1309710630d273644383e8f509730c2b2348f5078a3e40c7aae23a81a55921c4ac21d412a444c22cf50b8a56619b21e20ceb489f08b40449c8789f20254840d311e43d46187a8c322c30d270e26cb060825043d41a4293c43882ccf54049927412d11643a4e03eafe458a714114122c538ce7a83398612f3d49392d10d51c5751f3acab15108b3c429e78a064c440d212e4bf)
(br 117
(k 9 15 0x167097a5a89834cb353c9b818634d1f1d28b92e27e969563d4498a32de47c4b825c80a3e4fcc30aaa3e24cd316709e1a61867aa7e22ea788b89fa5a4989fa765ba0e27e1ea5b8ad8f129e485171691a2394748aaa42405070aa9860963a883a2e1ec34c93039a023a478932186438568688c351c565012ac40c2e45591b34c394c30d33c453cb30fd1f29c176898598ab08916669a3e0ab47ca704ca3e45c538b92865687883c9662ce4051328613a988b93d404591220c539566094f2865545c8bb41c156c59231a629ca188311f2cc47d1707a89f9474b49d9532ae5589329620d073449f04c8ac93a80971093a0213254cac89d24e7885dad29689697215b2d22e52d2262069b93d2625583a88b13e24e4c81d41d49f56425c6889f2645493a08359c9b87b10722ca884fd0129c30d472ac2023a4a888b28e558574ab3c48d90e09751cb947c1a22825c5011012ac9926213e2ac4b8bb5648d8b48c8893a024c9e2262122789522623c8b93d4bf)
(br 105
(k 9 16 0xa78ee3d85f0d95ac8d93f06b16629e89a5e0aa83c5455a51f25c27e8989fab29689f9968390f0bb0e61374c49113729426e89a8e2421ca21a5047744c22452a8a8b87880eea79e245c9ba3e0e62acd1262668988cd43c9f0cb1031374fc65a2e20697890a7627c2e4908ab19a172514869861720ea669593445550107509924c559e2073334264f11562449f47c5450f08f91b4ec3a4ab25e23e5ca625382ed0d12b30c14a86a8a26266866a6e21c14a14a74a7627636545296515170ea21c27d3713f0fd1303f4c42b2a89212626690208f94aa286689953cac84f51f4ec619e20959022f868a3e4ad1711f41cc30409862cd2f05f53c4ed310d943c47c3489325e32c4ec4f21e6681f45999a1dc2b4298775149893e0be0be1323ba8a1669781386727c27c46897435131cc4c41a55914a2b2618398c336430c599324e8908484e51e28f92d2562a25690f26210e34439441a2e2b4d915b0a116f1b51f11f4fc87a765c96e0c32442d26186193253c23e40c87986ac8404c351430c9107d186988a5274132176318771167492d1b21e24b42b4d945c6883d8ad48420d312e4bf)
(k 8 14 0x1574ac0b19e2879314ac8b94e13d21a24e959e222e25c9d0d913f274ab2fc48c2d4bf0a75a44b90f47c15d40c54a7e2024dd171564349ba0615a8d89ba4e24e78a3e09b898a1a16a78a4e2664e8ce0f520c988aba3e13c9ba365b89894520226e5b813c2a45b94e1dd3146c18318c3d4a929c619e20c319c9d43c282938998ab10e4dc73043a3e51a0e1372cc8992326614e26e8b90d40c2629b90713a518262a393728c2cea088fa424c5272ac3d42d23e8a749cf12444082a99a304518d90924c44049887d1e228c9d1a28793e10f0ee0c320c43c9f19c4dc8716949c43d172743646189393d1d49b9252a24889f963275031031ea549332ac27428e938c32ac8b89310e8d97e65848c4193707892527c41a3e30e4dc8f88345c5148d8f11311524ea1e29e27c41834ad213e4dc8fab213e54a0e1691311dc548832744391b21a5f99625cbb))))))
(br 160
(br 103
(k 9 20 0x13f20e1e24f4b39452364dd27065a7e27e574d909140c86a620ee2a46c99a2ba274689371e238cf509b072a4a618cd14520e1969b868834a02718369e293881a2a27649c394c3484344f513b19a4b428cf50d912a1a27a865a263e8cd27c2745a8a91a41ea4f9121b42748d58c2541f5312442624a8f524219a868d68d11521b525069131365150e9514bb0469ea38c489ca0e54bc40d271964c418a8b8e51a47aa021cab20b48e290840c7aafa435310715344ec9385a9765143e83a99a3d41032ec753445691218a494a286717613625a4885a99640c5da62394a910722a12d344f526e0d15f5252da6c84f88688ba4a2285515a2764c49509f3144ece51b2749021522022b444cbb1363946913b16c44ccd045c9b90d13a698338a92ed1308b26c77039966106688689312ec24a4d9ca6c89b86c96638c3649b55c2ec348d913a2a4cb0929a24dc97868a4e2549f81ccbb18b20d1704e9ca404b30b34c4f52dc44c668f511308313e7a9a22b44b4254f54044848090d065a064fc5d85da4217540d010c3395591a414f404ada060808eaae89f9862b4f50cca02564a283a9ea9689f90d3c49912720228a96849d2d4c432d5709140c669521ca7486892d26e454ba94507514f40d2511524a22649483ac6a989ba7e1661ea8394f26e50ce5365230989521034c45e44fc81a6254ac626212d4c44c53b0cb286819525d8819430a94ec8902a47127c11620d6322432c4bc348e25da422b472886969016d3f0ee2621ad031f41f45a5171a4a90938a925a479ca80892817692a1a6591713f12543434d174ec32c5d8d20d222e3b9ca748395011013c4f50bb1071ea0ee74a2e4fc9884c56340c0c245c732b441ce5364a5)
(br 123
(k 8 20 0x13b4848b9270c117e3d5531ca12627c4d88311e5d87a94611e759a2276698ab1131a25f846cd132c2fc658d14ac2ac58d3b12132c45cf5256609122764b4758274b73d42dc689660b3344d312525a5f93221a3d465a62068a765b92d09315913b1dc96931344bb12715f1132ad311225f8a382f84d93a46c8313f4dc2246891e26e46c86847a265f8a38830a397e4ac912ac2364196e659521134342dc6589597621c7589285d8874aca54ec4fc4ac5499660449a621d62ec494cb55ce909292b32c4f8929a208f494a3097a5627cb31252ac494d3095a4e152494aa93744cbf0730954fc1cc658a28b893a5b8b897e9586585b94f1cc1d4bf3441d4a389f93e9b82fcd146c2a45f8928f53448f0cb06124a22c7a97e55a62394d9)
(br 131
(k 7 13 0x1a217e0f118ab194521a6182dcf1077515134b453cbb2422425189b9a24f86989f45c27c6996e4340d149c9f2a4224af8ab11b19c0872dd1334c5489f4fc959764848b8959e22ac86893a6646c5147890d34cbf32c4849384793f09f952345274b42a53b0cb2942645652130c394929b27185a89689689f3944b50d1a468846ca990d4ec55d331171a22da86a5a498116b3956264274bf1ca0ab344618b745c344813d4394224a5484eb)
(k 9 18 0x9d98a3d459d0319a3046c88987720624c6c9a625e5d85a51319622619a65ab22269389b1ea698971062b47a89b0e622ca50cb1d25984b47712732c4d86c8cb204bb01dcd32d249ccb0cb364555570bb3d4a1a8e196434599261964dd031131ea7593e0c11370c11032a5270932ec1dc7a93a6593e2066191e1172ec4f844c4fa6e9988d895a6e9f86594f25a3641cc434a293717c9684dc7d13b1cc9f0689b20e634a5e8989789b94a9885a49f16622e6592f334d306713b2ec4849f89f11ea6841a2e9388b92730c2429388689596a27c28cd1224224728d1089565370e525e4dc57531073344d91270d121ca903baae24e6c93713b27c30d3f059895304f5264e304bcf52767191715b26c3d5130a91ea598b38e31214f445d5b1669688b8f54dceb2dc25e13f44c9896e698344d351c4fc5650d166344eb13f0d12244ca4e27a30d1709110e46ca9025e59893849344993ac8b9ea1ea25a2a52711734c5d8ee0b734c30d1724c2cc979271522561c6988989521667a9154fc495171a26c891861a564548d8c39431c61e203a9864ba1a38c19c4055917655ace2b251459d3129e3d4774bc3d42b2809d69b85d8a795926e295012c62623d49294f15a404e32569389e93729e50d1740c40c1ea4c56713146c9ba7e51c40d1703e90d44c44d4729e45c2449ba62698959170d93d421c8b94a5d82d8af8549566885d8e34ac24a688afa56969210bb45c4fcf509f10e1d22a4a522e26e918af937564564ab40d2732cbf))))
(br 172
(br 144
(br 52
(k 8 17 0x7591f0c312e718969a627634cab8a9a3e27647c5f8b738c2fcf751c818294d31070d347ccd0731a66189fa6223e818334cf18632d270cb0894ecf711f1a61a623e4598627e66869996aa847d5514a5c8619030b717e29ce310323c658a78bf3dc34c5f8cd2e54720c4b4a18ab90353c5bc26d3132c12d45ccf24e19e53cf70cb2fd13096956554294b92de16a78a3e1254b44b44cd85534a1a0e5d823e698b708933c838cb3343885a92d33cf716e3044581cc770fa6984b8d338c33ccb44c1164490d13b19e3894a1c6276a99d60eb47c8184e90332d270254bf3ac6988f99613667857cbf19e26ca54c425c4e8cf0a52ec554cd22a5c93e089a5a448449434ec618968e329e25a679435e42dcb93940973c44799e10330c14a8f9d634d75071aead28274458f12ecba88197e17f4ecd30bb6949506699e27e9393b61430c4fcd3196aa855ccf39501)
(k 9 15 0x32c5389b16624e818659ee2265f85f853a3e7587289d30c49c32c7d2063ac9d8c3101147434a50c43443e85f90714e26820d1f49c18a8f9261864ed5712732c17e418cf40ce3107032d551cc4fade1d6a58a38518eb20c3ac9f38c47c71a061c65bce54b433c5f8cb1d614340c5551f08f4b41cca7a76a98758668eb54d8b0eb13b54c65afa1760ee6989b12d2fc938939960c547c395072267595607714e25cd32545289720649ccf13619e1a68f8932062eccd0668ee5b89697e1a629c5f8b71a275a1a08f9461e44b93e19a8081cd3f28e898539d60950cd2d49290655462a4e24e7288f8aa99a32c3ad2d41ce322417e294cb20633449c5f9c617e75822c32c9544c0be7b8cf1369288990e3ac8a86794a5d83e8718bf2d41f45a93649c33c5a8cb33413698867a761c68992717e3dc6598a3ac19e818bb1964bca522a4f95206689d494e314a11625c3899e3ac25cbf0cf45455c9d8af9032fa2be9da4a0da8f88194a4b4bb029a71a3e4f8d309f3dd55050ccf1869d9030a1a3e1c645c7b8cf4ec2ec1b4cf40d2502d8772063687b8fa1e4c503698a9683e88112d1e43886b0968e223c632941a68faaa4181e444a762944e8968b71b42ed57394b9))
(br 152
(k 9 18 0x29e698bb14b33c9987186ca9e9b8aaa4e29e4ccf704510f2045291511f1964b46caaa2aa14e879ea1964885f9067b90f04b88343ce305a93732ca713b3ac11a4ec8321e5b8489472ac12d23e4896a2fa62975091454cf2a427647d5521e2a43a9151b417e5490f04597d26e26e879526792a0fa2d43dc8b1561d65382a4f710f4cc538b51430a64599e1ee1d61d4bf2dc53c6c89697e698c588314e23e62841a1e7181f4e315626e939964fa7e26e0f5274f72a607d3d48f0f53ac2ecab12d16a678469c61c64b44b44b46790627cb512543c32c7512d12d49c38d1f5d411426cb50eb27c27c5555443c67867983274a993714e7a8f215214612512a4799624a678d35bc32c23ccf1a69b8418d354c13e24a2548799eb791f15d4dc4dc7b96e1eea984f9a63981ea5d99e13a4f8d32ac20cba9c66c89686552d49411a2a9b25c9a20d117e0a92d44d0678539d65f8d314738c694b43dc34c7ba5a1d41c61527b85499e9684893b1e4b51dc09116a34c5497e2ea67a5a25a7194f3140a94b44b4b7069a76348bb3dc49c5f9c615267a4a17e4bc930f70f70cf2be1eea6a4eba8a393724e929960cf4ed1512d04e8ba8ba2463a97e28e5b849c9f33c24433c752ed250ba99e4a8a78bf1a68a9b28681223d46894e5593712e13738c7513753410d13e4dca71d427c7193d12e5594d49c13e30647a6e07529c4f9c612727cb30a691e5d84f9a625c618b943c4dc8684b493a1a1969bb065c44348793724e1b2ae8294632a4e317223e2ee9392f12727c48d371765597e17614f49419ca8a464b5670664c5ace3ba3e12d2fab3a7e0b91dc1dce343c4fc43ce30e34f468880a9e93848834a1a2ac548b929c2ec2445d9021c68790d1722a49733d03)
(br 128
(k 7 11 0xbb26e5ad031035d49d95749d4514519a16e899a69b82fd373ac618aa8cea8a9d85fa4e8f88f8c348c49c4fcab99e40d2f09f8a28b540ce31033950f1a29793701dccb12f13a81a8a54c9b84ed3734d1713b13b514af95b2d25ad4515f4dd0315d08a38c689961d22ccf149c21e7296326632c604b30678b512a7895317e4dd0348d3d)
(br 120
(k 8 14 0x47c992ae9e88aa6649c49d2d12325e152938538679322d43aa3e1521a49513314e2644f83ac6c93e24449c9e92a14a3d471952bc8b94b433c33c670cf186878971a68aa7e1760bf47c49ccf5e45c830d2702e51f08349d630691725d99e51c2e2758b924e5f8a73d45c85c96619e668bb0979ea5f8cb0b3a5e618c294549d0f4f503107083ace2e45145ca3e4dd2d2aa5351713b19626e4bc2dcaaa4e24e8384ed3724e8ba9a22aa891f0678d345c34ca1a2a13e45c45cbf1721565385299e12a33c9947c4bc679431474dd2311f11f1b238d5549d45061a8a09155422875932bc82657919e4a8c514a049294b94b50d)
(br 116
(k 8 15 0xb92de4dc7288b9370b953c4d8bf3644dc53c679ca224395850e52fa5145daba9d88b89b0cb3dc5d8bf2a422e9d91f17ea984ec394d90d926ccf1860ee698cb17e598a5186a29271454bc47d4b2864eca7893afa54c1ca69a6e8182e53b13b49c55d5327e2768b851d1747c2a48b99613749c57c3ad3717e8b89f92f24e918b18b928e1565d95326e8f85389399687a069e830c899b232c9d85395d16330ca38bb47c6444ed5549c0bb47cc09572760d22ae3b93b294cf1d60d2604394619b2699030a289b49ccb53434c5286797224461827cd307d33c4d84f93a6c84ec9b9a68f82e45d99e19e4daae14e23e69a0613626e9d86197e27651d2732d2543420e9f85c8eb1868b8348d343421a9393b15524643d3f32c1dc4fccb0d224e3ac5c90d45d57097a7632c930a712545c2e50f40c48c9d867a662668b8cb10f40d8105c9272fc6593f2da56c4fd4304d99e89869aaa19ea790736515)
(k 9 17 0x2ec8787285da269684b4818cd2252303ac896542ec7aa7a5d51f0459ca4f4990cf23e05d2652d434206204449ca614ba90d2e41cc5d84c9571966683dccd26c2052d2061475bc868e330c2d42064491e1025753713a54cf506d0890f2ca85d91a5ca4a1ca2a42263d57917934c9905b9ca47cc31070e52ce899374cc2fc6791f1a638d5316d1ca1ee24eb68e20ee23e32cf505face3954508f1a683b222e51711f0cf1ee7a88791f1c612a3d5075541ea5da2616d3d53711f5d426e2e9ca6884fd130d355445d0745453ca28b19862ec50ca294762c9b83b90f32c2e4ae9a61562aa19e8796613653cbb0b32fc69aa609b9c632c9f14513e2e4bf02a5452862fd6333c20434d5d15225e71a1e1ea26ca78bf30a156549768184089905d1e419a4c88143c38c4c87102299a408d327c5f427c5f8d321e11e818f221e27c2290208a4193a0d31022e9761562ac4599e3988798634c3d44f03893e5d8678bb26c26c2ae7aa1e8182793709d55d271d454c938cd554d104790330c678810cf24443c48cc30a796e13a9188133c2dc689ee3a85549d0b92cc359a61560a312e7a8bb23c699131c61ea344a18e330c5d3952509b0a199e618b912d099554a691739424eaa96e41c22cbf30c668ea172c2853472867a4627eaa9862e466aea20e26c2fd1704b9864885fa261961ca67a4e4a89185c8c33955107d22e41c22ccf0bf12e6183dd550bf2ec2ec4c96e0c3664aba8e2286691724e2e49f0bf20e4888b84d98638ce551456c30d5529e45d150b71ee33c0cd27c4d88a0bb2aad084f8bb1c6c8b2a0ce488fa106334618ca9220a31f4489760f233c7b89127c5d0419a655c9d0174d11c6618b913672861861a5e4dca394f0c34eca889d8c3344345271d525434d9))))))
(br 166
(br 144
(k 8 14 0xe619e4594a24e41c33c9688f44c4bd2b2d41a4950a793634c34ca539427a51cb53342ae6795d18127613e4accd05d99e1967ba6208332d550710fa34b520bb33c9692a10625a4f8bb04199611e5d9ee19a294cf2d4a905a88fa9e898d16640d25489f32c818b36a4624cf11334c759991863c853ce31763dc57caa8aa9275d51f067a6623e45d3d60413e9984f58147cab9421c64f4899671335f427cc54ec13427c5518139422eaa8b705b09f1543998a8f88d1070cf2629694acc97216b4b49d84f88f89f34c65a2e11f34c658e31869f8658e310325c8f069a2e9785551f49c38c5c90113f2027888fa7a22e23e9f92b0d34f4938cb20c38c6598a5b89e9a65baaa2ec718751568f86299612747c9513d0b747ce50bb55c604aa85c9d696a0e2762024ec8f8cb294ba88098a23e27a9d9ca0d245c47ca193d29445d4f1a2b692d33d69)
(k 9 15 0xbb46cf513208b1332a4394c30e516e206618839a64c833c559ea68af28081e428ccf3d47281e4e51869593f1cab5861a060cf16e7a9a21ea32ca9405691722062e233d3f2561328b8b93c412a5141864a8679a27a9711453942958511f28abcaa2554d909d8e5186748810f140c4a854854af23a5710f10f140c30ce5074986958274e5181295172a2b481327292b6044a8b898926618133d172a422e9d94f1d67481ea9ba2e19e8d855d2f30c43c4ba56b4a021811ea5b89189f9511725b90e19e479a29e8679170d11320d144d791720ae9a68f8eb0cb2767b8c308f9a68389d937266679d2a8833c30c9192b122a28a38ea3943dc67972a89b227618651452824669a264f8eb47c47c4d913246678748d33128ba028689b8548b538c5d9331861c62566585ac6728e1c681a3e15347d370d112b21a344cb49c9f040cc343c97071869aa66c8689723a44a8418e31d6548878d90a29a6978a904e87343ccb096a3e93a561b24bd0d2dc2ac2a50d12b09534c869b229e6582e52b4b42dc2cc5daa67a82341f48f08f08f1e4b50479764a95213623c2dc479ea6c8b9344f711f13b434134c5244998a540c32c818f2152968d11453d440c404818912a4690b192359c9791b1565d9a20f72ea68ae22a6548528919ea8182dc9b434879b218a5c8e933d31))
(br 116
(k 7 13 0x87a66a39968a91b0b31969d82ea3e23e1962667b93a2ad2b0f719ea9847ccb09b43d034c433c1cc67a2a2669884351f11f15153c4b99e55d2519612e8b84cd31095996929ee89827a53a2e22e27a54448d4527e8197e19643452d1f22e5b89e847d3d4fc86917262679860818e529c86a3e23e8b8a89ee0a8a3e8190d2fceb)
(br 108
(k 8 14 0x618cf07a9ca4ac5150d0cc9ea554ca9a216e9da5a1ee2be33c2dd1f4b425cbf44c66823d0f07709d344bf0f50ea514b712e11e7b8a799e0c31228f86188b0d3344bf09f17d244cf12b0d146c919eeba8958c320608b2fc61a7e16e1863b89733c22c4acc3236878a79ee17e23c38c9f12316e67846c732a643446c8f3dcd120c27e6990f05590d59c9199e1864b86884e9ea7babe1232d66786796e51c698bf29e4a89f2aa16e48cb32562ea689ee2360cf2549d22a87a66989171171174346582fd2d30c5e48693b2ba53ccf11719e8a833d2d544f1)
(br 84
(k 8 17 0x24a2d43e8eb1c424a89af233417e40d3f04acc13d46297e1dc4789f94e16aa38b732c9d838c4f8539470ba479962dc46d3b34423c2fce313e2d626c3987190223c5f94e1824ba06878928c501f4bf19c5399617e7aa3e17e47ceb09693625a5384f99a11629c9691b038ca71753f24420440d7d13f17e2e9232260e32064893e3383389b2ec5b99e13a2ac17e24495a8e28e559961563444ea762964ed1b2a627e08f2344e9a213a958ab3d4f74c40e66688d89b33c32d1312b23645cf50919363d4bf0bf14e17e5b9d614e19e898389ea2752d026ccf43c4f84f90e25c4c44c52f25a21c4c4cf13151ca712f2dc1a47597e71a022560911d68f8cb0469ea87a7a45c1f489a4214e32c8ba5a33cf1)
(k 9 16 0xd27184ba3616a3988d8e32aa12ea191330c554d11131ee92844d21434669450f70cb0b52fc244cf0cf1967b8a29d64784fc908d147c28a8f99e23e4bc87a063dc514869963988f862a060832d4a5a5a0eb18225c6688aa28a9a4a71a621d618640c47ceb23c668618eb1964bc334a299e39896881a6225aaa898845a5aa29c680807d44d551d690880a5a4f44ec9690314b44c40ceb51424a8f84e97e33d5107d24a68851cc31a61c634c9709b1c65388f8618619c69d96e23e344eb17e28a4b4819150a3314cf4c449440d3133427c51cbf069a2e12ceb24a5f84b986388cd04f8c345ca106694253844d1f0e520cb712f0bb4842fc53890a8e19695832c751a65ba3e256256718d343c27c978a2a1e81a6220617624a45d1307139466a426782749f0cf15347c8d8e322c3d4484eb19a5386788788f28e2ad0312113a4a867871a1e729860cf15627465a7a8ba0214f4fc9d890895a7e9e890862a5e47d031035144ad1511323e3d4a292b45cf11a56907296d4f46687589192f0c321e818b710f34c44ca293b33d3d13d33247d5510d27651433d131993d43449794b3ac28a618eb40d2d4044ac2751321a8a845481a5647c9ead208a28ebc830c30c48cf543c3d4cf40c5989592a9e8aa8b719e0b73acf501f4d309faf26088a33c48a8a1533ac954b422e508979d68a9e249499))))))))
(br 139
(br 103
(br 172
(br 129
(k 9 16 0xee11634c728bb30c30d070bf2444f50106ca7a24aa09632427a83b84851f20e358832bc29a9c8b6a3e4d4928b5a7a48459d3344c5c4cb95728224680a3214722a31492a421765289c8da12d2ec810b1b160d30af2ad8b087b165da7211f4e44e58b2cd350bb21e2744f450c9eb169a91509d0e292846a726c8928bb3442ec4950f464b90711061071c46b10715622c1023585588e4bc710f51721c4bf59c5d8e2106a39632424041c480a5e22d1f1213142ec14a388811ac1c48b50c1cc62d1312e558af1a615e5d8ab90622d1f0699561ac5789c9168388098a24220422c409ea2ed431741252e4830ab41c20e558ba20e484a194f314244a38bb2c64051f1430d1504909192047b119121232a393903ca3213a6c9221163342d5214043d43d4c339412e808712420f28c8494d92e43d4d120c3948a93325e58cbb23d530528d10d34d4b929611e2740f2408d306d2e45949d43c4cc28645a3e4f8594c551d1908c9251ea68a8216714b50d850a5a72c895b0a514b2a4688e516356d2515b48c2ba9c97128e394d2a7a14756d413642d29c92f24e3d449ce519a0e69a8a54054508fb2e2ce1724b51f1074d40af4d49696547ca6a9ec88908b1a0e53d851450cd20e5359150c2425c92d0ada6a23440b227a8579631862941d44a93226a7a84ca5e26aa694502446d2ba9c8d212e1743da428083d57112243c62c53d2324e1eca193b127246a28578c517647cb88b34b597464f1)
(br 123
(k 8 13 0x1190ada4a3bc28a9284e9ea272969660b33d457a321ea59c579760bb3d4a289c9b2a1a4605c90d50c3b97617677a7628a2e4868f50f556c3d896ae24e4d91362a4b32761411727a92d12d4641f4af2ec5ac2ec464814b4b997f11e36423ca09ea1b23d4b9896a3233956898b982ed0f50c3d43654552c4045995615e15e4654313926c59a1a24e28e4886c8559529c857a0217e5da2628a50d3332c13a0f66c8969564351319a14f3648c9212e4156748c509743444c869de1dea181a5432262dc834ecd3)
(br 119
(k 7 16 0x1160ce47c44cf50ab2de9d9372ec4f433a461ea47cbb44c559731164dca185d98648d63058cab4ed570ad8a39864dc46461a3e4591352c1ca2749b9761768985d98699823e5d8a59ca89889a86122418a191626c9992e07714f3a56f1212241a5191192a6998a2a7a2424644888c9761ec30d7111951c2e53927a18669cb1833afe3ba3e27a21a2ad130971222745297213d2e53b364d3)
(k 9 19 0xb38c509d3a44e54507728a5c85987712e9b85750128a4e50d13d0915bc868255631ca749394b41cc0ce9c9720e61dc0ee4a89743419cab4042ac1cc9ca7652ce947c2c61ecc996b1354bcab2420731ac3b89b4dc5cc4b84a8971368092d4341b4909725789e8ab07929e5984a97e4344f4630bf394408558558af25415e4a8399564689d07925c773642fc24a3d496ab62ecb32961760f515e45a46a189e87a92356ca180d657a86286bf8772ec434a1a6e9d85f82e47891922c3c43482e53d24a6c83c53b3d53d24a4e4808d12322bd8b05d0e25d86ca964186894ea183648b1431534f53b2ccc3074a5a1667a8af12312d4ccc326c4ec8684dd531661669d8b993b50d1913b4e42cc5c88a95e7482cd3d12526a5c85c97e6c9a62ce50c748b31392bc62c8c96728616526e6153b24a7493a1162325490113aa285cd3b0bf232a189b9360af4644dab686996878618a38c30c34ec20c5ad132b61563dade27649491ac610d48c9b02f84f85f4e4418e52ac9d8919369995e30e55c23c218968a1a8a2724550d11555c47d630ae23c831570d656cc39562869ba7608f5bcb191f28a16723eb1a1a242a18b196f2865155748c1f4b389d9455ec514b791e2464dd6313b50d130b19b23c451cbf07d11e51458d1f48ca18c58c1ace50d411474649ba665d82ac9c9011065789689d2ec2bd371234342ec8b32c0cd5b4ad94f2c69187352c3345c8919760ce55854c5d93362c559861632e4618b694f2429182ec7744d2d0909151013142ad3521a3b89b8c59372ac2ad530bb4347892a1567295e0bb26e4a85da7a494868c28af14343539113394d934d07))))
(br 154
(k 9 19 0x4dc1f427cb91ca20cab16632c8d8c311358c93853ca91ea1ea2449928626e2fd0315659c618b33d41ea335031724ed1f027d1f29650d03276928a294341d6901f4f51528185d8ada8a23e50c40d074ec2654f5fc1327a90d43d910913a4f113b16347ca3820ae211f64486937514186a19232667a94f604688839130f10893d45993d21a11334481952c49991031ea22668ad21ea26e898d10d12cc3453d36421a12e55a2649ce95041760e6818cb29448caf13728a4351310350460444c81843d4550d650a28f140c7aaba206ad830c89932226a28f55c59909114b10330c5793b6042bcf50619323d4f10548fa868868789030af2ad8116723e7a912c48899d28082ec418ad6a41cc81851d032bc52855a260ab2ec2b4d30bb40c1561ec45976b181ed0320c40c44c7113b2265d93e5c84e89d9a64dc8d8f217659ad21561a615e558d61033c51f13a46c59b12352334a948433447cbb1a63642cc5d8979a611653c5da062ce50c40d9116947d450a7a06579720b9a7649d252020b19d21ee2c669a9653459ade24a2964fd031072464fcb49412bd8b44c44c27e899472aec593b47c59c80a8a558a194f11f61423e81a4a0cd34c5d8c33bc59ca18a39654eca6881a9e839e22c650430c66ae223e53d4d05c4559a6b99451715051343539)
(br 160
(br 145
(k 7 14 0x1d2968af1962c66c98608695e0af3c5672ec0acab13323661a7611b0e6578d3086aca5d88ca8aa7823cbb1327a84dcb290d28a6994b27e49d1313b0d93d42ccb695b15e8c91313b15ea1889a8a7b8478a395b22c286599ee1b26985589b46cef06591b0ce3e84ed6715e3167aa0e0cb29449cf52b6294a29162327a8ad90627265b1608b3d473276132618a98a78f53c56708b2326691e27a28a9290127228a3d5192cd03)
(k 9 18 0x2a432c54afe19629a594bb4644889293d0ea0d238889912b48595192b42b4e9054a423d4b489d9d2b18749ca17611e30c4d89108f2b47aa32176b1815ab3a32314868d21152ed690a2a32548569d22d272b1e1761a23223e84a8d12cc1ea20e61b224785da32c78899d2334d9099a763bc6713b4344ed432a627654c9ba262b4bb09b46c2ec8b13b26629e5149990650c4344f93744ccb0658a29b21b22d8a9a667b8659763064591b0bb4ecb304a9b2176779011d213a5151912e46cc313b086a7646c670d92b425c4f8e22664f45b1072264352d1132bcd30a784048b25c2251b0f116c8f09c91e30c5da0e12e0d64797e0893c48c853d19272a98a194f3648311924a46c4e94332c1528093923659a06528578d308f21a34c19c479ea8987b87ba266586c8af22623222cf5196618839431a68d8478f12862265d88995617541d4513d46c59ca18af32d030f508196a3d56d2ea3349283444491924a5d8669692ac44c6c9a61b22bd1b04ea0e20c41c8f2b624e46d4340d9506919a3d42643d48f1f44518b19a1f44f5672863a45c50d24a4688996d08d51423474aea13ab49961c88c9030d30d924454d0344c46c6993631240c464559b27a88c8929b22327a8cb12e4348d8e930c1a64499a40841c5794318c19631a360cb18d1310728646cc311b1d24b4d315328611e4587897611ea28a1a3628a65a0652a8e17626693893a361666986c8969764342d45d99625aa993744c09726e4da2622669869a365787791333451c25d131452ec9b9ea21a2749b84b81f4a515e419370f71ccbb07346c10d20c2747d44c44ce934c404b34ecb7))
(br 184
(k 9 18 0x8b14750d0314e32c9190d0e66588c97640c494d3176869212725288f156080ad2364a509e94a74a3609ca065284654323c34cef10f1b259aa611e08f0e6274a51568c9221de34c5984584648350c59a062bcf14ec4946a4b493927632d1f21a4f480a8a1e24849691926c514a390d2864e45149e90d36451501101484749191430a54f42950312317628a4f48b3bc14343d192424088c91f2861d28696f236a3a7661854854c8f1568c91513b49454d2112146c2eaa99b220429e2469da32232909e24342069ea8a1e24341de9da329c99a1431232644954529a788d925a25e28657440d3f49423c51cf12765bd2d14b2ba29a5bd3f48d191234f440c388275032ba8ca427a89085b5651ca23262a7211951d2514710248d3d0b3a721395948f0ad94f23d5d11953434c62a7a09d8ce23c9ea46294730ae8d34648114d2b69689e93b1964b52109fa3223296869a7a3446c8a69d24eade09c9472ac25c8f119274232419028185593f2764b44845b52d2ccf71d2a981cc6885d8f748c1c48f4e42a52525aa2834c68a72364a292343513)
(br 166
(k 9 18 0x978e513b1371a60ba5589d8b346d6931210f2a52305bb124dd0d13d10f48ce94047894525a13630c47caf19a0695b4226c0a7a1a60e29e94a335690cd13b13d62d690a7ad28d833452a0254b520695a414ab49235b5990a51a627c5d97290869859a760d32ac77a2626658c1a69b8cb0d35cc15657aca2968fa2628a2e641cab17343444cd317220e78a76a38a281a2a3a2641cab1e222647a060d325a8991f1734349b93d13d43c4ec4d89b99626644cbb41c20e7888388f54d032942768389d85ca3eb689b1962cc7784ed0716626c65ae651423e5acb988f20e559530692e4a28cb44c1968985797254d3d0314af41c65a6e9189186594f2bc9387487b44c294b30b33345c8898bb19a4d8a291f083294598b51ca254d32dd391131a612e8189c8578cd34c115030f5404ab21e434788618f50d316540c9f0d08f111430c950898fa3a8b52ec40c898bb2448110713b44c8785da062764e481855a262443c5011758f0d31861de21e659434ec32c15657a724849b8b79374ec7aa26059d1318647d451ea22a06a386989d9532ec13669a722de4ec9693d2b63d4b2a2623e1025d88f93d4e4594f140c50c11e669690f113a81b421e2cc81a4b91e290a8e19a2b6598418339e2b4a1e15210625c578e63c454d2126e8094a1362266587aa1e1454ecd309d9a65d89d94f24e3d42ed1354cb711f1ee4f46648696f316c495b3322deb29736aca188f9ea575470baa423d4aea0216d27a809432762caa2b221762ca5ccb3a8e4f44ed4326ec689b8ab90359cb9847ccd1321d44aada4ec23e5956d5153948d19)
(k 9 16 0xa9081a864dc2e45a4e944ca2839474b0214a5c80da5ca0e40d235b44dc2d4b6a2647cd11732ce2ac65a2691891a3e50c2daa394314aa2857a6e26e5ba029c90d12f26e0e64dd6711b1125a4528a923c14ab4a860e5332a285ca4e1a63943ba26156548478b9345391451ca6c84dd0f3a53d0cc880aba5b415666b0a9c8f522a788a993713b16943c5a41122a46711e5292340cf10a511a1b431669889a064ec28e3c4d8b0ab19374e4868812e42e45590334430c44d693a5250558a9a262c65c91f26e9c8c29e296847c9e9a22d4928f503c89d1ee4054514549c5152d1eacc896822a8a664d490121e7889e82a5035144f489854a8a188a293227a809256842029e85d90f4942a469a8a13b49428640c479014f462d0f51428a69a2622840c7889d49c9d91323e1f47513b3d56912516d16e1132dc6d0d91f4455142dc5d6941f4315451222d8998c32264ec26650d4527653cbb0812763c43890d43c4f5012942fe43c4ecbb4b454cb7a7a2e4294715ac53c49c8985d90f4cd450a2a1ea5b1e157204f51451454f52364444c1f44889b15e30cab052a2622647aa61a62bd371132e414aa988f4ec206939e20f72eccc8a91a6295454e519))))))
(br 97
(br 119
(k 9 18 0xe528a08d2ec1327298a5c82bd232ac2bd0d4e47882bc3053b51c34c23d4b1d62bd1f1531e223ea298d2b6ab88f88f97643c579ea2729ea3208f11f5a42d234a7ab789ca32147464f103b9762dc918d32e521022ce90e915551cf113a0bb3c4b95a4868998959762ac5745bd550b95341765ca8a8f85c94551c5cc5f8af4345a4f14e5350f52ba4cc5753d15347c86819c435352a63147d2bc284b528a244394e421ea68af2662445d85226a2329ca427aa6a4944ed19266125285393c49e89d91f2564d44ad395bc3c411eae93d465530509e2a284e51943469047a32494b49151a224ab789d2425147902668696a3d51913a2ea4ccf12aa0d34e5250f145413a8ca7a0b51ea1d81dcf127a3d45708b2ac4ea6a27219cd126424a2723c53b2ae488c10959e22ac868bf1394649e95e1e24348b3a5710e503a8f20ee1e4715bc6884783384f4af2acd14e45bc68927274a983ca8a4341a62ec41d3b23e9c83c9ea11f34cd12e44cc2c62453b1ea17651d1f13b43d450418f22bc2bc9d02a91e2dc579760ee24c8f8af2455309117651d0d4642ec20e9a8f5242998515334642ba4ed1911949ca293918a50caa88ca1aa38aa8aa9328a848826c690ee3d4671a60d34ecbb2e4f107890d156578338af55c2bc911251354cc49d0d2b621a8c893a7a9d88b0eb13d2445783ba728f9d2ac822ceb0f10ab4e493883a661334e55312122a49c9e8e923c49d192bc1213c4479331392c68684ca2a578ee0bb3c4478b49822643c4af133464f50ac8992723a4f104948f2865daa62b63c4eb11608f3ac3388b1e2408898af2ac3ad4555c0bb464aca7a56c9c8264204e94f43a525272b7899a8a3c44cc5d8ada325bd0d4ed41)
(br 117
(k 8 15 0x464484ac820d2b4651f08f12605f3a48ca562448f96629a12e9a959564418ad1762e52105dab26889a897ab24849f9e211f2ed190f105f2ad390830951a2ac89c94a2048f04715624c106408be25e4b88188123c57ca395b22c51d3f505070acaaa1d20913a48f1823444fc285714853d13d0e5564f509fa728689f89e89723caca3226a4e52b0b9232242ac8e91192447284a85c96633472a728f94e25623212d2722fabe9e89788c8e94ac2cd731ac46459ab60be9f89f89e982538608b31ea47890895a326582323a92a28251c959592045d88b41cb7047cab4e44e8839d21d28d841c47ade1569c84ba36908a089c959234688959ca8688f90d46408f2ac4ba0ea9820c8b3c4af)
(br 129
(k 9 18 0xbb1ac9f8931024d4a39230a696d27a0cd3456548c26651d5708119cab033956b9851c4989e24a28e90aae25a4e4a2a4623627a918ceaf89d840956978b6a7e4785d8ad8cb1022781168ca8a54d2327e15b246458919761ac8f08f2ad1f1071211155044853d27e4cca6a325044cc808794842662ed19276bf88ca7e8985d8e54948f159099a32484bb077244728a2a028f8478e511f2ec8385583ba3e0ba2948f13544d014bc03923d0123e598478f11d224e8092113f232a0852a5e0788ea9982e53d5fc56d2124a20297ab24d92e13359c6588743c27e9e89790712f494b923213d27252c65b168f90f1590ab14b0b94f559272c591e20233447c839a61222ce729b223ead834d5921e8ca8a2e6494464a593959c1229f8ad56c9790f3c44bc929352421e29fa365384648b20e28e484918ee4d405d8ee27e2be4fd1f23c33b160688954bc8face4ec9fa0eac88f8c59631dd3511351cab08fa263162328989ca0e47851cab5cc47c83ab60f61228395b07a956479131ad5307b29c4f45c4a6ace56d1b13312326a9c95b11b244a390f32caf02750124e9e9450ab08f515390a994523c2755b0aea08838a2aae2028d8e608f136274a2a3246c4ccb294112278858d253a45c86585a9369c94a2c61d29e91324a2724f4ada3e2b622d454d427a8d8bf8aba7a1ca404484b91e2ad89ea364590f24c3c42ac22c5d0ab5fc91092ae61d42456758c2da3a92552c41cbfab627a25a5049c91e28a929ca0ba1363c48f091aa6458788921163c47312326a4e823d5b11f26a4594b51412323c9795e2744595680822c11e96a32c594b43c2bc3a8a292243ccb564bf)
(k 8 14 0x5645389ca765142765390ea182d25b9194046c9394ac24c9b0968498a98f6bd89b5649591b093514bf0af4b499a4a4b56525612a4353913f26c5bc484f112b4344da8225e272464af2ed6326a0d95945956916940419d39013c8111f345654644045b91f1234654d514364344af23e2f627478a661471dcab09725e12a274b1846a1a5797615622c8f89b1769184589b1022ad535641569193b04a95e15e4ea6627e4cc8ca1a0af434670af22c48480a3665a0e03bade554af28a0d612e8f8484a14ac3d89b4bc25d3f09747c5f08c92e27e5c8f10971595151f0fc47c16e1f9074fc7704d49716eb2897896a7e5bd3d20251c8707706b0cd1dcab12b20c2b28692e2b21ac4e50d2ec0d25d93a2ca28e929e2578808b90b947c434a294b2742bc459e25f9a623d13))))
(br 117
(k 8 17 0x11c8918a1323e84495923c12644b5226a1129e8e55a4598a909f83498a4583499a067314af4e42b210234a6e09f5a47aaa6a08a0a6e55427c1ccbb564890698d24e847844a6e54ca908909a912a3a360695c4a10af11254c285374e43d434ca69ca27cb948423c5c8b315b13926e89877aa648cbb0af93f1ac478b32b44f857a5624628ab385d9391a63e8959452cc49c9ca1a2e62bca284f8bb15a7a96525aa987a9727b82e247847aca2056f13a2ca505530cb4dc5c865865acaa2854d715653308f2822e4b28978af4acc546413e3984e4734dc1ca9b98203495a6986093e4e826c72a8256419d390c12b24fa1a27a4784e8730ac91a11693a1a23ccb04b481394c512f27256422ce513915e62972748608d30224c14cc41cd3554ad86083048927c5649517220e698a10891a644c7a8cea38a398a18a18ab28b28ce34c99a7219a4ec7a8a38b94b4ad0239de266478ad13326c358a12ecf1)
(br 123
(k 9 15 0xa6886a6a1010e53454d11311323d53069a9a15f534226b29a2398399b2a28b28869160d35949308b2cc44c9b2e41b24690d1ca334579274d539049ccb05caca69a724d4e91536449c9a632c4d865a4e3d453c7a82f9531cc4789d44c34c17e89a565c89583352b5144ac669a609594a334d353c1532cd2b1727a85988f49c4accb16b2ce2b6595532e61ea2bcb90cb275135351905d8d31962e447c898b94ed4d14f46d210cd434a59631661ea9193323c4087a921274235130909ea12b4649ca26242464bb13b34d53066a72052c733445da72898f55145549094546d71065a762cc918554811672b65984797609f2cd2b1a6a98408d30b31a64b8cb08910245847976a28598338d344c5d89d9451193d4579960bb5149b2744ac929011660fa23c599521666ca3610623c598364b30a51ea9593b1a61065daa616632c5d83a97e308aa846a024951b1cc2265785794a2262953b1531a44e489b022264e452a8a23266a1aa0856d3b28a11a514cb0cb4344d8b9a961de25aa791954c5c8468a994513615322c4d9ea2325c92748cb311aa09192722726c9271011b24786c840a324e847c9aa0215e9c8599b2868458671365c84982346732c5c8bb62c2fc20c930af1ec0da41976a9a261b23342b68caa62264e83388332c5ca6609d47c20d5311f0a74ec2f9721b25985c97e08d5148699628a1a44e4d908d32d1334d59)
(k 9 18 0x29643447d6f1412428d8aa88b4fc2029fa2613b19a3989b0a0a7e89a662364049091927211aac8468e62328695e0734e49e88fa3211f54c106a995e32c2824f49084aad25796546c5054b53c20c20c8ca8a232232a2939256b2810ea59330be41ab25c8a796329a06b2bd5911f1dc5148c95932ccd0a9a72594b88e92320459722cd531734cc5d8cb56446c2bd370af0a54352b1192e44345c94e2de4cc8a9669d89989c93d2b25ca8a0772e41dd011961968c8464934345999a8782ed190e64cc8f82648f8e61f425ca51426c84e51f27e8082f88c93e23e25c4f8338d62ec730974ccc385649ca3e404a581ccad1ac99a7e0ee27caf4dc28e9f8bf12114520d1f0ac8bd94b4e51f09751c9991919c20caf2e42bc20c1ec771669d88b0d628e5d85988c9022ecd917127652ca28b3059571114339161843b8b35745c4af12a9c84a9714b45544aa428f835a66788a28398ea2020ea2bc5caaa7892b035a7e1165c95a27c2846c8af23e2b44f92e23e27c3b88c95e5d93a0ac91a8f857a721124ac6b0892ec25c9ca6614b15e2b29fa3e272998ee2726c8b94351334c29e4f4a39332bc46cf514212109d4cc9713927a13e909332bc8d90f24c3641b2a59162827a86088b4ec1362d86758c25c55d1f2c68986096312e26d330d90ce4845ca365988d89313b20c4cc23c933341069d8fa1064cc2364dc3e8359026ca765287a93623621e24c23c7890d20c9ba763d44345051b53c4dc1067888f2669d89d564af0d111b3648ca562be1392c6358773c43384b9020a0a4a4849c9e24189d033ac611e608608408ce4183d88361c3c48c92e275450d9435132ecef)))))
(br 103
(br 151
(br 154
(br 129
(k 9 17 0x8687310d30c49c619e2286a28868d31465986987892225c4f8af2e443c518989732bc2a4bf1a67186982e50d0fab986c94120220271871a42bc878a7a2ea2e457a622024845c93115ea182e5732be34cb310d2624f441d4311347c28c29a9e1dc50ca717313153c5c90f15a2b29e966bd8f62422f2a785a4f10ad4852520230c2cc43cd9143404f512313a15a5c9530a738d3152c4f4899210d91522bd311ca51d1b0ae85dd39544b927a50c8994f28a2d5392362757907d5a417290ab250407d2e54f24a4f4a185c8cd28a449e20928089290f2a44cc47cc30b94942e4bf3644942bcb91b2989761215fc4944049ca0e1011071f5131b2bcae60a940492941272868bc9661ea0b1b5278ab21e2a88a29134e429c4b9471512269caf21ea90825c578ea808a88a8ab22a2789574951f0d90a715a3c4a3a3e0a7545791512cca087aa029e85f83394e19a54872ad20fa1866cab21b2ba84b97207d38caf4c4ab)
(k 9 20 0x66966039a6291a1e53c998999de2ac618879310cd4349c90138c2461ac344838894345489393e25c530b4a0e4aa2620ea794311b14141d3709c8868b79568093144c41c5593748ca18d32362f848c61a0e0b92025d8e91392aca093144c8d8eeb989191b29c44c98891ab609ca2627280891913565731574c49395615743d1b38c13e838d126e4048a835a4e1869190d04e8bb3450f10f29c7b91b0ab0d30ab505131071ac3450f23671aca578918619d25e4a18b39452a64dc5c8a085ca7268a2624e7b8a7a420b927268a1e24e5140bb1cc558439c6bc855ae289a020d144d1b09512710144c5653929e3e8548c313aa289c94a2b25ca1a9688982ace92723bca995b34c50c13e2ccd31a24049ca2648c2d57b2ecab82ed7b41c3bc345590ab27289891913544908699e299813158caf2ac4c4d32ae718718689de22674871a423c51b47c34c102699530bb2e45ad3702e8f62043a8730ee55a2605f9762ad1348c2fc44c7491f26269a361de12a5da1a262434f70991134945d8598568b32e4d11230b346ca713d11b0d68984889d12e5f86890d27a53986879b20e31251c650c9ba968791f0c341c12238c4ba025580e6808911722826c8d61b2404ab44cf5))
(br 172
(br 129
(k 9 17 0x39828cc34346987a8c33c42444e4879a64041226190e27d451130a5434b30339224e44f9720e6152338871250910ba2395e2cc2bcd30d128ce30b327a41c61c8784f0b913a27c6711c0d6618a75cc3c47294616615713a59a2a1d423ce521e2da2a4c49090d1de50c8f8b921e53c970531de53c21cb311215e839a62c621c6185390d1e2518518838a314e71a1e0ee27c5b15e15e27cd31450cd434435871c657c699661ca43c975ac7b0630732fc6988f101262494689662626186192e0b32429290117d10f38ca9a62166186538e328e8f8b610f2744847a9c64c46195328c454a290f12149447cc30e31a229c6188f4c434cb91ac17249478a3e4c4a194f20e3da962622fa28c78868aa634d67068a2686889853a1a14e69a9e27a778788d30869464b90f14e49d431150d151490827c9cafa5c8a1a1e0a745468a1a59821ea98b2a1a2394b41c202899311010b6908d302d9654050d12552ce34ec1a45487504ca8e29cd911514e9e9b228e898e311241c910691b2a0849cb8a7a1234f493a8e0a71d50d13e788578ae9724c41cc4c9b2262518a916a9c8a286c8ea2d44c4f524a6882cea8a4a4e444c688af4f42cc89a622ce8386184c88914ea3a1a7284485a93e22a9ca4212722672861946334254af10d0da3347d1393445a87288989ca3e579128095624a266274b915e16719c4cd2710e14c4e436513202282869311dc4488691541c4c48a8b921aa788093959454c9894521a928fa11e1b44a92117212e298ef06c92a2944888f0a292541d2311f25c7708f0a52e4809311e29e9861521244c4691125a823c8721a10e9d9310af12a21c4089d44c2342ac9512e23c4e98624a274b9344bb)
(k 9 22 0x26c6d057a1a4b44353b27c27d5d10d2545cc4c53b25a7284a8319ca4fcd90d92cc2a41ed3713a24a5c81ed130d6a99310af50cbb2762269181ec9d1762bcc315328cd10a314e728262ae9ca6983646995b1462ec30d6550c1b2a18a72b69184dca74ec30c30c689b22bcb99650c34b46dd252020d12bcb508a9361ec9d8a32651343415b49486a324e4394d103baba1a29684e9862e699a760e54ec4d10d173132a98d109d3944dc86a766c8518cd115274f516726eab96687921028a968b923e4ecbb1eab384ec9c9560ab2ed1313930caf12528c2665784e5131132aca314b34c23cbb3944cc91854d1f34c30cf548447c1865da86156186514929761ca4b4d916347d2310f1569da1a8388c8ad854d5b25a2a626d732cc56cab26e14683a4627e434909a60d115e2d5231234b4bb07311e41d3b3dc4dca18d309716734d130d34842ec7b8349a6868938339a66185d96630e232a5844d872ec2793305c97652c6709f1394dc53886853972339a61a62ec9747c12709b48d155cc41cd30cd4349d899a3e0d11631f4bb0868fa2ac4c9a609b4344e8ab28d1336422a7b9ea0339669985cd6317e544728970c34ecbb55cef11f09b06721a5595e34c12121a5589b27641caf09ba3e41ca308fa766993e21a5953909d9de47c9f9222460a34ed0739446498815e729a29c95d13134c4fc730ab1460d11ca5595e93a261211234fcb195706327e9395e27651a02072ab61ec9ca5a25a2949294526c39456cc59a2b2858c9f09b59c9f8b3b160d61a22daa613259aae16a26c728b33d43d54b43ce3))
(br 160
(k 9 19 0x2764b50d13e51c9b851c80a1a07aa8e15e5ba7e4ccaea262cc13944caf3444ec2bd3f49ce31ca1ea908578514772ac5d94534423cd91021694b46c92a1464353b09dac628a9393eb38594d11274b46cb321567a8b9857a1a21a9d8d92a42bca78d928a4ec7a9ca29e3d52141c26e24430c4047319a2bc770774ec344869214b42763b966718d946c1dc23c919761a21a24dd2321a4cc9f93634c83848c46d311dc464f50e5364b33dc24446ccd0911131f4668c30c33a4810771865285996e12e1dc71aae0b323c1a28a9192044ecf10911a617e5d8a346c0ea20491226559b21c61195c42ac44ac6394a30ab3dc4b9ea77859d0724a12e989431660b32ac8da2a224225210994343340fa455312a42a52107d3643d43e9a20a927c5691240815623d012621522250d068a1a5da2641c59c44d012624f4a1830c994351514f21a9094b11329e8da8e0b6ace16744d0d165226bca8e9c871809647a365f82fc6b2cc578970ad1122363e8448e26985488928c44c4347d10d494908b60d62fc19c5b15a0ee3649705b28cbb29441c80857a1a15162c839474f42a4578bf4c4a5877a3620e55c2cc69a362bd4f17317e2e68385f8b353cbb48d03)
(br 184
(k 9 15 0x6c9313944fd3b16616e25d0d0d94b42cc61ae648c2bd1b0a6a36aba624b420296a8a28610d5cc5b853ab6344b34ec2362628684d93a5793a9ca1a46c4353b0b72cc770549a2176809394b4344274950973942dcb313128e869b289a1e2623c44ec9fa327a8494335332cc5d8d306c92533448caf2861233453125a2427a9367b825ce516651d1f09884ed0d47c2464aa42578578f528c464d31192664c4262579a21ca69a2628a44c51c4e4a70d159444d2d2bc15ead8cd28a12d1312bc5d1632649b55c1668c9ea1474b47b2968790f2423b8969ca2628697327e232b28868d12bc1529891919a53cb32760ee8fa36718998e305d4929a68c869a263dc2ac69a369d88d9230359a62ec5994a21c2ecab93130c30d4516323634c999390a927268a268f88d89193609b2ec5182dc7d10e8a89992e8984b84b97622a5199a09d4c42ed5128a4f4a53642265188c8ab3dcf53bc2a430c528a3a269c890ad20f2a881229c85ac7951c5143c8b54f44d1ea12e2ec5a8af13a2446909c91e25c48af213e11a29caf12544c454728be98a2c6134b52442d49294a13e52a4a2bc488b512e29c692a53104ea8a4c81c44c44c4a51f4369521524b8688a723419a538a30873445a8a285fa36618f21861f4578f5265011450cd022a8a3e9322940ab5e52528e4f4f507a9452024c8d228e04797627d251a49c901242b489d8a2a9e549e20538d115d310cd1e29e94321e27a5143aa3e44c1a298a9a2628689e8a3a264c45289d8a3a2648d454e4514918f51ca4e55136503)
(br 178
(k 8 13 0x43c4951305a952809510b3af689a8e8ca0e2467b8545190c33d50f0755e42a68cad225a25a3e85da8a3d50134449c294a6a1e53c11f515010a52022023a9454b57924a86889871ada43c6c91559c9f8b3a8a2d4d12ba9c8688a5aa23644053d08f0af2ac14a899c69c90d3942ec92858d2543c1b459c5b5131454f4d115d23e78a7249ca2af25349e85ad4516b4b49e8ba23e28e89a7205d5157d0e507d27a5494a1274e5234043442fcf136462c43c928b5a8a5f4a39a24b42e4a28f53c447d3954503)
(k 9 17 0x19a8692120661933099232ba840c95266a2830d213944e44e5212d44048c8b553c26cd118a394a91721de74890ad23c4a88d113b0bb30ca78d12ae8c85d5193648125a077a32409ea24e21a8988795d2862429997609740d1b1ea20e3bc40d1324269886899266484689362060c60d64f88f946a58578f525a3449b0f52cead84b49b1ece30939c63bc1c6989a623e3d5130f524e44cae93140c4c440c4c4af44c4d85d9723d48d9a22da9995615e41ca585d887a0e52c90a0646cad8578f538c34486881a028f85d9390ce7786990f2f6a1871a5a61a8e1723a47892105d8d911e28c7d1193d55d0911760ee5784d87d28c2762391e0ee4b9860e91f44e4f111b4c417677a3240490a9e0fa272224a32421c43b8464a327230c8f0892ecb52944cc779070988aea6e87887ab647ca78ef46c15e5d8b323e4b47aa262424344c88996a1f4d31272263948f857a8e55c4e52d0af226808729ea7196e20243c8391f09694543c518d310d10f26639aae2327a93615753c998d113f3d4af0778f5202ad94b1ee03b95e3d55b0e615e4d8d338c3d45cd451513950f16c4c50302bce3072966ad93729eab8d91de1663bcb9a064b51b12d0d925a938d49ca2724dd451035b44e44e4c31031f42bcd108d51d311ea0af2269c877a624847bac6186345012ac40c908e509b30c1f54f1313444c48f90d13140c40cd925a3c4a8a8a17947cb52ed23))))))
(br 154
(br 135
(k 8 14 0x1f43c986514624ac8a344c4ecd120650c43495564344598a7196408938732064e8ac90d5c44ed1b36415a5d815122c6740cd92e451456447d0311f5148997224e514e34e471ae255ca916a30d4d0a92d6a2832cb5b32ae856aa216347c7a91b07d32d7914d2a250caf14504ea8a7a8a915e2ae818f22e240c1dcb912aac82dc8b09129c46c7708b274434b790614321a538f718155c5b8e620622cb93653107d1430acace55ce35c42243d4e32542555310d40d010ac9391734eca8a3e49454420ec384a996ac8c3a72b389e93b12a3d5431671b25643b84aa7a4e41dca95c43d422d73514f1)
(k 9 24 0x5143c499059a26236a08a7a0628a8f83dc914c4868f13642066c8f156446c789132a412277848a26748514644929e214e98a0643434d130e92627b898865a267193e13140c55c3b9b246c1527ba265d89386584348b3645794e5046715b06722c5589e93132c5650d49c24eb5845ab62acef12724aaf878a7e08761d1f03989890d22d5b15b47cb989295629e47ccb55d0311f28c18753c9f91f40cd311f13d24281a2a0a34dc19d5b0d949c36469a962dc65a2603393147c19d4f40cb38b726e5d856c1666c9563a5130b31567a9370ab4c45d9ee14624e29d032ae4dc2bc9286c8af4c4f746d630ef0f70264929b27b87ba7e47cab24e32c49c3e91f1a67187797289824a338c328a8f92711f3bd0302ad134b427c969721a62765284593b16a34cc3099a3e34d450bb44c7718b2f256c29aac9275cc618ac9162ce9d8aca865788f9592764950308995912222c78ace28a5e47d32d074e41469884387725a10e1464c9b28984c51b116528438748ee8387798611250caf090a267a8838e347c49c20c49cd910e5993920e2628fa067285789d92730c41c9107d3d49893f23e0fa2ae83a6e2760fa558af0f54c4a19ee27641c6182767b9072ac3a52d44c122558bb3d444d1f07aa2641d531cc47c9e8ad94f54d0310314f2bc2ec5190316a9d86249110723e449593d42655d10730cf112722620661a1a1521964593f09b9271f4a1893a6253c4a822d272ac1553f2bc4ecd338d01))
(br 172
(br 119
(k 8 15 0x28e58c9c88c9229d8eaba89d869a32435250a321ac08c51133948a8b611922c998699072261a671841c8b14e55a761567b89b1a441c8f84dd3b12241cd30d319c7b89b1dc22c26e8fac61dc998f75cc28c16c5589287d1324da2647c49d0d09b1a62ac5c9274544ec670cd22cd90ab07b93e52ca307951c0f751d1927e458a59ca7a8338ba8f51d47287a9661ca47829c3b2ce10619c16cb323c51c72a0e9d828c47851a8e2d90752c10e59848ad630c698a59461a68389627653c929224e472ace1723b88716311ed3ab64eca788751cc984794714c4344e4f128c34e4c4868ce51c56c8c93d23c51ca349c23c868e50b94e41a4c541c8b04598616c54848a4e1167a893946272838b92ad03)
(br 129
(k 9 17 0xbe95321a16a7885c9212a23c47292122c116baa021ca5da4ead85c8f155c19c8095b62c3c4aba962ce55c5f57108a8b951d0d10d4053b10d0334a30ce2b6b1a1a27a19a8698b23c33421a528ce5c94522c43cab88f04791693828d0f1a751d5b13b4fc28e8688693129623d011932e54f28a2d8ab93f2aca710d1674f43d45c57d0a5434938b91caa784045d9391ca272a289c94e93ab616728c28ca70ee55d0f0688f11eab390121a2e28c9574fcb30514a991e938a7aae0ceb382e48f14519cbb022c8f14519d272acbf0ab85c8a39ea0ee579561562cc5b19c29855cb31561e22a4404cd16c6191e14b3c4a98ab28c17453c5785990e20c6708328c28aaf85b06720c7891e5d814f65c672c626251ace18b65cb58ee0f258c43a8e2c61795159755c1a655d6310e539168f83e8d11450f159c2746c8529462bc61a1a9d8d3057a8e4846293906295e4a9451473d49284c9ca5589292d27210643c8096359c40430d3913b51c61ca0ac60816452714e55c8f09eac64942e53947c294504a2ac643c4a89da4a3950d10128e39430d393148b0f517249451c8fa8a14129e4947d4341f41d48f1022543b98628211e4192558c664484b1a1a32e58d791972c68f91618611e928830c343430d79139077434bc8a088f20c8b5f4bb41c3d44fc6890124259c8f053d7551c538a3a1e13a93a6213a4fca796631453c8f90f14e1012c66194f41d8b0a91b24942951f0bb4654514721e4c45cca6a4e2329f9454343140ea47986254244b51071f430d450c328a438bc90121a47c8c95e18a2bd4f06913f464f53c4cb)
(br 113
(k 8 15 0xb50912a44e8969ca28e29c4b19a294b2a02147484a7a962329384052719a1ca96a1a28e52d1f10d1ca839161e219a8684ed0d1214056f1212a42a4d11431574848fa721522ae9c9ca20239455c9da421caa983953143421aa192110d2f653a8e938808550c5b0e23e3d579282a388c91327a47ca1986186b8880a729f95e1192bc908b8a3e9989f8af13f4e421a484af19a15e5a87aa968084f9394cc7305d5211663953b1216041ca9fa1a27251d2d12121a8389ca3e6989f82bd431ea41c4c9160d324e1a253a861dc9690726c4e4928548af1a249449c8b12552c22cb310d1cc5d14524a404988e2ab88f872a621a2928b613155c22d1f1ea56c578ce0714e4435011e21252a53132d0f)
(k 9 16 0x26d4709b4dd392962ece509b13e4fc5ac7707727e5ba1a1324fcb312d0e94f49c95750cd91460ee4c88b364b712d3a4b354c809314f496ab640ae2928929722752512554c9eb0a2b6b28b51532541665da8a688748d10ee4c449c9d3944fc9e8a93c42624d874a2a09b51ca1a4a24ac289f93124a5f84d8599caa6826413a52a4a29ce9186a284048b16a494890ad9ca15150d250e52ba2d4bea62514d14350f0b525a908ab62cb795311e558eaa987905d8ea4e8d9594bd847b0a2a64a859d253d430d450af2ea2862ec9985188b23cf519611e9689698a9089295312d484a903d53d22c3a4991535041ea4ca022829c8458a315e909250419562867a87a91e689ca15628c4589d85798615e65ac649c7286c8908a8a323a8a508c877295850a55145ac9504595e294e52ec2041dcc30929766c9a60cb514728a3a4a87a1a838749411b240455d1926e08c9ea5cc968d90f525a4596641d530f50f53167a97d15e8c95b1574dc83850cf56048b0b51433d53b0b54cc96a420d9171494b30b32a4504af1250ea1b45789d15215e8c9761ea16c4856d1b224aa087a95e282b294607744cb53441212744087a8a323d071011ea558b326243c4b42a49ca4a27626e4d9a211e5a83388f2ed13394f7))))
(br 160
(k 9 23 0x4f5731454641464ec8f04c87d15259aae1e2232c58992ae1e259ace2ca3948f2024588713e11e5196b49c0ce3d48c9661ea7897612708f5c480a322241f4d920c57a9e1322ec7a8832eaa382cc1f420d19166364f553c868364f559c2a4ba8b3a9e55d3113128e40451d3d07d1661529889516a28e7a94553c2ac53cf159d2732c5cc11e938b8931514a9a9e4342a69390d59cbf40c485371250b792d6044045d9ea16a1cc6c8969ea3eace51454d430a9a4e2ce7a9ca2962263d4156a994549cd11764f8a98579ca5480bb2252d2ae4781eabca8ea19191ca4e4294c54840bb53cc095e17630c7d28a1652ec72a761472bc9b13b0d246461874a8a52a1a073156be8559ea112254f108354c2ec4654505d8b1916a79532ce12255a4e2322a49ca760962ac2648b176176bc9ea478c59831195d449453c735e4272b688caea5e4b2ace1b27a8fa15e15e3954f16551c2ecc328a86a068381ea8cace49c8090d12521a5f8868a3a3259ccb1572f223680893b161ea3948c90159c86a9e156899374fc4ec8c9371ea3648087a8968b890113258cf52cc1669695216644cd915ea985984d94622c27d3b089a5a3d4bb089a6e54caf15d46cd103649b0771b25288746c41d272762bc7a9ca24e2ce23c5b5191667a93b236909ee1ea15e788728b321a132809311eac48434af127224899311eabc8a38a395e46c51c9f10d2367285297523625432cb5404a90d10d144c2da89943485390aba72272658ab93724e9d893865abaa3822c4fa8e7a85789f9ea27e5485a9a280a3271822c6907734c2b4cd08b16c6245c5192442aca914526e1028a8f10991270774c4e50912b51b091146559b227651c4f5270a291e28c939221254e451893945464c314f2ce49ccd06717551d3140c244bc8459371e22acd914715a244890c491e0ce0ce5188b5c5193d4ef)
(br 184
(br 123
(k 6 13 0x4ec1520d23989b1dd2d1d21166c93b46c57a623d44ec2d5314043d41b2998f515e15e5a8d14c5190929ca24a3653f09891eae892a8a4844b55303947793b26490956b587a8af28a2623649d34513)
(k 9 18 0x298ee28c254204e519c4848703ea1a5b830c529b227a9d94509d09b1b26c9471765147743454855c5f9ca1ca59a360953644e865a8a28c136a295268a620fa5149913115723e0a5434cb0cb4f5453a42e69d8968f554c8a90d10d4c50113d13f14d364f5276434f1059d1354d3943c3c446c3c53b19627a46cb353c878a58cb47c1ea1e23349da7e4c48f14f2623d4cb02653d3c42cd3b2724c44c57d13b4343d46593121a2fcc319d67041a9e0d953cb31451863d4988988f51972cd4f1dc28a4c54f07730ccb0f10a8a9e8c8f514f40446d3121a33854443492a62a7933272ad834539202464a78a788b2a630d3121a1ea78a3e2760b34ec92a9e47ca28ada7243aae23232e9e88d8489222054515e9883e9e23141e45491923c1b2988a54354f04fd3d266544f125a4ec9890d59c4ed390f521a196a2a1e12d3d429434d31514618af21a8f94e08c91e4c4a30a92ec45847a3608f4ec968a7a6229e2bc83272ad82ed4f5cc18623c6715b28d670f505d9e2a294f14f4c51f04e857a1a988f110e2fa2628698646c29e98a8a08f464f532d4740c1e25144ec66a1a4c89ea0211b52d3124207908fa6272af24fc668869e2484690cd27614701dc9b0e287aae7294f2a69882bd3110e8f84c4d144c9095228a44c7292116d19a9fa7210d2864948f85cd510735353f14746d3b0a396a314baa6228e8989f9570a3a7e579ea8c9c611f52c51cf52c623213a4cc294f13644351f1565185b90d28a9d89d88f8773a428e4953b29e28d1911321a454d934c14e514d90d92dc3ba3619a51420c478a33d43348706730c06723c53ace43419d474ec27e478a28ce28c8689613d28e7889ea324843c53b27216319d310674344647a87714e47847c6728ea291614e11e4ed472ac19a2954f27621d1b40cef))
(br 178
(k 9 15 0xe5206206479ca1b4688af26459ca911b50c4dce90e30bc952818579a21131e4605993941c6b39790f140c44d5327ec483e8c33a52d1470a562443c8191353466a1a4544ec9689fa4a24a34434515033a8e20eb18579a244d0d2e415e5c8f202ad153459924a20651466a1a10351c6897239499040d251254dca28e521e44d0d11326eb38a2a866c81f45291314543d0d0c3394e95443dc2d4368a918661d1321e15644c9b8579131162a4e311322a5c9a20d344c38d0f574a28454d124e0af34474a26a988384ca2630c574a19c615e559ca28a2e439456c83a7a27ac591e0f156d010b90f1404c517d0ab08f3c52759c34c515631e28f8ab85f5074eca9a4a81a721a29393b29e28a868a9081a8a6887894b206a889e9a61a249ce312744c44cf751c51432d4703e8a509daa23aa1a2766450310328a2449ea4e838a8a263dcbb0f71c65b4a289d9451e2545034e41864e5030f11a2574a9a4e1c6898f540519)
(k 9 19 0x5b4e51133125e42a53d404a28b91450a1a76728a2ac6334d9030c41ca3845a1ea2a1a44d513a4071a26bc91b2a680999172364186729013a52d13d28a28a6c8bca02206969e214f2942249e84494a4b5891893343c83348f152348529721812bc8192d664a1a42a78ef20639448440d4f31aab88690f15740d3304d8ee1ca71aba11e0d2458952065a8ae8bea064888d85a8cb43c394af23e29e49cb3a06cc84d8af3443dc2454710328a5d90121e1361c6a79cac48b18ef0c5434908d12e43bc51d030b543c295010ab936728b91ea3c880830d0309d11e8f88d936728cb15e0e555c43caf0af40d0d1a21ca9685288088b314a28b517609551462a1e0be25a3c87111a1a422c4695e11e489ca548435472e4514f55e409547c8784aa4e13aa38ba9452a5031a23bc3bd0d09d09d1568191b04da3677881906728f736444c879d29882de868a516a54490a0e15e7b8f513d13d49d031572da1995b4c696a186628b6b0a186485431321132d4b69a25745bcaea9e2e6434778528cd1868195d514574a79313d40f53c55d1524c4689435e54707ba7e1511675f54740c9104fcf519aae854ada4ec4fcaea9e30c29462a42345014644648393713627647caf09944c57438c0d289aba9f8599864cc23278a06528b69133443349d84aa661f45507d2ba3a84f9211a21a6485130c3276778b392141c8781dd1f2a63c5032d408b4648f9072c634d030bb152688ae903186344668953bd450aea261527190f09895d2ac574f140c44c57845a06a988191f3bc4648093d2625b52131423c515030af44c15e899070a926cab1010af1a623d1323e574e339539)))))))
(br 119
(br 166
(k 8 14 0x50c58d0720e1dc8b0c22740f2464af27e278458b716c51c578e349c998a39d64182bc2951928ab984acaf1dc4d44c9420992baa392b20e4e4305194ec4d4a2852a8e81895857547464265413d4670af11a24e0ee908a9a723c44e8c11a42567894111f2063c53921a4c88f9391c60cd294608a30672d54746454c9c9471075bc408f23a816e1d249ae68682650d2bc5449c8b747c7a8748348794c424d410ab4e5033944d41ec40d3123e34d5925654423ca28f211628cb911f16e146478af4e50f)
(br 184
(k 8 16 0x47c5150324254421a2bc690aea7652c52d1f4c46689ea8e4849a92527a3494540c8aab215e0af5650f0e540c8a9a250412c3b9e20d23ac20628c391034c4ab0c50d24949a9e20fa206988f154c22d4508b06943ce30d111338c8189e8e34c4a28f29c81f4b68b7a7a4945b53908b3347a9a203e90f4e44e9a27190d12512540c43d352722ba4e5131354342bc544a1454f103d53d3c419d394d14e44e52522a4355908f12540c1f50d1791793d4f150499147126276d291513d0478ee8a96727e4ec4f4a52bc1dc5789d926ba89d9590aca8e4fd1515d4c438c57a7a1c69ca3e07d11e4ecaf4942441dd15147294b38868ce2a6438a70755d492a060b50b53c4770f1184a98a993a28cf546419c418c106740c21c3b87590d4ec07719d0d11e2ac23c8105b1ec23c4090e8192208f1dc204870f12dc8b08d1221f41dc7117310d40c6728ce9)
(k 9 17 0x272438f524e13328c2ac24a6890d2c64c8831ca3023948a871aaa9c8729553d4af69c09b04f26475867116478ad9021ca8688ca8a12b10ea38af2ada740c544ad87188ca7ab3899a7e5bd3b1630da20e4542bc29d0358c751ea20672883053a060ee8f84fd1f09113681a8e28e15e819ea14740ce51475749c88ca1a2c69290f05ca7a72a062328f83a85792a206729a22ba394789ea4c8484af0910ea495031031e2878819ca2064941dd1f232ce819d0303aa8e758a3106394879ea43b4e21a26621a5788b2c61a2878578ee27a55ae61a24648788ca1a8f8ad99314614723c6709cab6838bf10d10d19c51cab1632443a4e51dc4944649e8ea514878e521d030af1d6394aa90f2627aabe27221e9383450f29c4e4728ee2be43d0703aac641c554670e320e9c8719ca23e8790e2aa43c9c89c8ee2e4434ad9ca5b841c8c8839554cd7d13338c484f117b49446490a1a27a2da78aba27a43d6f51d3b56424e4392b10624e5196709129c1c69ca0e0b93a408b1225c9d24c874848ab278856c8707747c47d454e41d2565631ca3c44553920e558394ab13920d210774c55f16313228c8392b0348f15655f055932bc84c4788d2248538a89e238d390f23a847d390f14cc9e85b89e9e217343d070d1272bbaa22b298921086aa25bcaa85c8e55f4e94ed35)))
(br 113
(k 9 16 0x2a68396f2bc9f825ea09532bd271352568f819d2f2fc49ca707aa7e1ca12a3952f12121caf1132321ca4ca4e0ea5b90702bd2515343cd10b357449c9c9013942fc729570e549d2109289395e68868a7e21e72872a1a4c8808e52ae21a41d4727e2a656c83a4e15e0e519d271165f91f14e55ab2d383b98f16616e8f8ac883aca20e5050d15909927283a6a2ea4d5211213941dd1f256578555271ca29c464b74fd3b1190b356422d130d109595e3b8bb0af0ab2562fc5d8ee3387287703b95e176728ce47889857a322424651b176438958eb2362028c9652b28c92d142514bb10d0b31d41363a9a2394439b226244d390af14546c7592b264b711b11b2bca74bc294ac8d10d14e42bd310264af1dc2cc874641768c88c8b31ccb747c0d23445fab24e4274d90e52bc15e2b867034ab21a29c91e3a83c94e16625422c7a91e1ea3384597e1163d455d592bc990a29a20af4e55905da6a808809ca166788ac8f510222c688e53648743d711211591761ca2650f090a0e9c8458d14648f08f21e8f893834a3212f1dc2b2aaa4e09109e3a91a8681dd0d54c0ee86a6a1169586c890ab249c9c9410692728089c8731ea8c92a0754e422c9a9b22544d4a39012564c9a21323644053913147c879ca57825423c4a9a2394af080a422e654d0d11b20272875a5634446cb34bc2bc2d89b0e61274346725627a728834fc4bc11a5d9412bca9a0e1352ecab8b327e4ad1f2dd4d)
(br 117
(k 7 13 0x14521a8f85183391e34cd10c11224a88fa8e5382548684e4cd3449094e23243a7e4bc23e29c990f21569c93f11f464af099282206b39734cc55c7aade23653ae22362e26890d51c5bc5389f9a240c5cd3310d51d5f08c93a206579732ac458578558875dc7288b0b790e22d6708f11620639487172ab886a8e8f827e22ccb57c818ab49cbf)
(k 9 18 0x4e41469a95668853429d3b364a0893a32868878af4ac5648c93912b2ac2fc8b0bf57d2106710e0f622d1f11f2fc1322552b09926ca191f10e44c5b82626c84eab222c4cae20e69c97e878438bf21e0af54ca2839a6a46c0be4383995e5592a25625a909020af2742745d90e2041dcafa8a46c4949a9721722748d9322a617ca2857a5e47c2bc7714e559a208d12aa68a296e2fc55a1a839a60511451e49c99621c2ac4ac4f17626c176b38a143c067564a99564ecab89d92f1562b64ec5d8ab59c59d575042661eabca8e145464bb0d125e9c8458d14054d080ab2272a89451594f41eabc93927aa38515391392429ea9aaf8a284aa7a5350f23d0715f564565012f227aa685da8225e9990f16632c2b2505075cc8f27e938af8990cb15c2324e480916074919535452ec55a0e04f21e55ca693508b2b6a9a0e2ac8747c4bc11e558518d91a6b8a3e4ec4ed2708f8b3ae24393128a25626c3d9322629da1e538a387b08c8ee5d85d8b9a8e558bba7214c2ac8719627a19668a1e1194cc28e8c93d272ada4e0f121a3ba562a226654c439471962faad8928f5265a70692322b2908468954e447d35159232868238bb12647c4354722c49cac8953454d1592562b68c9394ed07086ae246c1ed3b29caf0771450ce4588f11959c27e3a9455645155714526646d270388672be13a47ab232c9588ca364385951913d404878b28a2a1e2b5512724ac991070cb47c9595724e9a84388392659cada820734cc5781ccaf47c244d90af22c4cce52ac196bb89faae27e29d671670558ce538998ee21c1dc934bc4bc8688716754c5394514513a2ad5747d712fd03))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, false), (100, false), (148, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (112, false), (125, false), (110, true), (127, false), (111, false), (126, true)] ++ [(130, false), (106, false), (124, false), (136, false), (100, false), (148, false), (88, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2.result
