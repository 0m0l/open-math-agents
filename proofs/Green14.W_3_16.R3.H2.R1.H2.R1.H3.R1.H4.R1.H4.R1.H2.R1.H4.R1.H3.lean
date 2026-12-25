import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3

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




set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_0 : ClosedState 87 238 (0xc020000000000000000000, 0x40000000000000003fd207a100000000000000) :=
(br 74
(k 7 12 0xb625c8d1e40ae468de19c1844697a097234368570ba1bc770678610ce3c8bd0ae0ce1b4771a41e46785d0d20f23b83c8da3581342b86112e468958de067234378d2174730570211b43646104b8a21cc690208a23c83c88d0c208e25c6919c75)
(k 8 16 0x6b19a17c8b06323c25c308b71740cc2586302497214417415cc91648b02a8730da248318ce0411245923c092458cf1b223c611d41b4238771920de11c7507525c4785b8f91922e8cf1e40b21ac30857113174b70330c60662c8ea0ae12e35875072124194398b2378fa06d1e42b83a8c90f219c8f0ed0360921b4530720ce2e83386d1bc6d8d70530ca4b8338971d47d1a425c5c90304d0862483905b08e398648390823e844c289723a8898e90be18c3b84f0ba2c82d8470a623c318148e611618c7507d1646107d05b0fa9090d1e41944b82b84f0621dc5106109e8b83b87608e18c1f87711e0f44b8fa0aa2c8d20c61641d45719c3040d8d912e0fa38d210ae0ae2c8de46824a318571f448c818ee0ae234670d6029234358f208615c368610d62e80d42e97a25c0e430857234328770390d615c7d1bc1761b4790651bc2e86b1a491))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_1 : ClosedState 87 238 (0xc020000000000000000000, 0x40000000000000003fd203a100000000000000) :=
(br 66
(k 6 10 0x1130862443985103297a3184b0730ce15c238828451ac0e43584923c2f8d22421341c84308f22613c570690be23c338571848d0104251d619d230c9066308510cf11a434790792260cc3686b1a475)
x88_h4_3_0)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_2 : ClosedState 87 238 (0xc020000000000000000000, 0x40000000000000003fd203a000000000000000) :=
(br 56
(k 7 15 0x4d2f41e46784583f0be7184b92a4685d0909760e46f08a91a25c3987710a2b83184b0db12a4685d0de3081285d09e1bc5909107918c428570ba3584286b0672443b8971a40ae07c2890a25c4586b0ba254750bd0de02c0781f86f1d44682d8971a47d)
x88_h4_3_1)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_3 : ClosedState 87 238 (0xc020000000000000000000, 0x40000000000000003f9203a000000000000000) :=
(br 78
(k 6 16 0xe42283b84215c1c4398ba05b0ee19c951920f24b8478570ee2c87108f1cc2545f09711e308658fa252428ea0e21cc3e88f0f225c23c2c87d32425c12e7096e23c6487d1d4690950fa2446f)
x88_h4_3_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_4 : ClosedState 87 238 (0xc020000000000000000000, 0x40000000000000003f92038000000000000000) :=
(br 61
(k 8 24 0xfa244268c61bc2446b11f1541f4670b30c60a46d0621922088f8310da096228c20da0da18c30a361548f0b3246214650970b30c63688512223c690911da2e83586f0510d24285d0ca2f83786712e0d6928f90911144783e8971740ce488be2c85b91311e18444c3188f1641942b8be468369150aa2442446b12e388148308fa02e1746d0b21a4428711cc21423c9705112e368228ce19223c730ba3a817c4699e11e0c43a8d611e368f20d61143983592e42c114368ce0ae1ac2785f2149d)
x88_h4_3_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_5 : ClosedState 87 238 (0xc020000000000000000000, 0x40000000000000003f90038000000000000000) :=
(br 73
(k 7 16 0x44c114670c61b4328510950a21b42d89d1cc1b46f0208512144786d0ca1647b014c37972325230c90621b46112512a1bc591d4324124379821d40a4591f411c3d8650950f6214670471d4378378b624e1cc7d23412a1f446a5616413c4aa4646c5d05711e13c3a86f0f62123e86d06f0f62146706d12a3989d1a4144328288ea1ec3e8328e617416c308852347108d0ba08a2342e8f617c328690d61b44947a86d09e234670de24a2743183f1c491)
x88_h4_3_4)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_6 : ClosedState 87 238 (0xc020000000000000000000, 0x40000000000000003f90028000000000000000) :=
(br 64
(k 8 21 0x488628328c211c1848d15c1244285d11a19a2e44706e13c1e4910d29287e889a4a21a11c850fd2343283c86b0c222c2d9ea0654344586d15c5f04704722c278328b60b613c5904306a18c2c8e60e61746b4541fa13c2b88d49415d151130a2194468be34c9512306b0ae238610c91cc4a89291a1fa254651aa3780de2cc79244648788f50de175230e61a4770b324247c4982e88b164144378d6388928868ae10a334308330ba1ea3c8be1dc3f4368730c23782f86f1041cc7e8612547510d09e0dc3085d0278ca1a48d0573d439c4707e1bc3b8fa05d0d43b84b05d06a12c79079234314948431763b4498768ae122328750ee308208850d22445923c16e43d150370da668488860da398f60238ae8685f05f1841846f03ca1e1f4770238ea0f23b85d45411c2e8771a49d)
x88_h4_3_5)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_7 : ClosedState 87 238 (0xc040000000000000000000, 0x40000000000000002fa80e0000000000000000) :=
(br 73
(k 7 20 0xb6898311ae4343489908a0d22644706a1ae9181a43686312c12a1e89916c888fe08e4042e8611bc19c938612421a44c9012221a246c648691322583284f16c75063096184184750ba3884c84b12a4044741e8511c42d8e61661c42162f86d0ca338531ec10404c7d11e06e13c750670a23883089106a23c5b071132398d6071424698670430e44342d8671aa0fc91048872014369091fc44c6489913c19c7b2041c43f88120e44c358d707b23ca9)
(k 8 15 0x548890f21bd21122264888378c906b1964c8751029480663c84b0db08a2245b0ee0ee359320ae14c3b8790b60ee3587d1a44042f8770d63186190106636c318698d6132258691d48f0570d31660923585b1bc1e4658330ca30c378c60420a41c51907612c848d205312c7d9291962523885b2223a80dc36a3a124324318f919c16c2586b18a0fc8920418e1ad191b23a4849112644642585b0651c48888f2a47f03f0de1a4358678c325413c379121f44443e86f2642545b0750ce0fc8f069196324408631323cc770672a42a4448690621c44086b0da3f8e60da15c678899120de4543b9020be4890b10522a194378d61fc1cc2f877096548208390ea2640ee5d85f2241f42f8770b61bc8106d0794943785b2444a47f12907617ca919c7b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_8 : ClosedState 87 238 (0xc040000000000000000000, 0x40000000000000002fa8060000000000000000) :=
(br 67
(k 7 17 0x14c2786511e0b64a87ea221e611e1a44a98632d2106913211e1a43688a45c269260650da5f84c8ba11c478770931a4631130d22644745c8691329284909524c6b06919e3144a8e621633c3f9110ae1cc7909504f0da164110348932543688a1dc254238d63a83b8888b231c378430431269087886f12623c630651ac7d02287519c658f60e63b47d8cb2221dc2387d8cb0c61cc6b06b24c810bb1861ac498390671eca9)
x88_h4_3_7)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_9 : ClosedState 87 238 (0xc040000000000000000000, 0x40000000000000002fa0060000000000000000) :=
(br 75
(k 7 16 0x1a4672223848902388f0be32c990d21bc7d0530b61ac378650d24984786b1522543e8611cc2242e8448931cc958951c41cc319111dc16438833132105144930c61b4444358630e23b83485f2541ac4a8ae1263988f1d4484308711a21cc359111e40ce908732220ea2fc2e8d6438548630ee35c08c3b8498a90ee0b86f19c7b)
x88_h4_3_8)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_10 : ClosedState 87 238 (0xc040000000000000000000, 0x40000000000000002fa0040000000000000000) :=
(br 65
(k 8 18 0xc91ea0ba45c3e8188470ba358cf24c3547e91508a47411c6f0430ce2441cc6f0a22f9021861e412411c670be174810671221bc611070ba388c608e0921ac931d41241d45503a114628204bf18c23823a0e4383342490e0661c4810c61d4770308ce12424c4d23c1ac3f8711262441fc490910ca21c6716c44c44c671963d8308650ba1c41243c90e1ec184388791d49704b22216c1c421c5b096444810871ac19c7b2241bc8384b0c623241c8110708e1dc7506b1a21ec8703124ca9)
x88_h4_3_9)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_11 : ClosedState 87 238 (0xc040000000000000000000, 0x40000000000000002fa0000000000000000000) :=
(br 66
(k 8 16 0x750c62fc152384690d30a211c750c318c8f0450a23b40cc288ea1a4144810330ea0f4289921a6144328332a49306487524c928de1021bc12d2911e1524a42986306623c751dc0ec348931111264084a8931c42581f88f0c6358fe06f1920de408690651fc5f1130de2281506b1d41bc771ec08e4983b8f61bc3a90616e1a42785912a12a378631661dc384498ea0ee13c318f64b8254548e60d220454886196258958490d22046b0451ec2a4409260a21a4478c625c87)
x88_h4_3_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_12 : ClosedState 87 238 (0xc040000000000000000000, 0x400000000000000027a0000000000000000000) :=
(br 83
(k 8 21 0x3843184b88f32467816c2f86b0c63e8888611e418c3c8e61dc4443b9124c8244630711221dc3c9322e8570e11aa25c6488906b1f4398950ee378658530b612e1bc198731f44a87711e3a82086b1b609a1ac2f87d0a9224671ec0922d84309614c464630c31ac3b44a8a91cc3d90e0991c21c5191f2104318910e64241ec31a223f8378610d615c2f8248c60961a4730731742089086b1e43387711907a264378631c419c3981d0d621c950950de21c3b8670e63a8248791220de1e44c8c61cc7f11107310e709520ce0cc7b2041ec124489021d44384386f0f61d41ac812a43b9060f62a40e44aa324048687c83c8112a41f8750a24081e47b21c85)
x88_h4_3_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_13 : ClosedState 87 238 (0xc010000000000000000000, 0x40000000000000002fe2308200000000000000) :=
(br 75
(k 8 17 0x92468871bc2f8318bb0a63883d8468de2441ec6119c09209283831a3e11c870be1ec6b07b0bb4a41c85303b0ae0c4678470a20d46b1f421c8f9151b23dc368711741f418c7112110e468610f62d8309010e10d616c710da0ae3e87b1a415c3687b23c0c61ec8d08d12c1881887b1ac3cc3d8c24443787487106614c5d1e40e43182505f1842681644886f1246b1dc33c2680e87b1842b88086506a0c46b2a433c3b82486a15c2d86b0da1e41c47b0630d64043d91e0da1ec3c8652a475)
(k 8 17 0x3a8218c60ea8c8cb22206d22a1342b9220c61d47d1022a52903285709e0e22a45f05f1bc0d0750be3385307707111a15c268be0da0cc228a91d417c814a47b11717a254868488860de1e42d81a8710b21f4430e31b216c4d19e908408691221f43c84915c3346791f07215c2288d1ec4848c87b22e0e4a921c0ce15c5f0ea05717c1da521524a4770249221e22a85b0ce0b61bca921c6b0551220b6368390432042ec1c8f209a21c3c86315c18c438791ac1ac1ac791a41e43186918409a598c30ae24e358ee0720ee18c571f41f4484318ce1a41c8770ae0ae2d8612341643184306612c1e46b1d43d81985b0c60ee21c6b05b1222587b2a48f))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_14 : ClosedState 87 238 (0xc010000000000000000000, 0x40000000000000002fe2308000000000000000) :=
(br 57
(k 7 16 0x16c2f8470d2051444791f608e1bc950d61f61bc7d06b0ce17c3e83f0764083ec2582510c768110530922b86b1b24382b8610d63b82f8751ec1d410c4b0951842d86c8870ee3587b23c0866585b2561ec1e4478771ac18c2f8ea4b811c2d8754a42192510e1ac16c358ee23c32c2b86b25ca9)
x88_h4_3_13)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_15 : ClosedState 87 238 (0xc010000000000000000000, 0x40000000000000002fe2108000000000000000) :=
(br 69
(k 8 19 0x4f0510ae0ec3a8aa10e18c238510ae0ea3b85f0e61882b8eb0f4154358710ea4b8378cd1e410c2cc3084307c1543b0430ee2b8730570ee2883083b11515c758b603e1bc2b83b0e62f81946b0e63643a92e6f87b0652121843c8770791b43982583f23a18c2fa5610c0e48483f0be4b84f0611ca1446f0f11ca3f48482f887134591241e23943284f2121644923c0861cc6b0391343881c8be19437c7690e13c8a83a83a8b60fc898cb2222c87b2040f410c478b310217c4922a1b43d92209107a1648f86f124a9)
x88_h4_3_14)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_16 : ClosedState 87 238 (0xc010000000000000000000, 0x40000000000000002fe0108000000000000000) :=
(br 73
(k 8 20 0x21a0c41a85907623c2e8478d119c444488de1a449c2d8d643833d0d08e15c25d2311e1747d031a4612c1b41d8c217471013c2aa463743283b03415c671ec1b48483d19a3f42d84f04f11e16c878c216e13c3686319c81017c491bc368570488de1c4650970ae48c48c6504941c648d61c610c489021ec8b0254d711e308d90d604941c3683092e0b23587b22c7303797606a1cc5b0d636c1943992e22c388ea0e222c1bd291fe0e217c3290216614c358f610e1ec8f0870de2043d92221a1743287325ca9)
x88_h4_3_15)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_17 : ClosedState 87 238 (0xc010000000000000000000, 0x40000000000000002fe0100000000000000000) :=
(br 63
(k 8 24 0x871261040d1c60ea18438c658870de2c8498631964aa3a0c60f45d92b0f6298164751c41d803421a2214c4088e0c61e43783b08e3582042c84731c0d4238ea1023088884118c1d8b608e0c21ec6b1a445c2047b2561d41ec4a92718c18c4317c0be1ac6709218c5d03b0c7086164378791243d9160810da10c490d106612c1d86309316c3584119c41c2f8dd1843d91e0661ac238930f616c14c6f24223c938e6246064878cb0c61ac398691dc0660f4610f211e14c2a8b60922e82488b0ba358710350aa2d42c88b17c4242285d0c21ac498ce0be3482183086a1744083d1bc22c3c8e90d63b92222a40c8b83787918c3983187323c0cc2386f0b6114750731dc7d12112210c1dc530770ec484478c62423989089116c17c478871ec1243d91620e0f216c5f1ba12a478478e61a4612341cc7687b22e18c1c831811184464750ee23c458378dd24ca9)
x88_h4_3_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_18 : ClosedState 87 238 (0xc800000000000000000000, 0x400000000000000027f7880000000000000000) :=
(br 70
(k 7 16 0xf222a2d8484198f20f22d8ee0794443192125c4841046f2a40ca16c0d1ec1f48587b0a23381f4318f21244b8671c4484328671840763c84b07a10c2483c89e1848104b0e70ea25c4088e41418c3d8ca4582051111616c2047b0891847f1190c20c2258c30770de104268590be5483a88e194348288970863890a2421c44083d0921843f8850430a24583d88b2a483)
(k 8 17 0x20c2a4418491b41bc3482e86f2a47d12b0fa3883d8328d20a61ac318731bc4ac5d1e40f2868418ca1f6398ea17a1bc6d90a03548c248970ca1cc17c328ba0730b21dc2f87d0ca0ed1b10a3d8214b9236454248970631cc328ea0f21da17c7b04b0fa1cc2384b8aa0660c4a91d41525e8ba2b8d50d10660e231812ce70fa18c5705d072164898791ec85902458418530b622220c1d85b0e23786383903506e5487f04d0aa3883b1ec18220c6e8f633c4501d8f6258898e708a1c41f45486f0a21745b05508e458ae0f21545485489613c19c5304b08e2d83384b0a616c771130b61e4730f51ce458868f90da2a4459060da2a45f1d41ec1fc3988a44c3085e87516c1dc711a4324868cf0ea4b83d51916a3243982289a0452a4938611448988f86f08b11c7120489))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_19 : ClosedState 87 238 (0xc800000000000000000000, 0x400000000000000027f7800000000000000000) :=
(br 67
(k 8 24 0x314c10e64846c84d04908216c2a85922c10622cb91aa41c2b8e20c50723f46d06e1543b83981506611c570831241a4288b622c38c458491fc75083037186124418e21a41fc458ea0cc6507307a1242c8410b60ec6e9231064441a8510c31ec7c82a99e1c47911b01aa3649c1e8e60311cc1b83d1fc1fc4311b0d22487e8410fe0ec791232261e48b20408e3a8710d2134134830aa1743c8678590f61e42a8660ae1b43d86e1021a4268790aa174368820f61f8358550b21743485b0de1b43c87a1021b4458790ec02e2688b08b1d43c86a5483245109210422c590d20ae388248690821c47f08b1f233c7908986322c8111707205ca91f449c3c8239270f238810c3d8e61242b8aa1c2484388310e509e4082d8791eca90258da1ec208731ee076408a91fc4843d8fa448219110d9152288410e20b61fc650f64348d06d0e21e4548110c119e3e4358ea10c33c7718a1ca1cc7b07b13485)
x88_h4_3_18)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_20 : ClosedState 87 238 (0xc800000000000000000000, 0x400000000000000027f7000000000000000000) :=
(br 71
(k 7 16 0x324464288c90ae1b625c7b0c10c2618da0d236c2e8c306915c7906d0f23283d8c30c91847d07f0a91ec19c692240d4484730961ac6d8610db22c2f49706d0ce448ea0548928087b2340fa8c85107d1944692316a16a7d8418f24086186186b0f2408db11a4281043e8da1062ec5b06d1543c8e70e72a438c3c90a23487)
x88_h4_3_19)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_21 : ClosedState 87 238 (0xc800000000000000000000, 0x400000000000000027f5000000000000000000) :=
(br 73
(k 8 16 0x30a36608308f623609215c3988f184348fa0f60f64b867234234198ca0c216c2787307325c848ea06d25c218368b61843284b8ae1b2184731c41a43a83304f0921d4172a4124268df0fd0928587c8db0da4782187312e3883a90e0661d4a9214444288db08d1521347b0471c48903a8b91247186d0763541ec288590ba1b4570711921f42e8751cc8384b8ca0ca1cc610358265482a8751521348922c1fa9383d1be08946c8487b1cc19c6112310e2fc850e708e48c3e9160d60cc3d88b2a481)
x88_h4_3_20)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_22 : ClosedState 87 238 (0xc800000000000000000000, 0x400000000000000027f4000000000000000000) :=
(br 72
(k 7 20 0x92468de0921148108d0c62b8358be19c2049305f1b424c358670de12619c631f411a9091515225c25c45081344770970ce0fa1ac6f1e431c368631c40a24686b08d18c144930d21e45b09308a08a18c770971343c87106b1f62d9060921941242f91a09217c811fc33c890e7079106408db0710da46c409262248b04d0c31268784907922c6c8218d506a3f88686d2a41248921c10a1242f9021aa39c8711636c8f)
x88_h4_3_21)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_23 : ClosedState 87 238 (0xc008000000000000000000, 0x40000000000000003ff5d41000000000000000) :=
(br 52
(k 7 13 0x8084184b1dc3d8930ae08a2165a8650471dc0a23285707e2f8fa03b99224c20c4b06e24820c370be12c498ca15c750611261063a8e61721b47f8571261cc5907d09e075344b721618c7090e06b242438930c61cc3d88306f1dc71)
(k 8 19 0x4917424c510510ba1141945b1ec1847302e8f62c8424498924589187b0e620c2e8ee0e63542291307e08a2c813c45a3e35c510450b219428872014cbd08613d1f1ae3084590508a2887708b0e41441c8451647b0931661ac5f8470be2b83d89308e0a21652517444c0a45110300e044128391646f1f41942fc3b8e11ec2e83d8510ba318498b70a218c708771642cc318ae04122c3b8550650ee2f87d1bc7110f0511542c84b0590e212c9304b0553246c8ee0c216410c378e23e89482685922c318ae1ec3643084d0e224c6504d0d60da24c2886b1647307120e1cc24c388ca1642b8be06d126248498e214424c6503308b12c7320c75033a421cc4584903582e0d6248591920e446c5d0650b2238e20820924184d0ca1923644984d1641ec41843126388ea092454114298550a21c4170390a21d45908623e20c47049093164918ba0a61ac6f1f487))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_24 : ClosedState 87 238 (0xc008000000000000000000, 0x40000000000000003ff1d41000000000000000) :=
(br 74
(k 6 13 0x830ae1165b83585d05119c870708630a616c3590e348770771bc0de364870ee3883286916a424388e60c20a42886c86110e348218e23a83643590e0da1442b8ea1cc59)
x88_h4_3_23)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_25 : ClosedState 87 238 (0xc008000000000000000000, 0x40000000000000003ff1d40000000000000000) :=
(br 60
(k 7 14 0x7b10e1d402e1ec1b8c20ea698c50c5164d10418ea42c3143a90e0ea21c693b42dc6285d0f621c858858628690cc1383d18410e2585d0c21ba4a0e618a768908aa0e41647a8f74943083da160c21dc398c63782dc288412168f8f30b204a0e4358de07620c871f42dc2e8148350761043b86b10e378650f63cc42c318950d61445922c0de5b87b10e17471)
x88_h4_3_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_26 : ClosedState 87 238 (0xc008000000000000000000, 0x40000000000000003ff1d00000000000000000) :=
(br 66
(k 7 16 0x5f05f0c65b83085707708a5e8b706517c6f09608a1b63582486d0c60e42b8650b28f82c87144c2e41c88b0da0ecd724c2dc0ec2b8f220c4142592628815d1f17e11c124610bd08a358249230ae4981c8ca17c690610722fc8f82a8631141f4bd0ee0d65b81d857126458f606d21a07c6789204b3c45706346c750498631165f83b1f608a658228a611c07222d1f2261a46b0571d487)
x88_h4_3_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_27 : ClosedState 87 238 (0xc008000000000000000000, 0x40000000000000003ff1c00000000000000000) :=
(br 68
(k 8 16 0x4b2561ae14c368831290a2358268e60863892618a0fc2f8b70e20e2498ba05d0aa1b4388771241b4868931cc0e61e41ba4a434388ae3a84444586b324074930721c45b84b1bc15c2989301f08a358498e61923843a8e23481b4399261262e81c44a8ea24c2e8ae24224c6912107614c6f19c1a44985124e1c4218e116c0451d4958ae0be1f46f0f114443c3787d0be2e8398d20be1a4144358e6498b20da1ac348e112a1741142783910c1e43986d3cc11c124338531cd1f039869114628531644946f05507a8b86c8df0d6484788eb1f487)
x88_h4_3_26)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_28 : ClosedState 87 238 (0xc008000000000000000000, 0x40000000000000003ff1800000000000000000) :=
(br 70
(k 8 20 0xbf08e0a62e82b8e21c2154919050fa3785b05d0b212a3886f17c1242a85912c12608c6f0ae1262f85b1d434c4a8298513f42d9130e212a24c4d1cc1123790b19e144388591dc15c3b88b16e3740b82f8730a63784b12113c2f42992116479069a5224c3c8b905f1161c45305f0b21843b8710ec630268572e4494248e212a1240d0aa1b2308930b90621543b8b2328225292420cc808288611cc1d43c8c60ca1bc2c9262421cc318e225217c5b1a40ee9087312616c4243989318c670708d90f24581444484f0942a8794841542e8258ca14d1112116c1e46302b99640c7321c36c268308ca1c414c458b20460ec630390a23b8f6079164298498c21263186f0931c46d89184b0863b85989319436c6909319c1dc2c88b17c85)
x88_h4_3_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_29 : ClosedState 87 238 (0xc003000000000000000000, 0x40000000000000003ff8080000000000000000) :=
(br 68
(k 6 15 0xa21ec7186103b1b42c85d04b0ba2b8598d61fe15c690371bc11c8e88f83f1bc7103917a1446707116c37483)
(k 8 23 0x1291f447c0e8fe0c40fe228390a21d88e9252042785e84109a2344a41d8fa20417c1b90613c0ec7f1842523e87f1020fa1d8ba08317c3d83f09e1446d08d2022140dc2a8850fe2346107f1741f46d15c4842587b09e0762343e8571841446d05f1341345d16408a1b44687f0b2868571ba4941b43e8831746305705511a3e87f0621644188107d0ec1844689e0aa3683f85d11a0ec6316c1ec0ed1d1ca4146a8308ae41c6f07f04509e1bc3f8630b64686291d2042885d19436c318410810c61b43788313c4a43686f1743f90919c16c3190510d0b61443186720c4144d0a61bc0ec7b05f1fc16c318b21061fc2686f1946912920a1bc2b91d1290c213c3288319c0928c90b0aa2d8d605d4940dc35a0a0fc3c4328ae1b2164308631bc36c3786316c1ac1f8ce1fc710590d60c2174268fe16a1951d1ca1ee2042ea4a07d11c1b8469231bc2b9074148b))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_30 : ClosedState 87 238 (0xc003000000000000000000, 0x40000000000000003ff8000000000000000000) :=
(br 67
(k 6 14 0xce1bc9588a0e219c318590ca8381a8550ae18c20c4504222c1ca3e1164942a87109a09a0e46317441c2e8d217a19c2683184d174348348ca3f86f8d11f243c810651023141383b0c613c85)
x88_h4_3_29)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_31 : ClosedState 87 238 (0xc002200000000000000000, 0x40000000000000003ff9000000000000000000) :=
(br 68
(k 6 18 0xc917a11c5f07b10a2885507114c084288c2174114648e60be1cc2a83f1b41725f873246154208d620a07c788731d40dc1f8471f43f43e85508e2d8398511e22c87a87b04749417cfd2040741c8550ba11c57)
(k 8 19 0x208be16c8d0918aa14c2345b04312c7105710e1bc5108f8e20e21446f25417c388870de15c4a8b20710fa608510b22e86481f8a20be2c8da17200c1d86d0b90fa3c43f8922342cc1f85115c6111310e11c494438e20e22685d0c21921745903890e35c82859254730354b31ae2487b0530f69187320e3a838836a120b2082154369c68888887224a21c378950951c4368a20b2298c608d2f43a89587f10e8f87a8870e41f48d8f613c10e118390f637c27861164810838630ba1d4468e217e3084386f1442c82c9021ec650610e64ac7488e8be17a3a438a1224e1d4818de0be2781a861164144408ca3584683523609c0ec4688108d1952908608e204510c504e0dc728570fa4145f0411b435c408ed1ec1941c85125485))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_32 : ClosedState 87 238 (0xc002000000000000000000, 0x40000000000000003ff97e0100000000000000) :=
(br 64
(k 8 17 0x6d0c60fe1b43091e24a2689509523249c7507f2421840ea7583b0d22d81d83508211c730a20b61a42892a798258410761743983507f11c3483989a21817c9511e48d1f05707e16e2d84705f18c398431f424e478e313c0f42482b84707618c730370722d81b85a87311c2545b0660f46106111e2787885b19c5900d0c20f42788783d0c22d86d10f24612c2d8ce32811c1ea120a22c89486116c11c918e70b6338651ac0da5a8f524a0b23381c8b605b17c2082d8b20b60f44d1fc3d50f0671947b)
(k 8 16 0x7b30423c610491cc0f62d8a21aa0da3986f0a24a8608b707217212a918531242cc898730b32264783512314c6102786d0e69392106b154511d409a1ac5e8478f610c750308ea3785f8470660f42d843095232378fe0a21d4358e62e81d844cbd0530e63a8598530762e8c203b184478490e40ea308490c413c5986348c0da18c2d8570e61bc2907302c238a20530f60c214851016478570e611c378598fe208fa0be3043680cc610da15434c278b63a81992b07a11c0ec5b0a23986708d8e63581d85b0d63783986d1ec4ac3d8eb2461444a45710323c0ec1bc5111e398fa2c81251f08a1743683086b0da23c950a20da1f43086b11e1ec5907d0b21cc2ec28a463a8ca03b1ec3982c85f1fc17e248570ca48c1b48f0610c617c7f1f40b61fd1b1b61cc17c478671847507325469))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_33 : ClosedState 87 238 (0xc002000000000000000000, 0x40000000000000003ff97a0100000000000000) :=
(br 66
(k 8 20 0xe8c512b0c20ec7d0c11a42a82f8330860ec1e84b121096348fe0960cc1c8510b21a45305d8d117c2984b194424328858690963f83f8a6238308590a21b40ec7d1010c2348ae05711e3e86908e27815d0104a13423cc50330ae11c4f1cc2fc8e88484f0e62383d0a20a21a4238ca31844c408be0ec5f8690d1102328898b21721a45305135c7b0314318574247e83e2123f41309e06615c7d0130ae328328330d21147304f0e6238d61ba1942485703948c18c228570922384a8e6378328788410c20ccd30b943c0cc478c90a23489488e0c2484550de3384081f0661443785512711c0cc379a61c62047f0550a25b81985108e17c358db1a475)
x88_h4_3_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_34 : ClosedState 87 238 (0xc002000000000000000000, 0x40000000000000003ff93a0100000000000000) :=
(br 70
(k 7 19 0x11b24214c6104d0aa1847305f0c109611c2a8c23f81343e8e60fe308ae08f1cc5d04707d2e4308c60c2328609110924846f0650491bc3e87f1a446c258ea07a1243184d0491fc0dc2787f1848112706e2063983a86f0823f8551ec0a2205210f633848423c631a43d83d8960e61fc2081d07618c2690211c0c29087b102328b622207f0347b0ce21a44c5b1640820ccbb1b621246c408570ec0cc238961ec85)
x88_h4_3_33)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_35 : ClosedState 87 238 (0xc002000000000000000000, 0x40000000000000003ff9380100000000000000) :=
(br 65
(k 8 15 0x3908987523c6784787b10a1d8338ca30811a4783b0ce30a360ea0e40ea138631852303f83e8ba1b43a9822481f43d8750c61042a90a11e3686f0650921b46714409a5d84902886311e5d8d34ac4ac7687510c2e42349521a308318370c211c4786746c0f41b4c112c214338f63482790d0961740ec1b84b0c613c238c217623c788eb0361ec6720421646c208472142a8278c20610da8d83090a338d61024ac808ed08f0fe1d84083b25448c788510ca3182f8491021b43289513c18c278951d410c184810ba13c3287b2345b)
x88_h4_3_34)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_36 : ClosedState 87 238 (0xc002000000000000000000, 0x40000000000000003ff9380000000000000000) :=
(br 56
(k 7 17 0x1c86f0510de474424471fa42800c611d411c254750da2583e8428961b48101d5251ca3083b07e0c4238c50963f85d0510c6206628d90ca0c6268611cc0fe368f506d0fe2d8828e60ea1ac2fa4a3d82f83d08e1841b81b8492144845b0ce4682886f11a2fc17c4692a12a184730851ac2e8b20622341846f0d61742383f08d19c83)
x88_h4_3_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_37 : ClosedState 87 238 (0xc000800000000000000000, 0x40000000000000003ffe5e0600000000000000) :=
(br 53
(k 6 13 0x2f8450c21228d8248670c21ec5d0912261042585f07e0ce12c2f83f48c2d9020be1e43385b1161541e4591221222e8ae0ae174488ca0aa1041749105117e408368ca07a1446118c0be4887922a13c1e4610aa16c69)
(k 8 17 0x10c7f09e16c490ce186194298ee07d124b70390861541e4590b61222f81c8451fc3083c8ca01b0b2368790b60e41b47f0c21951b1ec0a2164488da0ba0f62d8fa19c1ec610911941ec2e8ee16e1ec0a63f8471162c91f1e457049115043244338790bb0f2458728fb1fd1f03c86d0ca2b81b4328ae0cc1f84b10c3d8390790ca17c1d8fe0420ec278c22d81e4648da164104488b617c0dc258e50be24422c2d8923082584f236104651aa2683d84b0570961f43d8862262cc5b1dc810510fa0ba12c910ce1dc4943d83f9222c83f82097e1445a84b0911dc38c5b2040fa0c41f85b204368c209216416c911946307708108107659a522520b24089618a1f40ee368790c28d8f60258f2408dd0be4887b87d07215c3687b14c0961ec7f0c215c5b04b1ba2042f8c60630f63f82f8ae07a13c4d19469))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_38 : ClosedState 87 238 (0xc000800000000000000000, 0x40000000000000003ffe5e0200000000000000) :=
(br 58
(k 7 19 0xda07f3244903d8da0723198206e0862787b09614c2b8a20321041b84b08e22c2786d07b1162a89388b18c5905306e11c278124b915c0c44b1e404f1ecc103614c2484b0c610c2289084b11618c5918422c308ca0ee0fc2684b20412c12d1b0ba2f8808811b60551341889615c1f42a84104d12c308c6338208370be06e1048b0ca1e41146712706e114458aa3584544b06a1dc18c258c21ac69)
x88_h4_3_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_39 : ClosedState 87 238 (0xc000800000000000000000, 0x40000000000000003ffe5e0000000000000000) :=
(br 57
(k 6 9 0x1fc2e8630491f41941545105209a248ea0ea18c358c20fa49c2986104722c194631641ec3a86b1e40ce1b52118238469)
x88_h4_3_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_40 : ClosedState 87 238 (0xc000800000000000000000, 0x40000000000000003ffa5e0000000000000000) :=
(br 74
(k 6 13 0x1ac3b8b70da17a11c398650ce072244288ee1ac6307f0ce30c5b8ea3541c65b86d0f21d4570671a417e1e51f0d30822fc2585f1341e47721e0c62d88c8651a481)
x88_h4_3_39)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_41 : ClosedState 87 238 (0xc000800000000000000000, 0x40000000000000003ffa5c0000000000000000) :=
(br 65
(k 7 13 0x2dc0fc2d86b18618408c2f841134810c50720be1023085b05b1951b1ec2044b0908fe2041c86b1211343941c87b18a144610c50c217c91067254690618650da104248691fc2044d09512c122618810d21ec610490c21947186912a358c62360fc248608611a475)
x88_h4_3_40)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_42 : ClosedState 87 238 (0xc000800000000000000000, 0x40000000000000003ffa580000000000000000) :=
(br 66
(k 7 14 0x3b0912320cc6b04108e17c8b0860721fc238b90822581c8b71ce11436c2988e23222c550330e61acd304b1fc1041984b20c14c218831847504322634c0e44885508b4246b0a62b8608590c225648865073202254510699220ca2f84b0a22fc810258b50e6238330b2184750e30b21948b0c30921d4308308a2418c60ce4742b83d0c10960e4309062423c8338570e66481b84b1924081e8791061cc308d6252184319220722dc2b86319469)
x88_h4_3_41)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_43 : ClosedState 87 238 (0xc000800000000000000000, 0x40000000000000003ffa500000000000000000) :=
(br 67
(k 7 16 0x44c2681c8410924181dc5b0ae1061ac268c60a23385b8da1ba348358630ae2e92217616a2d87086712c18c6b05946c10c2892142c950590861ec11c730aa0aa338ea0672542d86d04d0d60d62e857244651251172dc1245504d11c1c8571e410c3691b09216c30c7d8d624208e4189e19c19c1e84f0da3190216624215c3388612c298958fb079134730390aa3589188112a3190a0bb0ea928830b711c9181d4670921543c8ba2047d)
x88_h4_3_42)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_44 : ClosedState 87 238 (0xc000800000000000000000, 0x40000000000000003ffa100000000000000000) :=
(br 70
(k 8 18 0x3722a1640f28d8530ba1242c8248ca3f81d8430921ec5503d8aa1942491b1cc104104471270f22b87d07b0721646516c0ec2187307307613d1b0ba0ea10c398920be408248ca2421e43f87316c6109198216408c2090216c1d46118c08130c39a322e42b8590951c6318ce1820ce15430a4214c318730c70ce0e45b1a41243984f0aa1444843987f184408184631020cc670d207f12c3d83f06118c5b20c0f2608e112116c3844a8ce4383c85505119c408908391a42b8408409820ec5f0430962c85d8570fe0dc6508109a10c2b87f18c0ce12c27906102218278a61641d46318485)
x88_h4_3_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_45 : ClosedState 87 238 (0xc000200000000000000000, 0x40000000000000003ffe960000000000000000) :=
(br 72
(k 8 17 0xfe16c16d1b1be124124610c60c607e2b83c89e16e1847f1f40f22485d0da1ec5311d1da394828be17208e17c4387f46c838df07614c4943f86310e2481ca220847112523a1c43685f0de1fc1342b90e4548382e85b124650298552340e4308de12c228268430c22881d90e41c21c6507f0de144438922462b8ee0cb21c30c3c90209a17c408fb174288570e70be1e4631ac1149281a8531442e87c8430f617c1f8350ba18c810512340c621c3788a0f22342f90207617c5d12459)
(k 8 19 0x12108208246c248ba08e10c2e8a20ea1bc1bc4908e2a8086248e2174530770fa1242985d8311d4288ae0350a21742587b1341c87508622a1dc3d86f15c5903e9c61ee1ec570591d45b02e97e0cc9183d8410fa298550ae0861d41f45711c378e61fa1f45e8e50431641bc888ae2f82f81f0e601c278551841e41342304d11c298570be0ba1c4378b23181044d0ea0e4218218711443042a8c90722b82a8c2061494591941b23cc790820c40ba788e107a1043c8920f617c3c91d18417c1a8208790ba21c37865124591fc0fc2786f0b60921e4631231f618c3e8ae0ae1f45f04f1841ec3c85b0c60f618c5f1fc184248b21661842c92319481))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_46 : ClosedState 87 238 (0xc000200000000000000000, 0x40000000000000003ffa960000000000000000) :=
(br 74
(k 8 18 0x610ca20a144108351bc0d4298244651242a81a8da04e154288e2438378610da1e43f07107f1bc308378ca2280fc288432345b81a90e2588f85109a18412243865304144488922e81486d1f22e41dc870870ee298ae0ae1fc0d4871ae14c630550e21743781b89115c1543789118c6b0650c347c6b86b1222f84386b1ae15c10e228390a23185f0c317430c7086f234590770870d4194358570da1e44907f0420d46110f0fc0929184b14c0967390f082388758c1086318878411ce2fc6b8f516412c5d1d40d61543685921c1846f0ba1ae4642285d0c22590102707e13c378ea21e11c570432021b42b85f18c73)
x88_h4_3_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_47 : ClosedState 87 238 (0xc000200000000000000000, 0x40000000000000003ffa940000000000000000) :=
(br 65
(k 7 16 0x4f0a619414490a523843e9170411fc1fc5b86f1d47382a81f09e3083f8bd0a20fc2787516c1843f87d0a22f82387d0a21841f48118c13c10c2984688e13c2f8ba1c23cc688de06e12c3c8660921f88388a03e3842785f07e4086386514409c2886d0be319221821e44883787f47c3ac750c61e239c154328490f2318911ac95)
x88_h4_3_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_48 : ClosedState 87 238 (0xc000200000000000000000, 0x40000000000000003ffa840000000000000000) :=
(br 68
(k 6 11 0xc217cbd05f1140923c84b0be2e81d8f60922882685f15c4141f85106b1e22e8828f10e6464144378e23a81d4b70fe47c5725464881)
x88_h4_3_47)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_49 : ClosedState 87 238 (0xc000200000000000000000, 0x40000000000000003ffa800000000000000000) :=
(br 66
(k 6 14 0x17e0ec288aa1231dc570430f60d4630b90f6298318770e2204918b20ae11c6507b18438c3085717c38c738e50c24188f86b0c318c1ac8708712c164438ae4a87d)
x88_h4_3_48)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_50 : ClosedState 87 238 (0xc000200000000000000000, 0x40000000000000002ffa800000000000000000) :=
(br 84
(k 8 18 0x46c3a42b8430c63e83584d2121ec124431c446c590550923a81142ea3e1bc3a8391fc1240fa609230922b8731841ec2884b0ae18c3785f05107605c711942e44a4328d50e60ae2a89246c1b91a0724243947b0ca40810c7504b0e617c328de1ca474278412344749283518c8300de439050ee17ce51249103b1c61cc2b8b70ea0961fc1445f2048906f0ea0ea3288d8891641bc488c60721648725421c2b85f0ed0511bc2b85f46c1bc408378813dc4906e07546c1b8e51ec1ec1b9122361241b91a06e4a80ec3587a19440a1249c85)
x88_h4_3_49)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_51 : ClosedState 87 238 (0xc000080000000000000000, 0x40000000000000003ffea40000000000000000) :=
(br 72
(k 8 20 0x1517a0e217e1e47b0862c813c238432f46a84188a3681646d0aa20c5108d041164530510f61e44685504b0b22688c889106368b60f62b86e9210c120c388d208e1128d84d0922e8256129763646781109a15c1c89287111a1744304d16c630510b21342e82e8c614c37426823906718388923580f43685520c2585303918c358490861122d8de0ba14420cc502585b1c67289a09218c6b0ae3282587b0b607a1e42984109a3186a8410923782585b082134298631740f43782e84d0b61041c9f20cc2a8491ac3c47581d092388318791a41143c869063174651fc04a418590ca0ec2681d88d14c2585b0591ec124388d611a174630830ca0ec2685313c1342e8550da0ba2791233820c6186b0c61b818d211b415c3486b0c61884907a2422d81e8860ee20c1a8492420fc4f03508e18c1e8651fc0d4328ce1661ac2684f17481)
(k 7 15 0x2082b8760cc0ec4844b1fc4a42242c8962a86084f10c2223f87914c12463044a4244412c2b8aa1a409a378450a61d8e608612c398268c614c670889211f218c7d1210e62b8e105319c5b0570e62422a8e104316c338a20491960ec25844a36398e10650861a4608b60623842485123633906127076338730591123f83ea060b214c791ec11c418790490c614c670ae1d471))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_52 : ClosedState 87 238 (0xc000080000000000000000, 0x40000000000000003ffaa40000000000000000) :=
(br 74
(k 8 18 0x4897e104418418aa0491446d03b05512c1b45b0a6072418ca08a1242682489614c2a857057072328ee1121dc5984d1020923286f17423e1bc9105116c3f81a84909e4085f8b21b42e8c602d89a18c2e9021c21fc4106224e248408b23983843b839244454830de0de2a81284d18c6b05b8894641c8e10b909614c398811fc7502d889106154378652f48985f87f2042d44088a1440e6768d124a1542d8631122e83986b1d4670418419a23840d0921c23387306709e124810631c21120e481089244378b61064546b1a40512fc2387710c258658a61b20e42b8c616a398378d6388348208490d2398e10d50823f82b85116c384288ce1c48d)
x88_h4_3_51)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_53 : ClosedState 87 238 (0xc000080000000000000000, 0x40000000000000003ffaa00000000000000000) :=
(br 66
(k 7 16 0x938650a20de8f8471f2114278630811ca4a45c8ee1fe1bc318d203f97e11c35a520e4268368571dc950258470a63f83908622e268318f909418c328f609a3243884915c2dc1c8571443ec298ce4683485922e094288218730a62b8671d411c378690f63c87d)
x88_h4_3_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_54 : ClosedState 87 238 (0xc000080000000000000000, 0x40000000000000002ffaa00000000000000000) :=
(br 84
(k 7 16 0xb6269022e45b82d8de0aa0e42586f2361e42042d91d19c8301b07612c2d8e607e0ec1c8d624a1140a8390961747b03b0961ac2787b1c411c2685b0f23f89484b0a618c3989284d16c0ec7b22618e0e42787b20c8d0bf04f07e4182d8690ce15c8d08909210c6f06f0d219c388fe0e416c259292424085f83b1021bc388ba4882446f0430b21bc2591a16c1bc6384320c95)
x88_h4_3_53)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_55 : ClosedState 87 238 (0xc000020000000000000000, 0x40000000000000002ffae80000000000000000) :=
(br 74
(k 8 17 0x2245b8bd07e24212c218370cf19c2243b83917c2781c90d0f2484652040ee9581ca3e1224944501f06e19c8118c17c2291f05f072114630810c22446f1ac13c338810de2240fc3386f1ac510cf05f0de19c9107e242288258c62f468815430a4a17c399151ac691150c62dc9283f0be22a134318fe09c1b80f84309e1cc3f84511c11c2786d1dc064348491ac7507f232184124b704323617c488de204344690490da19c278c6076134318d62423a81c85309e19c650450de398ba0ce16e09c4084b1741a66184b1d41f8358390aa28847c7f09e0dc338770ea11c6303707e19c318751a45b0630b3494898b70471d4a9)
(k 8 21 0x1da03508a1bc7306e12c1ac5f2041142f85b0e21e47b0790be384398ea0ee0be5d83284f03f4a4688470471dc8104f0a61ac308408be3d807435847204718fb1341c88f84709e0722f87718c1ec204f107a494204378ca228358410fe13c7103b97a0e43f82584909e194269021ec7903b03f2044943384f18c7080c8de2888c86a82a1bc1bc650f20f618c5f0150be1fc6b11916e288d217610c18c3783b1ac2cc01c2f8270ce318fe1840fc7284f07f11c3389a0c20fc3783b0be348711740e4378198d21742285f0f222a1bc228a24483d8268450c24082686124a2243f8961942241d8d214419c3b84f18c5b1191ba0a21ec691192042f8258690be328258470c21dc632a491))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_56 : ClosedState 87 238 (0xc000020000000000000000, 0x40000000000000002ffaa80000000000000000) :=
(br 70
(k 8 27 0xee0b31bc3b8390862245d12717c4087b091102258488c51f62682e84909a12c730490ee17c750e21210e23b8e505f0ba488a60e628812c7305d0be4889e0911541043a8be1cc388488a213c8507097e13c3845d07b1f46705d0820a21fc26a4240432c550c70960ec850bb0fe134911a41cc0fe598920492cc858761142782184f0de0662f84b0e61ec811211821046905f09213c3987b2243ac851841ec858770099662043ba521c43ec4d0772521c45d07f1140923789e32819c308490aa5f83f83d0ee154338611ce2e83a88109a1844f18c0ca0e4f70390670ee3287b17405c338772441ec2087544c1d43d8e707e18c4f16c31c1dcb71ce12c3785983308617ccf1252521bc4707e0a61242684f0be1a44485b1d419c510e706e11c2d86718c9503f91d08e948330390861844f07b07e3e82784d18c47475047254a9)
x88_h4_3_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_57 : ClosedState 87 238 (0xc001000000000000000000, 0x40000000000000003ffeaa0000000000000000) :=
(br 63
(k 8 22 0x12406c1f85706e3c8630631742182e8430761540fc238c218c4d06107e12c108630721142e8a617e0ec208531023381e4810c61740968b8632341e4468aa19c18d2717c20e3185308a1741983188110c2b8ca0f617c1ec2f8631746b0bf0ba19c2c86b0be0790ec058430ba0cc358ca348258630490c62981d8d61041e4470ca3780742c8451bc2085d0ae1a4710338c610c1c8451022fc258330ae1ac7706f0492fc0b83308219c33c6b2144442189283918c2b86183316e14c5d1250863783786b03608c1d8431c47d03585f0f23d82986b06611c5d09607e378770670ae3491206f0f6204f516a19c6a83b08d0b21e4630e90d63b8550631945b)
(k 8 18 0x2461f52516e07d4a4358ce0fc03e2dd2124a0dc338be0ae0c2928de2320dc118258b21ac1842888d0ce1e42785d17c1a83b08224a269020674ac30806a424a408c2186315c5b0e10c60a20e47d0a61ac4a4118530c62f89284f0962c89486b1a48500b84d0761c429a4a1142f91225217216c6892908a0ec7b0720614a40d83b0d60763d8d20dd1a44a48d20e2584688688d4a46e92518c0f617c8d16e252494630d22b836431a4a46c6f03d88a12c2b83907b1a4318e22460e419c9091a15c378358c63cc851251a21e407c2886b166948b906b0f63b4632041143881d8434949484b0ae03e15c6922477))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_58 : ClosedState 87 238 (0xc001000000000000000000, 0x40000000000000002ffeaa0000000000000000) :=
(br 84
(k 4 6 0x8f8450511022f81c8430ae468948ee08619c7f)
x88_h4_3_57)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_59 : ClosedState 87 238 (0xc000400000000000000000, 0x40000000000000003fffaa0000000000000000) :=
(br 63
(k 8 18 0x890de29a4230414c268490d2398135210be3c4630530331cc1f8630ec0ce1cc378770d28b83f0ea18c4b05d096086174590630a63ca222223c4238690cb0d21f426a422084843b12109a3984b0a6222484590c630819c308a60a62183307605d1641d84d18c2fc238331dc124348670ee449c20690b2184888fa0c21f43488908e2b8238650ec44c6706724a3c84116c10c2585b0821bc124308b209618c198431dc1dc3b03d04a1241d89a11c164318b921216c2086917c0ec3185b0c217c650430c60dc2586919c1bc3b8591e48105d0f218c188391024945b86707610412c208b224616c2085517c0e42c8411940e4308791d47b0218fb2fc8b82a8a60d2398410960823d85f8594943a43187619c85)
(k 8 16 0x9091d0920cc222134448e612c908f22421bc2c8aa0aa1d45b0470de0cc1d84321417e1bcbb1961142582b85116c10c308891ca1d8c70610491043c85d0a2408378d321408e1e4248e61761743c8491541e83c83d092298330450a210c1e83316c1542384b214774a41d45b83e8b70ea2b83a8ee0c20fc2f82b8b607617c550ee1761dc9389e24e484794a448c1f46f0b6928638410fb07e9081f85f09e1cc751d60dc851ec1d415c2686f04717c0fc2d8fa1940f28884d092174408710d23b8798750be3da523189085b0962261022f8408ee1443a82f87516c908fb1ec67))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_60 : ClosedState 87 238 (0xc000400000000000000000, 0x40000000000000002fffaa0000000000000000) :=
(br 84
(k 7 16 0x4849486302a8350b6114891210ce16c5707210c10a928650ce474948ea17c0ec328c23d81bc2f87616c214338f61024a4771cc1043c85b0860fc2e83d06a0ca1f4c704b0b61f4709112523b83911d1d44943a8c20b60ec268150961bc6311508216c3c8352247f)
x88_h4_3_59)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_61 : ClosedState 87 238 (0xc000000000000000000000, 0x40000000000000002fffaa0000000000000000) :=
(br 70
x88_h4_3_60
(k 6 11 0x358310664a44a41b84504f1c42d816c5d0ea434790be3d84083b04f08a1d41e4670be3d8770ae3982046f0ce1041b8790dd0b61e47b07b17c2582d86f1747f))

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3_62 : ClosedState 87 238 (0xc000000000000000000000, 0x40000000000000002ffeaa0000000000000000) :=
(br 72
x88_h4_3_58
x88_h4_3_61)

set_option maxHeartbeats 8000000 in
private theorem x88_h4_3 : ClosedState 87 238 (0xc000000000000000000000, 0x40000000000000002780000000000000000000) :=
(br 77
(br 84
(k 8 24 0x9d0d20be07e15c338471a43190a0ce18c2885b0ca24c2f84994e3ec7505392637824c750de388770c90de3c810c338ee07a0cc0cc7329c1a41b8671e4378f61ba24c238328d20ea1a47d8b60ce2545389d1bc1bc348f23f82b82d9a617c4543f8371e4378758ee0f2539020961fc3c85b0c60be1fc3b8570840b6238530a20b61a4790c443c7d8550de16c3902d8691e44087f1261ec330fb08e16c2a8524c86d85d0c61bc3883d8330de538538710de3a82d8650de1dc81035066066538730790c4108772647d0a70713743283d9f616c2046f2440da1a4930691268987b0c61921442d865204879051320f62647923c1ec1bc66a3e17c4347d9070f21ec7525c0d28c91323e1d41d46a8a71bc29c7b03108e4983a87d27444c9712a41847c3797a10a3a8539022648b)
(br 76
(k 8 21 0x22c2d8e20c2164368951bc1c4458be0ae1bc15c1a8b6116308550da17c7507519c33c30867857244770770c21b40cc751a41fa4589121a12a3b8d60de0ba9090d0c20d21dc238911ac7901b4490ce3a82b8c20ea0cc328d60ee3485d84b1e48f03c8ea43c4885f11e3d810cbb1b20444847507543423c2e8771b41bc9506124a1eccf08d0aa1846787b0ee2b84585712a358e609208e37848a1a0414844886d1162f87705b0ba1dd1511e21e0f4710fd0de434388e61ec8109121223c4242d8671d43783688f1ec174710550e23992600d2446787b0e70ee368730ce0d63c8fa0da1e40e4349b207a1b4348530b61e44786708e8a82a88f16a1d46106b2441248b0570961a4770cd0ee2e83b9150e23e8fe0921843b8810f60da3e8138231e43a4798fe22a4842d8612343ec1392224c41c4987b0fe19c1d4368e63741e48104ca7)
(br 83
(k 8 16 0x7d1249285f0730be37825c950951fc4188a8fa12a1c48b097214bd07d33c0d43e8368ee1845d0418850ee22d232260973242d8951a41443e85d12a2c8118b902e308638e31c40c2678410a219c791d440c25c6d06718419c7906d0e2274298e61fc4283387f12e2c8218610ce418f60e717a238ff1210c22446f0a21943c83187312234c9d0278da31c398911fa1924e9060da919021031942382885b0ea1f4690c21c40d42f8470f633c4b8f20c2408408610ba4185c87b10625c85122468878850e61c440c2041188616c3086d12205816d272120d41e88106146c3988505c0c2338430b609c0c47300c0ca4282c8690c21c47303c1b41e8248652140f47304c93)
(br 65
(k 8 18 0x4a1841b4328850e25e84d03f8910ca1c4bd1740920e4b90a21c43b49289718412e678e31161fc790368630f25c8f91a24a820879214750610752f46a8c90e22446f0238670be3087f09a0e444c0b8790ee11c1b44b92a3a87103d45c3246f1a4122288488ca1744284d06d1223082e8d21c41a44286d0a2184388ea49824c5d02a1144b81f86712e3486f0d11d47d04f0be47c2290b09a2561d4930690ba1d43e8863d87889285d09e17c6d03d0da1f48b09208e3c89288b88b17c2787722a3988a87d2441e44890d1264a80f85f06e0ee2786f184810679170fa8984986f13c2e8868750c23043492a4683e80a6184cf126868d50fa3a82f85d0ea3d8278fd0e20dc4983f0be4083a87d1bc9d)
(br 63
(k 7 20 0xcc2080f41482108294819a3e04c188388da05b08e208b24988983d06d0ea244331ec1d42485f1a41147690b0b20548f8898610b23a8de0be1b43482c8de3583e8710ea13a3784889d0da3d8690ed24c5d1130374248b8650390ee3086f20406e1bc238772042e81bcd522e19c1bc9d1d4348f20921022391f0ee17c0926a86d126274338ea10224c5d2541d44a8710710fa648719023548b)
x88_h4_3_6)))))
(br 78
x88_h4_3_12
(br 76
(br 83
(k 8 19 0x44c1847123419c4b8498b644c228218230a612c2b8971263891211a12a3787308916c3589306525c7510122225c484731260e625c208b60631b44985b14415c398e215218c3a8d63e840c2a92e1841d46d0610da15c5b04b8c644c730331fe0c41d8570331cc19c972a419c4b91a3d80c4970da0da2d8610972a418c731dc454299210ae04e25c650e616c25c710298e60ec2b8651ec7908a8da242308490fb1a62fc379521e4810710730aa9083d9520aa3c90e2420cc289150e12122d8790d30f64b83d91a0aa16c8792a02a5491e1021146885b0bb0a616c790571c432c7710e10221c9307910209c8f2444449090b0c20e62e4478f608e0f43787920444444841102438188750c21dca906f0f23882485f2447f)
(br 68
(k 8 20 0x4441d8471b42e86905324c12c1f8470b307611c871263984392521224c5705b18408c1d8531261cc708ce21e10c5f00ec7306d19c2d88d484175110c21c448488896378438438b21bc6b12905f08e3983b08614c498498670869085106f11a21c498b60d21bc9086718440c710f70261b41242a8ba11c434198930de308510f71c46b25c49c2b82192e1ac7706706738419c811191261dc6b04905919c6123c0b61bc2b8770c2068268551c20e4468ce21c478f610e44421c379090e62d88c8d61ec04c2587b0e614d2107b23c484198430a612a358378c21c4888ba2420e43d8f10862f8fe0490661c45ba4a0d647d1907e0862043984f0b2498498748930d62a8ae12e1041c45f21e378248fe1ec8b)
x88_h4_3_17))
(br 83
(br 74
(k 7 16 0x6b0e622c2fc398c619c47c868450960ca1c4630691cc1748f15261818c590d62a41acbd1bc1cc3490115c1bc618770530da2247311b0da358194152a41ac278971643f88f1163a81bd050a946419c4b8e212e2f88b23417c1242f9221cc8c8bf2040662143697e0f45a88785508640c488de182244448b61761ac458a20663284591a0625483288d23c8701ac5b0ce8d8348551a616c388e643c13c4490a1aa194399162a493)
x88_h4_3_22)
(br 75
(br 84
(k 8 19 0x651a42e86f0648d60ec658531ec1540ec2b8fa17c8b0672363ac1b8f20f243c2485b0da1f47311720e1d47106f09618c348348750e23d8ee0f618c3491e0d309e164750de4a818d170d24188383f0751f65b8cf21a4483d8398ea116144890e21941443286d0de1c43987b1a4930dd052414328449260d62884b0ae0ee3487b0771121ec6f2440e63a82688b0c28185987911e18c39a1a15c424399121ae1942e8670e61ec93103072134288930de15c912340e44983e9820724582986b1bc2783a8570a61ac7b0e20e622c950fb1121ac3d90324487)
(br 71
(k 7 14 0x9583f0ae1944a83c92210a1cc368c61161cc18c8588347c3e92506b0c64296e0fa32413422a361b47b05d0961cc3b81ccb71841842c8fa2269387b1d43845b8c906b2143a873048a361b47b0530f616c7d1a41e43e8d90e60e41ec318731841f45707b31444c4a8ea0aa17c2c8610ce428650330b618c398d24682c83f05d2dc1f43991a0fa3cc468d21d489)
(br 72
(k 8 21 0x468b61b42e82d8490ba1bc530b70ba1bc368be18c10a234b9092252184428ae18c368ff164268498498a218c24c6f0530de18c5d1942149585d0c61ec6b06f254126378570c611a3d85d07212618d071c4252468468c61ec7709317a17c0cc3e8498be2e83d8931448301c84d0d64a45c9a62cc1c42e88511a498598931646706f22a07c148370960cc288498d52342f8388ae10a12c2d86f0d61dc4185f1946903b0921262e84286b0e22b824c571a4379120330724683f03b0a61ac6f0471440dc378530d62b8830370a61bc5d0631a23d88587b0de348f21720932e49485706b126328b236414824c650ae3486e8f21761ac318832542dc708572241f6225291062544909321487)
x88_h4_3_28)))
(br 73
(br 84
(k 8 19 0x23e0ce358918510061243786504919c7511e1661bc1984703308e478752264288f91308f1ac7306b0de4382490d1fe15c3982991e0ec8904485d0c2254358de3244286522c1446483588f21c3981e8871a421c2e87543c17c652041946e85f1ce44c378530ba11c44c4091e47c7f06709e19413c458670c6428828de25417c2688f0b6398208fe10a19c7b05f20e194398ea0de19c298750f64491a0a214c6b84386f0f61fc6910223e35c2b91a11621c6b24411e40836871122225070890c28f8950871d48981444f07605c4483312a18c3a84723483)
(br 72
x88_h4_3_30
(br 69
x88_h4_3_31
(br 67
(k 8 16 0x24a46c11e90a2e1c41c89583789a1d4238b61d61c45502a90648c8d85b21e0e4938608490b63785919c11e5d8e309616c3144a8761ac2a82a86f11c388e61021660ec408bf2542fc7108138c2cc4d06f17e16c348fa14c0f45d1fc12420c6d07a16c2c90309e11e2a820c170aa164670e643c42c288710d6378ca0c11b41c8b909a24e408550b20b61cc2c85519420c5c8810b63e84a87d0fe43c690731c46304308e1244786709a0961ccc50721d61442686f18c0ec2589e1ba38c278811d485)
(br 68
(k 8 19 0x18a2544281985d0ae1bc468760e617c2146f0ce14c1bc1988d1b634a420be1d41f4838da15439a22242288469110733042382883f1546104a8e6184428590fa7883386d06d14c3087d0ae758348eb0da46c46c7509511e3989605511a908f10470ce3a8510c220e15c3a8951cc5b1090da1540dc1d8c223c2d8428c111e144308ce042254308e635823c7b89e0ae19c42a5206e1d89087311e16d1f05b0de234698690762c8f608f0ae10c3da4e11a484938471844741f84f0d611c7302187b0ba2f84106a1640b87303711c1cc6b11e3388f8731b481057096134288530d71842e4248ce20439c6d02890a2a82386b16c11a1442d8ae19c1d8470d6398358810721ec691c41b4348670c223e388309021da19c408f60da3a83a89621a47c3a83708e0721ec6716c46c6b06d17483)
x88_h4_3_36)))))
(br 71
(br 84
(k 7 14 0x47c898ba0663241f8d212c0fc2b8a20f21543286d11346c4885d1ec1ec458610b70961ec9112a318228898d22542985f8e724415c1c8fa09a3c90e0331161a4309013241445f0961da1148720407e12c2b8d20be12c459020d64843990e10234c438e718c8505d09621c484458a21ec1ec5f1024480dc1da420aa1fc5b0960fe3d83d8a620613431a0205310220c5f096154348731848d)
(br 68
(k 7 17 0x22c490ce0fc5b82d8610fa15416430a361447b05503e11c8483d0a216c89812c2d87b1fc7b86b184488d206b0a25b87b06b1a45704107b3046d810c2b9161ec5109618207c3c87b1ac750370674842e8339c21042882b85b44c3091a1760f21b5250573741ec410a224a08a2e9220fa8990e04897a1ec5d0ae2343a8238510b62346917c38c3b85b05f16a16c6d12513c16c5a82787b1dc6105b0963382685b22c22c750470b63842786721c81)
x88_h4_3_44))
(br 69
x88_h4_3_50
(br 67
x88_h4_3_54
(br 65
x88_h4_3_56
(br 74
(k 8 18 0xcc298d91121ac1023c8490d61a46306b2425491906d0de234548ea0bf0be1dc4a43087747c810530962322d83f0d63789284908e14c2cc5b06609614c358be06e0e435853194378ba17e32c3588f86b1dc7681348108a3b45f0720ce2e8c621211c6e9292322321bc6503709616c7908223e1645f1d421a4082f8ba12c3783f06f1ac8902586348c9485f2324682986b0960ae3381d86718c2086d2140be468630650de3a9523f83c87116a0de1141386707e12c2b91209e15c2f84705716c8d0570d60fc2f86f2040de0743b2a447c2785f08e428164d509a0543687508215c3882b8c60c61d4a91fc73)
x88_h4_3_62)))))))))))


/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp


private lemma fact_lor0 {f : ℕ → Bool} {v : Bool} {a b : ℕ}
    (ha : Fact 238 f v 0 a) (hb : Fact 238 f v 0 b) :
    Fact 238 f v 0 (Nat.lor a b) := by
  intro x hx h
  have h' : Bit (Nat.lor a b) x := by simpa [AtBit] using h
  rcases bit_or.mp h' with h1 | h2
  · exact ha x hx (by simpa [AtBit] using h1)
  · exact hb x hx (by simpa [AtBit] using h2)

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ h3 h16
  have hxq : x = 87 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 87 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, by omega, fun z hz => ?_⟩
      have h := hs (z + 1) (by omega) (by omega)
      change decide (c (z + 1) = 0) = decide (c (237 - z + 1) = 0)
      rw [show 237 - z + 1 = 239 - (z + 1) by omega, h]
  have hfr : Fact 238 (cells c) true 0 0xc000000000000000000000 := by
    rw [show (0xc000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 86)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd3))
  have hfb : Fact 238 (cells c) false 0 0x40000000000000002780000000000000000000 := by
    rw [show (0x40000000000000002780000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))
  exact x88_h4_3 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3.result
