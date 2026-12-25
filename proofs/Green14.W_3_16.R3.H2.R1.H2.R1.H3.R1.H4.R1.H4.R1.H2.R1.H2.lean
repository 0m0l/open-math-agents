import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2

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
private theorem x88_h2_0 : ClosedState 87 238 (0xc600000000000000000000, 0x40000000000000002080000000000000000000) :=
(br 74
(k 6 13 0xdb1a6384df0fe0710522486142435cd110b0c61543f9160be1643788b23415c3183323c344848630e223c9103b9a222c310710de3643483f88f0a493)
(k 8 18 0x2ba0a3d48a82a81f0c63782e8ee0410f20a81f1fc3ec1bcd10294243f83c8fa22c8502c88107c3b8310610fa11c730ce2120c47b0660121dc408fe08e1fc1fc3b85f0548b22403712c430ca47c33c8504b0e2378408651ec8307b0570726881e4c51128b8630151121d41d47d1c40fa1944587610a1944701514c7f21c0713842581f0b60a44907b17c1fc1f42c8810c60a916468164750751cc1b4610d20be3e815cf123212c811060d218414481214314871120ca39c2d8c91064582b8590631fc4091a4782f8149a606321c339c214c308148e11bc1dc36a320ee20c1880902a0e42685f42c4643b8870164581c8431021848d06b256134218570c22248f2441bc4586b0fa11e15c4122e43c244d704312c1344710a21c4487181d88e11a298d70591222144b0a493))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_1 : ClosedState 87 238 (0xc600000000000000000000, 0x40000000000000002000000000000000000000) :=
(br 79
(k 6 17 0x690e21847f06d0e61743886520c384750f21ec3e8258650f24082f81f23434c3788d0fa42810cdf1ca3dc8b04198a22c2990b11a1f4870df1ca3648902386b07c93)
x88_h2_0)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_2 : ClosedState 87 238 (0x8600008000000000000000, 0x40000000000000006016080000000000000000) :=
(br 49
(k 6 14 0x1f45f0921742a8610da0be3a89586127c0d40d4328291ac2082885e13435c368650a22f86b89f14c8b0490a21a48d08b20427c3592b0f64289d)
(k 8 23 0x28862124308451743386f02086122c17c229060ec650288550ca1f43088a42c3385f22417c06522c4186f11e8b8e71146908f23e0620ec691c442c104328510c24581948b1a48d0450e23ec3843d0710d2158468650e22246127c07a4586108316647841a2e0e215c258761541849f11a368148710d21940c43686523c1b48d129216448114268e2234348378530d63e86527c730449861ca2b82b8d220c1147b8e327c7705f1060564f8478da12c458ea0b327c4184188212c38835912234790790378653445886d0ee8592b07605f3444b0b10f2224288d61c48d82882586b43c9391b1cc9d01a4c509a3449f11207a1cc4493a2fc468f613a14436820c7705127c708b10da8592b07612c1c4368d608a42c3689f1ec8512310b2463289f03b11e27c7109f16e3b82287b2241e46703b8894a48e8f927481))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_3 : ClosedState 87 238 (0x8600008000000000000000, 0x40000000000000006016000000000000000000) :=
(br 67
(k 5 8 0x22e1a218c7d10b0f64482081d88113e7d8530fa22471)
x88_h2_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_4 : ClosedState 87 238 (0x8600000000000000000000, 0x400000000000000060d61cd000000000000000) :=
(br 65
(k 7 15 0x4d0810d2738628e20d42065b9231ce10c9086b19412c1f88f8d21c41a46d11a8b81a4488be6782046d06b1cc34a1a08b1341c8368910ca33c2f07711621866053047204348248e21944d06d1020f42885310c1643282a8e21046b1bc20439c8b8910e23d46b01b086348f61f2474198bf0d21ec75)
(k 8 19 0x6290d0b63486509118c1821248c91e16e4942f89118c2984648f1a47105f0c31c41981c85511a1948b05b85d0721548b096358478a605f2341948b18c11e468d2368244650b31a42e8610da0be16632853234388de0c50a611a308690aa3886f0d63380b22b91e0d615c279161162985b0bf1bc1645f0ce2320c42c92b0ce2fc348c61162fc45c7391e368ea03323c1bc1e8570aa4884584786b1046d11b0a6388648510b21944888f0ae3481042b16e3a8268391222dc198be0823086310303291e2446b0911542f01e8750b29488c8550c6478ba07530c3182a86b2445b8ce3b83dc36a0a0e216422c4d08d18432a360ca1f83287111a2a8458ea0b23581bc911a47b023529091194b310b0751d23283286a1348f0bf11e358328f524a1ec3586f1c43448084d1222dc772041943685d02b0521847504b14c34823c3282f08e17c6d08f14423c5323473))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_5 : ClosedState 87 238 (0x8600000000000000000000, 0x400000000000000060d614d000000000000000) :=
(br 67
(k 6 11 0x1941783288e23c3444683a91e1c4419820ca2350308f0ee1c47d88b08a0ac5505e84109a4183a86123c368478ca0653342686f1dc08a2b8750451b4378e24081d46711a122234830c61bc1d42c88f1cc3b82a8451c453)
x88_h2_4)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_6 : ClosedState 87 238 (0x8600000000000000000000, 0x400000000000000060d614c000000000000000) :=
(br 60
(k 6 13 0x530b2474165232cc1d4158470c61661648b1ac22c6502f0a605e1ac2a85324471065116234810651024380e48b05e0a4308870a61ac21c55063082348811dc0ee8e88b2562f41650d11d0821ec3285f1d483)
x88_h2_5)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_7 : ClosedState 87 238 (0x8600000000000000000000, 0x4000000000000000605614c000000000000000) :=
(br 79
(k 7 16 0x1dc3788b0730f620c458ca065182418b30e621c22c488f61223b8da0a6464618871c40f46587b1163143043287120c7503882e0b40a81b0612443b8ce06522c4ac1884120c398488ea1c40e21ec831dc6903892910e6587b0d235c4583287120c7902c9060ae3891a0ca25610c1b43285e0ca3a87b20c2cc1c8d61c210e2682d0d6106194751dc1b46588d1c481)
x88_h2_6)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_8 : ClosedState 87 238 (0x8600000000000000000000, 0x40000000000000006056148000000000000000) :=
(br 62
(k 8 20 0x10e1163a83a87a11e07a23c8716c0ea1581e88a418438e51ae1164188e10623c3a8608d21c4530b718623c5f0750370d211c1445f0a61848b0690b246821847204438c60c620c4383091b47c468430d92043a8ce10e0fc1d43884920c348811ec0f60f4104388ce418611ac17c2788691621c478da05f0831241e89a10e2044304319c21c3385b1d4358de1ea1c420c8f05323420c2986b1741ac670f6398458751ca0a64388123a19c378ee06122c338870d60e2164439063c86886b0510ca4586105321c42c3788b16e1cc8c8472040e6409190c23888d08b0c21c41948111a348588f21dc9f)
x88_h2_7)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_9 : ClosedState 87 238 (0x8600000000000000000000, 0x40000000000000006056108000000000000000) :=
(br 66
(k 7 16 0xf41860f47505709a3691e0c61bc1443790e3885f84106a16411c378e2162478d60b223c388570de3483a84f11618c3483a8631bc1c4318da0d21d8a624642c378b719e0ae1bc7117c0de8583d16e1ac9388b06b14c8c8ee0290d21881f1cc0b23585f1050aa0b47102d07a15c2e8ee3c82352906f0a6464348e20aa4647727c0d61e86f19e0723489593e0e20f4750390ea134378a64186b839a321e22c4530710c2358958710c227c2c8d23447d)
x88_h2_8)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_10 : ClosedState 87 238 (0x8280100000000000000000, 0x40000000000000006402440000000000000000) :=
(br 44
(k 5 7 0x23a1a4830a617c12c4a89d0be1e46b11d0f217c2744090626477)
(k 8 18 0x174c519a17c308690910ce1a43085f1f40be1ecf70451fc650650ae0fe348710ce17c9d0dd18a3241f45d0dd0ba1142893a08a328d602f91611c258690360fa3587a08e48822c4507c6d0438ba1342a84e8451442984381f0aa3688d87b0d622c388511941ac3d8be0da3081384121e349060d60d42a83689110e3744c87d1142645f1dc0ba6e8488fa07a1ac3f93a3c86287b10d122264cf0830f23585987915c0d63c8690be2448c8991b4750788fa08a2642a8611940aa22ce7106368439191e2144750c905211c2893a408228228ee13c2986b0ce17c46c4090616608c238691941446e8751823c92a0ae2643889d0ca1a43084e8f22542543c8ce096114348510ea2645f05509d08c3292301e0a2184430d22442745f0951e46b08b01f0ae3a86b0be19c3c8da1661144c83c8d63b82285512a1d41dc8709614411c358ed194810408e508a4182f0ee26419e1840e9061444c82317c1e4671ec5b))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_11 : ClosedState 87 238 (0x8280100000000000000000, 0x40000000000000006400440000000000000000) :=
(br 73
(k 5 13 0xf219423a561741c8238651a42c87a90b0ca16c3c8711ac35c510ea0791ac2984f06517c488fa07e14481)
x88_h2_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_12 : ClosedState 87 238 (0x8280100000000000000000, 0x40000000000000006400400000000000000000) :=
(br 66
(k 6 15 0x498ca15c39c2b8da12a4184989110638845883184194738570e220c690330a23a89d02589913a2f8650c21a47b09d132114598ee0f61dc4185712a3447904e87b114328fe13a34459)
x88_h2_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_13 : ClosedState 87 238 (0x8280040000000000000000, 0x40000000000000006400500000000000000000) :=
(br 72
(k 6 14 0x8a154368ee0451dc3e8b20451dc530ae25444c2984d0b22546312607a11c288370aa2545f0d118a14c4a8de0c61342b89312a3288c8750d215471)
(k 8 21 0x1321b42a8730de3e82652b1663289584e8a24188582906620c899290931944c8c20990de22c7d09319444c831a40e63f83aa320a64e811cbd07a1143a91d13a348551c40f695871132162264388731147706f0d222c308870e20aa1a4832522643dc2b89319404c3089d1dc7912b0fa0a41943b84d0ae2884e84d0961bc2b8f20aa14c6113209a15c3091609a33c4e8f624c154710790834ac4c8711cc27449865082314388d207a184388731b42cc628ea2f88586d9323ac1344987309d1a6318570de154790570aa308690d303e1bc348e24a842c992260e420c1f40f1442c44a8d21661ec1548305713a3b8511e41948b04d11615c611740f64c8f11d212c7584e8951e42648b1e60ea388748991a45901cc991e233c2b8932544043289d0ea254771290ca2c84e8951c481))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_14 : ClosedState 87 238 (0x8280000000000000000000, 0x40000000000000006405554000100000000000) :=
(br 60
(k 7 14 0x750991f648c550990aa3689d0750aa4984c8bd10e47c0fe5c899196368264b523e1b45508b10e2e89307f274710918610fe2e8308690b63a85503587f48c938da0e21ec8582947c0f43f93a418438308752cc6582d8990aa3686588b15c48c6b07f2741ec930330f61543883f8da2748319438c3089d0d30aa1a41e89d1fc3e44e9062164c8ee09d20c1e84c89d174328418991b422c550329062744c8d219c0f64189d1d45f)
(k 8 15 0x1fc438aa2162683d04705120c3d8770be4e81147f10e22c990870aa1ec4587f0150925a84581c8fe24c46c8307f2c52707110621c4993a1961cc3d83596617c991d413208c4393a13221c710550be1344387f1323a84c91609d48c389262e8458870fe1ec1ae1542990615c388930831cc9d0770e21ec2685f0d622c991271162744984e90623e10e3888b1262983f9321262f8ea308228b924e0a61fc1fc872744ac4e83f85520c7111613a314309260451ec658229164c8ca16a0651fc3b88706f2cc9d08316a16c9389d1263a821c650b61fc32c328730f62cc3b8de4c8d20358550fe4e90613a4383f8ca13a12c5f1271320824e8ee1061fc1fc9d0550d64c8f61324582a89d1321323d88704ca4639c2a88322c7107524c6d))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_15 : ClosedState 87 238 (0x8280000000000000000000, 0x40000000000000006405550000100000000000) :=
(br 62
(k 8 17 0x208f21a42d4368c21ce3881e85505212430a2e0921a45887902f0ea38a4616e4941392707206b1c4268ba05a124328de0f20f23886d48c7f06d19e1cc14c308710fe1ed1f24e0f2124308288790621787148c9300a8752d4698330710a441438906106289191190311a4288de0520e4730cb1940d47386524e3c93a063082958691da18e19c610831e40ea658ef0f69189089a0ea0e4710eb0e22e90e04d08a1c48310f0620fc438a22463e424a4e08a24c1887f1e403148c879170c25c8e924e3291608e18e3c83d0a2424328328731bc99)
x88_h2_14)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_16 : ClosedState 87 238 (0x8280000000000000000000, 0x40000000000000006405550000000000000000) :=
(br 44
(k 7 17 0xf61fc9904e8fe21c7104e8fe3581141e9322746e86f1dc1fc0f4144712748309d1741fc6504c8fe21c418d20fe0fe4e81185509617c3b8871c46d0388a61543586910e2641ec4c89d1fc750871321940dd2c52b1323a8738871b48b09d0368510ca92a46052154458721d63ec398f10f62646f0491162645d1f42163f81f8550470ba12c7f20c1548707f27421c4e8ee0ba30c388550de22c7d1e41c40383482d1d41d4c50fb1f493)
x88_h2_15)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_17 : ClosedState 87 238 (0x8280000000000000000000, 0x40000000000000006404550000000000000000) :=
(br 72
(k 8 15 0x8a1543a8458b221c14cb304d13a1741443785b13a3a8d609a1142a85d05b1d46e84e8b315c22c3a90e3883543c86b1324e83c8aa1341142a8ea01c7703186b18e0d42a8f242478814459132378fa0ee38c0e85912609e2a8498591ac650268d621c274710791d41144986b1941543c8650ea3b8d20a64a41d44e8e20a63283a8ee0ca3e82885b0f2154329151ac13a3887d09d194348551bc1949490e2641d4228651846704f1ba19c1c4870ee0ca628610791d63e91513a0470de2783d31c6d)
x88_h2_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_18 : ClosedState 87 238 (0x8280000000000000000000, 0x40000000000000006400550000000000000000) :=
(br 74
(k 8 24 0x721042486d90b154328248c204513a0e46309e14c2446f12619c2f82446f1ac4c80587f13a308fa0de0de2752323634c2e44886b19436c990c23a8264dd1a62d8758e11320be3a87d1222c83743285b0d64887f12617c2a8948591323e8e20990ac8984509a2743742889916a0de2745b17c1321b86b0c627465047132388ee1221bc2d8651261d46904884b09a48c6b06f1223183f8911540f42a87717c48c488ae18e0f4610b307e1fc9d09d16c1fc2a8910be274651230911bc2647d05117c670b51a438c8390d0fa35c9306507e1fc8d8991d441c244350e22c8f218e1648790505a3c43781fd1b0e2328e605b0b22643f9ba1822d42c8f22362446f0990991dc488ca3680ea7591b07e3c86904114434c218c22120e43ca1616483)
x88_h2_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_19 : ClosedState 87 238 (0xc200000000000000000000, 0x400000000000000025c35e0000000000000000) :=
(br 61
(k 6 13 0x3684b0aa1043c8408410f2538590538f20e42c8be0aa1b4610d719415c208590ca3a87d06f0ee1fc2f8a71171d42d43286f1b43e85386d0ca4082f8751e49b)
(k 8 17 0x5e86f09a0d25385706f0d61cc3189b0be15c44ca71d429c358d70ea3b86487708f895464368550651849383294e066194289363a814c3986b1363a84b06915c7923c09b12a1346d08222a124710b22321344d8f2184328de2324ac1b44a91f30c6304792a12a3584a88a1d61846d11515c1942894e1647522c2f4164208491923a8208491923785e84b19e3243246f26c4348c88f06d22c1bc119363084a88f0ae1848c8918ea4ac4d8ca17a1dc5382592a15c1749b1c423c3a89b1e43ec358679361c4691fc174618a70288532323191626c378fa0b618c1ac6f0f10411ac3285906b0823891609616c8791923c18c479010de3483181b92a15c9186f1dc43c4789524612c23c610d23f8478fa22a08c730318390c21348f07d22ca706f09a1843584a8fe23c1a44a8ee21a454478771d41bc6508f0ee1bc7d0c902339ca726c81))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_20 : ClosedState 87 238 (0xc200000000000000000000, 0x400000000000000025c35c0000000000000000) :=
(br 65
(k 7 19 0xd62f42583584d2041c4511010961ac2049b1a4204358f60de45c1b8c51aa4541544d8ee1c23d8ea23e0ea4d87b0ee3c82884087526c3c8fa0822f4858348f21ce12c710411fe3a81d8811eca70359021a43a8408f62d82f46f0f212c3e82486d1d48b0410411bc8587b17c3b4758510d239c858538de0ea3d8c20e212c3d8379020cc1f8ca0d22048f0ff17a42c95)
x88_h2_19)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_21 : ClosedState 87 238 (0xc200000000000000000000, 0x400000000000000025c3580000000000000000) :=
(br 66
(k 8 19 0x3286122c3882a8c60ae23c278d20720aa318408d211c6b04d0d63d8238810c21ac228de1b61720a42687118c4587b22a0f23582a8370530962b8410d61146f1d40ca8c8552463b83b4459021ec2f43d8d608212c3c8ea066349362320ae3a84504d1bc938e62561dc1bd170962542083b0da3f8258cf0c9136348678f6418368cf082144204690510da20c750791a23d82883d8f2194398de5383487b1723e826c690de06e29c3b8ea08a3248c9131ec5f)
x88_h2_20)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_22 : ClosedState 87 238 (0xc200000000000000000000, 0x400000000000000025c3180000000000000000) :=
(br 70
(k 8 19 0xcc2385904f0ae11e2a8ea0d23884587908e4d82c89b0ae0aa3a87117c15c3c87511e2d8248610aa3284a84a8e20d23c85d19c3e8638450710be3845912a0e2164238530be26c570611946f06119e4083e8790e2204a70330451bc738408a70a21a43a89610229c7120c1842185b0318c22046722a0723c81c87a20a4544f03e14e288551ec1347b82a8510d22b8811cc17a1ec3188b1842c8758920b212c318d21e41ec3790229c7f0788eb12414c7084109a1647506f0f11d4398e20ea0cc790be22a4586981f08e20c2a93629c85)
x88_h2_21)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_23 : ClosedState 87 238 (0xc200000000000000000000, 0x400000000000000025c2180000000000000000) :=
(br 72
(k 7 17 0x10d0ce1744783c88325608b0be23c33a3e4ac632f425822c6b19e0ce3084d863194810698e1204628ae0d623c338358631363c8710ee20c690c5186102358570c23782f8218810ae1848b1ec134408cf086184204308ce1541343885f15c8d0249860924086391a53813c3b9020be3d8650631444183d8960ca314418d217a1c4570490be3781bc490be4682485f29c85)
x88_h2_22)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_24 : ClosedState 87 238 (0xc200000000000000000000, 0x400000000000000025c0180000000000000000) :=
(br 73
(k 8 19 0x898fe1cc1cc6b0490b2072308da246124308530b21442d86b0731ec16429c6b20e458ea11e1b43a8591941b46d8b912a3482891b17248c7882881f1d43d83b05b0a22b83a8fe194194731c40de2883b0b90b2298690470de3583494e3e8608510b21a422cc90f61c48d07d16a0d48c88d07d10c48c3ea3e0863a81e8c90a2234a71070ce29c650a71ec14e3a84d1162c90202b85f0e61f4f10761ac8091e08a1444086f0fe6887886d1c436c6786d18c3fc71a26428828650aa14e3386907d1bc4747b11f0c6388268611163682b8a721491)
x88_h2_23)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_25 : ClosedState 87 238 (0x8310000000000000000000, 0x40000000000000006480088000000000000000) :=
(br 62
(k 6 14 0xea10c630d60da2044a85b0451ac671031f63dc5f05f0d60bc278671cc2c4338de076134918710be1bc7b01f02e33c6194e0d61cc1bc538f60d64d90a16e30c378ee0ce1ac79)
(k 8 20 0x5385701e855474429023282384b0aa01e12c308a718c1682a88526c18c5b06314e408da11216c408218a718c4a8ea0751124d8950750ae29c631a40ca174891250ae4284485d17c394258da2547e84a8fd1d410c2882e86522426c6d2042044294e3585386d0b719229c8d05b0da4a86b0cd12a29c8119c1b4308650aa12a12c850ea1ce16c8d06722a2142703091a3f4690e30751944d90212a204a71bc06e1a4630951164745b0b90ca15c5f0950ca14c3488d0c23783688119c2546b08129c7105f08e0aa1a48d12a12a3786714e14e42837902398928950be0d4328348fd19a3688d84a8d626c348590a72046f1dc4742f8330b70d612c6908e16c12a258318951d4338de0de16c338458951ac4d0d70c219c3a8ba23a12a1d46f2043742589b0aa3682f87f8672544294e3c80ec398359ba12c5c99248c3b81d84d0ce4088e86511a388348811bc3647280e86935c3642729c7b))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_26 : ClosedState 87 238 (0x8310000000000000000000, 0x40000000000000006480008000000000000000) :=
(br 67
(k 5 12 0x551cc2d86108d14e3787d04511a3381bd0d0ae29c6907d1dc204538e20ce0cc2087d1e429c7b)
x88_h2_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_27 : ClosedState 87 238 (0x8310000000000000000000, 0x40000000000000006480000000000000000000) :=
(br 63
(k 6 16 0x4a89b0610e62a8450b512a1e84d0f60e30c61dc4aa3a3f4751011ee4282f8452241e42290e12a2146d06d0c61ec3785f0d21cc4391a04e26c1c86f0770c63a8871f42548f8409c63381ece51c636ca7)
x88_h2_26)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_28 : ClosedState 87 238 (0x8300008000000000000000, 0x40000000000000006490480000000000000000) :=
(br 68
(k 4 5 0x1629582b8d2045494810bf06629c7b)
(k 8 21 0x6507e23c2742286d0c22dc574ac4042b82c8851cc1b84b08a4344d8388650b219d0902b08a0dd2520411e2d4148372045b81b8452742146d18c08e2a84d0451943681587324e4e88f0390a41b44093621a2cc1b90611e3082086311e2745909d08218c478be3484a84a8724ac254650452142d44093608e4ac3193a3784189b21a10a3683b86d1364e82084b09a19c4d90210607c258810a22c88e8c60cf4ac1144086d26c2149d1bc4a8390811361844e8ca3a8588d519e23a1944a8de0de3191305519a1142686d2048b0950952043186f09510623c750da2747902699a0792042f840936494268ca1c21e83286f0c61043585f0e21e49d0cd13a368158e10ae11418c590c206e2f86f0da4285a8179362144e84e8be3982c8630da3a8f609d12a1446319e1f22c4338de16222c690390ca26c751f41f2588918690e612c8107d0da3344a8de08a2143689d1623d84e8c51721ec808631d4a7))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_29 : ClosedState 87 238 (0x8300008000000000000000, 0x40000000000000006490080000000000000000) :=
(br 70
(k 6 20 0x1342c8c619c3a86d0551943ec3a86d0bc1543691e05a1b49d06d0de208368960663c4238be0de0a473065072106378470523488483922434c2085506f1a46111309a1043985f0de3d8138390de18c7d0690be1f4a7)
x88_h2_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_30 : ClosedState 87 238 (0x8300008000000000000000, 0x40000000000000006490000000000000000000) :=
(br 67
(k 6 12 0x8902b33432c3791a10a1d41542091a3345304529c14c3d88914e2681e9fa14e38c3a8fa20a39c748f32740f47904e88a1e459)
x88_h2_29)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_31 : ClosedState 87 238 (0x8300010000000000000000, 0x400000000000000064b0f08000000000000000) :=
(br 61
(k 6 14 0x3b0f70f40e82d07d0d40ec2b89a06a2e83b8390e22282287719410c7e84186f274a706313a13c6d06f06e0d615c378a72742590a05e41c2e83686f13a538851cc434274a70ce1bc79)
(k 8 17 0x1941c45913a13a1d45d0b609e2746905712a33441c2893a17425415c9d1d4630550cd0c42d8490752140b49d01f06a144170511146f06aa3a09d1644a8ea0b40ec5d0d516e3e8e613a10e3e825a1a1bc4752519c2fc338598cf0ce3e84a9d60ce4744e8761cc13c3386f1446b03993a15c1685d08a07d31c3184f09a2746b0c905218c750f919c6d0668ae23a9084a4fd4ac3f4328870e42781b83d23a214278591d430c318fa08618c8e8950fa3584393a23a2743e8951bc7702a8494341b83f13a13c2746711524a378770da418368e91a221c1544286d0d68e8358670ee21c9d0870ea09c36a1a13a1b4868de04b10e8686d20ca70a70e30ea1645388509c678688d527420c338870831d421c4d14e1a8678eb09d0d4338de1b479))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_32 : ClosedState 87 238 (0x8300010000000000000000, 0x400000000000000064b0e08000000000000000) :=
(br 68
(k 6 11 0xfa1d22fc3b87613a1743a86d08a898928370721484387d0ce6584389a21249483022855274328750fa2d4a7)
x88_h2_31)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_33 : ClosedState 87 238 (0x8300010000000000000000, 0x400000000000000064b0a08000000000000000) :=
(br 70
(k 6 12 0x9e09e3984b0f615c1f46309d12a4342b8de10644420c6f19c1ec3386309d1bc6d0670aa4944a8b60aa1b44284f0b618c2b8ca0ce07c2b86f1061a4a7)
x88_h2_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_34 : ClosedState 87 238 (0x8300010000000000000000, 0x400000000000000064b0808000000000000000) :=
(br 69
(k 6 12 0x2790e1ac4488d0850f68682b88d1bc1ad150550962247e85710e2348694e07b4743784714e3681bd0d22a4186a88714e1b479)
x88_h2_33)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_35 : ClosedState 87 238 (0x8300010000000000000000, 0x400000000000000064b0008000000000000000) :=
(br 71
(k 6 14 0x6682683f12a15c630491a42c42b8a71943644a91519c254288571ac19c3591209a2246d036a4e154418a712a464750750d62246d8ee14e1b479)
x88_h2_34)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_36 : ClosedState 87 238 (0x8300010000000000000000, 0x40000000000000006490008000000000000000) :=
(br 77
(k 6 15 0x19408a4e87d11a928328730d66a8368653940fc2786e23a0dc4688b15c1143687b0d61d50d03f21a13c850451bc3343286f1dc22c6886f1e41348f)
x88_h2_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_37 : ClosedState 87 238 (0x8300400000000000000000, 0x40000000000000006494018000000000000000) :=
(br 83
(k 6 14 0x2144386735411463a522061a41f84f1440de0f85102e3285f0c70c205c6d0630da3d8890550da2141b4310c205c1243f06d2242ca1a20616420c2d8da4780fce507b3f49d)
(k 8 19 0x6a89d23e42c1a43a86714408a31c6f05320c3387b0c60c634a420c22142a83085513a26c20d1f1a43a8670f686810e8f90b0a4818390921786b9030cf0691340c47507c21c350e510a1d8328710ce1790b05b11617c418630f60ea3483f0ca288b20850aa378428ca16c0e41784321c2142a86920c0aa3789b0b63a9ee09b0c23883188b1ec334728272061541549d09114c6f0870f63382c869069154818611d4428ae08e0ae17c8e8c622a13c638de22e2146393608a0de4d8631d41d48691b19c1044d8f618e46c6504f2741142f86f0ae09c0e8c221a31c4e91b0aa136349063680ec319ca02f17c8a8691b47303d88a13c19c3d8831641ccf71b61861144d8610b619c6d2242dc0e42788b20c2f81f8670c68885984f0c6378fa2160c42286308618a444418c91b48f))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_38 : ClosedState 87 238 (0x8300400000000000000000, 0x40000000000000006490018000000000000000) :=
(br 74
(k 6 12 0x12c2f86905e1f43a8458ca0d20c68c8dd1b4384368a70c23785f90f0aa0a63e8328a71bc368ce0962dc8302d0fa1bc73)
x88_h2_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_39 : ClosedState 87 238 (0x8300000000000000000000, 0x40000000000000006490dba000000000000000) :=
(br 69
(k 7 12 0x3742b90512a0f216c3088a8a7144414632c41ac3b83884509a5883885f30c868538c31e44342686112a29c6d0fa3484541ad1f0c65886d8d21dc12c8f86929c5d0911170ca12c30a3e0d21752b0510da0d6618611628988e911434194368b526c6f)
(k 8 16 0xd514e338788d24641a46b0dd13a3341d4358ca29c378ee09b1864e8dd0dd11d0c2274670631ac4542290d0da17c9b0530ca538ea23a07c178539ba114288630be3b8384648772744546d00e93a1b4a709d4346f2440ba0ae4e86d18c2542545385393a2885d04b14e244531bc46414c138de0da318ea13a15c18c5d08a12c2546f0208390c62443f0961647504514c538d60ae07e0dc2b8770b23a93642829c7510f24a1d4938c71e20c48a81f214730838e32dc678928318be19c538ea072114349190b23783b85b0be0d22746b09d14e174868de48818c3596e1bc1ac3185f0b214c7521433c4293603b17c1a9623c82c49589d18c2c43192b17419c4889d1623781f8a702706512a378a7274358d21190ee184951f61a40c68c8dd2740620846f0c69590d1d40ba588cf0910ce3782e8d20de0dc3b86507e1c47526c7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_40 : ClosedState 87 238 (0x8300000000000000000000, 0x40000000000000006490db8000000000000000) :=
(br 61
(k 7 16 0x1743086903d2440451bc7d01701e3083e8d24d8348598630864d8ca19e244710b31ca1f43b8630911ac9d09113a3342587084519e4d8651b408618c1dc6126c7b81a8570c64e86d1d409144c918391ac149051ae4284d86723a214348e616618c2d4369161660fc3788b2141743786d0e24d8f20ba1b4868270420da4888b06b214590651821841383d07e434818358d72140ee428df274a7)
x88_h2_39)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_41 : ClosedState 87 238 (0x8300000000000000000000, 0x40000000000000006490d98000000000000000) :=
(br 65
(k 7 15 0xfd2522a0cc3381cc2c98e2541f96e2e8648b706e17c6904290d2cc2284f20a3942c8f609b22a4343e89517c278ea0474348a82dc5d02e0b47d02141f4348a8be05310a9589b1d46f06f0b10de9582a936136348348ea09e4141783f1ec6d0dd0c21d47710d0a207726c938ea4149d00fd2b24a2e88d86b0ee1546f0cf1ae3d8690b10a61dc2a8691d4a7)
x88_h2_40)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_42 : ClosedState 87 238 (0x8300000000000000000000, 0x40000000000000006490c98000000000000000) :=
(br 68
(k 7 14 0x11317e2e8698470b610a2887d10620e1945d0570ce22c4b1090fa5ba561ae26c1223ba4a0c216c4e8730ce898244c909622c2e86b1362f83b90520c7b03ea4a44c8686da321ec1143e89d0ee1642b8f717c17c831a415c12c1f83a4943d89287b1a4a70928d60f617c9b0dd1cc3387e8ee2564644d8da1221ec4d8674341ec8c85f21a3e83987720c0e47b8f929c75)
x88_h2_41)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_43 : ClosedState 87 238 (0x8300000000000000000000, 0x40000000000000006490498000000000000000) :=
(br 71
(k 7 14 0xd613a2884514e17405f0ce1ac3c8ae45c16c650510fc174894ac1cc358a70430d63b8c65887191f04d0ba324619161643682e8ee14e164368c614e4a8d20c914e1b44a9720522550903e1362c51d11921a3482a86920c75)
x88_h2_42)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_44 : ClosedState 87 238 (0x8300000000000000000000, 0x40000000000000006490418000000000000000) :=
(br 67
(k 8 22 0x1cc2689102289d4343b88f0ae3e46907309a18c15c2744d11e348b20cd0ae274690c61cc5d09d1061cc3490d1844342685d1fa0960fc9d05d09a154591e43247e87909a1742249d19433c20c450620c62e8e304513a23c5919c1142e82484d0a21642e9061dc274691ec20c2787707b0d223c4509d1e4a70c521a11e2b89d0ee08615c628610831545903113a538ea09d0ee3083b89d1741142e87529c1dc5909d0ce1342e8d214e3288686709a3c8911bc0d2154e50ba23c4a44188f1643343794e3888682a91e4141549d10d0aa11c6680d84309a1743a8de2745321421a1dc5511907714c8508a0611dc888de1941142c89a1921645d22c29c0bc1e8cd0d2104e512514e14c6890621a3a87286319c7d)
x88_h2_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_45 : ClosedState 87 238 (0x8a10000000000000000000, 0x40000000000000006580408000000000000000) :=
(br 67
(k 6 10 0xca1142a822865174102154591f448c2c87d1221246d11708a41c3b8890ca4e82f4591221b41649d1a40fc408551c22743c90a0661444286508a1e47b)
(k 8 19 0x1842a8651132247302b92a3b83287718c488448bd0ee184488e21121cc488d219211416c1186519c358630e619a0cc3292a12a4d8488ee3a824cfd2520be1dc4d0b61c4618244650b6318fa0ae0fc2184709626c3584a87d19c3983a80e99204c632041f4488d10ee21624c9509112a3182a9130a61a4730550ce408de0ce2043a8771261a44a43882f85118c7d0750be4882c87d09305c0f82316c16c6f1b423a16c650490be16c5521a114074dd19a0890f4288650b6268948630e216c7d02887d03e668da06d0aa1e8690d646c408de11d0da1e8652260b21f4118b60cc751ec0e61a49517a23a1a4650693f41ec550329ba2f4388ba0de1543487112a3689b063126126608bd1f47909b0ee344948948de1141d47921416c388770771bc1c42c9022222e47d0229220bc1e8670ea09c098f22261943c8f60451cc2b87b0be1dc8907b0f20ea3786b2149d))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_46 : ClosedState 87 238 (0x8a10000000000000000000, 0x40000000000000006580008000000000000000) :=
(br 70
(k 6 11 0x2b85b07908a4381a87d10e0740989518c104319010e21a4438de21a0ec2b86513a3387887d1d61bc7b0808f621c85)
x88_h2_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_47 : ClosedState 87 238 (0x8a10000000000000000000, 0x40000000000000006580000000000000000000) :=
(br 63
(k 6 12 0x7d1ba2261f4268be11407c2386f1b44683e85f08a4e84e8f21aa2142c84521c0cc468790791bc630450f221c81)
x88_h2_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_48 : ClosedState 87 238 (0x8210008000000000000000, 0x40000000000000006d80400000000000000000) :=
(br 67
(k 4 5 0x470a64481a8450aa3887d)
(k 8 21 0x8a4484a90a1641021648508513416495047047214288aa3582f8450511ac0dc1e9362543744a849082268551841344a85e90220e254850411842044a8aa3181784513622c07c1484a88e3582383307a47c4d88b18410a304b918c5d05f08a08a1644a9363382c8451a42244d8e72461840f4470d20722044d81c89b1027e87b154428da0458960a49187b08b1b42c93617e4a8ea08e87548c208550d21e82a8a215c1548786d2042052702a0a4254471c41927a91307a2064ac898850720aa3088e1440e25a8d23980c43083d10a1589306325412a1a42b126388de06634c5f82f82097e0b46984515c8786908525610410443051164348c63b83481d8571021dc4d9fa46c6083a8951841ecd31e40f619c3486d2242f80a82908e1bc7110f05608e398850de0a46b0571a23b8792742fc0a81f0520f4788dd1fe1440f44a8633ac69849a1213a3784e8550da254710cb0be26c3b8ea1e47d))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_49 : ClosedState 87 238 (0x8210008000000000000000, 0x40000000000000006d80000000000000000000) :=
(br 70
(k 5 8 0x1e4d30aa1bc950470462541c8d30d24485f8cb11221c7d)
x88_h2_48)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_50 : ClosedState 87 238 (0x8210000000000000000000, 0x40000000000000006dc05cfa00000000000000) :=
(br 55
(k 7 14 0x17e11c3884904b0490ae4d8d20ae124838aa18416a0d4590aa2e85f85919412c2f8c90c616c268930d21842a8da07a1942b8710aa24c26c3287125424c610ce3a8388691da1ac9106508623e1345708e0620f47112a0621244884b0c63583386518481)
(k 8 19 0xca02d4942f8370aa2c8611220ae0b64989b12212c16415c4584d0b21444909e10c2d8911ac22c4d8258d63084d83709b474195150ae319021262e46684112508e189270c219e2a9150230ca08a4d91d22a40812cbd0ca488e20e20b21948b0290ca3585f04f1261ac2f8b608a1642f89318c2040dc35a4a17c9b03f08b09e14c930d618c0dc9b254122454869160cc3185b0be254571d40d317e4a8931d41ac2083b09515c47471037164810499021d46319c2441144885f0652542b8489363a80d62f83722c488e20fb22c488b609e06e3a89124c244671a41263282f865126268499020c21223189309e38812c2a89122c5901c84f2042a8910be3581221784b0aa458810458ae13c2f8ba4d81ac8119c1644d835a4615c168552542cc228d201f0b618c6b0b21024d85f03197e1a49512610224c671d46d))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_51 : ClosedState 87 238 (0x8210000000000000000000, 0x40000000000000006dc05cba00000000000000) :=
(br 62
(k 7 13 0x288590ea1942442185518c2446b11d08e24c328be2321442f8b60ba1c4124dd0d517c85821855122328de07506e318158de1ac9b0ff0d616c11c328c30ec4a86e8950de4d8ce0ca2543186f0d61241ac379360b61bc671a41ca244630bf0ca3386f0b61ac2fc7386f26c6d)
x88_h2_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_52 : ClosedState 87 238 (0x8210000000000000000000, 0x40000000000000006dc05cb200000000000000) :=
(br 59
(k 7 16 0x15c0f4308911349382c88c89b204488ca17a1a85a8cd11618c450e50fd136408350ae244750928570de2684d8650de3191d06e1360dc5b0e24a8328750b204e3042f8bd2540dc1a8651360441784d0b60f42784d8ae1848117438c588378ea1ac308078330ae1bc9102f0e24a8da20a08c1b86f02f08a2f83186526c7d)
x88_h2_51)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_53 : ClosedState 87 238 (0x8210000000000000000000, 0x40000000000000006dc05ca200000000000000) :=
(br 60
(k 7 15 0x6982d0aa1bc3492a09311c11c4885b1262b8ca0f12542546519c134328690751544a89109519c6b03792a12a36c4d0ca1222083304b0661942085b19c1544884118c5f02592a194338358951aa2a8318ea1aa1e817cdf22a0f4338da4d83286f0ce24c6890b13617c5d09506b12a238368b512a3384886b12a16c5f0488c624c5703d09a1542e8de3883091d0da12a358ee0932446b85f0b61dc2549b0d60452c46786b19c7d)
x88_h2_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_54 : ClosedState 87 238 (0x8210000000000000000000, 0x40000000000000006dc058a200000000000000) :=
(br 66
(k 8 17 0x5f0961848b13609e14c2384b12226c6d1021020da254931621846304d8811b43286315c0ca92817a3a07c24c4704715c0540f8be3584a84a84b1ac1941989316215c4a8a617c6f024c6f0da0540f8d603e0a45902f08a18c2c8be22a18c9b1d40de4a8498ca15c11c5f0551ac4d8f20de15c4746b12620e454631a41bc0842e85134419829a520bc254178ae17e1bc2f8b305e244630f212a334451dc1bc3b8430d60ee1bc4d02886f134198c626c7d)
x88_h2_53)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_55 : ClosedState 87 238 (0x8210000000000000000000, 0x40000000000000006dc0588200000000000000) :=
(br 61
(k 8 15 0x720ea318550c20be4543390d1642e47a8571dc1d42886110224613c338511541b9360ae1260bc2ba3a0451262487519c114498be08a4d8ca0ee49c5f91d0550b20f83a855194288d603d474328dd06e04e154328be38813477252194358630571c42049b04f15412c2a89116c6d06b1ce24c228278e216c690590b61023b824a52154204710350e23340e82d0ca1546b01e8550ca1344921e4d8708850aa2f8de24624c1483b8ca1443883b8de0de2f82f86f16c7d06502f8ca5f83687526c1ac2a86d1c479)
x88_h2_54)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_56 : ClosedState 87 238 (0x8210000000000000000000, 0x40000000000000006dc0188200000000000000) :=
(br 70
(k 7 17 0x6d06d1e41a4710590aa1743086503f0c2348308751b4279161f40bc8a84a89a1846306791f0861a83a91346c0e2598cb12a26c1f0951362c4328da0ca254898711846f06f1ba3d43190d15c0761248b0c61bc0cc318ae0c6328b605f4742b81e8711bc15c378ca1f47b01987b0de3e84d8be1643883a8ca21a26c9519c0d21e4319361bc2f84586f0ae2fc4d09b19485)
x88_h2_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_57 : ClosedState 87 238 (0x8240000000000000000000, 0x40000000000000006d905faa00000000000000) :=
(br 62
(k 7 15 0x59144108b60b233c76895122298228d60da2545f24c3389582c8951262884518c24c24c2d86d0ce5884a8d63485f8b31c62420ac470b10b22445f04a922358de03318c2986f0b619c2cc6384512a19c6b125126328178488951ac5f1d409a1c44a8de0410e2488b11d412a378711a49b)
(k 8 18 0xb612c1241385b1bc2b82f85b0ca26c498d218c09c2086317409c12c3285724c4ac4d81b1261846304992a1942685717434c7d8d2478e21190520bc208930c64a88c8b514c25424c4f09518c1f81f8a615c8f0950a22c823c9308a2542545904b15c5f09504b23c2545f08f24c2c8d211e49c288b70ae11e15c228ce16414c951ac12a15c338d60ce1c434895126478b30931646504a8be1643588f0aa13c6d0450c619e2dc950510ae4782286f04e18c6708f1b49b1d411d18c16c6f25423e3785105115c2e8631c422a0f49116419c3185716632819c9117c09a4a86724e0513f4369261846383d1ac0a612c158571d41a4618be0be2e84923c25423c690750d22f86b0c60a21b46f26c79))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_58 : ClosedState 87 238 (0x8240000000000000000000, 0x40000000000000006d905f2a00000000000000) :=
(br 63
(k 7 17 0x11c4a8de1262b8e20de24c918b319404b12a388651bc6b0c60e218c154498ca2c88084d0ca164358d21b406a15c8f0ca3844a85909524e2dc2b8e23a87905886d08a12a31a221266887389506e1e42b0510de358fa0630da254e10634444443b0510da1a43a88f0f22544b11d2261e42b0690962546b17c2127084b0e10ac2542545117e15c368e20950b23386d1ac5d03c84505912a158de19e1647386d1d42c4158ba0661442f86d1a49b)
x88_h2_57)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_59 : ClosedState 87 238 (0x8240000000000000000000, 0x40000000000000006d905f2800000000000000) :=
(br 57
(k 7 16 0x1341b4254590be0da3283c8a20ca1647124c14c358950b211e4d8651a40a23887912a23e13c691362b8958510f217c2c8650951c44d84a83d1268d8c612a17c2dc338951946f0350931642985f0ca1ac1042c88f0f24d83792a3a84a8d50a21b41442c8b10651c4930950661b41391e0da24c478951d423c0983d1363c8ba04f0b2254930c61bc3a8fa12a1d43789307e15c24c5f1360de1d42548f1261c41d47d0ac6106906512a1c4930ea1f45b)
x88_h2_58)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_60 : ClosedState 87 238 (0x8240000000000000000000, 0x40000000000000006d905f2000000000000000) :=
(br 59
(k 7 16 0x9284789509b12a23c368d20d214c4d9222b8478470b646c308711961644a82c86102a11c3c8951ac1e46485926c43c2c8dd2446303ea4a2542543f8650b6054630661aa2fc571d423c318ba12a41c89864865244254790951b46f)
x88_h2_59)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_61 : ClosedState 87 238 (0x8240000000000000000000, 0x40000000000000006d905b2000000000000000) :=
(br 66
(k 8 20 0x7d1a4268950550a23987909e18411e348a603b0c2498710f21963484b17c11c11c7103e9861543484517c258db0a62546f10b1f61f623c4a8be2b81cc8f0a617c14c4789612a388c60e21e40f4690351bc0f43c8c60be2b8d60ae09e18c711660a224c5f0d63a81c8218d206a10c2f8de1e623c570b306a3182685704d0ae858a23283881a8651bc1fc1e85312a1ac570ea3b8318648270661442f8d20a23a9360861ac7d89b0950ca0a43c8411362f8270650f226c51174126918f30d242c59)
x88_h2_60)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_62 : ClosedState 87 238 (0x8240000000000000000000, 0x40000000000000006d901b2000000000000000) :=
(br 70
(k 7 13 0xe21263491e11e2d824c2c8e2126348be136136388478ea328478478a60fc2b85f1e41c4164498be10a45c3c93623214c6518c17a13c318e216414c288ca3384642a85323c23c388c60c63280985b0aa4d81a45b19c278da0c71c42fc5f01c8ae3749b09b1b42cc2989b1946f11b0f21c4288610521a4730590f22c47f)
x88_h2_61)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_63 : ClosedState 87 238 (0x8240000000000000000000, 0x40000000000000006d901b0000000000000000) :=
(br 61
(k 7 17 0x1e8690fe2683387f104178208ba0d4918138de11a16c26c46a3e0bc26c7f09b1222b89317c2441786f0910ae2f818c510764d81883b0f23f83f8da3883685f0a20ec4689305f1262351706d0a24d8ca0620ec2286d06f1a2314911170c61b41885126c0c41d8630da3f8369663582287516626c378498be3e8144468610f24d8268571363282b89b1ac144378fa4283290b0fa1223583b0450d6244570651b40ec2b87d21477)
x88_h2_62)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_64 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006df1170ae0000000000000) :=
(br 52
(k 5 7 0x9218c308498630c23e822d1f18e0be328f209249c5a8550c63884685f03e9e2278db19623c67)
(k 8 19 0x4789e0b22342183918c0e44685917c48c5b11f08a0a248c550d31741048d08d1647f08d04991e0dc6304313c13c5309316c18c234930b6126478be0c606e478ae02d11e2e8fe38817c2e85b2d41144785f0820923185d0ae08a498468b23f84787f0ae17c4985b1c40b27891b22c2783885f12622c551841263052323623434c2a8411841744988b11a2c84788b0c21fc498550b6388ca0ae0ae3086507f11e1845307d08e2342b8b222a1545b02c8bf0821548d17c0ae0fe30a3e0fc2d85f83924c2c86518c790458a61843881c88482d14c328431fc16e1441b87d1fd2507f0fc194388490c22781fd0f08b4645705904f1c43087917c2dc48c478ae3181e845a3617c188610f22d8ea05324c5b81952321e3a82fc31a4616c7911a154174208590ea1e42a85b17c0651450f08234c4983f88f11c2d8551c4012468d11f467))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_65 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006df1170a60000000000000) :=
(br 55
(k 7 15 0x410c21443d03709a42c2286312c09e388690ce15419c612340be388b90a2184750658e248c3a84987546c338691f41ba1941943d236388c124e15414c3917224619c611fc47c3f88d0630fe2582f8ea1261f43f8070c21a4671e423432c790a21c42986908d116328b21820e4348458b20fa3888d0f21845b)
x88_h2_64)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_66 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006dd1170a60000000000000) :=
(br 77
(k 6 11 0x5c8511bc3f82346f1840fe378ca0611f43f8ce0610de15c3fa3e4442d8e20e10c24681c8de1fc7906788d1e41e4610e23a8288268b91e43cc818fa1c419c2b8611d469)
x88_h2_65)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_67 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006dd1170a40000000000000) :=
(br 53
(k 6 12 0xd235c1843890b1543e82b8f212c41c3c8651361a42b84d8be3a83888b0aa0ca878498d216c5e91e0d51d42e87d1360f22b8ce0ca1c43489b075116478b20aa1f48c90708a26c7f)
x88_h2_66)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_68 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006dd1170a00000000000000) :=
(br 54
(k 6 10 0x268248590f21f49308f2461f424c630931e45b05b13648c3f8ba1d20ce8a85909e26c5c8d209a24c2f81c8610fe4d8308d20be3e83c88d16c6f05f07916c3485f88d26c75)
x88_h2_67)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_69 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006dd1170800000000000000) :=
(br 57
(k 7 16 0x551e45f8388b60b32f48a91a18c1042486b13c0b61548d09318c6506c91a4d81a86d0be1ac1c43c8610a64686309e0c24d84d8fe30c570bd11a26c5d04f136194690469b61ac658469363a82363a8670963c891867136308691bc1f41e4751360ca2e8630d223616c3c8931bc59)
x88_h2_68)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_70 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006dd1160800000000000000) :=
(br 64
(k 8 17 0x3042891e07e3983722a22a2792507309a1a41cc610ea23a164468c62b83986888f0743885506e17e468788a23381e84985113c24c5503aa1e48c670671846503a9263a44688a89e11a9288e8c611a1946716c0610ea2ba323c4338d310d18c154338b63c82fc1684b48c4443291d4644a45501d1cc7f04b0fa24c3c8c320e3542d43ca320ce24c650ae1a46b04d08615c0d4328c2206134308fe1e638c2310717e2c87510b08a1d44689616c15c348d11ac6f0bf0f316c25863079062154308de11a184570d50ae358848611fc9b)
x88_h2_69)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_71 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006dd1160000000000000000) :=
(br 59
(k 7 13 0xba5b83c88f0ba0721c430a3e0f21445e8c349430c5f18c18c1c43c8652dc398c31a411e8092511b0ca0e44d8c617a1844d8ae24a1347d12318619c6b20400a6090f0421946f0268208c61143d0920c41948f0da23a16c3e88f184194188610da34826cd317e3c4810631ac75)
x88_h2_70)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_72 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006dd1140000000000000000) :=
(br 65
(k 6 11 0x2060e4610921648d0590a21e21cc7908d4941b4610d90c24d8ea0b20e42284684509a3444d8c2226288de19619e4d86f11a34840cb705111a1accf0610861ac1847503909a208de2162344b2040ea174b70651bc77)
x88_h2_71)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_73 : ClosedState 87 238 (0x8204000000000000000000, 0x40000000000000006dd1040000000000000000) :=
(br 68
(k 7 14 0x6611c4144b22c2dc6784720c22c388690831d44f09307520c530831362d82682184f0c23487909b1d42344d8b62f88885b0d210624c2b902358408510ae49406c1b8ea24c4842d8931a4670db0cf0b620c3590215c498c30d21363a8498b23981946083908646867843136408fe1021d477)
x88_h2_72)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_74 : ClosedState 87 238 (0x8201000000000000000000, 0x40000000000000006dd64f00c0000000000000) :=
(br 51
(k 6 13 0x4d08b89a5e82d87911e2e8550ca21a33c23c3288a3a83a8691ba09a318e20b619416c7b11506513c2c8ba09e318fa2161648906907d1128586b0ae0a216d1f0d518a1f45926c1881484d0fa2fc238288ba19461)
(k 8 18 0xbd21e13c4d05f0790dc27833037144158ea16626c3484f1121c426c3182b1d45d09b0d618c3a8ca08b0f617c278ba0a2194630651d47d0750ca1343e85d23c09a1dc298d616c3c8358be18447c3082f0dd0fa358431ec1d43d84303f1ac510bd02f3fc2381b8b618416c590a222a1dc7918c1443fc3c88f07e07e358ea1142689605b0f623c750a21642f8610bd11e184288c613418a12c7509a35822c7509a3c8ae0761042388f07b1642f86107518c13c1b83b1c43543a9071ac5d01591b09e1646b08a3441d45d0630ea218ca0ea12c2683b86b1e63a4268f21741ac651a43d0348710520cc238650a22780fc7d0821c4268591ec13c6b0238d61945707d0f21943a8be2264743c8ee0ee1e4630288791d42e8630d24783284487740c7f8c107a22c6c8430c206b1ec2885d0c61a4328710ee35c4f03a877184d326c55))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_75 : ClosedState 87 238 (0x8201000000000000000000, 0x40000000000000006dd64f0080000000000000) :=
(br 54
(k 7 17 0x451d43142c8d205242c3e8d60ca17c3e81d46b434630ce0ea0b22b83f0ce1dc7b0690ba4781d47709623c2385f03908e2b86b0e217423c630ca45819c3b9de0a215c3a8590f2298768d21fe1dc3c86546c17c388d64d817c630a21743487706315c4787b4540661941d45119cc70bf08e0cc7f91d0ca22c61)
x88_h2_74)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_76 : ClosedState 87 238 (0x8201000000000000000000, 0x40000000000000006dd64d0080000000000000) :=
(br 65
(k 6 10 0x6717a2686d0351363e82585907e2283683f09e41c338aa3d81ec3d03f0f6368b702f96e228650aa0f60fc9285b0c2338ba08a2f42e8650aa17e26c6d09223c69)
x88_h2_75)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_77 : ClosedState 87 238 (0x8201000000000000000000, 0x40000000000000006dd64c0080000000000000) :=
(br 64
(k 7 14 0x15c2aa3e134bd08a8630ee4d8f11f41f41ac2d8631362383f0ae23c278ba08f1f46504789e22a3546b0860aa1343589616c1ce3586511e2b88e8ee3a823c2b97a134328ed08f23a20c9b09b1d43e8da055072588cf0d615c13c328ea18467)
x88_h2_76)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_78 : ClosedState 87 238 (0x8201000000000000000000, 0x40000000000000006dd6480080000000000000) :=
(br 66
(k 8 18 0x1064740f83307a1b40fc590aa0621141b8550b22f83687b05317c308550bf1ac198ea0ee08f3ac6d03f17c2a8591441ec478478a211c1445f12c20c47c9b0da11c23c4b06d07e20c530471ac0dc2985517c0fc591740be1f80f8471ac2a8ae22611c1342c8a23184786d05108e39c630aa1741dc570511642fc238d64083586308115c14c318371746501c4570c64787b0b214c18c9b08f0f61645f0c50e207a4d8471ac2245105f0c63281388f20c69)
x88_h2_77)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_79 : ClosedState 87 238 (0x8201000000000000000000, 0x40000000000000006dd6480000000000000000) :=
(br 55
(k 7 14 0x4344506a3d436406a1588313c09b13cdf07c5522a0774642887907717c1c49b1d4144318ca0750d69190b13620c5d03d07e31c8b8590ca3e81941e8860be20c3903615c3084d8ea0861dc7d1b40ca1f44322a0fa1c4390ea0b2194570710ba1946119c0fc738358e71942583707d1c485)
x88_h2_78)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_80 : ClosedState 87 238 (0x8201000000000000000000, 0x40000000000000006dd6400000000000000000) :=
(br 67
(k 7 20 0xe23a8650650a22e80e23a8612f41784d08615c4090d07384b2f47688a0a61c4224591743288f0f420c8b8ff0890ee3a87a8dd23c2e86515408a6286785702a1444785b1122e8650aa04523c388651123a83105d0ca308ce06188b0f4790890e220c450714540ca20c6731c1943c88323c308da22e0d41b48301b0722c8550a61743a8650e23781e8770b21c41c4690ca0ba134378a615485)
x88_h2_79)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_81 : ClosedState 87 238 (0x8201000000000000000000, 0x40000000000000006dd4400000000000000000) :=
(br 73
(k 7 16 0x690c207510a8e8871c40ea0fc2b87a1540c4851ac1542284d11208a1a42890a2c81d434a3a21c6501f9052142a8be11621c388890610c63a88e8512145d0214710b28e842a1a17c328de0ba144378750ca1c442c3d0aa2142c91f0c63e83587d0ca40862917112194388ce0e707e12c8906f1f412c438b20ae2f8458811940b65e87d1c46d)
x88_h2_80)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_82 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df54e9a50000000000000) :=
(br 51
(k 6 11 0xb24986509315424c4d07b0591021550f1740664984d11516c7511911b4547d03d85d1268584f0761645f05f12630842ccd23a17c71)
(k 8 18 0x24c5709e1162520b41f8f312613c810fa3283352707a09e0dc1e84904f24c6505109e3e82b8389262a8d60d622c194930ae1c46101ac8b0f4248358391022a8610fa0fa278ba0ca02f082278278920dc218451ac126458228d625810c6b09e2e80ac22a2e2fc22c5115c0ac228930fa0570a223cdd05a10c6b1547504787a0dc18822c228ca1742b8860fa1942283113c0564589308a13c490750d60cc238651543087114c24c288278ea093154228d60ea23a11c478d61245d091a3a23c2a8ca16a3084591911e16230c651f45b08f0551d424c478fa0ea2986e84b16c05e1744088f43c498551ac308b20390ca23c2785924c92808a498fa1546b08b07a1142a8e20ca1345d11503d0aa228591d45f06b12601f0521444911d102134550862b82a8810b2172204570fc0f43e83f1840ba2047d2460a42889e0aa1943a87d08a1641643e89a2f8278898590a21f45f16c7b))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_83 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df54e9a40000000000000) :=
(br 52
(k 7 16 0x5207c2888690522c4f07515c1143287e05124c5308e07e0f424d1d07d0ea22c1ba1a3582b83707b1941f85308e21a358aa18a14c2b88b1840960dc4f08e1261745716c1d48982188b114388388d621a11c2c86b16c308be0ca20415c4f0b61543091e1021542e87d08f16467)
x88_h2_82)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_84 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df50e9a40000000000000) :=
(br 70
(k 6 13 0x23c24c348408b22780dc268f623c4903d8ea1642e86915423a15c7b11e3087983f0a21c42049319e1268583b0b2338338a60671941f4c30571a42384f16c1141d84f0691645f)
x88_h2_83)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_85 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df50e9840000000000000) :=
(br 57
(k 7 11 0xc74540ac1ec3a84e9483b0cf2522781d82b89e12c2cc7504f076328d608d39c2887385b1f417c3e84f1541984987d11c4507b0a22c811c00a2a13c3942a8ce08a11c46a4a1ac0b46f8ea408678168d608e23c451020ae2043904089e19c7b11508a3283588f16469)
x88_h2_84)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_86 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df5069840000000000000) :=
(br 67
(k 7 18 0x408ea2b83a8ce08a2981e8531343e81443999a1f422847154062154cd1fa1243984f08a134238ca0ca11c288b21ba3143287d0b23088984d1741543e8c107a1d40a8450f714c1cc470ba2d82b83085b45c3383b09e0ce2c91a24e1443288d05316c690690fa2347b)
x88_h2_85)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_87 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df5069800000000000000) :=
(br 54
(k 8 16 0xca11c2dc498ae11e2984989e1260ae398b60b610c24c5717c24c408961c648c238228b61f4870498a612c2785f10e16c5d0bf05f11e24c5505f09621c5b2341944686197e11e2cc2ea4609a238238a61f424c4388d06546c608b524e4845b19c0a4218470f308f0fa2787606c10c8d0f310e0a61f46705f2345b05b0e62582d8390aa458d207d06511415c228b64989188f2324084084712c2e8d622622e1542fa462fc3bc1c82a07c4741c80f89e3481991a23610c9580f06b2041a44388a2d8ea16212c2b8438d21d42e8154b123459)
x88_h2_86)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_88 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df5068800000000000000) :=
(br 60
(k 7 14 0xe61841f4650b61641942c8ce12602aa2e4998a2b82985905919c2f82c85f0da2a8248b646817c308fa0961cc550b62882584591e1543e87a8930b2338338b611a2f8ba0a60ae3985b0be0b6338ea0ae34c5f91d03e0ce1b45b05b1161b4550fa06524c471ac09c188930fa07c698551150da1f45b21c4744681f06621a0fc3388716c7b)
x88_h2_87)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_89 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df5068000000000000000) :=
(br 59
(k 6 12 0x3345a87d42c2283e91b16621c2fc6e8ea36815c8988f0b66681b16630c6b06b08a1a4730d70d62cc21d1b0871cc8101985b1d4288690f611e4386e86910e2e88103485510e668dd11e2682a86917c59)
x88_h2_88)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_90 : ClosedState 87 238 (0x8200100000000000000000, 0x40000000000000006df5060000000000000000) :=
(br 63
(k 7 13 0xba0ee1442e82b85d2dd2b04d062164228551ec0b29390f07a33472822855194369020ba0f4268550da1f43c42b86d1022181ec310810f61e8570aa3288e88f1641c8d207d32c7182887d11c1641d82d14c1143687b0b22e90e1190f6408db0da2221345907d1e40b42887d17c8d)
x88_h2_89)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_91 : ClosedState 87 238 (0x8200400000000000000000, 0x40000000000000006df5170000000000000000) :=
(br 71
(k 7 19 0x82124288c61e410c278b212618c5504309e1544986315c1442c8790922d83987d0aa1242c82b8f22f86287510e3648287d1ae40c619191c40928e8410b61544b0d308615c434498b221c5d0288750f24982884918c1144987915c24c388b233817c3a8ae1642a8c203d17c3c8670aa1842c8288490b218463117082154570961747f0228930c4248610aa3286584b0ba3481d4c10751842c869035082164790fb0e61545f0fb052184618e21746d)
(k 8 16 0x490c21640a61b4570761cc0c214cc10b20be3c83ccc51d23483f85505e649669485986298e2fc1d81f06d0412cc5f8920ce17c369960bf4148788710f10e1b45310317c46c41041126348ae0e71b42881f0390a22388704114c8788d8931a4731c417c1261545f18c0c222c6311c1ba498630e227824c3b05a17c248b606317c2d84f17407a278550920922d8351bc0de8f821a2a13c0ec632160de1c43519c364678b305a12487028849076498218931162e8588de3d814c7108214418c612161243c8e60aa18c1d8670e612424c610931a40ec248f222218c3c8be0922e8fe3e80120e451082188588921b21f48190b0022c83cc45a5240c5512b17e1442c8da06611c5f86f0871042682f0da18e3385518408624c490aa3480861cc4587b1141586208e1ec17843124308931190a60a46d1c465))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_92 : ClosedState 87 238 (0x8200400000000000000000, 0x40000000000000006df5160000000000000000) :=
(br 64
(k 6 10 0xb30ae0a21b511126388398178430c23382184d1bc278471f415c1383f2164782f4478670c424c478aa1b41b43388f18465)
x88_h2_91)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_93 : ClosedState 87 238 (0x8200400000000000000000, 0x40000000000000006df5120000000000000000) :=
(br 66
(k 7 14 0x571e4288610d22042c90b23c1027886d086144948789191a4710478691ae3883f8931644702b8e21264783508f10c2886d0b2298788e91c20a4208510b21161e437855184588478591a424c298e22f8288b10b123c2c4478c21242c86b8ef0a63887588f1a465)
x88_h2_92)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_94 : ClosedState 87 238 (0x8200400000000000000000, 0x40000000000000006df5100000000000000000) :=
(br 65
(k 7 14 0x8b42d010d208b4046e8650fa0cc410b217a092368e70d21644b0530d21e246c4797a16414c438da3888584f0310a28f8248861142c8208551b47b05fa1639c868328591845b88f2041042c84b1fc4ac30851072164388290aa1a485)
x88_h2_93)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_95 : ClosedState 87 238 (0x8200400000000000000000, 0x40000000000000006dd5100000000000000000) :=
(br 77
(k 8 21 0x1041c85885107209e408e60be3885907121e07c198471f62044588f15c1ba15c4d1740ae388810ba2d83e8cf0b21cc4082d8ae11e204428aa3082490f06611c4087d0550e22c82485916c6311f086154428490e21842c82a8590b62b8ca1621643888f03711e3086e8550ca1c4571d423c1f8810b60b61f44705b17c7907b07d0f618d1f03f0c623c590cd1c216c5719c07a868712421841c8591ca07c40819c5303e0e4571bc23c2f830885062394cf1020ce8f88c92507e19c7508603607c678810722b86285b11e204591a40a40a42b81c4c10ca30a3614c24859067a523f43188f1a41a45512105e11c3785b1e41a45f8572046d)
x88_h2_94)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_96 : ClosedState 87 238 (0x8200400000000000000000, 0x400000000000000065d5100000000000000000) :=
(br 83
(k 8 20 0x670f60aa378698fa9582aa2640c0aa23d2b21614c592c423c2c9031864647104387e0414a4868aa0a61543a82991e19d191e419c1c46f3641e27984585b44c479031011e46903888f0fa8c8d708740c298790673642cc478d205608c2885715461049206164648d90d2092104348e232843c3e962414308c90aa1a46c90608f0ca42c81962364898418511161ec1d86d184348791fc0740f87d11e3645d04584924e3e8208650668c8e708b1a48103b03886a0eccf10d454838dd0861441042a82887110a168348550d45f0da23a3348786f0fa1547b0f10aa2b8650723544ac1c5132049b)
x88_h2_95)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_97 : ClosedState 87 238 (0x8200040000000000000000, 0x40000000000000006df552ea00d00000000000) :=
(br 50
(k 7 16 0xd627806a3588e0a46312b144348358392563783588f06d11c5706d1230d62382924c4a49586d3140d64586d49c3c49486d06d11e16a2e0498c68e82084b1bc2985706f022358388810aa4788611e414298478ae154458c216615c0ac4999a1340fc2388f1b423c8c85318487)
(k 8 16 0x6f09624c21811c6f09624c5111d1a44742a88b13c22c6108715c2fc8e82588708e3791918c18c2b8931b424c21c510790a22b81e41e8ae1447502b8f20a42882b88711c610570a236824c4f0510da2b8d20da21c1444b0ea1160d4690aa3191e1ba4742b821c5507e15c7508f0960cc238510ae22c6104384f1c415c2891e348628471b417a474711bc0a24a47106d22e4783086a0da1c44d18c5303acb948c2780d41d8c604f062205231343704621e11c4108f2463ac3c838926246408960410d42044b15c33c4780b03b2cc1a8431540921c46308a23e05c228de0fc1c49308e0f24ac8f0350f21c45714c0de9490d0470de1a81e43523c2081584510c6906f24241418cd708f12c611231b46b))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_98 : ClosedState 87 238 (0x8200040000000000000000, 0x40000000000000006df552e200d00000000000) :=
(br 59
(k 6 11 0x4783a8610c615cdb0378511543585e8cd07a31a520510e223c630ea1bc2b86b43c0a42b8350f91c42084d06204e15d232041ac178ed10e35c1bc3d0eb06a1441e8c60860d42888720465)
x88_h2_97)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_99 : ClosedState 87 238 (0x8200040000000000000000, 0x40000000000000006df5526200d00000000000) :=
(br 63
(k 7 15 0x154630d218410e154430960ec38c570c23880ac630c21042282085514448c1982d07a2b8ee0ae144308870de2382b86f1021842889a0451c49188f03a0ec06a144751dc144630c22981342b08a1040ec6906f45c6b0378870c62041a8561b6498498a23286d)
x88_h2_98)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_100 : ClosedState 87 238 (0x8200040000000000000000, 0x40000000000000006df5526000d00000000000) :=
(br 57
(k 6 20 0x1722f4228930530d2144378650d60e2478238510de1a4144650a61ac1c48f1fc11c288651660a23b8388a61ac1948f1550f16a3c41dc204fb23e1141ac32926188408710ca1dc2983a91e278c70da49c3c915)
x88_h2_99)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_101 : ClosedState 87 238 (0x8200040000000000000000, 0x40000000000000006df5524000d00000000000) :=
(br 61
(k 6 10 0x22e14412c1f86f4a48281b85718c6b88708b8394ac0dc2aa161721042a8f21a40de9191d0d24086b91d1846b12923221c8788c8d710e0f465039082144328611540dc7d91920477)
x88_h2_100)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_102 : ClosedState 87 238 (0x8200040000000000000000, 0x40000000000000006df5520000d00000000000) :=
(br 62
(k 6 13 0xe707e1444141e96e0fe4744792607e3d9ae1de084148710c20e443c930a207a3d8870bc08e1bc710d2104289ca08b1de318770fe1bcf3)
x88_h2_101)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_103 : ClosedState 87 238 (0x8200040000000000000000, 0x40000000000000006df5520000500000000000) :=
(br 47
(k 8 19 0x65023a162cc4906523205e298e20aa1340a4530711ac6f0661621f81c4630ee1f41c46f1141c44988205e22c33c630ee1263f84d1440f423831126104288298de25818c4998a454154770820624585101e8921042889a2b818c2b86f0d61fc710ca114690938958450963786512444c5107d0a44ac410451a47b0148473246b8170f31ae24c1d8451161f8651090de1a445896308858451861a41983d0ca1441944b061096194268ae4782c43084d0f615c3499235c15c1987b1941443087e02d4ac208963cc790478932e41886904511e3085112b0c21ec790f119a0ae8e88f1c475)
x88_h2_102)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_104 : ClosedState 87 238 (0x8200040000000000000000, 0x40000000000000006df5520000100000000000) :=
(br 46
(k 8 18 0xf20550521789585713424c610a2478398630f63946b8790c23e83b08f0a22081448f0fa10c1f47f11c1445982b8e60a23f8ee1230fa2485107f13414c2a87f0ee2083984b1161f47917c07f1242087d11e95839026a162885e8b10ae3442f87d1e4458ca0498f610c65065086298328be0be24c3e91e3481dc478921f42cc31a460eb24624a260e43482386f1846b0378ee09622c5307606348c3f8be0820d21045f11c358da1a21343b85c8471ac7a82f47b12615c7588711e11e2185119481)
x88_h2_103)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_105 : ClosedState 87 238 (0x8200040000000000000000, 0x400000000000000065f5520000100000000000) :=
(br 83
(k 7 14 0xf33dc6b83c86f0da3887d18633c1cc7d8690651e44783c8f121c1bc308690f21945f0e50f21a46b8fa8f81fc6f23a03e23c690ca1840fc1d8570be0ea3d88b0ee1847945c07a1443fa5645c21c478d20de1446141c03e3885108b0a23483343c0d30ca2f88112c3c91d01f0ca1e42f10b0de23c3c88724c0f2154610fe0f20081f1d411c499ae9182e87b1021d22044b07111e6b83086f0e61fc3684f1d527)
x88_h2_104)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_106 : ClosedState 87 238 (0x8200010000000000000000, 0x400000000000000065f5560000000000000000) :=
(br 83
(k 7 15 0x48c1d90b07e1642384f0d61f412ccf04d0ca1645703287948c738690963180f47d1270fa2e86d0590ce3281f432a4e39c750458ca1d46787d47c0b22e84506a1b43887501f0a23ea364982c84d0ca1c4348368de1f41144987d39c1343e85933c1f449a464381d5230651547d82c8710ca348288651f48f)
(k 8 16 0x6e08c3482685d0da2082785b06b18c2285509a1f2288358511741546d1c4252474288ea0d41e8450aa06e1445d16435c1688c8a20410d23587118c23a15c6b2523a85919408e1b43da4a13c2881d5252321ec6522a3e82681d08206a1343a97208a2f43a8e22461c4258730712fc5900f43a8512fc4f1a235c0e2358630e61142d88e0e61d43f1f41ac1b4bf11d1f4388ca498888590b306d0510da598ca9481bd290fd4447109383b16c16c368ca1963187785b0763384647508a0f4238591bc7d11b0860d40e42787d0b21e43b46f1440c610c7d0a21042ba523b90e03ca464ac7508a1c22a8858ba0ea0a28f8ca10e1a41342b88748c6d12b0ca19c438fa246434138918ae21243a1e03a0fc1a84d07109a21c7544c09630c6a86a1d448c618550ea4382c83b1260fc7d0e209342c6549c2461a449c3521e0745707e1e21a46509a3f8668b505921c0ea318368ce16c3b8fa0d21f46546c8f))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_107 : ClosedState 87 238 (0x8200010000000000000000, 0x400000000000000065f5540000000000000000) :=
(br 65
(k 8 14 0x4843a813c3d0da1e46b07d18443c888f70de0c23a8858fa8d8154328b63dc1cc438fa1d442c770650de21c3b8d28f83843d97a42c668450451740741c8711b4194228df0ea3ea5607d0fc2d46f07519e2588e86e13c8b00a85508a41c3490e0d42686507e478154478350de1ec3696a0aa0d48708a11e3288e84f24623c438ea06a1940d46f1dd2703387707d3e4208491ec1383a91f0fa49c3311e0c231c9187308e1ec3485512c1d4938c720e39c6f0d50ca1b43a87d21c09c3a87d33ca7)
x88_h2_106)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_108 : ClosedState 87 238 (0x8200010000000000000000, 0x400000000000000065d5540000000000000000) :=
(br 77
(k 7 17 0xca5f8550de0b61b46905b34c1343285d0c21b43ba3624a1dc1f46f17e0ee32a562563c81551f1ee41c3c82a8430f23286d1ec1343e86d8c64784ac3791b3347e9150aa8783588f99a1546a87544c2fc2888799a3541bc358ca0aa3a8144588ea3c86111f11e08f2e4751b52304509a0c232826865174368738ea3f88d8d707e1449182d84347c0fc3b8ea4183e81687d33c1143c87139c8583c82d48ca7)
x88_h2_107)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_109 : ClosedState 87 238 (0x8200004000000000000000, 0x400000000000000065f7d50000000000000000) :=
(br 67
(k 8 18 0x33d2b0827281886d0c208e8784104d1e42e8b20654ac288790c21c48d84584d07a1c4590bc0ad2706f06616c7183d87133c124308551647503500b0d23187b0b606a1188f8a60921d8430fb0ba2c81784d0721a4228da338368490aa0521c43d8590aa1b46103da461c4698e31a413430a062561d41b4610ce1340d8b60aa8588fa2e0b619c368610360bd1b0490ca0ca1043b0da9383482087114c2d8471e48312509a1c45c8319960d21d8e30711c62e85c85d11c1141e51b06a0ec22c511c6298fe0832c42282b0f20f61141e8228d22c8208b11c4a7)
(k 8 17 0x24a02ca4a4341996e0fc738ba0350aa2e8a70be1fa1342f8a61945f8451bc4ac29c5b0d60da308711a41c4718450f907e9582d8ca0ca348ea24e1040aa928ca03919c1f8328de29d2b02f1a216e1545b042134228be3d8639270aa06b0521dc30a4a17c8c814d250be1f84f1a423a47c3288e0654948f8590dc278238bd1862f8c60e54941f81146b18c2c90d1d408e17c8312b1d42c8ba0591fe2dc268ee0fc3885b89e17c1c813c750b22e8f60450723483885309a3a86e8751ae32c63041a3e49c5d1fc0ee3a8690bd19e0e47b0ba19e2c46329c8b))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_110 : ClosedState 87 238 (0x8200004000000000000000, 0x400000000000000065f7550000000000000000) :=
(br 71
(k 7 13 0x1247186510b0c23383285b0928783890f29c42c5921c1de9586d0770a20aa2c84347c4381c8590a21843894e3187f8458c621c738ba0e70c63f81b10e38c3a43186529c690148410e26181b04e39c1f8104348611163f8c602b0ee8f90e1ce1dc7a83f10e2c87a86903d4641148729c75)
x88_h2_109)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_111 : ClosedState 87 238 (0x8200004000000000000000, 0x400000000000000065f5550000000000000000) :=
(br 73
(k 8 17 0x2883d18e45c2d82f8ca1bc17c2886f19e12432a4e1a20841242c8690d62687792b0d23181acbd09e2382d8d117c18c6f0470be164638731c5230651a23043881c8711cc124388da1841ec2f8b28f80f45e8b50aa2389587e1bc2fc378b23c8348348b51627d85921c13c1884501e8be318750b21b443c3a8530b28f91e0b21941945f85118c0a4730751160cc1f8c20c62e85f8410a23ac3888f10c3781c84d08b1844704391645c2283b0c61b4478a62560a41e84724e1941d8be3f81643a86b48c1a5270da0721e47485947ca7)
x88_h2_110)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_112 : ClosedState 87 238 (0x8200004000000000000000, 0x400000000000000065d5550000000000000000) :=
(br 77
(k 7 13 0xf20ca928dd1960c2388c601b2dc2dc631ce2e81243296e18c2e8e71a447c1ac3fa56378588388531642c4691d4072958288ff47c1242c8510d209c3883709e2e8228710d6378f624e08a1e4b133c4ac8f8750e71c439c348451eca7)
x88_h2_111)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_113 : ClosedState 87 238 (0x8200001000000000000000, 0x400000000000000065f5574000000000000000) :=
(br 71
(k 6 17 0x9a45c3281b44924c04e19cd503a0cc228531ce15c8e84108b3d475049a563488f8930ca1b43489588b1ea3a8ba04d0ae248750d24383d4959260ea2b8690570da2e8154368921d43485b21ca7)
(k 8 18 0x48cc924e084178d702287e1042b84d0623a8d605506a1341684508e3781a84518c711230821545905909615c5a9271943241e8208ae24e2888991d0de0841e8d23b80e43086b09a1641e8de06a1fa2a86518c48c2084d0ca348be1290ea958ba0fe1342a85d0da0aa47c1e85d17c49c6501d0a22c8f622a0ea3842d0aa1041042a8be2023a41e8d25380921842d8670da5c8551942e47083109a1042a8e209a1842b81a4c905e0f46d17a3b85e83f065172958b206d05a0d4329920410d229835069194368ea0ea1783d055164a721c08e1bc33a4e03f18c18a4617a31c188e612345c368e2045a465c88e8410b61bc2a8d62c85c8bf0f61ac48c350e21b4650338fd49c05a1a52324e21c650aa1861543483d1743681bc6923a8b83a8238711742083507a1b51b06d0ea1942c8390a60f51f29c93))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_114 : ClosedState 87 238 (0x8200001000000000000000, 0x400000000000000065f5554000000000000000) :=
(br 65
(k 7 12 0x5b83f1ce07e958958b30ee18432a462e8678e7082348258298fb1fc2f88f0e308a1a43287e3a80bc208ce09c8e8188271a21645f05f0fc7b0ed0d514c2a80d8d207a1547b0690aa1847721c1d40fc2685b0da1dc1e85521c2f4588ba1a41a42a83d1eca7)
x88_h2_113)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_115 : ClosedState 87 238 (0x8200001000000000000000, 0x400000000000000065d5554000000000000000) :=
(br 77
(k 6 11 0x2a8651271bc154510ba19e29c6912b0a241833c6f0cf1a47f0310c64343686794e20c164369272563f8ea23a43448c958ba24e0c46d1ec1a4958db0ba3248f)
x88_h2_114)

set_option maxHeartbeats 8000000 in
private theorem x88_h2_116 : ClosedState 87 238 (0x8200000000000000000000, 0x400000000000000065d5555000000000000000) :=
(br 58
(k 8 17 0x388670b60f4288650590b60f43882c8a24581e86d03f11412c389161a41c4530c2418158871a61941c4349061ec1b43d8831843194e1a61845f0590a21942f8770e50ee4180e8090b218c3394e3f88988323c1924589084b1fc1ac710f11062c8308f604522c6311e4d8948b705616c1ac258530d2418114690da154870831ec056458830d21eca70c607a1bc14e5887720c194871fc114670830aa1448f02585922c48c258fe0da418368f629c9b2d40f61446507b29c368228510aa1b477015c3f90e1ecb90e10e2348c91821b48b0f90ca4745f82c8b90e23488d8610ca3d9060831146c8c90be478538830e222c308b60530ca5386d0b21ac318bf11e498288651171fc458b705920c3d87126c0e2348550fe1b40ac0e94e0fe1c42c86f06f1ac5385b22c40c358368d20ee3f9062461544184190e1448f0830fe0441b4538f623c9b2c527)
(k 7 14 0x17a194378368c10aa0763f86f08e14c3490e1ba0545a81f0761b42382f8930d22d8359291448b05710e1943787f29c03e11c1e88733421cbd0931748f06d07b0de928870d224a3f88f07309621ca720c1bc054378550ca0ec7b0a720c47c3191623c9b))

set_option maxHeartbeats 8000000 in
private theorem x88_h2_117 : ClosedState 87 238 (0x8200000000000000000000, 0x400000000000000065d5554000000000000000) :=
(br 60
x88_h2_115
x88_h2_116)

set_option maxHeartbeats 8000000 in
private theorem x88_h2 : ClosedState 87 238 (0x8200000000000000000000, 0x40000000000000002000000000000000000000) :=
(br 82
(br 86
x88_h2_1
(br 76
(k 8 19 0x328f2214378670e60ca4081bc058ca17c299160231d41b4498f2204bf08b06e0ea15c15c930c63c8498da20405467079216204318691bc1e47325412c2c89312a18c6b02b88112a3380c42a90214c488de12242c2285718c274358670de3c83c9261262548a8e6122348e20bf0f21982e87912a2b84084d0c21ac6f02b0523f40a8c616e18c9d1dc4542f90d04523a17c6b11109e14c2f8e606649415c750b23b82f8ce0d21d43587124c8911d05f2fc0dc368e21ac1843589d1dc4544987713a448f60d62323442c84091205c388ce0d6274630431fe18c3589d1bc35c3585f24c19c790319e24446886907e1ac850490ea1bc2f83a8c61c47b1f41941e42e8411dc3883385d07a1dc3d8fa0721c41e85522487040912344114858410a21ac8d87513a3e87104310a3b86e8431fe0b46986f2547f)
(br 74
(k 8 20 0x630c20c24985306103718c8110709a144498de0c224c67051122458338371c60be22c570488920c4244650c2348ea06212423c5b08e0c62985f0370a2378249261841d4298ce3e81c8750370560f4630b60a215c6f0c20ae11c93061154184498ce3c87184520e0f21842a8d20ce2444588f14c23c570ca358338630591e41648d09e12618c4586b1941e40d85709a1d46f1b41b411c530d60d6338e61b60c42f83588f19439847a1e06e1b47107d061474359151e47702f80b03608c0f8ea1b43987706118637c468f20d63e86988d2049f07919a3742f90d0d70ca1d49313e21a17c4f8d62043383c88d1cc3b9121121343a8408d60911341786b0ea2244699e42c37c7093e0ea27c358de23c8304fa163046c81d4d31fe1bc610f223227c6b10b12627c1d86b1c408e27c6f2121ac168432044241c86b2247f)
(br 73
(k 8 20 0x1e4348610b2244652fc1942e85908718410e3985f0c2428691151b42fc348ea4783843088f0aa2c82443097e23c42876114114308551b423c3a85f18c244329160551641d8450c61b49d0350ca4f8d60522346784787519e7a81e42d88d0da0b82283b00c2886304902e17c8f00e07c571050ea3c42888d1341a23f86917e154298ca0b2454318de11e4382f88c87f3443593e38842c4911617c1166b8fb06617c9f06311627c751f421a3148a84722c41c2f86b27c40c2a82a8d62c83f42a91627c5f8591a44790b05321c89)
(br 63
x88_h2_3
(br 78
(k 8 19 0x6f0b60ce0ca1c4298de468389020ce19e468811e41647186d0b72046b0b711a0cc2441518c09f1c4810a617c358e60c619c2f818c338e2408ea05214c3585b9023b845c1d8468da389230d61943b8f609e15c5f85f8de18c3d86b0531dc851190c6344464318290a24082f91d0ca1bc359091a41d4348630de388318490de102358673643a41bc711e42048586f1ec3ec4f859216428fa0b231c0f4298fa314870288711ac3d8770530a23988286b19c0fc3487b1f40f63e8570761448506b0ee1cc8104720a14c872241c40cc6d0d21ac42c3486b1cc19c2b8871d41d47702f1f442c358592148f11b11e08a1e48110b0aa1e82586f13e06d030388f6154378d608927c6788714c83)
(br 68
(k 8 22 0x144278478760962281b84b0a223c591ac12c8e84711e11e298571a41a48c8531c40b23585309605e174571d40ae22c478d20ae3a8530e22d836c308911a4328710ea2f82c91d11e11e2d8478a60ca2f8fa23409e1642f8570ea4284d0d23d822c868d61ec2d81843890a2f8868550d616c2f8a63c8358ce0450b2184858850f48c8678a609e2fc3d8470ce15c691cc00615c6b06640c3d9190590f62a8228591a40c48585f1cc770e321a0ec2a8690ca234245030690ee1c47307714c83013c3384516a0a41b8610f43f01524e234530531548711d21a0ee1cc338fa07e4782d19e1d4114478d621a4384685110e8a9020690e21ac3c8ae1243283946b19e14c348870ec34c15c6545c34c3c8fa0d63388686520c468439190ca2343081b2049f)
x88_h2_9)))))))
(br 79
(br 86
(k 8 22 0x4e8710490f91c61147105d1b41246120e1aa1142c93a0d6348fe04d1241c85109d184124710951a4830c112616c4e81381b184124338550fe1844e8931c47506b0951b43884a8ea0fe4e8591dc17c0dc598670d624c2f8ea1dc20c9d1ec1c42e415c711d4144248690b24e90e10e1143187886310e324711230d63ec2c8ea0e23090f22c08222d231a61642d88e83f88234c6f04187a184398aa1a47905105f0761bc590291843482c8e318e2e44e9290831cc710cf13a1643086f0fe3c8fa04389d0b61ac3909e218e105734c11d1503f8ea144438ca0fe3d8348931f6134590490fe3ec3d8de22a21c728450ee3890202183d06c148c21c2348510b20451d43082b8b224c710dd0de1647907f1264091a0ee18c6482283a8573c4648551c42c8610d210e1dc3a86f2041443e86f0aa1a47921434c3888d12a18435c431ba0fe1f43386142422c3f8610fa3d85906103e2743888b21489)
(br 70
(k 8 16 0x925984086d32c8b83a8b318a8882b86d14c7110f1261c43982582d0e63186702699611c398531bc2a8338730de204298d20aa1bc6d25405e24c7105b0990d237855254948be1e62cc4c91d1020d20bc408931c4948838550d243c4092a3283c88a855484888610c51321cc710cb22c1cc4590206517c318530de19c911f41240a43986d184348258a20cc2c8710e10fa409061130f28d89d1d60ce1d42f87d3c40c43389d42c274418a21823a42c8368830fa328c21a620c710671e612c278571261f4810ed10617c9491116c89)
(br 68
x88_h2_12
(br 66
x88_h2_13
(br 64
(k 8 20 0x252274076338510451bc458338c211621c691261ec7d04d06a0de11c268fa41c10c1a8512742e4498ea3581147d0391221e43d8aa06e1347507d10e4e8ee1260d63c84507f07f0c52907923a3b8ca04f24e1247d0e51d412c9d04f0b21ec550e51947108b0f608e21c3e8b31943dc1e4750fe2746b07d02e274168e23685983c8b20723b86f06f1323e8e61ea1942a86d0fa2d41d43ba4e39449c1cc6f0aa1c49d20c13a10c948510da3582a86d13a1d48306d0ea38821c9912619c368830f60ea388ca0b2274388750ca3b8b60751a2274598e21944ac3d82d0ca1d47701f256264148470ca2447d07116a2742a9062e81c81c8ee16a3384f0ae1ac3981dc910b208c790f70a22d84987f03719c388ca0751f4388590751ac168991bc344708390470ee2a90920c95)
x88_h2_18)))))
(br 86
(br 80
(k 8 19 0x1ec274730c61bc0744e8310763583e84b0631cc7504e87b1a4398750fa3b9020630d64087f85f1ec1023b8450be3788a8ea428738cd0de0e23e81d8f90f63490e0e21bc428688410c61bc3987b204354871fc04d13a408690f62e84508722a06c750be1bc3b87f20c08e1748703310e16c2f8831d430c3f8f62321ec6f87f2048907d0be32412c3e8892041743b85f1ec1042a90e45837834a421141ec5921a2041bc2f8811fc4548304b0fe4141fc399064283785b0d220c871150fe10c3d84f0b2204892340d220c750410d24086685521c18c204448364691e0630ce4683485d0a21c44688b21c3781bc4183609c0e8f64881f4750de1ec1dc810450730f61bc3385706c4091a07a0fe0e41b06a0c4149060fe23c0180f0de4584684690106c078812149b)
(br 78
(k 8 18 0x2551930c899010910f23244a87d1bc3183f8590e21dc3e8831721363b4078390c61fc478f23a87c8770be1d44187d18607a17c9105f14e1dc8906314e104368fe3d83ec6f1060ce3e80e8d61cc1c4768f60de1cc590511c24882e87526c354770db25641c630690e61f44889b29c29c1e8fe40835c3b8f606b3246187d1bc114278590ee3a86305117e44c81214092254b9052164078690c20be1d45f8e20fa118769920fa164359020ba1f4368810f64892606d0ee5390b0ca10629c6f10b1640a41c8490b2224430492440e4488470c6384810c91a207611c8115c18c368810e63f87d83b1221dc7b08f24c42c4091521487)
(br 67
(k 8 21 0x821648f1161261047d0c91720aa478ea0a223c3683b08e1f44904312606f0f4248b223c8990207f11e408d91e22683a88106d15c2a8ee1821242c8b90770ba18c3790206f1143f8331d43e42c8391f4a70eb1941bc908fb25632c18c5b07638444c328ea348268d90fe226144570770a61947507f0ee1341245711c498288cf086538e20821a42d8398650b2374550e31ba1043494e3c8918410491c406c3884907112c348861ce1c84089a09a1c41d9170ee539060590ca1f4b30eb0fa3b82d8510ca538918310821a41c8a720c1d4598a71e47b0238550e22187b1ba16411c4087129c174648791fc8910b1c208e2a8532320ee1942909318c13c490931bc1e48b08b1961a4710830c60dc2a86d29c910590c91c238820c75092348790430f61648906908e1043e8fe29c14e458492448d0348811c63ec8f0ee47c324198708de3a82a8690fa3c83286f0f25382386f12c3fc3286f12629c9109123485)
(br 68
(k 7 16 0x431860670ee254c306733c2150d12706616c2888a1f47503986d3741b43a9fe07e11c2785711e434850e711e2c9260cf11e49819921116144388ea5382587d07511e8c90d1260861c44f0cf09a2c81985129c8104d12b0c21f52908a0721c45b05b1e47b0498ea1241245b0e61ec3f82387d11e1645f23409a4982d8450e224c7b14e488678e70e72343485388d1ec83)
x88_h2_24))))
(br 80
(br 76
x88_h2_27
(br 63
x88_h2_30
(br 64
x88_h2_36
(br 70
x88_h2_38
x88_h2_44))))
(br 76
(br 83
x88_h2_47
(br 63
x88_h2_49
(br 67
(k 7 13 0x4d0ae1942c82ba4645c04d4a4591de0da1342b89d1944a45d2e442c2684093a38c0a43488615c2281e4912023683089d164770391b21340884317215c4982a8c23881dc2f02aa564449087722e0e44e89316414c218fb13a338fa0cd0b66483d21e19c19ce302aa522c819d291922982787d1dc89)
(br 78
(k 8 14 0xbf0da1e44082d82f0be3883c8498ea1644088d19c1262443c8e20e21e4488be16617c651bc2343c82190a204164368810f2388598ae3187690b0750b617c6f22205e3181d85b086338811f41441d85f06a0be8e859851102244570811221e4670611b46b05f07a8e25c8d10f51ac17c378fa3d816468a4632c1ec3c8810723887a8290f61443c85b1f41e4468a60d211c338410aa328928f50fa20419c5710a358e60810b21b4358351bc2144092515c1142c88118c3d415d231ec7708105a13c2c8178570b6398770ef1da3741f8f51ac17c2b8771ec89)
(br 57
(k 8 20 0x5f0f48b8278471ea16c358fa03e88e9282c89e2260cc4d8be4487a8650b61f449849a2a3a8828f121e1d43e85b2542242e89517a434570951361f47901e9121142e87913607a3e8630791944a85919c224254930931c21e4570ce3484d84f07919c3e8592040fa3c8930ae1a40e43a92a1261946109504614c498ba06a104239023782282f0b611c3385e85112a194930fa0ce3742f8f217a0b42c89b2047106b12a15c3082b9123b81bc198513c48787705107c9386d18e1e48a90a05b2261e45f0650723bc3c85119c2e44485b15c04430865126378f60fd21a1545f0894942781789509e3a82d89515c0f43285312a3787385b184494328710de348254570be1bc2546117435c4a8ce2148d)
(br 68
(k 8 19 0x85194388bf21e08a2a859065174308238da1be11469023a3a38c8888e86915c7686683f1da13c5324c32439c3e8ca07c0a8510950fa1b44284f11c6b02f08a1a4114428ca1d43e86b06b08e388be12622c1f44d8c947424c3e89b17c15c6b16c2542d91a0511364a85507a134328498330ca3a85f0cd136348668ef07a1d44a89b0ca3684d8d71ea4682f8fa0ae24c2f8b6164670270621644084d10508a1c44f11d09e234868ae08a1a43885b17c3442c88123244c2d8ce3d81187d0453d48c83e8f60f62f8428ae3f477)
x88_h2_56))))))
(br 78
(br 83
(k 8 23 0x2e8478d23f84d88f11a4283f8850468de19c4d88f04c0b82b1941863f88d1c41742b8138951a4730c91c2254468ea11e1743181385f1363487f11a3c8324208590d219c7f0ea0fe3c8851ac1bc3581e49b0e23a90619244c8d8da07f2f46483a9063b84d86922423426c138630722347108d1841042d83b1a40cc2d88d1063a81c8690410c61d41302e0bc158ca07a1fc79083063324618d60c2368858610f24283087123642c73020a46184389171dc11a598d72247b0b90c61d47d0928330b61b42f89b2341dc3883c91a3482d87d0c617c2886d1bc0b63d43b89b11a6e8b91d4910590e22541b46b09e1cc6783e8ce1dc0cc3a8c61861c43387d0b2378338410e21f47b07d2243443e9061861f4258410b242c198752448104684d0b2378730ba0923c8650d21b40923284d0c23d83c8470ca1b43d85909a3f8890830ca164750d909a15c1e8690aa3b8418330ea164810e10ee1e44090a1f487)
(br 67
(k 7 15 0x1243482b8ea0aa1a4488da1de45c478c50f6328838b202745c1d8198571b42c8811dc0921e46988d1967683f0791223681e85315423448a060aa2448d8b221639c799024181bc830ce0834ac590671843a8479211a4124790cf3643d8811f423c15d150491063687711120489)
(br 68
(k 7 13 0x4d8711861921dc910b6226358d2136364888510e21363d45b2124681145703ea162f83b0cf13c08a948fe06213c228d61dc7b0671361c4398830ef0e626d2919e0e613c4d8da1441443990d1642d43b8731f40fe2883f1ac81)
(br 65
(k 6 14 0x248910512c41acbd04e1f46791f1bc04e26c6f1ce2e83790719e49c3b8ea0b21c47a90109639c8d0cf23642c33c3e8a20ec1546d1171ce358f607e19c3b83e87a8734ac164388923785a8e522a1dc7b10123481)
(br 64
(k 7 15 0x790e6144244698630570b2174338791fc42c2d8de4a815d292320ec238f922206f43c9511d1f21ec690fb0b6398e20f610c1ec670731222882d91d122368d607b12a858ee0691fc1446f0c22120e4288ae0721a4288b617e3986b0c60c20de8e88d0823687711d07a16c378e20d61dc208710da4347526c0d44a83b09524c0ed1910f0d64645f93609e1bc1f8da0de2883785b1cc7d)
x88_h2_63)))))
(br 74
(br 83
(k 8 20 0x3990f1a61e41cc410aa1f41f46d0711b21b48d0248571263c86b0e61944686d18c4d81cc9317a19c368850fa2345d07d0d61cc258850630b61f4478e230c3cc590f20e632c2086311e1f4671a444c910338e21a419c208691f4136338631e426c3e84122604c348e612c1a43c90a09a16c318b22446f0912321942f49b0911a41265f86f1361947111a3a8348450ba0c6174bd06517a44c6d8ea3b83e83e8ce18c3b8858e61861cc268792161146f0931963483e9191ac464708d91820cc3a9220f223437936408668c31821743a8d10d30d226c3b9024486c88b09611a318468891741248102d0ca41c1988d102378468811d47f)
(br 72
(k 7 16 0x8f0ce1c43e86185b4940c21e23585f0f42fc670b611e328d30338ca16c2f8f223216c608da3a826c6e88f1861363688b1d4570458791361dc4185b2f46a87503b88a0dc23c53136184670831b46903c98626c228d10ae1a426c670ca0ca3b8c609e1061ac2ba2a0c61ac2b90a1a62fc328791541942585519c810370f223a1e8550551741ac30a1a08608a308ce0ea3e46d0452146f)
(br 66
(k 7 18 0xfe2f85307911623c610da0f234c5f8e21160fc1c8611ac41c6508902f08a498bd0b22e80d6018450e624c7924213c0cc4186e23c1cc4588f1c46583e8b71124d8d20a617e23c9316e0d623c6507311e3b83287926c618328da318154898e30a2498bf05118c184448ba23a18c478d22b8348688c223a384348e21e46f0770c6464454268610fe2b8478d20fe2584f0692463583b86b26c2d47306b1bc81)
x88_h2_73)))
(br 72
(br 83
(k 8 19 0x1ac3887710e268550dd23a3280c63c8d53fc838ba0be1943b88703d2322e42a9da4740d42fa1a1821942b8dd314750510be1bc278370aa10224c8c82b0e28a8fa22a0a24342985b0aa4982a90722a15c6f05517c1442b8c621c8d05d06e37418c438811548a8c523c1f4388770d21bc4088d0621261bc24c408ea2342a85d08d1f41b0651a611c2a88d0330de3e82e22a13c688470aa1743e84609e11c378650aa1743e81e11a308ce0550e22344508e18a3743287103613c908df18c17c4586f1023e817c469d63091503a8ce638da0770aa08a3690e1a41b43e8de20442c8d20c21c3b8ed0d21da154750338551d47d2241e42783c84f0d42343883e8c61942e8691ba1923a85f0de1843d10b04606c6c8371a640c5503511a184188ce08b0f42785f0ea1846f8da4d81d42888123c1c46f03d03d464828651ac234498d117c4742f8ee21a1543690e20a1548308d26c85)
(br 70
(k 8 18 0x15c3482b8c61bc0d21b87909e2f8178571941e42383c8be13c0dc6326c1a4498610c603a3785708b0de24c470bd05e10c498288ae2f83e8590c218c378a60c21d44982f0863887a21a15c3791d0ca17c4d8aa0e226c6a8810df1941bc2fa2a31c6d0ef10b26c1b42b8931c40b23e87107b26c5f10209313c408ca1021446119c0811843686308e4d8530e21bc498378ca10218c3287115c0fc2b85517c8507d0be1641642b893194388ba2021042c8650e206a2143298a06d0ca1645f0590da3384f45c45c3889637444c308de4181242b8e205a0ec6e83321e1248305719487)
x88_h2_81))
(br 68
(br 66
(k 8 27 0xa613c2f8730b211e6482c86d12c24c05a4991e2b81e42c87124c2b82b8e62887387d1141130963588f0e22b89308a13428859014916164228aa0b21b8228551262182a8931162782588f26c1444984f14c4542a8e609e1cc2285917c7501723a07c1389305909613c8f08f12610c2586e11c23c570470ae2982291317c1ac788470ae398768590da1f4479361261ac458c23484984711e1b43c8478961269191306b1d624c7509311e22c308d226c5d0929160ec9485708a1641e4598650b21cd1511308a07c4589e3d826c3d04e14c0dc388471a428811430a4a4244d8691740b21145f06e13c7b20c07a14c2a9261d403a588ba1a41f4c31271061143c8f65385b820cb14944642f8551d442c2c84514e1d43e8f63b82b8b70574944a42c86d1a442c288451ec7f)
(br 83
(k 8 21 0x474278e2126126328da1161942a8458ba164750fa08f0fa144cd1da348899270660963283e88e0ba1d50d21c23c444872341263683288d0a23a8479290a211c2c8870ea348a610e0ba12621c651f423c3e88b0aa368610871a41d47116c24c2d8798c31f4234710ea116348be1020ae3687108f1d40a23a8810da1a40f08d1940bc2d8fa184670590ef10e1450f08748c3e82c8870fa2d83a85910e1f4691ec0be368650ea1f43dc618d922a9584986542c658668e223a1d48100482d05603cb51ba308e60fa1ea204468470f60cc3488a0fa2f8fe0fa0d4338f30351d40f4288b21660d45b1dc1541e91b0dd0fa7a87796a0ba8c82085514c174399da1da0fc5a82a8a64681583d0f63f8f20cf09a1547b0d21d43744090e39c1fc450871ba1ec790811ce0f621c5b2341dc3488d1648305710b0da4685d0f61a44084687b0b639c7d0b208a31c368591d49b)
(br 77
(k 7 15 0xae958228c708615c1d84f0831648d07124a3d423c7187f0ae328612042342348f0671f482859174324468cf07d11e4084185f1022c8ea08106a4688f08a1fa3b44788d1542e8650cf0ca2d8678591d42dc3387f1f46904190217e1548d02296e2043e88d1a42e82f86711a204478ea36819e1643f06d03c0d8ea1150b21b475047494570750b21b44b0490fa194369021741f4691ac2cc278270761fc228418b22043b43e8811a47b)
(br 65
(k 8 17 0x1c641c2d48783d0aa40817c6d0391546902d90e21a10c6907e12c2f89a0d23742f8ed1142883483310e328648dd0a235c828368691ac46c8718a0870f42488b1945d0438770771b42f98a10246d0d0460d40dc2f8d63a80981d22a0ec3b84f1232042281f84f0be358611ec0fc2a8650c50ca2e88d88b1d42887b1e41dc34c87021cb13cc7c8cf0a23485505d0a21d45f10f1cc08e589ce2c8278450c11b42587a8512040bc40a221023d85906d0ce1d42384f16c19c3d88709e3046104b0f62f91a0d21440e6678b72347f)
x88_h2_90))))
(br 70
x88_h2_96
(br 66
(br 77
(k 7 15 0x62164288610390a21c42296e226104288612463d81385315c1c4778550a21643081b88f1e433c388a63a82c8510c21e45d05f0ae23c2e82e86146412d250258be0e22b8ea09e3d82ea263488e8471164245c8358610652f52320444c288d12160821c47d9131d44083287d1741d41c45f1a47f05503f0da184750a623e2e89085f08a1c4690a2418308790ea20408c5d0811a4a7)
(br 65
(k 7 15 0x2686507a09a3f8550328fe044138e21841041c92b08a298388388550f43b89586d0ee3f83b84e17e1f8531d41242582901fa56208390d11641542588b2164ac790410660fe258530aa1d4378c22e8958a2036154458452260fa1b8e71250823c85107f08e17c3788b18408a928270530861fc471c41d4a711e3481e8590a20310b22f8a704e3c8610aa06e1bc538551a47b)
(br 44
(k 7 13 0x1ac298ea04e08a1e85318c2883a86b1741cc4783e88f18c228d211e1a42287118a45c930fb0aa48c348f60fb14c1446921c1541f84f04f33415439a3a0f48684d0930d60ec4587709a2e81445704e134438650871c48f20412621c710d218408c498732043183b09602948c858f60ba1a43d83d1ac7f03d0a211c328358f20f22e82f84506e34821c7507208b0746109a408178b508a4983c86523ca7)
x88_h2_105)))
(br 64
x88_h2_108
(br 62
x88_h2_112
x88_h2_117)))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2⟩ h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x8200000000000000000000 := by
    rw [show (0x8200000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 81)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hc2))
  have hfb : Fact 238 (cells c) false 0 0x40000000000000002000000000000000000000 := by
    rw [show (0x40000000000000002000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) by decide]
    exact fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))
  exact x88_h2 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2.result
