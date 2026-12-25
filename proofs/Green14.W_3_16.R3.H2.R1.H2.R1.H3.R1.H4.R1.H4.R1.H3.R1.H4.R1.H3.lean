import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3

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
private theorem x87_h4_3_0 : ClosedState 86 238 (0x6840000000000000000000, 0x80000000000000001780000000000000000000) :=
(br 76
(k 5 10 0xd61ec808fb1fe08137470a220be374d91111b20cc118071a41fc3687b1128183487d0e619477)
(k 8 20 0x174368cd0e20c60e61a44d9960e61643187f444810731361a43dc1a8fe25c790970d212e4d8ea0ba1b4328710f20d208c3692e0be408648650e21e4730cd26c7705f0e61a425c2b02a056408318820fe368f61921441f85f0ee26c3c8205130e60e22c8794447d1111da0341f8690de0de19c810791dc17c118e6077344648ea1ec950d91361f45704d0350be818388590fa1cc770264581bc2b8751c4308490b21c21cc6907d0e626c848570de1d4790e112a4090a1863644143a90a418818c310207740c618b209e0ee818c30da2046908614c12a1ec690b21b4288e60ca206648c3102344218530e63c88321c0ee1a43c9f612e8c87c8be41422c3b86d1cc17c17d111f40cc2785d0f23f8144cb07f4443b9020f21cc8290a20c4940a84089217c87224174438510d70a26c84d0ed20a0d50309b20418c2e82f8d626c3f8408790ba01c874440ce404368813ac184fd1a491))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_1 : ClosedState 86 238 (0x6040100000000000000000, 0x80000000000000001f80000000000000000000) :=
(br 67
(k 6 15 0x4312a1643584891512a1ac2ca4a12a2482484f22a3681fc8112a1a45f016cbf474358530be3782e85f1e43947b0530be3e81f8590e616c3e8ee1b21dc2f83322e1cc83)
(k 8 19 0x1021f41b83f0f607e3984586d0451ca32c178e60e62885b0c62782d81f8f6364368630fa1c4348ae18e18c4a8731162f8174c311307e4884a86e1b613c4a8960b62f82b92d1cc3e8de07e13c1243492515c2dc3e8de08e15c828be1ae17c3792a358708d70b622c1a45f0c61c42886f02d0b21bc7302fa263e92e1c24143e83789712c3a44b82d1163982785d12a15c398be0990acd71dc1ec12c8e89714418c1646f12e15c3b87b07e1cc2d04b0e41ec4b8ba3c8368810f634c218391090722581985e2261ec6b06b18e4888982f1222786a84f07a3943b84b12e17c5d0390ba3c8fe08b0ee15c5904f46c1f8458e607e258288630ae2682583f0ae1441c8e20493b4648de0963f90a20a15c1348283d1b21441ec2e8f2444910e62220fc6587717c83))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_2 : ClosedState 86 238 (0x6040000000000000000000, 0x80000000000000001fac1e3c00080000000000) :=
(br 46
(k 6 10 0x72264378338368fe24c4886f1ac1fc5b86f1c40392dd2923a1c40d46f16401f0465b8fe0b2244498e61bc1bc711162f80e41b8fe08e19c8b0471c465)
(k 8 18 0x4d03f0de4088b07f8931fc3686f04f0ce2643788b1cc5903242896e03c0f82f07e09211c6f24c06341cd505e1b4264471fc264178470b23982387307e32c670bf22c7d04703e0bc8e83703f19c0ec3686706d0ce2c8fe1021cc3492205e1147d04088e19c2782f1441241b47f0fa2446308123a1442c8910fa3785a83e8ce2449903996e2443386f24c6b067212464178238fa2442449903f0471f40fc9105e3987583f0ce4982387d07e458638bf19a08e41c9906708e1024c8d63f83f91122e2787086123a378e202f24c33819c4c92647c730278de1cc1cc930fa4581bc2391624c7102f0e624c238fe32845c810ca1f40fc24c368ca1f48b0590d220413d2708e0fa22c4b1fc1d23cc8104508e1a47f0620811fc498912644945a8671f46b08981907e4089906213c3682649322c1f432891144244630d105a1444988b1647304703f0fa16c731bc5f))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_3 : ClosedState 86 238 (0x6040000000000000000000, 0x80000000000000001fa41e3c00080000000000) :=
(br 75
(k 5 7 0xda1cd290ca458358710691947f0ed0be0bc3282f8d211c7d)
x87_h4_3_2)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_4 : ClosedState 86 238 (0x6040000000000000000000, 0x80000000000000001fa41e3800080000000000) :=
(br 58
(k 6 13 0x1b47f1262c84108e0370723f8970de22c10c9307f1a47d03e8de13c0e47f2220ce1bc9312e388388ff12e0fe25c178fa1fe1c44089718c24c6f17c16c3f8690fa1ee1744b8670e2498ca0fa1263284985d1bc6b)
x87_h4_3_3)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_5 : ClosedState 86 238 (0x6040000000000000000000, 0x80000000000000001fa41e3000080000000000) :=
(br 59
(k 8 22 0x134ff1c20ce34c648f92042422d469092184858350aa4987f8c60a61844990b1641fc859271d41268b90b1e60d4204298931645d0de18a0ec2e8750b20ea1a46725c25c498ca0e91f224d1324a0ec24c650bf0810cc5f1f40b214cff22e3cc3c4338321943e8e90450d24b8e625642c188490b217e12c7f10b25c3e8651b40d24b87f05a0da2f82585f2043e83f8b62264942f8811260b4328e64c87c82f0c224c3f81787f2647103289643c2c4248610e22a83885a05a0e4378be1f4132498e60732dc2f8bf1748b)
x87_h4_3_4)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_6 : ClosedState 86 238 (0x6040000000000000000000, 0x80000000000000001fa41e2000080000000000) :=
(br 60
(k 7 16 0x3389107e1f419c2f0310c22f8488c60ce4c81a45f0420cc1c83f0c63b41f42f0590ce1c45d1fc1fc4c87d1bc1bc3287f1d422e2f84d06b2443287105f1f41a4991cc21617c3686b2643f8748630de3e83e8e63b86687d0e635c97)
x87_h4_3_5)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_7 : ClosedState 86 238 (0x6040000000000000000000, 0x80000000000000001fa41e0000080000000000) :=
(br 61
(k 6 12 0x1044c86f06d082144338991ac0fc4b89119a4843a8e20ea0fc1686f08a0bc7d0410411ae2444c8d61c435c3f0de1f45f1130810e21a43f1d60d21bc1687d2642dc4c8be3b84b871076144368771321f465)
x87_h4_3_6)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_8 : ClosedState 86 238 (0x6040000000000000000000, 0x80000000000000001fa01e0000080000000000) :=
(br 74
(k 7 16 0x2784704f0b22f8cf17e1623392624419c878470631262f8e61263686a85b0670a21e448a3e40c6c87086105e1743c8e224c358de25c0693f47306721624c6b05b0e624c6f1d4126348711020d21f83883f43c0fc790790d23984986d1947703f1b21222e87303f1b43840fc5d02a0c21644d0e624c6f0470e63a8838611222d8248ee458328158a23c43981686519c7b)
x87_h4_3_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_9 : ClosedState 86 238 (0x6040000000000000000000, 0x80000000000000001fa01e0000000000000000) :=
(br 43
(k 7 13 0x394931f41f4790498fa3883e87109a0fa3284704d0d212c5f1fc1943886a8631fc3c8748931f47703e9261e43f86f07d0de24c6b24412216d290e21dc3e8f61260911342f83f0ba1cd290b60be3e85885b0923b9160931bc248488e61a41bc79079126358398791263883486d06a184248791d63b8238f64a84a84a84716c254690951c43e8238550e21fc3187d1dc75)
x87_h4_3_8)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_10 : ClosedState 86 238 (0x6010000000000000000000, 0x80000000000000001fc970c000000000000000) :=
(br 61
(k 7 11 0x15c1bc9681586b184b50cb21e2fc4786382f06e23c810de3c8898c71761e40ea678720ee184810de3385a8478f211e2a8650ea2d83284f0ae2543a90f0bf1022546706b0ea3b83289b11e1dc4a8de3687f817c3a99e43c4f08e18e204670ae19616c348de1b473)
(k 8 19 0x3a83791e1ac3884b4c308a24c2190212641824c750e220cbb08b86320c4083288f04f20c2c8690e25a8c707126c20c23d1712a124174388812ec6b05d8190921c4931bc12a4d86518e3b84086904a91e204499761dc6386f09326c7519c04f0ca26c6720c1bc5d91e2a85a88789b2044786689b0d23787716c0ce26c3b8652121bc8f0108611d43b8590ca4983387531c3881b88f12617c32c118371bc2589b2046d05708e19c3b8254104d919c8302d87730c229020c6204678770699360bc3ba1e1b43a8ff24c06325493102378e622a13c0ec318752c442c31a5619424a2f81d50f18c2d8308ce1749b01c41e8951450f0952fc1443905d12a298ee0570be4a81d0ba1dc3183110239837c3709519c254570ee1346b0951ae26c3485d0e61dc8b8de12a1dc3582786f0ba1ac9b1b40b48c90b04f4ac1b4551a64243786890d0d64d86523c79))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_11 : ClosedState 86 238 (0x6010000000000000000000, 0x80000000000000001fc9708000000000000000) :=
(br 62
(k 6 9 0x39c8b8ce31cbb1150f51262c83106718c3b8e609b0ee9586b2421cc1cc931b41b48a87707331c9283189b0e623c368aa19479)
x87_h4_3_10)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_12 : ClosedState 86 238 (0x6010000000000000000000, 0x80000000000000001fc9700000000000000000) :=
(br 63
(k 8 20 0x3b0670be1c43084531c1f41a43e9d24ac8a82d0620c20c42d8d91e24d89582d17c01435839032338ee0ee0aa6990913c0ba1d4ed1621841dc38a2a0be1ac4789b13c590638b23fc0c42e8863187c8c707a0962c83b88f19c0f419a2611e2785d04309e164308d622a13d2106707a1642585d26c6d03e8ee20c4d82585d0ea2c8450f50ee368668c63983e87303b344909171f20b2368398c637813c7723a1ac8b86984323c7f8359d20ea31c9b20443c434189171f40c62f8ba1541542ea4e0de204f90c70de26c7506b0fa18c4303ba1e49c388df1b4790878b21143743c8c604d0dc308c708e40815c23a4e3681849b10217c2c86f19c7b)
x87_h4_3_11)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_13 : ClosedState 86 238 (0x6010000000000000000000, 0x80000000000000001fc9600000000000000000) :=
(br 68
(k 7 14 0x23c46c9688f1272ec610370b21d417c254408451060b4490ea6f81986b1f41a4498de3982541bc7509517c479761cc5b10907234c2c84987e13c4783e8c712a1cc6f1b42fc9085910944c268378ba21a18c550590c61dc898fa20c7f)
x87_h4_3_12)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_14 : ClosedState 86 238 (0x6010000000000000000000, 0x80000000000000001fc9200000000000000000) :=
(br 70
(k 7 15 0x1842f86987b0d63c8448570791ec3589e18c0c4771061ae0c4278630b51dc7305d92a4543b84785d0f63c84a8e618c6706316a13c7f0228951cc3b8658f218c4184a86319c1147f31c4b42b85f0c623c3b82686308a23c7f09519c5905a91e1dc23c630d61ce254670951cc3f8b61061ec3588f12d22a13c790d920623c671031061745508f16c2542e86b1cc9b)
x87_h4_3_13)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_15 : ClosedState 86 238 (0x6010000000000000000000, 0x80000000000000001fc8200000000000000000) :=
(br 72
(k 8 21 0x371e42383e85f1021c47f03485d1fc4a4408be4d82f88324c1fc4083116c20c4d8550c21943888112616c4f09314c31c1f42e88d10211d1b09b07f174468f23183547f09e08149c5f1ac0ba13c3189b1fc17c30926194348498e21ac5903f88d0fa1849b0d620c20c4d86b0aa194389263381b89b08e1ac278258ce36818c3e9261a41643188116c368cb21e3784187d08311420c3798e0d61bc498b21b41f4468c62b81ad2907913c3d4498b21b41fc6302b40c730b305f2341682f83f8ce2683f88a1543687d1ec08e5a83d9ea08149c4520e1f42b87a87d19c49d050470c2368368d909e18c551aa1948f)
x87_h4_3_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_16 : ClosedState 86 238 (0x6010000000000000000000, 0x80000000000000001fc0200000000000000000) :=
(br 75
(k 8 16 0x3585d2243882f8d11fc0fe938550ca174448b205f0ba3f8711123184485f11e1fc338da22a0fe318590da3981fd210631ac3390506b1cc6d91a21e39c4983186509e1b4378591261c52d0930ca3387f1d4114948c71c642c5987f0623448a88788916412c338c71b47d06d0930da8788d86b1bc3e88d8310fe4681686f23c0bc2c82d19c7706d0c61dc11a3240d0cc898390ea3d83592906b1dc2342a91e0d63a83a88d1fc1dc1d9290c62e86d0350aa454948fa19479)
x87_h4_3_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_17 : ClosedState 86 238 (0x6020000000000000000000, 0x800000000000000017d1c64000080000000000) :=
(br 58
(k 7 14 0xda2d42c4899071fc1b47b0711623a49709512e21c25c6d0810dc0953f4df12e1cc6f12322e49c6f8491fc1fc2c83f8da25c5d1e41743d8970870c43981a86107212c2e83c84d0c2378fe1c40ec188ca2561b4358ee24c3fc9519c24c4a84a8e612a4b83186d1024544a8971e40ac36893154a7)
(k 8 19 0x9582a84d1c64389719e37c474208671fc06213c7f06729c2c8ba07725c0c43b86b0a21244983589321c3785919c1a43589316c0c66d8930b6308154a71be1743482e8691dc3d8e609a0e4218610ee1ac44c3786929c792540823d84b8f20c21ac3c92a25636c870c110e1fc9303c8550a24a8930fe48c9594e388104288590c23384325a12e43c6f8870ba3c81e4950f63e44ac3c94e21c710438410ce3c8fe12a498ca03d1fc21e8b8f20fe0c23fcc11740f2308498b63286986b25409a1fc350c711417c3b86f2547303d092144498268630f23094e4081e83b07229c8083781c8be0fe06c1c8ba0fe0f42c94e3c819c770f61c4398a71260ba1a41090e12c2c92a07a29c8b84b2046d))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_18 : ClosedState 86 238 (0x6020000000000000000000, 0x800000000000000017d1864000080000000000) :=
(br 70
(k 7 18 0x25c25c5907712e1445b0e906e1dc4086917c4988d85318c2042d8d607e1dc8a84a89e25c7102f84f1e42182186b102308551ec19e17c388c21342187485f1ac2dc9304712e4a8e616225402e2f8371e4750689623a41b8630d616c3c84b0e224c1ac3a8932546703892e31c18437097236278550b619c6506b12618424c670971e4608ba0f20c4638d50920ac2a85b0824381243a87125c33c278f20ce3a4550711262d874897184a7)
x87_h4_3_17)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_19 : ClosedState 86 238 (0x6020000000000000000000, 0x800000000000000017d1864000000000000000) :=
(br 43
(k 6 11 0xce0ca25d0f0178691cc25c5b0c20e618c498ce4682547308719c24c378b610e4b8958951847108d0ee1ec1bc671d40ce25c751fc19c378338ea1c46d)
x87_h4_3_18)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_20 : ClosedState 86 238 (0x6020000000000000000000, 0x800000000000000017d1860000000000000000) :=
(br 62
(k 8 21 0x490aa2f43983f02f16c3f8188390ea234cb03c8d61bc398530970d633a020510d21e42c81b02f1dc1c8269283b08d1620bc2b87f04911412c550670623a8e2162164348870f20ec4303487932c12d010db0723783b0870fe15c258e236819c750ae1ac36c3b85b47c9588d0310921e4731742c47481785d1e41d45b06e3088987f12e31c1d8ca0490ea3f8648491cc1d45b0711843692610e25c7a8730c210e3482f08a0c21d4118b61c4058938591e40dc3c8ce0f221c4b91a5380d4538750b2398538da40812c6d03919c3983488d1e463)
x87_h4_3_19)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_21 : ClosedState 86 238 (0x6020000000000000000000, 0x800000000000000017d1840000000000000000) :=
(br 65
(k 7 13 0x308588f10451842a91a1fc0923f81584319c308fa20408a4088d0711943e8e60b119a4092703f8d23e8931b41dc218bd0921cc318810da3a80bc4d0aa1941543294e0a743c6d0ba19e29c750750720fc1dc5d1fc3e8f204d1cc308308731be338168751e495)
x87_h4_3_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_22 : ClosedState 86 238 (0x6020000000000000000000, 0x800000000000000017d1800000000000000000) :=
(br 66
(k 7 16 0x3691f02199e868084cd1d216c338c20823583588d0da0ee25ccf45c25c1b8438591e4238368ce3a81d843a1e1243687507519c7f11f0410963f84a91f19c3688d04b0ce3a8ae1050b25b8e90710d2439130491fc2b82d8630fe338338bd1021fc750951b4930951d23343b8810961648f87f0da2340f22791f0fe3387529c1c41dd130f23e80e43499e3648f8248fe19e2dc3392623e1e43494e08e1fc3c8ea23483)
x87_h4_3_21)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_23 : ClosedState 86 238 (0x6000480000000000000000, 0x800000000000000017f0000000000000000000) :=
(br 83
(k 6 12 0x288712ec818b522c484458b60920e434872912344208fe16a0d43a8448aa09e1dce51e40b213c458a21b21fc7b06a4284592a18620c91)
(k 8 19 0x2a8410a2076268208511140ea9185b0d619c590570a212c6d83d85107f25c27a4a328dd0510d61642d8670ea1a4328a60d216410c970b61241449105115442c671162f88784909e22c328358a617c5d11509e2ec398912422520ec188ed12e4546b0c709e19c4b8b208a14c571c41442985f0ae1740a22c82b8a61ac3290a0571441445d07114c358312063986906509a1645510f0b217c5b1dc122165290821960d4770ed0ee4741549112e12c5f0531163888b92d1747907502a24638d251960f44b83f8721162f88d86712c2cc3c84317422c3c8e23e88f82f0b71fc1fcb907f0b29284b09a13c1e44b8e20b625c5f0970b21dc278ba448189192160dc1d85308a23e0925d845062398398aa13c0c42784519c830850348591e42a82090a9282d9ba17c418164dd03913c2f85d0963391e1ca124394418e608215c5b21221e3dc6387319c1443a87b0b21c48b11d10619c3988b15495))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_24 : ClosedState 86 238 (0x6000600000000000000000, 0x80000000000000001ff4080000000000000000) :=
(br 65
(k 5 12 0x2468d83524a0aa1842f8720fc2e8e30a616e0e41984f0ba3380cc6725a11c1783f09e3882a8e10e612c85)
(k 8 22 0x5c87d1261c4092134388ee2d84847116e0e44982790b48c1222787f1346706d83d17e388670b62880fc7101109a3b83e923102338a60672dc498aa0fe16c1f4618ee1ec1dc710ce2e82c4711020fe2e83b9b62445f0238671c43f8388a616c2c83892617c6106383f1c43c4488be164630918fe0dc48c6709a102498198ee05e3885f0f323614c3387120a278278710be2e8ca0a20ee48c2684f4a43285f01105e184531cc204209010e20ec2685303717c0e40e45d076144298711dc204d71e448c6d89304f05e24c338e221e084498762460e2498a20b611c178370ce1243c84f14c750310921e43882487914c2c83d85d1943e83e90f42c2f92e00b83b19c1789705108625c4f1c425c5304b1dc066178bf08618425c930430c2278ca10224c4d2141269481d8fa1f60b48f84d14c24c258ca0534941242c85124c770ba40431c4887f17c57))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_25 : ClosedState 86 238 (0x6000420000000000000000, 0x80000000000000001ff4380000000000000000) :=
(br 61
(k 5 8 0x3124407c1590a0dc1445c8391223384307112246c4789e25236461)
(k 8 22 0x1247f05e1f411c3707e09a1446b0349221245709e06b2cc2284f1542989688109e154228be0d209e2442b03b09e114490a63085a8248260c240831076114278ba0248c7494810610ec2684506213c6709101d0621146707d0a60ec228ae0ce3084f1c4144188710110ae2482e8311fc07224c3f8920c41a83d0be1142884d0ba338550810e219c4f1dc1a40d21747f0ae17c910330ba2446703f89a0442b89209a1245509e184630370be0372ec8a81b8451242e8fe0551341b8ce13c364408930723080c849122398ca04930c318690d649c0d83906e0fe18c3b8961140c4278650e6244348770922987086906e928628e10a64988c8388921a4612142c42f85d0821941c8318652142a82486510a0c42883919c48c1c88113c194278390d23091e1620e41143e8920690d69391906e14c850348fe214551190721c46c83e892308208510c21242987113c064114491cc75))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_26 : ClosedState 86 238 (0x6000420000000000000000, 0x80000000000000001ff4280000000000000000) :=
(br 68
(k 4 7 0x4509a38441c7307b15427861)
x87_h4_3_25)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_27 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001fff2e2708080000000000) :=
(br 48
(k 6 11 0x5b09a0922386501f8fe0dc2985d07f11c6b04707e1ac2985b23c1941a42a8650f2478478d62783584711e3185881b8921b60f42c91e1ac5f)
(k 8 19 0x6b06211207a0d41c83b0824783588a2583583b1344945d01f84706610c1d8d211412c218ba134490d907d1246504d07a0c44485107f1240348d8d608918a0ec7f11e348358938fe2d45d0478fe328b611e1963b8650188fe0ec228b51740821f5251ac5504786906e0823f83f1122d83592511e2c85b8770b21fc1f89a0860b63f83f12424a0cc188ee4a41d8359021644b1250961721a47f11e2521641d8331ac5505b06e1641983b03e8ee1fc3f0e712c1c8ba3c81123b8690d62d45b0f121e0d21748f0d60f47914c2240dc7908f0fe0ec590891b60ec690a20f22983f8430f22045d07f19411e628410a23585513c2d405d0f41b98a1645a8d50ca3f8248b11b6478478aa18207a3c82c8b61541044f1ac5f09090705f1747f07716c25a3f8922363c82985d13c63))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_28 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001fff2e2700080000000000) :=
(br 51
(k 6 12 0x18640c9186302285b1dc9183e8c6186328fe0330ec1fc5d23c0ec1dc7f11e07610c308a63c85b8551721f42e8d60fe3fc358b713403b1021dc7909a3f88f09e11e204611270a2204278611ac5f)
x87_h4_3_27)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_29 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001fff2e0700080000000000) :=
(br 61
(k 7 13 0x188390823f85885120a2d82a8390390d61645d1230d62885b85d1342fc288be072144408ca3387585f0ce3085c83702c96e2a9110820aa19c4d00d14c4941b83d02f0b6338be174790918310c63381b8671847d0cb17202a3187709e1742f8810b60ba204618d718489)
x87_h4_3_28)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_30 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001fff2e0600080000000000) :=
(br 56
(k 6 10 0x2421f41dcb505f03f1ac1788a8b51dc1e83b8c61f47905f05f08e0fc6b1842e43e85f0b60f20e4268631dc67)
x87_h4_3_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_31 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001fff2e0400080000000000) :=
(br 57
(k 7 16 0x9290f0890cc49c3b90f0fc1dc3707707e2481f0490bc14c3882da4a1244712507e0d22985d0811242f4178430d61147103f1442089e1021ac1e82f0ee0d6278be0bb1242785f18c1c4268810c21e4878198370f2928188610f23e8408710fa248588490c21c4268be3382087101a0c40c4610923283c43709a18c17c3588208417831a0e1f417c3d03b83a104928490771f43184d12c7f0710a61940fc2fa3a3c4484510fa19c7b)
x87_h4_3_30)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_32 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001fff2e0000080000000000) :=
(br 58
(k 7 13 0x9618c3580dc2385f0962d96a23242c1783703714c1ec278be18c7912503e0bc0dc8f1841f41f52316e0ec298478ca0c21a45f0e20a20e46b0f23381443485311c278670d60f218c6784f0d62f8e60b20e42c4490c20cc2c433a5613c1cc268821e47f)
x87_h4_3_31)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_33 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001ff72e0000080000000000) :=
(br 75
(k 7 20 0x2483f8d241445c808450b2134288771ac1fc5f0dd0b610c2f83f8b21ac5d02f8691fc6107f0ee17c3486107e14c2485d2363c83b82987f0d60ed2104636c7d02c8b617c710448773dc588359b6114730550d22247587d2321b6114258e61c475029851484828411ec1ac5b87d07d0c21ac3c8b217c388ce21a3745c8091b20761444d07d11e3386d8be1c4651070ce1ec5c9230751340fe248ba0b21d43f8be1c463)
x87_h4_3_32)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_34 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001ff62e0000080000000000) :=
(br 72
(k 7 15 0x4b8788970a29482d8470e60fe4b83f89608e25c7b03f1963081e42e8fe318671f40f64b83708e13c3186714c16a1f47b0790d24b84b8c606a49c7304f19c5f06c8971fc318670fa39c408ca196174198810bf07609e338be35818c970d603e25c5f09e19c71)
x87_h4_3_33)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_35 : ClosedState 86 238 (0x6000400000000000000000, 0x80000000000000001ff42e0000080000000000) :=
(br 73
(k 8 16 0x2fc2d88f04907f16c14c97053154488d212e0ec408588971fc3488917c2042042da363582d87291e11e2c847897102298228550d22f82d85f224358c20a61f425c5f06112e4486b18c1242f84f04921e17c17c248c63f80d4348fe25c2f8aa3b81f47f12e1ae2d86b8971847510906b0a617c2792216c14c550bb07f3dc6112e32814c3e92e07e17c9107d122308e22160dc7f82691e06e2c8530971222f8610d70a68b8488d6102244650d70c23a8308e23381b84084b8d62282284d0c65a8208511221a4d102d863224248811f41f44486318473)
x87_h4_3_34)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_36 : ClosedState 86 238 (0x6001200000000000000000, 0x80000000000000001ff0400000000000000000) :=
(br 67
(k 6 11 0xa2174338730b238c11c2e921067134134930aa3282c8950f6174398a612a096254670a612a3d85d17c12a1c8211c41fc2c84a86d17c57)
(k 8 22 0x16c1022d81b8ba13c4182d8a6254164551e42548388309a0ec3e83e8a2328254288f206a12c650fa2f817c7d0fe1946102e8530aa8e8158a21f41f45f05f1847b021a4e06e11c510ca2543c87b0f50ca1f45f18c0be39c2c8651fc1784d0f60512f42e90612a1f4258651846701f07e16c3387b0a218c07c5d09617c17c478c23689083b05e10c3080c21b5230825e8d920c2c85f0ca0b2394818d91064a8de0950fa2582785f08e2e82e8c20760e44a85d1bc254631c411c1784f0ce0ca2545f0d905e2546f0c23981c8368950fa2585e9030b23642544f03716c6f0df0be16c3782f86f0e41f4551441f47b90722617c5d04a8be354478c64482f8408e60be308630da07e3888e8fe0b41c46711d1ee1646f10302e17c268711aa1f4308ca4980b45d07d19c2c85f08318417c630f620a1441f45f0c62383185d0c219c950da0be1644a8831bc11c2f86f0c6398828590a617c9309319457))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_37 : ClosedState 86 238 (0x6001000000000000000000, 0x80000000000000001ffafc0100080000000000) :=
(br 55
(k 7 15 0x9611d2b2421fc12c3b0430f23182f0470961c81a4df07f4848589387f18c830610c60220bc1c8fa2c83481b9060fa10c3188e35c2a8be1062049187d19441c2a85d23e1842788385d18c104590810fa328d60c60be408791061ac95)
(k 8 15 0x921e43e816c134278da4a82782f07e43c2dc6b8da2c81b8fa1ac7b01a42686e1ecb703686931c1f88e0922790623a2561d8410371840e41944a98e24a2a84a86111c8311d0aa3d41d8950a2358928da0d60763d8fa2f89585b87d10c1782f8cd0660741541d87909e258510ba35817c6b0b108a2782f0863d81ac7b1340d230c2886520c0dc6584d1ec6119c1ac11c1f96e1061ec4a8b713c09a928b50b51ac7a8348470511347b17c0c21340882685e418ce318678610be0ca1341b81590617cb70490be2dc328184b70be3688e16e4642382b1f411c8c83712a318e623a1746a83b03708a49c48c228ce0ec590631fe0c61744b08a3e818ce70ce2dc409271040723e84524e2560ec638ce0c62a8be0ce3b4358412220ec4d04f0c61144083b0ce3646501d0ba0c42785a87d0ca3542485f05519c2e8c606a1cc4505d0fa2590606b106839270aa31c338651847f))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_38 : ClosedState 86 238 (0x6001000000000000000000, 0x80000000000000001ffafc0000080000000000) :=
(br 56
(k 7 14 0x2cc6d8470760fe16c2f8961e21f46383b1ec11c2f8950e41ec6d83b0d62781ec3ea520ec7c853114474278db1a411c3290712a13c6307f0d2184318ce09e0fe13c4b03f18c228268ce1b61141d8630a63487b20c10c6c86b05d12a1c9150c20c61845f0951ec6f)
x87_h4_3_37)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_39 : ClosedState 86 238 (0x6001000000000000000000, 0x80000000000000001ffaf80000080000000000) :=
(br 66
(k 7 14 0x2fc2783484b1fc1843486b1ec0b21ac7b1b41ec7d0310761b44a8358611ec1fc4b09e0961fc4520c07e13c831441fc368b712a13c2882284716e2548318c1a4758831a61b42882387f1f47304708a1cc4187d0fe16a1fc3887d3d41b86107b134254238c63383283290f4ac3587f18e40c1ac4186d48425471111246194630811246f)
x87_h4_3_38)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_40 : ClosedState 86 238 (0x6001000000000000000000, 0x80000000000000001ffa780000080000000000) :=
(br 71
(k 8 17 0x3b07f07f4ac8184f1a40961547f0551a4610830aa1fc838691ce3181fc4d0b639c6503f92b4a48083b09e0ba8584089509a3186119c0762545f069102318510c21747b12721634c1c824867184318d624e0fe1acd30a60e40a293853154858f20b51742c8238be1ce3286d84308e17463063106204670c23e83fc2c8531a4464670418963288e8691fe194610fa12a1ac328c616e0e42a87d1a619c318a2428268432421ac3181f4429d630c328c23681c84aa0607612c204590ca308db20219a2543585d18c6f)
x87_h4_3_39)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_41 : ClosedState 86 238 (0x6001000000000000000000, 0x80000000000000001ff2780000080000000000) :=
(br 75
(k 6 13 0x1070ca0764287b0950821943d82b1bc6d86d84b0ca3c86d86f0ca2cc258fa09a1843587d0de0d63d8358f2338288410f61f436c3186119c730df0730f61f46b0730460241e8c210a908da20e1bc318690da19c71)
x87_h4_3_40)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_42 : ClosedState 86 238 (0x6001000000000000000000, 0x80000000000000001ff2680000080000000000) :=
(br 68
(k 8 19 0x124174258611fc0922885d12a3582f42885b1146382386b0761744f0b20964a82d89237808e2283510a0b41c85d07a1c46f14c0de1fc470951a42544b17c14c2386907f12c11c428a23982883b06f0a20ec791d60824b83c8951cc6302591308e18c6f0b61ac6182546f12e2f82f8e63682c84711d1cc3e82384a97e1f5250951ae2f8f60ba1ac308690b20b2378631b60d22f82f87d16e1e48c8631b48f06f0710820b4248188d21ed2707b30c1243d0e62543c83c8731442543f8961b411c2584f0fe2545d0c716e1543f92517c12a465270a21e46390718c83)
x87_h4_3_41)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_43 : ClosedState 86 238 (0x6004200000000000000000, 0x80000000000000001ff1c00000000000000000) :=
(br 73
(k 6 13 0x1cc3086307719437c2a86721e0961845b08918c710491aa41c278ea23a3947b867214368590f10ba1c442cfd1aa3783b8650da1bc57)
(k 8 16 0x11d05612e2082c8ce05e0b24482c8651341e432867184510b9061104168370e63a83c92b07214c2886718c41c9287912c0971c4278631cc7083708912c2a8ba25610a3087b0c619c3a83187503e878da0ce0ee41c3d8a21622243d8ba1b42242e8398893f46306712c5f0510b21e40b2958720288672e5230721643c8c208210a838510ba1e21746d2240ee3086d0f23a8de03947c878770df0a63b43a8f20f64482984b0e618c2f0da1660ec2d88505910a224470ee3781a8630a6124368be0da2e8ae02a44c1c88909206119c328a20ae1947508917e19c2f8c612c144448611740ea8785d1b4064898511123790608616c2a85707221e1644d0590e242c2b85e0391c42c88a04610c398220771c42484d0aa37c338510b22f83a9030b237828859174164088bf1b487))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_44 : ClosedState 86 238 (0x6004000000000000000000, 0x80000000000000001ff1ea3400180000000000) :=
(br 45
(k 6 11 0x4b84b86d21e3b8948430d6408204770e62f83b897206318848df19c1745a83390a1cc9312b0ee1cc17c389262046f05f1a60cc89)
(k 8 18 0x11413c552d44282152d194770c709e2142a8d604923e43c7725c16e3b8550d62f82d46109e0bb1dc278690d64289718c12c3182f84f0ee4081744f06a17c9304712613c851cc12612c1985d88109a298ee02f0861843b902384498551cc48c18913092358124690ba45c3285525c24c3b84086133424d0f0510d224d2521412e12c3990a37c7e8c63383b84f07709317c278e60931cc3585f16a2a814c8102f1dc14c930491ac6703b926308318771e24b8e20cd07209a0dc410371441dd0f2140ac9702890a0e4208aa1621dc4086b1c44982f8691cc16214c85102338de0922fc8784b12617c12c498e213c12c650630d612c348930770a63390a12613c4b85f1cc3642687705f24c6f1b41cc1dc530961e2174308510da2789711f09e0dc1983d0ba124368d609225c0fd210aa0bc258c60e61ac3b84b17c0fc2586d24a1cc1cc5f1bc89))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_45 : ClosedState 86 238 (0x6004000000000000000000, 0x80000000000000001ff1ea3400080000000000) :=
(br 44
(k 5 7 0x358730931bc2f84986f0e617c6308523a384358ce0670da4285f0e243c97)
x87_h4_3_44)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_46 : ClosedState 86 238 (0x6004000000000000000000, 0x80000000000000001ff1e23400080000000000) :=
(br 67
(k 7 14 0x499be1742790f124668278378a214c2c87f8d21143590a06b0ca1dc378452143981c43790a10c358891441cc4115413c2985f0b21622143884b0be8383485f0ca1cc4106936c2892e08224c288590d208a1945b9fa0ee1943985f11c104288721264745516c24c268530930660bd290d613c58840c2988606c178930d6388ce0621042c83b8a21a42c42184d07211c5b81204435811c6f1be1547e9121e21262242ea1219c7106b42c6d)
x87_h4_3_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_47 : ClosedState 86 238 (0x6004000000000000000000, 0x80000000000000001ff1e23000080000000000) :=
(br 58
(k 6 9 0x930771b4359761bc398788310da2242892e0e611c24c6106108e4b9ee0a618421c3098e0a63687304f0ca184970cd1bc67)
x87_h4_3_46)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_48 : ClosedState 86 238 (0x6004000000000000000000, 0x80000000000000001ff1e21000080000000000) :=
(br 61
(k 6 12 0xc83d24e2d45b0e623a09a7890a0d62243b12e1093f42989708a16e25c6f10413425c630ea1ac6d03492b1026883587511417c358311021b86c8b11bc67)
x87_h4_3_47)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_49 : ClosedState 86 238 (0x6004000000000000000000, 0x80000000000000001ff1e21000000000000000) :=
(br 43
(k 8 19 0x8518e0e85d07a1b41cc6108912e1123883f4858711243283321cdf01c90e24c3a8398710c23ba1e0e61c43d8708310c21d85d8310c22886d06d0e621435926278448610891b42d8650d21c43a8850c61ec4b81d89e2186f86312e1ac3d84502286143c4483d1dc1844f02d07a43c9309a1b42e8aa1121d43587717c184498750ee2145ba3e10a30c218891b24a4214930e10d2184238551cc6f04912610a2986d0de096184710ea1ac21c590591ec67)
x87_h4_3_48)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_50 : ClosedState 86 238 (0x6004000000000000000000, 0x80000000000000001ff1e01000000000000000) :=
(br 65
(k 6 11 0x5d0890c25a8308491b41b44f0470aa398228b11761621bc308a208e4982486918c85093a2617631c690c206418443092086368348490aa3987084121467)
x87_h4_3_49)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_51 : ClosedState 86 238 (0x6004000000000000000000, 0x80000000000000001ff1e00000000000000000) :=
(br 60
(k 8 18 0x813c44285122221e4b8208f10ca3d87305f10a2dc3ba3a1ac25c358da03942c938531271cc3586d0510c60a22f8390ea1b47b12e2b83a8699271cc358770920c24b82987718c670390ee1cc1cc550bf06e184630da19c358b60a612e6987303718c25c258aa2c8208f103b1ec144728752fc2fc40875474086668590961cc570890ea368671bc15c364bd0962021dc5105a12e1bc3d8570da1c8ed1c42dc0822aa4e42c484938c6216358278770c60e51903709e1ec750288752e45d8c71861cc8904306a0a24286718483)
x87_h4_3_50)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_52 : ClosedState 86 238 (0x6800100000000000000000, 0x800000000000000017f54a0000000000000000) :=
(br 73
(k 6 11 0x9399e17c2685d23e12417c2783d0e20fc6d10b09a184428711bc214728d923c17c4283a86d0d21c41b05604c0b8348e61445b)
(k 8 20 0x9e398610248e622c570961a412c348b622a1841247311613c630850fa0b2214470ee0dc2142d88b15c178f602aa26115270920f22ec3087316c5f010c7d06a3c8850850f42144f09209217c1c8b605e0ac611bc0d23e88507e0d42287b0f208a2146f07a1347f01b8c222c1e84f1744145a8c906f1142983d0f216c458458ae0de22c5d04f18c13c3f8e611647c5f1b410a2fc770f617c3181cc3d86347c8b0851bc3f8318731b42e8e20be0be4586109e1243f83b0470be494299110e20f4378da0fe2e9020810f618c7f0248fa114268b623e13c2b87f1e43083785b0c215c8519e0fa2a85d0790ae18c348db09e1741d8471b48f07d07d45449c278851ae4588a8da0da1f4730370961a41ec7d0be0fa3787316c7511f0fe03c1d8cf1b615c0fe348450ae1e4198fa11618c3a8690ae368258d717497))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_53 : ClosedState 86 238 (0x6800100000000000000000, 0x800000000000000017f5420000000000000000) :=
(br 67
(k 5 10 0x1b84f05523c3783d1b447c790728491bc178e60aa0e42787316c1f41e84d0aa1740ac3d87149c7f)
x87_h4_3_52)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_54 : ClosedState 86 238 (0x6000100000000000000000, 0x80000000000000001fff4a0000000000000000) :=
(br 71
(k 8 18 0x1f43b8750332d46c80f4590921342b85d04917c6c8fe0410961f4348ae0961f46f0a214c2c82c87f1348508b25a24e12c238fa3d4348248be2d86b8510761d40ec851b62782685d07a35c2f8aa10a49c22c428a20f41442e89a17c610b90428a60e42384f0863a83f1010821f46f0ae09216c3081f89e408898ba1ae1745f1b412c9283b0a21342f8c61720c42483b85a1841c9010da1be0f44b0590d616c308a21863a81e8f607f2e46187d0c22e830c25a464643e8de0762a8368511862681443e91636c3086d17c79)
(k 8 20 0x154298e21641c4610ba0b23187b0bf1b407c7d1011021744284085d0f218cb708131c2685f8e21f81f45b0da1341c43d8aa0f23083884d174318fe1010c61343888e0aa164318811fc2f0b70e70fa3f83f09a1b82d816c7b0b2114bf0da12c3f83e8551747707b23e0b61842690218c1dc510ba2784086d0ba18c3e82e87907a154e70b61ea1f83f89a2f81c48504b0f2144b908535c1dc6b87a0320dc25885082268204630c2164730c30e61fc2c8208c216c318da1051342d86b8ee2f85d1bc1043e8259be1ee3f8db07623614c1f8851b41fc4d06d0e6092268288f62146f07f1be1543687d17c1b43f85f0fa2e8ae0bf0962783708511c18c228de15c2c83785320e3682786d06e1bc8107706e15c7d07706e15c3784f17475))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_55 : ClosedState 86 238 (0x6000100000000000000000, 0x80000000000000001ff74a0000000000000000) :=
(br 75
(k 8 21 0x758610ba0fe1ac429c61d61842ea4a11e1dc44c6f0961ac2e8758ae3e83307a07e12c1bc590ba16c358771446b83b86b0591743f8920fe47c114c71b613c2c8348450aa3b81e8551745f0288de23e23c610b60b215c5f05b0ee1bc5d22c4942c86f0ba3180b45c85f15c2a86309613412c5d1e407a3151f02f0f247c258fa0fe164228be33c2a8e61160fa1bc2597a1fc1fc4504b09a0fc478690b69086b05f11e2b8828c601215c2c86f1741dc6b91f1e46d0679ae05544c7d0f30da4643184317c0d43687d042124731d40ee6785d0da1d471)
x87_h4_3_54)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_56 : ClosedState 86 238 (0x6000100000000000000000, 0x80000000000000001ff54a0000000000000000) :=
(br 73
(k 8 21 0xbf19e23c13c4b8551ac1ac6b8eb0a2318348ba17c1a42e8630690b22f8b605f18c8b01b8630b610c2c91e2fc6f83f09e25c7584584f23e1645f1b41743485909e11e17c2785d20a368214f70b21f46d9050be358c21ae144898410fa1ae2f9090b23781f49707d22c2fc4786f1b4174611dc37c35c458ae11c1b8428470bc1544b8ee2561442a87e05510a5f8df13c444278771b4678458510d232c6f12b02132c8883f08b0aa288be1ac1ac348c216c7307590a16a1bc6d0b609e0bc2f8370de3986b92e0de2148b1d41ac2986f1170ee3985b0c207e1dc3791625c268750d90c22e85511f1b47103d0d722e0c41644903d13c3a8e622e39c278d711e368125270ea2d86b84518481)
x87_h4_3_55)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_57 : ClosedState 86 238 (0x6000100000000000000000, 0x80000000000000001ff5420000000000000000) :=
(br 67
(k 7 15 0xc504909a12c278560e4388268510d21642783a8de398268bd18e1a4144248570e26f83a9250921c42f8da0ae17c248370860f47d03d0921f45d25c06e278390ba4784541685924c4b84b8be1cc550c50df0561cc1c92625c25c2f8aa30c5b06d1be076144d90fa0da1543892e3c81683d0961647b8450431747f03d0aa1747b)
x87_h4_3_56)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_58 : ClosedState 86 238 (0x6000200000000000000000, 0x80000000000000001ff5560100000000000000) :=
(br 64
(k 7 18 0x19c8f01cd1f14c2384b08f1447d2f40761847d0a623e1784108e2d8104378610b64789a1ee1345906d39c7a810c1aa4e47c3e86d1051ce3d44389a2f80e42183b39c2e43a83e85f0da308478962d81d89a32849c8b87523c16c7d09a23639c7a8be18a1fc3a84d1946303f08e17c1fc1e86d0c29486709a1643f46524c1241248f1264a43c84d08f164278478f623623c6f8be09a24c2d87f1945d)
(k 8 18 0x1fc18c5905123c2082385d14c23c2c8c20ae10c228930db0ae24c590620aa2882182d05924c108a60a23284149c0c4208611250621052d03d0512e40b8310920ce30c1b8870e4770430611fc19c2485944c3f02c8490c25c82b87f0928983f8310921847716c4ac3b11712c0a21642d84944c1d8ba0c72f4104248b60923ba0223e21c1242ca264044045b0960921645d17c3dc6f8bf1230c217c20a3e4ac938db05918c8b8328430b217d2924c7d07f0770821243241c84b14c2c42891e2a82f84b02a0b42c87711e0e40e45113423c9187a09a16445c3f90b49c5d02d11349c6502ba360a22c8650a617c0a29191e0c40d43f85f2561645d1b409a1841183505912c3791e2461345305e0ec208651d40c2478770da0ca9192e0ee00c21c23c5112e8992520211315c5b0c612c1dc1f89386116c5d1f479))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_59 : ClosedState 86 238 (0x6000200000000000000000, 0x80000000000000001ff5560000000000000000) :=
(br 56
(k 7 16 0x5a85a9021e419d070b521c1025d91f03f0823f84349c1be1ec810c40960da1fc8703e4088e25208c1d84708714c0b221c8117c5d02e9761142c86d0432040882183f09a3c82f0d50a2498e60378471341f85b126958c20724642482d0b61fc124958f23b81052706214c37c470c20fe3b86c8390b22e8ea03f08e21c2f8bf2f41742586116c1548e8c50ea354931f40f210d0f0fa1b497)
x87_h4_3_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_60 : ClosedState 86 238 (0x6000200000000000000000, 0x80000000000000001ff5520000000000000000) :=
(br 66
(k 8 19 0xb909614412c6d23a1861e43184b0da3082586f08741c0968b86f0ec3d81846f0b611c318434742880d84d0c225c6d19448c8b84f0511543080e4810c21e4648ca09a1b46323c07623c750f618c308650a208212c388da2984791b24e144590088450ea8e9070a21641e84d05b0a21841b8590ca08c258711b47704b0c20e23b86f02f0a20e41c4611943242588114c2c81c8610a21042c86523c23c8289a338408530ca1343a85904b1022186d0511bc7302c8f60cc1f8450a20e4258438e210c1c46104b0ce23c3c8c63e830829a2e0da0e4308750f212c8f0b22463b42388f1940b21e428a262e4771231da268478410771942384d0e6378ae0da1d42e4208531f212c308e210e474398331943e8328ae16493)
x87_h4_3_59)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_61 : ClosedState 86 238 (0x6000200000000000000000, 0x800000000000000017f5520000000000000000) :=
(br 83
(k 8 19 0x21c08611c510660e42e8570c621d1f1230b21748d8610e24ac9305909238c5b07f0ec7d0350e60760fc168f607a1b41a88f8e7154510660e437c1e8590ca09a1543e84917c3082f8da2b8958c62560e41e8ba3c81884906486a0dd2b10f1441c82d82889a104328e70b23c8ea07907e8f8e708a3d437c398ea1342fc249260b22e81f8da1260ec7d07b1ea3f45f2044ac918110621842c8390230e62881c8510fa07e3690e0f21c4df11f0a243c1c83715c48c7511d0a21cc328328ae498308750ca25814c2584f194338610b20e63884d0da4090a05b0ca0d4791020351e4408408fe1ec5d0c21ea1f4738631d41941a8e50ba184238da0c21d43c8652148f)
x87_h4_3_60)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_62 : ClosedState 86 238 (0x6002000000000000000000, 0x80000000000000001ff5740100000000000000) :=
(br 54
(k 6 11 0xc2124218690b20b21a48f869a560a2125170760621cc6311f22e0e4958f51dc47c4b88f0f71dc611f40ca4a48a8b10ea9388b8510a611e278754441f41a8750ca3087304f17481)
(k 8 18 0x2484b8731443482d8970e61a45905a81908e1141c8411fc1041e85111b1541b92e0550320f47f05506e0f49716417c155270c4256348310a20e40ea3f897164430e524e2481a52b0490d22f86b0ea06949c758c62d88d863256104188958b2398fa0470861045f07a0821d4478ba12437c4b03d0922682482d06a174268c62121245905d23a0d436c958871141242c8d21343a8e60351dc1e89383d23e0d22e88723c42c5a8ea1041d41a84514c0dc298b21fa1246b19c1143e82ea5609e3a86f89623a3983911f13423c1c83718c5b05d08a419020d71742691f05d0d43940f47711d1541dc971f40be858590a610f114339021f4348ea3082cc208491fc2185b0c24ac0ac2182183119c0f45b07f184810938ce1022d83f88f1847512e12b0ee3e8691cc65))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_63 : ClosedState 86 238 (0x6002000000000000000000, 0x80000000000000001ff5700100000000000000) :=
(br 66
(k 7 19 0x7f837a2e0ec20813c3385b3e41543185b474208d606622e18d1d1f42c4728f90620fa0ec958611142782887d18c369061020da1ac419f20cc4d0e11da0823e4248754745908104b98a8b8b508e23a1a4630413b45306307d0e41886d0821442c84d0c21a4570218730763f8870491bc1782986f0fa2388f0530de11e36a2e08f1a41989e15c1b44089a23a3082986f0fa1cc6312e1621bc308ce0c60de3f84f0ce10c2986120c65)
x87_h4_3_62)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_64 : ClosedState 86 238 (0x6002000000000000000000, 0x800000000000000017f5700100000000000000) :=
(br 83
(k 6 10 0x5a8870aa16c4b87303a8e61924b86907516c23c611f4092398df0b5184810390d218434c810ea25c6d0372360c49185104d1640ac118c21a446c758d320485)
x87_h4_3_63)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_65 : ClosedState 86 238 (0x6002000000000000000000, 0x800000000000000017f5700000000000000000) :=
(br 56
(k 7 17 0x8484b8fe2286f91f22e4081fc339f208e1fd1d0ca428428770da494530de17a36c408970da1b6124318e63e84b86d0fe1bc8f8b20db1f42986f16c1c2398328fe0de2d86d0aa2e8758810670ee369060eb0023c42b8530ca428730fa0f43b8c208512c4b9110ba1dc102228e10ee398408df2063f90e10a0de2d86112e0c21bc671d40fa3985b0c20ce1dc6d12e4aca7)
x87_h4_3_64)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_66 : ClosedState 86 238 (0x6008000000000000000000, 0x800000000000000017f7700000000000000000) :=
(br 56
(k 6 13 0xb21d42e82c8fa1e40ea3f87b0e61a413c1887321c2c83a8fa1e4c70b30e61e46307d0fe214638da2560ac3c88508a1643686a86d05a1cc3486729c77)
(k 8 16 0x238610a21dc3487f0e608232c7b04705618c44c2e91e1fc3487306b1ec1dc6549c12c328630d20ca2b87504307618c298770d22e82e86f0ea18c670f61b41941946d21e918f202b845125230820c408a15d2311347c9488f1441742587518431c748770ea44c6d8d20d2194368c70690c2918f21c644c1c8750763d831c1d8fe4847682a87f0e649c75075184591f42c41f40ea2a0ce23c2689e0961a42887d4a4454948ca0921fc770f12060ec338510ae2c8478390ae2429286f18c1043487911e1bc3b8591d4124188410a21643081984f1a40c4848ce3690a0d61640621b4248691ac14c592141ce14c34a2648c6a90b1f40b43e8750be1746501e86d0ba9182e8ca0ca1fc7d1e48703d02e48c1441891b1821042c81dc5f092348738411e4308fa0921841c83e8b208e154691d218c1f4730f23a83a83a97a05e1942d8791dc36859214a7))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_67 : ClosedState 86 238 (0x6000800000000000000000, 0x80000000000000001fff7c0040000000000000) :=
(br 60
(k 8 20 0x9212c288530ce1023083d8430760760c50b05e0dc19c610a62e81fc33a3214c3089a0fe1e83083715419c33430a563282684b0ba216788510750962046749c2d47b8098ba102308de03a1342cc2791f1a29182790d1a22f52704d0510ea938622b88685106e12c1244d02a0d43782d21e0f41341d8aa102328ee24e1540e43287b06213c5306905a3080fc1da562f43da3241812c3296e0ce3f85516447c1442581b8ae16a12c670de8b87aa4e2dc49c2ca4a0d42f43b8590762a8748ed20220c2f8311947d)
(k 8 14 0x1242683d24e0d22281152b0721345b12701b8ee16c348ba0b4228ce05949c28810421a5617a0c42f84d0ba4089589205949c551fc3646e89586947c2044307223249c2989e102378ce3a82f84b03d06210c590ba1a42361452b1b62d8598770720be2c8aa0fe248848b50812322d42086947c204430b21bc671f40d23a8208690923e8348491022f8304771ce134670d70350961dc1b8fa2d8551941fc0f62e85109a0f52d0830be00a044298410be20d271020c4348ea0d21641883f0b606a1545aa223e82d87519461))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_68 : ClosedState 86 238 (0x6000800000000000000000, 0x80000000000000001fff740040000000000000) :=
(br 67
(k 6 13 0x32832a1e37c15c2e85306a1343283284d1dd2703b0621643b8fa0f41b63e8248ba194348b604086945cc507203a0c4228591021d47d1c233809e3c83108a938592561a455)
x87_h4_3_67)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_69 : ClosedState 86 238 (0x6000800000000000000000, 0x80000000000000001fff740000000000000000) :=
(br 54
(k 7 17 0x8b87f16e1d43d8550430f606f1d42b83f0421442e8f2938708350391a41883f0ca0822683720449c848431021942046f21c0821541bc7549c5906b04d2045b0750750f65e83a8de0e427865086418408590ca3083a8eb0653847182184f3e45f07f12115c218238c61847d)
x87_h4_3_68)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_70 : ClosedState 86 238 (0x6000800000000000000000, 0x80000000000000001fff700000000000000000) :=
(br 66
(k 8 23 0x9613c690770d22b841035082288348551ba29820902031092204b907f0ec258c60c6144208810662688c8370aa066474228570a6144770d909e0ec69069096318b20bf33c738b624e30c7f84d1ba16c288c20690c20f4229021440a8410571641c80ccff05a0f44b1920a2165130b10721842089a3388388397e20e8b8410b915c0e42a9090ae338d60371022ec2b8d218a358550c31642d87085519c870490a204208a919020542043905322e39d131170c248c3389a1860dc208871646d06916e12c3b8570d61543081e8490aa18492a4639c1d44085b0ae1844d0b23c81d4670ae0968b81d8771861ac229fe1660a22580d83908615c3a876298411170ae268de0d206d0ee1b8b50a60261dc6f44c144349ba20e092368610f219c184408a2268ca1290743b83108a1641dc6d07618c308fa0308fe3ac3491b03919c6311f3dc0ac2186111418c1c83088a14415c1e8962787583906944c184651b483)
x87_h4_3_69)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_71 : ClosedState 86 238 (0x6000800000000000000000, 0x800000000000000017ff700000000000000000) :=
(br 83
(k 6 11 0x3e80ec8109a06e3a8fe154308308b617a03f2f5230574ac6d88886109a4087d0b70a221c3e855164790238fa22e18c8108106a3a8611b41440c4bd0670561448106f0ae114288691230a2124348ea1846d03b16485)
x87_h4_3_70)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3_72 : ClosedState 86 238 (0x6000000000000000000000, 0x800000000000000017ff700000000000000000) :=
(br 71
x87_h4_3_71
(k 8 17 0x24e07a124474288e606e0f4124348e63690207620c1021fd270e63a8350aa1941e8418730ae6f84185f06a1042c82b8391943f4811b41ec134c52161d41c8550fe2e8f208a0561dc1b8431c63683a8591da1dc5b0650a21248303922245c2e8f21547d12b0ee40c4ac3a8770aa8d8368310b21dc8b8f23885e88109a1140dc399172060a21a4d90430561cc4f1b40f2408bd0aa3a81542ba1e0f48f83508a0ac3d84d0490a21c46d0fa3b847c19a061d4268b209a1dc3982c87d1e45b1170a21f4368451bc85))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_3 : ClosedState 86 238 (0x6000000000000000000000, 0x80000000000000001780000000000000000000) :=
(br 78
(br 83
x87_h4_3_0
(br 68
x87_h4_3_1
(br 67
(k 8 22 0x1261bc3a85d0da1a4204730288450da8e90303f42c42c9504a8e60c4248a621640c299260a20fcc31ac0960c4750ba2143684b8510da3482e85108e4091b26c26c2e8238731bc26c2e88a42c1cc498a62c8258730b24584a8e10390a28883a86b0da1643486207540c2c86911c13c4d8231745f0690a245c8e8350350b64d8c123608e3682e89308e2f8ca03b0be1b4498922363488108b126136228b20693cc2488114c3a42c8e63b8454278590da4d9171ee0ca164298ba06f17c368350a63b8731e40a64a89284d16e44c9b0410a23586888b1744443c88b0ca0d45f0ee3d83943ba2610c298c308b0ee1c86190209b24c198430a630c188b21d61dc728d204924c618be0ee3c8fa16a1bc408409361f43642a9e60826182549b1da1dc158550ba11c490930e41cc8885d07319c6287b1363c90619a12c2987304524e154239060931246b0590950b21a4ff0962f88288319491)
(br 66
(k 8 21 0x11cc508212c11c7d0c323a1ca228de06f474258f90810f212c5308a24a1847d1dc1dc1f86b06f46c328b607d1dc3283b92a0bc2546f05113c7b0708451dc3d89507e16613c4a8511940ec388fa08e1f46b19c1443b9170610de3383d8fa4b825c5305316c3386f1170e2358348e51f412c6524c0fa238350810e21887087d1dc8b01f96e032338288950ce2783488b0a21f46f0c612a19c790631dc7304586f1c41bc6b0ee3a8458930d634c4b8b708b1dc25c398531a40f2288691263e8b21ca16e4a84a8d622c3ac3c8730963b8ae04b1ac3887508e1343fc4b84707a2c8771170ae24c3e8e608e15c3b8631261bc651fc0ae6185518a1bc6683386f4641dc730471f410c8d8730823f82391641813d0523a1fc1f47086308a3b84088e0c230c678f30761c47511f0ee1144a87319c1dc288ca08e1dc3a8711262b82285120c9b)
(br 65
(k 8 21 0x9e4741f80d4911fe33411c7d1bc08e6586f03918c2281f8a23644c89319c1bc318378671f42cc278931c41f42384f1d4368fe075064748f30de264244388991fc730730621621f4470b51bc3547f10508e3a8be0931c43987d0c21d4570bf0570ce2f8990ea24c6503f9ee11c2f86f1170de194670d10e63942788b15c5d07588117c414990991cc770fd0510c22a8470c60e413d1925445417c3ba221621dc9905f0e61dc4c8ce19447c3a87712a1681c82b0fe15c4303e9fa19c3b89222e1d4328ba22e1743b8651c47909119a1d42b87d0470de17c7598e1dc7b06f18e19c11c638be08e0dc7f0ae19e3b82886d1949b)
(br 77
(k 8 20 0x2dc6385d09518c358628be1bc0ce2f82182f1747900fc1b902244b712a1223785f09519c33c288671223c8e604b2044a8730ce3682e8f320a4b84084080d12a208f10be1bc638348791022444a8510ac1a48586512a3386d1ec0be0bc2786f2224889705112a1b47b06512a1bc93102388498810c70fc3784d0ca43c174328810da8b87f8ce0dc678fe09718c3384a8d61023981cc951022f82c89524c0be19c951263284a881126378838791fc1fc338971c43444a8ba0da174288f63a8408d507f3c41fd0707b0c6254398ce1ae34c3f83719e4986b0970e61646d1dc1bc2386905e05a0bc930690b624c1986b1d444c259250de0bc678811261b4358ee3e81847b01a1263e83d8e20f61f47503d8710743586d0fa3b82e8711263f83489324457)
x87_h4_3_9))))))
(br 76
(br 69
(k 8 21 0x8f1e44086f0fe2688186a0f41842c8178971c41bc8f15445c9692707e1344b8df1743284785d06743c4b8da0d91120bc2385313415c310463a8328710630be1cc3286d40d0704d0671d41ec3a91e16e19d0f17e1bc9502b84712c1b83c86d40c6c90f0821541fc818d917c254c316c0de448550b221e254710c2194254878ce1fc3a85d0e61b49302686e08c1688786f2541788786d24c2b88787312e2e82686d20e43c7f1dc4ac2886520c21e1cc3892640c368d92441061889107e40c15c178591dc40c418771342d84b85917c174268831fc8d)
(br 83
(k 8 22 0x7f83189722219c7d02aa22364819170ba06731c818711b47f0308760fa1882f89718c3286d1e41e4338ea0c6184194818ce1e42c8338ff1b47b10b0f216c2c84506b20a2443109e18c8d0450ba1544690612225213cd92062060ac6d02b06c8f017c4d85119c888cb09e14c2b86b0c623c790de06e19c2d8f611e1e46d0690ea12c3785d0da3992a08d0fa19413c9509516c790830fa398838951b41b48d8fe1a61e44692e3b86883e87525c2546d0338ee06c2c86d12a3992612232c498772041bc3687f11e0de1cc3fa1246c89)
x87_h4_3_16))
(br 77
(br 71
(k 8 18 0x124770964b86910e12e0763f8430aa3e88b9021022d44b87d184086154970390623f84b8c23a804c2187f12e184750fa3389383a9023684087f10f0b61842786707a468e702105a1452707f0c210c5d05909e2a8650da10206e19c7f12e234368ea086344368fa3c84090306941419c750930ee3b5130430d61d479214102318510a61541f45710a0ae3483488110a3081a42e8f61544b88117c41c28885102358288691023c81fce7102214650610d638c428ce0d61743c8811b42d42385d1bc91)
(br 72
(k 8 22 0xba1841e4348c612e2d846846a4a0cc204630b62784a8790cf1ec4b8be1941ec6710711a3546b04f0ca498184670b61ec3582986b13c1ac308be06511a3392625c7105b9270ce35c430a60440d82f0d633c0f4339260ce308e60be1e44b84a8f609e25c710e63681ec388c221e1c84087112a358931bc41c1788788a17c25c5d0690ba2046512720e19c3789747c1344b85d0ca398fe18e04931c4f06e06e2f84a8de18e3382a86d41c3547f0c70fe3290608e1ac12c7f0971bc1ac3186119c24c2c87919419c3f9060b23d8fa0971ca6c8cf03196e4983587d1fc3383686312a4190a0de0fa1bc4b0e20b41f4f902d12e2d83086b17412c169260b211c7f0530da1fc0d8610de348428931940841146309a418ae21e25c3586703b1f4164278e60fa3686f0db09a3887f08d06a2f8468c206e13c3f86d2043348508d0170721a49310a418338710f21bc40873254a7)
x87_h4_3_22))
(br 70
(br 67
x87_h4_3_23
(br 83
(k 8 20 0x12c3485f0ce1544a82d88f2ec6388181e8b6155210b545417c478920510be3385513c0dc24a124551860dc2f8ee01a3581783f0c617c7d12108616c318d20d230c078370fa3388c86923c790792061c43e88f0d60ce0dc2d9151ec498c20be1242c8690f623c3a8710fa196174388f211e1243a85f2249701886119c1ad1120e0861f4490791ba0d48f11d0824085a87517c0dc218b90820c41e4551ec16c3085f0d2134891210ea4b85c8c31747f03897212c12d231ae41425c7a90917c24c228710b63e83e9024583a82a84b06e338510511dc10c289161722d87f0d71863d85c92e1864841b8ca1b2308879230d21c4930b912e3642047923c8503487d0aa338618c2062124348611fc1f49185522c154618692148308105b0fa3386b0be1023184b8f20f23886384f2061943187d1fc0e4408670e24586c86920c91)
(br 74
(k 8 22 0x1ac5a8c70248ee1643a8650c60ea2f8358631c4970288ee1c4328610971d42f84b8c61ac498b60970b63b86b15436c3b8f112e0762983b8be4743186b1e40568c82f8ba16a3884512705e0dc2e83f1a63083a85f12e298e60331dc298431020a63986109a1d425c790d616a17c3592609a2043087523c2c43087309a2e8358b60e625c650c63382091d0e61021e42c86b19c7b06b11e07b1e45d88f49c2285309319c17c731c204349c858630e6384970530e635c498e10ce23c6115c4546c8f109213c31c3087319c830bf0f60d4298490ba07e25c710be1c220c2c8ce13c8b)
(br 69
x87_h4_3_24
(br 65
x87_h4_3_26
(br 66
(k 8 16 0xfe13c1444b8534a418c710628712fc0d43d91d12e8b907117096054671ac0dc2987b0530c29083d86709e268630b61c46511904619e064b90ff0dc08a16c7f1d60ce2782f07e1444b03509a14c55037092328ee18611c1781b0550e216c178ee0ea358d304d0e21ac450810ee124531250e212c651cc1c43f8488d60e2328708711dc5702685118a3c4811271723e41347c88a0dd2503b1c20a819c4f23a0ec19c510666e91e1c21a41a41b86316449c1b8910aa1a4398d60d63087b8e512e2445304516e122308e21da14c6509115c93)
(br 43
(k 8 25 0x2d43984f0790490f21a47306b1540e6068f603a0dc3c8fe0624b9960431e4144348b6104248450b21c21144f0530f61d49707d08a124448411fc2f42987b08a13c734941e41e40a8fe13c1145b0790fa4b87604549c628530820e6168e101b06e2a8928cb0b2348471340f43c84904514c4789740412e3e83708a14c3909287f11e938188590fe1b83f8731142980d4448ee0ec228591f44b12707a13c478348e60721ec970770fa2244b8922e83e83e8630621147312721e2d82287b0d2278971c424e3c47f12e112144388791cc2a8348590dc18c2c8922f80dc319120f629825ccb1644785d1010b22f81f47b09e25c711841c41c4188490a21a4730490d20e42c8fe0e62780e63b83b0c63e84515425c1acb91ae2d8388970d21cc6124c0e618d2311e07d2dc258e20c613c930ba3385a8948fa06c2291d06e0fa298398931849107f12e1261c4670391843643486b24465)
x87_h4_3_35)))))))
(br 72
(br 83
(k 8 20 0x9225c8785d1121a618c730890e62f815432a0e4747f07919c1ac288730ce1fc8502a86541c1e8f712a43c428de0851b62c83592b18c0dc318391147d06712e1ac1bc3189509e3984487d17c6d04d03b1fc358330de0a219c6304f07618c268be1848106723a1f43543182b1b4710450c6144184448d21749588123c0e23986502687131c8684f214409060e619c6886910a2043686f0e21b61bc319120e6134428711940e48592b112134389064989582d0790e42fc3387d1441f4811064582c88903936c8586d92b16213c448da484408d112a0e643c2d87907917c3886d22c87)
(br 69
x87_h4_3_36
(br 73
(k 8 20 0x3503d10e13c5d0aa12412949c4d10a0d4691291064746103709e1060dc348be11c2045318c10e918690350511341b8550c2418408350aa2988519c11c11c8310a34c2a8418c212e319090b51be438d60df3f4298871061662a8ca16236c1d90104712e3285b89718436c1d8be0c235820c7f08e17c631f40dc0dc81037214298610470720bc2585b0c20dc4b85f1f4438b211d1f42688e8be1a6358651cc0c44ac4284d10e2a83906e0ca1fc428c21be494530e60c61847d15c4a41a84d0b22143e80d85d184398188731940c2858650fa418da24221c6d83685940c474328c212e318de0fa0fa8e8610ca14c3487c85d40c6d83b08512e1ac2e86918c710df02f88a0ec2c86d4241b42e83e8c21cd2506d0c21ac2f86f42c1bc1f4570c21ac348850da6981b4df0c21ac2f8aa1621746302f87312e0bc24863114308530de3885a9250da1ac3187120c89)
(br 67
(k 8 18 0x25606c8182f25442c228370de0742a8b22461bc7f0590da0f42e89511d14c2144a8de49c2a8d60d60d69384506b14c7e89a0db49c5b88ea321142986f1c43f43584a8b311c11c2551908a2682b0aa1c4859060690da19d29039134358259b20ac254379031548f08303d3f48585d0da254106658b5216174551270962542a85d114114710a61b21c42c83b12a378be04d08a3889506e154254278db3f45702b84d11c1582e88123a4a4398fe0d223c4a8ed15439c711940f43885905a2543c8bf06f0b66f89282b10b1148c8711863686f87f1341fc5503896e42c5d03685d11c8482b0721548f09517c89)
(br 43
(k 8 18 0x20c3387b06909a2245307937c12cd30890e61ec4783483b0ce1ecb74240dc3d8fd0ac0960ec728348da2542c9124ac6d81d8950821643283d8be20c478c23782e44a88314c4786f07623811cf11061442547907b06e0fa3c9a61c89292312a1ac3d8278de13412a238651121b45f07b0d62546705f0f20f2928b520c5505b83906e4186b0690ca2f81e48319c3980a8db0be4789518c49c2290d1a60da134318951ac0f23184920c19c1f85b10a3083586d07318c1d8671f40b4418951ec10a2785912a378e209611c36c268711a41f43687117c11c3187107a398348950e23c84792919497020cd506e2144522a21e2143b0120c40851f44b8e230c0d86f06e2c87883b13c09a224429061941b86918c7f)
x87_h4_3_42)))))
(br 74
(br 83
(k 8 21 0x6133c278811be43c0c4308492063642e8630510b23d839902339091120721441ec358671021cc2d18605f2fc690671940543283505a8e8f20e60f23b86b0f61d23390a22a3348785b1bc05f1ac730511124292606312617c39879364648890de3683988a83906325c791d43240a22a8f237482837096256398248610b22243c87b17c1242c8890a22e808cbf1b48b03a92e22c22c550da1e4908588810f28684b0931844ac3c8932148f03886d2061242c91622487)
(br 71
(k 8 19 0xa21d41942f916106096328348490863186b21418c359020d618c930e112e22c20c650d61d424c228510d2428258410ea2046319c1a4418b71a649c144771162a82686b16a0160fc11c418670a2258652144b87507722c61031893214218318ca368334850d925c0e43091607518440a1e1621a44b8aa23a1a46704d0721943a8da37817d0b0490ca1dc2685f0968c8268390ea2982889721619c6f05f2161bc8b10b23234c610830969388e8aa3c8328848812dc2385f0790a22a8691030821843488118c5b0e90850de22c338973841166c88e0e41ac3c83b0da2a8668971b2318b221e42c338e104f0ca164610231b44280b4258560748b22e0e40b29385b11c0f43287924e0ac2382325c4ac459171540da1d48b0c2318ae1130b22042b1ec06e3486f0861643586502696e2d8938aa0aa3388990b1b487)
(br 69
x87_h4_3_43
x87_h4_3_51)))
(br 68
(br 65
(k 7 16 0x7114c5f8550c206e3181cc2586337c570308632fc4f0570c61842883d09a3788b85517c0de2784d0c217c154268c63f83786107909611c378c614c2a8750be368144e11862e81be438f510a368258c24982143087947c248829011ea36c6d1270e61bc2683d0f23f83c8ba33ca70f718e0dc7b)
(br 83
x87_h4_3_53
x87_h4_3_57))
(br 69
(br 65
(k 8 17 0x9213439c8b8be09a3181883910214c318551d40aa5e8fa0571d42a8a207a13423c3f8430fa248410621441fc391b417607c299023cc3e8390a22e82687718409a4087d1b21dc6508b86123c9284780d1343285c8732dc2041fd1b0861a8168430ca2487d07e2460be958a607d11e8f83909e1945d1e41241983907e1444781e41fa3e3e8450960630a61951f1d42e8268c206e1e43984d1ea408248450f23d4478e71b4a70368674ac738330398ce14c810770fe328390fa0fc1b47901f9721dc238a20ee184238de1b20fc268c61923641c8a71747106f84311e2b87184314c23c4d04b13c23c3a84723e28825857184144258c60c20747284506a1442182185115c6f02086115c318511940c4388630c2144670288bb11e728dd1ea39c218da03915c2587529c85)
x87_h4_3_61)
(br 73
x87_h4_3_65
(br 75
x87_h4_3_66
x87_h4_3_72))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ h3 h16
  have hxq : x = 86 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 86 238 (cells c) := by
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
  have hfr : Fact 238 (cells c) true 0 0x6000000000000000000000 := by
    rw [show (0x6000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 86) (Nat.shiftLeft 1 85)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd3))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000001780000000000000000000 := by
    rw [show (0x80000000000000001780000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 151) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))
  exact x87_h4_3 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3.result
