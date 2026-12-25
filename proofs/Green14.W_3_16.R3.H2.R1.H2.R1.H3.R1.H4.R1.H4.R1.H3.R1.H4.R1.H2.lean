import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2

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
private theorem x87_h4_2_0 : ClosedState 86 238 (0x6400000000000000000000, 0x800000000000000013aaec0000000000000000) :=
(br 72
(k 7 17 0x1b8530c218c18c7903f09e388990ce29c6b04b14e1c6308fe0be19c5387f09e4183f8a7206132308de04f20c14c328da40429c671323983f8350590d2264611ec1c413c6b0b61ec3e4258fe08216c5f04b0be318278830be0f43f8e618e3dc7284b0e50d614c590831cc6f0bf29c8900b9062541ccdb06a12a278168211841fc7b86f0d61cc3d9121123187382d29c57)
(k 8 18 0x1e43e8d91ac0da18c7d14e10435861063174238711fc1b4338610f21fc6f0d906525a45413c3f85a1bc791dc1841845b0da0c23c8f60ce30c328790ae0fe3d8691cc1763c83b8fe09e194538e64183583d8990965d88306b2320d62983706b15c0dc4c8ce0d6464298371dc3642986b1bc790264771e45d8638d630861818c790ee8e8318ea1322b87b0470aa418e624209932c8681790f0c63b8f21321ec8e8571cca70f70de29c3588c8610de29c770db14e398b60531dc388bb0c61cc5386b0f609e1ec379063692a1b2424698e504d1240be7e91906e0540dc2b8248511bc678ea0770d62883b1061683502b0f41bc5d04306e0de248fa0be0dc2fc4187d1cca71e417c17c310920f61c42e8f23f86f87b0e60ee3f8aa1321ac2987b0ee05e2541e8e60de29c3b87b0be0cc7903d0f23f8c20de18c3d8770610923983d03d1fc0e4318550fe3c8a716c89))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_1 : ClosedState 86 238 (0x6400000000000000000000, 0x800000000000000013aacc0000000000000000) :=
(br 69
(k 8 19 0x1943d8732444a45383986320c810650aa208328731242043b8a20c61cc3290f23e1dc790810ca2c81cd1f25a1dc6106721639c538878ee13c3d83c90f15c750db0ae20c5b87284908216c318750fe0c61443992515c839be44835c289be43c2cc41a4a41c3b83b8610ea3387b0df29c9505b10612a879322461fc3981882b1841044b1b4194238f70e61649487e8ed254184108990f23b8838370a2134891bc19c448790890a61ec4f07e14e18c3b82117c0d42084d08e17c4a48913229c7f0de2e80f2184771c620c0381507e0c47f0be29c6f87e83d16c7d)
x87_h4_2_0)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_2 : ClosedState 86 238 (0x6400000000000000000000, 0x800000000000000013aa4c0000000000000000) :=
(br 71
(k 7 13 0x3944083f89511614422c993641943a8810fe1164c83387f1dd0f06512a1b44c82b1541a42083524612c0563f8c10da3b89e24e1fc1b43b89e12c2886516c4b4028110ca0842fc328fe0ca17c6d116308238364108ba4042386a43414c2886b13229c27896184910898fe0be184298158a218c3586f24489)
x87_h4_2_1)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_3 : ClosedState 86 238 (0x6400000000000000000000, 0x800000000000000013aa480000000000000000) :=
(br 66
(k 8 23 0x3b12706e082228208c213c6b0a625a10c2243c87614c6f0388892fc5b0c609e2b8258918d61bc6d1291441ac7384709a3382786d0ae19c59044a3a0823381d8b20762b86d1ec17e4b431a3a11c1d4670ae0b2368e60ce0f6938c30b61ac0b5190890f419c510570b2104358671e4a712520e0ce618530bf1847683391d1441144487b1bc1d8a704f0e62242d8ae0e2368ee0b618c31c908c11ac2cc6f0ce0c63981d8631ec144448791d23b82247729c1dc3187b0d6144611f41cc3c8d911f2524487c8310763a85d87f0ea3184d0358c60ec278a70ea3683c8711123b9060b61844087306747c878590a70a737c7d09a21e3688784d0da379161ae0825f8cd0ea1ac5e87688944c1ac368814148680e91906e14c378c324444c2889120c49c1e85129c8f)
x87_h4_2_2)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_4 : ClosedState 86 238 (0x6400000000000000000000, 0x800000000000000013aa080000000000000000) :=
(br 70
(k 8 16 0x5f07913c17c278a72442a85387d0bb22a31c14c4f0b23c8ee07a0c429c810a71f429c710a71e4488ce0bb1e4488611ec4a43e817c770bc3dc4d0c222a1ec279120be13c338f70b61f46b12a3988392d0824743641d8ca07618c408ce1f41e42a8311023b8488489b2538fe0632442787b09129c830278a71d220c5f8fe478608879760f6308730fe14e488ae06e15c278cf0f60ce398338fe07f0b6229191860dc298ee0d61ec15c7729c2cc830d914e4790a0f614e408408110ec3e877252102288608a60f61e49510f0be13c831232148b)
x87_h4_2_3)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_5 : ClosedState 86 238 (0x4420000000000000000000, 0x80000000000000003b8a467320000000000000) :=
(br 55
(k 7 15 0xb909204a3a8238ca1dc1d49908f1642e9160e722c12c8704b2542c88f0ea3682d85d1541021442a8590ba0948b0da2782b8198632044a8410ea11636819932116478c20da23c23c650c21a44c83644c84922c368ea10e298ce08211c7081d8950420a42084d1b4348611320821a4458611747f)
(k 8 17 0x6987707a3f86304c88122c254438ce2323f8ca0fe1dc22c4c845899324478dd194550d718e1342982b8b617c232104990963f8144950fe264770651b64786308f0651fc6718417c18c2585f22c3b87f0cd1b6438698570c61443b88725490812c4599a4844389511e2d8738db1f612c650770fe194438ce3681b45b11e1023b89908687744c258990ce1047f1a411e6986503724a4444c813449062328938c645837c7789921e15c8b24e1fc1023f91e308758572222645b04b0ee0fe308531322a8238990b60b64a8c904b19412c4790e3382888b0b615c0b68791d0a2588330d10420ec9508221c6d1d424213c4a93221c0fe23c6119a0c40c44583b0942a8ea0fe0fc3a8be12a0fe3081d85f264478871b41b4630750fe3284c8d20a2254254648c21a43143a83108b0da25461264438631dc5d0124268ea1742f91611e21c6d0fb19213c2a8ee057204368408ee3083b86919c59))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_6 : ClosedState 86 238 (0x4420000000000000000000, 0x80000000000000003b8a467300000000000000) :=
(br 53
(k 7 14 0xe44c84905b13c23c2043b88b2642648d85b2546108b10223c6384f0671fc650651541fc2d8531322546907f0a60fe254990aa13c3385f03b99a478da0fe13223c3486d0ca8f8ba069102908d908b13c3044788b1846f067116116368b208f22c23c6d08f0da3382c89915475)
x87_h4_2_5)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_7 : ClosedState 86 238 (0x4420000000000000000000, 0x80000000000000003b8a467200000000000000) :=
(br 56
(k 6 11 0x2f86f2040ca0c42190e3384c8670671328f84b1fc19c7707f04a90e3389e0ea0d68f85b15416c6987f0210961fc651b41fc61)
x87_h4_2_6)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_8 : ClosedState 86 238 (0x4420000000000000000000, 0x80000000000000003b82467200000000000000) :=
(br 75
(k 6 12 0x3f8de18c164378ce1ac1847702b8de1ac3f8ca23c0a215c59066066308718c63a83b9110b61fc710750e21dc6d87f1a448c718590c20c21987108f1a62983f88f1a46d)
x87_h4_2_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_9 : ClosedState 86 238 (0x4420000000000000000000, 0x80000000000000003b82466200000000000000) :=
(br 60
(k 8 19 0x24a1543a88d8d221a0d4349322f85b0470be2645305f18c264265110be2786b0750c6264358ce07613c2a86184b132348fe03b0c68b92307f1942c8ba0a219c2783a9960fe1a44a88e0a219c6113213218c2c8ba378948810a21a43183f8290c64c90f0179022544c86b1bc0bc318591747704b0ee1840ee679052643587f1c440c4086d21e33c1645b0750da888470330c60e4218591023b85d21c43c678471964442e86d065a220fc6f0fe0d6348218631dc97)
x87_h4_2_8)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_10 : ClosedState 86 238 (0x4420000000000000000000, 0x80000000000000003b82462200000000000000) :=
(br 62
(k 7 18 0x1b87a0347282522c07c1788f1b422c368920620961646508e3bc670459a632411c6713c1ac1b45b84f0ce778771e41b4094458791dc2382f06e0b622c3b89e0fc1245308b23c11c3c88f19c6103386211e2484584a11e3082985b13c3c8ba0820a4258148412647f07918236421c6d0471fc6f0378f20de3386d0f113c1d47f02d89e19c3f8c23882886104316410c690591e4388d306621a0c425a1214c97)
x87_h4_2_9)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_11 : ClosedState 86 238 (0x4420000000000000000000, 0x80000000000000003b82460200000000000000) :=
(br 61
(k 6 16 0xc119a0f41880c4970ca1d4378da1621d4668fe1130ea8f8aa1e2104188ce0b143c3487f1ce3c83f8e50ca204228590ea0c61d46d19a0b2338310f20b20c44086d1f41fc378790624c8c20f20ce1d4308fe3345f)
x87_h4_2_10)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_12 : ClosedState 86 238 (0x4420000000000000000000, 0x80000000000000003b82060200000000000000) :=
(br 70
(k 7 18 0x18c2384f1b21164446c8ae17c18c3c8712222d8318248fa1343888b19c0be13c088431e42b83192e154204608c20e2338d20be0fa458348470861f43885d1e4278590c512a0fc318ce15419c1f42ba4218c4a8b63b846c339b21c46b04b8c20b21f511035a323e5030590a66c8de06e4447b0d92220fc2681646f0fa458770590ee33c790aa08618c6702b0ae104318b64381ec970ee19c8f)
x87_h4_2_11)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_13 : ClosedState 86 238 (0x4c00080000000000000000, 0x800000000000000033b2800000000000000000) :=
(br 66
(k 6 13 0xa20a25f8658de1244687111d05211c288491022c846a460fe1ec3e92316c22c3785b0e214c6587b1e448c7d85b0da1bc388e60a20f4468550d62b891)
(k 8 22 0xb60fe0fe2a88b0ba4a89088b252154268490ba4884892d1162545907f11617c489021221744a85b1ac3744748911b244124298aa1744a8e609e1c61b8278e601a2445b0d91fc17448892154650b10c60c6249231052044882e9721921745f8b23686681d8920e61fc6d02d0760cc551d40c63687f0d6244194730910e62c8e202907a3f88b12a08e0f44a8e6194304728550ca2d8328da3d80c4448811cc48c1e8da076104328aa09e1c4448630aa248148390924881f86b0aa1b4488b64181ec8b08324422c4907b16c364488fe468748630de1045c85887f0b6448711220761983890625a4441883f03f0f43e4531ec13c3f92d12245c2091a3c80dc8b1231122d838892106224910710f63c88d87b092174298711cc1cc6d15c25a4246d08d22c1b4490b10ea124448b61e418c2e83f08b16c358711fc7d))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_14 : ClosedState 86 238 (0x4c00000000000000000000, 0x800000000000000033b3be0000080000000000) :=
(br 70
(k 7 13 0x43c2f8330c60ec791010f24443487d25c4845d8fe0c30a618c770e22d83f8318f20924b8258530f22a86105316c6f0318560c60e80e8fa0b44148b8223383f8389111e40e23c86116c3389705f0fe2a8d603108619c611250de3c87986b1547b)
(k 8 16 0x6306a3ec708238960290a20763c8a612c0f4308c63b81e52d09e1fc6f07f0814b4388750f20ee194388791b46b06307e1b42586f0e22043c8898d63386786b0cf4741543484b1b4378f30ce3981cc791820ec1cc671ec3841a84b0ee1b43386b07f1bc348710e60ee0d4358f20ce3d8b60f20da398670790b6378338f62c82882c8d216c3286b0610ca1a4258fe0631a42a8610ca3d8348630f6338308af18a19c288e607b07616c392421441ec6b1d41643083d8ca1a43a8de0631ec3b8308771cc3f8da0860ec3986b0ce20204e3586f07e1443a8d22c48883186119248c198550de3d8f20c61921947b2421cc3c87f1c416c434378d61cc2287b1f497))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_15 : ClosedState 86 238 (0x4c00000000000000000000, 0x800000000000000033b3be0000000000000000) :=
(br 43
(k 5 8 0x1ec1ec790d619c18c6d06d1cc4241c43d8f21f497018c114b4218670670f61ac318971e48d)
x87_h4_2_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_16 : ClosedState 86 238 (0x4c00000000000000000000, 0x800000000000000033b39e0000000000000000) :=
(br 69
(k 8 20 0x550ba164288610550a2164630920fe1843b90d25447c1a84711a3143d8289d22020cc3d8531742d8588950ae318288630aa0ec591e40f61e5130c6414650b707e17c8f81e84b11c3183b11f1d211c318fe0f215c3d8590c62a8da0ee1944a83f8da3383943f8d923457814c8d1623c83192a1946b04f04237c878af0550d69181c86b18c44c318fe3a879875096194194630651ec324328da2547307c86b0f2318e70630cc124590960f239c7b0590be1950b2041be434469b62dc9283287904f0b6468c607e2c81e5231021984b05f0ca3d83187b15c7d)
x87_h4_2_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_17 : ClosedState 86 238 (0x4c00000000000000000000, 0x800000000000000033b39a0000000000000000) :=
(br 66
(k 8 18 0x4714c4b88d1fc6584f02683f14c0ec4088612c7709707e1fc5b0970b60f42888d15c2344b82d84912e2184707a1022bc1d8571e4968748971dc47c2f87f0ae1682d87712e0cc751ac40416c638810fc2984d08112c164358ae3380ee6187110c1243c84714c4844b0430ee48c5b0210764b46b1bc0cc468e30d70ea1485f88d0e42342d8b21960c42385b1a41ac2981d8b23c8431ec12e7186b0390ae19c3f9863cc0ae5f8fb12e1fc771a63e8968fb08e0d20ec3387d1e411c3c87d0a41e81484b0d215c2c87d1441f4258510ae1e45b0791ec3d48187d1bc7305103b0a2308750b615e358288ae1b425c3d8fa0a21b40e83d8fa2c84b8ce1cc8b)
x87_h4_2_16)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_18 : ClosedState 86 238 (0x4c00000000000000000000, 0x800000000000000033b38a0000000000000000) :=
(br 68
(k 8 17 0x12520e3081d8570c61bc49c668f63c88485f0c645817c318ee0763d8470ae0f62c83b84f1d4348aa08b0f215c7b08b18c378b601e31c124638cd1020e81f4c707a0ec408570ac1882d0e91e4458ce1c211c5e9070458631842483d0f23e8fe02c8f63c84711634c1e46383d0a20ec2b8ce09617c5b1ce1bc4b47f2141dc3d85508608e2d8630f21f635c18ce108e3381485b0f211c7f0cd434710708562fc7591d09623a1d8b10f60563844a8ce1d61e47d09515c3485b0f30c61f48b07b18473)
x87_h4_2_17)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_19 : ClosedState 86 238 (0x4c00000000000000000000, 0x800000000000000033b28a0000000000000000) :=
(br 72
(k 8 22 0x32c6185b065102044590a63b8298431090be14c4b0b63f8868fb12e1442f8690820ee6282f91a11c2c87d877204368c60b21b43b83181104f10a6785d1242f8d619603a6185b0221ac204618c60161ac0e8f23388c874a4212e318318f23785f8328b61fc4351906b0a63c8e20530de3385b0ee08219c630634348911d0960890c6288850a6378378c505f0d22c8970e218c6d0850de1a4670663981dcf307945c329050b20c6408670f30ba3586d0e64583b8710f20f21dc630421cc4488d06b21457)
x87_h4_2_18)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_20 : ClosedState 86 238 (0x4408000000000000000000, 0x80000000000000003bb2064d40000000000000) :=
(br 69
(k 6 14 0x6f0f20591bc2e8530b618c398672540b2378af23e3584a85c8d614c338730f63081643c92a1741e44a8d619c3983c8c22f82a86123c0721847b0ce1e43788f0d614465)
(k 8 16 0x2545f11e0a60ac2183b19408a14c9511e11a3184a8411222d816c5908210c318ca0ca308f601284b0b21b8610f64883d8cb0b64681fc30851254468a60a615c40c4a88a1ec308208fe328d608d12a11a2689203f17c199220ca2c8234358ca0745103592a44c2c87b05e2446107b07b2544882b11a2982546b0b22b8e60ba2442542e8611ec244298e617c11a398911942c43291e3381ec1fc530c64a82542c91a18c234531ac478468be2321ec651bc2344a86b08f18c888478de05f0d68e8fe23e0e62e4208c619c1f8f634810c630e61fc2b8670de1c61cc198c211a3143487f06e1a61fc5303324618c6f1ac1844685307b2542c4468d61ca2b8b205d12a1b86f1760a43084a88d14c0ac1d8531cc5f0610820c21fc6b84148c3482551d0d22f81d8630b22545719479))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_21 : ClosedState 86 238 (0x4408000000000000000000, 0x80000000000000003bb2064d00000000000000) :=
(br 54
(k 7 15 0x23c758570ca04114c22829072918068c20661643185f12a438208292561640fc2e84b1242888c8c20d623d1322c3542585f0ca1741b8290cf12a2462552514c7904886618c478530f23384a8630be23c6901992a23c2985f0ca0be1342988f18c6f02f09a1ac37c7e8c20521bc7485924433c3588f14c1ec4a86f1222b8478d23983c83c83f09a1843488f47c7f)
x87_h4_2_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_22 : ClosedState 86 238 (0x4408000000000000000000, 0x80000000000000003bb2064900000000000000) :=
(br 58
(k 6 12 0x11108e0bc12445a160fe18d1d0410b222c7b11d05e11c570d20e910422c510de328588411030ec058632560821446923c0cc3d86f23a1a46b03b0bb2548b88f0c61ac3486982b07e23c23c6315c5f)
x87_h4_2_21)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_23 : ClosedState 86 238 (0x4408000000000000000000, 0x80000000000000003bb2064100000000000000) :=
(br 59
(k 6 14 0x234510c21342e82f82342891617c9548c11681845a46072318ca11e11e4886108b19a328b211e07b3446f85111e8786311a17c6904686345c7d8458de3c8298790663681e48c9761ac7f0458a218423c590d218c75)
x87_h4_2_22)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_24 : ClosedState 86 238 (0x4408000000000000000000, 0x80000000000000003bb2024100000000000000) :=
(br 66
(k 6 13 0x17e1342b8459130a612c3485b23c0f6228938a60dc308238c61bc4583188b23423c7f1ac3fc318f30721349183d86214409c4788b07e2c87d8f23b88e82586b34c718469161dc5f)
x87_h4_2_23)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_25 : ClosedState 86 238 (0x4408000000000000000000, 0x80000000000000003bb2004100000000000000) :=
(br 65
(k 8 19 0x3192a2e83142782948c488d32261246d09a17a3642685b0ba12216c2685718c358a222616213c3d8820e442c478730ae288ea1824243d91b02e8827181ec390fe31435a4615c244248cd0491d4d31941742446c92a09a368588411d41342e87307e328278b62f45f0ef23212a2988b8730dc7908c827092958ef1011da2f50d11e1143591f0730531944784a8ae1ac1cc4d1443443987f0da1541043907b0746f8ea0951e41e43d0ca0ae1345106b11e2f8c63480823a9621546a8248da1443c810457092144228ca4580ea348660e4116075130721a4318a206522d230f30d22f8458f23b8918770f642c1d43484b0f2144cf10b0820dc3c84b07a17c288ae13485)
x87_h4_2_24)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_26 : ClosedState 86 238 (0x4408000000000000000000, 0x80000000000000003bb2004000000000000000) :=
(br 56
(k 7 20 0x750e61ac951ca1191ec4b4530e64843599619a0ec198870c20d6578310a611a3981ec0d1e4254358ea0ea1cc3f4444442882b0d60ec298968c618a0ec318e6268358910fe1ec2543d8ea3483b4278a60ec344630d60250a63183b0d63690a0470a61ac8506b1a4398be0734343d8750a63ec1cc3d8c63b818c3b82ca321ad2311d12a398b60da21a3147d8331dc2287787713c16c3484d0ee1d42b8c61ac83)
x87_h4_2_25)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_27 : ClosedState 86 238 (0x4402000000000000000000, 0x80000000000000003bb90c0340000000000000) :=
(br 69
(k 7 16 0x6709a1dc3d9120ae0be1e8490821ac7d0890922a83bc7712a1862346b0b6154378a20ce1ac1fc550ee0922246f1d41446501c8511f44a84d0de19c4486b0ca1d463016caf0fe3e88912a1943a8df0d60ea254288ef0d62346f06b0fa1d47708d0ca124671841541f4358920c41c8239120721ac61111112288ba09e0d43a8670d61dc3f4468de1be1f4890b611a49c6f8aa0ea1f44688918459)
(k 8 18 0x3d8650c60921ec690df0d22f8750de08e174104478892342483a86b0d24a811c7d0de1d4328608891a41d4950750fa3189091a1822c8b60d617c318650ed0b23d83d8ea2561446f154af066819092328248411f40e42cc25463104194318922a812a18c494ac4ac7885546c5d01f44146c898391d43f42a8c10ee1821dc750c10aa1d41244f18c691fc09e0ec2988f1242f83e88485517c7b0cf20a0922888f1a4304770470ee47c2c88f1bc1641b85f8db0f6174c11763a813c2d8ea37c4682351b1bc3b92a04e2541541b85f1a43b84791a0123e8fe1121dc3e88d8691d46307d17611c8a8208951fc3b8ca11e1ec18c2c8950ee608d63083b85d05f09209223caf2240622f88f11213c2ec950831dc318d20ee23c590478d22542386b0fe0fe23c6f18423c248c30d22243247b0b6112378ea11e12c3a86f8752ec4ac0c8490c23f8ca0950b2248d10ee0ee2545f23467))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_28 : ClosedState 86 238 (0x4402000000000000000000, 0x80000000000000003bb90c0300000000000000) :=
(br 54
(k 7 14 0x17c7d21a32c1046499e11e3cc6784b0c40ea6792711e22c5104588f14458a2207d32c48460a1a444478d21ea4140ac3d87d0c61b81b86230820c588921ac9583908b11e2884a8630d63081783709e1fc4785f1a45d0458a21fc3bc6908b1847704909612a18c228c20621fc318d21745704b0ca4246f88f0ee22c6182786f18459)
x87_h4_2_27)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_29 : ClosedState 86 238 (0x4402000000000000000000, 0x80000000000000003ba90c0300000000000000) :=
(br 76
(k 7 15 0x920f62a83b8df0d10921446f0d645818c328750f65d88b08e15c17c6f11e2d83485d236344858fe08b1d417c7b0ae08e15c4a8bb1a4378458c61dc1a43583723c1dc478fe3085d8770fe1ec458ff08b0de1ec5707b1061dc478ca1ac6703d87d3843b83b87f116868188ba0621f4cb08f0ee2882d86f0ee1fc3d88b1846d)
x87_h4_2_28)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_30 : ClosedState 86 238 (0x4402000000000000000000, 0x80000000000000003ba80c0300000000000000) :=
(br 72
(k 8 22 0x468ba22c11207c1d8be1062245d1ec1121741a84d0a62343d9663443f83d8991122f84f1a4174298448f62c88d8891160d2264570aa1162c8ee07211c3b8348aa2343f8c205d09a418590ee374458890dd0ee348c60ae2164542284f02991a3185d1fc3b83b9161846502488b22420c468ee0ee2c85f083194670e90611dc288d713203a154468be1943186a8651646f0449661bc5e84f04688e4248b046a22308308550ce3b83b84f1164c8631ac22e0744c82b0720dc770960ce70825a1a0ee3d81c8631841042a8631746d)
x87_h4_2_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_31 : ClosedState 86 238 (0x4402000000000000000000, 0x80000000000000003ba80c0100000000000000) :=
(br 57
(k 8 18 0x6312a48c2f91d0478ca3b8468d63084ac650671543a81d8ba23a2346108b1ac4903b0330ce1dc458ca1d42683b88b1ac510bf0b11b23281b88b1d42881d51f21a0b4318c224617c478951bc2e8b203b0fe19c278371d41545907711e288248d609e1fc3b86711e318d211e22e3281b8b217c1546b05d11e3b8da00d0960f4368a206a1ec1b88d184248138470ee2c8fa0491f4368950d2182254590d62b8478478560ea164234610d21544a8f622c254478920470d68b92311e3391207746c5d8650de12a17c618650ba0ca358771841bc512641320ce2646545c17d1d11217e234458991ac91)
x87_h4_2_30)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_32 : ClosedState 86 238 (0x4410200000000000000000, 0x80000000000000003baa020000000000000000) :=
(br 67
(k 6 12 0x18c11c6d0e61441222b8391942543d87f14c2443c86d1dc3246b06f1641cc2986b19c2e42387717c3a4228410c615c5d)
(k 8 20 0x3f9861ec2b86d0ba0aa17436a4e1120e61848f44c0da1842185723c4a8a209a104248510aa1743086d0ea2d8868050621cc6a8f22441d4448610a216c2e8630e61e43d8a60e61fc308911021b44b44084d1ec4485b17c324698478950f61884485d0be18c3687e1342d8b218e0bc1b81e4630b61d4570471ba0dc4109112a3544f061102244278be08e1048f073174651250ca3f47782688912a2881d0751fc232899270ca11c9287f3241b43f9171e47703f88f0ae42c891861ec3b82b89516c15c6186d0f6328ce0491d22443682d2bc0b43291e19c324938470ca1e47708f0ce1dc4d0108152bc5f0b71e612a368631fc1fc2f88f22e2e8d60be0d63752721e196134879ae0761dc4b0b219c3a92112223c17c4781491221e1844d12a8282e89507e1dc2886b44c2f43b83f0d6144c907b1e46f))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_33 : ClosedState 86 238 (0x4410000000000000000000, 0x80000000000000003baa2a0280000000000000) :=
(br 53
(k 6 13 0x1d42f8308671221e4bf1ce0218da08e1444086119caf12d1e4089184af1b213c5b1223b82243b9270665f8dd02a1e46484704f11230c30c7707e2d8fe0891443f8cd0660664886503f87e15c1989116c8f)
(k 8 16 0x13c4087d1b45306386d14c218ce12c14c9111d0670da2444b01b4b34a46d83710c186948a63b8484478651b43343a86d19c0dc13c2388f1b4254670ca2a87583297631c1948f0da3081f8670ca11c298f22447b11912223c43c184911ec2441e8654845f1210ca0ea1b42187b0311dcaf0f20861644787b18423c9106506e13c239763181d81382f9768c81dc848293c423a224bb1869089085f0f212c8105f0ee488a610c0c43c88491e0760c52d0258672fc3c8534847b0bf1921e44881e8791ec631fc0dc2982f08e17c17c1784719c1d42983e8da09a1d44a87b19c184179221f23c8ee1c63e41d42788917c3883b03514c14c1d85f0f23e8470ee3f83f83f9220fe3386d23c5b129042064848948ee4842f83188f1fc5d81047f09e0ea2d82084f154368951ec0c63b85f0af0ca45c7b1e41fc319210f64880a6848fe1ec1ec9119c57))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_34 : ClosedState 86 238 (0x4410000000000000000000, 0x80000000000000003baa2a0080000000000000) :=
(br 57
(k 8 18 0x3c8ee13c1d43581f8672243284a87909e19cb309511218c774b433490a4a1923e43b8fe09515e2ec38a521fc4949687f1ac3b8d20fe14c1783708e05e11c671ec3747883d1d6066648650a21841a4448d64783347b0d6144408bb17c0fa1e44a9860ca348ba15e1941843896e3cc1dc7f07f0ee3183f85f1ec478b611e1ec348239120f6298648a206e13c6e85f11e2d8f907d19223c6e8ca1dc59010cb304a948bb07723c3f87b244204448950448d60cc2e87912a968298fe0ba254590ee0ee2783b9221ec57)
x87_h4_2_33)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_35 : ClosedState 86 238 (0x4410000000000000000000, 0x80000000000000003baa2a0000000000000000) :=
(br 55
(k 6 11 0x488790ea0664483a8c614c0d65d8fe1f21a4328e605f4b42ec578714843f83f8550ce1b43ca3a0a61cc911ec4949486b0f60f6368791223b88f)
x87_h4_2_34)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_36 : ClosedState 86 238 (0x4410000000000000000000, 0x80000000000000003baa220000000000000000) :=
(br 67
(k 8 18 0xf61bc1bc3da4e2a8258710ba10c2f8770de14c1042c8d61e21dc630551ec91048a5207615c15a420e2358328f60961bc2385d122318da0912cc198488c614c07c368651223582f8911ec6706d08918c2b8f905312a3d8479220b22446b08f0c60cc3d85f0a6338b60f63240c61bc389e2204909120e29190d0bb0522e84703b08e14c358b63f83b8c907f0d614c5b0ca0a61947b0511220cc571cc354218331f207e0e4650e611c1cc530be0e618c408ee16c17c238531ec0cc3187b15c79)
x87_h4_2_35)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_37 : ClosedState 86 238 (0x4410000000000000000000, 0x80000000000000003baa020000000000000000) :=
(br 69
x87_h4_2_32
x87_h4_2_36)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_38 : ClosedState 86 238 (0x4400220000000000000000, 0x80000000000000003bba4d4000000000000000) :=
(br 51
(k 6 11 0xb43584a922288488aa1240c4208910a23682a848895144208de12223c4a8c62160c4318410a22445d0390a224465)
(k 8 17 0x3983f89a0a60e42083f0920a616c4b1e415c7984b0720ae1fc5b0be244550af0be12411e488390820fe23c491146d0298f31cc0fc6d11e07213c478911540d48288f16c30c2489511e2f8a212a2161dc4a8da0f22245103b0ae13c25a2e232104248950da2f82491e22e1e4731740fe5b88f05709a16c2e98622407615c510623b81888942c750248ea1b42445508911e1544a84117c24414841091124478751743b423c91091154511bc1044a8488311542446a8b10de3684a88a1342883c8951740f2484c32163a88918c1542081f84709e17c5102284108e2446d0a2154448c61123a85711f11e1d46f0750aa2684a85b91217c318570de23c5d1ac05e13c2f87f0ae48825882124114390ed1440dc2b84f0be318488630ee1446f03123c1041386311e11e2485117418c2688f1222d83c8392160c4288491d465))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_39 : ClosedState 86 238 (0x4400220000000000000000, 0x80000000000000003bba4c4000000000000000) :=
(br 64
(k 6 10 0x30c238488e60910ca9684f09118caf0431220ac8786509e4785782708f12c318e70a62f87384f0ea1ac6a8e311e3780c87311711e238490492240642488f1bc67)
x87_h4_2_38)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_40 : ClosedState 86 238 (0x4400200000000000000000, 0x80000000000000003bba4e5e28000000000000) :=
(br 50
(k 7 15 0x5f1b4278950910b22b8278298b20cc8106104d11c390a223209c2084912c11c9188b84313c0841592a12a288de08e0d42884b0de4782785708e14c2446f0a21645d0330ba254208e92260a41c82385711e2c8f609e4844883f92a174748408f63188289111e12c3185d0b21ec5b)
(k 8 17 0xaa07a324238424239122048f0a61442d81f92a3080762484d08a11c0dc570b64488b87f07611c4a88f1842a8928ed0912542a8a237844c4a8c200ecbb484892462444789511711e2b81592508e288de2c8134890aa09a1044a8448810b62c8551ec288324299121441fc9112a30891890912254288288aa102308911bc5f1291921960ec2988f1ec2bc1b84712a23c288611bc23c23c238de2c8238488551bc1485117c5d05d0c20c21642e8f61ba16c2890208f35c488de3181543185b3143f8d90ba22e1443185b0de3084a43f88f35c11e928a218c8692a08123c948068b611e288a611e104269231a623e0c41f88e2542d8be16e2bc478e703f15c11e15c2587b1344a82f07e0446f0b602f4945105d12a23c5f1646d))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_41 : ClosedState 86 238 (0x4400200000000000000000, 0x80000000000000003bba4e5e20000000000000) :=
(br 51
(k 7 17 0x1891e17c0de08e18c512043d87f07f1342482084d23c890d30b6374288408de488378511222a82446f11e364268950f62c89484a85123c2c83b0be2e81bc648532242c88f03d0a22f89518422e4088f0a20c2378350961ec3042c8910a22e8ca11e1946487b09108e1ec328b20fe0fc5f0512542542f84b1746d)
x87_h4_2_40)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_42 : ClosedState 86 238 (0x4400200000000000000000, 0x80000000000000003bba4e5e00000000000000) :=
(br 53
(k 7 15 0x12311e1041845b1b44484a8aa1640842c8411940da34c32a4a05e0fc278721921944491f0ce13c4702f09e2a85f14445c3292309216422223d1f224810b91221644a89291208e2f8ae07a07a408950b21844888906d12212a5788e0821644089112a23c1a8ca318308811221221e84d0610b2134950471940928b8410ae8f88f1bc222578698410c63247f05117c1248891723c254798911bc45c478951945d)
x87_h4_2_41)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_43 : ClosedState 86 238 (0x4400200000000000000000, 0x80000000000000003bba4e4e00000000000000) :=
(br 60
(k 8 18 0x7e11c0e8570a20521fc238ba03a2d83104718c11c5984123e1b44142585116c8686325420e1fc6f8630ae4492906a12a1ec4b11708e4a41a8ba25210428a462f8810950e717c2544485116c2e84a8c62982e84b0a22041789185f1122b8ef10d0960fc3d92a03315c0382f1bc2242b8c62c83684710212a8f87f12312a224630910891228f8ae09e2442391f03a0f46f1ac45c2e8950c60c62042f0b90b22543d86315c218390811ac6504f06610c2d8470961c61fc239120420e4950a623637c298be0b61fc6b12d22e0c42d83f1640472252920a1ac2182f0a617c5103d12a14c2e85918c61)
x87_h4_2_42)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_44 : ClosedState 86 238 (0x4400200000000000000000, 0x80000000000000003bba4e4a00000000000000) :=
(br 58
(k 8 19 0x39c530960f20f22484109a144238669122b81d84d08e09a0ec9511e04f2545108f12c6f06f256254208790252241c8c61921e42984d0de2a81589508e344178738b10822784b081112254258a611e0da7a90515c15c6316408e4445982f07614c950408a21bc8f02b88e0ec0cc378da2c83118430c2c88902f06e09c1f87f112298b60fe1241049492a1964489491113418c278470ae0da4a8b206f0ae479290ec494478a62e80d42a85d1e4188208470e43082183f05e2541d85716411e308951fa148668530c615c8904a98e15c4487f16c7b0c907214c478409860a62050b0f62361743d87f05e11c2982085923c5704b0de11c6185714437c2e87632815d2905e0ec2381b44d0624787592a192298619230c212c3787b1946711124e44c328888da06623c3285a2221944d04f04f2bc4711f11e3788b86f1746b)
x87_h4_2_43)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_45 : ClosedState 86 238 (0x4400800000000000000000, 0x80000000000000003bba2646c0000000000000) :=
(br 51
(k 6 13 0x17c0c44903115c810aa1644642586b0ee2e818c4703e1442f8c20721241ac810ee4681dd190b615c258ca0fe06e1845d11a204318808ae44818d0911a1dc1fc19863464690204448654a4b30c616c87)
(k 8 16 0x4388111217e1442b82247b09609e298d2095494630ba08934c6e8be03d09e3184b06614c650c30a63592204f11a4084b12209a2346304b08211c0ac6088a3483187715c0623489509a102488be07b11a2181e8c6122298488d63285d1fc0911fc63025902234298d20c64a46510e04498614c9110e13c6b1240f42588903f8ae3b84889511a3580fe358922e82346b17c244224630ee11c468468be1747b09108d1ac2c8ca0661443b88d182348aa01b853244579660aa1642e8890a63d846828887244448c606e14c950448f621c5f0591940631124a47f34c114958891ec298d20fe2446b16c1fc17c3f82b30c464699090512045304083f0f42442f8a22544682881f11a298d61a612c6d86b0db2342dc1f8a62d84a85909612a12d250810b22488d1123188c88d0a61a63585b0963282244b0a618c2d82d85111a3588c8ee3482044487f0ac6089105b11a1646308d24e3343285b12214c5f1ec61))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_46 : ClosedState 86 238 (0x4400800000000000000000, 0x80000000000000003bba2644c0000000000000) :=
(br 57
(k 7 13 0x2362485104d2561f60ac4922414c5f84487f0a62d85f2443242e8b2122164950224450623f82e84b0c6234950b230846c490cf12a1dc610a20c22c84a922328448590c212a4882c8ca3380f52b0c236c1848d0870a24882c86107a2349510924e0b28d851122328d608e16c46848a3a2bc8d8188890c6254488c21441742585905e2547b04b19c69)
x87_h4_2_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_47 : ClosedState 86 238 (0x4400800000000000000000, 0x80000000000000003bba2640c0000000000000) :=
(br 58
(k 7 13 0x4911903a18a1ad2d19a0c6128248a639815c31819863194490d20c42081583b09614c811fc17e144730b90d23f8aa06e1440cd190d60d6254730731122981cc630560ec1987f12a14c2588e08e2043b8311946701f0f602c10c298630960b22547311c8991d0950e62885783f0621dc3f8530311ec6504b0ae18c3986519c61)
x87_h4_2_46)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_48 : ClosedState 86 238 (0x4400800000000000000000, 0x80000000000000003bba2600c0000000000000) :=
(br 62
(k 6 10 0x17416410c2f87b304610608311d42f8ce0d20d259830a5234c848fe03308213c438a610c258920fe1021fc258c20ae21c318ce2d85f8db0a2184124cf22616473)
x87_h4_2_47)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_49 : ClosedState 86 238 (0x4400800000000000000000, 0x80000000000000003bba260080000000000000) :=
(br 54
(k 8 21 0x208550b22442b86146c158f609a2541ec1ec7512a3b87f09e08a2b88602b1d41fd0d0ba1dc36c2c8c22443d8a60590f4308910a207c2481b8ea3583d8b61920f42d8be0f613c2881b8611ac2185303596e0fc2b84d0c21ec5b0be4088e85d20a0661783d12211c1ac488a216c630610861fc2d87b0d61663b8ca0c308a358530860760cc298ae16c1d46319c0dc358608811222283d8b60ba2446321c46c3d8611221a41ec530690f61345b0510b2184651cc0ae2d86d8a630c17c338c60be204430f61cc7d)
x87_h4_2_48)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_50 : ClosedState 86 238 (0x4400800000000000000000, 0x80000000000000003bba220080000000000000) :=
(br 66
(k 8 20 0x590da949660c31846985501d08e1fc6d14c202114530863381683f0622442886d02488a144550b219c7302c8891cc0ac531a411c4b10512236c092648f10a28e8c60db06e1992704507e12c0486305a1e8151ac1cc258178b30e612d2504b0d2248fa16e3843e90b0511b21ac858c643813c610c60614941a8410b2358670511cc12c178390d63491a063186299111b64040dc2288d1ac258ae0d310e1d8468e10ac2586b02b1cc5f0d310910e2986b0330a6348698590d21fc6305f2240bc6784b04a134358871cc5b)
x87_h4_2_49)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_51 : ClosedState 86 238 (0x4400800000000000000000, 0x80000000000000003bba220000000000000000) :=
(br 55
(k 6 14 0x6731c1cc20467096394850aa0ce2d88d88d8850e6339863cc1cc298630b6368368750ce0763088d3040ae184448670c66185b2443583982b1821847b)
x87_h4_2_50)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_52 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbae67c40000000000000) :=
(br 57
(k 7 14 0x1bc2a87f0910fe318950ba12248c4485506e254590f911c144204490aa1642e8951ac1442fc2888a344148e20813e45891d08919c1ac678a22984a86282f3e42540bc312428e82481505e122318fe0551225f8c91ac650bf192144488ae0891223586f2461742442c8ca2545b)
(k 8 16 0x12c2441d84315c2c8238150661fc530a21022544887f07f14c122258530862a8de03d0a63f8590e20de488c60a610c2584f0a21223783889118c5d0810aa1342e8710532445f02684b0c61c43782f2444342385d1fc6501283507a1942385d12a112488551bc09a1c42a8470ba1947f1142244087102b07e1c4910aa124370651021c44882487112249c378aa298d60aa2447288908906600c6b0710653ec2e8890ec1c44085d1121944886f0bb1fc4b04886b1444085d07a2242246f10c49c358388388910b21ad0932c91889062298408590621542e8910530a2448c6338658938530fe448951222462246f04aa0612a3c4530ba2446707f11217e2c84718c2444a88917c1fc358450390fe298631945b))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_53 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbae67840000000000000) :=
(br 58
(k 6 11 0x8612c2a88d8fe1ac0dc2e86b12a04e13c4a8591941242c88914c2b8e6076224259210d60dc42c4087f14c0cc7311b15c6705f0fe0521646512a2245b)
x87_h4_2_52)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_54 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbae67800000000000000) :=
(br 54
(k 6 11 0x910cb0b22884306324e0dc470b61ccd10d106e0cc218730a41ce3c4650b721612c1985b16416c5f1bc124318730f11940dc2a8410c61c4124208711fc6b0de17c45)
x87_h4_2_53)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_55 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbae67000000000000000) :=
(br 59
(k 7 15 0x12c2982c8711541888b86e902192388590511744a83585905e328e61290d618c5106611c298d10330c61c42c8ca1763792209618c134318590ae14c4a8e61741bc7c8570b22a81789e09118c2782f1943d0b72360d47483f0893cc1021c4730ea2445310c254318550ba1944888916c0e6688198430b6378218731146d)
x87_h4_2_54)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_56 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbae47000000000000000) :=
(br 65
(k 7 15 0x1121544084484902f194318570631742f84a8d64884a8910b14942bc1e85514c8d8488951242e83584a8920bc651cc09a44865873194224550ba092408448c60de2052319c122228291a212a244448a62d81b84a9a21b28585503711c124632121b21484888a3681ac6d0560dc278cd09112413c668490da398948890922a8244890811cc2446b246338e208106e094188e60560fc2e8da0951cc2a86d1244246885516c75)
x87_h4_2_55)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_57 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbae46000000000000000) :=
(br 60
(k 6 13 0x9104b0c69382f8418730ae778520e21dc448830dc0b2928ef0aa0772dc77a2e104224471da1fc0ec258431c416c5f1bc224958cf0861d40e420c75086779270ae083334609021121c4218de1fc53)
x87_h4_2_56)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_58 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbae44000000000000000) :=
(br 61
(k 7 16 0x10601a298388951223583f8ae122318388449222f811c7f1090a6488ba16408e3f8ea22648c3a85907a224670890822442445912a2d83f82c8913442283722e3685f85919201a2985b12a3980da115231c41c91306d06e16c3f88208a14c2d8b232814d2718a45c79)
x87_h4_2_57)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_59 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbaa44000000000000000) :=
(br 70
(k 7 18 0x1ec1ec225270ca2a81acf91b216638d090831242c82c84f14c0242c84918c1ad0324412a20c378aa14c488710d60e21245702788a3bc148370ae244298a20911343582f1941c44a877122318248f718a2e8e61061ac2986306b1cc2247b12233813c3583f0be2282086b1bc20c3712514c5b02b87b0c619d2d2061221f85d0d907e122818ca1122d8fe0761042892112d07e3881f9030aa2c84702c8de0dc770be1821fc2786314c79)
x87_h4_2_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_60 : ClosedState 86 238 (0x4400080000000000000000, 0x80000000000000003bbaa40000000000000000) :=
(br 62
(k 8 19 0x1f87108214c1d61a82107e2423880b01d8572ec2b03f12c298f209e11c1ac4487117c4a4570a612c12c631fc065006948330ec3c46b21212c1ac530c6338430968258f210b0ca234b31fd2908614c1141d8811ac49025a523e48485da2225a3e42382b18c2181b84703a0e46b1b40866c80fc5f1b41d44920c0663a8570fe20e19c890339121046b07f11238c630860f22983a9062d8758358631fc0562984b1062784304b08620c4907908620c318ce0c61242188316c5d0830c72363ac671231062d89184f07a0a41c8591b47b)
x87_h4_2_59)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_61 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaad65ec000000000000) :=
(br 49
(k 7 17 0x11911a4882081dc910d215c1e92a48c468aa1d62bc4d02b8372445107f03f12a11c2f9222e84891203b05a4a9230df07615c891e40720942b87f2542448d09a364448920f2254968af1222344f0790d20a2104910792244442e8772345b)
(k 8 16 0x2489511a091144248ae0d90fe448491547302288d03b0ae2a9220ae2cc588c523e3981386e0312440fc730f40d41f84883b154268468ae3f825929112414798448fe2182bc3992a1fc0fc3f88a248d20450ae2a8488890960d42b8a204d144248468aa3980f422912122468908730ae4a8d22d82a88d0920920ec469221222b81f8572542347704f12a12a488e62e86084882b8fe104398aa0ae12c154488e624846c188468923f8730570e6488ba12212216c2491b0562ec2685d1cc51012c570924884a8910922d8d22f81c847c951a40ee4884f23e0fc5f04885706e2f8348a62880fc5703f17c244490a61547309517a0aa494248520dc298b604b0b64448917479))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_62 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaad65e8000000000000) :=
(br 50
(k 7 19 0x12d0e603f0ae4889506214c958390823f8968198411fc4307092210c370432320ec1442f0720c41fc1883b07e208aa05e1040bc208732543d02a83707e1cc951244a44689e07e15c2cc9512920a13c8d10d12c5b02f0721fc4148b82d07e33c2b9221747904906e16c1341690d07a174910f10b64684a87f13c63)
x87_h4_2_61)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_63 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaad65e0000000000000) :=
(br 51
(k 6 16 0x15c1e4589090311a4278452541042285106915c9102b91224815c7892213c2189a1120e41242b92213c5500cc3188a4a8ba112354488be0890c66291a09e0aa3485712a17430c2b9222347312122e23465)
x87_h4_2_62)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_64 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaac65e0000000000000) :=
(br 64
(k 7 16 0x11a12c2344a8b608916c2b88a10406e3985b13449415835144424530468251cc0fc1b8532445f0af0b61d22f8860ae0fc968af0e90821cc691244b44689e0820a634c951e41125e9051221122b84485723e8b88d19c06214c1b92209a254468b603d30c1b8531242346709e224630cd06e0371341f85f0ae4888d09e12216c3c88612a14c1c88d19c65)
x87_h4_2_63)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_65 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaac65c0000000000000) :=
(br 53
(k 6 13 0x18d2108d4640921547319a1fc1e4951d62341743392206703a4888d0912052730c2242484a85719c16819c911344686e07a19c4a83f8950ce2484684a0952249186915445)
x87_h4_2_64)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_66 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaac6580000000000000) :=
(br 54
(k 7 12 0xee128390760bc4841788207e2181f8530ce1dc7589a1251141990d04e0860dc298551443184b1943588e84f02917c730f309e2442ec650921621cc4b0b105e0921c8731a43f86c84f1660a43b8531743581b8270ce1740941784d09e2386b18c95)
x87_h4_2_65)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_67 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaac6480000000000000) :=
(br 56
(k 7 15 0xe625a2321b87309e48814c2b9221282249119c244338408822180cc21839204718ed05713c2bc631240661249115422446c339223042a8234811245b05509e1742183b8571f22f42a84b07e174869223c8178490b61742784105d0d24648685723e13c891fc05a2485511a0c60ec279223582e8630a61ac6d)
x87_h4_2_66)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_68 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaac4480000000000000) :=
(br 61
(k 7 15 0x2584f0a618c7583b16e1ac0fc1b83686b1540fc238b613c950af1224481dc9102d97e43c5515c3142b86b0910f24481b92a3382d84d0ae1543383c8cd2540e43584d0ae488be1a21dc148950a62e82042f86b0ae4884486319c218338910c62d8358911548d)
x87_h4_2_67)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_69 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaac4400000000000000) :=
(br 55
(k 7 17 0x2241245706308e3582b0668a2174250891d21ac4a8860571a4298138ba18c4a84d04946c134448860d61222e9231947f05d0a21942448d13c1621448923623e13c329223ec2448d837254730168650ae1ac9108d12439815c32922288aa0951a40f439825174248550a211a4087d92212a2442e88118c2446519c3cc2186507f2546d012863244244598ce15471)
x87_h4_2_68)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_70 : ClosedState 86 238 (0x4400020000000000000000, 0x80000000000000003bbaac4000000000000000) :=
(br 58
(k 7 16 0x861940fc6d0e60dc4947f07315c3b82b89e06e15c3b87f16c37c2984f0e62e8928df07e1745f0b71ec3583987f1bc07e11c2b84309e09e298371be3c8298358811443484d0aa3981e43f062134490df0a21863985316c89)
x87_h4_2_69)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_71 : ClosedState 86 238 (0x4400040000000000000000, 0x80000000000000003bbaaa20a0000000000000) :=
(br 51
(k 7 12 0x204b30cd290762522183f092a522589288916c0b62fcb70af1d46303b1860ea07c2388d1d22982985710c258348dd07e1d42b84b11a2d86484d11216c468c63f81287509a1a41642ba3a09615c7d0590514742b91248c73)
(k 8 21 0x4704685313caf04487e1122787d04708913c0fc4d0b21f4b34b41783701b83305e3981e81e4b705a1f4511022183e87604e03c5307e0a21f43685912c04e9492124a0ac1d84b1d415412c590a64682044307614c3983f0960e61642983b096289220a60f20fc258aa0761142183f1841223981118e2c9123b83ec1d8208471d44684b1540ec23889096348908530963082587707a07e12c5308e3682984b08e3e8fe04711a1d8c323202c0cc5305310c1b43e8511c22243fc1f8890ec158e60e60660fc5303f10c1d8ee0c911a2447712c5f01e45784d0b2398398430aa968ee0770cc1e81e8fa234238fe2421d8238890fa4b43b83b17c21a1d4770fa258ae08e0aa10c1ccb307d0610fa5ba523b88c8dd08208a12c3987a15c468251fc5b0790472bc3e44684704707e59a5a1210b25f85107a11c2d88d1d202c96e1f52511a05e15c448be3c8ee0bf1128491d0572342345b1fc63))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_72 : ClosedState 86 238 (0x4400040000000000000000, 0x80000000000000003bbaaa2080000000000000) :=
(br 53
(k 7 14 0xb611c12caf0550e207e59a5a2342440761983d08e18d2d082096234670631a6324238da3f824a1d4318550b68c92730c768648fe23449c8c8c23b81b8530920e42087108e0be2583081c8611dc388c615c0cc2d8471a47d)
x87_h4_2_71)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_73 : ClosedState 86 238 (0x4400040000000000000000, 0x80000000000000003bbaaa2000000000000000) :=
(br 55
(k 7 11 0x2f87d0332242582786d14c234630dd11a1f62cc238e209616c8903b0a612c2d8fa0fa318fe0892cc7d87d0431d417c3a8c61022fc6887d0da9486082286d12c0bc2b8fa235251dc2441fc449254b41dc3b0f11da1c47d0ae3581d43396647c2881fd2117a1144891205616c448be0da1fc1e4491f473)
x87_h4_2_72)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_74 : ClosedState 86 238 (0x4400040000000000000000, 0x80000000000000003bbaaa0000000000000000) :=
(br 61
(k 8 17 0x15e1ae47c2a84712909a1683f06d06e1047501f84748c631ac07a11c2d87205a0fc318750b6308210750a4188ee0450220bc6907210c2b8928c21047d013cb707e9480ec610ae3e4218fa0b63b86b1643b4928c30670ee2a81d8670041b81283a8ce1045b17c4a4358398be18c91012c48a52598d71f60c619c2b90507e2c91a03e8c707437a4a1ae0fc390530ae16cfb03ca4a238708430ae1ac1683f154164948910b6484630d31ba11c2da1244815cbd1c20ec7d83f016a523845f1290da298470bd09a39c7f80907e3588586b18c7f)
x87_h4_2_73)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_75 : ClosedState 86 238 (0x4400002000000000000000, 0x80000000000000003bbbae0000000000000000) :=
(br 70
(k 7 16 0x2f89086b07e378291fa0b218c408a60dc7903f06a11c7982d1d205e318e601c8fa1ac3b89508a1343d062164254318f23380fc790ce1cc550d720a2cc9483107e18c610952423e40bc730430b23c86083915c15c5503f0c63088916c2044485b07e1021022244d0b6968950d60c47f)
(k 8 19 0x3484d424938570f4128470bb1bc188ce0ea3ac09a1e8250a61650f24e3980ec2ca5a09618c2c85d4441881d84f0b215c188a60fc7902c8450769691d02b494238318ae1dc15c6715409a5784709e15c0dc3c8ce1bc5f8b60f24949683f1aa16c1885e89a17a204358631a47f01f8f207e134730ce16c45c2386b0c63f85517c3b43f814d1f4a46b86b86f0e68b816c3b9fa1fc3507f0fc4a41687f04547c3481986f1dc1fc3f1ac45c1f8b20f22bd0512120a1fc338c60691020c43b83f0be1e8330521cc2d8fa30818c3a8379662ec298f20ea18c6707906e4741ac1b8ce1dc16c398ae1b52104084d47c1d43985d3d41f8e7026a424645f08e0da358238b63f81042b84f1e43983287919c3681c4bd0821347f4a495))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_76 : ClosedState 86 238 (0x4400002000000000000000, 0x80000000000000003bbaae0000000000000000) :=
(br 72
(k 8 17 0x12c19d29037a2e388388a602545c1784309a252398b207303e0ed290e22f8948e91dc0763882e8a6164398630be30811c39a5225429814d2912a2c814c790521645f0ee2b82f8d60da45c3086f0d68e81782685b15c3782586117c358774841d219c318ee14c2c8570d605e1ac5f2340ce1e42d8470ee0fceb16617a1ac31a2a4a4494908e60ee2bc572242521e4379120c44685d08e1ac05e1048117c0823881d8be1ac7885d14c3d42e8e61121cc278b60bd14c218148e62b84a8890ba3182f86b1847f)
x87_h4_2_75)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_77 : ClosedState 86 238 (0x4400000200000000000000, 0x80000000000000003bbaae2000000000000000) :=
(br 72
(k 6 10 0x790710c214cb302898614c3082384f0ae24a3385f8ee2342f9669483140d0560fc2485d0e217e3151b11b1821746282515c7f)
(k 8 18 0x7586f0ea10294815cc305e3f83a83d22620409c5b07f1bc5311506e19c650248810ea0bd150ae19d1d0798611fc771210d62cc0c615c3795e3cd290ee3c825890859086338888430d6484790c707e43c1bc6909a04d07a1c4810b213c348452bc184154670510ae3c83383f102668ee07e2bc7a89209e1dc888710ae1bc1c42495e3cc5b4a44440fc9286b2cc0a21e52506a3b83e85508e08a2b8a624a248378bd0d6204670513cc1022682483f114710338774848882b0491022585b0d62c85f4b40de578f30c319e3cd2d0ee4a808e6f8e207a12c10a4a03f0b67e9251241bc2b0a60d47f2244845c8798a204b2bc338bb18c3cc530cb0630e22d83f0d218a18c278278ae11c17c2b86f1f44095e05607e8785f0b61ac258ee948908cf04f0ce6290d0771ac1ac2d8490c20de2b8fa92848c31a360927e89084b4944a44a861102298948610d614c5d11b0421845f1fc8d))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_78 : ClosedState 86 238 (0x4400008000000000000000, 0x80000000000000003bbaae66c0480000000000) :=
(br 49
(k 7 13 0x17c3581483b86745c858412440cc124699220920fc4b0490d21546711a448124339222244d08d08d2245308d11b2bc2043c89119c208338770f28e92a02f2349181dcf123a1049519423419c9112a46c610178772248e8618f32545b)
(k 8 17 0x1b871066358308331c20fc5b05610c104338a60ce0fd2904d0f20560fc2486b16c278530ce0522f8148c2104910358b613c2987709a20e0ac2d8531842f91212917c10c6501892a13c4085f0ce298929210ce14c6104112219c5b0d907e3591a11d1942d85f09a20411a2a8810ca618254650b617c268329020ee2344a9861851906b0c20471ad071fa16c890449092cc2906b06714c2d88212508e4341f8a61ac218e2228254490e20fc2544888d17c2a8388838711241f8c212a204488ce02f0924a889102234208a61220a4268710e108e4a8b625807659a520c220e1c41b9122340f4451ac3ac1d8710ce2521243383f2344488608e224468960e207e4488d16c69))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_79 : ClosedState 86 238 (0x4400008000000000000000, 0x80000000000000003bbaae66c0080000000000) :=
(br 46
(k 7 15 0xc22d84b12904b19c950948692344881d02488916c3388d2546b08d8d612c488be2522543388910c0ac6f8a605604e4642792232417c951c412c16c468951ac234531dc16c4489108e066388430a63c82f45b03710c2546b07111a2441f8a632844895122112244410e519c63)
x87_h4_2_78)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_80 : ClosedState 86 238 (0x4400008000000000000000, 0x80000000000000003bbaae66c0000000000000) :=
(br 43
(k 6 11 0x16c258330928330769484b2244842591a0c30861e448a524a8898671a21c44887087106a33d212122245301583f092134299222fc3389509522463)
x87_h4_2_79)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_81 : ClosedState 86 238 (0x4400008000000000000000, 0x80000000000000003bbaae26c0000000000000) :=
(br 62
(k 6 12 0x25210c30c4b0a60920842086916c3186b03109e12c318c221612413c6117c0e4278ae03309615c2d8633c40c614d211e219c311210ee1082b8631040ee1e85d0927086384f18489)
x87_h4_2_80)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_82 : ClosedState 86 238 (0x4400008000000000000000, 0x80000000000000003bbaae2680000000000000) :=
(br 54
(k 4 7 0x7907a14c238948530862e85703f25a17463)
x87_h4_2_81)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_83 : ClosedState 86 238 (0x4400008000000000000000, 0x80000000000000003bbaae2280000000000000) :=
(br 58
(k 5 12 0x4305d0c208e368670e20fc2b8a60ec2581984b0e22d83b91b1c217463)
x87_h4_2_82)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_84 : ClosedState 86 238 (0x4400000000000000000000, 0x80000000000000003bbaae2280000000000000) :=
(br 63
x87_h4_2_83
(k 8 20 0x2e87105d0962985f0b20b23185707e3c84842783f0d215c188810b22983b12d03e1e46b0c60632dc431841649382c8f2184550258572cc0ba1c4af4a45b05da4242c5e89089e06616d1f08116410c2f0bf0120741e51f0811646b19c4849686b04b0b21ad2521e0c61ac3312917c4b43186b19c1e43386b13c4943192702996e43c790ce07614c5f15442c9681acb706b0b22a84f112948b64681e446986344234368790c6334b70b90da4645d8cd08c8d61d43195e9292a1a212c3388886718c19c530632323883185ea4e3d412a298f2928358258a20cc2386f84085714c1b4258523c82b88116c0fc1ac670e23284086500a2fa520d617c10c358531e417c408b60623282d8530d628a3a1250e25f8929171e4074388790c62d83887919521059a4a14c2ec2585b0a6948d91d21ac3185f23491))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2_85 : ClosedState 86 238 (0x4400000000000000000000, 0x80000000000000003bbaae2200000000000000) :=
(br 55
(k 8 15 0xfe9487701d4af4b43f8960f2064530b30fe2d830c7f0ee06e1445b1be1b46307f11f0fe2d8d622e204388490710762542c9111e445c6112119c2d84703583d1764842c8f20d618c218c216c7704b43ca52464b318612c13c1d81f8fa20453027a4a12c2985d1ac0fc8f8b6096204631fc8904a8a641c1b8908950f23182244a8c70ca40caf0530c22244d1b21ac104968890a619c5b0c1242348fe0cf12a01a949251e41e4448928811f42b8b63b91a09082b8a608612c892bd2d04b0654847f0770be1fc3888916c49c7d8e111a3188b86308122e2547f1ac91)
x87_h4_2_84)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_2 : ClosedState 86 238 (0x4400000000000000000000, 0x80000000000000001380000000000000000000) :=
(br 85
(br 77
(k 8 22 0x3325c6089901892e1841b86d1ec18c28819c310d607a19ca72644b8538390d63687b0de18a1845d1e41442c8690630ba1447906d1ec1ec3c8df0b24c8e60ce06613c2e87912e1041d857077265131fc0a206e1bc990ce1ec79029c951e43d8da0f21ec7306725c3f8ea06f0ee879231231323fc730410963687f2364083289907b0fe1646d07f2043a91e0750a21643892e09e10c4b8da0ea3f8718810b22545b05d19614c7921c25c898751f419c0ec2887d0ce3c8732343342e85b0cd02e1d47f00f0420746f8170fe398668751b49303699a4148983b0fa22621c932140ce3c824c6709e3681e8df19a3f83f8490fa1d47307521483)
(br 75
(k 8 17 0x2882c8de2443f84a8da1161c4d507f0ea1c4398791a41fc4784787f35429c478d24c81e43287131445c458ce1961343b03b0ac22c991ec09a208611321b45305110b194388750f21a43d8298da0ce22c3c8610da384991dc1d4358710ca08a3b86d86d0de1d4388a71a49312709514e85824c2b0423283a8790e61781d04d14c324398f62b88f8590651b4458348a70750c23f8731dc1845308b0ee228248792643dc5705b0da0dc398f60da478fa09e0e69283d87138c1f84905343c1e44889517c1f43889124c24c488fe1c63dc1589129c1fc3b91e22c8d08d1160fa3d8630da11a18c368ee4289182c8411ec6a8358ae08614c3991a08614c498fa1c415c3587525487)
(br 73
(k 7 14 0x1d421c3a83a87719cbb03d0e2124668598771541d43890e3f88887f0ba1dc6d0670da3040383686508e15c288420b4084328fe30821c3ba3a15c4c88e86529c1dc6b0a70ee348891cc11c2584a8ba1843986d0ee1f40b21843682d03c2894e0fa449161160721047f02b1841a4732340dc2b88f1da42434c379121f43688b14e11629c6991a4284388523a4441081d0990de1348303b0c62347106311a3584591229c91)
(br 67
(k 8 19 0x12c1241c9021d44582f8650aa08e3a8fe17e1fc0aca707f1140840e8de3683682ca3a1242b87b1cc09e1cc6d05109229c8b0751fc5d0750451fc3986d0550e6538e20de14c458310314740dc458f614e1ec2c8711cc154388ae1ca1c4770490fe3945d1e431c0e4388fe0be4587c8f23e8738410ce4741043c8f607222c7d03b0da1f4a70550fe1c4572141dc3385d0d61cc214710590a63c85f0791fc1fc7d106022246428710fe1b23c94e4683f89087f49c20d0b0de02e4581cc111065392211a2ec488731c229c3b48b0da4a85f84506b1222980b5250563787d0570ca1ec3387d0861ac8d06b0720ec488fe2121fc3787d1e4194378531cc1e44882b0e6538b61231b412c910a70a72348523c14c3783705314e1bc7304f0aa15c3985d0e23f829871212488378a716c89)
x87_h4_2_4))))
(br 77
(br 83
(k 8 18 0x2646119a1b419c908730aa0ca1d42c86d0d24b8ee03125c0c4670aa1cc6686d1ec1444b8690ba0e2464198632643d87c87b132378f20ce3941e8790da25c278368de3e82543f0a609909c108950da8c8d11ba0d21e41884d1ce3d814c9507613c71845075132368de3f812c7f09e1cc3682c83d12a3c9052041e43586f90f1d44086d0fe1f48b01e91606a1d41e84b1fc3685507f1921f47921c21c1e9050a212e1f5190510ea1f47907b1cc850870e2204328690c50c637c6d05b11620436a3e1f43848b8450d23f82a8de0f24c8751171a20a4378111cc0fa4583c8ee0821e47509a4290621207a4581e8b61841243e86b07a3385501886912e6d83e86b10e8989506b0fa908671e41444390a10a4191a03681e0744198202c1bc0e8dd1cc0ea4188d21493)
(br 66
(k 8 23 0x16c710288ee1c42d8411841dc6c8ae0971c42d8aa0822c82883b17c22c1445723a0ec750770b215c9087518c1441c8388ae08e2083109711a0c46106109a18c2b8b23386d85f05b15c2088f88f0ea0f4468ce3480fc318872348683389708216c6107511c0e41088b0671842c8ee358738144cf1c42c86b06b19c7906710e0c219c5909e10e2985b0611c41dc288430a616c4503108e3486b0ae1923ac631f41042d8cd0ee13c2388712e0ee25c238d6368358810ae2261a44b8430f28090b0670f225c751ec2ec818d90ef15c3342789a0861643884705a3583187b1d4730908da0ac2083484719c3e8fe1b606e6682ba4223e35c0e8ce2263a80e8450da35905039092144870750923186981d1649300f26da022ec45a1a4843f89309a0761dc458ea11a37c6308b1f483)
(br 65
(k 8 24 0x4385b0ce11c4c84c85110e16c0941c8c61541fc671e417613c4985f2644b8790c62e80e47904f22c1e45509319c1e49183909a4b8678fe3281dc790ce06517c248fe23e4b8d20721243146783709e25c5108a1a42e89310d0961444717a0ce13c4589718c1248705347c6d06d12e1543f83386d12e1fcfb05b0fe8f8808632647104ba2217448c5106512e9283903f0ca1fc6910f0fe37c2e8931243885b8770c64c8ea0a21242641486909211c7f0490e2264348ce0921a46d1bc22c3f8d907f0f41584f04709e3688982b9c6174971f40571dc3f89748c3f49285736c3781284d132388e60410621a49704b9621d4498da12a264438aa1e47b0498ce19e2d85510d08e3991a0be21c3b82f8e706e13c8b10f04a0dc1e84f10e3c8378378ea1f4278870963686d8348991dc1f4711cc81)
(br 73
(k 7 16 0x925e8310710ba4a8b32361dc7f0128be33417c6688d06a188750990ca1643486b0de18c468751246701f52119a44c4a8651fc234608990d21ac4787b19c9389e0fa1dc9383e9270ce1ec388953041dc4c83107b132278951fc6101fd2708e2543887548c188648961dc48c264471844686e88d174550f10ba11e6983a8fe0ca1ac478753341643484912a1c4bb08f1fe4c8e60e7334289210ca2420bc6f0b20621dc670671d46d)
(br 57
(k 8 17 0x11e5c8c24ac174790970d63484a8490610921bc8b0ea0ba25c7706d0de33c8f0330de3ca460db38c368950a44844783d08d19c23c648fa12e3a85d0f20971e4234610522063492a3184b8e117a1ac2dc4b8fa3880de4587925c3b8c907719c2b82b83316e18c378fa23c5908f1a2116198630fa1e41dc7126405e388691321fa2c82c8750ba1946d0f20c62643a92a3d83186d0fa1fe1443788d13c0bc459b60e21dc8b99a1321286d88d1ac3c83187b0ae1bc950331d42c9020e20a48b87a8c719a2f47b07b1bc7f)
x87_h4_2_12)))))
(br 83
(br 73
(k 8 19 0x1b21643107a154248418750aa1246317a40c0f43287511a2792e1820d22543a8af46c46c218af25c6106f0ba20c3a8770490d620c4799a2bc4b8578971c41844b8f636811e2642c8630163084f0aa578974b409e6d8bd0b20ea318950650f61844686f0e21d41847725c6086d19c17c3e89505f09616c3d8710c21f46d02103a9188e865144474248b112a264348650ee1c46b12d2123643290e11e2643d9123983d835863254328328ce1cc254318af1b449c2d8370921b47d0af0ca39c1f84f0fa3a82a9124581a86792e06a12c3688920c5f8688f911e268338690d623c8d05115c3783d8c31123e88721417c1bc32899106689030e6164144468390aa1ac770138be3181dc5f19a3542b8651b4144328590d61b4399160aa1c4818490721644c90e1ae11c2c86322491)
(br 76
(k 8 22 0x23c968ea2040e89119c4b86483d1ba0a4288650e123c2d8970692447307510219c2d8da0c616c398971c44647c839a420e61849106316c7f12d0ce11c278488471fc3983687315c1fc710711a416c328971d46b0430e614432c970bf0a22985b11b1021fc488d63b81ac408920f40e4408c71b47d0970ce1fc194298e611e2a8908611b4184910b61ca358de0fe4b41f8670ee0d610c388650c68e831843092194398330a60e6358d20a67c8318ae1b623a108b63c825c8e8330de19461017811184188ce0c23981c87f08e1bc328da0891cc188430c22a8154f70e632c968311e44841c8b90da0a4108b63d818c3d8fe07a11c2886f1cc1cc3f82116c3343987f0ee3646d0db0721c4790ff05a09c108112441ec3691e4381ccdf06e0ea0845b0711fc248318771021d47907324483)
(br 71
(k 8 19 0x1743282e82e9221947f0d90b61441fc4b8ca4183f89103a254670489863986a8651861fc1fc450c60c22b8731b40c68c9290b620c12c318e62546901d8830ce14496915124444458da1ea39c1f8290ca25c968c208217c1985112e2a8ea09534c3283291620c4141e8510ca369020e60c42042b1823d84b42d8310923f8551061ec5791a0e61444185b0ce102368419223783048a8fe0fe2d87306119c1849704f0e6184208da4b47d12d0be12c2d8258411ac618618d31b64686186b11a348458b21863990a08324410c318da214398f321c2342e87d0d219c378811b6056364308c603a03a2f88d0562d8870f605110e1587d1cc424428cd1d489)
(br 67
x87_h4_2_13
(br 65
(k 8 22 0x2492e214214571d412c0d4970ba3481d85712e134458490822a89185109a0923548b0459720ec2486909a4b8da0312e4168510ae1240c63b86d0ae4b8e205d22c369251aa41c388ca0ca22c3482b90a3384b83291610a248e508b0b613c328da0621b46305718618c671f41243a8650e70821542e8750ca4589685705a428d60a212445c8b0f325c348e60e61a4248de0a21dc4585d12e12e3886304b8e618c1b8ae3c84286d84d116198c50694143784104d096194208a20f2194028410a21bc6307f0de33c6b2444940a42090b0c64587120419c378570a214c0b414a3e0a61fc470490f22446321a1d419c3f873122348728631f611c3f8aa2048910b0fa45c6d85c81105a1e42b90a21e16c891ec124458810fe25a21438a1a1ca3e8488851ac8d)
x87_h4_2_19)))))
(br 75
(br 76
(k 8 23 0x2a8491220ec2787b19415c268931b41ec368b61841ec368610b21746308312308e3291d0a623c23c6d19c474338be23a1b42987b1ac0c63d8611a40943687b1110be23d030670b224c2f86b0f68b81298e08624d151f41ec3585f0c61b423c3d8931847f0e60f60ba3e83d91e1342c86d0be1ac1ec650650e617c6904f0ca2b8ea0e624c3488e9a244485822c930e68b8348750ca418358931fc7d82445f03a3187d86b12618c591dc1961cc6b08e17c1ec530ca23a20c6907f0da1ac630690fe3b83307d15c791050d648c2688f0be0c61cc650a603a45c318ee1d224c691bc31c268750c239424c630cf0de18c3d8931dc71)
(br 73
(k 8 22 0x17409e4285d11a0ba11c468fa2f817c249062442e88d18c11a13c3d87f1f46105d0c2234670248fa17c690d10c22446d8670d22343e83e87609e21cbd0f60a637c468c60c2458ca05f08d1842b8fa21c33863067194348b222e104288550ba244348458ca1162c83e91a0ca14c2e8610d2234631ac1f41ac49052164288610d22443344887f10e1f4651bc08518c859de4347109583b1221446508d17c2f4488d60d6348710bf1f47312706533c8883587d0e2398610ba1e642d0d06522c6d07110d4743d8731030b2328328731a47506110b144388390610721c52305f0d61543a8d219c19c63033a063fc5906720c77)
(br 62
(k 8 21 0x2c8b1031c61ec11c5b0a63082e88d18a0a230a4208b11a30a1a11e1923385f0b6116234530f61282585111a1ed170ff1b613c164451e60660fc690f62184583da2e4348310322e20c2984321a438424691aa0ec3d88b11a116228771ac1821842ca3a1ec096184bd1b631c278591a4164288ee3a82985b1060ca3a8610ee3f82487b0820d628871833184484590298c22ec3f8d218a1dc4587f1e46d03b0a632c1d51107711a35846a320d23d8de10d0fe2981887507e14c348f616c358369063884341f91a1d41c4450a21b6124388d60ee234458a61bc11a308710a63d8831cc1ee1a435921226848330c20762fc908a610c1ec730259163442283289e4181d84f0f61c4348591d457)
x87_h4_2_26)))
(br 73
(br 66
(k 8 23 0x17c2388f09e3483f04b08e15412c1d8be13c7502708e0be448c204f0fe6781d07e09e1fc7516c33c238e205b1d42f86109e2682244187133c1a84707f03a1d44d18c1fc7083490b1b6478ae0c208a13c1389a09e4a42f9fe1062243f0ae3381383708f1a4488678471c42b8671642f409c2b84705b23c4503a0ce8a8478239662245e87608d17c3a91d1123181585b13c6f04497a07a2c8630e21bc278698672342342d8d30ce308d619e42c2b86f1863684681b9121c40dc6b2464741ac3f8ae04d23c378ce3982f82703a0fe1b82481986b17c5722a0be238fa0670e65782708e1fc48c448af17c5f8570468be2242244709a20c358de1f47b03e95e37c2784d0df1ae3bc6f0ce4584784d0fe22c4248e88f17c2c86b1091161fc7d0f11c487)
(br 67
(k 8 19 0x238550951321642e8288591323290f22c0820e4248550ca1890d0b2264132254cb21a23c630631746d0af1a21545d85d87d18c2648b16c2642484b0da11c2984d0aa12a17c3186d1743a88385d1947f03f86d086938951721aa1945d0b21d46708b95e4484484ca2e1fc2d8458530fe328858ee1121fc6f09918c688318ba1120d42583119c9104f11e1b44a88903708a22d170953442443b88912a318479da1fc1dc329323981242f92215e2a83787d46c2450f0b921e1b4670cf0963247f0991cc71)
(br 56
(k 8 19 0xee038d304b0be194968620530be598bd0d618c4924206e18c3b8861764844b40e8632445b04a84b4b46088a8bd0de4887715408a0ec9122a4842244a8aa46c3b8c1184254138630650c42548d037912234318c20be43c468ee33820c3086233c15c288ba0c61845f0ce1be3044c8ee36812a5fa3e3142a86913206e18446891132358e60990aa2d84c86f2364842a8c20721bc328ce3a837c1286f0c24884302908e2a81ac910ea2484c8df11a2d8488ce0b60ec828511b41547a8e62c85c8310da2540c436895174308338ee04e0ec3b93221a1a44c8e63f817c6d0310da12c7f02d86b1240386d06617c3f8c21cc7d)
x87_h4_2_31)))
(br 76
(br 65
(k 8 18 0x908b70920721ec328be0e21941c84d0ce0821ec248ae0923183484d0ce1542486517c0be5983b11e13c318d609e2e92212106e17c911a619c2782d0ca1ec0ee388860ce1dd250430f64844090e3c80942688748413c6b0ea10e49c8916c1d40fc2d838a3e448770bb10e13c530de0711dc299221944786986711e194378d239813c5d0921d423cd108209e2243186f48413c318770f24889084f0ea2245b0910c63583b8e23f8448d90750d61bc3f09a09a225110620f21943a8891be2d8328890ea1e46f8ee0ee6582544898642c328890ae2e81f84d06216c3b8be08e1746f89118c8b)
x87_h4_2_37)
(br 69
(br 66
(k 8 16 0x2886d0ce0f20c43090b0a23b814c2d85737c159250470b62a9090c64480ec128510ce9482b83f1de3b81d8670ae4481dd2d0ae21c4686708d1444f164246178610510ce1644d0ae086484871ce08e154318572245f08910e0d4208670f20571e42a8631925788d0571bc0de91905112154318be358224590920da1484703085918c258571e41981f85f34c1860cc2b8f234c510b63e8318339ba0ce364369ce3342042586335c14c31a0a08e3dc1786b24e334d302f1121843e8674241b21846d0ae0a22042388919c6f0d706e12c828b64782a86b0248c61d4af04b08a1342883c8b6234770b10920842085117c0923587d0e618c8f04107e154148211a2304288de053104358478720be23c491b411c8983911a3242887719c83)
(br 67
(k 8 22 0x19c1b45b09118c1b4378488b63b832408819042368950aa244244631ac1b4358920ae16c3386306b1b4510550ae124288468c611a338a61224842a8be09112a8d88d09218c2346706d1ac5904a92212419c368470de2c8770a22e80cc9106b0da15c5109118c29818c1d8531fc2684a8d62482084a8da1ac288770e40e4208530ae2c81a8490b214c5b04888218c2d8490ee1445d11b1222f820859096174670411ec650590de1b42e8650650d61b451095124730770bb0720c62b8ca04a145231b604a10c2b8b20ee06a1ec2e8774845f1e41bc288288ee0ee144530c50820ec288288ae134650530a21dc5d0310a21e45b05319c358778290aa2dc2b90b0410ae248b23a8208358b216e41c318671941ac530be4083c42c8ca0721042c8f7234234470f11922881fc8d1e22d81942988d18c208590963c87888d42c7d)
(br 70
(k 8 17 0x5d4a42890505b01708e2e82b8a23e8174888fa254531050af0b64447d0db14c610178532223e8c603d8ae10c638f20531f44a8ba04f1f44a8c218c5903da5245c408630e61f4638be09e07e2f8730a615c910910393cc1e43f0620be8b8918a203f0aa15c488562c8951dc1c618c289d22548281d88113c3a41b87709e254590330ae2543da260c625428891174650408d30e68b92307e1443189519c0b218c570ce1fc2f8d60ca2543a42b8c51ac134308570d62c83289535c45c2d82525a8286387f15e1642f89518c338de0de0fc2e8650650ba8b82e84109210c328fa0fe3581acc521a19c3ea0a122194218a206f1225786b18c83)
(br 62
(k 8 24 0x3308609e1e42483711e114650418560d41b83f06d1b2478c61061e43686511c0f43c86d0ae1944b0239960da8883f0862984181284318c3c86516c2bc1883f08e13c1e45b1051a2004858c62c81b84711e15c298ba0650ba6187c86518c5b85b8ae398648490f223c13c478c60620fc5788f1642d84791904e14c5d22425a15d211b223c1e84f0e62f80e43d03d09e09c1783f0571642f8f20cc2388891f14412c408510c42d840833096328c209e2bc5b86503f30c11c3184784a034571d40b44185b07e0c2224630470da1944505308e0c62f82087920c5d08f1060fc3e45b12c44c418f71d47f02f91f194188188490824186985d07a1945b19c2dc3c85711b06a1746310605e0dc1f8c709e0ae33a3e112114238608410c22e8fe41c2bc1f85b1062f8d60ba1fc364368fd11e648ee08e23e6988484b2324145b05d0823286487717c7b)
(br 65
x87_h4_2_39
(br 59
(k 8 15 0x8f24e2242c84a86d11219847844831052164f511c1842c8550ba1b43d0430d61842a85708e1ce3cc911230b2368618df1e63a82443308614c951440623a845122186288550b211249c5d0c21b41fc7588f2545b0478a221a1ac8f82b8ea23d1304b49c4885919419a064228912240ba928ed0ae2880d62a82b44c5c8c207b1b48b8910ba1844486b0ae0ae1d4358ca2c8de17a14c1f82c8950aa0d41f8c31442bc1785b0b22544b11f17632c2d8310da1645d1171be47c1ac3f1bc79)
(br 57
(k 8 18 0x11e2685f0aa324890318571d4224550be3e44905707619c591131960aa1d85f0478b23a8a20571642bc3187a0951641a889124254550351442543b03d8ae0fc3182c8a22f8f20f21542284d092144144338b22988885312a1e45d06f16219c4488f03109a2245912911e2f83a85911e2545318445c2b86e86f19c910af0eb1ec2543b0a219c6506f8af1641443c8a60f648c2888917c810650b21e41341f8651442544507920412a2043c95e2b84085717c194488ba358478650ae17c12a2c86b0ca17c4799243c6d)
x87_h4_2_44)))))))
(br 71
(br 65
(k 8 21 0x620f41282b0e510d0621942e8fe4886c8208651fc2686b1b41b4254cd0be12c4686e04d1b43f89e0410da204650a21f43d86b1131342b84084d0da2f85d10c1a42b84a84b09e3286b07f18c13c8106509e10c6d1240be4892307b0c41346c89206e15c2184f12a2345101e9223046915424415c6902b8d21ec3287d2cc0ac3e8178570aa9284918c6d82b87f1343686b16c1243182086947c5892b05f0e41684308d194278268310b60c6349220d212448865464670d312a1b42c4668ca2563e8174c30a64743292203b0b612c488fe1341786b1a4730358430c6488598ce154368de06e0ac2190b0de1ec0c4348e60da278134490621048581584b1a47f0690f62a8ea09496233c6c9014ac6d82f0670e42b84f07d0fe3181b86f1ac2cc3f89a0e611c3f8af19a34c6c8df1d485)
x87_h4_2_51)
(br 67
(br 66
(k 7 13 0x948630b62341fc2da4e24a16e11a248e20ce1ec5b8b20e24a45f125206164770810ae8588a0c61143886b0dc1641642d85f3448488587f1c42902b10b0f21ac710aa0e4238858e118c3ec3587b1fc468a608d12c1583b0468963b86b0b60d63184686b14c2f8731bc0f62784704314419c3587f14c42c2887f1f231810cb31c614c3587b17c344358ee0a21245b02f0a610c5903915c7d)
x87_h4_2_60)
(br 65
(br 62
(k 6 14 0x188bb04e3041d8450db0766c89284740436c248670be948288670ae08e358721964342884b07611c2b8c613c1bc2486510b0c63f81bc730fe2787784f0c63386986507f13c248b646875)
(br 66
(k 8 20 0x1145988903988a6c8398188e222423a020e217c378bd06f08622a5204b1fc2b83988917c1fc2b8de1382181f0530441787f0923682484707f12c2a85708d16c14c2b8de0923687616612c2889484684e1146907f08e368720a61cc2a85b0ae17c2241d8de0e61b43f88911c4d0d111a27830cb711201c1784f20a0dc4ac3f8911123782701796e09c2fa4a09a2389289108e2b8c60470865c81f076134448571231cc6706f04e1862bc3716e0e609c2f8f74944942246f0be1fc4711d08e1fc571d418c2443382749c1d89288d1251122343f8c64644506e11a3947b8de3581c8b71222342345307108a11c2688918c3dc4b0891bc2dc6786f05a18c5108d13c244288391122b82b83d09a1142581c91a144448b60a22442b8be0ea0e4378510763681a84d11a338ee1121dc8f8b30761ac2dc5786b0aa1346303b1d43841f87515c7b01b919224738410c31be3888484709e17c319250e21483b84f14c79)
x87_h4_2_70))
(br 66
x87_h4_2_74
(br 61
x87_h4_2_76
(br 57
x87_h4_2_77
x87_h4_2_85)))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2⟩ h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x4400000000000000000000 := by
    rw [show (0x4400000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 86) (Nat.shiftLeft 1 82)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd2))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000001380000000000000000000 := by
    rw [show (0x80000000000000001380000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 151) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))
  exact x87_h4_2 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2.result
