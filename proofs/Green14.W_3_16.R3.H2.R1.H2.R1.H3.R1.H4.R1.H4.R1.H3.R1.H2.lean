import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2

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
private theorem x87_h2_0 : ClosedState 86 238 (0x6300000000000000000000, 0x80000000000000001040800000000000000000) :=
(br 70
(k 7 15 0xe61ec118db03b0c68880c82d0463885d0e51e24083f8730c64283f8278450462486920c13c19c192441143082f07f0641192604d1060c82f05a08c2f81188131c3f86322c1fc628458a642c0647d21c1026384f0191fc89)
(k 8 19 0x1e83587f0646508a08c1fc4d0ba0460643f8da1d41dc318751f41b42e8710cf3141dd0b0610ea3e90608315418c750ba0fe0cc1882b1b417c7d2244642386308a184464408ee1fc08c1588108a11c3a82f0323783c86334c114448630ee3e90a08108e7e8c508a1fa1dc7d0ff0be858408d522217c7f21c45c0dc308e60c60dc378d11dc3a87b8610c63e83390219e1f43b91221600c3e87118a4392601e09a388258511b41342f8550c2378790ba0e23e8499020f20e428855126174308ae0da2c82a86d0fa318388510be324408ca0ba0fe3687d20c2fc218810fa0ae2040f2141fc6488309a0da1f40f22417c6a90507d1dc8722c22c378458fa37c928fd06d08b1f44388508c91))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_1 : ClosedState 86 238 (0x6300000000000000000000, 0x80000000000000001040000000000000000000) :=
(br 71
(k 6 17 0x790de1b44087504f1940f4408ee0ee204850328ee1bc3c8810ea0f43683b8812140ec4086d20c0f08121610a368462443148590e23e0ec408590c6468648db1021342f91208945c6b8158da41c328178232148b)
x87_h2_0)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_2 : ClosedState 86 238 (0x6300000000000000000000, 0x80000000000000001000000000000000000000) :=
(br 78
(k 7 16 0x1ac338631f43987501d92617c388ee1e43d8728d720a09a228752041148586f0e61ee19c3b8191f47f0d120c464398e10771f4850228550ca2140f22c42c2a86f0fa22c6287f0c90be20c8887f03c870398591067b9032020b47e81f40f3e489)
x87_h2_1)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_3 : ClosedState 86 238 (0x4300020000000000000000, 0x80000000000000003000080000000000000000) :=
(br 71
(k 5 8 0x28962958688db0e6468608530c21b46f08d23e0ec368d204e0c42284f0da3a89386f16a1d481)
(k 8 20 0x6108a14c0e92e16c1444d82b84b0be9291f03c89d15c288d60a61143b87e0c23f96205333c6387712e0ee15c710fe3142c43087745c14c4b9363a80ec1386d24e06d4345333c8787115e19e15c5f0571fc07e678570fe3a88f85f0fe1d49b1a41dc38c4e91f24a244530b51a41388a92504e3580e89d05a09c278fe09d1b41384f0ee4d81384513a0d65882a8ee26c751bc07133cc104e0f43b81f8850ba7386f05217a3946886d21e4b83b8971361b4691ec0be25c8f8f60662c425c7b17431c4e8de0fe0dc1c8711361bc690271ee25c751f417a36c588de4584847295e13c22c670be04e3782b86f31c31c3381d1ee15c5d91f1a405f0de6c87344c448691ac1cc838570963f91a09608e0dc1f95e0690f26784315c4548287513c2bc7b0b524a0e4468710a622c6712d22a2343a8468ce3783489b07e2bc2746f1dc81))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_4 : ClosedState 86 238 (0x4300020000000000000000, 0x80000000000000003000000000000000000000) :=
(br 67
(k 6 10 0x23e1d44687713a23e0640e8f70ee08240a4e0f68583e44305e0e4728d90ea0ce1549d1f42f4348751820ea3b8271022746f)
x87_h2_3)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_5 : ClosedState 86 238 (0x4300040000000000000000, 0x80000000000000003029024000000000000000) :=
(br 67
(k 6 14 0x178858e3194318570650f22c82b88f16c1bc3c8be1021442185f0ae3882a85b0ae3b88c88d0de398738330de3a8208dd1ec11a969170761bc7f)
(k 8 19 0x1fc288e223c0dc1682b8e21543f88918c11615c25847204318da0c6184204218da2d83f81b85518c2584f07f15c2048b06316c6503f91a1b4318be02d08611c810aa05a17c2585518c3c48d0b63588484b09e17c11a2c86d0be3f82585f0571546301511a3585b1d43741042386a33c184279fe06422c8f08615c3fc478a211603c1284b0c62f8458408a64642f8da0a217c4789d1163dc2782085f1b4650fe3783742d8ea18c0f43689d4940fc2b90221618c5103a85711e274530d62046f1dc0c62342a8314b43143a93a0fe1b46f1cc38c398358650c606544cc909a164810610af0fe409130e6918398523740ae929130e67f82b8cf12c02a2350908e12c2d8be09a0bc2386b2063fc918290270ee2f8de3d812c2b8af13a1dc399024942c46305310213a319191d42c42f84b0e63785886f1ec79))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_6 : ClosedState 86 238 (0x4300040000000000000000, 0x80000000000000003029020000000000000000) :=
(br 62
(k 4 6 0xe8c6196494871861ec11c3b8e12221c46f)
x87_h2_5)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_7 : ClosedState 86 238 (0x4300040000000000000000, 0x80000000000000003009020000000000000000) :=
(br 77
(k 5 10 0x1440d4218510da408288e1464928408c918621c2d8e11d42046185f1923d88787306611c2a8d321216c8d)
x87_h2_6)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_8 : ClosedState 86 238 (0x4300040000000000000000, 0x80000000000000003008020000000000000000) :=
(br 72
(k 4 7 0x3986b2343d8db0f90a24386f)
x87_h2_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_9 : ClosedState 86 238 (0x4300080000000000000000, 0x80000000000000003009460000000000000000) :=
(br 63
(k 6 12 0x7112c472261ea1a43e8792f4354670471aa39c450268930e2238d516422c6a85e0de19c3e8690e24d810c7d0821a45f07d0aa1a43f44d8f51bc75)
(k 8 18 0x552744d86305b0ce08b2747a89318c810cd0b216c4082a8590b64e8651dc05d13684a460ba0cc551e42743c83ba3249c0a49385f16c1584e8771ee2a8628f518c0f4279363481343184f0ee114498498be1262c8ca09227481127232348338411e46f0811ea49c198410b60f20b42e8de11911c0e82b1a423c448790a2174274691543142b8c6398408931f21148c9090813d43e45b02d1ce3d42185b26c3d4198c51a47503d0ba0b439c450e71540b42a8e70cc06c178931942f8158931dc4a44702198a49c158d206709215434a4e0cc7e8ae0ae4d86682f08e0b42e8e60ae0cc791c43fc3385d1231d448c4b02924c378278750aa18c37a2205e40c1c84d8ea364498e20861c40c85d0de0060644717c7d0ff21216c2684d9ba0ca16c2086944c33c6b8330d22f83c44f0d210c3c8731c47b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_10 : ClosedState 86 238 (0x4300080000000000000000, 0x80000000000000003009060000000000000000) :=
(br 70
(k 5 13 0xb619c1f4650be18c3d84707b17411c2b8331c445c3e8de0aa1bc248d206611c7f11f06216c73)
x87_h2_9)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_11 : ClosedState 86 238 (0x4300080000000000000000, 0x80000000000000003008060000000000000000) :=
(br 72
(k 6 14 0x330ae1dc3383c8b62221446306717c144338ca234348218930ee4142b85d0d2388788e313a378468e60a21a47b)
x87_h2_10)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_12 : ClosedState 86 238 (0x4300000000000000000000, 0x800000000000000030292e7980800000000000) :=
(br 63
(k 7 16 0x4984d09648c24c6112312639c650c90ae1348b91124623c258931a40824692904d2042984081503a1340746916414c4688f1263282688d2246304b11a15433c258d211a23c631ac11a1a49310211e3182d1cc1ce4089586518c13c478d20ce498498b2368678e706d19e1cc8108d18c474349263a80fc478d21cc10c2a8591120cc630891ac24c650da09314c2c8651d49d)
(k 8 14 0x12614c2d8db09308e4446b02792610c3241c88d076072274469263389185d1261341d8448471264e8d605b23c08e2184f1ac2981f84b0ae24c67194811150b223a3846b0c7166224670671032d48108116c14c2586b0b61a49306b0b61a4498ca06923c204339261ac7e93a3a89482ec4907a0ba2341e9260c449c0a853274810448590622b8478862041644793a24c7501b02a16c16c7519409e0c48111211e4e89308911c1548d1ac630464471fa3848108f0b6274408e11d40cc2d88105b1d4930af096096448550c51c216c7508f27423c9318c6d03f12d1820dc8d85523c14424c478d209e3191203f11e24c690b64684482898624c23c498c623832c5f91224c5704699248c18c9319c2bc618708c6134499020d218c23c238570ce498339020c623c8927473))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_13 : ClosedState 86 238 (0x4300000000000000000000, 0x800000000000000030292e7900800000000000) :=
(br 55
(k 7 13 0xda18c138590c246413465047867082368611150a63a8338751949302084e194278631190321845905511c3c41288f14c8d02691e3dc7e92701d0b21848d1a409a478128612346b08d86924c9483486d1264e8fe1274b47386704d27481)
x87_h2_12)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_14 : ClosedState 86 238 (0x4300000000000000000000, 0x800000000000000030292e7800800000000000) :=
(br 56
(k 7 15 0x4b02b892064128611bc0b42b8d624e0742b8650ea2521d46b04d11a1d46f0708de19c9d1b64083787524c0a2328570371861a42591a24c6303308e16c4089324e1543289d1cc0963f48c8930e6384811b40ea6786d0ca1c63c43692619e0d23a8572747f)
x87_h2_13)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_15 : ClosedState 86 238 (0x4300000000000000000000, 0x800000000000000030292e7800000000000000) :=
(br 47
(k 6 11 0x24c478478d22742d8ea0672343289d1c423c4e81d46509a2d8e612d0c64688f1bc08a0e41992612c2345707527424c3682302a0646904781e014198c63f81ac3f88e04d11c8e8331a424c2680516c89)
x87_h2_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_16 : ClosedState 86 238 (0x4300000000000000000000, 0x800000000000000030290e7800000000000000) :=
(br 69
(k 8 16 0x4989d0551121262c8fe05713a738631262121647f09a338408468ae144268930c609a2e8938b20ba4e8d61231ac2d8be1ea1ac2a89d0a2174448931842048984b0ba24c2f8ca02b0fe1942b90217a1941485f18c2582d9260c6194238a21b617c148591262e8da0b21543088f0c51620923f8931b417c5e84d1263289390219a184408651ea4e8de07646c2e88d8de0fe219290a21021acc70931940bc4987f1b41945f0c70960b4630c30961443189327471)
x87_h2_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_17 : ClosedState 86 238 (0x4300000000000000000000, 0x800000000000000030290e7000000000000000) :=
(br 59
(k 7 17 0x1161c52b24a588398470c20c28e865066384389261160e2194369262249d0550932243289d0e2318498478c611e2b8650329262249d0e2348478af0461841849d0e20bc274308b2126328691bc1128e85b06113a05a154930ca3786d865112348be05f0da0a4388590c21a4931ce13a17c448c63f85786911d0be1a4199121a61547086324c4e8710c91fc7503d01e09c13c188ba19a1282d08a0fc3a86f02d0d20f46509327481)
x87_h2_16)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_18 : ClosedState 86 238 (0x4300000000000000000000, 0x800000000000000030290e6000000000000000) :=
(br 60
(k 7 13 0x2f91e1fc0fe8e9090b6408478db0be14c2d8d21022742744718a2246707f0350da0ec859020fe1840e889274630890b61622386303b09a23c690fe35847c810611120f42a8ba0b21042582d07a1542e85b18c8b07505a0d44789d09a17c30c179163fc6f11f0d61fc2b8e20d60ae448711fa20473)
x87_h2_17)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_19 : ClosedState 86 238 (0x6140000000000000000000, 0x80000000000000001280280000000000000000) :=
(br 65
(k 5 6 0x23217c3782e87533c26c1bcc51fc344768450a61bc77)
(k 8 19 0x6104b06a4082b82f07e17c7d0238fa0be16c8126c16c3e89107d03a338d60191da5b86b2321264d8ea1ee1b42f8750c20be1d49b0ba3c8318238bf1ee3590a0471f4498750c22443c82390a1746f04087d07e5b82c8be0d21f45712524409e4089119c1a44987d0322446f0f204305e408ed0ae428e61c21d61b90b1150663e87903f20e15c328713342043e8591cc164388650e61d42b90a26c3dc7087113611c6f03108e1cc3492207d32c188e10e63dc6b1fc34c0ec2586b24c198690492cc215290a61c217c348ff18c4947283b0be3847d1020c21f4730f220a1ac3c81d01a3e49b0211021e44d8ba3b82586d12218c3c83f84712213c1f8571ac1fc1f85709e2147306b17c0542284b0ba45c428de0ba12c378811dc890898232dc1783f0ce15c0bc3a8fe17c388178d70be08e1cc3e8ce4082f8470ae19c5d03522e0ba338368ca2146f0530e24a42f8631dc7b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_20 : ClosedState 86 238 (0x6140000000000000000000, 0x80000000000000001280080000000000000000) :=
(br 69
(k 5 10 0x1f81b85d17c2782e8ae1f60d43085d19c31c2e85f08e37813c2e8be0ec388ee18e3f883)
x87_h2_19)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_21 : ClosedState 86 238 (0x6140000000000000000000, 0x80000000000000001280000000000000000000) :=
(br 67
(k 6 16 0x8880d4e522e204689261e4619030961022e8408310f2398858791363b81e43786b2442d9150fe09e1dc731e240c8910b22e1543787d1364183b8eb1e21748b)
x87_h2_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_22 : ClosedState 86 238 (0x6100200000000000000000, 0x800000000000000012c0080000000000000000) :=
(br 66
(k 5 10 0x3b10622620c391121be2344d0da05e2341c8831842184484487e0840a87d0de528294831da1bc57)
(k 8 23 0xbe10c8d0fe11a0bc40a2e0e21f85907383f1c41c85915441c8b87b10210c5d0da18424c3983988d12c24c5d1941261fd1707e0ca8393207b0da2f84f05f1fc12c2e87f19c4d05f0aa3241d81f87b174269120490aa8b8e70ee18410c3084d1b41743087f0ee3284084b0ba184268ce41c8f0369ee47c1c44ca2a0e62651707b09609a398c319c11e8f8c71ee3b8de09a0963687a8ba1543283707f4542643f88f1dc790f50ca0c224c4484d20e23c3f053015224e710b11e1dc1e48908a3794a07b0ba3b81d85f11c0ec648710963f8228631020bc671070a617ca51f40ec2884d0d70ee0ec9306d0f2808db1210722c45f13211a1cc3b86d0fa2584781517446c2e81d8ce2643b88f1bc57024d290fa5981c8890d715c338a641c1fc44a2623c23c3b06f25219c2f85311e37c1d8a248839844a0e06f0fe638e214c2e83f846a36304838ce26441c3091e0673dc4786f29483))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_23 : ClosedState 86 238 (0x6100200000000000000000, 0x800000000000000012c0000000000000000000) :=
(br 67
(k 5 14 0x4b10219c378488e61c43c8258fa1741748d0c70e63b88b84d1265283e84994a1e42e8ae05e15c85)
x87_h2_22)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_24 : ClosedState 86 238 (0x6100000000000000000000, 0x800000000000000012e1be1000080000000000) :=
(br 61
(k 5 11 0x2043682f88d1d61a41d49909911a528fe1322d81b452877264610d30a50ce18c4091a264730a50ee19cc1)
(k 8 16 0x3e88d4848d8338713040dc408670ba13c3a8da18e2641ca3048d126338728c113224c368b61846b08d11f1a43344d0ca1022288083909619c3dc931f40fc3387b926334610eb2263d4408ea0fa1845b8811c412c1b8451261f4308da0721a41e86709224a41c2791a0ce11c932940fa678cb1090ea888154bf11c0c43504306a11ca506d1844848d2647f0fd0d219c3083e8c30c51ca1f4f722e0fe1a90204989218c7d23214c11c5b8671848d01d0fa18c1f4930da1640c4811d424c4684f09319c5d0cd0620f40bc3584f0ca1848d08d24c2345329424c5b88d08e12633881264730c114a19c45c238671cc1fccd0c7176124668248ce4082d86109319c398528490c21cc7f2646f1070b2194388611250e2368928650e21846703722e39841c338fe1261a4298191cc2d91a2041e21d42b06d16c3087326477))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_25 : ClosedState 86 238 (0x6100000000000000000000, 0x800000000000000012e1be0000080000000000) :=
(br 60
(k 6 15 0x590b618c2f8670961dc35c2f84b1b43343f87313442c3d0ba0fe3a87e91916e14c18c3f8de5281b9a61c61ec37c6b0a51841f46f06b0fe3b8768e60de2e82e87316c99)
x87_h2_24)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_26 : ClosedState 86 238 (0x6100000000000000000000, 0x800000000000000012e1ae0000080000000000) :=
(br 68
(k 8 18 0x1a43e8770de22610c5f099192234888aa0d21644084d07a1544b06b0920c43b86f0c60862a8bf29416e11c1784f0de3a83d0771022484d0aa0c617c2691a09e2584c87b07b0c413c491090342a94a3983983987d14a3f81d87e14a2f8528de0aa3b8b60de0fc2388b8be1ac4944c8ee1326381bd1723e3f8da1ee3043983b87a0e62a8295211ee3f8c701a8d20fc258450ba2646d18423e45c6f0d60de3d85d01a84f0b2378530ba1eca50a51841d48b8888530f6528e61dc79)
x87_h2_25)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_27 : ClosedState 86 238 (0x6100000000000000000000, 0x800000000000000012e1ae0000000000000000) :=
(br 43
(k 7 18 0x963e9211ea20e2342f9321ee12c1094a334294468ea0b21d4711fc358042528cd0d23f86b16c07a43c2a86118c224498621322344f0b23988884b0ba0fe498a50e22643a82389908a17c528fa36824c7f0d61f424c730ea1e4670931c21f4398cd1861260544494a1ac6f0450c214c3787d07625a1b45f1321262641094a3b8234528f71fc2645b19a1b47b)
x87_h2_26)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_28 : ClosedState 86 238 (0x6100000000000000000000, 0x800000000000000012e1ac0000000000000000) :=
(br 65
(k 8 20 0x891541883d0921144c8710991d44847d06343c0fe8d8b706a09a2243f8560fc2983b87f08a3887b1b4464298391261bc2287d0da08a14c378cd0da0d44d0d908a1246b08d1c20dc378fe0fa14c4986f10c02a6387f264671190e20923e8531321321543e8b70ee338618de3983690b05a0d41e83707714c4c81c91f0962a86787f1d417c258fa3c82785f0ce1dc378730fa2dc610cd06119a1f51b07d11a248708990de0763e84519c2343e8311cc5706d0cf1e42787317443c1c82184f0de3386684f1e43987384f1b4a5)
x87_h2_27)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_29 : ClosedState 86 238 (0x6100000000000000000000, 0x800000000000000012c1ac0000000000000000) :=
(br 77
(k 7 14 0x8d0df3040ea638b70b239812c8106f1f42c86706b1263b8750f608624c831b41cc1882186b0ca134810f617436810c3386143c830810da378378fa1d4790df0b10fa2583e90714a358669ce1043342c8f21d411c1881d19c0c4398610da21e1d47920c7f)
x87_h2_28)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_30 : ClosedState 86 238 (0x6100000000000000000000, 0x800000000000000012c12c0000000000000000) :=
(br 71
(k 7 15 0xc63441a4468b21941b8810f51d4334348ee226528668650ea4d8fe0ba11c1d43587f1dc35c2e9123682c8c10c60d21d44c86506e1647f0c11dc3ec268da0591fc36936338608a50c11dc338528da3081fc6d0ce154878808ea0da2692507747c19c2a8751bc1d43691f20c79)
x87_h2_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_31 : ClosedState 86 238 (0x4180800000000000000000, 0x80000000000000003200000000000000000000) :=
(br 69
(k 6 15 0x450be09a2942f9020812246c8a5202368528b20550c61bc448922645d06d2161146a8a50b215c610991943240d86f0ae1345288119c1323785d102136358611e418a368990ca164218e60861b46288114a3d885)
(k 8 19 0x3a86f0ee16d270770de1323a8698631361d43798e0ca224194268510d26f875304528ce0b61bc528218aa2422885d0d624a0c419c609360ba10c4d14a1643185f19438c178430ba4c84d91d2120c4528ea1a47302985b0d624c8911b08616c6f11b1d68b8608672363a84d8810b61d42794a23634c3385b24e3b8668c118e0d68b8498ee0ba318590d2264731b4164668550de2241bc670c10ce3b86903b0be24c7505d0ee1443484c8ea368a51840ee13c339360aa2d84b0430c23586f02ea3e164731e40d62946d0e61a409a1d4790691cc2946d0ac0e43789b3041d48b88b8370ee368a51847b02685a8ea174730d21c615c3986b08a308158a509e0821a4528b622e3987d8431261a4551b40c28c8551e48303388909e298430431545284b04314a3185b0431cc3783989b1e409e15c1b8ea18c2185b0de1cc368a520c85))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_32 : ClosedState 86 238 (0x4180400000000000000000, 0x80000000000000003200800000000000000000) :=
(br 45
(k 6 16 0xd42a9150d641420c9b0350aa0e62040d136044b707f35c35c308810e632870873136184570730aa1fc7505507a1cc770ce0be20c870d70aa064898832141ac3b87108e20ca5)
(k 8 19 0x4506f19e114068438b22a818c7d08714a0641e8f11ac2c83586310e2e88d8f11aa3886c84f0aa2946f22c37c1ac1b8a50ae24c9698223631c2b8d514a24c8b2063088a9030c61240a54543887d0ea4d84b0d618cc70a51261bcc10e708a0dc388633c413663824a0637c610c50de15c8b19c04e21d091061820941b84947c0ec3e9261a424d1d0930ea37822c93092528278a51be358e60730c60f41986f3a42c8752262243842385713c44c279161d20c22084f04e18ca503988b2946584721c18e104228651f42a83e8961a44382a94a1cc6b1fc22c398194358fe13c1c4733c4810529c642c19ccf0528ce194308750c626c2f8b20e61c4328670641cc328aa15c1543a8670c62384384714a2088284f0be1842b86320c2046f08323a094378a51dc0c219ca50de1dc238831fc85))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_33 : ClosedState 86 238 (0x4180200000000000000000, 0x80000000000000003600c00000000000000000) :=
(br 65
(k 7 17 0x1f8da02215416885092318510168c616c5713204b18c2b90b09a0221446d18408a3685104912e3e8990451e2144611ac41c2b83f10a2647904c8d60aa25c6d0fa2e81f46b0f21342985d0da4082482d24610a1d85710226c6f04da3e1fc7583587f1362645506b2043e8e206d0d6388c90ba1e473)
(k 8 20 0x9910e1e43386502f02f15c1f8510be368368590a221c428793741943986d0651121643687d1ac1945144c1f4368960f11b42d82883905a358570e68084c8730892223c83c8c2194338358430aa15c398da11209747c188d615c858871f45d04d0ba1ac2c9230971e21ac7089208a1743b0220b43a46c8ae1c2154730c92323289b1bc47c0ba2a84f0420ec378d62c4194638850762285911b12e194788da0d63041d91b2421cc228590da308e202f2c42682884f0763585302b13639859212212174198430b22b8214b11e40dc2685b0de0b633912408408310730ca3685904d0ca3046ba3e2261344321610a45c8902b07218c47c711847b01b8530811ec2687317c2d811c7d11245c268d61642a82a8da0aa3782285b1741cc610970423f46505308e134670d71a216c6311f07623e164550de19c7124c1c4498d50de06d112659010e27592318211435c2690207135422a0e06a2242b8650b47f))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_34 : ClosedState 86 238 (0x4180200000000000000000, 0x80000000000000003200c00000000000000000) :=
(br 82
(k 7 16 0xde4643587303584a4042583386b1fc398fa1541ac3787309b1fc6502397a45c288631364141fc4d8de1546d04d8da47c2b86b1e41cc8102f1b215c4d82b8791848510707e10c3182f86b15c1fcd505f43414c812241b4288df1fa0d6328550b21743088924c3cc2e8c315e32c26cdb08139c83)
x87_h2_33)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_35 : ClosedState 86 238 (0x4180040000000000000000, 0x80000000000000003200e00000000000000000) :=
(br 64
(k 6 15 0x8c8710e61d43f89b4240ec29a3a1a626c3305f19a1942584d09e144388330b408a4d83308612c2988e05349c6990b2320dca504905a0440dc4d8f20641d43f8e62945b052a5a1fe338791bc1cc7c8a52121bc7b)
(k 8 24 0x14c2b8188330ae0fc258fa0ae12c650f20ae388be16630c828ee1921921442ba4a0ae388c60761442b82b8da1943c87105f12c318b60ee0e4648ce0be11c1781c8531f4324770aa20a2d8790e20da3185720c1c414ccb09a30c2b8430b618c870328591dc3682c8710da15c6311d19cf904312e14c308670b618c3b82f8770ce18c7d0da38c18c4385b0ee1682245309616c318ae2121e49285b0da1c461906528094258920b4328570890ae30c7b82b906528de0830c66383b0b21b40ec31a2a04e25c570df05f0942945b0de15c2d05b186438ea1c60870ae7182b8da0bca50570b2154718ea398228f90610de168338610964841594a192294258ee05a07612ca518c2cc1c8591d4096528751cc3244387316c7f0898ff3241fa0547f09a15ca505108a15c6120a06216c4187905a1cc528ea4d8334298430be1641287f0ec2945b85a1bc4243c8ca05e17c5286f1cc7b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_36 : ClosedState 86 238 (0x4180008000000000000000, 0x80000000000000003200fd0000000000000000) :=
(br 82
(k 7 17 0x12618c3b86b0e60ce1883184b0ce31c8d82284f0aa3583385615c6d01d8551cc8d82b1ee16c14c3e8d63881ac268630b6798f71a40b62a86d1261a4751091ca064498c206e4a4908418710c21bc6b0b618c790c10298e224c731ec4a43b83e8d64844a4358f616c6508b9be24e31c710ce46c3e47b07d1068383087940c9b)
(k 8 17 0x3843886f0f22645511512e3e8730d20e615c34830a0e4183d8690de0de6b9070ce4d8338730991e40622a87b04a3885901c8fa13220c38859154610570b63282b8630e21242c8790832643086512e1e9aa0590fa19c389aa10626c6682a0ce1c41d8d61e44701ac318611cc4b85706a11c7d21e1260fa1c8fd06e12e2683489b1c41846f1940c20d42ca0e1a4404498ca43c0b8471542d0738fa43c3089904b8923687583b0d41266685b0de25c1b44b8fa1a425c358323282d85941c1642789715c4511112613c064188933e4948390b11641cc70863126348888832644d82d86321226c418f23a832832a0e3ec3684b8d20e61a41e8650550fa25c610b21b4930610a61b48303686524c5b88308a8982d8830c21e420c6d4941f4228352361b44b9321623dc578972261a4710b11d477))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_37 : ClosedState 86 238 (0x4180000000000000000000, 0x80000000000000003200fdb800000000000000) :=
(br 57
(k 7 17 0xc43682b8c222e3445d09709b44c10c088611442b8630961747d04906b13618c7d12513618c650aa46c2c47989b0ca47c710ba0ca1742a8c24984d82a82f8ca174309263382e8719263484d86490622e18c2a92637814c2a8b613620c7d01906b1362d9263a84d8fd1fe0ec7c85f1641824d8bf1f24740485f0d602b0e24b89b1f41ac14c2e85b12e3a86904912e3887d20ca5)
(k 8 17 0x3c4348a525c3381d8c21b405612c3589309314a4d8498c636811c2585317c1fa9683103614c6b0ae05a388218de4b81bc2186b1b42648c92925c11c2e9260d624c9b1540d615c2a87125c4d86318411c3a83a93632c3242187125c26c5d0971bc31c1b83517c1d4a519c7d06f0d618c4b40dc2684c8c64b8ea07d13c1e80a899154248ba17a114498938490ac7588f89346c710490eb092174551a41744981982f18c25c9383d1a425c5705d09213c6b04922a3346f0571263881a83705718c298858ba126388ea2641c4229363083485109a06a08c2889b1d42a84b8111741843a8510aa1a4630bd0ae0c225c6b1c45b02f08b8550c614c5f1241141101111c8a8150ea24612434917174174931363681a42485d0e24b82989b12e3685b29483))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_38 : ClosedState 86 238 (0x4180000000000000000000, 0x80000000000000003200fdb000000000000000) :=
(br 59
(k 7 15 0x9208e2186b0c60561e89289b07612e26c5f1543c40e41e86325c1f49b1323081a8c10d20c21a4970fa264670650ba184318b60560dc4b8111321f4238550570fa2649b1b41943689583d0da44c931361262a84b87d1741544989b1a44c8591cc46c298630510761d41685d0ae308838750ba2a87307507a1742a8b61b4830c10b62bc5a8990418da4b87d857132128418c23883484b84ba3619c309261f45783685b20ca5)
x87_h2_37)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_39 : ClosedState 86 238 (0x4180000000000000000000, 0x80000000000000003200fd9000000000000000) :=
(br 61
(k 7 14 0x6925c20c6a89b02d0961a497022308788b60760d24b89319c3680d49725a19c368fa12e0763382d0b6184369321261643186904306246c6d0930e23089b0971323384c8350be3045b1941bc8f8991360931942f09913614c750328750e24989917c26c79843174730c10223e425c2d8611941d84d8691cca5)
x87_h2_38)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_40 : ClosedState 86 238 (0x4180000000000000000000, 0x80000000000000003200fd8000000000000000) :=
(br 60
(k 8 19 0x258668690aa10c6b0e619c1d43586118c1ac218670e618c9703e85e04b1541f9a61329384c8430990be2aa160da2d43a8330ae3182f84d464830990830d2238630630e4858fd1ec1f4419250d60ea3693601e8aa0fc6191920c338418c61cc4943091907218c9710b1ec5d0330e642412c328ce18c1ac2b86325c3543689702a0cc8308308c2bc2f8f605e1ac9b1c44543d8731f216e18c388cd25c6188587326c6f0368fa33c0c61ccd30c24649701b92e43c6686d0e630c8329414a678390731062b8610991ac7706d0670de1ec3892e1dc5904b0ba3540dc2a8710ba26c830f62945b)
x87_h2_39)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_41 : ClosedState 86 238 (0x4180000000000000000000, 0x80000000000000003200fd0000000000000000) :=
(br 63
x87_h2_36
x87_h2_40)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_42 : ClosedState 86 238 (0x4140080000000000000000, 0x80000000000000003280200000000000000000) :=
(br 65
(k 6 14 0x244248ef08146445c4d11e26c4b88b87b07214c6882785b1dc3586f1743243b88f1362a81f88113636c258311e410c1ec6b0de17c19c4d87b16c19c791f44643b8971cc4542385509e25c4d8408f21cc75)
(k 8 18 0x448591022983785f11220436c5330c10c19d1505f0de4084f05311e0cd1f0d51643b93610216444840a1208219c2887d26c6d8b603b9ca8f8238b50ee224228860fa1887f18c444188470ba324258888f1224394238511021749b1110622243485b23c3b8d612e0966884d89e03a1146309b1dc13c2d8970c62e8f60d10433b47b87f053394591091fe464289020c44244f07f11d11e2051f18a318771cc0a610c408fa1b62047505111e46c690aa1ca3381a44718a10c4d8c60c61a41c89b1740d4478eb0ce16c16c5d1940dc4085b1ca19c6b0cf0ba11c6f08109a3148f8550ca0ca318750811747309b09e1cc788ee49824c2883c8f68881fc79126334338d207b3b46a9111262e84987741424c6b24409724c4d8560a62184b1221e474824c811b61345b1120ee11c448c61ac3d8498971cc57))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_43 : ClosedState 86 238 (0x4140020000000000000000, 0x80000000000000003280a80000000000000000) :=
(br 43
(k 5 11 0x1243d8249020f626c670670c2224630610ba4981cd2913624c6f12913624c7709319e1bc7f0971363a885)
(k 8 21 0x4b83707687d13c2289b19c12c278d614c0546d0b31c42bc5f1ec4b43591512e17c3f8c60be134298510f6244678670c61ac388550c24983e84283f9e62283d85a1922f8471bc09a368630de14c0b46b12718e3d48284f17c3143187119c4990210212c3f8b112e3987b8370550e626c970be12e638308551368a8588630f21c44d8fe0a611c428de18e358ea01a2244282712e1141c48385524c14c4d8551bc4080c85509e3a8668330f2204631dc1148f82f84709e1dc13c7106d25c298f60913e4368c62320a43885320411c2785f20a25c4d04b99e26c7502d0c9154248911bc25c6b0971cc1042a89b12225c9317414c8d81b84709e17c338772042887b85f0ce1dc7b09717420e11c3d8671f43b89718c0744d92605a1fc2a89a0ee1fc318972141fc3b9220771ec288632241fc338770d45b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_44 : ClosedState 86 238 (0x4140020000000000000000, 0x80000000000000003280280000000000000000) :=
(br 71
(k 6 13 0xa6154358c71d424c570670e6288278f62441ec3a8ba0971ec288931b412c2385d0a62443d8610da15c498c6186154398910da2146f)
x87_h2_43)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_45 : ClosedState 86 238 (0x4142000000000000000000, 0x80000000000000003280aa0420000000000000) :=
(br 59
(k 7 19 0x5b8170691222f826c488921148d81681d1a45703312e2c89285914c1a42283509225c6704912e1f4550491362e8048271842fc2e8c60ce17465019a360fc2986708a174928da22e0a47682e8c20ec710970d24946a8c109746c2b8f606946c2e8711363f46f)
(k 8 17 0x5d15c0bc5b07e17c4ac3882782f08e3485b89705312e278b606d3942382f08a2b8248350960243884884e0bc5f1f426c3e84b0490e212c1a89117c1c42b8ca1543bc0c8571a40cc4b8da3f82fc7d0cd0962447f0911b412c9718c08e348710350e22b81b84709e2f83885f0ba1b45b04b06a3187884b1363f9020691ee194368fe07f1022d86d0ba1844f1fa4140d23f8d706e1844084f03516c5f10909b1223f81b8be2b8368e31de1a4971ec3b44d89289b1fc7e83d85d0b106626c7f1fa2f817c651aa1049704d8d2164570ef0da0a21b4810591751d1cc0b23f8228f618c2786d0910c6194368b621e064199020da082408ba0da4b817440a4a26c908e63388e89b12e1f42988d8f61fc25c728631c46f))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_46 : ClosedState 86 238 (0x4142000000000000000000, 0x800000000000000032802a0420000000000000) :=
(br 71
(k 6 13 0x3d80fe228371be14c77055164318d216e15c3d83989b0aa3b86719416c698da07b49c5b8551841cc309270b219c6f)
x87_h2_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_47 : ClosedState 86 238 (0x4142000000000000000000, 0x800000000000000032802a0400000000000000) :=
(br 53
(k 6 11 0x591a2122278488da17e2447b89b1dc25c7b12b0d22dc7d0279be3dc3d8971bc0942a89b1c43dc5b06905616c81)
x87_h2_46)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_48 : ClosedState 86 238 (0x4142000000000000000000, 0x800000000000000032802a0000000000000000) :=
(br 58
(k 7 22 0x218fe17c2d8218a612e16c2f87d1ec1042588e3fc1f42a8530be11c4787e09611c3502f8f611c4785b23a14c610b71743443e8e112e3b82085d26c2fc2e89b18c08e16d2522a1dc4b8ca2460ba2d84719c3643685b12e3583b8b30d64846d83b8970d6318e20ee4544b8711bc1f43381986b0ba2d84f20412e6a86d1ba4742dc3390248473)
x87_h2_47)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_49 : ClosedState 86 238 (0x4140000000000000000000, 0x80000000000000003282aa8080a80000000000) :=
(br 59
(k 7 15 0x730a612e3589b1220920963485d8b213c3c49483f10a358838850e24d85320404319c488971142042789708e2446909724a4a4610b71b44a44b8ca14c388f60851361e448a4a4ac24e1cd251364086687912225c7111b1ec6307913604e1cc810971ec1cc7103989b204448970d6318ba10a4741ac4ba261c42e8dd0b320475)
(k 8 19 0x7182f1f44842984f2043a82190a08e1d442881122358348450a22143a85d19c1142e8710a22141b4750b704e0cc588851121746b0890690212c4790da1c4484388ea3192e05d1aa1ac810fa224214278790fa224b30890ea07e4083e8f224419c850851122dc3e95e9483e84296e19c4893616e1e42e8751a21b43e92e3981b4298430450fc1b8630d64b81b5250ba0da3893602b25c3e84e0bc1f40a82b0823bc26c6301f92e10c4d8da2784d8388691f49488e0ed20a2782f08e408268451361943985310212e3181f8d6428228970fa26c11c4b85d1363681d84d0fa1b46303308e08e3e86b2046702f0ce24e2cc5d8b705d4244f08e18c89057a4a0bc0cc2389e0da1ac672447b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_50 : ClosedState 86 238 (0x4140000000000000000000, 0x80000000000000003282aa8000a80000000000) :=
(br 55
(k 8 16 0x8624211c7504086d2ec771291c22c43b8c90c64b82043e8ee25c790770cf25c8904306b21440842a421921b43b92e0771f44ba36096134288672243c8f623e1b41784487d2bc4843e82f1ec9680ce9495e1e47506d25c730470f60f63b83b8e21d44083e8971e42041d4791cc9b02190a0864484b8961123185b83f0e23581d4851123c80b43b91225c7b0e626c610891360da2cc7b04da420bc771a212e1546b0e21cc3a8ba0c91864488113616619c2989b236174731640c61ac3ba5a0da0d4289363b4398368771ec91)
x87_h2_49)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_51 : ClosedState 86 238 (0x4140000000000000000000, 0x80000000000000003282aa8000280000000000) :=
(br 47
(k 7 17 0x1a23041d8770e61b44a41f8948731dc810971122e84b84b1441624b92d0ee0bc630af0b10ba12c971ac1dc0763a90a144409360ee1025d89b18610225c3e8c31cc25c891bc484198288732040dc3b8270c61144083305e3e8429361a22383e8c10a2358890408e61e40c8611bc7b02f0861dc3d8598de0f64d8758ff1ee358d21ee1441cc4da3e44c91)
x87_h2_50)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_52 : ClosedState 86 238 (0x4140000000000000000000, 0x80000000000000003282aa8000080000000000) :=
(br 45
(k 7 15 0x16e3244888106321426c1944d86d89b1a4258fa1743688925c26c1785f1121c43a84d9021e4428de12e16644c2c8de0764082a8971023184b8ba3b81e4448de1e63483f0a21743a89110a13630826c6f16e0ec771ac26c26c811221222f8488de25c2047709722426c851cc0a611c3b85f494898c90210a21c46f0378e6144279022361cc1b4690ef1ee289220ee4485d92e0de082338eb0b70c6288972147b)
x87_h2_51)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_53 : ClosedState 86 238 (0x4140000000000000000000, 0x80000000000000003282aa0000080000000000) :=
(br 63
(k 8 18 0xb2358358a613c13c298da19c09c258be08217c448fb0962d86982709614c9b05f0a60cc8486d0e922619c9b1094a4928409ea16e2d83692e3d84d89489b14c7b89490116c0da898f70ce3d85789b1e4750248792cc3043c8d619e12c5b88916c2c43a88126c13c7b09b12e12e3d8da3480680504e05c1083d0ce0ee17d2b07707215429a3e10a19c3b83b9623a8748f624a14c5a90220212c9718c09e11c4b8f638c13c2a85908e3584b01687540c530891243c82c4449661ec5b08908938c6302f0ea11c3c93637813c318f61bc9104f0da05f1ec1f8298b64741989b2041d21e88904219a2c89112e3184b1270522dc0bc2388212c690b71023a811c5310a4944b89b1bc73)
x87_h2_52)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_54 : ClosedState 86 238 (0x4100060000000000000000, 0x800000000000000032c0800000000000000000) :=
(br 61
(k 5 10 0x4a4278168891140ea1d8da05a17c4b8c61e23b8f906b1764a4718972940fc4b8ae0ae1b49b)
(k 8 21 0xbe0530aa3b82f0268430d6225132561cc5f1bc0bc1b84707f07f1bc5504d0aa3383b88b14c1fc4f09108611c2a84f096086338530a23087b8488ce184398b60ce4343987f17c1223786709e1cc2f87f1ac8d12e0da1c61fc3ba564940ec7d0e30fe13c2486b2346302f84d2c4708114b10ee9286f1f22342346315c1c41b41399e0bc2f81689713c3787f0110de1fc4d1fe0fe25c3b0c312e2b81d84f22a3983681b8aa0b48a86f12e0721bc411ac750338570be1843991a12e319130530fe25c7526c13c378948760fe169210e605609c8682f49413c2985506f1ac398631243dc738670e645812c318fe0dc2390f07e19c278b61161dc22d0d08b1f4570154cf246868e72361cc8385717c0fe064b12161f44592e2260a42382d0e64d94a04b99e26c09cff1d417c1c9250ea2b82788b0c61b22f90f29479))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_55 : ClosedState 86 238 (0x4100060000000000000000, 0x800000000000000032c0000000000000000000) :=
(br 71
(k 5 11 0x1e46e9a213c8a88c98e22c3684684b24a1d46183918c3646f08b1b6364a5)
x87_h2_54)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_56 : ClosedState 86 238 (0x4500020000000000000000, 0x800000000000000032faa40000080000000000) :=
(br 45
(k 6 10 0x1b87b0752dd2d09e0891a43a84b0c63f86c86d1221cc12c7f0422f8759071ee3382284491a144204398be3b887)
(k 8 18 0x358348448de13c09e1bc470563592204b1ac12c690a608a12c711fc13c4683f88d12213c6b0e214c10c3f8d23989281cc3b03a3481b84f1ac36c4384f1c40746f15408e0d65ba5a0bc2780952b07345c278de1d246c388fe368358bd0e647c7b8e50e70de278248da05e1bc279023382dc379221b22446709223e234550491621ac178da1d213c358fe3183d84089e3641e8449220912245882f0a61fc731aa2f8398530a20c61447108a20427892929112144670c307f18c5511b1b4144318271021bd211dc0763687301d8da21c1b84f15413c7f1d41ac1fc0dc491a42dc730e20da13c5507f1123183188109e2983d87320e14c5f11b0a61c4318ee1da0dc2f90e09610c398871f40943687d20e0fe778e710e338f203195e3342786f16e4882485f0ee13c6d02b2421f42184f1e42dc438e60d62f43187719c5d))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_57 : ClosedState 86 238 (0x4500020000000000000000, 0x800000000000000032faa40000000000000000) :=
(br 43
(k 6 11 0x728cd06e20e1c4258fe0490e23f87716c074188810ee3983d85d1ce3389292908d1c43d90507f17c3386f0ee48887)
x87_h2_56)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_58 : ClosedState 86 238 (0x4500020000000000000000, 0x800000000000000032f8a40000000000000000) :=
(br 73
(k 4 8 0x7f12221c608370aa1de3386d)
x87_h2_57)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_59 : ClosedState 86 238 (0x4500020000000000000000, 0x800000000000000032e8a40000000000000000) :=
(br 76
(k 5 7 0x870ee1ec4947f06f0931fc3c8ce18621c3b8e60ee21c5b)
x87_h2_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_60 : ClosedState 86 238 (0x4500020000000000000000, 0x800000000000000032c8a40000000000000000) :=
(br 77
(k 5 7 0x1e41e440a1e09e4347f03b0fe3683f8e60de1fc6485d02f1dd21)
x87_h2_59)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_61 : ClosedState 86 238 (0x4500020000000000000000, 0x800000000000000032c0a40000000000000000) :=
(br 75
(k 6 15 0x1446311f1ac3385d0e20923483a8550ba1a4249360f21ac319250e23f86d0be13614c730cf05a2645d8731dc1d48587b0a63e83c91b07919c248990d224c57)
x87_h2_60)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_62 : ClosedState 86 238 (0x41000a0000000000000000, 0x800000000000000036c0a50000000000000000) :=
(br 57
(k 4 9 0x1f24a51f0470aa14c8c871132278588891dc1d431)
(k 8 18 0xc61c40f415c268d618c1a45f0311d60f45d05712618c7125c25c49c1a84d3ac224228510e2234311e20646712704325c1ac2f8770e2234310348ba2242285f11a338aa0ce1de19c3b8778771749304515c3589204226425c410a611447c2283b0c6348358920f626c968a20c6268448490fa2e8338971322a84c91a2d83b8490a61ec1a4248c611249c2085119c46c1583f0a609a1a44488d18c248671540ec468930962b82484d0aa2d87c90d126126224670ae0ae24c4d04d1de0e4631744443d8be21a24c2284b89315c711190a21c4858388aa2346b0510aa19c2e8711bc9100ec4d0fa124690c60462e81a8711dc4944c8710ee2a8168c71221245f04f1de264348c10920dc570f906a2246710b0ce4d815c7d0ee0b42e8230be0ba1349b0aa2d8f21e20641dc1d8468622a81c42b92e2342a89e097154758b61190a6278430ae0ec1890b1e475))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_63 : ClosedState 86 238 (0x4100020000000000000000, 0x800000000000000036d0ad9fe0000000000000) :=
(br 51
(k 8 18 0x510c6268208ba23411431826a1e0cc2083189e0c62e92207b08a1e8c112e49c0c89109211a18c228763488f89303a0c42289109e09e2448d1540ba24c9111a1222a81d88d0a6348ae06e104288550c603a0ec24c451a42f4228630f6468728632445b06911a4a4188279232445f031922092244690691262445526c2562344986e0642084681d04e114690f60d22b86684d08a1d89702b89711a7a90715415c4b8490761142793609a234319220f624c468be3082441ec4f0862e83908d0cc1f8450454ac1147283b1a43189292b11a1ec1f8530e91a41ec9715c7d)
(k 8 19 0x968471444487d0258530f61b82b0863485d0630fc31c0dc6915c10c074370920a60c41e8488f61245d0490620624485d18c970971121340e4248318932444488d1744f0d907225a4942bc7d11215e468c604b98e2381704b0a62342486e15c218d22a82b8630fa1ec14c488348c61f49707b1222344f03109718c448aa2f8578910a625c0fc2b8510350963e8c617624c24c370930bc1c825c4510c1f42e85503a0ec571a41141d8632241a41f8530c646849c3e922224468691ec25c092228411a4268890aa234488be2d81583509210c2582586e05e0dc1a81d16c2983b06883111c1b82e8a612c7d03708a3d80d42687d1ec4f04b9821245702f06e05e3e87b09e15c8d01788e13c4b84b8ae3183bc9716e4982284f06208a2b8be06947c8087b09e1141241a87b12e13c6326c61))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_64 : ClosedState 86 238 (0x4100020000000000000000, 0x800000000000000036d0ad1fe0000000000000) :=
(br 63
(k 7 14 0x4709e06a1249304915c13c5312b23e25624c298c219a2a88911a1de2484489a3184881a91a2242244888d15c154630571345f0c71220cc2b810833122334630971260e815815a4a0fc3b07d06e2480c8c71120ec451a40921146926c25209c208d208a1983f09b39c1a40e8310761144888d15c05c1988d18c67)
x87_h2_63)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_65 : ClosedState 86 238 (0x4100020000000000000000, 0x800000000000000036d0ad1fc0000000000000) :=
(br 53
(k 8 17 0x8d82506213c2892e0d23f81f4970fe218278921340920921b85708e10c1d8d224c5501d0760d2498510ae2d824c630f61342888f89315c054168d20f62f87f24418c4b84901d0762a84b87d08a1884b87d10c47c9383f16c5d00741d8563489183b19e1f4278f607a0cc268c608a2c4318920fa49823827174610258631fc2442f8860be244370450c61745509e16c8d05f1221344483089109a2e8510d5092114930b70911f4228ae1f23942784523467)
x87_h2_64)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_66 : ClosedState 86 238 (0x4100020000000000000000, 0x800000000000000036d0ad1bc0000000000000) :=
(br 58
(k 7 12 0x21a5a8318b54b42bc0ec2e85710c0bc5507e0621122a84317c970b51823c40c45f02f4541ec2e91b1364b81b85705e0fc2f88d0d62a8b62361140c87b0570c617c9711b0ae12e2f87d0a61745a8b623614c5513c0dc0d41d88e0bc2b83d87d06a15c4f02706215c5f0230ae4681683b0ae4d8c20352c48984d84d0ae0841a8820fc0d41f89e14c7f)
x87_h2_65)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_67 : ClosedState 86 238 (0x4100020000000000000000, 0x800000000000000036d0ad13c0000000000000) :=
(br 59
(k 7 13 0x8d0188c611a2f8278ae1122d8a211a0f40d4228ce0fe1b8468860370a64692712447c2292e3481683b01712447c448c61b64682508d0491a45709724c15c4f15431c1288a8aa25c2785b0622e82b8928670f61e85305f49c1151703508a4d85b91312615c5506682d0d21e8af0530b6898168660aa26c4f174610630d21540d4168571362d83d92e0531362a89717446c2a89e07b2bc6186184f1744d85718475)
x87_h2_66)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_68 : ClosedState 86 238 (0x4100020000000000000000, 0x800000000000000036d0ad1380000000000000) :=
(br 54
(k 7 17 0x2785619c5d02a1dc1a47511148c1142684b0c63cc1dd1b0a60d41143b8471a41f8158970ea46c8b8ba0ba1dc8d8151d20fc228ce0ee0fc2384309e1221dc6706a1143a8971ec3b06707f12e7887b07f2461d8290d30960c819c3a87f0ec4b8d20d23b83184b8ba1a4910450b60b68a912088364148764d810c2984707f0542f8d20a2134199260fc0ee3485112c184238c61862520bc588d20c64981d17449)
x87_h2_67)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_69 : ClosedState 86 238 (0x41000c0000000000000000, 0x800000000000000032e0a20000000000000000) :=
(br 62
(k 6 10 0x5719241413c229f245410c1787b0b617c2b8a222216c8487b2942d41a85f07f2942944707f0de258c60d615c77)
(k 8 21 0x7107f0ec4a41884509e204530489f23240ac8d1023581ac5309e1442a88622a2044b06b2222b8618468d610212c6508e2c81584b10230c1fc4f05710c5f0164228811acc71b613c3f8b624e2d45790f0cb1bc0d83111111c1bc1785f0d42581fc6f09638c8d18c4a48c91101b83125c1581d8863582388d0ae2045b1d41644082a8d60cc1d88d06f1022188488d12c1023585916c12c468c6338138848670864087188113c1880bc258ea0542b8b20ae144468e302a0b4631cc21218c4ba220869485723a20e464f90471071d45905b43479068a5213c1882585109e15c2d88a0ca2341cc5108a15c5910f11a3181586309e16c4885717c7b0789250020e43886349c4682d86342c1b844c3396632c6f29410218862857244244cd09111c13c15843122378288bf16c17c389291540a66886f29477))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_70 : ClosedState 86 238 (0x4100040000000000000000, 0x800000000000000032e0ea2220000000000000) :=
(br 51
(k 6 11 0xee33c7f8c30088fe25c630a2194408408171da1d43849715c20420419440a523f83692e3784641798e3fc218f10318ee1fc8112e15ca5)
(k 8 15 0x3b09625214c2183b1d405a2184b05614c1d94a0962422a85302587714ca51fc1190a50ecb34a41fc9081683b1144b03c87d0a5206678923c409c2786d1921fc6510c1e20ecaf05a19e4b83b8972943f817847194531bc0fe268770a20660ec5909e0ee1fc4b02786f1fc532044841d81bca50ea204448a61dc5705884b0ea204204b74a446c2b8a525c0ec2b8259021d40fa1bd292122242b8f92947f16c0ec3681d8ee0ea0420b40ec751dc1b43a92e02f0861d82a871124451bc12e2984b06612e224248b6288868fe0ea06a0ec7f03b1dc1dc5120414c4087715c0963a4619190660ac1d8ee0571fc15c408ee29805c7f0422d8972945f06d06f242494648590da15c9706512e42c2c8571dc13c08425a5641c7f02192e0b21347f0ee1862b8ea1251dc3682f8370963f90203b10215c5f8ee0611f42b8fe1b40fc218570a61bc9729463))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_71 : ClosedState 86 238 (0x4100040000000000000000, 0x800000000000000032e0ea2200000000000000) :=
(br 53
(k 6 12 0x4b8770ca1120b43fa262521ba638ff05f1b48101fd250be1c52b2321bc1b48118c0220ec970970b219e1bc338aa3b8ea1d2204318f915c16e494768ee07709618c7d24a3f89387f25ca5)
x87_h2_70)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_72 : ClosedState 86 238 (0x4100040000000000000000, 0x800000000000000032e0ea2000000000000000) :=
(br 57
(k 8 14 0x5881516e1c617c2d0238da0746f0f50aa1048e8670f92bc3e42188902904e10c2c8412cd2d02a9623e47f1d414c2c91d0be17638c1bc7c95e948a20fe2b87181bc470be0bc1f82706f19c30c2f8270ce0bc2095e9486986f0b74a4718fe0fe1b47f8b715c8105b0d61643f83d12b1120bc204430b23185b8b10da2885b879102102318ae3b88e8471f223a5782704323a2242485f0a60c612cb34b424a2182f0d615c77018cb34a4910751024747c83b87d18c2b8891fca5)
x87_h2_71)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_73 : ClosedState 86 238 (0x4100040000000000000000, 0x800000000000000032e0ea0000000000000000) :=
(br 61
(k 8 19 0x5b87b90b08610435835a324ac3b03f09e18c0dc5f0a214c3586f1c6168088fe21618c3b8591924b87c9090fe25c6985304109e2186315c0b4588590720723783186d1346489486304b0822c8971441dc318be21214464827252898ca05a32491816841072164318ca1bc718448ae2d83e4158c94843b415a121ea4242386f10c2fc2887f0ae2d90207510215d2502690232c5f0cf12c204dd0de25c7901086f23a3681d0620be3b43389e07949c879170ce31811c338a22c8178ef02f0fe2f80a85f19c8112506a1bc278890b21b4571cc21678885a361f20fc298ae1cc15ce3109059176319020e638d2912911238c168730e30de3687c83915c7f12e03b164278631e4a5)
x87_h2_72)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_74 : ClosedState 86 238 (0x4100040000000000000000, 0x800000000000000032e0aa0000000000000000) :=
(br 70
(k 8 18 0x4b0f63b8b203b1dc1441b8f611c258ca2521ec4f0750ca2982782706e0a613c2384b0530f6528fe30813d29242324710370822442484b0258fe10c3d8c20fe2782484f10229813caf04b1dc551bc1ec7986f1d21dc570eb0f61442b82b87b1bc5b02d96615c258cb1191dc2fc488571ec1ec1b85b1bc5f0810ae1ae2445284f1fc2ec0a4298651fc1fc491bc4842c89120a3d8c60ca164278748ee0aa3f8388a52420f68e8c60f613c318de338528338eb0fe0ce528f6122042204a50b23b8d61c61c613c1296617e104484af4a417611c4d05b122288651ec4a41ecbb1d41783d8b710c4945282708e3f85d8551dc364570671ac73)
x87_h2_73)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_75 : ClosedState 86 238 (0x4101080000000000000000, 0x800000000000000032c0860880000000000000) :=
(br 57
(k 6 13 0x1a4938208198931a41689a07f1a4351aa1de43c0a8ca07e13c510ba1de4a41491923406e778d10e22dc299272943dc318670ba14c288570d61648b)
(k 8 20 0xfe47c5282283b0a6234258a502185347c14ca51e45901ec3907e12c4d08a0a624ca507b234670710bd14a3388d1542881d84b0f61c43e44d04d21a224671262e83885914a0f614c5d1262b88c8891b61fc498b603b2cc4987684d1241fc498e216c224158671ec2cc5717c1aa3d83b0a609e19c3f9260f62d8498ae34845c8f88a224224888931341123387917438c2f83312e2a81d8b60930542e8330a217c3894a0e309a1e84f0564687c89315c630970ae09a15c530960fe0ac930b60ae1348785d11a31825cb307f24c2d86317c13c638ce3281c434a4e13444c888691541641d86320e2245d1130ba18c268ca2943b41d84d2221742f8a52346b02a8e20762345287b17c2b8298b617408463038a520ec298a51943385108d0aa2948885d1ac8b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_76 : ClosedState 86 238 (0x4101080000000000000000, 0x800000000000000032c0860080000000000000) :=
(br 59
(k 6 16 0x248d2144468550ca112154468c60a214c348d111a22c591da0ca1c4cf1130a6358570590ae18c348f620e1c43d85308b24c2cc498c65284486317c36c398571161ac5b)
x87_h2_75)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_77 : ClosedState 86 238 (0x4101080000000000000000, 0x800000000000000032c0860000000000000000) :=
(br 55
(k 6 16 0x24e0ca1444b8aa498430328c73048a9161165284b04103a12c128d621e1dc7784494a3188f87124e1ac5288b17422c358630862f87885d1162d87781d23e0b42e8e60d6464458d905d1cc8d)
x87_h2_76)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_78 : ClosedState 86 238 (0x4500080000000000000000, 0x800000000000000032c1860000080000000000) :=
(br 73
(k 5 13 0x1821c41ac4b8d70ee458328490c612c268551321c43a8fe21222c5b071132224730d50e622467)
(k 8 21 0xfe10245809e3f83f8de2048b08b1962a8ca1162f85d0448fe222458c604b1f42f84d0ca204394288592221744089922c22c4c8590ca2a8d605f0de3e8590ca4243f811c650ba3192e0be11a3590908b08e25c6316c0c446818a263142185d19c1960ec3fa5236c3183190f12e88818cb10b24587c8b63c83584585d11a2a86306316c770468fe0fa4b8224eb1663385b92707f2647905920a2342ea1e16e22c4b8b63d843c7912e1ac25c4c8aa0d6338358fe388328531ee47c2c8328590a6178250ba264394891270aa14c4588d1ac0f62685303d05e328891323f8628991c447c1282f0d616c770f90a20cc459023989687587b1e411c224358aa3988683508e12c7f0810fe1ec670db0d62d8164731b24b8ea0ca2344c82e8750ca4b84090f0b23c8898550ca1c43a8fe0fa4948389916c0c41a83c8f61144685919c9b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_79 : ClosedState 86 238 (0x4100080200000000000000, 0x800000000000000036c1c60000080000000000) :=
(br 61
(k 6 15 0x328890e214c2e87516409c3f87947c25c1d02c8fe38c338c60ea188349270b61744f09710c10c7785d22c19499)
(k 8 24 0x1021e443c9384f06f24e2d85111724e3189a03d0b64087947c49c9907905e0b24c8aa22e24c4c8ba01e8b208e208190923f81109a13c3183185904a14c3103189a1751f04d05a12c2e83623e0841685d0761788c8e50de0de2a8511aa498498972646503dc4d0f49383f01d89a18c2d8430823c84906309e1640d82f04f092498ca14c0f432a3602a0b4551171744c8d20f22243c42589a20424d2701d89a0441282f126328550931746704b84723e16c6507f18a348891320a225c448691322a86685b1746b012c4d07a4081ac4b9ee264188ca1442a83c88116412e2044c9261ac5d22c25c4240a82d05125c4d01d9262f46511f02a2a82784305a1fc328931a42e8e21b2082154250238551027189e0c41784304f0621551f04104a15413d270962047f0310b22228f92e0aa2fc7f92622a2e8ea24e094024188ca1ea2e85b01515477))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_80 : ClosedState 86 238 (0x4100080000000000000000, 0x800000000000000036e1e63f00080000000000) :=
(br 51
(k 7 14 0x3dc2c8810764a45309488130c4302b0ca2644086924c1942e87d12c3b4225091262d81a44d0810d42885908a1122a87d03112616c5d18c33449897093204288591121122a8658430763e81284309216c2a8ba3581949186924c5982b0764a42182285916c1f4268551ac204498ba30c5f)
(k 8 15 0x8a1ac10c378114448920f45f1f42c8498390de0861246b07a2e81b8174991ac1e8c60d60f4498eb06b126248ca07a1246907d1322042c84b1130821022588b8b21346b02b1d606a0ec299263281949309234824c651021344c8690b22245f03489910210c5904c87d0761a4bf0f4108e90810921644b18c7f04d082114498510b21663ac6d8c307f24c258ca0fe25c328c617411c1c82584d132204448591fc5f06083d0c612497099252124318fe3489e05308624c7d05305612c1fc1d9263281881883b1f42c8d61141322281505a164890328fe1bc5a8591322f8188218fa1644484c92e3182d4498fa132124188d62e825c430eb1263f89385d124691541262646f1271321242284b87a24e25c350971546912712625c6d8ba1260e44084d1940920d4298ca2642c84b0aa1a4408fe1122d43f89708924c1fd271ac3941d84b88e17424c8918c5b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_81 : ClosedState 86 238 (0x4100080000000000000000, 0x800000000000000036e1e63b00080000000000) :=
(br 58
(k 6 12 0x10c2588109309305a2188183113c970bd08a0c41a4379262046709318246c338938892361122e8d62d830429a4e0941943386204a2d8fe02b0864b91b16a49c14c1107619e0c42e84b1263381683b12e2d84985b1fc55)
x87_h2_80)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_82 : ClosedState 86 238 (0x4100080000000000000000, 0x800000000000000036e1e62b00080000000000) :=
(br 60
(k 7 13 0xcb09a71819056062164408750d42cc949121321d8a61291648484f10222a13c4b8810aa598960fe0ec3e84098608e1bc3e8238892cd1910c0e44247f07f2242248c85d10c188db047062174448550ce10c5918c424318891b638c5b)
x87_h2_81)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_83 : ClosedState 86 238 (0x4100080000000000000000, 0x800000000000000036e1e62a00080000000000) :=
(br 56
(k 7 19 0x618530c606c49848c930d64446792e12e278338aa024876498f716a1ac7f093076658318431e409c408530c610d2703f96a48c9906704546c2482281b0ea2183f89e0761943e8630fe3c8120d618c3106b2521fc2a8792220d64b84b84b9ca444934343fc1d8498970ac2883f85512e218618b30c63c88e0498ce1fd150b20ac408498861243184f0530c63c896126164318868f24b433c3c8931545d)
x87_h2_82)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_84 : ClosedState 86 238 (0x4100080000000000000000, 0x800000000000000036c1e62a00080000000000) :=
(br 77
(k 7 15 0xca1a41884946c3950901e8ca2643584d0311c42045f0d21d47f01892e1fc2e81886a2a83f8378c70d24c84f0563542c43f8710ba1de218fa0aa25c3787d1047903103147c948248ba0ba2287184913c3c82e87d0f2318ce07a25c2e92720a1d41fc4087512c18c2e8ce21e1f40e8310c60ac278f22d81e8970411aa154790b619c59)
x87_h2_83)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_85 : ClosedState 86 238 (0x4100080000000000000000, 0x800000000000000036c1e62200080000000000) :=
(br 59
(k 6 11 0x348628388c34a4318668690fa4d8f20f10569682f89b0d23c81d84b1360ac4989e2a86391b0721e44483c9b63ac3c4938d60431e49b08918c5b)
x87_h2_84)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_86 : ClosedState 86 238 (0x4100080000000000000000, 0x800000000000000036c1c62200080000000000) :=
(br 69
(k 8 20 0x29817845154238408931447108109a1621fc178fa2f8378b624e33810c7d08e1442a8c61091923f8d903518649c289261ca2044d194194204328530c617d1108e2c88f90b0472041e8591e40d4228550351942888b8b24c80c83b03b2043e8470a2076134898470a2328591ac1444c8350aa1e42c81a85919411c7d0650f216440a22086869361020930ce134350a21c5270761883a4248991ac26835126164338ba0f2144268930991028b8204470b23285511b1f424c3e8ba2582284f0f2126328510ba16417c5885b1f444c6e8591ac77)
x87_h2_85)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_87 : ClosedState 86 238 (0x4100080000000000000000, 0x800000000000000036c1c60200080000000000) :=
(br 61
(k 8 20 0x2244f19c09e3a83d1122f82684107a2245b0c609a07616c3f89e07a25c431a42243a86a0d210c2785f0ce1122d88a24e25c448a20891fc3c8430b619c1d4970691145904b8b212e218310e309a2244f0631122d8ba09732c2f8431250c62d8fa09e14c2f85b07d19c288790b24c82c85d0d20ba3c9360f217c0dc1e8310ec1e435079064394670a216c6500ac128310ec7f03a876278668970c63c8190a210c7105b1dc49c3283b03b13412c4504d0f22c85d0fa1448b)
x87_h2_86)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_88 : ClosedState 86 238 (0x4100800000000000000000, 0x800000000000000036c92e30f0000000000000) :=
(br 57
(k 7 14 0x2a87f05518c1322a83711714c2f85b2340ec1444c8aa12c1542582f18c610bd0761841fc5f8b118c18c4f134234308931740be1842089b18c1984d0a21745908d093144198498961741dc991191321fc630510c624c591942f4318f50fe0610ba8484748c1682e8e91b62a8bf23a3a81443a92612c24c6304123a2686509316467)
(k 8 14 0x4d88d1dc5911209a1242c8c608134c2c8891ce1024d8be17624c4d85f1947f0890638fe3a83f8570ba26c1d4631dc1fc498dd16436c2e88917c0a63f85f1945508d0aa1122e899089077164468c60ee1326989b0c636c498ca08d0b22244c8551fc5f16c24c4d91d0a61a234c1d89b0a63f81549305114c3d44305526c7708d16c19a12c7f0932341dc498ae22424c3b89b164630930a612c1d49b08d16c651841542084503523a3a88491d0891fc4d0751322882d82a8930623a8ba19e3fc268b20aa13c3182a9261646111f17c0ba3ac1d87542445d1d04b16c810810b213c3b8ca02796a43c3f83b2044d86991d1023a85915c67))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_89 : ClosedState 86 238 (0x4100800000000000000000, 0x800000000000000036c92e10f0000000000000) :=
(br 61
(k 6 14 0x18c610860c47f1260b218c7306518a4143b8b60650ea3f83d06524e35c4c87708a0ee2c8511122d81d4591a21dc318c224e2343a8e61582fc318891fc398cd0b6194c1)
x87_h2_88)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_90 : ClosedState 86 238 (0x4100800000000000000000, 0x800000000000000036c92e10e0000000000000) :=
(br 52
(k 6 11 0xc109b19a2483d1fc212248ce06533431c288931240c8e60cd09213c318811944685d16c37424c4f1541142786304722a1547707726c61)
x87_h2_89)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_91 : ClosedState 86 238 (0x4100800000000000000000, 0x800000000000000036c92e10c0000000000000) :=
(br 53
(k 7 17 0x2341e84d0ca1a41a49b1231f6264348e611a3d4348cd0ca2783185d11a0ba348c207a1a44684085d33c0e84089a132174348ca2d812113cdb17a808dd08918c45c7f8761341245d08917c550dd09a17c3f82d90233819c4096a304930690331543384309e39c750af0ee10c1b82347f08d184204430ac1dc279823d82246708916c57)
x87_h2_90)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_92 : ClosedState 86 238 (0x4100800000000000000000, 0x800000000000000036c12e10c0000000000000) :=
(br 75
(k 7 17 0xee18c2e87f0f60e613c0046308e0892dc7383517c2e8671d44845a87b1822883983a8d61fc4d1360ba1143387f05d18c3d83f89a0e618c750730fe1d43193617c610610ce1122647515c2246d83385d0d6224630ee2a82b86307f0ee4c87b0df0723a8168990731363a8ff1842a8789051fe1fc3d89a1b21844c8be2c81841b8ea1541844d11f124668398610f62e8d21de1649283a84d1a42643989b17c65)
x87_h2_91)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_93 : ClosedState 86 238 (0x4100800000000000000000, 0x800000000000000036c12e00c0000000000000) :=
(br 60
(k 7 16 0x1022ec6a92111f0b21dc1c8dd05f2042e8a62220e42a8960ae3344b85304319a4c8331ac2043286d857264086224491745b05d02b0d63a93609e2041d84b04f0fe1844b8d616c4d8d20860862e86b04b0ea4c83b91f076074691cc1ce8f9150b21dc30c8c8652043bc5719c4944084f0b21747b)
x87_h2_92)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_94 : ClosedState 86 238 (0x4100800000000000000000, 0x800000000000000036c12e0080000000000000) :=
(br 54
(k 8 20 0x11c30823a3e3cc2e8a603b052134530be1fc1042f89e218748990ba10c2642b89e3584c9250db0d62b85d0a22d80d4810ea4d80788920a0463a8430aa17c4d8c60c509a408134810ae4c8630a21846504d8990b6778208370a2898630be338248610a62ec9089b0c50c61845b1a405e3183f2260c64c826c4917444c4d8d23980aa8f8ba2023a8650730661d49b0ae1f21cc4d8571322884d8d23b8668991d203d0ea5b8f349440840a264442e8f607a1d444c2e84f43c1983b8892fc1d4448770e613c4d8d21a63383984f0861743a8890ee2a82788916c2dc2d8370ae3083a9051363192603992e154751150b6348928a215c1a43a9151741843b8690ba3d8349260ae1ec6513617e15c198470aa24c2d8970d22681f89317c59)
x87_h2_93)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_95 : ClosedState 86 238 (0x4100200000080000000000, 0x800000000000000032c0ce0004000000000000) :=
(br 51
(k 6 17 0x5288908a1542686d0890de294911361022243b0730da2983f4a508a2c83d8a51f41b42c8891262445d02a87f4a41c8510a514c4d8c20f61f43692e08a1544489b0a61342c86d0ba4c81d8890da1f46b)
(k 8 19 0xf21b43987d0a62242243b8298f23640fc298771641e45b0da1f44444d8531cca50b10ed4ac528ba0c21cc2f8398c132c6e8948530861cca50ba1120a62e8591dc7b06d0fe0ba1ed2b07b46c6382a8e60923641b4730b22444485d2946f0df04907a1ec36a520472248482084d0da2f8591cc0ac1ec1e8e60fc7905f0f62242c8ba14c81016d0522a184d701c8e14a48d87314a3b83e84108a1343d8810b614a308590da3f8294d71221748d873052304768488fe379260c229414a498fa1b41847b07b1aa2947925c46c3d92b1022244985794a1121b49718c1026f86f8910fa2f84892613c5783e89318c1f4a50529222046f1ac1ee448e90f714a4846d0e91542782a87f1210f41984f1841b4528b218e2944b881174484528528de1646b05f0c61842044489e8285885d0d6414748ee2423a44085f14a0de828f20d62c42c90526c99))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_96 : ClosedState 86 238 (0x4100200000080000000000, 0x800000000000000032c0ce0000000000000000) :=
(br 50
(k 6 18 0xb24246c8849210f211c2d8552641f44b1291b2264a51223a43a4768771222e816452a5230c6c8de12910214c488fe1dc278550de4984089314a318268990ba24c528ce0de24c3b8a51ac10c908590f233497)
x87_h2_95)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_97 : ClosedState 86 238 (0x4100200000080000000000, 0x800000000000000032c08e0000000000000000) :=
(br 70
(k 6 16 0xe906f0fa1741ac910ca144f30088513cc408a50320e4430d90ce174330a524c1343e8378be0de2e8610ce204490351761fc2486114c126748c62462445284f0de24c730268de17c990532221743387b13218c59)
x87_h2_96)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_98 : ClosedState 86 238 (0x4500200000000000000000, 0x800000000000000032e88e4000080000000000) :=
(br 60
(k 6 12 0x660fc298990e712c354448c605f1126b8e71ec2048f81d05a1541ec6d1323789686f1740d4378b60861b4358b222e0fc6186b1321bc77)
(k 8 18 0x264264298931dc1263085511218e0b47717c1542245f11b049122498c21444c8de2361dc590770611121dc4c87f1bc5b05b02d0761646f1262e8498498fe0aa1744888d1bc1bc9919c17c4887f02e14c630930c239c09c2d8ee18c0ec498510ce1744c8de328488610ce234328b31de14c2345f0610ba12c1f8ee1322241d8ef24c1862c44c8de194591cc4641986307709e8f86711a0c61347f0e717c47c4c8de08d0de638ba35809a6a83b2361cc610b206643c308cd093132208ca174738f60b61ac3988485b0d61cc2987b3341947387a1321642884f0a616c828670170a63186b12414c4c8630c4810888631bc2387f07f1ac2981267989246c398be19c4c84c8c20ce11c3f8f607f264148191dc1dc1bc470ce17c5d05f0ce31c2e849132194358b20c21dc3786316c6d))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_99 : ClosedState 86 238 (0x4500200000000000000000, 0x800000000000000032e88e0000080000000000) :=
(br 62
(k 6 16 0x930fe12c3a42084f096328398a61e412c248451261943c8b609e24c1f8ba18612c2983f0ba2f8658c618e3cc8389311a3583f83707e0fe238771b43382f86720430c278672122347b)
x87_h2_98)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_100 : ClosedState 86 238 (0x4500200000000000000000, 0x800000000000000032c88e0000080000000000) :=
(br 77
(k 5 8 0x35c0d47704b19c278408fe11a1744ca1623648c408731050d6328de1de17c63)
x87_h2_99)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_101 : ClosedState 86 238 (0x4500200000000000000000, 0x800000000000000032c08e0000080000000000) :=
(br 75
(k 6 10 0x3542282e89909c1f83b86b0e68b8650791260e63286d0ba2646f1070a61ac2e86d18c0e68b8ed0ed194318f60da1940ec4c8771ec3789b06d18c67)
x87_h2_100)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_102 : ClosedState 86 238 (0x4100200000000000000000, 0x800000000000000036e1cfb080080000000000) :=
(br 49
(k 6 11 0xf12648d8da09912e8b84f07e3885f89711d12e3981f8e213c610638d717c5784f1f41c43e8931941c43087d19c35428857a3631c454498fa1946b)
(k 8 21 0x2a84485508a2f8530b20da2d8398c212e32845c3f08a07e298e207d08a4b85f1ac18424845066112298590e21b4328ee07d0e22f8590d616c12e3e8890fc1986e0e60e6388650451844488e03b1f41a84d0b206a3081d86b12e328720971ac2985b05b0d64484d0b21943089e0661c4228610da12e328ce0aa1c41ac2a8c20770fc1dd1721e2c84984519c24c7304983b0fc24c270e6368358670971dc398ca4c82a88907613c2c88a8938550971cc6b9263e89589907e19c3504987e2681be3b87324c651ce2882d8498511b4134398b218424c6704b8990ce17c9319420e17c19c6524c738e20ef08a498fa258238970921920ec768ee0a6164730e717c1b48b85f06a49824d171ac2682645d98612c4987319c47c3589304b12613c4b89a3881ac398972643c4359263282f8b508e25c484770ce12c096498ca3e88587d09747c25c990ce12e39c6d09912e358931845d))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_103 : ClosedState 86 238 (0x4100200000000000000000, 0x800000000000000036e1cf9080080000000000) :=
(br 61
(k 7 18 0x2087d05b09915e43c6504985e2c8510c20b22e8078271b42fc7d02d06e10426a3e4b8288590c20ec2e84d0e62781328b9271343e86d08a1f83681a8510ba1323687d25c4702d24616c2c84c8971b43e81d88900c08816c4b9de44c0bc710220941c81283310c25c3e913184651dc1263884107306a2885911f0e63084d07d1122e81d8732640ba094308932cc608ca2f83983b0221b40941c83b05e24c4b84d19467)
x87_h2_102)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_104 : ClosedState 86 238 (0x4100200000000000000000, 0x800000000000000036e1ce9080080000000000) :=
(br 64
(k 7 17 0x3e86d3ac878268e607d0da588390f61643f11d04b11c16c3187b0dc11c590ca578414630b612c18c1b8711acc70e51323f40824484986a12c310491123f42b0860ca2d81ac218311265a8e50e61b8194b51fa068190b50e61f41f45b094264328da2f8194368be1262385e04d17c7386521a2783691707e1f439c228f619424c350650da1f44b07b1ce2ec0886b1262e81f8b205e0e44489318c67)
x87_h2_103)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_105 : ClosedState 86 238 (0x4100200000000000000000, 0x800000000000000036e1ce8080080000000000) :=
(br 60
(k 7 12 0x268bd23e18618625c5d0d60fc6d8259150ca3693212e15e8888f8970ca358230a605f124088d505f12e328732646305b10d0ca5f8d707125c2c88b8d71b47b03d9091ea12c5f0430ca1341789911c1381d81b0fc1344f0470654746b07b16c81)
x87_h2_104)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_106 : ClosedState 86 238 (0x4100200000000000000000, 0x800000000000000036e1ce0080080000000000) :=
(br 63
(k 7 12 0x451021d8191e20c28d81f8811b4931290a60cce700c9023540f42d0760be16c338408b2184450da22624c1680c88116c208ca3d81147b03ca4e1b48112615449c4d0fa2588d87b1de08a3682d9322240da204991c21944489a24634c448e70fa2645f03524c63)
x87_h2_105)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_107 : ClosedState 86 238 (0x4100200000000000000000, 0x800000000000000036e1ce0000080000000000) :=
(br 55
(k 8 17 0x2c4148c92261c43343ca4604d22428826521096164791171c43089485105146c1f83f89726446c4b84b19c6d044a3e3bc2c8550771b4451271c2154224358931dc308ba2480a85113204c8b21b5170ce25c4d06b1262e8450ec37c2687906a224228610411741d88c8da1ec42c3d9320888b82644d08a1543c88b8e217449076168114369861ec0c8c90b218c6c8970c319a1542f9261c21b4308550c624c3593232817425c5f08e368648191943b42e8318a22c88a8510ba194610591e41ec768552647303987b45c8783387b49c1ec288491b4132368ca11481)
x87_h2_106)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_108 : ClosedState 86 238 (0x4100200000000000000000, 0x800000000000000036e0ce0000080000000000) :=
(br 72
(k 6 11 0xfc1781783f1dc37c398d717c17c4f0d50da1cc670e10ca3f81f43b0223746a8731ec1241686518e0ca398de1151bc6a86512641c24c671742f43287b1aa24c63)
x87_h2_107)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_109 : ClosedState 86 238 (0x4100200000000000000000, 0x800000000000000036c0ce0000080000000000) :=
(br 77
(k 7 13 0x1b40fe1dc610da1c4329321220ee4c865121184338248da0421546b1740928d83689909946c4b8ca3781ac2a87131c168378971946a8c606a12c0d45d04709e1fc378ca132369020633cc8b8db0c9132378379023985e84b1022c47d)
x87_h2_108)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_110 : ClosedState 86 238 (0x4101000000000000000000, 0x800000000000000032e0ae22ea000000000000) :=
(br 47
(k 7 13 0x228e112432849865076224690328690e210c93027926258328a60ee2d91a08903b1dc930d22885d02d82b08624c198530963f81f8531dc1dc9703092625c712941dc4985d0930ca1744b8d21b64684987f0560660ac2582a0941089729457)
(k 8 18 0x3f1c4278690ca0a61640fc4981585329411c331943c85d92109604f2cc931a407e12c2991a07624ca504b12613c691847f0158470462483f8230660924689624a0962489e25225c528a60a61243b1191260ec1687f87f076298638a50a60ec3c8aa3881983485524c24ca50763081e85504b24a0d41f83705610c298d220e4948d02b126528b20692943e44b0560cc1d8931941262581b0430a624c590c20960cc498ca0ec511dc2e83f85e92e08c1d8a504306630c25ca54842341dca50ca174348a60a20ec1c82187f14c108a507d0ee3281d84311213c7c8d21741f49285d0fe3081587717610c3f84b12e1f42944b8c2389262b824c7d15e1fc1f43f8ae0fe5282e8692341263f8ca03a0c43f89709e38829529042232288f91123b8294bb0ee0fc2e8f20e20fe3485111a1943b8791645b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_111 : ClosedState 86 238 (0x4101000000000000000000, 0x800000000000000032e0ae22e8000000000000) :=
(br 49
(k 6 11 0xd23c8bd14a19416e8f87084f0c2528fe1fe1749309290112617c7f15e4b47d02b97a0cc748930790a61441994a3347703895e0bc1f9860a53a4278770e224c8d)
x87_h2_110)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_112 : ClosedState 86 238 (0x4101000000000000000000, 0x800000000000000032e0ae22e0000000000000) :=
(br 51
(k 5 9 0x14a30c258774a4294288468ae2983b86a8e21fc2b83f8ca4984b8224b324c5b0790ba13c63)
x87_h2_111)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_113 : ClosedState 86 238 (0x4101000000000000000000, 0x800000000000000032e0ae20e0000000000000) :=
(br 57
(k 7 16 0x20e0fe8f89701d84f3845e9261f212c1983f1264744b94a0278631941e8fe1dc2483f8a60ee9483f85f0ce13c1b8531341fc498430ce3091a12e11a19cbf0771e62dc318be0fc2943185f0ce278a20fe4944b84b89614a18c1383f876164930971ca1981f91d19c49c3385313c25c7907f16e12c3c8b634825c930970931a45917424c14c3d06a1a42685d0370ce1fc8d053236224a50e10e22782985d05d09e3487f16457)
x87_h2_112)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_114 : ClosedState 86 238 (0x4101000000000000000000, 0x800000000000000032e0ae00e0000000000000) :=
(br 61
(k 8 21 0x3411a1d83f09e3540b4791640bc1b84687e07e10c1b87213c6103f09e288498710271128f88d09a2d85f04f04d11a2d8510c20a22c8939170b2144498f717c7311d25a0761cc8692d13c2f8ba04e04e5e8e502688d4942585d1640a29483b08624c8289e2b87581f8450b213c610b61122e8dd0498e62f81c8930a608457294164398278a51262b8510ba0b21cc6125c11a3f83707e0791fc1f94a11c2789703b05e25c2385315c0e65288d17c25c5118c0b4598271ba03a25c730430ec24c4f04b8a2318d201d4a41d82245b0ae1cc3085f12e2782f8970b6858631f41ee25c3b1291cc088268930c22782c92912e1121345107224c5707918c6701f42d022298590dd1440b4690f10e218c4b87600b1122883b0fd14c1083915c77)
x87_h2_113)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_115 : ClosedState 86 238 (0x4101000000000000000000, 0x800000000000000032e0ae00c0000000000000) :=
(br 53
(k 7 15 0x25c4b2946188991f0d205a528971ec1ec188398b22e83542e8f62882944b8f62b80f61b8530c2528c323231819c7f0a51ec8d0618610a6528630ae2341643087d1ec7703d84d0c61c43e92e09a18c4689e15c6f8448c51ca2f817c7111a2a83988919c374318ee29493)
x87_h2_114)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_116 : ClosedState 86 238 (0x4101000000000000000000, 0x800000000000000032c0ae00c0000000000000) :=
(br 77
(k 7 17 0x710248ae11a0cc591dc25c3b8cd1263181dc6309615c6111912e24c2c8ca12e24c36c24c2389713c771a4126388a60c21742481d85d1c418c770931a45b0930c604f24c318ee1f43485d19c1be498fe09e1442b8630822346d8278571c42e8be19e12c7904f0c21171261da26334174791ec44c3488d1260971c43d8ba11a1ec5f1ac0ee46815c4696e2f5251261fc144339171261fc690791ec73)
x87_h2_115)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_117 : ClosedState 86 238 (0x4101000000000000000000, 0x800000000000000032c0ae0080000000000000) :=
(br 54
(k 7 17 0x328314174228a5104298d90ec7b07b0f22245b02e9121c4328a50890d24b8be12e318448930fa1ec638ce09729425c630a212e2e8d60d20ec7c8930ca076288ee11f25c14c7f90d07e25c7b0c60d2174930210a21a43b8932942942e8d62b88e88e92615c3180a8931a42e88789317e528328be1dc7303b09624c184498fa1e43487b0590d224c3d8ae0761ec7707b1263983d8931ac24c258571949b)
x87_h2_116)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_118 : ClosedState 86 238 (0x4100408000000000000000, 0x800000000000000032c1ae0000000000000000) :=
(br 82
(k 7 18 0xf60311cc218930f60bc6509607d0ee7484f1623dc5b07714c0b614c650e624c13c6f1543dc3284b15c0ee4982706616c2b82b0961ec5f0170560b41f9070a630830849236318204630a616c498ce09616c398178774844841b86f1547283184f12619c611a40fc298670f60a60fd0d0554746b)
(k 8 22 0x5b81f84909a13c0cc408a6328278430b71cc474198ea12c35c930930963b8aa3840e68e8e107a0823a8ae0920fc2584d09e1542988e1922044482b8f72263283e8e624c1f88d83907e3a8224408ee1944987508e298b609611c4945b0ae24c5901d87709e6090f12106e3042d89205e10c3984b12613c551a40771f4930960ac2184706616624c5b03b87615c448a60b62048e89308e15c198e62f815c731660fc0cc4b03324c2383989302e0ac1f8b60b20c4278a63080fc2b85f16c1984723a0ea1dc2d84d0be298cb2642261f47306610c15430896096184219322062983dcaf1c235c5b11b24c6f064a020541383a85907a7781e8cb2027681e8962022683984917c124811170923786992613c6307d096037a363e8e10a62a8948be0321846905b06611c3e8e63588b8cf21620418c4085f1ae2dc3598a11c6a8f60a62042580ccaf0fa1bc34a421023d88487b1341ec6305f0aa3580cc6924c67))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_119 : ClosedState 86 238 (0x4100400000000000000000, 0x800000000000000032c1ae8000240000000000) :=
(br 57
(k 8 19 0x4741b82391d0930ec650d60b34b453024a5a24c178371a424c671291b224c6f0511661022cd290d60ce4994a092194198931ca3c41123c4494743944994a304770c102883f2941987a0de6c8328690a61bc528924d88f9291023d88d83706f13c3ac4d8ce0ca1bd0f0499ca3043d18c1ec5d91f06724c0cc238a50470ce348498de4d8498d63089492d0d6093124810ee1ec4741986f05a104238a526c5f01d25209c1d8378c613c7b8770d64c81dc498370f62bc4d83308e1e86086f09b2944903709211c3d89b0c43946c84a0c624c13915184570c70ee2946888111524c0622943b976204570331ac5d)
(k 7 14 0x1321dc2983d0be1ec2c84907b2041ec379360f62b81e84918c0dc15c4f05284f2ec9307b26c3c48a8c61ac0f6578631b23042ec5285743c8a83d8860891365289e31c6f18414c0ec2595e18c1f4528d90cb3041e8611ec08c1b869182498c71090ea1dc2382b8fa0e21843a8d20652ec2b8592943d93601f452a423d9761be4d8931ac2042bc408f626c498c71bc67))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_120 : ClosedState 86 238 (0x4100400000000000000000, 0x800000000000000032c1ae8000200000000000) :=
(br 42
(k 6 14 0x908b30af1ee948398398ce49815c1783f09e3985f0c61ac18c3e8ce1a4529360319212bd2d12630408e3e8d10a63983993622a0dc6f8c10ce528ee04c8e61844f08a24c1cc6309319c19c590491dc6f)
x87_h2_119)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_121 : ClosedState 86 238 (0x4100400000000000000000, 0x800000000000000032c1ae8000000000000000) :=
(br 45
(k 7 17 0x1ae0fc2388106507e3887526c3e42052912618e4d8e60c70ea1c4409361cc708ae01281909257a5a0494a44d8e60e62a83481905a308931bc24c204731362f8378d7126318498d610235c7b0e10aa1142c8449760f12bc1e8494840d43289b06b11215c4d8aa398ee0f60891dc3d97618c1ec0a63b87b2bc35a4224c38c7b82f0ae1ac3d8931363985787b0e63094a24218c1643193624c2dc498d61820f4528f61821ec6c8c71bc67)
x87_h2_120)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_122 : ClosedState 86 238 (0x4100400000000000000000, 0x800000000000000032c1ae0000000000000000) :=
(br 63
x87_h2_118
x87_h2_121)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_123 : ClosedState 86 238 (0x4120000000000000000000, 0x800000000000000036c1ef9000000000000000) :=
(br 61
(k 6 12 0x560dc2c95e10c1d43286921220a3092e06309a1442c92e2643481d85d09715c3e8c2278668570570fa1a43a92e20625c6519c25c2c45919a3983a8731623344b86b0711946d)
(k 8 17 0x24c12c969270cf126388b60690e21745b0a64b85a84709616c4b8931b40750bc0e8930222d82b86d18c1242b89714c24c6518415446c5b0da0ea40c2492e3782ed1520e0ec328c10bd0d21d4970431b4671f41541d43282887d1a49712612612632849892164670750290921d42e9130de0ec7d16c0fc338510c622a10c4b8cf1f42285703b0ca0b42a9261641d43e83f07d25c691843042d9190b210c7c83284924c6d07d0b64c8ee11316c3249709919c11c6d0971bc49824c34a363083689713224c1f44c8ce16c1f4498590931a44c8c23b83647d1263a8d623e0572dc648b11f444c3342a8ee194930498fa14c990b20fa1443842385524c6707f92647c6911716e25c6f0930a61a44b8ea398378630ba1d43886d0b20a21b4338751a41dc3483b8c20ee3385b0751bc1d47124c5f))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_124 : ClosedState 86 238 (0x4120000000000000000000, 0x800000000000000036c1ef1000000000000000) :=
(br 63
(k 7 14 0x25c1342c8650aa0fa368938d70aa3092623e45c1243989319425c748da06624c7d093104278398d63481a9070e23a8718750ce0ea38c4b8aa1643883886718444c4986719424c5aa3609246c4b8da3781390b19a1d2369290d90e62c88b882226278368d63d814c2b8ea1263686f0591dc0c4278570e61ec378e219e13c2a86f18431c670e90e63484986f16c3a4278410d216c5f0731ac99)
x87_h2_123)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_125 : ClosedState 86 238 (0x4120000000000000000000, 0x800000000000000036c1ef0000000000000000) :=
(br 60
(k 6 14 0x24a07212c1f46b0a619c2d83b86d17c9910b0971b42f8590d63187f0ef0fe17c928238770ba368971a440c8d87306d38c6f1250de0de4847f06d0fe39c378cf25c748ea12e4941cc6f0be1c47b)
x87_h2_124)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_126 : ClosedState 86 238 (0x4120000000000000000000, 0x800000000000000036c1ee0000000000000000) :=
(br 64
(k 7 15 0x1172bc2f86f0ee31c1247d0ea0ea17c3782f8690961ac379be2120689085616e09c178470be2181a86f0be0ba228923681b4c70ca35c4f04b0bb0629685d0e609943c248ee1b45b04d07a02a17c6d06f1943a8fe0af18e3a80d8350d23284f07a17441c730e705e3bc0a83d85f1746d07309e4343787743c79)
x87_h2_125)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_127 : ClosedState 86 238 (0x4120000000000000000000, 0x800000000000000032c1ee0000000000000000) :=
(br 82
(k 8 15 0x671de15c8e8e60931b43987f83f09e338398db07214c2b92e0da0ea4b8c11bc7d04b8fa24c3046107d2263985889719c4c8cd1dc43c378398cf0ee1bc7d0319ca0841886d01a0748692e164790308971b21bc218fa264132678f217c498d612109e43c790cd09618a3c8da0791323b81e8791a4378351cc810908170428d8728560fc299070cd2263382793205719c4102707e12c218690aa19c6b0691ce3d4378f23f8094970fe43c368368971e47b)
x87_h2_126)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_128 : ClosedState 86 238 (0x4102000000000000000000, 0x800000000000000036e1ee85a0000000000000) :=
(br 57
(k 7 17 0xba668e123a0fa1b43285512c770bf1211dc4f0198ee4743f08e0ee4747e8be0e10aa3b92110917c238ce1a21741543e9924b8329210aa1781b83f08e17c4088e92506e11c3b03b0be2044f13445c328d105e3244b8c605b85903f1f432a3a13cbf01f97e0dc1785d0ec10425c5511c1f41e8350da1940ec368aa2f8b60ee1042c87d12e17c0ee278690aa9081789718c2042e86d0be2681544716c57)
(k 8 20 0x720941e83106e14c5f0f60a61246902e8fa3843d8ae09703d0a60ec5f1f42362242b8fa0ec6906926424e3d8a21341123d8b21745b04b85a0ec2e82184f04f0dc1f8470270622f8fa09e1247183b1a42d44b80e8271f413c6908a2b8c20ae0430762f86105f08a16c571f4551210c216a35c184bb1f46312109715412e1a83b16c3185306125217c5703507614443c2f8ae3d8ca2123348104b8ae35425c650891a648c5a90207b0c611440a4e45c124308ba1546919c0fc2041d8be0922044f012c448b634c2f833204248ce09238c8a85b0ce1f43d92e1ee1ec4b8671940370a6224610863e84b0aa0ba14c6912e16434c4b8dd17c0f61842985f1f46515c6d03d9271a42c85d11b18c3284c8b503d06a2483b0ba2362b8651840960d4490308d2334318ba1946705f0520ac0ac2184f0ec4a4570ca3682783492e1841d8570ca21e124670338ca15c6d15477))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_129 : ClosedState 86 238 (0x4102000000000000000000, 0x800000000000000036e1ee8580000000000000) :=
(br 53
(k 7 13 0x1823dc328690f70d23b8e503f0ae12e2f8158ee13c6d09704f0fa448368ee2a81f85f11f2243e82e8ee23217c6d03e8761243718407d1141e85d0aa1b48916c1842685d0ca1b42d8ce2040fa0ba349be16c4941d97e13473)
x87_h2_128)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_130 : ClosedState 86 238 (0x4102000000000000000000, 0x800000000000000036e1ee8180000000000000) :=
(br 58
(k 7 16 0x2d0c61aa1dc3d89e10c0dc3b0218370d213c3b1fe3c46d04492e1b41b46b02088a0bc6309614c1b4771540b40e44c87b25c3683b16c0be3ac9705624214c4f0e316c13c630db0dc12e1d8da3086a89719c4243e9022125d84b86701b1a6424298671846505b0551f42ec3197e2260fc7b92e19c73)
x87_h2_129)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_131 : ClosedState 86 238 (0x4102000000000000000000, 0x800000000000000036e1ee8100000000000000) :=
(br 55
(k 7 14 0x8d89913c21810c3b1b42a86702e8763c41742a85a05a25c7518423625c6101d1b42a86712449c8b8c50ce1543a8971cc37c248990ea19a49c239ca0ea3387719425c8d84b8da2363084f0490ca1cc4304519c630e51ee10c0746d0aa0d23043285512e30825c7b19c0bc2a8971cc570e31e21ec1687b8971cc3046b8920ba46c3d8390861545707519c5b)
x87_h2_130)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_132 : ClosedState 86 238 (0x4102000000000000000000, 0x800000000000000036e1ee8000000000000000) :=
(br 56
(k 7 13 0xe50b21d4678248690de1941d8ee0ca1d46325c0fa4b8d319a2ec25c571841aa3b85719c4083945716e19c4b85d03712e07e25c7d0be308828571dc6d04b8be12e1f84b88e12c17c4b87d15c3088786519c25c2e91f1dc73)
x87_h2_131)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_133 : ClosedState 86 238 (0x4102000000000000000000, 0x800000000000000036e1ee0000000000000000) :=
(br 63
(k 8 20 0xd50ee0be2480d41d8be2283907307a2b84111f0e51822985b0ae388590970ee0a63e85f07b0b21c47308232812c398e209e3342f8ca2680ee388591141983907d12c17c398258211c45703909a2d82c84f0ee14c651540764348d92b1f48b84d11709a2a81a8551941dc6889709e0f42c8ae2363548b87b1cc690330ae1a42582b8730f42285a8530ee25c3502f8e214c650970ca09c3482b88a2a8948990a6268c20290620841c8431f40f44b8490aa3484d04916e10c3b85312e328878c2318388990e30ae3c50911d1c20cd1b0c93041cc2288e8ae3480850f0662188e8f91660e61a43e8971dc551b40730762791d0fa2588486d0aa25c2505e242134368823a88490219a0dc8784103509215c690410d21b4878aa3381044b8470b2398d705a0e60ea2d8aa09e1cc165230da324690471ca25c348571f46f)
x87_h2_132)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_134 : ClosedState 86 238 (0x4100008000000000000000, 0x800000000000000036e3ee0080000000000000) :=
(br 64
(k 8 16 0x338c91d24247b12d0ce10c4b0310ec1ec1c4570762d83d81d9d20646b05a8490da2f84b14c1b4249250493445d825877484178848f60762d8c60660fc0cc1f91713425813c4d07a2b83685f09a3185b8591d4731090761d22d86b08614c1b41a81d05a0f43a8c63c81652720e43c8b84904b0d24740cc5f08e3682d0c90a62289285308a2691219a2ec0be1d463096164358448f68e8330710ee1d414c590e61682f8af0e62084711d0a61d50905716c990c516a16c1e82503d11c1345f05a16a454351271a61242d84d1140bc238af0be0d46506508a3b8708731d529)
(k 8 17 0x35a524842d84b0270823985985b0961b41647325c0fa258218f90761c41dc7d0aa13449c4b8da3583242688a0fc1c8a606a1f42281a8d20fc5b0388970be5b8e64c8444530b625216c730690b62562980c42c96e3987125c25c3e84305f0fa1dc238e60cc1d85304509e0ec3b8b64c8ae0b64a42c4128e60561c4571ce0f9053424bb22232c399323a8668928ef1da0d4670168490e6928961214948382107a1641b44b0a64b8248531c60ec2243e8cd32c32c7312e07609625c6d1ac9901242ba3a14c4b9322244d1070a62424c883873224748be3182090919218c424648e60da3481791d0da097034cb06d0e6898398be0e60ec2b8e206a0ec39a5a4c8268708470b613493841114878352247b))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_135 : ClosedState 86 238 (0x4100008000000000000000, 0x800000000000000036e3ee0000000000000000) :=
(br 55
(k 7 16 0xc63c83a81a0ca11c430a618e3c44912719c23a1046d0cd1341344b11d1da32c6904a11c1681843da5a3c445224404105170da2522b8114890da1e45325c3a41d82306610c2983684d0aa3182992d1cc14c4484d4944b93208a0f2408990aa2246b0c91151c619c9902f0ea4b8fa0ea0d61ec9912e19471)
x87_h2_134)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_136 : ClosedState 86 238 (0x4100008000000000000000, 0x800000000000000032e3ee0000000000000000) :=
(br 82
(k 7 14 0xce0fd0916c3e4238f60764743b8a61ac1b414c3a89a0b41a83d0921a4730731ca124368c60a60cc384358470ee1e8750ce9481dc530860ec4b4108b60e613c3c8c61d22f41c84f1ac394398471ec17c3b82f076929320f90de359090b614c19c3bcc50de3182643596e14c7312d1aa0621e51d04096e928f624a19c3da524480fc5308616c3982f85b15c3782646d0ea16c2b8610ca1a43c8f60e6264044b1242318218530c61a43c8731ac97)
x87_h2_135)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_137 : ClosedState 86 238 (0x4100002000000000000000, 0x800000000000000036e3ee8000000000000000) :=
(br 75
(k 7 18 0x3241d42e8713641dc648750da1181187d0a40fa678861a23948c8770e41f4464610ba2986c919164464690690da48c1d87d03699e3aa1209632c6e8298771bc990590353641c46c91926434838a1209a1c44c8a6328918690ca3742089918c264919090461b42986684b1642646315c0c21d4388da0c245c2681d0de1c44c8b20ce1d4631cc0ec4c8888ff0591cd25096374104258690ea368818590a62e82686b1bc79)
(k 8 17 0xce0fc3485f0b51bc1344f0f716e13c730731c41ac298710ca17c268c61dc15e1a4f90a632449c378e64252503c85f0ba398e921206a1943585f18c3ba5a09e16c0b6908790341e42d8bb19c49c178431da39a3207a1e41b40d06d0b6174671251cd2907500887a1d41d8758811741746309a15c6705b8b211c2585303d0ea2785f0cd06e13c5d0ae06a318f224e0ec2291f1170ce2e85718445c15c2044f0c609a2c84349c0d2908591d4731270ce15c378770be2d91207a1ca3684d12706e19c378811942f82d86d0e63a81b43a95e3b84b43f0ae06a1344f0710c21cc5f1130d617c6706509e1c4368de9081e85b0ee07716c0f42d8f20ee3087303447c268650de0de2d8ce0961a4398da9480f41b86d0e60681185f0b619439a260be1cc369028c93202b1b40ee1285716c2180e52508e18c7490919c3981ca408570763385b12505d15c610811ca399120f70ee3682f8ce0ea2d8732647d))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_138 : ClosedState 86 238 (0x4100002000000000000000, 0x800000000000000032e3ee8000000000000000) :=
(br 82
(k 8 16 0x318f20572ec731091ca3346704d18a10c1c8250ce2d82389098a18c278da0f70c63c82b87919c484348630f21d414c591cc0ee7587307615c6106f16c8903b0ee3142049684f0ae17c1c46f484990cd2420670948113201a19c1cc991b40341cc8919a2645b1829484486b0ea1321b4bb0890ea264730e5184608fa08210c328730990ea0fc3304d246194398328731843a8da0861cc298651bc3e81b8430f2484630531ac2e8198631dc0ea4c87316c2643190915c97)
x87_h2_137)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_139 : ClosedState 86 238 (0x4100000800000000000000, 0x800000000000000032ebeea000000000000000) :=
(br 76
(k 6 10 0x12415c3a8b524e2d88c8448b61ac6709690f24e578671840d29485b03b1ac2b89482b1f46d0528b20c43683185720418c7d1cc1b69282b87317c0fc8c8e20ec076638cd29479)
(k 8 17 0x330960ec49c6b0bd05e484358551191647303b02385f14c0b83f1544844f03b0963385b1d40c45d84906b184398a20761ac2ec4f03b09614c358920d60ec610b316c6f1210aa0aa5985f18c0563681b46b07614c8a8631841b84f0b61da0ec2f8ce0660ec2d8631e416c31a1e2e80a41f8631e411c1583b06618c218c20f217c550b60b618c359071aa0441d8ce23e074188591cca50611b6294358968b618c25216c6d14a0c42c8e62b8388a509209606c1583307614c3341883d18c08c9692907d124528d6338938f70f907d1752d1120451241ea520894a4258630892946716c3543881447d4944b4698674a40360bc128ce34c188ba04f1442c8692947301a8338b21a4a50278474941a83b0df2941f8ca0ca14c3d0570e64a49081b04a0bc5d1e481))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_140 : ClosedState 86 238 (0x4100000800000000000000, 0x800000000000000032e3eea000000000000000) :=
(br 75
(k 7 14 0x858d344c399320e60e6958990d62e88c8430a606a398991a44644c85b0e61762e85117c3248988c8ba3a8118431662ec6f10720246c3a86f1320860f45f18c4a4908730c61bc710389662ec358730c63283983f0c62ec858fb06b3aca5)
x87_h2_139)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_141 : ClosedState 86 238 (0x4108000000000000000000, 0x800000000000000036e3eeaa00000000000000) :=
(br 56
(k 5 9 0x339aa4742f853129076114570da1bc0ae0fc5306610c358630e71bc79)
(k 8 15 0x8586104b19c1544b4750a20662e8690863584c8510ba19c3485b17c0923585b0be298168430c70863482a8ba086224990d913210c2e8d623e1d410c990d23388384301b1a40ec188ba2645f0448d619c2f899096174531f441c2181d8431744c8218d206d12c1983f14c4a41d89909910c2981a8751a42c8ce0da1d4348d63c89486b08615e0663486b086334790990994941d86b01d1d40ec4c8be3e83e8b60fa0fa2245f14c570238611a43686b0bb17c2d83a91f2160f40cc2e8aa1643344308915c19c2b8991b43fc1e84c8da358f23182b8218d218c2982f8ba0be338358510be0fc1c84b06b072264278671d42e82e83b0be1d4570570be14c691f46502d19a3fc6b86b8860ea15c2686d12c0bc690d70d215c530691ac3185f0348af0a62244d032364132578cd15c164368ce075164218630ba0c63686949479036a1610c328198991ac228230ce0862b8531f46f))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_142 : ClosedState 86 238 (0x4108000000000000000000, 0x800000000000000032e3eeaa00000000000000) :=
(br 82
(k 5 8 0x861ac11c2e8be0861ac368ce1bc1bc0e8ae1da1bc848531a44842d86b08614c7d)
x87_h2_141)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_143 : ClosedState 86 238 (0x4100000000000000000000, 0x800000000000000032e3eeaa00000000000000) :=
(br 75
x87_h2_142
(k 6 11 0x8c9130b23942b9250e508a16ca524224a1646b0bb0c61ac3a86f92522414c791b64c89391707508a338368920ea45c4c84d1e48782d8e10ca1243384f29481))

set_option maxHeartbeats 8000000 in
private theorem x87_h2_144 : ClosedState 86 238 (0x4100000000000000000000, 0x800000000000000032e3eea800000000000000) :=
(br 57
(k 8 16 0x1aa0f43e86a8ea0ec3585d0be0a20f4248790d21642794a0431d409e1bc810865286284f17c8904083b0be11c890ca354348792642ec368430790d64c81386d0d62ec1290103b2948106738cb30b516e4943a85a9251b40d6248148da5282085f0ae3c83b46f09218c928ce0ce0ce8f81d17616e4084081d14a164570d624a11c6d224242294338f244c4488126423a1d4f10674941d82486709a378938ae1a40e27c91d0d25283684f03a0d216c2684b07e408268b21ee1343c8ae04a529121aa1a43c881264af4a41442586305e0bd1b4268de06a1541083709a18c2d8ae0b63588e85d1aa3e86507d02b8b22e83f0c61bc18c6904b2647905707e12c2886907d0ae3786319c0fa188271b603a1f4570de18c1ac2b87b85d1e459111132368ea23a14c3287d29497)
x87_h2_143)

set_option maxHeartbeats 8000000 in
private theorem x87_h2_145 : ClosedState 86 238 (0x4100000000000000000000, 0x800000000000000032e3eea000000000000000) :=
(br 59
x87_h2_140
x87_h2_144)

set_option maxHeartbeats 8000000 in
private theorem x87_h2 : ClosedState 86 238 (0x4100000000000000000000, 0x80000000000000001000000000000000000000) :=
(br 81
(br 85
x87_h2_2
(br 65
x87_h2_4
(br 75
(k 8 19 0x8a24c488488d60661146884982d0be2e8511011221942f8c63b8328890da3f847c288c924c1943688f0aa2e81e86d0b219c631cc18c6989109107e23c730b31fc19c6d1130ba3b8d206524c7f8571ce33c488e20ce2f48f836893122398144369362d4770510ce15c7106d1fc6f04799218c2e8db0db11e4484d0be136378710ce0ca474930f5136126388ee3a83982d08a1741cc2685d2442c4711360a21142e8ca1363486f82f8ba3a90e13618c118190ae05f17417c632f442c3f89b21c26c6f09b1a41848c89b0de3a8f20510a61ac930290ce4385f0e224a17c388e70ee3482e8b318e1dc388e71d4378fa0ea1f41d8d11ca1c41a46d0711643ac168dd1dc1c4738ca07615c369221ba318178770ca378828470761643886321c164730ff0e21b44d86f0ea3c8f60c60fe10c2a90e1442fc3c8870da3a83c8f61bc85)
(br 66
x87_h2_8
(br 67
x87_h2_11
(br 72
(k 7 17 0xe617c3386b24a0d617c2d873234174838890c21ac3986d0ce1aa114770ca4981cc8d0ce224368930ee2882785f0ca19c358730ee4e83882f97a2340a84e8ce1863b89318c2348883b24a44c2585d0e70d645c4e8cf1c413a3b8630da1cc4692611a2f8d224a24a1ace708f22a275170ae0252f44e8ee05f31c7891a24c24c3b8468d232838471052234498ce3784586d04111618d170ff0067384586b0da16c318bd15c2f43486f1dc7b)
(br 77
(k 8 20 0xba0c21ea4788d1bc1443188d0ae3884e8b10a21ba1442a85923c770d20de1a43182a85b0de468e60711bc4342f8771a47f047877052378148c60de1cc3b8b1186348da0b10fe18c712221a4378fa1ce1c41a87d04e1ce41caf19e35c1ac3887d0dc2343f09e1bc0d61a43793a134368fe0da4783f8310da0943788b1943342d82d0d21943787d0a23b90218e40c188d906322a2f48f0338e24441d8fa0961bc7f0da0fe3b83f86f0da1dc811d41a49288105f18c1fc3e8811bc204748ea3c81843c9ae04f1c426a4e1ea0cc2388a0823f85f0de09d4948986f24e1342f8ce07a1a436a2e07135c408c31fe39c858ee0ee0fe309030e63a87491321e3281883d2347b)
(br 62
(k 8 20 0xdd2508911a24c3d85b08131c4f08d1121261ec3b07b27431c2d8931c4470930b60ec530930fc0e27f80c87506a4086393a2246707507613c4692910b2744487085b112358be0761ca3885f1261861c44993a3182f41383b09e4983f1ce12c0d4631123f810c328c7204498670be1fc19c1d85f1a40a43f89313a3184e8499ae3dc7b1b42343f89305f82f08e3893a0e232c408ce08e148498be3786c8810323e4184490930be1ec8902d1124e81ec8113a224671cc1261d8292221261fc338e212c0a46301c43724c6589d0c62f85d22c1f62043b0930860ec2909317420a3fc930ba2f8408de3b82585d0d21bc79)
(br 61
(k 8 23 0xec2084d11a40810c5d0fe1ac498218ae0ba2345b1c413422c498e22345102690222c0b46f12612c208b20e704a1142d86f234499271841c430a2e04d11a898229291c42343b126126358ca0961046d04d04d24c308d21161848b8f2102194468e61a64241442c87343c2d81d84d1a48904d0670f21a4368fe24c6b8650150fe0b4828930da3883886f22c1746b0c92249d03f8f20ba4e84e8e21a40c215c4e87f126458310191146505d0d24484591a2f8448d709a1143688d22e0e21344588d1944e8c617a3e43f8930c6274368ea0e21942b8669260460dc329020b64481b92d2461ce3893a1023ec6901513a1a43781917c77)
x87_h2_18)))))))))
(br 85
(br 79
(k 8 19 0x7313202a32c8982485b0ea13c308e244411c228751bc7f02e8623ac1323f86b1243083885f1cc7d04c8de1f4388f20cd2648883a8f2408888710861bc4082786f1fc1843a87f0e20fe378da16c26c591110de2b90a0fa1d41889907f222114388da20e1a44c8e61363083087d0e2264790452321843790a418388810b21944643e8150750ac6703589642c228811fc2d87310b0fe0961747d1e48704909a154418158c70461fc6d0c90ee1fc4190a16c3082f8831e4890790c2224224309ee0be2b83284642c2646d0fe2042c85b0431020e42b87f21c2048511b07e0c2838530ba214389064582c85d0ca117136628770ea3688c86f09e22c850b610a3081144586f0160548505f016368ce09a20c7923c204608438fe16c3081b8450c2428730408830542c89922c8d)
(br 78
x87_h2_21
(br 69
x87_h2_23
(br 67
(k 8 17 0x2342ca2a11a11a1a98e17414a1e91b0aa32c248310690fa3383e8960b21a46f8570191bc2f91209e40c8d1fc11c2a88907f07f224b711a0d61743288d42c3642e88946442c8f0470ba2248f8de4882341e98e0642e81f4e511a0fa258259121bc7f0ed0690de278892445b0750861ac158b70fe11c464910408a51242a8191220746f1cc1964943782d47c3283b83145c17c3283507a408690731d4224398770962a83a8ba0961dc4491e0620ec2f85d0ee3e84d85d0ce1f41b853294790b70b2464158178430d6314810fe1fa16429936114114728771bc11c188771f485)
(br 72
(k 8 22 0x2f8fa1c417c6509e0e2294278da18c2243c88d0be2946b0d506a23e0c63448d1547384708d08e228678471943f44984729431c610d50dc1a42a8590d67a8fe09e0f42fc358da0c20dc228fe3d83587f126184318ce04b2942e86d11f072174790fa19c11c2e8e22063d85289308e19c7f1bc4942785f0ce1ea1941b8a51da3f83187f1bc7301b96e14a2f84f07d19c1f47f0710ce2946f20c09e17c7104f0ce3d8730de1e41bc338fa0ce1ec378730f21b4590e71fc13c3987f20c9b03686b0f67e8450191a6308248890c62945311a09318c1d86d1f40c27e8528fe3786986f07f02e18c108124d8ae08d1ac12c5284f184328358da14c1ac5b08914413c6307b15c11c2787f20c1fc7c8630fa338298830c63782c86b0da3983590d2061443f9364281fc2a97a3441bcdb0472222946d08918c0646106119c8f)
(br 66
(k 8 20 0x33c4f08e06508e1b8ce0820da3347a8810dc3d4450c23f82785516e2246b0750c21ac3d82186b19c2dc8284f1b42894a0368fe0bc3a88a4644646b0a5224374388c214a298ee0821541841c88135c1687508e1ca228388811dc0641b4d91ec1dc3d94a1ae0fc3f9123781fcfd01a3848c82a88911a358430a603a20433855086378e606e09e358730610e6338668a50ce378388a51dc79031a4a1c4114298d60c23e4a50da1cc1c4770731bc5703a86b3742043a86b0fe898610451bc528378e32262946d23c09e1dc4688f0dc10c4506d0ee2985b8c21ca3846f03b09e1dc369192948306d07f0de2cc3586744c1ac728410f29283b0b30a218c378e20632241886d0631bc1a8210391121e4770765281c8e522a4183b84b106294611f41ac8985920a1d418c369062349b)
x87_h2_30))))))
(br 79
(br 71
x87_h2_31
(br 70
x87_h2_32
(br 69
x87_h2_34
(br 66
x87_h2_35
(br 67
(k 8 19 0x1271141a8338aa0aa3a89384c8630d28d8338920c61ec7932c1f411c690ea1dc264628d61322a82585516c399061ba19c2d93606e0e4228418aa09b1d4228591121290303910c1885224e1a42a8751360d225c249964644643189b20c4d04f0531324b84c8aa31c218258b619c5f07312e8981283d09207225c318f2154968628690c61543c47d19c42c4481116c398938991362244f1743946584b0b22360c4158491ac2f4398310ae4183ea260f24d83592d0aa1e4398ba3881d48789b18e3c81587919c26c338b618a399020a644c2a8390150ea0b426902096154408691c47f0d122e12e8581c8531f4a5)
(br 64
(k 8 19 0x528490638eb0623c41b8431360be3881a15e10c0dc711243e43d84309a1580cc2984b1362482b2946d04705e354358650ee1d443c3a85a0ea378908191263482489b21209226c6d1a6528fe10722e2f83686f4741e87705a1d41d43889a1d214c6687b294348e6136294194528f63c41d42b8a50ca1c806a320ea1ec5a8a51e2124928de3c82387f1360fe0d21043d49c1684c90f1b40b4788b50da3a86514a2d81cc2b0371242d88c8f22e83980ec650ba114eb06d2dc2783507506e4a4678fa19a1d41d42385f1b43f9121d60440d8b60b611c2287d1a443c3287d08a378448571ee1dc2187f29467)
(br 68
(k 8 25 0x450d608a174630d21dc3a8218472123e8318620be1743487a04505f10c1f84f0ba12c17c770c62483191702a114570570961f46b05f1d44242f82b057134238b20d61dc174630440c611449236418da06210c1dc2e87d0be1ac4922a25212c358ae96815c6d15e1641345f093174358178c6086348588391822bc7708a83725c3684320c5506b06f0be12e4198e1e21d81146f0a61dc3587d0a20222e8631241f4d50450c62b8c218e0c64b86d02208a1d44c8830ba2b8770631261ad0705d25a2bc368971845b03b0b60249091529432415c930961341245f0eb0da24c2d8ba02ca2a63831126528618cb1bc6706b04610c7f81f87520c8883e8961bc494418390de30c5d0cd0de0ae3085b2940ec3b9be3c81343a9820c21bc790b63d81486587b0da6481e8990d24180e4831541ac3c8690c61ec41a2208a3788784713434c348670b618c3587b2947f)
x87_h2_41)))))))
(br 78
(br 69
(k 8 21 0x7391f054108ba1f40d4278910e21842e8650290ee3983885d0ca2888b8d70ee3680b89119c2442e8610ca1b45b05107d122248d90323592604d0da1f49707e23c778618ca22e2f84b8ef19c23c7f07f39c428f625603a5887b0fe0721249318c0ce09c3b897484688708b112e368368f61fc384618470e6498de10a31c2183f09b10a0bc1ed051fa1ac5f09e4340da0d43ea2a1ec2788519c37c3d8de22244c2485320e0be338fe4082686508a11e3b4588451bc1bc078a20962241fc258be16c3386f1171cc810498de2c419c810a22e83392b16224c4b87f0de2044288f18c5901ac37a56588588530ce4983781503203c511aa41402a094378972c4498ba43410a126229de17c4482909a3d84987b18c41c2e8670a61ec6a88520457040a4e2142044989613411c6c8a215418d110b223e44c2584507b08e288ca06a12c499221020d49384906f3cc258ba0b11648f831102398498731dc87)
(br 67
x87_h2_42
(br 65
x87_h2_44
(br 73
x87_h2_48
(br 71
(k 8 18 0x1cc3b9620fe1e4368390772c45708e84712e4d8c30761a225c730db0ba17c531d40aa3fc750da2dc2b8891442143f81787f1641dc5704b8b215c750da31819c119360590ee4d8960962184b83b0b2074138e60e6428368590ee2984d8910971cc5b06d0b2318218571362f8898c90ee18c2c8ca37815c1d84b0a60bc678ee0573bc4f09b1fc1fc6312109616c298630fe26c590530c626c1d47309b1fc2c8da3485886d0650c21743687718c3842f8c31bc08625c6f06f16c368a21862245707c8ee13c3185912e3484b86f0620ce2e8770d23a837922358414358791d2244898152223680fc6d0a215c4f09606d324748531dc268630348893bc4884b2262f836836a4a26c8c8de1747b)
(br 43
(k 8 19 0x4880f25989b07a408910913a4448ee0460cc408488861e4428891bc0961bc7d0f22249709b0ee0dc4b8a61b21744887110a25c12e3e871202134448de1223a4428891dc2050916c244388971122041e42d8911123b8c6026d2905e1147d1d22444096630c1f44887510a204531121122046319c12e1e42e8914a47484888118c4481d8ee358588210a210241c938938552bc48a520594a4428911123a4771360d5204618b10ee2e86187d06e184630771361546912e1360d44483c8fa244428971bc25c25c2507d16c1b86d10a3a8e61221d21bc4887526c09c4d84d1122122248116c1364086f0ea2985b8b110234c630b709116c2584d8de1d4731fc26c4080a43783913c1e8614a44347488108c26c1c88630c2041c8a60da13c40a121020e4630750812dc378368751fc4b8e604d0e2948470a61222f8970d63c8408390f24287685d0de24a1fc812247b)
x87_h2_53))))))
(br 65
(br 66
x87_h2_55
(br 69
(k 8 19 0x4907787f0963c8878971849904d1121ac3e84f0be2f425c278359623251f0972645d0531322443e84b8ba2883f81f8492bc4646706d1122f49711f0da648708c31364c8c603995e43c3387d41c299111324084643f8da0fe0fe4489a1142a8248c223e45c2485524e1843b8ef1222e81fc48a36338810731021549913637847ce71de2bc3187f08108a1fc6f12e0de25c9907f0de258e223e21a1f4258632bc1c4738de2641742a8ee1ce18c2b86f1363387b84108a1243091709a3f91a1ce13c318598531e6264698fe0a2174368ee0ee18c670af0ba4444c84c8ee3bc6f06b0fa1748586d25ca5026917204398124631b42a85104d0da3089105522e15c858e71bc1ce248ba0ba39c2886d0910c215c6f1023382b8b606a25c2e84b2948f)
(br 71
(k 8 22 0x1742486925c4088d06312e1a42f83488d1ac5b04b8ea2342d8468be1a4550c71b612e36c638c618e36c6b1840c63a4278cd1842a86b09207a154468d20d2268fe03b154144074550be13c298ea1743081d8d23987380aa2e83917a1351523409c228d205d31c6107f0ae24c308c619a2d415c498c62648119c06a25c2044f1d42483d0618e71245d04f076204570810822682045f0e61745303b15431c690350aa2d86384f1fc0b62e83b09a0d42044f19c10c2785703b09e1fc4089a0f42a8d61b631c611e408e3a9250922042f47905d42c7381484918c4981fc7509a1cc308d224e25c858231171a4298f636849c3f87306947cc70f63441746d0c236c1fc3485d0da0ba25c3f84b1ac308c61b60ec278870f62b8348be48818d1b0810da0e690836881464671bc11a3f88107b21e3641e84f1b40741884f11a3983487311a338268db24448c2489909a1543492e0510640286303a05c5b067174a5)
(br 82
x87_h2_61
(br 64
(k 8 18 0x3dc4681360dcff3745792d05e0fc2781a88d1ca3b8728be1bc3345a87121c7306687b4849381907d11a1e82243b87511a9683ea4e5d8938992d443c178770ae21c1f84f07d17c468e60fa1341f44511a248b612d0dc0ac18c0a8922381d4af0fc33c738c713c0dc298be0752bc6f1b44241887d0bb2d44844903e9ca2d4430b522a1242288d16c278114af0be0d42e9e20ba1143589333406a1ed1f07b1142e85f1b41242084310e13c2f8510ba14c378350fa3988483888d10e2182285d11a2d87315c394398890ee1142f89086b1262245d2646707d8730f40866281d21605e10c2b93214c5d05d0b411c1d83f0860ba2584f0a615c750570be1cc8c8531341ec1783707e13c3385f1b40ae9283f0921ec0dc4d0ce2646b05f082134368b621e13c3987526c79)
(br 67
x87_h2_62
(br 76
(k 8 20 0x8904309209c2a81d1a43183486b0c62e87505d0fa2f92e12e12e278370ae17c378ef057234610350c624c90818c3b49418c278410fa8a85703488646c138350be4d8fe0921f41a8638b71363f84b8350c21ec4f02d0922f82489715c268b61fe0c29181f4bb1e224c7085b0d625c2289219e1143b0220971f43188906e144268450e2234308550d22b86e9360c61147f19c0c40fe25c3147c0e83b03b4a41fc4f1cc0450d21c43a9362dc7f0cf0e21d42e92e0c21c47289e07a1a43885d1cc1fc2b82712e2d87286108a25c3f8690ba24c671dc12c2181d8730ea2a82484315c2984b8c612e18c3f82717c6291703b0ae0d48781d84b1346103b03a18c618691ce42c5d03f8c60ec2785f16c0ec3993607615c3f8d602a0fa1984d0e713625c4f0d6338678570be39c7b07307615c3f8351dc79)
(br 60
(k 8 16 0x638da47c1390717a16e47c770772222981389b06605c4883503a3383b02f8151b40ec7d0110610ee38a3e06a0743885a17a08c4d8aa318078c30e70e6244618368772c51f07707609c6916e0fc0da3889623e4a42190b0961b4154774940a61552122e1841c8891a2318ba0fa1345b83ea4a1540ec3b84f17a2dc488c31740ec3b8d209108e3e88912e1546315c1b40da5b8cf06d12c3185607f2d4198cf0ae1088386a0fc33c2787f14c2bc2f85718e25c398ba18e0ec369363a81743192e4b44b47503a86325c4707e19e1c4238e713c2b82b87517c47c9484f06a1b46706d26c7b)
(br 56
(k 8 21 0x25c390970ce1dc19cf909405d0e50d13c0ec3b8f917a3a81384717a25c4d06712e0d83d84b11a19c0ce6497a11461030a1a1f225c7503609e1ec1384712e06c4d0c44b42781b83f16c14c9705107e1a4198ce0c21d47748425c2a84b83a89e2d8670bc14c2d8928ba04e348750f60ea1ec1905a1f20b45101d04e0c42289212e0f6718450ec4304887d25c2d84b8c21540cc6724c08e4b4610972442481383b16c1141d89308e2a83f09319c1ec3182707e1142585111a278d604b8f61d8c70230ee31c4889b17431c3589718c2487387709218c4d8960ee498da0430924881143b9222a824891045092218ce0d6308931bc0cc25c5b8ba0771742a89714410c6906d12c7308d06e10c278248c10a630813c910c22a8908611221ac4987716c136278b12560cc2346b19c13c3a87b12618c970270d60c45b83f09e25c7315c09724c339623340cc690339622b84f0d609e2c43489b1bc7f)
(br 55
(k 8 22 0x944d0961d42985d8191b407f1351b13c1442684f04f0fc0741384f14c14c2788d1747304508e0b44486b0fa234298368ba0da2686309e2486388b8931742288d89e0b41a48b87d11a2481684911a3181d15448c6791508d04a13c218551742242d06d1122c4468921622340e8e63082c42285d0aa2482d05504e024468e60734849391b1845f03987f46c278490c243c9b01da3614c13c22892092308ae0561fc1b427a420dc6383685f1123042480ba36318368e64883985d8190e67482a87f0c60c646a362441249303183626c174228761cc61045122074278ae3382446704d0ba2787c82708a2186785709e24461045246368f60920643c491036a36278228350ba0b42b82e86d1246105705a1242989b15477)
(br 57
(k 7 15 0xfa05107e1e8d903f26c17c1687f1840fc2789a0a23391a24a0aa4688908d16c4944d12b0621046115c4b43b87f0cc25c9286d12c0ac1f82d0920fe25c1d03d242324770152223683f87707e1d88f91114c0d42a81d09a0ec671a447c47c178431b44886a8d60d64683683b03a1868f86b1a45d0af09e0fc3dc9684f17c1781043696e3f89281b52517c3f8b60621b46d89b25c75)
x87_h2_68)))))))))))
(br 66
(br 77
(k 8 17 0x678478b216c2f85705719c1550b0e623a104478d64681acb724a08613c2b86b2342348f04f0f223c5f0da318248730f20dc3683c87319223ccd06606a15c3f9ea0e614c2ba120761b45b2044b85b82103309618c3b8aa12e19c2da0a0ce35823d2d0ce1cc1d8f23a83646799a1648287506611a2046b0f23d81ac3fa2e48c208235250e244c550d90921643a8ae0d61fc7d0450b23383f8cf1e61d45b21c0c223c3982a8d6808570822420ec6d03b0e615c368ce1ae42c6783f06a13c898fa0ce0ec2a8fe1eca5)
(br 71
(k 8 22 0x1861229087f09e21813d131ba1b616480877294408408be2984491112c4742984d0822046685711a17c48819853294234228571546b05714a204848b602d1dc3a8910aa12c4681190905a408928da1c630c488d60962f86d87f0ae0bc448d3294630dd11a2c42282590214413c448ae0a6528408b61de12c268a518c670848b6102358330a211a164278570be2984b1250960e42c85f18c6508a91a1d43f8898da05e10c630312025282946316e2c8468a516c7308c84b0d64084090118c1dc3384305e1ac858632948b0891b212c6482a8a616c06c178c608212c6689114a154408431ac112368e63787787320212c1c853045a12408448731bc14c408ae3c814a758db1023588a8e61027186d85710238c6310916c87)
(br 69
(k 8 21 0xd6618db06d324c705a0da162104c7124328de21a3d82c8960c93dc1890b0ca1442c90e0f610c4385315c06b464c70f60f6328c603b06a9487b0ae43415c5102505e1ac2b8be21a848648491b41044304f14c15c3c83518e319020369621ecbb05e21c10c17cbb09e06c810d605a17c3b88715c10e28863164730948471942785121a14c2b82384f0ae1dc5905716c10c1284d0ae2f82990b176164288571844342b8ce18e46c2f8571ac0d66385718c0dc6c8250b615c7b0e91e63991a08911a0bc268250a22f82f8a60511bc3c87b1841cc5506f25a318408ce21c39c0e84d0ce21c590ae16c13c4485505a18c438d60270ae689091b409c3984b0a21ec4386f0ae3b8848df25ca5)
(br 67
x87_h2_69
x87_h2_74))))
(br 67
(br 71
(k 7 16 0x1a43341284916a17e4152716c31c38c3286918c1442e84d0ca1d44f0761dc24c3109911210c498b20821a4528591ac730810620ec8a88d08a072278468b204d102618312063ac498c60ba0c49b0932946708f86f31c6d8450399122343286918c18c7c84513c1322947311a19c4d8b20e63b8798348c61dc6d8328891321ac7316c550204431128c81587709e19c9b04d2122d87b07b15c3981089b10214c591e416c224630e60de2946b06f38c91)
(br 72
x87_h2_77
(br 43
(k 8 19 0x621c51b0864a44d826c3103232c7f00c8ce0623f89e07f0968d82e8862a83386b07f1322a89210f11a268408a21043f4298b21743a8550430fe174468550a63488485d0d2154711323982049b1b607d1123387f18c26c3f89a1ac3d8264dd1de0ee2585d1cc5b04719a09613c318433bc3bc4089a0f61d8889322120962a8e217c7902b0e61e42489486b0a61244d87332c264dd07d0b21e47b07b0f22643909b0ea0842a8e20f2224398991742cc2184d8a618c5f25c30c264178970fe0f4658ca2346e8590590ee3c83c8731324081f4ef1020a4268961da3341086b0b219c5d0970fa4245f22c0fa8d887916062164248630ba1c43492e0d21b84b8860d21744d87713c174388691544242a86919c2d44589716c0d213c2a9862fc73021a3e35c7191249846c4c8fe21e3381589925c11c2e89b1241268d89910c3647b8cd09243c790f91122644989716c46c2e86708d1ec298991cca5)
(br 82
x87_h2_78
(br 70
(k 7 13 0x2386f0df1b213c8187e83d1ac8b04b0a64243187b136096174379163382486e91646c608298631161ac248ce2a81e8510d21544443da3e18e304458378aa7b8d106908e358e6063936338358dd09a17c8b09e0a62243b86b1cc5b02b0864240470ec13a5247c1884f1cc1ac5b10f18c43c8183d1ec17c2c84d22c7f)
(br 57
x87_h2_79
x87_h2_87))))))
(br 71
(br 72
(k 7 17 0xee164308f60ce1ec5d0770da0f62d8610ca19c5105b0963fc6e9110ff1ec26c3b0790f62683383b0f62e8d24044946309b0a222c328670fe1163d8690c62f83b8298ce1a4258458b618c45c308f65289284b85d404938551170c2528528c61943644d86317c6f0268c61bc43c6d1130de1ec6906d0d21842c94a0c21b45d0c116c2945f1cc1ec1742a9ba17a22c3694a15c0ec630a50aa3785286917c6b)
(br 69
(k 8 22 0xf21b41b42385911217c2a86e88a6184b2161942b9320b215c2647712e0ca3588f8448ee1ac3086d0ca2482b8ce2e8448570963246d8532042642646b0b21844084c8da2880b4208350bc2044b07a0da28812c4917417c3f8aa10243c590c21941fc3088919c630ef0ee09a2c8610648813bc6503b8973bc6d06d0c208c25a2608147c3285b17c2e8f61360d6224228670a21b5191b20ba3d8810670d66481184b136154630ca055136319320ca19c4b8c20811341245d08a1943685517c264570630662c8668448da26c5b1bc184688bd132154264265211a28f84c8d606f2ec358ca0be3246189922612e3d8da09a2c8e62123342288884b112408334338ee1cc6c8da25c44c338db0d60de368c21362641fd1309e0e6358ca1ce364448369ea2c8218990da15c6d8b10ca00a19c610f31b626c6b174a5)
(br 55
(k 7 14 0x1b85525c25c610b60aa1ec3189b0b63682a88d0591943a83b1cc0f625c61059132234550b60b64983089318c24c2a87b0b618c6d12722e2341d8750aa18c4b8e60ca25c3488d0da4da3617a0523683688a0ec0ec2d8730ca2c80d2909764081b44098624c6312e17a12e2c9363383d82246b06d1ed1913209a30c7d85b0f62982181d076398358d9102264399363c84b87306d18e25c39a360da3646389719ca5)
(br 82
(k 8 15 0x2a8491020691321d4930960ea154409361ac7f09309314c2580b86918c0ee3f85926c1fc4d8931ac6108924e05e0d24986b0963f89b0c22d824c890b217424c2c86318424c650571263485e8c70ee3a83590233830c3b8bf24c1fc49a3e1ac4c83587f26c1261b8531320e86d89b1262c8e60991cc0c63085d0ca3b86707309644c2189b1d43ac3f8651ac3ac6925c0971842685d3c46683b98247c408f612e24c1ac7f0690763847313622a1261cc650861644d8c20e613c2c89b0a61321644d9261a47707722e3d82989b0f610c810770c226c4987b16c6d)
x87_h2_94))))
(br 69
(br 43
x87_h2_97
(br 82
x87_h2_101
(br 70
(k 8 18 0x126204328550b225a2045309e0c51c43e8be0be0be3888116c2044987d12d1842046509e2e80d44707e13c2f8c623a09e10cf522a10218c2684b05e1844988e3985d86b926126629210c51941742ca2e3b82586b85524c2e8499020c23e812481126318ce0910c62fc6f8be4542785f81542707e244e71263381d85d1dc6b0205171ae578bf09e06e7384089319c7b012c7d22e134610d619c06a498ca1ee12c5f1021ec10224c350f6304631fc0b6364f10f10f71844884309117c491230d61fc488c131c4844984c8b21fc308912368a8244c104e1222185f06a1222e8670611ec4c8ca22e19c498e62046f)
x87_h2_109)))
(br 72
(br 55
(k 8 20 0x1ec364748630ec294f905d14a14a4ba2a12e38c2d0208fa076164450aa0f6528528c63f82bc6b23225c49031a3638c38c2e8971c419c7f0672949307f0b21a47c8339263281442983b494498c70690c224c970fe398618db12e2ec2489303b1265282d0931947704b92612c3d8448e32941fc718a512e112498b60da0da5285b09e3985285f1ac5701b86709e17c9316e2bc2192d09616c319190278d21ad2124a1e23d87a8528b618c138e607612c2d87b04614c358631dc8d08d06a05a25c2486346c46c3587f126328718491440ee36449a362b81e51b17c1dc6d0f60f2304338651cc9b)
x87_h2_117)
(br 70
x87_h2_122
(br 77
x87_h2_127
(br 73
(br 82
(k 8 17 0x2f8650ba11c1c92e12e0e4298c20c610c2386509a096344318d21847f01683b0ba4b87f0971545d8ea076304770690fa2646883a8fe0b21942e87516c14c828370ee25c1c8c23d8328328f60ca3b85d0ea3388909703f09718d1d06309e2b8278971322f82f8ce17e1744b8991dc344264630631322f8771fc7304b06225c25c5b09715434c848551841d46703b97e25c7309717471097212096264298611fc1942b8f607e13c2b8970be3988f83b0e6388551150e625c750ce19e3bc4b8671dc19c5d1b419c6b)
x87_h2_133)
(br 63
x87_h2_136
(br 61
x87_h2_138
x87_h2_145)))))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2⟩ h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x4100000000000000000000 := by
    rw [show (0x4100000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 86) (Nat.shiftLeft 1 80)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hc2))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000001000000000000000000000 := by
    rw [show (0x80000000000000001000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 151) (Nat.shiftLeft 1 84)) by decide]
    exact fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))
  exact x87_h2 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2.result
