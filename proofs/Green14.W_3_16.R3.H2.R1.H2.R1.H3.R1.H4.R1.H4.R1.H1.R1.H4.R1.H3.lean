import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3` (outer symmetry below x = 89).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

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
private theorem x89_h4_3_0 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000ef2a1b8800000000000000) :=
(br 72
(k 6 12 0x22c3786108b1cc2686704d1a48f01ea4e44c2383da3a0ce1cc6f1f422c3386d08b1cc5908b05b19c6b05507e4148885b0d61a465)
(k 8 16 0x1cc4589d4741e24144741982985f16c268e64287b06309d1ec398208de3481cc9d0ce08e1bc691ba2645d0d113a3081ec2a886484848730663c91e02b916348479321322e83c87b2742644e85b1cc368398991d46b0268610d64588f05f11e1ec9d0ea02212c268570d6274791192140f42385b08b11e378d20522643c81acbf4743485b1cc71023c630a612c36c8b8b619c8503191e3784c824a2e4843089d1ec3680cc2d90a2647306f0f21a423c991ac1a41e45b0a61ec16c731c43a8ca11e2148c82e84b13223c630630ec19c2a8478631945302999618c430630630e210c5f0ce0ca2985727419c4c88f02d2747b0990f20ce1ec3c96e3981e43293a3581ec8f1320ec23c5706b1941e4730992746f05f08e0f68982fa4e16e3c9160ce1cc4949d07322c2e86f1d47d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_1 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000ef2a1b8000000000000000) :=
(br 59
(k 5 11 0x318710f60f24781ec8f0c20f6194338370e617c3793a3e87f8710e64281cc2b06317c91)
x89_h4_3_0)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_2 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000ef2a138000000000000000) :=
(br 67
(k 6 10 0xe30be48c7791e07e134348c91b2358719131dc3243bcfd1f41844c8790ee1f41446b12c34c5d84b04922c71)
x89_h4_3_1)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_3 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000ef0a138000000000000000) :=
(br 77
(k 6 15 0x44c6e8870938d20aa2c85d0c23d86509922e46c348ff0611ec6f0fa0d22641847b0fa3983e91110e3c84387d0ca444710870e21cc3c8911b417c4c8328f61c43e88f0f20aa45c3e83921c770530e30f62e8770de1a475)
x89_h4_3_2)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_4 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000ef0a130000000000000000) :=
(br 63
(k 6 14 0x3d099174308790da1d4889360ce0b43683a88b10c398fa0a61cc198e204512216c3c9360822446b0cb1363e8208e232848819936194398ff1dc36c3e87b2140c622c358530ce2147d0e21dc9d)
x89_h4_3_3)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_5 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000ef0a120000000000000000) :=
(br 64
(k 7 20 0x338690611741e86f09a4781f84d1ac12c1d84308f1ec358ca18a1ac710550de13417c5d037086328ee0670c210c2991e1345d83f1ce1e22288a86f1c47d08f07b11e8d85a07b1f4388208710f63b81f8d61bc9d0531161cc3587703b0d6194711d40f6478398ee1d4358f212323c104770d61341043d8750d612c650c50ea13c2e86b0e6388b60e622c3587d0e2438368870ee0dc9b09b0910ea0cc388ee1ac7f)
x89_h4_3_4)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_6 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000ef0a100000000000000000) :=
(br 65
(k 8 21 0x458610938370b62684507a3c82b84d0f642815c8507a0362152709a348698c709e1ac2d8ca0f2184358e21b20b4298268d21841247111b0e2328e60721e42186b1b41a2779250ca1bc388ea06a1d42686d0e243821c379130f68d86b0ca1c46e8389b214c9d03686506e6982686510a1d48185316c3982993a3b87187b03d0a64e86d1f41e42191b11645c1c5112161164e8fe0ea1e46e8398da08a1e46507f1c43e93603d09a4789d02d1f47d83888f21c3a84387d26c81)
x89_h4_3_5)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_7 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000cf0a100000000000000000) :=
(br 85
(k 8 18 0x1bc358650e20ee164328711150be1e4389363d810c9b1f61323b8cb1fc19c4d8218cb1fc4e8fa0d61944d8490ce136888228770be1d44e8730fa26c710ba2223d9020731241e83709e1fa0dc2288607e1641a8710fa3c82787f0e61f49d20c082154258e21343b81d47320c3e90a03d20e0d4249061dc3e8711024382286105f1bc13c8310a1dc47c428f210a408718fa0f21dc7b1010e22048723c06113a2f83b2fc4842b86123c23c4709a0e22985903f9ea3e48e9061f48b04d10123c5f86b0b219411c1b8671f491)
x89_h4_3_6)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_8 : ClosedState 88 238 (0x11080000000000000000000, 0x2000000000000000cf0a000000000000000000) :=
(br 68
(k 8 23 0x3f42384786317418c570b610c4d8458cb0b62224d8ea0f210c2d8230c63d81d49b1ea214488ce0c623c258570b619c3d8ca09a26c1083907606616c750c610c118511bc23c8286311626c7d8670f62981943f06218c5e91f0431e42d8d606f0f47791904618c1bc530d63e81d8230c61ac298e20c610c4d8530d618a2d84d8e23688c8430a21741642d9f61ba318fe07b1442e86b1761963c8ee02323c9083106e39c17c4d89a1dc7a83387711e26c5b0f50b61dc2e8fe4084090e0ee10a218428f610a8383f88b0b48a8c70ae13616c388ca0ea409060411368b90723e09a20c850851f40dc438f60be1240e8df23c0dc259161aa0b40881b244ab)
x89_h4_3_7)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_9 : ClosedState 88 238 (0x18080000000000000000000, 0x20000000000000005f101f0000000000000000) :=
(br 78
(k 7 13 0x1aa1742e4328d71e4658910839130e25c8cb1ec2124a87312e3a8344229963ec8985902e996358fe041244388194912543984a8b60da4b8488d61ec7d8ee05644c35c299be19c798710650ce254cb0cb1d4104718671dc7d0750f21fc254770951f4ab)
(k 8 17 0xde174268630ce4d825c7b1ac22c6d0268f61b45f05f08a3b86502a83d0da1fc6b0b205508a3f89349c4881ad2312225c5f0cb19416a83927122194369360ab1369383792205c4b8ee3c83f8d302e8c61142d87f89a1a49109b07f18c718731e40a60f23184126c2c87122c38c348790e24b8ea1230e318c10c298c21c6388368610de14c591361a4398ea07a1943792613614426c388491d42c86b1fc0b6114912361a49184d86917c770912ac950532460fc1ac712220a61ac658ba02f8ba0fc298a20f4658470731bc950cf0e64d8454888a619c1f814c3589b1fc1f865174911250e21749304f0da1cc2f89b0ea32c164911ec1e40fc2e8d614c2f8e3136458458e30ee2548989b2ac7d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_10 : ClosedState 88 238 (0x18080000000000000000000, 0x20000000000000005f101d0000000000000000) :=
(br 65
(k 7 13 0x3d0591d43686504722a1141c48a8451b43b84d8ca09a1e44d8ea25d270610a21fa2786909b164858cb0e30920fc658d62361347525424e3c84107a0e43542992a5581ac3f82a184228750f90ea9386510b0e238d2303f0a64a8ab1f40ea1e430856124298248751c43582e8650ea1b43886b1ec18c358510ea3783884a8561d47d0492ac9d)
x89_h4_3_9)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_11 : ClosedState 88 238 (0x18080000000000000000000, 0x20000000000000005f101c0000000000000000) :=
(br 64
(k 7 15 0x5f08e08a1342e8d609a174368e205b3143582f8931c46504d0ba19467832a2e0ba1946b1dc1cc718431d40de1944599638c738fa0453142e86d07aa463a8e90fa4d89701ba1a0d610c3984f1d46289725449c8b8c509e22e3580d8ea1f40fc8b92625c25c3084f0ba1d49520c12a418751f632c9d03a8e21943e8398ee196418e31362441d49d12a25cab)
x89_h4_3_10)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_12 : ClosedState 88 238 (0x18080000000000000000000, 0x20000000000000005f10180000000000000000) :=
(br 66
(k 7 21 0x3d0da0de1fcd3126204278690811cc3148f82599609e1a4398c61d4710452360de25c4a8be0ea408791dc25c698490d21e4488ca19e0ec2b8cd1221943f8670de1dc498678e60861a4308711262f86d0f60be8a8fa0951c46b86b8cb1f42983a8ee1949d0e322612c1748387d13c658278f62261e49d0711d4830c51ae414124308450f2418952ac32c3a8ab0390e21842687520c1563983f1f48b)
x89_h4_3_11)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_13 : ClosedState 88 238 (0x18080000000000000000000, 0x20000000000000005f10100000000000000000) :=
(br 67
(k 7 12 0x248d6488790559963448513a1962e4358ca04524438822855214368428610e23c8148550d22449d1dc38c3492a10a3b49182b0ce14c1d43b8f60a63883892a3e832c2492a0ea3688b8d12743e9061f61943e86b0711dc8389381707e2548312e0fa2151309527481)
x89_h4_3_12)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_14 : ClosedState 88 238 (0x18080000000000000000000, 0x20000000000000005f10000000000000000000) :=
(br 68
(k 8 25 0x6f0ee26d1b19a10c13c2383d122114530aa03d14c2285d1ac11c3f03d09e2441746b08a2581e85d21e122428fe07547c348ce0a60921e5050aa0963584286f08e3f83f1b43ec2283f8a21a408c7523e10c650488491142a84d1151b411c2285d086328750ee2d8244530560fc6084905f23e3d85d0ce1c48d82490a4981785d08e0fc2a82785d14c2f8928490ba358670ee1d45904924a13c2c8248d643c10c358531d42f8772541946b88522604d9828d83f164214750431262783887b09e0f46b0429ae1d46584d2548308b0a607e3d8770d61d46582b91507633c9b11f1947d022a260d66b8698ee0a2194358410e24187525c3342a85d095194368218831d40ac1f8670ba3e9020761ac218530fb12e4182d0910aa2547710244c870d70d617c3a8950951dc1e44288b20c22cfb09147c1d41c84926cab)
x89_h4_3_13)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_15 : ClosedState 88 238 (0x12080000000000000000000, 0x2000000000000000df48350000000000000000) :=
(br 63
(k 6 12 0x2d83286d1069184d82a88a1c43b85d0da4c83d86724617419c9909908326c791d406e0f4790d50a21c5211090c62a8430bb26419c388991b4154388e61847d02e84749c3a87d18e19491)
(k 8 19 0x1dc26c2c8651841c42c8651ec418328451cc092398398650b21242f87719c22a17c7b10e1dc1242a8e62d85d8c70670e62485f1063092a024a4e26c4c8ce18226c5b11110e2542545b0d23086f88313618c731d41c41dc2485f254254238631363a84a906368938151270de174388652644d81a44c85d0921152723e4181ac9b1063681ec43a4610626c5d0de3a8f20990b242467067242454610cd06721c10c9910626c7904a9fa1ec3383b9321846d05f0aa07e1dc991361d4418e63e8268950aa13212a2c8510c21746f8f608a2d44d8ea4242644d84d8f63382f82f8951d42b8c61940b22b83a89b19c4c8651e412c6d8119031644a8651bc1147689b0de18c848791b417c11c2a8631d43c84a8da0be378871a420e1d42493626426c631cc47c5e88684d9960fc671f491))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_16 : ClosedState 88 238 (0x12080000000000000000000, 0x2000000000000000df40350000000000000000) :=
(br 75
(k 6 13 0x7f1661ec3283f86f2640491cc3290e1ec3792a0fe0c24a8551dc2543f8e209117c690991b41ec4389112a174750750da1c479)
x89_h4_3_15)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_17 : ClosedState 88 238 (0x12080000000000000000000, 0x2000000000000000df40340000000000000000) :=
(br 64
(k 6 16 0xe28d87f0468883f1221ca1f43989a0b2194388c507639c2085986f19c39c3286b1b45b05f1c62446909124e0fc3491e0611fc398ee0350aa1951b1224d8950670761b497)
x89_h4_3_16)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_18 : ClosedState 88 238 (0x12080000000000000000000, 0x2000000000000000df40300000000000000000) :=
(br 66
(k 6 13 0xf20c6125130bf204268ca04921c2a8410751a4398e205b21c668550811cc628ee0ce0ee228228924a849c791321a41d84d0e21743782292a3e846c408f21147191e0f239483)
x89_h4_3_17)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_19 : ClosedState 88 238 (0x12080000000000000000000, 0x2000000000000000df40200000000000000000) :=
(br 68
(k 6 14 0x7684d8de4543e83ea1213c9104aa220ea5e8690ee1548f92e23e3c83b8951ce45c26c7513247c3e8da1fc0fe639061111b44b87f2041222484c8ea20c0fa3c84523c85)
x89_h4_3_18)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_20 : ClosedState 88 238 (0x12080000000000000000000, 0x2000000000000000df40000000000000000000) :=
(br 69
(k 6 11 0x48c3689917c2984c875081132918e20452fc5c8611321fd170750c21a43c83490a2048f03386d47c3cc3990a0b21fc691f41d48f8388470c63348507190a3e88120c4141f8591320fa2144b07d17c1b83e8851e489)
x89_h4_3_19)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_21 : ClosedState 88 238 (0x12080000000000000000000, 0x2000000000000000df00000000000000000000) :=
(br 78
(k 7 19 0xce0d21842e8651323d843843a3e1a47303390e1ec6d0de10e2542545a8d218c750e21a21644b87110e3c82c8690c21c43ec9507b2642546f03b21c194438f23b81c8239321cc3886320c0fc3484a9961bc3b9272041dc4186f92a11c2a8328c62323890a0ee1e4438898990f28887c84512a428428d23e8598591a24443283982d0824187d8550d2384770850e63e8fe0d506e11c2b9061f48b)
x89_h4_3_20)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_22 : ClosedState 88 238 (0x10080100000000000000000, 0x2000000000000000ff182bc040000000000000) :=
(br 66
(k 7 17 0x24c24833091093194114238511a46308f0d218c570630ca1263789e045122378690ae258248a606908213428a1e1242a84b16c3c418c2184f0a615432a0a05324c4b1ec08f18c4a8de0763d8928a214c14c13c63086348be08f12c14c5f19c46c8f9250a245c758ea0d317c258c91c40dc1ec198430b62f8230ef07e258478931547902b19a1546b87910717c77)
(k 8 16 0x848d30378653347e9150fd0b61dc8aa361f60b66f9ca0470c69082b31c1bc3a86e0ba1a40fc4a8ea1ac0f46f08627818c2885d1bc2f8650ee6983181b84b1bc3ba124881bc244879924a91919a2f404d244388690924a83d0189221bc7526c0512549112c1a41243a93612c5d09507e09b2541f86e14c0f4710d63284884a8ed0ee1a4370e214c5f19c24c1ec5d0a618c2f8651031363b46b0ee0ea1ac8c85f87526c126488a208e1444885317c126838ca3384849b0ca1441944a85117c5b1540590f615c2fa1e4144d02485f1362f51b1ba0f45d05da3647c8287d89b0ce358ca0d10d60ec2b8930b41c8450a21745510903b0ae2a9190d610c3342f8550ce318359363a82687508a1742a87716c79))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_23 : ClosedState 88 238 (0x10080100000000000000000, 0x2000000000000000ff182bc000000000000000) :=
(br 54
(k 7 16 0x12c2186b02107e1ac2e8b614c1d6158328570d4108348950fc4742389214c2e8c60960924d85f0ca14c6701b8794940dd1103d0b61588b8950fc0dc4905f19c228328550d226c530bf0b62e92623a12c3285313617c2e8488534140b626c7522618c9501f0ae19c691bc12a378470b61e477015a1209a4a42785b24c3385f0491dc2283385f11c1bc2484888e16c328c60ca3fc15a4a428258ff17248c13c428be1fe1945507926c71)
x89_h4_3_22)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_24 : ClosedState 88 238 (0x10080100000000000000000, 0x2000000000000000ff082bc000000000000000) :=
(br 76
(k 6 11 0xbe0bb05610c2d8be12c1242d8d31948509b0851941e8ce08e10c0f46705710a1945b10509616c2982b8d2378770e519a3587111b1f61c45d89b18c6d)
x89_h4_3_23)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_25 : ClosedState 88 238 (0x10080100000000000000000, 0x2000000000000000ff080bc000000000000000) :=
(br 69
(k 7 14 0x11f02d8570f47508a03e19c878d60d60d64d81e8be12c5d05b0ce1442e8750c62a8248510ba0c61747b0ea2988981f0b61bc8f83a8551446905506e3f43486f07519c2d8c72640f417c490f21322a8e20d22122645f09642831c1f97e24c4c8670591360fd170b70ce17c4ca1e0d2428348530ba19c388991546d)
x89_h4_3_24)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_26 : ClosedState 88 238 (0x10080100000000000000000, 0x2000000000000000ff080b8000000000000000) :=
(br 62
(k 7 12 0x12226c328258d60ca2f8ce0ca093215054240911ac1f85919c4289e0a211c19c4c8591945504d80e0c4218930631360cd0507e04b0ca918aa24a19c6b1e42cc4d83b92608e1e4630791228287587e132358530d213211c551b4414258590f115419c2e8d614c8b)
x89_h4_3_25)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_27 : ClosedState 88 238 (0x10080100000000000000000, 0x2000000000000000ff080b0000000000000000) :=
(br 63
(k 8 19 0x8786523e1142e83d8450de194db0450ca1544d88b3140ca4889b0aa175170590310aa244650590923187915c154228630ba2082483d08a1543283c8ba2884d8491171741e8550ca3388f85d21e046328158410ce318d22223f41f85d1b60de8091709b1be6281e49b0ca338da12a0d4228550da12a2b8670f204945c4a8ca26c638e204d8da1746f0660f408a0f42a9362d822853144991130b61443c83c8aa174770258650669283b8ce06f0ca3184b13622d1108b14c39c788551741bc991f419433c5120a12c85)
x89_h4_3_26)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_28 : ClosedState 88 238 (0x10080100000000000000000, 0x2000000000000000ff080a0000000000000000) :=
(br 64
(k 6 10 0x11c3787d3ac24c1185f1942581751d21211c37818a26458194258ce26c48c8b16c1bc648798860fa898471131fe16c5d1b4092494950ba0620f4650da43c7f)
x89_h4_3_27)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_29 : ClosedState 88 238 (0x10080100000000000000000, 0x2000000000000000ff000a0000000000000000) :=
(br 75
(k 8 20 0x9505d16c228551ac176244630b61ac2986705322c6d08b06b0a63681e86d19c5f0910d71242c84583d1222e85108513412c2f8da0be4a8de0b60bc47c6d0931ac47c2991b0ce378ca0ed0be1b82e90922c1481b049891174268430da378429a22222a8f20790de5983708b0b62886b06b17c7506d0910b61acff2262ec12c5104892616c298bb0a22f8791dc3fc1dc369ae0d61dc510aa07a1b42a8851942f9320a210c1c9250a61ac1449308e1be3381591608e4c82dcb30ea2645505f0ca318d20794a44c88c8991946e83f1c41042b86d06f0ca1acdb0f11222e84291f144144690770d64c8fe0de126338650be1263488b8550be1143289516c3a8388c11dc81)
x89_h4_3_28)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_30 : ClosedState 88 238 (0x100a0000000000000000000, 0x2000000000000000ff00135500000000000000) :=
(br 54
(k 6 12 0xb42e8512544c86306506a0d2174338510f64a8488652647707b0690ba4a83d9323981249524e334228fe08a1540741a8590b618c2a93239c8b0650d615401c2792a3ac87)
(k 8 18 0x9a09e46c6904d16e2f8268c61841a82c85503508a2882285516c168ee07a09a288268d218473034a4e47c464258db21645c5506a378358398f611e378ba126328318348551dc478730731842b83984d1ac3283d8de3382f9150f519c07c3384349c2442446713c0f61a43285124440c4886319c174288b61847702d84917c218338692447e8938690aa1947b1071820cc6f0690aa3b8e64a80ca3b8bb09e09e379220aa1743289505d0ca3b82e87715c7308783d0ca1648f04d0aa1bc328f62546101e84d0ba07a154730ca0ba1942c8ee4789516c36c358730be2444a8318f63393221e0b41e8490491de3345509905a154228c21742c824833922328691fc1941843fa463fc2a8590990721041fc338ca0fe2c8510d20ca2642f8491c63092a4383785b04509a3087188f1742c8378590aa174308378d20a21542c86919c154265270c21747f2448b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_31 : ClosedState 88 238 (0x100a0000000000000000000, 0x2000000000000000ff00135400000000000000) :=
(br 56
(k 5 8 0xd30da1a43f87b0611dc1fc248591661ec318e608b1540f46703d16c1dc3d8da11e1cc458c21fc99)
x89_h4_3_30)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_32 : ClosedState 88 238 (0x100a0000000000000000000, 0x2000000000000000ff00135000000000000000) :=
(br 58
(k 7 20 0x8886507e16c0fccb0d218c3d46583386d494990cb11623c3489949c044348631110d2478ee0911544c8d70a6122358de0650ce488488671cc36863254254710329220820a43291e0d43882192a1bc3ac908a20632546d1840f4358690670c2478951a62f81588f0951a62f8771162e84587716434c3443189919c7b1270aa22c87053222216338338d31ec398938f50b64c80ad232162645d0991223787d8d31c47f)
x89_h4_3_31)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_33 : ClosedState 88 238 (0x100a0000000000000000000, 0x2000000000000000ff00134000000000000000) :=
(br 60
(k 7 14 0x6310e5aa4e08b11e2d5070d20b218438869216938911541bc389320923542445aa0e2e83ec3187b0fe21d270930b248c348cf0ee488671323283d90f0d61fc3389124e2641352503f1321a4358be07e1fc5d127122378ea035972918350b22643881c8991946d)
x89_h4_3_32)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_34 : ClosedState 88 238 (0x100a0000000000000000000, 0x2000000000000000ff00130000000000000000) :=
(br 62
(k 7 15 0x2221bc299221c44c84f073099174389a61321c4348ce1a619c610671b43648286b0ce1743886908f07e1dc18d11196174339221aa1b4869323c83389909943c1cc4c8ea3f81e42b09919c8704886a122138430f1144868168731b48b)
x89_h4_3_33)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_35 : ClosedState 88 238 (0x100a0000000000000000000, 0x2000000000000000ff00120000000000000000) :=
(br 64
(k 7 16 0x6b0ea1943b43787507c1b84f24409a1544a92607a1bd030d21dc7305517604d12a878550dc0f84a89e12a398398ea308738470ae2448b8c50911943a8da0920f6878751fc0e70ee134cd43c2e8750da3c83684d0ba0e63a9160562547d01e85516c2fc3e8c21e40928d8711b487)
x89_h4_3_34)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_36 : ClosedState 88 238 (0x100a0000000000000000000, 0x2000000000000000ff00100000000000000000) :=
(br 65
(k 7 13 0x1a4938408ea1c43e8388751161f44084589e3081a4990458c2408650e224e3a8b609949c40824a1e0ba1944f0e21f47312720e09e24c650ea1f41e8f2172164228490f61022684084921c164204651e41d4630e21f46d04910b2643887d0da09942c388ea1e47f)
x89_h4_3_35)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_37 : ClosedState 88 238 (0x10080080000000000000000, 0x2000000000000000ff2033c140000000000000) :=
(br 66
(k 7 16 0xea1dc1e4c902912e1442389913a444478c940409217c4c92a23c23c530ca0aa3b84e88e1382543d8632643c89a0570a6888ff22e0f22382384e8982649507b194398530ee0a82281a463082478650ee1c87c8570c22744b)
(k 8 18 0x4b8730b60f49509a1142ec6993a1dc03a0f42c86b274244350359322444d09d0d61cc4503307a16c3584c8ee4a844c889320724a8910be4b80d4268152540549103d264671842442642990916c2788f8911cc2640ec7b0d64743993a0991ec398eb1224b84c85f12a338ca04d2641842c93a03948c650770f64a8a21661842644e8d605f2442084d0d61322989d19c1ec2882592206b254489322746303592a26412c6313a2c84a89d0f63b4358ca24e16c308b30b227477025c4c85b07a2749546c731541cc16c39a3606546c7282c84d0ca31922254254264910a617c6705f0c912a318318924e8768d112a4b8d219e07a275230721542741c83d0aa2e45f1232322e46508f08a194471230aa2c82284d13a1a4288990aa3b8f208f42c268651fe1cc38c8d8510b20a610c2d8c21cc3492a1a64e8358690929383b86b24e2547d8d113a1222745348c3fc2c9231e475))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_38 : ClosedState 88 238 (0x10080080000000000000000, 0x2000000000000000ff2033c100000000000000) :=
(br 54
(k 7 14 0x3d81589a0b41321551508a3288b85512a358254650d62082286b11c264308b512a132428be12a4542f8b20960c24a8850732642c8918591322d8411dc104798592463a8258631231942c82c8991dc790df03a4244244722e0a21a44c86b18c9d)
x89_h4_3_37)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_39 : ClosedState 88 238 (0x10080080000000000000000, 0x2000000000000000ff20334100000000000000) :=
(br 63
(k 6 10 0xac1d8898920823a8350492640a225c2d92a2c82a8288552544c8450da2462649d1ac0921d4950950ea2745903d08a2742a8991ac5309110a274114950150ae1ec530911ac65)
x89_h4_3_38)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_40 : ClosedState 88 238 (0x10080080000000000000000, 0x2000000000000000ff20334000000000000000) :=
(br 56
(k 6 12 0x4244b83b09e42c490be1a44c815c25d230fe2484c8970aa1ec308be3c81fc490be0be3490a0971a64a83fa4e48c75)
x89_h4_3_39)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_41 : ClosedState 88 238 (0x10080080000000000000000, 0x2000000000000000ff20330000000000000000) :=
(br 62
(k 7 15 0xa2056918288da1323389187b21613a34c338a60f619c17c5311e2144b0c63084109d0863485982150d1324843089d18c790670f2274590909150da2f8e213a49c2186986519c2a8ea09948c48c4b066254388918431d47f)
x89_h4_3_40)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_42 : ClosedState 88 238 (0x10080080000000000000000, 0x2000000000000000ff20130000000000000000) :=
(br 69
(k 6 12 0x2161345c8f304b8792e52304506a1222688b8da1543a8d61222645903f1b21a41e85512e4440f41a84512e1547904b2143a8e20d21443881f8f21fc8985908512c7d)
x89_h4_3_41)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_43 : ClosedState 88 238 (0x10080080000000000000000, 0x2000000000000000ff20120000000000000000) :=
(br 64
(k 7 19 0x3f10a2360b2248851aa8e8108650e6838428951221d84a86b0550e68e9070730ec2b03b10422c8882090a2441d8ae1fc2140d84f06a1a41042c8aa1fc6703b0ce0660ec650b23c89182145b194358da0732542ec258ca0e61491308e3889484307614c3585b23c0d2398d304702a1e45503b16c770470aa1fc6993a08f0ac339110da2747d)
x89_h4_3_42)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_44 : ClosedState 88 238 (0x10080080000000000000000, 0x2000000000000000ff20100000000000000000) :=
(br 65
(k 7 17 0x15c4b83d0ee3085b09a144184268248ca1cc9911b07a1240ee91a4e3a81e88d8350ea938f207503a0e4790cb16c264490e61320f22284d1844a8d20ea4248b8da0950ca075090d111c34c658990d63191727434c918470d349c1843698a0973148c89d45c32c47a16408308730f21b44c8e213a34c2184e86d0ac7d)
x89_h4_3_43)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_45 : ClosedState 88 238 (0x10080200000000000000000, 0x2000000000000000ff201e4000000000000000) :=
(br 47
(k 7 13 0x478590aa31c9106f12e19c4c87b122308738911322e8938671ce25c69047a4e1742689d20412e2743389148c2a8812223682e83d0da11e2a8e702d07a18c36a4625c7906d2461841e85d0732640b43d88388f1742382889919c6393a0a2264168450f21743692e20471)
(k 8 17 0x4e8450ea23e0741683507a0aa488348590f24c85d06e85d1cc318991d42441f8e90ce0b24c8da24e1d43685d2040b42e9050630fe0ad230630ea1744ca3a0ea2fc208dd1a2074732746b01cc6309919c2b8591d40f64c9030e63ac5503d08a1542d8c207b07a1543386b244308751441142644b174132398510ea3ac690f1035354758510d115c4c8f20eb1542e8450ea4091e0910d21cc0b4308910c6918d64442642e86f0b90ae26479127102258691ea09d17e838691221042441b89d144244671cc8f13409912e275231ac2042051323c23c5105905d07a488810da2747303491e264918ea2981e44e9723d412623c9d0d911e4c81e86d13a298e60fe49c2c83f02986b47c2383f0b223c3993a264550551d40aa25c37a4639c7a8732040961cc4793a1d4648991a471))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_46 : ClosedState 88 238 (0x10080200000000000000000, 0x2000000000000000ff201e0000000000000000) :=
(br 62
(k 8 20 0x2441e4174308632448f84891f1447585f41c0f42583119a1642980f8d29388985103f244938488961a8658532221741f83504b0b2478ae0a618a6f82b20a23c4503f1030c638c3092312c49c5907185d1e41e8e612241c5b87b1445508f9270e40d85707614c358610d22446709124649c0fc7b1270e636a2e0530d29381fa1209624c5f0e644c0c41f8d606232c4986b0d21cd1d27427424c65a4e05d0351309d0e28490209a0622891107e1a42c8ea0eb06a1451f05a11432c488ba1d47f)
x89_h4_3_45)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_47 : ClosedState 88 238 (0x10080200000000000000000, 0x2000000000000000ff201c0000000000000000) :=
(br 65
(k 7 15 0x8f1cc5d0c21441c44d07a1641741c4992460f41c43989a3c82648c83f2e4708731d40d41e84d0ba09a3c87107917a3a8f51a411c2e8791b42d43a84b8cd4541582588a1ce0c4268f51cc0de264318ba144368be4e83a83987545c1f89d20424a14c47a4e41c1a8d505311e2287500d45c38c811152747d)
x89_h4_3_46)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_48 : ClosedState 88 238 (0x10080200000000000000000, 0x2000000000000000ff20180000000000000000) :=
(br 66
(k 6 11 0x3147309621203913a3884d1cc8f0318f33d423c69096334274388811262fc731322f815c288710da14c730cd1a42d4688be4180cc478f249c1cd1712720c8e88e8832747d)
x89_h4_3_47)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_49 : ClosedState 88 238 (0x10080020000000000000000, 0x2000000000000000ff2039c000000000000000) :=
(br 78
(k 6 13 0xd321203aa362541e86e1581251716a4245304b9a245c3987224e0b4688410d117c8b88e0954248b8c60370ea0b4259721cc7106888f16a2581909522a0ac218be0a20e4731bc0ea5c8f519a0641685f0711cc99)
(k 8 18 0x308c112e0b61ac4ba3e32c40c2b83487217429917047a4e0d64948b82196a0be4b8b946c0dd0903734c61012c650d217c288c22d92a0d708212a18c4b1841c82589204b43c208f114412a308290470c61b8530751bc248be1c408e1c43703e1e22d82b12e10c692140b28f82909205708a174610ca1343a8490b24a81342b8a20a44a839092428690c109a46c711ca3981ad1b0b20c6308510d20de1046484510d05f10c194930a22d84d11b22e3190a06f12a59845029a362d8631d425421a461c46d05f0652061743a8711a64b88c8650432d40f610c3298e13c2da4e2323942292e3081ec5f05b0863488c8ca12c8506b11b12e858fb0c215c388751cc9906886b12e2282b83d11e1746107b11e2dcb506520643c4b8c609e1b44b8e206e12c6683d82b87b0c21b86b0722f82e8650ea3983a8391a5270d109a0c23287121412c16c3589742c17c348f60ca3187126479))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_50 : ClosedState 88 238 (0x10080020000000000000000, 0x2000000000000000ff20394000000000000000) :=
(br 63
(k 6 12 0x9290f0922e4124730490c21c40f4692164286b8cd0de1249d1230e649c2489d10a46c388691d42e48784b1c23343483f1e41241245d0850e63a8790b208536c1e8591a446c3c8731841cc710450f22544e8db1ac99)
x89_h4_3_49)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_51 : ClosedState 88 238 (0x10080020000000000000000, 0x2000000000000000ff20390000000000000000) :=
(br 62
(k 7 13 0x4c8710c21947f16a0560dc8a84309e49cd30431a62220961442285d4941f8fe19a34c991e40d63c8da16a35c0dc36903254298428711323f84c87e0e22646b27413a2149507e1fc214530d62dc2e81e85304f1ac4e8e2086274699323983f8399a627475)
x89_h4_3_50)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_52 : ClosedState 88 238 (0x10080020000000000000000, 0x2000000000000000ff20380000000000000000) :=
(br 64
(k 7 16 0x5d12a1d4254b507549c0ea07c2198e3ac698f207e1ec1c85319e45c3a92e0ea35c25c1c84d1840e47908e27811c1d4371a60e47912a21e1344a8751840e48b84725c5b02d87b24a25c84a520fc6787506945c238da0560e411c1c8be45c9d05ca3634c8489d1c40f41b4710ba0fc2689512e33c08a5b83d02f0d63884d12a6c87513a3980ac238712743984e8731b47d)
x89_h4_3_51)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_53 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff20bac7c0000000000000) :=
(br 53
(k 6 10 0x1d62ec7282388617217c488ce0a619c1c8339262d82d83d0a611c228488ca2784a82701a16c6102183a4647902b0a64649d)
(k 8 16 0x12e2f82c85516c4a8570798ba09505a1345916c254428470b60e42685517c7b01682912e2fc5f0ae16609a2f81d92e15c5b0268be3d8c20ae4a448c2d45d17c790688430c20a62ba523cc670f309613c2981b8948791262a82089313c4a42989316c5f04988512a2b89191b0762f8498b64b8298b518a06c1c85519c0bc4b8670721263141c8410ce2d84d086252308f6328488670920ce33c79033a5225423905214104338390ae2d8768d125c2122152910c0f619442897414611dc122338498590912cc690670b51dc5b06710a0b23485d0dd0822d8531ec0f63b86718414c2442a8ce1ec650670551dc2e8611251949745c04b1643485d1dc278498770f22b81e4299663a4670950f20763b84a8ce2d8244950c2104268790a63d816c3ca521dc4a41a92a11c2d45917c9d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_54 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff20bac5c0000000000000) :=
(br 57
(k 7 12 0x1384d12a12a45c0d11d24e0f43c89209a0b42281c8aa3b81784912a348154d71d2314850b50d60f44a8820ba1341345910a2542141689517c214770a60ee1644a8851545b0930412142144989516c0541985b1549d0d70aa14c268e909317c97)
x89_h4_3_53)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_55 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff20bac1c0000000000000) :=
(br 58
(k 5 10 0x860338869483b242598938f514c11c4288492912a2f87712e1645b1190f235873)
x89_h4_3_54)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_56 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff20bac180000000000000) :=
(br 54
(k 6 10 0x2451d24e2221752313a2f88b84898a0421e43909d11c308d609317c8e92322e09616c9704f0aa45c238ce0360d42a8931ec104488931ac65)
x89_h4_3_55)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_57 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff20ba4180000000000000) :=
(br 63
(k 7 16 0x19c1745c8754a4590248610b214c7505a1542e8ee11c0dc658d70b30c224c5b11314c126908970c23b8ca069122104650da1142e8d60931961ac5d2223741e8658ce1229292a0732543b83b88e0ba35c3b8ca4282d44a855164174938d606e14c651ec0ea1cc950b70722146984b1dc24c1d86716408a0bc2383a3ec3b8531ac9d)
x89_h4_3_56)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_58 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff20ba4100000000000000) :=
(br 55
(k 7 13 0x8b820a524a848c4aa522f8699171760912142a8b61fe4b8ee12a41c0d86d13420a19cb30a612c45c7b1942e44a85f0451dc3284d1642144b8530be1e42cc650532542c8731d40b2948338791ec1d89109614c3a88e0730f64a80d8be0961ec772741e43f82284d0ca12c208954a427432a2e1d46b)
x89_h4_3_57)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_59 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff20ba4000000000000000) :=
(br 56
(k 8 17 0x5ccf0fb21a0ba34a2e0771a43985f2740e62e834a2e024e907f19e4a445c6d3140ba24c730d225c1cc498b61fc2f9e601e8972cc748c51cc2144e81d1a43cc348be0d845c8987721424c3d0c51543144a8ce1d21041d89318a4b87f0850423681483d0be4e85a12a3bc348e713a1f8758348920be154348b62380f44a8b51cc15c4992e1261345b09e172154348771fc24c670691fe25c7a8550be4e8b216a40c1e84904f1b44e8d60eb0a62a8328be1ac75)
x89_h4_3_58)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_60 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff203a4000000000000000) :=
(br 71
(k 7 17 0x1b98e2ec2482c8570be1ac430498ca1342e8f20963ec0781905a244254690be308444498ca1742683492a2d83286091b0a62d8612121e41344a8720f22389e0d215c1e45d0a617c14c1b8ca0eb0f20285f1841843c86513c0ec1644a9260f4328b62a82985709e0c22f8898eb0be1845b04b0822546921448c0e50b23210a2542988e154244c519c10c3381b09a24e2443284d10a829171bc2d43489510a38838c851961ac75)
x89_h4_3_59)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_61 : ClosedState 88 238 (0x10080010000000000000000, 0x2000000000000000ff203a0000000000000000) :=
(br 62
(k 7 13 0x3d849a1213c1ec2446b2422540ec17c8f10c2b8ce01e12c2389084f086328aa01f8771ce3289507a12c67184077035271d624e3383d8d71d63585a84707e35c5f0771bc8993a1221c48486b0911de3383d8670be1bc8993a3684e9111ce3d47503f16e06713a83a4a08419c770a61262e84983f1c473)
x89_h4_3_60)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_62 : ClosedState 88 238 (0x10080008000000000000000, 0x2000000000000000ff303b5500000000000000) :=
(br 78
(k 7 13 0x4108a0c41c85909207b0de4a85905b0de2a8288d64881242992a0a62c824841122358ba0b91ac6905906a14c238fb19608e25c6b1b408e4885523e1263980b8491a432c6b87307214c5d19414c2e88d96e384938938ce3b8144950ee1a485)
(k 8 20 0x48c12e228ee1ac0d4358c20b21ac25c771542cc5d09302f08e288690ba35c6501e8b21547787284b8aa34c648ba08a1222885e8ba358570910b214c1644885315422824429996288ce1ae154498ca01215c1e8288ce308248510c248c4b82e923154258da05d35c2883086547c22816c9104612c208550a219c36a4a24c6f04989239893848a220ae1b5250410c2194248ce3b8758570ce1041c82a8ca1b4064368a2184444338610f40e43289213c12c6b0eb0771444b8570ba05a174672443f43591b0740bc2285d0350ba2d8770ce1987b18c9501d8530e6124950779220c41c85109205a1541b8c21a46506512a1243488e0972262282b09208a3091b1dc85))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_63 : ClosedState 88 238 (0x10080008000000000000000, 0x2000000000000000ff303b5400000000000000) :=
(br 56
(k 4 6 0x2488524608e08e3485d0470ba3582e8691dc9d)
x89_h4_3_62)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_64 : ClosedState 88 238 (0x10080008000000000000000, 0x2000000000000000ff303b5000000000000000) :=
(br 58
(k 5 10 0x19c0a491851073184950d318e1cc59845194056918490ca3b8708b91c408c2b87116408a3287708e1c469)
x89_h4_3_63)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_65 : ClosedState 88 238 (0x10080008000000000000000, 0x2000000000000000ff203b5000000000000000) :=
(br 76
(k 5 10 0x12317214c144550e64a81cc2b08a3581149708e16c658511dc0562d4692121bc5c85512e34c71)
x89_h4_3_64)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_66 : ClosedState 88 238 (0x10080008000000000000000, 0x2000000000000000ff203b4000000000000000) :=
(br 60
(k 6 11 0x358cb02e87b0ce598288671ad290b921a0447a83583a0a2174338b23b8d106d0ce265110b91c417616c3d9261b43581c8ce1c465)
x89_h4_3_65)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_67 : ClosedState 88 238 (0x10080008000000000000000, 0x2000000000000000ff203b0000000000000000) :=
(br 62
(k 7 18 0x9525212644c8f83c85e03f1e44e8d601706a0fc790562747706d1152509d06a194194910621040ac258c288889867a122745303ca3e114238e213a35c3090a0de10c288378650861450903308612c7917405c1a83f00ea222143893a10c188d20f21b4298770ca0f234835925174670d30de0c61ac792641f2488b306f48c2c8338c21c41cc9909d1a475)
x89_h4_3_66)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_68 : ClosedState 88 238 (0x10080004000000000000000, 0x2000000000000000ff303b9540000000000000) :=
(br 57
(k 6 11 0x2442141f85d364214950429922981942e85312a48a1208f17642c591221ac6705904a85f23c3d83f24c738852740ce2752510413a19c9106713a4784789a12223c5f00d04214c950ba0be11e3d85d24c61)
(k 8 19 0xc214c1f85d0ca15c2f80f82f8531443090a0551d64886110a4982a86309e1dc308429264a8194bb02b8652442786118c09614c5d92213c308be04b0a6488611dc3ac8a88f0a2498278318a64aa1210a0b25b8cd05d0ae938488950b211c5f0ca33807c910be24e1ecfb02543d07e2f8330e42387d8ca07e1ad1312706611c190328550be19c9108e2283d85305509644c298c612210c298d610a2f823c0d10a328a207b07a308498ca19c38c228be1220fc338d6148298950531ac2d45f0ee18c238798e308a328620a21ac328298631269390b2522082ec6309e194298770be19c592740572552707a04307e2151304a8851ec2c84f1443851d0431943342fa4e4e8d209510c2b92105f24c27812c2b89324427a120d60be4982a9b209e44c5910a1f610c692742744289502b49c3286919c6f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_69 : ClosedState 88 238 (0x10080004000000000000000, 0x2000000000000000ff303b9440000000000000) :=
(br 56
(k 6 11 0x22a4844986109e10a15c278550de17c2146108524d0912511e072254358be338719191092422883709311e2147311517c49c759211a49d)
x89_h4_3_68)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_70 : ClosedState 88 238 (0x10080004000000000000000, 0x2000000000000000ff303b9040000000000000) :=
(br 58
(k 6 14 0x3b8e30ae17c399222542542a9a61a611c328530950e630819491104670b20c248c1f891222082254770b24e80ac238632746909d03d07e3081f8ce388698388ce2746f)
x89_h4_3_69)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_71 : ClosedState 88 238 (0x10080004000000000000000, 0x2000000000000000ff303b9000000000000000) :=
(br 54
(k 6 13 0x21849c430564289322a18e4a84f02182b24410c3b84f1841bc3b92a848488ce1961131dc3282d1ec1951103b92a154358420fc29867274244214c7126126255090aa1264e8e60ce03e19c8511d08e4e81e91324c71)
x89_h4_3_70)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_72 : ClosedState 88 238 (0x10080004000000000000000, 0x2000000000000000ff203b9000000000000000) :=
(br 76
(k 6 11 0xa618c3b86b2743382f84f08619ce70274770ea8286734c17c4e8de0a21bc1e8e613a4248a84289e03f2441b8aa21213c6d03f0d6338338771cc65)
x89_h4_3_71)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_73 : ClosedState 88 238 (0x10080004000000000000000, 0x2000000000000000ff203b8000000000000000) :=
(br 60
(k 8 18 0xe61f632d2708606a1742192218c918318672320a46b93a11e11e2b8450de21431a0a0761942588f033214ef0cb03511e215051de0e43792610a19c3982288f0b24889d0fc40c9087305f0431dc328158c60fc910b307632c1a8510ba4986590b2145508504610c17c3b08f10a13c3b86f24c072658bb18c6909303f274338d61f632c13a5ba222221f8671b41cc1389387304e4289307a1261f86b0290d60fc9d1c412c1984309d0ca3188589119c3581c84324217c358e606e19c3985f1dc99)
x89_h4_3_72)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_74 : ClosedState 88 238 (0x10080040000000000000000, 0x2000000000000000ff20bbc100000000000000) :=
(br 59
(k 7 15 0x92194378229131ae3fc329220f21680b4329ae828228820821943c8aa08a1943c8961220921040e9e633c0dc2a8a206701c2186d0b60c4248991944a84a8c20de1547917c2dc7e89920a4e81984b1b6124264950aa051244410b627473)
(k 8 17 0x1a410c670491321843486716c2b812cf106a154630570574946f0e60ce184178570b61bc9706f0d219c1a4730ec2447a8670aa1cc4d0670c216c2b8348c61bc3993a2321a42d8990f20d20f22a92e126264398de2321a47f8972fc33c4986d061099074379668e82747b0961bc44c5b09d1cc1bc2a9260aa25c3484b9221bc632545f12902589344c18d070950a413c378ba4881b84b0370de488551240de2f8a209345c1bd2912a34849824d252122f87b0ae1262445b0ce308948f206339c4884a8d21cc13c398914148b93212909618c4a92207612c3d9320f624c6109316c3487925c12a308552121bc464990d30de3193a3284e81744986f12e244512cc5a83d0599220de8481c9ea24e47c7325412a348338970e6288490c222e2549119453))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_75 : ClosedState 88 238 (0x10080040000000000000000, 0x2000000000000000ff203bc100000000000000) :=
(br 71
(k 7 15 0x20601c928a22441042685d08a1544e8e623624467017ce3052488390a224c650451dc1bc4890b126086134498e62482a8eb093194124898be3082589311b194790290a618c1e46106f1247508985f18c2584a9260de208318530de1042445719469)
x89_h4_3_74)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_76 : ClosedState 88 238 (0x10080040000000000000000, 0x2000000000000000ff203bc000000000000000) :=
(br 56
(k 6 13 0x5f1d60ea0960c64789709724ceb46417c3c8eb1260e41989520e23614c4aa2616c8f8e61821242d82d8491cc69)
x89_h4_3_75)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_77 : ClosedState 88 238 (0x10080001000000000000000, 0x2000000000000000ff283fc000000000000000) :=
(br 59
(k 7 16 0x6a194269221226588283f0d907e228350ba28848859091194551270cb2741cc651a41be2683516a0de2c8650ba8d81c9f624e1ac3283791e308378be0512dc2385512234c5b0572462742749307e3882c82c8550ca498711b40ca8885d0de1c499)
(k 8 19 0x4952906f9664983543387537c0d8ed16a1bc48c488b50da0f64e8d124c6b0828ef0d211c4509313a1bc3486a0f424c2d0499234942485713441c2691f0498b615c3986b49c48824d271d62441d8b22a80e8030e72dc134358de4441ac378ae3a83483505a0f42683986b1d46703493a13448c551110f63a8c21ca4941544903d144338330ea2461a42a87515c5d23c0fc3387b21a3745a8838671270aa28857122478be2524445f81c8bd2521541ac6324c3ec2a91b1220ce24c9d23c24c318d31ec6507b19e39c12c3d86317c23e1b44e867374688751ac3cc398670330aa2446b0f6222274358c63293209217c1442ea460564e82f84919c2b80fc3593a1b4930369c23d41ac8c8e70de17c550b31a20f47326471))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_78 : ClosedState 88 238 (0x10080001000000000000000, 0x2000000000000000ff203fc000000000000000) :=
(br 75
(k 6 10 0x264551c206c1c83787b0aa2c83a85917213a264370721322a8be1221ec26455072328275091a23b84c84c86b17c17c6d09919471)
x89_h4_3_77)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_79 : ClosedState 88 238 (0x10080000400000000000000, 0x2000000000000000ff283fd000200000000000) :=
(br 46
(k 7 19 0x7a37c248370de4881e83186b2444783f19c06a488621220be3384887a2884786308f19c3989e11107e17c911542c83986f8630d6489271b44240c41f92223c2384786b18c2a93a0be2445a88f13a3d8770670c623c29877184388488cb0ce122318730d61dc99)
(k 8 19 0xf64787f9231ac1ec530b312a1ac0ac2789514c348be03109a1a46524e31802a8f9220660f4951ce39848c6b0b208f494238431a40dc570cb2220fc5301ac910860e83709514c5f03f0ca12a8888ea463185a8f64e83582f8574447a8731ce2549909d1010a60522f83f24449c39c5f0e64c8aa05719614c8f0910592545f01d91e08210c2c92a14c9904a9114942c80318c474298651ec6109384d23a0a61ac4706b1941f92224e1ac478651040a64882685f2541f8a211e4442545f184254328f606517a8887b07e4e83988f0be14c691323380f8348950dc1881b8ff0be2549d12704514414c9d0be264670229221ec2f83392a3080544ea4e11c2f8aa3b83ac3488e07c14c4a8591442224a87b1961a43d24e36849c6b86b0e617a1dc5f2440c4244732542ec3187318439c4c8f52740564a8da1232544e89919c6f03493a264124950c10922547b07b18471))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_80 : ClosedState 88 238 (0x10080000400000000000000, 0x2000000000000000ff283fd000000000000000) :=
(br 45
(k 6 12 0xb90d61a42f8650a618c18c730df08614c398488c6424950328f61643582f92a1dc399322463884a8db0b234c6f)
x89_h4_3_79)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_81 : ClosedState 88 238 (0x10080000400000000000000, 0x2000000000000000ff203fd000000000000000) :=
(br 75
(k 5 11 0x929172542c911099122328488551322e86f0e20951bc388ee0991dc358950d21c45f)
x89_h4_3_80)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_82 : ClosedState 88 238 (0x10080000000000000000000, 0x2000000000000000ff303fd555000000000000) :=
(br 46
(k 7 14 0x3913a12a0c62744a8be14c359220931e21642f8ce25c17c2a8631cc1245b06f0670dc2f8288a62522a8938c64883247886f0e64a825c25a462446b0b517c9d1ec0de104248590730e42a8470c64e8378632442746c82452514c2543f09d154358b60e63391e0a20e4188490be1cc48c2485927477)
(k 8 16 0x144658378ef04111e1bc318a20e40f42386f0722f85b12e3d89386f12e1ec1441ca363b847c2486746c730ed0a617c0a42982286323c2d43388f07211e319263987d8de2c81144904513a16c5311e12a12a47c49a3634c7b01a93a1342d84503525c7708f0f61ac7d8be13a1344b82689d1ac4a84982d88a3b81644d093274358e605749c4b88f0e60f42289d0d62f8a223a14408e248d61da104298be20624e2c8258ae0a22f86b1dc5507709a25409a3d86b0ee25c5905105b12e3d8aa3183983da3e23e49847c188ee1cc4e84d1444a4318288930d63b8aa0e6478ce09631480823d030c634c4987708f17c59066a3e12a1ec9d07a45c5103901d144731bc91))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_83 : ClosedState 88 238 (0x10080000000000000000000, 0x2000000000000000ff303fd554000000000000) :=
(br 48
(k 7 13 0xb64882f93a05227411e2a83f0ce1ac2e8338450ba02c2185f254930198510fc1144a89a16c4981f09319c911cc49c6b91306289d2cc8392224e2442892a0552444a8be3b81222485f1dc9704d0ba34c144670550911ac42c5f1131dc298972747b)
x89_h4_3_82)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_84 : ClosedState 88 238 (0x10080000000000000000000, 0x2000000000000000ff303fd550000000000000) :=
(br 50
(k 7 13 0x44c2c8b30ce24c2446105506e19c19c9505f0961041b8488aa1223393a0930d619c910672546103388f2544e85908f09115c6116c77019c931a60aa126308ee244950339261268f8498950fc9d024c8f07e4e8530931222e8b639817d1b0932444a84991f12a1847325c45416d1b2261cc4b8498410c212a1c8208ba0aa134308430ce288972747b)
x89_h4_3_83)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_85 : ClosedState 88 238 (0x10080000000000000000000, 0x2000000000000000ff303fd540000000000000) :=
(br 52
(k 7 15 0xec4993a19c4a42f85d05d09a1551b12a0550863284996a0a62d824cb511e0f45109112a3793a08f2746105a89d0be4a89119c7b0450f611e2685d12a1544942dc8f07e14c4a8fd03d1ec23c5d27412a488c608f2746087b09514c61091126338e621a23c3283288f46c7281f06e25412621848a420f60f82186f1541b93a12a23c6101583f0a61747e93a2547308b8450aa4888892a23c671dc274328498631cc254771da34497)
x89_h4_3_84)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_86 : ClosedState 88 238 (0x10080000000000000000000, 0x2000000000000000ff203fd540000000000000) :=
(br 76
(k 7 14 0x5106a0f42e8650d24889d0dd0ba2d45b0c20a23384e8cd05616c4142f8971840d4378a20de25c6909d1740be36c4892e3289392a3b80e82d06a16409a1585f0c6288828b50a22a89503489d2d46e85116c12c2f8c20372742745b05b20a308971940aa2889d0ca0f4671ec4a43585d0ca16a3743485b0ca174074328690460f46f23c0ca488fb1dc2ec3b8d32541544e82d0ca0d2194951ec73)
x89_h4_3_85)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_87 : ClosedState 88 238 (0x10080000000000000000000, 0x2000000000000000ff203fd500000000000000) :=
(br 54
(k 8 18 0xd60d62984d0430d61341f81c84316c888930488ce3492a1fa1bc154208910c2358488a61263293a089866698c917e0541149283f144378888ca0dc484950378dd095194931114749d09d1090a21ac5c92a2d83282892a12a4e8ce01a9be08432922254971dc4943fc5307e1ec2e90f02e8d91ec1749309214c348771fa4a8928498ba1261f85312e0a63d93a3981342d84a96a3ec3581c8c63d85f8328f62542545b07b25c7705c8950b6144771bc99)
x89_h4_3_86)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3_88 : ClosedState 88 238 (0x10080000000000000000000, 0x2000000000000000ff203fd400000000000000) :=
(br 56
(k 7 17 0x1c8bb0ce2061bc6993a13a3084a86905a0743984d08a0510de1a49d0952642687a0390d24a84e9321142689e13a05619c990460ec358118e608e1444f1540b422875873154268c90990f46104b04b2641cc2593a0990fc2b86916c318ca0990345d23c3ac5a83489d254274698610e64c8f600d1cc19c5b09205b1cc3b8651841cc6d0950c22fc3d87702c86916c6f86d1cc9d24c2541651b1321323d8838b324c97)
x89_h4_3_87)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_3 : ClosedState 88 238 (0x10080000000000000000000, 0x20000000000000004f00000000000000000000) :=
(br 84
(br 87
(k 8 20 0x24c65a2e1e44e8990c5196274428ab0ea1e43f8991c41fc658991941c43687905d1d49b07500a45c2a82f90a3b83886118a0863f89b1161047d07b0ea18c3144c8d60de2ac7d0ca1dc2685b244384498792320961acd71fe26c0d61744d8a63a9090532ac219120d61363a88b8ee0ce1ec7d09b2ac26c8913a4083886107a0be4946d0f21341144d84d0e2328328d20b618c388ea0da1e4268ee08e09a22cab2141043887b1f440c2683a8ee4e81f8790710f65586b136409060ab02e0a4770d307538c831124b83b8d10d11c61248311240487)
(br 73
(k 8 21 0x7b0ca1bc11e1ac318aa47c0f44b8ca1340dc208de1dc8909d0ce0d45a82587a1343281683f0ca18c288771544d8f212e1e44e85b1740f64785d8970ce3b84798a0be4d8288970c6418d218a25c444830831f614c890be0a61dc6503d9fe45c6b07726c6d020ceb48c8c89b0d23882a84d0ba1a43082a85d1dc4d86518a1363884d8da398348531061ac1b8730ed07e478448490be23d051070d635c9b2041a446c830631942989d12305a1744b89d1dc194810e23f8628fb0c61bc36c408d6274164358e2458398448b60f10de4487117c328828d211e4190a0fe1ec1b4339120ba17c650d61dc91)
(br 75
(k 7 15 0x2641ec929011acbf04e8f21d449c1a8751a4368458c22047583a89d06a3d90608117c364871060461ac732060ba274691c4344ab07b0f22741244c906132388ab194244244d302902e559031dc34c8f8830eb1c2458770c52ac89)
x89_h4_3_8)))
(br 87
(br 76
(k 8 19 0x308590da1943393612e358711ec2061743290d0da4d8f21361645c85c8631ec388971d40f22f4858690761642a936136388388d635c7f05f1721c43844d8710c63d86589b0d64882ac451fc3c8ee07a1644d84905b0d20b23086f0c62ac388ea1dc950d104f2548506f09d3d4328118631e42543b89b2ac7d01341502e0642080f26c41c4b8d60da1d48c8b512e2ac7109b1648b071222134298950ca0d2254770fa4381e8650a20e21b4338b60a626c2485f1bc2148b0230863a89090f1ac10c689291d22c84286f1fe3d8288fa0be35c0686b25c1ac7705f11605c3a87d2ac0bc2387721c89)
x89_h4_3_14)
(br 85
x89_h4_3_21
(br 68
(br 67
(k 7 18 0x3886b0d21341e83284b0ae17c3584b8a60d2319092441a4358118430a6488971062d83284d03d2541343283d25c42491099124670670b612a388971540923287503f37c848971a207a228551e407e1c44506e1ba254659323684887908a2540e22283713236838879154770368450ca2490f03a3f83f83fa463242a81f8670d626c6d1f41f43f88e87f19c248338aa2161fc5b12e1dc81)
(br 65
(k 7 14 0x650630ea858490491c46d81a51921e0621241b8ca24a2f90a19a3048d84b90a2121141589e03e1943b89716c13c428d310c6d08d98218226c6d07a214194cd0690321044d8b60c42182285d3947f04b24a3345c83f9a217c1d49b09b19a0f44b85f3b4791070510f24b82909714c1e82f89b1a40f42e81685f1b46b04b8da0f52310f09e0f47f22c24c25c8b02485d0e26390f1b4136918d313c81)
x89_h4_3_29))
(br 77
x89_h4_3_36
(br 67
x89_h4_3_44
(br 69
x89_h4_3_48
(br 65
x89_h4_3_52
(br 64
x89_h4_3_61
(br 63
x89_h4_3_67
(br 62
x89_h4_3_73
(br 66
x89_h4_3_76
(br 60
x89_h4_3_78
(br 58
x89_h4_3_81
x89_h4_3_88))))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ h3 h16
  have hxq : x = 88 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 88 238 (cells c) := by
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
  have hfr : Fact 238 (cells c) true 0 0x10080000000000000000000 := by
    rw [show (0x10080000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 88) (Nat.shiftLeft 1 79)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd3))
  have hfb : Fact 238 (cells c) false 0 0x20000000000000004f00000000000000000000 := by
    rw [show (0x20000000000000004f00000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 149) (Nat.shiftLeft 1 86)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 83)) (Nat.shiftLeft 1 81)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 88 + 1 = 239 - (88 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))
  exact x89_h4_3 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3.result
