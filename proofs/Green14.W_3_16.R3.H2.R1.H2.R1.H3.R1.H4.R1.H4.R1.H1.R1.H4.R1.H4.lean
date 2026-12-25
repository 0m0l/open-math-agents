import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4` (outer symmetry below x = 89).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4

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
private theorem x89_h4_4_0 : ClosedState 88 238 (0x18040000000000000000000, 0x20000000000000007fa8072000000000000000) :=
(br 63
(k 7 16 0x14c3a48882b8910a22d8531f43447c89308a1f21e4630da2f45f02497e11c18c5f0ba35c4985f821072144531940a61d8bd23e4a41742b8da1262c8e20da49c7d8470651746b01d1a20723e8530ca4787305f1ae124388658490e23a86b0751264783a8532161ac5d25409912a228d132c698ee0d31262c8398ee10e208658390ee0ec2888f1948d)
(k 8 21 0x164710ca3c85f0da2540742b82392a126234590bb13c11c4c88d18c1a44a8b60950742884f0c63282685709e17c2ec5310516c7923c18c3685f0fb24c3740281d07a4141f84d23c3481e48d0d2298469320f22c84785f11a1b46505f23224c951cc2542f4488950ca478ea05f22a15c5e86523c0ca4785b8750ca3c9320e24a8911ac1645f86508d24c6886b03d0d224c3985f8791d4359320652e43592206b2443992a37829824cc71723c48f10d1942fc6d04711e144658478cb1841bc39a164a80e8638d1164318dd12a1ce368d64385d82b91e1964c82a869082184870410e210e6592a1962ec9103490e2644688f11d0de4a85b18c3e436879132254488d63b81d4630d2264264530690c22d86885712a2647302b24c44c5f8710ce26444c751bc1223a86f0d2264771130ee2545f87521c7d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_1 : ClosedState 88 238 (0x18040000000000000000000, 0x20000000000000007fa8032000000000000000) :=
(br 66
(k 7 17 0x2f46d84d0570be4984504d04d17c3385723c08f1cc249fa19c4f0cb0550d2478c61262986884309a4380ec7318e21c4786588f18c23c3989e3283888f0e607a11c2890e4a80c84512a21e1948f10e07a498d60921d4258630ca23a2f85304b1ac4a8de0470de2a82912a1ac7709503797233d2319621c4791121a11c24c2886509e308771f42640e64c9963ec3484ca160ae1d4378e20d21c46b0920ac7f)
x89_h4_4_0)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_2 : ClosedState 88 238 (0x18040000000000000000000, 0x20000000000000007fa8030000000000000000) :=
(br 61
(k 7 14 0x23c494770bd19e18c8fa420fa8684c84d07617c4787d07a6881948f0fa8580fc328cd23c1d43086921c488991ac1f63b870899194378910911ac3e8da05709a14cb906b02a0a4378ee05a1dc378fa4283448f06f03a3881d81d1ac7f1011720ba17cd109e09e2646b0da06d35c2f8991f493)
x89_h4_4_1)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_3 : ClosedState 88 238 (0x18040000000000000000000, 0x20000000000000007f88030000000000000000) :=
(br 77
(k 7 18 0xd10260d111a2283b1cc378750f22441a43886f0d62443c89e12223c14c3486b0261cc4897a344590750e21e4244690911ac630710e63640986b1b40ba37c1b8530e23a8932541543648f0d21ae1a4249221ac1bc3a8732547706f21613c3b8d121a18c2dc3a8da3d81eccb1260da3090d0671223b8fa23e4041f84b21a1441947b0de24c7f)
x89_h4_4_2)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_4 : ClosedState 88 238 (0x18040000000000000000000, 0x20000000000000007f88020000000000000000) :=
(br 64
(k 7 13 0xe22342385f83092a49815c2392a1b47303f08e6583ec378e232c368fe1ec2dc12c950951bc3d8ee17e1b4870eb0861ec3b89519608e16c6d1ac434658931250ae19c730931843d83d8ee3e8468770771cc12c3b8ae4544943a8da222174368c20d6234368911ec1b4398771fc9b)
x89_h4_4_3)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_5 : ClosedState 88 238 (0x18040000000000000000000, 0x20000000000000007f88000000000000000000) :=
(br 65
(k 8 22 0x1244986184b1262e81f8870da1ac470498ba0be3684d0ca0762c8358c2318510610590a21845d092378888590a61948d0368ba124798511262347f06f1261b43184f08e16424c7f0d63884386311f254378ee11a14421c6b0de3984a8eb0a207a1584901d0ca388ea11a33c2883885d0923782546f22e1846305d0e23a9361e619c7d0e90e21f41846787711a12a2e8710ec3a43e8871cc3a8c722a03a1d46d20423442c4aa323a43187508d09621d1f2261ac21c9123c3641d86886323c2343d0770da4d83085d1ac1b4811ec2ec6590b0ee0a24a8288491fc3581f86b1ec85)
x89_h4_4_4)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_6 : ClosedState 88 238 (0x18040000000000000000000, 0x20000000000000006f88000000000000000000) :=
(br 84
(k 8 16 0x3a104268428398fe184378e20de21c6e92520a1d47703f8e21042686f0ee2f83b8710fe2c81b8630e61bc2347b0cd11a1ac3b8fe328204772221323587b1110b61ac3b8fe1cc308fa24c1cc3b8db2161ac6592a1ea11c468870e60e64a8328951dc830730a618c2d86b1b611a418219c617c16c7b126478828378aa1d4414328770ea0b8348750712043d82a20a1d44a8320f62044987e0de2044a8930ec0cd0dc1f817036248670f41a43d8810e49b)
x89_h4_4_5)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_7 : ClosedState 88 238 (0x18010100000000000000000, 0x20000000000000006fc8000000000000000000) :=
(br 67
(k 5 12 0x3b04e1260b61cccb0a61ac9508a12a2786384d11a254254551641ac6d02c8b613c368ee0da13d0d)
(k 8 22 0xb91ba1b44a9ae32c32c230471d40e27d86d12a29863a260ce2543b03297646c658be0be1cc4942d8d21f43a82f9250ea369361360fc10c690e512a2987583b17c2ec2587532c6f02888d0b62f8bf1960868e89b1fc2546587283f1fc6885e85726c1fc4a8da076378d609e14c3985f0291c43686902f8951b43883685712a26c7511c2545b0731440fc348e51bc15c7292710a358298dd0863f9160b61343890b23e34431c2a84d0ae4583b1ec0ae1ec378e212a2d86b0fe33c3046787b13416c358270961cc451dc0e43a43b87f1b42542f8471361dc7305f0ee0fc5111d12a16c378d61ba2367d8a62c87389b07d07a16c329a21dc4583287d42c1343e8f64781941d8951361142a8e619a16c7102289b09e3987117c17c17c4d87a16c6d01d85b1242f89503a3782586721e3581d86b09e31c868d206e31c8785b0aa07a26c2d8da3e87283b1ec26c7a8b216a1bc11cdd22c93))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_8 : ClosedState 88 238 (0x18010000000000000000000, 0x20000000000000007fca986000100000000000) :=
(br 72
(k 6 13 0x18c22c318de09a368690ce1e422c7f26c08b17e918de1a43c8918410220549b10a19c26c7f17c18c2d87906d1347706f10a0ca3b82f88b1fc6b)
(k 8 18 0x4690b05f0631d44292a1c43c8494668730a61243a90a1c41cc2585b0c612a2691a12a3087904b11a1e43889517c6f0bb0b618c1d8239ae2fc298288ff0a63547104b04b1c42182588d16c1c4730e90da1cc208c118c5f1fc0e210a6186712c2985b05718c39473053119254398711844347907119e0421c49521a15c7f1dc1e4428238650f22547705f0760a63c8950951846f09187136c8185d0da1141e4770bf0de1e4631fc6b02288e0ec3784100da1c86948c6d8612e4748be05e11c378250c21d4710471ba3a47d89a21a15c3787909a3cc770751a22d82d8710210f23b8748410e22f8fe21e254908388ea1aa15c631ac8b05d04a15c1ac4d0510b61bc69038a4218c2b873184134388da1251cc484318711b4394268951bc8691a0dd21a458632063a812a3786521a1b84a89a18c770610ea1948686d8290e2358f20ff15c8683f0960950e2158de104858791fc9b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_9 : ClosedState 88 238 (0x18010000000000000000000, 0x20000000000000007fca984000100000000000) :=
(br 61
(k 6 10 0xbe1bc2486d19447c3683984d0c62f90b2e40ea0ea8881a0ac710468751c43184d19e3b82b8670ee3585e86304d1dc1946d0691d49b)
x89_h4_4_8)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_10 : ClosedState 88 238 (0x18010000000000000000000, 0x20000000000000007fca184000100000000000) :=
(br 71
(k 7 18 0xb71c44845b02a8e24a85709b11610c1c85717c23423443136318738950be18c5d04d8e21cc3f8951841721143189e1044d81d1d42544d0750f212a308ca05b2542685d0ea0e23c8398ca358254c30c626c2686509536c7708d892464268570ea12a318cd0f517c6700e8751949184d1ec30c5b91513618c31c3b863136328268f63487384d0790fe1045d04d8631d43587719491)
x89_h4_4_9)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_11 : ClosedState 88 238 (0x18010000000000000000000, 0x20000000000000007fca184000000000000000) :=
(br 44
(k 8 14 0x5f11e36c2683982d84b1fc6d832873136478711d40b619c4d0da19416c3289b0e23a8f60ea36c3589b0730de2a83f8730ae3d86718c0763d8950fe1cc1ec2a89b0e61fc7503f88a1bc6318416c26c7f07f23c13c378c21c4398ee17e0f42989506d0ea4d85f83d0a21bc4a8d21362b88685709a3b8268571ec8b02a8de1ec338710ee1b44581383d8a61b4610710f61e8868770c623c788fe4683f87b0f313610c5f0b911e4583f8ee0aa1dc6d08b1ac91)
x89_h4_4_10)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_12 : ClosedState 88 238 (0x18010000000000000000000, 0x20000000000000007fca180000000000000000) :=
(br 62
(k 7 14 0x318430a617e1e4288be0c61e48d0b611a14c2fc218531fc868de0f71fc818ee09e1645d8e60c614c3b82b8de18e398ea0c61cc3a8770950ee378d60430c614c8191a0a610d230bb2063987723c2344a8388630e6928cd21e0c63b87526c23442846a1e21a2345f0ea1ac7b)
x89_h4_4_11)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_13 : ClosedState 88 238 (0x18010000000000000000000, 0x20000000000000007fc8180000000000000000) :=
(br 73
(k 7 19 0x248950be04a3347104a85f1cc3f8aa1340f42a88f09507a398711841fc4d92117e0fe1e83b09b13c5d0db09a348138650be1448503d0fe1442d8da10a1b46b0710d61841849b1e40c61844912a1c42f8de21e19413c5f0da3d83685f08f1ae0f4b909a4342e8fa1361fc2f8428d61f49103e87136c1283e87f0e6318c706f0d61b438873184590748be0f2254711f60e22546b0951648b)
x89_h4_4_12)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_14 : ClosedState 88 238 (0x18010000000000000000000, 0x20000000000000006fc8180000000000000000) :=
(br 84
(k 7 18 0x1c40184b0c62540b61bc950ea1ac308e62364347707b8851f4358770e23d82185b0a60b61bc9523a18c308710d60f23b8fe0c24987b8bb0961dc468630e61268d86b1961ec1f43b9224785f87b0ee1c41e44a91e33c8b09312a22c3a8258868290ca1c84786f0c61e84105a09e17c119260ce3d8261ae1dc3b10d0fa2543785711d0de1f44a8c6008368290f60b48686e0ae4343d89310c20e238370ae19c3f06b09a1dc3a82e20e1bc3487b0549b)
x89_h4_4_13)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_15 : ClosedState 88 238 (0x18010000000000000000000, 0x20000000000000006fc8100000000000000000) :=
(br 67
(k 7 17 0xcd0fa3f90d0f60fa254430ae24c0d213c71082164299160fe1f42543f99611c298c61722543e89a05731c268ee08b11c20853126126388318b212a3287718410a2541646109a458770470221343087718c6b04312a1341344a92615c358770c24780aa458d608b1ac5911e1dc910710c22343b83b8fa23ca9)
x89_h4_4_14)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_16 : ClosedState 88 238 (0x18020000000000000000000, 0x20000000000000007fd401c400000000000000) :=
(br 69
(k 6 13 0x26836a4e17407a1e49384d0da1ac6f09721a2f46905d0da1bc570a2448248570a623c1645d03c8921743583f11e1b4630490ba3492222e104418208da2461046f09a0ae1243784d0ba318711250aa14c5c90d1648d)
(k 8 18 0x4f1ec138770c60b41e8650d224c2e8498831b61ed2710f23e1be1ec4798a3742e8cd10f09e49c23c27893194bd2242f47286d8e211e4347b04988a1c49489191b0c2278de1e4314378410ca1344b83287945c1e50d1dc1742f8d90971bc2d8650ce1e43b8378791541f8b204d15c1f8cf21a1941dc2685f1bc8b8c60ee0a46c83f20c23c3d8710761648923446c2a9230b618c388970388d90aa468938f624c358971e40932348f85d05d0ce34a361543583892e448da0c21442a85d0498c21bc7b01f84920c3d8c604d0ba1547b17c36c670e51b619c6507b1a435824cdb1e419c2e83d9010ce175251c60ce1747906717c6d05711a19c3d83586112e2481590d0ce2f8ee1961ec8903d0451dc328790ba0ca3488923c91))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_17 : ClosedState 88 238 (0x18020000000000000000000, 0x20000000000000007fd401c000000000000000) :=
(br 58
(k 7 21 0x4484342a86b08a4486108212c388388d24586308b164244244691b41c4328591dc2247a8770631124885f0e243497044a4a12c164658890ce378710c64348d025c2b08a458770b218c18c8d23c10d2242586309711a1445922c3142684b0b2368f217a04c3190d10311a25c358690f22c8098970aa368891ec112298d924e1a44b84586d1e483)
x89_h4_4_16)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_18 : ClosedState 88 238 (0x18020000000000000000000, 0x20000000000000007fd4018000000000000000) :=
(br 62
(k 7 18 0x7308a1844483b09e5e86683d0aa13cd104518c17414c690a21c430a3619e10c7587b1120b6288751641c46d8630631444491a17a0c22248f093174911251c63684884886e424368510d6184348ee1b61dc358d11121b4868f219e0c68f8690ea07e1643190d2340ba22446a361c45b22c38c6784321a1947f80b8711b4234488651ec83)
x89_h4_4_17)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_19 : ClosedState 88 238 (0x18020000000000000000000, 0x20000000000000007fd0018000000000000000) :=
(br 74
(k 7 16 0x7101b45d0ae244890e2928928670da17c2d8159161c46f0328714943785d1dc1a42e8e606e0c2245251030e613c488de41822c4b8e21b42f87988b18c328388ce1341c4798ee08a1c46f106468328510b217c1541c8411cc378318e2073304218dd1840e42e8e90a2368448d21b6184278630de3592603f0ce1742484d244348258a2184434410510c212c591250c2318710510c21c48d1d411609cc11ba10c868498da33c7d)
x89_h4_4_18)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_20 : ClosedState 88 238 (0x18020000000000000000000, 0x20000000000000007fd0010000000000000000) :=
(br 63
(k 6 10 0x1161169386f08f06f44c8890d2240ba458930be1dc910248de2247904592322a2251f21a35c9507723e434338ea0ea3946d8791a21b47b)
x89_h4_4_19)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_21 : ClosedState 88 238 (0x18020000000000000000000, 0x20000000000000007fd0000000000000000000) :=
(br 64
(k 8 22 0x8b43474a360ca4481b4c508343448c592341bc398690da8b8868650de1743892a22622c4488e06f206248710ba0e22248b22e8f88f83f0e21743291712a35815c1f85d0e21ac5f18c07e1bce903605c1341f896174318c208a0ac1f87107119e10c9506b0c22e8fa06e1341f43f0ba11a3946d892488258570e74940fcc521a20e47c6f0c607e8b82d8610e24944192a03612c911d40de20c1d4cb0963042b0921c42e8ee0d1036484c506518c2485d0ea22e1143286d1ac790234230ea11426a4a4043184b04508b244308ae0ea3e8318ca4788f87d0c22244688388e0c213c950470c241c550490ba0fc478ae20e48c650479122351703f0ba489260321546c86c8971842487a8f205d0aa918e609a1f44685f0924884681784d494248e90fa3682786d0f2358891ec1541e85d1091121bc9503d88f184378ca11e3a83c8ee1b47f)
x89_h4_4_20)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_22 : ClosedState 88 238 (0x18020000000000000000000, 0x20000000000000005fd0000000000000000000) :=
(br 85
(k 7 15 0x8b86d24e0c21ec868db11e1fc3c9221c418c118229221e42446d0b204509c771d40da8f9170921d48902303e1b41f89283f0ba124830631dc388910cb1063a828853196244389124a82287912610c328891a24341c47b1f41147388922e11245c9704f12e1bc30823194124388ea0ba1c43d8e51dc3cc8883f1964a9020da16c4788089513423c308ca0b23187d0470ee45c8106525c0dc9104b1e48d)
x89_h4_4_21)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_23 : ClosedState 88 238 (0x18008000000000000000000, 0x20000000000000007ff1501000000000000000) :=
(br 58
(k 6 10 0x35a3640c418690961861340ac7b11621c1643287b23c21c369069382545f08e1dc479132042263b8470711ac2f8899170d24786784120c85)
(k 8 20 0x1cc6306b0b22e9160c20921845d20c24622d1f0e23b84186b0e634817c8b0b219c398de0571c43289511f03f0921c42e8c6254154628c22f89486506e1643888e01f0e6158450be0be4a8ee04d20e0f83b23e07a13c2c92a22e1347320c0f44191305d09a1945f08a4790201d8561146309614c4985f09316a384238951c44582289307117c23cf10d711e10c298ca30840840a3636c4584b1dc2540ec408491dc2f84a8a63784940e49348c11624a2609644c248e70ca308498471c46b05f0e21163582f8c223c6911923e1041243892602e24c328c2144258868931a4830158ee1260ec6b0d21262986884f20c7b2141543287102a85619c308491a407611c950ca0960721243486122c4a8450763585e84514c850878491165f82283d07213483204870db08083f07612cd3424908bb0c222c4a82f82f07647c2081f84b0e616c2488b20c238652046d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_24 : ClosedState 88 238 (0x18008000000000000000000, 0x20000000000000007ff1500000000000000000) :=
(br 60
(k 7 15 0x9a3842e8b705d0ee3286d02891636c1384f0da1dc5506f0ba1b4630651c4134458750d21745c86290109611c6b01da3e1746506b1c41747705d0d21148f0f90ea2f90a0c50b2418628be11c3b8768f30f6479021020ec428e308e14c87)
x89_h4_4_23)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_25 : ClosedState 88 238 (0x18008000000000000000000, 0x20000000000000007ff1400000000000000000) :=
(br 68
(k 8 20 0x3283d0ba8f8270710de1742fc2f8d210a3587522c35c3888d84b1ac328378651261c45d0ea2281d4bf1ae278259090921cc1f8650d636817d1921a0e23246b8de3b81146b0da1cc338711ae1ae1c45d0ae0d635c510d71bc1b4751e40de15d1f17e1a41a4751c64a81c46f0960e22e8510570ca1cc4986b1a44347516c03988b2dd2504e15c338d20ae2e83f11f24c378751640be9284106d2362146092623622c6787108e1643986b1a433c7520c04942c8d85347c898510130a646c278d22361b4388ea055494388c11ac870e91161e60fc5f10e1ca24c899061d48684389316422c470df1dc8107507549415c268d22063cc2185b2048f)
x89_h4_4_24)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_26 : ClosedState 88 238 (0x18008000000000000000000, 0x20000000000000007ff1000000000000000000) :=
(br 70
(k 7 15 0x25235c2387508108c1c45f0928752fc2f8ca1b608a2583b0f60f6408758730ca1ec6323c2421143888f1941d4630cf22e17432a1a18a2041d8de3b8698390a238c309230861541b43b87513c1c4318811bc9505c8ee17c718918610e2204950e323c5b05102d1c41b4951021941743387117c3b82186323c590930ae1263284f03b09624c6f0b2076698430e60ca1bc478b64484a8590ca22487)
x89_h4_4_25)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_27 : ClosedState 88 238 (0x18008000000000000000000, 0x20000000000000007ff0000000000000000000) :=
(br 72
(k 7 15 0x408510d214c1bc3385b0c60c61bc690da08618c752541ec4086516409a1748110a19c3488f8951b43c84a8ea2f88d85d06d19c0ec2790a1a641c951ac1143483d9021bc2143d91a464234791920923a4338f316c7709322e4a417c4084912c13c3f10d10e35c6506106e0e45920c1d44086b1061ec619170630f61a44089a47c5e83d00f2120e42a83b0951d41ac3d8c62e91e126494378870d210a3a8134bb23c21c499c644c89)
x89_h4_4_26)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_28 : ClosedState 88 238 (0x18008000000000000000000, 0x20000000000000005ff0000000000000000000) :=
(br 85
(k 7 16 0x4787711f06e3487110e09347c810930932e44a8228ee08a4790a08f1142f8ea06e214408408ee38c1143091e3c8898e30b222612c730f21943582290e22638c0f86b1a411c751020531cc0b8591dc1a42386507e479120b2194114318470ca4785f1071ae1d47711118221c890452548d02f92a19442c1c91e0d238c8923223491)
x89_h4_4_27)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_29 : ClosedState 88 238 (0x18008000000000000000000, 0x20000000000000004ff0000000000000000000) :=
(br 84
(k 7 15 0x3497e0650da1d4611ae11c2e8e20438e611c610ba12c6b0308f22044887511a2f82f8790aa3b814c35a3608a1d48b10242c0dcab05b10e489120590d62ac450910b22ac168be4a80ca248370b61b46109624c1d44710b1162048906d09a3b8328450b612c910630d24a90609a1942a8950ba1dc1568f9252241dc4087b2348f)
x89_h4_4_28)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_30 : ClosedState 88 238 (0x19000000000000000000000, 0x20000000000000004ffba00000000000000000) :=
(br 70
(k 7 17 0x18c3787b1f44843c85b11b10216c730e91ec890d7104438208e91fc24a16c378872240760dc550723e8411dc1c61cc891341f4438890ee08a1d43e8fe2c8204890c61f4484730f61dc4847f0b63281ec439120ae21c770bf1960dc7d2ac1ea32c3d912164268224f524216c650630f63e83184510e0ecab20c10610c398872248c8590c61048082385910e25821c4b08e0ec5105f0963085b1b606e1740c8832ac95)
(k 8 16 0x258ea1cc2fc2282e8794646f12515c49415c770de3589286b1191c63a9060492142a82f8ca1c21e43785b1740a4750751f47b02f84709a13c2d9060de258378e61ac1741e8551ec810850850e220c3688e42c10a418730d61c42f83b1141dc3986b0ea3e9560bb0ce0f47b04906e928810410d64181c81d2ac7f06d06d12c3881b4339061c45f91d07d11c124ab20414c3387113411c2283f0ab205250de438928771063ec17c4187d07e0f47b10e1d42a83a8871ac3943a9562c814ccb0b60fa2246b0e624a16c770690c6418418510721142e8fe1ae2fc3b83785f0fa41c3a84490609a3983a558228ab21c95))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_31 : ClosedState 88 238 (0x19000000000000000000000, 0x20000000000000004ffaa00000000000000000) :=
(br 72
(k 7 13 0x8a3287d05b0c64a8de0d60ec208f61561ec318950ce1ac5f0630961942d8ee12a0d62544b0fa2341a43188d1943943088d0ca559061fc4941ec490d61dc3f8338be2c8418590ce134358771561fc7385b2240ee428490f62dc87)
x89_h4_4_30)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_32 : ClosedState 88 238 (0x19000000000000000000000, 0x20000000000000004ffa800000000000000000) :=
(br 69
(k 7 21 0x750e30b61ec5586f314658d10960ea0ea268ee0f221c3a8d60e21ec3b8530821342c8d20de1d4239110960963b8378d64281547908a3e81bd071ee1dc3e88517c13c2f8590c208a214ab0f20e23a87d0e518c2146920c4941643885f0ee16c7b0450ba378248a238c32c5704905a39c2b8ea0be1c41bc3a9065591205f0d620c4924417c2287510e07341cab1964a8358410fa0860fa2f8ab20c1ac892041dc2c8ab05932c1f48304f2548d)
x89_h4_4_31)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_33 : ClosedState 88 238 (0x19000000000000000000000, 0x20000000000000004ffa000000000000000000) :=
(br 71
(k 7 15 0x7d18c0e2184290ba15d250572264946906d83908e174450f22221845f2ac08a174418a237447c418be05a06c6925208a2192222e20c0dc2986919417c7d0792ac1f48b9223d80fc2590619417cab0651e48103c84f1841e4770960471143c9560fa3d90e24a35c7a8871110e255838cab204890410b22247382787e1ea11c308960a23187a9071ec1ec4490e2061fc2684f1120fa0d81902e558328ab2148d)
x89_h4_4_32)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_34 : ClosedState 88 238 (0x19000000000000000000000, 0x20000000000000004ff8000000000000000000) :=
(br 73
(k 7 17 0x22a3e45c268650ba41c12c6d0c506120c1848f1a423c258c51e431411c8311e17c850691061ac8392a08e07614c418ab1f68f8d70ab1ae3d48f12a4484a8db0f612a5591a04511e628612040d64488111a41c4a91610611c2e86111a22491)
x89_h4_4_33)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_35 : ClosedState 88 238 (0x18004000000000000000000, 0x20000000000000007ff8720000300000000000) :=
(br 73
(k 7 15 0x2e8e20460f4238650650ec7304702f9c60ec730ca144610438a61446702f851214438731a4144278730aa48c1c84388f1841c4691ac07c2e8690a21946d05f0610ec358de23e2fc3984504f0d62e8691f40be1c8210a23f88e83d0ca07c09c4708607623c3281f17c81)
(k 8 18 0x48409a2591b091194630258d214c5704b14432c5d08611907a11c464308ee19c3281c8511c4630770ca1c45d0651863491e0b51a60542b83d17e11c34a3e3982f83b08606518c2184b1dc4742383d1cc810918451dc0e23185d0ca1a48f03d0ca23c811ac1441486511d2121948f1050c247c348e63a8358b90eb0ce1b43fc7506b49c2fc248ca4885503f0a610c398488651ac6911b07e11c7d0390ea38c3083a8d28e81e8470d60ec2d44b0c610c8121c12c114288c61f42983e8691c63383e86910a3981cc3086d46c751050fa0f43a8d62221c63d46323210a359221221dc4286b06b1d41f4670e62e83886110a122358730ea2f80ee1585f18c3e42f8960963a88f8e61ac811bc12c0be1951f0a23183cd1f21c08e298511ae3a83a845072144358de0921d4928510d61d61ac6f1741ac2386f18248c3b83999e23c2f8432047f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_36 : ClosedState 88 238 (0x18004000000000000000000, 0x20000000000000007ff8720000100000000000) :=
(br 45
(k 7 18 0x810961c420425892114298510810ca2463e87123c204494630a23f81fd251740aa248410e2102488510ba338388d62023984086b1c61b434c368e61f49304091e1b4488731a41dc2587f1020d6488498ce3782583089118c388288531fc18c20448a3e1c46f0e61a475021902154368750921442f4278c224415c650491a487)
x89_h4_4_35)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_37 : ClosedState 88 238 (0x18004000000000000000000, 0x20000000000000007ff8700000100000000000) :=
(br 65
(k 8 16 0x7f2443b92509e1220ca8f9250eb11e3084518c244228858c2378114610fa1343690e07f46c11419c5d1841484724c24c438920b909118427867174238238ee288818770960fc398d206d0c2194870c71a41846f09e0c20a4238390d24981c85124a1a4308348920fc2e83089123c268c6358248918430de308510d23a83386f0b618c3581e85d09a8d8228470ba1f82d84309e08a308ca08616c3084908e2588f9190ba124731190963a88b8871b211c770f91fa3cc2191e0c6344238be0ce2e40f82e86711e3084724c81)
x89_h4_4_36)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_38 : ClosedState 88 238 (0x18004000000000000000000, 0x20000000000000007ff8700000000000000000) :=
(br 44
(k 7 17 0xbf0be23e3990711d05316c2886521c096174810c51cc1cc690da096388610a61fc3e82885b17c930870aa1a44887f1ac34c488eb0be1ac348931bc4742887a88709318c5b07510221c4f0ca1a48f04b03908e1f4870ba14c2887f0de0fe12c7502b0be244228c6172184930370861cc368751a483)
x89_h4_4_37)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_39 : ClosedState 88 238 (0x18004000000000000000000, 0x20000000000000007ff8500000000000000000) :=
(br 69
(k 7 18 0x3890e17c318388b60c21ac3a8ba2463789286f0ea244e707e08e47d0304883f1bc368368ba1d44b043a3e11c838571ea1743a8308de3983a86f0ba23c5911d1d61444885b03f1bc690278c60823a8590750ee2885b8488ba164690631961146f20c2d42385106320c3786921411412c92a3e0da1ad0707d0b241c358ba0b23492607248c8185912617e24c2c88f1747f)
x89_h4_4_38)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_40 : ClosedState 88 238 (0x18004000000000000000000, 0x20000000000000007ff8400000000000000000) :=
(br 68
(k 8 17 0x1b43485905f19616410c2d8531d46f0691cc6b88f8428910b6378731ac494358ce0ea43c0844b0e63b81bc2583747c6282e885216104690691446b87520c0de1d48d9060a61b42f9160a6348228690ea358774340be19c39a3e17429816c38a3e3585f8d210a418d724c07119c4885947c2888c8eb1ba3a81583f0a6348298674348702e85910e16c279060ce2586b05d0e2498770860c10ea8f8e617e11c3b8830d610e1145b1241cc3585b32c21c3b8471548103783f174494570a221c4343b8872047f)
x89_h4_4_39)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_41 : ClosedState 88 238 (0x18001000000000000000000, 0x20000000000000007ffcb80000300000000000) :=
(br 65
(k 7 15 0x6c84109a09a1144b02f8da134248278670ee1bc5146c41c7f85108a2344284f0fc1443792509211a2282289317c650770921142345106308a24c651fc18c5e8bb01d1ec2343b08a1262344f05f1b4174468ce3e8174278410f64688187e0de2582f8630da2682684524a08a2f81d194810dd08e0fc368248c61dc3382e8fe0c63e83f8be09217c3e8ca3c80e8378510c62583f0771fc3146b8e90c6328d22360fc1fc6720e1946b)
(k 8 19 0x378470298f60ae37a4a3e41ec750750de3382984985d08e2283187510c1d8fe2161e4e301c8570ea3e91d0961040a65c8178531f42340ec6109a104811ec1f42781d8f61a43683082903e11c8124c17e9190b0630860ac2983b1f4208fe0791ec498ce2f8248630be1761143e8de18e18c498fe0de24c671940be10c468450769083143a91a144208470251bc630960f60f61d84309618c4d11d25218cc903b09611a318f20de12c8d9171a40fa3183e8f610c214410db12c2342f8690c62690205e12c3c83188a1b4650c2032a02144128410f23180c8470a23243c8a60c6234204db10c258fe3b81b4318ea2042f8cb07b1021f42f90724c22e318bd07607a0fc3e87b2046f06a8490ce1ec4b1dc24c6506f0851241ec5f1fc6b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_42 : ClosedState 88 238 (0x18001000000000000000000, 0x20000000000000007ffcb80000100000000000) :=
(br 45
(k 7 15 0x3d08a1b41ec4689e05606e1144f08d096378611dc1046d8750560f41142885d07e2344988313c368611f41828d83a8a61242e8248b70aa1d47b09618c3389a0ee18c468930921a46511b0ba358728650c220c2343087f1020e47709a1d45f)
x89_h4_4_41)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_43 : ClosedState 88 238 (0x18001000000000000000000, 0x20000000000000007ffcb00000100000000000) :=
(br 67
(k 6 10 0x4681e9721346e83f0c109a1da468469071041284708511a3fc268963b81f8cb07546c2046703b0ee258490fe358659070658832043b8520ea204790d212465)
x89_h4_4_42)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_44 : ClosedState 88 238 (0x18001000000000000000000, 0x20000000000000007ffcb00000000000000000) :=
(br 44
(k 7 19 0x790c21a43687d0f63e411a5b8bf1f63f8328b61963185f8f91263383e83ea4a24c6f0d638c0d618c790f61348e8ff11a3b89481d84f0d6308c70ee0d616c630bf11a26818d1709a1dc790eb1f21f44520c1843288107909e1847707920c1946b0228c20ac3706b0ee268920b61ac2348301c8c11f42683d0aa3dc7b01f06e1ac4907e09a16c3c8ce0a21ac2343d8c613c5d05d1b45f07b03f46c1944911a11a4942486119c87)
x89_h4_4_43)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_45 : ClosedState 88 238 (0x18001000000000000000000, 0x20000000000000007ffc900000000000000000) :=
(br 69
(k 7 13 0x2685b0ea14c3dc7284d2343742689604513c158610aa248348490ea3f8268b90550da1347717c0492343697211a494771641343685d20e3583585b0ba17c1dcdb2520a60ba0ec31a360ac1091a0fc24c590930ea234154530420fc2e8fe3e89282088d0d61e42685917441c7288d08a354630d924a354810bb02a0941e8451bc0f42e84d1a483)
x89_h4_4_44)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_46 : ClosedState 88 238 (0x18001000000000000000000, 0x20000000000000007ffc800000000000000000) :=
(br 68
(k 7 16 0x2f8831260be3486f0930de3582f86f0ec3383389324a738358930b90da2fd0b0fc1b43b8830451a43386b06b10a3787b0670d21b435926258498e50761b4650270f62f41bc2e87d22c3b82f88b1a47f0f30f546c3d83f0961943f86d0ce0fe3b8b604d4941dc328754443943b8f60da3390e0574941743e83f1ec20c6f1261541b42e8d61f619c3d92521c59)
x89_h4_4_45)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_47 : ClosedState 88 238 (0x18001000000000000000000, 0x20000000000000007ffc000000000000000000) :=
(br 71
(k 8 23 0x1843282f4bb05632c1048b1b63a83b07509a0f48c86511619c1d42290a1fc630750c619d1f07f0610ca18c750ae2582a84b08e13c0f4570f219c1e4652040a23a83a8fa1341e8610f23d889881192374258d208b324258329023580f4268c61ac1ac850f21a4338348ca4183d44087f08a3e83d07b102268690ca2f87390b17248c1fc1f84d18c3d85c89608a208651740ba17c8b07610c1d44b0d607e1fc7b0c91a48904d23e08e1fc7d07a1543283284b0f62243f8ba08a318328890ba348b62461541e84d22e0fc134e70790ee2046502989e0ec138450ee4490e09a0ae1fc318fa08149c3e8ba1940f432a0e21c59)
x89_h4_4_46)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_48 : ClosedState 88 238 (0x18000400000000000000000, 0x20000000000000007ffd000000000000000000) :=
(br 73
(k 8 20 0x6110214c2b82283b102184208b60821345d0c608e14c2b85d0c20c2378628c607e2d86285122c0ec398611163d82d85d204710db2460441c86105b0e6268be03923c6b85112314c0724783b1ae1440ec278a63d86d8be3e816c7111e0be10c2d84f204308ca03f13c3c8450650e640823c8115423c7187b1722d91223e0ca11c2f9021022ec3d89e18c670711251ae448410730c245c651b40a28d8bd0bb0c2278451071b43183386d09e1ec8120c124908388da1123147185b1e43e4368c20531023887d22c59)
(k 8 20 0x721d47b8bb0710aa194308630be224e504f23e09c319f20be1840744b0a60c2319c61ca2180fc730ce2142a8610f2228338610ca10c2a9030b714c1f83c91f1ed2103c8710ea6d8e50bb09210c298851dc36c2a87b18c5703e8e60ec1384b0c61ec2185e8e90862b83f0db214328fe0e60e6728770a61ec318ba0510f68281e47d2462248b8651fc0fe3d8a60fc0fe3e87a21c2244383d0c62a8b60b908e2582585710c2d86c8b51b63d81f85709a1846304f0b61543083710a0e4652042f42184f1763dc3f84507604d2143287117a1ec631190f6409060960ec0fe1843e8891ec4384b10c7182187f07a2d81e47b24216c5305b0fe184630f520c59))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_49 : ClosedState 88 238 (0x18000400000000000000000, 0x20000000000000005ffd000000000000000000) :=
(br 85
(k 8 19 0x1443685f0450c217c9300da2e08e0ec1c86315c2084d1dc474888b20b618c1342d8630ee1147306124c6505b0ee184164670c6194184939021e41843c88117c1e43b8814648f0408c249c31840a1a3d88b88f082154328fe02384e105272323a85f8cb0bb0ea35c7711e1ec698931250be3f91209e17c318450ba14426822851194208628651843e42487b2042c86584f0f64488f8591021948f1030861849320c1821ec7311e1544986685f0ea3385b0f70ea3083c8891fc23887861194718719063e811c2f83f1c40e4298810ba494830bf1dc2c87d22c09e3b8650ed1f41d88f2221541f49182486d1c41d84d2241cc3386d0b248c2287d20c87)
x89_h4_4_48)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_50 : ClosedState 88 238 (0x18000100000000000000000, 0x20000000000000007ffd400000000000000000) :=
(br 73
(k 8 22 0x2f82705f1a21ac858764a41e44f2140ec4d0aa23e1a4650690f21544511d0e22121e8650f236846c398791be4281f8470be3886f8420be1b4348a62362483684d08a11c24a4a0be1443482d09a3d91618210a1b432a3e236228470be1ac6f07d9861bc9187a8790ce2151b08e0e222c338d624613c8f17406b0da60a360861948f07114c23c5d09219c1543285d23e3d8b62361543582b07e14c248e30ba19c1948f1640ec2785905123e2148b0d711e2286b86b0b22e8868511ae23c6902990a4941f8da3e86082d24a14c3381c8511240f23284d0aa1b47108e1148700e90a10c2483d8851e42285909e0b23382485f1b4830c10870b211d2507e1240fc5d0ce1f219c8f0f620c81)
(k 7 16 0x1ac3f87d04706b1443883f8530d62ea4a0df1ce4584504e1163b84f1d40821443c8ea1542e84d05d09e154398fa3d8288470c903e0f51d212348298690d61548701d07f1142787d8790aa13c871941ec1f81e90e08a194438551a45b0690ba13c671130fe1242fc1f07a42412c2683f06b21c5b08e1948103f0aa2260fa3d96e39c3a8810431ea8581e4b70721547090b21c59))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_51 : ClosedState 88 238 (0x18000100000000000000000, 0x20000000000000005ffd400000000000000000) :=
(br 85
(k 7 14 0x711c212c418e323e1ce1dc3a88e08210c3da4e3448582c8731f43f8135270a21741e8470b50320f48b1231542f43284f08a1dc2c8f20be1e41e8b604512c3b8c107e194850e70fa1942c8431fc8f03898223e194850851741f8218650b24783983f35c0ca4283f20c93)
x89_h4_4_50)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_52 : ClosedState 88 238 (0x18000010000000000000000, 0x20000000000000007ffd500000000000000000) :=
(br 73
(k 8 17 0x388471161cc7c8590fa0d61c486982096194eb03b1823e48504b11e13c3185b0f21ad1b05b0ca1741d84710c0f40581f0f2194718da05d0fa154368c608e2782485d0e20fc3e91616c124478248b6308478ca2f81d8308690ba0f43c91e0ba48c650e21b616c278be10a0f4328610f2358f60450ba49c4291e1ea2c8410ca11c2dc428be3f823c21a4e2e43c85c8ce0fa19c4f06509219c738451842382f86d09e2e8278b90711742586124e3d82685d08a1f43084f16483)
(k 8 18 0x2586709e10c0964284d0c6174611190822e43491616a2fc259250bf03c22c2584e0fc2fc6090e0f81f8870f415c9388e10e08e1648b0850ec358238be3c8118318be3282188b0d63e42081f8be2d81483d08e16a4583b8e316c1d89387517c218651f412c2683708607e12c3184509a2d8329190c63a4610430b61e82687d13c2482e8450ca3387920c24e3e81c83c8ae10c3083d1541544d05b07a1e45d0631943642786b1ca1e4831ec1141d4428793142080e88507a2b83f0791947f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_53 : ClosedState 88 238 (0x18000010000000000000000, 0x20000000000000005ffd500000000000000000) :=
(br 85
(k 6 12 0x9a174328450f217c0f28b9270ee3d83882685f23c2485d07e1b43947b03891e4283890e4581b51b23e49c22c3e8aa1a44284106d19493)
x89_h4_4_52)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_54 : ClosedState 88 238 (0x18002000000000000000000, 0x20000000000000005ffd510000000000000000) :=
(br 54
(k 6 10 0x15645c494830830921a4378be0c23286286514c124208651063588a81b1ba2361c4ab1f40fa20c8685d49c79)
(k 8 18 0x7b0ce1946b04d0ca1ec8f06511e154308b21821743d9060530de22c358aa1341552706905e1ac7305511e3088f8730c2328268ba91811c2684e144208430631aa4a43ec4784e0f21bc510863881d8430a22fc6502d04e1942484314c0fc378690ba4a43940b83d042138450e508a2882489e10c830418c50d23182f08223c6b0be02f1ac948270820c213c830a617c7b0270a20e22f86b06b08e299164287482190a1ec47810d15246069094218512141442186523c2f82a85b09e1347b49c23e478450710521645f17e0e41146b91f1ac7301ed2520a1c443a3e0c617c1d84f1440ec18c5109e4281cd1f22c49c478d23086388f88f18c4284d11609a22c3584f18422c6b8d22e8fa0aa1949380d8450c523c1242187920c358218ca09e3083984722c8506881f47c3485d08711e1a4611f4ab))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_55 : ClosedState 88 238 (0x18000000000000000000000, 0x20000000000000005fff510000000000000000) :=
(br 71
(k 8 17 0x32c1341f0a211c1643890621c0610dc258510923a84d07a0ea2e81e90e059174164750550ea3f88749c790510e217a1342c8390c20b20e47f086318418631160a28a84584613c751272460fc48c7f08a0be184751230c62a8458a62e82a92707547c1d43b8ae0ea2f8f61721d4238610ee3e4871f41cc1743b8870fa3943aa4e3282a84b07a3442e84d07717216c3380904197206c2ea463e8d20a21e42f4278e60a2458808a610c0328d8430be1046b06107a1540f46b05107a3385321c1c4114610f91d611c2f8920c211c5118c08a17c288c64183c83c88b17c288ae0770c69190b0821f45d041a4a12c1d4308c60ce0f48707115c3e8d20ae18c248318d2328114750ba1041c8490491442b8418d23f90a0a60f41b82287949c0829383c8b90f63b83a8ce1947382c87721c7d03c8ee18c20c450270862787c8490861448b214ab)
(k 6 13 0x7184721449c308470fe3b8318450ba1a4288258c224a3f4268491e448c3c84d1d42090624e2c85f02091d1e68f820a4e1c64381f8732140fc229060b221c648d210a2e83b8831d47d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_56 : ClosedState 88 238 (0x18000000000000000000000, 0x20000000000000005ffd510000000000000000) :=
(br 73
x89_h4_4_54
x89_h4_4_55)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_57 : ClosedState 88 238 (0x18000000000000000000000, 0x20000000000000005ffd500000000000000000) :=
(br 64
x89_h4_4_53
x89_h4_4_56)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_58 : ClosedState 88 238 (0x12040000000000000000000, 0x2000000000000000df902cc000000000000000) :=
(br 61
(k 6 14 0x3884120c4a8339150be4884183b194398418950ca1cc750711223c820c770be1bc184388ae1b49b0b609b19c2785f0610f22b8748811dc0ec652340921844d87619c3c92e0732f43f44d0950ca1f8970d216c51)
(k 8 15 0x1f82f8d21340ec368b61c61a4389260ce47c6f2040721fa319220b40fc3784d0dc0e26184712c1742386317c8301844a89217c244d719e4181b83f0de17c8126c1ac388930ca0ce15c9b0de25416419c811221bc5f05f09a418e612a19c1cc2385f244464239021068191106b0732044a8b605b2064a8228470be418379024d82488c8710d64a8d23a81ac4d0b217c2fc418ca02f0be268591061949b04d926388f204985b35c1c4bf071106328ce0fc3045f88e0931c43c88315c31c5f19e07919c238570be3991a07106b0a235c61863254751260ce14c3485f1360ec8108111a1c46d03891a24c730f31e4970e10c20be398650710e640c2c838a3644c9306121e2260ec5f0711cc3486d25c12a4991707619c810fb06e2042a8408be1cc8d1061ba204418650aa3783385b0e617c25c2b86d34c3544686d384254498fb1023086f19e4d84444189b1c420c4d86d1262c8651e477))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_59 : ClosedState 88 238 (0x12040000000000000000000, 0x2000000000000000df902c8000000000000000) :=
(br 62
(k 6 11 0x8e638cf17e17e17d110df24c24c1265f8be0fc5b0df15c17c6f03096a32439865049a3644c5909519e4d8791dc17c3a84d8b61e43384984d8b611c7107e1ec69)
x89_h4_4_58)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_60 : ClosedState 88 238 (0x12040000000000000000000, 0x2000000000000000df902c0000000000000000) :=
(br 63
(k 7 18 0x3a46882b86f16431c710398371362c84d89207226c710a23282485f1a41041a8590ca0ca388da0671b40f8ea05f1363883f12508a1d4338b2136328f208e49c3a85f0d626c910932221d4144498b619c3cc1f8d20ce1a43983f1dc7d10113645c3b90903a0ec1b89306b1041c83589b0ce3690206546c0ea1a83f32c10c488ba07615c1f9d2122248435190ca1dc6e8ce4688d8711e64b83285f0da1c47b)
x89_h4_4_59)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_61 : ClosedState 88 238 (0x12040000000000000000000, 0x2000000000000000df90240000000000000000) :=
(br 67
(k 7 20 0x430761ac288810ce092498338e64a8688950e619d1d0b508e45c8305503a20c1c8471642548c86717e348248671062fc2d8691263288b85e982164254650931241f82c9a24d8268e506a1843581b08e46c668c109b0b61a4650e63d81c8499a61262a8470951bc124e111b19435c2d9363b83382d8671648c9090671e40fc338d23e81d4368e526c8b8208510aa1644886d1ac3d8650fa3f846c3d90623e8e8650f21061643c9361dc8d)
x89_h4_4_60)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_62 : ClosedState 88 238 (0x12040000000000000000000, 0x2000000000000000df90040000000000000000) :=
(br 69
(k 7 14 0xdf1bc3a86d0f63f4244732544741b43382e8f64a86917c1541a8b306917e4a8751e63884b903126254590fb06138444c2c8610ba2f8690492361648703f0a619c388f31cc164498fb234770348df0731c4931f41fa8f91504540c324468ee13483)
x89_h4_4_61)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_63 : ClosedState 88 238 (0x12040000000000000000000, 0x2000000000000000df90000000000000000000) :=
(br 66
(k 7 17 0xce4a85708e06e1546f0908811c44a8e61ec0fc2b86f053254930930ae268208950ae19c6b0708cd41412c2a91a1e42044a8e63b835c4aa323248301f92a1543492e23a24c24c730d2126092348821442b88319411a3b83992a0961bc498ca43819c37a3209611c510ca1e4398f90671e61e44506f24c0e42386320c438fa04b1c449847093194418318771f47f)
x89_h4_4_62)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_64 : ClosedState 88 238 (0x12040000000000000000000, 0x2000000000000000cf90000000000000000000) :=
(br 84
(k 8 19 0x45c4a81a88d2140924a87124c1c424c2f91a0a64085b10a0da3fc2f92a3b824c6b0931dc2f8711023c83585f0ee0be1dc811261c44282183f254730730be3f483024875214398790851dc408399063784548106b01a1b47703592a06c750f20c235c2781d0321dc399064d83283f23211c348670e609e4d8950ae17c0a4388de3d84983b0721021e49b0e22540da3887b073136748ee4b83a85f0670d21d42fa221f2428fa2161446a8391c207e4643287b1bc1cc850652261143a8fa3f83a85f08e08e3ec9b11f09a418bf0c10da17c770fa2348704a92e0ce5f87d10617c134770970be20c3b81d1bc1dc3e90e1fc8b)
x89_h4_4_63)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_65 : ClosedState 88 238 (0x12010000000000000000000, 0x2000000000000000cfe8b08000000000000000) :=
(br 73
(k 7 14 0x8546c699090ee10a3fc6e86f1be338328aa1c40962548516c0c60f49104b16c7d03f06a12c3b83890d1be3384887d1bc194611e41942f8770b22441dc7d1ba0ce388da0ca1c44a86b0ee17c7309110a20c3b90f0ba434a9)
(k 8 18 0x4a89104f07e2443c97e11a20e8d87112a1e45f0468850f21b8428cf13c2d89515c39c2a87d12a2442548519c0dc1e45f11509a1c44a85f0f22783c89515c0be1644aa2a2d83e9231720544a83919c7b04a99e0e21ac328d10790fc34a4a4141e49086b12a2f8234d712a338e60e61222c84287346c0e617c4889e09c18c1d976114858f205d1764844688513c2290b1a205a1742287608a3185919c0dc6388d25419c6b91b0f212ca920c1068883686b2140743084f0da348428531e44442c8630d21e4910672541f44283c8d21ec1d4950852445b03a839092428cb07b0a4a91bc4544286d04a8da08a428368f20d61d4a913c22a184cf1c61644a82e95211a2546d0fa3388787d06a12a2a45f0de2d83584199a1f47685f1cc77))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_66 : ClosedState 88 238 (0x12010000000000000000000, 0x2000000000000000cfe8908000000000000000) :=
(br 69
(k 7 15 0x498348730de4a85311d0b63b83b83b9b20bc1e8931c412a498b209314c2547109317c2547702f474670850ee1647502c97e37c3384a8de0de428c60c218c2c8399192462b85f02f0ee0e42c86109a3386f0d2418838752440c224c1b97e12a1bccf0ae17c2144985f19c24c4a8ee0ce17c631742544343b8612fca9)
x89_h4_4_65)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_67 : ClosedState 88 238 (0x12010000000000000000000, 0x2000000000000000cfe8900000000000000000) :=
(br 63
(k 7 17 0x474114368671ce3586392706a18c7384520c45c4111d11c20c208ea11a0f42285d0da1163a8671641743a86d23238849c5d05b0c64682487308a184590451b43a8ee1f242c6885905918c1cc770da3e83e86d05b1dc850229062222f86b06b1063c8710ee22c1c4932a417c359170e22147b)
x89_h4_4_66)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_68 : ClosedState 88 238 (0x12010000000000000000000, 0x2000000000000000cfe8100000000000000000) :=
(br 71
(k 7 16 0x13c086278650f61bc3b8f20b218c3b89518418c4a82d0d2164388770ca0ca1c86f19c43c6691b1821761dc7906512a1e46116c07539c3b91713c3d8391fc1ec254d90b21bc8b02c9ce116318550ca35c338598fa4888788789e1941dd050f61bc1342a865106488908371f4a9)
x89_h4_4_67)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_69 : ClosedState 88 238 (0x12010000000000000000000, 0x2000000000000000cfe0100000000000000000) :=
(br 75
(k 7 16 0x1c41c4798d71cc348388da1bc444368ea0d61b4378651e41d43692204f0be1348d11624cb901c8e21d4328690552440b44890f1e43791e09e1942e86d02d23c0b4258731e42f83388b0d63a8690de3cc770c711e1e4378f60ee22e0b41e8450aa1d48f1fc1661142786d1ac1bc6506f1dc85)
x89_h4_4_68)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_70 : ClosedState 88 238 (0x12010000000000000000000, 0x2000000000000000cfe0000000000000000000) :=
(br 68
(k 7 16 0x11b1fa45427849212428234650960de23c690be2d8468fd07e33c2f8770de1f4730d711e1ac2344f0771747992e1764044b84a8de1ac8e83783f09e17c3485b0c61ac4307d12a1cc358971541bc6085712a3a85d1b424c1ec378850ee8e8428ea1b417c5d1e623c8b0ef11a418104bb0661ac808808851742144b0b205d10a8d88b20c7f)
x89_h4_4_69)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_71 : ClosedState 88 238 (0x12010000000000000000000, 0x2000000000000000cfc0000000000000000000) :=
(br 77
(k 7 15 0x13c2c85b24424c2c86b1a2254670951a22a80242c89511a338570be1bc3b8e621a1d4358278730de498499151b23b8f21264344a85908f1dc6104897e15c7383887b0fa2344a8ce1bc3b8da22e19e1f4770b21543a8808db0ee368fe1221cc1ec4a8ea24c3b8d707b0ca45c3887723c074590fa0ea3f85f85320ca9)
x89_h4_4_70)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_72 : ClosedState 88 238 (0x12020000000000000000000, 0x2000000000000000dfd0520000000000000000) :=
(br 62
(k 6 12 0x3a8388413341fc8a8c21cc1a47d8410b20fe10c3986b1e4308750690b249a4e2544a43d81a85d1143dc338f224c9109308f2441bc7306f1b481)
(k 8 17 0x4b8870c51261ec33a2e10e25c498ca1b64042885910e05123c328530ba164930690591746749c15449c3384906a3f8790778351fc3c8e51261845d09313419c23c790a61bc268611940de1fcdb1ca0e43084d093194818e60ae49c838f6488034248671dc17c249220a219c328690e217c7b02486149c45c2685725c872540f4398590f608a24c2f8350ce488710910be22e4387b12e3c81e8591fc6d01e86b47c1e4398bd0fe8b8450ef045184358ba07a13c4b8910c2104650f70c21ac8b8da0fe45c3b8c10ca4981d87312e1848b893254114268498ca25c04c6d082254872040dc438510da16a0d21642e87125c1143885f18417c7b0e60ce3fa4e0450ae254e50a219c3187387f0c62a8338691ba3692208a1b44b8229ca408408918814741fc1fd271022446d1e475))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_73 : ClosedState 88 238 (0x12020000000000000000000, 0x2000000000000000dfd0420000000000000000) :=
(br 68
(k 7 18 0x7125c17c868452441242545f16c25c25d1b0aa3282282d89517c6f0ea09217a17c4b8e2398244bf0ae04c1e8970951bc3a8da1b61b4358f20491cc3c86d22a4984b84b8b61cc590490aa0be1d4248e61b4810790711b48704386502e1745f0923f8848730fe3e86984305f2443f8490f21547b)
x89_h4_4_72)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_74 : ClosedState 88 238 (0x12020000000000000000000, 0x2000000000000000dfd0020000000000000000) :=
(br 70
(k 7 16 0x1142f87b1821c49712705f1ec610970e218c5f8da0631b418c7b0c21c4670cd0c219c2785f04d0b619c368ee0fc1b49719e3c8678570be2fc1c49709705e308288630e21e4248ce39813c790aa1ae0bc730b61b48908f0b619c15c2c8671847d05907125c25c5b079154338278fb0f21644a87118415c3386b1123690e0790c21cd111fe12c4b87112a3a84b81a8751ec25c5d0ce41c91)
x89_h4_4_73)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_75 : ClosedState 88 238 (0x12020000000000000000000, 0x2000000000000000dfd0000000000000000000) :=
(br 65
(k 7 18 0x861a4328671ae1fc910e221e39c1a422a4e45c448f211309a224910ba0ba3c8e61961ec4886f1121c43b8da22e2248711706e10c398892041e41e4730fe3a82447f0ce0f2398fa1b20c6488388e63941143886310e45c672340bc32c2e8f21c44381784510e4682187320419c398fa30895)
x89_h4_4_74)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_76 : ClosedState 88 238 (0x12020000000000000000000, 0x2000000000000000cfd0000000000000000000) :=
(br 84
(k 8 21 0x490971a2394868570c217c17c9522e3d81849122e1ac498e60a212e24c6d1ee2447f0c90c224c5985b0da1fc478ee06123c4b8950f60e61fc931c40968d82f9a61ae25c5912225416c4b86d4242a91207112a2285d0be0be2a8ea0721741f86d1270da1d4449960fe43c369263c85f88f0ce0da1ac478ee2543a8fa11212e298370cb0ca25c390d60be8f8489171b41b47506b1dc1dc9320412a1e43486d24c8983905f0ea1264486d1bc24c3d8711121d45e83f1fc3e8238e50fa4090e0750c2224318792fc0c83a8891fc3884484f1264382886d1dc83)
x89_h4_4_75)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_77 : ClosedState 88 238 (0x12008000000000000000000, 0x2000000000000000dff4802000000000000000) :=
(br 72
(k 6 14 0x1a43589a10a438498468f30ba918ca0570c61b46505319213449a5244438c468be11a2c9720ca06b2143908e1541143c8ba24c0d43785d09e0fc6d0cf00a0fc3284d18c8687f03c8a63043a8490ba2f83f86d16489)
(k 8 18 0x608710ce1b41c42a86505d0d61dc3c87148c1168f8cf1cc3543883f0ba3683c8d50da2d5190491fc18214c3c83d0e21746f03f09a2b8498ca1fc5f05d0ca1544984983f1b4690388da092154389fa0aa1c44d21c890470ba14c0fc2e97205d2cd230f51ae3880fcb31de17c17c5d0691c46507f09a3047706d0ba1661dd170498be329124082cc1a82f07608a298d703f0fe308e20349723152316a0842e8611ac2081f87f11c01e11c2082d09321c7107910e1bc6b1340fc1b5190931a43f9120823146b86d0811ae338ca08119c208308510e219c6d1dc8507910e1cc2486910a4142a86d8791ac3143f8e21641122e8350ce2f824871089174650711122042e84086f2142248b0fe1b4771d41cc439010890e61ac9311107a1643a8e21ae2ec1b4770ea428438428ee17c2c86503890a17c6b1823388082f8731c41ac608ce0d6194851748d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_78 : ClosedState 88 238 (0x12008000000000000000000, 0x2000000000000000dff4002000000000000000) :=
(br 71
(k 7 18 0xaa09e42847c429121d4288550ba19430869102102224711140ba378710fe09a408610671d4278288ca1a45f0370aa36c314eb0a20ec8088b87119c790c321649c6a84288119c2043f8c20aa1946f2324883c85724e1c42245110b232488b218a06e6d8c120214417d070ce0e240c4486115c8d)
x89_h4_4_77)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_79 : ClosedState 88 238 (0x12008000000000000000000, 0x2000000000000000dff0002000000000000000) :=
(br 74
(k 7 18 0x4286b0ce1946e8838458d235c770da06722c328de0aa1ba174691c40da458771cc1242e8671d449c328d708a44c8f0750ce1121d46f0da1cc9104522a36c8104786122c1ac388ce1d45f1071ba314268570a208a17c670da438928c31161b45908886b0e24788885919c8d)
x89_h4_4_78)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_80 : ClosedState 88 238 (0x12008000000000000000000, 0x2000000000000000dff0000000000000000000) :=
(br 61
(k 5 8 0x7106b254384208671641c44a8ca1c219c208ee23c076478710ca1b479)
x89_h4_4_79)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_81 : ClosedState 88 238 (0x12008000000000000000000, 0x2000000000000000cff0000000000000000000) :=
(br 84
(k 7 17 0x1c43488b8de4386512a096254750950de1843a9161fa33c4a84f1010ea0ec148de434890890c20d63a8690da2547711a1661cc469220452240dc298ca1a4469130ee4083386d11a3c83c83ca3e234898488863f8255151c63843c8f61022244883c8a20dc8788191f09a1dc3c8691ac1ec358610d28380b80b8d20a49500f202064338952348f)
x89_h4_4_80)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_82 : ClosedState 88 238 (0x13000000000000000000000, 0x2000000000000000cffaa00000000000000000) :=
(br 72
(k 6 15 0x12a1d43ea2a17c1b617c218ea40c9086b1ca39833833a2a0ce2f8f603f15c2384689e17c219060f611c2f88322448c888590ca32c2fc6591208a4a85b1ae18c6f05f0d620c2c8378d52248706b11a47c318319062cc7f)
(k 8 18 0x2e97e1cc0e635c3e8ea0e4134491bc2fc7386b16c1242c82d8d612c378be2220ec3886f0be3d81246f09a0da1f4268e61541cc5b0c61ec8111121a13c2e83909609e1cc2a9020f635c8e8be1bc7703f02a84917c8e90213c16c8f8490ee3790e0430f47281e9020be2e84b0b23f83f4bf09e07a134368de0de2f87d8fe4182d84d07e17413c2985f07d19c2e8e606b0ea338530be204374408920be2e813c790be2d8ee20e31848c8898e0e46785d9fe1747b01a8490ba3b85b0ea4447f01a9822321f42f8ce08a2981b84f0863d9061961fc3584d106428288259064391a06d47422419c750be378428754342143391d0da1bc2e85f1dc1acdd07506f31c2f8f60d63743986f0be1d47d03790a438299210b61cc2247b0be18c3588723432c4386f20c95))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_83 : ClosedState 88 238 (0x13000000000000000000000, 0x2000000000000000cffa800000000000000000) :=
(br 69
(k 7 16 0x3747707908710c3087f1c414c4705311a268268771a218c5901f90a3e80ae4285d0ea3b84d1bc12c378be1ba44c1fc4b0720ee379060e21f42f88320415c20c770771bc2f82d8770fa3f9071ce44818d0d11a3743e92a0f30a621c8388a17c91)
x89_h4_4_82)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_84 : ClosedState 88 238 (0x13000000000000000000000, 0x2000000000000000cffa000000000000000000) :=
(br 71
(k 8 20 0x1943f84d0d61543d82a8651bc0de328bd0aa348338510960749086b19e388328328d21c45d04b0ca308229020960dc2f8690de1ec329051e40723c81c8be0d42289087915445c318611941b8fa08b1e41e4458fa42835c3e8f23b81947d1ae41409a229221ae41c5f2243949387b1922041c83505b12c154470ee1841a44089e0f24285a82d07a15442922438174450430aa2f92a1021022990b0be0a60dc338fa0be1f4328ba0be4188510e0be21c950871848d)
x89_h4_4_83)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_85 : ClosedState 88 238 (0x13000000000000000000000, 0x2000000000000000cff8000000000000000000) :=
(br 73
(k 7 17 0x550be3b88310e1be21c690871b418c228470ba184710690de2547306511e0ce3687108a3d47f0d10da43c2e82b8ee194348f2066428298298d223c3b90205d23c17c6f21a44809e3b8810da17c491820921843184f0be3382798e0ce17c8d8c120c17c3988f1fc1944790a4685984292a1c46288922c0ca418891ea2cc91)
x89_h4_4_84)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_86 : ClosedState 88 238 (0x12004000000000000000000, 0x2000000000000000dff9000000000000000000) :=
(br 69
(k 7 16 0x21223c6c8f51be0671443aa1e05744c2f87e0ee1c43a9ce06709223d230e240c4b07d1641ec1c81bc690921644d0861be084208490b22b8610c50c63a8e60c21b43548508f3641442c86119c830428ee15c3ec2b8830ee2782490717c0f46f03f0be369120be0ba3982f8d21b40e64285d1bc3b83486d10a338738851c4931230c21c42583887e0c23546f9f60e244c838e60be0ce378d20ce1d50b0b24383886110e1ec8d)
(k 8 17 0x491443e8249263f4278d902ece506617c0f87a2d4848d302384f3f43b85fa3a1342e83d85307e4685f1241242f8aa3985d82f8b54841243a85f1cc6103d0fa0be5a84244789217c4942f9769381dc225090f6248750be3985f8b50821142b87708f1942048d1845b02f8770ca1f4154bb4541d42483a8be3981a44198e384154388be1921c4348591f40dc3985f0e22047748420431c308d61cc17c398f60c24191a16620c1243a8e648c4683a8e2438908e51b2478878bb11e17c398490551721cc2f91a498ce09e044124878ee1f42f83b85f0e23382f8de1d410c830510ea1a408c2d8690ee8a85f21c1ec1ec388ce4684386f0753dc6981f0730e22a85b0864248905f09219c931b42fc1841b8490e60761b43e8961947706b0e6278728430d61cc571170a2494670fb102194448de0d220419833a2a3d80e44097a4941e8491fa134368258fa13c3790e09e16c248510860cc3391e20c85))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_87 : ClosedState 88 238 (0x12004000000000000000000, 0x2000000000000000dff8000000000000000000) :=
(br 72
(k 7 14 0x8a08a15c870be0be1ac6306310e154671090723b4318e60850ce8a85f1b41549090922a1cc7d10617e15c2385f0550c63383e91e0ce23c830d51be1a48390e4584785b0c620c3d86c9030b24585f0ea0e63e80682107e14c768960ea408650652146f)
x89_h4_4_86)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_88 : ClosedState 88 238 (0x12001000000000000000000, 0x2000000000000000dffc982000000000000000) :=
(br 55
(k 6 11 0xba1b44290608a328348bf0822f82d8790d61243185f1644643281f97e38c214cb0b60fe8882d9110ba08c751f41f42c8830fe1061f46524c1648b)
(k 8 17 0x2524540fc790848d61949308d0bf22a3585f8ca3984a4228930761b45708e3e8194790d311a194930930ca0e4730731b63e8ce0e61e42d46706b1b43e81c84715c59036a362121843e8ce1242e8468bf0fa1a4369260721f43a83389311c7317c494164329261ac24c5f18c174738638371ce3286b0820450761a8228932140685984506e2e83f1f44743e88e0fa2cc2cc2387d37c1f8ae07616608a3e8be0c23581d88e104328ce07e4940183507d46c068490790ca338b23f82343f98e0fc0ec859260ae1fc4708a09a1442e86113c18e1947f08e0fa1d88d08d13c6704d0e61a42b8670a61947907f11a42c134451764843c8b208e3b4278da0851fc1fc5709e20e14c468ce3182386317e408234b506a0fe2346707d11424c6517c8308f86f8e924c1fc5d0ce3e83f8c71b21a4830831341be938e704d4145f0530ba19c3e8831648b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_89 : ClosedState 88 238 (0x12001000000000000000000, 0x2000000000000000dffc980000000000000000) :=
(br 61
(k 6 10 0xea3c8dd0821346b123252134590370de19c23442a2a0723c9060ce14c2081a90624e1d45717c0be5f8cf0de37c7d)
x89_h4_4_88)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_90 : ClosedState 88 238 (0x12001000000000000000000, 0x2000000000000000dffc900000000000000000) :=
(br 67
(k 6 13 0x849263580883386d11a1ed232521260ea3388d0da3584117c17c3589a1290d63683591a17c2284d0aa2c8428c120e35424c5307f0ea134468ce3281c81f8493bc164470c10ce1443091a19483)
x89_h4_4_89)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_91 : ClosedState 88 238 (0x12001000000000000000000, 0x2000000000000000dffc800000000000000000) :=
(br 68
(k 7 19 0x3f04924a1ac2f46386d0d61641d0590960fc2e8850921c8471bc1bc5f83f0ea1247304717e1f42a9260d624c2387313c0e61f8530d6174248be06f4947e86b21a3189287305d05f1b43906f0733dc7284311c33c6320c11c2b8c71070921746f09e1fa1242e8be45847c2a87d0fc20c3e91b07e9487684d0fa3983e8d51647b04187d46c2fc3e9be0d42485d0850c61a43785d32c0ec7b0bf1947f03d88e08e494848b53f4698550fe13487)
x89_h4_4_90)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_92 : ClosedState 88 238 (0x12001000000000000000000, 0x2000000000000000dffc000000000000000000) :=
(br 71
(k 6 14 0x3ea4620c3f8db0a21944088a0721542c87d0ca3c80e43f8f23d81c87b0d618c64818c60a4611c6f1b64448903b0a208e3e83e8ae0fa39c8b06919c5f0428650ea2382391215487)
x89_h4_4_91)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_93 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffdb8e400000000000000) :=
(br 65
(k 6 11 0x2424540f8430be11c27811438a464642f8ce01f09e10c258e2124208512143dc24853043174428e501910a2e46c84919c731190a619c3992508e17c61)
(k 8 21 0x13c358c11dc29813c7704984113c6b2142fc1047707e2a82584908624c298ca12107113c1ac851dc1dc531b41643888e0471ac610918358da12c2a8511dc4983f16c1c41f85304989e484850aa0dc2c86501f06e1ac6d0860a21042a82152708a3b89316c308ae1011150f42c8da1843c8be10a24c4086d0aa1440fc4b0920c51dc388b6126208125270822b84083f10a238228790ae2982489a17c08a1b47125213435847184124358530932142f8bf1947300e6069a206c1a82109206a2a8ee0930f2154368850361347713c238104368ee2d8428430e61542144f15c1b45f1740550b65d8ee13c4443b8ae17c1dc2f8711cc6305d09617c0e416c35a2e3b83885109214c238388ca17c730ae0450ba144248ee10a328710b217c2792610a1dc398490be268498398e23083084d18c0ba2046b0650d617c930e508a1c838881126144851b467))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_94 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffdb8c400000000000000) :=
(br 61
(k 6 12 0x3908615c086408510921048505f0ae3082f8e60ee4542f85108615c5b0eb0b20ec2b85115417c398399761343182f8b63382c8530e20fc2b8204c717c6783385f17479)
x89_h4_4_93)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_95 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffdb84400000000000000) :=
(br 63
(k 7 15 0x17c5d05f0a41e845041a162145110b0be1c82a85f05f48c408920833141d8e91ba3081543588346c288610be2084288e05b0c220c1b8632141848d89219c24c118810be2e8ca1963cc2b83f0ca24e19c5d16432c1f8c11e41ac3992722e2141cc16d1505e0442f8591947b)
x89_h4_4_94)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_96 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffd384400000000000000) :=
(br 71
(k 7 15 0x2e8490b21141a8650590e22f41182489617c1645e85f15c1c8168370be2047b1e424c1b83917212c3183b8791342f8ce0f20f219c3fa4e204550550be42c8781b0790be1b866927114298b604109648c3ba4e09e2043286e1c22285520a18a2989184b1028c8392141946184b0c30968c8214fb08a24c410aa17c61)
x89_h4_4_95)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_97 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffd384000000000000000) :=
(br 58
(k 7 17 0x630d61542890a0530d6478630be13c7907b0aa17c5b03d8ae11c3185f1b4304428530923982890b0be1042c87120c1b46e87346420c3b9150b60a63989608e17c12c8f1841c44787b0f21cc1c45f0d60b61cc3c8960e2308ce0ce16c104248e63282f82305a104258550470ee19c42a3210a1943d85f1cc7f)
x89_h4_4_96)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_98 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffd380000000000000000) :=
(br 62
(k 7 15 0x8a92111e0dc6109307e1dc478f20e214c1f85d0930dc8a8e603598e10c810e21641ac790c209a1dc8f0ea09a0e430906338908431260864782687519c308b6020a360d4c10c116a33c8f0830b64446707e07209c318590ca2e8fe03b9760bc318ce1cc4782085d16c7b)
x89_h4_4_97)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_99 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffd280000000000000000) :=
(br 68
(k 7 12 0x7290922a22a24c4f0f619e1dc1f85f0d713c126278810be14c22892398278498cb0be23c3d8f20ea14c1f8490be398aa08f11c3c8b60ae13c1c42b85f09e3b83f0a609217c5d1b417c17c8f09217423c7283f092175111061ec7f)
x89_h4_4_98)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_100 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffd200000000000000000) :=
(br 67
(k 7 14 0x864841b84f1e423e11427a360e21142c84d1246103b08a1643c80a89e3380847d18a224248510820822b82888f1845b0650e21ec1243d85148c0e26583f0f63c90b05f09e1c4890390b21c43c8ce368388148514541b433883114308768711e41ec44a16398114368e2076248410a204e0e4790510e2258114368e223c2686b0ca3090a06d4448f8670b60ce2c86b08211c214650fa2247f)
x89_h4_4_99)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_101 : ClosedState 88 238 (0x12000400000000000000000, 0x2000000000000000dffd000000000000000000) :=
(br 69
(k 7 16 0x2c8ee1ccf30124b30723b81a8fa204c10510b21f41c8931c6204670fb0f20e4288611021342c8ba1e60fa3385f14c0f4278590ce474710810b21f42685303f09e3883f8ba05e1341c8ee3d80fc8e8e20961740d8571dc1dc4709a4281247286141c3ec1a8450ba134148210821443090a418418530b2172164418fa09e19c7108508e15c3384f0fe258ea0a216446c1c85148c1b41c84b1c487)
x89_h4_4_100)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_102 : ClosedState 88 238 (0x12000100000000000000000, 0x2000000000000000dffd480000000000000000) :=
(br 73
(k 7 16 0x3e89082d06e1f4790478530d615ce50534843790a0d21f5151231f617c3489e0370d27283b84f4841f46f22a3683487d0be2d83883f08506d37c2683f12449c3e83f17c0fc428de3988b8df09e1ca5e85721a0ba3041f8411bc4745f22c22c0fc6d08f16c084248e64083482fa4245483)
(k 8 16 0x2b82b8ee0ae3c9b612c36c4f07b0fa6483d83b8e20e2258fe1920ec13c3f8e21345d11903223a3490506d0d21fc3b8960ae134288690da398de0ba1543687d17c17c3787d16411c124348c61bc228938370921fc3d06a23e3a8728ba1343546d20c46c6f8491ca08e1c45305f1741f48f8f640849c3e87a09a1741e85f1241b82f89e1fa12c2f81e8fa3c8394458bb0263c9090470e21e832a4207122c1383b0c6114430f70d21ac2289e07612c28892428288b507708a16479071102458aa0bb1be3e8e70ca24e3d47382c8651544b0d217c5b01a97a10c168450aa194124850430ca3e83e8e712c4842786516417d011fc8f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_103 : ClosedState 88 238 (0x12000100000000000000000, 0x2000000000000000dffd400000000000000000) :=
(br 67
(k 5 12 0x3148e83f0e23684f0fa17c2a82485f16c1fa3c83c8b64787f)
x89_h4_4_102)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_104 : ClosedState 88 238 (0x12002000000000000000000, 0x2000000000000000dffd500000000000000000) :=
(br 66
(k 7 19 0x5e4746690e0aa1ac1b8e313c1c4668de20e1bc6708706e12c3988e1341bc7d0e3096418708628650e2719070fa478388d31061f4450870de20c3e8fe0da2fc2186108f0d43c8e30730fa288ae25213c38c6d1022083090d0ba1b43e8d204f38c3483306921c2284383f0d22b87d14c21c838411c619c3486f0308792fc208690ae3e821cbf0ce15c348a61348b)
(k 8 17 0x17a10c2c88a0b42a83481503a3783504797a1642789a0b21bc5d06719414c8b01d02d04520c32a4603c21e2fc8f0a6174328aa09a1944b0d21a61543787f19a4387305922d2706090919a082144388aa10c1e8fe24247c0dc2184d49c198f207148c1652707e398298b50ba0fc388608530e2438350d2194610711ea1743486516c1843180f83d08718431a364181fc939be46c8f05fa363cc388df0ae41c1e4d10710ba1846922c7d048c9383513c1ac32a1222a2182e88f0d2908f203549c114348771543286f88f1748f8ce16a334268450ba11e3282a8651f46106e9fe0bc208d10163ac2f8270863989384d05f0e22581e88f184398298711740aa6f8ca0b21c42f88f0ca348608731f45b07706a0ce3280f8ba114194478771847f034a3619c1c4599be459021070d214c3881643c8610b68fa3637c7d03f88746c888670e21cc1245d2046d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_105 : ClosedState 88 238 (0x12000800000000000000000, 0x2000000000000000dfff500000000000000000) :=
(br 66
(k 7 19 0x862e8390de12c348f21ea1dc45c388412cc6683f47445c2a84b41c1d822c710c2082348c535439c1f8a216a22c2e42e8811143c8ce0ee3841e8450f210c2883f15c0f21183709a104184248431d60c215c2e89e0dc4b01c8f2114690a241821927226204348228812d41483d1921ce288fe0bd1da4583b1f21fc3184188a0721443c8ee3e813c2b85b43c1c52909a3d41f84b1ce0ee0ec228fa4381fd1f0791dc3183f89e23a1c42086720465)
(k 8 17 0xa209e3385903788a4587f02d88a0b41e84d0e21541547503a89e2f47f11710e134458f617a15c3b86885909a14c830a21bc1bc6749c7912706e37c0d42285d19c2481f9160770869383b8ce2a89183ca1e082438b619e16c13c7707e3f90209387132d1109a0fc40c388b624e144388728f221c771b2308308118f50b61dc308f207e1343351f2046502d0f60c237c811a422c1b86102f8774843088b19c10e2f86116c0ce334bd0de0d4228778aa24e184650723c8484bd1d20e4144651fc7d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_106 : ClosedState 88 238 (0x12000000000000000000000, 0x2000000000000000dfff500000000000000000) :=
(br 71
x89_h4_4_105
(k 8 19 0x770491923884104920c134690511062c88b8830ea1643b8530530da0e23d8368be20d271e41041483503085b1dc3781991d19c1446d09e3881c46f06e1dc3385102f08a2781a84115c1c83c8c20ba48c258258de3190603907e1cc770510822b82887319c53028a263ec2086111c334338878da2690a0e92143c86907f0d22143c86d1c41de3fc770d21c45306d0aa2f85921c31c5f83f0fd1e60510f2928663241dc17a3a0c61443c85d1fc3f4748ea8f812c1f857494868f303f20c8a91d06111c1c4672143cc8a8450350fe1741f8530e23c85f16c09615c2985f0aa19d1f0571921b4338712140be8789a1de3b45b0ea43849c8a87547c0fc8510e348fa1191828f83f05f23e39c2c87116c118438438be2687e86d0fa348268750fe7a83e8790be1647b01984f23a1047121481))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_107 : ClosedState 88 238 (0x12000000000000000000000, 0x2000000000000000dffd500000000000000000) :=
(br 73
x89_h4_4_104
x89_h4_4_106)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_108 : ClosedState 88 238 (0x11020000000000000000000, 0x2000000000000000efc29b0000000000000000) :=
(br 61
(k 6 15 0x1d417c950330320dc4b8c934445c3a89944c5e84a8d50ae1946b06f20632c2786917a948248750b22541d83a8be1ad0b07309e19c4b83918c0be8883f0f747417c6f0d225c710471a207a948370e218c378fa0d232c79)
(k 8 19 0x590c21221d8690ae3783489909916c338630de3e806c2b8950c6488378fa3981bc7d1b408e0dd1d08b12a2b808cbf19c2f8948490ca33c0c8990be2443e90d0da378ea12a6f81f4328d225432c6f8670be0fc75095264254348990b62445702f8761242b8991bc1f4631dc08a12a2f9160de4348a8fa09a18c7707d1cc711051fa05b0de1cc99116888f20920c41988884522c1b41943ea222f433832851066388d20fa0cc22c9107d12a1e46f06b0da34932226264358b605b2647705b08b0fa3788d8671a4184459321dd1f0290e2344228ea3f86c81bc4a8ea154308690e24587f0691e40fc2485d0e61fc9106f071434898348750721ac630e63b8244771161943487f47c97))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_109 : ClosedState 88 238 (0x11020000000000000000000, 0x2000000000000000efc28b0000000000000000) :=
(br 68
(k 6 11 0xbe19c0fc258470be3a83321a1161941945f0df0ca3a87302908e244491bc3cc0ce2543709a388ae08e15c1b85504a8b54742386f19c3c83a8e23d88184b12a0e463)
x89_h4_4_108)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_110 : ClosedState 88 238 (0x11020000000000000000000, 0x2000000000000000efc2890000000000000000) :=
(br 65
(k 6 9 0x3f0961fe12c991191a43fc3485f15c46c248751321c46f0392423f43b90f0da318648890de112388f61c61ec7d)
x89_h4_4_109)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_111 : ClosedState 88 238 (0x11020000000000000000000, 0x2000000000000000efc2810000000000000000) :=
(br 67
(k 7 13 0x2c8951d44c8338da1f40c23782907525c48c8306f1062597a24617c2242907525c418c906f1062583688909226a3e09a09a4189507e0e4570892462262642d09217c19c4c84920c1145712a2d8690950da1f44c8148c10b6264bd06f09222c2d89947c77)
x89_h4_4_110)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_112 : ClosedState 88 238 (0x11020000000000000000000, 0x2000000000000000efc2800000000000000000) :=
(br 64
(k 7 18 0x2282285b0d65f88b06d1bc1143a9be1161c4378bd0d21141d51507522a1147325c1bc25cd505a13c25c470971d4cf06f12225c1143f04516c314368970ca348fe1ee25c258488ae1bc3584b8ea2f847c5f18c1346691d06611c364188170923788b87e4243041f84916c3490e1d218c379190d90d2439060e20cc148632320ca2f8ee0531943782e86d0ea658f21aa17c8a87f07925c32c888ae12e324418651dc7b)
x89_h4_4_111)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_113 : ClosedState 88 238 (0x11020000000000000000000, 0x2000000000000000efc0800000000000000000) :=
(br 73
(k 7 16 0x410ee1ac418870dd21a066378550ba0ba3f9320aa194124328fe254418871a43443084a8d23d845c4a8fe036438da0761b41944383b43c7910d2120ba378690b620c2543b8f6388388848de11c3381b8470ce2f86508715c8904a9ae1ae254368fe398264770ce4543f9220651dc2782490e0822447f08317c81)
x89_h4_4_112)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_114 : ClosedState 88 238 (0x11020000000000000000000, 0x2000000000000000efc0000000000000000000) :=
(br 71
(k 8 21 0x1264342c8f20fe2f8570ce03d0b6408970f2358610cd082061204448aa25c6509324e41c408971c40f2498a212611c2e8498f21543288b86507a0c22a9020c2174448e237844923027902298510720be24c6b18c22216c790c60aa3983c8ce1263582d8e20820ca1342e8a63793208b0c624d170ca25c690838691123283789749c8b84c893154444348cb1747b0550d217619d171e61e44c8cf1dc0ae33c810ba1a4064288971bc114631120be3dc4484307a3d92204f20422c690c61bc3d8299323e81e43b87149c8781483d47c134388891543e8238510f20f47b07d16487)
x89_h4_4_113)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_115 : ClosedState 88 238 (0x11020000000000000000000, 0x2000000000000000ef80000000000000000000) :=
(br 78
(k 8 21 0x358930690d62d85f20416c4589711e24c710e518c338728931bc3283892a1163446e895126126378e60950d64985b12e22c25c2da3e0ca3188105512a378ee1021023b8d112e3c84a8931b40ce15c1f85f254464810bf12a4583c8811bc4343186f1d2204771d42f49185f03f092378690491dc14c951260d24786721c14c3a8710ce23c1d46f10e3e84990123e0e21746f1021ac1d4338da12619c871fc3942886f0971944a84a83d20e6481fc2f8121ac318ea19c7b07d0d11d43187b0de21c4987723e1fc83)
x89_h4_4_114)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_116 : ClosedState 88 238 (0x10030000000000000000000, 0x2000000000000000ff8002ff00000000000000) :=
(br 54
(k 7 18 0xc222c2590e0ff12a4386c86e3581842685512a2348713c22c5310d23a0ba254468d62b812a44861116438b602f2244685708d13c631190d636422c1e89a1122a84383d1a42d84692a2f8308950aa04c6f05f0d63743784d2440961bd1b1ee39421c550230b6488ca112134328e70bd116254870951762b82a8951bc488ce0be15c3786704d1123fc3190e2449305f08e16c3785505b234438359220954448b09319c59)
(k 8 16 0x16a2fc4791611e2d85e84789e4389109510e0922062a85d09a364348130b24584582f08723c468458b22d8258591163082e9223586d89505a976394484278d24587281a8498aa2546911a12c22c23c5507a2345916c22c5c85312611a319220871262483488b23c1d83492211e24c571846f0550470a22683d11f1744786885e8d21ba4749504d0a2468458b21160ae1249502a3090e0ba1142684492a18422c5905d12a15c8d1ac488154298561341849303b2544682e8932446f19c1a42782346f1842d82548702b126378ce24465))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_117 : ClosedState 88 238 (0x10030000000000000000000, 0x2000000000000000ff8002fe00000000000000) :=
(br 56
(k 6 12 0x1bc1bc5f0f40c86591113c068250468d618c2f89309522c298da02f0860fc2688922c1346d1262a83186b10e1547282a8950de0ec8b12623c6108b0be1941a42a91e1342b8611262d8168030220c21d8570ca23c67)
x89_h4_4_116)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_118 : ClosedState 88 238 (0x10030000000000000000000, 0x2000000000000000ff8002fc00000000000000) :=
(br 57
(k 8 18 0xf506605e0f42e86718c0724788d112116224674942ec728650aa2346f0650ba4886e86917a1745705d0a21122a82a8911949311512615c95046a463fc3285d1262546b08f0670ca2542544f22435893089154234571c41221bd251fa3682ec4983d0ca0fc8f0e51bc7989503d11a1b4329222d81e9030412443788f0950de23c9306609319c478d630822d2108b1ac488448ae24c154630c21ce1bc4992a2f84784499e11623cfd05312a15c358ba1b459)
x89_h4_4_117)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_119 : ClosedState 88 238 (0x10030000000000000000000, 0x2000000000000000ff8002f800000000000000) :=
(br 58
(k 7 13 0x15c1785f88e1bc116378951fa17c7311d0e62244686f0be2d8458b50e60dc40c530e30e6938c211a48c3884b0ba1bc7a8aa12a374254319b233812a2d83d40c4684aa2212a658469b21161bccd037a4a17c731b409a3748b0331141d82a8da0ce8c84b06718c9102a86922c8190d04514c318818d60e6184590453448f)
x89_h4_4_118)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_120 : ClosedState 88 238 (0x10030000000000000000000, 0x2000000000000000ff8002f000000000000000) :=
(br 59
(k 7 16 0x2b8ba1343882b86b0ca3949103504d1ac3285d1e635c6106b06b2445b0610c1122358ce122234328711b42f44682d0ca1c4368348570c22e8e61221cc3385b0731b423c3686b184590df11e1bc17c328690d61bc910b50ca1bc2e8c216c338618690b2368ea0e209a23c6104d1443985d0de1941bc328da4981786d0e603c2783f0510661943985b17c1d46f2541ae164610da16c87)
x89_h4_4_119)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_121 : ClosedState 88 238 (0x10030000000000000000000, 0x2000000000000000ff8002e000000000000000) :=
(br 60
(k 7 16 0x1ad1b0da3c4718730630ce13cdb0730c68882a8f503f32c1cc478d209a888de0ce14c398631940ce1bc1fa42434358e22420ea18c368ca1841b4710d62f83d4d109618c328358e22d83690d0d60c61942e8c23b8494cd06943434431a3a20e0d41e8318aa378328670de1346d24c24c2346a9a211a24c6d06943487)
x89_h4_4_120)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_122 : ClosedState 88 238 (0x10030000000000000000000, 0x2000000000000000ff8000e000000000000000) :=
(br 65
(k 7 16 0x1b8590c60de1a4318ae11c33c5f06f1c43b83885f0c6278144318920b40de9087612a2b8c10ca05e18d1b1842548a82788b17c3b88d869494388e608617c2887305118222d1708d40c3043b89a09222c2e84315c3085c88d2246703d08a1d46690d06709e8e83188b17c7901f96e17e39c1e8ce23e2f4468ae13c176124951a21e4870e50c222c5f11f0be3b8b60c118446c5b0f23fc9304d06e1e44942b8dd16c318318690de35c3283748491)
x89_h4_4_121)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_123 : ClosedState 88 238 (0x10030000000000000000000, 0x2000000000000000ff8000a000000000000000) :=
(br 62
(k 7 15 0x194378750d60de318770770d20ee328710931bc24c6b03b0ca318f217a11c0dc570911bc46c3c85518c3b8e60488ca9286f1ba1c46712522a1cc3786710f1dc6d08f04f244398688f21b43383a8e20da1cc488de2523b8b60da1cc1cc3a8ce4a81b8930470ee43c4a8da12a2d8468ce4388d8671fe43483)
x89_h4_4_122)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_124 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ffdc0bc000000000000000) :=
(br 58
(k 6 12 0x2182f8570863b82f82b0862a8632442cc4883b0c6144790d10ae244728e605f05610c910e62343c8511840ca5e8630863444681d86315c3c83c8d63385b9270860c62b83703c9220921448d19c1342a8691dc6d)
(k 8 20 0x1e86349c468b20ee0dc49c5f0d62688a81f06e13c511270431341a8d20820fc128d702b0be2248f06908613c3789620624c8d154910630721ac2444682d06a11a11c5f164164358921040930d64889a1a218c8d1444a43d05e86f4a46886315423e15489126348ce0531ca2685911b07e14c510aa24a126488d23980d619d2922618c3788f24424c468771122a819c911a4398ba0e619c468ca06b0863dc4982913417c478aa0661bc5d07a0de2443391a3083948681d11a9485a88a8672343141f88f1541e82485f0b4234510891740fc338ca2c82c83d0ba1943106f0ce1d844891061122224378ba0d41e85511a2788685d11a0e68e84307e13c338c63c817849072104308630b20350aa9489287707a2686324405607c468de11a238431110d22344f0bf19c791b41ac498e50689123941f8e61540de4692318413c3c8571b471))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_125 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ffd80bc000000000000000) :=
(br 74
(k 6 10 0x5f22a488218c11221bc6d06d03f09a1a43b9222783780ad272361bcb50fd086488d10c63382785f0ce05f46c6f0ed0a61bc9106937c73)
x89_h4_4_124)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_126 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ffd80b4000000000000000) :=
(br 63
(k 6 14 0x1122f81d1643481644992a1a48b8a21842448b8611122a8349131a223c23c8917419c1bc951940f42e85512a184710331b41bc1a41d859194369171e40745e8175271641d8d10da25475)
x89_h4_4_125)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_127 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ffd8034000000000000000) :=
(br 67
(k 6 14 0x8903d0aa0821ac388512543a8fe23408d224490a2104268448aa1642244a88d1942546919c0d2888cb1e41e43f8691841d42342b03109a154790951a46d)
x89_h4_4_126)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_128 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ffd0034000000000000000) :=
(br 75
(k 6 18 0x3d42347091504a0b41e8b208d0ac3f8aa134454478e10c62345d0c2194454339231c2194691110ee134348951b43881b44a8d90e632431a4a3a83a88f8690ea1343b85614c110d91ea0c617436a461a479)
x89_h4_4_127)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_129 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ff90034000000000000000) :=
(br 78
(k 8 25 0x7322a36c3183192707a11c489130390a6328318c21222891e0610e22dc8d13c1cc1d4510c20863287115c3242a861122378688e517c4042a8da06523c1f8470711222b85b8be1ea1942b8a21bc6b0bd1260ec2184f21a18c368d2061122468f50130c62881d86d194378ce0d209c234188ae06923c651ea0bc378ba12246c3486f0671940ec368931843885c8690de918ee0b30764781486b0d22786788e0fc0d2808c91220ec2446d1bc1ac5f0d10c6338298691cc0fc7a8651d4790470931a410c4887344c1a4389ea0a6328328a203e0ac398671bc9506886d12a918918d21c419c3886946c3b83488d1941e47e81118c1e46124e4b8138938ca0da1d4388510ca2b86f22e33c0ec2892e3f83084b8671a42884a86d12e19c5ea461ca49c348f224e1b4698cf1fc87)
x89_h4_4_128)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_130 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ff90014000000000000000) :=
(br 65
(k 7 12 0xea4384d0c61c442c698c90c64887e8d10c61e2454870870c6368ce0da1643888187111224d2313c35c1f85f09e18c3a86c8932fc678f20c6234328690ea1c4608278f23088686702b09a488110f21d43892e0be0e22442f88747c918d102923e46c610de0561c43087925c9d)
x89_h4_4_129)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_131 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ff90004000000000000000) :=
(br 64
(k 7 15 0x49817cfd22a0c623c4f08648844d2508d15c2f91d0de0be24c611cc1842c84f0f721e2686c88d04f0e6498aa0f42445d0ca3c82dc6789e09e1cc9488e11a2b8488de3683081f0da22e1bd231fc2dc2c86306609a1b4468f20ae0ac1784d03905e3c82b86d185250224b81e41b86d0c247c1592e22e18c2786d0f2919060470de7e8550921fc890730a61ac4986d0290d232437a4a07922e6d8934a49d)
x89_h4_4_130)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_132 : ClosedState 88 238 (0x10020002000000000000000, 0x2000000000000000ff90000000000000000000) :=
(br 62
(k 7 14 0x18c1989e0dc699221ee1264545aa36244610870e23046688112a252488da12213c4a86d206218488590c634421c9509112a3582686310e368ce08624c8b8158931641b44a84884d12a2c85110218c388ae11e0bc4883f0ce3084689112a3a81483f10210c2a8672247301d86323c0542687315c3383f09e1263782786f0ca10c7710e20c9d)
x89_h4_4_131)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_133 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ffd43ba000000000000000) :=
(br 45
(k 7 12 0x730c60b23688d8d20e61b47106519e0b4610570c61443c8690eb0e63787149c12c434218e20964943185d1442081f8550ce2c82788f0c63089286f1cc8d05b85d49c8d88d1820860b4328c211a3986d0de49811e2287921a174630bd0c61749309316411e1452501a0d42e86712c15c338631b491)
(k 8 16 0xb21942b88f0ee1c408f164770751263280fc7711e2789084f1bc3592201b06b11e3b9221a20a51b06612615c3a8b211a24c711cc17a1ac9102d1c41bc468b20750ee11d1f1a4670488d61cc2988e8de0ce2b8378670a62c87102d0ee0ce8f8d23682fc910710a619c19c592341681ac49a4e45c8d848a261146f07e0de0ec328961271bc238530931cc1bc1d8ee24a2448f1441bc691e40da4982382d1e41bc7706d01a19d1f03f07919c909221e21222187909e19c8d18c0e63b85707e07e3888d8ce2440764986b0ee1cc4886749419c2586b12632847d250ea12c468630ce2c82786704f0ce468771e40b25991705923486833922478c20d624c126468f20de484778630ea15c3588f24415c4305711e0523984988d1e40d4469222a80ec399262f424c570ee1ac6106112215c3585919c19c4551f1a45d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_134 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ffd03ba000000000000000) :=
(br 74
(k 5 10 0x630d61822d8218aa08633c948c20ea244928ce0ee0dc2386706915c488630671bc6d0750de24c73)
x89_h4_4_133)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_135 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ffd03aa000000000000000) :=
(br 64
(k 6 11 0x3721e17403e10d0f06e4784f1ee4884982b2363046107ba4a48406c2c8a6126388e611713c2fc0f83d15c4842285b0a6328470471bc6d)
x89_h4_4_134)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_136 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ffd032a000000000000000) :=
(br 67
(k 6 11 0x8f01783d08f2d42ca3611e0b4711843045b0931de114868591a23c82c8610950c23487919c0d21651b03541c05d110592123881a51b19c0d4388671e46d)
x89_h4_4_135)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_137 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ffd012a000000000000000) :=
(br 69
(k 7 14 0xec0d62552521a1a44f04a8bf4a43f07105b2421d85305a0a61641f84f0e2888d521c21c788e31aa23833c910c210e3485915c0ae1cc271aa0e615c34a5211a2282d19c33c21c3aa0e0ae1a42c83f4443cc5d8910b212d1b10d2520b81382d0f22e83a8610d2338ee12218c2445d06115c1d45b8a21a48f1090d20541484705611481)
x89_h4_4_136)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_138 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ff9012a000000000000000) :=
(br 78
(k 8 17 0x1223ec288950e20da196114650571c43580b83f11e3b9261260d614c7907a10c3388991608611c6d1a41b42387712202b47447867364498de0cb1aa41c8883f0a619c9103b84b12a45867086348159110a62542586f1640a4711d444c7184505a06a14c3889312a2883c83d0da10c690ea22c6302d08f1c63183387115c11c2b86707e23c6908f1440ce8a8fb05618c7518422608a28a4a054168458388531643186d1a4474750931bc5b01707e19c478410a20560fc1a86711e308590671e4870cf0de1261cc1588e12c484378ee04f0ac1a83f0a611c610378560fc3885316c81)
x89_h4_4_137)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_139 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ff9010a000000000000000) :=
(br 65
(k 7 14 0xf20ace30a23fc19c3c8ca1fe10c378511cc86832830a4249c398da21a4682782d0760bc1848707e19c10c650de0e239a360611c64586d0e60da18439a424080fcbf08e33c01a8383f15c354408de19c8692210e1d435c3386f4849d)
x89_h4_4_138)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_140 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ff90102000000000000000) :=
(br 63
(k 6 10 0xe22741e48989133417e23c8b1a44544588f0b224c348ba0ce2746f06711923e23c710730a223c5d1d42223880ec8b46c42c3c8ce27487)
x89_h4_4_139)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_141 : ClosedState 88 238 (0x10020004000000000000000, 0x2000000000000000ff90002000000000000000) :=
(br 68
(k 8 17 0x3182b85908e12c2ec478de13c3192207a1ac1f83786346c298e60ed0de5e8d104d4842c8ce06f0c614c910d20d22180b8531141683786711c6d03911a19c444498de1964383f05a1a62344510912c21c24c6f07e14c5106589e0dc2187308d19c1f8c63c82b88f0de13c23c878631e409c3189109e1646717415c158530de21c1d4469960a40b8ef07612623c4d16c3f811c6d02b07e398d320422e14c8387323c2043f0bd1022381a42e86b4944f19e24e45c570fe19c8b)
x89_h4_4_140)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_142 : ClosedState 88 238 (0x10020008000000000000000, 0x2000000000000000ffd00a6000000000000000) :=
(br 68
(k 6 13 0x3d0ca1b42a8124458950ac3c86d1bc11c4b82b0be408378409b61b41a43b11412a3844785548c4b06f1440862547109211e338ae12a12c1f85704919417c690791161246f0248de15c8092e0ae3d49088f2045d)
(k 8 19 0x17c1446722218409217c610821643380e8330b22892a1ba08a2c82488f15469012c1f857184208248b24a91704f2521a4450248ee254308458a6092398478be2a90204585f2551f03a0730b61a5232421ac2784a9170b611c771164081645f092204348910a24984883f25215c22c950a225c61174124288610491162e8248aa0924b80fc3385d22c950952046f0658c102e0d41f85303512214c5f20419c2492a1441246f06f1221a44642290219c5d19424c3784b0ae12a36c2787708a0be2e86511625c811c41441d8550de3bc45c0984b2046d02b922254258488de17212c37c379021c46886f8712551f0cb12223c38a1a3ec1c44a84085f0e2254fd0654451903291e14c888671232163ec898e2938ea08f3140fc3388f464244368218b308a1b50f0924981748b21e0be3286d2040ec4081d9161246f1231ce32c20437a3a144368671d479))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_143 : ClosedState 88 238 (0x10020008000000000000000, 0x2000000000000000ffd0026000000000000000) :=
(br 67
(k 7 12 0xcb1261262a80f8571849182285716419c1845f066124650379172542285500e92a0f42a85718414c0b83f0e2329020d50a62f8490490e27e82551f1ae0e4348ce44845c8d817096408388cb224254490ce36825c6d0691540e212429a4619c368891947906f83f444104288e2102254948a619c75)
x89_h4_4_142)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_144 : ClosedState 88 238 (0x10020008000000000000000, 0x2000000000000000ff90026000000000000000) :=
(br 78
(k 7 15 0x1aa23c36a36236164368a60511228f84519c144710491ea1164a422a1a0fc23c5723e194690951ae3d42888f02492a45c2b83f11e4986905f2024646517407e6585d11f0ca15c8f0e23d4339191d40928d85987519c1743a8e2378868930771c41ac368d747c810690ca36c2883b0da041174298590921c4570ea2361c46f25c0ca1b43492324e888144950268d8e904319c87)
x89_h4_4_143)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_145 : ClosedState 88 238 (0x10020008000000000000000, 0x2000000000000000ff90006000000000000000) :=
(br 65
(k 6 14 0x1a8490ba19c22a25c5d06f1842484986f19424c248b24a824813d230922e81f8ce1442b9120c512e1944aa421146d06f1c424c7905322e22c4981148b092144388de4e81f82e8490de8884589d1c475)
x89_h4_4_144)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_146 : ClosedState 88 238 (0x10020100000000000000000, 0x2000000000000000ff9122f000700000000000) :=
(br 51
(k 7 16 0x8d0c613c26a420261482352117a6285708d0ea3442b92109a2182f43102613c6b04307a12415c2188d0ac8a8da0620a2278bd0491bc3686b87311e1bc8d24c2f42a8930930aa1d44d0da0de24c8d11c0f40ec2b22a056124bb07509218c348e611a4992a04f4a4138db22a47c0983b04f0de4a88e92122a25c6d1940750ec0997a09c2f4908d11b42885e92613c6d8738f51264a88f88f1a45f)
(k 8 19 0x358d108a15c4785f0ca18c3a81443a97a0c41f8228408630de5e83f0290de1889220621811c5f06f15c328711341242b8711a61e8690aa4b823c4ba4a0be194609090aa06c1991a182318848ae1440cc5e8d10ae2546f09712a3a811c8f895124389a607508a134238be1ac2b8630cd14c47c888cb1242a9020db1a24784a90705e248478654441f84a8e202641435a4a498e605345c4691b03a85625c2987331434c3986f0ae25c950931070662343490e15c4312507502610c5d8c107a248550a6238da06b05311e3485f1111bc3892e06324c18c450a211a2b86912a1263786b89520473021c9309a1a4950530d2218471b44f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_147 : ClosedState 88 238 (0x10020100000000000000000, 0x2000000000000000ff9022f000700000000000) :=
(br 72
(k 6 13 0x12a348930a23982986515c11e3485713c09e254690ae24c248be08f46c3a8c609615c698c109246c278631bc46c4786a8c611e1bc491ac18c3486f06f0ae18c951261ac6706b0570d42982b8930c61bc328ce4846d)
x89_h4_4_146)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_148 : ClosedState 88 238 (0x10020100000000000000000, 0x2000000000000000ff9022f000300000000000) :=
(br 46
(k 7 15 0x7a10218c358921a41a4430aa0972f4138651b62cc9089308a18c10c692440ae2545f1ce08c358930c61221d44a8971bc6d04b8da2443788d13c24c23521091254254318ea3440de8491d12e24c468da04e1b46b0c51a467)
x89_h4_4_147)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_149 : ClosedState 88 238 (0x10020100000000000000000, 0x2000000000000000ff9022f000100000000000) :=
(br 45
(k 7 17 0x2485d4246091b1bc12a938be07e14c2e88e1f611c8689e07134c6085d15c24c358bf19c04d0de8f8ce154970670ea1262a8c60ce3281a84923625c1f8531821d23390e18246c134468650aa3981e8870d63391e12648c8d87509319c91)
x89_h4_4_148)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_150 : ClosedState 88 238 (0x10020100000000000000000, 0x2000000000000000ff9022e000100000000000) :=
(br 60
(k 7 16 0x761b41941b8470cc24c168330764683684688e0ec6f03911a2786d87e05a0dc1f8268550b64686f05b11c4512903f2343789607606b2343785b114278a21a20b61bc1d1110be16c6d0930b6228ba0492340745d0aa1941cc45038a523b46d0d633c630469a243418c450d60de3685f2220ce2d8cb1d41b42fc6f88f24c6590e1aa08c1f832a064a497)
x89_h4_4_149)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_151 : ClosedState 88 238 (0x10020100000000000000000, 0x2000000000000000ff9020e000100000000000) :=
(br 65
(k 7 12 0x4308e5d8d30d32363042b8b607134c0fc3498202a1242d88d46c0f43699a398608cd0920bb46c5c8da17246d0f07a24a2347319c19e1bc6d0e612610e9392119c4f0e10ba1443a86308e33c7905d0c60c6338398370f22061e5210fc1143887908c25415c3aa4e1882b88106718c888871343045b0650ba1d44a8338da3492e06d1bc45c338d211c258511c215c2e8174970de33c2486718c91)
x89_h4_4_150)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_152 : ClosedState 88 238 (0x10020100000000000000000, 0x2000000000000000ff9020e000000000000000) :=
(br 44
(k 8 18 0x5f0c61e21241b8de11e359221d41a44a8498be12c358570a63682b85f08e23c114378630ae1d4490a639824d1b08605e368730aa2781246f0a20be4988f0c61d45b11109108a378228150da0b49307e12c24c1e83788a2884992924223c5d0b50ba0942a83f0be318f216e23c0ca928de1c62e84888f15c1e46305b0de498478bf12424c478be33834c378f20da1bc670b64688d8430ce0791d42886311a1881d8460f21f84aa4206f4a43186d0e62685b06d17a11e2f8751a4970378551e434c670b617a2347e84d0b61a49721c304698488b519c2ec7909e16c1442b8751cc2fc9720c08d1241e85525c12a248531cc81)
x89_h4_4_151)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_153 : ClosedState 88 238 (0x10020010000000000000000, 0x2000000000000000ffd2baf000100000000000) :=
(br 58
(k 6 13 0x4742b81e82b05b14c1f8318920660f423863174219221094841b8d325c09218c3b82b07e488970962a82b89282b07e1242585d2444b8631841bc6e8e90c60fc25c25ce54942a8e60be0cc2392523a1bc124488d325c6d)
(k 8 18 0x11c4881108a1041e8b604525c1924b8914846f09708624a14c5b01f85316c4f1941948b84506516c5d06517a11c798948650ae488104ef09e2d8be04307e174248608570ba488be31845c6a9223588e84b0c108e358228de08d3ac5f0c619618c5718423423865090a4a3146f08e8470de2f8c60562442985d16c4943291711f1222b84f1ac14c3185f0310d22e81a45f063174e51a604d15c37a124b8da0631341242504d0c617c37a4609145c178361663641b90305e2422d8630e417c4306322e2b88f85b0721348b84f1b240c6b0928972e4268290c6308e605f25c35817c4b8da154b31b618c2344a89e12a2cc4b84d09e18c731c40d4928718350be2a82f89106a1740d4388860c42a92e07125c3589116c4843189204907e4885711708e3145b0d6278628291ae47c1146b06e18c7306318477))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_154 : ClosedState 88 238 (0x10020010000000000000000, 0x2000000000000000ffd2bae000100000000000) :=
(br 60
(k 6 12 0xef24211a86894846a4645c3a8471bc076368750911744842184f1942388d18c344148328c612c5b0329b21a46b03aa4a174268d118a398808d524a22e2288b86b48c11a8b8ba19477)
x89_h4_4_153)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_155 : ClosedState 88 238 (0x10020010000000000000000, 0x2000000000000000ffd2bae000000000000000) :=
(br 44
(k 7 18 0xc61dc378bd0970730c262a3e09a18c2d8610e614c2f5170730de3145ea0e2a83d0ed11447c5d8ea16e17c1f88e8ae11c258530ee12e0f46309e2e83b8530f218c1d4970ed07a13c5d0450a62d8ca0c617c37c268b60a63984307a0e62484b89e24612c378470e62a8248530be15c318731849504f1ac48c8f8750b63888184b8f20be2183787a1222483187715445c4b8b613c2fc8b8571848d)
x89_h4_4_154)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_156 : ClosedState 88 238 (0x10020010000000000000000, 0x2000000000000000ff92bae000000000000000) :=
(br 78
(k 8 20 0x14c8e8550be12e14c590ae3984b11d0951cc2b8c20be2782784b8ae11c868da18c11c2985b85f4942782388d15c244238da3581150123a13c15c9512512a358631bc0921584a8be10c7103317e1c40fc238591cc1e84b0a623a1b46f0d618c494699210da4b9291d43643886324247c2b9291dc0be1cc3589a2224944b91d0a62c8299a23c8688410750d22c84b8e213412c2392a234134730350961cc4686115c2782b8ee0c21dc630d62e8379171ae1844b82986f09a174319e20a60ec411150c21145701d082174388971b45b)
x89_h4_4_155)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_157 : ClosedState 88 238 (0x10020010000000000000000, 0x2000000000000000ff92b8e000000000000000) :=
(br 65
(k 7 17 0x35c38a424340fc9702b1e68181c50d246278328bd06a3b82e84d0cf02e14c6504d21a0dc95184254470378c210c2d84f04f1b40449745c0be3cc14c2e8c245c19a3e4e8124278be3182f89119e2fc4848b93a18c5909d09716c1e89289210c9188a89724a398928490ba0d4218971842fc4b84b1b4750590ea274238f205f47c868230c10ba6284e86a11c3184e85b08613c308d31648d)
x89_h4_4_156)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_158 : ClosedState 88 238 (0x10020010000000000000000, 0x2000000000000000ff90b8e000000000000000) :=
(br 73
(k 7 13 0x8d23a43405b0e62a97e20c4887e9281749d09208a2a8eb111196308758da08a1847315c37c4e83c86e08a3984907915405c1f8950952742485d1847709d0f24943988e07721a3a44ea2e1941cc4e92a24a0fc2489d1ac3189e11a16c39cf317a19437c278732541a84704f16439c488951ac5f)
x89_h4_4_157)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_159 : ClosedState 88 238 (0x10020010000000000000000, 0x2000000000000000ff9098e000000000000000) :=
(br 69
(k 8 20 0x1142a88d17a33c1750f03b0be4888a85f0e28f83682087127417c3091a868234888d52e41491945c1142b8610e68281a43686125c2786f08c0ae17c610d21bc3698a0520c21542e86d4944e84e8822381c46591a1542e8b21ce22e1585f08a11a838d50ae20e1c42f8da35814c2e8971821c45f18c11c5f8971060de25c2b12507e274248530e2228ea1ea1ea1a4c508e0ea2c86b04f12e8681bc238971b4468590aa174631e41842e8570d208615c450be22e1547904522e07c2b8d60ba1c46d02fa3a324298712745b)
x89_h4_4_158)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_160 : ClosedState 88 238 (0x10020020000000000000000, 0x2000000000000000ffd011e400000000000000) :=
(br 56
(k 4 7 0x24c3b88b0c249c48421d0d0ae17a308931151648d)
(k 8 20 0xc646c19c4907716c3982442442b2340b80d5231224a853091082338190fb08a248da0922444691717412a25d251fa0be14c928168570923382b8e646812a9285619c2445b89714c228491b42442449309a2e8a206218c1581f85d08d0ba319160ae24c47c4992a03d1744a91a3389085d1dc21811a1748b06e24c630ce1dc4909313c12a3184f0be1dc1dc278a22d84a8511cc1ce47c268930a29085b1b42348702b9224b8b209210c13c458be1163eccf0e60e61c61cc952324348d05711a24c494cb0ba19c911030da2449718425c0e43086f46c0b42885d0530ba3192206e08a3683692116c278610d70b63991a18249c3689523621821c4b91d47c7484391a2442445b19c65021c490564b8698971b42184b90316c398698972061cc6704b21a21c398c216e0d4328bd19e2422c8510490ce31922348288e111908e49c4985918c348cf11708a0d20ee328b508a1352721c79))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_161 : ClosedState 88 238 (0x10020020000000000000000, 0x2000000000000000ffd011e000000000000000) :=
(br 58
(k 6 15 0x218318770b23fc2891a0924a84a8de3540d21c424a4e0921148b08b0f45b0868652344a8c22321a42ec950308be11c378a61741a4490a20262c8da24a49c348e611605f2dc8382b49c3892e0be40c41c2492549c79)
x89_h4_4_160)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_162 : ClosedState 88 238 (0x10020020000000000000000, 0x2000000000000000ff9011e000000000000000) :=
(br 78
(k 7 13 0x5f82f8e72f47983385f1441c47987311a2b8cf0bf1ce08a2b85f18c08a2b85f1d439c7f8f719e11c124590a20952fc238cf18c33c1f8ea378488188411224a91b1dc08a23461045072234208ca134124750a204946c2986716414c3aa160ce3c90e0c20721842c84921c0e4248790e20f2308c614442c3c8711d497)
x89_h4_4_161)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_163 : ClosedState 88 238 (0x10022000000000000000000, 0x2000000000000000ff9013e100000000000000) :=
(br 60
(k 8 19 0x5604d1dc228aa0722344f0a201691e2747708f0a22784b0f50aa1445310e2c82445511a11a11c4f13a3181a84d236304288910911540aa4783f0de4684e88d122154288a62d8469231250a648c9d1840aa4392312216c3183f0ee23c4e8ca21e48c2e42293a0f41ae668490b21686504913a23c8d04f0de2349119c11e2e49d03511e10c651a43542986718223c3288a91a48c18c6103109e164338b63ac0a42692211e4e823cb51d612419c9d0b6244511ac0ec3b88713a13a3286b03310e1bc2d8b23681386283f10c1644e8c60d61dc2c84d13a288e60a61dc4786d0ca0aa4683786702f09a0ec8f05a1443ba4605a0fc2893a23a19c3b89d18c4886b83f0a223c1689109113a1cc631645d)
(k 8 16 0x274551211648d0ba05919c5103191a08f1742889527413a468b6059234671bc1648704f0c63dc3b83b8de2460e4798fb0671ac11c3785f0921443385d1dc9505f0ce1248d18412a4442e88f2742546f0d616c11a918ce3281940d42783f49417c3785946c23432a220590ac8786509e144308ce3b92216a1dc0290ca908ee1be378eb274374911a40922460a45523406b1249113a2e84e86b19448c4e82492213a2e8651440ca1549d1642741883b0b2086318c2236174174338b20863092a02e19c7b90112249c688951a4730268d106b0a61345146c0be0dc2086f234438c213a12c6908d10e1a42d8b20be14c3386f06f0a20ac7724406e1bc2b09d1744a8491cc6d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_164 : ClosedState 88 238 (0x10022000000000000000000, 0x2000000000000000ff9013e000000000000000) :=
(br 56
(k 7 14 0xba3944a85d91543c7584a88721e3ac6701a85f0774847593a25446c6710e3085510711a0a60fc3593a3c81848787604c138468b209d3dc6b86518c4a8b60f219c2d85503191a878eb0770ae308871b41b42c88d12a18c2750b01e88f17c2186d184164358611e473)
x89_h4_4_163)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_165 : ClosedState 88 238 (0x10020001000000000000000, 0x2000000000000000ffd21be000000000000000) :=
(br 75
(k 6 16 0x6791e054118b707e30438848c8d0aa1b46f06f0914445d036a467381183107e23463083867222488ea0ca48c6904791a194d905118219c3886785d0da378468c61a477)
(k 8 20 0x17c4587332c0b51100d8474946282d21a3b83304e035a0e12447a4a1f81f9b20922e49488f0c20fc4b08b02a02a0921cd2709e19c8d1170ee1ac30a460670920e48d24409e4688f0a20e83b83b1161283144791a1e845927222234658358ee228289192262340741e88d2445501b08a45c1c85121a1346d1bc0d46281784711a17c1f83589219c9104688a154124298711223691631836817c6d22c47807c2986b244651a40d29184d19211443446837096458145251cc364258d618c1f86286519c2cc368590c62f8185230cf032938910be06e2886702f84d1546d1bc7502f86f4440861cd212442ec2f843122478235210ef1640ee908da4581a84d0d11224788b1d422c6117445c368788868911b46886706d12c6291a1222e81c86118c348338338492347512711a11a3185d0911a44442e85321a0fc7522c5b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_166 : ClosedState 88 238 (0x10020001000000000000000, 0x2000000000000000ff921be000000000000000) :=
(br 78
(k 7 15 0x4944686b8533440d22d8770de868630910c68c834a020be134349ea07e14c3388f1941bc338468a218c6b8244d920a8c83f06f0f4298b204f0d219c3186536c5d82e85911e2886125c14c4888f12e134144339b2358234970c6388268650d60d60d62991a25c6d)
x89_h4_4_165)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_167 : ClosedState 88 238 (0x10020001000000000000000, 0x2000000000000000ff9213e000000000000000) :=
(br 67
(k 6 14 0x10932c394888cb0da4342351713412e135210511842347522e1188684911e49c3107e2221243388f1960a619c65a4e3486786d06d48c3148d21a2d8164388da3548686106d45c770770ca0ee2c8630971b49d)
x89_h4_4_166)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_168 : ClosedState 88 238 (0x10020080000000000000000, 0x2000000000000000ff9213f000000000000000) :=
(br 56
(k 6 13 0xa20ae1ac6d04319c19c2b8c20ce2789706b0a21843384f0aa1b44b84b8d24a83784d09614c25467067184254970aa3a84684f0aa4784b83689725459)
(k 8 17 0x19c0c42288d18a254094758de1dc2b84a83908f09527431a36338c20924041f8250bd04a12a8e82087611e2b83084312a39467274690771961a24e83492a28820812c3786b0c68d8c212a2885b89d23623c6908d0821447715419c3485509216c358358552341aa1043485717c22825c8d12a3593a18a094788570ce308771640a24a84a8690ee1ac1444f2740c24a88d09e2a82f83511e1ac348b61e646c3492e12a2cc2542544f08d16459a46338ca0410a6938df0a21647590f0310490863484a8a212a14c348b24e84e84ea4644c274530951a41dc4a8a2308308510531640942c8d22d824846a4a0ac2988f1540a210c30a4604a348ce04944c19c6925c7506b0410920d433843041254124750952752302491a2464e89514425c2344a8be2c8274f306504f2541a84a93a8d8c224e164128c11a46d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_169 : ClosedState 88 238 (0x10020000400000000000000, 0x2000000000000000ff9a1bf140d00000000000) :=
(br 74
(k 6 12 0x690ca3b8918de18c1bc318378ae4582b9070de4749d12523e274468b606b2441e89d0ae1bc2d8a203711a2483f02b0ae4e8318a630818cfd17a1bc4e8489154743b8ce03219c41c2993a10c73)
(k 8 17 0x8d494888868a611616c2286b0c62480e618cb70ae3fc911130531848d11c1162b8470861443702880e84109a489161f8194919110c61ac649222342343984b0622a84588d1441cc2b8630d63483182383d0a2458731848f1151071222b82b8228631948f05c8690c64784e0ae11c7f85e08f2e46586e0650a24782444796e3fc570fc4742385b0ca23a11c3287616e1ac478a208e1ac2d91a9293a04b0c64649101892242c478a20912746908f03210c468ff06a11e234511846706790d244244338488aa12239882274244858a20652349189d06a244288c237810c249221aa124258d618c328188b6122226208aa0b618c828208aa1ac9d03b0aa348114319220441886919c1141149186922c2a84688f0963380b83516c5108c8330d20a43192227423c6718477))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_170 : ClosedState 88 238 (0x10020000400000000000000, 0x2000000000000000ff9a1bf100d00000000000) :=
(br 54
(k 6 11 0x488692dc24414c510922b82344e96e1b80ac9119c19c198570b623415c5106e4a84885123a2460ac2892a3782a85102b232488691250ce4a8ee0ae092378370cb1dc61)
x89_h4_4_169)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_171 : ClosedState 88 238 (0x10020000400000000000000, 0x2000000000000000ff921bf100d00000000000) :=
(br 75
(k 6 9 0x12a04e4e818c3292214442c9549406a194910a20a2209031bc2064a8ef22623c1042893a3482891306e1b461)
x89_h4_4_170)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_172 : ClosedState 88 238 (0x10020000400000000000000, 0x2000000000000000ff921bf000d00000000000) :=
(br 56
(k 6 9 0x3b8670b60b619c610d60d60ce4e88d08d0ac44c4522c0564e8618650de338550c24784585b07a1843392a1130c21dc9524e23497)
x89_h4_4_171)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_173 : ClosedState 88 238 (0x10020000400000000000000, 0x2000000000000000ff921bf000500000000000) :=
(br 47
(k 6 11 0x550d6192298928ce488918912264a8258670df06a4a8d222642c2746925c1844886f09d25425c4a8ee2884a85508d25c7100c8e21cc308310a21a448c8982b86612c3492218c8f)
x89_h4_4_172)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_174 : ClosedState 88 238 (0x10020000400000000000000, 0x2000000000000000ff921bf000100000000000) :=
(br 46
(k 7 16 0xecb906b12c8c92203f096488fd0430be1b4732542440221bc0c92244c95062049244858a24e87102383f0e64a84889d1bc338c20950760d43893a19c6302d849254388ca0652444587125c0ae2f91e12a18417d1324623c77)
x89_h4_4_173)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_175 : ClosedState 88 238 (0x10020000400000000000000, 0x2000000000000000ff921bf000000000000000) :=
(br 44
(k 7 15 0xec468770d610c7583487886b0a24749d12714c8b02588d0ee4e88b08b1045505504522c5b014c630b64685f0ee0a622c8f18417c8883502b09214c8b1b40a2478770560560d42491a0a24e823d0b2061946f08d1c497015c490b61449d09d10c4342b89713a1443891613a22c25d171842ec4e8971b49503793a22c0ac951cc17c248399130e24a84b87111e4584b88f1dc5d)
x89_h4_4_174)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_176 : ClosedState 88 238 (0x10020000000000000000000, 0x2000000000000000ff921bfd40000000000000) :=
(br 57
(k 8 16 0x374688b9090a4a2020522984707617c07e8f85b1044941c89a468a222e2440a49d09d25c274570d62e836481923234550290ba0972e46e89108f082319012746901b0ba1ac2b82685d4941224046906b0522e85705518c0de22c5d0ae4b93a2c811e4e9722347484888d0cc24a4888d11e3181bc9d1642449718449440c3089188f2f42182085b122358632343943783791f17423c468c64e84892324e4048f8d205b11e18c8d13a1a4971941bc0c62e8550d220218c9147c12414c338aa1743286123495)
(k 8 18 0xe5250be2448991a1240a22a89125408a2344a8c63084b8468c61222b8b223a324208591222546909517a2345d12709202f97a8f8390d22a825c358bf2f4510c21741443086a8aa1748b04d18a07e1542984f0b619c4b88f1640ec32c8191e19c610cf2462447f8551242442485304913c2446711c18c6586b1748d0124b512e8987a9221be24448c8b84523c6903512216425c5e91e2345d09717a23c612740d225c1f93a05d18223c970bf12e104488c20c62dc478aa0922dc4f0ce468ca04ea4a5b86722215c658949190c63082b8aa1221042b8670c62e80fc2e863244338971442747e8c10ba19c2b8b22060aa1742c8b619c8d2546f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_177 : ClosedState 88 238 (0x10020000000000000000000, 0x2000000000000000ff921bf540000000000000) :=
(br 59
(k 8 16 0x610ca1540a4258590c109219c478aa1946908988a0ae2f8c602c85617c550c90c62282284a1946f01f857244478390621240d68d8411940822481706a46c1588f1540d6488310923382085711e48c0b8490910c6338a2092092658510d62e82788f0aa1222e46712e2c91a0e61944b8550ce09a4846908d1fe0d22f86515c30825c4d0923d41b8a224a25c0b92307e3783388b08d25c104552360ce308511743043089112e0fc8d8468ce3192a12219c1d8338550ca1648d1aa08d12223c251aa0c21a43b15c0ce2544104a35423c2d88d15c630349160ce4a88f11a0d61844a8c60c22b8ba0d22ec358c90970d21d8951bc9d)
x89_h4_4_176)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_178 : ClosedState 88 238 (0x10020000000000000000000, 0x2000000000000000ff921bf500000000000000) :=
(br 54
(k 8 16 0x888cb2061294942744892712a2f85709e25c2e8b623240c2a89512e3781944a8a2124244288b2314670299724646305d08d05d2fc470f30c633c5703512a2442485d1bc2545f06f11a2446704b0be21a4a8410a612a3384a8b23cc3a42c8ba4e846834a163cc9703193a2444a85d1ac2542541e8590de1a43508d0a21646712212a298258671222e8b6458928630358560de298552340c6608550d64e83586f0d21545d0920561e6298468ba1249712a39805c8883523448424851254348918410d615c244690b24e84a81b89d2346712e13a47c2751b17477)
x89_h4_4_177)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_179 : ClosedState 88 238 (0x10020000000000000000000, 0x2000000000000000ff921bf400000000000000) :=
(br 56
(k 8 17 0xb70d70fc2681b8961ac2dc5b11117a3384f02484f1161cc4d13a3b811a3b93a11f07a4e8be1ac5d12503b8da274278670b61848d15c0772742786704f0ce3091a0ce0fc4a91616c6307302692521a2549d22c6903589d0b613c8d02b96a37c950aa19c1042b89509e16c4587704a19c611bc14417c9d0c61dc4692e02b0be4e82b86312a184378ce17e3ac339161dc2a83b8da11a1a43686316c3983687711a4b8b206f1dc2b8610a20b42185d0290ba24e3982b86b16c1dc6709e18419c972348f)
x89_h4_4_178)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_180 : ClosedState 88 238 (0x11008000000000000000000, 0x2000000000000000efe4a22000000000000000) :=
(br 56
(k 6 13 0xac0d88618c4643b0550ca1bc2e8771021fc368a616c10e8e8dd0da1fc7307f21a1b41a8610ee2242d926126184348378f21fc6b)
(k 8 23 0x7f83a89a42c3383c8870ba19d2323a0ce2081844d00a1043f97e2f88f911206122498318ae16c1262f85b0a615c5d10311f11a12c4085b0ac14c5f08724c670530c60ae14c4392647c7902fa0235c2e84392237821c2d9021441d85316647c488e610e0921751b07a07e3c8911fc890790fe1cc1fc4947907923419c3c85b184b30b310e42c1085106716c8d83b0a644821c338da1a43787f0e6488b210217c1752312603b0e616c2a8560d4248990dc2449388d14c1bc488931441324242a8561242d8468ce06a444498f2368ca01e86d24c8191f08a4484391a1d62c8448ba0932251b1321121048d8991943485b84b0ba3a8468d71921a43a8de0dd2fc878498990ae2f8e60eb24c14c338991cc348f211d4a4498c211a1cc24c892440f28f8fe358798491320a6264378d616c2a812c8d0f224c3781a88d2641bc650d20d63aa3605346c14c618b640817c3aa3624c4886b18477))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_181 : ClosedState 88 238 (0x11008000000000000000000, 0x2000000000000000efe4a20000000000000000) :=
(br 61
(k 5 9 0x6118a24c0f2889031b2464498e20671b42e87506a1bc770338c50ee688370f21c465)
x89_h4_4_180)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_182 : ClosedState 88 238 (0x11008000000000000000000, 0x2000000000000000efe4a00000000000000000) :=
(br 65
(k 7 15 0x938730d219412c750651ae1cc4391209649c39831092758348688ea0a632a3609649c1d47308e0ca3b9320e63048482f8730ae264670860c42391b06512c6b1270bd09a5f86523e1b4610358560d21950909212609a3583b19c2645b24407924c3186b0c23688884b0f23a88f8ca3d80dc3684316c8189105312c1242f9d60b61b4750bf1ec81)
x89_h4_4_181)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_183 : ClosedState 88 238 (0x11008000000000000000000, 0x2000000000000000efe4200000000000000000) :=
(br 71
(k 7 16 0x5b086424948630a60e206f1f26288d2cc510530a22243c85d0d22643087104d3ac488e617a244264730911343b8691b23584442a8691e4488f61660f22e8990ca36c19c8d03d0ba234218551ec591170911340d44084b19483)
x89_h4_4_182)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_184 : ClosedState 88 238 (0x11008000000000000000000, 0x2000000000000000efe0200000000000000000) :=
(br 74
(k 6 17 0x630da34c2b8671d44942b8e20671d4690d608946c4886b1bc1b47306b06b46c7f0710d236c3586f23c0e616d1b0d63b81b4750ae23c19c6920c4443585b022304698670563d887)
x89_h4_4_183)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_185 : ClosedState 88 238 (0x11008000000000000000000, 0x2000000000000000efa0200000000000000000) :=
(br 78
(k 7 13 0x3986f2343c88103d0b23f81846b1021022f84c90b0ba3297e0e61d42cc358fe1ec7106989346c358d10f63b82d8db0d21fc3b86f0f61cc3588725412c3b88104ca363984704391546c17c438b63081a8d618e3d9060e61ae1544aa3642c308712121a48f)
x89_h4_4_184)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_186 : ClosedState 88 238 (0x11008000000000000000000, 0x2000000000000000efa0000000000000000000) :=
(br 69
(k 7 19 0x8a4142a82487a1de11c2e89d126184590ce3cc7104b0e64745f03513a0243c8690c22346b05d07311a2687904a0b41a86913a1842a8ee08a0ae164378450ba3c8610be21a1e4688d24781147104f0de358771d41bc3b8868d21ac11a598bf06e1dc358ea1844387b2541444e85907918c2b89510317a1dc6909518413c5e89d1d4830228ea19c8e85f0a622e1e48304f0de1ec8f20412c3a8258550be2e88f85d12a23c570de2040ac3ca1a24c89)
x89_h4_4_185)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_187 : ClosedState 88 238 (0x10008002000000000000000, 0x2000000000000000fff0000000000000000000) :=
(br 146
(k 8 16 0x164298710691341c4418691b42a8668ca05ca4645c1b430882154438d605143c8c87310e3889085e89613c2c85523c14c8c88f1948d05c8250820d42c90609a0b43185523c91049972124348791920561e4630bf1941041b82d08e1a48e89120c8505910a0aa4783c8d61a43986504d0b61a4710692447502a84d11a478498631c40c214c5d05b0d224c6d0790b43dc4883706a1844d20c1042a86911e11e319191944290204908c268878220542e4358531062043104785d454158339062d88686b1a44644186904a5e88986711646c1884106b1a44090a06e1bc2986316a32419c8324495)
(k 8 19 0x562481c8b222e2886902b0722a85304d0ee1a46302c98622e2982787715445c630950dc9108309123c30c590c30d2328ea1841221243a9061ac254630ef13424477077096308288610923288d84714c8504707215423c1583918c308492041ac2541589a0b6154134c123c044618430ea134770c214c8d11722a3843042991a184158e20a221e4a8618750da234591171ac4647103a97e3bc650a63f82e4348d612a268288e21942f4288ee1d61448f1bc0492143086920c368810ca09a0924686d1dc930298512540ba1648f204348850590d23b8751031c48b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_188 : ClosedState 88 238 (0x10008002000000000000000, 0x2000000000000000ffb0000000000000000000) :=
(br 78
(k 7 13 0xa635c1840aa8f8db1440ac410790c22b91e0570a2478d70d70d21cc950c60761a4751c41c46b87523e254478691940ac4981685512621c5102d06e3c8410c2246388691ac1042588111a48c2350f0d20d2328ee1a635c11c4b2420b40c8410610a20ea8d92321c83)
x89_h4_4_187)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_189 : ClosedState 88 238 (0x10008002000000000000000, 0x2000000000000000ffa0000000000000000000) :=
(br 76
(k 7 12 0x4788d08e18c770ca056388378908d604d2e48983523c45c498250da3b8498ca0b238a461a215c378688e235c328328d7096234770d64e82e438a462743290e10a1dc3184e83c8e218d0f03ba4e2744905919412c908ea47c83)
x89_h4_4_188)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_190 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa00bb400300000000000) :=
(br 57
(k 7 13 0x2685d0da2160fc610d70c63a41d8e20ba1843891e0c21a44b11f2221743487114c6d85f8990e2236184388db23c4986919418c3483186f0ce11c8b2543944a8930691262648b1dc1c42e8950ae1161dc9908f1a41a42e87124c24c1884d12a1dc6d05d1321a44a8771946b)
(k 8 16 0x4c8288a60e4308909050531260d82b04c8be014208760dc6d82b88d11e2581089509e308ca1160562785310b09e2545f0430a62ec8508512a2b86c88d18c0be18cb308e35c4c9263882981902f19214c551161c41744587117c4642f92a3781848d8be11c2988d88f19411e2f8650a62546f015a3212a378991c4172429263482885d04113212c2645f11e4282e88d1bc1ae194850de11a2f88f1841bc2b92a0573bc379251250c64982f89311e4c8951c407c3886112a22624c8b06f0e2478d2358318930e211c2f8530930e2264188d609517c39c498d61c4339163681c88985323448c1c51b22649824d1b18c1546f0711fe1946906b8e546c990930440ba20829092132328550931a44a8349763584984b056188458330bb0de1a45f18477))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_191 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa00bb000300000000000) :=
(br 58
(k 7 13 0x264288670e215c1c44a8d60da184338388ca8284a8654642168c87720a2a812c950ee12a3583b871194690950de0ec358348991947304108e1dc24e8c88d1c44a87301b92a2644687311e328c60f52dc738710ae1bc12c3785d19442c478d61dc144358692545f)
x89_h4_4_190)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_192 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa00bb000100000000000) :=
(br 45
(k 6 12 0x390a28284106f11e234214468770ca7383aa0a2a83b8750da1944c8960ee1c42d0850931c43687712312a379050ea2f823ce30ca3743a8d20bd23c4985f08d0933946b0931c4938950ea1dc73)
x89_h4_4_191)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_193 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa00bb000000000000000) :=
(br 44
(k 7 13 0x12a18c2e89905708f264498551c4126264388be1921c44a8aa0c22544b1bc3283085d0311324589305b126328318990b6254478e214c7309907148c798c305117e1043389922c498d20be1ac31c05d15242458d70e61bc4a8da13218c3084c8de47c468ee0a21b422ccd05b35c0ac1908217e1044686d1322f86b8aa1dc2d4238771a411c2a8631cc75)
x89_h4_4_192)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_194 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa009b000000000000000) :=
(br 65
(k 6 12 0x850e20ee194990c308e1846306308b4648784712c2323189906422c4105a08e093174428990ca8d86112312a2890b17c1c41b8858950e28c8ea216184238459320ea2886d8ae1c473)
x89_h4_4_193)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_195 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa009a000000000000000) :=
(br 60
(k 6 14 0x6742c5d90621619c418731942f8798b21dc42c2982e9061cc8f0929b610842c8f0b217c418a20be48c17d0b06e1cc710371842149285303b0ce20c8f0690e64c84786214423c4c8c20a22642f8731c46b)
x89_h4_4_194)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_196 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa001a000000000000000) :=
(br 67
(k 7 13 0x1ae0da184bf48c0ea1b5130d2184288458a635c950d70c20a61a4bf11b254650510c224c348499320471942686d0a21a42ec612e41a4951ac1110e624d232e44a84a88e14c08a5c8951ac2ec651640da8591b1171643a8248c211c1b43287918c264338d614483)
x89_h4_4_195)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_197 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa000a000000000000000) :=
(br 64
(k 7 16 0x352cc21c3989a06a948338b30e615c1d8a611c49c3787316c950f317e47421c908630e64a8be0f30ce1ccb321a10a1a42d8732541f86185f11a318868ea11c16c4987335c7107311a2547688e8571262f8498571c42543910e10e0ec498a62c80e48723214c1c4f501b08e1b8cd08223e2f4088e62122d46884717c830530c61cc418950692265d8418b63b84185f0b21dc79)
x89_h4_4_196)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_198 : ClosedState 88 238 (0x10048000000000000000000, 0x2000000000000000ffa0002000000000000000) :=
(br 63
(k 8 16 0x9185508e1cc348328550f21bc3682485117c144418991650b03a8ee0d21445f0450ea1448f07520c14c418ca0563cc3189306520c5909316614c418928d86d8e903612c0b2918773d4928228531320f42b06523642c7a8a22086d85724a1d83488305117c2c8650ee2e4264498832162988716c0ea1251b0db48c0ec258531062882286f16c1445925411c1d8770a60ee2c816cbf1260941d86d0ae2f90211912a8d86f24a0b615c3683b126408991c42541943188747412a2dd1b11e2883b0478a21a4730da0ee23c991061c46b)
x89_h4_4_197)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_199 : ClosedState 88 238 (0x10018000000000000000000, 0x2000000000000000ffe30ea000300000000000) :=
(br 47
(k 7 16 0x248610ba39822c4d0620f40c4550a211a308de17a0fc1a818c8b134224550e6368710711121b47505d0ea22c1a84d0da3b87a84d0e20e2928f20da1e43a8730ee1b62ec3991e1c4650790da0f2478751161122a8458771c42f48d19c11c318530da1bc3b88b1be1c469)
(k 8 18 0x563384789e08e298570aa02991e19d291e422c2e86908d1160d42e84d2241042586914c6f03385d0ae448791b423c43c198f31ae4481d8460bc0a68d90b0d22084950b11c731250a611a2b84704f1160e44488f19c35c6f0238510aa174349161b41b50b11e398791c440c6c86901a8d21548906909e154710891b40ac6f03891a22c2a86d1e643c478e60e61c40d42a8730e29288f1e46b07105309623c098de0ec0de468da096494790478de1b43c8d611223c224d71e61e4358e63281942885d09a3784482e96e398459231b6348174bd1ce1a46d0d90de2347107106f4947918c404478698d611e13c5d06b1bc4948885d0e612c378ca24a0ec3186b0650d62e8e23a88084109a1a448d1b11314435c1a43c9b622c3a8de06a1341f86f1c4770730de0672ec3988b1c41c4368a60f21cc23c5319422c12c450f20f2348731ac36c378711dc61))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_200 : ClosedState 88 238 (0x10018000000000000000000, 0x2000000000000000ffe30ea000200000000000) :=
(br 44
(k 6 14 0x18c8f112112258468be14c2ec888891d42f4448d607e17c8886704b06614c8f86b2246d0530d618c1884307523c690690d617c1d43591e184730c306b0da6d8ee1ea0ce308690e61dc7106f1d24948b)
x89_h4_4_199)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_201 : ClosedState 88 238 (0x10018000000000000000000, 0x2000000000000000ffe20ea000200000000000) :=
(br 72
(k 6 12 0x1d84b02f8674a4790db0763b83b8a60be1d43b8d211e1dc918c60be1941dc530c63687f85f0ea1e46b04b10914c17c6b1bc48c1d40482324e8d8818961ac73)
x89_h4_4_200)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_202 : ClosedState 88 238 (0x10018000000000000000000, 0x2000000000000000ffe20ea000000000000000) :=
(br 45
(k 7 15 0x1230aa14c2ec1e85517c45809a3788b17c2a9231ac1bc2a8d20550c6348ca0d21162c8550be38808e448610d6458468aa1c4738da06b24a1c48d1124442243683d43c798e607a2342f8650d61b43386f2441bc6a86d05d0de2446b1d4314268350ca1bc234448be1c477)
x89_h4_4_201)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_203 : ClosedState 88 238 (0x10018000000000000000000, 0x2000000000000000ffe20aa000000000000000) :=
(br 66
(k 7 12 0x1119c2383785d18c278570f111a11419c5a88d0443c8d6061226918458ba1b61b4458de3b82586f0ee0f2358268ae11a13c368c63281246f0762981d4b307613c3682586f24615c630ee0ce4489087511213c368d607e18c2586f22c5f04b06f06a3b8158551ac1bc530bd1943a43a8890961bc5f06f122194690b50ca14c2345f39c5b)
x89_h4_4_202)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_204 : ClosedState 88 238 (0x10018000000000000000000, 0x2000000000000000ffe00aa000000000000000) :=
(br 73
(k 7 16 0x258ca1e408611c890f214c690891b40d2448651bc37422c691221223c8348911446b0cd0da39819436a3a4343986f1c40d21e44d06a194368711dc1943486d0de1cc4583286d1dc2446b0e23083586508b1cc348710ee00a0b41e8550e21dc32a3a0ee224388da0aa1c46f17c1e43842382b0aa348458790ca2446f0da05e12c488d61b63b82f8e21cc5d11d1ba1ac488710e617e1c43b8891b459)
x89_h4_4_203)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_205 : ClosedState 88 238 (0x10018000000000000000000, 0x2000000000000000ffe002a000000000000000) :=
(br 67
(k 8 15 0xf302b0aa11c4687f8350c68e8214468ce1b434a462f81390102642c0d46d08a08a154368610722420844d22c11a2f5231ce1bc858c6092114368760aa22c688630c28b8d60630968e90d09e0c616c398670964688d8be04d2342f8de07618c378d632824c4d0aa0aa3684708a0ce22c8d12117c13c3783d0da328b21261143687aa420430da4589a15c308eb1070f219d0d0550321846b1c424c85815446a161447587119c1642286546c0da498d61343042a8b604507a938550ca1b48f8471a489)
x89_h4_4_204)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_206 : ClosedState 88 238 (0x10008008000000000000000, 0x2000000000000000fff2462000000000000000) :=
(br 72
(k 7 15 0x2e8530db08a1a43a8278690de2882986b3f45da360ae1941942985b0ae408278ba1a413c348c621d2903504b0c64a84086114c1d88e8570b60ec650bf1ea1a45f4940c65d83186b3042987aa4a4a42286905f17e194571542e42e425a4a3c8628570760ae0d62e86f10e10c3c8a22c84781f8c61bc2d87703511e3482883f0b62e81d88744489)
(k 8 23 0x892540be4a87305e8be0c62d88f1121dc551271141e90202284a9be60a4a248448a20770922a83507e12c1e84092521c23c9292718c228511640e423c2d8430a60ec811de076228511942242284a8e60720ac298410a22f8490b203b08611c2985f204778ca2b847c810d6124288254451ae2c86b86b1940f4329de37812c3285b0d69281dc510b2104630228571cc218bb09616c2982c87711e14c631190a63290205a1042a85705f0d6929121bc5d08da3e2321cc358330de2e81cc2c88f4941984908a17c81184174479232360c6104398594949386f88f0ba154891a412a6c84486f0ba1022b8b62063643f0891a43b8e21122549285d0e204c1884a88724a1c50924e3686986903185b0964aa4a1b69380b21c51921e9383b1441646d09524e11c0ec650b21c4871d41a4218630de2220ac299020861dc319121ac12c298550da1940ca318531b64081183f2241b46b49479))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_207 : ClosedState 88 238 (0x10008008000000000000000, 0x2000000000000000fff2062000000000000000) :=
(br 70
(k 6 16 0x3505b1b25b84943b9822dc490438b61dc2b0b724a1f82d9010820ac2b85107612c318598e63ac358db23c46c2d86b0a204116c35891494938a605311e9392507e09614c3b8890ca1042a89116c5d)
x89_h4_4_206)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_208 : ClosedState 88 238 (0x10008008000000000000000, 0x2000000000000000fff2022000000000000000) :=
(br 66
(k 7 15 0x15c20836c29a4e0dc6112213c2d81dc358650ea1a4db0488a20ed1d0db1842cc4146c1b20ed250da848228530a236c14c318da12a0ec3886d494d300d9821b68482f8450a212c2086184489516e0fcd3425250450a214c31a4e18830cc10408c61d41146f10e0be46a522188b8d51b604b0d616cfd0411744788d49455)
x89_h4_4_207)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_209 : ClosedState 88 238 (0x10008008000000000000000, 0x2000000000000000fff0022000000000000000) :=
(br 73
(k 6 13 0x4907e0f22e84686d0ba194938ee06308d2042286d0ee9486514c1944086d04b1e42048d0ee08d494368922c8114469021441248d8211641246508d174244610d21b45f1230da38842c798651de094308be1c485)
x89_h4_4_208)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_210 : ClosedState 88 238 (0x10008008000000000000000, 0x2000000000000000fff0002000000000000000) :=
(br 65
(k 7 17 0x11f09e2e81951918c22817c35a4a122114208490c21ea23c59212318572540c29286b03505a0e460831129424698c60a2464078210661146892623e184572140ba23c6505206e2c81b83085d30c1c845214690da0ae388318571220da0b20d49149479036a4e214388791d40be9281751f17a214630388ca0f42283f0da174428d20ba2582d87115c89)
x89_h4_4_209)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_211 : ClosedState 88 238 (0x10008020000000000000000, 0x2000000000000000fff484a500000000000000) :=
(br 54
(k 7 14 0x224144318872f417a4384b0a218c0ba448449029487e063092949271341744589116c08e0fc888350ba448928352442681a8c23488f90d24e1142682f39c0c42686910216e19c2485d0d522d291e43b81e43292203c2e92924e144308eb11106a12c3088920493)
(k 8 19 0x438ce1cc2d87702309617c1488718c891340628d84b0b61cc3588b2520a6938ba0ba2083c8399121ac2246310e2284489104d0791741e92621c228921221161ac5d08a4a451015c288871341a845045a4a2e91207e18c2b88707a1242285306a0a62e9222c81e80d4248b21cc911841148f8bd1250c611494815c670860ac21c732243c89a23e49c3d04897a1ac6792901508a0d5271746900a6928ba1149111f10e24c2291225247c510211d2444298f306a029a4a488ba2b80ba818bd0b624c891223181748901b244298d23280f45ea4e094228449190c21e4439291344a44386308a19a43c670cd304298ca1e616c29816a2e4244a44700f07e318ba13c00a2e84d06a23a328be16e3cc2fc1c84d1121587933c81))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_212 : ClosedState 88 238 (0x10008020000000000000000, 0x2000000000000000fff484a400000000000000) :=
(br 56
(k 6 10 0x6d0ba4a40ca4a49310e0ae175110e60ba114114318ca349120da1164484905908e33d2706e8ba114268650da0fd290168731742686546c81)
x89_h4_4_211)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_213 : ClosedState 88 238 (0x10008020000000000000000, 0x2000000000000000fff484a000000000000000) :=
(br 58
(k 7 13 0x8d83f10d40c17445c2f8874949388d9025e84481f97a40c1025e9034647881451920e398871340da1450f1e221c5b0e50563345e8889121e46905f0ba1ccd911719e3b81585d11609a21c2b8170c50ba9292722441c2b8bf2051f)
x89_h4_4_212)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_214 : ClosedState 88 238 (0x10008020000000000000000, 0x2000000000000000fff084a000000000000000) :=
(br 74
(k 7 17 0x868670690b23588c8ea1942f41047084519c32a4e18a1121d4fd4a449c3d0c50893f41f90d134244248fd0ce06b3fc5f91749c948ba0ee0ee19d1702b22d1d12710227822c33a221dc6d0670864a4459ba24a344218470ce22c5f01451f1169280d07a4a419c6788e0ce22c5d0da30822c5d05a1dc4387505d0ea4743b85611447c458be1b463)
x89_h4_4_213)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_215 : ClosedState 88 238 (0x10008020000000000000000, 0x2000000000000000fff004a000000000000000) :=
(br 71
(k 7 15 0x488790e61221e439a520952452706706b244398791640f23bc1684d0be1cd251842446512709215c3c8451211742c85b0be09222c2f8c20960be8f911194810458791744a84d0a21223282e86509a948d20d92047100289543c2084a8e621e1cc5f0d20b2134409e21e475)
x89_h4_4_214)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_216 : ClosedState 88 238 (0x10008020000000000000000, 0x2000000000000000fff000a000000000000000) :=
(br 66
(k 8 16 0x45a1e48c2786e2e41688382308f44c328372442f81443588917c9182f9190c214c9105f0a622c4117419c388910b61743086b1190c2328168371e42f8358450c21c42f88f8650be3185d49c57032a4a1ac09222c610d6224630ae258868710720721162b81b49c9484307903d0f24581b0721c46b0368c611c610159d20ca17ce322449c9486107a8c833883857224148350ca488d210f30c6682d1250520d4690ba1041044784d12c42c5f1d408a2f43886543c1141a8410ca7f83d1070a2268318ba2123681d82708a1123685704b1951f04711213c14c6317c93)
x89_h4_4_215)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_217 : ClosedState 88 238 (0x1000a000000000000000000, 0x2000000000000000fff007a000000000000000) :=
(br 56
(k 5 7 0x410890d221c6aa3a17c1543285d0ef0b24687791217d25)
(k 8 21 0x1bc14420a21c4d07a2346706f0a2278889250e62b8398aa08d114208510ce10e1a87790711a268398aa3185b22409214c338aa0f4288144b70551126082252519c8d0258228511cc2aa4a3c8468730f2488d60791ac2888d08d0a21246f0490a21e41a86f18c2242a8510510aa1245349c77039a4a09e1cc3592222c4a48d08d25237812428a4e3b8be1be47c4746e86f2443c837d252221bc3b91a2c82242785f0c61bc8d1220b22452703386308e448488f3165250e611a1cc488d62e82c85f0911ac3b8c21121bc245250730ba2343596e3cc0bb0d65ba4a3c8e91942d42a89384d2443c8224245112dc748531940e622d2524e2e8d21220912225b8489aa1762445309209215c670ba4482448925222c0ce8588b2345f0890c21a48986f24e1cc4588d0f22c85f8730c21e42452924e3280ce17c259122342984142c28861122358899271dc6d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_218 : ClosedState 88 238 (0x1000a000000000000000000, 0x2000000000000000fff006a000000000000000) :=
(br 64
(k 7 17 0x5317a0d41e84516a0d219c890770c6468710468ae07c1a8be0f219c650468892f48e8711ba3687788d112668338bd06a14c17c239071124391703511a8d87486518d2706d11a1fe21c8904f23e2c83992311211c2346117c11c4683c97e0ce2f8ca22e314238e29282981b0e22343142397a3cc1f8338db0e68b85c8470e22341b8050a62c814c3b86549c388c62e81945903b2461cc5f0e22245b)
x89_h4_4_217)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_219 : ClosedState 88 238 (0x1000a000000000000000000, 0x2000000000000000fff002a000000000000000) :=
(br 66
(k 8 16 0x1e417c2391d21c268408e219a2246b0ef1c61a42f85119444c350de0e21bc2446b0ca468358890de0fc1e46504b18c154488652345d08b0ce21c2086509a0c22246b0e23681a41e89109622e43846a3a358248470b615c2446308219c268510da12c8907186d09e1bc671de10c5f8ca1da234308468de2fa4e0f248c2a84b1e20820d42590e1a405e33847122122368570d61fe1442b8d2448338bf0f2154650ef0aa1a48c8871c41b4348338ca236358710710a21946306b0962448917d25)
x89_h4_4_218)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_220 : ClosedState 88 238 (0x10008040000000000000000, 0x2000000000000000fff71aa800200000000000) :=
(br 58
(k 6 11 0x1185509649c2083b0d1096105251271341049483188b4942a8691c41bc11c3485d18c2583b0862f8388490f24142a84b07917c0d42588f1a46b)
(k 8 18 0x6a0ec288470f208e10c2884b0630a21352919c1443c89e0824a4531230f249455037a4e1443c8ae1290a63c82a8531bc208671743243c86f08d19c2a8c202091618c25a4a3491e24a1bc4847c88d134234430ae06d11e908c22f80bc108db07a46818d251e4246468790c61c811d251240e42489604109a258918523782081a84d11a318838411bc12c5f1841bc14824a1e0b4258550be2e85f8b923a23c691ac11a15c4b08124e2183b061252076378570f23587184b1ae1022382491e2346303c86e0d62081d8b30a61ac468962e84786b02d11e318d204d18c1d84b08615c3088d17c6511924e4a41044f08e14c10c5f046527234168839194941ac5f18c4349086b1bc11e18c6b0338c614c21a4e2b83785f0a605619c6311e15c358d208614c17c478b50369481983b11e9284720471))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_221 : ClosedState 88 238 (0x10008040000000000000000, 0x2000000000000000fff71aa000200000000000) :=
(br 59
(k 6 11 0x3a82988b0d40a21d4290a63781a86718c25846875096268248610aa3588c88119436c2880c8411bc408378a608e2583882909a0e22046518d27)
x89_h4_4_220)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_222 : ClosedState 88 238 (0x10008040000000000000000, 0x2000000000000000fff71aa000000000000000) :=
(br 45
(k 7 14 0x458468ce3e430846c21a4e3b8948b90aa10c458f917c3e42b85d0aa10c6506718215417c8b0863888683f0de2982583388124e3b8550ca3184586d0c108622c5f0a61dce90530be1bc328d20720cc1686f0ea1241c45703284948c2a8ba1843c46906f3246b)
x89_h4_4_221)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_223 : ClosedState 88 238 (0x10008040000000000000000, 0x2000000000000000fff61aa000000000000000) :=
(br 72
(k 6 15 0xaa1842e84b0ce16c348810268aa2f4278318350c2938ee02b16c23c6907611a318ca05149c2b8a624a0ec2b84b03f0962ec5b0c62f818d291ac24a0a22686b067195291b430c17c32a4e1ac6f)
x89_h4_4_222)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_224 : ClosedState 88 238 (0x10008040000000000000000, 0x2000000000000000fff21aa000000000000000) :=
(br 74
(k 7 15 0x11e05712c2384f08b05214c158c6348488299e208c6488f08f12c6711d1f22f82f88b05319c6f01c82b18c338338ae05615c7c8be1bc65022a4a1223784b0ae116348d6053116144348ce1ea3584091f0d23286f16c0961163185f49422c690de19c6d033a1a08615c30a3a232368e21021bc77)
x89_h4_4_223)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_225 : ClosedState 88 238 (0x10008040000000000000000, 0x2000000000000000fff212a000000000000000) :=
(br 67
(k 7 18 0x858810de1a42588219a1441846d1f215c5f07e97e35c1bc5f1c41d8408511ae38c4d11309a1c44086911c35c0982107a16c11c3b096328868f914c1c41c8630de45c0de91a5216a928378f51823083088e12c1a4651ac2fc2cc710760963588084b1022384d1d40cc3183b02ba4646c188e32260e412c378c2358688be1662384d0a604b4a4652341c43a838a4a14c7903184b0b62f86b07607612c358d70d23287186511c12c3589a14c91)
x89_h4_4_224)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_226 : ClosedState 88 238 (0x10008040000000000000000, 0x2000000000000000fff202a000000000000000) :=
(br 68
(k 8 18 0x4719c3585509e17c17c3284f0770a622d291742ec0d83b1d60ce2ec758da0ba3247502b0be3589386d0aa17c289163184581f89518c2e86b11418c2186b08a2544b02a85319c41c6308e03e2584f12517c2f48e85f1ac17c651a42441152715c3fc2e41d8490ae0923589619e1ac6909512235c6504b12a1ac3485237819d250b71d414c2384f0be1ac690ae1be378e207718c2380ad2719c2584f0a6154328318ae0ca0a2928c91a412c22d2517415c3388b17c22c928691223589283b0d622c2b86f1c48f11d0ba23c0cc3584b0aa0c62f8474947906f0c619c3c42582744c46c3284349c5b)
x89_h4_4_225)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_227 : ClosedState 88 238 (0x10008080000000000000000, 0x2000000000000000fff207a000000000000000) :=
(br 45
(k 5 9 0x4689117e1b49506d0ce3286908d1d40d64848b92a11a14c5f0ca23e2f48988d224194358731d527)
(k 8 19 0x2c8612f48e86d0490aa1943086d0d6929270a202c8651842b8ce0aa19c2c8de1ad1f0531342f48685704d1843586d1a41542f8570230da2884b09a0e2298590570331b47186f1841c4631250a63288b8f90ae0c22984d0ca3982984b0e6216938ce02309a388352360840dc938a604d494671ac8d0338921542885706716409614d2517c3188f85111a1b4318758e63281643288d08a08c1e849444164298670928f8de0393ac2889a1ac0a6888bd06a46c6904d0763891212a194458448d623a3882f88922612c1b4268de9382582588b2f43984d0d21ac73a4a21609a19c6b06f25419c5f0610761a46547c1c42244684d0e2928b23a88b8630e230c848d909a0b214c8b0d207e0c4458d909a1a5251e40869482c8650590ca8d8e60450ca338b502b12a1442c8650d21cd1b14c3b42f834a362ec630bb0c61343b0fd0bd12a224d31761761cc2c86512a318961ac91))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_228 : ClosedState 88 238 (0x10008080000000000000000, 0x2000000000000000fff206a000000000000000) :=
(br 64
(k 6 13 0xd85708e1121c4434a4104268470b23981a42b0c320e34c398450ca8d8a605f0a63487111f1b2134bb0950aa8d8c609e1541845f0a611c2685922c404319210ec22c18c2aa522584583988b4945b)
x89_h4_4_227)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_229 : ClosedState 88 238 (0x10009000000000000000000, 0x2000000000000000fff20ea000000000000000) :=
(br 52
(k 7 16 0x7303f02f19c2e9121dc12c2186a0ee13c3383b8c62043c87311c0f21dc250790e61bc510ce2986b11d0a20ac1452923c36c1dc4488f144650890a61943588f16c2fc2fc8085b22423c818571cc3386b0da1bc3b8b20c61dc3584b1273dc14c671840f21dd1f0790ee3186b0ea23c5f)
(k 8 19 0x56225290961941d8288c319c4941d89e0aa11c3283716c16c328be04d17a25475081a4a38493861174730751ac1cc2f86502d85d0d6448888e6948da12a3b88b8c308f03285912c570ea0650b22590b1cd251e411c268290460ec2c85f0ee12a1dc2683b05717c478ea03b0ae718891943583a832a5236815c3285f4947918c1dc4a8510aa054328350410ca3a83d0751741761442e91e06d0c40a83f0a24482f8591e4224368e607612c318ca928de09616c19c6301d86514c0d82b02b0f217c328c616d2504b1b62fc1751908f19418c610530ce0dcb508e0b612c318531dd291250c21d42f83b8b2399020ca37c8386b01a8b25b89487e0b24942385f0ca24815c3b8814a42c83b8be194358a60b216c34d270d63385990d08e0c62c86b1748d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_230 : ClosedState 88 238 (0x10008010000000000000000, 0x2000000000000000fff32ea000300000000000) :=
(br 52
(k 6 16 0xac3c84511e3380d83f17c124410ae2982d52912c2182542387747c7302f88f2541e85518c05a11c3b88f18c2185319423c328bd12a3784485f05f1bc3984484718c6d)
(k 8 19 0x5d8b308f0450823384f0be15c4307908f1840224484108e254670258ea2123c8650431845f05f0ca1843142a8ce3ba5249419c4781548908211c3b8478561e415c1a88d11e2f85e88d06e23c9508f195290bd05a1945d84702b25430a4a3182b80dc3097a318760c21940cc1e8674a40aa318610ca15c13c4a84119d2519a12c3c4490448661dc0d84b07e15c3286104d07215c630762f8a62463748489512306e18c2e85f0ae93817c268470aa15c894942cc4a8770be298e60ae19c30c430c60be1545311b09a1dc158e60c61cc3b1c412c298950490e219c478c612a39823d0104a05c1e8750c10a63c85d8730e214c570531121c4670730a617c258822552901b05609e1e4530c61cd251bc2f41f86303f0820d45f02243f06294927246298298630894944d1ce0a60ec318ca1c46d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_231 : ClosedState 88 238 (0x10008010000000000000000, 0x2000000000000000fff32ea000200000000000) :=
(br 44
(k 6 12 0x1010960ce1e40ae908d30ce21815cb912d2924a08f4941e4468ce11e2e87118c11e3187624a15c8c83a89509a224348230ee1b8e61250923384b0ae0ec53)
x89_h4_4_230)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_232 : ClosedState 88 238 (0x10008010000000000000000, 0x2000000000000000fff30ea000200000000000) :=
(br 69
(k 7 12 0x268d10760a42086e82908f494174258550da19d29224134218398aa1741144f0c63889386484d2244687111c0c61a4339072243c83485d0aa478948471c45306f06f49c268be24e1142a83f0891740f2184b30be468630d31d459)
x89_h4_4_231)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_233 : ClosedState 88 238 (0x10008010000000000000000, 0x2000000000000000fff30ea000000000000000) :=
(br 45
(k 6 13 0x5307511e4486d0270ae2252106f0a62e42b86d0bb0de33a522524840bc2084d0da1c42f8610cc0ec2546714d25015a423182284d11a3b41542f8c914c1b91d0d51b48b02ca4a4a41bc1d8a61b473)
x89_h4_4_232)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_234 : ClosedState 88 238 (0x10008000400000000000000, 0x2000000000000000fff30fb000000000000000) :=
(br 69
(k 7 14 0x3240a8512220a23243192a09a144104308448a21b4954a41bc1441484123d2711a0a209223d131de1bc4a89383511e348d60de0ce13c690823342a8e209a0921a464a4e2547702689530c2a8732520e2105270951ac1d8ba0d6154348b61121be1b51317e0de23cef0bf23459)
(k 8 17 0x4b0861bc278570368de17c2b91a0ae19c096618be1bc951110ce13c3885f0430894646f49c1243086908f0de15c890ca1e646c9549405f2ed210ec1bc3251f0962f41b41b52506e4a86c8e212a1c45f06f12a2346508923c6307aa5223c225250e71bc02a08c2691a2247105f2522249507112a23c691ac09a18d271252260ec1145e91f14415c692240de15c510c22f81840fa4a32823d251ac1bc348410c21b4951cc0c61ac950e60de0de44a520ce938ba1120dc06f4a495144112398cd0ce1122f8550d23586d16c0da6186b03b0d61bc38a4a48407e92839a2e24a248470ba1548903709508613c510d6478194b70430aa4783509206e17c71234226368c20c12244788d18c591172260d64685f1130961b617c6f08f0e232a4e25477))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_235 : ClosedState 88 238 (0x10008000000000000000000, 0x2000000000000000fff30fb540000000000000) :=
(br 52
(k 7 15 0x23e1448685f06a164318898630b21746b06f0e6478770450472f42a811c4d07a05215c650ba8f82b86708f1cc15c632128c90d05d0ae0d42aa262061542e85f22c1168f8bd0aa4a83292911e8881a88383549c770d508f1442b8671bc89)
(k 8 16 0x3044944d05514c19c590ba4684685704908a175030b644823c298671ae9181348f1241245f04691f052268148a2174890339121742a82245d144950478530ce2548d02485b12c4144686e1042f91223222c208448be2e8b23782a835c3389a9180b82104323c298268be2884901d84923415c4683b134404358c91142a9120de1fa1bd2725440c22855021a4e4688483906e4a8c606b8de18c891641ac2f85712911e4a8ba3988b8450aa0e546c2c8310a20ba3591a05d0b21443391a11e1744a8c604908a4485112a37a4e3b81cc3391e0de3b8052358510a612a2f8e607615c339031bc8d18440c2d8550570614943382585f06e0fc819120ce14c3592a3783589485b11e928808951ca3786c90318c23c5d1cc36c2c8611dc65))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_236 : ClosedState 88 238 (0x10008000000000000000000, 0x2000000000000000fff30fb500000000000000) :=
(br 54
(k 7 14 0x8f91101b22247d2311237c0968585110b49c672340b244c8d2222f48f8ba0ce09a0fc2785b2244a86518c1be1744a9123481f84b09a17c2285b2261a42e81842c85f2dc8d1112546f0950898530d2448950d68585108b1847311324e25477)
x89_h4_4_235)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_237 : ClosedState 88 238 (0x10008000000000000000000, 0x2000000000000000fff30fb400000000000000) :=
(br 56
(k 7 17 0x4a85b0d61cc0ca4148783307e1b84a50f0b44942305b2220cc1f84709e14c3b88202111e9286b1cc0fc448be12a19c1d8470a613c3b8869161b42fa324682291912a3646305f0e622410c318eb0aa48c8c88923c0e6468b62b83583d11e11e88844844a260ae8c8730ba1dc951a417c2e88f0ee08f4448906b86748c8c85f2346f)
x89_h4_4_236)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_238 : ClosedState 88 238 (0x10008000000000000000000, 0x2000000000000000fff30fb000000000000000) :=
(br 58
x89_h4_4_234
x89_h4_4_237)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_239 : ClosedState 88 238 (0x10008000000000000000000, 0x2000000000000000fff30fa000000000000000) :=
(br 60
(k 7 14 0x750c230c23c3985f0d608a09c288a60e62e91a11a1d47a91617217c570358772342dc890891743384491e3786908d18c15c0ee4688f09a1546f0c638812c3885315c15c4482991a2f82985f19c12c12c8d05909a2b91609a09a2b8d60aa1b43281f912318268550da1946908d0aa12c078691bc23c3885f06119414c2f91a0ae22c269112240dc22c570d2358e61c20fc8885b81f86f1cc1cc5f0ce468691d525)
x89_h4_4_238)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_240 : ClosedState 88 238 (0x11040000000000000000000, 0x2000000000000000efa8a80000000000000000) :=
(br 65
(k 7 17 0x13c2d8631ba0fc3388e84b1cc1ac3742593218c6888107f9ea498be0d619c3b85b15c0d62f8731bc12c2b83b89e1bc3981a80881b19c5f19442c618ea07e11c338258de13c464688be24c850452324a43183186f1ac7f02593218c378751f41bc3e8f606a1dc24c610e618c95)
(k 8 17 0x1f42e82e90a09a14c8d06f2044a85d85d86b0621047d0f2184388208632040fa6b8cb21444c3292a1021f4319660990de3e83c9020a62048d10a10a2044696e948ee0298793447484686b19417c412cc26471037885132328ee07e13c0a82d0be1bc238fa24a1ea9092a3d83c8810651ec0ec298cb08e0f2338e2067454828d61662786f038a4a414378be06b1ec8a9050e61649511b19620a45c810810e23d8339050b23582f83f0de19495032966318ee49818c3a87310b2fc298ca0663342d8930f21bc710b716618c408ee08a18c5908117e1fe3b81e8571641e41a8931c4114298ca2f80de8e90a47c5e82583d0b21c46903510a194771ac0c64292525214c214378d609615c3186f1b47d0930ea4743985125246424c450751743d4498de1ac3ec7387507e10a2d87718c1bc7b2547f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_241 : ClosedState 88 238 (0x11040000000000000000000, 0x2000000000000000efa8a00000000000000000) :=
(br 67
(k 7 16 0xe637c238610be0411269190522e0d42044d1dc0f619c3990a1b46c8498de16c0a62a86d0de3b81f85309219c3d8d21d43092a0932543b90b1640862d84b0a60812fc6303b90a3587b1f400c108350a61ec499172160593d46a87547412c7d09325483)
x89_h4_4_240)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_242 : ClosedState 88 238 (0x11040000000000000000000, 0x2000000000000000efa8800000000000000000) :=
(br 69
(k 7 17 0x1261d4798898730d23b85301a8514946e8570de3581243b9764743584b17c1cc3d86f0ce16c24c379f60d43a8498851ac8692a085126134951d21ac24c3b84b17c8705f1250f638c2986b254630950de21c17c498950ea3589286f10e228631640844384b12a0d62c86705310e3a90f19a3f82fc1b88744c1d43188747421c4287b11c3244391d16c7d06704b1bc1322f8ee0e21f4468751fc83)
x89_h4_4_241)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_243 : ClosedState 88 238 (0x11040000000000000000000, 0x2000000000000000efa8000000000000000000) :=
(br 71
(k 7 17 0x931062090f0966b81902489e07b0dc258fe0e220c3c86f48ccd05a4142526688323a1842546f1cc1c4378878ca3744a86685b1cc550650650de3889517c17c26842a1a0ee3882986f1941cc950951324746b0951ec690348950ce1bc9303111a1a46b09520c308630430a23983c86912a3d90e04309e1941b8532642646f03b0b614c318d221c3ac1b85310e3d8348c23e8264450be12a3791d07344c8b)
x89_h4_4_242)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_244 : ClosedState 88 238 (0x11002000000000000000000, 0x2000000000000000efe9790200000000000000) :=
(br 54
(k 6 14 0x14c328fe0dc1548884b12a174388ce0332542d8710ca1845f0ae12a1942083b0a61c47b0dd076044328570570ca2544d22a3b8339050ae0a20cc770be2146b04912a17c648de0e220c268590ca1ac1947f8711dc79)
(k 8 18 0x454338218670b6348478670ed106348268be4284c81b8d71244a8428990c216c16c1d92a2f8de06112a418550ba0be3448508319c2b8428d23181246f0951742d84c8be0be3388f0c20be23c088671a47b0490be11e2589508f2643086e88309a0f64783d10a348d60ca32411c34834896428830b612a308908430b62547b0ba388348328961840dc1f8470e22985e8cd15c1c43288f19c13c6f0470ae19c4783085708e3486f1ac1fe0dc338dd1a48c87789611e8f9061251a46685505a0ca258b60de318590cd03d10611c690ce1bc7b0478d609e418630f611e2d85743c790378ba1841242885d0610ba2f93206e14c258f20ba2d4690e10d223c4190a0cb1a46185310a2542144a8be104650690822542e90f1c47f06506509e15c6904d2541bc7f85112a1945d08f16a15c4a8aa08f1a46702911e1bc3284d0ba2541544a8ce3882e8651fc30c32c6906e0b43282e84d0de2a86b1e477))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_245 : ClosedState 88 238 (0x11002000000000000000000, 0x2000000000000000efe9790000000000000000) :=
(br 57
(k 6 14 0x5d082184328690ce4783685b0ba11c7108f1340443ec4d0da3b86d84d10a2f83785f254334478238511a47085b1ac35c36838a4225463)
x89_h4_4_244)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_246 : ClosedState 88 238 (0x11002000000000000000000, 0x2000000000000000efe9710000000000000000) :=
(br 67
(k 6 14 0x2c8938951a4388790951bc49c388951544286f8691de1642a87117c1840b4690831c43ca1e07a1243385b0791bc3088547c4646081105a0ec2b8eb20e3683690f1cc0e63884707117c7f)
x89_h4_4_245)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_247 : ClosedState 88 238 (0x11002000000000000000000, 0x2000000000000000efe9610000000000000000) :=
(br 68
(k 7 18 0xa29296e08208c1b84b07e154670491bc19c3586f13c2f42284720a174571050e719c358288e22f84a90d08e15c828670de3182885d1f62d819c4f0ae17c6b86b8831bc6d0390470b6358511f6254730198790de3689507912a26855055174770cd20e0920fc2f8f11b427836a1a4381e41684b48c3345f0e60aa2150505f0e61942e8d743c1142a84d21c8f)
x89_h4_4_246)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_248 : ClosedState 88 238 (0x11002000000000000000000, 0x2000000000000000efe9600000000000000000) :=
(br 64
(k 7 18 0x3f20c0ca14c198d235c3d84123c20c7d89e18635c3484911e14c670210b60cc4184f0c64145f04788217c2d82385709e17c318d23585b85b0be23c6b82a8830b623c670450b6358478c644823c8901e4441946708911e2583f10511e2f85d1c43d416c5302688548c238be12c1a46b0e221a1b44791243813c4d08f0f2054551271740cc2786b11e328ee0d23d41c4328be0ba3b8411fc2242d85f0fe1c473)
x89_h4_4_247)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_249 : ClosedState 88 238 (0x11002000000000000000000, 0x2000000000000000efe9400000000000000000) :=
(br 69
(k 6 13 0x5920a5990d1120e63889508518a3442785912a4384a42c86b1ba778ff19c08e16c4a90e1445f02c9663144487112a3782544d0d20ba154791120d22242e8951ac7711f0c62047f)
x89_h4_4_248)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_250 : ClosedState 88 238 (0x11002000000000000000000, 0x2000000000000000efe9000000000000000000) :=
(br 70
(k 8 18 0x18414c3d8ca0f620c4f0650f62b8668651c22e81948f0ae2d813c7711e1844087b08116c5f06591b1dc20c479021ec2f8ce0a610c2d84f06e12a20c670ae17c6d05d0ce06a19c5b06708916c4709a1643348783308e3b8f20550f2174478ee15c2786704f1a62f8c618e4541585b08113c4785f1ac1948882a8d720a3944905b17c6f04911b11e4183284133420c4704b0ca2d81b8de0590ca255291a218c478c309516c5f1fc23c224cd0de16c1dc4708f1341dc650be05f3d42d86f07e4a86305b1ac730b311e1cc23c4181d06617c6b08f134850770ff0ce2683d87716434c658be1ac8b)
x89_h4_4_249)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_251 : ClosedState 88 238 (0x11002000000000000000000, 0x2000000000000000efe8000000000000000000) :=
(br 72
(k 7 16 0x591065b8418ae092234670df23e0ec5d8ff08d0ce1547b08d13c770338570a20f69196620c1ec888991dc5f0d607e3747384f0be18c2291216c2242e82e86b11a20c490da0ae194398be3784242a86747c878338da4386e84511a1747f03386f2242f88718a1ac8b)
x89_h4_4_250)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_252 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efeb59d000000000000000) :=
(br 58
(k 5 11 0xdc4181b9c28e90d0b32460ac7708e15c228228ce25246c8683709512c6f)
(k 8 17 0x8a388388732544944704510a4782e8ee1321ec5901c8f60721349904d0ba238be08a17c2784705f0ee1ec2a8732644a8c208f2145707704f07e15c3304b09a1ec2b87a12a12a928f521a2886491e07e08a3885305108a4785f0ae428d212a184334238e21642fc478be0e24c88e85f0ae0a2478d23184942686125417c3890a15c3183885f0ae348b609a2543089085912a134478d21c423c6305f1c21cc1985b2642643908f15c6708523e0ee23c99047a4a3482290511e1dc5703708e13c2b85f10a254631ac09a2f86b1921ea3141648f05917c4644d1a40aa2186b0ba0962285f1c40f42c8358762322685705709a3984b25417c3486592a16c6108f1ca2ec4a83b0e615c15c478731a4839320451c44783092a264671bc08a3888f04790a1c4228950be3782883507a0de4644509917c6903b88f1a42f8c20721844b0428be1845704790a1841147103f0be4746918c83))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_253 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efeb59c000000000000000) :=
(br 60
(k 6 11 0xcf0de3883983f1ac4181d82d0a620c470ae17620c5f02e8e21ec2986905d34414c42896478134570e21743187b0b6444590419320b22b84c8d61a477)
x89_h4_4_252)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_254 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efeb49c000000000000000) :=
(br 68
(k 7 14 0x13c3397a0aa14c2c8671ec2b88e8470ae19c258c61074942b8670ee12c5d0738770a61ad1f20e2f808cbd03d97a254731ba12c2e85f20e3782e8570ea47c2f877334254144630de1c43c81e8dd0de14c2149517d0d06686b1bc1bc630ba1ec8f11d0590ce23c3aa1a2545b)
x89_h4_4_253)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_255 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efeb498000000000000000) :=
(br 62
(k 6 11 0x3ac2185f05a0ec0b41d88f08f08e2f8f610506e0fc7305a3a81d81987923c6901c80b0661e47318c03423c878330b6108411250ea2546115c49483)
x89_h4_4_254)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_256 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efea498000000000000000) :=
(br 72
(k 7 16 0x890a62544782e87b112254730ee17c418278450be2b83d89509515c2a85d19c09a255251ea434630350b24644184a8c61346910d1aa1cc2282291211e2245d1bc23c2f8570ce1dc4a8d612a4a41a8470339122686b0ee3a82386705a0ec2787711e23e2f84508f08a17c5708f18c7d)
x89_h4_4_255)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_257 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efea490000000000000000) :=
(br 63
(k 7 14 0x5b0de2e83512707a3c83c85f1c41e42082e8f717c9908f2524944c88a0ba0ba2291f10f0ce1dc938e23489288f0f6224658710ba1dc4c9112540ba068b51273341e92205a2541b89109114c1142c8a23a89281d8ea18c0e4788d21ac7d)
x89_h4_4_256)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_258 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efea410000000000000000) :=
(br 67
(k 6 17 0x148351dc0aa308228ea12c868e219a2383b824a4a12c4d10d09a3c46a8c50e63782284d1640923784b17c3a42c88d8731c46b085254474869a217a3144a8fe0d63542f8952440b47d)
x89_h4_4_257)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_259 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efea400000000000000000) :=
(br 64
(k 7 19 0x6e07b2dc67a4a08a2781147d0e22246702296e33c570c91223782291e045134258530ae13c308228ce418630910fa2fc2388323a1bc5f08908a17c298b60b749c17c4888923c278478ce3586786f04911c2282b1d41140a45f05f1da2688f2144642f88309606a318f20be08a4342f8431c43587d21c07a9390f22e1141ac488ba1d47f)
x89_h4_4_258)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_260 : ClosedState 88 238 (0x11000200000000000000000, 0x2000000000000000efea000000000000000000) :=
(br 70
(k 7 19 0x550de3a9210c214c2c84d0870de1f4868861ac1f43b86b10e2545f03a8ce1ec4385a04f0ce3e87704309e3582292a1222f8e60ea43432c2d1fc1fe33c338871f43b85f12510e3d46592a1ac570770a61041dc350b212a21c2989a12a21c5f1240fc0ec7f08e13c2b82547f17c2546f05312a2f4771ea0be339060d120c7486b04d0d62f90a03709e19c678fa0c61843784120c2f83e89a1ac81)
x89_h4_4_259)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_261 : ClosedState 88 238 (0x11000800000000000000000, 0x2000000000000000efeb370080000000000000) :=
(br 70
(k 7 18 0xfe1044a87d10e2d83c8288e615c5309207916c2b84f10e2689083d0450f22d83d8530f2258aa0430a63c8770aa2c83d8731b20f226877174394398be09e0551ec7484f02417c3989a12a0f4450fe3081584b1b61dc2885d18c44c14c4b20a164650870fa10e1f4730be17467043a123348e8808aa20a1ec3b8ca2546b)
(k 8 18 0x1fc2d86707325410c3587a12a1cc6305a0512643183d08e2284d09382d2641cc9509a2c8928399321ac0dc770730be3347b1940860e44a8f615c1c44b125096288670731ac494770c62a8329230e61344a8398510ee2a87a90917c6102383d0ca0dc1884307213c990308a613c1b8310860e47b0258432642b8391543383084f0ce318fa04b0344c8950e616c1cc729090c614c3b86b1540cc328fa19c5d0bd05b8e20cc258db05f1b60cc6526412c2d8530aa3bc1e8ba1111549182d06a1747b1e42f42dc6522a0ca1ac4b0c60c61ac3984f08e1dc26867077154590318ca0d62a87722e1f47b12909614c3988b8f61ac5d0510731943d92a08218c3384b08e0f4611a41cc13c4d0ce1e408e388791842dc551131a42f4590630c219c2d87189e1641840a41ea363d8fa25487))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_262 : ClosedState 88 238 (0x11000800000000000000000, 0x2000000000000000efeb370000000000000000) :=
(br 55
(k 7 17 0x6d83585309609a1b60985903a1dc5507a3c82186b1320f41244d1c40cc258218471c4450cb0f60f46904510e0f4611170d61e21ac490e619c308ca0b61ec3c83d8ae114348650ce3e82ec77226324148430431ac21c6103f0a61548e86b1ec8d00d0770d23c8650ce2e8658670e617c95)
x89_h4_4_261)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_263 : ClosedState 88 238 (0x11000800000000000000000, 0x2000000000000000efeb350000000000000000) :=
(br 65
(k 7 14 0x1ec4392a47c25469039932334348c206a3883882f8c20c23489a0e54741e86b0ae0e63889912a1ea1842785f134651290861ec4383fa364241a84f11324a0e4611f40fe1951b10309a728dd0653dc1bc3284f4248d09905723421c690c61bc670438ae0e41f8510661a41943585310e2581a4258610d6328351ec79)
x89_h4_4_262)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_264 : ClosedState 88 238 (0x11000800000000000000000, 0x2000000000000000efeb310000000000000000) :=
(br 66
(k 7 17 0x370aa1f41ac3988211c2983883319410c8885b0e625809a949212cc3e42a8e616c3584f21c1f47585f0a61ac438ae1c60946d84aa2e21a19c390ae1ac630218671f4258550be1cc5d1290a61cc1c84b0c60e612c6b1a432c378570c60c615c711dc1ea3246b8d21441f45d1fc3d43f8570c639c678db08742c17d0d06b0a642c2f8ca46815d2518a34439c4b0470963187885f23483)
x89_h4_4_263)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_265 : ClosedState 88 238 (0x11000800000000000000000, 0x2000000000000000efea310000000000000000) :=
(br 72
(k 7 15 0x4c8ca0b2424428d2252434848c61ac0ac770730ba1ac430cb0b61ac5d8831bc144184819ca1ac3483d1ec3ac7d0fe0d20520fc4186b0d22681e8951842c90e20221c26434a3a3742144d0870f41bc5d0631f4550870d61542e8950d21bc67)
x89_h4_4_264)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_266 : ClosedState 88 238 (0x11000800000000000000000, 0x2000000000000000efea300000000000000000) :=
(br 64
(k 7 20 0x948748850770966091b0620ca12c5516c1d84302d9920a41e85f16a122328a605649c3285f1ec42404c278a61f46305b07b1742682185b10a1dc278ca0563185f2340d42782447b1542f8328ee1a4318c20d709618c199221a43e85f11a338318c90330c64251d20211a208671bc46c1a8430be1ec488671ac05f194cd1d604b404550d21ec790330e21f41bc3c96618c7986b21c08214c7d11a13418c1ed1719411c3e8870963882187b3cc83)
x89_h4_4_265)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_267 : ClosedState 88 238 (0x11000800000000000000000, 0x2000000000000000efea200000000000000000) :=
(br 68
(k 7 16 0x3581f5270f23d82b87b0430a61ac3996e0fe19c398570f68887a9b612c32c5f2344941ec7111a3182d8650531f4488d71740e63c9270ca1ec1486b1290d61ecef1ae1442e9070291ba39c8287d2346f03987b2162cd230450aa3884d16e438114d70671f42590506709616c650670c616c3b8651544144686b86f0b63e8be21c81)
x89_h4_4_266)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_268 : ClosedState 88 238 (0x11000080000000000000000, 0x2000000000000000efeaa10000000000000000) :=
(br 72
(k 7 20 0x6d1b21d43085b07b1ee3947704aa4a4545305b0690c21d47b17c1dc4a8b209a1646b09520c1ac4a8158ee1ca2f84318c17c2c86b1064682c9320be1ac41895424132928aa10612c3585912a3389191703a0a44181f84b2543583383d11a254591bc37c1ac1e8531bc19cb712a4487f)
(k 8 17 0x1a8b30ee16614c4d0aa1b412c6a87b1c40aa134ed0962dc590590e21543486d1ac096768830e211c7d0c309633c12c7117c4282f83b8b21c43587d04d20c6f07b1fa4340e6238290669387e86720c2d8338711bc33c1c8fd0d60962f84f0de0532fc5a85f09e1bd0d2149508984d1dc16c338630c20b42b8fa40431c9481f8e615c6b0c70ee4a424857164216779250492dc1c84b17c2361f44c876044248731bc1326892506a0da13c3387b4642685920c3f42986703b2643b92a4685e85f0b216c2142f8428fa4c85f8b31921bc1ccfb2547a8378d239c7f02d87919c15c2f86b0b6248530f609a9284942987212c830e20f65b80a51b0a23ac144418490a62f84d03d045124268e20a2234770b623e358de25489))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_269 : ClosedState 88 238 (0x11000020000000000000000, 0x2000000000000000efeba90000000000000000) :=
(br 70
(k 7 15 0x4a8c21b42d87f07f07a1fa3684f0b61f83f8258950c62f86f0950ca134398ee8d81343b8894a40fc818fa2f5110f508e13c2b81d8571dc350318770ea3f83a8650d6398738c2096164318b64c8258410ae0cc2c8750c609a2243a8631bc490a61ba3442f8448511cc3191919c1b46982b8b60ae3083709e0be2642d9190c6338431ec0e66881c8573d42f8328734643442785f13485)
(k 8 21 0xe42584f18c2dc5b04d07a114428be19c092268d20be218778ff0f22b81a84509e17c610bd0be328428bf1ac096878650b61a4218671c447c3b90f1cc12c3b85f1d43f43d9150ce3e8168428921fe2f8430433ac7f0948222ec3584d07d18c388de09e0c221436a1246c608470ae1ba3b88d8f90621ac3a8be0ea3bc308731bc1ec2b8470731bc16c39839a362f8fa10c18c7786b1170c68d8fe0ca0f62f87319c950b70ee11c278258be0ee0b619c3f08e13c494258fe05a1b44a84d0ea2f8c62360ee6589083b0462881908212c35c8e8e208e2f82787f1ac6f01b87930c1687f8191c216c5f05b0e22082785b12c7b07523e1cc5f88785b0f61cc7115c89))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_270 : ClosedState 88 238 (0x11000020000000000000000, 0x2000000000000000efeaa90000000000000000) :=
(br 72
(k 7 17 0x1fc4b0b60730ca8c83087f0360e52506612c3fc572640fe6186e857164258d21aa1b46f03796e31c3f8c61ca31c7b85b0e518c7b04907f18c848908191bc1142d8ae4486e8632324243d91a2522188c88925242c358990760994a40c8f618c1ac4689516c67)
x89_h4_4_269)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_271 : ClosedState 88 238 (0x11000000000000000000000, 0x2000000000000000efeaab8000000000000000) :=
(br 61
(k 8 16 0x7905f0ba1bc328960ca30c7505708e12437865164338298751cc1bc6684105b0de258428aa0a214c734a40ea5d86f05305a1d4734844641f90307a1a218c6b03f0aa298fa0552241743a8ee1943585b8fa0f239817cf916e4641985111b0aa3983c8a618e1cc754941e42f4c107a0be2982f8d69482dc248ca1042f90a4683a85b0de10c358928aa0ea258358750ce10c690cf0721643a86b17c1bc7303ba260ae10c5d0d22263a8fa05d0ea8e86f0e616c890c108616e1bd1b05516e3391a4a83c88d1a61a612c399761a61cc3e85b0de0de1543e8d32cd212640d2254510b615446844844a325b84486300907518c3088911a59a4a2ec17c2b80d48491)
(k 8 14 0x17c3286687d224928658e510a4881bc7d1221b4990e705f4442985d1ea0c649c9910a4681cd1b17617c37c908790be15c18c732240963281f48518c0c6428be15c9506326426471011096224318732441643888d8bb23412c2c8632447f81f4378c60fa39853122449660e21bc2e8134cb04d14c2485d0aa1ac19485234324258670532324285f2440368d8610961ac4887126415c1f46b05f13416c3c87d08518c2c9321c409615d251ba1cc8c90d0570e63e9120222242d863244b74a477))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_272 : ClosedState 88 238 (0x11000000000000000000000, 0x2000000000000000efeaab0000000000000000) :=
(br 63
(k 8 17 0x730ee1ed1f0790ce0f44945f0822882385a3ec2284b05f879474758cd0ca1f42385b0cd082378ba24a1bc2583ec3e8be16c378ba3182d85103590a16c5d0850e617c7a82f84316c7b11305f1443281ed1b0862d82d84b0e23b8ea0570fa429190f60ca1cc5d0ea05f4643a8ee0fc2d8c60ba16618c2586b19616d2506d1d46f03a8be104258ce4a835c339121fe2f8590d61944a8428953841ac15cb33342386e88912a12a9291124219c3c8b60e612c208de0ea0ee91815d250ee3a4868a60f219c5e8d60dc1c88e86b0de8f8fa468398238fa334378690d60860e212a5d8f621e2d83e8d68e83e43e8be3748a8388e6929320430c61ac1ac7b4a491)
x89_h4_4_271)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_273 : ClosedState 88 238 (0x11000000000000000000000, 0x2000000000000000efeaa90000000000000000) :=
(br 65
x89_h4_4_270
x89_h4_4_272)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_274 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffb80fd2a0000000000000) :=
(br 56
(k 7 14 0x7d82f85743c0bc258ba06e8091a09a23c2b81507e2886903f0f42cc6986911c20217c6b91a49811cb525412623d1524217c368908aa0761e89188611e308ca1b216648c3b86323c17c9308f09e2ec8089222c4a8498751a45b)
(k 8 19 0x2346310d06a134498468e11262b8511742d4468c20aa1042e8611222d812cb708e13c1d46707515c0823388f15409e2e82684711e2a87516c0aa158c64a8488490c206123c8d02e91e2545104aa4e234630708490c20b48f12a1042a8b6298035244248411542384d12a2b846833072104238ce24e2546308d1e215c5b12716a08e12c8d17449c2d8c23b88584788d09c0ce5a8c90ea4a8898f509516c4684a8ea1f82a8918951d44682388d174308ae2f89483b8570ce0ce2f81d857154950490be1548f01c85f48c9305f0ce10c478498c308215c3188f154510498f51721450f0b648c611943845c8898821441dc298610a209e19c4116c1dc2484111c14c4589a1224982d8e10c210414495126328da1d208e24c951661162548f0678c707e4549511e19c510be04111c1784f0ce17c5b05f0ee0ec1242585f0b60f49319469))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_275 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffb80fd220000000000000) :=
(br 55
(k 6 13 0x488ba1842a8690e51923b80c8550963947104d0e20e23488e2023943b846896298648be08f2446492a1223382f88f0aa11e4a86906924c65)
x89_h4_4_274)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_276 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffa80fd220000000000000) :=
(br 76
(k 6 11 0xde0a21842a8691a21d48f0d724e11c2d86f1263b81dc4783712423c7508f1261bc691941bc48c478ca2f811c13d110ae1bc4781a0ac71)
x89_h4_4_275)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_277 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffa80fd200000000000000) :=
(br 53
(k 7 14 0x8b8770e218413d2907122e3ac208198a215c8f1151e21543682f8650e21bc3b8c20ca0983486113c0a213c46a4611c6724c09a498bb1d223c910479b60540ec3b8ae3c4368788690da13c9309119c9504786f1446d86d8d21222f86d0ce90899)
x89_h4_4_276)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_278 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffa80fd000000000000000) :=
(br 57
(k 6 14 0x12711a16c1846f05111c2542089324a2691e11e0444a8a615c3381448d0571d423c5d0752540c41d88b1845f05a89523c2545f0ae3884785f0ce19e2b93206919a18c2545523c24c6f08d12a0ec498be19c65)
x89_h4_4_277)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_279 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffa80f5000000000000000) :=
(br 63
(k 7 14 0x47823c7d9d638437a520ce11e898f50a68882588f12a2450d0498ca44c378358ce8c84982f86b0ca23d1b0f50ca33a4e12a49c2545f1270da358710a60721c4248730d23285e8de92828823c551941445308e246208910911ac24c5b86b17c8d04108e12a1442a87523c2987110f17c8b0730b61a423c710be1ac99)
x89_h4_4_278)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_280 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffa80f4000000000000000) :=
(br 60
(k 7 12 0x48c6487f3442e44d23c2ec6b8d909905b23d0506f0f424c5307e09648c168fe3881a84789a11e3882b8711fc5f08786923c4c85707e19c3f84c8be3280a8310d20fc3443a81507e2b84d01a84b2e43486f1224984c8931946b)
x89_h4_4_279)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_281 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffa80b4000000000000000) :=
(br 66
(k 7 16 0x9182b85f0671760cc6b8e507a598ca2263d444c1c8d303e0cc2385119411c3388b0a2348778471ae2d8348de4a84a84a8be2684a8a613220a4982384d0ca1bc1985749419c788570be2652112a1fc6b05f1ae2541243089916c0ec3389919477)
x89_h4_4_280)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_282 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffa80a4000000000000000) :=
(br 64
(k 6 10 0x670531a611c34c2d85744c7a86f2543343484688e0e61a45b0de3880c65ba0e0ec3386689124c770fb07709e3644a9260823386d0950ec6b)
x89_h4_4_281)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_283 : ClosedState 88 238 (0x10040002000000000000000, 0x2000000000000000ffa80a0000000000000000) :=
(br 62
(k 8 16 0x2c198470a216c1ac2b8be1bc1ac651030d22ec648fb1661bc1bc2f8ca9485a82908e44c1e8898b61448b0948950c622c5f09e0bc09a1945f09e3b86f48407a938290de11c11cf503f06109a1c41b85317c3788b16c8103f0aa25416c328954446c90323c06b1543681109a48871071084194410c211617c238a20be1dc6b84f11e0f413c4589a11c22c711a43ec8124c19410c2984f08e19c4582786312a19c458b63484101505a15c414458930de2f8a20821ac278650ee35c3388b184850478de16c2389492114411e3a85f19499)
x89_h4_4_282)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_284 : ClosedState 88 238 (0x10040080000000000000000, 0x2000000000000000ffb823f002300000000000) :=
(br 55
(k 6 14 0x1e85523c6085c90a0622544783f10c1dc328218be2543b06900924c4a84a9e212625491125086288d612c4046986b06b144530910c21a23284f0da254730d30951b47505f0ee14c3591a0510c22448f12a1a467)
(k 8 18 0x8612c1e62584a80b24c6705109a15430842855254730478ea34c3988512629809c2492324c1d85100592630c670bb1a630c750511a2398244670ae1242889314c6504709508e12a328e605f0c21243992a31c2546708f13c9312321202634c278731941944703288512249873144530850920fc19c5f10c6912106603f11e46c6102b2361340b8d21949308d8c21544685710a1944a8e60824544789314c7709509a12a2981590a2444781847306222823c6108f1a44886510a134930771a224d1d06912223c248ae2361a4208910ec24409d1d0490ec430550930a6464951a208e228a21862547984919c0c40e8688762541a42a8471145f03b83b1042b8670c217c2891a3582584a8e60922542545f0d21449307309124c288498ce3281dd1b12207e3084912612223467123126124511ac6d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_285 : ClosedState 88 238 (0x10040080000000000000000, 0x2000000000000000ffb823e002300000000000) :=
(br 60
(k 6 11 0x2b86909314c2882985709619cd11ba08a2f42483b1342786c8248d214c258ee09614c0d47717c3ac6784b05717c3b8258da1cc65)
x89_h4_4_284)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_286 : ClosedState 88 238 (0x10040080000000000000000, 0x2000000000000000ffa823e002300000000000) :=
(br 76
(k 6 11 0x610ae09a3385504d1a41262284f03a1cc1d8ca22a13c5f0930861cc238da06d0d21343284b24c298688e63b8074858452f41d8770931b46b)
x89_h4_4_285)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_287 : ClosedState 88 238 (0x10040080000000000000000, 0x2000000000000000ffa823e000300000000000) :=
(br 49
(k 7 11 0x48851126184374208511a41a43c86d17c1a4468850f21547703483d2fc46c0984f08e4789117232823c4985613c1b8670ca2988e90923223e9084511b1222646d0530ca498348611221948f0dd0ca3b8d60961841ac36a320d244c770e623e17c3b83708a3283b8690ca2983287315c95)
x89_h4_4_286)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_288 : ClosedState 88 238 (0x10040080000000000000000, 0x2000000000000000ffa823e000100000000000) :=
(br 45
(k 7 16 0xce1e40e8d10920a434823c91026182248248c2328498d70d20d24791d06d1265f8be0aa15c1489a04910a45c6505f1a22342187323c5c88e0e62442443c8612ec244551dc19c8089306923c23c730911945311510b1146881a43288a31c1311f122194310931a248c2287611a07c1f8651b426426525122124771ac1a4338730450ae1cc308ee3841b41f8490ce23c8d85719423c4983d14c9506b0570ce328308ee0ee2986984725475)
x89_h4_4_287)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_289 : ClosedState 88 238 (0x10040080000000000000000, 0x2000000000000000ffa803e000100000000000) :=
(br 69
(k 7 14 0x1924244986a3ec1481a87610a23444c4c8c210a2344f02911a2a820861132154488b61720fc4c849082348ee1ba2643d4b91960741dc350613443443392a086254851ac10a234488d60da41c9506b0860f4378511a44d09908a1541dc6d0a20d61b449099134471190d20ce1a48c86d4741b5110ed0aa1a4771a22260fc6392318619c9517c0d21cc910730d6264468ce12c11a918330963cc7509517c53)
x89_h4_4_288)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_290 : ClosedState 88 238 (0x10040080000000000000000, 0x2000000000000000ffa803e000000000000000) :=
(br 44
(k 8 19 0x17618437a4212c398478170863482386f1dc2988e8114f11bc1e85103a3585b88f0530ee8d8d10922d847824a3a0f42444d0ae49834824c6f0d21442d91e126358778c717c3b93212a1261846f0d22642f8258951ac3b8c604c8aa07515075114498570cb0e6044498994743044986d1246505103f1263285b05b07614c4a8de23a16c6319c1cc8c82907e2322446505714c3b8f20530aa4786d04b17c3b82585b0a63284c88f067484749011ac8d07317211c4a85309517c44c348990522347703d0de454468752fc8b)
x89_h4_4_289)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_291 : ClosedState 88 238 (0x10040080000000000000000, 0x2000000000000000ffa8036000000000000000) :=
(br 63
(k 7 12 0x368910511bc398298ea21418c2086d0e61d5191a209105a0a5230750512144892a2f8858eb122126214698b605f254488c60ae24c2884714c0a4238910a2398ca06705b194b906f2321141d8572542384a8a612a22c5f16405f0da4c8c11d211c42a3a0863a51924a2546b)
x89_h4_4_290)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_292 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffac0d6c00a00000000000) :=
(br 48
(k 6 11 0x11108691a02a4c8ce0962386f08b11a1bc4f02286f1161cc6709e23c5109118614c570c108f1ac630710ce4441e8c109911e2984784f46c93)
(k 8 19 0x3bc2087287e05a14c3282384d1ac3680fc910323391a1191723a49102d064208ba08e87907e3386d2440c83887f11e2343286e104390218329261748f06d0920da2c8711fc07e4989e0e21b44712c0ce4682082d0d649823c930ba3f88a04b0922e85902d1221643c87109a338248ca03345c938651ac9907a86d0ca4689087a85d334329323981327a8651ca1c47f07e08d0ca7a89e08611c4888da1e24c24c491fa3388f14423424c468f33344c84889219a24c4c8491ac5704783123626424a461d21b42c8492440c83288d0a62643882884d0861c48f12c354188f51ce398de0e60965a82506a122071054510b216a36a2a3541442e8591148b0f91ea2d49381349144c6182687946419c2442b1262081fc910dc0299962e8fe264458371220da134388de0ba0d47389e25823c3f12309a3785711444c2e89109e23c208898ae3282586b11c63))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_293 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffac0d6c00200000000000) :=
(br 47
(k 6 14 0x1ea44c488498670ba9488f0ca11e2b86f0490da1222c87e3cc28830c898ba144368478ca244798c60a20c646c3584b19622c5906f0e718c4d0471843fc258ca1d61fc458613cc990739320fe244631fe42c79)
x89_h4_4_292)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_294 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffac0d6c00000000000000) :=
(br 45
(k 5 11 0x5a1c60742488f2441fc858d30c2258488820964c8229160922224687a8610f21949917c17473)
x89_h4_4_293)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_295 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffac0d6800000000000000) :=
(br 58
(k 6 13 0x650de468819321fc1fc5b04789e1fc378468be06f04e9383f1ccb51091321bd1520e0de1c46e9aa0e617c1a86f11c0346d81b1761b61f83b09607e0b45b0d62b81fcb90961cc8b)
x89_h4_4_294)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_296 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffac0d6000000000000000) :=
(br 59
(k 6 11 0x458570e719e15c8d02989606416835d231042f8ea08a1845f8bb07517c6304b12214c388de1221843883988d22c5991b2643bc4c8711760ec2644b0b546c2444c91b17c93)
x89_h4_4_295)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_297 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffac096000000000000000) :=
(br 66
(k 7 17 0x24607e11c14cf709e15c0f27a88f0de3386e11e1341bc7112c05d46423c4b1d40ae3a849132358671040f23381d0751bc268571cc0d43a81d09a11e258570511323782685111e318be1a612c3988f16c2fc4c84789610414c158d308f18c5f0e632813c2b86f12c1b8730479722281f85711e0a2264478de0a2318be4581684b05313218c5f0e63b88e89905a10434c4c89623a18c5f24c1142887a8931041c84906f1c47f)
x89_h4_4_296)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_298 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffa8096000000000000000) :=
(br 74
(k 7 14 0x7f0ce0fc910c20e619c3f84b1640e411c3f8b211e2f86124c17a194369221344288f89111e1dc498c20fc17c591bc24c2485908e1845708f0be21423d1906f1267a8470ae126338fd1441145c8458491041683712608e1dc4b06f11e24c5f18c0ba14c3288208e288730b2184378630be30c75)
x89_h4_4_297)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_299 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffa8092000000000000000) :=
(br 62
(k 6 9 0x46c3886112219c2443087105107e2145f19a4980a42399a12c18c2387f17c199321260fc4284289917c6f03708e15c8a84c8b60fc75)
x89_h4_4_298)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_300 : ClosedState 88 238 (0x10040020000000000000000, 0x2000000000000000ffa8082000000000000000) :=
(br 64
(k 7 17 0xdd1ea3b82e88d07e124388ae11c1dc7a89e0731228d8490e237842cf50ea3cc748d117c0a62446f0be11c278da0ae0ae8a8fd0711bc6b03f0ee0e61481106a1c48c82448b0922082388d17c670d30d30e61dc390f5122318470753f49505306d30442c3b82b08e338d50d618c389260910e6858711a622c0fc2689517c5b04707e17c4341f85b19c0c41f8de3d47d)
x89_h4_4_299)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_301 : ClosedState 88 238 (0x10040010000000000000000, 0x2000000000000000ffa80aa080000000000000) :=
(br 69
(k 6 12 0x3487303743c5d83f09e1030d2338470ae0fc07611d250ce278fa0ce13c5303888e08e3e85711b13c40c11a92832124671ac21e1c48e9664345f8630b70c62fc278d606e13c2b8ea2c87a86886a07e268570fa18c5f)
(k 8 18 0x414428951011220ce16c468b20e60fc10a2b8428b60fc610a613c42c672549306e8d11052540d42aa524984b0670aa14c2e85b0e624e0540f8471a44108d8bb05a0dc2a92614c218298d11cc2d84b1647707706707a0fc238570a60e62d92638813419c690cb164258ee1262384f039a4e3ac8484714c0e2498928ee14c1f81f8530e2268690ce2b807e5b9261dc2786716c7d0590fa2544a40e29296e254770d108e2f40b623442866474710bd09e4a8278fa2522443e8b2498be01c8371640e8351dc4a4498e22322682449314c24c268618911645f0898ee07e13c2f87708e1c4931f410a1c4699260ce1cc3b8b64a8c624a2143389502c8734942543491d2142984f08512a2f82d8731c44942c85b1222545d04711a1c44a8ce4983d42096e0ba12211c6724c4941f8530ce3e8951dc6b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_302 : ClosedState 88 238 (0x10040010000000000000000, 0x2000000000000000ffa80aa000000000000000) :=
(br 55
(k 5 9 0x4944883a8349663442fcbb1922448b12a05f0b21f44a88b4a473)
x89_h4_4_301)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_303 : ClosedState 88 238 (0x10040010000000000000000, 0x2000000000000000ffa80a2000000000000000) :=
(br 63
(k 7 14 0x7112a34c2b839a4e0ee42c2fcd106b2341a4238da9483685b0ce9283583583986b2dd251141dc4689107924e928a60732541d8470911ac388de0592542f8530ce0ce2546b05f1c5190450392549481a85d0ce2f86d07914c36c7124c1149284a8571268c8530530e23790a0e2244648175250e23585305717c8b)
x89_h4_4_302)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_304 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffb84f33e0000000000000) :=
(br 62
(k 7 14 0xaa0622d892847a322c853012c458ea14c499220e415c591dc2cc1d82892615c1c84509314c6505912615c1445317c1d46703d0b607223c650108410a648814c65164188ea11e15c658d506a14c5118c04c3a83b80e9963042b01f0b61443284723c3380c5250fc69)
(k 8 16 0x7e10c1482f08e16c2b82a91e09e22c2b85507e16c248a60ea24c494498498aa4a8114248411163a8930aa298ce1a614c0922b8aa0922e8ee0430a62e85b12a04f09611c8b0860aa2d8530763a83b85d15c5903909213c11428922056186254670a623c75023c65a322585308622c4942c9261dc5d0458561162485915c5f04988f4642d83902d8ea24c9106e1261d82c85115c11e498aa06e24c2a8a611f24c228530760a62885717c651190f50550ba8c8478ea0ec951190aa1d446c258ba2445902a8670b21751914c1ce2545d0ea0cc488be0b2174499271dc1dc4782e88f0a24880b89105e0ec3b86e1262a82891b0762f82a85f14c6518c17e3d45909107e05c2488891e1742184792632816447a461d8898cb0c622c19d270490ba4944791b1947703f11e1243388e0fb122928338451162485d0ae23c11e6591b0ae0ec6517c69))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_305 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffb84f33c0000000000000) :=
(br 53
(k 6 11 0x328450ee23e194208310ee92804c1584b4942e83289203a1948f1a43942a92506a08a3e8590ba2543244885d12a3288e88f1dc63)
x89_h4_4_304)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_306 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffb84f3380000000000000) :=
(br 54
(k 6 13 0x33a32033254218ea0b20cc2546b0a617c5d0ee0a20cc5700f8fa1642f8d21ae19c2c9260511aa8d8cb2220a84706309317c65)
x89_h4_4_305)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_307 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffb84f3300000000000000) :=
(br 55
(k 5 9 0x2441d86a1944741a4488ce0ec5908e0c116e8d82ea4a1246b03f0ce364498fa1260ea2a8190961f453)
x89_h4_4_306)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_308 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffb84f3200000000000000) :=
(br 56
(k 6 11 0x8f04f1165f91910d0ca10c8c8d20430d68c82888b12c3482551d0a22f82985b1945d1190be1dc16c690ca49824d191a21a424c550fb0a611c4b0ca3784988f23236c57)
x89_h4_4_307)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_309 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffb84f3000000000000000) :=
(br 57
(k 8 17 0x7e3285b0a61644946a91108e1ba478928b21dc6912724a0f48883f24c24e0f4690a223a23c7512a07a498ba0fa14c570178560841a4158211944a83287d1dc464498950b20b83f0771264644a8ba11e4a44a8571d4630fb08a1544a82982f1d4114918d20591146511b12a49a3e03e8a205432a360ee19434a120fa254931b40ac0744a8650da498571c42cc1d8470a61f4498de02b0a60cc750e20e42dc138651262e84788a2322882c851122254478c615c5f)
x89_h4_4_308)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_310 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffb80f3000000000000000) :=
(br 70
(k 8 17 0x1dc6e85b1d436823c770a62b8470930431264888f04f08e15c1d85b1541b85319424c2d87708e1b42984b1222e84983b09622c1dc5b06514c11c6d0930961dc458ba2c8124dd0ba14c2f42d89349424c5703523c0cc2d8571945f02499614423822c49996144590930160ec6503b23c0ec368510b222c5319c1dc728590be19424c570911261446718c0ee45c4883f0d42441d0511941dc2d83f0ca208d60b23a4358de1260ca24c910721b424c5d03f0a632c2e85714473)
x89_h4_4_309)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_311 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffa80f3000000000000000) :=
(br 76
(k 7 15 0x788730a606d0ba1a48b0a616c318731dc0ac5f8c7022388228d6096464458730d6116618be0e2246244db21605d0661a88d30c0d2288330b62346303911614ccf0ae08e0cc46a1a0748f08c88b1640a4488471a41dc3986f1742a83b8a61b41bc7111b1161c45f24c23c0a428a3619c3783486f0b614c4987748c7d)
x89_h4_4_310)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_312 : ClosedState 88 238 (0x10040008000000000000000, 0x2000000000000000ffa80f2000000000000000) :=
(br 60
(k 7 13 0xd10d41d82f01a9963ec770d10d112c530930de16613d190933442b8e20321b41b90b09116c24c2d8962c8388f322219c4782385107e23c2d8d215c4c8fa1962cc1d8488b61c41f42b8a62f80d4771f606a45c2e8a60570fa488b21962f8db18c1743a83f0cb1b6175250a608614c3707d19c244218930fa4782e88f0c615c5f0e232817c8f0a61bc3387108f2646b)
x89_h4_4_311)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_313 : ClosedState 88 238 (0x10040200000000000000000, 0x2000000000000000ffa80be540000000000000) :=
(br 57
(k 7 16 0x10a0822443088a10a1145f2340be2151f24c23c9905f1321323585311e2a87a8530be23c510930a223c5907705717c2988f0931645d08f05111e2c8530ee3482f82c8ba0cc278de1f20822f8470f5164630138ba0cc4783f0478ba2143389615c239130c90b22446f08f0de11c2445f08f0ce1bc5918c95)
(k 8 16 0x8f085041132308898611542143091d1922545b05711e11a4c8b20aa2e8ee08d134234611220c22445509210a2d44893212a184244e911e1264c8b209112a4989912323a4680a42089519c2488f1322a8a21d22544989104512a2c8ba35815c1f8d61640ae0fc6b0531dc8d0671ba4c830c6b1263d43b8ba2f82a81dc4a8aa6484c88f0c25d84985d0c20ec2388d0ee11e0bc2381f92a2a92209a184076154309222149512c3241289508f0f42589911a12a488618ba2f84c8479220d6278228771742cc1f92a2c81551d192244244950371222c8ce37806e12c238912546f08210a15c468f523a0aa244951ac2640b48e8d62c85311d11e12a164478de4445f18c1440ec26893254324488be11e2fc7a85b16409644c1b92a1ce2f90a14c0ae23c2f9721721744889a0744980982f1041740f8b224a2dc2e88f08f164950a63582988e88f24a0cc6b0b63184a86f0aa164898e91dc69))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_314 : ClosedState 88 238 (0x10040200000000000000000, 0x2000000000000000ffa80be440000000000000) :=
(br 56
(k 7 13 0x23a23c4a83ba3e16c9281590f22a08e13c3b86712c3988e8270d62f91a107154254690be164278de2320ac47c1d8962343981d85117c5d06708e354928c623a23a19c2d86f47c87810895434474238a216443c6b06f11a3192607e34412633a4a4346e86f0d61ba16c3788d18c99)
x89_h4_4_313)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_315 : ClosedState 88 238 (0x10040200000000000000000, 0x2000000000000000ffa80be040000000000000) :=
(br 58
(k 8 18 0xde3042e8610aa0991141bc3b8c20ac1bc5509e1442e91e042a4646c2e8821ba1bc3b9321322485c85d11e288d611e2ec2ecb90ba1ac688a606e3345c84b0aa14c178b209912c2986f0b613c2e81d8991ac1ac178b24747104f08d11e1dc610922442883b93210a144410ae2320ac4689908a358470910961c45319c3cc3b82d84f0ee388478bb0a22982783f11e1dc6b05309616c27857164690410d61c4238358a6164630671d61921bc1b98606710411c370b21c4510331a40d42c8fb07611c2987711e25823c5744c9504511d11e0746b06723a1ac4792a1d22545304516473)
x89_h4_4_314)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_316 : ClosedState 88 238 (0x10040200000000000000000, 0x2000000000000000ffa80be000000000000000) :=
(br 54
(k 7 14 0x410ba07e1442d8608288ea378138771742b87f8ce4a83fc4892a3cc5306311c1d42e8898770ae434690de1c60bc8d13221a4984d1641dc5c89101749c4a82b86f12a2c90717c1dc5f82f0b71322b8470470a249c6703e4742f8d61d60fc0dc7308e1ba0fc4a8468b62f8758ff15471)
x89_h4_4_315)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_317 : ClosedState 88 238 (0x10040200000000000000000, 0x2000000000000000ffa80ba000000000000000) :=
(br 62
(k 7 14 0x4886d1b20a2428530648950d69290d0ae4741ac8e90d13c24e0a525182444838ee0532fc5f24c11e19c239b24441643107e16c1049385906e12c7703f0ae358ea07a0cc2385b0a22324282889520e15c93042a4a17c498d6126144428a63187583724a30c2f82785f09519c3ba4e06e1ac2f87707e8980b8429aa0be888710a6498428c90ea19c7185316c69)
x89_h4_4_316)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_318 : ClosedState 88 238 (0x10040000800000000000000, 0x2000000000000000ffbc2fe000c00000000000) :=
(br 48
(k 5 12 0x494378949110e214c3383386f46c3192606349c898910d21263985323c244478630da19c6b0b61260dc79)
(k 8 19 0x2dc9086b0368a62dd290410ca1ac8f0bf11e19c590550491b4124478d616e4443388f1940ce1ac4791a0a4238650650d60cc45029066298b24987d8918da16e24c478aa08f2446508d0358a6114911645709108f1263281ac4b1262a8598931646f06b0aa44c11e2c8552342444684b06b1041b8ca31835c8f08f0ce2e46e92606b0c64782484324c1d8ca3484689320a126364d712508f47c7d8d611e1bc3183183f0d63ec3c44991e2583183f0dc0c8a60470c61ac9304b126478478ca3ec691e42dc25925242252484318cb23c154348e11de14c3786524c06e12c8d0de15c5b1c449446c1381ac36a4a2991a2361543591f24c4a44988f0fc0d61e48d1261541e43488f0fc450938d2234234550f23181ac349223ec388ae3987d87108f1270de0d6329225f818c8f0b66a82588d0d623c3b06e96e1646d12519c75))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_319 : ClosedState 88 238 (0x10040000800000000000000, 0x2000000000000000ffbc2fe000400000000000) :=
(br 47
(k 6 9 0x750ce0c6598690de928738338ca1fe1bc328c202e1bc710b50c62c9260c124c598368711262991a06324479)
x89_h4_4_318)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_320 : ClosedState 88 238 (0x10040000800000000000000, 0x2000000000000000ffbc2fe000000000000000) :=
(br 46
(k 5 9 0x2cc46c378468650e63192609624c2984689332c1a91e1263081543791a2d8498730c21a46b)
x89_h4_4_319)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_321 : ClosedState 88 238 (0x10040000800000000000000, 0x2000000000000000ffac2fe000000000000000) :=
(br 76
(k 6 10 0x1f8531723ec1264786311a1e43999624a052498498e51bc4786b8290e62c86546c11e488650f214c2f87316c244478478e61e43041a86d24c6b)
x89_h4_4_320)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_322 : ClosedState 88 238 (0x10040000800000000000000, 0x2000000000000000ffa82fe000000000000000) :=
(br 74
(k 6 10 0x49c298368ca1ac2f8339270ba1bc2b91e0da1243285d0fb1a4414338c208e1bc710691ac9308f1a20a4308910911bd1d)
x89_h4_4_321)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_323 : ClosedState 88 238 (0x10040000800000000000000, 0x2000000000000000ffa82be000000000000000) :=
(br 66
(k 6 11 0xcc19c2da1a12c2b815c4c8f10e65c8c60c2434258478c615c6504791a0ca318571c416e9292a1f60dc2f8de06b494e9)
x89_h4_4_322)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_324 : ClosedState 88 238 (0x10040000800000000000000, 0x2000000000000000ffa82ba000000000000000) :=
(br 62
(k 7 14 0x1661ac7d88f08216430816d1307324e3287918c0aa9284886a0668d83f0a60ca0e48f1230b217cef03697632c4888a4980cc3505a226228898630d62a8198631842085d91b06e14c591d40a65d91b1660c612c8f2521f623c278478c246c9302982b07e92913086358d207218c4991b0c91a43a8488b237812c1b8f206e414498ca0f218c5f0671cc99)
x89_h4_4_323)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_325 : ClosedState 88 238 (0x10040000200000000000000, 0x2000000000000000ffa82ba800000000000000) :=
(br 66
(k 6 13 0x348ce1343885312a0d63c82687d03497e1c43584d4944a8fd031a321d4d520a47819c3285712a138f910523a288430318951c41883287d144148be0be3792607d24c99)
(k 8 18 0x450be15c17c710f205d4941ac2fa364880c51103909e194188918aa4685e8291bc1bc2a8610551443f03f05f194378671960a6268ba0f90622a83087e3182386105a0aa378630ba2d81f88c89a1ba3285e8de18c6912909e1823185d1191a47123c1e4208610ba1a423c15436a4a19c2e86f1940ca4791d17219c1f8be24a1f61a44883f13c1a45d0da3581bc8f04f0de19c2e8ca11e1745f1190ce1746b1640c23186f8b207e15c6d1c4930338ea17c08e3a8630d216c1d434a2602b47c6f23c10c1f8308591bc23810c8f0de0fc2e89e15c3381f8670591745f24c951111ce0542d8f504a8390ca4792523a498498950951c42383f09317c338c60b624c5705f1bc7d05f0cf2441c4790de07a0cc4447685f194338928e20b66886305905f2f46f23c03a1948f12119c2b848c3885b23c888cb17c379260650b61bc479661b47c8931f499))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_326 : ClosedState 88 238 (0x10042000000000000000000, 0x2000000000000000ffa82baa00000000000000) :=
(br 62
(k 8 18 0x2544784f15c2185b8b634811c228ae09e4548f19423c55079057122928b204784e2b8db09a24a2d8c224a1941e8308691341841d8450ca2545714c26402448845072598d110511e13c7f8392542c8be06512a4781b89e0a62685705706e8e82593211e474488be3182b82b90a46c2783f08514c4c8428ef06a0fc688be3582b8278bf11d1223081b92a0fd2511b17c6d0691322444744c8be3786682386104b1e52524211e1bd190431a61844a83917c71)
(k 8 15 0xc24a8570a22645f23213223c4b03908d1844c8ce09619c46865009104249032262646b0910c60fc0ca2591e122122258a609a1681f8530630ce16c2d02e8674a4910ca09e16c3183f12c5901d11a10a4743708f24a258910912646b1e42342e8670f21641644aa320d611c2986512a23a11c358c21644c8aa2441442ec611321942e8950b22445f1bc21a8e83d0530d63284f06b11e13c5708b84d23c1945311511e358f210a1944a8de0950a22f84b06b1e4630950be338359221646907282b1825e86b84797a1943ca2a0de0dc30847a4a4843b08f0ae1ac3783a10a948258690ca3181f8570ce1bc0de618691ae4792a23223419c2d85a12c2a8691644141b86f01d07618c792644844788d06312a1644306e1090962348516c234671290b2254478c22f8e223a3045f8cb0650ce358598338d60ca298691e415c3384107e1542f8e22546d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_327 : ClosedState 88 238 (0x10040000000000000000000, 0x2000000000000000ffaa2bea10000000000000) :=
(br 53
(k 6 12 0x1221223289520648c1b22683f0551222d90303745c144488ae2546f04f12215c2448a9e231c2f8f217631c0fc5109e2646586703512a1545b0430c2268e21e21c418d1d1231042b83a85719c85)
(k 8 17 0x11a0ec4a81984b15c0662282b13c11c488be03f0ca4892314c32c8183118c4942081d08d0421444c8ae2a82a85d86324219c07c339b28f82485d0aa8184a8910321f82c86106e1540c85f1342345c895037174308550be2d8de07625412c3291a2644a48889e0fc0b42584909e0fc6304713448c2a8b615c48c6f06703f0b6888c205b09a4640d17409943c3787e0ce888630b62f8e201905a15c2444f07513215c5f10c23e194269861868183f04c986138960de244328661b22f41b83f123186268190be298488530be12c5b1e412c0284a8aa0641543a8710a22346302707e2544f0430962b8158410c218c1d45712a2988284b0aa1045b03184b20a3884109a15c6889519c0769184d12a19c1bc3a88d1c45f05b07e1442b8430de0a22f8218aa0de2583087914c1546319485))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_328 : ClosedState 88 238 (0x10040000000000000000000, 0x2000000000000000ffaa2baa10000000000000) :=
(br 62
(k 6 13 0xc42f83393215c16619d0324201c5d8de14c3542384f0ce15c630388670c64c85d8671bc2b89a0950ae1bd290fc0961bc9902b08a194630ae2d8109130720a20c4308c615c85)
x89_h4_4_327)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_329 : ClosedState 88 238 (0x10040000000000000000000, 0x2000000000000000ffaa2baa00000000000000) :=
(br 52
(k 7 16 0xc66491d2120b2288868950620dc308670a63e86484b0ae4348506304b21415c7d0be0fa2989919417a2445305712c228258ce0a62783b1e44a48492107612a298911bc18c428258de254308d604b1323283b0951bc358e20ce15c0ce2583b0a64286f05912a2f86b0e22e82e4148f21c43e8298de22e4c8630711ac5b)
x89_h4_4_328)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_330 : ClosedState 88 238 (0x10040000000000000000000, 0x2000000000000000ffa82baa00000000000000) :=
(br 73
x89_h4_4_326
x89_h4_4_329)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_331 : ClosedState 88 238 (0x10010002000000000000000, 0x2000000000000000ffea82c000000000000000) :=
(br 68
(k 6 9 0x3988d0918ce1bc278732ec33415d270cf4a40fc348de08e33cdd0714348b06789e2022341c8ce0fc254918be17e1a42f8de9080fc730ce0951cc3387713c3fc1552716c87)
(k 8 16 0xaa1bcc108d2143948a8550de3c8698792441bc2f8ce0ce1bc7308d0d614c1e4378be1941e4398e25d809a0a45f8470a21bcb305111a2d8ee04d0d21842aa521221bd230c60c20e45b17c0aa1d44685b0c6888b20791230de8881a0ac7122c09e0bc238b21342fc15d1d1c41d4650cf1ac1f87a8b90b21943587117c0e4238ed0b21ac6706b0e220a0e2939232cc1c48b0530b22d8de9087a8690aa1e42388a8790aa93813c7706d16432a463fc2fc428ff1ac4a43ec4686148c3b8390429161e42a8ae1ac5f06521a14c3b86b12c3881c8570d613417c359227690e0690be0bc2691619c1343590a0ea3983b816c8d0ee1d41ca2a0620e42a8be1cd230c70e62ec0de0e4b309a18c3887722c15c918390d643a4e07e1bc3a87702a8ae1bc1f8774551103d0471b417c5506d13c3d43590a0ae1d4734640ce18d1d08e0fc0e44589e3b40e4868510e23b45f48495))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_332 : ClosedState 88 238 (0x10010002000000000000000, 0x2000000000000000ffea02c000000000000000) :=
(br 71
(k 6 12 0xcb0de16a0f4058470590d22546f0eb1448b0fb0511121652710f48c3286e8651d4730310730be15434887222948f20d248c378c224e21c14c3482a92a918cb0734445b0790550c69186f0760822f81e87544491)
x89_h4_4_331)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_333 : ClosedState 88 238 (0x10010002000000000000000, 0x2000000000000000ffe802c000000000000000) :=
(br 73
(k 7 19 0x1542784d0ce1a413c288570aa1cc8904d0ce1cc5908b0da2986b0f51dc3888f06d0461c4254670e609e1cc3388f1a52103886b4a47903988f1246508f24e4a432c7118417e1dc8b08b1841844f0e619c1de9082106e1348517c1cc0b47789e11c1b83f07315c2f8670c10c21e48f16c0da3b82a8be1ac91)
x89_h4_4_332)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_334 : ClosedState 88 238 (0x10010002000000000000000, 0x2000000000000000ffe800c000000000000000) :=
(br 65
(k 7 13 0x4987749c8f88d1642888a8370863483dc34a4e3048d87b9222d824d1b2420ea7b84312211a69848929394610490931822ed2704a8923352309324411c948ed17c670650c60d417c248358ea145291e42540e8630e50d2948f504f18215c18c671ee918678951dc85)
x89_h4_4_333)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_335 : ClosedState 88 238 (0x10010002000000000000000, 0x2000000000000000ffe8008000000000000000) :=
(br 62
(k 6 11 0x1942d86f0d60e219cb30d10e216c930ee0e60e66091e18219c8301985b2140e4388da19c87016c63056154850da0ea17c2d8c11ee18c910c11cc45c3785519d29)
x89_h4_4_334)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_336 : ClosedState 88 238 (0x10010002000000000000000, 0x2000000000000000ffe8000000000000000000) :=
(br 63
(k 7 15 0x11f21e17c2b823cc70be0c48d02fa3a0cc7a847873016144590de0be1545b2540d48705605b0a22a9260921a4850710d6368658691ea16c428ea0671ca5c82f8790d6168110ae1cc21c388790da254c711f1de14c819111964584a87122e0941e83523c36c7f8711d410a1b43792a14c4787924d27)
x89_h4_4_335)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_337 : ClosedState 88 238 (0x10010008000000000000000, 0x2000000000000000ffeb1c6000200000000000) :=
(br 71
(k 7 12 0x10111a91817c1a8ba2542a86a85f1c41541a91a5e817c3487120c0fc418470be458088290e23981f8510aa174534541543c8710cf21636d1505711a1687221e39c3183b88d48c430928730721dcbd1d604e2541f83d0ae2788b22a03459)
(k 8 15 0x2224a81bc289ea42c6b0ee0510de338731c414c2f8330de3c89380b0a21e4378c60c705a0ec711231dc18e388771042e48a8a611c24a888b219a1a40c65ca462f8249230ee4646b22c42c4587502e9ea1d485a4a49c03d48c9291634c338e2045184348751271646302e8750be928f209548c8d20c0da2343a8469721e45f08e0f23b8378b722e124238670791dc6b11104b0aa5e88a8d21dc358e201109215c5d07a0b44687520c42c3b8f5096246318712551d09188d0f208a1b82d0c10a2348148e64189382e88d48c5c8d611c4341683c9060ec358730a617e1e46d1c42e43d42287520c48c174631ac2983c8e22f82320b5230ea3448307a49c2382f8a21060ac3185708e1c41697e0e6154238a60aa0fc2b8630461cc8d25521))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_338 : ClosedState 88 238 (0x10010008000000000000000, 0x2000000000000000ffeb1c6000000000000000) :=
(br 45
(k 7 12 0x2e82e8d61c42c835a4e0b21d5230228833d45f0c12461cc3a8ee0be48c531230c21dc4846b08e14c2f8638f11648d02e91d3d4468468c60aa2fc46a421162983988d15c1c4458ee4a8254bd22a0961a46e8a23c41a45f04685f2f4759150d42181f8e71648f)
x89_h4_4_337)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_339 : ClosedState 88 238 (0x10010008000000000000000, 0x2000000000000000ffea1c6000000000000000) :=
(br 72
(k 7 14 0xf20a25f88d08d1842e82288207620c2e87a8722329081d8290822886923c234939230ea3b82e86c8bd0ba418308751dc5307711e2388e88b11e11a298918751dc1143188f1045f0550f506e1dc2486148c1685d1ac1cc0dc4690623c338468111ac2341e8468831746308d06e48c7708d06331c0883917c22c0686718459)
x89_h4_4_338)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_340 : ClosedState 88 238 (0x10010008000000000000000, 0x2000000000000000ffe81c6000000000000000) :=
(br 73
(k 7 13 0x23c5f86922a1b41bc7308f3e41142a8951190e62885f1ba1741dc388591b5250b512a17c4184aa322fc2543d05514c3b85d8730e217c5d48c1149183d03d14c2e85502ba4e47c7f8be48817cbf1a249c375230950aa1749091514c5b)
x89_h4_4_339)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_341 : ClosedState 88 238 (0x10010008000000000000000, 0x2000000000000000ffe8186000000000000000) :=
(br 66
(k 6 11 0x6a60873086082288688510960c68c87325437c2d8ee0930924187714c2384348d0e64646b12103518c3b84112a17e778110bb0ee244658ea08d20c2984b0d616c618c224c5f)
x89_h4_4_340)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_342 : ClosedState 88 238 (0x10010008000000000000000, 0x2000000000000000ffe8182000000000000000) :=
(br 62
(k 7 15 0x4b0661ac2985a0f2234271ba1961443187115c08a6e9190f22348304f18e0e4318770b90a63a83a8772445f0d70be1ac298468ee3983747883346c8f0c110a1b49311f0b62141cd1718e10645c258331b68c81885b2340f42885d0da244468c1236154630850e216c468a60b614c750930d618c2f84b08611e2885d0de16c690d30b6122288931dd23)
x89_h4_4_341)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_343 : ClosedState 88 238 (0x10010008000000000000000, 0x2000000000000000ffe8102000000000000000) :=
(br 67
(k 7 18 0x1d8470de1042987309215c2d8670f118c0aa0bc3797e234208471841163085108a1543c8690d9222468be11508d2547a8c504a1b52316424e1b52303f0b64a84aa2e1e2354631ac14c3985512632c6c8152220fc19c2a8d2126208e20c61d63d41ca4613c7d07d22e1ac1c84703b0aa2f84a835a323d44684108e3089386b14c85)
x89_h4_4_342)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_344 : ClosedState 88 238 (0x10010008000000000000000, 0x2000000000000000ffe8002000000000000000) :=
(br 68
(k 8 14 0xb60cc2182888d20c3583185b1061c48790549c2d46e90b18e0dc0ae054199ea0645f0f502a2342888a1c52508590614c0dc8583d1cc11c468d61c4044398c68c80d65ba2e3f413c2d97e0a6168318ba11c14c1585b0c60c62f87325436c174691da08a1741e84a8ce3b45f20d2108319a0642f9030bf1a41f8818b612a3b82e8770be15d1108332c8b08b07d0d20ac2e8450920fa2f97a0a616d150b210c8f0210961641f49284524e1a42ca360d612d0908615430c670d734c87)
x89_h4_4_343)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_345 : ClosedState 88 238 (0x10010004000000000000000, 0x2000000000000000ffe802a000000000000000) :=
(br 57
(k 6 10 0x1f85b2445707919c3883786725419c3892521e04616c3aa460b64849523c024118488ae19c4a8ee0b6194388358792362141187149493)
(k 8 19 0xa618c310aa10c12c2f85713c1b814c15a5212c7901aa522dc9282988f0862789490a0be23c5b86324a47c791dc12c298630530c69283183308e10c2784b0a61547c82182b09e2f81d8330a612c650ae4290e0f239c9182983d2444a82342351b1ee4882290311e14c791dc12c08425a461648716c0be13c2ba46434218778b61de15c6886512c2389484722430c40c2188916c298ee3685c8218530c6468328b70761342f9121762144b05323618c9082d92210e1943c85f4a48f11905b0ca0b65ba5223c7719c3342d82451b2069482f84305621e4045d86508e3685b0b30da2242b86519c871ac2146685f066915304454854941bc1581506634c328430ba91817c3289e4241bc2b86d0ca0ec83a4233431c3b86f4549107924603c1e89186d1124386512311e1945f16c93))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_346 : ClosedState 88 238 (0x10010004000000000000000, 0x2000000000000000ffe800a000000000000000) :=
(br 65
(k 7 13 0x6e08617cc51aa1940dc15a2a13c17c3f5251e411e4687918211a4884888d17c5b0ff04512a919290911942345f0f23382f890a4a06f485230b20794942f8ae0be358278c71a223c7512a3980dc2383f0de9290f19a03c2446381109a2f87e8961ce384732140dc9483c8ce16c87)
x89_h4_4_345)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_347 : ClosedState 88 238 (0x10010020000000000000000, 0x2000000000000000ffef88f008200000000000) :=
(br 48
(k 7 17 0x6915c2984b04b11c1d42584113c15c3a84f0ee1b86f10f0de3986383b21a15c2787717a1146504b21a4842189a1161cc2b8431c409a2142289e0dc238d605622c2786f08508a358c608b1c48c81cd2919411c1b89a18c8d03a96a0542282584519446861a3222c3983d04f1161cc6b0a62c87a9250721ac8f84d0c109a4682686f0f42986908d11c5f)
(k 8 17 0x8a2343b8378771742588685d1121dc570a60d62881144b0a61bc2b8511a41bc2384f0ee15c4d04d07a1bc2982289e08a2581f83d0de348e204b1bc5e85718c1743b82488a134348be11a1d4388788631122351116411a4645d0a212c1444d06f0961a4630a621622421825a5249c4f0690962341f86f15c0354847287518c4852511a1341a44588e0d22185e8e507e1bc5717c0de0fc2b06e21615c4f07604c0be9483b10c6501bc4f0ba1a41f8470ac2284584908613c5f0ca3583191f19e15c2685305e3b90a0850d21c43a99e47c4682e87518e1941989e1ba0ba2343a88515d2504299e0868791f1dc0a61ac850ea33c1e82987723447019a3622c1f81e85d242348de0ba144328590531143581383109e1647517c73))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_348 : ClosedState 88 238 (0x10010020000000000000000, 0x2000000000000000ffef88f000200000000000) :=
(br 51
(k 8 17 0x9283701e88530c2142288d0ee1ba4611a194248610c305e4283d1190220a45d03f1bc730610e21241e84d00d1161c43083d1cd0f00dc4684e0446b07a14c778878520fc2d0194f30e217473026a4a1850f03c0c815c448ba49c2484509a0e63087102b076328214370c21246b1041041b83b07e15c3184308e0921843886308e1e81981f8410862142b18e2245d02224a24a2e83f1140ac22853134690268850ba1ad250563b44684688a4a42244717c46c8a86304d0c615c3587147c59)
x89_h4_4_347)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_349 : ClosedState 88 238 (0x10010020000000000000000, 0x2000000000000000ffef88e000200000000000) :=
(br 60
(k 6 16 0x12708b17e1dc33a4a24a08823a0234815c690dc2f46304608e0fc2b84309e2581942189621a1dd0106618c5f014a4a4a4258e608e0fc2fc5704288b1345f06119c6b0328ff0d60f47304616e1143b8960dc71)
x89_h4_4_348)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_350 : ClosedState 88 238 (0x10010020000000000000000, 0x2000000000000000ffeb88e000200000000000) :=
(br 74
(k 7 14 0x890b20560dc248d23f41e82509e40c1bc2f8774543c4328458d20dc2586088b17c1bc178690c610c1f8570ee8e90a0be1a47a87708d0dc2685908d05e378428b70de2346b07709e1bc6306f0ee15c1b85f1a6328c207719e8a83a8be1bc768e621e116398398371ba1447f8d20660fc1388d17c67)
x89_h4_4_349)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_351 : ClosedState 88 238 (0x10010020000000000000000, 0x2000000000000000ffeb88e000000000000000) :=
(br 45
(k 7 12 0x18a184358dd12a13c1f86e8290f24544484f11c48c3288e96e2fc1e46915c10c188c10b214c7791f11d0e64a8ee026a4a4044591a0590f2235250e42884587908a2583f12505611c6917c254224668631861e50f1231123482283f0d211c4688b17c67)
x89_h4_4_350)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_352 : ClosedState 88 238 (0x10010020000000000000000, 0x2000000000000000ffeb08e000000000000000) :=
(br 71
(k 7 18 0x2306e17c30814c4a9212062e84583d0862885f0c21647306118c11a3087908a13415c458330c62e82d8b2338758bb04b16c16c7384d0f2308670411cc6503d12a07a8a82d0b2134328d209519c1b8278450b20ce15c950c69392521e3583485108b07a254730691841244584d0d2338de01a19c710348e61343c83c8430e6659031b208249c9186313c75)
x89_h4_4_351)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_353 : ClosedState 88 238 (0x10010020000000000000000, 0x2000000000000000ffea08e000000000000000) :=
(br 72
(k 7 15 0x214530b60922b8610b224a18e8e82285915c478ca11e15c134471a421a4842b8ca2f85f80b05e104214530c219467033a3241c3288d18c0dc1384709e17a16c4786519c6b10d1de0a42986b07e0be49c690c63781a4328590691842b84286147cb30430ae0bc2289a0ae318459250ae2d8ee0b507a1151912512c19c2fa0224236c6383b0ee1146506518c79)
x89_h4_4_352)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_354 : ClosedState 88 238 (0x10010020000000000000000, 0x2000000000000000ffe808e000000000000000) :=
(br 73
(k 7 15 0x23208e15c690961ac1125d84d09e2f82c91f21e1747f82282f1a43185f86917c3586f2441a41b88f0373342490f02f24446c1c8be11e358ce2322441182b82b11e4543b8430ce348928963c88a9191661443287a8651e42cc6089618215c4781c89e2f8c20821da4742b88f1a4488490d111215c4b0448ca23c11c6917c5b)
x89_h4_4_353)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_355 : ClosedState 88 238 (0x10010080000000000000000, 0x2000000000000000ffe8d2f800a00000000000) :=
(br 72
(k 5 9 0x630de428550da1346b06d18a1ac1ac4d08a154590c510a47413c4d0c61aa3683186d1ac65)
(k 8 16 0x9a1cc308550d304d0762785302188512c24c4f1b411c1a4b51cc22c570288552fc258d70d237835c6f03b08e3686918c03d2fc278c20ae24c550a21a40f4378510aa2983b03797e14c4d19c9508b08a0ae1bc238630923484a84b08a308238290c21a44d0258c21cc510150521446702b9e246c1d84a8e62a84a8930490950e411c4d0aa458498c20a2318da3585e812431a3a0dc8684d21415c258258de1ac228c20922785e8e624a25486825a3a338108610cb0d68488e88546c12cc102b0723388e8471546d19404d1bc3086b19a458878951cc1cc458920c227832839a522a8498430aa07a1bc239161ac6d0ff02a0a4498498de14424c6519c5903184989a14c8b09309a25418c259fa194158c20e612c228510c615c6d06512707a194d31161444f0499161842686d07e2185503d02a0a435c258a21945f8ce07349c18c6d01919c1144a83505a308551ac1842a8de1fa1263385516471))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_356 : ClosedState 88 238 (0x10010080000000000000000, 0x2000000000000000ffe8d2f000a00000000000) :=
(br 59
(k 6 13 0xac33c2c86e1222189a1940ca10c9111616449048a4e2787307308b4541292a1fa13c4508b0b21c44886f06912a6188e89509c404658920761344a8d63685f84702a0a42882586b0e63288688b1bc85)
x89_h4_4_355)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_357 : ClosedState 88 238 (0x10010080000000000000000, 0x2000000000000000ffe8d2e000a00000000000) :=
(br 60
(k 5 10 0x4888b83504b12622c4d1dc4a424c730ae0de868e24841da8e87685a0fc2783d03b1342f4238da43465)
x89_h4_4_356)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_358 : ClosedState 88 238 (0x10010080000000000000000, 0x2000000000000000ffe8d2e000200000000000) :=
(br 47
(k 7 16 0x4d030a1a0160ac4d22c1d86e8b30922189484d0673e4778961161e4428428673e47784d14c096868430e422c388550f22b8388671e61640de9182f0ec21a4202b086429270ef1240546d0aa0a2338d608519a45838a420661bc6d06b0e22a81e8ce07a11c4f24c07148c8b0b20e2126218691b41b44f0aa1e46303b8950da8d8198f2126338ca0792fc7a83c86d10a154670d20850da9186312639c7706d0aa1346b11f0a22c83c86719491)
x89_h4_4_357)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_359 : ClosedState 88 238 (0x10010080000000000000000, 0x2000000000000000ffe8d2e000000000000000) :=
(br 45
(k 7 16 0xbe638bf2548b84286d1ac17c1ac691042383382107a244530910aa2fc3c89a24619c358b21221de1ac8b8474742783f0be23a17c2789a328258790a2194368910b23b817cf312a05f49c670ee0be2581dd231643747c9224583986f0a62422f86b0ee2440da254bb0962446504f0de1dc5918411c1e4770b219463)
x89_h4_4_358)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_360 : ClosedState 88 238 (0x10010080000000000000000, 0x2000000000000000ffe892e000000000000000) :=
(br 70
(k 7 18 0x5e11c32c3089517c35c16c4a8be37822c4884e16a0dc2a8820441d85b0ae358378950aa13c2d85f0c22981d87c9171de0ec2b8d61222f8ce02ba464a41d8d617c2986718c1bc444298630d6458671641ac2150908513c2d84a82da463391519408e14c950b71da3588a921194730158df18e458258530ca848459091cc0fc2689e11617c358ce3881946b035a2e3986d18e1b28684589115c7701d8730da15c7107114c4343b8be48479)
x89_h4_4_359)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_361 : ClosedState 88 238 (0x10010080000000000000000, 0x2000000000000000ffe882e000000000000000) :=
(br 68
(k 7 15 0x15c4907a1442c8650238774144a85d9a64241086b83f1c434c848431ac8582f83b92a464328591ae0ee3586946c6d0e31ae0941246509a1ae1944a8da23439c3884d0d212cbf0930962f81585f1ce24c6b19c126368670713342785f1fa2a83388a8da0470be4a8290a61ac3385549c5b)
x89_h4_4_360)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_362 : ClosedState 88 238 (0x10010080000000000000000, 0x2000000000000000ffe802e000000000000000) :=
(br 71
(k 7 19 0x124298650a21c42c82c86509a4884487110f0952347306b2445503922a1942585912230814c2c8551cc348610e2278468590aa194268ed08d17c4a83b07312c2344a8a209e2ec378691848582c8651ac3889119c09624c4888a0b41e85503b0a612c4989a22224c23848896328f21c6176378670d21e44841e8f90c22547310f0ce1546b0670ca1a43c86b0f91de3090b24c5b)
x89_h4_4_361)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_363 : ClosedState 88 238 (0x10012000000000000000000, 0x2000000000000000ffe88ae000600000000000) :=
(br 47
(k 7 14 0x1dc4747f8278ca428551270661942a81e8d23681e8650861162786908e15461028a4e0f4238850ca3386f8458ce35848c22426886428550da1843b8de1c412a1943791222c1947708b0ee308e604d0ca3b88b0da19c3786b06b1cc91)
(k 8 18 0x12c29813c8b08e09e11c2b90a34843c690b23b82b84643312a3b8428a21940a21947713c298da0490aa4588c8652143ccbf0ee0152d43284f0aa1446d1ac06e248268510d2458550ee1b46f06f0da3881444d0950a2428550b21a42242c8851ac2d41e8951b4328dd1270ca3783b88b0de388ce0aa2544286d07a0f537c510fb194224938950da378dd1cc0b20b2268350ca3b8328e610f23e1647710a19467026a52368428730da378738730de359221a21f215c2889a1b41a81543496e122154bf08b1342b8488ce1bc6b0570da0d694848a4a1cc47c671941cd2106d1ea2443b8488d612c3285514c4a4711e42143586d0e21cc3b84286b1e41e46e8ce0e62541e85113c0dc208730aa3781acb50ee0dc338b20f21cc3b8ca0792f46e86d2446305984521412a11c0a96a4142541b86d09a288651dc1dc3fc531a41642583708519c6b0850d62546f0950de194358e60ca1cc710dd09a2141cc651e461))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_364 : ClosedState 88 238 (0x10012000000000000000000, 0x2000000000000000ffe88ae000200000000000) :=
(br 46
(k 6 15 0xbe458511b42c87104596a39c770d61ba37812c770aa0ec3889089a3c86086f1ba3983986b0f248818c790d61c43986f0ee3283b84d08e0ee1445f0d62143c8398771941946f19c1bc4586708b0ee19c4f0aa1b489)
x89_h4_4_363)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_365 : ClosedState 88 238 (0x10012000000000000000000, 0x2000000000000000ffe88ae000000000000000) :=
(br 45
(k 6 13 0x2443396a1441b86e8651123588e8cd0d63746906b22e474790910f214c2c8428ca2246d0e218e454730890ce3d43888b0e62f81e4691f61544887311d17c6f)
x89_h4_4_364)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_366 : ClosedState 88 238 (0x10012000000000000000000, 0x2000000000000000ffe80ae000000000000000) :=
(br 71
(k 6 13 0x329761ac5b0550e21643486512a1747309383d1cc4f0651dc1cc174288590ca3784a9291a43587119c1bc25473039a4e328c20494a412487a4a09a42c1ea3643479)
x89_h4_4_365)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_367 : ClosedState 88 238 (0x10010800000000000000000, 0x2000000000000000ffea0ae000200000000000) :=
(br 72
(k 7 20 0x470aa5b9111b61dc258ea1443982b8258ea1cc298ba0721cc1e8550ba2c81e8510aa3081e85118c1dc8884b1b6328808750f21cc671251a40963a8630e636c9188b1c62f81cc45a46358074298ea47c2f40e9251543283d08b0c60fc3486b1746f)
(k 8 20 0x1c44481dc5108e0f40ac71069096254254230ea0346f05a0a20ba1a46f0a60de2fa2a0d643c3b85106f1c43906b07110c3487505a2791607a0de2886905109e17c71047043234378aa1ca104278ca07206c178898862e8878d604349c9186b2424a824618c2f84b2346e88b16a0cc6f89e12a1046f0ca1ea1945d1d47304d0bd1a42285d0ee1c43a82685d0ca17c3a87149c1943486f0e617c38a520e606e1cc6f0d21c432a421ce144328dd0750e22f92a0be0de1d43ba461c48d19c08e8a81c44aa221a46f1150de18c8d08b0e62882388b0d21dc3585113c14c358730ee328c21010be9488585f49442c8f8570d60881990103313c4d0430e612c14c2588e0e6198ca20e4446a9251c4072144458e21162e8458671341cc651dc790710ea0ea1742a8278dd4448b08b01249c1947706b1c4730690e621636c388770d68f8ce1162341e8630ce1ac3286f0e61341947718459))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_368 : ClosedState 88 238 (0x10010800000000000000000, 0x2000000000000000ffea0ae000000000000000) :=
(br 45
(k 7 15 0x9610412c551bc174268510671642a8d61a4484338e20d21c41c4448aa0a60f4378ba0de4a86b0891647302284b1cc348228aa134790258ba1244a8550a2164388690f24583988b0ce1e43886904d2245f0630950e617c7107a12c39c7a8730a61dc5918418414c790d61bc1ac5d0b51541e86905d22e0b473244154738670820e62f8690d61dc14c3987724465)
x89_h4_4_367)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_369 : ClosedState 88 238 (0x10010000800000000000000, 0x2000000000000000ffea8ae000000000000000) :=
(br 68
(k 6 8 0x6b0c61cc1ccb30c70a232c388730fb0d612cb74a42548784a9861be15c37a2617c2d47311d12a37c6786f1448b)
(k 8 19 0x963389a0da214488b61c419c6305f0da1947908d0ca0ae1ac850ba1b42f8e605f22a18c910fd0ca1b4790c219c0d62d8632140964891b0d6184730e259836cbd0ca1b43a82e86d2223c813c911721e43990a4740f2318be0d22146f0e20e606e1b427a461742d83a8d61bc3891a1150be1b4319220ca1c47906f11a1ac5b04b0f21c4670c205d0da1c48d0ca3983584f1c60d63686f214b74a41a42886d0e21341e43884114c08a1345713c104398790de2448c9251ac1442386b09e1350f03c9131ac368368d21c51d0530d212c6f82106e0ae268378e23a88983508e1043784d0f20461bc710e63085c8ef05221e3880a88d0a2268ce00a12c3387517415c1a86f0f20de15c4d0610de388be0de3148b8288820d40d42684115c388b60e216c4683782908e2342da221145922c0e2368388ce0be3081152724606e15c388b60a21cc6722c95))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_370 : ClosedState 88 238 (0x10010200000000000000000, 0x2000000000000000ffeb8afc00200000000000) :=
(br 56
(k 6 13 0x4a85e87a054054690523380f4450762780a8be1a6154888bf11c0d23384f17e0ba1545f23a1964a8a219e31c1781183f1b23381183f12a2f8472341a41e85f1bc0fc1bc5fa2249459)
(k 8 18 0x15c11c530950a615c4d05512a1741ba4489514c7311f09a2fc4a91d0ae3582544484a8a23585d13c06e0fc6b08e17439911164095494470ae1642144f18405d12a5f87a1540586b0e61441cc3585709a46835836a522385f9231845f00a45d0552542384909a12a2884288d1846b05511a144268a609a2142a89391a11c5f0b210a0d62885f0ba1348906b07611c2985f08a1642544d1b46704712a0ae02c2382185909513c5111a35848c39a4a15c48c5f1b41cc2c8ce3181a62b8178ce08a2544f0be93817e9491208c1d85309a1642f82f8d6288288318da2142785f0511ad1d1a40cc344238ce12c19c4d05203548c398c607e12c12c692241044a84a8db18c18c890961745f02f04d0aa2144697604c108951ac23411d1d06d0ae235111646f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_371 : ClosedState 88 238 (0x10010200000000000000000, 0x2000000000000000ffeb8af800200000000000) :=
(br 58
(k 7 16 0x14c1bc358239270d67f8db0a6428950850572242c8950e26584487112a0a84488ea4e2542302b8670de4486b48c2540fc7136431c214234239869286c8ce15c3789a24e19c5f8330eb16a12d1d1a40d24a81b83f0ae448630321c511)
x89_h4_4_370)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_372 : ClosedState 88 238 (0x10010200000000000000000, 0x2000000000000000ffeb8ae800200000000000) :=
(br 60
(k 4 6 0x23218c688d616e0fc378e20f34a45f)
x89_h4_4_371)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_373 : ClosedState 88 238 (0x10010200000000000000000, 0x2000000000000000ffea8ae800200000000000) :=
(br 72
(k 4 6 0x6f0ce358358b20f219c3486f0691ac5f)
x89_h4_4_372)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_374 : ClosedState 88 238 (0x10010200000000000000000, 0x2000000000000000ffea8ae800000000000000) :=
(br 45
(k 6 15 0x1644a83f0e29281c85909a1ac4486311a12c14c4519c11a3ec48a4a12c3188e11a4745f89e033a2a4489115c2f83484b1121c47d85f0d61643c87506b2446f)
x89_h4_4_373)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_375 : ClosedState 88 238 (0x10010000000000000000000, 0x2000000000000000ffea8ae800000000000000) :=
(br 69
x89_h4_4_374
(k 5 10 0x3942786b0ea4685b875224338850c50ca3c80d62b91a19c91))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_376 : ClosedState 88 238 (0x10010000000000000000000, 0x2000000000000000ffea8ae000000000000000) :=
(br 59
x89_h4_4_369
x89_h4_4_375)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_377 : ClosedState 88 238 (0x10000000000000010004800000000000000000, 0x2000000000000000fff8000000000000000000) :=
(br 66
(k 6 15 0x308550b617c3287d0088292442484985b1c4308c607d0ce20c91052124218511261845d05109120c5f8931a40d21441786122c258498b63783f8710ce1942f8550d21bc811010961bc87)
(k 8 19 0x40c158630bb0690ca1b81b8920f6194198631060382b0810ea219220291760f4870711061bc510ca17c670319250be1943488310e4892109119c4f0125153048184b0371d21942788d8ce5a8bb03297646d2104b09e20c318690671f48c922308418650290de8e82c8633f40ce20c9104a0dc938550b21244d0490aa1c48d05911a1c4318fa0961541f86307511a378691841d41b8ba1f2134298610ce2f8e62121843e81e88d2e411a3d8610d21cc0e6068ba1943382f86511a4086f14c0ac2491b18219c1bc611445b06511a1842c88c9130520c61ec7311a0ea309720520ea2c81e88d1042486114c14c898830740be234b90630ea194338468be299020c21240f62e87d0c41f8468490b22d8a23f81cc338590a63a82a83d08e15c2d85f1ec184388051744943e84189a1741d43387b47c510510be16c6906120e1442d9031bc8b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_378 : ClosedState 88 238 (0x10000000000000010004000000000000000000, 0x2000000000000000fffac3c000000000000000) :=
(br 55
(k 6 11 0x16a338c90ae09608c750570da46c1083f0ba1c4590b506e22a3384f0aa0ce3242586b214144348da4388e8fd0da0c61f82f90a174730250d631c22c2d87317c7b)
(k 8 18 0x308654740fc0dc358a213c2f85b03f09e08e17c6b0731841ac3989a10c5d0410d20ce3fc4b1860ce3983d44b0e6278ea0e62f42f8751ba1b45722c154368910e619c2ec368550372441f8238690b61444f0e61ea194398ce1582d8730691b41cc6731c1cc1cc1e85119c2b82f06e11c2786d0714346e9160470e21542d84f0c6134b518634414c7305b0a2458be06e09c1f84705308e1282f0be1a20884d03305e13c1e85f08e16c2245122c3243286908e3590a3d82d43288b2225e84442d10d0a622c3d03a1888e90d0e60a88e88f8ce118868bd091194888d221a6c8458e13740ca5e8dd0fc1725e89e09118e8691d11613c4d0da04a0652f4610349162186b09a08e0fc6d0248650e6158450da3184f2143742484f0aa0e24586723a0aa1c4238630f61943590a0531943a88b0d6188338710f622c928d21162686d17c87))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_379 : ClosedState 88 238 (0x10000000000000010004000000000000000000, 0x2000000000000000fffac34000000000000000) :=
(br 63
(k 8 21 0x11917415c208e20e2154298ce06611c44c5b17c3082e8610b219c2185b0a608e15c1e8be3a82e8530fc1d48c88a03a99617c310f60f62d83f1444745e82482a0a60c21c44747c1f90e1ba4740cc5d0b50a61842285d16c218ca0ae15415c2a8ce0ce2e821c298ce2c82282b0863281442e8551ec5b22446c2b83d24e42408d1d0890922d8108490822442e8ca08a1745110e318889031ce0ca318248591d4108318a23685c87b0aa17a488631ce16c6b0751721121ec63a460e21142d85515c3ac3587b194088de0491ec3788e8871d48983285906517c2486b03a2e81c5190f621c6d1cc1542086d091212384398ba0da4384507307a1242d8650da184630b70d63786a84905d19421c6d14485)
x89_h4_4_378)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_380 : ClosedState 88 238 (0x10000000000000010004000000000000000000, 0x2000000000000000fffac14000000000000000) :=
(br 65
(k 8 17 0xbe19c458339121761841843684590a16c5d494494494670370da15c3387e17c4342f88e05922c2189a34822c6d1fa0a21e82b8590923f83986d2423082385f09e1fc328b6116268ea03d09215c7f0d323609c2f8c108e4282b8c208e3684f04709e15c5b1250ae1b86718c1340ba224b31ea8d81342e85f0e61b428966324c10d90fc1a4398ce0471040a91118608e2587f0c30963590a0822142246d0c219c631bc19c0de5e81d09a3083083f1221b86d0861241344f06d1cc6e90e0570be6182b8670d23744391945c34c4702f98619c8b8c63443f48a85709e1b44383a1bc7b)
x89_h4_4_379)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_381 : ClosedState 88 238 (0x10000000000000010004000000000000000000, 0x2000000000000000fff8c14000000000000000) :=
(br 73
(k 8 17 0x3d8691061c419c4190a0d61c48b0c20d220cdd07106716c308630d6194164309065e81ac3d97a2683284384b0aa388630d215c30a3a20e1943186b0f61164746e8d227815cbf0ce0d21544485e0fc11220cbf13c5d07d8b60d619c550471843886311b22c5f03485d0e2458238632142184286313c2a86a8530e246c338b617e308de0d74744643083720c2e85f8d2057474338b6116184318de16e18c5f1b417c3386110a10a2a8490bf1c40f41781e8be28818cfb0a20d4308da1e20dc8c8551742282e8510920a21747102a8a2084188490e22f8411ec09c278631947f)
x89_h4_4_380)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_382 : ClosedState 88 238 (0x10000000000000010004000000000000000000, 0x2000000000000000fff8c10000000000000000) :=
(br 62
(k 8 17 0xce0cc1e85b0a20d22785f0ae07e09c4442e8ae19c1d42e8330b61444f1250c61c42a86705b22c5f06d3747b06088b08618c5f06313c18c348ce0ce0f4318338c210c5720c06d0f4bf0521441d65f90a3240ccb511d07a1445706d20c8706d24a16c3082d9250da6280f05623a0fc278aa01e15c5f11510a3886085518c9304190a0d21c46705112617c348da378218850da244214168711441ac3785909e174318714646883c5230223447588c8870b41d0912323443085e0ea1442e8611041d448838887464688a607a244689190611225b83f0330de298ae18e15c4882ea32228fe0b609e17c3383f0963a8278551ec0fe2d841016244148c61bc73)
x89_h4_4_381)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_383 : ClosedState 88 238 (0x10004002000000000000000, 0x3000000000000000fff8820000000000000000) :=
(br 67
(k 7 14 0x1121445f0851ac444428ce2223688e8670aa11c6502b09117c4489a0490da5f82a85108e448650a62d8288fa0a20aa22c25016194690850470d62482584d244188188651a4134348512247702488947c3b8691c445c5e8fd09e1fc73)
(k 8 18 0x1a42ea2e2242b85f0ee24a3184f0e208124c24c11c3b9ee39424c7287117cbb2362d8158158694941ac2486905a3cc931b40fa608268511a616c2487d0d20921a4814944742586905a1349321416c5d83b8890591126f8be12c5c824cb51a43787d0c50de24c8519c47c2e86922616c494468df144628868c502c2243784206917a6291f0a22681a45f0b63180f8490d215431c248be3547122c11c4982b9161bc0bc318ce1261c44680a84d11a24c8b0de2f8fd1cc0ee15cc108634c1242b8178572052502f0be16c8b244122908590d61bc0b42aa4a0ce878878338662d8110db0330ca2243988537c298be0720be2c92612217c6305d2261bc1785b05f18c369160be2221cc551c47f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_384 : ClosedState 88 238 (0x10004002000000000000000, 0x3000000000000000fff8800000000000000000) :=
(br 65
(k 6 11 0x11b0563ac6983709e0812d48d8b6112194248692140fa4683e8c60fa4386f1263381dc2384f0a612c490d219c24c268b236843)
x89_h4_4_383)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_385 : ClosedState 88 238 (0x10004002000000000000000, 0x3000000000000000fff8000000000000000000) :=
(br 71
(k 6 11 0x2782b09a18c4847710e06214421cf72361f45b03d0b21342e85106f1062b8418d64881451d06e0ba17c930710ba628530530ca244571fc23a1943ea36084858438e20fa488e609e18c2c85d0a61442b82685b17c8b)
x89_h4_4_384)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_386 : ClosedState 88 238 (0x10004800000000000000000, 0x3000000000000000fff8002000000000000000) :=
(br 69
(k 5 10 0x1f42a85907d2442185f18c0d42c87109210c2f8ba0aa2442e8590430be2d8de0aa2dc9182b86b1bc51)
(k 8 19 0x323f887081214248129220720ae18c8109e22a18c7484f1fc2049105100207c2390a308244e309217e0c44690210e24c850fa1263f8ce0812144883e87f1223384088d1845b0610fa0fe1f4671740852cd190338852cc930909262d82489118c5f09304709614c2b90a19c19c4f0850b619c278ba0a23186183906e15c208551fc650910c218e618b30671222144b05f0aa19c930b51222d8de0a224c1bc6110a10224c670fe3582d82b0179c630c21c289223184092306e0c44885110e1244b0c30ae16c530489f2464848d60511028a8650de0ce278338c2498ee07f0d90aa25a3209e31842a4223617c5b0671ac710670439c62e4630610e210c8d0ba0613e46f02708649824d1b0161ac2d84b0ba2344908d0c61bc498be3980726398246c3786509e00e0ac1b84309e488328570ba18c3790a2362445b03091a1f23785f0ba3982346107a164328450961742b8fe17e17c4982b8932ec234c119c83))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_387 : ClosedState 88 238 (0x10004200000000000000000, 0x3000000000000000fff8802000000000000000) :=
(br 72
(k 5 10 0x2f84b0e6438591120ce0e68885b18c0846f1151aa1cc248531a417c338490b21ac398318de1a45d)
(k 8 19 0x11a3388d8671f42222247f08e089494498ce36819c7d0631fc591250ce124448468da2d83686717c15c3f8cf0fa46c1643e8ce1246b04489a2222a8450961f444c24d1b1aa15c511dc07214c7d03ba364446d0ce114268550468b308e3685b0be11a3386b1248704907244c3f82d41e8490da8d8a21ac0d42786b1645d1090b24647c85e9171aa2e8890c63884991117248c1c41f0ae0e2144238ce3783882687118c21c490470ee13c7688a15c434438960ae24c2788914437c388890510e2318be0922e82b84b0ce3790a0ae13c07c2b8de17c47c498450be3380584b1741247106f22a15c4484b0c62d877042862124298170ce1c4871a446c4484d0b21a44944911f1121143486f19c0b42585f0d24945d0570be1bc3491d2148305708ea3e24c6711d1da2147708fa3a3b43587709a1b44688521c2144f04d11a20c2e847042164448de0721742988904216418c7117c73))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_388 : ClosedState 88 238 (0x10004000000000000000000, 0x3000000000000000fff8a22a00000000000000) :=
(br 73
(k 7 15 0x29815d1d21a3182f48118433819c6323409e408851ac0d65e840a1a19c3488e8c213c19c448691348708d0ce2fc438da03708e2e815c850b63186b0470ae4346104b0c20dc1e8430aa16c2984f21c0ae8e8da3e8338319021840ce2788906918c850bd1ac4746d05d06a14c2a8368c63e88d17c0a6102468c205a15c9290f18c14c650ce11c24615c328a2184318410339662c83917c3ac328da3f84685d1f21f43f88505b17c6f)
(k 8 17 0x658c616c4088d04290223421a1e05a15c388410b218418c2085b20412c299120821546549449414c8d053204172168570ca1f42a88118d2104b11a10c2d82da02232358038c62f83086b0811742b86f05718c3392209a10a17d2109108e0941143887d0be11c8502b8fe8f843444a1e3483f8910ae1b4128ca0910da328124652244d18c1bc448910a20c10fe888850c63385704d1961a47d14c0c4348d30a21bc1b4650671220c44d1ac1c43786d0fe47c154368611ac218d90a646819c448490aa1b43fa2218c1f4cb0d62144743589a2580fe1a8470fa17cbf11a2041242385f2243282f8a60be2352516c87))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_389 : ClosedState 88 238 (0x10004000000000000000000, 0x3000000000000000fff8a22800000000000000) :=
(br 57
(k 6 10 0x470572151d0ce1bc2f824c2a8be3f87689323a0841c4888430aa19c2da1e0bf1c61851d1da0b67e84f1241246c85b23487)
x89_h4_4_388)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_390 : ClosedState 88 238 (0x10004000000000000000000, 0x3000000000000000fff8a22000000000000000) :=
(br 59
(k 7 15 0x15c168339020c216c368ca0a613c8889084f19c474348e60d236833863184930c30c248c4083088124c43cbd02b13c7f8358471946e8fe0aa0de2f49309e16c398288570c63f81b8178ce16c318d64483188107d1ac6982b86718248c4484485118c7f21416c798430310ca308918891b412c318e213c094328510be1b42590a11a0da1844497e3dc7321c0be3185b01a9960843c42690a14c2b835853144870571fc91)
x89_h4_4_389)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_391 : ClosedState 88 238 (0x10004000000000000000000, 0x3000000000000000fff8a02000000000000000) :=
(br 65
(k 8 19 0x3b8278ba1142b8690b71bc2182b8492344943181a81f1bc248570d242811c2f84f23437892847092234630d2368378470ee15c348e60d215c11c2785711a318b60be11c278770cf0c61946f0ae4886991b12108a3082b88d0be2d82f86f0ca1dc6d24c15c2f82f90d0ae1945c8c210411431857244218591fc1bc5e8cf0c613c2188d90906e13c2192234c15c378bd19e3986985316c8106307f494244244bb0fe1ccc104709e1bc429a60920e61fc854242f42c8354742182b85f0de1b42184f0b64991212508a0cc810910fa3185d89315c2e82f8bb1662fc498d20591f43991a0e61f4488de33860826853053112488430b65b8699e60b6244398650da8d88d84f0e610c2103508e1ac498920b512224c610611a42484d0691f41242685f2243284491a09a1a4498de1de3687319c87)
x89_h4_4_390)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_392 : ClosedState 88 238 (0x10004000000000000000000, 0x3000000000000000fff8802000000000000000) :=
(br 69
x89_h4_4_387
x89_h4_4_391)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_393 : ClosedState 88 238 (0x10000400000000000000000, 0x2000000000000000fffc040000000000000000) :=
(br 63
(k 7 15 0x2e42085104f0b908e3c8b2246104488488411645d0910b21e45b03518c244238411842dc2385b8811dc0f4308ae2f8918811223283b85307a1142e8650f210418c6111511e2c83c8f7202288fa1ba3940f8f71de09217c488a241820c590be14c328da0b220c238650821f46f)
(k 8 18 0x248b23041dc6505718c18c5d0be1ac4847b0830f61743186b13c910810812d4488c12362d80b4328491223b87b0d606e1441c45920c384570491bc224208490b22443589e04f4943785716c13c378c604889e598ef17c6d04083d0dc2981f4b31440b4328811ac778328530531221bc0903f0be358811b42048d86d2421bc488c63081dd2306e18c08c2587d12213c2d8a60b6454879ae21624614c4f0b61c43d81f09c48c1690f0962443e87a09e8c8218610c61342385b05923c810258551223b85b0f615c2244f0c6184268a20630fa2444f0710a62d8d6112314488590d61c46d1e43fc8782d8531252fc3f01f0e2124138168d61747706b0b61843888e1c60b42489e09e09e3b8c715c13c37c251ea134308be17607a388591bc8b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_394 : ClosedState 88 238 (0x10000400000000000000000, 0x2000000000000000fffc000000000000000000) :=
(br 66
(k 7 16 0x9616c458630271223d86f17c3dc8c8630a609c408ca0ca14c8288e16e114308650de358328e50a61ac3790513417c11c3785f2e4618e21b2454134e5092418309192464783288f03f1161bc6b02488b2cc268be2e81b84f09a1bc79)
x89_h4_4_393)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_395 : ClosedState 88 238 (0x10000040000000000000000, 0x2000000000000000fffd42a000000000000000) :=
(br 54
(k 6 11 0x670de0b61bc7d0a622e2688b8d617c06c2d8e20ce4942786f2240b61bc890a23e4248610d23182885b0de2245d)
(k 8 18 0x154670c206a348248de0f21448e8470490d2378e20e22f4378a60471bc2888202d46423c6910d14c13c2711d18c4348e90223214cbd05309e19c478870f40c621c2799a2e4238963285e86511b1c40084719a09e20445865154144348710713bc6317c0a2338608530aa3182786304e328278470ce23c6906908211c6f2240a233823ceb1943c82888b1bc22c258671c41bc530290960fc2a912268218258f12241bc530530ce1bc208ca11219c478d20de0ce2688b0d22f8ba17a1942385f8670dc334870650e2208718891722585b8670ca21c550bf07a3483884723a18c1542389e2f8648de10e124318318be1bc4d0bf0ca18c5d1ac09a1548f0e212c0aa718bf17c0a6348551ac0be7f86f1041a4788410964483382711213c098631945b02d96e43c16d250561c42283045b2423181304f06f41c198451542185d91d08a4045d04f0270c65d85d0961a4610bb21e1e46482d22c7d))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_396 : ClosedState 88 238 (0x10000040000000000000000, 0x2000000000000000fffc42a000000000000000) :=
(br 72
(k 6 12 0x4f0a608e338610ba0ce2d82385517c3188b8630be3682f8531a421c408df22617c2e82f8d23582782706e17c7d)
x89_h4_4_395)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_397 : ClosedState 88 238 (0x10000040000000000000000, 0x2000000000000000fffc40a000000000000000) :=
(br 65
(k 5 12 0x12507e17c2382485108a1742d8610fa04e114238d24788b82f88f1a4630d522a11c710330e21246f)
x89_h4_4_396)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_398 : ClosedState 88 238 (0x10000040000000000000000, 0x2000000000000000fffc408000000000000000) :=
(br 61
(k 5 13 0x21a0d42689e5b822cc719c5f83f04f09a19c5f08b1bc0652d492a3a2381b8530be11c8110511247455)
x89_h4_4_397)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_399 : ClosedState 88 238 (0x10000040000000000000000, 0x2000000000000000fffc400000000000000000) :=
(br 63
(k 6 13 0x1241243088a8911a42d8ca1f206c2485b17c1a46891e226474368e20ca154478fa0ca17c288871041542f87108211c479020ca1543e8910b6092378a60a2204348858ff1022f8328a61047b)
x89_h4_4_398)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_400 : ClosedState 88 238 (0x10000000000000000000000, 0x2000000000000000fffc45c140000000000000) :=
(br 69
(k 6 12 0x1641dc5f0a21743481244d07a1746b04d0b21443485506f1142e9120c21a415c890690520d45307a0aa49c488ba1251aa3b8530a221c4d0dd1640aa1a8170421242c8531220f41244d1ac79)
(k 8 18 0xb549c2883192508e2685511f194144328ba3386f8c12362d83282285523a0a214c2b89a334154651dc1447d81e8b24185b0ba0ee11c418fb17c154154919151dc6108317a174868c60921743fc2985d11217ccd05d47469029a2e18c2a8608d505a1942684921c124831121746b03d0350c25e8cd21a05f2f4868cd0d2268928511747b2442f41ba334450aa06a168ee1ba1bc1dc5516a2c83d0450c615c0d4771190c60a45917414c12c2381a8aa21c298510c23b8b91340ae6c8670bb30c1e84885714c0f42990e10e2fc691942f48692311b0ae4885e8ce21e155251ac41c1952508e24a46c6185d47c43c6320c1741bc6f89a0f42a84884f0ae298238ca3d81ac650a211415c5507a24a11c4d06502e5f8838510a62781a84d1bc0c68d8551748904507a174124878b749c0ca6192522447c6b85104d1a45523c79))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_401 : ClosedState 88 238 (0x10000000000000000000000, 0x2000000000000000fffc44c140000000000000) :=
(br 64
(k 8 21 0x3d06e0ba08a2386683f17a3283d19c15c2584706506a35863062869334868a63c83283490f1e48f0bd04707e0d4650b20ca3181dccd14c0ae3c8b523c5503299a23c430530c6484239ba0351221642b84d0ba3b88f0d211e3185a84714c1142685d1ac490650bb082298338470962c81e84d0ca1046b08f18c2d4298cd096348b60531222e83d035122358590911342282c83b97223c5502988e1dc1f8338ae23c6518406a1743285324411c328aa0ee11e2a8c208a154778b62f81142e8ce0570ca1351705a18c7908f0f409a1b8861240d85e84d0ca3080f4bf09a1047186516c8303392119418c7787a1142683288f0f219c258aa4380ce488ba0f4494298c20a60f46509a04d0dc2445316c1642083388f194268908611222f84887714c551ec0ba11c2a88f08f194670672363045b2240ba448338b20a62d8610cd1a4114268488ba3582a85b17c8b)
x89_h4_4_400)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_402 : ClosedState 88 238 (0x10000000000000000000000, 0x2000000000000000fffc444140000000000000) :=
(br 63
(k 7 13 0x3b8b908223a2c83d04520c2f45f067194164418651740c23282a8ee0ca9382e8832442387c8491641741dc5914448c5a83d0ca1140f45514c19414cbf0ae1442386921c06a1a42e8ee2e48b1e40a4154228291dc2c84108e1961843b8bb006328228350ca2f8808910aa0b41e8b51271140b42f8550c6328a603f08e3283d08a10422c5921c81)
x89_h4_4_401)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_403 : ClosedState 88 238 (0x10000000000000000000000, 0x2000000000000000fffc444100000000000000) :=
(br 54
(k 7 12 0x18a3b8830610c6358650831f622c5f03387b20d2704d03317c12c308ca09a0441a85b067194208631ac0964382e8ce0fc2f86320c8108d85307e6e83185b0ae7785d0ce1c2475250690b60b84383399214c3b9250670ca4889a1a23ec2446306f1241e45d20c89)
x89_h4_4_402)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_404 : ClosedState 88 238 (0x10000000000000000000000, 0x2000000000000000fffc444000000000000000) :=
(br 56
(k 6 10 0x18209a194bd03d08a1343291203e10e3787f0ca0ca154269123c820c4786f045224790b6184458ba1063842d8651021fc6d)
x89_h4_4_403)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4_405 : ClosedState 88 238 (0x10000000000000000000000, 0x2000000000000000fffc440000000000000000) :=
(br 62
(k 8 15 0xee144388408510e28182f8b202b0c6938d218213c908328aa448da1822d810d110d20ae1bc478ba16e0cc7711701e0a22a83785710e31a4e0b60450ac6547c10c1b82b24218c1945505d13c2d9123c8464298560043043b8010a6318710bb15414c7092700218c388da19647c3483b8c60a61545d0e23c81b8e10021e43886320c610570510f20a4bb05b0872ec8e89608416c148793241e821cb507a16c649020020ac2a8570ee4485d85f1648b05b9251168e8cd21a24a0cc4584513c44c1685108a1944086309e3b85f24445423c8a83c8690bc0a21784e1d646c632dc1c420a1e05309e5b90f21c4840fcb70a21b4830413342f8298db06509c0ba1b85318c2a8c20a20a41e8590b61e48e9162321d2298510298ae4643183f16415c452447f)
x89_h4_4_404)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_4 : ClosedState 88 238 (0x10000000000000000000000, 0x20000000000000004f80000000000000000000) :=
(br 87
(br 78
(br 85
(k 8 20 0x2a437c6a89524c1840fc710f20e22c8338e61941241f8cd0951cc2c86526c4443b8650e6549061520a91242e9063a82285f0ee19c14c751f419c878cd0ea0d61944189243826c670921e4358328ea1f4439220930e62a8470c62a42543f05f12a248368ba1c61dc4d86d1c48100e47105e1d41ac3b9020842e8ce0ea1dc491fc0d61f8650fa0ca4d8204549361f4730650d61c47f1ec1524185f8a910220c7704d0ca4d91a0570de3884d1250e64a82887b1941a43b8e31f41fc228610de2543e90642817c1392a0ea204468178724d8389271c22345480d9363b92e0210160bc0ca3a2223b82b8671f499)
(br 75
(k 8 18 0x12642c4c8690c221626c548e209b2346d02f97a0b4278ff06316418c3086d1524d8f20e2378264730c21e4368fd0de358478ea1250e21941d8a90c61348f10b0da2a49b0610ba2646b1ec1343787111a264868611dc1d4368770de4a818c8f17e0a24a8770e205d48c3b8d61ec3090a06b0b22a50b0c24383447105d0e6184469360561142f8472543b9020f21642882e902126388490d616c1447b0248961dca904b23c0ec2584109223c2890a18483)
x89_h4_4_6))
(br 76
(br 85
(k 8 20 0x9e2a4358710de19c4d8278319364683186d0be2a43a8f60d60da2a4710751524d8fe0372542d86b0ea0e23d87f0c63b849c3a8a90da234389361ec378f209a2e44a90a1b6164868c709b2a49108d17e12a2f8758ea1dc3482385d0e62349b1f431c2c85f1520e23f86b23a2441b49506b152428388f21f49302c9723a46e8d10a60be0bc498610e241c2c92a0ae1bc4a8ee4581f4d112a0fe2547704a886164489161ce3d41e8372a48f0388751162a48f06b15223c7725c22c1ac3b90325417c2491a49c1b43b8fa0be4d87508d25c89)
(br 75
(k 7 14 0xea2e410e2343d8c61843a87f8510da0ec8b1c422c1751309a2fc2fc711ac2f8818db0f22f43987b1163448f0b924644c2f87104d174378ee1ae344278590760b619cbf08b0de2f822c711b42fc688d60de3b82691e0a64391206b0e25f88f0751dca9)
(br 68
x89_h4_4_7
x89_h4_4_15)))
(br 77
(br 84
(k 7 17 0x3486d05f12a3b84a8710d2418368f60370ae8f90d1c63ec254ab0f64484486321a2ac118ea08a4343d8fa21e1f4718690de1ec2f8751e445c3b8c50650e21b43e8491ec3a43892e2242e87b8772ac499020932241342490217c1347902d1a438c7d23c1242ac1f84b1d42f82491e4886d9171120ae3b85f0ea254488fe03f0ba378691021d48b)
x89_h4_4_22)
(br 75
x89_h4_4_29
(br 84
x89_h4_4_34
(br 74
(br 85
(k 7 16 0x2720648c2f8628470e2464751220692fc358cb1f41dc359232140fa2f84523c0d23989290a1f4930490e91d618c6106b1a4288590590ca489060c223c8684320412434d230d2092858911021223a90e05148c308811d640c8686d2343cc068531964441242a86d1c44282f8491221f91210737c8f82583f17440c3b8e22141148f0b22348b)
(br 70
(k 8 22 0x328d747c4083b0238e614c498571840c62587d04b2ec7589e0c2174328aa0e60e24981c48f1261684708f08a2585d0c21945b05509e1263084b06116c5f02d8531963991208946c819230c20ca17c388510861848f1d417c2584f06e1122a82185f1122d8ee09e0ec4485704712c484398630a21c4770bb0964785b05b24c670931021cc0e41b8c21540dc2989319c1c42e8550821844086707a2d8de0b904206e2a86f2041d85305f0921c84105b0cb126918a20b6448fe0770de1f51b05d11e3985d8510920ec658ce1fc1e83184b0fe7588c8410c63085b0d91c640c448ea4189090d0930e23181051b2462245b08e3683f8cb1b618c1d4368610e218c24c6716c7582044907a1b43090608932c758931bc5901cd1124210c15883224208448a21242c8228c21e63883b02886d46c5d88916c870278bd48c308818931c41c5151032461746f1251648b)
x89_h4_4_40))
(br 72
(br 85
(k 7 17 0x5c84109a07e2346d81f8670ba2342283b1fc1ec7505f24c7d02f8ba14c248498ce0d23d86b164246234bf1ae3282f8c123249c2c8650651fc1142691a4182386b0aa24c0fc3e8f61ca2d49290607e1ec7f2243740e43f9121340be20d1b0ea3e85922c42c9384d23200a2b8408ca0ce214458fa478328b904d23c32c3d9121061643290222c87)
x89_h4_4_47)
(br 70
x89_h4_4_49
(br 68
x89_h4_4_51
x89_h4_4_57)))))))))
(br 85
(br 78
(br 76
(k 7 15 0x498378bf11a1cc6519606724c2b86f12e388498730931c45911119624c5f08d12e21412e498de358338d522a11c2b82689317c3787320c4142c86506e0b22082d0be15233c4b8e612e24c691dc3b46b8418ee25c378f606e16c358730de15c12c39857214338398ee0d612c338771a43d8fa0721443583d8e20ae2f87d07d0e63b87510a25c7f)
x89_h4_4_64)
(br 76
x89_h4_4_71
(br 77
x89_h4_4_76
(br 75
x89_h4_4_81
(br 84
x89_h4_4_85
(br 74
x89_h4_4_87
(br 72
x89_h4_4_92
(br 70
x89_h4_4_101
(br 68
x89_h4_4_103
x89_h4_4_107)))))))))
(br 77
(br 84
x89_h4_4_115
(br 76
(br 61
(k 7 15 0x18c1cd292460b218c6123c11e2489e0fc1b43984f091184571271221cc33c278aa1e45f02c8931441b8358752fc6703c96a1cc36872a362440dc5f8ce3783a88d0750ca308670da3b83c9271120da1e46721c21c388790d21bc36c3a86d48c7f03709e1b47d)
(br 63
(k 7 16 0x2d37c3fc288930de7a8144379ea2b84a8499ea2d87105f0ea3981d87706a1d424d0b0498593d45b0e29181bc4985d1441442723612a398688930de3684a8458ae24c5f0db3052107124e124791270ba0f449c1283d47c0524988b0be1643890115449c3b84b0be14c7523c49c738738be1ce368459211140b2738aa1ce8b8570110be3380e84f0b26b91222e22e22c1c86f1269084a88b22e9184344f12645c6121c1d47d)
x89_h4_4_123))
(br 61
x89_h4_4_132
(br 62
x89_h4_4_141
(br 63
x89_h4_4_145
(br 68
(br 69
(k 8 21 0x923589707e13433c1983f14c44c4a8b216c16c2f92709e12a3ac971a413c1642484f1140fc5f1bc13c2985b0b217c4b0ff12e254258590b611e48c9384f1a42f812a6aa0e32c7488f08e13c6f1440a63c5171b61221d84889511e288ae24a164908530b623c1222284f1bc358278971a42f8ba0ba1f625c478451d417c2e8de0ea8c82885747c17c168450aa254730410ae348c60951d41e88f12523215d150950ae12a2885d0ac2546b0be11e378ce05f0de1151f1fe1222b8630ff1d41245d0b50e61d50f10f09e25ccf20c20c8684b0b60ea344868de1742186690d08a154630d63c8138951ba43425c6905f1740d48891b0951242f85d0a619c6304d0c62444a8ae09741c6591b09219c25c4a8911746f1b413c4784a8df09a37823c451d441c3689518c10c168270be13c478ba0d623c6709525c710490aa1b417d1d1920da17d0f09e07e15c2d8690561143185f11e2e82783d1ac81)
x89_h4_4_152)
(br 64
(br 71
(k 8 18 0x388690ea0e21943a8690ac2281887508e2345f04924610c468ba0930b24686509711a0941b8d94943dc8183712e2ed2304989e11c3786b474174498690b21943aa523c82c8930710d218c9704991a114278550ba3c84b8ca2d83489183108e25c328a615c1944f0651ac3183285508a1345f01f12e378358571741bc8b86316c174328b24881bc8d09311445c5505918a4b8910971222e8498ca1d4610258ea1542c82a87907a4891b08a17416c3785f47c8b)
(br 67
(k 8 17 0x6502e0fc0ea2183a84d43c2483103a85614c1f84916c9706f83d0de4a84506a19405c1f97622e05c2492e15c6102692e093254228c204d25c308ca278258498530ae3085b1544244b8328970d447c2084d12410c4984d1c41d51703285618c2584906a0b8da0611063284504906a368498cb0a645c2687548c790608cb2223540b8711b42285510f12e37c7522c22c308df07e0614948f8533cc2546e8290961643ba3617637c2788b32c24c2c9a642c9d)
x89_h4_4_159))
(br 65
x89_h4_4_162
(br 73
x89_h4_4_164
(br 60
x89_h4_4_167
(br 67
x89_h4_4_168
(br 58
x89_h4_4_175
x89_h4_4_179))))))))))))
(br 75
(br 84
x89_h4_4_186
(br 61
x89_h4_4_189
(br 78
x89_h4_4_198
(br 76
(br 63
(k 7 16 0xd21d48311e0441143a86d1dc244418731ac3882a8750da0c23585d12208a1543a8821c5250830be1dc1223187709e15c5d0350be1543588f0ee3081dcb90823483b8e21b52303786b45c2288b85d18c0f4228c21d43687716442c6d8290ee11c3446b0820d61dc590ff0ae2f91a0391ac238928b207e1a47121c17c8181e8552462d83886d0e635d1107e0de17c808dd24a3482285d20c3b912096224114418d611c224530be1dc85)
(br 65
(k 8 20 0x3088f03184f0ce1c447a4e118338510f21d42ea1e0c616c2b8610d61944b07124e18c9286d87111c3081ac7108e14c5d1a43745a84786e2089288388e0c423c630851d45f11f0e20711752506949c3082485f19423c328ea3988f9270e23b88c8510690d6174dd1250923288591b0e2114730dd17c890318492143488f82d8690f4610209763ac5d10d09e1246506507a1747105d1dd2306507a1d419c4d03109a1d4358ba0d636c268751a48f8771110e613c2f8772241d48b16419c3b85d04f48c2490f01e0b413c4104d0ca174298d21ba2f43083917c389260591ba3481dc8508f4646e8ce0923285f0671840ae8c8dd0a217c2e83d0ca3182284d1e41946b0452063992208a4946684904517c6790f06a0f20c44884313487)
x89_h4_4_205))
(br 63
x89_h4_4_210
(br 65
x89_h4_4_216
(br 73
x89_h4_4_219
(br 66
x89_h4_4_226
(br 67
x89_h4_4_228
(br 72
x89_h4_4_229
(br 64
x89_h4_4_233
x89_h4_4_239)))))))))))
(br 84
(br 78
x89_h4_4_243
(br 73
x89_h4_4_251
(br 69
x89_h4_4_260
(br 71
x89_h4_4_267
(br 64
(k 8 16 0x5b0c64947701e9662ec7b034c1b8531f40d4748d61042f8658bf096328f62520cc258218570d63d8ee4683882a96e0ea9281b8770ce30c1543187109e9282d84b0aa948f60630b61c47b08611c3b8e64483b82087706e3285f02ba3a12c1e86f0ce104198471ea07a12c5b2244547e8371be0e42f86b2447f08e8633dc698319ca10c1143687d0c616c6701f8f60cc259190d61823191a06e104619191210b63984b06b17c8904118612c8c8731c40fc2786f19a3a87920c0861d81b1760e618cfb03b0c439c238f50de0ec4d0550e63b83b8d612c2d83b8148be02b1dc2f89a1ac419221e487)
(br 67
x89_h4_4_268
x89_h4_4_273))))))
(br 78
(br 61
(br 67
(k 8 20 0x348550b60c216c570a20b6154759270ea1449505722e0a24784785107635c951943a42b81e4f32461942891e12216c9517c0a23284304f0da104691170f23188e0690a21e42b8610b64781d8ca11c2f4888be2682546524611a1e4570a22984a8128aa134124650c222610c6d0651a4771170821343b83b11a1441446d09519c6b10b22245c14c2084909a1443288d23c3b40e879454444859171da8c90621a09e19c3c8570b64185f0ca18c4842a9a21b4358772641723b8e90951ea3a45f1a211c2542f8a645819c1783b09a14d230eb254104308991ae3b86b8952262646b21408e16c2084910a1d411c652540a2265190954946b1fc19620c9509e12a3b8838691323188b0fb13220c4788607212c478ae03e37c8b82f07e3581f84f1b40a2265213447d)
(br 65
(k 7 16 0x12922208f45488a1e17224c868e906d1dc910770b4324788321e2208918f10f315c3b86f1292642349112c15c2683f2161bc328be1150ca1048f0ae24642c5f0911bc0dc208910da3386185f11a3aa320630764783f09e17c3386f19e22e23c38a523e81245d0da1da2082481c88f17c650ea0960d4512541262486ba1e08e3e89089317c17c67a324080dc6706717c49846a2a15c33c3e8de1dc85)
x89_h4_4_283))
(br 67
(br 64
(k 7 16 0x4b12611c1d8498be4a82549324216c3981264aa4e45c3c8c6344770338630e64a8771040ee8e91712a1262b8430ce1b46b04109618c0ae43437a0e4a86d04986a15c368be10a2546b1342543b83b92617c1d8a60dd0b61bc2992a3a4688658951ac1dcbf16414c348670534940a40a4350ce9083489e1bc1c8590c63e8158930391269391f08e09549c630e90a68c90603b0ce24c950951ac7f)
(br 65
(k 8 19 0x12a03a0b4488ee12623c6f0270ce2546b0e603086a0fc488488ce2f8468470d62481d1b41a223461047124750188910729181a867092234611143cc4d04911a0de45d2314417c0f42986f234238239da11a0e91716434c0e91708f23405311e3089517c24872328498ed0572542449184d2268c84784988f1246b18c3b46c8290420fc09a2f8750ac18c6704711e248f20f21941bc8091f0f2638d103391a11c3986b1da45c0e8b224e2783086522e11c6304b23a16c7726414423c610ce06a4c84790f19a1d52307549c7d)
(br 62
(k 8 23 0xf4428770ce1bc2146502284d0ae0f4930860ce46c530771ac0f4238650d6318d206508e17c4a82724c2984309507e0cc2586d1342548586d1ac254631840c83444a8630d63084210a19c1f88f08511e2e48c83309e3087d87212c2904f08e1948c8530c60d23585b86b0ea3d46e8d149c4102f84f24c24c430a612c194278c606946c1f853086358a21d642c3784988510c1d84b0a60ee31819c650960fc6d1e411e19c630860cc2585305f02e0fc2992607e14c792162c8298931a213c3180d8470260cc298430962c87e8da06f48c772642220fc2988f051214148c20ca18c368d20ae2fc3b8530960fc790bf16410a1dc2c97e07424c531a23788084d0961642b8670664c86489907a4042c87513c5b00e42c97e4a82f8da3447f02583f1841c8310430ce3481c8a202e084298b20a60fc3389e2148b)
x89_h4_4_291)))
(br 65
x89_h4_4_300
(br 64
x89_h4_4_303
(br 63
(br 66
(k 7 14 0x8d0920e42b8948a211e38810c398ca17c0ec6b1a40d6154398954746f0288468be1945b06511e1dc730670e23583585d1bd2502887119c2589284b08a15c328be0ca348248de0a61941245f1741944a85f1cc9302488d48c2886903909214c6518c3443288984308e3481c8c615c05c178471bc7d11d23224c24c1f51b0a22f8470a61ac99)
x89_h4_4_312)
(br 69
x89_h4_4_317
(br 59
x89_h4_4_324
(br 57
x89_h4_4_325
x89_h4_4_330))))))))
(br 76
(br 61
x89_h4_4_336
(br 63
x89_h4_4_344
(br 62
x89_h4_4_346
(br 65
(br 67
(k 8 16 0xb224c8d9090620dc0ac189a60ee218608bb0c13ac46cd31220e21ac3b89110c610570d62541944a88d484688e621e2442f89e1260c615c1786b0b21142688d086308731241764a84509a1d61244791b0e63290b04918634c8d09324412a5988d0c23bc0a84889a358ce018c3b88f0be5aa4e094338ca1262285d8371d619c4d0650f47903f22e12a1942f8790a212c2c89124c1e43b8861342b82885708617c1e434926308688951ac5b038a4e1941e846a360d62547990b19c0d61a52716c89)
x89_h4_4_354)
(br 67
x89_h4_4_362
(br 73
x89_h4_4_366
(br 71
x89_h4_4_368
x89_h4_4_376)))))))
(br 74
(br 148
(br 71
x89_h4_4_377
(br 70
(k 8 19 0x2cc2f8630711764986b1ce3683d81bc312222e4cb1b206f32c6c849054124bd02b07a1f82f86f0ca1b4289263f81242a8511fc4985d0ca08e15c318da1c41fc3886d17c1d46f0448fe1b4388d62d83782b86d0a2438328fe1ea1bc2c8d63088991b0de24644c6d0be2363f4608d6052124125232260c421c591ec12c4991b092308249130b22e821cbd0424942786f1c6389161121942c84903296e3646d0c122c2785c84b1162e8498f622a11c9284d0ae17c458b62361642b8491848306b0ba17c2b8f110524a0bc1f85f0de2d81645b15416448c1f8a23f824c388ae308fa23218c3783f0451764382488732c21c21c551161b47b06f10e298248ba23a11c7a87d0b63882fd1b184730498bb2422d81f8470be39814c5b23a0cc2386f2121ac7f12507e17c3782386b0b61bc7f18481)
(br 64
(k 8 14 0x16d1d17a1a611c2d8550e60553045709122e338338310331547d1ec0ac1b8d308607a194671170961d419c890671221f46b0be2d83385f08e39815cb723234c318471848303e9060ce214418fd1cc0e619c830b618c428c23784887787347420d0d06718e10c5f10d1bc6e87289a0ce3e90e08e20c428879250925e91d04d17c6e87d0c10ae19c5b06717e0fc36c5f1849306e86605d2cc4704897e2d82385f0b21251d0470b62a88e90e23a16c931112321ec7e8820ce2067f8031940ce5c85303a0dc3ec4890e2b88e85516a0cc1e8470920922d9120bf4943a91f1bc7f)
x89_h4_4_382)))
(br 61
x89_h4_4_385
(br 71
x89_h4_4_386
x89_h4_4_392)))
(br 70
x89_h4_4_394
(br 66
x89_h4_4_399
x89_h4_4_405))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have hfr : Fact 238 (cells c) true 0 0x10000000000000000000000 := by
    rw [show (0x10000000000000000000000 : Nat) = (Nat.shiftLeft 1 88) by decide]
    exact single_fact (decide_eq_true hr)
  have hfb : Fact 238 (cells c) false 0 0x20000000000000004f80000000000000000000 := by
    rw [show (0x20000000000000004f80000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 149) (Nat.shiftLeft 1 86)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 83)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 88 + 1 = 239 - (88 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))
  exact x89_h4_4 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4.result
