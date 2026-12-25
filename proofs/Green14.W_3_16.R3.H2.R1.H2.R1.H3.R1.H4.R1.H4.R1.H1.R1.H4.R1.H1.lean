import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1` (outer symmetry below x = 89).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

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
private theorem x89_h4_1_0 : ClosedState 88 238 (0x11880000000000000000000, 0x20000000000000004510000000000000000000) :=
(br 73
(k 7 17 0xe614c17c2a86901e2183488113c1ac2a88108616c1483112c05c3481488202e1a443072238368171ae3843f0171161cc2d8760a21e41481720a17c3486a0aa134188170ba1b44286e0521c43080f0f221423c810cc096758cd02e35c204730ac44c2d9220c605c9b)
(k 8 16 0x1e47308212c194388731b41b43a8d20b620c12c2a9ea0de6b83d8d20da1747321419c388388d23f8418691f41e40f60b8290fa2143906b4041583e83f0a61ec1f41e82e184388964380521044306a17c3304510e258398870d605c710f640820c4304310220c298f60a615c408ee174890810fe194208830c21c43c87d0870821343c87d0e21583e84d07f0a6205112061a46c88b8870d61f47705c9b03985d1c41747507321410c690870960ea388892043341e85d1fc1c4428fa08517c2c84108111c0f42e8e219a1042585f2242047d1ec8b02d84332c298630e60fa38c108cb1ec1f41f9b60fa42c21434a06418758cd0d20f2214730691f48b23c0ce3585b0c61cc3fc4491626c91))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_1 : ClosedState 88 238 (0x11880000000000000000000, 0x20000000000000004500000000000000000000) :=
(br 76
(k 5 13 0x318f21c4398750ee0e61ac7d10e0e61a431c3382e0847b0c71a64187f0212443542b8650e61dc9b)
x89_h4_1_0)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_2 : ClosedState 88 238 (0x10881000000000000000000, 0x20000000000000005510000000000000000000) :=
(br 85
(k 6 11 0x350de2247484d09e11606c1aa061d21bc4484f05f0fc1744a8b60f21544d4440d44785107e6c8458751a41144491b0ca45485)
(k 8 21 0x4991301a85d24c1883f03d0c2898591f424e10c6b0960ba2782e8ae17c24c6108f0623390209a3a48386711e09e1882284d0ca1745b1cc1f41cc8f05d16c23c631bc0ca1f41b12a0d447455081184378ee0ff23a1744a84b2043182985d1cc378268550ca254398ee348948630a61a4888731d40f47f85d0a211432c338fa2260d4348ee1d418c6f02b1d239826913096408da0934a43789b11116c49429a2605613c328c611441c3386922c4791207624c3385d0da0ba2c81b4211ac2883f0510ce24c328c6089444198731d44781e8fa3c83e83aa2240c3983e83ea2240c8b1d249c1983d03f0ba0631d42ea22338d903f0ba19c318d208a374398c10f22247705d2047f06d20246423c1f85336420436a220c62e42c8f2224104288fe216164448d24382183b04d0de4984b049a4e35c4485f0de23c530b30922d82292520e3a4730d30de3f86986921c85))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_3 : ClosedState 88 238 (0x10880000000000000000000, 0x20000000000000005511150000000000000000) :=
(br 62
(k 7 12 0x1fd2701c85922c2e85587719d2304584e464938338fe2ac1e8c222619c9503d88f10611e898fb1262ac8b12a3481fc6f83d0da2ac8b03d0da184671c41d61386908f0e217433a4649c1e8328fe06711e388350ba444ab13638c79)
(k 8 18 0x17a3d51f0830b21b44d06208314c1e8ab0b31fc438b61060e23f84593621c690418fe1542f87b13621c7707713624c478438218ee5a83a8770be23c3487119c1aa1c42a86724c6986c87109a1a4870671ec38c2485917c164348ea0d63b8338710551dc3d87526c7305f0651ec3785d0ee0d21243b85710e5a8c705d0d2398751b41aa1ec3883d0921547302703e369560750921949b09b384104870961541ec590c60921d41d8e63f92a0e21941484988b1362a8328711f617c6b2160930da3d8670ba348328550a23f8368199065587d82b8670e6478d307b24a0e62a9160d24983a8f50e624c2a8c605522c498e217c33c1ec751564d82288f0ea43826c6d10e1547f48c79))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_4 : ClosedState 88 238 (0x10880000000000000000000, 0x20000000000000005511140000000000000000) :=
(br 64
(k 7 23 0x458610922ea2e0f40dccf06a1343542e8aa22e454308ca0ca828328cb0e20e28d827a46096358da1171b4838370fc1162a8731d435c3491e0411cc34824867154950248ba19c2686d17c1b43990e08b1543c86d26c3c46286a8ba16a3683a85512a338fe1270c2458670e61b47d11511649c7a81f8fe1343b8cb0c21ccab)
x89_h4_1_3)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_5 : ClosedState 88 238 (0x10880000000000000000000, 0x20000000000000005511040000000000000000) :=
(br 68
(k 7 14 0x750921142e87d0aa2363bc4d85f0fa1260fa23d2315479040a3611c898cb0ee12626c6392a09e2e82391322c22c711b41a21c43e9d61942883893607a3c8ce19a1741542e9161163888f85d19c1e8810670ba3e8fe22a09e2546d07d1fcab)
x89_h4_1_4)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_6 : ClosedState 88 238 (0x10880000000000000000000, 0x20000000000000005511000000000000000000) :=
(br 66
(k 8 19 0x1c424e12c44a1e464cd03387b0ea758aa0890aa1441b9d63287903d882154258479126b82a849a360e4248328f21c473038a3e45c938fa07612c218550f514c0e4239060ba478650e21ce0d4790d72244a83c8891f46907182946c938950921c41c469038a3649c1e8691123c8be1ea0f66b83789619e399171051ae23c692041c41343287d1e44a8388950fa3488f87d2241168d8952047195608b0f61cd0b10b2043885587d1c63c82d88b08614c398711a48703b06e1242a8650960e23988104b2245587d21221c7f)
x89_h4_1_5)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_7 : ClosedState 88 238 (0x10880000000000000000000, 0x20000000000000005510000000000000000000) :=
(br 72
x89_h4_1_2
x89_h4_1_6)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_8 : ClosedState 88 238 (0x10880000000000000000000, 0x20000000000000005500000000000000000000) :=
(br 76
(k 8 17 0x3d0a212c4d81942484520c43c818ab1ec1ec5b0ea1f41f4771cc20c3b8750671ec908c20cd1362ac8902b1363d87109b1561d43b8e60e63e8da0d119e858ff0550ca47c7b1561c43bc8f8711f47907d07d1a43c8328951ae1f4730be42813c6d0d31cc1cc368b60fa194698451e42fc6990a43819c219ba3e41bc41a2a48c3d83887d1e41e43381e87109c5c83187910c9187b2ac7f03f04f444818d90e609636c558d208a17c3790a0c61ac3c89b11e1bc3982116c34c3286f2123b81a8510863f83283d08a1544290e16491)
x89_h4_1_7)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_9 : ClosedState 88 238 (0x12800000000000000000000, 0x200000000000000045b5400000000000000000) :=
(br 68
(k 7 19 0x8f83517a4743a88f84d2141e44b82690a328398691bc2f8cf0850be8681e43986f21405c1cc531c4154750921e825c372424642f8491740e69284d0ae124194bd06308e1a46f07e03e0d51d02717c6d03ca3e49c0d4328da2147f05d10a3e8414e50510fa1e85a88b1642e87910d0be3a8d71063d81342d86925c8183e8fe2145a8d723c0de1247309e23c3e83e83d1fc87)
(k 8 15 0x3684d12e0d20dc930370c91064587f49c13c1c428a1e0cc1e8790370830da26926394474184388410a24183b83312c729164283b8850f205943c1984123a1be1ec790ba3948b1d41e4214830d20f21983d0b21d4648308710ba0fc42859106498fa0670da3a8490c917c1fc6484d1ce394429160da474338d710a10a849260490da458e90f6419020e21146f8418c21fc0a436a4e01f116388368f60f41ec8e8691063083f1f41841e87123a1a4918308711ca2582286923e3c85984d35c8505f03e88a17d1b0df10a1547907922c7507306d1240fc248f20923085f9170920fc1d8fe1ca09a3a91623a134368932148121c1162691106e32c0dc2f85502290e17d271e40d619c2b8750f2878d701d89603c1b86920c3948703ca462283c86922c8504588224c4190210a0f26f8388fe19618c2688519c1144283b0c62d8498c20f2458811f48f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_10 : ClosedState 88 238 (0x12800000000000000000000, 0x200000000000000045b5000000000000000000) :=
(br 70
(k 7 14 0x3f9d21d214ccb1230c22043c8921163a43c8e20fe1f8918370c240c102918611543c90a0e24b84089704312e3885b04d0ee42a221d640c1b919082061116878be1f4418f60f21062184f1b22061941f8851fc1e45b07f124308e923c48c698410c242c870478871e44b86d07b1fc89)
x89_h4_1_9)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_11 : ClosedState 88 238 (0x12800000000000000000000, 0x200000000000000045b4000000000000000000) :=
(br 72
(k 8 18 0x1143486d1261bc31c7286d06718c7309309225c1985f22416c0ec6b0de18c3980d08519c36c448ba3e825c5524a1cc378338c63a82d8530cb1bc2f86b0531cc4b8671e41bc3187308e0c611c7506917c249020fa0fc2487507d21413c2286907d164408ba10a338fe0ce0fc4b842a2232c19c7f23408e234931b20fc2482387f09a428248d2418134e516632c368368e52140ec418932041a90e0891b43a88d0e90b22245d0591123c82485d1342247d03509a1648722c11c728db0fe0be3183490209a16c348d922c8f)
x89_h4_1_10)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_12 : ClosedState 88 238 (0x12800000000000000000000, 0x200000000000000045b0000000000000000000) :=
(br 74
(k 7 14 0x7d24217c19c8492122a0ce3096a0f61242f8751cc1242f87525c09c46844a1219c6d03085119c2c8c90690ce40c2c8891ec3a91623a2246b90a0a621424d0904910a37c698592264590e12e19c44c8b23c10a338392122262246990322c91)
x89_h4_1_11)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_13 : ClosedState 88 238 (0x12800000000000000000000, 0x20000000000000004590000000000000000000) :=
(br 77
(k 7 16 0x1170aa1947782484506a3692703f0a619c3987f07f0e62e84990320c1cc2e8271b49123e09234c2d8710c21b417c2a8491cc4389125412a1c9171de026124178c238c8106687f0f29389710247c308248672444a8ea0711cc1c4610f20ce46c1f9222047d02d92209a1f4730751e421c2485d0e2368248fe0923043892e448659070e23a48d)
x89_h4_1_12)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_14 : ClosedState 88 238 (0x12800000000000000000000, 0x20000000000000004580000000000000000000) :=
(br 76
(k 8 19 0x7d0930590ce3b8da1843a89503ba1e35c3a8e61090a21ac3983998a87819c431f419c8d0da1d47904986b43c474670f235c1b43b8ea42843c36a360ce164608aa0c61b47912a19a1cc751ec18c1f43a8d621413c348e610a378671264883b8690671b4388730f60da3a83988d2443a4808591b61d46b0911e49704ba1e404308951224786283187111e1a81d86945c3ac2a8fa1960fc388690c21dc790851bc7f08d09324419c85037122308428fe0d21643b8e61d63bc7920c0dc4b8730fe1ae1744a8711b489)
x89_h4_1_13)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_15 : ClosedState 88 238 (0x10820000000000000000000, 0x2000000000000000f58c21c100000000000000) :=
(br 57
(k 6 11 0x938668792241d44c90609e5181ec892f41743a9ca09a1743a92224e23e2f4329121d47289118c1042c8750f649c4483a9063682646509a1223486d0ba15477)
(k 8 18 0x5b0898590de418194990a21547702a8ee3583782485d16c3585718c0d6264770aa174378d248842c8d01a86b1dc379221a46701bc3193219c2e8df2444384185d0ee194339823081947b08a1543782c86f19c358328ee1743c48d24e0350b215477244349460961643083b8cd11a4c83183788d06e3b92202f2442288720c2444194649c6d0938511340ec2488a0f42a8718b922a2e8438690c6174650c50ba04e124510d60ca318da0de0aa134288870ca938f60921743d8f11c64348d0c50da1949911111a518f20830f6938228990c63c84c84c8d6368154348ee23212c6d0c6488488450c61dc308690f22646706b0260fc4c88306b2442f42f8d2154a31d41ec2d86d87524411c488c119c11c489010450b62e8da08746c1645d0ce0c63d8f21964444387505d08e3686928c89))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_16 : ClosedState 88 238 (0x10820000000000000000000, 0x2000000000000000f58c21c000000000000000) :=
(br 56
(k 6 14 0x8d0c621c5c8650d63c86b86b19c2242c8550d6368610890ee394730732424549909905d2243d8bd11a51819ca311215475)
x89_h4_1_15)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_17 : ClosedState 88 238 (0x10820000000000000000000, 0x2000000000000000f58c218000000000000000) :=
(br 62
(k 7 14 0x49c0fc2e8db13245c868352440bc388ce1d217449cc10ce244610e309919436c890763c81c44c97a3981783ca4e47c0d42391206a488489010f22c83d86519c244831b40e25e81c8691c62244c8da1cc43c0983305e1d42c87b1dca3)
x89_h4_1_16)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_18 : ClosedState 88 238 (0x10820000000000000000000, 0x2000000000000000f58c210000000000000000) :=
(br 63
(k 6 12 0x2e8550991e41543284f0b21142e91207a1142e8650e63888f927087224194711b410e1cd271e21e4751130ea4883c83a97a36c7d)
x89_h4_1_17)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_19 : ClosedState 88 238 (0x10820000000000000000000, 0x2000000000000000f58c200000000000000000) :=
(br 64
(k 7 18 0xcf0714848b86307719e1ac2f8490ba0fc3e9050c606e0ac750490ba1f4832441f42b8450aa18c2e8499a609217431922122358e60871be1151b05d24418c918d323e2447311a3080d4448ca0c621c6d0ba1d42248d0451f43d94611a154234518c617445c28c6308e3688b8d60d61cc3186d24628c751e41242e9170da0a347c8b8ea2447f)
x89_h4_1_18)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_20 : ClosedState 88 238 (0x10820000000000000000000, 0x2000000000000000f58c000000000000000000) :=
(br 69
(k 8 17 0x1723591a0b249c288299221fc750870e61d4630771221d42883a86715c398d51543083a8ba1a423413491028d232e42c8b611a318da12221a28c398ea17421c8d0490da234631e41ac18c358f21d46a8731c40c21ac8d07a47c2e4438a3096368438aa12237c368cb1463a88f8750da38818c8d05211c3c8be08a0f46e86d1fc0c68d88d1221d45d20444c3a89123e07a4688f89102e868229023e87d90f21a0d23e8678550da1f46320e47c1d45d0a320489)
x89_h4_1_19)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_21 : ClosedState 88 238 (0x10820000000000000000000, 0x2000000000000000f588000000000000000000) :=
(br 74
(k 7 12 0x310ee8d8698430c213cb50890b21a46c91607610c0ec448be1ec1d481041124328fe0be1ec2b8991aa1164484c8491fc328ce0ce22c8186908b0ea448710672641ec2a86f0ea3f8da04e1fc8a83f8be10c2646d03e98219c3a8f61a63b48907522c7306f1021742c8690ea464204630e636491)
x89_h4_1_20)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_22 : ClosedState 88 238 (0x10820000000000000000000, 0x2000000000000000f580000000000000000000) :=
(br 75
(k 7 17 0x1bc3d8878911161bc490ba0f605ca323422c3185f20406e28c8124e1ec1bc3d91a308690df08118c1785b1b41ec7485d1461a4174811d42347101884d0d23d47b146146338711e40da2346b9020f21346f0b60b6234630ea08e1751f0350ba1c4692240be4085108d1742351908115c17c9111b0e2378750da0a6144690fd1d246c388c60ea338338ca0810e2158d91ec95)
x89_h4_1_21)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_23 : ClosedState 88 238 (0x10820000000000000000000, 0x20000000000000007580000000000000000000) :=
(br 87
(k 7 13 0xde8983d9269382e91f0ca1b48904d0ba17c4592224e47c488670ba37c518ea0ba1c4338388f628c244771f4092679171061d2224930711948d08d0a32f409e2f87918c0c6838d61f40ac1f85d1463a845a2e22e1f4930fe408308630ee1fc3e88b093224488810ea1024692a11a06e25416c2f0e52444907d12a8789188912a1382343299e48c4a81788924c5f0951d499)
x89_h4_1_22)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_24 : ClosedState 88 238 (0x10810000000000000000000, 0x2000000000000000f7a98a8100000000000000) :=
(br 58
(k 6 11 0x14c318428b61840f4730468da1543081b8551e4608428b63d80ec851821cc2b8951ac0f21bccd23a0ec3688d07b184671130ca18477)
(k 8 19 0x12c6f1261ca2983286f09a2f85710108a35824c370961144686f11d082234770be0ee18c498eb0de3486b02290a3047d19c1442683291b11a338268de18c1bc318cb0ca498eb0510fa17c238d636807615c850b23585986311a1443486d08d14c498468510ca358ce08911a3386317c13449894849214234671bc5508d18206f12c1b8378be2348507f84b0d23783e9263687286f0b23588e8570ce09512c1b8da12a2f8ee2d817c329261640aa1b44287a448770cb236174358fa06f35c3292a15c08e194890ee1f4194950470a2358ce3980bc2285b2142fc2d86f0ca1647711a308298770de3942a8378c60c61945f0e51ac0ee728571cc11a3e8690c21b62f87319c7902b08609a18c670470ca1bc468da11a0370ce429a244c5502490a11a1f42a8da2d815c4aa4221e2542aa1618c43c2b89516c7302f10a4a42345b18419c1a4318be1cc1b8551e47b))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_25 : ClosedState 88 238 (0x10810000000000000000000, 0x2000000000000000f7a9828100000000000000) :=
(br 67
(k 6 13 0x2ccd306e3ac2d8d709e0430c66688505619611c4f08e88546c658b60c63587b1b41b44281ea1e1647306d0ae0f41783187b12c24c590e630831824ccd0550f50f20244c79)
x89_h4_1_24)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_26 : ClosedState 88 238 (0x10810000000000000000000, 0x2000000000000000f7a9828000000000000000) :=
(br 56
(k 4 11 0xda1ccc710f0370be1bc2a87a1f4179010ce46479)
x89_h4_1_25)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_27 : ClosedState 88 238 (0x10810000000000000000000, 0x2000000000000000f7a9028000000000000000) :=
(br 71
(k 6 10 0x6687d0d21e8d90e21d41442d8890ea1c43788d19c17c378268aa1f4338690ea3c83c88d1ca1641bc670d21d461)
x89_h4_1_26)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_28 : ClosedState 88 238 (0x10810000000000000000000, 0x2000000000000000f7a9008000000000000000) :=
(br 65
(k 7 13 0x4b09a0ae16c3708908e174690371f409a1b8448d22342347d19c21c348371ca06e3b8f20ca0822343285b09a428790791ac33819d23082174268d2308188e50b62141a44290f1ca1dc671b215c15c790571ac114870791c473)
x89_h4_1_27)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_29 : ClosedState 88 238 (0x10810000000000000000000, 0x2000000000000000f7a9000000000000000000) :=
(br 63
(k 7 16 0x4282e431a3a1d46397e36418c2d85f0e61a4224550f445c378950450221246b19c42c10a8e97e0cc2281e88918c1742088506e2346720c0370c68e97e1fa18c088ce0f47d03397e20c398e202f082468d10d22243891e1b232c198d307a1c48707d2320922a88711b10e18c658be3c823c3c98e3046681787919c388208953647b)
x89_h4_1_28)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_30 : ClosedState 88 238 (0x10810000000000000000000, 0x2000000000000000e7a9000000000000000000) :=
(br 84
(k 8 22 0x11b0c242c318790ea16c4683283290a45c4a86d09215c3a8ff10f0ae2543a8fa3546b12905316c6f0c70422cc1b8630ce06e1a41a8f210c3ec1a8e10c20c4238b63d84a8338fa1e47308d0fa16c3d8951dc0ce5f82986b1e4378e221e0b63d86d0e221e1a4790951dc9306c96645c3084d03087a1cc6907347c3b8590790de1b49321c3ec8784f17e08221c8d0711f4831050de20c6e86b8309063481b8fa4780cc7d21e0c21dd1d0411bc418cd03308619c690d50be19c218731c47f)
x89_h4_1_29)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_31 : ClosedState 88 238 (0x10810000000000000000000, 0x2000000000000000e7a8000000000000000000) :=
(br 72
(k 8 21 0x1948a84d1f429812c498da16c8712908a1642783320c24c368ba0da3082b8530b62342f8f208724c2588310a16c6f0930ae1b4378c60ae126818ed0c60ae1b41ba3210e1b42b84d14c09a418572022d8ee0be0fa638630ba39441c6d07d1dc7308d0590c611c3b87343c2b8490be1ca2342a84d184378d60774a41880ec3690a1dc3589a18c7e87907e05711a4289316c67083096174378610ce0de398628cd1dc1942a8851ac690229060fa13c6b0ba1843486d0be16c3f44685b19c1f4630de0d215c7310e0d616c772a415c358328730a62d816c4d2520dc671130de194771d42322fcdb18e1a42c86315222a3b8671fc1a41e8670ae3648f)
x89_h4_1_30)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_32 : ClosedState 88 238 (0x10804000000000000000000, 0x2000000000000000f5b9848000000000000000) :=
(br 57
(k 7 17 0x3f4448ed1c211611c338d215414c5f90f0ce8488c8751262788383b0ce24c6508d8561aa3d85a8c90ca388674743d4898330824742a86517c0cb0ac29a3641c268498ce0ce3d8de0934246588b23a23a3d87106f154348da0109823f46aa360aa15c7a84f1c43f424c5f0de3d8671f40d21351d0ce194164751742f40f82f0ce17c174338fa3b8348530ba15c378750369823d814c3da263ec870f51545b)
(k 8 17 0x530f63f46f8d321213c10e18c3ba361261dc358358ba0a618c3587749cc11841443087703e8e215c1f46b05511a2f8693241ac6483d8711f43d0290720d28e89623a32486912226224124288710f6224690c63a82e8610d21ac388750922c91602a86311a6483d0692241548e8960923888a83d1d43ec5922c3ec9390316a3092116c0b644c8709618238824c8987121c1d91604b0ac4701e1161b85f061093144188718822262c8391f423a1d42da3640c6f1030ee1ec0723d8490ae1dcc118e1c440c8b0ba2a8818611a40de758630ee32c3885b06319613c2d8710ee5a8c706922c891b40332043787b09343c5508189343ce10c705122c4986d1a43848e8388b6116348be1f467))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_33 : ClosedState 88 238 (0x10804000000000000000000, 0x2000000000000000f5b9808000000000000000) :=
(br 66
(k 6 13 0xe20e25983b10212638c2785f05b1264382f8e61ecd709343c1ec3487311b0a234d0f12c43c378d70ba43433c1f8da4483e86d0ee1ac3887b4041a43786884b424708388b61f467)
x89_h4_1_32)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_34 : ClosedState 88 238 (0x10804000000000000000000, 0x2000000000000000f5b9800000000000000000) :=
(br 63
(k 7 21 0x890820ec870f61bc0e22a84f0ca1642f82f8e68e86982d8ef1644b0871441242888906e17c2044b0b21ec5d04907623a17c7318c1646e83d0a6174610870f62fc6d11a2364a42185f0da1441242f82f1743d82e83d2241ec4388112c8507b0963fc708ce04921c0ec5509611212c318be458898490650923188e83d1cc8c83785b164750511ba18c608891c20be3a8ee07344c698390b22347d)
x89_h4_1_33)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_35 : ClosedState 88 238 (0x10804000000000000000000, 0x2000000000000000f5b9000000000000000000) :=
(br 71
(k 6 10 0x808510de4282388d0ea308648550762261847d0ea39846c248710d2398468c22d86085108d1f47f08d19c17c398690690e66486707d1d48b)
x89_h4_1_34)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_36 : ClosedState 88 238 (0x10804000000000000000000, 0x2000000000000000e5b9000000000000000000) :=
(br 84
(k 7 16 0x8e8670672241941ad090be19c8d0f50de16c2581f86f46c348671ec24c378550d24744690e0aa1642e8870e21ac338690870ce469160ce45c1bc6b1dc2341b85f23a1a4438ea05d0da8e8e608219c15c870d60be18c7707523619c1d8f622c398fa06a084084149820c41983d0ce22c7f0550de1448486b86f46c1ec6491619c8f)
x89_h4_1_35)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_37 : ClosedState 88 238 (0x10804000000000000000000, 0x2000000000000000e5b8000000000000000000) :=
(br 72
(k 8 20 0x34861096438571161162c87d0be1741842b85d0a61a42f8ea0fe1743087d0a90ba14c7516c2143f8a921630c328438960ea8c822c331646b06907615c0ec2b9123182b88909a16c318428d23381e84d05709619d1d0be0d22e8e610e1b68b8510d2112318699131523a824875116358ee0571d4838db07208e464690a210a1d44b05f0a22c83587307a16c5d0c636814c19a260a64383b0960ba1f46b0b619e1b4631bc204439031070ae898731860fa4248d8590aa8c8439521ba1342a8671a48f)
x89_h4_1_36)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_38 : ClosedState 88 238 (0x10804000000000000000000, 0x2000000000000000e5b0000000000000000000) :=
(br 75
(k 7 16 0x5f05d116398338288891522445d0630e622c8f1d419c398338ea1bc6911312223c3983a88f1a4548d608d18c378751fc18c3985b11611a3386b1dc2342e85522222c3b8671b408a18c698920ce2f88481f1d48102f90215c80848a3207e144692141fc3788f08b2343690d1c40962a437a3622c0e21b86d0a6398690c31543382890a2047b)
x89_h4_1_37)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_39 : ClosedState 88 238 (0x10804000000000000000000, 0x200000000000000065b0000000000000000000) :=
(br 87
(k 7 19 0x1c8690690a20e4248178670d23090a0d63b8359161d61a47d1220ce2442181b8c624c3590202f42c34881122438848490d20e24388b9023a81947308e0ea204970914441d4488ba4784086f0691d44388e87d0de498b210218c4985b116468378630754641248110e2342c8fe08d0f4278910b21d41cc8110e24c88845a1a448a9)
x89_h4_1_38)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_40 : ClosedState 88 238 (0x18800000000000000000000, 0x200000000000000075bd500000000000000000) :=
(br 64
(k 7 17 0x7504e0fc3d8938792141dc18c6109a45c1042c8711d49190e07a1e41783b0821343d4208871ac2c8470d11464187d07d4343d42390a4581d48701a1743d42e84722c1e8fe0831c43d83f0921741ec7914608348c3e8b2214339260f20f43282e86509a418418fa11c8f)
(k 8 19 0x562987f0d21048b02b21c0e41781c82f24c4187f0750ca1144190e14624c268438439fe39c4986e918f209a1443388325237c1783703797a3886d08a05e3c81dce508a1b48e83d09e4043e43587308a1b47521c2323882890e1141c86b8831843481d83a8613c48a9271e4a303a86d21c7f07907a3942585183d1d4238511064590a10a3a42f8428f605c1f8df0ba0560fc3890e21a2148f83d0731d48b0851c648ca301f87121c3b88508a3d47f07107e19c2e8851d228c459063e82a8832460c20ec6d9170670ae22c6909309a1945d08609a0f487214214328872323a820c318ea1142e85710e1a43288b1230c222c7b1f48f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_41 : ClosedState 88 238 (0x18800000000000000000000, 0x200000000000000075bd400000000000000000) :=
(br 68
(k 8 21 0x1bc3a82184b0ea0190a08e2983f0921740ca2142e8590ea1f46f44424c398398d21d47109323247c1d8498b23382a8690a61cc770bd0760a62c8770fa3d82142687d0a21c47b0ba1d41f46907e4581d51b0d20d24581c8711ec1f9060de1a4429110a21160742c8f63f84987d0ea1641f50d28c1c41f8728a61a23d86887d076164a30368ea1142a8ee0aa1a44f21c08e3885d0920fc3387287d1ec3b4a320442c1f8571ce07e1343e8f60f611c2a8ea1ca28c7c8d121c49c3e83d2048f)
x89_h4_1_40)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_42 : ClosedState 88 238 (0x18800000000000000000000, 0x200000000000000075bd000000000000000000) :=
(br 70
(k 7 15 0x7e2261c44103f17c1da0f4410be2d81f8fa05b1bc3382b91e18c498aa1ce24c6d896096154208eb0fa3d82583b0f6124838791840be3d84307612c418eb1ca408898510b216c1543e8f60f64483e8f221a2248128c0aa1043e83e9461d40b08e08e4081f896146419160960fc8b8650fa174428409463f83083f91614487)
x89_h4_1_41)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_43 : ClosedState 88 238 (0x18800000000000000000000, 0x200000000000000075b5000000000000000000) :=
(br 75
(k 7 11 0x6524c3487191111e3c8458510921a47b0de4280f42685d0da4585e86d09a2f8852040561847b0c6071124308b621a11c268710b24583d8db0ca2143c91e468468850d61842c8830d21e422c811d40ea8d8388ba0ea408389160de1d48690a23c89)
x89_h4_1_42)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_44 : ClosedState 88 238 (0x18800000000000000000000, 0x200000000000000075b4000000000000000000) :=
(br 72
(k 7 14 0x468670fe1a4378468691dc4382c8f50821dc26902182234498268ba126414530ce1261343490a28c5f05322216c3182986317416c2982b0c6518ea0a314c1a4d52220ee1ad070590821343e88d1748b09306f214888671d210a3488701d28c8906b12636c2145f0ea20c970812320ba3a8408fa21c8f)
x89_h4_1_43)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_45 : ClosedState 88 238 (0x18800000000000000000000, 0x200000000000000065b4000000000000000000) :=
(br 84
(k 5 12 0x1ac3d84191210a0ec4490e19c10c4191a11a1944188716c1d45912608e2043e91607e21c4991e0fa21c7f)
x89_h4_1_44)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_46 : ClosedState 88 238 (0x10808000000000000000000, 0x2000000000000000f7b400a100000000000000) :=
(br 64
(k 6 17 0x67414244630b22f81f8670da3a88d89204d0a6398410ba0dc09a8f8aa1a439c2685717c2c8248591d4279161ba394769110ce3c88e87509222c3c90a08611c3b8490ba4486b8b3192246244818410d24184590318c8f)
(k 8 18 0x9108d08d16c8508d12209a428611dc23642883182328488610ca11a16c328611dc458c604912c2a84288d17c2142e8490be488de04890a144930499221448d0c6055244318ee0492142f88d1bc2c8174850c622c1748d184328d621e1d247c23912244244590bd0a235815c890ca318d211224c4886d8c620c0965985310624c850b62261242f8d6226458318d2122308da03b24c378530631a4194838492247308b08a154329110ce03908e348550be1bc4690a3c846c2e82384d0ee429660b21a44482b9923e45b11b0b30f22e86d18c1e4368e607919c19d1b0ba3581d8490ae1a43982b8c64348b0748f112c208690e6418ea0910821346f091174122378be1cc2446b0512261641449106e1ac75085184174448488c63284288683d0aa134750ba3c82a86305510a8c9130911d46906b10a144308792348f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_47 : ClosedState 88 238 (0x10808000000000000000000, 0x2000000000000000f7b400a000000000000000) :=
(br 56
(k 6 11 0x3187504d0da234930469261d45b0751ac22c334930ea1bc408820894747e88f1cc1d43991911e1bc5510f0b21ac3a8d208d24c318890ae1bc5f)
x89_h4_1_46)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_48 : ClosedState 88 238 (0x10808000000000000000000, 0x2000000000000000f7b4002000000000000000) :=
(br 63
(k 5 10 0xd48906921444c6f0da10a23c750f205d37c4283291e18c3791a1c417c214368ea12481)
x89_h4_1_47)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_49 : ClosedState 88 238 (0x10808000000000000000000, 0x2000000000000000f5b4002000000000000000) :=
(br 81
(k 7 16 0x11b1cc4188923e49c0be488491d6184369031120be124328fe4682691f0ca49c6908d12209a1dc949a64284982f91a214710410ca0d4268590d2224428710911122145b0d63a8248e32261b43487523e1b62448d0931ac48c2a90a3c8244490ea46c81)
x89_h4_1_48)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_50 : ClosedState 88 238 (0x10808000000000000000000, 0x2000000000000000f5b4000000000000000000) :=
(br 61
(k 6 12 0xc90b24586714607306e1042a86922c248a32041028d91111a1021a4a31e43f4458d10d21e428c5521444c3c8550d21cc75)
x89_h4_1_49)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_51 : ClosedState 88 238 (0x10808000000000000000000, 0x2000000000000000e5b4000000000000000000) :=
(br 84
(k 7 17 0x3386f0ee1cc4182e8772360be1342c8510d6518831d411c518488e61dc3783b8ea3487590b1223a424ca3224126448690aa1bc3b8e209228c4890223e4048c86d11a3f8409110bd02e234a30e23c8234672361e43281b8650d63a834875082154358e22047b03391a2041462f8370e63c8838a31a419c910cd0e62448923c0b23c83c8931c43088307b1263488e84b0ce1748111a0ba19c3d86b1d48b)
x89_h4_1_50)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_52 : ClosedState 88 238 (0x11800000000000000000000, 0x2000000000000000e5bde08000000000000000) :=
(br 62
(k 5 11 0x10a0ad290369822d845016c1da36608b70572141ac710571ee0ec7b21c1024488528c2dc2b87106928c83)
(k 8 23 0x1b421e1ec428d210a388144318aa1a4398671e41a4388ee23e3fc2485f20435c3a4a30d2369260a619c1983700a12c318410aa10c7c84288e0e21bc5d02b8470ce2a85e8e117c3fc3785d12c1c49485d0c6208f609a14c5e8431cc1747c8471b408624c2e84735c8e9021dc0f62140b99e414239464488784f0de1a43683c8378e643c8e86d22443c12c348da519060ee1ac8b83991f08613c7b8df2041048d8810770d46d21604f124868810ae1ac1343686b1cc3b8e20920c41c83710a0cc1a8711a438c408570921c48d8730429a613c2d8ee0e620c3111b0521b4550763a88d88510242c38946073314808351a242c388f202a87504c290530e228c7708e10c11c408da4480a47506a1ac1e8550d520e1cc288751c40f4388d20561e42a8da23e448f64382f4248710de0cc1b45f0f2434930930570e624c7908a1be3a8238da1463490e0a210c2990508e0a615c7704109614c5d22459))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_53 : ClosedState 88 238 (0x11800000000000000000000, 0x2000000000000000e5bda08000000000000000) :=
(br 70
(k 7 19 0x11305211c2e8611bc8586706717c19c5b1d602a87a3c8430a63d819c7b09e0ec758632041e41d86f09a1b66381f4790ce2b82f9021946b06b0961b43d835902144204630810660945f24c154204328d61ec5185706f0aa2d86712623a28c5f21430c2587d0e50c6408ee10219c5187d0f641887)
x89_h4_1_52)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_54 : ClosedState 88 238 (0x11800000000000000000000, 0x2000000000000000e5bda00000000000000000) :=
(br 63
(k 6 12 0x3b24610a1147303d1243ec228510854941141e86d21c239120e721c4288928c3b812c3383d224224a32040ca1f42586f2245d08719a0823784706210c2d86707910e194338fa20c8d)
x89_h4_1_53)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_55 : ClosedState 88 238 (0x11800000000000000000000, 0x2000000000000000e5bd800000000000000000) :=
(br 69
(k 7 18 0x6685d1c43581a8450ba408850890e22043488f90717c3d0dd1026490d03f0d22042a8348ba2144b05d05507a3d86910e24c590731fe1c4348ce23a174669290ae12412c4390210e868ea05d0f26790f1fe51821c518672043483d1f40f42a8a31fe1ac40c3384b0be1ac1e84d0b21043e8ae0822483185f09619c519024684083f10f0a6258630cd1a43e833885234830750491a42e87911a0ba2346e9021f47f)
x89_h4_1_54)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_56 : ClosedState 88 238 (0x11800000000000000000000, 0x2000000000000000e5bc800000000000000000) :=
(br 72
(k 8 21 0x898751ac2d82d8de0962143f47506b1342d86f19c10a338250de3486e85118c10c2985b0be1bc1084b0c60941ac2e9263684286f0b618c7a8fa1ba1b43e85b1cc0a62586b2321043183586724c1d85b1dc11a1d43e86e2142141290b424339462522343690d1464382286f0c616c28c870a64482046c8932dc4285308512416c6706728c8308d0ae4a424c450960b62883e86b04a2e81cc671a4378469071fa3184985321c518b21fe3f86e85f0ba13c8e840a1a0a6448690fe1f48b)
x89_h4_1_55)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_57 : ClosedState 88 238 (0x11800000000000000000000, 0x2000000000000000e5bc000000000000000000) :=
(br 71
(k 7 16 0xba41c9086b02d8611bc3f8670f64681741ac8d0de1cc411ce42811c7110a35c218a30ba184551090a217414c5506e1cc790c904d20c43c198671e4518d20470ba28c690a31541a46f2040ae4287b07b4847a8fa12642c2683b16609a3983e9d61025184089e23e0946690f45c8705506f35c668a321e1460dc7d0470f63988588121c8906f0a21741bc3ea261464382c8651a491)
x89_h4_1_56)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_58 : ClosedState 88 238 (0x10801000000000000000000, 0x2000000000000000f7bcb88600000000000000) :=
(br 60
(k 7 17 0xee11c14c6f0930a22344f11708e1bc7085107e3485d0ae17c2043485511a0561241f8531bc1f427926174630533f41f410cb703f0d22e85320c18c3e88d06307614d1112606d3146919c1f41251b0ce3582dc65a4a4443b88d06b14c1bc5d0bf0ca1dc6716c0a24686304986a19c6f06b0de33c3190224a46418c450a22984087e08107e3383192614c418ba07e14c4087715c59)
(k 8 18 0x36c2b85308110a13c2e85318445c3e85709e1446d0d20cb2342f8810961261f5131bc09e44d0709a4a412c214930a28d8530ba3f4092408c70de3481f45f0a64682f8da3583d4931230b21246f0ae1a45b0c31290360ca1bc2ba2e498348810cc1d85312902fa261a43787e14c4b0930961a4298a2252134590288de15c5b0930691262490f1ac77043c512263b81d87d07e1743791a0ca0cc8c88d0763582789311a0ec810551021f41f82109e2345711909a11c2b84685d1ac6d0510ca2046918c1fa408510ae24c214228da1fa3486f0691fa1147711a0930961ac8d0ae1743489a18614424c4091a3184685d0ee18c3786916c6708d86c8ba19d290248ca1b43e88d44c24c204f70ce1bc1887d114364468c60a619c4d0fd1290da2e84b0a215c234450de4285f85723617e3385316c12c268450a20ca234630b20ae2d8ee0b50c28b83f0c607e3586f1a483))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_59 : ClosedState 88 238 (0x10801000000000000000000, 0x2000000000000000f7bcb08600000000000000) :=
(br 67
(k 7 18 0x1268e84f1da14c650ae0770ae13493096368228550ca1b4248c607e14c248d617e0f441c1f8da3783549309a418658571fe4348d0ef0d620c498218931b41246316c13c3184509a1b41a8811a41022482b0930ca234531842cc3087707e1262482a86514c590e50de16c13c610d61a448c348da08212c328c31dc85)
x89_h4_1_58)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_60 : ClosedState 88 238 (0x10801000000000000000000, 0x2000000000000000f7bcb08400000000000000) :=
(br 57
(k 7 15 0x6910232c1a4490a62682484f0be1bc768ca23a3b4850511261a42c8652361e43d0930ce1bc0ac811f41020e4cf1c21bc498511742dc2f86909e1bc1f4408ce05e13c2f86f174630cb2361f41dc2b0922142e85316c41c3382b0a60ce2e8c224632c258349861642149309306f4940d06b1261645d05d18c6d)
x89_h4_1_59)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_61 : ClosedState 88 238 (0x10801000000000000000000, 0x2000000000000000f7bcb08000000000000000) :=
(br 58
(k 7 16 0x11a2984b053232204658310d22141a46d1cc46c6e90d0530fc2687a90a15c8c88c8791b4348d60d6234234298ce4045b08108d14c2586b0732141cc5b1bc2341d8570ce1a41746b18c09e3acb30369a61cc81081434870338851ac1d83306b4643488b8350de21c13c378d6298638370ce3181ad2917214c318b618409e358530c612c18c4920477)
x89_h4_1_60)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_62 : ClosedState 88 238 (0x10801000000000000000000, 0x2000000000000000f7bc908000000000000000) :=
(br 69
(k 8 19 0x1343e85505519e0d43e8810f22f8298e607e0fa8d8288811ba298498923582888d09311a2a84d19c21c1ac3391a11a3b8570ef14c5905504f234630731ea24c3e8530ce1dc6107d01f1e41e44912507e2b86308d19c5b0408c61843382783b0a6398398790a62c83185b0fa358ba08a1dc2f85d0b21346908d03d1023e86e9230a22686085d0ce3584685114c06a298551dc124691d4424898470570f23b83189341c0d8338b70ba0fc8d0aa1a46d0770c61a44683488d36483)
x89_h4_1_61)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_63 : ClosedState 88 238 (0x10801000000000000000000, 0x2000000000000000f7bc900000000000000000) :=
(br 63
(k 8 19 0x3b06111a328458b217c22c8149416432c3486f07e238318fa0ea1bc3285b0c60ac4391a8880c4810d20fc45a3603b2047791307212c1542c8811bc1542c879114234630fd1d43341e8a2298048690692044903187d0ca469191822045d0511d20fc0ec2984b0663a89485518c3591903308212c31902092154690370921e4408b23b83e90f11a1ba0fc3287d0ba1bc468408c6888ce05310e1ac2d86546c638d504910c21c510c70962f90a0d231c3788705d2042c82e8c61023b8e60ba2346c86708d21483)
x89_h4_1_62)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_64 : ClosedState 88 238 (0x10a00000000000000000000, 0x2000000000000000f5bd400000000000000000) :=
(br 68
(k 7 17 0x20c3d8770d241493818c43851414948dd21a878399fe0553fc278b211c1544185b10e1cc6699e19e1a43b84717c1cc3c8810d243c3a85d23c3bc6790a0651a42e8810f64941a8591fc24c4285b11603e1e42d8ee38c2e8470870b63d8478472047d)
(k 8 17 0x116474178438b20d23388f0ba1fc21c1a84520c21c6d08b1061ac3d87f1230d6164930651a447a4e0de21c208718770ae3888f8770ae21c5108b11e3081e8831e423e1c447086184368d204b184404398831e422c328d22e8288650791740f28f8aa0e4208610791a4368f607a48c288f90f649c368fe4284188b03b88b30420c690d61fc3d88f49c38c2888b8410da308308f60c21b46908b1c4851d40f641c2e88f1061848ca4638c12c4383d12707a16c328ea19c4184288b23c690930e41341e83091e22c22c938d21160f42a86d0d24988316438c7108c8e304e2c86907a19c791f40aa1648284f1be1b49302a8ae41c3684121c1e43a86523c104918870da378438650ba1bc4786d1a424c8e8751ca428368cf20c21c3688508f1743b8fe24e194478218de07a418fa03308e4288b0fa1bc33c831ec81))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_65 : ClosedState 88 238 (0x10a00000000000000000000, 0x2000000000000000f5bd000000000000000000) :=
(br 70
(k 6 12 0x5111e2328981c8491c43348720609223c551031a620c388b21ce3ac790db1961ec2e912212104082618de20c810448793ac7d)
x89_h4_1_64)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_66 : ClosedState 88 238 (0x10800800000000000000000, 0x2000000000000000f7bd208000000000000000) :=
(br 68
(k 6 11 0x16c8d80b2498db0ae2a8808fa0b614c5f1e443c228550a207a1343b0511266a87d8470f63e8e602904c21847123174850468691bc3286d8471f4268218ae17467)
(k 8 18 0x15409617c2aa4e4843d8872d41bc33837a3606612c2185b0e63883588d0ca1bc3387209a0ce1942b86e0e2258730ba418418f70e22482585f06e19c398870aa2884390f0a61ac338c2428918428831cc43c4683f0a64388091f11f07e21c8d02f1442b8aa2020b22b85d0a219c5f1e420c3386b8330f20f41748306f19c851a416c09e16491893324418e62321062b8418d23c80a42aa463081751f0de3383485982f43c1e8d703d4041746721407e3c8672347d12301e0dc0961ac919d646c0f8df18e4280cc2690a0f2358e60f23ac6589190e46c3889e0330ae428d209a0f47d08d08e1ec0cc268b21a4388aa0821440cc318e2154348348fa3388d83f027214298691847502189335c7289186f01e17c790410be3381bc6710a21c690fa126394818850ea3083387515481))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_67 : ClosedState 88 238 (0x10800800000000000000000, 0x2000000000000000f7bd200000000000000000) :=
(br 63
(k 6 12 0x19411c5a85b05f1743285121449c078551e41b2214b722e0fc328552340f43c8318ce1c47d0710ce0f48908d08d324238751ca15481)
x89_h4_1_66)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_68 : ClosedState 88 238 (0x10800800000000000000000, 0x2000000000000000f7bd000000000000000000) :=
(br 69
(k 6 13 0x3ca1e3942682a87d20422817d0f106184338ae1062882284d0fa184408c610a1f4878591121043384f192348238791060f2135250f51121f51321a3a81e50f0ce3943a8891022e83c8531920c644c418811d46b)
x89_h4_1_67)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_69 : ClosedState 88 238 (0x10800400000000000000000, 0x2000000000000000f7bd988000000000000000) :=
(br 62
(k 6 12 0x1020810a22a87119a0c48283d22c0d622cc905e12622c5907a3c81c41e91624a3c85d1841c43d88b1d620c67)
(k 8 17 0x429ae3b40ca2d8750f218c6b0d719a20c458521164081ecef0d61d50f04988511c19c610f622d050510da22c1ac408861161164085113c2c9130e21240da6b8288711ac4583f16c20c3d8388d622c6110449c3883890a216204611160da3b41e83f1162d85e8470d6338961051144983688b1041747288b08b11c8e90219e10a0fd1f1e422c3787b0ce1e44043287b0ce6792910211c490490ce1023d88b18c0861e5232160f23d8471441fa1ac2987b1e41e41e46b126368498b619c33c4083f0c6458b20a6116268630f60f6208238268a6248310471443fc1d87b1162c8ea03b134408358671162c8570ca308aa20223a4083c86746422c4080907e25233c33a3e2a81f81f8fd10a3c8550f40fc2a86d0ce1024588e17a33c3388b0c310a19c7907e07a19c5b1ac3748788b07e2c809a3d84287a0da338f20ce308590e20fc7502d8d61c42983f1441ac3887b0931b443c409160f2278b518c5f))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_70 : ClosedState 88 238 (0x10800400000000000000000, 0x2000000000000000f7bd888000000000000000) :=
(br 68
(k 6 12 0x43c1b8da1e41e47d0960561242983f0b62f83c89e0751e43684709613c2b85b0be0da318aa0da0b62a87903f0ca2f87d07d12c67)
x89_h4_1_69)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_71 : ClosedState 88 238 (0x10800400000000000000000, 0x2000000000000000f7bd808000000000000000) :=
(br 67
(k 6 10 0x7b1e4248430388a61b41e9160aa2243689e08b42c288b607942c7185121438c618d310a1c4858490ca1ac61)
x89_h4_1_70)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_72 : ClosedState 88 238 (0x10800100000000000000000, 0x2000000000000000f7bdc9c002500000000000) :=
(br 47
(k 6 13 0x6d4142283f07114416c368850ee4145e83b845086388de09223a3281f87a0a62683b8d71547b03c9860fc828550771b4458ae10a10a8f8d709e19c368d20ee0ec2583b8310763d8148de3a81447b06d21447)
(k 8 16 0x530da13c2d8470670da4983781c87107e3688b03f19c2d8820a247c148148ea066144930ee39824c730831160a63985b1048688a0260da38c6f06d09e14c3286724c144428670ca1bc431290a214c1a8ee1164944288e258898290860ce214238771162083688504319c4589608a1d4828290e2398ae06506512c3a8572140762582688209a3b8ce10a134430b512410414c4b0ae4587903287a0c41c84109216c2882509a14c07415842882334751cc7b05311619c3c87711d1da3741f83b88514422c391ec0fc278dd08e3a83b83b8f619c4588515c414928750ee11c6d1540bc2786f0ea44c14c3386f10622c278860ce1b445992129214398398933040e46703f22c7b03697a1142a8e10ce3b89385b0711ec3386d11c69))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_73 : ClosedState 88 238 (0x10800100000000000000000, 0x2000000000000000f7bdc9c000500000000000) :=
(br 49
(k 6 14 0x691948d84509243c11c751cc46c418471b406e124348731d41a8ce0bf1cc3685b0ce1d4550730aa17c218471e41d42a86d23e11c8b0128cd0a215c730ce1241cc3a8f222c1a86088b19a1443c85b1547b)
x89_h4_1_72)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_74 : ClosedState 88 238 (0x10800100000000000000000, 0x2000000000000000f7bdc98000500000000000) :=
(br 62
(k 7 14 0x5b08e1b61cc5f01a9d632c2d83f2363784283f0854445705f0851bc0fc771a408e398ea2420d42d8792360fc6303f02907e18c6922c2f4348770eb0e694822d0f1922681cd2718c18c8690108e2d8f60554a411c2a8b618c108790720ec67)
x89_h4_1_73)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_75 : ClosedState 88 238 (0x10800100000000000000000, 0x2000000000000000f7bdc98000100000000000) :=
(br 46
(k 6 12 0x6690309e16c1b86383707b12610c278be0a23b88304d12c8504b0ca13c0bc3e8be33842831a361448b02a8f216c4188b033a3624c4587a23a22c2d8e211c6d)
x89_h4_1_74)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_76 : ClosedState 88 238 (0x10800100000000000000000, 0x2000000000000000f7bdc88000100000000000) :=
(br 64
(k 6 13 0xca0f43246f1ca20c238698d71820ea728e60731c4688399ca056318ce10617c490318670ae3986911d0ea2587d04d0fa11c5f22c2e8398e71260ea1748b13c0863985d0238e63d8530c61dc3388b09e17c55)
x89_h4_1_75)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_77 : ClosedState 88 238 (0x10800100000000000000000, 0x2000000000000000f7bdc08000100000000000) :=
(br 67
(k 6 13 0x94728cd06208a2043d0eb07732c3ac691020ee11c7307e106334711b43ac8d83f0a63c87c87708e236398298f22786084f07e0473046d10224810c3e8770f69391307708e368aa0cb3042a8d50d214c5b)
x89_h4_1_76)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_78 : ClosedState 88 238 (0x10800100000000000000000, 0x2000000000000000f7bdc08000000000000000) :=
(br 44
(k 7 14 0x128170cd0341886087a14c1f42187b0e617c791291821e424c2f19c19a3989224e27840c2189308e124298e609a0fc498f20f23b89386508e338aa2360fc298498e60aa5a83d8510de24c6716c3b444c2d8870e4238348930b611c551b44143b8530aa0f4348268692043fc1b45f24c8b)
x89_h4_1_77)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_79 : ClosedState 88 238 (0x10800000000000000000000, 0x2000000000000000f7bdd1c000000000000000) :=
(br 58
(k 7 12 0x2f43b83109e16c0841587b1b43042d837a361441dc2485708e308848d31a4388552140f616c690a623e9188b8352462462f84d214790208710b29382a87309a1647906b23a092429230631e41fa3e24e3f48ea260a62142c81e8531e4334428d23d90d02c8713041483f0aa0f21c43d0d60821442b83d09a2f45321c8b)
(k 8 18 0xc70ee434388bd0551ac2c91711f0ce3981b8c60930f68791f1060e21ec2f8da4583283508a3343341a8da4382f4288aa45c1643286d18c45c318e60e61923482e8be0e615c5522c4044985709a0a6328690490a61c42690611616c3d8da0a61a44188a43a4e0d10843787906e09a1e4378690cd15436a520be0ec4186906e134389c20f21a88f92911c1b44643c97a3581b84d4141943c91b24e17c2586914419c4186d45c35c8786d1cc0f2878e504b0921845d0ae10619c258d21ce0a4268a207907a1444d0a611c7b0e50421142b85d0a21e4348be4581542f03898214c359ca3a439480a0a20239413c458e209a22c790f41344990f20225848c38966134d721c85))

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_80 : ClosedState 88 238 (0x10800000000000000000000, 0x2000000000000000f7bdd18000000000000000) :=
(br 62
(k 8 17 0x429230a20d60ec198631a40ac1f89e085144348b606618c1e8f20771ac2085b06b12c318c208612c3186b1c42363986d0d20d44941e91106a3c83f05b2463881a51b0e22dc1f8c220212c6b90a498498114790a2184389920f42fc2b8e310a258608270aa41c3583d18c0ee0f50f1233240f47103f10a258d219c1a43042a8310c2104771d48b0eb05f1842a82a86110c2145c86916c2143a88e8c92263485507a458458311e21cc154368851340c41946916c44c348390b63092605507a4588a86d24c378e23d8918390d21e46b8348670e21e43a9162e813c870570931da0a42aa46458608d707a03e0ec328d22d86716419a1945b0794243684f0bf09e30813d1b0d61ec46c1b47b16c3890e23e20e3487522c83)
x89_h4_1_79)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1_81 : ClosedState 88 238 (0x10800000000000000000000, 0x2000000000000000f7bdd08000000000000000) :=
(br 64
(k 8 18 0x1be10c0dc6f8da1be18c1584b184394490b30a618c2186115437c7907b8da49c8b8530762781e84b08a0e21dc268aa2146b8e60c21e42786d06d10a6b82284d0ca1b44289610a0d48d8490a61c43d0ce498368368e217c1b45502f3941cc348710aa1343d08282907a7282f104324348550be3385a8e50530c219c3305211c428964582cc299a60a61b48d86b1cc08e1ac3690e0dc318710b908e2085c885092258388471548b1d40c4348710711b4278490670790f41283508a13412c6d10e13c930678571cc3486a8e512c8b0b51bc8304182a86549c20c338f24983a847106458b218e2d4428730691ea1542585f22c5d0490494541042a8ce192398394710b223a2f82e8790b21c46488e458f624e4248a87e87b05e07a348278e33248b0908fd49c1266f8258171b41583f18422c4f21c24c6388b08b13c3387320c7d)
x89_h4_1_80)

set_option maxHeartbeats 8000000 in
private theorem x89_h4_1 : ClosedState 88 238 (0x10800000000000000000000, 0x20000000000000004500000000000000000000) :=
(br 79
(br 84
x89_h4_1_1
x89_h4_1_8)
(br 85
x89_h4_1_14
(br 77
(br 84
(k 8 20 0x1a44a90e19c12a154690ba3d86508722e12e458ea0ea22c4b8e20e20e23d86f12a39812c870e60f63a8da0871a416c6d0e22643243392a0e21a48b07b10e164570631cc7703f0622540cc690b632c3a8439161dc7f07f1320e6888f20e61bc3a8632444243687110e08a21c571f421e1f4990711ec1246f0b61d41d46c90e0b61c51f09923e28c690d30ea1b47720c44c3e91f21a4643186287d21c3c82788b0fa3890212a0ea8881485b10e174bd04a0f61c51f2064488f84f1fe1121ed0f1010b2394338910662f82442505605c6d24c1943a89307e1f4af)
x89_h4_1_23)
(br 76
(br 87
(k 8 20 0x21e15c4a8288490e643c850248ce1943686f2243886e8bf0710c62885b0da0b6134318ca3d84489521e1447710f1f41c211c650a207a1341782b16c484318de2f82d86f0e628c3186b0951dc1bc8503d0da18c7b1d444c3886f0b612a3182883d0b63e8fe23a1f45182686517c194751e413c124178a30b23b8878cd2248702d8de0f23f8a30c6146338268630e21e416ca31d23d8872341f61d4348ca15c2689521e18624c7d10e4787284d0ae1ca0545f1230561ac318ea4882450d07e1bc2b8650be21a3a92e0fa1944383f0ea24ca9)
(br 81
(k 8 23 0x688de428630488ca1440b61e8b21542e85710a3982a45e90e1cc4b86f1a433832886a361544284d0ce25c398da06616c4b85109a15c1345906519c770650a61cc348770ae1261dc910be134014671e40dc2442d90a1cc126488f20ee0c41b8ce3588286f07925c7104d0e215c2a8cb0772143f4691d419c1e87106f0c624c1d86b41c7181e84d0ce1c44104d0a23b84643d09a1d4338711a438c194770711cca91f41b62f8170b60da1c42b8c61e21546f0571ac154488ce0f21bc3886521c32c388fa468808d10e621c208208d2082468398690ae1049704512c2c83c8e211a3e83b8ea2161c4a920c43c2386f0d10de9084285e0b21543584d42c1b44285521c43c7104d0aa18c388fa1ba21c3286e8650245b04921e1f42690621e0fa7d9521d44687d8f23d83983c87a1c41150323a05e1e43880f19c7f07d09310c8984711a08e438818788d211c2d88d1ec24c5d0870fa16c7707720c89)
(br 75
(k 8 23 0x1244181142e84d214670f10ca3b82083712208a1347718c2a81347717c112238630651dc2a8d20ba1dc2a8850ca17c6b08c85b0e4238550c624c6d02b0821543485f1223788c9111e215418c5f06e3c836c8d85522e428ea0913746286f0f215c15c3c8771263582489146c7306d90b2cc19c5b0c614c0d41d8d60ee2891a0ae19c268910730822450310f1221cc5b0911a4234d923c3043384f0ba0c68d83b0b609317c248d61e461048a2e1bc7f05b0de1ac3b9010d224c2447303d1e416c750470e64186e90f1224787f2a40ae20c379d61dc158930d616c7104d11a1e42c8690e615416c2a8da19445c378fe1c4194398550da1c4a90ea08212c2688d1dc7b)
x89_h4_1_31)))
(br 74
x89_h4_1_39
(br 87
x89_h4_1_45
(br 75
x89_h4_1_51
(br 84
x89_h4_1_57
(br 72
(br 81
(k 7 16 0x21c3683d0c44982e8610aa1f43a83a8f28c82b8751aa3283687d1160f2318498ba126338438e61d42b91208f3142686a8ca11e22c590ed0ba194890ea3481a8198fa0fa3c859075232358368de0662d8ee1aa1161a4498da0e61e45d0ea4088303786b1260f83c8ae1243286721611619c3184910e1d50f06b25243513032a261643e90220c8d04188f2cc4087710b03a0c41d88134c85)
(br 71
(k 7 14 0x2148c8268551064644086b18c44c2887d0854647507d07a3d46f0218674645d02696620441840a0e1642046321c1f43586f10e09a8c90707e0f21f45b10a204328ae08543c2a8590ca0ce44c4d0ba3482147521e0fa2b88781d18c3488721a05615c4d0e517489)
(br 68
(k 7 22 0x5106d17c3c82183b0da1646f0ea2cc2385989e1fe1442f8a60de32c288b60ea14c3985b0b23b83789624a0e616c4990a126248ae1261e49485b19c17c2985b1ba12c5d11b03b0a21d42e8de1b44984d10f1263b85709319c630730be19c3b9290c61bc6908285124c2b83d0550a22e82a8c614c3491608515c4986f0d21263190622619c3783e8c621e17c5d1fc19e0fc2483d46c1a50719614c87)
x89_h4_1_63)))
(br 81
x89_h4_1_65
(br 71
x89_h4_1_68
(br 63
(k 8 19 0xbf0fb04a0d4870aa1dc2e89283886523a14c158410da08a144238ff0a63c90e93835c1b8690c611c2c88704717c650339ae3ec2385906521c5508a0f41ce218770e211c6d0650d50921b87085917c0f44b1748903307a0fc38847c8a97e0741784108a45892845a220660f43507e19c890d72021cc37875174418fa0611b20545f10b1e432c438410c41e42087e0670551ec2c86517c2584116c1e51103f0ca8181983d05919c890cb1161744551320622477089889494225111d20c23385d1f44191a0ce04c3b84308e04e0c41d8f60ca07a1c5170530e2124750d50923090e2164690a0f71a65981b4610ca1cc1e8c613c14c258ea1041d81c4870962d41e84501508e1e4550691b4154368f64587f8238da1141e91223e22c939170f21d45d04b1ca37c1e90a0d710422c2183088b1ec1e4631544143188912c0d45f23481)
(br 70
x89_h4_1_71
(br 68
x89_h4_1_78
x89_h4_1_81))))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ hd1 h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x10800000000000000000000 := by
    rw [show (0x10800000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 88) (Nat.shiftLeft 1 83)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd1))
  have hfb : Fact 238 (cells c) false 0 0x20000000000000004500000000000000000000 := by
    rw [show (0x20000000000000004500000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 149) (Nat.shiftLeft 1 86)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 88 + 1 = 239 - (88 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))
  exact x89_h4_1 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1.result
