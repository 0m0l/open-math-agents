import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1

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
private theorem x87_h4_1_0 : ClosedState 86 238 (0x4480200000000000000000, 0x80000000000000001b00000000000000000000) :=
(br 68
(k 6 10 0x258810d61fc8306f0c61248b8be0a2204d70850721443ea2604d126378e90b64245904108e20c2c86b0fe15c79)
(k 8 20 0x1cc3785b05117c208590c204726c670f62460ba9583444992e0cc238c21044ac208498c212e278b20470be14c41a464444789b1447d05b97a35c898289130ae8281784d0861ac8302f0c21ac4d85716c4ac288590c24b8550610be26c2c8de24c23c648f6368958698c320c3e8930d62564d81ed2707320d231d41041c8590a208213c358c22460c47512632815c5924607520d1f07d0be38c1d49b0ca15c6d09b1da38c6b1e41363a8610790821847d0611363681147d0ba08a368308c6358fe0e7424314168de21e23c3a9061441443a85916c38c4184f1941063a8d707e144358f21fc8104d8fa0c224d052221368b8798ca24626c5f11720c2882c8510c21e4630550c23044b8d6468368750f20ea1e42e8630961fc7d07d16410440a2e0ce15c3987f2340e42c8310820a618c9b0a2204650551b635c3e8be172164318551ac87))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_1 : ClosedState 86 238 (0x4480040000000000000000, 0x80000000000000001b08280000000000000000) :=
(br 70
(k 6 13 0x3882988f1cc2b87910b09623c5f04d0ae23c7708f0e61dc3c8810ae2d84d91b09b17c630ce11e4186c88f1bc20c7f)
(k 8 23 0x20c1484d0fa2245882488907f0be19c2b8860a64982b9061122c46342c958448510550be2487485f08e1f4690e61e43b08910617c3e8791041dc3e83e8ce1b41a47336c1fc3386f0e318c14c4992b17c18c7718432c3c824cdb1cc1da2983b0f20ac318c238804e24cb14a49088920a0ae888960f21b43486f06a1cc02c318731c4076858be2163ba361151124243b0250ac1dc3986d0c26d8888964783050b0931041243b01f0661e46103309e1e4710962c839859073126478028be1ba3b81d85709212c399060831dc7e86108e388218470ee164790790be1fc8916c184208590d21c48283387d1268986f90619e3c9360e211e3384b05316c398338b211e1bc2382c8471c45f02d08e1e49b0211a21bc772040ea4d89489b0a60dc5f0ee20c448378931128282a8891640fc7d08918c7b))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_2 : ClosedState 86 238 (0x4480000000000000000000, 0x80000000000000001b086d9000000000000000) :=
(br 57
(k 8 18 0x8306d2361749306d08f0ca174369261dc4d8b212a126248478b21884188f23612a3589b1263489286984790624c550561264d8a21260aa0ac9509211e4ac9b05e126348c20fd1be4182a92631c710fb0b20aa1881f84d0562886102190625469136136498ea10603120c3089b1d4348498ca24a17c7105511e3843889b2540ae418951dc5b0950e21440924a8c212a3484d8da1f616c4989b1d46309315e31c3586387126c7d03391724c2f49b12a12a23c8d8af1a43e84987d1c47b)
(k 8 16 0x931d44d8690d6194388478f6071092448750f60f61945503282b4848d8710ea1ec6107b49c24e2a9065781ac668708920d65c86520c23c158611bc23c2c8950c23d8418c70561843e8e22121849691906b17c7503292a23c3e8ee19623c3e82b0f61ac20c7124c11e1947b0ea1f40ca609061bc9b1b415c4988f0d21943d92d0418931d4448448de10649c770891ecaf0b90ea11e24c7b0ae1c448c2b8de0831942b88f1dc6d16c11d1f4898950d2638c10951363783e8e208914c5984a8c61ac4d8ea112136669271ec1d41dc648570f6609260ee31c4d8930e21bc348498ea089334938f62d82085109b11e24c750931dc0de4d8931ec3887d1b467))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_3 : ClosedState 86 238 (0x4480000000000000000000, 0x80000000000000001b086d8000000000000000) :=
(br 60
(k 6 13 0x96304908770be09e184630e61ac2dc388b60d60868a8df19a242308710952321ac378b64481584309e37c13c5b0e60e637c2d8890d6389060a219c434399060863e8338830fa3686b26c1bc3082186b26c7b)
x87_h4_1_2)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_4 : ClosedState 86 238 (0x4480000000000000000000, 0x80000000000000001b086d0000000000000000) :=
(br 63
(k 8 20 0x9220c0c89186f0822a84d8731841884d81249b0c61ad1b0821363085b1942f40ec2583f106968308550ba12c1543088a1362b8e623e20c4d03099234c238830c412413c8316c4947704924c711210651063184b0308e21548c86f16c4b41283b0ce20c6b0410d619c9b1e40ec42c770ca1840c42a8931c42585b06124a358419363481dcfb0561840ac710418791c4299170ba19c9b09b0e246c3c861206358da0c90de388698da0861cc188ca0da3081b8611363c84990f1363483289518c14c4a8670ca2d8f607920c3287705b0ee1a4fd1361741944d8f60ca0ec298771c23382983092a1744184f1c4374328610f21cd251d42dc3a839853079184389f626c26c258821c226d0b07925a2bc388d63e8908319c21846183c9250920ac298331c430c5b0832063588a83b1ec89)
x87_h4_1_3)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_5 : ClosedState 86 238 (0x4480000000000000000000, 0x80000000000000001b086c0000000000000000) :=
(br 64
(k 8 22 0x1092bc61041a5a0c21887709b1443788683f1a4730390c71bc1b8378923c81ac328714b40d43f0730a626c5706207626c690c11dc7f07b0561063582788612c494730730d6298d70d30e6108298d215c1a47f08326c1363f82f0ae0fe218de07309a0bc830d626c7507f1361ac378f223c6d0378c118430c1b8f21a61e43782689e0dc730791b60ac2589b1b45f0378fe448158571ca26c30c248d31061ecaf1191ba1942589b20e094208fe0ca106168251e44943587112a13c4d8830ee1a47302f0ae07e23c298711363587389b1d46d16c3a41685b04b0f61cd171090f21f82d8e907e1dc750470b20d43588909e1cc5105123c67)
x87_h4_1_4)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_6 : ClosedState 86 238 (0x4480000000000000000000, 0x80000000000000001b082c0000000000000000) :=
(br 70
(k 7 15 0x49871037863184184378aa454af03111e36c3882789b1441f4478c2136408c70961ac7302589b1dc1d8730ae0c215c6304f1ac7906f07108337c4088922a03e3095e05e15c4988312a26c7303b0ae3c8b61263844a8810b60811243b9250be6083e8e631c3c817d031f6358ce0ae18c12a1583b46c30444a160a61cc8106f09e194610f30811dc858b61ac7f)
x87_h4_1_5)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_7 : ClosedState 86 238 (0x6080040000000000000000, 0x80000000000000001748700000100000000000) :=
(br 62
(k 6 13 0x830338730d226d1310664820d1f13612c938f21621a46f12b1d63cca70539623083f8f909208221c6d066388e9)
(k 8 20 0x2f02f07f114398790d4208318810d24a84084a8de1a43a86314c3b41790512a18c8e8ca12a1bc3a87f0ae0d23184a8ca2382b8470aa18c1243c8810a23789a0c61342b8870aa1940ac3c8810c6398408fe3b81a4630fe1cc4383b8870691d439a4e0ea8c81fc490ea2286987314c378e20752564183187f08e134650d9254474228e20921c4771b414c8e8450ea11c114388ee3382681e4950fe3b8158a61941243a87f1c41d46d07519c5b0168550f212c831020d212c9508212a298418ed12a3281246f0962044d0e23082887907f3342482886915c12412421066308ed0ea4d8898390aa3141d84d0390aa418829190d2378268c60921d49b23c0872c41ba560c4248510671a419c4d8e20263081343902a1944d830873136388f20f21c46f04507321c3884d204364951030921a47187923ca7))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_8 : ClosedState 86 238 (0x6080040000000000000000, 0x80000000000000001748700000000000000000) :=
(br 44
(k 5 12 0x7f30d1906e0d2228530e31da1fc4d89612a4088d88112a3887d0710ea0ec6103b0a60e425881046254a7)
x87_h4_1_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_9 : ClosedState 86 238 (0x6080040000000000000000, 0x80000000000000001708700000000000000000) :=
(br 78
(k 6 17 0x3f9868c8771a6154388fd08e4241a43886314c12a3187310e6f819c348812543b8831144441dc81096308248750d23783b91d076444378711f41643084a87d04604c690e2204a7)
x87_h4_1_8)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_10 : ClosedState 86 238 (0x6080040000000000000000, 0x80000000000000001700700000000000000000) :=
(br 75
(k 5 11 0x25435c168ee1843c83a8e22521e4550951641c44a8ca1a43a47d)
x87_h4_1_9)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_11 : ClosedState 86 238 (0x6080000000000000000000, 0x80000000000000001758744100000000000000) :=
(br 60
(k 7 17 0x3d88f2560e4409060ec3389a0671069383317426c1c85d06a0b44094e0f422a4189b0ee10626ca70370de1844d85923c438aa10234c7e89b14e11e9382789b076338ca09b0fe1545382a8be9186f8fd0f63284107f0f62c8da05f0b223d27087154194630a71da4089385d0de204348e726c1c838c8307639c7f1d40fc289110391a6478158f61fa338768d929c95)
(k 8 16 0x174328690590553342f8f61dc1cc1747b0ee2d82f8771bc3081dd2123c19c2e8a70ee1ec0c23645396a4785f1b40aa3990625a0bc228628f11fc1743289508a3384a84a8ce1945b0e72221146d05b12a3983386d0430a21b44a8b61cc870339821fc248731dc08a1747f0451b42d87312a4d86587709219c3087329c4790213623c408438810ee1ec4d89519c23c9189b25625423c4d90236806920c5387b0ac1183749c4a86309526c408e60c649c0b4399022543382d8fd1b419c9b0f623c610671720ce4d82ca4e14e444811fc75))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_12 : ClosedState 86 238 (0x6080000000000000000000, 0x80000000000000001758744000000000000000) :=
(br 56
(k 6 14 0x24238c114328fe26c2c8921ec7c85f87705a1342e8450ca3e4810408924a8204670f61842546d0811cc5f12b29c16c4082792b1020622d8491fc1024389b19c32c1885b0be1dc3d8c22547503f8870a71052705f25479)
x87_h4_1_11)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_13 : ClosedState 86 238 (0x6080000000000000000000, 0x80000000000000001758740000000000000000) :=
(br 62
(k 7 15 0x26c2486102c8620f42a8612220aa334770925a829ceb05620c218811a6102478479361fa204478c2368158478a70ba2a8630e20ca698479363c86a87b1fa37c408e601f96633d2310617432c6d0860d424869a2216a0cc19c751a63881a44325238c918658490ce3694e0f24a41a87583529c2184921c7f)
x87_h4_1_12)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_14 : ClosedState 86 238 (0x6080000000000000000000, 0x80000000000000001748740000000000000000) :=
(br 76
(k 8 16 0xaa254388810de1d419c278550d21c43788986f0c23d82d90220cb502d07a43c0f4670ee414254a70ca1ce43c538651542e8338c705b0ce4d9270a712a318208aa3a83b8fa3c82585d0a71368183a8d20ea2045b10f0ce3b8e60de0ee668c70651e41e43b94e0ee388539020ee3e8338791d42043e8771cc6d0218fa1e420c3c8ea1741d47111b086538348b21840e23a82f0670f2538f60450aa538b50591d42e8da0b20bc3e8711063983691b1a63b85a84b1721cc668772047f)
x87_h4_1_13)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_15 : ClosedState 86 238 (0x6080000000000000000000, 0x80000000000000001708740000000000000000) :=
(br 78
(k 8 21 0x14e4443787325a2540da6182305a104248cd22e11c2645501509e2f87320c204308650d226420c3994e1b42c8ee2220e6418771c416c3085d0810c22f86d0d21940ac9508119c1043289529c3987087714e1cc711ec1c4228410aa1742489919a16432829cff1a4398124a708a0923b8651b4124571fc16c265110710aa254770d21ec20c718990921a4398fe3a80bc8285f2544c86b0fe164328710cd132418668c30261043494e1cc1fc318950e23b8f206229c45423a222220ac1d42f8a71846905f07629c398ee3e844c2e8693142a8289fa0d21cc329c20a229c2ca1612a4244188e0491ac328470b23f8858590ca1fc7902f8a71e4188771f487)
x87_h4_1_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_16 : ClosedState 86 238 (0x6080000000000000000000, 0x80000000000000001700740000000000000000) :=
(br 75
(k 7 14 0x154328690670aa1a4870f60d217c2c8650610d21747b0651fc19c1d8231dc9d0348ee1743293213217c1fc870f63881c85912a1a4388991d42221c43b0a20e21446f0c20c21bc670fe0ee194389323c8358610e60f64e87f07b0ee388750f20b6184398750f2084991b419212439a46092348590c21e41a471129082164308790e245c670d10e20be3c93a0f20b42386906e12c398652647d)
x87_h4_1_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_17 : ClosedState 86 238 (0x48c0000000000000000000, 0x80000000000000003700000000000000000000) :=
(br 66
(k 6 15 0x2d86904b0891f2298be19c1a46f0ee1023983286f1ec1947f0fa15c0e63a87d20a224830750fa414329160ca39c87)
(k 8 19 0x2182d8da08613c6906b10e19c479111323a8939130ca0e4194990c23d83483912a164308991bc14434861a22344344208f61840f64c8d63c81a4cb1ce18c308790490c21e44c8d63e8338249f646c1e4618fb0661246b04710e0f4329d60991542588742c7f04a8b611e18c691321fc7305f09218c219010960968881fc3392a1743c99614c1e48286f1ec890990fa192264348150f2194cb0890fa264188611ec2983d8950f21f44c8d63e4398ee0fe1723c84c8e639c1e4289121ce1bc7d1c41f43f85910e22239c3f8ca1743647c88908a1746d1030b23642e8d61d41f4710e6458208510f20f26c91f0511321e43083d1ec0ea758c30e61f4710550961f4399161162683d88b10e4487720c34c3c814c3d8be21c45a0632c1e511033a06444398cb1a414c4387b0fa20c308731dc81))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_18 : ClosedState 86 238 (0x4880000000000000000000, 0x800000000000000037445c8100000000000000) :=
(br 60
(k 8 22 0x7e07a1941a8c60aa0fc248430b618c691271ec0b4318c24183d81b8730be1ac3086506a45a3a0bd0ca4191d15c0ec419020329821ec2088120c6d12307522c48c8f06a0da408a22462043692707b1022886b26c1864789b19c1d47b91f0aa09a1e817c478733344d8520f626c318da1949901d9060cc218630b61063d83511626c0a44d9320f626c4789906618c6517418c658690cb4842081f8a244422c4c8d611e3084c9363e84782aa0647c3e8bd1022c83288683520c3e89909b15477)
(k 8 16 0x3091e0b24587707b26c46c2c84785b1065e8cb05aa4643c1486524c04c6102107e19c6908f0ca1cc23c6108b1647b0650be1ec9b09b1dd270228154368b922c5a8729581cc49a4e1547b82707a2880aa58a56208918cb1262484249319a2f45901f907324908630620bc478e70ee308691f409e5a8498923941e82682692639824cb509a22c398908731dc348c219231c268d30e71061f42291609a1b89188b222478da06a1140d25a8490da498cb19c8111b0bd0c23787506d0621cc7d0338da0da0c43085b23a638f61dc4083491f20c99))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_19 : ClosedState 86 238 (0x4880000000000000000000, 0x800000000000000037445c8000000000000000) :=
(br 56
(k 6 11 0x26c30c3388b0fb1cc7089381b02e4da561361263983786919c3690207a1163946d0591262a84d8ce17a24c610e63e89907d04d0ce1443e96a39414415c2890626c550eb1363d8458ca26479)
x87_h4_1_18)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_20 : ClosedState 86 238 (0x4880000000000000000000, 0x800000000000000037445c0000000000000000) :=
(br 63
(k 7 12 0x3ec3d80923183f0e2174831270ca338f208326c39841a4e1063c84d8dd0ca49c918ce04519c018731b47508f84e076218730b91c61241bc348830c691873252368351f41f41a83a859374918858713e446c388e60e28381e85509b0aa3c8f62461cc1e86f0e23681a86d1849906d12319c3484d0331dc0f43b22226481)
x87_h4_1_19)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_21 : ClosedState 86 238 (0x4880000000000000000000, 0x80000000000000003744540000000000000000) :=
(br 67
(k 7 14 0x750ba18c3586507a1721a42488f08b20413c408ea368730408831b4124731c40fa368731162a8458b626417c3889b11609b1d47ba460d22fd2708209e1546083d0da2b87285502a0d47b8a210626c399021ee0d42a8fa19a4c8f20c10d2408750da1e41e42a9322463ac264d51f47f)
x87_h4_1_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_22 : ClosedState 86 238 (0x4880000000000000000000, 0x80000000000000003744140000000000000000) :=
(br 70
(k 6 14 0x2d8430b90e20e2898510b2204818288590e22d9161163444c8711021446702093618c1d8cb09916c2887110216a26c8a8d605d0e2138c707a2048b1e40e22048b0ce1e46102a84107a7583c9021847f)
x87_h4_1_21)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_23 : ClosedState 86 238 (0x4880000000000000000000, 0x80000000000000003740140000000000000000) :=
(br 74
(k 8 20 0x2785b49c108150cd07131c6083a8711022083b8491321c4550410aa2f8484c71a46703307a0d20f45f92641c1a46507b16c24c3b0554740f62d8650aa4c82d8be0b21a44c8811bc1a46b1cc1944d8208552062643490e1ce24c348ea1c423c4d85b1bc194770550d2104388e636819c4d869204358710ee102264318498ea23c7306f0e21dc6d18413c3984d8631bc848690630f610c16d150ca1c44084d8711023984f2648e83586313217c570810ce3ac398570c41541086f07e1a43a8571b419c3691e2163ac7d8810ec49c2d8a20761444c8c23c826c8a8731024c8c11d61328383a8630962642a8ce1b47f)
x87_h4_1_22)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_24 : ClosedState 86 238 (0x4880000000000000000000, 0x80000000000000003740100000000000000000) :=
(br 66
(k 8 23 0x923082fa5646c23c8d8571b415c4d82d9271ae12c2f8571368d8d223211c7104d2321c43489b19c24c3483482da561c4c113632814c3388b1368483489b4741990208f304669150d20d22f8d704b204134258450b6368de0349a20cc3891920c1a4618b61bc4582088326c26c671e406a1043c9e60f226c650e211e8b8e61260e61b43086923c20438a1a126288398510921c4348aa0e61bc34a3e0763c81bd1f07e144868ce4a89491907619440819845096204730da3b82d50307638c328830b609b4348f8f208a1bc2d8e63d84ac4d8f245c1363c8d2184388fa0b63041f49b0930b626c32a36136458698492041e44d85b076194408f608e16c8f16420c738e30922043788c87d1cc1cc5b09b1941bc7b11a0ea204d31fc0e2738bf0821543e85b0ca0b63981cd1b0b63482045721216c168690821f47905b23c37c3886923487)
x87_h4_1_23)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_25 : ClosedState 86 238 (0x4080600000000000000000, 0x80000000000000003f000c8000000000000000) :=
(br 60
(k 5 10 0x40c2c83986f10c8684b9b20d512e4142d0f9062204470d912e2651d1ac48c6c91115c1ac4d8c209b42c75)
(k 8 18 0x4c9c6114498ca0ca154194990971f46b04c8d6194498b60f30ca10c2a82d9363587d144264064188551323587d16425c1442c8fa18a1646b1aa1945f0228931bc3583f0fa2161944c84b8d62c8511741a21647d05b12e3784b8990b6454608d60fa498c2182174134329321f438c510920de2c8268930fa308c609a1b23151f2161a61f46f83d0ba4986884521624c6106f17a4544d8d612e14c2f86b1362c8e20c226c3e90b12607d1c42c8498c21446b04f0651ac990570c21341c859132378ce2420424981c4e31b22684307d106104570e326424c6c87d08626420c4d8ae28820d1304526c4c8c204246c8984b89a18420c991ac730931e20e42184d03709a2b8638328ce0f42c8d608a16c268920fa42c2c849042484268c24088d90d06a1441383f0aa25c2983886112e498990231328589b09910c464288191ac47c148310a21845710b16475))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_26 : ClosedState 86 238 (0x4080600000000000000000, 0x80000000000000003f000c0000000000000000) :=
(br 63
(k 6 11 0x790c20ba19c1906a10c2642090613448c7d8410320f2264551ac0d4218b20fa48c530189721643083098220465)
x87_h4_1_25)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_27 : ClosedState 86 238 (0x4080600000000000000000, 0x80000000000000003f00040000000000000000) :=
(br 67
(k 6 11 0x13242c278288dd172888db0590591e4c90790d68982a84f0ca19c5f03e86a13c4b8551740ec7984f1c41c41746b07114c73)
x87_h4_1_26)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_28 : ClosedState 86 238 (0x4080600000000000000000, 0x80000000000000003f00000000000000000000) :=
(br 66
(k 5 13 0x11c4190b06238c2282d86f08e4988112e182204650831362045310b20a26c590e71b238c4b82590e20c5f)
x87_h4_1_27)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_29 : ClosedState 86 238 (0x4080400000000000000000, 0x80000000000000003f00bf1320000000000000) :=
(br 63
(k 7 16 0x3ac1c91b2161a44c816c318371320a41792a0492544d0ca14c61061132658498590a606118c298c32548982e0b612c3189302306610c4985b1943482184b0c63e8348931644a4708991341144c85b14c410239d61548d8948ca0fa2989e0650fa154411962363ac4904b1a418c299320a61dc5b0990471f40b8531845d)
(k 8 18 0x1644c9b61744a86f0750de5a81744a8ee12a318570be1bc1326d86312a1bc3485d2bd2707704c8aa378530248de1d4498ca12614c3b8b2059132378570a62e84990f0fa12a1744c8de1d4690591320863e82a8ee1341e8370951a4328750a62f8378750b21744c86918c9706d8fb09615e4d8de0de1743287512e2985f0970fb1bc3e8510d23189e06312418c3b8fb0a624c5903e93614c25c63264344608990531263a8a212a13c4985d1a40c62485921608612469132378ce12a25c2984b8991641244c84c8ba0c4254510b23b8608990692d4264971d42642885908213c1d49505a1a45f04b932144208590d23181884c8ee328198750d20a63785d19c5b07d12a26c26c838124b31648a8de14c24c4b83b0971263a8218531263e8498951a45f04c92a1642f8490950ae3a8b60a611c2c84a8de1f4268c604306626c6f0fa17c2d8931943041bc6519c61))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_30 : ClosedState 86 238 (0x4080400000000000000000, 0x80000000000000003f00bf1220000000000000) :=
(br 56
(k 7 13 0x24c2984983d1742fc1885d18c14c254268c60664983a936338498758ae19c12c848370ce0ac198be0972cc328a609a32c4987d096174630d31f619c3e9363082984b13609738c4a86905e1346306712e18c5713c0cc3382b8932544b82b89b13c25c2f84993615c6112105a11c4a89309b1844b8821745b)
x87_h4_1_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_31 : ClosedState 86 238 (0x4080400000000000000000, 0x80000000000000003f00bf1020000000000000) :=
(br 57
(k 7 16 0x1d43c43ba3604444c2102d0ea1543e92326c36c4a8530ee26c3e86207e174498db12a12a2687d0a626c4105506f21225d1b2643043284a8764042084d0a60491bc9b1a43ac2689311d46c4c84d84f1a40c8a205f1262551b1b614c818148950ca1d42087d26c254691323087c87704625c948118a214c4d84f0db13624c628d21b624c7d0611261d84b1323881041692a09b46c898990c2328531230a22544c8be12e0c44a8e212c26c2a8511dc5b)
x87_h4_1_30)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_32 : ClosedState 86 238 (0x4080400000000000000000, 0x80000000000000003f00bf1000000000000000) :=
(br 53
(k 7 12 0x4b8710731d47c8348c20610e6938be1fc2d424c970b62643b817831082264730be0991cc750730730d24d8e20c21a44c8fe8d82887d13212e24c610b217a25c25c5907d26c7104b8e22d88c8931323a848c590961f44c8611fc67)
x87_h4_1_31)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_33 : ClosedState 86 238 (0x4080400000000000000000, 0x80000000000000003f00bd1000000000000000) :=
(br 65
(k 8 19 0x1a615c378af25a0770531d43284d254348888651e22e86b1fc04d46c41022064108291011363483e8750c44c82685714415c1882509a3886b1cc126938348fe1321c4730d61e83983f8731a42488d8991042892d10c48c1fc4907f264288124268e61d47113c0fe2642885d34c18c4a8750d68a82e85f0e21ac4f0248691fc6504c8fe2bc4305a09516a9684f0ba4d81744a8d21444c89b0e21ac7316c1241ac3186546c1242b8c749c0728d91120e1ac248530ba3f801426a363482e80d09241c29a2612615c358e20e21f4358310492547307f264126608eb26c61)
x87_h4_1_32)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_34 : ClosedState 86 238 (0x4080400000000000000000, 0x80000000000000003f00ad1000000000000000) :=
(br 68
(k 7 18 0x17c3b8930860ba09315c2983107a13c6907716424c710d907a124298de0a62f8188710923ac630c11ac9705704918c2c8690418920cc5d06f0d22786b1fc12e1ac3e8633c412c298631062b85f0950c61643e8923540628d98e1e208a0cd2521e134318278923f8c212e1dc18c3884b0de248750490d2308308be2d84842592614c0944985d16c1d41984909716c630331fc0c224d131ac67)
x87_h4_1_33)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_35 : ClosedState 86 238 (0x4080140000000000000000, 0x80000000000000003f00e80000000000000000) :=
(br 61
(k 6 12 0x37a4a14c3e9090eb0d21f44702d9da1848487d1548b88b8754541f48b9090d24e81f4eb1ae1a40b45f18c3747f)
(k 8 19 0x1244e8931bc12c570158431bc3883314c11c2287113c20c5510f0961545b0668550b63b8b206f0924183b09614c1dc2a89d16c11c9303712e16c1583307614c258e22f82f4418e512a3781246f24c0b44b0ae08317c1d857083124450f113a11c2a8571446101190f30c828d705919a258164791062a86090712e1243883b13a2f8c60b61544b8eb1190aa8e81d89d1dc2f84702b8930b6648b20be5e8ce12619c2b84b0a618c2dc309060de20c130b60b618ccd02b89d0dc8885b17c690c718233c0f82d8630962b8968418be12c491b40ae498330930ec1bc248a61924442b83b02d0762f8289261bc4e8c609215c4b0eb0ee808fa0c92bc668249ae0963342d8631a40fa3785b19a274c31fc06620c6306311c278530531264a40c8ce0a62b85b0af1ae13c2985b12430c1b92d08e4151b0af18635c0945f1bc07c2b8490460ac1983b0b614c30437a4a3b8249211064342b8591e475))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_36 : ClosedState 86 238 (0x4080140000000000000000, 0x80000000000000003f00c80000000000000000) :=
(br 69
(k 4 11 0x30c3e9070f2638490ae0ec6e88585723a4e85b)
x87_h4_1_35)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_37 : ClosedState 86 238 (0x4080300000000000000000, 0x80000000000000003f02cc0000000000000000) :=
(br 60
(k 5 9 0x41a2a1546a886a0a07620c828471d420c8287f15c0ea8f8710fe3582f85d0a21ac59)
(k 8 21 0x228408ae16c4e8510510aa35847c7395e45c4e85b06b0b66483f8861151342a8531061ac274970b60f4471b41b40aa3586d1324e90f16408a2043fa5a2742747383f0b415c3788213a2585518420c4b83083786b2bd190960d62a8ba0aa09727424a2e09a16c228158471bc30a122f82082d09d0921642e86e12e2a84c86f1442748307f1061444b0cd13a174238830a213c5f18c0da4642aa3a0da0f4470a62323c46b09d23a1545106d18a1545f19c07a12c4084b8521fd1303d0620fc9d02a20a1142e83e0d68e83308e10217c3704e8c212c2c85f0ba2888485d18c7d06d0452bc268c30c31740da4c8962742a84b89917c1ac6311f13a204511d63885e86b08e4b47385b0bd1c21ac298992bc11c378831be6180c82d09a0dc3ea0a1aa314d70f721e154511d41967586f0610fa1742d86744c2744b11717c2884e91f0c66b8750811647b))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_38 : ClosedState 86 238 (0x4080100000000000000000, 0x80000000000000003f02ed7520000000000000) :=
(br 55
(k 7 18 0x208690461b52903b484124908365982b0970562cc618a60da08a2482786918446c5909a1444b05319a1242f85116c3346185b0ce1842f85118c0ac2281c8b211cdb0d304106e15c2f83b0963082f83213c249060570b2254610dd12a25c6d0970f430c2c89516c0641b84b0b2248ee12a1fc2484a8ce12a3085d04b08e1fc6d0a618c419320d22642cc2485f0a68584c9b625a308318b61449d)
(k 8 17 0x2a85107f0c52741b8530aa2e83b82783f0ba4182b85d1b64ac5312d0aa104430531322542488308313a8483f8861060dc4f12c6d05308e03e418218368964b84b48312e2a84f13a0760994944b19a11c7f1a408e3f84846d13a1544b8ee2c8264770d20d21fc1547743c4e85d0eb1245b069a3e15408a30c899061dc6d06397a454278d205720c1f85307612c2784b8b23f83b83b99a124288b63084e82b84b0972746d04f1a41a47690916c12c3142ca4a11c2a9091845f0691061444a44182a8830cc7f11d08e25c2888d8471a49d0510d22d816c7f0a220c258258d2308598d310630c16c4b83315425c4188204213c4b12b2362f8da3184643f8198ee5982382e8590aa3b86d16c15c258a618c1b43b82d8b2618768770f430c3185b1a41a44e84f14416c7382d8d22745f0c71131fc18c7718467))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_39 : ClosedState 86 238 (0x4080100000000000000000, 0x80000000000000003f02ed7420000000000000) :=
(br 56
(k 7 15 0x7a0831fc3b8670ae2541d85315412c2b86312e14c6d0630ee14c9d0550a64b420c970c63081e81984b0da1dc3f96604f27412c6d18c46c830a60832bc758631852501f863104168418460dc15c550dd12c1541f8370962889209516c2585312e2645f)
x87_h4_1_38)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_40 : ClosedState 86 238 (0x4080100000000000000000, 0x80000000000000003f02ec7420000000000000) :=
(br 64
(k 7 13 0x218ee0b214c258de06f14c2e8591fc20a3789e09e12c418d2095132164770490a23785d0d22d81fc4c8860862785707f14c258878b613a728da20a09a2544c99a20c20c2989e2f82d85304b0b614c9d0c517414c2f8da3382b85b08e12c2186184b0b63782744717c2747704f19c1bc7f05309d16c5912d05a1fc2385f42461)
x87_h4_1_39)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_41 : ClosedState 86 238 (0x4080100000000000000000, 0x80000000000000003f02ec7400000000000000) :=
(br 53
(k 7 16 0x128118da064182928cd12e1e831029a4a3342646d0662183884f08612e1e8be0e22642bc510a62483f92909718c550490da12a1142385517c5b04a89e08217d1f08107a2c8c202d41c1542d88e0aa2f91f02da261545d19c44c144670aa16c308118550b6368970eb1247700c8fe12a2782586924a3342f8c21062486183d16c6f029a4a1844c84910516e0bc4c84713c474618c91bc3344c8970c213c658be1b2264749051649d)
x87_h4_1_40)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_42 : ClosedState 86 238 (0x4080100000000000000000, 0x80000000000000003f02ec5400000000000000) :=
(br 61
(k 7 16 0xbe07a0cc258530c61642544d0ba11c7f0d302709e378510624e81fc3193a2182f84e87f31c2387716c2742385b0be144550cd05d0aa6088a93a18c2d81680b0960a41e8fe308758f10aa1741bc9d11712a1e85106117c67)
x87_h4_1_41)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_43 : ClosedState 86 238 (0x4080100000000000000000, 0x80000000000000003f02ec5000000000000000) :=
(br 58
(k 7 18 0x12418c4148c8f10620dcaf06335c1484184317c0c45125c115056418970662684f0ba15c2f8848d304625c208c614c14c0c89904617c6b06b0be1bc298b2368128712420c42481b8470c6368970ed2122f8510970ae348b601184d0864183308e3684186325c106578b61445505b0de30c7583705b07610c359e206f4844086d0d68c8058be14467)
x87_h4_1_42)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_44 : ClosedState 86 238 (0x4080100000000000000000, 0x80000000000000003f02ec1000000000000000) :=
(br 62
(k 7 15 0x6906f075115242408412bc6704b06e10c2992e097034159090ce0f61ac2386310c4b42f89e0dc9d05105618c279090c41ac2985f02f8772744b124474578d307a4244b84b09711c5506318e0d611c1586347c2182b84b0c62c8188590c62787b2123081bc530d319a2585f06f09219c4311307a11c738d62560a42386b18c6d0c90d3086124858de11c7f)
x87_h4_1_43)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_45 : ClosedState 86 238 (0x4080840000000000000000, 0x80000000000000003f20580840000000000000) :=
(br 58
(k 6 11 0x20c299190c104f204c3026a364ac551ae0f2398858531263488d84d18c09a3c8290a2184134810321a45f0318733c49088b1a21a459)
(k 8 19 0x4f04b15c2382887922c0fa24c458a215c1444108108215c3e8961346f0958411023780a51b1941243284502793a1e4238a23e88b86508e0a23e9162f81c8410a210c22c6508b17c5308b1820de8d89588b12a3c8aa04b35c6681b8790de878550651063ac5f16c0ac2382585722c1c83c8aa14c2d8b20371061e43785908230d0f06f1168c849881162274268be19a17c5507792638c2c8fa3080824983b0a630c3ca1e22e8c824d0917c184458511541847d0931d61545b0b312616c458b23381244e82f87d324688289163052b2161261881684b12a308328b23180bc1584b1bc1f80dce517c2385701d99a11c4f0a618a12c238390aa338254dd20a2d88e8c63480de58a561142484186206524c0882f06f2744a8d203e0cc590f20d21643c8eb16c47c3c85908a4580ca7191f09a10d2522e0de22c5506f18c2285914473))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_46 : ClosedState 86 238 (0x4080840000000000000000, 0x80000000000000003f20580800000000000000) :=
(br 54
(k 5 9 0x1d42f83946c45c3790223644c5907d03222c4083a8be104610d2236164288610e61a45b)
x87_h4_1_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_47 : ClosedState 86 238 (0x4080840000000000000000, 0x80000000000000003f20500800000000000000) :=
(br 67
(k 4 7 0x561541c82588e16c3187d)
x87_h4_1_46)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_48 : ClosedState 86 238 (0x4080840000000000000000, 0x80000000000000003f20500000000000000000) :=
(br 59
(k 5 9 0xb30760921e4730331642581c84714c21c2582d0fa42c6304b10e0634747316c1e40dc3c8c216455)
x87_h4_1_47)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_49 : ClosedState 86 238 (0x4080840000000000000000, 0x80000000000000003f00500000000000000000) :=
(br 77
(k 6 10 0x1442a87d22608e3487911b10245c2280d863126368288ae30832909079154348be21639c268b60fa47c8d8330aa1a459)
x87_h4_1_48)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_50 : ClosedState 86 238 (0x4080800000000000000000, 0x80000000000000003f00745041000000000000) :=
(br 51
(k 7 13 0x1e82085b21c3782389d0732646503310b0b626c6f09d21c5d05d12a1bc5109518a0ac1c89b0c505626c731ac0e11542386085b13a3192a2641cc4d8ba2c8328b113a1444c8591dc31c46c9311f06224c8d89a0f10ca26c490723b83c43ba4e2544e8a226475070895274274c70ee26c608751a409e3041a86924c81)
(k 8 16 0xb904186f1cc9905f10e20c4104c8be1dc310db0d62480c6248311cc10e1ec39a560928d8772740871251f22239c3b9323289182906246c4c8958770864444c93a0ee07e1dc9d029062398991541948d8eb13c7504c88893a3280e42393a13a10c278731547514418226c4c8e60e61dc4384a8de42c4c93a2c824c3b93a1cc3a88586b2541cc3a8b908e20c510b20872744a8390b51362a84f1245d0dd07317c43824c730570d64c82651b0921ac264772746504a8922e81245d1822882747089b1945916c3044542787b0991d44846f075a0613c5b0df1cc9d1a424c3785f24219481))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_51 : ClosedState 86 238 (0x4080800000000000000000, 0x80000000000000003f00745040000000000000) :=
(br 48
(k 7 17 0xf30be16449c1698202d893304950952746f05512a2d4168ee093106304950772746b0930fb2546304985d1c61349d1ec09a16d1b12639c650498630ba4a8e60b21bc3989d2641264e8c110234820ceb0d2144254408510ca17c3992639c2b8ea0ea24c409360931142e8510be0ee4c87509327444c3a8d213217c6b0c720467)
x87_h4_1_50)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_52 : ClosedState 86 238 (0x4080800000000000000000, 0x80000000000000003f00745000000000000000) :=
(br 54
(k 7 15 0x21c9d03a92a47c4e8828d840c3b93a0924aa4601b84505c438818d91263784327446c7514406f46c7583f274690950472741d44a869154708b222214c3185b0431ac3846d8f64041cc6d8a24c82e85b8e32741cc918b91d41264e8d20d21bc1b9320ea264348be30817c3790109a1d49926c02e1bc4da061824984d0cf16c24c6906b31c81)
x87_h4_1_51)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_53 : ClosedState 86 238 (0x4080800000000000000000, 0x80000000000000003f00744000000000000000) :=
(br 60
(k 8 17 0x3987b0951325b82d87b0d90d25b9114940b43b85909512c3087f8f6158668431661662589488310e12c410ff10e3d83089d1a4264858d61c81cc8496e086184144950ac12a1589609d2542e86120c35a3210b2460e4209061022544e8761621988d83286d0d2264371ec0ac3389512c1942084b10e49c4a8348870dc5b11c16e1641d8e612c0826990b16c3583086b13a3d83904318613a3d88e3782c88104d0d61c8370ba1b43a88586707a174368de4d83089907b0a22651f05f0ea678678990c23285711f0de2646789b1ac1ec2892a0951ec4109513212a7d89b0cc48c4a8990a23683986b2521d64d8610762541d4410da2c87f84b0b24381a8ba12a30c1bc591dc55)
x87_h4_1_52)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_54 : ClosedState 86 238 (0x4080800000000000000000, 0x80000000000000003f00740000000000000000) :=
(br 62
(k 7 18 0x328750d21dc23a1bcf12120949091518e0dc2785620624c4927415c498908991b64e8298631268482c8aa26c6d10913a24c2c84c85909910428856126248e603b9264e80ac931c62a8c20c626c1040881b04a1843a8451cc5a8e706219a3b89d0d2136368ce07610c3ec3489d0c21b48306d1324d8c302586e3988f90b0da26c6f0eb07620c4d84109605e1845915479)
x87_h4_1_53)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_55 : ClosedState 86 238 (0x4080800000000000000000, 0x80000000000000003f00540000000000000000) :=
(br 69
(k 7 14 0x8889d10239c65039865264408728a22e80e63286f1b61ec992462a84085f1ce3084c8b224642c308450b20ce408571192068f81842b4447d06c8411f44e91b02193a2047b8d914426c2385f1ce3083082189d1ac818d92642645909d1b21442c8990c22b8da0aa1b41046092b0fc1884d03109a288611021640ac991ce3a83e85d0aa1021bc278510aa3a84d1b21322046d0bd1b21b45710b0da0bc408571643081c89b0aa164648611ac79)
x87_h4_1_54)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_56 : ClosedState 86 238 (0x4080040000000000000000, 0x80000000000000003f20f97e48200000000000) :=
(br 47
(k 7 15 0x6215c5106583b0968d84319412615c4b89d46c1282b20623e24c4a8451046f06f22642c3c490992344490b20ae4940de2182f0ae2742b04318c2744f05925c13c4189711c6902385512e2885707e1262582b86523e0b4268c712e2746f03b13a15c6918447c2b81311f14c14c498760ac3ac4a86613a24c6284f12c2541984f18c8683190b16471)
(k 8 19 0x9613c25c5709314c46c248fe18625c14c2787f15414c8f90d4641fc868963882482a88e19413c1c4470763f88e82f08e0ac1d89515c20c228960561062190314c690608951a41fc2784b1c45902b8c90aa4189304b85520c298e208a0b4258418aa25c7f02585320c4e84f0ae1fc6918401885a15c51069114249060cb1a420c510510d24a89309212c6506518246c288690ec0d2124830ca12c470650fe268958690692545309323a15c1980512a06e2984d03309a2a84a8963081a51b2161845903498610613c4b1c408c3481585a12c11c3482a1062293a31820c348c213c2a84b0ca06c20cc50611621243886947c25c20c4ba4a1242d083166254258931443fc4a8710a21942588e07113a618cd02d096238c60927484a9ae0cd4a44e8d71d2268144418711244e84314c6f))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_57 : ClosedState 86 238 (0x4080040000000000000000, 0x80000000000000003f20f97e48000000000000) :=
(br 45
(k 6 12 0x24c9591b1943346b8de1c444c2c8710de1fc4b12b0a2164388aa0470c2388498ca0e24a88317c194248590e20921644b0aa3188d8d70ca3ac0c8491a41c4165250aa1243483786917c9d)
x87_h4_1_56)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_58 : ClosedState 86 238 (0x4080040000000000000000, 0x80000000000000003f20f97e40000000000000) :=
(br 51
(k 7 12 0x2a81c4532f42543884a8c21a51d07112a1a43b0530521041d88a13a3a44d04a8d20dc16c4109d18a2582985b1542688e0a61b61c42aa3a062254471940722a83708212a348651190aa1a45b16412e2583308614c2d9070590d214c30917274114308c51d21d81c44b0930aa14c388a216c1c43f1945f)
x87_h4_1_57)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_59 : ClosedState 86 238 (0x4080040000000000000000, 0x80000000000000003f20f97e00000000000000) :=
(br 54
(k 7 14 0xca13c36c5309611c830710a60fc0fc651f22f8238430e20882f84d0b212c218530d2254570cd0a224c3485f0ae25c5b08d8470470e4650ae12411c79917454254971bc05612c3897a1147f04a8e712c6691d07125c46c690450ca46c1a45717c63011a3a11c2281f85b17c67)
x87_h4_1_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_60 : ClosedState 86 238 (0x4080040000000000000000, 0x80000000000000003f20f95e00000000000000) :=
(br 61
(k 7 17 0xec11c1d8d20e40da2884b06d11c2285b06918c2a90605b08618c498d23288189514c2f43106510611440c6f0a62082083513a19a3283489d066298d71841542389a12a10409c2085b12c194551641a41a84d0620de2086105b0c23281850b08a18c958590ec45c348632745f)
x87_h4_1_59)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_61 : ClosedState 86 238 (0x4080040000000000000000, 0x80000000000000003f20f85e00000000000000) :=
(br 64
(k 7 14 0x1bc2b85b0c20960963785709e16c3387f19405c3f8c521a05e258e20d21fc3381c47f06e19c279261ec1bc4b0f316c470951ae3a43889a0c34741244505e11c258a60ce15c2182187f1a41fc6509e12c2983889520a126328b625a12c6105b0823d8b222e0f624d1d06616c848470370562522183304312c0ac5b0952746f117056254530c50c912a2d8330de13a3144703307612c591c45f)
x87_h4_1_60)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_62 : ClosedState 86 238 (0x4080040000000000000000, 0x80000000000000003f20f85a00000000000000) :=
(br 58
(k 7 14 0x1171a20a43040c8a22c41c8490051863fc088d20aa1bc410688b120c1545b0af18c4b4619263881c8348821243e44ea522323887189d144408d714c1c42981d8571444089a0830522082b8a218e1264e85718411c46419853474810b109e388274c116220c2b8d22f86885509e18c13c710f61262522d87b17c59)
x87_h4_1_61)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_63 : ClosedState 86 238 (0x4080040000000000000000, 0x80000000000000003f20f85800000000000000) :=
(br 57
(k 7 15 0x3d0630921a41585525418c4e9290550ce3343792a12a3346905e0a22561bcb10d21551d1940c64a8958491944d0c70ce02c1e8650812545311b0811ec1bc1ea521940c4248510b21d8249d60564a8be0ca0cc3144a84089d34d1d0821a47103a52b0822483102b0aa2888e8451c42bc2a91b096349060e20521923883b4743341992a1ae0dc388a60f6194288550e24a44a8be23e05e3689520c5b)
x87_h4_1_62)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_64 : ClosedState 86 238 (0x4080200000000000000000, 0x80000000000000003f42d53400000000000000) :=
(br 56
(k 7 16 0x15431411c2d97a45c4d8ba0e63741f8971143784b0418971820fc6b08e47c510730963182286d0ca0640ed1906b0824441b8194b42d44185105a1bc328aa0a238c368964240dc338c726c45c7c8e61b21845f2644ac2a84b0c63ac1cc5f0f71443ac338e524a1cc6d20e04e17c2885a10612c31a2a25c09c289363e81e86d0fe22a25c7d13248c12e3ea1613225c5509e1940a42e89926c8700c85112e3e89911d0be1542e8da39c59)
(k 8 17 0x3445885f04505a19c25cc90be24a4605a06615d1f0963084102387348c1be1ca260dc511130a249c228b20ce07a0c42a96210434423883096174610d514419c3f8430c217c594ac0aa06258a560863082f8b205348c3082e8b2288c60721543285d092164208918650b21745121c192898630ce0a2438da0a21842c93609a12e3786710e1cc2d40c82189b1246b0e30e621c5504d0971363787f0c619c4644d8d60c6398c20871de3dc6509707349c328f71ac09a4d86514c6d0f90de25c438730670de1cc650da2e82d84f0732d44386d865042368318870da2e84b8c22f83589b0c52169691716499))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_65 : ClosedState 86 238 (0x4080200000000000000000, 0x80000000000000003f42d53000000000000000) :=
(br 58
(k 7 14 0x3e86b1041882686316230449c588da91816c959061ad1b07313606a10c4b8fa194610239623dc308a20270fe10c9b02d0da1346b1151061cc530ca4c83589710611c8b8292560512e4848971f425c991c42129585112b18449c0c92b1c41cc4d932132368ba0fa0da9185105509248c298e21cc8704d8e122e1c52d1ce1f459)
x87_h4_1_64)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_66 : ClosedState 86 238 (0x4080200000000000000000, 0x80000000000000003f42d43000000000000000) :=
(br 64
(k 8 21 0x6d0e62b84b02d1442d8208ce0961442d8e20d61b42582887519c2b82088716c470490831b48789a2060ea3685b0e62061cc6b06d0ea1f46714c0a619c43871454168170863283a8730d61c41ac3a8ca0da3e82287d0ea1b435a2e4d82b86d0a619c09a8a83d09e3286b06510c9903989a0e435c3d0651042644308a1242644b06513c2881e8d61321d47109b0a210c368b619c6f03a8da43c1681a86b1942644d1fc0fc4c90b2420961cc4d09b0a21b4258b63080d42487205a8b81b48708a0d44705126c1b4268560b621c1684509e09e32843264298328350d613c4c8ce1361bc168651c45f0f913621a0cc32a2e1d41d44705a144438419321ce136858b62e896860807046374218514944c84d07e24e1341c4218514944d89916c59)
x87_h4_1_65)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_67 : ClosedState 86 238 (0x4080200000000000000000, 0x80000000000000003f42d42000000000000000) :=
(br 60
(k 8 18 0x5e83520a14447c3f8c626408e3a84d0991bc264718aa0fe308630871322e82385d132369360439da4091f0da38c47c369323281e86d0ba1322a86517c0a23a83d0aa0fe3681f8491024d85f05b1940be21d1d05a2e8b20b91aa31c4089a2160c44c8ea0f4132858aa24e35c1a8da16405c1084913238c651ac1943787189b2642650d0a218c0f46b0511642f48686b0a2164194991b41542c90e3881944ca3e26c1946b1020d64743289b1b22c82e86524e164711cc16a1fd071ae16235476a4e24a12828836a4e1a88a92507e24a10c6d0b2354550330360b4258631941942c8630a28281fc710560a21950706a24e10c490ba4381fc36a564549b1f41742645f0ea2463e83e8da0ea328590b709a1d4329071ac1f4710ef2421643a89918497)
x87_h4_1_66)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_68 : ClosedState 86 238 (0x4080200000000000000000, 0x80000000000000003f42d40000000000000000) :=
(br 61
(k 7 12 0x1444347907f45c45c228438aa1cc990eb11c21c7511f1ee1143682d84d0861b4991941270ea958791c4328969172645903f8ca13470817841164810810722c43644083f0bc9585882505e0d82a8ea10c1cc0e4c903d42c1446303d12e388811847d0710b2174128269020e43286c8fa0f2334328811320941c45b1845f)
x87_h4_1_67)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_69 : ClosedState 86 238 (0x4080200000000000000000, 0x80000000000000003f40d40000000000000000) :=
(br 73
(k 7 19 0x3d4ac2084905f0fe11c3587b0ce16c1ac532042686a8670a616c0f4378811ac25c6309a38848c318711f4408a210247c248711942463e9270ca2a814c2f8491023e87106a1342a86516412e3e91b24e19416c811741ee1ca5c87306a0c62a8651f4408c20b20e24ac398fa07e06c1a85120a4081084d0b649c318d636830440a461443082886114c8d8710d716475)
x87_h4_1_68)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_70 : ClosedState 86 238 (0x4080080000000000000000, 0x80000000000000003f40f44c00000000000000) :=
(br 64
(k 7 14 0xe21ac1ac298710d23983287113c1063489b0d6218268990d61361ac418ca1c46d07f09a1742646d12411c20c650e62061a49b1e40d41c46909e3383684d86d0ca19c29a1e0e620c4916c04d0d2278431b432c6709904312a1c85316c5f07f0e609a6682e8921e459)
(k 8 17 0x46c0f62087e89205f0f62d8723286187b0b617c3f48d8451c23183987f14c8c87085b1ac4d8b224e4642f90b17413c32c550f64442d8a223a3e48285f1190b22e88c85b136444511b4348668358971243981cc4905f19c6508e99a3481683d06e0ce4a9b217e1443587f0b612a26c418d21fa3e46506517c2c8aa16a17c5d1050ba16411c2a8ca17c3582111f0421a42a85b0ca4d8da4c82bc154368d612e3f82d05211c3f42390b1364a8921320ca0f42792e13240c5502392a2484c8551361ac6d17c711230ae42c2a84d0630fe48c7e89491d2222a8ca0b3106248e20e209a2a8d71190360dc4c8ca23825c7287209a42c2e8aa07a1742a8e22f8858fd2462c83283f8e30621644d0aa24e2e810c5f08e1746d26c79))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_71 : ClosedState 86 238 (0x4080080000000000000000, 0x80000000000000003f40f44800000000000000) :=
(br 58
(k 7 17 0x9702192e1cc9502785d0d64b8628e69381ac2c86925c3989202912a0c44b84a8d215818872124670390621442c84a8d21722c42c8c111c5b0692561645505b0c32542692709514c7f0328fe19c49c5b1271248105ca4e1de4a85c818841092238d61644082b85517c6d0298fe062278298ce0d24ac5504b8d64241985312a248e20430b60dc0d87b1fa238390190661344085617c2a8f20f20a21e467081246254338b61549b)
x87_h4_1_70)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_72 : ClosedState 86 238 (0x4080080000000000000000, 0x80000000000000003f40f44000000000000000) :=
(br 59
(k 6 10 0x388650b2174348248cd1064c84d81c89b1943a8590751745b01589b0e24a86689b264264398d212a0e44d8ea3688586c85f49c0e48111d0b61a4991e41e24a8750f21cc55)
x87_h4_1_71)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_73 : ClosedState 86 238 (0x4080080000000000000000, 0x80000000000000003f40f40000000000000000) :=
(br 62
(k 8 22 0x1aa0e244c198ef096144eb03489e1542887140c1d42d0648414ac348511062180ce31c328d60ec258990a65e88322a1061684189e10c4903483889e11c8304c8673bc0a87705a258431e41e4779130e220c2a86d8831b49b0158431b41a42786519c8107109e1321c49709709e10c3d8aa06a33835883086368be0430765987b09614c4d8811322c83a83a8790ac1d43c8ce07f12e4c8511540dc208591245d05d17232c1ecf91c61de818330990da2d45f0e22061549b05d10c63)
x87_h4_1_72)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_74 : ClosedState 86 238 (0x4080080000000000000000, 0x80000000000000003f00f40000000000000000) :=
(br 78
(k 7 17 0x348248c61740b63c8550ba4182490f20a11c2e8ca21e124418631f40950fa264bf474238b2047474248d61210fa1fc491b40a4338950861c22642b0cb0d66284704f08625c630f61061f43d86314c20c4c8aa2f87089723225414c8e8e10e4238398531fc464238d20d62c82387f0a62d8859270fe11c298ba1062a8ea05d0ca1e44089920c7092102b1ec1245312716c1243a8d6106204c50aa22e1142987d07b2647d8c61cc77)
x87_h4_1_73)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_75 : ClosedState 86 238 (0x4080010000000000000000, 0x80000000000000003f30fc95d0000000000000) :=
(br 51
(k 6 10 0x1843998607a16c1481e8350fa5987222e4a43e92112916d1903923a23a8c83e88e16c9d022a2e0fc2d83e93a1b813a1ca3a2e413a1c8b60821244706e2889284f0e60ec16c3e93a0d453)
(k 8 17 0x2285d0158431ac1747705d14c1f44a86b07d10c5f06b1649d0410ba09e12c6b0e113445c2182b0f628819814882114418158a21343b8be18a0fa1dc371640f4288a63981743e9272bc3ac2b0260a62180fc499921344f0930fa174298770f61b84184f0ae24c1943b8f614d0f026a366381068d85107e14c370d612c2f92a1f619a49c2182d05f12c3d87214c1742987b07e1343b86e0863343d84f04c31d152741344983e86e1dc178531cc6106b0a21642f84983707e1347307704d08612c3983f0ee1b8e121211c6106b0c22544f0770288be0b41b8951842784b0d61c8398a62484a84b0f61940421952725a1343918617415e3ac390d6104398c32741cc4a87707712a3d82107e1743709d19a3040ac7314c5b))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_76 : ClosedState 86 238 (0x4080010000000000000000, 0x80000000000000003f30fc95c0000000000000) :=
(br 52
(k 7 14 0x2903da5a4180b02d0521c82e84d0f413c3e84d11c4a8c20f62547305d12a1cc5b01507a16c16c4719c11c0fa4985b0e62543707b0ee16cc5021a4e4742d8720e611c5305f0ba16d1927419a0f4730c119c11c1e8392742741c89516c59)
x87_h4_1_75)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_77 : ClosedState 86 238 (0x4080010000000000000000, 0x80000000000000003f30fc94c0000000000000) :=
(br 56
(k 7 15 0x1e240c498771d603487a0cc6985140c7889309d06e0cc1e8b207e8a8e613a0ee068254fb18a1f61ec9d494274328be24a17c5116c40c4985f0ff07a1343e8e612a4ac8a82509a2d82f83e8e612a2d86b1644909d07d09d1445d0730b62744a86517c2289e12a0d21cc1e96631405c1688a22e2544988e095434628b20b64e81989d05a0ec258fa12a1f44e8d61e21cc278a20fc67)
x87_h4_1_76)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_78 : ClosedState 86 238 (0x4080010000000000000000, 0x80000000000000003f30fc90c0000000000000) :=
(br 58
(k 7 15 0x4904704349c1ac24a2a0727893a09d2122541586b24c4244d1cc1141889d0a213a2384f0c309e0564242387d17c430660ec3044e84f24c24c530e63082e45d09221e1742682d06e13caf05305a064778298ba3089684a8be0ee08c5927414c7316c25a3882986b0e64a4451a208a1c4770932741cc4987e2520dc1d89d16c67)
x87_h4_1_77)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_79 : ClosedState 86 238 (0x4080010000000000000000, 0x80000000000000003f30fc10c0000000000000) :=
(br 63
(k 7 15 0x5c89304b0e64242e8b92462122087a0ee1741dc610ea1c4290750ba1842986b0cc4b41b82d24612c1244111c48c124470950bc254770471341245d0530e248c398ea2d824c298770b41c4918320dc2080c84116c650298953349182490912a1c42d8820dc258b919c0b42285d0b60b63284e88e0c22750f04712469)
x87_h4_1_78)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_80 : ClosedState 86 238 (0x4080010000000000000000, 0x80000000000000003f30fc1080000000000000) :=
(br 54
(k 8 18 0x21a4a3a432c2d92d1263d88185311c1c45f04924a0e22f8ba11107e948470720fa1b8238088ba17c498e207211c3889a21e2da5610615c3985b20a10616c588c717c20c308f6135230730d61c41ac23837174424619170e22fa360831cc0e2248511ac1f841886072258968ae0e62989288316c0a4418f60f612c1b8530ae16c470711d245c5f27405d45c4f06a0fc2881b11d0b64e8ce11d1f445c8309a0862f82f84309e14c2689d0ce238fb1a439c3884d0a61941ac5d02a3f8274470860fc3984e8be1ac7385b1230be2682887314c75)
x87_h4_1_79)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_81 : ClosedState 86 238 (0x4080010000000000000000, 0x80000000000000003f30fc1000000000000000) :=
(br 55
(k 8 18 0x2d46082d09a3f85a84d19a3982bc3487b43c0841a87b0fe2682d18406e134178c21fc3984a02b1cc49c610a21e83f82d07a1d42689210f164358288210562f84a8ea124304248a62d84a82486945c3a85b19c1821347f07519c0f45b03d09a248e215e0d2338491f407b17c6a86b08e0924187512a578359091a60ea39c430e61181ecaf0d617c2982f9ce12420c730542b8748510924544d12d0e612c1cc4a82d0a22f8b602e11c2f8951a49d04309212c6587302f0364189291109a46c6504d1d44741787513a2988b80d05609a16c5304b27412c4917c6d03a87b2bc6983093a16a0941683d13a1d45b05b12477)
x87_h4_1_80)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_82 : ClosedState 86 238 (0x40a0000000000000000000, 0x80000000000000003f00fd5000000000000000) :=
(br 58
(k 8 16 0x4a86f0a61244c86903f0a61c43d8830d624c5504a8e20e2124b10a21ec3481fd2d2646703da562641ac690991bc4a8931cc07b2c441a5618e1fc6906916a0cc3793224c6d1290861444ac3f8991b44981b8711ec610831262541a44c8da1062546117c1061b52b12a0fe20c490e212a308184950fe4c8ba07149c4c8950c21262646d0951cc30c6b8930e209424c3892a0cc2544c8ba3f8b624e24c4a87b07b0be0fe2686f0b624c6d03692a0ca3d87f18424c550931dc59)
(k 8 17 0x4b41242c8fe072144348ee0d2144188430491fc7d87719c20c3b8490a21a42c8b611b1fc304770be2cc6104106f0fe2c824d1b184348550a60be2e8670c10aa0c4348411ec0921a4329261042b85b18c0c4348ee3983f9210860ac164498b61bc14c2a8e60fe308d60f63bc398178ee0ee3482c8ba17c6d0610de1941642a8651150e610c178c23d8124590ee1841245d0d23f80ca268371ec1147f0491bc0dc7309518c9085b1b41541847f0550d23986e8ba419322563e41b43f89920c2643485d07f132418931cc2641983687f2542545f16e3d841c4a8fe49c0bc0bc730c61847b05d0b617c6d1641242547309505a2d82d8ce15416c418da132254611dc71))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_83 : ClosedState 86 238 (0x40a0000000000000000000, 0x80000000000000003f00fd1000000000000000) :=
(br 62
(k 7 18 0x8a0d309614c6f0ca1a4358248e23f85a8938491c4550958831c44c86908e3684c8138990da3886919c4ac148310831262888383f1c4730490aa264368368990f63384c8e63b81b4398710341a44c8ce3187186d18e4a415c418c625620c710e63085883f8d21c44c8ba1260ec0ec5505513c1fc6700b086308938e626411c3b8da31c59)
x87_h4_1_82)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_84 : ClosedState 86 238 (0x40a0000000000000000000, 0x80000000000000003f00fd0000000000000000) :=
(br 60
(k 8 21 0xe42586d0b617c338510c61841cc2f85b1d43588688592b24e3a9060b64743483b99619a1a52506b0e619c3b99223a1a45f06512a8984a87520c9904a82d33c1d43589a1941e86d21e3d89390725210641c20c5f26442c6786520e358264950f620c6d03d86b0e62683f0b6132348ea2a8368950ca0da13c2a8830c24c8f30b91ac11c7b2521a409a2a8690c21322d8348ce3a8fe25211c4c8858611ec3f83f8991ac132138350a217c750491b46f0938fe1842689682305f2643b8aa0be2646d0d6388678328690de3f82f0860e2358359c608e368611f40ec338378fe1ec3185103d8951fc7505b05b1fc3187b0ee328254750a236810c3fa563e8b20831321f48983d42c0ce1f47f0862c8248da38c5d)
x87_h4_1_83)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_85 : ClosedState 86 238 (0x4080004000000000000000, 0x80000000000000003f30fd9840000000000000) :=
(br 78
(k 8 19 0x4b8551940bc6101a8c24ac37c5109241824c2182d12e3084109202d18424843144530b205a0a225c830b212e1441f8a605a258e210b24c4b87515c0a2889250b21244ac248a6072154299031ec14c2584f162388be0a61241c42c84940c218de0f607b1442c84105f184389263ec731230e20621144985940c8c8c60430c282830810c510821c41505a2385887112e1cc30a3a02d0de289130922f8218310821c424c491d409e10c398a20a22484112e228d60e21b2818430e61843648189208e17c1d8530e62c8ce02b09e1e8371110f62182192e06f0ca114218d617c2b8931240a41e84712e3942f85718415c2c87b19c1841851d18c69)
(k 8 15 0x40c0622060c44f07a288188d209e1ec1e8b20be3ac20c35a4e3892e1a624c0be38c8c9093ac6992e4ac0a61ec971645505510c0650de91859853164484218d20d60d69384f1c48492e0d148c47c7106f164551241724a49185902b1ec9312305a1241d85c8ae1944195e1d60cc4187b0d60ea1252701984b0e48b8530391ed2301705a38815d2324e2a92e3081e85512e12e4184189312425c3103112e1fa498c212620849c8f8d320c4b8e205f144108b10760f61c497164730490c24041884107b1641ec691a21c467))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_86 : ClosedState 86 238 (0x4080004000000000000000, 0x80000000000000003f30fd1840000000000000) :=
(br 63
(k 8 18 0x8a83d0520c43396225242c59020c2e8934a47996620e138351841944906522a10c758d20a620c1bc2ba4e2069588c8b51e213c49832388878eb0470de19434a3e8886c87e8832c46481d85e33c20c2785d1d611c1986f1c4194378711d60c84185d0de0cc278c6918938650921547586105e8630d28a81718a11492a5a226338d60922e43ac590d21c420c2d1070ce238248530bc9d0490821843ec498451c40ec2989312c20c2589d1921946b1cc4a4178471060cc1d89d0861cc2985e8961ac97)
x87_h4_1_85)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_87 : ClosedState 86 238 (0x4080004000000000000000, 0x80000000000000003f20fd1840000000000000) :=
(br 76
(k 7 13 0x144144298590aa3d83586340c0e220c9709e1ac2f8620832745784b8a61921946b0be24831820c2585f2752b06f36c430651060a6194379f605e15c4e8971c440c4e8d63985786518634c2f8430c61cc1946d8c31ac7d83583b08e17c7b19c10c318832321cc274238971ac7f)
x87_h4_1_86)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_88 : ClosedState 86 238 (0x4080004000000000000000, 0x80000000000000003f20fd1800000000000000) :=
(br 54
(k 8 18 0x958710d248c1c41952522a0a448c329065e83884512508a41a3a3bc0924944523a2d42f0bd24a19c2282a00f8732c52b0c21a42747124c3842289316220214c9288327431a0a1090fe648710711443ac3d8d24b83c41893a25c418710410e20c42b09210c2743f8c2238918730c2092498970390520c4298450924e8690ce07a11c338971c45f11d20a0541249313a17c590198430c61c83189d1fa1fc610971443ec398970be2c8908491c212c319111a41cc4984b13a38824c490721446b15c17c3787f12e32c1fc430d30860e42a8471ec1ec2985f1b63386b0430fe1ec6906f18c99)
x87_h4_1_87)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_89 : ClosedState 86 238 (0x4080004000000000000000, 0x80000000000000003f20fd1000000000000000) :=
(br 59
(k 7 13 0x108310b242c2884b8650b23f825cb91621645507f1aa41c25c650b30861442f8ae3081ac6989325c1947f0960b21bc5307f154490b319e0642183511f0b219497132338958fb02b42c042194494841884983b08615c3283d8d6164612741942b825c6b126248219112420ac4b93a12e0861649d1846d09d0a2264274fb1b625c73)
x87_h4_1_88)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_90 : ClosedState 86 238 (0x4080004000000000000000, 0x80000000000000003f20fd0000000000000000) :=
(br 60
(k 8 17 0x4ac4e8fb04713a0a225c4f0ac4ac0b03604705a09e25c5d20c1c45f02d1fc4b02f0c215c444368fe27415ceb18c11c2785f04f0ca17c4b10722a194258c64c84186613a1327c8490be18c3b0d520a2742642e87f106958eb12e2186f89d0391fc0942742102e9281c8831240d88387f13a0947112e20e4c84c87f1546b05d08e0be0fc348472744b88a932338598c30c60c64e83303fa562183189713a12e4c8d63781a85f13a10c1983b0b10ca258688990de2746b09913a8886a8a20d6308971dc2742742c8834ac1442b89d0832642a8d625c73)
x87_h4_1_89)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_91 : ClosedState 86 238 (0x4080001000000000000000, 0x80000000000000003f20fd4b80000000000000) :=
(br 42
(k 7 20 0x3c50d09515c2686104f04f0ae938ea1062541d8430ea3f82f41f85d04605c1483520c2c46507612a10c3f8823183f85d07f082238751ec2364a8be1a21849381685f25447c348491fc6b07b11b216184208fe0fc590c11271fc1a42887b254818b625a9584186505b1061947b09518c4ac3d883196144308be20e359320ae1ec1fc3d8d21f6368630ea1ac254928e30ea308419320920943689517c2543a8b217497)
(k 8 19 0x2320dc5f0391f63581b8691a20da849210fb1ac2fc368214640dc6718c18c1f9110d6124338b60394a4464950690823588c8411641b8fe12a0d4268650110523f41b89604b0a215a160cc0420b41f8492542082901706e1a86518c30c25a4606a0c64a830a460c62f8511110ca3483f4641be0dc3f0924e83a84b0be06d17c1182d0d20cc391748305f0d60d61443086303689618418c268510c29698643c668848cd4643345f20c1863ac668720dc5b12b12a19c6906c034a4e418950e40721343a85f2543f86e12a05f0d24a86e3ec9d037246274611ec3bc0ae1b4950be164106848ca1b81d43707218c291090be4ac1b1da039254778254830b21ac630fe3092325c344288672421861623485d20c25c589210ce3287b07b03710625d112422f83282f8410e40da2545106617d191ac0c64849504712a2f86b18499))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_92 : ClosedState 86 238 (0x4080001000000000000000, 0x80000000000000003f20fd4b00000000000000) :=
(br 55
(k 7 19 0x2087f09e4142a81587f2f44145b0a218c444990ae06a414288990c6308728760ae0ec4706306616c1d8ea096254254990b61ec5f06a8158ae4a82550b25c0d41e89718c0ae144951d40c24a84a8ea1542693235825c3f8990ea18c6b27412a3f89713a1ec59)
x87_h4_1_91)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_93 : ClosedState 86 238 (0x4080001000000000000000, 0x80000000000000003f20fd4a00000000000000) :=
(br 56
(k 7 14 0x2d1bc848c304b06b494248b613a2086a8b503d0ba1b4b70661aa194491290a218c1ac6d494830c30f61ac848eb020a4a124358b6474950c90ba0d65c92e2324b40c8411c623a1ac4183730c199320b60cc3d83b0da2544189712912e33c5d0971061ec378332641243f0eb17220c4b8a22a81d84b066474358288de18c0d63183f0a24b84b83d86b12a578c32645f)
x87_h4_1_92)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_94 : ClosedState 86 238 (0x4080001000000000000000, 0x80000000000000003f20fd4800000000000000) :=
(br 57
(k 6 12 0xfb0f69181a8411f60ec2893207e2643251b2542644a8c216e25c6b11f12a38c41c7e8d31327d92b20c06238c2e9060ca4b87c91d02a324951c40dc1c49513220c2645b07b1a49d)
x87_h4_1_93)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_95 : ClosedState 86 238 (0x4080001000000000000000, 0x80000000000000003f20fd4000000000000000) :=
(br 59
(k 7 14 0xdc0d4670ae0ec128d51290722f4679062324b88c9250ce4a8328328cf1fc358b112e1645506789d08e418950b11544b8591c419e3f83292a1fa4e8971b40d4388d10b512a25d110ca13a1fc5b10b0e61344a8d64c842c3893230c6f)
x87_h4_1_94)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_96 : ClosedState 86 238 (0x4080000000100000000000, 0x80000000000000003f20fd5000000000000000) :=
(br 61
(k 7 13 0x588410b61145511b1bc1c8db0391442980e64ba4e2542f8ea0951fc2545507a0ea2d84a8da0550ea958951d64b8498951cc3b85f049a56308e205334c8487c86212a218668711cc0e2918650d64a43b8951b423a12d2312e4541686518499)
(k 8 21 0x34c7e85d03b1260920fc298ca2363f46301da5214c238b60922e83185b0a6338948531cc0769482f08e0fc2485309319c610c31ac7f01586f1cc0de134630a610c134731fc46c930931542548592b1d22c43f8b61264b8188e707e16c2f81d8531fc498c23447503f8931d412a1942e83b24c268e60971d4154298e62d85f0c112e0a63f88d8350ba398c60ba12e154750951fc6b1a205d1fc6706b0751e6958db2163781f85b07524c3386b1849d08d8531d41744a8670fe0a63a86f24c6907f24a17c39c358298fe24c2d8ea0961ac1ac498ea0fe3986127413a3f8498db1cc971b448412e358691623f8d126417c4b86906b0da11c278358c30e64a81d8ea12a34c279320d64e8fe0c512e1442fc631cc1844b8ea4984947c8751fc25c931747109704b8530d60fe25c9349c7502f0ea48446c9585612e2585b0c50aa3593a1c21ac25c7f26477))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_97 : ClosedState 86 238 (0x4090000000000000000000, 0x80000000000000003f20fd5040100000000000) :=
(br 47
(k 6 13 0x1dc16c4a84f1a42a825c770f6308194308391ec4b8ce13a0d23d8d619a2543b849106378154611cc0de274cd24e20c398971d416c1ec3992a25c710490731dc378710ea40c5d)
(k 8 17 0x4e83301a1243886f12a17408e1c42a92e34816c4b829a5a20c8c8e2186348838c23f83748291120c2221548310c2545b08314c75012c610ba1a4249061061bc950ca106388c60248ba10c1062482d1a43292e06e15c0284a8d20b4611071f23f81a43092e1fc20c5b0a60ca318f92747701c49713a4182d8970b724a348491fc1942187f15410c0cc2385b0de25c7f0aa2e8274189061fc6107f1061c49508312a3a8d60550a21a4830329623447704a9063843f9211841c62547ca56388918650e21541245d09718420c951ac1fc418ea39839835a5a1dc5a86185b08618c358951fc1cc6992e3380f40f49d0b6348650370a616c750318690b63a89e13a0a6968510ca2a88786512e1d4718c22542542086b0ca1da36c8b869184670e312a1d4878690c214c7f0650a2184388531cc7b))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_98 : ClosedState 86 238 (0x4090000000000000000000, 0x80000000000000003f20fd5000100000000000) :=
(br 54
(k 6 13 0xce1cc298298471ec950ca07b1621ccfb08630c6f9251dc2545f0430630751547b1ac25c4a84b91f1dc2b8e20731dc1144a8551c40cc4b8551ac7f)
x87_h4_1_97)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_99 : ClosedState 86 238 (0x4080000400000000000000, 0x80000000000000003f30fdf000100000000000) :=
(br 59
(k 6 10 0x256254498938950951a41a49325c12e378b12562a84b84ba4e2545b09318648c24c9519c14c4a8970951c43489309309325c6f24a4e89189d04d0b64649512e24c6d)
(k 8 16 0x3582e821092064410490b60fd230188e616c4b81f8971b52b0b91620c4858588ca0a448c25d0b0a62093a06e48c0d8530490b90928d9230a62088c85f2461c8208970da0e4291190c49509504a8923a44104e873104b905502116c3387302d0e60a620982919261823c46689d0530ca1061949384f0da1cc9d24c086368650d614c2b86f0be0a61ac6702b8da19c4e86f16c95027519092418e91264b8a217a2749682b8620c6274178da00a1445b05717e0648e8198e60651cc1b85119c9502913a0ec1a833873254274918a61949309d0a606a1945b019867274930392545f18425c25c9d12d0b34642f92a1d619c25c5b06712e3086b02d9e24549524c2bc3589d12e938e22161c4202368218aa082398298490ae0846149c0be368670b61cc9505a8af0e619d271824988587125615e1cc338712544992e1864941c49327469))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_100 : ClosedState 86 238 (0x4080000400000000000000, 0x80000000000000003f30fdd000100000000000) :=
(br 61
(k 7 11 0x8a1742881a49713c274498971541a4208390971444e8ce2362546d04a89d1a42082382b0721545110c0ca0e29590624c4a8168550d217c3293a0d2288b625649c4b8d709319424c710608550d2418be3084e92912a14c73)
x87_h4_1_99)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_101 : ClosedState 86 238 (0x4080000400000000000000, 0x80000000000000003f30fd5000100000000000) :=
(br 63
(k 7 17 0x20c2e85b1c405a0dc490e24a816c298e29382492b0c44ac9384912703e14c198248ca09e38a5222239d170330a60ac24843062238820c106a1b8410788820dc8c8ba1541984a86519c168c208e184218328b607e19c3885b12613d271a41241882382e84d20c298821a40cc611b449c3492e0654ac0cc6109548c20c708930763488d89a0c2298e608e25c33829a4e0e64a8f60e10a6208290620ca2481752709e25c710cd1a49d)
x87_h4_1_100)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_102 : ClosedState 86 238 (0x40c0000000000000000000, 0x80000000000000003f30fd5500100000000000) :=
(br 48
(k 7 15 0x1bc328630f30a21e614c2a8ca06f0bc21895126144258da05546c6f8d62364ac2586b1e63187320c0664b85712a20a18c3786524c45c798d20974ac328d61d210c671231b47702b0a60d22a81a83f0a24a44987218c848f610508e1ac830830c63d87d8951dc5b)
(k 8 14 0x22e14c2a8328c508235817c298ca1622e84105d144630658be0cc2c51b0a23680924189517411c2d8ca0ca14c67049041194124551ac0e44181508a06e14c491b47f0114298820c45d04a88211424c3f8970a4650418531741044708a368228298831a22e841897194114298fb106368a23d89583f90b1f625c4908d8430b63d8a23781fc49829893174174550931b44188202285f194369260aa418a23982482bc390b10c45d0110423ec1143f8950e420c4987f0c46509086b12a24c490b907e1c87b1b47704a88e24e3152522e126298631f624e1c24a85a85525c3ec658a612e46c6304b92a358ee24a46c4a8670951ec2547709318c7307484b0c62c47702088a0c46b1fc69))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_103 : ClosedState 86 238 (0x4080000000000000000000, 0x80000000000000003f70fd5500100000000000) :=
(br 61
(k 6 11 0x1940d8450a61ce18c2d8451541c8310530de414188391b423e18c398ce3481a49701f12e3684b85622e1bc6706d0d22785b14419c2a8390621a46b)
(k 8 16 0x11b1541545d09705d18c5b02f0821143783f4490823282086f09318c5d06208a1741246519c7f0390970ce328188aa3b845c970de19e24c3385b1dc5101709223e3ec288de1de35c1e84d23e24a25c450490662e8fe0a610c4b8249110dc1bc4983217c770330a210c378248430de1b8410960ee4b8c606e1dc2585f19c6105d049154124288b608a062328189191747f06503107225c551dc2e41fc191bc124124830191dc0ee2a84b0e40ee1c8190963780648324c1245f1846b02f9622e46487f0491dc0923f88307e18c5d0930ca05e16c771441fc1fce10ba18c288c20171263b8830310921061c8ba17c218d63683f44907f11f0ee8d8fd0a619c2e86b1260fe1142e8c63080ba3084946c1f8531fa3681247f12618c4102f0ba12424c6304916c551cc44c1246fa5a24a184770e619c69))

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_104 : ClosedState 86 238 (0x4080000000000000000000, 0x80000000000000003f30fd5500100000000000) :=
(br 78
x87_h4_1_102
x87_h4_1_103)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1_105 : ClosedState 86 238 (0x4080000000000000000000, 0x80000000000000003f30fd5400100000000000) :=
(br 56
(k 8 16 0x708b512e2f41044b88a13c2380a82d08a3584b92516e2e82986b04116c6189323212c9502e9aa444709070e10bc384178470b412c1f8d64e82dc248451fc3e42d89e25c1141f87f12e11c2e8da0b32dc2485c8da30c718c21621fc7c8490e312e0c42b86d18c1986b0a24e90612e16e11c0c8fe1842222e8e11aa25c1693a254254278be3d81142385d1fc2786707f25c4982384b82d1ec8e85f2744a8d20228d615c0888f85d08a26825857184830451c63f82885d0661aa3f82e85f1ec3493a13a1fc2492a17e18a25c5f0228614ac4a8d6498e618219c578b512e1621747f05b0de23216c3da4e0f43082a8691cc4b83f0a20ce24c3087318c950578934ac2c4198970c67f84a8f91261746503b09616c6f0971ec1748327477)
x87_h4_1_104)

set_option maxHeartbeats 8000000 in
private theorem x87_h4_1 : ClosedState 86 238 (0x4080000000000000000000, 0x80000000000000001300000000000000000000) :=
(br 82
(br 83
(k 8 18 0x158710fa1ec408951cc13639c8312a1d43d8139020621a42d87b23c6d0d504e0ec1ac830da0563e8fe08215c3685106b136418418f604e408f207940c6711b0562121f4610921c43481390219616c3d8f20f21cc238de1061f47f0610d22048f2141cc3f82899a2148702887121418c3d87f10a1c4790c219c8907f03d1f4398418da1123a84190210648c1d8f21943382d8791ac18440879214214879091ee3941d90e45839839a1219c0ec449164980ec7f1260fe1c46d09500a1361c4030fe3987707f0931cc7d04d8fa0fe1d8f20fa1943c9160fa2c8638cd1ec41c6283b2041cc3f83f87300c6c90e0f208a1342a85d3644990607d1063c81d8831fc890830470fa378791020fa0d42388f0de0290a07934c6385b0c20fe2140523421)
(br 69
x87_h4_1_0
(br 67
(k 7 22 0x1042c8aa0e41547085609238820c970da238248c60750dc2488321e3342d81d88f0ee3983d8711b47d83c86d364290970e62043882785519c530388e610c408670b6688388970d619c1c4730f24681e4371a214c9b03888d25c25c6742c0d615c4907122e3688a0970ac0e4388971e4218fa0e220e3048d93608a14c7b1a215447c2a8d616c1247c8c612a1ec298710ae398fe11a08a14c3e95e1fc3c91205b12e2344da160721c44b87f1f485)
(br 75
(k 8 18 0x3346508d12a1647308d09517c7703b0aa11a398ce0b2062184668ca3d83084991a0c2328fe0490b24687b04991a1fc3d859194164771bc20c1bce90734343f86b11a11a17c6307e0470c6154329061dc358950de234511a41ec4184999e384868fb08d1f61a43b8b20e620c498d6126288e22123ec12c4187b0dc1ec610611c418c3591a0a218c6f1e448c3486f0f220c6d90b2021ac1ac7103704a3d8fa09320236c730931847d81887309a2544983986b20c710fe06e1f4358f20be3b8338210322d8da25a4246b8329260d28c82d86b0ae288418951e41bc3e86b1cc0f21ac7307615c388be0be1a43c8ce3a8348490f61e436c3c87b1f40ac3e8cb1c44681d8ee05612c5f0750c624c670670422d8798711b485)
(br 66
x87_h4_1_1
x87_h4_1_6)))))
(br 85
(br 70
(k 8 20 0xbe1243a8b604512a144408be0d226475092398254f120624e1c44f22a0f439c5b0e3124124408691cc4c8ce23a1049385103b21c2b8370c71b23387d0b50964c8f209b46c1d4328710d6608248750be2047305d102338338a20be38c3a8d706e3c8c20ee4248d8790ba3044186b0ca19c0ec339023f817c248e61dc5a8408390c2338790491943f9a60fe17c0cc790ea44819cb508e89940c27874a2a34c790c22061541e9150c22d47f29c1dc2c8650e61126090904934c1242fa360be0cc0989917412a438770ea0cc2786b132174670450b238c17c6b0ea3884c8d30ce132388fa0be1d44a8711e49707524e3141d82281b0a63883c9a620c1c41d88318440c308710339b23a47902e5386092e42814c4c8dd2029184c90619425c1851f0621142c8e20ae1fc5d0511065388103b1ba1341c8832148b)
(br 68
(k 7 19 0x3788510210a2542e8813ac288258f20f210a288aa10a3e8848710fe14c3e90e20e31ca712406145c4506a2142083d0ba0dc1c4550991b412c4b8851ae0dc2a93a2461543c8b929c1643685d1f4409160eb2144b85510e1fa29c4c8da1ae30c438f23a812a3c9e212a3680dc9709e2a84909700a0545b1071ce458484f109e4e81b87913a16c6117c0be1d44583d1b40fa539130d24284585f1848f)
(br 69
(k 7 17 0x6d08a1842a83086d2f41348287d22a20a418970351ce5387e87d23e1745507d1940d43e8490ba1ec6d1e446c4790208f14e2682c8b639c4087d1d40721343092147c2287f0b21b41cc3e86d0f24189594e204164751c416c5387106d36417458a064e80e4830921e43cc3c8de10e3043c91b29c1b4538e214e46c5908f14e2d86b8c214e14e3886f2741c4538f90e64090a0731c4298590ca20c99)
(br 66
x87_h4_1_10
x87_h4_1_16))))
(br 83
(br 78
x87_h4_1_17
(br 68
(k 7 18 0x15c7492513223ccd0750b6638618930a620c31a1e0da22a13cc907a144468ce0dd0e20c4408490f64c8eb0490aa0f4670da41c18c7d02309a234831fc3041d91108703b30c6988f16c218338511ec1ec831e412a174c11023841fc7b08d484484808db0b63682a89511a3c8c208a1f43c83d04715444c0982b2060f46d07d1fc41425855053106368791842e85922c0aa16447a3222214c288be0ce17c690fa08c23c4b10d41485)
x87_h4_1_24))
(br 70
(br 69
x87_h4_1_28
(br 66
(k 8 19 0xd208f4741985515c2783489625c11e1551d0d211c1c44d0931644b8ce09a424104238e20f24243491e1544b81549b12e23c348670c22c8b60e2424238610661d43385b12e2984783a9fe26c2583a87109b19c3c83b0aa8e84d855082238690470c22d83c8bd0b24b8be0ce1342b81485306e408349e644c2482185b16416c2085512e3083485b08e25c25cbf09e388ca1d23bc248590d22fc3883309e13632c888c91e41e44b18c104738751260560cc1d8630e612c2d8be09618c498811c423c4709714c086408bd0ae24c651bc1cc318cb18611c6982d1ae0b22045f0530c612c970710f23786d8aa3b88e86788f0a66d8330820e2279062521dc1984f1063f8858330f20ca26ccb07f44c2682489b1c446c3c87112c25c688c117c87)
(br 67
(k 7 15 0x8a85aa4e11b1a42c85d04307a1243e8be1943192e1b618a328691362782c81887d0b23183e8d21961a45d0ca1ac7f0830970ca1fc490be0fe32c4b8ea1ac4d8b618610c3185b0890b2358638b526c8d857897144670b319612c1982f83318c2246587f0b223c5b05906242c9b1e41244486b1962060ac6191b12e3384a86713625c4f0cb18601c1989b1e47107512a0829083489736c3882e8a216c73)
(br 64
(k 8 19 0xd9260ec1f44b0a61ac6704f15e43c7583784d2121a43ba3609e2586b1cc0961242c88f0761346f0f104349c5f0a61ac0d68b88f1261446702f0d214c3587d1cc610878332bc2d4288891840cc2086b09e2f829877112248288ce12a1dc7316c12c768cf0b610c308278d63c83985d0c206f0acb51820b4699090951d61041dc5709224c5b0b51d63041a8491a4254358ce06213c651fc0963c8258fe0d23086704d0d239817d2d1d612a4486716c12a3387923cc7010d270691262487318410c4489316c8312d0279824548483898e398679150d613c790951170fa3acaf1a631c8a8791849b)
(br 71
(k 7 16 0x24c09313620c37a3644c758922641f4418a21a47303989b33c8583989b1d42b8890430de2546b1e41cc3a8fb04d0ea0e43488946c2244c8d642c1ac698731e417c24c751446701784d1263cc4a8e622412a6c8cf1123c81285f0ba1ac198ce2d81d44989b46c0c44983aa4e6081884512a264348e60951ac254378b23c8608690a22242f89319c61)
(br 60
(k 8 19 0x1f21641bd210be1d87701dcfb4a43f8599320fc2c819cdd09e1845112c1961fc3798612c3e83e9d61861bd1110c1dc448eb19615c2243889219e2f86118c33c1d8258e211c2686786117c4490b0990c4278928670a22c8b61d203e2544309e1540fc38a3a03b1fc638711bc1f471828a4a1c49707d1f612e388950cc13c608b517c0ac1f84f09a1c41883492a18e38c4b8950e41984a8be3089904312e24e2544b8be13c6706f0ee3644b8b204612a2f8550991a45b1ac15c1fc4b8c619c18c119110ce0ec890f11a22c8618b317c17c2686f0fe1643082d16c08c2a8970970de5e8cb03b132349111ac7504f12a07612c2545b04f12a3582d8971c51b1cc25211c4c8d91348683e8860623644a8d606210c6106b0860bc308b20771341c85b0861accf0f113219e2652d1a632c16d111d49b)
x87_h4_1_34))))))
(br 68
(br 71
(k 8 19 0x1283107a154248d90be14408a378590be1a42fc288348de358772741866382911611c1e86c8772742885f19c18c2984312620a0f48b08b17c4746b1b4314438510be2d8458c92261441449d09317c6108704b30c3d90b05f0de0ea2c91609a1744e8c21b40e4368550c2358438b63c84ac1b8410963791b0c30c6348348ae1642d8094258de1a45f05b36c44c228510be3082f85119c0be648450d23682d88b1e40461042f8de1e41985108e3a83385b1dc85)
(br 67
(k 8 16 0x720dc3b8d509e0ee0ee20c6d43c0d64b87e85d1b47504c8da2123844f09710611c3d17c1642e85f0d61b41067e90b0d63189213243c4b82e8831c21f4491110a61ec2e84d1d41ec4c8be2a824869075242274c31be42430c6d12b1322743d859154274198770f6318b60150a28583e9c20dc148530952643ec848990ba0da3aa323f417455024a3a424288970a61746319c1321f4491861ec668fe0eb1d425c25c670aa2f82a8eb2bc3f8418630d614c491c42121dcfd2321062a82f8e21be3f82c9860be0cc2485d1f479)
(br 66
x87_h4_1_36
(br 73
(k 8 20 0xbe4846c8491fa0be14c188770770be248510d218c3881dd1f0d21c44d04d23618c38825174124218371e235c288ea4b809a378be1f40f43e8d60d62b8258c30fa2e83e8249ae1446322c0690e2959230864b88b86b22c8d89515410c278898430f43d90905111c1448991608e378ce0f60550e23d89517a5789709712a2784085106a1142a85d22c4a4238630d625c6f1841e24144922a07d3ac3782b0cb0624b8ae25246c4b0c30c21f46b0dd22a15c8b0750690ea17d1b2221c4811b42543484a8b309514c1a84719c2a8458ba18c47c4a8d61161167592109e25c288ea0d625c6111d12e368b60922361a43b86b06a1d4970530d61d63f4358ae3688105f0d23381d4970ce1b45506d12e2d8898c20d617c8291d22c59)
(br 69
x87_h4_1_37
(br 60
(k 8 22 0xfa0973ed2907e12a2884b8b225817c250ae0410a213d071ce19c128fa05211c4a8da1921441682a0de1b43e86a0920cc2f8ba2521dc2c8aa0954449085d2746302387d12c254188c615425c590ec1f43c41d98642c430cd0d51242545f0591545b03e96e42c1fc390da0fa41c4aa32274274368e207741c3687d1546b01282d06a2746307115c278510aa0922e86b04f16c1ac2584f0a2308868be4184e90909d1bc154611ec30c148411090dc0ec2181b8b61ac0c4368ce8c8df11907e19c1b0af3f416c3582308e33c5503307616c2386b1bc07e3184306f1ac2d8b21ec75)
x87_h4_1_44))))))
(br 71
(br 66
x87_h4_1_49
x87_h4_1_55)
(br 66
(br 77
(k 8 21 0x408410923286d03284b20c298730fe34820c690ca2a83483309231824c490832dc268e20831a43b88106944c1dc710410a23bc178810da1b84d05105e0e4388c61144a8ae1021c4750248ca14c2b8630e21a42a87521c12a1c4cf1b22042a8690ea3c8408254690821552505512a204490710f220475164494878790a21a4228770950f2238cd0791d4670499e210c1e42d0a22261445725207147c4a8920e21e4288ca0ee1c4228751b444c228791ec39c878490ea408c20ca324248810f234c424e70e714c3881443ca1e1683c89519a2a8208490f24182a875102238238d22f81c8e9192104248690e21e41cc3b8790d21c48112a0e21e4348490ce898348bd1e611c4a8ae0410a21643c86e30c218750a62542685517c49c4a90e0921942b8810861442f86d1845b02087147c2883108a1644086d02c982184368be3748b)
(br 69
(k 8 14 0xc721c8c85521a1cc04e388510c23e412c278550c225c7904f0aa1844b8921f212c3687315c7d06085745c8e87d11f1e43a42887d0f23083890d20a0e2439023282b8930ce12e3884d0711949d06f12e1241ec228870a28e8328610e61447d0970ca2a8958510923184983e8ce2d44b8870c23888b8810811c49d17c1f48588e8550fa1cc7c8811c41143a93a1021445f16412e318550ca05a27418c6547c18c37a1615c1bc1f84b0a22f8328753dc0f28f8e61141940f8208511cc25c491b483)
(br 67
(k 7 17 0xce154258258c616c12c2d86287918c2a8fd1940d24a8650b62987106506514c1947b07112c2d84a8d91c63188e24e1144d0dd0962044a8fd08a2c814c3d85b3144a86308e2323147111118a2a8be22e0f60f68e86343c12c551dc3343183187f43c208690aa0810ca8e8950fe2d8e60811dc388389190f614c5f1d408e3290b0551dc1542386317c9d06287f44c1d81d85712e124298331c47d)
(br 62
(k 8 21 0x1061943985f0ce1bc4ac8584982f0ca15c5f14442c490cb1d642c1947585724c124531a419420c430ce1bc198731e415c1949306514c7583304905717c4b8863080fc790621842484b82b24c0c47c84914c758330e6388288710830e63ac388934ac4b8760820e63ac710921443dc188198571b40cc238831c46112b1a415c938f22584145309613c20c470ce25c1c47336c12c3284988305610c198c30418a20cc1f8aa12c5f05512e2b8348a608614c6710b0921e46f01f84b0ae2f82f1c444c3c8e60920b43882f1fc9d0710f215c6886585107124c309d60c21a43887942c2c4498178711263084305a18e1fc57049a56398560420cd210690e21e43b0710a21843c89604f1c4308450d21e49d18c03944c51206086348310530aa19c37a161044741989d09d19c611ec0f23281f0760621849d0ae1cc484398923b86d90b0c624c1d84b0d11ec59)
(br 60
(k 8 19 0x821543383d8630ce3280de1585517c1bc4f08e19c828570570c22d8730cf0d242c1c8610ae3192a0821ec2f90d06e0521ed1f03512a2743a8c61ca15c550ff12a2cc4720c0ce1cd1909518c3d84a90d08e2a86f4741da1b9090951bc424248d1154970858c61cc1545b0f62c88e8830de47c8681d8330821bc8f85b12e2f8418970be16c550e607e15c258550e62c8e20711441683f0ae2040e28f90633430c258721be1c44703089d4740c8cd16c4b42b8de24a0fc1c86f0961c42c8aa25c77)
(br 59
(k 8 23 0x10c128ca0ec1e83283e0b43446c8aa12a2d8a206317c258551243ac8380525225c0c81b8921944a81584912e2f8268aa3084a86209217c2a81f1644b48689709712a16c5f1c40c21243888317c968550961645707c8590e21b83884612c2f82f84b0b2248571b40c26685b12e12c168551fc11c2a82b8c20c41c84905f1c42c8ea0220e23282d07112e3ac550c203e2c8ce08612c1bc5303709617c0c8b605b096948921647c90222646c2292b1021a2298590330e218c610c9102378248810b21c42f85b49435c758f64e84184ea560a22051b0450ae3341942d36c1fc4091b1822745b0320921444187115473)
x87_h4_1_63))))))
(br 69
(br 78
(k 8 21 0x821440c4918c63e8990c11321446501242887e094258fa1044c86517c38c1742a8451323582b8930aa12c650498fa1ac5f04b18c6102f8fa1fc328510ba264590208472c4608c90ba1e620c2e8720ba46c4b8a20cb0b6328370964c84c85d1642c425c990721645f11f0821142b82588e1742f8971846d0498ca0ca2f8590831444c85d1bc1841f8cb1324441147d0b235c0d43e9230b235824c6b0b214c888831440c422859126328ea0960a213c2b8fa14c2c83591122e4144c8be4084741840ca323588b8991943647d02a8d61b43e84c88e2f8ce05906e104c30eb1541b44b8fa09318c4b0d50ea09e2a8168fa25c418a20ba3280fc2c8fa3ac328be3881d461075144318670e213411c2e905194444339050ca2f8f61061741f89908e8fa1ac7c91709a0be1f4590ca0a21944b8e2498e61323a42e82308608a0c46c8811f412420851132328898811322c83e8990ca02e10c6d05d1322c88117c87)
x87_h4_1_69)
(br 67
x87_h4_1_74
(br 64
(br 60
(k 8 16 0x1091061cc3b8948770d60fc1344e8830da0f62f8a209517c2184f0ce1ac751290ee20c4a86b1843902d8ff0951ac798724242e8d306b0b2424674641d419c95246194ef0ef12a23a1dc370b112a8c83b89d0ce1ac6111c1dc1b9190ba06e3a8fe05a2bc6b85f0e608612c3b99a0ee20c1586b0f68e9321210e60fe3086b2542e8959231d43684c84709517c3f84f0ee8793617e1042b87f20a06612c3d87f2642382b8d720a0d41582587b11c4c8be07a1344e8990fe358838670f62c82d85f0b21ac5109d1323b8968991aa0d62886d26c6f)
(br 77
(k 7 16 0x9a3941e8570a6878eb2363043c4311cc0c43ac250de0f47f03f92a11424c3f8ea1743e8920511324a812a2483143c758ea0922e86516c2546b91705e05e1241945b2bc3cc8b83d1fc2548b8531cc1fc248ba12a2647782d07f174750fa30895826871106918990ef1322f88b85318e0dc5d1151d46d)
(br 76
(k 7 17 0xba1dc3d8530b20961f43b8de0922f93a07a1da1ecaf10309e4e8b613a0be1f52d20613a3ec3d82f1c43b8e610605a3784e84f05610c238668b22f82c86f12c2741684b07217c7b02f0a620c3b8e6308298c30e62064b47b0620e63b84e85716c670d51f232c888771fc1bc13a2d84908619d211030fa20c3b8e60b21bc398c22261bc3d8fe35867843096184268650ae1bc298670fe16a3587506f0561c45f02f86b2745b05f09e4241a8371746d)
x87_h4_1_81)))
(br 77
x87_h4_1_84
(br 62
x87_h4_1_90
(br 60
x87_h4_1_95
(br 44
x87_h4_1_96
(br 76
x87_h4_1_98
(br 58
x87_h4_1_101
x87_h4_1_105))))))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ hd1 h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x4080000000000000000000 := by
    rw [show (0x4080000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 86) (Nat.shiftLeft 1 79)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true hd1))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000001300000000000000000000 := by
    rw [show (0x80000000000000001300000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 151) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 81)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))
  exact x87_h4_1 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1.result
