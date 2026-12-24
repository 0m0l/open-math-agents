import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H4.R1.H3
-- Credit: @GusEllerm

/-!
Branching certificates for `Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H4.R1.H3` (cells 0, 110, 237 red and 111, 126, 127 blue).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` / `Green14.W_3_16`
certificates by Michael Siebert and @bigdegenenergy.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3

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
private def force3Bare (d r : Nat) : Nat :=
  let a := Nat.shiftRight r d
  let b := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land a b) (Nat.shiftLeft (Nat.land r b) d))
    (Nat.shiftLeft (Nat.land r a) (Nat.mul 2 d))

private theorem force3Bare_eq (M d r : Nat) (hr : r &&& M = r) :
    force3Bare d r &&& M = force3 M d r := by
  have strip (q : Nat) : Nat.land r (Nat.land q M) = Nat.land r q := by
    change r &&& (q &&& M) = r &&& q
    calc
      _ = r &&& (M &&& q) := by rw [Nat.and_comm q M]
      _ = _ := by rw [← Nat.and_assoc, hr]
  unfold force3Bare force3 shR1 shL1
  simp only
  change ((_ ||| _) ||| _) &&& M = (_ ||| _) ||| _
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right]
  simp only [strip]
  congr 2
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases h : M.testBit i <;> simp [h]

private theorem force3Bare_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r)
    (hclip : r &&& tiles g (low N) = r) :
    Fact N c false j (force3Bare d r) := by
  intro x hx h
  apply force3_sound hN hj hn hd hd' hmr fr x hx
  rw [← force3Bare_eq _ _ _ hclip]
  exact bit_and.mpr ⟨h, (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hx)⟩

def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land s.1 M
  let b := Nat.land (gatherAcc (fun d => force3Bare d r0) 118 s.2) M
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
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land s.1 M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3Bare d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3Bare_sound hN hj hn hd1 (by omega) hmr0 fr0
      (by simp [r0, M])) fb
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
private def allClosed (M active : Nat) (s : Nat × Nat) : Bool :=
  Nat.beq (Nat.land (diffuse 9 (Nat.land (Nat.land s.1 s.2) M)) active) active

private theorem allClosed_sound {N g active j : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) {c : Nat → Bool} {s : Nat × Nat}
    (ha : Bit active (560 * j)) (hs : StateOk N g j c s)
    (hc : allClosed (tiles g (low N)) active s = true) : False := by
  obtain ⟨hr, hb, _, _, _, _⟩ := hs
  unfold allClosed at hc
  rw [← Nat.beq_eq.mp hc] at ha
  obtain ⟨x, hx, hxclash⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp ha).1
  have hx560 : x < 560 := by norm_num at hx; omega
  obtain ⟨hxrb, hxM⟩ := bit_and.mp hxclash
  obtain ⟨hxr, hxb⟩ := bit_and.mp hxrb
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx560).mp hxM)
  exact Bool.noConfusion ((hr x hxN hxr).symm.trans (hb x hxN hxb))

private def activeNext (g a : Nat) : Nat := Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 560 g))

private def verifyLast (e g M active : Nat) : Nat → (Nat × Nat) → Bool
  | 0, s => allClosed M active s
  | k + 1, s =>
      if allClosed M active s then true
      else verifyLast e g M active k (step e g M s)

private theorem verifyLast_sound {N g active j : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) {c : Nat → Bool} (hn : ¬ Goal e N c)
    (ha : Bit active (560 * j)) (k : Nat) (s : Nat × Nat) (hs : StateOk N g j c s)
    (hc : verifyLast e g (tiles g (low N)) active k s = true) : False := by
  induction k generalizing s with
  | zero => exact allClosed_sound hN hj ha hs hc
  | succ k ih =>
    by_cases hex : allClosed (tiles g (low N)) active s = true
    · exact allClosed_sound hN hj ha hs hex
    · exact ih _ (step_sound hN hj hn hs) (by simpa only [verifyLast, hex, Bool.false_eq_true, if_false] using hc)

private def verifyLanes (e N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, active, s => allClosed (tiles g (low N)) active s
  | [rounds], g, active, s => verifyLast e g (tiles g (low N)) active rounds s
  | rounds :: next :: rest, g, active, s =>
      let M := tiles g (low N)
      let t := advance e g M rounds s
      if allClosed M active t then true
      else verifyLanes e N (next :: rest) (g + 1) (activeNext g active) (splitLanes g M t)

private theorem verifyLanes_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    (hn : ¬ Goal e N c) (schedule : List Nat) (g active j : Nat) (s : Nat × Nat)
    (hj : j < 2 ^ g) (ha : Bit active (560 * j)) (hs : StateOk N g j c s)
    (hc : verifyLanes e N schedule g active s = true) : False := by
  induction schedule generalizing g active j s with
  | nil => exact allClosed_sound hN hj ha hs hc
  | cons rounds rest ih =>
    cases rest with
    | nil => exact verifyLast_sound hN hj hn ha rounds s hs hc
    | cons next tail =>
      let t := advance e g (tiles g (low N)) rounds s
      have ht := advance_sound hN hj hn rounds s hs
      by_cases hclosed : allClosed (tiles g (low N)) active t = true
      · exact allClosed_sound hN hj ha ht hclosed
      · have ⟨j', hj', hjlt, hsp⟩ := splitLanes_sound hN hj ht ht.2.2.1 ht.2.2.2.1
          ht.2.2.2.2.1 ht.2.2.2.2.2
        refine ih (g + 1) (activeNext g active) j' _ hjlt ?_ hsp ?_
        · unfold activeNext
          rw [tiles_shift_eq]
          exact active_step hj' ha
        · simpa only [verifyLanes, t, hclosed, Bool.false_eq_true, if_false] using hc

private def rejectFast (e N g height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    verifyLanes e N [3, 2, 2, 5] g
      (Nat.land (tiles g 1) (low (Nat.mul 560 z.size)))
      (Nat.land z.red M, Nat.land z.blue M)
  else false

private theorem rejectFast_sound {N : Nat} (hN : N ≤ 279) {g height code : Nat}
    {s : Nat × Nat} (hc : rejectFast e N g height code s = true) :
    ClosedState e N s := by
  intro c hn hr hb
  unfold rejectFast at hc
  dsimp only at hc
  let z := collect (height + 1) code s
  by_cases hsize : Nat.ble z.size (Nat.shiftLeft 1 g) = true
  · simp only [show collect (Nat.add height 1) code s = z from rfl, hsize, if_true] at hc
    obtain ⟨_, j, hj, hjr, hjb⟩ := collect_cover hN (height + 1) code s hr hb
    change j < z.size at hj
    have hzg : z.size ≤ 2 ^ g := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp hsize
    have hjg : j < 2 ^ g := hj.trans_le hzg
    have hM := tiles_bound g (low_lt_512 hN)
    refine verifyLanes_sound hN hn _ g _ j _ hjg ?_ ?_ hc
    · apply bit_and.mpr
      refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 560)).mpr
        (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
      exact Nat.mul_lt_mul_of_pos_left hj (by decide)
    · exact ⟨fact_and_left hjr, fact_and_left hjb, masked_and_M hN, masked_and_M hN,
        land_lt_of_lt hM, land_lt_of_lt hM⟩
  · simp only [show collect (Nat.add height 1) code s = z from rfl, hsize, if_false,
      Bool.false_eq_true] at hc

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
    (hk : rejectFast e 238 g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2




set_option maxHeartbeats 8000000 in
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000001400210004000144000000000000000000001, 0x10c5059040000000000000000000000000) :=
(br 84
(k 0 0 0x0)
(k 5 10 0x1461dc8b92627c458678a31fc5b49aa4e17631c9b0bf0a71a4128850ea0c69389311b11649c3fa864b489))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000001400210004000140000040000000000000001, 0x100001000010c7059040004200000000000000000000) :=
(br 150
(k 3 7 0x15633c8d95f5e4c8911)
(k 5 9 0x11b20e45c44c9988120e49849d072265548d93618a958839132665f4aa92b2a446c9595525e4cd43))

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000001400210004000140000040000000000000001, 0x100000000010c7059040004200000000000000000000) :=
(br 152
(k 1 1 0x143)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000001400210004000140000040000000000000001, 0x10c7059040004200000000000000000000) :=
(br 172
(k 3 4 0x13649ca18c5)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000001400210004000140000000000000000000001, 0x2000010c7079040004200140000000000000000) :=
(br 173
(k 5 9 0x67883ac23141591d46299e29461a224c441cb389b14a34d43)
(k 5 11 0x67a8a0eab091710e2c2b38b0a861612ec62a26564aa931))

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000001400210004000140000000000000000000001, 0x2000010c7059040004200140000000000000000) :=
(br 113
(k 3 3 0xcf0a70cf41c35)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000001400210004000140000000000000000000001, 0x10c7059040004200140000000000000000) :=
(br 153
(k 2 3 0x4b4a18c5)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000000001400210004000140000000000000000000001, 0x10c7059040004200040000000000000000) :=
(br 68
(k 3 6 0x8389b15231427861)
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000001400210004000140000000000000000000001, 0x10c7059040004200000000000000000000) :=
(br 66
closed0_3
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000001400210004000140000000000000000000001, 0x10c5059040004200000000000000000000) :=
(br 121
(k 3 5 0x998f728a0d52b)
closed0_8)

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000001400210004000140000000000000000000001, 0x10c5059040004000000000000000000000) :=
(br 81
(k 5 14 0x629ee9795f22222c6189f21e4cc2665da5a2bcba8718890ea444bf)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000000001400210004000140000000000000000000001, 0x10c5059040000000000000000000000000) :=
(br 86
closed0_0
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000040041000210004000140000000000000000000001, 0x4010c5059040000000000000000000000000) :=
(br 218
(k 2 3 0x2f256485)
(k 5 11 0x214348e913a2041a48917904491e5d44eab251c8384792b504a50839429a850cf721e4dc838ab0a933cd5))

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000050001000210004000140000000000000000000001, 0x404010c5059040000000940000000000000000) :=
(br 121
(k 4 7 0x494599551d242c184bc95726ead84b8c31ce33d47)
(k 5 10 0x42c3dc4948383a47b2742cda156c85ac615219e8393712f2b233c8b93a685470d51060d560c85af2aa92b))

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000050001000210004000140000000000000000000001, 0x404010c5059040000000140000000000000000) :=
(br 71
(k 5 7 0x6d10235456c859e60f707240aaa2944648588c9762a547)
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000050001000210004000140000000000000000000001, 0x404010c5059040000000040000000000000000) :=
(br 68
(k 0 0 0x0)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000050001000210004000140000000000000000000001, 0x404010c5059040000000000000000000000000) :=
(br 66
(k 5 9 0x17553c9b90b10b24e46d791160c711e5291214a5e44588956c6849288b1124accf)
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000020040001000210004000140000000000000000000001, 0x100904404010c5079044000000100000000000000000) :=
(br 190
(k 5 10 0x8b8d31aa30cbc86316b33c48c9b9e60c327467abe0d52ec7b90719e3cd53)
(k 5 10 0x48c8593b05d93b58cba90f1844e82be5d94a9285b4b1a2e20cbc93721eaa8428859aa33cf3))

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000020040001000210004000140000000000000000000001, 0x904404010c5079044000000100000000000000000) :=
(br 172
(k 4 5 0x24a3cc9393707b90f3cc9d)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000020040001000210004000140000000000000000000001, 0x904404010c5059044000000100000000000000000) :=
(br 113
(k 3 4 0xc21349d89d)
closed0_18)

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000040001002210004000140000000000000000000001, 0x200904604010c5079044000000100000000000000000) :=
(br 121
(k 3 5 0x7b90f2aebc89d)
(k 5 11 0xb1afa21e58d312aa4640a56855f2fa564bc90f0e9262494beac6555430354f719e3089d13e43d4f))

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000040001002210004000140000000000000000000001, 0x200904404010c5079044000000100000000000000000) :=
(br 149
(k 0 0 0x0)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x200904404030c5079444000000100000000000000000) :=
(br 66
(k 4 7 0x55cbb3065547985d8a199ebc92b)
(k 5 8 0x4c4738be9253060cf17e34d79204369e60810da798a10cf1562948308127c8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x200904404030c5079044000000100000000000000000) :=
(br 106
(k 4 11 0x28410234c630fe1b45093b19e1c89d87f18579)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x200904404010c5079044000000100000000000000000) :=
(br 133
closed0_21
closed0_23)

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x200904404010c5059044000000100000000000000000) :=
(br 113
(k 5 9 0x13e17627cd509b9aa9d9551551763084d0212fa4e92b)
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x904404010c5059044000000100000000000000000) :=
(br 173
closed0_19
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x104404010c5059044000000100000000000000000) :=
(br 163
(k 5 11 0x2ea674aa9312c603b86d354d321649c98af227434c4ac9d1aa42c9895f3a44bd61)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x104404010c5059040000000100000000000000000) :=
(br 98
(k 3 3 0xc210a4089d)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x100404010c5059040000000100000000000000000) :=
(br 154
(k 5 11 0x24e41d5b21e17626e46c8719e1d29d97551c41c9b9e631433c859471c61b5a111b21e3cc9d)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x100404010c5059040000000000000000000000000) :=
(br 68
(k 5 11 0x7183dc458d24288106904948398e29c458fb2ec6190a5282a4878f31ed35)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000040001000210004000140000000000000000000001, 0x404010c5059040000000000000000000000000) :=
(br 160
closed0_16
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000000041000210004002140000000000000000000001, 0x401004010c5059040000000000000000000000000) :=
(br 153
(k 3 4 0x2aa51c9593b)
(k 5 15 0x52ca08e726e41c23e58cbc8d52569297522239c8793526eac93b0ba95947c9593b26e41d47))

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x200000000000000010000041000210004000140000000000000000000001, 0x401004010c5059042000200800000000000000000) :=
(br 68
(k 1 1 0xcf)
(k 5 13 0x7b3548b88549495892a3e5b48c821442c698ea4cd252b653c879471255544bc7b8852229baf20a54949d))

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x200000000000000010000041000210004000140000000000000000000001, 0x401004010c5059042000000800000000000000000) :=
(br 81
(k 4 11 0x6d8e314e4448786a8db26cb684ea322a444935)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x200000000000000010000041000210004000140000000000000000000001, 0x401004010c5059042000000000000000000000000) :=
(br 71
(k 5 12 0x2165049d8cf1764cc548134449521551f21e11f57cb68d54dc26cfb05dafe35519)
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000002041000210004000140000000000000000000001, 0x100401004010c5059042000000000000000000000000) :=
(br 160
(k 4 8 0x1631d239c959332b645c3554f)
(k 5 10 0xa38e715f2a62b64dd6321e4cc1c62b4e2a866154757421646cad1ee4bc7495b36ab685688f32a21489))

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000010041000210004000140000000000000000000001, 0x100421004010c5059042000000000000000000000000) :=
(br 149
(k 2 2 0x428d5)
(k 5 10 0x495832b64d4749430cf03ab5a6f438d8533aa191f041ccf1c636c63af2548af87499d50cd498534d47))

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000000041000210004000140000000000000000000001, 0x40100521004010c5059042000000000000000000000000) :=
(br 154
(k 5 12 0x28e4cc3a55d2aa2baaf87519e38c0c63a8d51525682ace34dc0d2569191a64e889)
(k 5 13 0xda89b0c650c74a8e43c09b354749235e4ceb026448c9251472b688851db508924a3194323e44555))

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000000041000210004000140000000000000000000001, 0x100521004010c5059042000000000000000000000000) :=
(br 182
(k 4 7 0xfb20e50c3522aa3e2a47495b)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000000000000041000210004000140000000000000000000001, 0x100421004010c5059042000000000000000000000000) :=
(br 160
closed0_37
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000000000000041000210004000140000000000000000000001, 0x100401004010c5059042000000000000000000000000) :=
(br 157
closed0_36
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000000000000041000210004000140000000000000000000001, 0x401004010c5059042000000000000000000000000) :=
(br 172
closed0_35
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000000000000041000210004000140000000000000000000001, 0x401004010c5059040000000000000000000000000) :=
(br 97
closed0_32
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000000000000000041000210004000140000000000000000000001, 0x400004010c5059040000000000000000000000000) :=
(br 152
(k 4 8 0xba9550baa166745d8a91a6ac8ad)
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000000004810001000210004000140000000000000000000001, 0x401404010c50d9040000000000000000000000000) :=
(br 113
(k 4 10 0x45c308932f6604bc9353546d889)
(k 5 8 0xe43a8933546d9ee12e24c4f92b42c1aa548ad26a36c31c17a3642d1f))

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000000004800001000210004000140000000000000000000001, 0x100505424110c50d9040000000000000000000000000) :=
(br 214
(k 5 12 0x294d318a5b5833ae1252945689f1f6af8db4bca3851cb0abe9b92b)
(k 5 12 0x14aaf89f18a5ac6a8574d506a9a62a462b0675c2949289f1f6af8db4bca3814a3a8c557c71a6e0bb57d33))

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x200000000000000004800001000210004000140000000000000000000001, 0x100505424010c50d9040000000000000000000000000) :=
(br 136
(k 0 0 0x0)
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x200000000000000004800001000210004000140000000000000000000001, 0x505424010c50d9040000000000000000000000000) :=
(br 172
(k 5 8 0x7523e528c513e13713757c393541aa4ad7522e97911)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x200000000000000004800001000210004000140000000000000000000001, 0x501424010c50d9040000000000000000000000000) :=
(br 154
(k 4 7 0x2b435471af275c448c50e92662255f)
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x200000000000000004800001000210004000140000000000000000000001, 0x501404010c50d9040000000000000000000000000) :=
(br 145
(k 3 4 0x26e4ac85917)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x200000000000000004800001000210004000140000000000000000000001, 0x401404010c50d9040000000000000000000000000) :=
(br 160
closed0_45
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x200000000000000004800001000210004000140000000000000000000001, 0x401404010c5059040000000000000000000000000) :=
(br 115
(k 4 9 0x18a0f718a7488f57c8b862a6a26e888e3)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x200000000000000004000001000210004000140000100000000000000001, 0x40008401404010c5059040000000000000000000000000) :=
(br 97
(k 5 13 0x6290b2c2226564c19172964ac2b53718a4cc73a4a43c2fc7390f2c22b4f3)
(k 5 10 0x3cc36c738998a51ce79917494314639171e6428428e721e2ecb091e1b62564cc9aa4a24c518ad32a58513))

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x200000000000000014020001000210004000140000000400000000000001, 0x40008405404010c5059044000000100000000000000000) :=
(br 109
(k 3 7 0x20c538e318e47c5f979)
(k 5 12 0x15f3dc878354cc91714e28d9d0fe2948897e10a444c70f312628ecd9170f638cd3))

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x200000000000000014000001000210004000140000000400000000000001, 0x40008605404010c5059044000000100000000000000000) :=
(br 160
(k 5 9 0x8108210b47c9b9469291110b222b5899a5e07ba5e9597923e4dcf3)
(k 4 7 0x25e5d4bd86391723e4bc85a6613351d2b))

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x200000000000000014000001000210004000140000000400000000000001, 0x40008405404010c5059044000000100000000000000000) :=
(br 161
closed0_54
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x200000000000000014000001000210004000140000000400000000000001, 0x40008401404010c5059044000000100000000000000000) :=
(br 154
(k 3 5 0x799834946390f)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x200000000000000014000001000210004000140000000000000000000001, 0x40008401404010c5059044000000100000000000000000) :=
(br 58
closed0_57
(k 5 9 0x7b84dcf721eb085786a8850d33dc6926c36834caf8872045497e38c48c9a90b23e4cca08888d54bc4d))

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x200000000000000014000001000210004000140000000000000000000001, 0x40008401404010c5059040000000100000000000000000) :=
(br 98
(k 5 12 0x889171d41eec1a66114959950478f71d4498db32a28c8fa864d452cb19754bc30c85)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x200000000000000004000001020210004000140000000000000000000001, 0x40108401404010c5079044000000100000000000000000) :=
(br 153
(k 3 5 0x8f93531c618bb)
(k 5 11 0x28218e18e2ec8112634cf72964ac9a85d4bf10a4dc1fcad47c21e45cbb23e17626c7b95a4ad47))

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x200000000000000004000001020210004000140000000000000000000001, 0x40108401404010c5059044000000100000000000000000) :=
(br 113
(k 3 6 0x2b4928d51d48b8d3)
closed0_60)

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x200000000000000004000001020210004000140000000000000000000001, 0x40108401404010c5059040000000100000000000000000) :=
(br 98
(k 3 5 0x8b8ada223a44292b)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x200000000000000004000001000210004000140000000000000000000001, 0x40108401404010c5059040000000100000000000000000) :=
(br 137
closed0_62
(k 3 7 0x26a45ca58c547c4992b))

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x200000000000000004000001000210004000140000000000000000000001, 0x40008401404010c5059040000000100000000000000000) :=
(br 172
closed0_59
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x200000000000000004000001000210004000140000000000000000000001, 0x40008401404010c5059040000000000000000000000000) :=
(br 68
closed0_53
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x200000000000000004000001000210004000140000000000000000000001, 0x8401404010c5059040000000000000000000000000) :=
(br 182
(k 3 6 0x798e926e314ba959)
closed0_65)

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x200000000000000000000501000210004000140000000000000000000001, 0x40400404010c5059040000400000000000000000000) :=
(br 163
(k 4 8 0xbe8e9087a8633c548a118a3a561)
(k 5 12 0x418e911f0764ec5585784bc8f926574750da2c83f86d2045495a43c2b642d7f21e6544dc87a763a4a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x200000000000000000000101000210004000140000000000000000000001, 0x40404404010c5059040000400000000000000000000) :=
(br 146
(k 4 8 0x2c60aa4e9590154ba9632046d86956475)
(k 5 10 0x10f2141697508d97911658cbb21e3a85d90f5842eaa18452b458c748bb10243d7d))

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x200000000000000000000101000210004000140000000000000000000001, 0x40400404010c5059040000400000000000000000000) :=
(br 154
closed0_67
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x200000000000000000000101000210004000140000000000000000000001, 0x40400404010c5059040000000000000000000000000) :=
(br 82
(k 4 9 0xb18bb0bb26627c4790f57446cb1a6a5b41a4e9)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x200000000000000000090401000210004000140000000000000000000001, 0x40401604010c5059040000000100000000000000000) :=
(br 167
(k 4 8 0x6d14a6a8ad0eabc82c92f20e4e911)
(k 5 14 0x2f20b98e31ec29af22748887491f56c51a264dc5e5072321792ea4cc3aa0e2748c8ad26e47d43))

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x200000000000000000090401000210004000140000000000000000000001, 0x40401604010c5059040000000000000000000000000) :=
(br 68
(k 3 6 0x30c690c610454881)
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x200000000000000000090001000210004000140000000000000000000001, 0x40401604010c5059040000000000000000000000000) :=
(br 154
closed0_72
(k 5 12 0x2fa46cc0a266748c8c2a6e30c28634d1356c4651f0e90a1a263a4ceb6a5d48cace36a5f527))

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x200000000000000000010001000210004000144000000000000000000001, 0x40c01604010c5059040000000000000000000000000) :=
(br 154
(k 4 9 0xa90f3266af89d1aa93943085a86a78e9)
(k 5 11 0xcf58c9997517530a718d523e0db36ab18f313a4446a95b2fa47d25))

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x200000000000000000010401000210004000140000000000000000000001, 0x40c01604010c5059040004200100000000000000000) :=
(br 106
(k 4 9 0x8884533a1941662a42114a164612042686d)
(k 5 9 0x15b2663a41e69398118653cac824c5289d2cc3583590288858ca53a47b))

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x200000000000000000010401000210004000140000000000000000000001, 0x40c01604010c5059040004000100000000000000000) :=
(br 81
(k 3 4 0x9d2225b4f3)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x200000000000000000010401000210004000140000000000000000000001, 0x40c01604010c5059040004000000000000000000000) :=
(br 68
(k 4 7 0xc08b1aea2a4ac8751ec66ca3)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x200000000000000000010005000210004000140080000000000000000001, 0x40c05604010c5059040005000000000000100000000) :=
(br 121
(k 5 11 0x3a8119674752faac94b2be4091101cab22048cab62f24dd3b)
(k 5 8 0xac8f72226642f24097d09d3a4839111791435f4c091956d63))

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x200000000000000000010005000210004000140080000000000000000001, 0x40c05604010c5059040005000000000000000000000) :=
(br 32
(k 3 3 0xd2216888a5)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x200000000000000000010005000210004000140080000000000000000001, 0x40c05604010c5059040004000000000000000000000) :=
(br 84
(k 3 4 0xcf1ee08563)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x200000000000000000010005000210004000140000000000000000000001, 0x4000040c05604010c5059040004080000000000000000000) :=
(br 121
(k 5 9 0x812223541d4604d50439ee33c5f0c5aea97ab219e2a43dcce8d56d5630af1525d53b1851ce30c9d)
(k 5 9 0x38c2ad9d03a9272ae42c8d8e36145645f8e90f6214a789d58cbb))

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x200000000000000000010005000210004000140000000000000000000001, 0x40c05604010c5059040004080000000000000000000) :=
(br 190
(k 4 7 0x10b083a5e684a995b2ec5648595b1862bcf3)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x200000000000000000010005000210004000140000000000000000000001, 0x40c05604010c5059040004000000000000000000000) :=
(br 79
closed0_80
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x240c0564c010c5059040004000100000000000000000) :=
(br 113
(k 3 7 0x1636748391326e4ccd5)
(k 5 15 0x49c6a9592266d4b199d23246c465732da13a5f56726e1631e64e9a160c2b24dc6193b3cd33))

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x40c0564c010c5059040004000100000000000000000) :=
(br 173
(k 3 5 0x9b8d096d13ab1919)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x40c05644010c5059040004000100000000000000000) :=
(br 143
(k 3 4 0xaa4644e8e9)
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x40c05644010c5059040004000000000000000000000) :=
(br 68
(k 3 6 0x39c6d8cf3dc8f88b)
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x40c05604010c5059040004000000000000000000000) :=
(br 146
closed0_83
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x40c01604010c5059040004000000000000000000000) :=
(br 154
closed0_77
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x40c01604010c5059040000000000000000000000000) :=
(br 86
closed0_74
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x40401604010c5059040000000000000000000000000) :=
(br 163
closed0_73
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200000000000000000010001000210004000140000000000000000000001, 0x40401404010c5059040000000000000000000000000) :=
(br 149
(k 5 11 0x7b9ad5645295b6648d8e32fa15b444308a52b24e8d5)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200000000000000000000001000210004000140000100000000000000001, 0x4000000140501404010c7059040000600840000000000000000) :=
(br 86
(k 5 12 0x205350c61fc0630e61b42aa6a6d93a25c548ab1190bb19e2ac188814d45492610e1fc20e9a9262acc3)
(k 4 6 0x2bc7d90f1529a8584838a92ed25))

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x200000000000000000000001000210004000140000100000000000000001, 0x4000000140501404010c7059040000400840000000000000000) :=
(br 81
(k 4 7 0x13728e2b43a94305f98639d130e717e30d3b)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x200000000000000000000001000210004000140000100000000000000001, 0x4000000040501404010c7059040000400840000000000000000) :=
(br 172
(k 3 6 0x4ac6183126a9290f)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200000000000000000000001000210004000140000100000000000000001, 0x4000000040501404010c5059040000400840000000000000000) :=
(br 121
(k 5 8 0x2048f84cc8f9b630c678eaac89b91f20e08fa4a678d317e2c24dd3b50d35)
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200000000000000000000001000210004000140000100000000000000001, 0x4000000040501404010c5059040000400040000000000000000) :=
(br 71
(k 4 6 0x2c2574108ad204286684ac8420b09e62b48149475)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x200000000000000000000001000210004000140000100000000000000001, 0x4000000040501404010c5059040000000040000000000000000) :=
(br 82
(k 4 7 0x47c358c71f61e63eca305523c3dd2b)
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x200000000000000000000001000210004000140000100000000000000001, 0x40501404010c5059040000000040000000000000000) :=
(br 202
(k 3 5 0x9a8c32ec958f3)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200000000000000000000001000210004000140000100000000000000001, 0x40501404010c5059040000000000000000000000000) :=
(br 66
(k 5 11 0x19e2bc2ac5283910461ab23a91b06218446c8c8269363142b8618e71040ee22c3197620c8794a1855d)
closed0_99)

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200000000000000000000401000210004000144000000000000000000001, 0x40501404010c5059440001000110000000100000000) :=
(br 44
(k 5 9 0x3cc6919e4988b0718c321618cbf0fb22641c931d418811)
(k 5 12 0x1543192621c31c30c718a747c5d8fb6842be3cd431761cc6184fa3e1dc9d1d2108358bf0ee36c31))

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200000000000000000000401000210004000144000000000000000000001, 0x40501404010c5059440001000100000000100000000) :=
(br 64
(k 3 4 0x9d8a324e0b2115a1)
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200000000000000000000401000210004000144000000000000000000001, 0x40501404010c5059440001000100000000000000000) :=
(br 32
(k 4 6 0x19927c49a86ba8a78fb2864ed6d)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x200000000000000000000401000210004000144000000000000000000001, 0x40501404010c5059040001000100000000000000000) :=
(br 106
(k 0 0 0x0)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x200000000000000000000401000210004000144000000000000000000001, 0x40501404010c5059040000000100000000000000000) :=
(br 84
(k 0 0 0x0)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200000000000000000000401000210004000140040002000000000000001, 0x140501404010c5059040004200100000000000000000) :=
(br 73
(k 2 3 0x20e888f3)
(k 5 10 0x14734e60c615272da30c29e285433363ec8f90e077084188611421c634c6d9062865d90f44c4446b))

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200000000000000000000401000210004000140040002000000000000001, 0x40501404010c5059040004200100000000000000000) :=
(br 172
(k 3 5 0x36c2123e28525)
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200000000000000000000401000210004000140040000000000000000001, 0x40501404010c5059040004200100000000000000000) :=
(br 61
closed0_107
(k 2 2 0x9b907))

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200000000000000000000401000210004000141000000000000000000001, 0x40501404010c5059040004240100000000000000000) :=
(br 146
(k 4 12 0xd4872314ac8f6284208251d2354108a5)
(k 5 9 0x1061b41088b14a74810210af26a84dc83af27985846aa765b51b))

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x200000000000100000000401000210004000140000000000000000000001, 0x41140501404010c5159044005640100000000000000000) :=
(br 174
(k 5 12 0x28e88821eb189f1542288b1a60b25086d3544ec939e620e30c7993b11151d1b)
(k 5 7 0x1e6354838b1a9e1e658d5b08dac63cd4311317335547))

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x200000000000100000000401000210004000140000000000000000000001, 0x41040501404010c5159044005640100000000000000000) :=
(br 172
(k 4 7 0x2be49c5326e284204578651a66a86d)
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x200000000000100000000401000210004000140000000000000000000001, 0x1040501404010c5159044005640100000000000000000) :=
(br 182
(k 0 0 0x0)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x200000000000100000000401000210004000140000000000000000000001, 0x40501404010c5159044005640100000000000000000) :=
(br 176
(k 5 11 0x1071f6109a923628441c9396356c7987994f1769990f11326e354068538f308547)
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x200000000000000000000401000210004000140000000000000000000001, 0x40501404010c5159044005640100000000000000000) :=
(br 188
closed0_113
(k 4 7 0x33a494d525c538458930ad947444308f63a96d))

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x200000000000000000000401000210004000140000000000000000000001, 0x40501404010c5159040005640100000000000000000) :=
(br 98
(k 5 6 0xa127634c4442c93e2c62ec8d90602544c53c9393b58547)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x200000000000000000000401000210004000140000000000000000000001, 0x40501404010c5059040005640100000000000000000) :=
(br 116
(k 3 6 0x24c4f9856a4a18d5)
closed0_115)

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x200000000000000000000401000210004000140000000000000000000001, 0x40501404010c5059040005240100000000000000000) :=
(br 82
(k 5 10 0x1761fc5e4498d33364cc30c798d30c2ba96d2b23547b)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x200000000000000000000401000210004000140000000000000000000001, 0x40501404010c5059040004240100000000000000000) :=
(br 84
closed0_109
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x200000000000000000000401000210004000140000000000000000000001, 0x40501404010c5059040004200100000000000000000) :=
(br 78
closed0_108
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x200000000000000000000401000210004000140000000000000000000001, 0x40501404010c5059040004000100000000000000000) :=
(br 81
(k 5 11 0xb097e43c6a8c509f49c39c87a262365d86a8bb22646cb6a8626e3148590f4ec44c799770e74ed47)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x200000000000000000000401000210004000140000000000000000000001, 0x40501404010c5059040000000100000000000000000) :=
(br 86
closed0_105
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x200000000000000050000001000210004000140000000000000000000001, 0x40040d0540d090e5079040000000100000000000000000) :=
(br 153
(k 4 9 0x429373ccb996718a53c89975)
(k 5 11 0x62cbe8a34949d8d08c510a9b8af9a12ae4ecd51372c62ecaf85f45088119ea19535fc16af2226c194f))

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x200000000000000050000001000210004000140000000000000000000001, 0x40040d0540d010e5079040000000100000000000000000) :=
(br 135
(k 0 0 0x0)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x200000000000000050000001000210004000140000000000000000000001, 0x4004050540d010e5079040000000100000000000000000) :=
(br 163
(k 4 10 0x49cce9aa28cb393b18a55c34c628a713a9b9a9)
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x200000000000000050000001000210004000140000000000000000000001, 0x4004050540d010c5079040000000100000000000000000) :=
(br 125
(k 0 0 0x0)
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x200000000000000050000001000210004000140000000000000000000001, 0x40040505405010c5079040000000100000000000000000) :=
(br 143
(k 4 9 0x928938c550c978bb26653ca38f3)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x200000000000000050000001000210004000140000000000000000000001, 0x40040505405010c5059040000000100000000000000000) :=
(br 113
(k 5 12 0x1769d94f4948991f2664dc55c518be976a1849cd525ea38418bb17e6989d)
closed0_126)

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x200000000000000050000001000210004000140000000000000000000001, 0x40505405010c5059040000000100000000000000000) :=
(br 182
(k 0 0 0x0)
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x200000000000000040020001000210004000140000000000000000000001, 0x140d25405010c5059044000000100000000000000000) :=
(br 181
(k 4 7 0x444ad9912a647cb08c89612a643d13)
(k 5 11 0x3189b1b67b9332fe43c5fc8791f54c494bf87b9332228990f57c4dca9b2a0428e7166bea5e47cf3))

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x200000000000000040020001000210004000140000000000000000000001, 0x140525405010c5059044000000100000000000000000) :=
(br 163
(k 5 11 0x58ccd844d791c66857d1ce93824eb093a5e479a666042ea3547ba26af937)
closed0_129)

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x200000000000000040020001000210004000140000000000000000000001, 0x140505405010c5059044000000100000000000000000) :=
(br 157
(k 5 8 0x498db2d614653c56b4256c35a684d324ea38738fb1aa7186999133a58595)
closed0_130)

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x200000000000000040000001000210004000140000000000000000000001, 0x140705405010c5059044000000100000000000000000) :=
(br 163
(k 5 10 0x2fa898c28f334a9b83548d99e3dc639374ec4dd2f0d521e33c8895f1469391f)
(k 5 9 0x12f2fea795709b97f53c8993b38c48cb6937296ad88b92f32a52d1f09baa652c9d8bb09d53d33))

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x200000000000000040000001000210004000140000000000000000000001, 0x140505405010c5059044000000100000000000000000) :=
(br 161
closed0_131
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x200000000000000040000001000210004000140000000000000000000001, 0x140505405010c5059040000000100000000000000000) :=
(br 98
(k 5 8 0x932c22ac58cbf90f02124c684ca893092b4236d3b18123e4cd6b50c28cdd8830a319e45c8551c75)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x200000000000000040000001000210004000140000000000000000000001, 0x40505405010c5059040000000100000000000000000) :=
(br 172
closed0_128
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x200000000000000040000001000210004000140000000000000000000001, 0x40505404010c5059040000000100000000000000000) :=
(br 140
(k 5 14 0x56c8791f036a4789d146aca4a54cb095b50c13a2ed594cc3148504291b1d44ea8e1436d4ad)
closed0_135)

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x200000000000000100000001000210004000140000000000000000000001, 0x440505404010c5059040000000100000000000000000) :=
(br 153
(k 4 9 0x33cbe89d0d54ac5d8f3232276548c5)
(k 5 11 0xe322e54c798c5157296314da8af8bc919614d287b9e6275594ec2ec79a5e4441462b49d1aa3152b))

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x200000000000000200000001000210004000140000000000000000000001, 0x1440505604010c5059040000000100000000000000000) :=
(br 151
(k 3 3 0x23e42c354bf)
(k 5 10 0x3cc3f862abe13a1d4cf1c6179354bf0d547c2b652cf3222214718c54dca98a99172964dc4e8939373cd3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x200000000000000000000001000212004000140000000000000000000001, 0x3440525e04010c5059040000000100000000000000000) :=
(br 153
(k 3 7 0x50cad95f29639c5791f)
(k 5 14 0x1361b633c85b3257c8c8a73dc8f85d5972fc19e29447b2e21cd329626e45c8f97956d43))

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x200000000000000000000001000212004000140000000000000000000001, 0x3440505e04010c5059040000000100000000000000000) :=
(br 157
(k 3 4 0x24e4dc4e953)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x200000000000000000000001000210004000140000000000000000000001, 0x3440505e04010c7059040000000100000000000000000) :=
(br 93
(k 5 8 0x5ccbe97918a674bd93b15f0c555c699272f62329d8a19994cd9b)
(k 5 10 0x38c8589d0d55f45ac3db3a2beba8a30bf18e47c8ba6e2169d84793b0cf27644451aea2bcc5))

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x200000000000000000000001000210004000140000000000000000000001, 0x3440505e04010c5059040000000100000000000000000) :=
(br 121
closed0_140
closed0_141)

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x200000000000000000000001000210004000140000000000000000000001, 0x3440505604010c5059040000000100000000000000000) :=
(br 151
(k 5 11 0xbd93b26e53ca58bf97605db2e47c8595f266a193727652cf3)
closed0_142)

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x200000000000000000000001000210004000140000000000000000000001, 0x1440505604010c5059040000000100000000000000000) :=
(br 177
closed0_138
closed0_143)

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x200000000000000000000001000210004000140000000000000000000001, 0x1440505404010c5059040000000100000000000000000) :=
(br 149
(k 5 9 0xcb9330c32147514a1862fca302d14a3cd5b0a35f4614d5)
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x200000000000000000000001000210004000140000000000000000000001, 0x440505404010c5059040000000100000000000000000) :=
(br 176
closed0_137
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000001000210004000140000000000000000000001, 0x10c5059040000000000000000000000000) :=
(br 142
closed0_11
(br 162
(br 150
closed0_12
closed0_31)
(br 150
closed0_44
(br 170
(br 152
(k 5 11 0xac8ad0f715a39d1732a214751d21842368b8d30c66186849a8ea3a4a5)
(br 167
closed0_52
closed0_66))
(br 152
closed0_70
(br 160
closed0_92
(br 68
closed0_100
(br 154
closed0_121
(br 174
closed0_136
closed0_146)))))))))

set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x9208a08650010c50490c0020000080000000000000000) :=
(br 170
(k 5 12 0x2ca48c3849193b07494a384a91a62bc46cc31968088da26113405110979572a6445012363b535)
(k 3 6 0x2bc5d90712627c2bce9))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x9200a08650010c50490c0020000080000000000000000) :=
(br 167
(k 4 8 0xed15326a445010aa9352a65f4a2983404e9)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x8200a08650010c50490c0020000080000000000000000) :=
(br 176
(k 5 9 0x978ed0bb9172247095514f15d356b695960c555a11ab51501)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x8200a08450010c50490c0020000080000000000000000) :=
(br 149
(k 3 7 0x15f2aa7498b1c649d65)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x8000a08450010c50490c0020000080000000000000000) :=
(br 173
(k 3 4 0x22244c8d94f)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x8000208450010c50490c0020000080000000000000000) :=
(br 163
(k 4 9 0x4052f44c918a2a0e54c938939351aaa7917)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x8000208450010c5049040020000080000000000000000) :=
(br 103
(k 4 9 0x18308ba2638495a8a5ecab8405732c26395b)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x208450010c5049040020000080000000000000000) :=
(br 179
(k 5 12 0x12332e55cbdaaa49ca38d996d246554bd94732eae88094751449d4d25622244d5b)
closed1_6)

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x208410010c5049040020000080000000000000000) :=
(br 146
(k 4 7 0x56c594191972f657c9aaaa20eb38e9)
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000200011000000210004000040000000000000000000001, 0x8410010c5049040020000080000000000000000) :=
(br 161
(k 5 10 0xa38ed1351b652c928951da6795f13b0b6a4e679af2be41c638ed2fc4955b)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000000200001000010210004000042000000000000000000001, 0x280108410010c5049440020010080000000000000000) :=
(br 52
(k 1 1 0xad)
(k 5 12 0xb29131a618e65818e768cf0fe154910ea5687d8b10f653d350cb18639cc51e62024c43b57d0ca52485))

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000200001000010210004000042000000000000000000001, 0x280108410010c5049440020000080000000000000000) :=
(br 76
(k 4 6 0x738db18e7d8a796744c5952b)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000000200001000010210004000040000000000000000000001, 0x280908410010c5049444022000080000000000000000) :=
(br 178
(k 5 11 0x839272565249a89394b12746c9a99e22e49c7f17327caf850c6892307b49c6598eac93f)
(k 5 11 0x49c738fb31c8d9362925555f14e34c2624bcc723650c56458826d315d4a99852aa30d5d26a6ad01))

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000000200001000010210004000040000000000000000000001, 0x280108410010c5049444022000080000000000000000) :=
(br 163
(k 4 8 0x53ca185cd1315e48caf94b1014bcc7)
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000000200001000010210004000040000000000000000000001, 0x280108410010c5049440022000080000000000000000) :=
(br 98
(k 4 6 0x11d46c46ca993f264508578cf1862c547)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000000200001000010210004000040000000000000000000001, 0x280108410010c5049440020000080000000000000000) :=
(br 85
closed1_11
closed1_14)

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000000200001000010210004000040000000000000000000001, 0x200108410010c5049440020000080000000000000000) :=
(br 171
(k 4 9 0x1312925f4809850c555418ab2a8625e9a947)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000000200001000010210004000040000000000000000000001, 0x200108410010c5049040020000080000000000000000) :=
(br 106
(k 5 8 0x12725e8085599e2bc4d4618932ba33ca115d29e45c768af292a38c89492aa2849f)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000000000200001000010210004000040000000000000000000001, 0x108410010c5049040020000080000000000000000) :=
(br 173
(k 4 6 0xa399e49c5949ab6219e6a907)
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000000220401000000210004000040000000000000000000001, 0x508410110c5049440020000080000000000000000) :=
(br 172
(k 3 4 0x28e44c658e3)
(k 5 10 0xed24e09b52cc3a365cc44cb98fb26249c769c611f3b5550a3b0e3b4939130fe548bd95724e6c535))

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x200000000000000220401000000210004000040000000000000000000001, 0x508410110c5049040020000080000000000000000) :=
(br 106
(k 3 6 0x51d1f2b24ac9a927)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x200000000000000220401000000210004000040000000000000000000001, 0x108410110c5049040020000080000000000000000) :=
(br 162
(k 4 6 0x22646c51c8997f13e4754b)
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x200000000000000200401000800210004000040000000000000000000001, 0x28050c410110c5049440021000080000000000000000) :=
(br 147
(k 3 6 0xb594719e614ac8e3)
(k 5 10 0x33c126a39b1594559591772ce41c25e708611da1c2a391d31cc50bf8709d246c9798e3cc55863ab233d5f))

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x200000000000000200401000800210004000040000000000000000000001, 0x28050c410110c5049040021000080000000000000000) :=
(br 106
(k 4 7 0x53d5f18644c7f0c713270893)
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x200000000000000200401000800210004000040000000000000000000001, 0x28050c410110c5049040020000080000000000000000) :=
(br 84
(k 4 7 0x4f92213e31ce12be49c628ed)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x200000000000000200481000000210004000040000000000000000000001, 0x28050c418110c5049044020000080000000000000000) :=
(br 106
(k 3 7 0x24e384b3a265247492f)
(k 5 9 0x9391720e3ec9f9490cf24ebd87da362264c4748cb2e63b452489a2e23644cb997d53cc7))

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x200000000000000200401000000210004000040000000000000000000001, 0x280d0c418110c5049044020000080000000000000000) :=
(br 178
(k 5 8 0x2aa4ac52caa93f1f6898e926213136cc796b25644d27)
(k 5 9 0x11d2366d96b2b229e8985d89f262be831e41caf2be33d1b29e524ed))

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x200000000000000200401000000210004000040000000000000000000001, 0x28050c418110c5049044020000080000000000000000) :=
(br 163
closed1_25
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x200000000000000200401000000210004000040000000000000000000001, 0x28050c418110c5049040020000080000000000000000) :=
(br 98
(k 5 11 0x2364bc7d94b17d2d63b4ac8db23a6397b38c44c8e8a4af62be4fce12aa4c565033d132923ecc720e46d47)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x200000000000000200401000000210004000040000000000000000000001, 0x28050c410110c5049040020000080000000000000000) :=
(br 143
closed1_24
closed1_28)

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x200000000000000200401000000210004000040000000000000000000001, 0x20050c410110c5049040020000080000000000000000) :=
(br 171
(k 5 10 0x9892b24e57d652fa2e641c98a8e3b43b4c31651265cd1f)
closed1_29)

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x200000000000000200401000000210004000040000000000000000000001, 0x20010c410110c5049040020000080000000000000000) :=
(br 162
(k 5 10 0x59cb291711725e344594d88e32c51327630c53c7d9653848e92b)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x200000000000000200401000000210004000040000000000000000000001, 0x200108410110c5049040020000080000000000000000) :=
(br 154
(k 5 9 0x11311351c959811da0ee49ce48ed15f6c4ab8708af1123b4c747c44ce7)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x200000000000000200401000000210004000040000000000000000000001, 0x108410110c5049040020000080000000000000000) :=
(br 173
closed1_21
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x200000000000000200001400800210004000040000000000000000000001, 0x4108410110c5049040022100080000000000000000) :=
(br 141
(k 4 8 0x1492862fd5f18e61cb9955)
(k 5 12 0x9f18624c22899196638e316229c1c22b43a857abe4744c8ac98632cc71c62c599))

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x200000000000000200001400800210004000040000000000000000000001, 0x4108410110c5049040022000080000000000000000) :=
(br 80
(k 5 8 0x978e913232c31c658cf13e6a8c2897b425b453a361592dab995538c29cb1)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x200000000000000200001400800210004000040000000000000000000001, 0x4108410110c5049040020000080000000000000000) :=
(br 85
(k 5 12 0x132708a51aa44c638cb1e64bc488538c71e64bc31d5d226cc91b)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x200000000000000200081400000210004000040000000000000000000001, 0x4108418111c5049040020000080000000000000000) :=
(br 151
(k 2 3 0x162508c5)
(k 5 10 0x152354a194930a28a39cb1046cc744c7d9571e650ce117d28a31476ac214931c3295f27e54d81))

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x200000000000000200081400000210004000040000000000000000000001, 0x4108418110c5049040020000080000000000000000) :=
(br 128
(k 0 0 0x0)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x200000000000000200001400000210004000040000000000000000000001, 0x204908c18110c5049040020000080000000000000000) :=
(br 167
(k 3 5 0x554a585cd2718e808ed)
(k 5 12 0x5f91d0d391b1c647495a9254c38d25061a02b0a4e306404899611252c250db14fc2fc5951d25638d57))

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x200000000000000200001400000210004000040000000000000000000001, 0x4908c18110c5049040020000080000000000000000) :=
(br 173
(k 4 9 0x49c618f327655c9194512324e2c4719ce1ce3851b)
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x200000000000000200001400000210004000040000000000000000000001, 0x4908418110c5049040020000080000000000000000) :=
(br 151
(k 4 8 0x5f8cb44d012364747692b)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x200000000000000200001400000210004000040000000000000000000001, 0x4108418110c5049040020000080000000000000000) :=
(br 163
closed1_38
closed1_41)

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x200000000000000200001400000210004000040000000000000000000001, 0x4108410110c5049040020000080000000000000000) :=
(br 143
closed1_36
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x2000000000000002000c1000000210004000040000000000000000000001, 0x20410c410110c5049040020000080000000000000000) :=
(br 175
(k 0 0 0x0)
(k 5 11 0x46c44d2f11b1f645c98a9e5cc3125cd4f0fb226b0a3a48c16231d1d30a5b46a8e92464c49f11d2265f557))

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x200000010000000200041000000310004000040000000000000000000001, 0x430492c610110c5049040020000080000000000000000) :=
(br 82
(k 4 11 0x46c9898e32c899431aa2fc4c42f03b0aabe985)
(k 5 10 0x2262647d93113107654c2a85099ebe8979aa1175f4ed2be14b46cc3))

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x200000010000000200041000000310004000040000000000000000000001, 0x430490c610110c5049040020000080000000000000000) :=
(br 157
(k 0 0 0x0)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x200000000000000200041000000310004000040000000000000000000001, 0x430490c610110c5049040020000080000000000000000) :=
(br 208
closed1_46
(k 2 3 0x15467957))

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x200000000000000200041000000310004000040000000000000000000001, 0x420490c610110c5049040020000080000000000000000) :=
(br 172
(k 1 1 0x113)
closed1_47)

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x200000000000000200041000000310004000040000000000000000000001, 0x420490c410110c5049040020000080000000000000000) :=
(br 149
(k 0 0 0x0)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x200000000000000200041000000210004000040000000000000000000001, 0x420490c410110c5049040020000080000000000000000) :=
(br 128
closed1_49
(k 5 11 0x3847d84d8e12364bcc516252c33c8903151b19653caba625848e88ea9230ced))

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x200000000000000200041000000210004000040000000000000000000001, 0x20490c410110c5049040020000080000000000000000) :=
(br 178
(k 5 12 0x838618e11227386797f2be20e3ec678e146c7495950c9593111d55c22e4c57d2e652d13)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x200000000000000200041000000210004000040000000000000000000001, 0x20410c410110c5049040020000080000000000000000) :=
(br 163
closed1_44
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x200000000000000200041000000210004000040000000000000000000001, 0x410c410110c5049040020000080000000000000000) :=
(br 173
(k 5 8 0x9d92308d9af2ba67a8e19e41cbf96723a1f631c71aae7394f)
closed1_52)

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x200000000000000208001000000210004000040000000000000000000001, 0x2450c410110c5069442022000080000000000000000) :=
(br 33
(k 4 10 0xc597d08f8ed2447d8a51fc629611c2262384cf)
(k 5 12 0x1651fc528a91c21da384aa8452b6c589391d5f43b449a3e3144051311f49438561))

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x200000000000000208001000000210004000040000000000000000000001, 0x2450c410110c5049442022000080000000000000000) :=
(br 113
(k 5 8 0x8b91f13123eb292b12f23e4eca1aaa11f45caca4a3144bce1)
closed1_54)

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x200000000000000208001000000210004000040000000000000000000001, 0x2450c410110c5049442020000080000000000000000) :=
(br 85
(k 4 9 0x12b245651c644c29c67a3e31470961)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x200000000000000208001000000210004000040000000000000000000001, 0x2450c410110c5049440020000080000000000000000) :=
(br 97
(k 4 5 0x709d236c7d8be96125632cab)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x200000000000000208001000000210004000040000000000000000000001, 0x2450c410110c5049040020000080000000000000000) :=
(br 106
(k 4 9 0x11324a47c5589f1272fc678938cb30c47ce1)
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000000000000208001000000210004000040000000000000000000001, 0x450c410110c5049040020000080000000000000000) :=
(br 169
(k 4 7 0x2ca51c629131c224ec2901)
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000000000000200001004000210004004040000000000000000000001, 0x28450c410110c5049040020000080000000000000000) :=
(br 80
(k 0 0 0x0)
(k 5 13 0xa71d2b291f1a43c8558c211717e1cc839811c6b285f91f13e38caf09b0e68984c8bf1366196231c2bd61))

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000000000000200001004000210004000040000000000000000000001, 0x28450c418110c5049044030000080000000000000000) :=
(br 113
(k 5 9 0x2aa36c939122a64fcb589390736c4c46598156441d4b2e22625646d9272fd65)
(k 4 7 0x6892709f927245430bf4c4b88fb))

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000000000000200001004000210004000040000000000000000000001, 0x28450c410110c5049044030000080000000000000000) :=
(br 143
(k 5 9 0xa924e23a45c918e31272be52cb8acada99904f8cf31c719271e6a191b)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000000000000200001004000210004000040000000000000000000001, 0x28450c410110c5049044020000080000000000000000) :=
(br 88
(k 5 9 0x22e2a49f9272864c43ec659311272624fc65917594ac9c614a46d1f)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000000000000200001004000210004000040000000000000000000001, 0x28450c410110c5049040020000080000000000000000) :=
(br 98
closed1_60
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000000000000200001004000210004000040000000000000000000001, 0x8450c410110c5049040020000080000000000000000) :=
(br 173
(k 5 12 0x1e648c3cc6a95924e1aa9d8cc91b5dcbb15931448cb1159584678e3)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000000000000204001000800210004000040000000000000000000001, 0x28450c452110c5049040020000080000000000000000) :=
(br 218
(k 5 7 0x22e384af92f2b22d64bc769312b27185f8568bf31cd5)
(k 5 12 0x3b49193109317e4c4659071da2bce32b20ed45c97923126574d51e6296754c3))

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000000000000204001000800210004000040000000000000000000001, 0x28450c450110c5049040020000080000000000000000) :=
(br 141
(k 2 3 0x18a57cc7)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x28c58ce58310c5049440020000080000000000000000) :=
(br 175
(k 4 6 0x3f98341ca989193b1a28d943)
(k 5 14 0x1871c638405f89b14a988c331c71afe3845792305fa46c7a2e0738c7a46c195931d67))

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x28458ce58310c5049440020000080000000000000000) :=
(br 167
(k 3 7 0xb59d22fc568e34c517)
closed1_68)

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x28458ce58310c5049040020000080000000000000000) :=
(br 106
(k 3 7 0x31c708ed29e50c5d8e3)
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x28450ce58310c5049040020000080000000000000000) :=
(br 159
(k 0 0 0x0)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x28450c658310c5049040020000080000000000000000) :=
(br 151
(k 5 9 0xa51263144c8af8e1246ea93b05f94f15e5851723615e4c4e081093b46c9198e35583)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x28450c658110c5049040020000080000000000000000) :=
(br 137
(k 5 12 0x2fe4fc6297d4bc4bc8da0259424c4f8db2b23846981768ba5e46c0a918a498e74bca795960d012ca6397b)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x28450c458110c5049040020000080000000000000000) :=
(br 149
(k 0 0 0x0)
closed1_73)

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x28450c450110c5049040020000080000000000000000) :=
(br 143
closed1_67
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x200000000000000204001000000210004000040000000000000000000001, 0x8450c450110c5049040020000080000000000000000) :=
(br 173
(k 4 9 0x3ed23226638e32365dc9f93b)
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x200000000000000240001100000210004000040000000000000000000001, 0x11c450c458110c5049044020000080000000000000000) :=
(br 145
(k 1 1 0x12f)
(k 5 15 0x18e2fc529431562fe53c9fa02748bb19e38c20238c768a99628b96729e8d85955328646c74a264bc6595b))

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x200000000000000240001100000210004000040000000000000000000001, 0x11c450c450110c5049044020000080000000000000000) :=
(br 143
(k 0 0 0x0)
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0x11c450dc58310c5049044820000080000000000000000) :=
(br 179
(k 2 3 0x4eca3923)
(k 5 10 0xfb19e28ea79433843ec768404c70fb3544f9d22362ac7d8e92c5272461da2c4678cb30c48d5b))

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0x11c450dc58310c5049044020000080000000000000000) :=
(br 95
(k 3 5 0x2868b83f89b46ca9923)
closed1_79)

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0x11c450dc58110c5049044020000080000000000000000) :=
(br 137
(k 4 8 0x28e594c89010498cf14a26d4746cad973)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0x11c450dc50110c5049044020000080000000000000000) :=
(br 143
(k 3 4 0x14757cb9923)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0x11c450d450110c5049044020000080000000000000000) :=
(br 151
(k 3 4 0x14717d2e68991f)
closed1_82)

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0x11c450c450110c5049044020000080000000000000000) :=
(br 152
closed1_78
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0x11c450c450110c5049040020000080000000000000000) :=
(br 98
(k 5 13 0x65a620fb1d226d1b12741c918a3ace4bce10988cf5249d8ab2a66191f04bd7d24c3854744c47d6d)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0x1c450c450110c5049040020000080000000000000000) :=
(br 176
(k 5 10 0x48c9fa8e24e3ecbf93f13e4c4e90c190148cbf1474bc1f65cc9f89f3849796d26256d13)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x200000000000000240001000000210004000040000000000000000000001, 0xc450c450110c5049040020000080000000000000000) :=
(br 172
(k 5 9 0xe319651c97a2618a44ca1874a4e8f80fe6991f0926392f45c79953)
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x200000000000000300001000400210004000040000000000000000000001, 0x4c450c450110c5049040022000080000000000000000) :=
(br 173
(k 3 5 0x17529e3ecac913)
(k 5 11 0x1f60c55f4b58e11f6da8a79313b4ac94922629e4bc5791b24618a2646992f24652c988cb31d47))

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x200000000000000200101000400210004000040000000000000000000001, 0x14e450c458110c5049040022000080000000000000000) :=
(br 98
(k 4 6 0x10a6444c8cb11b132508f3)
(k 5 8 0x2e20cb33a719912c4d087097126230652c33d1b2c431d5f27e28652c838d12fd65))

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x200000000000000200101000400210004000040000000000000000000001, 0x14e450c450110c5049040022000080000000000000000) :=
(br 143
(k 0 0 0x0)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x200000000000000600001000400210004000040000000000000000000001, 0x14e550c450110c5049140022000080000000000000000) :=
(br 68
(k 3 5 0x52c5798e46c31d9d)
(k 5 13 0x988b69c20fb3b2704ad196564a59c63cc4c8989893327051b071a965d4708db5c446cb1))

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x200000000000000600001000400210004000040000000000000000000001, 0x14e550c450110c5049040022000080000000000000000) :=
(br 104
(k 4 8 0xac9872962bc7d91f0cb15a638f3)
closed1_91)

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200000000000000200081000400210004000040000000000000000000001, 0x57e550c458110c5049044022000080000000000000000) :=
(br 182
(k 5 9 0x3a2eaa3660498846c638891d476871a6249cad05e8e31f66390719e46ccb)
(k 4 9 0xfb162a79675f43ed73246ce8ed))

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x57e550c458110c5049044022000080000000000000000) :=
(br 163
closed1_93
(k 4 8 0xa5b125c4988b68bf1f6ba9c6a795f))

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x55e550c458110c5049044022000080000000000000000) :=
(br 173
(k 5 11 0xb88b689896d5c48397752cc38daae614351c9d8fb6044fd8b0e724e41d23)
closed1_94)

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x55e550c450110c5049044022000080000000000000000) :=
(br 143
(k 4 6 0x1432965d4344988e136acc85b4989c249ce3)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x55e550c450110c5049040022000080000000000000000) :=
(br 98
(k 4 5 0xa3a3618e658f30be9323cd71)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x54e550c450110c5049040022000080000000000000000) :=
(br 172
(k 3 5 0x9791f17a638f3)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x14e550c450110c5049040022000080000000000000000) :=
(br 178
closed1_92
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x14e450c450110c5049040022000080000000000000000) :=
(br 164
closed1_90
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x14c450c450110c5049040022000080000000000000000) :=
(br 169
(k 5 13 0x4fc12736ca5acaa494729e4bc899591a564451d750be98a49d67)
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x4c450c450110c5049040022000080000000000000000) :=
(br 176
closed1_88
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x200000000000000200001000400210004000040000000000000000000001, 0x4c450c450110c5049040020000080000000000000000) :=
(br 85
(k 5 11 0x53c3ec9395938c5489f96d23649c798cb2beb28589231524bc528931325645ac65a923cd1f)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x200000000000000600001000000210004000040000000000000000000001, 0x4c450c454110c5049040020000080000000000000000) :=
(br 157
(k 3 7 0x50c8395f1aa4ac9191b)
(k 5 10 0x31c8d9470e31b62aca191b4c447ca488093151c9f98623e49cd508da62a98a191f18649d59))

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x200000000000000200001000000210004000040000000000000000000001, 0x46c450c45c110c5049040020000080000000000000000) :=
(br 106
(k 4 10 0x2fa59c7d8a54044892f0fb46c95943)
(k 5 10 0xa494b2ced688396729e3ec4bc989c62ac6591b60c53ca18e320e2863ec919c120e8d86193158547))

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x200000000000000200001000000210004000040000000000000000000001, 0x44c450c45c110c5049040020000080000000000000000) :=
(br 173
(k 4 7 0xa92864c5472564ec46cd5)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x200000000000000200001000000210004000040000000000000000000001, 0x44c450c454110c5049040020000080000000000000000) :=
(br 143
(k 4 8 0x49d5f0c318e4c46791b5c4a18a9)
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x200000000000000200001000000210004000040000000000000000000001, 0x4c450c454110c5049040020000080000000000000000) :=
(br 178
closed1_104
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000200001000000210004000040000000000000000000001, 0x8410010c5049040020000080000000000000000) :=
(br 160
closed1_9
(br 136
closed1_18
(br 166
closed1_33
(br 154
closed1_43
(br 162
closed1_53
(br 171
closed1_59
(br 146
closed1_65
(br 170
closed1_76
(br 174
closed1_87
(br 142
closed1_103
closed1_108))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000020040001210004008000050000000000000000001, 0x400000000c5049240041400000000000000000000) :=
(br 147
(k 3 7 0x28eb294d2923b492911)
(k 5 12 0x24a3890b11151d65292614494ad0db1464446b8ed0a324cbf1252cc2ca88847102538e1))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000000040001210004008000050000000000000000001, 0xe00000000c5049a40041400000000000000000000) :=
(br 79
(k 4 9 0x28242c9292f1c23dc6d8618d51c2478fb)
(k 5 7 0x4945f8928d558c15630c43a4a2465048884949cad12522238483))

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000000040001210004008000050000000000000000001, 0x600000000c5049a40041400000000000000000000) :=
(br 163
(k 1 1 0x165)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000000040001210004008000050000000000000000001, 0x600000000c5049240041400000000000000000000) :=
(br 107
(k 4 10 0x23e388bf282282938e126e4f47d907)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000000040001210004008000050000000000000000001, 0x400000000c5049240041400000000000000000000) :=
(br 161
closed2_0
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000000040001210004008000050000000000000000001, 0x400000000c5049240041000000000000000000000) :=
(br 82
(k 3 3 0x1711c228238547)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000040001210004008000050000000000000000001, 0xc5049240041000000000000000000000) :=
(br 162
(k 4 10 0x2164cc3f186928fb2823849e965)
closed2_5)

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000000000001210004008000050100000000000000001, 0x400000c5049a40045400010000100000000000) :=
(br 65
(k 4 9 0x18a2341689f2e42e48724a3b40b471)
(k 5 9 0x146314d68ed29a35428c186385413546288b91351415eb8a4a3b49f))

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000000000001210004008000050100000000000000001, 0x400000c5049a40045400010000000000000000) :=
(br 44
(k 3 4 0x15651c46861)
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000000000000000000001210004008000050100000000000000001, 0x400000c5049240045400010000000000000000) :=
(br 107
(k 4 10 0x3026d92328a23c7d91708f49c8990b)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000000000001210004008000050100000000000000001, 0x400000c5049240041400010000000000000000) :=
(br 86
(k 0 0 0x0)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000000000001210004008000050100000000000000001, 0x400000c5049240041400000000000000000000) :=
(br 64
(k 1 1 0x127)
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000000000001210004008000050100000000000000001, 0x400000c5049240041000000000000000000000) :=
(br 82
(k 0 0 0x0)
closed2_11)

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x20000000000000000000000000121000400c000050000000000000000001, 0x400000c5049240041000100000000000000000) :=
(br 79
(k 4 8 0x7b15628c8291332228a70911)
(k 5 11 0x5c8ab14e1e45f85f00e26d8f72e4518bf584709ae0a75843888f12620c2c8d71aa44547))

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000000000001210004808000050000000000000000001, 0x4400400000c5049244041000100000000000000000) :=
(br 161
(k 4 8 0x928929463545f8929062b459893)
(k 5 13 0x24e42c1b6a0889991494499174f40b348d0517e44c7b8a32823ec9ea6e1862bd4708588d49533))

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000000000001210004808000050000000000000000001, 0x400400000c5049244041000100000000000000000) :=
(br 166
(k 5 10 0x3ec598a311a384479131b62bc1662b485a82624a485691e49527)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000000000001210004808000050000000000000000001, 0x400000c5049244041000100000000000000000) :=
(br 162
(k 3 6 0x24a5c8b322638448ca7)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000000000001210004008000050020000000000000001, 0x480000c5049a44041000180000000000000000) :=
(br 112
(k 3 5 0xdb0f228c3a8a7)
(k 5 10 0x23e5149285053b23e24c3f9331f6514910f71b658ca09471460e72343b87b8db1fc495112455f))

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000000000001210004008000050020000000000000001, 0x400000c5049a44041000180000000000000000) :=
(br 147
(k 4 7 0x9e8e25847094d0ae9723a88893d32220525)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000000000001210004008000050020000000000000001, 0x400000c5049a44041000100000000000000000) :=
(br 67
(k 4 6 0x14749c918494b9234518e1)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x2000000000000000000000000012100040080000d0000000000000000001, 0x400000c5049a44041000120000000000000000) :=
(br 143
(k 5 8 0xb2a8e1d420a355a72162b54913726650cc088124e928a3)
(k 5 9 0x302594a09450650b636cbf14e2b40af49451a6633c719f61c22e4838bf1aa2b48f))

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0xa00400000c5049a44045080120000000000000000) :=
(br 177
(k 5 10 0x618471c61ec498bf0cf24a3dc5f9662fe7d95f09ba926251f)
(k 4 9 0x42c8f8ed2ba8d93314d28a9791105f8e342d25))

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0xa00400000c5049a44041080120000000000000000) :=
(br 86
(k 5 9 0x929411aa2ac1646a9251c4524a0a4630210e245630e2408ed10b2be3ed11)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0x200400000c5049a44041080120000000000000000) :=
(br 163
(k 4 5 0x9b91e29e7d8539c227a3851f)
closed2_22)

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0x400000c5049a44041080120000000000000000) :=
(br 161
(k 5 9 0x1891aa5c476844499aca3554729a2b44444088895a36d250979255c545)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0x400000c5049a44041000120000000000000000) :=
(br 79
closed2_20
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0x400000c5049a44041000100000000000000000) :=
(br 65
closed2_19
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0x400000c5049244041000100000000000000000) :=
(br 107
closed2_16
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0x400000c5049240041000100000000000000000) :=
(br 98
closed2_13
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200000000000000000000000001210004008000050000000000000000001, 0x400000c5049240041000000000000000000000) :=
(br 68
closed2_12
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040100000000000000001, 0x800000000c5049240041110020000000000000000) :=
(br 145
(k 4 11 0x2425d8d741c8d8fb084b8a8a0c292859)
(k 5 11 0x266a294927a5842992509e9212b2b08908e214a92abe3ec12736c532922429b8fb27c42cd7))

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040100000000000000001, 0x800000000c5049240041110000000000000000000) :=
(br 65
(k 3 5 0x4d8b88e124291959)
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040100000000000000001, 0xc5049240041110000000000000000000) :=
(br 163
(k 3 4 0x711aa226a293d)
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200000000000000000000000001210004008000440100000000000000001, 0x40000c5049244041110000000000000000000) :=
(br 106
(k 5 8 0x491023843088591312f50c8b88f5143ec8f97909b14715c858e10794cd9d14753d2d)
(k 4 8 0x18527a1489118646c688124a328a46d9d))

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200000000000000000000000001210004008000440100000000000000001, 0xc5049244041110000000000000000000) :=
(br 146
(k 5 12 0xe21fc26618cbb1223ec5c84794ea18478fb14e4852715f10e4d83889111e858559272164f4d1)
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200000000000000000000040001210004008000040100000000000000001, 0x40000000400000000c5449244041510010000000000000000) :=
(br 106
(k 5 10 0xa30a218c3dc7093e4bc5f89195621c1c28f89b2f23ec3ed2360c564978bf15621d4f)
(k 4 8 0x5342fe5daca58c26d2349456947))

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200000000000000000000040001210004008000040100000000000000001, 0x40000000400000000c5449244041510000000000000000000) :=
(br 64
(k 4 10 0xa688389f28e20c4d8e10211c22fdad354538ad)
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200000000000000000000040001210004008000040100000000000000001, 0x400000000c5449244041510000000000000000000) :=
(br 194
(k 1 1 0x9b)
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200000000000000000000040001210004008000040100000000000000001, 0x400000000c5049244041510000000000000000000) :=
(br 118
(k 4 8 0x10b29e26c9b9433549092f)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200000000000000000000040001210004008000040100000000000000001, 0xc5049244041510000000000000000000) :=
(br 162
(k 5 10 0x3552520e5b4bd8a721650c70850c9e8cf1c25d8a71563b52f)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200000000000000000000004001210004008000040100000000000000001, 0x420000c5049244045510000000000000000000) :=
(br 72
(k 4 7 0x2ac6181f87735421c518aa2fc268a7)
(k 5 11 0x33cac96b0390e2354408c308da3e2fd0b06526c538fb2ec0aa095210af1023883fa16102534858714dc9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200000000000000000000004001210004008000040100000000000000001, 0x420000c5049244041510000000000000000000) :=
(br 86
(k 0 0 0x0)
closed2_40)

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200000000000000000000004001210004008000040100000000000000001, 0x400000c5049244041510000000000000000000) :=
(br 145
(k 4 8 0xb1922ca88d1fcb285949115a58ca28bb42c5949b)
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200000000000000000000000001210004408000040100000000000000001, 0x8c40000c5049244045510000000000000000000) :=
(br 153
(k 4 6 0x1b6a29763b441cbf88313e558f7)
(k 5 10 0x558a31f611f3ec709071da2ac5f844d4723e2fc7694d505270918cf1ee5d8ab2263ed3b))

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200000000000000000000000001210004408000040100000000000000001, 0xc40000c5049244045510000000000000000000) :=
(br 155
(k 4 7 0x23e35c408ed0ab0d72825187b27cb8947)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200000000000000000000000001210004008000040100000000000000001, 0xc40000c5049644045510000000040000000000) :=
(br 162
(k 5 9 0x919332fe534898db14d48436ca69ae2ca3b44ec55a9a1c51b)
(k 4 7 0x13d1071862ac76a9a1c40d65d91b17e29c69))

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200000000000000000000000001210004008000040100000000000000001, 0xc40000c5049644045510000000000000000000) :=
(br 42
(k 0 0 0x0)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200000000000000000000000001210004008000040100000000000000001, 0xc40000c5049244045510000000000000000000) :=
(br 106
closed2_44
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200000000000000000000000001210004008000040100000000000000001, 0x440000c5049244045510000000000000000000) :=
(br 151
(k 5 11 0xbb1b6534538ab0ed15409141cb19132825d84893e5c4504a2a8e3b4d5)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200000000000000000000000001210004008000040100000000000000001, 0x440000c5049244041510000000000000000000) :=
(br 86
(k 3 4 0xed0bf204b0871)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200000000000000000000000001210004008000040100000000000000001, 0x400000c5049244041510000000000000000000) :=
(br 146
closed2_42
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200000000000000000000000001210004008000040100000000000000001, 0xc5049244041510000000000000000000) :=
(br 150
closed2_39
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200000000000000000000000001210004008000040100000000000000001, 0xc5049244041110000000000000000000) :=
(br 82
closed2_34
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040000000000000000001, 0x800000000c50492c0141490100000000000000000) :=
(br 73
(k 4 7 0x1c24c45087110535c41911)
(k 5 10 0x26c42c6d8ab2926a87124a12e384538a315e1493545094322e41c8d35c28426c578f241911))

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040000000000000000001, 0x800000000c50492c0041490100000000000000000) :=
(br 92
(k 4 9 0x479051ec4d8a30ae20c4993b)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040000000000000000001, 0x800000000c5049240041490100000000000000000) :=
(br 103
(k 0 0 0x0)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040000000000000000001, 0x800000000c5049240041090100000000000000000) :=
(br 82
(k 4 8 0x3892520a29c791c20e283911)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040000000000000000001, 0xc5049240041090100000000000000000) :=
(br 163
(k 4 9 0x5849b95712746c1c4b09214bca193112f4f428511)
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x20000000000000000000000000121000400c000040000000000000000001, 0xc5049240041010100000000000000000) :=
(br 79
(k 3 4 0x235111111c4b9)
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200000000000000000000004001210004008000140000000000000000001, 0x40000000000100c5049244041810100000000000000000) :=
(br 72
(k 4 8 0x48cc88cf1ee1ae49c38a0e23cb18ad)
(k 5 9 0x1852b232428c568cf15656461abe0872b4479232b28584788d16656543))

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200000000000000000000000001210004008000140000000000000000001, 0x40000000000100c5049244041810100000000000000000) :=
(br 146
closed2_59
(k 5 9 0x40830c4729eab89b1220245a95253724e8d84884c46728c4988f4bc35c5d85d91e60d45))

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200000000000000000000000001210004008000140000000000000000001, 0x40000000000100c5049244041010100000000000000000) :=
(br 83
(k 4 7 0x8d19e1d436c8f0fe41d25)
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200000000000000000000000001210004008000140000000000000000001, 0x40000000000000c5049244041010100000000000000000) :=
(br 136
(k 4 6 0x1924cc618738c3244538cf)
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200000000000000000000000001210004008000140000000000000000001, 0xc5049244041010100000000000000000) :=
(br 182
(k 2 3 0x1721a871)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200000000000000000040040001210004008000040000000000000000001, 0xc5059244041110100000000000000000) :=
(br 161
(k 4 6 0x6aae24c46c44097117232521)
(k 5 11 0x8f4948383588391e35d5f2da08f2ecb69371da58ca393d1929789791728e091494d51025050b))

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200000000000000000000040001210004008000440000000000000000001, 0x600000000c5059244041130100000000000000000) :=
(br 147
(k 4 9 0x27c3183d0f629c218518b328e3448112f21c51c8f)
(k 5 9 0x23e4dd2522223ea392f11124a4f857d472ba2fc8b8871b63548f))

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200000000000000000000040001210004008000440000000000000000001, 0x400000000c5059244041130100000000000000000) :=
(br 161
(k 5 10 0xbf0630e24f83a88f49c4ec939472824f52f23e53c17e6d97121c2e41c54f1ce3455f)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200000000000000000000040001210004008000440000000000000000001, 0x400000000c5059244041110100000000000000000) :=
(br 77
(k 5 10 0x43892abe03890221cbb2fc51c649412e22ccb386b2469788f)
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200000000000000000020040001210004008000040000000000000000001, 0x8400000000c5059244061d10100000000000000000) :=
(br 106
(k 4 9 0x9f25e24e484ad28213eb88db17e13e4393b)
(k 5 9 0xfc8f85f17e5188f222172091194531f62fc9f15f17e2fe57c9e8a63ec228d10b1abe5fc3889f39d65))

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200000000000000000020040001210004008000040000000000000000001, 0x400000000c5059244061d10100000000000000000) :=
(br 167
(k 5 7 0x6a9251ae1793544949995aa687b8ed26651c27d1f57c5953b)
closed2_68)

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x200000000000000000020040001210004008000040000000000000000001, 0x400000000c5059244061510100000000000000000) :=
(br 83
(k 3 4 0xea324a7965)
closed2_69)

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x200000000000000000020040001210004008000040000000000000000001, 0x400000000c5059244041510100000000000000000) :=
(br 89
(k 0 0 0x0)
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x200000000000000080000040001210004008000040000000000000000001, 0x608000000c5059244041510100000000000000000) :=
(br 169
(k 3 6 0x23e39c93a4a24e97911)
(k 5 10 0x11f24632933276928d522211f5b41aa83aca4f4344a49a10f692a4e06b11e839490d51561ed250d535c9b))

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x200000000000000080000040001210004008000040000000000000000001, 0x600000000c5059244041510100000000000000000) :=
(br 155
(k 4 8 0x17b2f253c2e253cc915630c6a8a692727d25)
closed2_72)

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x200000000000000000000040001210004008000060000000000000000001, 0x800600800020c5059244841510100000000000000000) :=
(br 71
(k 5 10 0x2ec88a4a41c919211211ee48c3a8a30c66a89994736c30c5c8bb21c35493)
(k 4 6 0x7b88713720e1aa8b86aada1111d4558d549caf))

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x200000000000000000000040001210004008000060000000000000000001, 0x800600800000c5059244841510100000000000000000) :=
(br 133
(k 2 2 0x91937)
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x200000000000000000000040001210004008000060000000000000000001, 0x800600800000c5059244041510100000000000000000) :=
(br 95
(k 4 8 0x12741c8894f11e19c9b8a3)
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x200000000000000000000040001210004008000060000000000000000001, 0x800600000000c5059244041510100000000000000000) :=
(br 151
(k 4 7 0x8f26649c858b310b27a2ac6d8c90ab4cd25)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200000000000000000000040003210004008000040000000000000000001, 0x4800602000000c5059244041530100000000000000000) :=
(br 106
(k 5 9 0xd715aa48b31872462ac5f93b1669294701b17e3dd37)
(k 5 11 0xae36d271ee48c1d4a6a5e08a1d46ba6e0c35649e8db24e2fc7b92f5245c80d8f71ae48c87))

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200000000000000000000040003210004008000040000000000000000001, 0x800602000000c5059244041530100000000000000000) :=
(br 178
(k 3 6 0x19449d253063549d94d)
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200000000000000000000040003210004008000040000000000000000001, 0x800600000000c5059244041530100000000000000000) :=
(br 153
(k 4 8 0x26e51c6b89f2ca2ac6792f)
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x200000000000000000000040001210004008000040000000000000000001, 0x800600000020c5059644041530100000000000000000) :=
(br 178
(k 5 10 0x222a78a32b654ca38b18d14ec69d4111710e33c6b94723c10630c7dace60d4d)
(k 4 10 0x28c30c558cf1b62624088e29aa789893e1b63a911))

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x200000000000000000000040001210004008000040000000000000000001, 0x800600000020c5059244041530100000000000000000) :=
(br 106
(k 5 10 0x4bc598db0bb2fc2fc409111a24bc59ac61022cc2fc2522216c6b8154911a220459af6518490d10c62fc87)
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x200000000000000000000040001210004008000040000000000000000001, 0x800600000000c5059244041530100000000000000000) :=
(br 133
closed2_80
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x200000000000000000000040001210004008000040000000000000000001, 0x800600000000c5059244041510100000000000000000) :=
(br 77
closed2_77
closed2_83)

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x200000000000000000000040001210004008000040000000000000000001, 0x600000000c5059244041510100000000000000000) :=
(br 175
closed2_73
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x200000000000000000000040001210004008000040000000000000000001, 0x400000000c5059244041510100000000000000000) :=
(br 161
closed2_71
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x200000000000000000020000001210004008000440000000000000000001, 0x401400000c5059244041190100000000000000000) :=
(br 158
(k 4 6 0x17651c908c4a0e2ca5188f)
(k 5 10 0xb912223647ca392f0791021d4bc8b922251d215742ca21c625715cc7d93706d97e3ec4789b57d25))

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x200000000000000000020000001210004008000440000000000000000001, 0x400400000c5059244041190100000000000000000) :=
(br 152
(k 4 5 0x17324a3ec5cca08bf36c4f533)
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x200000000000000000020000001210004008000440000000000000000001, 0x400000c5059244041190100000000000000000) :=
(br 162
(k 4 6 0x13d57c7387b9074dc478fb)
closed2_88)

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x200000000000000000000000001210004008000440000000000000000001, 0x800200400020c5059244041190100000000000000000) :=
(br 147
(k 5 11 0xae94f2462fead91f1da4f44942ce53c8f9763254126245c49438a76b289893d23635547)
(k 4 7 0x107324a38a31330d636c838d54bc36c8f))

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x200000000000000000000000001210004008000440000000000000000001, 0x200400020c5059244041190100000000000000000) :=
(br 175
(k 5 13 0x5045743f92747c9d892ab624a998ed27a0d5504929232362821c53b5944949e88f5143ec4888f19288947)
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x200000000000000000000000001210004008000440000000000000000001, 0x200400000c5059244041190100000000000000000) :=
(br 133
(k 5 11 0x9894722e3dc9789794e14757d370bf3545989293d47c57c8f)
closed2_91)

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x200000000000000000000000001210004008000440000000000000000001, 0x400000c5059244041190100000000000000000) :=
(br 161
closed2_89
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x200000000000000000000000001210004008000440000000000000000001, 0x400000c5049244041190100000000000000000) :=
(br 112
(k 3 4 0x1453543a941)
closed2_93)

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x200000000000000000000000001210004008000440000000000000000001, 0x400000c5049244041110100000000000000000) :=
(br 79
(k 5 12 0xd517228a3540d11e2441aa4089310e324478b90a4578fb16520a20e929451c2538c3)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x200000000000000000040004001210004008000040000000000000000001, 0x400000c5049244041510100000000000000000) :=
(br 175
(k 4 7 0x30c738db1aa5d9570d52162ac4f8b916156d49)
(k 5 12 0x2ae4bc6789118639c4f81ee979366a91b14327a46ca492353c1aa675331929b907))

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x200000000000000000040000001210004008000040000000000000000001, 0x800200440020c5049244041510100100000000000000) :=
(br 151
(k 4 9 0x29a5ec29c598ab29a9b9072264cc45d3d)
(k 5 10 0x9191326e48428e2ed6d1928d905083a666248d8e10b34dc9d9213541c2999212764c54d))

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x200000000000000000040000001210004008000040000000000000000001, 0x800200440020c5049244041510100000000000000000) :=
(br 56
(k 5 10 0x17e0f74dc9786935448c9091b0d61e49e93110727a2ad2f05d8b3354839315ec9b)
closed2_97)

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x200000000000000000040000001210004008000040000000000000000001, 0x800200440000c5049244041510100000000000000000) :=
(br 133
(k 4 9 0x25e8d8478d529235c4f94d2669b93d)
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x200000000000000000040000001210004008000040000000000000000001, 0x200440000c5049244041510100000000000000000) :=
(br 175
(k 4 10 0x3ec41c7b94729a9b88da7648c9989ba7a27a41d2f)
closed2_99)

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x200000000000000000040000001210004008000040000000000000000001, 0x440000c5049244041510100000000000000000) :=
(br 161
(k 5 12 0x4853d2763ec9991b26244c2e5370fb5345647694e1ce24cb3)
closed2_100)

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x200000000000000000040000001210004008000040000000000000000001, 0x400000c5049244041510100000000000000000) :=
(br 146
closed2_96
closed2_101)

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x200000000000000000000000001210014008000040000000000000000001, 0x440400000c5049244041510100000000000000000) :=
(br 151
(k 4 5 0xb305da925054d0b317644d05)
(k 5 12 0xa4851cb0a4e48d410909aa99882a7605191f1663dd4915d484559aa27c83a6e121146a68b320e29d43))

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x200000000000000000000000001210014008000040000000000000000001, 0x400400000c5049244041510100000000000000000) :=
(br 158
(k 3 3 0xb1a0e09620505)
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x200000000000000400020000001210004008000040000000000000000001, 0x4400400000c5059244041510100000000000000000) :=
(br 175
(k 4 9 0x648d12369291f1da4448b88f9992c235533)
(k 5 11 0x888610e22448f9710ea32449c999aa24e45c6a92523629e9991f5cc44c5d96729e4f4fb))

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x200000000000000400020000001210004008000040000000000000000001, 0x400400000c5059244041510100000000000000000) :=
(br 166
(k 4 10 0x4c4a093b27a5ec36d331ce49c7d89f)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x200000000000000400000000001210004008000060000000000000000001, 0x800600400020c5059244041510100000000000000000) :=
(br 153
(k 4 7 0x51c6a8d711e1aa36cb388f28e4457b)
(k 5 10 0xa78bf5049e90549c49c5fa624942ac6a95e098aba938bf20a4951b))

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x200000000000000400000000001210004008000040000000000000000001, 0x800602400020c5059644041530900000000000000000) :=
(br 81
(k 4 9 0xe247c9110e2e430a5c93e28e5784097e13e2fcd7)
(k 5 7 0xa094d1ae34436c328bf24a88905161222494988b0a7a4147b))

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x200000000000000400000000001210004008000040000000000000000001, 0x800600400020c5059644041530900000000000000000) :=
(br 153
(k 5 11 0x12528cb094d222564a384459b17f6157b13d55c8b905)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x200000000000000400000000001210004008000040000000000000000001, 0x800600400020c5059644041530100000000000000000) :=
(br 71
(k 4 9 0x44c828a30388af1e4358a30c66183a8d720a4f887)
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200000000000000400000000001210004008000040000000000000000001, 0x800600400020c5059244041530100000000000000000) :=
(br 106
(k 4 7 0x15e478a38ee1a2928ab17e24a3ed3b)
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200000000000000400000000001210004008000040000000000000000001, 0x800600400020c5059244041510100000000000000000) :=
(br 77
closed2_107
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200000000000000400000000001210004008000040000000000000000001, 0x800600400000c5059244041510100000000000000000) :=
(br 133
(k 5 9 0x3aa6241458c93a4a35435d331254ec34488a7a11f2ec488d113e2ad4d)
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200000000000000400000000001210004008000040000000000000000001, 0x600400000c5059244041510100000000000000000) :=
(br 175
(k 5 13 0xd52f6584aba824f4c491149c9292311112522253c9e8fe24a444a394122e4d90b4cc2ce56ca08d549d3b)
closed2_113)

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200000000000000400000000001210004008000040000000000000000001, 0x400400000c5059244041510100000000000000000) :=
(br 161
closed2_106
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200000000000000000004004001210004008000040000000000000000001, 0x4000400400000c5459a44041510100000000000000000) :=
(br 167
(k 3 4 0x2b4488cf1112865f563)
(k 5 9 0x91102618e70813446d8b595d24e2fc3dc4097658c58cdb5242ec488c315e28d11))

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200000000000000000004004001210004008000040000000000000000001, 0x4000400400000c5459244041510100000000000000000) :=
(br 107
(k 1 1 0x91)
closed2_116)

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x200000000000000000004000001210004008000040000000000000000001, 0x4000400400000c5459244041510100000000000000000) :=
(br 146
closed2_117
(k 4 7 0x6790251c738c309104d8912b4ab28e39d2f))

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200000000000004000000000001210004008000040000000000000000001, 0x4000440400000c5459244041510100000000000000000) :=
(br 166
(k 3 4 0x8591f3022b647d41)
(k 5 13 0x3228f9470c2ce8cf222324c09611023dc4dc938939371eea391719e4448588391f4bd49))

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200000000000000000020004001210004008000040000000000000000001, 0x44008440400000c5459244041590100000000000000000) :=
(br 136
(k 0 0 0x0)
(k 5 11 0x5dab26a97104d324910e71334bca995b17e42c46c468c92b64cc328db57c9b0fb26e6b839c5c8ad3dc87))

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200000000000000000020004001210004008000040000000000000000001, 0x44008440400000c5459244041510100000000000000000) :=
(br 79
(k 4 9 0x5c9311224446a9911f61ae3247d9331729b8a7)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x200000000000000000020004001210004008000040000000000000000001, 0x44000440400000c5459244041510100000000000000000) :=
(br 167
(k 4 6 0xdb47cd08aca662b288931)
closed2_121)

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200000000000000000020000001210004008000040000000000000000001, 0x44000440440000c5459244041510100000000000000000) :=
(br 166
(k 5 12 0x1ee185504bc9491a28f97b2263ec4f81c891282344ad13728224cb3)
(k 5 12 0x12221c9d95b5047d88f9214dc8589b8fb2822fc7f1661b68d94f))

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200000000000000000020000001210004008000040000000000000000001, 0x44000440400000c5459244041510100000000000000000) :=
(br 146
closed2_122
closed2_123)

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x200000000000000080000800001210004008000040000000000000000001, 0x44200e40408000c5459244041510100000000000000000) :=
(br 153
(k 4 8 0x40a4a1363ecd511e48c8888288124651959)
(k 5 11 0x1722fe1dc5f9671aa5187b1362ac8d8558d71361aaa4941157534f7))

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x200000000000000080000800001210004008000040000000000000000001, 0x44000e40408000c5459244041510100000000000000000) :=
(br 173
(k 3 7 0x19248caca6641c8591b)
closed2_125)

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x200000000000000080000800001210004008000040000000000000000001, 0x44000640408000c5459244041510100000000000000000) :=
(br 163
(k 2 3 0x29a6a91b)
closed2_126)

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x200000000000000080000800001210004008000040000000000000000001, 0x44000640400000c5459244041510100000000000000000) :=
(br 143
(k 4 8 0x24a5655710b2f2a68f712529a3dcab0ab24a9791b)
closed2_127)

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x200000000000000080000000001210004008000040000000000000000001, 0x44000e68400000c5459244041510100000000000000000) :=
(br 153
(k 5 12 0x30a1610812fa58468b025cd4d49417f0ca2452553459cd52b2ad92f2221251f64454d2e25654f)
(k 5 10 0x14d2ba42d2714f216125292ae94d2f215d524a7ab25051f11f34253c8397923d2f))

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x200000000000000080000000001210004008000040000000000000000001, 0x44000668400000c5459244041510100000000000000000) :=
(br 163
(k 2 2 0xa097d)
closed2_129)

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x200000000000000080000000001210004008000040000000000000000001, 0x44000648400000c5459244041510100000000000000000) :=
(br 157
(k 3 6 0x4cc7b95d28e2ba9390b)
closed2_130)

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x200000000000000080000000001210004008000040000000000000000001, 0x44000640400000c5459244041510100000000000000000) :=
(br 155
closed2_128
closed2_131)

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x200000000000000000000000003210004008000040000000000000000001, 0x44800642400000c5459244041510100000000000000000) :=
(br 155
(k 5 10 0x6b971574939591712764c46b93e46d2528223651c5748d95735549)
(k 5 10 0x82859d5d11f55d2f28e13123e2b448a0a2ad4d0bf9631c6325254ecc28a693115a61541))

set_option maxHeartbeats 8000000 in
private theorem closed2_134 : ClosedState 0 238 (0x200000000000000000000000003210004008000040000000000000000001, 0x44800640400000c5459244041510100000000000000000) :=
(br 153
(k 3 5 0x9283dd7f4dc678d7)
closed2_133)

set_option maxHeartbeats 8000000 in
private theorem closed2_135 : ClosedState 0 238 (0x200000000000000000000008001210004008000040000000000000000001, 0x44a00640400020c5479244041510100000000000000000) :=
(br 143
(k 4 7 0xa09632ba2ba5354f26e29a4dcc89412d64f931)
(k 5 16 0x1210bba9a524a792f2ce5ac64a4a4149894116b2ce414a997614f2d6a69ae176ac8828829f64c547))

set_option maxHeartbeats 8000000 in
private theorem closed2_136 : ClosedState 0 238 (0x200000000000000000000008001210004008000040000000000000000001, 0x44800640400020c5479244041510100000000000000000) :=
(br 173
(k 4 9 0x14d292999232b25744953b26e1aa46d47)
closed2_135)

set_option maxHeartbeats 8000000 in
private theorem closed2_137 : ClosedState 0 238 (0x200000000000000000000008001210004008000040000000000000000001, 0x44800640400020c5459244041510100000000000000000) :=
(br 113
(k 3 5 0x5643a88e4dc5654f)
closed2_136)

set_option maxHeartbeats 8000000 in
private theorem closed2_138 : ClosedState 0 238 (0x200000000000000000000000001210004008000040000000000000000001, 0x44800640400020c5459244041510100000000000000000) :=
(br 147
closed2_137
(k 5 10 0x1133dc719172224c44946a94122248c8392f58c494829231534dc8b82ad2522697a6624644547))

set_option maxHeartbeats 8000000 in
private theorem closed2_139 : ClosedState 0 238 (0x200000000000000000000000001210004008000040000000000000000001, 0x44800640400000c5459244041510100000000000000000) :=
(br 133
closed2_134
closed2_138)

set_option maxHeartbeats 8000000 in
private theorem closed2_140 : ClosedState 0 238 (0x200000000000000000000000001210004008000040000000000000000001, 0x44000640400000c5459244041510100000000000000000) :=
(br 175
closed2_132
closed2_139)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000000000001210004008000040000000000000000001, 0xc5049240041000000000000000000000) :=
(br 76
(br 150
closed2_6
closed2_29)
(br 68
(br 80
(k 3 4 0x24a154408ad)
(br 98
closed2_32
closed2_52))
(br 98
closed2_58
(br 80
closed2_63
(br 150
(br 112
(k 5 13 0x50c978791491a22889f166484d5028d49355371c6624d493d)
(br 162
closed2_64
(br 82
closed2_67
closed2_86)))
(br 82
closed2_95
(br 162
closed2_102
(br 112
closed2_104
(br 178
closed2_115
(br 118
(k 5 11 0x292b389393350c6488f05595a11a21c8316623c50c468152451f1230f715e5646192126c4f8bf1562cd37)
(br 158
closed2_118
(br 182
closed2_119
(br 161
closed2_124
closed2_140)))))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000001000000210004000040410080000000000000001, 0x8418010c5049040020000000000000000000000) :=
(br 118
(k 4 8 0x3ec57a022441e82090605247889)
(k 5 13 0xa19552464d493849a5e63907146126738a903ca8a4d4bf12f15e4ecbd))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000001000000210004000040410080000000000000001, 0x8410010c5049040020000000000000000000000) :=
(br 143
(k 4 11 0x708808fb15e898ed23a17e31d2711228c5e8cb)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000001000000210404000040400080000000000000001, 0x28414010c5049040020010000000000000000000) :=
(br 162
(k 5 12 0x5c411729e63a0229c7397146c21e46cb6a02978308fb1aa958658612c411b31c7388b40527)
(k 5 13 0x34c889011013541362fc4288f404c88af22234cc716725647c889562c527))

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000001000000210404000040400080000000000000001, 0x8414010c5049040020010000000000000000000) :=
(br 157
(k 4 7 0x6a8d31f624e2c480a8a1aa9586a9012225f8c7)
closed3_2)

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000001000800210004000040400080000000000000001, 0x8414010c5449040022010000000000000000000) :=
(br 99
(k 4 9 0x344508bf15e6a92f11e089504b89011c28d8cb)
(k 5 11 0x9f9b63cc5488f03f9b6578cb1c2171142384db1164bc538bd1f632d1b))

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000001000800210004000040400080000000000000001, 0x8414010c5449040020010000000000000000000) :=
(br 85
(k 4 7 0x3f95e2b2354808f349c708cb)
closed3_4)

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000081000000210004000040400080000000000000001, 0x845c010c5449040021010000000000000000000) :=
(br 151
(k 3 7 0x1aa698f320232c638af)
(k 5 9 0x11b1a232c6a8c70cb1a631c8b8808b11e6939230e12e2b3a8a0af46c6a8c728640535))

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000001000000310004000040400080000000000000001, 0x80845c010c5449040421010000000000000000000) :=
(br 99
(k 4 5 0x8892307b1969a832cb18f2a28384a79435151b)
(k 5 9 0x46c659432464ec39c658bb4d420e6590f1aa22e49c8d97ea28659560f32fc9f))

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000001000000310004000040400080000000000000001, 0x80845c010c5449040021010000000000000000000) :=
(br 94
(k 3 4 0xe131ca18cb)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200000000000000000001000000210004000040400080000000000000001, 0x80845c010c5449040021010000000000000000000) :=
(br 128
closed3_8
(k 4 9 0x9191b1aaa293b22244c64470a4e282384c7))

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200000000000000000001000000210004000040400080000000000000001, 0x845c010c5449040021010000000000000000000) :=
(br 163
closed3_6
closed3_9)

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200000000000000000001000000210004000040400080000000000000001, 0x845c010c5449040020010000000000000000000) :=
(br 84
(k 5 13 0x8d88d97d40441c9386391320ea38790bb9430ae1051b17e3a47988b40458a8a0308b12ec809122fd35)
closed3_10)

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200000000000000000001000000210004000040400080000000000000001, 0x841c010c5449040020010000000000000000000) :=
(br 146
(k 4 8 0xc75148994f27e35493971)
closed3_11)

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200000000000000000001000000210004000040400080000000000000001, 0x8414010c5449040020010000000000000000000) :=
(br 143
closed3_5
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200000000000000000001000000210004000040400080000000000000001, 0x8414010c5049040020010000000000000000000) :=
(br 118
closed3_3
closed3_13)

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200000000000000000001000000210004000040400080000000000000001, 0x8410010c5049040020010000000000000000000) :=
(br 142
(k 5 10 0xc70291ccfb0b12da645131432caa28d11421121ec7d8b14948f83b4428fe4d44d8d3152444ab)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200000000000000000001000000210004000040400080000000000000001, 0x8410010c5049040020000000000000000000000) :=
(br 76
closed3_1
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200000000000000000001000800210004000040100080000000000000001, 0x8410010c5049040020400000000000000000000) :=
(br 99
(k 5 11 0x5320223c7087f053474978a395f0fe2bca78fb46c48ccb0cf30c30d27)
(k 5 10 0x5789f1129a8709521c21fcb690149c1b649c3f8cb152a686d8e11623553525e29d1b))

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200000000000000000041000000310004000040100080000000000000001, 0x8418010c5049062030c00000200000000000000) :=
(br 79
(k 4 8 0x1324bc3f97520e45c3588b)
(k 5 9 0x11b25e6a8574d31f64bc8f33c8b8e70899a12eea391717d2b243d2726a4bcc7))

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200000000000000000041000000310004000040100080000000000000001, 0x8418010c5049042030c00000200000000000000) :=
(br 101
(k 0 0 0x0)
closed3_18)

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200000000000000000041000000310004000040100080000000000000001, 0x8418010c5049040030c00000200000000000000) :=
(br 97
(k 4 6 0x9357456c8990749c9a92b)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x200000000000000000001000000310004000040100080000000000000001, 0x408418010c5049040030c00000200000000000000) :=
(br 99
(k 5 16 0x912b212c878e12b603091e2b44284b126a38cf46c8892319655405a938cb4d41969a91b2bc3852f)
(k 5 18 0x51c7d95f33c4d8f327645c6192746c6591115348c4f8e70d5236aa849ccf15e44535))

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x200000000000000000001000000310004000040100080000000000000001, 0x8418010c5049040030c00000200000000000000) :=
(br 162
closed3_20
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200000000000000000001000000210004000040100080000000000000001, 0x8418011c5049040030c00000200000000000000) :=
(br 163
(k 5 11 0x43c97897a6a0ad26a6398d11e4bc6a9270354753ecc394f2fa23d6d44c50d07)
(k 5 13 0x30e32c479072a6574b09451113ec8e8c724a22650ce78cb0cb41d35))

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200000000000000000001000000210004000040100080000000000000001, 0x8418010c5049040030c00000200000000000000) :=
(br 128
closed3_22
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200000000000000000001000000210004000040100080000000000000001, 0x8418010c5049040030400000200000000000000) :=
(br 83
(k 4 9 0x24c578db0db0ec738688bd1ce1ecaa8af24a32c8f)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200000000000000000001000000210004000040100080000000000000001, 0x8418010c5049040020400000200000000000000) :=
(br 88
(k 5 10 0x147106384a6925079514658af08b865a86a391112640424c91a8a39c33ca189334d1b)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200000000000000000001000000210004000040100080000000000000001, 0x8418010c5049040020400000000000000000000) :=
(br 57
(k 5 9 0x8b92b26a48c46d530af32c738af90f26a4aca289f30c48cc7)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200000000000000000001000000210004000040100080000000000000001, 0x8410010c5049040020400000000000000000000) :=
(br 143
closed3_17
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200000000000000000001000400210004000041000080000000000000001, 0x8450010c5049040020500000000000000000000) :=
(br 85
(k 1 1 0x161)
(k 5 10 0x53d1b0ed0b08b133d1b09931c36c6996d244fb052d430d6678e717e15a264c70fb29e2c47344c3851f))

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200000000000000000001000020210004000041000080000000000000001, 0x845c010c504b040030500000000000000000000) :=
(br 163
(k 4 8 0xfb12726a384a693f11687943)
(k 5 9 0x24e39d5b10718e39c39d2b25e45c9303ed1b33c9d92b13f256498e70ab4bd35))

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200000000000000000001000020210004000041000080000000000000001, 0x845c010c5049040030500000000000000000000) :=
(br 109
(k 3 6 0x34c4197321ea38fb)
closed3_30)

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200000000000000000001000020210004000041000080000000000000001, 0x8454010c5049040030500000000000000000000) :=
(br 143
(k 5 11 0x282101132254cf4d48b9550474bc594a695536c2646790111e5f8ab)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200000000000000000001008000210004000041000080000000000000001, 0x402c454210c5049040032500200000000000000000) :=
(br 162
(k 5 11 0x12f22e1f6a38e717e808564919f6ad850d1b33c51ced0838bf40495a8219e3b4d5)
(k 4 7 0xda9410daa821e448a3635445ca3891a8256565))

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200000000000000000001008000210004000041000080000000000000001, 0x4028454210c5049040032500200000000000000000) :=
(br 154
(k 5 10 0x918a70638bf1e62be6da361e51f11f1e695867a0e17e2ed01)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200000000000000000001008000210004000041000080000000000000001, 0x4028454210c5049040032500000000000000000000) :=
(br 69
(k 4 9 0x5d8bf1ce1b628c3b89b17a39c570db1c2248d5)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200000000000000000001008000210004000041000080000000000000001, 0x28454210c5049040032500000000000000000000) :=
(br 166
(k 4 8 0x35446d411c251cb282447099e27c4190f47c1e4c7)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200000000000000000001008000210004000041000080000000000000001, 0x28454210c5049040030500000000000000000000) :=
(br 85
(k 4 5 0x20e3ec31c7da022368f88b)
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200000000000000000001000000210004000041000080000000000000001, 0x284d4210c5049040030500000000000000000000) :=
(br 143
(k 3 5 0xd518e554a698d)
(k 5 10 0x48c8b88d848d5331c5e8a34044d4a714d33c236809174bc33c398404cf20e8d92315629d2b))

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200000000000000000001000000210004000041000080000000000000001, 0x28454210c5049040030500000000000000000000) :=
(br 147
closed3_37
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200000000000000000001000000210004000041000080000000000000001, 0x8454210c5049040030500000000000000000000) :=
(br 157
(k 4 8 0x20224431d5b0b69453b46d94750ca692b)
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200000000000000000001000000210004000041000080000000000000001, 0x8454010c5049040030500000000000000000000) :=
(br 137
closed3_32
closed3_40)

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200000000000000000001000000210004000041000080000000000000001, 0x8454010c5049040020500000000000000000000) :=
(br 88
(k 5 10 0x8d88f28a2f48087916d1c212f34c678ae2fc33c5f91e938678d34ec3ec738bf0fb09c49a260da47cab)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200000000000000000001000000210004000041000080000000000000001, 0x8450010c5049040020500000000000000000000) :=
(br 142
closed3_29
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200000000000000000001000000210004000041000080000000000000001, 0x8410010c5049040020500000000000000000000) :=
(br 146
(k 5 10 0x24611d1612e25053f594cf09a89395950491971594c6a3e11e47c559452465889b)
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x200000000000000000041000000210004000050000080000000000000001, 0x208454210c5049040021500000000000000000000) :=
(br 149
(k 4 7 0x2ce14f34c619d23cc678cb)
(k 5 9 0x9191b34c738bd11b33c41c878bf1da33cc3276316236748c315959c1944797e2f527))

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x200000000000000000041000000210004000050000080000000000000001, 0x208450210c5049040021500000000000000000000) :=
(br 142
(k 1 1 0x18b)
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x200000000000000000041000000210004000050000080000000000000001, 0x208450010c5049040021500000000000000000000) :=
(br 137
(k 4 8 0x4bc4f8bf21e34c6788f15928e23d27)
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200000000000000000041000000210004000050000080000000000000001, 0x8450010c5049040021500000000000000000000) :=
(br 161
(k 4 6 0x1012b65748b8ed17511e46d27)
closed3_47)

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200000000000000000001000000210004000052000080000000000000001, 0x20408450010c5049040021500000000000000000000) :=
(br 81
(k 3 6 0x1d51f1c227c738ed)
(k 5 10 0x738978e724e9a813f32d1d276839271ce18626c8f3b41969a8e111e22c7992709346d1f))

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x200000000000000000001000000210004000052000080000000000000001, 0x408450010c5049040021500000000000000000000) :=
(br 169
(k 2 2 0x73907)
closed3_49)

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x200000000000000000001000200210004000050000080000000000000001, 0x40c450010c5049040023500000000000000000000) :=
(br 142
(k 5 12 0x2bc679111322444d8a32b624c33ca70d317a44c678bf1ac64543)
(k 5 10 0x49c5f9131ce2447088f99e12632c8b8e719ea68a78e90c228c208551074ec24e41d65244ed0b2a0252511))

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x200000000000000000001000200210004000050000080000000000000001, 0x408450010c5049040023500000000000000000000) :=
(br 154
(k 5 12 0x28e30d071ce2bc2927d99e5cc5f8579da4ac4fca39071daa18618552be49c708832e62fd1f)
closed3_51)

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x200000000000000000001000000210004000050000080000000000000001, 0x408450010c5049040023500000000000000000000) :=
(br 141
closed3_52
(k 4 7 0x2ba8094d22e0c319e9392f29a2bc8f))

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x200000000000000000001000000210004000050000080000000000000001, 0x408450010c5049040021500000000000000000000) :=
(br 85
closed3_50
closed3_53)

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x200000000000000000001000000210004000050000080000000000000001, 0x8450010c5049040021500000000000000000000) :=
(br 162
closed3_48
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x200000000000000000001000000210004000050000080000000000000001, 0x8410010c5049040021500000000000000000000) :=
(br 146
(k 5 11 0x23c8d93513e4fc09146c518994d4a288f33c8f832c51a6a0e4899272365597d)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x200000000000000000001004000210004000040000080000000000000001, 0x8410010c5049040031500000000000000000000) :=
(br 143
(k 5 12 0xad1746d86d93227c49c30c65839244a185d2e28d86d848a6a5591d24606115e49c9113e344c7)
(k 5 10 0x18120e26c899271a230c6a93f14f1614d44c98d06a91b50c34c258db59c2ce8998e1327d88f594cf))

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x200000000000000000001000000210004000040200180000000000000001, 0x8450010c5049040033510000000000000000000) :=
(br 142
(k 1 1 0x11b)
(k 5 11 0x49c498cf15e2866055323c6a92b08f47c23c9598123e898b294d1da18c738d515f2ce50d3b18f44d1b))

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200000000000000000001000000210004000040200080000000000000001, 0x8450010c5049040033510900000000000000000) :=
(br 169
(k 4 7 0x176404898cf08d91d226678e750c33c75)
(k 5 8 0x4bc8f9271161063843b95e2da5643b8e127c404678af8cf1da47c739111e51b))

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200000000000000000001000000210004000040200080000000000000001, 0x8450010c5049040033510100000000000000000) :=
(br 71
(k 5 11 0x978c31f62bc738cb03c8c24d830c91a1e33c8899920e5d89385d9c22bc53a3647c49ced)
closed3_59)

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x200000000000000000001000000210004000040200080000000000000001, 0x8450010c5049040033510000000000000000000) :=
(br 68
closed3_58
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200000000000000000001000000210004000040200080000000000000001, 0x8450010c5049040033500000000000000000000) :=
(br 76
(k 4 8 0xcf13632c498891da1da8e91f)
closed3_61)

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200000000000000000001000000210004000040200080000000000000001, 0x8450010c5049040031500000000000000000000) :=
(br 85
(k 4 12 0x186344af1ce1968d876a3a2ec6a9121d44288b)
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200000000000000000001020000210004000040010080000000000000001, 0x40008458010c5049040031700000000000000000000) :=
(br 173
(k 2 3 0x24e768cf)
(k 5 13 0x1863591b1f68089b1da2ce3ed275141671f6a2a023b49113519e3b58111b20248ce114127644543))

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200000000000000000001020000210004000040010080000000000000001, 0x8458010c5049040031700000000000000000000) :=
(br 170
(k 0 0 0x0)
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x200000000000000000001000000210004000040010080000000000000001, 0x208658210c5049040031700900020000000000000) :=
(br 125
(k 5 9 0x4a89b1aa49c136254610911fc4d54525e808708d31ce20ccf0ad10626c33d2f1aa36c93)
(k 4 7 0x5f92721e4bd011361452361c22393540555))

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x200000000000000000001000000210004000040010080000000000000001, 0x208658210c5049040031700900000000000000000) :=
(br 53
(k 5 10 0x1862fc888731964d451470a5e808aa8631ce7d83ece126a4bc76876a3a26c93)
closed3_66)

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x200000000000000000001000000210004000040010080000000000000001, 0x208658210c5049040031700100000000000000000) :=
(br 71
(k 5 11 0x9391b13612c4989d8d64bc888e093b0c8a4e489da236444cf07d9c251581)
closed3_67)

set_option maxHeartbeats 8000000 in
private theorem closed3_69 : ClosedState 0 238 (0x200000000000000000001000000210004000040010080000000000000001, 0x8658210c5049040031700100000000000000000) :=
(br 161
(k 5 11 0x322524b09072ea32c5f9da8e93b0cf0c7136b39111b62fd27)
closed3_68)

set_option maxHeartbeats 8000000 in
private theorem closed3_70 : ClosedState 0 238 (0x200000000000000000001000000210004000040010080000000000000001, 0x8658010c5049040031700100000000000000000) :=
(br 137
(k 5 12 0x1355844885d1aa21e474708c264445c9791b17e33c4287f17a26a498d4a2260501)
closed3_69)

set_option maxHeartbeats 8000000 in
private theorem closed3_71 : ClosedState 0 238 (0x200000000000000000001000000210004000040010080000000000000001, 0x8658010c5049040031700000000000000000000) :=
(br 68
(k 5 7 0x1230ed1a4af13606311e34d4549c4045698144c44d1d)
closed3_70)

set_option maxHeartbeats 8000000 in
private theorem closed3_72 : ClosedState 0 238 (0x200000000000000000001000000210004000040010080000000000000001, 0x8458010c5049040031700000000000000000000) :=
(br 149
closed3_65
closed3_71)

set_option maxHeartbeats 8000000 in
private theorem closed3_73 : ClosedState 0 238 (0x200000000000000000001000000210004000040010080000000000000001, 0x8450010c5049040031700000000000000000000) :=
(br 143
(k 5 9 0x1861a412230a6a50c5246a9012aa2366388f3842fcc89011da1c26a8709011da6388f49c3851d)
closed3_72)

set_option maxHeartbeats 8000000 in
private theorem closed3_74 : ClosedState 0 238 (0x200000000000000000001000800210004000042000080000000000000001, 0x8450010c5049040031710000010000000000000) :=
(br 147
(k 4 11 0xc2224db2ec6a86a95e4745e86a9a256446cc7)
(k 5 9 0xc73846195d2463b40c24884f9862bd3522615727e8391713e31d1d))

set_option maxHeartbeats 8000000 in
private theorem closed3_75 : ClosedState 0 238 (0x200000000000000000001000000210004000042000080000000000000001, 0x408458010c5449040031710000010000000000000) :=
(br 154
(k 4 9 0x24e2b4738c725e35448ccb0894ac34d11)
(k 5 11 0x24e122b38a71f627cac8c711139c44c47a2e15948c48c7f22441ce9))

set_option maxHeartbeats 8000000 in
private theorem closed3_76 : ClosedState 0 238 (0x200000000000000000001000000210004000042000080000000000000001, 0x8458010c5449040031710000010000000000000) :=
(br 162
(k 3 4 0x11725e10c3851b)
closed3_75)

set_option maxHeartbeats 8000000 in
private theorem closed3_77 : ClosedState 0 238 (0x200000000000000000001000000210004000042000080000000000000001, 0x8458010c5049040031710000010000000000000) :=
(br 118
(k 5 9 0x4051b15e9381fcfb1d2a78698cb4ac478a790710730c4d846c83ace36cac8d549c31c7393f47489)
closed3_76)

set_option maxHeartbeats 8000000 in
private theorem closed3_78 : ClosedState 0 238 (0x200000000000000000001000000210004000042000080000000000000001, 0x8450010c5049040031710000010000000000000) :=
(br 143
closed3_74
closed3_77)

set_option maxHeartbeats 8000000 in
private theorem closed3_79 : ClosedState 0 238 (0x200000000000000000001000000210004000042000080000000000000001, 0x8450010c5049040031710000000000000000000) :=
(br 52
(k 5 9 0xe10cb15929e5d93f4d45055d22618e32d1d0568891e66d8c32b235527)
closed3_78)

set_option maxHeartbeats 8000000 in
private theorem closed3_80 : ClosedState 0 238 (0x200000000000000000021000400210004000040000080000000000000001, 0x8458010c5049040033710000000000000000000) :=
(br 163
(k 4 5 0x15f14933c5846885da2624cc7)
(k 5 10 0xa98ad18e7d91b1da11333c5f9770cb514688f30d095933c5f8f354c26a568cb31d5b))

set_option maxHeartbeats 8000000 in
private theorem closed3_81 : ClosedState 0 238 (0x200000000000000000001000400230004000040000080000000000000001, 0x208458210c5049040033710000000000000000000) :=
(br 66
(k 4 8 0x8d91129c7699115a15a70891)
(k 5 10 0x2544f95905c51b244889da29c18eb28ed11b2e2488892b411b41c9791715e31c911a234ccb))

set_option maxHeartbeats 8000000 in
private theorem closed3_82 : ClosedState 0 238 (0x200000000000000000001000400210004000040000080000000000000001, 0x208458210c5049040033710000000000000000000) :=
(br 125
closed3_81
(k 4 10 0x45c0c2af92717e444688931c233d67))

set_option maxHeartbeats 8000000 in
private theorem closed3_83 : ClosedState 0 238 (0x200000000000000000001000400210004000040000080000000000000001, 0x208458010c5049040033710000000000000000000) :=
(br 137
(k 5 11 0xe12b4a78851a64446592f3ecb3846c978cb3ecb383589b224bb)
closed3_82)

set_option maxHeartbeats 8000000 in
private theorem closed3_84 : ClosedState 0 238 (0x200000000000000000001000400210004000040000080000000000000001, 0x8458010c5049040033710000000000000000000) :=
(br 161
closed3_80
closed3_83)

set_option maxHeartbeats 8000000 in
private theorem closed3_85 : ClosedState 0 238 (0x200000000000000000001000400210004000040000080000000000000001, 0x8450010c5049040033710000000000000000000) :=
(br 143
(k 1 1 0xcb)
closed3_84)

set_option maxHeartbeats 8000000 in
private theorem closed3_86 : ClosedState 0 238 (0x200000000000000000001000000210004000040080080000000000000001, 0x8454110c5059048033711000010000000000000) :=
(br 87
(k 0 0 0x0)
(k 5 11 0x34c50c6a91f56433d2f17e39c23c39c698ba8989a8ac93520e939234ec33c7319d1071dc8791f19e3ecc3))

set_option maxHeartbeats 8000000 in
private theorem closed3_87 : ClosedState 0 238 (0x200000000000000000001000000210004000040080080000000000000001, 0x8454110c5049048033711000010000000000000) :=
(br 112
(k 4 7 0x44c4d52f22e1655143a8d549c6d91f)
closed3_86)

set_option maxHeartbeats 8000000 in
private theorem closed3_88 : ClosedState 0 238 (0x200000000000000000001000000210004000040080080000000000000001, 0x8454110c5049048033710000010000000000000) :=
(br 72
(k 5 9 0x33c9791734c45845ce129cb18479da0e13ec798d319e44c47c3a8db2fcd5)
closed3_87)

set_option maxHeartbeats 8000000 in
private theorem closed3_89 : ClosedState 0 238 (0x200000000000000000001000000210004000040080080000000000000001, 0x8454110c5049048033710000000000000000000) :=
(br 52
(k 3 5 0xbb1da3cc398cf)
closed3_88)

set_option maxHeartbeats 8000000 in
private theorem closed3_90 : ClosedState 0 238 (0x200000000000000000001000000210004000040080080000000000000001, 0x8454010c5049048033710000000000000000000) :=
(br 136
(k 4 6 0x13623c18c769224d428981)
closed3_89)

set_option maxHeartbeats 8000000 in
private theorem closed3_91 : ClosedState 0 238 (0x200000000000000000001000000210004000040080080000000000000001, 0x8454010c5049040033710000000000000000000) :=
(br 99
(k 5 15 0x3b4082938634044887f0444489da2fc42a4e48c3f9a610c5785d9c222667855457a0220274a5e1b61fd1f)
closed3_90)

set_option maxHeartbeats 8000000 in
private theorem closed3_92 : ClosedState 0 238 (0x200000000000000000001000000210004000040800080000000000000001, 0x8454010c5049040033790000000000000000000) :=
(br 71
(k 5 10 0x6997639c7d8cf23e7093b2860808bb34c679c22f527)
(k 5 10 0xcf07692311f33c8b8bd49d1b1361174045d8cf1d21762f46d91b49c76a8a2a649d3b))

set_option maxHeartbeats 8000000 in
private theorem closed3_93 : ClosedState 0 238 (0x200000000000000000001000800210004000048000080000000000000001, 0x8454010c5049040033f94000000000000000000) :=
(br 69
(k 2 3 0xae488e1)
(k 5 10 0x1da1fc638fb0ed18e36d1b0cf0fe3ec9309323c4049789344c1d28d8ad1a22fc419071e623d27))

set_option maxHeartbeats 8000000 in
private theorem closed3_94 : ClosedState 0 238 (0x200000000000000000001000800210004000040000080000000000000001, 0x8454010c5049040033f94000000000000000000) :=
(br 87
closed3_93
(k 5 9 0x498ed0cf3841ec6da4e1fc0ca41c3990107322c9111e8d8c7))

set_option maxHeartbeats 8000000 in
private theorem closed3_95 : ClosedState 0 238 (0x200000000000000000001000800210004000040000080000000000000001, 0x8454010c5049040033f90000000000000000000) :=
(br 74
(k 5 10 0x3b40fe938938aa448e12020a24047087090133c3f8db2442447097a32c4d4bf)
closed3_94)

set_option maxHeartbeats 8000000 in
private theorem closed3_96 : ClosedState 0 238 (0x200000000000000000001008000210004000040000880000000000000001, 0x40845c010c50490c0033f94000000000000000000) :=
(br 77
(k 5 9 0x1412c251c44cd51a239c404768aa2f415350cb095b404748baa264fd59)
(k 4 8 0x12217eb2a02504889073b4186384bb1da31cad))

set_option maxHeartbeats 8000000 in
private theorem closed3_97 : ClosedState 0 238 (0x200000000000000000001008000210004000040000880000000000000001, 0x845c010c50490c0033f94000000000000000000) :=
(br 162
(k 4 10 0x7e0ee3c8bf117354688bd1ce3cca390f)
closed3_96)

set_option maxHeartbeats 8000000 in
private theorem closed3_98 : ClosedState 0 238 (0x200000000000000000001000000210004000040000880000000000000001, 0x2084dc010c50490c0033f94000000000000000000) :=
(br 141
(k 5 10 0xbf26caa82f45f9365d8ed27618e34c5f8e71e6224768bd0fb57545)
(k 5 12 0x21e41c7910a344449362b441c569763b49d84d8564e14047693b070a0234c688ed5152f))

set_option maxHeartbeats 8000000 in
private theorem closed3_99 : ClosedState 0 238 (0x200000000000000000001000000210004000040000880000000000000001, 0x84dc010c50490c0033f94000000000000000000) :=
(br 161
(k 2 3 0x2f4738ed)
closed3_98)

set_option maxHeartbeats 8000000 in
private theorem closed3_100 : ClosedState 0 238 (0x200000000000000000001000000210004000040000880000000000000001, 0x845c010c50490c0033f94000000000000000000) :=
(br 147
closed3_97
closed3_99)

set_option maxHeartbeats 8000000 in
private theorem closed3_101 : ClosedState 0 238 (0x200000000000000000001000000210004000040000880000000000000001, 0x845c010c50490c0033f90000000000000000000) :=
(br 74
(k 4 7 0xd10d32362fca18938bf22617687a8a808ed)
closed3_100)

set_option maxHeartbeats 8000000 in
private theorem closed3_102 : ClosedState 0 238 (0x200000000000000000001000000210004000040000880000000000000001, 0x845c010c5049040033f90000000000000000000) :=
(br 103
(k 4 7 0x384979270f22b251c498d12223b495)
closed3_101)

set_option maxHeartbeats 8000000 in
private theorem closed3_103 : ClosedState 0 238 (0x200000000000000000001000000210004000040004080000000000000001, 0x845c010c5449040033f90800000000000000000) :=
(br 141
(k 5 10 0x8918448a8e186808cb1c22bc224708889f628a385430fb404cf0cf2023ccbf)
(k 4 7 0x33c30c488d117e1f62fc3097633d45))

set_option maxHeartbeats 8000000 in
private theorem closed3_104 : ClosedState 0 238 (0x200000000000000000001000000210004000040004080000000000000001, 0x845c010c5049040033f90800000000000000000) :=
(br 118
(k 5 13 0x12230c679769389b1968391715e12730cfb15540433d11)
closed3_103)

set_option maxHeartbeats 8000000 in
private theorem closed3_105 : ClosedState 0 238 (0x200000000000000000041000000210004000040000080000000000000001, 0x845c010c5049040833f94800000000000000000) :=
(br 151
(k 3 6 0x31d0120e34c768cb)
(k 5 11 0x53c6887090f51c0fe2ec498f22248992b21e808879da1da40453ca190f31c688808d139d27))

set_option maxHeartbeats 8000000 in
private theorem closed3_106 : ClosedState 0 238 (0x200000000000000000041000000210004000040000080000000000000001, 0x845c010c5049040033f94800000000000000000) :=
(br 95
(k 4 4 0x2021d2308638808922f489)
closed3_105)

set_option maxHeartbeats 8000000 in
private theorem closed3_107 : ClosedState 0 238 (0x200000000000000000001000000210004000040020080000000000000001, 0x40845c098c5049040033f94800000000000000000) :=
(br 163
(k 3 7 0x36cac8d325e44c618e1)
(k 5 8 0x1764fc2b6639ab1f67083ec4448da9e4bcc70d5236444bf49c12f555011b653513))

set_option maxHeartbeats 8000000 in
private theorem closed3_108 : ClosedState 0 238 (0x200000000000000000001000000210004000040020080000000000000001, 0x40845c018c5049040033f94800000000000000000) :=
(br 135
(k 2 2 0x938d3)
closed3_107)

set_option maxHeartbeats 8000000 in
private theorem closed3_109 : ClosedState 0 238 (0x200000000000000000001000000210004000040020080000000000000001, 0x40845c010c5049040033f94800000000000000000) :=
(br 131
(k 4 6 0x93913061a4e28e24c73a26b68e1)
closed3_108)

set_option maxHeartbeats 8000000 in
private theorem closed3_110 : ClosedState 0 238 (0x200000000000000000001000000210004000044002080000000000000001, 0x40845c010c5049040033fb4800000000000000000) :=
(br 161
(k 4 12 0x4049133c6a8ed1d24ec3f88946c8b8bf)
(k 5 10 0x7d99e45c738651aa8d9232aa25e25e6a89f9471d220e7692f46d35))

set_option maxHeartbeats 8000000 in
private theorem closed3_111 : ClosedState 0 238 (0x200000000000000000001000000210004000044000080000000000000001, 0x60845c010c5049040033fb6800000000000000000) :=
(br 112
(k 3 5 0xa48651aa34433c73)
(k 5 10 0x9598625e4ac147225132764451b4d440439c6d8d544c33c29a5651c3a4ed0db41c3446a8db3ed27))

set_option maxHeartbeats 8000000 in
private theorem closed3_112 : ClosedState 0 238 (0x200000000000000000001000000210004000044000080000000000000001, 0x40845c010c5049040033fb6800000000000000000) :=
(br 161
(k 4 9 0x33c7d95b46c9a98131c458bf)
closed3_111)

set_option maxHeartbeats 8000000 in
private theorem closed3_113 : ClosedState 0 238 (0x200000000000000000001000000210004000044000080000000000000001, 0x40845c010c5049040033fb4800000000000000000) :=
(br 73
closed3_110
closed3_112)

set_option maxHeartbeats 8000000 in
private theorem closed3_114 : ClosedState 0 238 (0x200000000000000000001000000210004000040000080000000000000001, 0x40845c010c5049040033fb4800000000000000000) :=
(br 86
closed3_113
(k 5 12 0x768cb0139da33c5ea36448d11aa1da33c838f3196418358e717a5f95306790622493))

set_option maxHeartbeats 8000000 in
private theorem closed3_115 : ClosedState 0 238 (0x200000000000000000001000000210004000040000080000000000000001, 0x40845c010c5049040033f94800000000000000000) :=
(br 77
closed3_109
closed3_114)

set_option maxHeartbeats 8000000 in
private theorem closed3_116 : ClosedState 0 238 (0x200000000000000000001000000210004000040000080000000000000001, 0x845c010c5049040033f94800000000000000000) :=
(br 162
closed3_106
closed3_115)

set_option maxHeartbeats 8000000 in
private theorem closed3_117 : ClosedState 0 238 (0x200000000000000000001000000210004000040000080000000000000001, 0x845c010c5049040033f90800000000000000000) :=
(br 74
closed3_104
closed3_116)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200000000000000000001000000210004000040000080000000000000001, 0x8410010c5049040020000000000000000000000) :=
(br 82
closed3_16
(br 80
closed3_28
(br 84
closed3_44
(br 88
closed3_56
(br 146
closed3_57
(br 81
closed3_63
(br 76
closed3_73
(br 85
closed3_79
(br 142
closed3_85
(br 79
closed3_91
(br 83
closed3_92
(br 143
closed3_95
(br 71
closed3_102
closed3_117)))))))))))))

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


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, true), (112, false), (92, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, true), (155, false), (89, false), (67, false), (177, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, true), (78, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, true), (155, false), (89, false), (67, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3.result
