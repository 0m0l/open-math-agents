import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H4.R1.H4
-- Credit: @GusEllerm

/-!
Branching certificates for `Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H4.R1.H4` (cells 0, 110, 237 red and 111, 126, 127 blue).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` / `Green14.W_3_16`
certificates by Michael Siebert and @bigdegenenergy.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000000001210004008000400500001000000000001, 0x4000c5049240041141001040040000000000) :=
(br 44
(k 3 5 0x14128a4949e921)
(k 5 11 0x5193d14e2bc628b898127a5054706d8d50b4268c50838db5042527a3841252107d9aa49483921514bb))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100001000000000001, 0x4020c5049240041161401140040000000000) :=
(br 147
(k 3 4 0xd55749c8d1)
(k 5 10 0x9e976484e13824e41f6a08d118a3846189793327a4842493924a5d8fe2ea44c9191b24238463))

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100001000000000001, 0x4000c5049240041161401140040000000000) :=
(br 133
(k 3 4 0x17635492921)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100001000000000001, 0x4000c5049240041141401140040000000000) :=
(br 77
(k 4 6 0xca344708ae9252ec408ab)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100001000000000001, 0x4000c5049240041141401040040000000000) :=
(br 56
(k 5 11 0xb2a8214159426abe41c6286527a4843ec9290727a4854506318a18a198439760d113b51d7519467)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100001000000000001, 0x4000c5049240041141001040040000000000) :=
(br 70
closed0_0
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100001000000000001, 0xc5049240041141001040040000000000) :=
(br 142
(k 4 9 0x9e8923d99d2721e8485752344c8c5)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100005000000000001, 0x40000c5049740041d41001040040000000000) :=
(br 85
(k 3 7 0x20c2c8bd1ce2ec388a3)
(k 5 10 0x1360f6419211ae2ec47c76833c3daba628150b25184b89b3024843f9021652e4930712163143d))

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100005000000000001, 0x40000c5049740041541001040040000000000) :=
(br 83
(k 3 7 0x41c658a311a2647088f)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100001000000000001, 0x40000c5049740041541001040040000000000) :=
(br 50
closed0_8
(k 5 11 0x1ae9095eba94507a2645c84745d91a5585189e91d2ea5c48d07a2bc9ba7215e1745d9451720f471))

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100001000000000001, 0xc5049740041541001040040000000000) :=
(br 146
(k 5 14 0x8d1565341e84d20c2c8bb0ba6d8bd0af97b2ba42d6148c48cba8bd47448481)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100001000000000001, 0xc5049340041541001040040000000000) :=
(br 106
(k 5 10 0x24a2728f8fb05918621c708c51942fc6b8bb10e30c408e128c2685d)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100001000000000001, 0xc5049240041541001040040000000000) :=
(br 104
(k 1 1 0x71)
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100001000000000001, 0xc5049240041141001040040000000000) :=
(br 82
closed0_6
closed0_12)

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100001000000000001, 0xc5049240041041001040040000000000) :=
(br 80
(k 5 10 0x20c5d851cbd17648c6d8519566289309a11e02a0941e8c519ca5)
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000000001210004008400100000001000000000001, 0x8000c5049240041041101040040000000000) :=
(br 151
(k 5 9 0x13232c918e719e2ac264538c92343dc6790e1050ea4c488a7a33c93)
(k 5 11 0x3dc0fe4d8a518619e4987326413742c538f718a50c7f14a658438cf0e62e8a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000000001210004008400100000001000000000001, 0xc5049240041041101040040000000000) :=
(br 143
(k 5 7 0x12718a2ba4c5250ba5346649291d2622953911320a29499)
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001400000000001, 0xc5049240441441101040040000000000) :=
(br 81
(k 4 8 0x8d1921d88718624a29c3a8c519c49943)
(k 5 11 0x11a20c4520a32d4518a1d43144948b95527a1d462aea5795703a88319e2ec8f08319c18c9311a32ca7))

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001400000000001, 0xc5049240441041101040040000000000) :=
(br 82
(k 4 7 0x6488711a1cc1c464a8a0ea1dc3d0a72be314af)
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400001000000000001, 0x400000008c5049240441043901040440000000000) :=
(br 174
(k 5 14 0x2ac9788235c518871c626c598558e64c821d3d22e314399051c42222ecab14e338a5)
(k 5 10 0x2bc6791b22e24a314444ab14e134670c524a19c2cd1320a3444da5e166a18a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400001000000000001, 0x8c5049240441043901040440000000000) :=
(br 162
(k 3 4 0x1b629ca18b3)
closed0_19)

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400001000000000001, 0xc5049240441043901040440000000000) :=
(br 131
(k 5 10 0x4f0d68b8a30c5222524a691d27a514671ae14e33d25)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400001000000000001, 0xc5049240441043101040440000000000) :=
(br 71
(k 4 5 0xcf03a8d2538a50a72da314af)
closed0_21)

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400001000000000001, 0xc5049240441041101040440000000000) :=
(br 73
(k 3 5 0x684ca859aea342a2907)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000000001210004008000500000001000000000001, 0xc5049240441041501040440000000000) :=
(br 71
(k 4 8 0x50c4989e0f47528a12629c3f8c519c55c87)
(k 5 12 0x7f12688824ca39732164947523a5149904c86b20e29c7f09e3384c90e21626ccb))

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000401000000000001, 0x400000000c5049240441443581040444000000000) :=
(br 71
(k 4 12 0x18632c5d8a330a50c138e71ee33c6d83d)
(k 5 13 0xaa94e2e4718af26414322e35c7f12e2cc991461462bc1e84b1c48309919e42c770ab2ae3389b))

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000401000000000001, 0x400000000c5049240441443501040444000000000) :=
(br 67
(k 5 9 0x909251632aa32d3d1111562aa44c47867286ba89e3889b)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000401000000000001, 0x400000000c5049240441441501040444000000000) :=
(br 73
(k 2 3 0x11e8589b)
closed0_26)

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001000000000001, 0x400000000c5049240441441501040444000000000) :=
(br 58
closed0_27
(k 3 3 0x1b64742ecab))

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001000000000001, 0xc5049240441441501040444000000000) :=
(br 162
(k 0 0 0x0)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001000000000001, 0xc5049240441441501040440000000000) :=
(br 38
(k 0 0 0x0)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001000000000001, 0xc5049240441041501040440000000000) :=
(br 82
closed0_24
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001000000000001, 0xc5049240441041101040440000000000) :=
(br 70
closed0_23
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001000000000001, 0xc5049240441041101040040000000000) :=
(br 46
closed0_18
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000001000000000001, 0xc5049240041041101040040000000000) :=
(br 94
closed0_16
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000000000001210004008000010400001000000000001, 0x1000000000c5049240041141101040040000000000) :=
(br 94
(k 4 6 0xa715e5348e82c8d718aae945)
(k 5 10 0x5749e9d90bf1661a43f873156b08711331554f47d89e95544c2c8694441da48ca08d72cc5586915e384d5))

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000000000001210004008000010400001000000000001, 0xc5049240041141101040040000000000) :=
(br 164
(k 4 7 0x538b31361665acaa8e33842aa928fb22e888ab)
closed0_35)

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000000000001210004018000000400001000000000001, 0x400000000c5049344041551901140040000000000) :=
(br 174
(k 5 8 0x5f1ae07694624d613525983494e071b42929472aa3b49b)
(k 4 9 0x26c354d08ed2cc5e8a71d48e82fc3aac255525))

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000000000001210004018000000400001000000000001, 0xc5049344041551901140040000000000) :=
(br 162
(k 1 1 0xa7)
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000000000001210004018000000400001000000000001, 0xc5049244041551901140040000000000) :=
(br 104
(k 2 2 0x4d8a7)
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400001000000000001, 0xc5049244041551901140040000000000) :=
(br 100
closed0_39
(k 3 4 0x13d29a6a459))

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400001000000000001, 0xc5049244041151901140040000000000) :=
(br 82
(k 5 10 0x2224e4708a29250888b31ec51a7a3b4590a2976988d50ba925444d1)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400001000000000001, 0xc5049244041151101140040000000000) :=
(br 71
(k 1 1 0x81)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400001000000000001, 0xc5049244041151101040040000000000) :=
(br 56
(k 4 8 0x889251da3a94509a6499d)
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400001000000000001, 0xc5049240041151101040040000000000) :=
(br 98
(k 5 12 0x165492aa41c6a4aa91729246c828a186722e46d5d10751426ea48af14a47a7215e2e8d5)
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400001000000000001, 0xc5049240041141101040040000000000) :=
(br 76
closed0_36
closed0_44)

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000101000000000001, 0xc5049a40041141521040040000000000) :=
(br 51
(k 5 7 0x150478ca2bd4705fa8657c286b2a829c85589b17e888558b91461ccc5)
(k 5 10 0xee628ed08ab894124e5283d0194a51728b83f88f12e4441ea862aa2945589715e28c9315535475))

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000101000000000001, 0xc5049a40041141501040040000000000) :=
(br 65
(k 4 11 0xb295d33a236a09723542e48715626c2e911)
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000101000000000001, 0xc5049240041141501040040000000000) :=
(br 107
(k 4 10 0x24ca28fb2165c8d50ba2cc9c911)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000101000000000001, 0xc5049240041153501040040000000000) :=
(br 67
(k 5 11 0xb92160d15951f1ee3b451c574718d11ee47cc91722b8325412f24e49e9b60fe57921)
(k 5 10 0x15f24e38caa94717216c28a23eb29921d46288f1964b81c6648751fc3b88f0ab0ca338ed26c34425))

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000101000000000001, 0xc5049240041151501040040000000000) :=
(br 73
(k 4 6 0x64a162664c490864a2e47d43)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000101000000000001, 0xc5049240041141501040040000000000) :=
(br 76
closed0_48
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x20000000000000010000000000121000400c000010000001000000000001, 0x100c5049240441541501140440000000000) :=
(br 162
(k 2 3 0x4f44791d)
(k 5 9 0x4146b89c8d70cab585f91e1632723b56b4f429c518bf27a3b55509392322ea4893917246538452aaa391d))

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x20000000000000000000000000121000400c000010000001000000000001, 0x100c5049240441541501140440000000000) :=
(br 176
closed0_52
(k 4 8 0x11e539b65545252323a5144bd47))

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000401000000000001, 0x100c5049244441541501140440000000000) :=
(br 92
(k 5 11 0xba9551464bc8b92550c50c5190524a45d2716128230c71873146858a3883166312494aaaba4d91d)
(k 4 9 0x17515620cae8a316650c858e1))

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000001000000000001, 0x100c5049244441541501140440000000000) :=
(br 58
closed0_54
(k 3 7 0x12711cb9272474b88e1))

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000001000000000001, 0x100c5049240441541501140440000000000) :=
(br 98
closed0_53
closed0_55)

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000001000000000001, 0x100c5049240441141501140440000000000) :=
(br 82
(k 5 15 0x4f41e82ac9e9074e44094712e0f432b5251438c384a717e31841d393b2628a098918a5c91d)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000001000000000001, 0xc5049240441141501140440000000000) :=
(br 136
(k 4 11 0x2cc5f8a502cc675cc518651ae42c928a55d4c5)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000001000000000001, 0xc5049240441141501140040000000000) :=
(br 46
(k 3 6 0x5543b89b082538a5)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000001000000000001, 0xc5049240041141501140040000000000) :=
(br 94
(k 5 12 0xf48595d09b10e24c418438730fea28ed1aa318678af0feb591308327a0fe4f41d50431511)
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x200000000000000000000000001210004008000400080001000000000001, 0x4000c5049250041153501142040000000000) :=
(br 77
(k 5 9 0x7094728a26e4450b2723dc2e4ed0b90be2fc6887715c4e4db)
(k 5 9 0x7703b996af8db15e23c172928bd1fc2fc6585727a384598478771d41665d94719d0b))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x200000000000000000000000001210004008000400080001000000000001, 0xc5049250041153501142040000000000) :=
(br 142
(k 3 4 0x1723443f83d)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x200000000000000000000000001210004008000400080001000000000001, 0xc5049240041153501142040000000000) :=
(br 100
(k 0 0 0x0)
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x200000000000000000000000001210004008000400080001000000000001, 0xc5049240041153501140040000000000) :=
(br 49
(k 4 9 0x4f52f22e354518b92ec3388f)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x200000000000000000000000001210004008000420000001000000000001, 0xc5049240841153d81140040000000000) :=
(br 151
(k 4 6 0xed09e0f6408770751fc5049c91119238507)
(k 5 13 0x949c91105f0ce0946d99624232492941272192ae8cb28a2ec2e46741c2e8a3))

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x200000000000000000000000001210004008000420000001000000000001, 0xc5049240041153d81140040000000000) :=
(br 95
(k 3 4 0x3125143f8c9)
closed0_65)

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000001000000000001, 0xc5049240041153d81140040000000000) :=
(br 77
closed0_66
(k 5 10 0x18ca78cb18a1a27088b8c90ea3f9450c9354494af9272221dc628a31968e85d))

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000001000000000001, 0xc5049240041153581140040000000000) :=
(br 71
(k 5 10 0x7089b19c6a8598c54e40baa392718a4e43d0b62fc3141e8a30ba4b869)
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000001000000000001, 0xc5049240041153501140040000000000) :=
(br 67
closed0_64
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000001000000000001, 0xc5049240041151501140040000000000) :=
(br 73
(k 5 9 0x10b1391aa7091d17228c88834447a3613619c47a0e444518479723a869)
closed0_69)

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000001000000000001, 0xc5049240041151501140040000000000) :=
(br 82
closed0_70
(k 5 8 0x18c498b314612628c8ba1628608e4791726c50c498bf09b10625c7b0ce3284d))

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x200000000000000040000000001210004008000000500000000000000001, 0xc5449240041041001141050000000000) :=
(br 125
(k 3 6 0x4f54130258453881)
(k 5 12 0x318591d411f355231725646da821232f4aa89914e708390ca204302568e106717636ca718a4e4a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x200000000000000040000000001210004008000000500000000000000001, 0xc5449240041041001141040000000000) :=
(br 40
(k 0 0 0x0)
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x200000000000000040000000001210004008000000500000000000000001, 0xc5449240041041001041040000000000) :=
(br 56
(k 1 1 0xc5)
closed0_73)

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x200000000000000040000000001210004008000000500000000000000001, 0xc5049240041041001041040000000000) :=
(br 118
(k 5 8 0x164b089917231414a5640d1c40ccaaa52a824f4909022721d451)
closed0_74)

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x200000000000000000000000001210004008000000500000000000000001, 0x400000040000c5049240041441011141040000000000) :=
(br 50
(k 3 6 0x2f45c8871d46a851)
(k 5 15 0x314411d46a8314411c2354a48ed5541ce4bc838db1322e4338ea3853d0ed4e45e8568d55348e851))

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x200000000000000000000000001210004008000000500000000000000001, 0x400000000000c5049240041441011141040000000000) :=
(br 146
(k 2 2 0x5e8ad)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x200000000000000000000000001210004008000000500000000000000001, 0x400000000000c5049240041441011041040000000000) :=
(br 56
(k 2 3 0x1aa58429)
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x200000000000000000000000001210004008000000500000000000000001, 0x400000000000c5049240041441001041040000000000) :=
(br 64
(k 1 1 0x83)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x200000000000000000000000001210004008000000500000000000000001, 0x400000000000c5049240041041001041040000000000) :=
(br 82
(k 5 14 0x47c919da44c8b8591f638541242aa833a7a08b95f604ac9a12047d9914743b539)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x200000000000000000000000001210004008000000500000000000000001, 0xc5049240041041001041040000000000) :=
(br 174
closed0_75
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000000000000001, 0x20c5059244041041401141040040000000) :=
(br 63
(k 5 10 0x268fb27a4089f0ba194338619a20929a54849e95a354bb)
(k 5 9 0x810ce3447185f976146938344408e324e2ec5b0ca2ac9b))

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000000000000001, 0x20c5059244041041401141040000000000) :=
(br 30
(k 4 8 0x358bf57c9388713d3445e899)
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000000000000001, 0xc5059244041041401141040000000000) :=
(br 133
(k 5 8 0x12522e47c13d5d55550447c30c4f8fe908d1090a364bc4c8d551c30c53933062164bb)
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000000000000001, 0xc5059240041041401141040000000000) :=
(br 98
(k 0 0 0x0)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000000000000001, 0xc5049240041041401141040000000000) :=
(br 112
(k 4 6 0x9950428c6aa5a484558d1)
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000000000000001, 0xc5049240041041401041040000000000) :=
(br 56
(k 5 10 0x4e45586513d30a2ec6a9550a4c88339a2484554908d113742cc3)
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200000000000000000000000001210004408000000100000000000000001, 0xc5049344041441401141040000000000) :=
(br 50
(k 4 8 0x10e3b46d85d17e2ec51831)
(k 5 10 0xe648c2e92d09f0be408312b47087090b10221c4d8438811c25d8ab0a23a84d))

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200000000000000000000000001210004408000000100000000000000001, 0xc5049340041441401141040000000000) :=
(br 98
(k 0 0 0x0)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200000000000000000000000001210004408000000100000000000000001, 0xc5049340041441401041040000000000) :=
(br 56
(k 2 2 0x1692d)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100004000000000001, 0x440000c5049740045451401141044001000000) :=
(br 101
(k 2 3 0x2ba0f4bd)
(k 5 9 0x730e114e3146715625c23a535210ba518ba82e4a34847083d14e8d805f084c54846183d1c229c8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100004000000000001, 0x440000c5049740045451401141044000000000) :=
(br 24
(k 2 2 0x31521)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100004000000000001, 0x40000c5049740045451401141044000000000) :=
(br 150
(k 3 4 0x65907242107484b9)
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100004000000000001, 0x40000c5049740045441401141044000000000) :=
(br 76
(k 1 1 0xe1)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100004000000000001, 0xc5049740045441401141044000000000) :=
(br 146
(k 0 0 0x0)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100004000000000001, 0xc5049740045441401041044000000000) :=
(br 56
(k 0 0 0x0)
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100400000000000001, 0xc5049740045441491145044000000000) :=
(br 77
(k 5 9 0xce46c658a30a087b41c658a314e9783989714647899)
(k 5 10 0x494a192d0623852105198a18c5e8970628a3132708b919c411211c23982e4410c51cc6ba161862e451))

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100400000000000001, 0xc5049740045441411145044000000000) :=
(br 67
(k 3 5 0x4d8af08249423cbd)
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100400000000000001, 0xc5049740045441411045044000000000) :=
(br 56
(k 3 6 0x28c4d8cf18a13661829)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100400000000000001, 0xc5049740045441401045044000000000) :=
(br 64
(k 0 0 0x0)
closed0_99)

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000000000000001, 0xc5049740045441401045044000000000) :=
(br 58
closed0_100
(k 4 7 0x2420bd2bc1e8e11744c871))

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000000000000001, 0xc5049740045441401041044000000000) :=
(br 50
closed0_96
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000000000000001, 0xc5049740045441401041040000000000) :=
(br 38
(k 4 9 0x12e704388eaba955484408e1)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000000000000001, 0xc5049740041441401041040000000000) :=
(br 86
(k 5 10 0x671021cc19c5d89724e35c618af11c50c2bc9f12e38839)
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000000000000001, 0xc5049340041441401041040000000000) :=
(br 106
closed0_90
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000000000000001, 0xc5049240041441401041040000000000) :=
(br 104
(k 2 2 0x5d433c75)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000000000000001, 0xc5049240041041401041040000000000) :=
(br 82
closed0_87
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200000000000000040000000001210004008000000400000000000000001, 0xc5449250041041111141040010000000) :=
(br 20
(k 4 8 0xc50a38ea3146da860ec5f905)
(k 5 13 0xa19110d242d411d46293201d44196646c559133149914a709310b9132288fb))

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200000000000000040000000001210004008000000400000000000000001, 0xc5449250041041111041040010000000) :=
(br 56
(k 1 1 0x19d)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x200000000000000040000000001210004008000000400000000000000001, 0xc5449240041041111041040010000000) :=
(br 100
(k 4 9 0x444a0b6a45cac8d50e220845)
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x200000000000000040000000001210004008000000400000000000000001, 0xc5449240041041111041040000000000) :=
(br 28
(k 0 0 0x0)
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x200000000000000040000000001210004008000000400000000000000001, 0xc5449240041041101041040000000000) :=
(br 64
(k 3 5 0x4c5110e6384a5)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x200000000000000040000000001210004008000000400000000000000001, 0xc5049240041041101041040000000000) :=
(br 118
(k 5 15 0x5c9392924c45299524235448498902071222528b31064e46487511e3985288f1aa1c4690a219462899)
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400001000000c5449250041041111141054010100000) :=
(br 158
(k 5 12 0x2224e4aa91f25e51cc517a106475251432b42647085e8ad2422e48f0991c2aa8a529c444fb)
(k 5 13 0x4949c852499384908282444a4aaa474a69a124a4c8bd2422e475))

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400001000000c5449250041041111141054010000000) :=
(br 20
(k 2 3 0x14a9e875)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400001000000c5449250041041111141054000000000) :=
(br 28
(k 0 0 0x0)
closed0_115)

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400001000000c5449250041041111141050000000000) :=
(br 38
(k 2 3 0x10456875)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400000000000c5449250041041111141050000000000) :=
(br 152
(k 2 2 0xaa8c5)
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400000000000c5449250041041111141040000000000) :=
(br 40
(k 3 5 0x7d8992e4348e1)
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400000000000c5449240041041111141040000000000) :=
(br 100
(k 4 7 0x26224a444568d51046784c53319e445a1)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400000000000c5449240041041111041040000000000) :=
(br 56
(k 1 1 0xaf)
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400000000000c5449240041041101041040000000000) :=
(br 64
(k 3 5 0xaa8591461c4a5)
closed0_121)

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0x400000000000c5049240041041101041040000000000) :=
(br 118
(k 5 13 0x99aaa8fa8256446c9391f17283911272071294209214f450488a920e2b08a498a11731499)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000000000000001, 0xc5049240041041101041040000000000) :=
(br 174
closed0_113
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000001000001, 0x400000c5449240145041511041050004000000) :=
(br 170
(k 5 12 0x5b0fe42ca681524a414a08528ea354168888b320a2fd49)
(k 4 11 0x4ec9288313e5348e9612824145d0d528229475))

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000001000001, 0x400000c5449240145041511041050000000000) :=
(br 26
(k 3 6 0x5299117a2fcb0841)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000001000001, 0x400000c5449240045041511041050000000000) :=
(br 92
(k 0 0 0x0)
closed0_126)

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000001000001, 0x400000c5449240041041511041050000000000) :=
(br 86
(k 0 0 0x0)
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000000000001, 0x400000c5449240041041511441050001010000) :=
(br 98
(k 5 9 0xbf08217a1ec570d219427a42c5d0ca226208b314aba82947b0a51fc294ae91e2aa2722e906474e1)
(k 3 5 0x194678414444e4e1))

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000000000001, 0x400000c5449240041041511041050001010000) :=
(br 58
(k 5 11 0x45c918b30574b315e5d5493545291d3845c81944d9175d4ae89b8b319e42c1dcc510511)
closed0_129)

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000000000001, 0x400000c5449240041041511041050001000000) :=
(br 16
(k 3 4 0x3a869314644a5)
closed0_130)

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000000000001, 0x400000c5449240041041511041050000000000) :=
(br 24
closed0_128
closed0_131)

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000000000001, 0x400000c5449240041041501041050000000000) :=
(br 64
(k 5 13 0xa52223840b21742995a20c1aa1a85312c1689b07a2948886a96150475)
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000000000001, 0x400000c5449240041041501041040000000000) :=
(br 40
(k 1 1 0x65)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000000000001, 0x400000c5049240041041501041040000000000) :=
(br 118
(k 5 10 0x6d8ea1745e8652ba52429485aea29a9b83547510e29481)
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000000000000000001, 0xc5049240041041501041040000000000) :=
(br 150
(k 4 9 0xf6538cf24a222418ad0524d5384595111d476881)
closed0_135)

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x200000000000000000000000003210004008000400000000000000000001, 0xc5059344441051d81041040000000000) :=
(br 63
(k 5 7 0xf62e46a88107515a29c618889050eaae93605d2b49f)
(k 5 8 0xea4d83a9470ad2764143a93e05716c5589726c14e4f8ad38c81))

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x200000000000000000000000003210004008000400000000000000000001, 0xc5059244441051d81041040000000000) :=
(br 104
(k 2 3 0x1d42e8bf)
closed0_137)

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x200000000000000000000000003210004008000400000000000000000001, 0xc5059244441051581041040000000000) :=
(br 71
(k 5 8 0x4bcbfa664ec1945f89f25a1cd5f0618654cc3f87313636c67)
closed0_138)

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x200000000000000000000000003210004008000400000000000000000001, 0xc5059244441051501041040000000000) :=
(br 67
(k 4 9 0x2229e92520468868a6e28665c68a8e28e2b8db)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x200000000000000000000000001210004008000420000000000000000001, 0x20c5059244441051501041040000000000) :=
(br 93
(k 5 9 0x4c5792043880d82914e3a826239d1124a29c569029e865)
(k 5 11 0x1050ea23c21c649051b63f89f02b90732250c5b0ba1a43283f9567b84b82e5751a23f85f897204a7))

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x200000000000000000000000001210004008000400080000000000000001, 0x20c5059244441071501043040000000000) :=
(br 63
(k 5 11 0x194d12223547681c43aabe3b4d08db1aaae83d0ba0ad07a355252b22cc81)
(k 4 8 0xae36c4b8888cb09a3ec64976a18af))

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x200000000000000000000000001210004008000400080000000000000001, 0x20c5059244441071501041040000000000) :=
(br 49
(k 4 8 0xd11c43f85d08f24e1fc658d11ee408c9)
closed0_142)

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000000000000001, 0x20c5059244441071581041040000000000) :=
(br 71
(k 5 10 0x172a192d03f8a32043a95a194388829431b615a1946891157c57a8e0e24f939)
(k 5 10 0x768c30178ad0ca538e31fc29c568348810be0ec358650ad2e47f0d115a3242b4688c90ea32d5d1c497))

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000000000000001, 0x20c5059244441071501041040000000000) :=
(br 67
closed0_143
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000000000000001, 0x20c5059244441051501041040000000000) :=
(br 77
closed0_141
closed0_145)

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000000000000001, 0xc5059244441051501041040000000000) :=
(br 133
closed0_140
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000100000000000001, 0x400000c5059244441471521041040000000000) :=
(br 133
(k 4 7 0x12e3a8651a210e714a08450caae8d5)
(k 5 7 0x1921da4f83445c99125c5e4768a327d270651aa18c3b45190e0ed0caba9ce4f543))

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000100000000000001, 0x400000c5059244441471501041040000000000) :=
(br 65
(k 3 6 0x3245c8a31560f43549f)
closed0_148)

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000100000000000001, 0x400000c5059244441451501041040000000000) :=
(br 77
(k 4 6 0xc31d40e9250ca0ea4f55d)
closed0_149)

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000100000000000001, 0xc5059244441451501041040000000000) :=
(br 150
(k 3 5 0x3a8651a21cea08d5)
closed0_150)

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x200000000000000000000000001210004008004000010000000000000001, 0x400000c5059244441451501141040000000000) :=
(br 77
(k 5 9 0x1aa1ee3a93d14e49421c648a706a3542293d0d545d5d)
(k 5 9 0x8f1764f4768bf1561aa27d2708711e39c9ea8607527c9e84f9252be438479da3550b))

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x200000000000000000000000001210004008004000010000000000000001, 0xc5059244441451501141040000000000) :=
(br 150
(k 4 8 0x9e1aaa08871310e4751432aa9e84f89a0ea35527)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000000000000001, 0x400020c5059244441451511151040000000000) :=
(br 174
(k 5 11 0x1433441ce26c689922e49284d1046a9491551aa48541)
(k 5 7 0x1fc671aa3b4c904393623c9897214e28c8f88f12127d43))

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000000000000001, 0x20c5059244441451511151040000000000) :=
(br 150
(k 3 6 0x27c9783126c3188f)
closed0_154)

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000000000000001, 0xc5059244441451511151040000000000) :=
(br 133
(k 3 4 0x2e4768c9098aea1dc97)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000000000000001, 0xc5059244441451511141040000000000) :=
(br 52
(k 3 7 0x282574d08d520a3b441)
closed0_156)

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000000000000001, 0xc5059244441451501141040000000000) :=
(br 64
closed0_153
closed0_157)

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000000000000001, 0xc5059244441451501041040000000000) :=
(br 56
closed0_151
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000000000000000001, 0xc5059244441451501041040000000000) :=
(br 86
closed0_159
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000000000000000001, 0xc5049240041041001040040000000000) :=
(br 48
(br 68
closed0_14
(br 80
closed0_34
(br 70
closed0_45
(br 56
closed0_51
(br 76
closed0_60
closed0_71)))))
(br 68
(br 70
closed0_81
closed0_107)
(br 70
closed0_124
(br 76
closed0_136
(br 98
(k 4 8 0x4446511e108310e2164b9)
(br 94
(k 4 9 0x8f0fe0a32ca3b4a084d87f1d447972528e1)
(br 112
(k 3 7 0x27a4b481272174c8865)
(br 82
closed0_147
closed0_160))))))))

set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000000000001210004008000400101000000000000001, 0x400000000c5049242041140000141040000100000) :=
(br 112
(k 2 3 0x5d49b93d)
(k 5 10 0x768c524a2b446c658ad1da3147d8aa95f2162b52d04a1887687d86a8650ba3fa721464b4538fb5c491))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000000000001210004008000400101000000000000001, 0x400000000c5049242041140000141040000000000) :=
(br 20
(k 2 3 0x2ecc293d)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000000000001210004008000400101000000000000001, 0x400000000c5049242041140000041040000000000) :=
(br 56
(k 4 7 0xad0314bb194290bab8891)
closed1_1)

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000000000001210004008000400101000000000000001, 0x400000000c5049240041140000041040000000000) :=
(br 97
(k 4 6 0x11f0d60e24852706b20e49c9b11b1aa85981)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000000000001210004008000400101000000000000001, 0x400000000c5049240041140000040040000000000) :=
(br 48
(k 4 8 0x1650ce9769c9852aa3849091d)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000000000001210004008000400101000000000000001, 0x400000000c5049240041040000040040000000000) :=
(br 80
(k 3 7 0x13d1745699641c96925)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000000000001210004008000400101000000000000001, 0xc5049240041040000040040000000000) :=
(br 162
(k 5 11 0x57c6290713e5647b14213e17e48444c9f45c918b8a5e244cb2160c26a89193d236484e1)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000000000001210004008000000101000000000000001, 0xc5049344041540000040040000000000) :=
(br 86
(k 5 12 0x1f61c52336a24625a5549b8871747687111a604b09aa13d3b47d92d24617450d272aa49475)
(k 5 13 0x1c22447528a194194671da12f20e3a8ed23c24a57a360ca27c4692625c1743a89132c3ecd5))

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000000000001210004008000000101000000000000001, 0xc5049244041540000040040000000000) :=
(br 104
(k 5 10 0xa313613629d2d27a2fc578ba196574708ea1460ea4d84d15e49945)
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000000000001210004008000000101000000000000001, 0xc5049244041440000040040000000000) :=
(br 80
(k 5 11 0x6d848c498c638450c7096110e2e84d0e116427c6daaa2d62f4aca4a26c75)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000000000001210004008000000101000000000000001, 0xc5049240041440000040040000000000) :=
(br 98
(k 5 10 0x308f62344d8bf28c508cf0cf2463b45e95e1c23545191f0e62fc3b48f94948c93)
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000000000001210004008000000101000000000000001, 0xc5049240041040000040040000000000) :=
(br 82
closed1_6
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x20000000000000000004000000121000400c000000001000000000000001, 0x800004000c5049240061440100044040000000000) :=
(br 95
(k 3 5 0x264a718438931)
(k 5 12 0x26cbb24a35ca705d0670e2498db2841251ee4f45eac22848d92f0425393211719e508db1ee1ec83))

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x20000000000000000004000000121000400c000000001000000000000001, 0x800004000c5049240061440100040040000000000) :=
(br 50
(k 2 2 0x46d61)
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x20000000000000000004000000121000400c000000001000000000000001, 0x800004000c5049240061040100040040000000000) :=
(br 82
(k 5 12 0x33a3846a8ba0744692e26c49870ad24c41421c50726232c6a84987126539)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x20000000000000000004000000121000400c000000001000000000000001, 0x4000c5049240061040100040040000000000) :=
(br 163
(k 5 9 0x9891327a0be2ec4d8d523c4f55f1372624cc91a9e11b29ccf1212464c52f)
closed1_14)

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x20000000000000000004000000121000400c000000001000000000000001, 0xc5049240061040100040040000000000) :=
(br 142
(k 4 11 0x13925e48c8d94eb084c8bd28436d252e229458521)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x20000000000000000004000000121000400c000000001000000000000001, 0xc5049240041040100040040000000000) :=
(br 89
(k 5 11 0xbf3365649ba2e1c22652307b1f648c9ba7642c6787085923a26883)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x20000000000000000000000000121000400c000100001000000000000001, 0x400000000c5049240041040100040040000000000) :=
(br 73
(k 5 9 0x8fa7211e9784d89714a8d82724f55d61c4b91d41c41841d5d29247523)
(k 5 10 0x41da52421c414a4c87111e28c5d9b611e4bc3891f04a858ac8256d40ea2f48e94e2bccf))

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x20000000000000000000000000121000400c000010001000000000000001, 0x401000000c5049240041540100140040000000000) :=
(br 112
(k 5 8 0x9b9552ca4148f851c49a2e1053d23a0ea23648d61322474b3)
(k 5 8 0x28e3ec2d88314624a59856d2317a51c51c53a7aae91d))

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0x401000000c5049240069550100140040000000000) :=
(br 95
(k 2 2 0x28c47521)
(k 5 15 0x9c91d41c5d9c24946b84f48295522635c2f8cf242474e10e638ca31aa0e124c0fc8d8ed29c9b))

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0x401000000c5049240061550100140040000000000) :=
(br 87
(k 3 4 0x9e92548575)
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0x401000000c5049240041550100140040000000000) :=
(br 89
(k 4 9 0x11f27a3da7224c9081f6b09491d42c8933546791d)
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0x401000000c5049240041540100140040000000000) :=
(br 76
closed1_19
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0x401000000c5049240041140100140040000000000) :=
(br 82
(k 5 13 0x8291b04a05941c8f93d0cad48cb1aa9c8993220931760c4128b29091d)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0x400000000c5049240041140100140040000000000) :=
(br 152
(k 5 10 0x126538b315e17e554a38bb1ae26ca30db2c65551b051aba0c4579da0929231ec518bf1764d83a92e24ca5)
closed1_24)

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0x400000000c5049240041140100040040000000000) :=
(br 56
(k 5 10 0x9911a9c9310930b23996124220c264d709c8d7234af)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0x400000000c5049240041040100040040000000000) :=
(br 80
closed1_18
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000001000000000000001, 0xc5049240041040100040040000000000) :=
(br 162
closed1_17
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x200000000000000000000000001210404008000000401000000000000001, 0x400000000c5049244041050100040040000000000) :=
(br 71
(k 0 0 0x0)
(k 5 10 0x2946a86a8a54449882aa889312420c20c53d2947109e95d294649021aa1aaae91d0e24880b25d82529445))

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x200000000000000000000000001210404008000400001000000000000001, 0x400000000c5049244041070500140040000000000) :=
(br 44
(k 4 11 0x19c9c9110946a922484498970c212e24481)
(k 5 8 0x1221ac632aa47d910fe2222b42444987f50c2b45f89749d31))

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x200000000000000000000000001210404008000400001000000000000001, 0x400000000c5049244041070500040040000000000) :=
(br 56
(k 5 11 0x1312421142c92e121222094bf2ea2b4870bb4b42b4910968ca498c3)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x200000000000000000000000001210404008000400001000000000000001, 0x400000000c5049244041050500040040000000000) :=
(br 77
(k 5 9 0x2be475114f4d482b4714dc25a389750ea8388103f94f4cd31)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x200000000000000000000000001210404008000000001000000000000001, 0x400000000c5049244041450500040040404000000) :=
(br 170
(k 4 8 0x13113130a50c888889392e2244c89aa1c4ad)
(k 5 10 0x22238939354c891d2924c425a6a92212323a444909312b481))

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x200000000000000000000000001210404008000000001000000000000001, 0x400000000c5049244041450500040040400000000) :=
(br 26
(k 4 6 0x889913546049e8c32e2ba931)
closed1_33)

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x200000000000000000000000001210404008000000001000000000000001, 0x400000000c5049244041450500040040000000000) :=
(br 34
(k 0 0 0x0)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x200000000000000000000000001210404008000000001000000000000001, 0x400000000c5049244041050500040040000000000) :=
(br 82
closed1_32
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x200000000000000000000000001210404008000000001000000000000001, 0x400000000c5049244041050100040040000000000) :=
(br 70
closed1_29
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x200000000000000000000000001210404008000000001000000000000001, 0x400000000c5049244041040100040040000000000) :=
(br 76
(k 5 15 0x2945686a8a50e21aa29438ae2488350a2184c086441a94a8886a87123c29446aaa1d4a4881)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x200000000000000000000000001210404008000000001000000000000001, 0xc5049244041040100040040000000000) :=
(br 162
(k 4 13 0x2be244711025d490996528c91aa23c83899)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x200000000000000000040000001210004008000400001000000000000001, 0xc5449244041040100040040000000000) :=
(br 152
(k 3 6 0x25c4889b26627ccb)
(k 5 14 0x24a338592846491d1025c490826c26ccb092a724c91d0911767092128429c5917e1c53d1aa27ab2839))

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x200000000000000000040000001210004008000000001000000000000001, 0x4000000000000c5449244041440100044040000000000) :=
(br 158
(k 5 11 0x30c838cf1961260946794329c08f2ec498cf09328e8588a04a5397a2fc598d1)
(k 4 11 0x1369c91d19e1431fc8597a508bf192204598d5))

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x200000000000000000040000001210004008000000001000000000000001, 0x4000000000000c5449244041440100040040000000000) :=
(br 50
(k 0 0 0x0)
closed1_41)

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x200000000000000000040000001210004008000000001000000000000001, 0xc5449244041440100040040000000000) :=
(br 178
(k 2 2 0x328d1)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x200000000000000000040000001210004008000000001000000000000001, 0xc5449244041040100040040000000000) :=
(br 82
closed1_40
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x200000000000000000004040001210004008000400001000000000000001, 0x401014000c5449244041062100040040000000000) :=
(br 67
(k 4 9 0x4bc9390b28e54c2845fabe4dc57899)
(k 5 11 0x53c5f8c61ec4c8c329c384b30e11c64443895e04c8e2164911c251839))

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x200000000000000000004040001210004008000400001000000000000001, 0x401014000c5449244041060100040040000000000) :=
(br 73
(k 3 6 0x388111ce244508e1)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x200000000000000000004040001210004008000400001000000000000001, 0x401014000c5449244041040100040040000000000) :=
(br 77
(k 4 9 0x2ec712721d4718a704f284708bf)
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x200000000000000000004000001210004008000500001000000000000001, 0x401414000c5449244041040100040040000000000) :=
(br 101
(k 4 7 0x2ba45c3192525e2bc13c9b)
(k 5 9 0x4e4be888a6e2bc444af85d8252ea4da5e22239caf8568994bc166388ce26d431c218624d07))

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x200000000000000000004000001210004008000400001000000000000001, 0x401414000c5449244041140100040040000000000) :=
(br 56
(k 4 7 0x159071aba5d44bd0b12688969)
(k 5 10 0x4e4644708c891a0a3384c888128e2b5750e12fa128b209912f165244aaaba26cbab2218411))

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x200000000000000000004000001210004008000400001000000000000001, 0x401414000c5449244041040100040040000000000) :=
(br 80
closed1_48
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x200000000000000000004000001210004008000400001000000000000001, 0x401014000c5449244041040100040040000000000) :=
(br 150
closed1_47
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x200000000000000000004000001210004008000400001000000000000001, 0x401004000c5449244041040100040040000000000) :=
(br 144
(k 5 11 0x1ec5eabe15d5d2aa5f43ec618712b43a8569750ea50857d893825f4aa8a13525a547)
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x200000000000000000004000001210004008000400001000000000000001, 0x400004000c5449244041040100040040000000000) :=
(br 152
(k 4 7 0x25e28e1fc97a8649c53c8fa662fa28caf)
closed1_52)

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x200000000000000000004000001210004008000400001000000000000001, 0x400000000c5449244041040100040040000000000) :=
(br 142
(k 4 10 0x1912425f405d644909422348891f35257d75)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x200000000000000000004040001210004008000000001000000000000001, 0x4040400000000c5449344041440100040040000000000) :=
(br 146
(k 5 9 0x2ea21649c908af5acac97a3224449908117a24e4856b2222bcc3)
(k 5 11 0x16b284a18812164444d85e8cf21c1c2509261c2618a189b2222b499))

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x200000000000000000004040001210004008000000001000000000000001, 0x40400000000c5449344041440100040040000000000) :=
(br 178
(k 0 0 0x0)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x200000000000000000004040001210004008000000001000000000000001, 0x40400000000c5449244041440100040040000000000) :=
(br 104
(k 2 2 0x568e7)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x200000000000000000004000001210004008000010001000000000000001, 0x1000004040400400008c5459244041441100040040000000000) :=
(br 174
(k 5 9 0x1056240e8624a112f276929952ea2356112527288871)
(k 5 11 0x1c4266888713124e45fa4a14e52412caf94d1964444d9422348585091f3124e4be8e349575))

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000000000000000004000001210004008000010001000000000000001, 0x1000004040400400008c5459244041440100040040000000000) :=
(br 72
(k 0 0 0x0)
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000000000000000004000001210004008000010001000000000000001, 0x4040400400008c5459244041440100040040000000000) :=
(br 200
(k 3 4 0x15d2ea44438d7d)
closed1_59)

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000000000000000004000001210004008000010001000000000000001, 0x4040400400008c5449244041440100040040000000000) :=
(br 112
(k 3 4 0xb086589b5d475)
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000000000000000004000001210004008000010001000000000000001, 0x4040400400000c5449244041440100040040000000000) :=
(br 131
(k 3 6 0x9d927186174408a1)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000000000000000004000001210004008000010001000000000000001, 0x40400400000c5449244041440100040040000000000) :=
(br 178
(k 0 0 0x0)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000000000000000004000001210004008400000001000000000000001, 0x4040400400004c5449244049450100044040000000000) :=
(br 146
(k 5 12 0x42ca696110e484468bf2ea1289704b24e47c1c825a163dcb0aba04a234a7)
(k 4 8 0x7f2163844693113114638497a8e14288893))

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000000000000000004000001210004008400000001000000000000001, 0x4040400400000c5449244049450100044040000000000) :=
(br 130
(k 3 7 0x4a1345685d12650931)
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000000000000000004000001210004008400000001000000000000001, 0x4040400400000c5449244041450100044040000000000) :=
(br 87
(k 4 9 0x468539250c2444708935d422905)
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000000000000000004000001210004008400000001000000000000001, 0x4040400400000c5449244041450100040040000000000) :=
(br 50
(k 3 4 0x16116b22292905)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000000000000000004000001210004008400000001000000000000001, 0x40400400000c5449244041450100040040000000000) :=
(br 178
(k 1 1 0x15d)
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x4040400440000c5449246441450100044040400000000) :=
(br 130
(k 5 8 0x4389323e5098708d10e6244c4e72b465824c8f8e72855d)
(k 4 9 0x344908531021fc7d90b33c24c2cce119626ca1))

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x4040400400000c5449246441450100044040400000000) :=
(br 146
(k 3 6 0x8884f10255c828a1)
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x4040400400000c5449244441450100044040400000000) :=
(br 97
(k 5 7 0x1368384d95a42c272508d12ba8281ecae97626e5650b0b30fe54c4d94e92911)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x4040400400000c5449244441450100044040000000000) :=
(br 34
(k 2 3 0x16628d5d)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x4040400400000c5449244441450100040040000000000) :=
(br 50
(k 4 9 0x26226c85887242614a188583b1ce92905)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x40400400000c5449244441450100040040000000000) :=
(br 178
(k 2 2 0x32c75)
closed1_73)

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x40400400000c5449244041450100040040000000000) :=
(br 94
closed1_68
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x40400400000c5449244041440100040040000000000) :=
(br 76
closed1_63
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x40400000000c5449244041440100040040000000000) :=
(br 150
closed1_57
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x200000000000000000004000001210004008000000001000000000000001, 0x400000000c5449244041440100040040000000000) :=
(br 170
(k 5 12 0x8145c83893146474a111a23e2164446594e2bc4d88895a2443d9321c21fc6890b30c75)
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000000000000001, 0x1000000000441000020c5459244041040500140040010000000) :=
(br 178
(k 2 3 0x444309a9)
(k 5 10 0x9c921222324a3aba704b896915923a4e44d8490fe1421644d84923e9284bd4304a1fc4d9a96d475))

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000000000000001, 0x1000000000441000020c5459244041040500140040000000000) :=
(br 28
(k 0 0 0x0)
closed1_79)

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000000000000001, 0x441000020c5459244041040500140040000000000) :=
(br 200
(k 3 5 0x13b2661fc4d839)
closed1_80)

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000000000000001, 0x440000020c5459244041040500140040000000000) :=
(br 152
(k 4 7 0x17e27d431261b628c978bf26c3f8ad)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000000000000001, 0x440000000c5459244041040500140040000000000) :=
(br 133
(k 4 7 0x7195305faca5753123e0b226c5f991262a1937)
closed1_82)

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000000000000001, 0x440000000c5459244041040500040040000000000) :=
(br 56
(k 4 9 0x2297e2ec61822e4ed71216444a3aba55461)
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000000000000001, 0x440000000c5449244041040500040040000000000) :=
(br 112
(k 5 11 0x2ba0590ba125a11323a96508f96525a9c8d5242aa8b295d6741c991)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000000000000001, 0x440000000c5449244041040100040040000000000) :=
(br 70
(k 2 2 0x4d91d)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x200000000000000400000000001210004008000000001000000000000001, 0x440000000c5449244041440100040040000000000) :=
(br 104
(k 5 10 0x14e14e1c457a5a4145d0a71d44b8354928a71d42693619221cbf)
(k 5 11 0x988810ba3540c21d4a315e4c8488a71c25e8444168d50ca488e10b23524084c8e21352d))

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x200004000000000000000000001210004008000000401400000000000001, 0x4000440000000c5459244041451100040040000000000) :=
(br 48
(k 3 7 0x1aa5d53924a2f43388f)
(k 5 12 0x5d53123a41429c889550ce41c478d515aa1838c5d9923dc9b0ad1aa2469985742c3448291d2864c527))

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x200004000000000000000000001210004008000000401400000000000001, 0x4000440000000c5449244041451100040040000000000) :=
(br 112
(k 0 0 0x0)
closed1_88)

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x200004000000000000000000001210004008000000401400000000000001, 0x4000440000000c5449244041450100040040000000000) :=
(br 72
(k 3 5 0xc4828c6a992ae8bd)
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x200004000000000000000000001210004008000000401400000000000001, 0x4000440000000c5449244041440100040040000000000) :=
(br 76
(k 2 2 0x208ad)
closed1_90)

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x200004000000000000000000001210004008000000001400000000000001, 0x4000440000100c5449244441551500040040000000000) :=
(br 133
(k 3 6 0x24662d2126e4b449533)
(k 5 9 0xa728e204968a38811aa2ed6d071ac225e704c916120473a861612d250c3444d5d4ae8b08d24b527))

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200004000000000000000000001210004008000000001400000000000001, 0x4000440000000c5449244441551500040040000000000) :=
(br 136
(k 1 1 0x133)
closed1_92)

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200004000000000000000000001210004008000000001400000000000001, 0x4000440000000c5449244441451500040040000000000) :=
(br 80
(k 5 11 0x4bc8d90723a7092721604994632c4088f3848591124a09f19e4448f49ca7)
closed1_93)

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200004000000000000000000001210004008000000001400000000000001, 0x4000440000000c5449244041451500040040000000000) :=
(br 94
(k 4 9 0x5848885935228624c20c2388f0fe21c91a4a508e1)
closed1_94)

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x200004000000000000000000001210004008000000001400000000000001, 0x4000440000000c5449244041450500040040000000000) :=
(br 72
(k 5 9 0xae88125a28442d110578d13245089f26c344d515b21650c42d111c2aa905)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x200004000000000000000000001210004008000000001400000000000001, 0x4000440000000c5449244041440500040040000000000) :=
(br 76
(k 5 8 0x508a394d222a185091f38428412a3a15524a26ca14b42aa919471264450b)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x200004000000000000000000001210004008000000001400000000000001, 0x4000440000000c5449244041440100040040000000000) :=
(br 70
closed1_91
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001400000000000001, 0x40000000004000440004000c5449244041471500040040000000000) :=
(br 112
(k 4 6 0x17520e50d61065a3e968bd)
(k 5 8 0x444574ba887284574811921255d4ad8909492620b321d251fd4305d8a328527))

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001400000000000001, 0x40000000004000440004000c5449244041451500040040000000000) :=
(br 77
(k 5 9 0x12d12525a208f706194e4084f90524a30c3d8d5484888a1)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001400000000000001, 0x40000000004000440000000c5449244041451500040040000000000) :=
(br 142
(k 4 7 0x136508ad0a12c2565431592c238d255d444425)
closed1_100)

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001400000000000001, 0x40000000004000440000000c5449244041451100040040000000000) :=
(br 70
(k 5 10 0x1110c2354a482f5750bd094136a19232b2539114940c22b575474828e1)
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001400000000000001, 0x40000000004000440000000c5449244041450100040040000000000) :=
(br 72
(k 3 6 0x744a11926a498881)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001400000000000001, 0x40000000004000440000000c5449244041440100040040000000000) :=
(br 76
(k 5 11 0x578568b350c29c9b045ca719e38ca149c4682ea50c83ac25087b15e708912221af4943d8d51223852d)
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001400000000000001, 0x4000440000000c5449244041440100040040000000000) :=
(br 218
closed1_98
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001000000000000001, 0x4000440000000c5449244041440100440040000000000) :=
(br 174
(k 5 14 0x12528413633c71911584b68811c248423e42cc91ae23c9c8996a429d31234a4835)
(k 4 9 0x508ba2342165e89999238d25102354b6921))

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001000000000000001, 0x4000440000000c5449244041440100040040000000000) :=
(br 58
closed1_105
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001210004008000000001000000000000001, 0xc5049240041040000040040000000000) :=
(br 68
closed1_11
(br 98
closed1_28
(br 118
closed1_39
(br 162
closed1_44
(br 158
(br 82
closed1_54
closed1_78)
(br 82
closed1_86
(br 178
closed1_87
closed1_107)))))))

set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100000040000000001, 0xc504924004146a400040000000000000) :=
(br 79
(k 5 11 0x51102194a30c541ca286543a9461fc56a4a0b6478628ce18a2265188f15a97891)
(k 4 7 0x23c8f86501da423b44894136ca3))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100000040000000001, 0xc5049240041468400040000000000000) :=
(br 73
(k 2 2 0x3a8c5)
closed2_0)

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100000040000000001, 0xc5049240041460400040000000000000) :=
(br 75
(k 3 5 0x5692527c61893)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100000040000000001, 0xc5049240041440400040000000000000) :=
(br 77
(k 4 7 0xc50db1020f6388931223a8ed)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100000040000000001, 0xc5049240041440000040000000000000) :=
(br 70
(k 4 7 0x15a15a909451f6144408d1)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100000040000000001, 0xc5049240041040000040000000000000) :=
(br 82
(k 4 10 0x189811762041e86118115a338d10d107a3a917)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000000401210004008000400100000040000000001, 0xc5049244141042000040000000000000) :=
(br 81
(k 4 6 0x50c969475d450c9089b5544853d)
(k 5 10 0x12141c8f8fb10e27a4847691a32c46c3b471996a182e8a124a3449b0ad2424b527))

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000000000401210004008000400100000040000000001, 0xc5049240141042000040000000000000) :=
(br 98
(k 0 0 0x0)
closed2_6)

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000040000000001, 0x4000c5049240143162401040000000000000) :=
(br 97
(k 4 7 0x22e4dc6da162425052722611e44d07)
(k 5 12 0x2046a89104851710e194711aa2440d0d502d10e1d5711c2604291f6302314328e12425049e9472ea308d1))

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000040000000001, 0x4000c5049240141162401040000000000000) :=
(br 85
(k 5 11 0x2ba5148d8ed27a0bb5fd0704938427a568d524a1da96a4e1763a892933276514a093742c494c5)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000040000000001, 0x4000c5049240141162001040000000000000) :=
(br 70
(k 3 5 0xbb2424f4a38ad)
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000040000000001, 0x4000c5049240141142001040000000000000) :=
(br 77
(k 4 8 0x21c6895f0f6928689aa2823a8ab)
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000040000000001, 0x4000c5049240141042001040000000000000) :=
(br 80
(k 5 12 0x32a18c9d8db0fe26c438ab1763424f49095a145494ba87710e4845d1251a12b52d)
closed2_11)

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000040000000001, 0x4000c5049240141042000040000000000000) :=
(br 60
(k 4 8 0x174a12e2354708ed0c22422b471)
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000000000001210004008000400100000040000000001, 0xc5049240141042000040000000000000) :=
(br 142
closed2_7
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000000000001210004008004000100000040000000001, 0x20c5049340143562410040000000000000) :=
(br 163
(k 5 8 0x29a5046a828d212823ec504969aa39d430cf1861e4664b09aa24527)
(k 5 9 0xa48d50ed5c4a092225c484678fb27c28c6a88e92127a7692550c30c3c9232c20ed504b09aa49527))

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000000000001210004008004000100000040000000001, 0xc5049340143562410040000000000000) :=
(br 133
(k 5 9 0x1252361fc8b8d511b0be1fc3588f21cc306194649c9285184d0f23b4a08e24f8cf)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000040000000001, 0xc5049340143562410040000000000000) :=
(br 86
closed2_16
(k 4 10 0x49c7d8a323a4f8db2ea49467921))

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000040000000001, 0xc5049240143562410040000000000000) :=
(br 104
(k 3 5 0x3d887354328bf)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000040000000001, 0xc5049240143462410040000000000000) :=
(br 80
(k 5 12 0x46c70aaa33c9298624a36c7182b51b42c659430fe384870938ba24e42caa87f2b46d8e127ca28c5)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000040000000001, 0xc5049240143462010040000000000000) :=
(br 70
(k 5 12 0xba1d49288d8730f64945d92119e143236aa92101a654349da3ec3b47d9aa568d1)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000040000000001, 0xc5049240143442010040000000000000) :=
(br 77
(k 4 13 0x508390ca354628e72ec3d8db17e21c468ed)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000040000000001, 0xc5049240141442010040000000000000) :=
(br 85
(k 5 9 0x3186a863242244ed0a306138438869136628e71252461acd10928c528ca1)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100000040000000001, 0xc5049240141442000040000000000000) :=
(br 64
(k 4 8 0x670ea04f2da4b407ab0a8a2e9252ec1d4ab)
closed2_22)

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000800000040000000001, 0x400000000c5049640041040100144000000000000) :=
(br 60
(k 3 5 0x849092633cbd)
(k 5 12 0x4455519e4142e8858cf2f4ae9250888ce1cc3f8d218406d89627c49942384750752223080d08a528ed))

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000800000040000000001, 0x400000000c5049640041040100140000000000000) :=
(br 50
(k 0 0 0x0)
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000000040000000001, 0x400000000c5049640041042900140000000000000) :=
(br 65
(k 4 7 0x750ba2ec4f8db0bd19e518b9)
(k 5 11 0x2f42e47b0791745f9170a5384b08cf1560ba8f24743494a284b08ab26c3845c87b0ba28c9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000000040000000001, 0x400000000c5049640041040900140000000000000) :=
(br 73
(k 5 9 0x3c88e89f19e2fc8f9461a42221a4a106a194670cf13e2945d)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000000040000000001, 0x400000000c5049640041040100140000000000000) :=
(br 71
closed2_25
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000000040000000001, 0x400000000c5049640041040100040000000000000) :=
(br 56
(k 5 10 0x19c36c3d92e1e4a519e09894a14ca127c2e4830a52ac2ae508650f207520a034b914c93)
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000000040000000001, 0xc5049640041040100040000000000000) :=
(br 162
(k 5 10 0x2f43885e8e113e17a498715849280e24f9421e49294a3b4294b9)
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000000040000000001, 0xc5049240041040100040000000000000) :=
(br 106
(k 0 0 0x0)
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200000000000000000000000001210014008000000000000040000000001, 0xc50492440434c0100040000000000000) :=
(br 73
(k 3 5 0xa341c4f49691e414a1)
(k 5 12 0x5e95520a2cc04f204488ba30cba90709a2cc414479070ea46825ec491d084ba87f1460d4a684d2f4a1))

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200000000000000000000000001210014008000000000000040000000001, 0xc5049244043440100040000000000000) :=
(br 79
(k 0 0 0x0)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200000000000000000000000001210014008000000000000040000000001, 0xc5049244041440100040000000000000) :=
(br 85
(k 2 2 0x2f4414a1)
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200000000000000000000000001210014008000000000000040000000001, 0xc5049244041040100040000000000000) :=
(br 82
(k 4 8 0x3549e97513e5049085e8491a2504908ea0d14f52d)
closed2_34)

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400000040000000001, 0xc5059244041040900040404004000000) :=
(br 81
(k 5 12 0x3a8810c220c498cf0731061646b89b19c0ec4190e0bb19c6b8612862b8baa2227aaa81d4c91b62ac5f)
(k 5 8 0x290be10e222558bd19e2ae244a54f43441d4ab8ab17a2282f41c67))

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400000040000000001, 0xc5059244041040900040400004000000) :=
(br 38
(k 4 8 0x9b1c620caa9071269e861)
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400000040000000001, 0xc5059244041040100040400004000000) :=
(br 71
(k 5 13 0x2b44d8b914a21c5182f46795a2ec5c88a0fe2ecd11254443985691124a6b828c689613424155717a3a861)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400000040000000001, 0xc5059244041040100040400000000000) :=
(br 26
(k 5 9 0x8894a568568ce28c5e8568811762443b8568ce146aa8554ad444d1)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200000000000000000000000001210004008000100400000040000000001, 0xc5059244041040100040000000000000) :=
(br 46
(k 4 8 0xa319e2444786791714a1a4149612b53d)
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400400040000000001, 0x4c5059344141141100040010000000000) :=
(br 60
(k 4 12 0xb30d52924f4da9611f639c9895a2f43088f)
(k 5 12 0x148771aa248bb062282309110ad5341045d8614940c21ad2f26c26cbd))

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400400040000000001, 0x4c5059344041141100040010000000000) :=
(br 92
(k 3 6 0x5245c9f17656893)
closed2_41)

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400400040000000001, 0x4c5059344041141100040000000000000) :=
(br 40
(k 0 0 0x0)
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400400040000000001, 0x4c5059244041141100040000000000000) :=
(br 104
(k 5 9 0x672b225c5ca4a4745582e5111ee5ac598cf2b22ad3d)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400400040000000001, 0xc5059244041141100040000000000000) :=
(br 130
(k 0 0 0x0)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400400040000000001, 0xc5059244041140100040000000000000) :=
(br 72
(k 3 5 0xd12221845994d)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200000000000000000000000001210004008000001400000040000000001, 0xe5059344041140100440000000000000) :=
(br 118
(k 5 16 0x9895a17213326e55c8fa7a46c518f70598fe5049891f0d20695aaa8c90c2354a285d)
(k 4 10 0x4442c84d262294599491254f4a685d))

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200000000000000000000000001210004008000001400000040000000001, 0xe5059244041140100440000000000000) :=
(br 104
(k 3 5 0x928a528caa945)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200000000000000000000000001210004008000001400000040000000001, 0xc5059244041140100440000000000000) :=
(br 125
(k 1 1 0xd1)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xe5059344545141100440010401000000) :=
(br 82
(k 4 8 0x3249e85187b4442e8d511e30991)
(k 5 9 0x6b8bb166153584a2936161504909453524c4181105412425149888120ced))

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xe5059344541141100440010401000000) :=
(br 86
(k 4 9 0x48417e88aaa654ba9410ca76925)
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xe5059344541141100440010400000000) :=
(br 24
(k 1 1 0xc9)
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xe5059344541141100440010000000000) :=
(br 34
(k 4 8 0x125052164a281494a23c56905)
closed2_52)

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xe5059344141141100440010000000000) :=
(br 94
(k 0 0 0x0)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xe5059344041141100440010000000000) :=
(br 92
(k 5 13 0xad1b633c478a50ce2f42cc52862414485450920a5164a28568821480c53d111236aa94511e33ced)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xe5059344041141100440000000000000) :=
(br 40
(k 1 1 0x9b)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xc5059344041141100440000000000000) :=
(br 125
(k 3 5 0xbd19e56440867)
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xc5059244041141100440000000000000) :=
(br 104
(k 5 17 0x43aea42c3f89a444a50821e46795a1c633d1d1062ec14a568a32162ec7b91f55455945)
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xc5059244041140100440000000000000) :=
(br 72
closed2_49
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200000000000000000000000001210004008000000400000040000000001, 0xc5059244041140100040000000000000) :=
(br 58
closed2_46
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200000000000000000020000001210004008100400000000040000000001, 0x400000000c5059344041040500040000000000000) :=
(br 158
(k 5 9 0x518f61d4478388388fe1ec499763224cc8f8a12ae4eca0aaa0f729e2b8ad1b657d47)
(k 5 12 0x24a1552222b8db15a23c83a761da8b8574b48bb5e4184ed57c4c4bd0ba9da1c52d))

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000400040000000001, 0x800000000000400000800c5059344441441500044000000000000) :=
(br 73
(k 2 3 0x284518e7)
(k 5 9 0x2a639c2ec39a5e1924bd3b09290727c3984f91b20e2b464a9eaf8205411424d84185193e23c7b))

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000400040000000001, 0x800000000000400000800c5059344441440500044000000000000) :=
(br 72
(k 3 4 0x1f6184aa941)
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000400040000000001, 0x400000800c5059344441440500044000000000000) :=
(br 211
(k 3 6 0x2b49f1922cc4d93d)
closed2_63)

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000400040000000001, 0x400000000c5059344441440500044000000000000) :=
(br 139
(k 2 2 0x7693d)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000000040000000001, 0x400000000c5059344441440500044000000000000) :=
(br 58
closed2_65
(k 1 1 0x9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000000040000000001, 0x400000000c5059344441440500040000000000000) :=
(br 50
(k 0 0 0x0)
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000000040000000001, 0x400000000c5059344041440500040000000000000) :=
(br 94
(k 2 3 0x8256893)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000000040000000001, 0x400000000c5059344041040500040000000000000) :=
(br 82
closed2_61
closed2_68)

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x200000000000000000020000001210004008100000000000040000000001, 0xc5059344041040500040000000000000) :=
(br 162
(k 3 5 0x92871262528bd)
closed2_69)

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x200000000000000000020000001210004008020000000000040000000001, 0xc5059344141040500040000000000000) :=
(br 157
(k 4 7 0x6488e85848a4e1cc5094f)
(k 5 13 0x146489920978f71423a8792161a4c92b41e4d528a1944bc8584888f1268b87390e474a5))

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x200000000000000000020000001210004008000400000000040000000001, 0x1000000e5059364161140d10040000000000000) :=
(br 77
(k 4 9 0x4f496887192388751e45e941)
(k 5 10 0x4f49094105909710e388521140bb4f41c86119227c7928201b574a28a3244bf))

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x200000000000000000020000001210004008000400000000040000000001, 0x1000000e5059344161140d10040000000000000) :=
(br 101
(k 4 7 0x9e8e22f42c8610ea17a2b45f99123a36c91)
closed2_72)

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x200000000000000000020000001210004008000400000000040000000001, 0xe5059344161140d10040000000000000) :=
(br 152
(k 4 10 0x4d87f23651c0a8db0f62b428d3309126e26ccb)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x200000000000000000020000001210004008000400000000040000000001, 0xe5059344161140510040000000000000) :=
(br 71
(k 3 5 0x1071b60cc4b8bd)
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x200000000000000000020000001210004008000400000000040000000001, 0xe5059344161040510040000000000000) :=
(br 80
(k 5 15 0x1ace31965e41c4d79764ec3a82b4839592224843086723a9e9911754c4a297a17a5155705d11e49491)
closed2_75)

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x200000000000000000020000001210004008000400000000040000000001, 0xe5059344161040500040000000000000) :=
(br 64
(k 5 9 0x1575e42c9310fe1143088887b1222aaa0865a625d8a1)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200000000000000000020000001210004008000400000000040000000001, 0xc5059344161040500040000000000000) :=
(br 125
(k 3 3 0x13e2a65d8bd)
closed2_77)

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200000000000000000020000001210004008000100000000040000000001, 0x400000000c5059344161440500040000000000000) :=
(br 94
(k 4 8 0x1ee2b43f91f23632c7d861)
(k 5 12 0x9f22e39d571d49e82223aa5a6448d9172665849d8036184911d49ea4a2b4bb))

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200000000000000000020000001210004008000000000000040000000001, 0x400000000c5059344161541510040000000000000) :=
(br 60
(k 5 9 0x1da4f41361344f8ed1d4411250ea8889e9254c44f471)
(k 5 8 0x3f87b1ee4445185911121c1463dc1f8f620c3dc718ed21c71))

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x200000000000000000020000001210004008000000000000040000000001, 0x400000000c5059344161540510040000000000000) :=
(br 72
(k 4 9 0x1d4711464d83097e4c42824b4d52b49e8bd)
closed2_80)

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x200000000000000000020000001210004008000000000000040000000001, 0x400000000c5059344161540500040000000000000) :=
(br 64
(k 0 0 0x0)
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x200000000000000000020000001210004008000000000000040000000001, 0x400000000c5059344161440500040000000000000) :=
(br 80
closed2_79
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x200000000000000000020000001210004008000000000000040000000001, 0xc5059344161440500040000000000000) :=
(br 162
(k 4 9 0x36d3d2c23246a8ed2622fc0ba5094d1aa27cbd)
closed2_83)

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x200000000000000000020000001210004008000000000000040000000001, 0xc5059344161040500040000000000000) :=
(br 82
closed2_78
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x200000000000000000020000001210004008000000000000040000000001, 0xc5059344141040500040000000000000) :=
(br 89
closed2_71
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x200000000000000000000008001210004008000400000000040000000001, 0xa00004000c50592440410c0500040400000000000) :=
(br 167
(k 4 8 0x7192f1da46c6a95b15f47c4cc4c4ed11e38d7f)
(k 5 10 0x56455c98af618a7a324918919312b29b87d89e86b1665f92f11e9d8189231f61c63b46aac632541))

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x200000000000000000000008001210004008000400000000040000000001, 0xa00004000c50592440410c0500040000000000000) :=
(br 46
(k 4 9 0x27a444a082b483a7a3243a8a113623d2d)
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x200000000000000000000008001210004008000400000000040000000001, 0xa00004000c5059244041040500040000000000000) :=
(br 79
(k 4 7 0x9991f53c8587690b4dc9d8c9)
closed2_88)

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x200000000000000000000008001210004008000400000000040000000001, 0x200004000c5059244041040500040000000000000) :=
(br 163
(k 2 3 0x4148d8d5)
closed2_89)

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x200000000000000000000008001210004008000400000000040000000001, 0x200000000c5059244041040500040000000000000) :=
(br 142
(k 4 5 0x8892113d2423d8ac93d242344a3)
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x200000000000000000000000001210004008000500000000040000000001, 0x200080000c5059244041040d00048400000000000) :=
(br 141
(k 3 5 0x8f89b91742c71893)
(k 5 10 0x57c858968d108a5682ac7106a0c62ac5e87526c49a0e12e45c998b326e5145d89f0bb1c61d44f8bd26ccb))

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x200000000000000000000000001210004008000500000000040000000001, 0x200080000c5059244041040d00040400000000000) :=
(br 51
(k 4 7 0x1962444fa160d21d49b10b0592b438865a2243893)
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x200000000000000000000000001210004008000500000000040000000001, 0x200080000c5059244041040d00040000000000000) :=
(br 46
(k 4 7 0x4989f1c61762b4718930be27c9b)
closed2_93)

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x200000000000000000000000001210004008000500000000040000000001, 0x200080000c5059244041040500040000000000000) :=
(br 71
(k 5 9 0x13630cbc88883fa8e1865692525a3a8a386591f57c838ce0db42c9109b1c62449f)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x200000000000000000000000001210004008000401000000040000000001, 0x200080000c5059244041140500040000000000000) :=
(br 133
(k 5 13 0x28e5548ba7a6448d88d94715c4948ba6636c6a892a8a5043b45688f0ad196999310ae38d11)
(k 4 8 0x569111aa1a2838689f61d4478ed))

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x200000000000000000000000001210004008000400010000040000000001, 0x200084000c50592440411c1500040000000000000) :=
(br 44
(k 2 3 0x21c47867)
(k 5 9 0x2162e45746a83f20a1e49b1112ae5041e51725a3a88594f1963dc670504c0abe36cbb1a251c87))

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x200000000000000000000000001210004008000400010000040000000001, 0x200080000c50592440411c1500040000000000000) :=
(br 142
(k 3 5 0xfb1a247c59859)
closed2_97)

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x200000000000000000000000001210004008000400010000040000000001, 0x200080000c5059244041141500040000000000000) :=
(br 79
(k 3 5 0xbf0fe26c7d931)
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x200000000000000000000000001210004008000400001000040000000001, 0x200080000c5059244041141510040000000000000) :=
(br 58
(k 3 6 0x719211661844d87f)
(k 5 11 0x13112e3ec35a220292629e8392b44851d0872422c8c911110e47c909910fe4f827c6aa1641c93))

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x200000000000000000000000003210004008000400000000040000000001, 0x100000000000200080000c5459244041141511050100000000000) :=
(br 155
(k 4 6 0x2aebca2250427a888cb1aa55d33)
(k 5 17 0x15a27c5d8c92620a47109e92511e688a325a30cab92123632c75075604a0865a220e22e8989450bb4f461))

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x100000000000200080020c5459244041141511050100000000000) :=
(br 77
(k 5 10 0x15628e2ed3d12f0b627c5589311e184750931944449e8f72423455f)
(k 4 7 0x564a38bb222474688979072824453d))

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x100000000000200080000c5459244041141511050100000000000) :=
(br 133
closed2_101
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x100000000000200080000c5459244041141511050000000000000) :=
(br 44
(k 4 8 0x989450e34448d9252e468887)
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x200080000c5459244041141511050000000000000) :=
(br 208
(k 3 6 0x62184af9924d859)
closed2_104)

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x200080000c5459244041141511040000000000000) :=
(br 52
(k 4 7 0x22224c838d50e213146c839212223a861)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x200080000c5059244041141511040000000000000) :=
(br 118
(k 4 8 0x9b84dd1115a45d0b23641c1d55f)
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x200080000c5059244041141510040000000000000) :=
(br 60
closed2_100
closed2_107)

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x200080000c5059244041141500040000000000000) :=
(br 64
closed2_99
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x200080000c5059244041140500040000000000000) :=
(br 72
closed2_96
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200000000000000000000000001210004008000400000000040000000001, 0x200080000c5059244041040500040000000000000) :=
(br 80
closed2_95
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000440000000001, 0x600000000c5059244441440500041000000000000) :=
(br 158
(k 5 12 0x41c8891f09b12255d252ea1d128d0530c2ecdb11f20a204691ce0ea2165544d95a4146d90e1112ec93)
(k 5 8 0x2ae38c488d10a31769389b05da4a55c2781b0522b5a1))

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000440000000001, 0x600000000c5059244441440500040000000000000) :=
(br 48
(k 4 6 0x12641442c6591124e5d925)
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000440000000001, 0x200000000c5059244441440500040000000000000) :=
(br 162
(k 2 3 0x23c858cb)
closed2_113)

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000440000000001, 0x200000000c5059244041440500040000000000000) :=
(br 94
(k 4 14 0x4140f2b092d14647c9092720e5d43a94d15a4453d)
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200000000000000000000000001210004008004100000000040000000001, 0x600000020c5059244441441500040400000000000) :=
(br 56
(k 4 6 0x678c307f12e1e49f06189a4f48889289b20c87)
(k 5 11 0x21c3c86922e02130a48c9291f1763aa4e27a1e43a9360ea1646713d0ea49d2d))

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200000000000000000000000001210004008004100000000040000000001, 0x600000000c5059244441441500040400000000000) :=
(br 133
(k 4 10 0x10e2c24946719225c8baae6649696d)
closed2_116)

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x200000000000000000000000001210004008004100000000040000000001, 0x600000000c5059244441440500040400000000000) :=
(br 72
(k 1 1 0x13d)
closed2_117)

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000040000000001, 0x600000000c5059264445460500048400000000000) :=
(br 71
(k 5 11 0x889052ec6ba4e1ae6148295722e244438cf13e85893)
(k 5 12 0x1722ec4889293325a53c679751262162edb51c64f51109124622238c48892a5a6144b89342ca3))

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000040000000001, 0x600000000c5059264445460500040400000000000) :=
(br 51
(k 4 8 0xab23e2ec6b8e316685907)
closed2_119)

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000040000000001, 0x600000000c5059244445460500040400000000000) :=
(br 101
(k 3 7 0x122474ab11e28c598db)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000040000000001, 0x600000000c5059244445440500040400000000000) :=
(br 77
(k 4 8 0x888a30f74946d9050db23c618d1)
closed2_121)

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000040000000001, 0x600000000c5059244441440500040400000000000) :=
(br 86
closed2_118
closed2_122)

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000040000000001, 0x600000000c5059244041440500040400000000000) :=
(br 94
(k 4 8 0x27a49c7f14608448c9b12627a46d05)
closed2_123)

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000040000000001, 0x200000000c5059244041440500040400000000000) :=
(br 162
(k 2 3 0x19626d3d)
closed2_124)

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000000040000000001, 0x200000000c5059244041440500040000000000000) :=
(br 46
closed2_115
closed2_125)

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x200000000000000000000000001210004008004001000000040000000001, 0x200000000c5059244441560500040000000000000) :=
(br 133
(k 4 5 0x3917e26e47cd51da27a3b555)
(k 5 9 0x30d3d2aa35439c6a8cf21c5f8559ee1865f44bc9e9311a21c8bf1aa1a527))

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000000040000000001, 0x200000000c5059244445560500040000000000000) :=
(br 79
(k 3 5 0x298ea30c648d5)
(k 5 12 0x3546897919e38c918ed05c85d12e5351f19638c5fa1651820c38af23b43447527a194ab0c922235493))

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000000040000000001, 0x200000000c5059244441560500040000000000000) :=
(br 86
closed2_127
closed2_128)

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000000040000000001, 0x200000000c5059244441540500040000000000000) :=
(br 77
(k 5 13 0x97af2684769762fc3ecab1660a69886a97927a39c559a22e4328558bb1ce0fe6a84d063554ad)
closed2_129)

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x200000000000000000000000001210004008004020000000040000000001, 0x202000020cd059244441541500040000000000000) :=
(br 163
(k 4 9 0xa68e719246c6a9750c938c3552f0ed25e3549f)
(k 5 10 0x27c979212e46a93d0d23422ec1d53d13e3545d4989da3c8504718c92623f8358d52622f92f15627c71))

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x200000000000000000000000001210004008004020000000040000000001, 0x200000020cd059244441541500040000000000000) :=
(br 153
(k 4 7 0x919860ce45c6a9da38c4f8ab)
closed2_131)

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x200000000000000000000000001210004008004020000000040000000001, 0x200000000cd059244441541500040000000000000) :=
(br 133
(k 5 12 0xd519607b1a2484438c31d5251c64c49e86595625e4dc9f)
closed2_132)

set_option maxHeartbeats 8000000 in
private theorem closed2_134 : ClosedState 0 238 (0x200000000000000000000000001210004008004020000000040000000001, 0x200000000c5059244441541500040000000000000) :=
(br 123
(k 4 9 0x751a25e45c91727a4c4348ab)
closed2_133)

set_option maxHeartbeats 8000000 in
private theorem closed2_135 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000040000000001, 0x200000000c50592444415e1580040000000000000) :=
(br 65
(k 3 5 0x1551aa1cc558a3)
(k 5 12 0x24e42c42c678e31cc6b84c4ed0e23c93d1a22e41ec2921a21cc7b87e134739311e45c8311d48f))

set_option maxHeartbeats 8000000 in
private theorem closed2_136 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000040000000001, 0x200000000c50592444415e1500040000000000000) :=
(br 67
(k 5 11 0x3aa8e1663ec2e8d125c0e22e94648c1c4769110a6104a48e307534455a1619e1aa9390b0c93b47f)
closed2_135)

set_option maxHeartbeats 8000000 in
private theorem closed2_137 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000040000000001, 0x200000000c5059244441561500040000000000000) :=
(br 79
(k 5 9 0xea5e4978559ee1da1a46149693117e8fa4e0ea2fc45c978671ee3f8c311e21d0b)
closed2_136)

set_option maxHeartbeats 8000000 in
private theorem closed2_138 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000000040000000001, 0x200000000c5059244441541500040000000000000) :=
(br 77
closed2_134
closed2_137)

set_option maxHeartbeats 8000000 in
private theorem closed2_139 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000000040000000001, 0x200000000c5059244441541500040000000000000) :=
(br 86
closed2_138
(k 5 11 0x14619c26871222097494a2a7a3b424c928649110e655492a5a45c2784152721638c4d93e19c75))

set_option maxHeartbeats 8000000 in
private theorem closed2_140 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000000040000000001, 0x200000000c5059244441540500040000000000000) :=
(br 72
closed2_130
closed2_139)

set_option maxHeartbeats 8000000 in
private theorem closed2_141 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000000040000000001, 0x200000000c5059244041540500040000000000000) :=
(br 94
(k 5 12 0x4450b30a1fc6489b1d44883a9721922e4ed0ca1aa2e545)
closed2_140)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000000040000000001, 0xc5049240041040000040000000000000) :=
(br 68
(br 92
closed2_5
(br 73
(k 5 9 0x5d85313609f1c48e8e1059354a511b11f48c7392d28448846cba8ba5154d)
(br 82
closed2_14
closed2_23)))
(br 98
closed2_31
(br 112
closed2_35
(br 70
(br 80
closed2_40
closed2_60)
(br 161
(br 104
(k 5 16 0x4b47b9312946a848a921eea2857c57c5088f266554751022be4893b10e15c8e87d92f146a394a2ed3d)
(br 92
closed2_70
closed2_86))
(br 82
(br 147
closed2_91
closed2_111)
(br 80
closed2_126
closed2_141)))))))

set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000100040000000000001, 0xc5049240141040000000000000000000) :=
(br 56
(k 4 10 0x3b4494558311aa514b28531da24d71)
(k 5 12 0xcb1f620e2b87310633c4994213e384495371da24caf1aa1423ec76861106558bf))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000100040000000000001, 0xc5049240041040000000000000000000) :=
(br 92
(k 0 0 0x0)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000000000001210004008000010100040000000000001, 0x20c5049244041040080104000000000000) :=
(br 162
(k 2 3 0x354408e1)
(k 5 13 0x3187318616caa9251360c62829b89b867126e0902384b28ea2f426c338751c22ac308d715a2f4d5))

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000000000001210004008000010100040000000000001, 0xc5049244041040080104000000000000) :=
(br 133
(k 5 12 0x382554708a15241d450a4a0e1604509254b4a297117a15aa0861)
closed3_2)

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000000000001210004008000010100040000000000001, 0xc5049244041040080100000000000000) :=
(br 50
(k 3 6 0x42c4d902084318e1)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000000000001210004008000010100040000000000001, 0xc5049244041040000100000000000000) :=
(br 67
(k 3 6 0x23e518329722f4578ad)
closed3_4)

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000000000001210004008000010100040000000000001, 0xc5049244041040000000000000000000) :=
(br 56
(k 5 11 0xa30594652aa5c8ab1364f8af0619aa4f41e95a1aa6b939)
closed3_5)

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000000000001210004008004000100040000000000001, 0xc5049244041050000100000000000000) :=
(br 64
(k 4 8 0x6b1ee286398871412c25548585d24a6b4d5)
(k 5 9 0x49c928d512248c49c3f893955186508bd1221226aa8e13d30c659171c61c6a38618ab48d0b))

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000000000001210004008004000100040000000000001, 0xc5049244041050000000000000000000) :=
(br 56
(k 4 4 0xaa4b440861887141204d5)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100040000000000001, 0x400800000c5049244045050000000000000000000) :=
(br 56
(k 3 4 0x328519022340b48f)
(k 5 16 0x919a26c4ce8310c206193e20c6889b14e1948393d2c60d10ea51a3a408410c224525))

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100040000000000001, 0x400000000c5049244045050000000000000000000) :=
(br 151
(k 3 5 0x68823d6149438891)
closed3_9)

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200000000000000000000000001210004008100000100040000000000001, 0xc5049244045050000000000000000000) :=
(br 162
(k 2 3 0x344478bd)
closed3_10)

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100040000000000001, 0xc5449244545050010000000000000000) :=
(br 80
(k 5 15 0x4794e28c0b619ca194e26d390ba58c13e538c321626d5524a32c750cf20e47c498aa514494ab)
(k 5 11 0x438af0ea26c23c438aa384a28930ca09319e619aa1c20d50e4498cb1c21f9450e21d4ab))

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100040000000000001, 0xc5449244145050010000000000000000) :=
(br 94
(k 5 10 0x679860a4538492c20ab3dc2ad1f10e49c85a46122354928ba11b1863a88f9aaa386a88721623c93)
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100040000000000001, 0xc5449244145050000000000000000000) :=
(br 64
(k 4 7 0x8e05d24a3194e32ca28ab)
closed3_13)

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100040000000000001, 0xc5049244145050000000000000000000) :=
(br 118
(k 1 1 0x75)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100040000000000001, 0xc5049244045050000000000000000000) :=
(br 92
closed3_11
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100040000000000001, 0xc5049244041050000000000000000000) :=
(br 86
closed3_8
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100040000000000001, 0xc5049244041040000000000000000000) :=
(br 76
closed3_6
closed3_17)

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200000000000000000000000001210004008000000100040000000000001, 0xc5049240041040000000000000000000) :=
(br 98
closed3_1
closed3_18)

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200000000000000000000000401210004008000010000040000000000001, 0xc5459240041040180000000000000000) :=
(br 161
(k 4 5 0x11f29c718bf13d17e24d63)
(k 5 13 0x4089103a4443dc8b93308e1844086323e14266c5fa4e1631142d8bf26c48a7a12651db5))

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x200000000000000000000000401210004008000010000040000000000001, 0xc5459240041040100000000000000000) :=
(br 67
(k 4 6 0xc62f4650b21dc4442e8771262053d)
closed3_20)

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x200000000000000000000000401210004008000010000040000000000001, 0xc5449240041040100000000000000000) :=
(br 112
(k 2 3 0x1562bd3d)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200000000000000000000000401210004008000010000040000000000001, 0xc5049240041040100000000000000000) :=
(br 118
(k 3 7 0x58cc48910ea47ca2955)
closed3_22)

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000440000800000001, 0x4000000004000c5449240143040100800100000000000) :=
(br 107
(k 4 7 0x569231ee2d648c4f94942c6d845)
(k 5 9 0x5d0961a44d87b0f72d6578db13d24a60427a36d6129e16c71942244a7))

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000440000000000001, 0x4000000004000c5449240143040100800100800000000) :=
(br 77
(k 3 5 0xd50b6244468a1)
(k 5 10 0x5082bc4b9411fcad05f15e5183d8970b60c6234618af09e92524e42c632aa1e831284a7))

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000440000000000001, 0x4000000004000c5449240143040100800100000000000) :=
(br 35
closed3_24
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000440000000000001, 0x4000000004000c5449240143040100000100000000000) :=
(br 59
(k 3 5 0xa11aa28c708af)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000440000000000001, 0x4000000004000c5449240143040100000000000000000) :=
(br 44
(k 3 3 0x1c2234354af)
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000440000000000001, 0x4000000004000c5449240141040100000000000000000) :=
(br 85
(k 3 5 0x3546586aa4e1424d90b)
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000440000000000001, 0x4000c5449240141040100000000000000000) :=
(br 178
(k 3 6 0xb08591c227c478af)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000440000000000001, 0x4000c5449240041040100000000000000000) :=
(br 92
(k 5 11 0x978f722647c3dd0b1461362345b26e0fe26c2488d1223387b95545c36c518b2b123dd2d)
closed3_30)

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000040000000000001, 0x40800004000c54492400450c0100400000000000000) :=
(br 80
(k 5 10 0x9335c468e308a1dc36c4983852f2be47c928ce444ba83f85722e29c6189335d3d)
(k 5 10 0x3f8db0d724c4949c8b0b425146119e11e29c4f5112f429c3094524a15d22242c6184a2443284535cb9))

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000040000000000001, 0x800004000c54492400450c0100400000000000000) :=
(br 170
(k 3 5 0xaf24cd51c628a2e53d)
closed3_32)

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000040000000000001, 0x4000c54492400450c0100400000000000000) :=
(br 163
(k 5 12 0x2ca5792d0f719e5c8a113d514194b397522650c8f9651f63541fc4991e5e8508b9222244a7)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000040000000000001, 0x4000c5449240045040100400000000000000) :=
(br 79
(k 4 8 0x9114621c53ca49611229287b8cf3545e8e1)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000040000000000001, 0x4000c5449240041040100400000000000000) :=
(br 86
(k 5 11 0x7f284a089114e2049d8888d7272222644713124b4a185e9112852513723eaa842d5f24e4e4cf)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000040000000000001, 0x4000c5449240041040100000000000000000) :=
(br 58
closed3_31
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000040000000000001, 0x4000c5049240041040100000000000000000) :=
(br 118
(k 5 9 0x644b0a8647cc0aca2c24447055511a244750af28a2ac408a32926a8bd)
closed3_37)

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200000000000000000000000001210004008000010000040000000000001, 0xc5049240041040100000000000000000) :=
(br 142
closed3_23
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x20000000000000000000000000121000400c000100000040000000000001, 0x400000000c5049660941050100100000000000000) :=
(br 85
(k 4 8 0x731366ec9b87f4e441963)
(k 5 13 0x26c419312224e4aa8d72465188f047911226174828832f45393e06923cdb04191e24641451a6238c93))

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000040000000000001, 0x400000000c5049660941050100100000000000000) :=
(br 80
closed3_40
(k 5 10 0x136538af1710ce768a48350bd0d252444c478c2115390451742f483ac270911))

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000040000000000001, 0x400000000c5049660841050100100000000000000) :=
(br 92
(k 5 11 0xea47827616c679b620c7691e2224c49e9171eeaa847a26468a3)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000040000000000001, 0x400000000c5049640841050100100000000000000) :=
(br 101
(k 4 8 0xce4449f12e17a4784f9061e420d55)
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000040000000000001, 0x400000000c5049640841050100000000000000000) :=
(br 56
(k 4 10 0x1725546b89f2342e89328476879)
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000040000000000001, 0x400000000c5049640041050100000000000000000) :=
(br 95
(k 2 2 0x6d8a7)
closed3_44)

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000040000000000001, 0xc5049640041050100000000000000000) :=
(br 162
(k 5 15 0xe613620cbd172508611ae47850a0e5c424646ca1384388bf0e12ac10623cbd1132accb)
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x20000000000000000000000000121000400c000000000040000000000001, 0xc5049240041050100000000000000000) :=
(br 106
(k 1 1 0xe1)
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000041000000000001, 0xc5049244041050100000000000000000) :=
(br 73
(k 4 8 0xcf0cf23c388450fe30c4d8bd)
(k 5 9 0x32c938712f214e33cbc91f494a29170bd19239ca287150c122828618cf28e4451724a50c8f))

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200000000000000000000000001610004008000100000040000400000001, 0x400000000c5049244041050100001000000000000) :=
(br 94
(k 4 10 0x4d84b19e1fc348211ae32c2e8ad)
(k 5 8 0xaf04f1d440826c408fe4e43b95a0f72165599615e49ca391b2ba2ae2b53910b35c8f))

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000400000001, 0x400000004c5049244041050100001000000000000) :=
(br 146
(k 5 10 0xc342c388ab06b95942ca1aae11e20cbd11a1fc1ee468830fe4d8af)
(k 4 8 0x28c8b8ad0618ad42c4d87f11a3a8af))

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000400000001, 0x400000000c5049244041050100001000000000000) :=
(br 130
closed3_49
closed3_50)

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x200000000000000000000004001210004008000100000040000000000001, 0x400000000c5049244041070508101000400000000) :=
(br 161
(k 4 5 0x14e24427c6da161b6938e7)
(k 5 12 0x20c4088f06317a23c8894e1462f41d43b8d115a19cac8cf23c5589f16325d0b))

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x200000000000000000000004001210004008000100000040000000000001, 0x400000000c5049244041070500101000400000000) :=
(br 63
(k 4 7 0xd709f32c738830b92f4678ab)
closed3_52)

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x200000000000000000000004001210004008000100000040000000000001, 0x400000000c5049244041050500101000400000000) :=
(br 77
(k 3 4 0xbd15617a85881)
closed3_53)

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x200000000000000000000004001210004008000100000040000000000001, 0x400000000c5049244041050500001000400000000) :=
(br 56
(k 2 2 0x13481)
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x200000000000000000000004001210004008000100000040000000000001, 0x400000000c5049244041050100001000400000000) :=
(br 70
(k 5 9 0x9117a14641c672864442bc2f453a7235ca19632169e871)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x200000000000000000000000001210004008000900000040000000000001, 0x400040000c5049244543050100001000400000000) :=
(br 130
(k 4 7 0x4751b1d49e84f9961fc28d39)
(k 5 12 0x930b6324a318c3f84691e4b42e84719614632c1b66591b1468584f86723555))

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0x440040000c5049244543850100001000400000000) :=
(br 58
(k 5 10 0x1fc5327c678c308f11a578718ad28647c4988d21651842c9395a4449c82d55c5542e97932a44491)
(k 2 3 0x32440855))

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0x400040000c5049244543850100001000400000000) :=
(br 158
(k 5 10 0x9733c7b9430fe186ab86788141430d551260750a48d)
closed3_58)

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0x400040000c5049244543050100001000400000000) :=
(br 83
closed3_57
closed3_59)

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0x400040000c5049244541050100001000400000000) :=
(br 85
(k 5 10 0x1022443888d21629c4983255710624c538cb13611a24c53a0a24475)
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0x400040000c5049244141050100001000400000000) :=
(br 94
(k 5 11 0x12f236a3923126564585111924e430e9e92d23e9883c89b0fe2344bd471264ed05)
closed3_61)

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0x400040000c5049244041050100001000400000000) :=
(br 92
(k 4 7 0x9e823ca4aea14f49c4689b1170ce38d5544475)
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0x400000000c5049244041050100001000400000000) :=
(br 146
closed3_56
closed3_63)

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0x400000000c5049244041050100001000000000000) :=
(br 34
closed3_51
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0xc5049244041050100001000000000000) :=
(br 162
(k 5 11 0x1051c220e0cf1748e89326251cbd08f2e44c47116b21639c689132ad3d)
closed3_65)

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x200000000000000000000000001210004008000100000040000000000001, 0xc5049244041050100000000000000000) :=
(br 48
closed3_48
closed3_66)

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x200000000000000004000000001210004008100000000040000000000001, 0x600000000c5049244041150100000000400000000) :=
(br 141
(k 4 8 0x1252163a85512e28c4d917)
(k 5 8 0xc64d9172262b466c9691722628c2344f8db26c7507395f2763a8611b623525))

set_option maxHeartbeats 8000000 in
private theorem closed3_69 : ClosedState 0 238 (0x200000000000000004000000001210004008100000000040000000000001, 0x400000000c5049244041150100000000400000000) :=
(br 161
(k 5 9 0x3dd4125a3a91d24a4442353d075125146af91b0e34ecdb)
closed3_68)

set_option maxHeartbeats 8000000 in
private theorem closed3_70 : ClosedState 0 238 (0x200000000000000000000000401210004008100000000040000000000001, 0x40400000000c5049254041150100000000400000000) :=
(br 77
(k 4 8 0x13327a3b5111a23a86504f9c63dc87)
(k 5 8 0x9f0751252b527125234594688ad1c61d4a3040aca234c89612ea34543))

set_option maxHeartbeats 8000000 in
private theorem closed3_71 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x40600004020c5049a54041150500000000400000000) :=
(br 58
(k 5 8 0x15a0a320c4388f0a29383dc248a21022d8831da4d917)
(k 5 7 0x46da907a2443387f1272f233c44c9793b27c3082b45ea4e14e38c9b58d25))

set_option maxHeartbeats 8000000 in
private theorem closed3_72 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x40600004000c5049a54041150500000000400000000) :=
(br 133
(k 5 9 0x928524aba4a4449b93e24a4bc2896523645c5fac625a45d47)
closed3_71)

set_option maxHeartbeats 8000000 in
private theorem closed3_73 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x40400004000c5049a54041150500000000400000000) :=
(br 161
(k 5 10 0x2049b93e0569024448987b27c2448d9b6b182beba93d0aa408bd122445471251b625c1464456551c87)
closed3_72)

set_option maxHeartbeats 8000000 in
private theorem closed3_74 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x40400004000c5049a54041150100000000400000000) :=
(br 70
(k 3 5 0x44414427c47a4a3a871)
closed3_73)

set_option maxHeartbeats 8000000 in
private theorem closed3_75 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x40400004000c5049254041150100000000400000000) :=
(br 107
(k 4 7 0x29caf8f70910ad13e8889742c4689291122e42d43)
closed3_74)

set_option maxHeartbeats 8000000 in
private theorem closed3_76 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x40400000000c5049254041150100000000400000000) :=
(br 142
closed3_70
closed3_75)

set_option maxHeartbeats 8000000 in
private theorem closed3_77 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x40400000000c5049244041150100000000400000000) :=
(br 100
(k 2 3 0x2444388d)
closed3_76)

set_option maxHeartbeats 8000000 in
private theorem closed3_78 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x400000000c5049244041150100000000400000000) :=
(br 170
closed3_69
closed3_77)

set_option maxHeartbeats 8000000 in
private theorem closed3_79 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0x400000000c5049244041150100000000000000000) :=
(br 34
(k 5 9 0x9b085a2248cad0c319e40861046c3892526c8d1861461c456902aa88583893633d65)
closed3_78)

set_option maxHeartbeats 8000000 in
private theorem closed3_80 : ClosedState 0 238 (0x200000000000000000000000001210004008100000000040000000000001, 0xc5049244041150100000000000000000) :=
(br 162
(k 4 9 0x14e27c811a2244a08d741c12227c6b8aa1148f)
closed3_79)

set_option maxHeartbeats 8000000 in
private theorem closed3_81 : ClosedState 0 238 (0x200000000000000000000000001210004008006000000040000000000001, 0xc5049244141150100000000000000000) :=
(br 133
(k 4 7 0x48c8887510e324222358c917e31981)
(k 5 10 0x7b89b1274cc13e3f8a71ee26c348ea1051ee33c3f87510e28c8109b4453d))

set_option maxHeartbeats 8000000 in
private theorem closed3_82 : ClosedState 0 238 (0x200000000000000000000000001210004008002000000040000000000001, 0xc5049244145150100000000000000000) :=
(br 188
(k 3 6 0x354d124e1d488925)
(k 5 14 0x11b0d121648c88a4a1a233cd51f629c2a8ed0d519432c838a3222414648d51d49111b23a32481))

set_option maxHeartbeats 8000000 in
private theorem closed3_83 : ClosedState 0 238 (0x200000000000000000000000001210004008002000000040000000000001, 0xc5049244141150100000000000000000) :=
(br 86
closed3_81
closed3_82)

set_option maxHeartbeats 8000000 in
private theorem closed3_84 : ClosedState 0 238 (0x200000000000000000000000001210004008004800000040000000000001, 0xc5049244543150500000000000000000) :=
(br 158
(k 4 5 0x13b28e24a8589b08128e444cf)
(k 5 9 0xcf19230c888910d21921c86886492518641488b42192da84146b87327c678c320475))

set_option maxHeartbeats 8000000 in
private theorem closed3_85 : ClosedState 0 238 (0x200000000000000000000000001210004008000800000040000000000001, 0xc5049244543150500000000000000000) :=
(br 86
closed3_84
(k 5 11 0x2624142043a8c908d91e33c64a1624ca19a232c8889b))

set_option maxHeartbeats 8000000 in
private theorem closed3_86 : ClosedState 0 238 (0x200000000000000000000000001210004008000800000040000000000001, 0xc5049244143150500000000000000000) :=
(br 94
(k 3 6 0x48c888ea194828c9)
closed3_85)

set_option maxHeartbeats 8000000 in
private theorem closed3_87 : ClosedState 0 238 (0x200000000000000000000000001210004008000800000040000000000001, 0xc5049244143150100000000000000000) :=
(br 70
(k 4 9 0x6b86b2f4aa8810af0d22446899223c328ed)
closed3_86)

set_option maxHeartbeats 8000000 in
private theorem closed3_88 : ClosedState 0 238 (0x200000000000000000000000003210004008004000000040000000000001, 0xc5049254143959100000000000000000) :=
(br 94
(k 2 2 0x4453d)
(k 5 10 0x811d43586930c718415793423dc5f87927c38812d1ac2e902bc93d26c48c3446a8715e4d091727a30c87))

set_option maxHeartbeats 8000000 in
private theorem closed3_89 : ClosedState 0 238 (0x200000000000000000000000003210004008004000000040000000000001, 0xc5049244143959100000000000000000) :=
(br 100
(k 0 0 0x0)
closed3_88)

set_option maxHeartbeats 8000000 in
private theorem closed3_90 : ClosedState 0 238 (0x200000000000000000000000003210004008004000000040000000000001, 0xc5049244143951100000000000000000) :=
(br 75
(k 2 3 0xa31d4c9)
closed3_89)

set_option maxHeartbeats 8000000 in
private theorem closed3_91 : ClosedState 0 238 (0x200000000000000000000000003210004008004000000040000000000001, 0xc5049244143950100000000000000000) :=
(br 72
(k 4 10 0xbd1029e8870ca25c5f830d2533c718d5)
closed3_90)

set_option maxHeartbeats 8000000 in
private theorem closed3_92 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000040000000000001, 0x200000020c5049244143950100100000000000000) :=
(br 77
(k 4 7 0x44c9f13d0e7204989ee244618bd)
(k 5 9 0x20c438971411921a24ba3e24a3368994f096a4a718bf12517e8f8689aa938f7))

set_option maxHeartbeats 8000000 in
private theorem closed3_93 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000040000000000001, 0x200000020c5049244143950100000000000000000) :=
(br 56
(k 4 6 0x4093125a04392e228810c32453d)
closed3_92)

set_option maxHeartbeats 8000000 in
private theorem closed3_94 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000040000000000001, 0x20c5049244143950100000000000000000) :=
(br 161
(k 5 9 0x755d43295509a2229e83447524a5ac388c92f27b83f8e30688fe3a8bd22e4f51f)
closed3_93)

set_option maxHeartbeats 8000000 in
private theorem closed3_95 : ClosedState 0 238 (0x200000000000000000000000001210004008004000000040000000000001, 0xc5049244143950100000000000000000) :=
(br 133
closed3_91
closed3_94)

set_option maxHeartbeats 8000000 in
private theorem closed3_96 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0x200004000c5049244947950510000000000000000) :=
(br 77
(k 4 9 0x24cd52bc59427c9e8af11c498971065e8e3)
(k 5 9 0xd60d433c498653446b838cd10ee12d344e12bc53c9f19615e32483))

set_option maxHeartbeats 8000000 in
private theorem closed3_97 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0x200000000c5049244947950510000000000000000) :=
(br 142
(k 3 6 0x678831962f4888c9)
closed3_96)

set_option maxHeartbeats 8000000 in
private theorem closed3_98 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0xc5049244947950510000000000000000) :=
(br 161
(k 4 9 0x7b84d88f27a21c648ed28c49883)
closed3_97)

set_option maxHeartbeats 8000000 in
private theorem closed3_99 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0xc5049244947950110000000000000000) :=
(br 70
(k 5 12 0xed10483821c791224744181fc8f12621c4195e27c6497a1c43b8d1)
closed3_98)

set_option maxHeartbeats 8000000 in
private theorem closed3_100 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0xc5049244947950100000000000000000) :=
(br 64
(k 1 1 0x9b)
closed3_99)

set_option maxHeartbeats 8000000 in
private theorem closed3_101 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0xc5049244147950100000000000000000) :=
(br 95
(k 5 11 0x3b541262474a28b290526248820c299225e8579a20912f53d07b89f2449b07113e21c938e315e26d79)
closed3_100)

set_option maxHeartbeats 8000000 in
private theorem closed3_102 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0xc5049244143950100000000000000000) :=
(br 86
closed3_95
closed3_101)

set_option maxHeartbeats 8000000 in
private theorem closed3_103 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0xc5049244143150100000000000000000) :=
(br 83
closed3_87
closed3_102)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200000000000000000000000001210004008000000000040000000000001, 0xc5049240041040000000000000000000) :=
(br 68
closed3_19
(br 76
closed3_39
(br 98
closed3_47
(br 80
closed3_67
(br 92
closed3_80
(br 85
closed3_83
closed3_103))))))

set_option maxHeartbeats 8000000 in
private theorem closed4_0 : ClosedState 0 238 (0x200000000000000000011008000210004000060000000000000000000001, 0xc410010c5049040001000000000000000000000) :=
(br 143
(k 4 11 0xc32bc4f8bf29a3f8cf1c64044c8e1)
(k 5 11 0x1c244c8882e85511612c52a8a2562bd3312b38ca7827d011c6a1925))

set_option maxHeartbeats 8000000 in
private theorem closed4_1 : ClosedState 0 238 (0x200000000000000000011000000210004000060000000000000000000001, 0x20c498010c5049040001000000000000000000000) :=
(br 153
(k 3 5 0x678e71132bc8892b)
(k 5 11 0x1c226d014bc48ce7113246ab82263852f404c709796118eaa91b28a32c89a2e4941c29792529e4ace3))

set_option maxHeartbeats 8000000 in
private theorem closed4_2 : ClosedState 0 238 (0x200000000000000000011000000210004000060000000000000000000001, 0x20c490010c5049040001000000000000000000000) :=
(br 143
(k 4 7 0x1c21c231c718ee704518cf)
closed4_1)

set_option maxHeartbeats 8000000 in
private theorem closed4_3 : ClosedState 0 238 (0x200000000000000000011000000210004000060000000000000000000001, 0xc490010c5049040001000000000000000000000) :=
(br 161
(k 2 3 0x47c998ed)
closed4_2)

set_option maxHeartbeats 8000000 in
private theorem closed4_4 : ClosedState 0 238 (0x200000000000000000011000000210004000060000000000000000000001, 0xc410010c5049040001000000000000000000000) :=
(br 147
closed4_0
closed4_3)

set_option maxHeartbeats 8000000 in
private theorem closed4_5 : ClosedState 0 238 (0x200000000000000000011000000210004000060000000000000000000001, 0xc410010c5049040000000000000000000000000) :=
(br 84
(k 5 10 0x1ce33c4ad2729a2368f8ad93323e2b4a68e744c44cad92310127644d451da47c938cf2fc3a525)
closed4_4)

set_option maxHeartbeats 8000000 in
private theorem closed4_6 : ClosedState 0 238 (0x200000000000000000011000000210004000060000000000000000000001, 0x8410010c5049040000000000000000000000000) :=
(br 154
(k 5 12 0x11f404ab9331da30c7392710124e4cc7191f264748a191f1d223e808ed2a431c5791f1aa33ce1)
closed4_5)

set_option maxHeartbeats 8000000 in
private theorem closed4_7 : ClosedState 0 238 (0x200000000000000000001000000210004000061000000000000000000001, 0x410e45c010c5449040000000000000000000000000) :=
(br 162
(k 5 8 0xec8d8ba2944c493943256be8898c512318a7d94f202ad8ac9c631a38cd5)
(k 5 10 0x45cc71ce7092b21e46c404ad8e1126988c511b2b639d13))

set_option maxHeartbeats 8000000 in
private theorem closed4_8 : ClosedState 0 238 (0x200000000000000000001000000210004000061000000000000000000001, 0x10e45c010c5449040000000000000000000000000) :=
(br 166
(k 3 4 0x1132d646d5b)
closed4_7)

set_option maxHeartbeats 8000000 in
private theorem closed4_9 : ClosedState 0 238 (0x200000000000000000001000000210004000061000000000000000000001, 0x10e41c010c5449040000000000000000000000000) :=
(br 146
(k 3 4 0x2b6564918a5)
closed4_8)

set_option maxHeartbeats 8000000 in
private theorem closed4_10 : ClosedState 0 238 (0x200000000000000000001000000210004000061000000000000000000001, 0x10a41c010c5449040000000000000000000000000) :=
(br 154
(k 4 11 0x1c24389193224c32ca531c55a0246c718c5)
closed4_9)

set_option maxHeartbeats 8000000 in
private theorem closed4_11 : ClosedState 0 238 (0x200000000000000000001000000210004000061000000000000000000001, 0x10a414010c5449040000000000000000000000000) :=
(br 143
(k 4 12 0x1310aab3246c988a51568088b31a534928c5)
closed4_10)

set_option maxHeartbeats 8000000 in
private theorem closed4_12 : ClosedState 0 238 (0x200000000000000000001000000210004000061000000000000000000001, 0x108414010c5449040000000000000000000000000) :=
(br 153
(k 4 8 0x1aa33c404a504c88331c538d519eba8ad)
closed4_11)

set_option maxHeartbeats 8000000 in
private theorem closed4_13 : ClosedState 0 238 (0x200000000000000000001000000210004000061000000000000000000001, 0x108414010c5049040000000000000000000000000) :=
(br 118
(k 3 6 0x276638e717e1a4a5)
closed4_12)

set_option maxHeartbeats 8000000 in
private theorem closed4_14 : ClosedState 0 238 (0x200000000000000000001000000210004000061000000000000000000001, 0x108410010c5049040000000000000000000000000) :=
(br 142
(k 4 9 0xcb15a1c2a2ab62ac1dacca3e4cc5091b)
closed4_13)

set_option maxHeartbeats 8000000 in
private theorem closed4_15 : ClosedState 0 238 (0x200000000000000000041200000210004000060000000000000000000001, 0x108410010c5449040001000000000000000000000) :=
(br 186
(k 4 10 0x7388f0cf1ce14e33c98a2e4ac9292313e47479)
(k 5 14 0x18e4d93518a39c5389f19e132488959861c64c4e10e948c9291d))

set_option maxHeartbeats 8000000 in
private theorem closed4_16 : ClosedState 0 238 (0x200000000000000000041200000210004000060000000000000000000001, 0x108410010c5049040001000000000000000000000) :=
(br 118
(k 0 0 0x0)
closed4_15)

set_option maxHeartbeats 8000000 in
private theorem closed4_17 : ClosedState 0 238 (0x200000000000000000041000000310004000060000000000000000000001, 0x10e410010c5469040001000000000000000000000) :=
(br 82
(k 5 12 0xbf4bc9897b2b64ac878afada44c5654308b90f5649791b2be9393b)
(k 5 12 0xb582ea4e44c43c19e698e11563ccbaa4e45d591272b29d9310709135d43851b12626c0aad0ac643d2f))

set_option maxHeartbeats 8000000 in
private theorem closed4_18 : ClosedState 0 238 (0x200000000000000000041000000210004000060000000000000000000001, 0x10e410010c5469040001000000000000000000000) :=
(br 128
closed4_17
(k 5 9 0x33d272ae53c8788d86112721e24ccf2ae39d8d092ac24c43854d23a564c518d18a3a4a7))

set_option maxHeartbeats 8000000 in
private theorem closed4_19 : ClosedState 0 238 (0x200000000000000000041000000210004000060000000000000000000001, 0x10e410010c5449040001000000000000000000000) :=
(br 113
(k 5 10 0x4bd171f652c93850d175f4ac811e2a8bd4bc939252b2c195b14325e46d1d)
closed4_18)

set_option maxHeartbeats 8000000 in
private theorem closed4_20 : ClosedState 0 238 (0x200000000000000000041000000210004000060000000000000000000001, 0x10e410010c5049040001000000000000000000000) :=
(br 118
(k 5 12 0xd34bc748e710650c91043c979a6488992865293b18a21e6191d)
closed4_19)

set_option maxHeartbeats 8000000 in
private theorem closed4_21 : ClosedState 0 238 (0x200000000000000000041000000210004000060000000000000000000001, 0x10a410010c5049040001000000000000000000000) :=
(br 154
(k 4 7 0xa79131222844bc49d132c656d010993b446ce3)
closed4_20)

set_option maxHeartbeats 8000000 in
private theorem closed4_22 : ClosedState 0 238 (0x200000000000000000041000000210004000060000000000000000000001, 0x108410010c5049040001000000000000000000000) :=
(br 153
closed4_16
closed4_21)

set_option maxHeartbeats 8000000 in
private theorem closed4_23 : ClosedState 0 238 (0x200000000000000000001400000310004400060000000000000000000001, 0x400000050a412010c5469040003000000000000000000000) :=
(br 172
(k 4 7 0x69d1f11f2466193b16149c8995d)
(k 5 9 0xf61e61ec9f0938e1154a30898aa384931e43849913b23e49ca512712644d2f))

set_option maxHeartbeats 8000000 in
private theorem closed4_24 : ClosedState 0 238 (0x200000000000000000001400000210004400060000000000000000000001, 0x400000050a412010c5469040003000000000000000000000) :=
(br 128
closed4_23
(k 2 3 0x3a488961))

set_option maxHeartbeats 8000000 in
private theorem closed4_25 : ClosedState 0 238 (0x200000000000000000001400000210004400060000000000000000000001, 0x400000050a412010c5069040003000000000000000000000) :=
(br 118
(k 0 0 0x0)
closed4_24)

set_option maxHeartbeats 8000000 in
private theorem closed4_26 : ClosedState 0 238 (0x200000000000000000001400000210004000060000000000000000000001, 0x400000050a412010c5069040003000000000000000000000) :=
(br 106
closed4_25
(k 5 12 0x4bc938a715e3b41863f95a34c888c523e32c48c929270ed4bc99))

set_option maxHeartbeats 8000000 in
private theorem closed4_27 : ClosedState 0 238 (0x200000000000000000001400000210004000060000000000000000000001, 0x400000050a410010c5069040003000000000000000000000) :=
(br 141
(k 4 8 0x12f226314538bf3223b51f)
closed4_26)

set_option maxHeartbeats 8000000 in
private theorem closed4_28 : ClosedState 0 238 (0x200000000000000000001400000210004000060000000000000000000001, 0x50a410010c5069040003000000000000000000000) :=
(br 190
(k 4 8 0x294793423a44c9811c225e294c7)
closed4_27)

set_option maxHeartbeats 8000000 in
private theorem closed4_29 : ClosedState 0 238 (0x200000000000000000001400000210004000060000000000000000000001, 0x508410010c5069040003000000000000000000000) :=
(br 153
(k 5 8 0x7b23a2b4618748ad106ba8cb15907b1ce24d011da314af02893b31c5d8cf2ae3b4d5)
closed4_28)

set_option maxHeartbeats 8000000 in
private theorem closed4_30 : ClosedState 0 238 (0x200000000000000000001400000210004000060000000000000000000001, 0x508410010c5069040001000000000000000000000) :=
(br 85
(k 4 9 0x8091f11629c978e91ce29a8d933)
closed4_29)

set_option maxHeartbeats 8000000 in
private theorem closed4_31 : ClosedState 0 238 (0x200000000000000000001400000210004000060000000000000000000001, 0x508410010c5049040001000000000000000000000) :=
(br 113
(k 5 10 0x11f25e15e294a124e2fc146354e12c2308564a58e725e7098a49476901)
closed4_30)

set_option maxHeartbeats 8000000 in
private theorem closed4_32 : ClosedState 0 238 (0x200000000000000000001004000210004000060000000000000000000001, 0x70c410010c5049044001020000000000000000000) :=
(br 153
(k 3 7 0x18633c89ab24ec91999)
(k 5 11 0xac833d1d276939232ae39c11d1562455f1fc679992368f85f8d12ae28ca588dab647ce312722e47ca7))

set_option maxHeartbeats 8000000 in
private theorem closed4_33 : ClosedState 0 238 (0x200000000000000000001004000210004000060000000000000000000001, 0x70c410010c5049044001000000000000000000000) :=
(br 77
(k 2 2 0x71917)
closed4_32)

set_option maxHeartbeats 8000000 in
private theorem closed4_34 : ClosedState 0 238 (0x200000000000000000001004000210004000060000000000000000000001, 0x50c410010c5049044001000000000000000000000) :=
(br 161
(k 5 9 0x2968e93b1a6354be86a8d323612439c9991f1c646c6ab6a34475)
closed4_33)

set_option maxHeartbeats 8000000 in
private theorem closed4_35 : ClosedState 0 238 (0x200000000000000000001004000210004000060000000000000000000001, 0x50c410010c5049040001000000000000000000000) :=
(br 98
(k 0 0 0x0)
closed4_34)

set_option maxHeartbeats 8000000 in
private theorem closed4_36 : ClosedState 0 238 (0x200000000000000000001000400210004000060000000000000000000001, 0x50c450010c5049040003000000000000000000000) :=
(br 153
(k 5 9 0x8889918a26244c628e12bc33ccd91725e2bc8f8fb12f564e3)
(k 5 11 0x2b67691f1961da47c629322b64eca68bf18e524939432268d8738fb1a20bf24cad2363b450c8f949264e3))

set_option maxHeartbeats 8000000 in
private theorem closed4_37 : ClosedState 0 238 (0x200000000000000000001000400210004000060000000000000000000001, 0x50c450010c5049040001000000000000000000000) :=
(br 85
(k 4 10 0x1c623e38c911c23144bc991a644c9991b)
closed4_36)

set_option maxHeartbeats 8000000 in
private theorem closed4_38 : ClosedState 0 238 (0x200000000000000000001000000210004000060400000000000000000001, 0x70c4d4010c5049040001020000000000000000000) :=
(br 141
(k 3 7 0x31c6991327638cad8e1)
(k 5 10 0x1a63b434c768fe11f176574e11da34cc71560c73847685515699834c57a5e52c768bf1464ace3))

set_option maxHeartbeats 8000000 in
private theorem closed4_39 : ClosedState 0 238 (0x200000000000000000001000000210004000060400000000000000000001, 0x70c4d4010c5049040001000000000000000000000) :=
(br 77
(k 5 12 0x71911236808ed29e1da9892b12f44cad81ecc74cc34d0f)
closed4_38)

set_option maxHeartbeats 8000000 in
private theorem closed4_40 : ClosedState 0 238 (0x200000000000000000001000000210004000060400000000000000000001, 0x50c4d4010c5049040001000000000000000000000) :=
(br 161
(k 4 7 0x2ba55495870a3e0738d51c6ae8f23b533)
closed4_39)

set_option maxHeartbeats 8000000 in
private theorem closed4_41 : ClosedState 0 238 (0x200000000000000000001000000210004000060400000000000000000001, 0x50c454010c5049040001000000000000000000000) :=
(br 147
(k 4 7 0x1c6ad9591d244c38cc6a3e1c647d33)
closed4_40)

set_option maxHeartbeats 8000000 in
private theorem closed4_42 : ClosedState 0 238 (0x200000000000000000001000000210004000060010000000000000000001, 0x50c4d4210c5049240001400000000000000000000) :=
(br 161
(k 3 4 0xa595d45ce1)
(k 5 12 0x1a429257d1f11f27639c31d2325628c28d2f55445d5d3847683848d92f4047194f14f4cc3854d2ba3b49b))

set_option maxHeartbeats 8000000 in
private theorem closed4_43 : ClosedState 0 238 (0x200000000000000000001000000210004000060010000000000000000001, 0x50c4d4210c5049040001400000000000000000000) :=
(br 105
(k 3 6 0x2763851b0ed4bc88923)
closed4_42)

set_option maxHeartbeats 8000000 in
private theorem closed4_44 : ClosedState 0 238 (0x200000000000000000001000000210004000060010000000000000000001, 0x50c4d4010c5049040001400000000000000000000) :=
(br 137
(k 4 8 0x4d8c515e4ac6991b25e29a3151f)
closed4_43)

set_option maxHeartbeats 8000000 in
private theorem closed4_45 : ClosedState 0 238 (0x200000000000000000001000000210004000060010000000000000000001, 0x50c454010c5049040001400000000000000000000) :=
(br 147
(k 4 5 0x99a4644438c3848b98a47d4d)
closed4_44)

set_option maxHeartbeats 8000000 in
private theorem closed4_46 : ClosedState 0 238 (0x200000000000000000001000000210004000060100000000000000000001, 0x400100050e45c010c5069040001410000000000000000000) :=
(br 128
(k 5 11 0x2b48d89315936a9888da460e931c8d9132b64d88d9312fe29c4f90f2ae18e32d2f1ceaa92b)
(k 4 7 0x2621c25247d9316344ed5d0cf09331cbb))

set_option maxHeartbeats 8000000 in
private theorem closed4_47 : ClosedState 0 238 (0x200000000000000000001000000210004000060100000000000000000001, 0x400100050e454010c5069040001410000000000000000000) :=
(br 143
(k 3 4 0xa691b38456527)
closed4_46)

set_option maxHeartbeats 8000000 in
private theorem closed4_48 : ClosedState 0 238 (0x200000000000000000001000000210004000060100000000000000000001, 0x100050e454010c5069040001410000000000000000000) :=
(br 190
(k 4 7 0x11b49cab92313e0ee3547392f226aa895)
closed4_47)

set_option maxHeartbeats 8000000 in
private theorem closed4_49 : ClosedState 0 238 (0x200000000000000000001000000210004000060100000000000000000001, 0x50e454010c5069040001410000000000000000000) :=
(br 176
(k 0 0 0x0)
closed4_48)

set_option maxHeartbeats 8000000 in
private theorem closed4_50 : ClosedState 0 238 (0x200000000000000000001000000210004000060100000000000000000001, 0x50e454010c5049040001410000000000000000000) :=
(br 113
(k 4 8 0x12a8b8e72562bc9395907528649d1f)
closed4_49)

set_option maxHeartbeats 8000000 in
private theorem closed4_51 : ClosedState 0 238 (0x200000000000000000001000000210004000060100000000000000000001, 0x50c454010c5049040001410000000000000000000) :=
(br 153
(k 5 9 0x3f8e10419c249c42893354384489c622e47c8795f0e15548892750c38c9b)
closed4_50)

set_option maxHeartbeats 8000000 in
private theorem closed4_52 : ClosedState 0 238 (0x200000000000000004001000000210004000060000000000000000000001, 0x100050e456010c5069040001514000000000000000000) :=
(br 106
(k 5 11 0x23e2b22e6134a4a3e4bd0105189f126524e110134c348ad9363a84bd0123e428ed)
(k 4 6 0x70870a461c224d2f0e147c628d3))

set_option maxHeartbeats 8000000 in
private theorem closed4_53 : ClosedState 0 238 (0x200000000000000004001000000210004000060000000000000000000001, 0x100050e454010c5069040001514000000000000000000) :=
(br 141
(k 4 8 0x3450123e29cbd13123e444769861a26a95b)
closed4_52)

set_option maxHeartbeats 8000000 in
private theorem closed4_54 : ClosedState 0 238 (0x200000000000000004001000000210004000060000000000000000000001, 0x50e454010c5069040001514000000000000000000) :=
(br 176
(k 4 9 0x2ba55c1aa70a5e3c88522646c308ed)
closed4_53)

set_option maxHeartbeats 8000000 in
private theorem closed4_55 : ClosedState 0 238 (0x200000000000000004001000000210004000060000000000000000000001, 0x50c454010c5069040001514000000000000000000) :=
(br 153
(k 5 8 0x1aa2f44f8bd8e118a61847c4798e29d750cb0c757c4889b2bc43c4f8bd1a22a8e7)
closed4_54)

set_option maxHeartbeats 8000000 in
private theorem closed4_56 : ClosedState 0 238 (0x200000000000000004001000000210004000060000000000000000000001, 0x50c454010c5049040001514000000000000000000) :=
(br 113
(k 4 10 0x4893e24c63a5e2fd1725612f384a18ed47c2b4e7)
closed4_55)

set_option maxHeartbeats 8000000 in
private theorem closed4_57 : ClosedState 0 238 (0x200000000000000000401000000210004000060000000000000000000001, 0x4050c454010c5049040001514000000000000000000) :=
(br 153
(k 4 9 0x49c62848893136578e11aa154718ab)
(k 5 9 0x3064888d88796b49c49d111cead8384872ae45c314c715949c76a3e23647c4bce118a56ce3))

set_option maxHeartbeats 8000000 in
private theorem closed4_58 : ClosedState 0 238 (0x200000000000000040001000000210004000060000000000000000000001, 0x84450cc74110c5049040001514000000000000000000) :=
(br 143
(k 3 4 0xd51c6ac8ed)
(k 5 10 0x2b29391b1313b445ce30e155c10e8b8ed236a18ac91b2ae89893ab610f15945c9d8f23b533))

set_option maxHeartbeats 8000000 in
private theorem closed4_59 : ClosedState 0 238 (0x200000000000000040001000000210004000060000000000000000000001, 0x4450cc74110c5049040001514000000000000000000) :=
(br 175
(k 4 8 0x6aa3e50c70ab23b49d91b)
closed4_58)

set_option maxHeartbeats 8000000 in
private theorem closed4_60 : ClosedState 0 238 (0x200000000000000040001000000210004000060000000000000000000001, 0x4450c474110c5049040001514000000000000000000) :=
(br 151
(k 4 9 0x13649c7093321e1c26651323647c564d1)
closed4_59)

set_option maxHeartbeats 8000000 in
private theorem closed4_61 : ClosedState 0 238 (0x200000000000000040001000000210004000060000000000000000000001, 0x4450c454110c5049040001514000000000000000000) :=
(br 145
(k 5 14 0x7d8d30e713e2ac6a8c309156c70933524ac92f1da47c38557)
closed4_60)

set_option maxHeartbeats 8000000 in
private theorem closed4_62 : ClosedState 0 238 (0x200000000000000040001000000210004000060000000000000000000001, 0x4450c454010c5049040001514000000000000000000) :=
(br 136
(k 5 10 0x13630c1d55911b292488d113156c34933089a026a8ed)
closed4_61)

set_option maxHeartbeats 8000000 in
private theorem closed4_63 : ClosedState 0 238 (0x200000000000000000001000000210004000060000000000000000000001, 0x4450c454010c5049040001514000000000000000000) :=
(br 174
closed4_62
(k 4 7 0x13647c7194327622e50ca793b6d491))

set_option maxHeartbeats 8000000 in
private theorem closed4_64 : ClosedState 0 238 (0x200000000000000000001000000210004000060000000000000000000001, 0x4050c454010c5049040001514000000000000000000) :=
(br 166
closed4_57
closed4_63)

set_option maxHeartbeats 8000000 in
private theorem closed4_65 : ClosedState 0 238 (0x200000000000000000001000000210004000060000000000000000000001, 0x50c454010c5049040001514000000000000000000) :=
(br 170
closed4_56
closed4_64)

set_option maxHeartbeats 8000000 in
private theorem closed4_66 : ClosedState 0 238 (0x200000000000000000001000000210004000060000000000000000000001, 0x50c454010c5049040001510000000000000000000) :=
(br 74
(k 5 8 0x4acc192219e5855b08f3322bd3323e29a26c5792738c38c38d2f21e47d01)
closed4_65)

set_option maxHeartbeats 8000000 in
private theorem closed4 : ClosedState 0 238 (0x200000000000000000001000000210004000060000000000000000000001, 0x8410010c5049040000000000000000000000000) :=
(br 160
closed4_6
(br 84
closed4_14
(br 162
closed4_22
(br 154
closed4_31
(br 146
closed4_35
(br 142
closed4_37
(br 82
closed4_41
(br 76
closed4_45
(br 80
closed4_51
closed4_66)))))))))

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


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, true), (78, false), (54, false), (42, false), (60, false), (72, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, true), (78, false), (54, false), (42, false), (60, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, true), (78, false), (54, false), (42, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, true), (78, false), (54, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, true), (155, false), (89, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4.result
