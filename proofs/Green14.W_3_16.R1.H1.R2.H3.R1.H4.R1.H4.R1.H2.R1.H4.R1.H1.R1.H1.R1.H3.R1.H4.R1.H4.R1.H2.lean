import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2
-- Credit: @GusEllerm

/-!
Branching certificates for `Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2` (cells 0, 110, 237 red and 111, 126, 127 blue).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` / `Green14.W_3_16`
certificates by Michael Siebert and @bigdegenenergy.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000000001210004000200100100000040000000001, 0xc5049248043040000000000000000000) :=
(br 71
(k 5 9 0x4f26612233c92aa61225b46794f5141b6468fe38c28a2454d46c5345692524e48c6b91f12546d0b)
(k 5 10 0x146294aa91728a32c0b6658a30cb514554b6aa646c4947f14a4086d8a51ce2b4e3))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000000001210004000200100100000040000000001, 0xc5049248041040000000000000000000) :=
(br 85
(k 4 7 0x4890723c7089195a11aa28a5)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000001210004000200020100000040000000001, 0x4000000000c50c9248041142000000000000000000) :=
(br 70
(k 4 8 0xbf58c2d88712a344858d7)
(k 5 10 0xc512a344c317e1f630c5f8c51962549f0c31ae2544f8c542c438458871c630c354fb196314a5))

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000000001210004000200020100000040000000001, 0x4000000000c50c9248041140000000000000000000) :=
(br 73
(k 3 4 0xf7354528c5)
closed0_2)

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000000001210004000200020100000040000000001, 0x4000000000c5049248041140000000000000000000) :=
(br 115
(k 1 1 0xb9)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000000001210004000200020100000040000000001, 0xc5049248041140000000000000000000) :=
(br 166
(k 0 0 0x0)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000000001210004000200400100000040000000001, 0xc5049248041160200000000000000000) :=
(br 48
(k 5 12 0x1465549e8a294117241c969aa4942fccb0d542c0ec24c3d8ee254711250e22e933)
(k 5 13 0x49445c3845188d1dc2f9aa2e471841cc339c0a48709298640838c9f0ee384f70db0ee21cbf))

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000000000001210004000200400100000040000000001, 0xc5049248041160000000000000000000) :=
(br 69
(k 3 4 0x12327c568e7)
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000000001210004000200002100000040000000001, 0xc5049248043564410000000000000000) :=
(br 162
(k 3 5 0x71122504858e1)
(k 5 10 0x9113b10641c999aa0e2144969724144e4c505c923354828c513e46d0b09f1ae2e45f8fb15a1848f))

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000000001210004000200002100000040000000001, 0xc5049248041564410000000000000000) :=
(br 85
(k 3 7 0x1c4708ad11e45c3090b)
closed0_8)

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000000001210004000300080100000040000000001, 0x20000c5049248041566410000000000000000) :=
(br 71
(k 3 5 0x629aa41485875)
(k 5 12 0x5840ea1c492a86314a894525a0e27d9aa29218c6286d85e42caa9250e24b4a308f9aa28c7b))

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000000000001210004000300000100000040000000001, 0x20000c5049248041566410000000000000000) :=
(br 79
closed0_10
(k 5 10 0xc50f725e4f4518db12c8280e23b9462b4458ea0ad28e3f9430d742c631471462ac7b))

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000000001210004000300000100000040000000001, 0xc5049248041566410000000000000000) :=
(br 145
(k 5 11 0x1d4318f715639c5f9461564785591618636c8292f27c3543d8d711e1c545)
closed0_11)

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000000001210004000204000100000040000000001, 0xc50493481415e6410000000000000000) :=
(br 69
(k 3 6 0x2262fcd52aa17e3f875)
(k 5 12 0x91083986478e30790ee48c8380a5670c642ca89792869d85d354216618fb4943545185d15625c71))

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc50493481415e6410000000000000000) :=
(br 86
closed0_13
(k 4 9 0x3548d87b0c21947180fe1ec8b1b616c998d2384ab))

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc50492481415e6410000000000000000) :=
(br 104
(k 5 8 0x25e47c8d8e317e0ca47841c5f8873544e4928ea5584d)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc5049248141566410000000000000000) :=
(br 79
(k 5 10 0x15d28a70981062104388618e10a23ed6106585d514ae8c32aa38d3906902a38d25)
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc5049248041566410000000000000000) :=
(br 92
closed0_12
closed0_16)

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc5049248041564410000000000000000) :=
(br 73
closed0_9
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc5049248041564010000000000000000) :=
(br 70
(k 4 9 0x25647c7d829354e124a11e1ec1449f15a5c861)
closed0_18)

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc5049248041564000000000000000000) :=
(br 64
(k 5 8 0x714941aa6d87f1ee2fc9993e0bf524828b09811f69280d0e2554a3)
closed0_19)

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc5049248041560000000000000000000) :=
(br 74
(k 5 12 0x7183153929a2b4ab11a236498558e339c3281ed075144f881)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000000000001210004000200000100000040000000001, 0xc5049248041160000000000000000000) :=
(br 82
closed0_7
closed0_21)

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000000001210004000200104000000040000000001, 0xc5049248041040100000000000000000) :=
(br 64
(k 4 11 0x49c8f90514a2ac8b8e71ee4bc688cb)
(k 5 10 0x38c45c324e325c1c69e94539c4f8d70349861071865e90524c0c26b91a2ac36c499ee27c8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000000001210024000200004000000040000000001, 0xc5049368047140910004000000000000) :=
(br 51
(k 4 6 0x10e5143f839d0726c598a3)
(k 5 10 0x25a5143148b8c19ee3d8b30a528c444288bf0a30711da244a51f6a188d18a4f89b))

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000000001210024000200004000000040000000001, 0xc5049368043140910004000000000000) :=
(br 86
(k 1 1 0x87)
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000000000001210024000200004000000040000000001, 0xc5049348043140910004000000000000) :=
(br 101
(k 2 3 0x4b48f933)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000000001210004000200004000000040000000001, 0xc5069348043140910004000000000000) :=
(br 139
(k 3 6 0x7692f20a2fc628c3)
(k 5 9 0x5445f90528a34e738a18bf18a192838610e23c86185450717e2b922272534568c517a4151f))

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000000001210004000200004000000040000000001, 0xc5049348043140910004000000000000) :=
(br 113
closed0_26
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000000001210004000200004000000040000000001, 0xc5049348043140910000000000000000) :=
(br 50
(k 4 7 0x24c208ad0e20692948d9450c254491)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000000001210004000200004000000040000000001, 0xc5049348041140910000000000000000) :=
(br 85
(k 5 11 0x41cc510e3b441843a3622c544a09112623d90b07389717e27d272164888d)
closed0_29)

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000000000001210004000200004000000040000000001, 0xc5049348041140110000000000000000) :=
(br 71
(k 4 9 0x348a313e144628b303dd512363b4bd24430871)
closed0_30)

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000000000001210004000200004000000040000000001, 0xc5049348041140100000000000000000) :=
(br 64
(k 5 10 0x41c8e92d2a6236ca9da12313e32c39d1b23a8890528a52839)
closed0_31)

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000000001210004000200004000000040000000001, 0xc5049248041140100000000000000000) :=
(br 104
(k 5 10 0x4b8711921dc3f8bf10220e618185070fe514978cb1ee2fc870bd1863dc9b)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000000001210004000200004000000040000000001, 0xc5049248041040100000000000000000) :=
(br 80
closed0_23
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000000000001210004000200100400000040000000001, 0xc5049248041044100000000000000000) :=
(br 71
(k 5 15 0x5ea8a28d2f23e23eaa8ad22249c3a84d12f09a2b43a91142c27c8288297a9983f8752aa30925)
(k 5 9 0x2d8d71ee1fc554528751c65682452525e2aca30aa94627c528ad17433c8f8d74142f427d610fe34545))

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000000000001210004000200500000000040000000001, 0xc5049248041044500000000000000000) :=
(br 46
(k 3 5 0x4884f8cb15a7185b)
(k 5 10 0x1564448f8f715a06b20a3dce712e204670a28ab41c568be0751024c47117a4bc4894527c46ccb))

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000040000001210004000200100000000040000000001, 0xc5049348041444500000000000000000) :=
(br 71
(k 5 11 0x1221844f82d87f24a384c513911620c838c524644c8d8678fe534bd)
(k 5 9 0x6192b15633c46c718b90e2204670ab1c62e440b4224442c7189f10235ccb))

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000040000001210004000200100000000040000000001, 0xc5049248041444500000000000000000) :=
(br 104
(k 0 0 0x0)
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000000200001210004000200100000000040000000001, 0x400000000c5049248443444d00000000000000000) :=
(br 86
(k 0 0 0x0)
(k 5 9 0xba9285852509f126629721c2244e3028c752e4708e34ac8287189130a414629960d74949c92f22e33d53))

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000000000000200001210004000200100000000040000000001, 0x400000000c5049248443444500000000000000000) :=
(br 71
(k 4 7 0x26cc32161fc4989f0c313e38c91)
closed0_39)

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000000000000200001210004000200100000000040000000001, 0x400000000c5049248043444500000000000000000) :=
(br 94
(k 3 5 0x6192758488905)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000000000000200001210004000200100000000040000000001, 0x400000000c5049248041444500000000000000000) :=
(br 85
(k 4 7 0x18a24a4f8db20a39c42c8288f33c48cad)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000440000000001, 0x402000000c5069248041444500000000000000000) :=
(br 64
(k 4 5 0x27a54c46ca992d1054f4a3)
(k 5 10 0x42c9287518a24e4e4678d110516c9285e85e99e3148b8629eea986789122e8d8499431848f))

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000440000000001, 0x402000000c5049248041444500000000000000000) :=
(br 113
(k 1 1 0x9f)
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0x402000000c504926c445444d00000400000000000) :=
(br 130
(k 4 6 0x3f89b12625c6b8258b906211527)
(k 5 10 0x20e14627d1127246c0fe204204558cf12227d112363887b848a7246c42d2328d25))

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0x402000000c504924c445444d00000400000000000) :=
(br 101
(k 3 7 0x19227c8d8e120471891)
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0x402000000c504924c445444500000400000000000) :=
(br 71
(k 5 8 0x1ee41c678618e11a250c911252aa19ca18e11263f859)
closed0_46)

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0x402000000c504924c441444500000400000000000) :=
(br 86
(k 3 4 0x23c30c9106191eaa8e3)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0x402000000c504924c041444500000400000000000) :=
(br 94
(k 3 5 0x1e41a89588f23a2ad39)
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0x402000000c5049248041444500000400000000000) :=
(br 98
(k 5 9 0x8d8419563246188b0a319230c2d8e325c11e25c7f0bd28c9791f156498172838cb1fc9f)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0x402000000c5049248041444500000000000000000) :=
(br 46
closed0_44
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0x400000000c5049248041444500000000000000000) :=
(br 153
closed0_42
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0xc5049248041444500000000000000000) :=
(br 162
closed0_38
closed0_52)

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0xc5049248041044500000000000000000) :=
(br 82
closed0_36
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x200000000000000000000000001210004000200100000000040000000001, 0xc5049248041044100000000000000000) :=
(br 70
closed0_35
closed0_54)

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x200000000000000000000000001210004000300000400000040000000001, 0x400000000c50492480415e4900000000000000000) :=
(br 153
(k 3 7 0x354858ab24636c59905)
(k 5 9 0x5f9130e755439c67a4a1ce9189297b0ea124f70e71ee19c3593d0fb54476956113354b3))

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x200000000000000000000000001210004000300000400000040000000001, 0xc50492480415e4900000000000000000) :=
(br 162
(k 3 5 0x559aa4f492907)
closed0_56)

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x200000000000000000000000001210004000300000400000040000000001, 0xc5049248041564900000000000000000) :=
(br 79
(k 4 9 0x269510ea1dc414288812cc5454524a6a86b)
closed0_57)

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x200000000000000000000000001210004000300000400000040000000001, 0xc5049248041544900000000000000000) :=
(br 77
(k 4 10 0x2fc738ad12e1dc988b30d655463505)
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x200000000000000000000000001210004000300000400000040000000001, 0xc5049248041544100000000000000000) :=
(br 71
(k 5 12 0x524a08770ad55482882a66494a282d8f61d459835c7f0b636d0b)
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0x400040000c5449258141544110001000000000000) :=
(br 170
(k 4 8 0x8f1ae1243c961236568db)
(k 5 11 0x13607716c910921442263dc248a32b4b48a49225047504895aa686a84797a1d505))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0x400000000c5449258141544110001000000000000) :=
(br 146
(k 4 9 0x268488d713d11e2ac68a221a2245230ba33cad)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0x400000000c5449258141544110000000000000000) :=
(br 48
(k 3 4 0xd50ab20a5e955)
closed0_62)

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0x400000000c5449258141544100000000000000000) :=
(br 64
(k 1 1 0x4d)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0x400000000c5449248141544100000000000000000) :=
(br 100
(k 5 7 0x1461a433833c830d61dc87048a0e39c518bf26c28c7b)
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0x400000000c5049248141544100000000000000000) :=
(br 118
(k 4 7 0x489aa0f62cc8b8f71aa6493d)
closed0_65)

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0xc5049248141544100000000000000000) :=
(br 162
(k 4 10 0x5e9250d2134a49aa1ec7693d0392621448f)
closed0_66)

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0xc5049248041544100000000000000000) :=
(br 92
closed0_60
closed0_67)

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x200000000000000000000000001210004000200000400000040000000001, 0xc5049248041144100000000000000000) :=
(br 82
(k 5 11 0x9115a3544c48b1923ec228518521aa708928568d524a718fb23a1ce9ea2207197e36ca30f635461)
closed0_68)

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x200000000000000000000000001210004000200400010000040000000001, 0x4c5059268041144503000000000000000) :=
(br 81
(k 5 8 0x1ce21c13630892a7a282ac9ee30c5646188748c30c9f)
(k 5 14 0x6aa4a3b48d95523a544a293d28227a554738fb186888978db4cc48931))

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x200000000000000000000000001210004000200400010000040000000001, 0x4c5059268041144501000000000000000) :=
(br 61
(k 2 3 0x354418b3)
closed0_70)

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x200000000000000000000000001210004000200400010000040000000001, 0x4c5059248041144501000000000000000) :=
(br 101
(k 4 7 0x13d42c1d54300d08a388a88b24c44f517)
closed0_71)

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x200000000000000000000000001210004000200400010000040000000001, 0x4c5059248041144500000000000000000) :=
(br 60
(k 4 7 0x9e95328a0f632ca295122e988d5)
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x200000000000000000000000001210004000200400010000040000000001, 0xc5059248041144500000000000000000) :=
(br 130
(k 0 0 0x0)
closed0_73)

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x200000000000000000000100001210004000200400000000040000000001, 0xe5059248045144710000000000000000) :=
(br 100
(k 3 7 0x3dc2e94512626c4f8b9)
(k 5 10 0x18a88824c4d88339c8f89728c4442fcb91225149f0a192538cc58ab2a64bcf70bf1c63dccb))

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x200000000000000000000100001210004000200400000000040000000001, 0xe5059248041144710000000000000000) :=
(br 86
(k 2 3 0x2fc3f80d)
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x200000000000000000000100001210004000200400000000040000000001, 0xc5059248041144710000000000000000) :=
(br 125
(k 2 2 0x73861)
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x200000000000000000000100001210004000200400000000040000000001, 0xc5059248041144510000000000000000) :=
(br 69
(k 3 5 0xf715a4146d897)
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x200000000000000000010000001210004000200400000000040000000001, 0x441000004c5059248041144510000000000000000) :=
(br 170
(k 4 10 0x4e4174a7aa248d1b2a638c4e49b2162ba4cd43)
(k 5 8 0x28647c979392448888895b28646c644d50c2c287689c9a16152d))

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x200000000000000000010000001210004000200400000000040000000001, 0x441000000c5059248041144510000000000000000) :=
(br 130
(k 0 0 0x0)
closed0_79)

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x200000000000000000010000001210004000200400000000040000000001, 0x41000000c5059248041144510000000000000000) :=
(br 162
(k 0 0 0x0)
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x200000000000000000010000001210004000200400000000040000000001, 0x1000000c5059248041144510000000000000000) :=
(br 158
(k 3 5 0x5c8e325e2aa888f7)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000001040000000001, 0x141000004c5059248141144510000000000000000) :=
(br 95
(k 5 12 0x1b638c7f14524a1fc359550d24b4839110ba4889d8631c62aca3)
(k 5 9 0xa78fe4b825c770d60f2328e332c598e713328a1e49b))

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000001040000000001, 0x141000004c5059248041144510000000000000000) :=
(br 92
(k 0 0 0x0)
closed0_83)

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x10000020541400004c5059248143144510005000000000000) :=
(br 113
(k 4 7 0x6491125645c51c6d8c611744448a7622e39c75)
(k 5 8 0xf268488aba4e5250bf25647c8b82fc3b8e21643ca0e4951b))

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x10000020541000004c5059248143144510005000000000000) :=
(br 150
(k 3 3 0x4887913b143444e3)
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x10000020141000004c5059248143144510005000000000000) :=
(br 162
(k 3 4 0x244d50f61221e551)
closed0_86)

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x10000000141000004c5059248143144510005000000000000) :=
(br 169
(k 4 8 0x5c4f73548d9110ed39ca889b)
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x10000000141000004c5059248143144510001000000000000) :=
(br 50
(k 4 13 0x1aca991b0b22cced09a514c29251f630c91)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x10000000141000004c5059248141144510001000000000000) :=
(br 85
(k 4 6 0x25c8e92d24a17e888618fb1062fc91)
closed0_89)

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x10000000141000004c5059248041144510001000000000000) :=
(br 92
(k 4 12 0xd508992f30aa891724a1d499a225a41c865)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x141000004c5059248041144510001000000000000) :=
(br 192
(k 3 4 0x10b3223c8b9)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x141000004c5059248041144510000000000000000) :=
(br 48
closed0_84
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x101000004c5059248041144510000000000000000) :=
(br 158
(k 5 9 0x186568738c30fe888e218417e4447d95632c6192214632c628f21962f545)
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x101000000c5059248041144510000000000000000) :=
(br 130
(k 3 4 0xbf0f6488b9)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0x1000000c5059248041144510000000000000000) :=
(br 160
closed0_82
closed0_95)

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0xc5059248041144510000000000000000) :=
(br 152
closed0_78
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0xc5059248041144500000000000000000) :=
(br 64
closed0_74
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x200000000000000000000000001210004000200400000000040000000001, 0xc5049248041144500000000000000000) :=
(br 112
(k 4 8 0x28a5e4968cb12f13e5191b1ce1ce3ecad)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200000000000000000000040001210004000300000000000040000000001, 0x40400000000c504924c041544500000000000000000) :=
(br 146
(k 4 7 0x1111795ecc48bca925a46893d)
(k 5 10 0x10b5e4c88ed28c322a193e5243dc518bf26c28c7b8651a2244ad05189152481))

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200000000000000000100000001210004000300000000000040000000001, 0x50440400020c544924c041544500005000000000000) :=
(br 161
(k 4 10 0x1ee4bcd512536c27657cb69aa204268ad12641579)
(k 5 8 0x6d91112f1ee36d251d426a4e10530c1022fcd527c17e3dcd524c9b))

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200000000000000000100000001210004000300000000000040000000001, 0x50440400000c544924c041544500005000000000000) :=
(br 133
(k 3 5 0xbc8db13e30d25)
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200000000000000000100000001210004000300000000000040000000001, 0x50440400000c544924c041544500004000000000000) :=
(br 48
(k 1 1 0x125)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x200000000000000000000000001210004000300000000000040000000001, 0x50440400000c544924c041544500004000000000000) :=
(br 164
closed0_103
(k 5 10 0x17929e4ec85839d111a218498aa620a4c5434940a3226604c28f720a3a84d35541))

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x200000000000000000000000001210004000300000000000040000000001, 0x50440400000c544924c041544500000000000000000) :=
(br 50
(k 3 7 0x1aa1348d96d20456839)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200000000000000000000000001210004000300000000000040000000001, 0x40440400000c544924c041544500000000000000000) :=
(br 168
(k 5 13 0x36c9794f028c751564fc9d8bf16c8d89d85ea48a1a824888f87519e3dc81)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200000000000000000000000001210004000300000000000040000000001, 0x40400400000c544924c041544500000000000000000) :=
(br 158
(k 4 9 0xb0819c4789b1d41d8bf0ca50d25)
closed0_106)

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200000000000000000000000001210004000300000000000040000000001, 0x40400400000c504924c041544500000000000000000) :=
(br 118
(k 5 8 0xa0a8623c5989792b102c69a5088949102838f714644d5d)
closed0_107)

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200000000000000000000000001210004000300000000000040000000001, 0x40400000000c504924c041544500000000000000000) :=
(br 150
closed0_100
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x200000000000000000000000001210004000300000000000040000000001, 0x400000000c504924c041544500000000000000000) :=
(br 170
(k 4 10 0x2c2519111360d74447b9512823449109246c30cad)
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x200000000000000000000000001210004000300000000000040000000001, 0xc504924c041544500000000000000000) :=
(br 162
(k 4 12 0x1da10b236a487117ea886d8f61848284d9022ccd5)
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x200000000000000000000000001210004000204000800000040000000001, 0x2000000c504924c141544510000000000000000) :=
(br 146
(k 4 8 0x444c307b2863f8619360f230d0b2622ac34523)
(k 5 10 0x419071da24c1a2534bc83d94d5242e92d244272122a4969574a692d1e42443c90b20cd5))

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x200000000000000000000000001210004000204000800000040000000001, 0xc504924c141544510000000000000000) :=
(br 153
(k 5 9 0x33d251da5555f28602e9221e52549c30c6ba1618624c9b)
closed0_112)

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0x4100402000c506924c143544d10100000000000000) :=
(br 112
(k 1 1 0xfb)
(k 5 13 0x2a2134768f2076ace2fc8992f216ae92517a4884891609791f1fc85aba49810e3a8c31ae3b4791252449b))

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0x100402000c506924c143544d10100000000000000) :=
(br 166
(k 2 2 0x54491)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0x100002000c506924c143544d10100000000000000) :=
(br 150
(k 3 5 0x7b92f17e48879)
closed0_115)

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0x2000c506924c143544d10100000000000000) :=
(br 160
(k 3 6 0x246ae8679da2fca492d)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0x2000c506924c143544d10000000000000000) :=
(br 56
(k 2 3 0x24476941)
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0xc506924c143544d10000000000000000) :=
(br 141
(k 5 9 0x20e39c910751aa5188388323e25c92a26276978298792fc4ece1)
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0xc504924c143544d10000000000000000) :=
(br 113
(k 4 10 0x51c27620c8890e18c9f8a317e6a8e7)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0xc504924c141544d10000000000000000) :=
(br 85
(k 4 10 0x2263dc5f8871164b438875087122928ed)
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x200000000000000000000000001210004000204000000000040000000001, 0xc504924c141544510000000000000000) :=
(br 71
closed0_113
closed0_121)

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x200000000000000000000000001210004000200000000000040000000001, 0xc504924c145564510004000000000000) :=
(br 85
(k 5 11 0xcf35419e6a90627a02f0e26a87510e384d123c23c2fa164140e223c610be1a4bf)
(k 5 9 0x8319e2fc1c43b93e2f41d45e8d517e2cd1b083196344e30d71c6a98598519271aa3b43a97a1fc8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x200000000000000000000000001210004000200000000000040000000001, 0xc504924c145544510004000000000000) :=
(br 77
(k 5 10 0x13e2383512630c7d8d711717e39c3ba3606b8fe1d4bd17e41c8f0738a3324e3)
closed0_123)

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x200000000000000000000000001210004000200000000000040000000001, 0xc504924c145544510000000000000000) :=
(br 50
(k 2 3 0x149544d5)
closed0_124)

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x200000000000000000000000001210004000200000000000040000000001, 0xc504924c141544510000000000000000) :=
(br 86
closed0_122
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x200000000000000000000000001210004000200000000000040000000001, 0xc504924c141544500000000000000000) :=
(br 64
(k 5 13 0x4d9890ea0d53124a2e90509a3544b48d92512527a9d9553121ee25c619361345990715668911)
closed0_126)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001210004000200000000000040000000001, 0xc5049248041040000000000000000000) :=
(br 68
(br 80
closed0_1
(br 77
closed0_5
closed0_22))
(br 74
closed0_34
(br 80
closed0_55
(br 70
closed0_69
(br 82
closed0_99
(br 98
(k 0 0 0x0)
(br 92
closed0_111
closed0_127)))))))

set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000000004001210004000200040500000000000000001, 0xc5049248041100000100000000000000) :=
(br 61
(k 3 7 0x47c738cf11e2bc5c8c5)
(k 5 12 0xaf9a218413621c3092b16c128a50926a833cb090e27c998a528c2952106514e27c8f))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000000004001210004000200040500000000000000001, 0xc5049248041100000000000000000000) :=
(br 56
(k 4 7 0x5789b24628c36d4d10215e26c5285b0f234559)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000000000001210004000200040500000000000000001, 0x50000c5049248041700002100000000000000) :=
(br 141
(k 3 3 0xe135416449)
(k 5 11 0x31433c4f891835d234ac718fb0a644d4509713e226664a0a9a20d3335414135448d4516c1dc8389f4cc8f))

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000000000001210004000200040500000000000000001, 0x40000c5049248041700002100000000000000) :=
(br 144
(k 0 0 0x0)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000000000001210004000200040500000000000000001, 0x40000c5049248041500002100000000000000) :=
(br 81
(k 4 6 0x319361ac32833cd50ca438d7)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000000000001210004000200040500000000000000001, 0x40000c5049248041500000100000000000000) :=
(br 61
(k 3 6 0x23c51447892034328c5)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000000000001210004000200040500000000000000001, 0x40000c5049248041100000100000000000000) :=
(br 82
(k 1 1 0x191)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000000000001210004000200040500000000000000001, 0x40000c5049248041100000000000000000000) :=
(br 56
(k 5 12 0x6b92128a5341ae33c4b8bf13e6aae2194d493d09f0ca478a3)
closed1_6)

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000000000001210004000200040500000000000000001, 0xc5049248041100000000000000000000) :=
(br 146
closed1_1
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000000000001210004000200440100000000000000001, 0x802000c5059248041100400000000000000000) :=
(br 56
(k 5 10 0x9e92125a20e1843b8911866a839c9f0c219d430519210eeb89914947d8af)
(k 4 10 0x1725195328a19c1863ec308812a29390b136314d5))

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000000000001210004000200440100000000000000001, 0x2000c5059248041100400000000000000000) :=
(br 151
(k 4 9 0x839511ce388a095128a41c9e92115e308a7)
closed1_9)

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000000000001210004000200440100000000000000001, 0xc5059248041100400000000000000000) :=
(br 141
(k 3 5 0x3c8a715e48448505)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000000000001210004000200440100000000000000001, 0xc5049248041100400000000000000000) :=
(br 112
(k 1 1 0xfb)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000000000001210004004200040100000000000000001, 0x40000c5049248041500400000000000000000) :=
(br 56
(k 4 6 0x83ab25c5231652a29e921)
(k 5 11 0x8293e2ac9e83b144254578611c21684149f0d23ec3083b18646c4584213e1167083c959514d5))

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000000000001210004004200040100000000000000001, 0xc5049248041500400000000000000000) :=
(br 146
(k 4 9 0x1b63d92b1a47120a28c1c921)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000000004001210004000200040100000000000000001, 0x200020020c504924c041520410000000000000000) :=
(br 172
(k 5 8 0x9093312223e4ccd5054cb0ace47c90872518a99211c633e5ec689215fc8f)
(k 4 8 0x1211a22bc488908a31aa5245f890a0a39cdb))

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000000004001210004000200040100000000000000001, 0x200020020c504924c041520400000000000000000) :=
(br 64
(k 2 3 0x5847d921)
closed1_15)

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000000000000004001210004000200040100000000000000001, 0x20020c504924c041520400000000000000000) :=
(br 161
(k 5 9 0x1aa36c68856491154408908d1172244ac89f0bf28c6306a93e20471)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000000000000000004001210004000200040100000000000000001, 0x20000c504924c041520400000000000000000) :=
(br 133
(k 5 8 0xac8a71b62fc1b627cf750c28cbd89147c17e57c8293e354354871271ec8f)
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000000000000004001210004000200040100000000000000001, 0xc504924c041520400000000000000000) :=
(br 145
(k 2 2 0xd192b)
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x200000000000000000000004001210004000200040100000000000000001, 0xc504924c041500400000000000000000) :=
(br 77
(k 3 6 0x18623c4589156420523)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100100000000000001, 0x60000c504924c041500400000000000000000) :=
(br 64
(k 4 8 0x3d0aa23e2b2109aa2b41ec569ae46c51921)
(k 5 12 0x354328bf14622c1d8771a218c514ab049c8d9aa1a42493d266a092f146484db))

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100100000000000001, 0x40000c504924c041500400000000000000000) :=
(br 145
(k 4 9 0x15b4b45155113647c254a29f64ac32921)
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x200000000000000000000000003210004000200040100000000000000001, 0x42000c504924c041520400100000000000000) :=
(br 71
(k 3 4 0xad08b0ca8f89f)
(k 5 13 0x13f244518bf2564ec999613544cc908bf1b628c4fa860a650c5392b1ee9794503925659465))

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x200000000000000000000000003210004000200040100000000000000001, 0x40000c504924c041520400100000000000000) :=
(br 141
(k 3 4 0x14d1aa678a7)
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x200000000000000000020000001210004000200040100000000000000001, 0x40020c50c924c041520400100000000000000) :=
(br 79
(k 4 7 0x1270871026a85fa5e2e436c838e317e518fb)
(k 5 10 0x319c214149c908e114d1065188f36c1b65f8e12fe53d3b0d51b63ec828bf4bc25e49c999aa56517))

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x200000000000000000020000001210004000200040100000000000000001, 0x40020c504924c041520400100000000000000) :=
(br 115
(k 2 2 0x568e1)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x200000000000000000000008001210004000200040100000000000000001, 0x202842020c504924c041720c00104000000000000) :=
(br 51
(k 4 7 0xdb15a0f627c8f8471c26a905)
(k 5 11 0x4a94720e2924b409f47c6b8f608444c3f07b2fe5ad9f0f217f0fb29ea6a921840d244d5))

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x200000000000000000000008001210004000200040100000000000000001, 0x200842020c504924c041720c00104000000000000) :=
(br 153
(k 3 5 0x2b2614b2a9a14d504d5)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x200000000000000000000008001210004000200040100000000000000001, 0x200842020c504924c041720400104000000000000) :=
(br 71
(k 4 7 0x1a42f86101a1e427cce86916cd5)
closed1_28)

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x200000000000000000000008001210004000200040100000000000000001, 0x200842020c504924c041520400104000000000000) :=
(br 81
(k 4 10 0x6b86317e3845ac4b30644cd50d7186838e7)
closed1_29)

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x200000000000000000000008001210004000200040100000000000000001, 0x200842020c504924c041520400100000000000000) :=
(br 50
(k 3 5 0x288ac92d53491855)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x200000000000000000000008001210004000200040100000000000000001, 0x200840020c504924c041520400100000000000000) :=
(br 141
(k 5 10 0x3222558d06d89528e62c47b1a3ec91a8204799e41c4a8e7504a3)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x200000000000000000000008001210004000200040100000000000000001, 0x200040020c504924c041520400100000000000000) :=
(br 151
(k 4 7 0x2a8d6414708d510723c354fb)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100000000000000001, 0x2000c0020c504924c041720400100000000000000) :=
(br 71
(k 4 9 0x4bd051aa48c32847cd512d53432a922bc6d91b)
(k 5 11 0x2264bd4d068922204998998f248c8b913354484579171ce8d865))

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100000000000000001, 0x2000c0020c504924c041520400100000000000000) :=
(br 81
(k 2 3 0x3dc9e913)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100000000000000001, 0x200040020c504924c041520400100000000000000) :=
(br 147
closed1_33
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100000000000000001, 0x40020c504924c041520400100000000000000) :=
(br 161
closed1_26
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100000000000000001, 0x40000c504924c041520400100000000000000) :=
(br 133
closed1_24
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100000000000000001, 0x40000c504924c041500400100000000000000) :=
(br 77
(k 5 10 0x11e11e29c6b88130c5644a88145c45d2f0c31ae23d0b0c31aa918e7)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x200000000000000000000000001210004000200040100000000000000001, 0x40000c504924c041500400000000000000000) :=
(br 56
closed1_22
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x200000000000000000000000001210004004200040000100000000000001, 0x2000000c5049248041000100000000000000000) :=
(br 85
(k 0 0 0x0)
(k 5 11 0x18557c9d91b4844ec5b22212157c2d8a10d2928269aa13e2944988d1425184949d9aa28c2cd4322e4bd71))

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x200000000000000000000000001210004004200040000000000000000001, 0x402040100c5049248041000100100000000000000) :=
(br 106
(k 4 9 0x28628e44c3247b575212fa5b4b2869)
(k 5 10 0x9d92b2429e9052922f628c5f9172563249885193ea184d84d9054852f))

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x200000000000000000000000001210004004200040000000000000000001, 0x402040000c5049248041000100100000000000000) :=
(br 136
(k 1 1 0xa1)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x200000000000000000000000001210004004200040000000000000000001, 0x402000000c5049248041000100100000000000000) :=
(br 146
(k 5 13 0xf72f62cc338a31ec610a524226c648af2346189f15613b36c558c30f250869)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x200000000000000000000000001210004004200040000000000000000001, 0x2000000c5049248041000100100000000000000) :=
(br 162
(k 5 10 0x908bf1232364fc3392b41c2352f05fa5644caf92320e6a8908a11723245297d262928fb)
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x200000000000000000000000001210004004200040000000000000000001, 0x2000000c5049248041000100000000000000000) :=
(br 56
closed1_41
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x200000000000000000000000001210004004200040000000000000000001, 0xc5049248041000100000000000000000) :=
(br 153
(k 5 15 0xfb41c6a8b322e1ec538c30931923549520a28c478479b628a4146a88f1863849f13d146494d7)
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000100000000000001, 0xe504924e041020120000000000000000) :=
(br 64
(k 4 6 0x1451aa1542ac71a5619cbf)
(k 5 10 0x28a3c97e1d43d8d51662440930d6488971725f86a9660469225f95e30825c469312fc29))

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000100000000000001, 0xc504924e041020120000000000000000) :=
(br 125
(k 0 0 0x0)
closed1_48)

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000100000000000001, 0xc504924c041020120000000000000000) :=
(br 97
(k 0 0 0x0)
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000100000000000001, 0xc504924c041020100000000000000000) :=
(br 65
(k 2 2 0x5f8b3)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000100000000000001, 0xc504924c041000100000000000000000) :=
(br 77
(k 3 6 0x6a8c31021dc59875)
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x200000000000000000000000001210004000200640000000000000000001, 0x8000c504924c041000100100000000000000) :=
(br 146
(k 4 6 0x11b0bf13e4bd430bf25e9e953)
(k 5 10 0x1112ce838ad9213ec8983dc83a5a51c9092f4ac44531041cbf44470a7a0be2fd05))

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x200000000000000000000000001210004000200640000000000000000001, 0xc504924c041000100100000000000000) :=
(br 143
(k 3 5 0x5f89f2345c90b)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000000000000000001, 0x2000100c504924c041200100100000000000000) :=
(br 146
(k 5 10 0xfb23e3243c8590c22cc28647c46a42244598f619c49d31)
(k 5 11 0x9e921204648b9136838e10488b25e425641c4ba8647c469063ec5e47d9362ccd5))

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000000000000000001, 0x2000000c504924c041200100100000000000000) :=
(br 136
(k 3 5 0x618fb2421863d867)
closed1_55)

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000000000000000001, 0xc504924c041200100100000000000000) :=
(br 153
(k 3 7 0x1aa30c4d90b494828db)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000000000000000001, 0xc504924c041000100100000000000000) :=
(br 81
closed1_54
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000000000000000000000001210004000200440000000000000000001, 0xc504924c041000100000000000000000) :=
(br 56
closed1_52
closed1_58)

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000000000000000000004001210004000200140000000000000000001, 0x220000c504924c041420500000000000000000) :=
(br 133
(k 4 8 0x33c649431ae102568ab18629e35d1f)
(k 5 12 0x19b30a25c478888c973c8d92d0ce28c36c36d4f4cc11c4791129c1b63d8d711e24543))

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000000000000000000004001210004000200140000000000000000001, 0x220000c504924c041420100000000000000000) :=
(br 70
(k 4 11 0x3dc19c898fb1461466b93357c859430aca9e8f88f)
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000000000000000000004001210004000200140000000000000000001, 0x200000c504924c041420100000000000000000) :=
(br 145
(k 2 2 0xac90b)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000000000000000000004001210004000200140000000000000000001, 0xc504924c041420100000000000000000) :=
(br 149
(k 4 7 0x6726625e4eca328a4f464943)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000000000000000000004001210004000200140000000000000000001, 0xc504924c041400100000000000000000) :=
(br 77
(k 3 5 0xe718623c858f7)
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000000000000000000000001210004000200140000000000000000001, 0x40100c504924c045400100000000000000000) :=
(br 151
(k 5 8 0x1231f64ac2a90512a1c241c3a89505512a45c73a9ea6871)
(k 5 10 0x1c436c619232541084ed4d28a42c3889524e4c51b1070e23b428c4791b0e22f86b87147d43))

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000000000000000000000001210004000200140000000000000000001, 0x40100c504924c041400100000000000000000) :=
(br 86
(k 4 7 0x484a48791c224e3385b0e12864bd33)
closed1_65)

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000000000000000000000001210004000200140000000000000000001, 0x40000c504924c041400100000000000000000) :=
(br 136
(k 0 0 0x0)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000000000000000000000001210004000200140000000000000000001, 0xc504924c041400100000000000000000) :=
(br 146
closed1_64
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000000000000000020004001210004000200040000000000000000001, 0x800000e50c924c0415a0100000000000000000) :=
(br 100
(k 2 2 0x2fcdb)
(k 5 12 0x17e204a795f2767b93f24e47c719111272221945386a8711021ee5c92748417ea7a8a4fc99821d1f28cdb))

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000000000000000020004001210004000200040000000000000000001, 0xe50c924c0415a0100000000000000000) :=
(br 151
(k 3 5 0xa98d51466d933)
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000000000000000020004001210004000200040000000000000000001, 0xc50c924c0415a0100000000000000000) :=
(br 125
(k 0 0 0x0)
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x200000000000000000020004001210004000200040000000000000000001, 0xc504924c0415a0100000000000000000) :=
(br 115
(k 4 7 0xc91ee38c9f85c87153c6b8ad)
closed1_71)

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x200000000000000000020004001210004000200040000000000000000001, 0xc504924c041520100000000000000000) :=
(br 79
(k 5 12 0x49c2e4988c9102828972be1aa444711ce12221ca31f61ee49d2b)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x200000000000000000000004003210004000200040000000000000000001, 0x200808000c504924e0415a0900000000000000000) :=
(br 83
(k 1 1 0xbf)
(k 5 10 0x534998184688ce1ed6714d2764cc678ab2b48d9110a78f75ac9d95922248cb30958bf0ee938b91b621ca3))

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x200000000000000000000004003210004000200040000000000000000001, 0x200808000c504924e041520900000000000000000) :=
(br 79
(k 3 6 0x17e59a4e57c3d8a7)
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x200000000000000000000004003210004000200040000000000000000001, 0x200808000c504924e041520100000000000000000) :=
(br 71
(k 5 10 0x939aa25cac86a87b92228c750f71ae438bf0b92345389f)
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x200000000000000000000004003210004000200040000000000000000001, 0x200008000c504924e041520100000000000000000) :=
(br 151
(k 4 6 0x6d8a70f723c3dc4f8a72445c887)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x200000000000000000000004003210004000200040000000000000000001, 0x200000000c504924e041520100000000000000000) :=
(br 143
(k 4 6 0x13d57c96a420cfa4e679222462fca3)
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200000000000000000000004003210004000200040000000000000000001, 0x200000000c504924c041520100000000000000000) :=
(br 97
(k 3 6 0x35c4f92b14e93923)
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x20000000000000000000020c001210004000200040000000000000000001, 0x200000020c504924c041520100000000000000000) :=
(br 189
(k 5 12 0x1591aa36caf1ae28c8f88f25e22636d4f13b1b64bca714f1ce2cc538ab20a4ec9f)
(k 4 7 0xdb19b27635482aca53c66c9f))

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x20000000000000000000000c001210004000200240000000000000000001, 0x202000020c504924c0415a0100000000000000000) :=
(br 157
(k 3 7 0x584a991b1c639c978b3)
(k 5 9 0x165534cf23e2fc564344c8aca39d3d1671ee344ac8478bf19e57d4927a9692b0f72d654d2f))

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x20000000000000000000000c001210004000200240000000000000000001, 0x202000020c504924c041520100000000000000000) :=
(br 79
(k 3 7 0x2c29d92b2424bc9891f)
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x20000000000000000000000c001210004000200040000000000000000001, 0x202802020c504924c041720902008000000000000) :=
(br 86
(k 4 8 0x6788315e35c738c35ac53d11)
(k 5 10 0xb34eca994f29a0ee6452d03f4fc01a4892108394f1664892144435c619022426d8bd92119471))

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x20000000000000000000000c001210004000200040000000000000000001, 0x202802020c504924c041720900008000000000000) :=
(br 61
(k 3 5 0x56883a764449892d)
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x20000000000000000000000c001210004000200040000000000000000001, 0x202002020c504924c041720900008000000000000) :=
(br 151
(k 4 8 0x24233c4389f0f64b4888d5)
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x20000000000000000000000c001210004000200040000000000000000001, 0x202002020c504924c041720100008000000000000) :=
(br 71
(k 5 7 0x5ac88922678490b588e618034d507112229c888f22e49f)
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x20000000000000000000000c001210004000200040000000000000000001, 0x202002020c504924c041720100000000000000000) :=
(br 51
(k 4 7 0x17e4f87b10e23e4686a91e27639c83)
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x20000000000000000000000c001210004000200040000000000000000001, 0x202000020c504924c041720100000000000000000) :=
(br 141
(k 3 4 0x10e2fc82949)
closed1_87)

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x20000000000000000000000c001210004000200040000000000000000001, 0x202000020c504924c041520100000000000000000) :=
(br 81
closed1_82
closed1_88)

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x20000000000000000000000c001210004000200040000000000000000001, 0x200000020c504924c041520100000000000000000) :=
(br 153
closed1_80
closed1_89)

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x200000000000000000000004001210004000200040000000000000000001, 0x200000020c504924c041520100000000000000000) :=
(br 147
closed1_90
(k 5 10 0x5186b17eb388f0a335c7d8a98d52368f89ea5611e28c888e71f627d33))

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x200000000000000000000004001210004000200040000000000000000001, 0x200000000c504924c041520100000000000000000) :=
(br 133
closed1_79
closed1_91)

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200000000000000000040000001210004000200040000100000000000001, 0x200040020c504924c041500100000000000000000) :=
(br 145
(k 4 11 0xf71ae254c297912f5447d9310bf46c9f92b)
(k 5 10 0x26c46818c958c326ca88fb354354478b912154439c9b4bc59c7392f17e484a78b911a26d1b))

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200000000000000000040000001210004000200040000100000000000001, 0x200040000c504924c041500100000000000000000) :=
(br 133
(k 3 4 0x8f12d4acaf93d)
closed1_93)

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200000000000000000040000001210004000200040000000000000000001, 0x200040020c505924c041520100100000000000000) :=
(br 71
(k 4 10 0x534308d51ae344354a49ee27c1aa8393148c8d869)
(k 5 10 0x246125071ee2462fc48cd72421ae48c958cf1f6418b33542428391b262a689f))

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x200000000000000000040000001210004000200040000000000000000001, 0x200040020c504924c041520100100000000000000) :=
(br 112
(k 3 6 0x45c7b86a91e1eca6921)
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x200000000000000000040000001210004000200040000000000000000001, 0x200040020c504924c041500100100000000000000) :=
(br 77
(k 4 8 0x1ae2cc7d9aa0b31a26a8ed18622c8f06a9ee39d2f)
closed1_96)

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x200000000000000000040000001210004000200040000000000000000001, 0x200040000c504924c041500100100000000000000) :=
(br 133
(k 4 9 0x11e6789113630c7b8d714f25e48c4bcb325a9593d)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x200000000000000000040000001210004000200040000000000000000001, 0x200040000c504924c041500100000000000000000) :=
(br 56
closed1_94
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x200000000000000000040000001210004000200040000000000000000001, 0x40000c504924c041500100000000000000000) :=
(br 161
(k 5 12 0x90820e3b52f27a90ae61171ae83abe2427d93325a2e64b48391b4ac4149889b2363ed13)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x200000000000000000000200001210004000200040000000000000000001, 0x4000441440004c504924c141500100000000000000000) :=
(br 74
(k 5 10 0xa89432e653c50c8f9532f26055f0713ec17c9f92f29e4d8505271368890b)
(k 5 13 0x23c8f99e9094329238c7d87da0e25c1c29094929e6b86193e1ae344db))

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x200000000000000000000200001210004000200040000000000000000001, 0x4000441040004c504924c141500100000000000000000) :=
(br 150
(k 4 11 0x708592421c49f9792be50c6d90b15f2a642c95)
closed1_101)

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x200000000000000000000200001210004000200040000000000000000001, 0x441040004c504924c141500100000000000000000) :=
(br 178
(k 5 13 0x518db0a8949136839171ce4a858488883af654527136a692d21625a708968ca11f24e6d876a2656543)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x200000000000000000000200001210004000200040000000000000000001, 0x440040004c504924c141500100000000000000000) :=
(br 152
(k 3 5 0x49c8ba22b297d)
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x200000000000000000000200001210004000200040000000000000000001, 0x400040004c504924c141500100000000000000000) :=
(br 158
(k 4 6 0x22220450c9389b5947092f)
closed1_104)

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x200000000000000000000200001210004000200040000000000000000001, 0x400040004c504924c041500100000000000000000) :=
(br 92
(k 4 6 0x14628626c83a7a49c28c65)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x200000000000000000000200001210004000200040000000000000000001, 0x400040000c504924c041500100000000000000000) :=
(br 130
(k 5 13 0x1f633c49c8b88124244cad53429a27ccf4bc35426c912162e48f1b63242bd310d51ce2b543)
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000004000000000001, 0x402852000c504924c041500100000000000000000) :=
(br 150
(k 3 4 0x9393153565)
(k 5 15 0xe4768952b62b4a39050db17ea18a693d54468a4e17e33c8fa6210549c4690b4ec3b482a5629225523))

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000004000000000001, 0x402842000c504924c041500100000000000000000) :=
(br 144
(k 3 5 0x11f1722b44a871)
closed1_108)

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000004000000000001, 0x402840000c504924c041500100000000000000000) :=
(br 141
(k 5 10 0x49ca69310e20bf594b91a220a6dc9111f19e2fc82b3e20ad8921)
closed1_109)

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000004000000000001, 0x402040000c504924c041500100000000000000000) :=
(br 151
(k 3 5 0x911361c4688b9)
closed1_110)

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x200000000000000000000000001610004000200240000000000000000001, 0x402040000c505924c041500100004000000000000) :=
(br 161
(k 4 6 0x4bc4f89797e256a48a68d557c49c7389f1c629cdb)
(k 5 11 0x2360b929aa093b2624f456a4e102324618e726c49c3249b13e9783092f2362448d))

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x443450004c505924c041504100004000000000000) :=
(br 106
(k 5 12 0x23e33c2cd2b0b315a18c30951192a09112360ee5f84acf726c2923eca1a4e4acd7)
(k 3 5 0x524c4818d275348592b))

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x443450004c505924c041500100004000000000000) :=
(br 74
(k 5 7 0x6545595f0a71ce2fd650d51a213e6189b0a497b5044d9ee35d4d)
closed1_113)

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x442450004c505924c041500100004000000000000) :=
(br 152
(k 4 5 0x19e51c7b91f0bf09f53495)
closed1_114)

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x442440004c505924c041500100004000000000000) :=
(br 144
(k 4 6 0x47c36c76a4e4ac13649c38a9a4a8b9)
closed1_115)

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x442040004c505924c041500100004000000000000) :=
(br 150
(k 5 14 0x2fc4ac318fb3549d95304738c1d4710a71ce41cc30ce0cf25620c4f9aa4389392120e6b8718bf26c39cb9)
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x402040004c505924c041500100004000000000000) :=
(br 158
(k 4 7 0x24e839431ce47c4bc739211ee4a8b3)
closed1_117)

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x402040000c505924c041500100004000000000000) :=
(br 130
closed1_112
closed1_118)

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x402040000c504924c041500100004000000000000) :=
(br 112
(k 4 9 0xaf9aa50c8d8a71ce1b6978d10d511e39c9f)
closed1_119)

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x200000000000000000000000001210004000200240000000000000000001, 0x402040000c504924c041500100000000000000000) :=
(br 50
closed1_111
closed1_120)

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x200000000000000000000000001610004000200040000000000000000001, 0x443840000c504924c041700900008000000000000) :=
(br 161
(k 4 9 0x24e06a9b68f8fb484a492b27e17e2cc9f)
(k 5 10 0x29847c53256a4821141256908a693b5ec5345794914d2c24ed210b6568a094d2923d829a2b51b24513))

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x200000000000000000000000001610004000200040000000000000000001, 0x443040000c504924c041700900008000000000000) :=
(br 151
(k 3 4 0x2545f8a68bf2b447c7b)
closed1_122)

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x200000000000000000000000001610004000200040000000000000000001, 0x403040000c504924c041700900008000000000000) :=
(br 158
(k 3 6 0x524978b9244b0943)
closed1_123)

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x200000000000000000000000001610004000200040000000000000000001, 0x402040000c504924c041700900008000000000000) :=
(br 152
(k 3 5 0x619224844d943)
closed1_124)

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x200000000000000000000000001610004000200040000000000000000001, 0x402040000c504924c041700100008000000000000) :=
(br 71
(k 5 10 0x8f8fb0ae2e55d26254424e2c8fb1720e147d4927a48c30d310a74bc91)
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x200000000000000000000000001610004000200040000000000000000001, 0x402040000c504924c041700100000000000000000) :=
(br 51
(k 3 6 0x9593b2822b498943)
closed1_126)

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x200000000000000000000008001210004000200045000000000000000001, 0x442052024c504924c041720100100000000000000) :=
(br 6
(k 4 5 0xa09312222a24c45383d93111ced)
(k 5 10 0x68a5a504b59aa1c61547b0d523ca992f07ba8239cbc8350f64c46884787b3b59f))

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x200000000000000000000000001210004000200045000000000000000001, 0x442052024c504924c041720100100000000000000) :=
(br 147
closed1_128
(k 2 2 0x538f7))

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x200000000000000000000000001210004000200045000000000000000001, 0x442052024c504924c041720100000000000000000) :=
(br 56
(k 5 14 0x49cd886a8054308570c62acd50d26d8ad2460ea97a82096a4e48c95aca88931)
closed1_129)

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x200000000000000000000000001210004000200045000000000000000001, 0x442050024c504924c041720100000000000000000) :=
(br 141
(k 3 4 0x3545787114115e39d4d)
closed1_130)

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x200000000000000000000000001210004000200045000000000000000001, 0x442050024c504924c041700100000000000000000) :=
(br 77
(k 3 7 0x2bc6b8c314e2fc738c9)
closed1_131)

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x200000000000000000000000001210004000200044000000000000000001, 0x442050024c504924c041700100000000000000000) :=
(br 72
closed1_132
(k 5 11 0x3d965444568d511e9388b8568a789f18c2387b11e9390e35c6189791129e5949b))

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x200000000000000000000000001210004000200044000000000000000001, 0x442040024c504924c041700100000000000000000) :=
(br 144
(k 5 10 0xad22224e2826a8711ae24e4ecc314126c98a9a0e235c4da5a30a4b4af)
closed1_133)

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x200000000000000000000000001210004000200044000000000000000001, 0x442040004c504924c041700100000000000000000) :=
(br 133
(k 5 12 0xd529a4442b260ca69aa4448d8ed14e27c9112d262908968a692147c8f)
closed1_134)

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x200000000000000400000000001210004000200041000000000000000001, 0x442040204c504924c041704100404000000000000) :=
(br 143
(k 5 9 0x5049685f1ee3843dc2994d18638824c4f8c30fc559b625a85861)
(k 5 13 0x60d9b2fe0e24ed8d2f634496a4e48c8d83c8690e24da0e28646d2b))

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x200000000000000400000000001210004000200041000000000000000001, 0x442040004c504924c041704100404000000000000) :=
(br 137
(k 3 4 0x2c8611c541)
closed1_136)

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x200000000000000400000000001210004000200041000000000000000001, 0x442040004c504924c041704100004000000000000) :=
(br 58
(k 5 9 0x2223b8075492f226c3c9aa26246c7104711627c3c91e09b1aaa68d117238513)
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1_139 : ClosedState 0 238 (0x200000000000000400000000001210004000200041000000000000000001, 0x442040004c504924c041704100000000000000000) :=
(br 50
(k 3 4 0x9fa3627c8f)
closed1_138)

set_option maxHeartbeats 8000000 in
private theorem closed1_140 : ClosedState 0 238 (0x200000000000000400000000001210004000200040000000000000000001, 0x442040004c504924c041704100000000000000000) :=
(br 72
closed1_139
(k 4 8 0x8394323e1a221c318e113623e419aa1361c465))

set_option maxHeartbeats 8000000 in
private theorem closed1_141 : ClosedState 0 238 (0x200000000000000000000000001210004000200041000000000000000001, 0x4001442040004c504934c041704100000000000000000) :=
(br 56
(k 5 12 0x286968fb29a44c8f87b8bf4bc1ee3b54129a67d272a229a48c5451f2ba49cdb05fa828d879)
(k 5 7 0x47c93a5a09b4448f8e15e4a68a091111a11a18c4fa860f20348f14d42c59))

set_option maxHeartbeats 8000000 in
private theorem closed1_142 : ClosedState 0 238 (0x200000000000000000000000001210004000200041000000000000000001, 0x4001442040004c504924c041704100000000000000000) :=
(br 104
(k 2 2 0x41c47d27)
closed1_141)

set_option maxHeartbeats 8000000 in
private theorem closed1_143 : ClosedState 0 238 (0x200000000000000000000000001210004000200041000000000000000001, 0x4000442040004c504924c041704100000000000000000) :=
(br 164
(k 5 10 0x619432f235c4783c8bf26d0710712725e42c708a630d1f25625e14cfb)
closed1_142)

set_option maxHeartbeats 8000000 in
private theorem closed1_144 : ClosedState 0 238 (0x200000000000000000000000001210004000200040000000000000000001, 0x4000442050004c504924c061705100000000000000000) :=
(br 164
(k 4 8 0x24ea193b04dafe3b4c1a5e5049584789f25e5054d)
(k 5 11 0xd112c791c29694123c2f89b040a5a5689685f1c25fc888ed29a26c83))

set_option maxHeartbeats 8000000 in
private theorem closed1_145 : ClosedState 0 238 (0x200000000000000000000000001210004000200040000000000000000001, 0x4000442050004c504924c041705100000000000000000) :=
(br 89
(k 3 4 0x24e47c9189f)
closed1_144)

set_option maxHeartbeats 8000000 in
private theorem closed1_146 : ClosedState 0 238 (0x200000000000000000000000001210004000200040000000000000000001, 0x4000442040004c504924c041705100000000000000000) :=
(br 144
(k 5 10 0x286899070c2bb2645412464bc5e4c892f47c071204c28e15042c2838db4bc9da9a2162bc70a5a2e26452b)
closed1_145)

set_option maxHeartbeats 8000000 in
private theorem closed1_147 : ClosedState 0 238 (0x200000000000000000000000001210004000200040000000000000000001, 0x4000442040004c504924c041704100000000000000000) :=
(br 72
closed1_143
closed1_146)

set_option maxHeartbeats 8000000 in
private theorem closed1_148 : ClosedState 0 238 (0x200000000000000000000000001210004000200040000000000000000001, 0x442040004c504924c041704100000000000000000) :=
(br 178
closed1_140
closed1_147)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001210004000200040000000000000000001, 0xc5049248041000000000000000000000) :=
(br 68
(br 80
(k 5 14 0x1c25689b25e28c3c8610b2315050aa0db055414a68811a44da4a07d99e828c609b4948d)
(br 70
closed1_8
(br 82
closed1_12
(br 98
closed1_14
(br 146
closed1_20
closed1_40)))))
(br 98
closed1_47
(br 82
closed1_59
(br 80
closed1_68
(br 146
(br 77
(k 5 12 0x57c538d70388ad56c648e3146738f70959455646b91119230d0b15e1ee53c648e71864fd230689ee3ed2f)
(br 161
closed1_73
closed1_92))
(br 162
closed1_100
(br 153
closed1_107
(br 81
closed1_121
(br 130
closed1_127
(br 158
(k 5 9 0x20e244b092122215ac2833d1128623c3292b23e1431364ad1124565)
(br 74
closed1_135
closed1_148)))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000050001000210004002040000000000000000000001, 0x4000000010c5059440100000000000000000000000) :=
(br 163
(k 4 10 0x63a2632c938e726e4ac4f823d191a6838cf)
(k 5 11 0x1372164944e9712aa2249c8f31132320d32ec79a0e3b49bab626e42d2b))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000010009000210004002040000000000000000000001, 0x4420000010c5059440900000000000000000000000) :=
(br 82
(k 3 4 0x448e911f1da9b935)
(k 5 11 0x31c1dab695926e1395b4ac925176639172245d4888aca4a3b48110b23eca85795914631cbe8ad1663a535))

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000010009000210004002040000000000000000000001, 0x4420000010c5059440100000000000000000000000) :=
(br 95
(k 1 1 0x10b)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000010001000210004002040000010000000000000001, 0x4420080030c5059640100400000000000000000000) :=
(br 153
(k 2 3 0x444aa92d)
(k 5 11 0xaf8feaa82acf3196ac92b1da1132361548ca3e41cb188f9730c65d8ed56c26aba8ad33a44547))

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000010001000210004002040000010000000000000001, 0x4420080010c5059640100400000000000000000000) :=
(br 133
(k 4 8 0x2aa4aca38cb2c64448d8bf)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000010001000210004002040000010000000000000001, 0x4420080010c5059640100000000000000000000000) :=
(br 82
(k 3 3 0xea232958bb)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000010001000210004002040000010000000000000001, 0x4420080010c5059440100000000000000000000000) :=
(br 105
(k 3 7 0x3cc448bf2163b495937)
closed2_5)

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000010001000210004002040000100000000000000001, 0x4420080010c5059440100000050000000000000000) :=
(br 86
(k 4 7 0x13720e26a2fc3a91712614513)
(k 5 9 0x14a1da47c754e441c31d132b223cbb044cbb3a4aca8e28e2ac8f9374ac494cb88d8ab58c9b9e619d4d49d))

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000010001000210004002040000100000000000000001, 0x4420080010c5059440100000010000000000000000) :=
(br 66
(k 4 5 0x2160fe3588f2322164b41fc9b13923db5)
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000000000000010001000210004002040000000000000000000001, 0x4420080010c5059440100000010000000000000000) :=
(br 68
closed2_8
(k 4 7 0x2562ec558932160ed23e2ac3b22e31d13))

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000010001000210004002040000000000000000000001, 0x4420080010c5059440100000000000000000000000) :=
(br 64
closed2_6
closed2_9)

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000010001000210004002040000000000000000000001, 0x4420000010c5059440100000000000000000000000) :=
(br 147
closed2_2
closed2_10)

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000010001000210004002040000000000000000000001, 0x4400000010c5059440100000000000000000000000) :=
(br 157
(k 3 7 0x464858e724e4ac8d937)
closed2_11)

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000010001000210004002040000000000000000000001, 0x4000000010c5059440100000000000000000000000) :=
(br 162
closed2_0
closed2_12)

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000010001000210004002040000000000000000000001, 0x10c5059440100000000000000000000000) :=
(br 166
(k 5 12 0x11334c4d8e926639c4aced23242c8f854d1f2164ac47d6722e4cd271171da39c2744d8e941d45)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000010001000210004002040000000000000000000001, 0x10c5059040100000000000000000000000) :=
(br 106
(k 4 8 0x23c47c999e61669587717617e23c4591b1763a8ad)
closed2_14)

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000000005000210004002040040000000000000000001, 0x101000010c5059040100400000000000000000000) :=
(br 143
(k 4 10 0x54c678a315a605351f64dca592d)
(k 5 11 0x16322e5c479844c7d99e27cbb2961026293526e3563229393542c1e62ed5927644c2b2518ad4ad33))

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000040001000210004002040040000000000000000001, 0x4101040010c7059040110400100000000000000000) :=
(br 131
(k 4 9 0x808cf2562ce204508d326a54c59c4799e31547)
(k 5 12 0x22645c9b97525616620242ca391913e3c8a117636c2849b11b4acd5))

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000040001000210004002040040000000000000000001, 0x4101040010c7059040110400000000000000000000) :=
(br 68
(k 2 2 0x4790f)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000040001000210004002040040000000000000000001, 0x101040010c7059040110400000000000000000000) :=
(br 166
(k 5 10 0xa38bb44c4d82ecaba8e8396d1f61aa8d8ada1613e43d2b)
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200000000000000000040001000210004002040040000000000000000001, 0x101040010c7059040100400000000000000000000) :=
(br 88
(k 4 8 0x6790f1ed471da42cba92b)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000040001000210004002040040000000000000000001, 0x101040010c5059040100400000000000000000000) :=
(br 121
(k 4 9 0x3544b1371cea388116633c41c8b93756c8592b)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000000041000210004002040040000000000000000001, 0x501040010c5059040100400000000000000000000) :=
(br 154
(k 4 11 0x564bc9770728f9471ce4048386a9594dc08d6d)
(k 5 11 0x1ec6a88f15b41c4496d20223e45ca3a160b30d62b44a907146408891628c88796d17e52c224444695649b))

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000000401000210004002040040000000000000000001, 0x100501440010c5059040110400000000000000000000) :=
(br 106
(k 3 6 0x1768993b1664dc69)
(k 5 10 0x7d8b31e60bf1f6348768aa24cad13323e314a3855126a68679421f64dd110ad29a0a144473821154a3))

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200000000000000000000401000210004002040040000000000000000001, 0x501440010c5059040110400000000000000000000) :=
(br 172
(k 4 8 0x2f26749b96113e2ec80824e8f9371a4f3)
closed2_23)

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200000000000000000000401000210004002040040000000000000000001, 0x501440010c5059040100400000000000000000000) :=
(br 88
(k 0 0 0x0)
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0xd07440010c5059040100400000000000000000000) :=
(br 186
(k 3 4 0xfb11945c73913)
(k 5 11 0x11f5341aa41c798b12c22468095918aaea6e0bf24e4444490b18a3ed5d08cab642c628db5353b))

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0x507440010c5059040100400000000000000000000) :=
(br 163
(k 5 7 0x22647c4491920e0d3604aca6e12725646483ac26754d)
closed2_26)

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0x505440010c5059040100400000000000000000000) :=
(br 153
(k 5 10 0x638e713e33c4491f23228e54d0709bab256cab8ad276798c589312720e45d6133a42d4d)
closed2_27)

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0x501440010c5059040100400000000000000000000) :=
(br 154
closed2_25
closed2_28)

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0x501040010c5059040100400000000000000000000) :=
(br 150
closed2_22
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0x101040010c5059040100400000000000000000000) :=
(br 162
closed2_21
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0x101000010c5059040100400000000000000000000) :=
(br 146
closed2_16
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0x100000010c5059040100400000000000000000000) :=
(br 152
(k 5 11 0x464858ab26a4cc4d88c85712e21634d171464dc95a3613517633c9989b216568a311e2c525)
closed2_32)

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200000000000000000000001000210004002040040000000000000000001, 0x100000010c5059040100000000000000000000000) :=
(br 82
(k 5 11 0x3f0f61acb31620d503a3c93623c204750d2134276ba9452562ec89)
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200000000000000000000001000210004002050004000000000000000001, 0x4104400110c5059040100040000000000000000000) :=
(br 141
(k 4 6 0x6791f1ec76841c8ca8a478cb)
(k 5 13 0x9c92b4045d89b24e5b48c8e715b19e2f4448bf2324acf31631161dccb0fb2264ac809311568e8ed))

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200000000000000000000001000210004002050004000000000000000001, 0x4104400010c5059040100040000000000000000000) :=
(br 136
(k 1 1 0x139)
closed2_35)

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200000000000000000000001000210004002050004000000000000000001, 0x4100400010c5059040100040000000000000000000) :=
(br 154
(k 3 4 0x43c8c8891390ba564cb)
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200000000000000000000001000210004002050004000000000000000001, 0x4100000010c5059040100040000000000000000000) :=
(br 150
(k 4 12 0x20e45c8f9312b239c9a8cb21e47457911)
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200000000000000000000001000210004002050004000000000000000001, 0x100000010c5059040100040000000000000000000) :=
(br 166
(k 4 8 0x8f2624ac6590f22211e47c449e62ea2f519)
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200000000000000000000001100210004002040004000000000000000001, 0x100400010c5059040110040000000000000000000) :=
(br 166
(k 3 6 0x1a48108a4d42e8bd)
(k 5 9 0x3144287920e4042148917a3a418a32c448ad2045585b55326e564a281085d1963a5791a535))

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200000000000000000000001100210004002040004000000000000000001, 0x100000010c5059040110040000000000000000000) :=
(br 150
(k 5 11 0x690bb10a51c2e92b21e3090115a0568d20b4212024494d)
closed2_40)

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200000000000000000000041000210004002040004000000000000000001, 0x100001010c5059040110040000000000000000000) :=
(br 155
(k 3 6 0x41c8d9114d44d8ed)
(k 5 10 0x8d8e720e514318ab10725619e448ed1633a45f91734c3168f94721e8582fd5f13e43c9b))

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200000000000000000000001000210004002040004100000000000000001, 0x100421010c5059040110042050000000000000000) :=
(br 163
(k 4 9 0x9c83d8cf18a15c8f9171468d8ad)
(k 5 8 0x2ec1cc8d9e60771ce3a46328c0c54e4748723b4cb08d9da4d4738e920e3d842c939da1fcad))

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200000000000000000000001000210004002040004100000000000000001, 0x100401010c5059040110042050000000000000000) :=
(br 145
(k 3 7 0x1fc878c51461ec748e7)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200000000000000000000001000210004002040004100000000000000001, 0x100401010c5059040110040050000000000000000) :=
(br 73
(k 4 8 0x34ca28838e71d22f48b87b10b47d1b)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200000000000000000000001000210004002040004100000000000000001, 0x100401010c5059040110040040000000000000000) :=
(br 64
(k 4 7 0x12e2fc3f8510c228c0f455)
closed2_45)

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200000000000000000000001000210004002040004100000000000000001, 0x100401010c5059040110040000000000000000000) :=
(br 66
(k 3 6 0x2bc559231993b4a6893)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000010000000000001, 0x100401030c5059040110040100000000000000000) :=
(br 77
(k 2 2 0x55879)
(k 5 12 0xcf0878a62b49392b17e0ae409da0512b2898cb20e15c8b93751c4d53302b5353b45da3e15a18493))

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000010000000000001, 0x100401010c5059040110040100000000000000000) :=
(br 133
(k 2 2 0x308ed)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200000000000000000000001000210004002040004010000000000000001, 0x100401030c5059240110040140010000000000000) :=
(br 141
(k 4 8 0x12b2c22fc8e88f9e62b483917)
(k 5 10 0x23ebc8ed18a27c196628ed15a444791112764dc9892b20e2b5631372560542ed3518c1113b4628f22ed27))

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200000000000000000000001000210004002040004010000000000000001, 0x100401010c5059240110040140010000000000000) :=
(br 133
(k 3 4 0x2362fc56911)
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200000000000000000000001000210004002040004010000000000000001, 0x100401010c5059040110040140010000000000000) :=
(br 105
(k 3 6 0x49c41c79a8e42ca68ed)
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200000000000000000000001000210004002040104000000000000000001, 0x108401010c5059040112040150010000000000000) :=
(br 162
(k 4 8 0x771d25cc9588b89c92726a80a0e32c858bd)
(k 5 10 0x1011da314b091d32e22e23cb690b26a39c8fa362022029a93324e8392b))

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200000000000000000000001000210004002040104000000000000000001, 0x100401010c5059040112040150010000000000000) :=
(br 155
(k 4 8 0x55441c6b2563b46286293e4cc4e51f)
closed2_53)

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x108401010c5059040112140150010000000000000) :=
(br 79
(k 1 1 0x145)
(k 5 9 0x3b8e720e34c62800d530724443b49317a4784787b0c62fc5e91146c43c918878bf19e2ec930c62f545))

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x100401010c5059040112140150010000000000000) :=
(br 155
(k 4 7 0x6113558427d4517a314c0911)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x100401010c5059040112040150010000000000000) :=
(br 80
closed2_54
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x100401010c5059040110040150010000000000000) :=
(br 85
(k 0 0 0x0)
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x100401010c5059040110040140010000000000000) :=
(br 64
closed2_52
closed2_58)

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x100401010c5059040110040100010000000000000) :=
(br 66
(k 5 12 0x23a204a28bb11623626e2ad2b20e05d23a5e5472b2a288b1d262856a162163f89b)
closed2_59)

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x100401010c5059040110040100000000000000000) :=
(br 52
closed2_49
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x100401010c5059040110040000000000000000000) :=
(br 68
closed2_47
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200000000000000000000001000210004002040004000000000000000001, 0x100001010c5059040110040000000000000000000) :=
(br 150
closed2_42
closed2_62)

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200000000000000000040001000210004002050000000000000000000001, 0x100040010c7059040100044000000000000000000) :=
(br 156
(k 5 10 0x5e91741c5f8ed23c43c8b87732c41ccf15611e1ec2e86126246ca5)
(k 5 9 0xcf0cf26e1dc4399649c17a33c5d29a2024ba0e21e738bf))

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200000000000000000040001000210004002050000000000000000000001, 0x100040010c5059040100044000000000000000000) :=
(br 121
(k 3 3 0x1560f24792b)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200000000000000000040001000210004002050000000000000000000001, 0x100000010c5059040100044000000000000000000) :=
(br 146
(k 3 3 0x19e176858c5)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200000000000000000000001000210004002050000000000000000000001, 0x4500040010c5059040100044000000000000000000) :=
(br 156
(k 5 8 0x8d90111e4dc4c4b68b6a6e26e34c88ab21ce33d7d574266404892ac2ac46c55b325f535)
(k 5 11 0x47c5f91126241c4acb891d20e47cba94746c25a2ea6e0678ee8d93b26e564888bf1129a8ab))

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200000000000000000000001000210004002050000000000000000000001, 0x500040010c5059040100044000000000000000000) :=
(br 166
(k 5 14 0x4cc8794712b17651c938f321e41c511472228b89d92722ed88879262622ac44a5a28e4cc55a3a1ce5f559)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200000000000000000000001000210004002050000000000000000000001, 0x500000010c5059040100044000000000000000000) :=
(br 146
(k 5 7 0x2c64ec9b85293b2ec2ea9390715926a46d1f4e426e798ab1769982ad3323642d2b)
closed2_68)

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x200000000000000000000001000210004002050000000000000000000001, 0x100000010c5059040100044000000000000000000) :=
(br 162
closed2_66
closed2_69)

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x2000000000000000000c0001000210004002040000000000000000000001, 0x20100080010c50590c4110044000000000000000000) :=
(br 115
(k 4 7 0x9b26a24c5d8c24ac40477)
(k 5 10 0x3ba26554ad89f15f3a43a44fa624ac1dc6d89f4dc26c9a9791a61dc4f84b90f10e1dc1dc9f40507))

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x2000000000000000000c0001000210004002040000000000000000000001, 0x100080010c50590c4110044000000000000000000) :=
(br 169
(k 2 2 0x8390f)
closed2_71)

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x2000000000000000000c0001000210004002040000000000000000000001, 0x100000010c50590c4110044000000000000000000) :=
(br 147
(k 3 6 0x1da6aa264c47992b)
closed2_72)

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x2000000000000000000c0001000210004002040000000000000000000001, 0x100000010c5059044110044000000000000000000) :=
(br 103
(k 4 11 0x41cd30c6509271964644b850ace09e95931)
closed2_73)

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x2000000000000000000c0001000210004002040000000000000000000001, 0x100000010c5059040110044000000000000000000) :=
(br 98
(k 5 9 0x11e43caca2e5c47484789890726a4adab24ea6874a7619625c8d91d25627ccf)
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x200000000000000000040401000210004002040000000000000000000001, 0x900000030c5059064110044000000000000000000) :=
(br 89
(k 4 8 0x4fa025e4348a12b62ea9391b)
(k 5 11 0x17e2248e93906a90726e5089f1562942843d9f6808464a6a0e4dc79ab61132624dd012363b45d))

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x200000000000000000040401000210004002040000000000000000000001, 0x900000030c5059044110044000000000000000000) :=
(br 101
(k 1 1 0xed)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200000000000000000040401000210004002040000000000000000000001, 0x900000030c5059040110044000000000000000000) :=
(br 98
(k 3 6 0x8095912643c5f89f)
closed2_77)

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200000000000000000040401000210004002040000000000000000000001, 0x900000010c5059040110044000000000000000000) :=
(br 133
(k 0 0 0x0)
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200000000000000020040001000210004002040000000000000000000001, 0x904400030c5059040910044000000000000000000) :=
(br 147
(k 5 10 0x1751a6256679af0ed2d62ec4050718a45c8e8cf57c20e2ec698ed57ca5)
(k 4 11 0x57c24c809232562564f95722e4650713b18a9b8ed))

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x200000000000000020040001000210004002040000000000000000000001, 0x904400030c5059040110044000000000000000000) :=
(br 95
(k 4 10 0x4dcac91d08f2243088b99e3b41aa808ed49c628e9)
closed2_80)

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x200000000000000000040001000310004002040000000000000000000001, 0x1000200924400030c5159040110044100000000000000000) :=
(br 80
(k 5 10 0x2365d46586a9375648391d10749c0d526d171ce33c628cb21e49d83)
(k 5 10 0x7390f20e2fc318839264749b10712613723c7992b5647691d27c3cc5f89b06232ca5))

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x200000000000000000040001000310004002040000000000000000000001, 0x1000200924400030c5159040110044000000000000000000) :=
(br 68
(k 3 5 0xa11da584ca91d)
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x200000000000000000040001000310004002040000000000000000000001, 0x1000200924400030c5059040110044000000000000000000) :=
(br 116
(k 2 2 0xaf8fb)
closed2_83)

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x200000000000000000040001000310004002040000000000000000000001, 0x1000200904400030c5059040110044000000000000000000) :=
(br 157
(k 5 11 0xe95848c92b2da46c9b827c7711246474b064e4d08f3)
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x200000000000000000040001000310004002040000000000000000000001, 0x200904400030c5059040110044000000000000000000) :=
(br 188
(k 2 3 0x43c678d5)
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x200000000000000000040001000210004002040000000000000000000001, 0x200904400030c5059040110044000000000000000000) :=
(br 128
closed2_86
(k 5 9 0x2be4dc4f8cf1aa43c6585d93119646c9388923abc92b))

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x200000000000000000040001000210004002040000000000000000000001, 0x904400030c5059040110044000000000000000000) :=
(br 173
closed2_81
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x200000000000000000040001000210004002040000000000000000000001, 0x904400010c5059040110044000000000000000000) :=
(br 133
(k 4 7 0x1763cc659310f343c4049590f1e6938e9)
closed2_88)

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x200000000000000000040001000210004002040000000000000000000001, 0x904000010c5059040110044000000000000000000) :=
(br 150
(k 4 12 0x95833cbb2564745f90b13ead883a023b473937)
closed2_89)

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x200000000000000000040001000210004002040000000000000000000001, 0x900000010c5059040110044000000000000000000) :=
(br 154
closed2_79
closed2_90)

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x200000000000000000040001000210004002040000000000000000000001, 0x100000010c5059040110044000000000000000000) :=
(br 163
closed2_75
closed2_91)

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x200000000000000000000001000210004002040000110000000000000001, 0x500004010c5059040110444000000000000000000) :=
(br 166
(k 5 9 0x154ac86913b1da4cc1554744c15457db51da438a98ed2168782a9b60aa43c3d)
(k 5 13 0x15b18907a5692d09304232c458ab12e3484b49a88b5649d8cb2ae4ac349630f62a995))

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x200000000000000000000001000210004002040000110000000000000001, 0x500000010c5059040110444000000000000000000) :=
(br 142
(k 3 6 0x3f8fb25656c5f933)
closed2_93)

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x200000000000000000000041000210004002040000010000000000000001, 0x500000010c5059040116444100000000000000000) :=
(br 79
(k 4 6 0x2324d47686991931c85937)
(k 5 13 0x20e42c10e5cc8f0d64dc3b9071ce23e3b48597e474a312b232184b31731da4acd3))

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x200000000000000000000041000210004002040000010000000000000001, 0x500000010c5059040114444100000000000000000) :=
(br 85
(k 0 0 0x0)
closed2_95)

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x200000000000000000000041000210004002040000010000000000000001, 0x500000010c5059040110444100000000000000000) :=
(br 86
(k 2 2 0x8c91d)
closed2_96)

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x200000000000000000000005000210004002040000010000000000000001, 0x500402010c5059040110444100010000000000000) :=
(br 28
(k 3 5 0x1e44b88c92b34231455)
(k 5 11 0x17610a9587910b18a2aaba8cf1762b4ab8428ad18ab1862a5614620e8f90b22c75))

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x200000000000000000000005000210004002040000010000000000000001, 0x500400010c5059040110444100010000000000000) :=
(br 141
(k 3 4 0xbb26a42c75)
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x200000000000000000000005000210004002040000010000000000000001, 0x500400010c5059040110444100000000000000000) :=
(br 52
(k 0 0 0x0)
closed2_99)

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x200000000000000000000001100210004002040000010000000000000001, 0x500440010c5059040110444100000000000000000) :=
(br 208
(k 3 4 0x2ea4cc83947)
(k 5 11 0x352da4c4ac8ba93320e32c569310cb315350ad19d3154d0c51aa24c3f8390c246c850592ba2b469))

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010400000000000001, 0x500441010c7059040110444140000000000000000) :=
(br 172
(k 3 5 0x11f2665549b92b)
(k 5 10 0x9a90b05122e1183925634c628938a323a2b5070510aa284da88398aa688599524e534d5))

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500641010c7059040914444140400000000000000) :=
(br 118
(k 4 8 0x24e4d48f91b0a24c465893)
(k 5 9 0x9a9331a64ecbb10743c858bc8c511d2668382a92747c9b93151c1e46a94d0ee28c9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500641010c7059040114444140400000000000000) :=
(br 95
(k 4 8 0x5e4aa9aa4448589d93727c8e8c5)
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500441010c7059040114444140400000000000000) :=
(br 149
(k 3 5 0x3546988f851314ac955)
closed2_104)

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500441010c7059040110444140400000000000000) :=
(br 86
(k 4 10 0x478cf0861fc4f89321646c638d5)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500441010c7059040110444140000000000000000) :=
(br 58
closed2_102
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500441010c7059040110444100000000000000000) :=
(br 66
(k 5 12 0x9891d10f1761d4ac91123a27c8398a1a43148d8690728587f)
closed2_107)

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500441010c5059040110444100000000000000000) :=
(br 121
(k 4 9 0x17e9a93315a8f93727628e9591d)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500440010c5059040110444100000000000000000) :=
(br 140
closed2_101
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500400010c5059040110444100000000000000000) :=
(br 146
closed2_100
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500000010c5059040110444100000000000000000) :=
(br 150
closed2_97
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500000010c5059040110444000000000000000000) :=
(br 68
closed2_94
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200000000000000000000001000210004002040000010000000000000001, 0x500000010c5059040110044000000000000000000) :=
(br 82
(k 5 10 0x1da6a91b18e858358428fe3b455a3e2ec47c8588f26e4cc969631964ac89)
closed2_113)

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200000000000000000000441000210004002040000000000000000000001, 0x500000010c5059040110044010000000000000000) :=
(br 73
(k 4 8 0xb191b5dcc3a3e51c73907)
(k 5 11 0x1812165651f1aa4dc46d0711f2ee3ec5f8e720e4dca30892ac224a50790ea41c7486915631c9f))

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200000000000000000000041000210004002040000100000000000000001, 0x10000000000504004010c5059040110044010000000000000000) :=
(br 218
(k 5 12 0x7693728e1a4a696d2322ec678929192da48d3b0c726e32c76ab215631d0b)
(k 4 6 0x14729a4dc928a511b26e4953b))

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200000000000000000000041000210004002040000100000000000000001, 0x504004010c5059040110044010000000000000000) :=
(br 204
(k 3 5 0xab21631c9b8d3)
closed2_116)

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x200000000000000000000041000210004002040000100000000000000001, 0x504000010c5059040110044010000000000000000) :=
(br 142
(k 0 0 0x0)
closed2_117)

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200000000000000000000041000210004002040000000000000000000001, 0x524004010c5059040110044110000000000000000) :=
(br 163
(k 5 7 0x11f26e4c426ca993758c8588f96b2224dcc70bab525351b)
(k 5 13 0x16b2023a4928f22851f1da39c69880a6e26223e45d5911f3b54d11921622e5e47690b56533))

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200000000000000000000041000210004002040000000000000000000001, 0x504004010c5059040110044110000000000000000) :=
(br 157
(k 4 9 0x15b22e31c9b8f234c5083a901156958fb)
closed2_119)

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200000000000000000000041000210004002040000000000000000000001, 0x504000010c5059040110044110000000000000000) :=
(br 142
(k 3 4 0x11b11b18e698ab)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x200000000000000000000041000210004002040000000000000000000001, 0x504000010c5059040110044010000000000000000) :=
(br 68
closed2_118
closed2_121)

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200000000000000000000041000210004002040000000000000000000001, 0x500000010c5059040110044010000000000000000) :=
(br 154
closed2_115
closed2_122)

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200000000000000000000001400210004002040000000000000000000001, 0x502400010c5059040112044010000000000000000) :=
(br 163
(k 4 13 0x5795f22e59caa90125634c4d85709b31c4f90f)
(k 5 11 0x22e4c4738ed21e15b4d43f89b107236628f209b56c56c7390f4d48924e4ac56495a9a2b649d3b))

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x200000000000000000000001400210004002040000000000000000000001, 0x500400010c5059040112044010000000000000000) :=
(br 153
(k 2 2 0x88953)
closed2_124)

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x200000000000000000000001400210004002040000000000000000000001, 0x500400010c5059040110044010000000000000000) :=
(br 85
(k 2 2 0x95907)
closed2_125)

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x200000000000000000000001000210004002040400100000000000000001, 0x500444010c5059040110044010000000000000000) :=
(br 154
(k 4 7 0xe62ac798591762a61ec6391b1429c821)
(k 5 9 0x4ac8fa722ea3a42fcad933216da8115742ec4e47491b2564dc9b1a642d55))

set_option maxHeartbeats 8000000 in
private theorem closed2_128 : ClosedState 0 238 (0x200000000000000000000001000210004002040400100000000000000001, 0x500404010c5059040110044010000000000000000) :=
(br 146
(k 3 5 0x2ec2d2b28f90b)
closed2_127)

set_option maxHeartbeats 8000000 in
private theorem closed2_129 : ClosedState 0 238 (0x200000000000000000000009000210004002040000100000000000000001, 0x500404010c5059040110444010000000000000000) :=
(br 166
(k 4 7 0x9d9355b48b9590ab266b0967)
(k 5 9 0xa32bc838e70af20e26c4b98e13b2aeae854cab959574928aa51c8f092961564565352463b4ab))

set_option maxHeartbeats 8000000 in
private theorem closed2_130 : ClosedState 0 238 (0x200000000000000000000401000210004002040000100000000000000001, 0x4d22684010c5059040110444010000000000000000) :=
(br 85
(k 3 4 0x28d3913949422cad)
(k 5 10 0x12e20239c4043a92e43c568e62c21e6085375648981545686920e2987b2b26385f863a2656493))

set_option maxHeartbeats 8000000 in
private theorem closed2_131 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0x4d26684010c5059040110444010000000000000000) :=
(br 155
(k 5 14 0x7688f8878c717a47d550d2464b68db2ba3b55909c8bd23eaa95d1968b923)
(k 5 8 0xae9594045d8ed34c3b48d98a0931d45e8ed2b64949b))

set_option maxHeartbeats 8000000 in
private theorem closed2_132 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0x4d22684010c5059040110444010000000000000000) :=
(br 154
closed2_130
closed2_131)

set_option maxHeartbeats 8000000 in
private theorem closed2_133 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0xd22684010c5059040110444010000000000000000) :=
(br 166
(k 5 8 0xb18d320e44c0b4c513611324cac8499592267696118a9a917)
closed2_132)

set_option maxHeartbeats 8000000 in
private theorem closed2_134 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0x522684010c5059040110444010000000000000000) :=
(br 163
(k 5 7 0x5688f08f29a31d5904d51f13674ac61261fc4d8d321633d1b)
closed2_133)

set_option maxHeartbeats 8000000 in
private theorem closed2_135 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0x522484010c5059040110444010000000000000000) :=
(br 149
(k 3 5 0x1da8f94710128e9b8ab)
closed2_134)

set_option maxHeartbeats 8000000 in
private theorem closed2_136 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0x520484010c5059040110444010000000000000000) :=
(br 153
(k 5 9 0x33c9589b95624a36c5ea3e31c18e2a8410d23149a89a95613515a5589328d13)
closed2_135)

set_option maxHeartbeats 8000000 in
private theorem closed2_137 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0x500484010c5059040110444010000000000000000) :=
(br 157
(k 5 10 0x51c9293508f31431c8d9a622e558ad9f611e28c8797e4ac314b68a3a3643c429591e649537)
closed2_136)

set_option maxHeartbeats 8000000 in
private theorem closed2_138 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0x500404010c5059040110444010000000000000000) :=
(br 147
closed2_129
closed2_137)

set_option maxHeartbeats 8000000 in
private theorem closed2_139 : ClosedState 0 238 (0x200000000000000000000001000210004002040000100000000000000001, 0x500404010c5059040110044010000000000000000) :=
(br 82
closed2_128
closed2_138)

set_option maxHeartbeats 8000000 in
private theorem closed2_140 : ClosedState 0 238 (0x200000000000000000000001000210004002040400000000000000000001, 0x504444010c5059040110044110400000000000000) :=
(br 170
(k 4 10 0x4f86909c82fd392623ca025e431d3326c6990b)
(k 5 9 0x8f14617e0fe8f93b0ed23ead820e50af2a38498ed4cc8c89891942d5d))

set_option maxHeartbeats 8000000 in
private theorem closed2_141 : ClosedState 0 238 (0x200000000000000000000001000210004002040400000000000000000001, 0x504444010c5059040110044110000000000000000) :=
(br 58
(k 4 8 0x2022ec428d3216aa8ed0f31462fc79)
closed2_140)

set_option maxHeartbeats 8000000 in
private theorem closed2_142 : ClosedState 0 238 (0x200000000000000000000001000210004002040400000000000000000001, 0x504404010c5059040110044110000000000000000) :=
(br 146
(k 4 6 0x13b2964dc9887f0508f22fc75)
closed2_141)

set_option maxHeartbeats 8000000 in
private theorem closed2_143 : ClosedState 0 238 (0x200000000000000000000001000210004002040400000000000000000001, 0x500404010c5059040110044110000000000000000) :=
(br 154
(k 4 8 0x20e3cc0ee3c8a12cc1f8bf13b0fe518cb)
closed2_142)

set_option maxHeartbeats 8000000 in
private theorem closed2_144 : ClosedState 0 238 (0x200000000000000000000001000210004002040000040000000000000001, 0x500404010c5059040110444110010000000000000) :=
(br 152
(k 5 11 0x10f17628c3b98a31c4f84789f26c8587684d84f08a55c8f0751cc6391b2165087f)
(k 5 11 0x8f0e61ec4f98a18a458bb00a0c4858284629571d4574ed17a0af19e3142b94d1d4768bd10479))

set_option maxHeartbeats 8000000 in
private theorem closed2_145 : ClosedState 0 238 (0x200000000000000000000001000210004002040000040000000000000001, 0x500404010c5059040110444110000000000000000) :=
(br 52
(k 5 8 0x3f82924a164bc8ad042d0f2363544f9362f6464a68ed24c79)
closed2_144)

set_option maxHeartbeats 8000000 in
private theorem closed2_146 : ClosedState 0 238 (0x200000000000000000000401000210004002040000000000000000000001, 0x100500404010c5059440110446150000000000000000) :=
(br 85
(k 0 0 0x0)
(k 5 12 0x12e31ced18a13b0e912e638cb1461ec98942808bf05095a4f8262809420f31d2808bf28c1d28086927d37))

set_option maxHeartbeats 8000000 in
private theorem closed2_147 : ClosedState 0 238 (0x200000000000000000000401000210004002040000000000000000000001, 0x100500404010c5059040110446150000000000000000) :=
(br 106
(k 3 7 0x1790824388b0d21eca1)
closed2_146)

set_option maxHeartbeats 8000000 in
private theorem closed2_148 : ClosedState 0 238 (0x200000000000000000000401000210004002040000000000000000000001, 0x500404010c5059040110446150000000000000000) :=
(br 172
(k 4 8 0x5f86b2a631c598c50d50cb2023cd3718e508ab)
closed2_147)

set_option maxHeartbeats 8000000 in
private theorem closed2_149 : ClosedState 0 238 (0x200000000000000000000401000210004002040000000000000000000001, 0x500404010c5059040110444150000000000000000) :=
(br 73
(k 4 6 0x18e8789995747c226508c5262a385086926631507)
closed2_148)

set_option maxHeartbeats 8000000 in
private theorem closed2_150 : ClosedState 0 238 (0x200000000000000000400001000210004002040000000000000000000001, 0x504404010c5059044110444150000000000000000) :=
(br 118
(k 5 8 0x10b10f4acb98e715f21e31cad93326c0a2478d5089aa63549b2562ad270878e951d61)
(k 5 8 0x4db361260c426841564a38ad098a8e47c8583c8af4cca1))

set_option maxHeartbeats 8000000 in
private theorem closed2_151 : ClosedState 0 238 (0x200000000000000000400001000210004002040000000000000000000001, 0x504404010c5059040110444150000000000000000) :=
(br 98
(k 5 12 0x4787b24c928ea0941d959056d072629c9251d22ec51c8b90746c11e1cc7521e2ed612b23c8ab)
closed2_150)

set_option maxHeartbeats 8000000 in
private theorem closed2_152 : ClosedState 0 238 (0x200000000000000004000001000310004002040000000000000000000001, 0x4d0640c030c5059040310544150010000000000000) :=
(br 73
(k 3 5 0x5640aa7491b45d39)
(k 5 9 0x9bab24c43b9070c717e46c6a848d072369b887a624d88796d20e5183cc8bab24c49f))

set_option maxHeartbeats 8000000 in
private theorem closed2_153 : ClosedState 0 238 (0x200000000000000004000001000210004002040000000000000000000001, 0x4d0640c030c5059040310544150010000000000000) :=
(br 128
closed2_152
(k 3 4 0xafab29b917))

set_option maxHeartbeats 8000000 in
private theorem closed2_154 : ClosedState 0 238 (0x200000000000000004000001000210004002040000000000000000000001, 0x4d06404030c5059040310544150010000000000000) :=
(br 143
(k 3 5 0x3b88d98a27c5692b)
closed2_153)

set_option maxHeartbeats 8000000 in
private theorem closed2_155 : ClosedState 0 238 (0x200000000000000004000001000210004002040000000000000000000001, 0x4d06404030c5059040310444150010000000000000) :=
(br 80
(k 5 13 0x27c83843c9b18a034d9718a9cab23a489a6e19646d3113941d011372728f92b)
closed2_154)

set_option maxHeartbeats 8000000 in
private theorem closed2_156 : ClosedState 0 238 (0x200000000000000004000001000210004002040000000000000000000001, 0x4d06404030c5059040310444150000000000000000) :=
(br 52
(k 0 0 0x0)
closed2_155)

set_option maxHeartbeats 8000000 in
private theorem closed2_157 : ClosedState 0 238 (0x200000000000000004000001000210004002040000000000000000000001, 0x4d06404030c5059040110444150000000000000000) :=
(br 93
(k 3 6 0x1076045091b4043151f)
closed2_156)

set_option maxHeartbeats 8000000 in
private theorem closed2_158 : ClosedState 0 238 (0x200000000000000004000001000210004002040000000000000000000001, 0x4506404030c5059040110444150000000000000000) :=
(br 163
(k 4 8 0x17d1615648891f6043492b07498a34d31)
closed2_157)

set_option maxHeartbeats 8000000 in
private theorem closed2_159 : ClosedState 0 238 (0x200000000000000004000001000210004002040000000000000000000001, 0x4504404030c5059040110444150000000000000000) :=
(br 153
(k 4 6 0x3c86390726c499311611d241cc5)
closed2_158)

set_option maxHeartbeats 8000000 in
private theorem closed2_160 : ClosedState 0 238 (0x200000000000000004000001000210004002040000000000000000000001, 0x4504404010c5059040110444150000000000000000) :=
(br 133
(k 3 4 0x2364cc6a92b)
closed2_159)

set_option maxHeartbeats 8000000 in
private theorem closed2_161 : ClosedState 0 238 (0x200000000000000000000005000210004002040000000000000000000001, 0x44504404010c5059040110444150000000000000000) :=
(br 133
(k 0 0 0x0)
(k 5 11 0x45cb597909b9171421ec4fab2444c50bb4cc2b254cc51d21a4bc84e46aab293a3e0aa46c638d515934ccf))

set_option maxHeartbeats 8000000 in
private theorem closed2_162 : ClosedState 0 238 (0x200000000000000040000001000210004002040000000000000000000001, 0x44d07445010c5059040110444150000000000000000) :=
(br 155
(k 5 11 0xbea025b5392aeac8e922e1da9d9230bf18a2848b98120247d5b)
(k 4 7 0x1aa8fab23a4ab8b391324e24ead88095a42d3b))

set_option maxHeartbeats 8000000 in
private theorem closed2_163 : ClosedState 0 238 (0x200000000000000040000001000210004002040000000000000000000001, 0x44507445010c5059040110444150000000000000000) :=
(br 163
(k 5 8 0x1da7497927611f59d591616048383b95f14647c3cd590d23b537)
closed2_162)

set_option maxHeartbeats 8000000 in
private theorem closed2_164 : ClosedState 0 238 (0x200000000000000040000001000210004002040000000000000000000001, 0x44505445010c5059040110444150000000000000000) :=
(br 153
(k 4 6 0x9b126314a11952b23c93b)
closed2_163)

set_option maxHeartbeats 8000000 in
private theorem closed2_165 : ClosedState 0 238 (0x200000000000000040000001000210004002040000000000000000000001, 0x44504445010c5059040110444150000000000000000) :=
(br 152
(k 5 13 0x54c9d8d318a06914233c49cad54d392d6296ca9752b255c2e2ad93358442ccb)
closed2_164)

set_option maxHeartbeats 8000000 in
private theorem closed2_166 : ClosedState 0 238 (0x200000000000000040000001000210004002040000000000000000000001, 0x44504444010c5059040110444150000000000000000) :=
(br 140
(k 4 8 0x6290128e137404ad3125d4998e9)
closed2_165)

set_option maxHeartbeats 8000000 in
private theorem closed2_167 : ClosedState 0 238 (0x200000000000000000000001000210004002040000000000000000000001, 0x44504444010c5059040110444150000000000000000) :=
(br 174
closed2_166
(k 5 8 0xac91b4e4958ab2c22a6565370e91a646c5690b24e5653b))

set_option maxHeartbeats 8000000 in
private theorem closed2_168 : ClosedState 0 238 (0x200000000000000000000001000210004002040000000000000000000001, 0x44504404010c5059040110444150000000000000000) :=
(br 146
closed2_161
closed2_167)

set_option maxHeartbeats 8000000 in
private theorem closed2_169 : ClosedState 0 238 (0x200000000000000000000001000210004002040000000000000000000001, 0x4504404010c5059040110444150000000000000000) :=
(br 170
closed2_160
closed2_168)

set_option maxHeartbeats 8000000 in
private theorem closed2_170 : ClosedState 0 238 (0x200000000000000000000001000210004002040000000000000000000001, 0x504404010c5059040110444150000000000000000) :=
(br 166
closed2_151
closed2_169)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000000001000210004002040000000000000000000001, 0x10c5059040100000000000000000000000) :=
(br 160
closed2_15
(br 78
closed2_34
(br 74
(br 88
closed2_39
(br 140
closed2_41
closed2_63))
(br 88
closed2_70
(br 162
closed2_92
(br 64
closed2_114
(br 150
closed2_123
(br 142
closed2_126
(br 68
closed2_139
(br 82
closed2_143
(br 66
closed2_145
(br 154
closed2_149
closed2_170))))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000400000000000001, 0x4000c5449240041040001040060000000000) :=
(br 92
(k 1 1 0x111)
(k 5 9 0x308518a52841366191209b354929111426b84d8fb32c10b6d49b29e9884f53111221c1e8aea263548f))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000400000000000001, 0x4000c5449240041040001040040000000000) :=
(br 41
(k 5 9 0x988b911f2164f47ba4a3544f45c83d2247087b885a224c4a1)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000400000000000001, 0x4000c5049240041040001040040000000000) :=
(br 118
(k 0 0 0x0)
closed3_1)

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000004000001210004008400001000000000000000001, 0x400004000c5449240041040101440040000000000) :=
(br 38
(k 4 9 0x1651107217e529052ca2e4988e1)
(k 5 12 0x9b90b25a534251744681fc3d8991743492f2ba50498a0a0c61fc348e1294414528e11724c461))

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000004000001210004008400001000000000000000001, 0x4000c5449240041040101440040000000000) :=
(br 162
(k 4 8 0x19645c6788f2624144c8e1)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000000000000000001, 0x40004000c5449240041040101440040000000000) :=
(br 178
(k 5 11 0x1644e4a0aba1e85d34a10b644286c8a4a96882a8a0c31aca51252e42169290514653531)
(k 5 12 0x1328da0a41c5288397e4442e452a26272294cb11f19e518ca9410d467cd5))

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000000000000000001, 0x4000c5449240041040101440040000000000) :=
(br 158
closed3_4
closed3_5)

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000000000000000001, 0x4000c5449240041040001440040000000000) :=
(br 68
(k 5 12 0x2262865648589b172298cb0c20ba2ac309aa1344f45c46117e32c7094a1aa33c8f947246294fb)
closed3_6)

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000000000000000001, 0x4000c5049240041040001440040000000000) :=
(br 118
(k 3 5 0x3dc630d21840f489)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000000000000000001, 0x4000c5049240041040001040040000000000) :=
(br 58
closed3_2
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200000000000000000000000001210004008400001000000000000000001, 0xc5049240041040001040040000000000) :=
(br 142
(k 5 10 0xa28c92ca1462650515a1f632c5f94a27a1a94d25a272444285252da4f475)
closed3_9)

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200000000000000000000000001210404008000011000000000000000001, 0xc5049240441040001040040000000000) :=
(br 162
(k 0 0 0x0)
(k 5 12 0xab674aa94a0c49392861fd912943aa7a5342941ea3a3226a84447123a35411c6a87549c858aa9361752d))

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200000000000000000000000001210404008000401000000000000000001, 0x80000c5049240441050001040040000000000) :=
(br 161
(k 4 7 0x4687f39c5393713d0fe23d5f0979661fcbb)
(k 5 10 0x8892d22e224918e315a3544453708f22241c5d88fa162342ec6a94532d5f))

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200000000000000000000000001210404008000401000000000000000001, 0xc5049240441050001040040000000000) :=
(br 147
(k 5 10 0x9c8d62860e2615411aa4491125e25e5388384b9464bc8f0ad11e2bc87)
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200000000000000000000000001210404008000001000000000000000001, 0xc5049240441450401040040000000000) :=
(br 161
(k 4 7 0x838750a31ee554ad06a8ea649450a09111d4b3)
(k 5 11 0x8384d9aa4bca281b6888ea4bca297208f90e174aa89b20e3dc5190b354ad))

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200000000000000000000000001210404008000001000000000000000001, 0xc5049240441450001040040000000000) :=
(br 70
(k 4 9 0x2221c464438859354ca93d23a51451461)
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200000000000000000000000001210404008000001000000000000000001, 0xc5049240441050001040040000000000) :=
(br 82
closed3_13
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200000000000000000000000001210404008000001000000000000000001, 0xc5049240441040001040040000000000) :=
(br 76
closed3_11
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200000000000000000000000001210004008000011000000000000000001, 0x400000c5449240445040401440440000000000) :=
(br 82
(k 5 10 0x17e09c87a25c32945164e10590e21fc4dc6350c3229e85991f1c2aea4e1432aa47d630a751d0b)
(k 5 11 0x2e40e97122221649467823e38aba47492972128a7143222474829254f470945))

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200000000000000000000000001210004008000011000000000000000001, 0x400000c5449240445040401040440000000000) :=
(br 58
(k 5 9 0x28c57a824941944d9551691ae3ecaea825c82aa1fc49a825c471aba528e1)
closed3_18)

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200000000000000000000000001210004008000011000000000000000001, 0xc5449240445040401040440000000000) :=
(br 150
(k 5 9 0x18c5385391119e9e8e711e1112e47501281129c1947517e528889391c214a8f85287541c93)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x200000000000000000000000001210004008000011000000000000000001, 0xc5449240445040001040440000000000) :=
(br 70
(k 4 5 0x2222224955d28a0ea514d5)
closed3_20)

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x200000000000000000000000001210004008000011000000000000000001, 0xc5449240445040001040040000000000) :=
(br 46
(k 4 9 0x3887f04a384539454f43a861)
closed3_21)

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200000000000000000000000001210004008000011000000000000000001, 0xc5449240441040001040040000000000) :=
(br 86
(k 4 8 0x3f90514e0fe8f8ae9112926250b1ee4b4444cf)
closed3_22)

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200000000000000000000000001210004008000401100000000000000001, 0x80020c5449240445050001040040000000000) :=
(br 63
(k 5 11 0xd157c338a11c2354538538e30f64786aa8e30c2ac508e115f10e3ec318e11751b)
(k 4 7 0x5d24a538518bb1c41e83912d27a29ce1))

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200000000000000000000000001210004008000401100000000000000001, 0x20c5449240445050001040040000000000) :=
(br 147
(k 4 10 0x3130c558e317e2841e8e11411c2308a7)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200000000000000000000000001210004008000401100000000000000001, 0xc5449240445050001040040000000000) :=
(br 133
(k 5 9 0x2464dc5f8d115514e4952d2b250428c6a9861964cc9d9452824dcab)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200000000000000000000000001210004008000001100000000000000001, 0xc5449640445450001040040000000000) :=
(br 56
(k 4 6 0x2460ca1362e475344a2869)
(k 5 13 0xa308e618af07a1ec5d09b1563a9470752aa46c9328a075494348e128a508b9))

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200000000000000000000000001210004008000001100000000000000001, 0xc5449240445450001040040000000000) :=
(br 106
(k 4 8 0x3d8ba07255828c418ba4d94709b24c4b945)
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200000000000000000000000001210004008000001100000000000000001, 0xc5449240445050001040040000000000) :=
(br 82
closed3_26
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200000000000000000000000001210004008000001100000000000000001, 0xc5449240441050001040040000000000) :=
(br 86
(k 5 11 0x123174044168bf1422ac438630e252821c618a66a86188719e2aca385094a5050b)
closed3_29)

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200000000000000000000000401210004008000001000000000000000001, 0xc5449260441450101040040040000000) :=
(br 58
(k 4 8 0x10724a4f450a225c4708d1)
(k 5 14 0x17e4e499a4a4142f24445d0ca595270ad50c1942886920e4d8c91c21a24695507087b41c82a8a1465152d))

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200000000000000000000000401210004008000001000000000000000001, 0xc5449260441050101040040040000000) :=
(br 82
(k 4 5 0xee164468af97151438d2d)
closed3_31)

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200000000000000000000000401210004008000001000000000000000001, 0xc5449260441050101040040000000000) :=
(br 30
(k 2 2 0x59883)
closed3_32)

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200000000000000000000000401210004008000001000000000000000001, 0xc5449240441050101040040000000000) :=
(br 101
(k 4 9 0x2ac8b92328626c2e892835284568a5)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200000000000000000000040001210004008000401000000000000000001, 0x4000e5449240441050101040040000000000) :=
(br 97
(k 4 6 0x27a28c4444f8db1aa85893)
(k 5 10 0x631c25942fc710ca2ac4bca18e127a4985589f0e620436c9c8af23c42cad24e24e8884794341ca7))

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200000000000000000000040001210004008000401000000000000000001, 0x4000c5449240441050101040040000000000) :=
(br 125
(k 3 4 0x9e8c635429d43)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200000000000000000000040001210004008000101000000000000000001, 0x4000c5449240445450101040040000000000) :=
(br 146
(k 5 10 0x21c1a83249891149c6590b10b22233c770472228389789f0ba4f4558f726c75)
(k 4 7 0x26e11c619071072229e85193d14ebc923))

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200000000000000000000048001210004008000001000000000000000001, 0x200004000c5459240445570101040040000000000) :=
(br 106
(k 2 2 0x68875)
(k 5 12 0x8895925e3a85d27a3441731068f8af17e33ca315621630c6493e0c61a21894e0ea4e44f86523d65))

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200000000000000000000040001210004008000001000000000000000001, 0x200004000c5459240445570101040040000000000) :=
(br 147
closed3_38
(k 5 14 0x4dc26e6489f1864f4479114943252f29a5146585949b9a26a8ab))

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200000000000000000000040001210004008000001000000000000000001, 0x200004000c5459240445550101040040000000000) :=
(br 77
(k 5 11 0x1aa13720ebc93108e2ac750e230c08e4bc7528a5c8d1)
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200000000000000000000040001210004008000001000000000000000001, 0x4000c5459240445550101040040000000000) :=
(br 161
(k 5 11 0x4bc928f72e45f828c498ba688fb083992344a70c91a25989289b1063dc598bf262d093d)
closed3_40)

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200000000000000000000040001210004008000001000000000000000001, 0x4000c5449240445550101040040000000000) :=
(br 112
(k 0 0 0x0)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200000000000000000000040001210004008000001000000000000000001, 0x4000c5449240445450101040040000000000) :=
(br 80
closed3_37
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200000000000000000000040001210004008000001000000000000000001, 0x4000c5449240441450101040040000000000) :=
(br 86
(k 4 8 0xc34945d05d10b13633cd51021343904445d4953d)
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x200000000000000000000040001210004008000001000000000000000001, 0x4000c5449240441050101040040000000000) :=
(br 82
closed3_36
closed3_44)

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x200000000000000000040000001210004008000001000000000000000001, 0x404000c5449260441050101040040000000000) :=
(br 106
(k 4 9 0x4d8a18d11263844790b294468cf)
(k 5 12 0x92852836ca52fc294688e1106539651724784693d1862fc5c8712821ec4785d0e31ee4f48992529507))

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x200000000000000000040000001210004008000001000000000000000001, 0x404000c5449240441050101040040000000000) :=
(br 101
(k 5 8 0x1745f90729426644d2f1250963ed591331b61fd235e420e52aca1311b62ac7094a1953d)
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200000000000000000004000001210004008000401000000000000000001, 0x408404000e5449242441050101040040000000000) :=
(br 147
(k 4 4 0x15611e539070571b628d5d)
(k 5 13 0x712824c4216658ad11a28c42c468e145c9891305750cd111f29c29d110d127219615c8393957525))

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200000000000000000004000001210004008000401000000000000000001, 0x400404000e5449242441050101040040000000000) :=
(br 155
(k 3 7 0xfe2b488abe49ca08e1)
closed3_48)

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x200000000000000000004000001210004008000401000000000000000001, 0x400404000c5449242441050101040040000000000) :=
(br 125
(k 3 5 0x928a09111a2af943)
closed3_49)

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x200000000000000000004000001210004008000401000000000000000001, 0x400404000c5449240441050101040040000000000) :=
(br 97
(k 3 5 0x1fc518ac86749488907)
closed3_50)

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x200000000000000000004004001210004008000001000000000000000001, 0x4040400404000c5449240541450101040040000000000) :=
(br 97
(k 5 13 0x8391f2fe2e95d15f4e4b18652fa05d2fa9386715942d6b1024440949b)
(k 5 10 0x2b4468872fa2043a8a72223ec58c568684689423a8414a98ad12d390fb194ab))

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x200000000000000000004000001210004008000001000000000000000001, 0x4040400404000c5449240541450101040040000000000) :=
(br 146
closed3_52
(k 5 10 0x56a4e45ca107a4c415a1e9530b49564097d28e24d2f09785f15e5094923e2b43d8344ad0f54d))

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x200000000000000000004000001210004008000001000000000000000001, 0x40400404000c5449240541450101040040000000000) :=
(br 178
(k 2 2 0x49475)
closed3_53)

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x200000000000000000004000001210004008000001000000000000000001, 0x40400404000c5449240441450101040040000000000) :=
(br 92
(k 4 5 0x14720e4441d4829b624a414c3)
closed3_54)

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x200000000000000000004000001210004008000001000000000000000001, 0x400404000c5449240441450101040040000000000) :=
(br 170
(k 4 8 0x189384658d1172444828ad)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x200000000000000000004000001210004008000001000000000000000001, 0x400404000c5449240441050101040040000000000) :=
(br 82
closed3_51
closed3_56)

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x200000000000000000400000001210004008000001000000000000000001, 0x440404000c5449240441050101040040000000000) :=
(br 174
(k 5 10 0xb30b29562ccd1111284829411792622cc828ca2b441c8d)
(k 5 10 0xc4348cb2221a28384db0e58c59c8992720a0ba649115945683d))

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200000000000000400000000001210004008000401000000000000000001, 0x4440404000c5449240441050101040040000000000) :=
(br 152
(k 3 4 0x7b0e236d5d)
(k 5 11 0x5e46490b0ad8c35048588395f2269d89daa653ca385f8a72720e2a0a86ae82ac1e84a0e5a5))

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200000000000000400000000001210004008000001000000000000000001, 0x4440404000c5449240441450101040440000000000) :=
(br 58
(k 5 10 0x4c429c8391f5745794107a14e554d710b14e2226255d34a2be18453a8641cb9105131574d1)
(k 3 7 0x2e24e4408b9136ae83d))

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x200000000000000400000000001210004008000001000000000000000001, 0x4440404000c5449240441450101040040000000000) :=
(br 46
(k 3 6 0x4149c9a24441e925)
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200000000000000400000000001210004008000001000000000000000001, 0x4440404000c5449240441050101040040000000000) :=
(br 82
closed3_59
closed3_61)

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200000000000000000000004001210004008000001000400000000000001, 0x104004440404000c5449742441450101040040000000000) :=
(br 41
(k 4 6 0x5e5492ba32a414a11132b264887)
(k 5 11 0x11f22242ca48b95742893118438c42c4fa4e26c5594e1bd1724c46109f29d43))

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200000000000000000000004001210004008000001000400000000000001, 0x104004440404000c5449740441450101040040000000000) :=
(br 97
(k 2 2 0x26c19d31)
closed3_63)

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200000000000000000000004001210004008000001000400000000000001, 0x4004440404000c5449740441450101040040000000000) :=
(br 184
(k 3 5 0xe307a5742691b)
closed3_64)

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x200000000000000000000004001210004008000001000400000000000001, 0x4004440404000c5449640441450101040040000000000) :=
(br 104
(k 2 3 0x32cae881)
closed3_65)

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000400000000000001, 0x4004440404000c5449640441450101040040000000000) :=
(br 146
closed3_66
(k 4 6 0x94649412924c42229c95d2f20f555))

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000400000000000001, 0x4004440404000c5449240441450101040040000000000) :=
(br 106
(k 3 4 0x17926c1e8d1)
closed3_67)

set_option maxHeartbeats 8000000 in
private theorem closed3_69 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000400000000000001, 0x4004440404000c5449240441050101040040000000000) :=
(br 82
(k 5 13 0x15d27211122e4c4a38a7575272aa0db23c6581b0c21b62ec7f1661c468a86125574d2a1634270941)
closed3_68)

set_option maxHeartbeats 8000000 in
private theorem closed3_70 : ClosedState 0 238 (0x200000000000100000000000001210004008000001000000000000000001, 0x400000004004440404000c5449240441050101440040000000000) :=
(br 174
(k 5 11 0x8587191f216a193713b222b3841c7194aac814ad68d557c538cf20e9797d02fcd50e4309555245f531)
(k 4 7 0x35cac95515519246cb489a4c525))

set_option maxHeartbeats 8000000 in
private theorem closed3_71 : ClosedState 0 238 (0x200000000000100000000000001210004008000001000000000000000001, 0x4004440404000c5449240441050101440040000000000) :=
(br 210
(k 4 10 0xba354688812da0d549262568a5)
closed3_70)

set_option maxHeartbeats 8000000 in
private theorem closed3_72 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000000000000000001, 0x4004440404000c5449240441050101440040000000000) :=
(br 188
closed3_71
(k 5 10 0x14a11317e1ec82a4a046a72508e1262529951aaae8b9))

set_option maxHeartbeats 8000000 in
private theorem closed3_73 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000000000000000001, 0x4004440404000c5449240441050101040040000000000) :=
(br 58
closed3_69
closed3_72)

set_option maxHeartbeats 8000000 in
private theorem closed3_74 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000000000000000001, 0x4440404000c5449240441050101040040000000000) :=
(br 178
closed3_62
closed3_73)

set_option maxHeartbeats 8000000 in
private theorem closed3_75 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000000000000000001, 0x440404000c5449240441050101040040000000000) :=
(br 166
closed3_58
closed3_74)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200000000000000000000000001210004008000001000000000000000001, 0xc5049240041040001040040000000000) :=
(br 94
closed3_10
(br 118
closed3_17
(br 76
closed3_23
(br 68
closed3_30
(br 142
closed3_34
(br 150
closed3_45
(br 162
closed3_47
(br 158
closed3_57
closed3_75))))))))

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


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, true), (78, false), (42, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, true), (78, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, true), (112, false), (92, false), (97, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, true), (78, false), (54, false), (42, false), (60, false), (72, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2.result
