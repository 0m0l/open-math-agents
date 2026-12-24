import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H4.R1.H1
-- Credit: @GusEllerm

/-!
Branching certificates for `Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.R1.H4.R1.H1` (cells 0, 110, 237 red and 111, 126, 127 blue).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` / `Green14.W_3_16`
certificates by Michael Siebert and @bigdegenenergy.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000040001400210004000040400000000000000000001, 0x100000000010000010c5059042102000000000000000000000) :=
(br 66
(k 5 11 0x50c54841c8d9422a42086926c1fce08c215f31c548bb224938bd)
(k 5 8 0x18e184768102699435e48099620e32c798d31622e8bd))

set_option maxHeartbeats 8000000 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000040001400210004000040400000000000000000001, 0x10000010c5059042102000000000000000000000) :=
(br 196
(k 4 8 0x19641ca38f72265c49d8f3)
closed0_0)

set_option maxHeartbeats 8000000 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000040001400210004000040400000000000000000001, 0x10c5059042102000000000000000000000) :=
(br 156
(k 0 0 0x0)
closed0_1)

set_option maxHeartbeats 8000000 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000001400210004000040400000000000000000001, 0x410000010c5059042102200040000000000000000) :=
(br 136
(k 3 5 0x8d85d8cb18eaa991)
(k 5 9 0x4098e3b4588f317a16d2044d86532cac846cc71963cc399330f3196548659596245d))

set_option maxHeartbeats 8000000 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000001400210004000040400000000000000000001, 0x400000010c5059042102200040000000000000000) :=
(br 156
(k 4 7 0x23615b46ced266444a38f3)
closed0_3)

set_option maxHeartbeats 8000000 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000001400210004000040400000000000000000001, 0x400000010c5059042102000040000000000000000) :=
(br 81
(k 4 9 0x1624449a85d1762f4548ad9314e51b)
closed0_4)

set_option maxHeartbeats 8000000 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000001400210004000040400000000000000000001, 0x400000010c5059042102000000000000000000000) :=
(br 66
(k 5 10 0xac8db0184e298e2ed55272448554c70cb1cd7d07f24e2a4308ed20438a185552721e4bd)
closed0_5)

set_option maxHeartbeats 8000000 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000000001400210004000040400000000000000000001, 0x10c5059042102000000000000000000000) :=
(br 162
closed0_2
closed0_6)

set_option maxHeartbeats 8000000 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000001400210004000040400000000000000000001, 0x10c5059042100000000000000000000000) :=
(br 85
(k 4 6 0xa292b2622b24c4659362629c911)
closed0_7)

set_option maxHeartbeats 8000000 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000001400210004000040020100000000000000001, 0x10c7059042100600000000000000000000) :=
(br 66
(k 5 8 0x1ce1ac9189309197a838cb1b620e48c998e31b632cab)
(k 5 9 0x18a10617a3a8950aa9c80d0c512a2c455a360ab1621ccc51426586d))

set_option maxHeartbeats 8000000 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000001400210004000040020100000000000000001, 0x10c5059042100600000000000000000000) :=
(br 121
(k 3 5 0x8d9762fc658ab)
closed0_9)

set_option maxHeartbeats 8000000 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000000001400210004000040020100000000000000001, 0x10c5059042100400000000000000000000) :=
(br 81
(k 2 3 0x19658887)
closed0_10)

set_option maxHeartbeats 8000000 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000040001400210004000040020000000000000000001, 0x10c5059042100400100000000000000000) :=
(br 121
(k 3 6 0x2fc658854045992b)
(k 5 11 0x10116259c7d8c52b65e4508979011068d846c5587627c509732b22f4850588db41c8992b2022accb))

set_option maxHeartbeats 8000000 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000001400210004000040020000000000000000001, 0x400000010c5059042112480100000000000000000) :=
(br 73
(k 5 12 0x2222a41e4508e71b63f87721e29c202638c520e5788d92d21e2363c959214798ad)
(k 5 11 0x11117e048d61404a92f43dc628a919641c31c838a1196718c19331cc38d4d1e621cdb))

set_option maxHeartbeats 8000000 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000001400210004000040020000000000000000001, 0x400000010c5059042112400100000000000000000) :=
(br 79
(k 4 10 0x1d441c7b94d1ec628bd1525641da534ad17a718f3)
closed0_13)

set_option maxHeartbeats 8000000 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000001400210004000040020000000000000000001, 0x400000010c5059042102400100000000000000000) :=
(br 88
(k 5 10 0x5389713e1ee2bc71832d31256978bf46c888f30ed13e2fc9990f1cc31501)
closed0_14)

set_option maxHeartbeats 8000000 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000001400210004000040020000000000000000001, 0x400000010c5059042100400100000000000000000) :=
(br 85
(k 5 12 0x22638c658f30a593325a428950d2184589391da548ad)
closed0_15)

set_option maxHeartbeats 8000000 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000001400210004000040020000000000000000001, 0x10c5059042100400100000000000000000) :=
(br 162
closed0_12
closed0_16)

set_option maxHeartbeats 8000000 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000001400210004000040020000000000000000001, 0x10c5059042100400000000000000000000) :=
(br 68
closed0_11
closed0_17)

set_option maxHeartbeats 8000000 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000000001400210004000058000000000000000000001, 0x4400000010c5059042100420080000000000000000) :=
(br 121
(k 1 1 0x153)
(k 5 10 0x17517488a36564564a5889222658678bd22236c6588928c5582b27191122e46ca120e33a448448952ad39))

set_option maxHeartbeats 8000000 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000001400210004000050000000000000000000001, 0x4400000010c5059042100420080000000000000000) :=
(br 87
closed0_19
(k 3 6 0x45c658f628c5f90f))

set_option maxHeartbeats 8000000 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000001400210004000050000000000000000000001, 0x4400000010c5059042100420000000000000000000) :=
(br 67
(k 4 7 0x236888a3a721472e28d8ab22496901)
closed0_20)

set_option maxHeartbeats 8000000 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000000001400210004000050000000000000000000001, 0x4000000010c5059042100420000000000000000000) :=
(br 162
(k 4 8 0x9c8678a117e2026593917644c87)
closed0_21)

set_option maxHeartbeats 8000000 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000001400210004000050000000000000000000001, 0x10c5059042100420000000000000000000) :=
(br 166
(k 5 12 0x7187f24e34caf10e16b694579b52ea44432d5956c46d47089262254398872ac2bd330731c63dd45)
closed0_22)

set_option maxHeartbeats 8000000 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000080001400210004000040000080000000000000001, 0x200010c5059062110420000000000000000000) :=
(br 105
(k 1 1 0xa1)
(k 5 12 0x1ec3288129a4445195f1672aa28440a0e0895845090118e20420e6789f1463b4db50c31c428a32f453927))

set_option maxHeartbeats 8000000 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000080001400210004000040000080000000000000001, 0x200010c5059042110420000000000000000000) :=
(br 101
(k 4 8 0x63a8629c2b90728469881)
closed0_24)

set_option maxHeartbeats 8000000 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000080001400210004000040000080000000000000001, 0x10c5059042110420000000000000000000) :=
(br 149
(k 3 7 0x14f202678f746c408d3)
closed0_25)

set_option maxHeartbeats 8000000 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000001400210004000040000180000000000000001, 0x800080010c5059042110620000000000000000000) :=
(br 101
(k 4 5 0x558970fb29c7b8404532861eca1)
(k 5 13 0x1351da31c510ea1da3499e21e3dcdb0fe2acad0548bd29c5d8ab079106638f62b66d54d))

set_option maxHeartbeats 8000000 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000001400210004000040000180000000000000001, 0x800000010c5059042110620000000000000000000) :=
(br 147
(k 2 3 0x2fc638bd)
closed0_27)

set_option maxHeartbeats 8000000 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000001400210004000040000180000000000000001, 0x800000010c5059042110420000000000000000000) :=
(br 81
(k 4 5 0x11b25620ccf0db19e50ccb)
closed0_28)

set_option maxHeartbeats 8000000 in
private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080400000000000001, 0x800200010c5059042110420100000000000000000) :=
(br 85
(k 0 0 0x0)
(k 5 9 0xfe34c411231eeb08498a310a8087b9010af0fe214c70c71cc769421ee36c6990206d9f6639071ee39d27))

set_option maxHeartbeats 8000000 in
private theorem closed0_31 : ClosedState 0 238 (0x200000000000000020000001400210004000040000080000000000000001, 0x800200010c5059042110420100400000000000000) :=
(br 73
(k 4 12 0x3b4398404a787714639952284cf17e204698c7)
(k 5 12 0x838a315a1f63dc8394d2028d9522025088897a1e64f8404ad19663881))

set_option maxHeartbeats 8000000 in
private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080000000000000001, 0x200800200010c5059042110520110400000000000000) :=
(br 60
(k 5 7 0xf320e8088d8c73b417e808c759c46c798638b328ac1ac220e3cc46cce88568543)
(k 5 12 0x25aa999e2fc5e8ed056856a5a678d317e2f479a3631c558569460a73b48087712a2f485))

set_option maxHeartbeats 8000000 in
private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080000000000000001, 0x200800200010c5059042110520100400000000000000) :=
(br 64
(k 4 7 0xa791318e4ec59af219631c2fca28cb44ced)
closed0_32)

set_option maxHeartbeats 8000000 in
private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080000000000000001, 0x200800200010c5059042110420100400000000000000) :=
(br 80
(k 5 9 0x1ee41ccf46c408c70f31071cc518ad18e215011431b61cc408c71a6658bd)
closed0_33)

set_option maxHeartbeats 8000000 in
private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080000000000000001, 0x800200010c5059042110420100400000000000000) :=
(br 173
closed0_31
closed0_34)

set_option maxHeartbeats 8000000 in
private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080000000000000001, 0x800200010c5059042110420100000000000000000) :=
(br 58
closed0_30
closed0_35)

set_option maxHeartbeats 8000000 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080000000000000001, 0x800000010c5059042110420100000000000000000) :=
(br 149
(k 4 7 0x1452aa19e32c698f320ead8ab)
closed0_36)

set_option maxHeartbeats 8000000 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080000000000000001, 0x800000010c5059042110420000000000000000000) :=
(br 68
closed0_29
closed0_37)

set_option maxHeartbeats 8000000 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000000001400210004000040000080000000000000001, 0x10c5059042110420000000000000000000) :=
(br 163
closed0_26
closed0_38)

set_option maxHeartbeats 8000000 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000000000000001400210004000048000000000000000000001, 0x80010c505b0421125a0180000000000000000) :=
(br 99
(k 3 6 0x18a2f50726220e428bf)
(k 5 11 0x2da4b4c88ed2025853517a34c404718ed15a5f820c3d9462542aa8d87320225eb093924cc5))

set_option maxHeartbeats 8000000 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000000000000001400210004000048000000000000000000001, 0x80010c505b0421125a0080000000000000000) :=
(br 68
(k 4 10 0x404cf18e5540d612c2a9390e6498cb3143f8bd)
closed0_40)

set_option maxHeartbeats 8000000 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000000000000001400210004000048000000000000000000001, 0x80010c505b0421124a0080000000000000000) :=
(br 80
(k 5 14 0x12d2b42e8630fe46d3518a15c4b8f310a34c4049686326a34c7b)
closed0_41)

set_option maxHeartbeats 8000000 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000000000000001400210004000048000000000000000000001, 0x80010c50590421124a0080000000000000000) :=
(br 109
(k 3 7 0x46c568a31e62fc658d3)
closed0_42)

set_option maxHeartbeats 8000000 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000000000000000001400210004000048000000000000000000001, 0x80010c5059042112420080000000000000000) :=
(br 79
(k 4 9 0x41c4b8a32b234c6281064b5352b4428d318a638bd)
closed0_43)

set_option maxHeartbeats 8000000 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000000000000001400210004000048000000000000000000001, 0x10c5059042112420080000000000000000) :=
(br 147
(k 3 7 0x404839111c639c6d92b)
closed0_44)

set_option maxHeartbeats 8000000 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000000000000001400210004000048000000000000000000001, 0x10c5059042110420080000000000000000) :=
(br 85
(k 4 10 0x679462f24ccb89612464acc520220e93935)
closed0_45)

set_option maxHeartbeats 8000000 in
private theorem closed0_47 : ClosedState 0 238 (0x200000000000000000000001400210004000040000000000000000000001, 0x2000010c50f90461186200c0000000000000000) :=
(br 73
(k 4 7 0x9722e20e3d91133c5e8c7)
(k 5 11 0x970f220ccf1b62ac33c5e8bf1a64f88b9020ab404508690a6204bc95b17a1ec89))

set_option maxHeartbeats 8000000 in
private theorem closed0_48 : ClosedState 0 238 (0x200000000000000000000001400210004000040000000000000000000001, 0x2000010c50f90421186200c0000000000000000) :=
(br 98
(k 3 4 0x2022fc6390f)
closed0_47)

set_option maxHeartbeats 8000000 in
private theorem closed0_49 : ClosedState 0 238 (0x200000000000000000000001400210004000040000000000000000000001, 0x2000010c50d90421186200c0000000000000000) :=
(br 113
(k 3 5 0x6799624c4f8ad)
closed0_48)

set_option maxHeartbeats 8000000 in
private theorem closed0_50 : ClosedState 0 238 (0x200000000000000000000001400210004000040000000000000000000001, 0x10c50d90421186200c0000000000000000) :=
(br 153
(k 3 3 0x26a19e3c911)
closed0_49)

set_option maxHeartbeats 8000000 in
private theorem closed0_51 : ClosedState 0 238 (0x200000000000000000000001400210004000040000000000000000000001, 0x10c50590421186200c0000000000000000) :=
(br 115
(k 3 6 0x444cf1b6284598bd)
closed0_50)

set_option maxHeartbeats 8000000 in
private theorem closed0_52 : ClosedState 0 238 (0x200000000000000000000001400210004000040000000000000000000001, 0x10c5059042118620080000000000000000) :=
(br 66
(k 3 6 0x6288b17a32c8d87f)
closed0_51)

set_option maxHeartbeats 8000000 in
private theorem closed0_53 : ClosedState 0 238 (0x200000000000000000000001400210004000040000000000000000000001, 0x10c5059042118420080000000000000000) :=
(br 81
(k 3 6 0x38c33c4f8792be8390f)
closed0_52)

set_option maxHeartbeats 8000000 in
private theorem closed0_54 : ClosedState 0 238 (0x200000000000000000000001400210004000040000000000000000000001, 0x10c5059042110420080000000000000000) :=
(br 87
closed0_46
closed0_53)

set_option maxHeartbeats 8000000 in
private theorem closed0_55 : ClosedState 0 238 (0x200000000000000000001001000210004000050400000000000000000001, 0x4010c5059042100000000000000000000000) :=
(br 154
(k 3 7 0x41c509532364949991f)
(k 5 10 0xcb47cbe9531424cca38738bf2ec8087988f17e40428626d171e61e6ad9830ed29c2a54732d45))

set_option maxHeartbeats 8000000 in
private theorem closed0_56 : ClosedState 0 238 (0x200000000000000000040005000210004000050400000000000000000001, 0x10004010c5059042100000000000000000000000) :=
(br 80
(k 2 2 0x478cb)
(k 5 11 0x3dc5f95b17534e4ec8c86a23c9882ec6526222445c9d97960418b5203285d0c2bca864c4c492d2be1dd71))

set_option maxHeartbeats 8000000 in
private theorem closed0_57 : ClosedState 0 238 (0x200000000000000000040001000210004000050400000000000000000001, 0x10004010c5059042100000000000000000000000) :=
(br 146
closed0_56
(k 5 9 0x3c8a11b6102256189071426584d0c246432c4790703c9961fc4f8e75d45d))

set_option maxHeartbeats 8000000 in
private theorem closed0_58 : ClosedState 0 238 (0x200000000000000000000001000210004000050400000000000000000001, 0x410004010c5059042100000000000000000000000) :=
(br 146
(k 5 9 0x8d8af20e2fc478a31962fa2be45c9daba4cc95a260cb2ec9b8bf13e23d31)
(k 5 10 0x2e89f1ec539a62fc4449691e28c22e9891322265937))

set_option maxHeartbeats 8000000 in
private theorem closed0_59 : ClosedState 0 238 (0x200000000000000000000001000210004000050400000000000000000001, 0x10004010c5059042100000000000000000000000) :=
(br 162
closed0_57
closed0_58)

set_option maxHeartbeats 8000000 in
private theorem closed0_60 : ClosedState 0 238 (0x200000000000000000000001000210004000050400000000000000000001, 0x4010c5059042100000000000000000000000) :=
(br 156
closed0_55
closed0_59)

set_option maxHeartbeats 8000000 in
private theorem closed0_61 : ClosedState 0 238 (0x200000000000000000040001020210004000050000000000000000000001, 0x200c4010c7059042100400000000000000000000) :=
(br 156
(k 4 7 0x20e54c8da0226a4c54710723639c6794219d41d5b)
(k 5 9 0x30651c32ca3a624ac1963b8612a64ac8d88311b26e27c8392b26c5d))

set_option maxHeartbeats 8000000 in
private theorem closed0_62 : ClosedState 0 238 (0x200000000000000000040001020210004000050000000000000000000001, 0x20084010c7059042100400000000000000000000) :=
(br 146
(k 3 4 0xbb05d102478cb)
closed0_61)

set_option maxHeartbeats 8000000 in
private theorem closed0_63 : ClosedState 0 238 (0x200000000000000000040001000210004000050000000000000000000001, 0x20084010c7059042100400000000000000000000) :=
(br 137
closed0_62
(k 5 9 0x8b94729a4bccb0cb23c11e658db1a627c7394227436d25))

set_option maxHeartbeats 8000000 in
private theorem closed0_64 : ClosedState 0 238 (0x200000000000000000040001000210004000050000000000000000000001, 0x20004010c7059042100400000000000000000000) :=
(br 147
(k 4 6 0x14248c38c809360f72fc718ab0bf21c8f)
closed0_63)

set_option maxHeartbeats 8000000 in
private theorem closed0_65 : ClosedState 0 238 (0x200000000000000000040001000210004000050000000000000000000001, 0x20004010c5059042100400000000000000000000) :=
(br 121
(k 3 6 0x358cf11e2f485947)
closed0_64)

set_option maxHeartbeats 8000000 in
private theorem closed0_66 : ClosedState 0 238 (0x200000000000000000040001000210004000050000000000000000000001, 0x4010c5059042100400000000000000000000) :=
(br 157
(k 4 7 0x32a4945e92f2ce28418a478f726e43d13)
closed0_65)

set_option maxHeartbeats 8000000 in
private theorem closed0_67 : ClosedState 0 238 (0x200000000000000000002001000210004000050000000000000000000001, 0x400004010c5059042100400000000000000000000) :=
(br 137
(k 5 9 0x51c8899e27c878e314d15921c5789cada47851ccf1c61cc4f90f26e2eca3)
(k 5 14 0x1254dc5d8bf1250e32324dc888db28c969350f634c4ac8887b24e34d2f1e627251c808f346caf))

set_option maxHeartbeats 8000000 in
private theorem closed0_68 : ClosedState 0 238 (0x200000000000000000000001000210004000050000080000000000000001, 0x420004010c7059042100400000000000000000000) :=
(br 147
(k 5 9 0x8f22241c3d8168b190f20251c9caa6678565112da698bf)
(k 5 11 0x2b21544dc5599623c0a35349c99e4dc5f84444f8aa698cb2561392c64449a92b196ac91b49513))

set_option maxHeartbeats 8000000 in
private theorem closed0_69 : ClosedState 0 238 (0x200000000000000000000009000210004000050000000000000000000001, 0x420004010c7059042100400080000000000000000) :=
(br 77
(k 5 11 0xca82a64dd5934d1126209f1ce1762fd2f564be90724617e7691123c1067186d4328ea2a4bd13a2eca3)
(k 5 9 0x38c55ab29c8929352623d80755652514e9c90f23ca3838ca390f23c3d8db03d9424c44a93a34d4d))

set_option maxHeartbeats 8000000 in
private theorem closed0_70 : ClosedState 0 238 (0x200000000000000000000001020210004000050000000000000000000001, 0x420084010c7059042100600080000000000000000) :=
(br 77
(k 5 10 0x2364047688317627c878bf16d2564cd070bb1b632d25)
(k 5 10 0x5349a93111e43c958cb2020cb1a61f8db13e43d390448751549890f10f32c43c498bf13e4440e52523c73))

set_option maxHeartbeats 8000000 in
private theorem closed0_71 : ClosedState 0 238 (0x200000000000000000000001020210004000050000000000000000000001, 0x420084010c7059042100400080000000000000000) :=
(br 81
(k 5 15 0x1f90f1964040fc7390f4e427c95a4a2ba1748894d07a46c0d6678ab1d44183c93e4949589d1cc4d8bb)
closed0_70)

set_option maxHeartbeats 8000000 in
private theorem closed0_72 : ClosedState 0 238 (0x200000000000000000000101000210004000058000000000000000000001, 0x4200c4210c7059042100400080000000000000000) :=
(br 154
(k 3 6 0x2e8210da2744a8a1)
(k 5 11 0x2969c89f26e54c46d2d0cb1ce36c3c8a392f1ce5cc8784d31422e659a625632c4aa322754d))

set_option maxHeartbeats 8000000 in
private theorem closed0_73 : ClosedState 0 238 (0x200000000000000000000101000210004000058000000000000000000001, 0x420084210c7059042100400080000000000000000) :=
(br 146
(k 3 4 0x36a5f44e89f)
closed0_72)

set_option maxHeartbeats 8000000 in
private theorem closed0_74 : ClosedState 0 238 (0x200000000000000000000001000210004000058000000000000000000001, 0x420084210c7059042100400080000000000000000) :=
(br 152
closed0_73
(k 5 12 0x2b29b832ce32a64dc509474e41a89aa2212b0ea4444fab29287388321e0e662ccb13a2da3da9a25a4ad1b))

set_option maxHeartbeats 8000000 in
private theorem closed0_75 : ClosedState 0 238 (0x200000000000000000000001000210004000050000000000000000000001, 0x420084210c7059042100400080000000000000000) :=
(br 87
closed0_74
(k 5 11 0x18a2fc4e8a10f24cc8f1a612f11e46c559ee2fc9b90f32c2ec2ece726e43c43d3928c3dc9b91725e27d25))

set_option maxHeartbeats 8000000 in
private theorem closed0_76 : ClosedState 0 238 (0x200000000000000000000001000210004000050000000000000000000001, 0x420084010c7059042100400080000000000000000) :=
(br 137
closed0_71
closed0_75)

set_option maxHeartbeats 8000000 in
private theorem closed0_77 : ClosedState 0 238 (0x200000000000000000000001000210004000050000000000000000000001, 0x420004010c7059042100400080000000000000000) :=
(br 147
closed0_69
closed0_76)

set_option maxHeartbeats 8000000 in
private theorem closed0_78 : ClosedState 0 238 (0x200000000000000000000001000210004000050000000000000000000001, 0x420004010c7059042100400000000000000000000) :=
(br 67
closed0_68
closed0_77)

set_option maxHeartbeats 8000000 in
private theorem closed0_79 : ClosedState 0 238 (0x200000000000000000000001000210004000050000000000000000000001, 0x420004010c5059042100400000000000000000000) :=
(br 121
(k 5 8 0x16d4e48c91f22232a5654d0438cf29a7b90b23e2bd25)
closed0_78)

set_option maxHeartbeats 8000000 in
private theorem closed0_80 : ClosedState 0 238 (0x200000000000000000000001010210004000040400000000000000000001, 0x84030c5059042110000010000000000000000) :=
(br 77
(k 3 5 0x1332f25549295b)
(k 5 10 0x2841f644c96a7653c3f9da0ed44c5753b51c2ba2bc7f4cc1424cc5793b17e29c32af227535))

set_option maxHeartbeats 8000000 in
private theorem closed0_81 : ClosedState 0 238 (0x200000000000000000000001010210004000040400000000000000000001, 0x84010c5059042110000010000000000000000) :=
(br 133
(k 2 2 0x798c7)
closed0_80)

set_option maxHeartbeats 8000000 in
private theorem closed0_82 : ClosedState 0 238 (0x200000000000000000000001010210004000040400000000000000000001, 0x4010c5059042110000010000000000000000) :=
(br 147
(k 5 8 0x133216274bc8a386aab642d5d0e91429a850cd318e76941)
closed0_81)

set_option maxHeartbeats 8000000 in
private theorem closed0_83 : ClosedState 0 238 (0x200000000000000000000001010210004000040400000000000000000001, 0x4010c5059042110000000000000000000000) :=
(br 64
(k 5 11 0xc21555d0750aa0e86512742d791422267684dd791da96955)
closed0_82)

set_option maxHeartbeats 8000000 in
private theorem closed0_84 : ClosedState 0 238 (0x200000000000000000000001000210004000040640000000000000000001, 0x1404110c5059042110000800000000000000000) :=
(br 192
(k 3 7 0x748c65f8db15e7b8e7)
(k 5 9 0x2e2748f21642fc895742fc3a9132e20e7574a09754ed250799121646a8fb4d431))

set_option maxHeartbeats 8000000 in
private theorem closed0_85 : ClosedState 0 238 (0x200000000000000000000001000210004000040640000000000000000001, 0x1004110c5059042110000800000000000000000) :=
(br 150
(k 4 8 0xa1aa646c9b97e36c9a919)
closed0_84)

set_option maxHeartbeats 8000000 in
private theorem closed0_86 : ClosedState 0 238 (0x200000000000000000000001000210004000040640000000000000000001, 0x4110c5059042110000800000000000000000) :=
(br 152
(k 3 4 0x10b24654cbf)
closed0_85)

set_option maxHeartbeats 8000000 in
private theorem closed0_87 : ClosedState 0 238 (0x200000000000000000000001000210004400040440000000000000000001, 0x4110c5059042110200800010004000000000) :=
(br 64
(k 5 11 0x27c3c88b0bf2324942fc630fe49c166c08ed0f72569d91308c464598ee1a83985f0ee51c3dc3da760e831)
(k 3 5 0xae92d1360c435))

set_option maxHeartbeats 8000000 in
private theorem closed0_88 : ClosedState 0 238 (0x200000000000000000000001000210004400040440000000000000000001, 0x4110c5059042110200800000004000000000) :=
(br 52
(k 0 0 0x0)
closed0_87)

set_option maxHeartbeats 8000000 in
private theorem closed0_89 : ClosedState 0 238 (0x200000000000000000000001000210004400040440000000000000000001, 0x4110c5059042110200800000000000000000) :=
(br 38
(k 0 0 0x0)
closed0_88)

set_option maxHeartbeats 8000000 in
private theorem closed0_90 : ClosedState 0 238 (0x200000000000000000000001000210004000040440000000000000000001, 0x4111c5059442110200810000000000000000) :=
(br 26
(k 3 7 0x26c638110d61848c8b3)
(k 5 10 0x6303b13615e26c3134c18e34c12c598571e427c4389b3a4f70c74cc8f85d8c742d25))

set_option maxHeartbeats 8000000 in
private theorem closed0_91 : ClosedState 0 238 (0x200000000000000000000001000210004000040440000000000000000001, 0x4110c5059442110200810000000000000000) :=
(br 128
(k 0 0 0x0)
closed0_90)

set_option maxHeartbeats 8000000 in
private theorem closed0_92 : ClosedState 0 238 (0x200000000000000000000001000210004000040440000000000000000001, 0x4110c5059442110200800000000000000000) :=
(br 64
(k 2 2 0x2ed25)
closed0_91)

set_option maxHeartbeats 8000000 in
private theorem closed0_93 : ClosedState 0 238 (0x200000000000000000000001000210004000040440000000000000000001, 0x4110c5059042110200800000000000000000) :=
(br 106
closed0_89
closed0_92)

set_option maxHeartbeats 8000000 in
private theorem closed0_94 : ClosedState 0 238 (0x200000000000000000000001000210004000040440000000000000000001, 0x4110c5059042110000800000000000000000) :=
(br 81
closed0_86
closed0_93)

set_option maxHeartbeats 8000000 in
private theorem closed0_95 : ClosedState 0 238 (0x200000000000000000000001000210004000040440000000000000000001, 0x4110c5059042110000000000000000000000) :=
(br 71
(k 4 10 0xee574bf14e2bc739410bf494308c7)
closed0_94)

set_option maxHeartbeats 8000000 in
private theorem closed0_96 : ClosedState 0 238 (0x200000000000000000000001000210004000040400050000000000000001, 0x204110c5059042110040100c00000000004000) :=
(br 118
(k 3 5 0x478c61fc54975)
(k 5 9 0x2ec478d618c5094f13e06b464318d212d1794645e5070e40c65d88c87f14f18da10d461))

set_option maxHeartbeats 8000000 in
private theorem closed0_97 : ClosedState 0 238 (0x200000000000000000000001000210004000040400050000000000000001, 0x4110c5059042110040100c00000000004000) :=
(br 149
(k 0 0 0x0)
closed0_96)

set_option maxHeartbeats 8000000 in
private theorem closed0_98 : ClosedState 0 238 (0x200000000000000000000001000210004000040400050000000000000001, 0x4110c5059042110040100400000000004000) :=
(br 59
(k 1 1 0x35)
closed0_97)

set_option maxHeartbeats 8000000 in
private theorem closed0_99 : ClosedState 0 238 (0x200000000000000000000001000210004000040400050000000000000001, 0x4110c5059042110040100400000000000000) :=
(br 14
(k 0 0 0x0)
closed0_98)

set_option maxHeartbeats 8000000 in
private theorem closed0_100 : ClosedState 0 238 (0x200000000000000000000001000210004000040400010000000000000001, 0x4110c7059042110240940400000000000000) :=
(br 141
(k 5 11 0x439aabc8592621ec458a11da0cb0f63b453af24192b)
(k 5 9 0x25a5d8bf4944f8af93b3543549d92751c0bb5e4959aa4c4ed03286a90e5d8ed2ea4ac61))

set_option maxHeartbeats 8000000 in
private theorem closed0_101 : ClosedState 0 238 (0x200000000000000000000001000210004000040400010000000000000001, 0x4110c7059042110240140400000000000000) :=
(br 71
(k 4 9 0x1ac538a39811964c4509da43c3f861)
closed0_100)

set_option maxHeartbeats 8000000 in
private theorem closed0_102 : ClosedState 0 238 (0x200000000000000000000001000210004000040400010000000000000001, 0x4110c5059042110240140400000000000000) :=
(br 121
(k 5 9 0xd517649c5993b17e0973dccb14213b24e2fc6a8b20bf1a649c8f12e19423ccb5e461)
closed0_101)

set_option maxHeartbeats 8000000 in
private theorem closed0_103 : ClosedState 0 238 (0x200000000000000000000001000210004000040400010000000000000001, 0x4110c5059042110040140400000000000000) :=
(br 81
(k 5 11 0xc208d9374ec98af2928ed02fcf74ecd50d536c65839cbf1962ad13)
closed0_102)

set_option maxHeartbeats 8000000 in
private theorem closed0_104 : ClosedState 0 238 (0x200000000000000000000001000210004000040400010000000000000001, 0x4110c5059042110040100400000000000000) :=
(br 66
closed0_99
closed0_103)

set_option maxHeartbeats 8000000 in
private theorem closed0_105 : ClosedState 0 238 (0x200000000000000000000001000210004000040400010000000000000001, 0x4110c5059042110040100000000000000000) :=
(br 58
(k 4 9 0x1ee1e6478c72321646d8a108398e428d3)
closed0_104)

set_option maxHeartbeats 8000000 in
private theorem closed0_106 : ClosedState 0 238 (0x200000000000000000000001000210004000040400010000000000000001, 0x4110c5059042110040000000000000000000) :=
(br 68
(k 5 13 0x8b10e7b8396ac7d8a92261521543f8e70a90fe638f623c3a81e6359272fc8f88f26e2ac899551965192b)
closed0_105)

set_option maxHeartbeats 8000000 in
private theorem closed0_107 : ClosedState 0 238 (0x200000000000000000000401000210004000040400000000000000000001, 0x10004110c5059062910240110000000000000000) :=
(br 84
(k 3 4 0x21e3cc41901)
(k 5 13 0x1e64ec3b89a0c40883b93b1e6508c71a41662ec329aa8081e45d07e308638ea0a10ea41c8caf272525))

set_option maxHeartbeats 8000000 in
private theorem closed0_108 : ClosedState 0 238 (0x200000000000000000000401000210004000040400000000000000000001, 0x10004110c5059062910240010000000000000000) :=
(br 68
(k 4 11 0x9da365d95515e0ec418ab15292901)
closed0_107)

set_option maxHeartbeats 8000000 in
private theorem closed0_109 : ClosedState 0 238 (0x200000000000000000000401000210004000040400000000000000000001, 0x10004110c5059062110240010000000000000000) :=
(br 95
(k 3 5 0x80a3e50c74869)
closed0_108)

set_option maxHeartbeats 8000000 in
private theorem closed0_110 : ClosedState 0 238 (0x200000000000000000000401000210004000040400000000000000000001, 0x10004110c5059042110240010000000000000000) :=
(br 101
(k 5 10 0x2a44491b26e0871163c9790d226e51c8951420c6a9252ac98817ebc8895fcf3)
closed0_109)

set_option maxHeartbeats 8000000 in
private theorem closed0_111 : ClosedState 0 238 (0x200000000000000000000401000210004000040400000000000000000001, 0x4110c5059042110240010000000000000000) :=
(br 156
(k 5 9 0xd48638bf404348809523a4152638d322415228a354558a91ec79a02658a1)
closed0_110)

set_option maxHeartbeats 8000000 in
private theorem closed0_112 : ClosedState 0 238 (0x200000000000000000000401000210004000040400000000000000000001, 0x4110c5059042110040010000000000000000) :=
(br 81
(k 4 8 0x4947d8bb26232c32c418164ba97e2ac659121892d)
closed0_111)

set_option maxHeartbeats 8000000 in
private theorem closed0_113 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x40c04604110c50590421100c0050400000000000000) :=
(br 157
(k 4 8 0x15d2864944e51b18e4dc478d5)
(k 5 9 0x4184ccb19125e47686d8698a32ac8b8c71aa5da261123b4b18e911e35527))

set_option maxHeartbeats 8000000 in
private theorem closed0_114 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x40804604110c50590421100c0050400000000000000) :=
(br 162
(k 5 9 0x830c24e457d5b2163d826c6990b22442ca932c478d5)
closed0_113)

set_option maxHeartbeats 8000000 in
private theorem closed0_115 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x40804204110c50590421100c0050400000000000000) :=
(br 150
(k 2 3 0x176928d5)
closed0_114)

set_option maxHeartbeats 8000000 in
private theorem closed0_116 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x804204110c50590421100c0050400000000000000) :=
(br 170
(k 3 6 0x15227220c7b11e28c89)
closed0_115)

set_option maxHeartbeats 8000000 in
private theorem closed0_117 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x4204110c50590421100c0050400000000000000) :=
(br 163
(k 5 11 0x28a1a62bc4790607b14654c978e724e7491f18e5d8d5)
closed0_116)

set_option maxHeartbeats 8000000 in
private theorem closed0_118 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x4004110c50590421100c0050400000000000000) :=
(br 149
(k 2 2 0x44869)
closed0_117)

set_option maxHeartbeats 8000000 in
private theorem closed0_119 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x4004110c5059042110040050400000000000000) :=
(br 79
(k 2 2 0x17469)
closed0_118)

set_option maxHeartbeats 8000000 in
private theorem closed0_120 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x4004110c5059042110040010400000000000000) :=
(br 66
(k 5 10 0x2f463882768590c70b24484d0478c7224348af32c6a80b2638e725a5d92b15e2f461)
closed0_119)

set_option maxHeartbeats 8000000 in
private theorem closed0_121 : ClosedState 0 238 (0x200000000000000000010001000210004000040400000000000000000001, 0x4004110c5059042110040010000000000000000) :=
(br 58
(k 5 9 0x23c4d91f1544584d8bd2144944289b0ed49c3b842136208a3)
closed0_120)

set_option maxHeartbeats 8000000 in
private theorem closed0_122 : ClosedState 0 238 (0x200000000000000000000041000210004000041400000000000000000001, 0x105004110c5059042110040010000000000000000) :=
(br 157
(k 5 9 0xed5143c9890ca2248082ecc713e39c998f720242947)
(k 5 12 0x684bc8654bc87a0235445d0b11249446c9b9070ed5655b0959075d4c48d506123d47))

set_option maxHeartbeats 8000000 in
private theorem closed0_123 : ClosedState 0 238 (0x200000000000000000000041000210004000041400000000000000000001, 0x104004110c5059042110040010000000000000000) :=
(br 152
(k 3 7 0x79404bc8695d442925)
closed0_122)

set_option maxHeartbeats 8000000 in
private theorem closed0_124 : ClosedState 0 238 (0x200000000000000000000041000210004000040420000000000000000001, 0x105004110c5059042111040010000000000000000) :=
(br 128
(k 4 7 0x464e2a3641c5c4bc996428bf)
(k 5 10 0x11e4487912f06a354ed047953232448a12563b50b023da1224508ed2f248d5b1793424ac8c85088f22547))

set_option maxHeartbeats 8000000 in
private theorem closed0_125 : ClosedState 0 238 (0x200000000000000000040041000210004000040400000000000000000001, 0x305004110c5059042111060010000000000000000) :=
(br 133
(k 5 12 0x5f8cb28e404878d556c598879cb28eac88db2a6243cd2b)
(k 5 9 0xbb2246a89d9892b229ca396707b8b210128e3cc5e8bb0e48522519))

set_option maxHeartbeats 8000000 in
private theorem closed0_126 : ClosedState 0 238 (0x200000000000000000040041000210004000040400000000000000000001, 0x105004110c5059042111060010000000000000000) :=
(br 161
(k 5 11 0x5d8b998e3ec878bf18c3dc929014ec8c95310f31217e32c6b236858354bf20224a2fc891a641d5b)
closed0_125)

set_option maxHeartbeats 8000000 in
private theorem closed0_127 : ClosedState 0 238 (0x200000000000000000000041000210004000040400000000000000000001, 0x105004110c5059042111060010000000000000000) :=
(br 162
closed0_126
(k 5 11 0xb68769a63ec2fc698ab18e23c44823c518794942e8ca2146a86a8d32da29c8c9014dd3b))

set_option maxHeartbeats 8000000 in
private theorem closed0_128 : ClosedState 0 238 (0x200000000000000000000041000210004000040400000000000000000001, 0x105004110c5059042111040010000000000000000) :=
(br 77
closed0_124
closed0_127)

set_option maxHeartbeats 8000000 in
private theorem closed0_129 : ClosedState 0 238 (0x200000000000000000000041000210004000040400000000000000000001, 0x104004110c5059042111040010000000000000000) :=
(br 152
(k 4 7 0x7520228a768ba8851892b26549daf23b4a1)
closed0_128)

set_option maxHeartbeats 8000000 in
private theorem closed0_130 : ClosedState 0 238 (0x200000000000000000000041000210004000040400000000000000000001, 0x104004110c5059042110040010000000000000000) :=
(br 84
closed0_123
closed0_129)

set_option maxHeartbeats 8000000 in
private theorem closed0_131 : ClosedState 0 238 (0x200000000000000000000005000218004000040400000000000000000001, 0x127c0c130c5159042111040010000000000000000) :=
(br 172
(k 5 11 0xcb11e44c8922e13e05711e44a8a17623cc71aaa188c91726eab94f044877514578d55542252b)
(k 4 10 0x1270bf050caaabe8d8ab1835c49388f22545))

set_option maxHeartbeats 8000000 in
private theorem closed0_132 : ClosedState 0 238 (0x200000000000000000000005000218004000040400000000000000000001, 0x127c0c130c5059042111040010000000000000000) :=
(br 116
(k 0 0 0x0)
closed0_131)

set_option maxHeartbeats 8000000 in
private theorem closed0_133 : ClosedState 0 238 (0x200000000000000000000005000218004000040400000000000000000001, 0x12740c130c5059042111040010000000000000000) :=
(br 151
(k 5 10 0x3063548384d8971a65d8a125627c2bea28d549c3a8af)
closed0_132)

set_option maxHeartbeats 8000000 in
private theorem closed0_134 : ClosedState 0 238 (0x200000000000000000000005000218004000040400000000000000000001, 0x12640c130c5059042111040010000000000000000) :=
(br 152
(k 3 4 0x11b06322e508e9)
closed0_133)

set_option maxHeartbeats 8000000 in
private theorem closed0_135 : ClosedState 0 238 (0x200000000000000000000005000218004000040400000000000000000001, 0x10640c130c5059042111040010000000000000000) :=
(br 157
(k 4 8 0x5191318ea192715f1b61464f92b4dc988e7)
closed0_134)

set_option maxHeartbeats 8000000 in
private theorem closed0_136 : ClosedState 0 238 (0x200000000000000000000005000210004000040400000000000000000001, 0x10640c130c5059042111040010000000000000000) :=
(br 123
closed0_135
(k 4 9 0x29e2fc899124c457cbe9191e49d86a8c749c5f507))

set_option maxHeartbeats 8000000 in
private theorem closed0_137 : ClosedState 0 238 (0x200000000000000000000005000210004000040400000000000000000001, 0x106404130c5059042111040010000000000000000) :=
(br 143
(k 4 7 0x8b86d92750c54d3725e4c47f)
closed0_136)

set_option maxHeartbeats 8000000 in
private theorem closed0_138 : ClosedState 0 238 (0x200000000000000000000005000210004000040400000000000000000001, 0x106404110c5059042111040010000000000000000) :=
(br 133
(k 5 15 0x479120fe2ac4b8c22f23b9ee49c4bcc708f2fc4f92b5143a8bca620d54bc9385f9ee4c53b)
closed0_137)

set_option maxHeartbeats 8000000 in
private theorem closed0_139 : ClosedState 0 238 (0x200000000000000000000005000210004000040400000000000000000001, 0x106404110c5059042110040010000000000000000) :=
(br 84
(k 4 10 0x1763489a18410a23c8589a1e48f86527244931)
closed0_138)

set_option maxHeartbeats 8000000 in
private theorem closed0_140 : ClosedState 0 238 (0x200000000000000000000005000210004000040400000000000000000001, 0x104404110c5059042110040010000000000000000) :=
(br 153
(k 5 12 0x9391931c798cb0f72a63cc9793642d5910b50c5d8d50aa9313dca9)
closed0_139)

set_option maxHeartbeats 8000000 in
private theorem closed0_141 : ClosedState 0 238 (0x200000000000000000040001000210004000040400140000000000000001, 0x104444110c5059042110040810000000000000000) :=
(br 131
(k 3 5 0x4044046b0b23eda1)
(k 5 11 0x2ec318be16421680a5e638e909b232184258fb0c71dc5499617620c938e921e6d8638e60cb29cf3))

set_option maxHeartbeats 8000000 in
private theorem closed0_142 : ClosedState 0 238 (0x200000000000000000040001000210004000040400140000000000000001, 0x104444110c5059042110040010000000000000000) :=
(br 71
(k 3 5 0x7b8a715f31c838bd)
closed0_141)

set_option maxHeartbeats 8000000 in
private theorem closed0_143 : ClosedState 0 238 (0x200000000000000000041001000210004000040400100000000000000001, 0x104444110c5059042110040050000000000000000) :=
(br 116
(k 1 1 0xed)
(k 5 12 0x2a4ad8ed13636c4388088090f0b234cc714229c6d8f60c74048f0b38a14046991317641d470cb28e56cf3))

set_option maxHeartbeats 8000000 in
private theorem closed0_144 : ClosedState 0 238 (0x200000000000000000040001000210004000040400100000000000000001, 0x104444110c5059042110040050000000000000000) :=
(br 156
closed0_143
(k 5 7 0x538f72320bb29c808f60d343c7b99517a2a643c539273cc8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_145 : ClosedState 0 238 (0x200000000000000000040001000210004000040400100000000000000001, 0x104444110c5059042110040010000000000000000) :=
(br 66
closed0_142
closed0_144)

set_option maxHeartbeats 8000000 in
private theorem closed0_146 : ClosedState 0 238 (0x200000000000000000040001000210004000040400040000000000000001, 0x104444110c5059042510040110001000000000000) :=
(br 101
(k 5 12 0x6389714e21c85831d4321629c136638a73b4792321a4548fb0771427490f)
(k 5 12 0x9884d8a711e16450a02464bca3603b684bca0e18e5e48088f0f7284d50ed216464db))

set_option maxHeartbeats 8000000 in
private theorem closed0_147 : ClosedState 0 238 (0x200000000000000000040001000210004000040400040000000000000001, 0x104444110c5059042110040110001000000000000) :=
(br 94
(k 0 0 0x0)
closed0_146)

set_option maxHeartbeats 8000000 in
private theorem closed0_148 : ClosedState 0 238 (0x200000000000000000040001000210004000040400040000000000000001, 0x104444110c5059042110040110000000000000000) :=
(br 48
(k 5 13 0x1accb20e23c3f83f88f2728d826c839190c66391b1aa16421e41c2c98e1a85d1e45e869)
closed0_147)

set_option maxHeartbeats 8000000 in
private theorem closed0_149 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000001000000000001, 0x104444110c5059042110040950000000000000000) :=
(br 121
(k 3 4 0x348bd0e710e2fca9)
(k 5 11 0x17a1522845ea0e0a1a721745e8809424386915225ccb0404c7284284bc8ed2cc2cc590872fcd5))

set_option maxHeartbeats 8000000 in
private theorem closed0_150 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000001000000000001, 0x104444110c5059042110040150000000000000000) :=
(br 71
(k 4 11 0x154c71eeba93914e41c73a0243ca1)
closed0_149)

set_option maxHeartbeats 8000000 in
private theorem closed0_151 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444118c7059442111040950001000000000000) :=
(br 101
(k 5 7 0x1363c8a10e903c93697afe09b404770978ed1e4749f618e21c5f8e907940539)
(k 4 7 0xd30db1760ca1a54f3b420c3fa364047b))

set_option maxHeartbeats 8000000 in
private theorem closed0_152 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444110c7059442111040950001000000000000) :=
(br 131
(k 3 5 0xba8cb1d23c869)
closed0_151)

set_option maxHeartbeats 8000000 in
private theorem closed0_153 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444110c5059442111040950001000000000000) :=
(br 121
(k 3 5 0x1885d1962fc32c79)
closed0_152)

set_option maxHeartbeats 8000000 in
private theorem closed0_154 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444110c5059042111040950001000000000000) :=
(br 106
(k 5 12 0x5e4188412326842842c85f83f2321662fc4d91946cb99471962e65da021a479)
closed0_153)

set_option maxHeartbeats 8000000 in
private theorem closed0_155 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444110c5059042110040950001000000000000) :=
(br 84
(k 5 10 0x32cc0821116808bc9011962fd5b063a022f48c9552f21a498a8e0f22f4268692f22fd0b)
closed0_154)

set_option maxHeartbeats 8000000 in
private theorem closed0_156 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444110c5059042110040150001000000000000) :=
(br 71
(k 0 0 0x0)
closed0_155)

set_option maxHeartbeats 8000000 in
private theorem closed0_157 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444110c5059042110040150000000000000000) :=
(br 48
closed0_150
closed0_156)

set_option maxHeartbeats 8000000 in
private theorem closed0_158 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444110c5059042110040110000000000000000) :=
(br 66
closed0_148
closed0_157)

set_option maxHeartbeats 8000000 in
private theorem closed0_159 : ClosedState 0 238 (0x200000000000000000040001000210004000040400000000000000000001, 0x104444110c5059042110040010000000000000000) :=
(br 68
closed0_145
closed0_158)

set_option maxHeartbeats 8000000 in
private theorem closed0_160 : ClosedState 0 238 (0x200000000000000000000009000210004000040400000000000000000001, 0x524444110c5059042110040010000000000000000) :=
(br 174
(k 5 9 0x26647c2f442c999123dc8f0a18a192f644479da6a8638749aaa38998d31da31c6aa6e25e41cab)
(k 3 4 0x11e194518ab))

set_option maxHeartbeats 8000000 in
private theorem closed0_161 : ClosedState 0 238 (0x200000000000000000000101000210004000040400000000000000000001, 0x10000005244c4110c5059042111040010000000000000000) :=
(br 80
(k 3 5 0xba97b216808ed)
(k 5 13 0xf621409b3a45e94f3b4aa90106132c2fc6589c97a5185e8ea17a34c5d0ae8ed32c8c8bd21479))

set_option maxHeartbeats 8000000 in
private theorem closed0_162 : ClosedState 0 238 (0x200000000000000000000101000210004000040400000000000000000001, 0x5244c4110c5059042111040010000000000000000) :=
(br 188
(k 1 1 0xed)
closed0_161)

set_option maxHeartbeats 8000000 in
private theorem closed0_163 : ClosedState 0 238 (0x200000000000000000000101000210004000040400000000000000000001, 0x5244c4110c5059042110040010000000000000000) :=
(br 84
(k 3 6 0x26e31c428f22f501)
closed0_162)

set_option maxHeartbeats 8000000 in
private theorem closed0_164 : ClosedState 0 238 (0x200000000000000000000001020210004000040400000000000000000001, 0x5256c4110c5059042110040010000000000000000) :=
(br 163
(k 4 6 0xcb1764e431c7b9a607babe6a865a6e34d55)
(k 5 11 0x2b243ca98751a12f2565010890f2284b691f23656c56d5d1a69c8da97f1ee1aa31c3555955533))

set_option maxHeartbeats 8000000 in
private theorem closed0_165 : ClosedState 0 238 (0x200000000000000000000001020210004000040400000000000000000001, 0x5254c4110c5059042110040010000000000000000) :=
(br 149
(k 1 1 0x155)
closed0_164)

set_option maxHeartbeats 8000000 in
private theorem closed0_166 : ClosedState 0 238 (0x200000000000000000000001000210004000040400000000000000000001, 0x5254c4110c5059042110040010000000000000000) :=
(br 137
closed0_165
(k 4 8 0x17a2fc6a83f28eaa87690725669919))

set_option maxHeartbeats 8000000 in
private theorem closed0_167 : ClosedState 0 238 (0x200000000000000000000001000210004000040400000000000000000001, 0x5244c4110c5059042110040010000000000000000) :=
(br 152
closed0_163
closed0_166)

set_option maxHeartbeats 8000000 in
private theorem closed0_168 : ClosedState 0 238 (0x200000000000000000000001000210004000040400000000000000000001, 0x524444110c5059042110040010000000000000000) :=
(br 147
closed0_160
closed0_167)

set_option maxHeartbeats 8000000 in
private theorem closed0_169 : ClosedState 0 238 (0x200000000000000000000001000210004000040400000000000000000001, 0x504444110c5059042110040010000000000000000) :=
(br 157
(k 5 12 0x2369c9311316d49588d8ca4dc46c558fb18e23c798a18fb28c18c851aa11b34d130d51122142155b4dd5d)
closed0_168)

set_option maxHeartbeats 8000000 in
private theorem closed0_170 : ClosedState 0 238 (0x200000000000000000012001000210004000040000000000000000000001, 0x4010c5059042110400000000000000000000) :=
(br 87
(k 4 6 0x1332321c65343b4719a629a4ac76a4e4b489)
(k 5 12 0x6a95329a514b398319e42c598ac90b4ac8c8ad93325622e4ac8c93921d13))

set_option maxHeartbeats 8000000 in
private theorem closed0_171 : ClosedState 0 238 (0x200000000000000000010001000210004000048000100000000000000001, 0x20084210c5059042110400000000000000000000) :=
(br 103
(k 3 5 0x4d4465671195e4428d3)
(k 5 13 0x768c723e20e39c5f92510a3a456aa61dc658464ad1566d8b697a0ed25651dab11f54d59))

set_option maxHeartbeats 8000000 in
private theorem closed0_172 : ClosedState 0 238 (0x200000000000000000010001000210004000048000100000000000000001, 0x20084010c5059042110400000000000000000000) :=
(br 137
(k 5 11 0x4e474a6a554a684297a36c7694715518e4643f95a19e4943993713a2ad2b)
closed0_171)

set_option maxHeartbeats 8000000 in
private theorem closed0_173 : ClosedState 0 238 (0x200000000000000000010001000210004000048000100000000000000001, 0x20004010c5059042110400000000000000000000) :=
(br 147
(k 5 12 0x1dada91f13a25c7994715a28e698b58e711e51cc711f2fc494bd)
closed0_172)

set_option maxHeartbeats 8000000 in
private theorem closed0_174 : ClosedState 0 238 (0x200000000000000000010001000210004000048000000000000000000001, 0x20004010c5059042110400000000000000000000) :=
(br 68
closed0_173
(k 4 11 0x12b1e627c898d32744a8ab0ed2f465885))

set_option maxHeartbeats 8000000 in
private theorem closed0_175 : ClosedState 0 238 (0x200000000000000000010009000210004000040020000000000000000001, 0x20004010c5059042118400000000000000000000) :=
(br 68
(k 4 9 0x29a3b54f14623c36cf31391c6978bf0ed28e48c75)
(k 5 10 0x2ec5f8bd12a3284115a0bb1da22c3090b514a685da4a54875))

set_option maxHeartbeats 8000000 in
private theorem closed0_176 : ClosedState 0 238 (0x200000000000000000010009000210004000040000000000000000000001, 0x820004030c5059042118420100000000000000000) :=
(br 143
(k 4 9 0x1b6354f315a4e42147513a0aa7692b)
(k 5 13 0x1561e6598ac96d2ba1347489f13a4788308136c9587503a49bada55c979111aa565632564e4ed))

set_option maxHeartbeats 8000000 in
private theorem closed0_177 : ClosedState 0 238 (0x200000000000000000010009000210004000040000000000000000000001, 0x820004030c5059042118420000000000000000000) :=
(br 68
(k 5 10 0x1d21762ac6393930e4dc7ba3e1b634c478ab146768bd)
closed0_176)

set_option maxHeartbeats 8000000 in
private theorem closed0_178 : ClosedState 0 238 (0x200000000000000000010009000210004000040000000000000000000001, 0x20004030c5059042118420000000000000000000) :=
(br 163
(k 3 5 0x11323e574a192b)
closed0_177)

set_option maxHeartbeats 8000000 in
private theorem closed0_179 : ClosedState 0 238 (0x200000000000000000010009000210004000040000000000000000000001, 0x20004010c5059042118420000000000000000000) :=
(br 133
(k 4 6 0x29e28e3cc45a3e2cc3cd2b)
closed0_178)

set_option maxHeartbeats 8000000 in
private theorem closed0_180 : ClosedState 0 238 (0x200000000000000000010009000210004000040000000000000000000001, 0x20004010c5059042118400000000000000000000) :=
(br 77
closed0_175
closed0_179)

set_option maxHeartbeats 8000000 in
private theorem closed0_181 : ClosedState 0 238 (0x200000000000000000010001000210004000040000080000000000000001, 0x200830284010c5059042118420000000000000000000) :=
(br 84
(k 4 10 0x34c498ab22e2368f8ed2ec2ec5f93e1da56945)
(k 5 9 0x2ecf723e0838fe18c554d35e4569021551d22ecf71da4488b8af8cb58d19))

set_option maxHeartbeats 8000000 in
private theorem closed0_182 : ClosedState 0 238 (0x200000000000000000010001000210004000040000080000000000000001, 0x200820284010c5059042118420000000000000000000) :=
(br 156
(k 3 4 0x26a50c8b88b)
closed0_181)

set_option maxHeartbeats 8000000 in
private theorem closed0_183 : ClosedState 0 238 (0x200000000000000000010001000210004000040000080000000000000001, 0x820284010c5059042118420000000000000000000) :=
(br 173
(k 5 10 0x19e45c20c5689f2a40f6b18bd2245f91908134caf8ed)
closed0_182)

set_option maxHeartbeats 8000000 in
private theorem closed0_184 : ClosedState 0 238 (0x200000000000000000010001000210004000040000080000000000000001, 0x820084010c5059042118420000000000000000000) :=
(br 149
(k 0 0 0x0)
closed0_183)

set_option maxHeartbeats 8000000 in
private theorem closed0_185 : ClosedState 0 238 (0x200000000000000000010001000210004000040000080000000000000001, 0x20084010c5059042118420000000000000000000) :=
(br 163
(k 5 9 0x2545e8cb0d319631c678db0d519e564ae8ad464810209794d4a29522e65d4bc95517a56489)
closed0_184)

set_option maxHeartbeats 8000000 in
private theorem closed0_186 : ClosedState 0 238 (0x200000000000000000010001000210004000040000000000000000000001, 0x20284010c5059042118420080000000000000000) :=
(br 118
(k 3 4 0x2222b4ad883)
(k 5 10 0x9f15726ebc8ad09a91223654c6a8c75551f0b194f22e6791f18ead8e90814cc0ad204e31ce3a49d))

set_option maxHeartbeats 8000000 in
private theorem closed0_187 : ClosedState 0 238 (0x200000000000000000010001000210004000040000000000000000000001, 0x20084010c5059042118420080000000000000000) :=
(br 149
(k 0 0 0x0)
closed0_186)

set_option maxHeartbeats 8000000 in
private theorem closed0_188 : ClosedState 0 238 (0x200000000000000000010001000210004000040000000000000000000001, 0x20084010c5059042118420000000000000000000) :=
(br 67
closed0_185
closed0_187)

set_option maxHeartbeats 8000000 in
private theorem closed0_189 : ClosedState 0 238 (0x200000000000000000010001000210004000040000000000000000000001, 0x20084010c5059042118400000000000000000000) :=
(br 77
(k 4 10 0x6a8932ec6d89f15a3b47384f97e1da28c75)
closed0_188)

set_option maxHeartbeats 8000000 in
private theorem closed0_190 : ClosedState 0 238 (0x200000000000000000010001000210004000040000000000000000000001, 0x20004010c5059042118400000000000000000000) :=
(br 147
closed0_180
closed0_189)

set_option maxHeartbeats 8000000 in
private theorem closed0_191 : ClosedState 0 238 (0x200000000000000000010001000210004000040000000000000000000001, 0x20004010c5059042110400000000000000000000) :=
(br 87
closed0_174
closed0_190)

set_option maxHeartbeats 8000000 in
private theorem closed0_192 : ClosedState 0 238 (0x200000000000000000000001000210004000040024000000000000000001, 0x100004010c5059042112400000000000000000000) :=
(br 79
(k 4 8 0x1013a45f8bd18a1442b8e3)
(k 5 10 0xd08798bf2462bcac8cb224224988a917a3cc9308921e3cca28bf152314e70d317e3cc79))

set_option maxHeartbeats 8000000 in
private theorem closed0_193 : ClosedState 0 238 (0x200000000000000000000001000210004000040024000000000000000001, 0x100004010c5059042110400000000000000000000) :=
(br 85
(k 4 10 0x32c7390118a34c891524bc4f8ad)
closed0_192)

set_option maxHeartbeats 8000000 in
private theorem closed0_194 : ClosedState 0 238 (0x200000000000000000000001000210004000040004080000000000000001, 0x100004110c5059062910420010000000000000000) :=
(br 68
(k 3 3 0xf61da274ad)
(k 5 9 0x39d1b0678bd405071012b42845588f2322f4af0214cf17a478651565352706103080d33ca10a22b49d))

set_option maxHeartbeats 8000000 in
private theorem closed0_195 : ClosedState 0 238 (0x200000000000000000000001000210004000040004080000000000000001, 0x100004110c5059062910420000000000000000000) :=
(br 64
(k 4 6 0x11e34c274a69351da34d27)
closed0_194)

set_option maxHeartbeats 8000000 in
private theorem closed0_196 : ClosedState 0 238 (0x200000000000000000000001000210004000040004080000000000000001, 0x100004110c5059062110420000000000000000000) :=
(br 95
(k 4 8 0x20e49c6991b17a39c578f3)
closed0_195)

set_option maxHeartbeats 8000000 in
private theorem closed0_197 : ClosedState 0 238 (0x200000000000000000000001000210004000040004080000000000000001, 0x100004110c5059042110420000000000000000000) :=
(br 101
(k 3 6 0x33c33c8b8ab44c508f3)
closed0_196)

set_option maxHeartbeats 8000000 in
private theorem closed0_198 : ClosedState 0 238 (0x200000000000000000000001000210004000048004000000000000000001, 0x100004110c50590421125a0080000000000000000) :=
(br 73
(k 5 13 0x25a2b4cf1e63a4534aa88f2024d4418e90850aa4498a34c4ac748d30723cc7f17a1e617519)
(k 4 8 0x1d23cc348d311e1748c901))

set_option maxHeartbeats 8000000 in
private theorem closed0_199 : ClosedState 0 238 (0x200000000000000000000001000210004000048004000000000000000001, 0x100004110c50590421105a0080000000000000000) :=
(br 85
(k 4 12 0x2754d1da4d41a4831ce4045e8f31a64488f)
closed0_198)

set_option maxHeartbeats 8000000 in
private theorem closed0_200 : ClosedState 0 238 (0x200000000000000000000001000210004000048004000000000000000001, 0x100004110c5059042110520080000000000000000) :=
(br 79
(k 3 7 0x2324dc4e8d31e4628ab)
closed0_199)

set_option maxHeartbeats 8000000 in
private theorem closed0_201 : ClosedState 0 238 (0x200000000000000000000001000210004000048004000000000000000001, 0x100004110c5059042110420080000000000000000) :=
(br 80
(k 0 0 0x0)
closed0_200)

set_option maxHeartbeats 8000000 in
private theorem closed0_202 : ClosedState 0 238 (0x200000000000000000000001000210004000040004000000000000000001, 0x100004110c505906251a420080000000000000000) :=
(br 79
(k 4 9 0x1ec1da3d8f24e47d99e284698bf)
(k 5 11 0x21e274449390894042fc4b91b20420e1dc768e728a40441d3533c3b47397e3ec93))

set_option maxHeartbeats 8000000 in
private theorem closed0_203 : ClosedState 0 238 (0x200000000000000000000001000210004000040004000000000000000001, 0x100004110c505904251a420080000000000000000) :=
(br 101
(k 2 2 0x9c90f)
closed0_202)

set_option maxHeartbeats 8000000 in
private theorem closed0_204 : ClosedState 0 238 (0x200000000000000000000001000210004000040004000000000000000001, 0x100004110c505904211a420080000000000000000) :=
(br 94
(k 3 7 0x3b4ad8e323e46480893)
closed0_203)

set_option maxHeartbeats 8000000 in
private theorem closed0_205 : ClosedState 0 238 (0x200000000000000000000001000210004000040004000000000000000001, 0x100004110c5059042118420080000000000000000) :=
(br 85
(k 4 11 0x27227c5691933c738d32562a480945)
closed0_204)

set_option maxHeartbeats 8000000 in
private theorem closed0_206 : ClosedState 0 238 (0x200000000000000000000001000210004000040004000000000000000001, 0x100004110c5059042110420080000000000000000) :=
(br 87
closed0_201
closed0_205)

set_option maxHeartbeats 8000000 in
private theorem closed0_207 : ClosedState 0 238 (0x200000000000000000000001000210004000040004000000000000000001, 0x100004110c5059042110420000000000000000000) :=
(br 67
closed0_197
closed0_206)

set_option maxHeartbeats 8000000 in
private theorem closed0_208 : ClosedState 0 238 (0x200000000000000000000001000210004000040004000000000000000001, 0x100004010c5059042110420000000000000000000) :=
(br 136
(k 5 13 0x104cf17632c6282faac99526ab08c517a2ec85a9a15e56c85aaa12b33c658409767692d)
closed0_207)

set_option maxHeartbeats 8000000 in
private theorem closed0_209 : ClosedState 0 238 (0x200000000000000000000001000210004000040004000000000000000001, 0x100004010c5059042110400000000000000000000) :=
(br 77
closed0_193
closed0_208)

set_option maxHeartbeats 8000000 in
private theorem closed0_210 : ClosedState 0 238 (0x200000000000000000000009000210004000040020100000000000000001, 0x100024010c5059042112404000000000000000000) :=
(br 115
(k 4 9 0x1ee1163dca19371e65e8978f65342f547)
(k 5 9 0x4e4878ed28e3cc7b17e28c28a798a19014bc838798872664bd250c7104bd))

set_option maxHeartbeats 8000000 in
private theorem closed0_211 : ClosedState 0 238 (0x200000000000000000000009000210004000040020100000000000000001, 0x100004010c5059042112404000000000000000000) :=
(br 145
(k 4 7 0x20e20e4bcac97a28c738f3)
closed0_210)

set_option maxHeartbeats 8000000 in
private theorem closed0_212 : ClosedState 0 238 (0x200000000000000000000009000210004000040020100000000000000001, 0x100004010c5059042110404000000000000000000) :=
(br 85
(k 4 12 0x478e70420fc3d8c51061e634c4b18e48c6d8ed)
closed0_211)

set_option maxHeartbeats 8000000 in
private theorem closed0_213 : ClosedState 0 238 (0x200000000000000000000009000210004000040060000000000000000001, 0x101004010c50d9042112404100000000000000000) :=
(br 109
(k 5 9 0x10f4dca18979e615a9994707953442ca38f31aaa285688321e21d13)
(k 5 9 0x2ba3cc8081a84d1da5748087983a8f35747694d2855906d0d22ec4047b51451451))

set_option maxHeartbeats 8000000 in
private theorem closed0_214 : ClosedState 0 238 (0x200000000000000000000009000210004000040060000000000000000001, 0x101004010c5059042112404100000000000000000) :=
(br 115
(k 0 0 0x0)
closed0_213)

set_option maxHeartbeats 8000000 in
private theorem closed0_215 : ClosedState 0 238 (0x200000000000000000000009000210004000040060000000000000000001, 0x100004010c5059042112404100000000000000000) :=
(br 152
(k 2 2 0x518ad)
closed0_214)

set_option maxHeartbeats 8000000 in
private theorem closed0_216 : ClosedState 0 238 (0x200000000000000000000009000210004000040060000000000000000001, 0x100004010c5059042110404100000000000000000) :=
(br 85
(k 0 0 0x0)
closed0_215)

set_option maxHeartbeats 8000000 in
private theorem closed0_217 : ClosedState 0 238 (0x200000000000000000040009000210004000040020000000000000000001, 0x100005010c7059442112444100000000000000000) :=
(br 131
(k 2 3 0x48ca68bd)
(k 5 9 0x17920209f1e4c718a28e48cd306293e2f5250698851ee2cc5f93e2f52f04c4a189f3b45390b3a4db))

set_option maxHeartbeats 8000000 in
private theorem closed0_218 : ClosedState 0 238 (0x200000000000000000040009000210004000040020000000000000000001, 0x100005010c5059442112444100000000000000000) :=
(br 121
(k 1 1 0xbd)
closed0_217)

set_option maxHeartbeats 8000000 in
private theorem closed0_219 : ClosedState 0 238 (0x200000000000000000040009000210004000040020000000000000000001, 0x100005010c5059042112444100000000000000000) :=
(br 106
(k 4 8 0x57c9bb36584318f214501)
closed0_218)

set_option maxHeartbeats 8000000 in
private theorem closed0_220 : ClosedState 0 238 (0x200000000000000000040009000210004000040020000000000000000001, 0x100005010c5059042110444100000000000000000) :=
(br 85
(k 0 0 0x0)
closed0_219)

set_option maxHeartbeats 8000000 in
private theorem closed0_221 : ClosedState 0 238 (0x200000000000000000400009000210004000040020000000000000000001, 0x500005010c5059042110444100000000000000000) :=
(br 153
(k 3 4 0x958ba9f64c43dd7d)
(k 5 12 0xac9612ce7d9532be3dc9797d071afa57c6a95356c18e43d3142c57cbe92b1c635547))

set_option maxHeartbeats 8000000 in
private theorem closed0_222 : ClosedState 0 238 (0x200000000000000000020009000210004000040020000000000000000001, 0x4d00005010c5059042110444100000000000000000) :=
(br 121
(k 4 11 0x1371762a5972665f4bcab25b4b0953)
(k 5 10 0x316584718d502f55d2dabe98b2c2979531012225e4e70d525e20cdb))

set_option maxHeartbeats 8000000 in
private theorem closed0_223 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x204f02005010c5059042110444100000000000000000) :=
(br 133
(k 0 0 0x0)
(k 5 11 0x4c49b8a795918a32a5b498a02091a023153926e2b26a9421aa4dc69574354549794941764052f26e4acf7))

set_option maxHeartbeats 8000000 in
private theorem closed0_224 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x4f02005010c5059042110444100000000000000000) :=
(br 173
(k 4 7 0x18e3a454a4642c42c919172ba4f8d5)
closed0_223)

set_option maxHeartbeats 8000000 in
private theorem closed0_225 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x4f00005010c5059042110444100000000000000000) :=
(br 153
(k 5 13 0xc75d45e8f7156354be9790654d51e436c9791718a1546a8bd4e47b97f1e62ed5d)
closed0_224)

set_option maxHeartbeats 8000000 in
private theorem closed0_226 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x4d00005010c5059042110444100000000000000000) :=
(br 161
closed0_222
closed0_225)

set_option maxHeartbeats 8000000 in
private theorem closed0_227 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x4500005010c5059042110444100000000000000000) :=
(br 163
(k 3 5 0x5f4c297950d59)
closed0_226)

set_option maxHeartbeats 8000000 in
private theorem closed0_228 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x500005010c5059042110444100000000000000000) :=
(br 166
closed0_221
closed0_227)

set_option maxHeartbeats 8000000 in
private theorem closed0_229 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x100005010c5059042110444100000000000000000) :=
(br 162
closed0_220
closed0_228)

set_option maxHeartbeats 8000000 in
private theorem closed0_230 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x100004010c5059042110444100000000000000000) :=
(br 140
(k 5 11 0x3110e06915a2e94d27c718d517a11e354718db18a3a8718c21ee404ab)
closed0_229)

set_option maxHeartbeats 8000000 in
private theorem closed0_231 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x100004010c5059042110404100000000000000000) :=
(br 78
closed0_216
closed0_230)

set_option maxHeartbeats 8000000 in
private theorem closed0_232 : ClosedState 0 238 (0x200000000000000000000009000210004000040020000000000000000001, 0x100004010c5059042110404000000000000000000) :=
(br 68
closed0_212
closed0_231)

set_option maxHeartbeats 8000000 in
private theorem closed0_233 : ClosedState 0 238 (0x200000000000000000000001020210004000040020100000000000000001, 0x100084010c5059042310604000000000000000000) :=
(br 73
(k 4 9 0x8321e56c809331da2f4958bf)
(k 5 9 0x39cbd0e717e32c6d90e1b621c7d91b1da3a83b499a024e4638db1964acab))

set_option maxHeartbeats 8000000 in
private theorem closed0_234 : ClosedState 0 238 (0x200000000000000000000001020210004000040020100000000000000001, 0x100084010c5059042110604000000000000000000) :=
(br 93
(k 1 1 0x87)
closed0_233)

set_option maxHeartbeats 8000000 in
private theorem closed0_235 : ClosedState 0 238 (0x200000000000000000000001020210004000040020100000000000000001, 0x100084010c5059042110404000000000000000000) :=
(br 81
(k 0 0 0x0)
closed0_234)

set_option maxHeartbeats 8000000 in
private theorem closed0_236 : ClosedState 0 238 (0x200000000000000000000001000210004000040020100000000000000001, 0x100084010c5059042110404000000000000000000) :=
(br 137
closed0_235
(k 5 9 0x1d2214ac92311e2724ac8088f1d25581848c90731c5e9261ce458db))

set_option maxHeartbeats 8000000 in
private theorem closed0_237 : ClosedState 0 238 (0x200000000000000002000001020210004000040020000000000000000001, 0x100084010c5059042110404100000000000000000) :=
(br 173
(k 2 2 0x6a939)
(k 5 14 0x1010aa96d28a39c988ab404c70c536c24cbc97e2623b4bb0d508baf6315391464c4e329a1525e525))

set_option maxHeartbeats 8000000 in
private theorem closed0_238 : ClosedState 0 238 (0x200000000000000000000001020210004000040020000000000000000001, 0x20100084110c50db042112446100000000000000000) :=
(br 163
(k 5 10 0x56cd586325607b3dc6386317a1a91709b9aa3b8438e315e308a3)
(k 4 10 0x26e7b90702b441afe768bb10e2027d8770a918517))

set_option maxHeartbeats 8000000 in
private theorem closed0_239 : ClosedState 0 238 (0x200000000000000000000001020210004000040020000000000000000001, 0x20100084010c50db042112446100000000000000000) :=
(br 136
(k 2 2 0x31c31cc5)
closed0_238)

set_option maxHeartbeats 8000000 in
private theorem closed0_240 : ClosedState 0 238 (0x200000000000000000000001020210004000040020000000000000000001, 0x20100084010c505b042112446100000000000000000) :=
(br 115
(k 4 7 0x14238c5485788f31c5f8548f61523a4c5)
closed0_239)

set_option maxHeartbeats 8000000 in
private theorem closed0_241 : ClosedState 0 238 (0x200000000000000000000001020210004000040020000000000000000001, 0x20100084010c505b042112444100000000000000000) :=
(br 73
(k 4 10 0x31c5d8610ee4444646951cac820cc71c66a8bf)
closed0_240)

set_option maxHeartbeats 8000000 in
private theorem closed0_242 : ClosedState 0 238 (0x200000000000000000000001020210004000040020000000000000000001, 0x20100084010c505b042110444100000000000000000) :=
(br 85
(k 3 5 0x41917126404a9)
closed0_241)

set_option maxHeartbeats 8000000 in
private theorem closed0_243 : ClosedState 0 238 (0x200000000000000000000001020210004000040020000000000000000001, 0x20100084010c5059042110444100000000000000000) :=
(br 109
(k 5 10 0x20e50caf91103a98a32c6a8ed2be18e32c610eea3933)
closed0_242)

set_option maxHeartbeats 8000000 in
private theorem closed0_244 : ClosedState 0 238 (0x200000000000000000000001020210004000040020000000000000000001, 0x20100084010c5059042110404100000000000000000) :=
(br 78
(k 5 9 0x117222494d51171ce49851c7515a43c4993310e6d8ab)
closed0_243)

set_option maxHeartbeats 8000000 in
private theorem closed0_245 : ClosedState 0 238 (0x200000000000000000000001020210004000040020000000000000000001, 0x100084010c5059042110404100000000000000000) :=
(br 169
closed0_237
closed0_244)

set_option maxHeartbeats 8000000 in
private theorem closed0_246 : ClosedState 0 238 (0x2000000000000000000001010002100040000400a0000000000000000001, 0x100084210c5059042112404100000000000000000) :=
(br 86
(k 4 8 0x117246ae8a925a5549294d)
(k 5 11 0x2e8bd2fa0f62a46288517a0428f2768a918a639d20ba39c2686b18e2fc928978c71a6508698f24cc8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_247 : ClosedState 0 238 (0x200000000000000000000101000210004000040022000000000000000001, 0x100085210c505b0421165c4100000000000000000) :=
(br 94
(k 2 2 0x87861)
(k 5 10 0x25e638d315b46c5f8998e31f634c7b91e3c82bce923608f0e638c7923645cc51012fc0aa46c8f1d4e7))

set_option maxHeartbeats 8000000 in
private theorem closed0_248 : ClosedState 0 238 (0x200000000000000000000101000210004000040022000000000000000001, 0x100085210c505b0421164c4100000000000000000) :=
(br 80
(k 2 3 0x39c5e90f)
closed0_247)

set_option maxHeartbeats 8000000 in
private theorem closed0_249 : ClosedState 0 238 (0x200000000000000000000101000210004000040020000000000000000001, 0x100085210c505b0421164c6100000000000000000) :=
(br 58
(k 2 2 0x878c7)
(k 5 10 0x54ca688f25e54afa56425c3f86921e31ca10368690c742ccb10f28c97a8e1522849b9171a639d23))

set_option maxHeartbeats 8000000 in
private theorem closed0_250 : ClosedState 0 238 (0x200000000000000000000101000210004000040020000000000000000001, 0x100085210c505b0421164c4100000000000000000) :=
(br 73
closed0_248
closed0_249)

set_option maxHeartbeats 8000000 in
private theorem closed0_251 : ClosedState 0 238 (0x200000000000000000000101000210004000040020000000000000000001, 0x100085210c505b0421124c4100000000000000000) :=
(br 86
(k 0 0 0x0)
closed0_250)

set_option maxHeartbeats 8000000 in
private theorem closed0_252 : ClosedState 0 238 (0x200000000000000000000101000210004000040020000000000000000001, 0x100085210c50590421124c4100000000000000000) :=
(br 109
(k 4 11 0x4bced1425e4ad1d22a4418e721e1062b493)
closed0_251)

set_option maxHeartbeats 8000000 in
private theorem closed0_253 : ClosedState 0 238 (0x200000000000000000000101000210004000040020000000000000000001, 0x100085210c5059042112484100000000000000000) :=
(br 78
(k 4 9 0xa68f22b45082bcad21e34c628bf1426d8a3)
closed0_252)

set_option maxHeartbeats 8000000 in
private theorem closed0_254 : ClosedState 0 238 (0x200000000000000000000101000210004000040020000000000000000001, 0x100084210c5059042112484100000000000000000) :=
(br 140
(k 3 4 0xea43c498bd)
closed0_253)

set_option maxHeartbeats 8000000 in
private theorem closed0_255 : ClosedState 0 238 (0x200000000000000000000101000210004000040020000000000000000001, 0x100084210c5059042112404100000000000000000) :=
(br 79
closed0_246
closed0_254)

set_option maxHeartbeats 8000000 in
private theorem closed0_256 : ClosedState 0 238 (0x200000000000000000000101000210004000040020000000000000000001, 0x100084210c5059042110404100000000000000000) :=
(br 85
(k 3 4 0xe91b654875)
closed0_255)

set_option maxHeartbeats 8000000 in
private theorem closed0_257 : ClosedState 0 238 (0x200000000000000000000001000210004000040020000000000000000001, 0x1010c4210c5059042512404100000000000000000) :=
(br 79
(k 4 8 0x20238c838d307698e38c1f8d320e3c8e9)
(k 5 9 0xfb14d12f564d50a71261552da9b9191d4879b61aa404498ed0db1da50a4626e18e38c9320e284e7))

set_option maxHeartbeats 8000000 in
private theorem closed0_258 : ClosedState 0 238 (0x200000000000000000000001000210004000040020000000000000000001, 0x1010c4210c5059042510404100000000000000000) :=
(br 85
(k 0 0 0x0)
closed0_257)

set_option maxHeartbeats 8000000 in
private theorem closed0_259 : ClosedState 0 238 (0x200000000000000000000001000210004000040020000000000000000001, 0x1010c4210c5059042110404100000000000000000) :=
(br 94
(k 0 0 0x0)
closed0_258)

set_option maxHeartbeats 8000000 in
private theorem closed0_260 : ClosedState 0 238 (0x200000000000000000000001000210004000040020000000000000000001, 0x101084210c5059042110404100000000000000000) :=
(br 146
(k 4 12 0xa136c8b8e717a2ac538e92b63144f8e3)
closed0_259)

set_option maxHeartbeats 8000000 in
private theorem closed0_261 : ClosedState 0 238 (0x200000000000000000000001000210004000040020000000000000000001, 0x100084210c5059042110404100000000000000000) :=
(br 152
closed0_256
closed0_260)

set_option maxHeartbeats 8000000 in
private theorem closed0_262 : ClosedState 0 238 (0x200000000000000000000001000210004000040020000000000000000001, 0x100084010c5059042110404100000000000000000) :=
(br 137
closed0_245
closed0_261)

set_option maxHeartbeats 8000000 in
private theorem closed0_263 : ClosedState 0 238 (0x200000000000000000002041000210004000040000000000000000000001, 0x101004010c5059042110424000000000000000000) :=
(br 166
(k 4 6 0x2a651c4d48c9c63b47b933)
(k 5 11 0x16d1e623c928891d22ce5e4998f32da46ca39011d28c89b96d1ee51c4649bab640535))

set_option maxHeartbeats 8000000 in
private theorem closed0_264 : ClosedState 0 238 (0x200000000000000000000041000210004000040000000000000000000001, 0x121005010c5059042110424000000000000000000) :=
(br 105
(k 5 9 0x202224748ed08f19649444ab215925646c658db28444a8e19e38c4f8659123a54d)
(k 5 14 0x5b4cf1568392f2223a46a95917e32c4e836d75196174a1067ada604a69111aa56463))

set_option maxHeartbeats 8000000 in
private theorem closed0_265 : ClosedState 0 238 (0x200000000000000000000041000210004000040000000000000000000001, 0x121004010c5059042110424000000000000000000) :=
(br 140
(k 4 8 0x54c5691b5b480947065a5643ca3ab23522754d)
closed0_264)

set_option maxHeartbeats 8000000 in
private theorem closed0_266 : ClosedState 0 238 (0x200000000000000000000041000210004000040000000000000000000001, 0x101004010c5059042110424000000000000000000) :=
(br 157
closed0_263
closed0_265)

set_option maxHeartbeats 8000000 in
private theorem closed0_267 : ClosedState 0 238 (0x200000000000000000000041000210004000040000000000000000000001, 0x100004010c5059042110424000000000000000000) :=
(br 152
(k 4 6 0x17e2f4678ad19608f284d3)
closed0_266)

set_option maxHeartbeats 8000000 in
private theorem closed0_268 : ClosedState 0 238 (0x200000000000000000000001030210004000040000000000000000000001, 0x100484010c5059046310424010000000000000000) :=
(br 78
(k 4 6 0x1da26a34c9bafe1a6958af8d50cf21d47)
(k 5 8 0xaf92b0e64e4a1a6628634c50c699424d474ab626a3b4af857ca199e5549a89321d47))

set_option maxHeartbeats 8000000 in
private theorem closed0_269 : ClosedState 0 238 (0x200000000000000000000001030210004000040000000000000000000001, 0x100484010c5059046110424010000000000000000) :=
(br 93
(k 1 1 0x79)
closed0_268)

set_option maxHeartbeats 8000000 in
private theorem closed0_270 : ClosedState 0 238 (0x200000000000000000000001030210004000040000000000000000000001, 0x100484010c5059042110424010000000000000000) :=
(br 98
(k 1 1 0x159)
closed0_269)

set_option maxHeartbeats 8000000 in
private theorem closed0_271 : ClosedState 0 238 (0x200000000000000000000001010210004000040000000000000000000001, 0x100484010c5059042110424010000000000000000) :=
(br 137
closed0_270
(k 4 8 0x4cca38ed2725541e450a6a31451c51d3518a3b53b))

set_option maxHeartbeats 8000000 in
private theorem closed0_272 : ClosedState 0 238 (0x200000000000000000000001010210004000040000000000000000000001, 0x100404010c5059042110424010000000000000000) :=
(br 147
(k 5 12 0x12f42c9a843c539791daac9170c22fc74ab6256a38678a724a26619ea6ab226aca87398a3b4af)
closed0_271)

set_option maxHeartbeats 8000000 in
private theorem closed0_273 : ClosedState 0 238 (0x200000000000000000000001010210004000040000000000000000000001, 0x100404010c5059042110424000000000000000000) :=
(br 64
(k 5 10 0x1331da33cae93515a554256ad95d2aa4d433c8b8cb18ea390e15d24a2755922e56c308ed14d65527)
closed0_272)

set_option maxHeartbeats 8000000 in
private theorem closed0_274 : ClosedState 0 238 (0x200000000000000004800001000210004000048000000000000000000001, 0x101404110c5059042110424000000000000000000) :=
(br 154
(k 5 9 0xd50c236c3a8d318a0ea4486d89f12e3155f16d2b23554d)
(k 5 11 0x4044f88f17a2fc4948d8772a63ec658611d21e4c511726e51c7192314e314d3))

set_option maxHeartbeats 8000000 in
private theorem closed0_275 : ClosedState 0 238 (0x200000000000000004000001000210004000048000000000000000000001, 0x101404110c5059042110424000000000000000000) :=
(br 167
closed0_274
(k 5 10 0x51cd50ea9a8c50c71aa57c9f0628bf24c8917a18a38cd305f8d51963a450a6a34cdb))

set_option maxHeartbeats 8000000 in
private theorem closed0_276 : ClosedState 0 238 (0x200000000000000004000001000210004000048000000000000000000001, 0x100404110c5059042110424000000000000000000) :=
(br 152
(k 3 5 0x34c9f0bf36c308bd)
closed0_275)

set_option maxHeartbeats 8000000 in
private theorem closed0_277 : ClosedState 0 238 (0x200000000000000000400201000210004000048000000000000000000001, 0x40101404110c5059042110424000000000000000000) :=
(br 157
(k 3 5 0x12529e56c31927)
(k 5 10 0x4e48b95f2b218aa392b15f58447caf91756c17f256af895afaba96149c31412ec09392b24aca3abe5cd4f))

set_option maxHeartbeats 8000000 in
private theorem closed0_278 : ClosedState 0 238 (0x200000000000000000400201000210004000048000000000000000000001, 0x40100404110c5059042110424000000000000000000) :=
(br 152
(k 3 4 0x1472e627c5d527)
closed0_277)

set_option maxHeartbeats 8000000 in
private theorem closed0_279 : ClosedState 0 238 (0x200000000000000000480001000210004000048000000000000000000001, 0x40102404110c5059046110424000000000000000000) :=
(br 147
(k 4 8 0xb08c744c9591f1c611e698e0961256464d5)
(k 5 12 0x256131196638e923609e6aa6a13a2251908992b1e65086b1c632c478ed2623a4d3))

set_option maxHeartbeats 8000000 in
private theorem closed0_280 : ClosedState 0 238 (0x200000000000000000480001000210004000048000000000000000000001, 0x40102404110c5059042110424000000000000000000) :=
(br 98
(k 3 6 0x31ccf11e3a48d89f)
closed0_279)

set_option maxHeartbeats 8000000 in
private theorem closed0_281 : ClosedState 0 238 (0x200000000000000020400001000210004000048000000000000000000001, 0x40922404110c7059042110424000000000000000000) :=
(br 139
(k 4 7 0x12613a678a111e2f48d8cb)
(k 5 8 0x69857c83a722623dd2b14f1312c68f9074d4cf06053926249aa61352b22726a99e54d27))

set_option maxHeartbeats 8000000 in
private theorem closed0_282 : ClosedState 0 238 (0x200000000000000020400001000210004000048000000000000000000001, 0x40922404110c5059042110424000000000000000000) :=
(br 121
(k 0 0 0x0)
closed0_281)

set_option maxHeartbeats 8000000 in
private theorem closed0_283 : ClosedState 0 238 (0x200000000000000000400001800210004000048000000000000000000001, 0x240922485110c5059042110424000000000000000000) :=
(br 154
(k 5 9 0x1392a6a78498f31962ac71ac6055b0a5654f0b444cd50ad0af8fe3156321e3cc9d)
(k 5 11 0x46c6aa724ac89819628d392be4949792b33c4bc9595627cc5))

set_option maxHeartbeats 8000000 in
private theorem closed0_284 : ClosedState 0 238 (0x200000000000000000400001800210004000048000000000000000000001, 0x240922484110c5059042110424000000000000000000) :=
(br 140
(k 3 5 0x24c6d9b51e531)
closed0_283)

set_option maxHeartbeats 8000000 in
private theorem closed0_285 : ClosedState 0 238 (0x200000000000000000400001800210004000048000000000000000000001, 0x240922404110c5059042110424000000000000000000) :=
(br 147
(k 4 9 0x13519e3cc4598725638c558db)
closed0_284)

set_option maxHeartbeats 8000000 in
private theorem closed0_286 : ClosedState 0 238 (0x200000000000000000400001000210004000048000000000000000000001, 0x240922404110c5059042110424000000000000000000) :=
(br 143
closed0_285
(k 5 7 0x879390e30ad3b5270e71ee38c87a621ce38d4b1852b244c6a84bc89262718899733dd4f))

set_option maxHeartbeats 8000000 in
private theorem closed0_287 : ClosedState 0 238 (0x200000000000000000400001000210004000048000000000000000000001, 0x40922404110c5059042110424000000000000000000) :=
(br 173
closed0_282
closed0_286)

set_option maxHeartbeats 8000000 in
private theorem closed0_288 : ClosedState 0 238 (0x200000000000000000400001000210004000048000000000000000000001, 0x40902404110c5059042110424000000000000000000) :=
(br 157
(k 5 8 0x4c48988795a26a44ce324a49c4644650f1c659c8b859ccf1da38cb1a4ead8f7)
closed0_287)

set_option maxHeartbeats 8000000 in
private theorem closed0_289 : ClosedState 0 238 (0x200000000000000000400001000210004000048000000000000000000001, 0x40102404110c5059042110424000000000000000000) :=
(br 163
closed0_280
closed0_288)

set_option maxHeartbeats 8000000 in
private theorem closed0_290 : ClosedState 0 238 (0x200000000000000000400001000210004000048000000000000000000001, 0x40100404110c5059042110424000000000000000000) :=
(br 153
closed0_278
closed0_289)

set_option maxHeartbeats 8000000 in
private theorem closed0_291 : ClosedState 0 238 (0x200000000000000000002401000210004000048000000000000000000001, 0x44100404110c5059042110424000000000000000000) :=
(br 86
(k 5 10 0xf724c1e450927232404cf0c61426389f03d942464d5)
(k 5 9 0x101584988ab06988713e508e93544e4748bf13a35435498a8e5188c93126e8d8f3))

set_option maxHeartbeats 8000000 in
private theorem closed0_292 : ClosedState 0 238 (0x200000000000000000002005000210004000048000000000000000000001, 0x44104404110c5059042110424000000000000000000) :=
(br 173
(k 4 6 0x5188f1e636a31433c639421a45d1612ea38d6b)
(k 5 9 0x4dd872be54c27c9594f1c6629190aca4e31479a6634a988d3))

set_option maxHeartbeats 8000000 in
private theorem closed0_293 : ClosedState 0 238 (0x200000000000000000002001000210004000048000000000000000000001, 0x44104404110c5059042110424000000000000000000) :=
(br 146
closed0_292
(k 4 8 0xb092f2362b2629270ac95b1463c88924e9c8ad))

set_option maxHeartbeats 8000000 in
private theorem closed0_294 : ClosedState 0 238 (0x200000000000000000002001000210004000048000000000000000000001, 0x44100404110c5059042110424000000000000000000) :=
(br 154
closed0_291
closed0_293)

set_option maxHeartbeats 8000000 in
private theorem closed0_295 : ClosedState 0 238 (0x200000000000000000080001000210004000048000000000000000000001, 0x44120404110c7059042110424000000000000000000) :=
(br 152
(k 3 3 0x1d20ea33d61)
(k 5 11 0x439d215a8d88d9a641c65836cd51c631c6294b1961966980a157cd513a38c83aea19eb08c553d81))

set_option maxHeartbeats 8000000 in
private theorem closed0_296 : ClosedState 0 238 (0x200000000000000000080001000210004000048000000000000000000001, 0x44120404110c5059042110424000000000000000000) :=
(br 121
(k 0 0 0x0)
closed0_295)

set_option maxHeartbeats 8000000 in
private theorem closed0_297 : ClosedState 0 238 (0x200000000000000000800401000210004000048000000000000000000001, 0x244931404190c5059042112424000000000000000000) :=
(br 79
(k 4 9 0x3ec2895a41c9b8509c60d24e85844e8f26a959)
(k 5 11 0x84b683dcc71c65fc5fc808e333c5f86792614224cd52b441c658ed0cf2466a90606d35559))

set_option maxHeartbeats 8000000 in
private theorem closed0_298 : ClosedState 0 238 (0x200000000000000000800401000210004000048000000000000000000001, 0x244931404110c5059042112424000000000000000000) :=
(br 135
(k 3 5 0x5091f16141c448cb)
closed0_297)

set_option maxHeartbeats 8000000 in
private theorem closed0_299 : ClosedState 0 238 (0x200000000000000000800401000210004000048000000000000000000001, 0x244921404110c5059042112424000000000000000000) :=
(br 156
(k 5 10 0xa59c618e0cb3ec3d94231474a020d52b4b998b1c632c8392f47c284658a712652d33)
closed0_298)

set_option maxHeartbeats 8000000 in
private theorem closed0_300 : ClosedState 0 238 (0x200000000000000000800401000210004000048000000000000000000001, 0x244921404110c5059042110424000000000000000000) :=
(br 85
(k 1 1 0x89)
closed0_299)

set_option maxHeartbeats 8000000 in
private theorem closed0_301 : ClosedState 0 238 (0x200000000000000000000401000210004000048000000000000000000001, 0x24c921404110c5059042110424000000000000000000) :=
(br 147
(k 4 11 0x2ac718fb23e19e43c9c8f320e39c718ab17e35553)
(k 5 13 0xcb1d22ac8d9591aa4949b85f8a32c239c9b92520e43c6a95954c9c933))

set_option maxHeartbeats 8000000 in
private theorem closed0_302 : ClosedState 0 238 (0x200000000000000000000401000210004000048000000000000000000001, 0x244921404110c5059042110424000000000000000000) :=
(br 167
closed0_300
closed0_301)

set_option maxHeartbeats 8000000 in
private theorem closed0_303 : ClosedState 0 238 (0x200000000000000000000401000210004000048000000000000000000001, 0x244920404110c5059042110424000000000000000000) :=
(br 152
(k 4 7 0xa315a32c32ccf32a15a748ab)
closed0_302)

set_option maxHeartbeats 8000000 in
private theorem closed0_304 : ClosedState 0 238 (0x200000000000000000000401000210004000048000000000000000000001, 0x44920404110c5059042110424000000000000000000) :=
(br 173
(k 5 10 0xcb2a656441d4b14f296b181ecc71a638c41c7497952cac93e19e564988e924c0f22745507e6a8f3)
closed0_303)

set_option maxHeartbeats 8000000 in
private theorem closed0_305 : ClosedState 0 238 (0x200000000000000010000005000210004000048000000000000000000001, 0x64924c04110c5059042110424000000000000000000) :=
(br 149
(k 3 6 0x33c2d693a6639c798f7)
(k 5 10 0x4b13a52c6d8691b518a1271a63a8bd2243546281aa678ea2e9171b650a7224e57c6a95b296b18f3))

set_option maxHeartbeats 8000000 in
private theorem closed0_306 : ClosedState 0 238 (0x200000000000000000000005000210004000048000000000000000000001, 0x64924c04110c5059042110424000000000000000000) :=
(br 172
closed0_305
(k 2 2 0x9c94b))

set_option maxHeartbeats 8000000 in
private theorem closed0_307 : ClosedState 0 238 (0x200000000000000000000005000210004000048000000000000000000001, 0x44924c04110c5059042110424000000000000000000) :=
(br 169
(k 3 5 0xbc91f2b61aa998f3)
closed0_306)

set_option maxHeartbeats 8000000 in
private theorem closed0_308 : ClosedState 0 238 (0x200000000000000000000005000210004000048000000000000000000001, 0x44924404110c5059042110424000000000000000000) :=
(br 151
(k 3 3 0x12b53c2b531)
closed0_307)

set_option maxHeartbeats 8000000 in
private theorem closed0_309 : ClosedState 0 238 (0x200000000000000000000001000210004000048000000000000000000001, 0x44924404110c5059042110424000000000000000000) :=
(br 146
closed0_308
(k 5 10 0x5844f8e923e34cb193124e15a49cac8cb2369b811e8d8e918a564658ad53c146d398b2fa2ac9b8e949d39))

set_option maxHeartbeats 8000000 in
private theorem closed0_310 : ClosedState 0 238 (0x200000000000000000000001000210004000048000000000000000000001, 0x44920404110c5059042110424000000000000000000) :=
(br 154
closed0_304
closed0_309)

set_option maxHeartbeats 8000000 in
private theorem closed0_311 : ClosedState 0 238 (0x200000000000000000000001000210004000048000000000000000000001, 0x44120404110c5059042110424000000000000000000) :=
(br 163
closed0_296
closed0_310)

set_option maxHeartbeats 8000000 in
private theorem closed0_312 : ClosedState 0 238 (0x200000000000000000000001000210004000040040000200000000000001, 0x100604110c5059042118524000000000000000000) :=
(br 106
(k 4 5 0x2864d43b48fa1e4cc3b501)
(k 5 13 0x7f33c8fada4c48c95a11e13b2666795a4484f8ad1e42b5251d213e404c50cf1f638ca3))

set_option maxHeartbeats 8000000 in
private theorem closed0_313 : ClosedState 0 238 (0x200000000000000000000001000210004000040040000200000000000001, 0x100604110c5059042118424000000000000000000) :=
(br 80
(k 1 1 0xd3)
closed0_312)

set_option maxHeartbeats 8000000 in
private theorem closed0_314 : ClosedState 0 238 (0x200000000000000000000001000210004000040040000200000000000001, 0x100404110c5059042118424000000000000000000) :=
(br 149
(k 2 2 0x718e7)
closed0_313)

set_option maxHeartbeats 8000000 in
private theorem closed0_315 : ClosedState 0 238 (0x200000000000000000000001000210004000040008000200000000000001, 0x100404110c505904211a666000000000000000000) :=
(br 69
(k 3 4 0x30647c5f8e3)
(k 5 13 0x1ec2023d8db10632c4090f33c1123b47399e43c2a51f21c5989f08d8e9404998988552368f97a10236cbf))

set_option maxHeartbeats 8000000 in
private theorem closed0_316 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000200000000000001, 0x100404110c505904291a66e200000000000000000) :=
(br 79
(k 5 10 0x39c8399e0c71e4ac93b3ec958ca8e91f635841ccf1f6354699b620e2b43a8c51f62148106b1b635477)
(k 5 12 0xa11060e728420256476952314791531968d8d323c0f6548a126a2f4b30c71c633c11e6795a9d8db))

set_option maxHeartbeats 8000000 in
private theorem closed0_317 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000200000000000001, 0x100404110c505904211a66e200000000000000000) :=
(br 95
(k 3 7 0xed1b6438cb1025489f)
closed0_316)

set_option maxHeartbeats 8000000 in
private theorem closed0_318 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000200000000000001, 0x100404110c505904211a66e000000000000000000) :=
(br 69
(k 4 8 0x16636c8f8bf2a638c65877)
closed0_317)

set_option maxHeartbeats 8000000 in
private theorem closed0_319 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000200000000000001, 0x100404110c505904211a666000000000000000000) :=
(br 75
closed0_315
closed0_318)

set_option maxHeartbeats 8000000 in
private theorem closed0_320 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000200000000000001, 0x100404110c505904211a664000000000000000000) :=
(br 73
(k 5 11 0x154ad18e2846a83c8fb23c31cbd06da0e214c513b32e4d4838e746c4581fcad18a23cbf)
closed0_319)

set_option maxHeartbeats 8000000 in
private theorem closed0_321 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000200000000000001, 0x100404110c505904211a464000000000000000000) :=
(br 81
(k 5 12 0x10711b23e9c95f33c57ca19192f46a92b083ab639d0f09d9261d46a8bd15218c4f92b2fc7d8cb)
closed0_320)

set_option maxHeartbeats 8000000 in
private theorem closed0_322 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000200000000000001, 0x100404110c5059042118464000000000000000000) :=
(br 85
(k 5 13 0xe73b48fa362f4458c71a610627c6995211646c690cb2049992b)
closed0_321)

set_option maxHeartbeats 8000000 in
private theorem closed0_323 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000200000000000001, 0x100404110c5059042118424000000000000000000) :=
(br 78
closed0_314
closed0_322)

set_option maxHeartbeats 8000000 in
private theorem closed0_324 : ClosedState 0 238 (0x200000000000000000000009000210004000040008000000000000000001, 0x100404110c5059042118464000200000000000000) :=
(br 69
(k 3 5 0xd50ca2ac40875)
(k 5 12 0xcf22636ca11ce2ac408508891062ac408f31ce1ed630898bb204748bd1aa2b49b8ab23e2ccf7))

set_option maxHeartbeats 8000000 in
private theorem closed0_325 : ClosedState 0 238 (0x200000000000000000000009000210004000040008000000000000000001, 0x100404110c5059042118424000200000000000000) :=
(br 78
(k 4 6 0x2b4448d20c2508810bf1023cc53)
closed0_324)

set_option maxHeartbeats 8000000 in
private theorem closed0_326 : ClosedState 0 238 (0x200000000000000000000009000210004000040100000000000000000001, 0x100404110c50d904251842c840200000000000000) :=
(br 99
(k 3 5 0x2cc2244e8678c22992f)
(k 5 9 0x3b43a93e1a4d515a1da41c538391124089d0404792da274318878831028999e4dca3))

set_option maxHeartbeats 8000000 in
private theorem closed0_327 : ClosedState 0 238 (0x200000000000000000000009000210004000040100000000000000000001, 0x100404110c50d904251842c040200000000000000) :=
(br 71
(k 5 12 0xaf99e43c6396d34c9d97b0d329c31d0b0c714e7d8a3)
closed0_326)

set_option maxHeartbeats 8000000 in
private theorem closed0_328 : ClosedState 0 238 (0x200000000000000000000009000210004000040100000000000000000001, 0x100404110c505904251842c040200000000000000) :=
(br 115
(k 2 3 0x274478c7)
closed0_327)

set_option maxHeartbeats 8000000 in
private theorem closed0_329 : ClosedState 0 238 (0x200000000000000000000009000210004000040000100000000000000001, 0x100404110c50d904251872c040200000000000000) :=
(br 116
(k 3 7 0xf2274c721641c5f855)
(k 5 9 0x5d8ab0db1568381e4bb2b4298838a72861f81349d31c1a4bf0cf14e2fc639231da2b48f))

set_option maxHeartbeats 8000000 in
private theorem closed0_330 : ClosedState 0 238 (0x200000000000000000000009000210004000040000100000000000000001, 0x100404110c505904251872c040200000000000000) :=
(br 115
(k 3 5 0x1370a623c558f3)
closed0_329)

set_option maxHeartbeats 8000000 in
private theorem closed0_331 : ClosedState 0 238 (0x200000000000000000000009000210004000040000100000000000000001, 0x100404110c505904251852c040200000000000000) :=
(br 81
(k 1 1 0xf7)
closed0_330)

set_option maxHeartbeats 8000000 in
private theorem closed0_332 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c5059042518f6c350600000000000000) :=
(br 71
(k 5 9 0x1451da1a633cb695907d8b31764643dc76b3a8093e3c8ad)
(k 5 11 0xbf166268f22b5010418bf1e436937156354ac9da1663f82323d8ad40455))

set_option maxHeartbeats 8000000 in
private theorem closed0_333 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251876c350600000000000000) :=
(br 83
(k 3 4 0x768ad0bb19e478ab)
closed0_332)

set_option maxHeartbeats 8000000 in
private theorem closed0_334 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251856c350600000000000000) :=
(br 81
(k 2 2 0x2ccd5)
closed0_333)

set_option maxHeartbeats 8000000 in
private theorem closed0_335 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251856c150600000000000000) :=
(br 69
(k 3 6 0x354768f228c568ab)
closed0_334)

set_option maxHeartbeats 8000000 in
private theorem closed0_336 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251852c150600000000000000) :=
(br 78
(k 5 11 0x5385f8c23b4a685d86386123c5385d8ee36c1348090606788e348d509a094ad0fe28c79)
closed0_335)

set_option maxHeartbeats 8000000 in
private theorem closed0_337 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251852c150200000000000000) :=
(br 58
(k 5 8 0x1aa2fc6388327c09a1685514e2b48f07b0638f6348830da4e8a3)
closed0_336)

set_option maxHeartbeats 8000000 in
private theorem closed0_338 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251852c140200000000000000) :=
(br 64
(k 5 10 0x8e478a315a13a064d50a31aa2b4db0d315a31cab1ce1b628ced05d1da07f274ad0ca0e469)
closed0_337)

set_option maxHeartbeats 8000000 in
private theorem closed0_339 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251852c040200000000000000) :=
(br 68
closed0_331
closed0_338)

set_option maxHeartbeats 8000000 in
private theorem closed0_340 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251842c040200000000000000) :=
(br 80
closed0_328
closed0_339)

set_option maxHeartbeats 8000000 in
private theorem closed0_341 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904251842c000200000000000000) :=
(br 66
(k 5 15 0x5344596324a2b4bb16639c5143d8610d20a1514348ad14e2a4318db29a3b4574a31e44599e14223cc7)
closed0_340)

set_option maxHeartbeats 8000000 in
private theorem closed0_342 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c505904211842c000200000000000000) :=
(br 94
(k 5 10 0xd34dc638ab1aa2fc4790108f1d24ac5190727231cb09421a61452b21691e49489)
closed0_341)

set_option maxHeartbeats 8000000 in
private theorem closed0_343 : ClosedState 0 238 (0x200000000000000000000009000210004000040000000000000000000001, 0x100404110c5059042118424000200000000000000) :=
(br 75
closed0_325
closed0_342)

set_option maxHeartbeats 8000000 in
private theorem closed0_344 : ClosedState 0 238 (0x200000000000000000000001000210004000040040000000000000000001, 0x100484110c505b04211a426000200000000000000) :=
(br 115
(k 1 1 0xa3)
(k 5 12 0x1022b4bb0ee18c102698430aa1a49f1161fc4b821e319422eca308788f56c4590123e5f8299351d22b4c7))

set_option maxHeartbeats 8000000 in
private theorem closed0_345 : ClosedState 0 238 (0x200000000000000000000001000210004000040040000000000000000001, 0x100484110c505b04211a424000200000000000000) :=
(br 73
(k 3 4 0x1422fc348bb)
closed0_344)

set_option maxHeartbeats 8000000 in
private theorem closed0_346 : ClosedState 0 238 (0x200000000000000000000001000210004000040040000000000000000001, 0x100484110c505904211a424000200000000000000) :=
(br 109
(k 4 7 0x6a8bf23e1d257c6989f20ea38bb)
closed0_345)

set_option maxHeartbeats 8000000 in
private theorem closed0_347 : ClosedState 0 238 (0x200000000000000000000001000210004000040002000000000000000001, 0x100684110c505904291a664000200000000000000) :=
(br 143
(k 2 3 0x1d29a88f)
(k 5 10 0x14c46c31d5711636cd51472ce43c4b8f722e5688502b4cf1b69a8971ce83833c5d91b20c8b8e71ee41c8f))

set_option maxHeartbeats 8000000 in
private theorem closed0_348 : ClosedState 0 238 (0x200000000000000000000001000210004000040002000000000000000001, 0x100484110c505904291a664000200000000000000) :=
(br 149
(k 2 3 0x20e678e7)
closed0_347)

set_option maxHeartbeats 8000000 in
private theorem closed0_349 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c50db04291a6ee210200000000000000) :=
(br 157
(k 5 11 0x4487d9372362cc429171ee31c1761eccf224a91251da51c9a8638f746ca1)
(k 5 9 0x568a91da0139aa31ca117d15a478ed256678698d519619e32c8f1da0679125497608f2ec8c93754d47))

set_option maxHeartbeats 8000000 in
private theorem closed0_350 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c50db04291a66e210200000000000000) :=
(br 79
(k 5 8 0x1ee18e51419e3d9aa5f45d0cf0cf354838bb4d42ec2a4358bb33d470479a63dc358ad1764aced)
closed0_349)

set_option maxHeartbeats 8000000 in
private theorem closed0_351 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c50db04291a66e200200000000000000) :=
(br 64
(k 5 10 0x1251a646c6585d89f1661b42ec830aa768354a115a3a8678c215a1a489)
closed0_350)

set_option maxHeartbeats 8000000 in
private theorem closed0_352 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c50d904291a66e200200000000000000) :=
(br 109
(k 5 10 0x112214c71aa2ec3fa3e1da2ec1ac678bb224aca8e13e838cb)
closed0_351)

set_option maxHeartbeats 8000000 in
private theorem closed0_353 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c505904291a66e200200000000000000) :=
(br 115
(k 2 2 0x638db)
closed0_352)

set_option maxHeartbeats 8000000 in
private theorem closed0_354 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c505904291a66e000200000000000000) :=
(br 69
(k 3 6 0x569530ee2cc738cb)
closed0_353)

set_option maxHeartbeats 8000000 in
private theorem closed0_355 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c505904291a666000200000000000000) :=
(br 75
(k 5 12 0xa98fe43c8f8ed2f44f85d9b610a1843486533c47c5e8cf0f65486590217654c8b)
closed0_354)

set_option maxHeartbeats 8000000 in
private theorem closed0_356 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c505904291a664000200000000000000) :=
(br 73
closed0_348
closed0_355)

set_option maxHeartbeats 8000000 in
private theorem closed0_357 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c505904211a664000200000000000000) :=
(br 95
(k 4 7 0x4f86905999e22c6d95a32c2365d8631a632c8f)
closed0_356)

set_option maxHeartbeats 8000000 in
private theorem closed0_358 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c505904211a464000200000000000000) :=
(br 81
(k 5 11 0x7b89288da7243c51d2b33c2ec9f05d90f11e6792607b33cb31f626a18c9594b2322cc9b90f1f69d8e7)
closed0_357)

set_option maxHeartbeats 8000000 in
private theorem closed0_359 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c505904211a424000200000000000000) :=
(br 78
closed0_346
closed0_358)

set_option maxHeartbeats 8000000 in
private theorem closed0_360 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x100484110c5059042118424000200000000000000) :=
(br 85
(k 5 9 0x1ec518d30a310a5489f0d20ad196b192b2042a48f15f29627c8b93913936d1f)
closed0_359)

set_option maxHeartbeats 8000000 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000001000210004000040000000000000000000001, 0x10c5059042100000000000000000000000) :=
(br 142
(br 82
closed0_8
(br 77
closed0_18
(br 88
closed0_23
(br 67
closed0_39
closed0_54))))
(br 88
(br 82
closed0_60
(br 162
closed0_66
(br 157
closed0_67
closed0_79)))
(br 82
(br 136
closed0_83
(br 78
closed0_95
(br 64
closed0_106
(br 154
closed0_112
(br 160
closed0_121
(br 150
closed0_130
(br 146
closed0_140
(br 162
closed0_159
closed0_169))))))))
(br 160
(br 157
closed0_170
closed0_191)
(br 74
closed0_209
(br 77
(br 147
closed0_232
(br 68
closed0_236
closed0_262))
(br 150
closed0_267
(br 136
closed0_273
(br 87
(br 170
closed0_276
(br 166
closed0_290
(br 157
closed0_294
closed0_311)))
(br 57
closed0_323
(br 147
closed0_343
closed0_360)))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000411008000210004000040000000000000000000001, 0x200000a410110c5049040020000080000000000000000) :=
(br 143
(k 5 9 0xb38e10db1b15b47095f25659caf0d52ce618244db1d2384c7)
(k 4 7 0xb29131b61da514c288992b2d6b2ace31a74917))

set_option maxHeartbeats 8000000 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000411008000210004000040000000000000000000001, 0x2000008410110c5049040020000080000000000000000) :=
(br 153
(k 0 0 0x0)
closed1_0)

set_option maxHeartbeats 8000000 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000411000000210004000040000000000000000000001, 0x2000428490110c5449240021000080000000000000000) :=
(br 97
(k 4 7 0x12c6d88d91f6a474aca70917)
(k 5 9 0x56c5d57b44c41c6897b11f19e12c47cdb266b28e938423e6359b1aa45d5f))

set_option maxHeartbeats 8000000 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000411000000210004000040000000000000000000001, 0x2000428490110c5049240021000080000000000000000) :=
(br 118
(k 0 0 0x0)
closed1_2)

set_option maxHeartbeats 8000000 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000411000000210004000040000000000000000000001, 0x2000028490110c5049240021000080000000000000000) :=
(br 162
(k 3 6 0x57d1b25e45c998ed)
closed1_3)

set_option maxHeartbeats 8000000 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000411000000210004000040000000000000000000001, 0x2000008490110c5049240021000080000000000000000) :=
(br 157
(k 2 3 0x2b64cd13)
closed1_4)

set_option maxHeartbeats 8000000 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000411000000210004000040000000000000000000001, 0x2000008490110c5049040021000080000000000000000) :=
(br 105
(k 3 7 0x41c8997d1b63a476917)
closed1_5)

set_option maxHeartbeats 8000000 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000411000000210004000040000000000000000000001, 0x2000008490110c5049040020000080000000000000000) :=
(br 84
(k 4 9 0xb2a2641cc692f22e4cc236b28749c28f8ed)
closed1_6)

set_option maxHeartbeats 8000000 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000411000000210004000040000000000000000000001, 0x2000008410110c5049040020000080000000000000000) :=
(br 147
closed1_1
closed1_7)

set_option maxHeartbeats 8000000 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000411000000210004000040000000000000000000001, 0x2000008410010c5049040020000080000000000000000) :=
(br 136
(k 3 6 0x33c769811acc88d1)
closed1_8)

set_option maxHeartbeats 8000000 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000400000001, 0x200400a618010c50490c0020000080000000000000000) :=
(br 173
(k 3 5 0x39c6982ec63a0e918cb)
(k 5 10 0x16729e5b4aa89540418e579131a428a554c726a59441c899ce5482bd1325e39cb3895264554d1))

set_option maxHeartbeats 8000000 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000400000001, 0x200400a418010c50490c0020000080000000000000000) :=
(br 149
(k 2 3 0x1a273907)
closed1_10)

set_option maxHeartbeats 8000000 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000400000001, 0x2004008418010c50490c0020000080000000000000000) :=
(br 153
(k 2 3 0x4d46d8ed)
closed1_11)

set_option maxHeartbeats 8000000 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000400000001, 0x2004008410010c50490c0020000080000000000000000) :=
(br 143
(k 0 0 0x0)
closed1_12)

set_option maxHeartbeats 8000000 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000400000001, 0x2004008410010c5049040020000080000000000000000) :=
(br 103
(k 4 9 0x23ce1070a3e644a5a6a59c7682546d9c2a28d1)
closed1_13)

set_option maxHeartbeats 8000000 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000051000000210004000040000000000000000000001, 0xa004008410010c5049040020000080000000400000000) :=
(br 103
(k 2 3 0x49c928bf)
(k 5 11 0x1da15445856d016749282a8d317e22c236af8e141c15b4045d91e2fc9192554ce910155439d33))

set_option maxHeartbeats 8000000 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0xa04c408650010c5049040020000080000000400000000) :=
(br 173
(k 4 12 0x41c8f88f818e23a3e9a9571ce898cb302564998ed)
(k 5 11 0x26a808cf0c70e146d1f0ae828ccf18e938bf1c28f8a38a397b47da72fab6851c709352ca5650119e3b561))

set_option maxHeartbeats 8000000 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0xa04c408450010c5049040020000080000000400000000) :=
(br 149
(k 3 6 0x49c226564938d54d4e9)
closed1_16)

set_option maxHeartbeats 8000000 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0xa044408450010c5049040020000080000000400000000) :=
(br 167
(k 3 5 0x8f9532229a8e1)
closed1_17)

set_option maxHeartbeats 8000000 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0xa044408410010c5049040020000080000000400000000) :=
(br 146
(k 3 4 0x12722e31d1f)
closed1_18)

set_option maxHeartbeats 8000000 in
private theorem closed1_20 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0xa004408410010c5049040020000080000000400000000) :=
(br 170
(k 4 7 0xb0a2e41c36d5311339c4045d9331c26391f)
closed1_19)

set_option maxHeartbeats 8000000 in
private theorem closed1_21 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0xa004008410010c5049040020000080000000400000000) :=
(br 162
closed1_15
closed1_20)

set_option maxHeartbeats 8000000 in
private theorem closed1_22 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0x2004008410010c5049040020000080000000400000000) :=
(br 179
(k 5 8 0x8b95e708ed0cf1da404919a624a47d5f15214623c4d8bb23e61d27)
closed1_21)

set_option maxHeartbeats 8000000 in
private theorem closed1_23 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0x2004008410010c5049040020000080000000000000000) :=
(br 34
closed1_14
closed1_22)

set_option maxHeartbeats 8000000 in
private theorem closed1_24 : ClosedState 0 238 (0x200000000000000000011000000210004000040000000000000000000001, 0x2000008410010c5049040020000080000000000000000) :=
(br 166
closed1_9
closed1_23)

set_option maxHeartbeats 8000000 in
private theorem closed1_25 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x3240508410010c5049440025800080000000000000000) :=
(br 99
(k 4 8 0xc523e1e45e88f98634c4d8a5)
(k 5 13 0x1e5533623a4be849cc54c4529811225c468833d4f2ce57cab87924e9991f))

set_option maxHeartbeats 8000000 in
private theorem closed1_26 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x2240508410010c5049440025800080000000000000000) :=
(br 176
(k 2 2 0x3c8d1)
closed1_25)

set_option maxHeartbeats 8000000 in
private theorem closed1_27 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x2240508410010c5049040025800080000000000000000) :=
(br 106
(k 3 4 0xac93313f33246d1f)
closed1_26)

set_option maxHeartbeats 8000000 in
private theorem closed1_28 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x2200508410010c5049040025800080000000000000000) :=
(br 170
(k 3 5 0x41d5318e628d5)
closed1_27)

set_option maxHeartbeats 8000000 in
private theorem closed1_29 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x2000508410010c5049040025800080000000000000000) :=
(br 173
(k 4 7 0xb119e6c4b0a6a20e6989b)
closed1_28)

set_option maxHeartbeats 8000000 in
private theorem closed1_30 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x2000508410010c5049040024800080000000000000000) :=
(br 84
(k 4 8 0x27c26ab28aca3e634910c726c52933)
closed1_29)

set_option maxHeartbeats 8000000 in
private theorem closed1_31 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x2000508410010c5049040024000080000000000000000) :=
(br 83
(k 4 8 0x8e92311d0fcae88ba6236c528ab)
closed1_30)

set_option maxHeartbeats 8000000 in
private theorem closed1_32 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x2000508410010c5049040020000080000000000000000) :=
(br 86
(k 4 7 0x552ca2a41429aa3e48c5389b)
closed1_31)

set_option maxHeartbeats 8000000 in
private theorem closed1_33 : ClosedState 0 238 (0x200000000000000000001004000210004000040000000000000000000001, 0x2000108410010c5049040020000080000000000000000) :=
(br 162
(k 3 4 0x1074cc8d8d3)
closed1_32)

set_option maxHeartbeats 8000000 in
private theorem closed1_34 : ClosedState 0 238 (0x200000040000000000001000000210004000040400000000000400000001, 0x2000108450110c5049140030110080010400000000000) :=
(br 84
(k 4 7 0x1ce31c988cb0bd404c68ed)
(k 5 9 0x17a31c2c826c458f620c2bcd505393b55493945215012e210a0e945d0127638531))

set_option maxHeartbeats 8000000 in
private theorem closed1_35 : ClosedState 0 238 (0x200000040000000000001000000210004000040400000000000400000001, 0x2000108450110c5049140030110080010000000000000) :=
(br 46
(k 0 0 0x0)
closed1_34)

set_option maxHeartbeats 8000000 in
private theorem closed1_36 : ClosedState 0 238 (0x200000040000000000001000000210004000040400000000000400000001, 0x2000108450110c5049040030110080010000000000000) :=
(br 104
(k 2 3 0x4fc57855)
closed1_35)

set_option maxHeartbeats 8000000 in
private theorem closed1_37 : ClosedState 0 238 (0x200000040000000000001000000210004000040400000000000400000001, 0x2000108450010c5049040030110080010000000000000) :=
(br 136
(k 4 6 0x6598e80822ccb3ec6a835)
closed1_36)

set_option maxHeartbeats 8000000 in
private theorem closed1_38 : ClosedState 0 238 (0x200000040000000000001000000210004000040400000000000400000001, 0x2000108450010c5049040030110080000000000000000) :=
(br 52
(k 3 7 0x1da43c2c8834c46a85d)
closed1_37)

set_option maxHeartbeats 8000000 in
private theorem closed1_39 : ClosedState 0 238 (0x200000040000000000001000000210004000040400000000000400000001, 0x2000108450010c5049040030010080000000000000000) :=
(br 80
(k 4 8 0x538c7071a2e4ec738f328a42855)
closed1_38)

set_option maxHeartbeats 8000000 in
private theorem closed1_40 : ClosedState 0 238 (0x200000040000000000001000000210004000040400000000000400000001, 0x2000108450010c5049040030000080000000000000000) :=
(br 76
(k 5 10 0x11b15e4d48792b2464441e49f8af26a8982bc8d93b28a1e5554bd01)
closed1_39)

set_option maxHeartbeats 8000000 in
private theorem closed1_41 : ClosedState 0 238 (0x200000040000000000001000000210004000040400000000000400000001, 0x2000108450010c5049040020000080000000000000000) :=
(br 88
(k 3 5 0x32c5186d8cb14e328d1)
closed1_40)

set_option maxHeartbeats 8000000 in
private theorem closed1_42 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000400000001, 0x40000000200050c454010c5049040020800080000000000000000) :=
(br 170
(k 5 12 0x769011aa384698bb06a90726c658ed26261c2c8af1a66391f)
(k 4 9 0x26c4188f152b28284ad98e47c998ed2622c55d))

set_option maxHeartbeats 8000000 in
private theorem closed1_43 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000400000001, 0x40000000200010c454010c5049040020800080000000000000000) :=
(br 162
(k 5 10 0x1c23b46988f026d1b11e638e71a218e1543f92b30d0108ba0244c988e74cc23cb1)
closed1_42)

set_option maxHeartbeats 8000000 in
private theorem closed1_44 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000400000001, 0x40000000200010c454010c5049040020000080000000000000000) :=
(br 83
(k 5 10 0x3a46989f8af1a6918a98d30d35152f0f31fc9591f22211e2ac688c727e2bd27)
closed1_43)

set_option maxHeartbeats 8000000 in
private theorem closed1_45 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000400000001, 0x40000000200010c450010c5049040020000080000000000000000) :=
(br 142
(k 3 4 0x9915247d65)
closed1_44)

set_option maxHeartbeats 8000000 in
private theorem closed1_46 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000400000001, 0x400000002000108450010c5049040020000080000000000000000) :=
(br 154
(k 4 6 0x8b1625086510619631ca7)
closed1_45)

set_option maxHeartbeats 8000000 in
private theorem closed1_47 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000400000001, 0x2000108450010c5049040020000080000000000000000) :=
(br 210
closed1_41
closed1_46)

set_option maxHeartbeats 8000000 in
private theorem closed1_48 : ClosedState 0 238 (0x200000000000000000041000000210004000040400000000000000000001, 0x200010c450010c5049040020000080000000400000000) :=
(br 149
(k 3 4 0x1c235479927)
(k 5 11 0x43c70816445a2e8095f0c741c4c44c517116548d305e8f254c5588b1a68991d13115f53c798d52ce5b527))

set_option maxHeartbeats 8000000 in
private theorem closed1_49 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000000000001, 0x200050c450010c5049040020000080000000400000000) :=
(br 106
(k 4 5 0x12f2461da9392b1271523851f)
(k 5 13 0x3b41c2919112be2a48991d24e34c5d8ae927226a3aa61361fc57869a0e15e136be99623cc7))

set_option maxHeartbeats 8000000 in
private theorem closed1_50 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000000000001, 0x200010c450010c5049040020000080000000400000000) :=
(br 162
closed1_48
closed1_49)

set_option maxHeartbeats 8000000 in
private theorem closed1_51 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000000000001, 0x2000108450010c5049040020000080000000400000000) :=
(br 154
(k 4 11 0xe714e56caa87318e18ea38b11135145091f)
closed1_50)

set_option maxHeartbeats 8000000 in
private theorem closed1_52 : ClosedState 0 238 (0x200000000000000000001000000210004000040400000000000000000001, 0x2000108450010c5049040020000080000000000000000) :=
(br 34
closed1_47
closed1_51)

set_option maxHeartbeats 8000000 in
private theorem closed1_53 : ClosedState 0 238 (0x200000000000000000001400010210004000040000000000000000000001, 0x2000108450010c5049440020400080000000000000000) :=
(br 85
(k 3 4 0xaf95ea691d)
(k 5 11 0xa4a3a605651422c48085889114256c959012aa27c18ed49012364744563c46c0e62bc693154d))

set_option maxHeartbeats 8000000 in
private theorem closed1_54 : ClosedState 0 238 (0x200000000000000000001400010210004000040000000000000000000001, 0x2000108450010c5049040020400080000000000000000) :=
(br 106
(k 2 2 0xc0845)
closed1_53)

set_option maxHeartbeats 8000000 in
private theorem closed1_55 : ClosedState 0 238 (0x200000000000000000401400000210004000050000000000000000000001, 0x2000108450110c5049040020400080000000000000000) :=
(br 141
(k 4 8 0x28e5dc9d92719639c548cf)
(k 5 12 0x38c7d8e71d256c6054744c1c2678899c63a45d89147c44ccb033d1f24e5598643c1c2c289f1ce3a545))

set_option maxHeartbeats 8000000 in
private theorem closed1_56 : ClosedState 0 238 (0x200000000000000000401400000210004000040000000000000000000001, 0x2000108450110c5049040030500080000000000000000) :=
(br 112
(k 5 9 0x932bc2362acc319e27c9515318e46c990baa3e43c9792b1d2a4959)
(k 5 9 0xcf07b18624c6aa3e34e99856d2709398e8f92b2363542b28fb0276947))

set_option maxHeartbeats 8000000 in
private theorem closed1_57 : ClosedState 0 238 (0x200000000000000000401400000210004000040000000000000000000001, 0x2000108450110c5049040030400080000000000000000) :=
(br 80
(k 5 12 0x4994723e38ce10e61324f8af0cb56456465a8a196638a9)
closed1_56)

set_option maxHeartbeats 8000000 in
private theorem closed1_58 : ClosedState 0 238 (0x200000000000000000401400000210004000040000000000000000000001, 0x2000108450110c5049040020400080000000000000000) :=
(br 88
closed1_55
closed1_57)

set_option maxHeartbeats 8000000 in
private theorem closed1_59 : ClosedState 0 238 (0x200000040000000000001400000210004000040000000000000400000001, 0x2004108450110c5049040020400080000000000000000) :=
(br 88
(k 4 7 0x28c5d8cb18612a194ab236113292c58e714e50d45)
(k 5 10 0xcf292b28c71aa18632c6a831d1326429c5d8cb2a42a86aab2808578254391268091b23a508ed))

set_option maxHeartbeats 8000000 in
private theorem closed1_60 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000400000001, 0x400000002004108450110c50c9040030d00080000000000000000) :=
(br 87
(k 5 11 0x156708931da4046a8cb041a02638ad1011aa32c9995518e4c8748cb20e38547)
(k 4 9 0x499861cc264418c71265594b11628ccf))

set_option maxHeartbeats 8000000 in
private theorem closed1_61 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000400000001, 0x400000002004108450110c50c9040030c00080000000000000000) :=
(br 80
(k 4 6 0x49a0219e8d90708312663945)
closed1_60)

set_option maxHeartbeats 8000000 in
private theorem closed1_62 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000400000001, 0x400000002004108450110c50c9040020c00080000000000000000) :=
(br 88
(k 4 6 0x53c938a12b251c104658a328a284cf)
closed1_61)

set_option maxHeartbeats 8000000 in
private theorem closed1_63 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000400000001, 0x400000002004108450110c50c9040020400080000000000000000) :=
(br 83
(k 3 3 0x17631c284af)
closed1_62)

set_option maxHeartbeats 8000000 in
private theorem closed1_64 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000400000001, 0x400000002004108450110c5049040020400080000000000000000) :=
(br 115
(k 3 4 0xa10a115a458c7)
closed1_63)

set_option maxHeartbeats 8000000 in
private theorem closed1_65 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000400000001, 0x2004108450110c5049040020400080000000000000000) :=
(br 210
closed1_59
closed1_64)

set_option maxHeartbeats 8000000 in
private theorem closed1_66 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000000000001, 0x2004508450110c5049040022400080000000400000000) :=
(br 106
(k 5 9 0x24e28ccf03c9c22449f15e2fcaa824c618c70c28094221e4fd57)
(k 5 13 0x2464bd071d25648994f08995e2ec3ec488ad14224ccf1964ac8f8bf46c2bc618ad19e6389f))

set_option maxHeartbeats 8000000 in
private theorem closed1_67 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000000000001, 0x2004508450110c5049040020400080000000400000000) :=
(br 85
(k 4 11 0x54c4f8cf13339d1323e15a6388f9aa29cab923)
closed1_66)

set_option maxHeartbeats 8000000 in
private theorem closed1_68 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000000000001, 0x2004108450110c5049040020400080000000400000000) :=
(br 162
(k 5 10 0x3cc7938461830d0720257c658bf29e1ce899d2202354404838b133ca1)
closed1_67)

set_option maxHeartbeats 8000000 in
private theorem closed1_69 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000000000001, 0x2004108450110c5049040020400080000000000000000) :=
(br 34
closed1_65
closed1_68)

set_option maxHeartbeats 8000000 in
private theorem closed1_70 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000000000001, 0x2000108450110c5049040020400080000000000000000) :=
(br 166
closed1_58
closed1_69)

set_option maxHeartbeats 8000000 in
private theorem closed1_71 : ClosedState 0 238 (0x200000000000000000001400000210004000040000000000000000000001, 0x2000108450010c5049040020400080000000000000000) :=
(br 136
closed1_54
closed1_70)

set_option maxHeartbeats 8000000 in
private theorem closed1_72 : ClosedState 0 238 (0x200000000000000000041000000210004400040000000000000000000001, 0x200010c450010c5049040820400080000000000000000) :=
(br 166
(k 4 6 0x34c938e16343ec898d11421156d)
(k 5 11 0x11b2b632c33caa90f22e4cd132560c330252410a554768f2d08e92b243d010d10369368092b63c45))

set_option maxHeartbeats 8000000 in
private theorem closed1_73 : ClosedState 0 238 (0x200000000000000000041000000210004400040000000000000000000001, 0x200010c450010c5049040020400080000000000000000) :=
(br 95
(k 1 1 0xc3)
closed1_72)

set_option maxHeartbeats 8000000 in
private theorem closed1_74 : ClosedState 0 238 (0x200000000000000000401000000210004400040000000000000000000001, 0x14002100d0c450010c5449040020400080000000000000000) :=
(br 153
(k 3 6 0x258db2ea55c8b927)
(k 5 10 0x2ae31c8d9491d2b29262ca44c6d91f3221263a4e15b444c11224c911c28fba22ae1c234cafad649d5b))

set_option maxHeartbeats 8000000 in
private theorem closed1_75 : ClosedState 0 238 (0x200000000000000000401000000210004400040000000000000000000001, 0x10002100d0c450010c5449040020400080000000000000000) :=
(br 190
(k 0 0 0x0)
closed1_74)

set_option maxHeartbeats 8000000 in
private theorem closed1_76 : ClosedState 0 238 (0x200000000000000000401000000210004400040000000000000000000001, 0x1000210050c450010c5449040020400080000000000000000) :=
(br 163
(k 4 6 0x44c8f8e15b41c28f91752430a634a49c2224e9)
closed1_75)

set_option maxHeartbeats 8000000 in
private theorem closed1_77 : ClosedState 0 238 (0x200000000000000000401000000210004400040000000000000000000001, 0x210050c450010c5449040020400080000000000000000) :=
(br 192
(k 3 5 0x1a2499c26351f)
closed1_76)

set_option maxHeartbeats 8000000 in
private theorem closed1_78 : ClosedState 0 238 (0x200000000000000000401000000210004400040000000000000000000001, 0x200050c450010c5449040020400080000000000000000) :=
(br 172
(k 5 9 0x47c47cd12aa13344cb891219149c979332ae51d8d12b23ee48e1)
closed1_77)

set_option maxHeartbeats 8000000 in
private theorem closed1_79 : ClosedState 0 238 (0x200000000000000000401000000210004400040000000000000000000001, 0x200050c450010c5049040020400080000000000000000) :=
(br 118
(k 2 2 0x938af)
closed1_78)

set_option maxHeartbeats 8000000 in
private theorem closed1_80 : ClosedState 0 238 (0x200000000080000000001000000210004400040000000000000400000001, 0x200450c450010c5049040020400080000000000000000) :=
(br 170
(k 4 9 0x2b6342998ed29e4bcb695925618645d1f)
(k 5 13 0x309011d2a39233849991f0d321eac8ed16d1da56497936ae8af))

set_option maxHeartbeats 8000000 in
private theorem closed1_81 : ClosedState 0 238 (0x200000000000000000001000000210004400040000000000000400000001, 0x80000200450c450010c5049040020400080000000000000000) :=
(br 170
(k 5 10 0x3447f47c7180ee578f2344748ac942808ed1520d231d6d)
(k 4 10 0xb0a26524e12220e119e50a023b45b4ac9362655d))

set_option maxHeartbeats 8000000 in
private theorem closed1_82 : ClosedState 0 238 (0x200000000000000000001000000210004400040000000000000400000001, 0x200450c450010c5049040020400080000000000000000) :=
(br 199
closed1_80
closed1_81)

set_option maxHeartbeats 8000000 in
private theorem closed1_83 : ClosedState 0 238 (0x200000000000000000001000000210004400040000000000000000000001, 0x204450c450010c5049040020400080000000400000000) :=
(br 118
(k 4 8 0x4d92b40488a4e584578a9)
(k 5 12 0x11f10149c47c91ab618e5b413e808cf2ce36d272464cc8fb0a3922a645c88a02c882ce93a0256d61))

set_option maxHeartbeats 8000000 in
private theorem closed1_84 : ClosedState 0 238 (0x200000000000000000001000000210004400040000000000000000000001, 0x200450c450010c5049040020400080000000400000000) :=
(br 170
(k 5 9 0x639c244c4984bd015f448d611da23e3ec88ab225e44d53)
closed1_83)

set_option maxHeartbeats 8000000 in
private theorem closed1_85 : ClosedState 0 238 (0x200000000000000000001000000210004400040000000000000000000001, 0x200450c450010c5049040020400080000000000000000) :=
(br 34
closed1_82
closed1_84)

set_option maxHeartbeats 8000000 in
private theorem closed1_86 : ClosedState 0 238 (0x200000000000000000001000000210004400040000000000000000000001, 0x200050c450010c5049040020400080000000000000000) :=
(br 166
closed1_79
closed1_85)

set_option maxHeartbeats 8000000 in
private theorem closed1_87 : ClosedState 0 238 (0x200000000000000000001000000210004400040000000000000000000001, 0x200010c450010c5049040020400080000000000000000) :=
(br 162
closed1_73
closed1_86)

set_option maxHeartbeats 8000000 in
private theorem closed1_88 : ClosedState 0 238 (0x200000000000000000401000010210004000042000000000000000000001, 0x200010c450010c5049440020400080000000000000000) :=
(br 147
(k 4 6 0x8389595e47441cc31072be4d913)
(k 5 9 0x9997b2644c4d31a226241c8e88ba364ac4cd4f27e4d84cd4f20e4ad5f))

set_option maxHeartbeats 8000000 in
private theorem closed1_89 : ClosedState 0 238 (0x200000000000000000001000010210004000042000000000000000000001, 0x200010c450010c5049440020400080000000000000000) :=
(br 166
closed1_88
(k 3 4 0x1a653caf8c5))

set_option maxHeartbeats 8000000 in
private theorem closed1_90 : ClosedState 0 238 (0x200000000000000040001000010210004000040000000000000000000001, 0x204010c450010c5049440022400080000000000000000) :=
(br 97
(k 4 8 0x7395b17e535271a698831d271a653559)
(k 5 11 0xa1863cb118e24c4f8bd29a98907083a4e09b1a69890753491046cc71b633ca6a4e2b24c4d315950d13))

set_option maxHeartbeats 8000000 in
private theorem closed1_91 : ClosedState 0 238 (0x200000000000000000401000010210004000040000000000000000000001, 0x244010c450010c5049440022400080000000000000000) :=
(br 99
(k 5 10 0x24e3153120e12718a53d312e6998d314f17344c8d94b1a2a3836d315943b549)
(k 5 8 0xd31b639c1f644cc32be2ec6991e28e18a49d652b623a244a791757d1b))

set_option maxHeartbeats 8000000 in
private theorem closed1_92 : ClosedState 0 238 (0x200000000000000000001000010210004000040000000000000000000001, 0x244410c450010c5049440022400080000000000000000) :=
(br 142
(k 5 11 0xa391b4c483889ace2621454f13156c5940f3226a195f594938c5067aca4cc899321434c4ed69445)
(k 4 8 0x15300c65c49b256988f222949))

set_option maxHeartbeats 8000000 in
private theorem closed1_93 : ClosedState 0 238 (0x200000000000000000001000010210004000040000000000000000000001, 0x244010c450010c5049440022400080000000000000000) :=
(br 166
closed1_91
closed1_92)

set_option maxHeartbeats 8000000 in
private theorem closed1_94 : ClosedState 0 238 (0x200000000000000000001000010210004000040000000000000000000001, 0x204010c450010c5049440022400080000000000000000) :=
(br 174
closed1_90
closed1_93)

set_option maxHeartbeats 8000000 in
private theorem closed1_95 : ClosedState 0 238 (0x200000000000000000001000010210004000040000000000000000000001, 0x200010c450010c5049440022400080000000000000000) :=
(br 170
(k 5 8 0x27646c988d114226229c699072461871a6808809313b41798ec78314ed2b657d4d)
closed1_94)

set_option maxHeartbeats 8000000 in
private theorem closed1_96 : ClosedState 0 238 (0x200000000000000000001000010210004000040000000000000000000001, 0x200010c450010c5049440020400080000000000000000) :=
(br 85
closed1_89
closed1_95)

set_option maxHeartbeats 8000000 in
private theorem closed1_97 : ClosedState 0 238 (0x200000000000000004401000000210004000040000000000000000000001, 0x200010c652110c5049540020400080000000000000000) :=
(br 143
(k 5 7 0x1223849894f0e118a5782bc9f13215e3849317a31ce3)
(k 5 11 0x1c26046da26bf8771f620e45ce32a61c655c23c4cc8998e38d174c4262488e111738c4ccac8e131d2f))

set_option maxHeartbeats 8000000 in
private theorem closed1_98 : ClosedState 0 238 (0x200000000000000004401000000210004000040000000000000000000001, 0x200010c452110c5049540020400080000000000000000) :=
(br 149
(k 2 2 0x578e7)
closed1_97)

set_option maxHeartbeats 8000000 in
private theorem closed1_99 : ClosedState 0 238 (0x200000000000000004401000000210004000040000000000000000000001, 0x200010c450110c5049540020400080000000000000000) :=
(br 141
(k 5 8 0x26c6195b18d23e57cad92229e47c2a6638e71525e8579b630d31)
closed1_98)

set_option maxHeartbeats 8000000 in
private theorem closed1_100 : ClosedState 0 238 (0x200000000000000004401000000210004000040000000000000000000001, 0x200010c450110c5049440020400080000000000000000) :=
(br 104
(k 3 5 0x13320e47c708c7)
closed1_99)

set_option maxHeartbeats 8000000 in
private theorem closed1_101 : ClosedState 0 238 (0x200000000000000000401100000210004000041000000000000000000001, 0x204010c658110c5049440020400080000000000000000) :=
(br 141
(k 3 6 0xb39272fa4bc6d94f)
(k 5 12 0x12627c9b1c24bc588a323a2b4658314e719e32c36c658cf43c8b0639d238c658b123a33cd3))

set_option maxHeartbeats 8000000 in
private theorem closed1_102 : ClosedState 0 238 (0x200000000000000000401000000210004000041000000000000000000001, 0x204010c658110c5049440020400080000000000000000) :=
(br 152
closed1_101
(k 5 12 0x9d94f21ec182c52756c8e91728e60499849c6291d5ac8b88da8e6042c470a6689971))

set_option maxHeartbeats 8000000 in
private theorem closed1_103 : ClosedState 0 238 (0x200000000000000000401000000210004000041000000000000000000001, 0x204010c458110c5049440020400080000000000000000) :=
(br 149
(k 4 7 0x898a78ed33c9790714f1da87933)
closed1_102)

set_option maxHeartbeats 8000000 in
private theorem closed1_104 : ClosedState 0 238 (0x200000000000000000401000000210004000041000000000000000000001, 0x204010c450110c5049440020400080000000000000000) :=
(br 143
(k 5 11 0x2f465845931070916a59c63149395f21e1e42e67095f24e6388392718a3b51b)
closed1_103)

set_option maxHeartbeats 8000000 in
private theorem closed1_105 : ClosedState 0 238 (0x200000000000000000441000000210004000040000000000000000000001, 0x204010c656110c5049442021400080000000000000000) :=
(br 147
(k 4 7 0x1890e33629895922e1a63a4ba9172b2588d1)
(k 5 12 0x4bd170b109892f2ca5d47926c688658a3a5e564a595b34c45a264ec4c4e1))

set_option maxHeartbeats 8000000 in
private theorem closed1_106 : ClosedState 0 238 (0x200000000000000000441000000210004000040000000000000000000001, 0x204010c456110c5049442021400080000000000000000) :=
(br 149
(k 4 5 0x99142344678314e91323cc9f)
closed1_105)

set_option maxHeartbeats 8000000 in
private theorem closed1_107 : ClosedState 0 238 (0x200000000000000000441000000210004000040000000000000000000001, 0x204010c454110c5049442021400080000000000000000) :=
(br 141
(k 5 11 0xed28e979ce28e53c2627091324c8b92714756cb999e26253c838a5ab663856d0729e45d5f)
closed1_106)

set_option maxHeartbeats 8000000 in
private theorem closed1_108 : ClosedState 0 238 (0x200000000000000000441000000210004000040000000000000000000001, 0x204010c450110c5049442021400080000000000000000) :=
(br 142
(k 3 5 0x34cd299b2e62e65649f)
closed1_107)

set_option maxHeartbeats 8000000 in
private theorem closed1_109 : ClosedState 0 238 (0x200000000000000000441000000210004000040000000000000000000001, 0x204010c450110c5049440021400080000000000000000) :=
(br 97
(k 5 6 0x1272621d24cd7315b47444cce93146c43c4f8d319e46d2b)
closed1_108)

set_option maxHeartbeats 8000000 in
private theorem closed1_110 : ClosedState 0 238 (0x200000000000000000401000000210004008040000000000000000000001, 0x204050c452110c5059444021400080000000000000000) :=
(br 175
(k 4 8 0xda9751a2c88d32ca60424e26caf30e34ced)
(k 5 9 0x1132b64744c48eada1da1da38d312da5785d5910ea594d88d149c4c4748989da1d45088925e344d3))

set_option maxHeartbeats 8000000 in
private theorem closed1_111 : ClosedState 0 238 (0x200000000000000000401000000210004008040000000000000000000001, 0x204050c452110c5049444021400080000000000000000) :=
(br 112
(k 4 12 0x748db10a8f89b24e474698990e952468931)
closed1_110)

set_option maxHeartbeats 8000000 in
private theorem closed1_112 : ClosedState 0 238 (0x200000000000000000401000000210004008040000000000000000000001, 0x204050c452110c5049440021400080000000000000000) :=
(br 98
(k 5 11 0x26d0723e3c9491320f22bc9795922e4743ed470af47c659421d24748b8d319618531)
closed1_111)

set_option maxHeartbeats 8000000 in
private theorem closed1_113 : ClosedState 0 238 (0x200000000000000000401000000210004008040000000000000000000001, 0x204050c450110c5049440021400080000000000000000) :=
(br 141
(k 5 14 0x71ace524ad8ed26214b41c930ed1f6af94f22e4bc385470a48a13847697126224d1f0cf156384d1)
closed1_112)

set_option maxHeartbeats 8000000 in
private theorem closed1_114 : ClosedState 0 238 (0x200000000000000000401000000210004000040080000000000000000001, 0x204050c450110c5049448021400080000000000000000) :=
(br 113
(k 5 11 0x1461591328f88b23a678bb04992f384578a3132629170578993146d93625e23cd3)
(k 5 16 0x57c358ad36ce129e3b461a3e1755652f23a49c595310a220e3ec93a661074cd7d))

set_option maxHeartbeats 8000000 in
private theorem closed1_115 : ClosedState 0 238 (0x200000000000400000401000000210004000040000000000000000000001, 0x204050e4d0190c5149448021480080000000000000000) :=
(br 149
(k 0 0 0x0)
(k 5 16 0x52c10719e24479ada5dca7832949314e12e2635471da45c45cc191311751d31073a621c68995913145d2f))

set_option maxHeartbeats 8000000 in
private theorem closed1_116 : ClosedState 0 238 (0x200000000000400000401000000210004000040000000000000000000001, 0x204050e450190c5149448021480080000000000000000) :=
(br 147
(k 4 7 0x12f10736cac834a8b9222c4839da26245d47)
closed1_115)

set_option maxHeartbeats 8000000 in
private theorem closed1_117 : ClosedState 0 238 (0x200000000000400000401000000210004000040000000000000000000001, 0x204050c450190c5149448021480080000000000000000) :=
(br 153
(k 4 6 0xe319e508b111320e57879)
closed1_116)

set_option maxHeartbeats 8000000 in
private theorem closed1_118 : ClosedState 0 238 (0x200000000000000080401000000210004000040000000000000000000001, 0x400214050c450190c5149448021480080000000000000000) :=
(br 143
(k 4 8 0xcd8594af0512ee1c20c32bc5149d9b29e8d917)
(k 5 10 0x678ed46ca98db2b60db1c29394f28e4bc8b91d41c3b52b))

set_option maxHeartbeats 8000000 in
private theorem closed1_119 : ClosedState 0 238 (0x200000000000000080401000000210004000040000000000000000000001, 0x400204050c450190c5149448021480080000000000000000) :=
(br 172
(k 1 1 0x11f)
closed1_118)

set_option maxHeartbeats 8000000 in
private theorem closed1_120 : ClosedState 0 238 (0x200000000000000000601000000210004004040000000000000000000001, 0x400284050d450190c5149448021480880000000000000000) :=
(br 137
(k 4 9 0x8da8e4ac9995727e41c8f917)
(k 5 12 0x16b1e630c6d9c26442bd3b22e47c0cf2c4af1c24ec959c61864ac5b4ac9c255953))

set_option maxHeartbeats 8000000 in
private theorem closed1_121 : ClosedState 0 238 (0x200000000000000000601000000210004004040000000000000000000001, 0x400284050c450190c5149448021480880000000000000000) :=
(br 152
(k 3 4 0x23e39c89947)
closed1_120)

set_option maxHeartbeats 8000000 in
private theorem closed1_122 : ClosedState 0 238 (0x200000000000000000401000000210004004040000000000000000000001, 0x400284250d450190c5149448021480888000000000000000) :=
(br 87
(k 5 8 0x1d4718e10c228445ca39071dab98498ab1623cce70e72d63b553)
(k 5 12 0xc31562c43ec398ab2b212a564978791420ab22c4989620c519c249c2e6708b144ccf))

set_option maxHeartbeats 8000000 in
private theorem closed1_123 : ClosedState 0 238 (0x200000000000000000401000000210004004040000000000000000000001, 0x400284250c450190c5149448021480888000000000000000) :=
(br 152
(k 3 4 0x11715e39d73)
closed1_122)

set_option maxHeartbeats 8000000 in
private theorem closed1_124 : ClosedState 0 238 (0x200000000000000000401000000210004004040000000000000000000001, 0x400284250c450190c5149448021480880000000000000000) :=
(br 63
(k 4 9 0x24d652b24cc7694723e24e958498ed2b22ad91)
closed1_123)

set_option maxHeartbeats 8000000 in
private theorem closed1_125 : ClosedState 0 238 (0x200000000000000000401000000210004004040000000000000000000001, 0x400284050c450190c5149448021480880000000000000000) :=
(br 165
closed1_121
closed1_124)

set_option maxHeartbeats 8000000 in
private theorem closed1_126 : ClosedState 0 238 (0x200000000000000000401000000210004004040000000000000000000001, 0x400284050c450190c5149448021480080000000000000000) :=
(br 71
(k 5 7 0x1c60ec898d989b1c68b8898e146c1cc418f352c3cce7)
closed1_125)

set_option maxHeartbeats 8000000 in
private theorem closed1_127 : ClosedState 0 238 (0x200000000000000000401000000210004200040000000000000000000001, 0x400284050c4d0190c514944c021480080000000000000000) :=
(br 151
(k 3 4 0x20ea38ed1070bb45db5)
(k 5 11 0xa38a3a0e4ac22e7d94b14f4ac8985c51b29e5cd4715659c45d3133c5c4838ed15e4c48f))

set_option maxHeartbeats 8000000 in
private theorem closed1_128 : ClosedState 0 238 (0x200000000000000000401000000210004200040000000000000000000001, 0x400284050c450190c514944c021480080000000000000000) :=
(br 147
(k 1 1 0x107)
closed1_127)

set_option maxHeartbeats 8000000 in
private theorem closed1_129 : ClosedState 0 238 (0x200000000000000000401000000210004000040020000000000000000001, 0x400284050c4d0190c514964c021480080000000000000000) :=
(br 118
(k 3 5 0x988fb2bc5d8c3)
(k 5 13 0x899870739b62e661c9f9071f646cc291751c60d5938c0e3186a38bb39d5b08b8e12bd33))

set_option maxHeartbeats 8000000 in
private theorem closed1_130 : ClosedState 0 238 (0x200000000000000000401000000210004000040000000000000000000001, 0x400284050c4d0190c514964c0214a0880000000000000000) :=
(br 178
(k 5 12 0x8d95a1732264aca599e39c99a0e20e3ccbb96b47cab8569492a69f87d93114946d47)
(k 5 11 0x2551b0a498533c9992b25e47caf1ce2d65ec249b513419e1cc998f22548f8ab122106614498e7264b1))

set_option maxHeartbeats 8000000 in
private theorem closed1_131 : ClosedState 0 238 (0x200000000000000000401000000210004000040000000000000000000001, 0x400284050c4d0190c514964c0214a0080000000000000000) :=
(br 71
(k 5 17 0x1ce59c19e30d4b30e53c57a8e2ed1b0838c324c5894f2e6344b59670cf38c5e8f31762ad1f25e2ae39d59)
closed1_130)

set_option maxHeartbeats 8000000 in
private theorem closed1_132 : ClosedState 0 238 (0x200000000000000000401000000210004000040000000000000000000001, 0x400284050c4d0190c514964c021480080000000000000000) :=
(br 77
closed1_129
closed1_131)

set_option maxHeartbeats 8000000 in
private theorem closed1_133 : ClosedState 0 238 (0x200000000000000000401000000210004000040000000000000000000001, 0x400284050c450190c514964c021480080000000000000000) :=
(br 147
(k 4 11 0x2ac7395e45c8394738c8d8bb14730cfb)
closed1_132)

set_option maxHeartbeats 8000000 in
private theorem closed1_134 : ClosedState 0 238 (0x200000000000000000401000000210004000040000000000000000000001, 0x400284050c450190c514944c021480080000000000000000) :=
(br 105
closed1_128
closed1_133)

set_option maxHeartbeats 8000000 in
private theorem closed1_135 : ClosedState 0 238 (0x200000000000000000401000000210004000040000000000000000000001, 0x400284050c450190c5149448021480080000000000000000) :=
(br 98
closed1_126
closed1_134)

set_option maxHeartbeats 8000000 in
private theorem closed1_136 : ClosedState 0 238 (0x200000000000000000401000000210004000040000000000000000000001, 0x400204050c450190c5149448021480080000000000000000) :=
(br 175
closed1_119
closed1_135)

set_option maxHeartbeats 8000000 in
private theorem closed1_137 : ClosedState 0 238 (0x200000000080000004001000000210004000040000000000000400000001, 0x200450c658110c5049440020400080000000000000000) :=
(br 151
(k 4 6 0x4045486d9613846996d11721e31d59)
(k 5 9 0x584b29d24fcb389526615721e9893f2769181f6cc93b2a661c6998e58513))

set_option maxHeartbeats 8000000 in
private theorem closed1_138 : ClosedState 0 238 (0x200000000080000004001000000210004000040000000000000400000001, 0x200410c658110c5049440020400080000000000000000) :=
(br 162
(k 4 5 0x8b1a6808ed1a12be44d33)
closed1_137)

set_option maxHeartbeats 8000000 in
private theorem closed1_139 : ClosedState 0 238 (0x200000000080000004001000000210004000040000000000000400000001, 0x200410c458110c5049440020400080000000000000000) :=
(br 149
(k 0 0 0x0)
closed1_138)

set_option maxHeartbeats 8000000 in
private theorem closed1_140 : ClosedState 0 238 (0x200000000080000004001000000210004000040000000000000400000001, 0x200410c450110c5049440020400080000000000000000) :=
(br 143
(k 0 0 0x0)
closed1_139)

set_option maxHeartbeats 8000000 in
private theorem closed1_141 : ClosedState 0 238 (0x200000000080000000041000000210004000040000000000000400000001, 0x204410c454110c50494c2020400080000000000000000) :=
(br 115
(k 4 7 0x46c5d98e2ac458db0458bb384a7)
(k 5 9 0x43c5e8698cb1764d94e46c8985d88d92310149c998ed11717a49c9190f4c49b0ed1ccc7))

set_option maxHeartbeats 8000000 in
private theorem closed1_142 : ClosedState 0 238 (0x200000000080000000041000000210004000040000000000000400000001, 0x204410c454110c5049442020400080000000000000000) :=
(br 103
(k 3 6 0x45c878a72627092b)
closed1_141)

set_option maxHeartbeats 8000000 in
private theorem closed1_143 : ClosedState 0 238 (0x200000000080000000041000000210004000040000000000000400000001, 0x204410c454110c5049440020400080000000000000000) :=
(br 97
(k 5 12 0x202bea364ccb990f59c6d852c87931404679732668988992312357cacab64ac26ccb)
closed1_142)

set_option maxHeartbeats 8000000 in
private theorem closed1_144 : ClosedState 0 238 (0x200000000080000000041000000210004000040000000000000400000001, 0x204410c450110c5049440020400080000000000000000) :=
(br 142
(k 3 6 0x44c41c678a7184998ed)
closed1_143)

set_option maxHeartbeats 8000000 in
private theorem closed1_145 : ClosedState 0 238 (0x200000000080000040001000000210004000040000000000000400000001, 0x4000214450c450110c5049440020400080000000000000000) :=
(br 178
(k 3 5 0x3842e29f9574c448d5b)
(k 5 12 0x22636c588a3196988ad8ed202b08e915b2e2ce96d11f10f2461c249c4d97b4c4c8973684be898b52625a5))

set_option maxHeartbeats 8000000 in
private theorem closed1_146 : ClosedState 0 238 (0x200000000080000040001000000210004000040000000000000400000001, 0x4000204450c450110c5049440020400080000000000000000) :=
(br 172
(k 4 8 0x639532025b51304591f2cacc9271a6b994f)
closed1_145)

set_option maxHeartbeats 8000000 in
private theorem closed1_147 : ClosedState 0 238 (0x200000000080000000001000400210004000040000000000000400000001, 0x4000244450c450110c5049440020400080000000000000000) :=
(br 169
(k 4 9 0x9389887d93146c6394b0c720e898639a2b2959)
(k 5 9 0x2263454727e3b49894f0930af59c7693156c41c41c9394f1a24d8a10b0a2647c97932564c7))

set_option maxHeartbeats 8000000 in
private theorem closed1_148 : ClosedState 0 238 (0x200000000080000000001000000210004000040000000000000400000001, 0x4000244450c450110c5049440020400080000000000000000) :=
(br 142
closed1_147
(k 5 13 0x1a42fa5648f92b20e3c895156d296115224e09b1869891f25641c748411e4314692c22a565))

set_option maxHeartbeats 8000000 in
private theorem closed1_149 : ClosedState 0 238 (0x200000000080000000001000000210004000040000000000000400000001, 0x4000204450c450110c5049440020400080000000000000000) :=
(br 174
closed1_146
closed1_148)

set_option maxHeartbeats 8000000 in
private theorem closed1_150 : ClosedState 0 238 (0x200000000080000000001000000210004000040000000000000400000001, 0x204450c450110c5049440020400080000000000000000) :=
(br 194
(k 5 12 0x56c918b11b65cca7887989246249c25b4b097d0c726647d59)
closed1_149)

set_option maxHeartbeats 8000000 in
private theorem closed1_151 : ClosedState 0 238 (0x200000000080000000001000000210004000040000000000000400000001, 0x204410c450110c5049440020400080000000000000000) :=
(br 162
closed1_144
closed1_150)

set_option maxHeartbeats 8000000 in
private theorem closed1_152 : ClosedState 0 238 (0x200000000080000000001000000210004000040000000000000400000001, 0x200410c450110c5049440020400080000000000000000) :=
(br 170
closed1_140
closed1_151)

set_option maxHeartbeats 8000000 in
private theorem closed1_153 : ClosedState 0 238 (0x200000010000000004001000000210004000040000000000000400000001, 0x80000200410c450110c5049440020410080000000000000000) :=
(br 94
(k 3 6 0x8390114247c8d945)
(k 5 10 0xb09653141a474880abe50c54897a26ac830c9d98ec09450c706290148c8991f30ce1))

set_option maxHeartbeats 8000000 in
private theorem closed1_154 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000400000001, 0x10080000200450c450310c5049440420410080000000000000000) :=
(br 99
(k 4 6 0x15925e0d23445095e46c46d3b)
(k 5 9 0x22e344538618d123c404c4a3611726c709c61c60cb21e578a71b641c384d159561))

set_option maxHeartbeats 8000000 in
private theorem closed1_155 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000400000001, 0x10080000200410c450310c5049440420410080000000000000000) :=
(br 162
(k 1 1 0x101)
closed1_154)

set_option maxHeartbeats 8000000 in
private theorem closed1_156 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000400000001, 0x10080000200410c450110c5049440420410080000000000000000) :=
(br 137
(k 3 4 0x20e45c978e7)
closed1_155)

set_option maxHeartbeats 8000000 in
private theorem closed1_157 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000400000001, 0x10080000200410c450110c5049440020410080000000000000000) :=
(br 94
(k 5 10 0x31a5fc51953070ab24048d82d0d2b285d080ab2918ed)
closed1_156)

set_option maxHeartbeats 8000000 in
private theorem closed1_158 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000400000001, 0x80000200410c450110c5049440020410080000000000000000) :=
(br 208
closed1_153
closed1_157)

set_option maxHeartbeats 8000000 in
private theorem closed1_159 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000400000001, 0x80000200410c450110c5049440020400080000000000000000) :=
(br 76
(k 4 7 0xd2080916d096525670945)
closed1_158)

set_option maxHeartbeats 8000000 in
private theorem closed1_160 : ClosedState 0 238 (0x200000000000000000041000000210004000040000000000000400000001, 0x80000204410c450110c5449440020400080000000000000000) :=
(br 88
(k 5 10 0x4799e29c918bd17611e2ac6d8cb26c89847849a023ccc30618ba1cd0f)
(k 5 10 0x11b38412618e258e95940791ec53a3615f25e3c885665a12b21165581ad4b1d20f21c89330d01))

set_option maxHeartbeats 8000000 in
private theorem closed1_161 : ClosedState 0 238 (0x200000000000000000041000000210004000040000000000000400000001, 0x80000204410c450110c5049440020400080000000000000000) :=
(br 118
(k 4 8 0x2be8091e29c979363c8a9)
closed1_160)

set_option maxHeartbeats 8000000 in
private theorem closed1_162 : ClosedState 0 238 (0x200000000000000040001000000210004000040000000000000400000001, 0x80004214450c450110c5049440020400080010000000000000) :=
(br 152
(k 5 9 0x48c33c6589798e25e538e12463c8ad8e323e4049392f276384a1)
(k 5 9 0x10f2c48392f1672b64bd232d63a4614b396144c23631d47266594db))

set_option maxHeartbeats 8000000 in
private theorem closed1_163 : ClosedState 0 238 (0x200000000000000040001000000210004000040000000000000400000001, 0x80004214450c450110c5049440020400080000000000000000) :=
(br 52
(k 5 8 0x511e45683cc7493633c4c9c20cb31c748ad28426ced)
closed1_162)

set_option maxHeartbeats 8000000 in
private theorem closed1_164 : ClosedState 0 238 (0x200000000000000040001000000210004000040000000000000400000001, 0x80000214450c450110c5049440020400080000000000000000) :=
(br 182
(k 3 5 0x918ed4c4a191f)
closed1_163)

set_option maxHeartbeats 8000000 in
private theorem closed1_165 : ClosedState 0 238 (0x200000000000000040001000000210004000040000000000000400000001, 0x80000204450c450110c5049440020400080000000000000000) :=
(br 172
(k 3 6 0x25e9891323e43c32cc7)
closed1_164)

set_option maxHeartbeats 8000000 in
private theorem closed1_166 : ClosedState 0 238 (0x200000000000000000001000000210404000040000000000000400000001, 0x84000344450c454110c5049440021400080000000000000000) :=
(br 182
(k 5 8 0x498b10b130c4a8588acaca6049b0cb165302988823c83a4288f22b469)
(k 4 9 0x38d1f22e6048389395926c8d8f228631469))

set_option maxHeartbeats 8000000 in
private theorem closed1_167 : ClosedState 0 238 (0x200000000000000000001000000210404000040000000000000400000001, 0x84000344450c450110c5049440021400080000000000000000) :=
(br 142
(k 0 0 0x0)
closed1_166)

set_option maxHeartbeats 8000000 in
private theorem closed1_168 : ClosedState 0 238 (0x200000000000000000001000000210404000040000000000000400000001, 0x84000244450c450110c5049440021400080000000000000000) :=
(br 176
(k 0 0 0x0)
closed1_167)

set_option maxHeartbeats 8000000 in
private theorem closed1_169 : ClosedState 0 238 (0x200000000000000000001000000210404000040000000000000400000001, 0x84000244450c450110c5049440020400080000000000000000) :=
(br 84
(k 0 0 0x0)
closed1_168)

set_option maxHeartbeats 8000000 in
private theorem closed1_170 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000400000001, 0x84000244450c450110c5449440020510080000000000000000) :=
(br 84
(k 3 5 0x6285119e38531)
(k 5 13 0x9b1d40513845d8bd093344619463cc1a23147b1e64d86298e3c83cc569c2348664b8aca63485))

set_option maxHeartbeats 8000000 in
private theorem closed1_171 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000400000001, 0x84000244450c450110c5449440020500080000000000000000) :=
(br 76
(k 3 4 0x29238cb5923)
closed1_170)

set_option maxHeartbeats 8000000 in
private theorem closed1_172 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000400000001, 0x84000244450c450110c5449440020400080000000000000000) :=
(br 80
(k 4 7 0x7b26c2a8af1860e318e564708996d475)
closed1_171)

set_option maxHeartbeats 8000000 in
private theorem closed1_173 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000400000001, 0x84000244450c450110c5049440020400080000000000000000) :=
(br 118
closed1_169
closed1_172)

set_option maxHeartbeats 8000000 in
private theorem closed1_174 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000400000001, 0x80000244450c450110c5049440020400080000000000000000) :=
(br 194
(k 0 0 0x0)
closed1_173)

set_option maxHeartbeats 8000000 in
private theorem closed1_175 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000400000001, 0x80000204450c450110c5049440020400080000000000000000) :=
(br 174
closed1_165
closed1_174)

set_option maxHeartbeats 8000000 in
private theorem closed1_176 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000400000001, 0x80000204410c450110c5049440020400080000000000000000) :=
(br 162
closed1_161
closed1_175)

set_option maxHeartbeats 8000000 in
private theorem closed1_177 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000400000001, 0x80000200410c450110c5049440020400080000000000000000) :=
(br 170
closed1_159
closed1_176)

set_option maxHeartbeats 8000000 in
private theorem closed1_178 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000000000001, 0x200410c658110c5049440020400080000000400000000) :=
(br 162
(k 5 10 0x3125642467091317a634458d35f47684cd7526234cc3)
(k 5 10 0xed4c42ee4c52354c2a643cc392636c4f8709071b630c4f95e34cc70c706298e998629da34d2f))

set_option maxHeartbeats 8000000 in
private theorem closed1_179 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000000000001, 0x200410c458110c5049440020400080000000400000000) :=
(br 149
(k 0 0 0x0)
closed1_178)

set_option maxHeartbeats 8000000 in
private theorem closed1_180 : ClosedState 0 238 (0x200000000000000004001000000210004000040000000000000000000001, 0x200410c450110c5049440020400080000000400000000) :=
(br 143
(k 1 1 0xe1)
closed1_179)

set_option maxHeartbeats 8000000 in
private theorem closed1_181 : ClosedState 0 238 (0x200000000000000000041000000210004000040000000000000000000001, 0x204410c654310c5049442020400080000000400000000) :=
(br 147
(k 3 5 0x1172c499a9e18e33d67)
(k 5 11 0x931621ec43ce713e36c2f5232a62ac9b023d0746c8792f24618e2ec91ab633ce1))

set_option maxHeartbeats 8000000 in
private theorem closed1_182 : ClosedState 0 238 (0x200000000000000000041000000210004000040000000000000000000001, 0x204410c454310c5049442020400080000000400000000) :=
(br 149
(k 3 7 0x3846597f19e5648d927)
closed1_181)

set_option maxHeartbeats 8000000 in
private theorem closed1_183 : ClosedState 0 238 (0x200000000000000000041000000210004000040000000000000000000001, 0x204410c450310c5049442020400080000000400000000) :=
(br 142
(k 1 1 0x91)
closed1_182)

set_option maxHeartbeats 8000000 in
private theorem closed1_184 : ClosedState 0 238 (0x200000000000000000041000000210004000040000000000000000000001, 0x204410c450110c5049442020400080000000400000000) :=
(br 137
(k 5 7 0xe722e2fc6586295928e678659b61525648b92f17a4ccab)
closed1_183)

set_option maxHeartbeats 8000000 in
private theorem closed1_185 : ClosedState 0 238 (0x200000000000000000041000000210004000040000000000000000000001, 0x204410c450110c5049440020400080000000400000000) :=
(br 97
(k 5 12 0x8d92723a18e33d611072963a45591726689848d071cead824c5e8ed23c7397e4ac2fc3f99620e4acf3)
closed1_184)

set_option maxHeartbeats 8000000 in
private theorem closed1_186 : ClosedState 0 238 (0x200000000000000000001000000210004008040000000000000000000001, 0xc000204450c450110c5049660020400880000000600000000) :=
(br 141
(k 5 10 0xe712f29e41c8f92633c8515a1f648ca59860a7abaa992f2962b4ab)
(k 5 7 0x3a45688393e15a978a995923a2f476aea20e24641d6d23a384af))

set_option maxHeartbeats 8000000 in
private theorem closed1_187 : ClosedState 0 238 (0x200000000000000000001000000210004008040000000000000000000001, 0xc000204450c450110c5049660020400880000000400000000) :=
(br 33
(k 2 2 0x2ac9b)
closed1_186)

set_option maxHeartbeats 8000000 in
private theorem closed1_188 : ClosedState 0 238 (0x200000000000000000001000000210004008040000000000000000000001, 0xc000204450c450110c5049660020400080000000400000000) :=
(br 71
(k 5 10 0x2bc488c313e5d56d1522d623e48c7db3213651cb68fb15a53c6789146d5d)
closed1_187)

set_option maxHeartbeats 8000000 in
private theorem closed1_189 : ClosedState 0 238 (0x200000000000000000001000000210004008040000000000000000000001, 0xc000204450c450110c5049640020400080000000400000000) :=
(br 101
(k 1 1 0xab)
closed1_188)

set_option maxHeartbeats 8000000 in
private theorem closed1_190 : ClosedState 0 238 (0x200000000000000000001000000210004008040000000000000000000001, 0x4000204450c450110c5049640020400080000000400000000) :=
(br 195
(k 5 9 0xfb11d2a42ac4989f31441ce1070a3643c9186790715a8e88d90f246b28c315d2ad53)
closed1_189)

set_option maxHeartbeats 8000000 in
private theorem closed1_191 : ClosedState 0 238 (0x200000000000000000001000000210004008040000000000000000000001, 0x4000204450c450110c5049440020400080000000400000000) :=
(br 105
(k 5 11 0x23649cb392321e29e6792f20e20253cb3aa60cf44c6d8499d24bc65a8e23a48d5b)
closed1_190)

set_option maxHeartbeats 8000000 in
private theorem closed1_192 : ClosedState 0 238 (0x200000000000000002001000000210004000040000000000000000000001, 0x4000204450c450110c5049448022400080000000400000000) :=
(br 137
(k 4 8 0x7d93133c18a5d48f13133c6d9ce2fc3851d)
(k 5 9 0x39d734c459476a0e24e474acace12f474ae9593ec57448c73aca5655b08eaea39d4f05951d41d0f))

set_option maxHeartbeats 8000000 in
private theorem closed1_193 : ClosedState 0 238 (0x200000000000000000001000200210004000040000000000000000000001, 0x4000206c50c450110c5049448022400080000000400000000) :=
(br 173
(k 4 6 0x1c244d4726252c17e8e95d2464c565)
(k 5 10 0x1da4bcb09135748e88ba9647c19644d611f647c57c7691d33c3f8e711d1da4047d91f59d47))

set_option maxHeartbeats 8000000 in
private theorem closed1_194 : ClosedState 0 238 (0x200000000000000000001000200210004000040000000000000000000001, 0x4000206450c450110c5049448022400080000000400000000) :=
(br 167
(k 4 5 0x1da47ca38474ed23e51d75)
closed1_193)

set_option maxHeartbeats 8000000 in
private theorem closed1_195 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000000000001, 0x4000206450c450110c5049448022400080000000400000000) :=
(br 141
closed1_194
(k 4 8 0x16b12319626d472b64c4768af))

set_option maxHeartbeats 8000000 in
private theorem closed1_196 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000000000001, 0x4000204450c450110c5049448022400080000000400000000) :=
(br 169
closed1_192
closed1_195)

set_option maxHeartbeats 8000000 in
private theorem closed1_197 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000000000001, 0x4000204450c450110c5049448020400080000000400000000) :=
(br 85
(k 4 9 0x22e48c45c4c4a791746c9192f266ae91f)
closed1_196)

set_option maxHeartbeats 8000000 in
private theorem closed1_198 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000000000001, 0x4000204450c450110c5049440020400080000000400000000) :=
(br 99
closed1_191
closed1_197)

set_option maxHeartbeats 8000000 in
private theorem closed1_199 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000000000001, 0x204450c450110c5049440020400080000000400000000) :=
(br 194
(k 5 10 0x59c8fa3655cac9530d32daad8ac9c5312a785cce107b13e2c48397349c919335f436c5e880afa5b561)
closed1_198)

set_option maxHeartbeats 8000000 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000001000000210004000040000000000000000000001, 0x2000008410010c5049040020000080000000000000000) :=
(br 160
closed1_24
(br 146
closed1_33
(br 82
closed1_52
(br 154
closed1_71
(br 106
closed1_87
(br 136
closed1_96
(br 166
(br 170
closed1_100
(br 84
closed1_104
(br 162
closed1_109
(br 99
closed1_113
(br 79
closed1_114
(br 135
(k 5 8 0x14f4ccb296722611d33d5b0ed2d644c708c51266048f)
(br 116
(k 5 9 0xc31a641c498771b65797d0499652668b95b2262ed53)
(br 190
closed1_117
closed1_136))))))))
(br 34
(br 199
closed1_152
closed1_177)
(br 170
closed1_180
(br 162
closed1_185
closed1_199))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000004000001000210014000040004000000000000000001, 0x10c5049040004000000000000000000000) :=
(br 94
(k 3 6 0x8f8f721624c71945)
(k 5 12 0x20421e27cc523e3cc859862f23a4d307389f3147990b29e3dc184d309f1dc5e4e30612a48f))

set_option maxHeartbeats 8000000 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x40404004010c5049040404000040010000000000000) :=
(br 64
(k 4 9 0x3cc698e32ea464da80d12f2366285d)
(k 5 15 0x309861749c8c51e64995911b1c64c5470826440842e851604186498c50542c8a9))

set_option maxHeartbeats 8000000 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x40404004010c5049040404000040000000000000000) :=
(br 52
(k 3 4 0x618e91331e62047b)
closed2_1)

set_option maxHeartbeats 8000000 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x40404004010c5049040404000000000000000000000) :=
(br 66
(k 2 2 0x8789f)
closed2_2)

set_option maxHeartbeats 8000000 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x40404004010c5049040004000000000000000000000) :=
(br 94
(k 3 5 0x1190a21ec61861)
closed2_3)

set_option maxHeartbeats 8000000 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x40004004010c5049040004000000000000000000000) :=
(br 162
(k 5 11 0x369ee29c2c8810810f210e43c7b11e4e88d99e30c5e88d8f32324e4679072c430258879102564c5)
closed2_4)

set_option maxHeartbeats 8000000 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x40000004010c5049040004000000000000000000000) :=
(br 154
(k 5 12 0x1451022acf727238c3a4c513913e564799862f26784090f13ea683489891b1063cc212324e8b1)
closed2_5)

set_option maxHeartbeats 8000000 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x40000000010c5049040004000000000000000000000) :=
(br 142
(k 5 11 0x4ac0ba408b112f46c348bd1e63d8a294d2143dc2c8834c460433c6288529a308811522f4a3)
closed2_6)

set_option maxHeartbeats 8000000 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x10c5049040004000000000000000000000) :=
(br 170
closed2_0
closed2_7)

set_option maxHeartbeats 8000000 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000000000000000001000210014000040004000000000000000001, 0x10c5049040000000000000000000000000) :=
(br 86
(k 5 11 0xa98cf02a498228510cf23e2cc7b8f31c66743fa6a40923)
closed2_8)

set_option maxHeartbeats 8000000 in
private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000050001000210014000040000000000000000000001, 0x10000010c5049040401404000000000000000000) :=
(br 78
(k 5 12 0x24d4d26a23c5c8308691e656c6794d41c9b92b024c8723c718b335418851)
(k 4 8 0xe920e3549b89f19e09b20e1a51926e8d88b))

set_option maxHeartbeats 8000000 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000004010001000210014000040000000400000000000001, 0x4410000010c5049040401404000000000000000000) :=
(br 218
(k 5 14 0xd5056a863cc959d125e266604adaf25c54724608f8820e4619aa31d590d541cd485d)
(k 4 7 0x13711642c42d630aa34c2145d))

set_option maxHeartbeats 8000000 in
private theorem closed2_12 : ClosedState 0 238 (0x200000000000000004010001000210014000040000000000000000000001, 0x4410000010c5049040401404000000000000000000) :=
(br 58
closed2_11
(k 4 8 0xf66a8c713e23e4cc9b95e42c1888b))

set_option maxHeartbeats 8000000 in
private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000010001000210014000040040000000000000000001, 0x1000044410000010c5049040401404000000010000000000) :=
(br 86
(k 4 6 0x1b6232a390b26a172968e9)
(k 5 14 0xc209f2be7b90b1b64cc5f5471954bce91aa15b26651c8f9d24ac6aa5a1d49a831))

set_option maxHeartbeats 8000000 in
private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000010001000210014000040040000000000000000001, 0x1000044410000010c5049040401404000000000000000000) :=
(br 40
(k 2 3 0x5d496935)
closed2_13)

set_option maxHeartbeats 8000000 in
private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x1000044410000010c5049040401404000000000000000000) :=
(br 78
closed2_14
(k 5 10 0x181352a38899195649180c751d1f2ba5c8ae9751e6c296d2469685d))

set_option maxHeartbeats 8000000 in
private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x44410000010c5049040401404000000000000000000) :=
(br 188
(k 4 7 0x16628cd50d517633cad19d0ba3542b46d352a38e9)
closed2_15)

set_option maxHeartbeats 8000000 in
private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x4410000010c5049040401404000000000000000000) :=
(br 170
closed2_12
closed2_16)

set_option maxHeartbeats 8000000 in
private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x410000010c5049040401404000000000000000000) :=
(br 166
(k 5 11 0x7990729e0f4b192b2da17658c95b520f324d1903a45301a0847992634851)
closed2_17)

set_option maxHeartbeats 8000000 in
private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x10000010c5049040401404000000000000000000) :=
(br 162
closed2_10
closed2_18)

set_option maxHeartbeats 8000000 in
private theorem closed2_20 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x10000010c5049040401004000000000000000000) :=
(br 82
(k 4 8 0x2ecc706a3a46a8411a609d2566a82eaea36c61)
closed2_19)

set_option maxHeartbeats 8000000 in
private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x10000010c5049040400004000000000000000000) :=
(br 84
(k 5 10 0xd520c6d1463cc2e8690930d25683548518e34c30aaa1e64dd45)
closed2_20)

set_option maxHeartbeats 8000000 in
private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x10c5049040400004000000000000000000) :=
(br 156
(k 4 8 0x12314ac095d30a564a3975)
closed2_21)

set_option maxHeartbeats 8000000 in
private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000010001000210014000040000000000000000000001, 0x10c5049040000004000000000000000000) :=
(br 94
(k 0 0 0x0)
closed2_22)

set_option maxHeartbeats 8000000 in
private theorem closed2_24 : ClosedState 0 238 (0x200000000000000004000001000210014004040000000000000000000001, 0x4510000010c5049040000004000000000000000000) :=
(br 161
(k 5 10 0x31c931c63dc738970c227c18e1ac852041762e8551161e48f)
(k 5 15 0x1992624998e5d49b8e30ea184ab8b925e27c22e538c70aa27c811071d227c42ca38e32eacd9852b224c8f))

set_option maxHeartbeats 8000000 in
private theorem closed2_25 : ClosedState 0 238 (0x200000000000000004000001000210014004040000000000000000000001, 0x510000010c5049040000004000000000000000000) :=
(br 166
(k 4 7 0x31c6d9263dc2ec599021843a4c3)
closed2_24)

set_option maxHeartbeats 8000000 in
private theorem closed2_26 : ClosedState 0 238 (0x200000000000000004000001000210014004040000000000000000000001, 0x500000010c5049040000004000000000000000000) :=
(br 156
(k 4 9 0x8390f18e4991f0ea29a564978e36d43089f)
closed2_25)

set_option maxHeartbeats 8000000 in
private theorem closed2_27 : ClosedState 0 238 (0x200000010000000004001001000210014000040000000000000000000001, 0x500004010c5049044000004000000000000000000) :=
(br 48
(k 5 11 0x12305e8a531c618d51769993705ea0e4bc6a9c62628f85291f14e2f43a46a8c32bc85)
(k 5 8 0x10718e47c28d310c71645e88f9aa1c64dc638bd26235469))

set_option maxHeartbeats 8000000 in
private theorem closed2_28 : ClosedState 0 238 (0x200000000000000004001001000210014000040000000000000000000001, 0x500004010c5049044000004000000000000000000) :=
(br 208
closed2_27
(k 3 6 0x38c638d556430869))

set_option maxHeartbeats 8000000 in
private theorem closed2_29 : ClosedState 0 238 (0x200000000000000004000001000210014000040000040000000000000001, 0x1000000510004010c504b046000004000000000000000000) :=
(br 58
(k 5 10 0x1591726a9071e639cd48bd2621aa0e3354b91f63cc739a917a4c5a1)
(k 5 7 0xba8e90a50ec858578a50bb23c519aa3cc41ca19371e6354bd))

set_option maxHeartbeats 8000000 in
private theorem closed2_30 : ClosedState 0 238 (0x200000000000000004000001000210014000040000040000000000000001, 0x510004010c504b046000004000000000000000000) :=
(br 188
(k 4 10 0x4f80ae5da5e42c919371e66a8564c71f65788b)
closed2_29)

set_option maxHeartbeats 8000000 in
private theorem closed2_31 : ClosedState 0 238 (0x200000000000000004000001000210014000040000040000000000000001, 0x510004010c5049046000004000000000000000000) :=
(br 109
(k 3 4 0x14631cbc94d)
closed2_30)

set_option maxHeartbeats 8000000 in
private theorem closed2_32 : ClosedState 0 238 (0x200000000000000004000001000210014000040000040000000000000001, 0x510004010c5049044000004000000000000000000) :=
(br 97
(k 4 7 0x8388f0d51d4bc9371722965e48b)
closed2_31)

set_option maxHeartbeats 8000000 in
private theorem closed2_33 : ClosedState 0 238 (0x200000000000100004000001000210014000040000000000000000000001, 0x510004010c5149044000004040000000000000000) :=
(br 151
(k 4 8 0xd5184858d22bc2a8858db176b18d3)
(k 5 11 0x5743488b1661c69b92315e2941aa50c751ee5697501a98e3cc6d8bb0c0aea6181a4d52a533))

set_option maxHeartbeats 8000000 in
private theorem closed2_34 : ClosedState 0 238 (0x200000000000100004000001000210014000040000000000000000000001, 0x510004010c5049044000004040000000000000000) :=
(br 116
(k 0 0 0x0)
closed2_33)

set_option maxHeartbeats 8000000 in
private theorem closed2_35 : ClosedState 0 238 (0x200000000000000004000001000210014000040000000400000000000001, 0x1000000510004010c5049044000004040000000000000000) :=
(br 218
(k 5 12 0x3cc9b8e32e228c24cba84fae622c858879466a8ad08f91721e2bc898aca566a9724c4d4907)
(k 5 11 0x29c639376748115329628c9b88b35456847d2f12648c9982bca32b42a9724c45e9a9))

set_option maxHeartbeats 8000000 in
private theorem closed2_36 : ClosedState 0 238 (0x200000000000000004000001000210014000040000000000000000000001, 0x1000000510004010c5049044000004040400000000000000) :=
(br 106
(k 5 10 0x8f16642ca90859ee43cb90b22d65d4af0590f2528598a92f41132ecf714a2bca3)
(k 5 14 0x20c5d8bd10f53c9310e639371e4e90bd26e26e2e9e6137126749310bb30c1685905d2048f02e8f2518a5))

set_option maxHeartbeats 8000000 in
private theorem closed2_37 : ClosedState 0 238 (0x200000000000000004000001000210014000040000000000000000000001, 0x1000000510004010c5049044000004040000000000000000) :=
(br 58
closed2_35
closed2_36)

set_option maxHeartbeats 8000000 in
private theorem closed2_38 : ClosedState 0 238 (0x200000000000000004000001000210014000040000000000000000000001, 0x510004010c5049044000004040000000000000000) :=
(br 188
closed2_34
closed2_37)

set_option maxHeartbeats 8000000 in
private theorem closed2_39 : ClosedState 0 238 (0x200000000000000004000001000210014000040000000000000000000001, 0x510004010c5049044000004000000000000000000) :=
(br 66
closed2_32
closed2_38)

set_option maxHeartbeats 8000000 in
private theorem closed2_40 : ClosedState 0 238 (0x200000000000000004000001000210014000040000000000000000000001, 0x500004010c5049044000004000000000000000000) :=
(br 156
closed2_28
closed2_39)

set_option maxHeartbeats 8000000 in
private theorem closed2_41 : ClosedState 0 238 (0x200000000000000004000001000210014000040000000000000000000001, 0x500000010c5049044000004000000000000000000) :=
(br 142
(k 5 9 0x1071e65e4610c31e62e85e90a10f1865d95a26a6394d)
closed2_40)

set_option maxHeartbeats 8000000 in
private theorem closed2_42 : ClosedState 0 238 (0x200000000000000000040001000210014000040400000000000000000001, 0x40904400010c5049040410004000000000000000000) :=
(br 173
(k 5 10 0xf734c6391b20e43c4dcac91723641d632561432564dcd316679939)
(k 5 9 0x2f26984e8d52ec3069788329eb18c704093a2142693e4ac1d29889789f11e43d431e64ad0b))

set_option maxHeartbeats 8000000 in
private theorem closed2_43 : ClosedState 0 238 (0x200000000000000000040001000210014000040400000000000000000001, 0x40104400010c5049040410004000000000000000000) :=
(br 163
(k 4 9 0x6a8c7232184858bb5e44e931)
closed2_42)

set_option maxHeartbeats 8000000 in
private theorem closed2_44 : ClosedState 0 238 (0x200000000000000000040001000210014000040400000000000000000001, 0x40104400010c5049040400004000000000000000000) :=
(br 88
(k 2 3 0x2324c4d3)
closed2_43)

set_option maxHeartbeats 8000000 in
private theorem closed2_45 : ClosedState 0 238 (0x200000000000000000040001000210014000040400000000000000000001, 0x40104400010c5049040000004000000000000000000) :=
(br 94
(k 0 0 0x0)
closed2_44)

set_option maxHeartbeats 8000000 in
private theorem closed2_46 : ClosedState 0 238 (0x200000000000000000000001000210014000040400000000000000000001, 0x40d14400010c5049040010004000400000000000000) :=
(br 173
(k 4 7 0x518e94c46a93b26e18e2ed33)
(k 5 11 0xac9530798e95e52f50c2146d84293e9b85d8e94c44dca7a76035274308f31aa858638bb17a9990f))

set_option maxHeartbeats 8000000 in
private theorem closed2_47 : ClosedState 0 238 (0x200000000000000000000001000210014000040400000000000000000001, 0x40514400010c5049040010004000400000000000000) :=
(br 163
(k 5 8 0x27628c8391b44c35451a6e2f22741848f1aaa1841c699195e481)
closed2_46)

set_option maxHeartbeats 8000000 in
private theorem closed2_48 : ClosedState 0 238 (0x200000000000000000000001000210014000040400000000000000000001, 0x40514400010c5049040010004000000000000000000) :=
(br 58
(k 4 8 0xbb28e4ccac90b31c8c8bd)
closed2_47)

set_option maxHeartbeats 8000000 in
private theorem closed2_49 : ClosedState 0 238 (0x200000000000000000000001000210014000040400000000000000000001, 0x40514400010c5049040000004000000000000000000) :=
(br 88
(k 0 0 0x0)
closed2_48)

set_option maxHeartbeats 8000000 in
private theorem closed2_50 : ClosedState 0 238 (0x200000000000000000000001000210014000040400000000000000000001, 0x40504400010c5049040000004000000000000000000) :=
(br 156
(k 3 7 0x21e51cbb09a2c4998e9)
closed2_49)

set_option maxHeartbeats 8000000 in
private theorem closed2_51 : ClosedState 0 238 (0x200000000000000000000001000210014000040400000000000000000001, 0x40104400010c5049040000004000000000000000000) :=
(br 162
closed2_45
closed2_50)

set_option maxHeartbeats 8000000 in
private theorem closed2_52 : ClosedState 0 238 (0x200000000000000000000001000210014000040400000000000000000001, 0x40104000010c5049040000004000000000000000000) :=
(br 150
(k 4 7 0x1a609a164408ea35410231c6a86a4e8b1)
closed2_51)

set_option maxHeartbeats 8000000 in
private theorem closed2_53 : ClosedState 0 238 (0x200000000000000000000001000210014000040400000000000000000001, 0x40100000010c5049040000004000000000000000000) :=
(br 154
(k 4 7 0xc71aa2c49c8b90b309a4e8e9)
closed2_52)

set_option maxHeartbeats 8000000 in
private theorem closed2_54 : ClosedState 0 238 (0x200000000000000000040001000210014000040000040000000000000001, 0x40000000000044100400010c5049044000404200000000000000000) :=
(br 188
(k 5 11 0xd51b65d8558db1e61ec8323a09a4f8cf0e326e41c978d509a19e478a390720c7988e8c326d1b)
(k 4 8 0x5d9ee51c3dd311c643c20c9790f1e6858bd))

set_option maxHeartbeats 8000000 in
private theorem closed2_55 : ClosedState 0 238 (0x200000000000000000040001000210014000040000040000000000000001, 0x40000000000044100400010c5049040000404200000000000000000) :=
(br 98
(k 5 15 0x1568d9391d233c618792e223c1748e92627c474ca902574ba959)
closed2_54)

set_option maxHeartbeats 8000000 in
private theorem closed2_56 : ClosedState 0 238 (0x200000000000000000040001000210014000040000040000000000000001, 0x44100400010c5049040000404200000000000000000) :=
(br 218
(k 5 12 0x6285d0b2114679ee0c51869195956c8588102ec718c229c628cf2b22a4408baa38bd)
closed2_55)

set_option maxHeartbeats 8000000 in
private theorem closed2_57 : ClosedState 0 238 (0x200000000000000000040001000210014000040000040000000000000001, 0x44100400010c5049040000404000000000000000000) :=
(br 69
(k 4 9 0x289190ba0c44744ac9c97541cae9712b23a4c5)
closed2_56)

set_option maxHeartbeats 8000000 in
private theorem closed2_58 : ClosedState 0 238 (0x200000000000000000040001000210014000040000040000000000000001, 0x44100000010c5049040000404000000000000000000) :=
(br 150
(k 3 3 0x1aa1c6858bd)
closed2_57)

set_option maxHeartbeats 8000000 in
private theorem closed2_59 : ClosedState 0 238 (0x200000000000000000000041000210014000040000040000000000000001, 0x44500000010c5049040000404000000000000000000) :=
(br 58
(k 5 11 0xa1aea0d546498ab26b4ae869352614246989470999e659c9d92b26e4bc7d931565b5)
(k 3 7 0x4c4ba9b52e2464c28d5))

set_option maxHeartbeats 8000000 in
private theorem closed2_60 : ClosedState 0 238 (0x200000000000000040000001000210014000040000240000000000000001, 0x44500400010c5049040000404000010010000000000) :=
(br 156
(k 2 2 0x35475)
(k 5 11 0x15a478cf1d29882625c49d95f1d4bc9ee10f4c50b50c0b933c5e8c31c63a8c556c3549193b20e2f547))

set_option maxHeartbeats 8000000 in
private theorem closed2_61 : ClosedState 0 238 (0x200000000000000040000001000210014000040000240000000000000001, 0x44500400010c5049040000404000010000000000000) :=
(br 40
(k 2 3 0x2ec678a7)
closed2_60)

set_option maxHeartbeats 8000000 in
private theorem closed2_62 : ClosedState 0 238 (0x200000000000000040000001000210014000040000240000000000000001, 0x44500400010c5049040000404000000000000000000) :=
(br 52
(k 3 5 0x13b2723ec9891b)
closed2_61)

set_option maxHeartbeats 8000000 in
private theorem closed2_63 : ClosedState 0 238 (0x200000000000000040000001000210014000040000050000000000000001, 0x44500400010c5049040000404200000000000000000) :=
(br 106
(k 3 7 0x1375e43a91e41c8d879)
(k 5 12 0x28c8f20e07523c9f10729cb18ad1e611918a41c752fa3c8bc850cd6989352464988eaba8c532a3cd1b))

set_option maxHeartbeats 8000000 in
private theorem closed2_64 : ClosedState 0 238 (0x200000000000000040000001000210014000040000040000000000000001, 0x44500400010c5049440400404211010010000000000) :=
(br 141
(k 5 9 0x30c678ab35a654748ca9260fe23c988cf5f41ee1d99509b2fe3cca38ea644b9)
(k 5 9 0x1071d221c3915a19e3a8f318a36a48cbe83a92f19ea396320e3cc61))

set_option maxHeartbeats 8000000 in
private theorem closed2_65 : ClosedState 0 238 (0x200000000000000040000001000210014000040000040000000000000001, 0x44500400010c5049440400404210010010000000000) :=
(br 60
(k 4 10 0x5393110e6748c8629861260e49f1d4d697d)
closed2_64)

set_option maxHeartbeats 8000000 in
private theorem closed2_66 : ClosedState 0 238 (0x200000000000000040000001000210014000040000040000000000000001, 0x44500400010c5049440400404210010000000000000) :=
(br 40
(k 0 0 0x0)
closed2_65)

set_option maxHeartbeats 8000000 in
private theorem closed2_67 : ClosedState 0 238 (0x200000000000000040000001000210014000040000040000000000000001, 0x44500400010c5049440400404210000000000000000) :=
(br 52
(k 5 8 0x10713e1d4c719e2b412642cc718633c56a360ea5f479)
closed2_66)

set_option maxHeartbeats 8000000 in
private theorem closed2_68 : ClosedState 0 238 (0x200000000000000040000001000210014000040000040000000000000001, 0x44500400010c5049440000404210000000000000000) :=
(br 94
(k 4 6 0x57ca7b524e433a3c91b0d23a88f)
closed2_67)

set_option maxHeartbeats 8000000 in
private theorem closed2_69 : ClosedState 0 238 (0x200000000000000040000001000210014000040000040000000000000001, 0x44500400010c5049040000404210000000000000000) :=
(br 106
(k 5 12 0x4187710e3cd7916317650c748f32e46382c8d20bb18631c4d8be4bc67a360c43c991)
closed2_68)

set_option maxHeartbeats 8000000 in
private theorem closed2_70 : ClosedState 0 238 (0x200000000000000040000001000210014000040000040000000000000001, 0x44500400010c5049040000404200000000000000000) :=
(br 64
closed2_63
closed2_69)

set_option maxHeartbeats 8000000 in
private theorem closed2_71 : ClosedState 0 238 (0x200000000000000040000001000210014000040000040000000000000001, 0x44500400010c5049040000404000000000000000000) :=
(br 69
closed2_62
closed2_70)

set_option maxHeartbeats 8000000 in
private theorem closed2_72 : ClosedState 0 238 (0x200000000000000000000001000210014000040000040000000000000001, 0x44500400010c5049040000404000000000000000000) :=
(br 174
closed2_71
(k 5 12 0x14729e5f5310ba97d0ca094d28ad18a98ae22045c991))

set_option maxHeartbeats 8000000 in
private theorem closed2_73 : ClosedState 0 238 (0x200000000000000000000001000210014000040000040000000000000001, 0x44500000010c5049040000404000000000000000000) :=
(br 150
closed2_59
closed2_72)

set_option maxHeartbeats 8000000 in
private theorem closed2_74 : ClosedState 0 238 (0x200000000000000020040001000210014000040000000000000000000001, 0x40000000000040900000010c7049044010404040000000000000000) :=
(br 78
(k 5 11 0x17643cb685387a2cc4786aaf2176988b909d97627c858933a43552b)
(k 5 10 0xba8988ba4e48e8b191d23619e41c3991d23610c459632a579))

set_option maxHeartbeats 8000000 in
private theorem closed2_75 : ClosedState 0 238 (0x200000000000000020040001000210014000040000000000000000000001, 0x40000000000040900000010c5049044010404040000000000000000) :=
(br 121
(k 4 13 0x7b9170f22e5190c242c9b8b317a30c95907)
closed2_74)

set_option maxHeartbeats 8000000 in
private theorem closed2_76 : ClosedState 0 238 (0x200000000000000000040001000210014000040040000000000000000001, 0x40000000000240900000030c5049044010404040000000000000000) :=
(br 113
(k 3 6 0xba9791aa464958b9)
(k 5 12 0x919d235449cbe91926a48d793065c4355371232ea58c9aa6223227c79a9a0533a52b))

set_option maxHeartbeats 8000000 in
private theorem closed2_77 : ClosedState 0 238 (0x200000000000000000040001000210014000040040000000000000000001, 0x40000000000240900000010c5049044010404040000000000000000) :=
(br 133
(k 5 10 0xe313e43c4b4988e913e4bc71a86262a78f30879aa3cd2b)
closed2_76)

set_option maxHeartbeats 8000000 in
private theorem closed2_78 : ClosedState 0 238 (0x200000000000000000040001000210014000040000000000000000000001, 0x40000000000240900000010c5049044010404040000000000000000) :=
(br 78
closed2_77
(k 5 9 0x5d92f20e3cc8791d2720ba3548e841cd52321c81c8f342c0ba354e3116604a909a3a579))

set_option maxHeartbeats 8000000 in
private theorem closed2_79 : ClosedState 0 238 (0x200000000000000000040001000210014000040000000000000000000001, 0x40000000000040900000010c5049044010404040000000000000000) :=
(br 173
closed2_75
closed2_78)

set_option maxHeartbeats 8000000 in
private theorem closed2_80 : ClosedState 0 238 (0x200000000000000000040001000210014000040000000000000000000001, 0x40000000000040100000010c5049044010404040000000000000000) :=
(br 163
(k 5 10 0x35446d4f1c63ccb394d12f2464e5070a71864e471a6e0353a52b0a79264bcd09791024e531)
closed2_79)

set_option maxHeartbeats 8000000 in
private theorem closed2_81 : ClosedState 0 238 (0x200000000000000000040001000210014000040000000000000000000001, 0x40100000010c5049044010404040000000000000000) :=
(br 218
(k 5 14 0x348a395b2160b49d2b25d4d08591022f41023cd794743a44b5b3232204aca9a25e16539)
closed2_80)

set_option maxHeartbeats 8000000 in
private theorem closed2_82 : ClosedState 0 238 (0x200000000000000000040001000210014000040000000000000000000001, 0x40100000010c5049040010404040000000000000000) :=
(br 98
(k 5 9 0x55a9a4d426c0849593110b5c4931e44091d0ec93124d39)
closed2_81)

set_option maxHeartbeats 8000000 in
private theorem closed2_83 : ClosedState 0 238 (0x200000000000000000040001000210014000040000000000000000000001, 0x40100000010c5049040000404040000000000000000) :=
(br 88
(k 5 12 0x5d11b030c6791e29d892ce108c504d88f5349d46419e27cba8c510643c8f4c423d39)
closed2_82)

set_option maxHeartbeats 8000000 in
private theorem closed2_84 : ClosedState 0 238 (0x200000000000000000000001400210014000040000000000000000000001, 0x44500000010c5049040004404040000000000000000) :=
(br 81
(k 5 10 0x3687910218633c62a622e82ae51d9d17a3c8a91622ad390b88ba4ad2d)
(k 5 12 0x718b11ce2bc9a9262ac4b87b9362b62f264575071ada9c8b941c998f3))

set_option maxHeartbeats 8000000 in
private theorem closed2_85 : ClosedState 0 238 (0x200000000000000000000001400210014000040000000000000000000001, 0x40500000010c5049040004404040000000000000000) :=
(br 166
(k 4 8 0x2d56cda93328e204348f3)
closed2_84)

set_option maxHeartbeats 8000000 in
private theorem closed2_86 : ClosedState 0 238 (0x200000000000000000000001400210014000040000000000000000000001, 0x40500000010c5049040000404040000000000000000) :=
(br 86
(k 4 6 0x61ada5c419e9a9715e4da939)
closed2_85)

set_option maxHeartbeats 8000000 in
private theorem closed2_87 : ClosedState 0 238 (0x200000000000000000001001000210014000040000000000000000000001, 0x40500004010c5049040015404040000000000000000) :=
(br 58
(k 4 7 0x1372b628eda93315b2b24cd311aa3521a535)
(k 5 9 0x13335a4d4168a317a3555d06513619e136a991b1464d4ae93124cc5))

set_option maxHeartbeats 8000000 in
private theorem closed2_88 : ClosedState 0 238 (0x200000000000000000001001000210014000040000000000000000000001, 0x40500004010c5049040014404040000000000000000) :=
(br 84
(k 2 2 0xce985)
closed2_87)

set_option maxHeartbeats 8000000 in
private theorem closed2_89 : ClosedState 0 238 (0x200000000000000000001001000210014000040000000000000000000001, 0x40500004010c5049040004404040000000000000000) :=
(br 88
(k 4 5 0x25e28c5e89991f28e2f54d)
closed2_88)

set_option maxHeartbeats 8000000 in
private theorem closed2_90 : ClosedState 0 238 (0x200000000000000000001001000210014000040000000000000000000001, 0x40500004010c5049040000404040000000000000000) :=
(br 86
(k 2 2 0x6a935)
closed2_89)

set_option maxHeartbeats 8000000 in
private theorem closed2_91 : ClosedState 0 238 (0x200000000000000000400001000210014000040000801000000000000001, 0x40510004010c5049440405404050010100000000000) :=
(br 163
(k 5 15 0x10e63c3b9272ea638e718a748a31862c4838f3067a760a51b)
(k 5 11 0x8797d24e748cf20ead8748cf25e31d0b0969265651f12f23e8d8f3))

set_option maxHeartbeats 8000000 in
private theorem closed2_92 : ClosedState 0 238 (0x200000000000000000400001000210014000040000001000000000000001, 0x40510804018c7049440405404850010100000000000) :=
(br 81
(k 4 7 0x54c738c30af8af3dc73a361ce39841)
(k 5 11 0x5788711626c13323e6392615e69c4390b16611469839c9321654c438999b63d93a30ce9))

set_option maxHeartbeats 8000000 in
private theorem closed2_93 : ClosedState 0 238 (0x200000000000000000400001000210014000040000001000000000000001, 0x40510004018c7049440405404850010100000000000) :=
(br 151
(k 3 4 0x1f647c9589f)
closed2_92)

set_option maxHeartbeats 8000000 in
private theorem closed2_94 : ClosedState 0 238 (0x200000000000000000400001000210014000040000001000000000000001, 0x40510004010c7049440405404850010100000000000) :=
(br 131
(k 4 8 0x3a49d136314958ad9464cc3a547)
closed2_93)

set_option maxHeartbeats 8000000 in
private theorem closed2_95 : ClosedState 0 238 (0x200000000000000000400001000210014000040000001000000000000001, 0x40510004010c5049440405404850010100000000000) :=
(br 121
(k 3 4 0x1190bb1862cc9d)
closed2_94)

set_option maxHeartbeats 8000000 in
private theorem closed2_96 : ClosedState 0 238 (0x200000000000000000400001000210014000040000001000000000000001, 0x40510004010c5049440405404050010100000000000) :=
(br 71
closed2_91
closed2_95)

set_option maxHeartbeats 8000000 in
private theorem closed2_97 : ClosedState 0 238 (0x200000000000000000400001000210014000040000001000000000000001, 0x40510004010c5049040405404050010100000000000) :=
(br 106
(k 4 7 0x4f86107b1145989624c0a421)
closed2_96)

set_option maxHeartbeats 8000000 in
private theorem closed2_98 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000001000000000001, 0x1000000040510004010c7049040405404051010100000000000) :=
(br 163
(k 5 8 0xa323610625a438b123c20c3b8b11464d8c30930526a8c5)
(k 5 9 0x13336c6a842c8f933084930e309b2b6da97526a9882ea1a8e924c9aa3218a1481d26a8a324d2b))

set_option maxHeartbeats 8000000 in
private theorem closed2_99 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000001000000000001, 0x1000000040510004010c5049040405404051010100000000000) :=
(br 121
(k 3 4 0x13636c148b3)
closed2_98)

set_option maxHeartbeats 8000000 in
private theorem closed2_100 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000000000000000001, 0x1000000040510004010c5049040405404051010100000000000) :=
(br 48
closed2_99
(k 2 3 0x26c6d931))

set_option maxHeartbeats 8000000 in
private theorem closed2_101 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000000000000000001, 0x40510004010c5049040405404051010100000000000) :=
(br 200
(k 0 0 0x0)
closed2_100)

set_option maxHeartbeats 8000000 in
private theorem closed2_102 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000000000000000001, 0x40510004010c5049040405404050010100000000000) :=
(br 60
closed2_97
closed2_101)

set_option maxHeartbeats 8000000 in
private theorem closed2_103 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000000000000000001, 0x40510004010c5049040405404040010100000000000) :=
(br 64
(k 5 8 0x57d190524c446c5d8a336a3cc6a9061765fc97883199322564c091e174c5)
closed2_102)

set_option maxHeartbeats 8000000 in
private theorem closed2_104 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000000000000000001, 0x40510004010c5049040405404040010000000000000) :=
(br 44
(k 4 9 0x7b0ca4cc9a92b20e1449311920e56481)
closed2_103)

set_option maxHeartbeats 8000000 in
private theorem closed2_105 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000000000000000001, 0x40510004010c5049040405404040000000000000000) :=
(br 52
(k 4 7 0x1ec4b89f0d53cc40840a5605351c9b)
closed2_104)

set_option maxHeartbeats 8000000 in
private theorem closed2_106 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000000000000000001, 0x40510004010c5049040401404040000000000000000) :=
(br 86
(k 5 12 0x4999e38c5d863186176438e926220e358114870a24c45186b0c6408db)
closed2_105)

set_option maxHeartbeats 8000000 in
private theorem closed2_107 : ClosedState 0 238 (0x200000000000000000400001000210014000040000000000000000000001, 0x40510004010c5049040400404040000000000000000) :=
(br 84
(k 2 3 0x10623d31)
closed2_106)

set_option maxHeartbeats 8000000 in
private theorem closed2_108 : ClosedState 0 238 (0x200000000000000000000041000210014000040000000000000000000001, 0x144514004010c5049440411404050000000000000000) :=
(br 86
(k 4 10 0xd49850f72ba4dc2a8e30e34c5a11d42e8b9)
(k 5 9 0x5d42e89311926223e0b4ad8498db1b551d5d3a49d0918798bb2860bb46c79684b8ada4bc75))

set_option maxHeartbeats 8000000 in
private theorem closed2_109 : ClosedState 0 238 (0x200000000000000000000041000210014000040000000000000000000001, 0x144514004010c5049440411404040000000000000000) :=
(br 64
(k 5 7 0x1436849192f050da11d57532a2860c336a3a95a6b55d)
closed2_108)

set_option maxHeartbeats 8000000 in
private theorem closed2_110 : ClosedState 0 238 (0x200000000000000000000041000210014000040000000000000000000001, 0x144514004010c5049040411404040000000000000000) :=
(br 106
(k 3 5 0xf274b224e875)
closed2_109)

set_option maxHeartbeats 8000000 in
private theorem closed2_111 : ClosedState 0 238 (0x200000000000000000000041000210014000040000000000000000000001, 0x144510004010c5049040411404040000000000000000) :=
(br 154
(k 5 9 0x10217446433ca195a4bc7505789f14e13e33c4399114e408512b49d)
closed2_110)

set_option maxHeartbeats 8000000 in
private theorem closed2_112 : ClosedState 0 238 (0x200000000000000000000041000210014000040000000000000000000001, 0x44510004010c5049040411404040000000000000000) :=
(br 172
(k 5 10 0x5c89b25628e33a409371728c9aa6a42ce51c9b8c70726a9a91724e931)
closed2_111)

set_option maxHeartbeats 8000000 in
private theorem closed2_113 : ClosedState 0 238 (0x200000000000000000000041000210014000040000000000000000000001, 0x44510004010c5049040401404040000000000000000) :=
(br 88
(k 4 8 0x10f1a629c518cf2862ea2465d51b2b29892f)
closed2_112)

set_option maxHeartbeats 8000000 in
private theorem closed2_114 : ClosedState 0 238 (0x200000000000000000000401000210014000040000000000000000000001, 0x144510404010c5049040415644040000000000000000) :=
(br 58
(k 4 4 0x14e25c5e4f30619e631575)
(k 5 12 0x3421642e9d20848390f1e64989f1aa14e25c7b8c505907a3dc328b3033c831762cc970b23085d35481))

set_option maxHeartbeats 8000000 in
private theorem closed2_115 : ClosedState 0 238 (0x200000000000000000000401000210014000040000000000000000000001, 0x144510404010c5049040415604040000000000000000) :=
(br 78
(k 4 9 0x11f166134149910da14434879)
closed2_114)

set_option maxHeartbeats 8000000 in
private theorem closed2_116 : ClosedState 0 238 (0x200000000000000000000401000210014000040000000000000000000001, 0x144510404010c5049040411604040000000000000000) :=
(br 86
(k 5 10 0x150fe67973082144408c312f21e3548c84f9860cf21c9886b2045c93a0cf2e44d)
closed2_115)

set_option maxHeartbeats 8000000 in
private theorem closed2_117 : ClosedState 0 238 (0x200000000000000000000401000210014000040000000000000000000001, 0x144510404010c5049040411404040000000000000000) :=
(br 81
(k 5 11 0x15b1791e6ba8e917217243c71931286614208512b40c61cc6186b2049d021e899062e459aba464d5)
closed2_116)

set_option maxHeartbeats 8000000 in
private theorem closed2_118 : ClosedState 0 238 (0x200000000000000000000401000210014000040000000000000000000001, 0x44510404010c5049040411404040000000000000000) :=
(br 172
(k 4 9 0xc319e38c638ea2f26043c9aa084628b9)
closed2_117)

set_option maxHeartbeats 8000000 in
private theorem closed2_119 : ClosedState 0 238 (0x200000000000000000000401000210014000040000000000000000000001, 0x44510404010c5049040401404040000000000000000) :=
(br 88
(k 2 2 0x878bb)
closed2_118)

set_option maxHeartbeats 8000000 in
private theorem closed2_120 : ClosedState 0 238 (0x200000000000000000000001000210014400040000000000000000000001, 0x4451c404010c5049040411404040000000000000000) :=
(br 153
(k 3 7 0x2fe18cb88f3176bc879)
(k 5 13 0x2e4c495951c2588132214711e28e8791718e898b329638d3b20e48c09b3dca3a8642d2f))

set_option maxHeartbeats 8000000 in
private theorem closed2_121 : ClosedState 0 238 (0x200000000000000000000001000210014400040000000000000000000001, 0x44514404010c5049040411404040000000000000000) :=
(br 155
(k 3 6 0x3dc438a321ebc8e9)
closed2_120)

set_option maxHeartbeats 8000000 in
private theorem closed2_122 : ClosedState 0 238 (0x200000000000000000000001000210014000040000000000000000000001, 0x44514404010c5049440415404040400000000000000) :=
(br 116
(k 5 8 0x1a455850d7d24c50cdb26614627c47917126a38439c50b20db1ec478a390e4e8c514b24c79)
(k 4 11 0x6749882322e49f1e6a194f2764e8d48f35e4a38c5))

set_option maxHeartbeats 8000000 in
private theorem closed2_123 : ClosedState 0 238 (0x200000000000000000000001000210014000040000000000000000000001, 0x44514404010c5049440411404040400000000000000) :=
(br 86
(k 4 9 0x690a19475f4719c508128e30db530a4e825)
closed2_122)

set_option maxHeartbeats 8000000 in
private theorem closed2_124 : ClosedState 0 238 (0x200000000000000000000001000210014000040000000000000000000001, 0x44514404010c5049440411404040000000000000000) :=
(br 58
(k 5 10 0xcf2e61544c4838f324c2f24c4cf50c2364dc69102d6850c3ed1b33c61ae22464dd8517514433d89)
closed2_123)

set_option maxHeartbeats 8000000 in
private theorem closed2_125 : ClosedState 0 238 (0x200000000000000000000001000210014000040000000000000000000001, 0x44514404010c5049040411404040000000000000000) :=
(br 106
closed2_121
closed2_124)

set_option maxHeartbeats 8000000 in
private theorem closed2_126 : ClosedState 0 238 (0x200000000000000000000001000210014000040000000000000000000001, 0x44514404010c5049040401404040000000000000000) :=
(br 88
(k 2 2 0xca97d)
closed2_125)

set_option maxHeartbeats 8000000 in
private theorem closed2_127 : ClosedState 0 238 (0x200000000000000000000001000210014000040000000000000000000001, 0x44510404010c5049040401404040000000000000000) :=
(br 154
closed2_119
closed2_126)

set_option maxHeartbeats 8000000 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000000001000210014000040000000000000000000001, 0x10c5049040000000000000000000000000) :=
(br 74
closed2_9
(br 160
closed2_23
(br 170
(br 162
(k 5 8 0xd51e63ec839310155071f6978354638db3dc71a6ebc84c442c7b92f5c4ac8ba474c5)
(br 98
closed2_26
closed2_41))
(br 82
closed2_53
(br 66
(br 166
(k 5 11 0x26236c4585914623ca289c91d1763d846c519b64c4289470ba3089f087b220d4ba90b33256481)
(br 162
closed2_58
closed2_73))
(br 162
closed2_83
(br 142
closed2_86
(br 156
closed2_90
(br 94
(k 5 9 0x322464749ad32a0d46a853ce90eaae84c42ed1b23d4d)
(br 166
closed2_107
(br 84
(k 5 9 0x2da43c19429c5d1d20f35d4348c21357915a2c44d4b885d1aa2c52d)
(br 150
closed2_113
closed2_127))))))))))))

set_option maxHeartbeats 8000000 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000001808000210004000044000000000000000000001, 0x1000200450010c5049040001800100000000000000000) :=
(br 160
(k 4 5 0x2025b474836ced1d22fda9)
(k 5 14 0x17e0db17e57531057cc3156b38db1312fda9292354b69da1aa2ace30d51c261480a661a23851f))

set_option maxHeartbeats 8000000 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000001808000210004000044000000000000000000001, 0x200450010c5049040001800100000000000000000) :=
(br 176
(k 0 0 0x0)
closed3_0)

set_option maxHeartbeats 8000000 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x2024d8010c5049040001800100000000000000000) :=
(br 163
(k 5 8 0xa79632ba768e313128213e718a15b470830c8b9da3855f)
(k 5 12 0x18645c88845d312223541ce988af1aa48936264ed22638422e8991b1c24ace30ed1c238d5b))

set_option maxHeartbeats 8000000 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x2004d8010c5049040001800100000000000000000) :=
(br 153
(k 4 8 0x22627ca78d518657c70901)
closed3_2)

set_option maxHeartbeats 8000000 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x2004d0010c5049040001800100000000000000000) :=
(br 143
(k 2 3 0x404ae8a3)
closed3_3)

set_option maxHeartbeats 8000000 in
private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x200450010c5049040001800100000000000000000) :=
(br 147
closed3_1
closed3_4)

set_option maxHeartbeats 8000000 in
private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x450010c5049040001800100000000000000000) :=
(br 161
(k 2 2 0x76955)
closed3_5)

set_option maxHeartbeats 8000000 in
private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x450010c5049040000800100000000000000000) :=
(br 84
(k 4 12 0x1444889938c43927594998749da28470901)
closed3_6)

set_option maxHeartbeats 8000000 in
private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x450010c5049040000800000000000000000000) :=
(br 68
(k 5 13 0x244a09d26181b6b68e91aa7692314d4cc504918d5404b08a149c1b628c870e654943)
closed3_7)

set_option maxHeartbeats 8000000 in
private theorem closed3_9 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x450010c5049040000000000000000000000000) :=
(br 83
(k 4 7 0x4449f26c57a622da938e1)
closed3_8)

set_option maxHeartbeats 8000000 in
private theorem closed3_10 : ClosedState 0 238 (0x200000000000000000001800000210004000044000000000000000000001, 0x410010c5049040000000000000000000000000) :=
(br 146
(k 3 6 0x5048b93323e23e918c3)
closed3_9)

set_option maxHeartbeats 8000000 in
private theorem closed3_11 : ClosedState 0 238 (0x200000000000000000001900000210004000041000000000000000000001, 0x4000410010c5049040004100000000000000000000) :=
(br 79
(k 4 7 0x8091f16231438c6da4a202978a3)
(k 5 11 0x4bc8b844c8ba8e4cca5080a5e558bd24620231c4048f86d2b248cbd1b64cc62aaa0ae4cd25))

set_option maxHeartbeats 8000000 in
private theorem closed3_12 : ClosedState 0 238 (0x200000000000000000001808000210004000041000000000000000000001, 0x4801410210c5059040004100000000000000000000) :=
(br 82
(k 4 8 0x9116611e47c959124cc7485156530a808b1)
(k 5 11 0xa29251a626cb156428ab9a462024953f14546c3481d2b69012ca354ac9da4949989f91b47d41))

set_option maxHeartbeats 8000000 in
private theorem closed3_13 : ClosedState 0 238 (0x200000000000000000001808000210004000041000000000000000000001, 0x4801410210c5049040004100000000000000000000) :=
(br 112
(k 3 4 0x20234c91959)
closed3_12)

set_option maxHeartbeats 8000000 in
private theorem closed3_14 : ClosedState 0 238 (0x200000000000000000001800000210004000041000000000000000000001, 0x4801490210c5049040004100000000000000000000) :=
(br 112
(k 5 9 0x202bf98e2f4998d524627e36c17a8b92f2b24ac998db1ad55)
(k 5 8 0x978820c25c4ed0521652868d88b404594be92f1e423c3c8cb1a658933))

set_option maxHeartbeats 8000000 in
private theorem closed3_15 : ClosedState 0 238 (0x200000000000000000001800000210004000041000000000000000000001, 0x4801410210c5049040004100000000000000000000) :=
(br 147
closed3_13
closed3_14)

set_option maxHeartbeats 8000000 in
private theorem closed3_16 : ClosedState 0 238 (0x200000000000000000001800000210004000041000000000000000000001, 0x4801410010c5049040004100000000000000000000) :=
(br 137
(k 4 8 0x27c6990f2024cc4051b18a11b25e71897a024cd45)
closed3_15)

set_option maxHeartbeats 8000000 in
private theorem closed3_17 : ClosedState 0 238 (0x200000000000000000001800000210004000041000000000000000000001, 0x4001410010c5049040004100000000000000000000) :=
(br 163
(k 5 11 0x9b12a48c2c4659331c63ec7088ba025288d8bd22e898638bd29d45)
closed3_16)

set_option maxHeartbeats 8000000 in
private theorem closed3_18 : ClosedState 0 238 (0x200000000000000000001800000210004000041000000000000000000001, 0x4000410010c5049040004100000000000000000000) :=
(br 152
closed3_11
closed3_17)

set_option maxHeartbeats 8000000 in
private theorem closed3_19 : ClosedState 0 238 (0x200000000000000000001800000210004000041000000000000000000001, 0x410010c5049040004100000000000000000000) :=
(br 166
(k 5 11 0x8f95b21e1c627c708b118a4c4db2fa26238c8b98711226262a8e2563cd330638d3504ed)
closed3_18)

set_option maxHeartbeats 8000000 in
private theorem closed3_20 : ClosedState 0 238 (0x200000000000000000001800000210004000041000000000000000000001, 0x410010c5049040004000000000000000000000) :=
(br 80
(k 5 9 0xa68e320229a938404a28a72f53124a31422e4cc3f90144c215310f24f8a395513e2f4e1)
closed3_19)

set_option maxHeartbeats 8000000 in
private theorem closed3_21 : ClosedState 0 238 (0x200000000000000000011800000210404000040000000000000000000001, 0x802458010c5069040005000000000000000000000) :=
(br 136
(k 3 5 0x1012aa4bca794d)
(k 5 10 0x8d8d314311e59c5fa4e56409b1a620a8a564a78b38bf2b29394a29e2469392f2b257953))

set_option maxHeartbeats 8000000 in
private theorem closed3_22 : ClosedState 0 238 (0x200000000000000000011800000210004000040000000000000000000001, 0x802458110c5469040005000000000000000000000) :=
(br 82
(k 5 7 0x25e1868d89792323630c3d17e15f1c28d9ab11615545)
(k 5 10 0x2b25ec3849f88b48c9791b16705593662c9f95f5648391b574332c794f25e56545))

set_option maxHeartbeats 8000000 in
private theorem closed3_23 : ClosedState 0 238 (0x200000000000000000011800000210004000040000000000000000000001, 0x802458010c5469040005000000000000000000000) :=
(br 136
(k 3 4 0x2be50c308d1)
closed3_22)

set_option maxHeartbeats 8000000 in
private theorem closed3_24 : ClosedState 0 238 (0x200000000000000000011800000210004000040000000000000000000001, 0x802458010c5069040005000000000000000000000) :=
(br 118
closed3_21
closed3_23)

set_option maxHeartbeats 8000000 in
private theorem closed3_25 : ClosedState 0 238 (0x200000000000000000011800000210004000040000000000000000000001, 0x802458010c5049040005000000000000000000000) :=
(br 113
(k 5 17 0x18e2bc709591aa2544f88d94636cae8bf12f256b392711b2cc36ced09b1a62bca98a31da83943)
closed3_24)

set_option maxHeartbeats 8000000 in
private theorem closed3_26 : ClosedState 0 238 (0x200000000000000000011800000210004000040000000000000000000001, 0x802418010c5049040005000000000000000000000) :=
(br 146
(k 2 2 0xc1959)
closed3_25)

set_option maxHeartbeats 8000000 in
private theorem closed3_27 : ClosedState 0 238 (0x200000000000000000011800000210004000040000000000000000000001, 0x802410010c5049040005000000000000000000000) :=
(br 143
(k 5 12 0x1c207729a709c103d9b638d272265789397e3cc3cc6d8c71c62fc9f06150c29a2fc4fa4e44ca3)
closed3_26)

set_option maxHeartbeats 8000000 in
private theorem closed3_28 : ClosedState 0 238 (0x200000000000000000011800000210004000040000000000000000000001, 0x2410010c5049040005000000000000000000000) :=
(br 163
(k 5 14 0x15f13e53c889231464bc798e704da8a48c6989f2227691f11f04d877515c12a64444f98e23e718af)
closed3_27)

set_option maxHeartbeats 8000000 in
private theorem closed3_29 : ClosedState 0 238 (0x200000000000000000011800000210004000040000000000000000000001, 0x410010c5049040005000000000000000000000) :=
(br 153
(k 4 7 0xac8938e11968f9130e120e71901)
closed3_28)

set_option maxHeartbeats 8000000 in
private theorem closed3_30 : ClosedState 0 238 (0x200000000000000000001804000210004004040000000000000000000001, 0x100410010c5049040005000000000000000000000) :=
(br 87
(k 4 9 0x5888b923284aaab2184751171643a49f)
(k 5 15 0xdb4c44f92b1e64cc17e3cc5596228cc091f1322848385093e262be8aca8a4ccc3))

set_option maxHeartbeats 8000000 in
private theorem closed3_31 : ClosedState 0 238 (0x200000000000000000001804000210004000040000000000000000000001, 0x100410010c5049040005000000000000000000000) :=
(br 98
closed3_30
(k 5 13 0x1653441c8550db2855923645c91893abe18549cbd9311c6514614bda66588a9945266a18294be96545cd3))

set_option maxHeartbeats 8000000 in
private theorem closed3_32 : ClosedState 0 238 (0x200000000000000000001800000210004000040410000000000000000001, 0x100400100458010c5069240005000000000000000000000) :=
(br 128
(k 5 12 0x2364d95f25e638af986136354769663cc5ecbd24e24e2363b4aa87926c518b32fc1ce51cc71e628d43)
(k 1 1 0x155))

set_option maxHeartbeats 8000000 in
private theorem closed3_33 : ClosedState 0 238 (0x200000000000000000001800000210004000040410000000000000000001, 0x100400100458010c5069040005000000000000000000000) :=
(br 105
(k 0 0 0x0)
closed3_32)

set_option maxHeartbeats 8000000 in
private theorem closed3_34 : ClosedState 0 238 (0x200000000000000000001800000210004000040410000000000000000001, 0x400100458010c5069040005000000000000000000000) :=
(br 184
(k 0 0 0x0)
closed3_33)

set_option maxHeartbeats 8000000 in
private theorem closed3_35 : ClosedState 0 238 (0x200000000000000000001800000210004000040410000000000000000001, 0x100458010c5069040005000000000000000000000) :=
(br 174
(k 0 0 0x0)
closed3_34)

set_option maxHeartbeats 8000000 in
private theorem closed3_36 : ClosedState 0 238 (0x200000000000000000001800000210004000040410000000000000000001, 0x100458010c5049040005000000000000000000000) :=
(br 113
(k 3 4 0x1170a144c95927)
closed3_35)

set_option maxHeartbeats 8000000 in
private theorem closed3_37 : ClosedState 0 238 (0x200000000000000000001800000210004000040410000000000000000001, 0x100450010c5049040005000000000000000000000) :=
(br 143
(k 2 3 0x38461927)
closed3_36)

set_option maxHeartbeats 8000000 in
private theorem closed3_38 : ClosedState 0 238 (0x200000000000000000001800000210004000040480000000000000000001, 0x100c50110c5049040005010000000000000000000) :=
(br 81
(k 2 2 0x5f8b1)
(k 5 14 0x2fc29c478bf16269861a8e14e38ca38c324636c5890f2562fc93a0e0b317e515011222842688f354564f3))

set_option maxHeartbeats 8000000 in
private theorem closed3_39 : ClosedState 0 238 (0x200000000000000000001800000210004000040480000000000000000001, 0x100450110c5049040005010000000000000000000) :=
(br 151
(k 4 8 0xbe9592e2574c68638d551c80838c8f877554af)
closed3_38)

set_option maxHeartbeats 8000000 in
private theorem closed3_40 : ClosedState 0 238 (0x200000000000000000001800000210004000040480000000000000000001, 0x100450010c5049040005010000000000000000000) :=
(br 136
(k 4 6 0x45d5918652c50c6995f14eaa985)
closed3_39)

set_option maxHeartbeats 8000000 in
private theorem closed3_41 : ClosedState 0 238 (0x200000000000000000041800000210004000040400000000000000000001, 0x3026d0211c5049040005090000000000000000000) :=
(br 88
(k 3 4 0x7f1c243c45cf3)
(k 5 13 0x1b66989b20e3cc1228b92321e26ced1b71da2fc6a96528e41ca59591b6718ac8e31daad95f))

set_option maxHeartbeats 8000000 in
private theorem closed3_42 : ClosedState 0 238 (0x200000000000000000041800000210004000040400000000000000000001, 0x3006d0211c5049040005090000000000000000000) :=
(br 153
(k 2 3 0x43caf923)
closed3_41)

set_option maxHeartbeats 8000000 in
private theorem closed3_43 : ClosedState 0 238 (0x200000000000000000041800000210004000040400000000000000000001, 0x3006d0210c5049040005090000000000000000000) :=
(br 128
(k 5 10 0x83abe3843cc3d90725e5656311623c2fc838e925e3cc7d8e114e8d90f)
closed3_42)

set_option maxHeartbeats 8000000 in
private theorem closed3_44 : ClosedState 0 238 (0x200000000000000000041800000210004000040400000000000000000001, 0x3006d0010c5049040005090000000000000000000) :=
(br 137
(k 3 4 0x16226c80933)
closed3_43)

set_option maxHeartbeats 8000000 in
private theorem closed3_45 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x8007006d0010c5449042005090000000000000000000) :=
(br 174
(k 4 9 0x20e46cad836ca71c63545191351c9991f)
(k 5 16 0x113246444878bd2da3cc1e631c4d8e906395e4fd230f28090f1b638c31c99a2647c38cd53848d8d3))

set_option maxHeartbeats 8000000 in
private theorem closed3_46 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x8007006d0010c5049042005090000000000000000000) :=
(br 118
(k 4 6 0x428af45c5f8808b126d31)
closed3_45)

set_option maxHeartbeats 8000000 in
private theorem closed3_47 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x8007006d0010c5049040005090000000000000000000) :=
(br 97
(k 3 4 0x17b08d9da6991f)
closed3_46)

set_option maxHeartbeats 8000000 in
private theorem closed3_48 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x7006d0010c5049040005090000000000000000000) :=
(br 175
(k 5 10 0x4daaa3b48f83a51724651c2fd1f58c22e4bd9f23e1acd49072ba7081fca3933162384af2ba4454f)
closed3_47)

set_option maxHeartbeats 8000000 in
private theorem closed3_49 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x3006d0010c5049040005090000000000000000000) :=
(br 162
closed3_44
closed3_48)

set_option maxHeartbeats 8000000 in
private theorem closed3_50 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x1006d0010c5049040005090000000000000000000) :=
(br 161
(k 5 16 0xbf11e31d311361d4878e120244c45c8891339c57c879131daa38f31b61c28f8889131ce57d33)
closed3_49)

set_option maxHeartbeats 8000000 in
private theorem closed3_51 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x100650010c5049040005090000000000000000000) :=
(br 147
(k 5 9 0x107246262768718f329c3b4718a31e658880a360db1aa7695b1c28f85f8b134288933)
closed3_50)

set_option maxHeartbeats 8000000 in
private theorem closed3_52 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x100450010c5049040005090000000000000000000) :=
(br 149
(k 4 11 0xe139c5fa8a57caa8a71a65b471927)
closed3_51)

set_option maxHeartbeats 8000000 in
private theorem closed3_53 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x100450010c5049040005010000000000000000000) :=
(br 79
closed3_40
closed3_52)

set_option maxHeartbeats 8000000 in
private theorem closed3_54 : ClosedState 0 238 (0x200000000000000000001800000210004000040400000000000000000001, 0x100450010c5049040005000000000000000000000) :=
(br 76
closed3_37
closed3_53)

set_option maxHeartbeats 8000000 in
private theorem closed3_55 : ClosedState 0 238 (0x200000000000000000001800000210004400040080000000000000000001, 0x102450110c5049040005400000000000000000000) :=
(br 80
(k 4 5 0x2020ba514e31b624e47d23)
(k 5 12 0x44c618428bd0fe2bc9156456491b0251501026c79096809c21172468091f51c2fce3))

set_option maxHeartbeats 8000000 in
private theorem closed3_56 : ClosedState 0 238 (0x200000000000000000001800000210004400040080000000000000000001, 0x102450010c5049040005400000000000000000000) :=
(br 136
(k 3 5 0x619132b628555)
closed3_55)

set_option maxHeartbeats 8000000 in
private theorem closed3_57 : ClosedState 0 238 (0x200000000000000000001800000210004400040000000000000000000001, 0x200d02450010c5069040805480000000000000000000) :=
(br 143
(k 4 9 0x938558af29646cc31e632c898db)
(k 5 11 0x63844491a2e43cc32365741363f8565552925b4b08e916657859a1e264ed))

set_option maxHeartbeats 8000000 in
private theorem closed3_58 : ClosedState 0 238 (0x200000000000000000001800000210004400040000000000000000000001, 0xd02450010c5069040805480000000000000000000) :=
(br 173
(k 3 6 0x48c48ca995e4447990f)
closed3_57)

set_option maxHeartbeats 8000000 in
private theorem closed3_59 : ClosedState 0 238 (0x200000000000000000001800000210004400040000000000000000000001, 0x502450010c5069040805480000000000000000000) :=
(br 163
(k 4 8 0x70959246809492da2b243c888993b43854d)
closed3_58)

set_option maxHeartbeats 8000000 in
private theorem closed3_60 : ClosedState 0 238 (0x200000000000000000001800000210004400040000000000000000000001, 0x102450010c5069040805480000000000000000000) :=
(br 162
(k 3 4 0x508ac9271273b4c7)
closed3_59)

set_option maxHeartbeats 8000000 in
private theorem closed3_61 : ClosedState 0 238 (0x200000000000000000001800000210004400040000000000000000000001, 0x102450010c5069040005480000000000000000000) :=
(br 95
(k 4 10 0x264c323657476a025b449d1f28a127404a3)
closed3_60)

set_option maxHeartbeats 8000000 in
private theorem closed3_62 : ClosedState 0 238 (0x200000000000000000001800000210004400040000000000000000000001, 0x102450010c5049040005480000000000000000000) :=
(br 113
(k 3 6 0x36caa8ed28e46caf)
closed3_61)

set_option maxHeartbeats 8000000 in
private theorem closed3_63 : ClosedState 0 238 (0x200000000000000000001800000210004400040000000000000000000001, 0x102450010c5049040005400000000000000000000) :=
(br 79
closed3_56
closed3_62)

set_option maxHeartbeats 8000000 in
private theorem closed3_64 : ClosedState 0 238 (0x200000000000000000001800000210004400040000000000000000000001, 0x100450010c5049040005400000000000000000000) :=
(br 153
(k 3 4 0xed1c640438dab)
closed3_63)

set_option maxHeartbeats 8000000 in
private theorem closed3_65 : ClosedState 0 238 (0x200000000000000000001800000210004000040180000000000000000001, 0x100450010c5049448005400000000000000000000) :=
(br 113
(k 4 10 0x384aa95d28a39c838af17a4c959)
(k 5 11 0x45c7988f25e2225352734c0e1264799074047498617a598db0618f311ecca661862f51f))

set_option maxHeartbeats 8000000 in
private theorem closed3_66 : ClosedState 0 238 (0x200000000000000000001800000210004000040180000000000000000001, 0x100450010c5049440005400000000000000000000) :=
(br 99
(k 4 11 0xdb2657317a34c9392314d4445355911f222978e9)
closed3_65)

set_option maxHeartbeats 8000000 in
private theorem closed3_67 : ClosedState 0 238 (0x200000000000000000001800000210004000040300000000000000000001, 0x100450010c5049440005480000000000000000000) :=
(br 161
(k 2 2 0x8f90f)
(k 5 12 0x23641c719c21c630c8789b15e32c6291144c23e618a71b62f5310d125643d851232362b25f499a9a5b527))

set_option maxHeartbeats 8000000 in
private theorem closed3_68 : ClosedState 0 238 (0x200000000000000000001800000210004002040100000000000000000001, 0x1014d8010c5049448005680000000000000000000) :=
(br 153
(k 3 7 0x15c479132ba5145989b)
(k 5 12 0x575172465141dc698af31423cc390f0c522cb18d315f48c9591b1072bd0111b2ba4fd5b))

set_option maxHeartbeats 8000000 in
private theorem closed3_69 : ClosedState 0 238 (0x200000000000000000001800000210004002040100000000000000000001, 0x1014d8010c5049440005680000000000000000000) :=
(br 99
(k 4 6 0xd3236478991472b2a28af)
closed3_68)

set_option maxHeartbeats 8000000 in
private theorem closed3_70 : ClosedState 0 238 (0x200000000000000000001800000210004002040100000000000000000001, 0x1014d0010c5049440005680000000000000000000) :=
(br 143
(k 3 6 0x404af10e3ecae8c7)
closed3_69)

set_option maxHeartbeats 8000000 in
private theorem closed3_71 : ClosedState 0 238 (0x200000000000000000001800000210014000040100000000000000000001, 0x1014d0210c5049442405680000000000000000000) :=
(br 76
(k 4 11 0x638b115e3146d94d25e4ac8f8738af48c48cb3)
(k 5 13 0x1b608b92321cd318a36c8f8e329c36caf034d0f23e58a9a202598c7))

set_option maxHeartbeats 8000000 in
private theorem closed3_72 : ClosedState 0 238 (0x200000000000000000001800000210014000040100000000000000000001, 0x1014d0210c5049442005680000000000000000000) :=
(br 94
(k 4 7 0xaa14e2cc998e3574a6945)
closed3_71)

set_option maxHeartbeats 8000000 in
private theorem closed3_73 : ClosedState 0 238 (0x200000000000000000001800000210004000040100000000000000000001, 0x1014d0210c5049442005680000000000000000000) :=
(br 112
closed3_72
(k 3 5 0x12f23645c80899))

set_option maxHeartbeats 8000000 in
private theorem closed3_74 : ClosedState 0 238 (0x200000000000000000001800000210004000040100000000000000000001, 0x1014d0010c5049442005680000000000000000000) :=
(br 137
(k 5 11 0xd323c6382bcb118e2f42cc5d222808579170fe7192b0911b62bd3306d98e2bd1f)
closed3_73)

set_option maxHeartbeats 8000000 in
private theorem closed3_75 : ClosedState 0 238 (0x200000000000000000001800000210004000040100000000000000000001, 0x1014d0010c5049440005680000000000000000000) :=
(br 97
closed3_70
closed3_74)

set_option maxHeartbeats 8000000 in
private theorem closed3_76 : ClosedState 0 238 (0x200000000000000000001800000210004000040100000000000000000001, 0x101450010c5049440005680000000000000000000) :=
(br 147
(k 4 8 0x28a53448d591e636c564c696d47c88933)
closed3_75)

set_option maxHeartbeats 8000000 in
private theorem closed3_77 : ClosedState 0 238 (0x200000000000000000001800000210004000040100000000000000000001, 0x100450010c5049440005680000000000000000000) :=
(br 152
(k 5 9 0x14e2bc29c46caf0e7444b118e23e2c45397a11e2bc4051b23e32c2bd6118e61885)
closed3_76)

set_option maxHeartbeats 8000000 in
private theorem closed3_78 : ClosedState 0 238 (0x200000000000000000001800000210004000040100000000000000000001, 0x100450010c5049440005480000000000000000000) :=
(br 81
closed3_67
closed3_77)

set_option maxHeartbeats 8000000 in
private theorem closed3_79 : ClosedState 0 238 (0x200000000000000000001800000210004000040100000000000000000001, 0x100450010c5049440005400000000000000000000) :=
(br 79
closed3_66
closed3_78)

set_option maxHeartbeats 8000000 in
private theorem closed3_80 : ClosedState 0 238 (0x200000000000000000001800800210004000040000000000000000000001, 0x840300450010c5049440005500000000000000000000) :=
(br 112
(k 4 9 0xc71a2564478f31662f4a38c3)
(k 5 13 0x2bc3d98617e2bc7695914e5b42bc9f2c4348990af2da44836cb10c2c08344db14d0db3ccb28a356527))

set_option maxHeartbeats 8000000 in
private theorem closed3_81 : ClosedState 0 238 (0x200000000000000000001800800210004000040000000000000000000001, 0x800300450010c5049440005500000000000000000000) :=
(br 170
(k 3 3 0x891321323cce1)
closed3_80)

set_option maxHeartbeats 8000000 in
private theorem closed3_82 : ClosedState 0 238 (0x200000000000000000001800800210004000040000000000000000000001, 0x300450010c5049440005500000000000000000000) :=
(br 175
(k 5 10 0x2b2384aa98632c1c249caf1a21325598e0b995530c5e8c76649393e18a5547092f24eb18ac8a324e46cbf)
closed3_81)

set_option maxHeartbeats 8000000 in
private theorem closed3_83 : ClosedState 0 238 (0x200000000000000000001800800210004000040000000000000000000001, 0x100450010c5049440005500000000000000000000) :=
(br 161
(k 3 5 0xe11e628c938ed)
closed3_82)

set_option maxHeartbeats 8000000 in
private theorem closed3_84 : ClosedState 0 238 (0x200000000000000000481800000210004000040000000000000000000001, 0x200100458010c5069440005500000000000000000000) :=
(br 98
(k 4 8 0x1332e214653d311c24bc8d84ca2215930cf3)
(k 5 11 0x1b64f8cb1944784788730c384e71a544466d1b2be22243c6191b1a657ced))

set_option maxHeartbeats 8000000 in
private theorem closed3_85 : ClosedState 0 238 (0x200000000000000000401800000210404000040000000000000000000001, 0x200902458010c5069440005500000000000000000000) :=
(br 172
(k 3 7 0x24e4ac6295f44497917)
(k 5 9 0xaf1ce4889f1831a63144fae66a40d360cd599b14474a4e53c43c46d9b20e45d45))

set_option maxHeartbeats 8000000 in
private theorem closed3_86 : ClosedState 0 238 (0x200000000000000000401800000210004000040000000000000000000001, 0x200902458010c5069440005500000000000000000000) :=
(br 118
closed3_85
(k 3 6 0x262c08c29b61a4a28e1))

set_option maxHeartbeats 8000000 in
private theorem closed3_87 : ClosedState 0 238 (0x200000000000000000401800000210004000040000000000000000000001, 0x200900458010c5069440005500000000000000000000) :=
(br 153
(k 5 11 0x2c4c51e636cac95f1c227c7398511712713632caf9621c244456527314af)
closed3_86)

set_option maxHeartbeats 8000000 in
private theorem closed3_88 : ClosedState 0 238 (0x200000000000000000401800000210004000040000000000000000000001, 0x200100458010c5069440005500000000000000000000) :=
(br 163
closed3_84
closed3_87)

set_option maxHeartbeats 8000000 in
private theorem closed3_89 : ClosedState 0 238 (0x200000000000000000401800000210004000040000000000000000000001, 0x100458010c5069440005500000000000000000000) :=
(br 173
(k 4 6 0x674989da314a38af90f28e31559)
closed3_88)

set_option maxHeartbeats 8000000 in
private theorem closed3_90 : ClosedState 0 238 (0x200000000000000000401800000210004000040000000000000000000001, 0x100458010c5049440005500000000000000000000) :=
(br 113
(k 5 10 0x25e49c7094f0bd19634c264488764acac95e1a62bc5998e2b245d3f05893144c9f)
closed3_89)

set_option maxHeartbeats 8000000 in
private theorem closed3_91 : ClosedState 0 238 (0x200000000000000004001800000210404000040000000000000000000001, 0x204102458010c5069440005510000000000000000000) :=
(br 162
(k 3 7 0x9f17a4d8c31d298961)
(k 5 9 0x444809590db0af11e32c6d9220c317a3c97e585310be95957cbd8c52da2f6444628db4c54f))

set_option maxHeartbeats 8000000 in
private theorem closed3_92 : ClosedState 0 238 (0x200000000000000004001800000210404000040000000000000000000001, 0x204102458010c5069440005500000000000000000000) :=
(br 76
(k 0 0 0x0)
closed3_91)

set_option maxHeartbeats 8000000 in
private theorem closed3_93 : ClosedState 0 238 (0x200000000000000004001800000310004000040000000000000000000001, 0x60c50345a010c5469440005500000000000000000000) :=
(br 97
(k 5 7 0xf3163444ac889034d1126c839220acb025ecbb99f65d23)
(k 5 7 0x9f8af0fb48c87b3e2b23cc9190f18eda8638bf1a64bd13))

set_option maxHeartbeats 8000000 in
private theorem closed3_94 : ClosedState 0 238 (0x200000000000000004001800000310004000040000000000000000000001, 0x60450345a010c5469440005500000000000000000000) :=
(br 167
(k 3 5 0x2bc5539c638d3)
closed3_93)

set_option maxHeartbeats 8000000 in
private theorem closed3_95 : ClosedState 0 238 (0x200000000000000004001800000310004000040000000000000000000001, 0x20450345a010c5469440005500000000000000000000) :=
(br 174
(k 1 1 0xe1)
closed3_94)

set_option maxHeartbeats 8000000 in
private theorem closed3_96 : ClosedState 0 238 (0x200000000000000004001800000310004000040000000000000000000001, 0x204503458010c5469440005500000000000000000000) :=
(br 141
(k 1 1 0x113)
closed3_95)

set_option maxHeartbeats 8000000 in
private theorem closed3_97 : ClosedState 0 238 (0x200000000000000004001800000310004000040000000000000000000001, 0x204103458010c5469440005500000000000000000000) :=
(br 162
(k 3 3 0x25e1634bd59)
closed3_96)

set_option maxHeartbeats 8000000 in
private theorem closed3_98 : ClosedState 0 238 (0x200000000000000004001800000310004000040000000000000000000001, 0x204102458010c5469440005500000000000000000000) :=
(br 152
(k 4 5 0x1d4708a317b1c25e81e4d318a3849f)
closed3_97)

set_option maxHeartbeats 8000000 in
private theorem closed3_99 : ClosedState 0 238 (0x200000000000000004001800000210004000040000000000000000000001, 0x204102458010c5469440005500000000000000000000) :=
(br 128
closed3_98
(k 3 6 0x43c4f8e11b698911))

set_option maxHeartbeats 8000000 in
private theorem closed3_100 : ClosedState 0 238 (0x200000000000000004001800000210004000040000000000000000000001, 0x204102458010c5069440005500000000000000000000) :=
(br 118
closed3_92
closed3_99)

set_option maxHeartbeats 8000000 in
private theorem closed3_101 : ClosedState 0 238 (0x200000000000000004001800000210004000040000000000000000000001, 0x204100458010c5069440005500000000000000000000) :=
(br 153
(k 5 12 0x159404769862f4798a71b648caf8638bd26244c9f0ed0539c257c76a4653c9591309f314af)
closed3_100)

set_option maxHeartbeats 8000000 in
private theorem closed3_102 : ClosedState 0 238 (0x200000000000000004001800000210004000040000000000000000000001, 0x4100458010c5069440005500000000000000000000) :=
(br 173
(k 5 13 0x8d98621c6989f16d13134ca294314e5e92b14557c57d331e62b231ce121e0d31c25dc8395f48d53)
closed3_101)

set_option maxHeartbeats 8000000 in
private theorem closed3_103 : ClosedState 0 238 (0x200000000000000004001800000210004000040000000000000000000001, 0x4100458010c5049440005500000000000000000000) :=
(br 113
(k 4 9 0x11b15e978e122636c4c476aa65644bd2b)
closed3_102)

set_option maxHeartbeats 8000000 in
private theorem closed3_104 : ClosedState 0 238 (0x200000000000000000081800000210004000040000000000000000000001, 0x44102c58110c504944800d580000000000000000000) :=
(br 137
(k 4 8 0xe723ca78db19638c9890f)
(k 5 14 0x10726c9195f34c628a31ce38c988ed19611767c739861a653c4d861aba3b50f))

set_option maxHeartbeats 8000000 in
private theorem closed3_105 : ClosedState 0 238 (0x200000000000000000081800000210004000040000000000000000000001, 0x44102c58110c504944800d500000000000000000000) :=
(br 79
(k 4 5 0x1a64c4918ed1012623b4c3)
closed3_104)

set_option maxHeartbeats 8000000 in
private theorem closed3_106 : ClosedState 0 238 (0x200000000000000000081800000210004000040000000000000000000001, 0x44102c58110c504944000d500000000000000000000) :=
(br 99
(k 5 9 0x1131d25645385387b11340443a8a3b42be2f51b22e43c748ed30c2861ec47a2e48c9f)
closed3_105)

set_option maxHeartbeats 8000000 in
private theorem closed3_107 : ClosedState 0 238 (0x200000000000000000081800000210004000040000000000000000000001, 0x44100c58110c504944000d500000000000000000000) :=
(br 153
(k 4 9 0x24630c898bf9772265f55d30a3b498943)
closed3_106)

set_option maxHeartbeats 8000000 in
private theorem closed3_108 : ClosedState 0 238 (0x200000000000000000081800000210004000040000000000000000000001, 0x44100c58110c5049440005500000000000000000000) :=
(br 87
(k 3 4 0x23653cbf90f)
closed3_107)

set_option maxHeartbeats 8000000 in
private theorem closed3_109 : ClosedState 0 238 (0x200000000000000002001800000210004000040000000000000000000001, 0x844900c58110c5049440005500000000000000000000) :=
(br 174
(k 5 11 0x5641da8b9231b641ca72261da49c918d31e61da6db561b6564e30e956c48d33)
(k 4 8 0xb149c3493122e314a1959))

set_option maxHeartbeats 8000000 in
private theorem closed3_110 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0xc64900c58110c704b440007580000000000000000000) :=
(br 162
(k 5 9 0x52cb38ed2c25644cc8ba4615945d631232b21325e8cb1c65f94f)
(k 5 7 0x4895b48c564b094945c26221d1715b48c45d070e95856d))

set_option maxHeartbeats 8000000 in
private theorem closed3_111 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x864900c58110c704b440007580000000000000000000) :=
(br 174
(k 5 9 0x19927e27e56d671c24cd231172460e145c93aca38cc6891a66ac913)
closed3_110)

set_option maxHeartbeats 8000000 in
private theorem closed3_112 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x864900c58110c704b440007500000000000000000000) :=
(br 79
(k 5 13 0x53c57a6241ca29da098acaa4957091266a295d48c8981164889515e52d17226514ad92b246ac8a3)
closed3_111)

set_option maxHeartbeats 8000000 in
private theorem closed3_113 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x864900c58110c704b440005500000000000000000000) :=
(br 85
(k 5 14 0x16728a98859c809da574ab93f48c7081d2628a79da51517564958618c72b29388b9c644c56533)
closed3_112)

set_option maxHeartbeats 8000000 in
private theorem closed3_114 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x864900c58110c504b440005500000000000000000000) :=
(br 121
(k 3 4 0xac9232661175655d)
closed3_113)

set_option maxHeartbeats 8000000 in
private theorem closed3_115 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x864900c58110c5049440005500000000000000000000) :=
(br 109
(k 4 8 0x76887186384998af11328a3849996d1daac8e3)
closed3_114)

set_option maxHeartbeats 8000000 in
private theorem closed3_116 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x844900c58110c5049440005500000000000000000000) :=
(br 169
closed3_109
closed3_115)

set_option maxHeartbeats 8000000 in
private theorem closed3_117 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x44900c58110c5049440005500000000000000000000) :=
(br 175
(k 5 12 0x1235146d46ad2320e5948d8aca8a80865cd598348cac9173b424e7695956c95873a66202564af)
closed3_116)

set_option maxHeartbeats 8000000 in
private theorem closed3_118 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x44100c58110c5049440005500000000000000000000) :=
(br 163
closed3_108
closed3_117)

set_option maxHeartbeats 8000000 in
private theorem closed3_119 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x44100458110c5049440005500000000000000000000) :=
(br 151
(k 5 12 0x1591c25847d8bf1a280818e4d9a253c878cb1a6a38a397a1c2ae84d8db17a768af)
closed3_118)

set_option maxHeartbeats 8000000 in
private theorem closed3_120 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x44100458010c5049440005500000000000000000000) :=
(br 136
(k 5 10 0x162105270d211e31c6289f1b632c42a622621364ac5fa4e50c8b8c556423c99)
closed3_119)

set_option maxHeartbeats 8000000 in
private theorem closed3 : ClosedState 0 238 (0x200000000000000000001800000210004000040000000000000000000001, 0x410010c5049040000000000000000000000000) :=
(br 86
closed3_10
(br 84
closed3_20
(br 160
closed3_29
(br 146
closed3_31
(br 82
closed3_54
(br 106
closed3_64
(br 80
closed3_79
(br 143
closed3_83
(br 166
closed3_90
(br 170
closed3_103
closed3_120))))))))))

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


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, true), (112, false), (92, false), (97, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, true), (155, false), (89, false), (67, false), (177, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, true), (112, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, true), (155, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1.result
