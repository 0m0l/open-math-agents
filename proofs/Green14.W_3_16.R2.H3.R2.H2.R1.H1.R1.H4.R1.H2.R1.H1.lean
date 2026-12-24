import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H2.R1.H1`: cells 110 and 127 are blue and the
innermost unequal reflection pair is p in [99, 99]. The pairs inside p are folded.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H1

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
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
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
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



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed :
    ClosedState 100 238 (0x8000000000000000000000000, 0x40080004000000000000000000000000000) :=
(br 117
(br 109
(k 9 25 0x13555cb9544252928ab896a4a136a19192e49094a2a429e9695a0ea15950ca525a8e8232479422bc5c8568a54b49a96209f94a9294e1724749e9350b726c26c85060d212de4d95a14f50c9793920c28426e50a3a6082ea9f89526ea189926a5397a07d4940611b49a94a1324a82b8de609ae0429be204ac8a50ee508a717e48c37d1d12213537c8e88e94f4bc9191e26c2c4990979212943a92328292837ca992f4649095928217273892a46568494978815c46f87513224a678872524a88c91d2a45341529f9372322544b4a517e37d1d12526437c528b12be264a4a5e2aeac829a5094a0a394252a4a4f457973292948294b923a9a98209f93729e4e5752b427e624b493717ea6a3a5047392926a03a9424dc4d895474429353042652f2f52b02fc4849989997e17e20c919332e53910e4dc4bd434d45084bc50448c179723f897a862fc6997a1332865e8909729a89ca52968a928a4c91d0a09722722865c89f48c0b95ed2d1125a495949232484c085ea464cc54a5e282a285cab208b23207cab99527251c91a5a588a1a3a5684bc9912f050c63050a464d87328a246b9ae24cc6d09b254908a907d4d46794a9280f2b8a4a1f42541522e95a33c288568ea15a5f810e5495a11428a4a1a51d1252642b4b1092a3a94850cb695116548cb89422a42849b262564284a188b1234cc97961474bd0b91252662f4a52ba9a9828f84844a8a717e5e85ea3a4946b85ea7e2429780e65e895474a79492464a492a6601f53f2a445a3a11e5b9512b4e909517e4acb593f2a65644bd4d2920fa9eaa24c4918e251c94856a3a13f37d6d1d235c5c84bc1c52d0e74cc9892106348c5ac6fa3a514ad1723a5430c112114327a2a28e93f08b4b54104f8c299896a9e48c06550c30899a3e4c52f1d4ad12f264242569be4a49b0ad0bf15a9981d4851261e4df0de2646b95234cc9)
(br 143
(br 151
(k 9 29 0x5692b2ba1830c6a5aba5a88b2724cd1926a286232a89672722b5551725249085693551415527a49a6a0650ea5c96261422c9a8995d45a8bb15127213e2922d49c826d39244492529e8b91324a8545550612ecad021dcb4f43a8b117612a2b4919296149084a53d524575550b1a7a5ca8a0bb15159ca115a51450ca5aaa1456344cd795749aa3a5e9964b4928c522e0613145c93137c314a51560b937cc903c9522145c8a10ab26a2e5591552b46989309aa6252c8c96a504948c506495a1ac4288f2944f9a212605317a559760fa488aa93d4ac34cad95a1194cc9f11920c2641229098a27c9b0ad1060ad2faaa88caca264b095d28248454a66266a28559a64d51709691724256c98829119152156ac8631c4ad12a24ca108f08f50c4a93515612d58c933441191f45a95a5045e92928a4c44cd2d12b34c9e935126a4826645c558732b4a0aa2156418314635ec4a4930ad34c9aa4a095aa24987929e18c5794103aac627ca59194cc699966a847447aba234949170a196a2ac2e8a518250489046a2e5c44d85a9262a4a18d33245e836660c3d97a24c5596734c10669a7652c2b53315245c648fe1828c85ca562524acb118a4849a9ce1761324d4b522e0b10912649ba3232d1d0a8a2e3445c9492b49e80e26891d1064fa5a22e928172172174d11125689f1220fe3a8b14b49493516a4942451d23252845d1d3244f4c51611be5049093122e1f4a48a117203695aa893310a1f4baa7a0a517f172af9331268b87711a50c9ea5a2d46297a718ed)
(br 103
(k 8 20 0x529471562a45a8a710e6f86f9c628e62845c739be474768854e45086f9a2ac8739231da4749cace0d11526f95525627c3486f8ea4e4a091d1da2f53d0a115226a1069e9652725043c89a93e4689c8832f409f0aa9a96514229d2325428453a3a13e344a51da60921048cdf2e4b289f152474508a706883a9beac893106294508f23043046face38c344718df21c345212640b3ae29a99b2e4a39171c6474a08ed2429280a751c23d230695ac831574ac52820ca394145c2d98f26a21c673144f91d13210638c5252313e4744c8a90c6b08a11192e424623caa9392c6474c114e4dc9095914a284738b950cb1)
(br 115
(k 7 19 0x698ea2e4428b54e410e4994a1662254322e22e6485c45b452c8f45c389473243a8c126a928bd047852a86608bd11a4a464850cd11564cc5ea3a45c7f03aa6a62814a4754311d126b08a190e45c929822f47b1762c4564648b122e1175045d95d2ca4ed2523a4fc959312b411758cb595b14251c9314a4d42cc568632c42ccb917a5cc474b98e62423145c9060fe2245fa866f84fc8b89da564a4aa85d1262ec418b937c6093926a47519)
(br 106
(k 9 23 0x15527e2962cca496328615d2d26a0a74d5a72eccd867133286c7862a8234c5985730612a418a196b2442ccad2ac4ccb993e38450c05392527c7305393e418b35ac1f812729c9f0a720c628b35ad8f125294ab0b595620c5893d3262cc4f97658c95a521352666fc2e8b589f1c20fca5b4e558484d150c699630b58e12421435ac41a52558d32c6c784ccab1062b8f60c79222ec2706fd4b5cc5987e15c4d48304d55515d8305758c9589f24c12a9694309883aa8a55a524ac14e4992d27c2545f4ac9932ce4849328631459a6a0ab2cca1a9609f4d42aca59262b4b10a598a2b5410242306b599312e9492b29ca58c524ca18e11669eabe16627a52c488988264b316a9494b57c2ccbc8712c66581f89a976df8418594b35646589e9751be4a94b09c0b65986b14220c9289163c244d124c1254f4ac89517a2bc5d8b108c9254cc6132c9f09313520c5889914a07d2cc95093314658598fe2441061e4588c524c488950ea4b8ad0228931522c4cb27c5703ca522a42fe549a220c494cb17a2641126596a2865789293e03200cb113d2665cc9894324a568f60932cc9a87518a2b24a4bb13e07b254599a22b4ab4ec2aa948813061768c8a10a12f44ecad07b4b42c612c9514a12d1064a49a963255730328ae29c5252b1622ecb30c634d7517f13f1061a29a9415cc2ca4096b58c24a469831a2654398c61565542d641a9e514a09662aa4d53348423228a17112ca4a5a5045252529429521654059a5a4cca88cea5655549654908611321e425afa02cc355244c8a92549d93303fb2a258612421e56b0bc912264112315631632ed250a52d69085c52d4648d52d17)
(br 118
(k 0 0 0x0)
(br 112
(k 0 0 0x0)
(br 104
(k 8 24 0x56895093887204918a51d430a3ca96174ad1230a5a466f85d4ad50c4e4a51a649c950b32fd1d1212624e5550a5504949562141232543b92747406f94e4a92128255821ce314e484a52b413465052956484328fa0f64281be4a8bb2ac4291a18294a5a1560df4749510a4b4b392124c5fc05b1d5392ac4293e09502f89194e568711d4a492d25255a7a09537cb506f8c61163a97125227c558569322542b44aa5a23a5299202fc3c8872624f47512629c0a71cc750a724c9192a2725a94937c6082fd1d294ab12227d35019d2d0a5272234ad26a5588511e37cc5)
(k 9 25 0x1be648c52be4ec1066f8ad0df324314358d32c4538b324a4d48ea2e27c8c84f4ad04953f2b4a889e982918b52aa46417a6f88c83293714a20cdf24a9185e8f68e85b4a38a1474a18c51714949a9295ac58421d5528e1ec3a9622a4529be5249c88ea6a4c45c8c527a2b49285897a9d83dabe07f0e21f45097a15f584a49193045a92114f182234504b288148454a4a11a588c545c27657ca88992b45a93d1194742b4bd26a4f9c602992a06993b48cb595512a1271a69d93e27649c698ea13e18c2d84faceaf95a8e811a9192a4ec3a9550265550990bf2553b1061c64f8ae84192a9182a86e12712b46455194a08532b42b4754748705512a4989d849c5487b2544acaf854895a32aa88ca7a5753b0872851d03a84aa3a2253d0a59634742453d30a23a9595f464b3a46524b505489d8872524f44092a5241ac9ea325a8b913e9a9620a595d4f44591d24ca79411322b447533145266698569c60439323269393927e2a51d1c658c254549411411fd3d0a1aaa9a89aa921434f46301cc41b262a87f2863d8498e21c64f8b18e309950cad51c12e4592b16313313d0ca499451c6af84512a4f97208b16a9a89112e0bf0be20c8b16a9e8cd9321c4548af8270ea4ac4a8a291a50822ca116a26463095049a7a52448899a6a5887128226487163050850abaa29472d653c575351515544a9414f44c93e0990b14aca58a92845f8e30a94f42647b474474544a492110e2ec4c9412c25b49fa8a2f22a49e9451c6aa95a9d804c90e8e863292509410e2b08584952b425ca391d07926622c9c95a57411d1fc4d91613e3892a11d0670e25392aba9414f42922449528a3a858858941514b912913d284549492d5232f44852532c0792fc2c89526a4c4928891424651d22e314ab))))))))
(br 139
(br 113
(k 8 18 0x569210bd0af97a2be2f24da6e49cad0b14ec8ca3a15a47820c9b8a11272f51d131514a4a5e55c2f4c50a68172978979a25288111a53461a6e4845895a55d2d16525e239372aa8ea9a4e427290aca29412f474a15143897a5cc2355717252414a474b10a795b2c54d28a162ab88c8bd1361c4a48b911e5152f02e54d2f458a429685356529255c4d8ad17a4bcb5139067176ac92f15a2725898a5b8284978710ea5244287d14e2a45897a137464b08650e23445c94529212c6494a01f4b14ecb295914255d192925a80fe2f4618794b49f96b2c29b8b0a725245888f2825688c8aa9624bcc530449c0bac396a478712c614a5c88b0f221c2d4b70938fa4bcc124c628ad09317226456a421829689c9492764b4ab8938ab96a1925284fa32978b995751c2b52115731455d290c514a2d56521525)
(br 103
(k 7 14 0x2f426a58c8f2c5750529829584aa563844daead685885e936cf84db221beac84dc588ab1264ad75152565473144e426e5e93227237c6092b1e428e2c6aca7211e27cdf182494952e46880c5272a48528954b4b28af17a6089597258862a4a564a707309537c3152518634c6b)
(br 98
(k 9 26 0x528b35041d9530ad1ac4d8b1ab62b65884da463197306618237c919532e621891a5627209b54ca08b13041a4df0af2de4bd2b1375249308f20c5584e45454914724c4ad5b1472b60c2a485308f48cbfac60ad982499722760f265c6fa922e553295250bca6e122a4869172182499595944e497a626b858a323a40e951cb2a5a26c599311354dc55919252514529a62b6688bd0909653023a8850aaa524892b12116528a224ab9310a9485530bc8f22bc508692341531d5630a509654c914a44ec224a110a0e424855891164348c23189082f5212446bae60a9aaa388d717626c2b6968712aa1db06137056b3255d630ad64c2ed8318c5384312a5cd1914514a2544646b9612624ac4a9732845b49b9211451428c93126ab282ca50a5a9489692b0b12448511225e25e949311a44645d152306ab82ad2f2964c48ca7625212f28a52d795949897a998568af08d12d0632bcad0d258caa92b52c9489510a25a5896612931e578ad9315342bd5510215e8c829c8d0f62ac5b448a6a1561383908b08f2cc3d85748d2ac56896262be84684b2052d16116b2662b4549354c4bd3a412a2827492f4b45e896a6612aa89a66a820c4395537ca58b11663045d89105994a5692129e738e1)
(k 9 28 0xe903a4284851515fc9a9af3a49fa5a6a8b30e92a4528c116d2f495959296538b528a2e48e8e709f3253312509292648cc112a52448c5595a4c45a9ae13329caa96f15a0d54b4a78df2de5983549515a53d6513528ead8999422e48e82b4468569725b53729214d25a56a566b82563548eafe234938bd2b6968c93a417937c23cad023a4e60859a6a25aaa9ce34c9c8a114e2d45e8e112d12d2b425a4aa6a6a85841429c8952825b47f26a25aa492f4dcd70d747474aa212f3541a5330d55142dc52a5a30c25a599ce4d46989996a474708e9464b1005b13c8126a4184a96605b4b46b86907f25a598c62c635c7b3545c8a112627c5586a9191426f8558ad51c12f15a469470991fd371aa4646f9621aa25e2d89314251c539862dc5e8ac94b12b2c44392139c29629614e3f8d22b44f852a5e26229cbd1ae6a8931422e473a66172648e12ec024d2f23cc91421fc589ce3a45285d97a29c06f20c969621fc08d2252d2ba5348c898a6a7485894a1d44d8bb15326a2cc4d4bf9332d61354b429eae9422bd513a45e8548b4a6a154b10b10b14b4a529c4cc7484b4a7524598bb484978c91492dcd51c21551126a9a694856824c4d9be25a56896a625e45999229c9a856a3223a9b8e713723c14a11929a969575644c5212b49793530c15a908bb2da4ec9993707515a225312520fe2542cc9996352c2b521252968484978d62ed4d18b1669a8989551211715252d0b1aaa242a69352625b5292442bcc9354d1))))
(br 140
(br 118
(k 0 0 0x0)
(br 106
(k 9 20 0x9ea6a4b5330b14bca689e8b154c26e9e97d2a629ea68235654b4c5093afa27aac92d12f24d5119914f30e11a23c57a5a9a8a10af6144f49aaf62c4499714a44d49ea422923a42ce74a664844a53d023d8f29a4f4bf94f4ecb11292ac5544a4a730c16630d290de29d630588ab1869992913658d2f20c09eafe2aa56d27106949632964cc4fcc31c25393b25e0932844f4b195f0c6554b115e29ccb13d2527493e2be4bc1ecaf01284d1744a89907b12c408391fc1fc4a8c22be5394507d28a04b4b44d0a732cb114b1624c49082959909e3a469a5e162538b7534928a682a9594bc618ac899afa9d89796e14e0fa978fe9e8658a71862dc529121a24fcaf9530d12b69d8a529e26e09a55a5e2dc53925314ad14d1491a29489f16e1d2344928ad0ad6052f13f0ada7e9789498a2862cc4f88f12aa484a92f3453b09292618a5d43158f16a30c4f95f1d29d89f89525e6884694d0b31a24bc749261669e8ad96f1862b6a292f1dc27aa59330ce1b56561c1e468a929a84094d2762660f29face5fca793f12e2ad3b2424f55916227c2b2568e94bc345490d129294824d2f2944946196e0ee2345ccd10a71a2618b14d52d0bc8b2292358b332cbb)
(k 8 24 0x182314979562144a84a8b282952f2ad2d18a27e9e95a0ba4745293d26a9b9a226e246629353a49380a13049fa3a12c978aea6a58c5d9552ae27ca525a718182529c692824e5fcb19554bce3049cb138c928419374bc568b317e08f182494294bf13e7185fa6e2b459a7655d1d27a31427e568a72ac1629392530c958e92d40874fc4f51d25629c4a5272d49a92d13e13315549c5449589fa4e5a9650a892a0da8814ac9985dabaa8847a465a9654bc31629d3f4f49a8e3474a7893a5a5899623a6594312a1c6938a72c46591d2b650c5389f2c55f0e32a42c5370e32cc4a49d95513e9585896e1c612a589724bc49c2c4b930c568bf1563a4629be02b69d962224a9897a9a59d512b224c544bb4ac5293523a5bc05357d2b1564ec62a6604693332c2b66f90a3149b8c325e1f4969624952939c1627484d4e923a26c5389ba6623a2c4a9254938a516a0df48c9597238c304d10589065c45b98a678e1)))
(br 142
(k 9 28 0x2dd2532c1821ce9e92504a92648ca732c52a564c46484bcc94a4554ad17e3844e41423252b24e948b515a4c49e8ab35c2464acd73a424e2f224c97a563a44ad292a26b8958e92cc49c7497e2dc618bd052a5e2669b8b317a69943192384054ca18ad0da3f9351a64c8690bc95aac8a95540498aa27c32932aa8ad2849e8265550a151c9e8a92d474a5615a4f5232ca1d215aa3a666596228e097932658a70a94bccb13629c328ad2d45289f0931f52b0b12cc26a5897e2dc48d2518639c988df1d2324709760931ce1472c4c48991522849285555d2824fcb15e4929891525685a5553042c53d26611a2c49314e09f95a5893e959962ac5284a4e7324618e11d2448a393718657c9d8a125e11a5684f4a1058a6e1d49e8c916a568648df4c41f4568c94943248948c50c5a92512f2f52738c047a86564b184d13317c499ce1ac4684492a2cc4d8a7304618499920b288708f14e3a9862d44aa6228e5589ba76294ab9272b41565f89337cd11271592f45385ea724944a92325655c9b85484288906b2552b106058a6e594a923c4dd4313d29c27a4ac448bb4dc4f8a1044a6e4aca9162919d21422d4d112717aa38a51ce678ed)
(br 118
(k 0 0 0x0)
(br 103
(k 8 23 0x10e4f490830d5b2662729ba4e14f1be0df29c224830c11be9ea8e1beb18174df2ec58c2ca27d5727a9a86f97613623ca528e2f41dc4189b50c9509e94d3052b2e443a462c427629a9584aca914e9292d0a909308522ca748c4ac549322548d2b225612a4cc24d2b15e15e9e91a24626e4a8999574aca925a9a80ce3a92b2343e8b2952214a11590954cca682153748c539620af12a504428a10d2958418a112a918a73040ee4f4cb94f48c9686b0a3845a824fc4c9332e42bc5f13513e234578971421fc83145142a784192a95891899a56246a793750c544a293926a53c2352d2b6246544b69431524b424d974dca72f4e9028e5345c8b1a92d492b08f5e44a82d1432561e56d2c48308316455ca53045e8478ea0bd1d4df16e9193912d19cc50419590b11591d4438c54e41d441a7a938672c65549289f38c738e1)
(br 144
(k 9 26 0x12b12b24e50c5e9724a419604a942a39432f43f99650c939451be5695b4ac30a35d2d4cc97816135c6f94515250d474ad232924d41fd372c412925451ca197a9593516e4cd3d127494988c30949334ac978630ca2e4e70569c64949699227a748e112d09915a9892f14a30cd10534ad12f252959ae37ca193d0a394a4bcb2887494718b717a39c7098a0331d229c50a5a25aa192b26e54c5553505dab6b792f19653c9289314329a0ad2ec92ab653c4f95315516931a568d71d297892b423a8398ad839a5a4bcbb13e32ca7af212d13f296294ad17629aa489fa6215a938969921769a9a249429ce95940ea1a42caaa2ec6489917a27e748cb1845041d85f12f4949b99117325a2bc2e649cd116e4dca782f55b25a978f212f69d6f5642b23c815f4dd791e492a5e1791a23c92529a4c449166b28a6ad26242f43449295e1ccb995211a2a45da6a6282f29b8f225a5346b89f14e4d55b2925885885494e52449ce918a3253d0e91352ca1315cc688e95344f8b188d17426aa693f13e49d8124c1a458a9225e50c9a8fa4f45685546295a1f44684994907d29c5885398aa68aaae625e92853a7a5082ca5e4c52ba4d441a5e0ba748a713e5e8b294d2b25045652f0ea2c4a789b025eb598f1e57928662862b2e6241e4a196e27c3a53532a4f52d09a97a65a6617a30c29c4f89325424e2e258d3d1594aca72845b92f09e92b24e4cc97942658398ab12715226ca109f1fc978b713514e1169392625e49ccb04f87329c9e8fa12a32cbb5544bcd70bb8a1ac61f52f02597a12a25e999352be49c22d3724c2aca70af0910359225ea5e2869683e8962ac6f14114e142488b215626614237a5e3383a8f6aa8978771522be4bc4d97a244bb0b9a8a29e1ccae9370531269985882c92a4592217a5d96e27e6b84bc9b8a70f62bd9d4acc512d14d12d4bc3a9275545255d1926884f5270af50ce94a4d5)
(br 145
(k 9 28 0x15a29250ce30c31c69894f26e023cdf4f4c91c65c92b04fca538c1f4ad494494d30e32f47084a4c93a416228e02849f179272b794e958b94f4a78509be4bcbd28a4a824c379390965e95d1522c496851132539452664a8ca2dc4f4959d21432f4e312d02552b25e514bd1722dc74a7a13d514e31d416214e9ea565696502ecbd1323a44789329a9596a129074a7e4acbb2ce16ea784cd714bc5396a27c5c8c11c29292732c4946898a0d3256628b54d428e1511ed2503ea8e4a4478a71251bc1ed3731451c6329412504696d49529147584a5304a4893972499312ca11a9e89284bcad51c9e92910a3a44995600f29298a26429cb91ec29d290c652854c629492945c89913e4996527a3f814a56a4a4f49893725e2e4af9761393044c856a8a4d44f44e45a89903ea7abcabe0bca8e2d55f26e5349f9455b4699354ac51c65a9e25e2b4a78c128a4d5510ad13718a594a88fe34d4912d0c54e465a520a724e2a89ba7e14ea492b08d34ce92c4494c908d13f3145093113e24a5693d0992c49c8c938cd7)
(br 146
(k 8 22 0x558a534c6f82a6b0993166a392627c9e96549c314ab052a4e9d852a6e04e44e52927e60894a5e2149329429c9927a958c91766b8b7051c9fa664acb515a4bccb18611a0932cc24cb70932bcc903e9363a8ab14a2fc5087f15a2e453cbb2764dc6092739c32424e52a5e1bc3d89f13216a5b9371864ec629c63842766584ecb31762b47092d196998156a88992b432c9b0fe2846ba5e27a0c3266568911a649d2f1c22846b8ea2664eca98a113d0509264ed3332c24c619532825991204ca5e25ea49572b49d89b13e4d449ab611a28a9e86d0fa5341569e9660ab24c24cc6aa26ba5226a09354d2909a9122a42ad294ec1129a9292dc2dc4981e4b4ae22049a857a52488489522c64fd4109334c958ab4bcc507089fa522b55329cd5)
(br 106
(k 9 22 0xb14fc99811c508b14f49a834aaaa899635d2f09a84f9769e89e9354cc61a560b31330894f4b1176659354b4ad8e92620ad26224d3f2a6156a48af0ea688959531863a49894e19227c958bb14e0bb3455913632c508324d128a27c958bb0fa978978cb1425b49a8952241733449aa5a32c508658d12a653ca2933142ae8688fa2ed2d142968d61f45755112d32cc69412a64ad2f29a25e5eaaa26a4bca68c94c4234448a11e412eaa8cb2c4091256449964b43f8659622ec539430bb2cc619310fa9e85d9ae3a52913b1294b43186f2ce2c4256aa8bb24c558e92964f45b825a4fc9b9a25345e95325694a5e628c912629c97b1a6844b453aa21844b48929a08b4cd452824d4b782b459cc92661d4c496929a524d12a2b28e9056aaa5343589f1ae4aca08e11d24bd310b286195a1d4649a25155b064c708a69d2538a14c49793b25a9e89e8a88cb59cad8aa895a7a968568e94fc3a5530914d44b5491354ccb117309f8690914b55905ea62b4859554162349ae15256849a5625a2b249849a7a2cca29332a62829a8f22d22b48913325a4f4e931414e5c49f1962cc6289e9ae1335fc5ba62262525530629752445d453453cbd2442f52f22c1e49f17535c09f254a7166314978d7304a893d25aaa84b4c51334ec5593127a156538c304a93d1865393e32c59a6a18a2d625a4a94e61453d7b1355c46189d96a2ae504b592614e4f8a19732842853f0c7926564b116b16614e3795918aa99d225a35cc90a6922324d14a527)
(k 9 30 0x13d3445a8bd1d22ec9ba5e4ec266738ad29a16e5445054915a2944bd6726634c9f9622f4658bb28e968a726a0b30872f4284930b52a44b49913e08724c5a8bd0934b49aa6617a5684ecdf13e29297808e4a8a116a5053d00b24a8651fca0aaa2d42a29688d2862d4a10354d5471473a41ccdf2f417aa3a662aa27627d2d11a4bcad03f08f10614c7516a0832343f90e739620142a392a498498f62b4a197a53996958e103a52d14a52c9e8bb0e234c4da564fcad93735c3853105ea6250c9d8a516a4d49692f38c32c28626d532aa23c9c88d27e5d4aa93d32c9c858a5e37ca08af1430cb2864a86b136554b54ac2a6a784cca79964e44da5637cb339c5284d4a187713637c388bb1929597a17a538a18fa05e53f1a65e8a710a23c59a7a37c529420bd1be34c52a565f8c3027a6993f276588ab14a4dc951426b8e11c64c44f46b9d23452912b15516a234508be92a588a096e296a18b9a5a060a5e0a99129496e739472662e4c914112d4a53d26230c24cd70b53a4708204e71866886b8e72942a213352547276266978c32c4a192b16a4dc9e8e926209f2c46f8a50954ec9b8ab16e324978e727a3a52d1ae5685886f8ad04a95a969a25384d4032af21349f9321265394129a12a609622d4b7a561d29994532c9b92912937c988e11ce4f4bd09c8c91324ec528a129a2f43d8b716a569c6938969391ce294479371624ac55cd71be2dc5e8e91c6384c5))))))))))))
(br 115
(br 109
(k 9 19 0x10615b2fcae94f1969f9510df5146f89b17653c65a7e574a594550c9898a2445c8534928495431392629497a698a518a4bc568b12968f85e8a524a4d42e4929474fc98898a9602245d26c3d972126478274a5047a965ea4a37d1704fca350c13a8b9474945e9621be6285c85e892aa6474b19434c458d3f4bc71a42051a3e27d4318a4e4978d34cc0ad20cdf28a5dc9896912247c5ca561470494bd4ac9ca7e4d465899ab62942664a543272504224a34dd191372564a432d250cb61447a5e17a2945b85f0f69084ccad4c42b54d0a10a11625689f84394a4c54109c8b950456aca24a5355f08c95aa98a08a085ea725355b25629aa996e1622829f856aa62965e93125694824c6b11e29a11628c3f9864488cb0a0755346d0c362c2dc6186e0a55344b0519123d80fa4794a28c731394c52f47c0b92bc12644a4a2944093123c07b50c4d8a19022c4532c608126cc312913f2c48314a56810a2954323ca30a329665a2e728c9)
(br 139
(br 144
(br 113
(k 9 17 0xc59164cc2051b11b24c0e625c6b15323c458935ac5b454840aa650c2e428c9b0b92a413662a6e384b6aaa3a96b146aa8b51622841d41d4a918a23d1b13a26c9d8ce5646582342a4bd54414697ac6146588b188f94f2a4c113613b3051908f26626c9da4e38446cc502a48d46c4b84b88d9826288b2321464d8cb1c212608a46adaaa9061755546593b1823842e46090e1723a46088b1363856308d08d2e4748c11c2b5846cb911b3a4589250a1a366085893724a5ac8b0b51ac5549b1964984bc28c6f58c4d82f91e2aa2a51b24a5e83a56b1421d412c378b125a574b91823842d42c68d8852e4458ba9461724d8e9196498378e11523042692d1262143a84121d712442f45c8bf09285cb065951b62c46c16a9288217c8f017d1b286209d20712a45c9460a93a455450c9d97d5fc8f04113a2c4890bd17e3889b142ba87489d9552f48c96310a384830a34cc1f45e88d07b17414c8111e628629964f8a18e117a0c316aa18e118a42827cb924a2d4628f612c1ec16abe96d1622f53f14663c2e42e4a327ccb85197e8d8469965d86091b1423a4236aa8c10c14dcc524e17a4dcaa93d1d253d6d1c2182136274b28459829b860b6a68c4dd910c14bc4796d2d42aab192925a2aa979332a20bb46c74a7e4f49382ec4fc3dafe8d8a325e3a4b08ae96127c304bf50c4ed4f2e51d)
(k 8 19 0x518df0a32865289d92e1ecbb0708a114a3a408e518df26c27e419620a51ac9491ea18b092f097182a1a3e4dcc30a10831c29e8c513d1764f45d87b50cb91435cc488a9070a7a6293660ca89292ca0c5162988c10df26255c4d8af27652d3d07b5a4a892927e5f93746c1725d89d0d624c6196605985a8e14fc549761725891a0bb2cd5d02ccbb1065ca7e27c748e15445293a091544ae8e9162b482aa589272965c5513042ed6f02aaa88bb235492b204f92225c5296f634b685516a5c8a918205f14b33a30551059b1a45aaa5b4a085c96a2a49d3140b32869f9552e4748e517328654cb518d2c462850c628e94fc599552744fd4f1272d2b6a5233427c2c450c3593e12627c58aaa2365d96f0598f6a58a19d29fa7a6584c51b0a91ca6585c9762ccaa8bd2c647533))
(br 141
(br 113
(k 9 23 0x5d8ad12e2625f85eaba294588e91723044dc2f4ad564bd20c1483a57d1342454d09f2aa2c66284989f3a470aba2aa2f94502b5511265d5631c43a571196988c12a4b483e8891362ec24e3c95a1ac5888f2d457425c55423c5696a4885a97660428d454c4b48c152426e0e9574708b511a5484f88f6342b4ae9229882c462a62a69690b15146090a11a11e0915ccbb95b322378a295b61caf96963c5b4a90bf13e0f22d4aa97a1224985a9553a4708c51420419465e92f18a21545152be8244b51422ea3683c85c96a5687d2052913a1d2047aea2b4bf3222b67485d95d564b50b295a608609695e417a2d55917e305450910e92d428cbb4a52518315f2aa2be554b90f2a889790a102284c51c2142ac85d8194bb0911512944589d126938a111e5f8939374bc26e978adaea5a49290a25cb51d21592863f8e12a211e9784988f0850c29784f13b5447498a15f4bd2712525c4bc7094617f31450c92a4e384bf3051d1270af869cc10ad15b1bc9116b0dd79186a49721f4d799d1b31820ad4bca913e5d4ac85c9462b24d88d0bf13e58aaa09b5e435a4a1595ec8f2620bf1862ba2a4ad4dc6089726655c55caea9217f55d273a4708478e9054aaa978938a509b30d5f0b11d24f83d8a51622a44989f2fc1222625697e26cbb0939333a4972d52d)
(k 9 19 0x1125c8b114225cad823c50c4997e11e518a92c44d82b25f906314c14c4a8949057a3a13e3345cc4a8850fe4995309f093474b552cc084f95239466a864d85798204794a24c66a861ac5889f28c10c56c632ac54411a1551ed2914a102609264893113a24e608b1a5a4a49309492d3021f49314c50ca927c0609931755b0c149c930b52a51d049d63304a99562e624c58c854cc27a2aa5452d12d4a498898982ad88e8c150c549465f9a208f4c46089b4ac0a8a6a26ab893e55450d1d096a3a519a258c618478a31569986896220c5da6e12924c4786b10227462d331ca4f44cc4899a15529426c4f92f2a4244bb12f5e4559292b26284993311a4f45588314627c5d85a98a4485d8a198a20c518c6a663946695a16a16a52819cb54ac568bb03296a244548ad2246696228628c29421c4d9294fd830529291ad970a317724ea18a18cd3144ad530974a4bb0a6aa22a25489f93a5146692608750cc593714319a95a665c84d49330654ca189b8cba7a318589520b15dc4fc4b85721c52c5f31439421d2b4cc1512c49349cc132c748e1))
(br 155
(k 5 13 0x1968c8b92ec29695a523a4df14a3046793f1c630c98933)
(br 111
(k 6 15 0x9b0810b125e4f4b916a599a1102948549192ac52a561621429488313616a548b32923341768c89b2764ac2c4949022962565d8ad4d452972618588c51662fd4115126a334938a5945314b793f252658e9)
(br 143
(k 5 12 0x304528d6494a31366189d97623c9584ad4d2863042ed192b4e525a1313952f0518c92627288ea5e4b533)
(br 114
(k 7 16 0xbb186419415345c89b192284478959a23848c82149b129324418bb2321466189584198656828cbb12224c30d251369884d8f6133344928832322b48f1c2a186882b4c346450d332624ac5fcab17e6084ac60856a324192909d50c998b91461ad2f0aea6629e14a26c73244bf85a8ad08c92226c3c94a224668bb50ccb)
(br 147
(br 102
(k 5 9 0x3448c97325650d3316265851ab60cb4cc4493d23c678e3)
(br 150
(k 7 16 0xa30a35c49a97d0ad38cb593b0519c62c44797233ca58ab18a2820b3146588ad11e6485a8ad38c2d4bb1c2928ad8588ad2f6948be931162474e317617d38cb58bb2e4a592b276256688c55342742c62b48e9c6274bf29638ca51263249a94b29a306958ab2c432495a7a1a2b58589790ea1629e89d5840870b324c2b4a515d1f55b2a623c2953b38c9e94b1569785598a608c582c48b0ad182a7af65e4358bd98b1ec53d4b08b544b592b27a314e9)
(k 9 22 0x1a21a2ba93117246458a4a31411a929921291c6649d219238cbd05e8a5162324e32665aca58ab18a3a49da5e1751bc409c6be8a518a2cc9a8ab2d652c9d9192563a4ad05c895162a589fa5e5d4368a50e915a2c43a56d14b4bcc52de2eccb14b2665e49497f0f22964ccb92b64ec9585d92538c1292cc8c90a24a718cf32438cbd1c2345450a34bc929c63144653317e4aca5899813c439226299624a9e85c82e4cb5452914b3443444fccb15a4757509ea6a4a4658a52bab48518d10b332c979622664644f93d23a4a4b48196a89664f48e88113e628a11462bc569d20bb49428d2f2824cc559292563a4bd1c24e864816cc91431929493128c38cad26a08f52c5f895a66314cb0cb2324cc719d2474a904f89e84e93e478e30af324136478e2928bb0e34a44cc7b02252932415b4bc98846a4a5a4ae8a15f4a08cf31e7195a17b24ca894b2565ac9993d192748294910e925e1022a2a48d62caa298a29e15f29224ca6a96488574a4b784589d4cc4cc4fd432ec0d6a58b32b4cb0a1892a5e5a4a693310a7193b256504688e1474b51330d22e69e8ae93d0fa40827c6597e528e11922b45e8a88932aa5bc9a87d35a1169e95b0b4a7a92865a622f4b1093095a9a6b4ae9628c8988979331332c4cb2ba62863ca5851a82689331d2464ae9694740bf14a4757b2a2514a494f27a4947b15a32431652464a3223a5fc9faf653c5bcbc8c9494a88bfa8a4f48b08b25e594999451922b422d1d04e9163d95127a258a88524568833161f450a5e5a4ba93307b0b934e97a868e94d08b2ea5341ed43494544b4a7a324a2ab615a20c9e8b48814753b38cc1)))
(k 6 19 0x8ca5611e28c92a6253c74827aa181ed8b4cd3f091176ba84cc9f2564f8c395250ca79261d44d8ad1563c853d432c406e60d3f0974cc9d32c3444952b56c678e3334a88c1))))))))
(br 142
(br 111
(k 5 10 0x5d8b9166252204464515445c5291025c8419194c51f0c532c748e1)
(br 114
(k 6 21 0x1962dc6295b0c946c409592821e49c9290cb4645e92108c9961fc5591f2b62dc32cb3236314c116b11626c978ab23650864a7630c5d8464c94ac7088c9251822dcb9)
(br 141
(br 144
(k 6 23 0x708cb30444849a7e2a4bb931314b52ba1bc418a32d615f50c62d3f2da043ab2af8af4acb09552629982d47092251c518659823a48b1330b527e608bb35e4c4b49772d69e8e32521f42444495d2b22ac9e9da2845e8c3)
(k 9 25 0x15d13f1122a411e948b91125192208d2449b0bf2a55118929a9b85499608f07b2fd5119611a14a4e8a895251aea17e15249c2a4bf5442a53711e3c9a21a20d112a5c95b14a4bc9d1521e4989293b42e4ad2d2133544978bf0f213f345492624a4c517a3a4428e10718a48a94a5511c26484dc979c652c5484bd5112a524409614a426c26d7534422d311562ec3441a24a92f2dc989611722155d1c20d6112438bf12a12a99821c6309724c4dc9e8632aaba97229a2456313124e4f4d11310da2fc4494b13f4f4978c50c62aca932c176a89331563b49897525230c7195a05293617e1375745124c11ea68bf2a45349893718cd1028926998bb18638cb48f65a818a1e85128626ec8a66274163524c52d424c2babf92717260c5497e292b18630b19262e54309532c07a32c549515f42247928cd1186324708e90b728657c979352764fc939c62921e4708e907902c96aa5aa20b554591151284aa9691929e98203f8af24e27c9b0a526247813ea18b51acb19331521564989d2fcd115d3b47185a85184997e534d14a43447696e0f61e4a598a2b4604850126a48a8a862a29897e688a1a8e0a92fc9d10630c719822ec748e14b41375249798a4d4b88ae83c82986b50c9ba9611e1021dc52a6e1aca30ab05496326c531822bc9d8a681ec288ab64caf0b9304b19264cc26cb193b28c64c5193549cbf098a6e659a2050a6e689432669e8b289d0439831566596317e4bc578c32769984c53327abc951062996a395b192b381acb394d56cbb8bf0c95a43da5216a23c3e8c30bd51c5a4c393e2fc96870a6e2b2af899a5e49c579c601454b0d64f460850c5c9825f92660c658af9464ecd10bf29a4ec6089e8c532cb51431469492518638d3f1491c64fc7493d2c2494ad87093f2b62847495d4dcb39761431c64392f13128c2a53d3b539))
(k 9 26 0x4bc2f4e902e49d32c32cd128204ea66658b71da4ec558e314228d2117a384948e90bd18a4cc5b8ad25632c38ce91c28c88c8cb1d24a4a08e12152704cc76a4e658938e32de4f4ad93b232748e1192b482ba1f53728cb188fa82688a928638c998e10f6214569190b932c524b593528e32c5d9431c62f4708659521463c87b10a2b432d192fc32d2f1331562847193b1c22f5211d293a7225e1c613a99822c9993931450ced32c508468b72ae2544e8a68bf2922bead8b72669292b344146688c52a40a52442cca91da65a422324945592b2f470a4e3255101264494309fa86242998d24bc18ab48b48a1a922929faa251ca6a9614b3142423143f94715aa8a863b421d332e431450cbf25e549964ec9c8a125214d0892dc9326632cd11c238d272d418b524ad851a6e2a4274274bf25e684535992768c85994327a384749472e2ba852ca69570752ccbf25e53ca1aa20aea82614bd9a22c2b893f24a50c71a3e0932fc9b8a90bf10e3a45594f2828c93b14952ca898a1d217e92ad2056d2f12f574e313e2f4c189517e2ad192825a4748934cc2cc9e9191062d62cc4dca394964cbf29e23eb182e2524a393564cc19632325f883146ad8af91f18a9d868a6650c7492f1c69c82cd7f2be4fc8f8950b3544ae8a0aea5a4a5a5648428632e24c3f94152cc53220b950d2f14351c4a97517e28c6141262989c8c22d54f1214dc92862a3209357490a869999693982017260d1f052b06a4822d834dca305c9462a28f9470f223d634e44a94b058ca5ac22e4519752d65f9570bf1575455b11f1492fd390a34dcc12324ec958bb1c693933070a4ea192f1d22b52d))))
(br 143
(br 140
(k 9 23 0x284cd19a5e98649c968e528ca988b2560a08acaba1569a961334b11165693925e0c504b82b8be619432c4448274b12ec4bc831465e8cd37c7689d8bd176314768668bf18a3b4ab2a42c49482583d89699e1c89496e1432f47293b15a2e85b962204c326a29449867a8254c7697204a88511a2ec948c5156958419866f8ad1ca54c7696627230cb093f2629985094d17a19130ca68972b6186ae96237c978812521467687694d2d230cb914a8d8c109512f12a5e89b095025c4d4bcbd15d184ad0ad17a5c84bd650c12e44e4ad05e95aa88b75042945594d01b4ad1221165f45b9064cd2f13e11b54c2b47756423660a422669c97a4485c99e06b5345c926153141534ad09146c504a394d2942f4a93b4729a6090946a092f1da30c4bd330870ae9724f95511a0f609d2148314a6194d0a609f106ae8c193b4847d15d22c48828e9089d11623d5d0c32ec5642ea662dc9397a5e4162244a93b51b02142748314627c48a3623690972968bd80b151c2e887242618612e65ec4890622c0bd49c61a8e4cc43aba8d82365355d28e3e85e9162762845e94d12622cc358c33982718e1)
(br 141
(k 9 27 0xb94e4ad9292a25c4508b12d2294608a88c1186494be8bd05c88b1862454d19a2f46bc5cd4d30e2f420c4d47115231a5453316eb59c628e3347194b27656438cbd49433432e5fa662e5351522dc3e9712f226a6185acc359c93a9a498e54e44cc2086d2d42f42a4c31ca2d52909a8c112525c932a22c5451294f460cc3979122044a725356714a978c10c32529aa5a648126224719623145b99a4e4548e516a26a9d8a52a63b4979291829887683b5592a29693f0910b191a54c24469139294c19434b43a8ed27aa68146b39624e429a5182f89558ca517f24aa993f04989b12a548c116a2445ccb1a722057113918276a6207509d8ae5285f06522428c5f93d1ed510bf314a18d7833a7217e62ab226e3043c84f912146488cd4c5350a908929a428548ea05f23452c5185d2241ec8129a9c85196309a85493958c7b2fc9d9270be0d6448558b72549104894627ca989c99313e28ca99269f84684896a15228c17e46935245694c52934408921c5ea7e0c326658d3528e1d5a1043a7ec989fb0a60cb88ab2be0df4fcc28ab14627e4b85f4ec2249d89dab2142af9534c47692f2521ecb48a5182908e10949521ac938a38544b888122490a525c82425ca8e2ba2d53913e2445694a18129a5c8618b94e45355d1fc2764482789107b1e426c56912ae81747f4e42b4534292e42e4448ab2a63584a8b91422941745c8ad12a4d8b71463084d89d9120782444491e2dc5184607b27c254b70dc272508b912c48420c890892b4508a330c13c4c4792a454d272f462c28d3b2722e24a52734429a9e847a5e484255712b22b426e9d89503f92a1ad4724e2b4bd15917a40982324122b89390ad1395c4bd0ad304245553b4d3)
(br 111
(k 4 14 0x50c9492f0f252c59931102224508a916254c9d92b)
(br 96
(k 8 23 0x9d3449886b04f172b08c9a725354106b244649260a589d2046294d162a096620c2829c8a513916e64820d352cc21c3aa62192a58bd22c3d84f53929a16e9a95638411ca59c6135504a594d4cc4d53b13d2629592128693816a27c9515a12a286a384a84aaba40a8212e2d2508b94847f05aae22762761ec5597a12a5052150c8909524c282564932c62b6aa89f15a06b504929471fc27c56a760a192515a4a8fe28c1d49323ca51412761fc499470a3295390ae8892545a4968a9a7a528569552722254109328d4d0505332b4a188f0a5266909da324d300911b4af93315a4e4a515b2f46b13915a9d816eae87b10251cbd26624ca990632451c569da6998b2d61865585596652c7192b4bc544e5)
(br 91
(k 8 27 0x9c99219a68866a6238494856d2926a13624c71a7225a4e424452d2d6dcd089e882584c59a213e245750a7935325450a30822c4a90c92563849894b1625d4b08e32d46694349c4e8a989305593b54cac8a31723254d0ea0baa7612aa18c95747f1535845d4b886b0ea5649e9a21a29c85bc64d8b1634ecafa9a5ed6734c7285d84ec1722d5272256934c718b30b95acb09314840d32549394b09f28c669a21dca38b30b52b44194513a4a86b27228ca593f1ca5053b0b8a76394688ed26a5049fa8617b254519391ca9486998634262c0aea08cd09b20c89324334688a89664fcac89da624a4b102d5274ed2117638471a4a169344b0959142384908b90d14e4c5018622c7f08e64c17a419129d8530d6698ab0d32cca595b1c64ad2f)
(k 9 23 0x19a64c9f868a864cc224344c91664e40fcb92864cc9d8e31562ec70a4e142908e50891921a25c9390b15d49894b27650c419331c238c324cd242394294286a397a13d51cb9272394649a64782945e85aa762425c9a62145f8459622cc708ab26638c334c91763384e43b2e49b1263b45a8cda8e488831365ec598ed22c729a662c2d56b13b28e548a196213b34cc923cad94b1434ac718ab4bc28e14334d2f05a92f125224769a627d3b25638c564d123ca593f18a1a696899a4e394708f60c3045a4e166728cf4e4c90fa0cd2849b8a5172908ed0938e52ce648b91661ec55a664bc9881f45c8a94e4aa89304497212694824cb94bc751da1432f44492227c2ccc91ca69850d211522e4bb1c626a25a2a4468ab2c2669310b94a42954d0a91562fc9a8b919a1a4769222b6648ba9a6688988b32e61629b8baab6059a5a56cc954ca586499a19aa189ca764fc618e30c94cc948688c934c5d9211ca9294619a1351c626ccd2e2564a2951041a5a38d3911a2a4c924a4a44e41414b454844aa6518519414a422ce30e326ca19922ac4a4bb2569392f1ca14d4bc564b494107f30cc1852892ab2254285691469d85f52f12a3a97a1422e42f489146b389285ea5e998ac8284834e4938b933c1291529d94d59cb51ca07284a9251847f25a49ca50bd25e2941ca52a9a0eaa186183091649c6b156448b354c4ec0c22523c9061362ba72252a69273244bc5044aa7654c13b2447b1025644e4a950c0b6448a08e2a684589129a2a44ed2f1e4ed34c0a994a51d2f2662d4d31524e4b292b2d65649a8b102f450489294508b534c598bb2964d47192b2b22a54d0a2a5e495294c4ad))))))
(br 141
(br 111
(k 0 0 0x0)
(br 152
(k 9 30 0x1a233417e3084d12a688892a2a68ad19a4847491a1062fd3d08d1522845a9211d22b4608d21a2998a4939182284549211d2628bb0a915b0cd2a4908488a92fc9288314630c5da6a4bc748ea59419a5349c9a24bc748c15641161a25191e20c5f96209f4ec57cab0b52fc9c9273442fc62a6e0d26089cab23954d05355f1394dca989bace2444e448a86688e56b43445fb4213713eac8ad1caca817eb18e5535890a30d12c6a68ad5f450c51827c3a93f1ec558a32fc4a93b15a4849b0c118a1dc2a4bf15a2253517613e2fc5a9625c4b292f2944d52b03693d18a2fc9f93736618a5688d1ca0c262457cc5334c5858b4a18317c438e52c62ac66a86998334910510d26282948d2c40cd14455abe314a592f17e19a589521434ad3d2d43343689e9820ea9c86691a5a4aa8aa8462d4d10b534ccb0b12f4708709c61632562ec9e8959552c6a689f2d45086d2a21270a92fc9f05197e23c3692232cd10c696a514ad04a9523e8e91c22967285d45a912314588bb2f5290c10b525e28c3699618216a65a7258c4a8608b70ab2bcc1844ace5649e8a512a6884898a1a21222bd392aa4a4750934ac1566090616a5d85d92b106594a29212c43044897a7685d8748e5176122668bd4cc7094d276544948a2828a3eaba748aea9a17a3688d10a2a24ed2d2f2384529c616514d56c9b8fa2ac348bd2a629419aaf8548e50da2b496ab22f49493b2a69997f314242589393b519)
(br 96
(br 140
(k 8 22 0x32ca924c9c8971390c22e8850fa142648ad4cc5e8e129a05d15a458a6a4a26a61838452aba2a53312f4b451c7d17a58899a7613915210e18d5d156658e127426621ccb1266283e8c509d1c2479222e4548a114a24a5b85b04795d2445489714a3e89292624a3d8cb51c147574488711f5632aa10e2c45289d17a2a53314d050a4e2fc708478bf0acaa8cb18aae86110a25c8b0578a30f621c13a43b0211e5ea6624c4cc6f12e1c24592703eaaa4dc9381424983615e49c5e8ba32c70a8e29a24e5e8e117e24d6305fcaf17ea393f25e37817d3f17e12207a5e95e0c6408e122d5d0b1242242b28bd1c2929060e10970ba24cb10973a457427a9a21c0fa57a421622a4650a92f41650ba588e151c4387f27483172618a68bd324e3)
(k 9 36 0x9f8628874ac7295d2aa58d331da584ad84ad771ca67cc59634f459cafa920c258d3308a14c3785f296514a4b021f44584396a214b595d14d3b53709999656cb094954c578628a29da4f5270b124e314196a492b2aa9983c9c65149ea8e30c32c9e8699da2aa7195b0a94acb08c5a9249ca68af18697876a761272ce6593713350c489a22f4648e11d205689129a6294715f10e34c2944f92f2c662a662ee17cd108722c9399607d25e439c60f215225e7190e2dced1861a6648e10b51c622c558c31d2274bd4e424eaa876a6e4bc5a4b11c61da38d3912651c1da7193d0ed2c4629160b12e254c8b5242fa15ab298a24e588aa9da1624ad5d17a5b43b54d27a5a893a8a4ecb584396327257cad95515f4ac51d492a62f45f53d15e4bc7693b4cc618d154414d0a34dca19a24ec565331865289c9da38c978e91621263a4c94b42864dcb897d29214aa69a238c3b88317e4ac24e34ce33245e8a3962385250b518a18a1e84acb525c5485a95f4e44287514a38424420d2b15221462875272768a392f1f45e93b25a9080fa498a909c92632c6d095996aea660931d45b8a114a2144bcbf95117e649c61969e8494e31125692d17a1567683881f53325a4f49324e2dc769162566286293a24e2a4a4895ad64941f4e32422ac628ed2c40a25f8ab13d0512fc1e4ab20452ced12732c5246593b12c28613e4997e2866582acbf196b185f8cb2542fc91049922a585f9272869c8ea394d10931c657c9f89d30d35))
(br 82
(k 8 24 0x19612627216a6593f2e45f9554cc2444da6e4a95527211e3589e99608f27e16848a765189c93d24a5342ad2d0ea5492d1561564e93b4d4164a694615128e4e4ab244bf09d91e14413a4b5491354e4bf09527a6593e68824454aaa4b4ed04f87557c9d92d1da244e31331165b4548ed0bf244bb0b1a6622c9785c9da9581f87690e27c3a84f8548ea1449d8a33444cc548752442564e97210a28d252c42449695a07b14d19c308a913e1d4d125e21c508b1021d3332c5f92d162488b90f26284ccb509b94327a2a4b53b44f4c50ea4ecbba420cb344e517a38424c27249a661521c43e88526a494be9c60714e43c8d32b4709922662562b4ed17a214574768b90b92a4e30e33242e44ccc94b4275390a115209d4cc768c31425c8ad2725d822ce30a61f49c98a4847082f47095f4cc6192f39519)
(br 75
(br 159
(k 7 14 0x3565198317624cb995b18634c34c9b0e11a62ec5889350c4848c95b20c214a1a325c848485314a585c9464e4708b515a3a4e3256025a6626637aee21c458c19da38468816a998e11da2966289999abb85aa4e4885a93634ccb)
(k 9 32 0x55423c56b1e2ae50d671194ec384c19712ca2aeac85a876a329d88ca5a4e42ec568b550c4ec3fa4e2ae49476a52bf850c6585a92d26aab963252bf93327c13ebf93b25a60c948bf8c946470a8e05f2761726187d0b94942c4ed464a58b557c192a18ed14724e9a85fc9f366948c302148350c7f0498c31561797f1d22846285187b1162ac698c359d2f0ad2863b8a1abe1da18a8c8969923449b12f4ad5b094a864644cc18ab1abe0bb2d48724e6584ccb93b44a4a1076a3271830c76a325884da5e04b4549332c4c308324d2f32e17c4f8e3324708d15344d43b53910649c1f8a68e34e56709e62cac9852e257438d352424a49692752c49d2b1274ec1a27692924e0fc95b5e19638d4704d8c620c619291a66fc9d9271c62f83b55b1a24ec6594714249c208e3256378938e32564787189aa564f86489599638d330fe50c38c69aae2ae49c8c8cb26651c279430be04b32c32d6727c32c7f0ee12128cab92924e30ca187f28e4d866cab9912e658cb393e13e8c9c614730ea192d296286938a18cb55c32d1926628e384b89c611938d2523d8f0719291da196df92d12d60d5712952c9c9970cb2ec60d2b13524cb595b1211923b45da761c60fe5f54313b52c38c932562ec4a476ab6b381fd351254ec4f95d27a50c95a4e1522523855912a48438ce91211d42753d0b524c3f8bb1550d8a8a24c549512428c87f2c438cc52721c232d4b25aa3afe2b63449091912150c50c928a29d23b45a93938c958958a196a544768d123265abebb863c8f08315a4e49286191e718cb14952cad87193e2322ee30ce351c0ed464e31969394325617631455c2b54738c958cb09d9832a26489d1123845e93d18a47816a38d470da3148f0c355c93841a4a9488c8e91c23245e8b11193147f069a764949e9dabf85e89f2722c48c88c8c538c2665a8d132cad8314914ac464ed57d69))
(br 68
(br 93
(k 7 19 0xa1854c21c589331265a8629169f84fca18932d55f32c7495b1c63841c64582f93b0930de4ec874cc3e84fcbd0e32c4a88a111a4a4a696726e4ac70a4a0a138c3f87711a26c959371c26183792915d51c5b89326a3855b464a18b111a24c9b92b2d4728e109e2f45486f0b112a2f47f0e127c508b91d246569)
(br 180
(k 8 23 0x1b47685092d0769223449e92d24a5a8e518a2e45e8c91c2ae836a5265468a523b45e830a6a2c47284f1422525c93d18616a648e11d21920f52515d2560fe769471d24949e8754854b0b515628c578751222b47284d9720715c45a9333241753454324a4f4ed0cb15a1a2768c9172308274b54842dca117a3a5390519221a26289d1422b44a4b915630c2d4488a126628eb88b113925a4dd35324908e91c24283a8a1a522f49594b1d232c648e107496a344929621261266898a12276a4e1262ac244689964ac4189b0cb1d44e85546889d32d290d13145c8c31c2484768e917a548628b115238519)
(k 9 24 0x4f98a2f4708911d25d45693a52c4647696515a5d4a924a4a418a091274e31a238458aba2aaba870a7a162344708e92a4929294fc4646892b24a9f8e11923155d0749525b49a92531a4688c97a1c6568688b118a9e84fc6111630c928d11c24e857c5785489d46457454a5e19242a6627aa214b4fc7089f98a2babb8bd10a28406b274c68a10fa38421c7093b314548c091a5f4b68a194724a25e2793f2765e9c63b51948427ea392b24e09390e5b4ae92508a24c58a7e3b45e9221644a4ae8ed24a568c92d47281254f53f50c958c91a26685c85d4cb1a29489498a18332c8d068a529a894a5651c718628b91a27685b99212724a719331da5e9194e4085494619721d4214e924e52c9c8ed15a2d52d156129284b89391334dc588e30e31422c438d5118a4a5190b94ac4a45452d0a8a669c871ad60931c62bc5aa724b5c91292545c5251391473351932426c26d4315e0b15249c9290fe2bc8f1da688548a485489557c9988f4a42a4b113e38c244c50b53b41845a895344244e532c70a9a2520b94a45e89313a2dca392f27a4d92b18a2c42c51909c90a053122498b10b9494a30fa22c4cc979270fa22d6b0e52844d82bc9b2d44a4ad12f12f4a4c332415e949d21dc9b84a57123276824a4285e9523b43089683d8b74bc2c54710e172518c926aaea322d43253938c27a5789507b2525346688613e318ed1a61365182a49f14c3b53716317c5889a9292c63b9a23855b)))
(br 61
(k 8 20 0xe312a2fd5b29a19a2aa334ed2a4388b39861d5332ee27426c7f0d22f4b48e31763b4b909aa722aa1fc5aa522fc7190207199a9a8a92529f8c51d217a09d5841c496aa271896a5219a13a3c8850fa20c4a9da39456827c6131438c5c80a2a897a4ac309da2fc568768e3334184c52a43345d828cbd0b90fa979c61a64785c92a2a25f8ad1ca314910c51da274728ad17a40871827c619c623c4692b2a4e94644d41724cc518136ae9225e8b287d2a42f4c34642fce92722d4e31da4a4bba4209f151292574a695527a9f894a722042a4a88a193d19a56440a7209f1222e84f8d6948a356c9b09f89ca523a84689aa9a4983593928c1d4691432ac2d48113f25a2bc518b3a5251c2ba3a95f2da604ac89ab66534c5827c5aaceb182191aa1ab65f86982fd4d27e4684692d524409394dc2729a9331334fc929da688e1)
(br 54
(k 8 25 0x19a488ed1ca2f45a84e8bb1da314a915505d90e1d4408b713e4ed3f17a4d410e5aa72494619724b42ee9987d4fd5f10e624b29592760b94fd3505b8cd4fc499da25e4d4c883b4314b711ece92515aa897a0c54cc728bd1da408ab0e35c5190c51c64f4728bd1da0872e44f8ab1262345f87197a39462a32b484bce327a4e4a113517a748ae850a6a1d2a38c097a1c6a885eae2594a98979da5655b0d3126524d104bcb915a30c2e4ed296718bf1ca3a4628b50bf34495a522665ac5685ea764d46348d17e648e10998a92ec11e59caa996498c50cd1ca488314a90b52e5391422f4147284b8a6a64899a5a494235190c92a23945e8b91763148ca520c8a6a648998fa46445848a4a30c574548c32525acbd25a051324b518a718628cd1722aced07516e17e1374e48f27e16a6591a196558af0a93b4729a23854d)
(br 47
(k 8 21 0x23c9494d16e19f27c244b916a13e2dcc904dafe2eaae94d2a45fc9d51c26aa58708ae9333146484796a30d4763c2c4a38a39d2578a58fe1d232cbf07d1c2286554b9042a326284f9d21d25fa6e04e84d4c527c488fa1d24588d0af4cc618489da8c8b51c20b1494c90e11922666288c9722fc65952ab82ba5347692d11a11e9396226c2c4b90b115d3a49d0c51d23c86289d2fd192963845aabe1522d4ad06285c96e718b50e33b4948999a21c6568d31d23841765a95d0962d45b8830fe26c93a86286b985aaba1bc6328e22c20ced09e9552d476aa616216a628ed14c688438ad13e2a421cbb4cc699969f8ab)
(br 40
(k 7 18 0x11a38413e928c7a6a4e44d52f17e648c51511525a4909452f44e8ed0ed05893a32c408e118a1f55d04e98a384850c33a464811e495472744292929a48827462a661924288d0bd22c61aa217b13e4e8a696226d611522344e8e9142428588e924a3249115d5944cc46aa23854508f0a916e30cbd06197a3387117610e428419da3a470a428c81f4928b51da9c92913a244ad01523848f1262ec3c9622dd191721d44e8ed16a2b52d)
(br 26
(k 7 22 0x1511272bea28768c94e4bd24e56caa9492864dc4f8bf1c24cc2d4549624fc748af51c51d210aaa665747692116a4dd2f05686189c8ca34d4d324748ed18a27470a6a272544af93f1da2c4b892124a9d92925a11a2ba5e8851431212f5250f224a1746109d22c3e8a92f230c1f4574b111a13e4284e97a7484589993a628588bb172768e10c332519)
(k 9 26 0xaa94313559c9984794313611e3789f15ea393b09da421045889095e57ca58bf1d29b899a5e1334d42724da862ba4e52f24e15f27cbd13e5ac8307d13c60cc532e634379331da07926c998e924258c61a8e4bc57a6e1922b4588ed13a92b5e35e9494905ea724bc7092956c52c52cbda8e5acb195b0bd27c9998709f12650ca38772964cc4e48f59c5242c64fb420c65249b0410fc2784f8de2c66293324e30d3701e57f4e49092524e3f8af16b24a2d4bf0468e117a3c92526649ca58b11863a55f16b4bc94b261514dc32462862b3e57d391394ec938af069992385352522aa909255dc9f92d18124a3844ccc51d21225c8a105c8bd4cc618c554422c284bd0b12662f4e90e94944ccb90b930c544ed1c24e8ae8e113b28e05d574912f476a4210a12227c4e88d172588e14b43a46187497a3b4a913332519051992176468e103391a5a83245d57429a32c8d2a44e42fc912f43245a4b50c94e4494bd2ba4a4908fa16a2c4ed0a93144e4ad13a4b407d2f4629510e22343a43ea665d4619520bfaca5e8c50bd1222042f47d5742e8e148418623cbd0c09223855d0911529085491aa2851c978a32f46488118a0fa244499792da574299525342a4ed1761524689e0912ec54a5a0c91722ba5e9223b52704699229a628cb1da3845c8c211e2c4388bb27628c1512c4409475745e9d20c24ec468bd2a4618479da18a5c8e12751909c1923842ecbd1da4883848d0bb3b4464bd4841723147097117a4ec4ed211d28c92f2742e52d15a0478a3a664bcbd0c228e4d4979d23b5191c23245547494d276628ad5744bc2ba749622dc4d8a1172324628e115a938b505f8793242dcb51c2314324ad1da4b44ea7209f08f57c388fa15a57c65a6667c27cb504f8cb1721dc388bb57c3f1194fc1f49985309f2d47f020c3891e1d24f8fa1fc9493b2d62d57f08316a5f8308530fa32d2f08c946768c32a443))))))))))))
(br 140
(k 9 30 0x658628e51be4845d92d13aa3858896a724c44e8bb18aad84b5472ae59c908df4ec4ed3f0c333cb29512521ca9b8d31da38c1527494727222c6986194739424cab0c115a2345589f14a3845c8b1152658a39760bb0588a91842999656c71abe1c64385097a2ac9d99a15632d294cc1624ecad92926e1d26789b0cd22433c7f08b24c4e986314998ed0244a995a17a5485ea66768c934c18253cd0931394668b132c2f4e34bc17604e8a24d49cabe60c61953156196a0a662f4648cf334a385d8e119272833d812ea58cb495127e4cc4b8a94a430ced1be95809f3046694324c5682545faea2b4979472863349d1d2658d31c20b0a5a9492b3243245d4958609263a45e929093324669214cd51097a5218b22ca0aa6574908ab27e4ac2a2574e912b304668df32c9d9454acb89632f62f4c69492ba4fc3c89d1525a49693b1563346f87499648547043abe3a4ad9831563845e86599a19a97865a524ec10e4a4958a932c748bd2b6a99214ccb105d4b115a51c5f8b925e50c7499626c648fe25633419666a6628e26c9997a4a4528e91c25d8998bb1c229450c274e925e3346f9966285ec7b1331532c6be97b102458b6a764dc58cb695d15309f92f30446ac626c2f54131a31629aad89b2e6bf9255f40c122c3d93b58c478de418a99635c4106b19260a920c4d96e2941ec9284b88f18322c22caf2c411e67cbf86f172c589b4846bd6f1214fc2c64193312556d2f08f2b65fa8e05f982ad8a916258c51c594c185ea9a21cc122c2242a6aeaf67481824849f8a551c5ea4a5053b045a5e4d8e11471360c21bc6b2c62844ed412e4910851461d221c28c5d5252c46f1520b91c21065e8c51bd210a357c2c45b84b9d22f83a4b71fc5f9761223044d941324e31430bd4ec7199e0911522ac998bf2b45c8b124a0bd494e3256272658cd3b527)
(br 144
(k 9 27 0xa792e17c708b12a6224cb4fc61826c5d8ab4f42eccb16227e628ed25e4a5431c634c0cb4949ea7e614d994931614358c50c7290e11a3995d2be5f49c9592d4508b117a9293d5a4618af29e55497a660c327e34c3b56d136525692ce49434d4f0be4bc5f9331c69d8698bb1c6988979310be02ec9c90eb4823d6908cc59930e64496f17e38e634cd9550e958cd9a7e53c578c326217cc2a669b85d8164ed18a3a4548b932c619314ac58c958752763945d8439622f45c9331525a4708a12625284952b1c650c9992914a4dd770728d31c655498a5e4ac9d966282095a8e7493b0e94bc5189b29e4dcbd14a3b423cb11a6384cf03f89712b4bc9d9971c652c4296f2662a432d47272769820df266294a888b2d21222c41e49f88b14a5d96a0b5234c51821850b114a2cd3317422cbb05d5a55d08b0c14cc748b90244895a4244979662669c8b4a56069112609715744b8b4899982258589761825283a4bb17e1fc5892928e4e495a7e5a93a3340c158cb494750c9f8a19395c45d824c24d6b21c5d9470c12ad2b252769961769d8cf1c61554cc748b917a17a5a52909b38c24c3b56d0fa2f49e89f2525a8cf34d27)
(br 146
(k 9 27 0x438ab12f15a2e45d25627c1a2244e50e534c3954f4cc5b8658729a23a4810e50813345688a13f18240a7a072a66658c325e284958e94a43345a89585b8b923c4e44493526c394cb094971394b317e688a6935252748a595a468b28ab26c518e917e20c49ab65dc4b93f1822cc19aa595132c3347297716632d3d25230d410ab03d8b914232c17c5c8af1222845b966728394b9122214892621334d4c10285674dc5353d2b6698bf344978ad1d23a813d5342bc7510e4ecd32664786b2b61dc4d86996650c5f94b2565287497a38434cc90a099a26632d310cb4fc3345116630423c13a478a32cc5593b1864fc708c1262728a51be58808f34c5a96d1366489115ab7834cc164cc095d26e4e44289d2964fc9792d38c07e2c451c9132c44941147174508e90ea2945e93925237c9b8e51c24ecbb009317e5349125e5a85c8166af92627d2b3045d4cd32c9c8a54cc69832cad847a722cc4e4a326209d4e4ae97f0f25f8cd296b282d52b2ba52d4d04e97e4b4a6834ca694a9e94b52423466ae232233ea484f8166b993a2dc608ea4cd3d1464c4a58cd4d4d104a8a113a1d444a66204988b33a42e214a2da599371964ac9d25a4c4a682fe51c932944092d4f4a58cd34474a822f47082147514d25e21c5e8e14ccc927e0ae85d2ea2344e8b919abc8ba95d5a4cb0b91513043354728256c9ea924ec7083a8518b310a5283ca62688999d20e9244286569822bc968cd22450416e3e88f1424994714128e2d225e96aa2598d11513a4c90a6a8e2a295a7e588a88b328613157ca6a6611a6682e89f05f2c4668b326e748bd1424e49d8e12ec18217a2c451916162748a792f56c4d99218b23cad0f64b49d89d17671a4e050d4b32c28660a562ec9ca4e4b408d28ccd344ed)
(br 147
(br 148
(k 8 24 0x28c913441a24f55b2a64ec3c92f1d29c89c9524cc5f94f2865143147486282f8bf53c3c93922c5245d450c99969262554a294d52ca79223a49c82448929e3a4b994327ea996a14952ca19395e45b4d11be1727699616a7182444f428d374e4d117e53ca18e315a968438b197a0ab0ab28ced26a25e6795a1723b48f047a5e5a851a7a2765b8d11966985044b8a79492cc688a58b354c930be1a211611629eada924ccb30598e9524a9a964d4b114d1334e45b4d12ea4bc5d549079122a985ec8b0a356cbc85b9a29684595b1a226cb52242b44d99e6483c85a8e91c24589b9994cc1e4a902346f996baac61964e82d4bc8a932ca79414fccb15a55c5b86f11628cb99750bf53c768e932260ca0953266a895b0b514f1da4cc5b991244c18bf1624f4ad8bd1423845cad22669c92d1c64ecbb)
(br 150
(k 7 21 0x2829e94d2964acb7897ab633c4d939324629472764c45349583154d262608ab90205f946a68cd1662b64099525616e304958cd5c49ea7204793ea696216255c5242952b30541192688bb0c93a4534d30459822eca592f1d22b4589c625e768e1)
(br 154
(k 7 21 0x52c52cc50c113a2b4304bf14f52c2fa62a5e998df32c9e93b0478632664f88b1665f85797f4acc116228c3045499652c2fc4e8a92ae488aa97326667d39344708e309b19656c9d8419c613e689a60629963854b2ec4bc235391c21474e4b09515345e8b715a2a2161504c10c1534b10378bf2845b8a691e26ca59c60f26799218a29e998e327a74898899996344578c919e38ccd)
(br 152
(k 7 19 0x358e91422ac528c10cb594a895b0182a69962fc749260a495d15ab19960c558cab33428ca594a99862a7a14614b2dc4f58929414252d4d304b8860a820b72aaa69411d4304a09022ba658cd34452c548a397e28c668e91425d82b45d8b34ac0f22d4a95344d27e5242d48d16328e314ad19a6589984595a244a88b5176334891333a44ad712c4314bd1c238c1467192b33c50c50c979a6296959331c62eced)
(k 9 29 0x147045aba4fcb10ed0aea662e4478b4a6e51cb14ac4cca314f584b98c52fa51d2b13354cb0853d2b4dc5d971146a889599a09f9623b57555415f53d332aa5f8bea5e0c506b1265ccb19532d5511553b4978a994d1632ed3714d256a382eeafa5653d3313f099aa251c76a9a53cc49695754b02e4ed1ab16a0ab3b49152c52c8905f9765482a45696a30aa2296998b2b5a3354305aa862ba3c8c514d334608ba94b17e059b0a958f20ed52d432aabc84cc7694752c978c51642662c4a3a963b45bca19822aa5bd911334bc8912b3440f25d8b118a1b4182a69da1764e8cd1a25ca8209585889d4cc76b2250d5d0ed52c4ac9989f8629552da608629765e54b2de28c13e6897e51c2fced5a429e3b4b885a976574a995f52c99aa229657451d334bc2caa5837cc52a6b896f1da51c418ab0d3b1a58d330aea6651caaa9a1a22662ec4385594d182499621262ad4b09312ab8a56ba82d4534ab4cca399aa49964ec274e30b586fa8e15a18a5354726e9993f0c13b4cb1431da54d5128256c9d92b1a2a2871a7a0ed1c6418518e3050cc116a555413b49102dce316a2f53d1daa386593e2aa146a095a1432c64f4bf9da51cb8a5e25e679a61622ec2ec4988b03691a5745493a2d6a28628ea11a58aa20cd2d4628a89625154901fc478cd18a658b153460a6629a33499832d3324c598a898a27c588668eaa08bd1c64f4e90718e9292a6951282648e10ed17a1829e8b91661da4cc60955282978bb13315d292978bb2aa50ccb25616e294659a207932c7199a27e5d49994f27a58cad8b32864ec7197e3a4312594a6953126ad81f450ab64cc9b941136136cd9c65ac9599238539)))))
(k 9 41 0x18350428d4d28a5e4b2a5e2d6478b718232c33d37050a5e9e95506b53ca48e30fe57ca395328622449856a623b4d3065a5e4c49c8b526eae838c9c96730a504a48b118a54caea6650c9a93155c4cd5127e274428bb29626212f1224dccb50c4c53927a2ec618315312ba28c9c8629822ac2452f1421920a106b304a89929c8ab4d4618d1162384a093d4cc5c9ca0b50a0850ca92d4c51d24f4122a197617651cb10a18ea254358a33453114908d0b1344a48c51d216713d2ceb193f24c18827c55314244b12a5311495353332c618ad89b3247199a0d095b2c24f4b894129e2d4b6943324a88c51522c4998e30f62152f18226a7293716e3a430d3127e9d85c9be0ad19e22c9781c49a8c33354116e26c33d39324598ab13b2ec11e2cd3b17e4dd3115219213a3249a8b1504e91c61926989c97719e14a2825b8c926c2862dca355c19e64a6e17c146a18ee0e528cb317e14311a2dc9da727694d11e688c11c29681065585a498a8654c418a91265b84fcd12e42d49e8b10289264f4298750a9184154be8ab3142d4b105f275330398ea274999a2658569862666499a05793f5349c8a6b062849d8bd2dc988ab176324979ca384748504599ca6086295b28e2745d9be9585b856cad53c6595f2a651ca19370d319699838cb7196ab8698cb5a41922f4568cb34d510699392dc568e94b4a2826611a6495b0c94ec9895a28613b2345e9925197108d54c5a8b91262dcd325a2ac65a5e4fc428bb2964ac27229a29a5793f16233c4e4b33445d8ad28c4cc569964ac32c99a5e13f09b0af1ed431462ccd11622ac9894f25e2ec618e12765b9ca37d29))))))))))
(br 111
(br 103
(k 7 23 0x7488d2cc5d854535344989721729b9410949728c838c4f883234aa8b3176314a18db26e2f491a4e1665a8989561aa52847c2a28c9212624b4b92f448cd91c63a4c30d91721aa1ecb31464644d85998636c748e33344bc3a94d14a14156c2ca504db2f62344fa6a1b65056b0db2824d92d14a58cdb19a564398a310e13f25aa0ab64e44b40d220a824e48f9362823646d8e29795a2725c921037a5a68868a460e225a6897614a5f4931d2648e1)
(br 159
(br 101
(k 8 21 0x11f25611d54c5187514a43a3e4ac9ea9616a5141da8f92a284b088ca4e4f5230bf0f2348732c4224a90ed1631da57ca990e0f65145884b94755452895843a3a0c62cc2549e853162438ce12ced11d11f10e2c4528632f459912918a38c19634ac359531bc4f97212a24625c2c47b0de5c8a90b914a5089f3142e42e41eca2a3e5fcb99530e64dc1eca52f449cab45c4d8518a124625419c262b193654c519232ac1232ac8727c4c54927a058c9b2ad5524e8f8b93446d8e1)
(br 143
(k 9 25 0x1f42749185894b2466188e91d48c4e86514225c419868c84ecc928e538a4832a2e44861a5205b324bf2e412e8b91d2b628ca996b28e4a4295212322d493058a3223a11d15a29691a3217294a766185aa424c4a19da08b99229cb59475249892924202b986274568631da29c35a761ecbd35c0e211650aa61066193b15a12d2464d4928c32765c82fd71554a489690215a2e45fa6217e2c4b50b916a564ed4740bf2e4478b11262dcb5048d4b2e41728ea76aa85a93b16e5e824ca135d1938c51c2325b8c91528e8a10892ae8b88ea521c6568931172e608755c9726a5f8a71ae4d82fc538a5132285231ae5582c62ea61a4620c54830c4a88914e589562142acb546423a544508bf25291891812a5c8ab16a8c9512c49c9291420513b4ad30c9097a26d2b05702b96730d3b12369ca18b72cc4ec24cd725645c448b113b2acd501665ca7224c1465ca329193124226cc514b04a96a12a5f8254bf15a264468b51462c4870a317c2ac7314e8e8aaad207328655829cab24c52d690bf2649b17224e2fc49cab0ab1274e4988bf0ceac89c8a483589c9362922f851a624a8a72ac254a496e2e51d1aa9687181629c8a32545b94b1575651d14e9184989b03eaca3287504ca4626c53a6a1265a992688e1)
(br 94
(k 6 18 0xc345c748ab10e5886b9234a4151474ac97515aaa91d11d4944181951d1425f8e92e4465210494b12e49d8e953d232922aa9b9311ae294e31192461cc4389917212b30ca31272ac718a53b4232518a51ae628e1)
(br 150
(k 8 37 0xda8eb065c44e8258ea5844c8a12a64bc29d1904d8ea9e82589a84b21cb493d2a65c44c8ca8ea1cc27d2f2b416421ca694210aaa97e6d858a2e6493111749c2fd2b1722dc9d923058893324a31562cc2c4c30c335c6a826d2b2862561432469595625653855855a565fa3a23a2c654c9b2465244996e1629e89c9312e46a8a48a09794d46a8b50a717e26c93324d1054cb19232ac5c93d0bf256589a2a386a8d74a418b18649cac92927653c9ea465c9212327184acb89272e4918ab123264484e33b4748e1)
(k 9 35 0x36c15c22e1ac3a88912629454935284569210932fc58a7a25e2420d69a92f15224c4bca728407324d1728a4ac9797e6d8918ee0bf1ae9e89b2820a2a5e5095302b9429a89b36c85324a388b98a2467685c9c63a47080a71426a452a6a5a4a284ca82649b650c9389ea562b45992504853d24d2328e14a949170a2a524bc929233142420fa9c9925349a84cab2354559a201ac85324aa94b36c558b32463451d1861426b8e31233b44748b829ca1324b91d23856500a74dcdb25e5951d28e4f49a9250a545c5a92924c568ed0bf314136649a22e48c9311ae2ac5987698603a8ee68a460b53b52b1d21ae71897845d891aa5953d282514c92be54cdb26e4948c94726a4a45a8c52862e4558b30d530c9592307d3446b8e31d250847426ec18bf2824bccb85052f56c499926d8909a21a25c88ea52464325231562cc36cc52621626186192f3b4718d71d2428e155c2e21713062944498945d3d2fa26eac88ba9a1a24d9410519ae344a0a5e474c914b50c3249e95f2d646452a5614e56c9589897e558649aa2c62ca2944dca71261415a4a10a0ad22d28e97e2ca0a7474a5184534ac9194f4c909b9924ad4f11d514989b614658d4706da5694826e8e93d2b6494938d745c5c98a2cc2965c8d716650cc30959862e4ed14b1a2718e91c2a481322ca30e42a42354c923a554af9350a49265a93109b0734acab344929191ae146628b30c948c294c30d151c1ae61a520a148ce31c23a40d72d44bc8e92b1565885295a4c49484a8b52525c9862244c812b1f4b116a8c927172296474c3252918e90aaa3a4bce33b53b)))))
(br 150
(br 112
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 100
(k 9 19 0x2e40452248b03e97ea886b0b93161729ea4628cb10bf26c22e44854a7a5cc0894852310a2463697227a126918c48fa5cc48cb928417ec483b986524a50c497e2949b2ec2ec18c13a524a109c8a248d512e41429c9262924085d962224b90fa2849e8b4a4a4d42258516a90a2e8f849849957484a70a50b928c4e89b14e56814a2c5511025941355a5512ca6149194d584428a68a5292909721728c94147429cd5060d8753cb289f2ce50c2645dc53a9e5292b03e94aa685685e4972855b0295830a1535ab0c0a9ea99711b44d4ad93d0930ad17ead8bb14e4c82cb0a0fa50d690996e429c614a50529426146d0a513ca98bf5342b45a45694a232a68a29782954d0631451dc5356929ca99951432b4168a78a211e2b48747426a29a52a3a2b65352f504db02b4c30e224d4935c17222c468931aa2742147d5a42f86a8da5c407d24c5f8b92242148b56c5a45c9732ec0dab885948b0934d4990932e22883549928d231ae2ca2d492936688d9)
(k 9 26 0x4ad8325e8c847451cc34ac5292945c17265a760b147d230872ec48c2aaa389ea4627a4f861ac6494b915a50c2f4498b70a58cb2fca52aa988a88aa8658ad295312f4544418410a28fa4610e47c810815241512e5474642fc29421c42a465543788d28a4d4b9085464b14742ec2e48e8b747cb50988b12e44693d24a55c50a7615517e11a2051f106246b691914e5251d1422d49e92528a4ed2f0474b72e5370c30919628e95b276939c608c8cb1360cb2e48e94656d2b11917a5da2e50c1172e42e5291668f92124a9198a04e8831492851f2b65e8b524e4ecd71230c3484a58b38c526245d3b25622e484b13541212621c44095b08149ce34646592b14a1764c85498a17a918d51530a59471472fc2948d2720b24e8a312b2f4cb48c4d88e9664a49b8468988b293891a3e10e8c92f08c92b14a4747b2ec144b712f0e346411a2d5194ac919865c9da36c6c84ac5d85fa3e12a6596248c5684692538c48cab0a5a624f85a84785f8fa1566596229c194589310c19562f824c9501fa625590e29d1f04487d28615a1f4469624a8a71969184393e29a17c538cb1461412a2da95526a91811f21cbf48c6c8ad0a497e988a388726a358cb14e558534ab27d2b06b12b2c44689f11e48c2d45592321c658a71cc0d6224ab11a1561ac3b90e0ee9196e8e813151c8b97713e0da04e988ce4a965028a625a84095a4d419d252ac24c3146d27a23a1465cd2b22415695855a4e23a8fa62494524e32dc9b11d1c64c44a92501b4bf24e4942644aa6232c2fd2b2ec4c446a3a11a2c87193d2864749595a5886512b24a4f85691d1232dc7916a5c80f65cd4d2ac9e81270e4498e627cab16a21462a626b88b92727658c314a1354d1))))
(br 78
(br 112
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 100
(k 8 21 0x15cad90a0fa498ad2fc288810bb12e1b4a10a8942588bd0bf365172761b217e58a3a22e0a51694755129a1b425c2144494d14230a7a26a474515245885353d05daa2448bd464b914e0a34f4a689d94a144408a735c2e61364b830c971125c852cbf13652a2e23ac28b4ace56c25c4491d16923a4ec0a54d46bc2888947569544a68a12e440a9229c25cad09714a2b4d71b28f81411b52f0894dca110e2944782952f11212e508c326c45cad0a494a27c3a869132538a889b89794eab8ad10e8e89e88eaae292a288ea6e28a9a9414acdb02b91d1761463b88517a29c117194a31868f88b92b1864d49da7a5c89311f0872ec2848f93524c4e4b12fc13d1764397ea0a4605109924c4fa4629c358a30aa5243683584c9464485f136504d1)
(br 107
(k 6 21 0x56c7d144409190e251c4951f0bd2549e9b214b0b323222c8fa76619422ac9793108c93b26e4d449a3e27c24ca514b4743e93d09897a30d2538c938499aa2b45a8ed14d2ee584388a111f56cc50628d5464bb)
(k 9 30 0xbf09f2ac368bd0934bc949232320b132d1715a24a628b71da232718db05f9693542fc91a3229c548ad1c62321762acb11b2768aa849956688558d52d4364548d131425cdb1311231a26c97e22c5189347c3b88311e4ac4c89f09889197e1f51f08f364b11232b49482345fa4a1f4588ad38c4c49189913ea08345231b26582f4cb1c62b51909c8cb17e4a48c85f22e25cb115a2244c8ab2d448cc50bd2565b8db0569c611a6c85f9962a45a9da43a3a09888f93114b1ec4c5411d42046c95a28214d5b112689292ac45d3723238c6288f92516a3149491917632c7192612e45cb70a59562a49383ca32354569da0811426a8d936c9b07d1b64ec768cb15238c49413e719125e8658b145c1944489b8fa6c86c83651736cc529421c6c8659a23b42628f94524e7186284f99638d370bd28436476821c5917a4f44acb114220c514769512721060ca2545890e95a3e658bb13e0bb2fc8e89513e1bc3c9853442f5250cb1461bc5089f3141064ac4f93724e4f4cb24a2ec598d945c0622c4144588852866555114b4ec1629da8a49c20c610515951d27a284e30a32dd2305b9b216256c1065187105e2c4508364830e222c28d3114225a4627616245c4fa46658658288b11429194325e3397a2ec11f4742343792f04a0cc5f9762dd230bd20c4f9c609519c5984697676a3205f9c69188718a45c6896a5c8514a1025623d232625c84ed1f2524bc95b0a106aa92512a0b8929176a5a4650a325e82c4508b938cb515a2cc11949cb525249416a1d87b1169185690a2a42f4830b1083474548b947c48c5c8710ca4a48d3b449d4108f0b12cc3589b2826c85646c84a48f10691a322941065e92e0bd48c569425045a89b1668b82145d8832628c9392525586c81328e9668c8db354c3)))))
(br 168
(br 116
(k 0 0 0x0)
(br 112
(k 0 0 0x0)
(br 60
(k 9 23 0x5886c81065192b2e44d8b33145f89d9968b89d89194a56492921123464ed1194c44c4e30b715649444855a622c4919a214a6a8db0b10589da918d503e9560f65a82ae5890e29c4aa466884c4ab0d14ac5689717e354769362940593144188928c468a548d1f1da2fc4d8b522e5c86a9660ad2ac20c0a2204b91628c8a714a24ca08ab2f42acd111935448c559170b94c421cbd1a25f9b2056a46364872324d45287d1da15a5a9c625e45c5f9b68e86c92916206721419cb11aa8c88c8951062ac919da2325681232c4b902f972568930f625c4fa32504558b51062645097a1da1c45287d27a47ce330c29427a4bd1f262464c314e2b410e568d92421f4e315617a6581d43d8932ac2aca71426885396a17a628ed1aa6b8cd04751f12528ca512f0db474a7047d6947447d172b62f49d95a12f2253d0a348c2d28b94d2462f447ca71865c824a8b97e29c56845a464ec5196215a0ea6d92514a6c89e91f35c28c2249308b1cc5a49b344c9)
(br 42
(k 9 22 0x1aa32c718bf11a2d4a50589aa36d310db1f42dc6d90e14a768284cb2f42d4a09a20e324645c9093211919638d2311a47c8b8b507d354b10d516e36c890cb05f8cb11938c870b12051f11945cbd01563196aa59550ac9791328fa46504d147410609928c468bd08d2b4588a72fca085ea321664da3a2841b6508650de53cac94b23a52850a76136294659566c85d89b12e8c89190611a4f8ad38c9292b18a45c0e31329191a6885094a23e3644ec8f88d1172c4cb09f38c48d312f448c4b8ad11951c9d9da0a3314598ed1c65b89089d9da2948b96a5c81b208f84b2c4bd10627d231765c8b323a2d5190b33540fa20c4092f464ed05c8b548ce330c6684c46a9a21da355191c611f28453cbd88fa7a18a9b88e93e528bd2326c8364a532cd71210bb26a4844b88345c0cfa328b9761429a8bd11952415d212fc568a585ca425351f11f29c6c89a84c94e14226a2b6979375042c92129422ea09126d85f8ad14a47c4654d47414148c89176688528d935cc9)
(br 102
(k 0 0 0x0)
(br 51
(br 108
(k 5 9 0x9b1b68e8a114a11a618688cb2ac2cc558db1725f84388fa2e2f4619ae0d7294c9)
(br 90
(k 9 21 0x9da461f46195b38c958ab196344648db038d232b64ad1923e354558cb22e3442e4c91b6cf81ecd135c26c6887197230c30cb119236c47c688c921c2f4a51190e348c958ab19636c6886d9921620bf474e32562ac658db1a21a2648562462767195b1364ac558cb1a23246d8e6cf86188e8bd38c558a09a232c6d86188e9c621c558d119636c2b0b91b632ca50ab1964ec6d8768e330c32c688e326c32c618db21c528b61860b1474979c62ac658db1a23986d992b781ecd135dab13b1a213226c68a3a1daa78c90c92e42e4568e330c2f46490e1aa36c5e8ed1720c325e919c634429c918d13259f0d51b6232718ed0cb2f426c919a210626c2f85c91229cc95bc1429d9ae5d85881ecd7344508b918a32c6d85c85c8c3294688d7324264bd1c6bd8658b91da38c6a88f9a232430c718ed1aa32468af61c618a8b8ed1aa3246886d8d52762f4718c319218a38cb95bc9b22e1f46a8d11863243b471972196324618d22956908ea3e2e4564ed22e354688c95d5c908ca463548b8d119216e2ac598e318a36c618c917a32d1d6ac232919171aa3446482e4e31a235464a3ad88528619da2768b8d511f34464b1a1192f44d8c51da2e447ce311f3242628e9a2de823a65962284618b91b61da2f44d93723e7188f99223e26cd167c4ec618c935c162768d51b624647ce311f344464d71493258152c354719171b629626ca09233442c4c30cb17e38c8b97a0ab3445e8cb35c3b4a50ed1865c88b8db0b747cc511d1a217c918db32563)
(k 9 25 0x14a2c42fcc518626c768c909b344294648e335c186648ed1c65c86b9190b93b44ac5f98a1ae314cb1b61627184d9a22425042e5230a217c2945f8d1224c967c48c8b8a123e24c558d71662f46285e996354314db0b938c324d15ec47c8e871a3245c6d8a09921926885e8b91da345230d71426a8618c91aa46858956b186b88c9aa314658db11f38c6881bca50ee47c498a10bf534ad8328c294a449920d54642e52919636c47ce30d734423e52849a4664817cd12ad6307c2f48b8d723222e35c988b31b6464958cb6ac6285f9da354324d105f88d112344c90ea254658ad17a16e628e31da354bb0588ed30c464ab0c532c324db0b938cb93251724a4ac8f93115a2cc558bf18a35c8c8e31aa3b4bb0c91ae68b3e1922e45f8c51ae4642e4e30c93442e4ed13b3557b0bf14248c6a9431b64ac8b8d10524db294919922ad635a42ac14aa49b6156588c51da1865e8d11c623a6586485f93617e688619564ac5985289336c718cb10c2f48f8649363442f4e30bf2cc35cab14936c45ccb5ec2926d8b11a22fc598619ae32c48cbd1c61627686d98a19238cb922c32458835c95344508ad18a1493249d8a118a5c8cb1da19638cbd2ec48c6b8c31722fc558cb1b623e7186b9a21b6112a489324664ac6c388b8d71aa172918ed1861622ec5f99236c4eccb0b138c5242549314e68a961364ec618509ae232284c506294a5dc5992323226ccb05ba3e5c858865972768524d536c04f89917a5c8d715a30c6526223e3e8ed102aa9950b96145896526a71848cab07b131264d71aa6882848f8bf0ea344bb1b624c2fc6d8be648920c65c8b718621c4789316626c5689f1022c423a464b913e26c8d38c7686597e31447d2b1562842e45e85e9628b891855962284618d73542c42945f9760d62fcdb12635cc906493635c6a8b134485)))
(br 69
(br 48
(k 7 13 0xb92cc5d8db162132246589aa30c47cbd11935c2f4959231626581328c8bd13e5c8b111a71835c5095648c4d8b934423a588a518a2e46a9da028cb915a9196245c2728b844a924751f04f8a548c4488d0ea29c5e97628246445d3724214a9a9b623e6b821489344c9)
(br 36
(k 9 25 0x5c8c311932445cdb2524c4768919c623e45c649622ca2c4d50d70f64745c9a22f4e30e32fc6186f22e4c4418ab1424ec6285c9da18a6b88e8d734430c6b9653542fc6a8d11ae246508a50ed4ac38cb10991a235c528c31428f9170db3142acbd16c5949d85b3244a4628db29232c8f8b9069232718558c92f435ced1a24bb2619630c5c8db1da38c6b8919a2276314768db1c635c48cd116c2946d8c31ae45c5c8e31da345690bf1722948c8d70a26486b82b9862cc6d88e98a3b4658e31a24baae23a4c48f8918bd2621728c9c6172618539923b42ac648a1344324688e335c47c5e8c511f32c6b8b326217a2fc8c8d738c38c8f9a22567689d973355ab0a11b648c5893117238c6888e9aa26235ced07d172294c9634172648cb1c6344988c51da3543246894f35d690c319611948ce31b635c958c90d725e6886b9da14a594d55ed4b062a3e4948c8db0fa4c4294d512b26c2f45b9721666185c82f51d106918bf38c32c558831867688e8b93440fa6d85d97226c688a532438c648cb35d9f0d51862c46b8ed1172e43b4e30b71628f88b91d1ae4acbd0d71aa26c5c9a22462fc6b8d1325810ed142294628b117a2e42468e9c617e0b114a468bf38c628a11568f85ca2e34414227c53976176528d13242c46d91f196314768569c6344970d51926b8e611d18614265a3e2e42c4618b945c35c619aa1aa6d82c51f2327181f4ab27657ca092b2461568e8b9344464528ad12636c6b8d132563)
(k 9 21 0x48c6a8b31ae314658db12338c7689788c8bf192918558c316e958bd0e31628f8c51da0082ac569b62e45b8c31624a44991f17a2cc658d745c35c224c933657cd11370e32f45f8ab1421626a9171ae142354c519636c15a589da1ae688ad8b123e344c90940a548ce30bb324324b10d734414626cc92625f8ed117314234d50529922e4628b32844746b91f17a558528c90f64c42e464a3e2cc4c4d519636c768919c6246324d117e8f8a119636c7688f9c635c35cd10b9162315170689c63b4628bd0b145c36c588d1355810890b948c5f9920ab2f46a88f99230c324db19638c768d15159311708347436cbf26230c9d8689422ac56c529921aa36c628cb1c63b468a8a1c6344d755c4748c861a3e314658ab0ad3b46d8e3137123294c90bd18a35c598d51b68bac60f86b85e8b938c38c8317e3b4558a1099162284d50b93146d4689670891a23185f1625345cc9194a35cc95a446447d3108748c9d8c314a0b32349886f2820ee438bf13b26c618a567c36c68942162558689ae11726c68891b0212c2f8c310e172528d73244745251911947c658c51b63b4464e30bd1863546da2e14a3446d923325630c514a30c6b93123e2e4658558cb1865e8ed12f38c68a8ac385e8cb14a3546d8e31863b421c4d8a5172232718c31dacf82c4b9324324d106891a2fc3549b1234c49d88f8d132452841986192344a1156b18688c91c63b4d71231b63b46588e9c635c9591f0d7344534c96054b0c43248f88f8b138c628918c53b46a86485b936688568d51a22e45e86598a16247cc9604224918c51622526a86497a38c768d15145b)))
(br 24
(br 108
(k 8 16 0x8711a4ec988830e31b64dc8c93b11a3e8a10bf1562e49b0db15652824d3d1c614a9291935c2acc336ca091d2be4c4618558db464aa88d0871725f9864da3a20c468ab14a1729ba3a21c988b926e23e52859986ba88e86d97e2e45088f94a30d6f13723230c2ad1d1062fd7b16c30c598830d12ac5fa462622e49186d94a1666188e9231a2a084d8bd1422e4bf5a42ccd71cc314588bd0832e44689b0d528408cab0cb246528c309e94a6b9461b635cc9)
(br 66
(k 7 20 0x2f48b8a10b73448d2322dc9892525616e2349187197a8f891a2e12b20c6f05ea2e9b8bf16a284b908f972528db023e5ca32719411562845998617a6b86b8a507d2c42c4ad18a1c4ed0a11864ac2acb11b6344d50a102ec498db67c285890db2b5170db4d45882b46dad28e97e14a157224518529768b97217e2f845c5c97624c58a46099169524893442c48fa9a35cc9)
(br 90
(k 9 25 0x9183d87198629c43a3e19230d492e4184648ab16e35d3b12632c5252b08945c2e44903da3e7187712330cb92522cc558b71ae24c6592b22e3f8db1422c432c5f8e32f435cc50990b32465c88e9622469b88c8b14aced0bb25636c588491ae6a8112989792b25351d19248c2348e85b2463d8d717238cd106597a246768db0bb1b62c4d511f38c45c5688ca4635cc90c9123474324b91ae68835464936294a7868a6213210e688cb1c63243446493619252a3a1663b46498622e3446289f1863b4b90d11926bb0e22e186588618c51ae2c51917205b0ee5d9630d62c45683093624cc919636c2e4e308717226c6b8e3345570b91172462b4610c92468f8d7126284948b10fe2fc658c51b6232718589da14236c588d735429256492a3a2463e89b172324719a2c988618647c47ce30b14ac8b8ab05b324658db0649362ac6b8b91c6688768d10bd13621c5244d9a28e8c90c914a3b4b90ed1aa324c309935cbb0bf1b62cc658c318a3b46b8b908b9766488f9c613669c648e31ae2e4d152c4f)
(k 9 27 0x35c718b918a45c294d50d73446486a9190db324628e31da192688719ae17e324b92b4508932764c436c9b252464918ab1ae2cc8f8b916230c5e8cb18a3b42f4e30c9345691cc0892e51f29a2c45e92916635c2468b98a32c6d85f8c93442f4e312317e768d528c0f8628d71c62c435cd50559ae6889b0bd30c2c4ed0ed18a5c848c8b89b186528918ea2f46891d172649761c632c9d8db2562f48b8ed0c33546b85889b172688768d514245c6886a8d117a2351d0d135d81068a62172439770b95642fc2347197226c4185e9568e89594a18a38c4da760929722fd59142172a78ab2620db2fc658e30bd1da3542accb48d1d0d51b64db3e156618508d11966b848d590e31862ad3b2621aa3449b14a18a2f46a8d1474344d70b92322942fcaa9411a22351d1861a26b8234e31aa918b60bd2625c8c51da354688a50d517a294718c347438cd752d810bd1ae2766a8ed19636c7185c9a218a45c2e4618a51c65e86d9aa1aa688718d135d870d51962326b8d11b62ac36c559361aa36c6592317a24a468ab4743b4c352d631fc604c909b186474658ad0db31432cb11c61327682aa4691926e718cb18a284769721aa36c65a2e14236c5891f17232c2f4e318a15676ad22466881d4d11aa6b8528bd1b624cc91cc49))))
(br 108
(br 6
(br 195
(k 5 10 0x26230c6d8bf0a7324ad1562f4588b91b6294648c347429c5f8b313632cd7)
(k 9 20 0x468528bf4742f85290e2764d876a621365c8c306f17e6b8c909b12b2fc2dcb926e23e5285c98626e5946589f35c4645f8589725649b88f94a30c4dc9d9ae4d8bf1724c4ac9370fa2946189b93b35dbd11d1362fc9b87d26223e528c30a535d4509436cc90a515632c20cb90fa30d2311d23226e5c93b0cb2946186589f35c6484d8bf1192e4528c30b313e6b8c90642ac3e8a52764c461a462485f8c31312e426cc186b2ce4bc559191b68e8c90bd13e32cd7131186186564b91410bf162919191a236d1d0a50fa6b8c91412b24ec988a090e1f46b86b94a256504c30c31061f465a461ae64b7a1289d93104997e36c55a3a21c2f5411ae1c632ca08db2942e4a098617224c618cb48c26a6d9920cb561862464dc4197212b2fc8c92f1b68e8c913d26a4dcd708c89b0b126e5c93b0fa2946189b93b35c4744d8bf26e1f49888f94a30c294d751456cc90ab17230d2309426c5f85b9372e447ca518628e5946589f35c1f4418b9186918c90659373c9706185e9ae48c8e86195618635d1917e1a238c870c34c42f4768c32e430c8f85e9ae2fc9885c8b11b68e8ab0bf2ce35d190a518691b261ae6484a5a435c35c52a7618635d1d2da1869882f4d717e4c42ccc3156186918618d71562dc56a32c989e8bf2e435cc90642462465285e9ae1aa2ac9b1861364ac658ab15a8c89d94117e2845c93111d1aeaa85ca6e1862766b8bf1724c44746baaa1729bb2617230d235a4191925d47f02e49b14a48c6184f9ae32417a2fcb914a1b661861a463242945f9ae4b832c699955c17e26c8c8a50bd35c2fcb90ab30c190a5186918c902f44685f0d21f452a3a3242f4d70d730c4745f9190a526c3e8bb99217a6b88ea621ae61b7a2622fc8c8c30a535c20c61a463254509445c9d91d0d72fc35d1909b324465310d7166618528c348c19061a462fcb925c5b))
(br 177
(k 7 15 0x11d15626c98836d1d2fc36d190b335c26cb90ab30c5f8ab1422329d8a50bf2e46197e2e42e4a1156294618fa4645c93714a30d810942e4498c348c011370bf2e45294118623226e9d858a3a504528c36042ac61a46419370de474468588db46436c688c32ac4745c97e1b64742f4bf0db29420cb90db30dab5a4190bd35c731693240f987)
(br 75
(br 36
(k 8 16 0x5f89b23217a2c4b914a30c47c238cb35c474474bf14a30c4ec598bd35c464b96041b68e9191724dc9d88f94a30c47c238cb35c370d732424c658b926230d230bf1861234c4b926cc186b2ce4bc559191b68e8c909f1966b8988c305915a20cb90bf0db21c559191868e88f94735c35cc906421c4d88ca6235c57ca094a14a9186b98616630c568832e45dcc96041369888ca3a4eca08871172946b86b98612630d230d7324736ac464464a79722329885c986246554a08689564651d0bf2aa5049b8a518625e2fd236642fcc90bd26e6645f9ae2622946189d8bd35c30d2311926e5c8c9605570c30c32e430d3114117e2e4528c34746485e86196627c659ae1b64644d937156136a088f94a30c4ec284b317a6b85c8c348c35cc960587)
(k 9 18 0xbf17a2c4558659721aa4d858a6e136a088f94a30c4dcc911f29e4dc4f8cb35c20c498cb186918528c31591865c8a08628bf196919191a236d1d19217a294508cb35c2565f9412764dc989230d746435cc30b318627c4197226a64b020cb2e4508ab0bf26c285411312946b8558d730c35cc9093186918e61724dc4649b1ae23a5289289b5044aca098623a2e4618cb48c4d46b992deb5623a48c5f87d26230c6485e8bf35c2fc8c8c32e44748f9172562ac9b88e8d746426c6d99232c29461a46c984d93114a30c29c5e9ae1869189e8bf26e5c86d992c0aae0db2fc4d9191722629b88f94a172618528c317a6b85c8c348c35cc961d25262174b287d2762325c8a51861b66488f93735c1aa508bf26e4ad4f13e172658558b91869189886d98617a27c5f8ad1065c85f86b10e2ac619191b68e89a99226e47ca38bd35dab13118636c5f83e91917e2e461a3a12f36c8b99228e4dc8f8cb35d870c91ae1ae324a51252564ec9493547430d3111d09b3249886d98613e2f45f9ae10e30c6ba3214a91b2623a294618c90c517a2fcd70c34c58d13d17e5c8988c31b62fc17e498ab18636d1d11d32429c5e8bf1966bb0e2622946189d8a717a6b861a4617e4dcb90db3258155c19))
(k 8 21 0x2e4988a509597e2ac6da3a30c27cd70bf022a3a438a11554c49b843a461425284197217a294d70d730dab19217e8e9592624ec26d4126e294618558c348c12457c8c97e4c436d550bf28436d370b918691b025a42628c8958872fc5c898a6e294464c30b912630d236ac2f4d70044dc5c89897e21c23455a3a2942e4c30b912630d23076843a3a17e5c8a518617230d235a42625f8b914a186295230db4dd8155c2ccd706436cc91cc0f85b0a51422345f9192622325c86b98614a2625591947446465a46043ad226c349412fc9b86da322325c88f94a30c2cc528a135c24c528c348c19192c9987))))
(br 90
(br 57
(k 7 23 0xc323a3b46284392334438ca50ed2e44bcc90bd11f38c2e4ed19645c6d85c9a222e344ad96725e64b3e1aa26c6d8e311d344768bd0d121c38ca50e31da5c81dcb91a264aae9d8d11c648caa87d0d64f4b389529e1aa988bf25e2c4618db10e1aa1566885c8d547c38c628b91a45ea3a1c6528919171a264ade16238c4eca49a22943b4b90d13246dac60d5344d7)
(k 9 24 0x768ad9c64ac224719a235c344c919636c1c6688b92461c6618cb1ae3246d8fe17230c588e31923446d92e093136688c317232c474e31ae3246d8b60bd38c958cb11d3446b8c91b60b91c6618cb1b61da3449b0d11b64387194a1a2648649ae156344648648c348c4186196613e718cb1b6abb7a61c464718cb1b61726885c8cb1c636c2e4d164c30c718cb1b63456f1ae29a64b021da2327192b1a2324658d71b6cf8498d11364ac24cc916632c6d848d1d38c5b0c308e9c69192b1961c6688d719236c7f05c9922cc658e31a236c976ac5dca78692761c62b45098619230c769361a22e4870c91da5285e8a51a23243b4649172e445c870b91c636c588d10a53251d67c47c8b8d51a217229cc96043245285097214a2585c8be172324a08d2172324870ad1c6284c313719229ca08bf26c3b4648d114a1da3245097217a438769371922fc9b67c3243b4618a10ee5c8b11b62fc3b4a50d117a4386493717e4dade1b85c8c31423445887d1b622e43876a9e32445c718c3192348628d50a0a3a6894f1921da324b964c52838cc322e1c69d8a50db324344618b91922951d0688c914a9d8b90d11da2e5310e353c2e448cc327621c8b8b1155246688a51928eb2627626c6185c94726e4ec61ab2276208618d2186a785c8c91623443248717a8e8688b91869886494ab7b7a61c136448b91861863d8b30b91869184da9e162344464b94c42ac5b8db17d1917217c3497d2e64bc8b95f0ed1aa4ac9b0b930ca08c926e1862e44aa46c98588c917a43895871a625049d95f17230c649370c31722552314117a314875bc3448c9230ed2e4344c90e31923454126e1aa4d87689b17298aae2958116c284d72ec48c4389525e4f4988a115a35c5f8b11193546285e9da4a42dc648ab136688cb11f38c6d8498b30e330c918b115632c648db1fd63))
(k 9 26 0x1569192b1262cc418d719636c2e4c31171da35c6a8d155c14a5589316648c658db0ab30d93055a761c62e51d1231b69885c90e294344d70ab30d6905c9a232c6b85c9231a2718db0ab30d8711f1da314618d50fa2943b4619720ed2e4508ab0fa4ec38ca50ab30d930d135c314464d51c63b448cd155c3b4468d5156344344a10b91422325585ca4627652850986c98689ae18a3547686b9a2ab84d8569a22944647697230c344d75bc190bf1a22ac588b91421728f88d13b1724ac718db464355370d11aa91b025d88c8db16232c5c85f9c63b42fcc51a21422c4658b918a38c768d15a41ec718d535c7305c85385c94234440a462f4bb1b6648648c31622f46b8b918a3b432436d1917a2e4628cb1dad586d8bf1ae2f45c8c511732c76b2611d47c659c63449703a864a6a4643251d0c945cdb15635c5e92923e2c45c8b31da1b662850996172718d10528ad36c9716e474c922e4ec9491f1da2f45884c8b12ac628d1172156345231661da618529c623e65871871a462ac4d861a5636c6884d83a9b66489d9961aa3b4628d119236c65ac619245c688bd0e3186918c51da3556f0529b61626a8c51da32c718d10c935d575a4730c90c947c9892915630c8c8bf0c33b46b8b319636c2f4e30c93446a9460b909797e5280e61fa2e468509b614a8e86d94e14a3a8449a26489d8b92545686b97a1ec4848c8db172628589234c4598e31da1a230cd52ec61)))))))))))
(br 177
(br 60
(br 171
(k 7 17 0x344748830fa0cb13650a7647ca788fa621d28e8588a09564a4658db1c63a4b517223e1aa6c8b31d22e4938e32fc2e46a8e31d2618ad92b0d12dc364bd1aa30c658e948c1b217a8b8b3136314b91561565f8619da3a41b261923354718cb4644949791d2aa3644bc5051736c475372463a4c905094a464a68e91aa2d4628ab1a21022944d8ab2b25688fa626b8e1)
(br 116
(k 0 0 0x0)
(br 112
(k 0 0 0x0)
(br 147
(k 7 20 0x12b52c58866a562e51f2ca658c525e50c5b91d1aa45c2aca194725e24c5c9da2622325c8d730c4c48e861972314598cb2523548ba462323b4af8810ed2c4a08a138c648398512822841d4cb13228c4985e4c29554c44c451a7a156b28c524a368a4873272ad89f0ab11f4748924623e32c21c668cb4c42e5252c4648e31aa688db)
(br 156
(k 6 15 0x26a246588a924a619da4a417e3b5234742e51708b8b147cad99235c5984ec6ba2e4747689b3146d8978b538c5648e84d96a2fc2968ea62156918919621625c891992688d5)
(k 9 31 0x8f92328432cab17e53c8c83e9191a236ca08bd10e0ad26cab0ab16691847cab2951d0959063b4598cb2e413e254cb25e21c4985ea324744d8b715a162558bf22e31432c0a747c47c65ace5fc5f8b89354acab05150d310ab56c448495412dcd10ada9214931498a5663c5c42ad372ce1dc2852b4bc4ac284a545c23cb11966d85b91f2cc256599aa38ccd09b0b316224ca394323e668b911948c558b517a2b4768e330c3649291715630c8c92f262344719ae22e4d4364bf1ae2e46892327a64838ca50a547c48cb90b91b238c6894926a49448d311565543444bd412523549b0d94dc295174ec5f876a3212b32c6d8a3a3ea785582625590e8c8a494723e688a51362cc948db0d12be504918bd0ab294d902f4b128c5997217e464e3474246364246959da45c598db2868c8549aa2ac719860cb4d465a625dc4f55b3445c88929a294498bd26e494419190bd474628499da1da32c9b12b2462e47696e45c5048b9b61565986d9aa1423b4c31c6668d097125223e6588c9c6344d7192ae83151f22e14a7684c4ed1b66c8d513123e2fc8b9a213113648cd10d53643646a9b623e45cb49292324ac6c92321c354a513112b45cb70918d947c528a72f451c8c8b538d1d011d28c5b9291169191726e8f8bf2f42b4ed13609f12a26c5095b20cd911d2cc689720b128626248cd912626276a321192f4e330c32c628b92864f49d93525e4ac9292323e1b68b91d17e2cc5b8a09313441966d8c524a4d49d92f24647c1ad170bf474598b71313440704999620c464bd12b48c568bf1722cc5b91d0ab344671413b436cd509330c7199a1a248c5e8b8a3e364c908c9292622d43da3e1c69d9171462ac13138c9e92f47c8b98614f13e528c317a6c8c935d4b))))))
(br 51
(br 156
(k 8 18 0xb11da5c8e90cb2cc5d9723a42b6469da1da4d8db1aa8c8658db0d548c6f06ca46354c314a0b947c918d11aa3a4a104d8cb256554a09a23a4ab048d1f17a2d66c84597226d1d1aa36c5297e0ed4ec658e31d26b8e10a10bb56c2465d91711229c2249b13534422cad47c498d91aa6489d9da8c897a3a494918979236744aca494725e4dd650d52464bc71ae60b14649592924a48c6889a25e48c3f12945c48c748d514a5089892322e19238d1d276294619261c635c5297a1aa3443449b17215a648b311d38c55a3e14a48c76996384b5)
(br 162
(br 108
(k 6 12 0x13635c7090636c748b125e24632c708619624bc6891a1c635c618b91c2508748d11c230cab12f24636c5c8d72fc294c9)
(br 84
(k 7 16 0xd11d23b4628d660c8b95646492ab61d249894942a48558e91c29d86b8ed18a5e8e30ed1a23851f0db1a238c6b8e132c14a5589b0d52846186a8e31d28c85e8b914a36cbf1ae384430ed14a30c558d11d21c630cb91ae3847f0933245948c86891948c9291d12b45c38c748e14ec4ac688e11d231476a921623b4628e32f41da598d11c28f88f8d11ae38c7099624664ade1721aa314688e94745089b14a1a25588e91f2fc344c91ae384bb)
(k 9 22 0x32c464d51b63b4648e31a23a47085c8cb08936c708d11d23247199a19638c6d8d11d219638c6da321b6648ab1c223232c6d8e31a23a436cc91c21e8618cb1121126d8e11a2324748e3334430e1252324688e9262464594a08e3284384768e94ec2e4718db1d2354648d15243a4768c51c65e88c8c91a23851f1231723844491f1a265ade15632c628ed1b638c688e91c23247f0e10ab4ec1c29db0e3244ac9d870a4645c3844d192188688e12761aa3447089a5d87093b07e324010b31c62ac70848cc918a344708e3064354708c54eca105d98a2466a8e91a232493074a464bc2ec91a2e3b47197a0d517a4ad1912b4c4558d11923851f02c45097a31455a3e344708a532c47cd72624746192b172378330c94dc46447cb91924185c8c90c92ec688ca17232474a460ad2c44c8e31a2468648bb1c6344a11491763246884d8bb2843a46daca2f4bf0e92ac7090a33432c6692913b14232c91a3250c32cdb1c6344708e915b29a47cc91190c348c6d89d99638c688e11d223e36cc90c443664162658c51da36c718e91a2384648718e91a23246d8919962ac7088b93b1aa48c6185f9b62f4558cb1da38c748d11c21e8b28918db4a44ed3d0cb314768988cb1c28f8d10db19650c5c8c9186384688e91b41c28f93d1da56d491c6668861322c45c8db22e38c768e91a21722923e99214222e64850a322fc2f462a3e246658508c9172418ab10c3244693b26217e8e92310e1728c85093630c344d7156278e10a117e17e648d715a2e4628e31da2ac748d11c21e8648bf1ae32c628e31da3a4688e1214bb5a41261b6649191d2385650e11d29a8918c923250871b0a254688718e91c245cbd0db1d238c36d2b1a2384334ada521c632468852942384891254c54912918a2ec718e91c29d8948bb262324688e147c292668e31b63b4688e132c61)))
(br 174
(k 9 23 0x48c4645f8ab0cb48d1f25645c628d50d723a6888c88e9c648c688ab1964286588f8cb38c8b8c51aa24635cd11b434465949172464618e3334354db1d2384648ac83b4cb18645cb90ed142315190509969489908f9722d4e309b23a2ac475491ae6888b9b63a4648e1125991568e9291c635c8c93b1b6294618629da2f48b8d51d223245c719721862f43e8a10c526c6a84c89b34438c689ae16252830ced17e45c719723a401192384668688d723a36c224ed0e32f46a93b0db1c6668719861ae334a10b31c616a61876a4619a688689562845f962196528768b126238c619723a4708c91258114d0d526d1f2869897308757c4c49492f22e32d4111d23e9b87491a1aa5088e87d22e4dc50a7617a3a5190d148c26d4f0e91da2327197222e32ca50ed1c63a4c316f1a226c5c8b322e2fc628d51da30c748659b638ccd1ae324709520b713ea08e123a30c2b4a50ad16645c8309513e0de568a75545c8a084a8871062f45b8de2e4538ad1941bc3d06f1c232c568d125e918378831b68c8b109b16e2e4588a511e27c26d191445246889b1d22b48c9371232e4618d714a3848d0cb0d15348f8a51663847495616e14a6b9310d730c5c8ab1d2384a10b112b2f4768d517235c6d97e324d9)
(br 165
(br 84
(k 7 16 0x719171d23446b8e10c51b63a4988e318635c930ed2464c4718e91c22ad3b0a518a1aa98a564c46194f56cd11ae3a49491724c4a53b1da0d22689d9121d24a4b312b16e3447093135253c3b53714326eb388ba7642a921ae464648bb1d24a4708e318a5086b8ed1564a4718e91c25e8768499c63545584d9a235c648e147c47c8c8db1c6384cb)
(br 180
(k 8 19 0x25647c718ab142354748d10c317238c8b8d51d23443d13727a648948c311d38c648e90d73446585e956428598c918638c748db0d73446596a384252598e9192344708499b630c4c4618ab1b63a47083d9a20c82c92932c59430cbd292162658658db24c32c6d98a19246470a3e3b46887a1c2132948598cb172588658db3143248c8e147c768d11247199a3447094e3a4a39290db256628619623b4344648c51d249829cdb2461ae688c92763847490a1a2324708c31d2508e30509c6306688c92563851f0b911f38c748e12f44ac8f8a11b6252918e132dab0ed11d05590e658ed47c8b8d51b6344748c91c23f8588d51c23a43a4c52521d2768a49a21663a46892627a3a4a38d1252508e30a49a2324958e147c38c748e12f4334294b12463b4709963086a8b912330c558a50c51aa3a51d15b1d26488c8d135c2d462996384bb)
(br 48
(k 7 15 0x1194ec56d1723a0e952452a522324a5312461aa3246d8c325648c77324948e91c21923b84d29a48c68aca22e36c688e9125324708b28b326238d1d0d51d245c70a761a24a474a46428688e31aa3a4930c5192344948c31c63a4a10589a2172718c51da3542ad2b0e34a4648e147c2ac35ce31d2384bd0cd29a284bb8b32461424d84494a384cb)
(br 12
(k 7 17 0x2e46d8d11c63a46485c8d11c61dc748e1192c08689171aa2e4490c31c63a48b8e11569d92313b1c6324474d11d2384385191922e48e92918a3a47090a2ad81069125650a49aa38c628c30d718a38ccd2763a4930c91aa34434531186384748e328460448cbb1c63a47097a246232588539a217a7187197224638d2908932470a3e18a4643b5231c2284cb)
(k 9 22 0x22e0c9504948e11d2b29310c31a238c749191dc46474b3a2e62329e8c51c65086d8d11d2324768e352438c709172469d8448ed1c6314bd1191924ac3d8ab1a23851f052a9a4ac98889246384cb0d119214e6d93b1c23a43146d8d11923a5490891da314bd1c61c626c45cb31564ac648e147c47c6d8ed1c6384cb6ac5946493b1a238474830ccd1aa324748ed5242c4768c52f4718a193b16e48c9587b15634470a3e23e38c9192b1c265ade17a3b4284e322e3544c4d10d135c748c91c23f85289b18a35c648b918638c4ec5b9da344748e12ec4c4474d11ae1c69d8b114a30c7484697226e4d4c93546d8559a23b49d8bd29e142528d711730c748718e91da5c8918d11b64ec6b8c31d21865cade3242344d8d114a30c344d71d223e5c89a9921663a46b9265d8aa23e2accb0918c92ec6d8ab19630c45cbd1da38c7486b9a24284d8749861a22f4648c347430c768a11c65c8768e31a29885e94a18a6b8464ed1aa48c688539922326b8e92ecb51c21721da6189196227a648db1c20b74c4708ab3447482325c8d147c619c60932ac8c92b1862c46d8589963842f432ced22e384619723a416e8f91d38dab0b11721da65865a3219647c8b8d72ac6186691736c708a49923a41728f8c338d6f04d9a230c9591d0ed2e4628cb22e36c38cbd0ed48c36cd51d2324708fe1b6344918bd1c63b42fcd508d32438c769231aa3442e4c9156428464ed1aa48c688689921866b96a3a4709761881aa8c93238c9185d8e32469d8314932c44c4d10e32e4748e10e93241ae688c925630c708e92842dc524d11c63b46a8c91c28f8464c31c63a47097a19a11d4ad232ee384cb12581)))))
(k 8 23 0xb92842347498626a648831562fc13624c3d9b230c628ab22e156688c91c63a42cc618e31568c8648ab36ccd0c317a26430ca10d638c6488b1762ac748d135c7089d9231aa4ac618bd17651c8f86ca521b66286c97238c7485f99234470a3a18638c708db0db14151ca193723e54c9da4a10636d29256628e312a1acc88719752be41861ace554ac92f2822c49b8e91b68e83788348c282688e11d235cab06f46435c2c4d11c25085e86c9562c4528d51c236cbf0d11c230c718db2d53105e91924638c2ac4f8bd4ac284b333429a559363b447c9594a246438db1ae384cb)))))
(br 69
(br 156
(k 8 24 0x1622ac598c312b3b42f4cb1b638c35d171d223e344588bd324708558bd14a1a25891717230c768e3052972648e91c25d8d50bd1962fc6b89b15630c6d8589921721ec989a22cc718628b915a7685e8d10cb2e431459a2e30c6d8e30c515a768588d1324251d20bd4742e4588b345c618d71c636c3145c9da0b947c689923a4431c23543445c86597a31435d171aa3a4708c91fc3d06892347c9b9292562848b84985897256c689921924f5190b73145984199635c6d8c304aa3211a5c9da1a2718e91c23546d12324664962284558b72764c48e8a518610e5e88b8649461768e8ed1865c8569664a46b82c5171663b4c50ed32c6d8e30648fa17e4389b172688e91c235461)
(br 180
(br 147
(k 9 22 0xb94c49491911938c6d8e91c23245048c9291c636c7484ad31282688e101c2ac3b51917238c508db24645c648e91c25d835445cb12864c45092b464648e31b63a45049889b1ae688e110c354768db1c63a43246b9a21c62ac7497a1c6344628db1d2354a10d50b130c718c915636c7484d8c91266886a8d119236c74942218284d10e330c9186895636c748c91fc4742c51917238c508db24645c7488f93d324bb1c21e88f9961622fc688a117236c918e322e102648e91c21ae2f42c4ed1963445c8db1c645c524c9314769490e250450931172324658db11f38c3545b8c9344310a123a3248b8cb1b630c7186b9aa2ac2c4ed1b4748e101c850589311963442c4d50cb4a46d8378bf38c465170db3247487a3841864ac718d12462ac38cb111945c648db1d23843d19618a2e4689412521a2718db1d23842949199232c131cd8d091a3232c524589a21a26a9410d74a46d85f9c645c504c91d23846119a26248c768cb0ab1aa2e4a09a2162948db11938c8b8c91d238449)
(k 9 26 0x17a35ca09311961866a88c9da36c718e90d734417a32d1f286276768db0d738c2e4d10d51b68b8e90f44f4a488d141294c90cb0b93b48b8db1c63447484485c94a648c20e31d25c86a97e26c5088b94a2ac23e8e9921a23a4649ae246618da0bd2e4508e319223a6d8d10c91a2a081ecdb1aa4c48c8bd1da5f8ab0d11926b8e921470aae1da344558d70cb2f4474d50b91869585ca2e3247486a8e319636c35cd10b71869585ea2e32474b561a223a6a8ed0bd38c959171923a4bb08f8e31da1d28b8d12e436c9b14222e528ab0a11664c4a08ab1da3a4c30e9324344748c92ca6b87a0d70bd2e44746b9c61b6628d51d21ae688449921e838cb919636c8b8ed1aa344344d71923a431461862a463b46d8d51923a435c4d9a21366587a0382617e0fa3447488348c4d8a11172945589198626a6488c88e871a325c93b1422945589198626a6483e08d4745f94f0db4c438c689364ec508a5156246618749921884746897e20c2e47d0d126c5088b94a2ac48cc31353243d1191923a4d70e3186284658db1ae45c6a8ed1923a4324d101c186718d51563b4748d11923f88e9190d526c5088b94a2ac48cc30e93244748c86a936284528ab12330c3a4c90c438cd72ec6d0e31a235c47cad0d72f4959170d73246a8e9184708cd0b118a2e430ce31aa344344d70b91ae8b8c91d23844952c32453a5e4ecad92b24a4c48c9171961e92928e2525e8648cb1ae8f830c3d2e41961e98a38c2c4ed06486d97e32c6b8ad172314718ed0f4bb0979b62f46585e972314768e30d51ae2e464a2e3686d91d23e2c46a8b31ae464324b9196314768e3184748d11c233545))
(br 48
(k 8 24 0x8c8c919636c2c4ed0bd38c688e90c91d22fc7197223a32c8c91711d3146a88c98635c264ed1c6344748648628ed4649b91d2e5c30529923546b8e312b3b445cc30cb1c65e8d11d22322f4768e31a23a4b961c45c8f8ed0c54c49486597a1ae6a8649b6172718d11d2d28c936c8b8b319647c7186aa76186768872623143249b0d51926b8d11d21192fc648a12e58d12327a47c7685ca624a435cd51b638c688e960416291862a322ac688e90e92e42e4bf12312356c9e992192344749aeba8e155c3b45891d1ae30c6686197a1863b4b90d74a425e5e89f23a71855853ab216ea49a228214aa499238474a960b14c430c66a32142658618cd36c5344d55b24635cc91c6344708e95142c426e768d54642ac588d53442fce30a132c6d8e11d214148c4655b15b5345e91f32527)
(br 192
(k 9 23 0x718589da48c8b8ab1172f4232ad9921022c4689aa3a47084a1c61ae688b926e1729186da2e2465e8618d11b66a85f8d10bf2848c88b9722ac3153711948c45cbd0db1626aa4e099344718ed2322e49b92b0db45c9188b97a1a236cd552c48cc91d238455141156172769190db3243b52322e1c65e8588833547497238c3e89b1ae4a4528c51b645c6185c9da1c65e89188335474b5616238c768b926e1b664876a4618a2e5170db0b1344718a69922ac345230b93b5270c52465e8419aa3a4250ad99247c6292917a19236c918b345c2b4e30ab192192509a21a220cd51d22a848cc911a38c4a8a51da1da2dc6d98a19248cbd0d7354748863846d05c8aa0bf38d1f18a45c5e8db1a248c36c918bf3541b4919920a1172315190d73441988326e2ac6d8bf14d0db4f4c90c91a29190a1a238c7691922e22e95861a4622e5e8c907691d23232d1f25648c534c917a1928b8da2462fcd50c92464c45288f9c63b4628919aa18a8e8c312319238cbd2154b1191313447192311d2327688c9232f4648558e323a172769192461b68b89195b3244a4628e32f46d0a117e0fa688db3542f4628db131344344648b125232c6d864a2e2ac071da38c2cc648ab1862c4948cb1b638dab0b118a45c649231aa2926897642a4e3a47086217238c5045f9a24dc2e5230db45c35cbd0c31b62c4d51491aa2e46189497a3b4658db11938c262688db31416e689191662f49191f1c64dc2c4d52ec2326a8ed1193145c8cb1c636c35c4d8b93441f0b112345c6a8e31b61ae26c5c9a2d2a4e17e35c6a86aa322f4948b919636c6188f9c623e32c6b9daa582e468a46648e91c2248cd)
(k 9 20 0xb923a28523058a2e59cb89491da50c5d86a8b91da61a32162658669b6324718d105c97a30c5f8d719636c6686d9aa10a32ced131186284a082e52316635c4acc51233b46aa324c876876a32504e304f85591229d31246688689193254b06a861a563b491a320833b4cb1b623e71898855a926889195b325271c23a4196918d111a2ac7487193d1d28c84d97e2b6294c90c91a23a4d705f9da50c6d8a1a3215a3b4a09c615635cd10d745c6a8e9192ae848c768d5464658db1c615635c5c9a20d5464658e31b615635cd107c48ca6992099344a48b90ed464948919963246d88c9c61621625e8ed1b638c48c469aa3126497623232c718db0d5344648fed28688b9252464658e31b6246648588bd14a3b4598e30d11626a8529925d85c9291961da8c8db1c63247f0f474a4e38419630c6b85c8993b44c4d51b61263b4e30d73442948c93729a48cc955c748e11191b6324658d70cb2e445c4198a1aa30c48c988d72865e8cb0bd324668861862ac36cd51923f8ed1c6344708e95142c4918c90d74a47186b923192688988689562cc768589861ae948689c6d58ed22e9197e35c919a226c5988c9862327185e9923343442ad312322cc2c4c31234a4344e30f4430b132c2c44c4ed1c634464868a461a26a9760508d75351914a48c599310b932c2c4d1119354464e31923f8db1c23a5270c599)))))
(br 33
(br 81
(br 156
(k 7 15 0x3288b9061a23a48d1562fc24cc90c91c63a46a94223a324bd1191a2354294c91568f86b8e132c4998a2e4748d11aa3846486888d1563846aa761d2354688c91c2a48688e325630c6a8ab47c2842fcb91563a4528e31925e85c8d71c26587a16e1625e8cb1ae30c2c4ed1b61a2718e90b912b2946b9923846a8da2461aa8c8931562fc648748b91c23146a9421922e47691918a3551f11d1563a45f88b8ed2e4528e31925e8918e132ca9)
(br 147
(br 84
(k 8 17 0x20c559491261d2468bf0ab2623451f1231a23a46a942232648e16c417a5f9551421d238c628d51b68c9370d122e3a52311932470b321a23a4718db0e9156918c91c2ba85e92323e38c768d51d2246648e16041c2468831262ac1a4bf0ad3242fc648ab47c3a4648c51aa384a10b91194c4718e9192384bd70c284418a192b1b68c8689561bc38cbf16548c648e10ed1c63547488e8b914a2acbd15b32420c5f8ab1928f8e16c438c768d51d214a648748c30fa2e4a111d172294648ab2f420c9b8ab1a28f8e16641d2468ab17a17a5f8315191aa5088c992385750db1da38c6a8e90a117e2acbd0a53244dc4496547c70b1a1e8688b10ad324718ed1aa3a47088b8b917e2947097ab48cb)
(br 48
(k 6 15 0x1bd492461aa8c8770d12923a4510db1c2418688ca1ae5588b97e14e648648d11b63a4930d517234464a3e1a2324a49291c630c6d8e91aa508648e31d2384bd0cd12b4c4599231ae294cb)
(k 9 24 0xe322e36c688d51d2232648e10e322e3446a8e911932470b8611f38c8b8db1a23547488c992385a51231a23547488b8e31d25e88c99226e2fc64a3e3843d1191b6344708c91d2126314448db16648c7494238ccd0b91a2658768e31b6246688d51d223e6486d8d51c63a448cd115b3242e4648d147dc30ed1a2658e10cb0b1314768db11f38c688e91aa3843d13b27a4a44a5492e62f451c4999624653836ca117e628ed13116630d1f1c66686d8d51c63a448cd115b3242a69b91947c50464b1e1422e4468ab1a29d8e134464861a82134949310b71a4748649310d21f8718ee1aa314768e952438c688ab11a9d8918c963c4a4a193b1c63a4bd1372328f8e170c4a4688e31da3a46a8648e31d25e89b8bf1928f8e169445c6a8e91a23243446487518a354a10e3186294648ab2f438c688c947c7087a25236c748e1162192b28558e10de9d8cb98328e1a43f0db2763858f0891623146a8a72843b4bd1292628f8e33342e46899618b321c61ae8b8919a23547489a992384314718db1233446a8e9135324708021a26588c91f17a38c2e4ed1aa3a435cc91c2162344918bd0b93b46a8e90d7324708021da344cb1b5810c51aa3a448cd10e93243a4648c5284464718e92f438c688c947c708529961963b4718db1a23547489e8e93247087a0db4a43a46da8e1b632cc51292f430c64a3e3b4384919a21da36c5387b5244ec628b11da15636c931a214e2c49a8d518a5087697a1a24c51f12314a658322ca3143a53b0db4a451ccb17a1124c51f1da1966886d8a71c23b5490f448c688ed25230c6d8e11923a43448c8db192384748408a123265862a92d28689231aa3b4948c31b6324708e96644a4658bd2e65243451f0e914a36cc51191b650c7493551c7683d94ec987089d9a24d4a391725236c505530c552476b7a368e333569)))
(br 162
(k 8 18 0x2f4628d71aa3b4619310cd36c36ccb1c6344708e917a2a9311aa3b46692915932c354db1c6344748e11230cd1aa6d8991192565c8cb1c6344748e10c5990311762b68f99245cb92824ec2fd1d0d12844689190e17e528ab0d517e17e989410b948c354a114a2ac3d0a130c6b8e111916536c5c8cb1a2384718e933447c74992b486d8ed1c63544f4c91a23a438c748c92f4464618ab1923451f1c21c648c4d8d71c2658c214a46448c558d121c4d8bf26230c354a11171d238c958ed1865c8c91ae384a9)
(k 9 20 0x48c658498cb36ca99431a2384648e90931923a4708d10e15cc1d22e561262385491312921b64492318a2cc539422525e88c92947c48c52996232344648e90e90db1dc648e1524c894f1b47088908959491862ae62cc6a9421da5e88c92947c36c708d132c316641626d8cb0ed2e4a18559a2384648e90919a21a29894923230c284db1c232474862c08e31231b6162498e11923a430c988db166354a11292f4718718c91563451f071a924a46291932c4646d8c91a23847485c8c91d2a48e30e31922ac68a3e24629459996d886d8498a51c638464a9217224c55a7619230c6d8d51a2508948e32f4344449652463251f081126234cb634464658db0b11b6948811122645c8559a238c708e9192ba8768409a230c598cb0a136c718e11923a5811840a14a4db2462e42c4d1192384748588db1c2344cb1c6b48748db1c248c1d2468ab4ec6482461b6498e91a23846d00464b020cd18a4a5812321065c8c947c19a688c31723247481b4db3146a8e12840c51b458b0238c748c91c25e8588db1da38c688e132c32c2e46d0cd1862f46a9420da4c86592523245cb11c62624ec919a23a4648e16c40cb3346d9171ae30c5e8e31da35430c718ed2e4011d23846484a1724ec2c52b18619a6d8e31aa26227a91941276688668cb1862e4918191ae1868f8ac9da38c6a8a09490a14c44d9a2c08e91c2324550c51da0f6719431b64ac6a8d11d23247087a11a284558c30e31d221c6287498626d190ed17a1c65c97e35c648e12a55d))))
(br 84
(br 63
(k 6 14 0x16636c748d12ac224db12638c870db1aa2ac9b0db156528918ed17a5c85c9863b46a93622e2586da9e17c9185590e1da3a4c314a1c65c96a3246b8e1)
(br 54
(k 6 13 0x1d232c3e8ab11728436ca513630c3b43a48718626c3a4a150436c718919da3a4628d51428c9271b23148711d2f4474ed0e32e42ac9b14a1b26d97e35c708438e114a36cc9)
(k 9 24 0xdb26e4189b08d2ac6186a88d2844bc9b8ab22e1b64dcaaa3a262af85c8ab1d245d3b0e95042e498a461aa38c74986ae83795d22e52848d4129e1762826893119636c74a3a1d28c8918bd1da3a4b90db17238c558e930d570a532426e354af9234c4a095909b17632c688e947447d4f0bd1d28c8748ed2e43b46d8e31563a4c309b1a264a72123344718ed1aa3a4c98918ab19638c688db1d21a238c6d97ecc8748d51561aa9b8b914a1a238c6d97e15634541117235810a53248fa6e21c8e8c314a1bcb995f11a1d22fc65a462bebe8769061a25589189190e295410ed18a36c748d5464294c970c174358979422ac588db1d21c63b46d97e14a6483e1424f45585596236c748768e31b65f87190614a64ad2938d71c20b925632d1910e1b64d845c8f98620c47d312d436d3715616a528bf24623e3b4688cb1b63a51d0a53246b8e10b92824bcaf91922e22e1729b8ab4ec36d4f0b921c3e92314a1a2354768e917214a3b46d87d1725aa3a1aa38c749863246b8e15742ac2f474a3215661874a462945c88b8a117a47cbf19235c70a8a11f22e284c30de1d2468ab10621c3553113b25e3a51d17e4dc30c74a461c65285e89d9863a4b90a53246b8e14e4344498e11d21d27684989b29c2ccc51b638c65a4e27836d1d0fa48c618830d52844c5370ab2461a22ac658db1d28e919071a3248c749860e92cc4494f26e4c491942ab8bf0c31da2f4748bf2e4294c90cb0cb1d25589b17228448cc30c3172354468e94643442f4b92fc26cc951422e5a85aa3a1a23a5230e9464508bf0bd1d25c8768d51c62ac749861172fc689929c8d71c210610e4686b9562fc2ec4d9921a23546192917238c749421ae29c588c51d23b47197a1922fc2dd371563851f0e122e3446d8e9192a48cb49c61)))
(br 54
(br 100
(k 5 12 0x5297623e438a713e18c45c8303f2fca123220c4793d14e35c749260ad4749a8b2935514db0a70a724cd9)
(br 95
(k 6 17 0xaa941474d118a4a4568bd0bd2c4528db1c6256136558db364748418b11c626cb90559b23a4768e314a354cd0e31d26b8e1)
(br 85
(k 6 17 0xa15048e8cb1b24dc1366c92914e668589b61b25288ea3e2ce5b9191662f426ced1860a14c49a93725e4948b939252464528bd19a6b8e1)
(br 80
(k 5 15 0x19626c4f8b724e2e48f92322e1965e8669861b26b8e30b1344748e1)
(k 9 28 0x379b2384688708ad1a21c63442f45c9b23a5550541312945b8a71366c8b9112264688e11d23283653b176264958cb1722c4718db4640c36946504a8de36d5517a1064f8d79321c25286946f10612aaa8ad1321c64fb0e0de3844191725e34474ae60ca1d2384950b95541949915aaf81984a8e11bc418ad0e327c20c5c8e126c5555f6e420c4c8870991664bc438bb1b62dc418ad1bc38c9f06526d910e91c22e44389b17a0de384a511214a56871932be82946f06f264448c51720d11bc7092a1b63a4ad0db1d23447086612a2e4748e10e126456abeb48a709b1c64ac2644197615a388cb1b68c8520db1c6668c50e2112588e91a226470a8219638c748ed1062dc6a8db1c29b832c831c230d230d11d22e44489d8d123236ca9871a5e45c958de1c6384830830cd2244c8e91a2385410db1c63a470a6e1c230d230831c636c589231c23a42c4748e10e148c48c7097a52465ad217217a32923162384748bd1943793b39a6e49189d8e123ebeb325243856919606f29232c748b1664b4b2218874949246aa8378d12763a48b9731061c2918cb50420c708db4dc14a2544f8de1c24186892648c20c7097a32d750991c63a4588db465270831722646886f1d2384a0870a462c5572ba11920c688e10831b63a4688e116293841a46575b1030ccd17a36c2944c8d11b6d28871bc418b916e29c4ecad1621062f45b8a714a2b458b620b74645292315a26458aba6c88c8529b248c5c8e125e36c688e91629c87a1c22f438c9f1322c4538a50b71c230d230d71c63846d8d109f2c43847192b1b64c8de1d238c4a89916619a478a70db26c58aaa1c6364748b113236d1911c3347087d12a2b4254990b73447486687193e194528e912a5c8688e113220d410a515a13e41a461021065c8951328c8499622884c8bd0b11662ecb91863446a8e31c23a48d)))))
(br 89
(k 6 13 0x17e3986b15617e4d9b20fe26c770612ec3a4b51c21ae384748e32844ca3254cb5943172172718ab2562ec70a3e1c24accb1431da38c748e112b32c4f)
(br 39
(br 192
(br 102
(k 7 17 0x658e11a22e4648db1d215630c6d89b0db2843a43d926186a4891a3e32c284688b11b62e5310cb294611c60a136c708d11925245c8529963a42fc2e4b11ec24c6d89b23e34489284449230f61a430c5e8e94ec26c618bd63cb98618d147c4c5490b71123b89887b1d2498a50a532c311c639969)
(br 147
(k 5 15 0x5c8e326c559a232c6d8e11d2688c51da3546d8e91c2008611922a9a527207cb4831)
(k 9 23 0x4c48f8bf15623e619230893246a8618d5136344748749922625c98a3b4558b11b63a471871a3e23eb28d10c309b344649261723246889a10e5e8688b9284658e60b9344618c91d238c6d8fe5a85d9ae3842d49194a23a35c5c898a321b6508748ed2ac474aa8559ae2e425e98a321b64ec688c31ae3a45c88f8e3464011cc3a5370b11a2918e119207c4ec929292be464ac8a0a3a23aa6876a4653c38c919860e6534b90e31723446da621da528648e914a6b8e111d1b61d2618688c926c344a10e32f4324b914a246658265311314649b8c910e1ec38cb90c91b6449230c918636c5e8cb17e8e87194a398658e31a236c748a51923f83a47b35c708325aaba0558e91c624647cd11c236c730649362e46b8e114a4c424cc31c636c612d40870d126c61861a3e294224529312e46b96a16a2ac379374ec708e61264ec3a48729e4c41f8449362943b4649721561bc9189311a618689ae384612ec48c48cd11b63a4708498a7136648ee1aa344184c91c2508708e90aa29c5896504a1d2a38ed18a38cbd0688c91d23849896a38c6d8fe19223a688e91861ae22ead89794e4a4628ed1c65e84a88d0f621c164930ea59c36c918e918a5b8448be38c690688b91c23a47196a11d2f48d09317a558718e11d2344230e12463a48b87e1c63a4688e11353b0b50e156c56d190be0e156d8515b112bb86d95b0940c28ea9a2529193114a38c7706116a324688e31c2508918d10a538c4e4c91c28f80219238c558688db07d324438a51d230c931c21b62d4628c31c63b4504d11d2384690499922647485c8e94c448c5f9622726881ec612621928f8d15242e4748d11923f8e113448c648c31b63a4708ee1c630c8c8309923145c8e12843a4589291da3147197a0c8cb55c3b4688e91aa32436c48cc31c63444ecd70d73247496a0c23b4a511922e324b90e638431)))
(k 9 21 0x4184c96a26c2646115a294538e304490e2946186193e38c294ab06d8e12244c4330be38c3e9360b9976198a509b2dc668e31ec36c5b8c309b2ec5686494a29c718eea48648308c934450cb10c918a1bc418ab14e6d8c31d249838c708d11d24686f1560b124c6b8e10933445c8e91c65a84acd10d1354344d71c6384748d21ae2e4708e31d21f8588ab1ae2e4718e90e33447089a9d86d8948e108d2ac112668e136c24c558709b62886d8b717c618b51cc36c6109336c588e63145b8d71724ec308ab18652814aad9651ae51d1725217c688e12ec49c30cd51b62e470a620e62322c4bb1864ec70a4638ca10c308738c35435c669566882ec688c2648e147c30c30cb51431c23a4bb0bb3b42ece30730d71c25d8a70e120c498c31c6ad8a18e12ac38c748e10b11c63a4c34ecbd05a8e611e528a11c61842ac9b14e20c47c689262ec16a30a4627c6d9961c6354628b91d2344708c911917238464942156344748c91c236d270ab0a536c748d1192384136688ab1d2324708db49c3146a8e91a2324708558e92a62e47197a17238c918e11a22689191f1aa384648ee15636c688e9192385570569c62ac748c91c236d270c5990ab1b63a4958d119238436c748e31a232470a8a0bf38c559231d2324708db49d690ab1d2384324559a21c2324a118a1427188c9b69c82c4688c91d238c708db0c31c63247486b9a236c70aba1c636ca1664324618e91c63846dad21a2324618e91c2284718db4e4b5024c4da6230c30c5f0e91ec38461a4620c384ab09b22430ca50a536c344e30629c84a1a238c748c91c236c418688e108c324748b91c2225490e11a22686d8e1192314719421b626c6b8e30fc36c648e924c36c61893136294718ee1862ac648e147c550b912a3846d8b132c7f))
(br 36
(br 145
(k 6 15 0x14247c6c97e314730d11922849d96a2946586599a139324b90b91b232c8308e9a23645285d99232c9307695632c7f1c2172618e9)
(br 152
(k 8 21 0x26c6a8e10e62943841f0a524c26cdb0d51da3445c8c31c223e718db0b11b63b4cb0e11c630c658db1ccb50d50cd36c36ccb11f2ec709420932c44f85a8611b64d89f11e3d8bb0a229c9908f13e568184b52542b43a8931fc2d44c89323e16a718db0733647089f1542d47094a1a2354708db284330991c22942e4c314213612a3d96e16a4f83d8fe36c470589261124f85510e172344294ed1c24784f8fe1aa36c36cc31765086a8bb1c236c991bc2e4718d91b61fc708618d514a384a11d214a3546d8e12fc650d516e38c768e120c23a49c5f86c99a689190cd23a6d8a51ae30c2d4ed1c23a4ab)
(br 82
(k 5 10 0x1628e9171966c8d717e16a718659721171ccc90a09b232c2d4e31922a8e1)
(br 68
(k 6 12 0x6c8d50bd46468a4e2d4870831362fc5aab224e1368c8fa0e6a78a089b1d2398552fc3a5690b51f4af874a6e1aa17e6c8db1d28ca3a0e626c6d8d11c6668418b51765c8e1)
(br 166
(k 7 13 0x1843a47b2545f8ab1925887d0b91b225658855192b08558fe2721845a94134430c4d8db2847085a85d8b514e3d84a8c520c3f87491a3245090216e2e45a87511a24c24cb10d91c63a49f0e92ac1ec5f8ab16a4a894942288718db176184618b515623c5f)
(br 47
(k 4 6 0x418b70db26c29c4d8c223c438ab)
(br 40
(k 7 11 0x8d20ca113e2b45585096a2544988f0b116a1722c436c7492a20d5b0b527c20c5e9563d85f8b916e2f455827cd526a254bb16a3a426c5a85c8b107f2555b08327c20cab1ed8508713e17e4d8950b71fc5589311e1270e93346d8e118635c7b56d77)
(br 187
(k 6 17 0xdb0e31b65f8330de0f6468cb0612ec6489eaba4ec9293525e51ca1b026649c8cb15d1ccb49572d45589491725e2ac309350e11863a46d8bb1ec2d4618b11b6284558e14955b)
(br 194
(k 7 17 0x2869394722e4ac978508c51d22b446a521c29e85fa4a1c2ad8c90b91428c8e14a49e8a4a3a4eca395b25e4942fd1915632427d371cc9a89592925e4d4b49572d41cc5aa721762f41723e8e12d42d4b10b51c414e2655b1364088c8811fc2e46d8e91b21fc198bf1064a8718e92347b)
(br 208
(k 7 14 0x9ea3e1b69b93b15d4bc2c52b0d53644ec4f4b5256308949372764bd691372564bcbb06d9aa1622a87512a3142ec5f8e116e2e45e8c515639a4e0d54a49eab61aa2d53926a14e27c4388f0b926c1a22e4708b12d424c610c31b64dab6186344464e31b6384990bf11a1d46b89f1fc3a4588d12ac7b)
(br 201
(k 8 19 0x15712616e8f8bd16928438c4d86192636cb519623e3d8ec9690db2fc649371061ed270bf0732c426ca10f63f8ab13b0554746b9370737643d8e12ec4a49e8b48db464929351191c63446b8719063842dcdb1ec55c35c7b2ed5b07d0e21b6408950811923445c8e11cc474708b95a427c508b915a2ac4d89511e21c610a71ec9385f8ab1c23f8709b214e24c5d8ab0ab1d23d8558fe17262838c7b62c9a87190636c70ab61a95325645c8f92f28651c9b8e65849e8bb0b50d5504aa85da7a4741c6a093b2564bca39372c24f4aa8e6ab94924a25645d5b07097e2849b95b232324558fe4d41a2384958c31b6ad8bb1edbd)
(k 9 22 0x438830b5464264bf070919282162948588db1c23458d16aec86646d96a1fc2687714232d5d09ba3ee58d909b3b235c46919192284708b94e41909f18636daf08b92b23aab91f25e0d11b630cd549c3b5251172565049e92523ead9350d50732d5395a45585a8b10db29c5b88711e16a4f83e8d70e65d85392a14e2c47f15611a1723841ccb116e1bc1ccab0d71725d83207319435cab17e2345d8688e147c3b8e30e90de49ad220c126688b11b6384b50990de2c4264ab09b23438429c690c31dc30c9317a5a8c20ab1b630c6b9571c225636c70a4e0c88f9172ec16e29c733645556c7b0a113629c184bb1722dc588ad1560fa24c24c810a71c42c48d10e23c4a96a1620db1f44f8871561545896a1563f85a8b10fe2ac8d0b91a23647492a3d86a708c91622e45688d0ca1d43455509f6bc4a8c51652b25044ad550c91c231468a7a2a63329eb5e3994924a1b62c45d8c356c9a89492b1574f4a394926e4bc929352d49c86d8d11d23845c839a722acd78354d28e620c55a4e272126688db1d23843846da4ead8f60d530c1ed5b136474284ad9ae09956cb91c230847cd72763345c83987f27227630c958db1d2ad8f62828e8e10bf0931425d8db2b61761aa4686d92b2fc4f8f61c6418c90e12ad275a5bd))))))))))))
(br 145
(k 6 15 0x1172c41cc5d9a23344a4cb0ed29420c6689314a6c88e8d914a3f81fccb2e42853927a5cc538551020c25c88ba323445e976648e104f972284558bb15a618e9)
(br 152
(br 63
(k 7 13 0xed1a2354628db1c23a43b4718e91a238436cd5284688d518a36c708e90c5990ab1d23846d8cb5a428438cbf1563846a8a51b626e46455a3a9c8688e11860d6718db2d426c718588bd302938719ae2e44985899636c708aa28e55c4195529e4bc5091f26e1068c8768b92fcd9)
(k 9 22 0x150de0150c2aa89f1cc2f42fc615041282fca50c438c6599a17638d1900c8b92ec7083d89332c26ce30b91c238c49b6236c2c45d8b91a2384718db1841bc688b91c238c6d8e65a8398a50732c44c8bd1a2c08cb0bf38c6d8c307094a36c4f895184254688811c21885f8e15a41cc688e11329c96a09f2d4658e31b69b84f86594a2646f0a409b09b604011261728f8aa4e424cb9834a9217238c70a3e1c630c6d8ee12b464bd05c8e15742e470aae102718db154b505d8c31b65a86b0ae17c528348deb485f9810c414a1c2344a18aba3e4d89f0db254b50438d21b63b97e0de2d44a97a17e3449318433049a6e1b65f91f06f464d909b1b624c7184c8d11c238c6d96a0a497e5049b8e60e11b65f8931962f46103303357c498db07b0e147c4997e4dc4faae574bb01cc3a92a588478932945d86d95a07323c5d8db2641ae498bb1c632c9f1bc3d03849b09b2943885d9325a81647b17e27c1763d89b1547485f23c1c23995f25e26c618a516e36c4f82f8de4a8398b50bf26c1cc6f1b627c8911c25647c6596a08fa5632ccd1b219ab485a86b9262b44daaa2fc1f43a87239823e718cb1b65a84c8720bf24e398aa96a5d85f9b22a8718d51c2365570730712d41cc8f17e5e8e90730612fc668718ae9a2494ab96a32c2fcd95042d4658e31b61262dc5d8db1bc74a6e19a1265f89b1aa2551914449c24ccb1362ec618e10d138c384d904d99a6d9420b52e42d4e31b63846c8688e31c20e66d9423a43845c8499422b45389b0a536cbf1941cc6a8e11262ec4f88f9c61da9786da561b66590619611f17c5a8cb3448c8bd17e35c6188f976256364ed1c23a4ab))
(br 82
(k 8 15 0x8b91d3648f8e119222e09b18a669b630c558cb23e38c708588e114245c649b2398768cb1622ec5c86c89f2824bc6b99216a7182fc5d992314539b6384610b517e658d71b62fc47ce30db3245b9b232c7186d9921623fa6e3858528222e38c648e10a10733249e92936d5b0db38cab9270e14d4a28c218a6c85a8c91c29287f0bf1b632c7188f4741926d92945d770db23e32c6b8bf17238447c6d992a685f86c8399b6664718c9614709410e319238455c6c99936d5b1611291846648b9724746c8b095a0e662830a7a141364cc8b52ba384185b14957706d8cb1da308e11b21b662a9a008284d919635c2d4e317e0bf1ccdb0d91b63f8e160455)
(br 68
(k 7 16 0x1544bcdb24a4648f824c9b08d17a508d11d28b85e892992355171d23443e95f26e35456c978bd3247349c38c6d8629362d46c9451fc21d4f09b9422d432cab2be9d8768e91a24a46d8e33341b28c9410db1d20ad504d90e92ed6909b1b621c6896a09b2fc438aa1b2154c90d91623447199a0588e65f88f96a1f4af8e90bd1d226c6aa321c6668c95351d09b0c945c5e8ed08738c38cb11965c8e1)
(br 166
(k 8 19 0x708b90f4649da384688bd1721723845519207a4ad450cc87a28ab48be162464748c5192ae8a08e1172c08e61721925d8bf1844a49585f09b4bc9a96a0c22fc5d8b525645c649194e438c6d99a0e62fcd91560ab13e68895095364748e10a71d22e4348748b91c24a96212636455869172344748e11f430c718559a236c709321ae2d48e8b118638445cb919a1066d8e92047b09b1862e45d84696e06126c3990e2c43a4ab05c8c2478930b91c63a46593e0aa0fe5a8e11d24a85c8bf1ae38c2fcd126451)
(br 47
(k 4 6 0x419b64d8a716e21c11c9b97316a3f8ab)
(br 40
(k 6 15 0x7313e47d191aa334ad8c51b632ca109f16e4d86c95a13e4a836c3189526c4387f2d4498ab07316a0931d25a8668e1172588bb0b911f2d46686d93620c9956c3a45c8951064f88f8bd2ac7b)
(br 187
(k 6 15 0xb91868c88c8db1ccb714e23c4988c8fe334309171943d8718db2fc1ccbb19226e4a49e93524a4bc9c96a2ac1b64dc7f34e06c464928db22e4bc649371cc7093916a2ac3a4708d71b62ec2fc498c31d235d171ed5b)
(br 194
(k 7 17 0x4649b8ad94236c748c51728c85c8db2fc13b355195149b8e63a4551723846185083d106465270cc9c630c311271aeb4870a8a1c20f55b1fc4dc398bf3641ccc912b3345743986055d064309572d24bc9a96a26e3248ca722ac4e41263e8c32c47484d9b2384234b90b91a429c5589b1c42e45889f1362ac8112b1a238c748e11b61b6498771b24c8588cb1b6344708e92547b)
(br 208
(k 8 25 0x13b0fe5ace325620c4989b09d9c6008b49b618638d4515632c7085c8aa196ae8b593b0a61c64d86325624c6d8ab186384658a09370e324e8c8bf1920cb4645f8e10f44645fad207a2fd450c91862f4658e1172188ab1cc1906d8e64a4958e11861286189b1564d4a28931846688f88ba6e4ec9a87325e5a8438b905fa564d49d94525e1922ad271cc9b8b52ec1cc9d9b20fe36c9d92b25e1b68c8e11172325a89787f4f49a8bb56c474ad8e11729c85d85a93e29c4984a8e11d22e4254b70e129c1bcd909318429c5a936ad8398bf17620c5c8b52321172e438ccd1c21c64d87087329d5b264464708e92ac7b)
(br 201
(k 9 22 0xb51d21a2718db1963841a226ce31b63841c23f8c31b62ac26c7b13b2f436c932d41263f92b1b62ac30c718e925636c7b1c2ad8958d11c24ec3d97632d9919b09b5cc36d5f2b61d25f8509924dc558e10e91c23447b0a147d5722e49c9586d9364ec2d55b26e2ac36ccd13b1d23d8a09a2385691732ca24ea48bd19a19a24c938f60b556d1f0a111f1421e83496a1dc4989ea7623a5e870ab622e3447b0708938d24ec3d0f61c25e893a3e1dd69065b11963983445e9c624c6d8ab13b23e5d89d8bd12617a34462a8a11a23c4f89b1261dd6915b2ec93853a3e3d85d8db17226c558ad8f634470aae32c610b51b6142514ec84d0ee1b649868a3e15a1a93b17a398618e31b61369388356c658509762ac344708e916a3d856c538931eccd0db2564eca4836cb523a4ac8b91f1a23d8bb0929ae1ec5c91d1363855703d96a16a6a8bd18a2e43a8ab945284568950d427c568b91562f43d8a149c658c21886b8b911922e3d93b1c23245581a85527635c3483993b0d11d23d8323840f6ad9725a84ec5c8e607c4ec8e8d710e3845c9d92d41863846b9d91721cc610c436c718559a23847b55c0d435c7b23a16a4ec5c8c306196a35c7b1c20c8fe06f0db2fc239371061ec22e3dab61b6648ab1cc18a4e16a0b11c65a8931ec9a99a0fe45c9792b24a5240f8bb0990ea1f44689518a07c3f8f64d455c9d93d2924bc9592511f2564748b8f64d4b524ede81cc56c709171863d91d2d49393512f24e176a99172ce524958398b91622d4688c51ec9a8c2b4b021191ec8e8b91922acd9)
(br 222
(k 9 27 0x5887b0fe27c4d8b707b29c2b639b5e2e4474ad15607cc3806206536441ab6668c90cd284558e607c2a98728ad880d16a064938bb0334539aa1d44a8c524a4d41b24ac928e64dc9aab65141cccd16e2c4a789b1aa5149d8f61b28e87498638456cb9694c38b50c42d42d4d70b530c56cb923a3855707307315626c5c935186ad8b505a85a8f62e43123aab8e128a0681cc92ab62a92717609d83d98635c5c91d2b2385572d45040f6a0ab60629025055b4a455d1d08112a928b885912a3453d0e94d436c708d15245501fcc356c708bb514196642844f49293518a3f89511d23436daf2aa2ec418398e156c2f4ab1921191542822aa5208c87f064b556c0b5252e185a94156cac8ada920c41934a39856c959172d52502555b1ec689494f41549da3a1da9a83984bc1926a5ab5e0504aa8e62a93705aa524655b15b4f456d251174741cd350620c9a52ed5707b0a38f636d5b2564d4cd0d286952956c730320e69e93725e4ac695250732564bc9bb5e4d40f98736581035c8e8e62fda511a464d78189191422fc9bab63245580d03261d3915b18635c5c8e10bf514938ab0c31c61cc4745c8c32ec5b89308327c4d85e9563d8ad95f05a9c656c708e955435470a6e32438c648e91c2a085c8bb07b56d1970c5543551915507b46474ab657c3547489b23aa08c91171aa9b86d8c91a23a45cb5e385a51843542763989d8c356cb507b2ec1ccd71c216a8e9272725142c4768c50d7344748c90bd16a5c8e11842845388c8f62b4559b2172364ad8ab05f8e63d89d8fe2765a91d09596a1d2ad9861762ac5a9ae27a648e119a0c83f8c307b56c26cada4e0c21c65a9722b66b83999226e23a5a8308e956c184b91925d8e10c569)
(k 8 18 0x5d8939424dc5a88fa3210e5f88f8a124e23e8c8ad97e13e176498c31b613b664688e15141766b8c317a3086d8d1575d90bf0b1764d919a11d3b236c65aba0c4765390c25a83213e30c6db5e11f0f426441a321c64685c88c8c2508d90e31b610e5c8d71c25f89e99209b23a36c6b8e155cb50db33465ad22ac0322e44d85a962ec8b714e2322fdcb09916223c4989508327c53ad20d71724dcb52322fcbb15611f30c6c8d71c218649c9b8b91b23842f4d71cc2d46b9761262f46c9253341cc1ccab0ab2c4384a708d13623e4c88f0c31dc30c9317a5a8c20748db1a2385d90645556c7b0950951aa938b91c2514e595b284474ad1563982853b23a30c6b8e11725a86a8b51a2324708b94e43a4688b11264ac618cb1b62ac708fe0e6186508ab13621c4999a1620e6508ab36427c618db6bc2e4408708e90e24684996216a4f85395625636c7084f9b23a4951ec35)))))))))))))))))))
(br 108
(br 63
(k 6 12 0x1422ac4d88317e0db2fc508a54c42625f8fa508ab32c2c90e17e4d8918ab4ec2fc7d26c55919246136438a54c54b0bf1425c84698629614a598bd35c708c9)
(br 66
(k 9 26 0x17e4dc919191231422fcb90b930c2f4529ae112294c91c21564c41f51d0bf21c32d230b92943a4c30a535c48c2351d17e0bd4c4b90e930c294d70dc4dcc90ab2464645f8528b32e424cc90e930c6b8e63843d0559364645c898a6e12a9185c94a2a66485c98613e294d71c2c38509232321f44394f04d97e2ad1d0e930c36cc90b314a6b8e107c16e2347b17248c48ca10930f6285310e92ac4485089b11a2ac4494a0951bc618b72562acb309b1564c4bf0711564c45b844a82284708db20c15a2886514e48c194929235f42e4598b12fc2f4588e91a218635c708b12554114a136504ab0891664c43e89b18635c5ca3223a2ac438598de53c9d87d18635c5c8e15542c4568d11d24683a4c302e96611ccd0b32e4448e10e14c4a107c2ac2ac7b0be36c6588b9122ac2cc558ad13e118284b117a1ec558962564bc9a91f53423455a466683e17a2c4b91550cd2ac8c9230be2fc5c8a14c407c3288d23a15a2c4919314645c8d21a23a471a76050a7a4a4cd2324ec5c8fa0cb07c4647b246438508ab0e34ec5c94a1723a4c30c314a2fcd71c2c382b4a5325bd09b0559365f8a11235642fd4f09f09f04c344b114e2cc36cad0b32fc3a4ab0d51b65099a1b62345594a1422fcb90a517e6b86b8e930c7086289316626c5b8bd14e55436c830a12341e8749561aa34474a4619636c559314643346a97e1422fcb90b930c6b8e11cc4d497992c68508ab1361365f9190bf4741da988b91f46188f9ae17e2841f5230b72e436c4694a1726188f9ae0082aca52464648e88317e1f4988528892e42e4c30a535c3d0ab246464284b90b92fc2848c8bf0a117e26cb96643a4c311935c1f1c232545)
(br 100
(k 2 1 0x15b36ca5)
(br 57
(br 30
(k 7 22 0x6d8a529e4a89b17a2b45b8a7166194234a513b2a632c55b2222421c5b8ab1b641846a326684a8bd11a2c4bf0891322341bca50d12ad1d1311b626c6a942166618508bf2e46b8e10e319630c568e90c31d236c2397d2aa5cc9b874a464644d86da622e4a10d522e36c43906246262688e92ac38c418cb1b6464558871863782f45599a36c8e8b11725f8d71c2cc8295231561b64d8b91064742846a8db464474bf1ae38545)
(k 9 27 0x378a518a3443a8511621f4254ad17212a408539322245c49897e1b62ac619311623844a4d52844643286da7a2fc408512a62e43309b14e1bc5b8bf11c38c5f8b91963446b8751d2468988b3051166378950bf17c48c599561322547b0510d21f4568ca17e4481ecab16227c5c91a14236c3d89b11a2b4718c51962acbe94ac685889f15a15a5285108d15a3283796629c344749562aa4f4329414c4144a08650b235c2acad6442f455a321362acbf0b115636c618e11aa50b0216d26a508512562f4538659563a42f45597e0b32848e92b26248c1986895612637a8217e1bd190a112a29c708d517a1f45c85091226c650e317e2e4658d113e35c7491aba82b45113e26c478b70be246558a70ab17227c5b8f6136254b30b311a2fc890c312f36c4d87b1965f45588d1c652b3206f1c2598c513630c344b11721a25b8ad06f11a24c74a4629c32c688e92ac1bc55a321b64c4918e91722ac8c8d71c25084d8db1562e4bf09b17e136468a51721725084652330c2f4d71c2cc91a4ac979251255542893123a0de5cc95a8223e4ac8e92525ed789a92925e4959b0b315a0a83789316629c0b08d14a2e4568660de4ac97b221a24c4929555f44ec6d89b2565088b88d1662253713123e4946b92b06f474650d51c230c74a46166314568a71728c8378a11b630c4d8b711c12a658d115a3a4ab12b1b62acbf5d41f426c8d2622945c88c8b9284232919863842f4d7514010cd0872ac6585b93623a6d8b91ae38483))
(br 222
(k 7 15 0x5048315617a26455aaa2c43545ea3212620c511721aa2f45597e1c22c46d8ab186508494a518a2b4448b912a284708ca0d7284355191723447491a0dc131644834948b92f2563788eaaa0ca12641a4610648c470288a517a2645899a30d410b91a248c7491a12b32c689560e92349d8b91ae3853706a8bd3346b8b91568c8768d51b62f4438b117235cbf08b9ae38c748db0db464958e12841f)
(br 192
(k 8 22 0x418ab08117a265550bd4645884c8ad106288b90d517a2acbf0a50b22243e8b915a328588e11b62ac6194213d284449291723a48c91a0dd3523a4a4e68292fa644929310de1061024689f554288ab0cb1a230c74a4611a36c52a6e1b635446a320bd1da30c6a99a36c650cd18636c559192841ac958ab1363546d94f1725f85084d9662f4d71c20f80a4bf08e1942ac870cd1122548308709917c348de1d22546891a19a14446ab22622323b45899a3e86588d156528988db28448c718ab4ec20c438bf11a4644d91f25ea78528a117e26cb90ad0ad26c379232b20bf4747d2762349b85ea32294464a10b32561ec688d515638c6d8cb0b70ca29ca092b1da4d89ba766689188310e1f45f92f14aa78508bf1365c83e0db2fc5c8b30b920c3549b1192ac528a109b91a9d86e30c2cc529ae3854b)
(k 9 26 0x512322846f35e142a08b91d24ac5e8a70d12ac4f425847102654a98511721984989b1422acbf0a094a2844a8891722f48c8e11aa4f4650a12322e4708e91a2468768d51562dc708db20c24c558771191ec148a391e156464330ab0ab2045c8ad14426c4087b17a29c4a8b9194284890ab1c63a45e90e13638c5597e12a2e48c8cb1c23447491a156354768e116e36c8373c1441ec8317a4ac748418895048c8a712322e5f828955232558528c515a1f4448b914e254650db1c230ca1095172464658e11a23a48d67c504aa89b1861949193b10e4745c8658e31d23448e91a0cb14266a6e1aa1bd190d12ac14e2dc558bd3348c8a1172418718ed2323546d8b92fc30c5e8e935c7081944f45eb224acaa8de12626c958db2fc1365fa8212636c658a71369b85f88e07b1bd230d10ad144ab0811123448e8d71d24686b8db1c229c7492b284354558db46445c6a8bd18a1f4508d71723848373c1f44188714223a4649b0a1294344ab1862524948c9ae385b703b88f2fc3351d0ab21c3a48c8d1234234588d12629d83d8db1962ac6f0cd1f4334a107b2822ac4694a16632cb90e930c7084f8c317a2fcd70bd18a2545085ea6235c5c8e120dab07c26c919312322945082ac6d8e31965045e8de2243448c8e92342cc5597e1aa36c558b717a418a1334234528bf1425c8c30b335c468b109619436c9b0a24ec5599a1069b86da321a226cbf0538b31566693b2322f86688d2762ac5f89da82348378fa22e36c6590e15a2f49a92f11a2c452a9e1412fc8c88311a8e84d94208348c8c8a12e46185e9ae0f88c84d8b92fc558a51312842ad3b0bd35c3a4c30dc7089185697e16629c4f8bd16217e56868956668a107b2822ac4694a2aa3b4508fa16620c4d89f2e42849184d8ab4c48c86913b1f417a989721b8c305094a6b8e16ad4b)))))))
(br 48
(br 162
(k 5 10 0x8b9b62525886197a2e4768e305294156c6d9923a4688e1)
(br 186
(k 9 20 0x554a085c8ed465231a2384890891aa94847c8914292844a7a0cd192384890d42f54926a1854a446461529224594b886a2b2aa84491f524334648b11c247d2526aad86191d1c23a45c836c7199a3245c8e12249aa9a09b0db1aa669121f45c8d72463853108914248c588588db1aa988b90cb3447085d9923a4510bd11255c32474a4618647c464b9149246668d71174ec2e4bd56c55c604509124d432474a4623a1c66693b5054d09da3e4ac509231aa36d310bd1562842245092321c204770ab1b626c991572461dc6f1342ac6d92332c5f08f8e11d23485c98a1f428c771aa23447c958db1aa3846194d246a581d44c8d21dc1dc651562353b15719a354468e10fc36c718e924c2d4cb0708e22e47497a3d81a86a8e91925249a9422b44c8950d11b6384648e9144324708e926232d2308f8b71065d88ba462ac718db11932c3b49b17c18a2fcb117238c708e91ec2e4718b7142314748db1253246a8e12252705f97a196224588e31326686d9aa3b4648e1172528508cd29231448ced13b4c447ce31d2384b3)
(k 9 20 0x26232c294449b6262688e31190c536c6a8b117a1627688c9721622e5290ed38c4c4558e33454b1732922f42951f3241da61923256232988a49a2282344e31231a2658db06897647cc949c708e9058a3a36c768a517a354464b9123172618a494123e6488c8e32526b94923226e6d9921ec629311661727685e9c623a35c618bd35448cd10b318638c688cb0c936c5583e2323b45c9291963246d8e3149344b555c3242e51f13134436c890711ec2242e48ca3e628b31c611d2c45c9da1a23246d9aa1b6246688649aa1b6948b91c616238c659da19238cbd2d5271d2385bd1191ae1aa314db196196918aba3e2f471855cb11c648ced05934430c508d12e4292ab94126e47c9a9921da30c36d1726247c9489497a2625c86d9aa38c26c558e3344344d71193254b0929da284bc88ca62262689490d12e44488c917286524958c32644646a88c9daa085c8b39aa948a08d138c6d88c8db23e64a4e38474b1a12936c918cb131344718464ed1c632c6d8bd22e344918ac9191a26aaae2826481328c9da4a4658db1c61626a8a48e334447cc952c246688b917a38c2645c8e33b44d4c913119236c5e8d1355271c23a581)))
(br 192
(br 36
(br 90
(br 82
(k 2 2 0x4a4718e1)
(br 93
(k 6 11 0xd11923a44c4509721c62e4508e930c26c6484f8c92e41ec718e930d5713135cd1246324618e908d132324b90c921c598d752cd513635c5e8c517238c768c91d2938e1)
(br 183
(k 7 15 0x2243d8b309a2523848ca3e23e264708695243a4bd0b313630c988db2844c4cb524448e315636c48d6509f1444c53b0e31a438c930931c63d87197a172598cb1cc24c648b91422ac6d88b9862f4658658c31a4314d71c21264c55b12638c9da9217c4487196648c24c748e1102345650e91c236c619421da38cbd0ab186344648e147c4d4cb04d4b)
(br 198
(k 8 20 0x36c648e924c7187093147c6884c8db102385490e92f44c4448db284a4ab64c471838c748f64985f09a22438cb30c5232204709411a23a5650b32625087197a19234471a3e16234470a46ae8688ab1864a4648db1d21ae3a4bd1c2938618e31a236c648e9262262284b91ae3855708d11265836c748e324c3a4bd0d11723851f0b31c636c688c91d22e470aba156344718db1923a435cbd1c29386d8ab16638c748439a23854b0e91c236c6194212636ccb04c1126a8ed16210e688c91d214234498972384370e116e1a2204588d218626c598db28447c448ed1c61f8618e313636c770c31c63a46d9261d238cbd0db32c73)
(k 9 21 0x1ec3a91f25218618cb10e924c628ed0e92cc7186a8db16e448618d11b62cc718e91922623b46d8e3464172324ac99a30d230a1102344648fa35c70aba1661ec448599724c434498a3a48c26c8e8c91f4324871ae385570c31a238c588cb1b63a4648e149c9b1b62ac5987b0e31d24981a8692a6a48988e31a23251f07b2f40fa508810a11a44b0b12342c4348719263247488c8e91a2a48598db1d25081f59517f2a64988d12c3a45097aae8748d14f42843497218638c7713132c30c9194d2622245987497a38c2e4718c947c30c748db28430c7492632d4b1c21a22ac619291312c4658db1923a470a4e098988e318a34420c6189b1b65083d8ab1c62cc74a7618638c558a49a23851f0c31c63a4930e31c23446d8ee1d238cbd0a732c7309323e23e988b91422f4658558d24ec3b4718e930c2ccd711d0e35245c8a11b62f46593b0e330c2e4b30ed35d4b0d11d21726595b1b6126718918d51d26185c9661da6ba4e38448c3a4718f622424c348811c2a485f16616630c718ab14e8f849462926384748d15943a4bd0b312630c6d9420e330c6d8c91d21b6a7868a621425c8d71c2ae85c99617238c688b110e32c6d8e91921666b8e149c1f0ab1a238c588c91d236c36ccb0c512f38c658d116236c6b8c91d2ae8e11cdab)))))
(k 9 24 0x1231964649486b9c6558631ae0cc344e31062e42dc718c51aa4d871926ae87696630c334db1d238447cc90659a22cc948c31c636c708e90933252701c1b8344bf17230c8b8d70b918638c558559a232c0709199638c8d0b90e2204830071ae34462942324708e952c1ae558cb0bf38c32d2b0ed2cc618db1c23a424cc90b3252156688e31ae4ac6188b9b6324708e952c36c48cd10b92b26587696630c648e10d138c7483e1b6262688e31232f420c6b9da1066a8e90933247086ed588c91f1c63b4688e90b9149344718ed1aa3a55d1413242fc628db1c60a6689372461b66a8a69923a52711f1233445e8b918638c20ced1923a54b1c25d85c8659da36c7186d9aa1c6688768b90c52528b8d51b617a7186a9a2a58e91c23247f0cd1231b62ad192622f4768b919638c354719a2246648e11d24285c8449b632c32cd11c6132524948cb18638c354db0c51da2f471a320086a8ed1a2918918e31725f86a8ed0d5344345411621aa948cb0ed38c4646a9171a22c435d2919638d2713725645cdb70c748e11372aa4d4a194d32473))
(br 24
(br 116
(k 0 0 0x0)
(br 112
(k 0 0 0x0)
(br 147
(k 9 21 0xc9186344718cb1b6428130b118632c718db0ab1c668849992038e34648b8d518a5546594116236c6888c8b148c9b8718db1725f8c91cc4c48f8e31b6246688c91aa518718b923e48c689370bf35448ca09925d832c48cd116630c6d8689c61b66480e1861da718b118a136688589963246d8e60db314689230e32f4648d528c3142fcd51da2e4718919a21aa648284c918a36c768e3123344730b923e262688bd1c64dc648d528cbb0b90ed464465171aa38c6d8719a23247f70c344718a68b33142f46892322e166628db0c51c636c48c5f9a2128618c51c636c48cd16ac6d1191b66a8919413241f0db2323b45c8919a21722c46597a1a27186d9233544d4c90c51da32c6d9231c62b648cd11193246a9460e3344628db11945c5e9231231ae6a8c91fd4b0d519236c619171722f4718588b93b42ccc50ed11d38c58871a521da5c8618e31a22ac2f52307c2e4cb19236dab0d11562cc628cb0ed2e46d8c91fc17e718d51a236c919170db3144d4c92ecb5)
(k 8 17 0x224db28436cb1246162658659172e42c45b9a238c1aa2944291736c918cb13134471b560a136d29246504b123232c5c8b328630c4c4d11c6b78768618559da3994122e1b66a86aa460e6688618d119638c6d8618d119636c7189e5a8628d135c23e719171a248c50c959171a248c6d0d7354071311c62e430d1f1193546d923123344bb04d8b3464618b91c632c35cd11b648c7f55c55ca09921b62cc588b91c632c688769231a2354bb0ed11f38c8b8589aa23a688689ae3f8989291ae2325c8a111945c618669b617a718719233443446d9aa3685d89b3243b4618cb11936c718d50771426888c8c31962c4284db1c63544c4719a235dab1231a23b46a85e8b71aa3b4688e3334344718ed2e4618d75bc64876923192262688c31ae354bb28c06b38cd10b348c262689564ac4647198624638c2acd113c45c688ab1664ac918b11fc658db09b3242f4718ed09b3544d4c913b35cbb2d54b))))
(br 0
(br 93
(k 7 15 0x9892f1b638c2c51f14d324918588c935448c47531344bf3551d0b920c50891a7626a648c30c317248c508d1119324850d12ac48c5f8b92762845589a99230ca3068a3e38c768529aa23e6496a1c6344d752c3546d862a2e17e504c91722327688f9c60b94c4d149c748e1)
(br 183
(k 8 19 0x24624c61a765cc1dc718e15242f83b9661622e4648e110e8f84a8e92f424c598c31b6508919960b238c928e10d2264a509b166324688e112632c618e31d2428958cb099344284db186384718e91920386d895ab650c9d8cb1a224c918b3186384648e91c6398658509b650c618989a238c708e91925188e92923245c3a49324a4ac918618e31b638474942093204228d159438c558c31624a4648e147c4a4768e92f445c56c988e327aa49252462764d440aca2463847494218638c708c947c4c48c8e92f4370cd172658988e3156344648db1963a47090a2523445592b18636c48c589961a26b8c91d23846d1b638c408d10ca22438cbf33432c718ed2e42e4831291a22948d0d11aa5087691917e4d8d7186324748e128d4b)
(k 9 23 0xee6d8d118632c71812cb13b448c508bf2e438c38cd116630c6d8588b932c4f0cb26e5092b0a2474aa91736c558d128226e718658e31b6355190ed1a29186d8e31725f8e63847483691f3241b858858986162658d11b6384648e90c3192344658db1d238436d3155c464e314309b38c95894a461c6988cb0ed2e4648db1c23a5270c31c63446d8c91d22323a4bd0b918638c6d8c91d23454b1c21862ac688db1c23a4474e349c2e4cb0dc32c4c8d117230c648db1c23a44648e9c6278448958891b6ad9311a20b11ec324896144a474a4611a24c4c88917a3445108924647c1b644a921d247c7b0c91d2498628e95345e931196ae85c8891b6528688c919636c748e1262ab8708d11923a4988db0a532d270c31c25988e9c63996a0b13b44489191d34422432cdb132132689491c6668718bf1da30cb91aa23e648e11d25186585c8d138c8b93b2561a2558630bf1962e476a4615638c931191da38cb30e330c1422c4cd36c748e10ab9b66480e24632c4c4d11c60ed38c6a8c509b1ae688618ed2e48baba1172849891917e354db1923847484a4989252564648e9b645c9186a8ed2cc3b46695610a6188c8ed38c2ac719a21da1da658c30a136c718d50ab24638cd11ae518768e31b63546b8d12d4648e11d2a58688688ed2ac464c31b62cc474e30c31a26a86d9920b130c718559a21a2658c91b65a8718d124624c5587198632c648db1cc708e949dab)))
(k 9 20 0x504d124635c618a5252464588769724dc48cbd0db31435d171aa3243b44285898632c354db1c623a35c4d9a219630c6d8e31a235c730db3243243151f1da38c6a8d12ec46448cb919636c718d11923f86a8db1da38c688689ae2826486588f9c645c689230a11ae6a8a09920383e1b62ec649230b11926a8648d52141ece312b3b4282279a204c0f86a8ed1c636c688c91fd870ac9a24645c8c919636c7188c91f1aa36c718c91a25d85c8cb1c63446b8db1923f96aab88c8b922e354718db141246354719a229229c5891f29a504c91170b1344768b31c618a196688db1c623a1d4ed1b436c8c9aa2466483e2323245c8a118a32c6d8988d51c6688658c91c65e96a938688ed13738c2b45889b9723144651717a48c7f0bb17a2cc658db1861a27188c9da3688c8db3542ec8f9921a22e49185fa3e38c6b8c30d73b447cc91aa518688689c6294658db1861da5c8558cb1c636c38cd113c6b84d9921b62f43451d14a35c618b91c63b4344c92ecb552c748e1))))
(br 12
(br 204
(k 9 20 0x14630c6d86d15a2acb129222436c95923112508990ed2e44c4559a238c45c6a8c30b14ac4645c996264948508b938c19a98866a824942ad1d09b22421d233442fc3353136d5d058a3230c45cb91324a4658db1c617235cd155c25e48c92ab64dc50d1f26a64856c9592345c2c4cb1ae30c2526d9aa1965c8529921422c42848f9922e4bb1c61122e4ed1a2a282cc3996230c5c8399a24a42fce30e335620ca19230569a23b4ab0ab4ac01cb30e330c6d13b246344cb09b3246d89885f9a245c6a85c9da4a4474e30b11c634438cb9252172618529961e8db192518648b90db314464ed2622cc918e30bf35448cd10d51922e46d8ed1c61926886a8c91b63b4718649a2428a18e31aa45c688db11948c4949a937282594918d1324730b90ab3b4718c91a2354a370c36c264bd1da38c56c9191f3242e4718c91da354a30c92466887a1aa3b4648db1c61aa6883e5d8768c313223e5c9290b932c6a8e31b61c6688768b91864a4658e31b61366887a3247f49c708e9)
(k 9 27 0x1291231231da51a3219a2e4cb0b13444bce308914a2fc6a9b60e6648070509b6354988d72762e4688cb1c630c648b33546b8ed1722f44989b2861b66493b15630c658e30b73441311718632c718c91da344730629b630c988c91a238c6584c95612b2c49189917230c648d119638c1f0509b62e4648d119638dc301c46420cdb172324658d11c6d590a1da17a0f862a2e30c6a8db1c6324688da2ec464658a10d745c6d8d51c6344648fe0cb1da5c8871b626c688a507197a8e88f9ae17a8b86d8b331436cd50b11664ec3b4c31b632c3b4569c6354262559a2038a30b9262504508285231968c8518d536c618769c60891aa988e334436c6a8bd2464c49d8e30e3344558cb1864285c8cb1b638c6a88e9a236ade05ca461ae61a324c43345c996162354db0ad16a7184d8e3344284918c31172e44c93119638c38cd12142e4658c31b638c35cd11b4232918c32822849889a99615a314db0ed38c48cd51311c66883ed58c903e84098a8e8c31ae2e448cd10ab3b44d468889324bb52c38c768469962946189aa4617a8b8b318a3541724ad190ab32c718658e3344071b61266483542cd234642c4cb0a138c262558cb1c66884d99236dab0ed19648c6a8db11f324504e3123344bb49c708e9))
(br 204
(br 24
(k 9 24 0x8c8529962ee1ab28d5b0de6d8989a201c262688a49964a48c8c30a136c6d1c61721c68c8bf1561721968c8ab26e172918da1a238c658db2d438c658db156172918e622e474658db0cb0b95646d85e8ed4746d11915632c71a760386a8599da38cc30e31a26b85884c9da3546d8e31a25d8948a126222e5c8cb1b638c688689ae3faae15756c9192b26e47c9a9920b930c2e4cb1b611d36cd51da324718d1514748e1046523186588599aa2e43b4e31963246d8719a21862e4598c91a238c658db07c2e4598d119638c6d86d9921e8e91c2112ad983162136a38ed0ab29c29c3f06315c29c4d89a172358e30db1c63a4649261b6324688e11d238ca10ed1c63a46297a1c65249b9191c28f88f8d132c1f1191c615638cd116630c6d8e91c21b6648618e31b63a4708719a23241bc2b89a1621d2948c51b61c2598e328438ca49372323851f0a723e3b4718e918a5e83e0e33444a4b318636c708e9192e18588d132c071b42e4768e318a1c6688cb1b63a4708c91cc518588b90993b4718d10bf3544646891f324748e11b6344bf0c92842386f15a1925c88326e162324bd1561327686d8a1314354648db1da38c48cd11b4232649312ca51c9491f17a314768db1c6246688e617238c768c91a2354a31c23a5c305ea3e38c8b8d52462ac56c9191f3242e4718c91da354a3131344748e10f436c719171a21a2919371563b4324aa8ad2f421c5c923314748e107cbb0c31da4c447cb912332c6a8e31b61c66883b51911938c8b8d51b61366887a3a4708c91fd27)
(k 9 18 0x26248ccb07b36c1b65089b23e24c919122641a4d10cb1663b4b91c62463b44c86596236c1728c8bf38c4646da2e354334558d510a35cd10b10a132c2ccb911945c618db1c60cd2ac5f8d73446a8da23e38c7685092948c958c50db45c6a8fe0ed32c8c8e31b623a35cd12d55d0368cb47c30cd50d536c214ed0b138c48cd10bd1aa4646b85e9723b42b4e3123344c68e623245c6a8db1c63447f09d9da3546d8e31a21a26b96aab82ed19324748e106d8ed22e38c2fc509a20ab464658db1c6156688e600847cb11b65d88c9da17e718569a217e6a8020dccb1620c668929001464598c31c636c071b4708e913529a2948f9921b6354688e11d21d236cc50ab3b429c768c52f43844d8c347c48c6899638c324688c31d236c708ac8db14a658e36ac2c48c8d11c632c6d85f9231a22ac5097614a648e91c24283e17236c718919a22ac354a10a5324748e10e6c687f055a56142918559a24a4598c31c636c708e91921aa3246d8ed1c6192688e91c25d88c8cb1c636c38cd10a5324748e12144ec658d11c636c3448ba463847489a94d14a648e60d5464658e31b61c6688e11d23247f70d27))
(k 9 24 0x2c52b2248c8bd1aa3b4a1931166ad9530db4a428d3b24632c26291972162688e30b11191aa509431322cc918b9025252618588db32c4c4d11c6398658d11122cc6d8b91c65a8c90918c3464988d711935420cdb1963b47186d9923454511718635c6d8919a22327182c5193b436c688d73541968f91d0c345c7186d9aa23a688689ae3f86a8db17235c6586a8db196628618cb3b43b4e30e3344850a4ab64648f9921234642e4cb1861426d8e31aa2926884ad190ed32c618509b638c6a8719a2d5847d192864ec9885599630c284db11d38c6a84ed313456f19217e474468a115626a504c918635cbb28c464618559a22e4464e308932c6d8c912318a38c768c91233446b9765aa961c61b4246519431c68c891a6222e1b52b0a332c6d8989491c66888f99218a45c9d9231193b43b48b9721626a8cb1b6344648e6688891ae2944189b1861124c8a11662e4464e30769864ac988449962e4718718ab344131b623e648559290a532c508c31662e4474e309b3246d83e0b348c629432621727192b19615638cd119236c372d448c658559a22cc3b4c30bf38c648db01c32c32cd111f2cc464e30ed1c6618688ab0d730c38d290ed2e4344cb0c316632c718b69a20f96a25648c718ab1963447309b3246db561c63b42e4cb14a1ae6185ca4645c598d518a36c648fe23232c2f5172463546d89291f32447ce3123344bb49c708e9))))))))))
(br 186
(br 60
(br 112
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 147
(k 6 20 0x1531ae27d4716627cb2a566591923a45cad93d0b93b43346b9860ed464d518a05589f54c4991217324c65a6228c6a9a22563b543056a3232c8b93148c2465e9c61a2648db)
(br 144
(k 9 22 0xc91aa1ec768bd23e20c4ec8f8d72ac91876986141344918d51863244aced55c598649b61b617a8e8688c54ec9894f1ae1aa36c768c918a34455166b787691d17a32453cbf166314988d10c32e46bb3e1ae6584d9c6232354688d71062cc648629b61ae718cb26c558db1862cc315230db1da47c9194a23a324688db1422a88fa9e35c659311c6ab8370c92aa5048c8649365dc36c498bd1668e86da9e6489b15630c6d8b91962cc47ca50db53c370ed1aa344648aa4c46b8e35bc232768c918a2d26893111f2e4658e31aecfb5613b2ac2e4c316636c5091f0ed32c988618cb35c71b2617a23a6a8d117235c988e314127a648628ed0d14ec5e8719ae1aa528768d730c5c86d992c38370ed1aa2f416a6a8bd47438cd70d530c5c8c95bc35c5291717735426cd10e32ca8e84d9921da32c6d86b9a2354648768e31aa2ccc36f435c7691724638c658db1662946a8768d730c48cc90dc38c8f8a522e354688c9154324b964c5b0d11ae2468b8e31da3542948e8d10e335c6ab262624ec6b8e31a2ab8719191aa618ab8bf32426e4f4c91a24c45e8464ed30c628689aa35d9f0d12e48b1231a23b46a8b90d13246b94623e38c768439a22e43445c93d3242f46a9861a29884c4d135c73)
(br 165
(k 8 19 0x7d0929c68e838cbd4c4628d51da24647c8e8d12e4252509ae24623e658e311913b32cb911725638c8c8d21724647d31614a36d310e31b63548b8ed26c3545285f8b136c5b85297a092a46464872622945a9c62e51d06ca4a1b22cce326e4c48c9aeed835c8c8b176c7192316a2e448ced30c5c43454132451c9894a364cb18a4ac6d91922e3544c45a9a216e3b4b90bd1b26186c8db1361b6b293b23e2945b8b925230c4a4bd0bd24671a3a1a26489788c8e31a29d9370bd4c4649ae1b88b8bd0db3646a85b9a21062b2769721723e85e8d930c3646d8988d93445e92912338c61a3a27638c504d126e4c4d7141324550509962da2c4a79b6142162499432462cc6b8ed20436c891321b632c5b8ed12535cd90ed2e44c48f8892a6688c319238ccd)
(br 100
(k 4 8 0x2ae56a3a2e4ad92526a4f468923)
(br 171
(k 6 10 0x45cd522e5286aa6e5545f86aa321965c85c8ed1c66186d86a9621b2768b52622e42522e51f2f468a3a1412529d92f23e25e719191964c4d7)
(br 174
(br 102
(k 9 24 0x4948f92f32a2ccad92b0b314a3544d8d75b49184d8d1474618ce23a32c4f9231b630d3106713632c618db53c1ae33a760045349891724656c259c70bd1c6438688e3232bb8768bd53c9d8d513735c6d8c32acad9192564c46d8cb36603c118768b71b64d8658db17756d4f0bd1b638c5290e1a29d89d9ae30dcf0bd1ae262688d523238c35ccb1b630d8707c2f4688e31da2eee38768be3544dcd709b1a238c8709f126a78c31b6232504588a119635c688659234c45ad1d1b6cf86b8d14ec344719171aa35c65832d2353c618db0d74ed6f0dc3b45b8bd1c64948c9171aa36c36c5c8e321c5ac68a3a31651c4d95332a28e26ca98b924aac82949b5b44bca99470ed26d7709f53c54c918db09628e2f84626248c528e321dc318635c35c68a761da32c2acd11c63546d8c313b35d930ed16e2c46a8b31c630c558db19618a32d2361c4f0cb0cb4eca1923112264112768d518a36c4ecd73643b4b9131112688e310c162949412622e447ccb0cb3443b5191862a66d8e316c2e4474658d71aa6c9190b136c36ca0aa61da355430ad1666189894148c4c4d11c6bd86d8509961ae3545b8ed1b66c8588a130c50498a4622e3546d9121ae4c8769720cb4c45b9a238c73)
(k 8 22 0xa39410d1474262a094f2fc45d372322762b48b84c4d123e3548b9361a43447d0d91c62048b8db1a23551d5bc3b46a986276344295372326ba7a4c4bb92924a4dc1b29d97f1361b2a394a0ed294aa8692dad98928a394ac5845ca521c26e9dab21a23e84c4a524a36d4f23222e3546d8ed09b38d1d0e3123354c30d924a3447191935d9312323a35c32d171aa1c668af626207197a8f9412ca4651d1ae0e34c4d111930c475171aa2a86c86186593b48ced0ed4746297206597113e51c9294a1f4689a94ec9b89d936554b68a08bf26eac9190e31a29884c46c91948c619372e41c617e5e96205a9c64a4bd10438d610ed504408db22e35468a3a1b24dc689aecf851d4122e53c3e8aaa6257c26d3714121c2766594a1b236c4d97e1da4c42c4e348c17e659721da2e46c9861963146c8db22e8c8628d135c73))
(br 180
(k 9 24 0x5dce393727a1da4d8bbb164d426d1d0cb256a7865a62159112c59c72464a44dca3aee4d426d1d0db17a988768cb2563554f0d11c643b561da9d8c31ae0bf2ac6d9352464c48e8cb25616e36c9591d1da4d8768d14ec3b4658d51b6a7826c2fada2824f58b28e1b69884da3a22e51d770bd1aa3453b0ed1aa32c6da9edb84d88f955564bb98b2462828e92b0d14ec988cb0ed1aa32c6da9ec38c31ae0f84d8a4b164d4a386da623168e89793728ebb8628d14ec3b4658d51b6a7aa6acb1621c9493524617ca386da621368e8979475dc31468a761c632c6a8db53db718635c36c688b723e3b45e8e318a30c6a8d767c3448b92523e4745e8e31da30c6a8d764c3717731636c658472ca48c8e85b8ed23a36c9b12f10e57ca38a386b166bbab21aa3453b0ed1aa2f46da9e30c6b84d8831964646d91717a2cc718c51aa30c6bb3e13628ed98929372524f49592367c5658b26a2828e865a621a29d849947276bb8658d51da36d4f18635d8713c4dc53c6da4a534aa9492322569e9350cb1b6988b5a3a30c6b8a096126230c688c54ec070930d71ec4d8ab2622e48c8cb14f4ac4a4659b61662b48c986156224d11c60ed1ae4989b1562a695876a862e44c4d109314a6587691d1b632c5c9061aa2dcb30d930c32c618ad18a2e5231c6c98861ae2526d9191322c45589b25650c24d231723444dca794732c354768db20c4645b8d52cc36cc31c62d8594db156126659230ed1b632c628d7364474988b11b6448598ed30c3146b9322e42acd11c6bd82c51f24a4a4978b918a45c6b91916e2328e9231413b42acd512b2b6564a79b61663b48f98638c73)
(k 9 25 0x4648f92f1174945052b26a48c2dc6d9292462f53113735c3546d95353c6186b9194ec2ac9d8d147431254448a101e29c478449234c44f89306b2da27d7712f2a650db323a1b61ec8708910629c4789f08c3b45b8db26c196918db53c4653b18626e6b8aa0f653ca08a7b162469588ca76194538d70b92f44ac9285ea5247c355195b42e4689194742f4719191b630d311844f44bd4124a4a46b86ba764645848b92f24a34436ca123e1aa8cada2e23448ca3a19638c6d8c34c4370e31963b46a8db23a08c3b45b8db26c2246592314162db30ed1aa54d4f16d1c623c988db12620c17c0f0ed16e36c9b18b0be2f4988463168e83d94753c3109b09b344718a51b6438c31773162e69b92b23a54ca186d8be51c5dca191f24662db317728ea783d8ab1c636c871861b89b9ae2329d8ce0cb4ec599192b614254c59a5650c315230ad9b6564a19022244c8b91a238c4313b1da1ec5992b12936c4d8ab18632c36c6596214f36c3b46b8d52561ec4f8ab1b66c89b196196315231861b631459962c988c9321da5c8659a238c5b0ab1aa26c8b8959532526d86d9961629d86aa861aa59853cdb30c5045f8c548c35c990cb2e40f6559a238c73))))))))))
(br 69
(br 102
(k 0 0 0x0)
(br 48
(k 8 26 0x23218638c529620fa568c513635c3544c8ad162142629190509c66b89b1da0bd47c9591730d4b0ed2e413d36d4d1025c4c29772324ac9291d24622ea593b17a59417e5d8b914ead9925a52f2b645c5f8d71964649593127a48c9488c9aa51c5888b98a1868f8a49723b43b4e35142c45289915a2fc509310a52f4504c51360a14ecd71721864746a9310c526c6b8b967c354618ac9da3144ecd7172c389a85fa46474c911d0a13549889b0a531448cc91ae23a5caae9082f4a118648c8c8619aa0ad4646a949252224ed1720b914e5d99236c71a4e17210e558c9344748e1)
(br 54
(k 7 26 0x6597236c2e4e30c52625e8d51921922acd11d21ae32c4744751f2764ac5b8cb1865c8c50b145c2e4474254b94644c88cb02294629da1994f4c911935474835cab192688625c53d2764d495925246474a48cb1ae264a393123e2e48c9291622322b4e30b10b9474ed0b931436c619aa1ae324d11d2b48e1)
(k 9 23 0x619aa4c4918cb1da15a7188e8d72622851f0d734417a919372e4534c91d23842c48c8db1da38c5c88b9291322f4988b90cb1868f8ed0ed38d871a21623145c8c311938c6b848d191ae7686b9a2a584c816ced2c436ca117a1da5c8e31493442e4688e31b648c32c6ba2e16232ced52d270bd07f38c1fd170d71b66a89492b048c5b3b5191324c42c4d51b623271a4e70c3b4659431aa1aa6d92323e2f44c8e30cb1c65caae17e68b322460a5354db0993b4284569c64ac3b51f0c513b3b46b91d17a1b66aa961122fcd10b905b3446d8e317a48c16265a2e1722c4ed1231963546d8bd1c614668a9693b023a470848d5b324310ed0b14646b8d518a18a6588e9b61ae7187197217e504d11923a470a421aa17e5888c9da2245e8990ed2e42ae5c8a117a7185c9192621626a8db11d38d270bf3444c4475231232327185ea2e1626a8d14745c89514a28435cc50d72f49585c8ad11f314474d10d72f44752b6ac475171593541965e8b118a45c6a88e9a23f8769231a2474474bd11d4ac8b88c9aa2a838c8ea464dc958db0c345c768ac9aa3454552c46418a8c9622ac508db1c617e68a4ed88e90a527a6488f94327636c32d2b0e31da35c9b8d51b623e95a961726885ea2e292344475412466485e8c516217a2e51f1da38c4f4c91a2a288e8d523232c6d9231411192c4559da45c504c949c74ad257432c918db1c6474618ac9da35c47cb91a224647c354c31da14a6289d9ae23a5c86b9a21aa38c30cb11da3145c8d10d135c550bd1b647c8b8ed1ae3447364c27a9188ca6e6485e8c31da2766284c9ae2e41765f93d32435cd155c1626a91d1da0b132c6d98a23a5c89b95b27a648649a235d9f0cb22e2566a8db17238c354d10db13d48cc949c74a423843d))))
(br 42
(br 108
(k 9 21 0x568cb1a23a4ab23213611d1b4288989364643087f52c3444d8bd5145c8d72fc282929312461a23a4ab0ab1b6354bf2323284089911e17c5591928a21c618e10a535c35c5697e3783344c4ad52cac94517a0ea2043e88917a8e8b91ae384830b10a532c568d717215a2645c94b2c2aa88ca922922c4510a7196474718d7204748d11c24683a4c328a1866b86a8c51c648c4dc8b9ae528515232e4988e1284296494a294a648256a09551963447495617a26c2b45599a2e46b97e1568c892931246344448950d11d2558c51722b42ac6d8d52fc8c8ca1c632c9b92b0cb48c708708c35148c85e9ae26e48cac9310fe6cc9d85e9ae184518e10e930d4b0d72fc6f17a2dc5391d3343e88ea621b64d93715619a5f826cbf55c4751909b5145c8d71c241861871a7635c8e9591722c2aa866a922464748c8e31aea08a48b11442e4658e31ae408e91a23848d0db1364ec4ed5728a1666b8618d511736c7194a2e4988e128424a384a53256f)
(br 116
(k 0 0 0x0)
(br 144
(k 5 13 0xc323e50d1923a45c30cd509598a6588e9b62467188f972262262af94134425c529232aa648e1)
(br 112
(k 0 0 0x0)
(br 48
(k 8 16 0x36d291621aa8c8629022244c8e313b23a2f44386a87d4c46289b1aeab8314db1312c435cbd1c63b5450e32e416a56c55ade2fc6a9a238c588992f43e91913613230ced23a14a6a8719ae1624a42c4cb0c5204448991c66686184b9da2f4b913123e16a719a2a581426aa322525e861865a525886d93238c1622ed1915a5244c9293b43b4b90bf1566884a4b11861da1a4cb112262354d117236c4648e9c65aa4e23a24c525412324ec9184949193b14e5dab62f4c9)
(br 24
(k 9 23 0x399aa2c43143346a93b11a5886a9192856f16a232768719321452c4bd0c313b3b4b90a119a2f456412a769862944a4c2912588919191865c8959232624c85c8d71da71a9613e2dc5f8ab3440d51cc62a3214a658db0ed38c1da398e32e452cd10b10a532c5c8e31b61966896a19636c599311c63446a94612b464628cb1722a6688db1c63f8ad98523a2f4a09291b62ccbb93111945c719231aa344bb49c3446a86291728424ca49290db284cd1da2f4142668ed17a408688d211d344991190a535432c6d91d1c6668234ed30c689621c613b464ed14a27c5b8c31a25c81468c95b3b4ac9491124a46a9310d528432c9197236c2f4e30558e638cd111919a1626a8bd17232c718db0e3345ab49d9908924a1768c9411a26485c8c526e4ac8c8294c545c8f8919aa2323b4718d51fc2945e86d9233545c8ed12338d9300e3246884f4d52924646b92f2561b66289917247c48ce30b11c64aced0d723a504d108cab6648b62c4a093715a4745e8554e348c315171aa1ae688c90561721926a91f1c6232768d12ec0381f1b448c354b113247c718589da12f3b4919722b6648aa8e3345c355cd584c8ad9a2112768d517a0db3346a8bd23e30c9d9232ae38ca1099149344690db1a22f4618e21c6408668ab1422d45f95708d1425145f8b52943e894986504689621da38cab84fa8a0de8c8b51062846197211955ca2992b78768e314235c3351922e314334db0db1ae3b4284e31190bf38cb90db314671aa26238cd109917231458829dab2326d86597a38c688d50bf17228436c234cb2763447199a1a21b6508bf1aa4d8c31aeb794618a2e4508b3186232718db0e33446b96a2322846d8e323a48c8b8d5131344bb1231b62f448c619da35468868a3a1a26b8fe3254b08c9da32c6d8bd1c61b66a8659a21863b4474e311d4ac658db22e156688e61962e48f8e31a2354a30b923238c8f8589aa344bb08c92356cc949d81)
(k 9 23 0xc51a4b10b3224a48990cb2e4718719a214936c658d11c6398224bc9592c45c8991a238ca312b1b68c867c2c5ab17a45c628d519f344a302613638c38cb92562ac38ccb1b628232cd10b919a2f4718d50cd344a361c67cd58ed18a18638cb91b63447300e2322c432ced18a1da718948d517e5548e91922e6d8659a2558db19653c598e30e31a2438688b61c6344970e31da618948e3294344d70ed1a2355ab0c31da5c8618669b6162768bd1c635447c659a235ca361c431310d536c658e30e330c32c71a464dc38cd714318a8c8718769965cb26ae86186a9b632c918769c61c668aae0cb16630d1717a2e49191f1da232718d151423231498b2616c658b91b623a718298e334448c32cd117a3b4718db1cc32c8f8e31a2354a349c3346594915a4645c8769c61ae3b4bd0b145c32c334db3143b445cdb18632c7192e1b62c4d5055a86688658b918a0cd2c4db17a38c56cd11aa5186188c9c62ac38c559a2162658db2d54b14d232504c9)))))))
(br 144
(br 183
(k 9 21 0xab14a234618a11721728c89199213630c5091917217264b0227647448c749562e436d1913d3259f0b92fc1925c93115622e528649862464ed1d13b17230c4194114246448cc967c3d0d135c67c348348371422f57719f5b4325590c953c30d310c927621c8c9370c926c30ca50a54c5810c92e42f51d1ae5a8e11230c36945289b13b284315190a52fc5c8009173244ec648bf26217a8e85e94a2e58709b13b30ca788fa621925c89d8e317a8e87694a5a8719ae0e94749d88f9724644f4c91ae1e8e10a714156445c64a765b430d4f13b0e92f51d0d11aa988d71c215626c5091917e15a64861864a765b45988ca6217a8e861a9e5a88f94a1925c8719ae3858170c430c30a52466486194a30c3788317e5dcb68ab67c1128c92332446464ab21e86d8d11869881e89e9925c84c8a11c66b83e89b093276284c31194c4324b90bd1922e4a50c335cb50e91722623a53b0bd1d234a3a384bb13b29e3248c93126e1da354649361925c8a51ae23a4ec5c8719861368c8a7992356564324619361923e94f1194c4324b913b17a8e8a52d46b86e3845b09b09b2ac438690fa23a9185594a14a26d3711d20c5088e97e2e42e5190a73241c647caf9374c4ac8a129e1969d919172325810db18609b4c59f0e94749d8b90b946448cc90db1865648e93b2322e464b0218667c3a51d2762e436d190a732430cac85ea3a4ec30c8d17e2848c8b9192c0856186186c085ea3a53c4753b172464648b6d58a78a50c31923a53b0c34c45c85e8c92aa48d1d2ec6b8e12a445c559232322fc2849d8a7324324b90e330c3242847d11a21c314a51062fc5588ca621925c8498bd47438cc30f44dc9792322e4ec4dcc92822466a4ca96d0fa53c4393146424664972276324688bd474b51ae38473)
(k 9 19 0x1924d8050825343d8b32461a4324a50b31da3a4719861c6988719ae1925c89d8cb1c63a51d093276014208690b11da38cc30c929438d310d119638cd70c92e438c9d8ed13b1d2b289b9968eb8638423a3245094f0c918a9d855a622fc1929d86aa6227632d1d29e5a8862325c82191f2940b31c6618649364c49b89d8cb474324b926c718c32b253c9d8e913b324324b910cb514a1289d9ae38418623e9893b26e2fc9194f0c5294648862e46b8e12a44ec918598ed1d238cc314a1aa9889d8e91968e88c9721c66b8e16ad8107a2762e42ac2ad374742949e9921725f84f4c92b2232988649721d22ac6a8c91a28e87a1174ec5e95919647c9886497217a32c71a3a5a89d86a8ed1d28e88e97214a6495235c30c9d8b91374744f4c90c32762e45051d13d325870c32762e43a51d13d325690b92fc4649d8b90d117a2e474a3a27a6487a1361aa98868a3a1925c85ca9e0f62cc719861da5296a2624dc5294f1194ec17a43a3a1aa348748ed1f4474b90a7324a90890f62cc3249b14a1c6ac96d29e2329886497217230c3a4bd1968eb8635c430e91a223e5295929e4642f47498623e9886a8d126c1c68e9721b6648a99ae3986591905ca766488b8c917250861956529231865dc5c85c92314a6496d0b956430c832622ac55491a3a1e81e8cb23e5f861874a761ec5988b864a7621d811495b4ac91f0c92e432c9da3a2322e5310c917a5296a14a26c9891d0a11c66185e8d51a43447490e23a5c9521a26b9763859f))
(br 162
(br 108
(k 9 22 0xd51428c93714a1d2344ab17e26e6b8e10a11722ac5286da6e156918bf1c214a6b85092324a47470a7a474569491a2468918a22462388e9061ae5f85c8d71868c84d8c31c25588e8ab11a0d520d191235045f8e113735ddb0bf1ae474618a508d17e1ed231191aea086189b2ac70b920085585ca321d2295230ab30c708529ae1ae5f8b6128a08830a21945c85c8ab46450850a6e2fc708d70659562e49b8a10b91428c8bf1c214a6b80214a30c468b914218a2e44a9494642ac5c8db4dc5f8e11ae18648c8c91d11d20c5c8bf1ae385bd5a4610a123a48c284b914a2fc708d72a4294c91191561565286a887284988831232fc48c48cbf1425c8918ab30c294509ae1564dc2e4a126230c4745ca3220c2e4bf0a535d6911911a17230d230a14dc4185c97e14a6b83e3841c230d230e11ae508918a215a8c8748d11c25584d8b91ae5f8aa88e8ab464285370a11942e4bf1c214a6b83e2624184d89194a4c45f8830bf2325c855986384294d716c2511d15618691846a6e2e4418bf1c235c5549b8a12322e4418bf0a535c7080226e48c8c91d2622e4418bf1ae3856918426c418a10a14ec5593108d30c528e11ae54852992db89188c8bf474348468fa232d994f2764c42ac8c93623a3b4b91c230c294d70bf09311a8e93b1232ac5286a94230c7087491935c2849b86d97e142468658bf48c4186191d2ac70b6e1421725f89b2824c4284a518623e6b8598d726245d371c223a1725f93b156294354a11863843a48c9aee785294126e1b65f8508bf23432c5fa4620c30c43956385b709b1724c45285c8cb262918c30bd14a6b8e16042513114a2e45f86a94230c708529ae3088e85fa464ec2e5191422ac2ad3114a30c708d72a40115b3256f)
(br 102
(k 8 21 0x3a8bd14e3b46287489a34429c6294228e4ec3a45897a3442c4629421e85b89b1b63b8e30e319236c932f4688e116223e314449421a2384588628a72843d0b10c32844d0b317a1182c4ab1863485989b1b63b8648db24c718861c2344588538b12841dc690c91c236d490e91625e8e30e918636c930c42e4648db1c2344748e318414a9d9962524646d8e11d20c528449a920a126c2f8d71661f8448b118a36c618931a42c45395b23e2cc770c319236c748e11a2b485c8c91b6384688e91845cccb1c6cf8588ed18a2243b49b0ee30c6d85c96638c30c718e924c384589191b6344718e90e91664c4708e35246113b32d6f047ccb0c3464448991c23445c8e31d2324610db0b132c2c5191322845c8e11a238c748c90c54b11919636c708d11c63a4648da23232c618db1c2344648e911917232c708d11923a5b11c62d987)
(br 84
(k 6 13 0x2ac4d8a10ab30c31519123324ab17e1f45085f93617e9885594a17e649769191d26e4644d8719422945f85f992bd8628e31aa3b4688e9192a58d711f2325c8e1)
(k 9 25 0x1865e8a0992354768e31d23442e4628d511938c768e91a2cf8e10b918a354718ed1d234470b0eb496f0cb2624ac8f91918a36c568d51d234448cc91c20cb2f4524c91aa3b4718e91a23857b0cb26e4649591723e3146d8d51d2344648e110c06895646429cc917e262a488b94217a8f86b996384bb5a43b42e52322e23a35cbd1aa3a4688e112f14a176919922db0e0919171aa3a4688529925d8689563856967ddb0c5112264718659722b46a8e91a2324708628d51c63b4748d11c25db6203b411a919c63146d8d51d234470ade2de648b65a418a3b46a8e91a21195a4b91c22d891992c3bb61fccf8621c61965e9371b64bc9589191945c768d51d23444f4c91c2a5839861a9625e718224433b42c4d50cb18636c474e35bc688e91c211a648618db23e2f4718ed1923a4688e111912338c558db1d2324688cb1c2c385c8c51c6354768e91a2384bb3921922c45e8b923e314768e31d234470af619636c768e322e324748d11c2a5ad21e81f4c91aa38c768e91a20a5292648d51c63b4748d10f4708354718ed1923a468ad2384292504c92ec718cb1ae47c9892b2323146a8ed1d2345690021921925d94725247c588bd19617a718c51da3a4688e63843d67ce498166445c498d51d247c688e10e91c25e8768c51d23445c8499922fc7083447495611a8c8499922465f8e167c2944988f12a3b87a07c1d22c4bd0e91343851f0d71bc2ac932321dc2f4831432fc6486491f1d238498a92c38718c52844746b8e132c2f4918ab0d21ae378919264641a4474bd20c2ad3b0931b63b85c8bd2fc45c6a94214a6484986d99238c768e91a23843848b97a1922dc318bf1b63b87a1c245ccb05e96236c718c51da3a4688e115b27a64b3e398649171a23143248ca921c63a464a761c648c8b97a23234470a3e13b47c70996bd830cb118a2e4768e31923a4688e152c61))))
(br 165
(k 9 28 0x668db14230c6b88e9c614a264ed12b1b66a8668b712538c508c32e423e989a23a4708c90ab0466ccbb91724653c1f51d0be1c66b86ba76172314870db29445cc3068a622e4618718e91a28e8689aed5838d232562ac509171aa344748fe1061bc9186b942234438b917e5642f4748d14742e53b0db29448cc30d12ac6d192385db076986192528b90a135c8e87497a1c63446ba3e18647438d1f17a192528618e935c474b95bc4ec2e4e31da314648e90e92f47f09b0e930c3451d14223a8f8509312e45e85c8c929430c749aed585c8ed1313446b93b1aa3247487497ade8988d717217235c98a921923b474a761a22f51d0d117238d1f0dc708344ab0ee2cc6d8c30b118a5087497a38c38c749262461d25587716636c618588c52843a4bd1c618a3a471926d599a14a2e4cb2d44c4474d10c517a564b50b54ec32ca50bd30c344d71d20e323229d232e456cc91c223a928ad27a2542f8c52da1a43e96253c388990cd4ec38c9b14219a474d10cb2942ec47c769965c87691730c344719ae232648e91c218b0226222e5e88c98a2c448ced1aa1c661832cbd1c68e8e907197a1c630c3d0c34ec509721175247499208cada4d8690d54c4324749ae1312f464a3a1923a498986246324b90c9294b51c219656cb286b26a29c5e88c8d74a4a38918e147c2c4ed1a219236c748d11c2126658658b91d2918648d11d236c708c19961962e474a461e8598c31b63a4688e10b1232658dad58e33341aa32468936192528719721d238c649861aa232718e91928e8718e91926b8e10c5690b10a54c43551d09b344344d71862465c8e9074ab6648e10b10b132c32d19112264708b9192344748e33346106a9362fc5092310e1aa9882fd31294136769861c632c768e92e4344c91ae384a9)
(br 189
(br 24
(k 0 0 0x0)
(br 108
(k 9 29 0xcb1b626c3a88729429c6b86f1563d85293525211c328bd17e20c4c8e1142988748db1c24ec9891f22e4ac6a91922415632c9594a4ec2649a8bd1c298821ca52622f852ab61062ac7b0ed22e4c46d8d52324489e1d24c5231861562846a8c30de59847d311314ac4ad49131554a689ba2e1a29788ba32232314619592629482956d26a35c5989aa62282a79234940d1569d9250de1948c9a917e62c4185f2ee10e4ec5fa621b63b49b14230c4649591f53c6b8c91c215a2045e9311c23442f4710692522c86a912464648b95b46d1552624651d09b14e1364981594a056bb86895636c718a399630c4c44993d30617e2c54d14a1568f9471c61266bca716c2c4618b71722ac7b09316e2ac6192f23e598948d729e4c495ab614a0be4d8ab19636c718830b116e2e4558f61363848c8db1c6448c309316e4bc558c32cc0d00d23e91aba6680104a0c324646448d311312fc6b8e1192ae8988ad14217e9194d1aa3144a84a8a718a354890a115a56c538cb18a528558c32cc48c558a70a14c4194468f614229c5691214e32c568c511a284a50ab18659b9224646448d3117e35c708c90942b1cc549db)
(br 48
(k 6 11 0x23e8fa6a0d240870aca276b88d10691c2285491c619236c748b124c38c5c8e92f424c4d8c91b62cc770931c62cccb)
(br 18
(k 0 0 0x0)
(br 198
(k 0 0 0x0)
(br 90
(k 7 17 0x2765648e88e90e4c42fc6594a23e474b91c90e94ecac9310d51924d8690bb262224870ed2e432ca50dc6b8e157423a30c8f8bd0bf2945087697235c24c618bd1312948f8b914235c2b07698624c5b8b31dcc32ca2764d931131474b98a123e23e5c8bd14a35c371c2ae8ae996d5999)
(k 9 20 0xb91364745286895622e5085297e2322e42e4a114a1d2558bf0dc6b8c91c22462943e8c31724dc2e4a129e1d23b51917e35c648e114914e2c4769290d25942cc6186b28e9d89592347c7186d8e31d2498348e332c2529d91f11f25451d712ca14e9a8d10e11b6a48e31191b638c930e32526587a19230c6d8e31a23a4708648e128438ccb1b43a4708cb1c65e99ae49990c929e35c51c628e32845a41f9a733248caf8ee1595a48e8d71c2b28718e91c25e8b492917245c648e91c69d8b48b4a5e4ac4ed19252a48918e11c68f89595332c0091a464558a119235c5c86d8d23842ac9b8a10a14645f8d7192385870ed18a3a4649265e8db1d2384688948c528438476a92316c784d8e147c36c958ee38d69117256658344ab172284a78234b94642e4bf1ae324708da1922463249309312959471ad2123192498021923a43857318a38ca10c91da384719295244ac918e31c28f8ae8c31c63a47097a22e4accb0f42ac5f8c913b1921e9191d236c930d263c688e35a44a4749192621b63b84d1c6cc8558bf2e63248c8022a636c464b48e31a43444d0c924d490a70e12ec628e32843b4688e31c28f84bcbb162664718e91c25e88b92b32c2b67c3a4354ab232324324718d11d24983a46aaba2c4628e32842ec618e91c238cbd0aea5e4ac4ed19252a485d9231a238471a3e1b64ac719961b826e46430ca117e35c648e15759f3322ba46498941062926324748e15941868c8c91d238d3b0c92324ac94a9218638c748e12f4464688e31c28f88b92b32c3d03e1c648c688e9192152384719422b235c7098b2ee474a7b322ba32474a7624a4ac4ed19252a48629471da38cbd12b24638471a3e22e4accb0dcdeb621cdab)))))))
(br 174
(br 108
(k 9 21 0xbd11a26c558a11ae14235ca511d0ab294918918a521c20c508db4c42946b8d21ae4c46d8fad289898b29e5644392327624635d1d0ab2465286d8be1ae348528d71b63e85291d2321a45f9230a117c2ac8709b1562853105b9361ac5887b1f41f6ac4c45f92323210e4642f4ab14a8e95929e17e3e85249917a6bb0223a3b4b90a10a135cc308d10614a5089797e1729b88e93b1869188c93b2ac1da5c8ab0b11b62ac46a3a5649d8a518614a284d716c23e508832822ac32d230d74642ac6d87d1ae5f836cbf4c5a54ec9b95f0d2294438c323a23aa08b90cb48c53d190871361f45c97e09b2fc918a11869889188715626c528a118623a48d3b11953c4a4b908d156ac8508db4c5a56ac0826b87d13b294438c323a2e4a0865a4623a8c88e89b1b61f46b97e26e23a91919186988294359ae2ac30d2312f0fa5f89b9192e448c8c8a14c5c306d97e2e455865a4630c475191170d66bb0ec088e92318623a8c9591230db2fd3113735c73094708c9035c61b9e2e93b06b5dcac89da622d64c46d92b2b65b49d97761c38c508ab27c4ec8eaca1aa1948c8810d12345091223e46495a9e28e658e10cb17e9185585f93653c3789591a28470868a3a29e234aa919142c589b9ae30c35c74a762864c42893d1232fc9d85289513e24c6f1566e4194148990de1454113124a5fc9eaaa1723a4708d123436d190c31c250b923165dc2aca09194743788d0832a651d4f14230c9d85e9ae3844948c941252564988bd1aa3856d69453c4f48e91a194c58a12aa46463ca38e113e4d86d8be36611ac589624a1062fc4d88a48c4a8a521c618d711725e4dc9193b5dc5b5bc48c65883276284ac8a09352348c8658a123e4645fa9e26e6b8aa8a12824c48cada3845ac6593b1a28e81a324cd)
(k 9 25 0x3b4688e90ed18a34443868a623a4431171aa3449b14a19630c9d9721d26b86891723e3b46a8659723a41ae688ed1aa3a45c886368768d518a36c688d71d20da11721c6889b2323a51d14a1962d4b90b52462e48c8e930c4ec749aee1b6e0d14c46a8534d11aa46474a3a2323a471986294196919721d2344d76ac648e1091a3a2fc21c618e94c4314a51192e42954f06a93662c9d8a512f30c30cb90c353c7f19235c4643a45f91924632d1d29e1aa3a4719861da5c89895f2324dca79230cb2e445c8c8a1156618748fa19652b3e3246b88623e45c8c86197760460424d651968e94f08ea3e5c88ea76324b92824649198b05a1a4b694f10e45c9d84392347445c8c8a1156618748fa196528c967c47cc084d874aca32d1d29e11947c8e97222e9d8c914d13648c32cb91191d238cc30e91f432ca5192cf85611f4744bcc3246464a79370fa4ec64821c91a3a1a24d91926e1863e94f192c386294a11947c8e9722d8d76ac1c6619310b347430c768c926c132618619362f8648c31a445c30c8b87d4ec8e8c967c3a45e8c521c2fc768c52944747697235cbb1c2548cd))
(br 180
(br 213
(br 54
(k 8 20 0x1662ac5f8558be464c585f8ca1b63849b11a1363a4708ab4ec38c658d51c2a78a118635c65aee4642385f31615a344ab13623424c558e94ec508c31ae1262fd4f08d136254688b9112284650dc2fc618a11d2384718db0e3166204499961b61ec498cb1bc364c1870a8614c918b30d724c61956158508d117e3a4708e31b624617a469960cb2c45c8ad16e2cc7189d986378658d71b634470956218a38870b71b64d8718d516ea78e11ae30c830a732430c648e91b63447089199638c5b)
(k 9 27 0x328464951b64483a8a25341d44aa4616e30c5896612a2cc4f8b11722ac7b13d23a4a5650cb1722b53509f354324538b915a2c4654a126292a3a4a40595b29a17c958150751ec4a9190688ea288a6a6a02a0d41f5350ea30d311420f64d4718a148c2545f8a12cc1a22347b2622cc5f8c907b4644508e8bd2242e4688db1ecb285d03896622895a469286d8e91422e4618e1089324718ca14215c539aa1584687d1921442c85d10219456965132284474890652624f495aaa11a2b45e88a0e32b4264bf11a3a4648bd1d448c48c7b166224324468e924c26ca1494344768e91b6384950e12324749a931354430a717a524658b30b114e8f86b8e924c2c4ed1c62d86d8b31da6286b8cb1b63247094a15630c688e91b63842ac618d11d236c708561c227a9daca1a24a48c8c31d23846d8b618a3b46da9238c464718db24c2cc918e332c3d03788d294988528cb2ac32d230db224508c30c30752acb30ab2465f89792532406e4389b38e2cca78d720c2cc0ca4494a2c44c89f1563d81c24d8db25218c8904e48c254b30b105412a599651149a8750ab0752cc448db17c2ac708db1262b44f8b116628461a6212a264408ab0ea1ae2cc658e924c3a48d0b12462e47490e2885e8b90ea2dc5989f1623d8558b116629cd50db166284c50c51b62c4658e12942b04711f4eca39772b2166ad86d94a1b22cc588d11d2b287193e13624ca68db1060d88e84717c234588d11d22e42e46889b1747b06ca823a49492b1b6344890db16630c5585e93e2fc50a6219230c748e348c4c4a394932c7085c89b2562cc618e114238d4f10c61))
(k 9 24 0x448688e10d22c4a7a3e0d22ad3b0a532c2c4538c52841ac26d5b23e29c978db1dc718718e91963246d9261723a4718b12f41da5e87731e1623b462a7613d4ec708d15943b462a921d236c931231c28f88c996196598e367c730da16c4c4448d108917a928452ca2042b47526a1123b49511953420c328ab1324d43a8f6126254568c314259865a461426a86d98a14e284568b318a35c6594a928cb2ca584a995529a4ac8f9230cb53c8c93b0bd4a49a8d71c21436147491f2aa5349a9295642e48ca3a1962f4618e14c44308713627cc59772ca4d462c4d977564659230cb4c4504a3a3a3842e4708e94ec6b8c313124a4646591f25630d4f13c4c42cc4ac8c8f64a832d310f6344748ea262464890a715a324508b91943446d8b31564c495a4a1d232d2309535436cc513123e1b647cc2a4a474948bd26a5281a1061c24d9770de1569d82f48353c19455aaa4642e4658811623448d0b118a2e4568a71362cc32c6895613610ea78ad3164189e25e344bf12535c618709423246ccbb95506890eb689b0cb4c462cb5a3a1962fc95a9e284708708e94ec6489d9ae30c5b0db10e5dc20d8b0cb4c462c65a3a1964ac498bf53c508e10e11d29d8c31ae324431b587))
(k 9 24 0x32c618b69b6344708c91d218632c688db1c232474b0238c2c4508830e147c3a4bd18636c47cb30e917ab28988e11a23a48c8db664324588d11c23a46db0214e36c7086294247c76a922323a49309332c71b561b630c1ac9330a1b6a68bd0db186988cb0c916236ca50c31b632c3b89b14e2f8499731b630c658f638c38cb31311c63a5231cc11929c8f8c5252a68589291122cd7709316630d310db192384a512b56c324768e948c718b60e15342aca50a14c4918b318636c658e30a11922647492614a2f43b8a123e48c958b318636c658e31191963a4936ac112a69192524ac2f93115630c6d8748ab48c2fc3e8b91363d8588e1294294cb1c61c61dcb31cc611232624649e84505ea624f48c92a4a42cca08ad2523a46891d1d448c3a8e91a2b28568751722553509b2b634498a4a1426a86d98a0571944484a8de324468988ea1a4a50990fa254ad94d1022c4468538931862dc4f8ab1623d8a10e9196918d518a29a254919311621c42c47d123284350618d52845689515659824c3b887284588328b212a378691922b24694a2321c4354a126236c68912188a793513520c9292927646436c658de2ac20c3286aa32284aaada14e6b8e108c9623451d0cb156384508db24630c9d9194c448c5597e26a648c21061b620c5ea621bc2248d14230c9d85e9ae3841429891723e282949551852629285597eb68558d12768e8528ad13e2540a89917214e2544f8990a4588378a7162a089197e052558418650b32ac510e11865088e92926a4f48d0dc9e91d2345f86f15671c2582914f55413e1488d5dc4ac4ad4126c48c978cb1b62cc55b161da3853b0a505235591093136264468a217e29470881156328a118635c5b0d51b68c8c91b4d9))))))))))
(br 69
(br 195
(br 162
(k 8 29 0x4a46a8b12624bc928a98c336c2c52b11948c7689191914271876a3e24647cc91d23447085c9230b932c234509c63246d92b08ba464ac6d98a24676845cdb354748d110a17a0c311a8c91d48c658949da3546d85e8509624bce311f324688e96c417e6a92317a246464e315a47c32cc5089324748d1604708621b6086648cb1ae1865c8c51da17a7185f8a718603a528ad2324c49493b23e2cc324b117a32c6b88c8c92e4628ed09797a7187a0bf324618d7172314284e31da428d11d23856906585c8a12e52347c4656511749498862a5656c948a51765e89b16618a5b8ab18635c0bb45c2ec58a3e5c85bab635cc91b60da7685e9c6354748d11c29c8cd03248ea2e4646a92536c9491f262192618bd0c935c13b4e4294bb1125245e99229c24661a3a51c5f8c52624a4b90d732c6685c9da142718d11c23a461)
(br 144
(br 112
(k 0 0 0x0)
(br 42
(k 7 13 0x25648c8f8bd23238c464569da2e432c6aa2e3a4648959230b938c8f91711d3443453b0d135c47cc91d2c089d9190c353c4ecb926e5545f85ca621a236c658e947447cc913b35d5713723e32c958d51ae17a35c9b8ad38c35ced1923a54b)
(br 192
(k 7 13 0xd51a229438cd729e1969d850cd515a618bd1721aa8b8e909b23a2f46b8b92761b66285089b172688e912447c16e3e84515a309230db55430691ab62f44499223a16538d231da3146b86d8c519635d17123354748648b734485)
(br 207
(k 6 12 0x3548fa3245c959722465286d9422ac355311650db4dc55cab0e92f430d491968e823e8b8db29e475692ee56c91992192192688b30c532c558e94ec32cd7)
(br 222
(k 9 20 0x14f1925042e51d2322766b85c8ed1c63a46498619230ca7864a3a4ec47cd70c91ae1dc918e321c4309b9192e4a793b1ae35448cc909435d310c31aa3a4264d71a20be30cb919235612c2f8d52761da38c748d530c26a648d71f41f0b90fa4c49d861a3a3246b8b62624749d85c8e91aa61891992218aa8b911f324928c511735c875a412e648ed1c63449b11f19223a6a94a348c50fe1868e88caee1f4a793b0e335c38c284c3172438768d126c6a8c90ed1ae2465c85b9a23a447cc91aa0f8748b91a21a23149b0d135c648d516c2245c94f26226a8e8750c91d26186192a31445cd70c31c636c76936354250ed19235c6a94aa58648648d12e4748ed0c91a23e88e98a19238c6d8ed26c324a51ae355391d238d232aa504618a11561725f9372761f430c6893626e48cc90ed18a32ca513b35c30c5c821d232568e861aee1da3e96d0e31b6ac861a761c66b85684b8fa494c911f19235ca55a430c474e31da3a46287d0d126c47cc91aa1aa3247694a1c66ba961da2e47489188ba3e6485ea4a314344718db26c324a51ae35539124246649410d25dcac864a3a4c4324768e91c661864a762766b86491f196464988e31da35c7486b9a21866aad222e324689360bf3242c4ed1d2314324688b31863a48c97235c6aa721923b47488e9a21726288b9ae3554b064a2e3146b88d1561426a8ed29461)
(k 8 18 0x1d238d231562848c88c9551aa61830d1d5045f8768d126c48cc90db19247c658ab2944ecd705c8e30b948c5fa3a4641da38d2330c38cd712351c71a3a2acaa86aa6e1868c8bf0e335c3446d9361e8498ad11a47c2f84b8688ea1e84686224a449921d217e5e8449923546288f8c51da3446a8fa1c66b88e8d71a20fa6490e1da3146893630858864972172688c312a22e6b8e90d73b42e4c50c51a23b49b0d7354790a79234748c847cb91b6474499921623b47198623a988689ae093324718ed1a235c7d0c91b62cc618e326c850c313d3245e94ab485b8a797204b48d5912b21c5586a8d11c62f465a3a17245c558db29e2f8659234ec2325e8e930c614c90b116622e628ed1aa528719aea585c87189b4743a53b29e3543b4748d530c4949199213d3246a94a35d39))))))
(br 156
(k 9 27 0x62a2e30c74a765dc3e86189d99638c8731620c6aa461723553113b2944d94f0c350453d371562b25f85c88ca4620c9b8ab1433445f88f9962ca718e94741629189197629c5f9851d20a148cd12b6648618d11d223a768c908723434423e4d494a4632c6197a1a2468ed2e430c648ea0bd30c950ed1a230c748fa186324718db26c30c648e32946a88e86597a2849d931172172688e91230e90be469921d2344344b91da3e85c85f314344718db26c14e648c52946a89217a22e5c8688e30e930c30cab26e26d1d1171da3a58b0919da45c9b8d11d22325caee125112554ad3242e4618d10ed4c47d0e953c32c688e94ec47c7191711a2ac598cb18a528d518430c2627693548c719172760bb2e45399222e3e8e90873443b49b14f246628d5064a3e45c628ab1c6354a51b5bd1230a094a9d847ccb1a23a47697222e5f8ab0d51d2564c30c51da3542acd111f2fc47ccb1c63a51d05295b2c445c0ee529862dc498bd2ec538d11d264b3e26217a3b47497222e5f8ab11f30c47c768d51d28e847d2326a648355192764c44d8a7a6e2ac38c6a94a2625f8918ed1a235474a3a07548c345353244905293b29e26d4b1861369b86aa322e43b46893b1aa3a5230b92fc4d426a68a465545e889155194c91858111735c708cd)
(br 165
(br 112
(k 0 0 0x0)
(br 48
(k 7 17 0xe3464b90d72f435cc525617a4746ba2e13d464c911d3544c4d11d216238c6a93b1da30c6b88f8c51da5c848d5b32467c9a9a23a5b111d19636c5892b192192918c513b17a35c94a2e354748d16346491d524979412464c4948cb1b623e7185c9da3544c4294e335c47cd11d2de848d1919636c94931050a467188c9da35438cd71a23a581)
(br 60
(k 8 17 0x688b91da30c6b94f2760e330c30d1715632cbd0d7354748474c51a21a29d8d70bd30c2cc619723a42944d8d527635c45cc3097112294509371665c8e90943b46a8cb1a21a2718e91243a48b8d12762325c88713653c3445e8e31d28e8718e935c5b6343a4c913107d2462ac6a8d147438cd71da15a618689923a423a6293713632c2c4c31da3a45f8c91a25cb3e1562cc618ed19636c35c8e8ad38c6a8e91311c668830ced11d3446b82ca8e9c62328b8ab1965e8d51d2ae8c915438d231368e92b19636c8b8d5276344354d71da1232f49d92b22e6185e91d1362cc2c4c31a23b4b91923a5bd)
(k 9 19 0xa51862ad1f1da1626a8689ae27635c628d51a21da5c8aa23235494a2e324748658db18626e17e989c62626a8619da3444ecd70d132474b4a18632c494989551864bc8c9c615a768d11ae22e30c718ed1ae34438c68a3a2a8d51d23255d0d119636c9b93b11f2325e8c525614a768d71192466a86188ca7635d170d132474b7a0fa928c51aa8c87197e23a988a49364ec5085094a30c344ab14f1862fc3453b0834c45586d8d126c354718e91a28e861868a764c4528ab0e31aa3a468a3a5d85c93110623e6189b15628447c5594a3f87a23e6484f48d1864c49b93b0e94744d8c90c91c63b4748c51aa8c86193b1923a4a10c91725f90a1923a4d71651191c635c465171965e88e93131456cd50b92b2768ad99223e474d11d2de88b88b9864ec9885c97e1062fd1d15635c56cc9135344748aad886a8db1313b46b8c30c32524c46592b2f44648e8ed26e71848ced0cb3146b8c31568f85f8d7055504d10ed19636c464e31a253c6a8d70cb1a248c619294ec2f46aa3a428e9068a3a1a226d3108d48c5084694a1aaa7868a761da61868956276344d711718a4c42e51f1da3546b8a09a2368e90e31a24ec558d72563b435cd50bf22e17a355191422ac464c31ae1869db5627630c5c8d71a25d86aa9e17a3551d1d242862246246ad91f32430c6593123e38c48ced1ae1ae2e447541344648e912581))))
(br 171
(br 112
(k 0 0 0x0)
(br 192
(k 8 19 0x2326a8c522e47c768d117235c648e90d514a53c4753b11d2466488b8c92e43b4689361a2324d70b917a38c6a8e930c6d06aa760aa958b9196196918db0d738c2e4d11d207525c56c5524664a9264a324d49485f282192348468c90c9464a0ab219236d4f09497236c9b14a172324748e330c30c6aa6228223e64899246464658e94743246a9ae4280218a3b4718509aa2ac6b86291f1c63546b8da1aa4645c8cb11938c628d70e347c4aced214688e90aca46648621963148f88c9c62326a8d7119282648d11d224810ac2955324a0891a3235448d291294c48f8ed11938c38cd71a23a461)
(br 42
(k 7 13 0xc924617a32c64a3e2326a8e31da3447488f91719232c324db1c63b4688e966423e3f8d51b6246718ed1a23a4294c90c54126247c8c9291193543146496238c38ced1a23a4464565171924c4b918436c47cc91962e4628e31da3a46886b8d51c632c6d8c519234474b7a1622e4988ab1b632c718c91a23a58d0d71da3546586b9c6344748c957479)
(br 207
(k 9 20 0xa12e4aa88e8a10fa35519282294558bf0a126c2465c8a12822945587197e2324d87a165464c312314a6485c852a761f4ac91d2621922f48315610e2e4bf2148c9172e4af94117e1b64d8c315632430d230b11925288e92338c688e9232284b90fa1424653117e23e3549b12332438c508c9295a55849891d106504618989422ac9b8bf11f1aa4d8718ab29464aba1a274962989721d246874a8220c4c4a11561d29b89b8fa2fc3549b12332438c6494ade8618b929e1728c93717e5b49886a9361962646d8d11d28e8bb8a53259912430c5592311f22e5c9311172942e53717e1d2648768c91a23547d0d11aa4d83a462a3a5045f85c8e3464648d511f1da354718e930c314688ed1aa3e8768d51a24d87a18a3a43a48c8bf1c65c8749921da324718e930c344648e94ec38c648ed1a23e85c8c91a236c9b13b14a4c46491d0831d2a08508c91bc2e4648e31a22848d0a113d3248c87d0d55643251d26218a2f4832ec2c4ab0b92621ec5997e188718a51da314748d10e31d25c8508d11f4324689361362e53112485091a3a5045f871a323242e4628d51da3447d0b926c47c9198636ad2032a3a554970b91d28c8a11361b6528748a130c35474a820e94748d0b12ac5f8ad92323e6488c93b14a1869188c97219630c6d8b91d28e8bf15b2466485c91d4c5bd0ed0c33549d8c91a23a432c688e921c3a53117e1da3446193623a324aa9172be2fcb96341d22ad1d2aa50432c71a3223a6485e8d51c63a4c30c51da354688fa2fc32468936b48c21aa2945e8c51c63b4748d111d17e30c8711d4c42468c8a117e4dc9d93125232c598e92e4324768d12624d8f21a23a4d7)
(k 9 21 0x6b91f19232c6d8e31da34474874874a3223a4ec358871d25c861a8223430ca115617236d3717e2b6648688ed1b64d8718db1423245594a1aa344d71841d25c8ab282172ac88c9862fc246618e91a28e8619362aa6489b92927a47cd70c51d2988f214a3246b8d525238c768d11d21c63b4474d527635c35cc91a23a4610768c23a5310612be1da38d190a5324b90958d530c9d9231b632c718e91a22b6648f2c68719191294eca08ab26e12c21d7711717c4754f0971121d42f94124a1a4c908ea324eca08ed1924d46a8e930c3a5310c923e6b8628c31c63b4648d11f436c688ed1aa4d835cc91964a445cb917a3b47194ab482e48d17e26c508ab0fa142528c30893243241925c8c348c9d9310d11923a4a115619236cbf2143248f9ae2763246a8cb11d36c718ed1a23a42e4658d51921926d8e31433b4688e9724490c311a1893d26e504558bf56435531095a4654c74a3a1869d8628d11f43146a8d126c292188aca823a4c905c9922f4a50d123e6b88b8a117217a32d1f1b638c768d11923a4490c922e2fc6a8d71961ae8c8b918a3b4718d11d236ad219636c648d71da38c38c768919925c86493b23a504948d545c688e918427a56931142464588b923e1625e8ab1663b46585e9c6314688e91e5bd)))))
(k 9 25 0x2621722192e24632ca511d20c475551422aca0874931464464c30cb1b61f47197e1a23549b00929c658a468e97229e8c8ab2761da354749862462465c9194c4354748fa2ee53c7197e22e3549b08e9c62ac8b94ae488d23224cb593b2a625c558db1d28e85c874a326187197e1aa45c9b0c30fa186a788b9724c45282f51f17e32ca98ed1c63a46aa3a1e845cb90b91c63a46aa3a26c3445c8e94ec618da1861b638c559531d28e8558bf1d22e450b1a0c346429e8f972256102918cb1c63a51d0b92fc3d0c32da1c654c74a3a26c3a45c8a54c4491171a23a53b2156903148711f344948db18617a71a3a1da528d51d2062a3e5e8cb16e11f2c4769862cc748bf2e436c6a8d126c790e935c35c658e31da36c9588e9a21da47438cbd2763144ed171a21a26bb923547483151d0ed2e49d8919a235c4dc9191719635cbd1aa3a4791541c642830d172f4658db2564ec47cc5085344344d51d21433b49186da2e1192e4e31171432568c97a27635cd10629da3446b8629292f46d1aa3a4011310c34746293b1a235c35c6597a35474892c08c91c23355d))))))
(br 213
(br 165
(k 7 18 0x3552328e2fc948b311f314b2a3a0b130c0b72e519314464d545c2cc619ae08b93121cbd32c354db19a1722ec51ccb123262232a08a52fa4a4c3056a3235d213b42469886b9aa2644489f0872c46685f9722dc4d9a20da48c48cb114e2428f91d1ae2926899238474823261a3e4bca084951d04f9725b51911d4c44d4690a117a4382f51f2b44749ea4e1f412e4392527a4bc2e879294234d148c9b88c9da3a4e3)
(br 171
(br 112
(k 0 0 0x0)
(br 144
(k 6 11 0x6a91d1ae4ac8f86b9c632c2cc658e33b46d8534d7256504d11d227a3445f8a0ab61126d88326e4ec2251d15b48cc9)
(br 60
(k 6 26 0x6db0a2fd1d17230c9a94327649c929472564c4949232321623251f1563546b8b3123314768cb0d738c23a918d7172688e9)
(br 48
(k 6 22 0xc29410c945c9a92536c5893b25648c658d70c54646a9310db4a432d1f0cb2f422e6491f2462f4b90b317250ced12338c688e9)
(k 9 21 0x30c6a9311b617a32d1f08ba3217e9e8d723e648b98b33b448ce30b9292688e905ea3e32c6d8b898524a48c56d193244aca19da1ae7186d9aa292688628a09923546586a9b61727686b9c629268b323a4491311d22fc2e498ab217e3e88713653c5285e8d51d28e8749921724c44d9371314643447d2760a14647498622e52874992de845d3b26e48c5f868972232bb96d26229454c918db1d28e874992cf838c62a323a49b89b2821725f88714a1534ac918db1d28e874992398648d11d26b845cb911f1aa3a45594130c48c8b8d51d28e87489935c5945253d2823a4c908c92e284528688e948c5585b5192b23a45594130c5f8919192764a4658db1d28e852525324324689aecf89888b9721725f8ab0e31da3a45594130c17a8f8ed25232c6d8e94741d452992262344d71cc3d0e90b1474648691171a23245f9720873254f041ab23a4648be23a6b8648ed1a24d9a24ec8e874956186508bf29e324474d70c91aa3449b0c4264588891423145c8d11d21a24d84b8e9324490d51422e4648d11f435c5e8ed1565283a51d11f32447c768e330c3245f11d35c2e4648c51a23e8658b31864d85e94a2d87491f4c45f9922b4588bd2464c4949470d71968f8649721726289d9da1ae718a09a23a5bd0c31ae3245c8c51961926d8d11da1ae718e911f2323b47189da2e3446b8e905f9122e435ca53243111f1963546d8ed1c635c688c91d224b3e1723546d8e31da3446b8e90cb1aa36c7185ca2e344558d71d21e85c88c9aa36c718ed1a235c7489227a5048e8a53247321448c52850a761d24645f8e32e42e48e9921d232c988d135c50c6d9360a53246b8b918a3b4688e31d2de88e8d52761da4d8d11d21a238c7497223a504c90e91a26bb3e26222e5c85c97e21c5585e8d51d28e8a0992192344d71cc324a08ab246354c31b569)))))
(br 174
(br 112
(k 0 0 0x0)
(br 100
(k 0 0 0x0)
(br 147
(k 7 14 0x16238c2dc559a22465c86da2e1ae32cbd0ed0ed2c4628919a227638c35c919a236d991192f44651711f246162768e30a12e436d171192f58112531344e32524645c86b97a45c598cb0589a2628db1e46a835d1712947c6a92b1da32c6d88e9c6908e9)
(br 207
(k 9 21 0x2b217e38cbd1364c49d8162919c632c464ed0ed4ac9d972314465171aa23a47cd11ae3a425258a3a20450a3e4c44c45097245c9d8c51ae354688e90919312864acb90719725e917276232628d71aa3447487a05ea46718cb1b61968b9312760b91128e8bb3b4628d51a235c748da038d1d2c44d9311424ec38cb918a35c6a8d11d224848c474e317e5c9311da4ec464c51ae354688e90f4855a43145e8d51a235c7489d97213748c8c8db2561c68f93b18a2768b8d511d3446b8e900423e464ed0cb45c6a8d11ae3a4496040b12fd1d0469c65c8830c328448d3b0a511a3a49b9190fa26c2fcb918620c30ca11234ec010c514a3a49885f97220c30ca11234ed6908b97217e9885f8cb2828e85295618650891a760a548c5c89b12353c8c85f8ab232988619422469d8022a88e8bf1362465c8c30b915930d190b928445d3b0f44c448cb92322ac38cc30bf53c294a11234ec850d135d2101465ea3e295231233b447c769862cc658db08e97a464e312135448cd11ae3a479)
(br 189
(k 8 14 0x5c8c51c635c6a8d11d21e88c8c51c635c6a8d11d2172314718d71aa34474ad22486588c9da38c6b8d51a23a44ec9192b18a3b46a8e91a2b48da1c63548b8d11d22fc48ce91728c89791f4c44bca127653c2f45ca6e2fc250d135c4ec6b8ed18a36c6a8d11d2248f227648c628db12338c6a8d11d21723b4618cb1b638c474d11aa3a47915438c6b8ed18a354688e90e6162162768d51a23a45c8da19647c719171aa344748b617a2c4628db11f38c6a8989a23a40111f0ed2c4628db1c6354688e912581)
(k 9 20 0x1d26189b17e5649b8989725049d8718d51a23a51d0f430ca788b9724ec3b4718e94742e4619232b2464a793b6947498626c5f93717250445d591564ec3b46a8d11d28e87a1281c63a4c30e95049b8ab0bd2fc438628b922e3b4748d5474314a094a1ead21c6344d70718474e348c628ed1aa3447487a1a26bb320c32f4a19591b645c9d8d718a3b46a8e91a23688e8c51a23a46a8658b32e4314659172942f42f4e3121354628e91a21962ccb90a111748c5594a128718d135c38c9d92b1da314688e90d13543148b94a218f22322aca092326e4ec8b8872b223e246718ed1aa3a468a3a16238ca50c30e94645f89897218a38c8b8ed1aa3a51d13724652ad21d23542fc871363442cc7497216238ca51e4344d70c329e4dc4c4b92824ec45c5e8ab1d234465a3a35d211241c61728c97a3146d92b1233446a8e91232321da6186b996262688db058a46344e31aa3a4790b926e21c529231565642acc32824ec3548b937282554688ab1d28e8689ae908aa1a2718b714a45c8c85998a36c6188c8d718a5e8589da3547488f91d1193b430d170a13546b88e9a23a4550042824c4d1136294618658628da5e84c8893b436c1f4d1354748768e32e45b0d71da3146a8d11d2b4853c2e45538c9593b1ae11d2b4ed0011b622e5998a29a4c4d10db1a26a8e909417a0092b27635c8f8589da354688e911d13b45c6191f13b3b4688d70a11a26a8e9071a464dc5f8aca2e5c83e12138c5e835c0145c484d51a23a4550b918a35c6a8d11d22d90a1861da5c93711d2f49d8c513b45c6b8d50ab142688e912581))))))
(br 189
(br 101
(k 1 0 0xb3)
(br 147
(br 60
(k 7 17 0x46448cb1256262688c91c636c708e911f1c62e4708e918a5e9234c4949171da2e49585c986246648db1c6384748558e31922e4748e118a5eb7a1a22469883b4c3464948b31c636c748e169424698919256172618a099238c6d8e11d217e35c648b91c23a46297ac68618a0992314315291c636c7485cca4a6238c919a238599)
(br 48
(k 8 17 0xed23e56c9192b0d54c4648db1c626238cd11c23a44c4708e91c65e836c64942344325491d23844a47197a15b324768d11c63a47090a7092319236c9d92b0f63a41ec6d8c929c5e8ee1923446b8ed1d2498709372328f83b4c3123344958b31b6384748e316dbd0768c31aa8c88f992292688db1c638474b4a2923b48f8a49924c4958db1c6292688e11d2172384748e32f58d0569da2326a8b922e176628a49a236c708e913724646467d5b23e648768c929217a948e31b6292688e11d2d285c8c9123344958b31b6384748e316d81)
(k 9 22 0x4645c8a49924c46d8e31d21924ec508d73443b4718c947c7088c8b31aa2e456cc926236c718a491f276688e91c22a8524c91ae4c46a8db1da38c35c5c9a23a47090a1423244c4d11c663c3553b1da292324690c924c3b4718c947c708e90bf15635c648e1142254628e92f42e4958d11c636c708e91233245b0499da3545e86ba2e3a4504c911926e8f8e11191a238c6d8e919210e2dc55a3e3841f0c9252344718db1d23845b1b40bd45ca491f1da8c8e31493446d8e11d212556c8f992428588619722845995929250447d3115b3246d88c9c6262688e91c21e88c8db05b3b47185c97a1ae8b8e90bd32436c718d10ee354648e90c91c63a4bd0e31d2344a48bf19219238c748d124c36c768c91d23b8688e92841f264718c92923a4689310c91a22cc718e924c3444d0d11923a4770b91923a4a169438c958c91b63a4524509a22d8da2322e4718db1a2292648e90b919238c7497a1e88b8589924c4768db0a138c4c4d10d51daa48e92144dc8c93b47c70b3223230c9195909da324ac919325043453125222e5c8b11b6232718e11d22466482e464a322c46d8e30c915635cd11c23a44c48c8589c636c748e114d3241f0b9141344588e31b6324708e9694324558c31624a42b4e31b63a4708b636848cd514d324588db1c617221c6492f344708e9215810c4668499311c23a4315190b11a23a53b0db1a238c8b86d992385650e31a238474a922324dc70a3e186324718e91c25e8719191d217234474a761aa3248b8d159435468a922324dd1f1c214e38c6297a2d82f47192636c9593b2923a44185e992256324688db1d25088c93747c1da8c8e30e3172688c91b623247d3b1d2cc8e16944649888c8c52848f8ed17238c35c5c9a236c748e108ca464d4c960449)))
(k 0 0 0x0)))
(br 180
(k 8 17 0x1230b90fa21d1d276136508ab23217a3547191f30c47ca50c31721d28e88ea8248c6a98626ca0874a6e2942351d1242f45c94f2fc6a91f1c6618ab0e94dc5288b8e947430d4109b1725f90ac088b93b2ce22e8f88fa6e27a45d2332448cac9311231aa38c6d89b2568c8749562fc3b46a8e947422452992398a793b2621d222e5c94f2628c8ab1172fc2e46d93b2563a51d08e8d2294418bf33a0bf45d232b664b3e9089d88f93d24a3244f9a26b8e1)
(k 9 22 0x18629e3544acb946438d4114f2343a4ab0d11563a49ba3a1a23b48b91f1aa1f45c94f2fc2842ca61a32564558bf29e13238c688e94745b06aa3253c9d8a09421d255855a3a1725f8a788b9724ec9886d9362625f85594a26e344748bf1368e89211930c5c85e97e2464dc4d8834746107c2945588e98620cac91929e4c43549b04ca3a5645091929e5f85091910645cb90ad276294b69311721568e87493b50422e345232342646887d2b24645094f0e32e4bf0059f08b88b9769196723e22ead99217a3446a9ae384262689411624a48c8cb1c636c2766a8589a21a2918b91b618a8b8589da242344e32141623153b2561aa5092317212648cd112332c6d88c9c6248958c32461aa508b90bf246688cb1b638c610c31ae18a5091f0c53b45c85c99623e718db04997e48c234b9344011c23a42b60024d53d17a9182fc9aa42594709411d2a699222e48c8f8ed1b638c1625f94134438c588c50b93b42fd171192f43446d9aa1722c4658e31b617e48cd10c46d14d0a0ad6369921864ac529231722c4628cb1171724acbd1c636c2fc919a211948cc912432c264d512b2845c88c8893246d85c8c9292688e3184708e96942e4588919a24ac658db11d38c708e915b232648918c9166354768c325232c6d8e31d2384262688b91da2c4948cb1b638c708e90c46d2466491723a35c528649861a25c8958b94c494861a32142558b319636c474e31d2384850769563445f8d71061a26492b16632c6d8e31d2384490931da1ae558918c92926892b16632c6d8e31c23a46116d27))))))
(br 147
(k 7 17 0x2c4354669860ed12a8c8d519a918619172c51919a35498a5614a45c5e89b19a448588d52642cc9185f8c345cb90519da2468b92b32c55c10a5c8a52ec2ec9314e2b46b91f3242fc51c2e523464769c60398d513e6ba622247195f0bf21c5c923089324669a2384748db)
(br 171
(k 7 21 0x5e84c4589c64744da3232c9d8d7061a76768234c34ac47c628cb45c284958529626a88b9b624a474959231726889e897836cb1272589251f44c97e17e4d84285f9765c87517a28a5685c94a8b8a709729a2951d27611f4e48c9410ea29d230a735c48cd1324748e1)
(br 189
(br 156
(k 9 23 0x918d11d22e436c74a321da354688e90c32e49717e27a648748a12462ac284c30d15045f8c90e914248c5585c9861a2a08bf1922dbb618623a5c8830c3284aa89b29e18a3a46aa321a2a085581f51d14a4b8a12aa46436c9b0e330c3454167c5f8689920e91568e94f2821c661830cb91b68c8bf19239b9205ea325093723a1d2294ab0b92fc294c92ec3b4719ae38417e649310ad1da5c88f97a162284c525211f4accb1b6246718e91aa1724c4d10ed1962c450848d1f162648db12338c748d51a2c68e10f42c48f82e51f2f44c48c9da1666292912b32c6d82fd2317a47c8e8cb2622cc6b8ad0db3147697638c2e4649a23a46a8e11b455447c6a8d11d2918928ed1d2355190bd2fc504c90ed18a6b847cc91422468c8cb25236c718e91aa16268a464eca79370fa21c559191361c6618bf14d324584989ae068da1864dc2c51d1562fc4d8c91aa156324a50c535c490ad23a2325c8a1136294465410a52ac5f8a09921c645cd716c2348c8a5136284558509862fc47cc90cb23a30c688d51562944d85c9422625f8529921882f4768d5464354c31562944d8619422625f8689921e8628e335c35438d231a22944d8a117e17e648748c517a3245297218a38cd716c0711f0c545c648e91aa344224648c51425cb1a22e30c4d88f9922ac598cb1b638c748d11aa1924649e8ed252166628cb1b638c748439a23546d0c517a45c648d11d2354490d11c63a46d95915650438cc317e23e6482f52318626c558d11aa2942646891a172508a797e14a64862232162345231362946186194218655861a8229e5f8689921e8719ae03b3e2765548c88c8b32e44d8719861a2a08bf0d1474438a12e657dc90ed30c4d8d50e329430c9d8b9554475370c32ac4754117e1e8d71920c4731c23c8cd)
(k 8 21 0xfa42a321aa6d8b91964bc95856d3d32432465a3e1727688e9c60c907c3242b23e4c42c4d51c63b4399763a4688e10db2462642f4b111d29235cc90bd2e42ec958db31427a8c9c6172768e91a2385690d51192f46588f99223248c8f8cb0a53243d0b93b4474e31d2344464648c319618a6d8e31da3a46890a3843106a92b0db2ec918b90c547c2e4ed11938c2ec8f992008e91a20f448c354db0cb2c48f8990db1234648f8ad17a4ad810cb2e42e4ed11d38c56cc91a23a4071c22aa8a1e42498d))
(br 201
(br 112
(k 0 0 0x0)
(br 162
(k 7 20 0x2521925885897a48ca386592b31427a649723b4464e30c51da8f8658d50d536c294c928e0c34649892b0b932c64a3e1727688c8cb2b6718620e636ca10f44684286227a9489906490a5886b94a10a569470bf19635cbd0c92e448c5f8b09924c465a3e1722942e51d38c11d2f51f1b6628719da172324594db1963147689e8ed38c6d5a4688e9)
(br 174
(k 8 14 0x5088d2b248c5f8a51720e348c958d51d28e91930cac92317e2325c8a5062a464ac6a8e94743d0b926e1368c8bf0e31da354748d1474494745f89b1422ac45ca50c51da354688e90f40f4749411aa618619412461625f8628ed1d235468a3a22e5289211d2f4748d51a21663a4b91172947910c648648d11766b85e8c31ae38c264589da23a688d51d21da30c35ccb1b623a35ce311d3446a8e91e4648aa2561969186b89b3442c4ed1aa3a448c8b9720ed2e46d8e30b11965e86b9a23547489232581)
(br 192
(k 9 16 0x36c464e3276314958919da35c354d11d21b62327191f2563b47486a9a221826cbf15630c2e51911f1c66b823a62a2e38c8f8ed1d2142464b970c2fc2e51915335c50d3725653c3151f0cb1192f52307cbb0e91a24644d8a114a1c65c8ca9ae3f86d88e9c63b432cc51ae1aa26c5c9a23a432c9191f1c64ac48ced1ae3a42e4919a2038958658bd1d2918a12824dc4c5190d11aa4d88b94a1a26b8861da3546b8d11d21c65c8fe2a8a793723e23e5683111264956464b686aa622fca78918bf47453cc911d0e348c558719861aa53d1914f3240130c9d9310e9474a08bf12b1a24d85094a23e48ca6992248689ae1b6172718ed0db3146486b8c9344748aa23e45c30cd51ae1ae688588db3247483e18a324324b914a2466a8d70d7192688e916c38c2e52322e1866a8d71d21ae68a8248c8c8a517253c3a4c30ab4ec344d770c36c718ed0db3146b8e90d73441f0d51da314958cb1b63a448cd115447cc90c51921925c8a51233546b86b8c9344748b60386885c8d54649b941136282528bf0bf2468e8d7041a461728c876a622ac2351d0d51725f8689ae23226e508ab23a1725f8689ae0f862186564988ab23a1a2a085c97e1da6b8922b648cc92ec85)
(k 8 15 0x17e47447c65a6e46453cac8d526291838d2330c5287a6194f1721aa8c93717e2564d8a78bf1724644dc5f936428a516c1c64ad1d15630c8c868a761172e4529421562465c8c32321569d89b85c97e4642ad3b2ec30c9894242862172172504c314a1c63a46d92b4742e42e4a09862944ec749492568e81a1d22f4688d51722945b13b23262c6186d8e91c68e86aa9e1da5287691f4c4070b91231362e51d2321c6464c314a218f20b92fca0919276282618a50b917e26ca093b2322326187694a2182e4508a548c5591d0d15042e4bf2ec490a1131464558a50d15042e4bf0a11314645591d0d15042e4bf0c430c5c95911f4c45591d0b92fc3d09b0b94645591d0d15042e4bf124232619312824dc5f88b85ea465051d14a2464ec2f51d17e26c26d410b922e9b8a50f426c5c9230e330c4ad1911f1a2988a51e4431cc4f4a789d9764dc8f9920ab344d7)))))
(br 207
(br 156
(k 8 24 0x9b1c64c46188e9a223a768e90ed1d24649285098a4d4529552e417a11a5f97223aaf84395622e508a5136554a08c30bd1d28c80227a2465299217a324748d115531427a648c326c38ca50ed1923a4688c50c319236c9b0e3294430c91da3a4688c50d118a4d87194ac692e22e6b81465e8ab47c6b95b1233b43b4c32a61231565ea861da958509c636c6888f9923a43d0c92fd5f3451d256494618b325236c65864a3235c7184a8469727688f98a24629a648d71668b88f85f99227a47c68972464658d716638c2c4ed0d70a12e4c50040b91868f97a2cc6b8ed08fa766588ba560ad4f46b99236c7184d9a218a3b46592b1b638c648d101c3d0ed0ed32c6184999236c718d125c748da2462cc9492b23236c658e31da3441928f9291a222e6295f1da2ad3b0a51a29888fa9e17a38c688c94742f47198635c748f2354708cd)
(br 198
(k 8 16 0x1231864645c8a50d1142a085c97e1b6474bb91723e648262621a29d89ba3a504618628d548cb90fa6148e94d26a2da56842a466486494a1e822e5f97250461898a4612e45c8f9921925289211230c43864972294b69591651d2256a4a3a1923448ba7623e345311e417e22e8c89b1861863b46aa46098a086d92b1d23551d13126c3d0b90c3172344a0a3a1725f898936248a08768c51d235468a3a0d147d310c51a23549b1e438c9b94a1a248d3b192ae8648d135c668e1)
(br 60
(k 8 19 0x4ec5e8749861865c8a50ed23e988c91ae24cc91422ca618bd2b227a314b90c947c3249b0c91d245c68a761925288e8a54c45246486497230c294ab0ab1a29d8618b94645087691d14a988621a26b80e1262945c8c32621a4314688771da2f54914f2843248b8bd1d29d8688e32568f8d710d210c91723a4474248c91d2498748cd2844c474a76508d72846b8924c4124a0a321ae4c4731311ae428988d701c284988d70f4464ac8d75943a53b5cc256688c31aa22e6d8b9192a48749312522467197a23a4ac17a4a5230f4248768d730c6886b8ed38c64a3e22e23a6888e9da2465e87d0e3294618d519a1a26b8b91923a4344628d517235c748c91fc551311434643445e9c61864acb911736c648e910d5d1651ae658e1)
(br 162
(k 8 23 0x13d3246d2b64f4c926235c658ad2ec9489497a1765c94713d0b92c4e30bf1ae8f84198a17276848c6d9aa18a23a6a9622645c89e9922627688e8ed38c9197223a7194126232c6b8db15a282648658e31fc958589aa1966285c9dab486209b9b60da6a8cb1ae2e4628ed01c1b4e30e64b85e864ad2192ad864a7a51c30c659732a65644c94911256c649291ae4c51f0db14a4744b8bf3145a4ed123232232a19372b67187a02f48c9c636c6292b0b1324538261922cc658d717238c568c500e5d833a3e1627686a8db15b3243151f1da142718aa0ac2c46d89917210a7188b98a47c958589da11247cc90c432c6d8c927a51c8f8ed11938c6d005811d2344708cd)
(br 174
(k 7 19 0x38c628629da354748d111727610a718e92e438c768e930c8b8bd1da3a46a8d11172e4130e31565288b8bf1312e44c51904c9da354748d14745511d1aa344748b90e94643554f0a11c64dca51b423a3985e8da3a46888b93b11938c7497222e52ad21c63547494130c010d52763a4688b909d8cb2c46d871a5e3b48b92b1d23551d0f42fc9b9170cb1c65c8c31314641865c8b88ed2c432cbd102314a09171aa34474a3a248749ae324708cd)
(k 9 21 0xe94ec295312b22ac4dd1d11d2fc48cc90558e948c8c8bf0831569885c8a52843545c91d1862942e4748d148cbb0bb2b6648e601c130a123a22e474bf106504344ab1862628c8918c3232564988a50bf474344748a52ac01117324490a517e234a789b17230c8c855a761a2508418a10bd464988ab08d4742e4bf2ec29e474bf11d2aca08c30b94642e48c88323a1c6468ac91d2fc0113b24629498846a3a2fc45c8c9725d87f12456c3a4618b948cb391f26a2f4c90c48e8e91a22849b87d1364645c8c329e17a3453b13b2622ac2fd1d14a46461861a822184293729e2f49a9922480725c28430d190a54c4ac88b8db2fc1a25f8e94743a45295614248cac9311312fc5285f8d11d28e8748a52ac010a517e1f44d91917230ca785e8d14ec22e5c8ab14221ca08c32321b630c6a936294430bf282294ac8689194ec3b4718e91a28e80e4b88f9921fc550c31422ac528718e94744745c97e0ab4744389b2821aa8c83551930c528861062e4ac9311562828e84d97e5d8538ad13d294c911d17e4c445cb90e34642e48c98623a4d4c90c92944745587d0db2fc4d9410e34642e48c98622e6487694a218618b92b24c455874a3a1725f8529925d85291718a354748d112322e5c8c91fc3d13724630c55871a3a14a648508c950436c6a8ab1da5f8474b90b93241723251d1da3e89190e2aab68628b910e38d4f11d564465310bd294324688ed26c4745f87197230c8c855a76284294c90c407215691ae38521))))))
(k 0 0 0x0))))))))
(br 60
(br 204
(br 112
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 156
(k 7 16 0x3b4528b948c6a8ad12a7686a936264508b312327a45cb91ae61824ca72822c4c90bd2564f4948ed32c4945693d14247ce311f16209347c929312be33432c508a724e919563246a85a9c6688718d70b113b334cb1723146a85a91d123262668cb09b38c5c8d53442c4718b71aa598588e31ae6185f8d7136648e605e93b45cc51963242c4649a223248c8e9da1a2718d528c294ad953286354db)
(br 147
(k 8 18 0x35cc3076a32918d11732a62f4a191918648d310c32e46486a8c517226c48ca09a21aa4748b9231ae324c30c32cd570568d730c988831232cc2c46a8e618aa192b04da7a648918930c91cc0e69893668a463449891915a28e5e8b31ae4a4628d51da518618d50a31567692b11f3246282ad4d2462c46a8c934459886b4843891a321cc3547d0cd4c44c4d714a13e9486897226c598534529532b64c4919da1da5c8d730c48cc95ec47c254d11da6588c8b117e47c5089b1a2718db)
(br 144
(br 183
(k 7 15 0x26c93344658d716630c474e30c33246d84d8345312765586b8ed30c418b319636c71b565289b2622ac26cd11722cc658768bd30c6b8284db09b3445c8b31961aa2f4c31aeed8e311d09b3446d84d9922e4658b30d517a618d71c6c98b61a2474648ed0a536c7188b8d530c3446da622a66b8e61862f47191719219226cd11ae354a3)
(k 9 21 0xed22e354648649a235c688ed2462c45e8d507d1b638d1d0e30e328c628d121c224518ad3258d33e1b626c988b28c917a8e8768d519261bb60bf3247694a18a324b90e335d8700e22e3545e8d118a5dc3253b1232e42e54f11d4c45288f8c310e2e4958958bd4744756d0b918a32d3b0c929438c324c31363445c8a119623a3245ca76192528321c632c8fa9e1da98b861c66b88b8e31da3246a94617236c528c517a474a784d9aa3b4718558db17a53c598e3196172354c31cc3b53115335d9f10c36c628ed1aa2f46587698623a71862871a3a354314b9123324324a510c3b5311aed584f4c923e32c719311da192688d70768c90c5354688b90d11da2e4918c31aa172354c90c9294a3634634518628db1c68e8768d51926186191d2465c86494aed8689aec39ab6dc1da6191d17e23e64876a6219252848d1d186354344c90ed4c4324a501c26c36cc30b917a8e8315231669d868a621c6474958b9123324314688b34ec3b53106436c9594f11f32432468a761a29886e1b64ac9d8b9089324345310ed1aa2e4688449921da9883225653c224c90b31a29d876a621bb560a7324a511d11d3b46a8d11862e4528c91fc5b1ae23e35c628e314a18a7686b9aa23e4ecc90d11862e4628ed1b638c35cd50a723e648321ae30c919171723545e8ed1c62766486e2188e8db2564ec4d8919724c426cd114a13610c6d9921a26b8e6c98688db29e2cc5c8cb0ed1b6619310558d14745c8b319615a2cc5c9864c5931ae38c35c918c31b632c718c91fc47c6a8cb1da2e66888e8c91b64645c8cb0ad1662e4c3154988d71c6d586a8c91b61b6628ed19615526cd10d135c7188625635426cc92322cc6589b9b61aa6191f2623b4718d71cd57))
(br 171
(br 57
(k 6 15 0x4a48c92b09b5549b923141246528874ec41865a6236c36c6a8ed30c30c2c45f8c53642f42e4c34c4504d113736d1d0d135c50424cd107536cc9)
(br 189
(k 8 20 0x4bced19648c6a8c913736c4acc50b934447ce31ae5044eca518636c5c92f1194c4ac8588d14742cc41a461a2558bf1413241f12301f4744d9551195049b8a513723448ca10d12ac2e4bf11d3240c4539ae0386492323210e3251d18614a6b88c92317e21d310b317e5c89e6c86491f252464768c52762cc3b46498635c5c9311962926888f9c6c688c8649b64a4658b90b331476824cd71726888fa62186718322524ac2e49b94117e6c88ea6232c4dcdb09923e6b8919c628236cc90b934455)
(k 9 18 0x2949191918613148cb917e17e2768c9411b63451d14132429cd70b911a1628c8439561725f85c936232618529ae32430c30cab1422fc2fc558d125e36d1d09b32432cd701c311411312848c8bf0db15630d1d0bf26e26c6185e8ed1865c92e26e2e45f9190d526c618fe12e648d71254f2621628e8a52aa1bc9b9232b223432cab09b2fc494c90a735c4f11d17e26c618a50b92844653b0d11965589d8b94dc29cd71371361365c95917e17a17a5ca62232618529ae3f85299218646430c4f9192e44eca517e17e564978d11b68e85399217a29cd707c4ec8e9370c348cac88d0a535c32c689561725f89299227b7a13630c418b91194c4ac8689562fc204589311b63451d08e94a6b8929922a85c8c30c34645f85f8ab1a24bc6da3a1b66485e9ae23230c45c8c9722fc2565f8ab1a236d1d13724a648a08c317a6bb7a13630c918b91194c4ac8619562fc294438c31b63451d0a535c294c915430c8b8c916147c918769562cc4ec6b9a223e988cb0d738dc3034a824a48c9231562cc688d726232c35ce30c91da1422b4db1562cc3b4e31963142e44d9a20c8588ed1c635c5c8a08b1324628719a22ab562463242b45998635c5c84d9a24c46586b9c613630c4ecd71172e4648b69a213d32476947252ac88f8ed256988e319618a324db6f436c4d8a52be0d95053b17230c2826c9922be558718cb15630d230ed1963253709b0ed2e461a321b238c689311966b8aac98861921926d8bd0b33146b8b91da1ae504d105ca46344658db1ae1b664b861da988529c62564746d8a511d324464648e330c3247191d14a6b88c9721c698b261aa4ac5c8ed0b948c504d1262324658649b614a71b7a1da48c658db1ae32426cd10cb4c4294e30d5141324629311723b4688cb0c338d931545b)))
(br 174
(br 57
(k 9 20 0x464769722a65ccdb13b14a54c7699623a718a08c2a62494aa923356688588d11c63b46a8db0d11b6438658db256a79a22dc5e8e31da36c6a82347521c32c6d92b53c434a4928d12325049885299636c3451d0ab16e4d8b61a29d83152317e24645cb92322622acb392f0b12fc8c8db4742dc5e8e31da3546d85f91f1c64385e8ed1aaa7a462f48b8e31da36c6a87191f21c2f4768d553c4f0d14eccd70c2e4c31232822fc48cb918646448ca09191563446da3a17253c61941123282464628db1a28e892a761729b87a14a5043b4b918646438ca09191b63451d1244c4ac92f2824dc36c7d27621c618558c348c48ca510dab09f1862aa2e46d9194c44ac8c87b15636c68a3a0b11969e9431295244a51916b5dc979352822ee4bc918db4c42ac68a3a668918d124a38d3b67cd908ba7653c4ed232aa24647c5ca621728c85e9191c63b46d8d509b3451d0b70b136c528658db2aca19230cb2f4768b31aa38ccd0ad16238c5c986b78718d135c1562cd312522e4769171aa38c2c4719861a22f4768e32326584a4a09311122549299a45cdb1aec98c9)
(br 81
(k 7 18 0x11d3b4474c50fa4ec6887694a3544647692b2e4464919869191d106554508bf1364dc475190ed22e5c88e90e0b9262918bf1174642cc768db1564dc5f8e31a28eb261723b4c30919724c44ed4117e22e8c83b49723236c468ab09b2fc68a3a30d6f0dc364719ae11d1728c8e30bf3448b8d71aa2a81729595548c2e4a11562fc618aa9312ca4946289b4644ec5acd928218a6d9371562625f8e31a28e8719aecf8c9)
(br 45
(k 8 21 0x2562ac648d10b332c19a65a461da3546b8c920c3b4648d11ae49b9e6dc718db0cd30c2a8598ed0d23444382a468a3a558958d926c648e30e3192528b90ab0b970ccb068a7651c9b9ae1692249493528e53cdb0c90ad4a4718db30d8706e6ac50435d371364c48e8659561969184d97e325492825ac3d91931620c9589b1a24c4718ab0a532c4f99a1da5c87186b9a245c948b9256324418688d72ac4c4cb6ac3b4928c91c6618d592b36d6f07d0b326c2c4a51c632c6d82fc9b3443b47192330c30c294a10bd38c8c8cb35c3146b8d50499ae6887d0ed1ae30c8b8c521c314a50641da7184d9a230c3e8a522e3545505e8c3364b91921ae3b4a1931166354648d112b32c23e6589348c4c4db0b31da618e333593)
(br 33
(k 9 22 0x2324992b2621924d8d11c630c558588a532c2563d93b0c926c688e31862ac2ac52996c38948e32323344c43351d1c6688d717223e4ec48d2b1ae658719661873b46b8919c6618c970c70c284c31926d83704da824dc9196d2b253c3e8870ed2e4618a7a3225647cb28c51a2464929171b630c9d8d5334504918bf2322ac688db4744ac26cd10fa38c528b315f2764accb0ed2e41c68c98622e6db8632470c4d8d135d9f2de1315049187d10e1da5c8c32321062fc4d8d111a2ac8c8db474344174a135c6486592b0ab13635cd1166256618db123232232769c63256f0ed2763446a88c9c61f46d8a792327638cc30bf1da36c628a50832e42f46c9c63451d19219638c689aecfb5622e36c474d10ed30c6a87d0d135c32ca50c32e42c46d8d154c9795f26e9886c8d11aa36c4111d0d14bc6d917246d986d8be23248c8baee1aa36c65a9e12f26d3b11d29e45caf85f2764dd590ed0832f4b90831a447c8c92313e6186d8fa1da32c9294a276156689191966b86e09b344718d70e32f4464ed22e35430cb9154648658d716e354768559a215632c2acd148c32cdb0db30c648e333593)
(br 102
(k 9 19 0x252464a09491254d46b8345534743453b26232232ca78b31dc4648d0831365c84393b15626d3d12927a4eca68aca6a464659231ae24a32c6d91953c344a09194742dc558db18698b9e25626c689311c630c5584a8a532c6d8598b918a3453b67c20c4d8e31862ac48c5299636c48ca7ab61a235d3b5bc5245b53d29a4d4595290e327c8c8cb2461da48c65a9e1623451d0bd1b632ca78c32769888f91724a4a48c89d9ae5644646ba9a2b29185b8b11aa284619661623451d17712a294928c51b630c9da62e78b088c881504588a1262344718c315636c35ccb61c1f12b1261ac9d864936344718c30d12ac6d8959961b8418e315636c658768b719236c9b1250ea2948718626e6b8958cb186a78598b918a35d3b12527a5b4949190b11a28e8d719648c29a448cb186988958cb186a786a8c51ae9d81a528513162cc0787b1122ee2f8bba621661185b8c91b64d89a92514a438c31ae25632c988c353c354628d74ec490b325627c3249b1c630c558959961ae9d8db0dc6713d2324a44c53506a17a928658e32943b46892a3146a8948d522e48c988b31c62ac26ccb1b61b63447190e30dc31ae1563364d8d147418c498b31862ad3b1651125ac594988d74ec2e8ada9e0ba2592b1561566889f1b632c30c558cb48d9305fa82284988d11622cc618e315636c254cb61c4f)
(k 8 15 0xac91929e4dc35c9b94a1a28e8688cb26e5584d8db2fc2dc5e8c32e42ac418cb186918a08a3a461f44387697230c8c8989411a24646da3a1a20ba509aed589d8bf2321da5c8718b31062ac8c8db4746189b8a113e32cd75bc4643b4b929e30c48c558a517230d1d2762462fc3b4b918646438c688a517230d1d25c5049b8bf2324743b45e9722761d45c8a521c618fe17a6b87d1b62ac52a3a1965c8508ab4ec4c46d8d51724d85c98628232cd70c30cb2e42ac658e32949b8bf0ed1aa36c9b13735c970f447c2cd232da2fc8c87697230c5ac5592b1a24bc6da3a2524dcd70dc474504d71194c49b88e8a519630cab11d2e44ac8e97e2469d89ecf8c9))))))
(k 9 25 0x4bcdb262126c986da5647c5e93b2861b654c9d9432ac2ad231660a15ec568b330c276bd9962323066d95b2862645c923192398558cb3447189e892a9e48c8c93b2523149a8d71712822c4948b923eac858a3a1b630d3115524a689b21b61411424c46d92f3646586d8cb2c43b53b1172e59f0cb15336d2b0bd50c36cc90d926232c55a461da6184987b1362ac588cb25630c648979291966d859972d5898858a4622456cb73443566d8ab0b948c2acd1166256658b638c1c49886aac22845886a96638c618ab19622e6d8aa925345870c51aa3b45884d8cb36c4c465a561b2618b90db324a18559a215632c688b919230d231c6c98860b31ae9d92b136284688e31862ac6d8588a51b66595636c718cb0f61da2dc648db26c17d2305f14e23c51c9b08c27c6da9e1563446d90e30c4dcd707b1363451d0d118a35d3b0b71aa30cb30c41ec598a11a262c9593110626c718c30d12ac48c5299636c6448c93129e36d5b1251d232494a492928208ea68a79255dc45d5b14f1b698836d4f294504354b114236c6895b0db4c4050e327c294588db32c2943d8b91744946891f18a32d230db0a22848915448ca391725e4ec8c9291ae2464946893b25e4a5590710db2845e8811a2b68588d147432c718c51b630d310dc1723d8b30c926c718529961a2558c30c536c3b46ba76338558508d132c418b92322a66d8b31863247188676c354918c90ab3442c4cb13136c4a46c8c912936d530d5166a18768db2b62cc6a90617a2ac598d71924986d8c930c718b623e3b46a88716e4bca9876ab61ae29c7b0d72acc197313622e252a99b61aa958b30db30ca18538bf18a918c90ab246688e35ec32c2ac659a22dc5292317e314598d71da3545dc3145ba9e4c4db0b130c648e31cd6f))))))))
(br 112
(k 0 0 0x0)
(br 165
(br 42
(k 7 17 0x949721c68e88b98a3b46b8d511f344748689362f46d8e3474528d50fa2526b8919861ae768628d11da53cb91d2de8c90d51a21c635468a3a1c66b8ed1191da618618b31a25c8c91d2c6848ced196282688db1c61da1868e8a515645c4eccb1ae5e8d51923a55d0989a247c6592b1da16a718d51923a521)
(br 207
(br 81
(k 9 24 0x1da30c6a8c947c3246192619247c7714963c30d650b919230c748e32f4508988e31d23253b0a135c30c648e923226c988408b11a22847697235dbd11d186354748c91171a23a46497235c4ec648e91c634445ca129222e3446a8c31ae3251f694474618d51d23244746497235d5d724658918e309f344768d51d21a2648474c5262324748d11da5c8649ae32c191b22721aa364688e314e3a51d0d126c3b45e9371663a45f8d12e438cd70bd1d2618538d11d2524c90ed1c6344618e90ed22e34474b7a1da4dc5f9361d2648649ae0b93b46b9171a232474b1a3540d11d1a238c768c31ae3a46a88f8d1324191842329d94129e2323a4c30a39721729c92b0b953c74a460c32764b94a2ac5f83a4768a117e5c84ca321da52a6224a24a4ed312729198a5047193717e45c3e8ab1a22dc6d8c31aa3a51d053a3e364c90c51c63244d8ab35c2511713147c262688d517a29c718e94744749d90e11d4645b8e91da2845f97217a3647498628e0fa344718e9474474870d11d232d3b0bd11945c769371d232c5f97217a36474986d889d8748d114a8e8d512b17e5c874986c685c8c326c3a4c90cb1c61b6354538259c63a443a3a0ed12c9d876a562568b8e91965c85e8d91d2618988c326c64aba23a314918691b63a4588ad1da2f44387498619652845cc51d23b45f9721a2648d54e43246c9ae1e8528c50bf344768d518635c7486899224622445cc51d23b49b8bf0d1324b90688bd1d28e88e89f1a22dc748ed26e2fc529722624d87698635c64b6223a2fc988a10b3246284b915630c2ac9894a324294d736431)
(k 9 21 0xa51b21b2344748db0db294558259c68e8598e31d2618559232b638c5986494a1d26187197a23a3145290e284658fe09e17a23e918c51d23451d4c424c3d86c9862acd70279ae3b49591718a36c6a8ad9924d84d8832321b2619231661da658a1089324b90b914f30c30c71ab247c2cc718e918a9d88b9591c6b69310ab28e47c5289318636c71a3a0ab344648e32526b8528ed32c670d51923b4718e91a21b630c648e31d23455d0c31923a4718db1a2e48cb0a50960f64746597223a9d88c91f26c618c913735cd90c51da35c6d8e91aa324688fe186136648d51da3a46888b9b632c344e306430ca7862a3a4ec6b986324628d71aa34474b6214a2f86b9214c43246c8e91a236c7d0bd18a3546b8e91a2d28658d11b2314870d91923449b0c31d2344629191665c82b464a7615aac96d0c50fa8e8528c9186354748d163420c6190e1924d86c9291d25c87688c8bd2e438ca54c43b4628e91a2246648d54e43a4718d135c0d0d71aa30c558db1da32c748e31a20c8c20d14746d876a622cc618e91170c347c598c51a23b45f8cb2e447c748ed1a23e88b93b1864d8688e9324324688e935c32c689c61286189b0b318636d590c31aa32468a761622953105c8a51866c8ab19234474a3a1a2324d70cb38c3d056ab24dc5f8a515626c30c658e31a29d84ed175dc344294e31d2988558db1863a4688e34743447499217a30c3d89b15638cd712497))
(br 222
(k 6 24 0x3445291d2fc97a3e53c9d84da62354a39192522f49592311d3141928f8d12e4768649ae276658b30d536c1da5c93b156284598c91ae6186185e91d2aa4ec43a321f4528d726e4bc6589b1a2718e9)
(k 9 19 0x27645c32c9d94f2e42e4870e31da3a48b9861b61c65e8d515630c538b911f34474a3a0d14f4c901d9c6324749ae1d21c6259aa979b2344768b31c64d88ea9e1363b5311231235dc2c4e32b64386a8b31963a53b09b23e45c918872762f8658d51b238c38d311da324a50b30bd38c7498605891d45ca326229e7688b96e26c5986c8ed2622d4c31a23a46497218617a718c91d2344989aed2849864a3e23e5c86197a524bb8a123253c324918d51d24a471a76172988918d518614a649291d223e71a3a22e6b88f9969c8618a4a3a2f42ac871312945094f2761a26484d8c31665c8719ae32c14a648e9166354618ed1b635c3a4e31963088e84da621ec11724cc92945c94f16618a294a78b3172918588ed30c6d8d71961d2718b629e4ec528c91b638c324749861865c8558db18648c7190e1c66b8cb1fc4c43151923a2ac474bf29e1b630c9b06a9565285891f3241728c91d17e1862849b1aa11a5289b91f3241aa5f8359922765589b0c930c50868a624656f0c4474648508c92325c88e8c921c3a4649863088e8bf0be26c5c8a12624642b68f99223ea788f8c930c5b1ae518688d511f3242145593b1928e8648db2943a4c30c335c32474a921623149497a32c47c768d519235c688e91c61284492329e13e3253b0c34c4344948e928e38d1d0d135c6587a13624638cc78bd4742f85ca9e29ebb85c8c34ec2e4688c921c47cd70ab2942e4628d14c4658924ba421c632c474c51313444c49b12525245c629ae3b448c7698617a3b46897223e648e908e9c62fc9591719623a30cb91b6262768d71aa1ae2e4d11923a5b104acc31668c91d196262689171b638c0a3156438b92828e88f9412764bcc30953b46b9171965e8d51923a55d1231721968b8d123a35c35c4d92f23a718d513d17220c4d8a718547cc91d290847cd122e26c528b311f38c958cb1b630c30ced1d218547c918d13246b8d54e419))))
(br 156
(br 81
(k 7 14 0x14f062a2e35474a761da61826d194c430c2342f483232918e91c68e8588d11d26488b9ae14a1da3451d1921a21925e8cb1da5c8768c91a438c2e4d11f43b4c31ae3a46a8328f91d15b3243245c9a23b43254f0ed1231da43a6224645c690d11f4324c31ae3a46ab7a0bd294618db1c63a4688c91171d23245f8d11962843148ba325c8688ed1d23e8718c31b63b49b1ae3559f)
(br 189
(k 9 24 0x2762326189b26e23226d3112312338c688e9474344c9074a462fcaa85f2324ec32cb90ed16238cc303b3243246d8e326d8d0718ab4749b9550d5464a78bf03b3243249b0c31665c8c218623a5a94f2621b68c861972186aa93717e23e38ca512b26c344c90c30b91d28e91912b53c9b8bf11f3242cc718719862944da6212871874a764dc2f94f2aa2fc3a4c90a54c48c8769291c66185997219238c9b184464718719861a29d93117e4dc354a50d517c4ac8f97223ea788f99219238c9b6345b074a3a53c8c9312aa18a1865a9724dc5f8718db26c48ca513b32430c8c93129e1a243862972186aa93717e25636c9b11f29447cc9094c315617cac8a12be5cca787d2621b68c95514a23a9b8bf11f32445c8f8a11c64d88f8ed1925cb1a1562943b8c3126284474bd0e31a2314528bf21c2ccb91961c63149b184670c31a2354748598c32e43445cada18a344a793b17e1f4aaab21d23485c8bf2942e49893627a648619191362949b8659372e44f4c90b92625f86195523226c528b912b53c9b8bf13d3243a4718cb18626d3116c48c688b928230caa8768d51d28c89897e27a6492e1281f471a3a4645c86a8e91c6618628d11d232c5c90e1a2648718ed26c610d11d218a528bf2aa46432cb90ed16238cc313b1a26488b8c91aa4db1a0c848c688e947436d192aa19630cb926e2fc53c989362465289d9921864ec24d5510e4c41668c97223aa093717e1724c49b11f29447cc90944645e89d9421f4a48688b347c344718a521c2ccb90e32764653119619245c9b1843446193b1aa3a445c6591d26e5c8689921da30c4d93b18a3547484d8b32e4344c91844f0748d14745c9191361d261861a8214a5f8689924bb3e22e6b8354b30ed30c2c4ab1233446d84999638ccd)
(k 8 17 0x1a23a45c861a6223aa793b14a1a24d84d8c314e2c424d3d3244dce309b0d12ac528e917253c598768e91926185e9c60c88b9ae156344618e90ed23e5c88b9662523b46a93638c6bb3e1c6344cb0749562cc4ec599961923a4931da166618e33342ac748649362769884d9722948c94f1661da3a46498623a7188b9ae1da35ccb76c30cdb11d1421d238c6a9861aa5585c97e1a238c9b0d5172528ad892a7a30ca099222e6b8718b915656423a3e8be1a238c9b0e312c3a46909b0ed2ac748db1c64385c94a1261268f9921da47c6d8e330c45cd70642ac9184bc68926648b32323a46a88f9da35c3b47486a8c947cc3098a46658688bd38c334db76c5b)))
(br 144
(br 81
(k 8 17 0x62a6e8e9230ed2944ecb914253c5f9312321d22e4a09861d22e44749b2624649d89da821a44748711930c2c4a51546484d8c90c50b13245e97223a988588ed126618718ed1aa3e88c84105897264864ab21a498864a3a3543247689330c354618b91f41914f10e1da36c9b0fa1d261856992355bd11f19252ad20e948c3553714223e5c88e94f2fc38c9b23230c4f45391f3243a5370be1da9185e90e8e88f97228453cbf23226c6189e8a723e6483206da928e88729e2945088f9234ec8c8c31922a868a62b78d7)
(br 45
(k 9 26 0x13117a47c4746d8bd62cd985251d5dc3a53b29e23e5c85c8d51d2618b29312be50491891a7653c8c86a8e930c5caba23e5289e8a523e56c919921864ec688e9172246a788f93d28248cc911f13698aae12648c5292b09617c3d8ab1b626c5c8cb1c62cc36c9d8e91c6618918c953c4ec324871422ac5f86929e4dc2f8648e91c68e8689364642ccb90ed1923a471986b485e8b923a988618bd1aa344748b9192ae8618a50c90bf36c5e8e91c68e86492b26c38c8f89b5b45c9190d11c646474a7619232d4f11f23298adee183b4c31372822fc74a3a17c4d8b912353c48cc94ace330c30da923210e30c413661b6bb9950b317c3496d26e4ec4d8b90569daa78448db2466486491f295690b923a988c59411861c69197726e17c8c94f26226c3a53b0c52945c8c95743244d8c311f25e2aca38a1554324bf0bf57c53d4126e464344598e94ec47c8ca62b7b262465345994f0e91864dd1d0b31965c864a761923549b0d5192528a084d8bd47426d3b09b1f44ed6d0d22cc2ccb90b31c6354c30c923e52ad20e330c8ea62de8689ae18a30c688d71661ae6a86294a3a45c8c90688e94746d8b90f632c2845c8e930c344748db17232c284748b930c43166192a7891a6235c30ce30d11d217e6d8b90f632c2845c8e930c598688e91b62e4658508e9172618b310c3254f1234c46b8e30ed1aa344748b91923fb261da4ac6d8c91a232c748e36ad570ed1ae3444749b0bd294748b911f53c3b4718bd4c464ade2a82255523253c344748e34ec4ac769471b63a4aa87b474464b68bf26e1d238c6da3a26c2e54f0588db08217c5c91226c568c32466486491f295690e323e475310e335c4ec8f95f142192aa94117e53c9b8b92321b6344748e31928e868a621c66b8cb5bddb)
(br 201
(k 8 17 0x64a924ec5085094a2e43249ba3e1a2354748c92824648f8d21c66b8948e318a5e831474a7618a36d490ed1c68f8719ae1d238c6297ab486d89d9862844986494a47c4d94f0ed12b3446d8e947430d310e335d570d732c4c4324b906d8ee8e86d8e924c2e4bd13b1b638c649861c66b8cb0ed19252a3a4dc5f92b0e948c528b911f1d29d89199246438cd711f1da38d315bc35c31464a7618a38cbd0ed1b6a48598c91c68f8cb5a42e46d8c329e1a23a53b0ed1b634474a3a23a30d310e335c65aae0c8648d11d23b4718db0ed1d2325490559a2324748ed1b6348768e924c30c748e32f435ccb14f0d11d29d9592624743a4768e30e94ec8f8d218a38c8f97a1c66b8749261ae65ade1422e4a4868ab247c9891d0769862cc6d8e31dc36c749261c66b89d92b156314bd196ab8aa2462e4bb96d14a30c48d4f2764dc8f88f8db17a6485ca32186988719ae32dbd)
(k 9 19 0x29e4c436d1d0c91aa47c690c91c636d8f0a5192b285c8ab1d2314bd0b928445c64a7618659438d4f23e1b630d591231929d89d94223298b3e1c66b86a8b91a23247485c8d51d2294a10d11923a46912918a2c47197a2a8a493b48c7493b474b9876a6217c45ca509330c30c64a3e192524b90e335c30c9894223e136688db1da38c690e30c347c958c52f56911d13b1924989b0d530c3b4a51ae2e4344718c947c3545c8e928436c918ed1aa38c748d20c338c948c52f4192498a513630c5c8719ae1a238c770d11c63251f0d70d7354768e91a41ae7192918a5e83223e192618b31c636c5583b92b156b98748c924c2e4748d528430c768b91923a46911f1c6314bd1556f0649362e4529772da2ac8c94f1b61a23a471a7618a344294c917a3a51d091986988719aeab8cb0c91d22e42f4748e31aa618498db0e930c7190e23a5289d94f26c465311ae0934745c85c97a156528a489330c38ca11171929d8719ae0c85e9490ed1266191f1194c4528a10e31d29d8649721c66b8aa2b25248f94f26225636d1d0e91c65e8989421d231468a761c66bad206a9b6a48c31720ab474bd0ee2848f8648d11c646474a761c6a788e8aa9a298854cd135d6f0c312626c5c94923e5b4508bd0c91a29d8498629aa3b49d8bd1d28e86aa9e12330d310e335d570d732dc3))))
(br 174
(br 102
(k 7 19 0x2ccb3034388a126218a9d92b0c926c6886895625665840856919504508b1156344988959960f8688b32622f4648b115614a658628c924c4f12b13648c5c8b10d92ac47ccb232256354b30ed1aa45c688658d92ac3645b96623e2dc7692615632c68a46c98c910c4a4b09492824c445d2b12334447c959961968c8c916c246688cb0cb24c4d84086ba82284588d12622cc8c89899616e324769266caf615a6185952936c718e9)
(br 42
(k 6 13 0x36c6b88e92b3b4c51c636c48cd11ae4386b9232f43146d8fa16232ca50e30b13b4c31aa3a432c6189da2e5c8c9)
(br 12
(k 7 21 0x4745e8d51a21a24d8689ae0c54746594a17a3b46596118a36d4f0ed1a230d311d20c33b4749723242567688e97a3546b88e9a21523447193618a528e91192e4648b613b4749785289b47c8b8c51ae3544acd11d20c33b4749723257b14f28e5249494347d1d1362dc59824d1930c9d9170b932c6d8e311d3446b8d51d2324a3)
(br 81
(k 8 19 0x1da48c62876a5632c6d8d11aa1a247417a8b972246474876ac618d71d23241964c4a50ed2e446845cb91aa508ab17e2628c836523276504c31232e47b1d238c1ed372d64ec21cdb1562fc688a39232ee4dd4112330d1d0e935c6484a2321da8e8b31aa1da6587d13630c6d8e31a235c748c910c2ac162628cb1c65285297e284344988e91423491913b1d21ac658bf2e423a628cb1d23b4718db15618a32ca521c3549893623a4ec7486ca46618629ae3243d)
(k 9 20 0x9194f0cb294618688ab1b68e88ba6e2e25053b13735c648919192b230c3446d8ab47434491a7632447c9b9ae128919591861a22ac6da3a22e9b8aa9414ec6485e9ae2488e9232324dc53c658b32e42947d11926c48d3b1863244dcd71b52926e464a193525e4aca788316d2849893b1194742948d11d1865589889b2fc32c9d8c348c6489e2764c45f8c309b4641069191917230d1d09326e30c71895a825289493735c648688b91c61da354748c930c344618e91c6438688b91924d86494a0e325247d1d4c4344559ae22e35ccb70c47caa91724646413e659172e43b46d93b1c63a4c30ab2460f6718db2324ac2b4c31d21da3a4b91a28e8c90d109b4dcd76ac4307d14a1aa324748e330c988658c92e430c688e31b63a430cb91928e89293735c46430d23141564a7855a622622ac9b17e32448c8e93b26e1863a4b90ab4c45f85c9363244908c9864dc8e86d8fa262508ab0db26c5f8c90f447c748e322e32c4d90e0c34a46494a29e6bb561963b49d8919c635c628db1aa344748c909435ca09312b24ec36d1d11a23a30cab13b186918bf19226e45c619192b25045f9230ab0c3464718e91b68e838c62a46528c90d12826bb922781da95a621c64dc61a7618636c9b19218636c718e91923451d14135c1c632ca517253c438bf0b31968c86d93630c648988748d114a2e51d0b95b44d86889b172ac86aa9e1725048e91917e2324d9b230c6481a1a26b8da1861c636c68a3a2e4748628d11d2988bf0718db1a28e8b91d253c344748a5136988bf6ac4dcd71920c34746b9372762e45f8c90d117230c8ca466c89218a0e348d1d11d504a789b17230c22e6c8ed1d232c628db4645f89b9ae3242525d7b)))))
(br 81
(k 0 0 0x0)
(br 171
(br 45
(k 8 30 0x2322e4a791f262324314748d1474344719ae11d30c688e917227698871a9e1a23a48711926c47cc90e31a26bb562b4a394327a4392526a4a41684109617cbb94f0d24dc8c93b0d126c2ccb90db24638c8f8c930c56cd711f1c6314a50769863a45c871a9e12f36c7499227a6bb561722ac3e8749232326187693622e5284bcdb24a6489493b35d930e94c43246d8b318a3b4558d11963a435ce30c914a1da2cc748e330c4ec648961922f86191d1d24388c91f53c3a5310cb1865c8649361c6344d75ed8d064d2861874a324dc5c88c8e91a28e86193623ea789199229e51c9b9ae18a3a5310c316636c47cc91ae344658529c63a432c3b4c32e432468936c684748f90e6cc474233165dc2585f0d218648d5929e4dc3e8a50e92e430c9b11d1b63a4c911f2526b874a62b4bb61a238c6d86b8ed30c2766193617a5288fa9e1a25c8688db324748718e94c5bd)
(br 189
(k 9 22 0x1291c69d94f0e32b28c9370c926c4646d8e91a28e89291f1c66b8628e94c45dc9d8b307b16638c7498653c36c4b0be23a6b82f87b1a42cc9b0ad18a3546494a1122ccb90c51d2988c223226c5293717e3244dcd711d17e5c9b22823249b919071a76918648ed0bd2c4719861c647d310c514e38cd70ed1924d89d92319236c658d11d2186718c22322468e89b9ae1869888e9722fc294c9365bd0a518623eac8bf0db3243254f0e94c435471a3219630cb90d535c36c5994326c4644ad4f0e34ec3451d26e1665c8918cb19238ca50c923e4ac9b1372826b88f9234c5bd0c918a3a4688718ab2f43447190e1924d91f1721a25087191f4c426c618e335c1d2498831b62cc771960c88c8b929e47c988688c51d28e8929921924649b0c51aa6b8aac68354314db2324c4658ed1c6344748619371925c88c8cb1b638c748d10db324556344646b8648e34ec464648e91a28e88e8d72b6bb88fa9e2824dc38d3b17e324524719ae23ea787a119474718d11d22fca789199226e47cd712448c5c8c31233245f86191d4644ec9b9ae128618c918a3b46b8e31a23a430c59972308748c54c55923a5b4c58ab2be26ca79731314dcaa8b38e94645f8c915913d464a79370e31729d8bf1921e89891d28226c9b89194a2fc6489214e6b9b20c336c5991919634474874a621a271b1aed8618d719636c718ed1a23a448cc90d919236c6193617e324749192e4246b695929e4c45c8c30d126e8e86b8d1196558bf12332432c6b89b4646d0a09b6464988c51963b4688e90d138c191410ed14238d310ab23a918509235dc48d6d29e29e9b8658e31a29d8a797e2b648cc913b282344b893135c250c51b61b6648cb1da344748689c62a88f8a0992464988cb1da344748689c624b7a4b89e89b0c91a236c74a3a1d2988658db1233249894a1da2cc748e330c2464187698626c9b8b319232cb90d12e2524a6892a821969b93135c1f)
(br 33
(k 9 17 0x1190b94ec48cc317e18632c4da622ce246a0919474494c907d23a23a529ae2aa4dc8c8949471c69d85cb16172bb89b1231b6324748d147447c689ae1b6a78628e94c5ab09e9924644d9370c517e36c748d1474a78618e318a3a53113116630c748c91965c88e92923e4dc989aec983a4b92822628c8bf0d51b64d8558db1868e89d9921962f4d767c4645f86197218a2e44649b1b630d1d11d324294628ad97a6b84d8598ed30c688e913d23e64868891a323a46597223e344ad9ae1da35c628cb1b638ca570c2e4918cb1d238c4d8d74c426c354db23250c325232622cc4a4ab1a232c7486b9c6d582944da8257c5c94f2322321b2648a09a23a46da3a0fa32c5589b4c43b48c8db1d238cc31251a24748f9292e24c4d764dbd13111f246618bf14123236d1d11d3244a49e9aea08b911947455862ab223aaa9370db2fc494c914117a6b85e8ed1d232d3176c46448cb914a1b69b85c97e1aa4649b0db3244f4d767c26c688e92322cc6d8e311f1623b47198619236ca50c92323a4989ae32dc31251494f49496d23223ea78948e31a23a53b0ed4c436c6a8ed0c32f4628e94743449d93135c65b561861929d93525247c8c97713653c4ac4bcc926e48c9d8ab1d28e8619231d2988a08d12626b8325592da2945c91f29e1868c876a621923b4629191d28e88f93b2626b83232d935a43b4948ab246324718e91a215a314749b632d8d)
(k 9 17 0xc313148c5593b1232945f85f9191868e85f9921963146194d35dbd262238ab2b248c4186b8ab1b68e8989424dc5c85c97e1b66489189b14a4dc5c85c97e24a648a09aecf93635c5288315656430c55a621ae5086ba6e23a5c85c97e24a6484744da321864ecab0b92fc494c909b94a6bb3ed286191911947426c27ca735c30d3111d2e42e4bf125325bd1411ae2949b8832462acac86b8ab1a28e9311721725f8929922a89e1364645f8a78bf22e57c619192e4464438b91a230d1d1373243145e9ae1c63449883b53113e53cb91412322ac688db4742e47498614a648a08d135c30c5c91d12f1a232c74a462fc648618bd35c610342ee53c5f95f2e410ea08d14746189891d27632d1919229e2946589f1866b84a13b2e45044d8db1622ac68a3a1da32c9da621723a4c30c91862f4d711911d26c5648e89b2e453c5f276246618918cb29448c5c8bf13b4dc4ec9b1232944746593b13698b3e32447cd7125a51311411b64c4588ab47453c4d93b1665c815cb91d26189d89f35c1d26189b9721568e8bf09f35c35cc907498623253cb90ab4745f84f9ae1ae6481a0e930c47cd70b89022c51d14f23a5c89d91d2821729b8bf1920ca4388f9ae24635c649352940d062a3a2e49b8bf19213e6b87a23232c748bf4c5db1232b2474a08ab26e1da3a53117e3244f4d767c615a497))))
(br 180
(k 9 23 0x3a46ba764ac718c30ed19230c9b1561c6688db0d732cb2a8253cc296128e5f4aa93529a5249e93b1594a48c8508db25e4eca08bd1a2b689d9ae1565051d0cb1864753113c2cc538830d718a3a4931c61da3249b1864ac558989a225e6d8528b132c670559a22e4628d71923b46a88b9b6156918658db1aa418558871ae196499432761ac3449b25632445c659b61da36c658b920dab0b71aa598568b330c718e90ed1aa344364689561aa2dcb31171ae32c930ab1963445ca4630c648e91c625232cdb64c4309306b2cc3a4ab0d71d23d8649364ac54cd10b330c314db18314a2cccb0932465543a8950d90d917cbc8b71624f4948c34c46283d89524a6541ed232aa3143509526a3154d0b716230cb30b31b63245e8d12242c4509aa18a4ac918c319236ca50342ac918c31262cc4c4cb0c52464ac618b3196528db1d206c8ca9282ca32264588d11ec3b4648db1262cc689120f655427aaaa625943453512a314a686196617e2cc509aa12626c598db22432c598c319236ca5034324558db19634474832308e30c31b62e4648d11d2126658618c9196314688e915336c611171414bc9591923a48ca193b26a2f29888b8c34f435462a521b6344748a751c20c4da3e6c8e313d7b0c51da3545c8499923444a4db0d72763d855a462462944a99619629a6d8d520c2dc6a9661662b4c31c63a45b)
(k 8 20 0x930931ec4192b1c630c324619362ac38cd11b61ae254cb074a76464b095527aa092f23e51ca193d0e24ec508d15b446495a9e1d2918ad9771aa53c618d7276ac8a494124a3451d0b717a30d310c424c9d8359664ac718c30ed26c558d11b614a254cb08929a3146a894a4a4d44ec558db196528978ab1364acb30cb1a23a5230b717a30d310c5b109215629220ccb16630c648e91c625232cdb10c4c4948a52322f46b8d51da30c648e91c61862cc5c8e32c44bcdb0951ae5dccb11d22e4ec2fcd11ae26c618c91d238c4bcdb09f12a65b2623253c2cd2b23e2b6928aca524749a82f94f1864ac9d8e91ae3d89495928235c718cb29456c8f91d2564d49da4619638c628c34c4464618db192344658e91c6d5853d292824c4658d72762b6688c319222e32d191d238c4bcdb64db10b32562ac748d114d36c658e36345b))))))))))
(br 165
(k 8 19 0x1ae47470854d2b1862ac6d94a2be69cc792f1dc29454cdb186bb86192604d4a73253d0d52ec558c328e4a53b0c31d2384b30b31763851f0c31c25e86b89b23e2945c9291864dc2952b11f2cc6dab60a19768c92111f3446d8c31d23854d12b0498b360c76a3e384cb23a8fa2e50cbd24a56c9e85c9764a4498ad1562cc484d51da23a688e948c354598b98a1344768d71d22e43b4cb1c230d310b90871452e4235192ca9182ccb92d4a088f9361725085c9861725f85d9ae4dce3)
(br 144
(br 213
(br 112
(k 0 0 0x0)
(br 45
(k 8 16 0x5f84d87a1c6918a50e32e438cc309b46448cc9055a3a30c508bf11f2e48c8529925489d91d17e294474b92322466490a8e8bf1424c426c9187a156464c3089246648354c317e324a911f1925c88c93113b26c4386597e23e5c85c923324851172956906597e2ac4d89897230c30d190c51232e4529424ec64aba26e294524658e94749d8b919223a23a9b95f24629438cc329e464648628e94ec324b95bc550d50a91d28e9190c51a24d8628fa23e5c82499226247438cc323e2e4354a117a32c31474a765a88b94ade8958499231432d45e8cb4743153b29e2e42769e92332447ca560438cd7)
(br 33
(k 9 18 0xb927a2ac4195526e17232ca78db2fc4eca10c346464838d1d2b22cc38d310cb29432c71a461c6a78588ed1c66196a26e2945c8718b948c3a5410ab30c30d191920c8648648d530c3251d05ea3a324870c907b38c619723151d1864c4b991f17223e50862a762f46596a22e3b4a50692764c445cb908e9da52845d1f1b6648b6876a6230ca7871a3a3e84651f24645c558bf5659f13b2622e432c748ab22e8e8919922324c45c874a3a14a2e4bf11f1b66487a2764c45c91d0b92fc294c92a430c5c8718b914a32d230a51aa649550b94641369897e30832b48558a526226c9d8559864644f48f8db3240fa8e8bf14a4c44c49b2761566186da322466489215617a8e88ba761565287198614a649521862e438c38cc314a32d232aa1c68c8688db1d264826d312fc615bc38cd70491da3547488e8d734445c8f972092354c906a9364ec464c32462325c8c91ae548598e315625638d1d09b24c354a11b62f46589587b1b626c5598635cb50b116a2e45e91729581)
(k 9 17 0x8e8a78c95243b9310a52f48f86497232c38c74a760e34741528e97e276a08559861b68c88b93723e6483217a4ec988619721c626d1d11d2fc0ca4499213630c5c85c9422468e8bd19618a9d96a1da5288e88e8b91d29195509b22e53c8f9921728c89897e2764c45c91d11d2fc294c92a41907a14a2fc4d8b91861868c84d93128430c6d99214a26c618b92321364c4a111f1b66485c97e3086193b172474474bf0a5324a9142618bd23e5648e8870c54ec30c719721b652859a6232cb567d6905f89b17230c30ca10c3464d11864c49b91f29e26c30cb90bd294b567c3a53b1921491963a51d1172e44aca5276324551231424644d8a511d2e421c348b30be26c3548e9862923e87694acf93b19254aba1c66b8504558e9474618a10c346445cb91233244644653b1721a24dc74a3a11248cc90b92fc610871b632c36c649361965294f0c54ec324b90931422f4749865a82ac34a3a1f4619592762844ed1929e1aa4d88c972324a90e335d81))))
(br 33
(k 8 19 0x4ec4dd3123a3242fc57d1d1924388c8c90ed30c7d0e91925c88f93b0d253c1126493b26c38c588ed30c3a4718c52e5690ed23e528719ae3842ac5f89b0ab30c8c88f8e313630cb911f1b6648719ae3844742e452a462fc50871a3e23e6485c99622e38c648c51d29d8658e335c70892ca8a52ee5b4988b929e1268e88e97a35c38c748c54ec26c5296d2622e4a7864a3a23a5e8d70c918a3a53b5a4658e13241986f2be5543254126e4c48e8618c948c30cab1312fc6b8e14e4610c317e4642fc9b14a246648748c54ec47c448c52e46b8e12a419055a92126618b91424c44bc6d8ee1c645cbd0c51c6b98718c947c2e4cb0b91c63a462a7638445cd767c4ec26c45cb94648e8748cb1c6918748c32ac1845c97e0921626a9921361566191917e2325c8c92a418a4ac68a3a47c4746aa622f4658748c54eca78618e32e4b50cb23e528719ae38581)
(k 9 24 0x1232622ac2f4658e31928e93b1471da38cc3061923474a787d19218a5293b172548d71c22621568e86597e2949d8659722766b8c91c22622468e94f0bd4ec528b914329e48c9d9921564643e8508e330cb693113126c9d8b92a42ca439950965dcac9310d216638cc30c926c47c64a9e1d29d86294a1925cb9235c70ad20c4190bd11f38c628d50d7344748b91923845507198626c26d3126e192a7862a7617e21c918c947447ca50d135c48c6497238430c54cbb8e326e50c349230fa8e96d166186988648c31c64d898a9e18a9d8649722946b8e12d42243d8b32da1924d84da6217aac9370c54ec2462ac8717e4dc4ec7d1363a464a3a12338c748c5186324b911f294344d71c212b028e8c314a3546287d106554a78bf26e4645c8619921864c45094f23226c5293b17218664b1a1d22944d9311864645c88f992128d71c217e26c9d8c32322e448cc91ae3842fc619191921924d93b11f2e44ec9891d17e2e447cc972448c5588f992192ac9190c953c32455a76128d71c20c89211930c8e8bf1723246b8e16042468e88f992256a793b17235c709521c62948c8a118626cac94f0c54ec5c85299235c708620b31c6618619361da989370cb1c63451d0c92e4528d71c25aa7215623a438bd23e32c598a50e32e49886498622e30cac8e326c26c959231865645285f9172824dc918c94744c4b960421c5e89b2ee564528719864645c8c91544ac8fa9e232324748c54ec708618e335d6f)))
(br 156
(br 93
(k 8 16 0x3b8831562fcb989d992192354930d11723a4a104999235470a3e1d25e8528e117e658618e91a226c6a8a50e92e448c8f95b1aa648d71c22485f93711d48c5085f95630c1425c8d532430c6a8bd2946b8e11b430c9189b17e3242fc6494a1da5c8d71c25493671a6221c918438f612c2f93b166192528568a11d2618628e923e5c84d86aa6217e8e8568a11d2618748c92e42f47490ecf82f4872761a23b46a9361923a4b90ad14238c74986295811ae384b5)
(br 189
(br 102
(k 7 15 0x748c90c527a4a4a1147252dc86d8ee1865e8948bd1d23146d8d21da36d491294ec2ac688e147c16259996598831361a43b87b17a30c6d8958c31c236d4911f1362ac61a761d230c9309332c250c51b627a3149494229e6149197767436c770c32f436c76a9228e9d8558d11c28f841996c68e3)
(k 9 23 0xcb23238c748768e91c6619370d51422ac6d9362fc48c598c31d21da30d192e44dc8e9411b648ca511f1b2648a793b0d9314718ed2626b8e9474618b91364dca784999223a2855f2aa23a32461a322625f88b9ae2461d28e9370933242e4bf0b91924751911735c1625f9372463553109411a8e9371721b628474a321266489897e22e6bb1a14a30c5c89b26e53c344c90e9142af8618c95543546291f1da8c8918ab1723243246a94a232324c363426c5291d11f324379550e31929b865abe192a08498e9196468528c32ac251312fc38cd71244745c8ab1364dca788f9922b22ad5f0c3192aa88e8c94642e4bf13719211a2ac648e948c325550a1156af85c8c94644c4bf09445cd71b418861861a462949b88b9ae2fc2345f8a12e42fcc936430c354718b91d2295232aa18a3a46d8d54643444d9922625f89d91d1c64c4d71841905ca3247447474a462463a4529372343a46a9562fc6b88f99224630c6a8d114a3a447cc90c31925c8d72d44ec2852311953c4c5372b247426c619561bc3446a8e923430c9d95526e464988a79192846d11d08313650852956232618922fc6b88f9920d214a9d95923a14a30c870e91421dc7d1611425c8688e34c46b96a1288c8930e31d236c658619725a88d0e92843a4689562fc45c9b11f2946b88f99230b3e3842844a5231a223224d4922e2323a4bd11923a45ca38931a451d3b0b326e46470a3e2622cccb14d0d11da9184d0d21dc3a4bd1474ec34470a3e1da31444a922e66586588313630c8ca621aa3a4709663689891f27612634476a465242e4748d11ec26c6d9121126588f84d992384a50e11aa598c238d45))
(br 45
(k 9 21 0x8e92326e464464508bf2e4464c313b35c48c988bf14a1424645f9722326189d9ae0c8ac89797e1569d91929e1da5c87498626e6bb0217e648e151c9798b0e15ccb593b2561c2344748b11daa984da621aca19230c51ae3447492619a2fc7493b14a35cab0d71d247c6a8e12cc3b46c8d71d261853d5b19a1da4d876986384830d718671851c872565dca78d71c665bb60cb334619b61364642ac4d8e31968e852a9e1d29d848ccb2b64ec4d97223a4ec7198623e364c91c20a5364718b31362ac6598b2d64dcd70918e94742ac8c9861365f88c8fa3243546494a23e26c598c32e43b44651d14a1362845f972232618c93643b48e8918bf21cb694f12314226c5f9721569d855986276648da1c63249b9ae385bd0a10e9474558bf0d11724d8c90b91925288b9ae3843b46a8d11d21da5c88f9921926b8e10f42f4768d11d2126648c51aa17e324a5068a3a4c4aa94f10623a5f84da322766488ea6e1285f9191421c63e88c9362e44653b29e3242ac64986b788b9ae3846d12317e29448c9b8bf2e426cc319238453cd7364190c90ab1964ac6d95b1c64388e8be53c3446493615a2cc7198612332cb90d529445cd70a79424745f9370a7a766b84d91d1ae2fd191926c8e1605c3)
(k 8 16 0x3a4c32464c45588ca3a156aa898a6e2ee2e4a797e3244ecad8cb35c708989232761d22fcb918623a30c4d8d517e8c89d9ae38430c44992ed898855a3a5046193711d18626d1919222e2329d9ae3841911d11d2fc48cb914253c2ad3b08d294618618b91428c8a788ba6e6b8e1192c09862e4989372b21368e8749561312acbf19222e4ecd711d24628432c5f972294618588e91aa2fd1919222e14e9d9aeed89191d15614aa08c326e23a30c4da3232432c9d9ae0c85f88e956284a793b14a30c3a45fa3223a45cd7192c08e113d252314768e30c91a23a4930a19562cc718e147c19a688d51d2314718e128430c4652b1d22467197a2763164ed2310638ccb70c186e18e136c43))))
(br 162
(k 9 26 0x32c418ab4744d89198629426c768e91aa3443b4b91fc344d71c232cb92822fc9d8749564c45089b12f246618a509b1da3a46a8d10ed2e47f0d135c708622b6648768e31aa3a4688c91c23686a8ed1c63a45c8d11c23248519a162314658db0a138c36cd51d2344464b91231233545c91f1da3a46890a3842848f8509c6354748d111919636c4bce31aa3a4688da1aa3b4718e9172344851c210c1915b3246688b8c50b13b436cd51d234447cb91c223236c708d11723a47199a2b664862c085c8e31b63a4688c90c51c6a48648ab47c708719961da45c748c91a21c63a4bd0d11da8f8cb1c21e8718ed22e354648e91a232c7090a192344708e923215a6d8cb1c6668748919c6324558d11b632c7088b8d51d23443a4719172f436c9e9921563b51f1963843d10c3b46a8e9172344708c91fd690c3192344748e11b62466586a8c918a344748db1c2166658862764ac648d11d2384214a69b632d6f11938ca976c5b3620a148c6186197a1a2498498c31c226d650934eca488c8e91a23d85089b172384890e132c4a4648db15632c7094a1aa384b3123276718c2123464354b108738c38cb91da3a4688ad83ea46648354b11423245c8509c63b4748d1214264588c51921925c8619c63b4748d11b417e35c8f932284354b11c63b4748d111f22e5c83a52313664b021622f45c8d71963144f4e31da3a46882e52322e17e648719421c6b9862a3e3a4688529961e8618c917235c658c51c63b4688e9215691230c54646a8ab1a23a4224528d11d2648648b91965f8689ae3088e8ab1a23a45c8619421c635474a3223e2e44d97e3246b952384bb)
(br 174
(br 108
(k 8 21 0x872fc5593b17211a2e49da4630c4c4a7a3214223e529ae13630c30d41156474aa898a321362ac5c97e27645c359ae1288e89b26e2629185ca3217a6b88c8d717ea785f8d71b62c47d0d7156528919863682ad1d13126c5c8418b948c6184d846a3a8c88c91f13b29c5e8bf35c19192385411ae4ec658e129e4d4a68892aa50c978598a549451d1f0cb06535c9da2e31653c9d8a14f44a5190c524a2c48c8b91a28e895843b665dc4d94f276385310cb1a24949da4630ccd)
(br 93
(k 8 17 0xb91362fc508ab117294618c930c3488b972172988719231128ea464ac8f8ab1b62f8648d11f43a48b90e1925296a21445c3151d1d218a3a53b11923a5c8618fa4c43449b1172946487a17245c48cc31174ec34432ca51d22e461a3a324a967c4645c8619422ac5f9230d54c4354748fa1d24389494a17a26c688e90c322e5c87490e28252b9211d1aa989590c54ec7484c8a525645c768e92e42e4718a11d26186a8e91f4354688bf26d9f192248689ae18635c9d92323e354504d11d223e45cb9192c08e1)
(br 213
(br 192
(k 8 19 0x3b4e315636c748438d73446a86594a246474c31921262ac598d11d238c6d85c9961b6324719362b20fa6b8648d20b49b92b0c91d29d86a8c51928e88c9721aa345315a42e4a52d4db18647c558a11364649b843a461d23e94f11f22e5c87694a3246b9521ae314768d51a23a4648aa1863443549b1423a48c8a50c32e44dc8b9ae2464ac35cd10d12ac6d8e91246486188ba764c48f86d8d11924d94f0c91b638c5e8c34745288f9172e411924cc326218a3251d0d528447cb90c91a24646917a295690e91a26b96a172658a08bf23e2843449b15b4649b871a4653c47c8b9721a23a47d0cb294648d72a44311d1da30c6a826d31344748769721daa78718d135c314a51922d8e1)
(k 9 19 0x1ae186b68649361c65c95926215636c618e31f42e48911f2cc4c5230e31a23a4870ab1ae3a45c8a78d7284564bf0d526c648321963b4718d511d344748c91544a46494a29e30c3448c8db1968e93b2621aa3449b1ae3a438c4aced22e354688e90c31c636c748d7464190cb2946488610e1864acbd18a26c264d11ae4ec748718cb1d25649d972172528c916c7089895f2464dc9d9190fa11d38cb914f23a48c71986294648438c31422ac5f89893b26c30c2e51d1562fc9886a91726c490b923226c9d9231863686a8c51a23a44d8509721729896a22e528c910c4283a4c32761c63a51d17e4c41568e8bf136438718d11f445ca5192bd89e9ae1564c49b86194253c28474a322fc4ecd70c31362e435468a4653c26c5c8a14645f89d9ae1e8768e31d23446a8a50e3282618da23232c6d8e31a23a4850e31da32c628db1aa34474845c8c8d72f4628db1aa3447487a2185e8d51da3447488f9722766b8b60b347c628ed1aa34474856324191c2b488e95f14248c9b93b23219638cb90d51d238cc30d11d23e86594a23a4c4af9232321c62ccb9093136284559861a23a47d0cb2944309b2462acbb93b23a2fc3a5310e92462fc7190e1a23a47d0cb2957b1928e9230ca4dc8c88e8fa2942fcb91864ec3a4658e31a2468619421365dc5c8a529e4ec32c688db1d28e8b60e950430ca129e1d22e450a322fd7b0ab1362e42e52314a1566188e8c324a8c886324191ae384a9))
(br 189
(k 9 22 0xee224619231662461ec988e924c24c629292843b4bd0d11668f8cb0b30c91b63a49312918a508448b31343b4bd1192628f8cb124166314749260fc3489d9421da5e859931276a48648ab47c4accb13c56c768270be3148f8a18c34c4448cb95b14e47cb313148c5b0d11d236c6589193130c4c4b913719626c5c94f5dc2ac20c5f24653c61a3a18a9d8d719238419019162324768c529448ce32d2095aaa0fa9b9414744d91911f53c5f88e8e91369889194a3241d28e8c31721c63452329e08530c98a322fc648322824f4d71c2282464989290b347c3846d8c31daa48768a72f43246d8e924c6585c8c91d29d8e3334474475190e92ac2ccd717e2b2618cb4749d93126e1f4418468cb1625c8659421d2558bf13735d9f0c31aa35c688e90cb2e42e474a622a86a936252528c91c223e23e598c30db14e3b5490c32f43246d8e924c4a474a76166658e3334490c30c32465c8a10872ac5f9370db26c1426189da824dc4649b17e0c8748fa282528c91ae3843b4b28a10c513d285731291da36d491472468f8648e94ec2cccb33448ce32a5c9)
(k 9 21 0x718658db1c630d1d29e29e4d871a7618a5289d9ae3a438c6593b2e4648320cb53c3443458b17253c6587d474474a512330c45d3b05d29e6b8c90e313630c6a8d11ae4ec528e911f2e4648aa2488e8ed186354474919a22b64ecd70c5294748c91231925cb0238430c6a89b1a2294314718bf2e46b8e91921868c8e31b632c61a3a1c632c2fa624dc30c74a761d22e47d0d51a24d89294a3244dcd76644645589b14a30c6b93b1921c62ac68a4623a464618a526235c9d8c907b1c62ad230d522e3a464ae62489898f0d147c9d8c90e3156325230c9262a486a9171d2325731b41922f51d2321d28b91f1a22842cd3111f35cb5196b484645592347453cc311d5dc52465a62196528a48fa23e30c9b0cb22e9d8c91ae548e10cb1c6286768d51a23a430c718ed0c34ac6a8d11d2cc85f8a52464c4508c312328255891ab21c64dd3b0fa5f94113648c3553114a284284c30e914a30cab0e32829db321a232cd70cb1c6196768d51a23a56912447c5f91926e1f45086a9362944f4749721c64dd3b1ae548c91c20c86291f1c63b46a8e913b22e5c86291f1c63b46a8e909e8bf464b91246486188c8c315a9884991f17a32d1d0e31d2a78658e31d29d88f9171925c8599ae0f653c448648e91c69d8d71661925c86192b4c438c688cb17291ad2294b50989364dc54c8f8bd1968e861a9e19653cb911f29432c8ba763246b9523858115b29a63c315731295944c5490ab47c50cb30e12942cccb0cb1723452308318a3b4588931862246d8cb12b2cc32c6494a1a232c5ca46248e333443)))))
(br 180
(k 9 20 0xab10e1b64d838c871a24648d0a51aa508e10cb1364ad4f0cb1bc354708e94ec47cd70db3240f6ad92b1963845b87093636c83186448a915a1c2988958e1534588a713e1a255868a4624620ccb0e11565285b8b118a224768d52cc2ac748cb16635c7b123232324628e924c4a4978cb36c718508ad26238cc316c294ab16e354b313e28ea78e10c916614c359121ae3147492618a6d89589b1c236c8314729e658558cb1264ec74a46256384658d11d22cc378d71563d84d8ab1962c4598931492329e8ed2521266d85638c2cc769311c6618ed26c599432562c48b8b9186136648ab1a23a4708e30c536c62c48d4f1ae24ccb10c30c648d11d23842b4db095a46658e316dab0931d24c49486293d2525089497a28e4a53b0ed1b6a486492b1c28f8948c31a22e4648e91c227a31476a922524bc629b6d58499412523a48c931131284324629294ec3b4bd0c914220c538630db24c4a53b17a3b89e8db1daa48688e11668f8c2166658e3494a19372fa51c8b92b23e48c9493b0e923e384529254c44a54d153286aa8c594f1b645c9893b4f43546da3218a32c4d8e31568e8658e11ae9a8c33657b)
(k 9 22 0x28471cab08f21c4bc5597e1bc0bc5f85f15621d771864ec4dc929ae23a2fc5092b246a786a8db17e8c88f92b26a35c285291c632c5c8d11d21968c91a1366485594f19626c708db20c4ac6d8c92464ec708d11d218a4f4a10ed2f448c558e131e8f89199638c2e4648b11c23447486293d2843b4bd0931562cd1f12332c718c21192843b86d8e31d238450a921da38cbd0d147c35ccb0b12523153b074aca56c3488cae62468f88f8ee1421a4558c31c647c6da922d64986b99619635c62a7630b1a232344708c925230c32cdb1663a471b7a0d14c4948e11d24646d86d8a51663b49891f5243146b8e94ec658e31231963a493604192498e91c23444a49e8c528448c68a3e1c230cbd09332c718bb94d0ee61889256295490db56c9193131e1da5e891a3e1ae31474a76126658e36f44c48c8d11c23a430c74a9236c2cc6b8e94ec24ccb1c6188988a5166534618db1c61d24989599609b2245284d8631ec598c31b61d2498cb1c6d28558cb1d230c71a46308188589561dc3d85597a2cc618db1c61492ac8f825a461dc3b47b16630c718db1844a5650e332c324749261923a4708b14ed816accc88676c2b2ad8979475dcc289292911756c8f92b5b471d4d0ab1a28e8e114704626c708874c451d4f0cb1a23a5231191923a53b0a535c61830d311c2594ad86d91232c3a4b316529224c24c7b26218a35d3b0ab47c65874966de8658e129456c9891f276524b2861a9a16236ca51961d259b320930c4a69311862946d8cb12b2cd811311062ac498c329a36c658749665482c4cb1a224c648e948c71bb60bd534598599424c431458a761568f8cb13116656d7713123e27a9d898a922f44ad5b0db53465b62062534988c31b632c4acb36043246d8e12944a4658e948c2cc5589b18636c30c749261262cc558c34ec47c538c318a50895996548e36ac5b))))))))))))))))
(br 109
(br 142
(k 8 22 0x284a1a362fc5284e896841a461fca393f2dc60d232851b1711429789a97e609c63548c8a925634c5e8c522e14225c3d84298a0c5215231121330ab0fa9b98a48c116628d75a4c10bd0c53046b8fe04289317a2bc22581624a9055c5088a1a5893049d0a78aa94118a25e5e97eb4829e9f97eae8e31aeb68a792f09b95662a5a0438ad284419521fc718d718c4fc5fa8a14e35d7b06094248c1dcab17e2ba17e50c4dcb74cc2bca70a496e296524a12da296a189e97e5a5172b44fc7f0a117e5c84aca296e29c979172742844485f92d28a5244095a29c498af08121426e9991714e50c5f8af2f4a913515726a5a4913552112329e45cd33a426a719923648f8e1)
(br 150
(k 8 25 0xb59d21ae53c9186ba8aa889125e254af9d22b51b0678d73a4af02f5213a464a6226c618b914a26e0a50c31232e4ad46c98a8e35c2b53f0ad4cc0ad46d4f4bc484e938c628504c512a4a4d31b23348f8e10978cf2848d91f28a1eca687909ca3e48438d1b29a4a49a81cd212362ec8fa8a1364d47192b23e3c94a20c918c31372362e45046294d2721d4172628418912dca19620832e44789146d231412944e4ab4c45142b44dca58854a45151b1452845bd7731216e17a57ca14bc4bcc49355b430ca2ac24e4a50ca27e3785c90615e55a3215325e2dc919312da504530cb1bc48c48cb13142dc6289b24a3e87189b30ccd030c5c8450de504a78a75dc989374e4659ae384e5)
(br 102
(k 6 21 0x48d1f0ca0a25c9490ad1a4578bd23215a378631492ac2b56d12f2842dc2bc5095a4d84d89d14246c2ac5b9221228c9960c26b85a48111f2c4bc949232629ca2a4718e1)
(br 114
(k 9 25 0xac84ad1724a4846197208126a1d51f1aa0ee588e31391726282b51f0c420430cb10ea3547189a0b947c628b69882dc4d986264a08e352428a5282648304a4c3182264ad8ad8ada729a89aa7e3ca3e214ad0ad14ab1809ca6a3c92905f3049fa3e214ad53c26a568ca15a378cb18a1022645b4a5165056d45294b895a4fcae89928227eb692347c4fc651591bc2649e9590fa504529265c8bd4645788c847d39294b28c10a1a6a2be45d3d24a47c464c14bc67816e8c95729471852a86aa8b12948c93d27e26e8f8aca662864dc99a56286a99252362aea38568c111256c9fa2e2a6b988bad21352864946591b46462a96060a6a57a5e0af4dd5551411b46423247d2f2bc428b72944893f1aa3142949b27a5744e8bd504918a588ba364844e48da322664bc9f80854cd6350c249752368c8c10a54ac14a304ba94328a8c93f27257537137494604b9892a2e17a27d1b2ca27a46d2f09d26e9c895aae9182f51927248c50d1724a90ab2141272286117554b288513256d194bc46d372949284c9172ba4dcc114126e47d3f53cb909a95e46ca88928478b72c5231aa26e2bd4b0af16ea080b723d1726a5e46aa462b45454f0791aaa094a0a55b4ae89d0a550423cb10b728cb90ad10262845c8f8a32ae4d5232ba172a09250633549b4c4a105049b2964dc8d92f0c653ca10fe1aa2b4429224642421354ad1914148c2151728424c950a12624d94a1aa236464a529c62825e988c552ccb2ac57c5c88d8af23e14f2844996123e52a322320c348c8da7a0b957d4d3044c42686aa7ab688c86f1564c49084d13723e52aa206d27a6089d4d44fc26465a6a4f41429195126a53d3913927aa3837a520a548c55a321392324c91f4dc26e608bb2d21ec538ab2468d97a6b8e1)
(k 7 26 0x9d2321f4a515a48cc11224c46185f9728d9c64ac8f91717a354628d31b207f2741ae33d2514135c710aa2463493d0508af1252bc349ae4e8a954425c551fc2a47d2428d95f2862dc9a82ba22e9293315f2824bd1b2fcaf1ae988928a91cc14f14235d2529a5485fa6a50cb92f45144bc5ca6a17a9e933122568950499221223e9aa0b29229898a03ba466a849a2e51c9e9251422bcd312517a2ac489b2748e1)))))
(br 103
(br 112
(k 0 0 0x0)
(br 108
(k 5 17 0x7689a9553b425d212b44f8b1166698106919da254871722ac618cd1a228464919)
(br 118
(k 9 19 0x276418419464e45a98215a5d8989562722d4558c12641aa8c8bb1234a4a91c611f30420ca730c9b0d21e4ad1461564bca912691828cc14cc3049708d2cc48c0b62acad30cb5123156146609320ad30c2b5234642d4bb12308d2a43d88b186304e94843a42a24e45d89d09d4c4b90e948c97074a463152104d89985ea46568e31464b9820126ce972a097649c2ec9ca6223a23a9c97308f4c48718238cb50ad04c98a15a60a425582a41265d92a5c9610b915a0ba92a5486a9334e53b26c4e531024d3b2ecb524216a52a328d81864d8a3304a19ca0690ba1f43ca3615a3153906185a8d25689b1262946285a97a9782b4a0a5eb185694604f0f228cad12626c628bd20c7280c5504ad2c64752f24e5443142f44792911a569460c21393154106116a568628ad1c40b5564ad126aaa360731361a457d1f0ee28a8d9332b45196514a315212a44f45185e88d16a418a695511a5049a85285fd932c69093512116b1751b24e5553b0aaa364a53d11f28c2f428aa088fa9a2f49a92928c9d9210ee9995a6085192738c24c4784392e30c2824994e2824846909da36608a33a4d3)
(br 116
(br 105
(k 8 19 0x11a539523045c86a91e978929728ea4aad82d9461ecbd96b16e2ba53830a661523b84794146c1dcb11823554f04d43b8b2a82a78b12344181aca91aa30458a5e9585e4304550ee0a94d4a10894cc5553d2a22f22822a972146228548a11940a72a55b25a1fc978691d412f2a4a149448c968b72c46a91a9b82e85b1121414d416cd50ee26a6091a13b2a43084112e3a81529a8974dc478ac88f1741d5552842829b84dc7512b5bd1d28a4bc6a8d203a9554aca48ac8ee4b53714e4bc6a962568e5)
(k 9 22 0xe328e12d234508429c605525a174a92cc2655953c5942144e48d284284c11374d41c55900795153c3da76468ad2565640535449c9264d4ac97a549722760b14641629685ca824692353c9b8be14153c8c8234b92842bd591a430454853c770b929c719420a753d191f42844a8152378a78b64acaf2464690e15a2f5450b495229cba8ad95f27a27a4684695906f21c56cb28ae93311a438518fa5493d4dc2a49293331a4e53502348726a64c5dad217c3487d48c2a4af2851d05097206e17a13a2f45888d13d24a8eac65c89a8b903d9520f23e97a2c44b0b928a34a6e126438e325c17a2b54118204b91aa396216325d2f0a715111212d1824a85e9492a45c89591a3b92e17c25a5448523c59a6e0ca11a3793b13b3051911d0194971dc6089911623cbd10a0ba4a84e4850598de174a9045a56254c123415251c2a52f5a42a4d2a5a2ec5053911d4fd351370bd5642f54f464a130c0e23c84b9826484691b16551c0ee4dd411854a4a115a11a50c2a43783b9164393314e2562a4a081bc254b7504870a1a821fc5b86931257d2313d29ca106f13229c5489590e4ba3a04b8831162dca18a72ba4cd1d4dc730a71372864749709e9723985ea76a288d8b728e57850d1d02da3794250c3f837a921525ea3a4a40a946c7751c46d6b0bd286a2a6e1661512ca8d95b4dca192f4ecc3046d470974bc469232565e8871474a44ac6192f28e1429b8730b721c4bd292469d8d54b456cb089b84dd411ad4304ea7e304b73242ca9791b13b4acb68254aaa8e618d546521030cb353c1bd2b0a1a561ac5b95f4ec47861837942419450574b74ac4795f1622cd1d1291421868ca6e1823c8b6899324e501dc992a426438d3358417a264a90a956caf96710632471a820d6b881ec2653b50c2f8d50d6324718929663885484c9372b6498a309085ea829d84b0b6418498772ec1dc2d9252ccb707115212c8d8bb1431aa4a4b3284cd))
(k 9 24 0x32214505591e428a4d84e8c109d2f447cb54e42dc9c8a09332769ab0218226c4e44ed4526aa097508d13a2d4b2ad2549921551f45055957c1c41466294f0de29caf0af30426c2753504e8fa23c3a9754e4aa82982a8c116e3e86514e549922145a9422e22d4649512729885684bd3b34429c4d97a25d2d0a90d12624fa3205497a96941232304c30524b517a54555149214be9691422d24ba3a08d26a11a2a4214508ad51c23646a62544bd0bd15a4d53914916524a209393041425e8c12d43043045395a4b88f84bc9b27660906968c14f494906bc9922f29291a23642894a720b693646ac20a12b4750c195a2dc92820c968ca106428418aa60879274324b50ad57ca88d118a13624a8f83a8ad46ca897ab491d0c10a29828e8c513b2868f92f11f5c48da329382cc2c459860a5261a6e5042b41069da5223c98a5a45c1865691b099166528a2a8245d1909b8992b49b09ca3256c989212368e852822c4c8b7294578b54842662725b8a31768ea3215e5693b22e304a102c4ab04d8a3304908b1474264874aca181428b9364651b314474c9028250ab630c24a56d2d50c378998f29d809b564c34b4284a515e23c3ca6e58c4dc56ca33244ecb512f464d13943945b8991420993948da322a46492127266824c4f4a28c527260849c5ccad89315953ca084da2e9c821d395fcab8a793e629550fa8d8b5071135284a096522e1dcc938c5e92f15a69822cd1354918b9)))))
(br 118
(br 140
(br 105
(k 9 20 0x5189e8c8a565e8a91472d42aa588b51464f461a3e015a565286b0529524d84388112226620c9897a9c88714a418d71529089126421c6305297e35c1645289123c6f1311b41bc2d9665a89d89d8f2588224438a52d4710b514a6185286b9623d858861a562664a8a515251a5e1661621629da72272548a509308f21c910938988a524d3b2d42545e8b52ac264548598fa1262f4b54bc264224588a90a92d52f4ad1b09d8da59456ca90c287b2c449d4d11226225a4483da9a2698111e4a83264e42c5532dead89d95216293838a9a4496a1575549a96512a4b4973a47282644baae0b10951222c555102114242578908d223e46c551225284897a3d85544a8b11ec488ca12146c5892b4d45aa7608e94a2ba4742949947cab84897a11f294b105889d94a8f91b11f1357511b4d4728a91ec25425ca889d94a14a90941102244690a914625cbd0a52c4458de9781ed3b0970ac91214c7311f1ec4d8ee2765981ed1f0fc5284b89c9225e95626a474a094725617a2ae74ab22b2128ad8ce2941d2aca9a12a224a930cad)
(br 114
(k 6 17 0x25e4ac519612ae2ac659332365645c84984e491842a5eb192530c3686bab21ec579a253c8e86899a05b8b532ca388d956a595b17630c999232569884bd4b2b64cc6192b246448e1)
(br 112
(k 0 0 0x0)
(br 102
(k 9 25 0x7b5341eca912211e534891aa9d84a8b15ec0af1626a9411264849ca762441ac4e46a89b84b9aa4e4b10a919c3549ca5a26619d754ec4ec912dc52d252cc5185bab60a749429c548a353452a5626c4c816ea684989090a5544a8b516e2953b2664c8a30931624884c82f53f1665355328e9285b9865d89f89d1462dcb90bb1771c41c45349ca8225425492a525484d92207b5044b8b31222825a9720962bcb10308b911a4844892613a12a29424c7b162548650f64dc9e86d0e210c4383d05e3797224416a164a91720bc4891a25c1f43390a354b30671263182cc7108f2542729a93d2ea588850f2152448429223548303d91e0b31eca6824c7b2345a9722442cc8517a294bb0c6aee13f2e224d552ec438498b10c65dc43af247c994ec181184499664842547d0ee09525c4e85491a5c8274b9199282598e212a24c9116a1e41a451863054966499122820b62764996612a448d516a4189d9412a65dc8f0a08ba82a5991ad3b26623eb995b2cc0354d4b324a214478b524c5796212a2be998469352cc9b08f912136528972642644d9765ba3614a15e518bb08f8a528c61a7e688e3)
(br 141
(k 8 19 0xb50a92bc2bd5517615e2ca554c4a5e504b50852f438a623021515553148cac8a9244122194970ce2a45a97226a2ec4e446849a9a9d92317b09da5e11a24c554969764a8518de9c84d90a6149a89ca469883284e457c9526a988aaac6564918a92445d8ad2acd10ab0d112f2d44ed5915216e5d9c62e4568672565282e52d0aaaa29d898a722d4cb29e1361362822a22049b20ca91a22da5887d262294d512f09914a2a223c3c96a28c4bc2c5232149292210a2ca3d976354a98cb156938e9)
(k 9 26 0x16a14a1321264d94d2d429423cb52c4244b938c214a918627648cad038ca49622b4294bd4bc558c30ad48c9594612f48c296978ab2ae2462969798624e15a15aa69764ac47853a469d9622b22ea3c8959471764fcac8132b1aca4ed310bf14730c52cad2952f15e16309348c3da5e6b8b19590b2ac651c5da5e35d573444ac59523018648c692145596218448c912b5610c30c30f63c9310af2acb70d716e2cc5189189794a35cc329e49cb09521232cc558912d41261369da5e0b54bd5714671a421c613b1670468e6618d7294d127e22493853c53cc3097594d7112588569662ca122564978bb4ece348438cbd494152a88890992d4589aa0b98a354c9889195714728cab186179262a9a5658812a48c4c89117c27457aca2bc2ecc31221569192a11531057aca32847d3f4d448c4a8ab09528c9a8b7ae63d9253444484187d2620bb4ed2b1a20fa4fc27e4d45f3444498626aad861a960a31220fa619ae2765e4a38d21569396d26291962908979692462a64c97a2de5a812a619250f6689522461329d8bd2e42b44ecb12cc1472de2dcd10c348c448a92b62cc5aa42998d54e40f6294989a253c51d2f2c22564ec5da4a12f11e5449894d20c5f8b549c1ec9889d94a4c9391aa2e52d0559ae0b11725bcd74e44489d2964b4489961571264ec4c8264b532c0e832cb10f6224450a8b0a07b2444c49d35c6d09d20410eaa92a03696a4c4cb5742a26b8b512b4e43e8c32f4504a89aa14d15e5a88126228c5d8c317a968ae8912b49083d93b2a5270d54cce9))))))
(br 141
(br 105
(br 85
(k 8 18 0xae12a17f50c0d47d2b4474539669e82c51d06a6284f57f47c295710b50790350c113d3d1b25684a98a29a58aaa18a29aaca722aa0ae23a9e95a4881c4a523a4e447c6145298a2cc4a8b6afa568a793923e2e69594d1814753d12723e56ca6af22824f455ca795a4e5610d91521f41e4c50c50a928c4e4ad1b23055911d11f2b4b103f60c276a795b166534c39974f55504c98a24e05e49d430a31622551f26a56ad2a989c8488aaa7a60d532429885895e3da3a3049d937314b885793b29a3053914f27a448608a51412249b83e9329585e9360594ad311392aa264609312444e4254d92cc07d314bd1590fa3f89d92b12b55c5713760cad5ac2b4b091d14a244304870cb1ac47c264c51e41824ac528ad23a14a2598a47ca30a9065294ba8990a32b555048982588528aa95a25c2b4892542a25889092260d3157c5dc5449a95524c2f8910ad3641124c54f2bce9)
(br 151
(k 9 20 0x3a89b16219c418a513716628a4d4c11f421d412d21654e44aca284396a4d452912988484891450a92d49aa72488608549122d58505a9125a4bf89ca62bc8ad863c892bab992b2fe504b489c8b51395149aa62b6824c59c9b13971ccf97f1390dd3d29e4ed61087094a825453104496a9c8e210e10e0b51621f5314e43a93228c4f47b2543651d0a517a2b60f65496914a6acc18cb23a4ec9990e47c1456cc5a8a34ac28c3d9572e6a7852b3e5a421c12c19a56256a7aee2629d80fa4c92e1ed1d08714a2ee9c941262939262824f4958cb23e4c456d5f23a5a57f3142d460824cc528a254b114536456ca93a417a34e9d86c8bd23eb489d93d50460426d1f67cbb92706918a12e08a9997a3654f0a52ee5344bb0623e1d45fd3d56c7b059d1f1ec2723dae629c9395b09615925c598a753c630b097a17a2949716629c5704b8c11965345986c8cb2949ca7a052876b4ac217f4f4599672c2b9847ab63a46f0bc8de958998a713647d5f09b11e2728f847ab62cc2648e94a0670fa3d9832b612c634dcad)
(k 9 21 0x448970249620912c5672a25c45452b4c4254a51552a4474d91392625e82c4912621a42455512b56c4c4af0995a48e84494a628588a50954e46581223c98a1c65886299614a4aaaa122555710b2a62196598d91361f56715e167264a90910389061f4c116632cb11822d48315e106598608b21069885989e26233a7a2944f4468eaaa84689925427a0b320d21272174c50b323c4aa3a07124426241aaab882c4575394c48921c5681fc4f51f07f04b8fe15d3d13d4cc5151f5a429ebfafa24e2b22c29ea3e514a794d162a08b09774dc282aeae25682e8990999665684cb1627aa1862854a6eb0a3a2c29c8b49374c415a4b94d26224c598950ad262254a51b211a2cc5298212a152254410ee1944cc49a9e27298871043a7a1dca793923a6283491f2b4272989c658aaa3da760c54f44cd4f14f15a3655b14e13d49cb50af2a40f64755b2c4272588628fa0e25398513b27249c4c8a324c9a8d94c410e488a330424c21cb125ce9)))
(br 90
(k 6 26 0x24c2cc6544ed5d4853d24caa89da6e5644dc9da7226e4c8bd3a49a99a2464d8a524e27a8e8b1059a3a5c8c11ca2b49881e4c1354718e1)
(br 85
(k 9 23 0x9b4c495824ca18a58ea04d8b292857a4247c3ea629c8ad17612625a578928928632bc49493135484254bb4c40af58c5755312698a3e489a22829384c49b8968afa62578969364fc4b53b0af262a082c53909c95eae8969362a5233451d02a5414f42a4912b21792452d1329488e848d391823a9960488448969214743d2aa2b448c61574a59a21e49484dc9d8af344255291764aca90489a24acc129443858c952962b42b49189282c5252b224c8334226450d290cb12a554711a29895f0438b12cc518cb1232b468a3a48849c599229b84a49ca762cc2ce4e42feaf9272ce44a762da9b89d94153c1ed451392824f5234942b42b4b31a28e91f09d2562448e88714b16e5048e844aa6ac8ac932272474d10992542dc4749924d3126c2822769e92b24649cad0a186b0ad2cd3d2ce57d1d23e14147428aaa0935042868e8914f48f9672963d84890a26489146286544919692b42829da42928bda521414a4ac94b26e16b276a08ad4949092a2466884851d0ac912a09371595545d829c4d8ca47444a4a12268a62529b226210a4a49084f244e5095162748e1)
(br 145
(k 9 27 0x28aa797217a2765c9d22245380854a54113d3a4930e2204529662763a44ca422c4264d11c6668de2bc4d83353924a3946a8b11823446c9690b924cc697126caa8c51d2394538ad1822645e8d91aa9488b24238c658a31e498927027a4991d06295290849aca518851d26688e94f26410e53cb92f44e52512926c4a4a51394ec314e324e15a295370b94c46a8d11c24b82549b18247465c4d8318b39362ce378b129c26c548b309b4849313d13624c8704ed5559d2905984ca622f5251774a4568a313615110e8e9392524c49ba7a489b238c26c6c95e1c6314579962967487486c92660c1328e94e196588af1c6938e50d5096a424a859a4a252518c506529e5045796238c5dc9d9d2668e120c2ca50c92941152264348d13342f25a53117250441829cd115258c439274e453c62a5296820cb124a2e4af2763946a82769093607d4f52726a14e988b902e5672aa9e8b39120fa988d1474d90a907d4a46283d97227a4a45ca722b42e491132304988e52cc4b4b39292664d4a092f2be4fca593b0ad9713342a5332521fc53a9e4dc989273a42945c94f27649c578871221fccb0a297510a494589224745689d24249c549c63848d)
(br 151
(k 4 13 0x1226893b1764f4a7a5a474989271d236472883)
(br 150
(k 8 22 0x9e8c54a453c5b9721723288704f4c28bd54cb914a264718f227a90823c24d291322957730a53429a5ca729d8594ad9370964f4b19771462bc931412f427a9d906748529a2384938ad8810b309117a5ca5215328c9c85c966498949320a32dcafa422b62cce91aa4c426cc11c616e658d11c24b8093205391521294e4929855044ed210c52444c82aabb94115d15b20581141614505212cc2b62554f2a44f4973a4cd2623046581633155f1aa214aa9225189d0a595327a9c86929d311521225c85549ca628e831854a3a528a598327a484b38b92ec28ccd34447410e5ca76718908cd24a4c4e51b23848d)
(k 9 26 0x1a214f2e45b8d114456cbe93d3a43a4909251a23283a52913f2729daaa384938de1c24ec26c264e927694870893494384871291c25b9312423c82cce9099484b595f1211d2548ac8a90b34a49c879136264b71c21c21265993b27e364608e9262a99060c789ea763d8872e45b9250b72762544a4b92a45882ccad8af23e5c95524a9c84f51d0a94ec92a42057a3a58d5b0b30b311294a9e2529f859929484485253a44fc718bb24a688e124e4c48d01465ca52093152949223a42c2a9a4a1c4195210711462e4b714d032a42554b3176494a9962384cd26232c718d11aa4b89e9290a913d4a44c9351769d85b972242688790b11a292828d293a47092726205345496e57cac935484cd1aa3447495313b4a42dc1a2384b747c9d84d29e49d251292f4989571964ba965a409516e2aa9d91d0fa1c4a909d95f2a5211533140b702f25c53c7b2cc5d98326638c4f48f8f228c37a5216e25cbd26a0b34ed1d2e447c9e84e4a194d5e53b2a6584aa89e943494b11c21462bcd10772425945d5290934944a42354f2429d8bd3a4cd24e4c54107089314a58c938b71bcbb88ea765ac24c790bd1c24ec49a4a12524c32e4ec748af15a66cb59663052120c2764995529e5cc929667487710e2144c91f1362945d8af16218a2a4b71723447091a4c4af85488e9d22ec938a51362e4988c11c616e1bc4992132c688e125d37)))))))
(br 142
(br 105
(k 8 17 0x8f86c95626e8f88b15549d5b1ec5a84dc7b64456d870ab0750de52a822b61bd5f1270a52ad770aa95a0309225694a14f1ec4998a5182c455a3e59893893a6e0ab1ec9d89747d3902b64847b06f294318972b53b0a521c4e49323c2c44a897099364b08b502494a47c5243492b23e12b29c5844894a499322d456c5295212d2944b4a91ec1224853b2f6644a49814b41cd1f2a24c96614a2561691856125a126908972648f03489b97e4f49593257c4b8a502447b264932c4c501555b28e1fc8f8f608d1625988f8408b14ec488d91ec364694990ae5289d8d918a9489991f03153b1ed5b16a318c35a413b1a4a51b2af95a9782453b07527656825a598a53143153d264294599560908ca2c44794a4999607b2a44ecad0aa8f658829c4b4950a4a565692e53ca18ada5e4ec62aee10e2b653c7b5a4e9)
(br 108
(k 9 18 0xa48ac8992529282865ba4a05c4a52d2b685bb0a568bbace6148732214610e3c94a14a28d590b315a58a4a1465a42ae9d92730a57ca99514953d2ad410519129884f42b452a4a1645495b262a0aaa2626887d0932e427607d2c52513615a2424c4538511f4991aa15a1622d61ec994946a96628e659061321025052525e32c568d514a448d117204994658c9c85d0c44e49787b1463449909d172132568f213a658928cb10c2cc569aa12f2e4928d11665892e0a31392c6569551a22e46713a1554c4cb1211e44e44f4cb5d48d013a4f4912cc5281f94e27a4da4a24a6884c58532cab48c1bc9d85549b10612e658b121c21d4104b8264b3205252821644488d0652c45c8d124c2642b5692ac01b52f1f44e887265550cb234449391620fa42a621aa0fa43892a5632c5588913a112664990d56bc218fa1e4468ab0931561649d26c26c3e82a24c9364952f1969883e8cb2ea4acad04da4a32cd10d51cc354cd13911a2b4b909b0978fa22490853a724c4990b1354688b915a2ad6348cbf)
(k 9 31 0x2426145293550d5b1662ec5892b28a2148f82bd2148c48d3f2ac989692522e4aa82752132c74894855cd53a490a6e15e2a4938cb2fc15e24c2549f981131292b2a4655c9d8579575052125217e6596926e2e474a721314e4aba660ab1610990790a512a314a32ac9faf218aa4a861525f9a218a9892f27232c948e9172968b512d16248c628b9394136a4815e5255b13651a462ec4e4c515b051891a5a9c8a50d21dc4c87b15ea193b14356415b5e4ac939276a1a4216e4d8a1976689291aa028d233449f9331668f8af29292815e5191f2924ed3911e2cc2ccb72e424e21ca9014646a5a2dc6b05052d53c15228c5f8954b47324d5b059a5a1ec4b08115b0932cc7b1655841ed2152450410a5244104ca9e50c439020f2309372e24844856556c5b0931432cc30860459961204a08499063d83d828a821d85847b12c9095e12d28c4c8a91722dc0d2ada92c582ca4492648c9f835a92b5832e3b84dca7912499522465c89d0254930ee548f613a5f89f92318a2fc9e93320c1211bc32850c5b4b4b19263542cacd9432920c6a793d0208655849e8891549f91a24210c25ac086f16c488cbac63584e86710e2a4bf2cc1121ec258770b30891ecbf0f240824d5b14f12a4493f16ea0856c8d4842248314f4ccaf4ec2744b94927e2e42fca304892e5b9767499a27a718e1)))
(br 144
(br 143
(k 9 22 0x4bcd909dac628cb594329651ccb1c21ae2cc931c60b495b2ce56973062a5eae96508d165315712629d8d7098861264728589962bc2446596a2a450ca324c19b2944695a2c4b295d25658cafa7a0a185756929a5159326e9d98b2b655cad2620c9ad29d89e94318ab98b08b156cc1146a39a618a13d26e24e53541252698a0a8a52cb595a0a534cad94b2d61a6a19822ba534b18c12625853b27249458ccb0b11a66b8e12ac52c9593b2623347096e0b52a41129da9249450cad89514d0458c2b2660575254a291214122ca509508d27a5289ba4e5147b50c28a26d3b2a456c4ed6328e9795a182989a614516a698950f615f28e698b50ad4bca50cd4fc20d4d13b4c52b12b0b315e294a912b28d4b01ecb2962569ae14d09b2a4ad2c64ac6b93d2622dc9c9254cc728e31c26184953115951c0c130c54899244a1857ca393550c2c8494a34c4a695716e32d6312509d58c62a721829586095a558b185b94a6682aca49852b64b49f986186c1a820c2ade5583d96352c2acc34ec2b4528b1855926929ae384d1)
(br 146
(k 8 22 0x13f30c28d5f28e07550c5d92b0731862ad7d34a988a18a519428ca18c32354b0bb0672fc5284d922b48b38234c10a55353b50428e988c3159294d73442945f9310519ae2cca78a5986224b11523052f01765f957276af82bcbf29a29432a96136468c118668a661864ad2703c8c535c4894b32c2be11a2a46dd6924415261a562625d85d97e0f66b9a203048d24452cd72562fc1ecbb344978b326465a5a10e09c9411675353b0ad2cc9b0b194b14d24e958931645046b13b2cc4ad5f0792eca517e4c4ab3642ecaf8529312dc59826cd94bc4bd4b052aee1ec9f8b74aca18c10c132cb593328e30d3705da6e728e91c63842c4264588a70992bc534934fc4fd470a92dc2b214f2564fc53a9a30d4120c968a68de0deb484997e1265a457935234a39120b728e5192b29226c498a192b15e618bb1b2528a58b11b2598505491664ac1664294f27e5b89325ccd)
(br 104
(k 8 18 0x518b714e2a49109130c286988a913129467065a762c8bb13b3942b54127a24c4c8cb28e4c4a517626a15a3b986244182268b706298232c591769695610e57c558b2a5e5342ac234c109ea8e28e608a19561369c94d28d3148c50414750c914c4618988c52ea4d46193d4e4505492bc13632c62a5614a1321329c8b2988a5931141136a392b10e294978ea06c9464b49b1621361d4af116338272b2abe4b49a9765f8132969460a350cbf1391bccd1c225606f2945b4a596348c595314bcd7)
(br 116
(k 8 23 0x9b82bd3b09e8932cc8528a01a4b311a9e93f1329d96a296c596b09916e5d8a394128a16558c4c8234b315f1325aa760af24d454f55b0971462d424c51835654235852145d8d21ec1c4870972dc408a90b5264215455244b420d653164a8312598a92d44c82253b29616a3591a1ec604b58bb2541ed4550ccd15630c2bc27a1694f4b549c49d370d6448449b207b4eca913325e4dca48b522c24e448be25e4b8b494d2b611299ad61862fc4b94514629c548b5304559a609513228a568ad8a924e5a9a625a3645a92925c3d93f2465352b0a2a4e65811a519a6988e1)
(k 9 28 0x7512b3646188528a15f3344c93b32a5d428e6088328a69a861652cc294d909b2acb70d90c14ac9192715230c58a5e09fa466689d1862a4609750ea9c89d8c12c61264c8b3272272618a39562145b9232d4708e514707b28e6984acd3266244a2ac22cc4acc312748c0a72bc9599a145334a917e2ac6086092734d430244b30589664499a4dc998a1a5655c5349b1825b85345a96e4a8e31c23940a3514cd1860a3334a91322d47189198239470a729e820c9c8914bc4e4b317650c558364a70d926c23523069a8e1d4489332465989188926e34c3a8912ac6198225e34c950d315f26e9784ba562ec9c92d24647834ca39822ac4a9462d257c5d8b512f1b25a44ad5f304428a329a52c9193911e58851c4e4a392f52c9b2dc2cc2d4126958d3246244954bc5189194a6b8519ca38c70a620b51ca448af24e35c7084aada6585aca28afa5697814ea281a54d5840d2b0aba9792726a0f69ea7609e5589a8ab0c14ac30424ea4a86618ee15b0914ecc32bc29229a13956c30d3b52455a4655c6989c8518618f614614697a462464ba92272558991a69593724e588af35c264264a48f25142c53b16a34ca593d2866584ec27652a861649395613949d230a694a5b857cd307b10e252a595649c5f8978a6a4e918918ab12727646897abe52c1ecd326c4bc294c294d4ec3e89793615729497a4e276234855054905b94a14b29403088d50c50cc12949ca76a095626e1063da4e1562c4d313b2fd6d0a58f62dc43923584d902ad2b2c26b94f12326e4ac4187d4ec9994327a2fce51c656855c26e5188d26e146d28b52829583591e12e6b87b24d2f12b2b49381269d8ee28c4c4499564dc4c52f13b2562d8a392b4b457a866994d272286093294a693f4accb2961462726582c6589464fca5a5e9184b46ba5e50ca69394cc5d82722a52328ccd13b3944ece316e384c5)))))
(br 146
(k 9 27 0x2be47d5916758cbb912688579660b6a5213649861ca32f49695228a3445b4b34e4b1a46057ada689632924c8bb14f0a7a8e24d4113aa392951cb35bd4113a2dc504710af4cc4ca96126cd851d4162c35846835a8224d6b04ba822ccbb0b31591022ccbb0652bc2881ed7b28aa09630d60d6b5ae215224c913a42bcb1334558d72764c40bd5ec2bccd12d52c458274972ec629d24ec9589b036a5a2f46b9961226a8244cb2ac1ec1ed692ee52c5d92b27e5491f0489d2618e349c35495982384164579311412464c4978b3286609332562ec588c323e344668e139448c544ad1622445b8931a232c5d85285b96325e8f814b26c4386f25e1e4a32f40f22549793624ca70992cc2f4b109513652a4698812a3e841952554598418b34c41eca513a91a76276938358b7a462cc60848ca0a962ea246345553524ac9ea8a5fc48c6593b0d6254a7ac62eca5032c4c906b786b12a61449841ab2146254ac94a29647c9b874a4623e12a918d1554bf891a722822c6918b19a25145504a9624d4ab9532864a49b9595440a3126aa8b148c9c96323e4e9222ed3101e56b2c6a093d2ee4ed272ac0319462823553b1662ad2324e4d855a561265d8ad2fc194528b30791bca6820d1f2d650c958ce10e2d63c86f2ee57c26cb092354d4f0830de4e841833aea1e44e8d15b42752714d0931772dc91a823a450458a920d659ac612948cbf334d9)
(br 148
(br 143
(k 8 26 0x1ae4e42acc10c6145304c30b21c53d15f30a4ac535471962da939566aca392b2de64d5309b5ec28ca180895d4952be5154330c9c89ca56ad83d8a50ce50ca286bb0a0f69ea5e09558449c658a92722cc608ab55497a762a6156658c6568a685192f3053113124c26412265aa651c504a294727250d2f03d9391e44ad2f1664c44bc954ec28c5598227232c63314d317252c9182ac2acb725e988a5a4615aa28b594749c26c534ab34cd91ca1462dc5c8d9334718e1)
(k 9 24 0x28a4c4d909914d2dc6a8a494f27e4993f2753d2bd3b10e2da4b4990af08d5b5810bf1552344ca9e4084fcaf354ac94504498a4fc6a94512e2542ec9d1460f24fcb924455429e59857a76498a794629e4a89728aa09d214d12a4f49596e1666a9522564ec244d530ccd0c31b21aa7489d84c8e92ec4d84e971364548c3335270365274dca28bf1824fca092d1862aa5492b2ac4acd71c63842b4608e11864cc9587d27a2e4e505e9450aa4d44a9372249d8a503048f2252b1ae25e28a608d74c4304a90a513232c590a51c42564a9b21b2aa8e507282d8b68d714550c7b1414acbd16712c25c571661b2468a28c6099574a54bc4ac0baa4ea19392564a9455b46b9562562824dc9a83da5e5842952b2f45793b30c2ba1794ad2f29a276b4aea12a9398515d4d4a284aa721226b8e54f426e938578d905732c9994a0d92ac970995344ecb30a317e30cc1554ad01ad432ae22ca313d2b44ec34982152126518ad182958959960d72a62569da7213d54ccb0938ea3049b85e95a4c5432ac51c9593b4cc4ec2640792655d28a234a54ac5984ad7317a518529824b42f4cb0cb1820e25295a17a6b854c608b32ee9c8a515a4c4a193b1ec2444f52d2a24c4ab93302b4ac2585e8d622d474bcc534c14627a5244b8ba93214b2fca33a495828ca093b4e4a90a326c354c33346b8ab26232c35c276669d215a658749aa1aa244ab0d70ab354c349c2fcc10cb09b1553549c96b4ec1aa2cca393d5144a94a3a4172574a2935274c395117a1222e43e8853042aca54c40a69b93109b2fcc18a6a920a53046aa7a08d2b45c9d29387499a6c8e11c639523))
(br 150
(br 104
(k 5 15 0x3647292318616e5c4a317630d5927e38ca192314a043912294ca93f13251ac6668b19ae2ac988e1)
(k 9 35 0x728994dc16625c9c87b1532044495327e5342ccd517a2dc4ca760b61532cc5e82d95e9da722baac8518bf1522bc7b0a790254c28655424cc528a40ad22082b24f4912aa50d3b28e5347115328ea4b020b32a62353b17e25c31249a9a12a5181ec57c5b1064cd3b093534af0598a798124c3b8499129d89708d1ec9158417e3d840ac22ee4b97617e614b08c589d9260af2fc5489516e2d462ab60a3152ad87b1ad4f15b4f45d811eb7b0a54cb18bb0935dcac94528e4fc57c5a85d8de2fe518c0aa64fc204870932dd4f2cc4b85d87b52541334989d238c978d70b314a69869982021d3d2b228cd312a35ccb0628b994121c6b852956304cb1aaaf8b71d22eca38a94ac6c8e1029e3d83da5650539146669472624bc6b8e52663847197230c36454c32c609a6365310951b2334931475240a334d31296524709860c151c28cc31431869e8cd1aa364709120d510e608cb4ec0a554cd317635caa8e31b297810ea38558a4aa69c850d3927a9d8519966989e949286978d519a2ec7098a04bd3d3042956526a2544e4a393b13d14756d2f3143149d8912a6254ab860a72aa9a62562ad311ae2ec618e11b23e8548d50bda822bccd262122658d916912225c1852244cad2112a699612253c53caf1a69f8a89aa5a8a08d52a25ec98845a961eca71c2152618958890f62a49d8c314e608708cb17b1c232d4d2964acc093f1824c4bd07099a5d9d216f3346c8e31864ecb949c02d44a8bd922598bf1322f424c53d6f26651c9c9552a44ea7628ca4816d6113a28ca48bd1611615147b0971449c8a19495041ec9103b2d55b3a46192b136668cb26214329228c549d22e432d311411466683a5691125244c8bf19a294549aa1724d8ab1869386a982272728e31c236523055d470a3a865189891e2644994d0930f6979a61829c9231c63945b8d71c23651f))
(br 105
(br 143
(k 9 19 0x59aa64c46b8e617b54c9e8d72624d8b4ab63949c84c9732fa998cb11650c0e51842542e9222b62947903c94a4084a95225e5e85e9414e450438955534ad0a514927a5547932c1e4b89311224e4254489612620f29eaaa3945a43c97a4c80aa1d4c0865169294ad2664c4628914bcc117b294a387717b2ba5995a0ad554cb1524bc245391ca20c1523386094a244418951f4314af12e58a7607e2e69d84c49929aaf89c93114a1f44a88318a3942620913144194d58d3b1ae39415f4c53d0a55249ca564c85e8b198a224a34bc1ca4484aca991249cb50e228c314244b791258996498b28751ae27a524505430a909115e58a7614150d472720a316256a9a0cb54c54d2b27698aaa2621961626086b146aaabe0ad166a18a6a724a829a448972b64ac9d95a089534cb0cb4c42c4ac8baa9a4f5390a095a1129ca8e3c865891044aa62763d8972b4a3858a7224e518c612209132c51ab21ac9884882054d146569470d69e8608cb27695828c6296129aac86b26218232c9da7aaf8584ad254a52ac2945e86b9622a413629c518b12240eca52aa6089792a1120ab2942bab495528a5253b256a18449624e4504524555392c41ec44a5e244a2ab608f0a32ad432b65742ac9388f0e65289b13d052a86574b12c22047b09c916254251432b616225458d3d4ec50d5f5bd4d0811491364f4aaa8229ab08912565480caaa8ba11e3a8328822662864cd5b25e28295946139554458892c412728c9db4e5281d45d2d4c12b4c3)
(k 9 21 0x1414ad315bc578b32ce2de13d4ad3115e2cd77012e62abe1643293709d98a528629531c52b24c3d80e2244aea62164328c10750b244862a6e959561625689e92b14a50ca485dc7f0bd304518b114a14a35b560e512e5689113615abf8d72c616758c6ba7a4dc43b060a525c448b529218ab49260a508918a4885e906b19391ae3944e46296a98a5e3a44f44f42942254321c50c1d4892aca985388f30cc10c10bd1f4559462721623053d1b23889d9962724a8ad89a8751a110651c5191228e4aa7a0ea4f49da7235d2f09513d4eca994916a3655505eae656c9c9431435042d96d11629227a5e56960c5a53328e27ab98b4ab62924e5554ec56d6d16753c06caaa6e12f17e28d492665b49ea862b21355252f54c7b0b10ab9532763e8a0a86ba8d718b0c129d5507b26432c4e53d15950c570bd0591e451ca316a0fa9ea925582554304aad212a5b4478408eaa0935224534a193b4dc9580e23c8b1225490a31352f44ac691626083040ea60a920f69d8ee0b11823b886182268488c11a457aaa1364bca08608d2554a530cad0ab14105f8a995656a7625451ca3095875524871471412b5510ab2aa2dea3a7aa18a99261222242ac9926e55456837656ae69d941155077276b58ad9492aa4ed5311e4b82c53b1550558a94ed4926e50487305390970a32945589d9826584993328e276a493914169ca789da86292a989d98212665a5e6285a87b29e364568b489a85a4b12825cd3d4ecc589d94d14d62c9ca862d2a79124ac1dc22c5191a0772444aca32c45a84695209622ca73045ac3652b15a08b234c10f64b8a68b532ce90d715515324c554c3286b58498359d2b4874b561d2c58609362aa2aa74a5615324c9c94310e6582aa4ca723042c4cb2ac29a32c9326a30c55a6e2d250cdd8a735656d2f14d1462564dcbe8af3a414e748749622bc4894714a2f58b047ad63d89b25e2ac2f4978ab32d414c527))
(k 9 28 0x4bc28225c5b8932864bd4f0d956421c9c94d1825f8e31a22d4b92762bc9f825c5ca6e31457848962a895d11a354514ab2822fc15625e51cad1512fd551122e4749b252417635555172314a4a7217260809721ca889ba9a9590e5144e9372562924b8564870d29f8ca25604690e9594728a9f94d1cc21c2652353c2c4a795e0aa1e4579122ba489d24bc5596a65a4e1233643652b1564ec5a93f4f46191f1c204ed4529a32caaa46749370518519371ecb915626c7494f2769c85a9554ac3a5411c247cd712b334998294578d72a24fc5f9962c45c8c327a4ac559230d72569c8e1266728a182ac1cc912864bc588b917672939186a59570514cb394428bb18225c9ca7e5747192b2a20729466146594b1326b8d51a23a460a461d25445585c8c532cae8ac96a2ec246588a516a4acc30b1354608e11c693848ca50aa8bf0e2344751ad33234455055594664aa8d12940d43ab7a4e82ac708991e44696515d554b48672724a84ac48c528da14aa09372e4208990de0da588b308720c5b852875122342a08528da2b26884a8e91224c8b12ad630aa8972547083c8a598d1b4b49b731612e4c94a20c5fb0e1472942e4751a2609b24cd310728bd29a1ca588b92864e49991f48c6a8518b71aa668c11c236535)))))))))
(br 112
(k 0 0 0x0)
(br 116
(br 142
(br 113
(k 7 13 0x1651494b51b08d2fcaa8c545c2c4314458bd2bc5d84e81e5452f53b0850852f52d12e2851903f84398a5eca18b745d3906084fa9648c9787d1cc929231865e9174649691b1622e4e512d0b2a2e394a2a6e46c9a92729648d21)
(br 106
(k 8 19 0x2fce50e51425392d2de35c24407d29c524ab12b2bca10bf1212844497a72a6a19aa192716115705d2bd212765b418ca148c559220a11f53512730c2fcaf48449c5e97b2a62bc9d29c49d3f026461a920c65ea42274bb0538910fe9a8732f65b4579ca29e66a7a1ca588a923234c0e612c5794b27e2ec5589310a2f49dab662807d50c48a424981865089389d504aaa4224257949276b585ad274fcac893a8a2d61615ac9fa4e09ba7eb5ab22acada5a12ebd8968915b4264cd23231529)
(br 114
(k 8 20 0xa585b8ab046a4a24a62966668a5a326699a598c313a5b48c95f13e2ec51a6e1965e8669421665c8a709f2fc588c12560f6224304449564c45788ca5a28218a1825ea3217c52d6508b63c35829d314b54f13d1193049884f8af112244468609422744645e8af29e4c4c515f2c55b13127e6052519a2e45042442acc14641cc60a6217a928b919abf97e0c515e2c45c84f8be27a5085fa4a2dd5b20c2049894d0830bd2fcaf1220e6509690b72c45c8232d297e6085b92d0c0a5a628b95052b45c31523)
(br 105
(k 8 17 0x7703498214949c938ee52434982574b12f2055c772c53313e2849712b0974cc8b84cc9729cae858a9a3f84584f4a49624b84b4b130457ade2663d95a2429180492b5331424ec92a5e1629bab616249965053d6530423d2b0c11ec5784ac932928b897a7a09aa7a609393022a4bc95d4dc11a9e84f2ba126b29235a44b44ac5f92629c4791b0bf12d3049589b94e23d2f010e41a562ac498473043588f16c11e9b92d17e918a795e17d5b0468b13044f89949cc5)
(br 102
(k 9 19 0x65850c8d166ad85eade15c156a18af99612e2fc9185599617e32c992a53313719628613a658ae94f4dca917e2363185fa2e2665048b832c32cb359c8ba865253d24c63c17a3d825c9d32c9da6627a918b349c32c22e204b30810ee6593a1b4b708d16e12615645c37921126468594b31965b93a13a9384983baca2843693b17e12e659523585482f49d0d62b4318a916ea1817a4989915a998b74dc5f8b32242ce5994f05e52d1ac2965984a859a2e53c61266264930b30aea62a793a0bd926599371129296e2fd2909da524944f8bd0c657c5f8cb13717232ca4a7a59412e6580de9b87923c5304792e3584bb1606f224772865b84c93f12e4788915a2e450b1204fc6f53c2596e185970762760f24b54f11c1cc258a6366132c58be16e35836af62a6af8b356cbb1430a791e1bc5248306f32c56d3314113d32d2510c32c2ba96856ab625a5949f9674dc5ad4f08d1322a4429231021269d97e27e658b2a2e28824d4923c9ea6209ba824183b932152478409712fc2bd250a30812fd1722416123c6f06f05b12d27cbb53ca184b49f20c4684b420c9693e25a568771464c9172fc5784fc9f32c133204af09996517e9895322e9682653132c32c08d524bf0772bc4f4cb2042fc92a8206f4b49ea6e9f95615e176969122f856c5c429249ab62252506f3024ed29204204690931d40935243792d2044890e0815240955255b2ac1bd3d50459461093196214518910de4683584b55b27a14f18cc0a3614b204af24c175650811bc2725944a88924c3086f235170cb02055b0d64a8ad1464942049d1bc4ec968ada821dcb289157450cb1925034adea78c204a956a49311228b84f45951758c4e92d24cb72ccc5)
(k 6 18 0x60815a464c10a7504b5b02ac96b1814fd450a09822e52b4f4465750b593b3055d08b12529e4dd1b2de4ed3915d4b4d749cb285c94b282908bb18a0a9123514ae8ae97a6585ea7e4e42a52d1822b49791b4ccad917))))))
(br 102
(br 146
(br 100
(k 4 6 0xa48938e2a392908f033224b72ec5b48d)
(br 94
(k 7 18 0x1430ab1ecbf26e1121269b81bc91a9e25429832a86388f6184408a794212c5589794d11b26eb88ee4e8b297107b50c5497e9981eca193a0ab2343087b2fc20c890ad8f646c5583da4e1dc27450d332fc931272824ccaca6e11e5ba7a13d24c4f8a909707b24629e9891a5cc9e8630972dc9d0a793a939961431c45b84494124629e51d2704b25c5089e88e16e6591e13e319762961ec23c791762acd9)
(br 76
(k 8 15 0x24e504448a908914211a988508af5c4b718a364579271122a54111b1b22ec6d05b9761126c84492620c2a47b4dc8f12702d8d915ea091e5645f05b2e6a185084b53d12325a1024b549314508af504998ae94910224420c5f4a43148d1525f815662820cc527a2a5412fc2625594b4dc4b85bab22a62829bad20c54c49fa863b837840839a9e0af4f54324e2f8398a20b748c531471dc1cc4f84f8ae13aa08a391a9885d9311b44c49f89eb262a47b12927a4b8468a92fccb)
(k 9 22 0xba18529e9984b96e4f46c8c55dc19649c274b714f24e2dcbb204288a905f8cb06d16e2fc2296616e4e853d5b2a48131417265ca7927204d950418a498628bab282e809325a5fa821235053d112282b898a14d32c1cd372dc8105d5949f0d913e29e6293d16e1022a432c4c5970794f427a40a4662a820e215e628512fcab01e4bf27a2242b89f2a6014cb311249b02a09022d409f23c558970332cc08ccb204b28572dd2902d20f2a095608a65a7a4e853cab0a68cb2ac9d18432c2da32cab275290ab16513d32c5b931065ada948970de4e92712a3589b8478b905f20c9d0cb1ac9f09d25a6041dca105593a2fc4b9969980bc2721f4812fc5995d29a5085f922b685f95d292d283c8770912fd890c085f95eb6949196bd83e88bada1dc4889c97e4bd7308f14232c3b85fa6220a5219453c2bab2a9a1b4508b2a4629a32d314cc09898156cb28e55b49097e4bc4a8a68ca0ca2fd4118453429a17e9189756c558cb16d1422bcb34a44dca1a5e9e89ea4e0af2cc1ec504478792cc19690a9a9e897a4e4c41963da6608115e5983b8f63952906f25c9d24c2e22865588f24e4bd3d26256c32d3713719628896846c9313f2d4518da0ee102478be2b646d2353c25ea084984095614453ccb0bc4bc558ee59813e16e5990220c48a521dc0925c85b92265ae626228c1c446c452cc1e571026240941082578be10c2ca4b4a4a62389230452cc27a2f843246594598c25583093e5f98a053d1b24d2913a06f0fa4998a2825a8a9058c9994b4a4909265ac20c59a3659424c3d82da5254d4d2bc4a4b72248d))))
(br 148
(k 9 20 0x15b1562744c9994f4484524935945254d0348ea26442aaa15e4f48904186b11e224932821121a4428c25a8919311121263092a2ba6a8559b238c1ec4c42145a9712aaa591a598a794b5342cc2bc6351453d2d24c4cd3b13b36411713d52cb3172296a29262764485aa5a3a8a794d5ac16a45cb329e534b58891aa3583d94f26e29ea584dd4122e5984988311ab585994f28a5c93a38c5d43a8990934b4166535751414b44c8aa38c12a96896aea6489693e0f24c4a08e3276a282d4b318c5d4969aa5d845cba926264969969382545a8e5534aa94514f4f424c771062da4fc1dc484931ac1dcbb22424c23c418ab282968b528a4b8a785d8b64ec518ab106918a784e88d1129b84fa8a4f472a6222e25a4f44f49325c2caa78b51443b99603c8d22995311a2e652555155149106a68a99415d4c384693d5e42555d16553c610b2ab632d2d28a1122746f17b394b32dc15e988369311e46581a4cb17e5a83ea8238c1e422e3c815541112498a49372ac2a6a493e4085b92227e14953cb1b02684a5857891112988a4a8211238d330911bc8d0bb2d42ba9894f15d244c89451b22d4a08a2292234cb534604605311315246c827e4a9491331e5315149c8a49455756502fc9908145c9788d4c4ae9412ca4ec9b8d92c24e55509b8bb2043594708b9022646053f2242442445f1062ad231ab12266c8d83a8452d42dc6f2cc695411965552d00de3c92d504b08991043e84c96a0ea246a086209197e2f8419962240535246911a24e8b8452cc2346d02d441926598995749102bd172cc3a8990b953c718cb4c40bb264558be2e453c36a6e20c26444af218f0de46995282ae82bcab0da8b84699638c2368b88301bd4f45cab2cc814f4c5)
(k 9 27 0xbaa629987184e8e34cc6c92345c3e89196a2469f85242fc7b4c43282b8693144fcbb1c61f44cca196aa28a4a760a292a988e35745342cea28315454cc6c8e313f2dc919172b698838c6ca62aea823545042ac0f65595b18445c2928a16e2985b8ab31432c5588a18a3787d4c49d9233941e438c8d131314ca98515e5948d0f2565170b71944fc196234ada9e5745ba621e46f2d228445d410fa2d44fc38ca287198a9895b176998266b19591630c2b18b515662862b16312bb8c4abe22e98aea1066c849b0227e0f299a8a65855ada56cbd88b94f10ea1a460bb48c10cc54ed3d2364bc4cc2923c937194298af13a38c262b398d16a5bca18baa9238cbca8a3646a93d49caa84a93f04a91a5044f87b28e574918932642ec2ec91a8618a9e96a38c6c84c9ca12a0f603598aa7aca1569e9474fc7188913a36412a5b8a115a729271bca994903154f17e274bd9230c513a9e8d91c66589b871a9e2856b236554ad94945c3ea5a2b635423c659232dc11e5b88e1aa2f43b9651962cc6324e46c17a5546a9325343587504dc5995f5946593a2caaaa8217e2cc6a8872ee46cb696a137196b295545c48c5da4e9e84c82aaa091a4e827420d434f4bd192448a08992ca2aa49c49d4d05992317e32ca193a13a938af236a0a7a1765045495d51416e9695b2d49306593730ea0865a2e2aa4c8b19aa6c8e34843246a9410bd45c7193318a4b539)))
(br 106
(k 9 27 0x7b26e22c23c4bab61169992f08b4b4244ab09709717c6288f17e2665394f0b113c4d4610d95745a8d20991ec6c8952bc1454bc47aee25a3645f2ba2bd2b25215712f1ca575495449a89a98a2de968919b24a4578bb2963993b1861291764ac9d959094aea488a8aba1c4b096a315354dcbe8ab9495a44d55f135554a285ac959a69886c85a8faa094b05cd3512a9493d2aa514a0894a620b54a54948c4a429c8b27a2529a97d2d24c43652b2965783593b2ba364bd9422522ec4a4b530c16a5740cc314589165789d8b61cc4ecc312e0a130c14261aba25c398d62763d8488a10b12bc9da7e1422c491a9215130c4d44996a5842d52316218605d2445396a2745885b0f2348732825da524ac6ca5a25a64a4e0a124c598a928a27424494a4e29624d310931569e85bd452524f4998a90934c46984aa4e52c4a4a893d26252c4ad270a14cc548d3274af186262262286b58af26a29a524aa85095e938c34cc4cca883b15e51461ab62a230cab01acab94949c968918bf4c491093a965789695656c48d454f42ac31e9389bac65fc5f94515eb5a520bf296ad92324e22c558f6538508aa94d34cd904b829cb528aa488513a4b4499222ac5f812d1a43ba4612f1c4931924d4914c42144f8ab042a4e5a8c930c085156389862d45e94d13a1c81325692e318a92ed2113526618a5452d2423649493d0ad25a4f490933152988bb2964ec4cd270b118a2e213324cb7aaa1fc62a4e4b449c98a4222e2da93a7a13d13d49d4b276538a993b4a46c95e16315b08158d3d0bb4cc57a4222449d511594a46985497d1662ecd930d1903d9621ac4989516b2ce9485ad2954c2524eaba4acd7)
(br 114
(k 9 22 0x25ab6831a6a11a9489a8b7912378551291c41352242d5231664785eafe8c9430a6a5250c4d52d2da12d12d4d55b3260be6086f4654f05ea429f88b84949b85ba5a589192961844e9224f41564292116e5248d8772965685898a0232c69224f4852728b9825753102a638a5248423c9684797a1dcbf86929e8c8a7a864fcc92baa28aa8a8a9a649732429489aa724f425264a8a57c2ac52cb494f22c9587b28e968bf04c9354ac4b42d4a7a6a28e94a961829c93d1350694ac308ad92b29e1ed47272a285995b2d21ed432ba29d191194c4a0925098a961ec1962ad19514959392429984f5692724d4609410a58914a54d139256988948a896d18a4d4890ab4c52d15b2563d8418c91561565f89f2245194114e11241ab622c3d84692926a29c554969924e53108d262b4a3213122cb588f17e2622fd5b484314cb45c22ea797f08e50c958a784ca321ec8f0ee2cc418ab2425152f2bc07b20caf10a2ac5887196a052c5f0dea785348b2bd292da15e11229c5454f4b42bc608fa1bd1914d23215e468b7a5a90896a7e6480812bd432c653d1711a08d15e4b51929c3b8b326e56853852c5194f1168c8a79565651716a1dcbd30c2523889886492350cc595b0a18e2a58555314ad1714357c284b70bf0c6908c52365c82f88312d1bcaa94b26e15e98860a521fc4f93f2be5045f9250af4cc9592f24646d3b)
(br 98
(k 9 24 0x9484fa4a11711e53c27c94a6e4bc9124a988ab3649f92d10e2bc46410613a166469229286514948c6c85b89d14d0b154c534a3a7e11e49949514514990578da468a8afa5a99608929a5a8c12629a83f9194f41221324e93a4888d2244dc6d2d411a489661225146513f13e0fe4890607f50c5f0b50910da438e60fe9882d4a789296229c43a8e5784fcb7922545231b230a1220ac4697508321ca2a9a11a20c534a79254ad690b74c51932c3ea5a11a3788c93d2be5545e93524a4dc7949c2e51b048c438a1ac6a3a8236448c21ca94cc049a3649c8d2b6615411472ba4c808a4ca82234894f4236a0865a2e27aae95559411248c9928e28eab94f25e1323aa8a246928a08ad5c412b48c14e9193e13e4484f90e0d927ca186329e0821a4a713d1dcc10c12a21dc659563a85a84995e29c1e43d95624e28691896ab6a082765f87327c5c86b0ee2acc115124629cb48ab2ba1b43d82b45f93e608c213e56c27cc110e4891a01ccad48d5127a2a22b48925a1f432c46d5b07748d4105111e10e49c9b8f6489320d256cb28b1a5e51c9e82bc8d16c4ec8705591a3989ba4e2a40fa5744bc7324e11a6c88ba8e9b8558568f62fc65ac624e9e85490e1b24493298a6a0554a70c221c518a912223c569514d44bd5b13525e558ea0e61b221c8dab62823e8691224c811e56a6a13b0ee514ad2644ad2d03e95126497935495235642568c82729e84f53b4dca09824c51b1194b4524af96b2a64ac4f4212ba13406d3053d554b8a4e1266044652d4bc1262bd1b56c5942a54912b4b49396748c51c968aeaca4c425a98a660770468ee5fa8e4b5231232e2b481525f8a725611a98b0297898a4e92891898a8e1744f493196545172c4d3018208f1f4b15144088d17aa3823c8304385fc9310ea29061bc4e8b717a24a2f47911a578a28c14f4514162579062f45f49c49d3113b24a9ba3248c8b93f1724e4e3)
(br 94
(k 9 24 0x1724b93105752551c4984fd6b544a28928a3aa2b496227622ca38c32a64acc10a09591675ecc10d64e4a397112e142a992515d26a4c55129c0f6b393128a5ac4f53b14b276a893548c25e25e60923464558af15a182a7891a4a52423c5f93aa3853a46083274459821861786083049d1549f93910c3055b15b03d88b274a715c2fc234459590da25ca7184464608468564fc27c9fa4e3589191911c574228aea3225c6308307b29c458c32924ac7f4f425c12e5f95b51c56c8105587f28e5a9391192743184955123249c8348c144c12c42469ea6a8d85a4919311824dc53a7a54c14b4c52551c1422566089b9629e82fc2853d14e4b8ab2b6a3829ca3aa291a364d52d06b13f121030a42594b79231f52529e0fa49cb51412429c92f0d224a8c976177242a392546c46c9392325e9685053f11a1a4a88931722bcab8464a72f64fca889fa4a8d92d56c49c5d93a64835a2e4cc1f409694e4f4458b116a26450a4e27cc325e10a2d430c4789914e258968b60b510aa2849ad2574c097149449c9e89289e94549c05292a5e9d892825a96d5897b3627649d8b4842f61bc5aa4e24c4f559096ab2a58aca664584952f56caf13b4dd19049cac98666c9991656cb5a2e48c27a325212e41263242d418d37137495592828c967093ab2ab9232aa0484c323c5549d8448855144695e30218696a4e15e2a8478d28c89297e5254718516a9794f27e2e41fc48cb945d1b1ae718544b92422ec7189da7a2d49686ba626585184948da6e097104a68ada2e3424dd25464a71190d695829d212e44948314f09b88ca2e6194e1512ad252864ac41a6214d27a25d1926a20d2700934dd252ae29c8324e4f94f25e9180aa2753b3049588caee26aad829c4a9828d82a292abe2a213e8c84989f2349393553d2335cd9)
(br 108
(k 7 16 0xb3214c304293e09513c2549f53c4796212b02394e4293e1d4464c33042c43885f13e34cb913513548c48d2712a1252cd5d12e4c84c829e9393292892a460fe4084943f932af91908321c0b6174378e24f8d32740711425993a1b42045084e9623f84e8b927c1664e8b91d42c4a68a71f450469891a4e1663f9292549307d534919622744b85f0de27c60848c1bc9f304a10b111e5188c98606b1b49495b29e1ec8d80bd9348ca72345692f)
(br 90
(br 105
(k 8 15 0x498ab024ca94b53309924e29c46851ca79372ce4f4930e6a6a4a119029c8951d172b64ac6b89527229d4722e9189da4e968adaa213351c9589793b4bd4d13e54897b0a13e0fa278d748c17e918ada5e5fc1ab48d4712ca98e612351d391471969389b92f24eb4a4a17e0b7ad24946d22449c24e978da2242293922ea6a7a12314745c93a5a28eaa8aaa8a28eb295b2761492324e52d4f4c12c446c4ec5bc3052723249a7a112559230224a91275a48d92617c24d231820f41264694d1869c851cc12462247f4cd35)
(br 107
(k 8 16 0x2754f13b46425d6d09f4d49f848c4caa214e5593f091aa2156538c123427c9da6a9e812e17ca727e2bcab132a382fc3909712c1f448a7a17e304b494f24a0f64f45593725e4fc1ed4f48c14720c9e92315656d491a555ca7ad6a885792308528eb8a32324b109d03a9290d61fcb361460896a7e5349193f12e5ccb092b0a24dc8d8c15ac9489289ead22be25c60a562369fa8e14e2d653d8512a919620af29c9f92b10a2c4c90a715d2365a49a81da464b44e8972564fc1ec538fe9e8b127d27)
(k 9 26 0x1354a40949212254b2bc5d85451b04ea36579234940e46b4538aab7a8e55ca7896a7e1764a45c94728a9799224a9985352513a3243492f27229a11265a5218529e9294d25250c95a8e29c27ea883faba564648c294f5344b96229a29aa88af252324614649792c460a8a25214928a948952ec30535058a524993f2560532644d55112612b4fc2242553f2445745f07f1b4b10a696239814ca29754fc10ea1a9e9484a8a39624d457d2b0b1544af32c08b1764bca2a524d4c929d2d135196918494bb0a732455529256908bb9352d24fca3a360b132c17732d5d2d230432c2bac2aa2305534b4176968659622ba94858a8a1b529a65a565c490a8e8c811ac695d1629294524608f15e9294f2465054d4cd27053452c4aa8e48cb112d15e948b949c0af2dc2b5350c149c2551925e26a52d4f2569499214e25a544b119292893a6646d17039a4e2149f9652762dc09f10a9da5a4dc2765341bc3f96f09311e5884988f2f64ec4dc7b08f2ed590832dd2d2442d8bc8a71a4604d8942266106a386f09d94b24420cb12e6498a696e2b25e42cc2c56d24c9282e88d0590fa5892228408d51cbcb125ba5a57a4e15b24c0934bd3b1812da15e4888549cb2a4a5541792bd250af4ecb2923514b389daae24a9ba428c80b48af51d2d0488790fa1229294551d5d4645496729228eaba3650c0b157425c3d9061bd7f35e23c13423caf5cc11e58a4a96a3208f4b4ab8a1534b396107f1325bcab8a14dca19212929393f29e618b900b7272c5a5a2842cd49286324919229396b2b615926e1224b52546c34892a9a618939724cc4b48d96b24e90a2e29229c8c9571514ec46425c6488d24e24c7d25e2e51b27e0fa9c93325a12d2ba9b9422ba0b6aba4b51b186bf95311a2dc9795e9a9c61252e53d)))
(k 9 26 0x24c9192909da3248c684a796b2ba9488512a608c302048c982574a290a244368428ea28567085182564c30fa2753d12a5384e945264174ae89d94e4fca992951c246574b892629d5149c96860814e13a8c90a4a4408871a66084e91a13a514994f410a488d351c55a360fa2368c96d29a4b49f88532417e5992318210a0da10a968a493229d4708c89d2da9283f94e918c954430c0e8968fe3a82144954702152520c318ab48c3d8c95447d12d059a9ea384c84106d275231234e45c87d04c83ba4a29d51244275191392046091a0da4a81ec9308d81c83b94f256258b5a7a24d25246968c31b44081b52d2324e440ade126308cc9252ba2a64c455d6727ea889f8c90b9a7ea38a3ad22a29889ea469c84990242853c9e92b1b4a39712ba48c3ea8a13f48d2915d15d24c5442bc931852a29693b494302544a3a4a4656f15d02c93f4b498a4aa084c4919263089f9234a40f61511b525246a6848c830f69f9291f49d0a72324aca79411372462053d11a274c104688513a9587d2c22449c892896932328a72521291f4a089693225c618ee2466092a93824c93a7a12e8d8750fa27aad897a4629e11a4952b2ba5bc8c851a4e11a8d8498632b62548da5e29a57a8e6996238c4cc9192b13714e9389384288c92349c57a8a14948c9f91a0b129cc1029a5887748d4927a698538c311b12729c914a434ca493727a5449482154946d2d0d304289154469a921a6958204b14a429d272323f9ae29a49c890bf1474ac9e94145c26521119023cb7a4e12aa7a5a29ea28c125e23249d1b4a4a399229a13d4fc5395d1fc5b86315245c1021fcd735a254548b395349cae9171228c92126634c9d013d5d461a4e2a4aaa2e2dc4f9212762bd2d38c5d95a0b494548ca72ba4e452cbd9234b4a3861a2e2a40c951c2ae2bcc14f435c9529c549171268d9212660ad1332b6a3a5a594a893d1422e4d31960b929d251c62ed35)))))))))
(br 113
(br 98
(br 91
(k 9 25 0x12145c3e957494998e52864d4a59270d90d90d908da5e13e4c8d10faa28a2a4a4da622bc45c45d2153c344a793124a2349a92113d2b52705b5212b28b96a9b8285210a789f14957c1e4bd564b3846c2724293627e2b64f9422f456c8745d210b592128a8da2e136b18b1ade1a445d391825087d4bc398af14a47c93a6e5a4a5a3a12e13d08313e50a2e4cc9792526a90825e4ea2e22e9096f2962ca6096947445d1f24e5c81724c51746c9e88b96a0a295e45c5e9352725093d2422625c9253940a12422d51b27a8b92e1064d445ca19374e45da4ea08418136a485248720cada2e3053d05ca2e4e45d9432622bd211435548f91d024e419430b927d171764754546c2945c91d15e9293504c4a126c26d1f3952305ea3a14949d571274dc3389f11d2429789791d26a55ca69252669f8a2823d4526c4c4275451062b6908c10be11d1214945f28613c978bb05e0bb12c9191e4d82f51d1f456c3d9729382ec5897549c9793d1969986094a8b852c5aa3a2c6909310a9a3a32d3347c20c24257d5d4d4a889d12519c234534b51212c61331a355c5e9410790f4af132a39060588b517a234af2421b44b89d51c57d5527d4514a2421214d48317a53420c5754513a1325158d17a535634c426a26a5aa62534a39252ec494495490b508516a17a57a8a41857ac693a3614513e5c89905046d4f421426d172745e81e93250832ca11bc26c26d452344c4b51431e44cc4cd2523e1429789911f1941429797a48d1d39519)
(br 94
(k 9 26 0x6c828e30939264568bb35c2b47d1368b8af484a68e528a4742751b29250c93825250a8249cb495f2aa52d3d01721e54715a5b4990ca90830a7e57c508e524e4751f07284fa3e1bc978a92843c8509061424987b04ea3a27c184554b90a31362b51d1ae14635c46d391e5210da13b4f4a29522146ca2e0610f22752149493a6e0e524e276474729271264d89d1725095109213a3687910a3648d11b13127e2bca79432364f49388d4841315152114a13146cae89d2e451d2723e2422c46b8a5093a72568cb4f517061d4310a4f5212368e856d594944ece548c1f425e13a6c88b0f66b8791524c8475172b420ca30e5045a2e1ecd72462f89b8b146c5146924e139079127494979320a92469386d2b415292a360508b11e4a895546c07b13a565372aa1ea428ea2e4389d9271cc02251b2623d88f4e45189945c0554871ec47a8a09f1128d8ea4f5172a48f91d142528af2fc12f2ec5a5250991428ea4e1251324c413320c9295e123144792144dc3c8a39250fa264832a4294bb04c8a88fa41a4e8d892a2e2868ea8a2360852e4274d715e9284d85c81064288f0ce929412bc5da3650c4fd3d1ae4c54711b4cc4ec63cd710a9784d92f1769385751b48c8fa421962bc4c95911d26c28cb939519)
(br 88
(k 9 24 0x2ba9081f5211e49f88d0da2145f8c116a2ba4bc9d8d146424c5a93b4751f2720524c1474c69752e22b49ea4e1aeab8a799624e9c92548c0aba324846592548d4713e2944851d272a28a389f09d98235cab8458ea2bc4fa4632cd309ea461966986311d1ec978b50d72864951909193928e4bd1d49d331ca28a12721c8d0469451a2b695e1372762e92f24e4c48f88d08715e4bc93a8a28a41aba15d514b90a514714a9d9271722bca7838a622148f8fa0bf13e4ecd316a28e20c8d0d328a52c9b8a916a48c29885182578a39729285a92517ea684ed2504ed5758c575472aa13c555310ae8d189f2fa12627c9197b49465aae072998d151cd786888310e4a49d93f19c57c234ae8930ce296949af51d7f1572baaaa8a5784281ec494932141749f20ca897212e52a322b47282bc918698c22725f88508725c5096951c5a8a394349ca593f1470c3a8e4c84954557cca94d18728a9d84ecbf304ada6e4bc98a3a8d827a9c91b48c8c8508508a790a24c409428d8b297e9b9510bf0bf46cc127e0a31428d85f2d69c850a660a12155f1370429268d95f2d48f9270459822d5194740c124c469272fc5089388d48c9e9192944744f4418525374749309928413913e43a7a659a617e4e424cb5157126529272be18220d1924248d2509194209085f25e8da3a1f4a693d0ea5444fd23214938a79a628a8c82329090a928659252363697213924a3c9ae39517)
(br 82
(k 9 21 0x81464050a2e2bd1923e1472461bc4cabaa58ae9250e61ac8f97e4dca7a3a14245c8e95a608464a32ec4741468e94b24e1552922b2ae94f2d248d1d4dc8f98211705b2ba5f88d2d260a4a03e97e4bd1d2fa27491865282234c145c5da8a28a3044c8d10fa13a929554651b05d8ad46c15a939423688e850824c972ba5f95117648d1b03d83da2e6088e93250424d2512546d191ae17e4a4939251d4474ad1e446c0c28d8c123a2bc8f93a12f49c474c145d33013a4fa3212eae88f8f21d51b01f4a31472fc3c92f1768d91945c6b95211b03049313e2b497196ac9674dca592f27a47c3788b91b48c46c12f474a793b0da8d9412aa097a6e8ba8a47cc108ba461c48f91d4f4a10a189da4a12515a2d86085924c304a146d1726a1769e84dc499272768b93d2625a4a59234740b69395247cbf4e424c5092713724a3e860a7a13409b9264e53d0f232c32ca345c9191b11b4d4928ea057a3645c50aba1960fe2e92924a23d3d0a12fc32d2327c28c8d0c104b873304bf0afa2e27ca31594944e4a1a7a26e9989ba4e18213746c929512fd23474d309d15113b3044f8cb2361e44ea6e2b4978a112524e9e91d0ad23445c3c89f34cd9)
(br 79
(k 9 21 0x9e8871461171ca11a8c872a82196548831a2296484485191ca5a85a95a34c9b0699964bc3788d24a2ec2352312e4653d1469d84842a4b527a4642a4268e52724dc394b51964f4a10cb20c3448b9251ca50445cb52b46993628d3104c890a2e34c4b95216a568a31f42a448523011aa294d23e4d436942494cb1469b810608346d2128c729121bc688a914528465a321454dc688cb34c4845696a5781b23e9321324580d91e1ecbf025c468a92aa8d8908995745054d09d4bc1ac9796a12648c51a4a8c93d0acaba0fa548b527a48c92a3e25e564152a28468a12d42d49193a9084952153428c65a7a2429991945c284519ca5c856d170813649887b0ca3e93724225eaa8a12fc5d8af2d2142364d312f09946c1174851b17e47c9787315a508af2d425e5f9830ca2bc9ba962362045f8ad48c2aa26e90a2e52c4e9720a123e4ccb28af10a28ce527e515194744bc5c8a115e1725193915a1b424a2653b364d7)
(k 9 23 0x28c19cbf12510605b2a45993508c9524e88d1422325d88b95a9390e24e1d45693b2623482ed1917c0fa8c9175341060bb48ca58a486f046c60abe1525f906a3a324dd2705d19c8712711719c5484652720c28c751f54505da460bf092a325d8ad2464dc4bd330ce554196698bb4e48745c4651f4f4142438a323e5343e8ad1cc72810e9089d45c34859845d3b1ec0e545d4526618223e3d92549c870e514632a3222e56848c8cb06214728568e55b4a109d91b07b126518ad45c3b94b2462369391f0154a146c418f21ec4e4ad45c4e94b1762329392323e438d92fc08728424e236439429b8830fa5f843a4a4f42fc9b946698514182939668c8609425b4698e60bf4dc9296a8e85d82a45d8a491a8c937196176b68ad08c0ce3945da322b46511d29e32c19d371ca23c569311372323289a9212aa52c8e8c11cab68485230fe0c69794b2eca10548be28c830a308c9664687295a1fc7b090a4622e938a909d95228a5d867464988e550412549d1708d29aa589391726226e8da3a03d831a3a9b88e84d24c3028eaaa4642b52345d212d44f42cc338a123c498a934c9b010e395470bb4fd1946ca986f06f0fe1453951911927a9f890a9e9184c48ea361ca91a5e2361822968da8e58c4651d11928c2c87549c46424d270aea328d82e96a48c21ce547c60c1254bca28428c128d1949c9183791d34c49cb513f23e11a4644dd6326210e9e90614234c4108d0a127a2145d1d432c8f82e942464bb09e8baa68468a695d0825a82eada1ec9b8874941064b8a106f23e2ec5d13a34ca314f25e18f46cb594d5951d48448c3488ea3272a2e5c81c42b45d95d1725342e45685c97652c9d47c1849a9421dc52d234842ed39125364d7))))))
(br 114
(br 140
(br 100
(k 3 3 0x8752c8d89f)
(br 92
(k 7 16 0x13126c6187d06f29c4e88e91b0de5146b93209b3053f09b2825782bc3996e4f90613213e2645d9061ae4dc6f316132ad8554b714e6084ca369794306113d264a189d07d13113a98a824cc2155952c4cc2f4b2aba8d89f93223647c9b23a1368b96e27a27a5289913645c2946d13d474c12845141452655d0c3474575173044f82654b4bc5d96a2361061062b69f8fa2ed8b35e2da57496aaa2cc175431494745ea4a0a524c8b8ae97a48cbf)
(k 9 21 0x1290bd16e136136126a591e60933494bf8a32c228e48d37196246142112658c589195e608594c12525042b0cb2643042849b1962bc7157421c3044c8870e24f4ab9422464986095e32c611231575b451d2927a4b4b08a1a6623665857a6ea58a585eac21969b8c0a463994a1964a4969231425d84a4b70492c24d8a18bba3632c13607d56ca116a5b87b07125e47830996318286ad96e29c4b4cb04b0e697a2e0e6128aba7a3c86d2f21344689d2a226e2f2659510794f42f84d13a3085090243817d1b07b18c478870a9a2e4bccb22428c5b91b4a4a503089999646ca513d0632d54b0cb214914c41365b85b898abe13e4dc26ccb09f51cbb98f2fe2fd1b15d47c4985baa619d1f45a8508cb5052f1311768b855ca1a629e94a182133514cb13624c8f8b517a57ac61061f420426257c7d2822045a87b1e44884cc850a224c378872924e82449b13a418574b52651b15d16e1365b93757cbf8930fe4fc8f81c48fabe3d8b51e4224650b51bc2d49950c4d4aea4a23e23e1fc830ac90a53829c852cc21caf08512647ca511f0b1932ab8ca1063784d8992d4c102798255c5386f1252141e43f83c93e47d1b2f4c308f26656c4c8a705755b2945b1461ec2645291622ec58488a12f4294539760578c2027a8aa386b2f4910a597a48caeb226844fd7149411f14b2bcb5292978274a12f48b8b2a665156104bc892942f42955d16e5085e9326589f8509370998fa2a25a8a1252978c352c1f47b13323e4dc9b11f14b4bd8b1512964dc94af623e14297aea18b1f42ccce95e928a392f32cc147413453829c992f4d7)))
(k 9 25 0x574978c313a2c45b9230908ca2349686b8f225a988bf11f48c2fd4308d46c4195a3245a91d09899618226e65a6a16f4dc4dd3527e4cd4709ba3a47caa94915a4b48eb4209ac691a27458a5e06112665af62624744e8b126625e4cc32d3712f1fc8757c13b32c8726c295430469222da57c4bd310fe51ca513726ca1a3615a46c9f24612f294c696525a5b94204bd1d2f410e26ca1295371261424dc5f8bd15a968478a33245a9232244bc6489195a9e829c23e9ea6a6095f136264978469392b45b9431f45c8605430a18a116e2b52118653c9d92f554af890a8205faaaa19411869c92923a4b41925c890a821869492313b15a30d3925a2f28ea3e09d9725f93925a172508508bb2825b85093926c2b4c323a3253d0bf1630bf196af9512946186196e2364d832c8d82157957ca511b244a687513e0ada3632c4f53911f2eca513e29c4994230c0b72725094a534488c32c42345689b20c56ca6aa21965349c8930a5544508b123a5f82845ba365c8568a68b92ecb54b42ec9d89b15f50c2dc46856aae2fc478e216e418afab62865c8378a293b17c2b45c97e23d1b48c11e28c50ccb0a126c3e8b52945842363891f2ea528cb2dca6811b2dd612849686929a24c4192316a5c85a986a08c94c517011f2353b2c653c9b08523e5c81823084f26c1364997225a2f55f0ad23447c5d96e5aa2e4dc57cbf02dc8d09b1221844496a16e30c9d042a5a15a438b508d2dc389628b8b926e2fd3115e2be46c9ba3a4d525))
(br 94
(br 108
(k 6 11 0x14b2fca18b71829e89395a15523aa1a622822f29da4e35cbf08f26c528b74940712fc90a7a23a5689b23453c1ac5189b15a8f899a5e59423e4d8ad12f2351d0a0a4a554494b7514c9)
(br 141
(br 142
(k 8 23 0x1752345293915d2be5f85196e26c9f9771925a4c29672c21174c52f28e27616a9794d0bf4849f94b13b1514bcb39921335454755451c9780bf4b48315b6bd1727225a0b2a2eae95b2fd5f30e4fca5a625b54f04e4b2abe52cbf1834b4649475249182d4999650a35ecb705655d2725097b45c0aca725085896a28c2859116b306978b097e8babe0b289b28e28d391392dd1703d23412f2d5172723094b5b5370988b518228c58a2e17e4686496e28ea59234941591fc51c4e446abe5f8308bf0bf16228c9089f12656ca3ac64ec61a6e1374849b1372be5ba2e0c151d2d15d48ca5a8608f57d27)
(br 150
(k 9 17 0x2e451420c4681865496a2dd211462fc58a4a1211371255749105ba6e3685890a52491aaa5c8d78c32843164e4b291e938b18c797649c49d8d15f1429caba57c4f8a11764e4549272c4272234792d4554594c495b53c2358d48456c4f88f28c152544a297218324460d5d054972a8aaa2b29382d4914e42e49c8710ad1fc58d271965286152713e23449cad2aa5b58d2fd3145c276a3a8647c0a51692d4c315e2ca5c9335645f45b8195630892ca2d4a6976495590c34a52714b1632aa4186724c306988b927c07915f27c52ac663cb88b196eac94d24a9b8b18af9860f60f65a84187b2be6185a84e9b850cc32ec929552669d80de5285290a998b529616a14a539360c596a9d95e57420c2445d96a93a5e0a158c2aa928a7167574b904f95d2e45ab1616a4d8538b929662c23caa8a517210a37a4a17f494b38b3abe9985a97e9d8549af042912155214b117e2746bc8f4941269d96a574af03045756d15f56d8b057922d7a9650c2e4b2a3e29c5249288356416a3d97e2fe9785db469380ca2148f0855447916a15ebf95d0e20ca25877276479272860ca2d4aaa3e588a285a8fa4952105551f11e2d41a92720cc10852e41820ca49c7123c5291f284c351d19)
(k 9 25 0x15f1522dc5a4792ea262468548489622944d96a16530ca28b72b62aa98a4228c2442a493847a8a528a3aaa0a924e529752ba4855b058559242549652ba49cb90489522e4595552722c693a625f8b1813e4e9862244691e26c5c818641b163e8478449061625a95e55547286a29690a19335744cc4dc30a358bb50423d610911f4608172d6b1617f0b5574c323cb0962276aaa8ea2899ad2ac93f0930c1244478b718650c20d411472ec9d84785c49d24450cb134220cb4ab2938ae8b4a6e4fd9102c4b911e50d4713b1269397e33a26eae8aea86664a3848849cac97f2c6609062fc20d41604aaaca2c617e09d214438ac9725783b986a381f4478af0a29636748517e2c2a585fa86a38bb4ec2e4b70bfa8a50cb89552669fa428c85945953b296464609452b69f8c485149c91e9381ac26c8948460a3228a5d55551c5556b3240262554b89222c59f2762bd452a4ae9392fcc882ee4793b51d4b4a42dca593b1554851f)))
(br 143
(k 8 18 0x9d94b5b45f54717617456826cd718650c52c4f4bf53cacaaa2da4f49d9435d42eaa1a9a27a4656505d1312769e90a10a64855497a2e0a12e4b72963044c46092f464a1a5a2aa50c6092f1d42868c9312d409eab257c529571224296d08b29424c4d96a504b094351cc11760791625a81f4c12145284dcc10a12d4615692b2b0a3a27a0b50c15351d2ae2ca29a5a8a54b4a1a960fa3d89693d2ecb746456a4e064aca57cc292314a9e92d2aa9c82d61ae9d8c317626c3ca2e1325a82b4a910a6485b4c91a11062d54115e4b49b9892dc26c1cc25e8b9364b56d1521322745b9722bc8d11727613f45d370f252d430c149d212be48d25)
(br 150
(k 8 18 0x5445a8ad942a69372dd312f22aa4c4999572ca5bc554418989425b9722d6d284f9552669e832c9b14d4c5890a90488c32a43296a2fcd28b91ae262ada4a27a4942dc5689b4c40ca1d4a295206597e05432952928b1b02142b79721365d8c309b35c16e56a3ab6823cc127627c5d82e6c58834ec5089d9824d89794613b1461ad252e4554b72628c89e95904188f464a48ad29e608bca9a2fc23c5b97327a4ed752822ec8e9632fe2245aa7654ca485e55d172224b98ad56ca7a5e26229cb693b2929c85f89d9592be2c4bb1491755e42345e48317e9d8b5282a39390505793027052f0bb565632a62b62b2a385da824e4bcb5e0fe16256451ab698a4a03fa626cc5894908b3053948d2745c55543)
(br 147
(k 9 19 0x1820bf2b6a3a9629625e6090e2ee4fc5dd4114551c4f52f2dc2dd394949b9230214284539763052f19251454434a5896a2baa28a385aa5e29ca185a99528a5955d3051d48c5195729a1223052546414a3d89116a55cc3139133064aca4a53d3065d4b714b54c2621f44d99d494a79231255d49c94351c16a5c4b7a4a53d472ea48cc92c25349c9435146192f23a9088e9614ec147504b48ad2cabd81f41fca29122fc2ed2f504b50b556c26c56c5e52f20ca18bc826d9b48450d5906f2c4bb0b29325f83e84fc4398f20c5a8135211bc8f0b55bc5155f0a32425f8c58cda76cfa8e8c84885baf20bca4250c44a321432644797e165471471d416e4d8872ec5691a18b48466cbca826482a4ad06094551c1164789f8f633a5d94317e9ca4615f3053316f4ec2522ca90942234a892517ea08ad95127e4ec918b995b16e4fc91890a9aa38a3a8634e0834ecc127e2dca694313f2eca8afe4bd191190933364e4b9a4a16e53d233253d0a8ab62b61615642952f16e2f69996357c5ed4314505293228c4383790a2dd2f306cd86095d12f2f2af8afa8a0c11bd3d494514a88b516e16a508b61692ba2dca896a2c2a28b0aca165674ae98b494830a5091494294a32fd1947517)
(k 9 20 0x24caa91916e2b6a091d30648ca6892a6630ca882b69896e0ca11e44a3209f16e675252fa232a696a5d422555246192a8a8e0b093a8c8cba622fc2753b1522856d2aa51c5b9232ea5aca68a914258498a7e545451232aa9b8a88a2a6e296c493b15e4c46186495147429d470b714551c9b8a72462e44c93115e30d191374cd3d1ae05d9395b45f8c3145324988850ad17232d550106a29422fd37624182aa995155595194f45a8555372622b42dd392a28e86b89f830e4d91e5a85c8e235d6d0555312fe2ecb793d5b44d91a11e5549e992155324b718b13f03eac64da760bcac69f87930c5d8ce84fb1627423c8932430cb78514852e4269792caaa817242a764fcd74652545c2826b95d2664e4a685d8d7112284568bf1725753b29e14d5b53116e232a88aa9872a28e852c9fa32918545315142dc0b7132b182d56347517252155474608cb5bd6d16f5442651915e55ca5a6e9788e824a2a4992fc4948d10a0c0a6e2e442a3a32c5d8c0936aa85cae62b6b488ea7a30c61ca2a4627aa0a2e0b94945653725e1862469ea8a4c51909d9310c34651704ca6e4c4609425a82c25aa3a30c989194cd43))))))
(br 90
(br 104
(k 7 19 0x11e16245d752d234c469394945b84955d21464a4e14b1ac5b9821292dcad27e50c49c92a9a2521e48baaa06109b2149f12211f1829289d8f206b49527172a58a595d15513e98892a4e588ac9314bc15a27cae84946b52caf12f26c5c891272a6a3613e09c8af4945904e531164b70af19cb108d90a48847c9f2b44e445c58a360914e49f1e451caa9371374e4568b10ce26e4f8b94bd2d)
(br 100
(k 9 21 0x23e1271f48f8c346c9794908d2e4242a69334645b53913923e23e5252701a53b27c9394108d47c5248f93b30cada3629a9795a26612318cad12124cc107d09b47c4684992109323207d24c98a4234c99a7e18d24d4f0a911a8f91e214484ad25e24e093a4221453aae2b4c996f51c24d4726a505212761629f87714b47c5684fc4ea420b249979304830c12aa34d3331a24e50450430c49982418b5a6612720c5ca7eb48c8a924bd4d49414d4ec9894746c9785b4a68c316e9f94f2d648c46cc68d310a024e498fa30c8f13e4fd8b09391e1dc8329ea6a8e52497a4a10a09fa328d9815341f4c12722e5835144e42aa52c46a768d98f2a64649188d92515a0b74854d51c10a5685693146c8cb0614b46c48d4753c16e56b022d630e9d98f29e52d49056a6a2dc609192669b92f23e8e826c8f18251416d5715a1364295527647c24c2345494d13a478ad08f49c6088509313a08324d4d16e0652c4854648ea424cd17)
(k 9 24 0x51d2d15f2765f9230a515251cc989106914a234bb4bc9389690a09d1834b43394513e2e9868c82343689d0ba4bd192651b04ca368e80ba27c3d86b46427c13e8c88ca764c97e27e61a364bc8fa4a2b415a50c2da9693e475211192942aa968931420d69889894a2624282e94330c2b651c5f92649c468a54951b04b8a10c249c8f97e34c0850c2275432ca49c2751915a928a11650854951b4849945c0932fcbaa4a46412227620c468a714a58879242a282dc244bf986a58162af94d5655d4b44b4bf51c5a4a295d4fd190ea4e51b25e03c8a58bc891644b094951ca1aba5a4b117e0792dc1863ca8e2c6bf8bf0af04796e2f65243585b8b250c978c6489620c64a43294a96a328d8752e24e5270b123252c9092f02c44cd3b25e0c6c18994649c91b48c92a4e8e89182652325a8c8c32e4568908d315d05094e07d55c97853a864885095d18b55ca685fb3a418ab85f8b1475451572c62945ec1ed5b1428e89793614a30d3b165272aa8c849cb7186328aa896a425242852f12d2325f8b14dc2aa23649d430bf4651d2425c89b9212b425e2c427625c930b15951d46427449c8c89b1f4328b915a90849a721651e420c28e4e47b23cb1242968618b62ca24e11a49c9114a29cb12422e51b05b11b07d49c932fd2545c08315d0bf1260b21fac25645ba3a16e5e4a08c351c5b49949c97a3203d83e986164ba8990b12dc1065b80b49123a58a5a93a321865c92f266a6841aaa4e49284b4c593b45c46492972908ad47c0588509211321944e818c7d2c6589861862bc9b46c30c5352125a8fa321325c92f20c9c91d0ea236938ad4d4c1)))
(br 86
(br 108
(k 7 16 0x494a089296e648a7aca57425e92a6a234af94d03781bd410994bd274944684bcc1a3a9a89a93e22e6497e23e13e2446489b28e10e528b70bb91b2ae29cbf4d4a69414bd550245271424949aa3a1cc3e96251c9d8b757c4bd5512f4c44d8a54f404c8a1a4a9787f2768e86f2fc4889b14a4f4a094752c29e988bf13e27a5289093b49d37)
(k 9 23 0x25e13b0cb45c07e8b9522144d83fa6a3042e46b89b4bc5b8c324e9093905848f5a48f88b8a913611a4d4134c107e8f88f90a27e47ca5971624214b713114b47d2748447d4932491a4a5444d44d53901f5653253d1554c46b865a6e4bc4ed1728649c8fa3a18f2fa26d2f0a555c91a4e1426189dab20c597316656c7b13693aca14a30c9c97b53d172aa2bc13e57c5f9550b71514840d25fa7a5555745c65842a5e5c8234978589824c48517e14a26a4e30cb68a92468b89396e1524fa4a50c32c588b71ae4c461a6e16b1624d425cb729650d2147c2da9093129250c91a3a96823c3484d29a29223e15b26e47cc12955729a2c42c48f14650829a3990a2960872bd372843696e2ca2b29c93d26a5d46f05baca2b69a8b29823c82842d94710a0c4a52be14223879162978ad85053d2942445896e1223c8c14944e45c52f48d2d34449c9789b2765541929d9552a64bd1f0a393b3251d14257c3253722e5040b296e16e54a2e5c92f24a50d2d12d48d3304cd372e45745643564ed5527c2fc28c85294146af89f0854842a4bf4c4b915949d1718626e1315744295107d2dc97abe5c84c4aa883214b2af2262b6898a7610a9397545c6196213109194a429720852e4b68b7554619272eaa4822cb29724c54323e17b17b2145a5273244ec93a5a14a9b809a2fd2d296939372da50c5b91f2c457c52a46058a5a48c24229493a2e304972144f8bf23e5c8af494094a960de9d9172949787913e262172aa9272ea194928528aa1f4b14b4d10b10528a33458513b0b130ca7aaa1d44c5172ca5d4a102352d47caf89da8e4c42763052d13257d370c92fc9f92f08fa5a2a4b92469a80a5085555170fa1d48d26a50d2d13a032aca5551707f2949a8bf25c9394b13715f17e4b493a2e30cc111718650860a4a1470c14d4c313521c10ea8a9e4dc978a488525e5b9921824dd234751b))
(br 104
(k 6 22 0x2444fa5a6986089a1849c92211e939410b62e8134d31b42b269a46274a51271d4a591b0d318246c6b8752348c8790d33240a72348d919246528c1214294d94945087d)
(br 82
(k 9 22 0x49c5092d45c34cb724609709b3240d642a2e52c69927085575372c4b91021651924287911e5088ba6226296a3603d26e9692f32c26cb4a722442c2da87d1422e4afaba4ec24c2fc9d8fa2e49684d93b2851714330d1912f5b450d3729e4e41729682e4a4a2e14345c7511a07d45c3d155244b6a6e17291a3613b2ca8b96127253ca59374f426cc91612525243a9330d614345cb91621434ed3d1432469384a4a146cd33040bf50c619332be4ecd19825e51f13314e1f4af94327a27a554d32626ca3a037ae25849890a2fc3a9411a609b0f24bd2d09da5a5f88d0bf34c1651f5271272fc49c591272ea9f849a5e52c9ca3a608699521821724b8bf0b6147304d32c434d3308b89323a6089f17609723c4d9412464744744f97217212258a32117304579461260751269691d3043b8af2fc1f47956415d214b952c304499a609da4e5d94f13b51c8eaea8d91f0b79162924d91b16d47cc693b0b89412e617e8ba4ea285d423d572665948fa4e5489a89aa8e47c2d245c930655248f94749c46d334e4699921260ca4d849847a764b84ec9b32426c9f032a4e6983e96e1369788936525)
(k 8 23 0xfa4ec9183ea324743162eca79372b60bb47d2f0fe34caf890845a3e57d572965142769092f4fcb914223c9c8292484a10a496e2ec9094249429e50a6e5a5592424b84ba768d9728b94b23248c8f845c438bf14e28c45cb10850854945197215d4952f061861a665e48547c0f4574609424943c8bb2dd192369382c29a8b72842725ba622e45a42fd37050a6e5b85ed4924a4c4535374fc97a361612628d91f27aa891932469a3a4e8a913d24a06b94b2fcb12425042f21fd5f29628648460a7a504b08a91f4495370e234c2fc6b94226c9d0912245b84e99224a989b205249d93314e4bcc92744c84292126630464a2e494918d311749c8f84c85098219492a3217e34c649b21f51d234090af204b9212e51730cb694925e4e49392328647c47c2145c96e8c85b91927c9d01212dd4d27497a2e4d493851a325d49191f28632c609628e8d924a2a52d))))))))
(br 105
(k 0 0 0x0)
(br 108
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 114
(br 100
(k 9 19 0x918ab18c272448c31261824391a5354906090e534959611569893d09946c18c0a345c99ac25088d91a1822ec4591b26a9893d2fc27eb58bd2fc4c88d8989aa9d91718618259a6a2549c93d1391aa5fa92ce9aa22c7d22e47c478c32360559429c966055a966aa629a8c6046a72a49312ae4f44794d544a717224630c2cc4293930430517045d3b2aa48c8f97e08d28c60a729a80b65f85d9232846194629c60a8617e8d89c851a465c83020c6b59565394d2466a8918b282382fa4627aa18ad9664c857afa9c89aa5a0de2bcd534521068848c599461461bcd10b92fd434840fa2352123c9884844a946a680b955496935224286598fa908952625ed1b08d0b34f44a91d305290e20931160be5d9a21428e8344a725617c4188b2468b8ab02948b1231425da2e5bc45c7325a22e9a8a70bf29e9482953f246123214af34453c5c8a718648c55c66cbf1314ac45a2e0a52bc4b53f3442845388b97e1b45e91d4d53928c4e4998bf09c92b2e4c597b2b652c4e48b0a325649a2e2561265194e4783188e94f3265c4b2855d1d51c518b2a6a15ea18bf11e18916d3443f0458d108f4f499156a393113d28661a469c9292cc4ac12955c29e8eac2a38c328659853c95a3a4f44689587629625a2e15730c4fab628e11d272998bf824c63106ab82b1468b97e30c45c6194e5589a8c396a2ae619172869198209916a4b455860a9e5989f26208513c608a52ae5fc988890be1bc4f89530c2cc6094e2f44c4bf46d19)
(br 104
(k 8 19 0x4686692d1422c45a82c4b52462ccaf122928284b7294294658469668c88c972055ca714914e9f84288d30491ac62cc9ba320474b4a495b18224c1323b8ad4bc3f9661ac8d15e0933042f89f9660be5285f4dc9295b1370be9f8ab93f13e4d8499824684fc8d07f30426c5f16c14aa1843897a52598d68c8368a68991232c49c88ca5a2bc3a966328468de08d0da0b1234854b4a18ad1290bb94a45c2895a2529289b91b26451a3222e6094eac844a766189182cd2f2b29b84dc235574642f897a766088d94d2b64ec7f0695bc464037926b68a1464459771372cc1bd3b4bc24c9326aab95313648c30d3727615e949210c346cc11295842bc58d2f25a2b44d8b34ac4854d29448c9b88d8615293040ad14eaba324298607d5b45397524c2e54927c0b34ad2f096ada294ada3624cb135c11e22c04ad6d525231225352d24ca991b2766b8a526a494d5)
(br 101
(br 96
(k 6 16 0x139046cb99369da82508891562b48c80de4e43094259c8fa6623247c1cc8d16d21d1913651c9d851d2f494a152c8da3a35cbd11f14aa182ac9785594b4948fa3a35ca189291d29647d3b4dc57931)
(k 9 28 0x8e96a25e62a961445991705aa96928a58a5a920b522e9889898a23a998a59668c858d191669282668c96729a5545995a474ab18408b88d2b5190f21d4498b3282495312762ac7311f1472242248c862839a32a5a3a5e82b414c232419311843a9662321c44097f1252b47b05908f2861c45e4b3464b28751b4b713147c23e5ba364eccd04c4730b314550c8eb020b51331334c4612dc49823cb727e47c9b88947457a968c88c8bd15a6694a01bd4b13d2f0e619a5589992617e0932d45b89e3341ccab4ec1944488d184d508e96e2b46285048d0b73342d48900f64996a1454b26e8ea4a2cc528294cd04a47910e23c668c5514b70a51ec16432824d332dc28a3a0b5474890a52cc14f2dc9794a8da3214a2f26695616a2aca49252bc4648f9ae4c80de2a6bba321d447c232a595d08ba3256a6618c47c56a862de9688caaaa294a14152d3b05f4944fcb094924a24c9d91b0af92d30a2daac94a24c629254cd1d15909b17e8f9771252445dc2d45854129447d3f51454d37089089272a99374641195fcbb94b0ea185330a8a969793b0bf94f4bca391f17e59ca7935156a595d1361794644d8b729454d3911931533276b4949039afe47c97a7e15626c224a525e47d3704ed631634fd4b0ab0264fd334948da3a0611b48c8a5334bd0bba366b80c227e55887116224a51262d4578cd464929372cc16104d8912d5191664e96d25a23a37826c574a593f2822d497a3a50d190f20941352d0ea5286292d16a8b82bc37834839aca4b4ae8af0612953325e1368da3209e5a93b2b4b71414942941432baa082bc438ab29447a6615a0e62aca545d191174b4b71164945391a16e498894c44ec468b989da6635cb18af052a76a98538612ac4cc9696eae8cd2de06f54c18c93266292262498892345247102fcb54ec9b0af09b0492bd490b52aa4cc988d20b2528792dd4b354a1))
(k 9 23 0x24a5f98211d2fc5b448d1d13529c9e89296214e9589b8d29892d15a24a2663e8919352be4dc9f94f2664bc8d9420734c4ad484ab1766a8b923230c948b318a13e05e8bf10652d230b726c24c48ca50854a43289912913241a8647450cabab64d92d17a26628a1022953326c2862dc9b20c5d8528475335a49f9311063582f943106918a18ad2d51f04189350c20d5b25a2f42946b176539865c809d2f4b92622b5234ad192362ac1390c15045e8bf48d2523a1724744c856c9b2466092b17a2ed1b131176264a78cd1221165c84da660909592e492a464cc3d8911125ea3212326c4184644d93b2721252b6254998a30a68c95e1acb717e3352b14e5598a05c93111e24d232362ad251764a4b145c47c5d8a32b225e9c856a522044bc910b12644d85895602aca54bc299570e626c5d8a311e122294ad17a8c94d1aa0a34d4b14ac26e9d84a44a98618657c791328f83c861a7a4e4a8a3a2848c9820a52424bc464ad139574b59324a428cc126213e11a2960fe1064f9368c95b1312544653d3042da8c860a722729089ba7a2b29895a2da20c4a95b26e48815a98a725889cad612d0b14e4b49591225255f27e4f44ca9a23212d5e54d2525ad1f01dcc113a28c4dcb3464a493d0992b44a8609624852f30c1265d8ab11e2562d521146354264b10991bc9896b2840a509d4bc9917955c4dd8709d30c1764c838aba2acbd1228c8b52d6354948fa91856827255cc99864ad23097a465da322729d97213609b9429a895484bd88d2924a49c8b90b915a2422cc264bd28214640814e5e92f2658510a5285e85e972bb82ac59932214910ab14e1fc4788b1362ec378bd10628c4f94225e17aae99503f9862f4b90c333ec39791212d40fe5e91e16a5fa4624613513513eac86f21426eaca9e6141fc7725e30a8f98628c5f8b33051909ba424a4b146cd7))))
(k 0 0 0x0))))))))))))))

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

private theorem one_case {q : ℕ} (F : List (ℕ × Bool)) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B)) (hA : maskOf true F = A) (hB : maskOf false F = B)
    {c : ℕ → Bool} (hF : ∀ r ∈ F, c r.1 = r.2)
    (hs : ∀ z : ℕ, q < z → z ≤ 118 → c (237 - z) = c z)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) : False := by
  have hn : ¬ Goal (q + 1) 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      by_cases hx : x ≤ 118
      · exact (hs x (by omega) hx).symm
      · have h := hs (237 - x) (by omega) (by omega)
        rwa [show 237 - (237 - x) = x by omega] at h
  subst hA hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi q1 q2 hs e1 e2 hr hb
  have h1 : 99 ≤ p := hlo
  have h2 : p ≤ 99 := hhi
  have hc : p = 99 := by omega
  rcases hc with rfl
  · exact one_case (q := 99) [(99, true), (138, false), (110, false), (127, false)] closed (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H1.result
