import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2`: cells 110 and 127 are blue and the
innermost unequal reflection pair is p in [66, 86]. The pairs inside p are folded.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2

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
    ClosedState 67 238 (0x40000000000000000, 0x8000000000080004000000000000000000000000000) ∧
    ClosedState 68 238 (0x80000000000000000, 0x4000000000080004000000000000000000000000000) ∧
    ClosedState 69 238 (0x100000000000000000, 0x2000000000080004000000000000000000000000000) ∧
    ClosedState 70 238 (0x200000000000000000, 0x1000000000080004000000000000000000000000000) ∧
    ClosedState 71 238 (0x400000000000000000, 0x800000000080004000000000000000000000000000) ∧
    ClosedState 72 238 (0x800000000000000000, 0x400000000080004000000000000000000000000000) ∧
    ClosedState 73 238 (0x1000000000000000000, 0x200000000080004000000000000000000000000000) ∧
    ClosedState 74 238 (0x2000000000000000000, 0x100000000080004000000000000000000000000000) ∧
    ClosedState 75 238 (0x4000000000000000000, 0x80000000080004000000000000000000000000000) ∧
    ClosedState 76 238 (0x8000000000000000000, 0x40000000080004000000000000000000000000000) ∧
    ClosedState 77 238 (0x10000000000000000000, 0x20000000080004000000000000000000000000000) ∧
    ClosedState 78 238 (0x20000000000000000000, 0x10000000080004000000000000000000000000000) ∧
    ClosedState 79 238 (0x40000000000000000000, 0x8000000080004000000000000000000000000000) ∧
    ClosedState 80 238 (0x80000000000000000000, 0x4000000080004000000000000000000000000000) ∧
    ClosedState 81 238 (0x100000000000000000000, 0x2000000080004000000000000000000000000000) ∧
    ClosedState 82 238 (0x200000000000000000000, 0x1000000080004000000000000000000000000000) ∧
    ClosedState 83 238 (0x400000000000000000000, 0x800000080004000000000000000000000000000) ∧
    ClosedState 84 238 (0x800000000000000000000, 0x400000080004000000000000000000000000000) ∧
    ClosedState 85 238 (0x1000000000000000000000, 0x200000080004000000000000000000000000000) ∧
    ClosedState 86 238 (0x2000000000000000000000, 0x100000080004000000000000000000000000000) ∧
    ClosedState 87 238 (0x4000000000000000000000, 0x80000080004000000000000000000000000000) :=
  ⟨(br 108
(br 114
(k 7 16 0xd12845c8ab1c632c2e45e9ae15635c9f0d1196598529630f214a468b308d2acab19659c3787d12635c3a93a2dc35c9f08d22cc30cb1da6484d8d50d52e43546d11a2ac2dcb30c93045888f0c135c6597e1822845688d10e2c459875156678e7)
(br 118
(k 7 23 0x348650b72443e8698a21462557d05f20c2c47909f57c4e89309f294294588ab0b12446a92e2a433c659c21662ec7099a1962ecb495b1122a4588ab102334bf08b182156528a319a384548bf26c7387089b1962fc668e72346884d88d14a182748cd14e1666a83e99e2ac34c95067982334910cd2c47094216617e2842c8bb2dc2dcab0da2a43b8e70591c25685d9021665e87391a1ce4a9920b115a608d512e28c29ce91962a4b5)
(k 9 26 0x22ca316e2fc1425c8950992ac5b8a90ab27c2cc488cb1a2384b10a926c57c4b9926f86b9821c62ac14e2546d4b12e46b891132324549be26c6d8e11d65e85b96e284718db13e254df19e34c2fcb918217a33c609c21c6558b30e117227cc333c6488d1c63845c9610b735c4c87d106254588b317a758d11964e85e8b112e35c0ba6b8b91b61727596e15636c5c9be1be4684e88b28c65837ce31964f94a1c632421c5e8e3122254df1822ec678b919634433c5e8bb196244608a1192708658bf3ac6995a17a324548711863ac2f4e11663446587f11a0fe5c8db0eb21c4b8cf17e27cb50758b91ae3c8db1962443ac9b0cb2543ac1e48d1221d64d87590e1964f86f9122183ac9b11a2ac3ac930cb254670db2942fc6b8cb23c32c6d95a0ad29c30d75196708324708db19e2fcbab0e2b4a11c616e6885589519e224688b72643ac6b88d1b6264658448cf11a56c32cb91422c432cb30ab1724389f1866f8658cf3842fc6b8db15a478e358c0cf1b6ba96e30c568e11326346588d1a238c9d3342f46489519638c32ce10e327c558d30c917e23c518b52ea27c5588d196618658cd1525386684795a28c418953acc50e31861d630c628c918e2a4b30db1a630c950b324c3ac6d93632c24c6d89f2d427c508a516a314970cb2c45d86f9721622e4bf0b9196679aa093162264419ae18631d6d2ba14e1fc29c8d2d41c44c8b3196224af87d3142d4ad0d71562ec5197a11a6a830cb518a3545e8a30a72ac4c86a8c524431c6a90e16a5d85696218a598cb27c31427cd72742cc6b8b915628c588931b62b4538b518e4b86b8eb17217a6a95d12e2cc4e8ad1962ac9b09f1362ec6599a748e7)))
(br 118
(br 112
(k 6 20 0xb712e3a4cd0f62544888d132294132668e62045586693a22c19a4e89716e2ac569460991ec478b715a224488a539428cb51520af3a42a4b71692242ecab13232cc10609762a4cf)
(k 9 25 0xd72ac698659861a637c6b0ab23c31cd70cb18617ce90cb39cb10df1a638c738cb2343a86d8d309330c3c834ca939c39c678c324434c9b0b11a66b8cb2b432c6b81f4b12fc7393214a1f4b18699861a64e89b0d335c19c6d8771ae2dc679221ae548a318e5e82f4d30ab37c528bb16e234638cb17e578748748b134c658699b639c578e325c112294c31962b430ce31b618e26ce70df27c264658e32ac146698e919636caf12e1ae28c6599e5a86d8588d339c254df1d232c4c8651ae1d239c618d719636cb50a926c32caf0c733c8b06f96a2bc2a4488b11966389535434c30cb51762fc6d8cb0b533c32c588df176528488d319e5485a8cf3a432c7495e1be6a8d72842ee254718ab34c2ad5f11612232c9717e2ec244b99be2845a8811ce23c2cc748cb2bcc50e715218e5788d34433c658569761b40dd5f2c2196468a716e1962ec748a72845588f0d11962ec569ce19e32c6d91218a25c508cb102162568990a129c479a61a61a6528b50d32ac5b8c71aa32c9b0d32cc294738c716e548468e31ce344628d5196579822c61a26b8cb18a2fc5585d8cb284598bd0d714a244599320a126cc139436c23cb10d3294688991aa38c5d8588d118638c69893274314718d125c36c719661b63946192211230c598d126c5f8578db16639c6289b1763444c9421361a236caf17638c2ccd314a14a5084d8e329c34c9930423c6f8e31aa5a85d85d95e284284a51362f42ec9912217a4a8529261765a9d26685b89b102244548bd2d62fc25c34c9d1126f84493213a2245b8971622a47192611e30c5d88b12a368b516619a2bce906f93a166698951522d4718892b42fc4986696627c4d8b51222c4d50d32ac34c2ecaf0bb3a44f8a91c639c6a8e5304c9))
(br 116
(br 114
(k 8 21 0x334bb1862042bcb318e21c4e8c1324568598ad1463ac8313615e3aca909f1aa24c5e8ad08e58ca716219a17a628c119e24c548c31662c4bf0c313e2645f8a91d61963ac9b09b1d6538f21322c44589b15a344658910bf2a4264a72842fc668eb0c33245885f9421925d8cb2945f4b68cd17a2a45f8ad2e4186648c71963ac6684086494226c628eb1965782cc91136294508eb29c334638cb2fc8d0832b63546488b1c6244468a515a17e5886291217e5c84d9661c6354a717632cab)
(br 102
(k 7 21 0xfa678e10b9264688e30e317a5588d0bd2fc344b309b17e698558b331439c4b96a32c26c4a87f09933c21ce111a38c598d316a09933ca10ab1ce628cb2bc234c5595672e6628871a2468cf15659846852284448598ee134314bf0fa2645e8d50b31a24185a84e9a22eca51c632c9f)
(k 9 25 0x13e15e1265c8a10de6785092a36c29c5c87f314689a6578bd0d7294498568a522c24ce10d32fc2f45291a12e5c83e8d71a630c5f9361ce68835cdb2d238ca10d718638c2f4cf1a20da3449529c2fc5798a15e14a67895027986294a708d19e4f87197a19e35cb108d36c2bc538bf314648fe1a65585697b2ccc10c11aa0d529cbd0991aabc86d93627c36cad0bd324618d10bd0cf2bc5391a1a2598254af0d526c4996f14e3045c98a75857cad1aa2242b4a70d526429c950ab12e5ac389ce1822cc4689913e2b46b8d51c629cc30e708d2b46b87d0e229c6d8589aa2648b0448ab39c6d98a32c7098e19212a166628c31c2264c70c71662ac6195a13230cd706392a36c628af16639ca706498230c7092e14e314618bf3ac2cca50e718a698758d73443446a86094a4f8cb19e488608528d71fc31c7391617236cc51321424d8d51922f457817cd51ae33c5089f172758d11963846993a1c61a65789b1ae2e44b8d508b1aa6785c9ce1aa5385c97e18634ca50d33441d65789f186314688c91563547189d2f4709460a11c2638eb1a617e31cab0e12b438cc309526c30cd50c31ce3548d0d5294658bd1ae10e39c4d8d71565c86b8db1a6458708eb1961aa698659ce1ce608e31ae5386b8e734423421ceb1a62b44a8b10d32bc528c7196678234628af34c6d8d11ae384659261a62fc678c728ca90c10c11ceae8c30db0a735422cc71ae25c29c528671fc61ade14e18629ca10a339d5f16d2ba1fc34c9323431c608c51a6162738c31b64f829c9313e3ac508e111230c6d95a14e35cbd0b317a14e2f4d71c636c2b4e11461226a8d32bc6596a0bd1c22fcb38e714e2ccc112a38c518d50c130c648b50d51ce2fc4099f3262544e86a952384c71a232cbb)))
(br 114
(k 9 23 0x1464c8db0bb37c658e12944986512a3ac16e598bf1c235c659521d62bc5f8cb3541962fcc31b63845b8658e11864486b8e11b6468eb2f456c6a8eb19636c354658bf27436c9f14a1d65986a8cb28471889334c316e39c6589511e2fc5e88907097e32c619521c232cab0ab1524986a8ab17e39c9f06a95630c658619c6538468cb17e5980e46d11a2f45f85591223c4f8db1665d98218e0ca708df0e109937c48849abe22c5f8ab30c2ac1225f9265944487914236cd50c109928c4888f35c31c618791ae5e8558751121c47186f1661f44c99a3acb90911ce32c224d70db196508658e31b635cc10a517a39cb908b1931722245b98636c5086199a708608d727c7595a14e3ac6d8e317214e7386913a0d72e46d8eb1ce708950a1159176334b90d724c718e7264334b30b31ae5482847089914e6d8e31525b8608b72fc2cc2bcbf17a6f85b8bf0bf384669165885f8a91ce1865c8718bb2845982ccc719a27c990b91aa578718e723c39c718bf1863846687d22c384df0c32346599215a28c738d71662ac4d89317e32c758498cb1d6548498ad1ae27c4c8cb304cf0284c126c5f84c89d384658bd0e12241ec2dce11966184491e1c25882c47911232c6195617e26c418a119e2c4608ab19654873965186136408b10b72ac5488f17a5c87085c9422c44f8a911e2ac448cf1965185c8ab38c1c24e8cb15e2c45dcab0e32a437c9f122264409923acc50619c20992bc65166274678b70d72c453831c9b182738578b9186314548891621945394618631c598c1172498578a51ce33c58cb70cf184628598e123c35ca713a0b339c750b72c42646b8e124c830931460f6b28e716e33c35cad1e46587086b92615e5c9aa12639c5288f1ae37c5d8cf1823546591a16e354c49790b7264204b10f2244538890fa2945683c9821365d85b95232ca10af03d0a6254bb1ce30c468a90e729437c9f0992cc659923acd1)
(br 112
(k 9 29 0xc11d63542b4c50e628c2ec9909e354618e756c2b4a10f61ce32c9120432c6185c8c51ce2dc558591862642487d2ec6d06686587318660902ae8d305b97e2e4930d5224196284812741d66294e2c420c5645795a1b46b8870af1965d8609a61761962ec608c517e1622ec52af264c1dd8311a3c85088d34c18a14ccd1be20c990d70e65a44c8bf1aa314478da0ab5a4690771aa23c294a117635c5f8c50c644aca10e3345f92614a2345f86f92e0b926c6995b2b434c811611364c8528e723c224698b92741125694218213c4e8af1ae31493196b799e15a35c3ac6996256cb289d0d31d63b8c50b11063c8970c115a5d8578d321c34ca338c1766786a9be35c2e4ad1c615a6985896a13a2bc678b714e628568d51a64386f9421a6518cd196458678678ab2fc3f8d50a611634cb11362b434c8913a14235cb90a730c34c668b513a498679ce0b12b4c08b912e2743c8e730434c33cc109139c569c619e16e33ceb0b11066089113a628cb25426c658c532434c5c84386995a2e4588bf12a284cf1ae3542e45f89514a3546b8b730414e508e71561fcae8bb1be5a8cb1921be34c2dcc119235c65926548648e30b712a498224b72fc5889d1961125388d0a70b12fc718cb2ac2dc1ecdf1aa32c7190e0a7334698c11966184a8b71862c4538e32b425c5786b2ce1d458893192274718cb18626c75972314bd0bb15e2745489316a26c4a8cb0ad19635cd318628c38c618bb13659c5a89112a668c534437c588b715e2942c4568bd0732bc648e33342bc5b9a61a65385b8e317225c698a528c15e6f8d326437c528d32a4db)
(br 106
(k 9 26 0x698a90d3254508bb15e284469c61f4528c517229c5589b1a633c449822fc5a8c70e31822ec5f8cf196314639221c623cc913e2c4668d734c3c899152134638618d32745f8db0a921c3e8730bd2d4648598bb2c44589f14a0c32cc4f84f8c52c42cc9d16a1c652aca1765644a85897e2742fc8713e344264d70b913e628619925786b85495e4d85c95f12a1a6438cf15627c6d94e1ae1567187d0bf34c4889f08d36c648438d717a244449a249830ce31662c4488db0d73242acb91a2509be19a34c5385995e18a4e8d10df1a65486d9021b6ad8698cb224334c917e13e20cac889192344c1142176152314c11a632c669161a61a66d8c91a232c910910893045084a952294659560b936c6f8bb1963246b936738324af16635c628b11691ae4986890e30c304628b3162508b48d72a42446b9561ae5a821d930c52c44e85f1065386b8c918a468688b12f4658598c33342cc688c50d72a42acc919a32c950b31ce32c4b84499a196618589421825a86597a09329c9527ceb)
(br 104
(k 8 23 0xdb16e30c38cd319a27c38c469ae1ec448719620a738ca313a314304cf18e2645484984689916229c73089614329770d716a2f44c9c62a42d48f19e2b235c5689b1323346d0b10b12dc678a91765c86993a31cdf0e318636c37c9115a15e4d8951771b634c608cf1be1725386d2f436c5e8ad21c30ccd0db2cc29c2bcdb11238c678cd16a24c38c9f11e2346194617a29c6388d19a529d618e27c468911a635c718698af16a31c588bd1726f8759461be2f4628d72dc31cbb0eb2cc6199209f3ac27ca50c730c5d8d31621622ec488d337c5b89b0af16e31cc919a1926b942648a514e58c2dc912c22cc4d8eb0c931c6685b93257c438790fa0992342cc9b09b2946383599223c5394614e548c506993e35c29cb70d7294c10c72c416629c5288d28c6093a738cb)
(br 102
(k 7 18 0x7d36c5b9b65984999e16ab988d17a32c5085b93211a5885f8cb29c2c44698a18a619d60ad36c628bd14232c2c4c30509b62344a8a71964d86d9263241a66d8c51964f8618c9264df06993627c5d8d719613e32ca709f19630c628cf2c429c8d09523c649ce16e1d616e62858986324671ae304658e719e488e3)
(br 100
(k 8 19 0x18e568759826d8a316e2445a89511a2ec6189919634c3ac5698a2842bc588bb1522944884f9ae32c0be6d8c5152508b504491635c4d89115232c930c50c52dc588bb18e1426d90208917e6297a1b618a4f88d18e11a5e84e952284588c30c326c6995a0cb22c5d85d98e2d45286597a2b42ec892e4df0b713e16e6988d13a1d41d6498cb314508a517a08b2b4548b531c618498b716a2f4c138c38c23c15eb393614a7198e57c4a8528fa08f38ca908727c2944589f0ca224388cb36c2a423c5995a36c658c32343ac32cc10cb22c5c83e9862bcb10db26430438c8d2de244549611721ec4c87d14634ca118a2fce7)
(k 9 28 0x2ec518d31962542f4ad14212e29c34c659560bd2e46b8bf19e4c86595e1963e85c8e319657c891361c632c6b95215938c38cd716634c6593a1a61ae718cb19e1f4a50598cf0b938c34cab14e1c65d97a17e5289b13a568718af1362b4b514227cdf029c449be2cc37cb91461f4bd038c528bf2e4df34c4f8c716a32c679621c61a64a85b8cb224548a11be1be5d86f94e0cb19e5c8fe1a64e8658df21c32c830990bb37c2888711a308698cf1be568658d31c6528c70cf1c628c658bb1d431c678bb1964585d93e1be2cc4888b1062ac3e89f15232c6b86598e589ce0e714623c3c8831762fc678a52be1f44e8cb1162f4b915a6d85386f97e31c6983899e12a718cb0c717e33c4e8952b22f44189319617e31c6195a17e32ca906d97a32c619465886b8738cf254718db09d1961a625ccf18e5b86797a1b637ca70cf1b635c6395219631c679361ae2b46592617a518254d72ac2ac639865c86f8e71ae36c6584f9862b4b53ac7393e2945c87d12e2fc588af1162ec598ab16e30c488930479ce2fcc716a1ce4c88d1962f4678574578cb39c2446d98e1ce5bc20cb52dc2848d08723c31c9d07d2f430c5e89913a2a45d8a716e34c6592a1b66785781acc72345a8e7162569c626c1ae204cf16232c7185896a17e35c4e9b619e4986d95a0b735c538e71c61ce6986995a32c950cf26c558738b719e24c508699b630c6593e2cc38c6597a759820b138c4f88f16e31c6587199e1c65a89b17e2bc6189105488b0972445c9861c42e4cf13e2ec658db16e13232ca10c317234c598cb16a589be1be2c44097d0ba2fcae87189b1be32cc70db2d432cbb17d1964885485492225c5d8ea1765786597216a2a46d8bb1c62ac659321c632cc10ad234539ce12e2b44885e92a1024d85e90e23c2444a9660d32b48d0cf1c62cc38c6791e5b4498b92c42dca70bd0ab17a7197916221c478a716e30ca33acc5)))))))))),
(br 117
(br 109
(k 6 15 0xe912a12e6b8e73446b8e711233ca50a526c7686c9461525d86985b9d2324688931ae39c7693a1da618768d118627c5589b33428c669221d2638264a10ed065344509462fc28c9b15231cbd)
(br 101
(k 8 24 0x1aa39cb10d5224518970d631c5f86a95e1aa39c4a9921c631c931da1da5b8588df1da5085093238427c4a8af89728c7185892624422c6f8ed28425c991925e83e89512613e738891da284c107088957c5b8c715e2647688f1ce5943b96613a27cd90d51822c476986192748678b117e39c2649d19226c4484994e3a46188f0ee594598d516e12a29cd908b31c7696a0e373c384bb13e2845e88300d2647687d04fabe3b49b0d528c618769622d422cd704b9166386198239cad)
(k 9 28 0x5d8ad162254528c918222c5a89b17a38c2ecc51561a21a25e8e31c23245d8d92fc2f4b30d51d234471899186214598c128c344628d50b32ec649ce1d2314598bb1a20ab2f4748619b2324688619be38d750c51922f4344bf6ac314314b31560be718d11c23256305d9aa344e70599aa37c5f8d122c970689be17a2544186f9260c21d4bb1226a8688d528c2fcb105e98a648608c31d2354649321a2448619c636430c6c8b3384af05d9aa1aa5e8e716a1aa38c6f8d15b42f42ccd51ce37d7f0739b2384718df20c354738e3324344608d51be4a85a8d93a49f0b31762c45e8df0bf39c2d49f0d512a3a4629822244c86a8e91ce618749b217e146264bd18a2ec354af0bf30c599a238ca704a98a12e6a89d2de1924588f1523044c8c30593646f85b45698a37ce30c5284364718df14a26cbf1d22de354b32dc17a6f8c916e2646888f1d21c63244c8649362cc314b719c618648bd27c37c37c672c43245f8e309926c598b712a4587394a19238c7495e384c70b316e2bc3a4c70a71f42f8618c92fe26c6a88b1421743e8c70d525cc50c723c324e70e918255c4297e27cd30bb17e34420c9f2fe24c4a8618e11ce344a70d125c29cc507497e528498e90933144b96e1821a25e9462c429c5b89b14a2fc688c50b730c19c6292e186498b12cc7199a0af264478d91ce1b23046893a1ce5882fc9d20c39ca11261363445f97a0b72fc588bd2a4334274bf15e2c4738d11be17e5e94e19a162708589d22ec3a49315e2f46c92a19a2a44988b1462dc594c117a31c578b11c239ca50bf07b2dc738a32d4cf0e91be2145f86794627c314a711626424c519420d53146695604b274648cd18a254254a11aa34cb701f46f1124a85b99a2fcaf89f1ce5985b8bf1923346288f19e31ca50539ce594378cf13619e5b89918a22c508b31be608498629c62c44f89b1762647395a6b8ed)))
(br 115
(k 9 24 0xab1a228c678b91621c62acad17629c2ec7493a1765a8748559523b4718d12bc2b4c30b90ed30c749426688b0a90fe19219a5194e08b126649c62fc2fc5386f17a6a8749ae1c64c8718d725c4e86289f19a2f4548b11c65d82f4649c62b45d8539ae274c30891325c83b4b10a52645d88906531422c9f0c51162744f94e132294d719230ccb0ab13e2f46296a608608e3106314448a12ea5acb088f1862345983145491e1fc4e8750bf2da4f83996a13e4585896613e204ab15b152498973a417a608c31da22c598d114a384a32845e8e918228c488811da5ac28c4594a27458845956156304564a10f622c579863342acb52b438c0ea45992384688b515627c5f89326c1b44885f93a11a4f88f12e28c2d4ad08d2cc3b4628e116a5289b32c3a4548e119a57c4d8c317a2c4bb31c28c4c8a136c2d47183b4c1324678689261462246a87b1a2658548659a238cb906b1c62443d8d11da578278d11da4b8db0db26c344718db1da558678c922c2646885399232c6a96614a18233cc91b6638324c11561567689b1a22cc578991d211a668b527c26c678e31b6152458b311a5d8748c119a618608e91a26b9a61563843846498614e6d8b50ab1a229c52916244384930bd26c14a324a32bc3049709b1b629c9d13e18e5d86499e15a2a4508a71a2468648db18e5984b8689665645d860946122568678db22c3449b0d111a26ca508d2accb0bd1923846886893a244598649961c24d8db1763d8648a70c92e42ecc10c117c598db13632c850931822b4234c99461964d8689521966d8659563348f3941724f84c95e2fc34c9114e0c32e44e8cd2a42bc5c9463a42745a84e9624d82a4d518a4982f4e11322c4748a923c36c6985c98657c6a9421723847495a17a2e44d8d31b6384658e925c2f46a8bf16a36c658d32ac36c748e131c2ec6796717a31c668d31aa2846d8e9224df)
(br 113
(k 9 21 0xce7695e2e4618749ae1724583b45517a17a4897e15e5185e88b2ec2345e9921922bc5094a384c716218e2e4768d11c2354588a915e4b8a70b70db2bc748cf14e12e618659921864d85797a1da33c5791e12e2945e92619e2da638b92b425c468793143b4b08e91261365e8950bd30c568578db29436c990cf29c5c85198a508638a50930ee628a716e5f98213e32424d6907926c4a8b10b61bc488569722945786a8ad1626b8748db14a2c46289b1ae46858865aba26c468c50f627c970a71ae32c448ad0bd28c4a8b111a1aa5784698e0fe4b89318a509ca0a51722ec6b8c90b73145986598618a4d9ca3b45f95616e146648ad14e38414a5b8bd35c31ca10ad24c2dcd10b714a394ab0bd13224c538c91ae5f9b26b8bb1aa2641225597a1ae5088d0fa27caf8b11961965c84998e1322e45088f0ab2c44a89316e6186a8bd1162b4518a7196344344b911a364af0ad196172588bb1d217a558d91652442c4b72fc2bc508a91261d46a8ab1da394588d11463a4970c70a930c5d93611a679be5b8a313e31c728d506aabe2e45f94a16e4882e4852a4578468af18e35c728df22427c529a208d2dc6f98209f1626587290a1fc4695d17e628728d123c314368d71ca11a394b70a52bc394689be558528d51ca10a6292618a1725f8df1ca508508930931bc6888511e2bc354df13e3949506598a18a5189118226c478c93b4324768d533cd3)
(br 111
(br 106
(k 6 15 0xd10952fc344af13e089344699561a23b4a90bf1b62546b9761762ac5e8af1022a46894e648912ba3943f88912e27c538db1b2344a10689c2112558d31365885f8a90a92845e8af314384cf)
(k 9 24 0x5d8658bf3245e8c306d9923645e86989b3445a8498d1385610db3942fcd70cd1862f43d85f1a22844c8b13147491e17a2b4768cb07b196618618b72fc32cb11a214228c6b8d90af9925b848986186628d1584324db0c50c932c5f85f9a230c2fcdb5bc2b4658bd384748d32743f97e384ad8b50d116a658b11b63a432cbd15f3b45782f8ed1d2618729461a22fcbb0ed17629cd704d9a236c6b8cd1162bc5f96e1626986689d16b2f4384ad0a32c4334d30a32ec2fc6b95230c6d0cb18636430ced07d384364b70d128c3b4bf1763a42fc7495234c7b2acbd30cd91922bc6885f9c234c5645799612a3447695617e1c26c8d31a25385e8a71da548668d318632c8f0e11a23b4548d928c30c2ac539c25d8688a727c748ab8af17a2ac509ca0d12f4708c91862847496e1c2324618e92d42b25e88f196324668668c31a63a4b10c32641149f176629721a22dc364bd08135c3944089b3242dc569c21526d86c8bd1c236c728d327432c344b11923846b91e1624f85b8bd1c23944f8c916a5c8274bf17a2ec5c87d16232c2c4b51a63946d8d92ac749121da1da648c30619022c45e8ed19a264c51a217e70835cc316e3b4698d15dc16e508d117e3b4db0db1262bc6c8c31ae162364bd1a63447093a14217a648d918a26c518d132c30c658b71a62c4668d12ac1222fcd913e30c6287f1ca2c430cc90c528c394d319a344b91d24b85589f1161723a4688d911e428748d7284324364991622ac3a4a10ab20c3649f19c6d85098a0a11163444d86d1125688f13236c5a87b0a63b84d8ab16a4986d8b11166581848b15635c5d89f19236c0f88311e32ca30d919630c5d8751922d4bd0d70bf324748d10e9314344cb0c926c6d93a384c70cd1d238420cad18e2a45d88f1461b2648d31570b73349b16a0e13446486d8d11b2538e912a5784d8a71a636c749261d26186c86496a2e4cb05698632c648cd2f4cf))
(br 109
(k 8 24 0x3844b89313e3541422e4ae9da30cc10ed19a182369561d219a768cb19230c4d8bf16e2045e8e11a24587488b12e2f43d88f32657c5b8e155cab12e3144e89917e354478cb1a255c4489319e3849114e1d26c8628d51da142668990f61c259833ce92e46887096e698314cd0e1294558b91aa30c608cb14219e6c8334ed2f4a30e11da2cc538b098a35c284698d92fc688910cd1da3645e8d71125187686c9d23444c8d726c648c30ed27ca90cd0a119a19a5c8d11862cc4a8d33b4538bf19e17e7486c996324af05c89912a324518d719e7498e17e1d2538b91a235c5e8cd18a244598c311a20cbb0e11b216e5c8c10c32f44589319e1aa314478bd18233ca30e11824b8559221c24f85c976196234619120b93846b9521c2528af0d7156354528bb29c2ac668b917a29c528af176214b30d507f32c26cb70b928c2dc9719e14e5786093e07930489284e5)
(br 107
(k 8 21 0x768678d11962e43e89f0d92f42ac8b0d1156538498b914e25c5589d30c30c558cd1622f48d0c11962e4b33940b930c608cb142728b70cb3b4628cd0c316e3146695603e9ca5c8cf19a364488a518a498d528c608ad13a1824d8a709b2944a8709562f4459ca3644c8b70fe3144897604595a4289317a26c418a10fe1ca658d90e513660820c559ca4f8c51c2324c70b12ae394668c511a254608b734c5f83b4730b61e43f8608b1172124851161a64e85c8d130224c528b319616c971461422945c8c311e24c5b8993646a8ab05896f166274ed18611a4598e18222c5389d2b4e9)
(br 105
(k 8 17 0xfe16a4f8638c52bc478bf19a20419a548b51125946c88b354b7354b519a28c5886897e1265487b1561966294a19a17e5285f93618a2aca70a93548d0de334d516e162639610f618e3345291e1aa3f8b90c725c4d92a14a1422fc850d529c26c538d51dc354690d524c3548f0a127c29caf33ce90cf1aa344344b50b536433cb30cf1a24586792e2be4f8688e923423c5f8a51b22cc4f8b5254e10409d222c294a113614a588970e91624f87495657c4884c8b994e2945488f13e1424b8b108f1bc3a4558b312e4d8c73042c46398609323c4b88d1225643d88316618a5789b28c1d2498b1156244b085898a1563149f1461823f996768e5)
(br 103
(k 8 22 0x748d918218e6888313a142658769261caac8749321b2538419762c43b4458b51862f43d8b11a23a4608951765f8768b525c3a44588313a2f43f8c319613e254d90c12d45d8891a25c8768768c72e42c4e50c7344304d514e2fc9b0e90bf14e24c4d8cb1aa3945e8b5304598729a21da6394a1d21ca31c4c8930ba23c5e8c114e2b46c942354768b316a5181acd918232c518e90ed3944f8b491a2c4638bb0cb29412e7693618e5c8bf3241623244489312e748c10a11d22a46486496a12a589ca192358a7172364af04085f9322942cd5d09b17e5485796e748b514e364cd06695e5d43f8972f615e548670af2ec3c96305699a4e88b19227c4788d04b95a2ccac88312627c32ca70bb55c164890ad23c2ec99364e1)
(br 101
(k 8 22 0x4e9d25a89f12a1724e8911322cc4584c95a2dced1926c8c515e2ec5e87494e24c0a52d4e91863442246c95e067364528ad2ac1fc224af1565086a8a128c2849304a96a1d22aca718a30c5a4578c52be4699216e314618ab14a25412650850956314ad0ed0ce24cb30ab1862bc8911e488488c914a5e9ca1162d415f3b4d92744487b0e625c528c911e2ec748e1126244bf05398625c558ed14a1a45d8b90b53245888b15e3144f8bf3041325c89b14a25c5b8d10b7394518bb0d12842bc558c508b274488c1176588729260bb3a49f17a384c7)
(k 9 26 0x18207b2dcd10d11766a85b8cd15e5385b96618a5e8c90c11722046887315a192538bd30c2cc2dcc51121a261845992468a53942ec648ad1a216e28c498cd3142b4910a71aa4586292a19a468668c52bc2b45b9121a23546c9660ad23c5c8b308f2242bcb70ad2343640a2519ca2f49d0ad25419a5192e15a364d50b70b928c5e8d524cc30b71b24c86a8e527ce106a95656c408990de3045c8c91a238427ccd0e5029489136669b22e4508579c2324b70d919a394930c11262bc548b11b23449706c9ca2b4608c90bb3544088918a15b26c5d8e51121fc6885598a6682ace523424c6c8a52dc29ca10c91ca3546c8991c2579661ca324384b516e3542bcc511e2c44c986748748c918a304728d90d957c528708e927c2e4d1020ccd3a43a89114a3945a8b918a324689421aa4a8708c11b2558728548e91462644b8b698227c479b23546283a4a11b22a4d88519721b22f8c51266685c86099a384628a11325e96614a32426c6498222c244a915e384384294e91663046a99a19a364628c91a2384970cd1822bca30c11a23246a91a1d228c9d0648a50f66c88d12a182728e12acb70e51a216e6682a4af354394b91562d4c33b4284b089b18a15e558408ed172498893a44a8749661da6889114e6686f0e92dc458b50af2ec648c305086695e27c5a89b3b45b86f122304d50ad13616e354a10ee1da408768d51c45d8ab1a22344c8c112223cd917a0992bc2dc970cd5845c9631aa19a5a88f1221ec4d88b1662a4558c913e7097e17e1ca6484c866ad65ec3357908d1ca324b70fe0c9394c30b1192ae8c50b915a3348b0bb142234bf0bf2a42d2648c10c92bcb53a43949b0e53441b25b8e91861fc728b91161d2558ad09b2fc2fcd10d125c5a9da384c7)))))))))),
(br 118
(br 108
(k 7 24 0x648cd17a2946f8a93822349b12a2b45c8e719e1364f8678e729c708528a13a427c5c8e515a324930e728c33c33ca11d223c688a311a2545c8df14a31c739561ce5a8468b5152274388812b615624ca11a20c757c9915a5f85684798225c3049113e6981225c95618e7489f0ab2dc2e4970b711a2e49d0b93842ac528a316a4a82655d2b4cb)
(k 9 27 0x33c658748a52c44786597a1223a4ae98a1522d4950e319e30c658912ba0cb2ac719621524a88f28c32cb3061b0215225c51ac2644628549663023885099124453816ca12d424ccb162568658c515d16a5685694a29c518e31624c9a62745c8c90b198a38c548e90d70ad34cbd0c517a4c86d8e32d434c7491a1a62f45f9621022a49b0bf3542ac488d515e27c598bd15a314b904d95e2d45c89d1223a4c937c6895627c3986b15226c438991b658c264a109b12e284538b33a42b4284e92c62ac6d899146678d51a21465b82ac9f1462dc538489a62b4508a939c156658611523a44d8c51aa33c6d8b71e42848d0659ce5c8658689562d44b8c510e2a4468b31d2578df0678b71424b8b50a13546f8e7324c10b51d23542dc6195a1a64b85a94a2fc304569321222b4bd12616a294738c316e25c4896217e5c83387512a28c488b9344c70d31d230c4a95d1ae214718518618e31922e5715ac2e4264748b910238c7b58424c748648e31d22ccae9695c43e859893302164b18a51a618e4c8c913a0c512a578bd3a471902ad85d4671862a45196313a38c9107190a24c5e9b615e2cc548c31a636c194910d32946b8e714e31c718b926c31c578bd1522944f8b096e3a4d10d30e92ccb686492636c6186a94e39c628d12845644986894616e618c91a638cb10b713e39c7485b9a21364689113227434ca10d329c628b88811521426a8bd0f629cb30c51ce5c9826683d8c103d8e26495b142344658658a32bc2e4c3068996528584cb18230c648d12042f4508d11962bc910c32d428cb10578932e46486f98231c32cc30cb2cc284a52ace502d8af0e925c4099a19a3084bad22e44a8668e619a5487d1662443349d0fe394ae84e8a914a2645895a13e32cb289b19e19a2bcb70af2645c8b1304e1))
(br 116
(br 100
(k 7 22 0x2745b8af14e2842342d49d15e11a5685594e6385a8e715e33c4d98218e5d8a50b515e5e8638609762ccb084695e28c234a115a294cd022ce731c31c9d0c72bc568d71564782ccaf3142c46d10229cc69635bcbf857abe1e429c598a32342bc5d0a11f4344cf0399964b86592a2ac2349d0af3142341a4cb1563148f09933438cbd394304e1)
(br 112
(k 5 6 0x4e8a10cd34cbb3349d1a62ccaf0c509f39c4a8973042bca7)
(br 109
(k 5 9 0x6c8d51822cc34cb108d0b72746b8d5284658bd0d91a64d8548d917a28ca5)
(br 91
(k 6 20 0x2a8b517634ce714a0b523cd90b52546889b1560ab3647598a1b223c4c89b334364638cd2a427c6c8cd11e34c9d0b51a22c46692e19a3acb30af0b1284cf04d99a234658c5156284bd0bb38c3acbf)
(br 82
(k 6 13 0x59ada658c51322f4669651ce17619a5988f1466786685e9b232c30cbb1ca3449f1c616a3acd70a91862ec758cd18a332688e31aa35c5197e0d1176728e71aa2cc32ce31ae3ac6786a8eb2fca7)
(br 83
(k 6 15 0xe70ea1f4e730430c738af35c468bf18e39435c739b212a364ab0c726439c6c8e31ae244678bf2b431c5f8b31422b4739aa0c33646b8cf1a25e8608d918e34c4189115a554b5)
(br 74
(k 6 13 0x2ac39c679365a8971ce394b10f20d639c8d0b51823146696615e364bd1a21662f4618c53542d4e306c95e28c558d31aa33c689ae1562d4b28791ae31c738bb13a2f4cb)
(br 101
(k 6 15 0x5784789d1ce5486396218a3ac728d9234598bb142b39711b230c728bb0ea57c4887d1622a4b50b53445f8bd)
(br 65
(k 8 18 0xc31aa2fc4f8689321b26b8594bf0ad3545886a9861ce5586a93618a4c8d70e538c5aafa0de3ac6689b12e2645187313a6786a8c50d12fc668cf1861666384c96a1aa548e35ac30c5f86999e2a4598579ca2acaf1a630430cad0d51ca638588921823a85896a15a2bc6794217e35ca90e42c44d8b30c7264c50ab3642bc639c61561ce6a89f0b535c27c4e966364678568b317e4c8de17e2cc6085999a19a7285f8b21ca718608b12bc34cd70e52ac6c8baac8558579822b42bcb10e72a4338690c52cc304588a91a6518609ae19a26c698e51a235ca109d1aa4b85f8628d32b4991b24083649b15e38c618ab17e2b4bd)
(br 56
(k 8 18 0x3a8738c319e26463ad61ce264cd1b22d66a8578f61c6364ab0a315e15e5598a1aa35ca90578e51ce3544f8cf5ac3d96201f99a304558d90d935c2acc55ac5a97a03931c31c629a61325a84c99a19a5e85e9b233d59364d739c6a8ab186114718af97a33c1325784589d2ac4786693613669b2213e2ac910d51ae5483548f19e2646886a97e1566b8e30c12cc2f41acd516635c718cf156cb8718b331d6d04d97a314718bf1a235c344b356c264394c11aa3642fcd109f1146685597a33c2fca92144e8e715e1666284511e36430cab19a2a43346b97ab68578bb15235c5e8ab56d8f0b317e38c2d4d512223c334bd1ae33d7d08f1ae38c4d8bf16616a688cf5646f0e31363045e8bc89b1a64e85e8e31aa33c4d91a1b2518698c5322588b31ae1ca3146a8d7166688688c51c635c598ab26481)
(k 9 23 0xc31aa3342fc468c498638d6b0ad16a334608ea11a304690cf1861d66a8720ba27cd10d72ac35c6a8d12645f4558a12f417e7289d19a2a45e86b9b25545a866932ac85c4b317e35c35cbe97a2fad08b591a38c5f4638e328423c2acd51662fc6b8184c738d8f0a116635c5f8990b538c2ac508fa6842a44c8a121c5108d156264d10cd0e32d4688d50c7264548bd1b2ac8be99713a264ac99e378678ad09d3445e8cd1a617a548759aa19a34c6b8ab1a24c9021c64886a8c3162186718d117a26438c6188d152344bf0d11ce5982fd592442fc174729621b26a83989b0f61fcc797a2ec5584d8d539c2f49916b19e334b30e538c30c558e519a2fc394d11b215e698558b3265590991ce30cb386791a35439cbd17e1422fc6991e244558639c6378cf354618af17e394688ab0861ce2f46a8d60d12fc4f04d99e298668e523c2fc6a90e17a4c8628e72cc6c8729761aa719021d86c8d11a66bab60c52fc588af15a2644e84c9ce18e4785799a15e34c9b0b118e394b28bd25c488688c116f2c42c4cf1ae2d4364bd12238d6b0bf1ae3446788f0c738c334bd1bc1aa698e51c617e6886689d26c2b5550cd264628d916a19a5eab215e2b42bc9f0a11cc4e89b0e538c2fc610e326427c4d8ea15e5e85e9ae17a2c497204314608eb1b22f4ab0cd13263c408c712221c7197618611a4d87297e35431c26cd31865886386194213a578730af2fc5d8739c61b24b9021ce558738d91ca5e8609ae0af26c4b8bf1c635c55932ad82ec5589917e1dc4b90215a2ac5f9aa10233cd718f38c3646686c9025e8a31221362f46a8bf0ad38c2bc5e98a1aa5a82b56325c334c11ae176688a30bd2ac27c915f426426cd517e35c28ccf0cd2f471ad6182284478ad2fe59c394bf09d354428d70cd264364bd1222d5595b45f)))))))))))
(br 114
(br 104
(k 7 18 0x4985c97630437c33cbb2bc35ca92bc5c85c9623045488f0fa354a30af24431ca516a17223c1c2639622ec548cf1ae39c5a9161ae39c5294e0b928c468c717635c5a8690ea304b303a8490de17c4a9ce2bccb0cb364668eb)
(k 9 23 0x7089516a36c2ece70b51866b8648db1ce3e8498bf0c32f44f9661ae3845f97219e6285f8e71d653982274af30cb91d62ec30cbd1162a4738a70bd13e29c4e9b62d435ce30e114e35c7199a17a6c8598e314e234c70c317a38cc50d71626795a17a5dc7389517e14a25c498bf1562cc4e91a0922bc4b8559b213abe8db17a38c7598615a2ac6b8b30d912e618618c927458c5a92636c2ece71d65386d86b97a324324ab15e11a5283f97e3647d0db0af17a25c538c115a618569ce3ac2d4318fa4882b4e714a1ce4e8619b624c5f8a10932f46b9521522443495f0c32545086494a2ec30c630ea36c2cce722c2044e8649c62f4548e71826286d85994e314c732c35c558cb2d6182334e70c1324324c717e15a5c82a4ad27c32c738c71c6628528d71ce678638c519639c598b91923346791615a39c6d8cd3848f05894e324324e71521ae5f86498a1ce314b90e71925282fcd90ab32c6b8c51761ae608af15a1ae5c8539b631cc30a11561426b8a718e39c658c51c63e8d186b95229c1f4539b231c30cc916219e30cc5234759460c32f42ccdb15a2bc638d90c3324304b10c331432ce70a3186324608c518e5c8568c51b63646b91e1762cc568b51b22e46b8db0cb39c9d0db07b284738c90cb2d46c8c729466861858966214378c11b6314cf1d617633461893192214608950c127c759c21ae2e4758c338c990d704f97a2e4568bf57432c4f8bf1d6b582fc9313e7085f96a1ae468324cb1d638c6d94e1ae548648498bf29c298610de2544b88f1c222c718459721d42346596a1ae5485493e3acab08733cd50cb1ce36c568990bd3842cc718bf1ae354679521b62f45789d14639c708971aa5085f8bd2e42e49f0cb15e2fc5c99217a354508e710e36c648ad2c4176648b9314df))
(br 112
(k 9 21 0x2b42cc7196e12225cbd0ad23432ca71322544d8568bd0f60c2528993542c4d70cf1863545e90a698528d517a1721a66a8a118a39cad36432c294c916e3646a8a10bf1a22ecbd0c92642ec6c8bd2b4344678d916e2f43d8a52e424c508bd172598458b90fe244528bb1a61ce4d85d93e2dcb137c33c2fcdf0cb1866a8c90b70fe354c50d918a30c5d8d32b43546791a758364cb19e35c618e31a63ac2b4558bd3541be5e8cf24435c7598a0ad37c698d117236cb30d32ec2e45687f2ba2ece7274196698bd1b21b21ec568db1626f83646d9be468698df1b24a84a8bb19e2f4bf0871a6689b234c6f8a519e1964a95710a14e5885e9361be5c86f8fe1165584f93a344d50df176738d72a42fc6886f99e2946b8e72ba29c3f89116e30c344cb0df1964e85c854881166214d319635c458bf1c62f45395a16e1d6618b317e2746598a364af0932ae2ecb38910ea1ae4287d1be1527386789715e568678d71ce6c8738d7126588b305f99e39c6b8b912e30c59cb31b26a839cd717225c4a8ab1d637c6a8b327427c5d8df09b2dc738cb2f42ec5b8cf1721262ecbf13a2cc2ccad0b30bf24c35cb9162364af17d13e2bccb314c10bd1b63645485494e1526a8588d9264ad86a93a19e528811c615e0ee538d91b6274618c11d635436c9716238cad0db17a17a6a88111a274718a515214e1d4b28d92b42f4c125433c618991be3545f86794e3aca109d19e18624cb70f2284588a515e57c3e98a344cd)
(br 108
(k 9 31 0x334548c514a2346b8528eb2ac2fc6b8b72843accf0e31422ac628d71b455475972196618678e32542fc38cb7186314368bb1562546799219e35c6d94e568a52da57c2d8bb18a31c4887f1363445085f8ab192192244a5142254df0b71922846288518e2ec4a9c60fe37c668c723432cc30e30db2b4628b90cb2ac618e61be6b88f2dc718d51be24c5c8528b926c6586595615a2fcbb13e31c2fc6f89f18e3e86690217631cbd0c71c62fc658ab1cc2e46a8718a52dc3e8c719617e4d89f1fc2f48f0b719623c5e8c70e61fcc30df35c430c717a33c478669d65386b8d525d630e31d62643ac718d52842dc5d92615a3d88317a1764d8cb0eb25415a7593e1ae548418eb2e42dc32c4d8db37ca50508ad31c5f8509c627c678b906696e20c468a118a354679d61966bb0e0cb3aca70bf19a3146a8c719e1cc2dc5c8a115a6f84d8eb38c4787197a1966bac618a31c4f8cf16e354a30cd14a314c319c32c5c8a117630c5f8db1a233c6b8bd09f19235c2dca50b92b42fcab0bd23c324cb136284df0df1ae294538d538c669161aa15a758cb0bf38c6b8c90bf2346384f97613e234450a120c5e83ac7196e2ec618c729431c6f92a16e3546d8bd1c64b85c8d718631c5085b9c64d84b8bd17622c3ac9f0ca254710b71422945d8b924c3accf1a20911366f8d10ad36c658eb12a25c468c518631c4f8cf2ac33c718ad29c2f48f1e429414a5b8bf18a2e4618cb1ae36d632d40a738cc90b71b6354aa89b2fc438cd14a0bf2dc2dcc919616e6a86498a7587192e11a38c508a91aa32c6289537c3acb90df09b2dc6d97a1d66783acbf196314668a53443144f8cf17226cd70cb1aa25c478a71ae33c5e89530c9d0489c635c6a8950d55b4468bd19e27c568db34c608e7)
(br 106
(k 8 21 0x1c62e45488f14e294569a62d44c89d1422c4648d719a344638e3274598699622d433d6515231c2d8a511612a3346b8588bf2e43c89114a2a436cb518e428598b919e31c438ee1524d8c90b31a22a4648d324c2c4688db18a324a10b916636c9f37c6085c8a9029cdb2e45287d11632cd315a11a5b8c919a1a229cb18b91a625464879304e70b10df1861265493e152368cb2a46995f1561843e8c91322946195a0e71bc6f8ad142628b38df1561f4af8a513226c628b331c2b44f8639522cc7f0c712a27c548b32342ac4b9551262cc5486393e1663148b1821264a89957421c599a218a30c658b70de26c32cc914a2445a8991a234c9d0b7334254668b104e9664f8ba9563444c8c729ceb)
(br 104
(k 8 22 0x6384a9a611e578911323344387939c20cab15235c7582dc579a63ac6b8bd132192639c63146787d0af16a2fc6d8b71422f44a85b8cf132718be8e319e4786795219219a4d8a911e5885d8a916227cb92de6b9672b21ae7189b1521165f8b10b557422c7f09557c4c8cf0fa27cab0b11c616a6498e6f834c528cd39c558bf18e2c4648c519e2ec294648c519e29caf8ab3ac2d43e8c714e33c20cdf12218a4a8c91b6719460ab19e1026488d13e264478db37c528539ce2cc37ca91a64e8678bd0eb27409359ca711e1f429cbd39c39cd70eb36c468df18e6082ac34c9f0ae1565a88d1261dc718db1921725e9be2cc27c34d5f0fe23c3047d12a2642546f11a738698c716a5084e8d3294cb)
(br 102
(k 7 18 0x678a30d72a44786097a18228c9f0b92c430cc70d717a29c4e8c72ec6282a4a32440c64c8b718e1e4628d726ce71b62fc528598569921b6508d31321665c85997a06d2ba2345e8b92cc648e72c436c9717e0a12cca937c2b436cc10b91925b86296a19e4c84192a30c55c5097e17239c4a8a516e30ca70a511a2c42dcdb18235c5f83e9462d453966758e3)
(br 100
(k 8 20 0xb731cad14657c528bd0fa718b317e314578cb19e35c2f46d8b398e204678628a515e5d8678bb26417a5086299e36c5d8c724c33c6593a17e2ecb70be98a5e4b096517e2ec678c71b64d8628bd16233c910cb1361b4578db19e2c45d8b918e2dc9f37c4a8c10df16a31c6d8a51561b63886d8fa26437cbb0db1be4d86b8578519266f8913142b4658af23436cb33ac1967198609f32c5b95911a28c508568c308d15e5b85b94616e5a89b0b727cc71320cb2c4c119e12a5385b8c12f4e7)
(br 98
(k 7 19 0x528e31a60d338c6099e35c1426b89315e146214aa8871266f8d312e0a326ccf0cf2442dcb30cf30c1262ccb71ae37c6092a1822b4718c32c4eb0a517232c558cf18635c608719a64c85d8549965596a658a514258cb10a938c27cb90719621c650aae13e2947587915e35c9d0a91c62e45591e1be4c8588639c62e4759661261666f8d719e4882ec658a137c9b18615a2bc8d39c1ce34c5c8970911722bcb30b1254349be1767197a18e284bf)
(k 9 27 0x2b4172638951562dc5788f38c38cb312625cbd14626c408a937c5d838c952ee1f4b58a3554528932be25c4d89f0b918e559be2bc5b99614a5082ac7197a5a82ac658951462645089f16e26c499be294568b534c6186f8a91422c4cf0718bf19e2341426f9662744f8af14e25c5c87d1365e8c314632c2b4d31622d4479ae15a6d85a8db0b31960ee529760c732c548a51c6488294bb1562cc6d8a92546b8598e31b6294ad0df1a631cac8a50fa36c6b9261a632c528ea1a638c618d71b631c6f91e19631c6d8c31ae33c9b0b715a5386f9061c633c638a11b64589f0b70c71b66f88315a588568d31222a42ac679be27436c6396e1be388618599a636c5487123c4f834cdb1625c89b14e5e9ce1ce2cc418a30cb2ec718a515a36c2e66f98e35c678659a614236c678e715a3f8738a329c39c6598613639c57926196196738df18e18e618a719e4c819ccf12a36c638cb0cb30c36cad0cb2cc33c568d71c636c8b2d430c658cf2740b332c6f8d719e5885f96e294698ad13a5482a469ae22e2718359b619638d830e75e4294cf2be2ac2dc6794e1b65186f96219629cd70771961767389d15e1c636c8b0db33c6f93215e37c658a31f4b93ac19608129ca91ae2d432c6b92a1522ac6197a2bc28cac8ad14263827ca717a478134bb1a64c8658b51322545e88f0c72b46b8b72c4e713623467827c29cd72c4618569a61ae2a49d15636c35ccf0e71961b65f8991862ac850b12bc1d4b70a71624986791a1965986b8e715a36cb509d1964d9d637cc1))))))))))),
(br 113
(br 115
(k 6 18 0x274e9196768c50e2568c913e2f47098e2545d8a914e1d24b8a3020cc3274638bb14e14e438568a724c2c49712217e574b50419c2578568bf0f62bc5e8c323c31c24ccb093384a33043245d8ad2b638453936196698ab)
(br 109
(k 5 12 0x2b4c71921ca618638af25c5582bcad1ae5d8579821822b46a93a1825186c8c12fc678ed)
(br 103
(k 6 13 0x27c538a911a25c6b8c315617a3a4708d11822a4af0d72cc6983aca315e30c4b89912a5a8658e11662acbf0af08d18625c708bf304518ab16634cb1)
(br 97
(k 7 20 0x559be264499771ae3145f89712a26c4f8a50a513e26c4b85c9262ec27c990852ace515f3ac37c7498e17a4e84b96a1722ec548b53543245d8d530437c7285e8d112e3c9750bd2ec7587295617a749530a91a24f84a96231c5f823c951d25a85a8cb224af)
(k 9 24 0x649d22f470826c4b35414a258bd2bc29c578e104e468649960b5324970a71ca588d30ad1762bcd70e9264b314626c478599ca3546586392e14a6985688f2ec354a71221a22f4af1622b85e89937c34c6484b3b43a45e867112196648648af16229cb912a1725d8659320c73445396a15e32ceb0bb3147085e8e935c14e5c8a916a698c61be2bc658a72fc35411a6a95e11a5a86a9223a41226b8771d2176628b52f42fca30e123c354569021d218e5c8b5146344758d51c24c8688689ae18e5c8c51d25285d8bf27437c518d534c35c5f9921a6354649da1ca2cc5d8c916a35c578d125c1ca5f8c512e2d46887095e588de0cb2fc2645289535c294e50bd2e41ae648e112a2cca71570b932c970ad0e12f48f09535435c6a9a20d12c45e8d537c1a6ab84b996768658e51aa1964b88f1ae748f61b21ae528b11363842f46f8c70bf364608a7162384ad0e125c37c5f8378cb2f432c5e9622a4538e12e437c2c47095a258aa8c1354394609d21c2518729570d72f45f8cb31431c7088d34432c578a53b4314598b90e5294294910bf29c518659da10a548d10cb31cd30d717e29c3b89b18e24432cd30ad2a476992438748c711215e354b90d5254324469ca12a5f8578bf35c3446b8e12f43546b8b91ca3255d0e51aa254cb0bd1a22946a8e937c2fc5c93a1be2d46b8d919213237c5a97e568569da1b23ac5c8b11821824b8ed1a61a66598a4985c84b98e19631c6c95e3443a49114e1be4d8a311e0ad2f46889735c25cbb0bb38425c538c71723646b9d60ad31c7299216226c28ca514e2346f8d71ca23c638bb34c364758e116225c658ed1762445c8e52fc9f05d9be166394d71c21f4588970d72645c82b4171d26a86b94a15e3ac6c9a21462fc5893a1765a8ed0d10e52e45989f176364d30a717e3b4728b917625c7499210a27c768bd1262cc5f8d914a25c21cd5314ab)))))
(br 117
(br 103
(k 8 28 0x16e2d4528338892e4e10f639c6388d15e314608b50b92aa5e83a8d929c2e4a51da4a88f13614e182528ed1362f4db03c9be32c830708a71366f8992aa16a2bccb1b6ac81067397a14e26ca998a23c658629823645b8c30c534c558ed28c16e4a8cb2a426c538c511e2a45295311218a608a31a631c4b96214213a548ab09d2dc538971463b4654284950ed32cb50cb2f43b49b0b723c344e72fc2d43845385732c6d8ab13628c578659ce25c468c70cb37c7693e0ee29c58c5492e224285530d1172ac95d12617a4d84b93211e26c9d2aa21c6385296e17a579d2146314448791da304255630e621caa89d1d218a2d4a510624c2fcd912e6b8cd)
(br 118
(k 0 0 0x0)
(br 109
(k 7 16 0x1525f8af16e254538e70c135c2645c98e2b5652b223c4d88714e35c738df18e528638e71be26c7f0d71be31c5392611a1ce4d8468e929c4c8a11a61cc498a918e2fcbd08517a39c508a51631924d85b8bf2b4498d31724e8cd)
(k 9 25 0x2acdf1923342dc6b8e717a334648649be2e4708508cb23c21cc327423c738d70d5284324b916a1664686a92e05f354529863845b8cd3141ae3a4c18bd9922f454ce10d51c2304b30d5254618b9314af0c51ae3345e8ad156658b32c22d6aa86691e09d1fcc52a618a56866ab61024d85695625c5196e0b735c658a30f216e568bd1065f85b97239cd90a10254bf1ceae97a2cc479a617e2b4598df17a364708b9146314304d50c50cb2546c95e19239c748d525c354d319a5885f8658a11d2192738b12cc2c45f0fa1523d8738b11d24d85592e2bc2ccc317215e15e6b8e713a09537c6990a1465686a9422d4708a90af1424b8c331431425cd50c32fc6b8e7364669121962dc708658c318239cb319234c39cc50952bc2bc6989535c2dc568971aa39cd90c937c14632cdf2f4669260599c22dc3a4d5152628c117e39c2fcdf0b10b52dc4785e9d239ccb09319639cd30b30cb3644b8ab16a26cd719a5385385889d3542a4e71a617e304d70d51ae5a8274cb1aa34c7d0d72842c4970cb30c2a4ab0e11ae3248d0709aa234558c31ce6c8a315e12629c508ad1b2304578e91ce324bd0c91626f86f8c91b25c8cd27c2f4748a107516a2c8738af1d2384c90e117a348708c9254384b30c91aa2f499073992528c30c91d25c8568739be132658b31a63a46486997e1ce5789f2be3543246196a384b10d31622cc5a8b71d22e47098a16e2c42c4a51921923a4990c91aa4f87395e1ce32c6f92a1925c8e10c92ac2bc9b0e12fc890cb17a2bc5c94e1d2196588b519229c6185a8c927c5c8c889f1725786297a4998e0c937c4e8b393e39c608a916a1ce5986f9aa07512a5f9321be5686a8df23c2aa6a94a2e430428cbd1262a4468b50bd2cc3a4d511e1a6528b929c6184a8538952fc5683f98654c4489319227c6c95e1be3546198e334d1))))
(br 115
(br 109
(k 6 11 0x354488a10810e22841765b9125e8488a71562846198a34432ca915e15214663889294618c716e32c49897394768d52b42b4c9)
(br 100
(k 8 20 0x1623845a8c31ca30428c599a632c3a4728d329c1bc7692618e4f8288a72c25a4234b318234cb70b718229c730d115227c3d8e51825782bcb31622443b8a71423b43049f06d2542843b4c12b45e91216632c728ed17a3a4688698cb2543045e8e929c4f8a108d30c6292e17a31c498891862bc34ca70892d46294a1ca31c4f8659a6166518ad0d31cab086994216a748729c2112394bd18a4782dc568ae2b6578a51861da698cb18a29c9b0659ca5f8cd)
(k 9 25 0x31c33472875344584688f225418e688e519a498668df1ca1a24986baa61a4ab01e96a658bb06919a344344bc8f22d20e6529960bf2ac658c51762b4669261a21ae5385697a31c669d218e34431cbf17a29c668d71aa518df3042f44e86916a3a42f4bb15a1e46f8cb1aa4d8748bd10259831c5e94a1265a8970c72ae214950e226c569a60931664e8df0c5394304af0e92b4304a30c51ca5a9c21d235c5b8610d22046289311a3b4304a51962fc5989b1a6618658498cb1d229c5b86f956354c1136196354a30cb2d431cc309512629c3a4ad13e26c18ea98b52942b4d534c668e50b70a3304668af18e2542ac6b92619a4d86393a33c31cb31c2394d12241821826297631ca98732d22fc9d2b626c568a70d5254cb1461be384b30bb1822cce90d53b41563f8930b7196568d51762cc748ed34c1d26389b1c2578cf09519e314528ab3942f45a84e8a71d224cc10af2cc1acc70c12fc7088d0c726c21ced1ca33cd119a4885586885daa6608ad0609aa4188116b28c4d86f9c217a2b44d8cf19a2d45d9d21ca304bf0bb3b437c608c519a35c768bf30c384688bb1da598558c315914a33c7289f12a5e88d12e2cc1ca6f97615a7685d94e699420e52345f8a115621c5e8af13e35c708d11aa3b44e8970a71aa35c314cb0cb17e4e85591e30c5e8ed304294658ed0d52cc558c317a698628cb1ae34c468b51da30c59976334a90c519e3545a4c10b218270815a638d518a559122dc4689d1a20c122426d691425d86786a91211218d530832c6b489d0a718a3988d32c32c5d88d0aa214578658ab31c304970c71824e8cd04195a72ab218a2d45e8d51a233c658a5136748658e519a3a4a90cb18e2ac748971a22bc538d51762b4728cd24c31c32cc514e394688a92cc2f44b8e916e1664e831c953044989b1962ec678cd18a12a578a930cb1)))
(br 111
(br 97
(k 7 17 0x4c98a13a264a30992fc1024c9661324a8b88429322744f8cf12a2ecb90b313a1d440961176334bd0d917a2646b956192364af0c90852e45e8af19a36c5595a0b3364254bd1922ec2f49d1320d438b162ec599721665686c95636c668cf2449711e172628cd19226c3249d0c532c2f832c9d3b45682f8c5196234669661da558bb0c931cb10b907b3146c87693a2ac27cd5126122598c70b31724b85c97a0bd24c5d9ae1562ccad1b6508e9)
(br 107
(k 7 16 0x17a1b24e85697e29c1224e96e12e324af1aa192384c70c71da2dc6a94613e2fc8f0d3122264668e12ac146488a129457c508e51da2f4448ab1aa54cb30e512207b5845597a14a6295510e2544c87515a5589310a26cb08c73445b8569c2354bb0509123245789b12a234768e10a118a334418a31b25285393e658e9)
(br 87
(k 7 21 0xbd5644f8a72e42e4518a73246789512e12a558559aa0c934470926196768d90d11923149b0c913252870966192294db09f19e3546d8b71b24686d8d91a25683b4cb1461922ecdb0c9344708ab0d1354598d928424c2f4ab0b93444d8c51aa1565d8ed0731726482e4d11da4c8cb1b215a6d8709665f8e9)
(br 116
(k 0 0 0x0)
(br 80
(k 7 20 0x5897a518bb0b1324a52ec4697a1e47289119a6586593e067324a71b217a2c4669a2192568498a312e29c568b938418a648e11a24d85e8b914e558498cd2cc3345c8c53543642c4bb172354558b30bb2b429c5992215a4d9da0c514e2acbb19a32cdb)
(br 77
(k 5 7 0x1c2364658628cb34c54c2fcdb18a648768cb1b24f85b8771b2688cd)
(br 70
(k 6 12 0x3846585b86893a5f87098e13a488ad9a62cc678d50d25d8e10d32f46c85e99627c5b8b31aa5c8648b91b2528cd)
(br 67
(k 7 15 0x2c4354a707b324518589a60952ec5b8d91960e5384a31da5c85f8b91c26385d99e3342e4668e127c564498bb19a568b08c519636c6986d97e2644f8d115a354588cd25c4897a15c5186c9c23944f85e96217a5d8ed0933546d8cd18e34cab)
(k 9 23 0x4e8b71622645684f85b93a2b44089909d384b5aa614632c4e86715a2ec4c89f2e42fc204b9132344970e12c217a5c89129c384c704f98a2643b8c710629c568b92c218a6d8bb2946698a33c3e8cd14a2c45b8ed1aa12a2444e8a3384364990a71562dc6a89919e364d118e0b91a2314bd1c2364c90d917e34c364e116633d57059ac22c4558cf0a719e2fce11021a6384d121431c528ab1da28c334ad1026d8118d51c233c638d127c3545e8c50ed294668b324c33c5984a97231ccb58c1723b43143855b2cc2ac7f0992fc3b4629121aa388810cd33caa8d1364364364bf19a3246397723c1a65f8b31c217e5dcb595633c6897a1a215cad0cf1a62c4708db1a217e568bb98e3b8bb8772ec1c2344bd1b633c518ad13e538528cd192166768c50e236c7084f9a21c234c598d91025545595a14a384bb0e114a334a721417e4b8d519e2cc6386494a2ac708cd24c4b0d50cd2c44085c92217a2fcd117617628ca50c917e538588e119a4c85c8cd33c29cdb0264b914aac8db19a2fc950bd17e3246695a14a254628ad0912fc598cd24c2e47085e8d53146d8ad1623449705f8ce31c668571661b233c5e9221b2418db05f9265d85f95a2c4ab17c2b4628bd0d129c5286d99633c344b70bb1925c8b319a16629c4984993223c5b8d10cf27c658db34c3b4698bd0db294708cd0c5204314cb0c52642f4b1166344970cf10a364528cd19232c6d86598e1762b4930b91923849f0cd1a65b8de1c22cc568c509923c2ec950d92c23846a87125c3846a94e34434c9d0629b24f852996418598d51a2334528688d519a5c8b70b93b4728569b65585e84a9c234c4e8cb0e124c6c86b1b62ae6486d8ee1625b85c8b71b6384970b7156728c50c523c25cb32fc73)))))))))
(br 109
(k 8 29 0x1d25e8c51aa384678931922fcd915e294a118a1da5c8bf1ae23c4189113a27c3b4a315254c4a8ad17a24c33c578bd2a62246b9d21da2ac990ed32c64982334294508d118a0a5284669da2e46a8d70769422e46490621c5f9760e92e4548d717a32433ce112e2fc3849d0e92ec768af1a2354a70e91ae2bc4387316e56c5f89b1c26381727494e56c4c88f10625c4f8bb16e2a45f8c71c23b45e87692a324668d134c34cc305c9362b4578569863346043d8892a67086b8c525c30c4d94a1ae548950a51ae558628cd0af33c5e8a5176508668cb17a15e6786296e18a5d8a92343146a8a517a284548bb29ce5)
(br 107
(k 8 22 0x1b20af3545697630464828ce51b225c678569762542ec60860ab24d85d9263225b4498cf2bc2b4a73842bcb70ad176284649da0e5176708ed16e2645e956132394b305295a2dc31ced30c3647084f9821ca468c70c12cc3b4628e118627c6095a15a23c4f8c31c23b4609421ca4986c99204494224c619ca574ac8950fe20cb189f18e3046497a2dc6699615a2f45a8a71561fc4384994615a384688e51b22f43f88755c598cd0c91c2658728599da3244789f186314558bf19a4c8b734c364538a1146354438c90ea2cc5a84095e29c4097a28c4385e94213eb387511a244284684a7294c10a11223046498e18e2845e89b15e5685a8911b24786c92626417a5a8d927413a5296e10a2645689734c31c4e8af2ace9)
(br 105
(k 8 19 0x2dcd515a2b623c4693e21c668e505892e2945a8a111a18a438e519a11e1fc468b915657c728cd2dce932c688ad0a52d42dcab1362c44b8749aa3242d4e1097254598e519a53849874996284618b312a2f4688c91363947098e1c20b3384b10d629c668d118a20c4b8bb186364bf06a9d2394668508b3294618668e11ca4d8235572a6284668d92e45a8ab17a314cf15b089186478cf04995a27c628a91624b8678ad29c4886583298a30c478cf0cb2d41fc4f92218a4389b152334a50a50bb23c9915b11e518294ad0cb314679662be2cc478a32ac28c2ccad25424c2b4cb31ced)
(br 103
(k 7 19 0x1962d4529a22d45d8d9126508c51561865f82a4b517e2ac589661aa32c5890e7280d5254b31566c8b113e0abac616cbf304234bb0c126c314af0bb2dce10ab29c2ac7282ac9f0872fcd92b21c2254558a52b23049d09b0c1384bb0c12d43946c906136518c33b42e4728a11a2384c717a1ca1ca508c311e58c4e8a90e52ec354c714e11a5c82f4529421366187b16229c57982748cd)
(br 101
(k 8 20 0x24cbd244508a52d45b86a95e25c2f4993945c8c51823344f86a8cd0cd2f45b8bf0cd29c2e563093132314730c51b23348d0cd23c2ec6c8cd2bc1226c90e284e116216e364394d526c176508b90b315a13e608a11767085c9361c25b8264d91462ec4e8e52fc394930c52d42845a962768274478e51da5a86c93e2f44d8a519a3842dc5e8b51ca3347092e13a27c668ed2842f44f8a9136384a70d91422a46689f1c2234af06392226c528a91423645e9627486c83b4a50b51fc328bd234b30ae112294811361d2264528bf25ce51622e45188f142274668d51826181cc4b8a511e3141bc9517e0a72244b8c5152509ca304c9)
(k 9 27 0x2344c84997e2dc4f9822e4c516229c304bd14228c5489513a18a5a88709915a28c14625c479c22b4b914a2ace50c10bb2fc538a316a394509661c223c2fcb30e125c4a9b23342bc5f85d95a1ca598bd13a294558cd182364d10284e116a2b4688a514e1622e5532aa244438a90708b924c6896e728729363046685f8729366c88d1666a86c85c9ca354668668c11c2364af05c9ca4c89d05c8d12944d8af11a2d4364e50d916a628e119a324b70e11ca3146a85c9b2334930d919a1a215a6a9ca1b23345c91e17a5486a8e119a578648cd2dcbb3a4364668384c10b93543a4b712a364af0af2642dc6c8cd24c2dc5c8cd28c324384688e91b2578688fa5582e43b8a71062a4ac899364354ab0d90d92e44d8d528c3545c92e1363984c8d52dc5697e0e11b2334c11aa2e4354748d9162558ad244087364688b92fc6693a1ca3646694a16e1d22dc688cd304ad8c515a0be4982fd7319a3d86694a13a5a820cc11ca314688d917e2d4ab0e90ad3845f8c519a344970c119a384912ec5545b86c8af3243a4930cd3542dc830c10549927095a29438464856982334a106c9924c8364c91ca204629561aa274548cd1323845d97e599da0d518a2dc4d8b11422545c9b22b4518b51922bc4e8d117e24c6686482648d344224c517216e5f85c8bf11a5185f8c51725585295a334e50cd3b4609862c21765a87495a2c45282bce92ac498a316e2cc608354e930c628d112a26c2c4324d115a3545b8bb0c92ac5287498626c2bc5b8d12cc20c6497216262828c831aa2ac6493e192479ca3343a4388a711a2dc528c31363146892e2fc244578599aa30c748cd0ab2d43449713619a5c8c13b42e45f97a384c7)))))))))),
(br 118
(br 112
(k 6 19 0x6c976429630e61fc4589113a2cc4b81dc4b99619e4d84b9662c4c10c955425c598c1394394588c11b23a44d9461464a8598d91825487489b10e28c4e889172284728d91865786c8c12d415e7484e946304cd)
(k 9 25 0x13a186588e30ca19636c6b91215a59838cb11ec4c86b8c324432c61ab61863a4488af0632d46b90225c1024487493a1364b9922b2112648a714a25c3e8b335412a2444f9962b44c8c91663a4b937c19e628629d216a408a11920a133c52953146254448e9081166548b512e244ad097074926528e32c42b4398b10fa2247193212633c578a51660fa4c8bb142559a60568b355cd30852ac1a6428c52942accb0cb1a63e86591219625cb91921925b8a909b1562644484399214a26cd509b58c658df1d2192294ad09b2e4a10489721b6718df1123a4649530df26437c6a9361b65195e608548b9122122608608cf3a432ca30b50b93a4950df2ec294d70489ce32c5289b1ae25c608d32b432c32c5a95712230d550fa12e6f89314a5645482d9a62dc2ace7176588749aa6384f8bb0fe28c548772b629c438891022745c9a2079304a985095d0fe0d513a50879564609962244c8a316615a618528d734426c5a926186344609521865385d8c12c42746a8c1166649ca3a44a8e314e5785d9ce35c4b8c51721dc3c82bce91c62cc2cca314a0b32e47b176408579b617639cd106d8c92bc5c8c31a221c6b8a526c2d45b85b8971aa38c53aae30c5c89b14a3885b8ac89b2bc3a4c91322e44e9821a239c748b31c636c418a5186488579ca16e39cb10609063a4538e31571d257c9b0af16e598699ae16638cc5214152748a31a60b91d2b58c31c43a57b0e9184204388d71d2b085b8e926c314db17613629c5c96238c930d515239c6b8b913637c56cd30d53a42bc699661a6528579b62646885798231429cb10992fc264bb284cd058493182244ad1d23444a85f4b51722c45f8e51a24d8638e728c33ca10bf1622e44d8b518e3347294e1622e45a87b2c2658688b51362c41c49112627c6989513229c5f8a3116284678e72ac136568cf1ce344b08a713e264558cd2ecd9))
(br 116
(br 112
(k 5 12 0x5188f3341666298211e27c4c956314cd15a2d42e8a113230c6d8cb1a6578b9)
(br 87
(k 8 20 0x17e39c698d72a44f85f8d70bf36c34c8f186568659ca1c63949b34c5b8559963026789117e1c63e951116304618e72c41565f8e71a6628628e5132304b30a112218e2b6629d655433cd312618a4a86993639430cab35409d36c36ca718a27ceb1c61b4548c311e2dc7297a6a9612aa39c5b89516232c6b8c51a61aa7286993e1ca618bd0d713e608db2d417e6285e93a3541ed530bf17a394890d219631d610bd24c56c6a9661aa508c11c6668728c7166136678728a611e498728cf1a418a7597a18e1ec368a12c2274678771225885a95a136538599961d66d86d8c730431c53986648d9)
(br 102
(k 7 24 0x4c8e52aa21c5e8274cb2f25745293e314264eb0c534c719531123042a44d8d117a34c27c9917213e508688a55841dc5090e1a6478699265f84796a1523445e946324314274a917e284648b531c2e45e86d1d62245a80691e1122e4bf05493a529550b924c638c910e5b89313ebb89b16e16e75849ac616eb685f88a0bf2dc688c216e4386f11e2aea98b518e16a648b912a224518a11c6354b3)
(k 9 24 0x2b4e71ae162618569aa186648678c91aa4c86297208f39cb7067172314950a10589262785f8c51842fc62b02589425687b0a72ac5b89931c24cae94a0c22fd570b91a215a478bf1b6314378cf1cc2fc628b1156428688c516233c910cf18a2c49b0ad0a53149f34c38c738639ae16234ca10c72ac678559aa16e648a51a24e8478c70d73542145c8c5196538678d318e4385095a1a23549f0a12dc55c4e9561961cc953ac274658cf11624c3f8952d25742fc314b919e18a5688916e698c71e408b33c378db19232c4295b12a574408d53acab97a18a324324758bf29430c5295a2744d8b70eb15658829cc926426c5b8bf15a5085f9511d65e81f4c91562b4689261864a9ca0e528433c689d62fc2fcc71561a2698599ae18a6d8648eb2446a833c931ae354344b316e528639ce5186588f1c6394688d51ae186678758d71265b8658d7186508758e71ae538db0cb1c635c6a97211e31c6b8db2b41ca528e714e284b18870f228c4c8ad0b134c28ccf1a236c6b97e1d65e95208f1aa29c5b9ca1966286598e0c732cb10b7344172659522145189f09f18e3246187f0c72cc65aae14e7186592a0e327423cd339c34c7395a14e354354e51960fe639261863acbd1b65a84389b15a2946b8a31862d435cbd0c3254598c50d318a2ccb18a11722a45a8bd24c26c618bd0ea2cc718c5394394ab0b31ae38c6798e1932fc1426889d19e6b8bd18e36c9f0cf324c10d51d626c34c4d89912a6b8db0e514a314cb0c31ca508698d71963f8628e524c11e6b8d528c314ab1ce14a394548b50d72f4498d30c51dc4d89917217a568a11ce53834c8f0c335c538539322ac488cb31cd9))))
(br 114
(br 104
(k 7 16 0x28c658e712235c354478cf182254bb2c44c9690e6244478cb1aa39cb70cf16e6186a94e33432c6a8df1ce2c41425199e2ec9d0a314e24457cc319a19e2b4d72942a4738b11922945a8569220fe538b719a3044e8d7136598eb)
(k 9 25 0x3842d4c9196334538d51b238c6b856d7d5f4892744987309925ccb0cb32432c9b1c23042f26594a13a16a608a535c32c668df1363042bcc90a51cc2a49d0fa2fc709666186a8a5152304588e30d729c2f49d1766d830c890fa2c4c7064966294152598a50a5324cb0cb25c324990a91c237c6d8c723c58832cc917a2d45889922429ccd39c32c32ce7186384384a315335432cdb17631c2d4d903645932c6a8e3176384bb8db0ca4e8b10bb18636cc12ac14a35c4d98236c738589663243249918e354cf0cf1ce15639c438af0ca122618db1326586d9aa07d2d45f95710a264389c615238c388db13239c6194e5b8eb0b70b715654c6189b2b6204579961526f8c70b32b654c4088933424c6598215216a6586198231c6689b1be2c4991b211e21c4c9551ce37c559c21926a8db0c11b62c44c9ae16a3245f8d7166718eb2541266b8e115629c5787097e1b638c7094a1c6648558c91c6264378871c26386d9621565d85e9be2a226c528a90c91b257857956196638cd162aa85f8af2dc2fc4d99e1c210a6d8df19e264669ce3aca10b11c60cb244d50cb294678559421962a45b9ce196354284e31b2578bd0e31ce638458b516b2646f9ae10e33c528df18228c428e705136c36cbd18e1826b8b59762dc31ca7156618224c3176354509c23acad032c608db14e418bf1623843cab225439c668bb1b6254709321422d4759c61822c45d8af17e318264cb30c264608b11864485589717a1e45389919e23c264b11c65685e8b115e384558eb2a61c2618cf0b12243849928c2d4708e70a72ac5088f3640c332cb89792b229c318bf274458830f21863845794656c4a8eb1c6204588cf324c5))
(br 112
(k 9 23 0x1823b9764084b9521926c83b9662546d8679c63442ed550bf12a5895a06c95a3242f8791166786c9962ac5190e15e30c658bb182324518d10a32fcaa856abe2449f06096227c518ad0b12bc508ab35c2ec2ecaf0cf2a42eceb11e2fc58819e578ad1b2ab8a91425c833cad1724b85c8cb16226c4f8932542b4b337c37c5c8a115228c649ce13e35c688a115e32c518548d11462c45c8d71226f8ab0df2cc7393a1822ec6c8b90ad2cc33c9d12a2a42cc5d85c996284588d91ae6f8db0d91522cc4a8a31221245099238c254e71a2528608b10b337c28c5588b35c23c5987b10e698c30c31723645695e176648db2d459427cc10eb32c4786caaa17632c599be1962b46895b1be24c4d8b925c30c6590a1be3ac6c92a10e58824c478b337cbf1b61be5a8e72f428c608df1c634437ccb0cb1c64a8718ea1522ac3a8c11c6244bf0bd12636c718d125c1dc658db1a228471891274cd06c94a2fc3f887166574588b50bb2b430ceb19a1e433c2e47595e24c718489961c64b84f96615e1fc4f9761c66687d05d8b324c7189912a5f98207b364608972aa21c6687916228430caf17e2cc428eb28cc509d16614a2cc678ab1a64a86c8d31822a4429062d437cd70cf1ae488364971a63ac6195a1c66683acbd0eb2ac458a99521f44c8a114a23cad88115a33c6182c96a142488c527cd5)
(br 108
(k 7 22 0x1ae2f46d8b90d10bd30c6b86d94e1cc50820ca91f4274508d119e564b90c317a4786b92a1724f861936172284688a712a264b137c33c28cbd3ac29c36cdf1d65299223c4f8a318e2ec6d87194226c5586394a18e25c5389b14a6585199e3445c8d31d65687596a19638c2fc5c8bd1866f8c913a66838cad1d61922446389f17e2746d8d728c38ccb182628698eb1be30c1c6528a916a59caa99615a498619422b25c8c719e6a8e7)
(br 106
(k 9 24 0x1722cd5715e1c64a8890b924c38c8f1322b45e9a635c1b633c2e4a71661324795510e2942f4599126989f0bb22c649ce274508412fe22cb18952a25c8c31b632430ca10c3274449530b93446b87184c9763442cca12f42e4508e717a35c4d8a513a489be0d72cc6287d0d754c20c9509d32422c4d85d9665284a94e1662ecd109517635cab0b714e1f4528d31be4485d8ab1ae2bc990d713e508618af1a6254594bb19627cad0bd8b32ecb283195a20c2388507127c658a12f42bc4d8b714e2ac29cd113e35c4c9227582ccd317227c5b8c319612a718618a715625c5e89f15a758758bd28432cd119e12e344758c91862ccdf1ae54837c4f8c355c3245d8d324c5e8d715714e2f4eb2aa2b435ccb0d125c21c6b95e36cb50499c62bc4389d17a2844f8c319e1c63c8891ae3246f86b89d18a344eb304324196358a105495a23c9f19235c598bb14e758c119e1a66298e0b939c6b8e305e9d6598c30bb1ce38c5299613e2cc6d94209517a758d31be38ca717531ccd)
(br 104
(k 8 23 0x479c62d4b734c508ad13228c5d856cd31ae0991cc5884996a23c5e91213e2d46995f0fa718cf0d71a636822ccf1572dc5e8a913e5c9be17a13e5186995a2a437c5e89f1462b5570df13e28c5690a16647859942294629d608b2f44997e2945395f13e2ac4995534cb18910fa21c3c8eb1711665642cd531b629c498b71562945f946264548b139c3ac4f86f99e2c41acbf1b6264738b314a3142d4a31a62ec5593a13a2e4348ad0f22d4548db14a38c5d9961d637c6b9820cb1322dc519ce34c449530a11122645e9be3045985193a16e6d8609d62947199a1d6334c3)
(br 102
(k 7 24 0xf231c31cb11065d43389d32c448d31861762c4990c354c30cc910e13e31c6b94617629c58942738a50c30bd34c598599460c931c9b0a11924985e8c31925486494a1ce32c9f0a70ca2f45c92217a4b9be1526d839c4e9962243c89b16e30c6d8a31662fc528951a6628c103b8c51ce29cb71061ae5187b05c97a61cb19962ae2c46d91e16e39c5c8db1ae3146493a0fa30c36cb73045284f84f9865085e932758e3)
(br 100
(k 8 22 0x24c5e8a90e21ec5088b08b2b43e85a8b489733c5f982718cb1a630c4c8678bb14e0a72bcab9b60bb2e4b08bd1522b4a10a154c448a30b916a29c6191e15e1e45e88b0c62149369c5b97f2ee31cb39612a655c5a88f0f62249b0449b61724f8bd32c274538cf24454c2aa319b62e4618ad0c32642a55f2fcdf0cf1a64a82a4d30b09a60cf34d6728c34d690d31b64b869aae1b419e699222145a95311215a38c5e8719162a2598309862d4548af06317a4089117e638478af2c42d49313273831c4787d1022a4ad19638c5e8579b62ec4e8638bd1c616e4e8bb12a2d4b90b72cceb0c10319b62845c9be2ec29c5d8a915a2d4cb1461b6678c31a618615a698a939c37c579d62cca50699d62fcc5)
(k 9 25 0x26ccb14e2bc548ab2be1f45b82dcb913258c508ab1265689714a25432c24432cbf2e43a8a712a2b4518a11762bcb918e214ab89319625c4f8a115e2a4409c62dc4d9be13212a7196a0b337c5a8bb0da294508bf33c172284529be2d4d30499be30c37cb70c324437ca10df186568a319623c5a8cf14a6b838c698bf38cb18a114a2bc538b31765c8c716e2d4549be1be31c558b30ca24c5b8a715a294cb1ae28c4d8cf2c433c6f8d70e317633c5288734c38c9d0a91be65834ce319e2fc548c30cf2ccb90bb1162ac718d719631cb10cb176418568ea1724f86f87d13214216a4a8a993256c3c8810de19e489a62a42dce30df1521425d95330c37c4c8ad2c430c6997229cbd0638b132c3a8a719e16e698ad1be30c6b88324ce7028c8f13a2944c8ad16225ce71c66d8b0895176196598658b314e584c71b61ce528e31a633c33cd70679ce20c3b8c709532c598e318636cb50db1964d81fcc71be5746989f1522ec6b8db1c65686d8cf1a626c254618e732c2dca709d1e439d6305396e2546382dcaf2ae244db19e6b8678d71b619e4d8e31a6528638e719e35c37c8f13629cb10b715a559720b994e518e705199e6f8e304b9726585c8a899634cad0e312a5942e4c714e2d4518e719e4f829ccb2ccbd3ac0a531c6d8ad1962642b45792a1b62b4cf0cf2f4e311235c2dc35c9d1a62b4598e317a12a2945c89911e27c5e8e333c36cab162758df30435c33cb70ca1d6608b318e2ec698304af126528ad0a51620f4638d310a2ec4d8a72846186192e27c5f82aca32f44c8cb07595a03d33cc10c11762745f8b12dc2b45b8d716a4c8758cf2142dc33cc117e4a8608b72942dc970c132c2e4508851a64f9c618e33c910c715a2c4578b913215a759ce36cc5)))))))))),
(br 109
(br 117
(k 7 17 0x3a46c86797230429c508e72c4c114630c748991922e44d8d91661b25b8a929476830ca51ae264769ce35c769591062ecb913656c408d90c11722ecb10d73a46491a1ae2846f8af17629c6885b9b224c7693a13632e578931762a44f8ab17e2dc7695a0ad2dc768a5186244304a31661da4985b92e1fccd)
(k 9 28 0x15e608d91ca3544f88b08d554448df0de24452953083176395590f25987709d32c5549318e2ec488728ed2c43b4658df0bd2cc9b0b311a4f8418ed29426c468a51aa1fc6288329e37ca30e51da4a8768a51ca578ad1c66685e85e95e3444c8cb14e2e4394b73840f2768df1821da384a30ed2ec3b47095e162264c514a1aa719861c26782cc3999a26c638ad16229c5d8668b12bc3b4a90af38c2dc659061965184d8ed18a344538832942bc708d126432c528d518a618618c71522ec709b214a7483a4a51466792e1121366a876986304578578549be2646c8a325c3a49114e1825c8608df1d2528668af08930c5c9c219a5e86c99e1b2719420729962dc498a13344c8669b21b25e85b9823b4196669be33c394c504b9b2304668e51be5285e8cd2ec3042c4cb176364488bd1d238c4995e15a32c5e8d51da37c6787298a4d9561c23145c8d10de1fc3a4a91162b44f8748c51be384c71861566c8c10c51d25d86c96e2ae2bc548bb182598708c738c364cf2fc0ce0c24998e18e3696313a2344289715218e1524e9592a220c5f8c337c186719820e23046f8a514e2ac2b8a919a4586697a1aa2a44689d19a33c5e8b32ec2d24b95b13a3a4af09713a2ecc5324384748c10ab3b4354a31521da5e85e93617a30c910a712a578608c90ed2f46a9662e42845e89f1822a4bf0e131c688e534c354708cd15622429c5c9ca1ca3348b1321aa5d8579363446287497e30c5b84f9826b828cad2ba544468831161ca4b88512658c4f9570b72d217a3b4b30d125c3e85e95627c499a614a354df0e51a62f45695216e30c648ab2bc37cbf1c617a2a226cad1622dc4b89f14634c5798e35ce7))
(br 117
(br 118
(k 0 0 0x0)
(br 104
(k 6 14 0x5a8b397e214628c730c6795d1761fc5587b0d253837ccf264568628ab2bc264519ce0af20c2ed9116a22c7485aada2442447494e2b42bc63ab66a8738e91aa21c354ad0d531c5c87393629ca5)
(br 99
(k 8 21 0x468bb14e1be5285c93e26c718bf1663247387399626439cad0e7126629ae2cc5686a98638c5b8629d215a3b8c90df1d25c84699615a5f850932162678e15d4284738ad19226c5c8e10e72fc294d71c633c39c678e11c62fc9f14e32c8b03a9be2d4b28771d216a658b71320b133cb917e1ce1be498e3132648568b116659c6b8991366a8e1544324708d534c1ae2586187488a4695730621c358990c95fc39c5904b24c314a70c91dc5c8cb1c238caf)
(br 89
(k 7 21 0xaf1d25b8e117e264d90e95dcaf87d09d19a1fcc30cb15e4486a8e92c43346c8d51922d4c518339c324ae95616e16a668af9822943345798a2c47392618a3642c56f0fe32c970c519a264658df0c539c6094e1623245f8912a437ce30a718a5d8d3)
(k 9 24 0x618c91be35c06335474aca35cb705c9ae30c6492615e334748d7186ad84989709d3a43146094614a2e5632ca14a3b899077554cf0df18614a3a4cf07495e2846584f56c142628d528c172304cf0ad56c579263f8618679421964d86792e24c569620810c128c6b9652aa6787f1d213ca70a30a310e3a44b84d99a35456cc93144c8a71be244ab06794231439ca716a19a2d432c9d2dc28c6194a16e4c8408c516a2dc970e726c314738c3162498618cf1ce3b83695616e39cad3642d41dcc10a307733c738ab15a6c86796256cbf0d70c32d43845a99e26c2fcb70cf28c2d4ab11a1b25686b8b73141ae568bf324314a88af1be35c5892e71828473946162618cb15b29c56c1964e8c12c47485a8b11d237c53946518c30a72c4748749721dc39c790e726c70ade18235d6533c32c5c8c31512c4738fa1be2b66a8e7172164538e1132578618e72fc2bc6b95a1ae33c3155108e29c428e717e5b8668d715a1d26a8bf1925582dcd718633c2dcbf0cf26439cad0991c2558669966c84e8d91962bce322c0569aa578d714e2fc810f621c186568f238c28c5b89318637c6a8c93141aa5686b8489aa628bf58c4e86f99e5d853cb91aa2b4d305396e19a32cb90b1126144e70b11ae3185a90e56cb585886594e13a5aabe0b732c9114638429cc308519639cbf05b9965d8538e72ac384a109d1ae1dc708a12b439cd305b97e354538274b71966b8bb1ce6c83645f8d3274508a316217e28cb51c237c5d99e0ad2fc678df38c9f0cf1ae06a314468b5354488990d725c33c6f9961ae314b10cb16e35c6a93e1ae2d4558ad176314d909f0871ae678e918a2ec5c94e162354648d715a34c5289939c32c528e91ce35c648df09d2ec488d32fca9)))))
(br 115
(br 111
(k 6 17 0x17a33c4f9c254c5185c8c532c458d31363a432c5984f9563a4a90e12642a4294e519e314314678fe3a49118e1a631c539421d2284578c71266182accd18a166638af14a3a42545c8b31362bcc30ab16629c5c8e925cb1)
(k 9 32 0x558c513e254718548e332c538ba9860a91c6314508950da558d718619626c748e318a4b8558e31ec30c891e45b8768e32bc32427ccb11238c619266688b0af1ae1465545787b12e5943787738c38c648b119a658588ca94e2f4568a511228cc30a515e4c8618708c938cb70bd1c6508538e127c132768b516e22ca88bd14a2b4508c31c2558b909f196196548619c61c6708ab24c3346b89314e2bc4b8ab3142b2418d71571462a44c8ed27c4a81b56724cd13042bc106b28d51ae49865aba1343586686b2543049f142156304e313625c2a468aa214a3a8ad0d114a24c4a89b1fc45860855996294648af12a2b4ed0648ba1dca994f09e2346687919b192358509461424f86a92a1425c828d71344bd0571da55457887126224c307a2a44f98255c4488d0d62a67688b1d234454c5495712a3245b9a92d2668489961e4b185492653c2344f94a25c568d50d11c63b44b8d52ac344b915e1566194e0ee284648b497a1ec4589f1562d4cf34c19e38c7689f12e2f619e5193662c558950ab29c689a632c498b118659834cad12e2446185698211a5785b99a11a5a8509612a42a4ed0509c6142324ad2a61466197a1c64f8568d315e2445494a0ed2f46492a1c63a4488af1ec0f6548a1182628769a214a304648d124c1425b8e315a15a488a99a61ec688c526c5ec244e90913246896638419a5a8c11522cccb0549961f4ac8af18a304648971a2192598cd1da1d2568a78c115e33c4b8a5126334c308b0e930c669422f470962638234648e11d2638cf0c73443449913618e548ae8cf1c6658689662dc5c82bc5a89915638c708cb0e321c5b8c915a1ccc116635c6792630cbf0d10c73042fc689c217e25c5384b96e2a4cb1710d225c5b8ad1722f4b30b71663849b0a912e17e528b91822f4568cf28c314708608b532c67870946558558e11a229c4d8b7172264598cf27ce5))
(br 113
(k 9 25 0xbd0c52dc6786f96218e498678c52543149f1460b62ec29ce513e14e638628a7274314a30b718a5f867abe1d24586095a648628638911da204589923646f94219e13a3b4628bb1ca6492e0e518e29cb72aa12e678e915a28c364728c711a37c9f05499231c870b112232c364bd20c688851f42446f8e515a354468c50d92dc6882f4df17c2fd5f19e3b4498a70549ca649560c72dc688d918a3946a8bb19e264364bf1be28c598ed14e1922f4498be0bd37c6c8c5166264ab2d427c182349423443946a8cf2dc1a45d8e52ac33c5b8df1da31c7290e1be0fa5a8e5244254608b524c37c678e52fcd30b719616e1426297634c285550df1225586794616a728e90cf0c72dc628d51da34c559920a131c6c8e91663b4688df1a62dc7293e4d85e8931da3a42d4d50d52840fa589a225c354d30d518e36425cafa9e34c438cb1da5b82ecd31ca2fc5e8d92acaf3545e85a9825442f89716e2cc2ec9d0912643b46096218237c5d90e07498e2ecb51aa2f5530b517a4d83c88724c658608588e937c6a8992a62cc5b92a27c304c90c729c3a46a89719232c539560e916a6f97e314c30e50c512a31c5d9b2132688a70c52ac2acc90a31aa3a46489f28455c7295a146394b135c0ca3a46896a1f4a788d17e27c678d70c12b434c6093a16e364bd0d916e25c6985b96a1ae354a32542d46a8cf0d921c304b70b72f45590a0d12bc2f4b71aa35c678ad0ad2ec5589f20ce1)
(br 111
(k 9 27 0x32c708e50bf0871c2648b321c4a87f14a384ae8ed0bd2c4598a916a658638e12ec18c990cb334b90cb058996196768d50e5384438b51062745d97235c6f13613656c5d8cb1ae2e42e49713212e6c85f9662d43244d8b52c4264cd3140d65e8bb14e1724387b11226cd306a96a17e5885f8b90de564cb1ae14632ce10b90e12bc408c714e28c8b09d14e264830e116a4d8d334417a658ed0548bb1ecc90668c932caa9721ae2e4a307b3844d8768bb34c6c8658a5058ada648d91766281bcb1136384488d71aa2646c8a9344a10d70d714e1365ccc518e20c5f9923545286a92a1ca254d306a97e35cd10bd0f614a448a13842f4708d312a6685f9b21c2599260cb31435cd91c20fa5a86c8cb2c42ec7092a1ae35432cb116a384a10cb1ae284669521666981a441992284b90e13449f0489a23846a83705e97e4285386896a6589702897a25cbb85f9aa172538961c22e4af8cd2cc32c59cd10b9354598be17a2a4930cd2643843449317a5d82ee4a9a21aa5e8689c232caf0b93b43845a8cd1966b8598a71ca35c7694a1da3946a8b319a6984a8d10be6c85f8d119634c9b0cd09f3446c8d70d929c2f4ed0cd24c35cbb0ed34c29c6c94a5095619a15e6a86489d3b4ae87f09d2c46c8cb10634c31c990bb2445f8508b11da28c6384897a17a3155908b18e2543e93a1424f8d32e4172768509623346c9560952fc254c51aa18a648a318e1b26b8cd25c20c2e4910cb2c4768af1592fc4f8932ccc30bb1c224c2e4708a506527ccb1a61564d8689461b2618354b90b92f4728d9186598418c91961c24f8952ce28c698d129c2e46198a678e9)
(br 107
(k 8 22 0x608658c13846484985d8e128cab8a1106768b48e1182618638d117224c394a319a314618c9294394768c31a24b824ced0c13642c4e518a4e8294c10a53844986093a16a2c46092a3445c8c918a678254a9889304658ed1533941ca609a21ca5c8a127c379ca3845a8c11161da6487698e2446498e394384b7976172cd8609a61da4d8729261c24890a10a66c9715e1ca528769423146695a1da15e32ce5176344628cd2ac2c419eab893384418af156284528c31b23244397e1da32c4d8d90d31b2304e10bb1263644d8cb3946193213e34c7696e04285f9267089d17626ce535428418e538ce1e4b18912a225ca989b11219615a499a61424e86585a9424584e8b716a6c8508a712234c6c9461a65f86a8b11a6364af0d314e2fcab0d9294e9)
(br 105
(k 8 19 0x2b56719a25c31c950c719e2454f2056726c365531720cd2bc950b925c5eca70bb244334770cd2ac3648b354334568d518e5f86399606d16a6c8d51522fc6685099e529d22cc14a6889b18217a4485e93e364304bb0bd176344970ad1a226c4395d2aa25c2d4af1aa2dcb307d1aa2dc6694e16e2fcad8a71361dcb28b30a527ca888b33ce10c10c12b49f2b4a50d60fa438ab17a6c8608e21d22b49707b12e3345e8f21821e5570ad2545782f4ad14e544aa96512a2344387715e6483c8cb0b526c438770c128c2b4b31163165384f95617a4b87495e448648c116a334579530ad25c528b3176254a90b51d23042ec7b0c125c3047494a19e548af0a532c3a495156508568c71962a64f8c108d2aa598aa94a2ac57932768e5)
(br 103
(k 7 17 0x30c608cb0c12ac1da32c598ab0fe25cb51866c8c50b717618c5a8b912a1dc4399234453cbb13a3245283993e2c4569822844188714e0d52cc5388915a234274a129e6c9c20c10f220c3e95912e2aced136518588c5166224398428cb12654c6c8892fc4c8870cb1662fcb505486532cc90a52b4e50a11763244e9531162be5196315225c528bf1362241625f897394e9)
(br 101
(k 8 23 0xbb8a92be54c4a8bd182264508b90e52ac448a51461dc4f8b11263441725b89f2cc6296e16cb90932a45d8b517a16a4b99a1064385c89f5545382dccd2442d4b108d19a1625a95e18e334438af2fc1362a4e517a27c488a72ac2545a8bd19a27ca10bf155394458b916a13a4f8a70d125c50893294e90b5156162a98871a224c628b71422e43442dce913228caf1761b2af8394ab1724a85c96627ced02acd93b45385d96e13e344a31422fce10749b22dc2f4e11da618628729562a45d89517a1ca498559822fc588a117230c4d8b713e384c9)
(br 97
(k 7 23 0x354a5364488b118218e6494e3545a8a513622c518b11821fc4897a0c931cad13a0a53a4b7172344668930c10539aa2b46c99a1b23b89b0d90b53549f17219a5b9c21761362ec7099a14e19a578b51622dc568c917a3a4708bb1a2508b91567687497e19a4c81fc489d2554a888b16e2bc5f95716a354648931062844e897176334c5)
(k 9 25 0x2dc26ccd0b91a2304628af0c13846486a97a29c34424c2ecaf29e29c469aa13e53c5888d19a6085c97a172628a90609c24c96e15a2e47087f19a4e8628e11823246892e294e502f4e1394578ab0e53245a8a518a3546696614e28c488c51a26c85e89b19a324708354cd1fc54826c5a87f176354cd0b5364364a30d92c42e49d0b51ca364af2cc2ec7289f162448728559b216a6694a1923645792209b3942bccd1b2344970ab0a508114a54c4489d1225984d97a1ac5a99a1852f4970b32542ca5e97629c7085588d3443344b8b3324b70d9284e90c10bb3643a4cd1a21b26a87498a1b2438748d619a1b2599570ee3544b8791ec172668d914e58c6886b24c1aa6696314a2d45c8e11d23449f0bb0b9394ab0c91aa3847491212e1b2668e916219a548ad09b1e425c8d1261264e8bb169166254458770c12745488315621c6a99219a166609c214a2a4609425b8628d1172182708d5156518728308813346c8b998255c5846a98a2940cd584e91b2508748c52ac284629760e9334950e92dc304508d918a354650651d22ac528d91f42ec6c8709ca19cd10d119a3843346a9d2364770c11461c2364e922415b3a41f8a92be2dccd1ca364688599764d95e7682345885a8cd12a11a4e8ad3243d89f3a429ca30931aa2bcb317a16a628c10af0a732428cb91823145d8b33944b85d4e93644d8d11770933a44b8871362943f8749722d4ed1c2638378bb1533342ac06e6a95654c6a8b52c22cc3d92627c3b89112e2bce117a334166498bd2dc324c516d294e50cd21c354c70e507295e24c5198a18a3949b1765b4378970c53542ece10c757c24c5e8e112e2a43e86f1425b9d21d26885b8d5364bf))))))))))),
(br 118
(br 112
(k 7 17 0x4389f1522f4970cb1ec2bd5b0bd1ca2ec578a323c25c5189f14e4085e8e52cc2dc32d530b731425ce91462ba569820ad304728b31b252832c811b23243286d2a623c609322ba334548a32542b46096a1b25885d8cb1b630c598a715e4e8cf)
(br 100
(k 7 19 0x2dca10e92bc5e8a905094e2bcd319e0a13045b8738e64b8738b73645b9b22f44282095e0cf234a10a7224314971ce16e3a47b0a130c3a4950c127c549661a67184283b8e914e30c5b9422cc57c9f2c62646287915e33cbb16d13e29c738950c107525c4a8a71ce38c6a8df2dc2ccc317233c9b0c111e2d25b8e51aa38c6b8e919e558d1)
(br 75
(k 7 26 0x5e95a2c4528e31b62dc554df0cb2ec6c8658ad1be2dc5d8d9284548e50a11be354518a91022ec468b11b64d84f8db1ca204b30bb2d4638568db17a182588b71aa7386d8b116a2cc5d8a52ac18a698bb1b63645094e182314658d31ca364af0a51962bc5a9d20df1aa658e516a2bc638e71c6284b90bd17231cd70bb1662c439cb914a1426d867083166305750f258c5a8e51d231c548e3334678d1)
(k 9 29 0x18e5d9ae1ae6f8c10d71d22ec628b118e305590c7294304658c52a61824c8db1622245385e9527386095e18a2ec7393227c5198210e528950b322c27d6b0e717aad8609d218a54862ac617a2ec518a72b4214314cb17a588cf0bd16233cc334c2ce29c4a8ad34c738b126c26c5d8c13442b45e873932136af89d2c634452873aaa53c549b21867285e8cb1ce2bc5b8a50af3442c4688e73643449b0df1a67185d9b639429c738d11363944e8a51b6608cf2ac2f430432cd915a36ca510e53c2f4639ae19631c6c95e0c128c698c715e7386998a17616e608ad0ea31c9b19e162728528bd0bd38c658af1ca344c31e43445b8cf18e2c4628811d22b45487935420c3a4a514e39c698b30cb166304ad1ca1626b867867982394c50df1ca33c4f98618639cd10cb1b634c588d91aa3443a8cf26c8d0559b20a73646887353c2ba1cc8d14e146738ad0fe608254d937c39c538950c22f47193a1be58cc30af3946286f8c32a46b8364748a7116468b11862f44d98e33cb90d92ae1b25c89d1c61dc348bd18a2ec34436c830e62aa71953166224748d915d0af36cb90bb10a4d8e70e72b4c11ae2a415a618db14e3a46c8d518a6f82dc6f88730454caf18a2f42bcb915229c679ca1b633c628871862f42b4b31962bc718d9156394d328431c6784795d18e2bc4a8891422f4679962a44f8db0d318e33cc309f1a630c6d9361be35c738db19e1b632c951165442bc659aa1625395618e234678ab2ec39c618e90e935c34cab1b627ca515915a33c6d8b1156354e32d42dc4d89904d96e6885b9b216e748c50e92ec29c4d89f16e3946f8db3042846c8b91861826d8a918a27cb304f97a17a2e4e7162234548c51d22146a94638ccd))))
(br 116
(br 112
(k 5 12 0x38c548d31b61ce2dcbb07b1a6448a693a2cc5889f15e1ce25c378ad14a3346489d12a6086a8b51922cca7)
(br 102
(k 7 25 0x2ac7d0ab17238ca98710c62941fcad1763249912a22413e598bf3442945985c98e2d65f89915a254c506712e31c6596a13a1ce6894633c3acad96b0a5126a7926759722946396b2b222468ac657c2c62fc7354c3e875875ac6166ad8870e612c378d91ce57c3e93a26454c3649920c1964685717e344388e72ac32c5292e166518951921965d8b519e5b83e85998a6085b8b51c633ca9)
(br 98
(k 7 17 0x2d46987599218e738738ea0f615e75841966394c304aa9e6a85a8c91625b87394a2bcd31ce324728c30c32dc2dcd10c92c4608da264534538990e21e43acc91a239c39c538ea3046a8fa1d6728d11cea68cb0eb2943acb30a51623d89909314f264b91b619239c698b914a54c6887508e6a8c123418e658951b236c648e51aa3446993a1b23446987394a1a66a8db2b43646886f1aa2e4528d327c126638d31aa36cbf)
(br 90
(k 7 19 0x1d6649ca39c31ce30e72e45d8659861ce294d10eb35c29c29ca534c32c758c70e3264698c3162468638c91862ed5d06488d1ce57cc714e34c5c982093234d509518e24c4585b9ca2345485098618e35c6a9623447d0e51ce35c5395a1ca18e6b8e31923446a8d327414e6b8d30a71ae688930d22c435cb313a2649f057458a9a638e515a2643249306498e5386194218e6a87292e1664f89d1a6578db)
(k 9 27 0x12e2bc75832ce70fa34c678eb2a41ce699a21e430c739425b95915334cb28a91461ae5985b92e1865394f07327c658b115624c738c7364648508b119e3442a4bb0bf1625585f8eb27c33c5f94a38c29438ca11a2a7863992364d504f8af8da1a25f8db2944487d29e3245783e98e33cc10db17632c648eb1b231c6b8c119e5c82acc31510c729c618ab162648790a92fc15e6a8eb17e364a10751625986496f1aa3445892e17e30cc10d51a24f85b8991521dc6c8c92e43242fc7312e30c5489919e3ac5894a728658d70a70d730c3e982324152638b1192738224538d335c598bb152688cf0bf1522c4528d319e3445d8c91b26a86c8c108f35c679720b3324618c10cb29c544a10b334432c679521a22649f1b22c45c9ca4285b8cb1a22fc7382a45f8b3142738d913e5443487131c35caf0f21b24c8738af32431cb909f1a230c578c70fa57c6498233c2e431ca71a6324678d114a6a8678d51d62fc30cc9162132598690eb3442a4ab0d517e152658cf1422c4a51b2166609ca468588528599ae36c64aba0e72dc14a738db1863255d1b41ce324670c3304c70a916e728ae9aa16e39c5d83398e3247185c9caa68408e71ae3945d8d51b2578cf2542fc6484f8638b335c6791618e354678fa39435c588eb156324378e31ca2245d8cf17e294b70af16e35c6c8d517e38c6793219e3946c9a20b731ce71a64e8418b90c713233c6c8fe17e132638cf172468950c11b2394678d729c12a264bb1b2394d30e31aa29c6d8991763646b8d322c264b30951ca33cc30d719e6886a8c71c6364728c31a224c678d72a4ad)))))
(br 114
(br 100
(k 7 27 0x2acbf304a796d2be1ec3e8610de182619510c12d4304850c155c458991522bc4e855823d6114e1bcb69ce17e548c315e10e508368bf15e30d5107d2641e49517a65824c6394e264d50738bf15e6589d0e2204508c10c73545891a0cb25c758c33145c8d115f0c55345c88118625cad8a51626f8cf)
(br 117
(k 0 0 0x0)
(br 89
(k 7 20 0x18238c588618b738437cdb046986335510c10d92f4588db25c37c35cc127c3649514a1b61b2708e32b4294588db1824c8608e32aa29c438951b65a8e70e119a35ca90b11c2264c70830bd38c638d71b639cb90b70ad11a3344e89b30c738e113e688384d117a2fc6c8b913e26caf0db53cb989d12e36cc31732acb5853932156a989509957c2a4b717a182aa85695e186528c71b2658cf)
(k 9 28 0xe11ae39c2accb0c719629cdb0284b717a31d6304d9c26088b0c12ac0a716e50ac62deb48af32c631421c43f95111a29ca786b1162f4448c51565f8a51ae39cd90b513a21c6d87711631c508558d716a568658ad1822f42bcb75542fc5b93e718a98e314a5d4b09570fa2dc2f44f9821b6568658e3334384658e3214364314cb15e29c6b92e1563844698e37cc30529961c2668bd17e12e2ea568ab30c294284df1ec30ce30ad17a15c2b4c322c38c7098e1ce2b48f0a71c236c9d0cb18231c718bd26c39c6a8cb1c65b8508e31861825e85f8c317a2546b9b24f8c51cc35430cdb0e72ac4b86d9960b7304658e126c718b50c52bc2acd90c10ab35426cb714e3645a8e11ce5086c8d51b629c304d71c237c738bf29436436ccb1ce30c9d20c54c5a8e11b616e668708bf1c636ca10669962fc708b71c630c4297a19626d570ab35c30c508d71c62dcad05a8a1384428e31ae36c9f05e8bf19a508ab0bd36c708c31ce4e8af05acd52fc618e71ae2b4d924c35c608498bd2dc578c71b239c31c5e8e710a35c6089b36c30cdf0a512e39c4786297a2dc1ec9b0a52bc638d932c35c529c612636cd526406b32cbf2aa2dc32cdf10e15e2d4e30cb2f42acdb13e16e23c7195a15e2ace70bf3842ac930d9156334a10c329c26c2b4e10b538c558df1326a8618e71b6628d72a43042dca713631439c628a715e6d8559ae1ae3046d89b25435ce30d716e2fcd92c414218ca69aa27c1427195e1c66088f10e2c44e89917a3342fcc71ae3143045688936c5345795311227c3c8b52b6204588c10a92fc6d8d71b25585087911e2044c8c537c738718c116e3144c89b0df2f420cad09f31c1ac9d30cb919e0c71ae2dc468cf13e4589d1b219a31c4f94f1422d4548df1ae3846793611a26c738e124c35c73899126538538ad1722944186091a2bc4e8cf30cd1))))
(br 112
(k 9 27 0x304658c5186294578b72eca685a97e39c478d70408c2314738df2b422c5289322435c5693a18a538d905789d0f6628d917e61ab6186588cf0ad1865e45e44c8d52dc2c4930ad564354830af25c25c6b94a15e2ec9b0b51ae2fc738cf0b719e568588a521c61856936c182d47595a264aa9590892955b0e728ce305b8af0d724c8b0b11c673835cbb20467839c24cbf16e35cc10c15dc22cb51aa33c4e8a33142dc2c48b1ae2b45397519e535610cf0c1314cb0e70ad32c679b20cb314718cf0d716e39c5f8cf12e5d8d91b427462992335510bb19e18a30ca31be3542ecb503e9be5386791e19e354bf0c50de29c678df1aa6586a9c616a2ec204c51c637cb727c34c6c8d51be35c2ec7196a0ca498e719e334a90ad06c95a14a718b52bc5f87d1921c64986a93e13638cb70224d31be304b487154c618ad13a6585d8d931437ce72f41122dcaa97a364588c918629c5484f96a39c126608cb3142dc1fcc529430c628e71a64e85f8b71ce21c6195a33cb30d90d91bc1bccb06597e196568cd16a20c4b8e321c29c3accb1621a67196e19638c6c8c916a2c44e89b1a65e8758df2d226c518d31ae3642fce327c2dc658c517e2d4b319e17a37c548b51922cce70b7196274334c115a1ac718cf30c9506f96617e5e89d1c62146c8d50bf29c32c951ae1be28c6b89308f2f46a8af2dc3ac6f85396a2bc5e8e31b24f85e8b719a2745f99239c364758e7314679421522d45d8d50c51765186795a2cc2b4af0bb26c33c5f9321a6528c319a688658cf19a1525f84b8d1166364658cf17e30cad0a307f364c50ad2f4db)
(br 108
(br 115
(k 0 0 0x0)
(br 105
(k 2 1 0x718d5)
(br 96
(k 4 10 0x1c635438cbf1b627c538c51122e4558df)
(br 78
(k 7 27 0xcd30cbf14e5645094f12627c468c53ac518b913220c4a861992294558b10b73545e8d11b60b12e4618509362044f8b29661b65385f8c51b64986192a2b42e4d10db1aa4185f99115a24c4f8991662c45b956156529be1623245f9c61d63346f8e3106294649550c524c4489f12a21c5e88d2a6284618759726b8cf)
(br 69
(k 7 15 0x35c668d512a2ac19cbd0d7264254d10cd1aa234ad0cd17a599d6598b917a324254b11aa33c6d85993217232c6b93e11a33c4a94e12a334ab0b92b4df0ab1920568990eaaa90e5f9c60d72cc5586696e3447187193e2c46a8c30e332ca5)
(k 9 27 0x5290a2646295f13e2f44694f0fa20c479d617e568cb1aa36c24c6d8c31662e45885399626c32cab37c26c284bf1ae1aeab89316227c658c90ee3546d9c61c63ac9519e0eb2dc658db12a3541865c8d11922f41d4b10d726433c4a95a354354a10c919635ca537c31c5e88d1062fc558a11aa3244d9c61d630c5f8c911a264c50659d61967185b97e1ae4685b9a22642fcdb05b9d6264c50c31b618a5b92616e38c758fa1963146bac217e30c5b9360ca3145e895142388cf0bd354234758cf0eb2f46d8811aa5c827cd519e35c528e32c436c658cf1aa38c508a52b42a65b8bd18a33c4a992cc8f21d632c678d515a36c6f86f8d718e2fc65877192354e30eb31437c6a8cf0cf2845c87598a4186f8c719e4a83ac718bd1aa32c678268ea0fa30c8d1b61924a8528eb1365685b9a20b73acc505b9d624c6a8ad2e5570e3192b48f22a8638c90c72fc4786308f16e2546a8a518a7585f8bf38c6495625c508d518a2546d8a518e18e3246296616e294cb0e31aa31c9f19c3246894f1c631c6a8bf24c32c32ceb192538758e32c4196758b114a2f44a9860cb3ac618db126354629720a51c626c294eb2dca789f18616e58875972254d70df1ae19a5b8d51721365685998a1c6658718a12944a8a70a71c66d832c598bf37c5c8c32ac38c6288d324310c30b732c6d8c70db0b132c618a1192294599be1be2fc6389538c38c5f8c318e3acbd0c90c3192294df1b631cc50e317a37c638bf18a2e4d50628a50fa5b8bd29e54c4488d12e31c4d8c31622e4d71e42e4688c70e318e5f8c90c32540e22e45296e6b82fcdf1865e8758c317e6284f8eb1962fc5c9aa2a8cf58c38c5e89519a3446a8d718636c3a96118a2845c86689b2c229c4a84694a17a294d70bf53c4f84a96216625cc30c51862cca10bf186558ad99219617e618d11aa5c9be33d51))))))
(br 106
(k 8 24 0x2f4d30bd36c5d8a139ce7314688bd2b20e734cac92a36c5894f13e3244d88d304182739ae2d436c5c85e8db2fc6885c8bd162558b51423242ecd70bf1722f5590bd1e436c344c917a4985d8db27c2846d8b126cdf0ab16e25c3246b926172428688db2644385b94a156508234c11722845a8d32bc37c9f38c678528e729e2f45088d1b62d4cb06594e1a6718b918a2dc5a8cf1ae2842e4589be1be689520e72e4658cf162284688d716a2ec6d8e32b433c6b8cb13e294448db1520b12acdf1c6668c708718e1ce5d89513e0af314b70579926b8448e712a6586b8e724c39c2dcc528427c5d8951423e8a789d0bd27c50abe196ac84a9561422c44988529421cb50af1963144a8b7176564a70c71762f4578a98d31e44e95916521c34c950c72ac5a95a0ab24c4194f0e62a4a98890ad31c458b51592942eca73442f44f99a17626c538ab264eb)
(br 104
(k 8 24 0x2ac5f946758c50d319a36cad0db2345a8c71ae1564a97a3ac4195915228c4285e8bf24c2fc9d0bd1ae31442a9a36c2744991a1264d85e8bf2642649f0811510ea558559122a44f96e1565c9be1ae16e56855ace1364a8db0b726434ca30bd2746385e9861ae37c9f0bd186509c633c36c638ad0db17e314668c729e29c4e8b5152234eb0d327c2dcab1ae33ca509f18a28c578bf1c62dc678c70eb2545385b95635c38ca50eb2cc38ca118664824cb70d35bc1a65ba9a58c5a8eb0ab31c668990f221c3e85e855c491a6234458d62ac498c714a28423c8919e29c6694609316a2e4bf11617a5189519a60824cc10cd28c598d3274192264a32a4e7)
(br 102
(k 7 27 0x18a27c314c30ad36c3146b8751dc2ec28cb316227c810b72542dcc90935dc5d87b0e224caf8ad0fa5ac5c99635c30cb11b62246493a10a24c6494a18655830c9f17e5081d4cb17e5e9d6264678558ad1422dc618659623244c8558b12f4678a705899636c9f12a1965c9be0c51262c43d9962ec6787597a17a254ab0b92d2324a10cf28c324c739c718a9)
(br 100
(k 8 26 0x6f89f16e2bc4e8b518616e274c70bb1f437c628bb15e31c5e9722a42ec9908f294558a70539be3144d8a115e31c5497e2cc2955113a1f4589be1be5f8bb14e2dc578b50df2a44b86f8e65a4558991666585c8c517a2d4d319e1be18a4996912e214588af1a62d4638bd19e2ccd712a0d335c35ca31be17a6586f97e1965985b8d731434c4a94a18e4c9d60e22843689f17e254698af11229c4c8b319e35cc10d315e2041bc6986995219c5c95317e24c7594619e5a8b112a0a131c26ce315e18e5e8b114e5b823cd30cb29c518bf1262bcc1132314e7)
(br 98
(k 7 22 0x658b118628c3a82d45d8c71727389911a26c5189f16e608568b111a1d4508a31826d89519e34c26cb330c678598c336c5f85994a2ec658189a62544486d9461b64e85989954c4f81e4c309b36c6586d14634c5289f2c418659899162162738cf13e5c85896e172294a10a51a66b9be0a535c498b30fa2c4618e70b731c6785e8cf34ceb)
(k 9 27 0x5b9a62fc658ad09931c37cb50bb1ae6180acdf27c3a838cdf13628432c21cc72ce24c5789b2e44b87196a28c598bb1020df2b2718a91462ec4489718e618659a618634c34cab1022d44d8c715e25c3e8b935c2e4578d71864f97a33c0c325ce315a1fc578b52ba2a45d8d7166172698a718e33c950618439962cc4f82ccdf35cbd15e2ec2dcc714e2b4408cf1a64e81c65587196632cdf1462d4578c712e2644f8a918634c6794a0559c625c2e4bf0d22a44f89b1966f82acdf2d46b8a718e33c5296215a6d8136569a628c2b4c70bd9a65b8699761b62cc990891662ec4e9be35c6785d92e0578bd28c538b715a1c4d31c632c4989d17617a29cdf17e33cb90df2c432c5b8a11be34c678698c721c32ca50d32542ec638cf2ac6d82ecdf0b731cb107196e5e8699ae25cb539c36c4d8c71c632c6f8cf0cb1a636c6797e1c632c9d08b19e36c3e8d325437c6d8cf29436c6f96617e38caf0a11a631c214e30221a45589519e28c9f0bd1c627c678db0619c617a658cf1ae36d750db2b4264618449ce33c6d8e322c2cc30ce319e35c568db274b512a2a4e714e104b08af0f627c5f8c316a1965e8619b61ce638cf033996718738bb18e2d4718c31b633c890bd16a498a51a635c35c679461ce2aa6f8a31a635cad2c435c678c30bb19e65853cd7186718678db26439c5a86195a498738cf1b64d8678951b6558539461ce31c698cf1ae28cb10cb1b639c678df1565e97275822c5d89539c388a50cb2d4698b705d9ce25c4089910a1c4578c71965e8b30e716a29c368b313e264388b116e34cbf1862e44d88d05a97a36c2e54f0c723436c9912a0a795a2c48d1ce2645e89532c4d8b702bcb11b62f4b514a2844e8c730c2fc23c519ce6985f8b70ca214518b90b7574574e70cb5343e89b0b52544692e718cf05e89939c448b119e2344d9ae37cc1))))))))))),
(br 117
(br 109
(k 6 12 0x35c5284599e3245d8b33a42f4678e719a35ca31da2741652bcc913e30ca98ab19a39c7695a5e8952aa5343787f0ee21c6688f1be33cc1)
(br 105
(k 6 14 0x18a7499e1a2739570a735418a4888f0d53a48d0c7152418d715f1aa2dc950d727c3146a96212a12a628d11aa384af0951a25684f8d10ad2bc6a85298e26c344ab19e5e8ed)
(br 107
(k 7 16 0xd513a13a33cd90d52ec1365b98a0c92dc518b33344b86c89f284b71be2144a89d0c73542bcc91d225cab0c919a37c3eaae18a538648629be364668e9294112a88c910a254718bb19626c748972b4768668c918e5b432ca70ad31426cbb12e3b4b10b738c678612f22ec4b8ad0de1f477077364638a703093a4f84e8cf0fa54c5596d0de31c6292a3b4b9)
(br 116
(k 6 13 0x12e4799a1aa538a10f632c29c9f354458b510e254ba8cb31c2a4354432ec354a30b116631c4b8a712a2ec6c95e11e1b253897146528388b591a1fc29a4695220cae89b11e678324c518e33cb7)
(k 9 26 0x4a86f8c51aa25c7689f28c4186894e0d512a2a4628b129c518970fe274e70d913e334768668ed29c3346a92e1c66f8e730c3846887f0cd534304c512e0c31e46888910e25c47895162324d51ce17a27cdf0df2447696618237c628e70df1ce6a8b915a4d8668c517a15a344970c129c508688a715a6a86a92a14e6f86a8bd18a3343c93a3b4ab0df1c22e45689d0e13143846f97a13a6686a8df39c2be738d110256c628bd58c769760c91da384598bb37c5e9be3b44584b0fe5dc2f4951ce21c538bb11e2cca68a53446c86489b11a2f4598a71da364a888b3542cc7189b17a324628df0a53845c982192314738e31763546c95a0d11666a8d91c637c769865786f89b12a1c6254e109522c37cc115a1926c8a913e2847684d8a11da6a8768e315a618768df29c254768df2cc364b90b339c314708ed1ce5d84d8b99663646189f15a166648e71da11a3b4a71726696e1511be6487b1221743449f0df1a23545e8ed5d42441886faaa358648b721c3144f8bd142458344d52bc37c950c512a538b9162638354b329a23c1f44597a37c768488df29c3045887b39c192af8e717a4d84f8b158439cc707393e3544d8c717a5486384aaaa5a8970b316231c6f8cd11e384608e31da508738439aa334518a730c19c6389507d334738ed16a30cb90bd19a25c738e31da5686a8cd0cd2cc5c8970d531c4d8b514e38c7696e6586685e92e27438cab0cd58c3347911a2bc3045c8752b21c65b85395e1b4668709564a82f4cb15e58cb084a84a9962bc670cb55d670df04115655c4b87511a628bd1da39ca304a99605e95e4a8971c229cdf156418aa8cb2a41725384a9c238c7693e14629c5589d1b2314608b91522dc8f0df31c0d958d5918e18221d550c516a305712ba1823146c8a728d4d0df10e1beac85c8e33349b0419be28cb394a09b3845c8ed2eccf)))))
(br 115
(br 111
(k 6 19 0x728b31161fc294c514e254678bb52c6a86a9c22b45b8d319a3a42cc5f8d319a3a49909917634c7298616616a5589f1462bc62c6298621c568e10ab2ec538d519a3a4a9)
(k 9 26 0x5799204095e1dc4f936748e30e332c314538e323c196628cf15e38cab0a31c6a98b70ab1c62b4549621722c45b89b1c64e826462953162548e330ccd0950953246698638430caf0e11fc16cb10af52c32c910bf2d4e30e31864c859ce325c0e1254409625b8658e154c32c9f0bf12e1d2578a731429c6595615129c658c51d22ac709521962a4718c513e2fc9d1aa2b23a45185f93e156a6853aa60fa658b70a91d24a8b394b2642886596a1964e9a26086784095a14e718409721da618668b91862645a8a51565485c8e919a30c5a8ab1da38caf0e31da4b8748cd16a4f8658c119ea587196e11238c6089f15220c6187f25429c468a916e2d45c8ad95e14a2e54f344d30cb182334768668fa33c3849b0c11524f8609121a65a8529d21821dc578cd17b27c589720e1304c50c52ac11a698c1172136668cb0b927c334ab08d2d4334c316233c6b92a29632c4d8b511a5f97636c2b451859ca915f28c5685b8a996a558478f665861972016982658e12a22ac6d92a0c332c5b8a30ee2d4588e12744f8534cb0d13044f8971c2182558db16e5384a97629e30ccf0cb13e3246797e19a32c5a8db14e2ac9b39429e2be2745f1a2196478b91861a25b8278a916223cad3946a82dcc316c394648d118a3544e81f22c378264e533c4f87295e3b45f8d717638cb30e31821c62c4e90cd0cd2a434cb50a9274274870a929427cc132c3a43a4e31f427c27c8f1da32432cb10a9274d11860c3534182589d256c53432ce953c3a8534b129440853551324304534e9106af86695636c950d11c63247497e12e57c438b50f6274718af1862a4b314f0692a44088d2b638c3f8438b515e5886097e3445298a13a56c618b719a0b7334c914a3145d93633cc7))
(br 113
(k 9 23 0x19e748244b932c5b86b9460d6344af0e91922dcb51b616e3146b8a117e264418db274534a59612e227c5387b1962646d8d726cc70bf0af33c708b914219e618a78952cc33c688e113a2844c97a19e6582fca33144d85a8cf0bf284314871d236c4195914626c6198e2fe2fc628a316632c2d4af13a30c678d125c31c4d88b17e648638cf15a5386289514e19e324bf0b99922fd692aa26c6386795e16a688534b530c2fcb91665b85785792a52c5b8cf16629c648db354c1061a9655ca994f11a2dc4a8618459aa5786a93a116588618d726435cad15528425c6b8c315e538608a719236cb50c116e29c5986395e1065c8d726c2bc6b946728b5394b917a6a95b0f22844e8811622fc394c91ae344244cb1c228c6289919e5586783a98a19c418a71a217e5a8689221325b8678a50b53b4a30a31a24786293619e5785f8e127c28cab05297e5c8658c51463045b8af2c416a5b8bf18a27c95058857972ab94d1c2264b388918a28cd71ca698295551aa27c628629ae2ac304568e51ae2cca70c131c34c215571ca224628ad0c92d459852cad2ac55c568e555434c6b93e31cb70b717e314a888b17f3544e8871a22aca788d25cd909519e32c4c8bf1663b4728a11aa08515e274489562fc6785f92a28c4c97a0bd17e558d52941ae264bd18e2fc5790e3a41ca6b9711222cc7485b9b256c4089b1423446795a1aa2647284c96625c2f4af13e5744d8b71da1fcad88130c30c24458cd11e44a84d895394748ad0c3284528bf0d11aa2fca32d4df)
(br 111
(br 116
(k 0 0 0x0)
(br 105
(k 6 16 0x2842f4890af5bc2bc314bd14615e30c811ec2f42f45f98a344971aa17e538408ed2b42fc768bb13232c708a71aa528972f4ab89514a29c768e51aa26c668db1322bcab0892b6384cf0a10bd2acb7)
(k 9 26 0x6c8a70d92fc0b71da6c94b10256d512b4668688c92bc34417a688cf08f314c912e354669460324c52b6355911da29c5696124428cad8d51daa894a25c7d2aa23c324cf1da14a6286794d15aa78912963342740666494a2b4bf0bf224334a30fe6d8688db2d42dc5e8af07b2d433ca50bd274e105685195e244c917a31c1a26497e3347087096a4c8538d71aa2f4528cd0b73845a8ed0c936ca10c919e274688689b613a6c8cd0c92946b95213a36c578a718e2d46b8164c9122264bf0db3342dc5f87f3643647695a3941ae5b8bf153324324c715a274d106d95e334448e51aa6785b8a93849b0d50bf3845e86b95231c5a85b8b52ba24429a4497a0d2538a59422d24e8a315a2a46c8274bf14e4c9a21ae728ed2ac2842dcd71aa3842d4bf13216a6281e5633162ac4b8bf15e284538d536c19cc72cc1a2728e1192284394648599c22f42dcd712a1ae5586b8ed18a2aca119c5f8910689923b4284d717e0d11326b8bf2ac2f4e10d1354678b35442ac284990ed3242f4d10e21a26a86491a2fc708b319e4582fc7089f344728cf2b62d26d8409922cc2cc558e11ae5495e5d85086b8a12746a8db09d31435c970d51ae36c9b09b254354bf050ac21b26b8db52c19a189651b6284bd94f0d927c2a4e52cc146768c519a2f44a8731b6568548ad33c0f2598db13a28c648599aa1fc6445d8a135c3949b12a0832ccbf0b333c668c7264c30598b519a2ec3e89b0d7294768db13e394a10b52a214a314bd14e30c5f8bb324334ab1060bf2ac5989f1767086d81a4ab3846689b18a408274a696a3846486794a5744f86194607d1b64e8e12042cc5192e1b66686694e26c26c349561b65f8bb2441b6728c9112384678649361924f8bb1ae2942b26189b0c9274528d719a28cc50d71c24a8709532aca90db19227c538538b517e558c7344cb)))
(br 109
(k 7 20 0x28c23c629da668cd294548a117e26c3589521c28cab11627c678991510e9314af8a91a223c4c8c33043a4d90cd15a15a608d92bc384768b1166354a70970ed2aca988f29a2643a4c10c519e304688bd28c6a9a614d34c5389f296244648d70d32fc4b953196294668c31366386b8a716619e35ca112a27c2cc3787f12e0e23e89f3347086083b95a1944089714e31cc317614619a5695e18e2ac2acd526ce5)
(br 107
(k 8 22 0x3b4cd0b913615a5885c8ad1165584292a1aa4e9a232c6a87f19a2e4ac957136274990911622e4bd0ab07332ca70e127c2e4bf04a9aa32ca13946c8618708b115a284539ca294274c51922dc678cb19a354a30344d515a33ce51b2578394a1172344648971b217232ced12a314c707295a19a478c71721da2bc9710617a314708b932c1da568e51c22fc9916e6982c45c9a61b43c87f1165445183e85889534c579511163546498e162254d905c9a6568a8897294e9)
(br 105
(k 8 25 0xd506894e528ad0f61fca685396a334314478bb1025f829d4f1aa2d4478bf31c2e4638bf25c2d45d8cd2bc14e528b115a2ec668770a5314578c727c1726384f96a5b85d8c119a2b45284d8a129c31d510a522c3045193e14e5784192e2dccf3a41526a8b71b22ec6883d93e17123c5b8bf2f43f85b8bf16a534b090e17e334af0bf25c2bc668d5294176608bf142679c20bb17e2bc548570ee2046385291e2c4264ab0c529c2a4970cf1564d9d21422d425cc511e16a5599630c0892d54d17e32c628bd1322aca32e6508970f6184489513362b25d96b04668c186508bd20c5855b0cf2a433c8115b186a985299619625ca30a517e4c85a93618513e5296211e5395a768e5)
(br 103
(k 8 18 0x3b4a88ab364544d50870fa5a8b914a30c5d89b15e304668254d915217e3144a8bb19213e324a51866086c90655412a294c118a284cd08516e579c228c28c5d98e18632413e608c92fc43828c558c713e3e89b28430c4385f992a985a8a10fa54c448d5264152659663341865a95a2bce5026ca11762cc528a33342ec6698e0bf1f41dc9b3040bb26ca119aa88658528c11a4970e518e4f8508cd22c3344d84d982394ad0c71365381ec7694229c5694f11a25c5295212a11a2549b11629c31cc91062dc5d8972bce9)
(br 101
(k 8 22 0x334708668c525c384b717621c608bf1a212e1322d4a11d22a4c319257c3e8890992f4b30b534430c668bf2dc16e4c8bf1592a45084b9923443b93a11a3a46496517e344a9a9a0cd30c5f8890de3a4950bd17e518334651a22245f84a992478b88b50b72cc6889912e284518bd19a568468e919211a3b8bf2a62b4519562aa2d4bb3942de7289d18654c5c8d11822245285a98a3245693609715a7295113a1fc3c86496a56c688b10b52f4136728a72a4598729162ecd50e516a2ec4c9da18a2ec2fcc127c2e42e4b119a2ac518a51362f4768769aa0bf3a44b90e1da6887493e304c7)
(br 99
(k 7 17 0xed2ac4389b1225f8b11722845e8c113e3242e47685094e15e688538d127c324c30d12543b48d0c91a2599ca25c1621c4ed1726682e4ed36429a29e539921ec5f8ed14d1522fc5099a1323242a4ed2e42fc768c92142c45585b9921ec334b914e4a86692e1926086a8af19a5a8668d517e4f9d21d22ac528b117a344c5)
(k 9 29 0x518a114e708a911a1722dc2fca894d1562544d85b89b2e44e94f384438ad14e13e2ac5c8832b24485f95e264548c9354e518a2cc2b65f8a30bf2ccaf86292a2a46a86a8c52e4384ab1421aa2ec5c88d12a55c578a12dc3545b8bb15e5887296a1c26486a94e2945689d0a72f4c10294c52ec558a112a20c3d8b10bf394538ad1722a44f8b33343545a8c91c22344d8bf142224608a50c12cc5189f15629cd10a12a216e5c8e116e5c8a11c2ac94d152584a795510e728a50de224469aa2b4558c918a344598a712a1aa519b21821823b89f17a14e728629a21b23942f42e4e512e1dccd0bd1a2324b50e5234b70e52540c11723849f0d929cc515a2642d4d50c099a5f88b0d91225b8648cd17e264e50e51b2334970e11ca364af2cc17a364b50d92bc7084399a1b23347093e2de3846496e1aa3846c8b71923449706c9aa5285b8cd2843546897e5d9d20b315a1564d8b90fe27c5388f11a344d90a994d2dc5e8b118a1225c88112e1124c99a16e1666a8d11ca1d2668c52a45a85693a28c2742c45088129e1fc3b84d8b7554285691a227c354b907d10e2e45095a2342e4569466c86c89b1c2314598a1334544588e12d4bf0b313a344548ab09f364a5026cb70973a4628b93346a8d906c9023446297e2943649d0d92acaf0e50e1364668688e92bc4885a8ad26c15a7494a314294709525d9da06497212e2644f89d0d12dcb315a2f43985994e172192518830f65f9ca2bc6287299a23c6a82045b92e0d9394b911223ca98d50b917a534c10c11725887286a8bd304579661a25345a8bd1023145789f166354334c1274e105c9a25345d88f1aa13a2cccd0d52d4508a53b4c3))))))))))),
(br 118
(br 104
(k 6 15 0x3946a9531721ca32c9d15e2ae3a45b99a29c4797e2dc384a30b752c384890cb274264a71362b4c70cd11a31cbb0e71922845197a12223c5195617231c739b20b928c1ec529ca4f8e3)
(k 9 27 0x1a635c34ce713e32c718db0d33a43a43a4c71a62ac9d0c315238caa8cf0892ac6d8698c73a44f96a1a63e8748bb0af31c5f8639962ac6d8b71c629c6787d2641ce698df17e27c6d87d1c62bca504d9a61a6558e70cf2d4618db0df38c7497a071aaa2345b8a91d26f9420852ac4888b2962ec3d88f0db1862fc558a70d32f423c991366f8748c31a629c34cab1322fcc70d318e35c739521ce1562fc659be36c6b8d3274b117716a22c4e86f95e2f4678d71262cc748a31520b553c6f8bd19e6382a4df2844d9720e910e558af29a56c2b8e30af2cca589114a2a45d88f05f94a6f8810df2e4c50628c337c30c9d0df2a43f8912962b4d504295a2a45a8bb17e224c90c70aa9461664f87f316698b91261a64f8c31ce1cec59555842056b0d316652d711062d8b714b16e3889d05995e1662bc618a50c231c64ae2166bd8b710614630c63ad61661ce5c96b16e1c5611ac28c748c31664882a54d2a658c5b85eab26d84087118e1dc5b8871ce1ce488f610e264479550e92943a4af0c35345e8b916a324498c517e508648a69a638ca594e0671665dc408e35d4c28b50ae21cb28a714a39c5b8c726c192748b716a31c36976668658a595621c498a31665743f8d50cb2d46185186f8932ac618791425c8598c32b41866593a26c17e578619222d44689922430ca90b92c4668c93942f4528b310e13622c308b12e4a8858ab22442e419cb33342ccc91ce1664e8ac8cb16208b5bcb910a13e4c8b513a33c648e72ac34c6498517253ca98e711a37c478b129a2d4a10649a610e678b31ce538678ad18e2c4468b51ce37ca90e913214a568cb2ec2e4a336413a4296f0e657446862946146a58a51522d4ac82e4ad2a626c498ab1462144795714e5345a8b1142294d90bf16e668398d92f4e1))
(br 116
(br 102
(k 8 25 0x344972f45c8c115a2246c8871423ac3443095d29a5d85d93211a479550972d4718728e712e354708871365544c8b51122b4608e32a425c7f05a9765185d8d11ca6984784996a5985994913628c7187299634c4498a12638c728b30ab3144487398254c508b51b22f4af0af0cb2a44e89118a2cc5689716a384c70990579322f45d8a326c354a90992943484e9722cccf02992614f2ac4e99622464853cb315eca85708a39c33d530cb5644c8bd0992ec7085d8a49662acb7a9a19e1125d85118a1b4598e126c2f4a50530bd57c4d8e10c71bc738a525c5a8d30e519e274a90a51361b444953344b7)
(br 103
(k 7 15 0x2a4589d6574b19571761d64e87595e28c5682a4569722bc4b85993a1ec7398e6b8a72be29429ceb0ca3241fc2b8e325c294a30a52846385493a14a58982578870f623ca687513a1e44496312e3ac6489b394304578832b225c4794d1661a42a45898e394c3)
(br 87
(k 7 18 0xe7152638c116a36c2d4d70c72b436cb31b21ce2c4718b530c5d86c8e71ae4c8758d91a66a8608d928c2ec758d91c62dcbd0c70c72d4cb09b16e24c11224cac953594ad9d63045a8b318e32c6c98a0c532ca48931c6152618c71622846c8ad1aa2ece5)
(br 94
(k 6 17 0x3055926c718db1862ec498a314218636c6a8d7192384a70c11b23ac718e11465285d93a16a15b25ca788d29ce71960a73654d11e11e628b7)
(br 86
(k 5 13 0x759ca698b30d931c618599ce18e648648e52d439c9b0d135c2ece30d91ce3545a94e1a6708db)
(br 78
(k 6 12 0x558c91d61925a831cb513657c6a9622be53c4d9ae2e47285598a658a91c636c6b96e15668832cc739c708d3)
(br 71
(k 8 16 0xa30b931c6c8b50b7394588e30c50e52e45247398e32439c649661ce508c316a38c70ada192294618d51ce38430cd30d51ce394648728e71942dc729a22e8589ae0b131c628d9062154338e52d21ca4b96aae8ae85aada354bb0e70e731c698b51c23545d8e31926c8c716e1b26286c9662c46485b9ca384324708b12d4718638e52ec4d0e70e11ce638688c73946d8728c73145c8708a51862e4d30b91a65d8ba16e294628e30e53242e4d50c52cc324bb0a136c708c31b54d0b50cb3643a86b83d9ce638658d71cc31c5a88614a728728c714e2d4d30e71d634c6a8fe16a6485a9861ca35c6a8db28c1ca639663848d)
(k 9 20 0x7387398e3146a8639ae0d5574b30c50d9294d30c716a30c5991a1a6314b70c71ce2dc6b926166728738b51c62cc6a8c51ca3254d0b51662c4709961ca2cc6b8c51ce3549b0d30a131cc118e698a65b8fa07d14d8d5cc12e36ac21ce31472aba196688d70e51ae39c650c9132448314e538c31c738b718a3446d8d30b735c71a9a1522e46282a4e731c31cb30c73946d8c1146468648c535429c5b8971ce4d8c30d714e294224c50b335429c7d1ce16a39c970b514229454a9a38c39cbb0d51ce4d84994632c618528e718a5b8feb78344e51962e4294c118a1d6538b50c51a65b87098e16e2e4d706b98e1a65b8639ca3ac2e4d523412c628d716a30c688c953425c28c5d89b1d6728b50771626385096e0da2ec719ce16e394364971ce31c58a9a18a2dc738c70d5394758b50e716e588538e7132718fa1aa2dc2dce51b21ce5a8b91d63048d0b118e2dcd717c1ca6189714e2ec5343296a17634ce70ab98624c588cb1ce34c5d8d91f439c538e112e2ecc70b736c31c5a9ae3ac29cd51fd5f0c714e35c32c5b8c31a614a6b8e15b434c598d735431c628b507d39432c72966354648e157432c698c918635c34c6b98e2e470a9a29a31434c5a8c729c31ce516e18e4986c8a635430cc91662e47091a1ca7181b2204758469a6538538d91b42dd6d2aa5344398a354718a58773942cc538b531c5f0c916d1f4689652aa30c528598c735c3ac6996e38c2dc6396539435c539aa14a18e6b88113618a2d4718a529c31ca30eb136294e50639ca618638c12cc2cc548b93548d0b30b531c5b8a91b616a6b8b91aa16a69a9a18a34c5b8b51923946585a8d935c294c30a91666aaba3785b8b518a394284b31921921665a99614e4d8db0649ca718629aa3847f05898e14d0b117cc75d4b185a8f21622d48b07e1bc534ae95216a31cd339d4f))))))))
(br 114
(br 108
(k 6 17 0x1dca516a1c65488f1ae18635ccf0a51fc2d4970b514a4f87095a39c30c708d72e430c6d85f1c61d46b8a31724e8b106199633c588e713e55830ccf1ae2c47387393238cb30db15633ca1)
(br 100
(k 7 14 0x609c23e8609861bc458508e11722cca30c115633c718bb23c2e4c50773445a833cb511a2a2378a68bf19e5485595f314618d132c39c3045d8a9524688a118a30c5c8cd26432c5a8c30c328c688eb1c23345893a09934418659982284244b518a1f47193e1562fcd5)
(k 9 28 0x32c284b71861326784c9c636c36cd70df19ea686b9c213238c6d9125a87304e96e38c638db1ae5c83846d8d72e428c511c632c3890a3ac38c6d8cf05997e17e5c90a1ae5d8598c30c32e4438c71b63ac678bb24c38c708db10e35c3291a25c2cc719961c635ca10e139c6f9820ab1d6738d716e38c6d8df0d72e45184c8b722c33c9d0b31322e44385a9be36c4e9c24782ccdb1ae18270839c9919e0b3244b718228ccb0cb1ae718eb2b4b5156554a68658bf26c478658c32dc1666591a21c5784e94230430cdf0598b732ca695a2e414b2ac4489d32c438c31722bc234b339c2ccdb0cb38c19638cc30c139c990df3846b8eb2a42e4518c119e1ce618678c713e304509b61424b8b309717e35c438a89ce18621d612aa2c252cab0579862646baa61862647b18e1862a49b0992b45099618230c658ad166718e11d652810a6798219e5b8e31b616e384c70739825a8678e122c508ab1be58836c759661562dc338970d2186488eb182156408a532c156499c21963a84d8b71664686196b2fc3042dccb1f436c5f8e154c32ca10db2e47199a17e2e45484d98616e6586d91a27c2dc658a10a127ce30db1c64785a842ac6284990e31565882e4b717e27c2fca13847598a1862e4528cb1be2bc508890e135c2bce718a0c72646596e1c25a8619761ce35c5a8a12c4759a20bf19a5b436c719221c62c83491a574608d15a43f89f0bf1e42bcad1c21c24d854ccb0b72c42dcc10f238c38c9f15a2ec2c4af0e1345490970a89be5586895e59438422cdf2c42bcad17614d2ac9b0df1364f9721722c4478e1352344a50df1ae36c7187119a33c6594f0fe23424c7095a2744f8a5182344890ad19e2bc5d93219e2dc544ab0d73444e8e10b92245885c936136609523acd5)))
(br 112
(k 9 28 0x598c517a2642a8ab0d52e436c7395a14e29422cad29a23c4c8ab32c2fca789f1661b2568a507909f16e324911b25e8a134c15a324cb0b3354738e31ae4e82a25f9621560de5f8cb1a620c54c9314a284bd13e26c2b5590cf17a2c4b706c95625c5285f9622745b8a12e42fc9937c10e29cbd1621be2fcad19e17a4985e8bf2ac2f4c90a719e5286f9721c633cb70971aa629d617e1a2698c918a2cc18a718b314e7586d9562e4618628a7166324568d71aa2acd928c13a658b71a61be554cf14f14a29cc91ae1722dc6985699e35c89024cd52dc678d71923f85c9361a65886a9a216229c678d72fc2fce72a429c15a4e9b25345b8718a7166698569a22c45e835d7d37cb50a508526c5f82c9722b417e4f8e715733cb10b12d42dca789d12e2e45289b15a7184d86f95a2d45c9b21c6518648bf16e39c6b8df2a41a6568df11632cbd09f16a2dc5f9661c633c6b86792e27c5984f9961aa3e8588852d427cd90d7274c5304324ab29a3ac448c129e52c5289712214e4d9671b65e95d0a70972dc608cb5242855b15a1b63a86a8cb0ce36c568a32ca3ac6993a2642746d8ad17e244a90fe17e1365b85b94e13a4297310220c55cad0d21aa508c333c2f4658c310220c508b51366c8e304c89b2dc524a514232c6c89d0fa16e2fca707596e4398a344cd)
(br 108
(k 7 16 0x629c61c66b8cf0a71421466b8a90cb2ac33c528b12e435c9937c1ae6289717a33c659d6618b9162284a48931ae3ac29c1ecd738c6993a17a136638cf2b436c35ceb2d435c35ce31a62ac678b90cf3ac37c758ab2c45a8c327c3ac6d8e3196314618558c3344548a133432c5989b0eb2b42cc4f9321c63ac9d15230c38c930e3304588718db162508b919e6a8e7)
(br 106
(k 9 21 0x1c62f4558bf1b6618bb0c51492fcd10a7176314910ab1a22ecc48a52c456c588abaa21e46194f11a2842ec9f2c638cb937c649721bc5288919e1cea888d1b65246f85e8a5091142578991762e45389d38c36c20caf1be39c9316217639cc90df15e3245f8b91ae4d86d96660812e1d4309b62ece70fe24c5f8a72b6314a88b105897218a5787914a524449531262ac539be16e24c579c6698418cf1721862e4bb19615e698a52961be488b119219215e324b3132284559ce35ca902f4e734c39ca913e2c4618cb19e3446b8db1c62ecad0bb1a633c30cdf15a36c7199a0ac95e688b309117653853abe14e2c49714a16629c37cb10ee2ec29cbd39c2c4598609a22f45392614e18a548a52a222c588f60c92cc658d714ea98579320b132c3446295e508cd0bb12235c5e8b3132166648cd2ac5ac5d9531421926296e17615e688c6952544a988919a2745895a14e1664e8bb1532ac41853a922bca889717a1920a7334b31565446fabe284588ad27ceb)
(br 104
(k 9 31 0x2f46d94b19a5e8ae8a72fc3594f1062345d88f13e314509461b4438a93ac28cab0d202f8db2bc558cd1522d4eb2b45b8c71ae0bf15aa48559ae0338e6558eb15316e5d8ad08134c274b90a728cbd0d720c1d4be85590e564418a90de35c5391e15615a538449ae10e2bcb71521c4930eb1122fc6b86d2343345f8d71164d8a48832b211e518bf2be1f45489b1ae24d4f08f13a1ccdb0db27c28c5688d13e224548db1724c9be15e37c6b8579823141be6999b1823144c8a32dc37ca70ad12236cb538c13e60824c5098223ca70d72945c84f8b519a2e463aae214a78bd1322ac4d88d0478b914e2ac528a134c4c8cd13631cb739c38c284558b506d1a45f8a90e315236c468fa1564c8ad09d26c3d8c715518e5c9be1c6528d705b98e739621c6284738c71d61d6548bf0c72644e8bb0fa648668b91ce172498710b927c39c53a9e16a274b10a7162478558d60ea2c4a78b913eaa86697a19a5083695e2645b8e30e72945d8ad192658c3)
(br 102
(k 7 22 0x1964995318230c2a4c929656c488c71361225e8608b92643045c8c72ec264ab39c39c699420ad39c618a116e3045499e31452855ca689b36ca78e713230c264b91962fc12639ca12f4539be0b533c4c95f0fa234508c90bb39c498599b61925c829cb3176658ad0e705b93e658bd1921f49d08d14e2943a98a758e3)
(br 100
(k 7 18 0x568b516e608a318e16e6986097a698bd0ce1c45486d1362cc508cb17e2b46b90a26408b26c498c314d08b2b45e89f2dcc70f22a43e8990539c60c338ccb18e2dc5f8a11322f44f9820ea36c304a715a26c4289934ce70639ce32c6b96d0932f4558a30e32fc39c4b91a11a2d49f05a9c631cb71767585a85f85b9ae2f4379d628426cdb186182538c71a64e825ceb09f34cc5)
(br 98
(k 7 22 0x2dce31462cc5d89b3045e8691861c62945c95d1562c4618bd0da6986091e1626b8a918e2bc678910db1322a45d86d0db14252825cc3136588891a61862ecb937c15e38cd718e1461826b8b133c5d8ab0c18b91466b88512e5b8b30e31591466f97a758b886faaa2c45d8c118e2345b8ab13235c679961be33c33ccb1ae234608bf15634c9f0d71a636ca7)
(br 84
(k 6 14 0xbf3042b4264e738c38cdf0e71be5a86d98e2ecc11c626c598ab17e34c5b8db1be5887199e0b119e1e4cb1be274568c71b634c16e5f85299e17e738df15a2ccc1156758d7)
(k 9 25 0x1592f44d8991025344789d05b89917a6196a2845188d15a32c5f85a89b12e30ccf09b16a30ca7304449c631c16a214579c669815e6989d14e1b43c8a114a5444b88b146719ae1a630c4c8a114a27c5680ad22cbf186718bb12e2ac1ae568ab16e30ca69a633c38c679960c312e2dc438a50ce2448b09732c2fcd315e13a1ac4b8b728c2fcab2e42ec35ccb0bb30c5585197234c5b94229c112558b90cb30c5d85f9c625c508d32c4bd0e3162264448ab1762fc5b8c719e29c6b89f15a36cb51366f80fa618a113a718df1a631c32c9f0d31ac29c8f0a535c34c6f8cf0df1a6479722ac2746913619629c528ab116172238b30b235c890e314a2743e95b13629c598db15631c348cf2441c6608df14a35c389321c62ccad0e32a222c488af19e25c6b8db18e2846f8ab11a26cb103c87f2b44c89f0fa15a4b8698699225b89d09d2ec53830c288672c45c8991222a6698bb37c31c698699ae1624c8e3304bd0c70ad34c34cd71b61be1a65b94218e34cbd0df1b64f8970b11c66096a73839c6f8ae94e264369612aa21c37c9f07f274cb1a613a678a50df36c2ba739261961be458d32b40ab9b66b88b12e39c348cf14f38cb72a237c32c6f9621626985b8df1ce33c8d06b95a37c5d94a0cf32c7d06796e2ec639321b65197215e2fc408931a637c738e30e332c39ca70b71be4486fab617e35c5c8931466785b8e7196284468cf1be4f82c4d72ccc106f9c625c2e66f94f172678e717e1262e4c70e313e2cc5c8bf1ce2747f07f17e6987182ecc732c738d326428c2fcad0af2343e94f36c19e4f84c9b639ca72f42f4264db16633cab0e71be31c32c5f8a112627ca499e1265b8b91b619636ca30c71b65685c8aa98e55833ccb1662342cce713e2ac6d97a14e2fce32d4eb)))))))))))),
(br 117
(br 105
(k 7 27 0x5c8c310e1fc4f85495a1a43bace32ca495311215a6a8e11721524989914e638e319e1722dc638c915a528569422fc35c518ad19226c578d52c4324db1a21422bc6b8e72cc2ae2bc3f9aa62831ce718a2e4428d11421cc4f8cb0d155c2bcb30d12fc2bca50bf18a678739325e8ed)
(br 87
(k 7 20 0x19237ca38b9106284708e31b21be58842895142364cf0b11c2364a50b11b2538b304d99e364bd0b139c688738a530c2b46f8d91a21c25e8cf0b72e42b4770b7254345471662c45398a3b43146c8930c52cc558c30b1284658588e929c29c991a23b4d5)
(br 69
(k 8 21 0x334a70a718a2f43a4c91a20c92b4e71c2638628e71c2344648688b937c669561c2364538d12fc29e6a88f1be3a4688cd2cc37c638c91a213c5c8cd17e4d8348c919a3542b4d90c739c5f96e1aa3a44f8bf18e39c688cd30c30c5f8e91a2334db0db166364538ad35c768429c61831b25685c8b52be3343e88124c31c990d5284224b30cd29c3845a89b19a29cbd0a71b23345092a16e2f4bf0bd1726f86c98638c7699619617a5f86712a17eba8932b258c408ab0b53145e8b91525743a92a10e2f45face2944086fab2a383c89517e2586f8cb20c6d85e8df27c264688b711254c4a95d152748d719a1962d4738c514a1dca78c71a22244786590654c6d9422c4cf)
(br 60
(k 8 22 0x468e90e92946b8e313621c5687494e204214bf0d71ce2fcd90e714a31c569321b6186b189310227c678e333435c568df18e27c548cd126588668e91962ec508990fa364b30df0e33344f8b33842926f8c70ad2dc4086391a16e31c950b733431c5d8e926436c639ce18e5c99219e254568b91d22fc2647d1b22ac708648c71962aca90993342ac668df1962ec738c729c32c6f9665e82f4b317617a5688118e2c44785694a18e30c5e90a1c22dc6f92a1122f427cd914a31c588de15a74820cb31622f45688f12a5485b8ad26cd50a89be1766a8c70d530c324639522ac6686f8d910a324a68cd11a2b4b709b1be678a7314688ed)
(br 51
(k 8 26 0x6a8d118a166738a68e72eca38ab3542ea6a97617a668a61aa17a5d88e1663348f17217639c831620b3354534cd0be28c4785c93e358688c911a3844f9120b13545d8cd26c718648b337c334990d516a384668d11c637ca70d52947681a4cd1c22344c8bb1c6364528ed2dc384768bd14a37c688a711e3a4bf0b518a2dc2d49f0a52fc588b90e91aa538498c537c739861aa3b45e84496a1be3b45e92623c748a70e314e6187693616a5b8409ce6584389316238c5f8ad1762e4769ae0a396a658bb11e1dc468ab14e1c63b4658be97e2ec558c51865189910a0b52fc628d919a2ec5c96e17a3345a93e18a588629be19a2f4e91a26786f8d11da15a3e85693219a324b30bb1bc3b466aa219a364b70991ce618668ad2acdb)
(k 9 31 0xa932c598ab17e16a5b84f9b22945886594e30c31cdb1c63843247198a0c92b4324b718a36c659ce196324d719a09b2b47485098e2cc4083a92a14931c9f0a72c424cd719a6a84a8bf0bf2dc2f4629462c426c3b88f11254ce91ae3346d99e34476838c5f8c510e6786697a36c7094f10617e568668d21a22b49914923c378b31861a2508628a12dc26c4089339c4f8d704f9723342f4a116e1ce569550a9324619960c316e1f493176152628588c722439c9b14a344d51da658b30cb2842e84d11e5342c48d0b52644185aab2524558a70fa3a4708a389929e29c718db1626687393619e38c254df1623a45b89b1323845397229238c6d8bf17664823cb51612844d9aa1422ec638b91aa384a50e71aa2c45d95a1c61866a8a99361424a8669c21ce6486fab2192528cf31433c354e714e196708a51592fc4c86f8d52b4384b30b33142fce92f4688ed5d43245a8e919a1ecac8739422e45684991a1865286b8b31d2314618b931c31c6292a0d724ca90738c337c629491521ec4d8c91aa334b10d516239ca70cb264314599c21aa3845893e14e5f86f86f8e131c648a50e1314314b315518e4f83f9323347497a1d2264508a919a6d8659c617e27c7089b09f2e42e4e919a172528c50cb13e54ca11ae36ccf1da345510ab8c92dc314ad1423a430cb116319e38cb90e329458c990992f42f4629873842f4558a53542e46a8b129c768d121455))))))
(br 115
(br 111
(k 6 12 0xa58e11aa51a9e538b31ca0e24f9721663346d95a1aa578cc861a921964e8af1b65485c8ab1aa36c749621522e4598ad15e26c2ccb11161964f98a1622e45b8589861464c89f0d51b6598ad2842f4668e91c224cc7)
(br 114
(k 7 16 0x30c5d8b53044e88d1661a2304cb0b30b32dc6091e1822c4709561865c8608598d132c384ab0c11e46d8cf5343445d8cb0d12cc678658b71c25a8599622bc6d932264cb16e182558db1062c4274559262e43245892a2844d8cf1fc3045b8b10b12ac598609922042cc790b3182448648c129c304b90c92845e92211a36c4c8e11662f45c8a12b4142608b311e2e4558ad17a36ca3)
(k 9 26 0x18a3a44a8d50c527c768d719e1965585a962196538e309f14e6485c8cb1c6ac8568e91964d8549861da5b8618e913a5e8678e31da518d10a3284cd0931d238c558538e315227ccb0cb2542d49d17a13e6b8718c51961dc4a88b1c227c6b8bd20c35c5793219638c3b88f12619213a718a9126539490cd0fe588a880baac9c624c4495b162265472bc38c588bd1325954d0cb2acc30649c627c5e8ed2dc32c718e91865c8669422926a8d10931c238c2aced13e2f4688d71aa519820a338c1bca70c12ac6a88d16653c324ad13e5246784f926192578678890c929c234e31665c8658599c64c84f96e19e6182e45b8fe172b484915d1aa2649107f0752844d95129e30cd889f2965188b050946678a91565e8d134c1d238ccd0e31ae2dc76887156264a48cb126608668e326c38c4d95e126708418bd03a92a24ca89d216e4588d1326a8678d511a38c499621a632c6a8ab1da3847193e1c238c6a8c317a6286584f99a3543b8d319e1b44a8c314e2c4709721a6598b52ec1a65b8a31762b4db0b50b53a466823cb715a2d4c90310aa2a2769621832c42dcc91c6a78ad98a1362c4bd0e91964f82a25b992334768b518a4085d8b32843a47d0c91d22c43d94719a3143247495a1d2558bd1b62848b14714d28e61cc919a2f4c302b56f324d30a49a61a6508db19631415a648bd1d2ba8b12a432c2a4599d238c2dca113636c698c317a4e828cbd1da2dc2f4c91621064087492a1d2325470b15242849f1262ac628d997732cc11a2384c7)))
(br 113
(k 9 26 0x518aa996574588b912a534cb13e53ca694712a5244986f2dc478a719e1967686296614a2e47097e698b513a0594850fa24cb513a354274a52dc7686a94228e2c47499e1423545b8c526c2e4cb06499e354a703994a2841b652a9e28c28cc508f2d45c8698a51724e8709161623148709d3245997e6082743f9860c92fca10bf2e430cb70b72c42742345c8fe22c589561722ac5888d13a2fc30cb71b42dc5f8ab09b1122545f986294b5053992a682c4c916a4785f95127c2ac2e46d14a1744285f91a142192558fa2642d48f09927c589222cc3244d946728254d51da2d421c354c30c31722d4214b71da385590d51a230c5b8418912d54b1b62c45f8cf3041065a8e117e748588cf16a5585b93e1722ac5b84a98636c5f8b13944e95e0b9354698bf19221c13eaa98a1823146496e16e768ab8af2ac3544c9221da588578d530c518698c31923b49b1c22d4bb0d514d1c2628a70910c53246986994a27cb70c52fe5987283598a2d4aa89110e5f8d13643245f84c9d22dc3584c90e0d632467a9e1572d4bb16627c17e5a8e90e92e42d45c8ee5544386194a3b468a921a24d8749520c12fca695711e53c6488317627c678324c1274a10c907755c4294613e224548b711e29c748d132c6c85084397238427c708a117e5288f0e126c384b309f2a45a8cf314c70bf06594a15e32c9f10e5544c84f9561a632c6aaae29cb90b91aa5985c98e17232c639421b23449b0951421722e8791362fc729863a410a2ac578a513e1d4d311e28c728e91862846c8d12c42746c8d51d2548cf37c354688d30a12fc31c850c726c34caf1620a52fc69946166558588d52ec3445f92a1d25c87499233cd7)
(br 111
(br 99
(k 7 17 0x448a1196384688518e12e42e49f0c51c2344b70db136568689562cc344b11da3a41b6308d71422ac588b31c22e4658d10db1a22e4708d71262ae24cc90a126c768aa3a5750d10ed32c708cf0e12ac7485689f1562dcdb22c32436cbf16232c3e8d11722cc768e11ae3a49d0b11923546789b1d236cc3)
(br 106
(k 6 16 0x588b31262ac6688d0c52f4a78ab2f46c8a99a629c598c50de5c85590e1665485c93e16234c598d918a578598d91b6508d70629422e4274990a927c5595b1b6618d1)
(k 9 27 0x36c2dce11a235c192578a31522f4ed0b115e628e90c51b23446d8ba99a34c6b8698c91a23a46d8ba99a0d12dc629363841a25e8c935c2b4588e91465f84f8b11a22fc518c553473051992142544bd32d530399b618a648e11b21b25b8850c52c4384324669b635ca1076942314cb07b1b619a6290218a2fc1f4629b63647084f8c532c3b4658e11b6508658bf3942fc9915c7494a0e235c3e8950bf36c2f464902344768e929c1ec628c91d217e2a4ac8e5106314688cd0de28cdb0af1d235c548cb1b628c890c91a24682bcdb14e2f4688c50de1a236ca3112318578a31d2334b10c918a33418a294db2fc688e926c0f6508d10de6986d8d12642f4629592ee56c658e914235cc323c17e6285f8d90a714a584db1623944f85b94216e769922f426c4f9ae34c324508711ae27cc30c51b23b45e8bf06930c528d332c13e36ccb384748d12742b46b8e90bd11230ccb1b61964f89b1622dc30ccd132344ab0db17e2c45688d1462dc728ed0af2965e85893e1f45d4cd09f16ea785e9422ac3b45e8e532c2f454ca10ed2b4669ae1a62f4729c23a42f4468b129cb334cb29552c2564528b71422043b88f29a2642846c94629c394c91da3a43b4b30d31922ccaf0e91b253c9f0ed2ac2ee5e94f09d28e254548a52342b8c913e2cc378ab32c314c89752b219c4186293a2b6648e50c51ca518628c91ca3f8509b217a5484193e13e394b30e52acc30d90d929c508a90a532c728b313a264e11a25c8688e528e3146c8e929a28c344a919622c6988f0c91a65e85e8d11d228cac8d31525386d8af15253ca50578db1322a4ad2ba22c3f8d1196534479c22ea3144d8bd3343a46c8e125432cc30d90ad38421ccb18634c748cd2e432c384b9186394668d12accf)))
(br 109
(k 8 27 0x3a4769a61f4a7867956384648a113a1d2196284ed3043549b0e936427c4994914226c708ad15615a678c93343844d84d9423a44c8a70cd2ac2acd917e324a50ed1a633c5b8c1196364508d528ced2e6264a489513a1773b54d12651c598cf15a15252459893384748709362c4688c917e29c698d92bc334d70e914a2b4508c510614a3345f8d115a1a6478a31662ac539da35cbb0bf0e934c648d716e2946689b1c26382bce11666182347089b18a558a10cd2dc2443796228c2cc990b12943849f0cd19624c6c8b32bc2ac6a94e14235cbb0c114a29c304b330ce5)
(br 107
(br 106
(k 5 7 0x728d115616a749ca2e4608871a2708749862a6384cb)
(br 102
(k 4 10 0x394568d119e2ac6489d1121f4518ed)
(br 80
(k 5 16 0x394a510e2bca48ad13e2e4cb1c223c648729b231c15a7298230c688b3)
(br 69
(k 6 14 0xcf18219e34c6c8b53a43a4c90c91ca364698d127c1d26088717a2cc5b3a46889f2922644e8d317624c729862fc5582f4d32a61a2728c10d32743248f0c12945f95a0a713a24ce91da384c7)
(br 58
(k 7 21 0x1d23845889f13230c3b9812ca15a2d465aae1a23b4630d115aa48a497e0e9304304ad1321ca0dc9d09231c6590a1823a4688bb1621825685891a18e3686194e2d86892618210a24ce9292488748cb186598688e52ac3947695e1662d4659b218e3b4c9)
(k 9 23 0x419822e4528930e22c4559d22044881f49f1767085d95a2543a4c91492be5bcb48a68ab58c519590c72d44888314a574578bb3b4689b230c5e8732de2b4698579822ac648931760bd15a698bb2ba1fc5a9da16a15a678ed3843a4708659b21a6558bb186368d12f4748ab16636427ccb5254732cae94f1b2345750d328c324658bd15a2ec688da28cd3176344a786c96651c2d83f62c394698d11b2578658688cb394930bd19e21c5d89320c32c768659ca2cc68abe0cf304689361823646488f1a261866c98588ad17a304728c312a344708c92fc1ca2e43789313e23c56b262ec58887156384688c98d1364749320b53a44e8a50c309932ce50e231c4a8ab15a32416a748b90e51f464895087274418af14a2b45d9da0b928c638d3192364364698b094e16a598890bd30c34cbf3a42b4749320e84c8a538433c074579d22ec729821a6172658ad13215a488c918616a31c698c317a2b4e907495e6085c8b513a3b4e112468afa1ca34c688638d33a4304304e956430431ce920c3447093e1ca304688b62cc3a4ab0852ae6187485891e6c86989d1c23446c8ad5242b4af0e11ca364364a513e304568930b533c3649b32c18e74992b386089f17a2d4618ab14a31c768c91a21b21cc30c6887714e608931665244c86895a23c698568c92926385795674aa21921822cc3a4a32c4a38a597a1d2538e10d12942cc990cb0e51da5195317e162294519d2344870bd132324528d12bc1a6768e516a324438d12b421c398d32741a6a98bb0749b23b4689721d2598748ed176384770e9204394cb0d3274930e90fa394394ed0e92641ac630ed2c4304550bf3846893e1d20d32bc639da3447095614a3045c86394617a538670a357c5d8b10d123c3a4ab17e2be5989d30c5f))))))
(br 105
(k 8 22 0x2c4618bb10a554d50cb2dc2e55715e2fc2144999e17233c638bf162569d21d2304628c927c5985782546a89f224ab89b2f4354d90b72ec24ca914629c16e568852ae26c5d96317e1e4458872aa29ccf09b15215e5e8a71b228ca50d91aa4c9c217a3147482795a1ac7b1d2608a305695529453922204548328c512a378569121422a426cbd0f2544458bf176314cf08f0f621433cc13243a4628890de3245190e1b2192538bb0d9524448771462cc548af2343a4638a118a58813cad19654c294c515231c314b10cb20432cbd0cb18e518af24c29432cc11b22a4314af0cb2f42fcbb0a917a3c8628812c4314c90732549f0bd1533142963e982294a688f19214a5d86296622cab3b4688e5)
(br 103
(k 8 23 0x609823244c96b17623c5f8770c3274388790c3294cb0bf18a5186593615e588578a52b4e514e34426cad8a61ac628890a918c398ab186142498a7334a78d90c11720da2bc4e8772b4658bf1a230cbb0bb0a93347504e8ad32c5b856982565470a715e364830bb12a3649f3846386c85b8e524c1b21ec9d1ca304cb0d91ca558728c914a418c70e12ec2a464863976394a988926c26ca33b414a254578b93045488f2b215e728c72a2042ab60ea12a3797a2e49b17e29433899077126214713344586394e30ce9)
(br 99
(k 6 23 0x3b43b4b71564e95d1da19a274b516219a4f8ab0cd3542d4c9146196324a70d50ad3248503299a27c6496e19208932c2096a3348b18216a3347d3a4354a50cb26c2ccc318a3446c8e1)
(br 97
(k 8 22 0xecc1324b354caf2cc4e8b714e15d264bd13628c2cc578a325460c669566582044c9963245598a17e5285e8598a5364b93945085e8a119a5d88f1a23540ab0ea5397518a344cd0b939439499050aa6364910b916e608a78cd2ec2dc5f8cd1aa2ecb50c51ca2ec5b8d11562fc9f0cd182364688ab2bc0d52aa574a5a8e4a8d113e18529cbd1b23145a8af1ca2ec9d3843645fc578730c12ac2f46514619232c9913e728b70e52cc364d50d916aa682dcd90bb3548f17e748b1)
(br 85
(k 7 14 0xb719a2a46c8c102d4e532cc90d93145e8578c11322a4598cb354588d11662a45d99a3646888916216e26c668cb2f432c9f09514a538729aa136354ad3a42dc658b30af1c2324628d13042945c8d11926c8648e109b364b50e529c2d45c9461a23146c9762c4ed)
(br 118
(k 8 22 0xcd0e926c26cc11a21ca508c907288f2a258c9b3646494e609d22dd53142708a510e27c628609723946a8d11b2578608c91b23842dc850e15744f8a753c304a30fe1b226c2e4708d128c7486a96e1a2528354d92b4bf07b1062dc14a5b91629c9d0e10ad14a154bf15e14a7284f8d13042bc5ca9a5245e8224348792922fc3f9ca508728af1b2304a49361b23a4b532c2a65b8b91a22047485c8d13543a46a8fe1b23443b8e91ec2c25f8c51a2354a314a13a6586f24c3244d8c115e192728c51963544e94f0c118a7084f8b916e524498e904f98212ca486b3243a49b08517aa584f8e95642bca93343645b8668ad354708cb284354364b713e324708811d25f9662b62aea4868a9e14655cb70e11924f818ce112a2dc748d152c166468932b4244b105799216e344cd1d21d25fac21823a47088d1a24e84796a1c230466865926274628e5294bb)
(k 9 22 0x5d8354d91465c8a514e2f4668af1921591926c84e9365845888f18a25426c5a9721ec608608c928c3545b91613e5d97e0bf324b30a30d93542bc870873242845a8af14a12c6687b51c3145093212207d2fcd91325b86081a4a11822f4ac96a264284c919a4985e8c92cccb3946886a96e3946a85b93e6288f29a51c538608cd0ee3945e86694e2a44f95a16e2e4a312a18a50827c6c8cd29a5d92605e9ca608a914e254518a110e3546c9663443985389f1a22e44a86c8c119a2744398a1fc2bd5d14b13a1ccb18cd35427c9311e2f43644589d14e1e45d89329223c5eaaa19aa685d96e284cb09d1b217a538568a71d4318770b720c4989f1463447b0c50bd1ca608d50fe2a4668d126c0935244d9630f254cc11426a89f1822925b89b11a28c1e4519022bce51720633946697a18aaa87291e05ba922bcc12cc5246693219a548d10314c119a498304c510e408b919629c479765f9c20e22443f8d91823447086a94d3343342b4e12bc2bc324e509b334408d10d92643446a8b127c2d46494e384b315219a13a5e89f1521c2608d12fc15f2bcc913a5644986894a3842d4598af33419272aaa15e3b87290215e4f8b90cd0d12947297e19a4d99617a2e41fc2f4930cb2744d8893342e45e8a5364394a30a52ec334af066976708d104499a2e4c92dce9))))))))))))),
(br 118
(br 104
(k 7 18 0x1ce36c6584e9261ce6c8669161ae5486c97e1421c2668d92bc274bb0d91225582fca51472bc488e10bf2e45686911e2a46698e2a62e42e4e527c628d52acab9510e752ca78a114a33439cb908f2745485591a176538c7304648e3)
(br 112
(k 6 17 0x14272942579121f4548851220d919a2356125c394668d929a15e47aa61526786d8e90d932c9d05d99a394548b52942b46286595e19a5f94d11e3d8ab09d2c4274a317211e2bc4888513a32c15ca51722d4c1)
(br 107
(k 6 17 0x649be5e8cb0c92cc578ab10e314d317615625c2f8a52d42d4a319a15a2d44e8a310e37c669120b32ec6694216a37c6691a1427286697213a2ac518729723a4b1)
(br 102
(k 7 16 0x2bc3a46b15e7484f97e5ac538911ec3a54b03d95e25c3e8bd18a39ca10b71d2364a58a11226483a5531531bead8a48e9294b094d34c5c83d96207b2d640891162314549461463145c98238c1d2698af046906608a314d2c47187393a31cbb)
(br 92
(k 6 19 0xbf16a5845096a36c4b8a32be1f432cab0a5b2e58c6d91a0b252ca12c2608a71622b4a48bd12629e38c5a8df19e2bc5198e3242cce5)
(k 9 31 0x13e608a913a18251832c408bb2b43d89518a2c47195328e27c39ca90d91552a4748fa2144497e1be3642fcab0d2304398852340fa56c588e91c622c364cb2c25f833cbf19631c6f8a71b64382c4bf18e5586a9820d915237cbf2ba0bf2a4608a316638c6d90e17eb18e9156aa8638df0e72ec558c11b6a787357c33c6a8870d222c739420a31d45da96608e714255ca98690a153cb194928e0e3554b11d21126c859952254498790cb12a364448c131c364609020d231cad1560a73043042ec429565cc28d4b152628c71b2176364a10c518e2ec548e91b23c8ad1f42cc2ccad17621c428c718a398558b31261e44a8c71d251c568a923cd30568329661025183993e0f425c368f231cd32aa21cbd0479a61a46d8810ea5441a6658e630432c608a39a628c6d90e09d3646d92e09534cab0ad31c0b132c3997d2d2224a994b31ce90db354b50659822d41d25a8c118a1a43145a8c7196428cf52c2c432cab5542d4930328e92ac3e9b235434c6087496a2c85586596a3885a86294e3b8629521a6554ad0ab23c2d4bd0b50c5146609ce19639c438c511e17a3146c9a62b47b24434c1aa2dcd91a6142568738bb2d4354738c513e2d4608bb2a42cc5d8e91aa2248f15337c730852745e8748d51ce37c930ac8e7142544214b70b351cd91d234c34c9f21c12e2a4b30d93044e8d30ee2245586f97609d364930d327c748bd1f42dc6786798a51c3d8e90ee17a478d51ce489920931666485d9421fce50d91ce37c32c559a63a451cbd0cb2b42b4b48c118a32c7389d2ec304698df2d43046c8e321c548cf0449b239cb709516a638638e93542ec678c729e34c5e8c51aa2a4b30d31611ec5d81e4c5284658ab16e5f82ecdf36c2b4679ca5286d8b319234c7489517a364364a30d331c304cb0df1d232c5f8d914236c4f96a1b231ce50d916639ca3895354af))))))
(br 116
(br 112
(k 5 11 0x1522dc2a4d33445f8ad2ec2746991214f2a4ab1451a64d8594cd2bc34c6a94e27c588b9)
(br 102
(k 8 21 0x4f9960fe568b91762fc5e85d8bf5542b44709d1c43185c8e318e2fc448bd2342ec468bf28457c6595e1ce2bc1ce5785795a1d45c99e2ec5f8e326c53c5145796f31626cad9961b4678d515a38c5e8bf2a42ac5489312a2b4a48bb19e2245087f2da5284989b12239c718cb172294c509b1762acc90c518e2ecb505297617626c952b220c36877152394d306381b93e25457873a8a2d4cb19e2242ecc916554c32cbd2aa28a54c678eb1563645a93616553c479532a4594658bd16a528ad86594a688678d129254c558c52fcb7)
(k 9 30 0x554d511a544458d719e196354ab8bf2a25e8458d52c45b9d619e2c42c433cc919ca885095a11a544408a89426a83f88d19e2dc8b0bf314c705694530c469471362cc33c758ad17a2ec3c86f10e23ca51265242945d8469662f4ad9922dc3242ecbd15a3aca11620c75b45e9720a12ec598b90f62244894527ce51470ab172628a507d2ec508e515d1ae3146a8e52c4142638bb1ca314ad04d95a3149f34c3243946995a194294810c9234558b305697651c599aa1762cc6490a14a14a728a495a2d8d10c91a22b48b0eb18e34c7297214a5b86b8e51aa344b10e51ae4f8728a70d50cf1a2539d62e45888d0468633ad5713e2dcbd1ce4b8428a89962ac758d50bf2942e4e50ab18a648659761723ac7296e1763acbd1ce35c6993a19634c5d94f28e24c638678d325431c678a51a224cb713611e628638a899e53869a9211a2744b9aa126568628a718636c5b8bb14a5e8418eb394738d72a41d66494f19618e5085d94e24cc90cb5943255914f2cc52c8f0c9166a494713e7289d0e52a432c508cf21431c950e526c698ab1ae1421ca648cf186514544bb05f24c5f4d31562a42cc9b0b31864b8638bb22c33c9f13a6a86b8e513a5b86a97e19e32c32cd71ca3545f8c32c4354678a715a35c6489d17e23ca98c311227c5b8e52f47395e186314aa8c90cb23473823c719161266498e18e698b908d126126a495d3546d83acb335c5b47294a28a31c598e31b63546b8d31ce4e8b683698e3946a9421721a6a48c91ce35c6d95a1ca2ec5b8eb2f431c698db27c18e59852cc732c31c6a9a61aa728bd1b65796a16e0a535c738e51963543e8c52c251ca2836962ae88905b96a35c698e72742cc5ba921ce56851cd51662d473976196a787387395a2dc9b0b718a5585b8d31962ac6293e14a53c628ad29c34c6b8ab1ce2848d05d92e26c29ceb13e2c4bd09515a284aa88731cd9)))
(br 114
(br 108
(k 4 8 0x35c658cf0c92cc568d116e39c39ca5)
(br 100
(k 7 18 0xa99be30c2a4e10b333c2cc8f1ce2d42cd4d28a678d113a22434473aa61524684e986186a89961c25b454d4d0cb33c28c6f13e2049506199639c37cd110231c4789f22c2ec14ab69961865189f10256c708d10cf27463a8e0cb2746f84889d5345195b12a33cc506595e37c344cf18a39c638e1284668eb0a711e2ecd50af0c51be5189d14a1665e85e92623c4a8d51d6334b9)
(k 9 24 0x2a64e9a23046f8db09d3145146594e18a4d8c719e182448718cb14b2f44e8cf1a24b85e8c51b616665832ca91c4688548c526c314688cb13e4a86d8cb166568f218a344468ad0a915a6586f8279a2274b30b31f46785393e1a2314679364184b8a989732c6895e0b32dc6f8db1963145e830ccb2a432c2cca92b62c4ad0a9162344950c51b62f4689121a251865982739963044d8a713e5344e88f28e25438cad1a21a25885994d2b651c4eab216641830cc128cd704d97638c538ad10653cd50588a33446a8ad18a15a618a916e18627c3e8891ce314c1384758658db0cb20c4386d95a1bc6786b8cb15e33cd108f19626c689ce3ac6a81fcc328a53c438eb13a36ce31c25286f8519531026887098a1a26a8628d536c1466b98202f9a236c4a94928ccf1732c6254a985e9ae65826cb119631c5d8c12962b4708d714e4186d8bb0c120c68839996384a50a5176214448ad1ae2c4539c617a3042d8d10a22b4358b711629c709263aca10c30c114a2244e85ccb715228a618a514233d4b0a526c54c514a116e5e9962c46d84d8a51b65d82944e88f32c679670ea26c4f8bb17a35c608db2cc36cd50e7142314e11d61362dc6a8db18a7196a18a29c688e70b718e314608a11a2658499ae1365e84d8708c529c638ad30c30ca50c333c30caf0c11a23ad530a127c32c3d89519e29432c9b0cf524608e12a46a8e333439c3785787d3846d8c70c71c215a5b4d10c32744d90618631cbd0c727c344970a528438ccd03f9c626cb78cd16627cc10689c21827389717a3348f0db2d4162688e30fe284428bd37c30c518e12b213e4d84f8ea17a3e85ea9a23c588cd31428c2b5491262bc2b4b11423345e9ae1a236c24c564852ec4d8af354b9)))
(br 112
(k 9 25 0x14a14a6b9490ad1966688d0ad37c518c30ad0c915a6f8cd5442045696a1ae4e8a78c126ca50df1824a86f9ce14a658294c11bea3851c9b1722acbf0a523c2e45f92e12e334528fa1823248d0af12a15e6695a10e324568cd27437cd533c176678c10ad1be558e70bb28c4087396a6c86484a86a99a3646499e524518b51a6508518618e72d44d8891562ec17e5a8892dcaa95310e1d65c86094a1823549d0eb2b4e31a632c5b8669d628c4b8df1aea389d1c61c65286595a12a34cc91220672b4d90c31b2578408b7192364bb0e32e4a705699e106718bf0d519e508718be1c6a48e70389c6524418a31641c66096e2e437c678cd0c117e6a85c93a1c65a85b8a134c8b0771c65386a8d91d62d47385c9be16a55838cd32dc952c417e2c428c8d149514328b9176204529820de4e8711422b43042dccf1c62043c8b11421c65299a32435c46865a8a39cd90d91453045c8c92d4c50e71be2b46b85695e122658d314e1be648699861625b85397e1aa2fc6989715a59c408c9122274b50d91822d4588b71366286c9c6196364578cf1ce2c46f8b52ec9f06592a3345395516e1d63344d8811765f8d70cf37c33c9d0cf13a12e378eb0eb2dc7195a0870d93243c8b133c6f8a31a63d86786599a2fc33cdf15635c588d92bc55c6f89715e21c5b9610f638c6b94a09b33c538539be274588d724c0ea37ca78b133c5f8a31ae2dc9f0e31ae5a86786695a6a84a8cb15e2fc5a8df39ca90498bb10a2c43b8a137c2ec9f1021765684294b1ce5785593a0df2ec9114728c176aa8bf334628a53443645189d152254558d30a89be648b11ae30c2b4c516e2e4db)
(br 108
(k 8 34 0x16e2aa214a38bd2442f42fc9d10a2a86b8d2224b72ee16c4287912658c35c628ca2c6a58a3aaa3e8a70bd1cc27c499571a251c4e88920c4a9c635416635c459471aa2544f9c64382fc4f8a710a3544a9c64686b92e5645545e8a317632c638cf1aaa78718d751438ca119a3246d822d4519a2a417e5e93a18a554a289728c6b89f1422c4599be05691e196678cd12e5145096e5643d88328e2ec518b317a1ae4a85691a1b62f4a70d119e514428a70f65644189528e2f46b95215a2f54f15f2c4544d53ac38c638b70cd33c628db0ad324658c12ac0d5274eb1c65a8718ab0bb2d4354689be2fc658c9089156344eb0e31d66d9361662dc5e8a718a3346387185098a2cc559be1c65544d889142314a99491a25144b8b535c1d66d97632ca50890e3254628ab13e284568bd1b6698e7)
(br 106
(k 8 21 0x1a62ec12e718d314e33cc118e14a5487197a2bc29c6394227c4e8b11ae0892fc5d89b11a1dc598bd14b29c5a8598db1a2508509632bc274578d71222d4a90a11b62ec448af27c54c314d314e1cc598579362a4508b52c42ec698e31660b12bc5d9560af2ac6511a156a58b50bf30c2c4911421424f97214e36c628c997254c4f86992218a4d857942649be1a638ccd0609523443d8c91122342e4df1b61520ae5995334c36c588a91122cc6792609534c608c517e36cab0d30d32e4588c917a4d85585497623c6d8b30ee26c468df1a6458698a92b434ccd0db1562b466942738951522ac40a8e54ca688b11231c20c4e8bb2cc4799259cb896311e21caa9930a708f13a1f45589517cbb08f37e4188b049906a89a22a26b85e8c72841cc5488b18e3346b9221ce34c618af18e35c751471ce284b10d10a930c558c72a62245895a16539c4687b10a584a79531122ac9b0d72d4eb)
(br 104
(k 8 19 0x1b631c4a817a448c73244694f0af2c45f8244bf19215e5d8e32e415e4a8752fc2ecd751cb38c712229cab0d70bf2aca90ab17a2c44685897e2e49d37c33cab8a115e13a5f8950c919e534c703b95e15e3388715d2ce5f8cf0bb29c5089d2f4eb0c10bd2fc508c918629c638c51c62dc558d729417a6f8a11922bc598d714a2a46d82e4af1b631c618ab29a23ceb1571262bc9d2b428c294eb17a35c7199a32c3245f85f97a15729e57ceb066598ab14227c4e94915232c2ac164cb15e27c6b8bd304524b70ab13e304509551123145b8bd1ae2bccd0cb2c4e7)
(br 102
(k 7 20 0x18a5c9964f94b0b22841266590233ca38951921b409d2b49310628c4694b2a62440be6596235ca906598a1ae3146095251c32c951124784d84da9a304588a913a5e9ce0cf324588830c91565c85c922186549be1925282fcbd0bf33c3a85391219ead86593a2046188f0812ec32cb115a758e3)
(br 100
(k 7 21 0x499ce34c3d8cf2b652c4e94e1cc458910488bb1b6528a9314618a10bd1026b8578cf1862245091a0c70a72bcdb0db22c508c31a65686b96a17a214628d3186284b90ad18e23c6195310a1ec448bf0a53145093614e33c5c8791462bc284d716a4f9be1ae2cc35d472ce2da4a8b917a20c4b8c708d17237c738d71666d8255531ae1ce2bc599b617e4e9021be5d8a33ac35cab)
(br 98
(k 7 22 0xc10fe17e5185f96e1822dc9d0c717c34c6f0c71a64f85b92a15634c5a91a17e58863a9a0cb27c9b0c723c294ad38c31c5f8971a65e8cf0e335c4885c85e9a62cc274a90c3166588db0db1624d8598bf1422e44d94a1866b89f0db33cdf054cb3162166618cf14a2244f8b937c2e47f0df2d41665c8cf196a586daba1be5d89d0b117e27c6f8d7304a78ab11a738a7)
(k 9 27 0x698cf28e28c4e8659422d45d8b109b0c71b65a85c97e18e5086390a18e5386391a2542846189b33c31c6797a608639520b917e5e93e09d14e5c8bb2b4e30699570f2274a894529a22c4b8a338cd70bf12235cad186514578810d72cc2e4a315d2926985697629cbd1560a215534ce315e1e45582e4e31662acbf14e31cb113e1c6548cf0619c635c2fcb12d46d838cc32ae1ae5687d10a2d4578619622ac6d9421d42925e8c71b633c698a92944d9be1a6254678a30b72f4568a51522742ec698bf15a27c4d8db142294549be1462e44e85b9c62ec438bf19e17e6f8db1965144b96a19615e6d8bb1be1be6789f1062a4850d31763e852a9a2e44d8d7196146ad89f10e5246d8e334c34cad0db2d45586988f1f437c568f21be4285c95e1be5489d1fc08f38cd31522ec3e8831be498518db19e2ec750ad17a25ca489d2b22a44187d12658825c5b97a524518911722a45d8bf13e16259c4e87d0c652c4489115557c5a9962be5082855f0da24cb784f11e1425e85d9522244f9a62bc558df304e70e71762fc7189d18e25c30cdf1ae34c39cad0c715a6d832cc311a2a4a28c71a636c53ab21b62746b8ad24c36c6793615a33c6bac219e5183383399e142718338ea15333c930639962dc2dc551c635d510a32a6186588c71ce38c6b91618e568204cf1c62b49d0ad26c31c6b95636cb50b118e2b4528528ad16a2745d8ba19eac8738a513a35c509b618e1626786d96e4582b4db2ac35ca306799639c2ecad0d72dc6f833ccb0c638c6f91616e35cd316a28c5592a5c85185f962106294738539ae37c69a8e28e318538ee204294538df16e26ce31510b92dc294cf1be6d832ccf14a39c4689b1be35c6d9521b65585f8db2ccc10e719e24c608b30b594e6d8c71a60830bb1c44d99e234488c732c32c554bf38c544638df1a61466d9421960fe5f8d31b656833ce71be32cb92f4eb))))))))))),
(br 117
(br 109
(k 7 24 0xe937c468d7162162678b32be3b42bc5f86728633ca59551da2cc738872f43a4b914a06f1c45994b2bc7397a23c5295329a3a4a28df1da34c678970cf2c46c8d728c6381f4bd1ce3244b8a98bc932638ab13e18e6f8a913a2c47695a17217e6c96e0851723b46c96e2b4cd)
(br 115
(k 7 18 0x1ae354408c914a2e4c513a29c192518a7344344bf12a0a333c538d31563545697a15a35c478af1be33ca18b51322f4b10cb0649a61ec3194b2b44189115e638b706f98a33c638bf2ec3346a8df16e2bc4288d1722d4688ab1a62f49f05a9923146886f96257c5e8324d11be1e4a30c52ecb3)
(br 103
(k 8 22 0x13a57caa95e3a44f8d714a3344788705399a1be418609d223c2bcd710e1ae4f8a318eab8bb0df16e3844382c8af304548b91d231c3349f0e11f4384bb524538e33345c8d107a23c418579d2234438609ae15e5185c8c129435ca90cd27c8505b85e2b61e8590ea23c3f9551ae3a4438c71761be4f9260d72ae274af13e5885ace907129c6285c9a21d24e887075294aa8c71765e82e8a713a1825286f0e12dc2f8ab2fc25c5395d11e1dc6b8b71be658ed)
(k 9 30 0x658e15245385d9be292638ed0a71965a8659c63342ec2ec5e94f292658b11c25842f4e30f6334768588931da6b86a8ed28c3b4d30d7304384aa95e2926f95a34c64881112544458611be384af0d525c2bd531c61aa6b88f05e9c23547185e94a274478a90e129c7b0a71aa428384a718e25c4686490a1c65e90e28a35c3046995e19238c4494d11e2bc970e3214354c715c1c2a48c715b176324af0af1c2428c60af384648bd24c38ccd16a628bf0b1081166524418cd1a62c4c51b2292274a18972f4364658b324c2cc991762a41766a8bd19aa286c8bb16b2f4a704e97a5f9d2152324718e11d22ec5787718234c598af8bb1c229cd50e914e668892a63b43b46a9ae1926f86f98e1ae2fc768d912a5a86485a9aa35c748b11c237c6c8ed19a5693e0c5514578d30d52cc668669ae17a4f8e30e917a38ca70e32642f46b89f1c650c4c95a182354e10c12fc3a4d91be192354708bf31c769560c938c7685ccc0926628768c529c314598ed55c3b4751571da518244c51c237c3a8d509d10a354d71daa48648cd1da355450e350c12662976286314c70e12b631c4c8d51c63b4a195e0ed214a50d51ae3b44f9b21da1da6c97e1b22d46a8cd32c2647184b9923344f85d8e336415448945156324d50d929438ce11da5686c8cb1ae3245a8c51267496e1c636427ccd0c529c3345397a0cd2dca306696eab86c8cb15a334970cb18aa68538ad34c3147198219a4785b94a18a5487496a15a638ed2e412a5e8324af28c718ab0af57438d550fe534468cd03a97a38ca70df21c29cbb08d23c598ed0af0a72f46497e2861565698e2ce29ca68c91c637c7695716a17a5988b0ed2bc38cc717e4f8718ed294d1))))
(br 115
(k 9 24 0x1723b4a38d11c65785795a1d21d25785d8ab2dc3025795a29c2bc71946c38678e91da38c2acb10d71564887497a0e92acd10d11da38c65946ba83a4d11c613e1565899654ca58718c52b42e4a70a73243a48958c15455855ac6508b18e30ce618648e304f9966882f8cf2c433cb90e30d132ca71421da618890ed1c6314688c3162284971e42f432cc51a2196538c31c64e99a22c50c3244b8cf19a568ab0ed2cc748599aa1225d87493e0ab1427689f14a2cc7196a1463a46a8a112e2cc891b60c92044a8e316636c29cad946294b902b545584a18a68b309733c5c8cd28c5286d06785d2b42b5610ad50c66aa61026a86a9561cc5a8d71122ec4f97a698192688b31862746d96e1a2508294b72ec186648b31a23b42f4d31762946d9461fc1d56711638cab8a89b62dcc91861f45a87b0e3244296489da274578cd2b42b4c50bb19a2b462996384c709d12232c578c317229cbf05c8b31c231c668c32dc448a71561fc438b08c718a22c438bf0b5514538bb1566585a94a1662f45d8bf18633c294cb14e519ca04b36c698628db17650c4c8d352c508e91c211a6687087498a5686694e19634c568e1294314598bb18629c66962176384588a1354df)
(br 113
(k 9 33 0xb72746a8d115a06f3646397a176a285d94929c678c50d116e3145d8cf25c17a314679827086c8e518e51427c568bd18e488a724c31c5e85e922274294548c50ca1bc4e94917a7285e97619e31c2143e9ca2ec5489d25c2a4df30c3946f84b94f16e24c5e94a27c568bb11a658354df14a28a37cc10df32c31c6f9521826c86389f394518e11b633ca104b94a12e6f8bb3b437c30c4f9ca2dc6c8ad1a2274274c519e2f476956275492ca5144b87f2a2534478c129e5a4214b72be2ec4585d9da2f4468d518e1ca5285e9563142dcd11b216e518a71b65a8688468c131c449530b337c3f8638df0ea36cb50df16a5582d4bd3946c853cd5156658658d51b235cbb0cb1aa2f4678c118e54837cd115a33c608d51b22d4a10c115a364e12bc314514ac8a11667287493a3446d8ed0871b66386395a1421c2608c71125784b89132c354578e11865d8618c729c36c284e515229c394bb1a24f82d4d519636c688a715a559721692dc31ca315a29c2b55515257c3d87d04399e25c638b70c72d422c5a89728c2dcc314e32cc10bd1aa2b4508a718e6c8608ad1aa314a50a698e16a3b4548813042d4a30c119c3048b0cf16e3e86395a36c8f0c71164f8ab172648314768c92843b48912218e31459aaa0c7304628b51f4b686f0c524c538628d90f6244950b5182315490ae8e51fc37972126578294c51be4f8648df18a27c729560c93046a8c51062bccf1c235cd3)
(br 111
(br 106
(k 6 16 0xb31b66d8d32ac578b10b327c2ccc50c52a4314810c51b6458214bf15e4a86494e1c22ac5889f1523644694f51c2c44f97609f2a45d8548b35246d8c90c95943b897102364c30c316636c638b1296244648c52842cccf)
(k 9 25 0x6298a3445191236c2242c4d12dc15b32462912238688b199a368d71c21dc3242c4bf1a2314970c91b6314cb0ad34c4f8324d11d25d8768e91c234c668bf18a3654d0a918a2b45b8e90b11da3a4708d91ae34469876996314730ed0ca344748b718aad84b94d30d450af0a13245d8e918a14231432ca90e92ec6b8ad54c54c35c314c956cb70c9142254468b11d250c518d71221fc32ca91a629c9714d12e162628e930c314648d11d2384668344c91c25b87686198a32c538d71b22dc688e11d233497514810648b51d235d4d1c20bb284518bf0d72a4324688e92d489064912344748db1b25786482d95e1da5a8be1961d25d8c51b42a4578ed1d23843443a4c919a5892e12e2fcd31451b2146628851262d45d89f30c8f0a115a3146d8568bb18a4f86d96e16e2b4d90db2d436c284ed19a364478a90a92fc2ec5a93215236c4b8770f61b4ad8d7314650c517632c699025286d87b55c5296729e27c4699a3b436cd317e35c36cb70ed2ec34c5096218636cb50db394578e90ed1d26c82bcd31b62fce12cc2a432cd915a50c598a70a72b220c598a115a394db14a2c436cd10bf18a28c344a10ca29c548b716a196618628d12b45299216e1b2619ae384748d32742b41ecd91ca2c4768e91ae1ca6989f16a1b61b22c4ed1ae6585a8d91d220c728ad13a618aa82743e835224d38e12fc29ccb033996668ad0b12d42fcb7344ab0d11762ac35c688e11921a25d8ce2dc364ad0d7284518709661a23b4709161923b4c30db314284768cd050956688e1544062688e1274c7024cad14e6694f2ae5642ec8d12e1a44285b8ad38432436cc5294324629a630655c5d8d31462b6538e91a2314af0a51c24e85d8c553429cab0a915a314728e92cc3444a9470ab294cb09930ccf))
(br 109
(k 8 19 0x17a384d90d92a4a58b301e4ed29a768b119c534e12dc1da5b8791544882f442aea234508e128c498a295a274384ab196668314588ab2c2254a987b152224e90589da2f4628d528c29c7693227cd30cd1d216e19a699da1d24e86c95a324364bf2bc334334a335c6385e8e115e15e668669561ae3849d0a713a3549112a1965487096216e2acb305599629c628951462646190618631c668cf12a51c588b32242cca50cb0d52ac528bd16e2a4a10b10b12ee518a50a35945594b1862446a9720a110a334b727ce5)
(br 107
(k 8 21 0x1da28c5686c9d230c2fc688cd0a319629c568b50e92fd5b0d930c7b0d31763946c8d115b1d25e8728bb1b2508cd2241ca6189f15e284394bd3449f29c7f14e6185e95e254144b117e748ad14715a708cd30430c3444a8ed3a4334871421da568508ad1451b27487290e14e6197a15a2bc539c24b83b5611461da3d96e1b23b40b2608b10d92846889f19a7286097e528728729863b47098e0c13841b25e9d22b45b8cd2742746c8b50e62ec668e514631c2b4a516e3b4394d32cc1963a44386716652ca18ad34c728e116e334ab053853b0a14e578749a228c5f8e516e608cd33c394384c71022dc2d4cb1766a8c5)
(br 105
(k 9 27 0xcd0589aa6786a98a1624f8bb0569aa2a54d3a4354d90e919e05e99e4b89516a26456c672b417a2849710e29627c4c95555c5a98215a33ca304f182544588c32a627c439552ae254a51452b2448609562bc27c558c30f2254a888b0b53a456945146568a32aa53c4088709f304325452a252ca997159c5142d4ab1dc5785e8c119a5ccbf98d0e95c4ae856a921d261874a8a2bc514a355c12a568af1763249753428a7494d0a52b6568ad9462ad473b4354578a28a92925344497911e1dcb2951116679470cf27c4a95514621ce10d50cf384648cd16a19e19a608ab15e768749762946c94e19e19a709470e93b418a668e12a43b4950d52bc3a48f17a364bf0c50439d2498850d529c508d916a2fc3a4cd1463245e88915e5c8aa8c313e2ac458c919e2e4628d51c26385e8a12aa2244f84f9b221c678c716a2bc5f8b90f2314304cd0ee2c46a8568d517e28467887146708ab2cc3a4628d904f94a284448b52ca15aa28438f61dc6385292e18e5581e4ad1d4578a33b4538d5192658e5)
(br 103
(k 7 20 0x598c318a2c4538793341d26693a28c324a919622c4788d1a23547687489717e324668991563144785b89319a524478b11761264f8711922b4e10e9192334a31961c23a4558c91aa2dc53955146768d13043043a46097e156a68832862cc688619322c42fc658bb1625545645894a508528a112e468c53942dc608b917a2cc518d50a10a15645e88316e2c44b8a73a4354cb0a73240a339559182688ab05b99a4e95e0a93b4688c915e384c7)
(br 101
(k 8 23 0x1823342be2942ad450b92fc2acb5147122448558559722d45f88159c2e4528b5254ed0ed27c2382b44c8955144f87b1223345a8fa28c478a913a50cd914e0bf2c66a8c51a2126142b18508b213a6c96e14d2dc6087b26417e508304a12d4629832f42745e947142594af85b99a345431460af284a90810c50c64e8c10c12f40dc9930c1827689917a584548539a223ca506a94216e668c529a23c608619b22bc354a92ace50c317e3340b7395552be2c2668c323c0c3204a4955584a8866a9abe85a8af18619a5fa8a1b2a982343a96a2fa668bf1624e8534cd27c3347b11a728d11b22f4448ed2aa19a6287297e2c43486298621c4f8a72a6558578cd2843644f84b8933345d972748c9)
(br 99
(k 5 12 0xab0e52fc688c91aa25cab1ca25c6a85f9a212e354a90bf2ec618668c120c3549316a768e1)
(br 118
(k 8 24 0x3d99a27c468e514a1b26a8e109706f1aa25cd90c127cc91492845c8b314e6c8852c21ec154599d21b24b8950d53945486c9462945a97e166354a294b12e2545a8e52ac394c30608e90b93846a8c91865985a8f24787706885097e1262445389717a6485f91627c519b229a25c29a708d15144a87094a1225999a1b2344619ca1062aca78d519a12e6488d0c9284384a50cd3441ca558c91cc3246a8cd5542965594e28cc12dc284728b529223414212e409d22e4538c13346a8d91531825545c89f16e3446c9c21c21c2608d91aa518748971aa364709661821425c8c91a2364ab2bc1b23348f0e11922342dcd108d2b4538e5304334648e612e4095b0b59823449f1591c251c6694a29a334489261422b4728a52cc3346892a30cbb)
(k 9 27 0x5c97e099354af15229c608cd1b23443145e94f11a1726886096a29c6689d06095157c2f4b91422c4478cd2fcb70bb2940b92dc4f89d1522c4d52ac598364b7106334529431321b22dc608992e4274608b33443d8ab30ce50c11621824b8a91462c2644be96ea294f2865943022dcd51b234460a925a43044493e13e2dd4d0a113ea88428a496e5345094617227c8f0c55542dc5e8d12cc2926091a7286a94e1822fc589450fe25c5989f1b22a4689561dc4e85b8629463542dccd0a71aa23c9d0b911e3647f15627c51c6a9822b4c30b304098a608d115a3644e89f2bc3145780d9132b68de579551862f46295a21c538a311e1a21866094d14e2bc459ca15e5f82fcc524c3949f0c12dcbb0e518a2cc6a87b1922a44789f126344508ab294e10e506893e13e608510ba1a2558b909313e408951926689d14625c2d4d5051c93334728d51b25785a8c11b250809e28c8d2cc2cce513a2c45a85249315622c518af1322f4ac8b116a6285e92e19a2f4d114229c648e12dc5486c8cd13a394554649aa1aa568668569c2284648d92bc354a92ec2d44f86c9ca31414e6c8e52f414e6c86c96aa68ad0b523cc316109d3544c8872aa384688728e116e2b268817cab3143949f0c515e2846896628ccd0cd0cd2cc4e8d11ca608688e513a5d8c32fce9)))))))))))),
(br 118
(br 112
(k 7 22 0x28ca68a512e2245588f116544a28db0d915a658973a4439671b62946b8d11962e4a58a31222d46c95e14636c6593215e548558ad19a5d8658bb1ca598568bb12e58cab8a533c33c7483b8972ac528b916a608364ad10a19a518bb1562cca7)
(br 104
(k 7 26 0xb397e2e46184c8bf334164ab0ab1d446857906564a794d0ab3642c4e50aa99a394a70e71b2164b48cd5441325c8c3244224558c31b61cca68a514e2e4479160a32e461a9629a1465597629e548558e719a6085f9d219a364bd0ab1ce2f4618e315e32c72942172568c9)
(br 92
(k 7 24 0x528c32862645688b1c62f44d8b314639c748db19e35ca48930cf0cb3a43a4d717e28c5498e3245c439ca306536c5099a11a196678bf14e524518bd3641c45189139430c528c71d23946c86b946334738e31b65885a8c716629c518971ce334c1)
(k 9 25 0x69832ce718637c6b8d32b42b46994218e37c69830c5f9be52c569c618e24c699d236c196638e35143a4972d41966f8d30f652830cdf16a08737ca11122647489128652c244c715a6a8658bf16a5146a95d17608732c6a98e34c28a6f8d32ba528a495218632c6a8970d518e5f8d321410663863996354e70518ab0fe1ec528973a4618d335cb10cb0a5922618db1a616a32c4b9451a65086f95209137c519623a4bd06f95e15e4d86f8a125c558b091652c5e963024d49169284df29a33c718ab0f251d450619be548911622d44a8bb1a664837c6d8b719ea586d8a11d257c8710a2a432ca50970ab20c508a91f4568d30a52d2224638b714e0cb554a31762a4698d539c14e5085d96e554748891561d2a98b51aa649820599aa508db0bd18638ca30599aa5486a9621422cc2ec4b9b658c409821a628c71a861aa2ccb88db08128c638bb51c2246094a11e4c8284c32fc28e6d943122264608c319217a5481a92e2cc5f96e15e0811551844a95e15eab85d8eeb085dad61fc2ec6b1360b3205710bd1c4a58c10f215e1ec648bd18234c5d84696650850922748324b70c32c438ca31021a63254308936c50a9216e0f629ab09d22644b8910db2cc2eca50b712e5887494238c9333412e52c4794d2be50ccb156286588498ab1862f4c91661865286493215630ca18c922414a61881166548589467286788733cac86d1122dc8b1562ccad85e8892e657c499361ca33c910cb17a214b995f1023c8608bd1625ccaf8a90fa418438bf2341444d8810931f44a92e0ab2dc6a94712a20c5888d12233c6094214229c5682849333ca58a595651c4a99223c698514cb1a652833c7d10e518438c115610e2545599634c448c914a5a8e70b32922fc5b8b1334d9))))
(br 114
(br 108
(k 8 25 0x4d8c31c235c35cb19721d2528628ee0b52dc538a91ae2942dcb917c32c5c90616e2d49315612a0be5b96615658830ccb0db29c488b30912dc748a50c51965585b9722c47f0e31ae3a4a106d8c30e92ac528a932c718b11aea78589a21962dc4394b1223846b91e39c2d4558e11ce568598b71ae2142dcc315639c9f0651c4a329252c42891097504508509aa1dc186a09812da5943b97155c2dcab0c523ca788d196186538e70cb2a4a6832cc31562e4890b72cc52cb12fc32c5f8b3116214ab9530cb51c55949126284438a929a2644f8b72862b4cf)
(br 90
(k 7 23 0x36c6194d2a62cc4c88317234444826c5c9c63846d8b1112344679be1ce284758b71ae38c6d89f14e5687394a2ac2f4c91265989912e2dc2445998653430ccf1a2147534c90c3294535410b726c7584b8a519e3ac830a52fc33c7594229c224244c32f43245b95636ccb0cb1b627c3887195a34432c5382dd4914c5f9421b6a18658eb286448689921124c9aa1123247586594a2f4718d51a23144f8ad1662c4e9)
(k 9 28 0x2acd52a638c32cbd15a264738db1663ac2b4b91921ce14236cb91d618e3accd0cd14a2cc5e9961623347586d97238c470cf1962cc718c71fc294d50b90b31c45e9ae325430cf17e15a05f2b4668a532c6b9323ac718569721d42e4a30cb324c30cb1b6354588c90bf09130cb91d21962e45594219e56830cb90c3524718e90b12ac2fce728232c508db55cdf0bd1b631c658eb08f1961d2598eb08136c3ac6d8f62c4cd0669965587599e17e0e6668eb354b70a51b61665e8659ce16e37cb10e71ae328529d22641023085b8a13a4378e71326685286f224196669863ac2fc618eb1322c4c92341aa31c6f8cf1ce508830cb2fc618e314a196558b30d53a42246594b2860b73a4448a517e1fc810e9284618e33341aa39ca117c1667492a1d22dc5e8d51ae36c6f96216e37c658e91c62846b8890d617e2ac6f9aa30c9105f99a16e638c32e4759362c639c4d94310628c5f8d713e20436c32ca12863346b89f102448bb0b72642b4e30e309132cc30508c718c6588d13e30cc90c31b6598eb29c30c5e8cb1b63a432d590e953c2f491136132738bf157196558619461b638ca10739061dca686913623c5085097a5c86599e13e28c508b90cb24432c8f14d29c679923acc50b11ce2644487d13e2945994b0168c55a44894b14a648eb0e72e45687499a146294568cb30cd10528bf1ce2b46d8b732c1445286d9663a45f8bd1ce27c718b133437c32cb30b3334204e30de2f417a5f9121965686594e5542248713e3ac5298617a32c7394729a3a4718db1d66285f8a11b63aca48ad2e432c748b1344d295d17e22ccb2863144c94f11a344758c5986334a489f2aa21c5b85b85597e334b31412c43ac8f15a6785e8cd16e6a8658c31c6156628d119e1a2498eb3246b95217a34428c2ccad30c354a70c3334344669422ac75855cad1860b928d432ec28c5d8eb324176568a3314e1)))
(br 116
(br 108
(k 6 16 0x11a26c488c519a39c2f45c93e34c334cb15a18a35c739661ae5186595219a5586699a314eb0772e46b8930cd2cc1145e93628c2045aa8a19a2f4ab19730a548d316239cb70d31662dca1)
(br 96
(k 7 19 0x2f425cbd09b53d411c62da5f8b1146678a88bd1a66b82fc568bb2e61265c8a994228ccf21c2ec5f9ce1ae648739a20cd2fc698e31a236c648d72941ae5e8b32aa5a8669560bf0e71fd732ae5942cccd28e2545a98a18a344738db1a61a66b83b99e3842246b97a4f839cbf1552d46b889142384384c91562ccc7)
(br 90
(k 7 24 0x28e32c5089328627c6d88732ca19670ea57c718b91b632470b7a1ce3847d0e135456832ce71621d4af8b90fa38c708db1aa325510e11aa29e7194712a32c4f8ad39e3246d95e15e2c4508db35cc70c51b6758a51463445e8d3)
(k 9 27 0xaf1aa6382ecad3ac528d316e1a64d8639aa19c478e718c31c712a215a3ac698cb14a3f8679362dc7d14319e39c698a553c31c758d351c5046992a15a34c5d8b722c33c6a8eb1a6508a30cf1c62cc2e84a8ad0ad33c26c6595e2ac38cbf0af31d430c753c32c5f89918e2ccb70cf14126c830bb09f2fc598ea14726c6a9460de1f4a10cb2946985f8e312a27c598fe668a385b86a966a78830b750451c990bf16ea18531361b4458a5142468544eb1962dca2839c6b87b0a65447f12e12e5b8658b723439c389432be4598e16e5185f93634cb105b8cf1ae5e4ab86b8e314732c3da9e18cc70e65041c47397629406313ea894f33c669d634c34ca30a51a63348b0631ce568668d31b638c9b2e40cf15e669792d620c6a8eb26c33c8d0d722c31c990c70cd33c6b96e294c90e315a2e4a38951622cc4f8db192354699c20cf17e2ac1bc2bcb72ec2ece10ab2942ec9f1962ba3f8679421764c8509726685b8bb15e2ac6d8d513e53ca31621ec4586d16517e2bc32c9f10a254528d53ac6b97a19e2fc518658bd0c617a14a2ac772965f8ad0cb214294ab8fe10aaa88728e2844a8e73342ec8f1a668817c658b709b22427c27cab2cc384b194a16632d4b0b31c6518594659664899a22c4186d0f61ce3846684f97e264a39430cb2dc1325f9561ce2bcad31c51c668a32ca1dc5b8e728218e4f8a51365c803a0ee2f9aa1f4a995e16e668833ac2fc519a234cc50e71b62ac34cbb0cb1a65784b8e7294514b90db1a614a224cd18a39cbf0cd2dc51c53c589ce384498669321c25586695d50c3847f0af55c51cbb0b1534284d50db1aa568a1955314384b931c17a38ccd142172073294bf196674ad89b12a7588d11e53c698c70eb1a65899e35ca9))))
(br 112
(k 9 25 0xbb95a264658c916222c17432cbb1421e44a92e1b2af84b8ae12a3243c8bb0ad25c670ad1962ed5706c95a32d55010c5692a13cd90c9304254eb0de1824285c8eb1e44d8568c12c5470698d92b4364a31262c45595e0c33045c86995a15a4b88114222c2e4bb1566b86c8a915e51c568eb1362ac8706595e57c5685197224ca3864a921924d85c92a2ac488689620cb59cb337c2ec4f86b95219e6f9ce06c99e648d317235c488c309f2cc758bb0d31862e4508d710e578e729c1726786093628c2e4e71ae20433c9f14e14e32c5d95e19633c890d72ac6d86f8d92cc688d31c65286f8d7192284688c317634c6d96a18634c2e4c91ce3041d6608d319238c688a727c2545143393e13eca8870ea5545284494e30ccb1b65e85a85a95a294b195714e6b8a71162144c95128a5bcb195712225c5a8811fc578871362ec204eb0a304f89e5d8e714113e6b85699e1722cc95304364db17a628608658d11c636d450569962ed950e314532d650c114d2b5750db0bb25d5d09715a3a8658ad1fc36c6894a14238c619532822246889b03d9b62246195a5786083199636c3c8913142a45592a28aaa81dc718953042b9470ce20c5089918a0725fcad8579022ec6495a294cf0d9152294294559963ac5d8bd1c634ca70a518a1f4508951822ac5394617633c33ca728e53c5894314a234294a312e15a5487917a2ac8733435c6f8910f223c6985e9861a630c568e72cc2cca509516a2b46b8e327c0631a63ac952c2244b287715238ccd13e52c568e714a2cca704f9452b45486197a1b234c46966284528ab32c2cc7598a344d5)
(br 108
(k 9 29 0x38ce30ca50cab1265f89528e3242acdb1963ac679c62f44b8c914e304a795319e30c4994712a6b86d8eb1be4d83acb71862546d8e30eb32ccd06f9c628c7d14d2b62dc6789528e17e558a711e27c758e329224c6b95215f38c32ceb2c41d65b8c317e36c678cd2843ac3acc30eb32ca38cf2cc26c7587597e334d10bf1421ae4f8db29630c6485f89114235c649be14e758ab0b715638ccd1966285b87599621c518588b70b127c598830bd29c518a137c6d8c12e417a5b8c518217a13e628c914e53c468b11566f8af96630c5c82e4d718a23ceb0c5334658d1294296314e328217e1924b8b319e254df1720bf1725b89f19a5545585b9c63446494f18a51c588953acad0628930e328c5f8ab1425b8b314e2b4658cf1865544389f0bf19633c648d728e29c4185693e1ae588a51a22f4eb0cf2e46d96a14712a27ceb1c62d42449b0eb0b7554419451b6658bf0eb2c42cc758e32843ac6594929e284649410de2645a9450eb27c598bf0a138cad354698e7)
(br 106
(k 8 23 0x558e71662ec5a8c308b2a61866285d8cd2b25982cca727c5a8164832922ccbd0619762f4931530892a66289f2921065e8932442f4990c32a6544a38932b2264418950c3524ad3ac6986185d84a97a2cceb18ea184f8870fa1d64a94b1362ec5f8c51ae2446d8df0a713e314448bd1a6738c73040af126408772a6524659d636c5389515a648618e704889354ca48bd3ac334cb0319d6578c918e508558af1761d6598759962b4698608b31a629413ccb39c13e658b317630c578bd2dc668c71ae548568bf13231c698db0bd12a2844f9be1d6548d70549162cc3e8758bd5046f8599322842ecaf39c39c6096e588bb17c5f4c911259c2487515222ca88bf1663046d85f8ab0fa22cdf0bf2c4658c70af1ce2fc638cb284524758db2d42ec6d95a2ae2a45789517a30463986688698c11062ec34c6494e176428469521be508648db294284698b52bc35c5d9471825e85793e2b4e3)
(br 104
(k 9 26 0x38c638d33066487510e2342fd430b9122b885f93219249814cc91124f82707b53c718718cb13622ccf09b1922fc7f0c92a44a8698699461495c42987f2fc3384892a59c3a97a1a62bca106990e1964286498e5d45486716a5882d4830ea17e17e338658ea2d54729607332c2fd4913220d6708727c32ca714222c488a597a34cab37c3045f8cf09b1923145e8ab17e284df02acdf2f47f0bd17e29c508cf18a5782fccf1b64782bc5f89f2f4a789b0af13630c50aae1be6788f29a1be324c51e426437cbd12a1d45a95d55437c1e4bd19e2d44c90e758638d31d6528718718c933c488ab17630c33cb11b618a30c4f9d61563ac678e31624c8cb1a62ccad0eb18636c578a91a631c588ad1c66682a452982172b89572861dcb29410a528c28e5a8b914613e529961022646596619636c9b0628cb27ca709914a32d4f0c733c34c668c12f419a31c478a728c34ccb0cf13231c288750c732d710cb2545490e182508518cd196468598cd2c4e7)
(br 102
(k 7 24 0x1762c4c517631a549690bb5742a47b14e6585ca8218a638658b925431ca30c32f42e49b0b117232c639221862ec46861962508548b1282409ce36c5f8c914a34c2f42b4db0c133c598658fe1921f46dad60faa784d8c95b43046f0c123433c9915312a1ae598a513233c5c96e0cf1964086097a23c4a94f50c304678d711e2dc6594d166538538bb19e61814f11224c812cc53c8d1ae2a6b996e2ca4a8e70d733c5d4c30812945c98a758e3)
(br 100
(k 8 26 0x19e0b724cb515a1dc428bd13e22413621c8f0c133c528a30a12b4c738c2dcb918a32c6b8991a60cb13e196548d711a1dc972bcaf2842bcbf2ee29a548c50af2b41624bab66d84b8bf0db31465a921b66386d8c520431c568ca28c2846297a0cb1624b8c717c09736c348d70be2f54d18e5382f4cb1421511accb96f2b61b4b114e31cb916a0b136c408a912617c5082fc5d31453ccb14629c6989126c2e44f95314e314ad88128215e5699e17a2a44f8db13215e2f45188b17217c3994119e2dca70b9284408d71ec00b72055b2ee5e49b665410a35245e8990da628cf13e31c658db2241515245e8a932c3d89b2c22c4a08bf1b616225cb90cb0bf36c4c8bd296244a71ae34ca537c12e678b918a2b46187919635c638a91a64a86b8b70db37c35c9515617ea388d0db2d436cbd0b929435c698ab314eb)
(br 117
(k 8 23 0x17e35c38c679be09533ccb04a996438db0599be19e51c5f83c9be1be548af9262cc37c9f15e6585a9c612a6d8d71a6588659cea894d2921ce4f89b1422bc4b94f1a630c5f8db16635c7f0db1be35c548bb1a6528658e311236c548d32b42ae284bf14a32c619591be524738831ae10e39c6b8df2925886f9b62ac36c6f8d72b432c678d31b637ca78c316e2ac9f0df2cc20c27ccb1a638c6f8a51662ac6194e608718e71a637c1964f8bb0232545899e0f250c6084f94e1f46995f12e2b4389ae0f22c46d8d729433c6d96a5c8698df0b51421325f89f1726585f8e70b332c6d94e2ec37caf2f437c6188d15639c6782043688b2ba16e2c9262e4719ae1be1ae5b8e321c38c9506b96e5d82cce71c61be679061be33c37d472f42ac738c317aaa86b94e34cc5)
(k 9 31 0x578d729224c5595a51c36cb514229454831ca30c72dc5597a2c44a836c5698e282678568bf31433c33cbf28cc138c6982fce30bf1c4b91322c4bd2aa24ca487184b8b92fcc31a61c6559410bf2cc2f4cf0b118634c5587132c1567189535c40835c2acbf2f4a08a519633c408a316634c8903d8a498634c6b8931662dc1c4ab19e0e2528a59430cb2e4699125e8650fa4881aea48a31022cc639861f438cb11a62dc428af28433ca38bf1ae5489f1b60244c32f457881146718cb0619c65885e98e2cc678b728214932cab1ae27c6d96a26c09150c4a97f1961522f4b930c30ca31a61862e469942146678698bf2946b8508bf36c186658d714a34c9f0db2dcc514e18636c698b12b4df0c71a618e2dce302ec9131c6f8d714234c6d86392e12638c5e8cf0e6294519431ae2646daba5a8518d31be25436cad0b312a36c6799613632ca507a19636c508bd07a17421cad2244b8f21be36c698244df32c34c7512e4086993e0b59472f4529be5885190629c30c679492ba28c578751262ec6997219634c850df2a418e488c31b62e43f9430b52b45089915e1961412ccdb1220f25c8a52a22bc4f8bd1426f8a73142ec23ce30d327c32c6f8d72a438c5f98e29227c34ccb2d41964f8c315a15a638e31be5884b8751be31c5b8a713e2441c4bb1a65e85689f17e35c538a1176628718c31a635ca3304e7))))))))))),
(br 117
(br 105
(k 5 10 0x1d238464873a8e35c344ad07492a1d256962162598ed0ed30c33c7684d9ce2ac598d10d12bcbd)
(br 99
(k 7 21 0xb151c688d515a14e24c418d51a2176648194df11a5c85095a15a354c30a12dd750671752b46a97a1aa162748cb1b611e284689470f632cad0db26c3a4ab0ad1426b837cb116a438569c61965e85697e459963a431871136234a08bf14e0a1354b50e92b4524d10688cf284659322dc39cc90cb2f42fce30b119226c689411b65c850986a88a88509aa2c4af8a395a2f4718c31a2578e1)
(br 118
(k 0 0 0x0)
(br 106
(k 7 19 0x142514ad1ae15a324cb1360fe2844e8e919a19a5b966034ad2822cc548870cb95a6585b8a930c4689128e20cac8993642cc499450ad2bc6597a2aa2dca5899192304508ad15e1ec554a28992922bcbd15637c950cd16e2ea4a83e98624ca58e929c2cc3355129a25ca09450a70a932c6ba921aeb08af1d22b4b10b714f16628274abe1665385b91a11a558df15230cbb)
(br 107
(k 7 17 0x166324678e913a1326c86794e1d23254b07496e3a8609421f41923047f11e19e4d89d142588578e916e2cc8d14f16e324678a311652c36d651425a8ab0d932e5b97b2b25253f28e2d4a296d15625c224cf16208d2dce314e5c8ad)
(k 9 26 0x658748c915528a1d4b137c37c5c9461722c46d1662fc1a25185189b32c648d91521264b8749562ccbd0bf1be26caa98217a70821ccb176584688991560359723a4688c91263e9be0fa518c10f62f4598fe15729a1ce658a69823449b0c128a618a38e710e3a4518c31fc1963c86301a0c4b18551864b99a19e36c6687d0c106b19e24cd1172518912961a233c589be3a4b505c8bb37c518ab1821ce5982ecdf21c28c3297a29a3a4518c133437c688cf19a3a4b51c64683f8a89ce0ea6685497e2ea688608de1840fe748c16142fcab18629a468589be19e3a43f8e70e934433c8f0c11965c8619beb2865912196196588d10bf3a464aaa17e37cb30df1623a46d8c92d42cce107538c9d0e91ce1465f8cb0bf1ce32c6f8db1124d8678e91be32ca10cb30c1b65f8cb2a42f4e30cf1462cc618cd344850bb1964d8cb10a23c4082505d93618c5588d184cf0e73643785a96219a132738bd1d41624c8bd1ce3f81bccd1225545f8cf22433c930b52925ac55879112214ae93a17a688e30e30b92c4df0d11722d44089b2e238c32cb30b323c2cc9d1920fe37cb10cb2fc7d14f09d11a668df1c62fc6892e19637c5e9c24a82f4748c1196ab8718c11b232d470cb59c3448719217a4e857ccb4fc4b8658e319e2ec498659922ccdf0df1827389f9865785f8738d1186534a594f0fe668910e719a19a618498709665e9962342e4689491262ccdf0790bd33c5d8912962fce90df1d236c6696a53824c1269f99630c5d94717e28ccd13f36c608e71472e424ca38e71722fc6593f13a648df05f9b6548a10a71b65a8e115e17e7196e19212637c6589d27e51c59cdb1c62246c95e0d12f4a49451923849516a3343646d8e11425b8719561b67486c8e3146478659862c4364364db0f62f4588e92fcad))))))
(br 115
(br 111
(k 6 11 0x1aa36cbb2c43a4c52ed7d32c748a32e4354ab0d318a5086796a2dc314cd05d98a36c668992a4334708e929228cc7)
(br 114
(k 6 16 0x384a494128629cc118e544a094324c5d8991b61f4578b313a22c2ec6097717a25c4389915e514598db172518688519662fc638db19a29cb7)
(k 9 32 0x2ac314cb1c633cbdb0e17a1e5590cb32c5c8931da172338e319ec3a821aa14638c658d561c550c51c633d490ab146504658e35d42ac5e8bb1c6468748e353432d4704baea2e4b70b754c2eca10409d20fe658b11da24c678e32a6b18718ba96e58c890688f238ca9065ac65385b8bb29a1a2a38c50cb29c2e4a91c69f8588bd0cb1625b9532c612c3a47318a20c678a71c616e2e47194617632c2ecb124c29c718b1102438588b92a49d1751c658cc90689da33c558e91921d4468bb0ab51c354b118a2a47195e6688b0a112a1765388b16e524344bf10614e74854c0ece93444387335c22c990931d24085f8b71ae3b85b9492d42fc8f05d8d73142ecbf28e2744a88f17a708708bf14e314438cd5343345b8e11aa35ca30b118a0b22a4d50d228c3154d1022fc5a8e12ac14e2c4932a2514578a33244fc5dc5d8a312c2a45f14a35c1645d90e0d113cab19f19a314529470fe5dc4a8871ae58814cbb152162ad94e09d314538ed1462c46692210e5f8c932cc1058996214ab979102196ac8659820a12c4708cb0b123c5f9450e117e2bc830b156c384811512ac2845a91a24ce928217e32ca90688c519618a3e89d176334b10bb2944694117e38c32ca95241626894f18a2a4268e113a38c4786d0c22846686591a2b63e94117a1a22f4a5224648668a90d1304a08ab1762f4709461964d811e58aa6384658d114638c1047097515e648c10bb1d25096e638db0d11d232c638bb0e92d42d4950e922405f29c42aaa25c498c72c25143b4a32922ac2a5431322545a8bb30403d1026094e50445a8e1a2304638cb19238cb70c119238c4c9411362ec6d8a916a508688a71c65f43e8a911a2bc5d87910e3a47684796a26c648cf2943042dd4514a12a638a291e2aca08a319e26cbd34c34c428970d128c558b52923846289d27e1f4658bb16224cb3)))
(br 113
(k 9 22 0x30c5b85c8d2a485f8c951c2fc64a9650c152324c30c92e46baae1924686b8c92f45246492e10a5386a8c914e4986b85b9522f4af0bd1d25086b96617e2f4618af166528628d72b4e503a4e52e45b8a30f653c5485f8b70a13247495a1723a4c50c9344314970c30e92e4568a915e3449d14118a344cf0851422a4498629960d7344af1862dca50ad0ad5045189d0ad16e648af1ae29428450ccb2fc6197a384c70a28a532c32c629da51c14a3e94d29231c678d11da2fc708b328c478384a51925b8e50c91a24682c4d717e162688c51ca3b44389b254d309d0a32fc698cb18e51c628bb1411c25e8628bf2cc384950b729c32c6384d96e36c5e94a18a5481e4d71a62fcb10bf18e214539490c721c3f89528226c5295a15a3146a94217a314ab3641a26b87f11650c558d503e9a2234d31760952c4769962642c4b30b7294568cf1d214a638508b32ba1fc728b730c4fc30ca113a2ac6888d15915e6a8a714a31c748ad2e4df)
(br 111
(k 9 26 0xad1b63946889d1961923a4b118a18a384bb1b20569b6648d118a2ea1064099a18a328d71861923145188b32c970c919a3148f16a29c2c42bcc914e1da54836cb13346c8648b13147486485786d942588e10cb18a5d8e91b2448508689623145192e1c23a4b5186a687095235ca98c33244a8d31463642bcd10c91ae50cc50db2b45a8e90db196588584a71b65b9b632c508831462544d9471ae364728c516e3a4588d318636823cb118a2dc749129f85786498a384698c31d21b61c23249b18a28c698c32b42bc8b0d15442a48f083186668668cb29c36cb50d31c25d99e0cb0af274d10af1c234cb114e2a46d8cf09b364ab8e506894e6685895a30c112589da35c2bc6796a3a4ab0ad1c229ca88a313a51c6c8ed1ae1da668cb0b10cb1362842844da92648509b22dcc50ed2ec7286d96a3a415e6586998a22c728cd14e2ec748b533ca507099e3a46c87496e1a636ca11321d2618678db2d42d4bb0a11866586c85d1d2628768c52c633c618e91b2284558a3196668698a286d942668c5176589660e928470850c7499a15a649671961d25086494a196a78e15d4294d70db30c176648b11b6334748c50c92dc658e1544324678d7196314748e10c92dc61a7e192384748a312e2ac294d711a10a5b8c30c51d236c5188328e29cad22c29c688e91c24e98e1761972ec2eca1324768e9146192418748c3364364cf0d92b43b4648bb0c3284748a322c3b450956344176648cf1b22a4af0c318a564678194c53245d86f1a22c4508cd18e659721861b6588b50db186508af0c3192628910c52a45d86c95918615e5d97219236c5d8b929c6b8e10c714230c54850972162578bb2acd5)
(br 109
(k 8 27 0x5f9d21d2678e105599652454957126182698953b433857106234a39da21cb28768ee4fca089b1965246c8a914233c558ad3343543b4c11d23846c94a1b253832cc115a146668c91723643045c8d1142364708e919243866a7e1da2e5472bc14a578811461444c8970de2cc4688317e4fc5087f05c9b2748d31c25b8558d31922bca09471862944d8e131c2e4608509222143f88b12e2745185c95e08b3a48d0c115eab89916e6b8568af1563841366c8af2e431ca70af25c5d82b4c31c226c5b8bb14e5985b85c9aa35c4995311230435ca9141294538bb284e5)
(br 107
(k 8 32 0x1cc5a8830b72742754f07f28420d510ee05b30c658de17a468a787b196284790b722c55c9f936146448933a432ce117e6c96f5c57d5bc6794a26c3b837b0a0de1b25286912220c510a517aac83785d5041753f172282468813a43a49d14650c5894d17e3245b89918a23c28c6c8cf06f2c43155912e224a28b73846a9821822546793f0f62cc5a8bf0c12f430cb90bd1c25087d2922744988b0b51726a85a8619722cc608e11425685a8d91724786185f9c22e46a946728768e10b119e608e91924fc4e8d92bc1ca5a8a11962f4629561aa2d4a88a714a2f4628c9162304418d91a226c729411c21d2658748e52ac3045e8b915d2d4354ab0b928c498ad14a6198e0ad1c2638ad8be55c4c88f0ed18a5145a8bf10e555612a62442c4890c528c3a4c10ed1b220c688c925c18e1a2a2ad228caf06c9c23b464a9a1d2344234308c529a26ca785e9121b44b88b14e769561825b855966394d3)
(br 105
(k 9 31 0x2c45ea8a28ab695a1dc5f8569121023e94313232c598870cf1665d43b8872ca2ee2fcb2ada518a70870cf0bf29428cc1162264538bb19452c3b91a3245a98a0b6882584ad0ee1c4438b30c15e42b4a31121f44c8cb14ea68a985196629444a8e07b2b4598569822444c87714a1c43e88919610e5191e28232458891112124328811461f43c92a18210e658a328e255550bd14718a588a911e3644c87314e15a32c518811624ba9214a33cc33b40c933cad10e292528bd0cf29c304b50cf1ec4c9432aa28ce105899e5545d8d92a2594a19411361bc4c86085295a504ed0ee0c12b48d07514a3b4cd0ed28c304304ed314314528cf29c29cb50a711233c8f0ed11225c950bb0d92d4668cf5343446786795a15aa1856a8228c3b4a7132255453a40c516a28c478be2d21622ec5f0b11d2a094b28e28d4303f94729653d437546a45a8761322f4648fa1923145a9830b15bcb08439220ee25c3b0e651d7d07d28e2545a93616f3046c8c916ac982146cb2626ca70e922c28d51186768a92ac32c33cad0ed2f43b4cd157197314504cf3a4648d11b25782d4e90a515a1662ec8f38414a749b2304b7029d692fa57c2f9612b6749492aa53ca388f083314528749862ac5b89717e32c678bd1b25044d8c91c2638e5)
(br 101
(k 8 24 0x354568568b92945888f0ed2ac628c3364548a28b33542b4c536433c7905f30c5d86c9562a45796712615e3b4678ab3045e8bf142708d10d92dc6681e4d929c6386c8a513a08d364970d94fca48a117624c65cb78e11561ac3f8932ce29cc706896e08d286b380798a18a5b86d18ea786281196e344a512e20c2e43649114f1a23c86c8c54fc4b82187b16625c4193a13a344a50dc2ce3a84698e29e6294517c364b38c50fe4d8a195e284cd3a4304c9)
(br 99
(k 6 14 0x648cf2b220c304d510e182344c50a31822fcb90c3156569ca25c2e46785b99a19a2d44691e618b529224c284af0f62c4d51761aa558254c316a3582b4ab1422d45c94e1aa1426697e748e1)
(br 118
(k 8 18 0x49972668448ab364335470d125c384b51432a45685e943304ab29e2345f8b91923142fcd504ea9e3246086098a524cd2cc3841bcd91821e45a88b29417e6c8748c121417e6c90e1ca418a50d92ccab86c97a1ca2f44193628ccf0a30cf11229ce51566187086489b16628c548c30a5344cd06697a17a488d50e22fcd905999a19a728c91aa364688c514e28cc10c918619a688d51525254f2dc2e466826ccd304224e113a2942dc668c1156688628bd12238426c60c7712e55c318872aa609d21d22e47d0cd51c618d904d86b1866685b9a23946c92a1aa304334c91ca384354c314a364b32bc2dc2fc5c88f28e0f4d90d929c5189516a21c3f8ab2c43a43349517e384728c91a20af3043d8a53143a4ad94e1d23446c956182314b30c11461eccf0cf30cbb)
(k 9 26 0x688668538b32b46485698a18a5189b30c314bd0b9354344af0c11a24884c8c11b222c548bb0ea192688528c923c4988533c344a10c118a30c364679461921726c8ab354364678c90ee1a4628fa192354bd0c508b3241f4cf14a478609665f862830cbf36412e5f97a28c2d65f9662a42e4669a21865785c8d928430cbb05097207d11e6c88b2fc4a8a71766a96e728a48c92c251c6a98255440966344304c50e52b45883046a98a5186c8bd0be5586a94e22c3d86a84484985d8ae2141c8813142c5472da1666a86296a1125598229c568872fc2b4a90408b110e4fc4e8ad146628729663445495e0e53544c94315a2c4a68a711e2ac9f8a915e2cc6c94208b354568a910a5a42b4af12e51428e588c9304538bb33c2ba608a48a133ca503054d2ec5f8d515a2a43142fc79186182598a30d52a4579ca294b73843941e4558a13645a86898218a4887292e0a13645a8c553411a24ce529e28c5c8e128a09b3644188d15625cd50b514d07294f5049b12e29e5a9652aa29549146292a28d5334334a10b50c13146a8e51b2579660d9354618e114509b304a699a1a24e8a10ab0bd2d4619ca09b3346c95e5d828449949334518e10de159314e50e529c3346a97625c18a728fa26414a5645c99aa78668bd18aa18c315a5f85f96218a53c5f819cb317a2bc2888907936426c2925987f53c518830e615b24c5e8b19b228c6d15e2d8b50c51665946b0b325c364a53342f4579761b225c5f98619a688729422c47096e1720cd50c334508bf1ca1725d936a08284cd1ca4c8608e2234304d10bf53c284c30cd0cd26c7d0be9592f24d8970cd1023f89328a53c3948d186578a733ce9))))))))))),
(br 118
(br 106
(k 8 23 0x39c524a0843a862cc4497e1ce9f86649b2dc4189111e16e5294f11a6c8a715e1b20af26c71a822ac678559b61562bc6789913a4fc8704510e5984395210e2cc244c929cc105c8af30c558a5166224629be15e564e90ac8f64f84b0cb966398a38d61d2418e71be30cb28bf5ecb582fc7b0d62e55b1b6514538b1296668458589561566f8cf16e25c52ccb27e19633c8313216e539430b90c919626cbf24c569ca0cd3a46c8e30d92fc6d86d94e1b6a58aa9522646086199e32cb5)
(br 108
(k 8 24 0xb699233c7387398218255859952294324664a51565d85299a156324448aa982334990cf28246860aa60c12cc7394711a3345d8e929c2ec738cd23c304524a719e39cb51a208b2b4bf05994f3a4810bb254192598cf08d13e224bf0b32ecad856ac25345285d96a564a58d15142947496237c2ac748739822945a8930df514b909d17e20c4487b0c92ac26c648e73045249fa8a5340da559a21ce5d8608d12944fc5f8911a22be6086492e53452aa61ce478aa99e2a4b7)
(k 9 28 0x21ccb2862d414a6597a32450d611431ec53821ccb25cab9470a55344288f29e254468524225532d4a18812c207f2c4a694a748748cf18a3245e9522cc0bd25c6789918622c2d8f228aab94711a17a2ec1e4648c317622c5f8c2ba8458bb1243a43a4bb09e2cc658bf29417e5298a15f3245f8c5196428478a699e514598c52a42be5296219e2cc6583c98a3a4428c32440931a4cf2d4ad34c4e87185baa61ae36ca50bb50c32d550e321c35ca911e3a44fca689f0b71ec30c5bac223424d531120ca54d4115b1a6a299217a18635d3f29e50c4287d11a22c4c92a1d25386582149d1566195512e5145b8a7136294b102957734c6b86595e62830d4b29e2c45e8e928a324528a7152314b906713a2bc32c5f0db29430cb913e29cb537c0c91a6479be1be408324df514bb9690df294578970672cc37c5288912e5845990a15b37d4317e2e44c93f13a14715b28e32aa6254448a916a2f4b783297e27e5d82b63d97e528b90852920ca2bd5514a274b304e966a59d2668669a21962fc5b8568cb56c4d8688c914b32c1cc9b25c344a18b11c22ec5f93f29450ca48a4a9626c588e1192448cf0c5192558689522e4e505d9561a257813257a9e1a6558a69452947188936c2bc628cb1be33c71961136aa8a713a0f27386289b1563446f85386b34c2ac6d8d32f434ce719ea586f8d10d12dc67a821ce33c6d96a19e15e6d86793e2ccb38a92e414e698d13a432ca5859cd339c6f82e54f0ee6140f657ae21bc34c5c88a0c42bce3152224598bd36c36cb50d316639c718a916a5c4b1ab213e4d85299e1b67490e17a29a6788d18a19e529650a5564aa93f13a2d4438b31ce5686f8579d22dc2824b977286534b78a913e2ec5b8a733c2cd5310a1c6738ab32428a2bc6f8bb27c478329b63247386d8e72e4176579572344c8688af09aa186d98a1a6504a533414a0cf5a49b1e42955911213e6489916a334548b9394c1)))
(br 116
(br 112
(k 4 4 0x668a936c549a61a6538b9)
(br 102
(k 8 23 0x304a689519e6985f8c15ac3557b2da28caf89b0c21bc468234b30faa783e97a13d27c594658b32944a8e51ce6882f4e71a629e5786997e2346c84f96611a2fc6c8b324c34c5fab210a5944188f2b465a82038a8227d4311e28c1bc7293657c699721961765f8bd15a1dc2bc730bf1ac2ec8f0bf1764985f9a620c15e678739762f47293617e468728bb2e49908d17e16616627ccb53cc70e719e2f42f4cb0c73546c8d12a40ce4f8bb1a62a4518bd1aa2bc6396a0af176a094f0b3234c9)
(br 100
(k 6 13 0x29e1bd4f296b695f08d29c22c4c8a72bc7b1320da658bd13a17a2bc2bccb13a459ca162304a88a315a2bcc31510e3394ab8c31f4a089b176344524544e72be1f4578cf1ae2f4b7)
(br 104
(k 7 19 0x534eb354738e30b535c294d31462b4678294ae93e07a538e71ca33cc10d72a411e6b8ad1aa6186b8c325433ccb0d31ca588528a33521f4498eb13223cbd0b504f9a617c378b49b25dc4c94a16f2241fc34d6f0512d4a52ee4786bab6204598a319e2f4b705b0a518627c3e8bd3aca484f9a63544c8b12fc2dc618eb1322fcbb)
(br 96
(k 7 20 0x19e35c574ad17e1bcdb35c3a86793a25472a9eb682aa6d97e35ca90d71b65a836cd754419e5fabe1263646d8fa1ae33ca704a9ae36c678eb0e32d4a505789517267a8214f33c27cd715a6184f94f136326a095f2d228c618eb17624ca48e51c633cbd0c30d714e1d53d1c67382b4bf0bf2942a4ad86928e31c678bf29cd3)
(k 9 24 0xeb11a30c4f8850b71f4e71ae639411a61b6214a308d364b10eb2d25443c87317e25c11a11667a9e638d914639cb90538589d66385397e1b2a38b935434c1ae578a69a65c47398e0c335c699b21b2538618a7063962658d71ce458758c71ce32c6196618e18e578a71721ec4d8b138c6d96a1ce34c6c87d10233cbb0a18d331c4587b063a9e678d903e98e19c458d339c35c264d31b2166538eb1b638cb50e328c364638e70c72e4678f22861b433ceb1b237835c71a8617638cb52442d42d4af1a61a66c8738ea16233ceb0d92442c4811fc3acd52541d6a58af058a8e2bc2e4cf1ae638d31b2224116588d71721d4738b31b238c6d8d32d42c43accf1ce1bc4490216a1144a8bf3542dc699764e82c4eb1ae1d65f8db1ce2d46a8a308b1625995328e224af14f0fa2d4e7069122658bf0b716a5c8a799e1aa5186aab62a22d4658bf1acc702cc9d2dc468e71aa6c8639c61965d82e4d90d9355411a69f82aa6596a21c578eb1431aa5c88d0a995e3645a8eb53c539ca0bf33ca389512229c598bb27e07533c588c317e758d71b63542ec1a6a68a72dca38951ce35427c618d52cc39c8d36432c6c9ca38ca50b71411726585b9ca1c67389b0c735411a698eb33c53c678d530c354204c72c64fc6c9412bc13632ca799e39cbf1ae13f2a65f94329e29c5d8b70f62445194912651c4a9b654838c728d92bc4d8bb1432fc364eb10617e5886794a18e2a4e70c71d66b82bcc71ce35c5d8db22c365410c71322c45f8a51762d4d30c71a61d6588cf1766195a14f132574eb1b632c5a8bb1122823545887715a2e4759ca30cbd))))))
(br 114
(br 104
(k 7 20 0x578e11ae27c5a8738d71ec5d8568648e63846b92618e2dc911b219239c5487b16a4585b93628cc91761dc4688b0d25444389b29e5547394133c544488931462d435cbb13a18a5489f0a329c324cb1b2448658df18e33caa89113652c738e11b29f86b98210655470856aa229c6c94a196668eb)
(br 108
(k 6 17 0x1922dc6792216e558b51ce3842dc7393655443873a8e6a8b11c254ca793d28e50c5488d16a305410e729422c26cb71c639c648871c2264528fa19e3045295a12607d354a296e21c558a518a384588e72e4304d7)
(br 100
(k 7 20 0x13eaf87519e498df5244288713222c7382f4a313e31c5f87d2b257cb928e314152538c538c2ca6f8af11a1f43d95f13e51c5395917e39c54aa20fa37cbb0d528a334548a328e2e45795117631c458cf18a5585f8ab1be7085a4a58570f6294438952aa4fd5309d18a558af152152678678c551c126a98a554414e49a861262bc2a549234cb)
(k 9 28 0x3846b8db18a1be5d8e716e16e36c6b9963ac35c738cb18a608738e11b63542c46d96e19e36c5b8bb32c2ec5b93e2a20ab36ccb0cb57c628e10cb37c37c658b129c1825f96e398eb58c15617e3999639c9e829cd512a1ec6d9820a532c8b0e718c33c5f8d72c431c6b8db27e32cbb0a497e314e11d6a982dcb528239c182a29b60cf32c5b8d528229caf0c133415a658bb0bb3044e9ae1762bc6688b14c35c7309f9b635cb10a719a2dce11d6a182bd4f156314514df1361f4a08950c136c3ac990c115611a638bd18a2c4870b129c35c5f8eb27c36cb538c16e558af1162ec528cf1ae156156528cd36c32c628b514a1aa6089f26c1b6558bb19e4486d8ab13e314e30db39c314538e32c439c5b8cd3847590617e17a2962b25b96a16ea19960ab2fccf19a39c6b85b9431ce33c4c88f17a35cad0b52ec2b44c8bb14e2f44a9b617e2d4e30d71aa2dcb10bd0bc93d354b48b715623cbf19a708eb24c2ac32cd717e14e35cc11ce35439cbd1d6518578ab16e2fc9e8c51ce2f4518354bd12a274558e728e504578cd17e7086d8d52d42c6658b538c334739820b188f2ac3e8bf0e2658ad29e2346688733c6b8eb2a4bd1c26b8d563c3555f0d50b64c8c78d5132428931521ae36c4c8c51062044527e55431e2fcd51ae3153d0d51c215e6d8a91f436816c544e1354628a97441aa5f8709ae1aa6d85f8da16e4f4c50db18e3125f96d18a4f5415e4384758db1ae31c35c6a9521aa4886d8d5505630c51c235c384d52aa388638d721c384718bd1aa07d28c1f49935d430db2d45d86d94a1b63846b8a916a4e85e8b71524f4629ce3342944f4d519a1aa5f8d70d72ec35cc730465c7189914a2c4428872c62dc738bd27e274708bb37cb9))))
(br 112
(k 9 31 0xb93549e8971221d47194128a52c528c90d530cb313250c4486295a2922b44a88512e514ab8c311254c5294328235d4d0cf23c538ab02fccb2f4294ad0a515a524b70a510a2dccf05999e4685e92a50c294a734c34c558b314e2e49d04a9aa314558ad1922f4658b94fc2cc27cd104a97a29c528970fe4f4599962144c8428a73241626c8c92e432451ccb24435c648b92dcdf0619aa37c3546f97a1664b8b70b32942dcc50c51be5c9d617230c648b71ce35416e7584e8b92da4f4d9196234a08d5314718d117e16e6994616e3642e4649be102698364cf1962dcd51a20cf3acbf0cf38c738a08d3192274538db1c65e8d72a41963445c9be2dc2cc6d85299e28c428a996e35c478d92b410a5689728a29cab8b730c34cbf03b9d629e518c32de5045f93d0da3444f8811b26295e1a61b26a87596e1b2ae87f13a2bc6d86c8db2b4354bd0d91d65c829cd915a3acc51ce1466886b8d137cb5015659ca998633c648bf2ca2943b94e20cb792a0ee5685396223429c2acad36433d5b15e1452b43b8a315e2ac2bca50c351c4a88736c1b25788d1262545f9021b65a8354cf1b6364ac8a70cb24c5195213a28a354a714a36ca988916226ca097a1962fc4a95308937c528b13442bcae94914e15e658a3314cd)
(br 108
(k 9 30 0x15a4f8e709f1ce6b87395628a39cc30e711430cc50d72545c87396a0b714653ca19590d627c5f87d16620c1e8ad114eb0e71c61ce37c710e71c64f87398a1ce16e6b8c313e186448619161ce38c5b90a2a438c911b439c6f8fa13e3587395a2ac16a39cb70e32b44585fa8a1ec518c50e31f42fc5a90a564a784f4b717628c739ae758758ab1ce33cb309f25427c599062e45d0274b715a758e718e16e2d473947112304d7073aba5342286515228c608ad184eb0425645f8db186304718e715a31c6d0e71822dc7d0e720c156718db1ce28873a8237c38c739661ce6786b92a1ce698739723a8cd05b97e51ca08b310629c3e8a318e36c718e71723141f46194918a224a79431ce36cdf0a3254678cd1a6408698cf0c52ac738739861c6a08d70df2e437ca70e7334534569d6468468e70db1ce38cb50cf1ce5687392a1ae2dc7391e13639cab18e1c639cc514e18a6f8558df334990d70c718a6f8cd16a34c688c317239c39c468ad3aca50a718e2ac4f8a516e1c639cad12a18639cdf1a6588718e719e18638d3f0e71be5886f94a33439c638739462dc698cf2b45d838ca315a2dcc51562ccc90c516e39c5f8618b71be38cac8e72cc524549411662fc718e72b430d4f0c31ce5c85998e33cd5)
(br 106
(k 8 30 0xc32bca79c63244f88918a4f45f8c719e60838c619825282bcc122c30c5790a1c64d8609220a738c9d1725444088f19a2d46b8b10bd1ae3345a87195e54ca58579923446d830ce31a2558618c519a4595114a2c4324718db29c1c66b8cd16236c5796616229c718c51925c9be2b41625c8c91521a229c4e8bd304668ad39c35c2dcc70ea59c51c66a7e1ae31c56a9218e12ea392629659c2d4ad28e6886384496e4fc9e94720430c7386b1260b52b4d10c732c8b06394919617c4588111e30c890df16a52c4088b11e4989127c09724c2d8831ce1e46895a2acb08738d116627c870cb52c6046b93f07532d3d2a427c688cb12e2144892a1963d85b81ae3caf2164d48713321a463145156548ad986254c50b319a19a618810f639c6282cc8328e688598b732c2a40e4d12b41ae3345687d12acc86b1364585b9222d49d0ab0711061264a9665645488115a264638c52f42d46f8c52b250ca48832c4eb)
(br 104
(k 8 22 0x2ac4d9be1c6578c30c517a30cd31662945047194f2b4699562dc37cbd0be2945f85b98e1a6318c30c3214598cf21c2f4cd0e323438c638cb19e4c8a904c8bf0bf51cab0e324ca794911a2862fc7198618a678b316a14627c4d89ea9256c628cd0a32fc6797a0af2b466889126529d618e2f47188927a1f44289f16e2942ac719322d4ac8c31666b86f8b70449be628c30fa2fc4c88d17a146568b319e1be658d314a35ca38a912a6482a65a8a68870892d55515a50ca094f155334648c50af23c264a737c528b319e35cb102f4a70a72aca188316912a529821a629c6394316633d570c114a42887041a864c88d1023244d820cb31522d45e8bf19231c559460b3136a8831d3d192244a59a62d44c8a32dc0b7534c7146335410cd2c4e7)
(br 102
(k 8 20 0x2f45388f1a63244989b2822ac33c3688927a29c548c728c3248104499235cad143192a7857cab2864fc4e93d14e2e4618bb2c428c8d39c6d8cb14a1661b62cc738cb16a5886d8c52942948912a14a14a5694718e2545c8c554c6b86597a1562cc930d329c1962cca79b6146588629721b6a986b94ea58628d750c30c738c51ae254a90db324df0e70cf14732c608fa14732c608c21622ec990678b110a23d751965a8a50db2b41f44c9561b6618a682b4ab14a6b8b1314eb)
(br 100
(k 8 23 0x14d2a4a494114e678c33044085f8a397a5186598a18e429c61c631cad0c735c57899011e62a8a5484fc628c32b6a28a936ca986297618a5884794f15a5e86b88f58432c458ad1ae1522b4db1221ae314bd11a0ad17a628be17a448658f65a45893a0579b64e88f29c2bc3153d0ee2c4538579b6057ad26d95a18a5e89f8cb35ca50c331c31436c578bb0ca4494d0af25c5bca90da1f4518bd11a1ec538629ae408534bb0bb0bb4f422cc565c3149d0bb0acb18a70a531c5e8628bd28cb937c30c2a230cad0552dc6098e0e32b4304bd28651829cc158c1c6638a355c17ea0a9618e5485b87b11a2543e92226433c548bd0569410dab387313e1595accf31c2a54b1164f4a88db1671821f45b94e50c4c9a611238c34ca31322543e8c11b6314850872c4e70b752c6f31c5196f0fa24c6d95f13e738a90d329c5f826ce733c5e9491962bc608bb14a35cb3)
(br 117
(k 9 26 0x658cf1b639c4794f08d28c39cae95a18e28c6589730c2cc38cc31ce36cdf06f98e18e568e313e1965784a97e26c698cf146458718e7056996638659ae196a88cf0d728c990e719635ccb97e1ac1683908a1321655511e4fc418751022a6a38e31ce2944f99e1ae9e832ccf14637c738c71ae588db2d4558618e708d33c71871867a9a4c87192a09532c71ab235c175274b7136564739b61863c8698df29437cab0db28c1966b86598e28c6f9625c86785a8cb14a39cbf1ae14735c518bf0bf33c6f89336c33c5b8930b751c6f8e70f29e8830df2b415a6d9591962fc9f05f99ea982d4cf27a234498df16e34c264d715a39c658e30ad30d3f0c31b6448578b713ea484c9561b635cb33040439964f8991a6af95728628c608e31be274408bf0df0b10f64f44f49f0872fccb18234d4716b0a32d47187195253c468e733c37cab0df29432c21c6998e2942949e9c65245587707139c608df2b42b45f9b604a94532cb096928638d3d0ee594528ab1a636c7386598e1966f8a32e4bd0608ab38c4788715e37c5b8c31ce17253c0f6a4ac628c2b45b8a32ac328e735c4b813656d632e66b8b910639c679652b238c6194a186698678c70c337ca38951a658861952163162678e716537c9f8ab2f4c5)
(k 9 28 0x32cb917627431cad1462bc4a85f8990a932cd314e0a28871461a4bf314478b50c531c5686395e36c548164a315a36ccf0cf0cf2d44d93a18e254679862f4c138c1c632c568a534c639621c64f45184f4b930c69832c718a330c186719564f45d8d352c52c52c5d9471865595b12e514d705c986a18b70d31561722ccc32c41f4658bb18e4f8618bd29a51c598d72a44d8af2820b319631ce31a62bc5b8b12946d854cd72b42ec6186916e17a2c4e314a5a8a18a297a34c65852c6197a5c828cc336c4485c93e1a6528a19ae2bc5b81ec5c9862d4b1314539be0cf176698d71b614637cb908f15a31c8b10616a31cb10db0a396e16ea98df146286a09a618e7186f95216e2d4548df19e38c6d91e16e186518df2e4b39be22ca89591565d44195f1365046789916a2cc5d8db1ae27c9e87d2865884b8cf1562cc638a31522c4718db2b45397a0bb13f30c5c9be29cc502dcd72f4528ad0c70c321c538a538c4fc9912627c27c5d838c7333e2f41269e8c711e52d771862d5471462b4d30c714a6285e95611e5c8df304e7))))))))))),
(br 111
(br 117
(k 8 29 0x33c51cd11b6192344418bd51cc78e716eb186787636c430d119236c0865e8e716e36d635d43447191e1c63249f0d113e59c5b8db13623c7395e1532fc678c91b62dc9e8e754417e2389314719e2b8db16e39c478f21922fc5b8e722c3445f8bb1c636c770ad1922f47190e1a236c5f92e1d23845f86d96a2e4a70bb2842ed3b0bd2cc588ed0bd13d2c45c8771ce29ca089b19210612c6496a1664b99616a32c7689917e6185a9ae06935c498e908b15e648ed17a17a5984199e14a3e85992e1122ccb1186628d5)
(br 101
(k 8 27 0x2e44a8811a210e2e4a58912f4b91a61a49d88110e345530bd17ea38750c90ea21c890c910e5a8d70812bc3848d0d150421d3d0b912253c9e9da0970de6494a11a6d8368bf06d1da3246d91e1522f5450bf14e2a53f0e117a36c571160bf324334bd11236c650bd25c2f4810bd16a4e8648bd294344c724c38430a4fc548970912e4c515e234c90b93b46d8449a231c2e4bb27c31423c45992234638a105721c1d4238571fc488a917610e5e82f4a151c2cca70d118a5a9621222fc4f8c90b11521e4468d70ee394328be11eb4848ab61722f44687925c25c730b917a408af30c30c3c83644709d1da2f46c8891221cc9512617a4b87519aa386893b1722f48708919a5a86698e34c2f4a51ae14a7295618a2ac6181696a1ac2d4a70a92545e8bb2a22cc4599e1b2344284bd14e2a44d8bb38c3947088713f2e4e7)
(br 115
(k 6 10 0x34cbd1aa17a2fc6a89f27a5c8728c31d23842f4b91aa9d97e384538b327a2ec6d8d52a42f46796a17a26c284c715229ccd)
(br 87
(k 7 19 0x56c648648d75ac5ad4113627e0f62e49917250c893244794d1aa6882b4c91a63546288b1666785a8d517a2fce31b2116528b58d930c3146b8d51722cc718d94ec3440ae688e32fc6a84f9a64ec678c31b2558508c90b55046987194e2ac5e869972354628a529e2346c8c32c47485f8b516634c528b71ae364e10d91a230cdb)
(br 105
(k 7 17 0x2b433cc517e2dc438ab2ca1da2b4558c90ab344bd0bd2c423c771aa1aa2f45693d16e35cb3314728d10be97a5896b0e221c674bd244648b72aa5356514a2b4448b31d25c8b28b919e5246a94e166524e30c917a2e49e8b70e12cca48599361da3a4c30c324c2cc7295a27a628e32842e4344bd29e27ca98ad29218a2f4a508f4f41dcb70db2ac538b30d138d3b)
(k 9 26 0x2dc588db1d2354136504af9a25344788708929a33cc504798a5346792210e244a71d2354c90cf29a35420c6a8cf26c13a648d553c3246a8db23413d23cc50d51c65092e18a14234541514a38e90faa58950468599426d959286264a48d11d238c24c508ad1922f44c8598e316e324b11aa1a2538aa0468a10830b31aa50886b19b62c668859a9226449943163324748e361ccd0b719a2ec4e8b31aa708638b714115a1a26786894e354c91d218a2cc6d8d52d6a58e14fc0ee20c5353d314728bd0db33c588649b2354708b717613b36c6a94317a264b31c63a4a50ed083384748bb1a20bd344ac8a527623c438e91c225cc919a0c5324748d127c3445d95a354b90a98b31c633c6a9491c6669732763845248717226c3148f0db2846aaea1b624ca50a510e5e85e9621a233c6d8ed1aa9f8c21a24f46d8c519e2f46ab021d23845d8c90e92e46d8478b9344678508d110e5e8d50c438c62847a7a2cc528db1aa14a678f21723446d8cf1da3549d2d438c6a8cf1b63842a47096a2941547199a099344708d52e41a25c8b514a334638db1c633cad1d25586c8ad14938c4a94717617a548b90b938417a5c8e11aa688649360c51c62e4549223447096e292354528cd1522f45c8d91c2558e92fc15a6489113d314508ab1365045b87297638c38cb313b07d294194c511a27e508971121c4a289914e254648c729e2fcd91d26b8a285e94232423ced0c52746a85a8c935c3548115609612e28e5dc4b8c52454b2ea5649e8991763946a8228811ca354c90649625b8628d91aa4f8b52e42f4a48931423342f8ab2b42e4b594b1922a43149908f26cbf19e3a4c3))))))
(br 117
(br 93
(k 7 20 0xcb1ce36c4c85f8cf0b935d4315f1bc39c678bf15ab5873a9e1ae29e738bf07397ab588f0e71ae33d411e427a468e709b35d630cf344708ed0a3879364668d11c25383c8e72c6618528cd1925b81e4ad1da29c1423794f2dc0da534791da1f5990a1126218bd166629ae32c718e706e2b4338ed0d72e47086594e15a2dcc50ed2fc6487389f2f432cb30db17a2cca50bd29a2cc4989f34426c5b9d24e8d5)
(br 109
(k 7 18 0xee39c748a10a620c76ab22e4951825b8cd102524a089335c4b85c8a094919e3a4bd1da35c4b93615929228e7497a3b44b8b729ca287687697a224748739a229c3c96630c3345e8a71da588688c117a5142ccaf12e30c5c8b1294334768cf1ce19a33c5994a478364af18230c418b11125144b8cd1ce3b4ad)
(br 118
(k 0 0 0x0)
(br 103
(k 8 23 0x748d6254298870cd1a6538e709f344a18608b50c1286589672b24f43f95513e7182dc5f31e5f47387f15319a08e60a8e15150c2b14727c19a5b8c612a5b453ab21ce3c9631a65f86c8852b224c2e9630c12bc56462a9a1e4a49450fa2acd70c10fa1ae4486b98a254688bd29409e31457102608cd059314c787329a1824e94e14f29c2f02b9d23a85384e1fc2e8871ce1826b8aa8c11c45447492e19a5b83a8b72949b0e91a23645a96317e1b24a8c50e925c2d458a861622e8609564782f4e914e2c46287495e17e3454329e1a25585a8c523c3a46889b156314790e917e2d45794a16a3154d1a627c83058a8e514538971b235c0ca2385733629c588c31321c4b509d1b23f84b93639ccb)
(k 9 29 0x608c31563244f93d12a2143043244189f116554af2762aca788739c568b51aa0ad3249b0d523430c528c919a5346a851c7714f4ec354244e12bc384668c30f63f85794f136354a12dc28e5b8c91aaa286a91e0a13346a85094935c6d0b719a1ec698c31d22944a8c910e194378af11e4986a8b72146ba825242f8771065343789b11e514648e919a3546986b8b719a354ab0d530c3545b90a4586a9a21a23549731439c568991aa38427c5c8ab15a2fc6713d18a2823e8ad17e3c85585697e2d48f0b70b72fc628ad15617e618e10d71024986a8c327c35cb907729430c8f1a24e8738aa89f2dc6b8bf22c39c6b91a27aa389536415a5f8af8c515a6b85b8b55142dc5f92e2863848f0af4f451c9f38c3545a89d1424eca489332c2dc468d70b73a4658e30e12645f8d10c530c344e71aa5381a66b93e3346a8b518a29ca186a8a70c534c618d922c2d4579c65883447199a2d4334b114e2bc5f9431aa2643a46a94a0b514e7494935c324524cd0bf3642fc6ca8a1924f8a2a9e19a5393b1aa38435ca12dc354cb08d16a11a54ca89a24ec6a8a739cb30ab13d32c628d505295a324b38b114e304628b31b23542ace306c95a5c95e0ab314688cb132354d303c8711922353d2aa3a4578d90af344292658b51d23046c8c91ac324659c61a23b8a28c91a2304b30a2996698d527c35468822c64959276544a093d5744f9631226986a9667384ecb89a2364668a714334c748cb2fcbd)))))
(br 115
(br 93
(k 6 23 0x873053f1da2e4a78b532c304e528238c9d8c717a26c5384a986284598d713b1d238c2dc768c329224cc10e31964f8ab1722d4cd072a863347499e17a6d8d5)
(br 114
(k 8 19 0x578bf19e24c4f84f912274a086091e14a9f8bd15a17a6d8708649861926889d916182325530e113b3454d1b62e43846893d28aa78a196e2f42845c8bd5055d0ad1825389905e8b91bc192bf8fe1a2af85ea9e1b69d86d93e166a885e91a172568658db23c678ab25ccb29a18e9e9512824fca1860a762643446596618e4f8a19422dc294db0b71432e45295e0a5344cf0c12ac731430d12e4a893f1c216632cc90cb17236c9e94a1962e4508a723c2846d8b92b43242bcd10e12b432c8b0ad4ec2e4648ca29c509121c22dc5293e428658c79821c25f852a9e1ec9f86595a2e42fc569661829e86093e2f4a9)
(br 99
(k 8 30 0x2b4e31422fc658d11d22346194f2a63340b365c571c633c0cf5ad4115e3582454d0bdaa6a0874a9227c71ab61a633c619492b62dc71a8a3442bc9327a2fcc90b71a23347319e54cb5af65dcaf96f2c255c4489d1c632c688c316e5249e8af17e1ec669361d21a22fcc119e514509731565044e8ba99a1c656866996a5830c6795a34459a7e0b713e6485b9a2142192a08b312238cad09f304324bf1569d834cc11a22fc4d88d16e30c558cf29434c718e90e31926088918624c5289f1a232c5587697e5483b4ad0e32dcb08c114225c324d30c12a40ea648a953c34c609022ac398c32f46d8e1)
(k 9 30 0xd305a9a22e4648d52f44886a82ac9f0b52fc2948f09f32cd10c91d4439821423440c65e87712e408950bd27c3d8a08cb5c42ac5eace17aa98751222b4a499a0d13045f8b51a635ca90cb0369a632c5688b304a99c613e1966989b19a38c27cb915a448608cb09f514468751c62b42d4d71412441221d4c1106254a08e309f3446b8d52a21ae5a95619a5b8bf3b43b4549860cb1725743f9a61522ac3d8d70d6668698cd17e4586993e1f42ac1565f8d5304438992826886996e19634ce30d330c930b50b532434c892d2574a89430d31413245e8b5186668d10b52641a65a8f26781949d9a234c4ec568b911a668668d32843b4b70c130c6a8e12753d2a25dcad8e314235c30423cc932c748d113650467866986274a788d17e3543447196e19a5c8748cd15233c910cd14d27a648c316e1525c8e319e354d30e92f47094e1a619a2e4d10d33b4718559061c65285c92219a38cad0ed1562fc9f0ed1a2384678d514a4e82e4d31963244f89916a38c6a8ed2a4850cb09d9822a4d10cd29c568609da35c5e8528bd30c3449b16e33c718d30d119634cb54fc2445f8d319a19a34c6a8d727c53857c4d899344528bf1aa3855b0d519aa88668d516a2e4699da1822d4e30d13243a46a8d133c34c7196f2a2568c32bc1923545e85e9a21125a85e8ed50458ca10d52bc3b4ad0c917a2d46a99e6989d27e1f4b30184b90bd2cc5b8a912e2ac6a89334c2dc6a90a2742da698b71162ac6b8c32bca293f14a2b4db))))
(br 113
(k 9 31 0x2dc638ca8e5141365951caaf89e8c113f29d73053abec08238d91ca208af8e55b412633ca71a22d8638e51bc4fca08d124416c5684398a549921b22c4629631ca3e85b8678d527a17a638a93242dc7d0c96042f56d2c6a5831c3044d97a1bc3d8a39b2394364a70b71b23948532431c72ac616e3e90616e304569531621f4488568b71821f4488b15a431c728d90fa355551491b21bc9b1512f43654b0c90c515a638a91caa08638bd1b23948d56431c728d90ee52c4292e192364728b31473046a94b286a282545488913e2b45886f2d618ea08c51a26486492e2f4599434ec136304378c51ca2a453a7625442831ca70c52a4568cf0de2f4c906b8bd18229c4a8854ec7d0e52c4a105b98270868870875122224c71aa3949d8588c535c568609921823f8b317a5284f8608728c726d3b0539ca2a4a593d13e64835467936ac9961b2324568c50c93942a54b0fa35c708cf2ac1b216f2dcc157c64860aaa2d613c6b9160bd364364c51ae4c89505e96e304b3a96296a386382585f3166c8c91aeae86c95d1ca3040fa6c8c92453b06098a324971633840a498a6097358cb496f27e52ca28574c55944f8891ae2b4748bd192394a50c5182204388e10711ca5b8e60e51f45289e9166583e8cf1c25397e0e131c5e8d90aaa76294538b1106564709821ca2accb0bd116384bf1aa578639da0d75041ae4dab218a13e4fcb709f10e548a7162648648d51ae4886494b07f35d4514b2ac304e106299227ccb0911c25f97617a314568af14e2fc6788b06c8e12dc9d8d11d217e628a10b726c0f4cf15a16e33cc9304768db1562ecb50678ea27633c83058aaa3385a8b21fc25c439922442d5471661da3548f0c52942c45589329a254a38a70b13b467a7a0cb30214550ca912a2ccae98a31c6793e2be324a393d12631c6a89f19e5b8a385594a1f4468cf1da32c6a95e16e6b82863e98a1427089114a35c5797e394d3)
(br 109
(k 9 29 0x16f0c74fca78a711e1fc4f96315a3445d8cb0a79ca29e4d94b0e5504768e91663c81767293d1b230cb92843954502f942a496b14921c498c329e55c2b8de1423b87118a31c3b45e96e165292768870a24fc9f0609da2dca91455043f89b3341da1629f8d118a2a45b99a26ca08a725c29c6c85699a4f4394b7384394538911362849e8851062742a4609da0e52b4e11d24683842e4c33945e8b70e13a4a51432ae52c4a93f0cb4f4a494712e22c4d94509b2cc3048d0e553ca087294e2dc669ae0e5294598b114e1bc6699e1d23145b8b105d972728d517a182598cd0e52b4314708729723542e4d919a35c59a8219a6786b8e51aa2b4628cf0c5334598bd29461a761c2294658d70da2e4678c712a29c5e85c84791a172508a53949f8c105088d304ed0e50a1334b309517a748d92bc1ca658ad19a19a628cf13f11a5b8748cd18a6b87497a50c172608af3b46a9562863a431c6794e18233ca10a9224ad8711021473b4ab0cd4f4478af13e17a30c468d510a38453a9a1da51c538d519aa98628cf17a3346aa8217a39462a760d53a4b918f1aa3b4354bd0e54f4214790b127c9d8cf2b62bc40966344d3)
(br 107
(k 8 27 0xd90c72049d9591320b72c49f0c33042dcb909f2d42d48b0609b252863a8e25418e588b924ce91923143326284faba544a389512e34c1869e93b282524509511166c84f8a51b22e4b10d324c364810cb0c14fc4d94b282a28ab384588ab524ac85345c98e228310a498e30c6d0ac98ea28950c75a4471862244a8e1172284ac8c5106ae88b2a22bc9e89928618e32c2a6d398b2d44888318a6987f16e768648c71c23649d85c8c91822d45b9d232ca70cb0993043047095a0852e45688f25c385510e122c5086094e15a9f8708cb4ec504b10c3196559ca16e294398b10fa32c568e50e53b4b30c11d23b4558c918a6782b4608b115f26410e708ea544508ab14e7287f1b252c488b718a14230c5b8cb1061fc599432967685e4e54ecbb05b9da668d5)
(br 105
(k 9 29 0x4097e18a5894d28e0ea6688f0b12d418e4692a18e4c8970c50bf18255c930cf16e9d862962528688b128e31c5b8af282a2852956748c928632c598d50a913e15a688b30d529ce1016a50aa66783483b2a4a18770da06927c5e8cf0c6234c10a907d3044d8b111a07d3053d0cf17a2c42f86313e24c3b0a12149715b51c304a70cf1821ecb08cb21c1694d28250842aca1530b4a3aae182a285329226c458608ca50c27c770c228a658792244a82c5491962f43195531c31c4f89326432c27cc117a254910b10ad2d4b083498e3044c8548fa12a668bd0c726c2f4910e921c2f4608b510621c4f844ac23b8618cf0f619e5488512e584a10bd15a658608cb1d22c42b4bd514810e92865ec6594b18a5145e95e16a50c638bd09b2b433cc105e8b64f8a191617a21454a8a17a4b8359061824885e996196334af23c1bc3147b11e18a2bc568cd27c6786690e2a4b30b128e2543a45798a2f451ca116a559da18e314ae8bd15a334a18890fe2bc648b31aa5c8e5)
(br 103
(k 8 23 0x3b46096a284d92762ac628a5136324689411862bc6a85b4619961865f88315f156204478831963e88506097e4d8648d10fa0d109932cac8bb26d4107d2ad3b0c355422c4ecc11aa344a50d11863b4870d12c425cad065992294b30d11961966486590a364448ad11a524598932bce50d929c2fc7d30cc11622044e9422f4304690e526c57d450a91e42f4ab94725c18e9d8bf5549f88304ece516e29c4b94526c5f89d982a0830c258b71669d8a728a4382848d12a2f43489b3242dc5f92617e394a50c72141ca588bd1922766384d9825146186394e4fcaf3a42be1762da5e85e96e2dab38649664d9d250c548b517e2b4538b118a2accd)
(br 101
(k 8 24 0x524244931a211217a4b9861f430ca50c317a5f84a8ad18a3453b0bf1522f46888f26c21c24c439923445f94212a2246295f0ea2849d8529522b43e9492ac05e66c479922cca089b2bc419ca31c9e89f19a1a222c3189f12a29c3645d8cd3645d89d0ee13d3d1322443185f4d90bb3049d93e13a6185994e554c50cd24c558578fe1765f85790e14e5488f3846a8438e10874f42bc5f89e9021d4630e118a21c508b91bc385490e1172244629323542e45d8bf1a23549f04b9473645a8e50891a21c4b598e1b250c5a8c12c65345094952cab0e524c5e8c33b4364b1)
(br 89
(k 7 12 0xbb304688ad16e728bd142334af1423147085b9b21825c899286768b51aa4ece51aa2749e89f0b7192354b91c211a13e11aa49da3245b8d53343346a96a0773445d8d50b93647294a1a23b45b8e51c2354394a51325f8628628c73b4648a7132354728d92bce9)
(br 118
(k 8 21 0x6885b8c51a2708d51b2578668d51bc748951a25b8c51ca3546c85b969384364b51324185b8d91aa3c8608e13a45b8951ca3646a95e18a488608d526c538ad23431468895142354970cd18a3544183e8b936456856caf1527497e0cd344548b9106234ac8c10af1aa748e131c3946385b9613343355316a354c30c31c22dc384688d51b2578728c72b43447092e19a3446c9062d43645c95b0b93446a86a98e5fa7e2b6514b08a715b2bc6894d16a2a4708e52860e65b8d50d11c23549f8a73043545b9b22b458a7a1d23442fcd91aa1a23046a8b11c26386a8489824786c97a1aa6186a96a558748334b115a2d45f8d1274b78709ca3643443a4cd1c26386689b3042b2668e91ca3442fcd916aa286098a1c22d4a58c32acbb)
(k 9 29 0x15e628a91b227d414ec344b905b8bb3144d85388d344568af30c15e688c72c430ca51561653442e4c318a304344a11561725785794e648628bd0ab304bf3946685b982284a793f15a4f4538931b2324e50b7204394770e6274688951561821ca5386296e4ec274cd0b92d4394b095a0b9394ab30c3945b93e14e2b46089b2bc5488b04f4c13945c8c919a2b40ba15e498b75244f5890f2628a91a21a22ce5c8ad2ec334ab2fc1825d87295a2d46685f10e30c538af23c5246c8e51a24f45589527623c5794a708d50ad8c11922ace50c925c5093b0972d46a8648d509525ca51451aa2bc48a9a0e10c126c26d4d09721c3f89d334728d50d11ca354a70d52a4bb10619219a384ab0d11b43448114217a3946c8931424b86493a28a2ac5489513a17a668e11925c89f8b51862ec628cd2942bc294d92245396e19a1aa3349f0bb2244587294e1b229c8d15e20c8f06493a2346a87099a19a498224af0c92c45b8c31c2508709761925c86a9521c2628a68e10da20c4f87d15e234950c90b1234708c31524786489517222c9e8e11aa1c26294e638ae8a517a2144d87d1424ec6a8c71c20813346946694a564498bb3443444d8e11aa3782944089313b384cd2643547095e17a384a90c5292344b70c51aa538c32fce9)))))))))))),
(br 118
(br 106
(k 7 19 0x5c8df1ca1be5f8a09451b252c851221b620cc10d127436472aaa39c2743944c98237cab06895657cc7152292304718ab1b61964896a122364718b329224c304688cb20c51c628e727c728bf16a578e90a90b33a42cc9d9b23047199a1cca115e2d44288b19e274a89490cd2a43e9410ee24c5c89b15631cc3)
(br 108
(k 8 24 0x2f45493f102274830bd13a37826d6d2cc344c70f22c4cd0e1234a8866a9e25c4f44f87f126524384c71665c89e84b8c732c598d117a2dca6959282a281bcb34ec2e45b9421d212257cad10e2249d893142524aa9a61a232c5988f14b286345a12ca1471a2419710b3342aa8e550469841a761965541dcb91a231c69b163163949708312218e688e5142214698b91b42e49303b88712e65a7a19631c699320ea2e5490728a3122658c7234ab14927a286748a296e19a3b89518e2a4559761963a4508bb1525a8e7)
(br 114
(k 7 13 0x548659423042bcd10a7996344870c11e42a2bc8d12e41365a95729a23c32c5c8cf28c32cc1554384618609762cc5f86f8c155d3d0d118638430c830f225c30cb9276284ad0d11722a44496232c4d8679426094d1121265c87b13a1824889527e2ccab)
(k 9 28 0xaf32c5d8b729a13b194df11e20431c718df2760cf2844b8e71461ce25caba96176408bf0bb18a0866188d1e4638478b318e2fc990e725419c314971ce15c4c9222864f4a4a8e6984caaa568698c51527489d0e71631960c71ec3c8a3136569a615a2ac719be1a639ca09520658f228c244ad34d450ad1965045189b1562a4970a31522bc9f02b47f1be33c4789f12a6993f0569a64b8772847497a1c605697e504ad8bb5142a258ccb38cd311e1ce2b429a7399650ca28bf1a637cc72c42fc548990cb25c37c9d09e9be9f89313650432c718cf13225c5f98e284559720af2fc32ca329619c32cb111630c1b4549ce2144887f1ae2b4d1039cd332c558bb12e162264c70ab27a36cdf09e9be5c85bccb17630c678d70d331c2e4df152a685248f13a32c4b8db1762e4e928a5a81a468871ab2a08a327a3a45693b18a4f4972e22ac478911d250cab8a087129a5c4a30a327c27c8734c504c713d0db1be55887264156508718df5b42ad632b21bea78830e35149e88d13e3c8678e913d28669aaa16328c1d49daaa2763c8a197627c569ce07939ca694f2821a6aa96218e2ac678e91b637cb50e71d237c628d12a40d26d8a927a21c3c8a311a20c3445491e38c5a8e718a32c32cc71be5786588d0a339c504a12761b6558569365c98208313e2dc4f4c509b1063588f15a2c4748b93042e49d2762a4a38a116a224598953841a24f4698c3176b784e8d11c2a183389d24430ca10df28652ca693f2c41d24e8b127a40857caf16e2c46193d08f176a386fa762762ec5493f16223c579021be2dd410e9285610790733447085089ea927483d9a630c23cac9411c2344b10d10a93a470902a98618e131c292194bf0a25a4c888f2c22442dce128215e6d85f976314504b11a2285450339be0d22924fca113a748a496e35c5d8c72cc7185b8e318a1d24d8579a22644ec698af2842dd41304cd))))
(br 116
(br 108
(k 8 22 0xb51aa39c7286a91a0c316e6b8739361f4548bb13d32c6a82ecb51ae30c738fe1ca39c5391ab78618d716a1fc728c50d72dc73abe1723946a8618c11622e44a9432922644987f35c35c394a752c73a9e166394738d71121ae5b8a687d30c52c6d8d70c634c7388916e1aa61a7a1ce2d426cc1286468738d33142dccb27c1a626d4f1662dc739566b9ce5b8d314b32c44839cb72725256d14f21c35c5b8e71a632d4d0d716e32c4393e1a632c9d0c31ce3148d13b16a2c53d126196314a70d71ce2d4a30b531e5987395636c8f022c598b527c3488d29e2c4a99ae3942ccd50d531435cc115639d3f0479a63947395a27a2ec618e514e2dc35c688c316e4b86b90623ca685b9562b4bd143166166a4859a7a2de65832cb70f6234be9562eccd)
(br 102
(k 8 25 0xab24c4496f2a627c5d8e31a23549d8439521a25e85e8d10de4b88f15a0de7285e8699762cc5688918aa68a79920348bf2cc698cb314719471922ec5e8a912ea489d8a92ee2924b95715a34c2444998a19c2ecd51ca4c8354b31c65a82f47589514651d3f272394558e309917e5d89f16634461c658d11c62ec4b96aa28718e51661ca4c84c97a2ea34cb51820a12cc468a989d2fc608ab28e2d4d10d32b42ccb89390e22ac718d308d32cc54f41763f8b28772d62244e84fc9954c9b0de2925493913e2cccf0cb1762543f8d12a6176a48558cb3142f49f912292678274cb2ccb7)
(k 9 22 0x33cbb2fccf2a49e8890cf1ce51ca701ad6f23ca99a208f2d49f0e728e5f4678ea51435473a8619e3f85d8b72ac2a45392a19e2e42ed4727a4ec6895a19e19e6a8b717251cb10b9314d313a4fc27c5a85aade57c162a491e2fc6785094935c5145b8db1a64e4618b31a23243d8b509d3554f0bb0b33545ba8e0679525f87716634c2ccd11ae3245a8d528e0bf2a4678b92925b86a9769f85d8d72b455c498b728e2d46b8bb17e5383b98a17e51c4f8a72ba2b4688c918a5e9d604d8c31dc4b8bd192678b50bd1a233cad8a115319e2745e8db4f454c750b54fc5893935c35c5e8e31a236c698bb12611ca917a6193f13a3444989713e35c2d53d1a6244a48bb39c53c698db08b35c2c46b93e2d48705499e57c6b8d30e73445897e2ac2ace10bf04997e698db15651c4a8e731415b27ca888b39c292b39a22f42f4c90d12d4718b78851470ac9c86d33c2d4718cf1f4558bf0d11ae7587718a5398207111a648d10bd15a618648a75342cd470b319630c5096a1669f8758c31722d433c618b315a2e54526414e608bf17a4fc5a8c957410a648bd19628430cbf0bf2745cab61c62cc6785a8c332c30cbf52c4e456836992234a694727619630cb50b52749f8b955433c1a2ab9862f46593f14216630cb510e4ec5fa9e1d616630cc927628432c4f96a0cb2d4678811424ec8d15a1765ca861a238c67a7a1a233c5a96217a23420cbf16a2e4a90e319215230ccb2ace5)))
(br 114
(br 108
(k 6 11 0x1aa3242c4d71a239c2b4559961a238cb32e4598d71ce29c3049f0d71fc4f53f0c11962e829ccb13f1a22e4a3274c306d9822b4bd)
(br 104
(k 7 26 0x598c919f32475a862e6a588f10e5546a8cb19a5782ccc953c384810af2542cd3f28e13620c659861660f66594123431c668eb1ae18e65a7619e35c6a94d0f6244c10cd0af33c658c911a1d432d4127e508518c30c320c349511261c25995a02d32c6089b2825a8618c91d635c438e72e43246183a99a1064e8b30cb1aa4ec8d10e5345a93d15a5386a8ad1463845989b0ea504b1)
(br 103
(k 7 22 0x50c4f27e2a56518621c458ee27e1182aca9286a0864a761564d9961964784d94220c6a93d11239c28cb10b136c2a45044792a1423f893106274a28890c11923ac7d03f9822a54f089192228378c12341f458aa208e5a8c32fc50c37c658392a4ab9531b62c4b314318637cad)
(br 92
(k 7 18 0xaf8c10bb35430c9f09f1aab785a97e1c24e85d8bf37c37c2ecd516536c4ecd70e35143055560c3846f8d51aeae8e118637c2d4d503435c61a7e0d7305550db27438c26ce118637c2d4d513a1cada0c338c6da822ca39cad0559ae3545f8449861ae2ace307d1b63843694239c2fc9d9be1aa37cc955c3546b8db2c423c618df2cc284648df1ae5e8265391435acae84c98230c3054115a638eb)
(br 86
(k 6 16 0x3c9962ac6d9962cc608a720c35ce316212236c30cc71562c4e707125c0cb1c4d712e39c55a761ae39c5594223c30c30cdb0c339c5891a182334e10a79c63f829ccb1766a8eb)
(br 158
(k 5 9 0x648e1186518518d72a46f85f8d718637c35cdb3041866b8df1b6544b519a1c236c718bf1762bcd5)
(br 80
(k 7 19 0x304658bb1623ac304a091a38436c9b08f2d4324708bb0931962d4608bb162385530c91622ed472d47189f2864e46685f8cb324608df0e335c354af0e32c41ccbb1c29d8648e139c75ac20179965e8c91aa192276608a7162718609b617a5a8658a716a354891ceaa8648cb1ae26c718e72a236c5d8950a70fa4688b1be384ab)
(br 74
(k 6 21 0x7195250c3f9551b64ec4b85f9825588727635c6f8670be31c3f9551b6448810a922c38c9913e18218e5f94112e27c4d88127e738658c317e38c22ce71326486a8db2c4758598cb334334e1)
(k 9 32 0x99286104a887509a504cb1c61826b86486d986538eb0a70cb39c348eb20c29d450a71c63ad3f0c11c61825393f2863ad390c10c929c718cb17e20d3b04e9965345f8a68bf13a36c608e10aa3544d2824ecaa8eb1ae548268c106a3845489926c37cb301866b9823246687212439c6d8cb0bf38c598618c11922fc718ab2765388e18238c638ab0e6264418aa19636c5a8c917e14e4b93b0c119238c8313f1c62d45f8af2ac498c61ae186658a719a4086691607732c5f86314e20c4586090217a35c719222646f0c10f2204558311b64ec9b1c20c119a6d89b23c1be648a30cb1be4888f1024e47091a0c317a54c9d8ab32c4d8391ae548718b314e438d516417e658c71b62a6658e32a457839ccb2744b95710a3244f83989d28c0ea5398219235d3930c14e608720a73046d1760de1ae5484889332c3048f0c125c4e8bb184192538bd2ba3344d90e1b69d8598d712e1bc718e71924c8324cb1824686187399636cb505a8c932c6d8619ae4ec66aaa1962f4608c71b61965f8d70bf26caa8618de29c36c8f10e234a28cd20436c649be3846a8e21ce30c5f86598237c6b8609c61c6a18618cb1ae3c8db0c91b69d82fcc91b626c7186095622c39c8f0609ce438c21be1c8738ab4fc32c5188f0e22649d0c90c338c2accb1b61ce5e8d72a439c5f98e1521c6618db0db2f4810df27c2f4609c217e324d51d63e86f8991b62142e8a307189930c6493b1b638832cc316629c408bd1ae38c6d93b10e3186d8c91fc18e618db2761cc478aa1b61ce4c9360c92ac438e70e3192488db2764e42389b0aa214478390fe28c4089a0e73246d8730921444391a1ae7086f93e0c315e6584794d39c6d8e11ae051156658d72fca91d61962fc2d4c913e1e4758993546691216635c4d8e30de21c49947276554b1)))))))))
(br 112
(k 9 27 0xb94e4558c103b94712a608609ae32ccf05ca722845590e0d7304304b91fc3048f0d31ae9e8b308f10e588126524cf1966093927c33c6995a1ae16656a761d65393932c4b8871ae324ab89910a1965486595634c57c5697615aa189528e2c41945686c996584a189d1922c4b937c304a48a72822244a94d27a2ac4693b1421622ecdf39c1766f8d915734c738698a716610e6f8e713b4fc4e8cb1262ac548d70eb284a499e2c432c4e46c95a524498ab304af0608d30b937c5499e0c12ec6f9ae1c67386f96632cb70d71b23042e4e30e2284598db0af34cb50b316713e5544b87d15a6584496e38c34c9b0659be324a10449be274649721be7386c95e1be32c5794e1b26d97a0b30d70b925c5399624cd90ad19e25c550bb5743c819e3b96e7583f8b70be33c3645b93e6087393b1425885146b9822842dc719d61b26584f4c11769f8759623242dcb92aa2cc3aca70a718238c5d93a9c8608d92921b23ad390eb2dc3649d0d929c32c5b8bb554594b10eb16e5244e95b27a24c870bb2f4af0a336cc50c519616633c5c8cb16e4f46085c8b31824f45b9524a81963146089119ca58b7286a38ba2143046b0cb1663045b9711e42446793f0eb314429435542e458ccf0d332c6086996e16eb88598b75542ac6b0b71964394b12227a5390616e3146088527c2de458b31a64ec7595a2d4304678b70f62e45a8c52c4d50bd15626c4c9a21be28cae9452aa3ac37c5e95638c534d30c91820c92acad33c688568db1a238caf03b95e6580ee5795a32cbb0992726286d8c51be38caa855893152678609061b6314718d528ca68eb0e32d4274bd0cb15a5d92e2aa5042ec4288911e4d8a498a15a36caf17a32c5496e03b95a678cb276156648d91532f45783b96217a5a86598a18a5d8e329ccd)
(br 108
(k 8 30 0x1452dca09d636c1ae5b94738c6f86f91a1d637c7d0e31864a8758e313a4985b8eb1c69d85b85b9c618a6f85398e305390cb1c635ca90e32c438cab0619d63244ec4d9431966f8ab0c538cb30559c632416e7189555416e718ab18e9e89714e30c6d8eb2f40ab2b27196e3acd10bd0a13ac3acc51521d66193d156304911121f4ac93d2922546d89328e5149d88d12e29c508c5192304e309e9c6588d10d707d282284df2cc65a7e1560a7324719be3442dceb0c518e468cb0559c69e95a14e17a7196a1d62dc658b527a36c5588718237cb90c716e534d30b313d27c3acb71b632c324698a127a6286d8c522436c990599d637c4889725416675a9a1c630c6d88924c186758e31b62dc63a761d65882dc4a9d6568599726a8e7)
(br 106
(k 8 24 0x34c578830b75542c95e1863b94314216e4d8a7304599c60833044e8b51b63e8719125344f93d0e3314678699722c438c2e4718ee1b63253b0bf26c1dd410b92041a5470b32c42cc558459721b611a5989d594325490a721c408e30c91a64d87193e4285d9492542fc648a71c634c9318a1b62c4524c918a508498b32925485f8e316633caf37c36cd115a16e3246f8d307713d19627aa18b911a33c9513a36c34cb191616e2449f0df2c4bb0b919637c234d32a42ec6f8d31560c1254564cf29a53c4e9416544786491a2042549f16e12a9e95e15b2a222cd32b4e70b318a12a419670c5182274b10d104498aa387396225858a9618e12a598c5324324b508d1921a2638b51a6488578931ce2cd410792dc5349d8a10b52cc6189727c12a27caf0aca8e314e7166524bb01023c8c6628d311630c52cd110615e4994928e254588264af2ec4f95a1422dc588bb334eb)
(br 104
(k 9 30 0x931962acc10c122c325410c155c24cbd85757d524398b7ad231c6488910e53caaaa218e51c4395529ea586095d14e22c27a60860a96a388729e55d3913918e32c4d887146428518c719650ca78b14fc28635cc12aa21c9f8a72bc4f49f860a722e44c8871122c45793a05597e22c2fca312a214c1244e704f4af284558c91062745194f28e4e4589c623427224ca482e4950d628cac91e32c15c1d549122538659067388715e2b4638c51622fcd31b62ba59c618830d329633cbe9531425646b1ce20c7195e1ce28cbf0bf2cc628a711a30d3917213933c2fce74ec29c518e72142f45c85194b1b638c7395e31c6288d51c4e4678c553439c67a9e1ce33c9f91e28e2927389b18a17e5398218e29234cbb97a38caa94d10e18e4789b29e2346295a7586993927653c4394128e22ca18990cb304578c513633c2fceb16e35ca90739823ac3043ace715e2ac548d31c69c8738c71a65b828c671926585b8e32c46b8db2d40bf10e75a8638ccd)
(br 102
(k 7 24 0x6b86b8c251c5f89f96eab94d2725993b0cf1bc5246798a1aea1856926284418569862f435c1a4b70f625ca70b30db2dcb53ac19e2545b94911e2acbf15a324618c51021646393232c9e8a91a615a2245081e4c936c2924ec891ae53c53966192a58ab12a192488cb0d719ea186d8c50db0ee3145e93b1ae598cb204284628598d30b629cad0c532c64887286588588c9196548679326f8e3)
(br 90
(k 7 22 0x9332ca39432724ecdf12e5145d8638b11462fc6f98229c598d313e4f4678d71921be34c9c8a913e4f4658cf1ae5c84c8ab1c63046f8cf0c71c62e48f0890991a65d99608f31c508df19e34c182a59c6488638c113638cb10a91c62e4c91ae738738539822e45f8c31be186718c71521c64986397a1ae6486b966758db)
(br 117
(k 9 32 0x37d452c4a5858a821622fc5b963166a38910b70bf37c2e4d716656d430b719e39d490df1ae548524df32437c810d71ce1f44388311222c488df284176738a495e30c39c67a9656c6b8b31c6254ab849525b12aa53c37c4a94614139c5d0c91ae554a6b3a292ba8598e20d7525610ee284a39450f623438c6b8a12dc5398a1922e49306b8b119238d4714e39ca48df03c9ae1ae5895913620cc50c519e509821722ec38cb119e0a72bca48e7304325651661ae37c38cb714229c608304b108335ca399e5946198a9c82dc579b630c69823cb933c588e31be1c6638608b796230c738df1a638cc50b918237c73abe1ae598608e72fd3b0af15219e34c20cd71be1be738c90e35241f5413046185b8588a71c66b8df1925c86f8a99591726b8e3192628bb1669f823450cdf0a898e51c4a89939c9c99234c5f8b718635c7186d8df30436c931220c939c6f8e32720fa6b89b2c431c5f8d71c61dc4c9020c739c698e3186594c50db2ecad0a116619e34cbf18a38c272738db1264d8598e31b6ab8850a32e419e3253951415e6d94e16520c738bf1c617253839c8317e50c538e319e4386290219e4885dcc524c4e453a921769d8b2966284df0b918e1ce5f8c909b1ce2fc518af2e26d87398a1be43857a9215e31ce30af55434c930c95142e49f1765685f9522821c6578a7304bd)
(br 115
(k 9 21 0x32c5485d9be34ca3869a862dc0b72f4c71a637c5886f9521e4519120b734c6fa761530b723cd314b37c628b1284102698911464e42f4df2642047f1561b46397a2f6a18cb0a138c30cdb1461a66f93f16224cad10a4a8e30e350c4f8539ae1a6658c70e31a632d3f0d329d3d2a228c6b8c318ea69532f4478a394e38ca884f98e2fc6ba761861a65e95a11638c6596258c5d89f11e2749e8b4a9a57ccb2762fc6b95204eaaa604d29961ec3c8a12761265d98a37c34c146699c635c284aa8c331c6e4b48e31ae54a7218e2f4538549a637cab3042ec8d0df17617a12a1d8a71c62ecd313e1a637cc10d31b69c8608a69a636c719522c4b914f058986718d70a92fc4c89d27a2b4468a328633c9f95e036a8230cad18d304305690f21361c4a79410fa4282fcc71862349e88b11233c5389f09b2f53929611a29caf28626431c719521824884a93d1c62f4304254ad31c38c8b12211a5489e90a2bca189934cc9)
(k 9 31 0xc10a28a1abe29c57d4f2d21b4c11665f9471ae0c1214ad0c52c435ca90618a7304c90c70ad13b3043c939112508951665e8284c71924882345b4c912e2449c8c30c535ca286b94e28a4c8b331c549162ac155304c51164f4548b12822f4558c928c09d93d50c588a10c65f89e88d17e5f4a0a8a09328c658de224554c70649961fcaa97d2ba2349f1666288f122214558a716e69851ca294f304468a12762b4558d713a25c9f8d3162579c617e32c6b8a906b8b314e1d49ca7633c1c4509c61a6658a30a125c32cbf0670b09964187f19e27232cbf08338c539720a32e45d95213b38c314679a648833cbb1c65697a0ee504db14323432c678bb28234c6d8d729a2a53d0c517e172508db2c432caf9530c55043153b13236c3286297e35c4f4a70c50af18a3e8539b6214314d70bc9b65f85f8a726c32c5f91218a4883e9624e832d450af36ca10a90b993e5444c98a17e6d84f9421966788b0b129c33cbd1264786d98e1362bc0865795305a6d8850bd31c26ca30c522c69839a7614518a3994214e2826d85098e34c5e8ca1b65895a18a28c32cbd19e29c18a6596255c428628bd34c29ca10bd564418cf8c52c25d8ad2e4c903c922224d72ee1129d86b95a116509391461cca694711e5144a85099629cb48af17625c5c8d32f4678db27a31ca089b2acdf)))))))))))),
(br 117
(br 109
(k 7 18 0xd72bc8d0bb39c3e88928211631ca52e4499491da2543b4678df0b92144a8a5126688688df0d72dc76a7e0ca97e5b8e719e254d91661be588509560a31ce9c949126418a526e234b29510ea5744a8bb3a455857a7e2c4548b31da31cbd)
(br 95
(k 8 25 0xe91dc458df1d259c3789f196384558c72f43a4a52ae2ae1525e89b1c22accf0bd09d3453d1da27a33ca68ab33419aa18a92dc334c30a90cb2f4418b715613e668c31da17a688bb1c61a26f86195e34d3f0cd0e30851a6748cd284a08608e918634d5715e0f21a2518e91be5e8bb18e9b832a67937254a28578aa9962f469a8e20c4085ea7a284a98971863b4b10cb0cb1861944fccf1425b93914625ca28ed17a6c85884e8a3996304418d105f2a4cf1c215326e678e12dc2dc9f18e5a833d3913f0e66f8b718632ce7)
(br 102
(k 8 27 0x16d18620cad94b1c23b4d514d58cb096b054cb3354530e21ec4789928635ca4879136504498558d1172254528bd0f230c6aa7227a354b294d1da24ca994718a09a314b31ae608608d50c133c2c4a093219e3049b1261da33c738bd166355390b11aa3f86a939234708c328c534768768a53649e94703489b834a924e452ae6304c527a19412662a8e598990b31da4a87693e2246783b8ed3845a94307729e3b45989f27a39d411725b89e82f49357c708a298639c2cc4fc651ce5b9431472d4cb)
(br 116
(k 8 21 0x15e504af29615e3f87d061adea18933544789f0c757c5293d14b2dc678d70d72e42343e854a9a1fca293d1862bc5ac618ab0ea5245298a1525b8599ae1522e46b8c531c65a9e18a1a6578d70c531c314a51430c12a4cf0d72dc274cb51c2a4528d91a6254608d12a62cc2ccd518a1971125049e9b25b8bb4dc0a154cd51723046887d0f62a66b8cb14931c2dc9514950cb5051d3933ca48951825743f8d918a35451cbb0cf1aa578a51512861fc6089514a3146ca6e2ba6585d9522d4bd)
(br 93
(k 6 11 0x1ce6c828ce111e31cc51521cce70492cc4b8ab29620ca19aa1be5c8708cb0d527c51ce715e2acbd0d53549e97a2bc234c31365047686f2a6224d1)
(br 81
(k 8 24 0x21c698d517233ccb18a23c459451be1625a87192a19e38c6f87724c2e44a93d38459cb70cf16232c718e11a22dc22cb523433c8905b9c63447090217a37c991aa2745905898a3542c425cbd116224698ed16e6785e8cf1c6384768d516e498588d11c63845b8ed1e419e4a8e116e354570cf1da4c833cb50cf2f4768d520418a2dccf1c23b4658d52344e8344c516a2dc6aa6e16218a5e8d51da02d3142bd452be1c62c44595f27a224691da678608d51f433ccb172a38ce1da354c309317a3b43846a98a16a2c4718ed33c3547696e18a618709723a8679ce04698a678bd1da1a26f8d50b9166739060d9314678ed1ce1be3b4810c51da37cd11aa488698b710e24c9b8588ed3144dc5b8e73043b46ca862e4d7)
(br 74
(k 8 25 0xb519e24c37ce31ce314524e10c51fc19e6593634c2c45a84b97a2cc708c51a6355390ee1c61aa6296e274658df2861dc4d87f0d2364bd16e38c0af24d473544785e94f27a38c7087711254ccf0cf1aa3e8658c516e33c8d1323382f46787b126338e72941266a95618233c6c8c516e1663148d0732d4365430b131c559ae0b132c6f8589ae34c2c4d518e1e4498e10579aa6286093a0e624cbd0c52dc35cab1d4768658629aa1aa3147696e33c3b4ab1ce4885e8b31be244304b711a1c25a85a8bd1b22243c85a8bd16c3d875274354ab1a63b42cce318e4f83546f8c151c4388f08b15e305390bd18e3a8a91222d4d1)
(k 9 23 0x2da244378e716a294a0819a6e51cb718e3b413e5b97216e3b439d371964c85b89b1da4982e4b7136628458410831b41cc6988327c599821823145c86996e2cc638314688b351c51ccb0c51a2365390629ce3b4910d516e4f8768d916a6b85e8b918a418cf0d517a33c6595e18a3b4418cf2aa35ca394319663a9616a28e6a8a90c114732c418c719e39cbd06891a5c8911413842e4d70d71665b8d91da9e86a8b713219e9b8a9106618d60df2e437c6798219e708a38cf15937c608c713d0fe6897a1be2f46b85493e304488608ea17a468e126410a5c86b98252832cbd1362a4708c11f4768678c317a3844e88d1221f4a58ed3146c85289f8c526e27e5c8c135c468891523b46f96e3c8304c50964f42b82d4cb1326794937ccb2cc6b8d514225ca28cf1822e45e86b8659529e9590d71be3f8658bd26c419ce1572d4e30af9aa112578c509b39c32c5aa7e1964fc8d0c523c354bd1c62e4930b91ce54c498b31063843846b8cf2a433ce30d728e698b527c39c629863b4b10c11aa2dc7686a95623c2bc6a8b71c6364548ed2344e851cb318a39c6786a9a23b4354ab1c6418b50bd1a26f839cb11aa2f44e8b532c196a98628cf1ce49839a8634c39c8307397a3b87395218a3686a9a21525b86a9863b43447691217a314769561da718ea1be19e708cb1a630c7686f9a21da7193e1aa1aa5b93d15633c3146789d2d4354d10cf27c768678d537c910b31a62dc768c50c120c3149328613f0b61bcb726e6c8ab35c87))))))))
(br 115
(br 111
(k 6 11 0x4dc2ece117a1aa508af0cf27a3545f97217a3a4728db2b4bb1721766a88f276284498e917a5486a96217a2a4cd)
(br 93
(k 7 25 0x30435c718971364c93d11a13e529630cd1c64dd532823b4b294a1ecb588d2ae28c9c8e31ae2dc7689b2829d8e906b98230cbd0c10a092a2bca79a62f65486093e4f4d50d53143546294715228cb90952fc182548871aa3342a4c529e1e43d8b711a658db166196728e1)
(br 114
(k 8 19 0xaf17a2c4344658b14dc30c2a4cb16e39832c991863249d8d495a2f4589822724b8aa9390c11f4238bd11a4fc4f93d276284890c10c14dce11922f5390d14eca0832ca91a29f8af13f196304ad1621a24ec890c922c2fc609221963049d92e408688db2764f432d511c21fc344709021964d88d2944e46d89b99617a518629821b64b8608f2478568b70cb30c4fc5b8e618636c6d11e1864b8569064f45286597e4e81e42dc4d9226593b1c219a588a10c1224ab17d0c95349f9611b630cab89d27a19232d3928227c5e8b71622acb3)
(k 9 32 0x324548b91c6344558d50b919238c628b12b418a9f8951361362c4b093f1526893912238c2554b0ad28ccb061a7e3445596e6685882fd490aea92334544a94f429245a764fc3066b8c513a9b8bd3443b87d1c60c095d17a28d3d292688c93a426e1ae9e93b27e688e952c344528b708b3249f8bd13e3546ba721a238c5187725c2a42b2578579d208c3a47f17d4fcb694913215e238a104923c9d83aa9a12a4e9c62725e83f9ae6185f8ed27a1e47489f10e2f4628cd0cf9a2a48b115a30cab04f8b11fc524bb9522944b89b858a921fc8f1ae1c62a47d08f3443446b15615218c25c93314a5996608609c64f4648a31d254c6689f19e9d951126524a08cb116234a78c316e0ed1d22455b28a5bca88991821824095a0ed5543589f2922ac4588d1d2354a78c91862dc770c951c2b4950c112a27c7494716e324568c34dc136368da88112ead85ec81684bc8a9aca38c192678ee1c6319472e41821d4679da23c519592a23a4a08d5116524658b915a2dc6b93728e2554b0a489f3046a89109f3245c95114252c4595215d4dca985653712657cc127221c23c8d1022ac668608cd32c548b91926882e471ab64dc389611672042b5530ad0ac1d84b0811ac3349531652c548d12bcd305c8cf13e1a26483a95e16e368ab1da354d312a3145e89d27e1ec3e96613925c2d86110e0c934c35434cb9224a28ab1c625c7f0d5152ab8698da0b734c6a8b118a26c5690a2723545e89315a20ca30d51962b45fa961e42e46a8ad1962fc628b11064888b14a2749f8af0f64dcdb))))
(br 113
(br 103
(k 6 16 0x16e6093a2b45b11a2a437883324578e10d51da6986982286510a34c9c9822c4a18991c24b82c4d11823b4a28970c7324b51391be5584a8b52fc618d7)
(br 118
(k 7 17 0x5a8ab1a616a34c63a921a64c9be34cdf1a6488fa34c5593617e528c30d32542ed3d0d35553b0df21c176648649a62d44591e17e518609661a61926086892a1e4a98b11462d4a10df1a64982fcb91a236ca993d1862ecaf0c11a62d485)
(k 9 24 0x57424cd307d0b736434cd502eabac6834cd51b4852da1a62dc2c4d9182a6828e698c13543686a96e5f436469a6e4a84a8d94f43542c4d3087176344b92826f80faaf8419520fa6498635c2a46b93b12e2ac9b394186428b309b394c70df0b13646a8e50b71be51472875276608648d723c34c728d74fc7086f8619ca384970d71be0ab32c619ca2e56d07d1b61b4c70870609861a2304b716637c37cc74dc32c618b718ea1821d591aea385b8c34fc35cb90da1ca304e9192ae86c85b9a63945c8c74f4a50d319229435cb71763642e45289b1261726a94126e364749be1922dce50749722a4c723434c30ce50c30c71fc35ce528e34d570d3172a78638e51bc394638d31829f8638e51a64f8639be1863046492a1824786f9a210a2dcab0d11ca32431cb91b61a69c8ab1c2a486b8639ca3545186a98237d3b0d11c2354728ab1be508648991be51c9d8ab13e34c609b24e8394c71b2354688b71765045486f97228c2a42acd9324608e12b4699a237ca88bb29226e6c86f8d9504b8a82af943063294b71d22b43a98222c3255d1b62926a8b912e182365451422cc9d86d8bb1927282e4e91c236cc705b8d3354608b128e1a6394c90e931c34ce11b2a696a1d21b26d8871ca4dc344568e910e1765985da7a6a86999627a1825694913a2842846b9a21b23948910636ca502d481344728d72c423c638e530caf0648752b463874a864e4708554ad2dc6989d12e2bc50ca50649ca4a8b78e115e34c63abe15a394749be1b22c53d28e18e304b99691623946c8db08d3249c8394c957c50c6c96e1b2558af1a69f85c8c118e37c6d8d92d43946f8c91720a51323f9821825a82c49334c1fc6990e1965b85a95e9b825ce530cbf)))
(br 111
(br 106
(k 7 27 0x1a2418852ac4e8db29e1562f5430bd5142e4772921b69f8559262921c25590e1922de5d95e1a236c951471c24fc8d0af17a1a255855976324588e11b6aa8559421b6768a38db26c2e45595b15e385370344af2eca90db4f44f8cf0c91623845095b1522bc67a820ab2e4768d11522bc648db4ec334574a114a384698a90d6524578bb13a36cb3)
(br 103
(k 7 27 0x6d95a578d91d2648b913d3844588f0cd1d25286896e0db2bc668e94dc548b897a1c29f9610af17a9c8698c9152a689c96a1b20b726c811b622cb08e15242e45e8e10bd535510e91c2585470d91c25587b0c915e1c2548b70a3334699511d21926888f29a1a255a821593846c8cd1b63a4b30ad96a24ca3897152364708b317a17a528ab0d126ccb)
(br 89
(k 5 13 0x16135c3b4bd27a6c89316a2ec1ae2acbd1b24f4cb0bb13d2ac699c22a42f4b10b11766d8e9)
(br 99
(k 7 17 0x4189b17614a558709b629e6597232c708c91a2196384a10bb1c2a08768d12b4324db0bb1563842b4db1423442ac6d9963385e8d152474aea1923a4708b90c93449d0ab1d236c6889f24c1c23d8931a2564384ab15a19238476a8620c344709721c26d8e95441926886893e384384ab0d152465870936196498709b63a48b0bf1da3845545a9a220c324708d12e53f)
(k 9 26 0xd10db2d43246d9961b65f8578d11d23b45e8d71c24b8d30db1a65b8708d71da2fc6c9471a22b469a7e1d22f49905a9925349f0db1a63a4a50569b22949d8ed1d23844a89f0db4f46b8b71a60db3246c9961962dcbd05899638476835cc91c29d85889d8b1324db1d24785e86b91e3a46589d9762dd5b5bc13927a35c449494ec729923b46889d97a2fc385471222765a85f8bd27a5289f06d9b234cb703a95e384a68294b112a524499964e46b8d91a6394668d10e12f45a85ea8e19a768648ed17a5d91e1c20cb2f4384c916227e5b94217634cdb0b111a2dc5e9a20d71eced0b507b2f4950c91ca1925e8bb1b2296658db0b73846987090615e769121ae2e6658d32942c4688cb1524b9023a5610e91c2276af9490db53c568e52bc1ec748db224a589f2722a45e992192698d10d12d229a5e8748be1ec2b4652fc3846899a1a23b4b10709961b26d89f1da3a46993d1a2bb8344a08cd1a6384892dc2b425c4e4a115a5e8b117e15e3b4db13e17e34cb71d25282b4d91c234c2bccb0a90af33656415541112294db15a2c4768d70db2fc2fcb732451c324cb16e5e8d14fd450a916e14327618caaa9259ca093f29a384729b634ca38b10bb9ae4fc4b94d28e2c46d9b21526686c97a3a409b554db1d22f4bf027aaf9622ec9f12e2f42c4524bd1ca24d3b32d370e919a36c2ec5b8b527e1ae5e95913a0cd2c5410cd264d10e13642c436cd90d93b42f87b1763a42f4d126e334528e52fc049936688b517a4dc70ac60cd16a688bd1c2244631b65cc2d4e51a61a24f8529b214a5f996558708c91a227e2c4ae89f19a3242fcd91da2955116a3a4384588832862dc5e82fcbd3247493d16a27c2c45e9a21a2548cd4e40e22c4bf13e2b2708e919a3445a95616a2949e8e91c22ac689761a2534528bb34cb9)))))
(br 109
(k 7 14 0x14527a0832f4e9364364a289d29625c518fe4fc5797e3245589b1ae4dc528c327e384c70c50951d2638a19da2dc6a8d134c3a4638ad17a2bc9f8d71da5d8768bd1ae1ecab93f2722bc5d8a526e5982cce104b902294328c730c508d70d717a30c588c7166578568af0ad32c588c527a27c5b8d54ec15a658b71762cc588c52ace5)
(br 107
(k 9 29 0x768324e113a568768e13143b45c96d2843b4530569624489b0b91921762e4ed0e525462ac23443945c8c51921c2768a11a2aa8aa8ed5043946c8a50b94e4a385c926172ac8708d15044f8698d12722e4ed0c532c3b4c950c32419a5c9da3444f8952761c25d86995a32c384e552415a768d91ca9e8668c52762e4728d11b232d4f060856996728bb1463146c9470b918a32ce109c9462bc931929b81ca584438c127a50996254568d11925646294717220c7697a0c70a55144e4274ad0d14f57d0a30cc488a2aa259cac87539431c518750ad5345d8a127676872996638bd296584a19532ee2e45894927228c394d911e32c568a1276534648c51264fd3730c3346089f1a23246c9471da59812672a763b415a729c220cab0ed33c334698d913a384b704b89b8b92944f47b11e172a38950a526c1365ba9a19630c4988b53c2f45a9126c84583b10251c26e458cf22c568ae204b789b89e0bcbc87510e274a3a7a14236422ca897a2b2344711cc08e459362cc21462cbd1064b89e8c31162b4a395d14f3445ea7628c0daae8fe2e4c10d915a2e4186429a26982e4d35242e46085aaba30ca38ed19227a4985c93d5244a8ad31c1822dc27a60a9e6c86088f284af86493d31c31c649261a6365494e40732f44e97754ca488f29a31c598ed11a24c568cf0d3264af0c72ace9)
(br 103
(k 8 26 0x156608698c11165444a8649422ac1325097e2e4d90b32149c84d8ab12ac0965324499492862cc458bd172a086098e28c619da3346a9371962bc058aae2485b1662bcd313a22c34d4527e25c2b4ac8428d30e65144b82b4731064c83b8d215a64aca13b2b45b8c556c2822aca2aca4fcb4a8e1633063b8b4a8634d5709718c2dc930ad2bc5094933432c2ac4c94d28a569b215a334578cb1aa1025b86c90a282589370c92cc5c9521963c9c20432e4568c91820b931d6f2c618eab87910a1824e95b1361822a2504a18bf514619372722344792e2a230c468d5106214a313722c304af0c117e548b713b1da0ad4eca511a276ad8548ad17eab8568c14dc294769422ae2846b08d1da3b8568c71824dd4916e10a354508c722c579a6139324618831162bc5988f1ec659d20c117e2a458aaa324628b915657c668d515e2cc659372d43a4d1)
(br 101
(k 9 26 0x224328bf324324578cd1321823248919a192498e62742f48718e17a4c83da6ea4a760bd50c4694a276294488872542e6194c90c6628ad09d34415352d4919208d292508d11922b53b0a15644d84d9526a8a98c92721aab695b1025344789b18a558104ba8af5e4298ae8a20635c595171554324c51712f44b8650f2a19752da5e44889b11a12e12ea7aca31e9b829a8a28a6293234e15553d7715e2f4b30bd15a2bc18aa28bca6e2cc4891a204870c993a324408910f22b4ab30ce51a64f44f81769c83b99a628892ba5545f87911e1523142588914218a378c310e4ec9b83b99a2fcaf29a0c3334bd156708598a795e5bc2867293a16aaf88118e0e52d45293b2be47857a8e29a31c5994914a6283946495e2d47f0c72ac18a57a7a1ca1fc1527291e1bc3687d0c30de4682954d2821f4b527a9b86393e1ca5f84b89b96a2a45d89515627ca38c527a5e9d20e93645a82d4e934c3d8cd06c9562341eccd0cd2cc2ccc31422fce509b3542f4698bb156708708d551c1b25a8c31522cc334d517a3243b8bf13e54c628bb2ca51c4593714a4f469a7e5b8b1)
(br 91
(k 8 21 0x5e8bb0a11821824e4c517618a15a164a09aa7086095617a34543132182619ca274528728cd1aa599371370e5354598b90e62acd30c5364564a68a913269a6e2744d94118a3942e66985597a2d4a089914224c2e48136416a6991a14a618e1192068aa62fcd318a325490c52cc26e69a8e748728c51aa9f8a58c91530a5192345451aa3645999a13f1661cccd2eeba8324668bd364748a11aab48588a128a35420cab1863446d0cd5443646aa720935a4b28d927e23c508d51564881dcc919a2ac8b0d51924e8a68991aa23c5589d3942cc334c90419b2394ab0d91924586c8ee1569c89ca7a2c4c10bd1663a46c8609a230c6a8e128c142328730e12ac528d915a1ca3346c8ad23c9f89d2eced)
(br 118
(k 9 21 0x1ece919a3946c8458b61d23e8749321c23446a8d928c3246c8d50c93449b0e119a364930d1254574d53943c8b519a3644b86710a264518e90a31b2a18668e11d2345390264438a3544d92b4bf0d91c21622f5390cd5043785ca9219a26cd112a09b344749261c24185a95a1d2364708d12acc715b2d21443685694a18ab08a086c95a284a298215a15a60a9a06f3644998e18e19a609574e4286324ad116478295530c5514478748da14110e9e8c930416a478c12253b14b0e94ec35874936578364508c51414ecc10b51829c95669812a66992524a18e90b93647286c9c21aa0f6608e90c11726c9491c29d8668c910a264a59432721aa324c11d23954f0609b2394ab0ab15e384c70a313b304304ab34c156608c51c21826488d0c11b22bcd30c919a6aa7a598608990c91669e84ca7e4e44e48d16a204a08e1143294192344628e50d950cc10e92cc9f95b0d153c345410c95243353916a2353b0629821663055f0c15043d9471a24f84c88d0993645f8e10f6568748649ca3446c8b51c2559760d117a638288d3274a48669aa1d2a586aa761aa508508d30e52b47494a15a19a6a8e91ec2b4488e91aa32434ca10ad4e4890c91d2598669622e4c3)
(k 9 30 0x850992a45e98a294508d91621766493b12615d3049fa8218220c750de12652852aca324c319a4ec294af0c32ec30c8d29a22c6a8b10bb1aa5088f0412d4d115613a4dc498c518e3542acc11765f8498630f621cb08ab27a344304b59612862345293f13a61966728729a615c1b2628cd17e2549d89304f4d5049849a926a96b0de9d8c91025f89d0d52ac9b93910e20ca188f15a17e518993943146c95e049912264648bb2fc9f0cd05f4a34fc448ab3942ca7295a5346a86a91e0812b44e9452bc28a518ad1aa9e86c96261811e5e9373346ca8e2a4354b3072986354499372762943548713e2ccd338435439456986234a39490a29ca57456a821caa68729561ca6280d155c5e986728619b2384394d505e9b246a7a16118232418a9e941364c328a354458a11fc2b22b4b695d1326289eaca176a294d1ca698728c90ab1a6324d5142186a38b914b1925a84886a8c930c3d87d1562e48d0d91aa24c9f1c26381ca639922d4628c112e36416b2343798e324628b52922a4a289528e25cd504b34c4d8698e52ec2ec72a820bb354bd1c20d331c648bd1321e4a289724caf0c70b6992a7863afe4ec1ca3689d5143854713e1869e830cd93146a86085a9ca3646a93b28e5796618a18a498970da2249d88d1aa1a25289909d98e3045d8a315223431ce52843954515a2762b4ab93a1a618a30c498d5394708ad2142ec34cc11a45142ecd51ca284af026cd5394bd2fce9))))))))))),
(br 118
(br 112
(k 6 15 0x5d84e4cd16a2ec6791e3a4cd1a23246d8d719e2ec730d90cd36cbd0d92e44e44486b972284ab8669d22b4810e915a2546d8cf2922ec9d0649b25989f8d717e224b10bb27a0fa5b8b319e264c1)
(br 108
(k 7 19 0x514a493d2822cc5d4c72e44d86f06391a2dc5999a3442b8d52dc5e8a31364e4598c711a53ca290639c264688e716e27ca088d085172408b12fc3546893715a3340e65697e2dca105b95a2de458678a895750c19e2195114e5bd3b1611acad966166a5856a8e1aa2b4950d51be29c9b17a6489c8bf1365a85f8c914a39cbb)
(br 104
(k 6 14 0x578e730439d4d15a2449f8738d70cd36c2bcc327e24d370c33541aa618bb27430c738d72e43045c91e13a2ecbf0a317e638c9)
(br 100
(k 8 29 0x5ba8e9f89702dd3f036594a989f5c47b0618ea4d8930df16e438c113d07b1c66185ba8e5aca98e70952d462a9a50ca71a61767188f28a12c514870e31869e8e71261a66286faca1824585d8d30c35553f12e1be378305451be3889517e2dd3b0d318237c4a9432b4276699552d22ec4994333c2dc60aa20d34eca98c517e584ac9510e22b49905694d34c515590d3284489711265e85784e9862b45f94b0af26c6286f92e186588618da29a5d8cf52428438cad0a71862ec5ba762c2b28bd0e317a34c508932c61d4c68bb33c1a62291e1be3356906096333caa8df19a30cb2834cad5d54d0cf524524b116a16e4a86797e1be6a8284c11aa4285d8d51a657a821822766689d8e7514388508af1aaa08698c12144889d976524498e519e598d7)
(br 96
(k 7 20 0x27613d2cc5199a1465144d97a19a4688509b1aa3143a94219e2153929a614528748c514410a628d2be8678520a718a3a4a28cf14a9daaa0974f47491a27625c4fa6e0e92149d8bb14a5545988f28614a33d3d50427a9d95a15a294bd14119e23436c4fa8a2f4a134c38c38c554ad31c9d8850d329c4f8554a74f4458bb39c334284e316626c748c51be16e6a8c71ce578e50e30af36c3c86793614236c6f14a1c62bc9714639cb9)
(br 92
(k 7 23 0x38c81604c894d2ba514204b318e4dc37d7113a1862cc711d218ea48d712a1b65785a8e712e4ec314df1aa3a4679220b337c748751ca35ca10d50b337cb194917e514638e915ab08638cd1caa883a4cd1caa08598e51aa36ca485995e1466386197e35d39)
(br 114
(k 0 0 0x0)
(br 88
(k 6 12 0x37c544e92743c88d36c37ce31ae18e4f4449461d24d86d86da7238c8f037cdb1d234d3729650d410df1a6186718c51d218e5f9512041166f8d31ae5d8d5)
(br 106
(k 7 24 0x1423995e25c538c528a31c9b8b513b0334af27e9d8b51be5084ec8715e27c528c20e95843b102544a998619a37c63943166b5857a962e666850ab65795328652c4f8e728a4f4538cf18e2cc6f8971ec37c8b1261864d8b729250437ce3)
(k 9 27 0xcd18e2bc14236caf1662fd5b0b318e1d25f8cf26c5d8c309b19e1121ad5b17636c24ca51666993d0cd1ae0c726c26ccf14a6984daf613633c6b8cd30c598618bd224a89550da26e678a534ca294117e4f44dcb356c4e4db0db37c3f83344d9d257aa616a1b69c9450fa4f42f4ad18a7181462b45eab62ecd30ad36c34cbf02ecad34cb30bb2dc1a6668a126e2ccaf19ea18738bd142334539491ae4f416a719be1be6d8b31761d2166569a619a3a46993a2bc5b85e8d719a31d430d71862b4638af0e92dc34cb31769b86d8b331467a961be4e434c33c9b15ea582d5370a526c6d94b15e7485696613652c3a4db20436ca5a7a1d25b8e325c3a4598bb0fe37c34ccd14f15a6d85ea7a38c1a6618b316e33c638df1d23354b0cd1550ea6992217a39c638cd50c18e568bf1762dc5987498636c6f8e34dc39c638cf1be25ca98db1c63a48d05b99a39c5092a19e2f46187f1c63a45d8df21438c698e90d325ca50669d231c488b327a39c6d8bb2964dc508df16e578718b319e36c5d84911e2046f98a3d869849a9a33cad852cd330c5288f1470cd4dcb18618cd52c448a536c3b86f9c60912b45a8db1d233c6f8cd1aea18528b319e35c618db1761866f8e92142ec698e31d22944693a2dc579162a638c698568bb1452bce90d71c630c6997a18e30c748d31b65aa7e07630c3e95f05a99e37c4c8bf15c37d3f0cd1245294d06786d34cb087f0f65145d8bf18a3342b4b30e929473069986294738d70ad37c628cd0529d25f86199e1a62ec52936408598e91763146b85699e4783a4ad99a534a188f12626c738c50bf2b46f8d71b60db2946b97618a2d4cf0df2cd3706295a4b86f9c61d237c9d0a095a39c5393f1ae3346f8db1d238cbd0c507b3a4af0d72dd3b))))))))))
(br 116
(br 112
(k 5 18 0x153292574a893f10a1f45a94b11628c9c8d31761fc5885f84b9c62c4c10d529c35535)
(br 102
(k 8 26 0x3044b9471c6558e719e1f46a87197a22438d452960a24887b12618a524a394327e52c3f88929a1c69c8531221bca287b2942953b14206595634cc51c651ca58e712628c6a8a517a4ec14a629390ab31c698de5141965e8faa7853c6f1821441a8890fe2744b8910cb1f45295d1c6468659370a21b45e8cf0cf294a98892dc26e5295913627e6585f9562dc569a215e0fa5e8a285f97a679430bf22415e67b2a17ab283e9652342bc950cf5547182ad4d17e6289d93934433c6896e19e34cad5041962886392e0a2a78bf14612e9b86294a12ea08af27633c31c678af1ec15a2bccf07b2ac5193614133c408cb18e368e30c51c64dc8f0ad354514bd26431c698e32d40d111223d870b2956b196e26c4689f13a3547389d98e2f4d9)
(br 87
(k 7 27 0x1a66a8932922fc6b9511c633c2995139c6b8fa4d57d2aa0cc3793b18628e4c86a94e38c6798e03334d4128a36c1867185899e36c6b98227634c9fa8606534c5f93b2ec35ca1073cbb18e33cd32a235c34c9b08d1ae608639c618e6d8c52b436c9f8b11ae3546288f1324586b8db1765e8618cb19e25ca485f4c52fc509ca18e34c728d71425b8d9)
(br 86
(k 6 14 0x9f8e72e49931c629a628ea085c93e18e718d719e28a1aa5a8a118e33c3e97613e20c9b89b2ae29c1d4851ce35cc30cf1ce26e468d70e7524c10e51d63646b97a17639c6b97e17e314db)
(br 98
(k 7 19 0x38cab3946594f29650c9f8488588fa638638b11b44e852a7229c5e9370d318e6a87396d17a345490559ca2e4758b5126344a4a820ba29a4f8658fa1b45e83acd329c3ac8f1ce1b65c85c8ab31c31cb51829a8698488c139439cc70e5224bf)
(br 90
(k 8 17 0x619ca21c528b687191e4fc3c8d71b428e368db1bc32ca58731862446b8fe0d91b49f06d1a6638b110ebe86396d1d4bb8eb0f21ae5295d0c3394718fa18e1aa38c4d8da25c6c8cb10635c9905898e21ce70cb294a396e30c6c8e716235c4fc698d731ca08364bb09331c6b8a71426a85b8d538c3ac719caa686a83f9863ac6d8d71ce5e834d351ae354729721ae1d65b86b98e2945c86c9aa18e7386a8d31b239d6d0d518e3c86b8d31aa18e498a71961ce35c9c9411864dc3388b1fc354d9172a6863aba1963ac619ca1727186b8eb2f48d)
(br 96
(k 7 20 0x39ca086b97a24c2f45f8d11c635d3b0bd17e35d3905197e46830cbd20c2945f8a717a39c69a922e4528a728a2047706794a5f8a098614a5e8831a61a2738e31ae9b815528aa78d71bcbf36c558718c31ae638638bd1b639c6b8e32c430cad8a71a63444a8bb1ce38c638d70d7186294ae8e72f5350ab17e38ce5)
(br 159
(k 7 26 0x11e5b91a2944f9d625ca284d937196a899e34cb92b651c6885b9b22ac6a8e70b71a65d8678eb1763446997e35c7186a94719e264c706997e35cdb0658bf3ac518d31ae1ae34cc70d31b24b8e30d322c6a8e72c43ac26c4599e23c5b94d12e28c9c86593739436c6b9b22ecbd)
(k 9 29 0x1ae1726a8950e71ae33c6a91a19e3545d04a98e39c6b8fa1e433c6b8e70f24e87597a18e33c6b8d517aae8a58990fa728678bd1ae39c2e4d517e3454514218e35429e7588933c5e86396230c5f8ab1ce35d430a49aa053972a78bb3ac142a18671a638c6595111e638b717e35c739471ca36c50c739b21972d6234cf1ca294558d509f36433cb914236c4786d97e2dc6b8e72f5350678cb31cae89b13a0c730c4395d13a26cd51ca1aa5286a86999e30cb117e18e30c5d9ce35c2eca297a36d3b1570d31caa894b28a0eb394d11b214d30c758d32ba274d51321865587299626a5d85d9ce13e33c34cd1186234b71ae14e574a28bb1322ac13a758d33446b97e36c11e6c8e51961d66796b2ba35c7397a16e3ac6b8d51ca36c7396209f3945394f09e71a6e032c67a6a5e8bf1ae7594927634c728758cf1766a8069a9e51d872e4cf1aa35c558e52341367292a30c2fc14f1dc5f95b33cb92ba2541d4d318639413e5d9aa2ac6d830ce538c6ba6e1ca33c6ba961aa35c5b8e52c43acd10bd17626e2ecd516e35cd950430c638638d72c46a85c93a18e5d86b8e71aa6c834d371aa58cb6aba1b2354bd0cf17a2ac5f8b93953930c738b71963ac308e52ba11e1d630c67a6e3546b8e75442c45f90e1ae2946706b94a3ac830d119e35c738bd17e518618e51ce16c65aae1a235c738cf0cea585f8e71ae33c6a8eb24436430ceb17e294738f638c5445e9631b2395490e71ca2a2758e326c1d65f9420d92f4364b713a1862fce50b152d390e50cb16e2f4eb14e52c738a122c32c5b9261962f45f8e71aa558a28a50719ca344c31421aa33cb1aa21d6a586b8c34e42fc870bf26c2dc951e4364db0cf1aa22c738bf2ec39c30d4719e50c39d5131c7f)))))))))
(br 114
(br 104
(k 7 24 0x272598af0e732c3246f8b11ec2c45993627c21c578d71366785a8cb16654426ccf19a9f8658cf1ae2bc4e8e10cf2844f8c519a4484fca799608d1065995a1e49c866859ab24e84eab611a678a328e61824b1639cec9a532c6c9570cf1ce9c8390fe2446a861946166a68618cb1aa4685990e19e9e89f0279965a94a085524b98cb1be2849d8d70a539c6a98209130c2454b19a2bc5196e18635c6a95116e5c8eb)
(br 117
(k 0 0 0x0)
(br 90
(k 8 29 0x936343e97d0e719230d5d0ab186468d7a9a4ec6b82fd7131609ea193b29435d3507d19e36c2048d14d2ac9a9221b6a08ae9362845382846d9025e9963844389f27a24c5589b2821fc4a99636c32543059892468770ab1964185591219633c649352045e85596227c438a718a1269d86d9426f85e9c62c23846d8cf1c65b8324df1b6314678b71962f42cc718592346b8e126429a296b88bd156504418a132c5f89f10e4f47186596e196678d723c3146b951292504b90e70cf102618db1c62e4708d72b41be9a87096e35c67825c9332c4c87195a324d5)
(br 72
(k 8 22 0x618cd32c5798a294811ce2345f8d71422244a86184d4c332c578cd1ae1967384a94a33d530c30c32b4578df1b63346b87397e33d370d71867185e8d91ce38c6b8cf23c2822dd3b1b26a89b8d919e4ec6d8e31aa35c38c5b92655832c6687d0ea618e319e2bc6b865865a6e558a30831ae4c8e717e0ad31e4fcb19962ac738a519a28ca08d719e38c8d2cc35c5f8b719e314b107196e1c66f88f05b9561566f9aa17aa486a95a0ea598d72e4186658df18a33c142658df1c633c7b0cb2542fc718af4ec37c81162354559920bd354668bf1922cce1)
(br 98
(k 6 19 0xd91b61b26581e47398632c9d86587f30c7b1b236c6493a9f86c8cb54c2754d07b23c13937c65986324204db25c30ccf0cb22432cab09b1b6608559c62822ac719621825c84d821cab30c4ecb91622b4a3)
(br 100
(k 7 17 0x3e8aa94327e659965f98217e40860ab61965289739c304598c321c7184f45f8b339c8f0e30e72fd3b09e9864e44e4bf0cb1bc26e7389323c38d3f0cb1c69d92a1964f4af07d1c64f832c70a762bc4389f1be38c4e4e728e5086587d1425586599e1be29cb1)
(br 103
(k 6 16 0xc14eccb2ce56ca78d515a21c6b86b91e0bf3046b93619630c5589d27e544a9a6e196a186b96218650cb30c10a99825f8d928432c99)
(k 9 25 0x1c632c619631ae39c51c708d720452c708d720ca68668af073ac6618e11aa35d430d71c21e4a501f4b71ce2f4cb1ae3853f05398615a364508af32c708d51ae9c8364659862845787199a3846ba6e1aa2945c8e71ae9e86d8c28e326e6586697214358c3e93d1b62e4c31aea08b19862f45b94d2a230c7393a2dc3a965334cb1aa38c32cd91422bc3346a9c21c6528d74d417a658e717235c32c4b8db1ce2144f9470d6196668b91ae619361820cb2dccd1721be718a51ae28638c304af94b13e3353715a4f424cb91ae618658c319a7387389b1aa4f46b94126a38c7093926e9f8d95643342b46694927a24c7395e1b635c708e72f408158452c9d32c4a93d2b22b49b8e71ae6186a86a99a5ba9e0cd32c14132cbd26e38c9b1ae17a4f86f8d74d4304e70d71c6578b706c96e37c6b9729d8718b72763346087d29e204469351c236c7389d1b207d39c25cdb1c654c9c8668af4eca386fa6e26e334a10e72546c9960cb39c53ce31723648906d99a9f89f866a962e4a88659c639cc31ae558668af13215e4dc6c8cd0ad36cc30ad14b3344493915e294cb0ad16e33471aee19a3054f0ab19a468d706598216e668af1364f49a9391b235d590cb39c7096605e96e4e4d913537c658558cb2a66085594a2a63d86f8cb2a620c618d952c334658c31aea386f8559969f86185e8e732d370e11b235d3b0e12ccbf05c9370f62244b8468d7294a086c8d74fcc32761961962e4c31ae1ce30c890ad17a4689b8db29a5645c8e71c635c709821ae32c831aa9c86d8c11aa35c659421863046b8d517a9e8618c10bd36c9d8df1c635c708d54d432c618d51ae38cab0e11865b86c8e115632c2194f2c254c538708e71ae608618d717c35c8926a1b21b2618cb1ae9f8a526e19635d3b0df1ecbf0c11ae2fcb328c3045b8df1c63646a8d70ab2fcb1))))))))
(br 112
(br 102
(k 7 22 0x1471a61b62a86b0ea4d44c87927e0d32dc2849b15656c26d47126678678930f24fc7f0db1966c8d32c64ec5099e514399490f256cb484997a1264b88f09d99e9f8659b253833c538871065688f1aa4e4658bd1a64e84dc5699e2fcc11c609b33c6988311a32c5f85694e19e508d91c65786d86c99e38cb10cb1222fcd1)
(br 106
(k 7 23 0x6c9b233c75966304358bd26a2ac5b8a751c33c5b90e16e33c60a962642545c8cb29621c5b8ab132418b505e99633c9b8ab1822d49f1ae1c62f49109b9822f45587596e1d69a8758df1c6264a58a51829f867aaa35c4885b96a50d3d0b51d634c538cf26a50c5c8d7132568364cf17a2dc5a8d72c42d4d1)
(k 9 26 0x3047186f8cf27e3e82cc5b8d71f471a6e0fa19e9ba9e0e71ae3e8732841827396236c32c6b8bf4ec2a83e8650e63ac718931365c89f9572a252c398a315e2ec9b8d3344a0856c478cf0bf2e44893f1566f86f8bb2c42a85c8e7364365391c634c2e42e5471b6154718d31b24085d8d728226c2bce33047590a08114e3789f16e649a6578c11be3065d94333c304831460d32bc649420c12ec4f93f16ea886b8b72a25c837ccf51c3246790e1766c8204af12e33c6f95516e598678d738c37cd10bf1b26d86f9ce5686f93b10e5046982bcad33c2ecd10df1a65f84b93f4e437c9d8d32cc5586f96219609a19e448d91424ecdf0d9504b91d619e19e38d4517e37c6b9821be2b45f8e732439c6d8d719e34c648698b91d6568e30679761d4498e316235cc10bb1a66890a4682fcdf1d60cb2ccd90cf17e308688d71ac3ac598fe38c27e6f9620eb2fc688b11b24486f8679963444d8ad17e39c718d72e435c588b324c594a28ad0bf25c738d71be608678b91c626417ea38ad3ac5886f8d73043acab1464e4b72541066f8579a222c37cb309b9962ad391ae0cf32cd91a60d91a6678d73245d8658df2e432c5686f96638c4c9391ce2bc6d8d11ae3247f0cf13e7586f9621ce1623b8ad12e27c6f8d73049d0cf16538c33caf0b319e2ecdf0c128e37c558db10e19c4b9352761ec9b1ae1c61ae588df39c3641d4cf0df2825d8b71c639c6d8d72e46894a1a24fc6c8d71b6176589511161a235c5d8f20f62cc529a65a8658b70648f6364a39be2762285ba7a16e36d6509da7a2e48d0759961d66988716e4f8af0a71d62ac48818cdf224bf2821be364758449765687593639c718b1044a7a2dc3e8e7304bd)))
(br 108
(br 115
(k 0 0 0x0)
(br 69
(k 7 23 0x19632c6d9631722cc9d1465b8d718a354314950d520c2fcb10d732432c7d0b71aa4986a91a2f436c24cd517a2546295a7586186292e32c6b8d105e93525c2f4892fc1b65f91a1864a85f9361962fc8f0a52c430c648f61aa26e6494212e1324e95a0bd2fc5b8cf276354528a11a25c85f8d718a33c9d84197226c3d8a115a599be19235ce30d11d633417cbd0eb36c508c918a2ec9b8a50df38cab)
(br 78
(k 8 30 0x619d6558c519a9f8970fa53ca28b32fc2fc559be38c6b8659061be6882ac418cf29e5f8d10f637c7190e08937c659361962dc6d8c52822646f8a51c635d3d06d8d72dc41a7617e2dc5589913e294598e31ae9c835c6d93912e5b8df1c6478648bf2341d66592a06d9d618636c4b96e26caca7e3249c8a11c6294598528c937c6b8cd18a9a832ceb16635c5f89b1b65c8758d111e1dc9e89f26a294a38cb19e3346b8e32c437c6d8cb0a52dc468b110e35c668d14dc3246d8cd1be3145985f972344718cf2b438c6b8a71723ac6d89b2f42dc618e311a32cd5)
(k 9 26 0x35c568d50d73146d8308d71322c45589538c3542d8c719629c5f85918a36c4794916e2fcad1321bc6193514223c468a729e51c1c4448a115a6a8cf12a314eb0b509f2f45d8c518e33c6d8a784c87d2b45e8c519e7587597e30c0b3284c30ab0ca5f8a537c431aeb186a86489f1962dc638df0b73ac38cb10eb30d631761c65584797a35d370d717a18633c658d70eb2dc6dac619e568d5166504b90758db16eb18a526e2c4d106a85f8c9132354ad26a1f4558b90d53140c4a50d72342b46a8c314e2e45887d12a14e628aa2f4eb04313e3546b8a738c68aa218a3546b8cf16e1bc5e8c30e32ac6d8b914a276564648bf12a4d46b86a9362dc4ecb30d7196324a50c51622f45b8d74dc32cb90cb19e2f4a493b14a558658b31ae27c324b71864ec2cc35cc316e254479421864686b90616e448bd0c51925285997e1422fc4a9722ce2949b89316e17e5e956b18528b902e10c378a111e5342cc618db1a23e8569361729a9610bf15a468b10b951c2c4951aa1866285b8c31ae294a38419722ac57cbf58c38cbd5d4df19c162758c90618c93acbf19a0bf3accf0cb4d468875956294628758cf2e43acdb17a17e196558c90c517e6186d8cf2dc344870bf29c2acbd0bf1b62cc508951369a85f91a1229b86594a17e5685b8c3196284598ad26e4ecb937c17a294b713d354629c635d3f))))
(br 106
(br 104
(k 6 9 0x6b8a12bc648d729e4ecdf0c95254d4fcbb1551769a85d9221661d53b155296255373ac1566f8792d431cad)
(br 92
(k 6 15 0x5d8d30950be95e5d9be1c66687186f0e64f8792c62b469c53a7a51cbb142334568bd27673839cd319a27a718ea1a6a482ac719be524498ad18a12a739221c65a8d7)
(k 9 36 0x738931761a63ac39d3d51c39d530fe1be718d70329862cca79961861862cca489137c758718eb54c6587193e1961fc308b139c6b8e21ae39c5991e0e25745e89d1c65443ac698d713e38d6d0eb1c6ad835c4f89121c5f1961763053d0d331c37c758e34dcc50599a61ce1562f95b0b227c39d373146b8759961d637c8d0d31843acc319a1be7184f4c51c63346392244824ceb0a382bd6b11a3984d116a38df0ce21c3687711a238a3a9e28e3aca5ab25d87f2a623c6489739c6b84599609334caf8c51ae3249e9c618a37c6984599635c7193a16639c3accb0d724c719121c6668578b330c950c70bc9a622420cc11664f44f9c61d6a48bd16235cb70df28e35ccf0df27e31c4885518a35c4f4a585910e1d41d4c51ae27ceb0d71663084f4cb1aea88648b339c679421862343acd327a1ec639531961d6448a38af196498cf16e16e488a393e09315e33cd312e2844f89927a718df0bb182324a98b10d317659864a6e23c2ec5998a176314910c12242ec9f17a284e729c2a27586f9863345e86297634c4fc5d85d9a652c649c60d32bc7596e176638d719ea68628ab93f27a294578ab122324e30df4dc2bcb710a2f4658b129235c2ac6b8608c7224224cb18a2f49b9d6a08304588bb09154ceb18e2ac2aa759861d62249f17a284284df0a897614e2ccb10b150c2ec7f15324417637c588a211e2eca71561763acb351c34c66a9a0bb1625393e0cb4f55b0a72f4509ce0b729ea393d1422be618ab0df54c34cc911250c4f9c61d6628cf4d42bc2f4df1661be628d70b308330c6b8cb0c327ceb0df1625385e8c90ab2c44d8b339c3ac6b96e33d3b0b31961126f8d71c634cb50d309d0c90ba6294727a27c3148b132176314c33ac598b519e38cad)))
(br 104
(k 8 26 0xab0fa0c72ac7514e668930de1fc9f92a6580f2659266083c8e217e1e48f075214518db0c107f18231ccb11e2fc5193e24432cc90b50bf146638519693045794f0a317ea189d2940ab0fe4fccb0ee2d45399a4684d8c71065649a8b314e1fc3490e14628623c6287d1e43289d15e16932c6289d3349d8b311a4c82accd18e589ce504568d70c909f992b09531ae27e28c539621b6448648ca2445b8648af33c0a39624a9770ea3383a90e27e9a832c6733432c5896a35c5b8254af1261d46b932558679726f8214df1922cc4c82acdf24c4d4a31425249d9472a22949b87383a89929c4d84ca9e234599821563246787397e51c63833cc14dc39c6394aa186d8c52b4eb)
(br 102
(k 8 30 0xa78b1132574cb276584ac8c918651c3046494e28c2ac588a72a63253d15e05f493314cb18632419660a8e0c13253d52430c28e618cb146244a727a9c8890cb2d4e7172504598bf26e29467824ccb16616632c738991922356312a0ee5686294253c31465a6e224a18bd0cf29c2c46d8c32ac32cbf0cb20c12636c6199633c5f8508c319e59861906186628499123c8559726f81472b6539825c4b08711022ace71962fc678b318a4dc588a534c6b8e3)
(br 92
(k 8 33 0x17e19625c6510e5e88512a50c9e9be4d45189b2822cce327a1424287911a254658a30bd0df32ca885e922629390ea5049b8bf14e2b49a98624c38c518b328230c9c94a1be2fcab0244e330c6596a2bc37c6289d27e4dc479391462b4498a515e2fc6597630437cb708715a2345289716a638639b626e698cf0c31be29a2f4479a623434c6d89a8bb38c51d4d55c1a65d8df52c1966f8d34fc30c28ccb29a2f5450a31be598a385e9b632c498bb27a305390d318a578658a68ad34ca28972d4e70a39a6a4830c738c51e4208831220825d8618cf18e29a5b8659ce2d53d0b719ea0830cdf09f176678c51ac34c6792a16e37c738e31769a8639b626a518719362861ac499470ea19e37c47a6e25c418e3294234ab0df19627c568659432b237c31cad1462ad470cb5c46d97a758d7)
(br 117
(k 9 26 0x14e658678e30cf32c6baa218632c6b91a1511aea188528219e658fa1ae9e85385f99e38c6b8db4fc17e678d71b638c8b14727a31c738db1664382aa6799637c32d4727a2cc738d71c6a68559360e732c718d723c38c6d9061b629c9f06199633c9314d27a29c459510a4a7a3a83f8c8a7a4e8a69a327a26445951234e717e2d46b8a199e14e619962144b8619471c636c5f8871766f86d8cf1ae34ca30319ce2ccab94d1a630c6d8e314635c932c438cad05a99e36c6b8e313a34c56a6e0ea36c196a69621be359431c62749f9371761f424c32c6391a274950e350453c638d71be4dc1d4b54f42dcab06b8ea24c4e83e9c61ce699491465699216e34ca094326a56c618b119232c718b311a35ca494f1be09f0d729c498b11be9e93b2be284e705f99619e5b8831a62c4648539c635c32c9e8991ae3249d9ce17e598df51c2c4648df1ae1be35cdb0e330c2fc9b4dc4f46d95a60837c9a87d27a4ec4d9ce31c698cf1b61ce1be34cbf50c498c10c727614712e1945393f4f49a89b27c14ea08bf2d60ea4b8df1432d4cf32c28432d3d1567189a8a72862ac5d8d310e4dc638df09f33c5289b192a484f9451ce196638df1a636cad2f40cf50435c790cf22c4fd4728a27430cb337c584738c32b44a8678d730435ca70d74d4c5)
(br 115
(k 8 21 0x4f94e0fa5546199650c524699761062b24389f9462ec31caf11e2b4e301d48729c5f8a11462ec284c71ae2bd3d1be17e558ae8aea7a0b63e8c71ae37cb10c1021cc138cc71be36c37c60aa61c637d470d31b64789926a2fc6b86f94e1a64d86f8639a638c6d95a5e8718bb1221fc1c6568bb17e36c36d490db52c5898e18e5984786d8b12cc4f86d93b5349b85daba6f819421d7d31c4f4599be18ea78a10bb2f49aa8a18232c598659be4d53f0d72bcc50a38db16655c2cca314a2f4d30d318627c34ca729e718c50569c64985792206f2b49d88f29e54c618e312652c4898e28e31c618af29e31448a920fa22c57962648d34fc9b88f28e50c5088727618e36c6995a18e2ecab0931c65185d93227c1845d8e34e44e4bd0c72c49e8588db1422f4df06d8bb19c544ad0c71c63246d8bb07c2ec648db1c63c8a30cb4fc6b88b1fc2b465939514b5)
(k 9 28 0x9f09f97526ca889d2f44685b8ad0ad29c2b4b52a2648c31660ca2346494a638af06196e0c32bcbd01849b186234c728436c9514e0610fa13aaf8bd07d2544ec2c49529cc933c17d294973142bc678a72b4c11567185d8514bd32c598b719e12e2ccdb26e17a5785e97e09132ca28b726e1a45d93b2ac30c10636cc317e598a2a7a4ec5d8b113e4dc244bd15e2ac67a861764dc5e8619961f45a9421064dc659c619e9a80b26199633c7188f1424682f44d8b13145a93515a28c478bb15638c678bf21c02b956b499625c4693d26a23c4a89b19e50c5f8b116636c7194a0cb12e9b89d3142455930a5a44dd4d0cb13a4d8629494ec5da7a26ea096502bd373144f4bb0a6a7a329412ca5089d8c526e6d8294bb96532c5d87d136234a099e13a0ea658cf16a194a716513704b86a1d4a7196194bb8a536c4d8b10a14f53514d14a3144887d0db21c6197e13b137534a987b36c14e6da824d46790206d06d5bc5289716a628a713a4d4b08cf56c28c5ac16d5b50433c5792e4ec4593d1455c44fca109f14525cdb17e568b7324df04f84fa6e1c62f84f94a13e5880ba9d93e2c4cb1860cb27cc90c133c9a94b14e1bc57891314468bf16e25414e2dce32d4a48ad17a698d7)))))))))))),
(br 117
(br 105
(k 6 16 0x33c738c51c61d26b86381c4af314488ad354214578429c6648628d513e35c9e966b188d0f62a4688b91b650c638519ce18a5784f90a2cc608569aa5e8ed)
(br 99
(k 7 17 0xdf1a233c5f8c91ae36c314e90df13d354628b7083112264ad0d53a453c56992ba89335c6f8c319e39c688870e72f46485697329235ce90bd36c2f4bf22c3543546d95a1aa748748d73142cc5f9473442b4c90df2f42b42b4d51d21ae6486f97a338748d50d54ec508c519e39c6d8bf0df2f48b06a95a314688cf0d7324738bd155510e91922f4678d12bc768e1)
(br 116
(k 7 16 0x22ca72ce6d89f28a4f450c6097e26a6c8c31922b436422cc9314274528951b65b8a49571b23442fcbd09b2be4f82cd49314cd06d9726b84a81c477152254c516624c544d119218aa593319a13e5d44e93f11e13a498af2ecd5)
(br 94
(k 7 19 0xe750c668bb1262cc5c8851c63b4708c51b217e27c428b318a1b2314579c6334768689ce9c8568ed36c1b2518ed26a2fd5714e1ce36c769820e750c50d3509713e142538cd18a59825cb324c4d459ae62f2998a935425425417c34922688b4868a725f8a91c61aa508b315a2e4df)
(br 87
(k 6 19 0x16e37c2fce11ce1766a8c11da1926a943274ab9470aa2944d95f0fa254274e727a37c718ed14333cd11b216e106678c91aa364c5)
(br 160
(k 8 17 0x5b8cf182324628d51da19a2fc6a8c91c23b4e116e19a628e31923b46b8d51dc6883b95a19e5caae1aa37c2e4cf1b62b4718d71da19a2cc718d7314314d10b716633c668e309d35c5689a8d7314688db1da3ba920b3354678c50c5112574d717636c768d10c519e718678d11c63146b8db1a53b0c116e19a628e31ae3b4314768cd3243b4324b31766a8db0df344324354e11be33c568e31ae0cf334998b316a324c51a219a6d8ed5241c6304cf1be182708c91da19a6b8ad13d3546daca4986d8ad17215a718b31c2344769b21670bf4e4d11aa36c2ecc50c52b4e7)
(br 171
(k 7 21 0x304894d4548932662d4d51be2b4628669430e72ccd1172364718e10cd0830a727c9d8a91a2314d51c238c6f8d91ce618669921b20e3364ad0c5166668c11c22a4738df2dc768314b72b2364668a18e31da5a85b9721e427cc89821da9e99e06696e1522dc529826786093e2cc334d9186324568e71be3b4bf0bf1924d45c84e9c63b4d7)
(br 83
(k 7 15 0x33c2cccd1ae172718ed1593146886097e15912a2ecd51c616a6f8d75cc2dc608cd1a22e66a8ee35c668e117e2ecb70cd3046f86b8c50b5384718ed1864285089518a3b4d50df1aa68aca1a230c6f8cf1da35c6281a4b327a30c718e13342dc678d5305490b71c6384618ed3641b25b9b61a22ec6f8d71b633c5f8c3034a6a5244c89f2b64e4418c3334e7)
(br 72
(k 8 18 0x648d713b3446a8bb1da33c21c2dca397e25c2b4d71da33d6316319e354e70e319230c6a89f1491ce6886b8d54d42b4739b217e6d8cf19c324598e317636c6c8688e33342fc5caf61aa35c344ad1b22fc739ce2cc6189f2723446d8751c666b320e33346f8e71aa36d750bf19a2b42b4d91ceb18cf1da3c8738d71be2e4668d50d92dc768cf22c344678ed192276668689aa0b33446d8c919a33c930df1c23547694216e2b4679b216e2cc5f8ad39c9d0c91422dc5f8568b733424c509aa19a1b6568b513e37c6a8d152437c6b8b71aa9d82fcad0e32dcd91da33d3f)
(br 61
(k 7 13 0x19e384628618c91ae718ad1723b4314678d10d738c5c8718b72ec768bb35c6f8d11da384668d5594a10cd1be18a678c91c216e35c2dcc518637ce31aa1be688ed5241aa4ccc519e3845f8d10c51c23445f9c63b53b0b70e315a628cf1da6c851cbb07f314314cf0d54cc4f4d10c12fce7)
(br 182
(k 9 21 0x10a608b71be0b935caa83b4cf1aa9c86193e1ae6d86a9922fd730e11b62fc6b86099e19e5c8a19a23b435ce30cd12662aca1aa2d4768c519a186518cf14250c608df06299e36c618ed1ae37c8552413e9c8c30cf2dc35cdf1821a227cd50cf1ae6686686f8cf304db0d114733c7697e9d82fcb72ce27c4b89514a57ca78cd14651c768c536419a5b8bf18627a608c539c19a1e4b706216e4e8990b735c6f8e72ec4f4608df1ae3145b85b8c516a25c9e89f0e137c768d70d1354274bf5cc33c5f8c90c938c768d11ae334344d51dc5cc628ed1ae3346a90a0892cc6d8df28e33c5f8429ae344718ed1760cd2dcc50ed19e36c6b8df1a21a26a86a9821ae584c524d651a230cb31be36c5d8cf08f2e436cbf1c21766b8ed0b71aa6286f8d138c35c768db1c63146892610e1dc2e56716e14a5f8669ae3b42dcc52853b0b70cf2fc618c11b62ec629ce04e9c65b8ed0c91863b4bf2c251c739b20686696728e35c688c50a119e37c6b8d55cc5647685b98a35c668d51dc1ae448db1762847086f97238c688ed0cb99a354c55941926a8ed1ae33435cbb18a2e5490df0b933c688ed09f13d274768d135435c688b93342dc6a98a0cd3545b8d718a33c708ed21419e478e11be2cc718b71ae314769429d8324b719a33c4689f26a28c769b21aa166688cd1ae36c678bb18a7387226a2ec5c85186796a1a2738ed0718c510a338a19ce154b293f3353906686692650c52aca4cc35cb50c519a648629424ec38c5f8ed364738b92dc36c344bf1ce3b4c10d11ae3b4708b937c4f)
(k 9 19 0xe12ec5a8b9192334768738cd17238c7685c851d512fc73873ac61ce3348b18a3b53928c35c7395a1c63246b95119e384b18ed0ad36c738628d916666838c6498a19a6d8cf17219a708b30d92fc738ed5d4b70b51a23845c8e737c1a29f85099a314568e71c237c769821ae19e708b91a219a628ed0e31ae37c768b55cc1c25b8d705996e668628cf3042e4df1da1be568b505099e314568df1ae2d45c8ed2156506299a36c568df1c22e4688648b935c76a9219e344708e316e19a568df1ae2e4768b54ec314518b511a3b4569b20a3344608b539c1b6678d71be3446a82cc6b9aa1aa628e10b72b45647099e1aa314a193d334a10d10a11552ccd518a2d4314d70df16e38c6b8b916a314930a11b638c9a8d1335650cd0b3324708ad1722ec37cd11b626a35c6898a1be67a92182314314d715a344598df16a1ae668a395919a1266b8d115a6a8518cd3853b0ad0e3314679b2186314608d115a2d4e71da1cb321a2564708e31ae3b43446b8cd3542e46b8b31c634476ae60d73546f86a98636c36ccd15a34476aca1be38c37cc30b935c5d85c99e3b46d8568ed345490b70cd35c678bb1821c26186f9c62b4768678d519a2d4599a29d8568cf1da6c8668d11862b4609ce03b344708ed1ae16e6a83b8d11ae6689f8b51ae3b46894f0a13545fae65993514f36c35ce30d72fc618619be27e274d50b71be5d84a9a23b42ce5b9451be57ca799eb2827cd51ae2ec5c8c10ad3446d86099e3b5490cf16e2b46f8d70b936c2fcc11da17e59cd10ac966334568d11da6aa7615a33c5f8ed364344678cd17636ce708c4e46086094a21c5b84f96a25ca78ad0b30cf2fc568b91a238ccd0b91a22fcdf1da10a2d42d53b1923b45c9ae1661ae678db1262ece713d83))))))))))))
(br 115
(br 109
(k 5 11 0x5e8b33545b8c71522ecd315a1624cc50881132628af04b98a2ec528b7166728ed)
(br 95
(k 6 26 0x4cccb1331d211c998cb276b38ae93e13e5489ba7231cd10e913e53982182568b303e8c13a4c50c12bc768bd1aa1825d8c31ae3842f4749be18e304134e11be30c628b3394678e3)
(br 104
(k 8 18 0x6598e18e3f8399332743c88b12252c9c8a91465441466395e2860fe16a9e89e95e4d41d49a8f29c8a895913d4e4579060bd1aa146ac8a70f29c87560c28c5449ca7a2d45e93e0538734d47684eab22f49f59c2f46a9352442c65e8833a42449a95324454c9a8b24f4e18c74e43b46a862a6a3c84cad258450d5913952474a966082dcbd074a6e16e5ea9a5649a8c12b616a6581acc12662344894e16e6b8659666985055b2ce1d49a88d1321066086094e2f46b94f162668cf)
(k 9 28 0x2c4d537c5089711235c629762d417a30c5689b2843b4568c52b2524b131c152504c30b128430c549322445b893102668668ed2ce28c9a8998cd1862743e93d26a548ad089020d493b49998e588d50cd18e62828e5a8892a458a8619a2c49932c4cc6382a4d52ec568a984f8911762941acb72545047f0479124089b15235cbd0a913e4c8cd0122568a69be5dc890398774dc4d89d85295a2f85b8df5a47f05f2541beae8a356cbd14e33c548c726a5084c86b996769a60b734c5d9c612e15115157c5747f08b2bc6589f2c466832c8d314c7272186569351762946b9371aa19a2b4548c734c5e9d21332f4519391762d4618cb3844d451c9a97a1767689918618e568832921067485099a09e93b3b4509a624c5891e27a544999472b64dca493e56cac95129220cb19332e64e4b38ac93d3b452a6a2c44e4bd1d209e18c3b98624c4594e0bd29cd51be15a708c501d44b9da27ca48832a624cae8df14e4f48728e4cc21c6f96213918a9b89ca7a20ca48b128e4cc7306684f8732c4258a34cca916718a2a53513d0afa72a58b115251c27d330b15249a8931be26a53ac613327c6f98e15a5a8c332cc10c128215224416a998a918a5544bab616a314a7a9a33c59c1fd790a5a92b298d0a71869a8b389a26a3a8b38df4dc628c7304cb1424ec4dcbb162384e50cb0b52b46a8c316238433c6a8c337c2d4c71da3a431c5498a0a913337c5695532c5b8cf28231c588e1394b3))))
(br 113
(k 9 27 0xa30da4b8379966288d0cb2949b94f14326e3e843afa3e9965745ac8d314a78d127ca693511e29c324b70b72d42e49b95e0b92441bc479922e2578bb3542d4314cb3b4d315a2f45f82b4b7029d4327a1bc5dd351320472445996e59c3a95a5f89514a1969b81125b97e5e85a92e26e4f85b98a6c80de364af27e4cd4f2922c4598b51d23149e8b91b62ec16a578a926a2ec438a51961725b9aa1352da27452ac2544a686aa7a524748aa8cb314488b93244d4d73940515372664f5573a45f9ca2ec578bd1da2749f88f16a534a18d50af32cc30c519235c4d8c31c267830c5797a514106428af9962f4b90229721d43396714e27430cbd4ec19658c9d97a9b89b13b17252827cb90ce2dc9b86197a548b185c89f30c9c8b14cc2f4bb04284b85790a588bb12a5c9612764f4a48b714a4dcd30bf1552e4659ca2c65685f8b717a6c85e8488a52cc5d8224bd2b4698bf1772dc9e9ae1ae266aa8bd1760af27cb91666a8394b08ed30c40876ac61225e8a31622ec9c88915a5a8e90b115e1065a8578b52e4a189b0b735cd113333cdf)
(br 111
(k 9 30 0x23c669861965985987d394a19371422244ed372ce30e428a12cc9984b99634c4394714e4d4578b397e31c5d8e536c36c26e6d8b12ae34c2385718e598e52b436cb50b98cb10623cad9431766197219a6b82e4b10cd284aa94928231c4d4aa8cd34c54453955282524bb18612630c36d492fc27c588a12bc284d735414a6c85999a5b8254bf14a2aa51c9f95b26e5c8214b93546b8a116a2dc568598b136c32c9c8ad29a5045996d2865249e9b21492546c8db162669c21622fc5dc4e49ea8e3945f94315e2764b8a72e4ac85c96a2dc5d8d718e1666a8db1a627208d2e5452b22fc5b8c7364ed0d70e10d70a29124884a9c2a484d0ca12235c34c708d711ab0955284589961a6554a49da0b3284d508912a2c4524cb1b25f854c488bf11a384cb0a52845982a42fce10cea48a11ae4e5611762aa2bcb11b23883d8ed0c72c44b8b317e3545d84e8bb35c6c9860a291225cd32761865f8e12b40449165f93f4e47081169c8852fca70872c4698cd06514712e449960538e21445897e6c8a29da1da36425cb130c2a25f939186569725e8a584397d4fcc585f2e6196534d30bf1f40bea597d16e488a58d35dc4494321cd985f266162578a913215e3e8d91a662c399635542c457ada4f42f46594327a2c4b394b15a9d8448af0fa244a58d52d42c4bb9630b54ec6994b292af8448af13f2fcada8215b16a2b4a5a7650c5793f1472fc9b0bf27650c57ab212a2ec4882c4951ec2b53f03f8b11ed5509d2b62f42f4952246a8b53845d41963d95910634d5b286668a19612aa09115a4a90e2c46a8611b21aa5d9651594d4354358ae4f4364b70bd29c5a89f2e454ca194b29216aa693528226a0c69d8d31ec4c84ecbd2249e9ae688e906a972364568569b62667286d99619650ca09a215a58c3c89b27a12c524671632cc4f8cb06b2bc2b4bb0ad36c2b4cd384cf)
(br 118
(k 9 23 0xee32c9c9512b25143e88b2be30c6a94315e7489c84d99635c4982a54309918c43873146254a595e244619a22d45e8cf1c26382b8a796e3544f8c50795546384f99e2c4344bb0a132415ea296526a5b4ac9392aa4f4a793718a2e4599d232c2845c8d52a650cb69992724fc52d451454dc4881c8a189cac64683a8a518a5c88314b15e224b18ae15e198d516654d3b02ed3b11a5349ea6eac8b136c1532242253d2bc2445d9391925b8b31962e45a9c26084e4c109d982648d518e3842e4d718a30c30c574a594927e274519421125a8990aaa76608c532ce50a08b326e608b113b1a231c5d94a53c09d4fcaf96e5f89509b2d41666095509d0bf14e398751691822cc9b0a14fc24c8717a5b8953242fc0d60b2b793d53cd893914b5145f9962cc16ca29d21829d972172182598a1176709b227a18635c6384b97a518b3142146628a393958427a4ec6c9122d4508ad96214a629961b232c629d233c28429c509552762b8518c91624f4438da0a9a769e8bd19610e508fa3421624f93b13b4e4509120acaaa4eca10a1324588bb272af82154126a748535532d62aa508892be2cc9907d2a625c438b336c4ec4ecb98aaaca0fe1b85b21c5d8a509f32cc5304d3)
(br 116
(k 9 34 0x5980812dd7b12e298452da0952dc61524b327e27c50cd90a680fea48856044e9552ca5754f1415b416e40ae25998a1b29999a14aa286695a1729a8365412f4334c115e1490612dc9b9511724d4b33942dc7299202ccb48792826c89b29e56cb71422f4cd3447085e8e11723249a8a70cd1a2608a29b22b4729760c536412ea68b3a8a17a998a38fe294c38498d923c4f5370ee31427e468689662c64b95928a3222cc625a51a23485709d504b70d918a5799a19a2cc528af394709960bb334d505c8c53644f8d536c1760ee314af12636cd516227c44862982294354ad0b115e4b8608d50d52e4a6945176538cb0a70cd5a4a396e394d30689823142a41c427a684b5a7e4085118126e292a09393045b8524771265298a2f45d81ec750870bd5dc3594a302aa8b718a2cc609a2668d503e98a4d49b88d15213f2a40e654a66658cd16e72815e60a666d97e2be1229a873152314aa8a78b118a3647285f8c535450c8b1065782687115a2dcc90604d527e5f97310e36c7d1351922dca5a8a15227a2b4c48bf2643886a8c913f2ce5249e9962b45fa8657c2ccc50b2996324b73340ee17cb897d554266a694e15e6a80e553c998eeb295f2b253462ad64d4659a6384c70c294536417158cbb981364a88a3314384c10d92bc568d30ad29e63834cbb04fa6a57c5d8ad31c5e9aa09b3146c82a55b32ca085394a25c608b3192728152314b39ca9987295e5345997e6183d8af04925c488851162745193f27216230c9a8d331cd7)
(br 105
(k 0 0 0x0)
(br 104
(k 4 10 0x4dc5e8bb15a23c6a89516a27c6b8cf)
(br 112
(k 8 29 0x644d530c274970cb2b42888729e26c52a8e0cb1aa538932f4368771022bc5b8bf0fe2a4588bb0b709d8c25680d2568c22142685796e355650990ad55c9d0ad2c4cf04d96e2b42f86d19e6d99a2d426c2ecbf19a3545b83486a8592fc2fc428ee1924985f8c91f42748911e11a294b90cd2b45784e9966784e8cb2ccc10608c916636cad26e29429cbd0cf33433c33d4729e2349b8a515a659b209310a608ad00c9224c11a4468655244a8304b324c588b90a090a126399aa182b297e05c9aa59cbf33e63cb789f29e4fc588b514e26c56a76083354a994f2662344e93715a1b49f8a516217e5c94229212a2853d1dc0bc97e5094516a4ccd5136594ab8b315a9a83048915a5d84a8ad142668af1b215a5946c85c8ad304668af30c2dcdb39407d2e42ecad17e17e6a8c33943545694319e3249f9162442b49d16a2bcd7)
(k 9 33 0x335412b65b933272628ad06b13f52c1793645a8991529f89754c4dd850528b227e1ec6b30a51d8b14f2cc51d5b02cd47194b70b51f42d4448872fa164274d919a2dc0ae21cc329657cbf89526e598549375241474fc5286f15e668a38cd14a2cc51cbf15e5485f9b22dd4751ccd2ca53cc19532965b44d93728a2d54962c4fd6713f23c3347d4cc53cc10a94ec2dc294b30fa568ad8a91826284d942658bb0cd17e5c8c713518a29c5988f05497e6083d88f0bf11e6244a86f2242d4999520bf29e9a93f28417e4e9863126299618a5d86197231cc90c118e4ec4a8892a22b4549330c70912fcc914b2660d21e49d8c713b524a10a12545b4891495cc2bd5509114aa985a95215e2d4c90aaab25a4ad32cd50c11aa334a08d92aa2b4628bb2c422463541176544598991623342fcc9139314568af1863642fc1f4b515e16abc85aad627e2bd4113b2dc6286089da6e4d89d8af56c2942844d8c12fc624c915e998a295130ccb33c294628629962441829da6e266578b30b71364dc588b32e42a432c8d17226c5b8ad0cb26e5989998a669b61b60af32ca11224e4a58b31762c45c8c335ce5)))))))))),
(br 112
(br 102
(k 8 27 0x30a0558c31a62946f8b199653a8e9a80d34d547196538af4fcb795b0da2725d826cc511e37c5586296e4ecb789d26a51c6a87b12a4085ba6609d4d4b386f8b751ca99522c42549a82649b06e5642825649351c1cd8b10e58c28e4490a1a55704397755d5b0b74cc26a5e4770934c44d4c92d25643043b88313a126548c916ea09262a4b98852c654c248bb10613a3988707b1644d9591323245b0305410e6194aa926664c496919220cab8d2b2819c7112e20c5495b26e354a10992d6294c0989152324ac8339aa9d8608b726e5642c88126a4ecaf33c26a678cb10e5545d9b22622dc504af0b715e998a0ab226258c9f933186a386f8b74dc55d530af097594a28df18a33d3b36c7186281acaf584a984387b274aa86d1c62acd113516e3ace5)
(k 9 31 0x1b630c9d95e1b630d3d0fe16e36c6191e15334c718b71b630c9f0608b729a4c44fccb1c630c6d97aa382f4cb29c36469a6a0d32dc6594328e2ca16510a51435926a089b8ae27a09ea08ee27a4b947162608a384a8d2087324aa99112e534508f654c4f8af9354f44f55711a36c5896729e2ae9d9b267855cc11a65f82cc4e49b89f32cd910a4cc26e6c8cf2ec54833cac9762ccc13b430c304ed1d62bc6d9351421865b93b1b27282d22e46499e30c4598215326e5d89ba62172588c12ca30ca888b15e284e50588ed4e53b35c4d45e8349721b24d42dc930b721c5793d33c19e64864a7e4c4a393b1b2a08b116613e2c45b8cf34c2bc15e67a8257c5b93517a5d8649ae1664d4db0850588eb55c9515e5945485c9332ec25c22c891262dc7597a2be5982cd3336cbf37c29a579466085797e4ec3187717222c4a95315227c5393f26a2cc588b717a32c678df1ae324e706c89f2743f88b0659b29c86584e4d92ec678b31941b22944493f13a5d891124518570d938c5788105793d32c418930fe25ca28b12ba07725cbb16638c13e659da39c224cf1392b65f8d930430c50c7b16e0bb27497112304e50594af27e23428d374e4a094516215e4b8bb1c615e618c11da7598a16e172728988b9176534d917e37c2ec6f9ae27a38c988b31be18a5f8c330429a9a8b3182698db2d414323c5787f13e4fc9b95b14a1ecb08c33945e85da7232c08b2bcb90af0dabb94127a2da2f4ad8b94c4df05d8db14a35c9b95e6787298a176769a20cf34c4a87f0d322c4b8698b50fe5493f13a4f41664f4cf136514a08d319652c588e736417a6c89716a438698cb16e2c4eb13b1722d4688bd2d226a988eb3941b44b88b0aa244bf3542d439c578b50b33145c86297e17676895304e9))
(br 118
(br 108
(k 8 18 0x658d117637c598c70b72ec3993516621d41294a11a23046f8a719e9d8304598c704ba7658caf9652eca52ac4ec1763053b5054f032ca08ab5549b90e5a8af8ab1be4d47484ba72272539491751822c4c70cb33c3a49ca762d4b90ab2acab11ca106a942458830412cc1aa9d8cf1062cc5114f2b62cd391dc5996704b53c12d432664f467aa20ca2cc558a71c40b2679960a122c24c5082d8a22cc50c6a8b72aa4582d85d1c53b09f32c7d0c189314e3555113d0d5525410d516a194711394d4639722ec1f4a09625f82fc930931944f89d8f61d254c9d93d0de1ecc117717e598c705e8e60940e64a9661324884d8b13044b83d8b30ec11e129432be5e4748a1a9254c1d94a24cab0bf0d2679a60f612e558558b32fc274398d51561125396e0972dc26c9d02c96e558b324c2fc5587d09d0499563984b9364fcb754c355471532861c46099e648e7)
(br 96
(k 8 15 0x71a762e41760f2a094a2aa5a8b933c09da8a4d49b17b2662d4e333cc90c90cf14e20c9b8b51669d9d219e628509a237c0ee428bd4f4208c71ecaf8aa9b70b595515d3d2a65585294f0a7abe558a728c5f4b10468854f4528b113e6282e64dd3b174348a113d2f42f4a333c4ec3b89e89eaf2ab85d84f8ab55d371796042ae9e94126e31c5b3a4d30a30a32b2718a184184b9c643857d3928ccb1551c6588a72762666993502e8b534c4f9511166486598a7389d812e349760bba765da8a9b834a7a2e4db)
(k 9 25 0x1465c8489ce35c618cc9512a635c5b9430ab2ec659623545246a9d26382cccb29207932d45282584ba95729e51c9a8a085a9ce19239c509412ac638cf28a52452c73a6a24c618a58951814d43d94527a32d53534284a09d20cb296a689115319e31c6187b27aad8549662fd390a096915655a92284b52c2c58812b64e46594513d29a5e9121ae244254ab28a1a42a4e72d6598224518e92ac6593d26a1ec5eaa60952f45f8bb29463a860c9534ab16a29aa49612ae4e49a8a7196314619120f2534649571964b830c4a97a32c4788129416aa68c933c4f4b316f3a45fa7629a32ca185453b0cf52c1565e94b0f62ec638c550c4f4a59963c8a682f5435049e94b3225445d85b45a8c32244793516657d712c616a4c8a92aa2969c92a2765f85a9d29b87393716a13e648a68bb14d3a4a50e925c11e5e88b0c32d4534c917e2ec23c970648f63285e94aad8a68a519225c534529453a42f45d85f13e2d4a19020e930c2d45728a2865e912b482822fd390fa2d84b27617e748bb136324cf08b31c4ec739669989c85389728e17e7489b8e9614a9874ab630c650e92ac25c56cc317a448528c31262aca29021372ac6187131cb134c34c5b8c30e909b324698bb1ae31c61ae614536c748d719230d6504d9924cc558e31d217e6d8bb18e35c31cc3166ab85b8c517e2945193926e2ec748e32662ac314db16631c34cd7186a482c4c516e1766d8629ae2ac5a8c31669d89e87d1925c86b8c90b334c34c284c32ac30cb12f4df0c734419e2ac5a89313b56c2d55314626ea18499ae6586b9622a49989d8a53449c82acb12e25444d96d17a31c689722cc13717cd119e2dc5c8b09be166224cb30ce5)))
(br 116
(br 100
(k 7 17 0x13aa4aa255c9915e4fc4586350c468a8a6a15e4089fae218658a9e0774d45794e1b65a98e5044d85788d0cf5045045516b544a785793f0aa5a8438a717a4d8579866082cc9b15e31c71863a86668588bd1b6758d10204eb2bc54c9896f22c4289d2aa1bc5a8e714e4d4c5)
(br 92
(k 7 21 0xd70bf1ae638739b209f98e3194f1d6335430cf1b21824b9750d554427cc70c729c33c990c73ac2f48b23429e678d919a1aa5d8eb0d538c7393619e2fc458bb1c629e33cc71ae5486389f1aa24c6c8e71b65a86b89a9ce35426c9dace234a897b1331dc4ba825c41022daf20c26099e0d529d471162c435c4b92a162638498bf19e5d8e50c7364d3)
(br 109
(k 5 9 0x2346c8972bc6386094a18e5f89b8bd11a7587593618e364c5)
(br 83
(k 8 21 0xeb3ac4b85d9a21bc4188d27630cd516a3049a855c758b53449d8ab2627286a9c626a4ec6182297a2bc759ae15e394ac8c114a4dc5a899a6a344c50bd364738bf0bb52c9995e2fcb39531b24f44589f276344a78c10c1132182244a51aa2bc7598a394182999ce35c53444868926234b534c2ac34cd516a2fc7585ac408e52926a86a8ba1aaac8a6a6a578a993b30c2bcd703094d262204d31b2a398e0c317e31cc109711a57881040a66102609a6344cf)
(br 74
(k 7 22 0xc233c2866793653c9b9310a62cc348a9504cd0b11ca2cc738bb304718599b20de33cd70610de4d4598d731c2ec334af1562342bcbd0cd39c6b9321ae2ec5e8cd22c3ac6b9a211e1262649a88d2bca789aa6e27c728e71a23046b8b10d71ce639a61591662649a98e394304728e733c688579aa618598a4932166a1859a6e4d450cd718638cb5)
(br 65
(k 7 23 0x6c9312821bc3b88711e2bcc516a3344dcc30cd33c738c706998a3342bccf09f19e594ac98e18a09d4ccc71ca3ac738cf264394a550c5288733c4d93328e534a08ab1864c4458c11b219e182619ce314688989ca5881a53115e4d4698bbaa651ca08e70af282678679864dc588d1354394394d11aa33c738498729a23544099a30cb31331d6152668d31621a6304c50b133cbf0eb1b25e8738bd17e394608d519e344e3)
(br 155
(k 9 22 0x2942eccd06c9aa33ca186086c9aa3b8b134c7584f8e509f354c30d339c0fe9f93514633c588eb35c4d4e30c514a30c6b96609d3041fccd13514a698c31aa27c588b30d33145e8e71ae38cbf0bb0b55cc6186786c90e25c9f8bd1ac1b2358de0fe25c6785e0d64f8699ce14c3945d8d919a19e2c46a89f1ca314d31d639c770cf18a2f4618e723c4cc6695b1ce30c698d513e2c4628bd2fc13a2b85109f104368bf1d66b8354d90d133421cc519e2fc618d72cc394e305c1766a8c118a1ca2d42cc8f1aa1dccd1c62942d4729a61aa758629861a673828c4789d986698bb0d3334334b31ce6789a8b119e3acd705d8a916269935186354598ad933314738d71c65f8760cd2ec628d90cd2cc618bd1ca16a394d11ce38c06925c589a6334438bf16626a3346996a176758e71c6176619aa09f344759ae2682be5f8bb186608e51aa13e50ccd1c61492fc718c3314354b505999a6c8618bf3ac738588d11d66b8999261d43d88114a30c51849976678668bf27c1dd432b619e588e529a25c3587291e39c25c678e717e394d534c5f)
(br 164
(k 9 21 0x5a9a6304688c506996216a9a98e2822c4eb17614f2b239ca693b26ccf0d319e2c4bf0cd1763ac9a85799e31d430b515e1a66393511a15e67863a6218e5589f97e2c42d4d11ce6a81024f99a314638cf0b535498862956294314bf1ce598628b51aa394689c618e34c678d135c1a6578e50cd31c2c4e717618234cbf1a217e53ccf0af0751b2638759761a65f85d9362c4689aa1b21262accd14a15e2d4c517e18a2d4e70d5344679661822845594127a4d4728bf19e354528d138c31c688cf26a6b8525995e62945266304334e71d62345493504c99a534a382348117e2cce71564d4c717618e2fcd3162394334638e73640bb2bcd302d47f2bcc70d31dc7186396618e5f8b1354354d10d31a26b89a0af1a62c42c4e731c1a6628d91ca3449b0813ac504bb0999431593349b1ce6785785a976564a993528e4ec4eccf1412ac2ec69a62344588e7354314608990c5504334b52762c45d94305a99a31cd90b539c688cf2cc122598d30cd31c9d8579aa2c453ccf1ce5f8998af04698e5a8d51ca344559c6132344d717c2bc344eb1ae2fcbd)
(br 173
(k 9 21 0x31cd30af2ec25c639d66a83599a14c51c6685797618e618c50c5364728b117a4785e9ce1ce334b301263193f2b227c2aa861fc5999a2a4304e71a62f4bf0639ce354689c61822f4598c71d66b830c3345793533c758729a6131334e726c30cc71766986995e27c3785d99a1d6468ab1ce3142bcc31a215e3946699e6a8478bb1863586794126231c7588718618e7396219a27c688cf1ce598638639ce4c4e30c715239c718c31a65f8608bf166182758c735c3b0cf1ce3542ccd917e35c7393b26a4d8669662f45f8e31aa35c6386091a1ce6c8de14731c57ccf1ca2f4354608d9234504718d72622fd431414d47d0e517e334718578cd33c31cd91ae998638e51d617631c9989311e3944d99a38c3946699e19a738b30eb2f42ec639b235c990cf1ca1d66a8bf30c13e578558bf11a50cb31c608d31c718cd39c2f4eb0e530cc50eb19e38c6b9a20bb2bc6c8cd2ae2c46389717e4ec4f94f1ce35c688e534c5f)
(k 9 24 0xaf34caf88718627c498ab1ce176364498af14730c558e714115e39c698cf1564ec61846d187596b2a62aca393b19ee98de30cac963282266698ab0bb25c0ed5f09751c0964b86f1a62ac232a64ed8b0eb0c534c558e71864d8688759aa15e354d31ce33c23c7594b0ee4d4266a6823cd34d43b31d4f14719e4fc698d51a2394b103f9aa1869d88f0cd33c4d8509a6364498ab176358628e51b233c63a861863946c8cf1ce5e86686699e2ae628e72fc13a4f95311251c498ab99e344a18bd35c25c4f8c518e4ec678af0c735c5f8e72cc2662865a98e354688d7156718a78c51a23ac4d4d31865544fd310d31862acaa8772626389a9ce19ac586289a9a639463a861ce5f81ac4e89b65cc193506b31431c9d8bf1fcb7831caf1ce99947126364728d13540b51d46198e344d70c71827186c8eb1ce35cbd0d309d9ce5f8cd1b22cc989431710e708d2bcc503b98e4cc890d318e4e8930c7364d514f394354d11350b5344309710d54fca18688d654c598931126b8638c11a2718728eb1b22ecbd1356d))))))))))
(br 114
(br 106
(k 7 16 0x1226d9721725d85da6a28436cd91521562625b8d714a0425742bcb513b5ac528bb2e45385baaa29a4d457a6e71848ab25b92216e3c8694cc1cd531370912ac67906266448458a729e54c5b9522966d821caf38c2445292614b24425ca92d42dcd932c758284af1722d49b8529963acd1)
(k 9 28 0x9886242acb508a16a3d92206d0f6558d92ee264469365b99631c608d114a2c45e81bcab38c6784c420ca128a6d8912663645a814a9d9b627c6798226a2ac2ad3329a2646794532c0de7198e2765883d8e31b65e8599a29b8234911a20fa6c9332dca18bb27a4dc608df16627cb518a032c5085a23c9996a234870e62accf14a26e588bd0d90c118e2f4998df4ec629c6aa84ecdb13338c5b85996a2f4638c51b20cf14aac9a2578578a905baee2044e95b0a54fc639390c758c679a226a608998b336c28aab8af2b24c4c50a38be05cd335745f26e5544cd7d048afaa2a7e00cc6b4fcbc9555f58f0aea7ea884c91627e14e1bc330a311a272438c117c14a2a459a662782cc91152a88b511615216c4dc998790ca488a31563045a8ee156304a885f08d2cc7f53c4cc4cd3f0f65b85599e14b31a4c4a2a662a69b854ac211a264b517110c2cd350de57996145122658c11b65e9862860e62ccbd06f926718718b11565d85898227c5a863c4f8bd9352ce2b9533049f9492be26e2ec658b51564c9861966783c86098624ca48b1344d704d4c517a534a39372a2524578b727224c51a8633c6389c8b34cc24c166488be0fc27e5a840922a18c705988929a0aa55a9e4fd330811bc4cc7f1334dc2044c89b9862be4689987606f1321ed330be0dc5187f15ca909a8b52664dc8731e30c558a52de1bcc10b312e679961469d8a1060a6231c67962272314658529862ac2f53718e51c9d8b736ce709a982186598a513235c2ccd1048aee0a23d8599860f62e8489022eead8a6a8627e156619323045093b0c516e30cdb069594528d11ae0a21e430ca91327399638ccd1d61d62ec31c5e986304668df1b20b7534528b298668824c9f85f0c127cc31561564c87f16a4c4588bd35c3046b8df38cb9))
(br 117
(br 106
(k 8 29 0x1b2258658c717a3c8990bb254314870a58f21c8cd5ac9b9431064cc4c8cd1e4b48a911234c8114518e2bc4cc4194328a4c4448d95945d031c631e44c88929234ca50631a6af869aa6292649590bd15c35c1dc469764985d84592655c508bd2ac31421c27e21859266ac9a261815e3198a30ca98952ee29a54ca91333646396e2c46343153315e50c9f85486998a3649995f52c24d772622f42ec9993134458a8e15f2865d8af9b22c42f25798a18a638639562f54102bc8730c6b8a593f2925b8951962f46c8358af31c668b14ec14532d3317a4c4638b11b24f86595126617a31d6d065aa64d8a909f04fc934cc4e95231c6c96e16e538b5286292618ab4f418c3155313a50c4189312a27c999491622f4e7)
(br 104
(k 8 30 0x1ad4717736c52d37035a865293110638cac8c318e324af29e1752965e95911a24c51cd3176324558c31fc0ca5e90e17a36c559311774e4c797f0bd57caa85f2de4fcb394f28e3156101dcdb2863597a2844195e17a439551c617a36cac9414dc558c32de4ec9983ba7e0fc2f94f18aab88f06127c38c649592824dc10a50c988d32f46d8c32bc47a7a05e94a5794f05e4cc988c31c6564a194e0854f4ac88f304a68b50930af2044c88711e29ca78488baa62324594b92f42ac8d0af14eac82d4ab38c2e49f13316a4c53d1b66f8cd)
(k 9 33 0xbf0634e4bd2622725588d2a617a6c94116a26e6f9412ee234b7931314214811525949989517a51c25cab3245894d0df4ec9e8bb18231c4f82b2584972ce2c4b6a8a2bcbc9312923049e94318e3245b89f34c6182960eea094d1865b98a668648b119a5c86c82fcd90593344a89328e1b29ea7e2ec22c4a9623245782c49d93315e2a49ea8e2e4c704c92a01c54513f51c9f30a21c7f4f44ec2c49f8974f55504589909518435a762c4c717614627c4d8a929c2a45145555f2d62ba554a08b951c9f12a21c932f4cb019249849a765945791611a4087731498853d510c556c3154713a29c9f89518e558992861830ee066a922c879192b188d3144a96e4f41723246988914a2ad3f2be4eca985ca624f89f827d5734c504bb1570cb272af93b4f42ed4309923454c9b139314b135c17a5f84f8b531c5b8931722ec2dc5a94d0f624c4393d2824ec538bb2ae53ca393717a6c8c10a58bf28e31cbd15e29cb28b712a6581264e96e2bc9d8bb18e2fc508c935c23c22cd70bd2ec4b89c94616e6398a71816d4cc155164a391653c61aa250ccb1925144a8cd1ae58834c9f19a53832d332622d46495214651ca08971922964d89f1564c46085294e2c4bd0a494135c6f8bd3142a662899962112418a895216e648af1a630cc739c50c2954d28a4dc3245e8b131c0ea5f96e14a668649be13914128c469312b25e8a1a8e1e4448a92a65342bcc917230c5f8b739cdb)))
(br 115
(k 9 26 0x5353f0b71b62a5391564ec6284dcbd1b65b455a664c45a8b308d0af11a4585996e15c6d8c2524358552de2bc4f8e319e4d93303a8de5485b96a64822cc92c427e628bf2de1fc998db1c62c454996010a4491e2bcc927e33c3fa9a17a588b730cc728615f564c70c95342c53f30c9c89713e29c23c618974d4578bf0bd13a544a485e94e5186195635c32429c9b92a10e2ac1d89993a4f89f89f2865885893330c639960870f23f8479921c432c9a9522fc578ac8649161529986f31c4cd4338c5a816c4590e38c5f95d15e10e2fcc71ae628a88b10c72a4a186598a2d45389326a30d313045c84f82966092627d352a22a22a2152a38ea06151d710c71acc90932d42d45c99e19e0c2649472ce1d44ec9995331cb304a83c8952254d0ab50c224a18ea304548254891311e4296bcad22a25e46d1415ec4c58d091514544a30c11415ec4f8890d62e44d1310815045c8c20fe28c1fd4112e26e308a91d55d0a31725140ae5195f1d448a720a92de1f5672a65d4ac86092a1ac2554714d224c70972720649429c9466797a69800a11c58d3336c468890c32c4508b72765993718e4e4518cf07f0c72c4a994b2665e8618bd17e5c85aa621625585c44a844ab254c5197a699be1521a65785992e1a6ae8698cf18a284588af1e417a6993318a24c558a116232c6d87952c32d510af152a28254d32442bc8b27e274d51351561822e4c91aa182658608c9196142d68608b91aa32c558992544d464aba0c14d47704f8b94d481135182a9825c32c649822445ca6aa486083053534c24cb08b926a3543f99614e6486593a19232cc32a5330a093a30c2a4c1314314608c91860fe659621522c46198e28634c4984d53914629c699922e46199e38ccd)
(br 106
(k 5 20 0x33cb73645c8a515e5445d89129e3349d95926236ca28bf18631c698d7)
(br 111
(k 9 29 0x17a0872e4e30489162ac538989621ac418718de5c8a38aa9622622c4b92d64382a25c9564c5390b94cc2ad490b928c21c9b926156598a90bc97269838c912dcbd19a2ec5a97e052cb92ae59ca397a4f43aaba4fc4e8c71762d4a093b0bf2c4679860558bb4c49d88754ca18b306b15e2f24ec9f848ad60962f2a9a625584c4ab09243849a8e2dce313f30c668b535c30c5e8a993531c17a5f863a7a4cd492820b930cb10b134c4d8cf32425c5149f8da224504a526e614ac93d2a25240290a2339751371dcab8972cc9c82ca9d9632ccac9391e4cd034a7e264be8a52a22744fc3989f14aa285108f17ca99370da5dd35028223c27ea08e69a92e2c2504a51022b6027d674d4ac94914e4ba7ea28a2912648ab26e54c588b34cc294a28934c41024296e10a21cc7050d5f3249b931112678bb18611226a4388b2665f94736c29c5b8c918e0225552725597e5e89b14a3349b94113e10e17e2345ba6a284668639926d86da8e1929d85e96633c08b296a88911352ea98895146584bd26e2c4529726c81262fc57a7e15e518a09360c250427ca129416e2f8a55c42942753f2b622426c8f25cc916216e598bb069145294292a099a50c4c8ab96228aac858a76136334a11926d8368a10a128cd705dcbd0c904597abb89b166529411629b8d734c64c5a8db0bda7e13a9c96517c2b236d650812d464ab6166166b089fa8a1662895b162d082845f192bb98609b3245a8a915b2bc36cb318634ccf3144fc2ec1d4b718e2824e4668b5204504b10ab16a498a194f1624f8334ac8d72ac5d9329881e42dcd31421a60da6b9564d5310a22bcbd1b60b735c638292989565a8b138c504204538d318e9f82bc5f0fa34caf94b0a64e89986295e3699213e2345b89a9621a65e80ee2895322cc92e4146648870af26c5c8ab33cd1)
(k 8 26 0x36c22c244bf2f49b8cf1423144faa219c3d826d413149b82fc9baa261cb913a1729f8cf04d98a4fd330b927e2846f14e9d85c95e1b65a85a89e95e2e4519a227619e9980aa39a7e4dc6f13355c5348b1a22d42f4b7324c7021c3e95f2862bd372b2528c528e24c146628a719218a63863a7e5f86397a2c42fcdb16a09aa8253c4a9921925a9550a126c5799e1b65c9824c42d45e8a129e27c2dcc918a4ec1373044fa7625cc727a0ea57c52c2645e9225b86098a1cc4389f8c53246393516a5f9b2718649ae334618d3)))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro c p hlo hhi q1 q2 hs e1 e2 hr hb
  have h1 : 66 ≤ p := hlo
  have h2 : p ≤ 86 := hhi
  have hc : p = 66 ∨ p = 67 ∨ p = 68 ∨ p = 69 ∨ p = 70 ∨ p = 71 ∨ p = 72 ∨ p = 73 ∨ p = 74 ∨ p = 75 ∨ p = 76 ∨ p = 77 ∨ p = 78 ∨ p = 79 ∨ p = 80 ∨ p = 81 ∨ p = 82 ∨ p = 83 ∨ p = 84 ∨ p = 85 ∨ p = 86 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 66) [(66, true), (171, false), (110, false), (127, false)] closed.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 67) [(67, true), (170, false), (110, false), (127, false)] closed.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 68) [(68, true), (169, false), (110, false), (127, false)] closed.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 69) [(69, true), (168, false), (110, false), (127, false)] closed.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 70) [(70, true), (167, false), (110, false), (127, false)] closed.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 71) [(71, true), (166, false), (110, false), (127, false)] closed.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 72) [(72, true), (165, false), (110, false), (127, false)] closed.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 73) [(73, true), (164, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 74) [(74, true), (163, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 75) [(75, true), (162, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 76) [(76, true), (161, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 77) [(77, true), (160, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 78) [(78, true), (159, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 79) [(79, true), (158, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 80) [(80, true), (157, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 81) [(81, true), (156, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 82) [(82, true), (155, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 83) [(83, true), (154, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 84) [(84, true), (153, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 85) [(85, true), (152, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 86) [(86, true), (151, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2.result
