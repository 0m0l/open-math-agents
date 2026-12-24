import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1`: cells 110 and 127 are blue and the
innermost unequal reflection pair is p in [0, 21]. The pairs inside p are folded.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1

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
    ClosedState 1 238 (0x0, 0x80004000000000000000000000000000) ∧
    ClosedState 2 238 (0x2, 0x100000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 3 238 (0x4, 0x80000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 4 238 (0x8, 0x40000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 5 238 (0x10, 0x20000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 6 238 (0x20, 0x10000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 7 238 (0x40, 0x8000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 8 238 (0x80, 0x4000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 9 238 (0x100, 0x2000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 10 238 (0x200, 0x1000000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 11 238 (0x400, 0x800000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 12 238 (0x800, 0x400000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 13 238 (0x1000, 0x200000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 14 238 (0x2000, 0x100000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 15 238 (0x4000, 0x80000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 16 238 (0x8000, 0x40000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 17 238 (0x10000, 0x20000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 18 238 (0x20000, 0x10000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 19 238 (0x40000, 0x8000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 20 238 (0x80000, 0x4000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 21 238 (0x100000, 0x2000000000000000000000080004000000000000000000000000000) ∧
    ClosedState 22 238 (0x200000, 0x1000000000000000000000080004000000000000000000000000000) :=
  ⟨(br 118
(br 113
(k 8 25 0xa10bf32c428af13629c2fca30cb27c498751062cc1e45a86713a2bc5297a2dcdf0a117a39c3b8550e628c4c88b1b633c579522b4628c90d10a13247387b18a2b425cdb0c51d439c5694e14e3245b8a515a39c628991b64385b9621425987394615a36cb91be608ca2945088d19e18a5f89715214a6084f8b21463a8730a12444789b09f29c4a8ab0609ce33c6289513e22c5599212a4483044d9462c45296a12657862966698304d31be26c214c30c92fc5989f15e32c568c52ec182438a516622c388810912e44e88511233c20ca314e0a3304458a504233c3287314e2744d95a1724c84c96a24c32c408a32fc244c3176344c7)
(br 106
(k 8 38 0x284408850d627c588830ee1ecd911a37c478a512239c57895093344344c118e608bf0361541985d11a1dc3785b9922044588714a1ec3f89f1721b25786d10a2a44a8ad11e2d46f8c71ce4d86489329c3645f8b933c628083334a12bc548d918e2d42d4a712a1f4568b11362e44f8c514a33ce90911be27c3788f10a254448579922fc37c930b725c28457895274588509ce1626285796a31c2bcd10af3a4679561222dc6f8cd15a6d86c8b90579426689d1123045b86c8cd15e2e4428e7112158990c92b46285f99e2341045c8c919e234930cd17e6384e9b6192558628b91526f96609b3942fcd91261e4588e70891b25a86895e33c598728931062bc3e87909626c6d8b11665086787d16628445972314cb0a91662845b87d17e2543988b14a29c4483d8750d220c4689514a2a44e83d95e1e42f86f13e6684b19e2b4638ab1d219a6d8b9196344c3)
(br 103
(k 8 34 0x4b9763a439c5487d16c5e8db0bd1524d8214a91763a4248f61dc3a48714e1acd30ad1d2398518bb2cc34c3489b0be1cc378630a22fc4486b1262ec749922b4d31ce1746b8970960ac468670f623c428a309218c358db16a3f81a4d3314558214a918a458698da32c7089d1722dc4c83e8db14a142558cb1d21425d8698be1767085091a1d22ec278c51321f4708ab1962f4850a50ca1b42986b13e32c378631123a42b4b91c22ac9b0a11725385096e1b65a85e8b70b7284c90cb28cc112a186136658508ab16a224c1132314649ca1522f4428951ce2d45d8831322dc558e131c2b41ccb31c21ac4086498222c1bccb1061925b8649561962b49501c9965c8284ad0ab2dc9307512e5d8a3043982284398cb17e2e45d96a39cd9)
(br 99
(k 8 30 0x17e21c274e90d93344886c8a92bc2bc488cb2244d8578d72942bcb70d90b13a4970cb2f46088b06a11c398af03e3043b88f0d62f4cb12e2fc528891ae1bc668bb1362a4b506c96e3a46586c97e2ec6b92617e3946f8b316e2bc4d8990af3045e8609b21f45a95613a29c5789b1022d4528931ca224468cd1526181b4cb0588890e62a43e8992346b8bf1662b4670d728c32caf0cd25c37c8b18212635cb508d26c2fce51862f4b90e914a1b43b8571522f45386b0de2bc4389304930c558748be1262042f89b1822ac5296a1d25f8659160cb21c2388915a0e24980b14a30c5485f17a29cb11ca698438bd0c114a6589116215a1ec5e9861824084e8670ea30c408a924c2a4b30ab2ec4d8bf19a738658d90ab2bc2eccd0e2196738358bf24c4785190a15e1bc4288f12639c9d06c97e2c86915217e32cb909b304618d715a688e1)
(br 96
(k 9 29 0x5f1c2598ad0bd3a45186694213e6c89d0e518c2846c8ee0ae378409d22ccaf1c21c42a89d11e1bc728ad1b20ee4f90a3442bc6c8e519a21c688b913e5384b88714e2745e8a109f3647286f0fa344ab0d10ee29c990d129415e598870ba2b4538a911e2944c8a11ca2ac458a31a2628b10cd0ee15e628669a21c2568e506918a3444192e1c2558a309b3642645594e1565885787b13e6497611627c5186f0a22a43b89d1763145288715a2c4649ce05608a4d85f1321b43c8751422ac2acd11520e526c6488906623c588bb0ee27cd90bb2743244d8970d61427289f1521a25787713a314731ce142344a50771a239c668c522c1664d8c51924685e8e71b2394549461922f4418af0c628c598c51527096e0c52bc4f8ab1b25a84884f9721145788d14a2cc3e84f9c20f2168529ca13e688738450a22cc578970fa2d4468c51b23447294613e384344af2ec394bd09f1ca39c6895a122122528e112e2ac6f0e514a5082ace51164d8438c514a2d4368bd11a5899610e20c2949f1d2144668bd09f3242acb50ab1ac1cc810b523427cb10d913e2f45088f224156158bb26411e4f8972a42346685f28c10e39c4085627c748890d22c43f885146538628e70b62145a8c91d229c17c9f0972a4ad0ad0ea3143588514e598508e90a527c2d48914e2ac9b34c25c398d115a1c4748890a52e45482d98a12e0f6578ea15e1d2508ab22c27c578fe12e598529061723782943295e668579461541dc4b9a6162294578832f42bc6884c94a5b8668a11122cc5e8d313e32c5690a6d8df)
(br 92
(k 7 25 0xa31c2122166508c51d2324df0e524c284498570e229c5a8790a32fc6b85195e2c4cd0cd36c142598c904e1a4318891621dc528ab186384578e526c2bc669a20c924c6f95a4889d14622c1a8af0aa1dc5f8b114a13e628508b313a2ac578fe36c748d70df2d43a8991a224c5689b32c08712e2fc8d32c668e114229c284b309f28c5e8458cb0752fc729561565a8598a724c2ac459a26c8668334a32bce7)
(br 89
(k 8 25 0x13e284469a613a6b86d0d730c2e88715e186728509262dc5385e9b61ca35ca904c9a636c4b97615236cbf09315e2f4488a71422eccd06713e2344e8b70ae29c4c88b18635c659d217a142699561b617a2bc658bb1b63345f9a63a428ca90cd23c5b8ab3141bc478710ae20c5f87d0e63145588713e2f45489916e2b46b85e8a134c729921227086484d88b2b45589517a23c2a4e11462444e8530d232c1fca504c95a698499763a413a338bf1766689f36415a648db1422144e8d70fa29c5b8c317e32c5589318a2ece7)
(br 85
(k 8 37 0x132234b510a254329ae2bcd30fa14453828cc53a434c7f0d322c3147b0d325c2c4c3136164488629b61121c43b88714e3a46d97a1a6528751422745d8830b11861ae1d4cb16a36c4c8bb14a3a4df06f8cb2c4bf16e32435c2845b8110561dc4b87d0fe28c4988f18a658c9394324e10951c221c228a712626c588b712e22c5084d97a34c29c4d99212a3245e89f1465a84a9766c87083c9222741e8af17614c618d71922043e8c513e29cd10a30d332c3e8a716e1ec4188b17e30c508d118a2c4e7)
(br 78
(k 8 22 0x658d10b137c284d915a1be6b8618e51b2384c90c32d43945f8c9186294458911522bcbb1b60a3344318d90f22fc648a10fa2544799a19a14a5d8d93a42ec394c31a2176658618fe1a25185f9321925a85d9221be32c8b0b52bc2dc688cb16a14c5e88f0f6254488a5364146728d9384748438bb12623c6189115235ccd17c791862fc2286d0de29c3f8ad1b62d4518b70db37c6585b0a31967285a9b215e364729a2448658569be36c6685a8bb3a428421cbf11a2c45e8a73646892e146738d3)
(br 71
(k 8 26 0xc324c5e85513e3347b162394548d90fa36c388e116a34416a6983d99a2a45e8c30962c4e90bd16a30c589961b215e6696e1be324728cd1b61bcc507b0fa36c6885318a2dc9915a1ae2b45b8d90af16a30c629961a6364749be13237cdb2942d4668c328c2b4518cd39c192698b71ca1426f8699ce1d22eccd0c917a2c4810cb31415e668d336c6892e1b62bc658b10d330c334e90669a63d8358c327c2bc749921a6538519ce1924b83d95a19a708659ca196394c51a21962f4d90cd1d236c6286d0a202c528e114218c3a899196344568d92dc89)
(br 64
(k 8 24 0xa1176162518729961ca3346d8ce3d87d12632cd700e1246d8df2b43946b84717e3683647b1464a86b9d217a5386f8af0fa22c338e514e384c30ec278551222fc5e89912a224568e91ae18cc909314e3a86f8c91b65a83d8cb0cb2b45e8cd1461dc4a8070c60f64d87516a3783d85799635c5f9a215e37cc50f221c394618729a237c18cd71c236c668a91b23147494a1a618a294cd19629c728e10e1364438578e5344394d70ad1e41d25298615a648b527c35c32cad18636c4a8bf13e3446486d14e2bc628b10a3334e70a90e13345e88b1962d4648df1ca1a6126648bb17e3846c86328437c699b6196628659ce34497)
(k 9 27 0x6d0cb1d2618578d91c24985e93636c518659320f25b8668e91b217a698b71be3186988a19a3946c95239c32c234b7344628508729261965b8194d92fc468bb1621be2ec3e98a1266b8628b127c2c45e8d728c2c4db0bb17a748e70bf1623a4cd0c515a244658d70fe28c5085b9ca364e10e91b2548d125c32c24c4b8ad1cc668e118a27c6d8a917626425ce716230cb50b71ae16e658658f61c432c890d921c5485b9a21ae37ccd0b730c394618d9244364588c30d9186334bb0bb10a3e8689321ae548de196344618a91b25e8508c32d43346897e0b137cc52b45f8331761b42685307227c1fc4f80d0a612cb10bf2641e49115e1ac2fccd10e3945a8d915230cd308d07f1966988915e1dc314bf0de27c3d89b16e30c688698bb16e2bccd089196364749be1be334d70509a63446689b1b25e810e25c4934c4f8d719a1dc378410f63443e9620af334e11941865787d0c62fc4c83b0cd1e4498579be6d8244cb0a1364668d30fe196334df09513e21c6d8d118c34c6d8b73a42d4e109b00d32c6195a1be3345a85316e4c8728db1d25f8748d92a42fc568df1b62a4578e51c25d8c51cc1965a9ce52822ca10b512e4d8398f60e6538e50ae12e4881d0da1246b8d317a314388951323843a8669d2344548c31622ecc9))))))))))))
(br 117
(br 112
(k 8 32 0xd51e43587310222c4888509f32c548b11a6324254c11321925a82acd51c62c4ad14a1566686591e28c3245685e9aa6f86689f1be4484a8b119223c6f8c11fc1aa6c98619a37cbb09b17638c5099e182364328c30f628c648ad16a2f4b90d318632c4e8b110a33c528a116637caf0d3186176678cd19224c508b313e37c24cd516a5b8668cb0721ac1b87111e28c5088115e2b4718bb13637c2c4bd16616e5a8c92fc33c6a8b10852fc3884b97a274418ab0ab2d46c85b94617e5d84e95e2e46185b8a311e38c6a99a538378a716612c4485d172154528bd13a2046a85389307714a578a10be2445996e16625c2bcad20c0d21bcb70b33544192a15e24c3f9820a719c6099e324c5)
(br 106
(br 104
(k 6 14 0x87122598c722c4689d09120c738df0911d2538558b32f4324950c31e46083c89d0df1325e97606b314598ab10e156618a717a0be5d8c112a264af)
(k 9 35 0x5d89939c648c116e204378851160df17a4a85509222c9f0722246c8364b719a19a5e8830b7324364990492ec428df2cc1f47391e1be588648b713e35ca90b313e5a8449a616e2acc70b513a24c6c8649622044a8bb0c72a45e8d33a41d26c8df0be2bc4b89910616e498751a61ec5d88118e2a4c32543f8330da064738df18e0e2438970c711e274690ba074328a50c6364408249760ba6188908f1d23a85796e30423c4399213a2c85d8c90be5485b85497634c3e8df2442544b8af072588649ae6285e8248449263243b88f13a2bcb31022dc1e45b8468be6283b9321665a85e86295e264588d713e2d4598d33a42dc5791618a5285b8e73642c4748bb20c9b0d707f0cd294419662044a85e9ce1126086b8ea15639c9d15e18e5b85b9b20932ccc30d916235c638ab186628628d71d231c488b52a4a10578911ce408990fe2ac4f8d30e218e6488313a10c34cb10c52ec2b86d0830e92044397a1a622c930bd25430ccd0a12d435c638d32a40ee638a9086164238950be34c4e8391ae21c488ab0a20ec4d8c911e3347387f2dc274458b51422c44786711a39cd92b4166334c11062347484f96a2644d8419be1ce4087495e166698668e930c15e7498e15e1dc228811a63044e8c3314102274bd1ce2bcbb08b13e2242c8c517654831c4919a2d4548d318a48823c599ce5b94e0e71a64e8cd0b31763e82dc7913a26c548831a6568698a72f429c5492a0792dc588d30ce1365e8de12a2b4af0ad31c184244a92842f444839893254568a1152388438672d41525889513a17c6b88309d1b231c449db1a6254ad0b12bc27ca719a4585386b10e20c569860aa224508ad05b2dc7385e94e1a435c4e952166274cd12e34c648fe16a2ec5b8d30bd2a46b8338fe2bc638c31eccb))
(br 105
(k 8 29 0x14612a14e7396e16235ce91a227c2c84b06e1cc3f85313620c118991462ac5c8e31a215c7494e608478b12841a27396616e11e748a908e1ec6089f1c612c498871066786b97e30c33c508b114e26c498b31ce344638af192528478e9172304558bf12227c5784b94222442893146344ad06b95265826c689ce32417cdb0f2214398a909f30439ccf07f2e439cc70cf2fc1fc6093213e1bc678c725c0fe5699615e1424f8cf24c27c678b918e2bc599625e8678d10cf1b4508e30e21ec2e8c10fa15421cc715a15e6b8688a52f41dc28cbd1a22bc970d11c65984b8d115e2ac3188b15216c32887324c5)
(br 101
(k 9 28 0x7d1c46f83715e07d17e439421a42c46f93a1061225e93607133c570a717e4c8d919210e29ce90e923433c770bf2241c43f89b15e2ec4088d1265683e88d35c2c46c8ad30c38c748ad18635ccd0bd19e22c6f89b13230c3b8ad2e41d24e8b91c62c4648571661f46f8d711a2f4488a12a41d26c85c93e21c578750da29c144cf1523246b85c91a0ea1ac2c8bb11a35cad0bf0d64484e89302217c0a86f10e22454966284718992dc29c588df17e20c37ce30d2162548770b335c2f48d19217a4c84e8499623d85399a19a18c3a89915e2846796e11a2bc5d8a30fe24c298a91325c85881d4df2f4448b31922dc6b8bf19a4580acb119a6c85b8d710e264ad0b71523346b9d24a8518cf0df1a43886793a1624c8679861164483399a23c6b8b311a26c334e91921165b8771722b41d24e8b10921842e8b315a324278370aa1cc5c8c31466c8568931922cc6b88f1be5496a18208f18c4a84a99e264b10792ec2740a4df2cc13a5a8ee1666184489f1d45f84c96e13e2dc5a8a32e426c5a9920b11d4368370ee124288951721c46182f1062fc3d8991663245a8d712254821c8b2b4e701e48b0ce6785f12627c5c87716619e5b85f9862246b85a9ce17a6485c95e16a6c85e95a1b24687f0e917a2dc6497617a668e325c24c5c8e905d96223c6b84f17e244670b11a42f4e30ee13e244e70a11bc3a4b30bd26c2f4990b12bc5b82e4bd1ce2c43f8af1ae2ec4895a2a4c7)
(br 99
(k 8 31 0x15a589be2ac3d8531120bc3e8630ca1dc3889b1322d439cd10df33c5385e98a38c4986f9662dc19e6f97209b16a568211a238c478ab1322cc5b99215a2e4db0df35c24ce922c4886f86794215a6b8a70df24c3a48516616620c5589313e1fc4887b10a2fc4a86195a738748ad18c4d85c96e15a718498831ae38c678a71d26282e4e31ce35c6d88f1c4234228bf15626c6f89932437c569a2338568e918a33c18a7496229c6188b0ad34422ce307d2f4af)
(br 100
(k 8 21 0x16a4b8a30d7304304870db13e154ad0c12f4334bb15212e23cc51a211626ce72046b2f439cd10e72cc1ac9912e1a24486d90e15a3b8688ba1662f49f045166204448ad1064686293a0ad36c7504514a588629ae2ec6c95e0559b2568bb1623043349b0de3447397e1c63343344e9ae1ac4d8448bf2cc4b85696a1a424c4898a13a35c6291e1c61266297210a4687515e15e748bb1ce5b815e4d9a21d26d8d712217a5f8b50af2c436ca50af1a25c86b88527c22c5791e0af344628d720428c6d89f17a4984287715e2e4b70d716e2fca90c51262746d0af2ecdf)
(br 98
(k 8 22 0x15a6c87498611a6886c97a304718689ce1ce588408e909d30c6889713621c3a8ad12a294df0791a239c548cd13a38cbb0df172204528b3156116738e91b25784d8c31a4b310e1bc3888908a05c5a87b07f38c38ca315a2e4186144d917225c3d89b1c62b4a50d91d4468a115e5b84281146912e2c44187119a5185b90213629ca50ca1362f4df0e33041c6348831ce294538651862585b8558451be5189311230c318d11ec5485e8e30a520c3a8c31523b8538751623044e87716e4799e16e38c468690fa11a1e4509461462c8738930220d45195a0932047193616e2846f0b729c5a84780d19e2945d86514e1f45a8a32e424c5c8ad1ce33c9108d12221c3d92a15e2ec288870de2843a8b510226c738ab2242b4b10cf20c2043d8891622e44185d1366084189337cd7)
(br 97
(k 7 14 0x15e274678679d229c4986f9ce17e598508e91721d2528e72dc294c10b90b3146739b61722fcad09f1622346c8cf1ce264cd0a517e17e748791723044e84795a2cc3489334427424cb519e1fc6888914e2945b8c110e2ece3)
(br 96
(k 7 21 0x3a8bf13221c27cd739c598688d7142748738a316e35ca50a7166578668a524c35cad0d12a4bf14a5f8872844c9721bc5f8852bc5985c99a28c558d102b13a4f85f0fa24c234ad0459ae419b60772344e88f12a294102538af1b61ae5285d07b2a44e8ab13e3448505f2d410c548a30f21c44f86519a3a4688af2844999e37c08d214738cd15a6b88316624c6d8df2c42c44589f19a2cc6d8598ee1665088310e2b4738df2f411e588bf15a37ce3)
(br 84
(k 7 21 0x36c679d237cbf0cf2e4344930bd2b42f4a51ce1b24186d8cf1a22f8689660df2fc37ccf26c2e46c885156234288831a22ec598ad1ce47810a24ce91b26788313e0b91426797a17e4a8810d12b4598e71dc3a4568831ce37c6d8bd1fc14e2f4e90552fc32895162344598e722c092458db10637c738b30cf1e46892e17e36cb50df38c488d7)
(k 9 32 0x991be1ae7485095a0fe4f8579161b61766b8aa19e53836ccf26c3a4b31261b6739622ac5b8284751c629c4c85f1ae0bc2897e1ec4f89b1d21ac9d10625c5184c8872b43e8b109b2ec35cb31ce04d96e3a4498b135c7394a1ce4a88d36410a24c408bf0b21b22288912e0dc4c96e2b435cbb11a1662b4db1ce1ce16e5993e13e5886d8bb1663e85d88d2843a45b8339ae284738de09317e5b92a14635ca705b8a519c5989b1b61843e8e71622b4538fe38ccd0508519ce37ccf0ee20c498a716616e24c3b85d14a234598ab11626c519c62b41c64e8ab1ce2cc418b110a2344a8a30fa2b4d90d93a46d96a1b63a42bccf14626c3d86d0fe14e5d8a50e92cc37cad0ad1d2264cd0df0473a46d97e0992cc5f85794a3345a8690be2743a895126739a211a2b424c428951461943d8ab15a748bb1ce16e3a46d99a6d8d90fe1a41983512a3344688309f3a42584d12e33c3787d146224558b10af2643a4478af15624c4b8a30765384a94a1465d84f95a1c4d70a33443445d8e912a6f8578ad1be264528b10da2ec5089b14e719720579362743b86892a0fe3449716213a5c84a9420ee25c539161762fca53a419e29ce915e274508d10f61cc4a8d91062ec4b91a2d4598910428913444f8cd0fe24c18cdb0db1a42d4450bf294418468db1d4344970af2e42fc6895615e36cb30cd2c433c6697609f08a3383d10a20452891364a305f1b61b4398b1106284558971362344f8d92b426c6889514a2fc6c9c61c633c6d8718d12bc4b89d21c2b43c8970ce1fc5a8bb0be3344a8b113a7385f8678a70d22ec4d8733444e81e45f1167486d9421a24b85190e17e598b50b317e6c86d95a15a33ce70cf14639c5d86d0f2668e32641fc25c950bf1466884a8e320c4883c9563a41fca516214a5687489524c3442ac952e42aca10d115e5d8b337cbd)))))))))))
(br 116
(br 108
(k 9 30 0x1dc5f1a630c308470f639c274d50d32c45485b8da26439c6991a0ee3985b92614a2e4a70e52ac354db0b731c2dcbb0c70b61ec5c89b10621c5a8439aa3945987d1ce09b274b709d18e0c4218b717217cd71762784e8d7166344398a912229c448b725c14a5b8529aa102538738c116e4d8409761ce30cb30a514e2dc738e528434c9d1b62ac6f0d110231c264c50ae1cc234419562d434c6293a2ec6a85390e1aa4d8529ca10e35c558c718a30c4896639c7f05398a3947385d8c73543547393614e31c398e51ce2a4991a2568618619ae1aa5a8d117611a4d8638d51863686a96636c4e82943a81a274b715a11a6285b95614a728e723c1025b85b96a3943d89b13211a6a89d1ce1aa6387395618e39cb10c516a274698e515639c8f0b52b42dc728c318a2b44d89d1ce59825cb518e34c6185391614a5b8469360a2294b10b71724989935c31cdb27c29c5b8d716a184608b10d720423c9d0aa0a730c7289d1ae3c8538e21ae5c85c9b62b430c5292a1866286d88f1ca27c8d0b935430c158d513a36c5585514a314568de0459725b87b1022d46089d14623c4a89714e1546a8b120cbd09b0731321565286f2dc318950e2132638751aa15c20cbd1ce2a45083c96a2345d99a13211a628b11ae3445d8d316a3945489b14e16e35c4e8d307639468873132254a511213a34c638d71762e44889e19a2647b0b31ae37826ccd13e274589560a52744f86f1a21cc548a718e4b82f89f30c334618d716a2944891e36ccb)
(br 102
(br 101
(k 8 23 0x4b9ca09a5485b9a212c2a4394b30e24a8499361564c85f0ab27c508b517217e2dc5489716a638e117616631c5595e08a1fc388631421545a8bb1ca5e85e8bb1ca528528c715e2a44d8b5172384c50b906731c728bd1a20ec3f8991763686289b16a20c2a8af16e1644b8529ca2fc698a90fe3845d91e18a1c4308d10d11ec2585f93225c3e84f8bf17c7083895e13e25c398550e40e49b05f17e2cc528af1c20c4388a914c3944b85d0c218c4a97a152152638e705e174598c52e45d8a11a64e8e3)
(k 9 32 0x27c728d126c2c8691522d4518a51c23545e8911c618a214224bd0ab394394558fe1564c8608af1a618c508a31061b4708e524c3947b0d119c27c408d121c6a83c8a90961cc6889114228c4d86918234c9d09f2e47197e13a2f4688b512638c9719217e0af314438352340be628fe17e2bc5d14613e3784d093254448b90912944184f87b2d42d4970528b5214d106f16a5087299216a6a96613a2f4528c11a62543b83b92e1c6708c90bf1a6324568952841844e8ab09b254254470ee06c5089f0de136738c91c6578698a117e26c718c91223f84a9662d4689764b84d0360d42187113a2643c85d8ab0a2648d303e09c3f8d116a21c548910bd20c228bf0bb3845c85f98a12e4983488d0fe1dc0b825016344378a30932544489d2cc20424cb30e6114698b90c21745a8bb1b42f44e94a5b8136408b90de2542d8270f61043e883146294358e10e21cc5e92634c2742e4d31c2054648b50da1acbb1221a62fca11ce0a534ca90c539417a228069262bc708911ce5b8e323c32439c578650ea274428870821022b85692e026368649463949b03a936394d309b132354a90991ac24cbf03b13a19c6a8690d62f4b909d17e2a4a5069936264358bb1822e49f09317a1f45185b0fe2a42689d1722fcb708716e598e333c0bc4f8e70ca1dc2587b0a6144568970a1166648ab0ad3543a83d8fa20c7186297e11224c1d89108d1ec6a8c51c64c8bb16a384c7))
(br 96
(k 9 27 0x3f9c62845a86915a2e4558739a234c628688bd0e61f44887392a30c2283696a2ec30ce3172314a704b9ce588384bd26c0da314a721c26c5d8c30c61942687310a2c4488ab15a2d4c90c52cc6d82244996a16c2cc5692e1924385e94e15a318719522844d85a8fa27c24cc50831023285e8ee0e6204438771662f4951b6578708c51c636c4a85513a1ac688d314a2e48d05d1b634c578a70ad13a6499225c5a8d308e18c3d8a9146244508e314e618738ad1dc34c648ea1c6468b90751c6204468d31f41f45689d1562346f05d15a5987393e384c708b08d14e4f8550c616c228b914612e4d89d0a731c234db1660492246d8e714e5784587111a3a82d4952c429c638b31622b44685130c2845288907329c468ad0a22544d8451661b4d103a85b0721343886312e2243286b0ee2e44d88d1624289534cd70d10931a638cc518e35c578629560fa588578933845d85187914e2a4578a115a2946b8b939c31c6b8439424e8688af25c314698a514e2045d8c71562cc738d7214bf0410fa38c284c30bd10a6b85092636c30c6d05394a438618d712636c950b91ae4e8548d113629c6b97e31c35c4d8e31425784b8a914631c4596214e2941cc553240364f8711761bc5187b0ee26c4488134c2e44d8d70920ee5285f93e12a5e85f9620ee26cc30770ae3e82a4471941dc329a631c6491a6785f8a51621944487514e2cc5a8e310220c214408a530c6383e83e91a64831c752ac2acc51722f4e5)
(br 94
(k 6 21 0x5f95e30c5a8a114a32423c3f9967285d8cb27411a26ce513a314688b51cccb14a134568bf186214588d11c239c5488b25c5c8394bf2dc678db1ae20c4a8ab)
(br 86
(k 7 25 0xc713a7389f1aa25c548d70be29c5c8cf1b60c738c6a8cf1b617c3d8972bc4989b1a22942544485f2bc738852044b84117e27c24cb115622c6b85789516233c910bb2d4214c50e731c2fc6394234412e29c6b8af156248bb1a24787b0cf18e1ec358c5116354478d71a225ca934c314638cf0b330c4787913a2ac3d8a516225c5c8bb3940c31421ac8b31c4e9921422bce1)
(br 114
(k 8 24 0x5a8950c92cc6783d17616a3e8730872745188510218e5085a9622ac2d4a913e1aa38c598d119e2c45188f09727c5494a09d2d4b70b116e2d44285a9962cc4b93613631c284d519229c224cb0fa1aa5a8658c723c254b31765784289b1520b70fa6394212e6a9720fa2443c86911e14c4d88d1561426a8af13e2dc498b918e2c45997e09f21425c3f9962bc5a83e84095e6485a8c92cc196548a315e214bf0af31cc304a95638c658b714e31c3d88f0b72d431c5f8770f60be618b514e3244f95e2e4c5)
(k 9 34 0x1b64699223c4187b15618c2bc6f0af30c4f85798a124308a71c212a39c6d86b146384a91760952a45384698a4686b1121ec5986907a588578a61624c84695630c5d8738ab1f4708579b61ce3849f19c324708ea0c919e20c578c31422ece71c24586297e1426b8488538a915e508bb1561f4588579322fc628e13541426a89f16231429cab16636c6584f0a912a2c43e88717e4686a99e19e7187198635c708c91fc16e1b42dc7d19c548bb1461945f8a713e3146b88b2e40ce324578b135415e589ce22c628a90af38c39ccf1b618a5c8739761aa29c628b311a558588c935c708cb2141fc578510913541bcc30f61aa588b7176314308e110e1162c4709ce11a648950af0438e70ac7f0c20c46b8b90ea29ccb08b16235c3586118a2546a8e10fe32c8f1b62a4b50e313233c2a4bb1b612a648509461723248d0b91ec3242991608b39cb315618a18a5786311e2e45d85c97e22c5086b32c132578a909622cd50b11c63546d8990fe3245796a0af2d4d71c24e98e0b51924e8bb12611c39c5c8c922c31c7d1b6116538589861766a8588fe19c488034c723c2e4bf01949d31c6d8cf1aa35c4595228c708af25c4d8791a22941ce2c4a913611a638ab0fe1ce162578a70fe4a8831c216219e11a5388b0fa2ac1e8b112e1b43297220c6385798601a4c87f1126a8468c715e2a4bf05c99e2a45087f11625c4a8c311224c850498af31cd70ab3443849f0d10832845c8a71861e4458950d139c33cd51562641e44a97611e39ca91c2528528d111e26c578c71ae2a4cb08d1ce34431c9f06a30c4d84688f0de4482f8ca244428a30b114e528528f60f65d8638bb2e431c588893541c44f8a11c22444d88f14e578db2d42ac638cb05f27c5789b1862442bc2f8791722c4d517e09f24ca509f26435475314d3)))))))
(br 115
(br 106
(k 8 29 0xc117a5d952384498d719e1dc3048910212a4f82ec952bc2ecb70c115221c408890df384590bb1ae3c8254bb1be334488bd066224678ab26415e6f91e162384c50539763843049f19e18c478b71022f4bf0951ec56860897152314378811222fc5e8a713e2b44488f16e24cb90ab18a2b4408a50f62dc5c89713a37ca108b1ae1d4559a20a72c4cb0a93242ec9b09d10a2a4358af1761a46b8cb10e254568b71925984d8a712a2245088112e22c4e8bd16e2e4569b61761b6224b315e1c4318970fa2dc6485e9522942dc9315a1526586d9020fe2f4c10c11522cc4094e0ee304449561662dc669161762245586110e234528af14e2dc56893192116548cb2442cc26cad33cd3)
(br 102
(k 8 28 0x136728c934c408590ca1ac438df13e2442a4348ad14221440815c3886b0f6538a1093254c930434c830932d45b827c931ca4689d05b936688689ae1825e85e8651322d4408590d6244428698830d61ec2c89d33c6884095e13a5b86897217a4789f09f37c6b9463141464489313a1ec4198e11e13a4d9620a71626089b1be1442c4ad0a91ec26cb70ad254304e50b11326785498e5586084e8d311217c4397a2c4678539722141146d18a31cbb04c9561d42f80f1261c45386512228c29c6892e0725a8ad0932e41be2f9620ce3946898e0ce628bb0990c72a45886716e25c5c85c9a228c244a71a64e85588f13e25c5384b0d61a6328bb0a228c6b8df304cb0a90cb2642a44497a1ac6785e94216e2848d0ca19c1565395a1324d84d96212a6484488710a1ac578c916e19c568cb1261848f04d9922c4c718a618e3)
(br 96
(k 9 31 0x12a3e8bd38c31cb10952dc2b45290e1ac348719462445f8e50da1c62dc518bf0931d42fce51860d230cb113a2f4e10ad22423c1cce31ca1fc4494215a2844a85197e5a84887517e4c830cbd0c72c4368b50d22a44984e9c21c25f85494a21c30ca10ea2dc8b0e517e28c439721464f8384bf1861944b8991522d4ab0931722545e8a51425d824ca905f31c5c8c307f2c45d85489916a3846193a11638c3a91e18e558378c316a21c278bf2942d4728ad14a2ac708a91f4264548bf14a3849f32c2b42a49f0e2184418970fa0ea7287b16223c30ca507d2bc5b8b914217e558bd29c17e7180f4ad152658559321522fc3293a1c62ac448992d45c84e94213e394718ab2ec25c6396214a24c5f8b92bc1a4a73142d45286392a5e89509e0c4ed80105227c528450221545b89129c154708b532c134b104d17c4b84b8388a929c6395a1c62e82e8ad2844c8548a730c0c232ce305f3944984d1c22dc7d0a72bc2a44f8af13231cbf3242f4538c317e1764e8c505d294308710b62b4478e116a27c5884b8c51762d4cb0992bc2c4811466b83a8ab075172294bf16a314318638a7144244bd0bd17e294728a323c274638bf25417e2a4ab2642fc28c2c94a2dc448992bc1f4528ab0be2fc5a8591062e45199609f17c3c9ae688508ad0a330c3688907a24c2888511e14a1522f4c31722146886b0961c47183f25428cb50751cc344d70be0da1523e83e9064385e83b19620c3d8850e60fa718b51326484a8d114a38c6589914624c910951261dc718a92ec2a45d86885628c6387f07324c5a93e698df)
(br 107
(k 5 21 0x5a96e2cc4c9a21e44485a95a32c4b8870bd2ec308c313a28c5f8e118a294588a1)
(br 105
(k 9 37 0x11a648a309e12c3b86910a2242c96625c3a8510810fa1ec5198e1cc658ab0cb2943248b1221927185a90e0fa32c5695215a4a85693216a5b85789b12e1366384710e0dc2987308a164288650c62144c8b71521dc4a88b14a4186593e36c2dc6597630c3f8e50df0df294394b70e515c2dcc70f2204284c30b72d42cc638e528c23c408971866781489527c3243f81312e0141388f0be1441e87313e2ec368b512a224358911ca4d86f89b14625c208210fa19c30c6b0892444c8e52b42ec174ad0ca1dc4a89714627c6d9561b623ca92f42dc658ad19e31c6d87f12e30c4192608f2a46f85d0fe1cc4d89515a2dc678a110a294618891762ac4994e19226c5185187f0be08c5e8910ca1cc1e86d36c36c8716a1b64a8a90992b42146f99e1c42549309538c5d85d89332c728a52e42dc2dca51722cc638528da19c3884a8d62ac548791021f44383688f1561fccb07b09f2cc43889053294658b928c124558b72bcd1)
(br 93
(k 7 18 0x1422c4588be2846388d1c21964596a20c2d47296e1be5487094e38c6193e294658651462744d8750f224c4b8a717e394b90a11722ccdb06d8912dc4c8c31be0fa4d8950df33c3c8a71662c47097a1be14c31c1ac4932c718c30f22acc50cb1162f44c81f18636c628678a52e431c850cb38c518970f22bc7f)
(br 90
(k 8 35 0x2a440841122324448c50e523c2c89b1621bc388850e52b42744d9be1be2b44389b18a5587312a2946386395e2fc32cb917a3844f8be2a45f1562244c83f0e231c368950872c4568bf14a23c6788515e26c7086f0549ca688639921be5c8244cb17e2944d8ab0e2164478951721bc5788519e21c648e11ec2645685618e398bd12e248478cb17a3844c8c92dc31c4d9421662941f86d12e1644f8af0e226c4288f112324568b717e2ac708d10b72f42dc730f21922ac708a51a2548a119e458679460c7192568b912a2c44c8ab146718db)
(k 9 28 0x548c932c6d8549861962a4c50cb2042a44e8de1924a8658fe29411e5297e1964d84789712622c709562145e8b913e196344274b313e36c1026d97a25c559461b632c2e81f0361644a893146244234b312e2ac146619c223c30cb92b42f45c8d128436c324c315a15a32462851966658a113e4c8629620912cc244b91021fc3d8970c61f44e8a115a1165e8bf156384658a72dc2b4264b3142324558b133ce504d8c30c30db26cc90822fc324e313a2ccad0e61ec3289f12634422c224d10e2274116649c61ca618ab0bd36c4b94608b1ca568bf1c62444e89313e1ec8d0b10d113619c2a9922b419ce31b62ac3e8459862944e96e38411636cad3142cc5b84b98a07a588ad1c628c709960db18a338d112627428ccb1862c4709526385e85998636c1987d10e1c44b8a31162b42e87314a264508274c30a219c438990b6214488a90fa2946d8cb2c42f48914e2dc4f8538cf38420c7287f12e2a42d8a512213a658cf0c31245b84e8f627c448a7146284b90c324c2fc9b0659b60d61866d9661263883d09122c2b46910e26c1d4458492c436c1a4a91723d85c91216636c618ba13222cbd18e1b62e4a10a927c36cbf0c7294c537c0e52b4e10b317230cdf0df2ac4d8a314a1866d89105f8b928cd11621a22e4b703688514a2fc599460643089111e1f4288671b61e45889715226c568b73240752149b1ca33c4f88d0f61bc5286517e2c44a87d15636c618a913a3147098e38caf))))))))
(br 114
(br 104
(k 9 23 0x16a32c4985d85d96a32c528c70e6304d50d72cc2ec5294e1423c8294d72e435c9f0d528c628528cb176234338d912a244498a71662d45c8c726c23c4483b0c21dc4888d0fe1d44e89f16611a2643c8a309a27c1e8890a6274bb1422943d8c538435ccd0af0a3176254709422142bcb90b52942bc7f0ce1c22844d9261c263824cd5176126569ae1ae53849966364669621be24c7085d89918a1acaf0bb1ec468a90df27431c910bb1f420c5d99e1aa4a83e8af32c2d46794a0d60d667966649723545682109a2144a8c519633c28c658791b22a4498910ca5086713e304284990af1be12c5484d0ce1c4678d51262ec6287f196398204a1126354478cb2343547b14e1826682346599a5985098e5b82cccb19227c4d85990e2ec26ce110229c2946f1721963c8658c611a6285198e11614a2487919a4c87508d19a1fc4a8810f232c6396e0ad214468730fe20cd707f16e27c37873146234658d918e608658d733cc3)
(br 103
(k 8 34 0x5617c3c8450da2dc459962044989912e2d4388af17622432c388773644385589d0412d44c8711022244f99215e1c44a8c31363585a8a53541f46c8590861ac3688113e152304529362645a8af10e1c43b8bb0a9324a10b72342dccd0438d532c618d919a27c468891924185b8731364786c8cb14a2ec388df096204438cd15e4284d8a536c28c5f9620f2162448db1b220c5189319a1f44e88b35c0bb10e578791566583f8cb1865288511e2c46b95a18263828cc91962a46189917e334638669b61be28cc10ab1623c88f0e26282accb1ae2945888517e2dc668bb1b615e294990b116e468c705a9966485f8b126cb3)
(br 100
(k 8 26 0x951122bc518d524c1f4cb10e13e718a90538fa38c3a8cd2ac32c5f8c207d32c638a50963345888310223c438ab1c24586593217e3543d8b115e264459761266f85397e5589715e154438710bf38c24c8d0bf2542fcb10cb0e66f846906083354c70bf1c617c4a89714a2bc9f0cb14a2ac6391614e668459b21964c85f9c22eca10b30468bd2244a99638cb50df0b10c71c47094635431c551662ac5a8e319a5c86f8a309d1561a4218711321f4229962a432ce305d2c45f8479222047098a1462e46281590e25c4a8b517624c4c84a8ee17c0ca6594e10a37c9f0cb29413a6591a1723a84e87b156224e10851f4314af0a331c5983d8df14e27cc10e3334c3)
(br 97
(k 9 27 0x1c62649313a18c46818259926708a90a92146c8609ae1c26386095610a5d87095e204384718970be2bc5488b0d631c4e8810c135c35cdf2f436c7187d2943046d88322422c364a528c2a4234b509d20c2cccd146224718a508d1324b84090e10e378468cd30437cd704892e3347186f14a5e85486f06637c4b8771ae38c518af2accb06512e28c5b8c113e1824184d0831ae5487197612e4086b8db2443046d8fa17a638e10cb2bc2dc548e3334304ab29c659062d45787f0be1643e8a311221c5e86f13a1963c83e98227c244cd15621415e4489f16a2dc4e8579662f4609c237c294498cb1826b8c72b420c4b8a7136112548a50c612e6c8d70cb2ac2740e9461be3e89f0cb25437cb30cb3347087085a9b2334b72fc1be658d91c213a5186595a14e4883d95212e21807c972345d86591219628c570971d41e4448d20f6384bf0bf2ac25c6f87b17e3b8659c612e32c6c95e15a37c658bb1b65e98a16e1166f8851b236c5d89b18e1d4448a30de35c37cab0d71561bca50b738437c428e1112294bf0e11c637c2cc8515226c25c9914a35c7104f9262145d9820c22ac4a87713e2943f8c70be22c548df1b6568498d92d4b9)
(br 101
(k 8 21 0x1b225c518c7166529562b44886c85795a468930ca274ad234cd15223c2a4c10ab274598599322243d8c70a335c1345387d1524d9b60a52b42f87f12237c4e86394236c870db2d42ac3d8ad2542bc29c3195616c3b84b1b6156448570db1bc2a49500d14e2a4498b50f235cad0a715e1a46d98e2ecd5063893284bf0519566284881e4870631266b8550d61d46389114a1cc35ca91465084d9c614236c8d07b2fc31c5f88f12e29c3c8990fa6684b98a1465697a1521564e8349b638c4a86d8e326c5d8348a928421c930ad16a3344587514e1c65489518a364910d9152478c70a9106364b305596a334568bb1c631c488f2264b7)
(br 98
(k 7 22 0xa3384338ad19a2d4548890e12ec718ab11e1b65389f1221422e42b48517e3642e49119a5b9c22ac4581b0d61943a89713a2d4588b90de1562e4588e11161dc668b52843f83687b09d214669b62a42ace311e4d85c9be0b926c2dcb12bc2e42fca30db2843c8bb1122b4548990b937cbd)
(k 9 32 0x13a6b8af0d72b4488b72e42bca10f622c6f86b9b62a44d8b514e23415a2445388b1621cc4e96e36c718d71121c636c6b87b0e627c5095616e364af09b1c64a88505f0b61265787088937c2ac9f09324437c450a13641c6579362c424c6c89f15e2a4ad0f20a1364db0db0ab37c850ab15e15e35c3e9c62dc3c8db1bc142718e20ab37c6d91e5c85a8ab1b6528448db1b22bc8d3541326b9661ae15e17224c4e96e364d514e1ae6f835c6f16a2845c8e122c1ec5685b9422946b8b336c1325c8d528cbd0db04f94236c4688714e2b4d70d52dc2dc5e9c20db2dc6b8e11c625cb90354e12dc5c8a71122b4508db24c2e46a8a711a558df3043845c8b30c22744086315627c4a8b51be29c7187b10e1726d8378df12e2d4538b728418c5185589337c608870b91be16c2f86b16a13ce10851722d44991e15a4e89b35c2c4568e310e27c318319aa1be388498e32344189b0a12dc35cb32bcbb05488d16e26c578ad36c36cb10af1c47085b94e1ae448991c66682346b8610b21ec3b89d2b42989319a254518bd16215a608ab0c135435cbb0d714e2bc6d8ab1764d8559663842dc35cdb1c25c98e0d91621040781322c4a8459761623783f0ee2cc26cc114a1765a8a30ab0ab1625c9be1ec2c46a8ab35c304c70b11b25388d19a304ab0ce06c188530de1dc4d8a30b12543a87105e1ac488971021141566b87b2845a8790368b13543f89703628c5d86b16a37c609721be24caf0ab3342ac518a12340a11e4d527c0ea498af2cce104d8630763843483d0c11cc2188f0d629cd50f620c384a30ce37c274ab1662342d4e319a5b86b8b718254815e449261aa508389c635c4d8a91622cc0732e49b1ae1440f83d1c6154478791621ac468b514e224d90b70e21266a8a314a1dc9f2f4bf)))))))
(br 113
(br 98
(k 8 26 0xbe254418bf132294278d7172134369a61bc5d89309f25c548350b218c2885b1761a4d309a2545e8cf32c1a65196a2344e8b715a2042946b8bd1c22ec35ca915a34c598528ca15a28c5b97e1ae5083d8e124c384b51a22acd90a307b097294bf0ca1f43188515216a698cb16616e4e85b9761424d86d1a23542fccf0bf2c421c5295a16e5c98213616e2cc4b8ab16a6c91e1822842a45689b32c2fcbd06919c2fc8f0a310e35c408b324c34c5686088b17a5f8d1264678b71c221435cb916a16a2a44e976638c3)
(br 94
(k 8 26 0x1562c4518751e43649f11626c5285f93a1b25d8e10b52a43646889d1122ac458ad35c4a86c9aa2bc3b8c314224c658488ad10e184528290d2274548b70f610e588d11c4448d915e1d4338870a20e26a84d16e1ae3283796223c6895616e294a30d7284344b50ab142254bb05590e6584986f1062ac328a10710fe2d46a87510e1bc3486512a3c825952156659866f85a99e1863645189913a1fc548579c21866a8578ea1ec1ecbb16215e438cf1961766486795a2846f98209d22c548cb0aa294428e10c23446b8b315e3543e89f1261d44d8c92e43043e8468b92dc298c31ae37c20c508c907a0fcad0a1264324489461ae3d8304a132c22ca50ad1960a40e8750ee27422cdf076364648a31425f8678bf2d428456976384c7)
(br 96
(k 8 21 0x15e30c6d89913a324284698af192192618528af12630c6d90e192468b91661b64c98e16a4a836cb52c411a31c29cad09a2545a9922144587709312e234af0a334c378c333c15e569c209530c5c8d10b226c218651321f46487096634c6d8a719e6a84b9625a86195e2345c8489aa10a1c86a90e344214db16631c36ccf0b12743445794616a18c6a8cf32434c4d8c9364b70b71b634c6489d1862c46587b1425d80aa6394a14a4a8ad1761c4588639b60ee708538b509a3844b99e14e6486c8930e22e45296e5f8df)
(k 9 34 0x14a344d72dc224689be1a2568cf1960a53646f9561a22b4a30b318e458658d30ea16c458ab0da0ac2a8770ce224478a116637c6b92e116548698d12742846c8d31961a25587912e33c6f89d0ea2345495e2ec0d12bcd704e244128591362742b8db11a25c508a50b62a4598bb254d312222c2b8a70ee2143d85492e12a5b8550fe11c328698fa16e448db0b724c6786995612a4086793235c508d10d3274569aa0df0752546887d3541f86509622c4c8cf1ae16437c549662dc6d8bb14e244528c71121fcc30b306990a24c5696e3645d8c33840369a25b9ae1643d88f1960d72dcd90ea284558b315a04b344338591662645689114a234df1161a65486993a25c384bb18633c6d96205b9a23645586508e22c408a10890ba518a90f62cc3a8991366985d9aa1aa5684182912a234588b70be0f4538b31521ec528991766f89718e1a218c5983b0c21344985f0f61fc478a913225c5889518e678c31b65a818cb70661dc3987f10220c2dc9f1a613a6b88d14e25c6385694216e5185b9122ec3a86c9b60a716e6c8df10220c3b89f1ae274ab0f616234cb509932c5785a92a33c618a52fc1b65789316e11a6581fcb715e264368811162ec3a8a113632cd30af1962b49516a0af34cd50d30b1154428bb17e1324a86588a1862847b0c317e11c5482b15e1fc350892d42c4a50a510a2bc3190618e2bcb70a114a31cb3081162264d104514a214ab0af2b42844f9aa6f97214e0398fa15c308470a620c519b210c4b86b12a5b8a10d935c368bf11617e4686c9522ec5c88f0d50852dc6b8a90d7156478b9146284d30b727c6182846d86f2b45c8971260c65b84689b21c2b4bf1a61525298e0a131c438d333cc9))))
(br 111
(br 98
(k 9 33 0x1ae19a598bf12e2bc5a8598851964886590e1965185993e22412a264c3284698711760ca1c4284a511e2a42744b8a92b49314603c2d8511321c4418851862bc248871520cc32c9d0d64f8b508b2fc27cd30892ecc909f1ae284324811b230c4a8d30ee2cc4d8da0d732c6c8b310e2fc6987113e3d84b8bf16624c278991761b23d84d9961965186906514636426ca1294db04f8991426489716617c22c630cb1ec698a50de334449720da204d10811b6264c70af1b6116658cd1a62642e4c305c9863d85797e0cb22c5f899224214b30db2d46885c8b531cb104890a3644e86b18e28c308618af26c21c9316a08126c638b9284294d712a2fc2945984b04e28c6388717e6d8639a218636cbb2dc26c214b115221c348c714a17231ca115e1663249f1ae10a5d8d13542ec2045d9921ec638d90571aa698b90c31761c46b8d320c2dc618d711e1c44e8bb15219c6a9220f621c22cd71862eccb0a31a6688488a91a231c4e8d52fc30c5f8a11a658830c910ce2dc498970ba15a408cb1762c4b32f436c3389f14625c32cc91862f4448529a62dc5a8408cb2bc6384a8c919a5c8419a2354cf)
(br 94
(k 9 26 0x18cc92e45d8589aa1125585892a1725083d86d0ee2942c8cd192092568a11261925b8751222244685b9a62bc5d9c210633c1dcb109a104124459221c4328590c63345787516a24c508d51766183a9566c825152156588770b922c4b8650ab2541225c8ab28c2acc716e2d422ce114a01122c3b8c710630c268a314a2547b06a9563845485912e2545888d0ee1563d8cd16a2645291216e2b4489260d6172458e114a698568711c26497e1860d62c4d50c32fc2c4ad0d524c384b514a29c5d8b70b933c2e4678c31aa264d92cc1c424c2ccbb2b46c8a716e31c5a8a50619163543088d14e2dca10d91ac224508ad1a6648148a1122559ae15e384254d31921924287f16a35c5084e8b929c17c438c90e6518750a31a62646b92214e5682e48b1125b86a8d32ec2e4d919a1260f6448810fe334508139221a42289d0a72c424c8714614e4785b9b210e2c46d09310423cb50cd16a144568691d42e4d52ac1a4cf3442ac6184e92e1fc334b115229c638bb0cd1862cc638652d4152488951621bc890931563845497e1c2334d10e132430ccf0508f6384334571521145f8bb19233ca50a114a698274971a60445186f07607438881162224238630b10f6638b31523345585f94a3446797214224c4a8bb18629c468d335ccb)
(br 92
(k 8 24 0x1446584f99e1b2438659021942a8c71062dc5386f15e2ec1564489d13e16e29cb119614e678c7344508428cb23c3341f4b12cc2149916a2185d05e184478a11322fc2c86f0a9344518b11760b4538678689761165f8a70961ec20c569b232c3f8a12142b49d16615e5b8b53840ce6c8771161ec6989916a27c5f8b1176284a50af0872ec5089d11e20c344c70c7085114c30b106a29c338a31222343d86d12e2b46b19a1422bc9f1c233c12e4f8d132cc90b10d12bc678cd152184328b50cf2243f8910ee2846c86793e162334418369b233c4b86f11218cb309f30c2fc578a910230c308a50fe1dc5989111a2d44f9763241625987b1862ec678c934cd5)
(br 90
(k 7 16 0xa91662c45d8c70b7324448c315a186678bf19636c1ae598619962c4648ad1c236ccd0cb1b62c4448af13a4a95e4495636c3f88315a2343a85596e27c2bccf0951122fc5d87711a36c649960b733ca30b7284224cd0c931cd1)
(br 88
(k 7 22 0x6582b284668a3122648d31560ce568154c929c458c71b230c4c818cc90c930cbf10e2dc26c5387d11a2844486590e2045788518e3242245f96e15e478539a6688668db14a2dc5f8c30811522ec6590a5985d8bf1b232c1887f11a2846985916e31c488a51864a86889519a34c5b8bb0af27c548469661a24e8559b270822cbf0392ac488d31523846689b1760f214e558a917626cb30a10d431c770db1922ec5793e364d5)
(br 86
(k 7 32 0x19e294324930ae1924f86316e134448cd1561bc4a88b14229c328d914a0b43888533c364c709a2844e88915211c2b8578cf204318951461921e4318a9146668ab0a72dc24c508a92ccdb07d19a1c4bf0d9244698649ae0991125788d13a36426cc90c934c36c810cd22c334ab1462cc214bf0cf1b24386c87f15228c4188110a22c4e88d1a62fc951ae708408851ae244538a32ec2847089d19e1ae498af19a3646d88d34433cc3)
(k 9 35 0x29c29cbf1221cc518659561b232c8509d31c1366599e13a4a85f9322cc28cd709d22432cbb1a6324db0f207c2585b11e24c2f8538d92342e88b1321445d8851061c44486513e1126b8d31862cc558952bc1163646389f1126d8cb0b62445486599e254698bb1562cca50c919e30c11634c9d1522246792236c194a50d62345d8c712a5b86b8c32041761589914a19c324931a61ec4f84118615c3c8b716616e186598a714a0a44c8891926b86498e254559420932641b6599423244384b94a2ec57853952186558539022444485d8c91862243c9a61764a82249318634c6c97e152679aa14a1a64f8cf0a136c6b86b976196428448db1ae4086b0cb28c2ec9b11619e6c89910e14226cc90b72546a84a97e17e2cc558bb08d33c29c294db3242dc5f90e13a2444b8b71062245393e09d3245594235c6a952708324671863846d8cf0a134c4486c96e16636c850a125c36ca312215636c708bf24c3846b9962a4364166529b61b6708a70c332c364449ae1aa678c71e4cd04288110e194478db1aa5787f0c933c29cab1ae13a638132339561963c8651060643884711e1f4518d51423845792a0952ac33899334698378e112607c3589d0c710e4c84b11e1ec388579aa36c648770c91aa538d303a9566b85499a5f82bc8918e14c2c8cb0ee1bc4f87d1c21326489b1b612a698428ea156508cf1465d86a8a110a29c5488119e3346c9221a623c6a8bf234204204ab0ab35c648a913e2fc638cf2dcd1)))))))
(br 99
(k 0 0 0x0)
(br 112
(br 102
(k 8 32 0x6a84d96e28c3a85f0c32744c89d354698671222b45582f1061643c8b70a22944987b0ee2d4a70ad1b42dc5696216e3f85695e1aa6c85b95213a6285e98210a3642dcaf0da2c4418750e61fc348d51421062544d8ab1b6364254a90971a429c590da1525b8d32b4304c308516e4984d8af1b61e46198a6781066795a28c5e8b71b240825c618c53044c8730d22d45185788918a30cad15629c6c976186186538ad16e34c5e8569761326284b8a524c25c558c30a2244528d51a64e83287915e6083b89716e29c698a511e3d99616e0da498578773145183d94e32c33ca90953542bc4997a1aa478ab2fc204528cb11a3144c86d0fa1d434895122224d1)
(k 9 29 0x29c2ec5f8a72b41aca50b111e2ec438db2dc2946b92614a11e428c312e2849505996e15a4f8d112630c24c950b72146d86897e2a42bc810ee2d45897a15214a2bc548b310229c4295a1662a49b1261dc284c90de1e44599e1622dc6189916a2a44685b97a2b45985e9966a9a62745c8ab0d51163242b87910220c498a112a6a89d1a625c2f8591023243a8678d327c489662643548f0cf30c284478730fe2343a8c32c432c8502f9aa1ac5687b2e430cbd0d315a36c9b0872ec2c4a50bd2d4264d70cb1b62cc338bb15a5185186189222c214bd142538324cb09d30c1f8610ea20c448b911a1323e84f94a214274b50971fc29cdb0972b45e82b86515a2045c8d72ec2b46d0f2629b20c5364498b315215a428498891b2264af0d92d44784f92a1ae5c8408d915217c308b30b61e4518990f62c44e89313e2546f0af30c29427cc32f435c5e9aa13e224498450d61a42e89916a28c388850fe30c6a9a61aa5587d09b1761ae578c517215e5285d9261f426cc9156136568429a66785d84b98a33c6489317a2ac548b91862cc6996e09f15e33cc512a17c18c7511219e5c87f06f2a425cb30ad30c558469261f402e4f93a23c24c5d97a34ccb04998a2cc24cb5176324254cf0f216e33c2c8bb0a63248509328c0522d45d89b0d61bc518990da23c932bc2ccab0cf16e5c8679520f633c598b5156324ad0469261d45a8d51321e4568a91564f8cb2fcc1))
(k 0 0 0x0)))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 107
(k 8 30 0x19e39c39c9d13620c748911722bc33cc50629165286c92e1ce5086c97e116438629923543141ecd924c24cad09b14e5586584d99e3a43d85315e354438ad2c422c5387f2646986786c9722dc328ab15e1467385a9061724485a8ba17e3e8cb0b53544985b99213a568d327c2dc529be162314488bf1362d4324b913e1f45286595a21cc70678f2314098870361cc3e80f98e2fc5c8a713a37c579760fe2745f8cb1b234c608c919a19618cb701d294438449765984785c95e284738bb17e31c458a510e2cc408cd13625c498c936c18c628b10ad2e44b8589122842c49918e18e5286391a18a458cf1667185385396234c264e30e620c438659661c43c8539b6182508910fa24c518970b33642ccc7156162568418e71c634c558c715a458589aa0af1fcbb0c116e264bf0991a664833cc11aa31cc50d537c95)
(br 113
(k 7 21 0x15e32caf1b237cbd0df2cc37c9d1562ec4c8c311e1625a8a70b9196304b70d115e2dc6c8fe0b937c9708d0a927cc909d1262145c87502e2a45e8c114222c418b109728cc51a60fa2b44f88d172344648a91a62cc488e116a29cc70bd0593046f84d932162478930df32c2c4a90871fc3586292e1c2558c716e0fa5a99e0b72b4678cb1661966f8af0a130c364ab14a16a638658a313a37c5a8a50e25e8609a6324bf)
(br 109
(k 7 27 0x37cad10e2ec4d8a116e2cc538588a51923445588b10e738568e920c24c578e70c934c4b89b1566382bcb914225c6c887126304cf0931663046787114228c6899a4d8690fe0bc3385d0e62e4678a31022ec144d10f62c469874932304598871422a4738ad0b931c6697a538450da1c45d89118e2946f8b30be20c4a8970f62b4748c91822842b48b1861826883a95e33c22c7497a34cbf)
(br 103
(k 8 32 0x6094e6884f9723141ac8f04b2942945c8ea1546182f4a714c294cd0e91fc4e87388d13e4b828ca72bc234738cd26414e6f8e91464a84a8e91a2314368b50699d25885787929427cc30e93348304c9ce2bcab0a721c12a738af2ec3145284f8b12145a8871ce2f45b0c51a21fc6188f16221c698cd1323d8578e719a328688e70e9294890891ce4986084b9d22045288f176264738518e90da1fc528bb344438c71be4d8418a51a22f42785912e2d4558669461ec73889126314608a928428cd909508f3a4b70cd172106628d915e2c4509c217a26c5884d92e37c5c85d9ce2dc28cb50b530ccb0658952a46884a8fe26c618b71a61a25285f0a539c29c4285901609c688830fa30c4e8a52d4304ab0a316e27c6099a14a2746c89b0be448448cb384bf)
(br 101
(k 8 31 0xd192384698070fe568991d2284418b10ad2bc2b822c9531c0b84e98215a4b8a718614e2c45496a14215e6391a15a498458de23c5185896609d0343c8c30790ac588a316a25c6099a04392a588b5136324df09f1262c45f87b0a70e46488107d2b421c990a72a46984f9361a66384b97213a748b52f41c2068a913a1f43784f8872cc034970cd29c2a4b500d13e0cc3584f07e2d4618810de25c4700e13a5e8539a61125084a96212e2b4598bd16229c5d8cd1422d42b0b31a6638588bb14e5781587d15e22c7f35414e598c913621c3c87d0f62b44c8710cd2ec618bf16a1325482897211634c8f09531ce7)
(br 95
(k 7 16 0x30431cd10d13a45a8749622dc344d313e16e6c9a23a4528810a33345486f162364568d318e384bd0df1463347088913e2a45d8519423045b92a1b23346f8a51061ec688c115227c5e8b13243441e4a31322dc638c91862ece7)
(br 92
(k 6 12 0x3a47087492a3245d89f1b20d65a8cd09f39c31c29cdf1d238427cd90d6334bd0a50a714a2acbd19231c6c8c33442f47089111e3a4a9)
(br 89
(k 8 21 0xde2bc4e84e9b215e14e4689d1ac3547d0af244284bb0c52c42145792a1b24f83849f1a63146888b13218c558a12f41aa2bc5b856314588971a63247f0d91a22bc4689909e2845889f0d12f45f0579d22ec5b98e0bd3446a8bb14a364304688d517a28c2e88d0aa2ec2b1922c45099a384bd2d44916201c488c509e17a2f8d90e922c27cc3142274478b718e17a2dcc90339d23046189d3349306482b1266a89913e17c5b8d318e30ce709316e30c4c8a71aa3844b89f1563a4df)
(k 9 27 0x531d234cbd0c918e688a50bd39c32473962698c91462c4468e9112244528fe1924e8648df2a4314b70751d24f86296a1d25d8649820be668649b230c17c508a91a627c37cd114a1426382f8d112a5782f9b21642b4b10ad24c31c308b114a24c668e92ec3143a4bd18e2a4448d90ab10e39cb70bb2c44087393e15a4988e1863a4b50639121fc5d89d1823448d35417c5b8c31422c46a8689ce4c82dca115e0e6738b51d21624987397a28c31cd113a1be6085e8e91a22744291a10e37c628b7182254748bb3242dc689320c931c548e917a5285d8af1ce2dc1c87f17a2144d0c9334314739b23581bcc508b2bc6f8569562a42dc5797634ce106295e1a2528a116a2ac58837cc52f425c579761aa4689919a1762641fca1162344628c939c39c2ac5498a30c870d318639c628b51be3244c98e18a7090618a186738409a21c43689d0d52ec3448d10e18c5a86a8b218e2bce90e72dc2dc739b21ce3a46892e18e548548d134c344ab0ad16a3449f0c50c53a469992146314618e733431c990af3848f06299215e568b517a21c458b10c934c3285e89335424c4f8af2dc314cd0d536415a314bd132364e10c50b72044f8ad1822d45888b1a234ce90bd09f354668c91a6264588af1a2739361521cc30475132204528af0c111c344d30bd27c5a8c70bd16a28c41885136294df0bd0bd15e6a9d20b53a4618cd1a64684a9621aa30c548d3384274528b522434c6a8e92dc3a4558b73643346a8498e6224548a317630c698df39ca7))))))))))
(br 115
(br 114
(k 8 21 0x34424cc119226c469a23846089f17a37c479461826686489b1c24a8ad0d118a21c468c91be4b86f8a322c3849d19e0df304678af1520ac3d8b713e2fc518971362947095618e08d2dcd11be2fc5e897192598384a318a37c6797615a1066f8cd15e254468c70af3245286497e1c2598ab0c519237ca911633cc30a516e2f43889315a2a431c8f0c72444b85c8a528c2ecb30b12bc4a89f0a50b72f45d9161422ec8d36c2dc558db08f34417c5b93208f2645595211a6382f8b516e5982f8db1824385b97e28c2d4204a919a25c8b19e08d2d4c9176294cb)
(br 111
(k 7 20 0x5f95236c2e4d313e2dc568e90db2d440820cb917634c7487b33c1aa5d9621622ec2d8a317e36c4989b30c589661fc5585997625c308890952dc528870c32b42acbf0d529c5a83d88b33cbd05f13625c6989d1166582acbd14e2e44f8ad1623544b99a1b62a4188bd17627c36c491162c42eca519e13e5c85895e1862c45c8f2116448cd0b9176508e93142c46d8bb19618c5a8931662747487b1c22fcc7)
(br 105
(k 8 26 0x548659da1da508b7192244324659a22543b48d0549964c86493636c6a83f8b71822944f8769523443c8d511a5e8608bd35c3542f8c71965986a8a115e2944d86f1ae25c5a8ab1b62ccbb3b45b8cb136234598931520c2648769161da2e8af16a2ac6a87909a3346b8911d256823c1fcbd15221c5788d36c748cb16a1c4608a515a334b908109624c668d517a2cc204749362ec578851721463184d0c91da3d8748ee27c28cb50bd22c5599e1763a4528d519a116678618b61022cc3c92a1d24d8ab0c91aa6d87493e16e4986699619e568d70ad3b42a44a87489527c6898253830cbd1da23c6886b92617a4f86391a182204a70a226c578d51721364886a9b61d25d84f8db1da4c8518d515a0dc548a717221c5d89f12231cb305f10e3545c8bb166264458e932c2542e4db17630c608d114614a7496e4485b89911a31c4f8a712626c528b51762e44488b1562cc5787919e35ce3)
(k 9 36 0x26cc906a2d4548bd1aa13c4b86911e3b46289111a2742c4ab1861da2b4b70cf1ec6b85b8ab29c2dc748ab16235c930e916e6885887f1aa2e44b86112224c358068268fe3442e88112226c7493a35c629961721264a85893a5d8748cb17630c6d1c6668a50768bd334688a91762fc3c8e114a3547194622c4481ccbb099314498c30c227c458e917228c5680c4c313a29c578350c611c5c86b15a244519c60e3314bf16a2242ec314e30fa184318a916216241889172274618bd0bd17e2a4950af25c2fc578972b4559c209e18c588af11227c5f8ed3242945f8d509f2f42f4810a32dc29c5f92618a27c990a52d4288b93440913144c8b9112154870931e43b46b12a2c45d8518bb12e668c90ab30c2c4b50951da3245a8b11fc334d108b1622a45d8930a2344618a727417c5a8e32fc17c29c870f23846493e65811cbd0e63a4348b51623842bc9f17e31427c5e9a21c2408cb19a28cd73042c44488313a2546687495a1f42c4b717a18c4b89b0870813a45b8bd1862bce309f2943d8719461d22545e8910e225c3187f14a2d4718b718a2aca10e918a284bf05295e1425b9a20912b428ce91122d45f8a51a227ca90a916e3a4bb05b8ce18c578ad0a612c2d86f0e22445f8a91a233c5a8579622f44b99216a1d2588cd08e274418bf15a224718a30f62a46885309e2accb1c21c617e528bd1d22c44a8c916e2242a4a30ad17a2bcc30ad3b46881e8b532c7098263838c5a8af13a344398b71c215a5484997630c284950568ce164708bf1522c44b992638639da26415a2747684f0de384548ab31ccb1aa2e45e8d713e29cb30c70c72dc568c916629c5c88d132284db))))
(br 113
(br 111
(k 8 23 0x2ecd715e34c6a85096612a5f87296e0d64e85b8ca25c3549b0bf2d42f432c951623943f8b5122274c30d527c8517a27c288c308e2a4308970c32444085e9961a632c870af2d42bc658bd056558558c3284b902b196254698a910228c438d70f22946a8fa17e2f4558bb2b42bccf0cf17a1d44a89d10a1fc4589f0b52ac6987d1322342dc910ad13e2c46597217a2bc3b8890fa264d73441565b8bd1a227c658b112a284d91d216e0ce508c312e2fc688e919e2d4c7)
(br 108
(k 7 19 0xad1b62ec5388d03e96e6485b8e517a4385d91e17a2dcb309b2ac26c5699616a3f84d98e12a2d4728c71626984d87d1aa508314c91c22f46388118227c27cd30b714e5a8428a712e508568e517a2d4648fe5283883885b9823e8cb0752ac2acc91762846d8b11265f82f4a534423c4a89f0c510a294b71122f4638d10ea234d70e5196354478a11521aa3e8851362cc4a8d716217e17e5595a15a6886098e38491)
(k 9 31 0xaf1b62e4408851062a44f8a70f21ec5285e9423240fe29ca113222c4b8b70a66585094615e5f8518b93145985c8bf14e6b95e2d43a4bf0e225c6d85314e2cc4385e93227c3387b16e1524a87507f21429c6519218a4e8d730ce51a21f46785c85d95e21c29cb71161e4728b10a52f40fe5285797a394c305c87d354658930b9234728d11d24b89d0a114a6286d8e514e56842897186678628a509733c568db2fc1a2528cf0d52bca30af0913546289d0d62c4318a715a3b4678bf1b65a810e2d99e354658bb1ca1d42b47689d29c32cb10ad2945f8db18664982126172728c517a23c4e85e98635c244234cb17a0dc4083f0da3a46295a0bb21c578d72a41825e8a515a2a4488d71d230c30c8f15e5083a4a133c126509461723941b82d00a19c418a311e27c4c8c513a17c3e8af17a3b4bf0ad15e688458a11821ec4d8509762fc538a517a3b4688ad19e2a4b50d715a2fcdb03389d2dc5a8c106121c3a8710cf1bc368bf15236c2a4a50a529c7284e98614e6b9926385a8b70933146a88915235c2bccf0851f4338ad0569825e85d93a2844f88711e29ce10568b51920f45183f14a2fc5d8b91861224f85c95e2cc30cd70749aa468568a914a2c4599b67285f0fa3b45e8e11a22646795614a3b431cb51c211e5b88b0e12242c4d10a51e43b49f0b12ac5d8638850cf3b45a99217e5c8134b735c2144b88b15e28c950ed1920cb27c7694a2fc324b50de344598649561563c8bb0bf2c45c8d719e6284982ec952dc5c8cf156314649aa394d3)))
(br 111
(br 116
(k 0 0 0x0)
(br 99
(k 7 21 0xbf10e6c9562044185f972284284c50db1423f86290a1b64e86d89d25c19c458931423544e86313e4682fcd91424d8339ae0ab35c5f84b15a33c5c9a214e106568b717a284618b91626486c8931ae3146a80be354448c24594236c418bf28c22c5e8b310a10a688509ae3b4bb08b19a29c4d8d90da11c6888309b2746d8bb09e2accb0931960ac5d8ab0fa13c4285b0e635c5b8d10fe294568db1425a8e1)
(br 108
(k 8 20 0xbd1c21ec6a8cf17214227cc31ae1565285f95a11e6286b86d0be1d43e9963c8971660892dc678b91862644785298a2f42e44f8c517a26430cd72cc234bf0ab344344598c32c4278ce15a12c6185d08e27c5589911a33c5c88909316635c4489b3841ecc50b93443142acbf1922c44f88932c9d0a71962ac5b8a512a26462832c870e63141997e17e4789f11a2846a86a9866d8658ad0bd33c6a8991da284688931b6314668599361aa32c598cd1b6618598cd12e5b85b8c31262f46888f19636c2e4a708f2ac6697e14e2945b89f12a384d722c2f9922e4598e115a2a4688b117a23c4684591225c384db0973b422ca50bf1161acab19e354a3)
(br 104
(k 8 27 0x1cc238b71163942b4b50ee214214750c91f426ca10c93141d4d706512c34ca70b21c22b83a9b617a4685384a97a3945488b16226c6286f1b62d4258d723c2c428cbd15618c4a8d708124c488a90fa1165f84e8ae162394538d723c2acbb0b13142045789536c7b0bf1564c87089318a2d4698d717a1644189119216a4e85a90228c6d8a90d72fc314b72242d4538b710a36c3284b18a15ccd0ab15e1642b8c51ae3245a88d16e2b49f0579c22f4548ab0a62443b8458ab2dc254cb16a5c86b8b91c2234324b10b11bc29ca10a21f42fc588b92ac284b50932242ec509223146d9aa172384648bb1b628c4d8648852646287f15a2f4cf)
(br 98
(k 7 20 0x2d8a10a30a32f4b915e162458d517e0793249b19a13220c5f8c91361365085b19e354578458a12f42ccb130c284d704994a2f4598d515e1863083293e1aa2d8cf1ca1924d8951ae698294ed19235424cd30c62cc5c86a98615a354618da27c5a85296e5d83a8ed19217e3b48f1622646a8619660ee1a45080f0fa2dc5994a192679b65e8c3172244318cf1da2943e89f12a15e3a8bb11636c588618db1265084b865166698409ae334cb)
(k 9 30 0x3946d85f93a294a710e2844486f16e24426ced0892ec728811a61224f8a31ae6484b88b13e6181cc2845f89f122478a513a204378a33242bcd71163d830ced0bf36cb305795a27c268850de1ec4788b12a264548bb1862cccf09d152394678bb09a35c5988b1022546189f1da658568cb1ae17c53899142558294bb19223c32c890bb2444b8448af33c33c6985d912394b30cf15e468578db19e18cad0bb2642cc558ad14235c9b0690cb3246b8d315a4e88b0d325425c6497e708598bf19211c2586195e19236ca10a1244678559c26a8324851421425d8991a622c378870a52dc2dc9d0db1642bc9f05f95e5584296614a6584a8db30c3245d95a5886a8e113a3244686317e27c274b71062b4558598a91f43246599e19e4c86b8cb22439450976186588db2d4354728c91862ec3786317e20c4e8728b30394b12fc4e9c2428428b7224678ad0ed1762fc648d32bc4f84589d12a2cc028791562bc418a919e13a708d3176659721961cc5f88b1661d4698270d21ac3f88716e1964a833132112588a309530c192708b11da294ad0d71960cc538e11925d834c952ac354618d70fe0fe528b50a539434ca30a52ec5b86b9925083944b8ad1522944c8492fc5b87705b9c244861089324324870d32745984e8811422c4c31da33c254438b332cb92f41da4789b14e2ac5686997e35c6586b1722441627086f17a2fc618c913e33c6a8589722b46b8f217a2c4678ed18636c4f8708db18633c9319c30c4f8ed1b64b8338d319e354618911ae32c5f8a92cccd))))))
(br 109
(k 9 26 0x6c8bd13a3b46a86c8b92dc6b86593e1b23f8658c50f624c3f8971ae26c5299e19e35c6a89f3242b45c88d0f61c44e87312235c7697630c5f8af16220c122438c915e35c458b70f62944d8c31c2638b30529d22e4450971a42b89f1462cc3d88315a224ed0f21565887497e1da6a8bd18e10e1fc4683b1961ec4b8bb166264d70af2dc648c33043b4234b71962b42bca902c8d24e87690212a508cf18e304284b3049146558409ae1da284b90ed3542545688d0af32c3e8a91ae354638b90fe24c790ad364384c93342e4618cd12629c384539ae1265d8cf0c32bc6586a8cd0aa27c6089125c2e47094a196364578cf17a568a90ad152264628b11c231c23c4e8ad2dc294708c3114294a70d91b4790569862946689d12a19a708568a51c215c2c8b122423cbb0d733c8d0d9196244548a517227c578e10a51726b9561aa2f46089516e08c708c51721c26686599e1722bc668732c42e4678a515612e5b8d91aa4d94216e30c538991c22a442966728224a315e2ac368e90b30933a4c10a31ec21c589220e91827695210e3349b0c12642545f8d91c22cc5b93e1424b86794e1c23a4c702e92e2ac6389917a334598cf186628428c52e417e499aa324729a60ca1e45f88912619a708c11a6364d1)
(br 107
(k 9 26 0x33c284c119619e344a50bb2e422c3648d21c2349913a1765686893e1a2294c70d115a1cc4e89318e5386589b14e558a30418a33046586899e2ac5d89313a2fc56986728d30fa3245b81242c49f3643b89512e1d45088b17e20c354608b913a2b4e50bf2ac27c728d92bc28c7294e0a33647288b17e2c427cc31aa2acb50cf2dc33c578a315a32c6c88f16a1f45b97615a354d10c11763942f88f0f620c688c916a699c215e1ca658e10b134c30c9d15620c34c639261625d8479a21a2458569221962b4a10d3264678c51922dced0ed08707b1765089f15a274588b917e728af0fa196698d912a3445b8cf1563246297a0b11967289b156204488ad0b5344274589822843b4c916e354b30b31165a8c917215e4e84f0c929c2c49507d14e4098e2fc568791122f44d8a52d44b89f142112598871462944a8599221d42d4d108316c2f4528c305e10c408c912e21c7f0af192638309621164e86897e608990a714a28c3b89d1622cc1f49f13625417c991266c8468c31da5583649d16a1ac4d89319e23c5f883156254b709912a1165a8d117e1622b4469822dc364b934c31c6c8b90f22942c8cf17a2ac408931a6659d20b1394568cf14e304688b31a62ec5a87d18a28c768b7192364cd)
(br 105
(br 114
(k 0 0 0x0)
(br 92
(k 5 18 0x6799a428d9196254568b51563146a87f1921ec598891862f4688af)
(k 9 27 0x8f31c6785a96211a3b86504392a4c85d97e15a4b88b18e29c4095a2a44788d0fe1764a8890ee264d50cf214354608991a26682fccf0a32c4478a71322d46a8a91b22dca53a43345a9962f46487b1661aa27c27c5b95a26427c930e217627c538de12e2f45f10a16a2e84f91a3342c4244d50ce174518a70f65f85695e0ea6886a8bd0f626c29cd91263a42f85d132344518c90d52fc2eccd23c24c4489117e25c4f8c910a32c3d90e1aa112578850f63245089b17a3642bc5e9263446694a1b224c4b88d1762cc3348b10a142324b70cd16e5782e91e1aa4387933ce125c3d8c110e244548b10bb1d232c930a52d4518488c12642047714e10a25c528a72242fc294ad2cc2b4c904b95a5e8538ad13621c448bd0f62cc9f0a5166578528e930c13e748ad10e30c3d80d0a225c5d8b30cb2646491e14614e5688925424c7487490e30c4584705e8925a8a90be2bcc70a11823645a8851122cc478439462f4182439921762e87491615a304248bb0c622c7b33ced15a638bf1b229c708cb0a21d2528749161f43548d10a15a30c6385110a2bc4c9da748a11b2126568771221d26a8c30e92c43b48117e3843e8588c727cb50af0b626ccf0cf17e3545a8e11ec3a43a4ad0fe32c6a9761da19e25c3b8a13a45f8991aa104658c31c22c44a8bb0ea608708a51822c46a8cf0ee2d4b30ed12a2c43c8bb15e2fc4697a1b221c4a87699e2d43887714a2c4638d5196384c90e934417e7488f0f6354658d117a2c45999a0cd1343688d17e1f4428ad17a3043d8c91663546796e398518e913632c6a8a911623c648790ed2d45e8cf0c92845b87495a1d266865966344ab08b0a50a525c558a93b4244bf0a52bc3b4cd05d0ae1967487f0a61bc5d8ab18e29c5486393210e5f8b527c2c4950ed10e2c43d8971421da578bf11215c3c8ee2f42f457876996598748ab3443a4529b230c364d50e91963549b19233cc5)))
(br 103
(k 9 26 0x176304548d91423242842949b0ce14a468c3152274d10d1354146508c3182364498a91aa3346f0c921c3248f0750c114a5089d1261a2294c91661522f86307b22c20c8716e156618d532c3142f852936224294c319a354598b71062c4bf3943e8b90af15219a428428549962b4c101e932498568cd1645c8578971d427c569122342bc4e90e16e6485794211627c5c88d12e1d4588a90962b4508cb1865f83c87b1862745c88911a22c548c119c4784f86715a13e3d88519a1d41965690e1566489336419c830851122e4548bf09b24c4f88109d32c4188f2ec14222c5d9b229c528b718a2345f89b2cc689c2294cd1822e4548951022341d8a718e11c588ad1922dc4784c87f1ca2ec458b711a31c548d524c2142ec309ca31c1f4cd14e2dc2fca909b192334a32842345f8831ca2b44788116e28c6487d19a4e822ca11826184984d9923545d8b718620c4f86496225c5395e1a22a4648b117229c3e89f32ce90e519621c508c917e294204d113e1643785f98a29c518730fa2145c8cd18e5a8284659822a426c930ab1f41aa5f8cb0cb2e44789914e2dc324c111a1c25584f90a6c86c8c11361c26489513a1ecbb0d9176314364cb2d4284e90c91964185a94630c2a4428e11b2639da16e28c5d8608c90573344f8c310623ce90c32d43a43c8c92b4304cb09b2fc468d90f62c4598d11aa314bd)
(br 101
(k 9 30 0x6885e8c11663143789730c6386317e23c30cab10e0ea17c628531822545d8bd3240346a8cd0be31c609221861865e8870c6102538a90aa2fc488c71aa294689122f8bf15e25c478a519a22c5987517618c4a8d515631c2b4bd18a3447b3943e8b913e15e19a2f8d51522cc4584f8ea13e3e8830d92242c8518c612e1466c88d1662b86c8cd1ec2bcb90b32f46486697e14e1124b9261165d8d10bd1b24782b4d921ce1024ce52f4548af1822b45d84b0e531c4784d99a14e558729a2314334c30fa2e4599421ca24c0341598618c5d8c105f324558d119a1cc3e8b914631cb50b915a394688264d92fc384830952741d4a3021c9d364729561823449f0751a217c7089113a4482ac709b2394394bf13e3d8729261ca5e8709761ca62824c5f2d411c3e8ab1263142c8b31726a80de348bf10e2f449895156264e511e2cc5c8e128422cc33b414a6c86689b1b230c688b311a2f46286891e01a1d4558a918a254578d91862cc0f84f0f223c9118e7285d9c21aa364891322e46496e0b73643a87310e324598a918a29c578cd2c411a12e668669a221c228571121f424c669361164f8409762a418cbf0cd3843b46c8c52bc3649d0cd2843649108d19a274b90ed19a2544e8e50fe2a46c98e15e3645f962158768bf11a1ca528971362ac4088f1c2284c30571563145e8a50ca23c348950ea2ec508b71721f44d8b1324e9)
(br 99
(k 8 27 0x15e1accd19c3348b13e2fc254c514e224354c30af2745c8619622b4e910a1d2608a50f626c6887485e9422ac3d8b311e174468ad0e91262f4cd0e918a5f8344c917e2ac7494e1a210a7489317a618334e90de2e44f87b1aa2fc284c511e2b4910d10b11922b4539d2334418bf0ea1ec598469862ac5c86898a2f42e49b2bce509325c224648cd1022c4608b916e30c3d87714a2f44d8ab17e344b50c915e1dc258950f61a4428bd0be27c5a8a5172344a90930e93345a8a509617c488950669a25789b18217e428579722b45e9da1a223419c5f9da14a588b90e92845e8509861d2628971926c8e1)
(br 97
(k 8 22 0x5f8ab0bb314314b717a2cc668990c93045695a29c4c8a515e2044a8bb172274378a3192314d1394588a111e354274408d509d3942e45197e1b25087296a2345d85f8ee1aa608ad0559ca5786c877176478629620ad39424c57982364588c517e5986a89d0af3045697a19a6885183a9822dc568d516a4f9c217a29c304d115e324324b50ab3145b8688d917a3145894a0af3946c8b72cc2bc5a8bb1a23244c8ab14e20c5e9aa1b219c8f17e748708e515a3a46a81eccd2844d83d9762c41ec6a8911621847489f17a2a45d9462045c8ab16a224ed)
(br 118
(k 9 26 0x1422545c9b21927285c946182318931d227c4684f90a2745284184088e3944b8511523543d8a714a284cd0c11c2354729563143041424d8549c2324558a73645a8608e628c4189d12a39424cc50729c2688648f61d23842149d1262d43f99a5d86c8c917220c384a10822ac728890c113e4d8d11aa1dc5686898a2c45a9220c109b2d44288b1563142a8431321fc518a93a46888f1262542ace513a1d223c4a8a1172314498608f63443a49d14a66864822966344498e918a6a8d92bc558d51764d86c94a2b43b88d05920c6286913e2745788912a142498a315213a748748d11822cc298d511a274498d933417c990d11425885989b19a24c4e8ab1622ec334e912a3446299214a15e608c512a2b4508891462ac549c25b8578c50359d226c2dce11723442e4a11921666a99a2d43e8ad0a11122e44c88d15229c3b88515612626ca30649422a44f8772dc22c598b92b42acb10b7344d90af09b364728c92ecbf)
(k 9 28 0x4d98a498a314a1665b8a91aa3642bcbd11a2b418a499620ad3346c8c615e3146c8930f63546f0af27417e628731521f4568831aa3649f05d99a364870cd2ac1b2628d529c0a3164c519a1bc5f0931662ac950c51b25c8568d52842748f0d919a2944f8a1172648669a21122e46c84d9260b724cab14a0b1172628d11b24285b8669aa4e8708c117c32424ce117a3646a94613e324b30b31563f8598d123424c688891b22f4b505e8bb1325b8b91823646488b112294668409a25085d8d110a2846688711a2f45385598a384528c9166364af06f05e0c924c509822743f8cd0c52dc5a88311612c314509361823147709312a284bb0c5364578b907b0b1142498cd0fe1423649b11e2744a85c95620c578bb05929c649aa1565285c8c51b23245297a12a182649665f9ca0cd12e5e88315e2542ac4d8a90ae274419322444686b16229c5084e96a18a448e119214a3242d4d10d93544084d8d1192668729121aa2d4418c931427cb105f1425b8e12cc2bc558c50d625c458729a2166408599b216c588a90c52642cca714211a7087d1461cc528d517a498338af1262f45c8d11c216c3e8a1152478578bd0c13846484f8b314a1ac3b8911721c22b8ad1a2364508b5334728728a71b22d4668c9132344d50729aa3646691e5d86288d0e61ca4d8af1622e45688712e1462bce11aa2642ac5b8a5122344498970e60be24c5b8a6284568af0d12a4344e10bd28c344831760be25c4e9320ce4785d972354cd2fce9))))))))))))),
(br 116
(br 118
(k 8 31 0x528c31b632c5f8cf0fa1ec1d4811462647086996229c598d512e2ac4e8871720b12745a8671a633c448a91c229c6a8c315e638b70cb09b2ec5c8c71661a6488a315229c5b8294d32ac2dc639120ea469b21a62c46a8a50a1364354b30b52e4709161b214e1624b8890f6698d70d931c2842a49320c2d48d0d92e47095a15e628bd0d93442bc508e116633c5c8a709f3642acc71621b2438598a12343846785510220c58936344c108b0c125c378d70d620c678870c62745b8b11323144a8b91aa23c4999212a1666a87b0aa3843687514a244294a911e304254bb17231c2fc9906f3142ccc90d92dc31c509061722145088f14a2a4930c72d416e3544f95e3443f89117224c970af09e1f43a85d1522ec368c118a15cd308f14620c5c8a512a264508c12f4cd)
(br 114
(k 8 28 0x4a8c22744185b94217e588a30bf1c6354588eb1465485888d2443348903c96e598468d227c538658a72943ac6691614a3ac99093196354970992ec31c478bf1aa2ac5497216e274528bb11e29c458e316227c5c8af2d438c678c712e3ac3d8bb1625683e82688913a658691d638c568af1722dc588a31165e85887595e2ec264c717211e598638ca18e4e8cd07d33c559920fa19e668a91922d4c10b508d156194c914a20c3f89917e33c608458892f44f8c70832b4c30578bf2044e8eb0f21365e8578c62a4518358e22542ac5f9621d6458c10b120c2bc910c32643acc916a19223c718ab18e6585e9726283d86194a32c758cd16a1664985996e196478d50a12c4274c918a688488c3102264498b10fa2a425cbd0790fa20c9b15a2346a88b172284d9)
(br 108
(k 8 31 0x2f424c9b12e16e528a70c21562dcc30931ec29c4b9122f8c30aa3443d8d316a1d44886716e184498970fa2785e9620f66286295a17a4684e96639c2b45e87316228452883166244469aa16229cc70d117a29c3d89b1262346d87310a34c5584288d0a66284d9762b435cc70b5354738fe08e2346a8e718e4385b8d31422344d8b508329c4b85b9ae2c45d8bd15a1ae638e723c16e5e8a51222c42f4b9176204428d51b62b42b4c708d1aa2f4c50c72ac34c6b8730ce31c628ab23c13a5a8c315a2ac5c96639c9f0d713e1ae5e8a716e3145586998e39c990c511a12e4e87312a1fc6888f18e65839c5b93a35ca90eb156104328d11362b45c85d0ea1ec5a85717a25419cc7142234738a91aa2eccd)
(br 102
(k 8 26 0x1021064f8d504c9ce5d8bf063284284a905717e498b509b3142fcb734c3e8c51822a44482f0a6174218871462d4508bf2bc2bc549c216e2fc16c9f23426c284bf1c21f4569a209533c5a8b70e2294468e1324264338c515e384c70c117234c26ce7176244708a119231c628da15613e628b509f2345285d09628c508628af2fc648b918e11a5b85d9aa33cb31c613a1765b8bf1aa1e4528ab10624c3f8cf0bf2845c8578cf2547184f8b73443545f8e328cbd07910e18a578eb1222843587b1ce31c2ec4d8eb1661b4048832dc2bc5e8a11d65f84a9a60bf2ece11c64783c89712a2943a8d317618c598670d61ce628a111e2bc18a3398e13227c3e89b1762545e8531423842fcd11663146993a38ccb)
(br 96
(k 8 25 0x3149314215c358b311638c708b113625c4885396a2f43284f9860e61425283f97a38c328ad18615a6983f98a2c45a86b39c22c718a117a468508c321c29cc90b31c629c4d8ab18a10a5f8651d636caf0e709e2bc508e11622746288d1b62e44392a09713a1fc0e81103e5e8310aa204248b31722843a8a30a517a4a83a9620ae20c28845344344bf08b36c699ae10e29c598d70ad32429c618711ce2fc4f8651562a46295e1662b4578bf2c429c718fa384c709317a26c4a8870c338c2b8459b617e15ca10a534c184458bd29c34c6b8bf2c46384d8a7324cf)
(br 94
(k 6 24 0xa72bc4e86915220c568bf0a7294659d615e458a11721ec6486333c4f8a31563543f8bb17e0f42c86d19630c6b89d1a24b82bceb314738b511e2dc70889)
(br 86
(k 7 25 0xe733cd31623ac6b8db0af27c4986b9a21ce5385f91a2ac27ce303424cb90c72cc1fc3c94a0ea628678c71722ec6892e0a10e731cd31521363acaf0bf25c39cb90971523ac750c5294598e3176248578c73242bc698d11763ac6d87f2d433c6d89511a11c548548c931c34ca71a211a5a86894a2cc718bb2141a2354491d635c6d8c70db18e508b31c633c910c71a616c6a8d715236c7589312e1ec34c588a539c5d87595e10a5c9161422bce1)
(k 9 29 0x39c6598e2c42c4eb0de34c1965f8e726434c5f0d32ac38cd70af04c996638d70be38c9502bcbf0f634c589521524a8d711e4482fcc715e3ac6993e15e5387398613a5985c8e722c19e2c4548c331c5d8d30c729c1766992a1762a4588e719e4884b97214234c75895264719aa0d324c2a4eb1962845b8e726c2e4698549ce1fc6b8d528c34c5787904888717c5b84b1726386993630c354eb1c6628698eb0930af0e229cd50f6264318b710e39cc70b331415e6399615e6186584f9a65d8578c31323544e9c61ae548618cb1aa28c628fe36cb50c31d634c39c578eb314274718d314630c6b89f1b65a84e8b71a62bc1a8ba0be2645c8e32ac34c758f229c18e719761d62bc6989918a36c738e33544c9420ba6a87916a29c678db09e1bc048b718a2ac3d8e31462ec550d51b63146789526c1a66a86f1ae38c8b0a11aa2bc5b8b51ce38c6b8a32a45987a1b63141162fc6187531c488d30eb2541fca91b621cd501e9aa1f41b96a0b5116628d339c34cb90af18e15e758bf1661a67399e1862d45497618e2a45c8ab38c6590a0d72c46d8ab11227c628d516a24c1487b0d519e2844f85a9722c46b9a619e7386797e1d659859986152658e310e4683acb908f1722fc509a62245585396a21c2ecb713e31427ccb0b535c14e75966152284db1c652838c4984e9d636cb51321f432cbb09d2542649b11a0af3ac458d53141b4e718633c2d4a714a1ecc90a118a2d45d87b0e717e3145d9a614e2fc5d8cf1ce35cb30bf2c46485a99615608f34ca52dcd109f0d33545f8af176314438ab172324e1))))))))
(br 118
(br 112
(k 7 23 0xa31ec4d89f0be16e4b88311e2ec558c90812443a88914a2a45a84c8af15216e4b8a3334394b30c51662dc378b1132294548a31062d4568b93043945d8b31b62bc5e8a519a3049d0c133c2bc5289732c2e45d8b31920be558539061964a84391e13a5e8b11362245089316a334d9)
(br 107
(k 7 24 0x15e1426f85507a28c48996558be6584b2d42d8a71362343a8e518a6986591e22c2b49d0cb294166508e512e5d8b718e1466682f8519961a63389d13229c4689b11e146668a116e394b10a31260ea568cb2e42dc568629a6254488c316a2ac589921466d8568bb16e688cf)
(br 108
(k 8 26 0x17c248350952946786f9422c43488b17619e5685696e0ec6a86988d1f42b49715216e2ec104a510e2545393615a21c4d96a1565185a8d324c122559a21421365b8cb1021c44489f17620c538210862c428cd118e37c3984396a34c24c6795a2acbf0a107d2dc5a8568b70d2678468cf1aa2d44e8e521c2dc509620e62dcab0d52541a4bb324738394ab1aa2c42aca114a2342fc6a9262f42849b09d2cc638e72e41f44a85113614e468e714217e5985b9a22f4328c91762d4cd)
(br 102
(k 7 21 0xdb146146408b11862dc638e30e32a45d8c90a91465785f8af16626c6d97215e2dc4c8bb17a1d45f9a215e38c638831a24b8688a9132324598b91c634c9d0b717a214910c3394499a62442c84519239c408b918a3944b88317629c5f8af13a344a109b08d284688750fa36c478159122e44c8b31ca1ce0acc50a727c438df10a608428339860be578e718e2045889713238cd5)
(k 9 30 0x15a2d43687f14a26c5b8a715e1c65f89915615e5c88f0559862e45f8b135424c830db25c2442e44506738c5187317620c3a85f16624c579961562744989f1422dc6d8ad2242445a8af2f436c5d8b31aa2b4c50a111225c6288f1722645d9926f81be508952b42446b1b628c4685298626c5381e8bb11e558af0448ab28c568db2d43146f8ad186294558a11964285686297638c4b93e12a3685e8cf0af124508e311a314288ba0da2d4bf0cf0cf2ec6586d15e27c478931862fc3b8ab1842ac658bb0ca1a4314a51865883d8970ad37cc90a11c6549a60af0a12945e8558892d44a9962a45185f97223c628a71621965d81965094a2e4990b90b92fc354ab18633c5999272829c498ab19e176288568f622c5f8b30b523c32c3e9c614630ca909f0ce23c3b8a71562ec9934c30c5f8e316a32c610e32bc34c6d12e274438658a13946d86598a152648b90e53548105094a1ca578c517623c4c8b91ce3245f8751562f4d113a479761325589713e21c588558fa0ec5486496e22c628af1aa0bb33c648b726c34cb305d1ca448729a213e21c678e52e42b1b605332c398c516229c39c89089324324b309110e2d8274399923584596e0ba224628b32a421c679361b65c8d10cb16e2cce51142ac698cf1162d4128991663547294621438c658cf03e9a6278679762c45189f1162cc628b51ca2e46d8d12b438c508cb11627c3a8b50fa39468865956196598b70b5314284739aa16632c8720c1bc2eccf19636c7286995628c6889f16e2bc6a8992346f9821ce1ce5e87195a1f4618b30ad32c558a70ab10e6886592a0e732c619621626f8589aa1822c4e50d50a92c4718e52fc67825ccb15e2f4728b32e420c6585d9c637c588d51ca2dc99065852982264ad17e2ac588e534cc7)))))
(br 114
(br 111
(k 8 27 0x2ac398a71462bc3e895176264568a114a36c588bf13e2dc2646d98a20c2c42d4224c532c5f99212e2f4559861960a2618e11922c45e8b715a29c6b9521b617a618e113e2ec4487313235c458b12cc324479a21ce16a578c51522f4338bf04308b144c314a0864f8a108b244558b32e42ec4c8e711a2945185296625c458b715a2145599e1c2284284b51a2234648579762f46789b1b66a85d85d95e15e558851161844185499616a2e4a50b526c5385e8d72843549711a19617a5f8a11aa498548cb1ae354468fa2c42ecb70bd2b4e3)
(br 106
(k 8 28 0xa11c635c3b84b11e18236c930f216e418a50b92bc428608ab1cc3d84f97a0e6638549621ae4c85799219229cbf0930b514e224ab14a3242dcaf0ab1125486697a31c324bf1ae6586599e16a2bc6d8b918216e5386b952142638b117e162679361b631c6691615e2e44c8bd16a32c6497612e2fc508b513e36c6586b11e2a4468ad1221dc4c8a519233cd909316a3244e85d8821f424cad1822e424cb70cb2a4324830c729431c678b7244d10b714213e2c4bf0bf2544485495a16e5385e90e1dc528d113a708eb)
(br 91
(k 8 27 0x4089b0da0fc3186b1461bc4789d18a0b330cb90b339c36cb51762fc2fccf09b2bc2345c86297e20c569421362cc5f8ad3342442e4a31ce2a423caf0bf2ac39c9708f172498548be1ce5385f966284e108131c26c628e10d123c5486094e2b436cb308f0ca2b4509721ce4e8cf2642b4498d91ce36c488a91661b65c8bf1c21c26285c946102638628b33042cc6c8e714228ca72c413a2cc609b6364364bf0b333422c6b0a32ec264c71265e8488b308e2742445f1b6364538338f615c688cf0d92bc5f8bb0931065084e8ab1a23c85f89b2f40ac8f18e264cb04c9962d4498d91622b4598619720de608bd1461b232cbf18e718eb)
(br 86
(k 8 23 0x5592623c578549b629c588c71161961526d98a156718738fe2f42a4a31b20fe528528e319e2c43f8c112e22c5e8b323436cb90b53442f4658b31723042c4d119e2ac5a89f35c20c2a4e70e736c3286f1821f4638ab172166314d108333c22cb50671261e4518b535c33c658c11222d46d8429164698618a284284af0be194588b313a25c6b8b51725d8448bd08223c5d89713e2a4588619b635c528a11b213e30cc50d71866086d8e71165985599a708eb)
(k 9 27 0x32438cc318a2ac7387f1123443645e8e712636c558324bd2cc244c516a248438a718a24c294e317a2246d867956324739421ce30c3687391e26c6897209224c5e8c91ce30c4b93e3ac12423cb90492cc5a83713e3146b85b1d62344289512e708648eb1ae2e4678db17e38436cc515238ccd3044e9ae4e986294688559061563e8af09d19a328248db2d436c9709d17c30c2f87d14e36c688c72245d8578ab2842a4598a50db2ac5a8bb2342745598a1360de468c50ce1942f8c317624ce30609b63448f0a52fc30c6d837952274598bf14a38c5d8c718a5e8558629763645a8a918215c2fca5166344314688ab2bc38c8f0a518a5e99217e30c274b50ae1ac608990c3364318770b51325d8c51ae136284af05f23c3244c8c31ae1dc6c8d111e1bc971b616a598ab33c2a46083d9562944e8b307b2d44d82f97631c6d9ce11a3245589509d284668c513620c334c308738c36c4997a14e0be5a89b23c36c2f95e1c62f46098e33c911d66588b0d11c21c2618379ce17439ca71020de6d8658a11162045591a196294648fe1861fcd7087156628509821ce324b3035cc31fc4c86d1023444b8b12e42e436ce11b232c538c511a3048f0c51ae7185c8c311a25c2b8cb08f294324b31822c46c8e32f419639cc91ae30c6299e0c9204658650d2172588db12a35c558e10b13143e86288d1c21f4c30db1421645899e38c5e8d92bc1cc204e1156194418b91c619c6b8c10c922438ca508b39c0723b9960fa22ccf0cf17a3045388111e194739b22cc6397e3aca3)))))
(br 112
(br 109
(k 6 18 0x2c452887192244df0ab2a44094632c5b86710e3444889533434c6597a16e4c85b9861be5985788f19e324518571122cc618811562c4ad0d93141ec2bcad1622cc458991922942d8bd1a63149d1c61b25c8d7)
(br 104
(k 7 24 0x6f8ab0fa2d46689b0e212a518ad19232c334a50df0ca3346989527435c294d32042944e8ea0a2618e30cd1c634c6f90a09537c558d71c64486f88516a38c618811261d45289b1ae5c85e8a52cc2bc5d8ad19238c618b317e2c4408a114a678e70670b52fc598a51022b461891354334c5)
(br 98
(k 7 26 0xa31665b8a71161f4eb0922744a8d51c635c738b10b70d7364930d91ce4c8718d51ce29c7b0af0fa2c44c89116a2e44088d13a438cf09d32c364538b316a2ec4389b1922c49f09f1b22144c89519e24c7189709f2ec2c42bcd739c20c7195a13e598469961f4c105b8af28c6b86914a27c3d8cb13a2b44c8d51bc2ec24c970fe2cc618a30812bc2f8870d61bc508a71925f8448bf1361e46184e9462c45283b95e29c718d93343547589316e32cbd)
(br 94
(k 8 24 0x2fc3b8751521ec4f8450ab13e25c698852743347d0df22c11e4596e0f22cc4e90e14e37c830d329414a4f9821d63045b93616e5786f9ce166284658669a626c4f8579861224e8ab0df1966085794a19a37c950951964286f99229c739120af3046f8c91d626cad0559be304304ad0cd23c739620892fc588d51522bc408c30ea26c4987d14a3acb90b71d67185c89d14a22c4789f1361365986a9d634c608e3364192304b715a14e558c31022741dce316a21c758df07916e6584f96639cbb)
(k 9 25 0x1861e43c94a34c468b10d2126608508af13a2343b8a52b42b4c333c214a30c11be23433ccd1ae2c8588bf15a24c284cb2642044c8a11221a65294e19e284738bf12629cc90851be304d50cb2243ac588df075304b916a0ee3345286799637c588891aa35c508810a71ae1dc5a87d30c2d45590e16a30c930750bb1b4539721be35c3b93639cd90e714a18c4e8498d9354294870fa2843046a89d14a5186083e96e30c518da1822d4758d92b42b42b4c1146224438c31763646a90a1d65c9c60b139c5d8b91aa29c3e85f90e0d7304b70d72742dcd30df1b22d47387f1ec2c45a9420d51be304478672e43d8e31262fc2c8d71ce34c5099e324669161b237c5a8e714e1c62d46b8df1ce5f86b94a1be354870a132c2b45f8890a730c718871262746099a0b22c4618c10ad334438568b926c22c6908b29c30ce314a1823c8d70eb2fccf08919e6492a19e39c5f8d51ae1824e8b515a19624caf0c929c2b46588b1ae29cd307512634c2f92a12632c830930be2dcc30eb38c1826b8d512626c458bb1be38c739b24f81be578e71323046a9963ac698438eb2dc3e86996a14e39cb10d52e429c758b91565f85f8df1d63244e8b52ec37c5587909a24c37cc90ad2144a81eccb1361342a88d1a62149d0cb1263082fc4d2dc2fc4e91617e438538c615e5885f8ad2e42e437c8516e18cbb33c304304490be244578b71d634c668b116a528578b11a6354508b51722ece30df15a324588a3176334738b53646b95207537c4e8eb06f19e698d90ad324608c316a1425f82dca12c41545a8ab1b21a46194e0ca30c608ab14a284658a32342fc588b70ce49822ccf25432ce70b51d6438468931722d46f85a97e162608588b229c294a90a115a2c4831c61b212c608d32546185a90e13e254698b51362c4eb354b3)))))
(br 108
(k 9 31 0x324e32f4498d111a1d43f8b914230c2dc659d60a11662f4c31b624c4c84c9a217a2948d0d126c24c569926f85b84e8ad36c428c91521b62c4cb11a15a3984c95616e6185e94e1b64d8931a22e41d45b8ad11e2f42dcb9162126618358be2cc7184789d186559be5f8568df0c33244188f12a2f43ac9719636c3acab1323443d8c10eb11e294e30e327c38c8d0b729c38c6197e6282fc5889b1222945088737c568db18238c3ac618e332c2fcc90cb15a2f46d8e32dc10e758c51b61c43d8971722c4718ee1962b4628df17e1cc3d8c91b62147f04997e3ac8f35438c0be3c8e313e29c588c31963246d8bf1523445c9d65d87586f8cb2e45d8b713212e6d87594224c478658b70be2e4538db0f21cc4988d2fc598c915a3546099e1fc758df0f60ae5088f1a25b85b9760fe4d8730c929c2cc950990b337cbd0bd2240fa5b93e23407596626c9d2dc628d11765f85b8629d638c3988912a2345292607d2dcb104717e6185e8a325c3ac629961965c822c9d33c609ae0b7192718bf11e1fc38c971761c4438cb1ae30c548b913e36c2fc6b8c505a354428b117a1546d8a73acb504d8c31b614a6a88312a2b45089917e2ac2cc6b99216e10e61893162264558b91b62546488d13620c9d09933c5a85b8d7314eb17a3443d8618cf1722646a8bf18a16e6b84d8cb16223cb30cb15a3145c8d72441aa3c8db16e324588a71964284897a0b70ce559a26f8a91c6668284529c62dc4a8b10d12ac334db0e332419cc317a2445c83399e1fc4b98e11e27c658c511a2fc6b8479a23243f8b915a2f4618cf1b6698e7)
(br 106
(k 9 28 0x1a60d65785f0de3144c88f16a3243e89d19e284438870ea578a10972746289908d34c5484896a1645386519233cc10bb2f44f9c63346b8bf162186618b538c3485b0fa2943f85a9761c64b8891a61ae2f45289b1764185094e1421eccd08708935c4a8a72ac33c6992217a5f8578a70ab34c5d962091314c902b1421423c8c317e2ec4a8c914e2642297210a2941f85b09a1144389f05e1941a8ab1221a4498a119a30c468bb36c2f45785797622c3e8771421ae4982e4af12638c508852542ec8d09320c6285d99236cd137c34ccb15a1be3142b8910df2cc498cf17e2e4508bd13225c4e8ad16e2044d92a176598ab02e0ac278ad19e0925387110622c5b85f14a2042ccaf0a72a42dc9334c2bcc90bb1523145c8b11be116538a116e16c3788913a1ac498d3102324309821a66585484a9a62e44787719e2442e4699322843c889102324cd0a1156689ce1ce2a42f4b11421262dc648af14213e5e8cd2cc284b509f1922944a84f97a244408b11be34c4b8fa0fe2dc598d30ae3345a84d97a17a4b85995e6584a8a913e32c4d84d09612a6b8b710223c55976196274508751a625c4c8811526185b8c31622ec468ab0932f42a4b50c32644795a09f0ac6685f11e114224618c113620c671162dc488bb15e2642c4d329c1e43b8c316632426c5895a0f23246188f2043e8bd1a629c2bc5e8a1102324950c91124898a0671242bcbb05f13c418a10871d4458790bb30c2ec8f16a17a569a27581f4eb19215a598d71422f4558598d33143aca7132344618bb17e1ec4e8db0d71b60125f84e96a1b64d85d8c316a3285094e1426284e97a27cdf0eb2a419ccd19e304c7)
(br 104
(k 9 27 0x2d4b709f14621c6b8590e66386b9061463d84f8d322c2b4cb0b52344a8990ad16e33c6d98216e5e9c616a28c4187515a2f45c88713e264ab19a1fc5f8a90bd0e32bc34c5197e17e29883073324324d70bd29c5487195a0ea274508e32d46682bc8509929c4a88711e2d45497211e3f85e96e19634c5c8910b52545889916e10638ca704e9122c44c97e09a284499ae1520ca6b95e5584e84c97a6284285a90e2e44588f18a26c4c87f156678498e30ab35c4d8569922e438cb519e639be518c90ea2f42888317e1a64989f0da2741d8951962a429c2a48b156224428bd1462d435c3b0a214623c5f8cb18435caf02b2741cc528af24cc113621c15e528ab17e2cc438598ab28c2dcc90951923498e19223c6b8a713620c5c8bd12a588698b70ce23c6b8470222c44a8cb10e4683a8bd16e2d4578d716231c4d8b910e6684487516224c4e93204f3044198a33ce70db30c15613e5f8b31b633c7198217c1e49b0cf31417e678b518a478c912221c3242f4530cf1a42888f12a27c498990da17a324b90fe28429c4c8a12ac2e45f952314df0af2ec214c30990fa17e5288d12a0a2578831c61825a8719261b62f4df0e33140a4c90bd0fe2244a8db126324719021c62f4648bf1725585f986182669461be19cc70e307189f11cbd1922a4628a10c72ac23c7194a17a4c862906106618cd2b4eb)
(br 102
(k 9 32 0x304ab17230c6486197a2dc274a30bd05617c3089b11a26417c9d15e5d85d8c92d426c2e4cb142274128bb19e30c5e962738db14a1b613a5684f96213a36cbb09f2d4538cf0cf28c32c990a719e36c950a71465e85d82c96e28c538b90fa254c50e71122e44189913e2543e8cb08d2f46483e9b6608c33ac28c398bd19630c3d8b91262bc468c52fc658d71e4538c3142254328bd0c32245687b13a27c39cc90fa2bc5c86b1361745f8b7122294678db2a42dc2dc891461ae468831961143e8951422c4438a70ea1d6618bf0db2d411a5b87512a2d44f8bf186628759762a4578b915a33cb309316e2245d8c315e3245a8cf14a2fc598a70fa2e44c8db31c1825387314632c408738a72e435c9316e2b426ccf1b62c4598a518a2fcd30a917230c5f8cf0639864c85f91218639c6388719e2a44894617e648738f635c3145487718e2cc528599ae27c619960cb10a3c85b04a28c4f8d31421fc26c6b12a31c3787b1522346488736c36c6192e6f8e3)
(br 100
(k 9 25 0x13a5b8a311617a568bf14e2943c8cb12a1f44684e83098e2fc31cb514e1d46d88b0a514e568c330432c509a6146629c62bc2fc36cb118a18a5484e8f61965e8b506907e5286d8ca1b62b85a8bd0ee20c358db11a264cf06535c136678730ae35c5f94e0fa33c124c51162345393e528af18a1bc428570ca2fc518b10772842bca71a635c5e95a0520fcbb09317e34c6796e18a34c314b10b62b41249f19e2ec5a97215a2842ec7715e1bc388b50ea36c498a90ca618518bd0b21d45f8931b629c358bb13633cc737c2e4578284d32b42c89f16e32c428991b62d4588871262242d44986989f1b42a8851621344b85395a17457982568d30b72842149b0360f42689f19e2d44a8db09b1461548908b24c5887309b16e5798e1262bc4c98614e5f84b8b919e38c438bf12632c588c3112468c539c25c5a8d70ba1d44a8870e62244189313230c5f8af18e304ab0ad0990ad2f43e8590c61bc4e8870872fcdb1062ac698910af35c518578e717e2ac8f0751ae5b85a8d717a3045f9c62ec2bc588d31ce36c5584c9ae1365289509d2d4518bb2e434c35c9317a2bc2ec81122254468e7314162738bd0fa1b45a88f1761126f8af1ae659d603a9a6568bd1222342c8710ba1945c89916e32c5287d17e16e32c6d9d62ac6186d98216236c619ae1a62bc6b94e2ecb3)
(br 98
(k 8 22 0x14a1825f8d717631cc116e2cc659361a6459c61f44287f0719422043887f0de28c568719a64b8678831621c45b87f11e32c4f8d70e326cb50d713e5c8718b91ae5e8c31222bc1845b85c8b32f4678db11e19e1441ecbd1b6294cb0d31b63885c9761b633c9b17e1a62cc890c31962ccb109d35c2e4588bf0be33c6d86731cdf0e312e35c478830fe2dc4a8871862fc578c7182558a706104e98e2a4cb0fe23c588a115e14c3a8b91321662c45487f17a2bc5d8b91426f8a705d90613e658d71be6082a49d12e19c458bb15e204558a714a224c311a7385893622cd709b1fc2d8890fa1ae4a8bb15629c6386b95211a18c5c9ce16e2bc638df16a25c428ab24c1be6786b16a2345588512e29c588ad18e1542c49520c2dc126568c135c811661563044b8b715a2cc638871722ec3e9c61c6618588691ce0d2718c711a2b45589b10229c3e97a16238c6086311235c568c334ceb)
(br 62
(k 8 27 0x951be34c6d82f4bf0c132c4c86993a19c638af1b62ac6186093627c418b333c37c5e8c319e36c4f94a17e1967589918620c6989d18e37c790254e31b637cc114627ca90c71d61d66d89916630c6f8a71a65682d4578bf1a62246f8390ba27c569c632cb707595a1b64f89b1261ec3aca101221c5285799e17e458679461c44185f8c317a2b45a8608a333c3047110634c6d9c61c62bcb70df31c559621962b43f84916a2245989901220c2e8b718637c6d9ae5f8af10220c4f8a911e0045187914a3ac32c750fe2745383498e36c2fc6f9822d42146d98624c25436ca535c31c5f8c319635c478790ea28c498a12dc3046f99e1be599721b632c6f87515631c3d80911620c428b716a34cbb)
(br 96
(k 8 29 0x2744f8a71465e88510212e29c4f9a62e44983a89314a0cc41891186124508bd32c20cab0a72fc388af16a1ae5b8b111a2cc4d8cf06986910e2d45084939c5e8a50e217e6d88b17230c4685295e14e5586996e1ce0ea4a8b71b62845c85894a2b4d70b51422bc5288d1722144f86d92614a698c317a679d6738a703220c5b8a90ee1d4588950e22ac35cd313e2bc5c8bf10a32c4788d10233c5689b1665d8738c31620a130c830d62fc6586996a2dc5c8a713226c598cf1ae638284c31660de1c45797a29c6588f13612a5a8bf16e0ba294d30d316a2f4618da1724684695a17e2b4638b336c2d45b87115e234618a915a34c4d99e718df)
(br 117
(k 8 27 0x1d4cb11a34c5d85112e28c5687393618e458db07395a32c6393217e2bca50d717e2ec6391e18621c458659c62442cc9f0bf2b45186191a294244468a515a5d9be1ae2fc33ca11c61624985f9661ce1342888d16e26c49873966658658e219638c8904a996438ad08b1ae2dcc70cf29c32c850cf1ae31c5394a36cb50931ce5584e8e31b61c46b8c717633c5088b16e244558d30e32b4a90fe15a39c29ca30e337c5586d96a176678638cf15e25c4989f1c65b86f8b70df2a44f8b513638c8d0e316230c4c8d315a31c5a8b71466583084c9c627c6788316a31c539ae5c94e2ac4e8950c61fc5885d1762bc488931c631c508b91020e2518ad0e715a6d86f8db1c6468b31360ad39c678731666985f8cf1462cc6d89b1a62b4318bb13a4c89f0df0f2264638b311a34c4f8a732cbd)
(k 9 32 0x6585c9c624c59852897132558a915a19638c509862ec2b4a713e26cdf06f8ad22c5798e1be5b85d9020cb2e4d30bb1962fc508ad33c0b337c21ccb13e2ec6983f1365e8ad10231c5d04985687138c1b87f0bb2841c66f95e1564b8b92f45a8cb14e27c3a89b11e28c6788118e6b8558b538c478350621cc4b86f91634c38ccf15a1be5c89f0e32bc1b89b2f4538891762a437c5d8b31562dc328891a6638811542fc610489be2fc598a10fe26c068810e32b4518b70df33c698cb21431c38c488a51562a43b85592e2bc4f97a26c59831cbd10e2cc388cb11625c4f96a2ec32cb715a15c0ab2f44c8c712e16c5d9c60f4578b70ea2b45188f1362d4d70b933c3f8811a64e832c618cf14e2844b8a313e19e578bb03a26cbd0a534c274518b319634cd70a91c61b44581d12e2944f8ad1a65a8811561848d0bf0439c61c65c8c70c72642f8770e32242fc8d17627cbd0bd2bc4d87196a1be6786110217269825cdf14a12c4389b1762041687f0622845588f14631c368b519633cd714e2cc5492a30c438791220b411c8519631c2e497176184509be20c32cad0e32d438ca30df2a42e49f0df2cc37ca714a2dc498651021c6254568c307e13c2f86f0ca20c4089315229c4f8c716a2fcd30d335c4d8cf2c435cdb0b312a22c4f88112e284718cf0df15a2c4658a931c5189909515233c5d8cb18e698559ae36c2b46f81d01221c528b514633c588ab1522fc6b8e30569a62d4588bf1566386f8d30df2c49d0679a64d89f0a11ae5b820c599be38c368d719e2c4bb0679be2ec22cc71ae3881e86998e1cc5889d1522fcdb2f45385b834cdb28c568a516a1c44b8931c61a46586999e2744a8a917617a32c679be0df32c5e8a113624c408a31c64186790e0b737c5e9621be5f89f2e4e7)))))))))))))),
(br 115
(br 117
(k 9 28 0x4d8478db2bc618488db29c2f4870af26436cab12a35c35cb50c517a5986f99e2f8a518e28c1a9aa304568bd0ad28c28c890891f44688f18633c2ccdf089162538698d1192224618731ae2acdb0c31b429ca918e2486a86a95624c6b8cf11a28c35c518db1be5384098619231c688d51be478518d526c36c698bd1a224c5492e3a8278cf14e36c638399522cc648c32fc17c3a8599aa3245a8d319e28c638df27caf264bf1562e44989b0db28c35c449aa1a636c5792e0c734c5b0bf1aa35c4f0d519e2f44d8c630c2bc258d329c28c618871821ec578c50ec5884c8d31864e8c92b44989b14630c588d719e1aa28c6f94a0da6d80b0932e4328a709a1722242387d18a28c6a8d714e2285e092324618d717e2142784313a33837c448ea34c6b8670de18c438c914e4f8248af0da27c5f89d2cc354124df1462b42b8bd13a10c4f9061986b89f1663543d84f9921924885990e2644b8a31862fc5c89b0b933c698ad18e6584a83a96233c4387b0b316435c9f0671263186098628c314c90633444786493619e28c4d8730f623c6184529429c688c92fc2acad1b61be2ccc70b1186324478a51461865686518e29c830649465e85e8ad34c2b4a922c1f45e86a932294198c31723143a8a917e13a5797613e1ae608c312e2e4598c92dc27c5c8b118a3445589917a2ec678c9186668a1)
(br 114
(k 8 29 0x1165693a2a4384a308526c3e88d15e254538ab14a27c2e4bf08d1cc3849716a2242545c8ad14e608399221be5886f8c113e22c5a89115e2c45587097e1324d98a1826684c8a30bd2a42dcc119a4785588b13630c398951061e43788f14e28c23c3e8bf2a46689916e25c2a44095a2ec2446290e1561d4a50ab18a18c4c8a515a1945a9826585285996e30c4f8529362fc388bb1c2638124ad19a6784789f0b7264258a904e0d6518810f229c288950ea294264c10fa17c6789d03a98231c678b332cd10c10b30da1745f8c532c224458b312e204349461666384b8a330c5885f9721824f8538710f65786199a648a1)
(br 111
(k 7 23 0x1961e45f89d0ea172568a71d226c5185c9022dc4f8b11b61726985998613229c548b133445833c9514e36c5289313e22c2cc8913a2c4669aa10209917cdb1222e4588750fe2ec5789f19a0f2458cf0e212226c690b3116204891d2628618b917e29c528c51d21665d8890ca2dc2c4cd089172698388bb2645a83d99e5e8598e914a20c5f87f12626c408db1c2638a1)
(br 105
(k 8 29 0x1825384d0fa1564981d0e61743f829cc1132224498c31567687b0ad0f65787694a2345b89b08b0ab3b474873136638598cb1825c8d70569da488244810b22cc748b914a1da5488b09a1746087b18e2dc568c90fa5a829c42982324598b527c1ac608ad0f21825587b11a31c4d8d50c922c0d65689b18435ca90972e4bd0890ab2a44587911a25c6a86097a244248659662e4bb05d9aa102748ad0813242f47b0e927c638ab33c18e184b70932d4578a515a26c2ece90e222c428ed05a9162ec6b8972a42244f8ed1d25584b87f1d23b4910c7324950bb0bd2cc5b81b89b11a5c8a918631c578a719227c499b60be31c3a8b30e21ac2dcaf0f2116558a907524c1ac3f9961562bca70a709f2accd054966468578cd1922f4529726884183e8ed324578511662ac488bb0af2e44985b91a27c3c8cf1ae718a1)
(br 80
(k 0 0 0x0)
(br 109
(k 3 5 0x30cc719227446899)
(br 89
(k 6 29 0x748910da18c2a85893a26c618e108b3245b84591e1025f84599e13c2dc730ce116518518b73443c8638e31c230c4b8d12bc768639522645c8d513e2f46b8a7)
(br 69
(k 8 28 0x639d218e718299921d431cad11a2547087b0ad25c408638c92f42f4a30f21c255831ce930c31ced0c72fc28cd10e31921940c89517e0f4688751862ec2a8790c23844b95e2a4278a71ae35413e2fc6b9c2204648498c529c2fc8f0499925b8349aa3b42b4ab04b0af1b45a9a21563145f88912a23c708d131c2ec5e87098e3b46a89d102344224b510e14a29c479c63247f0558fe3544b8c51a235ca906498e2a45e8d11ae354a30478e635c408ab15a24c438a330c2746387f13e17c4a8c916a064448d712e384628a91866598212638c3a85115617c438c51d232c278bb1122b4708670b629c6a8d72443a4cf)
(k 9 29 0xd132c5e8ed1c61bc5c83c94e314358870679d238c6a95e1964686698618a33c718bd1da5682bcd12dc2e4718d7162384628d506232c5e83d0922143c9760af27c5d8c514e18a688bd19e16c5686d1023b46b8c31c238c9d1925789f0b62345c8d10fa30c5e8cb17601a2ac3486315a29c334d1186314648d51e42ac658d10e61fc3110a3b4448431c238c6b9521d230c658b9126324218a91c62445789e19e3446a8e119638c5e8a91761e4a314a16e3a4718e11962945e8a90b61cc5d89d1465a8bf0bb1aa384658b901e10c568870da314538ab04e9c229c6b8e90e12c41ccb50a73343f8b727c27c6a9461766186199219a2b44080b0d214c1f44794e13e438499c2354558990d5314748bf0ae17e354bb1ae5485b8cd1563a4528b51c22b4518c92f41e4558b11061445e87316a294568b714e2a4578d51927683987919a3a44a83c97e0be1e8558ca19a5788516a28c3b4b70bf35cd10bb13a2fc5286196e3b425cc90b124c2a48f15a0c632ca716a17613caf1467198215a20c2c4cb1862f45287512613a6888915214c6488f1462ac1466186496a0d44486f0a33b44f8b71561c6628548b52fc2b428c5d29428cd10830c521c7189532cc11360b7274748d1146324479221cc304688c90ea2545584319e2b4668b107b3a44685b8e911a2fc718e61d26283f98615a304a90d1274af0b71963a43984f1462ac3f8a92ec7098e0b71563147688f1ae2f47187196206b162559a2668669862945f8a917630467)))))))))
(br 117
(br 107
(k 8 35 0x1462dc4885f12a27c6a88f1061f4668b50932ac24ccf12e2245885894e0932743e8a71462d44b8672e40d52dc9314a2c47f0cd2cc2dc3e97636c2784598e2fc698c111a2642dc5a8db1722644a8c914634c718698cf1c65885a95a15a3e84e9be3546390a0cf3144f8489b62944a8d313629c5f86096618a6a8ad0b72ec254b102b18a638e32bc254598bb16e29c24ccf19a37ccb03b97233c5986306e20c4d8a51122fc748cb1621d43087d12e2345a8c909228c4c85992a14a628bb364768a1)
(br 106
(k 8 23 0xe909f214588ad06a36431caf07d2ecad1d22ac3b8a50da2a4458d91324787497a186708748d30a631c578c3106384318571923d8b703e97a27c648bb16a31c268d914a2dc9b0e913e2dc4e92a14e6f87483895e186408d91362a4448df049176488c90d92dc708c10af17a5898a1b23344789f16e1d23244492618a5785791a0925e8669761766f86684f9d2619660990ce248e909e1d44e8a9116254609a21661bc2247d16a2dc6987515e2b42b4c332c768a1)
(br 102
(k 8 34 0x1b6428c32dc388bd1d2344538cf1c24e8e318a28c4b92e4b98a1d4558710b20fc2b88313e26c678991a23842dcc30cf28c3e8598971a221c5189f18c2dc5d11a1b2648618d11c23d87491e1266d84697217e28c678a72f42f4b10c318a36c6895a38c67019c9d1b224c5a8992dc3888f0fa28c538b11c230c568971c66585687097e2e4688e31862342fccb0d118c478b10d136c2244f8ca14e254b3053926628708c913e234618db14a28cb7304768a1)
(br 99
(k 6 27 0x3e86997a32c219be2642d8771721646d8190da2d4328890de2dc478b306b32c348c3126344749160a50ac718c91a2064128bd1962b4af1c23b45d8a1)
(k 9 33 0x29c6c8d10e134c648559c620428ce91321acd11c629c588e11b23046583f1921d4af0d91621fc538ab2cc29c6990a15e32c438531b206c0f8690fa23c648d314e4e8538872a42d8688ab2d43646587094e274688b31c64d85789f24c1d25e8751562c43789b16629c4388513a2a42d88312623cdb0b31c615e708b51b65286091219229c658d91b6294448932ec1a65785690e6182b4c90e32e4708a71762542ece90bb2346986196632cb70db17a2c4528bb11230c718a71a24b82acd110623c498589c6384748578bd2e4448748e326c2f48d0bd2542f4748bb29c30cb308716a324408bd14e2a4cb0c32dc344274c317a25c708cb2142a46d94a6f84e88912a36c408a314a1c46489b13e2ac4c86596e3a4538589c21be5483a89d3442bcd30ad0e230c2789b1120fc3e8751662ec688491466c8598b71be10a708e31363446d96a1c61fc6886b0ea2a4648d90b520c4084e8de09537cab10a29c708d30872c46d84d84e9967497a5f84a8df14a1cc4785c8529622545b8a31be4285c8c11c220c588970fe22c3e81f08e2d85899614a2e4519262ac2c4469860e1196608d12fc2bcbb0ab3640ea5c852916204428ab14e2dc4a8bf1c6182688588b73a46993a0be0ac7185b0d22345289f1a22ac6c89d12636c5c96a12a27c6d89b1960be2a87714e0fc688c106611c4089d0a705532c688e30ac5483a4552e42ec970e32fc134d30a33645297a678ed0930ad3642dc851561d43288314626c5985b9163a45487494e2c43a4bd0b73243a4d104a8b12f44988734c2f468863102274488fa304344648409d236426ce107521c364b70912ec3449509b2ac588519162e42c4c12bc294688890d22ac608b717230ccf063102294748bd12a116588490fa20c2f45b0b116628c3f92e15e3a8518e9166328578b72ec2c4c319e2a4df1da628a1)))))
(br 113
(br 111
(k 8 25 0x3945f85d9aa1ec6b89513a23c4f8579621aa548588e51aa4b8328bd13e658224bd11e27c588a70893544086a9520e22f4cb1325589b0b72d40f25e8950b22c4254b50bd16c354970791063b8598b51722dc5597e1aa4785e9ae26c659860bf1ca244cb10a274618589522646b88f1aa2d47d06a9ca4981624386b2f4408a913e5684d88333c21c2d4b911a32c3c89b0b528c3b89f10a1c44a85b8ab34c1844f87735cd10890ca2b43e85b9ae156688a913632c4f8d512a6c8e908b13a1ac378cb12633c4f8e91363443f84f1b2638a1)
(k 9 36 0x30c1e4b70932fc648a70b73542148116217a548b30bf0565786293236c2bc5f91e1362946d91a14a2fc618c51924b8314c928c3a42a4c317a28c4987d16e3146d89932c2d46d8b92b42e4618bf35ce51a233c3f86d8769722ec2bcc313a2545885c98a19630ce511e3a430ccf08d2b42bc1cccf1ca1c4598c52fc32c6505295e5e83588315a2fc4d8b30fe3a44c8e51aa36cb50b51b621c528d51762645f8cb28c17a678b51ca29c6a8931161165f84798636cc9304112748e518a11a5987d0c521c3b49719e1d24f8769961ca5286095211e6d8a30234cb14a2f4b92b42443888119626c538b91ca2b44f8cf14a3b44e8db15228caf09714a1663f8609d239432cbd0873b45184398a2ec6d97e1723a43289735c6884e89317a27c298a30e635c728a50de29c568d10c12a41cccf17e6498e28412e2dc0dc529261f43285a90a18c6185f9662ec2dcbd1aa6084993a2844888913e21c539c20cb11e0fa5789f13a2b46d8579762fc6b86598615a32cc5394394b31c21fc5e8ed142344678992acb70e218c2f86f162154548c11122e4408d50b622c3c8990f61aa4289b10e1aa678c717e1aa33c1dcc124c304688cf1aa3f85493e1461f4528b91ae354c50d52ec27c5299608535c6a8b914a31c6799210a1464984c9962ec4f891136234648af3b4214768cb1aa19c5b8d115e24c6b8bb14a558a11ca6982fcc51a62dc5188310225428cc90c525c2b48d0d3224324a70d31c2588a90bf16e34c9d0730fa1625f8bb1522cc708db12a5a8728e11a65585e85b9aa27c728db18e4d85f85f86310e648ab32c1b65a8ab15a384548b317a314638469a65283c8d33441f45f88113e0dc398b317621c7289914e3145288b12e16e518951922246388d35c2fc728c91a62944d8649aa2545984389b14a27c7285d0b203c588d512a5e88d04796e294d709e28c2b4d11b638463922284d9))
(br 111
(br 116
(k 0 0 0x0)
(br 80
(k 0 0 0x0)
(br 99
(k 6 21 0x7d3b4b90bd30c6a8b30d21c4408cf1a22ec2789313636422cdb0b915a2dc388d10ea33c5e84f1b2648689ae0bd2e44d88d1862cc628ed16a334278d92643f8e1)
(br 103
(k 7 28 0x6c893132568810a32ac5486f11226c3848d1ca1b63d8570a92142b49d0ad2d4458649762f46a86d82b4af384728bd1b2598598e11924787092a30c2944b8d915630c4585f16a2f46d99609f15e648d31662d44c84c986354c50ad19a27c20c8b17634c648cb1863145e9721763242988113a28c5581596a192568b70af172538c517a364d1)
(br 85
(k 8 27 0x3647097e1965c8c312e5e8a91ca1c23e85f92a1b2578650e12945a86c8b112a2b43287d15214c5189f33430c810750be364728a310222c890bf24c29c6c9322ec29cd30e12dc1965c85c9b230c498d30951621945397a2045d8990c32d45b9da196384254cd0ca264538d31023949b0b313632c698bb1ca3b4db06517a1443a8bf0be20c348931362bc3e8951da172618599b66a8538bb1a62442d9ae15e35421c5c97a3642fcb710235c1847514e1c22ec9307514e11c6a8e11fc35c9f09505f3345c8d314e658378bd2d4354538d7264d1)
(k 9 30 0x650c936c6695a32c5a8bf1925e9a61267680515236ca50262ec1988516e2d4c50970bb3242588d19a3845a9060c50e132ca51ec18a32c5d8bf12e528ad16e6b8224c51622dc5a87709a36c6c8921263149b0db16e538990588af314294ed1261226d88d13635c5386b86516236c6289b2dc32c6999a598598329da36c538b516e3246b93e0572645480911a2b46d86f136364338b11163344f8b730c1c25e8ad21c6886c8bb1963143e88514a36c698ed15a16e35c9309b324314870db1366185294e1da4c86d89b026004328270ae1c45188b1322ec468419862bc6c8bd1da35c698a72cc30c4c8b31461fc6986294a2dc36cc91ae1a4688a725c810db0ed30c4885994a1942cca910229c5d8599a61b63e85d92a2bc30cd709f38435c578933445e8598a914a27c648bd1ae344204af314d50bf0db324618d90952f436c5a96616a24c6c8af17a254549aa17e3246c87f12a30c518b307d2d47696219a3245f8d715e1aa5a8d31b22f4890b31962546b8e119a344970448ce2bc7287f1162f4a523c36c6c8d109109126c688991122146585f1663945886594a5f82d4b304b2645b8b10fa2b4728691da354c306c9862244a8a71da394568b518a354d70cb1a22b46b86518a3945a8890491164f83c96e1a22c4538b71b63d85b97a11676832889294c90499a23245e9c234c9d0b718a18a16221ccb0b734428cd90ca116568632f416e6894e1624f8688579461026289d0ce0ee3445899613e4784091214a419922d42fca90c51927285e8d1264214658b511a2a43f85f15a2245297618a2c4b30bd0b3214578d90a727c2fc57976176628b51926a8518d913e2bc5a8bf19a324ed06290a1626c88115a116728a90de35417cbb11e3b4394628191da21c568d52f4c30bd15e3546c8b50c62244e85199617e344bb0d92cc21c3d849324324b7384b9))))))
(br 109
(k 9 26 0x458d50d635c2788917a638e10e61c25b8639622bc31c709920af31c7089f1da35ca90fa2946188d0b91d21262bc970af2a44e8830ed31410e428af2fc294bd12a1d2638991a21da5b8d519235c6198226ccb11e2dc25cc51523046886195a33c59833ce11a40f27093a0973848917235c408bb13e4488f13e2a4598630da2e42f8750fe15e5183c8bd15e608318731461b46b87f25c22483122204499da1da6a8c719266833c670be0dc33c8b11a274258c313e1e44d88116e2ec23c23ca518e2b4438973a433cc91823445f9b20d5364498cf15225424ced15e3345984a97a1da3e8b70cd384314668b9182384748c71aa364750e912e17e608a90732cc3d8d50bf2e45b90a324689a60f2384568751461362dc6c9061c25486c8e122c498418e127c20cbb0a3152658618e12243149506f29c26c538c31c2254d70d733c28c7095e11e15a6088914e3144889d16e33c6a91a19a14a618b917635c5e8af2cc2b42b4af14a364708c50e1166254628a730c29cb125c354658ad176314538e11ae196408659121aa48956728a1)
(br 107
(k 9 26 0xd10d12b4214c10c22ac5f8b50cf364518569162f43445897232c2e4990a50a533c688b90a31f420c9f1261822d4ad0ad29c6389113a2ac5f986728d318a3243f8b7072926314568cf07527c1d49533c5a89f10e1c44c8671aa4185d90a2442d8a713628c2fc6c88713616c5689709327c228c917621427ccb12413e33c4a98216a6a86c97221c2e4cb17c304678c315a2e4178c91962bc5d87723c12a33c4f8c93046a8e506210a5a86790e458628cf2dc2e44989513e2bc4c87119217c678b7196558478d53442b42dcc1176224658a734ce104697232c3989510615a70832cc734c25c5597626c31c810b92cc2b491116172688658e11022cc698d11222b834ccb2f42d4688871724c85a98a09334ccd1921665b8cf3b422c2345a95e0922a8bf0ed34c5c85b12221c25c9315617a528750890e22045b8a714623c2f45a94a1323a825cbd16a1ec5d0a521c15c4c91a1064a8933642d4608bd13a3245189317233c5f90a10a364244af0a225c3d8830830ae6184286210a4382890215a558649262fcc709d16e1b25789305b214218a30c91b22b4c709f2f43446085b19e2a83b4c72444c8bf12e30c6d04488f1722ccb512a2ac4b8a517a32467996192214499aa748a1)
(br 105
(k 9 30 0x334334af09b364688c50bb33c1d4c10c10c222cc70ad0cd24c5795218e29c479561325b8578b712e2d42f88315a214488d519e26c68962182162628451762dc4889915a1ec4b8af18e354bf0cf17e2ac628891b20d22146c94e2dca50cd14a22c4b8bf0a61fccb3a4508bd1922cc14e6a8b31a216a2cc7b0b73042fc5793e30c354598cd2542b4d90cd16e354428950972246c8c31362c45f97a14e14e498731863645789f15a17e4b86a91e15a6488b14a678a13841d232ca505712e5689509518c2b49f095144618749020ca4284a8fa1965e8a90b618a32c588af14a4485889109e2bca30cb1862f4538ad1764783893205d92215cc519a3644d96632432c2a49f1661ac5389916a28c29ccd11e13e4d84d97a324c106c8332b4448438ea2545789b14a2f46185f0931024598e12a0fa628d907d2c43a48f0b131c528b30af26c6185897a324ab0a710a116498bb1062cc5f8ab1363242b4bd18a678a13b4499d22b433c850e92344586b0e93643a4970cf294518b117e1b26387d1322ac354b70cd32c334c51121fc5e8a1186324688b315e5c8e5)
(br 103
(k 9 28 0xc50b33246186f12e1f4528d109b0a930c6887b1262b46085f0ca658d505895e3648d1121924784d89d14a196618cd1923145897e284e517229c254568491721b45f85795232c6488d13e23c4988b09516e09a1e4bf162186568af0ad29416cc9172608428ad29c1d41d4c913e2c43c88319a2344a9b210a1d44188719a30c1dcad16e27c5f8cb2ec22c32c9d15a2ec628a51122dc4d8bf11a598d1142708428b90b92646a8c7166102468830f62c46885f96e12e4588f0b7324508c30e51aa1aa668c916e162548ad06f2ec5095e1523242f87f1422c45c89f32c3045f8a129ce906083e86532c628d115a23c1a4568c313a2346087b21ce513e18a588a30e6284428b919a31c5396a176669d22743c8710c93043d88b11e29456874986234588b91963443e88717e364508c51662d46397a15a25c708b30cb2fc3c865956102324e50e12ec364364392e4518e910a294618bd1361162e4708e531c2145e87494a2e4394cb18a2d42ec6295635451982284ed)
(br 101
(k 9 30 0xc515a1bc408ab06f2f44e8d91120ee4a84990e0be288628cd19c2f4570a51a225c438d90a628c5595e0f62f4bf30c30c1f49318a18a5588f0a50de30c950c32fc5e99231c2a42bcd11b26a8498ab07709d1245e8bf1b226c6689730c5788f0ca31c1f4569aa489ca2e43f89f06098a1663049f0bd224548ab0ad19a6a8538fe19a5f81e4cd2942fcb90c119a2ac5f95e14e1b2378890e61e45c893194314608cd1aa3186c89719a3d8d10a717e4788738438427c6888f1466c8e505e13e344638d61a22fc264ad2745e8728d115e418568e11cc234950ad2cc1a22fc4b89d364728b32ac2e42e44889b13e22c328733645e8fe14a27cbb0b91821643f86711a17c5e8e113e448639261ca2b45f84717a19c5d88b1265a8488e515e628728d91726a8528b51c21fc4f88f30ced0559da31c2cc244c31b22f45d9ca19a498418931662ac810d92fc2cca91121fc2a4628b311222c5f8873841ca6c89b0e624c448c31225a899172324b70ed1b22e46a8091122d4608c90e61d45787b152314598a719a5885284e9da29c5584f0be1ec628af1762f4498bf0c311a2d45989d1262ac08a5289d2fc25c653943647f09d27c13a21cb50b52bc314ab0ed2fc4986112e2a4728e131c1bc2b8ab16626c328b916e24c589921523442dc911362342f8e109e17e4f8558d116e26c3687b2642cc5587b14a2fc6392614a5a85589715e2d47f0e52f41523c9722ec1dc688bf05e2546289b0671ec4183395e3849d33426c19cb5116344538b717e2a4708af1762c4618339b23b46391e748a1)
(br 99
(k 7 26 0x112578b519211a458c31721dc4a85793a1924283b97e748c10852b4528bd136344214c3324388d50f62dc2e45799a1924a85c94a10a56874956172588618ad234264c517a18a5f85c9360b924c3245b90a3545e9820993246a9a27287488517a3144d8d11864b8749521ca1265c8b50fe3546889b0be2944a89108d1322e4af0d525c344a91822b439430ce91a22fc8517a768608ab17e10c368c9364508e1)
(br 97
(k 8 24 0x2a41ecad10e24c448b916618a518cd0a3324528ab18219a304468af14a27437875192689ca2c4478d50a30953541dcad15e2241dcc116e0de5c8588b223c354354c118a17c488b52f4354568af0831e45389110e2c4648b717e5982cce53443543a8b71462d4274910c517a4b8d117e1465593e708a106c94a27c598ab0bd25c588b70e52b4578579c23242d48f0bd11a27cd50911525f8a13a42cccd1522c4b714a3445d85f05e1dc4585b9ca1fc5e881172093394ad1d228c558b51aa284ed)
(br 118
(k 8 23 0x3345e8d10ab394588e912a1dc4989d05293614a668c913e6c86c8d12a4334a30b11820ce7087094a2541e44a84f2445483c8a924c4e8a3224334c50499b26a82dc709821d22e4d909f214384a509719a6a84a9521d23549306c9823a46a8812ac629661d23946c8a32345a84484d8b3334518669923646a87284d99a3842b8d913a324b90d91c25382e4cd1b2498558c116619a648d91aa2d44e899116244e90e109b1d2608e51b2264469521823647d0d925429455891192384d12bc3942cc459b22d45385994a5684e8c11322ac408d90a718a13e6099213e10a608860c53848d0731923449b0e1136588649522942ac6488d254334528990e62a44188d18a5983645889916e7095a14a5a8912ec2dc558991021b26a86c93a13a588b514a1b228cb90a32bc314bb0ab21c2e4588e11022945d95a0d624c578a31722a4628e114e2ac568b13a416e6c9a25f8a1)
(k 9 32 0x2ec1821dcbb3143d8ab16a244294b719a1666c8568cd1b21642f87b2f424c5a92a0d919a628c612e2dca90bf19a648668d9146354a70bb0c13142eca316e3545688327c2b42dccd18a438608bf0a7364b90cd3445080b11361bc4f926608832fc548d9132214e108929c458510d2364308771321c2388a9354318388e125c2acc510e1c26886a902172314bd0bf2743148d0e11aa1c46689518a21c688d90c20dc3189d1323d86295a1623444f8bd2d4224568c92cc3647081b0be1dc4a8b518a2345986710a48829cd51b22b4518bd1c22cc688a910e578628d90c52e42f4d51562bc2e4870ab244468b111e254548bb09317a2a42f4b919a29c6288715e708458bb18a364ad1660b3102364108a92e4578d514e2ec4a86096a2346287b344b707517e16a6494a284e506297e364254bd073344568d50c619a7085b8891aa3846c9361ca358294d910a2bc870bf2c42145e8d927c0ad15e5f8a50f6628d11ca3645488b24c2dc6c84314a134458ad0f617c428c11aa384b90bd0de22c6c92e1ca0a23042dca53345c8669c21a24b8b10c52bc384890c61366c8729aa0bf24c6b0d922c2bc7b14c2fc498bd1a23546c93213a5a86c85b8bd1c21d4558b515e2446c8ad0f617c5199a4786c8b90af3946a8e129c2bc478c51aa0ea1bc6a84d96a244518c512e344cd04086f106668669a2126728a716219a18a4988d2e44b93e3841262bc5299a394bf0d90792043f88b17e254538990b93143649d1622945186f112384b72cc2dc5a88910a2943788b1aa2b45885d13a3146885797a648648729aa344568648fe2643248112a1aa5a8609522dc4885e89508127c5b83995e11c5687b1722946a82acaf1fc598b533429c558cd36429c688d909b3345b8a91c247976284e9))))))))))))),
(br 116
(br 118
(k 8 24 0xc3224708d71721aa498b30cb172438cf31c5d89f13623c508a50a10c323c21c529622144085f19e2fc5181095629c578bb12e6982d4d318e2cc4185888b2ac264a70d3234548b736411a33c639a62e44f89b1b6384ad07f16a23c448af3145e85d9a21c22cc244db1a633c528b91421a6538639620e120c6795a1421dc4f97614229c5a8551062ac9b1a26084b8af10a2745a87712623c328c51322e46a8951626484f84e96e1425f82cc518bd2145b95e2d4384c70448b64a85d9923142849309334c2dc598d312a2a43b8a518a1125191e1265c83384f98234c9b0af354cd)
(br 114
(k 8 27 0x354448e22fccb18e3aca70bd28c1c49f0a72cc4e8b10990a65c8528b90d62844383f0a62c43d0491d6334308810de3485c8cd0af20c758a72dc2dc7592a0e219a578cb25c294ab06699e0fa5f8eb14a2ac588c91fc2dc284cd19e23c4086b1561926a8bd1d64687585e97e1422744a9962ac348a319e2cc589360452fc678b712221c588af146354758b92a42dc1947586932c5d82293a2c4234b313e2e4b50a71c63ac5e8bb1622ccad0eb13e2943f87d08933c5c8bd1622a4648b53042bc25ccb16a28c2bcc90ea2344f8c10e32f4408c715a618234bd17e134418710ab29c608810d62642bcc907595e478718b921c38ccd16a15630c5a8bd11e6598a1023ac5a8cb1922843ac648c32ec6685996e314d10b50ea2044c8971262c42ccb71562b4468d517a284d9)
(br 108
(k 8 24 0x1a62cc17cd31362c4c11123443f8990b514e26cbd08d28c479ae12e5d8ab15a39cb31162f4308810c636c7588f0aa344328a91121f47398a16639c750a521c35c698b309f17a35c588691d62eca518a21c35cb511229c4d8ab1ce5b85b88912a0ec2b8651d6314558871ce23c4b8811666186187f18a2b45b8891ce21c488bb31c27c2e45a8eb2ec588e71422cc628890a530c639aa0b719c5c8b318a1f4688570fe2a45e8bb16a668458cd14a274438d716a29c6d8c312e23ccb)
(br 102
(k 8 25 0x26c698d503d2944489109b2a4648670af2d41826789f11219c8704d93e5985a89b2342a4e10b31a639c5796e1ce5586789f0b719e598a917a5c85e885176254739a21c226c4f8b316e3ac7398a1ce2dc5986713e2446991e16a2a44d8c10bb384558d125c3545e8bf146254468d116e384488b511e2945485798a1a6278971923f8e304690233c448598f6244558c51c62d45d8e112e638678bd08d2cc6885e97e0be3f895152314284c71c2132234628e12bc3acb71c634c9d0d10ce24c488b318e31431caf1d604325c738c516620c348eb1362846993a38ccb)
(br 96
(k 8 22 0x5f90a1624988914217e6d88b1c61a65a8971c22f46185d8a70c338c29cd30c328c448289262c45688716a314e705397a64812e569c239c5889f18a10a5f8a90bd1dc4a8eb1b6579a2224234db0ee2b44a8550d61c45f8b90a529c4e86896616a6486d9461a24d83a9621a2698588b315a29c519866b8628d71a62c46d8619c61022fc7d0c32342fcab1721ce4986d8e711a4a8a70d72cc1c4408a73247098e10a2f4498a10761a6224a70bd15a2787194609a5784e9720de6d8bb0af27c6386b8eb1a627c5f9620fe2ec4988112a21c1c8971462a44e8b11b629ca50a7324cf)
(k 9 29 0xd51a20ce678b712a3142dc4289f27433ccb17e758cb2fc718db1362e44b80f15630c488c514e19c458d514635c308e72a43e8468d516211a33c16cb11aa2cc558cb0b739c354c30b927c6707f0e22346b8e70ba2cc448d527430c1bce7172174758d72a439c558811522542a87f1d6274c50e715232c5c8b104a1ec7585315629cbf31c0b12a48518e162498469421625288f1b618e36c8b0b90a12a46b84f1742e4950a118e1bc268590f624c7f0a11ce688498950c739c428c32ac2fc9f0539262646a8bf13e294c50b113e314638d70fe659a61a623c1f4c91b633c36c639ae18a4186494e1ae13a6488f17e5086b93e1863acb30eb12234c4b8ab1621a6548bf08e27c2d86999e24c2fc508cf13e4c9aa1d6214738d722c18a174c719e35c6d88b32c234e32bc34ce10671162845b8c519639c3e86a88f13e35cd302b224344970eb2a4578658d71aa2cc3789909329c35cc909f25c5498e12a284578a9196618479c21c218e488a11a22a46a89b12a28c478b114a71820c5887131c538d71aa21c108670621541b8c51c23444d8c914623c4b8a513a3f8db2d42a41a4549a6184458b30e729c3f8af16e324688b50a7172284738d531c31c739c61a63ac8f0c91ce35421861196294488af1a2428e10cb1b4bb0d519e35c6189b12629c468ab1a22942e4eb0c70832145089f1262d46285a9a21ec204bb0e72a4d30cf324274db0eb19e11a6d89f1ae1645387b0eb2ec598e72bc2bc638498a11626981110e3444e9320862d45d9c61a6254638db13a23c588a513217c6b86b9a22cc718cf244284579c2568378d11b62ec538d715a14e578538da38c2ecd518a03c2bc6889d1c62e46a9460eb274a906a9d63445d80f1ae38c568b1196294ab0af3245a8e711e1f45b889186384bd))))))
(br 118
(br 112
(k 7 19 0xa111e2f44c87715e2dc156578bd0b71f4588a516a1dc568b90de274c136c4c8a50e62744b8810a33146888712a29c618bf142668518ab0a12dc5989714a3145c9261826783c8a312a2fc509961820a66586516a2ec2e4ad11a2c449889142334d9)
(br 107
(k 7 22 0x32cad0b31ca5d8cd09734c2e49d16e2342cc9b08b30c1ca658c509e1dc4d89d12237c66912122639a6314394b919623c5d87d12a224738a71421a6668449361965286993e30c5b96215e2dc568831a62cc5599218e2dcd10499466d8cf)
(br 108
(k 8 36 0x2fcd50ce1742489d0a632c3f88118e25c608d109d33c468771460fc538688469822c46795614233c4895227c2fc224cb26432cad17a1364a88f0871965a85f9761aa2d49309f0c133c5888b14232c4c8509562544789334c28421cd31ca2cc4a8ab13a224548559a22d4a506f1662b4498df1a62d43685999e18c5f8679021dc3043049b224304ab05b9365885b8ab22c33c950992ecc91ce13e284254ab10e274528550b3194538b519e13a1c8d111a24c638468ab1ca6086f97a39cb909b1261125b8250d22644183c9222d45489d0c72c42c8a51a22eccd)
(br 102
(k 8 21 0x2b2c439c4f8b7304628b90a3056688e30df25c2e4c729c5b8a91ca184628df0f227c528b50fe2846492216e5f86086f1c631c528bf0c630c498b71125987192a0df24c738d30932846386390e2fc5b88307d17a6885192a087354c30b31be488e316c166298670b33146a8b10b3294688b90ee25c4f86095e17a5b8e336c27c598c50c12845f8d118e30c5a8d31c65d8608df0ea17a4f8850df254538bb18639c2245996e11e2dc9307d10e6885498e38c9b)
(k 9 33 0x508b30be26c4f8991022245b8a31222945d8ab1b624c578b90c315e2fc4289315221c589aa1424b8558c314214a5a8af1661cc5d8931366583c8b912219c5287716e1624e8af14e264bd08b0a12e4284af15a1e45a8b73142842fc9b12e22c5c8bd176649be20c6885082c95e39c38c3486f0a21e4418890ae2b439c970912e4508b50fe36c5799615e1bc9f17a2145b8a70508ab2945c88d0de2dc538a31126785596619e2e49b0db17238c598509362a46788514e2c4409aa1422dc21c5b9c62bc5d88b1ce6485084f85e95e1fc5d9562e446855936274658ad14a688df3042d4418b710a2b44f8a7049996558609761964486a95e1965984693228c5f8a91862e4354b106a9561c45889117222c548bd16630cc9087122324548b919e6285089b1862e46488f344e51962e8db0ca1e44f88d10a16c2b4b50d619e318569261447185e8ee1664a88b03f9225585698616a538678b50ee254718b312623c7109517a37c658b529433cbf0db21c2945e8a326432c6d08d13e2546d8659c62ac2ac990911f4678719526283e8a10df2944089715228c538db12a26c26cbd0a52b4294691865885685092e11e6f9920e721c21ccf0e727c1cc4196a14427c6f0cf28c2b4a90a313e2ec7718a0bb0b2158812644684f8bb294314b10410b2358588c9132294518bb2ac284db0e719e2ac508a715a428df304729a60e30c12b45e8a90ca2c44a9ce1fc2c4c30b124c538569662bc6784a9722fc2e4458671c66f8618c12042c45f9aa1722c4659321be16e5697619630c5f8b939439c5184e97e24c398bb0d22a45c8e31862b4d10950b12b45589319e30c318e534cc7)))))
(br 114
(br 111
(k 8 31 0x15e2ac2f8650a25c87314e25c4d8b713a234488991022d44389f14236c36cc50db24c2dcb30db2b42ec5e8bf35c314cf0a917a2cc6d8991ae6185a83f956152678d717a2845d8730db18c618509261865f9960c32e44f88f1422d438489081154154a50be0fa4988d1621c2538cf1aa648126648b50461f45495e2b4678751362744886793e1124c8b704129c224cb1ae6884a8bd13228c3d89d11e27c2e4a90bd284354970bd32c2f8a70e60cb2ac5c94a196438548b526c468b116e2b4e3)
(br 106
(k 8 27 0x508b90e32446c88f06b8a64d82992a00d1565b95a11e4486c9260c24685b93a2142b45c8bd1ae234678d91f42845c81149b2443c88f0e22c4bf0b72ec1c64d84b11e18c578b91624b83e8b92942846d8ab152172718871622ec5288d1ae3348b08b1262dc3e98e0d92dc6d8e316235c5d98211638c27cbb14a31c678a915e1c466932132648568b70c938c4d8c10a92e4678bf14a27c264d70cb2f4588db2d40c631c4588d2ac4988f0e32dc4c88117a2ec568a91622bc4d8db29c35c4a8910f21fc468b719e224638a70a21f43d8a119232c2248715a1224e86794a688508b91562a45b8b51061222d49309329c4688715a2f4688a513a708eb)
(br 86
(k 7 19 0x36c4c85796e3142dc8715214a6c8c10cb2f44b8b117216a688294a111a2d4cf0db18a32c5b8b1126264508cf1727382dccb1663447199a1962cc33ca916a2ec4c8a309929c6286d9120925e8ab172618718a70d118e468ab16a1266186197a1866589f35c2e43d8b315211a5e8619822d4518bb0c1314688579ae25c1645494219a448509b2708eb)
(br 81
(k 8 26 0x7f12e1bc6383f09a20c24cdb14a186688709661ae3845991a0be5d8618499c25b86b962162558cb05c81f9a24e9ce18e26ce30e11ce32c718a71ae204618da18631c738e3166304548811726486b8cb09d324688689763147191e172314288671261662e4db196294588e32f4384738c314a254478db09935c314cb0c91662dc658c312a688e317a364af0e71963145888713611a618b71ae678678c1196224578b90c50be6489d0c918a32c70916156718708af35c30c2f8b319e224739b25f8eb)
(k 9 25 0x5f8bd1521522f4628af3842acb511a1b6508368c52c430cbb0db17c2cc669a22643346887f13219a3687096224439cd90c51b25087095619a5f9720db264598b10a22f4708ab31c2fc438cd1262bccf0bb1b63645e8c738c7596e25c648a50a10b73645588915225c2a4e10c539c2fc6c9621c64984084393e5d81f4932cc264708e712e2d4719920a71fcc308f0a730cd10c336c13e618e11b62c4d70d71b6314718bf0b12d44b861992186558558c53848d0d7142186708e318e3240e27093e29c7397a3ac224408731ae3646d8c519221c4999e09b27c7088f1b62fc2846c9ae2cc2fce31d65c8618689ae39c408ab1321324989b0932e43acc919e2fc26ce1089314548e3334c11fc678b71561ec368548de22c4b8bb16631c39c1bccf2942a45a8c912e2cc0fca51b631c9d0629562d4598d714a22c9506f0fe294648bb18e274890d118a2ac5b8b51b635ca10a518626c5585f38c2644481598620c5b8ab0ab31c284e31b635c6c8598a711205cb52bc28430ca919222c0348910239c608ab18e5f8598b70c139c0e8d71561d4348548a62842840f94a1a2284538bf1822886198a16e36c628da38ccd09916a30c548cd13a2fc6485489b38c6384b9660e25297a1ce3144d8ab1060be548990a117e39c4c8950f221c5a96e1ce6d8718ab17e5783885f9ce3342c8af1b6264a70e318a29453899182638cf2447582cce71b62bc6b8d917e33c348a914a21c364b70bd1825d85f9c61ce688eb23ccb)))))
(br 112
(br 109
(k 6 17 0x4b8cb126284648a537c418d908d22c2dc5f90e12e294598d12745c8c30d92f428c4e98a1be2dc3645795a32c2b45792e3141364b93a0b71524d8a513a438d11c6668d7)
(br 104
(k 6 23 0x176428771ec21cab13227c2c4bf04a26c1be5592a1562283d9ae0f6478698cd294294b51c61ae2bc4e8cb17e20c718a519a448c309510a2d4718c313635c5297217a5985686f976678e70df17e6a8c5)
(br 93
(k 7 19 0xab2f4b71c635c2f44592623426c9f0d72fc4e8a516614e35ce70b717a1c44f88130c2dc294e70fe3645f8cd14e65824cc116e2cc558bf196678678528be22c3e89d1ae2d4718c32e430c3b87d16a09a418a90b732c5e8bf1463645c8e30c11be1942b8eb17238c5f8d7162234ab05493a438b32b4933048d13e26c4c8a516e30c358b519215a27cd914e2f44385b9d61123647199a146274b90af194c5)
(br 98
(k 7 20 0x9d19e2bc2e8930da38c4088b10627c5984288b15e24c24ce713e2e42bc35ce720c5984b996608c12bc4286d0c12945984891a19a4e84b10e1745a8a115a1944b8599aa7585797a3240fe4e84894e27c288a117a35429cad0e321427c550c21e41e4c119a39cd9)
(k 9 27 0x2248915632c4f9be112294eb0cb2bc2f4970758bf15a4497234c2cc870bd20c3acc30920c44c86b0cb1be3ac18cb90c126c3c8a51921d65085695e30c598830ad10a13e579a6678a304a82695a33cc11522946a8578cf34c449c617a0c25688d15e2a42242acd5284718a31966685f8b71aa34c5487110237c4f8871925a8428af1321f4418a31a62d45c8a11166b85c8d718619e2b4b30b31bc518c90cb19223c4c89b37c2845488d1923046b9060f22847188b1465584f96a0e32cc2b4df1865e8678cb334739b21a61426688513627c4c84498230c6c86789f38c27c6c8cf24438c4f96a39c1aa4f8e71be25c6796616e39cb90599d637c6689b1ce2d45c90e19a5786c9ae1c6254a324c2f42f4c317219a548e30c335c1c4508d717232c6485089326c7386b94a6786f86199e4385e8cd22c698608ad1c62d45e8c31a64f8738df18632c668d328c33c738df1d617c6086a89514a17c458ba25c518b91a65993a14a3546584e8f633420cad0951962fc278830d65583289b15e20c649261a6618b905a9920fa3c8a91662e4528af15a20c6197a1be0f6548eb17e34c3588f1722045b85695e20c37cb333c2fc5b8b310a33c910cf1d62a45c8471922b4598bd11e2bc658ab22434cd70568cd33c5c8eb18620c518a51a635c2b4b50df284d90498cf34c578ad1b27185f8ab15a7394e07b1be258a71d61827188d0bf22c6686f95e13e33c5e9a6182618a30a713e1c64a95a0bf37c304d71ce30c758a71461ce284af0d733c328de092354538891d62a46f8a312221c739661aa39c3f8d724c27c498ab0f22bc388a309530c3286b9ce5a8608a31ce37c6b8d529410e6f8a7146354568e31ae5c8458678e304a354378a710e22cd315e2244d8c31462cc2bca90ca3345c8df2dcb1)))))
(br 108
(k 9 31 0x508a71962e44b88312a1aa528b11922b4468ab0cb172618539b62fceb0d52f4688cf0fa1a23546d87715a29c678c50b335c2acbf0cb224648558b711231c598d71aa4d86d8c72641aa588a717a4784f8c3162468528ab14e499be0bd2dc418a50b737c598771a21666b85b92614a4f85992a36c4b8649aa2842fc6b98a31ce30569c624c598c50c525c6b8cb18e27c3acc3172214678d10fa5d8f214e254638c911a2b46a8a90fa1b4324618b913e23c5b8a71362ac2e4950aa14a6b86191a2f4689be0ab1be4d88f16216e758d738c354648c319e36c6887d0529962cc5c8cf1aa30c468a11921965385b9ae2f4df1c666835cb71c625c4f8cf1aa1f46590a3386b8c31aa32c4389f19236c5e89117e2143e8528a111a29c6d8b71322ac6886a8ab12e29c658992fc2346a93618a32c9f0bd142314688890ee6b84b8a5324df0bd12a314558d11b6354e30cb0cb16e27c588bd17e758a11863686d9763348b03245f8db1a23144a9c63c96a14e3c8410eb2fc6189f10e284b71061966a87592a2342fcc91621d64c84f12e0bf3ac648970d2254598b113256830cb715a33c6f06f12620c6489712a2344c8d518a29cdb17a3443e8a30b91963246a8991b6244354599361962f45c8c31663543b8ad1321b66297e1b6234a50a31422344f88917e26c3b89535c324cf0b9344df06f0c61ec4f8ad11a36c418d5142142628d138c38c588811a22e4598c319e32c33c284453ac6d96a0bf30c628db01e1d4418810de3244689919e13c6b8d10fa2a47199a4e8264b5126314638a114a29c4a85b9aa2ec658d719e2044f8c31122ac5c8df30438c628719aa32c6b8d10b514a3546485914e22c558a12dc408c317a2e4678ad1b6698e7)
(br 106
(k 9 27 0x598b934c578b51b615e5d87d192274508d3254508c31a2264598a708d3245c8c519e609c615e254bd13e224668d717e31c408b10b90c317a2e45d8b538c30c8718e1866286290218a528a717e14e1765c8bf12a1d4d30e33342e4b12e45f8990fe26c3a8c30e633c2bc6315238c5a89f18e1766b86392655863912061902628d717e6480ccab1421863c86b0ba1d45d8509ae2fcb3093142334618bb13e234409b615e35c508b50b524c254750bf2242d47113a1764688118e314284c91b6689be1722bc5d8bf12a2cc588d116a274448c71ae658ad0db0af2ec688ab10222c5f8791262744185f8ab176314548430bb27c408b117a2e4c10bb2dc678c915a1826684e9360d72a4cb0db1762f4428cf0bd2b45288b1962a436cb307b16e21c608a51321d4c934ce70891522c45d85b91e062508a50853046685b98e2345a85d95612a5e85093234c2344e845126214578bd1be2d4638419562ec699660cd2cc4384906634c558990ea31c5d9860e7254618a916e2d42a4910b324c34cb107399a2c4890c331ca70a917631c4489509f24c3f8d30932f431c558e7264264b12b422c294a91662dc2b8c906b0e726c388c1116408578fe1162a4a10b32f4234a708114e2f4598ee0af34c598c9254c50af18e1225384e992254298c11761762bc618ab11223c930932f4324b3344eb)
(br 104
(k 9 39 0x1466385a96e0fe1c43d8c514a28cd30ea15a3e8a10d332c2dc9506b8c5136254438892dc3391a23c4c8678db1722644685f1a66085191615e5e82dcd3196559c63345f8bb15231c9503e12c2d8710b221c238d30cb2845d88d0c62d45c8a307192619c910ab1f41ec4999206a324ad03d9924e86587d07b2f41285910a2044f8ea1962f4468e33342bc8f0af067156718bd17623c468b519226cb10cb17a0f65883d99a13e5b8589721625d8589461626483398e1420fc438bd2742e45e8ee058648ab2a41723d8cb15e5f83d88f16262821cbd0ae26c26c93196274244c902b1d45d8a917e16e2f431972314314c70d323c5f0a116a1625588f0ce2ec38c7513616e548468c612a5f8479ae13a638568ee1a6628588fa196438568bd13e498698ab0fa18c628a911e2fc6509332431c2d8cd214510d71364c86988f11a6d82e4b512226c1d4bf11e0ea4c85c91627c11e5a8fa0ae4284c8ee17a6b81bc5c9026487199a31438c3e8bf0ce638669b62748905b06f0d2578b91563144d99e6f83e86996a2143a89d15232c1f8890bf07332c294d714617e3e8bd3044d8658af17e16634c548951824e86931c24c6593218e2dcb105596e11c1f8110fa254448871622648d05599614e608b71622d46388910e14e518588c266827cc11722bc6d8891322f42447517e2cc5889b23c31cc519e738c301d4ab0e2144498a50fe26c5a8cf1b62f4719821824684296618227c6d91e10662865122324438bb0930af1765e89518a26c5485d9562fc24cb507517e2a49d37c304c305f0a52bc718c917215e5e89517615e3b8579be1ce38c3591e14a4385e8fe14e33c991861826685e8cf0d62ec448b52fca309510a6385e8b90af3242ac990c120427c8d15228c5d8499a629441852986186478cd2b4eb)
(br 102
(k 8 30 0xcf17a1a4438b510a244558409622dc5d85310634c2c433cd31765c83b8bd16e254549321724f8568d31565082c4ad3142a43089d1122c44088512a24c4f85598a2e4c10c115234c5885b0ce28c5d84e98e152619967387f1b62cc5f8a50c91621565f8c51721722c4638a928c6b8558b917a31c6289332c0ee5e8c519e488508cb11a186338d319233c3d8b736c18e6d9121262842e4cf1962f46188d17e2a46b96611233c648659b64b9be628450a62ac314790ce21c3d8b909b36c4b86f10a16e678b50bb2c4418a312a2fc2dca718619224c0b8b512e2ec418d70ee284588a32cc164598751862d43886f14e6582dccf2641324e8b11861dc308a718a3247f0d71963246188d1621266d8bb08f2cc39c870da1ec5f89914e33c5504f9962ac6d97a0950ee3144099e27c598bd19630c2dcdb0cf17a36c4f96213264982758e3)
(br 100
(k 9 27 0x638bd2dc568950fa14631c538bf1762144881f4bd2dc5a88b18660842863942698678bf0c62a42e8891a6478698a3314e30b735c578811320973142bcb116e19c4f8b50b9224508a50e61426d86292617a2f8cf0890971ec4f86b0b91dc6d84b9522ec438b11862d4cb0b91864686285892e33c3886711a2d46d93617a6385b8c314a2e4638bd1765f86d8578d6284398cb17a2dca70cf0448de1f4db18e2c4538a31a630c5c8bf17a5682bc569261ac2d86299634c6187b16e1d4539ae6f8d313638c5c8c328c1a6568b91223d84092e2546d85694222c4f84b996152428731322dc5a8931122c430c548551322dc5a8810ba224244b10a32f42a4ad17e2bc4f8d33041c65683a96e0d66085b12a1064d8b509a27c6d84f92613e5885a99e16e578bf31c629ce1962f4418930ea1343389515a2d46b8810ba2246189917e2bc638c12ac26c26c699ce2cc2f4a30739824a8638d72641b6738f61262ccb705f16e2c49d09f0bd36c488e71465f84f84396e2b4e306f1821c65b8d31325585997616e34c5e8df11e2ec738db2e42dc6b8811be2bc5e8569a61ae328951662347398a1a62a46f8b50ce28c388971662f45d8e332ceb)
(br 98
(k 9 25 0xda234699524f8d717e1a63049d15a1965d84d96a0cb27c7d11e1825b84e8d313e2dc850791ae6784e8a32f4e304e98e2f4528530ae1dc6b88f10a1d467895162448c3102244578658ad1661665b8bf14a1a6142659b61a630c9307726432c9f0db2d42e4618d333c33c8905116232c448b315e18430c810e21965085f8ca24c568b71765e85289d35c2844b89d1b6639be16227c6b88910230c5f89516e2bc638c12ac538658db1c60ba568cf1022e4508b111a1e43a8bd11e1661e4548cf13e2d4348bf14a1745e8931722ec509be2bc6b857956264538498990c732c5c86d14e2ec4f8a10f22bc6b8df3042a44989d10a264658ad15e35c418bb15629c5288911a619ce1ce23c678af1ae38c4185d10e30c5d85881e48333c718b528c35c9d0c71c60b45a893186274ad0e70af28c8d0d72ac53833c739ae38c5998216228c558b511a2b43f8bb1c64b86b85c86938c4088b18e30c6f8b32dc2c46787b18235c318b310e1c4558c334ceb)
(br 96
(k 8 27 0x18e14e6984b97627c31cab0f21764489916a2e4478639262c414a2aca918e2645a8c332c16a658ab176459ce15a578b31362346785e8aa1c44b83a9521ac4286108e11e5786d146264e71662345687f1b61865b8911361b611c4d8ad14e1fcb505091a22c2f8a914e1644c8db1062dc5e85693617e518b31866385c84787d39c1dc951662c45d9a615a1465f85b0561c44b8a913634c6199e71834c538b5146284579ce36c5b84e87b12a1a64f8a70f22c44d9ae1ce35c2dcdb2242f45a95a2ac718718a90ee35c518bd12636c35c8d1a612a5c84289e27c558a533c36c27cb515a39c59986758df)
(br 117
(k 8 20 0x6595e4a8699ae36c518b314a12a538579261be15e658a3126448719761962b4639860a137c578891a62948b1361ae4686386d98612a658ad15e35c4d89314e264e70cb12a11a518a533c116658e312605892a678a50ba26c4f8d7166338ad04512630c4585713e2cc6b87115a4e8db2d41ce27c448c71662ec418a132c6d8d71222b46995209f39c698a50591c66f85b94e2ac4584a85d9be2dc4f8db33c2c46d87131c12a678c71b65a84c8e315a29c698c709d2d41dc8f0b527c36c658de2ecd72e437c718bf1b60f22e46f9462a45085c95a1464d8b30e719e1ec428a934c234568df0e620c1426d9761be548739a62749913e09d21c4986719e20c4b8a90da2e42845398e1164f84f9360f66983c95a0b133cb532cbd)
(k 9 33 0x5e9c61462ac498a71761a4398af32c2ac7d0991526189f16e26cdf0e313a2ccad0419c65a82f44e9c612c3e8a70ba1c4378831522dc498c308b2d45786b1662acc707118e308810b915e6782ac4289916e2b45d87514e25ce311e20c4d8a310231cd702acdf2e4d30718d71266f85c93a17a5b87195e134194468b331c38cd30e32d4408bb19e30ca507188b1662a46987192231c5a86b1361d44388d10a1f4df13e1be568af17e33c5b94216a718610ce14c2f8771061f4bd14a17a5b8a30962ac4987193e1726382f4df26430caf1360b4408a90b916a6986f88b0961d43689b1962ac638b51a66b87195a29c598cf25417a31c38ccb0cb2bc2fc7909534c2e48f0b91a64e8718bf25c38c65942186599be1a64086f95228c2bcb703e9be538659761be5685b94a1c65a8930df27c34cd713633cb10b915a6d833c4909917c6d8569c61be5485f8c21966386789d1b6408698db19e2fc5d8691d437ca11ae1322445196e15e1866f8d325413a5c8e325c08d36cd323c28c568289be31c9b0c71a64f8718db22c34c5b8ab0f62bc528530fa2cc618ad17637c638db1ae29c930b918625c578e31b635c538cf1162a432cc72c431c5d89f0b237c3a85f0ba33c6d89913623c538c31ae448830b716a1521a65698e2ac34cbb0db22433cb90d32645f8b10b1166156698c717e6f8a72f4e7))))))))))))),
(br 115
(br 117
(k 8 33 0xcb045304618b91b61526486d97a0dc518cd09f1723345e8a117e2ac5497608a698d113a1fc4d8b918216c5483b0de20c439a22fc6b8a10d336c588608d327c2f4970b932c32cc304915e598b50ce37c5b85c8af2ec2845b8a71862646993a0a7304cd0ac2ac6f8cb17634c5c8bd1b61964885e92e1825b85e99a1525a86d9361825f8698db27c648608579aa688be0b92c4354c91763346b98a0ce2bc458cd16215e5d8bf13a314508d333c2dc2e4a718a30c558db1be33c5184e9762945982f9a60be688cd22425c4585e97e21c478b51be354628c311235c588cd1962545b95a08b2c4628d114a28c538af0c52ec5c86d8af17228cc90b9166324b70b930c314cf05d9962b4518c9186668689a6498588ad0b73244d88f1561925a8648ee1be5d85b8ea2fc2cccb19e34c1c4bd152344c7)
(br 114
(k 8 27 0xbb36c598df15217a5385711e22c5589f14a0e25f86d94225c2ac5c8bf17a284438a710628cc10db11e3a8b10db15a304558b114e6285d8bf18a3986092217a12a6099a17a3846291a17e1122e459946648498a705991e5b85f0f61fc448a5142274608873443144c82792232400a4e95214e608608de1662b8bf0df17e274a30692b421c3a94a16e2d4538a90fe2fc8f08d1521ec5295611a5d9961921962ccd11c22c428c6091e21c2f8649162ec4e8cd0c130c4d8658c236c5e83f8c32b432cc50ad284c70c31a228c448bb1562fc508b31162c4cf)
(br 111
(k 7 21 0x408b31b62a44b88b0be5c8db066204548971426a8a30e127c34cad16e224638e90d315a2cc2ccbf14e33c34c8918e3a4bd08b08931c748a9166244538b71b6588458491a61cc4d87d32c19c5088b16230c2f49d19e2e45785093e2fc7498a1a62f4338e912232c588a9334314708e91762ac5288515e33c5986294236cb5)
(br 105
(k 8 32 0x89142324248b51221cc0488d1ae1d42886507f2645982b1525e8648c1152234508a516609e28c4c8c92b42b4c33b435c568fa182182768a92ac578288991d22b4578c30fa2dc4f9261da2b45788d1d2144398579921924d8b316a24cc70a50a92f4b904c9da3a4608cd0fa2e49506b35414a15a5498226c4889315622c468b709327c3345f0ca192304d506532c244af0812e432cb329c182264d508d2a4218ed13e2f450827cc119a2bc7695609b2f44f92e17a2acb5172172599760bb354184ad0a131c4b89f16a16a518508cd16a3d8339921362945a8bb081324af15667816c254a52dc518cb15e2d4358a910e122468538ee11a294578d72ac254c70d71465982c9720b71acc905f2f4d102b09b2f4228931a21c45b85f0b72bc4b89f192172548ab18e284db0a5142182538b70c128c4a89b11222c498b511a2ac5d8b317216e578cf13e35ce3)
(k 9 33 0x991722b4768d50da1dc478c50d52ac5b85597a16e488a11ae32c17a558912c43b45c97638ccd0af1a232ca70af30c19a338af1622b42bcc318a32c4884f1c2324718fe0e22c4478ab0da30c4087f1962842a86112207c518e11c6344970cd15630c5e8770862145288914632c708e31ae284338bb2a41962f8669763142c45492619a5b8890cb30c158a31ae284288cf0da3847193a06732c648bd156344508d719e16c398e11c62945d89d2d4458bf0a508f264518d70d7224588ad1d20a733435cbd1021fc4e9861d25f85896a1465c82e84f9762943d8b916e23c558a312a30c5e9c214e0fe6b86b90e14e618611d228c568c520c2a44a82e9863845f99216a3a45f8a71466885b8af0fe244568471c22fc4c87093a15a4385f94216e4784c8ad28c2bcb90bd0de1b44b85d0d23b4488bf1465d8c538c0f43e8549622ec628a50b127c3249518610e478cd05b1762c4d70c30a529c6f03d18629c7093a15a17c5d88313e2c42586f3b40f4d116a659822342dc6587d10e314398970e327c4a88d1062ac6785b962162122338af13a20c3a88110a38c518c10932fc678ad3a43143146589513e2acc112618a688cf2942c4419420a326c508c51562fc5897a0e32d4568a11d2234518c1067182344458cd2c42b4bd0c11962944989b1da55912087142608e90932746683295e1d2468508be1d2378274650ea1cccb03d90e28cad16a5485781bc833043d88f0b62145188d19a3b412ce30a126c498a530c234428af1a21843685788b2d42b4a51862a42bcc108b1365e8bf32470830cb71d232c588e118a5d98e0b51c226c6f1aa32c3089105613c5f8cf1463b4478a91323443e86486395a23c5f8a31da01c5d865132338c30e11da4e822cc914619c4e8c30fa314718cb132354708d125c3a464895186264af1ae2f45c89f14e598184ad0ad2a43685511e1fc688b710a25c538a313a2bc598b912a284db)))))
(br 117
(br 107
(k 8 29 0xcd1543199e24c25c7d0a72bc478c70f21723285d1061b63b87497e38c29c4593e1322c4718932842849d1aa1963042e4cd1aa31c6484994a2fc7184999e25c7f09d1aa2d4ab0cf09519e608a516229c124a316612c4b8c70b132c558659aa38c8d0a70ce5d8458891aa3645a8c71b638c9b0bb1325681fcb912a234748bf08d3044c8e310e1b2648ab08d17e5a84e9220ca668669762cc2e43b8e924c24c9b0b92942ecd50a12b4b70c707f2c4468a713620c608b334c3545a8c914e32cdf05b90236433c891822845c89506529c194c909215a6984a8812c42843b8931b229838c4d96e3785698e126324df1aa628ed)
(br 106
(k 8 24 0x2749f024ca127c668a52cc19a5991e2c4304950b134c3345396e1d430caf05b9664d87098e16e4886c9920b3254bb2846c8730ae0d43a87d13a14a618bb18e19a5585d92214a26c9916218631ca9192254699d2126274618b51522845884a88d1f427cbd0b72ec638d332c853a4af1b22f43f84a8ea3045088113a15e2c89b17610e6485996e1a6638599be166708528bb30c34c578a72c45498a13220434c7f1922a461891126364668950d32c41fc628612ec21c619961a63648f0c71763140389f1b203c7087f11e3344a96e5682f885142186578548ea2cc2bcc70bb15e23c910c714e5a8648b31862a4538a518e2bc3e926688ed)
(br 109
(k 8 28 0x16e34c4888107e21c4f8971b216e608bf19220c6f85b97614e3e86c95617e6184298e0a737c528330d23044196219e4983a8d9126548608bb0ca18c618890fa2a44b893162508b305f9822c4328d112634c468c914e264578b91764e8ed0d11923a44182d1622242fc851522ac498a11b226c324b90952dc7695a16e26c618b11da1623e86f172324cd08514e1f42b4a50d22c42bc9908a0ea5588d09617c29c6f0ad2442e4c7176274548d30651fc2e887182066598a119a3b4bd)
(br 101
(k 8 29 0x748cf0cf3842fcd91920f2568568af38c2b48904a93a1e4388d311223cb914626c2485f86f0ae1f4a90b72ec2b4970cf24c538b311a1662ec4b84711e26c548e314e3a47098e15a2e45d87d11e304518a71b48703a2642f87303e0341e88317615425cad09f10e6389d09733c548488de3844085194e234176539d214e608b92f4274c305892a2f47088119e2cc5387715225c618c91366f84e8a11461c42e8751360ea5e8e115a264588c312e38ccd05899e19e618b317a2347487716e26c3a4c71722b41262b48b2a426cd91925a8ed)
(br 105
(k 7 22 0x5797a33c418b118e14e7487193e2ac6485b92a16e1a25e9261d23445c8e313222c8f0af1723a4608bf2b4e91a2244428a90e2294608cf1322ac5c8a711e19e5b8890ee2b8528af0e92dc870a110a2bcc305792a598568559a231c7485894e30c678e3182628ed)
(k 9 28 0x12e628d10e130427ce90e92c45c84b8fe12e568a50d930c384688a518638c5389d0c514e344c10ab2e438cc93343a47192219a2cc2acd11c611e708719221824e8a61d2314719120e3304568bd16c384608539d230c5291a18a29c608689d24a8748c52841d2688c915a384618c10e123c770e3264274628e91c226c6484f9a219c344bd0e929c3247494a1a24a83389d2acdf03c8a728c718891421a2568b91522c44f84d9d2264478c30263344e97615a384718c30d127c28c9b0a51bc30ca709f2c4314a109f2cc4c87190613e314b90ad244314bb0c11c64680d4d118a6484f8b111e16c4c87f2744a84e8831662b4e91b2578528439923a40ee6299a15c3a86294e19a5c8a913e2646186c8c92cc5085291e3043342ec8915615c4c89117237c4f8629922cc5388f186304e111a1923142549d16628c4f8df14e30c4c8a515e304e32dc2845a8ab15220c5187910e2ec5786495a1b25e89b12a2c4708c10671921e44e8c11c66687089d1f42f4a50af0ab2f46488f1866f85e84a8b528c609a203c97a689d25f8ed0c116e14e6685b92a15e2f4478d919a24c4b8a11764184a96a2c45186086894629c3889b0af25c478c31121be498ab09d2dc508a938c3042dca11b22ec3789b152344478b510629429c5297a2c4bf06713612a3044e8631021fc4d88d0b2718a50a72c46188f09520c688a90972f43284d9be6285e8a510a3343449709b24c448990b92745086890e142328950932ec4785e88d17e29ca90932dc274af04715258852986748ed33c22c5c8b108b33c5b8bb08b3243b88f14e2cc258e910a2fc688910ad13e1a2324df16e3143e8ab0e333c5385b94a23c748b119c2f4748e3176344970e91a222caf0e31a2618a91c23b4c7))))))
(br 113
(br 111
(k 8 28 0x873b4158450cb2944f9722cc3c89d15235c394254ed30c32c618ca1622942388f152274598d71424487696e1524d8509321ca20c6b8cb214568508bf13e23c358a313a638931d21ae31c30cbf0c72e42fc870712bc548cb0852ac0f235c8929432c650c7156568a31d215630cbb0c72dc30cb12f43a4970619063a4468811622ac2fcb916e2b4538a517631c5196a16a6785a8911422b43689918e12223c9d0b72543e8cb0e20ab2bcb90ab34c16a2dcaf0f614e5c8ad132589a214a3444f8bf15a284559b210e1766189f0de1864084f92626c5a85c92218c2e4d10c325c528d308333c26c5489912e34c388cf13a294ab04f97233c438fa364d5)
(k 9 27 0x2bc5a84890a264498bd0ce2345088f1425785b97221c428bd1762643c8a53545186a8b915a28c479ae14e588748b72fc17a5b8ad1466285d8bd14a15e6189718a28c478bf15a6585f88b11a3145e8b113e28c5a8a9324e51a22046785784a9722dc728c50af1b62846889911a1fc970af17c5888f13a1965e82bca133c2bc2bcbd0973545c8cb13a284478cf30c5185c8db18a2dcbf07507118a5f95a09530c5b8c51da17c6a8bf19e2b46d96a0952845e8e516228c254cb10219e568a50b72fc2dcd50cf36c2dcc3324c11ca5c8e90bd2bc538ed13a1ac5d8728ed166264c312e15e2dc6088118a2e45496a1263a85084188d1025c93e13e3a4cf0bd1722dc4c88f2b42d4568af34427c5a8e529425cdb0a114a172749ae28c2bc498c51421965e8a716a28c2d4ed17614e3149f07f35c6d97e0a72845c8ad15217c6d8d71a230c4f82e4bd2dc2845e99e2fcc931c30c568631b63444c89d12a2946a86718a35c6786097e2844489310e27c539c20c516a35c5f8b31b630c6583f9462dc1f44389d172648478c91862c44e8d715e549ca17c5e8ed1a22646795616a3442d44a8d70fa2ac5c8b318e2ecb719e122254c10ed324304678b50f23447088916227c498ab284324688b917623ccb05490e1826785916a2cc2486d0649464f8d109f31c1a46b17625427c4f0a12fc2848d17235cc50b315e12a5c8ab0f2314679aa394d30d516a1a64f8e51220ad3246989113e5b86a94218a2dca90e11a65383e96216e3944f8c519614e648e60fa27c488e516224c4688914219c658ad0ea34c5a8db1762ac5397e15a304c706716e31c708bb1362d45597a16e36c568e50ad29c36c8d0b10c534c9f09725431c539265285b8d33442dc628a51322144986b12e22c12e4f89114e26c499462545d8699a215c3c86f1121d4468a135cd9))
(br 111
(br 116
(k 0 0 0x0)
(br 107
(k 7 26 0x6985d9c21a25a85589911a20c5397a1c23e89713a27c668c516e12e17cc318e17a2fc638b51a630c488af1a22dc6a8e13242f46288f18e204a505d97a598628d332c971862ac118c711e1b44e88d07e2bc314ad10a2d44f8d50fa3942ac6a9a21264a8e10b32dc668a709313a384688d51962bcc92842dc598c31422044b86110a1465387311a26430cbd12a0812948917e344d9)
(br 103
(k 7 25 0x5e8ee5685e91215e6888f1762ac548d90de2544c8649c20772ec698632e4324c70b916a658be1f45989d0d31b2384658591b6314729161723840f44489b09e648a51b628c22c9516631419c344af2d42e49d1b2394b705e8e12b4538cb1a24b8628b91962a46c986172364698331b62cc568c916a23c688cb1c24f83843c89b08134cad0ba3543786c9721c24c84992e2a4618c51662f4cd)
(br 104
(k 7 24 0x2bc811463946d84e9621a62a8951760f6538990c927c17c8315a10615e4a8bb152194ab1b213a488438950e226c6d8690ee214628991222a43689f33424cb50490be334628b52fc2ac648bf13e2c4b70771b2274708b11ca0ee5d83d93e10a538b52e417c668a11b21dc5e8850d32dc6285e93a13a6d8e508116e649120ab19c648b91c2638508408923842bcab0ab20c2ec9118a36cd5)
(br 98
(k 7 18 0x65946418e512a1026685495a196638bf0bd2ec5a83c8a51a66d8668fa15e2e49f0cd3642bc27cb91b22ec22c5d8971b6528b10b62fc4099210219a548b313e2ec5293607d12e648db1623945c8ed1662fcb70c91b62f4548b31761b25f8693548117222c6d89b16e23c6a86d97e34c2e4a116a1964f8ad19a17a3545a9661aa5d8408b92c4c3)
(k 9 27 0x2845e8c915e1925b8bb1061763644a8a51622dc6685596a16e36ca90d3274324699120d32845597a1b2639da3245d8769366a86317a2c45b89513a20c488730fa2644b8d90fe31c728ab30c32457821cbd28c6686f152364768158450f22d4528d919a2f4448811521ac4788310e5584f98e17a3946485f1762d46a89f1b22c41da4598e618468cd2dc2845e8d9384b90c913e2f4728971da172558a90a33642a46992626c3346392a2dc1425a8cd17228c4a89b16e2bc2dcd317625ce10328a51aa31c708d9324768b71226d94e19228c27cd31262842e457102334334ab15e20c4d84b8a536c5a8bb0ed1b6144589861b236c648a131cad0b91060d5284c311634c5b8911ca28c5d8618b91422eced0bd22430c6995a1a6394709b613e284528931562dc5689716228c5e83c986244cd2cc2c41c4e108b19a1cc264d50d93b45b8c90ed21cb90e11dc384910cd2cc468709762d43649b0b616e36455926162384438ed17626c3889334c384950b309d2a4264b91a628c2a49716a2c41f4b70e52ac4a986156172708c313a3b45289b126324598d92bc1725e8c9166294638599da2ec5a8972b42c4648a510e30c6989111e384599b65f8558a10b622c5c8a70912c42845d8b921c348970ca112728950ab17e234488d31662945d89312e2bced09707e6484a8833642849b0971422bc258ab1521a44d84b9ca3245c8951b20f2669861722cc708a713623c668ee1020fa708e51662ac43877106334768b136c2f45089d1362546d8e131c36c588ed18622c234a11262ec1623e8e13243248727ccb))))))
(br 109
(k 9 28 0x2e45f8c517a2946b8e131c31c6489e1c218c91071354618b3294558b90ab3143788313a2b45e87d17e2542e4448bf15a2f44a8c53a42e4d50e91166b8748af31c3a4c916e30cc1035c8b31c578e11da2dc4e94e26c6882bca30f221c618b311233c2a4b717a35c5c8d517620c4f85b8508793046a8851662e44d83a94610a6283c962182448608e21aa4084b8a31c22ec9d0c524ced18e324cd0e90e9214518ad13e3443889715e0c628ce10a33b43b4708e926c154668e1152344930c513a2cc518a515a3444b8ed20c2dc518a71563a43d8a918a2b44c86b1065e8668e115233c910629d2458639aa2ec608ce1962a4628b1172344468bd10616630c5c88715218c57891142234678ab196768214af3045f8d514e31c648fe1160e9294a712a3543a89318e23c3e89112e1bc5087119a1fc6785384799a2f44f9c219e648c11863445f9b21da23c3045999a1f45b8e11d20852cc9b1b2182368748ed2fc334ab0ed1824b87692a19e5384c98e156334748c719e30cc50c52e423c468bf1863045e87f0ea3345b8b3354648d134c26428c2e4b7186224e109920c3a85e96224c2a4cb0c32ec20c9f06f29c2944795e1863044e8bd1962ec539ae18a678528609863846a91a0f2182618d70a22145c8cf1322dc4d8af176598628e11ae354488cd19e176448b30af2c430cc125c2a4354b90ea384468418d50d926c6588d2dc5688b1262c4538bb15e15e6794214228c5b8d918a29c3c86699614a608468e1224294708d718a2c4a90cb2cc2dcad2ace5)
(br 107
(k 9 42 0x186304d515a1042e8cd0b61d4278c111233c328399222cc5a88314a6888f0c13644e82394e09911c950d52842cc6a91a11a5186188d22c30c4399618655829cc31722ec2e4ab16619e29ca30cf1a24a8658d524c5509327c284608689aa2fc588ab0d1132618608d61865384c8c119e2f4668bf2243045588b28c630830cf32c304a307527c6688b0c128432cd51fc30c608990bb2844a8ab11e34467936728d3102314648b700b62f94626c3a8973644283649d24c4584594e2fc5088709d13e2b44888b142294588a7394314728d9172578628538951924f8b91865a83784c95a2e4498a309730c25c9d08b21c328b52ec2bcb70991aa688728d9192344608b134c2e45f8af11626c4e89f1863445a81b0be33c408c91962dcab3842e4638770f61444b88117a24c4e8350792bc30c6d14a254468b30cb09724c4786b1762cc0ecad12a30c708af1243848514e26c3847505698e6886590615a4888b06895a2445789d0fe28c394b910e4c8659421326285899212e6686496e33ced09f0c730c5c89d156164678891a22c42a8a517a1a2112458a718e2bc5189d162608588c725c304bf0b91f429c4a936192498418a511e1f42b88118e1dc588b912a24c19c4589712a24c478bd29c1bcb336422c990b11363444986c96a2f45788d17e21c4a8a11565b8578951da3644c8b70d226c418b51221566885a916162448408d115626ca70851b2609a61b21b25a89914e2845288112e2ac698c917a33ccb081354e9)
(br 105
(k 9 30 0x11a1aa5a8cd095314334990d918a18a6a94a304678a108318a18a5786b19e354b109f0cf2bc6c88f1422d4608852b42346a8bb1562d4448c512a3644b9361563541dcd911225c678bb08f24c6384d95e11a508468d52a4294d10a52dca70c718a2a44887719e26c24c9f0d525c27c628d50da428bb09e5f8368cd14a23c4986910225c5f996748bd1921fc5985685696e2fc668579621522c4d50d530c166578f63041ecd90499963346a8af1922dcbd0bb08f3345687314e1c4598851a221c4a8d911a4485484999a2845988d18210a2a44593627c1665794a679c2528c305e0ec4c8bf16225c3a49b10a1b2448749160543a4910e929c3a4479420e93345f8b511225c638e605619c3187310627c5388916a678ab0e93143f8bd16616a314478cd1662f42f4911062fc578990b318a4a861956518448529561ec5788f132284628971661fc27c5897a18a518bf32c31427c529d22c42f4cd17624428c7499e21c10e468bd156509821566484f8931661542045f12e04c3883d8d229c5183997e2c42d44a8c730c23ca90a13141cc3397632c1a46288104a31c548a330413c2e8e90f232c5d855186294498b512a31c6c93618633c912b4ed0479d219e5b87497e2645d8b50ca31c438a312a32c3a4c50611aa29c5899a3243f8c31122f4688b315e5c8e5)
(br 103
(k 9 23 0x9b0ad30c688d90af136508670d1304334971920d126c5898a166344508671263544e8c921c2ac8f0750c51a2648830751324d83a89b1e44785d94a1426a9961522846086093620c648cd18a30c5897e728b914e6a89f15a224648a91862743a88d12e2ec5f8c51362945b85c8bf18a1e44a8610d21c4648d91622b4c110e0ee29c648d91422fc3045692a1125b8509621764089318a30c4e99a7081bcc91362144787d17e294618158459422bc3d89317614ca90bf274408a709d17a2145785192a6086088b2e4394508c320c324588af1822ec3d8c31aa2a4c70e51920f2608c71a24b82743b89f0d6144114b710e28c5c9362a43a8d514a2fc2dc5f8972ec1764c8bd0d210c338952845999a14201a418c112e1525f86194a214688668c1324304a711e569d20af14a658ad1821cc5c8c31aa28c428bd14e3346396a7492e568bf0c126c4a8c714e1125986089b2ac3045b0951a4438728d914e4986c9063145e81cc2f9b2394629920e13249d0648693046c9421b22b45f8c717a324629721722ac6496a1ca6182d4c328ced)
(br 101
(k 9 29 0x9510e16a558578be2fc3248b09324424c8919a31c2acad16623c21c4d8a50c61545484b11e2ec598a31822b46497a1924c83248d3141a45a84895234426cd90cd2cc5f8c71325b81b8870972f44a87f0de06e668c9087234324af09d31421cab17e294c304e8b316a648d514a2ac6384b8b51865e83e99a2ec628ad1a20ce5b88f1ec30c21c618c53243f8ad0c9254668930a92746c85e966192688578ab0f61bc2583f92a3446c9aa156638508d108630c4a85b116364488bb18e5b8a6728b913e608d919a274274651222346485d0f22f42345e8ce17a5583689f2543f84f8c335427c7d0bd2242f4bf0ad0ca224a905793a508d10a32e42ec628a724c3045f8d923c5b887384364364b912e2847283a85f94a3844f89d17a688489621c26285c8b3142314d50529b2394508d51721b24f8970b92d44086c8e212a2846f18a2f45895618e3949302bc5a942344e51022644f8e121c2445f8b318e3543488113e3645c8e111e3d8488d91122b45888b17e3844c96e122619da0be2945d88d0af1567283b8f219a508578ab3242ac2d8790ba1b44888b05e2349f09b2d42aca70a530c116728b31da26c5b87713e2ec890b52e422c0f4cd0f2394768bb16a6c85a8e515e3b47092a0a52ec3c8c9126264388e10cd2a4618d10e50a64483794e27c2d4d91da4b82dc9d15e2c43a8e11263b4408b915627c5f90e1da154378470ed20c5085d0ea13c6689f11225c488bf0669164986695629c5d8e51c2638334a10672ac598a70b32d419c7706720c6888917e25c48833493294708c323ce9)
(br 99
(k 8 20 0x1862844789b1822fc284d516e1923289515a09928c4d8cd3442ec5c8d1314e51522d44b8af284354ab1822b42fc9117630c30cd90992e4d50fa15c35895182244618bb156408579520e52e4b70bf25c23c3986509628c578379aa2cc5d99a07b1562dc4f87511e668b3172438668a71865a8394588890b6468650832742bc3908e2ec1ac9312e2ac24c224b7334274b915a649d2106668ce3944b8c113a22c0de26ccd14a4986c92a2444285f8cd11a364af0e915e394870cd30c5e84d8bf1aa2c4438e52ac2fcad0c31822ac5d96a768e1)
(br 97
(k 8 30 0x5f88d0ca1cc5385716a20c5984b96e11a608bb15a0833043c88d0a52e4328c918a6885c8b317e324910b718a1ec558c91a225c418b5274e5162284478d504b9ca0fa6089f0ab26428c870c123c3286096e146498518b72bc508d105c8ab3946095a13e2ac538cd122194588bd15e2d4448b31822e44b8a12740d66c8cd17e2e4688ad354e11025e8891a22546283c8951425d82f09e1bc27c8b15208c5889116e2bc5a8e11922644184b84a9562945b89b394438ad0c914e344708a9162608728d91622dc529661b20961747923c5f9d216e13a588b50f22344585b9922b4748d114a3543543d88f0ea1bc488bd162224708b71763a46885f0662b43b88d284394b9156204ed)
(br 118
(k 8 24 0x1a21824d8970d1384568648f612a528488e129c24cc50d1142668748559a23849d0439d238410a648b90a628c4b8bb11e1a44189113227cd90e52242eca518a17221c7489f0e924c288a518a669660d51362cc628a73a44888d1561362ec4c87499a1567084714e2f45186b11e608599261427287492a1c22ac648d5344126668771223944c8a90ab2844e8bd16623470972364af0e119a588668710c12cc6a8559a22745387498a1d24a8ad3446a85d13a106558a717a254598ad18a1a4498e92843446c8af27c214498af28c244608a115a3145291219a24c990729a2468439620e6073364c113a2c4458bb11a2bc688599d221c629921ca2bc224c118a2a4e12dc1926a86a9b2334708d118a2244b8b511a1dc3446c8d528c28ca90d52c45284c8669b23146a88d1a22c45296e1365d8288a1152294628e11a21bc558a711a2e4589d2142344458e11622343789f156324870b92b4bf)
(k 9 31 0x3342ec5b9822546a8a31561825c87b1b21aa2ac6c94e17e5885793a1763346c89d12a478608d92cc314a106697e2dc9305d8b73346a8451722345989d21c19a338c60bf3049f0893441dc648689c216e6287f12218a384a1152126668508b91521fc4f0b7136558558499c246826ce12f42e45185b9a23546c95e1a2384a70b715e354688891923d8708a11222c4498d90be224668c922c384334649a2598344d518a3045c8631122ccb50d529418c478a512a1ec648668d92ac628771622ec354324b90b612c478970ee2346289f15e70816a5c83e8570da20c3588f0de6c8bb14e324d524c304890b707b28c2e4d5112294bd0b71c25997e1162ec708c50f21ec5588f166224608a52b4e50b71bc4d83399a2144e8953643c85b88b2d46084d98a12c708669aa16e334e50c50d92d4728c129c26c5a95a0d93344292213a3945f09b1ca3d86c8e11aa5782dc4d99a3445588115e3846a926156244688791aa2bc308e11521ec5c9321ca4686c96216a2ac3085f0f62bc588a713a394608d51124385c8cd0be234728a91a22045e9421ca19a24c728d5106628b90c51aa384530e125c528628bd1aa2e4508b3264588728fa1ca5386696e18a4684e8a1344bf0b50ad3942cc5a99a2e44685f0fa0453346c8b501e25c2f96e284334e123c3345b85796a2945687d1023145e8d5156274c90e517a09d2f44f8d51ca4d872942182354a70c91aa1ec438911b25786693216e5285a95219a5586a97e087394668b71b2688408a513a324688b914e7083845799a3948f2ece9))))))))))))),
(br 118
(br 112
(k 7 24 0x2f4428a915e2d45d87916e5b8b31563a43a86314a2642bcc511615e2147f16a2c43d8ad0de2e4c10e52fc3a44782b8af26c64899176204398bf13a30c5387b3342dc729261826783a8c51ae2dc4383394a2fc4a85595e6584e89513e2ac1e8990852ec548a511a0ae4b88311e224508a71622d4668931366c8a3)
(br 107
(k 6 20 0x409963a4438699922dc6189d0c91863a4659be0992b46d9761922d465916294314648bb16a39c748852842dccd0d32c4688b90831962cc618d1172334e50659723344a8af1a22ac4d88331c678a3)
(br 114
(k 7 24 0x1563542d4d918214a324cf0452344c86498a29c3249f0cb344284689762f4344a906c96a49825ca52b4364548832dc638648a10a12bc6297e1765886a8df1b2314688ad18e5c8598b733428424cd514a27c198b515e2a45888f17a1c45c8df18e15e688bb0a933c6693615a2d45e8b91a22ec538c919e618a3)
(br 108
(k 8 22 0x15a698679662d4498bb0c116a2345d9421a6478b10bb32c2d49f0a108733cbf2b44a8bb19627c6a8b110a3a44788312e458568a12dc244890a11922ec2b8c109734c478b512a31c9b0bd17634c7489d196224478b50ee2545494a17e6885b89d08b1e46f8b30cb2fc698c912a1a6638478c7264254a70e925c5a8bb16233cab0cf05909733c871d227c3d86b1422cc448bd03b12e304ab0ab29c2acb52e47384784793616c6886b0f62a4488a50de3244287f0b20de5985994e126508b5176668a3)
(br 81
(k 0 0 0x0)
(br 102
(k 8 23 0x2f4588639a23245f8e316634c438c50ea2d45c8811321026f8a11761ec2ec6983b94225c598871ce38c408738e329c38c7388d1426886d89b2e46f8598db1622dc528850f238cc530420c2ecc114e1fc6f89718e38c5c8991c43246286496e2ec6d8e30ea2e49305718a2d4438970bb166528d10672442949515220c234528a924c2bcb713217634c5b93a1425c86097a31ce90db0db1665083d95215c36c9f12e1d24087716a264638b718229c488e716238cd5)
(k 9 27 0xe315622c5c8b10c32b438c9b13e1b45b89914a2cc5388912e2fc2fc930ab1421a42fcb91162c43787f1762cc4b89f0ee1d4cb0790af2fc5c8b510e2dcc505c95e2ac6d89716229c5984517e24c629aa13a22c284af0b530c5486d08a29c5d8c51d22445e8b9324df10a126488cb1761047483d97e0ce548529ce568e30ee1744a85f8c32c42c46b081166234448171b61742886d1c629c3b8851624c86595621c578508cb0ee29c4c8b310a2bc4485d12a10e558e315233cc50990b124c628ab1b6254738a90ee2bc4f8cf2f42f48f0a1136204578c310e2c43b8df11e2acc904891239c6189513e29c408ad17e324678bb162314558db1c65a9a61c62ac5c83b86b39c5e8a91661ec388890e72b4294831621b65b86293e26c538df09113e0be4285597a156244e70bd284408a90a126c0aca708313629c4f88116a2a42095a698698629c632c4f8b714e204558b111e2b46f85b9362ccbb06990a2f43c88b1662e4578a518a7485a85a93e36c36ca50e323c5385290a264548b71762ac6299e1522c4718db1022e44f8b319e6a85489b16e2bc598ab04d10e7484b8bd33c5d8df324c101e4629562ec20c9b17236c658ad14a3a4c116224c5f88734437c718950cb1be588991262cc5f8718bf2e46a8658b911225c5f8b116629c428c3156204478d51522dc609d21d220c5599e1c626c618cb097092698468a52fc6a8b11d2568438ab0c61344289518230c56832932688618e72ecc7)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 23 0x17235c5e86b8d13542ac850df3043445c8db204538c51921ce2cc304890892e43185491a136588810b118226c6488d1665586a86a926508c52fc3046f8c519215a6d90617e182598b9044982648bd18a2b41f4d70ad34417a248d11164789d2ec2fc6099a2c49b172094228a71021aa458ab0a720c6685115a17a5089f1b60ca5983490e2bc2e4c50832ecb709b17225c5385e8761846d8890612ac5985e922324348b513e3442cc4295e1722b49909f3642b44293a618a3)
(br 107
(k 7 16 0x7197a50831c579426586d9762c420ca70b12cc1bc2c9820d219e418a713e2ccd10851c632c5e8429a2274558bf30c304688c32d4cd1aa3042e89d1c61aa6d8cb0db2f42b41a86530c2b46196a1a22d44189315c30c6d8d115a4f9321b62ec618ad08e1624e8ab1665c82942b19e27c228e317a2c44e8a71266c8a3)
(br 100
(k 8 24 0xab29c6189f16a33ca917a2bc528b5162214599ce23430c951c6182508990ce274688608cf15e38c5e89d0a52ec3047310615e618619562c4e917217229c718ab1222a45f8d935438c398b112e2e4598ab11e1ec5f8e713e204668951b22a48b0e93142a4618b319e2fc21c5992e1527184e85f1b4508538cf17e6085498a0d2304bb08912e1ecbd05497e1b45d8b317a4582d8cf18a2ec5f8d11b2354af02b1425599628c25c618290693444c8c50aa18a408a511e29c6a8b91463a4df)
(br 90
(k 8 23 0xe315e15e678e71721c639c284718b66c8738e32b425ce914e0cf2cc5288114220c4d8df1722ec3b9a213e39c618930f62f46790e08a30c4a8e91c61866c87d0e32b4c50e315a2e4508871122645489f0f617e6c85799e294344e91566a8e70b4458738be28425cb70c31743a87394a0be448bb1d218a2046091a1223b82f8df26c2646185f1761d4448a114a3d8a70ad2ac2b433c93354142498770c629c448d91862ecbf06d1423a4388992f43445b8e905629c5f89b1aa2ac6c95e658db)
(br 95
(k 8 25 0x196228c11ce1f45c88b0e92ec114e30913144b89f0b719a314328b91c6158b10d519a4984996628c2945c8e731c304748bb0c6204328b91162a4668be19638c5c84697a3346291207d304738cd33c3542745f1722f4739b21c62ac4989113e1d232c5896e22c468710e32945d8cd18a39c519421d22ec658cd18a39c6a8a31b25786583e9aa2dc2f4509b22ec2a48b0ba16e5c8a50e9334294711621d26f86a98e1d26285c9ce28c9b0529963645b8711c62f43a49b0b73345c8468e937c32c7b0b90d92dc748cb1362bc6792228cc3)
(br 85
(k 7 19 0x36c6f8d51d220c5b8811c616226c7198a10e37c479722285b8e91861a4598e31963548d0fa2545d88d2a4528d50cb33c3685b9421aa5d86291e186598e70e71863a45998207f2842e8af10e5c84d8d519e36c598c30f639c7199a1d2204a70a51726c85611a0d92dccb19a22c628df1761826185d9d21d26a86f9c61b25c95a0de196628b714e2946089b186638a3)
(k 9 27 0x2dccb0cb2142e47495e1d2528d12943e8650613444a8e91c631c5c9861862bc668db1be38c890af1b41be418b92742bc8f0831b6344930579aa5d832cc31326284d8af1c6304b11461d23445b8bb19622c3688f1be24c6a8e31462c46d94e2cc5e820c9d14a254498af1be3046d8529c615e3a4d50e9186204a70cd13a3044789b1be354334b734430c6589d15e19c4d8e326430c528da0bd32c718d51663446091228c36cbb0d12c438c224af31432c5889b14a38c518bb1826391a1062145799e15a1b61124c9861665e82498a13a6686692a2c42ccc710e13a4d8618c7136528618c519a24cb90df23c186538991722946388f1626083d8711362c41288b10e27c4988f33c2cc5b8c114a2544c88d0b620c4d8b11722bc629a228ce70cb14a36c2089b1aa0d45189f1c624c588b70f62b4478b313233c739b2035996668990a637c578bd0af3144088917217a748668af3542e47493e1b63a47394e17226cd90cb38c2b46d8e91725280bd00c4e8d90e4cb1ce3a4718b90b91066f86598a0de27c6f92261826cb11962646c8c333c518d125c32c33cbb0cd36c26c590db2f44886d8e621c4f85d89b31c354b90cb37c36c658e922426c5c95219e2c44b8ad11221cc50a51522c46686534432c2e4c71be1ec4689115a14c6285b176224589c60872946a8db15214c6f8b11721ec37cbb06d1b62eccf0bb3446295e09b0ce2144f9061b65c8530c61a2748c71762a4b70b114a18e4d8cf19a21c548d139c344608e918e3544b84b9b62e42e4e31be224930cf0b11aa5b9b228ca1))))))))
(br 116
(br 81
(k 0 0 0x0)
(br 108
(k 8 25 0x14a4785a94e2e46585b9620fe5085b9021a64685292a14a43865132186284b30c31dc4d93e274618d10ae22c2d4470c23043046191a26422cbd0b726c11a5292a0be378770528fe26c4b88f2c42dc599266b8688891a62e46089910a254468b113630cab0a72b411a528eb12227c318d30d31f4608b90ca6285d8758610fe2ac688710de1f4448831765b85e8aa2843a8b512a2344c8a915a6684786907d1626b8cd1562dc2ccc507d30cc71ce1a62046d85d12a176528568ee22c3f8c51222e47389d1522c4638cd0951b65083f8a51721bcb30d320cd5)
(br 102
(k 8 22 0x4f9962247088110a2542a8511aa13226c5f8b90361bc3883a9c21dc6587096e5d85494a12a6484d8bb1321f44484b95e3541fcbf07923c2ece109508a264708e6136274a90611523a8528c11d64997a1260de4687f17e354558ad0ea2ec2849d2cc27c6587092a2ec548912d42ac1fccb14234c0e8870fa196738b70b72ec2ac6b10a2d4568658b72cc4a8c134424c5b82588d0ea598510b332c2245d16a2a4568d30951563f85593238424ca503f9663044a88f2745c8eb31420426c990991f43f8d51a62fc12a4d9521ce25438992152528608d614a2f44d89d2dc5999e38cc50ea2a4358870fa35432c7111e3244085115a224508cf0c92ec718358af24c2749716a384c7)
(br 96
(k 8 26 0x511861ce698c51c61c65d8628bd0f45c89d0e313e328a10a71c62f8539d618637829cd31dc1b48710216a2f4c913612e598db04294e244758771362843787f14a194648ad13a2c45c84192a2cc6d9ae13e30c6291a18616a708e7106254318a913e1dc758db0ca16217c509ae314af0e1126314578a109d39c314e30d13ac4d86286d8ee4688709d35c0a43e9621a65397e16a29c5f84f8a11862bc4689535c24cb30ad13a718579b61ce6286d9721ce2747d0e719235c628b513e2bcb11c26386185d94a35c2685e95e1364b8204612b44483b8892fc6d8538bd27c638528bf18e35c9d08b1425c82488b2c42c4d3097324cf)
(br 94
(k 6 26 0x3894e26c4f87599625410a5392e0e6368d70eb3442a4ab0eb19e5d8e30eb2343acd50ab17633c398b11c635c36897152578759921d6628e716e04c5a8e111223c6187f)
(k 9 34 0x114cf3ac4f8e319639c4a8a70ce234db0d60f44989913e38c538951ce35c4b8791cc33c738a52446887596630c3acd507593a5684b9921d6558658a907224c718b71421c4688ab2c42dcc50759aa344218d719e39c568c507a274490678f22b46b8e71aa13c33c5f88d0c22a4428371ce1b46718a16c550261fc2643e8b918a1ac348b30e6354758ab19213a6b89314e30c2a8508d51522ac284e704687d19e7389f17e35c2c8d52c42dc548d617e0de5c9961aa2146594e1c6628ce638344e70d62845f8468bf24c254770b71bc428639aa14a2d8db0d50e71aa2fc3b1b65c8738db26c1b613c752642b45093e0d533c5b8c70c735c6889f1365885b8852ac344cb0b910a32c6a87f13e31cc534c16c658891921a42487912217c4d8eb0b11ce678638cf35c5f8a71021a6106638eb2b42dc6492e1b655839cd727c598758249a62dcc50cf0a131c4a8c309131434c5b12e1425f8309666a8659c6578548a53840d6698c51d61966386395e15e23cb113a18e3ac6993e0ad31c6b906162314c30c732414e698931d62cc5c86998615e628739964a84a93615270834c8f11213e759a215e718db2d417e2bcd514a1fc478d113e15e5389d1962dc34c6f1561a62a4e70d314e32cb50eb2cc6482dc9d1ce30c0c98e0af354678c713a2d4354e726424c5086713e2bc3f8e719230c5a8da1aa18e4e90a13a718e12ec2746a8498cb106324b50fa0ae558308c92dc3acb908d16a6b8758d51ae678559b612e718d106a972344448e7192538648fe0d7192234c70b5354498db1723445395a1ce3acc50a10eb24c568971c61fc5b8ab1ce2146594a14a24c6587f1ce2d4638f214232c6b8e72a42e4618c91aa2b43f8790c21b45489b14a344bb1223848b))))))
(br 112
(br 106
(k 8 25 0x2f4eb1be1365483c8da152428618e61fc3148b13213e60832c9f2cc3045e88f10e2cc9309116e5286c97230c719b2166758d30b32344c85b9521864185e8a9284244a50c11fc5c8608a933c738398b323c6f92a0c327cb50951d65586c822cd91d6658a10d32f434c810eb2944c84e98620c5a8b91ce2ac5395a0a73ac6986d19e2845c8b714a588738df35c29c678b313e0e64489715a18c2b47f0be204628a11965f832c2acbd29c5287b16a2c4328cf1b22041cc970ea2fc608e33342fc5a8e311a2e4678cb166314528ad10a30cd1)
(br 81
(k 0 0 0x0)
(br 101
(k 8 24 0x9513a3443288d0de304254599be2e42cca50a52ac27cc307592e5683a86515a33c468571b26d8618d1334294568bd21c36c678df1662341d4a51b25786f8cd11a1d4578c90cf2747f0d31be334608ab2fc33cbb07b19e2b4648db15237c2cc648ad194348d317615a334af1121be334bf29c3ac668db19e5b82e8469b23344a84b9b62e4678669423245b8bd10e6282b4cf1b22ec338b911a30c508db35c2ec548df17e2644b8ad15629c618b31a22dce7)
(br 96
(k 7 23 0xb51c4712bc5c8991066285f8fa274548df0e333433c8911e19a37c950c5364558264c512618a448630fa23c558831b22d44a8df15c254c309f1a43346f89f2f42cc33c9310a38c4a8d31061865e8df25c2f427c5798a2a4598df16a33437c668a92fc2fcb91865b8718a913a1765c88311223c4a8bd15a17a618c9156738678d91ce16e4a813cc520c3486495a1b2578b918637cd7)
(k 9 29 0xc914e0873645d88133c508b51b62942ec7598a1a6364cd0cf1d62ec698b10cf2849d0538a534c598bb17e21c314cd09f3ac718b91b6364af2b46b84b8d706d94a2846b8b52bc15e6890e254588578ad29c3085899a324224598bf10629c508698c92b4bd02c9722b4598b10962844d88d1ae27cd937c112568c50d22fc5987d1921a63ac6294221c668a709b1a61365d8db1c6314bd06d9be314758b319e38c5387d204294578cd1be3247f06f97a3348b2dc3342dcd311a2f4588db15e1be33cbf08f2ec4e85d8d335c37c6b8b514a6886d96638c628628df19a1ec589d61be2ccd9172498e316e668c302a13c318b313e15e758df1b61a2368cf1220c46487d1b21be28429c6f9b224c5b85b99a2e44686c9c623c2cca50cd3446709f12e2dc4388f17e2d4648db0df34436ccd1c6364d30671a63344d8c91a22c46188f16a364334718d12b49506c9be23cd70689be30c478d91925e8758a11ae37c688bd1862ec6988f27417a668eb13e3246989d1ae14e35c4b88f3642f4e317617a688cf18a3c8e218a16e668d30cd36c2dc8315626c5c85b8d32f46487595216a458bb1b2274468164718d93342fceb0672944686c8cf34c1c66688d21c38c418cf314254c30d91d65e8698eb1c62a4af192568578cf1763343984f172274468d91363ac8f06d95a2545c8c51162ec6c88f156234618c91b42dcd70cd3448505799e2744b89f1622345b8b51762a45e8d7186314688c910a738578d70f60d4758c917e33c668d918609f3645786692e2fc758b10e62042bc548d929c36cb90bb1a22b95a1b2718668df27436c5098a1762d45f87b1c62e4628b124c2e45d9ce21499)))))
(br 108
(k 9 36 0xb50871aa648d31822ec3a8b1152264388b30ba2345e86a91e22c6285988f15a2d45e92a16a538a106718234c2b87b31c11619c59835176304538c71b65685d1021dc4b83e93a2d4628d32fc25c6289510e34c9f38c38c6d8c312a22c4688717e2acd104d96e214498711a20ba5283898a2843d89511a264608971962d4d719a33c418b909b1a215a648cb09920c324a711e1565e8b31aa2046289f0db1961944988f1c62046a856966314cd0b11aa38c598c512a508538c51c62cc558cb2942cc3e99e17a12c2c8c70fa27c4a8d119612e5883d0ca2343d8a51aa19a5985b98a284b90cb1661dc588468bd1725f8598fa26c638db0b117e6498616e32c6d8c51aa04c2c49f0b71b6618970db18a3344a8b91625685f8529561fc4f89912e284b308d17217c36861112174358459a218c528e3026354bd14e1162fc4b99233c9104e8ea1724a8a511a1dc4488118a27c478cf1aa1f42fcb31c60ce5084d8c92b4274a70a124ca90a1047142458d10d614a4d85291a1323b87b13e32c4a8a735cdf06a96627c718db15a2ac5f8d711e2e426c274c91c635c4b8a51861666a82786f314186628db156478328348b215c6d817176668b90931c65a96e18a35c4787d1862a45a89f1b62344a8b917a1ec418e216e6785d8b913e2fc668cf16a3143588311a2544b87b17a2c4a70ad0bb3549907d14e2b44a8991ae33c5a8a917e10c30c33ca716a2e45887b0fa20c4d8990d64e86191a1aa2dc448a91062fc678de13ccb33c528c30b21543189f1ae12c378790e217c418a11262e45887b0fa254658cd0c916e5684e86595a1ac5088319a2e4470d738c4685398a18a2cc3d8b113220cd50bf0be2b4669361aa4786297a458d13ac518e7)
(br 106
(k 9 29 0x6588515e24c4b8990752e42bcb314a0de628cf186698bd13a22c5084d8719a60ee628b915e28436c579861b64e8d114e2ac678893044f8cd10635c5f8c71621b63245d8d71c6126548b319e1844a8c30ea144628ab1722c436c718b90c93146894234c0ee5d8c90c62c44b83b98a30c5f8b905127c2ecb32bc2cc6399a18638c598bf10224c698c50b318638cb905f19a1d48305c95635c5d8a919e4897a6f8ad20c358870fa23c6b8a112e314598db136224538d112622c5f89d16e099254628a71a224c2ecb91122c45e86f30427cc90df33c568598b904d2541e43d0ce2b436c9b0f6156264bb0bb2bc2248314a24c17a5d95212a6086099221c679a61b630455841106254538d10fa29434c5f14222c850549a6658698830a621c478ad14e12a5586f15225c6589f0f2284448c9334e70cd08927c558671062443a8b118e12620c478ab2ec2acaf10216624c2749f18e2c4d70b31125a8599a61ce4d86989b1222a4408ab1425e84b8449a62dc3b8510d231c508b511a2bc2dc3e9763344e99619a32cc307910624c4d8c91a61a6548990371524385496a18e6186199a13e588548c711a334559165684a8b30ca21c6989715e0a22f4b10ce0d6618df18e2042f4830a92ec21c990891825594e648571762140e85312e1b42485d0860a4088ab12a28439c578852cc3d8c10a516e4484398629c638579a6102224910912f4224a9314106618c91762f42ec9311231c31cb509115e568b3344eb)
(br 104
(k 9 30 0xb51ae63891162578b518a204248750fa31c5087b08d24c528c1196698508c70b534c8f0db2744c810cc70fe568638d711a458578cb2ace319a20c5f8bb0b10c927c538d71322a45d8bf0a72e42848b1060fa35c698a91764985099a172478570b113e4a86498a11e2bc658588e66d86390e1ae34c648a91063345f88b18a2e4448751425b84a89d1422445f8ad17217e5385399a1c65a8bb2f41225e8570b12bc3286d13a1d45f84a99a12a2d42f89d1a6658578fa062568579321522b46b899284284c72ac32426caf13221c4588f17a679be1622cc5585a90e1964a86d0c72fc19c8d1922945c88517a22c488a106d1a6162638a51722bc6b86394213e598bf2dc32c4e9323142ac3e84a9ae32c288a50a72fc6286317214e314930ab26420caf09531cc10d313e2946b8b518a2fc4486997212c2c8608f617e2e46290617e5785298e16e5884993216e6d89b16619c4391e33ce714630c29c4c87d19e0ea5e8608be204718771922344d8ab18a31c338578cf1c612a5e8419566f85f8a71322e4738af19e2949108d0a72f4368bf18a33c4e97630c39c508c516a19c3b99a15e18a3b83a93e2d4638ab1862946695a1c62f43d8cd0ca2645687114a1a4498c31ce34c870718a12bc538c31523144c88718e1b4678e72142644088d1b637c558c510e38c4885597631c528c323c1826696628ceb)
(br 102
(k 8 26 0x5e9822846485c96235c3d86795a0a73045895217a338c50c30a12f44d8d302e2ec990c12142f48d0ad31c29c618c515619c5886998226c488b712e164274608ab25463996049992538b50fe2dc628b913630c338d718e478a339c6d8b31022fc5286784d9622e4628a31920ee5f834ccf24c11a738f635c1a6588a11ae30c2c4638f22a4cb0a51522b4448a11a628c5b9b612e2d4638b918a194538d311233c478931522345f8d7146599be16e2f46b85e9963244d86597616639c930951ec508498429561943e8a11ce6286596a28c35c5d95a14e33cb905996e6d836c5f9822dc5194a1ae29c6487b2c42fcc30cb0cb2dc648a115a30c6d89b0632c45d87b19e2d45193e1821ae5b86710e2d4628c317e2c4738a713228c8f05b96626c3b8db1ae2fc5a8ab0fa20c538b917a2845887b146264254ad18627c6592e758e3)
(br 100
(k 8 26 0x6386394e25cc124c3e8cb0ee19c304a11a61822d4a50a521c34c5b0c72ec31c31cc12f418e568bb1522d48b1ae7186998a26414e578bf18e27410e2f9262dc698b112222c5e8bb17230c2b44981b17a2a45d94210223c204af19e16c5889d16a13226841972174238bd0892fcc50790b1294538c50ca2d433c550b92ec148a9186658274c518e2dcd737c30438ccf19619c5c8c51ae16e698c71324a85a8b714a33c4788b11216e1d415e4d95a36c5f98e18e588931321c62fc3a85f98e224458b10b527c578718a90f62c4ad1322f4c10b717a25c36c3b162244448932e4629ce0b131c478b71861f4408bf14a2ec608d72cc32cab1461b611e37c930b718a4285b92a2c438cab0bb294698b31ce1b45e8990b71a638c448e71be60839cbd15e37c5f8e316e31410a499ae0fa16c810db1ce38c7b1a612e5884e8c72641a642956568598bf11a2a41f49d13221c3a8bd15e2ec7199628ceb)
(br 98
(k 8 25 0xa52fc34c9f03d2b434ca909f2546b85496223c304b70fa2141f4b538c284cf0bb1ae15c3b8811621d4598bf12e34cbd1862445782849b0c332c4986994a31c5f8af1ae1861e430cbb1a60bf30cb30612b4bd0b927c2f4508d717e2d44996e08b2f42d4cb0a62ec4d8652242646985b16e36ccf37c558a70569962c4508751322445c85885899613a54887172284df02a4509be2945e88315635c4288d1726d91e29c38c2d86597624427cd718e2ac6f9821ae124af0a917225c5d8ab14a29c5788910a234c339c5186b8bb12e2bc37cb10df2f4598c31022ac719361ac1686508210c0a8c31422d4558a91c62c46b99e19e2ac5998215e39c8d0c12142c42e4d718631c438b317638c8f14e16a33c5682b49338c6088f14e2cc6188d2dc2342f4ad18669826c1bcb11761943a9be1f4468851822ac2dc608e335c698ba28ceb)
(br 96
(k 8 28 0x12a35c34cbd0fa0d65088b0c31a64e87915a17a638419622d41f4ab0a724c5f85389307a144358c31760ea4384598e17e3e84994a2ac5a9960d729c6391e28ce70e71465782a4e72e4468b310226c678388659ce264548c30ad2ec30c950c718c4d84d8af23429c4693a11e2bcb10b12d430c5d96e16e31c5989936c25c5a8c31b626ccf08d1620fa438bf16631c6789b176698a338c2a46989516a13e2c4d71422942c4db09918c5789b0d314e2c4891662ac7182c89f16235c498b914a2ac6d8d333c1ae6d91a0bf36c294d71161e4318b511226c498b31c65b8698cf1b62ac7397a16a36c718ab19e2ccc3146758df)
(br 117
(k 8 22 0x678a11b638c37c930db29c254598d718e658538e315a32c850bb18e2fc7185384d93e2cc284c31026586394a19639cd71a61ae37c4b89f136568738db18e418658ad13a2bc6d9261a632c8509b18667962079116274508bf18e1ac5b88332c568911b634c6b9523889d14a1744b8b315e26c3e8950bf2b44086f8a71622043e89b1422fccf1a624c4f85f8e316229c5a86d16614e4f8489521424688113618e25c4995a12e31cd332c32c8508d36cbd0db0db39c4e8bb1ae1b4388ab19e294428b71c62a46991e3d89f09f33c5e8d3186076558659260ea254328e318e24c7d0e72a434c659ae06f32c9b0d71be528658c70e3254238a90e21944e8751262ac8b0cb0b12b4718df22434c6b8cb21431c8f0df29c2a46b8e31be294458cf18e5b86b8d318e33c2686d1562543e8bd1061ec4c84d95a2c4488bb36c196678e31562946d96a5c8a3)
(k 9 29 0x872e45a89d17628c17a718771262bc4085c8e330c328b719e0e25a89f0ea14627c3a87d17e2bc5a99626cdf04e8bb14e25c4088b38c3287510626c478a316a31cd707197235cd30718ab2f438ccb0ab35c678bb15e23c618a329430c1266f99633c6988b14635ca903c99624cbb1562cc3f87d0d61e45488716a224658658ea26c6989f37c578cf10628c5b9421be14238c38cb910625c4d8a30fa5e86d1560b45482e4df34c598a725437c37c2fc750e626c3e97a1864a8570b926424c970df23c518810bd1965987194a1be54837c4a97a1be6189715a5a8250e31966989f06f87115a10c409c630c378251061944b8d316a1cc5188f1361d4d715e29c679221be1c62fc3e97a1a66b8a515a29c2e4c715227c4988313628c679621726d82e4b715a32c2e87d18635c2b47f14e33c4e8698cf12e2546d87f15a21c539be1a636cc70df15a35ca10b71be4786f8cb18e36c6b85326c31c6b8db29437c274c71c635c538b32c433c830b516e4f8718a122c1225b8cb0d210c5289d13e2c45d8ea1be2cc508c72fc26c558639c636c618790ad1ec588a90910a52ac438830c22c4df09516230c4f8d716a184970950d31225b87919e5d8a705b8b91362446d9a638c438b314e35c678c31621ec5d0df1762dc4f8e319e1f44786d95a35c710b90d337c5d89f26414a6f8b716a1e43d89119e21c4f8e31ae2a4599165e8a339c2e41ae5b9c616e5d85699e0e72dc5687d19e22cdb1362f44c8bf18632c85))))))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 107
(k 8 33 0x748c11222146a8b31b6334648a31561b2284610bf18c2dc608a12bc3348912e17e528950b71221fc334db1bc36c2bccf0564d8608cf32c1ce5b8cf1aa3246592613a354bb0b738c32436c8d1c620c6c8950d927c388631462ec4b88914a5c87195a11626cc70cf15a38c5f89515e2e4b10b919e172468b118232c738bb0b33344a94e0a31966c8ad1d21b2458ab16635432cc91820b26d93214627c6c8cd08929c4887392e2fc29c5702b2944c8ab1aa2c43384c8951165b85c8d91dc2fcc715a2846d96a0952c44688b12639c569a61c62b46089b14e20c2b43194614a304890e721c2bcc91a608b23c6f0e32c43249518e11a224d53142845785b93e24c5f8e30af2ec4c8b314e32cdf)
(br 113
(k 7 21 0x5296e1722fcdf11a1be6386f9a22ac384608c7156678a305b996324638d11be2c4ad0b71be364598d115619e2fcc30d125c5488b1723246396a17e318df33c688af1c212a2888d0be142378a91362e4368498bf31c5d8ab1b232419c5193e5e833cb715a16e4e8c316222c6989b17a304c5)
(br 109
(k 7 31 0x4c85d0961bc538df17e34c748d90c93444888914228c5d85397230c3a47f0e927c364870ad172548c10e71424e8748812dc324ab0b133c2c4cd04d96e2c45386910225c6c84d1522446189d1be39c648cd2342dc738df14e324b30398578fe518579d22c4468cf0bb1d2538a910a0a32648718231c6697a19e304568e708b2f426c631922a45d8b31be2445885999a17a2dcc70b72fca5)
(br 103
(k 8 29 0x9f146146478571321724b8710951e42c4bb0bd2d42849d08f294558af0df1d2264388ab16a3442bc5898a0561e4a520c2c4651b21a220c7490e1b25485d96e10a2344c8ab16e204738c51dc2c45e99a1a22e4c10e9224304748b71762944f8871ce37c2c49907934421cc726c3a4930cd1762bc588c513e284e104197a2e423c8d1ce28c28cb51b231c4a8ab0953144c8629c21c239c3d99a1465894e1522f44a8b50b722c478b109d304698428bd294708e72fc0e25a85a8b10692e4951ce27c5385d1321e44084c89b14e5e8c30ee05f22c6f8bb0f225c4f89b1022f4a90b12bc2e4c1065384cb)
(br 101
(k 8 21 0x274274b70b12d43a95231c5889714618cad0b130c1766389d14630c1f91a2cc2743a91e1c22c46f0b10ea4f85690215a4984694e1622e4618c91366f82dcb318625c538ad1463845d8b1182668274b710e34c538e10b719a5984e96a18c29c668ad30c58858942176639aa15a19c508c71262cc4d8a91aa1425a8499723042e46093e172668811d20f2204a72f40a6234b10b10ea54811c752043246b0cd2dc2a4b912213e37c4b87116a3349509d264518bf0d516e2643f8891462fc538cd2ec21cad08b31ce7)
(k 9 28 0x6a86a9a22e47085c8973342e4c50d512c10e334d51422f46f09d14c3544b8bd0d614c648fe17a344a30b91122b44d8c522c4082acd523c588204d11462c44e9ce25415a26ce70bd2a4354c516227c7088f34c2ac699321aa31430ce729423c508c912a1aa628d11123846683c8c539c5c8130cd13e39c4093a5d8698d110622c558a11921a2498e70c52c42b45e9721a67486a93e1aa3447392a17a3449b0739a24c84f842883314c30629a222c4a9120ea4e8bb1b25785d8e12848b28c4e8d918623c4d8a53143989316a2a4428709722343245d8933a44f8354409b227ccd13218a608d31ce5b86a8c91122744986a8d1192384af0c51242c4628b60e62044189313616c850d5244314648fe1aa558589863a43449909f234314a50c515a3847487f112344518931564b8314c92dc3245b8c3026254748bd14a25ca90af1422c4568b9112324528b71c2244749766f8458c916e264558bd1861ec22cb91222bc6a8579d21063a45798a2ec23c6f8bd172314748688c511226c4f8b1354671520ee09e6a8c910215a738c30e923c4f8d134c7098e0d53a4294c51c22e45e8e70d513e608b50e937c1342f4df15e2d4639a21166c8628d516e2d44c8e11b21022d4bd18e25c5c9561461a25789f1ce31cc304f9822dc528970ab344628d9186668254bd1ce37c418cd15e5d94e1d22d42dccd04916a31424c8911a3345089915223c164b7354354d305d9b2304699c213a3342b8a91021fc488df11617c638b108f3642c4e11d2618668e118a558498d516e2bc628731623644699214218a6f8d9132304318cd11a2ac6989f1925e84e86199a2bc548d518e364d10c90d528c538c513a2c44889f0b537c354bb0be30c638b739cb309506f1462b4558a715226c4f97a17a4e8688bd1a67487497615a3a4891b22dc2cc7485199a2b45887b1a63846f9861b2334708d117a1ec5899209620c5183f98e2ec618c939cbf)))))))
(br 115
(br 114
(k 8 22 0xc30b92f4314548db136284df0df2c4528c70e107f2f4518b318e2c45a897126568cf0b31760dc4289b0ea27c518a11c24c8558db19e31c91075172688cd0c70ad2cc31cbd176136618ab0ab3345f8a72dc2fc508b91c219c6188509e17c548a51622d44a87d1666485f8538a3324558c71422645d8c51a237cc117ca914c1fc2d0c11443586511e21c304a704f0dc324549163342649716e12625c5588f11629c5f8279522dc668c112a33c910b316e2a4d108915a3786893618236c4c86f1563444e89b092518488c131c22c4d8d111e33c3e89d10e2d4a50b72eccb)
(br 111
(k 7 23 0xb91562945685792a2a4518b713e2646d8c71d2102588578db18e124bb1161c25085685993a24cc30cb14a6984e8b3050976698890732dc294ab0791845a87098e1d2264289622a42744597e29cbd0e126c2042ccb11863a41fca910e1964482994225c3a4b915e1625a85d89716a4c85d8e927c6798a14e2e4658b1186142638a93341b6628d31422e417c5c8491325d87099e0be3848309b1b64083a93e334d5)
(br 105
(k 8 29 0x2c8a919a30c3b4669161fc5b85297638c2ec950e31963985a8ad33c3a4af0cb0a73a4510a919a2ec830b51da38c668d612632c5d93225c32cb30951324d8598c313632c812ccad1d44389f10229c5484715e30c2686b12a0bc528510e62dc2b4cb10a2d44c99216a38c7686112e28c4d8810fe24c6792215a0c928c48895284328b5132224528730519425b82dca112c26c9f1ae1125585695216e5d97a1466d81589316a17c2a4cb12a14e5684d99e2ec29ce914a5c87689116a28c658e315a31c2049307e0e4448511862dc204ab0ed2642a44194a0da1f47f0298c3284258732f41467680d893156294a727c23cb90ad14a7485e9ae0e625c498a92ecc10478a5126608bd0f22d44a86d06d2843588115e28c4385e8a52e435c5e8a52ac2a45a966146638518cb3242dcdb3442cc6d8bd16e1843e8bb1322b45485999610233c930b31b65582bc4916e33c91075304d5)
(k 9 27 0x5583695a2c42acb71aa1324e85797235c5485c8af2044882743398a2c46a8a716e30c4a99614213a748c517214c3f8a71622ac2c4af1da2d4bb04f9961b45c89d3447199a29419a5c8c914e2ac618bb1ae32c548e11aa38ca31162fc4786a84b8930932aca70c2126648e90cd3143a4b116a1525688f0cd13a6186297e1262c44f8bd132314e10cd14a2d43f8771062f4518e90ad384628bf176274478a11da30c8b0751da112628a917e18a6689d0a315223c3d04b2e427c549261621e4ad0730f221ca503993220c548a21526486296a30ccb0c50892ec0bcbd13a30c519ae0731d44082f9da3545286597e1da1d4498c51aa3c8518d52845a8508a2142334579320fe5e8224a30b2144528852dc3a4319ae17e28cb934412c5f8bb1322c4478ad0a52bc30c3e94e284264650a51ac384b50b924424ca316e1425e83188b1da2944b85f17a2fcc938cc10e91da18213e45887142719c6569461b4318bd11a2a45f99233c17e609261da23412c911262247d0719da324468b517a2d8508cd17a16c488a90fa398a508315a2a43e9621822fc749560b71265892a12a22415cc91da182718a919a2ac254a508f24c2b4cf0e32742b4608732f4c308b18217e558bd1226280c2458cd3242889118a2ac5f8ed15e4d8548b11da2344b8951121441d4a50c610e2c4ad1361625b8a30628b53044a88b12e1fc4d91e0a616a6095665827c4d9462a4528950bf144588590ab1a4648cf344708658e91da38c4d8bf14a38432c2998a2f4bb31c5899e648e103e2d45f84d95e2a4478910e924c2f8d10c91c25b8459961d22b4618b72743a4bb31c162638c31d22745486b1c63846b8d115e4b8ed0f22f46a8b913e29cb30569362a4488ab19618e4b89f1261cc6187f16e0ec3c8d11462745386b15e2cc5c88d142264db))))
(br 113
(br 111
(k 8 24 0xd71862fc2c432c8502b284348a914e2dc4f8b315e5c86993a2b421c4f89d31c294991263a4619421265f87317232c2fcc710a1963283d8d22dc548831d228c10a4595615630c638e91464e8558bf18e5286b95e5e85e8931423a4428a714a2bc5b8b9156144568c71465a85a99e12a2d46b8911461bc16c830e21d22f4930d32844e83f8fa1d4678c70b71721c46793e2642849b0bd32cd10af13612635c4389530c698728bb0ba204b914a1a63e8d108312a6784f8bb2441ec5d96a6a8274b710e2b4688cb0fa27c46895142354d9)
(k 9 35 0xad1d215a658a30b629c768771661d24988108b264688c30b911a5b8508af33c22c4e8bf2d415a5a8bf0e213c5c8d72ec2b4db0ad0d121429cd719e1cc6185c96a1165e8bf324324578d713a528e131c13a294e9132314274b712a32c548911c2354518671a22bc97162142244284bb1d236c6187697a2c42c42ecd517a3a4af0768b72e46193a11a1365095a15e30ccf0db14a33c218bb196314bf0c509926c6a9461862dc234c719e2fc628d51b65a84d8a90fa29c398cb1b6134428b514a0aa5f8d50a730c2f4b73241d4528770bd2dc6786313a3146a865384c118235ca11aa0f42f83f0962046d8a70aa2244a88b1662ec568b112e17a528508d72e435c6a95e1426286b8c50fa274c30b910e1ec408cb14e5b8a911e1862dc6088d15a284538bb18a2c46d96a1ae1762dcd5186314478a927c2f4658c10d22d4628bb16235cbf0c71762fc5c8c50bf2742b8bd0f62d4274c313e17a51852952649ca0931922345d89b16e204538db1ae2cc5f85098a0562bcc304685625c498ad32ce50d715e3545a94620c2f8ed17a3846889919e558284c11da1a233c488c916626c3f89f18e5186796e08f1925b92a2e408d2c41388311e15c5f83719228c5d8b31325b9ae15e1a26094a15e3b45b9961522145c8b106a2cc1b8bb12a2642142b0de1fc348cf1a231c508bf1ae628578891722ac5d8b318a33cd51ca698608699aa32c6d85a9762745589f0e52f4294354e11ca23cc50a118a2b43b89331c264528b50da34c4888113e314b707d1c23886489110e31c2dce50ea2f42b4b114e2ac6d8b52fc2dc699a21462fc5b89d0fa2cc6884c97a0ca2844a8da2943a88d35cd9))
(br 111
(br 116
(k 0 0 0x0)
(br 107
(k 7 23 0x891562642cc7694228c7289b18a1866a88f0a12d430cb714e1a64f8970e2176274e10e116a20c4d8970bd34ccb05f294284618b331c66825ced14e2bc5f8a516a1ec24cbd0a732c274b71aa648558b517a2044d8ad14e3244f8b718e6881d4b317a2944f89512e17a6384a8c508a408cb0c3234348bf08d1c23887091e344d9)
(br 104
(k 7 21 0xaf0bd3846983d96227c418a915a1c22f44797617a1d4ab05491217a5596e0cb2ac648b10f62ec698b718a5f810e408b71325599a1962ac4e96a1061222b4419565397e21c2a88509620c3e87117623c2dcb11c23242a4a70af3944f8cb16a5c8334ab1423245a87d13a384c706496e1d44783a8b50be658a710a31c6c83497a6786385f1c22ec5f87518a36cd5)
(br 98
(k 8 25 0x419963b4588bb0a136c318509b21425e8990db1e4128b71424485f16218c548991aa0c65286d0bb36c28cad0af33c07e578851da25c508990224f85697a364c90cb17a354638cf15a36c4d86d88b294578ca12e598478549463b4598db2d43b45e8a916a2c44a86c9b6394bf04d9661e4438a319e264cd0651662fc5c8890f62ec568d50872544f89b19e36c509a60f22fc1d83910e36c5b8c9132284568af13e2ec27c2e9aa19617c2e97a13a354a30cb166588b51a63346782285f2e4c3)
(k 9 30 0x24c578830a726c29cab18e14e6c8970d53344e8b719e13614e498c916e25c698cf15e19e5d88d384354708cf13a364548e50ea2ac5a91e1b62ec649120d529c5597a0f627c324bb1b236c294b70539a63644d9561a63246d8b721c36c6993a13e334970951aa224a90d931ced05e9da1565889f16a26c4b8cd0ab3544c8831523946c87f19e619b66792e204448a30b22544584d15219e364a70d931c378631622845a8ed1860db19ccd0a5186558769a639433cbb06b2f433c36caf1422f42f46f1ca15e2f4871462344e8b11762d4e12b413e678ad1b230c7289716a1b2384448d312e20cd50d915a63850962176394528e136c364698cf16a18c5e8911522c4cd2cc2842acbd0e10a21564387f1422344282f9860f41b9b22d4418bb15e34c1562f8a11c2364598c33545b8408569c2074548a51122ac598d312e15e5d8b533c2844287d15a174528bd0e12746a8b50c31627285e8e118c384cf0af27c769921b22f44b8cf16a284438b71522b46499a5c86c85e97215a698a31aa1a64a8559123945a89b1662dc2c4a90b92442bcbb0ad24c1ca2bcb90ea16c4c8d51a62445985f0e21122cc930fe1265d85c91e1264b8498fa708498b916e2c44d8bb3243647286c8ed2e42d8b316e2b46684d8e52ac2ccb51aa16223cc90bd264c30ad1c23545886c95e1c26384e9922942ec708d523c354b336cbf09d1660be5a86f1361fc7284a9522ac4587514234c5d8b114e224528528b533c2a46d8951422044588312e29c699261421065c893156184698bb17e7085c8b11421a6328a71561d49f0a117230c4b8e11b634ccd06506716a334518b11764a8750572cc284e509312a528a70892ac6797a11236c678d30c32843a8bd1622e41a45c96a0a91ca1d47d1122ec378e11b2529920b12f42e49d1b226c6d8e131ccb)))))
(br 109
(k 9 31 0x13a3445287912a25c468b91ae24c628a10b7384384ad1d213a19a5b8431522e4438831d24282bce116e314768e90a2224439961963a45b8fe0ed3345b93e19a2bccf0cd10a6a89919222c2e4578cd0661ec418bd16e294688ad19e19a2f4890c52c40ac9f0fe24c2e4578bd18a224e905c9426a85793211a6b8c91866083044b9da2e45e8d112a2343f8c91c23a4548d523c2a4508af19633c4b8b71a222c768e110226c318bd12a30cbf0bf11635c528c90be3345b88113630c7098e18e1d22488319622c5486b18a344438c3162284768e116e2cca70a719a2e4618bd1762145b8538c71162dc4e87d13e25c388a13a433cc91823445f9b21423b4708cd0cf19a4f8af1621da5984792a16e4c8479521824b89b1b219a3c8224a31c2408509561b2538748e131c214508bd0fe26c6c8e918e33c6198a18a5c86297609217c588c31023345b8b3354688c934c2f42e4d7146144568c50b906f2dc568773842e48f19e1865d87094a19a5886a8619ae3845688b19e468638e11aa5387085b99a2946c84087318a6185792214e5892e19a2ec5c8c719e29432cc10af1b42c4c5067996408499aa14e32c892ac1963e89f0489aa4d8a71161365b8e11320fa3349715a2ec1444b86d2bc384539b215625c368ad1c24e8568c11764486699e5082dccb18635c528a315e2e4708bd2cce5)
(br 107
(k 9 28 0x11a0f25d8cb3544e86097a1a2528a70c127c32cb50d922c5f86895a05332c6091215a32c6089d2cc2ccb909b1962e46789d17e27c459561622aca303c88215c3e89916a25c4e8609720dc458459a210a3a82492229c24cc71562fcc3394698c519220c5b8394a11261425c8af16e20c2446798232c648a70b914e294498950f22c43a86192e19230ca11361dc4586d3643141c4c313e254648b914e2946a8b71565a8458d91ca1a45c8810e5224418bf0ad2ac5b8b52ec23c6a9a21121124a88d1ca2c4d338431c728e115e20c2b4d32945a85d09e29c4d8831662bcbb116176508508af1c24a8528a115e4e8bd0ad0bd34c6590a0ad31cd10e527c2b4408b91562cc5789d14e23c698ae0e52b4658599a615a5a8a310e4c8618da1324885198a172668429921665b8cf3b40fe32428cb106730cc70c71ec528bf1122f41dc4485794e21c2d4b312e1866782d8ea14a468b908d186638a30832745884b17e6085395618e658234b91da498539362dc4c865822c6d2dc618bd1821822f48d09d2cc30415c2b1bc1246089d1464f89305f16e2d4658531661dcb90588ce638218311a22f4538571720d42a8c712a279b21262b4688489722fc5b8cb13615a5586891214e2c4c1132698418c3354e9)
(br 105
(k 9 31 0x2bc7719a2a4679761ec418bf0d615c2086a9221946886791619e5b8a10c51aa5585a8d519e2a44589b23c15a508419323545f98e19a2d43148d3042fc6289b1260c62b4c11aa1344a84392e2ac6896218e334cb2d4628d10ca1ec238151322243c88519618a5f8b10d924c5d8ad12a11a6a8ab0bf2a4304418d533422c5d99e529d2204648b30a719a11a4985091e3246886a85996e23c6497a19a5d85786596e2b4748d1294254d90b718225c5193e14e364458d11661b2508951765a85087912626c5388b13e25c5d8a914a16e20c5387b2bccf3840e65a8810892145386292e2ec27c9504992e4584b9361421784b92221c5886c8cd18a1ac408b51862244789517a2bca50ad2a40f64094614a264568d91422fc668a911a5984b8b33243a4478c516630c6d0b308629c5685717a184478a30c52ec2949b0650e6468538d610a548813041d44d84910e24c548c30be12a4586596a1d26098e0b61d2588d917a1d2478a51162cc508bb16a16a618c92ac21c6084798e25c648a70d62d43c8ab0c127c29c7490615a598648a718e0dc599361d22b4a50d92fc2d48b18a2eccf3b424c4283510e294458650d92d45f8748b50f626c5f8a531c378ab0a52dc2849519619e6285499a1fc4086a8b128c578bd11230c688c91665c8e5)
(br 103
(k 9 31 0x26cd11562ec618ad0ad294648d512615e0ea5584c94218c458b718a28c619961363248f0b719a3245189f1325986c86099630c528629922cc5b8b11765f8284cb186294648cd166438314c116e2cc568d5234e517220c538598ad0d93243585092e23c4f8571061423c8890ea2bc5888b1762fc4d8c514a1361365d8b117e354498c93042fcb706c95253819c508af2b45f8c112614e2bcb70d52042bcc5334e10cd1361761aa669421265f8498729422ecb70a1172418509861661045d86315224c3c8971865782e8b13042dc728c709e20c398511822ec689921ca3341d8c90fa344618b71065285288b29c30c688a91622bc5c89f10629ccb3a401721c328a915622c2d15e659ca2646186c9aa2ec6088d0b21ca478a513e2c4518c50e6214418c71723345396a0611422645499a30c468bf1a221c658d51662d4638c52f43a416e649b213a5f8850c12ac214a50d9172284cb18a2cc3646492a1421965f8c918a728608e11b20a4648a10f65d86c8e910e518bd08709914a658c911a214548bb0b22fc628559725a8c30a91722146c8bd1c26381f4d90c92fc618e11d2294448c520ced)
(br 101
(k 9 28 0x5a8c90c92546885f96e16e3786495e1b22d4458d118c2dc810579aa5686891e31c254689360ea5286899a0fa29c4d8d9166204478b515a2dcab087304324508af26425c448c118e1ec3b8a919a26cc506089d284258c710216e5f8a518a3345697a0b51fc2f4bf07929c338b71a217e6482b92e13a4384a95e2b4164438a312e3245b8de12e6284e8891462bc668ad2acc33945c88313e17618a668d91662743f8950b33543c8ab19212230c6093e17654812c9f19a3e8a10af2e4334931121aa5e8668c12fc3644e90e0f22ecb70b723c334d1384931a23845f85b9521bc4683d8be2e4394bd06692e2e4648bd1c2558728b9314394510ab30c3185f8b92841ac5e8710a2174178c310e2844993e16a2f4668b92ec2dc950bd29c2746c8a7176578498b50ab39453887192384324af0d127c234c32cc19a728bf0bf344394bb12a1ca3e89317a1ca538669663143641e4cd27c2dcb929418a5785293a2dc5f8bd03626c4189f22416a2dccd13e2bc7084b97e19a394ab0fe3642bc708b514e2ec498bf2a4c709114a09c4d8c516e2bc5d87d1722846188313e364638e117e479d21b2354b106c956156748d11322ec304568d91562dce109728c304a10609c23647487498e578709260d9384950e52f45884e8608a515e31c971222ac628bd126284b906512a2ec5286c92e31c7297e14a194194e51262c45e8bb1225a8728b51a231c6c89513e20c588670d92bc598b918a6a8308b530ced)
(br 99
(k 8 23 0x8b354af14a30c3d88716e3345c8bd1662346284591e1723446a93614211a104c92fce515220c5a89709d152284628ad0a12bc5b8871722546c8264831662dc5d99a1aa4b85796a1b22c4c10c31322dc5a8c114e12c5585599a1564e8619766484689f0c92b44e8cd1223046187d18a23c8b3a42dc688e91722244b89d11606716e2244d8e5334688a524c6089110a0cd1b25f8d516e578418d530c1d2578c11b2394ab09717e20cad11e1065e85596a768e1)
(br 97
(k 8 25 0x192314314b71563345e8b30c22d4324c10b72645286295a0f2688648c5132469ca284588831aa09b3044088d15a077304bd162314538cd17e1821dc5988925c2f46314216a304590ab34417c5c92a1824f82bce51824c8498b515e284b70b50971e4608cd1322dc538c51a26a9c20c92bc2ccd913e2c4508ad0e5344708628d11c22e83c9aa15e354970d9073394950bd20c294b717e7483646a8b33a44b88516e1d2508b107d2ec5782b13a24c354e10362e44c8831822b45f8c923c29c4289f14a2bcd516e28ccd1522445e88b1d23846887713613a2dce50b714a5d8689022c4394b915623ced)
(br 118
(k 8 24 0x2744b88f102254528b91a228c6a8b51222ac1ec2ace90c53843a86894a2d4384b910e1a26a9821a2156519ca36415a3a45c8953245e8609ca0fa354729561722b4a90bd28c3649911a1aa394930c11aa3649f0e117a488a518a1823a4488a111a1d2498c51aa669662c4192384728a530417ca30e12b41d227cd91a24d86296a182488518688a72144c89312a2cc5285198a2d4cd2ec729aa1aa6c86a9721044a8b30f63144c8cd14a344708b51761dc458a90b911217226cd90f2314598d528c14a7296212e2cc528b91523446a8ab0fa29c589d21623242b89511220c628a50f62a4748b51422ec7095a5f87286c8bd2ac588ad12e14c4f8c517e2541b4a50a32cc2ece90c117a708588990d92943989312a2cccd0d11c2548668bf27424c8d0a10ad1cc2ece117a2bc688e90a623c6299217a19c578450be3446288f0a2284558e913a126518ad2242ac6885f9b23244a8b30ab274668c5354b7)
(k 9 28 0xbb2243d8b30d2234438b117a354314cd1b21aa4984993a17e3149909328c2fc458c616e2f8608bf23c2ccab0bb0c5334a715217629c6299217e364b90cd284334d112a0c92e47085d98a126568649121c24c84d8e12442b49d0d512e538cd0cd1c23247b14a0d12dc850ad0b9354ab0d91a25485c82f0ea29c4088918213a6489f17a364548ab1aa518628e1234142708d11323f8324609763146c8d10c62948f0a31aa3445a8c91b2294af0e116a2a4428a10ee24c528cd1922ac689161c22e4344c914a234559660e11566089516a2e452885162274304c517a1360ea388ab14a18c578d913a2545a8c90a72ecd50c12cc2a4384c11b23148f0c51c2458708608509b21a4539aa314b72fce508b05599a29cd10cd2e47283692619a488af162384364354cd0c61a24986695e26c448a316238414e6c8ab2e41b2668e11265b9661aa3646892e18a2247286301a2b43d8a71c225c688d52641d46c8e13043e82cccd1823146c8e117a468668bd0d9354a10af17a17c498b10d51f44185e94a1ca538629321ca2f47096e142688668af1ca4b97e13a2e4438ad17a2bc314cd14a25c850e5126334558a51aa20c568530e52c4508c50c23444e8bd0fa214c904e89517215c558bf15a2cc5a99a23c72826ce51822ac5f9a219a16a728bd1663444d9aa2a42ac294b519a284d92ece9))))))))))))),
(br 118
(br 114
(k 7 20 0x3445b89b14e2fc4489713e2f45a84d98216e26cd918a33c2bc5a8579a23644489918e2fc6b9960932e46585c9b233c608d517a5185f87096e27c658991ae29c468ad19e5985085694a1ac518bf102314678b515e2ccbb0930893644a89d1c235c678cb1363145d8248d72c4ab2f4498b31362444f8a70c71dc4188b15e2fc668ab14a2d4448cb19e6186a8ab08937c6088719e30cc9)
(br 112
(k 6 25 0x5c8cf1760f42786d05d2143286c93a29c5b899142244588bd1922bc5a8c50ea10a1466289f13a17a3b8990e21f45c8cf0852ac2b4a516e16e648b51626082dcc10892bc4e8749422545399a15e688579860cd224bf)
(br 108
(k 8 28 0x5f97e5b8a70f61cc348e915a192448438931926985b86495a4b8508bf2c434cbd0bd23c21ccb0d510e4f81089f0cf2dc608a917a23c488e917c3246392a12646824cd32ec37ca304891207c658cf0c20d43b88513e1224c8d31262345f8b117623cab0cf1262ac518bb1961265f8a92d42dc559a21162846a88716a28c658df17e2ac2fcd10a1224538c726c14c558e916212a5685588215a4c8639121125e85687d1124f8639aa1823b85d9262a4224b5083344a51ce19621c5a8df17e29c518ab1262c437ca10a12cc448d117a092638e72e427c4d8e90c726439c8f0b21724a8a509b2842dcc90b713e1ecb317a16e4e8a916a2eccd)
(br 102
(k 8 25 0x224df1b638c37cb11ce30c37ca70df2a44a8bd18e1be4c83c9222e4438d11762742142e4931ce37c6188317a2cc224599a61ae548e30891b630c2f4b91ae114718c52bca30db083344618a71121766489718a0ce5989917e5b85f8a51862646489717238c5d85c8e312a34c6d8bd27438cc71c41e42244787b1522ccd313239c4386308a2345f8af17620c4e8d128429c598e30e323c4085998a0be518611a21c628c5d95e0be4482f8851662f49f0f20a73449b0e714e264b91be608508af0a91b620c4f98630453881132244719aa0992246989d10624c438d5093294608bb0a923c5c86a88f2cc628910bb0c524c9f04f9664b8d10af2dc2bcc70af2f4e9)
(br 99
(k 7 28 0x1ce26c358b714622c5986515e30c5a88519e37c748438b71ce1c6569961d26b83a87304215c4486f13233c3e8a715228c6188112211a578bd2e434cab35c698bf13228c0d8570d6224528a914e2b44888517a39c6f8970fa2dc618b91025885c823ce312e20c5a90e15a698a715633c428b11d237cc10c31c62a4748a72ec3a45689113632cd50e71960a30bcab0e62a4378691622ec618d715a38cd1)
(k 9 34 0x2ecad17e17e588718cb1d2628284ad0e72a4751ae1ce4a85f8812642c489074942488508e712621c279861d232cab0a11ce32c368db0d62ac538a92cc30c8f0a52bc12e5683d89115636c4c8af28c6586d2f4d30568a90ee29c288c315e698810d62c44d8ab1222ec748bf1126489d11a0f62ec2b4bd1c61ac7484b9621a64c85e8931b61cc5d8b71d2518a90cb2fc2a47495e1d2468568d730c142628991d2458748c326c2842dcc31d23144d89f15a2fc478b10f21c4548bb3242cc5d8e91b630c5489f16238c910b11223a44d9566f9623a42c8691ce35c4d8950e92bc5389f1522f4628960f40b8b10ea1a4398870de27c4d8bd1d21b4a30e930c5d8589c62445686117e2746488d0c906530c568c51d229c4f9be36c2b45f8bb1b63244a8a113232c5399e25cb50df09d30c5d8a51663140686d1122445a86f95617e36c9b1d21d22b42947b0ad3246d84992e122628bf04495a599a60ab2244b83d05e2cc5789d08e0045f8d70e61b45b88d1765185f89b16a3a4cf0d319233ce71964286589f10e29c738cf0df2ac6d8a31222a4598c31923a46b87512626cb905f8db1322bc5c8a1085244df0df192548559622544b8c519e3a4438ad35439c2bcdb1a61a65e85d0cb2ac2447393e15e39ca30d31b65a8528e72c436c698699624c84f8ab0121e45791214259834cdb21428c6d9721ce18a6989f1722ac3c8db0d328439caf17a2b487087156538b706d95e27c658b116e25c5188916a4685c8ab0b32b49b0ad1a6314448a315615a5c87b16e29c28c5d9366781b46d90a2ec5588315228c598bd15e314e90db10a2cc738b115e6a8df0ab0f63a4718731762cc4584d0aa2c42ec850bd27c1cc5a885152264448af11627ce71aa37cc93042ec2445384539c5483c9422e44689315a26c5286b1d22f4618d71921a44a8b110e2fcd1))))))
(br 114
(br 116
(k 8 29 0xcd274451aa2f43f8bb1722544d8ab1c60ec5499a09c5f8d518e1523f87718431c658de19a2bc890cf25c1844a8532cc5687586a97631ca705994e5285e89b18e1fc5593e18e5886386595e244528b31d62e4334b72642a4284d517a1aa528b91d62ac669161962244f8e31362f4758911722c4b504798e2e45a8a51321d64b85712a2ec25cb30991942ec8108d28c4e8cf1562c4c906f0cf17e38c6118e324c10a916a15c5b8a31222bc648b317e33c4189b0ea30432c8513e31c124ad30c2f45f89b1d62e4214579062444c8759920ee2145e9621d630c6d16a1c6668758e31c4478558af13230c388bd1926584d8eb304c50cf14232c4d8930a527c408599322544e8a912214a3ac508ee0cb1fca70cf176568b119a3145b86591e6885983f9862dc588bd1022744c88315a24c608d51422e4d9)
(br 111
(k 8 27 0x1e4558b10bf2ec3e89111a24c4189b14e2744089913e25c508db14a0a21565a89f17636c40879354568708bf35c36ccf02f9322f42f4e718a1bc3a8a91562fc6b8bb13636cc30409862ac6788f1ae2f42a8bb0da25c2a4a514e16c4d88b1b6658618b91761ac588e11422a42849f1aa294538cf3241725785d9aa1fc588d70ea2444f8cf13616233c9d09b32c538b734424c5c8891aa1724c8591021f45d8cb0ab28c3988f12e0cb2aca514e26c4a85496e16e5884491a1265086b93e2b4e3)
(br 106
(k 8 25 0x1722dc2dca11a22a41565499613a234bb1c21722acbf0a929c4a829cab32422cad0ab192344708b1172448468c115e32c5d8bd0bd1e44c8ad0ab22432c278db14e5b88f087196458479921424e9c65c8e31b613c36c7f0c126c4c83e9ae344304bb1621964e8688a51522c44c8db09a2344e8de3242dcc70cb1a24486d91e1ae6785b87d19e32cbf0b71a22744c8b11b61bc258ab17223cad1c2418678a913a384448ab1763245e8950bd38c9f0790832fc2fccb1522c44c8658de2344489519e324d90a10b532c5c8d70b92f44c8b11821826d8658589a25d8658d11b6458688cb21432ca91b233c1f42849b1562bc6b8bd1965f86d89b17e2bca70b513e16a5f88513629c558b111e36446877132274689c21962fc57992498eb)
(br 91
(k 7 17 0x18e738cd1b224c36cc30db2ac5a86d97629c2f4bf0b509d30c5c8bd19a2bc5889531439c5888d0ad30c628bb1422d4578a719a6885483699a10e6c87517e284738bb1a231c4c99616a2e4598c51b616625cc30c320c30ca30c521c2b4af0c52ec538a13842a4314b917a2d45186c8cb2fc47860922172639c616215a658bf166678eb)
(br 86
(k 7 30 0x8b15e1044a88714625c478bd1c210a558459ce29c18809152224384548ab3142e4d91821e4678d7162274156628c710e35c36cb30b33041f4738791521166d8c510a35cc30d71862bc3b05c8c730c7f0d734436ccf0b5116344950c317a35c678952ec3845790615e33c628b11cc49045952264cb0cb1b62d4738a91c21466b8d928432c6d8e111215e5988f1ce19e2cca917235ccd04391a2ac5a89f13a2e4518d718a718eb)
(k 9 27 0x708be27c1fcd71ce3845a8cd30c5f8b117a33c491723342f8a708a074398c717e33c5893612626c8f0a732473c4d8851b24a87098a0b9384738c519e5582fcd717a39c328751525083f8cd17a27c478b112a13e5f8ab17231cb30891662e4438a71ae2846789518a344739761321ae618cd1562a43288d18a2c4db063942324498d90db2342ccbd11e2fc629c63acc113a3687f12622c2ac8d182072234618d92cc2acb505325c13ca1097254254279ae0a113c870c919e5d8558d12942cc6d8cf156578648e72240da334e71023646d8bb1ae4786d8871862544989938c39c6785f0da1ce6187d10625c6688717e10625caf1b635c3042fccf2842fce31943242ccc309d1f4528cd18a2ac1fc871161b45d85f9b21867184994218a5a8db0bf19238c6c8c52bc344718bb13a3646d91e15630cd729c2ec548c518218a7185291e182498db0db35c558608cf30c6f0c112a33c628a116a2745f85595e2ec688e70ab36c9b0951422646898e079136508c308236c628548aa186378e30cd23c22ca518e2fcbd1d6658638329961866c8c519e2ac39ca90bf30431c7d0e72cc0e483065986304418cf1662c8648c519e30c8706f18a478638bb166588689720b12e4619b60393444a8bf11623c599c2192718608e11c633c558b135c2fc344430a11b4548739123645885d9b6156468358e11064c8384c317c39ccf0b11b63646796617236c274c313e33c559ae32c850739b6364498c912e2ec2fccb1622bc608738db2cc2fca90af38cbd0c71b630c4e8971761766788f1661b6588739961761425c8e710a1ac578b32f42e4bf0bd17e2ccd90e135c384509821b6719363aca3))))))
(br 116
(br 108
(k 8 27 0xb530cd718a24417c9905f254354bb0aa22c6386b8c7284174ab13639c1766a85a9ae31c4a8d11962ac4d8e723c27ca30d706d23ca904f8da5883f8b51b62ac628a919631c2a8e70f24283c8ab1aa0be5a8c71ce468468b509a5c8354b518e18e628451562e4418d11022cc588e71462a43d06f10a22c558d11262ec4d89514a29c738c73042241b44794a15c314ab08a2a4294b90ee2c43289918e39cb70d30771ae204b7136354688e727434c5d8ab10a304314a718e2c4508d11ce568558a704793e618eb146354628db0eb20c25cb70d716e5c97a0e22347387b0d20f24c8890b72945685b93a14a688a116a15c548bd1aa2eccd)
(br 102
(k 8 28 0x629262a46397e1a45687905f98a5284e9061c22948f0c51024d8eb0a533c254528cf1d63f8708a918e33c508da19e3d85f8c5136294698a11764f81147598a2bcb30a50ee5e8699aa1c22e45988515e2844d99238c2dc4d912558b709d32c2d89b0da1e46085b9d61ac314950aa3242dc5798e18c3d87095239c508bd1aa2247191a17617e4f8709523542fc5d97a18a3f84d8f619c18c3a8a933c2545f8871ce498698c51a4314eb0af17e27c8d0cf3243ac4189311e2e45f96e1a63145b8da0bf274338c918a3846798e12a234b31c63083f8e312632c970931d632c6a85702e0f4388e715a284448a917a21c5b8d31c21ac5d8c71c65a8498c510e27c528cf0a91ac4b8af1922f42bc9b16a13a31cb90831566a84e9d619220cb71c234c719320bf32c5b8c510a2f45d8b515a3ac2ac7587b15a2ec9d09b1062945f8a312a1b45f08130432c6096638cd1)
(br 96
(k 8 25 0x10a4f84197a2c42286892e2e4284a711a21c518b335c558c91b638c4984998a2ec70824cd317638c6b8d10be1a64f8b1156314649ce19239c214b30e738c758db0db35c2349518a57869853942146738771662b428ce315e26c234448ad152708628e11ce428b11ae5f8718e709d324278c514e2fc34cab0a127c6d85a8a111629c8508d2e47098e14a35c1685f0932fc408c71c636c16c6d0d717e3443288217a5684685b1ae25caf0a51c62fc688890ae29c2686518e508538c732426cb108534ccf)
(k 9 30 0x6894a33c3b8a90de26c4b8a708535c3d8ab0a539c2c4d50932646d86892a1864586a84d9ce24c518bf1561525689912a36c6b97214a0da6a8b9314314739966989d19223419e35c7387b19c708339622ac4f8190e734c5f8699321922e8658ab17e2c45487b1ce34c6b8e127434c468e116e33c8b0b111638c408a91b6264648a72b42cc568ab13236c5b89510629c5f8b91a628c7098a17e35c709aa14222c7388d10a0b4718e116e6198e0cf2846b8d5186344344bf0b225c538ab136162498c50971a22b4638c509f3545f90a1a224cc90429aa33c508bf1ae5481d46889518a428679424e86b8a51265b86b8cf0b7274cb3ac35c4c86997e1640f85b8379961842c85f1024a86999e18e3d8790db2b42dc971ce142538a312626c2c45b8cf324244679862cc2dc2fcd31ce204c50a119e34c6484698a2ac498758be2fc33c9535436c3acc519633c738a922c39c569c6384af0b114e14e5287b1723146a8cb0c2324598970339660ce6b8c91a2314569d62bc32c6a8579621a64e84f8ae196628610ea1a65484894e2e46498e0cb1acc308f38439c578d519217c4989b1a2254518b114a7186b8e716226c718a71522b41888f10a19c1b85f126154708c91a225c518a513a3f8db2d41a67389515a284448750d523c5b89d16a27c718db196344518508cb15e758b31920e738c598bf0e72a4648ad1aa6385a9c20a722c308431222bc4989b14a3244e8e11a232c852ec22ca73ac4d8b10fe1aa26c418b12bc648e31ae1d6688bf09b0d61246d8d712e28c9d0a52844f8170a31b63543f86b0ca38c6b81715a2c4529561d63684e99639c6184b8cb1aa2ac738c31ae38c308a315e284a90d113638c738c31b622c4287f2ec1dc588991a2294738bf13e28cc516a23c5b8e1112204bd))))
(br 112
(br 109
(k 7 34 0xb11dc538810c219c7189f1061f45989515622c5b84f11e1c4508a90b32fc658c910e1a2324549a61026c8528af1624e86c97230c364bd0b31962744a8e312e30c648fe186274a30658d21542f84f0fa1644189311e28c588ab14a324294a917a30c438b71c66686c89d146628d7)
(br 104
(k 7 20 0x5a8a31ae2bc3d8d31961d47186994a30c438408a512a18c2d8691c62344899a1022acbf0bf0ce2bc698bb13221c658a513a334719120ae294438d715e2d4b90a317e598578bb0ea678e718a1562d44e8cf1962cc5688718a30cd5)
(br 94
(k 7 27 0x29ccd30c6c89f0c22a45584312a284334cb09d15e7585396a13e38c910cb1d63184a96615a2cc618ee13e648b704e99a38c8f0a715e6f86f9ce1123346297e0af14e6f8e30da3643acc516a17e4286c8d61663ac609961224e8628bf16e4f8cd22c15e6096216e1ac4f8b11be162498cd1961025f8c934c34c3144499630c738b118237c4d8418ab11e29c5b8df1822c4ad09f14a2d4538e72ccbb)
(br 89
(k 7 23 0xc53142e95a1766787b12223c3b89f1562a4278b70b734c37ce716a30c2a45b8e7172648648cb16e37c478631ce34c5c94615a34c529aa16e1d64f88f15a2d4398d319e39c950950fa1343a85d1ce30c578df29c2a46a8cf0e62345d8df1ce2e4b10bb0c12d46f8ad0c62a44a8b71a6284678c91863acbf)
(br 84
(k 7 24 0xdf0e72ec364af0df3542789f1422446486f99a21c354eb0e72fc22cb51a617e274668ad19227c698d50b921c578439761125299e1961dc5286f9261145687b1aa3344f96e2c421c3d9924e86f12620c4885912a34c254970be3ac5c8d51622ec354b50eb19a1d64e8af1a620c5d8a219a19cb70cb1aa2dc408b9176364890af39ca70e71a62d45c8d51b2718d7)
(k 9 30 0x294cb2ec2fccd03b8bb1ae4998a0ee294399620892946a8650de2c44b8bb2b42b45885929c164304579264d86285387733c9d0b130c1d62f8b70ea274508b118a35c1097219a2845f8831722b4658c31d639c6f8631ae4c85691e0b124cb509b142294354529620ee3188f0a529c6b89916a6985d85d99a1d66290e4199a4c8130fe274538df0d61025d8530e618c618211d623c4d8491422c4448d32440fe628931622746a94615e0ee758408cf0ce2746586314e0846f88f3343acb10ad34c690c51722947389b14218c678cd3242d4318d51be33c4186098a2445885095a16a5582d45691e33c6d06d2ec33c3ac6595a30c5d88116a314cd1ce6c8498d90bf39c6786c95630c1d6498d931435c5d93a1763acb90eb1a65085b8c111e4b8318c116e314b1051847926608d30933544d8b91761ae6c86c95630c6d0c30c11d45288d112274538d92bc2c42dca31b234c758af14e21c418a51aa3b9c60579266283913223c6a8b513a1543588714e3ac69860860976678758c120c2dc314eb28c2ec629ce1766f86f8d31ce648a10ad18a33c739b23348b0699aa2c4528a10b12d4468c10852b44b8e713a17e62834889132658508d332432c830d72e42e42b4df14a354608bf09b18a2844c8c133419a4994e2c46499e17e34c468eb12e244568cf08b39c508d538c1c65b8bf1aa2ac478d315a51832c8b0cf3346b8a11623ac5a8c51c6354354d31ce6c92a17e2ec6f8ab0df39c2748b0d725c3046a8b128c24c6b92212a5b8a10d338c2546986110225c4588d19230c4e96a0a220c5187d11a2444e82316a26c378870d2324618a131432c7189d18a568618a51622d4568eb1a614a5d8e31362ac6f8e73649f))))))
(br 108
(k 9 33 0xa11962b45c8db19e19e5f8bd04996e6a86a8d71562f4c53ac294658d51b626c3f8c71ae2f4c31a22042ac688a518e33c5986498a16233c810db23c314a10951a23145f97210a31c6289330c294d707b156234478d718e30cbd0c3172284628db11a6a9be1d61be29cbf08d3242ccd70ee204688931b61664a89b12e354508758d70f6628c738c12c6187d10221c6486a9360493545b92e31c254d710a2e42b4a519e344bb1e41527189b17e35c3e8b914a192136528599aa2344a8a90a51f4588589963445f868956156678528d52e4df07d18a35c2b4b7136196538539621c64c853172196678d10cb2fceb0c91d6344628d51c632c5f8b936c1d66785717e21c4f87f18a14c638db0d62ec4a89b11a1b6568d111e3544086d15232c8519c1aa7587711e234538ab19e2f42dcc514219e3545b90634428cb31363244885e97e2042645c8c914a26c2dc970b72b4558d112a18a2946187b0d61c44697a16e2e49f0db29c36ccb0bd12a679be2ec17a154bf14a3146f8971b6354689c617e3246889b0f630c3149f196428cd22c17e3c96a0cb2fc378931062544888d14230c628ab0eb1561ec388c314224c3788d12a3245699e13c4b8759721d65889b14a0539d65b9ae0d21ec4689712a3146a9b63445e8811460a932c294db0d62e45e8910bd28c32ccf0f61465889b0c920430c931a214a558950cb19226ca71aa17230ca105186d1ec4d9ae6f828cc50499ae2ac3196e1463d89515a29c4b85587b15229c56992234508db1aa26c689c61d61d65b8991562344d8cf09e314618d11022a47199a3ac2c8ab0fe17c1e83f0d61bc468891362d8e31aa204688bd09e2944a89f19235c4b8719462e4618db2d49d038cbf2dc6389b12a1c6628b317a3446a89f15630c678bb1962146b88917237cc104f87f2944a8b115623c23cb517e284618b910a33c5e8ad1b6698e7)
(br 106
(k 9 36 0x34c4395e1b44e8d30ea0c4c118a2e43e8628fe1a6598578872ec3044717a0bd2548d07d2ac25c5096a1766485b9b671824cd32242bc67847166154468811a22846b0b523c4f8cd1ae2fc638851620af10226c508f21426b8d31562546287185498635cbb0d31c62d4910b31125f85d8c732425c26cb3142588598bb11a2fc3e8c30f22442fcb5067334508c92e41ae2e4bb0f216a2e4bf0932242f44991e1dc2c85f8d60fa3a8c918a0fa588a118e6886b8e31763245c93e0a129c3a86f0b21b43f83508a2ac4a89311a27c408d136cdf0870f22ec6889d18e2fc5a8cf1622546b9962b42e4538931122ac6d88119622c4e8ad16e21c2545e8ad15e24c528cb07f2ec2f45c8af14a2249116e17c438cf34c2e44a85b13222c498b11120ee558bf1ae184c109f1661be5d85d9362046d8d711a32c850d332433c588cb1722ec6499a1b65083e8ab344e706b93e17a2c44a8c92cc31ca10c91ec2344d14a3340f8234b312c39c990b32dc324638cd12a3b86387f1ae3085b8d723c35c6493a12a4385996a1626985d83c95231c698af13a21c5e85489d15e2c49519a13a5a99613234c6f89b1424182cc9f30c2a419cc70c727c648b11a62ac1f46997a5684e8c71663348b0951222ec6688318631ca70d318e14a5488f16e234618bb1663242145092a14e2a44a97a62824c4195e2345385d986264528a10bd11e5686195222c6086496a15e22cc70df18e448b3344eb)
(br 104
(k 9 31 0x34c5a96e32c568658ad16e33c6498e10616e528db304e313215e35c538850f61a44787f0b226c678ad13231cb10e32f4468cd17e2ec5489b17e15e6b88b1721fc3e85a8ea34c29ccd13e196639561ae4884996e2b42c8850d72345081cc8910229c3d8c7075274568a93246282ac9518e214538d719a3149909316a35c3b88518a2348f05f9562b43b85a8923144e87511a284274990b929c2448f0b21a62bcbb19a1322bc6694632cbd09d0ab1022bc2f8ce1125a8c719218e5b8c51720f631ca7081172478699c658834c478b719a3d9b619215e568b513e2642f8850da10a468c517a679be06b0bd28c658750b72842d4930c929432c7f08f29c1ae5b87b254d313a26c5883688f06732c5185493a1f4c718a07532c558bf1022d4328a10a717e284628ab2942fcb71461465e83e95e14e6b9821462fc508d717a314499322342c4428b517231c698af14e224488698ab2dc32ca31ae1465e88714215e2244e87926462851982668cf39c38cc30558ea2f4498cf1c619e4683c91e19c648bb09519236c5d87d0c92fc2745911e19e448254bd19e23c429222842e47193e192548c537c2cc4f8bf1c612a6f8b50fa2ec3385598a334678590cd20c2f4b909b36c39c5f91e518518df0fe2844a8cd0c9156304e70bf23c599320fe4386098618a2f45a88d19a36c598871223244494a10a638528751460b41d85b13a1744c87b0ce34c6288716a2345489f18e0ee558a117630c478cd2b426437ccf1262fc648670fa31c438e716a314478d3166294618cd1a4eb)
(br 102
(k 8 33 0xa734c4d8d70632c42c4730f617c468c709b1ae5d8698ab1ac2ec29cd30be31c3c8c51523486085e9a64c811c5698231cc309316e28c638bd0a219e69859186214c92745a86911a19c2885b02e2e41722a44f3142c89b12a1ac2a4a70c61cc3d8ad0c52c434ca316e0a26186097631ccb39c6d8831662942e427c52895152658409a62242c49b0cb284468698cf2f433c830a924c33c990c519e2d45488d28c5f83147915231c678d330c30c4f8e719e3d8738b92446b85e8cf1862a4c9024ca518a15c790c634c5585913e30c204910d228c418a912a31c30cc911a2dcdb0cb14235c7392e6f8264cf1962dc5d8a51b623c1f44493e14632c7f06594e5f867906132568648ad142264448cf1762f4658bf122308538db09f1b632c6787714e5b89b17a2645093a1562943c88d07729c5c98a0cf13e338db2d423c659861822dc518890972c45e88d0fe1865386198a2fc5d966758e3)
(br 100
(k 9 33 0x6790e0d22245b86094229c3998e18e5c87d1ae13a4b85d8731464a85b8ee18e5285b98634c5a8678bf24c27c5b8ad10223c4698a718af10a264569b61844289d0af29c32c5798a2dc5a84e95219e314650cf28c32cbd08b24c2b4a109d2c45d88f05d9b62c45e8b717c25cc30c312e2bc6985494a2dc5d86d8e62f4418a31ec18a5286299e1ec478c315c15c4e87513218c568cf1421dc5e91217a2646192231c17c2b48918e5f86284493a234478b110a1ac3c86517a2a4678d317631c538a30f6408678bb1621626280e4cb27c32c8914e5c8408cb05927c638bf35cdf0a90af33c4f8b517e2f44c8db1262c44487186115a2fc5e89913e22425cb115e6088511a1022b44586f11a16e358b50e627c4285686726c2d4cf0d3254618479b6146578b117e638c539c38cab0269a62bc4486396e1ec5c86513e2c4538c316a32c5e8c50fa2945589317e2ec608d72cc2dc1627389f13a36cad11232c1ac588db2e44882c8fa1be4982b4db1c44c8a31560ae5f84296618e2cca50af1ae244468e7314314659c61962bcbb0e31be234568c71b6264b50cb1be35c5b86d8d71562cc4897e1965d86998e38ca90e312627c25cb11462945585f98e2ec6d83a91a18e4c8739a616e6292a0af36c5c8638a911a17c378b514a1e44887d1722cc3d899182738c50d224c4e8df17627c254cb15618e718bf2f4eb)
(br 98
(k 8 26 0x172284658791521dc498670ea25417e5287d15a2e4368cf304294b107f0cb14a4f87d0de2d426ccf0a11e4599a61422f4bb38c618851222bc678c324430ca315a2bc388209122a41e48116a1865c8c712a186658670c32ec25c2ccc31a613a5f8cb36c1749f0a107530c4d8b515e2946396216636c3e8b51262ec5f96e14228c618d335cdf09f2ac5386d8cb0db31c32cbb13a17c4f8bf14a15a7183c97218e4685690e1be578569561b625c991ae29c21c498bb0ae1e43d8bf1562143f86598e2bc6b8df122608608db1625083f88b0df2a44b8af17635c438a71562944688930ce70698df35c718678e328c37c971761c635cab10a1ce5386995a2cc1466b8e32dc2c4678679be418598cf1a628c4698618e2545d8d30cf28c5887d11a38c39cad15626c438a72f4eb)
(br 96
(k 8 23 0x1862ec2f4448c329c27cc716a1ae5186b8752645c84c92622c558b117e24c5d8d70722e44e95221c478630a522c568164589262944f89725422cc70c72d4cb39c5989b11a33c6195a3f89917e1c4508af39c5e8971222cc6d8b713a2d421c5f8319422e46d8831462dc618b331c14631c569ce2fc6d91e17a30c9b0bf12a0fe3a89b0da244318b315220c588bb34c2fc468ad0af2d46987112e30c2b49b33ce3026c872c41f4a313e224428b915a2ac698588870fa264578ab0f62d4518a117a7385a91e1c65b84794a19e2f4479b62cc29c5085c96e264698a309f1465a85b96623c568a51366b8698678f61c6658d70f226c4f88b0731a66d8a30d72cc558e72fc1b66b8bd18629c55906758df)
(br 117
(k 9 26 0x33c5f8750d613c33ca310a1dc38ca70ba294478ab0cb30c5989b1ce12a6b85f90e116638638e72b42744993e36c1be6d8c715e1862ccbf12a20c538a310e34c39c3a88d15a2645a8a315e274698c332c4984a8a315a2644e8b517e6b82bccb1ae34ce30b50fe30c4688912e28c428d318e294cf2c40f227ccb1b61dc438bb10631c528e3156284458b715a35c488d32a437c638d309f0d331ccb0c72ec1963c8d325c33caf0cf1a61f44a92629c598678539be31c4f9ce0af28c1fcdf18e3485a8991c61fc2087714a2a44884598e2bc738a721c2fc518d32ac28c3f8af0e719e4c8bf14e24c4e9b65e826c9f16e1cc1dcc70cb20c33c931221be5d86f94a19e3086795218e7186391e1c633c638b130c2dca70ad12a698638cf12a22c418af13e26c5887f36c36c678a71963e86f9561be518698cb14637c1fc970e72c428c5695e24c558a71c65e86d8cb0e22942e8a32d424415e7196e25c4787f0e22d4558991b628c5d8a735cb9)
(k 9 30 0x578df12632c122172458ab0b734c2249937c4087d0b917e6389f10e2ec4d86f99615a4b8a70558f22bc698c71022d46587d13e33c5c8a735cbd0bd0b937c38cc31962e82e47189b0fa27c6388717629c5497a1be6b8aa12c6b87d11e2044d8af37c398d30a2234458bb19e17e35c479961c64b84d0ce27c5386998e30ca50bd0bd1860811e4d737c568cf15e2145b9420bf19625cdf10a21c4d8cf07a2bc2bc5198e1be508a70fa2ec37cd715a34c9d0489be19635c5d8b515e1dc4389f0fa26cbd0da2141686f9a629c598a918e2ac6792a0b914e0fa579be25c37ca51462a437cb518e32c6b89b19e58838c6585f9a62ec678b515e13a618579466f89b0fa2c4650b913a6d86f8358db34c598bb07727436c9b19e14225c678891be4c85b8df17c6b8e30c711637c710891522945b8ad19e1466f8bb0db2cc37cbf1c65c8598d71862ec548e32ac36c6f95e19636c870cb1ae2dc6393e17634c568df1962a4950bb0c337c6d8cb1ae4682ccd311e33c5f8c3196428658568f231cb104796635c548bd1c62dc5d89f13a32c3088d1621766f8bf1b625c22c578cb15215a6989d1b66385d8d31c627c558d71b6528658c710a2bc5c8e31ae36c7f2d434c34ccb14a30c0e8530ba35c4788d15e2fc598df1b62c49306995a17a6f8ab1761f46b8cb29ce7))))))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 107
(k 8 26 0x2c4538cf1562e439c8b19a11222c598d90ba36c5096a0cf2d44593e0b1264790ab162638771c616a568d50ad1724985393a19e32c5c88509e284668e315a3648d17619e13a588d916627c27ca715614e5a8bf18e20c388db1c64d84983895a3043e8408e32c45c8c7089354648d9314e3274c51d21724f8c915a2bc518568c62d473816916264608469b61824a8cb0d92ec24c5d8db334364669661726785d89335438cbf2dc38c2bcc511a2144f8c116e39c2c4b334c2245b89f1c62cc5d8a71966f8a5)
(br 82
(k 0 0 0x0)
(br 113
(k 7 21 0x678e116e27c254df1b23445c86f91a24c558791462ec648b318e1a2324518df17e2ec608b11c25685c8bf30c33c508d118631c5f88d192364b50cf1c237c3684190e1c25486f8de2e432cc91662fc2cc6396a36427c578cf1423244a8b53442b46f9565e82f86496e1c2568c310e2e4598bd1021f4638bb162304c5)
(br 109
(k 7 17 0xaf18e3445d8ab126284549be1b25b8c306b1d25c8739460a12fcc10af1423646088309e31c498df17e26c5899e1ce19c5f8af1b228c61893176304688b72b423c518c10e22846789516e21ccd0e904909b3a4a710e2cc508bf12239c5684598e334bd)
(br 103
(k 8 27 0x1723a4bd07734427cb50da16c5d85c8e923c39c9b1a60f26285e99a1366087490e0c634c5c8e72c413e264a11066184195618a3a44d8b12a43444a88f10e3e8d909b132314890c524c5b85c8831ce304628c71521ce588651122d42c45a8e925c3a46889f16e2d4550af264314cd13a16a2f45890e2ac3e85492a364a70cd12a14e5e85d17634417ca918612a2f4b50c6182588e710634cbf0c11623a43c8b90b92645084f98613a5b8770c316e2d4d90ba0f22d46f9526586686697e0bc4d8770b92746288109527c5488316223c5d8d311a37ce1)
(br 102
(k 7 18 0x3c8c916a2fc29cc30ea2b432c9317214e384c50e72045d8b10e91963545b88d17e3245d96614e2ac738d917e3245d97a1ce0de748bb15a6884f8951d22dc2ccd511a2b44d87b1321a25e8bf1c23242f4b10b114e65982658be688e91aa1c4238b91363243546191e1b229c618ad1322ac4d8870b25b85398a17e0dc398cb1422ec4085f2cc204930812c4172538e71aa2c44997a196344950953849d)
(br 99
(k 7 18 0xe90d139c628b114e2e45f89517a1ce2f4314d51a22dc648589321325686a8ad11e2f4498e91dc39c5f88f1422dc748c327c3148d1723398a2b44d8b31562fc39c5a9921aa4c86492a29c2b4bd0c52e42d4e90e92348b06a96a2e4748e71521725e99615e32c648a11ce31424cbd1863442f4bf0d517a314568c917e3445c8b11864b88b34c19c478d112a2fc5c8e919624c4f8bd186488e1)
(k 9 27 0x1962dc648d11d234c29c4e93e5984a96223c748c30d92644184f92216e2e84889f2ac30c810d9162508d109d1421ac4987511e2c44c8d916e579aa01595e24c4d88917c2486a8ea2dc509762e44685c8b71962ac5f8a71863545d8b30871862e47489b2c4df06a9c232c488d31623a4648d11763645c87d11a2fca906a966364138b70c626c748bb1622e4468bf192344970174c127c6f8b115e30c2bcd30872ac2c45496626c06b27c5794e26c518d5172264d10d11be508688751965f8698d12342cc578b1324304214b10c91d43688d1422fc8f39c2044f8358932dc578c31723042b8df11a1025d86a8bb2a4354d30c90a31d26f9a21527395a13e37c5f8e712e14e166658bf142304648991862c45c8ce15632c598e717e384648b922c2546c96e5a83849f14e097354951be2b47485697e39c37c5f8e7126688708749a23484f97212a648508709165585f8930ab354709220e929c8d0cb16237c6489117254827ccb17e1ce689a62ec27c738a705e17e6f8871161a42cce10df24c318688b214e5c84a8d13246993a079124688bf0be6c97a2bc8511a1d23545f0ea39c174ad0d130c2bc810aa1ce4886c906192448b51822ec0be234af14e2ec5593a1aa5086c9720d918625c608a7354364b31925b86a8469d2458739261665886a8d91122e4488c315a2eca909317a22c3a83884b2b43e88908a23424cab0711742bcc30c2244508c10aa6985184b96e2cc538551260ea5887d176274488c93842c41f4a30da214348739121d24e8a11aa1ce3a86a9861160ee5792e2dc5d8a937cc5)))))))))
(br 115
(br 114
(k 8 21 0x5c85c85598636c509be2c4638598c31c22e4638b51265685699e18633c588771c226c478a32642cc5c9a23343444b89d17223c5e8cd16a2ac488bf14e5b8538bf19e284638b31861643d8cd1522d4488b112a6485b8a7186324348a317a174328b51722842fcc50e12ec4c8d11be6091a2743f8cd07b2b46d83b07b0ad2cc479521263a89b09107f11e549562fc5d8b714616e6886898e12223c5f8990a73345d8df3043145a8bb116254cf08d16633c5f992658a5)
(br 111
(k 7 19 0x1c22e45a8bf12224c548bb1b613a618752c44d897106384368950921d45489d32c254679a618e3847493e17e458588831763a45682b9462ac538b51221b45f8a92f42e4448e91322c45499a17e1862c4db13227c748891521965c8a11761022c4af19e628548d319e1526285d9721b62ec498961b6408bf0bb172314678a924426ca10e115236c9f19a6a8a5)
(br 105
(k 8 24 0x1ae1525c8cb14226c718ed0cb2ec2e49516e1d24585c92e15a558578b71024f85d8a711a5987498e07b33c408a10a329c288951c62dc658c73243a94e1643d85d0d628c768991420ea71863893254334b715613e5d8288991264887685d106284328991c62146490e1766b98211a2bc3689517625c4f8c71162ac4189b1263b4549b61d22dc668cb0fe27c29cc10ba192578c734430455860912234308b90d61225989b12e112368790c333c5482f8ed112192458c11562dcad09116e5d97a0cb344768e316e2f43a4c706d27c3d8b3081126678658d719a19c568b30ba1c46387b13e558768e33042ac598bd19e26cbb1b65a85c8db1322cc548710b724c438cb0912ec6085e8cd0ba2bc4988f25436c599926a8a5)
(k 9 30 0x19e748ab14e344618578b117a29c5696e11e6b83c8b11722d40f83116e30c4a83315a1ac338c532c26476976132314588b91ae2f46886894e3b46193a1d2508e333416e6885699e1844f8bd1961e4558a114e1725d88b18635c708d51c6518bf1221a23a4334ab126274618659c61c25f8589321865c86694213e14e5f8c51c630c4c8d71962c47304e8ed16c668a11565b8668cb17e30cad04199a2acbd04597e32c708b10ba2ac4785395a16e5e8d7244bf16e1dc0589910a21c6188f0a738c658b91623b4558c5093354274e10e32b4648fe0bd254588ad1da27c558e92d438c1fccb1421cc5e89f1563845f85f9a2354768d72a4384214549c62ac5f8ed18a14e6889f0c32643347086e1da38c628991fc344d70933546495e1963b43c8a716a284274e31062b4648bd1ae354619461ae2742f4cd156384518910bd2846a8930952645c8a90d52fc29c7093e02b3546b8e3314284ed09910e35c3f88305a2a4448b132cbb3043a42a4c9182152498469461824185099a1d22a44188f14656838cc13b4304648b61264b8479621c64e82744f8a138c498b131467828c6091617c628731da15a5b88112e2c4bd0af254116418ed1d233cab0b708d3a47b0ad16e1ec6786495e2fc559360ea254668ab0ab3044e8ad1c626c4f8bf0cd28c19ca932c19a12a3b9622f4768930ed28c5b86491a0ce2bc8f08f1ec3249b30c2ac578cd13627c3188117e3245189d18a33cd109114630c22cb71d213c54976384c704589b16e3444e8c31c208b24c5089d15a3848d0d11c23a98e192314708a11a24b819cc710a278b91da1b42b4a90c91c22d45c9461a22d4748ed01a1942988f17638428897172264af0f23545e8d713e29cb314a0892b45e8910c21b44e8971461e45288d132284db))))
(br 113
(br 82
(k 0 0 0x0)
(br 118
(k 7 22 0x31c598970df30c4d8db0db1723586097612e4e8638fa14236caf0a126437c588bb0cb31cbf09728c16e578c71e42bc9f0a134430c4690a1be2fc468a91462d4258bb1b63443c8cf1664a85e8d516a3443b8cf0f22345d95616a29cc918a156156628b518e1bc4986093619e548b317627c5f8c912a2bcd3)
(k 9 30 0x5788b2bcb9162254508730fa21c4c8a314e2ec5e8db09b1766b8558a11ae4885e9662fc1765e8488af2dcc30bd1b6468468bd17e29c6199219223c5785d18624c324bd12a264234ad17e659ca33c4283e8619aa3244788d1d236c6585e94222c2d4a70a1274688c505d2e4568318a70e62d46288b0ee30ccf08519e708588b50d605c348750b226c748d119e28c708b917619e5686791a32c6d95e18a284384cf08629c658e51063246d87296e5f9821363943e8c113a25c62881142214314e10379362ac6d992254324628ee1aa4f825c9b1564386291a2c42b4cb0ad0fe314468329321225e85e90e32c558db2fc3243948729c5d86285896e2ec469ae1562d4d136422c648451b628c598b70ad192394b913a0ad16645922172548468cb0220f40d8371461dc418ca15e2e46f09d30c324cf0c319250822cad1b61ac4f8a31663947d0a115e30c7293610227c6788331432c6289b2646c82446495a1741985f1421bc608b31d21b24c8af1b60be628a32fc284d10a117230c5e8bf17629c688ad19e3246d8a92d43246c89317a314688bb16630c6d9ae10a13a5b8cb15228c6892e384c702d16e36424c679821fc5489710e19e1824a9aa1aa4c85b9761aa5c8c70b91466b8518c119e3546898a16e354508812ac0de6a8a111e2e44599219233c33cc51a22845c85b8d52bc3549521410a28cd714226c5d8cf27c2443e996394d308915a1f45089f10e2045385696e3947486b8c73442ec9509917e2f85e8d91cc6586b8ad26c274970d72a417a6b9060be5886b8589ca32c748d92bc3a4cf09d1622ac7498616e2f4478a914e2cc2bcc319e264748c72d4254d30831ae284688b50bb24424c411121f45385492e34c6c9aa17e06a2f4689621a24c85e9062846586393e1ca2b4ab0e52cc5484c96a17a3943389d17e2d4c3027c2b3945984114e6a8e92e4df)))
(br 111
(br 82
(k 0 0 0x0)
(br 116
(k 0 0 0x0)
(br 105
(k 7 19 0x508930ed324728cd1a21665685994e21c344599621026185096e1162dc508cd16230c728ad1b6558668b11a25f86885e9621c4508469923344a88913229c5d8b3196394b932c428a10b613c578890d21f4418bf1a22b46b89b13e24cc50579922f46285d08b2e42b47d13e0ee5d8871ca2ac6199e0b117c314bd1122444c893166384d5)
(br 87
(k 8 26 0x6a8689962ec2fcc313e33c30c990bf2cc0be5d9721862e4ad0ab2dc4686888935c25cdb06899e12e29cdb0f61dc2746799605f25c6309b18a4186d97e2f436ca91861366a86291e35c5c992728db03a1942b88d12a35c224bb0ce32c5c8c31aa03c3e88713e2ac5994219e112658b91562f4598649b624c568bb0ac22430cbb1962ac5e8a71b627ced0db19e20c4985f94e1662b8b911e2c4558670b92dc4e8d70b91a25a8a108932c2fcbd3844c96215c2244997a2ec2986319227c4789b16e29c768c30d53142c4649961c25987099e1924186491a17e344db0db1665683585597e2c46a88f0ae1a25b86490e1042f4cf05f254268a111a3b4658c51665c9161a226c5b8bd18a32c3284b1322ac468931c235c254a70bd2b42b45a8c51724f82c8892fc2fcc3166196768689b613236c658c31561a4cf1aa518d9)
(br 78
(k 8 21 0x17e6d8d50872f4588a10cb2cc2fc8d15a17a6389f16e136628439da264087162284cb0bf28cbd0bd2cc5685e9a22645b89f2e42fc328731b62847d0d133c3b415cbd19617a6285e9261964f8b3102196728c719e35420c9915a618628b71aa1a4398e51da224408a712a2b4559ae1720ea244cb1b633c4f89b1aa35ce10ad0ad36c4f88911a29c6385396e196678429061a23d86297a17e6a8679c21462c44388317e344568cf13e32c4b8b72e4384d71da1b2204568e530cc9)
(k 9 27 0x28cd11ae12c6d8ad14e20c36c689262cc5b86b98623c5c8c517e1623845d8a715a2cc618d72f43146d8e11863445f936126678448b31562fc368bb0e628c4b8cf0cf186648d132c2ac2acc319636c0f6558730b61649b07d172598d50bf3842d4d10c335c648fe729c25697a36c364d1063334768d70ee06d2ac3d9260cd2ac5a90614235c6590e1664f88d0e117c3b4328d70ea2b44687730c2f4618d71a229c810b3264186598a13142d4c90972242a436cb51222ac7089517a1a46b8c90d92fc6886694e6a84b8b51562fc728668bf36c32c6c9062342cc5a9c21c2348348c52f42844f8bf2246b8448a13248f05499624c4686598635432c8711225430cc517a678588650aa1964a8831c21aa728b511218c5b8c90cb17a164cf0d929c2c4418ab186264bf2e4384658ab13639432c950cd29c4c88d08723c3649f0d935421c668db2fc2f45096a1b6364930c91b26b85889319a394c30b51aa1ecd10c915632c1188916e36c4f8d11c2678c51cc670d117a2844689f05e9562dcd7132314598cb0b117e32c9b0b30492f45d8b116e394768ab15a618478810ea1945188d18a2b45e887122648cf0890bd2b4648a30f6244478a108f2c4598599aa2dc679c217a1326482f986394488770ca17a2fca30d129c4f84f9422cc768649961421925e8ed1962ccc50d11c23248d0bb12a678448c91a22647689f2b42142145f09f284629aa5c8cd22c2cc6888314235c5a82c48b19a3b4598d92ac678669b6116284408db30c33c618ed16a5c8568d11462dc228691420646b83d14e364268751aa234678b5324116768cd16a234cb0c51a22c44c8ad19e20c5c8658cf2346d86d82dc6717e4d8c317635cc9154086338668c322c518bb1922d46797a384c7))))))
(br 109
(k 9 33 0x5789d12a3146b87d1c2638748ab1da384930f21c24c82646498e4386396e18e678831862cc5088d0e915228c5985f142438210662b438855112214ed0ed23c3a4c71621da6a8bd0a11841d2509ae20c3e8749922544c8b71866081ae4e98e384971363441462b45889d0be2f45483a8cf16e30c548932bce11722cc6b8d517621c4f8578c117230c2349f1762c42c48306d26c2a4b306895e28c9718a112498629421426a9da3246399a16207b21cc11862dc458c70972545e8e10c11d231c508bd186628810b71462cc7099a18a5c853893354688c934c29c3a4ab0ea32c478730fa25c508831c233c2f4c9176304438c30e1334688bf3643341fc4b9423841f44895a17a458384c712431c3646914c548708f61aa32c6d0d519a154288350821ec4890e1c24a86599e18a354638c11962b4559462641425e9ae1c235c9f0a913635c708992cc1d42f4e11ae538bb08d0a72c45089510e334658a9166364af0cf0c135c4c8e11764485e85899a3846b8bb1661662a49f0991c236483087314b9093136264568b71b214635c5b996166578c514e18a4b986728a5)
(br 107
(k 9 35 0x1766a8b513617a608ad13e1a25987d11a1aa2bc598ad1b2264cb0cb1b22245f89712622ccf09b1321446388d13e4186588d2ac1724c94615a092608990d932c234c715615a4e8bf30c17c3e85517a1ac4689b1062ac4594e728d31922145b82e4e513a1b44089519633c3049f0e529c458508972fc568588d91ca578408af18222c850e50c33644f89512229c5883d1aa5a82c44c89d304518729861a4498cb16a5d85c8d511a29c5688516a06c388c91965585d8cf2dc2b4d10d112618232c5f16e699c205115e608810fa25c4784895a32c254508619622b46589731c364930790af3049b0b52e419c6088d1a226ca713a26429c5e89d0c2264448cf1263448b06c93a5b86097e09322cab0b50d118e2c45f16e1a24a9a6748678a70cb304598bf11234c688bb10a28c5a8c516e3246c99a31c728af18613c398951763444f8e117c188b310609d2c46d06895a2c83908513a3884f96a0b917c990c2146196638e116a27c598af10625c491361c23448b02496a46831c49172344459560d321491099324628a10b93342ccb719e768a5)
(br 105
(k 8 31 0x1d4b518e2044287f0ee3145f8b10d605c5786a86a9361aa408b11a20ad354bb0b519e488970d523c5f0a71621fc5f8af10e234990d50c5214679161aa2b4ab14216a5b823cc72542d4cb0bf0bb354468991963146899a294e91062f4648b305b8bb2f46c8598ee19a5086c92a28c334b10ad29c14e268a90bd18c488790a61fc478711b22ccd508f1b22c4538bb2d43545689b1662345d89711e2dc648a133c2244289f344529c20c5244378971660ae4384f8fa3344d8599160ca5183297e1ac21c5994e0ae5a8630d924c25c6d0650ae1148904d9122843589716a21c7491e08f24c5995e14e618458a10873044d8b512e2ec5399e1d226c468af085284ab0e92542b47489319e1dc5f83f0462f4588ab11617c6198e294ed0e917e1b44388d19a29c3548518e1d22d8749961d25887f1462ac5b85f92a1aa3b87498218e6286a9b230c448a51663445e8c915e5c8e5)
(br 103
(k 9 31 0x5b8b115a2cc668448b11525785f0af21c2cc4c91a166334950cd1e42cc344cb18a648628c31bc4f95e1844e8a91562242d8629921922acb10ee19c2bcd50a921c668951262ec6c94216e4783b8890ea3344e8971b220c598c918a2c46197e7288517229c3345b8a912614e578b912e23c2a4ad0671b42145892a234508c30c12042bc2bc851d46582d87920c26c9f0cb3242b44b8831561bc508930c127cd90810b92b45b8cb2ec3544a8191023243f8cb15a1cc5d85f17e3144688b16e26cb31a27084a8c10d52bc668a917213a318b70e523c264970810c12345688510e23c17cbf1863544589716e4d85087b0af26c608631a2648648971863045f8b92c42fca707d17e32453996748364648d51822642bcad17e2342c8549a223c0d9ca1ca378c51461ca588731723344f8a718e5a8668a119223c438bb15a30c4b8cb1722fc688b31063145a8c71b25e84d86c8bb085196609c20c13844d99221c2ec324e51b2384a105699226c830e10c9304a717a28c63872986314284558e10d53044c88b18e314648c32e42845c895112304568bd13e29c5f8a318631c468ab1922ec6296a768a5)
(br 101
(k 9 34 0x1362d42d84b12e17a448668b52ac348c70b723424c710a9254478bb09d29c244ad0b72cc2a43488f204518770b53645786a9a2126334c108d314234304ad17a2fc318a30b311c2a4c5053912558668669564a81c8b725c6898619a1fc4b8b50ae28c5786911a26c6887d11e31c5d8a12643442f8c511a1942188f12a1565f86288d17e6184797a648a53945c827cd919a194548891262f45f84f8972ec30c3c8bb10227c448b312212e6c89329c19a5e8d923c354b71a2294e105c84e9b22a45985d926668890cd1562bc54855102224488bf3943446c86692e2dc9f0559ca13a578bb17e2d4730b50d9234c30b51b2538598558c22445a85795219a5c8e131425c5a85499a314558b92f416e204e5284254448ab1c225c3f84f14e15e5a8669260712bca90a92fc244e531c25c4e8ab1666485e86696a154438b7116274578e112e2e45487098e2ec6c8bf186478a53a4364508c51aa58812e638d93a4364e10e91cc628709661c24784390618e3847b0fa2ec588b714a1823647493612213a2d4d909b3445c8b11d2314529560ab1c26c8a51164f8608d90e5314344950e92d4344b914a5783f8639a21144989517627c5b8a111626c5a8e514a5f85f8af18e36424cb50d2294598b918a6a82cce530ced)
(br 99
(k 8 20 0x8328c6a8ab0ba2b45e85397e2346285d8d11aa5b85e8d51a2234628c91fc324628c31a23348b3945482bcbf0d524c5c8a11b205d2fc628d533429c9506299a2a46c91e07d354468ab1763f8548409aa618468cd15e274358ad1622ec2bca73242ec648649423644f96e748459262bc408b7354548830ee2f44d8ab18a2fc688c12d4344344af1d23946c87497217e394870d530c548ad17a1a43045c91a23c30c5c8b11762fc258d10de6685796a7687684e9d23246c8d125c528e1)
(br 97
(k 8 24 0x4c84989d15e598c51021925c84995a2f43645c97e12a28c5589b1a24b9ca2845888f1aa1823a95a26c493944489510a314668b10b1146538214a717627c8f0cd0e53045f0e53445086097215e11e6697e15a28c6093217223c5685f2dc334728810ca2f4558d11662749709f19a29c27cc116a314689aa708538bd05f1ca26cd916a182708991620f6628728d906e2c45086f2cc3148f0b31125b85a8671166a8204e52fce9384308791121cc5482f0fe194568e91463446a8354cd28423cb51162f43b8688ad394488ab172768a5)
(br 118
(k 9 29 0xc91ca508c50ce2646a85091e0da3b86c88527c1aa5089e2f42f45c87728c1146c8b91c25384e8cd24c2f44e8a1172558518649d23547088d254354498291a21dc7484317a27c709521d23043b88f1563546886310629c469362243c8448b319229c4786297a21c518931723942e42f4c134418a748e52ac3a4608a707e2cc9b0e91823385192a192156324c119a6a82f4e910e2e4498ab1463549d1b2578609621aa3646486c8b92ac318670633344f86f17a1564a8b11525a86c8478b315629c548b91b2748c5146234588d125c2ac2cce91c21f43a49513628c628791121dc688b11aa2d49106c9c20c4238c51aa2444587910629c5a8851262245c8bd2b43445e8539aa2ec3649d0ce14e3e8b30d61b27484d8509aa7285d93227c4a86491a1b21924d90a192588599521924789308f12e30426cb30e61ec2cc950d9354628d133424c8b0d5182364a315a0c12f42ac851760f4508971527086887098218a384bb08f2a4334c91aa254334e913a364af2dc1aa2e4d90a62545a89919a384628d111a1dc3446c89b1665186c8c919a27c7096e093284728e115e3447d1522ec568598971523845c8c51aa154538ad0fa2ac589d25f8a5)
(k 9 28 0x214578a90be23c2ecbd13620c518c91aa2d4338a514229c4b89516e1c21426a88919212c4787097a146384af0e1254354324ab0e13141f4b70ab26c338649820e6324518b513a2e49f0af20cbf0bd16e2bca705c97a2bc870af2b42bc990578bd384a914a728408bf1620e65b8a517a15a648708f617e4a89f10e1066a8729522e4cd06a89f384538670e53340ea224319aa2e45b83c9622346687094e1026289d2fc3945f8a10da3144a8231562046686714e2bc8f0d518a2dc7705f9ca22c628a31825e8729522b4438a524c3846287095a1824086292212c538970c12d4358950bb2e4548ab10e1826488514a2844c8d52cc1c21265a87f19a16e578c909f284409ca29c5e8ab14a6883944d8a10d2214d50f628c384b911a1ca5e87098a2643b87291e29c64862956344344b310e2946689536423c668890ea26c334e113229c2acd91621566884d86696a2745c88b18229c7285a8cd3443649909f0a6204568b913229c7291a19a5b86a962384b305a9ca354708b92442146a8af1122a45e88f284384931c227c3b86313a2f4304e50f60f4488a31aa1bcc50e51f4384a90e12e42a47096e2c42749902f9aa538668bd344bf05e96e1dc448d108123c54891162214538e11aa4a8394af1422ac5e99229425c03ce113219a4f85710e2e45a85799229c7286689314e688910e515e3343e8c9136244d50d50af3347097e2a43344e8e52dc6c8a52ece9))))))))))))),
(br 118
(br 113
(k 7 22 0xb528cc50b2134508cb14a29c4d8d517223c0f2658d50ea23c549be2dc314bd15a3240c66782f9a632c6a8b318a36c5b86d94a1b63b83d8b72c45c8df30437c6a8891a62f4af0b51922ac478af166314569760fe1be254b51722744588f1963545b87313e2bc5d8cf19229c448a530c16e28c5d9ce29c6786d1262e45f8c331c284d1)
(br 112
(k 7 23 0x1ca28ce51763a4d118a324508bd0fe2b45488904e2945a87d0bd14611e24cb70fe324618bb16a2c4628bf14229ccd1562cc1d227c5b95e10a5d85991e22c5a87d13a1762ccab16211e5689915228c5c9821761823c8a332c32c498a110630c4387f15a67832423ccf2b45589f17a17a5c8910cb25c4d893142224538b519a2c4d9)
(br 108
(k 8 34 0x8b2dc59942344108cb18e02c7483e97620c33c8d18223c2a89f0e624405e468d117e33c0f88f13e5586a8d126433ca907d14a588658558c7294609120ca2b45886912e274a70bb254224688951ec3a45997a17e2a4568cb18e304528bd14e2546893616625c25cb70f22146f8bf09b29c26c6911611a4e85b9221365886083996e5586a92a11a248bb32424c4e9461365a8458931623a44f85514a1524d8bd0a11ec4a87316617e72827cdf19e2545f9561965a85f94631cb903e93e31c284cf0a125c2b49b087244648568f6394304890de2f4304678c92d44a8508cf2cc2342b8b50be31c5289710e24c7283b2acd30a114a3245b8bd0f22345886517216e5f8250c734426c9115214e4e8b5176668e7)
(br 106
(k 7 18 0x18e2c49f10e2bcc92ac588db18e6085a8e922c36cb90a91ac3a47b0a924c6186d8c312e2e4548af18e314599be1522ac578cf16e224648b31d22b4950a115e2d4056509860f6284c90ee27c748bf13231c488b133431ccb0c734422420c791722bc3488f1522646889319a324e5)
(br 103
(k 6 21 0xad2a45386d1b62143a4a10ad2ec4e8c916a32c4a8528c31927285497a2ac478b70e52641923484f8a734c628a50c62d46d8ab13222c7285297613618ccb1466085097215a2d44c8e91721acc7)
(br 104
(k 7 23 0x3044885393235c5286b12621c5892628c558551822ec538911862646b98e1ae428ad18a2f44d84e972182468a112a16e11a608a51062ec618618bd0d61d4128a70f236c548a51824e8631d22fc508518fe668528619ae3345c8c515e728c9)
(br 100
(k 7 21 0xc31726f94227c1088512a314558e908f2dc37c748bb15634c628e525c234990df16e19c7115a1d22bc698e52cc19a7484d8a10ca5b8b117235c22871156314568e52249b116234508511522644e86515a2ec34c8719a134478df1ca2c42b49f0b32dcc10af1822b4498b518a2fce7)
(k 9 28 0x13a6f8599a616e3a46f8931ae638264c71a61b48b0c726c30c5f8b718e21c2ecd719626c7389d1b606c3094a27c558458ab13e24c3286f8cb34c5b87b0d33a4518d702f9ae37c528c316e6382ecd32645386391218e7389b2c412629c5b8bb3a434cdf0fa2cc658d71ce4b85691e22c3c80504e2b42b996264638b312e1864e8610ea29c498d71b639c4489b2e41be5c8c72bc1962943d8c718624c4a8b1091196568af09128c6d8a934c5b88f17229c2e431c2b9861b4298508ca29441893152264578b715a6f83c8b91ae31c4d88f1122dc4f87d1ce388e92f431c294638990aa2ec388a10ee27c569a62ac5c8bf1ce08f1ac558558ae2c41284d17a1fc5d8a112a2b4619961ae34ca30e725c6d96a1ce20c122699421e45188910a27c638b30b611a27cad0a13a41a6639522bc5c83a4ab05a16c5487b14627c578cb12e2cc5884b9122f434c8515a6d8558b917a10c8f0871d22d4a70e913e28c5988b0c61e41686511e2e4538af18e4d86d96e37cc10b31562ec6f85d9462d432cbd08b17a2e4c3028996224c113e2dc5f8578c11721ac618bd31c1ae599527286f8638b31722f423caf3a4284790a21be618e70e92dc588588d3172518728e90fe39c5a8792442dc5c9321d24b8508739464e8748b7166284588b90b929c2a49d1ca37cc10b114224c618b51a62cc2bcbf2ec27c5c84b8ca1dc5e8d70c119c37c950c1294304b70b90f23043189f12a20c5d8609424786093a6d99a17e0bb11ca50c21dc478e71960ae2fc970792f4304a30bd2bc29434ca115e29c4c8e70f228c5e922394334b709719a39c5d8e916e254478bf1264f8508659825884b8a12a43a45896a1d20f2294d316a2fc73895166448308c110a1ec448a30f22bc1946092e2d4738cb1ca2dc8d0bb35c1323a4658b30f6698e517a558458af0933346b8a71d236c558e52e4c5))))))))
(br 116
(br 114
(k 8 31 0x528d51d615e5583790a2041e4558ae28c2449d0eb15630c8d0bd25c498718cb26c2d4b70bd2642f42fcd50d2328578b51d6354950e31d62dc448ab27c2a4870bf2e421c5b9421865985c8bb2b42dc2f4c317224c598a115a6c8b10ad08f29c588b71726384f8e33042bc758b50af30c3ac750be16a4f8558eb1bc5c89d0c32643acbd0c315e2f45897e6285a8a51d6284588b734432c578971a211a6a8930a517e3aca118e152344790bf1d64e86195a1622fcc133c2cc30ca31262245a8a51822f42345588329c2f4650ab1745885a92e11e4a85193a264508cf1a2648314ab0cb0d25b89f17a13e26c810a22a44485499e3542e4830f625c31c5b8e30b23ac3d8892642cc629822b45285b9a218e2fca108116e1bc2886911220c3d8cb1522b45e95e324cd)
(br 103
(k 8 31 0x2e4458a114e32c3381b1120b4238a30ca13c3d88105f9a226c5388d1b60f4478892f45b85c97613a5785d92a1365884598612630c2048d0bf2f40d89516226c5d8d71c628c579523245682f4d710a1346187714213e468e31b614e36c438bb17a57826c7d2fc38c4596214e648538a517e2844d8be608b310613a2a4618e715a2bc608971b613a648b731c6a85c8bd12e3242185915a31c3389f0ee1ac15e39c9b2642f4b70b72cc348bf14a354508e333417e3548d1021bc548b70d620c288e70d53342046a8b121439c7507387b204278af0d23545f8b126c4b81ac4308311ca508d1622948b0c136cd3)
(br 102
(k 8 25 0x5b9262d46a9662244f87d13212a4d8a90eb0ea5e82547917a244358e723c24c7315e1a215e5e8bf1aa2cc5a97616a2245987320c1a25f8d516623c5b94a12e27c5d8bd17e5c8488b70b72ec7087715a6485d8b30c22443988f1362a45e87515e6582dc671c22a43a98e17a2fc2accb13e1f45c8549361bc518c91d62ec4a8569c22cc284658e73446993a0b628c4d8b51522644a8b71ce31c658b91a615632c5f8e115a34c5a8b32bc32c698d11c2224568992942dceb31432c598671322d44a88317a2a44289d142354738c71766c8e3)
(br 108
(k 7 22 0x2f2f4619ae13c468ad18e17a6a86b90e2c435c9d0a71862b4c50bd1ae2745687526c344618ab12228c6289713a598e70a51ce314558871662c44589314e5b822cb718a1866a83d1562746d8bb0c32f436c8d1962b4638e723c5c86b0ae24cd71b629c388811321a646887156274568c70a73142f4639aa1aa5d8758b513a35c638ab23c35c4e99639c9f)
(k 9 32 0xa91ae39c5b8570e6354354c50cb17e3445290a12a314088a115a1b4b90bf36cd313a2cc478c913e28c558bf0fa2445489a24c30ce70b61c4234b108d21c5982b4e71a64e8619320d511a508be13a5c8588d31ae658658d712229c6190a15a234c90618ce35c3884593a47827ce71322e4258a314e24c2ac8b0a21966998a1ce244b71c2638468639aa19c4a8b70d72fc24ca514617e598c9051926184618971964782f8751423549d0a716e35c5191617e324d10c70a718e4298a7584e82f98a39c6b8690c61dc4c8b315a03c4b89510e18a34c491b6324548648c50d225cb709d1aa0b26286d27c18a648629623545491616e718e12bc34c5b84e8a9162314689d639c5784e8750f611e4689915a20c5c8578b1324214a708b24c264c306f11e5498e16214e698d515e30c6893e3846d96a089116698a513e36c368459521a6308529421ce3a87713a214478b319228c16a4f8671ce16a4e8e11022ac5b84f17e0945698e1aa4a8d10d114232c2745695e759760bf14e578cb15a22c718e10eb3443846897617e5487599229415e7598a2d4478e711220c5b8d71865e86b82794e34c35c3f0be36c204c50a738c0fa638d722c29cb90c529439c6b8da18e2f4a309317a2e4509362ec5985389334413c2f9c216a28c284739a631c204b109a1ae5e8ab1c218e35cad0409ae4d85e9d61a6498738e11b429c771722ec6d93e1c22b4548a517a468708bd1d635c3b85e91a09a588408ca21c5d89f15614e738618c71f42f446887254628db2bc18e628331d62245489d09d284578689ce38c5883684e9a211c198af1c6224758fa2141dce10d125c4d8d72fcc1)))))
(br 114
(br 117
(k 0 0 0x0)
(br 108
(k 7 18 0xc31b638c304e11623441724f9ae1ae5185c8d10fe2dca10c51c6418688b917a4b8518c123431417cb917a23c3689114e2a4568ab1a24e85c9aa0c32ac6d8b70b52b44c85d1aa35ccb0c3324284354b71861d4598831c6314558d70d71366086b91e3242dccb2fc186658c111621c4c8c91aa2dc6d8a115a678e7)
(br 103
(k 7 21 0x5099626c294db0db17c4586188a2242ec8f0ba31cc30de22439c830a5284578db18a2145b89b152334990bb1b62848d0529965f8658bf3542fc25c9b1ce2bc628b5152588d70e70b32d4628ad10e2bc2ccd70cb30c2d4b70a52a4d10c316a1ec388b112a2a44b8ab0922dc6388d19a2242ac5490a24c3445f8a51762d4a11be6085783a99639c498b3066284438c119a2fcc9)
(br 106
(k 8 19 0x9f0df2ec5288711a3246387194e2dc2c45c8832bc5f94236c6b89511a2944189d18e2c4538bf26c2bc4d9521262c48b0ad07b2bc24cb50a22545089d11a324529a2334324578cd0a21bc4b88916a16a5e86d9ae2fccb09d11e3346588d176304648770a11925386f93e0aa6384695a1be5f8af0ad08b244608a117e31cb70af1b6304648fe5597a2dc8b1be5c8a511e204438498b109e2544386b1c44c85b93e10a3c85585f9264489d0ee2b4398831a2234e1)
(br 104
(k 7 21 0x5d9261be4285895e35c5289f14e31c31ce70b31be648750bb1be508638e11be23c288b31ae2a4528e7264628738b3176448638df1ae3d8cd0439666584c9821ce334588a719611a598bb16a5b832c3a893304638af1c23243846496615a15c4e90611a384658af2042744f972314c3)
(k 9 36 0x478b33042286b10228c398ab3842fc9b1062145788d1121ce5489d1c6294458bd0459c20cc3989b1661dc4988913e39c3a9721ce2f42c4b91c65d85594e16e4c87395a21c2f4718bf0b92ac518670851ce1cc2a8932a4578548e31723849d04985917a2bce32d43048d1120890f6418b32b438ca714a618a108f1062244c8e115e2345286f982136488408ee1c64f8578fe15e5385292a0652b45e85d136384718b913e1c6378a730c2e49d0c125cdb0c317a2944e8ad09328428c8d162186558a70c12fc7098e09b2dc3a86d9821fc2dcbf0bf29c384b10c139c4c8598e114e27c5f9861b639c538b31521ac428b917e2e82ccdb1ec7199a1c216e5c84b9be12e384a30e11a428c8f19a244548891561122acad0630992dc384cd1b61ce588ad0e72a4448a31be6084d85f17225c4a8a915637c9d09b15622c578891ec264384ad1462345f8a716e2acc30b717a30ce331414621cb91ce31c548b50c52ec488a70b92cc39c990c714217e518df24c17e518df30c2cc39c9310e2847b0bf18237c628c30f2124214bb15e4f8608931467184c8509be2a4618751c61ec9d0a718638c5c8af3342fcab32430c27ce11be1be5e85d11e1d4578b3122224538b50e31c22e46189f2b437c508c20a137c7f0ad2c428c568b10fe1ec5389f1360f2214498a71066185c8e12549919a15a15a528db11e2543b8a11022ec5f8e11462c46f9826b8468538c516a17c244b315a152458cd39c5d89b0972bc7186d94215a6b84d97e182116548cd13629c2cc8d09d28c578d709110222cb509d19a528438de38c5f98614e15a3145a8a539c718469861b66f89d0c3254124870872845f8af18e35cab07907b2a426ce318631c598c51325b8618a502b2fc488871822cc638379b617e6688f08719a5b8518b725c25cc52f437c5f8b313223c438ab0c51ce2fc508561d43c8158792542ac618c5274294bd324cb))))))
(br 112
(br 106
(k 8 28 0x1a637c29ccd18217e3687f0cd1cc5a88113a364334a90d925c468e309d10e5985987313a478cb01e90e2ac758c116e2346c8e31662043b89330c1645e84b1b239c5288f142274718c311a4d8698759662fc7186b0ee156668c311a2945a8c119c1b2459721a637c4988717a2846186799a1a6358598fe19e2f4cb09738c830bf3142dc6986299638c5f92219630c6c8c114a264588e719e2fc6f8e327c16613a4389f0da20c678711562e45299626c5a8670ee1d62dca10d32f43ac6791e39c5f95a1ce37cd70670b32fcd1)
(br 102
(k 8 24 0x26c9b2dc588db18617a29c890a61764786093a2d430c8d09b25c2c4a10b712a304590b71a45186d95e0ee1a44a8bd18234c5d99608a4085d8cb0422d43c8b113636c618530fe12e518af1b26286f8c117a2d45588d16232c448b71225486d84d8c31123244888714e428a900f1865085b9962d4628c10d31b626c3480315232c518d916a304af0db0d333cdf1d65684384e9462844c891136224369a20d624c3c8d31462a4508cb15e30c478d11565f8e3)
(k 9 28 0x192294cf12627c558a30fa38c33c609721a6304830d71965486091a18224c578750362446d85d10e28c9b0cb29c508d11661a22ac5d88d1d62444d8a116214e1d4b306499e2ac6d94a1222c43989b1b2324870ab1b6284698d125c2c4950950d12ec518b12e4df0d714632cc305d9ae13a658b919e12a6f86f91a21c4786f96626c538a1186344649ce698c10c327c458a71a21762e4459be19e558428a519229c7f0bb28c7186f9421a2488508df2c434c6f8c92cc33cdb0c11be4a8658d318238c418a116622c488b90de36c518d72a42ec618cb122224528ab1664384289510e1bc4d8913642bc1fcdf39c3046c8af1161bc6d8b913e344508c914e39c8f06193e7595a1ce172608a70c937c39caf14234c37cd10d71464b8eb18636cb50df1d61d66c8589722a421cb316a12a4b8a10d9224498d30d31562ccd10893044d86c8bb30c1863645395a304558b92bc2b4e30df39c364db2f42e45187f0a32ec568890bb2943644309d2cc29cb517a1843c8af19e1dc4d8b107712e7593e279021fc428970d22943c8468ba2c44c89508633c5c8e30bb24c12e658e315e518458e326c2bc4e9661f4759820973ac870d936c6898a0a71625c8db136244478c914635c408d31821824f8689663ac3044999e1ae448a118612a2ac4f8c310234c448c132c3246586f95634c758b311e26c4497a1827184985c9be29c4d8d117a33c648c3142738558649d6304678d318627c7385396a13e518db2b42cc4f8bb06a1143c8ad0e239c428af0d621c378db0c63245086514e2f4c52fc3ac458c31ae3240d8a317623c3aca50eb1e43687d13e39c5983a8bb17e2844f8d737c588bd0499c633c28ce71762bc548679ae30c18c5896a19e648ab1722cc5e8df3043accb1b61be27c7187192a14c2b4b3186324438bb0ad2bc6588b06b2f46d8d734cb7)))
(br 108
(k 9 37 0x19a6b8890e232c268990da1fc4b87d1aa1d6528b111a29c4a8ab15a31c2b4db0eb2fc354bd0eb324688cf1061aa2e46389513e2b4538cb0c736c3443d99e15a2dc419921422b4c50bd35c31c36c658d73345c8c917a234a50bf17a4785c8a719e15c6589514a31cab37c2945e8689ae31c4b85992a1ec234c50b71ae37c658c71b6428688b719631c990b326c2147314e35431cc938c3ac3ac9711e27c538d110a2ac5c8db18e33c418c917e15a718c32ec790719aa21c5b8cb1a233c6d8891322ac26cbd12a12a324354bd19e344538bf0aa75833c6a8cb1a230ceb2143246d8eb2943ac658b715a264688db1061b630c678c91262dc538b31423545f9be38ccd02a8cd0fa5b88f0eb2945188919633c619ae3382dccb1ae2ac61885172324538cf1622f43ac6597e1d66889110617e2442dcd718a2945089b11a2644f8b11963542fc5586714235c4d8931aa6183149732430ccf37c1466b8629962b46f8ab12212e4a86b94e26c688d538c5d8cd22c1362fc418710c62ac4f8cf19630c5c8db1e4b506718623c4d8851723245589509e2644b8291261bc528d515a2f4628db1460a32fc618cf12610a688990c92b44a8c509b3541d4b30d517c30c258871bc30c5c942172528598538db244529566f8628cb17e1945c8b119e36c27883152344cd0c917e3ac489c61d63544f8c912e33c6d96a10e2c4618b317a1d45a8eb19e3345c9ae4e85b8c711e22c5f8cb18635c678871722244f8ab1be6086a8d712a234628ab16a2cc234bf1423245e8ad17230c678871b6698e7)
(br 106
(k 9 28 0x36c5b8a91561725d8991363445989d17a30c5086d86d96e20c538d30e33245598231c20ccf11e3144f8cd1ae2fc438b103e9c617a6b8a70d728430c8d12e2d45287199a186698719221764f8598d32c42ec870bb324174618d71922842f8cf314324bf0af19e162598831020ec6184797a17e3d8a10c61043b87918a18a2ec719223242847183b1064f97212a2c4618990be1865088d13e204669b61ae0f25c8b50952fc2649d0e31f4264870b22345885a952284638c918a36cd137c38c648bb142344638b31622d45f8cf10e2744a8d732c5686f858976284688db1021524589b1261fc4e8b70991062a4348931a21845e8b71022e4c1112324658ad0b316e2ec658af1723245685d8db1922b4528af244458a919e698698419622645c88d0de13a488670f22843f8891023244799a7382c4bd17631c558cd0a727c2cc4c8b116a2144f8c735c17a2495219a2ecc30a913e3343e8af16a30c5e99618e18c468c31a6194528991523348b08713a0b3274a71820f25e89f0e724c274d70a725c5788b162166324d30af37c9509515231c6189f0d724c589420c331c134bb13a27c24c4c97a18e4784d962568568631a6214488b319215e5b8c30d31762b43488918625c598ee62824c53976254358358ba2a4448b5049324598c1344eb)
(br 104
(k 9 32 0xad16a16a5b85a84f8a52dcd30d71ec294a11061a66585a91e2344c8518d315a20c6d9820b534c568c51ae4a85097a1a632cab38c668bb10e2a4469622743385b9920f6538648ee0f65086498e1623245093e35c628bb0c71fc31c750d31a42fc649361921b49906b14e254630c713a4986396a2a434c28caf13611c2d88d1721625a9c61c634c5c8631ae24c4c8de1724185c91e0512e4698e31062a44c8690cd2844986999619a3f83f95a19a32c2d84527c194af0d31522645793a10e1b4718af1f42bcb518e5585f8d316e334db03e8832bc5c85f1761bc438ab33cdf0a315e0644f83b0d222c5a8a51561e41fccb13a2a4478c506507a1c43c8a908a2bc294a316a18a488529ae1465e9822c42245886915e244368870b12943e8498a528c628c931c28c990990af3042ac69996224438159461966399a33ce70db30c13e6f8db19e1fc548bd1761925f86f8e323c438c50af204448a116629439c2f4af17e33c5085f92a17a7187717237c438bb0452d433cc528c2fcc30df1c6558428bd15e28c4a8a10c712a2385096a1563b86398a1c64786d91a11e5285590e2a4294c317634cad09510a2d4678e718a2fc448d314a30c598871a42b4578a5146234298bd0871ac4a85e9ce14a31c67875152458b30a3224990bf3342e4718511322fc378891ce34c628b319a30ca70db17e17e738a71562f47187195a1362fccd0e330c598df304eb)
(br 102
(k 8 28 0x2bca3162136264d317617c3b89305e9a6338d709916e5585494e15e478910c916231c468f212a2ec6993a15a628698c917a1325d8ad18a35c30c8f1462e4509821322ec618b711a1cc5a8ab0ba20417cb10a71ec478670da15263996738db10a2fc528618912146586d1260f23d9b627c438659562347382b4a51a44a8739061ce5386197a14e5f8509ae17e648648c5152678679320ab1b632c418b319c4c8c517e6384f8a719e31c328bf2e432c6d8c714a19636c671922646b8c51724786d8cb25cdf0d71ce0792dcc50f636c5d86d8cf1762ac488b51423082517227c2ecbf0ad2c46585693a1b627cc30da18a32c1b89d17e4a84f8951b62dc3b8810a6284628611923f85285b9ae2e44e8cb1bc30c3145596e28c8d0c513e33c61893172538679320b932c5f8db1565e86b84996e29c5c8b319630c35cdb19213e2dc8d13210e5e982758e3)
(br 100
(k 9 32 0x2dc6392619e508469a615a5c85090a1dc4f8bb1121825e8639221825282d8a51765f85f9861626b8678b71a6358498c316a2dc5f8570e22f46785e8fa35c6591e19e629c62bc4c86288b12e6283593a2041a87b09a5c88d0ce35c5f8b507b2f45389b1520a71e4db0791863683c8ea0c5114bb0b709736c6b87b2842f46d95a0ae1962e43984111e19c5917a2fc5a8a9176528618bb14a2fc6d89b0ce638164ad096174288610e2194478bd07532c32c7b0751f45b8b917667827cc518e2d4678db106499be1c615e38c4f9822f42bccf0772d44c8db11213e58822c479c611623c5b95a11e5484d95e27c678db0cf2d45898e0518c723cc124c2dc5397e314e703d8a11b6698a716e23c618cb10a1f45f8c11762946b9661c65585187396635c2e4b70db2ac6585c9c62fc2f4bb06b1964e8638d717e4486b8bf1622dc5d8a91324a84d87b12627c5784d9b637c6b8739961ae264450e32dc5486f8b72fc2645b9560ea6995a0752dc6b8d315e2243289511a2a45d8ab16639cc50b10d33145488512a38c5e86b8e327c1d4499ce1b6338448e32fc5d8b31f4eb)
(br 98
(k 9 29 0x2947f34c638cf34c63926224408719961a64c86096a1c6588b90691724f8519ae0d324c678231022d46b89f0e22645b09f16a4786396621c27c7d0c72dc38c850c119624c3e8a516e5d87189d2f46189115e17a2fc1722f8b307936c698bf0b21d45d9861022f4318ae1b6568458fa0f62e46906d8f25a8af0b514212e5c96227c2e4508972dc1ecd70b91a6284588630fa2bc4f85e9261725b8cb1ae5284b84f97236c6999e1621725d8b313636cc737c558a709d09d17c36c790a62a41987509e22c4f86114216c3f8e3176224468274e31b6244498b309e638af0af2ac538438e312617e558558f6244588af14e35cc10df0df32c5f88115e2846b8cf1c6234630b90bf116548af17629c558a5112234c339c2dc2f4304b133c164b30df39c478c30792443e89d14e21c638578b904a1744e8531c62041466792639c304b109b21c508b514e31cd70d72ac1e4578c707a2a44e9761ae2ac5b8110ca2d4588a310a2345e8e30e331c548c32b433c598e318629c608d734ceb)
(br 96
(k 8 27 0x12a27c568229a60ad1fc4597a28c5a8690fa2045481f4bd31c35cb10c72fc2ec588a90fa1524c84e94615c27ca50872fc5585498e1625a9960b532c8f39c0be738ad24c39c638691022ac5e8a71961ce5f95e0cb39cb910a2cc4d88d19e18e1661644d88d2bc39ca716e0c4148690d328c23cbf0c332c244b908d2ec31c4695a18e2b4db0b50c736c658a71764b85e8c31b64e8294db15a39c498bd2c41fc6d88d12e2e44589d14e23c5d93206e34c3b8a90b62f45689d0c61c43288f13230c4d99e7182c86796230c5088916e34c5c8ab15a0d321c588b51461ec578a111e738a509d0b129c16ccf16e2e4528a135c33c478b91ae6d86d8e315e2dc4d8d714a39c5a8a30f25f85b966758df)
(br 117
(k 8 20 0x18e438cf13e28c699962b4528679c61ce2b43d86d1be2949b0d32fc39cb30cb15a27c284df19e5d8568c719e2fcdb09919629c678e31a6294518bb30c498678a108b18e658931c6094598910a11ce35c6587194e1dc528b315619e4989f19c224ad03218614e6786597e2ac4f8ad1ae4e8db2d40ea2cc4d8e31422dc679962ec478ad1ae244699521522cc27ce30b317e17cd30fe38c9f18e21c4d89d1522045a8b332c31ca70cb26434caf0952ec28c3c88d14e1cc4c8b10b12a42c48114a2ec6999e24c1ce519b65e8588618679ce2c4698ad16e6583b94a2ac33c6597a1ce33c9b0cf23c2c4c70639be538738a316e294618a715227c4e9b61b622c4a96a0732dc678719a629c4e8b535cb9)
(k 9 35 0x569961860a137ce31460af37c670bf2e45683a90e2644989716e29c4d87d13e5e8bb04885f972718af0569c632c9f0e32dc5985e9862acc70c70ad1766f8a914a6785b8b519628c679121426f8990f21743686314a1dce30fe1be5785912e1be6388110e27c538750fa2d46588f14633c448b71366b81c65c8a537c4f8871522d4618a134c38c37ccb0e329437c611022bc678bb18e0df116718cf11e20c348a315e244639ae224264618d734c650508b91221ac3e89b2f437c9f0e325c2fc610911fc3685e8c32d4408ab1762645b85c99e0b40e66f8ad12e1c40587708e1fc1684b10e0c43486d19e26c518ab16a32cd71121be698a71662a4950578254e330c6385697229c4187d13e5e8970df2cc54871976294498b70ca2242e45b8ad1862d4499a635c3489b19e5884e9b612236c5d88317e1a42ec548b31422dcdf11e1a6518719261661be5c8209a60cc34ca11ae25c2ec679320be33ccb0e32dc6d96a1b62e49f0d31c633c8b0659be36c7f0659762644a85902119c408c314620c34cad1521fc438a71b623c6784b1ae27c890638cb37cb10b719628c5d8bf0d227c478b11d42ec4a85b9ae36c3d84911620c2a8791862b436ca31c61062ec3284b12a38c5c99e2a43888705097633cdf02f9be588a711e2fc116568509a61226d8ab12e27c438bb1621426f8bf31c38c5d85f082094328d711229c598b11722544b8a90b917e6f8d3274bd39c0af16e27cc31627186702205f14e27c3f8a30ee25c3388f0ea204588c738cd717e16e28c328b112a37c910d70b937c4389f1522d4619a609534cb30a916a678618d32244d8a11b632c85))))))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 113
(k 7 24 0x608cb1122e46887313e186344df0cb1ec498b712228c5d8b318e35c2fcd909d3241925f8c71be384a50df2ac2546b8c91b22fc658c1162384ad07b10e2642acbf13e214518a91b217e648508ad13e2a4cb18211a34457877056264548bf33cbd0c702c9b25b84199e2cc618750b72546489b1622a45c8851a6304c5093095142264468a933c538d114a25c4d8b71b22b428cab1721626286299231cb5)
(br 109
(k 7 19 0x19e304304b71be31c5985787494e284598e718e5e8c307512e2f4cd0af13631cad0751ce2f44989f1122ec4e8c11562cc6c8cd3242e4638df1762cc618339ce1be568569362746696236982678af13a39c344c90b72ec4a89118e182588bd132126518df0253a42dc6f8932cca50e709d1145e85e95a224428cf14a14a508348be144698c718610a538bb0492c4bf02f9822144c8590622744b8c914e26c3049518e24cd7)
(br 107
(k 8 20 0x29c6687f1be2d44e84d99e13a364678791b429c679820fe508498d93140da2f879126284314c70de3348b0e734c364738b90fe1645d93218a31c6a87389a32c5889919a4683c8bb08b31c388b918a33c39c649b213e508738b11762e4990ec116628cf1323a45f88d1822d44d87b17239c6394a13e2cc6f8b518a34c6c86785f22c19e628cd1b22fc488a116a2c4398de2e44f0a516633c2fc4d89f36424ca70a32647386c9762e46996e18e34c15c499162745b8cd1222e4ad07914e24c658b30be31c5d8851be2b439c6a8e92dc234b90e734c3545c8d21aa0bc5c8a11ce2cc7d0b11ce2b4b508b1a64c8528b12fc95)
(br 103
(k 8 25 0x1422f4639d2304b90e90b9284950bd1ec5586f8e92ec2845393a1d2344631a61423a48f0bd2a43449b0539d24985894611a5b85e8c1214254d90d10af10a21c4489d1366f9ce10639c5896a0b11a21043181b1262244783a8d630ca31563041d4b7314136748c116e27c618633342e44d88709b2ec588af0f630c478d310627c509c209522c3f8588fa27c4e8548be1522d4518ea1be4d85a9421864b84e8ee2bc2d4b709d3a45d84e8631be5e99608a2947383f1462ac2f84c92a1e4538739361962c47488e1a25e8850790be5480f46914a26c748632dc6985d8ab384bf)
(br 101
(k 8 29 0x1623a8d50ee5486a9c21bc4684f8c937c37c6b1721aa3d85485393a2e44696e0b22a4c30a7152488588a926c3245884d8a91266f8ad0c23f84e93216229ccd0549ce3843b8bf0f61fc2d8b916e34c8f0a925c354a30d51523247088f19a5d86f95e0c32c45c96a2841f44e8df16a2445b85099a264648bb15e34cb309b152194164b71661f4248751061764a8b112e29c5184e96a264478b93642d42645d8bf12e234cd1922c4448c315e748468df16629c5b8d51123a45086f8a71663385117e13c4d8910b7264578a91c234cc704510e1425f84894635454897067134608699661426f8b50b329c34c9d06f33429c4b89d3a4648748672ecbd)
(br 97
(k 7 20 0x1d22744887b05d314608bb14615a2cce111e2e43a4b10df1fc31ca70b939c2bcbf0b11ce314d30e117e2ac588b51ce6c86a8930a134c7394a18a2cc538c111a28c4c99a14e26429c579aa2fc698a511e31c21c4795a2e4d1)
(k 9 29 0x2f46c8d518a0f23a4238751a253829cc116a22ce707d1ac2f46a926294648bd156284d113e10e304e10d11f4324e911e364af0a70c9344708b519a3645184a19a314528539aa448498a71a24b8738d519225c458469a22bc519361563846c8e724429c6680f14a1fc608d918a4a8354af1b24c8668e718a354630c90c5344508e11b23343681f0c622c4a8c116a4e82f4628e72ac5688f1225487b3642b8b512627c34897136234608a319218a2b4e112a1b25488f1321925c8539d213e2645189712a668e72dc10627c4489d14a3a46c8c91ce578bd2c4d118a2dc5e8e91122842744c99a26c1e4d917219a568689261ce1b8628cd2942dc8f162126364c90d119a27c588b91bc2dc4f9c218a15a5e89f1b2578264d51923a45c8ad19a384ab0c50af0ce6a8a1112344588cd1923f86c8339aa384668a111e344972ec3543b85e8d12bc2f49f0bd39c2f4910d51c4354890a726417a5794a3840ee629361ce27ca90e71aa3187394217a3547392e14e4785396e698518b916a0771126289b2bc314ad0d5284314a50c50993446a85b14a3847390a18a4a8e91220bd2c4970c5192354748971fc2e4a90ad1265586489d2dc15e6a8c907e2dc508ad1223a4bb05c9a2539be0b115a20c628a91a67386f9a21ec498e90d3126344d50bd2643545e94e116354698c91fc428bb1221be13e6a8e90d529c4789b0d53443a4750a724439cc90e72144c874972338508e72dc29c2c4c51ce2b45c8bd116578e131c31422cd5142224608629be2446388f16e12a2845e86912217c4793e09d3546388904a2842f86316e2444f8c13a414a748d53241b45e8a134c354748af19226c6389f1b26886a8df1462d4488c913e17c508bb13a2545b9ce14e3a45b8c51a2669661c2344748cd08527c5b82acad3646986892a1c25a84586f956124688a31222846689f1d25e85389d39cbf))))))))
(br 115
(br 114
(k 8 23 0xb31722ec4489f14a26c4885994629c2e4bf0db0db2f4a10811ec36c8f12e13e2ac518c317a284538893042f4b10e10e11e45c8c311a2c44486f93223c4d98a09b30c708b10ea1cc5184197e244498b331c23c6099a12626459870946274468a51826886f84199a25c4e8ad0be1124585491e2dc6883a9661a24d8599321565f860946166264548651a226c5f8c118a36cb50288ce2643788f0f23d8668c11a26386f8991a223456889116528629766582f8bf14e1bc2fc5991e3142ccbd0bf2e45a8598a11721c44592e2c42e84c88f2bc28c9f19a6486484d8d132c618bf116284558cd15a2c4cf)
(br 111
(k 8 20 0x952ec598599961265f8db1162c4638e90c71622ec428af19e36cb50ad2842c4c30b9224db2c49b17e31c748459761b43a47907730c294a10b30f23a8b90e917257831c6b23c31c7489d11e4f8cf3142e4599a61863842ccbb09d1c45a87098e3a423ca505f116384830b92dc2cc619561765182c48b1d4548bf14e5e8508639622e4748b71a622433ca312e6685c8b118a36c2e43a84b14e22cbb0c5172488698f21763845389d10636c4b8931164f85c97e334d5)
(br 105
(k 8 25 0xd724c9512225c3089f15e1a231ca31861825e8469061965986593226c28cdb0469a25b84989f1da1743c89b1922dc4894a1da508528bd182568598db0851845297216632cd50769923341b4a915e1da4b8951aa2dc618b31721266885c8d536ca704a8558c32b4bd0e21e45189910e2e46d8e90ad17a6a85c95e26c3b4850a3334304d704f97a2943c883196688668c110232c4d8d51b62e4a70369aa2bc568ed10e599120913546087912e2d46d8b90ae2bc22ca91da32c254b32ec26c26ccd1461b41024495e23c284b51921aa28c5d9661da4b85193e15a3a4c70c90712b42e4568c23345a8d60c2324668ed1ec2d45c89f2145599e1da16a648a511a1e4558991122e4578b319e35ce3)
(br 109
(k 5 21 0x548a51a2234498b112a2144e8991222bc4f89b15625c598a314e1bc5c8a1)
(k 9 29 0x19e19e558749922a45c8d71a230c2bc5889d2dc0b6548b10ce3444f8b90673146b9961d23445b8c90e63687484e8b10b615c3988f1aa29c378ad32c314c31da2245b8b91922786197a38ccd0204d11862f4cd19e284308750f20dc4489d14e2a4708d51c6294a30bd1c6284678c31562bc5c8c51963843c8671525d88b17e24c30c32c870d62843e84399a14e6486197a186708d705b314334d11aa1a2334ab07318a13c558852fc314910bf2d42aced0811c22146293e17a334718c313a5b86b8bf1923b45a8d116e2ac38ce1093156274358e116a2dcb10549963446f1d21565e8368e115232c588d516e4f8548bd30c669161ae29c4f81f11e2d45b8531622ac3e8b912224c284e31da14e38c7688117a648d51a24b8498c50fa29c528539a22dc204cd10e3b424c911aa1da6485c93e1923b4890e935caf0cd0c938c688ab17e1965a87d01d9967686897a152618d71aa518578bf1aa35c538950621ac3d8a11c61c65b8cd17a3a42a4a30bf19a5c85e8cd1ae1e4c30629ae44829ccb1aa1ec5585d1622849f0cb3b4bb3043144785d04e13c3046b17e628ed1161843e82d19e2743b8cd15e25c5a95a2dc21ca30b71cc2249f0cf2c41c42b4831262843e84088d2fc38c530931dc2342c4c517438cb519e1c65b8588ea7482c4e90e624c950bd15a3b46687314612a748850e91ec7186696e24cc30cd1222246087198a20c518468b52a42a4bf0671822545287517e1ec4b88b23c3145a8c61122a4ad0912dccb0e3156204509360cd22c428a50592bc608568da0ce488459262fc5a8a916233cc90bf1821825185f95211e588cf0c63241d4b70b7182509a214213a668b117a1c662976384c70708569921f44e8b50a62ec3145a8be1421d87495624c274cb0e1254274b709b3b4c704d96a324708d115e4b8791aa2e4538bd1ae27cb3)))))
(br 113
(br 118
(k 7 26 0x5395e37c21cc716622c37cc31321be5f8438af0d42b4850872c437c9b0ad23c2dc5c8d111e22c6187916226c2e4df1ac15e488b11b65a86d8c11622fcbb04495e5485a86f97e2345b8a917617c448771a21ec5992a1aa30c9f0bf28c30cbd0b93142e46a8b50ee2ec688c511a1ecab0c733c33c5f99209f314588cf1461a44d891085324548c71122bcd3)
(k 9 31 0xc91ae2ec4d82e4508613545d96a23c4c89509b1ae6d85e8ab0f65b8b317e15a2844b8bd17e324cb0cb156628648af29c32c578b51262645d8b918a1965e86592a2ac428a71922746b986728d110e1963146d8bb1922244b8b104c8f22cc498c517a23c7289f2dc2d44d8e12742ec648e215a3244385e9322ec588a118a2d4bf0a108b21c7094e17632c6292a16e1624e88912a2843a9ae1ae689b217e3a4284c908d36c548539860fe5e8578bd34416a748ad14a7085a93a1d22c45298a1ca172708db0ca2a44e89114e30c528bd1b2324b706895e244538e51b62ec6283f86d2e4708c9354c10b515a30c538c50fe3241e4e11aa2fccf027ca52846184f88d06e36c29877036244688c112e29c618d72e42946b97a2a42f45295a1a25b80fc9d13e0b6568b90be2342dcbd0a7394304a53242f45c8b70599422dca52bc2f42f4b91ae3a41e8458a72bc618618c52744b8db20c192568c107e2845985e98a294274a71465f8244648b918620ce917e2dc628d115a36c5496a09b324578c316a1c46d8a733c7098e0a52bc5f8c71522e42fcc50689964f85f8ca18a2dc950af1bc5383788d0ba2bc599aa0af354628811425584689f3242d45b91e11213e628af2142c45b8d513627ccf0b735c314a31ca698448a11ca1d44f8970ee2044789b18e3a431cd10b329c2f46390617a6586592a0ab2f4bb0d72a435c5d8cb1ca3a4910d12c43644a8911ae2dc4b8a70f217a728a51322ec7497e0712a45886113a31c5089710226c658951d2618b130c2283d0521d43f89908e234428a91462b44d8191063a42c4d11562042f8b314a31c5396a0952c4d30ab0912f4578a716e2a42c4c30a51dc30c99087156428d10bd15e5683b96a10e2f4610cb27c2f4b30cb17627cc7072856508e92e42ac2acc31162044d89311229c698d116a18627c468b50fe1dc408b91665d9aa11a2d4698ab33cdf))
(br 111
(br 116
(k 0 0 0x0)
(br 103
(k 8 23 0x5984c9b236c468e50a5324294bb13a14e4a8b51a62f46d95e364598590d92dc334d30872ec2dc8d18e2745a8e517a568528c90a92145e8d91322b836c639922f4698d21b213e5991e1b26180a4c90952943588716a36c2f88b1b230c5e9961563244a85697636c4e8a31163544789b22426c658b31b61ac618cd1a631cc507715627c568439b22bc0d8b511e2dc6481c996086618890de186628569a611632cbd19a5c8518b91562d44687293627426c4295a2dc628c70af29c29c578b516e26c8717a364d1)
(br 89
(k 7 20 0xdb0e52fc1d45c9861e430c9b0e11f42f4b70ad2843946593e13e448698c31962d4518a716e26c4f9ae618d31b62a42e8af13223c4f8a31963945f8b914e768c70591963b47086197a35c4c8619420922dc9f0c326cd90931620ea4f8db16a2f45f8bb1ae6a9062446d8bf0ba294638bb0da1c4448459aa3643a85c96e2bc4f86997a3b4c50d516218c628429b61626584d9860da1f85c96a2445f8ad1ae1ae5b85097a2a4cd)
(br 82
(k 8 32 0x6688a0dc4c82b0e22344b8a11ca17c4189117e1fc4a8d91aa384364ad09f24c5a84a8d52ec244508b10972e4568d93b42c4628c90c62fc4b8b526c36413ccb1362bc1987111a25c708cd1ca3b45d88516a2fcd706f20434c6c8931c22d45893a15a3145a8b91c2638698a305732c3889715e3645d8771c23945c8690b92fc668b52f4314588b90bd3843989717e2347696e0ed32c6b8cd0ea3647087095a0e52e4bf2ac116628ed0761c41b8b10c919c4e86495e20c3145b97e0ce668e1146394db)
(br 75
(k 7 26 0x3645885f9521b25b86b8b130c2fcd514e1221b27684113223c3f8831ca28c698b715a384539721aa3945b8a308b1c25f8ed0d32842acd708d32c2c4244bf196284c32f4a71d4cb0be3b45089b16e16c1d8b104e244698711460ea398508b939428cbd1861da378769ae1b64084d91e648588ed1b666815a6d8cd1aa2ac5891630c22cb91c2638d1)
(br 68
(k 7 21 0x3444d84098a6485797a0b92f4950c924c2549d1521365085e8b91ca558648b92446682546297a6986495a1a62ac1f85d8bd344318e504e314668a313a26cd70991922b4d90b11ae3443a82b15224c4a89d15a34c728cd1563649f0b917e34c568699622046b8cd19226c6389d3b42a4204c5172244558ed0ed274668b11a65b84886c9723243b88d0b927c628a119a2046b8d33543245f8ab1a62ec1365f98e394db)
(br 47
(k 8 22 0xbd13a4e8d13245a8439623b46b850956156458559761a23184e97e09d2fcad09317a35c4788d0bf2ec950bb17e35cb70e11b231440837192388628e507e22c4a9b613a13a2c4ed0fe2ec658d718a196418611b61dcc306d16236cd30ab17a214628bf18618a6599a15e20c558551521fc2fce50bf1846688d16a152708770bf1b63849b1a617e629aa136284658e11a22fc6d84f08319212c618db1c21dc6718a2d45b98e18e2c4548791962ec4285d9421867284a97e156578b50d117a56820cbd1aa2ec709322441da618d119a0dc6a8d315e4685e8e12dcb9)
(k 9 28 0x13e17e618d30c32bc688698cd192588399da17e6d8a90db18663829cb916234c618e52ac22c5c85d0c2104549761b21e4708ea14235c5f84f1a629c5d8e11522549b05c85631cc50d117a31c1b8549b2172658a10c924c6285c8a130c6d8618db2b430c548cb18a24c6d89d3b42d4618e120436c768e126c991862c44d88d0462745a87d1062046b8ed1c22a43a8db28c2e45f8c31c25d84a8e10c9344568d71262f46d8659863b4548b60c53244688327c2fc4a8bb1ae2b43387d0e13945a87513e17e2c4ed06726c4c8db2ac30c6d883071186558bd146384cd0b91923644e8e11b62fc6289b08d2bc588d103d16220c258a11b63146186293e23430cd718e3348b03949922cbb1526a8628228922844089b15a3b46b89313e6988618e2ac7084b1ae3b44d8bb1b61d46988113a5b81fccb0ab3645785190e20c5d82b97a19a21c3a8ce12227c770b20ae5b84a89f3842e4568b713e384a107518a2844f89b1cc2c48d0a10ea36c2c8a913e364648c50c647810e1dccd0a61d4648e119cc70ab0c92b4810c335c32c708991864e85784f9563846d8bf1a62ecd50651862b4468af13e1146988f13a2fc9314432424caf18a21c768689ae29c384db0cb2c42bc5b0d11c44a84f8af2b4284709221424d86d9a60af3446b8d31da3945d8db2ac0e22483b9b62547285b1a62b4538911465f821cd11c22345687313e34c6b8db0d23b4518c918a668688d71da5b8438558ce32c2ac9b1da1b24188d10a2dc628e131c1945e86498a29c6c86115a34c3b4951062dc1846c8b13442b44a8cb2142f4e50491422dc519c2142638248a12ecb90cd1b235c4d8bd172314578933546d))))))))
(br 109
(k 9 31 0x2bc5b82293a768c314232c568618a90af20425c9d14a708619aa0ce5c99a19a25c6b8b91a23146a8a50cd13a2e45488d3b42d8911d22785c8c32ec0ce669121c2418384cd2ac648cf11624c488cd0ae7689d15a354438a918a0ee5c8190ed22c5b8cf14a254498768bd15e2744489518a748459ae1da68874906324619821d22846b8d515e1946588110a18c4b8d11163b47087112a26c5b8c32fc4c820ce91421367087093e1a24b8930e92ec608c31922fcd90cf0ce32c478ab0a21544e86d11225c578bb1ae3446a8b11665382fce915629c2d8970d614e6b8b70ee324578a519a26c618e131c142214c11062dc708769d22c43845e97e182384b31b20ed1549b0679824b89914e1c2638608cf18e26c29c639d230cc508d2e42fc53887354688c934c35c4b89f12a2c41bcad14e17230c4f8930fe7082a4cd2dc35c708d926c3845c94614e5d85694a0de6285b8ad12e16e708cd11230c2b4931461ae5386693a4182f4a305b2b4588d50d730416cb70e127420c530651c45d8c51cc186658bd14e2645888f1762945c89b15e2a4429661c23146686696e1363b8751161fc54889182558528578c32b44d8a70d5264588c50c3384224cd09d2a4294628d730435c9523428c2dcd514a2b4498a712226c6586592e31426ccf0e12742948907d16e314c10af09b2e4cd284e5)
(br 107
(k 9 33 0x830cd1e4294d10e21a24587313a3645188d15a2cc4883f9721722ec930912ac32c990631b22cc388b52f42ec6c8a329c3544c85395a3345289d1362cc6c87f18228cb105984930424cad0fa1c44c82194629c3647518e2ac4e8bf30ce51a63146488716e1b23946787296218a4e8679360af394930b52043945c8b119e5f82fce51363e84d95a14233c56986116394a708b19e648870e516a30c438cf2ac31428cd91ca2fc658c927c33cb70c116e2e4618ad1965d86a9a21ca11e688c31822c44a8b734ce117ce131c6984f17a0c44088715e2ac32c6d02f9a64f88d0ab2541d8394b912a1743e8ad1863844914e26c32c750ad2cc254bb0c7344394698b50da274388e11a22b85291617a48834ccb1724c8578b515a5084498a12e648cd0bb2dc679da1622b4648d11663041f49f11226c418950de2fc24cd30ed0932c46a89b1663045b07b0b534c8f0ad2ac31c6987a0d32bc4a8d125c284550a11823a8508699265c8638d31e415e284648bf12e638d32744c8c314a33c0ac5389715e5e83689f10229c4d8890a51f434c9d12a2645c81f49f14e2e4bd12631cd90bd079116528911722bc3588d12a34c558cf17e5b85886392a2946189f11a3245e8cf32ce9)
(br 105
(k 9 28 0x578cf15222c3283299a18e6284692a1365a8970911522b44a8cd3541c45f84395e3646896215a126588890e61e4488ab16a334628bb1b2528158570d624c3b84498e33c378a314e2fc308cd1765b831c8b19a27c538b7264e90498d12945a88b1522646087498e1d24484890225c568a31aa658bd1922145985b8e915a32c5d85d92e2945985995e1aa618a10cd34429c4b89323c2dc9f0cd16e3d8d908f1aa1a25d8b1166364bd0850852346a84710e24c4b89f0631625285297614a5982bcad192284548c326ccf38411e182658389361d24487b15e19e2acc50c125c304b319214a25c4986f0ae122628b52b41b2529762f824cad30c538992c4932942fc871661cc478438e916c358a30c50c21cc89093156468748712ec2e8c319218a324af03498233c618c915a488568cb162428294c5264490c519629c4b8cf156186478bf0c52642c4c7192136599160b1124518ad11a4a81789f15a1a4598a50651cc578c716a30c588952f417c478c11663244c8599162d45d8c512a31ca90a50a53145a8c111e16a618ab10e3242b4bb1661d2538748ee13232c6490a1925e895284294608890c62145380d93e1ac628b312a15e518428de10a588bd186669da08b3546384996219e6085094a2b4628628d532c428749b21fc448af1662f4688c91865c8e5)
(br 103
(k 9 29 0x304529422744789f0c668840992254388518c9314324b30b33342cc5196e18226c304d524c294ad0c93642fc5d89512e2b4608c50e223c669120ab26c648d11aa2342887115a15a669521963046887530c32c618c918a2dc3489511e2c46a8d91664c9ca2e4538870658ad1322ac2f883142204d915e24c358c917609d142102578972b42f99a12a30c4789d16227c2384915e17c648bb2cc1e4bf0a926c354a50cd2dc214c50cd1160ee4d89f0f6176498810d517c3645716e1965785c94a126628c930415217c5c8c9304458d5234e10cd0d526c394c317e24c26c618b10e52fc8d0cd1d416c5f8cd2ec1665789316220c5f9321ca478468d13242bc5096e1a21ca4d8a91622cc478bf0de18c3887512a4e86394e1823345897216e30c6887519229c4a87f18e1ac478b917e28c29c9325c2ec6186911e274278971462dc234932941e4548c91762c4578b910e27c53996748196648c30c32fc1ecb316e728728e21a23588d11e3145688518e21c5c8cd14e5a8334bb15e234538c317e2e4438cb1aa2145a8b318e314bd07b0cb36424cc908b2cc2b4850d91165f84a956234324548c11327287098e116394a504b95a1944f8c917e1ecbb08914232c638e51521425c8bf26c3645f8cb1ca31c748bb11a29c3d8891660fc9d09b1aa21ca3087146294638c517a2ac6496a152384558e530ced)
(br 101
(k 9 28 0x1aa418a9244608d90f22cc2dc7b176294518d10791a2648338bf1923444a8bb24c2dc2acd91523445d8c126c2548f0c908d126508ad1a2124890ab31424c689321421924986b16a2cc628bb15a294bd0cd05f2345685b96a3042b8bd0de0ca254970cd2ac2ccd114a0b6344af09d3242acbf30ce517227c3646686a92e1b2418bd0ad19a5d8618f215e3348d09f1f42f4b91921825f86691e18a5085d96e14e2f4ab05d98a498669a27084889d0f6438708569b23443849918e0e64687097a14a348509aa1b25c8728d91a24d83849f12e2f4a304898212c438b913213c5989f03b0a2264d91aa1aa3942384f096638bd1c2558608a516e4e8488d51b23943946c95e11a4e8628af2ec384bd0f6298729261ca10e6c8b91222f4b50638593647285096a2ec4f86f1365f8729867686386516e1e45a8c31061d4398a911a2cc648c514e2bc669621023443d85707626c4a8a91da2744687f17a2fc5298a2dc308a917e1542883b0da1a41b4790ae1563d8b9166668b114229c4984b8668fa2fc5e89b0ca17a4e8a10bf17c4986d0bf2945985289323ce508921c18a2cccd10e364508b12bc25c274b711e30c5788d0ae2a4498b91da2c4538732d4364728cd15e2e4769760532d46c85796227c2d44a8552e4538e11761c24783a8ab18a2381592e19a2ac5c89314e3844b8b5176548709421564486697e1567298e11e234368c513a344508bb0521945b8bd17221c4d8b1324e9)
(br 99
(k 8 21 0x162628618409a2648b319a1ec4a8ab0c919a6a85c8a12b43148d0c911a2f4bf3945488716a25c9d15a2fc588c118a254548d909f334314558cd12a30c8d0d925c234b90a719a3a8348b10ea274b50bf21c112578a112e2ec498468ad1762aca713a648588cd1b25b85d8b11aa2ac5f8a914e2d45988713a254628d916e4c9d21ca146688b11862a4354e912e23c568b919a1aa2c4288850e62ec2488d10e2a44e85799a364568e52fc3346c88d2543a46096a768e1)
(br 97
(k 8 23 0x324628b714e2d43d8b3156192608ad0c118a13a294b3344314608b718c2dc690c118a468688b7264e510e2c45088f1aa16e1465c8b51662c45088f1b21ca6685c9761ca5e8568e51662f49d0ad16e4f86c83199a27c5e89d1564b85187d16e13e394ad1726084b87b19a2dc9909d09b1d4668a71322d4568bf156344d53843544f8d11ca2bc7085699217a5086c87b12e3545094e15e4c8b103e9b24d8578e52cc3147296e1b22945e91e1ca5f9d219219a708d112613a2dce50e52043b8a51aa14e2bc4e8591020cc2f8ad0ee24c5e9421ca5c86a96a2aced)
(br 118
(k 9 30 0x773345e86b14a2e4688a31aa2d4488ab0468b53a4708b9156354284d114a608558689aa728688d50d53a4a90748e118a6684512243868926364364364c907b104298a906c9923a42b8911aa24cad13a1b25e885146394354729561b23849f0e5224364a518a1723a41585f0c127c4d8e514a2a46299a598288e11424a8b10c11b2182628379421924f8d10e11a2558559621a23248d0af1d23d8990d128c3449d0628e1304568e62543a4910c10a13a44a8d91a22d45899a5d8304d91a20cc298a515a2745e8a70e52ac4a8a3176142628930e52cc748a906b136344628c11522cccd0d50d926c498ab176166748d118a6486693217a304628a9384324499625b87107e07c3d9421b4394c91c23443385514e1aa4b89d19a1aa598a518a2d43b88d05c9b23346a9461b2394b112a2a41562c4689b22543944e942294b70d92ec2bc0f66a83f0da508971462e4548e118a1bc5b89f1622ac3e89314e7483546699228c708a5142274850599b22845d8e12b4bf)
(k 9 36 0x1262ec5887b0e6154378ab15a1843283917a1ac6a869304668d90d91e424c8f0ad20c2eca30d925c2aca7083166334b70668c116e5d8bd11e318628d9264314a10bb1b25c86693a15a5485d8b9324688608609a2354384ad0d12245e8689421464c85696a192344970d10d13646288f17a12224c5e862982334549c2274384bb0c5234274992dc314314509c22f44c8d113a3f8708a110a294688d9112334950d51761b44789719a16e608d11122c46c8af1925387084f9922944a8cd1562f4b30810933545a8a911a1165582143e99220c668b927c5882ec931424a86691e3142ac708631621ec4785a8d9284304c519a2a44696e19218a608ee13e2dc9d0589aa1c45488d18a448708c919a5e83e94a16e384b32fce50d90a33344e8d51661ec8708d1262f46a85e9c21aa3185492e18a528890559ca3e8668a1344394b10bd2643346c84992e2fc23cd10b51ac344609122c4324668bf156728478b11c24e86c93211e5c8364c513a294478a31a21e47093e5985a8c50bf3543e89517a234548ad1363447094e0e13347284d8a71a22fcd50cd1c2364af14a14a3646696a15e394648b50ce1fc294669b2384990d92a4bb0970f21ca2f4b91762a44389d11a244578bf0d11362944e86d0d92444a85e9462e44c8bf0792cc3599a3842ecc92dce9))))))))))))),
(br 118
(br 112
(k 7 22 0x30c568b71122ec1588f1562cc528bd152324578b50fe6295e4f8e514a2ec5b88f0c6274568569962642bcb916213e6485e95628c5a98211225c748bb14621c46899152274588b50f23244a85b9862fc5099a1760a64299e08711a5683d97208a3286d0ab2246486792a26c2b8931622f4508b519a6c8a7)
(br 108
(k 8 25 0xb92345b88114211a558a919e1662acbd0b7142368528469722a46791214a4785592a2641665c8bd1364f85189b1561bc2c8bd0e6254508a913e5a8930ab3442d41484f92e5d8328671ca13c33c6f12e2144f8b70a1224274691520fa4c83796a152688bb1625f85b89b1822f42dcad1be0b22b4b309b2c46788d0ee1564a86916a2ecc918e1761cc598b51362ac5884389f2944081d8bf284264639123245e83588119e1445e8bb304d303396631c5f8bb334738a7)
(br 114
(k 7 23 0xf233c6310e1345687b1161563989f07325c2ac609121ae498a317e2cc2ccaf0df18a23c24c5e9463045289b2e46685c8ad17a6185b88d0f22cca90d713630c658791821725189f18a2ec479a21262bc5d8c119a2f4598c3116648a7)
(br 102
(k 8 25 0x5c8b31d218c438f61d24889718a10e5082e4598f6578599021662f4508e715e37cc10b935c6885789714230c498b913e6d8508db2d41823d8db1dc1aa6d8e7132344166579d23247f0b911e588378e91a239c4686898635c588739823545a9461661b6408a10a323c378e71922f42a4314a3166608529862c4204d734c7185a8b90c93042ccdf0c113c5887492e3446b86d88528c7384b85e9822cc278d1126254b70df16e2c45994a166618c71c64d85287498228439c4f0e90ec6d8d70b3244294b516230c6889910228c368e318e5d8a7)
(br 99
(k 7 21 0xb938c678609ce1965884695a328e90be1cc4388d07a2a4498af0592cc7189b34c2b4359aa08f126354e917a39c4a8e319e2b4b507d132254589a21d21d2698b91c639c17c258951526897e08b32c578631262f45a89b1a26b8588ad1ae1fc7489b37c22c7388d12626c5a8a911e5d8a7)
(k 9 36 0x508ca2c4448cf0d62643a4a912a1967185894635c4d8679861ae2ec518cb204162658e9132284ab0a9196598568a110227c558b30ee36c368390d626c718871cc3a4af0bb23c1966b8771861a4528db1522543085989928c568af2f4d30569a60ad0c2698f62c4618e31562fc3c8bb09e24c368e91126489d0a50db34c598d70e32f44f8c317e3a434c4b8b713e23cb10a11ac284698c31d23d8618d31d24685d83d98634c4b8bd13e2fc749921a62dc4a8c31d24d8568bd0d62ec749461962fc618e92acdf32c508e904a144188a910e23c528930ca1d435c8109315e6185913e2ec6785195a2fc224c50d338c4e8c90ab14a38c1e8e913e6f8db12e5a83d8699422a4518bd19635c4d8699d21ac23c659621a63142485919e2644b9560c31ae3c88713e254748db19e07cb50c339c4e8af1923f84b94a27c438bf1c61ac4a9a61a45486f0d335c2189b1ce36c14a6998613c2a87194623c3a4ab0c52cc0685686992e13c068930aa2fcc90d333c4e8b715e4586f87185a97e658bd18a28c738db1ae3243a8e919e24c4589b2e41e4568ab1622944289716a2a44c8db18a39c6b85b9922ec1288b19e3a4579220619422e4718db0db2ac2ac7f0fa294488b309127c274508c21365889718a6f8cf1162b45b9aa16228c5d8970a11726d82b9561b64487393e2dc5484f99e15e4684f9362cc2b44f8a305f36c32c8711a2842344388226439c2cc4d90a549a611e25c718cf13e26c578db2d42144d8cf17a284578b318a7485e8439423a4598af11227c5b8699ce6486d8579661743c8b70af324588cf3546f98229c3546289b13a2945485d94623426c408d7284568a71623244a86d17e21cd1))))))
(br 116
(br 83
(k 0 0 0x0)
(br 114
(k 8 27 0x679922e456859962116438a513a0e24f84992e3043d8bd0eb28c2647907123c418a90a92ac20c608e31d62ec9b0c91665a85e8a92fc15e228bf1261a45d88b0b52cc5e8ab13614c4b82f18e1e4cb0cb3642bc638750e638c2089b14211431cb919e17c25cb117a1e4518509b21b24c8eb1762d4b705f17a27c5f8cf15e31c5698613a11e718ab1d61565c8758e321c3ac890e21ec3ac6492a1d65887199a3044c8558eb31c264ad13e17a2bcbf314294758b51262642cc67992314588cd0b32dc32c8f182354d1)
(br 112
(k 6 26 0xd10af24c3349d1463145a87190e19a4486697619a6488b1662e45889f39c618bb17e2cc4f8751461526686192e11a558290f226c358450aa0ba328498830e25a85993a17e5c89514a324c11b60652a45d89f1a236cd3)
(br 108
(k 8 33 0x3f85180b93e22c4d8cb35c5986598a1a62f46d8c50d615483314618d311a2d41f85504a054428c117236c4485902b1ac5e87529435c6586b93e2cc2a8de1662e43f90e1162344e88510e294294c509f3046d85506a1786b8bd2a42745b92e2ac2d4bb0b523c314930b309217c508bb11e4a8ad0658d734c478c316e2ec5498e0b534c5c8eb1860ba528650bd234548b11062846289118e6a8e706709d2dc5689307a2e44688712a354738a914231ccd)
(br 102
(k 8 30 0xb312a1fc214d112215c758550ba21c738cf17631c3886892e0932ccb705a9064c8639521f42a4ab04f94a5085789f1a62a4388d116e28cbf0930bb2bc344b31d63044b9361ce24c5997219e2d43e89914a2843a88d0c231c4e86d15a648648bb14a1c4608991d62ac4687909f24c26c7f04e2845f85589b2a43acb50bf16e294d105f2e4bd09d15224c6887d16a2e4338489762845e84994a1424f85493618e3682644b1a20ea4d8b525c2443e86d3142fc5b9d6658e30ab0b72746289717a26c19c629963ac5d8e31a64783f8a513a2cc5c8cf15231c3aca11a638cd5)
(br 96
(k 7 21 0x29430c8526c6b88b2f42b8549b61b6698619762ac1b64298e0a131c750b51ae648588a517a3243a8bb1722d47d07f19e688254a11727180acbd1b60bc3e8e31922ac589062cc27c93077162628678459922f45d89b0db0e23245689535c36c650d72a4324c30911925883790e18e32483156314af0d30ad36c234cf1ae25c5d86b9a2142548228ea3ac578ab07d2c4bf0c315e25c4f84f8c331c628bf12614a6882a99217a558bb1a62e4e7)
(k 9 26 0x13e5099e2a4cb1b62cc559d630c4a89312e28c688e71aa3241867589315239c2c89f2946281f07393a2242a8690259ce628eb0b12843ac871321726782849d3246b85092a13a39c6b9521426a822cc51aa49850986639563546889718620c5b84994a35c31cbf0a914c2fc690a51fc4d8991b60a133cb108d27c31cc50a918a659a60951ae21c6798e1524c8c31ce19e39e0acc70c2244354eb18639cb109d27c30cc91262cc092698c91aa21cc50c51aa33c7386d152458678d71926d8e32bcb734cc713e17434c7b172294648d518a1d631c9308f32c23c648d11aa4380d26998e3a8378eb2cc34c0fc6b89f0f62445989318a274438691426395e12a1acc30eb18e5485b8af38c1c61cc4f8d50423144a8b11ce2a447887192274c71fc4b8db2d41f439c579aa2fc4f88f0d2284518b50a92dc33cd10ee2cc618db19238c6397606b8c9162638af12a186678679a225c558930eb2a41f4588ee24852976264106324a112617c6884993e1aa3785095e1ae488ab176e7820c6494224c6884993e1aa3785095e1ae488ab176068499721ce25c57966116274e30eb36cad05f8d7162096738569c621c4a8db08d32436cb531c2fc619a62942b45f85198e36ccf0c71162ac628d31aa33c739720de33c2887f0ce2944f8bf1b62745796618a33c9b0c71aa5d85a8db17e39c5d8d539e324628a31520c45287517233c218672442c46b82508e26c6a8b312238c6489d16a4b8d1196428338758ee2944b87916e39c718d7192314558d10eb27c17c1983714238c3c8e719e2fc3e8b91b61d44b9aa1b42a4cb0cb1a236c508c91ce38c569762d447885186224bd)))))))
(br 114
(br 83
(k 0 0 0x0)
(br 111
(k 8 20 0x628db19e3446b8c30c51626485f8c32e4344568b11722cca317c2c47097a27c5287d1560bd30c588bf0bd3844f88714a3546485589f1865c8618db1922e4628e61766b84f8b916a324d11242ec2a4c317e2f4708d51ae176478c91d42c45c8ad15e2044d8c31b62ec678d12dc2cc548549261e4398c90da1ce4485997a0bc2cc33176092688a312e2946b9960cb2f46d8d51922e436c6598a1b617a518951aa214568ab1ae4e8b71ce1362746a9a25083e88d12a1765a8a11461766a88f13e25c114b9075204172618ee1aa172428a117a4e84f94a1ae4c85c9622b4e3)
(br 106
(k 8 25 0x176364718db0af2e42c89d17a1b65884c8f6304558e32ac5c8db1623642ac970e222c638bb0af2346687b2dc2fc5c93e11a1b25690e16e22c1c4cb10e264678c11ae2c4a905e9421426d8d91822944b86f176182558950be15e5c85c8bd27c2148f19e4d82a4cb1b6448608c717a33c4688f19a2fc368891962b47907d324112658579c61b232c5b8ab124548b91ae0bc4f8791822c4648648b92ec6d96a1ae1ae5d8b51721966489d14a6881b88906710a0522f4229121265c8492fc4c88d0f22b44185c9363444e88714a708eb)
(br 91
(k 8 19 0x5888f17228c3c8970f62d44886b0e71a236436c7397223c5a88d0b9304081344a133c9b0629a26684d8db1525599a24c5a88f15e39c5d89b1a231c4c8791b26584088d30c32c3c86191a2ac6d8e716228c5c87397a1964c8cf2cc3642d4c3162244598bd132304638b9146718228cf1862d44a85f1261e432c489c62e438cbd0cf186598618c11725185996239cbf0ad19a2ec628bd16222c3345e93628c2acaf0cd182314830c116236c8f0c51822f862942708eb)
(k 9 30 0x1a22d4618751122a43789b1ae1b26d86698a19e4388a1863448d05090e2fc458511025e8378bf17622c669ce1662f4398e3136498668b519e30c578d918a204ab0a109139c6b8ab1b6638eb32c2a4718af16a034248c918e27c6c8931a22642f8531d63848f0f22144a8b916211a39c498cd09919e314689361b65988f0db11a5583e8bd17627c328e71566186387738c1f4c90b313635c719721ce11a3e97e0ea13e5f8b911e2ac668bd3840b26187d15623c388db18a2c44a8659ce196528cf1720bd26ca108d17e718d125c0ee658c510e2545c86b17e384718db16635ca905097a39c628bf0f638c4786599e2c420c6f0cf2ac6d8d12d4759821a23847386d8e118a344bb0b122c39cb31b21ce6585c8e7192364bd0c938c3246295614a39c7d1d61722f46884d9ce3846587b1d62acc302f9866b8648c30fa2e4314e106335c4182398218a718a51d65f83149b1822947589f1b239c314bf1661626b8688b114221c62992679460248e719a659861a26286f04b9965f8658a62844c84989b1425e82f4cb1326d85f91e18631c5f9721a2588618db38424c228990de36c478290be27c438951c22e45895217a33c298c31ce1642b8bf0ba07c378970ea1c44785f05227c4a8b91c236c5896a0c318a36c348e10fa2ac678e706b2fca316632c850ab1c26b8e31d64e8618d1132142658d70c329420c8b1b21ce0de248b50d714a2d4a10ba3885a8db0cb30c4a8b91ae2f45d9021a232c4c99a1665886595616a478529c60c7182718b119e2645e89312e17c518679ce19661824cd719615c4789916a688678e73648d1d61ce3445a8db19e23c5e8d918238c5c8eb1ae54832cab16a3444f8a31b230c668e31d6628528b91b6314608b30622847386b84391a28cc312a122668eb384ad)))))
(br 112
(br 83
(k 0 0 0x0)
(br 106
(k 7 18 0x196172498a10f227c478cd18615a5a8618b938c2d4718a915634c9d0c12fc34c7196e6789518634c758548d316a4b8c10b212a5b84f8f237c2d4bf17213a739666092e758d30da37c478b50d3364488b717e2e4738ad1c65e8364950913ac2a84915a2645f8d731433c738df10e214478550c12fc628a116a2dc668b91ae294b106717e22cd1)
(br 102
(k 7 25 0xcf3045b83b92a274758c30ae2343f8691021062dc6985095630c588eb2b45a84b9461b613a34ca10f62bc1f85d1d617c4c88d16a1a48f0af21c36c9308115e5d830ca11763ac348db10e2dcbd0cf1422f45d8ab2fc16e6d8750ee29475899176658758cf16a234438c317619636c5a9262fc5798a1a62ec488c310e2fc449a20bb2b46f8bd18a6c8e3)
(k 9 30 0xcf12a6086d1321d46486094a32c38c790b12442e44a8db1c620c550cf2043048b0b919414a428cb2ec35c6595e1762bc6d8a5196448659560d7304578a51b236c48867996548d116614650821caf13e35c3f89109d344598611622e417c588752ec1d433c491722846d94a0ea294a30bb1ae5589537c176418d71963445c8950bb37c4d88d0bb2cc508c939c33c4e8a113215e698e3067364364ab08308e588699a20d727cc909f0ee30c558972cc364871b610e36c5883797635c558d11922e4488a137c3646f92a10635c658c31927384f8e31162a44b9d6568568d70e339c35c951422a4648df1a22ec28cd31d636cb505d8ee27c4e8b112a2d43c89706892a2ccdf08f32437ce70d31be508579721922ac6190e1a234c850c326c114328ad1862ac688b932c27c569b236cbd0d318232c37caf1420ea21c718cf19236c6f8952b45986f92612a1d4698eb12e38cbd02f9be688518609761266f9ce0be38c508b90ea30c568bd1b65a97e061976278279960f62e85d9ce16a4c85690a1fc678690a52c42f8429362845c84f89924c27cc905d1924e84087117a2944e8b31b23ac658c919e488106578ad1762e4c11626b84085d0d2324368a117a2644e87719e3c8608d725411a608b51661e427cbb1361b4588eb10a30c5c94612639c268211162cc2ec1c8c32bc3c84090a12e568cf08a2c44a8a10c6324328bd2fc35cdb09d16227c5f8d721c6898a19e22c718bb1ce18a578931561845f8831ae324598a916a2c4134314af1ae26c5c8650ee14a1e8c915233c558b3304658bd0cf0a52cc478b512a2f4608931ae30cd30c11a633c528a108e26c5c8c91262b434cbd0d31ae2e86798a176738a3196428699b615a2fc5e8db0a334c588d737cb7))))
(br 108
(k 9 40 0x186628d515a2a44189917e17e6d87b0de2c4508cf0db2e44d8d109f1862fc4a8b916620c588bd15626c6887f37c2fc5b8d51be1dc629c61c63ac468970bd224398b919230c679ae0408ea548629c63ac389961c6428ce08d1362545290e18a6b8970ea3546d8b7186224508b919e0a335c568d508f0c92b46a96e15a1d45b97e15a354cb1a226ceb22cc92dcbf05e24c4781d09e1ac518db0d21f42b87596220c6882fcad21c4287717225c4a89f1aa2cc6285c9ae26c3142dcd71662345f8b115a2e44f8ab19e0891243a82b32c1f45c9a26f8548c51921ec3788311a1d44a8a10b726c6a8db156344e30b918a1be6d89f18623c658d12941566f8d518633c6d8eb2f49d05f9161166b8d505b9d632c6a86f17e30c6d8418bf1922844c89f11e3546d8cb15a6f86a8c917e234e31a21ae37c688bf19636cc5274679220a52744d8ab0e6254618d719e2243888713e2e4758db2d43246a8628b510a5f8771ae33c6189f1122ac5c8df30415a354658cf1b61362346b8ab17e23c658c318a284df192214670619d63246a8cf1062646b853136314378db1a213c9d12238ccd0e30e33246d86d0e61fc448cf17230c588ab12a37cc70d70bf1ae31c378751165b8871362541785893e284358c915630c5e8b919e2b4448db34c538e7)
(br 106
(k 9 39 0x1762e4628c30f62ac6889910a1745288b0d625c3f8790fa36c6484f13a24c5a8bd1422442bc5c8a10bd30c2f8499a62d46489d19e609c63346b8b113e22434c4d85297e35c7186187916a5987185a93a19c318d30e64987191a14236c6b8e327c244598e313e16cb90933440d26997614a2c45d8c91022a4134b90d727c4689b16614a6295e1c6156618db1062fc5d86d9a61b63685d9021562d85d9663085587b17626c4a86918a344cf09d0952ac508b11a61a230cb90b12cc38c5c8d71bc418cf2f4df14e15e658ad0d30d32ec448bd12e2b4468931961a6548548ad0be36c5f8a515e3c84f13a314588578bb1a62a45c85c8f61b64083a91a6f85d93e1b62a48b0df176488a719212a2fc3f8391ae2f44289d0622ac448611a62e4c108d0952ec4f8cb13a29c6499a1be5086b8ab344e709d1662c45285b0d227c628bd07a0cc668a10d61fc3986514e33cc704f8ab112738d70e72dc6386394227424c4f8a12f4284870b71ae668698b715626cc10bb18e618358791261b43d8af10e26c588d719a458b504912a39c698a91561e44e88b18e2ec618b719a5985d91e15e35c568d31863245985797621c5e85b88910e4a98a18a31c438c91262f45a88d166126124bb3442b45e89f086244508b10bd26c3d84e8b32dc2c45e8270a221c24c8b1bc274c30bd3341624598e162578b50a916e5d99629ceb)
(br 104
(k 9 27 0x15e27c438a111e32c458ad1222b4c91a635c23c9f17215a438710f614a6598e1ae46828cb71b6608990af14632cb10d72ac284bd14e718cd17e2ec448a90bb15e26c3246f0d21a6478648f62a4208d70c920c36c910891625b84493e16234c6b89b13227ce30b10f638c5a8db1f42f47199a0d638c588b71525c8368b90be3345b97e1722ec2dc1f8b535c5483497e1ae3987d15a26c6685d834c951462a43f2c42dc7f0950ce4c8339965584387195e2e45599e29c24c5f8c9136334398d70fe29c348b731cdf0b717a2943f88f1261e44e8cb1522442fc498529ae2ac5e863196608658c90e2294294510952acc708b15e4d8558932641cc5188513a0446589912246831cb72c432c5587f17a2244e8c70892c41acb90be668244c111e264c519e29ce70c11b66182a86f92a38c6787718e39c6289b15228438c8f0f61be4688b14a17e36c7188917612a6f89b10e294678c528c2fcc30e31b60b4548d313e31c618bb1561ac4695a0df2546283f11e1ac458c31ce31c438a51a415e2489b1063243888b15a2ec7185798e2745493204939cb309f3341424e8ad2d42fc4184196a2546285f0d626c468e317a2cc6f98229ceb)
(br 102
(k 8 28 0x811822642e49f0d62eccb12a35c2648f0c10d32a4ab0c51524884e94233c33ca30cb31c28c63992192618568c11762245c8c918658835c4e9822dc5c8c918e33c5897a738db1662fc52832cbd08336c568a510e2fc6388919210e31cb90d335c18e3c8d33142f4cf0cb1262f4618d718e2fcb30a116217c438b909f33c4a8ab13239c5f88d1863245e8d7196428970b303f962658bf152254508bd1722244c8e716e324678d7244df02dccf2645989f1960b32dc9316a2b42cc4c8b510e294b10739262ec588b3314324738cb11e21c498bb1b63785b8e70e233c468bd0fe1d44c8cb1764d85989f17e33c559860b724c7389517a32c5983e93e20c2ccc317e2649d3ac538e3)
(br 100
(k 9 27 0x31cb715a33c658b112a25c3e83e85b8c319e36cc708b2fc5d875304558428a134c142608ad16a2945e89111635ca90a3314539c62bc448990811421a44687914a2b4658a90cb33c28c830cb22412e628bb14a30c679361962847b05a9021bc5684d24c26c578bb14a0e6568831866d84488f2fc1e44e8af15a1a43a8d31765e8659ae0db18a2486d95a284498d70f228c9f0a11b61cc4d98e29cdf1b6579360845e8cf1421344f8bf31c3687b12e1e42b4638e317a22c3985113e2145b8db34c2bca919618e38c9108f24c23c7188913e3e8638af1361f44b8a92c44c8588e308f12a618b50b7224358549422645e8d3304538c539c2dc4d84d9a636c3d8af1862a4498bf1762f46286713232c3e8a714a2ac608d72cc2dc6d8d715e1ae6f8568e72642dc5497e15634c7188915e35c8b0d31b638c8f0c716e4685b9361322c46d8bb2cc2b45a8a317637c5b8e32e424c5e8af11624438cd70ad34c4688f0ca254598e73142c46b89909d2dc5a85a9662f45d8e332ceb)
(br 98
(k 8 28 0x2dc568a30ee214548cb0b61d44a897052926284658a915a07a4c8cf10a2e4c10b52c43385f8a113e2a45c8d711a1a45a8b119e17cd309f1ae2dc5a8b91865d9c6224488af07b17a34c6b86b94a2cc35c9913e0b25c85489933c35c5996a1865f85083c98634c5f9b61762e4b70db31c2544c8429b62e46589f1a612436cb518e589be19e5589b10606c5e9b635c588cf1262245285996a23c3886f9962bc718b90df28437c9f0b92ec468274db15e638ab0c71962ec5789f1ae6082b42e8b119e1b44d8db31c578d722ce70b70832bc5a87d17213614a254af0da0c4d715230c35cab15a28c1566b8c316a39c930b11365e86187725c2347391e1ae2ac8705094625c0f626cb724c5e9c61022c4168af0e22d4719661ce35c6f8b731c14a518a911221c5987712a2bc6b8c134c35c718b317a2bc63976758a7)
(br 96
(k 8 24 0x15a4592a5e8630f22a434cd70a92ec35c5d932186588639561a6498bf09d07f2c4638bf16a2ec3e9967385d95e1525c88d16626c678468b91b62cc4d8a90c730c26c5797a17e4c86d96228c5d8479a60772bc950a916a2f45c86312a17a23cc31762c46989939c1f45f8cb25c30c1dc8318e36c5f8b31762f4b709716a34c6189b33ce30509b62b45889d1961967389b0db2ac7182bcd717e1c42d8d303a2ac4d86911a1425289d1966785b9261c62bc7397a1ce2dc718871062ac5998619e39c5c8831961ce588e316635ca93ac538df)
(k 9 30 0x15a0ad22c6998e30c4d8b50aa1a64e8699562bc6b86b96e29cdf37cab18e23440897093224578b713e22c56837cb926438ca908b1f437cb31362ec6980f25086513a718a31162e4568bb13e26c528c71a62243e9861be34c5199e14230c224d306e1fc5788b12e2d46388113632c3e89f19e2e4d714e5e85c86f9962bc598bb1ae2045a8c71321865588919e1ae2d4529a62b45d09f0e330c34cd717e25c538b31a41425e8a905a2ac1c66f8310961ec3888b0da2ac4f8c30fe2a4568b51266988916631c678a725419613a618c71321f42e4af0bd10e6984292e0be3d8890e32d4164bb1462dc2e4b314a2a4348ad37c4f8d714e33c4d9620c72e4db0b71a618e518619be33c146699361be5984c9ae1a637c810df1c40fe6992e2fc7182dcdb14617a598df0e238c5d85d91a2bc32ccf17e5c85d85196e37c6590a18e33c910659be35ca913e1be17a6995a08512236c5d8950e22ac3e8a913226c5289f15e6f9621c64985d8d3152284388bf1be1845288911e1c637cb905d9a63b86993618e5885d8488926585193e1666b8db12e5a8568d30c626c7184917e2cc4e89719e2ec244a31ae1945b89f22c539ce0751161be6d9ce2fc13a6590e1b437cc70f61962a4448db18e678d70bf25439c970c7294698618619ce32c6b95a0a1294738b113e13a658619be16e1ce658d71c631c6991a1322dc6f91219e32c970639be3e86b86d95e39cad0c719e1cc3b8651b64585b85b94239c6787d13e2c46f92a5c86b8cb1ce498274e71c626c32ccf1b64184a88f13655833ca115a19e6589317e1b6738b728c33c7388b0ba2345d8589462bc5686f98e15a698718fa2cc28cdb0db1be1a6638af0872cc9912615a4f85586d94637c499721a64d81fc8717e25c498509be2442885689331c25cb913a2ec409965e8a706b93a13a2fccb16e26c5c88912625c274950df27c27cad15613a32cb10aa28c6d8a72d4eb)))))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 107
(k 8 28 0x458ba608db1562445b8970853a44c8b319219a33ccb02b1ce5284595e16e334338750fa2448d04c8e911a2244b87d1026d942192638609a608a1323b85711231c388d30f629c3997214e3345992618e2749b09d37c254468a338c32c648e713224cad07f19a5d85984e96e142638b50ca13a4489b182264568bb35430425ccf16a2b4638b9192172578990631666986397638cb10b714235464838c8b1562546387724c28ccf0a3304698608e32c45a8679ce6285f8158ca2844f87d19e25c294e914613e188890cf2e433c950b532c468bb0b7314d9)
(br 113
(k 7 19 0x1be5a8b71763646589f0931462a4608a513e3644c8b52f42544e8a53243e83a8b712a1566f89d16a16a6189714a324bf1a615a1265e8b90673244b87d1c22a46998e16a2f45189f1522845881993a1823884f926182468c70c12dccf2b44786516634c508b914a22c548b10a311a678c317621c5e87d18e1d4c5)
(br 109
(k 8 22 0x11a2dc2e4344a739c6f85689b19e588689020cf2c4a10af142364688712943a4930b71be3f86f90e1365584d8df2a437c9d04d95a344cd04799e294168431122a45587f1be6085392a1361d25c8b115227c3e8811822ec5589d1a6254668d910e648608b71be3a4b30c114a364588d118e1446f8e712a1a237cc90a52cc2749b0b113e29c4490a16e31c6f19e34cbf26c8d2b45186d14a0a249857956284328b30de14e4389908b39c29c739762c433c57922146698589821ce5484598e334bd)
(br 103
(k 8 24 0x738be096248a11161963c8810b93344987113628c32c32ce71c24f84f8e71522647092a13e162658bd1ec6384a8a914631c3d8931a62e45796e37c468528a734412cc50e109f32c5c8930f2294638b71be234518c523c29c658e116e3042fccd08d1c2318658c130c2fc688c11565a8c70c309d29c811be1c23045f91e16e1c24a98a0ee32cb90b90c6304b119c3442fca511a2044c8a9136136578cb1862dc478468308ee26cb90972c41acc73a417c6589f16e3446c8c31c22ac5f85b93a31c28c8f162334bb)
(br 101
(k 8 28 0x2dc4f8a709f31c708710bf2842b8c10f225c5185a9862bc468bb1a616a16e6c8c91c2204608c32b43846f0b518e498b30b313e2b44c8bf0fa1d45889714e1c4708a31422ec6099a1722c45a84f136324378a737c3645989f0ce2744d87b0b72ec204590a92542eca71a61766384f8a12c42b44a95e12a27c6f0a730c3643c8b116a1d4cd3549f0ba09c468b30a6154538c30d61ec34cc916e25c5c84e9822d4668538b31dc4c85383a9524a8a31222fc2a45c8a71362fc5b8cd2ec5683398e738698649162c434cd51be31c31c990b12cc12c6a9522e4284cd0953a437c7088729c1e4378e115226cbb0c72d4bd)
(br 95
(k 6 14 0xd11d238456874962162458599a619a4f8b512a0ab37c4a8539462b47497a17629c6185394631ce70d11762c46699214239cb70a315a39cd9)
(k 9 29 0x1be31c5f0df39c528a30bd0c517caf0e72dc19cb513a0ea324810c913a458648d11562e47489d16e28c528fe18e37c6992618e4c86484998e5887493e0be608c30c9364324cd254698e71922944483a9d22c43287d1162d4618c713e33456823856986408638c32842545696e15a2c4748a124c21c5e8af18222c4f8c31122142f4d30c537c668b51621821625794215a5b8648c51d23d8738d113e2c4668de18a638739322f9aa1762ac6f85d96e2c4698c30fa12a4f9c218e18e628910de0e437c649ce1ce5e8c106a95a254648e134c3547388d1923d8568e113e304810e11342844f9d217a30cb90d518a31c708a51d25b8648d528c11627c638e71be578a91d221c6a8c334428c5b93233439cd91ac1bc5d86f8d50f62d4bd1321642ecc70d12e4354930d52dc344579d216e6686f9821a24f84f8e736431c4986f95e3345b89513e364438e73243445586090224c739861be5482b4af17a2a4648991563645d895384770c50c53a4688428a10e23245b8d315a24cd50c716e2acb50d126431c30c6398a2a4698b91a227c5b8a31327383187393e668e123c2d45b8ab14a2744485782f8c93542dce10972045a86f9626284897212e6c8568c91a62f49f0bb0af17a2ecc916e34c5a8993a42dc5d89f1622ac5e8a31a62e44c9ce17a18e6f8a317639c748a534418a5b89f1ce2c4344bb146669361862dc3c8991222ec3a4d91721aa5e84a98e2c4608b50d53341d2428c7162364698bd27c354df0a31be12a6a8e905e902558d33443345e8d51622ec628df1867384f8851b22c45c89715e2f46f9c25386a8931a22ec25ce113a39c164d30d517a5785d9be102618204cd2dc2ec9516a0922d41acb70d93345788f1462ec29cd10be16e7386a962204698df27c3144a85b8a3334a50b11a66385a84696e23c4b8af12a2c45d8c73a40926a8e91562546089911216a668e116e16e6c8bb324b3))))))))
(br 115
(br 114
(k 8 25 0x55996122588bb0ad1c432ca513e28c304519a21463046f84f196244850e11a23145f93a1824a8569b614a2fc588e12841cc4192e162304a705298237c658608589264884996a0f65685193e31c7906918a15c428d10f228c750ad0b131c6d8e12cc36c628bf19a2ccbd0cb14a2bc5f86b1661d44d8b713a22c6d86930c2743187d11a27c428831462c4708d116e30c668658cd3046f8bd0b136c33cad264ab11e3142088d0c2196608d11c21865f85591611a438a109327c378910e21565885988f2bc314730c128c5e8db2a42dc2f4a31be16e688c508f14a6084e97e244498cd2e41ac5286596a2845e86398217e6185f8c12a43049f162334146608b3186538af18a2e4c9)
(br 111
(k 8 25 0x32c5d83f942294708a91b62fc4d85995619e36c6b10a1c25785c8b319e2949d12631c748548cb0a91245b8e91b65a85e8b91d22bc708db2b430c30cbd0b532c6d8af14a5885e8369a63a4750e927c34c618950e229c6789d10a36c5f8cb12627c438af22c32c5c84f9662fc3a8bd15a2ec638588bd25c36ca119e1d25298a14e3a4618cb18e224518c50ee6685d8b116624c538c50c536c3b89d0bd18a2e4670db25c2e4bf05495625c870e11ac1dc628db1fc36c8b0db2841525d93e334d5)
(br 105
(k 8 27 0x769662f43f8159821da618af07697a4b84596e354182769561da1325a8d516e25c4d8a932c5c82244f9962ac5b87f1361cc930bd1462e460889294192224a10c93043287d12e3b4548931d22d426cab0de1822a4cb15e6382942b4ed304658a31663544d8af1725395a3043b4a916e18c248cb0e61f424cc70c91ac558d70ed2cc2a48b0a93a43047489a2145a8d51723d8284bd1ae182538af0a727c3349b19615c5c85e96619a768398b91665a9760ea156768af11a29c438cb1761da5487d16e1824c87699224c9109b16628c5d84f1261ac2e4710c617a4587d10a1724b86494e0f65785e98e1d24f85696a15a5599e17a2dc528790de1a4418a711a3241ac7508931c23c5196621c2d4cb0b7196234528c12e435ca934428c6a8a71523444589f1921f45d8af0d52dc224710b71ac354851562442dcc312e31c499b616e2a4518b513629c4489915e2ac5d8751660de5c88d19e35ce3)
(k 9 30 0xcb09f2c45b8ad192162538b90b22d4628659223b416a3c8159622b4488af1ae324a90e92843c8a732c128d71222dc3986f096284348b50ca2bc448b910e6884b8ad30c3443c8c32f47199a1da344308a11262246789f1962ec4e8c31ae2a4708d51c6294a31162fc4a83a4a718617c548478a7146718618a921438c9d1261922ec578bd0220fc378b925428c7493e1325587198a1922dc4f94a15e5a8bf0a512e24c5d8bf146274448528ad2bc2b4ab18a17e2bc5b8791922a49f3842ec628350ca284358a713a21c768bd1fc14e718bf1422f45b8e90ee1944e8bb12e13a23cc30fe2ac669160ca114708791261fc288a70a717c5f8cd0872b42582c95630c30c3295209e1fc6683797658822cb12d42a4588b53243140f4cd0fe2fc768a512a4f99614e2fc4a8bd1c21bc5b8c9112284d503494e2fc1fcbb18a26427ce10832dc2b4c31466b85e8749ae28c5f8cb1723544c85196e08b3b4528bd152334538d52ac32c6a8c614217c9d0cd314d130438c2d4cb0cb2b4558468e32a4518c30a93b419c3097a1425286589114a28c5b8e90e330c5589f0ed2f432c95304116748ea0b22a42dca1083314568ed0a932c378748ad0922accf0ea274124a517a588438c313e08a2d47687d2c42c48d0ea122668a10c12f432c950c51465291217a2845593610e2941cc768751163048916233cd10670cd30c1846795a104578d117e15e5a8689521a22d87189317e294678d11441d2618932c420cc1324708284cd17a314708b12ecc718e4585d0da2d43785b1262546884f0e62dc658a30fa18e4e8ed12e264718a90e12bc3c8b917a27c6b8a72cc2dc5685699232c4687912e274688b3172264db))))
(br 113
(br 118
(k 7 27 0x37cdf284688db11a2d45f8cb0cb25c25c6f12629c598bb13227c518b71362b411a508b91622cc568bb16e6082fc5489116625c4e9722dc618d131c31ccf0b531415e6d8b90ea2b44d8a919e254518bf11e30c4f8b11f41be5e8b916a2ec688770fa234678c52ac1ccc90a10c52c4558a70ea224498a918e2545a8af136324d3)
(br 111
(k 8 25 0xc316a1364887111222c5188715e17a5485f8cb0f219c488371362645a95629c4089d16e33c2445f88919e31c5a95a17e30cb113e1424b8e908508533c5e899162284104c70af17c244631961c4469a21a22c4d306597a2bc4a8bb18617a4c8a716e17a308b31d2056394a10b714a2b4c70bd2a42bc9d16a5c85785c9522846785793624c2e4a712e224598508bb27c224549561424e8a516a6a8688bd05f2ac1b87913e31c5989b16232c52895142354d9)
(k 9 30 0x6a85796e2c45088514a29c5e89113227c518d71662fc6d8628b716a2fc5c89913a2f4c30a51862fc30c971562b46299613e21c1f87117e1cc4685194e2d4c93946781bcb905b90a284c30d52f4688729963144886199e234568a308517a33ce10930b53845387d0c52845c8a5196394bf0d115a2946d8a719617a2b4588e133c1d25a8cf1c22cc6d8cb14e284c3095354af0b709d29c518a918622cc93044484f8e50c525c196558bd18a5b87289714c2ac991121925385e8a50c929cb50c10b7324628e609d2dcd709d192254628e10c52d435c891b629c598c11dc324a10fa22c4193a1ac2c86703e1cc648bd18a3043a887142234658890991221d45b95a2ac6d8a716a5f8518b5344d90d11ca33c4c87297e22c4b8708e52746186184b99e17e7084f0c92a45186f1d2344b50e53144482d4912ac32c9b0b515e6a8d723c35c1b4d91b628c25c9917e3145a8728a10d73649b0e53a43946c99215e2dcc30af2e42b4e10af1aa2fc708e90f63145b8a119217a6198218215e5c8e11462fc394d71423244d86116a314730bf17a489760b72b41b4bd10a0b72b45182107e1ac598d913a29caf0b93142dc628b92943a4568bd35c172468bd2642bc6b9520d635c5e84f136264528b311e618528c513e3a43a8571b24b84c99e08d294628a915e2ec598d71862144b8811462746786593609f1f44c95a1826c9420cf2bc4e8c316e2e4d10469822b44d8a31723445b85b97a1366786d8832a4304bf3243044e86b0f62b44c8bb17a33c528bf18a36c5496a384c70d10b115e13c598529b25b8c71362e416a5b8a324c28c8909528410a6099e14a126518c91ae2ecc50af1b2344638651523145089b19e2ec9f0a516e2fc4485f176264478a915e6587089319212a5b82f972176628cf35435c518cb1aa14652956394d3)))
(br 111
(br 116
(k 0 0 0x0)
(br 107
(k 7 22 0x15634c5685e92e23c24caf0913842bcd509b2d44f85698628c5b89d0d3314638a504498a3446a8c71862b4c90c91c26585e9660ca08b324c71022bc478851ca3846886286514c3849d1aa13a5994209317a698b3196354cd0c50c527c5f8a71322f45984589b12627c628c317e0dc4196e344d9)
(br 103
(k 7 27 0x10a708db3345995a14e5583398e3541b65994a18e4b87b0c923c5183d97a1662b4bb0e1254458e50c92dc4e86496a1c219a384b31aa2545e88f2a43845e8c91a4334c30a91c2324558728be36ccb0cb1b630c6688b10a17a6986b1aa31cc50b318e334618419c22ac698c917632cb90c90922d4558a316e22c4c88d17a364d1)
(br 101
(k 8 23 0x2f4628891c227c488a9192166234b116a1c24a8628be0d22841d8b530c4d85f90e14230c294b115e2a4708b306297a418bb087324314770c92d46697216a688328508e12e4358a71b23245887513630c6d05c8a130c588a514e34c4984a9122cc3144d90612270862887364314cd0b11d42bc709a2408588628cd25c688631922fcdb0c5192384324b91660d2728d10e127c30c830b9244768248750be5a8394590ea5f84f8e129c224a507716a21cb11a64e8768c909d3145a83f8c9244708a719a34430c5f9b60cd2f4a90c51864f8448b92c4254648ed162394a50970ea34c4f8a516a3b4728a72cc8f09117a2e45a86915216a588db0a91123a8668a734412224875254618e52ac2c4508d10ed2744189f1b226c6d8e10892acc7)
(k 9 27 0x2bc0f26d8af1523944589117631c3d8bd2842f4b712a11e17a448d90822543289d1523346a87098e1764885e96e6884e84a95e2dc6d9061522f4578bb24c28c6396a3c8b516e1fc488bd1462a4638cd1a62644985b9b212c6d87114a394ab0db1562545b8578b71b62ec6c9421b6254b518e768668c90a12bc698911da25431c558ed2ec2f4651261567086a8c61a22ac3b93e1a64e86496a03b344b70a1192528588a11926c87086a8578b2648d11da2dcdb29c36c3844b99a3b463829cbd34431cc91ca2bcad0448932945e8810d62a45a8ab1b63b4568d90b70db294468a314e34c768d912e2f4cd0e131c729660e12bc2bc5e9aa1aa418548c21526c86a94612e6682accd2cc4889d16a1a6528458ee264354a10d131c2942f4ab18e334469da0bd3445396e17a17a518e10ce3946a8bb1da6497210e116518d30a62141b22f4b92ac364698a31561bcad0d3334528559522cc4d8559262dc15a5888917616e598728fe16e3b84a8b724ce10d3156294910bb08b19a498b71526485785792a02b22cbd16a1d46c8b719a34c639a215a2ac3389d09d25c364a916e2c4324a5166126698598d11b23b4af36cbf0a31922fc4289710e2d434c479261423b8ad1b22cc6686b08b2c414a5f8b336c11e528b327c2ec599363441b6598c91724084598e17e2945c88116634c9d0971b22c46889f13a24c648ed17e2ecb70449a6324408db0af26c3b89f0ca1e436ca11a21a4d53141b66a8c909f0f626c59840906184354c91760f6588b519a628d318e0b213a1d4a10ca2545a8bd0c62ec1ecb118e768648769024886d93219a3b4ad1561aa264428a90d913222c9d12e254488ab15a5f8588488bf2f4628d50d218a4183f8ed2b425ce50a13245d8b52e4c3)))))
(br 109
(k 9 43 0x1363445e8531761a4508170e20ec3a8933343f86295215e4e89109210c14a669461b42bccb05296e0cc7486a1da384c30bb2cc2ecb90af17c334ab0cd2244c82ace11da3a45d95a1c2648768af13a324708e91ae4f84b8670f23444788d1322dccf0cd3544589502eced0ed2dca11960d2344af0d128c32c9f1661da448ad1261422e4579d21424285c92a1d2234d70cd354648c33043046b88919e274128c917a2e4528651aa0dc4087510e25c6888b1c23b44a86316e26c6197e1822ac6786b0e92bc5e8d51ae324668b714a21c6189b1c26386b8910fe25c518af16230c68887136274768851c22dc5994e0cf19c5589f14225c4887913a22c5b80f4a718e25c508713a43a4bb0cb21c608c31a22fcd90769821426687516611a5b8990ed2f4304950cf29c384c708d0c13a4638cd19e2cc5e8c3314314b90749622ac5e87517230c668b710e2ccd5192344d304b8cf2847087094622c4c8a50e129c304d70b72543049f0d72ec568528a112e364af09b1c235c5e89519e304628a51cc314608ad14a6186b9521162dc6c8c71222ec6188f1ae3542bc5099a1aa2dc274d920c1fc6c9825c84d8d717230c5e8ad15e384b30871522e46c8e10e1294384a71ae196408468c10a726c912ace5)
(br 107
(k 9 29 0xbb2b4658348a522c4789f08b33c1265088111e22c590cb254488bf0c11964187d13a28c27c4b8a513a28c5a88d1221962b4639162fcc339432c9b15615a3a8d31122dc1464085095a304448729621425289b09124c27ccb0d32dc1d4bb0a516e678ab0a31824e8699a2708488d31762ac598990aa1b45a8c70d62943f8830bb0a1394468c732c2e4af13a28c5b9da14232c20cc116e2b45d8b11a221c7689b18e6285a8d318233c5c8ab1da2bc5f8c732426c5e8ab0fa33c628b511228c28ced16e3246c99a0851261265c86895e22c4d8a117a27c608cb394598c516e324d50328be2cc408b91222745184516a24c5681d89f0832f4678650e60bc2a881172254284b308b3242cc578b61a222c5692e19e5184693a2c4c111e19230c4b89f0c91bc5c84f9961945186186191a508468b124c3b4950ed0ea284ad31c5f8649560fe274598cb15e2d46786b11a2545f88f1565b85a8c30af214638578932b45588d17e2dc518b90b72542c4c134c24c2347f354e9)
(br 105
(k 9 28 0x558c70c7254588bb0af1263644a8a93544c84c82495a4585f8a727c18e6a89517629c750cf244234b70d511e31c6096a1821aa2d4b10ea2546c8d10d129c850bf071354588831361d4c507d32c2a4304c51762846899a668d10da1e46187514622c32cc51aa2646c84f96a2242c4a1156142364b70b72543548f0a117e1e44799e529d22f4648b30b30cd16e528c31822fc2b47b0af2242fc8d09f16e2fc970cb21424cd50b71424a8659b208927c568d11762040f8851261ac3487b0952fc6484d99a1bc5885695e1265b97a15a29c5b8b317e1124b8791763244f8598a12943345b86718627c8733ce109f04d9124787107e2ec1788d12222c2ec7b1821825585a9962843f86098a11a2bcb30ab18a2cc5089916224c4a8c321c364bf0d917e2f4508bb13630ccf0d911619e498a11863345186695e15a5d89518a182598bf29c2b4658c510e2cc608ab1621b2468589362bc2cc5f8cf2a4368678ad1063144989f15e5e92e1822c43a41accb31432dd105e264558cf16a3641fc890e914c32c8f0c52bc1e4bd0cb2cc4a8658ab26c6194a0b62f43d85693621c5a85f1560fa608b114a1d22b4cb0cb22cc73b43a46c8750f62845b88f16a2fc518c71963044385499a16e4a86c98a1fc448c317a344648b315e5c8e5)
(br 103
(k 9 26 0xe6192578c118a30c3248d0c931c26c871623545b84d91e1165586195a3342a41ecc31563345b9664e8cb16e2a43581f19a18c4f8bb10623c648c50cb30c30c9b1625f9ca2e4448a706c9aa124364ad0c617c5888511e09225c2f9820be438a516e12e1b25385092630ccd0b10ee1144a86310e19c618b914e2ccbf05289225c668b71865d85b93615e1e4154d912a27c468c511e418d13842940fa5f9ca2b45d87307f3342fc6693619c344c914e1ca26c950bf2a43946696e31c11650850982618618b308120c5884d1263245b89518222426c9717629caf0cd12a24c324bb1822946a8692e4284688bb0be3245c8b113e29ccb3a41960d25f9ca354394d118a2bc478a505a2c4518cd13e214398b918e29cb50c314a3344d8b71a22345f8b9166314478cb1aa21c5a8c72f42cc5f86a9261cc354ab0c11b23282193e3a41e4608ab12e168568951d22845f8f60d92e48b0e112e5d87098a2f42ec7294a05a324708c51d22f4830ad17e25c4e94e049364558659162f44f8c51765a8559461ca4d8729860b924c6c8e131ced)
(br 101
(k 9 27 0x16e6684e95216a2fcd50bb2bc4b869096344354a50ee0fa6c88f1462cc1f4ab09b264364c51820d22d42649716628c608cd0831442047709d1663048d0ae2bc1244a8cd2ac2cc4b8b52f418cbf05117e07c3594a618538c304f2ac2b8bf15e22c2bcb30be10e5086192217e6084991e11a628bd324e511227c3644b8529662a4558d50cd1e43e8d102f9b24f827cc519c27c688af1fc364951922fc334930632f41823644919a2bc3489917e2a42f87f2ec274870cd23c2ec3c96e7085382b96e2cc2cc7f03c99a2f46293e14a3b84f9362bc2cca109714a488668b50ec394bf1761b2204a90d92e42bc6c92a08d08d1fc579ca17c5e89f18a2fcab0970c50b3394cd0c62e47085497e284648a70b72d4750b908d08a17c688c51762bccd12a1322945d8d112a2a4419ca06a1a24b93616e5a8728da284648e12744485c84c96e2a45d89515612c5984895e1325088b0a91fc538b5112384c70c515622c7089715e2ec3f8a716a224688b3186479d209d2fc4688b1422b4598b91923444386f14e3145e8bb182294668d52c42443a4b912a1b2418710d228c6286c84f982708708529b2448384d91ca28c4f0b3264384ad0910c514a2dce12ec384930811ca458b10a51722cc58889182508708709b2304728991fc1063844889b12e2cc4f9b22f44085c9822c43e88f126394629560d9274638551162c4528931762844f8b7136394bf0b10bf09225c2f8ad364628932d42d4528b11562e425ca1166254629aa30ced)
(br 99
(k 8 22 0xab35429cc912a2dc3243245c946334d10c91fc3449b0d12cc344c3394548b512e5789f1622743785315618a5f87513224c488b916e17e314588b916e2cc6185c9327286a92e1aa2644685b0d62ac258b7166156628bb33430c9516a16219a5b8a70b210a618ab16a1620aa458588b63045595e11a5682c4a12e4c93a41727485c8339d22c45499a3445d84592e1264e849986304488950d51ca3446c95e17e568bd0911261826c8e52ac1564996a768e1)
(br 97
(k 8 23 0x204648d116614e608688ca1a43349917a1a25682fcd917a5c8628911662ac398870d22945d8c91a20f6518b9274e51622846a86c8e51a20ac5d82bce51b24b8b10d92ac4684b93e1ca4c85b8be2f41ecb311215a3345e8b9304334728c1274254608cd13229c689aa7085b8cd17226c338bb1a2478648729560ca608e1162538c51121f44889f0a51dc3289b0ea2c4d91422a43642ace51422b86c92e192384b50a52dc11a728d92cc27cd50e52fc479d219a28c728d114a354152274d51a2174488b71d2384198950ee2b45e9422c4408729722aced)
(br 118
(k 8 22 0x11610e608e111e3945e8a313a2941147485f05612c7289f12626ccd18a0e13045a89b0d928c324348f60a1304cd0a10ee24c9d04d9b23349f2ec344538728cd11a2546c9461725a8bb1522844d86085a99a3644a9d21a2364a50d91d22d4108c11560dc358a51a22cc2e49518a6a95e142304b31d2668790c626c688a30de24c6a8ab1322545a8d9224588708249821b2648d11aa0c44087917229c5a8a32b415e608629d22244b8951722b44d8a315621c5e8e51b22c44c92213614a6888f18a234394d50d127c4989d14e2cc2445e8539b22a4688c5334344950cd0cd364b10e519a19a6c8b31362c4870669a24c8ad0af0a92f4629c21aa0b1136509b23845d8e918a116568d112a6496e0af35415e274e916a2e420cd515221c4f8c90932dccd0a12642744b8810fe19c518b90b71721a4d511a2d4449b211629c5a83504e224508b11763142b8810f6254418e92b4bf)
(k 9 27 0xc11b22f40749f10228c6a8608d92cc2cca50b31f4334830d52ac2ec870c529c334b70ad2643348f0bb2a4304c90bb1823386093a19a3649b0c11b25c85492a284334d106093e2ac668851b226c628bd12e274528b105a9261726c8a518229c3d8c93543545c9061a21aa5c8951363144f85c9562d4528bd1421a21a25189f1822f46288b324bb07097e182649660e1304910810c52e4588cd0e618a5f8a91b20632a44d824c2b2e4608ab15e21c538bb3542c49d0b12345984189b0bb284468b319a6896e1aa3244a8d11b21fc528a119a4c9ca19225c668af06f2b41bc631422642f4e114a192354608d929c2746086695e4484789b14e3845793e19a3943c86687d26c5a8689621b24e86c95e2ec344990a51722bc8d0bd1ac5085294e3846496e0a50a51e44e99a2d4334d515a0d92dcc50b7284394a70b73243346298238416e12c6a86f112274518bb12e20c5a99a478608c508d18a668e51aa364af2cc3644c8b10f6224478a110a2bc358c11923845692216e344a90af1462244f8b11522845e8ad14a2e4338971762740dc2d8e1112314598728fe6a8d11321262cc2588917a26c7287b15225c6886294a14a3388309d2642f4b71aa2e4cd2fc29c2dce5182344488e1254e9))))))))))))),
(br 118
(br 114
(k 7 21 0x528d70912ac5b8af17e27c538658cf17e23c538bd364518e10ab3142acc70bd142364b10d51be35c3d8c525c2bc27467897132508e12ec3544d8af18a1426f89d18e35c4889915a2ccb90b1132668598449962f44b8b914229c5a85599e1c25d8a319a608508509ae3344188d16e14a658d93443345486b97229c598df0c71ec5f88914a14a658ab16a33cc30d51b21426f8669661bc4e8bb12a3146888b19e30cc9)
(br 108
(k 8 25 0xe91a22c4244b71162046784d8bf1a6204870ab1dc284930c127c244439320ee27c5591e0aa22c639521a62c44a8ad2f434c9d08b10e26ca709f13625cd506096e0cc3687713a29c4a8d315616e33c698b30ae1b45589521cc908b28c29c5f8cb1362ac4a85d1922ec5496a18211a5586912e2f44e8cb0bd18e448a909b2dc3049f0831dc224410bb24c588d50a12d422c4e89311a6894a13637c678cb16612a4f8890aa14a2d44a95628c2acbd08d304689720670ae598ab1021dc4b8a317229c2b4bb08f26c5888914224c5a9c207914e24c3696e31c598811722fc2cca104a18e468a913a3245a8e1176668e7)
(br 105
(k 8 30 0x3a45985d0ea35c6389b10e36c5187d12a1945389f0c717635c518a7132244549621964485291e14239c4499e1424b87715e11e2446f86b14612c3083d9961964f8548a319635c3b9362bc588db2f42f4658a12ac27c7489917e254468e715e25c538290c62cc6788f14230c3a8da14a2fc448cf14e26c2a4950ee1125784c9565a832cb11ce26c3a8b30b233c3989711a1fc4787b142718568970ad37c328b51c62c4559920f615e7486d16635c738409462d47199a17a32c5789717e1a4538b30cb162488c91c628c1625289116a3a43d95a2a42b4cf31429c0c4c91b633c11e2cc972f428cb50ad31c6584194a11e25c1a97619623c6295607b2845a8cd1564d8158a72641fc5591a37c32cb102b1ce2f49f09b3a4c1)
(k 9 32 0x5898624c7486715a2d46d8b314a12a5c8748951ec2a49f0bd35c4c85a8d71b63a4770db0b52f4890cb26c5386196e25c24c4c8a515a1b4358b71663a45897e1221dc448d715a2fc6d88b20c2846b8b916a2dcc509510e2fc5c89f12e20c588c535416a25c6a9260a4618ad07b274748369762e4c937c6888d0af1420a12bcdb14a154588649ce192478649122f4518b90e70e72ac5c8ad14a3a4d10bd26c05b23c5188b39c57889136344cb0519ce2ac4b8c50ae2cc5a8c91d24f86485f13e0b4448b308a2a42e8b50660e45c8509b62c4d50648a528422cb514e19639865956192548bb16e18c27cc511a28c6a99e37cc11462342c8551227388f1361465b8bd0ad25c5a8bf11229c498528bf2cc5c8c31161966f824ce72c42c4d5060962558618a92542bc598c335c28c28cbf1522e4618a71ae2b4d10c133c2c422cb91aa30c478810aa1f44389717e2a45b8cf15a304e909d1a22a4568971d238c539766383145c8b1132608a914627c5b89b1ae19c438b50c12b42ec8f14a274304cf1863245f87714229c4a9c208a27c408a30622242cc6d8328832bc2b02b29c35c8f0c13442e4c70da1463446d8f6294354608db234172738e20f6304a11621b623c5b86d0c2284589262d413e6088113a6485997e15e4c86d8c118a284528731a21b45f8c71662d4bb06b1a22847906a8df2847388f17a29c5d8a309d18e2a4489621425f8d130c1261ecaf16e142204b314a1546486b1760c72bc9d0c71e45a85d8e23042ec4992e314488d117a7486888f0db1d2448bf0b71ec6186290e16e538b50da2844a8a53841a21e4b71662fc6f8c114235c37c3b88d36c5d93638ccd))))
(br 116
(br 114
(k 8 22 0x12e578b30c72e4568a71462f4528751d60452a4668b918e2ccbf16219e13618c4f97e2c45c8bb08b0fe6385493a14a5694214a298b70c23aca91c63544f88b1722b4588c71765598e668a238c5e8d51d61aa4d8a30da15e678a70cd29422c6696619e56855962468658c71762942486b06b19e21c328752cc2cc7b08d1a45c8b112a2acc90911963ac548b116e26c598b913e5a85f8cf18e192538a9304214174cb02b2bc2f8a30af25c5f8c708733c4f84f9821d4568bd30c30c13cab1d61d63c8588c31b42e4a909b1f4488558f61863ac8b0af2d42346599a2644f85b8c91fc608ad0c11925385397e62821cc31762a42a4cb0e62745187d0b626c2849f16224c668b718a23cd10c31562444d89912e24c588b917a2b4608d5146284d9)
(br 108
(k 8 28 0x2eceb132224468db1725e85e96e1d43e85b99614a5984690e17a4e86592216e3f85b9622a42f48f1420c62c44e86514614c498690d62846888709730c5e89b11613a174b30a314a2d4890430c22545e9826b81e4b71a625c3e88d10a254538491dc114688d30c20640f8b911630c1b8c110a2345889312a25cab0a508d2e4234599d6264698659561d4328658fa11a448d11526286295a39c2c4338c115a3147389131c2e4618eb13e1bc7386513a284274b50c31ce368550c323423cbd08b24c488a916231cd507909f2942dcab11e1c44a86f12616e4c8ad0ba2f4508b511a3545d8e708d31ccd)
(br 102
(k 8 30 0xb72bc4784f0ee26c3583d06a2442bc9518234c529761124687596a32c1dca904a9765686093e1763d82a4612e42c85d8da0972244d8b72cc1965b8e717e2945e8bb1c22b4d10bd13212e648a50ce35434cbf0bb1365b85293e0c25c8b333c0fa2fcaf1c225c6798e38c2dc2b4428de1046385b94a1fc578c10fa35423c4d95216e1f4a306715231c3487d176284cb0b711e26c5986f12e214738a119221c6b0b91964c8e10e7344718d327432c368c116a384448e30b516e59832cc70af2cc7191e16e24c16cc1174698338d313a2249905b9965282b9723acc5)
(br 96
(k 8 22 0x15e38c3aca70fa36c4a8551722ac5286d8bd25c314b10e12ec3149b0d6274a714a27c7587f0a73442083f916134548af07a30c3ac5f16214a468b933c07f3149315a13e428a115e18a6d97e1422d4628c31022c43d8ab1c26985187f18a2fc2fcd11922f43248b0c921c2bc9f16218a5589d08714a699ce1a214a17c9f12e13e578a31662342cc950a726c26cb10a52743ac811721ce344d308936c5f9ae0912bc6d8a311a1a46789d152314698ab0cf2e42b4e707f0c63e84993e07f3145697e384c7)
(k 9 29 0x30c598cb1ae758759aa2b4354bb08b2c44a8b718a1421767387392a2c46b86797e32c5b8528e715a6885d8d10d1214970cf1ce4f86a8cb172628678a1196314890cf36cd304998a10a4f8d516617e558489ce1aa388cf16e116234698d51222e44a8d716e2fcb10a130c4b8458e71a61025095a638638ad11a3446a87b14a1f44c89b0c71aa758c519e64832ceb10a3546284916e21c7389704b916314558891aa35c6498e18a688a51a64e85b9c21a631436ceb0b133c4b8bf1a21a62dc9d0cf18a27c2a88713a2dc6994a39c31cbb1c63846a9461ce32c4e8678cb17e4686b0d322c196639261d66886a89d1ce5887392e19e2ec378770821fc4b8930853aca51b611a2942e89710e28c4996e1a63acc50b71aa0846d89715a39c499321d62fc4b9361727185b9c235ca90548509963143188131c4b89917e1b65689319e0b131c6d8cf35c31ca70cf2ec35cb309d16e36c6286d19e29c5d99218e35c9f0c50be31c17c9d1422fc1bc470ba1425886293e1426783d8da1a64887597624cd50d515a1942347398a264658c319e2a45d91608d31c619c6384af0eb07d32c5b87910e2ec2e4d30ca39c3244687d1c2194c70e707e3ac6993a16e126638e73142343e8951743ac638db2b42b46b95215a618508e71a63846d93e11a0a72845c8b1122458d3192274d505088914e36c7089d12224c6198e25caf0c715e3542a895136264688b114a28ce30e31ce21c598991b63545d8210ce0dc4d8551a23244b8a314a2747f2d425c8b13a2842a8651b62945f8ad0db2bc4a8b108d354eb0b91a22fc5289d12a2ec008e31c23c8459961462bc4c8d111638c708cb17642826ceb1aa2bc5d95213e344ab1921d6628b51ce23c448b71ae30cbd)))))
(br 114
(br 117
(k 0 0 0x0)
(br 108
(k 7 23 0xd52e44c89f0a32f42d4e30a32744686b92a29c438ad18a2ac3545e8c10e224cdb0bf1566486b91e18a36c5a8d51162fc6b99619627cb31a21463146d8ab1362745a85f97a1725688f10e29c588d11325b81fccb0a51725182f91a0ce1fcab17a17a27cc10b33442e49730c35c32cb5182214558991922846d8ad162678e7)
(br 106
(k 8 23 0x558609b633c4a8bb0a129c578bd09327c2846d95a0d24588f0a11561424196206f2bc5a9a21c629ccd0db1762945689119e344578cd2643445a9c2126254678a50c62ec5e89f19a29c4b97e1c229c6f86094236c384bd14a3441cccb0ab13e2944b8992541cc658a217a4e86595a1b62fcb519a15a2f4e319e448608b11a22f4708950ab38c6389f2dc32c558e11a235c1ac4d96a0ea2bc5e813284304679121ae4586b93e1a238c7095a548ee18c6f8510ab2bc384a11c60ec2d4719121d4384711221ae5486f8fe17637cc10a117e24c9f08b1764d85d9a23341fcdb04f8b11c62545687f24c668db2dc384bd2e42bc4a8e31762e4224ab10627c6384f97e334c9)
(br 102
(k 7 22 0x16236c5e8e117e1c2548708c313e2cc3e8a71b430c9909933c1665b8f62846b88914a1ae142688e715633c5f8e109b3142642d8932e4549821dc21c618e70e61c2508af14e264498d72b44e8f60f2598d10de1c42a8c714a36c508bd07d26c4c86392635c29cc10bd23c20c2787718636c6d099314cb0930c139c6789915e1dc3789d172648e3)
(br 104
(k 7 19 0xe11322d4196548a318222c509ce1964a87095a2242b4d70e115e24cb92bc4989b1523143a87f142136678c71ce19e6b8b51665886f89f15a234a70c10a132c4589d146384a50e70ea2cc658a911a2d4b705297231c6789d0d62cc4a8418b732c628599c2106579861961864e85317219e638618d62ccc9)
(br 100
(k 7 18 0x628e112638c4689506297630c3c84a8a52d4284bf0ae2a4458af32c6392a7097237c628a919e1ec588870cf0722f46299613a5385c8c70ee1ec6f8af152618e328c38422c7094638c9f05c9461ec5388f1c62d4970cb0b5164318451622546386513e2e47088b12e5584386598631c5e8bf1622e44f8971565986185d8bd29c268b11522fc708618491522849f0bd2d423cab19e37cc1)
(k 9 34 0x5496e17e1225985f8b32d41dcb937c37c6d0c328c274ad0df2ec04937c41875384890ab2941865c8a914a4585691a15a5389b0489ce3844289f1061fc4b8ab36c0b917a5f8ab37cb10599862147386195a20c468951c22243f87b0c328c254af14e2945888f1364c86f8a315a50837cbb1c21666184496a22c4a8db04e9c25c86f8fe17a4d85796214a01a5c91e11e4686f86f94622c3888314e36c2b42e4a31be6186f8ad2bc28c9511a1623f88f1364c86f93e6b811e4d9c213e738b317a284568871c61ce3f8a71be13e25c598bb1461843589b11e3846f9ae13e2ec4d8b11662ac5c83705620c5287f14e284718d72fc37c5e8db1563845885f14e1b4568bf10e39cb530429c418e308335c4589b0631ae294589721825f8304e316222c5d8a72847098e1ce2846387097a2b43b86d0c30be15a7086d0fe2244a93a142438709622d4548274831b639c5886d176384b905e9721dcaf0bb23c16e6095609d3845b8c70db2f47388f2342145088718623c5f8ad38cc50b539c4685d06e2ac1c9521bc518c70e72942d4710aa1cc5385598a22439cdb0e71b42a48f1c6156264af0c32f41dc6388b1262dc5e97e0e72cc5586196a1ce528398b72742b41f0a936c2dcbd0b723c2b46d18a14a2f4c72442bc528bf17a36c2fce70fe3e85f88d0de1fc2a82b0da1225b8e31b62bc638a31163145e8a61222a45e93616a5d85a8e718a224388a517a12c1587d1461fc4d8db21c2642b4a517e36c5794214a28c4786510630c6d8ab35c30c2347f16a37c5d8a714a31c4d8528db35c2acbf304cb0c315e39c264ad0e71862942c86f16e5a8bb09b2842a45d0993142848d0af36c264970a521c36c890b71865f85491e1b62b45596235c36c6287b0e22c44488715a35c618df304cf)))))))
(br 112
(br 109
(k 6 19 0x5990a334b719232c488d911625c29c5095e19634c4393a234214598b711632c33cc90672945888d2b42b4548cf2fc618698d92f43345b98a16212e628cb1a630c538e328c5c8d7)
(br 104
(k 7 21 0x10e2545a88d14a35c3a8e31861c6668669320ad19a4e87532c23c4e9760da5f85a8d71622ec1488d08e1d4618e314a498659662e412a1d4238d705a20c5c8c91426f8b311a294668e32241265f8e319630c598a511a6a832c5c8c909a26cdf33c738c5)
(br 88
(k 7 23 0x3546985796e2b46688d11e1ec5c86c885182334238af16e3ac5487914a678698af1c64386c92619a364ab0ab0d933c578eb07a2d4bb0ad0ee3645c8b312a6181b4d51d6304558931862bc5d8c51725f83b84a9b229c578b513a2844387b1263145c8d51566b82d8af18a21c5389b1662345c8a139cb917a3ac3d8b31362ec1a86d0e22d45487915e28c528a113a364668d316e27cdf)
(br 98
(k 7 23 0x538b91aa25c5a8a51ce38c32c8b17a1e4678ad15e1ec5b89b0b70b72bc678bd13a354328c90fa75824caf13e33c4b8e70ba1025686789f2943e98212a27c648e30f21ec679660cb3047587d172324528b70d92f4bb0bb0d216c4b8af1920ac3c8630d61dc538a117a194bf10e0449d630c4d8a52dc568a10bf28c658af1b238ccd)
(k 9 28 0x2f41e4b71aa26c2f4bf1d61965084a9021665786a8c11d632cb91dc6588b0be1bc268d511a1be4083893e0e23c84f94a15e2e4659061be5b99e12a2f4c30c12f45b89515a1cc2f8c31d64486795e0c44c8811ce2349116a0b717e0942fc9713633c6a8a53042bc509a62ac30c698d51dce306996633c254df15a2d48708b17a648568a11862bc4783597e38c224951962d4cd0cf08b1b4648b914234c5a89535c0ea608d71aa518618d712222c3046b8b51164f85d0da264448a914237c5c85e9560cb2ccad19214220c3549f19235ccf0ab15a354618cf334739b219637c348a909539c428b916e33c4386697e17e578d70488bf3046c9c618233c5f8671be39c6b9361be3346b8b919e30c5a8e7324930338df15613e6a8990ee39ccb12e2bc254b90a92b42acd70d726c28430cad1962e44f8658d91566486f33c19e568d70f27186b85a8cb1c66c8df1aa334a30951962b4678a517239cb31a64e84a8b70cb27c6789713a24c5e8b90b919215a5e85c97e2d46b8cb0f62842d49f0792ccdf09f30c25c1864a9aa37c678af0952b4274cb0af1eccd0d31aa7183c8b517e2f4418c315e2e4eb04a96e2b46a9461ae37c568b910628c4c89316a38cd90a5196354718b71ae30c648a339ca70af1b234c6b8df1261e46084499232c1825f8d71463644d97217238c5e8791d6324a70ad1ae324498b930c34c6b8971c628c388c119a30c3049b2dc364528cb13a29c649661c62f4538771661566f88d39c35c4b86c88515e568df077126528cb06706f1b4b70cb1362b45b8d72a4598e733cbb)))))
(br 108
(k 9 34 0x1d635c438b11c61c6378750b71fc4f8bf1723445e8c711e2844684b8429c63446388711e29cad0c725416e629861d630c7183711221c6b8a518e658528d71962c4128b90bd2fc3445893215661832cb11863e83b8d61725386b8c324c38c5c86b284628638bf0ea32c4c9b66f84c8eb33c7915228c6a85b8d70eb28c3aca515a1ae6285186d96e328758b614a1742186118e2f4629121d6314930629d6418a10b730c2dc6f1a21862b48f0c72544384296612a65832ceb18a25c6d9aa2a43686b8b712e2846186895614a568bf0cb2e424c6889513c36ca70db2642acbd0b9132679be0a11d6568971022143b86b98a32c548db12a354e319c1d6678bf0eb314558d712221c36c284598b130c4c8a510629c568ab1ae0ae1bc288ab2f44d8d10d521c679be2ec6691614a29c31cad0322ac5d8cb15212e196758871764583c8eb2643aca30d70db37ccd14230c1e4568bd0fa13c588bb18e28c548c31be5b85b96633c6a9920648bf2dc2287110e27c5c8cf18632c6d8f25a87589b10625459875996354618c90de13c4b8a11561ac568bd10e36c5186b8c918612c6d89b16232c32cab15a33c2c4659726f81dceb0c332c4a8d510627c5586f172324278bd19e36c438a933426c648c50ea254508ab15a37c538db11a354e30cd10e6885b8bd166314618eb13e2e4508cf12e35c6d8871a25a93a0b52dc38cbf0bf29c4c895166314478331a22ec6588b1ae33c6188913e2e4558df304196528810e22546b86f1a22c4344b506616e648609422ac618bd1162e4678ad1b6698e7)
(br 106
(k 9 37 0x452bc448c5132134528c916a0c41786d11a0ac2f8830aa1a6548648910c51d46d8551361b65998208a5086d9261824e84a97a1921a6578c518626c5e8a10aa24c8f38c6783313e3346b8bf18e22c5882acbf1ae20c718910ee17e4986d93e1765986894e1b64d8370822f45a8a90871ae2ec6388b0721f4688db14e2545c82e4449424f8bf19c36c2d49b18635c9d08513a2c45f8931c652829c9b0d724cc90b10bd254204bb1c62743b8931ae2cc50850986324548c50a11c62c49f08510e24c4f96a5782c46d90a1765787508738c3e85890217a4888319226c2e4a714a6985d8d3156678398b510225c6b8871222f4338339422a4cd37c5686f85788b2ec1be398559322a4314b91061844f9822dc4d8a119223436c4a86097a22c528a911e29c679a61a608a6d8b11562a46b8a11923146890a0bb3046d1961be2c45f8d710e0dc6587716e3244686d12a2745d84a9a65983f95a1322e4588a118225c5d8c911a669ce13a2ec508ad0409926282749f1ec19c5789d0bc31cb504109d324570c9166368568c93442746b90a1765e86b95219218a6b98215235c5d92e18a698698c91122444984f97a166688d60ce15e358bd13a35c6f04e976324a50c90ea25c6b87393e124638a120c18a344578830d21ec5d1ae2cc479161221522ccbb13e324688c108531424cbd15a17a6992a1662ec5a89d1ae4c84f8bb0b32545e8591060e44489918a538658a917a214638af0da37c3d8950890ba628a50a92ec508ad0ad26427cb51a6588638d310a25c3d89914e0d65d98613e0ce598bd17630c5884f9820c4368ad334eb)
(br 104
(k 9 31 0xa115e16e2d4d30d724c2b47b1962342dc679820512dc6b92a1a635cc50d30ad31c6b8511b633c870b50b53049b0a12f432cab38c4c8cd17e2ec458a90508cd16a658c70b535c5185796e22c428910e216e5c8659522b4284bb0cb15e5f83f91e13e5383e8cd0e32d44588f16e1964d8330ab2a45f85f98e2e42e4a72c4639ae12c518cb1522843588f09e38c3d89114e0b44287d13a2d44f87124c23cc503992a1c4568851022e4718a305a2444e88714e314990498af2ac5a87119623c258bf0952e45386b8a72842247199a5e84e8891721f42086317e27c3685c98e2a4c90b70e62b4db0c910621c5e89911e2ec5c88b1563144d99e6f86985b94a2e46d8b310e32c4d85b9561a65a88b13a24c2fc2fc9307532c6b8a7076116308a307f152214698b51464f85293a0fa5e86330434c488a90cb2fc5189d0c620421cb3192638498548ea2749909d1162dcb10991962f45389d1622e4438c7334304368b510a26c5e8b311a31c4798a33ce70db30c0472545f8b52f46485a93617a49824c4f8ab0be4a8e32bc2d42bc952b417a4a9321762548d0bf17a668338fe30c2f4a50a510a4785184d0f23044e87f12617c4d8cd39c2bc678e719a628648719be33c5d98e15e1722fcbd1263146388f1863341d45f8911467386f0bf294304d30c312a7184791a538608a72cceb)
(br 102
(k 8 26 0x24c6385d10a26c5e85e986156588bb0b133c2a4950c516234c5b8951762f44793225c13a658670f24885894e16e11e568a917a31c588853242745e8cf1622ec6297212614e4f88717a14e508698d6174558d718a17a5d982738db1662fc528890508a536c738c50a128c6183398e1565e8d707b0c52e4528c71ae6583c86d18e18a338a311234c8f0bd18a5f86d92e1561966d8c912e2b42245e8c319c128d71324980b23c8b918a4285299623c618bd14e2fc6b9666f832cb713e2e46d85392a1b65585b94a12a5685391e19e4c82549d1b6184478c91123f84e87928435c408b113629c3284b14a2e43698a14e61832c538a51ae36cb72cc27c408cf1762946d8c50952b44c86d18610a3246b8a714223cb315439c6597a14e27c4a8b3142144658e705b92623cc51321265e85d30429c5b8631862cc448c911e2b45d97e758e3)
(br 100
(k 9 31 0xc70c706533c6d8ad0fa2c42d8cb0da2fc294508cb29c2d4c3176608b91ae1bc4f8428639426985198a7188b15e264314508710bd0bd314cb1862b45886190214a5d84093613a15c25cc51961ec1c9b61b6274a705298a14a6b84d16a0cc508c30e225c6d8a727c25c2249d2dc21c314db1a62944d89316e2eccf0630892f44184798a2d44b82c93e1b4568a116e33cb90970792945c97e1ae30c5684f0ea10e6d89b16e33cc737c1a65e8b712a30c5a8a70d332c2d49b0e316c4c88b1b61a619e5688d07e17c298950a923c4f8db1162445b98e24c1b4498a90ad31c32c4d16e17431c950c727c5a89930431c698271021e44a8371160444d86f0aa32c4c87195a2d46d90a0549166096214e0ea638c12bc29cbf0cf11e2bc5f8650d220c5889f142294518932e4629ce1965598e2bc3182b0ae1444a86b17a1ec31cd311e2c46287114e27c5c8910ca2dc6587d1562245f8a51763046b9660d71b62bcad1be1a6478890df2fc4885f89615a4686f06b264518b70b71b64e82b4d718e3045f9c62ec36c5b96616e37c4487d11e24c27cd716a28c4c85e9562ecb909308b2bc4a88d08d38c5e8a91562cc7398a17e116738bd1be2bc6b9961ce34c254db1721bc5b8810f62246b86b8e228c4785b9c61b65a87197e264598bb25ceb)
(br 98
(k 8 28 0x2b42fcc113228c5889d15214c5d8d71865086086097e498548ee1365a87d1661864286086093a5c9c60d719c698972f4488af32c832cc5c85d12a27c4985b0ca25c448d317e2ec528c71ae1ae34c34c5c98625c5f83d8960f6488698b11965984c92612e438699765e832cb31ae5a8588b318c32c9b0970a12944e84296631c659b61621065c96e1662645c8c716e36ccf37c558a70b31961966d87f1ae2fc4d8970991744f88f1c61665884b97a1be528a10792e42e4bb15613e22c498d71be2acc119e29c46871883166174304bf0b323c5e88d136284284bb19e1825898e0bb2e45895e7386f82bcdf2f44d8d71c62242f84485e8b133c1e4e31762d43b8631865182f4df1224e8498b118e38c6195a18e33c6b95219e38c3f92e1be4a85286b95a468448e32ac17a6f8c32cc538588e71c62ccc109d1be2b4468ab12e11a428c311e244538b319e2945796e19e30c718ab1622bc608d734ceb)
(br 96
(k 8 32 0x1a61ae5d85e89f12228cc717e18e5589309d13e29c5d8d30a723c29c5d8fa2ac2a4c716a6585e8d71761aca139c39c499722345989b19e1223e82507205c148811261e4368af0af174264b114a274e71422e434cbf11a1865e8db1660fe1022344e8911f45289314e2dc5f8b91b62ccc70a116e2e423ce713a2ec578b325c31c699361622cc518a717e25c638db2d40ea528b116a29c6d95a07d2bc4d8971a630ccf38c4486784199619e3e8950d72e439ca50e71ec2d4e315a13e35c5f95219e2e4890cf28429c27ccf24c11a6b8d31262c44e87d36c598739561c636c578e71262ccb70cb13e29c568ab1ce5e84f8cf1c636c59986758df)
(br 117
(k 8 23 0x20c698c70b322c29caf11a33c2b49d13619e2c85693224c32c3c84f9a62744c8b335c1f44c84c99e36c6b8ad0cb31c499ce1ae36c6584594e294598e304a24419e718ab13635c568db196254670cb1ce28cb103216233c6b8ad1b64e96a39cb11262ac208511121dc528b31c61862ecdf19e25c638d716e244698ad2a431c7186f99e2343e8718bf28c568378a736c39c9b0ad1b6698678e713634c4e8df264598638a10b533c378bf1a626c468ad1666583386598e34c3b8971ce2ac5793e5e82b4cb0952f427ce70e715a31c548b713e6d8659be1b63e86f8cb16e264588db33c264658e316e34c5387d30c37c5185918e2b4970a31b65a8618cf17624cab0af0b7214268891622842c4cb146162568830a724c5a897156196678558c71c42846394a0fe5d9ae5c8274cb0e737c1d4c314a18e5688116634c7185c8df16e6787188b28c2b45297e18e5d8468d72ac8f)
(k 9 28 0x2bc5f82fc214c315e2545b8a338c1566f93a25c4f8a70fa26cbd06f9c6568619760df2f46102e4499be718ab11621c538b70da25c4f8ad2d4468284e317227c618a316e1b4328b312a1be5f98e0b537c37ca91562346386d1762fc5099e13a1be2ac438a10ea26c529c633c4f8811961fc5389711e2d45188d0da1be32c558b531cd70b71be2fc458c71962a44f8c315a2d4679a630c7938c5c87310629c408af0fa5e85c8a734c37ca30df2a437cbb0ca1b44989f11a2dc4e8a51ae26c679620c72e46b9b614615628cbb0bd38c264458c71c6678698df0d633ca50d318e25c5687d1ae1962cc549be4e86993e15a38c8f0b91be5b86f8d313e33c810d32bc2f4698b71b635c6591a1862fc37cbb1964281043e8af0f22a4df2c428c658db18e1625789f15a1be5f85c8bd19625c718bf33c6b834ccb22c33c6d8c71a64e96a0bd34c6f8bf1562bc4586f9620b46d88d10a1b431c5889d1c65685d93215e5b8cb1ae3a85d8679be36c588d711631c7f06399637c6d8d718623c930b711e2fc6f8cf16230c3e8d719624ca739c2ac1cce31965f8b315e054408659522745389b0fa5e86d17625c1961d45b9be31cb50df28431c8d0aa1ac37c990df33c2c45b8b534c2841e4e317e2bc4e8870e229c198a513632c5888d0fe2d43588f14633c2a86d35c4f85c9b630c89))))))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 107
(k 8 27 0x15e1b24583f0ee09d1fcb30b3264304669b6678cd1aa0fc5089d1622cc748459b61185988b24c2c49f0cf244324c707d1465c8e30712b4334678379b2264458b318e3544e8ad1c64683187915e5d8668ad0ce274458b31822bc388bf10638c6d8c726c3546489b19a33cab0519823346c8e312e2ec4c8a51063a45c8db15631c4e94e13a364598871c61c6528c119a2fc7386d89d0ea2fc4f8af1d23049b09d28422cad1761766a96e17213e568c91ce6982dcd91ce264648d50732c43b8c70d91d44d8890e72ac568db1425a822c2c9462dc28c951060b22e4518e31dc2dcab0b729c324d305895e2dc679820a12dc6f18e0c6324d53142b4204a512a2fc388971362646a8e9156234598b514e32cdf)
(br 113
(k 7 26 0x579726f8cb1a613e4586392618e27c7f0af28c3b8468e1284598639321c23243a97e17e4786f89f2741d42848733c2645c8c92dc37c5b98215a5886889d29c37c970469962b42745899e2dc2dcc91c21f4384a70ee25c6c8d325412a5e8b717e3246f94a18e0fa6f98618237c6c8d114a26c648b915630c638b32d411e3245d8691265b8cf12a2c4508b9182628a9)
(br 109
(k 7 28 0x6f9921b22c4bf19e2e46383a96e1d22e42fc4d9162dc618991a22c4ad0d121c39ca10ad20ce715e04c188270822ac398550ea23429ce915a2fc2b49110624c29ccf1421324389d07531cbd0bd2cc2f4c106f16e6682f4a71423044b8771062fc4f8911022c4698c91ce1626f8b719a4a8688689162dc678a70b73a431cbf1be2442dc6f893274364499061b23449708316e6186791a2ec5982fc499825086899a528a9)
(br 84
(k 0 0 0x0)
(br 103
(k 7 24 0x7489b13e30427c5e94e2ac27cbb10e13e6688108d2c424c8f16a12a11e5c9ce15e5b84f8b119a518748da1322f45a8c114a2dc5594236429c1d4bd1822e45d8c716a688608b12242c4608df1a22dc4498a14e13a5b8950992d44d8c31623046985094a39cbf0a51363146c8af1422fc4e8d33842d4588458b1254318550b62bc3c8d90da12a518e90c311639c5393a16a5b8588a71ce264708fa17a4d85889d27ccb)
(br 101
(k 7 30 0xe724c0987b14237c6a8cd04e29c398692c47084f9861622986f90614e6986f99228c2c4b90552bc5b8990b709f334418a117e37c578ad11e29cbb0ad25c748568a10b724cb50d50b130c1f4cd1422bc4b8e116a3244c8c11d234cb30871d22844b8710fa2344d8d51a62b45c97a0d521c4f8a70e230c7486f162234418950ad16e5a85b9726c87483388b2f45a87715e34c4d8d515a1325b8599ce384c7)
(k 9 30 0x1aa5081d8c31aa26c2dc9f156254649b219a2dc4f9261aa35866893244364830c539c3246a9be18a2943c86b0fa0dc4188111a2b44f8971be3544d8e728c24c408a50c62e46f8e71560f2324d51b22544d89f2bc0fe6a8e71261d4448529921cc4e8ab11a26c6f8739721ce4f86a90e1ce5a8cd3443246a8e711e698df1aa194e581110621c7095e1fc368931d2254338a10d534c5689d0c530c5a8d919a588618cd1be34c709321c23446a8e70c909137c688b11c23547398a26426c6982e4a339c628b11923f89d1b2334bd04993a2845e85b8c313218a708d91a2284af0b719a3785b8e119c2b4b117213a4f85e89539c39c5b8610dc1e4628ad1b23246892e0751422bc310812945b8951d2184489be5d8688448d12b42bcd517a2845885d98a1121dc5b8c92542844a8ad18a7486a8bd192314830e92643a4578bd2e41126a8931d220c4c8c3172488648931123544c8c31723a42a8d125c7098e17a2e430cc519a24c698b11022d4354c70931462e4df0bd254314d90c517a1166c8d318231c5c8b53a41aa578750da1cc4d8b915624c6f85f19a274911121623649f0d908b3144996e12a334468bd12e2c45d8c51861e46f9ce12a3645789f12e2f46f9c25383b8d915e224124910492ec2f85791a1aa5086a9a61aa4e8b11be0af3a4688e131c1426a8d127c2045084f9a2324cd0cd18a35469897132284b708d13a2943f88714e3643e8991aa122688c11422d4668c92f42846c8911a21227485b90e2c42c4e130c21c648990d528c244a71760ec498b513e2842f8b715630ce72cc2841dc669a213a6c8b51c231c6f8ad0d92bc4a8528a71062ac4a8a119a34c3d8c71c22c4648e92f43644a8e11924f85d8a718628c638c939cbf))))))))
(br 115
(br 84
(k 0 0 0x0)
(br 114
(k 8 20 0xdb08930436c538b514a658709320f232c6892e17636c9f0991765b8264cb1dc32c1e4ab1762f4538db1c231c4393618e36cad0db1c257996304558c711a0f6568af0ea2ec678df1b627c7092614a33c498792fc294124cb1c237c678bd1b62b4a30990af16a688db19e2fc5e9661c2146568c512a17a4b87095e1c2598ab19e26c5b84d99a2345f9860fe2b46f875122146608d10e12bc5886d98a1865f857926334b90c11960ea5988710a2044a8bf07d30c4f8cd1621a257861972314c9)
(br 111
(k 7 18 0xa10bf384658ad1d21122bc4b8690f2384749621d236c5d8a1234538658e11d2528588db0de254558bb1362dcc314634cb112a34c708e913228c558910e22dc368bf05f3145397a18a18e588e907b32c4499a1361943c8e109b2ac468a508e21c408af1423345f9aa19e27c5f8af0e629c2c4b316e30c748d315a0b317cbb0bb28cb9)
(br 105
(k 9 29 0x1b4ad1aa09b2b4610db0ac354730ed25c3547b0ad18e38844956284224b71961aa3b46d93214a438569d235c4f8930cb0c21b4a70b70b3354bb04a9022ec748a10f61dc4f85116e2ac6599a11e142768c9196204748ad1ae1da538768c727c30c6392617a6a9820fa3b44f8391261b4528d719e17c578ab16622c4688938c2dc4d8e919e2b4658810bd25c518c114e2cc529721da2f42f46098e35c4a8a70c124c1587b0c732c192369163546d8248c10c25d829cc91b64b8448bd1923f8609c60fe25c5d8a510e1dc6d9722cc3d07f1c628c478cb1da1ac3d8810c10ac3b4a71b617a2f87694a1464587195e1da25cad0751da5982f8ed3242b4930af3a46792215a32c5987d0f621c5e89f16e2941cc138572ec508651d22e4608479c6324678db2d414a6088f16a35c488a11662341ac3f97a19a5c86599216e6d9a218229c1142f96e16e5188b0a72ac568569363a42d4cf045264324718952e46a8344a31aa324b30c91726d85698632c85)
(k 9 33 0x4886b0ee324658ab162196628559ae1ec5b8ed05889d32c328d715e688408d11a43a4870d107332ca70679d25e8648ab1aa478628b119e2bc5b89d1da29c648621d25085b9121720be3b4628a119e2249d2ec26476986176344748d517a254538cf1862e4204c91422244f0a715633c5686b126324398c31b47199a10215e688e917a2ac658ad1ae2246a8cf1862fc648371c22947194622c4b84f8708ba12a668a50d72043b84d1960ba354588c91fc24c6d0931841c4588ab1163843f87709a4785392e1763241d8350ca21c348891aa3e86497e176508648cb2d42acad1720a61122e45a9962943d8bf1ae354384e9142628498ab0cb2549907f28c1325d8cd14629c3d8c91aa5e85b8ab0be2d46a8c93b40fe7488b0e628c4485f89f1d4318cb0e93342ac6593216a32cb90e935cd10a51323145b865176254508a308b16a648648b729c5e82d87f176618618b10c622c628ed16a2dc708af25ce330438c6085a91a0c6628750c13b450828ca12f4284bf0bf142244a508926c678810a317e688234a32ac0a22348b2c42c46585a9c61825185513629823ce92543a421c5a9961f43a8550cb3044e8748b52fc2c4b71da26c2d4e308d28c679260d63b4678ad0f616c5187491a2f44e8a51363347198616e19c608a3095214488a50cd11a294710cd26c2c49f08b2d422cbd19e3445f9920a5344648871c62342c4e90e32b4344588ed10e294749021d23d8458d119226c7697e1a26285899e578508cb0b53a4588c32ec7098e0c92b45e89113a23457873172264508a336c15e1f45683e96a16a4e87098a1921d8a10ab0fa2bc8d0750e917cbf06f33c3245b926638749760bb234558c30de2dc4087d32c4c8790da3b4398d51ae2f46d8b913e29cb3)))))
(br 113
(br 118
(k 7 21 0x1e46d8bf15a09732cb90a12c45386d86b26c2c48f0c32ec294638df11e2ecaf0df18e244568b92f437c5c8b11f42fc658b916e1d46a8771b64a85d89727c31ccf1461be30c4d8af16a0f4508bb0fe234688772ac2844299231416212a5298a324638b515e698a9)
(br 111
(k 8 27 0x2d4b7186186508290e231c5d87b0ea21c2ecaf19628c2245f8b716a30cab0c333cbd0bd1562fc2f48d18e0ec6789d1362d4ad14e1ca12a618ad14e5889f1d213635c508a70e22644e87b11a2c4488d3196688638b51d2294588fa1d24b85e89d1161f4198b314e2144b86198e1c46586193e12e3986595e10a394469a60ca528b504a9965d8658ab1a631c5a9a25c8254b90f22842acb514a2242e4b30b32ec2e4913542f44a85e9562943d8a11626c8a9)
(k 9 30 0x61857972324538a51620fa314538b7186428429661d25f8cb0b11b61ec508cb1923145584a0d532c4d8ab14236c598649623140ac648d51662c4791ae4b85c8bd09f324598a11622fc6b92211a2dc6295a19236c6a8ad16635ca33944585785e8e530c6785399217a33c8f0a526414e678e526c2bcb706b1ca1263b8cb11e33c468b11a24b872966142324458d528c394b90af19e324ad0a33143146a8731161ac3a8ad11e25c679c2132146628ad19e3845797e6086b86b18a2b46d88f0f617a4388b1422cc7085b92e2342dca70c51823b8648d72c42c45693e14e2dc4699611a264628b114e5f85f8e117a558214d7344d90af0b130c6a8d90bd1662ac5688f15e144508b13946282b4d90c13940b4c30c3254448991d2314528e12dc2dc728d914a5f8618af33c6d96a15e354648d70fe1ae6c8bf0c92d43546b9161ae284c50bd30c2b4e1172172314728a71aa3242f4b709b2846198212a354910c91862e44f8e1274bb174618c91761c43d8b91b623c4e89f0c93a4448a308d32c13a6496e3642e4238e913a1f4448b314a5682b49b264264498db03a27c7486307e13c518a12fc2fc5387b1862e44588d1663646d8e925c25c4e8ad17e23c3398a13a688538a119226c5286b1a22b45f84f1b65a8628e90852b43f8c31a26b8608a715a2cc618b51b6214cf0c115a3a45a88f1962245184997e1862245a97a1965c85c96e36c6c95e384c706d0fe17e1a22fc5c98a2dc448af1c25285790a2ec10a2e4b735c4d8518c50a32945d89b17c35cab0d732427c518de04a9c25b922182182638952343448f0c533c2ec6082308e32c4589b10a2344c8c90c92e4448c50c92ac598cf3542e41cc5896e33c558bb142314598d111631cb51ca698a9)))
(br 111
(br 116
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 107
(k 7 31 0x2b4344ab08f3243888113a2341b4a70c931c2645e9061645b85094a15a3445092e1a22645688d10e2945b8c6578ad11e29c088211062342385509e0ac7287710e0cc6a8991222d4558b727c314a30d126c4a8294bb14e3245b9c212615e2ecab1c23244f8b718a6982dcbd2cc1765e8c515a324488ab1a6618648cd0893141d8771862ac4185e9a61924f8e132c3145088107d2cc26cc310a1165f88d13229c3889517a344d9)
(br 101
(k 8 26 0x48824986384649b627c25cbf1623b417cc3274254890c31124586199e1563e84a936192344af09515e33c618ae12a17a20c649163984a8458f227cb902a93a1c24b8ee34c17c688cf0fa26c578b11da0924a8730562284a8bd3345d8228cd2cc1866487d13a1865e9ca16217c558b310633c6d8b92d42d44f8c91ca28c3248b0890b91e4598e517628cbd0ee33c4d8bf19a364a50c31422c4698af0b13242bc618ed27c2d4690c92943b4771b216217c348b515e30c310c933c2ccdb0c3334c50db08d2e45886f14213a5a85094a384c7)
(br 103
(k 7 16 0xd31aa3846c8bd36c698e50de2f45d8a3324384990d917a384970db1921927093619a2f4690c931434c4d81ac438bb2b4e117a354628951b22acaf0bd13628c4586f1aa23c4b8d318a618568708d520c5a8cd14a314698b313e3245d97215e3845388f13a2145a88d0a32f4354ab18a364d1)
(k 9 24 0xa514e25c284d51761625585392a28c29cd90c62dc126668b51922bc5d89738416e538ab1463644c97a17a3246689517636c5b82ac5d8f63643c8d516a36c6694212e2dc2acd51a62ec9b0ab31ced0bb1b61da1ecb117a3641084a93627c6a8ab07b244438831ca2644b9861c21b6648ed17634c384bd10e126558e51865686a8bd16e264498b50e12ac354db1861b230c508bb3b42f49107710a2dc5e88d16a1f4558c714e08d284d51b2668e52cc354668210ee162598d312220c568a30b331c6489d1ca0bd2c4728ed1aa264649861ca3645890e1922c4b70a71660dc3882109217c4c8b10793545a8af16e708bb2e41362bc488991b22b4ab08924c7684a8f615a6486c8c91621925786a9a6244db0bd1a6528708b52ec24c589ca1da166708b11ca254698a516a36cb70a714617a708e50ee15e768b71922641c89d122234528254b110e29c5b9a62d45d97210a19c36cd912224c24cc9132394c32fc102498590f228c4a9b623c198d501e2743286b0b2488b518e192588b30c93642d4990d2162194598bf0b708e2bc791aa1843485993a1325a8bb30c36c528f619211e618a513a354578bb18e364a107284897a618d90d6146648c70de2d45d9720b92cc6c8c333424c4b85c97a1dc294d513e20c598af0a5284d331428c5689f17210424ca708115a438429060872f46d0b526c29cdb0b91c23243183f0ca08c6d8ad2bc14c5386912626c5a89f1b6314731b210205e4496e12626c479760ea2e45b8cd14e2d44497e1460ea648e131c2f4204b91b64c82e45397a16a4986f15a126408e113e13a1d4a10a72642f43a8991a6368508fa1765795609922c2587b0af20c2b86f0fa324448870f231c628db354d1))))))
(br 109
(k 9 36 0x106508cf0ba1ec5e8851262b46287f0de32c598599d22ac2b4b910e35c5f982224588c91861722b46a8bd14a224618e131c3a43b85f0f62b45c83317e2c46288304e0c4658890af1461bc448931ae33ced102164618c91aa25c3c91a18a30c768e12542e4658a3162234448290e624c508b31da3849d13634418a35c4a9461821589313a284618791aa0791ae254ed2dc658ad19e16e10a5187915e30c4986b14232ce106f27c5584d99231ccd0479d22cc5b94e15a3145c8a710228c528a107226c5e88d1822ec5b85b84689f2e4e917e344d90af0c13b44b87113e33c2f48d1561da5388716617a5b8d50a118213c398d510e2ac5b8e133429c588a1166244768cd186628158e92ec214b9192344d30990992e4528930b926c2844c97a2c425cad09b2cc25c7b0612ac448870b717235c448b312e27ce10cf09926c8d0e119a33c658d70b71b228c6595e19a2dc438cf13c3347093a1c2638638b71c24f8708b915e35c3a8931465586b9762246f0e119a2ecc50d90ab26c28ce11ae294a709b06f2dc4b87b12632c3b8a50cb2b44683a89d1421ec5297a304678bb12a314448b31cc1ec5e8891063045d8a503208c1b8a716613428c498b32b45b89f0c13341662488712e2549108d12e57986728a9)
(br 107
(k 9 34 0x488851a62544e8698699262cced0b92d45787511626c448ab1923145f8428d3384ad0fe334158a710628430c364288a53843949b11a0f2628911161b4598cf0b913a2b4428af0da20c628cf3b42cccd28c2cc7096e15e34c34c7292620c428d91422f464872986344970d10bb1666989710e2fc4d8c30d33846c82b4af1462846c8bd19a729320c3364568d313226c5988d12227c2487512e1dc588bd087284578b7116314314678629761c4568b70ad2e4364a30d934c364c309f1862dc4b8ee7086799a324c10cf06f31425c771863b4558930ed2f45989b0c319e16a568ab394394a707731c394124ed12623c8d0e517a3b4708c9186508608e11da34c638a614e1a6768b914231c9f0ed0ed11269962156669960d11c22ac468b511232ce51163145b8c91862ccd514a2e44b8990fa2f40c81b09613c3788314619c4584f93a13a1e87712a13a588254a523432c613644d8af15a24433c2f4a50c6234234af1222e4408538cf11a4f85292a1865687708d2cc27c468ea32426cb13042dc9317e1da34429c9f1962dc4c88b15a1a2478b934c19c5c9561462544988314216a618c90a625c234768a71962543e90a21c2849d0af2ac24c3048d13a2bc9f0af2b45f98e17e2c4578b3354e9)
(br 105
(k 9 32 0x23427cb10a723c5d8810910af2ec6c8b51626a829cd5264334234c51aa5f85a9962dc3045b85386b23c2ecbf15a334194c51021b26a94a17e364688b71964b84f8930771aa2b4b118a1b24c86a8b212a538bf196638438a51aa2142687112e31c2b48f0de2dc5388b33ce91522f4448b30d5176364538d117e324344cd12a2842c44a8d9196428598bb1623643d96a1822046692611e15e4d89311629c4f8c917e284cf06b18616e568b5142254648d117e2c46c97a2a4e108518a2643888914a2bc104a10991ac23ccd0ad2541eca33144782b0b61ac6685107e2644a8a114a2bc448fa18a5f8b50b52043147702b29c1ec6d09b31c314b10bb17e264408a711a28c4d8af11e748528d90b51b43188108216c448bd0c52bc2ec6f0891464784b94e1626392615a32c498d908e224334a30a52442646c95e2c423cb50ad254304c927c2b4748b1192284c30b10c62843048f176176628b30bd324ab0bf1762ac648538c926c24cbd13e28c6185a8a322428cc533c549da15a1d2678b514e28c2fca512a2dc3b8ab0529d2628af0cf14e23c3b8cd0fe2bc6582116e6a8c9166344548bd1865c8e5)
(br 103
(k 9 27 0x1761462dc9b19219cd10a3314324750af1cc618d51b224c4a85b8c32fc2bc508c31b2304498c921c24c6c91e0b530c508c914a354558b70d11aa2bc4a89926c274c517e658a93945c88b14e19a21416c6703899a3544a88f09f294378b130432c498b918c1ccc90cd21c3c89d0b115a1d4498a114e6c86689d16e5d86c89d2cc688a93841326685d942214568d10c91f4234649821425886492e12e3247317e1762846396e29c2842a8c130c354648cd0b731c4f86691613c2c4c318225c5395e0cd26c5f8a51724e85c8c916222ccb152748648bb15a04d13cc114a30c588871962e45f8d116a31c6c8a91122cc6297a14a394648bf364728c10d22f44e89714e3985d8e52dc24c4112a1c24786c9161c24485f8e12ac2fcd50c10b52945f93e1421b2708a520c304728bb1d220c5e8690d63d8c707d1c22cc0d84114a2ac6a89517e20c36879196142728c726c5185098631429c218e912a2f43a4c7182324629722a4ed)
(br 101
(k 9 30 0x7d2dc248af0b23142b4629861061cca10c528c4a8c711e24c5988907d1865583897e10e2344987d1761a4358a117e31c478a53041365a88319a294578971761f4508190e223c6386f26426c668b51662fc4c83198623c568b718a5e8538d111a1bc4e8ab08930c4a83897e2f41f45598a23cc90a50ab2dc378630812bc30ca711e1dc29cd517e0fa4d8950a716e0e4790a515e2dc990b706730c64966192388388c32242645b98e488a93945c88b13e0be1266689717e25429c8b0f215e5084b8da18c25c7f0cd17e1ec8f0833543649f08b21c21c5d8792dc688a93843342949f0d61ec438d11761f42b89b0da2f45f89311a2545385b8c91862945f8bd0cd2642cc570bf2ec2dc5294219a479ca11e2acaf0cd13a11a5786c9721b2558a708e2f470883192628598b711e3342b8731725a85082548d2e4578e10fe25c5a8b71b2638a93a431c1d89113e2cc5c85598a2fc648d10f21bc448bb1522f4568c114629c668d52c438425cad1a21dc518890fe106558930d927c4687297e2c41242f8a317a314489721ca5a8508791a23a42c4b90a12444f8ad1462fc9b0c51a236427cc10c1244364b908d12a174c72bc2245587d07a22c3c8b10d22b45a8b9166314d50b730ced)
(br 99
(k 8 26 0x648d11422dc3d8ab18a2f42acd50b919a569ca1aa344bf11625c5a85c8b51920b65b85a9621923585987e0de5187f0b12ac11a6494e1b210a728d530c3545885a94e2744b93e0912146c95a093264bf0b919a2fc5a98a16a2b4669167483a44b97214626ccd0e92741ac748d516222c3708d2cc478bd10617e558688cd30c26c4b8ab2dc1564292217211e669322d4ed0c528c4285594270c2849113e3545b8590fe2b4e50d522c284588d12d43a8bd1361a2768748d51da1d44d8ca1d2166728ab18a24c5888913e2b45f8ed1363045e91a0a115a334e91122ac5f8b518a2f44a89b1da4183f89316e394668bd13e3043a89b10e4c8418c916a5c8d92bc548e1)
(br 97
(k 8 26 0x18219a234578a52cc6288112a2fc2fc628c90de5c9362dc558bb12224c288970f62cc30873274324688d6172344690a52b4e517a2c45088f1aa0b7394314a31a22cc364d50b51ca608598c107f364b90b914e26c508b312e2d44a8cd1aa1945893a162102578c51a22cc5f82f1aa568364d512e12e608ad2f424c5093e708a91160ee31414e628650fa6c87092e1025d8870e52b44c83f0e526c588b511627c5085296e15e1ca468c52cc3644f9aa18a3545a89f0ca2cc578ad036384488831924787297e2a4e90e517a344384cd11a28c7485b9621841ecbb0ee2d4528d504799a274578330be5087290222c394b91562a4ed)
(br 118
(k 9 25 0xe91922ac5c87d0ae27c3548d0b939413e649221c23944f9123142846a8e514622c354d918a5f8598d92640ca518ee0c12ac364e91ca2c4348791a226c518c512a27c830d91d2314588e51562f4930d914225c4d8d1182354a53344689f1663247287492e264384d10e919a458669261a2394ab0c91a2394558b9132318648e10a33947491e18229c1d4c91a21c2518289264d8a50c91ca334d50e92543a4791b2578648bd1823944a8b92b4c117a2bc2e8931d22545f87314a1e42f4d912e284304ab0e1314568364ab14a2fc569a212e304b10bf0e5284588d112a6a86693a0c22845689f1621b24e8c108f29c5e8af1aa244334e11d2254628d1324b70c11d223c6a89914a2ac588891422543789d15a5a8a90c91b21ec628609c2091304cd0c50921841d85306627c6c94a0c93a495057942364708d214a2849b0c12c43048d17e2b4364a30ad1d2294629661b22dc518e515a498338e51a2314478511463c87496a0931d2708508b53643946911a1b2588d125c1426693a2a4bb)
(k 9 25 0x2fc499765786096e294418d90bb2c42ecb30ad0bd3049b0448ad2fc528671b24783b8c51b23786c9461824a81026289b12a19ccd1b24385d85d99a648354cd29c182498af1b24f86c8cd2ac2ec628d92e428ca10d53445489d0689aa304518bd0ad192498a10af1822ec6a8304931aa28c6286515e708b51361565c88d1525f81925f9823544887b10e0bc6c86f15e234628a915a1f44c92a1923842ecd50d128c3f89915a27c669061923444e8a315a1fc428a9132364558cd2cc3642e4609aa1aa558871763343145c8c117a2ec669c2176384ad0971764c85c87913a25c5a8a110e2bc518bb15a364930b92cc27c568cd15e0d41087b1761fc538a116a354d11525b86a8b31b2334708d1152529ca0ab3345c85e9362544e8c50671722d4990d92bc4887294219a708c90629262f4708631aa2844284d9ca1ca578688931064c97e1ca2f4518f60d92f44a8af1ca538558c9116344970e51b2588364b513a0fc318b1102234558911c228c5b86c9ca324578c50b713e28414c7916a234314af1aa394cd0af14626c5b8d11c2394bf0579262e43589710e324588e50b5344508d90c929cc12cc3547285297a3445f84c8b7334344669920a736451972384488568cd1a2364c104c97a4e9762a4e9))))))))))))),
(br 118
(br 107
(k 7 28 0x17c659a65882f98a3a4214c912a192578a513236c1888d13a0db2242bcc50fa254478a50cb31c568e71244d8578cb0d636c8b14e1022444c8e91d4274b30d315a15a264df12a1be5289d18e36c5389b2f432c579722dc37c244bd18a2d4478b1172508459a20a32045b8b311e1d4638a11be6682b4b911632c4d8d1142334e5085146708cf)
(br 114
(k 7 29 0x2bc6f85799628c538c717e1422fcb91660ca2ec9f064972284708af1a231c658cd15a4986289f2d40e4284c91b232c4889713e1ec458e11622ec2e4c503b8ae314c10d917e7645c94a166254c72ac304d51be2745e8a70f6234499421f42985d13e22c4a8711522cc4c8cd1c22c45d8c51a231c5696e14a1424d8c918e314568b533c2e45b8c71962ec688cd19e324c3)
(br 108
(k 8 27 0x19e192508328a5162234ab08d1c44f8690a10a7166488a534c1925997a12e548294cb1423a4348559a627c5491212a5184f8ab23c10a6989f12e2546a95a0be2945d96a0c92b45b8cf2fc6f9922dc6a87110233c2e8130ea1fc518e916231c5d8b311e20c4f8d324c244d102895628c2089313a27c5a8cf14e156508bd1620ca59972142304284599922545e8b50b32fc518d11721a66585f8b91ac27c5a91e18225c284d32ac1e43a88f1262a4358bb2949b08515a1964a8350e21d42f89b17a27c52897126284588b53842dc5c8b313a1644086f1522f42cc9f0c72545285f9a22c4708b5176668e7)
(br 105
(k 8 25 0xba2f4678810ee36c2b49f14615a548c71d21965d88d0a92fc718638e71d2244718a310a4c8528e30a125c3b84118e588678c729c32c509562bc2b4b308f14e37cc90b115a33c31c4113e192368a30892a432c510a520c598719362346f8739420ee6d8e93042945f88517a32c5888d0b125c5183499e3042c4ab14e16238c5389927c5d8559921d257857966082162318610d22845e8790de33c7492206933ca931420427c5191e142328510e63a45f847093314378e308117639c718f61b6314b333439c5086193622c5889f0c11b4418bf14a3a46587195e1c62ec770ad1d22fcc70b12ac3046597a19e2844d94e36cb5)
(k 9 29 0x2e4588bf0ce17e578589461dc458618cb1f47487493224c1e4ad0ad162284548db27422c3c8b52442bc7490615a3a44092e0af2547484d16619c5b87715a2645297a0fa5385a8b91422ccc50db15e24c508a9106244588c535422c3d8c315e2d45887912214e4d8b90722f4748bb324df11e3442e4b90b22ac6585d15220caf11220448825c3f9562bc54899142738ad02947932c9f0db2dc5e828ce714a688359362cc1c63c8db13e6a8508d10fa244738891962cc5589b2142ec7194e14a7485087494a2f45b88b1462eccf0b716633c5d89715e0b67399237cc10354ab2bc618e919e1a4478b106b196162608a319e7384a865962528588d516c2acbd0c12b430439c9125c294990d11d25c8588c31723a4528a92d424c1166895e2e432c8d0e62cc548e71c62d4bf0b519613a568a316623c498e91a25d98e0e91723144f8ad0c533c2bc9b1320f2428c90ab2f426c6496e16e598b1304388a112a29ce10bf0bf1724985112a244244bd1621be508708e92d413a5b8751aa31cb30b316e6282f4db1be3a4618b31724d8e70b71b63a4d10e92ec11a16a4d87f0f62745d9d2254618e71421426a8b91b6344af1c60d12dc4e8619aa37c7194e1ce2f4718b30ea3844a88513625c5a84b9b61a2618c508111a3845e89b1b6578618b913a38c598c516a538df152354a30b70b726c428a10821543688f14e2646484b93e10c518b117a39c718df304cd)))))
(br 116
(br 114
(k 8 23 0x32c2f4c30d9294568c70d121c32c910c30fa2644d8f21862f4c113a2c42c4b70911aa1d44e8c1136294289522e4758588cb14a29c608d11d62e46c94218e23c538b91d6628468eb2cc23c718cb18e24c758d5176136608b12ac14a658eb08d2dc4e89f0c32ec264950cb1e4588c108d132598b92d42442f4cb14a2ac368cf176304498c706f3545c8b31625f9d625c4e86f1c621c5485f15e1ec4f8c119e2845683f85b8f2598891a21a25285e8af2642645b98e0e66a99a13a2f4578930ca1cc4685d94a1764c8b119e17a508628b1254234c10950b66385798611616cb30bd2e431ccd0c32acc9)
(br 96
(k 8 23 0x2f4c3204e317a738d90ee22439c950a521c5a87398a3242b43e8b910238c648d90d32d439c6b0d33144594e0c939cb10a718638c9b11a19a758668e11863245889516a598db0e70ad38c328bd0b52544687718a3ac6d8d92bcad14a1b2508810ee2cc75895146224578c913a2c427c6c9a61a64b8619362e42cc8308d36cd706885198a2ac5c8cd10626c4392639c39ce10c52bc294971ae17635c519661ce4e97e0de254528af0c622c6d8b108217a4f82289a1b65f8bb0a534c294458a124c284b907d3242545e93a1a66699e1ce10e588b511a1a4598d71b229c6784a89310236c548c52bc39c4a88d19e28c4f8a71b26182fce727420c53992384c7)
(br 81
(k 7 20 0x34c5a8c51aa0f4368b319225433c628d517e7585a8d511a5489d08d1ae254548c517e25c738d531c39c6a8d71b633c354eb2947d0d23443c8bf18a2e44b8c916a30c738d513a2a4bd0bd12e35c638d51a239cd90eb19e364638d516a274bb0a938c36ce106788a24c7185a97a1ce688bb18e3844b8d50d12fccd)
(br 102
(k 8 24 0x11a384308b713614a2849905b876498548da0d332c508ad27c15e5d88e08d1244d8a913c2bcc92ac738bb0fe354368b909d294758990af17c1d49307f134bd05597e39c6989319c1024d89917a1c4548bf0ae19c224b733c26c6787b10623c3686b04f24c3f8bb1541ce4d8a50321aa27c4a8992843d8711d63845b8ab0be438208670ab39c5b9a21a25a844851081294548b50da254338b91d63447098a0bd1065b8ad12a354508e71766c84988d1422b43a8bf08d17e2ac5689f314688250b7274234af112136678c917615e5a8d52cc27c5b84f93223c3e8d5112324678bb15a132508548f611a598b51c2638e3)
(br 112
(k 4 12 0xd51ce2ec5689d1522bc5e8c51562e464895)
(br 108
(k 8 24 0x418b91aa264688bb06993a0ee5296e26c26c26c5b12e2ec6d8a12d43146a9122a42745b9621162dc5d8a90c23ac6d8b92f422c6f09916e4984b8a717a5696e3b94a24c4c8bb15a25c3ac5a94e16e30c570d51943149509d2a458856936284166294b71860fe588431321844a9ae14217c5b9721162dc5d8ad0c22a45c8db1d65e84e87f14e14a5d82f89a1725685c97a2a417a5b8650de23481162344358a11661eb9e12e16e4489907a24441893162254468ad10e23c4f95616e13229cbd18a23c6a86a89f30c1b45e9121dc35cb1152344172529761aa598369061a24986a92a1bc670d518a35c5d8b71226385e8950c315a6286187f3542d48708d19429c550d31dc508b718e2c4688208638b311630c6d1d620c2c45e8ae2dcd70b51ae3544189713a2f4588ab16e5c8658c716e30c6b952248e7)
(k 9 25 0x8d17227c288c314e1966b8c91ce1866a86195a09c3ac9915625c4986d899126244538c312a0f2678ad1c635c739523144482a427ce71922cc558e309331433cb90ea36c5f8d719c4b8758b118a3248b07398a2dc3e8cf0fe354648d71162649d0a11ce2a44585f1ae3244c8c30672dc324e30e225c6792211639cad31c122508931962244f94a11e2942e4e70e73446b85296219e418468de19e3f85295616e4586193e1624b8588e70c729c6b897156244458d12b42b49b0931ce4c82a4b917e30cd50d536c24c6389f17e1040e8890c732c6198a6985b8d31ce17e4985f1921e42c44a9d612a34c890d21a631c7b09530c4d8284c71d6568699561d64b87396619e0be638a912a25c619aa0be1a6248b71262cc738c9314124628d50e62dc4c8911522246391615a7195e0d731c578d30af3543a8a714218e15ce714a1962846b86f2a42dc759a20e731c7587514e344590e714271829cc71a625c2c86d0f60bc5993e1fc6d96a1721dc3d8d115a12626cbf06630c4489d0d52bc4a85f99629c354e71162dc39cb5166324152498e731c32ce32ec19c5387907597e548d512a1843485492e1d633caf09b11e32c678db15a2bc458e3152294bb0eb1a25587598a3245a8b711230cbd)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 108
(k 7 17 0x12a36c708469922c438c9313e3145981fcc51821825e873152294599861862f4b90b517230c548992dc688628d5172324458d128428c2f4234c3166608cb35c10e5a8c9162214568b71322accf07196e35c678c30c33242dcbd0b719e22ccb01599e2dc5a88f2a430ca718a5f8e7)
(br 106
(k 8 23 0x1c636c4282e4d72843a86f0e60b72e4af1c210e538579a20c62145e93a1325886686d9c63448b0db224344c70911c62245a8bb32c384bf0b91ae2845f89d15a3345b89715e1126587098e2ec37cb114a2345a956132678448e316e23c688b11c25485d8ab1326484c8a913638c5b89d11e1be3b8c91c22f4678bb0e317a4b85c96a4f86f8cb16222c468e315e27c478c91a22a44c8ad0ab1c62645f9721562bc648df1163448706f136538304b70b72ac4f8b110e2646887713a234479c236c93)
(br 98
(k 7 21 0x1ecdf26c708972dc568709821242bc8f0bd0a930ccb09711e304a708f3442b4608b707a2d44591a1b630c6599e15230cbf0db2c42dc658db186558618679962ac708a932489196284588d110e3045a8459221ec5b8a71363842c8cd1863683c8e11322a45c8bf1762d49d0991c22fc5c98e0af3245c8670f630c5d8db0ee3045f8468b91824d86194e0c92e4990cb1f4324d10db13a709461862ac4d8a10b72e4588a918223c5a8c717e2b4e3)
(br 104
(k 7 18 0x1166b8bb1862cc6086791e29c29c770c328c2849b0d720430c6f92614265828ccb18e2bc5c8b139c1ce4d8c317622c588b32dc334448a519e39c588a71ae116294ad0ee37c478479c21be4e84e9764685d8cb14e26c528b72d425433ca31c230c6585c92619e4686f94e1962049d0cb2ccc9)
(br 103
(k 6 15 0xb519a26c73873986324a115216c3588f16e1d4458af1462cc618db32c304448c31662ec328599921d45897e19a2c4d7)
(k 9 28 0x5c85f8770972f4df0b928cdf37cbd02a0ac4389f1ce28c890e32a4224a70e32942a45e9b61862e42ac850fc214708e716a2947f0e10b937c9d0bd1ce37cad0e10e130c8d0b71be2f48105e8ab37cb106197238c7085e92e18628c890bd14e4087194a2c436c8d0ad274990db0db28c3d88b1c21044888513e2bc558ad28437c224ad1b6284384b90db23429cb105995a28c2e4950ee1bc28cb113a284990bd27cd70a717a39c518bf23c29c5d89b17a284518ab16e24c738428bd11e284e31be12a17a328449722c46b9c218637c6b8b51c65687086196e2e430ce31ae37c539661662dc558b114e294408a11c635cbf30439c618e30d729c5988f1321824684597e384c709b1c230c27c850b12ac4e87f1521c22acad0db2cc3846b0b11820f48d0b71ec39c6d8af18e0a45c87f1362747504d9826b8709320f62ac810e10b936c4e8891521ec638ad0b72bc2fc810e12c426ce71741cca50e115a35c3a8b91c42344c8a717e3843891e38ccd0ad08918636cbd03a38c284ab15e0ea4a85088715a30c7394a112294510930ad38c448df0c63e83a88919a1346d8921dc2f4528890c61948d0a519a4e8618631161d45285f10236cb511e35c2dc3b8df0fe23c4a8d715e3345a9661b65185f88113a2cc5a86f0aa1667385e94a14a3b8619c623c6b95216e36c7198e2ec35c1662b8a509a618e705529c5d8df10209139c7d0c32d42346d8c61865582ac6126c2acbf18e609965f8c717629c348a914a25c408e3049982508b115619c3b86f1161ec2ac708e716627c5e8b11c65187395e1ce5a8518e12e42e46188137c2ec708e3274304304b317e2e46105888b28c5c8570821e4718cd1c4244578bf12e2946385f8a339c5c87b23c2f4608e70ba2545d8b518618422c619522bc30cb30611263b85089327430cab32cc9)))))))
(br 112
(br 109
(k 7 18 0x569965b8b11a619a4e8d10a72f42f48709730c598598cd1563f8364cb16e628598b10d9314a30d311e25cbf1c6196334598a31322c45b8e32a41be678bd19a34c478cb0bd2fc1ccab12610a518c31c610e598d92bc5c8d7)
(br 104
(k 6 26 0x19627455875224358711362843b8a31062a4488ad11a2d4df186294274438b133421c4a97e15e274b90bd17e35c8f0650ea22c5888f142294cf0bd16a2945c893354738c5)
(br 94
(k 8 27 0x1261264484a9661d4608b514a27424cb106225c628d907b26c3546f8c61a6478e30c52bc3145781902a15c1c8c11be3544a88f2b437c568c917e5c8334bf1d61dc3e88f16a3647195618a37c5387d15a2acbb09515a12e608cb14e2e4c32ac578110ba1141485f0ce2746a88f136334618d916632c3e8a50cb17e2b4eb0b30b12b4910d538c2bcc50ab2d4870499a63ac438b514e3642246c92a2c434c9d0a11165586a9c61b26293e1922cc488a513e354658af16a29c698cd176304718c52dc37ce7)
(k 9 30 0x3c98a20c33cb71dc1dcd70b735426ccd09d2c44886914619a5f85d8d716e4c86091e09d33c6594219e2ecc907706d294730eb25c19e5b90e19e14a6f8cd18210658836992568b50df29c5c8698cf1862644985c98a18a538699420c12b4a50632d4274609460ee438e736433c528b71ce35c4395615e162428931b228c508cb14e1aa2c46f89d1ae6786b8be1623d8c90c12d4668588ad1b24386b89314e3545b8cf0eb2c43ac8705f2fc648cd3148b0650d935c73819ceb314568428ad11e1d4c10eb2e419c608d30f60fc3784310e2ac278cf15e1cc569061062bc388ab1321a44886f16e3c8738b716a2bc5c8a729409c2c4e71f43046a8d91d634c9d0cf0a335c738bf16a18a528d508520c770af1ae224678d31aa2d43047d22ce30cf0892fc2b4c109b33433c910c11be658d713a16e3c86f8c12e42dc8312e0b7304c30c32d413a458eb1aa0e46189919a6281a4cf3242345f89d1aa5187385b99e284518a71ae3546188938c2c45c8cb19230c5a8bf2ac1161966695629c354c313628c2b49716a31428ce305398a21c4c9ae39cd9254364274c10a732c5b85b9c624c29cbb0d912632cdf0c31b22946f8c1354284698c3176324b50bb0cb37ce70c10cb15c718b71422b45a8c31621946a8cf0fa21c6498a4f86588d12a1d66f8cd0951d605a6f8ad0c11cc588c919a19a37c4933c37c970671ce22cd90ad1be32c32caf0cf1543688b12e3043049f1d62ec738d31624e87596a13a3ac698b517237c588e718226cd506784e2446c89d1123ac4b851972334578b71622d4a50b71aa34c738a316a2ec6c9c635ca90ad0cf0ce2c42c8d30ea26c71891364738c316e16e75834cd52242547394e0d234c498750c230c4689116e39c7593e17c364739921f439ca30e715a5d86a97216e12a5f98218614e6a8bf1922ac7396a196304758e31ce3545f8b719e6285189f15a2c45b8bf1260fe5d8b537cb3))))
(br 108
(k 9 37 0x5b9d635c6488d1b63444486d19a16e7186b86d94a33c538e31562c45e8b937c3246b8c516e17a7189f19e4c85e8eb1c636c3b8bb0de5f85889519e30c5c8a11521dcb30cd1a22245b8eb14618e468719622a43acb90c525c4f86697e1725d84f986388758c51c62546691e1d62fc4f8c517636c368a911238c5e89511a23c8509b09b3ac2c4b917e36c719aa338910d50fe33c4288913635c718d114a1863149f0759ae6486a82f9d6478648b11be2fc8d0c31b45d8628eb1aa2ec588d12dc08d35c718bf1926f84f9d633c6d97a17e30c6b8b719e2cc7587532c669161644a8991563243985d11e0d42fce317a1dc24885166234324df1122843ac7198a34438c910e329c669161845d86919e2e4ad07a0e21426a86198a19a6b87599229432cad0d52544c86295636c36cbf0bf2f4678c7112122254528c913617e6a85096227c678509721325585e8951361726a8c51ae31cc307714e2fc3d88118a30cdb0d719e3246d9966f8264ad0bf37c6b85594a29c4a89b12e27c2accb1b6354508c738c30c628d71b62242f46b9c631c5f8b919e5d8f20c91762fc658c319e2345c8db1e4b50eb0812fc538991921d66a86f11a25c5584798a16259832cbf19e1ac4b86f15a3485f936284528759b63445e88914605336c6a8cb0bf3144a8711a233c29c6297a1465c84d9662c4df0c917a36c3a8b11a2264678a91126686483897e354508c51a2718648e314e264528bd18a1744f88912e16e5f88d0b733c668a11722c4d70bf1920cc598790ba2c45285f9c62f46889509e20c4f87192e28c388c517235c6d96a4e8508ad17e16e6d8951a23146b8cf13e30c4488d1562e46f98218a1c6528d50de2d46188f1562845f8cf15a2e4468bd1b6698e7)
(br 106
(k 9 26 0x578b91862d4649822742eca711216a2e4628a9166698648c3142194658891724a8438bb2ac34ccf09314236c4a8c523c5685097a7189f19a35c6388d162648c31ae2fc5a86891a1a24b88918e1a64e82bcd122c33c4a94e17e35cb30c317a34c598c213224c578bd1a6558558d306a1643c8a91662f4b10e318a5285784a9622f45988118616c688c90f25c8328871c60e4408971061e46888d1362d46b8249922a4679221a626c5288715630cdb05e956204588db12e6684c8db1a20f25c88116232434ccd0b338c5a8751f430c588d714e24c6d86d9921ae1aca9093116688539221b630ccd2842cc6d8c319e2445285c9c618c3788315224c5d86d8bb1dc6389d18a35c6493e6f83582e4af2ec4d88715636c4b8a7102274478b70db0bd2644086792220c5388714a2a4d317e0e62bcc90951721dc4f8a70d6204448a10953245e8d30de6085989f14a254468bb32c2e4418ab1a62245e8a91926684a9a2738598c91061665e8991820fe698b107f21c39c5689b13223c438b11be34c5293a13e1a6589161be1662b46b895274588bb14a548648b114a5a8588711ae1f46f18612a182618b712e244738691a61dc5288b07d31c4083917a264a70ad16a254488bb0912f4649a213616e5985f12e29c3485995615e618c11621d46986b91631c508bd0c32a4c50b30b327c618c10ca2c45e85e8b329c2f4910b732430cdf0b31965d8af0bb166478a50cb31c39cab0c7166274378a5186324608a910a1f4d124ceb)
(br 104
(k 9 28 0x5b98e568c11b61ac2b4930a719e5185b8f623c2dc6993e1a635c4798a0b734c870ad32c2dc9513216a559c60e32dc6289d0f632c2c88f0fe22c678ad13231cb10a126c38cbd19a2fc5d88d15219228c5f8751b62ec3249b14e0af224b71522b41ec449621a612a4484719a20ccb0b71ae2b4274b11922889f0bd0c932c568691762a4b90891462ec6d87f15227c5696a16234c5b8d712226c458bd0ca24c4c9c61ae3345c89d0fa19cc70cb13e2f42d4e30692fc244719462c4668b90b926432cc706534c38c4c85e9122d44f8c735cab0af16a1dc4f8710fe29c29ccb10a1d44388b11a1925e99e6f8698b314e2fc5e86d11e32c34ca913a2542f4538931962fc519823242fc60840946284558b713e324c70911961425191a15632cb102f9962fc538bd11e28c6b8e21464c85585489927c538b510e28c578911122c44e8c73341542f9361326286399e7386b9861922f4678ab13a1fc3686f942234234bb0b51d437c678fa1be5f86495230c5288f0cf0c92bc33ca518a2ac5c88d13e1b64a8579be2ec2ecbf08f29c2fcc30da0e719cb528c36c698c913e31c1dca515230c5d88d2b41064a8750fe2843d89111a1f45f8d31662a4428a510e30c478d213e39ccd0a31420d61b6678250e22ccaf1c62ec5489d0ea22c21cad0e331c2b4c30e73346488f26438c4a8539ce33c508bf0bd2ac2f49318a17e4784a95e36c33c3349f1b63484a91a14e2fc2fc7519a528618b919a568df304eb)
(br 102
(k 8 29 0x9b196196628d70cb2c42e4b506a0f2298a115a1722e8408f61763686291e13e32c5894e1cc2c4911920c92045599e0fe3146086093e2d45884115e26424cc907530c4487314235c4895214e2dc6489b2f4244368c115e32c4e84e8a72f44f9461422bc5686293a639ce36c598bf0e718a33c448830bd3246b8678f60ce30cc70cb2fc2046495210e3146587b36c1e4618db10e19c950c31b64b8498b11422f46583398e234538bf1ae599be0813145d8b31b62e44f8599961425a8538cb1ae2d4528872dc27c7b0d71b62d45b8c5184162598c51762946792216e204730812642cc528ad13236c950d718a29c598cb0ca2ec3989923439c5a8db14a5e8598c30f62b45e8bb19e15a2dcdb0b318a30c5d8b50f65889915433c6197e16e36c5d99219e36c568bb18a2e4710c51b625432c2f11e27c3a87d14e0ce3c8bd1322c49d0a318a2cc5b8a71621845e85515a32c648fe758e3)
(br 100
(k 8 25 0x29c6386396e30c214b51621366585497a18e2d48b0a716e3886f04f90a6984f9760cb34c5198a718af11a2642389231431c5f0612dc2043286d98e4586d8fa18a4f86296219e488bb1a617e53834cc50b22d4bd09112e274a10449b63d83482499e18a4b87309d284cb0cb0970d2628cf1025184b9860ee0ee6586710630c5d97218a34c619ae6f815a6584f99e36cd316e15c36caf0c72245882c45f04a94e31c8f17e27c578a33044c8638d32f42b44a8a924c0b52a4e314e3d85e8b50ca0b4318bf16e24c448c312a4d8c539c34c428bf126284618af13231c609560479ce28cd30ce264498b71962543e88b1562ec608d72cc2745e85692639c35c950ce2e4274b712217a4b8a309331c10a6b8c71822f44d8b51467184986b9c6274a50db2cc32c4a8ad17224c738a32c4468598b916e4c8718bd126558658e316e2acbb09314638c6b8af16a2cc468e7314eb)
(br 98
(k 9 31 0xc72fc3787f15214447835166214588ab38c4d8cf03e97e1624f84c8fe1c64d8890e312438cab0d2182678b334c568718d32745b8718cf0e223c4089f16232c3e96a1621d44f8cf2e438cbb1ae0a138cbd1862bc488658b113221c6d8970ca2bc6389d14a2fc6b85c8459862ecb707717e2bc32cb316e498548599862dc578d31324d8698d7224264698b91621dc5f86196619c30cad18e2dc5d97a0f22645c8b71b6679be29c4685684e9962d4578751722642045c8b10af2ec658a137c538498ab13a2d45c8771322243687513e29c2c4638b514e2a4cb1762bc6b8df3042ec094cb1ae284589221b64d86f8b312e2fc6b8ab15e33c658a711e2944488d30ce70931862bc638970ea2945d89b16a21c718d715623c2945e86b9c62d4318971362e4598c328c30c638e32b438c6b8df1624a8618a515a4682f4679be35ca914e0e71626b8df30438c498b911a1d46f8a514e25c618b318e5b8528ab12220c2cc5297a35c568c334ceb)
(br 96
(k 8 26 0xc305492630c438ab18e658bd16e17a106638bb34c31c698a917a4784a96a1ae2f40be24cd329c5586b12a2dc5d93e0ea34c29ca128c34c619327384c8c32bc39c549722cc4d8cf0a70ad2a44c8b71762c45e8b31162d421cdb12a15e1fc5e8c714e2e4378b71b60a41885e8af2c45d9860a939c638bd1662045f8b523c2d45f93a26c2e421c4186d39c598bb1366985f8d316a36c2a4af186679c61ae1f4458bf09f34c5b8a115e2645689b14a38c38c5885d1022640e8af0d21e4518519ae24c4f8b914a678578bf15220c5185713e17c3e8b11262b4db0cf2ac2dcb30a714232c738b315636cb50a709f33c6d97a1722b4738ab166619d61d61e4cf14a21c579722b45188116a34c588ab1362cc618cb17a0a44b8891262ec5f89118e468df)
(br 117
(k 8 26 0x2845f86595a31c678699ae18633c8d0c717e2bc509b60f21be618c70fe1be3389d19e2bce708b19e2fc6b8e30a225c0c8a51b61526f8ad25439c5788b17e254638cf2641ce6588d15223c518679ae34c6d8c306795e5b84e88d0fa5381ecb71ce37c658c321429c970df2ac2dc6f9c61c62746d8d32b41be718cf1463882dccf1ae1c46994a1ae2c46787117629c6f98e5c8698db1464d8428338a3284738d70da31c458639962cc0c86593a08b31cad0cf1422e4a91b65a99e1840a85b05215c408b314e21c2689714634c528af1761b46d87d11637c6184598e2ac930e317e1625187395a2ec558930a936c36c7f0ad26c4b8b309b17e2cc4289734c4f86f8970a71f4678bf1022a431cad11a26c198b316a2442fc9d09f12669869972658678db17638c578b90a529c36c7d0a72a42bc9b0db34c34cb30c719e40897264bd)
(k 9 29 0x15a15a618b71521a65d83d96a1864b86790216a33ccb0d705732c26881186559be27c5387d13619619c4e86f95e2cc6b85285f9be23c4689314e1e45d8ad16a30cd314626c6797205b9be1be569c627c638b31a626c3e8b51863684b8c716a29c4689b09f2e438c4d8851466b8bf19e34c578b72841725e8c30aa08b13a26c4089738c1f8830ea234478911462bc639ae0dc0df38c528c31ae5c9a612638c638b51a66586999e32832c718cb21cb90ba13437c751762d4408970fa5e8a505586f16e13c4687f14622c658c337cd30ca0fc38cad11e1a66b89305d19631c4e9660df2e4a713e2a4679621620b937c5588f15a1841b87f1122945b8c730c518718b115a2bc5a89d32c37cbb14e1be2ecd70b9244548cf05a1b45992a17235c549b61662846f8bf1c6146548598e324421cad0d718638c6d9561be33c5d85188d14a6981b8af0d22fc658bb1d4b909d25c2e4264db19e2ec568a91062bc2e4e31ae3f836cd31961a65691e16e31c9f0830bb32c3688f1c635c3e82d16631c950699b638c6f8bf1964282f4db13230c2f89f1562ec5b8ad12e35c658830c60b44a8bf1be4d81865e8b337cb105b17638c6f85c8bb17e6786791e1c62eca50e32ac2249b0df2c42ccd71b61762c45b8550812746789b1b66586f8c71b62747f2d428c568df19e2c46b94e1461ac5889f1662545f87924ce7))))))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 107
(k 8 21 0x6099e2dc1943b9721724c89309d27c658e315a1725d85396631c26c5084a8c1264b109d32427c4a8c711a2cc418c113229cd304e99e2945589b1663347189315a27c698c722c6f86f8c7176184378c11322c4d50cf19639c4f89d1622b4638991b6284b50669563242dc5194219e3244d8391765784a8a115e588c716a15e5384d9be15e24c4489b10231c7194a126304e70791126a98a16608e2e4b71c628c588e71320be5f8598b51165083c976172334a50792342dcc50c5324d9)
(br 113
(k 7 18 0x6f93e30c2acb70b12d4538a509f1a237c4c8ab16a5e85a8d12842dcc90b71be2b43a8bb13e2f429cab12e2946497e0fe23c3e8a914a30c508b1146628629a615a17a4f8c912e2945d89914e2cc5f8a11c22a4698c531ca325cb11162bc558bf0fa1d43f89b1be2741464a8bf2f41d418c6724c2dc5391a1be4f85e99631ccf)
(br 109
(k 7 22 0x711ce3587712e224559be1924a8a313a2144d8b70b72cc30ca71821821dc5789512e26c688c91222c4498b31be528568e920c15e588228532dc6186f9a210a3789b0ad09e26c8b0b71623d84d9561a25d87494e34cbf0bb1922dc810589be2b4428b731c16e5286c91a29c6887113e28c558bb10631c3e89b17e37c4999e16e2942b4c311a344cd07494e22c6086f0ca2c4698e70a32642fca91762cc4d84c98e334bd)
(br 103
(k 8 29 0x3444589d1261a43f8d90952e4428e11861be6288914214e558a90a329428c8f0ee1464d87389f31c0ee7096e1b2344408e11361965b8658b92bc479761963144e8b92d4314c105198229c7389d1721d43e89f106668d30a714a1946887f0722042e88f1421ec2749910614e6585393e1f43044e84f14620c9511230c304af18e7484a8659ce2d44685112e2246984b8953a4518c514a334314c118e384b105d196334348e712a2f44b8a30992145d8458952dc254830d1182528a91a62c44d84285b93a17c7389517a3342b0cd14e254ab095384bf)
(br 101
(k 8 25 0xe20ec2786509537c5f827c951d45a8890a73a427c9b06f92a5c85398616a2f4748890fe3644d92e0ce2fcc903c93e0b43088906737c5f8b517230c571a616a4c84f8df13a29c8f07913a5d8748b12bc2bc5a8bd2b417637c27cbd2545688f16a384c70791b20f25d84d0de29c508bf1522d4144c709f2cc4c8d32dc1165683893a1b4548a1112116638499a62d41f4910cd29c648b10b72bc2f45b8c3106379aa1660ce1e4b119a2e44189913628c5a82c8cd22c5f88f0b13044b86b0cd29c2ccc315a31ce7)
(br 95
(k 7 26 0x471323a4bd0562ac5788f14617c50895182132294558e91422cc2f8470e71bcd112e30c428748c33343a4890c72b430cb50e72dc3345d8893842bc749621620ba5689514e10c5b9a610a274578bd1ce2c4c90ad18639c5e8b111e20cd9)
(k 9 29 0xd5146538d51ce23c648930d53a43a49d07717a354cd0e9304b30e71aa448274bd1d2354530d51ec2f4748cd254354668c915a1fc354e925c3447394213e19a102689ce1bc5389505314e748850d124429c428c12742f4b90a7384648748e11ce3543f92e558628b91ac14e748a112e1eca50b31aa548738c916629c29cd5077174508738b92b42cc8f0c927c709a61ce4c81bcd519a17a7389f142304708b916a2643d9621aa2ac28c6a9a21ac354478631662444e89f126334649d217a3f8a50d5166738a10e72e41e4124d505a04c5c8a91426286a96213e7086a8972b4bb0d10c539c7485d08e27c5984f8ee1822342e84713e24c17c4197a2ccd50d325c1666a94e1aa4e8750d12243446a8a71121667485d13e2ac3a90a1d24c8648b317a1542e88513a1d4a50b318227c558893841ac528e72543446097213e204738bd1725882f8c90ea5d8d92bc324588a30693146a8a51d218a354bd0d52842c46a92e18a344648b91fc344a915617a5386285312e2acb30b91d207c5486511225c468b114a39c7089f2541d4648af1d2284bb37c35420cad17a25434cc917208b37c648d51a6588698d51d2284e79bd03e0343083116a1cc2a87a1623d86f94a1d22f4990df1d2598851222ec2f46a8b311e29c24ce906f2144d85292215a688990b33243a4b919c1626a88b2bc7098e19a1526485d8d90f61fc3385f10a34cad12a2944c86a94e23c5c84a85594e2ec5989939c39cdf03c912324498a51461746f88f1663045c85989b3342cc6c90a136538c70691be4a85691a6284984e8cd13627cd91a67496e093354354c714e1d2354d91a62a4314b10df39c4e8c10d924429c9f06296e27c539c216237c579660a516224441966668628d515a2a44689d13e14e668751b26886385d9be344738e12e4c3))))))))
(br 115
(br 114
(k 7 24 0xbd30cdf0e128c5a88b11e2a4384bf0611fc36c730c325c28c890f2244558a10e106d2e45683d11e29c508873042f4b10ad1822ac588bf11e26cc505d1462845b8ad11e2ccc703a9866685d8b133c18e2ccb714a244609a21823344f88f16233c4c8b515e2cc6287d3243145a8c11022742c8c3095264264b70b525c4584c8b720c304750ab31c5f8618992a4174688a90ea598598bf19e648248751925183a8791122741986711631ca50b72eccb)
(br 111
(k 7 19 0x598c71422644b8bb09533c5e8c31d217c671521e47489b0fe2ec4f849116284678af3142f44585298a2446d84599619631c792c4244d30e916232c5499a1523846d86b0ae1f46989313a2643487f0bd1e45f8cd1426a85e8951a63a4708cb07713a074478e918a2d46699e19e34c74922196448138bb1d25985b8cd27cb9)
(br 105
(k 8 22 0x1d23a4c719e2dc1e4e30cf2ec6b96a1fc618950a111233c7199a1d22a4750831965985992e1962b4678b515e2dc638c31326485794a0ce18e2ac6495a28c328991862a4678bb2f42dcdb0a911e2cc3f8c316e2bc6786795a1225e8db14a5c9761242f87d19a20c468a715a1025785696621c458a50a71125485d9261666585e8991125583096e1b6649aa1c60ea1b45294e07a4986492a1526189716a2b43247498e12a448b715619238c990ad2f46b8768cd2ec2f4d530432c2dcaf16a1e4468bd13e16e24c538871962bc5295614a638c90a31ae598658c917a294b90b736cd1)
(k 9 30 0x890ea3a44b8c515a29c488b1192284438cf09d30c6b83c87497a3145389306e3546788716e30cab0b91265d83a4c91862ec588d515635c6895e38ccd0af1c632c648718ce274568d71862a43c8bb06e384528d528c458bf38c578bb0d61cc348890c32f4488419162d4628b71460af204518c312a2f428cb73845f8708b911220c628bb1520f4538ad24c2f46290e17e5588f0950a72a44886b18a23c588d71c6284cd0e33b40a329cbd17e254448b10ba2bc7699217e35c2acc51022f4508ed1926a8528a712e24c588e10973145d85393a1623148307f2ac668c90e330c3343a87f1c25484a9ae1c62ecbf32c2ac2bc911d235c314bf16a1465e85792a1aa4e8518a532c6682f8691125b8499726898214229428c4b10630c648579621864a8254b124c2b430cb11423348b06b3143244586196223c5287f17a1c65a891126314890b71d21d2648b116c3b4489361923b4144b73443445b8e91223d8204589d22f4a90931622744389f09322c238e30b213e3686294a01a56847946658458c315e3a4ab0c31d219c5e8a518a22c5b8b12ec7084a8bd1da38c7485a8c311e568a10a12943247692215a5582e97e17e6882e8bf31416e5a87b1a23b4558a914a3145195e384c131c1aa2fc5181485f32c7086890221c508d716a2f432cc31922241e4274e138c2ac3b4bb3142ec578bd25c2d45787f2c4c113e33c5689b26406f2042f8bf15620c4a8c30b511a648324e924c1544588d06633cb11520ce274cb08d12a2c4bb1da638568e11da2ec658af1d24b87917a35c6a8a717227cb305e95a2ec648a911a28c578a7172284db))))
(br 113
(br 118
(k 7 23 0x1b62fca10db1be528638fa17e37c8b0a12a4428b116e2ec354c30d5186234af0c31764783784898624c588db2d432c578c325430c9f0bf28c2d4cf0b531430cbd07914626c578b51b62ec3b88111a33c628b32ac2b467887324324154c50c5294378711222544f86099e1422fc648fa0fa324488a52ac5989b18e2bcd3)
(br 111
(k 7 33 0x17e2bcbd0d7254658a30fe2745d84e98616c2b46902d1cc2c47b0ee2144d84a94a2a45a85e96e27c538c719e284748468d716e2c44a8a119621c489a216a3a45f8fa1ca4b81f4468972c4d305e8ab0d20cc3f8652fc5b8579a62a45389909712232c8514a15e398d10d12d432c9f02b1865084b966116638e92e42dc244bf1962c4548a512a1f4509b211a2cc5a8af14e2ec2acb912e34c2d47914a364d5)
(k 9 28 0x4298632c1f4971262cc5e8d70d728c244ad11e18635caf0d718a3986d9621ae1366294212232c6b97e15630c5e8bf13e14e21ca3324e511a12e294728cb0ea23c234bd0af2b43485b8a711625cc905b99230c9d0971222945094615a6284e97216e33ce10971c233c6589d1ca3245b8a72fcc10cb16e0fa648bd1363846086a91a192354628e618a508728c929c3245b8570ee25c538e51222f46297e12226c8f04e8712dc5f86d0ea234d70b7344d90e50ad2ac5e8991422a4588bf1c230c6488d10a1cc5185c8d51ca2745f9821926c86c9a2182344428a91423845f8b929c1946c8e518a2642c4c311a1ca7488917e384b70c333c6d96a15a2e4728971922a44e8a3136192618e10e52d4394a108713e23c558bf11a3241fcb918626c5098a17213a6184a9b26b8438c3162254658b30b7384bd0b71ca16c5e8bf1c23145a8e6182354912ece518217e6282d95a1444087b1461166b84f93a11a5786091e1325d8db0d72a413e3945187d2844e87b14e36c579362cc35cc319e1163044889d1d23645992e14a2e46b8e91ca2746d8cf1864986196e0ad146314bf2f428c4e9a208f1463a49d13e2b45b84597a186728cf3242bc244c115a2dc3987d13613c3585d97a314264bf1a233c6d8a92d47098e1a217e3243396e26c6386099e16e5c8679aa17e31c4d8750d51826790e1c22fc9f1762541723246c8271765b9ae146304588c919626c10e658cf0fe2345993e3445d83797235cc50b115e2dc6b8a119e1464f86d09f32c52956394d3)))
(br 111
(br 116
(k 0 0 0x0)
(br 107
(k 7 33 0x5e8bb0da2442e88311e354428991461c42589b1da3943a9561aa708cd16a1c26389713a27c6284e8328c72b4478c53241c4354558c5264c30d12dc314a50891c2658b30ab1762d42d4c30c33143846494a14a5b8d50ed2cc344cd28413e528c30ea1dc598b71a22fcd9)
(br 103
(k 7 21 0xc936caf1a63945e8699761a24585d9361326284e9961123845d8691ca1fca50d11b632cb50d11964784381f87f12e7088d16a5487092a112152708b52cc2d4698e13542bc6a8e52ac3246589d36432c4c9861c229c6884197a324344cb0951bc5a8c50bd34c6ecb31aa5c819cad0ba354598c50671645c8c31522f4cd)
(br 101
(k 8 21 0x2cc9f1b618a6487097a1da36caf07f2ec384950952fc194c30e1097324618bf112254528ed17a34c9d0891da4d84d89514e688618db1da334b50891a236c2d4a113e29c368d918a2ec8707b16636c62887186588468c9186186508cd0cd1f4528951b23447682f8a51762cc6496247821cbd097254588791a617e708bb0bd176648cd1a22d4b92844f8470ae2c45c83b4b505e27c4a8f22bc6c8a71c20f22544999a17a4b8589b610e2bcbf09f2cc6987094a30c36ce52ac156284628b511a5889313619a688a71c236cc7)
(k 9 25 0x5999a364354c90cd26c2ccd317e31c284bb0e11764a84a95e0b334c334851522ec5786a8bb3243249d1b219a4d88318e2543b43a8d50c922c6c97e6d8254af11e2745a85d9360c66386a8e10892d45f8de1c23247f09513a388588af12c17e22cd529c668d31b26886489114a2bc458bb1da1666d86d98e1da1663399a166334970d51b64d8d30891c25f8478af16a2ec639a20d11c2508c912e3f86392a498334db12a29c36cbf1c21b4578769361da6987096619a488648e11da364b105f344728bb2b40d12bc8b14e1ca354d319a2844e8a51522d44185f9b21c26386391e27c14e3545290a14a7281f0ce0ac698a913e2bc4a8a12ec2c46984f9b2274488e518e5983187b3b4b90bf1b60b91b62285f126284d519a1422545d89f1b6334e10cd2b413e4a89115a2743f86905724c124b514e0a4508cd0ea34cd10b91622fc688973642746d8ed1b2384c72ac10e6c8cd0ed324558a11661fc194558d3176324e11721267285c8c7156394549a25b85c8448510e52e4384c91b20cc528b52fc388a31663b42e4489aa172384c70d31c20e6569621c21b22c48b19a1d45b8ed1a65586c8a31a623c2e8a71923b45a8c71261c44a8d51ac2ccbb04a97e24c338bb0ea2dc24cad08d29c384710b21765a84899a1265185b9926897a19235424cbd0f636c3549912a1225886494211e3494634c548649762243d8951621bc2ecaf11e364598a129426425c6a9923449f0b30fa2bc330d317e0ca4b8ad21c162508bb12a20c5693611e2cccd0b32d43242c4b31761a4669722dc2e4668bf1662d4c7314354768a90a1274228951062345e8910af2c43b4c70db2b42c4ab0a1364314558d916a0a26a8db16e3945497e19a36c478c7162364628bd2cc1a43b8871ca14c4f86716e324588769422d45d84b0c51ca428768c916a3d8d90e517a3b45a8a92fc214588ab16a12c488ba1422f4650bf354314b32e4c3)))))
(br 109
(k 9 32 0x7696e2cc748579c215e488a10b71d2254d70bb17c2f9da3442c87918a294508d51c225c7483728c2eca90d718a20c5d8171a23549303d8b7334cb0e115e11c599562244c8339860cd1e4338c517a2e41887b13a32c57891132344178891d2478c90668ce6788b0508ab0732142ccaf1961565c85d94611a284a93b4142528d51663344c8d710c5683797a1da6788912a24c2e4678c514235ce919230cc10b312e3546884f13220c4e82f1922846b8e11d24f8176549d213c3b87495e27c568d506e19c4b88b1da3843189517a32c5b89b1865f83a4b71aa2f43888b19a33c25ce117630c648d117e6c8628e117a2a44e8af1ae3b468893166354a705f8ab3a43a4b718622c4d8e131c2347486797e152478bd1662544584296e30c4f89914e1166383b4c10d233c6c8c70d61f46182f9d2628628e926c264d508111e284628679c2668428c52e4648d134c364428bd09f384548a51121066186192a13658893196196478bb1461b2578a70bb136384618a735c3846689b1ae2bc5d9661c20f2172378a50da1dc35891112384cd0e135c4a8a3176304628e633c36435ca519a3846283e8cd30c314b125c2646786599a24c5d87d13a27c1964d8d51c22c45d96e224538ad2841424d8e11ae244658d514a1c2364a709b27c608892ace5)
(br 107
(k 8 25 0x609824d8c50c12bc304970e521c768ab0c12cc5388d060825394358ed17e314c309b23c3648b03689d166234c1284698c913e24c394284619c223c578a712634c678c50b118a7685f992334a30204458952144f8d1142708728cf13623c4f9861a2498679661a66487297a31c6283d8c71a62cc648971462d4678c53b46695a09d15e2fca31722b4688ed0d1146304618328631742b49d0a327ce51564c8768b30af384698d92dc3b4568769a60fe364518bb16e284558931a67089b0d92245382b461982264498a11567285299a6582ec4c8b51c22844489f19e2ac2ac9b1967283518a324618b711a2ccd50a715e3b4678b312a1fc4e8a317a32c3d8a514211a15e678951022f42f4970b527426cbf1a66085c825c492f44c8770452c45b83389d0f25286194614a2745a9666c86986d12e498488c910e2545188f12e20c4f84f93a1ec3249309532c324ab15e2fcc707f354e9)
(br 105
(k 9 32 0x678578913546884693e1a2588638d52fc17c6a87519e378588d525c1d4990a71422d4488d917e344288c120c558538d515e2fc850bf1aa5486a8c11461e41c84704e20c4b8991b22ac688bb13e3b85a96e0ee16e4792a093142678d112a2ac5b84f9b2528354cf15e2d4548bf12a4d8558870fa6585d8c11562246a8b511e668348a517e2c42ac7716a30c578589aa13e35491136264c53a45e8c91162cc2cc568d913e2044488d19a16e4a84b85996e2fc2e8812f42b4538d91622a4428b716a334af0bf3443346a8d919227c4c94a0ee364598538b72bc304930932fc6484b8b7284cf3843297e22c488179261cc5a8cd15223c648410e92345789914e3040663288d0a527c1786917e14c2e84114e6286297a0e23a4770c11d2518628de18232cb306594a25c6089117a2cc9b0c11d229c5f83b936314458b333c25c4f8c919628c5883197a12e314c106720433ca70b124c28cb5132568568e92543a4568a730c3a4204ad0be2c44d88b196638264e91822c44885899604c244a116622c4d8c92aced03b0770ca6a89518a31c3a4b515a0a73a4d911230c3f88b15e2f4648d11665c8e5)
(br 103
(k 9 29 0xab1620fa2542f893166648cd0588c11524d8d507e27c669421dc4488f0af2b4364648771624b8418990af2c42c4d11921c44798a1523044d83d98624c318c516620c588c91765f9ca23453840895083214658d51522645d8b311a16632c25cc31522e4428831161965589917610a468459626c8a50cd15219a3388b1322ccb708518a2645d8ad1723642f8cb09b0b65f87311a12a649827082849d09b394648bb13210a3986a95e304394c306f2a42c4528a308e4b86191e0cd0fa508970b2324930d11922e45889f32c26c5489d17621c5c8ad0d1304668992fc31c528b313e26c6a94e05197e608b316e1d44c89d1922bc8d3a40cb21c32cc9394394990c93142c86c9aa2c45586f0cb2fc6088d10a1cc5c8cd18e29cb50578bb1327489d186294358c911a3645388717232c5f8d116a2cc458c518e5e8568c91d26c8cb15a3243b8e914e0fc468e10f65f85393e1c24286c8cb2543046b09d2ac4d8c514a1661965f8c918a2b4e509716616c5f8a115623c6487b2ec26cbd0e517e498658559b2384748c517a418354bf15a518c30a517223c7098e1961ac5f8a117222c558c318e2ec628852d4ed)
(br 101
(k 9 31 0x16a2ac5f86d2844484b0b5364288569022ec364d10bf2a42a4950d1294518b30ad2f42dcc50bd2646082487f16a22c2f8cd16e28c4b8bd14e1b23784b94a1b25f8329a26181f41564497e5388716a174358bb1662bc688710ca3145e992728b90c11b21b2578a90d92cc29c790d919a468608d928c648a117e13a498629760cd364630cd12e5b82b4d921c689c212a24c5b8d104e1ec508b923c30c6889912a2841d879192194498a91562dc5e8bf13a2b49f0b73345489925c2fcbb0da1443d84c87617a338669c213a364b90e5244334728c612e394930b70cd2f4950cd28419c5b91a11a5986c94e1ca438c30bf19a27c5b8630cd3645c8652941fc274cd0da17e4b8330cd15c598e10e5244438c315e2e44f0af0673647298a0e6274598b91422dc328c311a6484b87315e2cc628cd1725a84f8e11321c24e8a10c52e4274bb0e129c3847f16a0ce498e531c19a4f8871222e45f8b715e30c648a5156479d20c73a44786f1422cc338791162b4618c90e9364668a3182588728970a52fc588c10bf2ec2ac7909117c5988b0c13843845d8911fc25c8f146176384710e5314364ad0871d25a8688d91c22446085f9462cc6285d1d22d4af0ab0c1384688a118a5c8638e524c2dc2c4a10d92e45f85091a2d45e8930b53a4388ad12228c9b05f9b23945184698a1b23d87096e2c42fcd10c52b4530ab11e19c5c8b315e3145e83b1a224c3f93e0831622dc468a5284638d91661b25c8c53542e45f8610da274478b7176344578c51263943944c9422f4558b11d23e8728b530ced)
(br 99
(k 7 20 0x648d50f628c284359a233430cb31361925585c98a0fa5f9ca2a4468b512e284bf1862bc588b916e2cc4a8a910e3642cc5b8bf1aa2eccd0d525c30cc109d2d40e6468ad15e25c668b916e16e4e84296a2ec2e4234cd15614c4b85d11c2445d8a1264c93a45e8618951222c4728749b229c1aa489a215e4c85b8d1304568b90e39463547486c95a294428951ca5f85696a768e1)
(br 97
(k 7 19 0xb70d92e42aca31822b42dc608c9344e51622846a9ca2b416ca715e1942745f1722c45b85b92e1562dc5693213e5f8b317a1262dc5785f13a6086c8cd1826a9c223c05f2bce50af3145e85e9b21b24b8b70972a45086096a1b26a8729661aa478bf3a43947084299a13a6a83849d28c3348f0cd2c4408ab1722d4ed)
(br 118
(k 8 24 0xd119214e26ccd0c123410ca50b92744c89f1263946c8c9234708d90cd27c478a51520b9284629aa1aa458748b92742e4649560b93a49317a10e314ad0b9394b30a11aa3a4558fa1aa358324e9254182344cd17a3946c8d528c588324d90d52cc688990b3234628930b33a43a4688c51aa5281aa4d9b22cc4989514e3143b94215e3245f0b31527084d8d12ac1b21a26490a2f45684d8c92843949509727c3a46c8e12a4364991621b8668d11c2364598d528cb70b709d182748509b22bc3189f0f21b2708578d91c2538384a520c7284e9a21a22dc8d0e924c3446c9461a2364709561422bc688ab1ca2a46498a1c225cad0d919a5a9761ca28c6a8d10368d5284d90d52bc5a83547914a2a44e9721365d85d8a11a23544e8af0de29c558b13a424c458e1152254588b9176294628d115e3a47d051176384ad0d9264bf)
(k 9 33 0xbf16e3642fc5798a2cc314388a517a3542accd24c2ac6c90e17624c6c8d528c314668d529c3046c84499a3189d0559762e46299219a5084992a1bc3649f1a2182162628d9069172364d50b91b25e8334d12a43645f0e12641365c8629c2364af0af28c3443e8ad2844e84985f15e2dc5e87b19229c2e4568e13443245e982182528689425d8890b70ba2bc1787711e294568d91922ac6892a15a3045e89d1b2294668ab2cc126708a116e1aa4b87b0a1304304830a1244384a711e1aa5d8a30ee3344a85b88f314384608c53242dca90d918a5a86493a14e5285c8c91125e8648e12ccbf39433419c5389b1a225cd915a3043849d0d9192384af0d11aa204608ab14e38489162192334e50ab0671062e42e49b334728b116a0be4b85c9660b33349d0d6284708c92dc166728c508116e314578e11421ac5199a2a46a8a524c334334e117229c7286899217a0d43f8851c228c4885e9b23343996a192508728cd294384a906c94e2ac548e11365784d8a51a229cb72ec1b2528e51a238448932334c50b61cc3688513e05c3a8d10ce1f43588912219a518a514212c2689d0cd304708ad1522f46a8b113229c6c91a0e11566286b0ea1cc518670c626c508b70da25c24cbd152344418a717618a2f4e50bd19a6a87095a19a5c8b10b90bd2dc9d0d11ca3784d8a116e3e8992fce9))))))))))))),
(br 118
(br 85
(k 0 0 0x0)
(br 113
(k 7 25 0x2fca30c50a532c5998212e2c85994219253853972146568304d326c498bd0bf1aa2b45e89b37c32c25cdb1be34c5e95e15a3046f8911aa2bc6d86d94e31437cb92d42fc698fe1ce36c5689b13e2dc6297613a2545d88313624c678c912229453986608a908e0542f8330da214328af12e2d44c88d17e0d25c8bd0e720c498a719e2dc618bb31c2bcd1)
(br 112
(k 7 29 0x142748db0e23246b8c314e264588b71462a43e84b9761844a86d13e1e41ec5b9ca2d45284b95a1465c8489660b32bc1949b11e2d44c8a913a2b45c8a33042bc3c8a332c2a4cf0c10872e45289715232427cbb0cb2144c85c94613e5e89b126284538cd16a2c4d9)
(br 106
(k 7 19 0xf62c4589365b8e714a136608990fe2546385f9a215e364688df2e431c4d94e1be6d82fc870f629ccf0bf1522745a8430c62dc5388f09d334568a519e31cc318a6c90e508b90c63047386f0ca10c4985499e1824f86f9b62344c8ad0c331cb30439b233c2bca116224c5985998e30c6299603d95e668cf1721b65a85792615e648b113629c548c31a2314e9)
(br 103
(k 7 25 0x509761742a89f0fa1cc5f8a334cad0853a434c549920d31922d4a11fc34c6d1163144e8971722dc3243243a45b14a27c9b1b60da2dcbb18a22c5c8cb16a28cc112a1523045c8b516e20c5d98e1362a4608c918e314e50ad1722d45089719239c5389317620c39ca30bb2dcd9)
(br 99
(k 7 22 0xe52e48d19a2bc32ca51761ac11a5c9b226c4786f0cb1466885790615e1ae4596a1626982c4851722d4528cd30c5486898210634cbd0d917e214658d7102394618d117a5685796e11e18222cb10da344328af16a2fc4889b1662ece707398216e7487f17634497)
(k 9 29 0xa10619426f91e6484798a1a67481ece91be2fccd16a0f62846d8b517a0f66593217a3c8578620f64383d9ca0cd1ecd90d91ca5b8628cd14e46823ccd2c42bc910811ca5686c85f0cd36c3a44c8bf0a21b4bb1ca32c5a8930bf19235c5d95a39c698658c930c9d08f1be39c568791222dc9b0bb1ca6885f8cd08f34c4885d93615a738c51a230c728b51ae5486f8a1036134188e712213a5b8ad1960cb20c6f9b613a748658c91e42fc5b8a11ce6c86b8b717e1e4a91a24b815a3f9a615e30ce519a07b34c749be142344971b20d32ec728d119a30c6c89b0d62b86c8df2a41b2658df1d2588618931be3344389f1a23a4d708119a6d86f86996223437cd712e3346d89f1a21ac548e9314284658e91b621cb50c30c32d4334b11b22a44f8c512e26c264ad1ca142688748c335c8f01f9d224c728c31a64e8659ce528738cd1a63945f82f4d319623c728b51b2408c51a230ca30d717a1b61bcd30df3342b4970ad234438690db31430c8f0df2dc2f49f0d30d72f434ccb16e4c86f8369a635c4789d0ba2dc710c33945f86f8cd0d3274728d72a42b4c90a10952bce90ad1261ec5b8cd1d227c519b2122324e72cc1161ecbf0553a46f85097a264528b116a314688e715e17e122468a116a2b4688e91ce264499961be3a4c90a326c2c4488a90bd3945a9860e528c669ae0df1ae2d4688c528c748c329c6d97213e364438a713619a6885b9ca2e42a4e718a08e314728d11522c47397619213e5d8a5162748364b718a344538a517239c4c8af0c40bb2bc5999a3942a8b11b24683a4cd172394334bb1dc2dca30d92b45a8518bb1162342b8a517a25c508e516a364598af32c2940665095e3345986f0cb20c5e8a336c2b423c528cd27c32cc511a18a5986b1d20ee5086489f1ce5387489f15a1ac9b07710e6d9a637cc1)))))))
(br 116
(br 114
(k 8 26 0x2fca512e658d1097364364a30bd26432c9d18a23c25c9b13e354638619062b4588eb08d136498588c519630c5987b1d62fc3acbd13e15a5d8d92bc24c6c8bd17e3ac549721362ec608a912238c6a8c71963ac31cb914e2f46c9421962f4598d11b231475823ccb2745888908f1d6538d50c32ec5c8c12d429c478eb1c6304588bb14606522cc70cb0fa618b913a33cc90b718e38c628311522fc3a85b93e1b44b84d8eb2f42dc639721522dc910398eb1149d0c52b42fcc114a3443acb3192668ab)
(br 108
(k 7 23 0x5b8a514626c5a85b9061ec5d8b3126254638d518a14a5686985996a3146384e9aa18e548628d71342d4bb0b318a4a85b97a2b48f1ce1364c85d8c51a636c5b84696a17a4d86b92e11a5c87b1261b6638990ee39ca716a0e8531363ac6d84496e24c2f4bb12e2643885b90216e3b8d50b72cc658ad0d731c34c5a98a39c9f09d16e668ab)
(br 102
(k 8 31 0x1c232c508471262643d88f12a34c308e70d33543b97628c2e4264812dc2ec254af1fc2e42f91a1541dc5b82b1062b43d8d5172294b30d32d42ec6d0468a11364e95215e2cc4499213a1325d8b70aa1847087d1260972ec418d52bc368579822845a8a32f411a5983d1121f438865196196378eb17215e5b8610da34c5a89915239c4a98a17e304698bb0e2384548cb0da2f4738950b32dcd103a88509e074518a10321443b84526c5b8428c912e39c2f8170861a4bd17e2a41d4710c91ac26c3890627c528d5166678e307195e32c70875126638ab)
(br 96
(k 8 22 0x19230c344d71260de6984d95a2c42b4c706f2344e8b90b92cc6d85698a38425cbb0539161ce698c51d625c5d8c71c22cc6d93e192112738d70e729c2c4418790e2284448a70e1214b505719422c5d8c71f44a8459b61c26295e378ee528bb0ca27c3d8b913617a1e4810a524c294184d7186568e31b614235caf0d11a429cc918e34c2744d8d70c228c718c912a31c8d04d95e2146d8d32c4cf0518933844f89b11a344698689ae25c35c9d0d70f2528469523ac11a4299e136588429b65f8ab)
(k 9 31 0x33c35c9d14a2cc618c91aa314314d117e14626c29cd11b6354648c52f4eb0d71865683ac9d0f2234508ad14a30c418d118a3544b8911c635c308e7146384a901f4a10c933c4a8b9196338619ce2fc0c85d13e1c44c83398a25c708a915a63867858926162348a10b939c24c710a123c31c548d61723d8e10c31622a4a513e15a39c509a21322346b8d517e2c44a9361a2658758d51522645c98a1aa284db34c4d18a35c1a8e70661d66484e9b61e42544786f1ae568588ba0d731c771661d634cc30a118e1625b93218a398970d318a32c648588c931c850c71a6166628b219e35c1680f0d22dc4b8e727c538508c31922cc4e84685f31434c9112e6a8628491a64986d8c511232cbf04919225c4f8791321cc3688918623c5b97a38c7095e08f34c6a89308d294628b90be1a2758e31660a72bc4986b39e07c188a91721d42c4d331c34c2bcc718a3445993e11e708488cb0e61c45389f1ae2c4108c51aa23c188670aa26c648e11a2274518a51523f8bd1b65a88d0fe39c528a313627c6987d1120f46196a33c2d4698d509a2647196236c34cd11c232431c738db1363842e4d3192294618d53143145a96e0a131c648a51a6344d70d31ae1ec3a8e10b238c628648d539c528b912636cad05a8e71623545b86d31c598c30423241e8610e633c278ad13623c248e11b65786a8c719e2bc5686a92630c39ce31c216a6b85799210c34cd109e32c850d715a4b8468ad11e1fc7189912e35ca913a2f48b075952344538bd1361f4378b917e32c24c678af14232c3789f1a2698c90bd2dc1a65b8d52d41526a8a51961b4618bd166738338bf1b632c3f86516e33c2189d1ce3449710a1aa638e31c25d8ab)))))
(br 114
(br 111
(k 8 29 0x2d22cb90932fc3681699e2544b8169423140b44b88b32c2e48307085a478168a32040b4708b91662fc9d0d521c24c6a8cb38c2bc8909f1866b82906a18a2a46d8cb1c223c224d117e10e2fcd519e2c8658cf1722fca50db1c2344658bf16e1a26785f93a196628c31bc28c5c8af09e11a5a89f09328428499152294c90cb0cf2a46d8c91c22dc3247397e15e4b8c51ec354648cb1ce36c5b8d129c2a4618e31ae344708bf26c30c4c83d94a39c628af192384284d50409865c8b72f4284648a71522f4738c51b61a2568bf0b92dc2b45b8bf1ce4e8b31c6588ab)
(br 106
(k 7 20 0x24c2e4b71ae21c4a86d9161b66c88f1621165f87199231c25c234578a52d46685799231c3786317a2fc6b9961962a4cf2f46d89514a2fc2f47510e2644786d9ae1fc548a718e33c9b0a719e31c2bccb0f23245c8c13441c4688490c638c4d8a716e5d84a8c110e2a45a8990822344d85f9722dc5087715a274688a5384758ab)
(br 85
(k 0 0 0x0)
(br 91
(k 7 20 0xbb1b232c598a91a21ac5e86d8689622b4488a91965085185198e30c659ce0d925c6591e17639c6184b15232c478af2642847398219639ca70d11b618e264af11e468618d919636c738d11825a838cbd18608c3d8b311a2542f4b90bd32c548b11825f8518b51b21365f8c71666783685f982244308d118a29c578b117217a4d8cf10e264cd0c31722cc6d88b19a2a45a87b11e29c3c8a3142708eb)
(k 9 32 0x53234c51021ec7189329c508691d620c5a87590e1924a8548e32fc1cc7597616a0e66495e19224c8f0b51dc638578c91b21743d84d19a1f45e9660ee234548630de2fc23c87294324d10bd1426b8548c917e30c6888f0b52942bc6d1763147599e10e2cc6b8c715e33c419b61662747588f0c9224408628a922c2fc750c91525285a9a20a24c86199a25c6386d176739960be2cc30ccb1421a42688d18a26c6885e9ae19a6d8bf0c93846786d86d9ae204658e70a734435cc717e33c7094a13230c4b89b18a3846892a1ae26c708a71ce314b10cf0de29c5f95218a39c5d85294e2f46b8db1663445491e2d4759821825c86b8369ce1664e87d0fe2547086c83e952344638c130c384274c331431c7b04e9361f4b90c505f30c638b31a22e43d8b132435c649c618e26c4b8c11923146586d91a1b65985c96224c6c8e32f42c4648589ae2947399e1920f6708cb19e2cc4e8d718a13624c159b21ce35c6481b16629cc11c65f8eb28c384738709ae344384c71423343f8b50833141ae384739460565f91618a304cf0d719e1d43f8b91ce4d86c89b13a1f4458e129c344648cf16a1f463976146314e30739466d8eb15e4f8678b50db19e20c4e8b5122618eb0e21fc248991a21b65086d8d11ce4586896219e4786d8a11a232c7598e1321d66899a0b3132618db1d6284a90548c30a6658d91463343f8eb0d62c4c50db27c1666d8cb1423ac6c89313e5e833ca118a3ac5a9761863446d8bb0d6364458c11522d4b905893230c30ccb0c22e45783797a0fa678b513e6b83f87588d31c6d89d1763046c8c516a718438b31a225c548d714228c2cc7f13e3ac2f48f12a304668bb384ad)))))
(br 112
(br 106
(k 7 25 0x12e19e5b83b1163142dccb0d324c4c85494a23c4387319e4a89d10e25c2789311a3ac6f8a91822dcb30b717a53816e5e9222e86f8679a629c4c8c506d1d45b8a52c429c7196a1622dc6597212a6186c8cf1ce196758d311e264618b51c6568588589be182678b30d62f4488b51862b4408c513e25c6597e1a6274284bd1b233c608e3334186609ae1be688ab)
(br 85
(k 0 0 0x0)
(br 98
(k 7 22 0x2045189f0da2cc3c8bb15e1ae5f8b324c7384b0ca1025a87d0f226c428b10e32dc1a45a8b32bc0e24b87917e35c5b89b2ecc11922e4688db17a13e0ca6b87d1b630c468850da1bc5d8b315a1e45e8e719a6c8254718cd1362e4b71262cc6083f9462c4538bd0fa324eb)
(k 9 28 0x4e9520b42c89b1723044287111236c5899e18227c5c8a71b621c4987d09f1b6518cb35c35ca11a2142152538cb0d12bc588548752ec1b2539720d23246b86b9761fc850d91a22a4970671422c45c9666f837ca91c62c44489f19625c6796e1be2e4588548bb1c62c46f9821723f85490e1624789b0a3244508d11927384e85486590a27c5987133c39cb11421ac3acb70c92346d8588cb19e24cdf0cf1be4785b94616e4c85f9a234c953046b8db0df2e44389705f234228548d71243247f0bb2242548f04d9824f86b922176538af05914e244478b90ee658659421523d86c9661be7584f8af182698e31a2529d6599a613a6b85491a1a61886989a192528630a926c34c8518615e2dc35ccb10a134bb0a51ae3245087713e32c990cf2e41d41d4b30926084e9161ae13a6f8cf10e688548c10b72044d88b0c12cc618d1174304e30df28c3444289d1c64a8608df0a31ae698eb2c4324508af0f6174478cb17230c5189136c274248c909a284458a31622544786f1c62944d8991226c8678d719630c6488f39cad0bf0df2ec5784a962284618eb16e1ce15a578b71422945d8579a62a4e30a51be68837cbb1a23f87389f3642fc698d929c6d96a1820ea568c90f21f427ccb16a196508b10c111e1a4428b11363449505693e3646892e182718b90ad1a6344338b519238c4d97e1826186c9b61960c92e4df1365382ccc117e2d4658549b629c7196e1be7397a0cf24c5387311a17e5e89915a2046585f88123c5186598613a34c678992845a83d8b70770e6678b52bc29c5f8a91764386984d8c32bc25c9d15215e5288736c32c37cc117e14a698990bf23c30ca10cf2b45a92a17e688479b238ccd))))
(br 108
(k 9 33 0x6d8e31121bc2c87d2b44a87597a29c6382dceb14e36cc51261d65886384c9d6508718c70f62045e8b3106254628a11966f8508eb34417a5b8c518e25c659ae1a23146f8cb1ae0cc6388914e2545e91e18a37c6889b1ae2f44a8c730c32c27c5b8c337c498d718e2ec6d8bf2e43447599e3c82f4e314a16e114569d61be3885b8bd17c3ac719261426a8759b633c3543acc514a6184b86a9d633c688c725416e3544c8cb3ac850b71aa26c9f0b70cb1866f8a313635c439720ad3145988d17633c538e31866482545b8b937c1f8391aa324678db15a27c4788513630c6d07d15a38c658c91ae30c5c8cf1aa5f8ce0bf1e4b50c516a294438951aa29c658d719e23c6188913e2e46f98218a1c66b89512e3445883317a3546d8b70ea23c618a117218a354528cb1322b46d88713612e26c4c97e14a4985f9c61c62dc5e87735c16e6b90610225c529921c62945c94e172284499a26f84a8bd33c6691629c29847986354508c512a1ac598831261f424cb11b619e4689b1921aa36c993ac10a5f8d50921ac1588b0d23043a8ad18a378758cf1aa2646089518a4f8539ae3445289717a28c30c518649162543c88111a23c498390ee264324cf0de1ec6d8599aa1b63549b0871725389f0b12f44185e8b9162528618b714e2f43889f35c2f4509a26f8628ad0c90f65b89714e2c43a89b14a24c4a8db1aa304314a11a271867877052174508991ae27c6289b1a22cc528c91aa6f42fce31722f4618db2d49d0cb1ae0d4688b117e234648d50762e4618bd19e23c568db34c558e7)
(br 106
(k 9 34 0x5295e698930318bb2bc5b8a70a73242ecb31322a4628cf304304bd1567189f11e2d46b8bf16212a2e4688d31ae0f2598509361a238c5c8a92ec33c4394e17221cb5054976528528c516a284b10b90af2ec4989b12e30c528b31125f85c8c51a2294c90e31764f8588b317e1944388d13e344178a71766d8ab37c34c5b8b913e3445e8a916a23c538b117e3146792213a36c4d8af0862dc488c906b86b1426898217212a598b715e1c45289319e2a4459a64f86d0ee2c44985903a6e44b8910461a4358351062a46d8871ae0ea598bf0d32742a4a718a16636c538832f434ccf0732dcbb156738378e712a30c5589f17a25c6b8db1422345a99609b39c548bf1922cc6288b0a22743287710e1cc4f8ab11a344508b112e35c5a8bb1b638cad0e704c8bd39cbb13e324568a11562cc5f8cf1ae30c5288d1b60f636c5588112e27c509be2d47199a14230c6d89f14e2d4688ab19e638448df0a931c2ec6106620c35c6f0df2c437c850b72446985097a1960e6598d31be4a8598d72342a46b96a11231c5d92e16a5284f93616a668448bb12a4c86698616a2dc668b118e1dc5e85b93e1324b86391e5685e8c71522dc7b04f90e23c338890b7164408391063345e8c718618e4c94e18e34c5d8910f61242bcb714a194224a114e12e6198a1261e4648a515230c5984311a1cc4489d11e11e418488c716623c4a9421bcd11560492ec658c51a61b42ec5f0ea26439c488cb14e20c4f86d2f4648628991921846588913e568cd1522ac5b8971fceb)
(br 104
(k 9 28 0x18a608b70a127c2dc770c729c4689d0e61926983e87328c6585b8c525434c870b72f4e30b71ae5889919a2fc5588f15221c4c8b72243585b8da1d46284089d2842743248126c26c398830f40e6588fa09b18c5b8a90ae1ac328c50923489f08924c324ad0fe1b62f48f0c90a716a578b911619428c7d11e1bccf08935c172698d71422d4678931321725e9c61162843389331c34c4499a2acdf0d71a62d46786d07620c648bf17632c5588f152274b30af0c7304518cb17a2fc678ab152528518890af14a27c458a70f2698368ea1fc2fc5998e1823e8304a50b714e5e8d7192508608a32a434c9d18a14e4381fcd30de254609960c72dc9b08b2c42dc990229a626c588c50fe274cd06397e29c5885709a2e4548af0760ee458c513226c418b31ae498cf15673829c491c61b44a8bd07397a3246994618a33c910a723437ca10a723c27c750fe31c1be339761925486d90e30c5286f83186507e284af18e21c628d31462ec478c32b42bc6d8cf1ce2f4478d314a10c6189110e3486d8c714e28c478c31ce4c839ca32cc5585e8af1c633c6d84f91a30c4c8b31be2acc10790ea2ec448cf15230c1f8c71922cc5597e04530455889334eb)
(br 102
(k 8 30 0x1466785f0d62146b8699922dc5389115e2745d8b10bd0d3146284438bd29c4c8d71022e4568af1626082dcc11461b49718a0bb29c5e8549322c4678c530c0f462825902164618d71322d43999617a13e2f4228851061fc3d85d12232ca71623146b8af23c559ce36c598bf11a294073114b715a2d4498c51662c4618a51922f44c8550c5045126538bf1662dc648cb0db1963245e87d2344c8c3304559d60cf1ce2fc468d719229c4a8b70a136cd31862acdf07395e638e3)
(br 100
(k 9 29 0x25c568a51162d413c2dcbd07a25c538930be2fc338cf1766383393e19e2dc4487918a27c5688b2743984685b93e32c679a6718af1320822c42c4cb0db14c3289f19e28c498b51521a61f44589914a2c4c508b1b64484b9861b62ec8316e19e30c4490207e34cbd0cf0a632c4189f1761b4b909711233c6987b14a2ec3a8a31524d82b84d99e142498a318634c328b91622f4ad0bd08b274538710ea204d70bd1361545089331c3146b87d172264518548c61b46389311615a5e8a716e5f9be31c751361527189f0bd29c22c550ce13e4a85186998e6784f8fa12a5b8b91321b657822ce319e488308bd0aa2445c8cf0fa264578cb2242246389f13226c5e8b60a931c6d85d0f62e44889b1862bc6587d13234c850c715e5883a8ad15e0e43289117233c3e89b132498718cf16216c338af17236cb50b71cc31c6189b1c6254398671962e46789925c29cbf18a7385a8569a62e4388af0ca264658b717e3043e88d1762946b96619634c184db0d32e46b85c9be1c615a7390218e448638ce17a5d83a8e31224e84392a17a37c2ec4913e35c368e30be3e8658d71b631c7196a0be34c469660921d4738a326437c548bd1ae2ec718c725c1be2f8e32fc12e7389d1ae2bc5f8df1462cc5d96e15e12a5b8d71a62cc7398a758ab)
(br 98
(k 8 26 0xd2658b927c4e84199e2cc3f8b11ae1825685896a2dc34c7d0b107d34c8538c24c5686094627c6b8b119e1f44d8a916e5f8718d7162204428651662745c8bf1a65e8c311e2bc264518679022f4448cb1ae14a698328992cc30c7d0c31524386997619e5789f0bd2dc28c6189f1765c8518cb1a62cc5c8a92c4df14e24431c528b11b627c508a913a081142294db1762fc499be13a5c85d9322bc538274569962245089f0bf31c6f8b111e29c6b8af3041e44e8bd08611c2284b15a1b6458bf1ae23c2d8670fe33c578bb1122945398673824cc71c61be678a706d1362945a94614a5d85895e1c62c4950a52cc234254cf1ae1745096e1c661828c419be10c468a70fa38cbd0b11ae2f4619a6758ab)
(br 96
(k 8 29 0x24c9f1062b4348790b622c488a311217a6b8990a92ec4b8b50c327415a619622fc2a4538c71622d418c950a930c2c44909d2643e84f976659ce13e5c831ce72bc4689b19e1722fc234db1321327386d1622f4518639522cc39cb7176176538508db1ce2a4438b709e29c4c8c71722ecc308d1ce4b8568b726c2ec9d03e8be2344986d1426986d8bf1862a4388d3136679c61b61a6738bd15e26c7186992630c23c4a88d1362bc6d8a51ae27c4999e15e39c4f9720a932c698a516a2f4418c31ae538588791b626c718a71724c828cd717234c718c31ce1e4b73ac558df)
(br 117
(k 8 26 0x18632c7385a9ae16e6d8bf0b538c38c8106b9c65086d8e31a6518468c71fc1be679261c61c62fccf1a636c950b918e4c8448911422344a899102218678b51b64d8638bb1b6568678e31b6154508d315e244a505b99e1ec658c71c628c618da0ce4388f0e31965982ecb91c61fc7383d9ae2b42fcc311e264598539b626c2e4a51a64e85a8cf10e2444d8c71a61724a8e714a36c6b84910223c5f8b31325486f86389f32c33ca90d22b4738810a913e5f828ccb23437cb30ad26c2b45093215a6d833cdf1965d83f8df18e26c970569b637caf0b90df39c4f8931b65397a176196678bd1421445c8738cf0da204538fe18c39cc316638c6d8d70c718636c6791a19631c8f10a29439c39cb30cb38c5c87b0b336c5a8a717a6f89b1a617236c38cd70c62cc6f8c328c39c518bd18e4b86f8af17a32c678d71325f82fcdf1ce1764788714626c698931ae1967195a588ab)
(k 9 34 0x10a35c5d86995e24c30c569962ac224718c317e0c338c5f8810ba33c5787d22c37ccb0df28c33c750b92dc478a70a325c31c9b0df2d44f8ab2f437c2fcbd1762ac32cad02ece31722acbd1962cc3e9ae0bd35c5f8cb20434cb504c9be61838cdf1a62cc5589b13e1f45383517631c790c71ae388658ea09c1d8cf0f42e434ccb15a1c430c6d10c38c2acbf1962d44f8b30ea33c38cc71ae3485e8bb16a35c55897146294678d324417a5f85e9962ac244c30e335c38cbb0df33c650671fc7187304222c4b86b0fa1143a88f17227c6389b2f427c3d0e229c518851a6244578ad19e2ac5b9420639be6182844f87537ccb15e26c368a70cb2ec37cb70639be5a86f99e0b437cd31222cc558712541c615c3b88f12e27c5b87b0522cc208b514a29c1eccb10233c4d97a2bc5689107a2ac5d8d327437c658930aa2ec638cf0bf274698ab1ae54817a30ce314232c439be2445b8d70e32b4348a918e2d4518ab13633cb10b915a6d8698cf16e26c718c70812bc35c8f1b619e38c6d8fe0ad26433c8114a36c34ce30c319e418bf2e431c718db22c14a4485a9c62746d8d719e488678679be31c478d22ac37c698c719623c5593e13a2ec639621864b8718cf17e1a44f8b11763a82dc26cad1860fe5186189e1945982b0e62d4d317e2a44f8d71c61462d4cf0d32ec2442dc519422042a8569862d44f87b17e2a45d98e25c5889d0d31722cc34ccf0da1ec548ad16a15a638bf37c5597a19e2a4658c71be30c5886d10635c4b8ab24c0b71d4d329ce7))))))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 113
(k 7 21 0x16e384608b91be344638c9142678c71661964f8bf0f615c194d10cb11c5d8d90951f45597a1be518658c11a612a2844f9be3846884a94e28c478ab1923646b8b721c37c508b71a22c4a50a730c16e4e8a311634c548b118262813e4597e294324b70b718e5c85f97628c37c4f926136294638af0ae17c4e8fa1a2418688d92443246c91e15e6b8469623842346b98a5685f85e8a11061f4cf16e3646885b92e2b4648b915631cb5)
(br 109
(k 7 25 0xd25e8d115223c738df17213624cad14617a6088712e11a304b70bd2846685e96615a1d44f8e71b22ac6699215a324bb05130c2f45698e1861e44e8af1721bc4d86d14e2f4698cf1d2304b10bd0af2b4538b713a16e7387396628c3a4df1862a46093215a0ca5e8e719237c638b119a0f2508338df0f25994a0bd3a45685696e2c4378c31a6304bf0b90a711a428a1176254598cd12e31c498c912226cd7)
(br 103
(k 8 23 0x9b3a46f8cd14a2543f8ab1861625d8a109939c2c4a316e1d215ca90df182468d90b92d439c5a85c97a2943a4750e92a42f4af18e2ecd10af126126528a70ba1ac558551422744084192a3343b8bd152628668748cd2844a8d31361065e8e72fc2fc7483f9622ec6f87313613a5488709d172238610b12bc5b8a30453643a47709f17a5084f84592a6086196a6587388d19a1743b8c515621c2bcb70f22ec4d8348cd10e1c45389b3042dcbf0c11364f849879182529ae14a2ec1dc9519a13c284bf186234418d318a2c4e1)
(br 104
(k 7 25 0x2a4498851022441a86314234c598294bf3a42f4538ee13e518628bf23c2d48d0bd2e42f4bb15e0f227c5c9be12a17a538e711e314254b50b524c2f4770bd1ec5c88d1465583a85797e2f4378a51a628c8702f95e568c70bb13a3043588b0f22d4638ad0ab16624caf3542944186b1521a4408ab1221fc274a713e2fc668b30d52345c9860be2cc4f8c71ce2e40a86514a176248748df22c1ac3188634c31ca917e1d4c9)
(br 93
(k 8 28 0x1c23643c8c90be16e6b8a70de2ac348e916627c238a11722a42a49507914235c5e94a33418c7097e0af2dc3399612a588628b719a31c658bf39c3142c4ad19a6186584c8ce1e45f8a51461dc7085798a18a5c83e98e2a41e46d26c13673865156254508b11721bc618c51c22b4334bf0c51c2338629ae4e8364af0a5384588c30d539c488bf19a1aa3345e8ad32c648fe13224c708c91722bc2bc5e99630c518588e11963241d8b91aa30c431d2244df)
(br 83
(k 7 23 0x18232c1c4b71221ae3288309216e4c8a30f219a588af0a937c1823588f19a6a85e8650fa4385b8bd38439cd314a17e3342c8e71466183e98e1aa3344c8791c2244578df17e28c354d318e1aa558d725435c5e8c71be5c85985b9b2214668651523044a8971a61226a8c717a6286b8c50662cc4587908e2dc5287513e1aa5e87d17e32ce9)
(k 9 28 0x1722b431ce711e2444385697e3042f4af0bd2943544d9662dc2cce9186324518e11fc6195a13e6b8b309f3a439c599961ce1be658fe1962d46a9060ea328bf1c21ce3a4af0f613e4386b8c72e439c5986b1ae0fc748870f62686d0871720c6748b513e1bc738b32f42bc5e8c7072384608c316422c638ad1723244f8970af34c6f8e90c71be39c4285f15e3a4bd1aa17e7092a5886f8e91723b83f88b2a42e4598c91ae2d4739561d23545b8258b611c6385b9721ac558b51421927386a91a18e28c5992e1d22e4770b930c418a918208d354648a508e1b42a8a91361ac5685790e284618971826982bca31662c44a8c90fa708254a31a6324d731415a5b8bd17e28c3f8568d717e2f4670b51ae2fc5491e2ac19c3f88d07a1b45e8a91222b4c505696e35c468c313e186508b91622fc5e8ab22c739b21661666285989f1961d45f8ab0ab3147085889f11a619b225c738c10b317e14c648c11ce5e8478b317a25c5189f1ae304738cb1dc2f45f92a668658df1aa2a42a4870de2343c8619022847486596e1863a4bf14a1524d85f956172234d709f186234388990a62846b8e114a6686596a18621c348d51d22c46b85f8fa1ae4685b9321bc1dc3d96a294558e11ce6c82acd915230c418e13142a42bcb915626c5088718a2947397a34c9d05496e3245686592a196588871462bc698e90b135c162204739ae2bc618e13141dcab0d713e2dc588e715a2bc9b0c516235c970d31ae2c4a50c515e37c23ca912e1dc528a11ae2dc27c5b99a10a6196613e04d354e916e1aa2545299216e738c31966385989b13e28c708d50b930c558971ce2b4d904a93e2ac578ad0af3a432c9709f2e45285c98e1be628658c534c384cd2f493))))))))
(br 115
(br 114
(k 8 25 0x9d26cb92645485f8bd384458ab14e15a5086d93e1f430c850c325c30c8904c9722b4618bd14e608578db20c2dc6f8bd20426c910bd2c42044d8bb0a72b4608ab314304cd09303a9266087318a166458cd0651bc304ad1460fe4b85993216a5b84c8f626c388264512041f44c82e8f625c5f8750a228c9d08b1223045a89b2942dcbb32c1d4598e11961464686d13a1e4588a534411a658bf16a2f41cca30bf3044f8a10ca2c46688115e2e4c90d116e32c568db15e30c4f8234cb16227c891260be30c5b98233422c608a132426c708e21925e98e14a2cc568b517e22c508bb1562c4cf)
(br 111
(k 8 23 0x2bc5f8e90b32e43a4b712216a4f8db0a734c162204358be2e42d4490de29c5289f0ea34ccb0bf22c2c45d89b15624cc30d306b2b4708e913a1862cc22c510ce2d4b11221d42744597e1765485594e5e8c33820ecb313a2245f8e90811ec3a4a511e1d25487497a06b19c458961b422c7514206b2ccbb17233c2c4af3142e42c4cb1d230c5487b06731c448a333412a5884c9a633c2ccbd11a1765c89d0c52942cca10911625385c97e0a92ec9f102334d5)
(br 105
(k 8 29 0x768e31960da4885a8921c64084a98e3443048312e19a3a82a4ed3243f8c31422bc134228c10ea324618c7106284a30cb1d24d838ccd11e5c84f8a31964282d4d718e38cb708f354152608c91723544d89112e2ac1b4b70c138c458cb0d515e5d8609da538538891a214e7486190615c718991522ec76879146354a50b71aa6d84f84a8ed3246a8c71162d4558a12cc2cc5c8599aa27c558b514a1724985b9ae1a2668990d738c638ed2343b46a8e90da20c4b88d13e294638509926786384688133c5a8930cf224618d70cf3a46a86494e2dc31ccb0ed30431c8b0812e429ccd1325686387f0bb1a2334309822042ccad07f2e46789b15236c26c2ccbb19e6a84c8ed35cbd)
(k 9 28 0x1964998a2542d4e3051264518790ca116588254e330c384628bf1ec264519da17e294428ad1721ec7694e1da5586585f1764f83f8bb2f43845f96e16224c548630fa244538ed13227c4a95e12a224548b90d21e45e86f3542446a85394a15e5f8b91462dc354768d616e428578731441acb50a332c354658290aa3a4950b72f4d10a70e3152478af13e2145a8b70a72fc5e8ed3243544f8e11622ec5686313213e6584196e112618a335cc114218212a2a4768cf324558e91a235c2aca10e92745687498a106324b10e916229c2389d0de2645c8cf1925e86785b9da2f46298614e314498bd0951ae4c8a11723a45a9761263145589109d2a4568b516229c5d82f9821824785498635c6a99638ccd0b10b518a1f4e91a218c5b8a90953b42aca50af28c2fca10b517e3145489f38c20c3444a96a2a4c90e3234314478710c2244508971823a4588952b411e488a10e63145489512e2045897a16e15e748ed1c61823344719e2f42041acc90c60fc4e87b0b23b4528bd2b4c309512e274628bf1822a423c548c5294318a30b52b42fc9f0831821cc3f956658658e916230c548c517a5d8e131c1921445a8ad18a2fc4a8629961425d8ab1860c92dcbd1c2638718c90de134338e11a22bc971d21dc4c8b91aa2c46b8a726c1362dc6186192a3b43e8bb09b3143b44591a1d25a8e115211a6598e15a23c5792e1e46b8d50ee2e45e8a713e5984e8c91521d4598a315e234508b90ee264db))))
(br 113
(br 111
(k 8 28 0x508871522542597a2745889b30c2c4cb1022242fc5e94a29c468b70a517a7686b93e1862ac2f4951a62ec528893542bc5f8911561a47689f14629c4088916e196529261aa3e8728729222842583b06e2243a8810fa28c4d8a713a27c768b12b430cc705e9622645b8c714232c6186193e0be6a8a90891322844f9565c8698c71962a47692e0950913b46a8bb172618a51121d45587d15a2dc6396a0ee21ccf0639ae1365a86b92a1fc2b4a30ee34c2f4a10950412dc910b51d434ccb3442945f8559a224c4689f0912b4398a11aa6c8e9)
(k 9 36 0x5c8e908d27c678ed0ed2f45b8c30ad19e3a4910c33443a4488b715a33c5496a0ed2fc578d114e6584e8e925c35cdb0bd0ce648458d718636c5a8a116e528e131c588770c918e1f44787312e33c6185f94e10c2fc870b514a1f4c50ca19e4d8390b5354768488e1186598a90c31da354bd0c714a314318c332c31cd10e10832f46486516630c688db2dc2545a8c516e3547686d2e416a618370b61a43e8a914e21c5c8ad19e3844b88d1aa1d4658db0db3b42d4768d528c5f82d4e91b628c5f8e11526395e6085e8bf1721d4638d51922342d45f92a17a2085e8fa17e528a90932245385a87498636caf16211a30c810bd2643a4608db25c254618b71522bccb0871725686494615a26c5c8c91521e46a86a95e2744b8659b62d4a108d19628c5f8c713225c5698a15a15a638b917e30cd739419230c588811162cc4385d3941bcbd0ae2bc104b70b720c658a717e27c5688f0a113a2f4658b331c2f4910b51fc31ca91da0952f4578b91462b45f98215e709760b917636c65861992196628b10a11962bca91ae0fa2bc369460bc2bc9f394478bd1c23444c8cf2ac0da6a85f96e2e44c8a71922843f8c712e3142fca51ae1924f81226a92631c6b8c51922645091a11e244648a31762844f956126162658af14e27c4a8a118e7685a8af14227ccf1ca698c92442b87b1761dc5385d0561d46387d0de20c6a8a51362f43248d16236c628a3152384244728a510e4f85f8b7274314d305b992314730c713a314708bb25c2fc8f05f95a0ce638c51a62eca107297e2f4628bb1c22c4ab0b70bb26c6986f1522cc508c51ca2342dcab17e2f46d96a1422ac5e9a216e0ca4e8bb18a22c4b8a111214e2945d8b119221c4b8e528c3a88d35cd9))
(br 111
(br 116
(k 0 0 0x0)
(br 107
(k 8 24 0x4916a19a5e868912324324a70bb2442acbf0bb1642acb70c91165285794618e2dc9f11a0ad2ec499321aa388398a708e3942e84d0e21644a88f122264558a11464b86885196a3245b9c21422dc6a8ed14a4d85e8ad13e3244d8c516e6985e9662741663785b12212c5f89913a1cc284ab16e34c4b9861260f42946116a1cc6385b14629c3889b15e2344a8ab19a1dc358d313e384cb0cd14a13a498c5186214368a71322343885397a0e25f852912344d9)
(br 103
(k 7 26 0xe1136578d304395e7095a3646389d1521925d86692a22c5e8d508b0c92ecb90bb1bc2e46689b2ac364388e11764f85c8bd1b64786c8db28c36cb50d930c7286183a90236c388bd1aa628708cd15629c6d8991863943848d0af19a2ac5a8bb11e2e49f2cc1022d4af11a22c5e8ab1b2688558c90be3146886b1721645d8b517a36ccb)
(br 101
(k 8 23 0x5f1b6324324bd05f1da3245a8c530c17c730af1a236c618e52ac28c588591925c87d08625c4a9ca6993a15c408b30e52ac4682a8b509a1a43f8e53442ac5c8de13a4d826ce52a4344728a91363b85594e1ca102628a70ea3b4558d125c2f4bb08d12e2f4950ac244728ed14e36c6887d0db1a22f4870952ec25cc924c0ac23c5f156324d902b0bd24c518bf12a0a42d8d91621b25594a11e1465c89d08d2bc3988116614e5586494a2ece10589722844d8d11c236cc70ab172364588c91522cc328c30ea0ea7693e0b52ac4f8771c225c618a914a29c6283392a36ccd)
(k 9 28 0xc51a26a8db0ae314d11123146d95e1b2588a30d11b653829cdb1a24b85d922648538a127c344950d11da3543f84312a4686d95a13621c4b8c511a3b46d98e15e4e8b30af1767082ec1eca31aa2544c9c231476828caf142648648d11b24f972172112688d50851425d86a96631c6d96a0d23843846495e2646c84e88f2a43446d8ee09136cad0c90af384b90369721c24997613a354a306d9aa59817ce10bb1244e8709b61ac598910ce2b86c89d31cbf0b914e3b4498c917e2c4708d1146668568cd0c931436ca70db2cc4086392a192548e10a11925d86393a1b6728508db2d4314499461b65f94a1922bc7082fc6a8a91427086f2e4364628e21c2398458bf17624cd10b91c24a86896a08b2ec9119a3b4bd0a10cd2cc4987095a2fc36c398de162192284a5136628428af1266a86d90e1422bc8f0bb166394588d510e408728499aa3b43d8db18a4a84b8194ed102598bb1ca4486a8c519229c728bb0e2224b90bd1122e4588a718a689a617e1166a8951262a429cbb0b331c3542bcbf09e3343382b0ae4c89d14615e284e50b134c2fc890ea1ca488970b93645a85a8cd15e3646993e2043646a8bd1a62ec5a8c73b434c708a126c2fc5884a9761625c8cd0cd2d419cc703c8ce4e82b8930f65385e8ea18e6c85393e688508d91ca384669b6558324d11ca29c3248116a1465f8a91262ac29c7285f9722245889f384156538bd0c612c708c917c204bb0a92cc284a50bb1262ccc50c9081344558e126c22c648e131c4e82cccd1ca314689b61362f4364b315636c5d8c718a7696e1022743144d9aa36c4b8579320f65a8bd06a93a25cbf0db2ec314274ed2c4264589561da6385f95a1aa15a6d86f16e31c3f8b11b216a628812cc2d4728c918e274548a30ce1626c86c97e0bd264ad0ed2cc3649f2e4c3)))))
(br 109
(k 9 30 0x2dc4e87915e768cf12a2cc6b8a10b11865682849732c254ab1922e4cd116244913b48f17211a3c8769321da588b30599da5b86f1061c4568cf14a1da5e89511624c18a559d23246b8c33040f2428a13543a4bf0629c23345c8411862f43545e85e956748911a22fcd906099a27c6886f1562a46b8c31422645f8c91122f4458870ed152748d91723545397617e354708ed0663146b8cf1664d85f8af05f1aa22c568a717e1ac1888913e4187499225c3987115213a6b8b719a2944d8c31c26383a4608bb14e768768c11d26285d9321c2638b70ed2f46a8478952e4688c934c2e4668c50a3384334b706f2ec5887094a1ae658368e11121fc2b8911962742dccd1864183c8b918632c5e8a72b435caf0c533c146608b719a164628b119e274578e1234334428bd1462ec4d8cb1ae33c5796615a2646588d1362c4538d714a4b8468b112a2ec4f8d511635c2dca714a384ab0c51961b4468cd0772b426ccf06599e4286b9762f42eca50bd16e2ac538a53542ec89284e5)
(br 107
(k 9 27 0x9317a3244b8b510e2945086998e33c688770da2fc458af0af384384688b318627ce52b41585699a1ca0812e4568a53845381b1162d45085c956254598d31223241dcc519e0e506931cb11a620c5a8cf18a2440d8a71367686999a5186c8c313e25c4689b0c31243a8b115e23c458c513a19e2b44f8bf1721b25282493628c458953845986c9a60925e8cd192608588b90ba1d44a8bb13634c378c113e1341d88711e2fc628c90499ca364628790c5304304c319214e4a8618c927ce119a2ac2b4598b9156294508c91c2769321da324214e117e27c698811423645c96e1a61823645284910227c4a8710f624c698b71567086996a2f4508a70a115a2d43b83a85f3046c8ab39434c5a96211a669960379263845f87105e1ec458a1112172558cb16a728c516e3245988f3542bc6788914a2045f87713621c2e4a713a19e0da4f86897a2d42f4a50af25426cb11462cc27cc70612745f98216a658459261a23a85394213e30c304458792f43043f0e21a22945a89e1d4438b111e24c4e9b20d922c990a51022f44e89b19e1ac558bf2dc2c4538ad15e15a498a310e1da4a8991562e45f8b734ce9)
(br 105
(k 9 31 0x6389508129c458cf04999e528a90c72642d4750d528c2bc5a93e14e508579762ac314770c725c27c688a708a3143b8c703a14a2f85695e2a44c8569425f86a82495a2945a8d10f62ac8f0b518a65827ca519e24c308771322ac6396e0a117e32ca51323146a99a176314678ab1822c4658bf1464d9d23244684685b8ea334548871361966a8790d121427c6a94a3241d46692a1121d45b8932843346a8b71ac334334d517e324518b329c6c85b88d12a29c5f92e1822b423ccd0f22146a8af1522dc6c97a16e3543548d1621e429caf1821421e45890a1422fc428871524b8324a1294cf38418217e748c317a32c5984d8b30de28c3d8b11822341b95a12233c6083711a2ac6587718e4486495e17a548608cf1922acc517c4b8a712a1122b43489918a1e4558c90e930c2b4bd1661665182d4e921c1dc5e92a10232c3246c956578648cb0f63043c8bd1862b4910a30873048f0c933c32c498c32ec4909308f09e2eca515e2545e85d8f21ac2542945e98a364910c11bc6483499e19e314648c121c752fc3a86d0ca3a4448410260fc428871962d421cc513614a488a715e2343a4c30ee17e598a917a254214c91565083a47b11205e23c618a90ae14ca511a2cc5382048928c294c117a3245899a768204e919a31c6c8a110e2d42fc951562cc5b8cb18a2243f8af11a30c5e8d11925c8e5)
(br 103
(k 9 26 0x8715e1b2508509923146685298611a3146193618a2b49708324c2ec588c11aa3784d9560e629413cd50ee1c46183492a3144c8508a91a24d82795a1424e84c9660be609961361d43588b14a14a508890c6364418c911a2cc5d8b12fce511e29c32c6a8ad18a254498a516e1922c43c86f3042dc6199a34425c668cb1865f8364ad1722fc688c32ec2ec508a71b232c688c520c9511e3542b84505e1a4568791162145781b11a2744b8a10ea20c5388726c2c43c8bb2cce10338c10f2234598ab11e6c83049b39427c850e11b41527285305e24ca50591562fc648a10e65d8568509962ec3993a1922a44684511e4a8568d91aa2546290613a5384d94614a3043644f1962145c8c52d46186c8c31722547098e768608d91962345f8c516222c578bb1a2354bd0cd162224418a515e1da568608e526c3347f11e2cc3345f0af30c3344c8b71862a44e8bd1363b4a10a5186538d10a119a304588bd14e23cbf0a71da2c45b8d132412e72872952324308af16223c4f8a732ce9)
(br 101
(k 9 34 0x27465274b517e4984d0a92042086f18a2b44b8771063442dc590b72bc2dc5f9b2224284a50bd2cc2dc35444942558688a92545185e8a5264608688af12211a508bf0ba2a44a83795617e268c517a6481a44893a2bc2b85d08e1263d8cd19210e10e4e87f25c1346698209d25cbd0972942645288901206c328431263446085907629c5e8a32b42f4358de1362f4bf044856254ab30ce517223c4f828cc509f2b4364d50cd2f45f84b97609f2b43b86698a2fc688ab2bc314c909f14e2fc4e92a18a29c4f94a1822fc6c91e0a925c5385f1922243e87516627c529420f64385d96e7083d8c51863844b8b509724c364870c529c394a50cd1ca5f8348e11121745f98e19a5c86c93e0c719a3284c95e2043445f90e1165c83f8d218a4d8a116a3849d06897e2ac398d903725c5a88714e27c7506532413a17c4999a2ec3589b0f614a25ce5192254538c3172314bd0d117619a638e50b230c274728950de4484f8fa18e1867297e19a2dc5f8ee17e27c708f613e5c8158c719a2fc558770de30c6892e1ca1444388b29c6489a17e27c5d84d0d2344448c313621c6c87098e29c6491e7485a88b12a344378b317628c468ad1822f4538a519a3146a96215a17e5c86c9c21c2398a511e16e3a4688b90fe31c970e5204354729261723a4568ba17e3849f18a0af394910d92c42bc7285f16e3a421c748e51264e8a30e51f440871172314ab0e52f417e7292a0be2dcbb0d90d631c728c111e2f44a8c52d42d45f8d1156136498529762bc4c84b1663a47088f1725083944930ced)
(br 99
(k 8 26 0x2ecd519a1925c8b30c92ac628628c90d26085c8c326c5e84a8c5234192508bd2fce515223c5a8970d50ba4c97e22c3588f166176538569721264385693e1325b8c116218a334598a71b2558354af2742bc668bf18224c5106515a618508579562e4850619423485889111218c6088317221c548b71865a89512e15e1027284495a194588951563345b992748498811ca2bc3a4d914e2445d86a9a21064786892a1c43549b09b15e364b70d92b44b8c10d91265286c90a1865e8254af1ca25c6c8bd2ac1aa2496a768e1)
(br 97
(k 8 25 0xb713228c668c91a21223346489f15e2fcb31561926085995a7286097a2845888f1aa08919a56833946519466684d0361fc2583f1062c45f0ca1ca5c8b711e2f45585e8d93542bc23ccd2fc394628c91722ec4a8ab13e5a8729660b5394668bd1a24b82b44916e334578b91aa609c217e52820ce50f22244b8a316a2c4578b315a182708568b53241e48f13216a6a8529421ca5f9d25a8a70e62742586a84f10a548b715a27c3f8e11462ec528e912219a588669a22f43b89b0b7394394811562e4ed)
(br 118
(k 9 21 0x3645510a334258811261261926c8ce254468559ca1265686484999a508508d929415a608c52f4334a30e918a17c6889910e3940f6748a31c229c4a8d116a668a10a1102156728c11a26a8668e10cd284608d123c6c95e2c497194cd0e5384194e91a2314304a70b324c324a105f1421b2344cd182394628e619a3046c8c52bc344364c12c43448d0cd28c28c24c418a30da6c87d18a1827288d2ac29c7295a1ca09126cd9166294668c51626a8428e10c93042f8691b226c3647508a0e64f8669623142bcd515a2846891e5b87089314e2f45c8d112a16c3581f1622b4528e516a364608609564e86c96e6087494a1ec23c8115216e5085090614a334930a11b25583e9621424e86696a1622dc4c88316a2743c95a142488609ca1361b2558c1344394688b51922a45198a1a21927292a5d8334e91a2314648770862c44a86a96e1b21c25b8e911a2645d8b30ee3286c95216e24c9d0e12ac354334e11662ac688bb16a364af0559aa1ec749721262847294a1722dc648ab1761444a84314a132274558b3354688e11d23e84e8bb2b4bf)
(k 9 29 0x2ec3344c98a12e5b8668bb17c548a512a18a2dc3c8710361ec6a8d926c1aa5f9660af3145b9461cc18a2545e99a4386693a1823346c8b912a3546f0a92842ec9f0bf1662e4528a1324354ab05d99a2ac5b8b112a354498b329c27cd10bd0b7172284e116232427cd10de13e4486892e0fe628548d91a23244b94e16a4a89111a1266683f8c52ac1c25b8b11921a26a8cd152254468bd112364598a72bc2dc6a8a7274354a50c911620c358631022d45c8710ce0bc548a10c13346c8c50b92dc5785a85884d9426c87b15e2ac648bb14e334d509b12e29c4188919a2a45c89f1764e815ce12cc284a50d9122274538a11521ec6a8c514a5e97e1c227c578cd152244528b32641266887910a3645186c9722344489d166254528c12b4e50b515a2e45b85d936254364b313a2946a8a11a24797e2c45f99a688c51aa3845a82fce526c2fc668c60930f25f92209b2fc728be1b23446a94613622c708a30ee1364f8ab0f43946f0bf1b2438408e51aa364af0d914a17c4f8a315e2e46a86f1c2478708b11523445e8f61c21b2668c51aa358850e10b5364890d91ca538668a91ca364a115a1b21b2628bd1ca2e45386f1aa4c8c912a1c22fc3f84c97a3245b8b51ca122384648bf11e6883187f136344d515217a354668c1364bb04999a394578728c13242d4a10c929c29c6692e0de4c8668d51a22645393e2c4174668d52ac708648cd1425b86886898225c588991ca5f819c5b87915e669021aa23cb92cce9))))))))))))),
(br 118
(br 102
(k 8 27 0xbd2e4e715e5186096635c3448d0e91c42dcc914a184548649862fc30c488f22d43a4830e917e3246b8ee16650804b2fce916e28c618b649830cb72c42dc5289d0e61d4648911821265f86f0fa29c619c20e92846886893e35c4189918e39c588b70c20773046d06d254274c316a5d85c8579d22fc598c70b321c528749262c4738c304291e294608b31ce31cb70a137c2ccd726c304304bd10a204224930c12842c8791062c4528c306737c1cc598891523145d96e1426a9b60bd1622e45f9361c424ca10c72445a85994e2a42cc9d1c22ecd90e918224c518c31920dc5387315e2fc5d8b31ca698e3)
(br 113
(k 7 16 0x12a2745c8a115e1966f89b1aa2b45e8c90d30651a6648b315e36c5c8a31be608698df182324558a516236cb50790a12bc6489b15a5d84286f9522cc5789b17611c678c914e224498a530c1d42344d95a2d44b8591061ac5f8c3176638d1)
(br 91
(k 7 33 0xa1394344e526cc115e3144288d0d92244986a9660b6358578ba1b24e8508ce2546d89f1be156518529d213a3647498e196284990a52b41e4628d112a394bf0c114a5484d9620c12bcbb0d11aa2c4448a511e6185599e13a3045d85311a1ac678c313e2c4628df1d23444a88f32415e6088914a2a4e103a9a2284609ce1922c4d7)
(br 80
(k 8 32 0x5b33c368b109223c3e8910d31cc4385a95219e598851ce36c2a4c912a29c34cc50e92bc5589d0722645c8d51a20ad14a698d515e3a434ca70db2e436cb50db32c15a6d98a34429ce70c519634c648cf1d25d9820e621c488e71062a44d8679aa304538739761b42ece90bb254478b106a9665c8a51a2182559b21b27086a8bf1c2274648cf0cf3045e8b11322b4324579762e4539ca16a2b4d703c9a62bc5d8c515a264598b90b935434cc90bb2d42eca91b23a4df)
(br 36
(k 9 28 0x2d4d3182182658bd12a156588cf15a1be3042c4d30ae044568bd19e4886593217a4785e992192244588db09e32c6389d2143a47f0cb394324a90d316a254d90d919634c588150fe36cbf0d31ca1141a8bf1923d8658931d21ec6085e9b635432c3c92a364af0bf344748b113e2f45a9963544e8a915a23c4c8db146184364c70d933c378e51a21cc649721a63a45f85f98a254304af13a31c6a86a8e92ac354b30e91fc27ce50639563043f8bd3641566c9320d51826597210e568a90bf344a50d31b2324558c512232cbb0d10952bc1dcbf10623c5a8ad14e24c3948909333c3a4cb0a91d2468749661a26d8688d31b65e85e972618748c91721bc3389318a1d219c629620df32c728cf0fa2148d0b12b41f4338c514633c911a21963a43095e1d2324830d12ec3445d84d11e2ac5988319221c6f93236cd707b0c11943046c93e1ca4083d9122a43b8a70d92b4304c90ad1965e8b516236c1ca628db19e4886c90e17668856986176748bf3841a665836982314648638d32b45f8659a21a63248508933c324991aa2e4e7)
(k 9 26 0x6d8b90b132c518831661b64c85c9222946b8c91d26f82e46d8d51323a4df2ac2acbb1a21043e8568c50c5344518871aa26c648689d223c598df30432c608e91621ce3387497e11e448830b92f435ca90bd1f42f4990e9354c706518a294438bf38426c638bf16617e338c11462642447113e214304b5126384384bb19239cd90c10b91ce6c8e119231c6199e1822447089717217233c47897204244608bb1aa4f8709261725886a9360bb35c708c5344e517c4a85d8d10ce2e4578579aa1a24b8bd18a1d22ec5a8bd1b61d2488748da1d25286b15e2cc28c7498a112194128e71661643f89132cd304288134cc90ab1962b46a8370ce1565c8410cb192428b50cb1aa3583c8c73442e8a90ab2fc5d8698b91f419ca31ce6c8154d913a33c5d84b1ae30c688813843845a8a91721965585a8e21224b8a71661965e86a93a196528cf1922ec619ca18636c568691221fc5385697a1f45f8950d332c5d86d95615a6c86c8db264638e937c75))))))
(br 116
(br 114
(k 8 34 0x142354284bd07d2fc1c4b308b14c4789d0cd26c1364e8621423984588d1443284d8f20de4a8458c72c41f44592e1662bc379221ec26c9f0b10fa4185e90218e32c5d8971222cc4e8831623ac5293219231cb90b9196354648151765583d8b318e324398b13042346795a1d60a52accb1c62f46a8ad16228c5c95211e1c65789d13e354588c12d426c244b313e3ac578990be1d44e8a108d33c588a31722d45d8bd2dc32c3acaf1922ac428990af1fc4e8790cb2f45685793e18e2acbf0e3304c50b517a2a46289f10628c6a8eb1c631c6085d85594a648649662b4a70679923ac4d8cd16e16e5887591e314d10cb0d11962fc8519e28c5d89715e11a5a86295a18a5e85799214e638638bd304c30a51862f46a89f1422e4d9)
(br 112
(k 6 26 0x3299a1d46a8c50fa234488a116a2b45189514a1ec598b105f8b30fa628a91362b4378bd14a254c11061825c86690e3245b83c91e36c3545d8791a22dc478db34c2d4a7)
(br 108
(k 8 28 0x20c5c88f1962741b8bb08e26c2d4bd2dc438931321865385e90a1a6468538f617a6085b87f2cc4a83f8d309f2d4618730e219628c850ea14a4387b14216a214d10d12644d84294e1863784e8b90c21c45188b08e1a26091a0c1294950b724c20c4d8b72f4d707925c568e70b908d27c2ccc316e2b4688651ce628478589ae30c738ad1722ec4c98e17213e2b44992e39c36c8f0711d64a8830de1b65e8911522c434c6d891152528a118e6a8558850fa26c3c84783c93e65871132234738a10e731c344bd1aa2eccd)
(br 102
(k 8 22 0x1a630439ca917e2dc5286087915a688b90972d40ea699061764385e91e16e2f4990c132411a2d4508ad08a1bc4b9262ec609661a23ac5c89917e2cc4388f19213c398c119c1024d8991522f4698a311e1fc5a8cb16e27caf0bf1063ac6085f1922cccf0bb16a6a82346712e6387588d1a22ac5d87d13632439cb704516e17c5d8791d61a4468992f46993a38c11a598c11c639c368c70b32dc2c8609222d424ca317234c156338951c618c1785909a2cc4c99618e39c5b95e08f24ca50933acc5)
(br 96
(k 8 26 0x14e509ae2f42f4db0d72a42f49708d1f415a6785524c618e30cf3242d4910971262f48107d2c435c508e325404135c618a30be4f8651522544988b1c6688468698cf35c648971c61245a8b121c38c6b8d32745d86b9362cc558c50bd12a35c5a84a92e1ae5889b0ca314af0d11a629c17cc515218a248810a738c3d86892e26c344d71661b6578ab1625f829cd31ae1226487b0ca14e618ab17219235c3289317e3145495e63830ce31ae12e5e89d0e331429cd10af2fc2f4ab0ee142698b90bf1a629c6293e2ece7)
(k 9 24 0x528bf0bf35c568d509b3246286296e10a618cb3ac3ac284bf18632c6b8759aa38c628611ce28ca911a5388d1ce30c19c6b95211a5b85b1720b139cc512e2ac39cbf0cf26419c9508d1522fc6d8d515635c2dcc927418a738d516e38c4f08d1322546a8a71863ac4e8d71522fc1a84f1742346289532c274648eb1ae30c4a8b91b629c3d95a6399e2fc4a85098e1423d85b09e1ac1d4931a21261265496e08729c528d71a24585b93e15a3f84a87710a16e4986792219e54897186344b10a51ce354ab0bf26c2944f9961aa6d81d4931aa2fc4f8cb314d309b0c91aa638a91a618e1425497e19e5b8354a10d333c4b89b17e3246d96219e5186a93e12a6184a8d732c2dc324eb1a62a4c50c918a32c4c8d7162354678a922c32ce32bcb11aa18e5789d15a2644f8589ae28c3ac6592e18e5b8658539ae4186a94a0da24c6299218e39c4e8d719220c328a314a3acb30cb18a0f6588971d629c5692a14a3acd10a51aa284658e71ae548638af0ea6186388f15e2c4688a138c056658c50e22346b83111e19c1b8a71a2324528a313e3f8db2d433c698a905f2bc6886b0ad284648638af1a64e89f1c629c324b916e18e7387399607f31c4e8db1a228c6189f1a65a83ac931ce3245a8a11863686a8e712a1e43b84312227c4d8af1963444e90a5d83c8284532a47186f0c21fc6886d0cf274254b90d11aa274549461d6578c90649d629c338971a232c7187f176428758af17639c548e313e4c85198a2d44788d16e30cbd))))))
(br 114
(br 117
(k 0 0 0x0)
(br 108
(k 7 18 0x29c9f35c6588315622c6282ac9f2e435c7116224c6486b83e93e2ac5c8c50fe2a46597e1922acb31a20fa2e45e86d942314558b31963445689916a5b8274d71162645b8a11a22c45699e6b8891563246287516a2e45f8cb16e14a5986097a0d63d86b8b727432c5f99e13a1440e8b917a3443d92e618e7)
(br 106
(k 8 22 0x4197636c5b88d17e1725085c8de18e4886d99a1c65386394a1ae2945c8bb1be2d4498bf1f42fc5c92a14235c668af14a2d4cb0b50f626ca90bf0f636c4f8b119a2e4890cb33c38c6589f17e1be0fc5b8651ae2540d89716a5c85898e1c636c0d86b29c5d95613235c5c8e30ab29c2e4890e32d436c718b52dcc107717e37c4c8bb11a31c579920589ae578850b524c5081f0ae1ec3c88d14e274648cb14a6885c8479262f424c5496e3342e47d0bd1e426c5592e1265389d1322b4418a50ee344e1)
(br 102
(k 7 26 0xcb1ce30c2e87108f264348951022a4528851a233c4f8618d11b635c678bf09b3145498209930c689121ce36c688a12c44e8739723843445988119635c738e117256826cdb1a22745386f0d1264264d713e2245f88f17233c7090617a2cc5f8d118e264618710c511e2fcc10512a42cccf0c5384b70e71722fc6b8d11123842cc709b61964b85c98a11e3a8c30c133c6d0931ce33c4c87715e1bc3a89d172648e3)
(br 100
(k 7 19 0x992ec6187b1523842fc9d14a23c638cf1262cc4a8ab0d122c4297217c3a8b319e3142e4a10a12f45485097613a538539c214a384598f61425594638c2fc2f8b3112254234a10c338c6f9820ae33c4a867126194608ab0cf23c2544d0ab11e1c4c508f2241944791a0be30ce30c52f4cb)
(k 9 27 0x39c6b8e10d72d44a8a91221ce5f86f8e70ad36c6b85b8893843785694e1ae5589b0d728c4b98615a2c42b4d7294284618ad0e336c294569ce1424d86d8fe14a3485691215a38c3a88d1124c8448e31942b4930e32dc15a489661424b8bb0c30892cc528ab0ea35c508db1761865b8a72d438c568e7152224558d7254cb0b70db35c8f06f9861ae568569b62844d8408b31be518b51c22fc2ccb70488bb1ec1c8a30fe36c4985532c1866592e1b64787093e5e96a26c718de1346f986214168a50df28430c390ca1be1ce5e9021be558378bd28c32c618971be3181dcc30be468618e11be38cad0ab23c30c284d715637cdb0c31c237cb709515a29c718df1ae58830c9317a39c2e88514229c384518db35c6f93e18617a5b8cb1be1866d8a31ae1ccb330424c658659ce2c42b4db1562dc2b4c30bf19623c6b8db3044c8568e7142418e131c0fe5185e96e2144a8b51be38c5f8e11561b63846f98225c4f82ecdf16e1be4284c91227c2148b09f304558c716a618578e717a568304e123c28c28c7f1862445988311e1d4558b535cb90db176182558b50632fc7183f97a1362fc489521561f46f88f17a5c8508df0e22b44b8b50fa32c488e717a3686f8ab1822d49f0cb1c64482f46d89511e1f49b28c32caf0910a939ca70ad16e28c588c138437c5c87196e2d4658ad0cb224274a30cb2ac18caf05f29cc33142d46d89711e2ac4689d1422ec548d717e2c436c658b51be264588d73043045696e132628658a917610c4f8ab1461d44b86f18a2fc608d70d66199e1021ce1665b8a915a244990cb2bc5a88f0459325c8678ee15a6b8408a113227c4487b38419e6588b13a28c7094a166384638cb13e2146b926166538738b90b32b4708c513613a6f88916a294b10b319e31c5786f14e26c4f8a306a27431c790ea314708b930cd1))))))
(br 112
(br 106
(k 8 26 0xb31c62dc678c307e2044489b10618619cd9079122368548e3334254479721b26285995a2fc608548b313630c26cad1be16a539a61724c8248cd1522846786d12609329cb51222dc1265e97e13e3645b8bf1223085a8cd1dc2fc668a917c1844e89f0f26086c98a152738b913c2fc29c549d6334558c5172658d70cd1a633c284d90a716a598598da20424c9d15239c1864e9561a64d86f97213e17c549821be6b8548c116a718c51cc2f4658a712234c568df1ce14227c9309f2fc3acc50d313a3ac6f8c116a284498b914e5992e16e2fc6f8d31961a637ccf0eb1a632c5c94e1d6568758c117237c810e71b46b87598a1a67184f85899e3ac608e313237c739b23348b0df0ce2fcd1)
(k 9 27 0x33c2ccbf1562dc33cb90e226c126608b72c42dca10b11ae2ac408af21c5185494e2ec33c91061324688588bf1022e43642e4cb17e4a86c8689724b8329660fa5d86b96e6f838c951be1be468970a922c3047110e26c3d8af0c128c37c75142344649ce08d2bc5b85b9123b87b12e2e46b99e182618688b726c35c679221a62dc6f906182648a30af36c15e6f90e38c38ceb0eb2c433c9514e19e304d90df39cad09f13638c5c8af05c98237cd706730c37c6790215a37c970cf2cc37c598c30c22eca70951ae37ce70d936c2bcd11a64e85c8cf1ce32c4f8db12a1d439cc9079284568e30c92cc32c499a61be7586b8ad1be27c588a91c628c738db1b25785884d98233c548cb1b65b8698c11c63ac4d8b925c6894a1a627c2dcc11b229c7386c90e27429c558cb17e34c34cb715a6f8688e313e32c5389d1ce5d8698a91b23aca505f94e24c438791562745d8c318239c6892e1be0ec6185f0c320c2fcb91262dc6d8d92bcbd0d913e194598930e3254678364bb224508a51722f43c8af16e21c4d8b10af0af22c4989714e2c46789d3ac2bc5d90205327c528d91c62e42ec719462cc27cb71d61ae25c3f89b146568738af2c43e9820e21745689b12e1e45b8a10ea1ac3186f12a29c5e8652fc25c569b6344c505488933c36ccb17a2544985d8bd1565f86d8ce17624c6788e1b62848f0670f26c86c90e0652bc9d0af2c42bc498bd16e2ec4a8eb1b24d85889d11237cd10ad17a0a2658a109b24c588bb1a6224a70cb19e30c2f87d11a2ec518a717e2bc688d93147199a1b21a2718c31d62ec438651221ec7383acc51765b86986995e39c9d06715a39c688a525c314568bb2fc19a278eb1b21ec578d7264264b10c912e5e85f82e48b38c388a307a2b45289f1b230c558b3192274698254d918a6b8eb0b32f4c10ad1c65385e8b1192334689be36cb5))
(br 108
(k 9 40 0x2b49b38c5f85b89f3ac3986492a2e4324cb0eb0ab25cc508d172214c30eb1863245f86d18e2a4468e33542141dceb0a737c2c4bd1662e4d70b71322b46d8d511a1aa2dc32cab19230c6d9be38ccd19c2dc21ccb1863245d8a717e214158a11a233c6b8db04a23405925cc319e1bc5b883132284558d71926f86b8df1a22c4558db1aa7186a8ad0d517e758b719e30c6d19a4585c8b11361bc26c5397e2544b8cd0be2ac508d71922b45e8eb24422c2e4d5156234718cb18e1be2ac598b11aa31cc91a2334166458c511a32c638b117227cd708f30c5e94a0f43145e8cd1562544b8a711a23c5f85f95a32c638db1aa2446183f1720b116e668a518e2e42fcd50bf18e4786a96605d2ac7197a1722f44a98610638c2949b18e1f44f8cb2242dc529ae18e2dc6188f314df0d71c6354658b10b726423cad1b62544b8bf0992f4558d114e7586a8bd18a2fc6d8d111a31c558c31725d8688cb1d6678f20e31e4b51665b8930f61245888714a26c1687d11227c178a118625c5c8c502a254568619aa20c2dcab0d61722443e8970f620c4c8c91aa314569b6344278a717a2345182e8ad1b61aa598b91a21726285e91227c3b86d8a523c324990ab1725082dc791423247d0d11aa4386d94e17a2945b8a712a2fcd70c933cdf0b31b617c0a87510e20c4a8a7142354568d715213c468d13341462acb70bf37c4a84995a1924d88d12e36c294d514e344e305596e3544b8a31a221c5c8cf18636cb52742845387196a33c5587197e2cc688c30de32c4f8911ae2245c8df304314314d518e35c5988f16a1625f8a71420fc618b919e2f4568911b6698e7)
(br 106
(k 9 26 0x176608b914a2ac5087d1b61bc4f8cf11e20c3a88938c19e4289b07e2c43c8c517a698d717e31c4885e8579862e4668bf0a11c6598438599725885c94a16229c528bd07b2bcd307b2a430cc90d714e2e4598c71321f45f8c52ec29c459221422f419a2f8c7152244b114a2cc6184e9c60c31c65e90e17a5a8cf08b2ec38c539a65587185d95e2c4528891422ac9f0b30c92845f8d136c2cc5088713e2ec2a4c30de1a6559366f8cb0b5182498ad09319e2bc278c511218434c730af21434c5c97608b10e6995227c5f89d1422642ec698b90b9254172158a616633c590db1bc4f85c94a21c4182f9121663c85c9022fc549be3242c4498ab0991264f8630621843b8811121f4378bd1a62e4649821822ac698a90ce274378c9112669ce6f8af1321dc3889314224437c9511634c37ca50d72d41bcb70b731c39c810c71ec478c30bb17a2545b93e2a422c548d316e2d46184d0da334cb0a91a61a64e8c714a136588308c32ec2bc61932568668b11520e45a8559121624c89b19613e24c418b119c2a49118e0cd2746597634ca708913a12a388a107218c368ab1521645289115a2ec2b82f97a11215e698bd1763246107923c1e4598891923044b0af30c5398a116104248a51421d45e864922264124731121925a86f95210617cad08315a478c1344eb)
(br 104
(k 9 26 0x6485a9a61a65885193e32c619c615a45834ce32344c89b17a0aa34cc11563345f8911521a618e4a8d70c732431cc50379924e84e8d720c2c45091a13a4885891e32c23c488c72d436c7199a2a4589c61e43b88307e15c308d70da23c5b8db1523244889d10423cbf09913e15a5b84299223c549720b932c578d715a264718bb2f41443386d0ea2fc5483318e18e5a86594638c2f49d0549964d86690618e4c95611616c5388d1923146386f156679be1a62bc6384916a324618719ae2f44f8cf1562fc488a929433c4c8b30d2314368b50ea2a4264518b51822b4850ad18e498568fe1c64f85a8af18e1e4b909326c2ccbb0a31362ec488890fe36ccd0af2fc314304a528427c950bf1c624cab09304498a578b308e2ac4f8bf3241be648690ca1365c8cd0ea29c304b31261225285c99e15e1dcd30cd1664c8bf2f4eb0d315e2243087b0fe22c428411d614a638cd09221c538791521d62f4102429a633419c8d1520fe528248792246384c9265185e85a97e14e6b8b90be2a41fc8519a28cc104f9d66782ccc72c42dc5e87f1d434c2ac4a99a2d4518a51661644388d13233ccb0c10e2628498668c728c6d8b315234c3a8b1274e7)
(br 102
(k 9 30 0xc514a27c6785b9ae2fc5a89710628c5087d0db2b45c8bd3ac3ac9914e2c40db214498c52dc5e87d14e264488973041b65682f1562742b87113629c5b89912a2fc679860bd3ac5c8690d72c4478710da25c558c11862946d9962a46988d0d318a35c6486994e2fc4b89113219627c6b8c51b63385e92a1922acc308133c5486589f0529422143488d0e66d8bf1ae33c4c8c31e4df05e96e064368bf10a264618b511a32c608d32ec33c0aca31a632c398c305f19e29cbb05c8d31565e9361021826598a182648558c113214e5e8591623246b87f13a244a906704534c1c8750d2224648c313a2886790a1725b83ac751922f44d8830fe19c308b911233c4e85b89b1964092a1be32c54837976274304c50df1825382f8a71063485e8a72346483a92633c5193e738598d70df2c44785b98a1f45d8990672e4538c31522fc5a8cf1b6294c70b117634c348870b21e45e87718620c478b317e32c528a11b6578e3)
(br 100
(k 9 26 0xad0bb2dc5a8cb14a25c5f8cf1622543e8508c30fa254408b50468fa6783e97e2dc5d98210a284d30a33144f9c62bc4c89106191e2945685690215a4e8bd18e1866b84784594a2745188917a1962145087d1624884799e2ecc50c317636cb50db13622c33ccb186214478bb1424f8678d72dc31436c8517a1ac538891222ec4d9060a72c42a4c517a2ec6397e1161ac508870f61345a8831021425d86d02b1844f8ad18e29c5e86193a16e678659125c9be1a638c2886513e26c488db1122dc0ea568af0e31645e8b512a33cc70c72c4658639260d32a4a717e14e27c2f8910bd1f42848b15e2fcc10d31962dc518891625c89918a7395a34c5b8b11221466786d0ca2d42847b1261c45e8c514e2646587d11e2945f8bb1ae304b30cb16a35c2f88909a24c598911322fc638c12ac34c2dcdf16a36c5e8a51ce18e16436c7d17e38c6b86b91e2c45b8589a6568558c70b127c4b8d31321d49508f28c5d86d8b71462ecb30ad1be2dc718951462ec458b52e435c204af08f38c4b8569a62ec2dc950ca2cc7398a15e22c598951c62f44c8bb32ceb)
(br 98
(k 8 25 0x1426097e528a125c338751a61726589511e35c2fcb709d1a62e46b97a12e588698d712e5485d8bd214304cf0659a62c49f0d32d4618af1220b10af1964b8ad13a34c518bb30c3f8659b60be4c8d70b115a35c5b89f2842846b9120ca1764486915a2c4578bf16e274bd08119636c5689d33cdf0cf196558a705698e2fc488db1622843f8b90ea26436c294cb1722d43f8bb1422a45f9be35c38c9f1262ac578a70bb06d2b45f8ab14e35c6f8af30437c588a917216c5d84715629c5788911a24c529867386f8cf09b304568a715619e518678ad18271835ce713621c4a8a31c62c8bb1660ad37c7198605690a718cf0e3224618b32dc2b417c598b137c718a71565e85e8c115e35c568c334ceb)
(br 96
(k 8 22 0xfe35c4988b0f212a5d8b113230c638bf07f14e2c43e89f176659ce12a578739722344d8738d30cf2bc508ad162678c714a5f85695219e3c86393215a2848717a16a34c5488b28c31cb90a50b72fcdb0ad26c36c5888d1362a49704b962618568db1a65d9c62cc2746585b96a39c5287113617e698db0db2f4254739462e433c578a716226cd70529b639c6b8a717a2c47185f196428658e31b6498658a330c2f4738d72b428c29ccf17a32c5686b9b614e5c8c327c0426d966758df)
(k 9 29 0x2ec5c8af16a2fc4f8950b90b92fc3d8870952e44b8a50665e8730d222c619962ec2f4990509326385f8c32744d81593e17e5b8a737c186718719962ec538c713e24c5b8810fa38832cdf0bd2ac548b534c37c658a51a611c558bf18e284cf05b8bb0e229c4d88138c3988b1a631c284af16a32c478a312633cd70b91be35c4e87197626c4f86f94224c3089118633c6989716a5681727184a97e1fc2e4cb0b92ac38ca11666f86f9521c65a86987e0df12a5c8fa196528930ca2dc37c9f0e32b4538d713633cb106397235cdb0931a633c4b8a91c636c37cbb0c71be3f86d8d314a4e82a4cb25434c6d8e235c204468a70d338c528ad19e11a30c832e41962f8e316e1fc38c7d0cf2742e85c94211c3888314e2946b8d21be2dc568e31ae36c1b65a8471ae24c418a719e2b4459961426396214a4d8578ad1962c4348bb1d431c6585c9be5f86993e0cf284284c709d2e46b8e30e31be548698e32ac4f833ca125c34c5d8b71c62882e4d31ae3f85f8d70bb37c6792218e34c9b0718df12a638e21a6146639b6166588a703f9a637cad2f417c2c4df16e35c33cbf0b71d44f85994620c6d89b1964282e4bd1561be598b50f62fc548a106a24c3a8e31ae32c5b9327385986f97e17e6386510624c39cad08538c528598fe27c4a89b14e35c2546f86f87b17e3e89f15a12a6b86b95e30c479961966986599e0732fc418b31ae1643b8a515627c6f8a316e30c7182512213e29c718d719c22c7195a06435c738932746d96a04a8e722ccb15a26c6d8c717635c488d32a436c27ccf14e1a6214568df1465286d93619e558638569ae15a528c31567185185697625432ce313631c990df0e335c618e71b633c32cd30df27c4d8a72c4b90df1320ad264db0a31f44a86d12e0ce538a90f20e337c5f99e24c19cb50e7274124b30519ce2fc679a627c284538a915a2e44d83289734c31c9916a2cccb2f4eb)))))))))))),
(br 117
(br 118
(k 0 0 0x0)
(br 102
(k 7 24 0x16e3b8b50e727c348e10b932c27cb11422645283b92e28c5d83b8c11422645189f33c3645089f2fc26c7488311e284658c917e1f4588a31764083989917e27c468d90d214a628831463245d92a18a32cc309b0b73245288f10e254228d51621fc5383498a1aa3046598618a2248d08935c5f8bb146598738cb07129c438d90d23245f84b8f213e598559c228c5d97a17a17a608e714a30c5c8bb146224d115a18218235cb71222f4688a315a6d8e3)
(br 86
(k 0 0 0x0)
(br 113
(k 7 17 0x12a6786f93a16e708d90cf34437c7d1462ec648b318e16e37ca506b12a33c6485107e1f4324c117e364558a32d437c26caf1b22fc5d8c70c732c37c9d0cf304648652f40ba4f8bb15634c608a51625c85d8479922f46187510629425ca31a62a4588c118e6285c8ab1b2146648971361f45089913e2c4538cf16631cd7)
(br 91
(k 7 24 0x2fc4d9b227cd708d304178a70d73a4274cb09d18c33c950e9204274b312e30c6f8298a739c5d8c709d1ae31c5d8e917239cc91c21722a4708bb1663a42743787f364638bf1ce528338cf18236cb50c911a33c4783b8f6294368c71c229c5983490a13a2243d9b21c26198a0ea2741c8650462d45d8d913e1765384886310e2d4cb1c218a6186298e13a39ca10ab1ce598598c935cd5)
(br 80
(k 7 26 0x5e8d11b62c4528bf1322343f86795217e2948f0c130c558e10d328c2a4194bd2ec3844a93a14627c850a91b63a41f8d115630c6990e11a2944f8951a2578658b50a92f4678e11a22acc70a319627c578c725c6c85c8a3186384748db14a6f8708618b532c588af18237c559aa0c63642546c8fe274388c11aa37c5a9ae1b61ae5d867182274698cf18631ce7)
(br 95
(k 6 21 0x99304548e91be32c4d86d96a1a2388d30da2f8588db25c33ce10b528c478650a91d21326b8e70e2344478e11861325a87d18e2ac4905f1be2746d8a317a1945a88329c17c578d71ce5d8659b20922bca5)
(br 25
(k 9 28 0x13e5a8b90d66784f15e2946b8950d72a428cdb0d32042f4710fe0b527cc10b13546c86a8bd2ac3545a89514a1fc6d8cb15e4b85c8a916a2643089514a39c7098e1362a4538c71c25d8c30bd1b234c364d50e21747498a17a3544489914a31c5c8db1826886283c95e2d42d86718e1dc3989d1ae1a44c8d11b61fc618a51d26f8ea1ec3147386a8d31923a44f8cb2f42541a26998a20c5c8c91c232c4f95e12e39c5e8b518c354890d116a4c82f4af172264688e730427cab0af30c39ca90e736c2c4628d318215c4f87388d032238a91863445d8e116a6786d8cf19221c6286d0de1c4d70af29430c749b21b628c688b3082314618a70a7354708d90af1822f45d84b0ae26ce90bd1c4648fe0de27c5d8d11561fc708b3106638921aa1e46f86915227c598c30df344324990df36c6b8d909f1ae31c5a8bd0ae7484f98215229c6b9960f22146a8d71b232ca30b11ce324638e11ae37c6d976196274629121be3546386b1b618a748470ba35c4a8890c51a25586a9ce27c618990d1304658e11b25786d8d91ce2d46f8d117635cb90a31d22ac688c512a364548d716a384608cb33c2bc518df1aa10c234d915221c3689d0af30437c6a83d0c22ac0d8530b621ce719225c7f0bb1a22a43789d1ae196598e11721665a8579821ae6d8c31f45f)
(br 47
(k 8 27 0x4f8cb1d213e244bd0c926c32c5d90618e5c8214d128c3a43a4bd1a24b86891e1d2344548b91862bc468fa17a4c85e96630429cd70bd17230c7f0688a32f4708a71662e4468d72ac2f4538d73642bc638d736c1f44d0e2538830f22042986891a14e5587b0fe162478689221965c8598370fe248598d12bc2c45c8d10fe4b86f8b926432cc70d132432c850ab14e2f49b1ae73831ce91ce2a4288990c635c37c419821825985d99218e3246892e1a2324a30a914e2c4518f614e4f82ccbd1923048703c8672ec649b2384950bd16627c638d91b65a8254e91ce2ac6885c8a72d4368d91c22a46b8c10b532ccf0e91062d4488e109b112648748951b23242e8b92ac3446a8890ee384630e11d23547b0c91aa4b8749861a237c618d916a25c6a946156354638e918230cd308912a678678c90da29c738d935cc5)
(k 9 32 0xd53449324c348350ca2a45187d1061a26a8db18e34cbd14a30c33cb90a72c429c8f1122344c828ca711e34c688ab186354850df2bc33ce102b9d23545a8c714e23c9b0df05533c4787d16a22431caf11a17a31c4f9721126a9961966c84f84f9be36c688cf1a60d64986998e1aa5786a976182528a3054996304b90db30ce70cf0d3162518b91c21a6608ab1861a6204d508d3a46c98a09d3a4558c51a639c4987909f2e43a4cf0c72944c8749b236cd71d43d83a4d30d333c3c8bd0a60fc34c628d71b22d4648648b539c558a50c52cca30790bd34c4684d16a6a83c8d512a39c5a8cf18e6586a8ab16a1ec519c21a66185a8e718e294678d5152364d10cf18a3445285116a3647091e1a62d4598d51562e4738c311e0ea3e8c91b61366b86794a2346298217a33c6b8350d614c5c83f1a218a0a2688d71363243248d28c1bc688db192608698a71f4438ab0c5146234e70951a25283b89f08e24c688ab35436c6b91e1b6618678c5384254cb1b25784a84699e2ec5985d94e0ea3e8c314a2ac5a8d70e723c114a90cf3846c8c72643046888f16233c618a51b22246386098a1ce558608e912e0e46c9aa0e72bcb90af0fa6b8304e718e35c990cb1ae314638cf1b2418c90af3843846b8970fa36c3b8bb0da264658ab18631c478a71923648d1fc49))))))))))
(br 115
(br 114
(k 8 22 0x628b90df30c6d8cf192284638491a2214639423445485b0ea1c24d89f0c336c3446d8e122c2fc4d91e2ac36c358532cc2843a92e0bd324688df0fa2fc3689b15e539462c4274598bf18e30c5396e09b0ea618a319e166688678e118a2d4478f62c464932156668a717c678970ae2542c86f1462942a45291616a408628ea2fc5b8cd0a92ac4d8bb18e658538a50cb21c4c83a93e196498658c22dc6683a98609e6485598e1765886394211e27cd117a608ad)
(br 111
(k 7 18 0x1c2599862a45b89117e5e8a513233c74817cdb0db1d4388a513e2ec458af1d2628618299622944387f0f2254559961763146d8cf2d42445b92634c19c698e916266817cb319e27c20cc31c23a4518509762bc5b8bf1a65c8ad)
(br 105
(k 8 23 0x3b4911ae1acc114625421c668731c63a84896e18210c548820d64187191a142294549a21da3447495e0af11a478811323b4718749361a2488d724c3b4c30c118e2ac458990d128c5b8d710626cbd0d11da598458e31d2678638b736c33cd500384392630c16ccd0be38c1b897304578d513614a688791561926d8488c10da5b85b9161962dc6a96653826ccf11a2f46d8a112e11e548c113232c2bc6796638c529721c63b4668d519e2e43548d0c10f2538db04a9563546797a1965985c95e5d8ad)
(k 9 32 0x3a44c8c51c635c478d50e332c1e4718d72a432cd133419a35c6715e2c45f8bd1ac528559421d238c548f61963446787b1c60cc5e86d1c21dc508a51d42a4c30cd17a30c768a114a38c3a8932dc344578810da0fc5f8b714a38ca70b11c232c4a8e30da2d43b8bd14219c3c8bf1525d88b13a1aa24c2d86d10e244528ed14e2ac4786698a1845c8e909d14e284478b10ee12c5d8b71722043486b1227184a8b1172174438e913e1ac730d512a5f8b508f17e354318b707f254398c30b71763e85792e1d45c8a9156274e10bd18a334588709160f25d89911e162618b735c06e1e8528ed1fc3e8250912bc1fc810951542fc6d09327435cb509f2f41cc9919a19a5b85b9726885d8cd14e25c20c870cd2e46883788724c3b45b18607a30c5485519a2e44b91e12255829c9d2fc25cb51b310e2ec6183c89a2c4458650c22d47f0a70fa0f25285709a384558d117230c5f89e17e0f22f88727c1624c8cd1866b99614e2dc4c8a114a2a4458cd09e2f46a8af1da6498215e2e43087913635c708bf196324618a117a2d4548bb06e33c718a513a51824cc10c12ac768c31c21c25887319a3243388d06297e2a4708499621d42847d0932d44a8508e119238cc30e125c384ab3a4304648e31c22ac6896e18238c5b97a093304578bf1da1d4628d10d227c548cf1c2478649360e92d45b8bf0861624e8d10c62ac4185a98238c11a748cd1621b44f952384cb0b119a2a46284f1c22f4bb08b0ea3444e84f1d22345d8af19a3b4658e112e2a4a331c4587b1761b44982f07e13cc719e19c4c8d11562fc1026393a26c3a87d15213a518638e1146578ed1723543c8d717a29c4f9662b418e498b71922e44689915a284db))))
(br 113
(br 112
(k 6 20 0x5b8699422f419e2b4af3042d47f18a16629cd90a116e36c5689918a3a49b0af13e2b47497616a2846d8c51a24b8d335c5a8db0c20dc3888d1aa13c3f8c517a364748ad176428ab0c12e42bcc3)
(br 86
(k 0 0 0x0)
(br 107
(k 7 18 0x3a48d13a5b8e51aa1ca364a10d1254518990992fc44850976499265784a93e26c5b86c9a21b24884a8b71bc5d86f942186558c72f42dcd30274d92dc748c32c42ec698c731416e698c72e41e4364a31a623c558d51b6648cf)
(br 97
(k 7 30 0x1222c45587d37cb50be274548e90df3544c85093e1246588b12e1be354b90e92dc528a70b31162f46f8cf14e294254d5172608db11211e6485e84b87f2d45b89f089274548cb14e2945585a95e13a648db394394da86f16a1243f85a92e224648a716e3b45c8db2ec2f4648971da2dc658b11421cc488b511e428458bd16e2cc538971522e4608a51ca106648db31c2f44e8a91762cc528cf16a24c5888f3141e4d1)
(k 9 30 0x648d11b632c768b718a0c1162649ca18a428698a73645d86987d16e2482fc589a63b4628e90d32844b8bb1b65a83e8e52ac2c4750c116a4c8628d12cc2d44b86894e2c4508e90d1162458699562ec2fce50bf2cc324db0dc3b45f8649ca3645d8d51b6518698c51ca1f4a90d11966f8728c931c17e4999e0e51be6993e09d2fc688ed1a63542846a8e91da5a86a8bf1cc2fc5a93217e6386f95216a304498d918e13a5f99233c2fcdb24437c688cf13a3646a83f10a3b4728c91462a44f87b18a2ec7f0b517e344508e90f6192558850ea3147284a8c727c6a8cf1765e86f8559ca2dc6286b0a128c284e90a131c2ac5a9da1d2678448a10b52ac31c6999e3a4458c53243b45b8cf1be4a81a4b72ec2ec7288d1aa3b45b89518a4f8728c736c2ac648a10f62345d8b716a2cc9726c25c698a71be1527286293e1ca6385b8d31ac31c698d528c31cdb0c11b6768364d32cc182498e919628c7286d9425f85b8ab3441b2538c51b614c488d51a231cc90b70d91f4508e91a2264638ed1be2fc6d96a5287686d9a21a26f89f1563a432ce50ea0ea5d86f97a1be4e88505a9d2284688db31c1be2d4d118e2ec469121a231c6099e1a22dc638bf11a33c4d8bb156698688a108d33c5a8e917632c698ab3546c95e14a2f45b8639922ec6a8d30d518e658728e937c2d412e6394a2747486597a19637c8b07612e5b85b9925f86a8bd2cc2fc749560bf31c6f8509aa4f8638c51aa3945a8ab17e2f82d4509ca2445f95e0af13e6f8c13b437c4f9a215e182728c71da2cc689b61ca0ca394bf17a3b4628d12c4b9)))))
(br 111
(br 116
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 105
(k 7 18 0x5e8e1254768c90ae2940f65d84992e2bc5b8cd156508528ab27c29ccf18614a6284b8c51c2294728cd1564c85d8db2cca12bcbd1461f4688731b63343687916e1962bcb303d2ac2acd51ca448394a112e2f4628d515e30cb10354bd18a588d111e294558cf1762847297217a3444389b1861723246198a3b4528650e22342f45c94236c204930cb1da5585e9aa33c91)
(br 107
(k 7 21 0x15e2f4394a112e2443c8a716a116648a5146234294509c21a24f86896e0fa3849d07b14a29c5e8890e623cd90e11764d84b8d50c620c378310992f4558b51da1d47287f1362dc5d9860b730cb30c90953143c8b512e2ac5e8c3166658598b71a232ccd)
(br 95
(k 8 25 0x10e6c9562ec354b10ee2e47284e8d51643546b0d50966285c91a13a244588cb25c2c4b30ab15e2545d93215e2e47b0c31b2324378d50b62ec728371364986c95212e29c498c90d2254708771223146882906e2a4bd0c91a2354198b11663846c8371322a47d0d90b32f44a85518a36c688b12dc354b50729721dc6c85898a3444d8cb1b63242d8370ca2cc5488d16a21c4991e1922dca50ab0f624c4b8a50ee2cc538d118a6685e8d11361c44c86c8b717c6d8a512a2ec4988f1863685d8d11562cc3989b1b2234648db1c22d4c7)
(k 9 28 0x1c2156678ed09d1da1b43e8d506633c5b9922d45d97236c87324bd0ab2d42ac691b627c22c7d0a61fc4c87518e2a46c9a21a235423cc91c236c679220d52e4708d125c0ab344bd18e384950d92343846d94a156344708db14633ccd0d912a2ac578b724c22c2bca3132244418970ee1ec6389f09715e5c8a90ea1466882dcc9364294db079334c50b914a146708d909f3542ecbd09124c5a81fcb116a0de5b89f1aa2ac5d8d934436c6892e1c26383c8b9146669420d13245c8ed0c92c436c628e62ec36c244b12d41d4a50b916a1723b99e1a22d4708652f42345a8e131c33c4392a17a36c6788b24c1d43446915e5581bce118a2e4678b11264f83c8971722c45299a658358d50af2842e4bd09916a4a822cb920c2e49f0bd31c2e4e509d1aa2e43184b14627c3f85c97a2bc498910fa20c5d8c73b4284768bb1b6298768d52ac2e46a91a1b26786289d0c517c578e515633c5a9966186d8cb04095e628950a13943d89f15220c32cc30c93641b236ced2ac30c5b99e1b22bce106d9923845b8cf23433c6293206198a21ccb1da31c6a851156384970c307b3b4198cb12e31c4c8c51461546799a19a1da6d8bb0a22644a8c519e364578b71ca354930db1c22ec678c31c49b0678a136c4187f0c931c5d8e516e3b4384d90b71765486c92a1c22dc9f0d918e558768e12f436c649aa15210e5a84195e688478e118e354b10bd19624c768d51462a46799a5382e4c319633c33c891c22ec4d87091a1ec394a90e127c22c930c32dc2e4d50e11862ac4f8a31326c87098e1362f45488d18628c2a8cb3341e425c9315e6d83c8a71aa3146389912e2ec468e52c4b3))))))
(br 109
(k 9 29 0x5e8559422a46b8b317e17e498769321826189b0cd2dc5186a8ed19a2ac5e88f16e16e3044a88d19a264a117215633c5b8d519a384a31923443b4b334c142608cd27c0f266996768b117a146708a907a6cc5085b97e27c4e8b90cf3a425c990cd152468c914a35c34cd5196429a62844d8b9186608b710e2446799a6cc6b8bf11a0b41a8390671a628ce119217a2a4e90e12ac3046993e2c4658698c50a6254478411ae344598cb1620cc618cd24c3707096e15627c708d710a33c1e89b12630c329da3a45f8c91463f8508629da3544e8610fe35c5e87b14a5387487497a354478629c2334678d117e6c8518768b117226c6b9c233c5e84f1221321e461893304254e917e29c2044b8d111e2ac5c9a60ed1223a4c117e29c8b0ed1c22fcb3065885384488699a22fc6b8451d2218c913a364af0e914a2dc6788f0d33b44285099a264334b11a21d24487698a30c5e8d711a5d8244e91a627c3e8b91ae1d2538c90d72bc5b8cf11e2946689b186384c70790b73846b85c95e15e2d85191219a4587090224c3849f0d72ec5886b94e0f25287093a33c2bc2dc579964b8618d71822c4628e123426c7089919e2ec6b8a515e2e4b309b1c22dc32c5c8d72a46385b92a16e4e88b18a14a5386093e1726a8334cb204ab0d51822dc5789914609f2e4d90c132c498708d72a4354658c114a3985789b146384970a533c1f4548e113666942728ad)
(br 107
(k 8 29 0x1da3943f89311a274598951421244487112e264708c713e284e51161ca5388312a0b1394930bb13c2fc770b11b427cab16a34c488c90b913e628b319e2dc34c638b518a33c5b9da1a6669462b43647289b14a3445988317622c4b83b95e08d2943f89711e2fc4885d0962bc3b88b112274a10e52f42c4618650ae1ac4a8af12226c458cf13a314a70bd33427cd316e324569820ed19e2f40be33cc130ce518a18233c3e8c316e34c509c218a264709561a64987697219e314c915a1725885599a6582e4588c11562ec658bd16a2b4e53542cc3649d1361542887512a2345388910a2d43787312e2fc30c0fe5a93e1544d87709b234598af19221c2f4970af254324b108d0e24e8bf304294a3099162186609a614a498ab06311a21c5183711625c488710b12cc30c830b31dc34c9d0b324c274c907d0c91865a89d14c5f8ab31c2d45b8bd1da264698ab2e42bc5e99e0b522c3e9aa2b4e9)
(br 105
(k 9 30 0x628d916211a6389913e304144a70f20d5314ab09b2842bc8117618e5b85799625c2343049f08e2044c8a9196528608a11aa5f86a8850a92845799e2b4e917a23c598748bd16e3544c8ad11a1825f86a9461aa2f45290a15a3646f08b0b529c5b8ad23c27c5b8e90de264388a310e2345f8a515a4b8598b515a5d86c8ad1462fc7b0b70853545699e708748cb1422bc628bf09f2cc3049b12e1823a4ab09f23c1a4bb0c10c13647b0c51963c85092a16a244749461763e85183291233c5084f0d631c4a97a09e1a45988f0d619e27c9b0e9224638950f62fca504a9d2618ad0bd17631c4f89911e2542f4c118a2cc5695212e1822f88b18e2ec4a8a115a30cb13b433c5d8af1c22dc658d50a929c588bd0c130c29c8f0e931421c194a508128c609da176558449662b4cd0cf14229c528cd0ee234578850de22c618e10cf2dc628cb15a354518c732429c4987d16e1d25f88d0e91dc2947b04330c3586d1022c4568bd1662bc2d45f9c2112478d919231cd10cd16a0973a4d50772fc6589917631c628d91122b4618bd1a223c648b315e5c8e5)
(br 103
(k 9 27 0xc91521e45f8670e21dc6a8c11b215e364990d11b2478970c924c3346490e16e3546c8950ce1c4498c119a508648c312e16c5585f16e1d42ac811aa1822fc528c90ce509962b4e5172182254354538b911a2b4d90c12941ec5f92e1562b45f8bb186668429360733045689d1862e46c95e15a2dc368c913e23c3c8d91964181526a827364648c51762945688d17e2dc4d9667085d8c91720ee5289710a3543444e97e1aa3246889a20c334b30cd1d4324c70b91a24f8638e52c42645d98618e334528972dc1842a88b1322242345b0c613c618b109925c2c4b713a578608c929c294548c315e2c45389f32c569d20c3394438729a22cc528d5146214378a715a2fc668b90e631cb51923788b13e2843a4b7132126548668be1e43347316232c3a4c31062fc628b91a22b44388f1662d4638d92f427c5486c97e254304ab1061564c8c515a1825386c88a1b23d8728ad324324528c524c5e86c8c1192174538e117a2b4a107090e1c2208a50e22b42c8e90aa31c508bd274394c30cb1922fc6288515a31c6196a1561b24f8e915a324b90c328ced)
(br 101
(k 9 28 0x8f1562dc2ac4a9b214a3a84192e1aa5186491616e6385b9661562dca90c90c92845b8c71a221c2e92615e24c559120bf1566485316e1d45993a1262a46087919a2943b85b0d20bc478af14616e6c93611a2242e8431061d43b89b1023045498a14226c438c91522246297a19224c992a44c84b99220c6685512a11c268c10971741fcb50ae18a3344a95612e5e8668de294364688952bc2acbf30ce51222e44f8608cd0cd1aa5384f95220c314bb0d20cd3148d09f28c18a5d89d15630c5395e1123f87d1721765f81f4cd23c1e45d96e1aa508871a27085f8728750ee6682598a3841d4628e52ac538c30e52242746c95e17a334a10b90e65a8468408fe2bc4f8891c23445d89d2cc1b24685599a1dc4b8931c21743e87f1422745e92a16e3343c8450d12cc2386314230c3449f1261525d86198a3842dcb916a5282dcd91ca25c618da09a1723189d1762cc3685311221c4b8e10e12fc284a70fe13a548668af2d4c709d1662bc328b70361345a8bb1722444d992748ad0b30be1b4448d52c4304368bb1721a23849717a0e52845d8a21c23f8194e117a2d8709461b24886c9362543a43a44d8b913a6c8970fa284304e5122558708c11722acb30e5314394931621b213a638551ca5f84a8890ce1dc5f8c111e2044b8bd14224c5584d9ca2e45196a0493946c8691122c45a8b3172314d51862b4ed)
(br 99
(k 8 24 0x334d10c92cc304ab17a14e5f86191a1aa4d85e98a0fa192688cd11a3145e9322b4e506a8cd156688bf18a2f4618b31222b44e95e2d44b99a3797e3541a4669161062fc530cd1f4114728ee18a3f86a94e19a264ab0cd1ac6186c92a12a284bb0cd2dc19ca90d51224e85f98213a4b8ad07f11230c4a8831322c45b96a0cd17c4a86695e186368c112e11a30c5b1560ab2245386d2642ac4193a2ec5c8ad324e90911aa3346c8419521a24b8bd1361d2608b10cd2e41f46a85c9d22ac528952fc304b515a768e1)
(br 97
(k 8 23 0x8d172214688438d118a2f4329461a24183e8d219c3445f96e1a23045e93217228c528d617e2ac648d11061845993a728b114223c6a85b8c50cd354394b50b72c45d86c8d50e625c508af16223c9d0e50f64c86c9822e4214334d518a2fc578a7172394bd384af18a1bc228751222a4538539b23447086b0e61b26a8a103e9b2354728832f4324990972c429c728c90ca2a44b94a166394b717e748ad0669922b45a8e91a22942a4d51e45788f1921bc3a8bd1223845b8e91a21ec548bb13a0cc5685f284334b11562e4ed)
(br 118
(k 9 22 0x1925985990625c2cc850891aa538628ee172314a50d523c304294d910e1cc488351722246a8e516a314ab0a112a2e4448cd0de2445a8a70ee166528b11064d8748cd1a2354930d91ca334a30558e9364688d519a2443b843146214528c50de25c7b0bb14a2d4398c51562e46a8871064f82f49707097a14a6c8d1182182598c5176668d501f982344548a728425c931461763945e85d0a6254498a31d210e688d518a5585593a12612629cd91762c44b8599522747485397a254628d1324b70629d24b88311e1c25087496629c628b9334558e50e128c394334c118a5d86294a14a334708c9156688628a517a344911b2112364528b32544e84f8439563a4598951262746c9aa5782bcd50b9364668c51062ec4f8b512e2cc3b85c89d12a2146a9462945485d8a118a1b4418a91c23445386f1562c44e9d21421425586b14a2cc708c51d25b8498509b22e4518e113e25c528bb15e344748fa1722946c9325f8ad)
(k 9 24 0xb718a1fc6c85d94e17a334970d92943987b0d919a42814c9f15a18a668d92bc2fca90893242b4b90bf15a26c59956176518a11a215e4e84285c97a3642dcd50d934420c7319a0cd2146c87116a4d85e8d519a3243b8831a22ac5392e18a2ac6c91a1722dc930cd1c2344538fa16e19a6892a1a21a26a8e11123645395e19a324519661a22f41986703a1b4608d9192224669421723546893a18a304304d91720b93845d8ab35427c6293a1561b26a89f1b43845792e1921424d8ab0a207c6686694e4986491a18a0fa6c8c92f4324b32fc2ec708b32942e4588e115e4c8ad394324254e51b22945887297225c708811562746a85a85a8e5184688d5334568538c90af1362cc528c1334334ab13a344344609c217234429cd91c2224668a32d4569762a4a51ca1b45c8bd0ce25c6a8a90c51bc7085e9a20cd24cbb0d5274214628be0d13347089d2840c6668d52bc394a707915e25c4e8bb1ca354709661ca588628a917a19c578770ae1945c89d1622cc9915a5f86c92619ccd0ae1f44d84d9ca1bc26cbd0be2a424c6297e1b22f4890ab29c588bb09b284364af0732d47085e8bf01e344378e10be1d4528b125c2fc9d0cd0cd2ecc92dce9)))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro c p hlo hhi q1 hs e1 e2 hr hb
  have h1 : 0 ≤ p := hlo
  have h2 : p ≤ 21 := hhi
  have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 0) [(110, false), (127, false)] closed.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl)
        exacts [e1, e2]) hs hr hb
  · exact one_case (q := 1) [(1, true), (236, false), (110, false), (127, false)] closed.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 2) [(2, true), (235, false), (110, false), (127, false)] closed.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 3) [(3, true), (234, false), (110, false), (127, false)] closed.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 4) [(4, true), (233, false), (110, false), (127, false)] closed.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 5) [(5, true), (232, false), (110, false), (127, false)] closed.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 6) [(6, true), (231, false), (110, false), (127, false)] closed.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 7) [(7, true), (230, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 8) [(8, true), (229, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 9) [(9, true), (228, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 10) [(10, true), (227, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 11) [(11, true), (226, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 12) [(12, true), (225, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 13) [(13, true), (224, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 14) [(14, true), (223, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 15) [(15, true), (222, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 16) [(16, true), (221, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 17) [(17, true), (220, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 18) [(18, true), (219, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 19) [(19, true), (218, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 20) [(20, true), (217, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb
  · exact one_case (q := 21) [(21, true), (216, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [(q1 (by decide)).1, (q1 (by decide)).2, e1, e2]) hs hr hb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1.result
