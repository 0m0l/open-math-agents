import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H3`: the innermost unequal reflection pair
is p in [28, 32]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3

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



set_option maxHeartbeats 0 in
theorem closed27 : ClosedState 28 238 (Nat.shiftLeft 1 27, Nat.shiftLeft 1 210) :=
(br 117
(br 93
(k 7 24 0xc25788d186264568a51c22243689b19e2cc5f8e314235c738558d118a27c6788915a2845f8db14a1126b86a9ce1ae39c7493215a6187396e324670ad08919c508e917e23c6686d1ce658a90491ce33c308cd0da3a4549723b46e8b1)
(br 88
(k 0 0 0x0)
(br 116
(k 8 24 0x16e5088512632c3344f86d1523544687d15a204d90d92d430c5b8d515a2d4608cd22c5786e8d711a2dc5c89336c32c668b71862646082946d29c214508b72345186b8cb22430caf0b525c5f8db2cc3345b88f1b66484585395e1745a87907f32c4b89f1b2334648d52f4284284d51962bc6d89316e6385988d10228c3d84197a26c164d50dd1f4438b50ca2b46186e94a2a4698c73143543b89f14e34c294bf0bf134649a26b97a468a5124850da33426c9d0bd0ec508650a52243f83188d14c2f45f8d11a4334870a7142408228d724c2e49911e1265b82a8f617a658c71862bccf)
(k 10 31 0xcf1722ac33cb70773145e8c71ce264768498cb156578d31aa1341a45c8431a62642687f18e2344487d1aa2ac768b21be354708dd1422dc628658a71a25a8d60af32c6f87196e3b4870d529431c29cd51da1444c85f15634c5a8c516e598c10c51b229c9510a3642086333c33cd11321a24686992e3740ee25cc53840b25e9721ba33ccb0b32945585e8b339c3746798619e3145791e0f2314448e11862d4df1da354a30af077374558e31022dc538ed1aa18e1965b8dd0fe18a3889d0ca1263b8991a22ac768d90ed38c314768c618a304a52542ac5a8c71363843f8cb16e6f8688df1aa2a45e8c70860fc6185518a2144d9ce14e38c638b71362d46a89d0d52a41e4448e337c2dcd90d534438cab0d114e224c30d314e294658c723c7690e3a87387398a1be718d10bd166344d509d30c6383c9c236430ca70df2d43848f0cb18628c6a9ba17a2bc478499ba31c688a71c637c304b50bd3641ba32c752748707095e30c6e80716a1cc254a318e38c469721b23746389511a2749903c9a228c628e314e364639563b4830438b23442d4c31ba3b46f85a9ce1be6387386599e3446e97a2dc374374bd1a239c608e116e3b4750c71be38ca50b51be2f41ba3c9461ba5586c9121ba6985e9c23b4364850bd1b2374739961be638c119c1a41c64e84f33c1e4d1156374204c70dd1a22d4970cf1464584596e1a2598689120f26c8ed12cbf0b907696e39ca7106234478b51aa25c5084a8d91a23544b9562943b4c304514e314688ed17a17c498dd12e5986c8b31722844d8bd12e1b4cb06a96633c468bd0b220c284c30bd2fc2f4b91321d4688ed2747199a0cb1e4398dd1861726f87d11e1be558d90b910a518618bd38440828cbd1be6085e8509ba1f46c8e72cc374658df2dc344c70cb1c633c37cc11c22ac304b30c134c304810bd14217ce70e12dc32cd925412a658659ba3446f8d91c22a4870518df3446e89716e31c3d8e1186364b50c116e16e6e8ab186186688b50f633c4b87d1c66683c8a91023646886597a34c3e8a118e19a448e11c65f8ed27c19631c7389b1aa1f4428af0f237cbd1322245a85e97e1aa5585793a09d3541fcbd16a2ac6f8a918e688308d310a37c3f8e71322fc4d8b513a5b84e9c213e6686685496e2fc3e89317a294739b217a0811265e95e2ac738c71522d4478479861aa5b8619c23346c98a15e106142638652f45f8df13a2d45b8e10d12642dc8f0c722437c5b9262ac384c538c7695a13a26c568179660cd10e384418990be5992a12a1b44d09708a308738d623c5c8df17a3b4364738611da37c4798a16e2fc7387518a3b4a90ed0c52f4d305e86d0de19c5f8b51662a44f9ce2bcc70cd0b32dc418ad18a2bc738d50659162dca905f37c2e4c724c0d6738c512a35424cad05f37c4f86d15631c22c890df1d42bc6917e3b4d10ed0b72746585595a15a3145595216e5185b9821f43b4bf38cc90d91aa39c5589308d2541f86294a26424c810ab0e4428970c92fc364a70c126c24c9d11212a5c8648a317e354770c534c12a274b71be2bc5f87d1422b4e30449822bc3e8930d3324248970c626c2e4b51c632c518d91422b49f0d51922d43d8a714a2e4c70d516a16a4e88d14e16e668c71c6294698c12cc364448b90af3043c8690af27c39c6094609b304a50d92fc4b85a9961f4cf1da6b8294499822e42bc9f17e274284d30952cc192608fa2ac768c314e2044d8498b31ba12c418790dd29c7388d19e2844789f15635c618ed28c0fa5e8a519230c3982d05e274558509ce374668bf1da5686b859982374618c915a3b46c93215a344678c31663345192e17a638648bd1722fc6b8ab166548568579722645f8ed136204538e716631cb706387d3245f8ed37cdb))))
(br 115
(k 10 35 0x990d10e6658c91da12e2bca70ad1d26782f97a3543145a8750ee374568cf152408d71c6668bf0c92842146886d17e2dc768e314e2243c8a92ac334274d11da2f44b8a90f2154708e319e2fc910cd12a38c67802578718cf19c038190579d22dc658ad0ee2fc610f22d43449f0cd3146186690a2f44b87313a2a4528b60d132c578ad19e2a45e8c31da314448a117238c648e117e3f8186669962dc6b8a70a6294678bf1c616c488ab0f22bc4f06695e3b4718dd16a2fc5487717a2843397622c5182749f0ae1c43e8dd1aa24c27ce112a3345b81447f1ba1465f8cd0da1265b87d0b52740ea499966883e86897e3746a8a119a5585b89317e35c5a87710e28c9907f1322b4498cb0ad3742f4cd30c29c6a8d72bc1d2458d71a20c4558d5142196668b93140fa4a85397a30c5a8af1322fcc905295e324254c31322845a8970fa2f418cb70c3274629c619613e2b4a30cb38c5a8a517a2841e451956324ed09519a32c708b917e1f41f4c505e08e18c618c5264334ab1da38c3b46b8e318a21c5c8cb1c2428709463621126b942374bb30438c1da7182121c618578a33245f8b50c129419a6482f98238c5f8b51ba5087193e0d608e518b51424885092a0af186568951363d8648e61821f4d10a5186558508c933c304c507516e28c668670fa21c628ab186374679260763445587b2a42fc8d05f96a26c3044e8a3344418e318a2a42a4368dd12a20c4f8892345b9961c63142d4cb1522ac508ad0a918a5f8468fa33c619d238422c748cd1523147087d18610c6e976638234e91c2254648a90a932c7687d09d3742787495e35c4c8749c61d23445089915228c5792e30c3c8851723544f8bd14e5984e8dd0c72f46a89712a1f44d8a716e3446488d1322e43c8851421fcdb0d70a93b450822cc73243b4649361564a87496e1764c8678e62942a4538c90ee1bc3c8cf1026a8508952cc6d86d8678792046485112a27c448b719a2ec6a86d952294398d72f42ec204cf1462cc5b87b0a936c1366a97a32c529721522045289510e2ac638af1666883547915e17c4983e9a217274859956284354c91da32c1125e95a17a528cf244254e30ad1763b4558871a20976c49f0ad28c2f47698e14a2046a92614a658639921264c8294409da719821462f4688cb12631c568b313e15a3245289f1262e4cf09f1da38c598cf17a5d8db2d4d30db1c22cc5e83d9862dc28cb90e127c2745490633c254569121b64c8e91561fc30c1f4619b62b42e82d11a28c538bd1ba2d45c8e10db1666585e9122ac6789f1d231c7905f9662dc508911c22ac3189b1121262344487f12a6582f99e16e4f8ad10e1522645b9b63a4670e109d20c3587d0fe33c538ad1b628c488e91564b87484d8be2d84a8cf17e2ac6189b1d22dc6d95e12a28c6a8ab14a20c4389b0fa264498a715a3a46589f34c20c698d517a669be2c4384518549861422f4db0c7244384b30b31c24585286f97a29c708dd1422d44f8bf204384244709be21c499720b937c274c51222246e932166678519a233410a6d8a11c22d44c8cd0993443d8a72dc0ea284678a71c2519921462846f8b70a127c288569261925a899099314438528e12e4384950c933429cd130424c5b8ab1121d45f8710752a42a45a9663142649b0b332417ccf0c719e458458a915a07ca30c11662743594e18a5d83a86d11607c5a94a15a439962c4e5)
(br 113
(k 10 32 0x648c515e13a294c30a529c3e8b91ba0f25b8628c315e2ec6e8cb20c374ad0cb1463544d8a515e36c618dd22c3746288113621c5791e13617a5b8a71b65a85a9661222d42dcdd192274408a10a131412c9f0c52ecbf0b91462b4d7162728cf12e18a30c6a8ed09b33c5986786a9363147686d1164386196e1a4394b90a11aa2145c95e14230cbb0a513629c6189d17232c688e919e4b85a8af2b4196498cf1b65f829ccf15a2f45d8b714622c5f8e509317a5a8c33242945e8d515e2fc568cf3845898218a17e1cc2f94a2743e8af1362a4768c30bf1725e85e8af1b613c3587115226cad0cb0cb294650bd09b314448811522445f8a715e30c6b8e90c51522f4ad2842bc5e96e15e30ccf0a916e304284ad14e14e728bf324394629661722fc6b8491662dc6188b0bd244768972ec688368e91422f42788114a3b45f8cf15a2ec6d96a384c706e8bf176164214b914a2dc538649121922dc9d0a724c5689116615e618d73942944e8c507e324568a726c2b4b51c23442f8b11da264678972ac10e508811ba244448d515e1ba5c86e97e17e538629063447086096a08f2fc579261ba142628d10e633c5393e1262bcb70930ba3746289f1da4a8344cb14e3042f87f0b32bc548b91c2354a50af35c588e534c152568bd0fa1e45088116623c16a478a70db324638cb06d2f49b0ad2947085093e13e2dc5a8a112611cd31a21922dc5e9ae1ae1ae648a50b734c4489314e284658d116a418518d516e35c688a711e2d4970ad12229470897166558628b718e13c4185b9ca35c2dc5697a2043a8ab0ad29c6d89716a5f85f8ad16a1165185195216a5386292625c3e881374589b21222d42eca11562942bcdd11235c374d30c321c3e87696e1862ac5a8dd12235c850e527c374cb0d525c374cf15a1865f85f1ac238610ea1a4418890762141f8a512a1ec658bb11e28c438af152194568b719e5e8c70cb1862dc3d89f14e2045d8b30d53744c8578cb13e21cab16a5c8488449ae2546e8971426c84989b12a2bc3d8579721d44c8c71962f4d11d22c4df)
(br 111
(k 10 30 0x5686e96e628d50e2344d916a2f427c5b9c20c729c6e8b71ac24c2dce117424c24ca7204384cf0d10d53846c8cf0fa2944b0e12e42f4bf0930dd1c26c8d5142558638a713e1843b8c517a244408b90f6768668bd1223846b8bf2cc2dc648d50b32e426c811a233c6e8648b70ea5181ecb711233c6a83b0e21bc528b30b7124930bf1b23b4ab0d92843645e8b314217a5b8a319e708c71e43245b8bf05e204528b90e11723446490a2b42dc598752f42dc9f18a18a509ca488a317e1a414c890e6284548d716e06b384348cf16e1365687d1aa6485f8c60691ae1f4319926286b932136418a51ba1062fc6b9663b412c418b32e49d0669aa16a314b30d217c6e85098e2b40d5264930a627c830b32fc214b90672ac2b4cf0d51ba18c1ac6919e1ec4186e95627c258bf1724e8198549223645c8cd0b32fc5697a1661ec244b919e2ac649ca618668c31c21526487f0c51523646792215659829c669563245993e18a2782f4911c219c870c72fc2f46384b0c7144708b319e1bc548570fe518d70a30b330c648cf1ae284b50d918a27ced0a11c22f4148ed09e33c518bf294254274ab19235c768d91ba4484388f07a28c2d82f9220cc378cd0fe2ac17c668ce5c8528e1075166558cf1923646e84a9861421d49f0bd35c2ac6c9da14a17cb918e3c82f8a10832a4398b309629c558a519e344e532c33c334ab10a19a528d512a1924c8811462843d8c30c90b2204348c518632c4998e18a334b30791662acb70c91c2354598991563b45293a1662ac708a5394db354618648d21c4418209363741266499a152558618ab23c264cf11a1862587d14a0ee5f8618ab14235c668332cc1263c83f0a220c2d87b13612c1e4bf0ba2343b8ab0890791cc6688d0961dc168710d61f4348bf0dd2ac6719e6c8418c30831245b8b519e334649721b2284618c91da28c5c93e1862747685098a2f4668b519211e17cb909b0be2d85c90614a2acbf09f234234dd32c152658b711a2fc5a85597219e6285b90228c26c5f90e0d25e82fcbd12c2f42ac733342acd5344124508c90ab2746684d0ee146568591ae26c3a86b96e1ae448668a917a5f8518e52cc5a9c21522ac708294832fc33c7f102234364b70ab19e31c870e516c2ac9f0c93343247b0c730c3347088517e30cb3079156274ed36c4301ec6d85b8a726c2b8ed3245c8e10b733c268628e21c26a86d94a136384ad1561962ac70912166384810e135c3249927430cdd1a24b8528e1192354678ab18636c2ac2f4e119232c3246b94214a408509661566187099e1ae3e85e9aa2546d8ce17a3942888f0ee3542b8cb13e1d4248911324387297e05f394b90c91422ac6188917e0853845089b14a30c598db39416a728631f4384508c319231c528d20a1394cb0e52e4431ba5d85f8689923b4508c516e30c5e876902136258711b21a25c84d8d92341c4dd14a10230c6c8a12cc2ac27cc91ba3647682f97229c6882499e6582f8bf17235c275a90ea2845b8cf15a708688d903d2e4388810bf30c6b8dd0d713a364ab07928427cb314a1a20f4e11aa518548c314e384678d116e1a25f8658c33b45e8d70d72cc728a316c11c4f8570a61dc1585b0d133c328a30cf3844085f1662ac528d91ca30c4a8b71da6d817a2f8b7384388c5186264508db1da126224679920ea6a83545587717cbf0d512a5c8dd2ecaf0e517a0a32f46889b1563947b0c930c568558c62645b8dd0bd15a3444a8cd1463745b8e52242f4768c91a2264728860c6374c50a529c5f8db0b713e3145788f0d62ac6d8991ba394b30db0bd2cc3784110e26c558e50a2374618c533c344598529962bc7297217e192578bd3542bc6a8ab1722944f8ad1ae17a708b71ba29c6485b99e2cc2bc648a71662b46b8ab10e2fc528950a122433cdd0a72e45b8923449734c588e9)
(br 109
(k 9 30 0xcf3642bcbf1ba35c6a8749361b23843d0c20d9384748dd1ae2787092a2045289f0d92dc618b307f1b43f8bf196458d90c21943e8b318a23c6a8951322dc6198218a3545e8c30d52e44f84f8c330430c15cb92dc1825c8811861e44588314e3643d0cb16e598508d933c304dd06b9721ec6e86595e17a5384098617a598e11fce50628c12ac3d8490c22dc7489f11e2fc618659c21ca6e8609921ca598609ae3986c8e125c3a43a4b912e2fc648dd186384c7030ce12b45585917a204384b710e16e5c8d70b9354598728b718a60870992668911962b4349ca3145b8811322e46e855086324708af0cb3a416e3c84919a10c488c915e384748fe1c24b8668ad19635c6e8611aa3146489714a3a4730e122c2845e8b915a32c4c8b73045f93a18a3842dc618c519624c5e8a114e7285293a25c6e86185e9d2608609661723046789714a3a47098e1863046e83b18e13c6c8971564c8d528c1c2364e91ba1fc2b46599a18e4786e8ae1b24c89f0ad18a32ce50e52cc136708dd0f631c628a517e3a4394a12f42b4c918635ca90e511a2bc598729721427485292e3342bc910e535c548bf1921fc618dd2ec12e748c719e2cc4a8dd1c22f4668e534c384699a22c43341663a4af19a2e4c10af2a44d88318628c5383048f16626c4a89f0f222c558c314e6981a4a1057314468c3152344539761a65f86095a1426a84b9962c4ed)
(br 107
(k 9 28 0x1da698c71c216230ce50b124c6695a1fc418b30ed1c2394508508e118a25c5a8b33643846c8a12ec34cc919e2c4a31b22e43986793e254e10851b22186290614a27c368a618a308569863244e8c71a229c30c5d8a314e31c6e89b394394a10e52cc384d317a334589821822e46883b0e2172768c30b31dc268d31263146c8ab19225c588bf264384678d319a1cc4e8bd1663642cced2dc31c27c6c8a50f617c558b714234ce11361a65e86293224c538dd1660c3156528c119e364e50993345899609b1422c44e8ad1322bc288cb0cb22ce516e314618dd1922ccd50538b51622dc5982dc792e411a488971cc3b84f8c31a212c5d3640ee6c8970f422c488310ee2c4518b919e0fc4086d0f225c4f15e1842f4344a514e0fc408618ae1dc6e8a30e62e4648cf1622bcc10972b420c2b93a1a25f8ab04c9b224c578b717e2c45c9a615a30427cb509124c558b11920ed2bc9d0b530cc70dd1720c4678ad0813044e8af17e2c4658ab2141564687d354e9)
(br 105
(k 9 31 0x6c89f1262a4638c315615a24c284c71b2304458a314a18e24cb516e7485692a5f8c715e1826e86f0fe14a228638f20a53a4510e917c2647711217e3a49b0d90cb2b46e8771124b87495615e5182ac2ec5514a6c88915e2a49f06c95a4a82d4bb1ba254518a90ae204910a515a2bcc33b4182768d52cc3546c8a91121dc4587498e17e5086a9562dc328cb12a0b52946a8d93842bcb309509f2d4568a315e30ced0b31aa364658ab16e1d4608b6538538ed1b2374238d50e11423745794a1da1d26a8ab15e4d8598259263582f8491c23b42a4a10ce1426387b0d518e28c711562dcad0a515a2ac638f20a22fc6e8d516e1f44987b2d4cf16213e12a174ad1523745184b0ed1ac3b4630f22445d8679660f61da4f8bb152658af072234458b71263543745b8a90f61e4508c30b324427ca50e6176498550732545a84d9b2708bf1625e82bcd51b2304558cb1422544b8b317a33c6e85d8658e92444c85b16a142558a30e90872847f0a11e45e89519e2a4ed0d526c5898a1c22fc608ad0ce2d433cd516e29c284951961125e8749320fe6187498a1d2294609da1d22a4ab1ba2cc5899a07692e6788714e2445b89f12a30c6286c8a73843b4ab15e1dc658c71462c46a9920932d43a4669962f4598af1ba1ba2b4578cd17e28c619c21ba4a8c71b21d2628b1192688748a70cd33c658c517e18a638411462245b8b31a22c43f8951862f4648af1ba5c8e5)
(br 103
(k 9 30 0xee5f8cb12a2aced0a1324172768d515626ca90ed1ec3087694a274518c31262bc12a6c8a710a204688b911a3144b87b0cb3245689b14a2740c63c82495a324c10d521c5b9c21b26e8599162cc6497e1666e8608f61565b8648a91b22342d95e15e2fc648b216632c6888d1e432c6d0a115e374254b70dd21c368a6192388648ab23c3049f0dd0a92dc9d0bf1923749318a15224c689361b24085295a06f324528c51364c82f9867282e4d90cb186374e50dd25c5286094627c4286c94e1ca6886e88717e28c6a9665a8b108908d364688d51ca1ca438590b116c364b709b2843847307315e5585294630c2ac950a1184294364ed2a4344768e1162648688c31b25a858972374bb0b31ba3446a8ad15223c588b517229c4b8ed1c2638548a70ab1863045f86496e164304bb15213a5785494a176409c216e2944c98a16e6e8b31622e45a99a1b21965a8a11ba234628d11622fc458d51262bc5d8cd2f42ec2845f8c33041d8931323745c84c99a17e136668ed12e344478fa19a25cc90cd18230c6709b1722fc2491a1ca2ecb70c11ca15a3948513e2dc5c8bd27430417e509ca294428d528c15a30c459ca5485b84b99222c26c771761e46088509a17c6a95e19a0d2648c30e625c5c89f31c324638b915e3442c8bf0e6214518a91ba2dca70729522945d9962c4e9)
(br 101
(k 9 27 0x2244686512a26c2fca90e21425684996a136438448a119a26c419163445982889d15626c538a50ab2fc17c7710e6188f08d3141524d8b51863345f8ad2f430c568cd1a228457932728dd17225c4f84e8539523045e8d10f2224314b31462e42b44f9b219a2f48f07f13e2fc538a91a24986088f1123445c87f0d22a42f8c90e62fc538dd2ec3648738415c478669561946e86697e19a4f85584e99a3a82ac379ca30c478af14e1b45d9521522bc970cd2e4172668970cd0da17c498611767297a06723c364a71ba264618b912e5a827c7099a394548bd14a24c4c8b510e6282b8d908d2ac5f89f12618a4384e8ea284448629ca2ec5384e96a639d21b22342bc4e99a1ec20889136324364d11aa13a5f8c315a2844a8348a90c50ca3a4cd1a22ec5a85f0ae1d24d87b11e16a26c790c53645f8c3394274dd0bb3844c96e1561b23946094a2b42fc8b1662f4508459c21c25186c87496a2cc2549d18228c628bd2e42e44c8a10b92ac5f16e0d93845a8ab1724886c8e11423945a8c119c3845f8d10b61fc2f88f1462545a8b71225d85c81ec75364478a31762dc568bd1423a49b02a89516e304d927c314608709a21b24c8709421425f89d0d92e4af02c8d13943c8c71b211c598b918a6a845986768b1)
(br 99
(k 8 24 0x688618d128c344d5136294348ad18a2f45f86a8dd284284ab0648ea2dc324a11aa2f4c13946c8a916225c2fc558338dd3642ac3098215e4e8690e623c4b84b97a2b4304831860d13646189b04a25ca90d91822e4618de1822e48b0d92ec589da2d4218552bc2cc670931642bca903b156d682bcb3122368598ed1462c47290e16628c508508c515a578b116c0d6498b71621ec7691e0b119a578490d64584198615a2fc4884505099a478c51cc30c568a91ca5386c8cd0e621c3587d16214c4f8e218619a5784495a194518751562dc58992186364c10c125c22c6696a15e334478771421ac368e516225c5493a11a3946489d1625c85a8cd15a3b454976748e1)
(k 10 32 0xc11ba17a6c8c504d982648668e60c919a608dd24c4884596a18a598609720c51ba609462a4688b103e9822e4398810a63342bcd514e264244a10e12a46c8dd03c97229c6a9a21423748d0499a219c3981f0e22545189b0f21ec5c8e117a364b30a91b2568b109b18a1726a88d13e224288990f62d45e86a8c5324384a70709a2348458d12cc1d4a51422c46e9761664e9ca08d14e2d44d98215c3c88b146244334d90cd3943945a9a215e4e8629c20ee3444699219a2146089d1023385a8669ca19a628dd1c2528688b5224364d50cd11e2745189708f2bc2f8559b20b926c5990617a5a86692229c648559a20af334890cd384b705b99a2d4628a51462743783b9ba16e4b8890cd3543e8ad11e2f46b0c9166364688ad2643242bc8d1aa3844c88114a2b47287511e2f4a10bd08b364668e10852b42b4ab0970e1334648fe1121465e8e52dc2ac3389215e508508cd1cc1aa5e8a7172294508671ca364810d919a394b31ba244384578d91ba324689825d823cb709d3744d8d51a2314a91627486086099219a6a86b0a6344568649c2254364a90a123423ce90c126425c304cd0a2354468a10ba3a43589915a2a42f8952245885594619c324dd02084b9822345c99a394708558728cd2dc3f8e90a62544f9b21820e2428ab0de1144b84711a1245087f224394990b72a4364a50d90cd284528b911a264d518a1aa51864865374b30ee2d40fa708b518a334648610cd1c23a43b8a515a184294b31ca1c2628d1146428568e50e91322042184f18a26c5999a5084d8e51922d870952116488dd1625d82842f8e13347293a0c5176204439820fa408970ce16c109d22dc3f85b91e21c23c5990616e5487514e1666299a19a4c8951722ac72870946192384d10bd0ea28cdd0c514620c5c8a71ba344508f23641422cce92743446c94a18a2cc17cb9152344334509d22443c8d91ba6a95e76810e708630d626c3288f1226285b99a2cc334b51563544e86697a29c508b915220c6c8498609c22e46e8c50ca2a45a86313a2f40fa6e8ab1c2314a31221422e4192449562ec5e88113a6a8708c117a3744e8cd27c2446086098a13e384b90c13745a86c94e1b25488d0dd1c22d49304d9b25089d2dce50dd294688990c916e384688cd15e2044685b8921dc364a316a1b22dc87037946548a50449b2334990d9374364408e11a24f8388ab1a23145289d15e418429761aa2ecad3b4588394558530a72442d9ba26c4e87f1762bc4c8ad10e25c708a107315214a628691ca13a5987691210c5c8930c5384384bd0932dc3b4bb334688214c51ba15e3845d86d1122944b89b33424cd113a29c509822c4e92fc1aa06f3549d146304488b70c127c334ad0c519c364b90c91b2598d1384384bf1162944c85d89713e3846488715a1fc1589b14e2bc4186e8ad14a20c689821843649116e2cc5f8993a45480cd274d515e10c3485f16e2b4749421c4708dd13e34419c9b0cd2442bcbb0fe22c5e8810f21dc558b9146768428d917a10a4e8510b22ec4483b8de2d4458c90bd304214990c120c2644f8bd15a498608d918a398364b71123a4bf15e1a23a46096615e274a50c50c93a4768b513a304568e12ac224768e10e62ac4c8c517e669ca2c4c3)))))))))))

set_option maxHeartbeats 0 in
theorem closed28 : ClosedState 29 238 (Nat.shiftLeft 1 28, Nat.shiftLeft 1 209) :=
(br 118
(k 10 31 0x688458d139c718730e32d44c8cf1d217e5c87395219e5e8dd023cb139c3a8cb1322f46e8589723384e8cb17a6b8658d71aa2f4718e71ba2e4af1c2638428e313e2445186703a2a45e8e11b63445792e29c3c8871423146486d8d119638c478428a11964d86889b2b43446d0cb264294e90db1c62c4870a53145385297628c2b4a90a30d12ac638b115a27c628a716e2ec6a9ce1a2284418c50ba2045389b16a38c314e70e72245e86898e23427cd51d2578559660d127c1b4db0a12344d87f14e2746786d95a3a46397215e2ec5b8a915a16e6a8cf1ce2f44f899166648578ab14612e748599321462a4ad0e716e2647918a2c4689ba1123746284896e22c4f8cf13a18a658a508323c2ecb31721965686594616e6484f96a2c4e1304384d511231c4f8b73a42183c8e20bd2dcdb0e92e42f45089b2cc354910e92741ac4d8b717a1c43689d3042bcd109b2c42dc114b30ea30c5c85f17a0ce6389e1aa5386d8649363b8689ce1926b825cbd1822142746095e11a738a91aa5183a8c50e931c5b8c10af0e66d86d94239c6b87094e1825c8608b724436cd50d530c1e43042b0be2fc708c321c3a45b8bd1721c4538d718e4b8d8825485114238430be2f46b8c72cc5b0a318e384990b3192384478d71622e46889d1ce30c7f06d182344628db1462cc2f8c31ce31c5a97638ccd0dd0cf1ce568cd18a36c5e86b0ad2945f847992144558bb08708327c5d8cf18a3744b85684919a2ccbd0e71063883695636c468448ad2144d98204b98a2f4a309e2ec4d8c712a2fc438a50c52b4b102b13e1b4588448e73041cccd0c129427cdd0fe31c5d88d0ab1e45f87115a22c990738c91ae194ad1b62244a8a50ee2ac5d8dd17e31c628af0c11ce35c6488b15a2ec991ec31419c629622cc5788b16a2fc27cad11e18a4b86297a1325d87b32c15a488b11b62ec398cd1926182ac8908131c5488f13e1fc538bb0f625c214c10972b46785594a749a61c22e4678e71ba2d4588739921a631c790cf1822c47388f16a508478e92ec2ec8d0e11a63b8598e917631c7393619e3246089b11a34c748771ce438d10dd10623c488e113621c4b8b919e1b4739560b92b42e4569823541a86f1ce2cc9f0bd15639c5a9461921826988d16a28c5d8dd1622f45c8e729c2b4508ab1361b45d84d9a2122388e90ee23c3545d14627c7396e1522843f8a71062d43488d13e1dc2dc9b162374638239022ec6886b0471ba26ca30d52e46997e13e3045a89d0b210e568790b525427c6d1461bc6884689b1a22e42b95619e5d8459622dccb06f18e2345f87916a2c4388e114e2eccd364a12cccd15a3a43f84d0aa1d4548671ae2943b89714e2dc284c916a1165d8c513e114368830c31162ec5c8ab1d236c4f95e0e327c618ad1662742c45b8cd1924586d9020d64885998a1ec558bb1d242835c8513a2acc70b10ab2e4508991122dc748a914e1a4698c515a324bd0a90da0c44c8951aa1744783d1422343c88316e31c378cd0b72fc649b208d2e4588ab1421d46c8bf045254254790b92d4254c71ae2eccb37c364458579322dc4f8658d229c384bf17a17e384790cb30c364b108b3243846c8c12e42845f8d118e2bc658c30d92141aa3a91a1865386096235c6793617e33c6f88d1ae2f4a90c10c332c688b919e4485f98a1862dc638b117a25c628d51825186784d9823143e8b718614e688c707b2c4bb0b73343046c88317e31c468851922ec659660b93542e4c10d526c5b8a316610e658658cf3642e4c52ace5)
(br 116
(br 114
(k 8 29 0xc11362ec598c314a2642786d0ba25c5688312a2e4588648cf22c38ca916a1645586489b17630c3e8e308d224538dd0b12fc418a905b2b45a95e1d63345f8c709b1e4408c309b1ba30cc10c32242cc950c32b430ce30c311a648458c328c264b90e32c433ca914e4284a8c91422c426cb90cd21c2ac6b13e0fa518ad0af2d45385397e2a4930c70693345f8a315238c198bb1862d4b70c91d638c5c8b719a3046197a1862c46483a8eb1522c44a8ad13a136668e32142bc7b1722645b8bd3140fa468cd1562544d8470bb1bc324628bb1d606caf0af204334a10b519a2bc450b31563a8668b51662785b97a16a2f44687d156538bf0eb19a2bca919e6584d8eb10230c608a914a334588b718a6881f4cb102234458bd132374344a515a24c5c8b1142354d9)
(k 10 30 0x9f16636c6b87917a12e558b90db1a23546b8b11864586a8dd22422c6b95a2dc2f4c50d11722c42c99e0ea27c468b918a2c4568a10db1425a90a14a32c5b8dd1aa2b4648679ae4e8588419a22dcbf06a97a2fc6e8b72ec2344c8891ba36c5d8870bd22c508c313e2fc658d70d710e6795e14a1064e8d116a36c568ab1ba3146a8d72a4eb12a1a21a25e85f9b62c4718c918a1921166d8e31023145f95e16235c688bd0f62a86b8c317a38c3a8bf14a3148d0618de20c950b1274314b909d2ec558618619c62bc518d113a2fc5d8ab1523145c9ce1060a229cd717628c548b91b6344970d117e2d45e93e0752a45189d17e27c5285692e254598c938429c29cd715a15e4d83d92a154208b909b28425c619c614a2f8294539425f8578bd0d627c52962324cf0750922bc348ab1662a43583794217c628bf1c22e4dd30416cb518a738b317625c6d8e31d61161a4d517e2a41fcd70af1aa2ac548eb1ae2fc3b83d0c2314338e615235c7590216a3a8578c50c53ac6b8bb1540fe35cb50c2204204ad0be15e4a8bf1820d6354c50d53ac184459564685a8ad152224758bf07a0ea4e8970c2254408a61ce3ac568b312e6786a84e9622fc598bb18a4c839caf1d62fc6a8d712e1c42bcb50e72ac2645f8d71564e85a9763e83389d1165b86a8b716a25c758b31560d65689d12a35cc906f09733c33cb718a0ee4786090216a5d86593e116498479521525f85a95a5c8418419623544c8469921c633cb316e2ecc31c26382cc9b16a3145b8ab1761765e8cb0cf18a4a8738890d632c2a8752342ac4d8cb2a42ece10e7196224758b30e22ec569a21562dc3b8629662d44a8659521c4708bd1760cb19c3c9a209431032cb72f45989b19e3242f4950b3354234a10991365f8558cb2a427c528e734432c5485717e2e45289531425ce127427c284b305125c6e8a91ce3246798238ca12049b11a3240e87d1961665b8710e63844c86597a18a4383c92a0f26e85b8ae2a47385499e2ec314bf1c62b4930bb17e2dc6e8e70562d4628931c6354a30b713a2ac6a8b315a2845f84b0cb2a4708b531c14439cc50fe24c7187193e25c6e8d51823245e82f8d50ba1a46e8871261842d99e19633ca10851aa38c2649519e3246e9765799a162112638db14e21c7082492a3445f8459321366684c8492ec3345d8ea0fe2fc6690a1022143681d9162546d8eb1ae31cb90539722ec4188f19a2fc578d72a42c4668bb1c225c558d71a25b8549961c226c5189514e12a5d8b110a334618af13e12a688db2d42c417cc71aa36c5f8a71726285686690a384c10c10bb33c29c8512628c688cd0933843acb91621625f8b709f314a534c29c14cc510626c5c88516a11e698a90aa1764587d0ca1863d85492e0923b87513a18a23c5c8ad0d32543285309a20c30cbd09f2644e88d1526a8538c530430c5a9422c430429cbd17224c24cb1097186528498bd1621f8a311e6b86b89314a25c5690e136136478759562eccd04e9ae0673443e83f9ae528bb1962042382b9720ca344bd0d12a4294b106719a2f4990a534cb705b1aa35c478b3146264334b71522ecc70558ce1d63c8cb13a2b4498b9182334509ba39cd9))
(br 114
(k 10 33 0x384668910822e4638bd0f22c4468a11263745a8b31b215e6885e8b11c2628408dd2a44b8598be16636c30ca533c30c588e135c35c234c718a718eb0254e130c5e85e9c62245885888d1c2638384c318e4d8a90c31c238cc50d91c239c549a21a2384438c50e129c5486c96618a5e8b10bb2ac4b82a8c538cc907d14e2fc639ba3aca30bf1ae38c27cdb19a152558cf09f15a294408cf12e29c5598618636c5f8e31ce1a4679221865d8718c319e4d86b8db20c30c518bb1662fc30cc91561b66e85e92e4686e8679b239cd10cf13e14c688c31ce2f4c70d117628c6c8db17238cc51d618a092568b912a26c2b4d910a2f466897384c10ad14e28c188b31ae3443141e4ad15e2d4688569666182bca33242cc3e86f2ec14a5999e334146374c919e2f41dcdb0aa2c4668e131c36c2c4dd17227c628d114a33c374c91c239c33ccd30415a2ec5f0ad14a2f4318c90ee31c4189111a2c45c8921d46e8cd19e4e8eb264c718a3642688719a1e44a8c104f8cd2e49b0b12fc5488d19e1b236cb50c51a24b86784d98a36c548b91ce5082349b16225ca30a117e3d87388319e5d85c8d137420c5c8e714439c6e8991522e426cc32742ec6d97a18624c6688519e21c3e8a913e2746c8dd17a5686088d2ac30c6e87398e2543048d0dd2a4558db19e11a6686d97a1ba3c86097e5984a86090a36c628ad16625c508bd12622c668ab176708498c11b22ac5d85d97a13e488c738c7596e1863444933c548771021b42d4a71ae1bc4b8538e733433c668e21862b4890a90652b4318cd14e458298d11b619e6b8a91f430c6d9363ac304bb05994e224378971ae2ec608eb2342745686b1162cc4187d1523ac2b4e728c1826797e0cf26c5a8710c626466873146224468a71d635ca102e90e18c688a3112334388a908a2346b8bb17e578608b31b62d4688d71d62bc7509331c2b4e30c31521f4238871061a46c8a31122bc378ad04f1d46785794215a7186693a35cab0ad1b217c3a8c516a20c204c30ca2542b86b1a23623c83d97e15a6d8bb0730812d45f94231c7185f8cd2a4758992dc2cc4e89719a3ac3084494228c3acad15238c638bf0bf2dc6297a0ea33c5587905607c178210a712430c5f0972841242f90e15c5983284b93a468599161562cc618ee0de718274a728c3446297630429c6188d0c65f82ec932f42ac678bb1a20b45f8b511a578eb324cb0af1ae24428879112254378750fa1423d83e9b63342e46b8db14e3686b93a23432c6895a1966c85d97a2fc344638c91962fc4d8a70a738c548db07f15e2fcb50bf1b62ecbd0bf364930a106c8ea5f8711821723f8ad0b92f45488d0a212e668d118e2ecb70db1363344487515218c718af18e3245e93e15e17e6589b0ce3644f8c119a224cf0cd07f2e4528ad15e0ec6b86b8c123432c9d19e2ec5885b8e319635c468cf26c29cc92ac2fc4d85e94235c3d88913216e4b8790a911224c4a93e19a5585595a1125389d0ee294689c23acd506d9aa17a6b8cf0db12e6189d0bd1b6548354db1524184e98a1665f85f8c52c42ccdd04b8bd17e2ecc31562bc5088718a374b90e71522ac618db15e2545088b0c32f43b86d12e2fccb0c517219c4c85d8b92845a8a914a3542e49f0d529c314b10cb33c6e9921761ec458a71023744e8cf08128c628cb16e6884985f8c32f46a8ab0dd2842dc8d07b2745386e8ab12a5286b95a27c588cb38cdf)
(br 112
(k 10 31 0x29c448a5052304578a107d30c5f88f0fe324738ee1b2354478e71a635c4b8b717e37cad0cd2ac5c85588717e39cb105d8c118a32c37cad0be1a42bcd30e72fc26ccd19216e2bc931ae1266c8c31b4cf0d91624886196a16e33c6b8e71361dc25cc50ad2942bca105a95e2b45f9463543c85d93a1a63e839cc10a534c24c758be19e34caf0bf2e439c7909125c314bb1561ae6c8c31b4e306f97e1562e4c10bb25c3a88716a1b26b86f992172508d30e70bf3045c8ab2dc6584e8751aa20c578d70d639ccf19a459762e4628870821f45685d9d624c2b4df0f61764586b942093314cd0d716a314568c31d6348618bb244334d50c328c24cbf0cf34c37ce70ad1461762fc519d621c699c60ca30c4e8d50ee38c528e7364810c50f233c5b8890ba294214679362e43f8930c122c294a316a38c38cb10c339c2c4830b90bf2c4518cb1266f8668cf32416a4986a9c630c528c934c0ea2b4cf05f334518c91ae12e628790c5186608a516a26c21cd30c138c739b24a8658a71ce14a578d312615a5886f92214e5a8679421aa5b8608eb2fc2846992e196518759c61466285386095a28c7187198a294698b51be26c739b24f8608bf16a29c6985399616a304758910be204518b914a34c9d17639c13e39cd916e3ac4398a17622c718b71722244d8c514a274538d333c2946a8d91722b45d8b517e6f9661be09532cc91762e4598c10bb2fc488a316229433c9b1c634c19e698df16e20c598a110e3ac518e30cb364ad0a717e364b50ad09332c6f8b116e2fc718913342dc2cccf0e61ec498851562e43389f162304d50ad16237c5c8a117e21c5a8c939c6b95215618a568569961624986592a2d42b8d305399a3e86f8671a61e45a9aa1b21962aceb0ee34c5d8b519a3243188a1422b4224d311e2d46a8730d23149f08912a608698b318237c6683116a1c46296e12e334398d30ee2ec488af0de304568870d632cc30ad16e354449c60af22c1b4cd1a63ac598e318a5f820cdf39cbd0c90ad21c4a83b89f2f45f84099a26c2b4d70cd13a2287516a38c2b46694a1be274cf1ce19a2744a8810ea35c718571ce294890df1561ec478470ae1546b8930ea39c5289b12a5c8b30670b52fc658a51866a8c53442b42a456897166254508731622acdf14615e19e2bcad16e32c25c51152152238448ea21c688e33340ce568a31662dca50d31b230c598a12f4294678d93145c8d736c2cc2f4628b30ba1f45289115a28c588993ac2cc7f12a0790d61d4348af15a09c1a8612f4718b313236cd30eb2e428c548db15e2d42b8511362e44a94216a23cd119e10a3046589115a29c4c86d96238c3982c4db1c65186d91e344cd19235cdd)
(br 110
(k 9 31 0x184b71021c66a8ad13232cd313a39c378a119c658850862f45188d1262843a8451662546986593a2244b8cf18a2645c98e18632c648488c728c478a90e318a34cb30e31863247f0739862a49908316e324d10d1132354598a51925c9be0c31e4698ad1aa2dc37c568a113e1fcb91a21ce6384a86f94631c2b88f16e35c698b92745f8bd1b63885c8718a10f6134678a31562645489337c5f8db17a39c6395e18e344254d31362944c8719861a637cb312e18634ca30d318a4f839cdf1fc34c870c71a65c8db2d438c548b91b635c3f8971462bc448c31362f4628bf29c29c1a9966f8951ce2dc4d85114a2a45a86f99220c498db1aa1be6185792e1be628b90ca1fc678bf1ae2f4b10a314e2c4618951a636c5c8b31523444d89711a3146f9821be39c30cb10e22dc428d711e284608890e6324438a91b618e37ca30b12bc5c8d30812cc678a517e38ccd0ab18a196718d11ae31c678c90ab21c3445594a30c27c638571ae30c3e88f18a388588ad0ae1b41b83112e278658e328c29cb90c52fc5a8d30e31964d82acad2f424c55932304739b21962bc5086115620431c930d129c2bc509b61222d4688c114436c8707d2e421cb10a317e528358db126294508b921436c688b71322e4cd0b711a3545889b1321f4528d31562849d08309313a4f8db1462fc638a52cc2e4638491562644e8c11622fc5a9521662bc5889911a3547f0d510621c638b10932ccc50cb14e30c558b91423143a8a51526c84b8a70ea2a427cd51961b6284a3182146438638e20ea4286096a14a31c32c8717e488438bf2c41f44c86f13e2c44b95e1326c8c52f4eb)
(br 108
(k 9 34 0x19e38c6f8b913e17631c550cf17a4b8a70c919e3d8759621d6418468ee1924986f9021d6478648b91b43acd11961021f45398a0ea314314971d66189b0bb1863245c8cf17e6a86a8c70c937c368b1172344618ab2942b45b8d50b91b62645f8d137c628cb0c90da5387593638ccd0c515a1b62fc5887f17620c5e96e31c6786d15238c6590a33832c6d9d6164438c91220ac348811421d65f8a71621b65e8a51ae30c688cf10a16611e5f89f0ba2ac6d8d10c317c5285f9aa1726585c99e0e6649be2ec2fc2acbd1ae354689c63348b0b91862946b8a91aa1b422ce319233c4f88119a3149507a17a2ac4b88d11e2544f8d519a15a5f8d114210a628a718e30c2b4508cb0cb1c66687b18616e6b89f14a0f62fcd50b314a1a45698a1aa649be0cd2dc6185f13e26c4c8c915a1625f86297a16e2b4ab14e344eb0b71c6314688c31d61d6354bf18e6d8558eb33c790528f229cb50549963543e86a9921bc468970b730c508759661d66885f9062ac23c6598a2e4588a50b30eb22c4d87d11e314248991860bc1f88d10625cd70eb29c278bd12a28c2fc648b71aa1925085f9522542cc810c929c2844c9620c322c438811525e85c90623c2e4a51a219633cab05e8961e4218a707623c4185d12a1dcd737c11a658750ca2fc5c8871ae2c44d8c91562f4688cf15213c4a99a1aa2dc4f8a51061ec5583e8eb31435c9b14e344e306d15a26c3ac590e23143e87f14613c2e85714a35c5c89513e2f4688b31865a93a0e329c38cb71b63544a8c51a233c6189f1322ac5c8df30429438c9f1a22644d8b115629c4a8b91862f4678ad1b6698e7)
(br 106
(k 9 28 0x38c4a8490f217c4e8a91761a6578c517a1bc508c704a95e2e4638ab18a17c4e8a514e34c448c93046789f09e3345f8d71322c42e97230c5a8cd18e12a4489d0ea1e4204d70d32fc2e46188113a22459099102628258bb2c42ac388bb16a204588c51261d47d09917230c588811bc2a4c90b91523245893e1a62143c8c312e2342e4b513e2a46b8c917e308578bf1261e4224d716a1d43f87d192688428a718a234689b611624c688a715227c24cc919a25c4a8d715633c910ab186254588cd1b61ae31c578f216636c718c727c2e4649221b6629426f8648c116e2ec638cb0a630c378cf1ae13c4c8bf1624d8ad0bb15e15c4989916e1f45685d9b60a21225d8bd152174294790ae22c5b85f0e22b4659a6152648b10951a66686d8cd2042ec5e88b102224538c513e324c10db2842ec36cd319a26435caf0893043f85118a2b4ab0b30cb2ec6d82d0c61bc628b71ae2c450936156689ce19217c31cbb0d114c658c11ae0de598568af1ae1bc429362642cca10b31ae4781fcb318e2a49f0bb29424439c7f18a24c2ccbb0d32a4378d113c2cc5d8d11862b4428c70f61822ec6b95215231c9f1e42ac6b8b31a22643e84918a11c428ae15a24c658b51321bcbd0c51a21444c8a90fa30c698c113e11c5a873112408568c714a2bc6891616e2f45d8b515a6684f89115e538344a108e23c5e86895a1fc4d8ab0b23046b8991161bc398688bb12231c698bd1ae2e8a720c37c638d715e314698bb2c4eb)
(br 104
(k 9 24 0x18e34c538cf0fa35c4384e8ab2bc6186993e7186b96213c2dcbd19a264548bd23c35ce31b61d4418a70f62dc2249915227c5685f93a7186708934c418ad19a28c5489916227c65820c6b92a5784893a5585d84796236c4f96a19a6381b4b11562b4328890ce1d45a8c71b635c628771f46482bcb517a2644586916e31432cc933c2bc3b8c902a95e538b51761165585e8c20f433ca9122334638b72e4df0af1423145e8b50ee334338b718635c288cf152264a50c711e304448bf1422ac2acdf10e33c33c568c12745d86397214a3485294e1b433c718c93143245096a1265983b91a3342fc538570b528c3e8a50a518a568359821765086f91a15a4f86f99e14a29c5989d11a4c97a758668549a629c648951321fc3d8bd1162945089105594a2f41f8cb06b3241e49911a284538550c71a6668db28c24c5584798e334518b30b33244c8a12dc34c5b9720c728c2e4cd13234c9d06388f14e32441946578448368eb34c3c8a90a925431c510c61564c85589932c3acb90cb20c17c638cb274c1099314e7)
(br 102
(k 8 28 0x2b45990a24cb708d3245086b93a16e5d86d93e2fc2ccc30c332c2046d9621965386d97214e2fcbd3ac4c82dcdb33c2146d8a51462845e85f19627c5f8b919226461891304166324c10ce1e45e8cb07e1962dc1f8590c219c7d1222e4398c31b4698951521262cc2c84710e144468b11722f42cc628b52142f46492218a5089514e35c2f4508b116a2545c9962a416e6d8cb13229c5589f1921b6678c31e4244bf37c23c758b113a25437cbd11232432cc10cf21c2ac590cf14e3ac448b51a62f46489b27c2b47f0ab1d65085e9461962745386592634c3f8c914228c448912a4196338cf1823584984d9625b8608cf30c21c538c50a2214658b11722d4368cf2ece70e708f32419cdb19e2544c8b51662e426c6d8b912e2dc5a8b3132658a917e35cc70951522ec3389f192174638c317a1dc5f86914225c658a51b6578e3)
(br 100
(k 9 26 0x4e85b8bb2f4508a71ae17a678679361525685e96a10a3e827cbd17c28cc50c71bc1844b8a324ce313232c6792e23c698b11760f6508930be18a4483b94a2f42a4a316e35c638358639422c4ad06d8652844f8d715a2dc8b08b1b61b6248b70d731cbf09f0d731cc30a517630c6286793e31c5e9726f85d8b51c62f44c8d318e35c558db0cb37a35c718a30a92fc5889b16e1ae558d32b426437cad17634c4689d2942c4638d713236c27c498972f4558bb2e437c6998a7582dc6789b0da32c4f8c311213cc11a635c378c71324a8758d31ae1d44a87b14e2e4618a115a33cb30ad04795a638890520d638cb718615a4383c8eb2c42a4af06b6e427c4517e09131cb30a906d3ac598fa1d634c990eb1b62a4518e311a30c4a85198e2fc4c92608f34ccf08b0aa1ac298210821f45783f12a17c718a51a616634c3289b31c34ccf0d330c590d316a264758569b65e815a718ce50856859996224588710de2fc3d8bd1425384585d09a0ec6388916218c2f86593e2dc508c315e2fc4c982314e7)
(k 10 36 0xcb095284428ad17e6f8d715e11a5d8468a517e2ac508c312a0a124c438730911965c8a712e2bc4c8cf0ad19640871956558a10ea1cc1d88f0fe19c4c84a9a631c5c8b70cb2fc22ccf2242140acb917e38c488658c61d4c30ad1c6519be1464f97a146284568d315c1be5c89b0df13a29c5b8a313619cc30df2945f87b11a2ac2e4d315a2e837c2fccb12e1f45b89f0d61be3397a1be6983b0df13a6b8bb0d71726386f99e2bc590719be2bc388571a61ec4389919e35c4b84b1361b45689f14e2dcb506f8d31ae31c4f97217a48899037cb938ca10e21725a8cf08a2d82bc2bcbf1422144e88d0fa2644f97a1c64b85e96a2cc538bb0719be2844c8b535c6385e96e1c6678570a237817a6f85d9862b4658b310e146639c634c2f4cf0a612c690c305d15a2bc508ab0c219c518cb16a7188113e1f4318d319e2645d8c714e3c85d8df12a264598d317e35ca902fccb1ae2dc4f89312e2ac4c8a30fa5e8af18e17a5d8470ad1ae69838cdf19628c5786718e618458bb33c38c658d32d46506f81f4df2fce30df2ac3f8a70a710e698b70e325c30ca50bf2ec32ca30b927c21c990df2d43486515231c6b89b19e5883f8bb1261f4518e30a3176698af18e19637c510679a65686591e17a38c5b8af11e2b4658c2172348498cb2a43c8598e322c1443e8c715238cab04887d0c21b45c89915228c439a638c578d70f65286593615e34c638e218e1766f96218e30c5188f05a1726f8d728431c9f0d30b318e658e30c72dc4c84c99e29432c870e227c50834ccb1be5c8bd0c72c437c678d316e274638e31461b4bb0bb152294508bd1c633c5889f22c2dc6f8fe1766b96a19e11e2dc4c8bf06e28cb518615a6f85c96226c6b8cb2142e4548e305a26c6b86f8ba17c3888507e1ec5b85991e2ac3e8991963a82b4d329ce704a98e2b42e4d30f225c508df36c2cc718bb0412342d46b1b628c32c738a11ec6985c93616a2fc6d8e21322e4678ba0a536c3881d166204d5836cb90c4430bf19e2ec9d0b519e1027393e08b2d44087f17636c224b30ba278598db21c39c518519962ec6d06f94228c658fa0cf2746988115e2fc6105c99e38c850d71c631c6d8cf2442e4738c30ee28c4389d1b6568678b919621c568a31b62ec930cb14a36c618b329c1727185f99e2cc6d88314a39c5d9521e41966786d12629c5c8bb13e31c718511b629430c6584c98e36c368a713e1a4409be28c31c519ae1be4b8738a31fc1ae22c4e996548529a61be1426d8e319628c4b89b1ae5696216e2b4ab0c70ad28c3c89d03a8a115a204459ce6f8d31262ac7186f99e27c4b833cb50a137c4f8a912e234388d30872b4639961a633c6d8711ce5c97a75829428cbb0bd0832b4389a618c2f4a10d72bc5f86391e1ae4386b8699764c86393e2d4588ab05b14e2ec398c711634c5a8c332ce70d32e44689b16633c36c5b8e717a1b6294598a922c658b11361ce2d43f8c716e26cc308318e2b49d0cb29c29428ce734c1b6578c3136679c608733c6b84396230c33c9f0d72dc368a706596234ce70cf2ac59838ca11ce2b44f8db2d433c6d8ab1ce5e8658cf0cf35c7197204533c3c8ad1ae30c658569c61c65890a758df30419c38cd30e32d434ccf07d2fc24c5094a35c5d83397a2646189115e0cb1b60861e4b31462fc5d9862945b85c94210e4788915e1862ec6588915e2a45f8ad0d25e86d86997231cb10cb1866b9be1562a46d87717a1e4528bb1421d44c8ad0bb17e2c4568b53040926d8b117a2845d9be13e2c45f8b315636c6b91e0d65c8af0cb26c284579867387394e11e37c598c708538c31cb10df30c31cab0e723435c4f0e72bc2ec970df16e678718df0ae1f4588de1c635ca30ad0408ee1a45c8971626f97a1825385e84298230cd33acc5)))))))))))

set_option maxHeartbeats 0 in
theorem closed29 : ClosedState 30 238 (Nat.shiftLeft 1 29, Nat.shiftLeft 1 208) :=
(br 117
(br 115
(k 8 25 0xd327c6a97a5388714a30c14c5e8b92ec2545e8c61aa5583a85f36c36c5c8d70be254a90a723c304af0750be3047d06f97a5f86d8cd11e274a108b14e5984e96a1aa304338531422946187519a2ec6d8af2243544395a31c36c548bd0ce1bc658b313e2fc5187b17220c5785b91264820cc70c72b46489d1aa14e6082a45393e11e458c70a66585e99a17a31c548db1862bcbb1ae588528db13e2bc368bf16631c4d9a21061dc448bd18e2cc5a86a99230c5c98a12a0ea4c8c31722c40ac9d11a08a5288317e28437c891a631ccf)
(br 109
(k 7 23 0x9935c668df1da0c1284bf1023446e8b10b72b43346e92e1ba16e6094a1ae33c768df20c2b8a70f626c6384b8a70ee2dc3e84b1322e419c5b98e35c468b31a21a2668d30d328c7690a19e19e23c4d9623445689d13e1825984e8ad14a5f8529ae3b45595e0af25c35c77324172518850cf34c608a919210a5f8911763347688308a2946397a0ea2642fcbd19a2344a84f19225c618a50f21f4d9)
(br 100
(k 7 31 0xe911a1126885d13e14a598bf1ae28c608532bc1644f9620c434407e5798a1cc6909615e3b8c71c22d47686519a1d4368e315225428c6f8d113e38c608ed17e5e8598d51da2fc6b8459461aa3788d1626c8628e31122745d86716e35c5888f1da5c86c89509d27c5a86d1662ec6f8a917a38ccb)
(k 10 36 0x618b30dd29c2946f0b7244708a30fa1864685397211e2e84092e1664a86890611a568b11c60e228c5697e1c62fc528b135c769b227c6694e14c2ccc51ba2dc3d8e314a0c530c438e3344708539521aa2dc950e11a2354630619823746d0ab18656868855874986538c51c2374488b71bc314b90ab0d916a334c30ba1ba5b8688d62a45c8e123c5883c8d528c30c708dd14a5f84f8a71b218c368530e2294719ae1362d45684f8ab3546e8551c62941e4d71a24b84e8c516e2fc6b8d11d225cdf1da4284e8df18a1865885a9c61b23446097e20c28c27cb715a2cc5f8c116a6b8688831ba1ac3488d172254518b313a3047499a3b4a10bf0d92dc538d70ca1ae2746890a16e2d4538d710e27c1f0c316e27c6b87d2842842dcd91a22945388e18a3546692a1b23185b9c608b2d49709f2b4588628b71c63045f8b13840fa508ad16ed58718d90fa29c568b1234284688e11b23f85084c9c63446e89f162354538570d21882845d1c229c429be1ae274688b11c62d46f97213e3343a4bf15a31429cdd16238c284df224374688df0df3546b89512e364668c51cc768b60df31430ce113a2ac3344a94e2fc30c4c8a51c2354d90c316e4686f8e91ba24470952146608468992e4364d705b98a304538df0bf25c688c338c3a46b86a98a3447193613a23c538e31ae28c9f04294e3545488b1a238c348d70fe268ed1dc14235c4284294e3147183b9a2384768ce18a2c4748d50f61443a8ed14e14c5b8571c226c71916638628b118e16c7188d0fa2e43a83e8c529c2b45096e142478588e916e354628770ae1bc4d8fe18e3745993e16238c5988b18a6b8ed34c0f221c539aa2c4378e319a35c6384b96e3445f8df1ba1cc548ed13e274bb0d51ae2dc354e91a61ec6e8508ad31c2ccc10c338c3a46a8e314e3743746398613e709621462dc6185f0c62744d8e903f8ee6a87d0d537c384b10a335c69806cd51624a8ab17631cc50df15a27c438a714a2fc5d87192a34c4c889344768d92bc10a1ac519ba102598a118e37c708d909f1d2688688e91365286f8a31d226c6c97e0d52cc4d8d11be18c3d88d1421743c8a30a32fc3a8b918e384710dd17227c7089517e31c689a603a9066f8d50d31065886a9d226c688d931435434cdd1c22fc2e8b50df3445c8ab18e364910df0bf2ac5c8d118a27ce30c51a2384548a31c61b4398a51be26426ce90b11b2314af0de374bb0e9146264718b1176304cd1da5e84585898e2ec568a30b13643b86b1c214e668971822a45989d05992a1c4374ad35429c6e8e92fc284df0952d42b45388d18e7187187d0ae2c43186f0ba2ec5383c92a1ec2fce912e2a45984b9723345a89b1aa5e85c88b0d92cc588e330c14e748ad0de384358d70b3254508af17631c698990d72e47196e1ba2746a8551c21c4224a90d51f4608a117234c05c588d31363345095a25c254e30668fe2443086f1c22e4548d50a71c24a8971a6304bd0e31723a4c709b14e6b93e3b4cb0950e92c4548c10e216c2b83f0a12943a4d1146364254ab0e923c4d8304a52fc2e4d70b127c2c4579760d20c12fc3b8610d26587b132204718d71c22bc11c254e918235cb10650ea6185b9761c2558539a22946993a0b92845b8c115e38c5d8d11c21cc6c91a0de294538b91a2234558d70458ea19ccb1b25a85a8e31463045c86f0df1dc5485385a8e23446f9160be4d85a8c61d2578810a712e19cb11760ce2bc4088b11a2ec831a63645286f98e5e8538bd0e2274304b91023a44d8e31ae6685b8890bd1c4288830ca37c2c4c113a23c2d87719a35c6898a3b4cf))))
(br 115
(k 10 35 0x33c2dcc315a2ac3b87f16a162538a10ab3145c85b9a218a041184cf1a22d45b9d213a13a19cb912e29c568b518614e2c46a8b70d619c2e8b52ac6299618a254578ed14e374bb0cb08a2b4618a710a36833ce917630cbd1c666833cc91862ec718d70f232c548371c23545294622c5f86e8931da13e628a11722fc28c28c6a8d72a4a70c30e128c9d04f9623b42b86b0a91b43184b98a18a538bf16a162314768bf2946186286f3465c99617a314538c31922e4669d21162fc5c86508a196498d71021f4578551ba3545b8bd1326885f89309332c5089d0de25c5e8850c62dc274c308b2bc2dcb10752641fc4e94e718498a513228c6a8b70cb10a3a45c89927c618658e3132548b10cb1f43344c8c316e2c48908b1866b8264d71c65e8dd2ecc10a130c2c85f1963b45586f10a588658fe114528a30c638c10e114529c63b46598212630c478cb14a288748830e61ec1b88b14a334950ab14619c6297a14238c6d06d0b73a4668ed1263a8659ba19638cbf1361c624c268a517e1043786d042144618b50ad1d2588308ce1421946e8bf16a60992344708718568c53a4518b51da11621c3d996186468618da3742f87f08b17a18c6e8b5182648508e326c3a4ab0cb1cc32cd11c2348438619463a45f89519a3246e8931562c4688748cd1a22b4559962d47095217a2c4708dd136314bb31c19c748e1132116648d51721164986398a2bc688890f227c408bd1ae29cb30c911a2e4408891426d8648518c92842f86f07a254184b71aa2ac5d85b8d52245786d1d21360d25d8ed334264930a129c6586586199a3b4648bd1b617a5d9521aa284548e919229ca505b15230c33cc91d226453876936136258308d62dc26cc712e0da31c748cd16e5086388914e658669565684b8cd1da42823c5e86d1526d8b715a25c678930db29c3a4668cf2341fc678970f6334a107f19a5d8cb2e42f4d708f17a29431ca90de14a538b30a5214224af1022e46d9a21962644988b176718748bb17a26c2a4ed0ed2844a8650b738c2849909327c32cb308d2e43d8cf05711235c3590231c33cc91b65a8618a10b2132668c914a20c498658ed31c428d510219a5c8768632b4398b50c71da3246593e34430c409d21762f44c9ae609a60992f4618ad19a26c4e84d98a1ec29ca513e2d47485e8709023142d88917e14e5d9720be30c3a88b19a3a47107098e224538c51ba508698cd32c11e5f88112620c338a119a30c2f4bb15a1122d8af1d25485e8cd1962745c8e114a11632c6e97619a5b8ad0c331c578c51d25886285f1422fcdb37c3846189d0c3314508db0bd176384579621623848f0c12d4284cd05e8b136c9b19e0a12dcd106915a6585696617a30c6d86e9762bc4a8b50a732c678659a21a2598cd22432c2f4619462d44086093e25437860942334588af18a6481f44791a1a4688c90a73047089f0c92bc588810cb19a5585594218230c509461666d836c6194e5e8688cb29432c648710ca15c578631663744e97e5485f8df1ba314204c10dd18a2c44d8b71c425c9315a344668c92e4e5)
(br 113
(k 10 30 0x6289b0bd2ec428a915a29c2ecdb1221422fc4989518a36c569961ba24c428cb2dc2945e8b511225c6e8bf1b65784596610a2dc5a89717a32c3d84097e274c307d13629c619ae7289919e18a2445b846906274748db0a528c2d4bd1622b4354768e532420cbb0e51622845e98617a314e10a110e2b4748771b622c538b516230ccf0c31aa11a6d8bb16e3a46785d936184518529c21c2568b10ed32caf07098a1bc4e8a11b632c538cf1925f982172314234bd13a1ac25ca51ae196568678e517a1dc1083f0d62745b8ed186578136658c21bc1b47d15229c428b318615a7489d0e933c19c609325086b9b617a35c6d8531da2ec5b89f14a25ca30b318a27c0b82105a2ec6d89708a0fc338771462f42988b14e3b4bf0af1ae274618b70a61c45c87b34409e2bc618b71767489b17e33c6d8a91a25a8678a117608c458c30ce2e44f86d15217c6d8a51ae3445f8ad3247098e0b70d72145f8af1522942fcc319217e508468ad17e2bc53996728ed17a17c708d113233cab0c10cf24c3a8671322444488b1362bc4f8ab0d618a2bc638e10ab284538c11265184989f1324a8608c62e46b86e8d71823443449515611a5c8c71665b8294c13245d84b87d079182768c714e2dc5f8a932c234254b715e33c538ab0be324d51ca6983f897087354568bb14e1b61141bc3f0be24c628ad2dc354a90e51c42dc438e10ce22c36cab09529c548bb0e23b8569a2142324538711c21ac488d512e518728c515a2acb316214a2d44188b11a394628971cc3141f44e96e6b8698c51ae142468e131c3946b8e11522c45597a0872dc2248b18e29c698c51ae2d4bf0a707514a658a30a31545088518a20c3e8a912626c5a8971026e9b24a9ba5c85c9ca12c6a84a9a61723f8618ea162354910d526c354b30dd2ec34c5090215e418509321aa20c5d8e51ba1ca698cb214354930af0c33949d095172284518dd2d43745c8529ca2cc6a89d1062d45d9120912e4b70b11725f85d98e2b4254cf09935c24c5c8493660a41b87316a2cc548950c32844c8a30952942545087f0c61dc399ae0e60e22595e2dc2e4c719e5e82f4ab1ba254568a118e354d90d915e2e45e8489ae13a368b10af2842f4990b526c2dc930b531c254cb0ab16e699a23a4df)
(br 111
(br 116
(k 0 0 0x0)
(br 110
(k 7 17 0x6c936628ad13e18a5a8b71162a4728648cb344324b90af3542e4648cf1b22a46a8ad1ca4485b8cb0cd33c548d11ca498578d91723545b94e18a2a45c9660ea658d119a4584d9ca2044a85793e3144c8648d91ac5484b88112a618688c31161f4ab1aa5882b49b0ee1926b8a71661d42accb1aa2d4c7)
(br 107
(k 7 19 0xd32f4568b71c22d45189d0ad15e2d43186517a648698a32ec2ac354d11c22d42f9321d43845f8bd16a31c8513613a31c478791362145d8bd1a62ac4b986102314a516632c24c24ccb15629c57866966264518e113a21427447986394a104196e186598bd14e254478bf196294d9)
(k 10 34 0x5e85e9925c8cf08b34422cd508b1746d89306a9722b45789d1b624c6498a19227c4984f1563145698e116408a906e07735464832477344408db05e8ee7085c90e12e2c4ad0c91fc324688e51863543d8c51cc2acc71242bc2c4e118a30c314db1b22aca10e11262f4548ab1863544b99a077384488c51b627c6789d1ca25c5596e1762dc6d8a118a5a8708d91ca2f43d8c51563544e8730f23a8688d90d918a5187b35a2746d87093e1c2638ab0c530c5d8cf0688c510a408c724c2dc244c52f42b46c89d0e1284750d12d427c5c87d35436c2b4e118a3545a8d92bc530509b633c4087b16e2ac5d8b517a3144e8a91aa528618b715636c3188718a18a4f84984388a3944095a1564c8284ab1e45485c8cd18a5185096a12e2e46c8a61ca36caf0b531c5d9da162192518ad05e9463c87b0c31bc22c8919a1720a52445c98a6986c95e1aa5585c98e38436cb5324af36c588e517a22c2bce106192e3a87090a1b63f8618f22e44885c90e1864c8a91b21922f4a316a1b2384ab0c531ca10a10b934c708ab1b22b4669a21122b4bb0a515e2b46899e2f82ace10ab2bc628cd0cd18a5186d8af264384910af33c5a82e46389d3243a8cd0a12c49f0c91a2314428b518e17c9306c9726182dcd11861d4638cf2f424c3b9aa18a16a2145188b30c314af16e27c639da18a5d8688c516e1d4678db126354568e11da698d61aa364628db1c22dc6182f8c51aa334bd0c51d4354cf0b92ec5286c8b70d62946989315e2ec638c30be28cad0bb2d4950bd0d916e2f4c914a1a22bce106931c3d8708922a433cd30c91c2344308b905a244558c710a24c4c95a1a26684f8c93543142e4bd15a6184e8a51aa264db09d17a3a8629da418558d30e10b52ac578bd1a66885c9922a4668a30a136c6c8750b930c324cf0c917a3543685b1261ec6d8c714a33c6c8cd16a344c50c317217a698a10ea294284b50c31b6558c71b27685a8ed18634c678b91c21d4bb23c1ec4a96e33c3b82f10a25431871274324d118e28c668230ce15a4c88f0c92a4558750c51922445489d2c418a618d119e4b8bb0db2d4284a50b11926c8619aa10a284d30d1394354668b519220c16e508b121c528ad17631ced26c0f42e4870f21944e8b515e26c5b8bb0911a63344e8b515e6885e8ea1a22149f0b9162334970831c22d4c70bd18e5086d0b115a6c8e50d51c21e4548d11426d85589b1a62bc5d8b53b4a70af13e2446c8ad0ea34c2e4a104f9aa2ec850679222eca706b2dc2b4970ad1764d85d98e15e33c708bb1aa518618890ca29c5a8d519e2ecbd1ca1da354628bb36c3545c8931b219c508bd334b30db0db3545e8b71222cc2f4d319a1a64584a98615e5186d8bd24c36cb50bd13a2b42accd0e630c548a30cd26c589b20bb1ca628a50b72f4368a91862b4c904595611e6d8b71661562bcad0e52ec254b5192708c70b11ca2246a8d90c61c25b85f0b130c5a8770b134c21c589762746386a9da324b90950ab1aa4489d0bd2e44886a94e26c3b86d96a2a46c82f8d53145b8cd18e6897e0f218a648a71c211c1746493e1926d8628d21c25d8d919a2fc688629360a92245996a1a22ec578751b227c6292a1163246c8630ee1a44d89530c31436cc91c229c688648d212e5289f0aa3644a864986112598708fa1b2284ed23c23c5f8bd16a29c1e4c321c23c528c508617c368bb186254b10af13e344268270a6244458549b62cc5a8509da1a25889518614a224bf0bf29c6993a1861625e8770c32546c8e11a22ec5485d8ed1422a46893e18a5984896a334b907085d254538b514a0f62fcbd16614e2fc75186394394db05f10e284448a315e30c5c8952c4ab0490ea22c5d86b13e2cc5186293629c6d8548b512a104af1560da2f99e0a5284558e117a36c498b331ccb))))
(br 109
(k 9 30 0x70824ccb25c448831863143f8b310e2dc6b8b90af3b46a99a2ec3845b8b91662c45e8e91ba2a46287b34a30c52837132354a306b8a12743c8af34614c1e8c912a15c6e8e912e2a85b93619a4f8124af33c3b4cd0c6344af07a224518b90ed32c3b4b10ed2643b4b30a61da274568cf1321cc3f8b90da1c4508de35c418bd1263742c4528b91ae224e90ed354648c330411a1d2379821d23a84512e344768e11562f46586312a26c5b8c32fc2ac5f8c91ae334398af16e2944b89b1863747098e1d235c768e10cd1e4448830e11d2428708e91da2a46f0e12fc32c970731da2287095a1da6186599218e6a8bb182338748ed126274578891a22cc508b7136538748cf1ad3745584a99a0c63b4c10792143846393212a4f8450e92dc18c3c9020f24486797214e6a833c609da254708dd0c11b41d4539523545b06a9d24d8508769463747096619e15e5e84f1562e44689514e2fc6e8e116e3a4638d523c3a4bb192344d30d3172254528bd19a2046a86996e16e4d86599e2ec6185692e304688bf3643741b4e11562bc4f8d70a11562f49b0e1234658b30c1156548598bd19626c6b88d0f6374608fa0ab2e4d50b90d52ac2dcad11a10a638cb07e35c234430cb2a4578609ba1b26783493e378558549ba3344f8d715e2cc518571b2384930629562c4598dd146204708c71e42c4468cb1c24483c88d13e2246c8c50c53845192e18a5d8568578d732c6a8b713e31c5d94e11e1826e8ad16e1b44f8b31ae19a708bb1aa3146c8e218229c6a94a12e3045c89f15e2b4638a514e0e62945c89b2cc3048330ce5)
(br 107
(k 9 29 0xd932c428b113e0f2578bf0d929c3e8a112a344e10d90e132c688a715e2ec438bf10a2b46a8cd0ea2d8ab12626c354284c112a142658d90d92d43644194a1763e85a97a1265789d0c127c3046a9220831566a9721aa4586c94e14e234ad3943946584998e0f25789d1223345b84f106264649da14e24c5888d10e27c258ab0ca0b93845f8c119629ce50c524432c609321c25b89b19e0c72c42e4e510626c5a8993b4364c919a354a30d9196284648b7132304688d52cc33c384d913a2f45988b08b13a768688b90e124c678ab05615c3182f0f61726c84f1361043a8c11062d45e8cb394364bf0d93144c986568d50d13b4458b7132334338b309e14c428af17a374658659823243945789f11633c688c9196708428bd20c32c6e88507e274568b7132184769361c23045797e1aa3047085f0c220c6e8bd1963244c8cd1c43b4b50991622e45e8c916a214668b73643546c8bb122184538d11062d44c8c917a4a8c51cc344648a71b2154588ab1361961764c88f16a30c649da16a4a8c116e2cc668e534c0be458b11721dc488a30aa72c2e8930f23542d49b12a194364b30d92745789f15a17a0da538af0d11fc1248315a1d427c9d1721dc589821262c46a8608f60b23243593a1263b85892a1da3283790e142318ad09329c3b4c331c304bf0ed18629cab0d118e1ec29cd915623c2e4588c724c2acaf0c126c2d48b196264d30bd33ce9)
(br 105
(k 10 34 0x28c658bf0862c45b83534e11c6a86c8b13845584d8d53a4ad17a304284e10e92c4354890b529c3287086527c2fc550e932c3a47f0b515a3a8468da2ac29c608770892d42b46798e13e559da1da20c5587f1421cc4f8e13745b0b11464286e92a08a17e7686395a29c3b8950ad14e448810ed2c42fc288811821ac1a8dd354304550e90cf1127087d0c11161f4ed06b3742fc538b2142338679622d98e33c1cced17a2d4348d53523643783d0f60fc6e851066238178d50ae27c5682317a11c358d90d92fc6e8670ca0f42a8961162d4518dd0fa1144f9960b13b4679221da1cc578dd08e0f4278951864b8768c119e24c6e89508e13c6a936268768c112e1da5f86c96e1d26785698e2bc518d512a2f46e86787493e364519c21c23a4a92941d26a85297e14c3d8910bf284608748d929c3a4cb0da25c15a678bf17a1624f86c996152519c21822d45083e8ee30c2987b1060bc258731961624f85192217e228410bd2bc31c5d3b42a42fced3742f45b8bf25411265956318658e915a0f4708bf0f63542d4518e13742fc6a9621b22d4ab18e3c86e8b519e1bc4f85d0d62443b4c30ed32c5788d0d919e7084896e0da4a86e9aa2ac5f8618a111629c4a86b14a2fc30c8113e32c5586796e3843545a8a31522b45f9227491e14a2fc374a319e17e7086e96a146488d512a1ba5b8a70bd1e43b46b1565985289f156264658539b2224578b10da2f4598971420cb15e2fc3d94a214298bd082264378529662ac2fc2293e1562d9da2d46186a92a15a6786a936374c507499e35430c5f82896e234578a308a14c3f87916a23ce10a91ec4f83a84298211e5a8b10e629c619da1da628609661c26e8ab3341d26a86514e2fc3785f99e2244689f1823343b8bd1962c4418b312e0af16e568cd0f22f43e8b538433c4987d1d21945389f1622d4558cd3b43a46c8931da2f45589730c1125788b1b21045e8b113e25c5992a0f23046a8d93146e9760a116a32ce915a3345e8c505f1825f8748ae2bc3a4810e9364228771ba19a27c5a8bf186708b318e688568678ea304558550ca30c7087714a2dc628cb18e254688d51466486c87485524c354b516231c4a86a96e28c5587498a264658cd17a2243f897186344648b31ba5c8e5)
(br 103
(k 9 29 0x1c22cc4e8ad11a324558a117e1725386a8be2dcd90aa0bf172374d90a91743585b9922ac354830ad29c364bb3b4518650b92d4578c513e26c30c5090e658ab0ee13c568508619b24b8388a114a458659a21424f8658c310e294518ad274196548c91a23144e8de1ba324689a307213c3286f0b24486491a20c28cbb0c52c41b25a8bf354294234d52042946e91e1b22c45f8dd2dc0bf2a4cb1622ec4b8c326ce50a517e26c6a8d10ca2644e88b15e112628468a528432c8714e16a136508cb146768568ed2e4c10c11a227c6a8c91322d45488f12e29c768d9172384c70c309d15e2fc50881384274bb0993145c8649ba26c598b5146668598339b23943b4728a912e648d50709822d87295e17e364610c931c32470906196354dd0e51523b4a30c11ca4d8768d91ba2cc8d0d91c2354768dd30c1da6c8bb2e43849d0cb1923845c8a71d43845789d1ca668658d91ba2cc4689f0be22c5b8c10b226c5c8e21aa32c6e8b312a1f43887b16e2bcb50649963846a8c11722d4539a2314730c114a18c4a86f11a1dc638751062e4598c51ba16a338d51a22fc458b119a2bc5d97a1ca1ca254490b617c2c43d09e28c3686b0af22c2a4751662ec4f8ad13215a2a42c86912a14c5b89913e2cc218248da1ac38867146668b914a0ee2c45786897e334648ed172608a706088b16e1bc538b90fa508649262a4398710d63343347b1766381843794211a598419921425f89f1a21463e8579322ec478ed14a4e8648bf32ce9)
(br 101
(k 9 33 0x22c284b514e1bc5488d2246386d05e2ec258730de11c478a31925e85094a1921f4ab0bf0a13246385b194324af0a73343046c9360de6885795a13a2ac638431b215c608a715a1ec3b8cd136628598570e6166528b50ca0de2fc1f9520f2558438d22b4234c106531422cbd30ce51ba2645c86083b99a3444a8dd0af1fc374630af2a4254ab0ad19a374d50d91d4304bd0bb1825f8668d923c304a50d91223145e89317e25487384182708c518626c6693e1123343949d14a3746288b1660e1334688931ca478338b50b517e2ac3f89b0fa7294e1563346c8a917629c5f8e12bc334b90c527c2e45086f13e3842646d0fe0ae19a4c9521ca4984696a639d21560d12343987d10e26c31cb53a43946f0e917c3a4af0d930c274bf19216a4487b0d92e44b8bd0d9354364a50b512e31c598b92846e8619c2264b70d91562e45f87d08a3246e8d11121bc3c89313e29c568c517a304668a3176354b10c11223a4628ad132182708508e11d4364579361b225c7097211a3847f0e52f42e4d50b928c5886c8e91a23545c8c51c22f4ab0c713649848887156364728729421dc5e8a3176314b507927c274578a508d3644d8b51423944f97e30ced)
(k 10 32 0x11a6089114a2642d86916a26c518ad1622e4668951523446e83844d86e9662444684d8cd3441647b0bd1bc244708c12845d9ca1c23743e8750c626cad0932d44c8a5192274b70e52ac1722b4e517a26cd50449c22cc5a8a1152264318a31561c2688c91aa374af0708b90b334426cd515a1925787b0dd28c629ca2ac668be1ca3442ecaf0d13742ecd51923584d85b9aa374669b2172176708c90ca1ac3d85319a28c4d824cc114a3343d8911a217c5085d11e1a44d8991622e4558d53146c8331ba3b8728a113a14c578690f615c5a8a519a3644f8931361a2558b91aa538224af16a2843a8a70bd11e2e4e513a1a22f8579620ea14e408b13642dc578c112a21c318b90b92d46e8e513a1263246c8cd0c6374d509b2b43345b8e51aa3646e9020ea3747094e5d86a8559b22c462865182528354cd13a364990f616a15c324e508d23c334d11ba2ac27c9d1c2294538d908919a40828c9b1ba29c750b51ca364608ce1ba0be5788f156294648a71a2364c50e51b2344528dd1c2324448a12dc4c86c8cd354b30d92a4e90af0e90e92242f99a3542bc749821ca318709461ca294d90d92cc3a4578b73244b8598c11461842dcaf0fa2146a86f1c26e85b8dd1ec5a8c51cc28c344e918a27c468b514e26c3146092e294152428d92b42146692237419a448c502f27c3346317611a4d8629921823e8609a20e128c748b51762d8609521124983046299a3448f09314e2d46893a294558e51b21822ec688c925c3646e8c5354af0d11ca3646688d0ab26c3649d0de1d4364a50ae2f44c8ad1263546e9061d22ec688750be374344708710861d45386f10e132428bd304324931422944e8ad0a109d324608bb10e1dc2d9b21a23046c9ca0e6374a30d11ba234628e52ac25c6c8cd354b70e909b142172749b20c92a4ad0d21c2298709462ec1827293e1ca4686c94e214304c50c10c12e42bce90b91923385e906364548749422ec6299a294364364cd15e2b4528ab3543a4648970a12b4dd2cced0c517a2dc6a8b10de12623c5886d0ee2344f8b519a28c5c8551522dc438c9142608708d50da1bc588c129c5588314a2744d85482e48930424cd51061c25d87096a17a5386093615e1aa5d8cd194334354e1192458598c112a224648af14a6e8608b717a324c5394688394dd1aa09315e274358ab3343b86f0851567287f16e2f4518a51aa628728dd29c2dc6d1762a4508548af0811662a42b9822dce11621262845d9a27485b8dd18a324558d115a2ec438b33643645782318a1565c8bb1a22343d8850da384548770dd1aa2ec598a91c2314a310e10a5885788518a2e4548ab14e1bc589d21d2214a10b113a13a668e52dc1446a88518a3a4518dd1622845d8e10f620cad14a7697e0d50d53145b82f4c52bc16e508c61b2598c90b319c354518bb05e0fc328b717219c408b30f2364a71a2708a50791aa19c4e8d11b25f87093e22c4d86a86c8dd29c438b506a194598b11422bc4186e9821825685b13e2dc4c8bf3a4354a90a90d52d45e8dd1d23445887d1422043c88b1762ac3b8a5172768324e91c23442d4b70c91943445b8de29c214538d93042349b0b916e11a6092614a3046892e16e2e4648d112e4e8708c11663b45c8e91561e4ad0b914e2945d97a16e304648ab334224384a316e25c5c84b97a14e4d8cd15a344c5394c305f8d119211a6185b93a16e378618d11ec2fca50b73542146e95a2ac3445e8589922aca13946c8b50d91522c45a8a716630c688588d92ac5f8618c12e4364428bf116274478832b4ed0ed0a111a598479621625489f18613a334488ab18a6a8768e52fc354668339b23a8558629aa4c86a8bf0a63647f08f1b2538618cd2ec2fcc10b32d42542344a8d524c5586b08b2c42849d1762b4c93a417a768b11723146488b1a23546c92e384c7))))))))))

set_option maxHeartbeats 0 in
theorem closed30 : ClosedState 31 238 (Nat.shiftLeft 1 30, Nat.shiftLeft 1 207) :=
(br 116
(br 118
(k 7 24 0x11225c418a10a12a46286989e1425a8658aa18a5789d17a28c204558c511a1d43789f136154518b514e142679822e49917e2e4478c317633c7088114629c3e8851822b4418af31c2bcd508b176648b71a20a107b2a43e85717a304af16e0ee21c9b1a61a6528750de15e4f8910b73245a86b0692ec5c8c53342345a8970ae2ac5883a93218e5c85a90629c2eca113a28c5e8cd04e99a5b8a91aa6c8b3)
(br 112
(k 6 26 0x19a528cb1a22b4971ba2844f89b106244458a316a214588314af10a18c4d86293e2944e8dd16a6084b97219a4a8c90bb2dc2a4870af1a26985794e36c3f8b3)
(br 110
(k 8 27 0x3ac284d91b6162608750d9204284bd16e22c678971921b26687f32c5e8c30d629c3948b0a71ae32c630d91f4304810ab2a4294a312e2e42c4bf0811d625c4d87d1ae274b70e5324364cd0e517e334cf0ac4a83785a8d932c558db1ae30c36c618d7304264cd0cd1ca6485e8831ae5c82d8a513227cbf07d17e334cf1142f4d50bd17e32c618a709e35c4a88919e36c6c8971223248f09a18635c508ab1922e46687f2b41ec358a1196274678c90cb3345c8c106b2a433c8b05b9d6628759b63c8b3)
(k 10 33 0xbb0c30d333c5d8619ca3ac5585084d99e38c9f14a568569161c434c22ce50e72ec30c6d1c619e2b45f8a11a4176698bf2442145793a23434cab0a115e14e7583b0962345d8569561ec2649131cd50c713a15a5d88b10a1b44b8911d635c32871136448728d31ae33c4186f14e234658c717e3a8a30509d632c3ace50a12b430c8d0ad09e3687291617e4486a946688528e52dc32c6185f99e2542086788f2844286194e20c6a83c95e0ee5186195a0a534c5f8a31ca4383943799e1143293607532c698d52ac0ea5f8d519e2dc990c338c344970bb39c6b9521c60bf31ccb0d314435ceb0d724433c8b0cb23c33c730cf1ae418a30d326c394d50d318e394810d319e3584295a1ca558658cf08d284528e515a28c9f0d517e204568c21aa739721a62ec658a915a21c4c87f07f16e7286889925c618e30e7196214538509a66385085098e34cd52d4d71a6134518c30c63545a86a8ae1aa408830c72e44d86a91610625c428af0d33545f8cb11235ccf0679962c831ccb1d616a6989b11e354950d32946885f8d516a35c5195217e3ac639ca18e11634c618ab214688d60e5284438c315622c6a8592b42bc409ce38cb10cb06914e2fc688d53ac394890a315e6943689d1ce224528b51ae4187291e1d6558b70a525cbd0e7162394152579c61c65e8619162fc5c85886f1ae14e5f879172194cf0e514e5282d8a116a15e378bd1064d83d9762ac30c39c2d89b0ee2444693e2945f8b109b33c3d8ab1766985388b13a1425f8cf11a26c328c30cf2b45e85e95614e7285f97638cd13042dc658c7046996578639620e518e4688515e438718b909a36869922196548718c72b42dc658c71742ac579ce11a608a506d15e39c718e527c38c2ac4f9ca3a8428af15230c108b512231c5b8bd0e239ca70a90af3947197e1c62dc758c316a244529461c62f4738b734429c31cab01a1e4738c315a2644e8bd0ea26c588a917e27c2a8a5172344719aa6283946391a33c54835096244284579321366886509b2ec1e4690a11322bcbf0738b726c468fa15e264738be1a6394638eb1761b4d50990bb354698e511217c398d113427826caf1ce2444c98a1ca5283445d8c72742ace51421a21dca509d2a42745495e13a17c2a8b913231c4f06d1522bc2a8651226288f32c156688659ca314274e70de31c2fc8f11234c678871463045d8d51063a826ce71b12dc3c8cb17e1525085b89a1ce2fc308ea1964684d95e15e5584d9a20de5197a38c1a2338c51c6244b5334598528519823ac6385d0c71b4588c318a354558388c314e3145e8cf2bc32c5789d19e3046a86b1563ac7d0950eb16a2a8d1172568728c71862b46791e16a668b30d12ec2f4738509762ac658c31aa19c628d114e2cc9b09b196244518b514a1967186b1a231431ca70e31ce4585a8cb12c3347b1661122043d8a5166314688d530c31cc12340d64e8cd1ce30c5a88b18a35c5e8e31a229c5996e6483c89b18e2c4234991521964e86f1ca2ac7387398a1ce31c348811ae0d4418a9132394a705f0d32ec628c7156204738b11fc18631cc51ae3ac4e8e70c73547288106a2245893e0be2945d8e71622245495a1ca1bc6086d1062645c8558c12ec6b97a0cb1766989714e1ec4086b97a1fc31cab0c72c47286993a1ca548d10c50d335c638d1176608e7124354738a91ca274a116608f34c2b8eb0ca1dc2a8c50f235c4e8a914229c5d8a31023945e85e936264598c71ce5b85b8a51aa1024d8bd0de1564e8a91061b45999a6c85481d4519d6428af0fa3246282fcc51926385494a3544b8558eb12e6c85789d1b25084b8eb18e1ec6795a13a2a45b97617a33c7182b19625c628851223545d91619e22c6b8c716220c629821b2354428cf1822a4588539422bc5b9a62ccdb))))
(br 118
(k 10 39 0x5b15223ccd1022143b8e50fe27c6b8c719e2242984b05b89f1ec1888d0e720416e6f94225c24cd708b15e538cf32448823c649aa5a83d97a3146e8a50bd18e1b43a8a50c62742d899116354b90d51522fc4f84b062194378770fe22c2f8511ae33c638e517a2246e8911be418638b92c431c728df2b46085685b8b90a7324679821423d8638f211e388971522c419c3c8bf1162b4df03898e2fc478c91fc304284df2bc4f8c538c1164f84f0961ac1a8d70a22643f8b1142224284c50df25c5e8cf0e731c6e89318609f2945e8c31022d46e88d18233c6395a192284568b50d62c46387f12622c618bd16c37caf17e394d30cd0d50c66086915a33c3f8b116a2145e8c30811122b45288f37c6e8c70c119e204478411261fce081b12e2345788b1621e42944b8b50be22cad0c337c639a60cf284588a93946b9360dd16e608a718e2646188516225c3f8639be20c7283e97e314678638bd1be374629c60e52c43d88b13620c5b8af35c6a9460bf1426f8c70c735c628cf1c61626986a9923742845e8751162bc678e70cf28c6a857972294264830f23946f982558324df12627c5b84b8d70d73946f8c714e1dc7195a1ca01f2b4d31be29c638e214a6286395633414a394628792846f8b70de2c4334e713e2b44088519e608bf1ba5d82bc53956144418dd13230c648b91622b44988511a2745f8a506a9462c4258dd1861a45d8ad31c2ec488af2846b87198a1465e85d9520c639c5e8610ea1a4508bb18638ccd0d51fc2dc5d8529322a46185308d1bc518930a52744488f0af2e4648c5394d10d51ce33c1b84d0f620c6e88918e2b45b8a509f304304850b51822dc750c73442c49109f19e304810b72f4548304d31ce2fcab0d315a1aa344278c70b6304368772dc558b113e39c549360c12845b8931ce26ca70d52e42fc4e86e98e39c5b8d528c29c4f89b13216c4b88f1261821e4b70772b41b4310e71ec5a85d0791842b47f1525d85b8e710e1362aca10a12fc408b51cc2ac5089f17228c3b8a90f66f81e48f17a244508a70da2e4688590f6669b215e2842bcb90f21cc4e825cb936421cbd0912d41d4cf09f1224d86c96e16a4985a8c73541e44988915e3144e8d916e264e5037972264508d91820ee354910b913c2945916e3e87298612210e638d339c1125c8728d3284608ce15e6885c85a9ce38c364cf17a34472868986354a308917213a6c8e51be1725a87b0732844f8d32fc2445086314618e718d91a21aa1f4b917a1b24c8930570f2204d30d327c3145d1865682885b9422fc738b50c51ca498d119e5d838cd318a2d42b4c711a18e7383e8c530438c639321ce4e85a9461be618d11aa1566c96216227c738c50c72e4398bb1862b44b88b19e2dcd732c2445282bc65142668668f61864182b8d5112558810cd1bc588ad0af19c3349312e19a2dc9b10a19a19c618509162bc5589937c30c7f05b9422ac3349718639cbb14e1525f8cf0b10bb304d30a335cdb1660c51b65189b156172608cf06c89235c6d95a2f45086697e1462e4c30bb1560ee11a6298230c498a117a6582ec651ca304288c314e28cb71ba2cce1)
(br 114
(k 10 35 0x2f45693228c28c8908730c378d708925c31c7912616e2f49d0e71ba419b614a3747509915e39c4e8a532c2244c99a27c30c630cb1b63743a8cd1945f8618971ba1b4388cb3142bc65956132196618d717639c5f92a0b714a658931ba36cb50993542dc4c85697a30c5f85f92e17a6e8b50bf15e2d4930cb17e5584f8b51ba629c614e16e2acbf13636c6585f91a14e6a86d93211a29cd70e71b65286295a0bd15a6b8659ce33cc30c31ae29c6a86e9322ac4d8a513e20c738c51cc2f4e31be06e264718711ba36c448e71563144196a608608bb089314678951aa1aa5f85287917e18e6a8a31b66586083d996318408db1962546a89317e5b8678529961cc3e8cd264264dd0890d528caf0a717e2ac6d8710c72bc4989d1ba719421b639c578b718a2ac26c6e9821dc304830a235417c3d8c11c62dc6a8a51362f4cb0c127c17c5b97e136304578cd1ba2b45199e0f220c4e88119614a5f8590c527c32c9b0812b42746f11a136678538e71b66098617e294718ab13e29c6d96a35ca90738d71365d8dd18a29c3f8c715e14214c228631022b45288b1aa35c6f9461ce548cd04d98235c6a8ad0c51b631ca70cd22c5d8df2ac374bf0db17a304629c6588738b710237c2f4c50c1374284bf0db17e45836c9b3342fc668df18a264710a31ba588b512e1824986d9aa1be17e6e8c713225c6d8b118a2d4e30a115e3342c4bf0b538c6e8c52ac1945a88713e1bc358891421e44e8c718a39c6d8dd2ec2ec3f8b535c2146b8e717a1064589b18e2fc5a9865c8374a318a39c658cf0df2ec3746593233433c719521ba33c738b911e17c2695e146374c108d31c2a44489d1c6538d50a31be32c2f8d516a38c7b0991be3042f89d0c22843e8a71aa2d4628bb27c22c1bccb16a2f45c8991be1121425f8310ce1bc5e89916a538a919a14e7192615229c578a118a14e398629ba3345c8c7116558658659be1025f89f15e1346387d17633427cc130cc905094620c2dcd50af1ce538538d51ac33c739521323245193e1ce4e8608e71723a86491a31429cb50a735c2e4254c915a27c5b87118a234538dd1425d85194a19e1326e82c9722c43f88b0be23c378a71522542c4c516a162468a50b135c33c9d26c284648af18e2742bcad0bb2245a9961322c4348891726685789f13a31c358cf0ea0866b86b972314c334418a4b8811423443786f8c51422d4bd0811f4224c90c92a44286d8c316a2fc5d8d70c315e31450932324b90bf1ae1dc4f8a325416e5c8bd1524d8688d72942dccd0bf1923444d8871ae36c930d71ce2845388712a1ec5e8890df2fc628db1522d46696223435c498a712e294518310ee26c4f88d1422d4568db19a324ab0a513627c6289911235c17c5f8652542ac5d0c52c46f849885234568cd17a60830ca31321dc4f8ab14e1866b8e71762f49d0589722dc2089b11a35c4a8610ea1523d8a509b1e437c5090610635c8705b27c29c990b72b42f4771a2274d53845986293a518571823544084d0e20d4448518921d47185c8e31aa4b8618c11aa3285c8c50ea26c718e618a2e4830b924c35c8f0e12b430cd10d110230cb70b91b62546b8c31b42e426cb72842e4b10b9374304ab0a73242d417cc31921365587907b2dc568d732c7385b8d51822c4658ab0b729c2a45f0c92847397e0a308668c3799620c508d1162374558db15a39ccf1666c8eb)
(br 112
(k 10 34 0xaf33c688731222eccb14a2fc7386597a2ac4289b14e2c41d44a88b1a612a688a119212a5c8588be35c2e45d8bf1ae468648bf1dc2845c95e15e2c46989b1b622c508d11924286587916236c698af29424c688951421dc528c914e3647397a6f85c98a1be3245f8871b23ac368c51b638c408491222144589d1a630c4b96a19e32c4386794e25c2385097a22c688950bd29434cb509b2e46186f8d335c274c51c63ac30c0766999e38c528bd1a23146d8d92bc7395a14e1143a87d12a2a4428d118628437ce714a1ec588b50d32f46d8c51b235c830cb1ae2f432cc515639c5889b14e20c5a8538ab14a344618350aa0c43ac671b62d44a88719235c7395a21439c2acbf1a21ce588738d226c2f45c8d112a1fc408691cc2e47591a1b62f4871ae14a3acb5192364df1746f99e2ec4987314a2d44d8c91ae2446d8d314214c3d8350b615e568678bb27c34ccb0d330c35c6f9b21923ac5a86318634c9d0df0bb35cd10b538c2b4c526418a758df1b218a5386c90239c29cbf0df162364a90db1ae1dc458750c22543c8e7274364e30b5344a304988912e6f8b90c50da2546f8bf16a30c4f8bb15a758758cf0d716a698bb38c2e47197a093079324df14a32c5f8d716a408e72dc19e498b90de32c4085d14a20c2f8c30ea2541f4628cb13e254558ad39c15e628cf1721844d91215a27c678aa13a2c45d89b0e220c27ca50ad2bc5c9ae1ce64806cd72d427cd309f18a1c6578a30fa2147587196a2a42d4b11565f84a97a1c633c6b8c317a39c3146b95e1265184f8bd2d42fc679725b8df3041b6578d91962fc2bc678bf24c2dc679760ad33c6c8bd1b6418a30a53445882bccf3141946f8991463144090e0bb2dceb07510237c8d07919e2fc910ad0c333c6589117e1b45d8c51cc294438d10ea3146093a0ee2fc338cf1b22c44894218615e6787b17e2846f8a517a28c758b729c15a338ab186244b50a10db32c538c51862dc1d48116a18637c9b07b1965f86597628c6892e38ccd0e319630c5a8d709328427c6791613e21c6b8e71a62949d0a91d4364678e31fc2a49b0f21be15a6c8e32e42646697e1261a6678cd2dc1425a87596e30c6686113a1a4738ab15a538498951b220c568a11ce2e46b8a52c41a4558711ce1e4568b916e30c718d92f439c6c8eb31420c5486f926689aa2cc32c5889f11218c368a90a90a933c7196e0679525b8b1132284458698a62c86d8e30fa26c328d519e1b4588e20cf34c970cb25434c508cb2b43348105b9a65e8698db2d433cd10b716a1e47589d14632c6290a2e45585b9823242c4e71ae2ccdd)
(br 110
(k 9 34 0x132438bf1062546289f1b62f4688659561c6508d7136698731ce2b4538338db15e34c688c519e264538b931c324558ad1c630c2b4af0d520c324c50af1a24c88f12239c3146594a0d6344638c52e4539be0a2192578871c61226185092e3146d89914e1be5589317e194418cf0b635c5e96209337c618e317e1be5886f8e318a3885f90a20c4d8c917a2ac5c8e73643647393a6f8e310623c338350ba2b44b89b18616c248630ee2dc4a8c914e33c5f8bd13a1ce6c84d8df31c38c7390a36c6a9461a22ac578e31161545e8bf1b62743145b9a63646b95213a39c0df27c2b15a28c4b8bf17a338850da22c698db2d40c70a32f4c315224c5b85f9a21465a869172738499aa34c4c89b18a37cc10890cb364588a90d920c30cd10d92043449d0cb2d430cc50bf21c678d30df122344618af196274990b12946d8e333436c538659261965088913621c5485496e069274618568b531c5f8d114e4f86d9460ea628b908515e2842b4db1462a4a509310636c4a8cd17230c5f8b51422a4629621022645189517e558398930d234c418ab07128c528ad0992e422ca908b2846297a0cb274569b2758b3)
(br 108
(k 9 28 0x4c8a718e36c4f8cd11e2cc678a117e16e2943d88316238c6b8cb1666f8668d511a362628b317a2c4678d115a2fceb1e4162718c91222fc678d71962cc4f8df30436c648b71c61825285996a17e5185f90233c354eb0e31d66b8608c91664a8758c52ec7d0a717e344518b11ae2f44a8431be31c528cf16a2cc648c130c1e4294e317e33c0f25b9d61ac4788113e32c6b8b50db30c68869182448cb2dc2786b08a1ae6f8a11a231c6a8c90ae16c4a8a314e30c5a8bd1663049b06684497a32c4a8d108e6f87193e324678eb1662d4518c12ac20c2dceb17a2343587310213e618a10722ec498871362fc6d8d51462d4598c12e43242dcbf0e22846d89f162354568ab0ae14c688cd136104438cb18633c5c84f89b0d636c7187d0f626446867996254648b11061626a8ab05b2b45e8d13ac5993a0bd19e29c5b8b515a20c6a8a518a7584e9c6154218ab1a22cc6b9520791622ac5f8b538c5387318635c2989b16633c688ad17a2e46f92e14a354598658d708e1d45996e204358a71a216e4486896214a5085b9922ac618cf1722f44d8ad1b6698e7)
(br 106
(k 9 28 0x38c2acb913e33c498c917e26c38c5098631419cdb1661621ae1f4468a1344498e318639c4d8db18a2cc8b37c2d8458a10f226c648d716e39c2d8970e633c658af244b937c8b14e36c2c899126126688810df23437cd7186156234e30df2f4648b31962dc4b8792ec4e85788d0d1284538ab13e2c4678d71be0b22ec1265d8d20c4548610f22045c9ce1ce37c6b8c31322acc90bb1c637c550c315629c4f8bf1ae24c6790a2cc4d9820df2e422c1dc9139c418db0c929c2545395e17632c5e926176678648738bb1c65c8691962dc6d8ea10a32c5e8af1b66284289317a26cc10a72c4618d38bd2fc599a60ce24c5e8910922dc1a86d13222c4e8c113632c6b89716621c2ecd31b65a8698a719e32c688650a221c4c8a116630c4f87316235c5d8b51b638cad0bb1962c45f8d719e30c5a89914a19e6f8b31b638ccd0a10e630c6788518a2cc4189912e638568a913e0c22a4bb0bb1f419c7316a3041ec991862cc0e24f8ad136284608bd1ce34c528b3274274598d322c32c738d716a2845286b16666826c8b1be2d45089912a34c5996210e0e6738930fa2cc698c716a1ce5b857986538458c30fe1c42c8251562f42ac950d22c435ca91922ccc50a504b24c5d88f1162d44c85d94e176548830c7176618b3344eb)
(br 104
(k 9 27 0x1822bc244d30b719e5a8c3166718698c31762cc578913144c8ab1362fc2d4bd19a2a4af2f4d70d72b434c7519215634ca70d7144324991461ae4d84a8d723412a55952284284378d32dc24c5790617a11c538e319e3249107196e5c80e64499238c5e8a715a2c4678cb2140ea5885597a2b4718b91b620c518b733419c4d8cf0a235cb506719a0ea6b87119236c3589114e2d45b97e126638c537c38c6488311a27c3c8af19a15c5d8411662fc558cb15234c9d0af18e3245a8a31562f46685113635c5f8a92942f46486d1722fc3e83a8bf1a62ac3e8e313e3243692a14e4886790623c33c9d0932a438c6094a30c37c2546d8c92bc6188311e1b45495a15a24cbb0930a32f43485d0fa16c5488b1222745686f0da23c528bf2d419ccd04712a508358a719e234528cd3142b46489514e1a45d89316a2243a8bf1be638b33ac13e5286b16a2243f87d19a2f44d8cf11a1362bc538a919231c558930831f4304a507d1fc5c8db28c1a6528c911215c408b906b1266086518e18e4d8cd1465b85e8c10fa2a4498a52742f44f8758d329c498d70b92fc35ca911a26c648cf1d42d4648db16e1724f8698be26c5184d8b73342748d19e6586086397e35c4d8c911a2f4c50c719a2e4578831162f4509622cce7)
(br 102
(k 8 29 0x2a4cb0d72c4304a716e1ec648589362e413a6592e09d31c678a9244304698891262e46489b16c32c608c919c1d4408890b93244d8b11ac2c45b8e611a32c638cf30c2346b87320c2ac30cbb2f4324609420b114e6084f96e2b46586598e35c8f03d9522744986598e33c6b89f28ce71b62fc528990b907716a36c4b89518e6584898a16e52839c6d8d318625cb11521ec4889311228ca113220c648508c91722c462887186164518912b42a4a70bd1965f8659ae156142498c310616244863093324538a317e1362ac990c935c2c47b154599be126162658bd073982538659422646484c8b72fc36c5e8bb0e65c85d95a18239c4984107929c2e8a115a32c2ec6796e0ee36c4f8991963784484d9b63887b154077204bb13e2e43e85b92a1bc6d8a127424c5d89d23c35c738cf14e2945898a19e618b33ac2b46b88910231c5c89f162314258690ee264658a117e2cc528bd1b6578e3)
(br 100
(k 9 32 0x5b8c11721c43e8a715219e698498c12d42dc850639825688b0b514a5185b9762ac31cbd38c6b86589f1ae14c4489313629c5f8af1462dc4898a264ad15e13c2689f0f228c4888b1762245b8448cf31436c750db2842dca90cf1765e86790218a5882f4ad29c6b86b8f60ca35c3a88d23c1cc478db2fc26c5e8b117e1bc4f8d31721121e4208bf12e36c22c7d0ea6282fcc5244314a9176528698bb1b62b43a8cb1ae314850a91262f44096a06724cc737c2fc5b8d31122ec38cd71862e44c8c518e4a8718ad16a1b66f89d13226c5485797a1c637cc70d715a2246388d1321d45196e13a36c2dce3162294bf06b12634c718a913616cc508f18e27c5f976758718b11822443049f0fa3ac2c46d95e07e29c7b03f1540fcb508f18e448639261342dc228c712e2bc7586d9a624423cb514a2887187718e36c2a87b0a20a44a88113e2e8539460a70fc5093618e2b44a8a714a0a4238de1a638c608eb16224ca90b709f09a1744086b14222cc115e28c4d8eb18e318608b118e0a4378a90c12bc5b8579022e4750c714e5f826cc711229c6d97a0ad34ccf18a738b3)
(k 10 35 0x9538c2f4558af2fc5b89b37c1c66594a29c5984597605f9be254498bb2e4598a70d231cd30558d31721dc418690a31565f88f12e2bc598a717631cbd1e4172718c715e34c5d8b30ce618598b915e67837c6597a5a82ecb72742cc1866f895132204e309a28c6585e96e14c37c658bb1642d87d11e2745a89b14e33cd70af1be30c4b8a713a6f8bb0c62343d84b0fa0ec2d8770ba184698c313623c538cf13e25c5189d18e6b8b316a56831c31ccb17e6f8658d217a3889d0f62b42fcab07195a23c5289f1361f4638cb35c31cb706713a2bc698c730c38ccf1940f216e658971262441a88b15e33c2a89d2f46989b14e2cc6b95205788f176254e30f62842c86909532c38c3c86d2fcdf0c328c37ca915a0ce6386513e1be5289d16a35c538b313633cb10658718792fc5a89712631c4d8a71662e4bd0bd33c4e8990ae17c5b8bb0fa35c698ea172274569b60cf18e2ec6d8b732c418b305d9a6718568db1520944188f0fa33c598d235c2cc548d70b538c6509712a2cc568c20b537c568fe10c2cc790e32842e46d8b326c16a698c715a35ca5036cdf1662b4cb18e5887195e29c2cca30b918e5f8638bb09e30c6b8db04a2cc3c8a715e2a46993a0a11122a4249a62c4328b51461121425c8b50c32c4df0d30d630c718f618e38c6d8d70a638831ca12ec34c5c88910236cb70b71a64e8a71665e85c8699c62c44e8a31662ec658c72142dc1be698c716638cbd0c70fc4d8710d3274428cb0df2c46b87d1d42a4588b927ce70458738de1423285910a18c35c9f09a10a5399e26c638a515a36c0ba6786f9c62645d8284e331c1d44c9b61be31c5a8231b6208930db26c31cad1a60f224411c8b1a6658518df19624c6d8a51bcbd0db1962b46b95205f2d4568cb27436c22ccf18e2dc558bb0679a62c82f4df1762dc5287f2342ec6f15e17a36ca711e27c3e89d17e224618c218617e7186519e04393233c950a61a4468e713e30ccb14e2942f46794620c32c930bf0bd28cdb0bf07932c4a8832a469839ccf13e36c9b06599e2a44f8af0f62f44c85114a38c6d8d327432c6d8df13e38cad08d1ce24c4c85a9462b4528bf35c37c638d713a1b45f8cf13e2a431cdb2ecb10ad0db39c528df0cf31c31c6988b38c33c6f8c71b437c738cf1c64a8ab07396234c2c4c71b62c86f8cf20c51837ccf1b629428ce71565e85e8df18636c6795219631cb504f9962dc6785b9b61cc36c6790a1c4528b515620c519ae19e32c618db1561e45689d1ae1d4bb2e4599d60bb0bd30c294c70f227c498b517e28c34c274a91866586395611229ca106b986399ce18627cb90e72bc468cf13218618c3a88f0520c4588a70d628c4386913a24c6d8c70e72e431ca119e2fc30c990a12b418e568db16e2f46791a0d628c568cf1b65a8618950b52fc5687914616e388b10e72a42b4b90951ec5d8aa12a2442547509e2c4678bb34ce31361ae28c4f86791a19e538811321f44987519634c34c6b9ce2b40992bcd70fa24c569b615a38ca508f14e5586585399e36c718ad1ae54822cd71964d8658b50d31ae4287914a2bc3d88d1262b42e8e71b6588588e714e5e86b8e71b64182d4cb1a62b46d986758b31be60831c5f8bb0e20da1764f8752e4304670fa16e4287f0ab28c5886996a718659522b4678531ae1c6274bd1862cc488af0cf0c31721524188915a2bcbd0f62ec3e8d716e1866d86d97e19e358529361725883398e2d4599be06732c2ecdf1522e45585f84f9962ec6b8df304152658bd16c37c638ad1fc5785c9862cce714e0d71c64988d0ca21428c1d4af10a0e25385b0ba678718d61c64385595a0ad35c698df2445487d0d715a234e70ab2846181be2b49335c7386f8ee29c698a918652833c519be38c4d89d14e5e8378c11ae38c618ad18e2e46f96216e1bc30cdf14e5d8b33acc5)))))))))))

set_option maxHeartbeats 0 in
theorem closed31 : ClosedState 32 238 (Nat.shiftLeft 1 31, Nat.shiftLeft 1 206) :=
(br 117
(br 115
(k 8 28 0xcb1762a4388c914a2bc6d8a71862ac5f8b70af28c6985783316e598678ea284b918a1bc4087118220c588a70a31a63045d8922ac618bf04904936cb30d119e35c588a71a636c518c31662bc3b0249aa304c90811b62ecb70c309d0ce15c178550de234b11723245a9961a22f45c8a516a314648590ae1c46085398632c558249661a6478bf16e0d12a4468851aa28c598d316e4f8220ce344cd6c40de4e8bd16a2e46285d99a25c248598bb19c2746319e1665788f1a215229cc10b32ac2ccc30d12fc27c679a617a6483e9b62f85d85d9ae33c6f86f94e17a4885395614e578bf0c128c618d31b61b6648f20cb27c62887136344578c31b60d65c8990b71cc678a30fe2cc89023ccb2c4678670f61be5e86b166344438bf16a34c304c90c928c2f4db16e1fc669161162fc6989d1622bc628d7196334ad08b0ce1a422cad12230c3d88515e23c698cb1522dcc7)
(k 10 31 0xc31be2bc4d8b909b3a433ccd0d11d24986f8fe324608328e919e2ac5083297230c568db0d12fc4486f9c63b8db2f4d30ce578cd09f19e55867952384384bf0e917e2bc5307737427c558bf37c33c6f0db1a62ac6791e19a15a578cf17e5185f8e91be588689b105624c578b11523647496616219c748e11a62b4c32142fc588599ba3846d8679be18234c8f1921be718618db19e578748dd1be3244786722c6c8478c317e6694a3b424c2046c8b32bc688770dd1c6668bd1a614a0d22bc508d128c5e85e9be2a4cf02cc8d172579923b4c50bd0ca27c324e907718a2f4df16623c6e86799a36c5883a97e3b4bb0e117a22c608e91b62943787f13a1a238caf0e91c2628588931923846d8e937c6986289b1a6384568d11be6e8ed21c32436cd30e2364708192519a66285f8dd23c3148d0ad22436ccd1721d237cc30df0bd3a4668e1142364cf0cf0612f4ab0c319e174558d311e2b4748b31ba18a708d92bc2b46f95219e1c2628cd1ba36c5f9761a63f8d10d31be344479c64b8628711a25e8c5162678870bd1626d87f0c115e36c689ba1d230ca90dd16c36c618fa1d24f8749560a92f4bb0e9244294499a615233c1986f13e3441585f0ca34c6c8bb2fc2e4e11c62742f45f8e91b627c588bb166374df1da53833caf1663b44e85d9421dc548d90d13746485084595e364298771da3a86c8c31a22ac508a90ee33cbf0cf0b929c718871b63b46e97a15a2fc648e31b230c7694a1be1be678731ba36c33c9d0ce3246c4d11b23b4850bf14e3b4d30a31c63b45d99a4c85987499e37c7087086911e21cc51c61864c86c8e32ec3a46091a18a24c428b318215c558911b21dc32899324324bf13e1b21e42fc851262e46d83b9c2668679a613629c4e85f9526e8ed2dc2f46c8e30d13243048f1322b42b49d0e122c38ca10d92e42dc930c914e0943287d0ae204568711063743d98a1ba314448a11c62944c8bf1466f82fc5f0673344f84f15624c388a51723644e99e15a2fc708991c621cc309313e7486e8cf1be38ca91da36cb50a51d237c2987b0ae26c22c32455897162568d32f42846511219e3a8a716e2141926f8e913623c6988524c4885e8e310a30c6f8931423a45b8cf19c2e4648e32bc2f4a91661623a4c50ad17a37c5b9ba17a374bb1c23b4c70631360de3b8bf15a25c6f8910a51f4314871762842b49916a132558628d916a2b45f8bb2040de1f46485f204b10ab1265385b9a614229cc10b119a1f46988d2cc2142d4d910e25c6487d1262bc328a11622cc5f8649a616a568df27c2b4314df12e34c4d8b531c29c3f8c1192204db1da6b8538c90863846186f11e14e4f86e8da18c374770e61923586e9262ec29ce30df1ba23c810dd2cc5486e98e25c5b83a8b714e6783c8671761cc6f85397e25c6789907514e128569522cc2b44b8b31be3285698e18c3783a8cf2e425c648bb3a418cd30b927427cc12f416e6c8bb0e228c3e8bd12e284588c11c6668638b71be334d706b0751063a48b0563346b8671822b46496a3b4cb0a90d3314498c30932ec1bc4984b98a578c116a1d2558498e929c176548c92dc3a4568ab176264328d70ce2bc65849942438568bb196418428af14224c658e10de1fc608a716a278618c515e37c224a718214e418ab16a2dc8b0a915a3747487b142384438d324432c508931563e85b8a91621dc5d8c11c2126274a70c71f40844e96a15a648539be4f85889f18e1945a8a710e0f2264bb13a37cbd0cb33431412e569961525b8b10ad1945e87d13220cd90e918632c418d71820924f8d30972dc2dcc902b334314bd1765984289115a374278830ea22c2987d0e9106508599121565a85997a16620c358c917a2bc930a7204609a23b4d5))
(br 115
(k 10 34 0x3a4558cb11e2b47682f8d52c43a46892e0cb274690b1314678679923742dc890ed17a618588c318a33c7689517a2e46488913c7199a19a274678ed15238c1b8e114a5188b17e1563743a85196e35466855942254588e90e935c2bc6b87b1467085894a1da5c89d0b11ae2a4c30af1d26285289d09f1ae1bc529522e422cc30ed28c4b8ab1ba1ac5a85712a344cb0d10ea5f86599219628c708b90c62dc284c31621424284788b2bc1743247d18a4b89d38cc10e30a33045f8cf1a21866485a8c10ed224af0e325c3446485f9c630c530c927c3046492215a3447b0ab1c40c2648d11c64d8e10c31c226c678e317c1bc648dd1cc24428cd11c2112718ab186334b70bf1c226cc50c116e4a86184596e304b10e30ab2a42a42a8c51c63989b08728c4e85588615a318b71c2658588c114233c3d89f0c31b4628718e2244688579522fc27c368710ba25c3d9961964a8cd1c24782e85a8da334578548b12743847d0e111627c3487b23c6186495a1c6384c50e12fc679d26399a38c6e8d51961cc5f8871d210a618718ea19a38c5e8951a438c610e927c304c51220c135c6691213e5c8658ab12e7086a8b72343a4658270d219c768dd1aa2fc9b0c11c22845c94613e30c6e8cb1da35462861136234790c11c232c308d711a37448952162678b50cb17e3346e8c31c21da5484f17a314c72ec0b62ec418e90cb28c3747913a2e46183b8259967184f8611466485d8e31962acd288b06e1ac748be18638c6890a17a2c4648d51a22ac973044d8cf29c1922dc588e90f6384618689122ec7182f98a10e658ed06d13a2ec3e8dd1a24b87685f33c3b4588cf2acc714e35c5e88317227cb302c4d11762244799a15e2f86d0cd2a46285716a2b47089d0bb32c32c791ba15e648669862945f8811c62cc9906709b22c3f87915e2dc6589d1a22a4374a31322e4418c536c2f4114259a20d66484a9ae17a598c30d11664285e8972646586094a2b432c2ccad0ad1825186f0b327c4a8c30a32bc639da1da2f4609521b635c6684b0d63a42e86513e2dc4b87910a294688be0f20ac328c11d21bc5a8cd07217c3883f8af1ac658ad14a5c8308ad23417a5b88511a21c548b31166a80acb31821a2324598be182768af1461fc3c89b1962b436cb918613e5294e12a2f4668c114235c064990e215c4d8b916632c5a97619210e528270ce2ac5489713622c378990f2254368369722d45d88d1662bc4f8d738c2d428c409921dc668d50e92bc2cc7190a25c15e648e919a3549b1760c62ccb90e927c23cbd33cd30678b33845f8a118a3a42ac338951223a43f87716e22c508a32ec33c668e916e4f85b8bf1d24d87498e1d24e8458710ad2cc318a30c22dc4d8bf30c2e45d88718e27c3a89b1ba22c668c50e66583f8cf12a1c4658bb1323a45087d10e27cd30c31aa334384c715e1aa4e88114e10e27ccb0b3314528e92c42b4528991422a4578b713e28c4a8911122fcdb37c37c6e8c517218a5786e91e33c648d105397a6d8448ad0e66386784f88f0f619c359a22f46d8a917e324b30bf0a9374558bb13e2cc6f85c9b617a4e8890e131c568cf0b7172274508a90fa304d128c37c7083f95a3145389d18e33c5f8ab192304c319a14e2dc5983c92e152458d88b723c2d4ab17e1566085987b1564a813ca721c11e548de11a12e4c95a15a2042cc9d11e3045588919e4882ccc918236c4e8ad28c1c45a89d1be2a4a505d14a638bb32ce5)
(br 113
(k 10 28 0x2e45a8dd1462cc528518bb35c35c628b717a4f8469921ae324a705794236c6b8c925c1425c8b724c28c648d72fc3a4458bb16e36c3298614a324618bf0a92f4478ad1461863f996728cf1365c8950a126c6588f0db2947287b1a23142f86d96e15e36cb50db28c5885b88f1da64836ca1126314748a911a2c49d04396e3a43e8b314e36c5489b11e1725786f1963449704b98a28c378b70c5394458b52fc1dc7297a1022d4254af1aa1dccf09d0851f4218b91d20fa59887136344508cb16223c5e8cf30c2ec5884698a1265f8af19e709820a130c438e518a2744d8d71462ec2fcdb0d72b42fc578b913622c618a31a22a44b89d27c2d44e8671ca4c85d8c31825b8bd0ad0e9214498a310e3045e83796e2fcc90c917a17c378b515e30c428b333c2b4ed1c26382bc2bcb90d52ec5f8d719210a2fcc30b927c3246193a3742d4ad0a92c4e517a3b46889919e26cab03789218a3c8519423742c4af0dd1fc6485099e1aa294ab0ed18a33c9f0af2346b86498e192354b708d34424c658810fe284184af2e431c6a91e1da12e2fc768bb314678b91aa2dc6898215e15e5b85b99613e384a115631c6b9520ce304304bf19231c31c7309516222c708960f66787695212a4787f04f16e4f8d51b435c518a50b3374628ed0c930435c8f0dd264254649aa18a2dc508cf27c850a310a29c3549315e294318b709a182478b91a22ac5d8c92d4729a615a29c708dd0e12f43a8728dd2c4314b30e114e374850e128c14e6e8e11fc34c9d09f15a638a90bf17a5b85b8ad1ba2ec6d96a16e3747091218e6885e8bf1ca32c1a89d1a22dc5a9561ba32c354b71c21465e87516616e4f85b9823446d8c726c2a46484b98a2d45e8408cb2dc2dcb116631c2dcc10c718a374930ad36c3147088d17a4f94a1322145f88f10e2cc6889313e25c4a85f9460fa3d85b8e21bc4487511a6b9b22ecd51523745a87d1362b43a8930d32cc5f85f8f22744f8b7162116374394b90ca26c2d4a117e2c4c30bf0dd2e4890e528c1864199e156294768931862a47289b19e6584b8bf31c354d70bf1862744585599628c568c71762d45b8b119e5e82c4bf18e32c4089f0d71c44a89d1aa6c85789f0c633c29cab0ad1f4258651aa28c2b4a10fe1dc254b50b51d44c8c71ae1725e9a23a4df)
(br 111
(k 10 32 0x6a8c516e0d524c6b8cd0ea2443b8648931ae2545894e1625f85f8750fe1dc418a72645485893e688628d125c24ccf06495a1165b8a912a35c2dca51621ac3d85f8d712a374528b129c35c6693e6c8688890f2244768cd16a2a45c8a513e2dca10bf0b929c6a86b91227c678548c917a3346b8b520c29ca10bf1723444f8cf1ec20c6b8a72dc2e4668af16e1ec5e8a9294344b138415e2f4b911215a6787518a0c9344a10bf2946e8648dd2c41726e8bf13e6c86c9ae2a43445c9c217e3846892e3b4669461920933246e8cd34428cbd0bf2946b8d909e14a324671da2d47098e16e1c2648b11aa22432471102284364638cf3745483a85894233c18caf152254488e11ae2fcd109719e294288891623745187b0ee2a46b8950fe08c4c8c717e628688e115233ccd0dd1aa5a8ed26c2b418c7097e33c5785f8af3b43b4530cf27c4087098e1162bc359aa1aa4d89d16a17e548a10730bf1943f8670d227c5682914e2846c85f8912f4d105c8a117e6a9ca1c215e15e708871525f89b1023b4489621422e45f8d11462c4cd0731b22c4dd0af16e28cd72ac1942889b1322a42fced19e2bc5885f98a136384c713e1526e8728c51ba5c84f9aa1ba508354671626685b9ae598394931aa3246b86b9421565b87298a3b45987f19e26c26c708b31aa33c35cab12a3b45c8b117e338558e10a61d44d8429a22b42887f12227c5b8b10d524c5e8c51da284314c922c2fc708b10d121c468750e126c538b71423142e4679921a2568559da1c26b95e08b3245c8a31ae3847698e374bb0ad18a3346e8598de28c5b8c70bb18e374728910e26484888b1ca1e4398cf15e264690af1664b85d8c50f23947b0d52ac2b4598bb1562147f0912fc13a768c51ba5886a8c517e5e8598d518a35c558bf16e334a90771921aa2acbf1ae2f4678c53642141445f83b18e5e8c91b23546285597627c7685d8b3284679726185e8a512e2043687d10e1723d8af0af2ac538710ab18a30c5b8dd1ca5083c8539723247290a0c22544b8830e23182ac9927c284538c91da4d86e85198a18c4089f1ca2f46a8a716e498628b90bd324418dd0f617a5985c95e2dc6b0a716e324598bf1762847286a92627c6e92212e0de5986a90e27c5588d16e30cb108104a97a5c8b113e29c418dd3442ec4587133c2bc2143795a1dc3d8d10d11265083d8d635c4382b96e0f63e8bb384d306786c98e20c268e512215c4095a21c5f8b116e1b24e8409523b4518b30a51c2344538cf12a21c4f86799a1b47687f12210233cd30229a6598a91ca4284297614a558c306a9862fc698d11c219e2fc628bb3242b4950c91c234ccd06798a3c8e518e17e2cc4394e498204cf1a234c5f8bb16630c4a8e51563647695e1aa3346988113a21c538a91562545b82749b186628558b328c5d85d912509b612e2349d0f220c458571121946b95e2d424ced0fe204548b30af384224bb0ed25424c598c5089344bd0732fc15e508c517e324698b32c42cc5e8c508e1cc348af0f22c45a85717e6185987333438427cc91da16c6c89502b99235c418973142c49d0952f4728b517e5284a84a8a32f44f8a11c20b22f4c90e12cc5a8709a22ec6697212a19c538bf19a2a44b8b514a3b4334910ed14e4f8539ae14a598c31b616a348529ca5583c8499922ec408db166364548ab186384cf0cf162314258831423441449b0c52241cc6c902156498539ae0b228c6490e07d142294b1234334b31a66e85f8bd1ae3846d89d0870fe2f4449562d46e98e658e9)
(br 109
(k 9 31 0x6b9425f9d21da4887091e32c1a470956112518448fe1c2588458c51da384770a3152254558af0961241b8e1104418608ed17e204790c71da20c3c8af2743b49f15a1da214d50c72dc4d8d10e91c2648578cb1c24b8748748fe2441989709228c4e8af1623545488915a26c688e11da498c30418ce2843c89b08517a5b8cb1262bc5585b8ab1961a4e10a3374142768af146314558dd1264e89f18e196314608dd0662cc588d513a35c4f8d125c6785787099e3744787918e2744f8d52b4284b9192668768bf16619c618499ae2ac5c8bd19221c4b8dd0bd1da324e910231c6a8c52ec4c8192568dd1422f45289b18a748ed10e20c5b8d529c3b4588b31c20d26e8790c525c5387098e1ba31ca90a912a3d86792219a558768e91d910e4289f1562e8608fa1d24083a4ed1ba4784a96e1662fc5b8dd1c25e8c90bd1c24c8499aa1d2254b91a2698708c519a3244b8d318626c5c8bb1822dc4e86584f97234ce91a22fcd90bd14e2c4598c50ee2e46b8e105b15c29c6b9061ba3047f0831c26186e8d72ec294708dd1221144e90e08330cb70419ae29c9f08915a3844c8c111e4b8668609ae374588710922ec418cf1162dc628e61ba4084b8d719a2a44e99614e3745c8e119e2ec5b8d72ac1cc6b8873542ec608c51721a4178d916e354214ad0c317c30c6b996132678f20d71fc32c9914e3147087096e19a27cb907f14e2dcd5284e5)
(br 107
(k 9 29 0x122768dd11a224278a510e25c708af02f9862ec7088d15627ce518e1a64e8bb3945789f11a2d4628c91ba2ac2bce112e248488b51dc31ca117e18e394558af1e43b49b0ea334ad0fe20c2e4214b50de186538b1083144348bf1922f45d8dd166334688a113634c628af13a6083b47286e9c215e608609061865f85399e1da5a8608b22b45f05f31427c6105f2ac3b47288318a304309a613c4d8810fe03139427ce116225c6e84298e186384730e1204394bf0c312c364b50c3164364b313633c490e1284364c90c5334a30a319e2bc698ed2dc1c21325d8ab13a0f65a89f0fa1fce518a2dc6e8c31922ccd50ed0d516a728c30e633c5989f08d0fe33c638dd13e26cd91621b23946e8a71425d8b70629322c43f8b916e698728cf1c227c698dd1362c45798216a16a728cf1822dcbd0d9324264cd32c2c430cc71da122598591062ac2c4cb08d1dc3048105b3444983a8688be2cc5388f36431c31ced2743646389d16a2bc5189e1424d827cc11fc3643647916a5b83045888f17c6389310e2e45585509e26c3f88d12a2dcd30d905f34c5a89b19e1fc6892e18626c468930fe304658b72f4e9)
(br 105
(k 9 31 0x6a86a95a2545b85d99a1522b46a8951b24284d96a10217e284cf12a2a45a8ab0f6364a504d1aa68c4f88b1b22ec73c4295a19e3b8ab0bf31ca73a4304548bb0770a524c508af16e22ccf0334ad33c458fe1163e85692a13e6c84f8cf12a15233c528990fe204d512e30c518bb29c27c204bf2f4e111e419427488105e1bc23cc71b11f43a4670e915c254770ba33c428ab1221d25382a4c71565184a97a12423c6687d1cc10e508ab1621425386109f2a43f84709f334638a3176234c108506914a6789514e31c5e95a18e0f6568a50da4c9da1821a46a84f8b12145d8a90492bc294a10e930c4c8d918e33c5e8c912e6287084884d95a304ed1421aa678518e118e3c8384a31aa3b87f1861c25b87099a314dd0bd0a51ba2485f1421646288519a1ac2b45089110e28c608c50a52a4538c715e7683b4491423244d89112e354588772642f4b71565982843e8c73b4478a30de3045d87b0b22a47087499a14a598dd0c71c25685b92e1ba3b4bd0ed1663a4c50488b514a1744c86b3b4508bf1c23745485499a25c478e2354649961d22ac608bd07b3846e8b318e364649a21aa0ee2549b1422d4628bf14a21c518cb1562dc638cd0fe3244c8c317a344578b31ba5c8e5)
(br 103
(k 9 29 0xed17e768cb11623cd910a274548bb1a21ec598691ba1044b81a4dd3945886c8d516e1760ca4f8b11926085496629c0ea338ab11e2c4ad1a2284e106e9ca3b4a301d4770b32145088915a2c4e51263845394a1962642ece11822e4478a5162284538d51ba3b4c30e51a211a648a914a1ca588890dd2cc4e87917229c608e11b2578528d50629262dc4787b0f222c5088d10a7089715e1d4518ad13a2cc688dd26c35430ced1922e46c8971c2638578dd156254508b51763145f8630ee1ca5b87299615e6a8930a52b4288710bb1ba768648d925c354e11721b2538294569ca6189b20c2d46e88d17e32c4b88b1762c4688d52f42a4618730fe20c5b8c90ce274578a11661521dc3d8930be5682bcad17e4c8558b119231c3685f0e620c5687b1e4214750e117e6a85093e17e348590e1374384d91722d45e8a3334394458b717e12e528bb19230c288a705f0bd30c5798212e5c8588c31926385d8508bf2946485c98e2b47292617e3246e8b117229c4f8af32c2344e8dd12a3545988f15a1d4658b726c22c5b8c31263b43889b17229c8303246f0c24d8a110a1a43389f334e9)
(br 101
(k 9 37 0x2dc548af0b620c6c8488c623c3d8bb0d9254334d10f216a344c90bf1a23b8548b722c2dc364af1923f832946182354324ab16e3645494e1421925594a17e448344b72cc2cc688e214a24cad07b1a24c84e98a19a1ec5785f16e1224b8770b329c274a506310c1cc6f0a6089124578a32ac334c10cd15c2dc438773145f9860a71222a4208bf30c5b8548fa2046a86195a1926297a728dd17227c1a2668d91921fc3649f0fa1346e88f17e19a5e85e8f20d125cbb09521c1e45d96e29ce108d09d2d4708c31521443347294a2244088f0b719a23c6f08f3742d4b90cd1ca23cc50dd18a3945488f1c25386c8458b7394448c5126374478a71a23e82943c96e3149f06714a3146e83396a2345c8c31ec314668d91761ec5986c93e254708729025784684793e19a728c3172314538dd2f42ac224a91a229c4b88f1722bc438bb13e5f9d216e3342dcd51a23645c8a513228c608bd1c23743a4b531c27c538af17e314218d11862dc6e86914a304568a318e3549b0d91ba3145e8a31823345d8d52c4142728d90d928c304530729422c8608e51fc3646f18e24c3848b0ee2b4284b90b9274384bb0b91424d8bd0910951061fcd90c11b27282bce53543649f0d91c2244378b9136278729462f4ab0d92c43643388b1ca5f84a8ab12218c728e918e2f46296a0a53945a8a116226c4f88f30ced)
(k 10 32 0x449c2728ad16a12e3046698a19a6887f152374439ba1bc398b10d2284344b90fa1c25e89512226c3146893e1a26689d0e12d4648a52dc1ca304bb1ba12e394b30e13345286e9922982dc5c8cd2ec648ad1ba1ca6895e176176578ad142384d50c907525c7b0870c52ec568d10d626c6687b1ba23cd9045972384668d90f62745289b1663246e9560e2384394b50de1f44d86519a1c2608d90c111e274598990be1a43e89b0ae2e4528b113e354c50f60cc6e8ee1ca2b44f85d9aa3746887b0dd2ac578a529c21c234688c53343349714e244568538d1394394a50cd354334559b21aa2d4728710fe374244af15a19a7086a8e50e23745c89513c3846e9121c21366a8dd18c3845c93e097394a70dd1aa6c86c8dd1aa409761923846e8f21ba1661bccd2843e82945e9723742944699a244374bb0bb324588669a20d133452891162448468b1112324529661ba3346b1421721ba728c91d425c5d9c25b815c468bb2dc728dd1a22bc4d8c1162314a93a410e314c109e2546a8770d5122558608dd28c1c2324b3152264508d511a1dc519ca1564983b8d506e2e4588c917a4e84a8c91ba3445888d11218c3e84f10a3146a877154374790d9142334384911ba324304488dd12a5d8770f23f8274d52942cc6088719c3a44982b1a2394518c51b2354588790ee374648ab1bc3946696a1b2112708dd1a22e4588d5126538748dd1aa27c498b50e1364728a319a458668708dd3046a8a30d5234418b10c12ac5287714e2d43c93619a1663846e8d10a32f4c10cd394324384852442f47095219a2f4830e1294334599b20f2274608731a228c468a708a1d42f8dd224324669aa122394a10c908f1822ec518d13647088d1aa254729565b82e474870942668950e51922a4408a114a628ab1ba3641522e4a11921b4278b7132244608a7156394408931b26a84a8dd16e6fc468a12ec1fc2845912629c3c8811ca3544c8709721f42749512228c558479ba364650c11d228c4a8dd1562d4408a713e3946c91216a384338b70cd3246a8b9102374538d926c2ec648e1156364d12bc324508a91ca569da0a31761266a8831661c24d8871562d450982324318254e1334548bd1a2294374548ab11a294568bd1aa18c5b82a449845314688ab1763545c99a2c4e9073192384518a914a2cc334bb1162b43787d1622aced0c129c0a213e6a8b70ca1cc4187115a102598bb0992aced0752c46089111e25cd90c90ab29c3d8a30a722c5d87119a1aa27c12440956324234a30a325c538cd15e7086a90608f234459660d5324ed0e916227c768e12a4126608b10a629c708bd1da284378d52dc1c24086f11e3246e8cd31424cb50c10c52dc6a86e96229c5a88f364e52fc0a71a26083a96e1924385b8d21a25d86895a314344648c517e308568b91921e4990c918a3d9ca2c44d88f1aa0d52d427cc10c113e5b8609221562e4a30e519a5684b89f2bc08d304e515e2b4b30cd1ca3245186c9562bc5c8d619a689c20e513e5e8830d9354708c91622bc628b30fe09f364b704516e17c708c9106478bf15a74822c3f89b1922fc539b22cc348831322b4668d113a24cdd0cd2843345985e9ca224548b514a35410e24c6886f1762bccd2846e8ab172769861161cc5086696a27c3d8b1132156548871462ec284b70cd2e4254b30fa0a1224518cd10e2444c8b113a1fc498b930c3a4bf1823446e8c514a1aa1a228c748870e91c4598c13243a47f0fa2dc2ccdd0dd16e29464859986558c50c91821948f0e90c62ec5c8730ea2545997e7285d97a0ce6c85686899a244334b50dd2ec2ec6a8ad19a2d4990d11b22ec950b32943348f0a52dc388c10b52f4294b10af1aa2c4748e50e22f46c956768518d515a2dc4f8a118a4d8458cd13a3746092e384c7))))))))))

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

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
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
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hr hb hs h3 h16
  have h1 : 28 ≤ p := hlo
  have h2 : p ≤ 32 := hhi
  have hc : p = 27 + 1 ∨ p = 28 + 1 ∨ p = 29 + 1 ∨ p = 30 + 1 ∨ p = 31 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed27 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed28 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed29 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed30 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed31 (redAt hr) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3.result
