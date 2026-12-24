import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H1.R1.H3`: the innermost unequal reflection pair
is p in [28, 32]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H3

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
theorem closedAll :
    ClosedState 28 238 (Nat.shiftLeft 1 27, Nat.shiftLeft 1 210) ∧
    ClosedState 29 238 (Nat.shiftLeft 1 28, Nat.shiftLeft 1 209) ∧
    ClosedState 30 238 (Nat.shiftLeft 1 29, Nat.shiftLeft 1 208) ∧
    ClosedState 31 238 (Nat.shiftLeft 1 30, Nat.shiftLeft 1 207) ∧
    ClosedState 32 238 (Nat.shiftLeft 1 31, Nat.shiftLeft 1 206) :=
  ⟨(br 117
(br 93
(k 7 25 0xc25788d186264568a51c22243689b19e2cc5f8e314235c738558d118a27c6788915a2845f8db14a1126b86a9ce1ae39c7493215a6187396e324670ad08919c508e917e23c6686d1ce658a90491ce33c308cd0da3a4549723b46e8b1)
(br 88
(k 1 0 0x0)
(br 116
(k 8 25 0x5b942214498cb0cd13e1b4548d511a1f456881364364b50c316e354568b51823348b15e1ba35c468b717224cdb0cb19a2dc618991820a51b4a70851422dc8d1461ae32c890c32bc2d49717e36cb30cd16e23c6d99211614e5785d16a1e41fccb12e27c6c8cd192354bd0a10a1354658af1b624c5b98e166234408a30f61065e89b0593543747d10e2d4328ad1861ba528a91a631cc50d50ee27c538d30a52fc2fc4d1926886b85e91a0a5124850da33426c9d0bd0ec508650a52243f83188d14c2f45f8d11a4334870a7142408228d724c2e49911e1265b82a8f617a658c71862bccf)
(br 109
(k 7 25 0xa5126608b90af27c5f89d0a134c254b30649823e8ab1da30c538811361262cc6e84b1061e4374a71ce234678a111e27c558d71863b4a303e97a294648c30e60b41789d156142738dd19a2fc7695a1ae166608dd186324568ed1b24c8568d119e30c598cd1464b85e98e1922f45c8bf1ae2ac5995215a15e5c89917e3b44d88114e39c598c72dc18e1f4c917e3b4df)
(br 107
(k 7 27 0x6c8d51ce2ac4984692a0fc314a5132126408558722144b86497e1b2538609361264e8890952e4324518bf1aa3b8629a609513a5b8df15e2fc3e8a115a718224c115e1f4498699921244b8631361725a8e319628c6c8a115a4f86a8c916a1ec538a51726386a8b50b5274468a70b7334638e314a34c609661b22245c8579821e43485793e1ce304a304d9825286c97e25c2d4cb0fa678ed)
(br 100
(k 7 23 0x4e89b15a05e598334438e11062642f9664a84a86d13425c228c21ce3588f17237c5e8ed0d91ce184768df11e6285b8bf1ce1d4628ed2a43b4314bd34c17a1b43786717e2d4598a913e738af31c3342ccb71062b4628af1ce354196458b72a417cdf0b931c930359ce3144a8d50932b417cdf13e1b4558c708b22437c750af1a45f8ed3443b42dc9d196156568568c51565485b94616e6087d0ed2fce3)
(br 86
(k 7 25 0x32c638e71363543e88515e1e46f97a264448b50bd2fc354ab0af27413a6a83f97a2d4558df15231cd10611a62146f87f1ce2645f89b16a274b709d38427ccd0cd0a92dc5f87d1262f4528e73642f410224cbd2bc558e718e2a45a88f08f30c354b70c3384668d93142bc20c284c70ca5e8bf1be2745a8b71c21a24c85b91e18e4486f8b724c5587098a718ed)
(br 79
(k 7 23 0xcb1e4398dd1861726f87d11e1be558d90b910a518618bd38440828cbd1be6085e8509ba1f46c8e72cc374658df2dc344c70cb1c633c37cc11c22ac304b30c134c304810bd14217ce70e12dc32cd925412a658659ba3446f8d91c22a4870518df3446e89716e31c3d8e1186364b50c116e16e6e8ab186186688b50f633c4b87d1c66683c8a91023646886597a34c3e8a118e19a448e11c65f8ed)
(br 102
(k 6 18 0x1720ed2dc7394e20c4688f16a3544b8a10951b23446a8972ac5287698608a29c628d11da2f42f8931ba25cb30d91662e45089b17a25c369960d52cc6788d17a1644185098617a5f85e9722643a8d11da4e8e3)
(br 95
(k 7 16 0x10e2c8d10b530c6e8ed1be16a7386f98e1ce196678d11ba5e8b70dd0dd2f4688e71823845b8ed1d431c6f8e32942d46f8bd06e8f25186e9561b24486e9a617a708ed0d92142f46c8dd1ce6586f98e3046706907193a13ccf079344558dd08131c374688b525c33c519161165b8689661a24483c9b23b44b)
(br 65
(k 7 18 0x1ce1ce6286f9c63442f4598d1354274c318e0f2708d90c329c37cb50e123c32c618a31aa6e85e8af11e1266e8c71a229c718df0c12d42f4d906e8cb1d49d21c1c2578c31ba01c5a87309528c638e311a5c86c8dd18e2544689d2640f2688a318a38c538d918e558ed)
(k 8 24 0x678b915619e5b83b98a2f4638e71323b424c658ab2bc698d509a0d22e4218d31321343f8c711a2243e8d51563b4590df1aa3846e8a116e31432c538d12d46b05799637c38cb71da4386a94a18e14e6a8ed0a22642f8ab1a62d4628b72cc608628d914e12a2146c8410c6678679a22643448d0d325c6e81dc4b98a708164bd2e437467996166528ab0bd1667386e8cf30c33c628af23c1e4628891c230c5a9be3b46a94615e0ee6e8ab1c62045b8a71da35431c32cb71ba1fc3147113a19424c77132344558ed1b21da718628ed18c3146094a4a8558b518e26c7087f1962dcdf0d11be354548bd18e10c1f8c30aa3144289b39c29c718c716e26c5a8d513a1aa5483c8891c66f85b9b21aa688719561a229c449861a629c528cb18e478ed21c75))))))))))))
(br 115
(br 114
(k 8 21 0xe1146152618508bd36c31c910e12cc2cc7091614a1be5e8a71c2374508b513e2fc810e10911c26f8871265c82e4df09d314488891ba4c85999e146688cd0429b6284708b5132334264d10f629cb703a8a119e29c70946648518a11be2dc2849f0a215a4986496a264264c510e14a384b90e1254324cd0a7344c109316e2ac4487517e1c41d4a90a916a598c509926c2ccc905f33c31c679161162a45681f28c3045989d0d6538629760ea1b44581f16a5285690e658b1)
(br 88
(k 1 0 0x0)
(br 111
(k 8 28 0x1b6384598bd07b30c5b8519721c24f84e8a920c6784a8ad22436c991d22ac3f86183e8c336c5685d05a234518a717a3745a8b91c21b62cccb0bd224558cf13e3a4638f20bf2cc5b8a11223845586313622424c468890fe254cb05f33c2dc9f15a21c2a44c8b736c748ce1c213a4186b0fa1fc678a715a36c518911d22ac970e909b17c5b09519e2fc558c31363a45b8db2bc254518d5156294418871361f44c89314e2b4748cb13e698418d31aa2f4cd)
(br 105
(k 8 23 0x35c2a4ed14208b31cc90ed1924d85592a1d25b85d93219e398a50a914e3243b86f0f233c409aa142254b31b61b619e1e4811921444a89f1122dc668bb1aa1b6548a50e635cbd0bb08133c518b316e1ec2a4db04d9aa5e8cb14a5c85488114a254438ab18e2bc599a20d51e45785f1260fa6885c9d2166558a10d5324768cb04497a5685e94a33c9109538c2b45d8ed15621c68825db127c2b4a30bd1da638528811aa4985299618e648499320a5102769c6608518bd1a232c498c715a2cc4f8568c914a27c498b933c27c768e316633c5e97636cb5)
(br 109
(k 5 19 0x13a37431cbd1aa25c4a87d13629c5b8d11922344c8b90f22145087f)
(br 89
(k 6 24 0x11a748e112a324548549963b43e84e9ba13c3a4af1ae2643a4e30e91a22844c8a91462bc971861e4428b91aa27c5e8a7)
(br 99
(k 7 26 0x1c60ed38c1090e30c2bc519922fc5a86094a0cd32417cc11c62fc5a8dd28438c9f06b04728c5a8a1244284950578c32b44a89b1ec324730c10fa688528c32ac2846499e1826283a8b71463343387d10e314558c31ba33c9303b1a22ac3d95217e4682fcb5136182274519a220c718c51521521b46e89510627c4491a2dccb0e318a16a658a9156284568548c52fc2347d19e30ce91c21163a4668a918a3843e8c3086374bb)
(br 96
(k 8 22 0x2749f0ae1c43e8dd1aa24c27ce112a3345b81447f1ba1465f8cd0da1265b87d0b52740ea499966883e86897e3746a8a119a5585b89317e35c5a87710e28c9907f1322b4498cb0ad3742f4cd30c29c6a8d72bc1d2458d71a20c4558d5142196668b93140fa4a85397a30c5a8af1322fcc905295e324254c31322845a8970fa2f418cb70c3274629c619613e2b4a30cb38c5a8a517a2841e451956324ed09519a32c708b917e1f41f4c505e08e18c618c5264334ab1da38c3b46b8e318a21c5c8cb1c2428709463621126b942374bb)
(k 8 28 0x4c86887332c648ed09715e538568e933c17cbd1aa18a2d43a8771ba2b4678a92046b8e33345f86494210a344368bf16e3b4718a71121e45495619a13a688ed17a25c548790aa384718cf17e48819a254718cf004af0e319e338070320af3a45b8cb15a1dc5f8c21e45a86893e19a628c30cd2145e8970e6274548a516c1a2658af15a33c548bd1863b4628891422e4718c91c22fc7f030ccd32c5b8d714e14c528cf17e38c2d8911561e45789e0cd2bc768e31ba2d45f8a90ee2f4508672ec458a3)))))))))
(br 113
(br 111
(k 7 32 0x1222d42eca11562942bcdd11235c374d30c321c3e87696e1862ac5a8dd12235c850e527c374cb0d525c374cf15a1865f817c6b08e1843a8691062241d88507e2944a87b1962ec478a310e2bc5486515a2dc6797a31c32c618b70f627c538811762cc354dd13215e32c4f8872ac5a9721221126b8951ba25c509b212626c4a8af0f615e5c87513231c658bd344748b1)
(br 108
(k 7 22 0x2a4ad17a1f43c8a11022cc4782d48f14e1b6648c71960da5e93615a528e10a127c27c5b8b514224c239a63443245b8bd35c35c35cc914a16e6988912629c508cb1a22d4830a31aa2dc6b8d114e23c5a92e15a244528e112e2ccab0c516e31c278830b73946b85b8ad2f44087515615a538db12e2d4bf0bf15a2d422ca30a32a42d4a70c524c4b87d1026e8b1)
(br 105
(k 6 23 0x10e508811ba244448d515e1ba5c86e97e17e538629063447086096a08f2fc579261ba142628d10e633c5393e1262bcb70930ba3746289f1da4a8344cb14e3042f87f0b32bc548b91c2354a50af35c588e5)
(br 85
(k 6 27 0x6e8bf176164214b914a2dc538649121922dc9d0a724c5689116615e618d73942944e8c507e324568a726c2b4b51c23442f8b11da26467897)
(k 8 24 0x648c515e13a294c30a529c3e8b91ba0f25b8628c315e2ec6e8cb20c374ad0cb1463544d8a515e36c618dd22c3746288113621c5791e13617a5b8a71b65a85a9661222d42dcdd192274408a10a131412c9f0c52ecbf0b91462b4d7162728cf12e18a30c6a8ed09b33c5986786a9363147686d1164386196e1a4394b90a11aa2145c95e14230cbb0a513629c6189d17232c688e919e4b85a8af2b4196498cf1b65f829ccf15a2f45d8b714622c5f8e509317a5a8c33242945e8d515e2fc568cf3845898218a17e1cc2f94a2743e8af1362a4768c30bf1725e85e8af1b613c3587115226cad0cb0cb294650bd09b314448811522445f8a715e30c6b8e90c51522f4ad2842bc5e96e15e30ccf0a916e304284ad14e14e728bf324394629661722fc6b8491662dc6188b0bd244768972ec688368e91422f42788114a3b45f8cf15a2ec6d96a384c7)))))
(br 111
(br 116
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 105
(k 7 24 0xe517a0a32f46889b1563947b0c930c568558c62645b8dd0bd15a3444a8cd1463745b8e52242f4768c91a2264728860c6374c50a529c5f8db0b713e3145788f0d62ac6d8991ba394b30db0bd2cc3784110e26c558e50a2374618c533c344598529962bc7297217e192578bd3542bc6a8ab1722944f8ad1ae17a708b71ba29c6485b99e2cc2bc648a71662b46b8ab10e2fc528950a122433cdd0a72e45b89234497)
(br 87
(k 8 24 0x17e1a2648ed1423145b8c317a1da4084d8961c46c8689721363648d071374528408c31b2284b30ab09f3246e8d91da0be5c8a71a2092679960be2fc5c8d709d6a43a8a116e33c569c21a23640f4b90e22042fcc31ae37435c4e8d92ac1e4a109f2cc5286883d3846a94615230c538e119e3445b86897e19630ced17a35c35cb31ca28c5b04713e15c2987705616c344cf0ca28c33ce110217c598ab14a364728c312a2dc769b605e8be2dce10e23146189914236c7684988919e6483a9aa0d51561dc5f2fc3544a972374bb)
(br 93
(k 7 19 0x294708c91aa33c558c31b615617a708c919619235ca10a5204284b30ab30c384cf0d71f42f4d512a36c670bd1ca144478771aa15c6589f0ea1244889921c394bf02f9ca5c8648a115630c448bf0429c22844d8a51862cc6d9ca0b5394318fa1c2284618c918e294690509ca65872972218dd)
(br 75
(k 6 22 0xf636c2dc5393615c769922e47085b99e134314710e135436ca509b1c2568ab0cb156384890b31c2408709ae1924c93a1866e8d1)
(br 33
(k 8 24 0xd5186192348711060824d8dd049992668549561862ac8f09933c468618961f45283b97e1862ac508d719a0ccb30498f20fc288830b61ec4d84b0792fc2e88d0ee2ac2241e47319a2342587705a1c43587d0d22fc374ab19c679b210630c20c4916e2d4678cd1925c86c8a1186324768a31724f86189d1da142628bd19a2d46484785f2e426c2f8b6172418528ab2fc27c8d08d374cb0549962dc468bf16a1565c86798a16e408a309b17e4383497a0bf2f44b0bd0ab1cccd0ab354d10491423242ac9d19a1343b85195a1646b89b0ea1ae5b86b91219a2a45e97e146394b316a708548ab1c20a520cbf0cf1fc4088d0d92dc2ac678c721c3945b0ab27c324cd0c91ec31cc30cd1c22145f8c32cc1e45589d3b4db)
(br 109
(k 6 17 0xcf0cd2ac4286694a3544a864932204518a10f630c3242c8810d2314618cb126638628cd2cc1e4598ab2dc324708d5166264558ed14a4e8598ab1c2294e5)
(br 101
(k 7 20 0x668c31c21526487f0c51523646792215659829c669563245993e18a2782f4911c219c870c72fc2f46384b0c7144708b319e1bc548570fe518d70a30b330c648cf1ae284b50d918a27ced0a11c22f4148ed09e33c518bf294254274ab19235c768d91ba4484388f07a28c2d82f9220cc378cd0fe2ac17c668ce5c8528e1075166558cf1923646e84a9861421d49f0bd35c2ac6c9da14a17cb918e3c82f8a10832a4398b309629c558a519e344e5)
(k 8 22 0xad0dd2dc3146a8711a26c8b517a13e2dce106394e3745b8d612616e708ba126126539021c26786886a9c23646787d14a2587097217a5f84986e8e13646a8a12ac31c5389f0c21dc628bd1222045c87b3b43345e8911c235c5f96616e3246a859972136408d119e3743245b87528c0f65b88919e3541d8710de2945985b8924985f8d91da5586c9421b22f4598a10bd2dc518cf384638f21922dc5f82f1022945c8708b91a23248515a16e2cc3a97a16e4f8c50c5284e50911462fc348299121cc508a91ae2dc0d67086919e2dc26cad0fa354c90bf18c0d235c3e863324c50d726426c8314a37420c5f8d72cc768258831665c93a0cd3542d4629661a42f8dd0a131c5681aa4c92614c4f9061665f8429720ce5585699e1aa374318358d233c3d8830dd2ac4f84b17e2e49d0330a92446c8b919a1665f8ad2f42cc3d84897233c558c9394c3))))))))))
(br 109
(br 118
(k 6 19 0xcd0598e92bc668b93042bca913620c618a314e0c123c5989b12a27c3c88b15630c539a606928415cc511a30c548d114e5d86997e182568509aa12e658b1)
(br 88
(k 1 0 0x0)
(br 104
(k 2 2 0x708d3)
(br 105
(k 4 11 0x12e748c719e2cc4a8dd1c22f4668e5)
(br 93
(k 5 16 0xe511a2bc598729721427485292e3342bc910e535c548bf1921fc618dd)
(br 84
(k 6 16 0x708d93a46e87f0ad1966686391e1ba2b86c93227c2b4628cb394394b304d9c23743d8c718a2945f8e90e5284bd0ad324618d7)
(k 8 25 0x33cd90af2fc6e8d71aa1d24d86c8e10f4308364e11d23746b89e1c24a88114a27c364b71862cc1fc1b43f8bf196458d90c21943e8b318a23c6a8951322dc6198218a3545e8c30d52e44f84f8c330430c15cb92dc1825c8811861e44588314e3643d0cb16e598508d933c304dd06b9721ec6e86595e17a5384098617a598e11fce50628c12ac3d8490c22dc7489f11e2fc618659c21ca6e8609921ca598609ae3986c8e125c3a43a4b912e2fc648dd186384c7030ce12b45585917a204384b710e16e5c8d70b9354598728b718a60870992668244658ad0d2728c516e2044c8b91ba154218c91c22bc32ce905b8f212466843122324578e11d23f87092e19a2b4658d71ba1846a8c519225c528e91cc3848b0a117a2e4568cb1322dcc117e4e8628e10b71863146589317a284539ca14a4e8971ba18617a749821825985c8c119e25c528e91c2638618c11ba0ec6384f1b225c55932354a3)))))))
(br 107
(br 116
(k 7 25 0x14e2d4588b71660b71e4b904692225c730ee13e30c6884b174d903b9b225c3d08b1220c43b8b11462e46783f1021b43c89713c578610bd0d12945383f1021862b8771ba28c398b919233c588af30425cad0830ae4e86897e2ac1326c89315e2dc5f8b1172698568c109f2d4244931562c46483b4af2742d4c331c3745c83119e2b4204c113a2bc5f8b11962ac8505591a1f4d5)
(k 8 28 0x769a631c708588c33942c49319a5687f1062cc3b4708e51421423846289716a2ccd90e11b2284bb0d3324678b128c1b22e43986793e254e10851b22186290614a27c368a618a308569863244e8c71a229c30c5d8a314e31c6e89b394394a10e52cc384d317a334589821822e46883b0e2172768c30b31dc268d31263146c8ab19225c588bf264384678d319a1cc4e8bd1663642cced2dc31c27c6c8a50f617c558b714234ce11361a65e86293224c538dd1660c3156528c119e364e50993345899609b1422c44e8ad1322bc288cb0cb22ce516e314618dd1922ccd5))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 21 0x3a45386699e32c628bf0c531c208a31122dc598d11621fc4a8c317a324578dd)
(br 104
(k 5 14 0x4996a1d2334cb17a2cc578dd0dd15a2bc668bf14630ce10dd254638d90e9314588c9)
(br 100
(k 5 20 0xed25ccf10e29c488b713e254618c50d914e708769562bc3b8cb18e28c588d5)
(br 102
(k 5 20 0x3845f8c115a19c5a8679aa2dc5385092a32c224bd0e92641fcc30e93143a4528c13b43a454956374598b1)
(br 98
(k 6 17 0x579aa364608ab1962844a8971662f4678dd0bb0cb1d2488990b62d4284ab1461d210e508fe1423c8bd12a33c549da1aa4d8b1)
(k 8 26 0x3644f89315231c618ab0ad126142638d918222c518a50c71265a8b73a42b4950bf18e2bc304dd0de1fc294450c71e414a748a21d22f84c8ee2242fc749361b2196568dd0ee224970e92ac2bca305585d8aa294d91122bc5493e0d92b49505a9763744a8a315215c4092214a2b457986768304ed1aa5986a8d91522243b88b0e931c2fca10d52ac5b86519625416a528d51b27085796612a13e5a8ad1462bc619da1663546c8cb1562dc3a8c116ca70a71da3646e8471aa1c22846e8af2943b43a4d51562bc9b0b304b24c6b05f0923847685494219c284c70f61aa31c518e22ac5b95a14a2b4558c71e41445f8dd1aa2dc3e8930f65a99e2c427c2542e95a2a46e8a30961da358768c61e4488bb0cf2cc1ec3b49f1762a4cb15e0e44688b16e24c6a86e8b71521ec3c8a11861664884f94a1cc2ec930aa0e64a8b509b364e117e2c4bd)))))))
(br 103
(br 116
(k 7 23 0xbb0a117e30cc107624c4c8dd1721326685f84d99a3b44b8d111e3e866897324334608c319c26c5c8bf092468728bb2dc304728568e52144f8b71722f49d0c105f942728a510a354a30568c31167295216e12e6488b09b1dc5d8791822142685f1aa5786683499230c3989717227cc70c918e2e4578d10b22fc398851462a46e8b729c1ca548a5176658b1)
(k 8 30 0xee5f8cb12a2aced0a1324172768d515626ca90ed1ec3087694a274518c31262bc12a6c8a710a204688b911a3144b87b0cb3245689b14a2740c63c82495a324c10d521c5b9c21b26e8598458b31925f8599ba1823d85596e1922a46c88d0b6578578bf1922c8598cb1a2234790cb1b4284578dd0952dc374870da298648e21922ac8f0c127c3742a4b72742fc648dd24c628548931a24d86c90214a5681bcc914a3144d9320be619ca0b936432c618dd3943749714a1825189f10a1b2538729a21ba21c5f8a31aa5996a2c4224234d91a23547287290e1642c45b0d92dc26ca10e11cc1cc5795614a518c30ab254284610a50d93b4a90d11da384589921a230c6c96a1625c8dd2ec2cc6e8d11aa2b45488f1622d45c8a712e3b47098e15229c2ac618c117e1925b8590c12ec5484e95e1525285d9027085b8a51326285b9ba2cc588b916a6686c86596a2846e88d18a344588bf116354498af176334bd))
(br 101
(br 88
(k 1 0 0x0)
(br 118
(k 7 22 0xab0d91ca304a515a17e458b317a28422ce10e128c3643a4b516612a4e8c11463145e9721722645085c9562f8b706c9c22d4558b9244364708a11ca2d4608ce1c22fc6885b0fe17c478a312a2d45b8912ec2e40f63a9b223c518bb16e2b45e8a11d24d81544a8b71826c93e18a304384d10d9264384a10a12fc4e86c972578164689ca1e4638d908e2cc5c8c535422cc3)
(k 8 26 0x1122343289513617e548710a12b424cb509b21c224508cd13620c8b1a22cc1444e8ab13629c5285597e0be3b88730c4784698a0a926c5a8c319a2fc5697a1862b4668d11422bc993946e8b912e27c27429ca91822f46887911218a598a317215a27cd90cd17a4783f89f17e29c548d124c304478891a22e43f86915217c6487317e29c6e9761b2439c20ae23c334ab0ca374334bf0cd27c2ac274cd1d41561bce518623c578a70da2eca90a915e4b8669720b93344b86686d0be24c308bb394bd03391e1b2538dd13230c5c8972d413e384cd1ca2a45e8a51262645a88731415c6c8469562fc4f8930c521c27475142224314e517629c274b531ce90d911a15e274cd0f61044489b1921b2688d509d2fc618ad1422541a4548628651d2668d11762d42f8570e926c3d88f0b51363c8629b22fc619ca13a6e85d9c2264b7)))
(br 99
(k 8 25 0x1a2186344a30d13544d8a50d22b4628bd17e1aa374a10a12ac1923a8b70c92846a8bd304e51b22a4588970bf1560ce374d90ab0c26085793a1a43988f12e12e5e8ad0c120c618344d918626c128972a4364608b9186378608b922c364bb162768b50218552bc2cc670931642bca903b156d682bcb3122368598ed1462c47290e16628c508508c515a578b116c0d6498b71621ec7691e0b119a578490d64584198615a2fc4884505099a478c51cc30c568a91ca5386c8cd0e621c3587d16214c4f8e218619a5784495a194518751562dc58992186364c10c125c22c6696a15e334478771421ac368e516225c5493a11a3946489d1625c85a8cd15a3b454976748e1)
(br 97
(k 8 31 0x6a81bcd5274518c11222dc3049f0cd2b4314670d92e43246c966344e10e12fc458a513217625c4f8e119221c5687f05626c538af1061ba2b4528831a2608610d92445b8b317e264e915203349d354578430d217c5b8ad1d2508711c23744f8d106726c334910af2ec3f88b17a2043c8771562e4519da10a3645e84293a1442c8bb1120ee378b51163242f4c10852643048309913e2f456926182364628e60d92dc448e92fc578688e91825985789d294314324e91da2d44e8c115a384ab0891da384398ab1323145f99a728b1)
(br 95
(k 8 29 0x10e708630d626c3288f1226285b99a2cc334b51563544e86697a29c508b915220c6c8498609c22e46e8c50ca2a45a86313a2f40fa6e8ab1c2314a31221422e4192449562ec5e88113a6a8708c117a3744e8cd27c2446086098a13e384b90c13745a86c94e1b25488d0dd1c22d49304d9b25089d2dce50dd294688990c916e384688cd15e2044685b8921dc364a316a1b22dc87037946548a50449b2334990d9374364408e11a24f8388ab1a23145289d15e418429761aa2ecad3b4588394558530a72442d9ba26c4e87f1762bc4c8ad10e25c708a107315214a628691ca13a5987691210c5c8930c5384384bd0932dc3b4bb334688214c51ba15e3845d86d1122944b89b33424cd113a29c509822c4e9)
(br 118
(k 8 30 0xc10c1324334d50d614c688ad0c93844a86c952142468479d21824c84b86099a1446a88d1421747486b1322b45485f12a448b10ab28c338649ba041097304468b9334728e10ab0e519a5b87f1d214c4a89f3643041c4851561bc2289708e234248a10fe4487293216e5486c94a1b219a508a51722344c9aa314354a30c90ca6e9661dc5a81f4e116a314668c90c219a3847487714a2b430852966394384c51a228c850ad1ca1d22644084309e3144d8b3334a109b1ca3245b0e12a422c911ba2c4bb05085f1c2668e527418a2ec408873041f42044b8670b6084e916e1fc2dc8f10e11e2cc830b72a43a8a70b3314cd0cd2644a8b9156394384a30c91c26885e8751466e8628a31062e4538dd1a2284791b20a11667493a1a2364a50c51660be5c8a91a219a284e91221e46c8dd354af)
(br 116
(k 8 27 0x468a716a26cc10ae1e4458a312219a6c8669ca1ca2d4d10af274314e10771a2234c90cd10a3044e88119c2d4334e50cd3146e8e12943445a9121b26a86688f13a28c4b84795e17c2acd905c9362cc830bd2d43349114e3242acd105799a448669c25b82dccd16a314528a313a1bc1dcdd0b725c448669aa1f45688f17a358648b31b23445693219215e468d51c2264408a515a3943a88f17a5085e8459b23347084295a15a5584b87099a3247f0890a32f47296e15619c490af284284668e60d52f4538b914a284338e51b24086c8cd1ca598dd1221c22bc6c8dd192344c12ec11e5b84e9ba26c6a8d118a548b1)
(k 7 22 0x608dd0bd36462826cc1324334730648cd3046e92624422cb50c52cc304b90628dd304a31523445881f4c11721cc4085319a15e6a8a7132122508709523646e81e4b914e354d10a11ba46824cd10ce1cc0f87112a28c4d8790f62e4708bd1b2598548d92b45884d8c50b93544689f1121444c87b16a2f4354629921c2538384d11a422c689660ea528a1162374bb0b3274e5))))))))))))))),
(br 118
(br 114
(k 7 23 0xd911615e4c8b713e196348a70e12fc5e85f8e11e432cc30d92c422cc90e11b2304b90a117e344638af19630c3648506a8ea4686194e182588d719e4d85f8cf1be2346b8bd2a430430ccb1a22e46791217e628618b718e2c45e89718a3546094619e136608c50fa2dc618539a231c1ecb12ec2dccd0c11b220c5f8c711a214648bb1965982e4d50b93043549b16e28c5984399619633cd90b9314ab)
(br 111
(k 7 30 0x2842cccd15a3a43f84d0aa1d4548671ae2943b89714e2dc284c916a1165d8c513e114368830c31162ec5c8ab1d236c4f95e0e327c618ad1662742c45b8cd1924586d9020d64885998a1ec558bb1d242835c8513a2acc70b10ab2e4508991122dc748a914e1a4698c515a324bd0a90da0c44c8951aa1744783d1422343c88316e31c378cd0b72fc649b208d2e4588ab1421d46c8bf045254254790b92d4254c71ae2eccb)
(br 108
(k 8 24 0x1c22e4678e71ba2d4588739921a631c790cf1822c47388f16a508478e92ec2ec8d0e11a63b8598e917631c7393619e3246089b11a34c748771ce438d10dd10623c488e113621c4b8b919e1b4739560b92b42e4569823541a86f1ce2cc9f0bd15639c5a9461921826988d16a28c5d8dd1622f45c8e729c2b4508ab1361b45d84d9a2122388e90ee23c3545d14627c7396e1522843f8a71062d43488d13e1dc2dc9b162374638239022ec6886b0471ba26ca30d52e46997e13e3045a89d0b210e568790b525427c6d1461bc6884689b1a22e42b95619e5d8459622dccb06f18e2345f87916a2c4388e114e2eccd)
(br 105
(k 8 22 0x1ba19e39cad19a3146d8bd0d615a528bf08f324288ab17610e1064f8bb19e3146e8970ad0923345997a1ce20c7106d2ac6d88d08915a4289b3040973145e94613c5d89b18e2545f88714a18a5696205627c368b10891ce6083999a1825284f9ba1fc638bb11a1563c8bf0e22b4459320e719235c3295a36c4489514a1dc558bb1ba2fc638c515e18239c6b8c91162b45d9323d8628338c52c4598af1162d45f84f95a23c314970c52f4264bb0f66582b49116236c5d87319a324c3055912102638a911e27c3f8a71761ec4b84298212e568cf0ab294e9)
(br 102
(k 8 27 0x384354448c713e2dce90860f23882f4b736c3a4b90bd14226cb30d52443a49d06b1362dc5e8710da274c10af34426cb10b70452cc3a8c317217c5e83398e2786a94e1b61924d8ee1a2738649ae0972f46088509d182578469ce2a46a9460ea3143a4c716e3042bc399b61b6508e71ae1c2538609721822dc910db354354c30790c10ac2f8bf1c230c870e916e2f45c87114e35c6392e3620952144508e10c2f8bd1ae31cb316c28c638e12642cc648e111e35c588b91a2274738c31fc1b4608d118a36c518b30be30c738c716a5d8e3)
(k 8 26 0x1a2116344e71c61cc38cb513233c7485f9721ce5486797a37408f2c4e70ea32c4c8bd1ba1625c8ce13a32c5e9ae19635c6a8bd1c639c6e8b92bc7098e10a38c4f89114619c0e8a917a3846d8d115e4b8a70f221c508c51921b6344658e311e10a284659361a226cad0d11b432c990a53a436c718b121c294c514e14a5d8a30ad2a428c344ab18e2c45689f18a29c5b8bb1aa738688a11063142e88114e26c5a8e30c539c39c8917a1a26388d09f3547495e1565983449f06d36c2848d1361fc5389d19e1b6568e918e5c8578bb16e2a45685b9aa33c738bd13e2645999215e2ac5184b9d21664c8518a92b439c5b8991e4628b11a26e8448dd18a1225b88b13e33c4e86299629420c8f0bb2cc5c86595a1965185b99213e5a8b1384c1))))))
(br 116
(br 114
(k 8 30 0xc11362ec598c314a2642786d0ba25c5688312a2e4588648cf22c38ca916a1645586489b17630c3e8e308d224538dd0b12fc418a905b2b45a95e1d63345f8c709b1e4408c309b1ba30cc10c32242cc950c32b430ce30c311a648458c328c264b90e32c433ca914e4284a8c91422c426cb90cd21c2ac6b13e0fa518ad0af2d45385397e2a4930c70693345f8a315238c198bb1862d4b70c91d638c5c8b719a3046197a1862c46483a8eb1522c44a8ad13a136668e32142bc7b1722645b8bd3140fa468cd1562544d8470bb1bc324628bb1d606caf0af204334a10b519a2bc450b31563a8668b51662785b97a16a2f44687d156538bf0eb19a2bca919e6584d8eb10230c608a914a334588b718a6881f4cb102234458bd132374344a515a24c5c8b1142354d9)
(br 108
(k 8 29 0xa70533144189b1722145a8479a62a42a85d9161f4328618f61524b8248ee1d44e86288f1722b434c950ca14c268830c32f427c9913a234549aa14e314c10c316a508b10c10a72f45c8930932c425c6194a1262f45887e28c479ae1ae24c5289715a4384d84d91e1d6558bb33413a6b819cd10fa0fe6b94a2ec6588108e0ae5c8328d12f4344a90a52c419c668bd264294d32dc16c6a8d711e2cc518990cd2dc548bb31c156338758f232c4e8ad1262e4608cd1426e8e7)
(br 105
(k 7 22 0x162112638db14e21c7082492a3445f8459321366684c8492ec3345d8ea0fe2fc6690a1022143681d9162546d8eb1ae31cb90539722ec4188f19a2fc578d72a42c4668bb1c225c558d71a25b8549961c226c5189514e12a5d8b110a334618af13e12a688db2d42c417cc71aa36c5f8a71726285686690a384c10c10bb33c29c8512628c688cd0933843acb91621625f8b709f314a5)
(br 102
(k 8 28 0x599362d4628b71562ec2ecbd19619e314950e71121ac658550ea4685589b1965485d9c21ce32c448eb1661c45d8ad3442ac5b8770c52cc5a8950cb2a4388e117a2ec196338793441286206596e5e8b313633c6485e92a1666a84694213226cbf0ab1965484f8a51ce688658a90ae2fc5c8a512a6284b9c24e84f8509660a24b8dd15239c648cf304718508409362346481d0fa32c2ccb70e21cc708990cb2f4314870792541e4dd0b715c548e70a933c5d86297e38c569261762fc5b8dd1ce0ac5a8c512638c6a94616e274558d51662b4508bf096196548e116a6382887398a1fc498e30e327c4b8dd1aa304648bd05f1aa174348dd10e24c3085b33c32c6794210a3547184c92a33c648dd2ecaf)
(br 99
(k 8 27 0x2d85a8c539c598bb12e36c718eb08b0d26a8bf1520fe6b8578d51562a4758d717e1dc1e86118a19c730a91ae3ac810b51d42bc628629d635c5d8aa07f1ae5a8611021025685f0af2545f8c106b1aa6286a9d60c222cab2342d4568a91123ac5f83d0752744b86112a204530e71d62b45989733c354274b117e2cc5d8c52641ce578eb17e3546b8970e215e5a8739561322fc6b8ab2742d4bb1f419c4e88b2dc3545b8b512e3ac598ab06b2b44e8951ae6483784b99e19e5b8c507723c304810b52ec32c9f08b24c23ca90a92fc2d4ad2e420c20cb11aa264234c90e319e598b7176618e1)
(k 8 23 0x27c598db1ae1e45e84b9562e436c688d51ae2c4619161aa3748908b1ae568b70bd3143445c8b10b26783a89f11a2e4628b115a28436c5096a428528cb16e3746a8ad19219e6b93a162106688b72fc1aa5e8bf1ba2dcbb08d1322246e8db17621c2f48b14230c4f8bf19635c35c4399e5785284193a3445a8db15a2ac6e8c51aa35ca93ac4a86886897a17e6d8b11c6324628648459b638c408c517e578588d71a22f43d8aa1ae30c5e8e30ea2fc528c5234186378832542c49d0c52e4274bb156186186718af1463444e8bf1762ac548c5172738418288a735c5d8a31522e46d8d125c3445f8b517a4f81d4a91462745f89f14a15a4b895166324e10a70a735c568579360f64a8550822e426ca1097186718528be0a514e5097e15e2f43589f14a588c933c1d4248af0d22ac598a90d60de5085f18a2fc708b9374c1))))))
(br 114
(br 111
(k 7 18 0x1b66a85e9ae33c36c4b9862742f46d9520d536c5490613a6285997e17e314b10b337412e2f45f8bb30c558af14221c628dd2e439c548ab18636c5789514222c30cbd0ee1b44b8bf32c3145c8671321762e4a116a2a4528d50b927c354a70c52c432ccf1ba6485d87b11629c408dd13a33c204a318a32c5b9a212617e30cbd1aa2ac374a10b72341ec9d14e1ba2ac4a94a1ae5689f16232ce3)
(br 106
(k 8 27 0x2bc6b8910a21e4448950de1d43e8508f60fa6d8cd0b91ae36c538da1ae4e88d0cb1a2568659b21765e8bf0d118e324658bf13629c29ce315236c1fc578bf2d42fc6d8bb2f42fcd924c2841b23a97e1c46085c8fe2b42e4bd1522342884b99a344638bb2dc36c4d8cd1121d4548631c62bc638c917a4f85785f99626c338d913e3046688933c3341fcb914a2b45783b1ae1ae3048d0cb274678bb16216e38c658d711a33c9b0a7324ab0bf13617a508d70f62244c85b92e1e42a44489312a4f8669561565684494e2743b8a51a2708eb)
(br 101
(k 8 31 0x1860d1124cf1521dc4086d0b529c6b86f12e14e39ccd0cf19a388618ad2242a4194ad0c6334539160a63446d8679ae2a47d0c31b64d8eb0c12ec166538890de25c6b8bb1823ac8d09d15a1ac458b31061f4548eb0ad39ca306099e5f833c9b16a1c43189919a1cc5188911a29c758d72840ba438631a228c448cd0e22a42288d1ae2ec5f95e1822cc6d8b51a235c758af1d424cc70ad38c30c5487d08e21c418691b228c448af0de2b413c7519e15e508569c619a4e8d72ac2b46c85f0ea3145a88308130c328950ae1ac688d88f20f65f8569b62ec1cc204b517e508c71c617e334a91d6264b70b313a25c668eb0c2112508a30eb2b4548e318e2fc2fcb718a5e83a8cf1561e41581f05e08429c490c317c25ca10490be438571660ca12e4e91a166458558b31863b8379c609d29ca30d118a5d8c10a71862343197e0bb24cbd0ab19e2ec6882d17e2d44695e3acc9)
(br 91
(k 8 30 0x18e3146c84d10e3343c89518209f19a5c9361625f8a911a33c3646d96a18a344970cf09b3146d8a917239ca10469362c44b9461422fc7b0e710633cbb0b91a26e8418b91ce288738dd1322a45c84d9864e85d8db2f430c498cd10a33c4387d15227c4e8d91ba2f4ad0c111a558618dd0e731c4a86091a1ba548ab1b633c234cd0db2f4374790c12fcb30950c12146d8c515a2cc4b8a117a24c458cd1562ece1093182364558bb0bb2f427c9118e718eb)
(br 76
(k 7 19 0xad14e28c188b31ae3443141e4ad15e2d4688569666182bca33242cc3e86f2ec14a5999e334146374c919e2f41dcdb0aa2c4668e131c36c2c4dd17227c628d114a33c374c91c239c33ccd30415a2ec5f0ad14a2f4318c90ee31c4189111a2c45c8921d46e8cd19e4e8eb)
(k 8 27 0x384668910822e4638bd0f22c4468a11263745a8b31b215e6885e8b11c2628408dd2a44b8598be16636c30ca533c30c588e135c35c234c718a718eb0254e130c5e85e9c62245885888d1c2638384c318e4d8a90c31c238cc50d91c239c549a21a2384438c50e129c5486c96618a5e8b10bb2ac4b82a8c538cc907d14e2fc639ba3aca30bf1ae38c27cdb19a152558cf09f15a294408cf12e29c5598618636c5f8e31ce1a4679221865d8718c319e4d86b8db20c30c518bb1662fc30cc91561b66e85e92e4686e8679b239cd10cf13e14c688c31ce2f4c70d117628c6c8db17238cc51d618a092568b912a26c2b4d910a2f466897384c1))))))
(br 112
(br 110
(k 7 22 0xb30bd18a2cc2e87d14a244568a3162264eb0b31fc4a81e4358750d22bc5682706a184bd1c62cc4c8db34c3acb90a315236c578b50ae1444d8b912a5085a88f344678428c1196244568a71321b6588e30e60b136c719461b6478d1334648d7)
(br 109
(k 6 18 0x2b42a456897166254508731622acdf14615e19e2bcad16e32c25c51152152238448ea21c688e33340ce568a31662dca50d31b230c598a12f4294678d93145c8d7)
(br 104
(k 6 20 0xc90ad21c4a83b89f2f45f84099a26c2b4d70cd13a2287516a38c2b46694a1be274cf1ce19a2744a8810ea35c718571ce294890df1561ec478470ae1546b8930ea39c5289b12a5c8b30670b52fc658a51866a8c5)
(br 94
(k 7 18 0x5586295a15a658589261964a8b50ae34c14e668fa1be19c6987916a6a86c8658ab3ac3b8d31762d4668c90c6228508ad08934c478b51aa1cc348c527c2244a9821a62cc608df19a0c45a87118a5b84b8cd0e634c3b8bb1222bc378c115a21c358cb30c2b45b8d51127182bc8b06d334698eb16638c6297e08337ce7)
(br 84
(k 7 21 0x37c12a659922ec5c8b31821765f8911462c45286793638c69833cd31be2dc418b314221c758a31c61966c95a14e2fc6c96a15a126658df1622dc5f8e31226685b85999e1cc3d89310a2ac5c86713e2c4609aa15a2c46f8b91422fc438b5192738d7)
(br 89
(k 6 16 0xc117e2d4538d30a732c2d4608eb12217c408a31722946993a2ec73827c739b22dc758873142ec458e316e2e44489b18a2944e8a71a6678528d51b22e4568bb16a2fcdf)
(br 79
(k 6 17 0x32c538e70a52bc698930ad2c437c910a72d433ca10d52dc3047597e14234c970cb28c3ace30a331429c304ad14638c38cc514a34c5a8df13639cd9)
(br 74
(k 7 22 0x6287919e2dc4485d14a10a33c9b1721fc4986091614a518b51c61c6588619ce1624185c85f96228c6589337c334679920b524c354e3186294649a607515a6782f99a28c648d70973143c8628c3304528b513610e698609c639cd9)
(k 8 24 0xa7112294148c115e2841f4c317e23c3f8c91ce3b86c8d511e39c698d712e2dc5f8df2b4334ab17215621c5f8e72c4176304628cb0df2b42f8690af34c39cbf09b3346485b8af24c6b8499b230c6d33c364589221865a85b8cf1ae39c4d8770973142b4a50af28416a578ad17e518d50f21764e8698fa0e7304294d30931d62f8678d32bc2fcb90e71e4244970c52ec5586b9b230c6d38c1be5f8558b93042ec970ea21c5a86c9ae1be6485c94234c39c2fcc11722acb719613a1d46a88315e35c358e733c669161762e4628870821f45685d9d624c2b4df0f61764586b942093314cd0d716a314568c31d6348618bb244334d50c328c24cbf0cf34c37ce70ad1461762fc519d621c699c60ca30c4e8d50ee38c528e736481)))))))))
(br 110
(br 117
(k 8 23 0x658af142184558810c724c344a70af1426d8488b51a2304510db21c1f4b90872c428c5f94a0d636c498a51422e4850db1a22dc4c8b93342dc468d516226c4c87d14a34c558a127420c24c4e93e36c518bf18e294b30b918e1245589913a304588bf16a548598af162264468d51fc3544188718e2c424cb331432c538c31562e4508c50ea294549b212e29c3a8a909f3546586d8a128c6085190e18e3883a90a1825a8528c70cb21c5f92210e2fcb107d1321bc4f8b112e5784c9b2314bd)
(br 108
(k 6 23 0x15631432ce31a235c638cf192156438688ab2946184f8c70ae35c6187d11e314710b115a15c3683706225c4f0cb1c65185397218a5f8b51a61c632c9b05595a5e8498ab264608e7)
(k 8 30 0x184b71021c66a8ad13232cd313a39c378a1067196214218bd146234498a10ea114598951a61964e88912e33c62899172638618cb19212231ca311e2a438c628d32cc38c618c91fc1ce618a926420c5b8c93443444c8d5166294649726f830c791a62b46a8b70df15a2844f87f2e46887398e12a1be518c70ae23c5b8d71a62e49d17e2f46d8e21721c62843d84d19e28c5589915224cdf17e36c5e8e718e578638d109534c4d8a51321c6618698df2cc4b8618d328c34c6293e0e737c7f0d321c31c6997236cb50e31522e46d8d70fe25c518af11230c4d8bd18a2fca7029c1a9966f8951ce2dc4d85114a2a45a86f99220c498db1aa1be6185792e1be628b90ca1fc678bf1ae2f4b10a314e2c4618951a636c5c8b31523444d89711a3146f9821be39c30cb10e22dc428d711e284608890e6324438a91b618e37ca30b12bc5c8d30812cc678a517e38ccd)))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 15 0x14a1c64f8d113226c588ab14e2545c8c317a33c568db)
(br 96
(k 5 15 0xe329c38cb71b63544a8c51a233c6189f1322ac5c8df)
(br 78
(k 8 28 0xa932c6a87d0d53243788d12e16e618a10eb2cc3acd10bf20c558478cb3145c8b114a1661d64589b0fa23c6284913230c1783f11a20c4b9ae1d65384f17a2545185f8c916e354324a10bf2a44a859902192538508992c4186458871022a4bd0b920c4785c94a34432c679560bd12c3c84314e0ec478830ba2543b9ae6f8234cb0ea1945f8b910e35c5889b1922ac5e8d119e2a4278953343545b89f14a20c3d8ab07d1d66286b93629c689c60da2b44d8758b21c46287d0fe28c2785d0ae2946b8b912a27c5e8d116630cb5)
(k 8 31 0x19e38c6f8b913e17631c550cf17a4b8a70c919e3d8759621d6418468ee1924986f9021d6478648b91b43acd11961021f45398a0ea314314971d66189b0bb1863245c8cf17e6a86a8c70c937c368b1172344618ab2942b45b8d50b91b62645f8d137c628cb0c90da5387593638ccd0c515a1b62fc5887f17620c5e96e31c6786d15238c6590a33832c6d9d6164438c91220ac348811421d65f8a71621b65e8a51ae30c688cf10a16611e5f89f0ba2ac6d8d10c317c5285f9aa1726585c99e0e6649be2ec2fc2acbd1ae354689c63348b0b91862946b8a91aa1b422ce319233c4f88119a3149507a17a2ac4b88d11e2544f8d519a15a5f8d114210a628a718e30c2b4508cb0cb1c66687b18616e6b89f14a0f62fcd50b314a1a45698a1aa649be0cd2dc6185f13e26c4c8c915a1625f86297a16e2b4ab14e344eb0b71c6314688c31d61d6354bf18e6d8558eb33c790528f229cb5)))))
(br 106
(br 117
(k 8 24 0x6485f0c72ec344531963046b83796615a2bc6b86f10a4d8990b32842cc6b91e07f2cc638a927c2eca50910e71fc628930b32ec34ca90de3444f0b3176344618ad10a31c3d8608bb1ae548548c727c790ab1ae2cc688990fa1246284710a2b8568931962d44c86f2f4314688511322a43e8c31a63044f84716a1cc4490215a31c528af1a24585b8bd1762d45699a13e2445794e0d12842388f17a1a25687f1362ac2c8c11ae2644586f0e61a22ec488c71a62f46b8ba29c830df18e35c578c51a62ecb1)
(k 8 28 0x718950921e42f89d1522ec34caf18a2f4378a118e0952bc5c8c71563142f89d14a29c69889192608cf13e13c668bf1ae264588174b91862d4668c70952244e8750f21026b86997e17230c4089d1122c84c88131412c5d9621561c45d8b51022c4628930ea3e84c8b91862c4408de1526485c8a91922c49f0d310a1e46189711a1725a89f15235c648bf1842bc5f8930f21126b8b50ea1fc3e8c9344214538c511a344db08b126344538a913e126648cd12e2546b8ab19e488558c312a2c4668db0d718e2bc790b31b638c6393e172324910db314a137c324608b717631c658531861bc678d709e2645f8b126c5685d8af0ae24c4c8b70fa2b42ecdb0510912ec5e8a90ba14a3c8571162dc2f87115a32cd30a93245884a8d333436c669021762f44588111229c6289f1926086d9421761b6698cd1321ae578449821fc288c515a5585986597636c168630de3145b8d71622849b0ab344e7))
(br 104
(br 115
(k 7 20 0x19a152698a71922544c87f0f62f4458a5142244156528bd07e32c1acc9079264468a114e15431c6999a36ca309315611e638cd1462cc2ccc9132284b70d316e5c831ca30b93344c8d327418e23c538c91065195e1120da3acd30f22a42a4950c714431855932156264cb0eb2e432c8305f18e32c9d304264c5)
(k 8 24 0x31c698a719e1f46b88709d156578c30d327ce30d72c42785b97a3344c8a905e91e1ae718db0ea20c5387b16e1124c8a913e2b42fc9d0e30ce1126988315a334518a91322c44f8cb0418d7254af091274ab0bb08f2c46d89f2d4334c70369622ac5686511219c3a8b518e36c6b8c50ee3e8c905796a2f44c88b0d22dc62865992678578771920552bca716a2ec22cab0bd1841e867952244668c716e5c9be15e284628bd16a1dc6686716e30c6b85119e2a44c94a18e23c6088917e284558559be21c678678ad1824e8bb0c72e4294690a529c368678e3192628648a12d424cb30772346685f8a70ae16a5187d14a14a314ad06b3042eca10df2342b49f0df33c294538b313a234992f4eb))
(br 102
(k 8 29 0xad05990a24cb708d3245086b93a16e5d86d93e2fc2ccc30c332c2046d9621965386d97214e2fcbd3ac4c82dcdb33c2146d8a51462845e85f19627c5f8b919226461891304166324c10ce1e45e8cb07e1962dc1f8590c219c7d1222e4398c31b4698951521262cc2c84710e144468b11722f42cc628b52142f46492218a5089514e35c2f4508b116a2545c9962a416e6d8cb13229c5589f1921b6678c31e4244bf37c23c758b113a25437cbd11232432cc10cf21c2ac590cf14e3ac448b51a62f46489b27c2b47f0ab1d65085e9461962745386592634c3f8c914228c448912a4196338cf1823584984d9625b8608cf30c21c538c50a2214658b11722d4368cf2ece70e708f32419cdb19e2544c8b51662e426c6d8b912e2dc5a8b3132658a917e35cc70951522ec3389f192174638c317a1dc5f86914225c658a51b6578e3)
(br 100
(br 115
(k 7 24 0x2b411e5698e224148358e32dc6185690e0f23acb10a92bc1adb909f1145f8244c72cc2a41b4eb1663e8758d32643ac6d8a914638c468c312a146638bf13249823cd333c22c2a86b0a60842087d15e0fc4a85f1c6294698598d30ca26cc70d333c34cc316434c5a8991d615a6d97a0569c63394215a166658891621c4378bf0f62f45094e1161742683b18e224588630be1964f8b714230c578bf132608c5)
(k 8 26 0x13a16e2ecbd14229c6b85e99e19e4d85495a17a5a8428fa09f2f45f0a331431c6f06112e28c9338c4c832c6792e23c698b11760f6508930be18a4483b94a2f42a4a316e35c638358639422c4ad06d8652844f8d715a2dc8b08b1b61b6248b70d731cbf09f0d731cc30a517630c6286793e31c5e9726f85d8b51c62f44c8d318e35c558db0cb37a35c718a30a92fc5889b16e1ae558d32b426437cad17634c4689d2942c4638d713236c27c498972f4558bb2e437c6998a7582dc6789b0da32c4f8c311213cc11a635c378c71324a8758d31ae1d44a87b14e2e4618a115a33cb3))
(br 98
(k 8 22 0x670e334c38cb50d333c1f4bf093142528d71760ce5e89918624457832c6d8218792cc518bf176618a516e1725084391e224578618bb196224578a917e2b43497a1b61a65c8c72c432c619ae6f8558a91b61dc5e87914a2ec508751322b42ec5f8b115a2d4c10249b62c45e8a11766f84f8b117e2cc558db1ae478359722bc32c9b0a115e619ce1ce538478df16631c214e30c72c437cc30c72ac39c8d0d713c39caf0bb25c37c5b99e1c637c2b87d162378718d728c2b41023b86917225c589be5e86094e17a10a608c334ceb)
(br 96
(k 8 25 0x29428cbb0bd0832b4389a618c2f4a10d72bc5f86391e1ae4386b8699764c86393e2d4588ab05b14e2ec398c711634c5a8c332ce70d32e44689b16633c36c5b8e717a1b6294598a922c658b11361ce2d43f8c716e26cc308318e2b49d0cb29c29428ce734c1b6578c3136679c608733c6b84396230c33c9f0d72dc368a706596234ce70cf2ac59838ca11ce2b44f8db2d433c6d8ab1ce5e8658cf0cf35c7197204533c3c8ad1ae30c658569c61c65890a758df)
(br 117
(k 8 30 0x16638c5d82091a16a358db14619639c508f634c2e49b0b517e36c7109917233c5d0529b61c40e8b31026ac1b65c8622185f8cf1764e85a8cf08139c9f04596a2043f8bb1b61125985d13c2cc6d90e1ce28c28ccb17636837ca114632c7d06793a34c408af17e3082e4cf1c64286b8e318e36c6792217239c6187714621c4e8db2b433c5c8cb10e2b4518db176498658a51b630c5994e0b938c2fccf16636c418a51ce2eca90f20cb33c3689314e2e45d89f18e38c288db14a18632c264c71b61b45389f0d2204df14618e28cd70df25c39c518fe0d7116274cb2a4294d30df0a136c718cb14625c4d8d72b4b10b715a558638569461e44e81d4508ad10222ce737c6989315638c37ccf13e25c19e5a8509be27c5489711a1c46984395a31ccb0d319e36c388e72e4bd)
(br 109
(k 4 8 0x4a98e2b42e4d30f225c508df)
(br 115
(k 8 28 0xfe2ec4987d14638c28c5d9a62bc638658df14419e6995a1964785e8e316e2bc478ad1963085c8d212632ca90f216638c8b0510fa31c548e32ac1221f43086d172264548a310e698e315e35c3d94a1964d8578d318e3886385d9be588638c314623c1685c9be35ca10c727c34c2cc6399638c31cb7132132678a50cb21c3889f1420d332c6f9722f431cb10df19e34c5b89d18e38c5186d2ec2ec548a51422f4718cf16227c8b0b71be3f85d9ae5a8678478b71322fc1b8a32d4618569be1725889b1ae32c850b915238c1689b1ae1be2e85f0e22141f87b16e166478ab0fa264658ea0ad34ca7)
(br 88
(k 6 23 0x37c0fa6f97e7186f9561fc5385388734c5b87192e1865285f9761965185c93e10e4c86f96a1a4328a918e35c4d8cf)
(br 50
(k 6 20 0xbf32c6b8b713e24c4b8ab13228c3e97a2bc6385e97611c2b46b9a60e337c658a315e19c639861162eccf0e319634cb5)
(k 8 30 0x32c254a110a2b45f9be35c5784697611a2945f8ab14230c4a82849310e1cc2446597229c4b8af13233c2b4659021c6558558a10ea1cc1d88f0fe19c4c84a9a631c5c8b70cb2fc22ccf2242140acb917e38c488658c61d4c30ad1c6519be1464f97a146284568d315c1be5c89b0df13a29c5b8a313619cc30df2945f87b11a2ac2e4d315a2e837c2fccb12e1f45b89f0d61be3397a1be6983b0df13a6b8bb0d71726386f99e2bc590719be2bc388571a61ec4389919e35c4b84b1361b45689f14e2dcb506f8d31ae31c4f97217a48899037cb938ca10e21725a8cf08a2d82bc2bcbf1422144e88d0fa2644f97a1c64b85e96a2cc538bb0719be2844c8b535c6385e96e1c6678570a237817a6f85d9862b4658b310e146639c634c2f4cf0a612c690c305d15a2bc508ab0c219c518cb16a7188113e1f4318d319e2645d8c714e3c85d8df12a264598d317e35ca9)))))))))))))))))),
(br 117
(br 115
(k 8 26 0x34c9f06a97a5388714a30c14c5e8b92ec2545e8c61aa5583a85f36c36c5c8d70be254a90a723c304af0750be3047d06f97a5f86d8cd11e274a108b14e5984e96a1aa304338531422946187519a2ec6d8af2243544395a31c36c548bd0ce1bc658b313e2fc5187b17220c5785b91264820cc70c72b46489d1aa14e6082a45393e11e458c70a66585e99a17a31c548db1862bcbb1ae588528db13e2bc368bf16631c4d9a21061dc448bd18e2cc5a86a99230c5c98a12a0ea4c8c31722c40ac9d11a08a5288317e28437c891a631ccf)
(br 109
(k 7 24 0x9935c668df1da0c1284bf1023446e8b10b72b43346e92e1ba16e6094a1ae33c768df20c2b8a70f626c6384b8a70ee2dc3e84b1322e419c5b98e35c468b31a21a2668d30d328c7690a19e19e23c4d9623445689d13e1825984e8ad14a5f8529ae3b45595e0af25c35c77324172518850cf34c608a919210a5f8911763347688308a2946397a0ea2642fcbd19a2344a84f19225c618a50f21f4d9)
(br 100
(k 7 32 0xe911a1126885d13e14a598bf1ae28c608532bc1644f9620c434407e5798a1cc6909615e3b8c71c22d47686519a1d4368e315225428c6f8d113e38c608ed17e5e8598d51da2fc6b8459461aa3788d1626c8628e31122745d86716e35c5888f1da5c86c89509d27c5a86d1662ec6f8a917a38ccb)
(br 103
(k 8 27 0x2543a4b11523043885b0ae0fc284a50e9344518d90952ac3a48f1360c1294bf0b935c2c49f0b115e5d8348304bf0ee184349961ec4c8811c635c708af0470953a4608d72c41943a98616e5d87095614e688a51a64e82e4a116e304578e3176344708731b2468378a514e2e46888d15635c1163a86732c6c96a16a38c518c11721bc37c7715214e16a388d11be4582f93616a3187495e20429c4b8672c45d8338af10222c468bb20c698d914a1be6397a14e2f43889d0c12e4408e913638c6b99a16e2242f4710a220c328df0b13044e88f0b61dc668d71a2628ed)
(br 101
(k 8 25 0x116162638bb15a28c2c4d90ee1ac7085399a25c608a91662741664a8710dd2b4d50a71ba3a4bf0a137c254b50ad14e234639c61c61f42b8b10c61bc2e8bb14e0f24a87b0bf3a44b8a916612e5c8cd16a26c6a97a17222c364b316238cc30539d22b4378e10d635c2cc951422bc5d8c71a626435cb91c65b86e89d1aa154708710892a43547d1822845c8d301716234c4d8cd1425689709538c19a3f8910c21bc708b915235429c7092a25c698c12f438c5c8e931c26c539ae4f8ed)
(br 94
(k 7 25 0x850d628cdd0812cc508c71be3846c84f8e93443447489b29437c518e9136364bf06a96626c688df0c61ec468a10ba1e45185197e1d45c8c71c23886e8b913e3844a8bf18e344d301d48337c6a8698832c4354e91363446c98a1aa1a66e8e117e1745a86f9a22e4558c71b24886f85f9562e4688c513e718628d11c22a4518e30da1cc528df132136748588d918a5786f1ba5d8748a313238c588bb182668ed)
(br 87
(k 7 22 0xd51ae2dc354e91a61ec6e8508ad31c2ccc10c338c3a46a8e314e3743746398613e709621462dc6185f0c62744d8e903f8ee6a87d0d537c384b10a335c69806cd51624a8ab17631cc50df15a27c438a714a2fc5d87192a34c4c889344768d9)
(br 93
(k 5 20 0x3c88714e6a8b10de38c668d718e12e5b8d117e37c6e8731523b44f89d)
(br 105
(k 6 16 0x628b118e16c7188d0fa2e43a83e8c529c2b45096e142478588e916e354628770ae1bc4d8fe18e3745993e16238c5988b18a6b8ed)
(br 99
(k 5 16 0xa11ae214214a718a38c1dcd11c23b4670c51623a46a87b0a21d4768a70a62dc2b8e113638c8b)
(br 59
(k 7 18 0xdf31430ce113a2ac3344a94e2fc30c4c8a51c2354d90c316e4686f8e91ba24470952146608468992e4364d705b98a304538df0bf25c688c338c3a46b86a98a3447193613a23c538e31ae28c9f04294e3545488b1a238c348d70fe268ed)
(br 45
(k 7 25 0x17e1b25b8a71ae19435c4e8d12142dc5a8a71ae21c4f83e1862dc4f8d70fa5085085b9b2344528a711c3146a8cd254364630b738c1165a92e13e568b10c516e38c608bf1627081f4a115a2ddab0e31b21f4538ad162468508d11c23647f0a109938c688dd13e2c46a8a70ae1a4310508ba3845388537c35c4e8d116238c5a8df2e427c6687497e2b4628539ba2c4718509be4486e8d11be1be6a8d712a25c6c8cd18a398ed)
(k 8 28 0x1862cc374a70a51bc2dc911c228c3e86191a14e5c8478ba1024b85992a1a24184695a2c4718388a315a5f8718bf14a2c4d71da6c89f06694e14c2ccc51ba2dc3d8e314a0c530c438e3344708539521aa2dc950e11a2354630619823746d0ab18656868855874986538c51c2374488b71bc314b90ab0d916a334c30ba1ba5b8688d62a45c8e123c5883c8d528c30c708dd14a5f84f8a71b218c368530e2294719ae1362d45684f8ab3546e8551c62941e4d71a24b84e8c516e2fc6b8d11d225cdf1da4284e8df18a1865885a9c61b23446097e20c28c27cb715a2cc5f8c116a6b8688831ba1ac3488d172254518b313a3047499a3b4a1)))))))))))))
(br 115
(br 114
(k 8 21 0xe118627430cc514236c2f45d8e115e588588e123c304b50a133417a2c4db26c678284b73441a45699615a5985e8c31b61ba5d8af12a2d429ccb19e19668868966334890cb0bd186518b51021824f8950de182508cd1622bc6299207d11e468691a232429cc11c227c324af16220432c66956156508608c3142518599b60db1865397a1a232ca50cb1921c43285715e18c598dd13a5f95217e37c6e8c5081304374628b11362dc7109724c568d119a324b9)
(br 111
(k 7 20 0x992f4618ad19a26c4e84d98a1ec29ca513e2d47485e8709023142d88917e14e5d9720be30c3a88b19a3a47107098e224538c51ba508698cd32c11e5f88112620c338a119a30c2f4bb15a1122d8af1d25485e8cd1962745c8e114a11632c6e97619a5b8ad0c331c578c51d25886285f1422fcdb)
(br 105
(k 8 29 0xc90a31925085f0de0f44a83096e354558bb0b71aa448af0da3a426c1a4bb1da6684c926142538cb0cb0c3334768c917a36c2f4bb2a4354508a91d23245394a0b62a4618679923a44c8a70ed26c26c4b0611ac5b84d98e25c1b4638e919a2dca10c711229ccb0cd2acad09719a3b4850478bd0da2a4db16e2b44b8cf1261b6538748cd19e4683f8cf12e1ec669420fe334bb1965c85e9ae11e2f4528639521bc294a716614a4284495e2045c8db34432c4c8931162ece30e91762f44d8549da1da508950ca16e718509321264f86596611a5c87b19e0ae2246b86b2046386799236cb50c3142164264cd192294418930cb1da638851aa204334b90ed0c65687316a18e3b4648cb27c688618813a42ec5e89935cc1)
(br 109
(k 3 6 0x6488d172204448a1)
(br 89
(k 5 18 0x671d23844c8459923545c84592618e628af1a22243c89f1022f46b8a7)
(br 99
(k 8 30 0x28430c2c85f1963b45586f10a588658fe114528a30c638c10e114529c63b46598212630c478cb14a288748830e61ec1b88b14a334950ab14619c6297a14238c6d06d0b73a4668ed1263a8659ba19638cbf1361c624c268a517e1043786d042144618b50ad1d2588308ce1421946e8bf16a60992344708718568c53a4518b51da11621c3d996186468618da3742f87f08b17a18c6e8b5182648508e326c3a4ab0cb1cc32cd11c2348438619463a45f89519a3246e8931562c4688748cd1a22b4559962d47095217a2c4708dd136314bb)
(k 8 23 0x33c2dcc315a2ac3b87f16a162538a10ab3145c85b9a218a041184cf1a22d45b9d213a13a19cb912e29c568b518614e2c46a8b70d619c2e8b52ac6299618a254578ed14e374bb0cb08a2b4618a710a36833ce917630cbd1c666833cc91862ec718d70f232c548371c23545294622c5f86e8931da13e628a11722fc28c28c6a8d72a4a70c30e128c9d04f9623b42b86b0a91b43184b98a18a538bf16a162314768bf2946186286f3465c99617a314538c31922e4669d21162fc5c86508a196498d71021f4578551ba3545b8bd1326885f89309332c5089d0de25c5e8850c62dc274c308b2bc2dcb10752641fc4e94e718498a513228c6a8b70cb10a3a45c89927c618658e3132548b10cb1f43344c8c316e2c48908b1866b8264d71c65e8dd2ecc1)))))))
(br 113
(br 111
(k 8 30 0x4a86e9721727284b1aa12a6985c8fe1863a8588d52443549b0d52cc374bb0d3142408579061424c86a8831763946e8729a632c850d524c2bc30ce52742545c8a1146374b50dd17214a728b31aa274418b5176448244b92dc2c45c97e176638ad09533c264d7093172124d982906e1cc5a8b315225430ca113228c254a50951421fc318770e66b839838896578b70b931c6797a0bd2ac6e89515a284638d5364364578b917a1226b84e8da2c42bca10bd2642d49b0b724c2d4c709532c2ac5b9a6688e9)
(br 108
(k 7 21 0x7f12e10e6a8ad17629c36c2283787e17c498c515a5b86a9521ca3885b8871c219c4586d95612a538a91761c4770ad344284648a70e2384358911aa25ca30e518a2b4559662c42945a883116234728c512e3986283e89d2dcd70d318a35c2848d1c2638728d71c22a4588ab2f410e5b84491631c538d318a35c5a97e14e0ea294cb1461462a8a110a3144187d15224c4d8b512e204dd)
(br 105
(k 7 24 0x608679261d4338991222244589b15e27c5586b0c515e31c7085594229c6089328c24c4f8992543046317235c3746b8c11a21a24a8ab08d2e4638b32dc14a609922ec25c3e83c8c13b4638a716e2fc5499611a12a5b8af19e29c5585f1926a8e5)
(br 85
(k 5 18 0x2dc35c8517e2bc548a50bf30c6485f94211a2b45f8af14e659ca3b45e85f1c23444c8cf)
(k 8 25 0x3144d85e976214548ad14e1766d8910a117e24c4a8c51b62b4cb0dd1262146596e14a2f45a88912e3745f8db2bc22cb308516e2d44b8bd1961ec204bf13a6183e89b14e30cd73944c8cf0c51222dc2348313a3a46d85294616a5e8b115a1aa3b4729921065d8728b11422f4c30bd18a7085088715a3a43b8db11629c5a8b1186678618d508d36c5d8b71d233c2ec9b0c228c294e10e12b458876996578384c50de274508db19629c678c92fcc10b918a11a5e89d0d612e528d70cb2b433c728bd0ee0841f86b13a2dc768c32bc09b32c610de0da3e8a914e214598c30ad3a44e87499e0ce3049928435cdb0bd1ae36c298ed1762dc4f8a512e518598c513e05c1082d17636c4b84507e19c3b8a317a14c458a71da5f8578d713a30c5b8530e22e43d9a204f15e30c5b8bb3a44d8bf19e36c548d12d433c508bb04622c6186717227c368a90be36c528d71a22fc56992384c7)))))
(br 111
(br 116
(k 1 0 0x0)
(br 110
(k 7 18 0x6c84d98a2b44f86296a2dc458a91ca19232cd10c92e42bcd50b919233c6c8a91aa2b47291216e32c334cf1523447292615e3645c8d516e538628a91725980ea658d119a4584d9ca2044a85793e3144c8648d91ac5484b88112a618688c31161f4ab1aa5882b49b0ee1926b8a71661d42accb1aa2d4c7)
(br 107
(k 7 20 0xd32f4568b71c22d45189d0ad15e2d43186517a648698a32ec2ac354d11c22d42f9321d43845f8bd16a31c8513613a31c478791362145d8bd1a62ac4b986102314a516632c24c24ccb15629c57866966264518e113a21427447986394a104196e186598bd14e254478bf196294d9)
(br 101
(k 8 25 0x3c86299229c7084705d1924f8649b618a34870976364668bf1a218a4d82a4891665a8688bb15e1d46c89f18a4a8458c91b218c3b869136254c30c50db324708a71a21923484b94a27c2a8d912a192618449661c23e86c8a13b48f08f17e2f45a8a707930c8708f14a3142185f0da2ec618952c42bc4f8d109a09c298911161526d8b316a14276868962254618528892fc2fca71a64e86185897a1dc30c951b2384688bb1521763b4508a91a24f8629661225a8cd2e41c21749514e2d45283d8bf2f4598538bf1d4618e50e536c17c438a111228c578c3172254b12ac1243a88b1761ac4f8b314618a4d8a71b61522d44a8412bc558368be678294a11563845e8db1262ccc7)
(br 95
(k 7 19 0x1b61b66a8bd16e2445985e9a633434c8b09530c2bca30db17a4986d96a17a2745685599a1cc618a914619a4d8b1364176394c514a16e5e86d15230c5699208b2ac23cdb16e2cc2ac5795a1ca5d84a96a324e118e162394448d51b218c384b70be162618b50ee162698438b12ec4e8c70d53b46497212a1563548913a17a5c8910d529c4d8770db2d4548d905f1aa628b719a31cd1)
(br 89
(k 6 19 0x2bc4f8911b22b43a8d30b928413e6a8bb21419e488bb29c1acb70ad25c2b45d936176638578cf1c22ec6a946186224328a716a354678bb2f4728768d518a2ecdb0d517224c6c8671422f4cd)
(br 83
(k 6 21 0x3d0b921c3c86513a2d45789b16e2ec244698cd13a2d4579a217a3a86888527c2e4588cd25c20c708b531c2f4639421b42c4569b239435470879152344509b615626c698af1762d4ed)
(br 77
(k 7 30 0x7b12a16e33c3b82f10a25431871274324d118e28c668230ce15a4c88f0c92a4558750c51922445489d2c418a618d119e4b8bb0db2d4284a50b11926c8619aa10a284d30d1394354668b519220c16e508b121c528ad17631ced)
(br 71
(k 6 18 0x558d30e10b52ac578bd1a66885c9922a4668a30a136c6c8750b930c324cf0c917a3543685b1261ec6d8c714a33c6c8cd16a344c50c317217a698a10ea294284b50c31b6558c71b27685a8ed18634c678b91c21d4bb)
(br 65
(k 6 19 0x5e86c8b717a648a50d115e7083498e1ec3844915219e698648e11a21845c82d1222ac63885126264ad0d133427c649aa18a1725e8ad30c274528d51326d84e8bd1d4314ed)
(br 74
(k 6 14 0x6a8d918a36c708b71860be3146a8cd2f4314750d533c2e4bb14a1b22dc358a51a624c578bb18e30c2f8a32b42ecb5)
(br 53
(k 7 18 0x559c2156578c519a19a314a30db15e4c87092215e678b505c8c713a6487519a1425893e1923446288516a31c2f9260d92e4c305b9a230c3a8c719e5e8498773543142d4428a31166186295e2dc4f8c73b4314bb0d118a2dc3a8cf1b624c6a8ad1c23b4d3)
(br 47
(k 7 25 0xb10c928c5682f4a31e43d8618de116448cd0b90529222e4c534c364af0d52ac2e4c71c21b65a8648579b62c4728bd11615e70830c971d4384850db1fc30c791722442e4870c3264548d90c917a518b50d91c25586298e5085085c9a6384558d915a334d108915a5d8528af15a344cf)
(k 8 23 0x2f42f4c92e4678459a21166a8458ba36c498354b915a2bc4e8db126324c50c913e24c278ab18a2b4c708b2045483703b9aa3241923b9a22046d82f4773842e487097162568648fe192344728c31aa1ec628e61566389215e162708c518618a6d8d91565087089317a2a4558c31aa25ccd03b9c2244628db13e33c4e8e512e2acb70bb16e36c508c52d43846c8e517a1ec628ab1aa274398791d43446c86c8c528c3d9ad13a36c3849f0e131c558629862ec678344628852046392616e1226297a15a3644e8709423a86896a13e2e43e9aa1b615a708c51aa2d46c95e298284db19e2043d8b71562ec5a8bd18a274548d529430c5b8ab1b618c438c50c527c24c21c451ca204ad0ab264142558f22a42e4668c528c284b5097172364530e51b65785a98e2eced))))))))))))))
(br 109
(br 114
(k 8 24 0xdd06d384558af13e35c284558bd26c3848d1962cc304559521662f46589b1ae2343d8dd1823e82acb93542e4354ab0b72b44684298e32c1f8d708d10c32ca915e1826e86c99e0d24f8de1561526e8cd13e35c578b314615c6c8e124c18a558b1166374518811c231c790b111a32c709120f22344f8891b2314314e11464b86297615a15e35ccb1aa2dc4f8c7176538478609ba2b45b86d13e2cc6b8669c22ec6a8c51b2388608a71aa5284b8c117227c578ad18e294538398a517226cb30c120cc3)
(br 108
(k 5 17 0xd3172254528bd19a2046a86996e16e4d86599e2ec6185692e304688bf)
(br 105
(k 7 22 0x1d233c6b4dd15612a668318ed3041e4850e118e4c84a93e1143a4b70630f24083c91219e5c8539aa0cf182768951c23743046d07514e548d516c1aa749361421da518dd1c25986785797a13c558b911a254538bf1ba3845b8e918e3548f0e92ec648d1)
(k 8 28 0x3841266592e224418c318a1fc5988716e35c5c8579da354cd1761c22dc5c8b31622f4748dd1523143d9a51862941b8991aa51835c5093a1e4579a30a60f4648950ae374748971542dc9b0cd27c0925799e1da19a18c6895e0f4448a31721da658769621da4c87696614c3b44e8ad19e2643987f1721b4388a11bc6b88317a24c6e8588a517235c449d21da6a8c91866082343a46f3043a47508a25c688ed1c22ac5e8cb0c62544d8b71865f8558bf19235c6687315e2dc5289713630c6e8e131c3a46b8ed1c219a3c8891061c23a4850e11d23b4548de1c25f86592e0e63b4450e12b43b4c30cb32431cd5176304670e91da24c4e8af112344598a116e26ca7))))
(br 107
(br 116
(k 7 27 0x2f9162c45c87712228c2a9cb0ba24c3c8d50b526c4a8650d92cc3649d15e27c5685e83694e2bc3447f04920c5687509f2745c877162608498b11aa1823d82c8c90d64e8498ee1624a8768ca0de438508c62b424ca70ed30cc70c12fc3b4618a72ac3446387b0a73645588f0b916231c930ab2bc3049b0b522c6589934c2f4cf)
(br 105
(k 5 15 0x344648a71b2154588ab1361961764c88f16a30c649da16a4a8c116e2cc668e5)
(br 57
(k 7 27 0x568d50d13b4458b7132334338b309e14c428af17a374658659823243945789f11633c688c9196708428bd20c32c6e88507e274568b7132184769361c23045797e1aa3047085f0c220c6e8bd1963244c8cd1c43b4b50991622e45e8c916a214668b73643546c8bb122184538d11062d44c8c917a4a8c5)
(k 8 25 0x6c9962145889f0792bc5f86c94e1f4508951a27086c870996344538af17621c5f88515a3546687516c558931361aa142608950a132c6c86c96a1b220ca50bb1f42d4bd0932bc4e86093e182354910418ab354b90d522c364a70a711a569ca1ca32c24cc70792bc4e89119a2dc27883132324ed0a71262c44688713e12c5586505c9c22fc608cb14e72862922196304990e12dc4d8cf063962172728831362d44c9da1b2648cd1aa5186c8cb1423245b8991823446a96619e1c26c89d17a2cc4584589d3b43445c87092633c5582b0ae18c1787b0b93642789b0821d46088316a2f4659ca1b25f86c98a264c3))))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 23 0x3643a42a9261aa5a8b118e254354b71462ac3a4c513232c668bd1121fc4b8c31a2324598dd)
(br 100
(k 5 18 0x2b433c751822ac2a8651863843b8a516e314658c712a3446a8a3)
(br 104
(k 5 19 0x508b5196748ad19a2f46282f8c12fc3a45715e1d2408749b21143b8dd0cd13e2d45f8c3384598c7)
(br 93
(k 7 25 0x3a4d50ca29c5f86f0bf33c4488d13e3046687717a32c5888316625c15e2dcad19a1e45e87d16a708678930fa3a4328a713e2c45a8ab19a768748d91263b45e8ab12e618224af116364208bd16227c4b8b32541e4608d51b2628dd)
(br 102
(k 6 20 0x7499e35430c5f82896e234578a308a14c3f87916a23ce10a91ec4f83a84298211e5a8b10e629c619da1da628609661c26e8ab)
(br 98
(k 6 22 0x14a27c5589919614e6c88915e2c4368bd16625c50832c578bf0f6528850a62f4208990de14a598ab0bf08a4f8558b6768b51861aa4a85699e1aa4d8dd)
(br 89
(k 5 14 0xa517e1ba518cf0bf384374b50a32446a8950dd2dc5385e8f21da358ab)
(br 71
(k 6 19 0xdd16a33c3789f0ba1ac488769861da658af11a1b233ce10912dc1b4950dd354558bf0c314222c538950d62945f86190227c658ab0cf2dc7086a8b51462a4568bf244e9)
(br 60
(k 5 12 0x32c748ad07a3845f87b1aa16a28c709ba17e354b10d916a558c7)
(br 49
(k 7 22 0xe9354294bf0a61ec4885f9423043a46c94e1d26586d12e0ad33c5f8bd0b127c364cb0a928ce10c116a2841f47718614c3d88305e12c398cb0b127c28c910bf1142085e95e18e2e9da15217e769ba17a2dc5f92a08932cab)
(k 8 24 0xa31962fc218b116e0d4d38471aa1b22c4e11561360d53a4ad17a304284e10e92c4354890b529c3287086527c2fc550e932c3a47f0b515a3a8468da2ac29c608770892d42b46798e13e559da1da20c5587f1421cc4f8e13745b0b11464286e92a08a17e7686395a29c3b8950ad14e448810ed2c42fc288811821ac1a8dd354304550e90cf1127087d0c11161f4ed06b3742fc538b2142338679622d8638cf0733b45e8b50d2354d48d90de0f43d83f1ba1441988e05e3542b89f15a08c5e8470d6364364bf1ba19c3283d0aa258458b51463743e84513e6582c4ed19e4887687315e3742383d09e2546192e1da304678931ba2542384f1aa4d89a1da3044b87697e1b25b87499e15a638af1463544a8bd1ba19e1d24f8d9146708708e92a4a5))))))))))))
(br 103
(br 116
(k 7 25 0x728728951242d85f0b10f4278a30da1ac2bc8b0a91d4598bb13e2b44c8568a90b21a44a85316e2644f8b30860923686b0e219c5199a2e45283b8b115e1a25f8cd1923b45c98229c18222c5b86f14e2e43e942192498a90e61c4358cd0cd1ec5d98e0610de508469661066485097e27c688518fa15e4c8bb11e3b45293a1922fccb)
(br 94
(k 5 23 0x182294318950de2343b8c70ea20c5c8b318a3742d4671aa3445f88b162334578bb)
(br 57
(k 7 24 0x1660ce6c8e50ed1ca2a44b9923541c2608b61ca5785f8d9184324c70c91c2418658d5374394548ed28c304729361da3646e8b3234364708d51da374c30769b22ecb90e127432c648e117229c750e115e2747299a1963646e8b311a27c2f88b16e3042c89b1723886a8cb1ba2cc4a87d0e21ec5b8af2d4192658e11aa3045c8b514e688c5)
(k 8 27 0xe11662745688d1922ac508bf0b929c3545f16e6c85505f8b91ba6c8548ba1ac2dcc91561aa4185694e1b25d9da28c3285c96a2bc6289f1361860a121ccb1561dc278ad0a10c3364970711422948b0cb3442849f0cb18621c528a315a4e832ca91923446289d1bc374648d13460e4278650de164890c92344185197618a588364b517e6a8528469aa408528dd23c364588bf1ba5b817e549962c45d8971864d9ca14a2fc4d8d51a21944c89d1162bc224c508d14a5086590e29c2d426ca119628ced0ad1da5c9821823444f8d51922645a8a911e25c538ed1b22e47098e18613a2bc5f8a11027084e976132628b90c93744d8b316a28ccd))))
(br 101
(br 118
(k 7 21 0x304488e918a2b44c8609c2142384750d915e4d86c8971c25c8468e11fc394bd0b93542e4a31621b23a4688d5172314708bd2ac31c4d92612221c558d91ca1ca5087717a28c5d8c52d41e49f09d15e294234d91362d4508e513e5f8c3)
(k 8 33 0x8b0a12d45386f15208d2246386d05e2ec258730de11c478a31925e85094a1921f4ab0bf0a13246385b194324af0a73343046c9360de6885795a13a2ac638431b215c608a715a1ec3b8cd136628598570e6166528b50ca0de2fc1f9520f2558438d22b4234c106531422cbd30ce51ba2645c86083b99a3444a8dd0af1fc374630af2a4254ab0ad19a374d50d91d4304bd0bb1825f8668d923c304a50d91223145e89317e25487384182708c518626c6693e1123343949d14a3746288b1660e1334688931ca478338b50b517e2ac3f89b0fa7294e1563346c8a917629c5f8e12bc334b90c527c2e45086f13e3842646d0fe0ae19a4c9521ca4984696a639d21560d12343987d10e26c31cb53a43946f0e917c3a4af0d930c274bf19216a4487b0d92e44b8bd0d9354364a50b512e31c598b92846e8619c2264b70d91562e45f87d08a3246e8d11121bc3c89313e29c568c517a304668a3176354b1))
(br 99
(k 7 20 0x17e3446484698616e4e85b8de1863447b0bf2942dcd50851ba568ab0d117a162648ab284e51b22d4364548b116a29c598c31a2162364ab17e186304b90d910a2fc4589d11e20cad3b43b42844696611e5885895227c6184e8cd1222ac629aa1da394bf0d519a0ce6c8ea15618a6a9321aa2fc298d91fc23c6c94e186334bb0bf3042ccb509508d12a354931561ac22cb10a12745d8ad324e905e9da2c45c8c519222c688d51b24b8e1)
(br 97
(k 8 25 0x354354c516e0bd314af05b9423186c9663242cc670d51462ec1783f0ca2dc5c8671022cc3c8d929c689c22941e46a86713a3446c97e1c24f88b1361aa1b2374a710e2d41a8651662c4508af1061ba6086095a16c4f8b71322fce90d52a42a4354b517a374748d11621f4508810f222c5d8ab0ee2945c9da0c93a4708d10b52dc324650d116e378a708514e364c108d26c2e45b846982498528c11a24b85b8b91923444b93a1c2304598ed1723a4558792b42e4538a51765e85b8c11922accd0890e128c5b89717212e5e853936334568d1314e5)
(br 95
(k 8 29 0x18a2f45b8d51621bc24c478b10da1dc4689f16a334518b90aa2a45b887192284c10e11aa1b4378b1182538ab1062944e89b0a905c912608499aa20c384bb0e12d42f4a70c126c2bc354bb19a3286686a9c23248b0b3182254448c915e294dd0c116e2f46498a728d10729ba3541262bc4e86b156668770de10a2ace50fe2dc5e8a314a354c50e51ba5385b8da2ec548a10a915e1022cc548573045b9c22c424c508bb344e90b71ba314648ab1a22b45d8871666c86c8af0463142acb91763444687b10a1b4708a90ee1ba3545d8b31523846294621c214b10af10a3145c8a915629c378b13a43a442942162274274cd1ca5b8288d510a314748a31ba2c4508bb1c21ec4195a294ed)
(br 118
(k 8 25 0xa30d13a46289f11a2d45389b0c51824b8a505490a364ad08519a488dd0669123140bc9f0cd18c5d84693618a648608fa182688384a31d22d45d8b6182548449260c118a668d123c24c538b51a24e8a51563946c8608bb1a2324970d91ba314d52bc344728d919a2342ac9b0d9274378750d92942b8bd1322b4498d51ba418748bb1a21d42f8dd0d11c21c42187514e1bc4384c90a2f4c10c924c508a513a2b4284274c91822ec438770b66c8688c11b2728398dd28c3446e88d18a394ab0971b2334d52dc3a426c5085c9d26c8324a92b4348708a61c2518bb0609ca4f87291a1b2538850c1314304304b90af3a42e4648ce17a418d91521d2508bb18a668a50d90d9334578ad14a2acd50e919225c284ad374b3)
(br 57
(k 6 16 0xaf0e90e92242f99a3542bc749821ca318709461ca294d90d92cc3a4578b73244b8598c11461842dcaf0fa2146a86f1c26e85b8dd1ec5a8c5)
(br 116
(k 7 21 0x892bc5a8a10ea29c2f4478b93944e8688be15e5883a8539022c4d90b715e3044a8870c62e42e4b51ba3944e8498c91b2334318dd35426cad0cd16e3946a8d91ba4083a8dd1c2539761aa1566c8b118a1946094a0d53344e8d92643d85a8570c93942348f0cd3446e8ab09f274708a514e364224669020a326c6e8a71d42d4728d91823386e82f95e23c558a519229c688d93143946c8d114a374708c9112284b71321b2334d52cc364a9)
(k 8 27 0x234c11222944c85b0d22d44d8a315a2c45c8cd12a2a4688dd07089b0dd2cc4888d09b19a6882c8f617a378488e1182508bb3943846e87d0ea18c4d95a1265a89914a3244e96e1ca5582e4569ca2f44d9aa089384598b51422a44c8631462ac384d11923546e95e0e11721666884d9aa2b4324af0f61ba518c5394558cd17c3946885d95e1a26e85d9aa3246b09b0b73546e8cd3642e42ece11921943587b0a63345189b0499822946687b1223442f8a10ba23c3489b1322c45c8ab1aa628d9066374770e5142274298af0d21ec2b8b514a3346c89f12626c344ab172354a7)))))))))))))))),
(br 116
(br 118
(k 7 25 0x44897106284284a918a1a62785096a1962a86295e2745e8a3081156314468750de27c4d8551462d45385099e608b909917e2e4478c317633c7088114629c3e8851822b4418af31c2bcd508b176648b71a20a107b2a43e85717a304af16e0ee21c9b1a61a6528750de15e4f8910b73245a86b0692ec5c8c53342345a8970ae2ac5883a93218e5c85a90629c2eca113a28c5e8cd04e99a5b8a91aa6c8b3)
(br 112
(k 6 27 0x668528cb1a22b4971ba2844f89b106244458a316a214588314af10a18c4d86293e2944e8dd16a6084b97219a4a8c90bb2dc2a4870af1a26985794e36c3f8b3)
(br 110
(k 8 28 0xeb0a13646d8589821d4364810a12f45b88b19e25c6486c99a07f32c5e8c30d629c3948b0a71ae32c630d91f4304810ab2a4294a312e2e42c4bf0811d625c4d87d1ae274b70e5324364cd0e517e334cf0ac4a83785a8d932c558db1ae30c36c618d7304264cd0cd1ca6485e8831ae5c82d8a513227cbf07d17e334cf1142f4d50bd17e32c618a709e35c4a88919e36c6c8971223248f09a18635c508ab1922e46687f2b41ec358a1196274678c90cb3345c8c106b2a433c8b05b9d6628759b63c8b3)
(br 109
(k 7 20 0x1520751467590a2bc3e8c918a0bf3146498e152528d512e1563ac4b9b215e2746c94212e3ac6387b19e5684e8a916e5d85e8cf1c60ac6589718a214488d51764586788b1ae31c5888318a6086c8d510a33c608a916214e508af16e698b3)
(br 108
(k 8 26 0x1e44d8c716211a4c8a90cb274378e515639c39cc50e718e1a4408d706a20c548991ca5382f869976314638ab10239c588fe0c318e628d71d6274738639aa394408351122c49f05f14a2ec738b11122a4ad0e50de304368831322e42ac6097635cbd0658bb34c4b8a70f620435cbd0fe18e5586396239434c9d0e52a4688628699ae31c688bb304738921aa39c548e513a508b30479a615c758650ee154628791ae274548a114e2ec518811ca2f42f49b1322cc638e72dc2dc528d508126c5e86f0ab274548830da2cccd)
(br 100
(k 7 21 0x29428cc11d631c2e8638da2c4618c51aa2ac1c4618a718a2f46795e1962bc4e8cf182354358ab1d63e84a8758b5154688b92b4394638c315a33c8f0b53345986897617a39c284bb15632c618d50ce314688a71664d84d8cb12228c5a8a50cb38c358d118a18e538718e722c2d46589619a3d8b30891021ec528b318a3446a98618e6091a06b274668e71862d4458c51ae2f4718d114e2ccb7)
(br 89
(k 1 0 0x0)
(br 102
(k 8 26 0x3946391a33c54835096244284579321366886509b2ec1e4690a11322bcbf0738b726c468fa15e264738be1a6394638eb1761b4d50990bb354698e511217c398d113427826caf1ce2444c98a1ca5283445d8c72742ace51421a21dca509d2a42745495e13a17c2a8b913231c4f06d1522bc2a8651226288f32c156688659ca314274e70de31c2fc8f11234c678871463045d8d51063a826ce71b12dc3c8cb17e1525085b89a1ce2fc308ea1964684d95e15e5584d9a20de5197a38c1a2338c51c6244b5)
(br 98
(k 7 22 0x16e32c638234cb2bc31cb10728c7234428af21c38c5c84d1b434c910cb2a438c6395a16e32c638ba1562bce708d304528368af1ce38c7293e1c615627ce51d4214578a91860845a89118e2dc5e8711ce538548579ca38cbf0e316e3ac618b5122294a30e317a39c5b9a214e18e5580d0f239c618ad1322745e8751362c4548bf13e154528b91a238cd5)
(br 96
(k 7 16 0xe7162394152579c61c65e8619162fc5c85886f1ae14e5f879172194cf0e514e5282d8a116a15e378bd1064d83d9762ac30c39c2d89b0ee2444693e2945f8b109b33c3d8ab1766985388b13a1425f8cf11a26c328c30cf2b45e85e95614e7285f97638cd1)
(br 94
(k 5 15 0x32c1a4538bf1a2354eb0e522428c579a50da2747388914a2d46b9061ca478759562dc29497)
(br 88
(k 7 25 0x35c6984d14630c318d516a1aa2b86a90220c31cb91361aa4584189710a2bc34cd517e32c448d733c19e658b20c732c7585a9a626c478d525434ca51a217e3545a8d71465485f8eb18e728638458d31862ac851a2358394a110e30c5588b1aa164ad0af102738e3)
(k 8 24 0x2ec30c34ccf176186728eb156142136678e327c5295a15a458710d308b39439cbb0c31b4718678ad17e2846905d9a62fc9108515e4e88d0d32ac284578539d60ec2588d17615a5587b099244c735431c4e85697622c4286d12e244758d70ca1c44d9121ca34c6b8cf1061bc5388d19631c5f8ea28c142758cb0eb394284ad0c32342b4278da1ca4585f9121aa519a214a394b70cb18617e6789508219e23ca110a186538831aa0f25783b946186568294d317e28c7290e0e50de678450ca4d81d4cb1a6354ab03a97e354678b726430ce30d125c2ece71ae5487182fcc732c34c510d73ac35c910cf22c32c8f0cf1cc33c6b90628c34c9b0e535434c638e520434c678d610a5687295619633c234a114a394568a327c3545f88115a3086a9ce5c8698bb1962a4568871321fc1fc5b9ca1a22649718638c39c6588514e1426998e142142638d3354b5)))))))))))))
(br 118
(br 112
(k 6 16 0x3146d94626c5585c98233c1b2248d71b6568bd14219a5f8518b930c2ec5583b84698a608c31262845e9960bb194728c10a230c538a32dc6e8b3)
(br 89
(k 1 0 0x0)
(br 109
(k 6 24 0x9114a0af1945099a19a3d8619060ae354449562043346f1622b42bc670cd24c4b8668b726c42866867186142458af156264df0c31fc16e508ab0cd25c618e72ec5385497e33c2c42ecc134c28cd7)
(br 101
(k 8 26 0x15e2842bcb90f21cc4e825cb936421cbd0912d41d4cf09f1224d86c96e16a4985a8c73541e44988915e3144e8d916e264e5037972264508d91820ee354910b913c2945916e3e87298612210e638d339c1125c8728d3284608ce15e6885c85a9ce38c364cf17a34472868986354a308917213a6c8e51be1725a87b0732844f8d32fc2445086314618e718d91a21aa1f4b917a1b24c8930570f2204d30d327c3145d1865682885b9422fc738b50c51ca498d119e5d838cd318a2d42b4c711a18e7383e8c530438c639321ce4e85a9461be618d11aa1566c96216227c738c50c72e4398bb1862b44b88b19e2dcd7)
(br 108
(k 8 30 0x1aa39c6783709a1ec418dd11231c568b714a13e6086090a16a3045b8ea18e6885892213e33c6090216e5e8a90609a639c5f9561a62b43546884f18e16c6086d0ee5b8ab16227c738a926c182508b712639c4d94e1aa5c85f89d0dd31c738b71aa5185389f1362642d89711e24c3043c96e0ee568368621ce3d8b50ba0f2308568fe2a4bb0b71ce21c26c559421425f88116a398558a113e2e4518771521ecdf03c91e2f4488a114e1b45c8d10b21eccd)
(br 104
(k 7 27 0xaf14e558511063744c8c31922e4588ad1262144689d17e2941aa518b1096374618691762b4c70bb1222bca11ae1c66285197a176548318e717a1843a8691422ec618e33343547f0b717614a4c8a918614c2346f14624c2949d11223c2bcb9192314e5)
(br 93
(k 6 18 0x1926f89313e2dc25c6b86b9ca37c638a70ee38cad0e500f95a698df14e31c710a531431cab19a0a51ca3143c94237c5b86f16219a7389f15a204428cf3045f8dd)
(br 85
(k 6 16 0x5f8a137c638639ae314678e30b134c354c91ba1422f43a88b15e33c738679463542bcb914a132418791ca37cc1)
(br 81
(k 6 20 0x1ba2dcc114e31c4c8c310a2c44b87f0c737c418e507d2fc628cf0c717a37c6e8c538c1ca5887b11626c418b715e6b8d5)
(k 8 31 0x2d8a911e6688110a1dc7287f13e35c638cf11214c2582dc4f8f60c4468739020b737ca112e1266b8458af29c6799224411e324d52d41ecbd18a3745285e8c70da1d45286313a16c4c88b1aa5c86a8a917e27c258310ca1bc3b87f11617c288d719e31c728bd112374488df20c31c5c96218e3946f95a3042b42dc5c85399233cc10a11ec31c7908f1c44b8a91620ce1e45f88b15a6f81c4c717e23c648fe1821426f95e27c629c608b27c2784b0d60d46b8511321fc588a11121426286f92e2f46787398e374498c304f94a2f46188116a374468c119e31cad0c91422b45a86b16231c3f89311630c5e8b61be578bf1ca6986686a863304348ad19e1fc588b510a2f46184088915a294479be374638608cf10223c208930fe7040d89711a2bc458b10f214a25c5a85f116568619be31cd30679422c4549ca35c9b))))))))))
(br 114
(br 117
(k 1 0 0x0)
(br 108
(k 7 34 0x3149d28c2b8c11aa2042687106a22428c490ea38c2e4718d525c30c608d51942e46287513638c730c51724185c9261ae4787095a186688688811865b85c8db12a35c618da1721365b9421725885c9ba1825585399216a0be618c909b2ac3c83d96e2b46b99639c2dc6a8c116232c5585b94e1522f86494239cbf0518433461bccb106284688b11ba2ac6d8ad1ce678b3)
(br 89
(k 1 0 0x0)
(br 112
(k 8 23 0x18a4b8811423443786f8c51422d4bd0811f4224c90c92a44286d8c316a2fc5d8d70c315e31450932324b90bf1ae1dc4f8a325416e5c8bd1524d8688d72942dccd0bf1923444d8871ae36c930d71ce2845388712a1ec5e8890df2fc628db1522d46696223435c498a712e294518310ee26c4f88d1422d4568db19a324ab0a513627c6289911235c17c5f8652542ac5d0c52c46f849885234568cd17a60830ca31321dc4f8ab14e1866b8e71762f49d0589722dc2089b11a35c4a8610ea1523d8a509b1e437c5090610635c8705b27c29c990b72b42f4771a2274d5)
(br 104
(k 7 22 0x5094620c2dcd50af1ce538538d51ac33c739521323245193e1ce4e8608e71723a86491a31429cb50a735c2e4254c915a27c5b87118a234538dd1425d85194a19e1326e82c9722c43f88b0be23c378a71522542c4c516a162468a50b135c33c9d26c284648af18e2742bcad0bb2245a9961322c4348891726685789f13a31c358cf0ea0866b86b972314c3)
(br 100
(k 7 20 0xdd28c628e719633c37cbb0dd1964c8cd0cf1c65486e8cf1ce2e44785f09a578518dd304234c70a91122747194e35428c6f8cb0be3545a8e31ec2646f8c10be274308a10fa29c6a8b518a2ec9f08b06f32c5a8bd1722646f84485097e0c43386f17a2645a94e2a4668539c6498548a715e284628538e618a6e8cd17231c459561961966f84097e27c5784d18e1f45d8cd09f304c3)
(br 92
(k 7 20 0x39c5b8811be17a628609ba1425f86d8bf22c1b64d99a17e3346f8c5132388518dd2c45a8970c124c36cd50df0bf3746389912e36c588c516a718508af19a1625f85a9c6374629560ca2d44389f0de1ac448a10f2274638c51ce36c6e9761761fc5a9ae10a35c738bd08322c4d8c717e2d4c3)
(br 88
(k 6 17 0x39c6b89b2ec6e8c514e1fc638af0a10a61143188115a294458d51ae37ca30e72a466826cc11ae354568628db18e538669162ec6f9561ba5f86d8bd182314e3)
(br 84
(k 7 18 0x6d8e715e2dc628ab09b1ba608770c120c288d505f0f6304718b71aa2944d8bd32c3049f05f16e5f84d8c115e3346e8ad1466783c88313a2046585297e1643149f0cb26c204ad09d1bc4684d99e14e39c6d9826185f8a51c62ac4f8a71b65a8d7)
(k 8 27 0x5e8ad099146146448439861bc6b84492e18e3c8930b717a4e8738dd20cdb0a51ba3a84c8af1ce27452996112264cd13e186318658db1ba1d4668ca2fc30c4b8dd0da1c46598a15e32cab0990cb30c6b8bb1ce2fc9505b8a532c498dd1b65a84c9aa16e2642b4bd1862fc2fc970bd3745a85f8af16a498658bf2ac27c5a8dd314e30a70b71565f89b1b632c2fc8d0a735436c9908d14e6b8738db294314ad05e8ad35c32ce719e618618d714e3543749915626c5289f10639c628e617a718df03713238c388dd1b6224738ab18a20cb53043045d84498a33c4a8d50d52fc2943c8bf0c7354518db32c3041eccb18c2046d8cb12a354498bf2dc33c294cb0e61f4669321326e84486a946578538bf15636c3886395e24c4e8dd38ca1))))))))))
(br 112
(br 110
(k 7 25 0xcb16227c448630da2a42a42a4cf1c65b819e5496e2c44c8a11161a6298b21b638c3e89b0ca3546786d16238833cd325c32c950d314232cad0cd20416e6997a1a636cb50cf3442dc5a8791d6274518cb18a428b915616e608c90b139c6b8b3)
(br 89
(k 1 0 0x0)
(br 106
(k 7 20 0x1c632c618b51ae1265084f8cf22c27c438d71ce34c5293a1523a86c8cf1c63f8549361e437c2b4d91c65c84c8cd2fc24c34ccf19a5b8284b50eb2dc618cd0c2274348e71562b4a709312a364418ad14239c5c8d714a588348ab0e239c3c8ad1722dc618e31b25e8738d91d6628418a90df24cd1)
(br 102
(k 7 23 0x6d95e364658bf0af19e2fc930b719e5d82b4cf1b22f46d90628c294d11620af33cc50651be264518c51024382ecb73ac1d4408df2341e4678bf2442b430ccf1962445f86d176314730a510e3443a8c51824e83b8bf0ce33c6c8b11225086185799e1ec5f8a11be2945e8a31d62dca70568ce2ac618912d428436ccb14e314618b70752045a8618df26c1ec6597e1965d8a31a24b8e3)
(br 96
(k 7 24 0x19e498b90de32c4085d14a20c2f8c30ea2541f4628cb13e254558ad39c15e628cf1721844d91215a27c678aa13a2c45d89b0e220c27ca50ad2bc5c9ae1ce64806cd72d427cd309f18a1c6578a30fa2147587196a2a42d4b11565f84a97a1c633c6b8c317a39c3146b95e1265184f8bd2d42fc679725b8df)
(br 91
(k 6 15 0x4988912e6f8b90c50da2546f8bf16a30c4f8bb15a758758cf0d716a698bb38c2e47197a093079324df14a32c5f8d716a408e7)
(br 81
(k 5 12 0x629d637c6c86294e1b2408e70a72fc37c588d92a436c6b8771161d4308950f239c9d0d938c2d4d1)
(br 76
(k 6 27 0x6f99e2ec4987314a2d44d8c91ae2446d8d314214c3d8350b615e568678bb27c34ccb0d330c35c6f9b21923ac5a86318634c9d0df0bb35cd10b538c2b4c5)
(k 8 23 0x2bccf1a21cc488bb32c528bf1ce1965e8ab10a26c538b107512a22c6984a9a22846484a9721622f8d70b91762fc6b91a1922fc770a1172578578b11a626c6d88b1423446490a1961e4588db1a62bca50931a22545087714a324538d91ce5e9be1726286f8c917e21c6c8eb0da3146d8e310212448885116274698c312e5a8678cb10e19e5389708e1425e88b1a22542f4a50d32d426cb91861be34cd709d314718eb0c301d9a6678e314a2f4688c51b6364af1ce568538450ea1f44a8a910a344618a10df39c5287b1622d434cbd1b63146c8d720c32c6b8bd0cb314558e716226c5388316a14e2ac528d11860d42a8310eb19c6d8b512a21c648d71ce568850e70ab2fc688739621ce3489b0bd1723444a87f1021a4730b91d64686d8bd21c6b8528eb2d4648d937c5d)))))))))
(br 110
(br 89
(k 1 0 0x0)
(br 117
(k 7 18 0x1b629c32c930cb2844489b10e2a42a4b703493a30c2b45a98e2fc688a727c36ca30753145c8428af14215a6d8a3152528498831b6254668b91862fc5a8a1152314b108113228c4a8bf2ac1cc498691a620c558389462945684c97211654845942314bd06593a2b4d9)
(k 8 33 0x132438bf1062546289f1b62f4688659561c6508d7136698731ce2b4538338db15e34c688c519e264538b931c324558ad1c630c2b4af0d520c324c50af1a24c88f12239c3146594a0d6344638c52e4539be0a2192578871c61226185092e3146d89914e1be5589317e194418cf0b635c5e96209337c618e317e1be5886f8e318a3885f90a20c4d8c917a2ac5c8e73643647393a1be38c4188f0ce0d42e8ad12e26c6185b09218c3b8b712a324538cf17e2f44e8739b213637cc70e31ce428db1aa518688ab15e38c4585517a2fc6d89d0c516e698d91ae5484e8e7037c9f0ac568a312e2fc5e8ce2143688b1a636cb5031c28cbd30c5489316e17e6885196a1a45c9ce1266a8d313226c628df30422432cd91622a4364830c3344364810d127432cb50c33142fc8719e34c37c488d11862bc6589d2642c4a51b638ccd)))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 22 0xa51aa2cc32c6b8470ea2ccb71021ac538d10b7224344b10a52842dcc915630c678b917a26c568db)
(br 75
(k 5 19 0xf22c4558bf16a718a70e630c6b8531362cc678d115a2f45c8df)
(k 8 26 0x9914e31c6d89f19a23c598cf1422fc2dc5287b1062c4718d71962ccdf0cd1aa2346c4c51662f4588cf1a22b45f9d63c82c4e31922445f8cf1ae32c5989f1be6086d8c916e38c304a50b32d42fca30bf2046786a9d61c63acd70c11922cc950eb18a5d8fa14e2fc688a316235c5e89508637c638a519e2d4598c91826183c8529c62fc6781e4b73ac3588f10227c658d716a1b6618d10d23048906596e13c358450d737c508d118e354648570b6254518a71862d45e8b31824d8334224bd1962546884737c38c9f19233c758b316a28c6095610616e758bd11a1ac3988109f30c5083917624c4389b17e36c6a8a316a2cc6097219216e5f87114236c4f8b11aa2b4558570a63446689b08221c658c319e2e427c4d86b1b638c3e87b13223433ccb12a324588830b13545582d95a2f4689d62cc9d05e8cf14e2dc5a8ad106354528c53ac274e30aa10c558d116635ca9))))
(br 106
(br 117
(k 7 18 0x15a2a44f8308a92ec2ec7d0671cc5a8c107b264618b303893e2b44d8a11822f4738d314a2cc9d09d16634c8b0cb1ce35c5a8a114a1ac5999a09b22c6f8b51422644a8d3166588438399ce24c3e8b31a631c5a87396e15e6194e11630c3f8710b2094558bd0ab254348b10d72a4648b331429412c9317623c458b51321765385d95220c31c5d9862ccd1)
(k 8 28 0x7185597227c678931922fc4d8718a130c628339b62cc2c435c3e88d142688931c630c7389b1b6314599166f85b08b1421e44d8c91ae2dc7385b12e1cc678cb15e4885c86f91629c6d85913224c24cd11021be4686f9ae30c2ac469c61be5e8c916632c5b8970f25d89d0af11a1a2508a715627c588cf1ae37c1645d824cbb1a4188a90c21e4408b939c39c6f8d71862645599217638c6f8aa1862ac5389f17e35c498cf2145989b3041be5c84583b922738831b61925384a8a72bc2ec658bd24c2eccf0c90e717638cb90d232c5b8db1d4214658bd15e36cc50851262f44d98214e588c31a717a5f8b334c19c498bd1221245b8350da2644589d18226c658d712e2cc4385d9a636cb50d314e33c658d10ca144438991422cc6189f0e62c46b8bb16a36c7195a17632c588bf1ae33c618b513229433cdf16636c7199a1421cc618cf10a3145988313225cc7))
(br 104
(br 115
(k 7 21 0x4f94a1ac5a8890fe1f4668bd13633c4684d8af14e2a4648c715624c20c7d0c12941f47f17236ca306994a324448571022e41ac49982194638639363345196e17a3043e8a91262949d0bd13e1d634ca712635c2e4bf0d72a44689b19233c750b519236c5b85c93e1a62f89b1461362dccd09d2346799618218e5f8d7136324468bd31431c668b915e20c458bd142588b3)
(k 8 27 0x608af09134c2dc6796a30c599c61a630c5d8b315e244c51322ac4d8bf0b52f4668a90af0bd35c35cad0d31d4648558d329c35c510c92645186b93612a35c8d04a956548a10a10de34cb709315e4185e84714e38c678c92441c65b972039912648e317a29c568b119e32c8503a9621565e8ad1c62e46d8831462dccd06713633c288d72d419c6683a9ae1c4648db0d6244538b516e5f84998e314df0e319220c4689f0f22bc66857176104598bf15632c548d32742bc638c916a28c558bd19a1444d8d717e2a4a50bd1921b45c8bf0fa0ea2fc698ab0fa38c4f8c90da4a85392219e4188f0cf27424ca90e3182528c30df0951b6324af18620c4786d152568568932ec24c28cbd0d21743e85b15222c4889d15a1bc3688f14a2fcb506733411c4a9420d629c6788d14a334c50ad1922545386917624c5a8890ea2fc6f98e2cceb))
(br 102
(k 8 30 0x2a4cb0d72c4304a716e1ec648589362e413a6592e09d31c678a9244304698891262e46489b16c32c608c919c1d4408890b93244d8b11ac2c45b8e611a32c638cf30c2346b87320c2ac30cbb2f4324609420b114e6084f96e2b46586598e35c8f03d9522744986598e33c6b89f28ce71b62fc528990b907716a36c4b89518e6584898a16e52839c6d8d318625cb11521ec4889311228ca113220c648508c91722c462887186164518912b42a4a70bd1965f8659ae156142498c310616244863093324538a317e1362ac990c935c2c47b154599be126162658bd073982538659422646484c8b72fc36c5e8bb0e65c85d95a18239c4984107929c2e8a115a32c2ec6796e0ee36c4f8991963784484d9b63887b154077204bb13e2e43e85b92a1bc6d8a127424c5d89d23c35c738cf14e2945898a19e618b33ac2b46b88910231c5c89f162314258690ee264658a117e2cc528bd1b6578e3)
(br 100
(br 89
(k 1 0 0x0)
(br 115
(k 7 26 0x38c588c11221824f87d1d616236caf03f14e3d81f8aa07e5a8478c722431c9309a16e1146389715e3ac36cd312211e5a8a514438c3b8c71b61543d8510522544089f17429ca305387e2849b0c715a254538a505211c6f0d31c6304758b11265485b84f84d0ba204358a1116608af14626c758c718c304588c70521bc5486095e2dc2bc811723a8638a72fc1366388914e36cbd0569a6678c5)
(k 8 31 0x2dc608b90e21f4538a90cf34c24c6096a16e42831cc12b44585a8a528c2dcbb15618e5e9c635c32c4f8d70a62244989b14e2fc578a316e244c513215a2bc2784d13e1e4518911162ec448b708919e6286d8ea1b65085b95219e2ecbd0cf204314b105e95a538d70d71ec1946b87511a4783988f1b65f84d8bd1622fc3789f1a62e42243c84117e25c6d8458fa1d4c505f98a488629522eca50d317636c5687519635c6290a15224c5e8812d40ce4998e6f85f8b71a62245d8719ae30c5c89918a31c950e315a2d436cdf13a2644d8a90af2f438c6f98e1ae2b4448c711a2643a8a32dc2746d85b9c62c45297e0d624c698e315226c2d98a11e31c4f8bf2eceb)))
(br 98
(k 8 27 0xc717e2ec3883685d93e1d4b90c119c3e85b90a1fc2aca31621a65a9c6196548ad19e14c6b87189d2f4618b31222bc33c30c5c854906224568af2f43d8bb0fa35c5b8619b61b65f8678d614a4d85c9620ce638b51666f819ccb0bb37c548b915617e13e658bb1ae37cc10549962f45b0df18e2b47f15e172618b339c53835c71926234328850a30752bc4283894e16c2e99e1c63587190e1565682b4d71a637c911521f435c5688d39c2aca118606f8ad24cd71ce1be3b8a71a62a46194a0cf1466f8e31362745397a0de3046b8e31862b4638b91be5885b86f0c337c539762cceb)
(br 96
(k 8 31 0x5d85e98614a6387913e24c5a8bf1461a613a548c332c31cab08914e50835cc31cce70c313e5c87395e234678990c30c61d4478290622c45386b14621c3489d12636c6387397218e508cf17e1864c85095a0c72b46d8b717a33c8d06b1462b4678db2d430c4a85a97e2b43c8a30b71c45887395215a5c84a8f62ec5509512212a3a84f16233c5d9a67189b0d714627c33c8d0cf29c408990fa24c3a8cb1a61a635ce715a04c95e6b87d1262b4db0ad1c6528478a72ac32c29ccf1b638c568d72a41166b8cb26c32c5a8698d72143c8a515e1ec4689315a174738db2c42c4738a72f435c738db20c16a658d315a36cc33ac598df)
(br 117
(br 89
(k 1 0 0x0)
(br 92
(k 7 17 0xad0db39c528df0cf31c31c6988b38c33c6f8c71b437c738cf1c64a8ab07396234c2c4c71b62c86f8cf20c51837ccf1b629428ce71565e85e8df18636c6795219631cb504f9962dc6785b9b61cc36c6790a1c4528b515620c519ae19e32c618db1561e45689d1ae1d4bb)
(k 8 25 0x458738de1423285910a18c35c9f09a10a5399e26c638a515a36c0ba6786f9c62645d8284e331c1d44c9b61be31c5a8231b6208930db26c31cad1a60f224411c8b1a6658518df19624c6d8a51bcbd0db1962b46b95205f2d4568cb27436c22ccf18e2dc558bb0679a62c82f4df1762dc5287f2342ec6f15e17a36ca711e27c3e89d17e224618c218617e7186519e04393233c950a61a4468e713e30ccb14e2942f46794620c32c930bf0bd28cdb0bf07932c4a8832a469839ccf13e36c9b06599e2a44f8af0f62f44c85114a38c6d8d327432c6d8df13e38cad08d1ce24c4c85a9462b4528bf35c37c638d713a1b45f8cf13e2a431cdb2ecb1)))
(br 115
(k 8 29 0x33c638bb1b62dccb1062cc176699c615a36c5482510623c3e8cf166348d70b315235c2d4e319425c4a8b315a3082d4df15a3f8430b31e438ca10b91b62cc9b05a9a631c568d72940db37c598ad32c639621c6578a70b328c2e46397e18e2ec278c31ae36c128b30f229c578a91a64e8284448a9092698b10ca2d4518448509722d430cb137c34c358c31c63d8638e31b635c298e20c7284bb0d3172224408db2dc2dc6993a29c5997a1721a6718b113a28c598bb19631c850b706f9a631c598e32f431c3f1361c434c9d10a32c37cb11ae1f4750a91622e49f)
(k 8 32 0x12a7185e8ab15e5f8b71366f838ccb294538b308b2ec0bf37c4a8931765c8b314e1a4639a60ab1a62e43b8830d21462acbf11e25c578b314e2ec6397a3c82e4e318e2bc698bb16619cc30b31722bccf06f8cb2f4b505d96e4e859830cdf12a264409c6134518cb0bd2dc2986f8cb1762c85b0fa23c4e8b513629c679ae15e37c6189714e27437c5d86311a1ec2587d07616c3b85d0c234c6189b11e29c6789f12e28c4e8c735c598b52b418e18e658bf37c32c690bd1c44e87b15a17e55838cad11e2944f89b0fa31c659ae18e5b83389d15e34c639861c6678ca0790b732c4b8931220d4458af19e1544e97a34c4d8a716635ca902bc478bb12a7187b1421643484a9961c61e43697e6f8619461be548ad06731c3289f0df2944e8b51ae29c5989b19e58832c38c3c97e2d44b89318e26c538b31725e85e99e2744c8570be2dc5d87d1ae34c750b913a2b4db))))))))))))))),
(br 117
(br 115
(k 8 29 0x32c5d8a90e2324528af1b629c618ab17e2dc2bca31a615e0cc5b96619e0ea284b918a1bc4087118220c588a70a31a63045d8922ac618bf04904936cb30d119e35c588a71a636c518c31662bc3b0249aa304c90811b62ecb70c309d0ce15c178550de234b11723245a9961a22f45c8a516a314648590ae1c46085398632c558249661a6478bf16e0d12a4468851aa28c598d316e4f8220ce344cd6c40de4e8bd16a2e46285d99a25c248598bb19c2746319e1665788f1a215229cc10b32ac2ccc30d12fc27c679a617a6483e9b62f85d85d9ae33c6f86f94e17a4885395614e578bf0c128c618d31b61b6648f20cb27c62887136344578c31b60d65c8990b71cc678a30fe2cc89023ccb2c4678670f61be5e86b166344438bf16a34c304c90c928c2f4db16e1fc669161162fc6989d1622bc628d7196334ad08b0ce1a422cad12230c3d88515e23c698cb1522dcc7)
(br 106
(k 8 24 0x2a434cc512630c24cbb06f12612e6295e3045a8749561263a4a705d952324b70e915a2ac5d8990ca35c338af1961265090e15a2ec6590610a2bc508931963843787f18229c5a89e186314578df08929c608539062ac5a8b722c2a4568dd1d21ec508e110e34c910cb14224c558fa16e2a4588771763047084989d29c31c7d02113a5a85699214e6f93e16227c6386516a29c4383c8992ec4e8df2f432ccd0c504b95a6585496e2c42b46517a1f44c8833643a4618cb10635c6082493e34c25cb70b73240accd0c52f45d96610a244568dd09e20c3a88b0a61f43a4419421664485596a1665e8598830d63245e8af24c29c81182688ed)
(br 101
(k 7 28 0x14e324218e11861bc4785393e1ba368630dd1dc398648d61ba498bb0a738c37c6e88f204374b31521ba6389716e0ea2dc5399e0f219c5d8731be14e5f89719e2641d45384a15a548b30ad12e2cc6f8ca15a638630de0ea33cb90971922ece906334c2e49d09f304bd05b9b22ec388a30fa2f44b8a11623047199a18e2dc6f8cd35c1ac1d4418e922c158cd1ae19c608ad1925a8ed)
(br 107
(k 7 25 0x3189b06f1dc5f8ad12e37c488528fa18a438bb14215a4c8b50992ac3146c8b515a2fc5d90206f0fa3242f9025885589329c2dcd30a114e608588cd0fa34c4696610a16a6c88712e3243e89315e194508b11662fc324d30b52b46f93e15a18a6f8971a626c5a98e14e1fc608c91026d8ed)
(br 99
(k 6 25 0x294748df0a61ec2b89b08b0c915625c5895a34cbd0a1194448678ea29c5b8850649be3a44d88f1a62149312217a38c428c31be24c508e916e33c670b919238caf0bd2a4598588e93142b45e8df16e6e85e8dd2ec708ed)
(br 90
(k 7 20 0xbd1b238c344c90c123c4c8ad0ad2743848b0e3284364b90b724c324538250ca1f42b88115a1c4418dd0f66286e8c5112284718a51322fc519be0bf17c19ccd13e13c558930e22945c8d913a678568bf1c22647188730c24c4f9d21ba33c6f8e32a4768db)
(br 91
(k 6 19 0x5987499e37c7087086911e21cc51c61864c86c8e32ec3a46091a18a24c428b318215c558911b21dc32899324324bf13e1b21e42fc851262e46d83b9c2668679a613629c4e85f9526e8ed)
(br 76
(k 7 18 0x19e578b31da2742eca10ee2a46c8689ba32428422caf1b214c3b8ed1d4364618d11562845487719e5f86785c94e38c438db1da374bd0ad17e324718d91863b4a50df0df33c398dd1b619e4e867192362688d91da4285f8a71da698518e31da2eccd)
(br 83
(k 7 24 0xc50388d12f4628b133c4385e8b136c3f8608af1b6344dd0e91865486e8b61b630c7d0e927c3a4ab05497a5d87492214a24cd30a919e0cc3789f1a20ac2f8651a63645d97e172708e313a17a2fc748db13e2c45d8b31ba6f8ed)
(br 75
(k 7 20 0x1921b6698711b23840c928cd33142fc6e91e18a468569121b6668b90e91be6186f85e9d2334708a11b26786783097a558618cf0ba2ac6988f15a3a4598dd0c53846c95e15a37ca90cf0e1314668dd1b62fcbb0d31fc688698df1a223ce3)
(k 8 23 0x30c6f8af1362e426ce90cf334344749261be3f8c91820ca3a4678ab1420ca5c8c315a36c344bf1121be718ee0db2f434c3395e33427c6795619e548e10e12fc3a45f8af14c1dcdd09f1562fcdf0cf1bc36c698ab19e4786685695e33c5f94617e3a46f9621a26c41589315e2c4548d91d2598588671d2384698ad30c850bf1621666e8e11b619e6f8608d323c6486f9c618636c6795e1d23746f8c911e19c8b1b211e30c5f99a528ed0930811b22ccaf1a21dc3747199a2f4698528348af142344a317a17a6f8a933c0b32345c95e648ed3142f43289f0c93a41dc628bd37c5988f1ba19e668db1620ea5f8ed2ec3845e88b1823a46d8a50de1fc4e8688e32bc3a47098a16224c648e11b63a4df1a618a26c698e115a3446f9ba3b487)))))))))))
(br 115
(br 114
(k 8 19 0xdf1ba3145c86295e1ba478cf19234414e5e9b61122b43998e19e13e23c3d8670d6688bd1b62a45f8c92cc2fc2a4dd1562ec4f8b31be1726d85e93a224384c715a33c2dc5c89d1422a43e8c1344a30df1c20fe568c514e274638cf17e2ac648c130c668538b71660f24b8549163622dc8f0b52ac5f8559821661ec5592a04f29c870479523784684b932568568810b3274478c1156224679220b3324608db13a2b4a307116a2746f8a92941745298e2eccb)
(br 111
(k 7 21 0x678b33845f8a118a3a42ac338951223a43f87716e22c508a32ec33c668e916e4f85b8bf1d24d87498e1d24e8458710ad2cc318a30c22dc4d8bf30c2e45d88718e27c3a89b1ba22c668c50e66583f8cf12a1c4658bb1323a45087d10e27cd30c31aa334384c715e1aa4e88114e10e27ccb0b3314528e92c42b4528991422a4578b713e28c4a8911122fcdb)
(br 105
(k 8 24 0xbd0450966883599212a6b85e96630c3445990a17a25c99196182528ad0cb0b32b42b4609461bc2cc9f12a30c28caf18e768768bd1825486d8d719a12c358e90ba1944f8b712e1e4428a51a22f83c82b0ca3047486f16a3341c85f0e20fe2bc6b1962b4529720c22b48d05e96e214468871522cc459aa02b2cc608688c91662f8609da2bc5187f0f226c658ad0db2e46184f94a5384a8bd19a304508d7019264388571362e4598cb16a5d86484394a09c338ab15225c4d88b0de2643c8950da0da5c8b5176234598af13e35ce30b50a31026487719a3543a4af0b31c6428970579923a4668d526c5d8318b32e43a49f08f2f4cf)
(br 109
(k 5 15 0x6709b22c3f87915e2dc6589d1a22a4374a31322e4418c5)
(br 76
(k 5 25 0xb13445d88911e668578be1b4334a918a15c5a8ad1c22742eccb0cb1e46e85799219a618a517e204718b3)
(br 89
(k 6 23 0x648b71623a43d8e11861a2448bb1c60be628439963b41b44e8bb0fa3746892e1da17ccf0ed16233cab31c538d717a20c5c89f)
(br 83
(k 6 17 0xb62ec418e90cb28c3747913a2e46183b8259967184f8611466485d8e31962acd288b06e1ac748be18638c6890a17a2c4648d51a22ac973044d8cf)
(br 93
(k 7 27 0x19a38c6e8d51961cc5f8871d210a618718ea19a38c5e8951a438c610e927c304c51220c135c6691213e5c8658ab12e7086a8b72343a4658270d219c768dd1aa2fc9b0c11c22845c94613e30c6e8cb1da35462861136234790c11c232c308d711a37448952162678b50cb17e3346e8c31c21da5484f17a314c7)
(br 99
(k 8 24 0x718519822fc678d10c33242d4608769125787192e1a23242fce31862986493e182324910ad1a23d8558e2061324688e326c708618e113633c718be0de3246e8e6122146688e108938c558c319a5b85f8e1136628608b725430c22cb718258871855952152154628e31cc4d8439462742ac430ad18c5b8e132c2c4608a119e1ec4f8618da31438c711223442bca917e13e1b43885d12e1eccb0cb254668e123c1742d46d19a2bc2a45893a1c23e87088b13e1a43d91e30c324ad0e31c26287097e33ce9)
(k 8 22 0x3a4558cb11e2b47682f8d52c43a46892e0cb274690b1314678679923742dc890ed17a618588c318a33c7689517a2e46488913c7199a19a274678ed15238c1b8e114a5188b17e1563743a85196e35466855942254588e90e935c2bc6b87b1467085894a1da5c89d0b11ae2a4c30af1d26285289d09f1ae1bc529522e422cc30ed28c4b8ab1ba1ac5a85712a344cb0d10ea5f86599219628c708b90c62dc284c31621424284788b2bc1743247d18a4b89d38cc1))))))))))
(br 113
(br 111
(k 7 28 0xbb354548dd16a1f44d8ad0ea24c34cb317e17e3c89d13e2dc588458dd0e52e43289b0b52845f8b130c2fc374b9224394a3061906678558a51da24c618a91ca26c6799612e2fcc70d535c2fc6189d116156658a315a31c5d8b516e2c46797a0b12fc638cb10227c35c7112a2746a9b215e27c318cf0a72ac2b47d0961946a8a30ad2843f8770952d42d47513231c6b85c97a688e9)
(br 108
(k 7 22 0x2b4538e11ba1c25e8750e51ba588629661c229c6e90a1c251829cdd1c23f86993a13e2b4c715217e2f4b70b715a3745d8db2d42dc6e8e122431cd10bd17e3946583513a3445b8b52ac3746586a96e38428cbd0ea2cc2dc9f0b7304688db18e4d8548c90973145a8bd0811965b85b9622cc6385b98218e3146e92615a6d8628e111a2f49f294264428bf11e21c598d112627c4b8950bf28c1f47b0b71c4378890ea234d7)
(br 105
(k 8 24 0x6f124314790a32846e85895e1ba3f8c90a133c354529561da3146793e15e468d70c931c3246a96e11a688498cb1021fc5083095e5c8638d523c3b425c5f8ed176628cf1723545b8d13042bc2bcb70b732c27c709422ac638d72a419c6086097e324638638e612a2c4458e112c1eccf0ed2a42548f0fe09e2dc9f1aa3686b8a314a1666e8c51da1926086b91e1ba4c84a8c93543145b8a119e4f90a1462145386a9262bc5286316e1343048f172344558bb1925a8e5)
(k 8 26 0xb916a374518b314a1462ecd70d718a2dc5e93e11a6486b8c929c15e508db1ae324970509722dc930a319235cbf0e91162ec5b8db0ca618528c91862fc2a4bd11e2b4518618fe659ca33c4d85c8950a126c6588f0db2947287b1a23142f86d96e15e36cb50db28c5885b88f1da64836ca1126314748a911a2c49d04396e3a43e8b314e36c5489b11e1725786f1963449704b98a28c378b70c5394458b52fc1dc7297a1022d4254af1aa1dccf09d0851f4218b91d20fa59887136344508cb16223c5e8cf30c2ec5884698a1265f8af19e709820a130c438e518a2744d8d71462ec2fcdb0d72b42fc578b913622c618a31a22a44b89d27c2d44e8671ca4c85d8c31825b8bd0ad0e9214498a310e3045e83796e2fcc90c917a17c378b515e30c428b333c2b4ed1c26382bc2bcb90d52ec5f8d719210a2fcc30b927c3246193a3742d4ad0a92c4e517a3b46889919e26cab))))
(br 111
(br 116
(k 1 0 0x0)
(br 101
(k 8 31 0x9711a4e87910622c2b8890ca35caf16a1267687f1022a4598579c21125d87692a1262cc628449a25e83997e0af284628bf19234c599621662f4628470e61a4578791622d42b8bf30c2cc3999a1c213e648ed0b63644a815cc91ae20c4b98a1624e84a97a3945a8bf2942542545197a27c508e105917a648709662d4384d1176334b90950ce29c5f8cd15225c5a8a51da19a488768a727c29cd70a52cc618db0b51a4294e52ac1e424cc91762046d8b31b22a4558c31c2678678b118a12c418a11a20a24d8629120e6364810ab24c29cd70591463248703e8a114a5891a19a598d33742fc5e8d71c236c4e84387f17a224ab16a374c7)
(br 109
(k 7 25 0xcf0d931c4184d1ca2442b8812b4438bf1622dc3649d0812a4768a316614a384688a719e2544389f0cf334368ed0fe244204679a604534cb3152394850852ec294ab1860d530c5f8d31a238433c5f8c51766485692a1923846999a0cf314791ca31c2fc5988729c9304099e344698bf1762cc618951ca2ac6c8ed2bc354668d3102274438a71522ac4a8b704e93630cc50ab166518bb0bb224a1)
(br 105
(k 7 24 0x17a2944b8810da1f44385c8f62bc2bcab14e1c42ac628c316e374729420f214e5c8c91ca4283089512e20c388c60ab2649f0a114e324769361ba1466286310227c728bd1aa29c5b92618a2e42f4c91063743d85e966172578b71ac29c5b8c91662fc5d8a11ca1aa4989f1ba4884b8379661aa4389f1562345b8c32c420412a5e9722c44f8a7106374d10bb1161c4cf0af0850de568770f6344344499420f6358d710e0ae5b83d8fa2ece1)
(br 97
(k 7 20 0x568c519a3742cc6f1462dc6385d8c71ba39448871324244458e50f21cc678af132348578b325c2ec628791ca3d86a95615a2cc5d8ab10a3f84897e09d3b4628dd2c4354628bf2f42cc6a8c51ae2ac5f8b719a5483b8c90d51565f8d717a33c629b210a0a22fc1d8c72f4648d91aa3142acbb13e3b42ec5994233cb9)
(br 93
(k 7 23 0xe524c6a8c91ae1ae5085596e1ca628ed1661fc6789b09b1c22cc6a8cf0d72ac4a8ed1722c45f8ce1563842987513610a688ad0a21fc4889f16e2c43549317a314768a10c53248b0bf1c22c43448711a1d43849b14e2dc508c50b919e6486895a156768709ae57822cc917228c6b8e11da638dd)
(br 89
(k 6 18 0xca1444d89915217e768cf15e2c42fcc509b1c26389f0a9374394628dd2e427cd50dd2841aa338b13342dcd7)
(br 85
(k 7 22 0x2b418c7097e33c5785f8af3b43b4530cf27c4087098e1162bc359aa1aa4d89d16a17e548a10730bf1943f8670d227c5682914e2846c85f8912f4d105c8a117e6a9ca1c215e15e708871525f89b1023b4489621422e45f8d11462c4cd0731b22c4dd0af16e28cd7)
(k 8 23 0x1aa3145b8354931ae3343a8910ee19224c6b8951625385897e17e1d43f87710629c991521624f9a218a3449709333c1925684596e2a44a8d70b72945886b0f617e35c4a8dd14a2c4a70d719a4f9b21a22243c8911da3345a8a91722944f8b72842fc2e4a71aa1ae4489f19e1523245e8cd1ae2d4830a72842fc5c8d113e33c7b0831ae29cb70b919a2bc5b87b17a2a4a50d12c4e10578bd2e44485699e1d4628324d12842fca51ba192374b105c9ba2fc4f9b21b26b8a90d11727085f8e11a24b8ed19a51864824cc91ba334d10a32f42fca51ae364278528c919c768b51c26385b8709922c46a8890c91c4408a10d918e33cdd1520ea162508cf0632bc548951223846b8bf34425c678a50a2224588dd1461ec3b8a91ae2543f82313231c5f98a1a2384548cf3343746a96a3b49b)))))))))
(br 109
(br 114
(k 7 25 0x2f4538b11663143b8b91ae38416c570a71ae4186e8c11fc20c709861ba35cbb0a51c23744884513a43820cc32dc1066b8a727c224568e11323044792e19a1826b8dd1621c4248bb10633c458b718a3986e90212e35c668a913a658538dd172384678bb16e35cab0731ae21cd50bb1823145c86905e3645b8d50852b430c5f0c31ae6584c99e3c835c7f0cb264538c51c21c25b86689f2e41fc538b7354a1)
(br 108
(k 5 16 0x1c2314668c912e34c6189b1722ec608b713a19613e5c8d33a4688bf)
(k 8 30 0x35c284bf3a43b4910e123c658348e12ac224a30891fc384b108b18a3b4708ee1462a44a8ab15e12c248371c2208830c11da2fc408f218e3b44187915e4e87693e2b43b4429aa18e5b89b1a21d2384c90af196384970e90e91fc4883312e1245189d15e2c46a8a91122b44d8d11c23b49318608319c5087913610a2f4b719624c578ab0b715632c349c21466e8284ed15e28c628ab1ba24c9d13e31c32c628c11ba0cc598b11aa2746b89f1a24b8cf0af0e133c6e88f0f231c4e89f1aa56850972324cd0ed17e2cc338c309335c558b917a324438971ba17a3b4649d2204638d518a5d8990324ad1ba2845e8a5136314e91da21c418b71aa538768b11663841a4dd0f218a4b8a70e131c374639521522547b0cf244334ab0ed1d23b221c8513e2ac5d0c11f43a4810749da3748f0952dc2cc5f8b71ba384bd19217a384990933543a44a972344d3)))
(br 107
(br 116
(k 7 21 0xb10c331c76848966164418ab0b132c234770c120416cd11260ea1a22f8b314e23cd90c70c73b49d0d918e2745a8af1462785093609f3047f0d90d91e45a96e0c116223c5f18e24c438b91561542789b0fe2344a8b734c36417cd316a26c6787f1a24b86189b11a24c3f8c11962dcbd)
(k 8 29 0x122768dd11a224278a510e25c708af02f9862ec7088d15627ce518e1a613a2ece515e27c468b518a3246e8ab0af3844b8921222d4770c72845f8638e51562bc790ed26c3a8cd2b43f8830b90852d43786194e2c420c510d22fc648bd176374598cd1a22844d8d318a2bc4e9820ed1ca1ba708579821824186197e14e6787696a1822c8ad17c17cc509f18417cab0ed1ca20c628c10c26984f1362043f80c4e509f384588971ba10a638618e11cc384810e52fc30c4b0d92d430c590d92cc4d8cf124384a10d9324314cd28c28c678af1a63b4b707084c9762ac4e83d96a27c3e87f394628b71ba30c648b33543b43545a9ca30c398cf16627c2343f8cf18e3744f89b3645886c8e51ba29c509762dc18a4c8b10fe2e45b9a61ca33c7089f1a63744d8b115e6085a85a9ca33c608b72f4364c9099334cb))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 24 0xd507712a4d8a116a3145f8a510e28c658ab16e31c6687f192264618bd1a22bc598dd)
(br 104
(k 4 10 0x3a4558c117a0f6708dd16631c6c8c9)
(br 101
(k 6 23 0x5087d18e7688f1461bc608bb0f6164548e10e9334294b31ba18e384ad0b725c3747697a1da2cc7498a09116a2942e8990d6768a117e3846e8a90a93344b88f1c46a8c9)
(k 8 28 0xd50d52b44a8b70bb3342a4568d512a3648509b2d42042fc5099e254548b51561ec6c94a09a354d189f1163645d8e78852b433c7715617e6394e748608a91760ee14a498a115e2dc4599e06695a6788b1fc22c7d0ad25427cd909f19e2542a4678a51321fc409aa25c618a31765384f84097e5e9c208f083284e91020bc3784798e3623e8748ce1d22b84a8ee174678851562443a4a705498e2aca30952f4248478cd0fa39821ca11562c4284a70c213e5487f08e13e668c71462ec4698210a0d2294cf12a29c638bd2b431c1ecad14a1b4993b4304348d509f162428bb152092578529421d2618991b231c678bd19225cc50e109109b2b4609da284354cf0a31c231c79070946354770fe30c384b70e1334629ba17a14a374490be2842c8c510a334358568a112221c518c118a14a548a718e2bced0768922846489b12225c6a8b10ee4c85e96e2acb3)))))
(br 103
(br 116
(k 7 18 0xe51162dc5f84b94a2ec648c30a229c17c2f4c315e6084b97216230c6498e1761422fca5192172638ad1ca4985f8c91ba2c45c8a713e2bccb08d13a3744a8d516623c568751962dc9b08b16e30c498ed0e226c5c8a720c0c91bc30936284428690ce27ccd)
(k 8 29 0xed05f9da32c4588f3644289d1522ec6887b1661a46e84112e069374e51621b23545b85d83293e2c464982152598a703a8ce2ac478b12b4688a13841ba728ed28c0751dc2cc85142224568b1394498e114e528658990bb384608b911e294588a114e3546e8ed30c394688469922a452872962224374b313a1e45c8a71823846c95e14a35418a498b711e1ec3c88b142234429c225c578751462b44e8b31a23749b0d50c33b4648b91b225c7098e15e374558951422d45d8c517e18c3b87296e1ca658579aa24c294ad0a21c42ec6e9da192364970d53845c86c94e0a515a7298626c830b51ba2345f8cb12e22c5d8b11a2354bd0a91861cc3f88316e3243389d15e284598548770f624c2f95a0af2b45f9321562c4648c70da17c3988315a1ec790851d43845f9aa1424f85f8d2164384dd0e13645c8b517a28ccd))
(br 101
(br 118
(k 7 23 0x509ca364364a30c114c1ca508b21823947f0d91bc638930e122c3b8ad0a12e42e49d0e12ec2e4509362f42442544187f3643046c9ca0af394d50d927c364708910de2e44d89e1ca518bd2ac364b10d90ce22c7297e12a2ac488631ca3a4638bd18a5a8294e516a2845889b13e23cc3)
(br 88
(k 4 9 0xd91ba3145e8a31823345d8d5)
(br 77
(k 5 17 0x9f14e2bc5f8c5086344618b71ba1a4528c115a28c638d5)
(k 8 35 0xb71522bc2d8831b21223188f0f62ec364950cd3443c85a8d13242fc688ee1522dc8b0b70d92bc648fe0ca518608d50c92ac5b8d9152538508649565285f9120d12dcb30b31a2388528932b41ec6893213a6286687b15e17c5b84892e1dc2cca709d29418c430731bc2982244915e28cab0cd304334570b710e1dcc517e61829c488a90822fcc316e1523e8811aa1865686498a5e9ca3745c89f06899a3646487f0d927c3e84d1ba23c5f86697a17a3c8344972ec254870791765b8a7384234274b51c230c548510cd1ca5288910223c2dc6688f1bc23cdd0b52e43347288f314374628e515223c7094e1b21162dce5112314498dd11e29c688fa0a50f25b8c527c19c528c51ba0ce5a88d17230c7b0c519a3645d87b1661b24f8951c21ca4095e11a11e4f8669ca30c5c8c514e374bd0ab0892a4688a712e23c5c8af10e2ec4f97e7485b8cd0b7354688d91722944c8a31822f4708dd0e92d4c7))))
(br 99
(k 8 30 0x4587314219a5a89f0f62c44c85595221c518bb0a12dc334b90952cc3e828489146334438911322c44e87f1262e4c30e92fc608d11ba3145286a8688a31d221c3a471166304c90e91fc3e8b70b33743745b8a5192166619563143246086523c3a4318bb1721cc3a8951665f9ca1765e8339b215a1a2668910cd2d4374bb0bb1aa2b4668b52643446c8bb2542cca50cd23c294b70e23042d4bd0a52c42bc6a8b11d2394388bd1b2559da146354568b713e284629361163344e8dd1824b8e1)
(br 97
(k 8 22 0x14e344c10752dc324870b71a4344bb0d12b4628688c918a2fc610ad1723243c9321923147b3945889b11e3541aa5a84f98218227cb70c12442ac5c9461ca334ad09713e57811a609ca2bc5696619a394648a30d92ac578b91ac334d13841ca27cbd1061b26a8e11922c4578c51661fc13e6c96e08a2dc2f8e119220c8f17e2b4e904587f1363245f8a736459869106264568cd1a2274499ba19a508668b30bd394448a916a2946a821c498d10de2ec5799a508dd1562e4ed)
(br 95
(k 8 23 0xa31761266a8831661c24d8871562d450982324318254e1334548bd1a2294374548ab11a294568bd1aa18c5b82a449845314688ab1763545c99a2c4e9073192384518a914a2cc334bb1162b43787d1622aced0c129c0a213e6a8b70ca1cc4187115a102598bb0992aced0752c46089111e25cd90c90ab29c3d8a30a722c5d87119a1aa27c12440956324234a30a325c538cd15e7086a90608f234459660d5324ed0e916227c768e12a4126608b10a629c708bd1da284378d52dc1c24086f11e3246e8cd31424cb50c10c52dc6a86e96229c5a88f364e5)
(br 118
(br 86
(k 3 4 0x192284548e5)
(br 87
(k 7 22 0x2e474870942668950e51922a4408a114a628ab1ba3641522e4a11921b4278b7132244608a7156394408931b26a84a8dd16e6fc468a12ec1fc2845912629c3c8811ca3544c8709721f42749512228c558479ba364650c11d228c4a8dd1562d4408a713e3946c91216a384338b70cd3246a8b9102374538d926c2ec648e1156364d1)
(k 8 25 0x21c6298213c4a8d50ee1aa244ab0c11ba518384649662a44c8a11aa2343b8a33942ac930771aa0dc5c8b11922f49d095192374688b111a2243187d09e214628d50ee2a86e8f21b228466870922374648608911ba254bb0ee1e47f04e9aa528598c110e33874893056344728a318a3646a8b10f21dc6e8c9156378728cd2d4364224e11ba3445c8b11aa24ca70e91ba3544f89316a1c26c8e51463348b0cd0e11ba608d51461aa46883162182558a50ee29c5a87926c3342cc708dd1a21465e98219a7286487090a4885e8e12a43345e9061c2528668b33641e44e8c10e63445188d14e1143a85f1ba448648cd3542447294219211e3045d8a31a26c8e111a3544a8e52acb7)))
(br 116
(k 7 22 0x21c234688c53343349714e244568538d1394394a50cd354334559b21aa2d4728710fe374244af15a19a7086a8e50e23745c89513c3846e9121c21366a8dd18c3845c93e097394a70dd1aa6c86c8dd1aa409761923846e8f21ba1661bccd2843e82945e9723742944699a244374bb0bb324588669a20d133452891162448468b1112324529661ba3346b1421721ba728c91d425c5d9c25b815c468bb2dc728dd1a22bc4d8c1162314a9)
(k 8 28 0x449c2728ad16a12e3046698a19a6887f15237410e6e86f0e62c4348a10d12e43e87097a2544889b0c51a24f86899a274384b5192294b70728c12ec6e84b8e52cc384cd14a1ba648a60b7172334bb1922b46e8729a25785d85d95e2b4508e13543241d4971ec21c314bb15a3443589b19a1ec6e88f3641165c8e119a3643d89d14a26c598c91ba558388e10e52d43787d136194668709823643044789d1662642f8690fa26c2b8b914a2c44f8d53143d8331ba3b8728ad13e1766a8dd1a21ec374ab15e294a7)))))))))))))))⟩

theorem closed27 : ClosedState 28 238 (Nat.shiftLeft 1 27, Nat.shiftLeft 1 210) := closedAll.1
theorem closed28 : ClosedState 29 238 (Nat.shiftLeft 1 28, Nat.shiftLeft 1 209) := closedAll.2.1
theorem closed29 : ClosedState 30 238 (Nat.shiftLeft 1 29, Nat.shiftLeft 1 208) := closedAll.2.2.1
theorem closed30 : ClosedState 31 238 (Nat.shiftLeft 1 30, Nat.shiftLeft 1 207) := closedAll.2.2.2.1
theorem closed31 : ClosedState 32 238 (Nat.shiftLeft 1 31, Nat.shiftLeft 1 206) := closedAll.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1.H3 := by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H3.result
