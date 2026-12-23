import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1`: the innermost unequal reflection pair
is p in [100, 100]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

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
theorem closed99 : ClosedState 100 238 (Nat.shiftLeft 1 99, Nat.shiftLeft 1 138) :=
(br 117
(br 113
(k 10 29 0xbd4c4af87b09f08f24c4fc7096e2643d8c319e4dd2513f28e4dc5295f1422b51d2864d49d92d23227e4cd2908e97a3b46287b2864646193b48427e5b8c3276a782a2aa97a2d41be8e85896a57c23a5889a96a3d8bf24226a2345490e27c9e8ad09894327a2951d2f53b18a3b43b44fa4a17f27c5644f90e2e46096b16224c768bd24a4652d0a197a0c92b5250874b49a8b50ad16d2342b446aa257ca18568f627c9a8e14747685298aa386083a8c52844f8b515208d264ac9492c46f92533d1f11d1470c553cd72de2769b89ca3e1ae47c4f23260c5c45e9192523849a93b18a9e8a12ce17a3155928608d3245e8930d72e42e4648a197a3853d0bd2843b4d11123148c8ba17a38462919192908968c118a294768e11650e23b4a493d28a1f46297a27217a428c116e648f218a5c452ca281be4f9a22f53d1da3c83c9764d42451914b27a8e8d757c1925b48f8af28634c5b8e14945a8c5145564be862aba23e9689292d18a35d4b0c559c5e83ca6a4655705ea7a14a3b4ad1ae28a214529352e23b46b97223a44856a3e3142c227ea189d94537d1d0df5c49e8ed18a8c8c92c41435946f88524a568772ce27a5e93713523237c9288f294768a398a1326b8428b297a1929288e94a24aab852aa24cc4752d0bd5d49a9191da1da62a3e43a4617a1624854d05ea9a2c47b11f69c545930c91624856b16a19226c9d88d2f2584aa8b689b4dc5fd1f4742c4990c916a1928e91e26e628acaae0aca9a21c90a5a24ca28145564875343c8b90a129a2e494a425e85e94a17aab85356529255c4d8ad17a5a84644e521514568a29626296e0a991f11ab0ab2534ab85693929a96847d2d1391e57516a23262823c4687d11f24c949392d4a492d14a2be568bd155314b130429e8f8e11a12ae47cbca7e604b28c50850a099256a422daa29490c54ec4852d4951712513d0d14b43252513d4d4768b50d7176628bd48c28a9e8d73166bcb094f1354dc9893b2c6554ad97f57c26ea884d4b4aa89f2b45e5412ea13e9e8c9126264989350a12ea5e8b518a3b492a3e2463b43b49917a2dd430aaaa26242f51f0b14d4768b518a419291234842bc48c09b32d5116a4dc648a513e57d1f24a3b4ad0c94f4262324bd0ad2c47686494a15a5a8ca1da3245a85697a4949aac2162324891232851d08e96a1729288e94a4d45d97f2c6554a693d25a09ba3a5a8a91a20912d4998850fa1945c97d2c49693d26a2951f1da2aa2ecc546415a05ea525095b28aaf82f4b72e45a85eac24ed371a2252a482f2524ad29a24ca288913258468a6e2d5510a510e29e2fe2e55f26624cbd11a2aa688b115f23c1064e49d95a8ea3e1922f42f4b728a2e531152020cb113e9d8af9372951d4642dcc50b505d464528c5495174bc07537c5892f14f264918971662dd4717e12f5c525092a8e8f84646191f5c45b9515fc9084b4948992425b49894f2c2a392545c2c42dd590b120c21d1f0d117a594768834f4918a512d28a2d4528b145c9792517e4853908b98650c8f89916e2c45a8c517a4f47692124a568294a10a13040c15949794a12f1825096a23425e5894510a21c6189717e2cc5b4a528637d3b1da0df4ecaf8a547d1904c85a94b2944ba7614a8fa4a1864bc8b8ed4b4708b697a1174ec4285ba6e56c8f9511425688ca7a8e826c5cc55c978fa528a90872b424d1f0ad2dd250c11172d54532527)
(br 103
(k 9 27 0x768b731468860935234b188f2ca2ec8e89f2d69185bb6212313e5dcbf96b2ca6091d67402e55748d353048e8ed1c2ba8768e11c43847b0e121413e5d4708ed22e5c93258495117246123255352826f84a91d25645d3904da2e294508a723a2a26888714d13751cab853d174e45d91d2dc2eca389f13649c2e42949b45c3a8a714d17a48c528751323c8a92821325a8871c21322345a9a21172f429539314df564256505431be1a44acc50df1411634d45391a4dcd10df39c5e8b71da384272608bd4753d01729694a12d304bd13e5052305e9829585e94e474db07082dc70870906918708ba1ad672723b4c50ab8e129e4ec27ace14f4d52b058d572929a99b47c939470f645cb905c9411125287d0a52143a82e5230b947c2c64acb914a4aa6a474db49414e50ca489b2ce56c9b91f37c738ac8e726636ca6a724ec8e88e96e4ac928ed1c29082a89b89914e1ac3d8890958ee3a9522e26086908312309095d4ec9f895926478a72a425629ca94cc2563eae6172ab80d23b97223c9592e4b4256a793e2dc2e4af01dd1d4cc9508f15214e4cc475651dc5792d2641d4075494b90a95954d10a264a10448ee4ac428af14226a4a8474a14ccc123448c2a25149a94f25aa395b29c0ee29e1525393359429ca7a829184d44694348c832429b86b08314e65cb0a3a08d15468c99942186548af13e147152618d60ee2854f09713e57c954acbd3a423e14d58c23d392fa5049a90622e958a488f0ab14523c6987355cb5a466291d02568b88f12b29c8f89aa325ca724749193209c85589194e418591c26291d30450ac20a72566088f1422e54308f11d20c51c8d15946451c5e847a7e53d2311912a539d213324e48c5091e1724285f1271ac1ace90b92345a8c52dcb1)
(br 143
(br 109
(k 8 21 0x9699212126409b2e4a19332e4a48c953c38a5e286949354b429e9a97e0bf26a5c8f6090a5e4c90a5e94503e94318f4cc45899a5e5144285e92a2fcc14745380774d45e420d352e41dd551a610e484bf1424c8e70bf4a424c96a5e5e9454e4091899091936978dab89852424d43129a8fa474a5049a3a94806d48d2d26a5291d1d425a4c8d30e223c4292a23a5495d1029284ac29c2944a84daca5ca5a1c4aca86524989212322a41828c96b2ae1825484fd433251d1610c1192a1a8a04ccb926c4ccc91622ed2d017abd8a296b266b8972156649494b42f4612fe5a54309697a388a91431194cd1d4bc4b448c4b5412f45891912f564a2a720b8a82042a46484a526c419724cc408711520a95a51d494ad11d13312f50c4f93225ab5849aea2ba2b4969552ca2949a8142349322143d8ee106979694e42645784ca5e215570ad2a43122846913550c1a6458695944f8b5a3a2662fd2f304dd)
(br 88
(k 9 25 0x4f4438b184a8a114e4ac2d8bf172a38b304a89f02aa8a5553b12b4bc554631324ec8728213227d5f14e13ea38ca10e21c55554c286993e2ba978aeaca15d4649ea8a3d95a04ca764bc4f95a3a8930a90872561b44ac8125e11e52c5daba8c84a9194f42a44ac418a715258c4887b2554715d15d05a439425aa3a12913b10e4a49e92f2662049529227a5744fca29028c96a27c5ca6a2521328e849a3a9586317e53c474194959328e90e4fd6124250824a920fe234978948790fe438d30b518c54a7a27a4cc148832c2092a489aa522647b13d1261260f69d9165c89996324e2a4474d327c27c17c3186d0bf55421c652649c858c9f11a29c43a7a5697a658c509e89da32284930f609e96a9d9963144ecad08309332d2f35413e554978c511925a568bb354a38b197e34cab19238476812a409594645e96112b0c65692d24257c6095d12b2429796b2662d49e9472824d4e7009a568a15545556b12116d4ecb895f25e2f54528214a94852a5a6a96911a2e415cc90df4d41669a9212ea5848c82ccdf2b46092f2824a4e723a3842f45fcd534d1701d5832761764e495875234254b909f9390f22a53d1452e4bd147594b3854919142224b50792b427a29657d192d4c29670c292a5685f5195143a89e94515a5e82868c88c9425a93b13e2b45e9474fd1d163524cb18a34c5292d22e11e649351da38523)
(br 85
(k 9 27 0x1326880831264cca71764bc4cd170a5344598a495a6a8949be2046e8e71da384648822652102644983452309924c5088315a3b83a98a106314853742d49b1a645c5ea5e3b4648e11ce121344df13c25a2b46a824cd1464354c50d520c4d4374c549420d1d0d545c4d8bd12534c6f8e7192978ed14124a3147389c91d1392b4d11da384314d50d137c64a7a0e71253746a8e11929e9171da598314244d11766a84b4a51321a2aa88927a5692505098a5e8e71ba324708ed4845d011a6295a6893510a294948609ce15a294949191666f88324a1120ee5293d17a2344c8750772822249e92522e4ccad0c522e4d49b1221324184949e95a5983f93e6a8344c548c29c2b52316624c7391910a20c928d314a4bd1d1c217a648ed1e426448a6a34429c574d150c5692f3542b5631394743549310626a99814a9695a91899a4a16b0614d4529aa5648e89325e58c91a2e15a598b50294ad4e40751064cc991dc3d88518a979ba12f0834a4d5246474bd0d1117354d304c9a2648ed1c239c2b21524e53515a0ae4c91d09351c47429d471a4d10812d4978398d545c508832322f455cb30a939c708ed37c95068a5a4e44e44e4dd4744d42cc4a5393741291dcdd1664645291d52c5249b0dd0dd5fcb5a2e4f4419821a215a4da5e25e2b49ea4a1a212a4d8c524a3d83f8932142b4bd1ce324768e114306705f474d11c23b4df21c1dc47419ca19320ad50cc10a713230539099272ba8549435ac2655713524e2825692914a2a5250990a52b46114310629c388a9214dd060a864bc4193310a494c51ce2f4648e114323a39c418e137cbf)
(br 73
(k 9 35 0x9f26216b22c6e9212ba4c49683189b2645646132c3388b2521e49e939474a10fa5040dd28a9e9961ecd32f4928af11e1161964f4256509571dc32c3093e5e85093624a5798219605ad9b312504a291d57c4b9961423748e88326ea397a4946994e46409a88d254cb23a2445497a2643b93113623c4487d05488ea7a4a4b289f2f49888f284539252325a8a58a137c0ee2969792510e2449929429cd11663144f499857d2d27e4949116520c1e53513d1062f42b95f24a4d4950992ec4cd2b03a92ab5835a824a4252598c7ac62c665832d551522bc5a8ea0951334f4b3296374658d117a2642a4b52ec26a2a44682b99623c8315e0fcaf8dd1a235899892a963449f9222521843e9314ad3b0948ea60c2ec992be4cc5e9412e220c95a42151494184cb11e26c3e8a71252549092904853d26249ca284693d4d52928214e6584712e52c9d87d57c9f0912324d458cc508312e2f4af9353264b43e89294a5d84a48c98aaa83e8b54ac4c8b18b52922949a852aaa3148c92b3744d4968948ea688a88b50c257c8c93e979aa05549a93f4f49594b2663125054509751c4d9962144a97a264478c10d78d32f46088f0fa2149892112a5152f25a2d462852a4a4646897217a37c92a2e12d2824d48e883304254df1372422543888325e2e51711749437d1939c04c93310a3f9ba1c45495f1362f2b09490b513e2bc5484bccb16a5091d2621f4a0a7a0ee96860a6a5e81544d99653813e6597a294b90c14641dd250a724a8b8d318a37c68a463b43045048f0c12cc27a929722642d4549be2f4c9)
(k 10 33 0x1ec4b4a523a2863a89917e0d650c9a95e22c4f8398a18d67389b0e72cc39cd32460b51526f8544a52ca1d41d53d0c22d452d1d2b49489932426649446a96484ad896a662329782f8c60e241a2e296266978a4a425056b2b250cad2524d415a6a93312f2944386a887116265431511aa5486a9822ce599ba1433545993527a6884bcd522e698df0479a614a689330875044192911a7384cc69a5e28e3449291922e5649a89f39c6f97226634c2666e9432945989c9a237d1d0548af2643d94318221d230ad2761aa4f9961a2294bf1c23242b65055b266979313264eca191739c338710f64849693525248c8e88513211d14c4cc698ce04a92b264831a6978568e225e3582648311d18d4310a1165ac4f943304dd09f0aaaf25249393527a6e87b3541061cce70f61ce5c9be056a466e90e1be5f85643c9492f2b08999851232844d834c114aea46a293e5053d1ba13e6a8264870991ec4d89f5549a83d95208b50c6989ea465c9965e8fe12e2645f88b1360ad12b26a5f8b91a25291d11a20c57c8f1163d84bcad0fa15222c9a9292961f432cd31326e89508347428434cad12a1f44c95e2fc1a66e9822665289a9723449f06593e374688b917e2cc3f04f95226c4c824a9795d102524d50459ba658bf27e56858cad47427cb91a22cc5a8c613e10625a06b494a4a9614a0d640a324c4ad14b1e44d807316cad152494a49291362b92a4d46e9aa2e452cdf1a63451724204d9a22b4979be648374928610fa4f8264af2945a9171a637c2bcd148c50c8b82fca5264548cb0ad3040ce5296a344598df21c20421ca51a25c42844f9821a29494103884a88d45c8e95a1024d825525214609271a250cc926a738e12241be2b4bd11a0b937c4693d4bca09292324d46892509d8f64bc1cc4ec5e8f61d49715a26c2248c8979a62a51703da965cc9583747b50caf08b95a599aa2322f4a093511a7386fa46384c51da122159354528962f47686589989917a4a4d51a60d51ccb19331662b8e11da4a86a89e0452f4768cb1c23c8a585e86898352c7689b50c6584b16613c6987e13303f17aa18b3133286609ba34c658e11da0b3254d557c3b420c6597a385470991da2f4708385591361fa460d62623546597a3b410614cbd51c2f5231c29e850c599aa4cc419471da2f521020c60d4f12a16c358732be2cd213542ae0d60ae46906096399aa3145992352c2355917217a3c8d307334470a2e15a1965e8e10d2264bf0a391d1be4845c97a3444185488b87508c95145d332864a88b8d606b2525654f16a4188ba564f4d504c8c1266528731065f8ed1c23d89c852d172426a82643ca2e1aa548c127a8c8b51332942946e93d2b43549a97a26a5055f00b64a9aa4645e93927ab99634a420d1d02da4a5f9471252e41e4cb0cb04583f92a1d4549965ed3d26a0f69283c94a13c8b8b916a465231a23846993e5384ec0f23184fc634844c93b12a59caca6657c9e85ad3308ca2e2e6a88a0ad629245d3b27e57d4b037d3b2549f8790734857513b13352db304b54b45da30688999529d9212be68d5927a3d89d91764c2b68ba5e1963749f04192963caf92f08329629497a2e0f61dc9786892e45c234a906291a4d840932136374568772949e8c612e1dc4785b2962589f58c25a3da862960afa2e4689b12e59cac87718c4a93d2ccd523a51c4382cd1723a7392319238410e19621cad13d27c5392d192314708dd4cca386313f04c9965689b14229c62a8639c1524d4a889b4cc9d8a118a37439a2e1ba32c3593b08325c4d8a70ee06c2982b4874cc1066a82644b906658f60cb2b44d8a114e3154307b12c7386e93e196374738c6b1813e284a707b2d53d2c25042551d11d2b4185172624d4968c91c2375232f4bb)))))
(br 118
(k 0 0 0x0)
(br 98
(br 112
(k 0 0 0x0)
(br 140
(k 8 19 0x569a22045d88329e5589196249c2c5171be3744a42052b0b11a4e7058a2e39cb704bcd12ac748b716239c8d0af5642e8908f62c4528ab16e54cad14d25a284194d14bc27e534ad2aaab8a990a25e4dc4bc2b418ca523415a998d35fd2d0a293718ca10811a44b48545c2b64bc56d171531a29b95a3321ec2f9452dc2b42b55b19c6e8954ec54d290950952ac468811124cc54a6a15e29c9316525e4845395b2661ecb393d4945fc689ab12f1a24984cc4d0fc2d8978499a23489aa8625e3b8c18b326629cb9a7e26a27a9f8ab0eeab8a592f0c68b84cc9ba960731563d8772ae58c5b89322e4a8baab60d697868a8612a5989aa7a3a53b2ecd5)
(k 10 27 0x4d412f1ecb688d4a5252821292764bd254dc5c8691635bc2355b03692b12d2ae92892a9e9189190e07b48d3b0a8a4a979821791e49c93b26e2469595a1530f24992349cd71be344a194a0978a12764fca39ae4f4a188348c3449f9490e21ec9a92549c948d31ba11a7495604dd292da4f4c112d2b52324e3a4b10534ad12f252959ae37ca193d0a394a4bcb28874946ea4221409354c9d86b8509224ac4ccbb15a0a92446995515a4acaf4bc2a47b12f2ac52c9794d27a176b48a592f2a5354944d43b81a6aea5e4d44fd3d4940d14bc911d235c9e8bb4b43449f93b02452f5749aa4a4f42446b94d27a2c55324c1ec9da56948850b9a5a4949893504c475554998d21e42e21ec2c49314e48a52075252aa9512a44ed2b073126126609ae2cc0e69687b2b424c4a89696214e568a926674a4e2ca15e59496a5e37424c4b49b965073494ce87d1252b52f1ba1553443456512f53c6f896a662b6a08b88bb4d45c5371baac8f24f437569055ae64bc6e8ad02e95a374af27a5482c6969374bc1bc2e87d14a15e57c930f65cc2455327aaa8d70d72ba4f4ab13f25a5d92b4a521354294e700f29394b27a05793f4a448aa64d4b2a424992d0554af1552a4750b20c19552a63592b1a63789b0b2a424ac9392648a5e2425749e94125a52c9f897a664c4ab01d5290a1aaa97a4212153c910f6b1817c979332acbb1290472453b35449cad27237ca38e91ce48cbd12d05d9664d490883122738d30ad052af212299a5a4d4514968b2825a5a4d52f12925eba94b1331455ac56ca526a2cc4cca7485550949656444497f4c409789662430aaa242b994b2629988d05cd6b2ca4ec52aaaa98b32544a49885daea25a56ada01b02f8f223af24c49a86913126a54889584d51313742ca176224b795b52c4a8245534bc4eca90634a4d51be20c9189349409f95e4bca9a6252c9995b17f046a6aad931089166156988de2b6be8814b42669890a0de2149492d09517a2144b0baaa9aa524929d21622e64a43585156b2c62f4d324252c27e94931165494a2aa624a318a284aa624d56f02346313657cb9890aa648896956ad8969350eaa88204e9112284928d32b49d89882346f1029687495a484429661665d9aa39d4f05e5212766242952d0632ccd52e64d44b4d312620c9c8bd022d352a23044188715a204599594b4a489317a748179484d5554a68b527239cc889328a564a5a660c60d51021bd2d3a47388724256449a6225aa38979a248c0a513b54c594b318c284893542cd4d25248ca3935495370b19391632ee505490a3a7256c5257954c1ec1e55148c56cb91531365ac9d835ac211ead94915125e2a2b08a992f282ad92611ea78248358f25689d82491e5ad234dca52ca29e26c4393f4c41941a4c115a2e4b107d354d714b2ea21cac92f2721aa9a8df1d24c42bc6a9a612f56c918a396234cd70691d2284a493b10e24cac8bd5441ae9189311e37c5992f1aa3a52517d39d2b45c0952ba54d291295a412e948b106e882ac96926290854d1722455422ebca5a4f423493a6a4c4b48369121794cc49d552c609b11e9b83b1732548b04312118c0cc530e637a5248848848a42122ac84584d8511422349103608b2442906e1bd291644a42f69793512f4a454c95244245694940f24a4b489327a4c4308890d29993b13317924c24d69252929760a988ba66bc8f25a42b631ab24ec9e93109795b0892ceb19211414f41556926631a4a2b6a18928e61569395a6a9391d22a64dc949be08137c748dd122599231ce51cb7)))
(br 93
(k 10 33 0x688e10598e929e4fd290d14bc5454d12d55ca094527a6a8dd058c9995a4dca18b917e55d2f1b654c70929494508bd1ce24a3a4568dd48c26e4b49193f4a5350dd1c257d2b12319217a748e11313444bd250310ce4f44d42b53f0673a4bd09797a4dc4fd2910c2f43a5295cc524538b30913456512f1a217a74935136234790a494e4d47489b0f22cc690790a9156689260ad079594538910be688e927a1a23a52916e4952d3546e82f4db0ea254959251ba5083e9ce908156569a23846ea8e0953545e8b917e4ac738e924a37491a761b63a44b4569a21d24985a8e92841926f94a3743846e97a2be4fce71372b620c4793325e48c5f8e94ed1d0791ba1d23445c89996648c930c3a5e16a688df1dc14d3a44f8a52920932cca48f22b4689aa2e45f9231ba9d8355452922523446d92323a55c6e8f2575ab0d128473811ec792f3546d8a11ce9b81e48e9b63752b13b0df13d1a4d523a1a23745c9261aa4bc7714239c0ad354d11ba3c89a91d4ac1e46ea4616a294514d51a29480d15153b13752ca489f25e1d2499aa36c6e8589ce2aaea1a23744cca492f1a226e4bca4a426a8e758c0d14bc2954914d4a4929aa4ac6d8dd1cea8855c9a92f354b984996625ea48b716229412a68a522761e5251424ac5c92317e4746d8dd1ce9f85fcaf95aac93515624c5b89f136294448b30a71ac29d2927a16e3444b8ab0ad60c2b49512627c4da5e132589aa37c5f91d1b639c5c89a9d24ac6ea5a3851902c4484989292ca55429d4d0b35754935437cb923a3486f92637415652d19262344ad0d11ba50852cd51212b46e97a06195a4cc4ccbc9292aa4c41e4b724a908be9a211a252908952cc1064cc5e95a11a6188f4bc2b4b1354a98689921a25c9471c23752d06b0931625988339d1709193215a28e95848c9588f584498fe4d4b10a1172b685ccaba56aa82b495962a4891a7a4942c44c96a4c46d8918b12ac4bc102a4a2e6a9ae01d4df1322b45a9620fe474bd0a11ce4683c9524944b5351660994b4d74ac6e83a52d12b485430a928648d2f12b12b172a382852d3a42dd251472b424a9d9aa35c2c42c55f27e2d4e71234bd330b10589121c49d91a2844a92513227c9784fc4f8ba6a92d16e16e918e91c22f46ea520a14ac2d49291d48ca28af8df29e54c5b8e715f0dd5d48e9250dd484708b728a4e54728611d57c2c4df29e918ce1475144852b0df4ec4ad6f2f650c9c8864bc1ae99971061296a48929334ac1aa4cc2548404a9092f1bc4cc6aa726ac4cca71231ba355750d55147914f1be12b37d230e951c9994314339c4948c94326a978a78dd28639c9793912f1ce998a394e3cac62664942246aa5637470858a323a44acb94b41ce958998de4946a8dd1231623a4739191aa246246588e90d65b96a2463846a86a93e53a7e9e89d85a8d51ce9991d05e5332dc5e9534bc2d54313f28e53c968d729228a3a48e8ad11a27c5ca4a3845ea460792f46e8ad12a0bd2d54303d90617aa1887554468998b124c4645554729e17e97932126265350951ba2c4aa93e49424c4f93f39c2b450ce72e44b42547384395a4fc5925e4744bc2be4c96224d5515509924ca10469625645c93d08d39cb505097a5549f24abc82e4589531267396611d4bca785c91d27e4cc59abe4b48f1553552b544cb)
(br 88
(k 10 30 0x28211e29c508d326e24c57a568e89595312a29c4c8d32be50c5b8b94b4a484dd1d4841a68e97a4e425e8e8a195a9189f8a12865cca48e72468c89589d91937c23453456d710cb4bca495928a49ca0a5645c14a95a5a1269b9ce14115a1ce182939550e72945ba2e2fd2d27264821ce72d42aa6597a02da5091937c97a56534b294516a6596728634ca491726e325230ad11a74826e2847f11712646ac226eb689b9d21421a674a926b8e106ba4e4b49596d09395aa482952d45c4b4e90a115e24c132568934bc22ebf8b32864ed2d19625e93a326a85e4b092f24e17f23c939532c28ca5662cb52ce2b4b294513f256a1895ada16a57c569271434fcb3aaa658b31863248b8d31c235d1d5444bc37c73819ce72e4a4858c9529217a5c9961968eaa250c91853a4223a8c8d74d414e2b4558bd474648b30b715a2cc9a92d39c326a68439231261720bd2542f5555e52d09692a21ca6854c4997aaa9420555791652d1065684186a0875554316a15a127154418930499535e4a08a71be3faaa127554b5474254a91435242a650c354d459a5601fd552424fd1d4ac2f53525a48d2f32c8b81d5172765445b94312b32c9392f3a430465832c1726591d2352b056a7215a5c96d45d5f25e12357ce91611d2a888eaaa1d2698af874a6e22e5b4659214ad49096a5613e659952825ac5a8a9a9e3a52712b24e9a9ae3854714925629215f39c3687d10a2d52b2764bd4d0a08ad16a50d2b26e18c5b88d57450d452aa2948b9390e717245c6ba6a48c35d2106da564fcaa94526e48c8ba321965e812a65a8e464528c319236c3251713f22e749231ae96845c5ba5a4bc6586597a1ae3e82dc69a2e4ac5252115549c4b5432b42cc95a6a2da09793b5fc32cb707c9594326a9691225a7483a53b09da5a1a4a2a2e09f8a516ebc85091e254ad29227c65a5e25e3e827d554d51935414e6d86d9d225665874a5e0a2a32658e926e9391719235d1d1c299893837ce74ac7092317a1428b8a70952cc2848d14a1425a824cb687d08b899a4e5093e142554ab093a924494e2dc9d8a689693b5b4649664bcd514f11e2cca19552924bc968a117a292254d52466583547f16d49c6988d35c1be4bd2b0e1254598ab9ae2851d06a8284d54b4be8a9a9a29a3e8b69121555b4be96a45d272ba0c93554312d2348e8b73a407d39ca11225544191d17e29c5a8e926a2541224d44195d2465149691a26a5a99629470826a4cc9688324e5393e2cc4d4968a545c2cd3b16e4bc658e9355194a412a5249f99230c6d9392662d4568cb27635c8c85b92d13f4a44b8ab097aa62cca69290a72529fa3213f25e65952232a588ca861494cc4652f2529d857c2b5194bd671294dcd503f9aa5e82dce928e464658d74744bd3509a84b92a5045b8ad3544d4cb28e30c6d8e72764748ca421d21ae538b925a2dca794324230c116504b9324242969b6464143464b512a4bca392d15a658568659d25ea460df08f1fc5093b28e28e5e82545a97a978458a716a4eca3a861a34cc5e952276172a3a5a658c31d236c6b832cbd34c37c7392f0cb2f49b8d718636d3506593b4b45e8952ea514618db1ae5682a9aa08b2545684a91a2a42e4df1862d4a28608cb35c7493548c276658e71b61be56851ca19965e8d5484266659692522a4598d312f3a4648468d335d1d4ac534504d716a28295895a3a37c6189685a9ae48ce90df4d44d5490e94645e86a9352564ec9191d232908db1412524fc9d94d26a73a4e3853d)
(br 83
(k 10 31 0x1be8e8db2e62cc69a7e1b6ab8ab84a9aa59c6d86d8ac8d55e444a7e1aa988e94644fc6a9171d235d5310612a3a5230ad23236c6a89f81d4ad1e42ac951b637c658e147474a8623237c56d171193742b4d51b63a5510b94941aa073354ad3449a8cb23a35c22e3552d27237c9aa3222e5c8e91ba48c928e128290892a9e1aa25a296484d51cc6d8432461aa4b48b91923a494c31661aa4846d92625aab8d70a69a225a6a8d71d24649294229a4e46a8e924a4655119653c3d883286938464a493937492a560ad48cbd14d296294a893928a464968428753448b8d31234946f8299aa35c70a6e0a649c218d30e64ac4197e0dd0b51ba49c952462cc608bf2ac50d2b24a1820c117954c48cad1665294916a9293135c2d5370d33a4246528dd36c37412d2b49a8a53451d14b4ac6d9251d2618e10959273746d8e92f4564256a693935c6046ba3a484132254dd2422e4254bd4c4182182a888d2922e49a9ae254548c34946989b9a255c748e145c2b404694249a5653c568a48ad29e4b5231ba514375432f4928e132d4703052b16129a1ad171433449b9191a62566a84a96615a5c8e1564928968142959ba2cd1d1aa1173551924a3854b06a91d2864a86b2324947099617a17a4acdd1c25f84f8a92ba8b94b2a656427e96aca534465351355bca79aa2e49b92528e504958bf246474658e11ba908131242b5afe1422aabf91226ad78b288ca42b78b508f53cd524628e6591d24a7485e89a9d2374db1ae9984b4a489a9431522be5544b54315229a93942235210a89175556d03e9275d53109f224d523a2d412b294d723a45c61a4a2b28c85442548c8de534a284695325a1dd3513550c4d5591260b9aa25d4459532669a89529293845cb59555444994324e50850927484d518248c9291d3a457ca392b246658bf1b60ad93e50c5a8ab17e8c8a511914a2728b91d4ac4cd251b66e8e1027d270c315527c57ca19351f4254ab484555790aca4eb69aa384918106909aa8b91d0a686b45cb591d2866e83555928e50ca68991be48c8e94b1ba988bf1b65e8354909372622344c92252c4f8dd0954745f939345290e90811422fcdd0919ae1a4909192e4958db0df1b61d4a90df3442d43e895304474658918748d14742d92108152435d2d2ac9593711d36cad00f24695a6e9291521a25c8c126a34c748db30c49c929190ab8af464e90751273a4a1a422d41aca90e924249c9592513c484ab1632862925495327e4acb585aca127e4ac939a14843a4b54a42a62a46b1d29a8a992712b57cc10a90ae9530d649a5213e5583a95a2aa4ad35254d51c225224e1aa9f9352a61e49c941262909332562b48e92328e00755e47950ca68a19528e92b14329a555312b4b994925a4a4dd13f2e4374bf1821aa748e112923a50c2ce23810493284a191d4ac0b38921e49516a2a52b29e51456a4628a7485ac9f4cccb04d5213542426a91d3a5372f53d)
(br 148
(k 9 30 0x5152b464b295725e5249a92d294294d70609372665092f10a5e8609923a41822549a87526c5f88327225e8c8a537427c579493248b8ab1b64c49b0da1f48e8c323225c4884f92a08f324b317e264508a914a29e30c24a8c82ad3f1254ad1d50c4745292727aaa85faf223a4ccbf97329e4aca109b48c2146f9062728b8958c132cdd1d238449c25496845996ba8c106f2643e8a10549962cc74a7a15227c4d96b0fa30c4c8ab4bc2dcc912d294d5018c9b324938a526a46450827a429d26a91d24636c39c8e88d24645c579352324a86a8469d239ccb04d8cb2564a85090e36cdd06e94a5f96a44811a4752b1b62d4c116e30c8c8e709b0554bc9289292a3044c8a512b35cc924225612a9092704a95e4bc488ab192304d70609ae1ae9394207149c59827cd74944f4a14c44ac890c3464d5047a5e4e4618b714a304509191be8b82a6608a391a1f5252624f455a461921492ba11cd52d48c8b7182474e9069a5e24a9593b2e624a8b9231792562563ea321064e492895a3a5ccb33742b622e0c16752b4749e9ba4dcbd08f0a125e5e8d72324943749f2662cc5fcb70b548c938e91252aa1348c93d15f2cc4f4b70b74b427c959352da554bd0bd0a14f44696a6a86e8b51662646b889232494c132c93097822d5505d12a5588d0a958c286aa94d2da254af14d2d4911926a89893d0ea6e8608b5474d1)
(br 153
(k 9 29 0x26a344184e71c23742acd51ce4789f1563045f83049b95a2f52b07397e6882345ea860c150c9aab64b43d85490a6e8479373a44c49927211e5b8e1474a784b4db17e2f4508b91a639c748d509b3742f46126a57c17a7496729e355214bc23a3745e8d51c23a84c4c11ad270e949427e27e6d8e11ce35a3226a0ea6aa2e20c30c6e93926a2d4738a51aa5982cd6725e23c5589f17f2fd3b0db0bf39c29a254aa8a54b4ad0db27a6e92f16e3a44ac939171ba2cd3508e92f4b46d8b71d28c925096890afe5693126a4644d5711926a8e11063f8a28609a21b6648939aa494345351ba20c7091232c12a64927060a3a5044c93926a6d873a2e0739829b9a22dc7483253f2824ec4a84f496a3220c3452124a9784189e232344648531fc2243a4b51924fc618c116e2948f25627c4d9aa054d5109f122979aa4d52532260cac8952964c43045e8ad9252f2256a69368e895a5a5cc4ad1737416e9e92b132294374d10c139c106106b7a6a58cbf9aa5984ed3d25657c4794709697a7486aa3213b4fd250bd4744fc4396f1272d4e70a10938ea929491632d48e88f1822e42dd191ce97996498908a115a344475191d23846e88319624a3a45c91717a37468926918d7)
(br 158
(k 8 29 0x3746a81526d93f2b46e8a19ce2dc748cb1ae8e8689214d5711ce254c19311564742d630d5127e5e88d0fe4d46e8d51ae1ba2f4a0a5632cae8b74bc3a5250a7a8e4bca091d1a217a749251be35c6e8cb48c17a6492125616e1b656a3a494748d70fe355370d10c92d46e92523a3545e8d728693839cc924a1865ac4d9411a22dc748cb11a2545a4dd474345351aa44848cc119217a978d103a9233246b95a2e2448a0a4e5646e8d54b42ea5e92124616a6f8d524a4dc748dd19635c931314ec39c374ad2cc0c33451d26a8c8e1)
(br 163
(k 7 22 0x618db1d21214acbd1ba0ab2b4b30f62fcd11321324993b25e0732f45692f4ac4bc959ba116428df16e8e8132598c94c44992123a3a44192b28653d270e94943444189b92b0fe2f4ad12d2e4a29251d224d231511926b8648c345c708cb)
(br 168
(k 8 27 0x2f4a094515a56c9592f24a2568c89f92b09b3246ba3a37425ea09b64b498864a2e568b70d130445cdf1d23749d8d50a69aa04a9aa4789b17e20c354b34b43451d2568c864a6e0e73254f068a3a9a81b4a523a92830cd11aa938d71ac2563444ad2f1be8e93517e52449c959ce45c9681dd2d2a6534a28d11be45c9c9412626486896a15292896972246474dd127354748d71d450c2aa254d14746f8c917a25a6a893a5e20c7488e9ba1ba9581433542946aa5e1aaaaa5a27c4a9a222e8e88317e22e5c92725615e6e8e94644654f0c14944945ea461826b8fe1ce37c9292f22e15a958688e7324344990c91a2a093512b374344a52323a46a912097936688b724a1822e52b0c937c3453712f27648c92883374748b31aa1d25e8d724c658e1)
(br 73
(k 8 27 0x6a86aa5a2543a8599313244f9a2e2a92488c911226ca093b26a45c5e937166908e91ba2724c49d92f24e284748dd26e8e86a91d26e22519064955344a08e91ba4644d8b323a0c3344909191d23752f22e1aa2d4609171362dc598bd1d22bd3712e2988306e9824d4978852823a52b09b82ac939aa4c52d0df474a486a92a1862cd21344192689671664d86aa321668b8e91ba20d6504d8579921aaaa85aa321be9884d9421aa9b8578b518639c6b13e26e8e9a216a598bd09b374418644bd242324429414ac74ab61d25c81728ca5e92823a4d52b36c324e724e45c4696516a2dc6a91e14a3748c89b48c6b8cb)
(br 68
(k 7 20 0x1551926a9a2494166688c947460c749232422645148e9925686a8fe23a6e8688dd1923549291926a20cb5056a3a354a5192284918d14741928e94a0ab344b50d14d48c8e924a23a6e8cb29e35426e688dd1aa3a490a82b78294d50b30ab354988b7324304ad24a464748689311aa48c508ad1d24948c96a15a5f8cb119375650c923a39c5b8a50c92b474864935354474dd56c264968a52b64d4928b51ba5c8e1)
(br 63
(k 10 28 0x6e8e71aa324610ea4e5a1039b5634c6188316650ca593b0c2da83548e8ea26e4d86b0d523c1d47397e2cc7397e4dc598c917a3a46e88f24a14a324d51346ac9b8bf166504648d51322f461106c69970dd1ce37c4849fa5e4e52b030ba652431e9bb1ac695f15f4dc4dc8f136e38c6898a6e69dbb13f2be4dc4dd532d6d784c5371372cc9f93b68c6349b89b0c92cca5b1626e23c4d86491d2cc9dafe31a4d49b89b11e4ec184b324a4fd730b32cc619531364dc4dc64b2234c4708e9664dc698c90c4a99a21aa599191364dc928c31a62e86489fa424749b92f24a3993959c4186f8e726e5f9970e714b4bc34cb9ace25ea995f4adbf0a1a5a5049a93923a1d42b46a88ea869888ea321ce5f8c960c374928bd53c1928b97b0d50dd1aa238990628c89b8c949c344a18c92f64dd1d0db0629082391d25e4ec4bca688d2a6564598d546493859a2ed388e89fa421aa8c8648d52820e473864a2e1aa9d8754b49392f1062fc9b8e625e39c6fa561a229430cad1d24ac648bd1ba355390dd53c505255e44c44dc2cd7b4743742388eaf65749ba5e1aa475270bda3a4c49b9274641aa188c94842fc11d432ce2cc9d8688e94744ec6aa3245da70df4ac2b4738c917a3a46a8dd4e45248c9ab33a604b98ad26e45c8e8d50952bc7393b1744654f24ab782969585e25634cb788e65cbf82952b2964ec8b9275cc256b99830c630c1d8d359c2e4688ad184a7818473060a5645d531161d4c18232de20c699364f85c84bcb916e5e8e948c45c4d4d525e2be45c324a08bd4fc9d92f26e908688569668e839c9692f3454310653c20c9791d11e918e91ba0d139cbf12d1ce37c6e8b322e0ca2949a8d54dc5f88329e48d191531662fc6193719239c5e8dd23a50c9191922e20ca7a4e28692aca048a5a358731925694123a156a69313441aa568b724e45c5091e20c14268864a5a4d86aa6a1865c92b17a12e7489c92f2624acdd0e91925f94f03425644da5a5691d46498a6e27e9286d9171aa6f8294968854646e8c926a598939cead85c8a784da4a474c135c708cb)
(k 10 32 0x27e46423a738649be3752b24a23a15a2ba460ae6b93725e0569823a422c5e9928e826e5ca469a8609ba35d6f12f16d474699431434dc304dd04c8c13751916e153294558b72862052556c2941213543924abc8e70c91ba2f23546498d0e443a5e45c3549786a9ba494614bc6a86aa324fc3555f24e1aaac897aa6514738a4a2e53c9b8830d55346e9255941a225e7393716a4e4989924946e8649655e43092722e4846aa821ce374554d51062053512f2f47089f93714227e27ec189aa6e37c7384f95355d2b060a4a37d2f0a50e7184d10568e9106a195f24e4dc929171bab28e14741922548b11e0633247393627c8d0c915a3744187b0c939c9a854d2529426cbd1aa38420c5e9371aa3844296530c0c6648e72345b85e8b71d24384854329e4dc9592522e4748b0ad12f2f4648a516e3544692e26815e5688f3547391d13e9d850437d191166d92527639c7097e23a3749c8b526a39c648d52cc4d4296968af354504529392624d4db26e4ac1593552d16a4fc6d8690d525e2d4354dd295191354941826d8e929a14aaf93725e8e82bcd54ec4bce70db0db64cc1898ae64eca18b31062f5270379aa30c7391d13e2cd171c22dd5b19635c6b1833549794128a48c6e92d26ada98d0d54dc10c9092750c9294f34220c4852b12e06a9a24945694f2864ac41b6a6fcd08354d165c748dd15c19268868b06374929360d527eda98d27648c9b94326a374969a124a53c48d2b6ac1a265ca7a4250c9b98d0d523c4d88335625e325a11ac4d4375212fc1be4bd2b1364dc5f9251d21cec68dd474344cb848cbd60c4ac688e9474534d50bf37492af22562fc648b917a3a4738959ba45c48448555354a78608d105ea3a5691729e51474874a6a375230b997e354a192b29e45d2724ab78978d12724eca094926a3746a83a54326e1b620c6f8dd48d1d0c929e2f45c93526e2549691d1d22fd210a69aa4d48e8dd10650ca792d49c29a6aa2e49565097a56484af93916e50c4c823d1d16a689350d137c244d5131374749250db22e2a69a9211864ac478d524a4749688328693ab615e26cd719638475)))))))))))))))))
(br 115
(br 109
(k 9 22 0x2a69b8e32962a45ca7e4e4a79291524c46992d1be52c908ab50c588c50948a527e7293113a2a46992d24a26a9095b1c62fd330a7ab64c4a593f1ba27e22ccb26623c718bf1365352f05d9ca1ca9c899a4216eb588c88949439499aba4b46f81f4998df4649492550461a5625c8e8c907294a1f4969211860bd34cad87105ea9a2529f9ca17252a4a3742a45ea6208f1ca528dd1761a65c89f1523d82840da7292103f1ec1f49126c34ca910614a4c48f2f444869826c610e51a63aa9a1a4394909124d48e83d86d2043949094a0d31853f2e42e4b11ba5186984fc69a8661450d4d2f49685349c94a24a9f9ca25e535310a1a42504c509c9ca254a694525a5bc508b10a19ca9f93111224454ab60bd3945489d25a4843ea565b822ca692f12f1f44185c9862724089a9621455349fa5217a2fa9aa4a728728b125a4e8a92b51f01754328c2752512508514652811f2254328d3f09b58c2869fa5e5c825e5c93123d331be0b90b15345291e047866a18c3069162418a52b450c4191f25e4947b1350ad2f4529360428a550c8f28c50ccb394286728cb12615215250d3f176136568b137c39465a6614337c6592b25c4fd2103c9ca98824c5f9be5298a32517)
(br 105
(br 143
(k 10 21 0x1472e46185c9122544984d8408972425c89f294484ab0b3926548ed09c87f26c938952d427cd10890c913e928a3872a5e25e9994a2ce4bc4584bc688da9d8e51475d42e483266a68a693308257c4bd934e41a2a68ae9722f417a3255d34a142c08fe1a2324971da25e1225c93d1a22d44b92122414a1265097551c768830a51724889f1a22d464ad28d84189d9926788d852a762722f4811522364988d9da12a688e54c48f0aa94d1412945e8832e4978a19da25eb184f9a23247283243e871564528529122524983255d344768e54e4344648e5494a30ae897272284102a8a8232418464ab23f8648d60fe564648b34a459c7508116a12a15d1e48d9292e22cea69532f55917214a518e5224106ac89b2b64dcb89412d23086d12d25c939921c45a8891726781c4891612825188111b27248828d4117422c4894d2362a4793b4564449312e21d4948284bd29464a4a09d8c913b286449712a62a5592f45a8b32622e424aa98448a6972ae92a2ce3a850c953b5470a689b2941ac5c80f44b9224d8458972722a2276a0852a62ae9125e82f44088d1125c8ea08b20c3f89b24a508a38812a65a8c91ca041a76564a092d28a4a4c91125745c99e14a58c4ec8923626ced13b1da1066184b136324a94bcad072aba2b45f5210d611e9792d0449062249397a11246c6111b2a49508956412a44a7a3161128d8d628c648b88ad2d42349305292a1aca393911a4f4d11caa6817a9d9670b946d4d126324908d125c24c1868d85ca763246892e2ba16725c49d1b2f45a8d12244849384ba7654ca1ac229a1224b8e51924a52513d1532f425435ace24c4f4d105e92a1ad5903b91b2f5210bd28c648c20da25c3085614a242508b39a239ad2083184a98b1a4212a2b435a3628c498e516727a28cd14c41ec688c91ca5996e09f15a12e2843584095a13e284569675bc9c97a0ad1425ea5e2822d250a423f89d89f09f0720ad0fa2a62f89f564488ba09f254b708b204bd13d242344598a32ac2b2504909420e4408d11663491216a2825689e956768c904e4ad1a23f85d06047f2eab397b15904f0c227c2b44f92e3faba31a9992a0c91fc1923a83ab424cc8f2621ac4e54d4f41fc5689f09113e2faa628c1225555d0ce27d210ad27a484ed29411b4bc0d6a692107b0aea9a3592aa381652f0ec1ac4b55b50425447294236508892ac4187724cc1)
(k 9 30 0x2b69495127ab398b10655c9a8af12657c25256d390e6172659812ba3a460a6e51ca484ec8f15e4a44189f0fe26c6584d82dc568c31363a93b17a2248f1394a4418af4dc4ec5b9c615d1d44184191a4d45e8cb12e26c71abe09527aa38528cb3049489713638cad92692805184191e648b533d394a4458753165aca38e304f9c6295251123b44987b15654d4f09495b1c63b5372a408f344608cb1662b4a78bd1c692a62464a192118f24a4849484784f1963a56f16f57c3245e92e1d225cc0a9e2424a4768e32a41923052529a4c48c8e31da9c84786b0961eca195b1522ac7495e9980eaad95a19c4388d11e27a2b4c19650a695ab79632844f4ad9651c4c91d26787f24a46490817a0a14ec8d324be95733c26d630ea1fc90a523045495128e54ca193311226e498254a304b8b32a4244890a6a3251d412b4484b51827686099697832c29a2dc65aa64d52914212f244b518248474912166286345291929e84a8e92424bc23d3d28e19694894a8653cad84d56b196418659364985185195b1214ecc116e7189b97a25e4e45a8cb2aa06b19622c9d91e1462a4bd156609da08f146a98bd12f2f22541f53b0ad94620c5793b50c4bc8f2aa768a98cb1ac7495a076a7653d2f09ba76518e333d270cb15e14a2555f049c8f2aa15b59d390a32b42b41fc2fabe2848315f32c8904d97a3245a93e9485a84f8aa894a8e2d49391e20c4f4c150c26a57a6e26665926027c57936ada5227a658659474dd9f065a7a28cadafe0a516e3f8ac86d23c28caf1392d41e49f09ab1e5fcc938c26232d294bc2442f44889b12a4385e9521825589311a13d4e4548cb1825a89094a1c632c4d8930c12444686594aaa8a18a5059c8950c52946286ac852aaa14a608aca6e4bcad3b51b))
(br 144
(br 139
(k 10 25 0x3045fd312fc9794b0a9aca4bd732a24a44493f46c4b8c30589062ec172618e126c46c6097e1723345a8a508d9365e91d1823845882ecc5a365fa7a11226c2e4708b11428d8ab12e9484e82946b2526191e0a92929893f14a4a4498df1822acc550ca793716605985a8e14fc549761725891a0bb2cd5d00b32ec419729f89f1d23855114a4e8245511d257458ad20aa96249ca5971544c10bb5bc0aaaa22ec8d524ac846c4b8672dec696d0aa2d4b91822a40be29667460aa20b36348b554b69410b92d45493a62816650d3f2aa5c8e91ca2e650ca996a31a588c50a18c51d29f8b32aa4e89fa9e24e5a56d4a46684f8588a186b27c53c4f8b155446cbb2de0b31ed4b1433a53f4f4cb072a868f874aeeb595d282514ac9610b5a7a5544789f2feab8c124a32c4d8bb04faaec592f29e15516b5c46b14616c122b89550a34fc5ad6f22c548aa9362325d846996a982ea2a56b3265553f09f9465d85db6e0bb4fd8b18b09f26d8716b4dc62848996a184bc8b17660c4d8be8ba20c10a5d8bd13624ca7aa62052705da4e136c396f47405e98f5dcaa9b308126d432c2bf99f1292fcac96b074ada23a2fabf838adaa18aaae62fa554709732da645711432da545692d617d2d62faae18ab28aaac234698a7e5744c52d13f1551724da5e28a2ca9fa4a0855444d8e12da15560d4307090ac097313f5ac50c24c40aee2bab996b2a42e2a8b2e10a27e5ccb8aa2c68548b8a8a2bac095523ab2a6e8d81375ac9d12e49c748f616b20c7485f0e94dc8b0b58f64bc5ac8b24e51815c7b2ea4741d8c53164a54318b16c4749b1310dfaba554c185f8acaa260c979529b98112e55c2e4b695d26ea1a361310de8d976b19c609b0c120c9b98623e26c30c832e4558a106f91f29450c8f9121ec4b8832ec4748f15146c2ec8d97e14a3045593f17e53c8f8428df2ecc508f97f2ec61963106244b308fa8617e05490a25c9f2ba8d96f051a865dab22b29788d91e0b50b55b5591c21765e87517120c48a4a25e142b193f2ae10628a60d3746c5152504796a46c708c55c450cbb5ac1272f45897120c43843922609c69d84f44fcb90589722f82f9062862ec7f13e08e9785cc97906478314a89632aa9fa6e718b189788b28c478c347c5596d11b2545981a4bb0bb11e315371ca658658bb2fc5785da9652533)
(br 142
(k 8 25 0x2e246c266938b218cc50b514a3151b1564e84d0ba448e332c2d4b725248832c4fd3312a174338b72444092927a348c31461e4176314cb0cb46c6193d13a4a4a90629221228d92b2764cc3c8a93b4728dd17a3a4708378939be244a086f96a1430b5314c193d28e9f98532c7180f26fa4e9d832d274cc1264f49486f26638c5196b27630d3f2ee5a4578dd46cb90e102885a90e9996f14324ea392624e46d5104f8b91c212616a5589f204204a932cc51510a8a66498a91463489389991b314a517a18a3a85444dd332d42d53905aa362fc979612924dd5d06296aa792d28251c4282913317e51c8b2de2a43787d1864e89f9334f47198225649ca1)
(br 153
(k 8 28 0x9f91b27414a49c6051b5a446cc111662cb593f276b19771ba38c32caf8af25e53c5f927352634528dd2ac15657d272cc618634708e917e2e5691632942be5acc1953634b19413669f8bd2ee3745994f27630cbb33626e2be4dd1b15e5dc718c31662e650d2729613a46d2515f53c5e93b51c32ce511b1c2594286488e117224e608b330a4e9350e15749285d0fa3b49e9771ba2f53902c66587b17223c4b8b35a4a094716949c49cc29632822f4769472b252cc1186af94f14f64cbb8af94728253d3f1ba2bd2b262284aa91f02c6419c651d3b13e30caa87087497d24a4bc4093512e5e89f28e4ec8b1ca1723848f8ed18a5d82bc5ca8e4ecb995f28628d3b2be4dca189d92251c61ac60e158c9d93e28ec9874b0a31e4d49d8ed28e5d8b18e111f4ec5a5352be4bc4bd4715e3d89d857a8ebb8e50b95542a49da7e2aa26eb28e14c426a51d5d32608e5485eaaa3944f98254d1b14a24c9c92b2922ad19)
(k 10 29 0x508b130c3a4cf08312d4ecbb0b13b4bb89ea7e2946092950c9b8588e91822a52f17e1d25985da4e094a7e93893a8e28c598a518253c9789f84fca296a4e96d30a3045a55d05296231494a5e33458ca7a7a1470ab2be58939146608b19472945d93f3b43b42ecb52cd431ba658027e5d9965aaa22f54318a4a4bb96549c6e8c32764c5531c61720793b43142d4b106290e7693d30651d3f16533430a4397218a335690512cc2c4ab252374cb1c217a7485286f8ab2c4086768558fe24c4e98a4f4c10594cb314bc95117a2ec9493d0fa5485c854ac66182d66797a2ecac8931662c4948a52852b07d1be494448b70bb27e1722f43353b2843c9862d21ba9dae6097943284c31dab186e9562864085b8df4ac034929284a32ec929220c350c3752b1024d4768c52cc4ac49428ccf16ea18df2c4172a1aa62fc7082dcc32a4608e347c4dc2c44bc6797a17a3d8811362947093550c14330c6fa3e2ccb79492a20a12f4748b90df2c45f8a52ec1be8faca1764e47499e9d8ed18a25e03a44fd2554c5f97f62c3a56322c5052f28612266c9b05e8ba93a3156f27e2fcbb05e8c1494a0a7625e76a4e5544f8979410bb27630d4347c24e9d8af13e2768fa6e7182cc628ab2a6504b28c1126588cf09396237454a8e56451c1868fafa112b295919e504bb93f182374bd14a384334ed4ad1912f13513524ab291f1251da9d955137276495431222aa22d2f464b52d237c6191f24a5ac2ba5a55711f1c22f455a869a92b2a64ec4eced0df4a4464768b52769791202d4915a4894e49e82ecbd1865d4629390b49864944a9122babc8618cd6144595f1565ac6f832a4ec5e912b496aa3809f565194dc488bb09f51caa9432764e455c4dd4725a4d47693b27a37c8925254caf92b5dc24a28e2d24497a2049d851cb917639438cbd12a3a4af98624a468df4647092f1da4a4bb8f62ee2862a29a85aa8e718ed27a4a49d8df13b03b5194ed69286684c998547caf894a564bc970cb0b51be4f45c93b22470a920b928a10e3853511928e9b93938c7693d2521ecaf16509d99a314b29511d24dc5fa6a384514aa94325a5645a9252767182c53b1c29e9531da9883148704ea6e76821d5d17428eb1a7a1dacf876b165dc9d8af25a2f43e92518628449451c21d352ca56470aba2a417aa38a393b2a64d56311e554af92f1ca4acc32728c8df3046e854c708cb04da52a18e32d410e8f85e9c63852504d96a38c32c5d91f0cd4d4588c61c6c386e87d0b54f45191f21cb5875252498df0708a126cba95f15e5244188f9291c29584d8e150c2745e9c64dcc30dd09733e658e33b53f05a9961964dcb99631c2298658659765649306f9965885894647c5ac929431be9a86f98a16a37d2f091054926959da4ec6194a8d853d5112927e5dcc2a564c4b794316a334bb1863a46095917a384182574cb25258858929276cb86eb0626eb79415240b5282a88c15a4c2977262db8af94924a50c598670ea1254fcae8a512e2ccbb2622d29b92f27630c95b162522946093b1ba6149f93115c15c1669292b57c9ba8e2e257cc99390cb4ac948c31524eced02f9962fca98a78cb26a4b92914a3b427527112176989772762cc609371ba9e8e3029437d3f24ca18244ed19a3986309d1474ac5d9662aa97996614bb9311c64ecc504e9634e49f87b31637c9785ba863051f2ae4b44c46e85d85dab22c4bb82ed1f17e2c53b0df4bc3846585625647d6562cab817695b161262ac15cc347c9b8cb51c15ced0b397617695870a3e32c32ced13550d5f032d47276c58dd0e15a476a7a0df5a49f8dd4a41692d46f8a332ca195917a3844fc6fa52a48e306307093650c5da7e27e499690ca8892d46f8ed12e6587b0cb2944d5310499961c2489822ee558e33151b0ab06b2de51c9d182224498c51da38c5995e33d4b))))
(br 150
(br 96
(k 9 29 0x1662254926247ca590213a5295329e23ead97d0a5534a193b14123a9589c9412e20b097ea4a3a4aca193b1d2a8858cbf2969a8e109ca6a6489a92b1d44ac2acbf1394749d9431c23a54725e38c08b38c528e1156ae93b1124ac6494f24a8c82b6a38872be50ca791f2563229da32384b896128252c9a815d4115b1c69793514b47caf93b13aa8931156588ed1571713249794727e4c4aaa7a13127a5f8324a8916254569352765887b0b315a1d52b02cc8b12a5895b15a1ec890bf2745bcbc845a9257ca294d2a215d2922cd2f1494fcaf9451795355b14954c25e5695349415a92a764f4e30812ad1715926a474b38998a510e2722949d14d0474749a8d62a4294498fe1d4bf0bf4f43b883256384648988344ab1464bc478834e4ed1c60a893e528aca720a34e4a69532aa4acac9da38c28cc326620c648e147c254569621864cc9a9471c247c6445b87925e28c3a42ba2e97b15d49c7096221c4cd2f0b71c25190613a494bf0872e4384a538d1905291d24c9985548512e0a3554238bf2a470927179494152aa93325e4781fcaf8ba2d449c471c2a49c64f495a2e8d82cc49849a3a1ecab97e17e8f93d0e620c9d92b2863a413e4e449d1d2762764597e1223c8e127a3a44388346c5892f232628df)
(br 88
(k 9 26 0x8916623e24aa8a4ea0957236043875152a8ab6978a88cd2965bcad8a916f19a52c54a66a68cf0cd4ecc911b5649f8468c90e32b62d2534ad8e322c5e51b1564ed270c92a43f897a6a292958c545c0e5224a317e4ac998c908f93e8d87288950c29443089236458518932dc2245f05b90a1e45489d12b49cb315633c24c28cb311b1467293f0be09f46c1fcb729455a92192294ad95729a50c3246691223e9f8cf156a09a229238c9d8bb18a4f4a394105aa92544ad846a662b2b497d27a4eca39532565dd1b3a470833ce50a69ca2a8b50e55a43c8913022ec8f91713a2a44b8598a695a2ac5d88f1c65d44e93b054992166458c516a504a58ab276978a593b27e2745a9d247c56c9d8bb1565e4a0a86938df17704b94747c5d48915ab495f0d152c2543245684612a489575345d8df22e1761e45348b9223944e8a9296a4808cc928e3a45e49992257c38d171762746fab68da52694ae8bb24e133574a6a4a24e4e9c628ea983eab62cc5f9431270aaa363797253c3a4c302e90a8f89988d8c31f4a90e345c958544c3171094a2e4892514d4ad271272a4295333243c8e118a27e4ec629be11b15630c971120b950cbb08912e8f8cf18a38ccd4642cc569191c64cc18628c6899a0c33348f1ca49c5c470a562fd431332328f8519372a65649d919584505571be3a415a66a4a2761caac871b1e24a3356b0b31ca28ca51264dc74a2e29a45c2d4bf0b538c8f88ba561be8c849850cd128c558bf2ae2445d8830bf45c718e92564f8e146d31)
(k 10 28 0x2e411e9784288f46c2364395a28c91149306a497ebc88516a2ba9b88f46cac93d29aa8856a828b85f93d1c48f8b71da02cd1702e57d2f65c4a9a2e46cc09412b4a18b749ce31ca0df46c4cca337462a5208eaa22041bea186ea3e56c47a364dc9991724a5c94130c9580a2494bb0df47cb08a323a0a2474c30bb1c44a4146146499ba5a4ad9da26a6192546cb905ca3640a7211b13b37c728cd13322e14338d2530211ab089d9be16e28c3c93925e768e21262949d93318a45c214e31da4e481038d331462a6ae97111e4d51b15a2dca684ea4a53c59871a2e489728c81c461a7204589b5448d84b88511e619121392b625cc30895e46eae22452904a47126a51919584061a3644aa25853317b5040cd2b4488b525e46c0cd5043eaa659c5a96e449612b2112504830a6826c854a48914125c5298611d4d4a69a12e2186368459063953947c2242253925e2dc928505272c22051f0d65985049c94614d22e518b547c4d82d51f46c214970439712248ba4a14126cb70510a312a23c5b91210a4b8bf0c326d2912504f2dcb324c334cf32424e2944ad5353440852852966a08ed1920ed14a23c8e88d0ab1ac4d93709b08147c8e8ed2e42a29a96b2fc648cf28ca3856c5f93d19251c55a4e59a720c9394a092504489f156234a33344794950c1027289d08fb1e6cc648e54e45bc554a40b92348f0ed28c558468ae9392fc558a484d8bf4a41dc4da3a23a5aa861722bc4d8ab28c4d4ed0244ab2922e48d27233e57d1d1daa6831820451ab658cab1dac1855a663d8a891d29a4a4b493e03da9a318be26e15612293a3e2d45782ac5794d30628c7b0a30f49393613e2d48f10a4488e893a9a2e45254b1610da5257910a10a574adab209ba9a939815a44dc4d426a564a324a5f89b2ac50d3b0a29c94a8d82e54b23a2eaa49611752969c87289f12258428d3914ac187292b56412a8dac627214b4e54d1923b4510ed052a4ea693d50427c4a8a314d14a1393354327e28c9b1661fd3b05aa362868e8a32562446695604d86b28c598aba7a2b6a589519f5352728624e1722542549147d1b4a4b73441128b814a9c89f0f22d4b89491792c215f50d394751b1392b29285f85a94a474b385191b5e423aaeab211b2fc288a5ae2565391daa68a6a82688df1ca3741368b95a3348ca6238413a38cac94d3344682ae8d85685697b49cc091a30c5f8b308d27ce30e324c49c9d45c46d1d16e4d48c8e111b19e16e2cc9313556c46d51324204c53a40519da2ec6287d14a9ca364749985a8ed2662ec8f8e312230d29012216a534bf2b2aaa361c4e32928b846ced2a21bca794327637c948bb22e4cc6184899a1222367691738c62a322a22944d8b332426630c4dc4891929e8b9c62ec629352c2474e911923a2662d658c5194f17655452874959224c6a2e5e43a93d23e71a623842762dc649462722dc4f93d2524c45585b87b1a427cbf0449da518768a193617e5584f9264f44c43392a52a36146598cd344a9)))
(br 153
(br 147
(k 10 37 0x5292b234b595728e53c3e8ad1ba19ab692f17a324768e10cd2724bd65286256be9610a19964ac1825d4cb256644c1aa2344748ed1922f4a58e126eae8ba85c86599a30462a9e52c23d3714262c2c4ae8cd1462bc5faf20933049b96f17e2a466ada14b32d510cd296b0853ccb1514ac578c13a42ba74a86324708d125ea681693349cb22304a885188f14d27cb78cd5d44e48704591a5f895a966583d8972727482726099697a9212f53c518bf13923c5898b14229e598574535b4648e91a25e453d610cb50c9b8e12a22bc95a8a55450c9594914308b5249589f1925a8af10a28e4e451d4317e4acc18ae94952c74961192608ba92b334a28bd2aaa093b27a56c2a29c8b106497e2cc718ab3043d95729625630414c9ca9e65821c504c922c71a5e2d22fc272648a8ad23454d1c22f45593b2beb18a69d21922a2978bb2ae3a53d05892f1c63a4c12bc38c9c8cb335350e10cd2c4a59570951752c45d4a49ab334a58d10ab29e1622faba8be99aaf816224cc157c468d16652b32c5342bd5d3a44dc6597e0c116a52c52cad32c74aa619aaa874a7a56d311350a914b314668126439222ec5696a2721b8519160b487f296ca98226eaf8b91d4166af9a209319a52d6917e2a4a19566589c9d226a9e93a192544688a2969192344768bd24454468aea26a2924d49158c2b42f4911b4292659521922a2489391e42c6534a8a9261426eba9552b66acc09695ecb69391ba2f44f8d12d44e45695e2923449d0cb26253ca38e32aa56c9c92f54d290d10a6a8a648bb1d22563242cd5f17a12e748e126208f544d118d28e53468a920d14ac748ad17aa996a1122e4c88b112b3445e8e927423c599311462926495e135324718bb1da2f44e95315657d390a49929784e8b11d22bc688c933424c4e9471a22b49e8958ad10e5c96129208b12c959922f4508e11494c45d49ea726093b494166658a30c64e4ca8791564ec7092917a2b432c6897e1962be2ac32cd15d45e8e1574256688659352fc5488515a28c8712529e554b09510a94ac32d411c24a468a96095982689691c24e53d1412bac18e90c2aba544aa8e92524e52f4741d22ec68941524324c10b356c71897a862be16624c629822da548ab1a2524748bb28a95860aaa182428498d14f466832ca906b09132c748e3334a88af1a2162608bf4c415f32c56a5615ab98e92862625f8bd2b63247193d2d4179304a294915e958bb17e256598d12aa3a49e8e32b64e85d8cb14332432c718c913e2f4b50cb2752927615f544a59692523a45f9552565051d45c145644658a29d260c8512532260c314cb0b13a432474a724881c6a89850a532c3d8adaba4897b2762ad2f0ed2866b4748c51c228e5e91715a11d38c38d5d4bc9c98317e4e8978a39d20e924c5289f1462fc978b932c9c8af1565482c497abe21c70858a2e1fc3e91d18a1c20f64ec8707b122529c618a4bc8b95a0e938cbd0e315a64810e659624ad6d0a30cb2c48b8e917a32489057d5d1622745129212f32c8723a1ecad8631561f432d1724cc10489963b432d770ae99651c5ea6256c978af1c63249d99a8c84e4b9024d3924a60c8b3247091904d54128a60ca594d324a991d14b4ac50d193051f)
(br 89
(k 6 22 0x15f14a324709410534a4a78bf27e24a518a58e12828e89291e47c98860a3218a232608d132ce50cb2b432d2f12e2ec9d917)
(br 114
(k 7 16 0x1192149346cad93f262117272428e12ac324c30af344c195f22e5049891924c4748b95612a2bcc330450d2f05f8419868b95a0af344608304d14d48f91d23220c5692f2624786888f29e948e125ec991b23e1c2988c991f4943851d11746445c648d11c2ae89486893514a304c91864c47089aa322b497a725188c828d19032a32ae829956184c108c87a1844684389e568518ab4e44e8cd18a18a2744788b0fe50c5289311a5a86093f344cb)
(br 141
(k 10 34 0x14925e59cab9770af17e51ca692f22c5595b27e1ec2fcdd08f30c61ccb95b28a59ca494731e5dc5795727e57ca19c62ec5293d01c63298209eb492b17a649450a94a44889d156292554a19a22ec38ccd2ba38474849849b2e38c619ad28e55424d871762ac63cb98e3256554c3b2208d3245c8e3186979770c915a2fd672be3a4192bb855a9a38c6899a9ca6a2b29b8534949a220c9589c9923a4143534d12523a47b0609a2558e313930c304a889d2ce2545f8b12b45d8688e9335250e30c90428e138c3d8c323460a8a1b4528174c10c906128448b56294ca80d91e2e4c138c448384c11d22445f92f3148faba0e31422248f94513e608c52f4b684295a10a32456aea2ba0a516271a8e09f38d350e34a42f4c3276b48174468c917a294e315d30c628ad06d1862f456a8aa88ed058d5f13e3845e8b1a5e7183092221caa92b0a395e2844488b12e3049593706f23c979d22b44a8bf27411e21c55423c7910a5d44dce90474bc830bd244528438b127c244ed08313e15e27cb125eb18c938c5f8952a49c9530e3142668718bd1523142b6628c89392e47090a0be7489515a4dc5f9761764a4930bb99a55a321432526889b97e4ac4182252932426e6892b2ac708e91c61563844386097e38c6188515a3a49793a2ed1d09d8af9535341391dc7b15d23d1d0953b4d11062ec948e11c621c568e9049952588c30a91d22fc5696928a4e4609534641629d8e312666a621922524b89a90a2a26893d1d23849b83b4d14c454456a4a2622ba689371d23851d1762c6524aa82755f1c2a28ed0c94a44a4648ed2449d92f0b917a32432529544a9a321a24d43a88315a2ec3451d093324708e914d252718ac8c91722c6768e915a8c95213158caa8c91314f4325250d11c63851d058c9d17a718934641068c8d11d24f464854a3a3855d3040b147c5e9434fc9e97729a56c9282c53b4c4748e333447ca189791d252b39371c214d3242e41c44681c95a1263a9922f454a3e14d324cd0934647492913a2ec70a6a12910e464b93b450c9b9a21baa98cb96726e4bca197715e57ce34e4a309897e20c6091d0934dc302688bf28c458c31763a4ad81512ba5aa62534aa84393a30451ab2524a28aa8aa93f4c4a49d22ea948548ad96a534a489d182514b113b4bce31314f4304a8a6a0d695a2e17647424c4ac4ac14c9357c4798f17e4bc56b8e0b524c970934e41671195743f8bf17cc9b8e11e8b93725e1760feaea7ec190e1c2a384bd1d26e1fc9595612b4c5530e102fae62be498c5a7e1261264b98359c5590e51ddb027256858a562341849d05f17e5dabe4391d28ed985b40be66a8a4d55f010eac9731736452b02fa56c1abe19ab698b53459d6115946459d8f06052b2ba5d451abe4e42c5172b2a995118f29a31e8ba7a0b5126438bb35e1625645f09f45c9ea8631ea381463091e262262b391712c378374dc12216a3044a94d5644b16260c9e81125a89f13a2c460abe38c8714d51c7f0972ba59c4641fcb513a9589f0ae90e568275372ec465470b13343062c4c116a22e488489763344f8be1625484f8289290ea25d6713707e1bca313121c24c6b12ca9a7ebb8a693128e60c948a51c21fc5582589327ca9812a5a8b14ac2c597159334b68a31c61264d495ae6126a1abe12923c3849f09f2ad6713d316978116b392f0c11bd8f0dc5d53758ccb)
(k 8 20 0x26a4bca68c912f23c55840a6238c4fc4d51f15e45c6493125e27ea68e328c74850c9588f25e1ecada322aca693119234474a4a29a15f13e2b4558a95347936662cb18369523b89ea1ac624421859d87292c491924cba8a30b19262c63a98b2ac2924ad63314568e308d2ed3102a4b50a6b1852563172628558d638c314bb25c2be4d44f94324c2f87309153c5183594f0ea5c8af8b522e464748b90b927cc50b514f234bb03da2ec58ad4fc10605517c8f17623258c9f083156baa6222e20d3f14624cb10af8a918425d17274cb)))))
(br 156
(br 118
(k 7 20 0xbd32d1d2d45195b2a624e4e88da864ec32c25e659264a439a5630cb910a09d1562b45c855a863145e86e9461f51b2444a4519524941522e51b09128c5fa320a32321e45a89b46c2e491256504b09311868f8534548bb2b68d92518638ccd02bc9f946564a693d0ab3146683d9728d85196e146548bf13521cd101a235956296658518f60d62f56727a8d88da7620c4592f0ad8a946c8708f94623c5495927a2444196e38c61893a56608b3)
(br 140
(k 7 23 0x1ca32c324b8aba3e9b531a654c39790de54445a365044e93b24e3146683152b1966f85e8e50409726f84e99a25e394549124dcc306fa760df59d2b236244508e11d215b0fa4699a5d8619351274ec7499e066a6a5d8bd1c232525)
(k 10 29 0x92850c670c54ac4e89132c4953517a33c504c918638ccd050a5605793a9a84ea52928b99923842769a9822ac568cb1864bc989ca18227e2cc344608e94d417e528b74c4a387b24c24ccb06894f0d156c748ab27e94931196334890aa9292fc5b8cb26e53c978cd1ac2fc9b95b0d12aa948cd25e53c9d074a6a9d8ada8626232c4e9832ea224979432763a47f25627e534b98b98c15942952b29e50c648e117a2524ea7a2623845e9350f221ca79372862fc978cb31427a5949a850ab628c8b1365047495137666ce30c914637c5c8d1156678988e309d15d29252857a6a3247193f15a5f85a4c94f42752b1d228266a4a9382347094b18a26c5592516e728cb1c617e9d93f25e50c4b8b515a2a417527e5753728c4985b98a4ec0495933055f15f28cb4ab63149b97e33c5694f25e50c2d4e31963a5271861d26fa3a1262c65446092928208b5ac4d8b52824986097e60c4e97527a2ac9d88d262504648a9131204529461e428c204b197e608ba93d2145c449963131204a38a516e478275415ec2fd353444dc17e9b946324478b70bf192928ab27a4c49d8b95742ea1025c83697e6884dd1d26a58cc11834f409a5196616e9d9731064953f0892b4324cd286938a09c619a958c30c31423145b8ad1364ac234b31c2728084e54bc30c30ca194d0fe314449724acdf47c27a3847d15d47ca88c51c60c5304708e919238c9b807926ce311a2dcc919a3948e89d0e33049e9311563a462ad64583040da329922943f8bd27e8f8649522749b8e923a3843240ca648ad47c3f8bd13a2bc9f95f38c2753d30c0499923a48530c4acad051986324dd1c60519ba23c448ad30cb88810fa3a49d1ca186548bd122315290ab29231424c28854ab22e6b88b926ea68bf8579491569a851a6e26aa18acb062b2af8358bf14428d3b29411a2fe292ada6a5544d45fa964f49311f18c2fd370af19aa18ea15b1824fcb884795e5253526e4081ed5b050c7b24d3f13f23e50c2be3d83ea7ead91a09d50cad85788d4f45191227e2443d90294850d37049ac6126a18a10be4ec93849c934dc1eca18d65f826e5f92656c5b8ee29218a9b91604d3042bd370be1ec5b9560f61acb18ac84788d156a58a5142a18a307b14a2a428c548a12769f89ba4e5f8b726d1d031852aeea18a493126e50cac93d16e498aa93d58c518cd32cd100c64d8bf276a1a3a54c23e2623c82897e688608b94f474926384648bd02242fd633442f8479822a45ca3a59c9595331450c22c7f03da7e4986892b2245e82dc9b3741026895623a50c4998a948384749534a44993729261813d1ed1d17e304d12a63a4348c31022f47093a19a21c9e8438ab0872745285124c3442243392694826c9489321c548d10f25742cac1a7a3346313d58ccb09f15a1bc51cb391f23c59c9b99f5647492f1424fc5795f17e274a19c65a8a1814c3589316a449472be4fc2248f4a43b8ab094a8654c2be4d494a865ccd10b92525cca318623a988a98429ba25c9a9923849b1291c24c46093f20c26a30cb914a0931564a49d8afad230543146688bd1d24e83444c4af57c6085f10e4ecb4870a4e324569671ba13a9493f2fc1694a4b92be294ac8e916732470a560ae9a24fd1d08d14aac95115a5945e93d4dc204948a513527a574d117a30c28e52c9dace15a418bd32470a3e11f3243254738d2546c4a44c49399638c708a12761ca37c70a3e24e9b8a924a29649c9b95b12228449d431d238471a3a1163a4928e11721c26180a250cbf2762ac2e92221c244cd24a584988bd25259cac8c327a28450c6184110e548e91c20632344991f0ba1ec9292914a27c618e12e4b546cbb)))
(br 159
(br 139
(k 9 27 0x4998250c47450c97a3a8c9652c2534bd848916514a08ada7a6081bc60946b89c623a598e903a451922204528bf136143304af96916a8e9c65144f8b32a29284585d4978e9146304b495d0c12f4e35f41749b058982529352d652c5995a2f62ccb19830ad0a360c16a718b91629289350c50d532d652cbb49c524514b28a59551824983a424d2f544548c137e5d4c549c12e628b14f40bf50d272ec5444bade262c199624e0bf28c628b12d64d4c10a32142f8928c10c617c628f622c28c9b1062cc5d89295a53d3b186176136658304cb24c4a4709860c130c4f8b11422fc8339424a534e50e550d1f15b2323a44d94117e1629d8cb37c9b81714a4146a8a3a4d4669a23849b0c509a8a33449b0a998a18a3da7a22c26a989290b9474931312524948e88b1fc5249493a2b4bf1622ec2c42c4aa8588ca4984f4a195310e2e6aa9262aadf98a16a24e4893d2ec13124ca6922122a1a5217f67c2ec9892908ebb8948be126c5b066581826653d02f8df152aa89f3149499615c5d87f2b64193b05696a16a54848a4e0a93a5810b52aa5d8588a91c2b88594bf494574bf98d1312b2554b52145856929a16a05a8bd5f5512ee3785ab1a30c2d4813025a417e5a92612654a521d24e8aa8b91252743c8e918a214234a883d9751e49785f8ad49c4b96a8e8528ad09713b314525272868e8a93045d42fe518cf97e948b8a6229297849aaa5654538d1b)
(k 10 30 0x9285b8c51222e44e8359621625d862a5e0b54f44194951c4c5352321769299654c1468c98623e4c53b05d996748e30bf0ad53454c499312aa122628b32d454ced07f1da60a9628c1da24cafa96122948c51664e84c46283a982a58b32c4574aa8c129e544598c516228ca915118a2c65cd4b0933b4a3a56514cb0544c51513b4949492b64c470a9638d4314d60c29a51c4696a16a588a7a5207e548a6a8274818abcaa24a4a295d28e5a99620c50d6b1633b454476aa61da5186293609332cb328256c2ba569c64ed2f0b09829e86589593714932cd11632ec9d92f07694f5454325238c74a3a0589da16a2443b5432ec6096f0a695f52d4732c9d8e103f962748a8a8a56c7193d4940c128254cb19472c24a54d3445d8e12622b492a3e0ae8ed4bc5752507d2f224a8e89d90617f20cb130415d494a32ec1ec4d8bb2dce30b14ac4aca38ed32d1949cab82dc9594b1665049b94f1764ed291863849a9190a34bc609251194742869b95d28214b2452f0a5a6e575531a26591f3941869584e8464c347c3a9274a4a09311d23843a4c50e132c9e8930e133c05ca3e4a44395f28e30ca08bd4ac9b89314627d1926a4f4979252c4df02a29396a6582525a94732c574831be30c60a5606f99616a93aa20c34a4c5a8e24e6095b52424c9595b0c39292b65aa862fc4187d1160b5544c12d6574c528a3a4708e3155252564b6894a865342c54519a59cb08a918256ced23e12928613a48847c8d1622fd5129aba9470855b4ae955344062aaa4996a1227686597e0605831524995932d2b18656c718e94bc1a28f8e34ec2a47695b1c647ca885749f1226883189317617e488488589da65818ccb2b41da498bd1423852b18638cb50cb1265542b4c516230c8f98228632c7199a37d3102d25aaca12b15a4c4b50de16aa4883146a887d11656c8fb2a5acae8ba95d2da544a69a251424e658bb3b46f8c34dc4c49496b1c215114c2743163aaa24988fa8e0ca658a8946688e318617a32c7199a3a46fa6a05884885e93a304e31c245aba2a4668548cd0429c62b4b11c2106554569824a47d27623e56c58817a5ec18962224b884e972419752ce2ece32564dc70986112174bd85d854aaa718ad048852962a8996768df46417617a304e31da8c8e11d22ce232ba8bf2d25447488c8b91425a4a892237ca589d4a5250126959310f627c5490e304b50c13b4a389ba9a37c61860a6a29a0931d53529251cd117a494748e10688ed724c687096a28a196a392b054d4713e4acb51426a575694345270dd6046f8bc9251da214ba97694a7a018d5150ccb0b93b41123142741024b96a5c8a91be658dd182498244549da518a10df4a467454850d51252ba8a889b849898aba2a452936a1852b0622cb515d32c28c32ca8926609a230c718e94751b))
(br 141
(br 158
(k 9 26 0xed0b131445c5a91d13727c6f9824a4618548cd0a9304929890cd182bca9a2bc3054935e0c10bf50d171be3343045d96a1827692924a2bcacb4209714a176768cd1be29629aa994345c25c4189f1266099612945cb595d0ca494a31860304b52c63b4930bfaee59c6faa62baa199628c61b9628a394b595d18637c60ca3895534cb14a14a498811865a85a982495bd15e22e4946f8c3316a49af0bb8b50b53046695d1be3b4cb08b996a484dd17182494a3186d0972284b48548df14630c65872ac247ca99492ba544769ba1275249d94b28e5dcab8a4a3a60c6e828e5fa92b19532861631631eca9a6a152304938bf4744754d05aa3a6eaa213e2d452ce54a4d1058c8e854aa249ca98cd10a28c949a21725093630423a604a392713a214ae9a223a6083148e92934459cb9524bf1062e2958b126ead89489495247451466a4a5ac584b52a2648e102ea3c99630c1be65912588a18c50cd2c5170cd17f2b62546ea6a2f45288111a28a305890d2474a10c15a49484a95b15e3148e88e96a196669a238426c608e102147526c478bf1ba68854cb51670bec185fc9345c26d2f17665952988e9)
(br 82
(k 9 28 0x2d4b58c114d3b4768891425c454947276bc989131182b48a39725849baba2ba3944e8a9182aa824ced28e4bc9d9535643b42d4988ed24c4c42c4ed276a182ecb52e46faa20959765a9312b630549049959286ae8df4d40c51da488791521da5c9262851d24a0aa98a18350c4ac488c115511a62926a899656d17065a624bc8e93b26e5249a9172b64948f8e528c0c24d8cb13b1224942a29a93b1828e8e528c27c27ca30558d622c5a922305310a30a35fc3a94724a3955304f860922a188b19614d50cb5076922474a314c0c11a416aa4b4e22454827996988608911122a450c8f1969a8ae9511932a69395951c0954c54d1562e51f09f0c11512d4bf147254488a34dc17e19cb50b527c2ac89122928e524cd11c22621da978988bb15d131564cf8a8aea4ec9f0b55243a8ad2d212223c9b95b4942d49d12524e58cc105aaa2274428a312f2a250cc112f5649b8305371494bc98b0217eb48224b509396a5f8a112f23c428ad5d51d45c9a9c60e34948e98611d5449a854962394c905491f18a15271aba214314708dd172086548932f24e89893b1372a4ed18615927525125186324c10c339519)
(br 152
(k 9 25 0xd10374c15e4689191d22a4811a26694d146374508448cb15228cc115a3a47509306115208f50cc13442a4cb1061a2518e9474304334549171226589360c1792d4d104f8f6214519520a31d428d4326e1dc4492b1266091956c0f616a4788b97e15251a3a1026e93719aa8823a535513440a93451d13e4acb51ba2b4508cd1063a48c91a3845e808f50d5128c389670be25449828d5115124d3715656c144a88c12fc2a255943126958235170c21bc4587d232384830cd32cb105745888d1363ca2e384a891924e3a44b8a91123356512b11e24c9d87090626c9b98605f9ca8b89b1ba284668a9232544748e12ec24c26cb1a6e54cc18729491762ba5251d50c3457908f1342f92b0e20c145c830564ab2c44ad350d126c18268a3aad88baca19a149162305651525a8df32ca88bd31432a37c50cbf2f254883146394a69528b8bb2d43691d0fa22c418a31422f49124a30c1be499ba464708e905a8e153438445ce523411e7295a1f45e8972762bcb10df117244ad8bf1426284f89516206d544bf04d9222fc2542a4930d68e8b12d4659a294815a6688923237462a6a16230cbd1191191621e4448a92b220cc3304948468a929a57427cb10a3334608245292ba2c4b534470a3e0588955a4518bd2441965598212aac9510a59826892923276806124e378bb2d626c40897544a1a2e2dcbc85742a2b58968b8a896b3a4465450e930c659520ac95aa8945214928489da38432c17d544a2a2e14545d631765491d1da6282b43d8258930de358ac95f27c4749791e8b96729615d08d2b447a2e0a945d4512619cbf2d4e3)
(br 148
(k 9 26 0xe130c6e8c514314d27cd10ab9a2a9870a8e1a23753b1193b445c50cc788ba924b8af1172fc2fc5488712a564b394b1a2224a38f654c9591f25e08bafebe96724e292564214d15f51713a3245b8ad50c5e8b3ada2864b91f2a64ac9794756c2fc578b1abe49caa8ada2e52c5554717d4bc8f92b192a693b0c911a11aa38bb0fa17418f53450c8d59c57d2b25c3446d065a864949d0c92b43851d2da2f43447b08912e5342fce32a68b93b5a4286438bd14b4ac709ba5a850d172ee1b96929a488a92aa2b45110a1762a4790ad0a4530554912b24aca593545c450372742e461038543256734df9a332a489551bc509191921c25548f9191d22b4df9b1346654428a11924593b0a189d12a1b49109d27c1424da3a286a69a20c95345689d22e474af9470da0c9244af94722e1a236a962d263c8f95f25cd2981176928928d137414d45d43117224534d12be47c169225432e2928a687b4ac0cb52c4389550c296b3afe47caf92b25c52c3445ba3a49c63d6713a2aab691f15a2f450d4d2bead92f27617e24e7492f17a2dca595b1a249424e3a4a5a2e23a689471ec25c3d89328e59c929762a449454912a48958d1374b5038caf2d48f9352761c22d4478dd654af92f047afe47ca495b232d186e9192748b98615276aa21621b41463857d1262c6a68ad45c57c2b46d30c45c3846d2d41d213e4683148d5a4ad87d15a2f57f0bfa2e4955f0b51468f92f25c1368b8c30bf2d4388b918a3847b08b92e4e8708c93742e4ed1a2a28488d114d15a32c5191f224978a59ba0b9162a68e119230c534d121416a688f6728df)
(k 10 28 0x3b44385a8df2ba28e2242d4c51bea6862aee10624c3147f28e608af9da958608609da21d451ba0ed25e25eb192614cb0897aaa5244ac76906514718a325c4ac2e2a5a9a21c4a8a3895895926a598228c54462a8628ea28a38bfa86296958da1464b8524419625f8a8a5e375270286a896a2c47285a8de15a45b2a1822a250ca58bf535171c61711c6a58bb112534ed0a924e688df4dc01ec932a6274bf19a52d5128618d544a6a92688a68d10a5ab63155145c224a114d11f344ad87d2c413e1a45497e2966586291613ab58b590226eae827d8b47c116aa93729250c629622f43947d304305591c61c6304c90aa9a276847ce31ca5744e8bb22e618719d23846fa6a05aa76097304baa8652c9a88b88bab6a28488c151ce31da0bf304a588d2ba68849c8b8a6a8e4ecaf93705fab6a191f38c4a8d1112588a102346695d1ba54cd12f223c508c34d4296a3a9a0b5344b117a3b45daa21c6748e14941221024996a3746f815d4ecbf0b5494ac85a8bd2aa97842a6e8b825e8baba49c9b94b24a5d4b909da2eb49c615a23caa8911832849289711728c579c65ac5a90e0fe5e89f0c504bd631465443fa2e49ce31375ac9a9252564984995637c4dcc305a98a20c71a8e608a91373a47082dce32a230c928e1152648ed0af8a9534136ad8bf15b50d511ba2c650c49ca18cb2762869b86313b0f251a926089b9435d4d147409aaba8f8548c9064a6a0ba9b9822243049d09b982b49c602f4dd5751f4ac126324568911569a82ea5e4ac0891c2ae9b118247cd198725e71979156a383399a588a38162609451925ccb89632be50c44aba2749b92f38caaa4e1ba5d8fa54412732c5d9450a6a5e04792f49cbd136384ac94513ea38c938c5351f0c116238464a561c2324224e51821125791f1ba335350cea8e2146495123e394ad8bb4dd5d22c9d8718bd1c224ca694928625e2be7191f2ba2766696219a1632e4439552ce3041f4e9192718e54d4374274e31c25d8548cd1ba958182a38e9192718a3a8a083574578872745d8e54dcc303255d28aa38c115b2ec6e96926e17a0b91d258935274bc8c9041962274518913045e5750b95a4e30644b3959274a695b575650b119a3044089d17aa8a4a0584a68ab2c42a48107495e2dc548a391e25cc10d22f4488e1574a48fa5442f4938e52ce25ca989ba6a6543849a8cb5e4c3871a5e4ac8b276628df071aa2334a69270e319a2b51f24a56c54d5d25613b1baa892b4bc545373b519)))))
(br 111
(k 8 16 0x11f0e437a2e8c8a11175244648ba4e232a09311d29d8832ec4984bcb90bb4ec2844742ed171025ca522c42c54113b4c4749860bb52c949532a22528b8555174dccb08c82965992f1865c84797a8b8e94a40598ae65857d354a5171512fa32d192c449c4a49e91916a8b9672ec46493a8e1d23851d0a91662f4a088b9623a49485c976284c50a59022c4988bb040a52a885ca3a0c3284534b9166166166be84b9865885992f17a49c4596e18651c9b176166628cd464528e147d2b)
(br 114
(k 9 27 0x494709192524c426c2cc6495b136428e10a3464988428b330c4949b931305430c32ed570d11c24a48fa9a129182a188b0e620c518ab17630ca98b329e4c48e91923e5b80ab20c3d982182ae89b2861924a48c9312cc5348c92923a53cb7176ab80e10f55d16e4a5570299250e13045daba24c8f96329a278735a52b0204832a6ab8b90b925228c5da8656855d1925247c3b8b311e30451a5e1312dccb15725630cae822e4187726e494ad17e28d31192304709494ec0cf1b46e96e17259a5253cae8a126e2ec30d17192a18e127a47c3853114d2529a8948a185f9352ec488a145cad23a0b950c64a3213509496e46844962166518ad9026891d23e282509191862ec988e14940694ad412863844d4d123e22e30d31125464c111911723224c830ee47c2e54311e28c59a5e26e3043051719a65aa21491174c41f4b28c5464c114153430c709460614ac47d25262232384949310a330d4311f0b945c64a9ac088f96e23e464679171824c49283051730d6f0c333445c305191724ec6695a17a384589761294ad2f14d16e344305310d15bc5d8b332d450a09352924f49d9373441c28b9252626081bcd1172159374b70890b32dc6793123c55a52182978298c32b40a52448bae64bc5bd6309150c2dc6084e99a498b332d4b)
(br 168
(k 9 26 0xc92323a49487f1362ac9d88c9263145d88c9c63b4658e11ba34427c344494b94749d9430a3464569290e32ec4652b16e1721172e54b32c1bc45c6111722c5e9d23849d0465451a2428b486890a52cae8ab17650c70a4a8f81da7197a1764acb923e47415a4bd5b1764ec464a52f4e31424aca584bce32c51716e49452c768b314a2fc97996119196224569621d49a8a11727480ba28c5b96629a369161d29589b1122f44a51f1c66485b84292a1c45f89291e22c5584dc98a4a2fc224932c255c6794668845ccb14f52c14f32c4795b15e8b9661bcae858a823b43b4bb25e2fc8f93b314708659ba4884944882cd2512247864d25474989a22ec7193b1c229a9487b2861725684948516e24aa19921224744a4c94bc7482cc4b9d23b4949632a629ea188105f15a2fe23c910973a43b4a517f11e5994f0bb2864a45247f11e24ca381d12a3b436ad23754b04994d52c5697e0ed2949494d0be12c749621ba979965a81168c9621ac3f88913a24c0a6315752c628c0bf1fcb10ae0ea23c3f8bf24c2c422eb48ae56858a8ea585896d1ba54d2f32c8f826a65a96274499193062fc5192f474282324ad85eb9637a1cc8bb56594cd916050d5b1063d816aad91950c25b2657c4588f29a8b94747445c22e8c94a9d94b0ad4d4e30b69621fc5592b13a24c4aca6996475250bf2e62c45192f14750ced070a3a3b45591f4f498845d4d25629a4acb913723e9a8bf0a5a3a5d44753d26eb085251d14129422c398ab32252c750a55a5251354c4d130452cbf0bb2545189d33e11a588c525e658589821bc1262dd293244ad1d2763841028b9c61173149a8b13a44753d0a19769885aa3e29a1262ac528693044d84994668850ce331626c38c8f16e2ec9d8ad25632c7491f4647695233527)
(br 147
(k 10 27 0x24aa39351464dc9e86ea822dca192f22e2845c850a3211d4bc45c4f52550c525632a647c9a88f2822dc50428c5e8bb0faa193717e51c7688511e314494b1464a59c624a5053b14705d494aa88ca3a4f445d693a47084c51729e166688ad0a69a2658e91174647688c87492f2862eca593b15a5d44e94f26a1928b9c60a545cc50e14f43251f23a12b32cd11daae9522562ae4f45796e16e8e93116350c38c9d05288d262324b89a292812a488a3952a58bf32c4f4e911d11d11d38c9d29a4f4275410cb2e4748c91c225e32d3108ea4a45c5692f1d2324af11d16e1621daa59964f474ac6ae89284896e13118c52ca39262621eca58e637458d1d32c4f89595a1c66484795f27a53c235253a406b2946e9964a45093b1661662962c4cb4945b8ad25e50c45c5f9c638451ce92743442251d1222849784a4a98c5244b78b894951c8e99622e7189f15a3847484a4891c627c479924586885249118d122a384b32c7185da8624a568134e32762ad2f12527c4a4e912f24a3a46799215a38497a3a15a8f8ed1e423a2cc64a4a5849894d25250c3d85ba5e166568ab1c238c7495eba96a16529e5051918a4a49e8494e31962b51719e3b44651f1a229e324a09190cb1928b85e8c92825e4a393d494768e10e147c688718e90cf1626484298a192548928e318a3e8ed1c237468b323c8598e914f38c708a11192f4568dd0c927a17e498649c63846e90a11925264a2e1d24bc38d1727a628748e116238c9d92b27a324b51da33c4a470a3e3448b068926314588cf1da0e9464e32bc32c978b128e12932c978b124a3a4a383a4cb464b32764f4ad8748e116245c494bf2964bc9e93538c7692b23e374678d12754508932c76af24bcaa8a597238432c3b52b25ea08588bd2fa8b8a9192584748e327a52452c9e89ea6226ea09170b14ac658a08cb31453ce31da9a89aa3e1724f452ced0a5a7aa491f1c69283164f4c18a32b652cd126ea49431522be718e11963a51d0504a991650cb091d22e4944bd5b38c9595526247d190cb28e67cdd1929a93b2b650c7092b14924a4ac648e152cc18e92621a22565c4af94d2769a9312863a470a7a2f44949e892a92594ad8bd2764c4b1058a6a5343f89e8ba1b43e95b13a674aa97d15a2f498a2e4742769288e93b2c651d3d08b4d4e30a5947106659253b421c988b13225b4aa93b3064f410a274d14d48f91d1d262858ca39c660c74a32b4829451ccb1c2325250aba8251cad9612962569ea3a13d2751714114d295310b2a92143494ab92f2c652441a7a192a0852a765e4a394b29a7188b9622967685892f0fa5f4b68ed15a4f4b098a2e2156959311c6384a1a3e05c88327456d2519218aa694938d195d413e9893d28e5246589ea4a53c4d55b27650c708bd16227a4952b19217e28cc194b0cb51c979431d256d1d22e1968c8a38fa57c9797326e54ca484ea4a5041ec74af62c4358c94641fca48bf0c953457862a5e1d45ed1d29e4dc8b04897e2c49783065d55b50c4795f2de5344597b4742863d88b49464a2e23a9d93d2964d4e31410d14d48e88c88b27a4d4e32564951f05f94332c5193b27a4d4ed5744c43f91913a179494a193b2ca56c29a9596513a2f4a193b4649896245ca48504cb1c26284943a86497a12e8b83790e192499162a63587b2761924ed712964d4e30c94f432ced514c11311250ad2ed191a23a47182c4551653146e9961a224a8c92f1d238c51ccb1e42325d8cb1a23747193a1923448c8e32bccd)
(k 7 16 0x928a199e64833cc9186a48ab22e18611f30d3b2b626d310e92ec7184bc6294316e589251729589582249896e16e47c34946a09a21252ec1765053b11726c3da8623c5b85892b17628c47ccf24a3b4c325e0959623e8569864945b85892226c5e8a92ac71a3212b58c254e925651cba8ba92b2964893d31450c2d447ac627c8c9622ed310751764f47b05d85898317c4982f8d151c28a6229a3692f1e451c979251634f45d4bb25c45c9d1ba38ccb)))))))))))))
(br 113
(br 103
(k 9 18 0xaaa762766293503895e305450d14c4274c31c2a09421c24b8549d26182a4c32f4a285ea62234284790bd0ea574af0d125c70a5a13e51c6185d4af0af27d4512e4c44d8e14644d49c8b70ad25c18221d352f626ca486086106127229c46942b493a27217aa289c8bd93b32e4bca3a8a2dd410a15d45941844e942494538935a4a93243447083048d1424fc234e90a74bcaf09714224cc31b6474850631262c45e89c860a9e25a25aac90a578264af10a15e5898712e2a53b0af25a988aa91930c17aaa87d4746d96a15b18229c6194209b284142419828b817a4697346c6196217a4951f16524a4e4d10af0c33046d8d12d42b647c8316e4ccab88ba5e16eb8860a8646d1911f2364952d1621626198234462862a3a2d43a8db25c1a4284ad24a24c468b705095a5481062a93a36c45c9291a6083e96a64824a3051b0a129c46d5d11b30c4953b4b42b4d102dcaf23e9695923a36cb518a4cd5f49c2d4df05523a29e649672be55c9a92724a2d43a8e109313b08712708f57ca34e453c9f46c9e89c982628519273b4d3)
(br 139
(br 162
(br 98
(k 10 22 0x1329c86d15208d13b0f2d285b96a9b85fafa4942c4499254642a28c97a060af29b827c8d584b694f11b5f49e9a64c41529d93924a2145749c96a464ab931554a0849a463e80afa7a939323046594324a9194104941649d1425e8750692ed27127304aa97e17e9b86593e19625c3e89317a2fc13d4e43a8f25544f8e548ca689391a24e5096211e2ed191271a60a12fc378b33425653712714334c29e4286092f24c37a6e58826e274bf46c97885146494bd0a324a2c5190524c14dc6991924abea3a1272464ccb18cb1ca8c8b7a6e12349d5f121554979410834c4b721c264132509492765a92712709f4f5230b550432c870f623a13e908e5464141264b50f21ec278870992a45d8a320c1324291908f16c4ec23cc12844ed272620a346c99959232a485d9964688c9231421429e8484b527c9312e027942ad850b1e4f414246c72b0298872a3213d57d27093a7a9189b9275246596e11a48421415427d23484991191a40c25552123a2869395f2321b425e5b93a50849c9d262395410cb12f14646c830ca5497a13d32c6088d12e6993638423a4b88328c69b060bc278e12de2342464ecab90a091a3642abe5bc729620a13945493e24a27c1851d13f464284e55642843944b8d321c7f072885464588d326e3794f08e9a651c55c92a4e27c72a7a13b4dc6589ba822345e853c5e8cb152cb89bade2aab693124e50ca111b2de236a38bb48c6985d96f1ca8c85088e8bb28e8d94d0b7236ab846a4a24a9d858c8e9321064b9551522dcc14fc1c4aa8a112313716e508c20c2a094d2323941745e93a17a4693e9084c85549b8a796546c98849a4a4ca42524359591c25a85a82da50828ca123ac1a6e4a4a8a425f4262508cb2762ec92951504998a09ca49d2f2e42844e49f054ada3644e8bd4dc27c4b04e45e94757c4fa6e53c590a35d48c834ca32be4651d1192ec09323a4c9552824dd3905924e6086089ca4e5088f02feae96150c4eb060be8e94f1395b4ad89c875060a728e89cb024ec3095d1529b84e8934c51b0934945b410e5d93a2846083a8bb2fa2351b5d41551811e43e90e1fc4988f13a8d89923a5e97e13e4dca187509f14223c5e8bf19657cb7a723444e4699271422f492ac226e505790bfa4aa484e537050a36608d324a8e86987d0b09525eaaa2f62ed195640a13041d4cb2ba4c4d328e26e34cd924e0ea9184e4a12ec49c4e52326e5f8274bb143305194f41768d8a104dcbf2528d93d4e4998d94bca5)
(k 10 28 0x4bc0b483291a30d3f27253c978bf28444a369b8d3474164418a11721725ba322a46489da4a24a6c9311c23449d09d8b91a638464a3a4849292f09293a6ca7a0a6af25551d2324c47092f152364689254b4ab811b12226d274b49189693d25e5c89c89314749c488bb13e5f848a3217e648649b238468a4a4cc304699652a215525e608949a650834ca18bf30497a7a1829292711206f33657c5f9822645b89da4a8c88c8c125e2845a4aa92524e8d8d3272588554c1232968d91928e94a13112d1a23c92949446413a6089304ea3255449992928b71c29080fa92982384bf2660ab8ad98b3049d94349c30c464c916d61c9693748525262224688a12c40e11745fa761472fd270c15d4a49290f22c49912709f4b468a5e03fa3634c979273044c8b115518326e3851b0c12843595910a4bc909722aa478609612dc17e0fa5899d305190585212e48913b1c292a3a5a824650861a862a2aa8e109ca4698a7a2e4a088903048f1462b69f8bf1655fd3d2c65bc5958b2c28c94d15b1c22b6988c5a9a29a5c9374b42e52f0aa96e4bcbc92d016ebc8b51829b8bb2725093d50c70a3a1c225aad94728611a1e43848309f972588bfa7a1c211a5cade8c9390b7131176262b7936106618e12d40fc0fa8ca8e1ac98941324234709472aa28e988c312d2e5790c92f24f450cb928e4642e53b1c25fa4a051d5366ca4890b16336bca4a5fc54d1d27a5844c42b2969313064849e94f51cb4854d2503852507095f5fcc123c9fa8e8c91d11d2424f561096a4aa6823c6651951c968a32625fab613d66c09b2b22ec8f0bf11e8ca8e4752514d17eb49414ec1769d8bf4bc336c7814acd81edaf03d66c6f0bb1fd195fc4f49fad20de4fc509a52fa2d4b492253c978528932fc3aa8615f2fd3901f55f286524b7a7255c5ca460cda4a8c93925e2fc66cbda8264a4e0a1a32ac9392ea4bc649234cc484988a095f494d905a921172a189c97e5a4584595811492ca9c8438b118948489155155234bf1c29b8384908b51522845f96d0e29b8c129a96858c8524e2c42c4909762fc2e54d4c412220d5927e27c57cbb29e2aa5f8468b107d2fc70afe0bf56460a3a1412fc6188d17217e3889b1c22dc2c2aa8a095557c17ec9b5e2aa4b58b0b72aa9b84f8bf48c70ab2a3828c910b92ea988c1091504708c307d2d44da520bf2e4a18b526230c70a4292a365e85082f45088d1764c53d2e46091b2724cc6c9960a1276a082d93114258c56d41574294732a250c9e8ad84493d25255c98aba59465a3215f1cd2d19224a2869d96525a2de22ca1aae1432ddc9092abadb894a369188e8279862465c85aa621312d4a08992844c47301ccbd50c5182f5230b948498850aae1a55b14324ca98309160c11857b1968c8928464734c45c8b5142968ad992c083e88d9432a246450ccb2944ecaea3a0a3232ae9725f814a988a71964eca794213b1fcbf1929c85388c99623c4188ca3a3241325291916e5085091909948c9f88309923c9b06912f284b90146469125289d23a20c5a8b111e324bf2ece5))
(br 142
(k 10 25 0x12f484494c5365390d95a4aa89b2c61069f88d1223047291b26650c4b84ec58965182aa9752b20bd15546d311723045697d2769091f0ba96292892ad24e47296a0b90bb50cb523e604991d24fd550aea865e939155286be88dad20a11210b92d450cc146c50cc08e62ed552fa236b491f1b23948d0c10b50a121d5d04f5444e8d927215d176aa943484c50c12a250c6308d18a0518fa6cad61ec4595b27e2a20fe2d49c9612a25e8e9139162628a198211a11aa184e98a508a19b28d823cd92b64fc630bd13947ce557c7097e12f0bd083285212d24942aa8d96247c7296a4f446d332725b8b694927a2dc5349b2724945355532409793957d3d0ad9b29286094a5f8a11d24ec49943136938266af969304a789f29a39457c6082be5f93d304a5062a76588d90c118a5c88d96aa185c8e52dcd309717a2ca16a17e5c9715642d4bd14610a2f4489622920a12d4bd4bc708509d217a51d3b5741255647490a0752945b8c311a274a11651625a80fa5892f21425ec194262850c5f92f1d2ae85f861559292ae98a5ec2dd6924c146ae92f2d29d83a4a12f4c112500a151cbbb4a1e85e93a62b022d42f4850bf17d2d64fc29ebf8c151c3065294626c5a98a4bc708e952417e2be2f5833158d0c50304c52dabf93f1622dd5904fb0651850cbd043b3e0f21824e95d146b18b5314bf1c22b274aca162565334e41d23046496e0bf46cb589c82157f0b94fc27c4d87f25c0f6ae96d53c58c25c872fd1b59446c46c9b4bc14f0fe8d93f1a54ccb7acac798a38412f26c27ead96b2dcc50bf46c39891186a18a18a396f2d4b2861d5d14612e56856d5d4bc27cbf81fd1b26460cada5ec08b1ade163584c13149e8c91c29d8978b28b6aaa2baa183c98a2862366280aaaa86a5b89d1463a46109d2ba9c94211a11b0f69c98a0f23997e21464813a304b72624ec4c942234b51c25ea4217e2e45193d051a922c65bc9ea760994845884994f25c2656d2b228ea4a3616a0a35ad494e4c534c8fa6e1821a51b249c5aa5e304ad12f1b2a482b442a6e47c939721830bd554ae9794dc5557b1550ad13a13a428ac94a394b92dca882e2569212b23845a8b28e114a4b9814dcbaada2ec93a3605a9422254923e9c8122568908bf2751b14a0a52c4908b5214c485b9460b71fc2b4a691a2d411a0d51b1461225697616eb7828d5f0f43982351b214bd14f29a7282c4bd4e46c8e14c42dca694f0ad21454d271315d4385551ca74a5a0d7a7e72872a5a06b3953326e26c2ba72ac217a748ada4a534a194927625c0a52a2979431425e8e91c23140408f64c85096e62814a48b0218aa897a5a4584a88a516e5882f52f4b44b4e92ea3849d04193d10e3a456d2f16517a3c86291a4286289ea8e9d8bf0a88b9276628bd136498628bf2844bd2d0e9142ba83788f18a2843145093b58450c9d98b25c4eca192d1425f94a13d2f4644b485eb02b284ea760851f46289317e52842aea9298218a25e588b912f12f2863e8529422e4ce8c5304534a484ba86584314bb5645a456cc6a5e0329692a6c89624bd5d041a5e9da4a16206a97aea1723141724ca764b416c8f1421a4264bd2fcb549d19)
(br 114
(k 9 20 0x992424d853c28d1f504a10c127220c4895711b504a895b24291891a7a2725f8c90ada4a9695f23211b2844181355b05098a274b791f48cb70bb5045389685b9425a8508cb4644489327647c50843a7211a38ada1e45bd5b0a113b4e44ed1b4b423c56ca125a2ed19171133464cb1969697512d162b696527a236aa93908d2323c96313a5388d846c495b49696a24632c968574a127a142969231c423cb55042da3889da8615a5388f12d32c32d1914356cbf29426c15a9289b0ad0cb10608e5890a26d2d0fa4689d0a52de50850a821968c85697e12f4f4448b129a3084d8a68c25a9221d264a6208746c4b53b0b723650c4ed2548c2622852324a50d5915d58c4b44d8c528616e9084b51b57caaa9e13e4a4af95d2aa56496826c994949896a1312dc2dc831328c8c911b2324ec4b49daa22322b4bb06b1163f97e5c89284b4b18be27e5e8930832b22147f0bd27c26d1f0a55b5190ab856a5a24c5893f23e41a6223e9d94f13b0832dc47c9b0bb4644ec5d89e232c987f13f25a24a8f88fa9e23eb18928a1a629d8a097aae82b5312822e426d255bcb5093324c3)
(br 146
(br 108
(k 6 17 0xc514a5cc27d5f314528ad0aa1ae3e9690e61ae3f8b71bc25c8715f26ea08af92214e419311431631ae5e97e1411462dca90e26485e91b10a27417a2ecbf12e2dd4114a31527)
(br 101
(k 3 2 0xad4ec4b4bd)
(br 141
(k 9 21 0x2fc4389f2ea0c302b59123d273043587d26221cb1242186748e10a094a09661ab2314468991462fc5b85682fc628b50a7abaa1a76ac94a484c11d22769385a9a23845b029470a8e1fc0b63aaaa0ea4e8674b49f86098a09d9823443a4c316e968e118a16a9fa721c24f8bb0fc3043152716e2a4748d11362e46182a4b90c50a32e44b4bf1a2528911864b8314a525a4684c5212b20ba2645f9591825c8ac94a14a588908a930c2e4e92d4930b90a5126628e10c117e2e47084998a5885f8c51c22b4a304b8d11c256d2d27664cd28498d15d45d89686298216d815644b4e952417249cb1093ab22e4b51a21372e4c50b518a49c791c20e10b12b44e85d12d3445c8588d6ac94a12e25a2461bca50f225a9b849c9695a314c1564ba8e109715a9090e1c2344629461712425a8e124e2429689d3a4850ae9212fc242242548852525c93b24e30c224b51c2ce89b0b914a1729882b25c89894a549432fc2e4ac91a2aa948e161c20c604938b1a622e4bf0b56449484891a0bf24e4c5651865544daea17f625211d23f84dcbf1311550854848d1d25c898936262528a395d49c14a5f89b2d43a49895d48c5646ec7496a49cc31c2ad8468a1a422c47089190e25a51929304bd)
(k 10 24 0x9d25a15458ada624505430f21f8cb989214ad1d2186608e10d0a3e10a5c850cb90bb30c5895b5542e5410b94645b8e90b910a9688c85b90a50cc11c25a82a47d0e608b47cad10a19218650d5932a6092d2623a46b8e116c2da2a4316214c915247d3b29e30c19c74b1228e56c2653b0c330458a860b65b83429b972b5861cc94c4b524c264a085da3225c214264a08932d48c9722a61e42fc930b66b8428d72c45ac1269894126cb71c26288c84d83784d8b92352d1736ad8b1651e45b8991c234a22c8c98a2e6264618b71361865a84d98a3249d096a7666c708c95d425e428e11ae1fc2fc5193266c648b704c98a384a18b70ada5e0964f96f4644647091a3242864649d932314708a92fc872d60c92145a451aea3a4384b72d60bf28cc508f9462b65b96b16d232978518e241872192152325312323146b8c31c22989696d19225e8c89788b5cc35cc51c250d8b0d727630c708c92ed6312d1c29e851cb1a762b4a78b7186384c1035d2d12d16e2989916a4f4d28e61c268462ade0708e6324394ec03958c731c251d6b131286314192b9a763848512d14711a4891916a26c618d727a2b6648e12a4325390549472865a89da3235c7082448f3258b16b1c2324bb4fc4ec4589691a17e15225aa393909950caaa622dc9109fa765551909691916327ccd84fd1951c56a76232aa93909d16a9893627616e9f91f2aa6482153b07907b184c515a26cd71c2c3896959282047986458e189f9729da320b71634b56d4c41195cc8f182504568b73244ecc51c2ab97a2ba3045f825c539762dc2722c84ecbf14621c4d88523c3c88d3052d042982648e109ea5a6883c8e10d10c11069789724c3846b00fab189d304a682c87d1344196330444922968d113258845851d2d282bd9d2286116a089748423ca0883292464c9093062cb14b42c52f0c3484c108f2653b17605e25a18258ac62ccc68bd9d231a1d25891a28e90874afa1594854d14d324850931c22e4bf2d462c1f45c8988c116228c9c92f09a1e4a513d344344b717e2d461a5a504ad0a516a27209b1f4b508f2b4989413244b4e917e3845b04ca421821d455cbb2fa2a45689d214a0851d212fc2825fa721d2af84296a1061062e4d788f28e8c8bf2722943a92662828e5f9525042b447862d6318156c56daf234748e11471d298a5a28225a97811e96870976ad9623a423cbf2d45049797917e4f4569472b690820cb51590469625a92151c5698218612158c51d3f3322b22425f563604604c58e125e1fd2d2440914b44e89da7e1c25843796a574a995f19927e4b44897ea3862897af2242a39972ca2425fac6418ad8bc93b2924193d5a430c5649d1c22b24849104396e548275592d42745a94a09d23c9f95951c136ac8b70e22949e8e14b4bb08325e50c1065748f13f14a9698108f04191ebc9435645389b51cc146417e16aa08fe3044d93d4e426c5cd5b1765d49c8e92625e4c92f527))))
(k 10 24 0x4dc2321bc6291f26418a4c85ea6226c9d131214508629312b52f1c22322ecad8852e415d3152f28d2111a13b18a9094926e3254d2d62426c86c83845bb32938abb0e24260890a7e26249d332ea24417693a72b29510608ca6c97a2340b91c217693890982b28385214fc20d851222626c9512f4ba8aa074a42614484c107d262285390a1324bd1a63a8938e911a24e5c8d11820b912220ca3a4e4fcbaa324dc4b8a11923648509089c8a0a423249b9521b44897a30411a5e81e5271751545c8672a42c46d093a42564c11d44e95114324e3a46085e99225c509372146c95a0cb0a14e44d9a62e4918658c10b694248c27c5d97255c3ea76272988a39a69089c97e0c126d191ae3647089084845895a4ecbf27216d26c2dabd98b22c15f2dc9b20c524bb0c156c50d3b48c1525d92146450456c234bd0ad4ed231a24fc485191f4464918bb2e47084c9a69398a9e825e62a42046a621824ec659a656432c4d94f0d248c5f9214e4ad8d71c2629694f41ae6295a15105096e98a7a534c08c529e65c575432da0c54bd632b2384bd236aa815a2749c89c99215751c9c8ba9926097a3653d2aa32c4488d04dc9989ba7226e659a64fc6b8ad1760ad1461a53917a0f2a48b72764bc24c2b44d9424ec8c98256c2723a9522e5270d31ae2b4d94f44dc5d8d323235c9d3148d94a2d409092f10a50a6e34447805ba8ec58b32aa48982294484c31c227d1914711b52408f525272aa56c5b8a913e4dcc3242384e90e147c46c70a622ec384618a5070a426092f2e4b5049d3117e4bcb913e5b414d4c45449f2da5caca5d429a1d461972aa94914a0da2b21ab276aa93e09756497821c972764294a0a357c4f842a421525fa625c97501ac8509710e5355504d58c5dabe2fd312e44c53b08549c509752c42e4c346c4bc55c529592f606f2ae28ca51869d89b304aa85bad61629c85c9961524fa7a09f0909521ccb78d2215371825a8554b70b92c4b692f1ae30cc58bb47c11b26e6188124446846cb121c9089f16e7484e53d25e25e4694d0c30a528c4c4b125e8d85aade47cd11b256858d311821310fe9c8c11d23a83aab627a8c92f0ba91a4f49789ea463a42dc518489823a5192141e42ec979422fc15a4f4a14e4a512f29a25e5896d2724c4748bf2d415d10aaa8ae9429b8bb27226e61927037abe15518b4e55f14e2be2c44db5eac834b3e0a50b15d55b272a781e4a116a2347f0528871a44dc7f1ac24eaf95b04691ec79460b11722ba3aaaa1945952731a0fe61d3916a3841469c856a4e32ca52fd311591c274a3605c97e2845a85c90a152272a783a95d0b5244c098d2725f8a8ada2c53124e8d95b0a3b169e817e56a5ebc8bf8aca9a8c9334ec26e4c49e9521755b49b0e90b72343c90a26e4c4651ae384594a88e12321d4b909114210615ab1847cad5b45094d2e448cc31314644dc98ab2122142234329725b8e155446429a5ba623a47096a908d92f52d)))))
(br 118
(k 9 23 0x4b42e49287d12e12e9f95107d1e4a5939262589be4f52325e14a1a296825a4b92214a5697204895a438a28ba18a4b9391629180b21c46287d112468d14ec7904b8969a22c4911769882e55515a57896826e48c5987d59c5890e4b92518a28c3ca3a8d85888d11d3152108e85795a274538a948c968c320c93832c1452f37c9c87d25a4849393b15e5f9330c118a4e4021c990b12a483166aa8a51551d48e98a26244a360f6a99a613118625e5c923474a5933236314b512f09b37c08da4a27498ae254442a4e09d58c9b0df0b74bc9991b12f49c26c732d4125484978fa4c48d8b52c451c2dd1b2bc2c44c8c3276aa9061232349692f2662fcb914a24e0bd14a26e4295946c5557515f32c2952f5445949d02765895946cba9410d6b892f2d44ec49d512a647cae8a3252276a58cb27a4bd7f08da4e5a49e85a8a509da36b293d12f5555158c26457493ae25553f13b13155413243ac628cab8c316e99859454a7630c518aea5e908163484b149c484c34944949f9331272ba5545ca5ea384bc5a8871251e4bd12e2345b842a4230c6882aa46a365ca5a48890811aaa9729783d97a0f65289b07930c37c908978b2236998978b909b37d272d425e5a935186294b72ec07d2ca4945a9624dc4d88fac66f92d12213b37c918912e4a995b0a48b14bc5c85a9be938a88b52944bd3347519)
(br 98
(br 140
(k 10 26 0x1761422bc9f85752355c9d94726e9a93d1465342b22ba98a5e4ec60860a7a172564b747c4dc55c384609d241810ea18e12bea48a48c1ab697a465fd5d17a4ecc08cc82f6ae926a1852d5d2f6a38a598131a5f49e9595fc2dd5f0934ec50d5147c2bc5e4b8961132c093d3a51d09196e0b74745ea5e5fcab8e92ec11e25e3d99948ca9847a76608a313347c47cb72fe8e82bd1d11e2d4e92861821233051d1d2544a1a8e1432648e8e92ed6903a4bb48c708c15d40a11c2ae93a2ba2464ec4111e57cce9931815fccc83da6626650d51304b48ae84c9769eaca2ba0b70b71266081ecb72d49d98d474a097547c2ba2eca989311d20d1f26e56cbcaa2a6899860a465483054724690a4e04e9630b12a4a095e2ec27487242305272ae0e149d471362945c91d13e4dc6b93f24692820d4703c88321c2763ea3a06f52c928bd1163842745f11a18f28e6d4d19210d6a596e4c4af0874dc4d8b92b62765d8a52922fc15e23cc105a95d26660a3a634ba821d492ec21ce948d2713e1c249cbf9632664753f51413315e9d9314846885c8534af1726442e4b1a421725da5e4fc2a53705b85b93e5c85c952ac9475740fa4ec831621b44e9822ba4842429d9412bc264b92d40af5749d182528e11230bd4a499890b021a29d8bf84f87a50427d33276b081d255d5d276674be8a535e61c4bafe3857903a48310e2f44595e264998a523c1062f4af276294bf0af05489920c5aa5248468863c834cc52da30a593320d3b17eb384f8b115d2821169495e344528e1165484182ae8d12be3858156c17c242a392315d27c214b12e42eca526238410657d470ce2fcaf0d29065e45e52114aaaa7e02ed7f264528be2d45882f5412b222c1424c965246ae8571362d45d8e120c1d250417ac19592caaea8e22c5a8e10992ec528f600b552c832bc2f4bf27ebfa8e22c9306555f56cb708314721c5b8b52e5270528e12765d8c12c65554916132c27c0c21b4548b527cb932e58c3c93124e2fc21c28c9f24619c51c2bea3a665b95e13a1f4a527e345375142344dc8317617aa384986893e14d48427c548b7042830a422f436906588534b12d421cbf1d20c22c4bd9810bd48479087246608d1515470ab90a13e51c5492614520d231212dd3f2bc2c616210a2dcaf18213227c5f51c304555454fc830b713e4b84f96a0af20c4fd3b0992d4671765c83b8b70af27ca51c217a1450931022c2589065942ba419812a57f070aba5d94915d2d45143d98250d4708f15e043906a396226c7096314a14a5daf216a2bc9b94515f2ecb718128a2ec5a8b72eaada4e92a3607d13a5b8264a108d2be26caf13327d4508915d2e4bd1632a61d226e4c843a3e2e291a9615d2655127a4fc48c97a4a11f264658af27e998508a3a8a4f48f92327e2f2a897a1961d24bc328bd142a58a5a3e52426660a7a48c494b50c11324f5510c12c2a2860a7e5ba3a17213a1e44cd5d2dc2dc5f8fa2665748d0e91968e818c8311a2848b0b097518cb54c4e5)
(k 10 33 0x91a72123484a488327251c93834ca32baaca8e67c2658316a4f96309f17c3f8274709461f43845d17a9ca3614627c4586f16a35846c15e8d99b584bc96b2921bcaa946998b38f253c3065c49dada0d157cb59475f44694f2662f4b10b10588f6264659a691851c2353b07b2729184f94a2f51b24e5f86ca962462bd2f27e0bd2ba4bca08b54ec5b4ae88d8ea2dc4e8bd48c5c8e10e14e493a429ba8a29e4cc5f92f14536494943242554a4a9a3a42ba52c930b920456a3e16d55c3688d26e4ec9f8a32525342366c8d302597e4cd2328e136908b92524fd4509947c93a620b696317e5ac6892f51ca09592962e4a78e150cab93325235c9392327e0b51a62fc91a3629648d2717651c6ba623a434c2dc949b235c5693f0ad49c49d4d0d94bc0a5172978aea76aa825e2d452936989272b40fd3f2c651c2dc6886994a384af04689d2badf96315a5ac7f0ad29a2943e82eaba2da5344e95d12e2bc611a22d45c8e127c1064c85193e5045a96b14a58c938ad29a5f8529168da6e28246c3695d10a2a49f93324e1c26c850868a7660850a721374849c9272365f8709272d491a3e9a8438af3940f204c972132569ae26c970972c41264c97a3851f2861bcbb96b2662dc35c3e86b8a3294d911a3942424ba4e46c1c24c42f89b13a1f45ca365a82c45c8a91742bc11aa385793eae851a7211a93a360aa9468d8da0f2234be86d29434e8d96b051d2146c58a7654c7d34c0d717a2bc588b713e0fa4c48347d210b52e47293324e2349f94514a9782bc9393113e147264468b14ec9f94d46ca092f23e10e04793a9d87b27e51c9788b27cd706c9ae5e88d94a52c7097e0589552725b4750992ba4f8bf09935cd31062ec568bd1d252c978e548d250928d7182394a194528e12f3651f2365f821cc393315e3089d262214b791b24a2366091f2723952324e28602a85fa4a588af13e24a5184f893564cf83095160c21c49afa485472d28d89d87713b16f14949cbf29e48543147024d270ee588b950ca8921142b28af196919a61963943041fccb15e28cd31c21ca5e81626990e15d10aa78bd15e918e10be2460a3184d327c27c7b46c11b2843b932594a58af17a27cbf0658a311b2fcd30de1964f89d2965286989098232c65428c3e89f25c278af07d4e49294b1168d89d2a621493052a462369d95349c46cb71232365e4928850f2274ae8bf4bc8fa6e07b1268d88da4e54c1c25f88d93924a9d96509927c57a46214478ad16e4bc8f96a4fd1d0d911f4dc23e9ba4239415a23e27e5ba729b95128a20c908a917647527092a8e4dc598af1722345483e9624ccd30d91ca97824d3724e4bc8f97e1552a25d45d8c2474549692ba1e46b93f25e47c368850a51c2564a29311ae47c8e9871525ac92a72274998e548d3d))
(br 94
(br 140
(br 143
(k 8 27 0x51c276a594314b276499231762dcdf14712111297929286242bc93b5542aaa3a9a10a9387d0a596911e5089192720c2854d24250c60986296a0820caea4e4bca195104caf2296ae90a5553d0df35ca8aaa27c918bb1521944e88524254ca68a32863045b93d24e9f89e9274cc2766094a1065a91b0d739404896e428a517628e46c5f94326e23c5b96a938aaa6610a2caa98afa9a27ca388b4c42e4df0554df52c4887b17626c998a381ecaaa8eac93328652c51c79060c7b20c52a4e0e298851c854dc52c93a528d824cac89b252418419272145655514a6083042d5593622c694a3629649c5d931534a1abe2c649d5330c97a5a384304a893d0b725e99842a5a4fca69430b50b50f212630cb10792849e8872866083c9460a12dc650584a1304a549c4cca599613211e518b518610e588b937d1d)
(br 147
(k 9 27 0x14515906f2152517325e504225535f45f43508f15420d6307d2dc28aa588f14e22c932bc14e609251c28e824a3c95e19429c8501294e10a3788f0af2dc4992f0f64191d51c50841a4a3043489907924a538928a39062c86b0ee2424495e13b296579711523e8968e158c5091d2d40f2748990c10709065c4850ca2648e91e2a44e8a10af28e37c9f87f0de2645496a1162a44e87914256d7d126618ac91e4fc3f986494468570c6474a993b0f603a4850fe194a713a22c418b116a618de28c978b72ec5f8b910e26cb289114a172474708af2a224428637d1d594074aa2c2848952428c12429e81622c9823a430c56c2c9492a2c287d50cce957058a3a5244d95127e5d96d0439be2145892131a3a45847d1362ec830e91942c4910e94f54514717617e34a978c34744bd612ae5281429783e87907d2c4c10892645f8df4742c46095e0f25d96a9185741063a585214a28a287f1453a42ec56c85195514a491e1d211ea395e618bf15b0932b61745b4e915921456cb706f13a26c7b20c58c4885b8c69b84c4af29cb50c29222769b87117229c3285d9861f4a51be969411772761c25043b89d34633a2243058b5fd472e22fc5642fe5044b56552ca4943063d71574c08a193a11e96965565472447486bc2cac4b162baa1a8e3627496216e4ec52833aaf97323d591d23843f93f2ec2edab1410588772825842c5451be4fc830a28df20cbd943565472e22fc74b4208f06f1762ca57b1637cbfa8e049a8e4897e3a59705947085f85948323c7d08f2ed470b15dca1a960bb28e4796529258ca1ab2ada4a8d809f926908711222ec45887236a384853f2dc4f451d453045fa4a634c09512464bcc9)
(k 10 27 0x2667281e44dca72b27288f106284c30c326c56ca58ad9ca5b8af13e9992925a0af3943f8bf2dea98ac9860ae9ca9992925a2eca58c357ca88934740893948e8a111e61891136a18429334846f83053716e9f8a18bf2e40e5026e5089a7292952c969511f45884592215d284cb1762c25ca3a1ca5789b4bc141394908bb4bcd71c225e98829a97a4a2feb28912b22ecb395727a35c9f9371be9d89980dec593b083534a0829c7d1362e42255504e8c14ec2146f176ce847b6ea3a4a4dc2ece54845f92f32414549423c749161824bc57448a4a22c74a9623a5d84749f1ec11e5788e91a4d8c309b50ce527627e3949e93b1312dc749614842c408e4184b08ea86338a2a620ce5081948727cb902c51d2ae439591d24845a8794ec1c4ab8871424fc23cb108351c475910a14845c9866f8e148c16e142ab8ad91d28614e9b847a466084786094235d2f39417e729964ec9294a28a484ad83894505f90ec085d8b550474848814a548bb5049d848b02a285ca862d49d071684282a2a520bf2456500f2a5ac20aeafe584b68a923db117e3a5452c4708ac94508917e578565550fa5c85dcbea8a588ac9415945856315550c5842d56528633a428bb4ec3a43c88f30d21037a961595fc1bd3b11a28c28a588aeab2578e120c1652bc8348464982a386453b242b48b29470b5182a185a8852869094b1d2159058ab2419862bd5d0548fa32e4fcb1296274a1a8a9b84c4b50294850f69d89d9d2524a69864945b898abe4cc3a49294d2a457ca6aba0e92bc4f812cb490a2ec3b85d8604c15fc8f0893a55904294b14aac97215f08323cc305c90a538af17e13e2c42d8c311e57c17f244272aaa58af9769284f84f976176478af4cc234538b52662bc294c32a53b02e5651b52d423d255645f955574708b69852fa604bd96926659c14216e47a963a4b3abe2be62cb198f14e26c23cc32ec2ce529251723844a4c327c2764f8a516a30ca90c109d1d22c5250a514e4a4a903ca4ad884f8834cc4689296a578605252fd4551d2d0529411430a52ca999250a74a55d0d209e4d84f976a28910b713213cb910a0a711226d5f08527cc33942aa0af2aa5a8bb0cb16a5282e441a662d4a74ed2d2ba50498a5e37d1b)))
(k 10 40 0x51d3f0f6b58bb1374ecd70895545c9be2a2ba832cdf25eab95f47c14f26e59c318b925e21c5ba3e6f8bf302a59652ba98891182514648b515115a17e988e116e52523136246a084491f4e43e8d92864cc098a966b88747ca08bf10a48c2466b9632ba2ea5687d1123a4aa8b954413223ea593f11e2752f26c5b545152324468b71c21d45a94348454497923151172285211515ec48d5f0a150c4dca19362dce5055c242cda962ec4d95f1225086f95a2fcae9410a15549ca3e3945a8e10fa2dca188928a2e491a5209b4ec618e115e1f498a3653493861837d5f23e0caaba7613657c9ca6e51c47cbf28a4845b53f1572962446c8c128a4fc9089b4bc48427c4389318657c35c619064e4b1a3e2743c8c127e54835cbf23499843a4e48c24e5fa361365d42449d2ca09b5046dc63c5f89b282a29b3145674b88c109b4e5470e94bd2709892149c4f93b25e5558902a6a092693af62425e40e249aca2744849f25e548b593b3649199217e49c528c350c13e1763c893a7e21424ead98752c49c9d25e0fa0e6bc98224e9988f94b364919921273243251f2e44c447d4115951c15551cc95142966497223e9395f46c5793714a4a4b7054d210b6a4249c60a8217697824d2714746c4f95525e5bd451894ccc917e0a0a8a37c3f9532ca2c460a4e4845f8910a51bca78a393e50c236a088d89b51ca696b14754c948608e6294b711b4ec49d3325ea59692be48c1f49393313b2d68d84daa64bcaf92347c618af26e5a8e149411a8f97b2421ca5082853723e1423fabe142494748891e42be8f90609b8c33946ca3e4d898aa23845b94309c8e50f22744295d1be4fd3746c9380a737c4e94319623cb10c2544998e508513a908172589be1a44c9332b460891234a482766f95a3c9311d20df24a4387913a24c998e515e448b70554a39514c4a293927e1a4398929864849b8e937c4893320c2347d1431ca5089f8e526c37c9b8609424c47487d15e4943ca363842c48da4e91811249a3e27e2e52307958427429479544112274aa8458f24fc6ca623185c89d072972515510ea1cc3c8af1441bea18751ae2e4579621d21d498821d43262544578c6275210a595a1212b46313a294550fa28448828837d1f09c86257ca893b2ba145230933649fa622465452102752148c8f8d950c1e4910e52847f1431be4fca3a361551212b4df14e1f4508e911b4c447d251234dc3946cada0b137c6c8911ca5448f93157c8d047a46938e12fc29e2c29989ca4aa585d4428c111b2b55111b584a692555447c4daf64dc364aa8aaa362aa90897a9e15553cb69794dcb71511ca919921be3845889284bc9f86116e529392669885116248437c7312246c26e8d93630c9391213746c9292f23e3943d9271f45096a8e82864bc7097e235211212849f86f93f28691837cd71160df25e6b8b724620cad186284bc830c989beb68928b7182534988fa24a578e11122e4a19392aa8f8b50b92aa949270538832ce4fc9392f182244daa461be50cb92b62462e49993f554659370a516e48c5f814a6f8a34c4b90ad5fc2dd3716a24d1f0438cb48c37d1f0919be484528ad0ea214729271225c8b52243e8a11d28e80a213a388a147c5d92528256cdf2862dc99927246a484dc2e46f91f554938af9274c4428e524a469391d207093b51c3f95f18649d4315f4dc988df09b4bcad91f1d250850c8f8e115e1bc939252d6a38e92621be9187b12324c4dc5c8e94bc29c98a765f94916a8da5a25e11d1fd2528e25a0d92a4bf2768f87113925e4d8b70d923e4693f26611a908a88e548c394a10bb2962aa9b91f28e0ea56854d4b276534bab1217247d251ca4bcc91c20912e470897a3a30c9f92350c2424fcbd8e129e5b830490992a393b2b257c9793118648c3251f2724a48e92d49d3d))
(br 90
(br 142
(k 8 21 0x1f4931232e4af8a111b2bc2e4509324dcbca4227c358792ce55434cb12969d8918db1824dd2d0b914259ca58b11b6a486fa62183162318af2e2186af8609325e46fa321821628ca6615d2722b5271be0fa2b46fb022329693b15e9781326f8bf09686b2944c8f624cb90f22c49c9330df03c8528fa0fa58a322e42e4bf0b117e3d84d8a12dc928ad3052713e8f89b93314b2a2608a582dc5b13222cad95e132b186b0f6172c5a5e1254bc4bc479251f52912f2ece51c22da2921722b4c38694ed1b25e49411b18cad24a6085449b2da4bd4d23228e28e90856a6e1dc9796e47cc9)
(br 146
(k 10 25 0x1260e69685f982a385b9526989195e12d15e69a9e08f2c42c54b10608b24cc91761266189d95a50c3d8a59d236c5fa4e0d3524968af4fc2dcdf072ab22e45692717e384748db2969b8af84d9be4fc99864893534918a926e4a52f048a5a3843e8ad12f2ae22c57858a5aa693b0794dc6f9232142fc9904998913616e23485282a38a6a7e5b4699430ada96594b98d3282265271c252c6094d2b634c4ea7e55ca789910a4cc5695d28e49d3b15e4b49b8df25e90836c918c315e3845ad4d4fc1c29fabe08515a5c4ae94b2723a53f2fe57cab94317e2bd3b0ee4b4384172428e1574574930e11a2a68618e11b412c8d0a69264e8699410ee3a45f8e1524554699230ee9d8a58d32bc4ec619412da2445795a2b23852d51c5c4224631712b251c9a8a9134189ab0db1d225c54abe674968b890a264a594d1c210a9d9654dc5c45894708514a52c568b957c3d8991c216251cc314b4ec24cbf1d236d271be8d88d94d1062fcaa9371a20a0a6a2a6939921a25b8570f660824264a761ec4f8af61c20ca58570da29649d8b16953c989330e62bc8d8a61862dc648fe48c27c58abe4bc0f26889f5c416268a523844ca3e10619293851ca997113293aca24e2444fd4d2e2b98a6a9260418232527292264b898158c29a4889b14d5ccc09652e2ac851c0833249f8bf13ea39531a2ab86d5344d8992bea2929049cba9633a49f8c113637c9b92626409151c5da4e14723424c9d3251b2463453b0162c88589824892f02c4e917e489262b2c08589022ecb8a4e36c4fa5a13f4ec9189f25e564938c925a36cb905b15905b1be9d9295944c82da9a18216d2714d020d4d2444589713627c7d1213244089d8b929a968992144dc1628da5a37c9f896a4e39424227d652e410a418b308daca5caae1922e54917449c5946d83e9828d8ee2761322e8a39375349313709305c93a9d94946c998af90a27ea6a6a0df4ec94a46618e100c12c4910bb2fc49a8e36c6486493e1a29b8649572769fa364bca50a3a360468fa294c11324a444a8a27c6d9530ab8a73053312908d10272a4602ea8e2c54526a504459d21325c8e1016d24c4f8589d2a3a361d236941266a59812de48d3b1452964847087325a9f84692313e2dc5889914a97852c9d92207d24c24c792346184793222c6084c91259405d564a293b14524ca69d2276b88ae83a55d16e8d874a8a48547112588db147204528e1172938d12bd19)
(k 10 31 0x12130c5b89313e13230c98a468c94f13116e172618b12424e52714a0c1242141524e909095a52468a724ecc90ad12647c70aaa1d24e4ab94f27e1d260a9657c13b1f4e951417623e90a9a9894325227e2dc9894f2d64dc24c909d24ecaf9432ae47d2314d2762bc949234cc4c4688b9132698524e926218ca693313257ca193723e978df0a38e123cd79310989554eca58a11c230468a7e0c15557f098a4e579570851264ecab89f15e748bf8c328e4843855750c5f95f0c91695347489929657caba5e37c13e1fc979a210a5249799215a224508b91b41869092f26451cb18ae95a304af2be3a4708bf4dc1943246885c8118d11824bc1e88b66cb98a52623283292eaa8390f616e224988a10f60f2688e14dcab96d06492160c60815ac1a8e27c752da6e460d2f32aa08bf2be8fa360b094d2ae60a7e061a7e4f95d15d554a696313b17f4dca689b2621865c89dac6384830b909d4ecbb13f0bca7e4cd3b3241d2ae9931525345d94b2aaafa360c1065059aae5ca8a02655d2bd453a43a53b13b324689491c28d8ae94331a2fe748e129299a8e0b698d4ecaf827c5d30c5ba364cc3c8b10853444fcac890a764ccc147c4c413127d1b10a4cc274992e52f4653511f09896e0b12dd2728613e6f893a5e689211d22ec0b6979572ce564a193113630c0a1284b6848ae6588578d210637ab21ec7088d08f0af20c4eca724c0910bebca965b94306195f5fc5896f2a69b9d22a61d25b559276234408bf25e5d9711b62944da4e4cc0c2aba0bd906488c330abca4e29c30c7b0912ecad8e13a44f89b14a4c46894926e4cd4727e13f252618252aba4e4192f17627c988e147c24c4692f14a5c88f9be8c847c9787b1822e491a4e30c9095a13e24e3c8b113916d26ea5857962988df042a6e9780c357c6d92f127093abaac9635341ec18c9313730d3b0538db49ca8a5248a321291272525b95508d1369d8db46458c94a9216e1ac978db0d25082962be938498c35fc9788d51d190c325c34846424e8c9862342f29395ea394f1274dc7d0b726c6320c6f9391273443a8ad30411e12616251d79266574af0f630c5755b0ae8a91766193b051c8312e224b11421864787f0de15e23c9349d7f15d0930fa224508a716d57d4717e4d55709d95e4681523f9869b8ae93e0a70af20d272b64dc9aa5e8c851d3b2b2aa94f292748e108f93e02686913a2944297637c938f68c81ed192424684f92618347c6f96328a4c4a79863846d9728da5a2924c48d92f23e5049492d2be50c5b89b03064fb3e14b60c60cc35fc9f96f23e3196325e13e2942849b23e58c1863d8a113e4bc748b70fd5f11f1453049795e15f18cb90b925ab882947b05b87715e4b44904196e23c350b74bc634c405053552c9f830b02b685d31a4cd4506528a14a4e8a2ada4bd5d08f93a5d88d2644c408d93311e3e89911a60a8a2049b92f23e16e9892d57529464e5)))
(br 86
(k 10 28 0x4ece51ae2424d4a494d27a978c32844b890a520e24c46f92112e07d3945492116e469391291e46c8d118220c344a147c9394109709706092e9093f26616e938db1864bd371a239525072a6e8d8608df1353a4938d9474394554d1037c9f1d23948d1064fd3b09b53c122728c10ca1e43a81a2608e52621e46fa763651b27e5284ec6f87b16e4c46da3613325d3727e4bc9484b9065c85c9312bc6b82ae134c12365284296e194d114d4c43453511253ca18d90ea4685b9063a46da4e30c0c6468d9052a365b4989721b23c8af0e535c26221cd12dc03f90a304489a2294a18df23416ea58971461d451c8746c3da4e1ca6188347c37c9087925e16246c37cc113e469271d23651d0909b614a37ca49822625b8d724e47c6184a44d14926206314b21c9891b0de52852a3e2693549c47c49c9e94a50c2904e4872948d9294dc4e84e44dd350b72ae428a52369388f286618cb3441a230d1b27c0c290a9384f88f294d105c52725ea4a3e37c3e93329e35c909624744848d9d2364a111b02c4bd8cb2142dc790b927c21ca5052a7a48858a6235c4f4c12346189d344728d94952d0c308ea5a6d84b96223436caf08d4ec4749892927614720ca1a362364b8d726e4f42152523e0c192e23420d6d21c14c2149293b234b137cb913b49c13537cb913a4e44889b0f22bc6185084393d0b12343ca5a4dd271ae68846c5c89b20c428af24a25e6b93b3944b48d9d291843893848a5e1351351beaf843848a4a32c3493229c21c7d4bd1d3644e4a52462a248c529b61ec1f49f1213a472847c04e6fa3a2a49fa8e36c2b28f837c52a3e30448a3a36c9f89f4bc4f452d1d1ca4fc27e4c8b137ca0a461623953b0b108936c4f93b46c939725f82763055102854d5945449aa764dd2125e2c225e4dcb693610a5ba7209b5449a8b75248f89793926629cd94742dc5954d4f4a08a924e2ca4c455c98a42554136316a9a4251c9f94b2664bd1f11f16e27e5ad6946c5aca389090a55447d3308746d391395246944d454a425d49c847d212ae4fc618d716c97a7632a6c923494c9)
(br 114
(k 10 24 0x8e84191b2924ec8e91f2e4a1813b50c6d27e13432d37266574a514305c9312951b0fa27d2d098a369193d11b16e9086d93a0cb2951d0b747ca10a52365f84bca08cb2664389794e0fa0fa8d8cb112318998da06110e0871c56d2dc4788d94e32ca12363e86f27a4b432ca727e23691832d5d27a9984b4a12facaa8a1452dd290a513e2ba27c57c47c73136262b1847c7d2664384cc85564a1085494b72e42845381cca12e45d8a191b24a328b68a71262e43e8871b42e4910508da4d93214e0fa8f81fd45284499250a727c1dc99133144a48af8a156432846cb92922646f1064e846c9494a2449297e2ae2844dc91a8a25e26632ca514e24d310a51968f8bf2bc2ec12c5d97262cd70990992dc3793f28604cc6326c24c29caf83193a204850ba2dd1b07d2647929474896955494c3065aba29c9f88f8cb15b13219650aba14a5385b8f297865af230c20d254751903ea6e48c56429c265631462b2578574db2847d0da2a64a41d226c7d1722844ca9615b1f551021c834cc6d1332942853f24a8e86d89b1590994748f8ab91d23e58d5f20c4749795d2ae94a7a15923a1347d02ae3e8a72e5592856d0b90732440872949e93312636c7d0ca29c4c88d9331b48e942a283b81845f0de4f48505289b57d5913d47c47cb29490f626c6192511f14a29d334740fa5293d09a2856d02f93229c6509b85289b1847d09a1cc8e86551413c6d1e51908c91f24ca791d24a5f94d3040b626ca99471964dc49a32015e94abaa593729256c659511368c96b24a8e91b29e4ec4c40c28c85f0deaa8574a08c2544cb03a03f13b504a792d2a2658292b617c24ada1261552326591b4bca70308539121a42246f10e8c94f116244508c11342824b5451415b49781855052f2762da8d89aa3e126269230b7286998c216e4bc4bd1b24637a6230aa78e20a2894a8260a320f228c2bcc11c49d85b453a32174448ad9424dd551f4a508f11b214459371460baaa88927c8d096a861425b95111a2869b91f23a4945f96229e2a24597b1862364c4748748c113b0e65393d28535135182998538c3464c9)
(br 82
(k 9 28 0xb91b4a192f2aa5244e91f4b4458af0f22a4a893f48c489391a6364688c119246c93933025c69a3635c23469a6e25a32c9d9be5c85c8d3069a3652c9fa760d3304209390f29685fa622bc7d0c112334c9c9311bea4869a661be97848c9b982137252609a635c34d3f1234e436c69a6625297931284123304d349c9e82fc37d2d2ba1bea8885182234b90f22849e8912724cc93a3e0fa08b2345f96912e5442da9683191a4ec5f824a626f8610df27407a0fa469be8f93311f49c46c939a65c9622a22461fca888b13a2486110a448304a13644bc21460826cc327e29c4ecc125ec18a309b21d1b3251d06d823ca91264d4a187d1725f89f1462351b12217e37cb106f88d2e45f8912728e93324e1912b2608af0c10b9162498910914b457a8e24699860a4e4f44f9a64bc13f12e5c8b693f52c3c86f8ca2451d2724cc969272368f89393b25224e6089d85193d51c51d5f1594dc948b134c4c89b8ea35cd10af91f1945881ae6f88f4ec9724e07d4744895534c4dcb71b64bc68889364634169215271a64e8d91521623e84689c94503ead29393a34c8f16928a3656d1391a69e82a49ca4e28c2148d1a6388a492723e126236618ea5ac54c24d4717e31899a5e27e34c4e56d23e4bd3b2466089f88f9b251448a3a648e149413a13f16d264d382fd431868f95f5740f23d8914cc5252f304bca3a5545752d2824f4549350a385d97e10a9f89346c51c9f23a0919222861f4bf51c9f91d266608d709124627c6b8a94dc97a4a24e514c91a238519)
(k 10 30 0x30c5f8a28c3284172508792c46b89b02e49911e26c49a3e1469f88b0f22c51d11d49c284d11d201065b8975542dd6526a4a4929be15d4646193512613237cb58a74bca788f93715e9286f4849381be618b71268f8af0de28493a3a514b904643789f98629c4c8b72a2232419be4d4578a3a4e49437c908e937c37cb116e4b86f8ce2ca5389312226c578a124e8e9724e5232363846886884c9362a47093124e4745091b364648c121414716e30c9b8a91262c51f17e11f14223220c852e45da463a435cd937c488c111f1a29c8d304c44ed23464b924a53d210429be2e45f8d323248c6086fa7e4853502e4854645fa4e1be49c750d9474a08c94f40b916e2a461a3e06f2c46188748cdf09136417226e4651d1a26f8d305c8b137c548af0f2544488d3272918fa0284832e47d49c2466f9271d48d8e91c2304648da1a22dc05895124aaa96317e53d1f17627cdf1a64849394514f12f0a12654510a1065b84c8a72c42c42c54513e5d858a4a35d2326a2443a91b2e41be4944c8730da14ea18af4ec4b94919612e8f96248432c9f16e24cb914202651f2e4df4bc938912368e8e91c23046491a18604b82d8c320c5f8bb1426f89347c3a86b812e6fa6252411a4fa868e8930ea2fd230c349c6d97224427c619272a224c6d8752a422c538af1261544f94904b9be8f87d122494329271a21d49c96246c748e11b23052d2661be0c94941266ba6a514709313640b94ec479314d49b9891365446c8a14842e464a5e49c8d8d3098a423848f8d116e3046489b23649469a461212e4918d310a0911a69291b2426c8e11923449f1120176b889f17e6f97257435d4517149c5ba4608337d1f05c4df0df51c4f92748c8f8590ca20cb11224d42ba494b94849691b1d2344648c146499817e494df0df0439be9886f96227692a461846095d0589be5454512d4dc25c9692f4fc47c48d3b26a4dc978a724a4fcaea32244b91424cc48c28cb292307d0d62c49e8a1a8a276d1861a9a60860a5e37cbca324d492a4e4e428e60a420af2769392d13b304b29d228a05b94296972494579352ca4ec3c88d17e3a51b0276286a591b2c451a4a36c4f97e22449c9111a284538b71366c8d31c21422923061f49b89fa6a4284d9828d88d9461210c15253530a5449e9311469c8a8a9a29e47c59419448a3647d4d26a48cb713b1b2978608d94944dc6cada464c94749d))))))))))
(br 111
(br 103
(k 8 33 0x4d8a29b65694d172484c91322ac948c31ba3a4708c51aa1a238455c709212ca464949362cc618e90cd1c23a4629b63b84f416cb18fa15a4da5e15a4bd4136cb08a327e3445d8b924264826cdb4dca3868a460b556452943246938b3262374629290c9141345171233542e4c31d23852d09a99a384618dd27232450d290ada46a788f129464929b2282172374978a316a68891a6230c2c2669311ba6c854943484708709b63a4850d51863342a448cd93746482952f11251c4d93110a5049489536c2a4c51d24986682e523135334d902ce9c8bb4bc91897a92389924844e42d4649232e422c2d8a349c559a28f896828c919371162d88f1122555b030c8b972a18594a3324458d612328ca71261065d87b18a3a4bd)
(br 159
(k 10 32 0x538258d72a68f86e8409926885295207d45c6888f8c924a8e9312c416a8e8a5a3eb585045a992162988c517a3b46b8dd1ac2d46a88718a29c3247314a3746ba7649847cbf1172c40be5689f11e29c324b12824c42869685f19229cbf1aa374d11c23a48b04caca5d454a82524ab8b5089031a3eab97224c22447c871264d4a097e1125381722fd4947ca095725e8e99235c5b5311ba142628d51c24d86a85249c91d1723284e8d14f423a0ca8ba3e34490b322b62928f82e465344ac844a42d78474a997e4ec68ada11d2e4b109d2f44d4a896550435c5c94e64850a623847494611d2fc6a8b51c211a3849b1d23d82748f89795b13e518b70cda3ea485392623e1265f9351aa475211d2504c928e314769060671352829885f9672ca55c9d8a70e615528c12a51a5a24c2c426c589510ea5f4951cc24ca747d1d16312d26c8fa860ea04da7296896a622fc9d9691310f6a5817d1d1d51f13e438aa84da6250d3d1c2688d717a374768831d25592916612703e92d594c92621ec61c10a648732dc9b1ba2d45f810e398a717eb189b2aca19a217e628bd1aa3a47692911f2cc70858c6a8b1143204b58a516e558559461a228cbf0ab2cc555472521aa628989da2e45e8689923a51d4ac1293746a8c522e2cd4912f22e2cd2d11755c0b14f48e89b2fc9317a1da8f82ad2918a3b449a768c8312498b50d12b4548b114e09322c398552e62b4ab92b2fc419922f49d8dd18a3b49487b0d110e3149d87d1d21426e8ed28ca388c88b9ba55824cd147c11f272688a728255818cad11f272504539a258855a421166287682b4908992a2504969da4393b28c1dcb717a1a2464c91d28e88c823e8c96525a768c51424a47d2cc2f4908ed0932826494a0589a2374648c51da458bd14245c8c92927620c4746e8e92cc1dc5384ec15a53a3e648bd4e44f45e91f4640c22c4bd18a4851d0c9374324d111717a4dd291d22a22f4ed28cb91c2918649191432463062848f84b88ea3e4bc369232e4409925049893a272a38751662469482753b0d74a49e8aba42324959aa25608e9173241dd2111923c59972a893125251c2560ad4654b0b60a1a8a8ca465c8b51568f96215a16625456a76232234b0897a6249c8f9721ae2e5290234568b34ec2d84695717a9782da3e25655a3211e5a96214d47c9d91d2524f423d2148c60d5304a8ad25653c9484ecad17a20d2313b2cc23e9186ba76565614654b11d246a19da1192564c8a11921d4a39ba3a4c30b184497e8e8548a513714d2420fa9b9260ea2952d0a514d2c296a6a2aa4641f535284624b9a82538730731262a4478b994a5251710e0c24d4b88931521529788522e4d85dcb295969c8c8891370b48d250c1a5371695148ca3ac19532e21352ca2944490ea08969422ca3a853a5e09a284990851375149a8a505e8b95a14e25e5282d86f3124d425c428e612d4d48728455442a3a22e10cad16f14956c8f2fcc91251372ca4b49792b474c50a0aae5cd311d2384db08f92b023aa98a30ea2948747c9593d52c2d4a283b51f2545096111949c9ea4617e1e4690e6588449521da2c63b4af95321c1eca28b109728eaa8a512b08747418c5984a93d0a62c48719c259da23a04e9062947b0c625cbd16644a4628e30658d2b0d654c6f2e425448c4b8588f61bcb9152172294a13144f85c85c83d94547cbf9732a61cc9b83d94a5e8939568b8db1412462822249ca3a28c2c8b907352449d2b27a0ab4c49f34414eb19a3306156a993b2964dc8c92b13e2945c91726c3442965292d2a66553d0a71464f8518d127a4a53118b5648c9ba384cb)
(br 168
(br 116
(k 0 0 0x0)
(br 112
(k 0 0 0x0)
(br 104
(k 8 21 0x1265a84497217c1ec8d14233435c51d1d27a0f62d5472aa29d1d07307554c3d89335c26d2f2be9894302f84a9492fc5383994126d1d2246695623a156a382acb12beac850a6a15649a4a1ae2b25880f651c9b2be2c4254bb1124acab4c466ad21560ab1ae969531469892510a053a3a5591224c9f09d8d71ec07b35d1f4c466ab62b22865d82fca195608d15604492a5597e24d1f2da23e2c54321c538aa84591a5ca3a1551568e88eab24c84793e3352304744ed41534aa96926252c9b24a29614b4c429698a5a8ea3e12a5b5231232e46696e0be0864c8a303e88522c2647324a1625a88f92f11a5191212f2641cc4c91245cbb04c92556c9b3240ce9595b13150c2349a8b91ac5b82646c956524258a489927c9b125324499ba0934c4b194322e48c9a92b0d709d2d4588a7474d5)
(k 10 29 0x890db45c668dd0cd56c9c8b31864c43554323e4ec91929025e4e9ba9491d24647cae91717e1aa768bd14917a6b8db099246568166959311764c9171aa17648d1d17a35c6598a335190ed18632c9591f2463744ecc548432c0cb2f53b35c4d8b72622cc61925286464464d508b9aa6d8658c348c2520e66294a6e8cd284514aa96523a0fa5a459461496a6a5c42288b935484ad25c4bc9aa9a26a05b4bc27d4112f4dca494e5cc2b5210a74744dd1729423c1f4458ad28449986016d2f22e5289d2842f88f10e5d85d941242464958ad08b1192ec9d05245529424d3d0a3624224528294abb3e2922a91924c274529210e24397623e13651ae62b42745285b0c623e458731062b45192e8b849849a4253847d6924a464918a729a8e84bca512f2824b44d48708513524c8b92e1a44584395a274a10a2a2e44852a3a2de2aead89323c2844eaaa6d97e14229c5693909c94a4e94d2326b8a29ba6486d8b7286504439124945e8ab2728e92926a23a9d88c8f66144bc36d1713613b28617e6491918a32d770ad1410bf324791022341f4649322f569474970a08db3247692956c6682f49735c25c6b88b93b1ec958ab30c49424a9b89ba2e6b88b92e1ae9a92f2561868f86b82f4d71451d12f0db4d49c93b2560ee929921b614ea084d9ae4085395618a6594a17a14a768d519a30d23027cc523226464a56256618ab25e25630c20c51956919ba23a36c768c319a11f294d70618919560a262a566e8bd53414f30cd726e2fc6591925648c4744d8cd14a6a92f11d14a4eced15618a5b9661ba2ac2ad1f166246768b717b30c9b85f9b6465313640730fa12cc58529762b9924a49893b06f29e1e49d9662dc628bd1da23e658768bf3221e45194b4c49c92924a47c13b10a3544aa4676a324b43b4bb11a2d47d0d531448ca50ed3645b85da2e2426489582251f48c5d97a25613b47d191b2294629968e80f68c8b33b41470792b4498953b5192ae918d92522848b91f30c669620511b24f4ba9432b21b220d5d16a8f92100d69592f27648c28e6c91e29cbd1168c825c12d4d0958ac98663d190c5365230419462b28c8c34c4bd14a0a3314b716a8fa3a26c48c8f93b2cc9a84a408325c9d0629462aa3f83396291a32106162619422529688c91f4dcbd16626c4ac5e82329da565989b2dc66852c9da3230cd945c1b25197e2ec2c453d211020c34f4284a32920a32c4a484589b10e1f4bb2945ea2e08a22e5d91914447427c4291d2420fc2d45290e5d8bd2245542941128e8bb08f30d6917aa4830cad97117aa492e4e44d4bc93b2c2a6a3e29c0734aca78bf2ec15c530570c32ec7708b8a52ec53c974f4142264bb20c0ca528ad0218774ac5293a518bd06517a087194bb47c1464085da422f4890ad0732eca748cc90598429868c8919b2272648a73741194ac5b94612a618264972cca188c97e11e2cc4d8992d42945f976768588464bd2b25249e8bb1b233517050831827695a46439170a9a46b193a2465197a2cc66a3e0bd47ca513b02c92e2cc9e9192aa2d5231192c4ed1591b23349f32cb9))))
(br 69
(k 10 30 0xc904e9921ba264891c25c86486e89b29a254aa9312243246b2dc13e6e942172384bf0b724c0ea5f89313135cab017a51a468c8972623544d98a0fa2725c857d234940952e49297e9884b49597e2624ad2321c1cc5fa825948b9191d2334709621314b4448d513e284708c915a172324dd16e17e384ab18a20c918fe2943346b8b39ba3246a86a98a294a7023a5590e22411a8e8b71923e89b3445e8689aa262354d722e1328c8e91c209c892a621552d2fca48c51062848c9171c25c81f45b943156474d1172142588bd1c235c7493723245d831ba294bb09197e2c4568bd1ba35c6282245292513a2c49ba2e2dc9c8dd2e4988a315625a1ba64864a461ec438668d72ac2ac5b9260bf3246ea8609b3246b87b1ba4c8538d7136988539aa23c4ac648cd282589a20930c914217e588ad0f68b89b17a5d8cd0bd28c558dd1aa8c8e156c4646b85e972334091a3a10a5c8a14c424698a8610e9297e29c6688f13e262284a489335c4d8b7344494959ba38547019a295172c4c51d2384b303b9211069186b15a1729a89ca5e504988bd28e3746b8e930c2468c8dd1622e42dc5998a3344845d8c323203f2ec2ecbf1868b89714d1ac2c47513901b4a11625ca2e4d4a093a14a4d81d5232b412e4e4a48a52e4a0a5e17e1465894125e2b450912055d19292235171f44389719a4985d49329c2942b41f4a7284d70a51426e9922463244ac9291253426c538c91566e83a8969325cc374b74c44781395c4b928249d2d15624c5093b095a4e438cd2c4d11c23a53d11d08ea465c85c89195635c6689b1320b32e4bb055cc185f29a49c3ca765892b0b312a2e4558f64c46a8cd30c48c894642b22acc31124e4348cd14aa0808d2462ac479869d962125464464ad49c448d713629462a423a4ed0bb0bb2c4334ab1421aa3b466a461ba284c30a11ba908538cd0c31620c348cbd45c2ccc51762fc30c8c9da484b91d2385290a304c42564744796220c2f9621ec2886513a29ca30ce1628ba4613a0632c51d25cbd1762dcb91368c8ab12314a5984c4498891328e97e35c08e96661851d1d296918d711226d19286314528254c31660c32c48d2e4ed0bd0a5162619423342f62245d8bf45c4752327606b2466184bc932fc538ad28425c529ae23a524a6ab225e30c29d491123885d8a7126408a68a514e186919672c40d2448a5484c915d11d1ec0e62b44e9561564c8472722e531112095a3a558558cd21c5ca4617e0da14e989722ac9d828c5ca6208d254ab8b92862fcb187314e4ad23474908cd2c40fa1563d8d753413235cab4c44489b172a4858535292484c934470a3e23e23e6b8918a50a549c294274bd1062ec1ecc547c48c6f08345c4f97222e294890b3374668628a688f8a12f4988792e445ca504e42c852a3a46a467685c97e334b11c2658a195b029e428a516224c970a522e50ab613d28aad91229c0ad4dd1d0ad4bc12e8e88f4b427c9b1551714bca112f29d6909a95727a52919242033294b111709f1451f4b589d29d370a717c25e538b625e4dc730de09314a5392e20c0cc25e4b4a14dc8b86f1065d85291e2fc4385f8a194a4da9a6482fd1d35426e8ea623a4708cd04b82d23b917284a511e26cc92964644a8cd30cdb)
(br 78
(k 10 31 0x314871369387d23a30d1714a1122849a92327635c529aa3b4504349ba18a11d1ae2f455a760ed1f52b0958bf2ec8702d4ab50c9d92b17a61a324c8224cb0a53144d8db16e1f46b82526a94235c9192530c2f4ed0b71865682cd29374a91590cb4c4618aca3a2324384397e0a74ec6191f35c4dcdb09b2462ac8b93b25247c8e92514736c768b70c52f4374c30c30c5294204bd2e2284d711919645c5f92523e4744aced1aa36c294bd1860e229447ca12c26bb5613b48c6592924a47c8e8ed1aa36c5e86e98623a5c4509ae0db4c435465a3a2464648b8438a527cdd1861774ec8b91926e294d76041426b9191562fc4641dd2322e6e8aabaa962821b621ca50fa5549d83ea4647c509312322326188c9ae2324c4dd11d11d3542aca502192e6d8a10db4c45e8509862326b898853a466eaea0cb48c48cab0bd2fc8c8c30a135c4644ad2337445c6d8d74dd995142968c95651c4c93b22e6e95926e4a49892525e47c494a523a14a4c44391d48c374528fa2626d86e98617a36cbf0a09661414946293d294d758c2ac9a92313221c6d8ed16e2f4949250971ba2aca51251666188ca6224a2b65091735c2324092526224aa0a3a14a30d1f0b71362f46189a9553749b8628cb1b65286a9174ec4dc2952535d870cb22e4c48e8ed1aa2f4528c31b62fc45c56d3b35d634e4d9017ea489325a9e96f23e17e1264d8bb2842fcd945c5391d02149709b10a24ca51129782948ba7a56d450a916328a294a717e12eaa89f4d40491657911e17e508bb14ea08295671368e84d5770895a4ad36c9d85d94114e13d1765045197e508c348c2b4284618961acd712d23a14536ca11b25949d93524a48c568d723e40815213635a821aa142968a510a4eca34f4ac89e945464409ba6484dc2f85994a6a92512a2b42ec569da2f43b48c90e36c5084ac91a322345991f2824b4294b512e45c509861b61232fc3488f12e294930d630c518ad3243642851f0d214a7699658858824c4c46d256093475232b617c3d962246518588bf32c870286495392928f9672ee8e93b27a1494b52b0cb05a8cb4b4a587e1d4475432ee9885f91f13e2b44ac91a3a938a72ac0ee8e9aa04ca464986f23a2242a89f146524c9023a286a0a9a3a859d314b4204ad112558dd127276102988891baa5936688e10bf1390f612b19c6c90e12352c768b347c9e9961bc4f81235149ba3e659431628b8b71862469289d89ca2e2929a830c5da9217623e9aa465089591726a58845cbb1362c52f0a292329ab0a3a6482466591d16e2949689947c1c52516a628e10918cb1465894916a56c26c891c268808330ca145c648d137436432c1868f8b32c45da4619630c5680c48d12e589da09187123a5951f2865e85e8cb2c4598bb1368b8b707723e30806745cbd30c4d8cb1762cca10418a12f45d89913e4bcc50b109ea2e919922526ea320a397e7693725e49c4c89f041a468f8659a22845a8dd24a2dc708c304c986564588bd2461862ec4c92f16e8f85d8b53b5190d10314519069192926e32c5f97a1767685d94a2465b8b51c21b261a3a1ba56a625c8e9)
(br 150
(k 10 34 0x6a8528b33b447cab0ab26423a3e89f0e61aa6b8ad172688499921260e25c9864a46c83b43b48e8d560d2b22e1723752311f3241467699636423a558b91ae09b134448d94c46a9a229618c2c4649760c947c3f9312ae4dd6b28e56c12d2b0e622e2b8518de1763d8688d713252c9491916218c518a51b25584acab0c60dd4ac68946438768dd1b26186482e4bb0fe618d920c598549171ba1766486e9292ac6c84a8b927a49c6a8c93452306297a1567686296265b7e2f86186a8d74849c9170a715a2ec6b9924a46e858996364750ad88f8ad32517286504988549aa29ca389c9193b4474b12521aa9185c9293144accb1b205892a09b1964a8ad0ca0b11964396a1628fa628e85a9ae0954c48f97222e648d53457d0c91364dc3752f04d9924386c8c952ca389f0f623a8fa622d45895b27a4845345191d49ca18a526a4bc9b8bd1aa3b46e95620c23a16a2ad311ae354224c934409b4c4d11aea08dd27256cbb2322cc374768d930c49c262558d52d22cc52a3a30c5e8dd1924646c93926a958618dd4a411a262558b53446e996b384c4d7162314978b326a4dc8b8689aa2945e8dd1720c32c44844da3e23e56cbb1213442ec68a82648d90648bb45c45d4d2ca57c5594328e8c92914b32c31421cbd29e12e534c914a1964644d8a54c42acdd1661666a8374bb30c6ca560bb10617e5185d926176a08a7324a382ed391868f86aa6232c1aa939a2365232842e49482eced1721aa2cc5689930d191422c42848c98a1aa8b8d71ba0de1724853d27224ca08d71ba648d90a52461da2f52b0ed49c6e92932c1769585c99626212b5349ca3a282938cb2b6558d70b53246a9a29d80630eaa796730a5349710a2c654ca485fab659ca6847b0a528b383a842a9a5085117e2b65a4ad14909aab6b89852d250c5c5670a7534a54bc2b65352f0c195a4f54f50412e306528c614459c87474c90f64c4629b63841725e92305888f9261125d88fa468b93b2822825245e8b94bc2c4ad14e35cc91664c46e8ed0892621412624396213664898a46688d91b63852508b891a3e62845cbb1668c8c31b20b147cc912937448c534534892ee4f4b483b91f48c7d2621561ac9188fa4e1463b925276438534508da23a15628d2b22415695855a4e23a8fa6249411cc926c16264972688e11b65b8e9)
(br 177
(br 51
(k 10 24 0x748d11c25586b8b91a2324708e91310e11d2314769474748c864a2e12b2dc4acd11c23a485117256375255244aca494b28e45ca1863246292648e10fcbb08e8ed28ea492926250c558a49a23849b085058a565c8ab2863a470966176292768e930c264598e11621da568a714a18c4f85c8dd30c2cc9586b98620ca992f1ba51c7b0b71923544f8e11864d856cb31868b83752b16625651c4389b1664c49192916247461a32384749566c84d94722e4ac9183f9172563846e9192ac418b116630c3245c8dd1c23a4bb09b256136598c323224a4646b0e14c42dc6a9062b68b84f4dd1d21ba9a8e12acd90d5176628618dd1ae38474a525083a4589561b26188912b3b42fc6b8ed1c2418c51231d2384bb2f48e9866b9b22b45b8bd0d94aca38a71da1b2628948d74c4364b10d72ec284919722ac6e8e91c20d91aa478b71ae1dc7687692b1ae4384a8f61864f83d8599863f89b0b31da3a46e91217226ca7117256628628599ae2e4748a11ba5d86e9568ca761252626c8ab14211d4c4d118a2466e8bb0d135c35cc90d522e37491a521ae374c31d228e50cc597b25e0d635cad9372e69d84d973106374a394325e56cc309b0cd4ec4b0de48c4ec918f652c524a19762ac3246b94325e30c918919baae8748dd1ae8ba324983d88b83d9a23b4948d51c24d93b2462721a26c95b05f88e99a26c335353453114a4a49d9171ae384ab0ed1aa4ac709660b320c5582f4b948d190439a226c6492617a354474a59a22966b89889190e4dc9491917a294599621a264852972384bb47c36429a8e98a136529430d529c7485297e26e2fc749922ac708c3056a923653136c14231468a3e14a958709122560952c4708709428f8d15a44ac9e8ed0614bd1c23b4588769129d8d10cd4f4334a5a568f87094b4a54d2ee14d4ac1da498ab05ea763da3e2cd190cd0cd04a99aa3955126688bd26e11d2f45c85c962162668aa9a28f89593e38421ced4c42ac9d8930a12948c9ba0a52e46c88ea624644189f14234423e5c8a52f42c46899a17a344ab1c291826ccd36ccb)
(br 60
(k 9 20 0x2466a93124a2fcb31ba35d2903b4a30a34752346423e4749889f0bd09f45d1948c12345cc52dc2f4ed2e42dc9b049a3235c6e84d8b92627682b6478429728c92922e1ec599626186a8d70c32846e8ad0b32323145384f9723747b0cd1863746b8b909f2b42e458966358628419ba2fc1d8b34ac3b4314cd10e2fc2f4b912330c6e8961aa17e8e8ed26cd90a715316ea48d92822c4c90b10a513148c8f9273b48b8a102f523276438d919a26d1912b2dc598d70b130cab0498bf2c4648448c90da16a3d86314b21c2dc9313227c5f9363542fc5380be3a99a23a358a70730932d49c93619a29cb14c42b466ab62561b447c8723a9385f8a70369311d44f936a68348a11266b82968f93126c892acd108714a17a1265891933447c328a11ae2544d952162294891b213e6e82ad2709511a27ccd1ba6886c9da08d2c4528959da5c99638455c534364bf2962ac8c8954743d88b98a286988d51290f62525294d07b5248c84d92b45c1361369494a2c42952b11e6285292b2521d44794f162988cb3349c8e1066a2e4646a9866d8e9)
(br 33
(k 10 30 0x2a46aa3216e688b91621765189e843ab629cc91061ba918a0893a56374918cd2ac748e10d11920de136688b718a5d85245f8d71129893925245c529231492ec5393716e464ab166354708e92842e46a8dd1d26186b8e11864ac8e92f1ba3249186310e14a21c618e12ac374ac8c522e3546b8f610e11c418951924d86b8c91563844da6e1362acbf09b1c23545885b9662949189d92b30c648419ba14e3745889f16e3d845d3b1861ec6f0d11d23748c9172ac45c5597e39811c2f9561564182949b186438b70ab1064f8418ae156318598871863786e89b1ec2845f91e192538e106a9061aa3249b0dd1ec3744d8c32ac2cc4d94e384490ab1062e46e8c92461363d85994a35c9886b9863847f2a4494628418689568e92b1d2374948d70ab1622dd190ab0b72cc7487b45c648749862764a4d51c2369b206b98a8c8b91563a4708b10e91aea38355231c29485d8e930c2ac7085585bab629c478991b49d8630570d653429d3130651cad899276398a50a91563a47b12b1563f8749866c85589511e12c464a312b1ac5d9da5e84d4ab851a6218d812e62ae358730b70c955c748e12ec4746a98a29c5cc70ade1623853b0c91c23a48ca921a2354324b11c23a5651862322c45d86493b16e688e11d29e87088914e2c46197a25626c418c31fc0f64187312f26c26c7f1861363852b0b725e599b227606f2cd2b07623c318418f616e4d85989b1cc3649198625648c619461865a87497613630c748fe948ee03651d1ae769561ec334988d724e2c49794356c518c91661361f4c914a50c9c9371562d4588bd1aaad91d16635c6e93d1da51c989760a132497935282192928ab2864f40e66b83a8b726c8ea62374d11d224626c748dd4a461830c559313b43552922e176294509ae1252acd10d937474a764985c82dd1717e3b46aa461ae6185d8ed1aa1aa3b4c30c505197a5c8ed48ca1a320b726c17e8b85fa465d99216e45c9196b0e622e358c31664ac2fcab36417e0f66ba921562245f8b54c449d39099092b163351d48c474d5172272649a23851f07b0b12f42c49f09b13e2d45094a20c5986885899a2cc6b8e10e11da529561a21a28f92612b364dd0ab19a3442e4ed1c2919960a71aa2b4c90ab992a68568c526c1dc4189b1292b46299a17e3d8e10315412fc56d372be12f26c6499a2ac7089791723a6c84da72528668d530c2be948e133a63ca39532864bc558529b24d45f895a3a26eaba6232cdb)
(k 9 24 0x8e861a563647691f0d71b6315290bb1c22c468a761b6364588e14f429292824d1917a5f93518a3646a9291da0b14a43a88713620c5b9126693528a1ecdb0d935c3b4948bd2e47082e47b30d5b0b0892ab66487b0a112f26a6489298a12626c6499a27a4d4a4b026d86d9864ec324b91560b147ccb09b11a31435ca11925642dc478a09863145391d36c27ccb1566c8e12942e42c465a322244c95311f23230c284588619729d8622322e40c4cb1b6232618cc9562fd2b0c312456c9a8db3242c45c8509b626a6493b282c086a8ed12b19a19a8c93d23a6d88c9622e42f52911f32c611c21da36ca78cb28a30c708d70c54742c4508d72fcd9534748284ab2fa5644491917a354524db1962e42aced1c21620b1124264a48312b228c565272ac6a9a2062344cb1c212f334709b6cc83325b85c962688ed0b10d135c8e92919a3b4ab11f1a2224628ed32c708368d51c26d8321962563b4558bf2c4314db17238417e588a11722ac448e11aa688c21491420a7284a495615647458a3e26a5c9a24a416262996464264ed0a12f42ecd512b17e4bcdb6042ac2c4659a22fc5e8db232284709b23a5310ab02ad192828e8bb21c6a8a122e10e68823e689626684494a0b113e4ec528b728cb90d54a42e43b4b130c22e8c99217a4644c4ed1aa3445c8c3364708464bd0b13b44486694211a6c83353d344709963a5230509623b433529061a963543b52318a4ad19052a2e24c5891d246314284d517e4bc2fced1062dc559b23a47096627a27a256538ad29245cd92522525c84f465a6a68861a4a0b7a564f49d9b232c598a312635494a32324dd))))
(br 60
(br 116
(k 0 0 0x0)
(br 186
(k 9 28 0xa48b0a522842dd41364559311310d92acd10d54642ccb10bd16235c6e9191664986b8b11a2464958dd246658c31492824a46594f36cdb27a4d49d91d25247c9886d93115a8c8ab2561b6658c30ab15b252528c31293545e91f28436c36d2f22e4748f8ab1664ad531192824c5430cb1da2b462a46282284990d51b62626587515a1b6628c323a588b906ca6232cd15a4504c91192462465c87692930c30d3112b54c2f5430314a94a45c9172469d85e8a4a823548b8d71ba464464628d5204564989191aa3886b9412322e4989421da589b21232f4aa8892324f42c4b91230b14eced22e1da6c8959ba6583351723a354db0a0a624745cccd0cd2c44c5852ee35c27c4c9ba1baad8d534464aba2321ba9183556129295891a620528c335c6293115a2e46ea76075354b30c34ac3548308711935c6e8f618a3546e8bf16e3b49b1566c8b899226a504d11961921928e8d518a6daae1232e435cab2764c41ae8f8cd22e374c317123223a9489a8d50d74a4a11251ae4d5590bf2325886688c9ae2fd4102fc5ca46294588b72328f9470a537531364584c909da6222e3254914947c2f6989b268847cb92622566689b2322567686c9ba6584dc92a6254ca094710e4a48b9351aa13629d1d1866da9624622e48c276919da8c8a98d713e28e2cc4f9654ac8b9232323b46e99623e2c415524c7523a2b4b98d72ac2a64d9ba28c6a9a207b172355191ae374c30d13246da4e08f9a235c930f6294948832461a24746b91914a284919562f4474ed076a3235c6498612b2f46b8959a26588b9b61b66286196617a464628d11ae2cc6a8c928c4d4588b923a2dc618db17a48d311ba908e1)
(k 10 26 0xed0dd2cc6952925e50c9bad23546e843a3e23e56d1725613719aac95b2562e2949612824c55d0ed2ac2569291d1aa35c4f4dd15647c98ade6c85895b1aa2dc9586a93623a354978ed1aeab943464355392421710ed2e45888c8bf474a0851d1d4c4d90ed2ad4b0bd12527a6b8dd1174ac4acd523e25655a7614b28c49811f2f4a34751919a00b12e55d28c9c97a50490a3a628b702425e972628cd45c1066c9ba0c52dc6c86e99a598669aa0a53b4ab48c4d403897eb088145c9192f1728f844a4250427a4992b0d64ec568d92c4539921722b41b245c9e9722a42925c9da50d190d52cc4c83a94224c364364a135c648919172524c43b48b842a468c8ab166284b10c91726e9860a628c648dd2461ec3246e91f17e29c6b92627c24c438b92c4474d509923a52c06d52c5a88926cafa6210e918989233346b9566885884aa6224c8c8dd10e2565286697a3b447cd708f97a3644c4a39da20cb932c5644ad290a4a52294a194725ea7894aba55ca59210cd28652d1726a14a26e2b4a093514e6494d04392e628d54742da4848b942619b638409b12a2b4479313b4c30c31cc156769061da2c45092618651862858919354b30c31baa185b82b51f0ed4acc32865c88c817a8ca3e8e85899a15d1da8e91716e484b91310a94a4dd08c8b12e44c92914224c598751ba61a460a112a4f49199a12a8c9530814ac5c85c852a46484939da14a6e9962b6374374931624c427ccb0cb1ba8b83755b1311ed2315b286cd85b96624654c41b162524c56b25e1aa32d2b0d51da9d85998616e30c9b1561aa2ca5c842a322546b88913b2b425481081554464c51ba232b09250d728416e508d55242b48c93b1aea084651d1962326e88c9864953157446445cb71da14a6a89589f30c9b8659ba14e276529aeab9b20a726c14e909461624988fa92504504d932432466866aee24a529590b4a524d46a94325e3254f0439921428baae19222eb4a42142618b98d923a9885295b2a650c6aa726d82d45091d26c35c24c4c8ac8b514132c9c93607554cd74c42545a84a97e5a46b88753406c8ea4da3a449562e408926c6b95624c5193e1962e4669622562b647c448992860be2c47313e2dccd1729185a49b0da47491992292494659ba1266a9a238599)))
(br 186
(br 42
(k 10 25 0x3b45886932c335191232cc334d50b130c19a948512b25548c82b4cd2248e89936c2c46a9a21a26e8a6919282648628509aa374768bd0d223a30cb12b2145276b787116a2345ea521863b4b90a11aa2b20953b4c314a252614892c448c8c8c32e46ea962623546e9a2246172464cb1861964082ccb14acb09490e2344345310c350430ca11b69385c86a8469da8c8768cd09532c32cb90ed30cb108bade474a29190d52fcdb0dd3442626886899650d1918a4f49b95526a344ac8bf2c44c52306196252498a821865088e8d7196948db49d9900952c5193b5b126226247ca09573449908924a1768c9411a2648a28a291216223450a525049886d9231da8c8949312e433436c618bf2c45c8bd12308d464ed1193554b0c3256504a29312646e86e855a62688508db0d52c45e8589da1193b4b90a0a62688509ba9384bc91ab66483151917236c65923119324688dd55d810c4296334948c3132509191da059464d50cd19626246545186588588a5a322324c9021b6448539ba0bb18676972135564a49a211f4642c53b17a5242f4464b132c448b90b9a6232cd10ed2642c5410d50cb2c45ca521ae2e4c31b69382dcc515a47c768768c32c44c4990d54a42c4bd1a22e46eaae12f23a5546e94324e48c9591924aab849941292a294b276176494508a726a3455b17a648c223e1aa6192b2461862b4a392713650c6b91d3b44ac9a9922e46e898898abe5046e9a2908256ad8f646415a379662fc558c90d71aa36ca10c91662ac89066a824a48c8cb17230d230d727647428428541514468a08db11a4bc9591723aab9590a111a9181b46f03f9ae354a106d504285232b223451a9624a504c90b32aca504f541192958a5a5e564dd0a10a126a53c8cade4ec2fc872ae514618a09ae246464dd0bf4754d0cb11d3446d8bf2322c4948bd4c456c156959ba1ba4d86e8a0a46a28890b71562f54d0dd55c2b492a3a19a5985e9ae13e2dc5ea622e483364708e9)
(br 144
(k 9 23 0x1121b6539470e91923153b0a71b616ccb8ee0b60d68e8599864ec6b8e924c604748c52841c22852922e2c46297a0d716c70a3e1723846b996093324314a117a47c8e8959962e46b8e10e118a9d8e913b07b52435c3153b534508958e12942c46297a47c534cb13b1ae384b30e91aa30d3112b28e3b48e9311d291b02d58a48959a20a524c5f9233242c53b14232c5c8e11d219636cc50618c92942f85287e134344709121ec45ccb0c31922ac6b9261c2988659661969185b8c32847497616545cad97a2623a5470bb1ae2e47092b47d9f1a2498a11c24ec619230ee29c949471d23b46286b8c52f43851f13136c658498890c51129d891aca294599310e147c314a117a1a23248e93b1ae3845c8e90b12f426c6d98a548cb06d8f64ac2f8a48e12242253b117294535651661da30c55a461d2314a112b18a5e868a621c28f84199621b0217a52445c3d92f5344dd6525622e2253b14228654ca512b47c658748e12cc2f46aa6217a3b4748cb1c24c52306914a2e48f89b1c235c384cb0ed30c6d89793725232c8b94f28e2c47686598a1663851f0b130c6d8b615648c598e119230ca38e91da31448c708c319235ca38e90b33b4629521ae658688e127a3a45e9291862c430c498e948ca38ed18a32c611b62186e2824f4948b10ee2849d95b18a3b4a3870a3e2626d8cb09313b2c4538a118a3b43851f12b32c3a5471b615b3ed584749316e17c958958f622e9d85294d0e91ec690e914a5e845d3b17a384890d11723851f1431869883b53b1265988b9311664aca11961c230c6a8bd28e3a5232ec2566a8d723a4ec5c8c31da3847489d98a36c35cbd0b91c2658e6b78dd)
(k 10 31 0x464708c319236c5c85289332c598e90c33744c4658e948c29441850a6237491829d3b1da3d8b318636c6588c8cb1d2498709231d246448ccb2562cc618659b6d584d8589561dc3a4931ba2cc618db173232658e63083d92514924a564a191d2944ecad8a723e4acb312526ea0865a6a2762329491f17e4754d1774bc504748cb48c4ac8c9ba19636c708c34c4d94a4b594d2aa5ccb393d2be45c5551924a4c460c57021b0653460c572aa4c52b15f306cb84a5832be54d2f0ab1c23b48ba8652430d4f1569d99b2ce5acaf94f16e45c298830e665c618659664ac27c8ba8622e36c9dae623a4a49594360c6b0ab196918e90cb3742f66c8c51ba4645592319636c648e924c2866c93d13d57ca793713d4ec4ed290c948c7694e1294f4978ab1923449195517a494a194f2923a4355190db4c4564988db1d22b28c8e61174f4a495325e4dc4f5295ed5b0d11434bc949172463a46ea8e14932c768989a23851f5a4224368b90b1232374cb1b6112688c91c2068a92324948db2462529d8b914927632454cd1172bd85d8d147c324a106b9762e4bd0bd32c3715b0c34aca193b156324688499b632c2468c93b1924a44ec648d159445cbd14232cbb0c51aa3451f13b256344658db1921da3751912919236d496ad8706b9a2474a088fa5645c9d9232323244ac30d234a4464b311736c10ccb06b9a24a49b9191b63246e86e8c948cbb11718636c688c913725e47d190c92842ecbd196bdb3e384a91d229251ca192b25e48c289912fa142989351292344c55506511a9e8989551a28e8a192f2566845993d29a48d410db464618c912314a2e4a496d14253c9b8c311d4642e55909b94a6b85e8c30b12e4528a14c4708c909408348c8b84a4646483e98626a5c9ba4c44399a1f44486f17e464468a12da614a793b0b117a2351d0a12e44a47693556c26cc28c50fa4654d0bd1da9187694a14a2cc5e9ae1ae6185c8991866e832d230cd53459874aee1566e89797726e162a78a14c43349891d17227c4b0dd4ec2cc558be1063e8d70d718a528558ed26c3a4c309936c3711d354648e11b4d95744c448c64942262689291c23a4344979311864ac769291c23a5490dd26230c8e94717248c48d29155324708e94ec45c748e12f435c5885da322e4688e147c3a42accd36c33414a8f84a97223e6697a4646d89b09da46768dd1c265a960db334354ab0992fc6481765f912324559431a28e8d70892e47086b9860d9354958c30c33b44c8b718a1865c8e12cc2cc6c91f0b932436d851a2978948c516222e324db1721ae1ae648ab3644ad1f0ed15635ccb1c2528958db1961b28e86d96e3b46b8c317a1da5c8c91c23454d14b256384928709b624a61943232988648d13743b4172768cd32c564d50cd4c46191916e09d9b2539ba32470a463a545)))
(k 10 27 0x14a2b63247093620c2ac70a6237410c8c92f22e2ac3849b53410c628ab1ba3a4989261ba34474a461ae10c9d9191364ac6a96630c0c644858a9a374598a72461623788f13e1dc364749191c22c47b0d7166374749310e948ca987b1362ac9312b1aa26c7090615a374c316c0f6504d923e2ac648559a2262345231c23a43a49d876936324958e1524354768b324650c748e120c494a193b14247c988c5192374749261aa26c76a3215a3b4c35a413630c498768dd48d2911d12947c8b9232ec5894312b0a14c48f9a214248ca08b923a37435c6e92b23e494509491a2584284a089b1ae9499a19a3b46ea621ba35cc314324a47c598bf2ac28430cd70ed4c46e9232b22b64a4811623442fc6e8d11aea089193158581364648e11d228e56c9b8a39371ec8f9430c90f62cd2314711d45c768dd12f48d2b076a5650c3752312f28648c64b02192b985ea3e5da32ae81d24989b0d11c23a4ab0b130c768c50d51c2598c2141252344708e92322563a4709661ba35c76986ed8b62322846e82fd5b324b99311a2384748b08a12524ac749311c2a486b86ba323a47097a28648c649471a23851f2ed450c326250c21cd11d21760ed4652b1d23854912b1c226e374aaa6254ca794305f4644646a95315617d1d12f0c3465672520f61065596b45c4749193712325e9889b04daf68c9295f4474648ab2dc20c988c917e2ad2536424c48c6a9171ae384d90e11aa41861856166538688d91c25586ba5216e24c558b30c91563545b8b91c26c8364c91c24185c8d730c344b116d6b13656c5596528e50c374a70e148c448b10e12cc3649e9061aa35c6e96528e50cc30e14a57b08331445c688dd1c25d8e928430c30cb917e2ac748d72f430c708b11d24648b85998a0c926c5e8b71864a4588e925e15c23a8c8c360c3846494e18a3a46e86b8de48c93091ab6598ab36445c6e8e92ed3b0cd19214a56c539724645e8c51663b46a8e147d390931621265389b2523147683197347c48c374919262c4ab0e11ae5988ea8e166384830dd1da618589432ce4acaf92f26e53c418770d151c53929074a529d8538e928ea486b97a16e628749da1663247092f47c430930ee4f4588831862cc3a52913b1a23747494214e5e8618dd5244aced18a156384a3a3e0dd24c4eca71861d2948688c91d25085397a14ea48749da166628a18ab0ab20c59a3e21853850a864ac978bd2924dc9d87b2b623ca7874a522c4628ed14347c45c6b96651c374769862ca2248f8ed18a418b6d5a42246374648919a22ac948e11d20ab1926b8dd16650c619231d24986a89186ba42688e11d246434470a8e4a430c6ba2e17235c48cd51ba4a4958e11d2c089598a508618dd286384748598e9315490539922ec6e8e11d21aa3745998a51d3b0d71863a435d291c25e8a693b256276598e10bb15668c2b88728e4ac49a621562cc68a468fa9622e117474a096726a2ce979922ac4a4cd1c230cdb14f26e45c3349ea5618c8f858a765149088312b52c2324994b2566bcb98559061566e870aeec189892b27645d530b11563b47096623a0b528a438752621da529622842e53b0b123e668588d12ac70a4636ccb))))))))))
(br 109
(br 144
(k 8 28 0x14930cb910651c918811364d42da594a52fa3ca3e524ad27a2f5190774c41864bd194b45785253113129cab1351aa29a6085ea3629cd71190b104dd43514a994a4ccaaa6a2c651517165045caa94a8c92528a9797216e14f2949aa5e2f49fa5a25e2b29aa6222e17aa19631324ac4c4af25a9189b91b2461372f49a91b5e4969ae509ca36413245d230e54bc6a93525235c5298a3245f91d2962a44b84b82fd1d15e1d422e438aa324238b91329a83483b8ea2e4969352462bcb70968af474408992a45ac2fcaf0f654c9787d0bf2e448c13f4d4184654dc29c95a5a286918fa5545f8af474bd02fd1d1222bc5c84714e9a8a90990c62a45797a1c4850a18b68ea6241125490a6144acb71a68e825a2bd751528e8992b46493a25a3244bd1d5140a92bc448832862acbd0ea4ac399370b91129a8870fa214a2a4a1224d44d455c9a9692451d0e234cd53a4668dd)
(br 150
(k 8 24 0x4895662a6e7495147467947074853ce9304b494d544d70e917a48c988cf26e578749922e4a18b70a098a254a994d252474d31b24644d91f19a2946e8e10538c52642952914328c978ad2a24d414e4c89594a1464bcaf05051b29cc50552b51f1363345c95b08f9421428c866a7e5345593508f8ee03f9322294e20c5689b37423e2b69a94d2525295e33d4f11b2ee6b81fcd7236494a192b48c708979252962522ad4d062a366e8cf08f8e646450d1b2de5288f8a51294648d8a59ba33c4f11914e232508c51622e46b9252ec136298b117226e379191c21629299aa286e89199a2a65698911b15a5283c8c52c4142528b14e429a58a9223649447c8da821f4538ad2e470a627282329492f1622e4539313942828f8cd48c5e8d923a1366b8d3142324608971ba384c3)
(br 153
(k 8 22 0x1d21892746287d55c0fa548c12f4a29d28e8a29221412f48e9232bc6c89b14a35c8f8c919a3747082ad192463846b88b9ba1293749b91924622e48c949723846b90a26a26a4bc5e961464b593111f55c2826ea9a28625e8ca522323852513148c28250996a587088b9232dc8c88fa4a2622fe3d8a0a9a6592f33424635c708f2544334708d71bc27c70953246988288cb1c2558385190e12ac8905899a3847b0d73042b48d94313e14ea08399466e845d411824dc4c52317a196668a2a6a35c70942ae82e4708d71e49782eea28b92bc5889d26214aa09371ae3844bc6b94f2f4a109911f304568a70c62868d8239364a4dd17313132c8b8e11ae55a72728748e534c17223e5683c8a20f23294126e23e919ca35cc3)
(br 156
(k 9 27 0x2a42bc2f4d72149894512a34d1b0ea24a5892929a4d4e90699d26291f0e9364618a51c21821e4588c52da23e35c538e120c294628e12ac2825c8e10b931460a320a514117214a8ca8a5656d2622629188712f0cf1828b91f2464c4af1ae3849b95d28411753c6b92929a224b90690d72e52315e1ae558c32f4e51aa0a10a2a8623e5093228c50cc1394bd814e8f8bd394609534d40a32868f8c13955102f4e518625c558c150cad95325e4d8911a6464548e137427e48c989d230c5294316e37462814a55a2e4bc9b85c8d71c230c26c9593518657a4629e3851f051a3e46cdd0a10ac94291a4a12315636931314e505e9d2608971a61c26c93a0bd3a4919172322a4528d91c206ba464fc53a3223253d170dd2469588ca5e123464a7891a2e4bc4191e4944646b85e9ba5351b0a993215e29d434a414345ca129a4a49596e3844c413250ab24644194d16b23253cd714f2f435d29304e51623553d0579250de50a325cca99590dd0dd285430712322865786f10c2bc2394613246c83052a8a558a5a622e4294c31194dc5642dc4da62465233946a8c512e2fc6c8a9282568cd)
(k 10 32 0xc526253c5588728a7481174c4e93140a75352323a51412674a6a1d2958b73549492527a47c5e9a632c9f89b232374708494a3983292ad91f26e4a45052f0978b92dc628e1232958ad96325e318568a091f4946b9491aa25697a4625e3555312524c2dcc30418ab6046e9231ae38445c8c88f9ae374918e11cc14217a8c91f2e42e56f1561aa6b8e121420c978a092f4ac1f58316318c3792315b25e48d17126282a999a050a2e4c48f97235c5b97614223e5c8d708c8d72e5231252464accb86aada57c2c4c533470aba9f854c7095d47c94947286494979172562ec0b70d52b4574518b10f421c4f4c483176214579772c65642ec949ae062a3e2e4ac9062f457a2e918918d713515d0a54d4574d548c2e452891b1a4f54117635d310b92864acaa8af1aea78e128409b45d432a64bcdd55c26230c215591ae384669060b9464708d719a1725d8de51c052ac65ca5e1733049f9410a556cb1a2e57c505552a61414952326a13f14e2ba9294f2e49aa6e14a50cbc8a72ba4946aa6223e4643552335c668e12841064c8429466e8294a6a6245ca09192a614a37465850ab6578cd0cb35c70956a889b89294213f2b4ad93d464a68a995614f2324951f22e4bc9b8929174acad8e615a1ccdd04a4dd184a091922e14d26a8f9372c645d5b0ad8f25ccb18e623eb484d4a11353747098715651c9791954c2848b95715e47c5188b9191cc559374ac106384a11563748c88c8dd2d230d430f56f0c0883156256a0a2e089464ad92b30e8f89aa6e3742ac6b8dd1c23c8a08af1434646b8c31c23746115b28622e3752b26e4946195312b0ad93260a3208e16c959372b68f89e1422ac4951926e3146e8e11cd5d0b1a5624ab988caa630c7099a1ba50c23e45c9b88f8a329543464294b7099314bb51435c22e9a82f4a132c6312f26a6e9530631862545ca4614353c669310a132c6b8dd0a10c135c668dd54420c6e93522425e6e89aa46948e21562bc528408419562529b86513250cad04f95653819a8f8852b45e8af0791944ca4622408b2b4a0a2e6e845c832e432c959371aa27c5cc8ba3e28226a56937172a18559591593346ba46509363842b21e4811172c49a8bd132384246ac94f28a25e988c12e4c512b26e50c35c2acad27e949411451869a8106a795a0c117ab29723352f14348c0bd284b92823342f4af0bd1749a8e1494224cb4654b39426a4943a4d52524f44a91f1ba698e12fc01b4b953c1ed311322c52509f97a51c9592f14257887122524a2829c4789d192578929ae3f8c093726224c9590e23c5384197a09d2fc5095eb48d71221f46044941ed2b6244dcc1262ae8a7af613aa2a3a06b93a0d713145ca992b28e4dc41a4a2ac508c12465484ea7a5e8d91c42a253c5089728e1724e8d928a92abe0d7162548bd25448c5095a25217e0934dcc14749185faaa1729298a7491f186464a18b71ba16e23e6e856923196668bb2964dc0a594e949310a34ac284833745b8bb0a548c2be9194d2525c860a8a2be61838a6ea185c8989422921625c99a1326e8349566286185c9825045e808747cad4a4a505ca6e918304b91bc14f0a558d2f123304a297221c488892845582f4a4a462528f94135c66a32728314e934d1b)))))
(br 103
(br 112
(k 0 0 0x0)
(br 139
(k 6 21 0x30d2d4ed5b3449b162146649ca1ca4186898223c93868a360dd05b9a21ca55a824a4549361191a24a52b0be5788f14a628cd24634c5c93714e2cc8f8d5)
(br 118
(k 9 22 0x16a5481d48923cd31d250c918bb17223a554749190d31520a95645596a46474a722951b10a3940a34e4d31d20d3156464790699d22325c923156294a901265d97221c8e8bd4e4b546c428e50d51ca2b20ab2143b92a34ca904651b25423a8dab25c86e9b20bd2a42acd923630ca08d328c34ce9544510990994cc0bb2d49ca365c85aa863643648d88348d310549551d2112629a65145a8e508d84489aa72ac9670c5152594529634bc2a4e934ca28e516aa088d87293248d7108d95224c3542ed1b0ac9523b94946428248ca92f446ce95443945aa6205aa722b28c8b32468d825d1b1412ec61943266978a09d25c8850dd1726c8c223209b4cc51a3615a49c534a90b50892b51b0a516a069224528971362c646d412b52f34c4cc4652726434c2651b4c411949ca948ca18699d225e04ba728d8f215112e8d9452721d46295237446cb52e449c28cab2c234cd91c41dc8f8e625c998a524e46c14a8d8e924e25c691266992312a15a4e89396a3746289b06ea4e2666984dca0a3a26d1b11914a49c4d8ab5244cc61a3e10ea1856823a2dab630d4913691823c1a54110e6995f12e3748c824d1d48c4bd2715623a528bb04396a34c7498615a2543a92510a2ac9b4eca9021cb5474939190572ac5d84ed1926c214e926428c598bb14e2a44a8ab1ba6ca4205694a8d815628c548d495a618a1855949234a54846ca4613b46c618399ca4e42ad314dc29446c9789088da764c54548c970ad04d84d97a6188b0f225c20ca30d924255a4646c9ca4e13630c339392e4069484c30d649c5c91b12122cb505e88d20c236518c54e4314a916a2ac5281361744788364cb19674bc9082e8a505491a5f4a6a420b54bcb1967252a09350a0ac69e9554ec4d4e911f0d25185e85154111f5345e9352525193b1d248447c774ccad34cc1)
(k 10 34 0x411ac9d8bb0e22cc1662ec7114118c1c53b096a82358599451412ec5753b0d6b8a860a08e2418b357c166a09520d62a4ae9332d62645d942669510fe4d44691925608f2466a8b90a915b354588c14ac0934d49d854a3a534494b114e4b42e458a5e256918d5235370a893325a959492ae03ba769189a8aa942142a09334aca489592f4b42b69193309a94295a3a0968da5887751423cd54dc0969d93329cad34c4bc21c5ca463344bc21c5c9450de51cd9a6e3343347b08350c4dd250cd2cc23a9798623253ab623a0b198615a69ab69793f16e51ca28c91253346b0930d328645a6625251caf95727e4cc918a19160d6668c35ac1063784c8cd021d23514b2a822465c86b12d5753712951c65d3f1860d32e4a7165093464464ad07561424c8528a9780de668615045399219234d2508d17a51d334ec3346186692e2dc334c9152464bb0a0a46157284264a082dd412853b2e421c9702f4b92d650d23514604af13f4b44ed1915f1454b41bd1d2326189e93b2a2504d305b8d3474a69471372e53319295a4213d1624d416c24c96877282548358a72ba494a10e225629cb112b2bc1d46923426a9598215a6a9a612b34c0ee23cd3284a893f13a2144a93315e2cc5690e0498a710e23c92952184d30a157424a69aa24fca29721a69c9471863254f0608d5986186578b919aa39232664ecab82c6324a291d25c594d316348c9d94e9788b2a21dc14e2822c4d310e1ac8d1862bc246438bb8d30d3234ae97230c152618918932346994e5085048d0de2bc439234b42c45e88d10e15261a323254f0698b11324b44391919248c34c64846a464d55b0851a48f5cc1924754f2be48c69a7e0a626a9e83e83d9524f51d07b2b42e45f0509723491906d037a9e2249d9420f64b89aa7a2b4c307d126698a085082b4bd2a43c84ba6a0a924c5691a5c8b693521c2149a98610a4d52d2320a12765486934c8f03a9520ea4389916202a4c353c568764686b2e60a25642ca8e8bd1865493d2e42a47f1691829a8bb817aa2b166188d157093266af93527a8e825ae62a22b49a8750a915a5493d62c3f9732f4468494b947428a9a8a91f42a48e82a4b95646b0c31a56325c2a42b5351352352d09d26a2a4172549354742e4bb11a918ac98b17a2349d9454642b4a893d0a72c4d31dc6485e91d33537093017a548965c84a98634c4394f0be0c32f48f0d317a30c8d4dc0fa8e93915116523a4997d28e4d447559504518468a916225c9c93534c2345489a98248469986508548d326a51caf046846a8e5145493530c35a5a14f2bca38a388f0a95649a9861ad1919295854856a422822da378932465640a94ec9585489d2ca5754f234ac9722645a49ca6a0b6a6e4386915e2744f45497224257565474a102a4a112648c9aa82564589454b402bd512a54f0d25654128a4d458a32272648cd2cd1b3a45589b18a3446e85646686a84196223d4128a4dc50cc9186534e91363141872dd4114a4cc2724d85094a14618660c9b9734ec398b35652d0c3946294af13b19415e508de2664dc792c612b2dcdd0af2d428c9b9926884d8e91864dc5a8c93040969625696d1422dc2645694a9085598a14a2845a9a2126072509d23352f0132528d1564958618b31423a54f4bc4789b4644bc1422b45aa5e5289b17630c166978c350c9982ed2f13646d3b1aa32531050a322c44dc0c9b02594a4942af84c96e8d95118a05b96228ca11264cc95a622d40992852f1864dc285392928c96630246cc111b4ec4ac478c126e08d4ad193a4648dd4742ac53ce902c4c31d25684b4b157c2bc74a329b88f0b11562562ac99852a3a1cc5d8cd2628c9660ab3049b09b986464b19a21d2648429ba949ca49c8f8d9))))
(br 139
(br 112
(k 0 0 0x0)
(br 116
(k 10 26 0x11923455a62232a79b22bc8d9210a68628a695d544b512e2842d4b11b229a16e14d5eca5a3215e298730af16a4fc3992aa382448f29e2d4224a695ea88d94b4998244574692d5350b524a5c9964f52718609f20c58c9b94e2fc2fcc12ee126588588498b14c52d0b10b14b4750bf1164b45393225a2fd231430bf14ea382354d16249d332a22de050a8e9596229d690609274d4224629850f653ca18bf2c53d0bf2642fc99a465a84c4c527a659a60ab0d9282244ac8af314408b116f0aa962234be9354ac314bf1b229d2d053a5a3654d34c4b49598625a909291725689284b86847b125133464ab07b25ca730ca189190649c658af25a5e8484645292fcb4848535464968cb023c50c5394120d194c456d6d1961352ac5e8b12fc15a2f54f5a42629685897e4e425a9298a2f42acb5296a6850c9490629c9098205f8c520c4a4ab4c44c8bd16a284464988abb024cc495390bf314a591226260ab214e13116c55858855a62929590f65fac657895850d3113e5f83896a2f4509212e415aac856d1909894f2b52d14b15653cac94d2424b4bd12120c2963d88350c11a3d95e538b530ce505894915225a4589a92d314d30e60559a657aa252cad93f27a36418b1569887f2bc6ca4227a14e999861869482669896326a2d52112d2bc948851b22844a4c3244d50628930558bf31444a8e4dc1149d14f364224a48d913a9ea4a2da18124cc51b24cc72828257857a929293753449539028262b022844e859a7a4852526e49d2d0534b28af3152527a3643142fc998b3534b28d927a96a62468b68d91a40bf2353d1d44f45f8204a48a924c1c4a33142dcd92424c853c9192612c4b85254f10e5984e95608924d6b09309309309e5f8950be2b653cbb85f10e3588d89615e2d8358d91cc24c4e84e9721ac4a8f624a5591a1b229e5cc5b80bcaf08d2eebaab64999b2cc16a2bc8d02ea468af56c932cc2cc5b0f631ada2622360ea5f93109d1ed6d5ec10210248c5b53c1d84b12216a358288448358f2988c09732921b48109313e4897e0a229a9884944944aa364bc4f4ab1124986f2a6408358ab05b1568d91a29e2ac5186b09621cb714f15e2b6235255c458c4f54152c0a68d8348d648966628a4a4e948a185f85b45b91e2a493a4a4c49d1253649997a1b24a4194c513129213a92898a861414b4a68a39294945d5272de166a598a24a6ca9e4cc2464e8c1a7e16e5992909d2e2b68599b21cc4b89f95e14f4fcae9334c40c55d414d2d0461cd4f096498628b316a284b68af05791a4c8bd5dc24c6cab29e8a18baa7a286498a92525f99666829e5b852d4f24e2b4b32f64cc5f9433349587f0499060814b45789314106f56cb8926262559793062b6b78a495e6746856553c11a49852493174b28a32fcb31310ab2ccad04995b2cc8905b92d0348b72055b2ca5986112217c5191e6698a1565384989729a5884997a14928622446c5798f286224ac8b72cc9989d334508c116229c334ad0c082fd8f5c42dd21143284cd14e2e4588c12324d5650c155c23cbd4f41ec448608892ac988af1194b4504314304bd4642f8a5aca116c786b053a6296a9e05f5fc5e92514210a17a495352da18224a40a3218250ab6274234b105595e4fc9683d85b0d62ac1b90a0be4945eafe1463054f314668b92fc18a2bc588b909f17c4f4a10bf4945bab64185f821c609560929065595e628a113211e1425f97a16e588b90b725a1814b4c5172a0a5672845839a6a15e18c5d05d2745495f1a66aa3a16a35a30c15e9382bd271264642bca72d49781129096a53d4b01f4ad2344e8b756c2b46b15696a522da11a94890a8626253d2d098a529a8272545311314d45395e53c2fa4698248d1908d4fce5044823c538a356ca19392468c895aa62e4e52f42f525143354c9)
(k 9 35 0x374448af0be688a7106192b98b52be172919412aa172ad94f11e2ad2113625295895a5a0ab3742ac9b4c4286374b947c5683042ac26a9c822c6313b2354328d2125a12628d290e2648ad25646c46cdd2fc2626e91f31405a8ad9424b51b2462b66893623a1a2578cd15a2c52b2525b8282508a08b12569196e24c5d97217253828d232f414e959310b9848d413049c8129182275815045e82f91a5ba864da366e80fa6092325628c3c8912ac5897e13e0b71822fca3296484c51ba8f89698692809b0892648501a4831aca509a4b4275231264d8a08ca5b9722bc5a84185c94f24c6891f26a2e84d11f4743e9362bcc109f96e469864ac478bd048cb929e04d9862f86b47c478831323c86f11a518a195b0a52b64ac990a53446099218604b48f91d1e44190228cc30de23c12c6493227cb90d1294958bd29c1925191d13e0af91f0de9194656ca586b2f4608a51a229ca1047c5e94f25208b14b4a47908b2f5431325c85b0ca10a4688f96a618a12b428615a48d1f13913a1714e499131474c92e43452f0b94945b8bd2ec08b50c1a448c29eab9762f5430e618c2d99b05b56c25898a56648a2a4a51853c95a3a4f4468958762962595b3044d87b15a5f809b4e4bd10a9193129e3342dcbb23a6281469c85186094b2143d86904998257891266ab8951765f92f24a26c1469888914a1ec4882844d9064cc518bf3052b0c929c4c8ad18655a322622725089f8b9a629283699a0892969297a0394fcb98578da21c4995314319a488bd06d52c4c4a28f614e4c88946452cc10ad25a2822849691b09fa329981e519075284bd5142dccd0bd15a9d8468b5133284aa94125a46c9da620612868c92a232448a2982528294a796e2245197326216e92956659ca35c698b312e4dc6a8d9)))
(br 97
(br 143
(k 9 32 0x992351d052aa209d9694c4ad2c40a54dc41a328d89184926a1d4a889912a27a9d848d4b2ae5448c9352b65bd3113b484c104bd4b23622cbea325c9ae50c2c2544468b33049c86ba6a46c30652d1b1462ec97a32166a1a522dc929ca364698cd1a23546e826c6e83082509e1cc518308504a692aba8cd8752764ad3d08928d430a293350c514b11364ad2f19328637497a722762c42c54d2c22ba5052f0309125353913b1554e4911eca095f1ba5a4b192b2a655d6f5640ae1d44d8f64ac56d4516a5495a14e28c588a281cd550732d459d451741943a891145224a309caaa22c4496208e5295a112988ad9ba609a64d49f8388dd4b45c89c89ca864cc2244d81163cab22824aa861432253d0aaa769c8dd0950f25344d94a14e2aa2d45295a26cc1139147256a194d28cd30a1a964a4b949c12211624497ab626e9c8b52d23745993f246224ad25a4c45ca3a1ba0449526995a8c857428a5248c9314ad2f0aea5ea6856b2609b53460899ac255c7b12b15a1d4a694618211a5a44a8c09755b40f24496a1024a53d183514ad50cd3272908850d30f215334d2f2462d4968b935c3752512f39409128c28d252ae35c9893b52c15915e60956a088512b0a52b5190ab18218295a5a374d105f0c11462f4a485547b0ca2d49c85a89c9466095a15a8c8518a195a15e3a85194a449a605946434c2249ca4249c428b52b48d12f15a4192524647814b3442da323043a89125a395212be4dc418b52dc162428448449192a44893904e95259859a6a4b44d8529a216227268a3a2d634458a4a5b8528439a24fc3a89ca4627e8c94616e9499a768e1)
(br 141
(k 8 34 0xbd2942f44196527c378308fe1dc9c92f4644a93b30421430922166a482cc4bd23524bb96312314e1dc52812917c850eeaf8a4a5e27c524930deac8458d093e524599ae8c8468d74b435d3b34427218242a3211a13e6b92525a4ec9e9a29082fe4dc8d252484d12c42ec13e1ae9794f55c53d6512f2cc194bd1264b5192be2dc4d94324a5c8a7859a32649313946c86899a1ae8e88f15e49c9f92b1a63544a414f0ee4f5512c449cad12a11e4fc3791a1375453535c4a4588ad2b6224968950b12d51901ec8c88d2d625ca726a4fd3d2f4495470c13945481065a9622b4d3035cbd11a1f49598217c9287f0ab2243b93107b23c53cb32be4bcd90b11ae998325252424f42f4478b54648e8ad0ee4fcbb3a46e8e1)
(br 145
(k 9 29 0x11e9e92913612d47457c4e4a18294978a24694611ea6875484244ab3441491e4a312a146938d12762f45a92d35c23cb91650146a495527a58a725445252f12207724e9d949464689ae4a44e4bd15e50c8e95a08534496a4a0cd254a4931151464979aa1561a29687916a2f49d88324a4a4c13b41462351913f3049789b15a0ab9929c8b31824bc9b855c9915e21c272b19462ae569290b35642bc4f89b50c4dc46a5e8c94d3443b52d08d1824bc5194d1368e856a622721594e4c10c14a4182182b984130a10a4d93d0ca0fe25a5654d27256abe0ca4f82b54d245310fa1624c82763f95757c5d972060b46ab9491392642ec4e54b2f65d55f03f98224c5c93e0fe4889c9468c827cad3445442ad210fa254ad95527a1662b49097312a60856a620b65c84653727a4b4b19773452f35c14325e1bc57ab28c96e0ed0ea2c49c8b326e2f4790d126e162ac9190e224cd116e224569632725987d23426e2ccd117a1e52908d3049d8ab16a4c44191d172929ca34c6c8304ed3744b8e1)
(br 147
(k 9 29 0xc10f6172aea7a4d42a63589da5a5ec8c87b12e6a8d319225a254359aa304578b586b1825689fa761ec8e94b4a45e91924a484699124ac2148e8d319227a56864a524cc5e96213514b27a4ac3d93b2c4d71fc2b46492951c2545e80f65397a8c9211373541212f5514ac2325e9821aa699b212e4649a89aa922326c88c8d94849286c9250ee14724a8c8f252c968b52f44942d4850ee29c2d49527e51cc912947450976748cd1a23742d4488712aa2a458822417f50c97ad29d8b4a66449394f448450d3d2725344cd7356c56c59d4d10c4cca193b4dc9582254d0a34d4564b15242bc3494a0ee4ec50c91152aa9a614a5a51d2b42a4958ada7229a4485e8a30ad9a6276ac95a52d2f46427aa199a12b3349689d85799a2ad210b14e49f91d4942f4568ab2b66e80bd871554950e62253b14e0954b5434a44dc5a95a4acd50589229884b45a8b11228c85ea4a48412a2b453a7609ba9a4649526a15e5a92d1524492b34c34c5794925a355310d5474e901d4a18a496a0ee749122943a4538771943a4712aa0b55243a4908b114616a2488b1211d22d4751dc484a50a52f416a1d23b89baaeac874ade2f5352b4d309e91259c9b9490f622cad8ab14a146478d51365543ea5a07134c56c959362ac5387d1d29889e9492764cc4f5211d2949250519a66e94b30423a6e972768e1)
(br 149
(k 8 26 0x46408d3a4d935ca393f25e044a4a4c4e915a6982b4909628e9291923544989d17629c668d10a689c96229423c528d1152929433344ed292b64c46b8428d125a688b125e9f8792b65349894b26e2b4334ba96515a15a5292546450ca69061125a8ab00f29c95a0f607b4e48f04928d2f0a794a9283d956588b535d210850d2608b9131474748d50b509095a28c2d4e9162ad86d1520ad1dc51454a42608524305312aa3491929428c9313112915a528c12f4d33b46e8e1)
(k 10 35 0x2cce5464688d51c23a46b8dd1da23a242748b92be354698d91c235c768dd2ae9a874a8214f464698d51ba3b4748e14f4394708ed4c40a7a7255d190e9484e51a63546c8d71ba3b470a5a1352aa748578b3464e50ab29c5d8a1172474569923444795f2b6354698d91c235c768dd4a43a5251361fc08d12d15b53d193a45c94d394569250e50e55ad1d1592c635c9c93123a688ed035d2513e324aa86b95a4e4d11722d45e91d29e3a52114d3346e8d91c2a585d81669293d34426caf89c9668c93117211a464e908c9d2a78598c1474e519a29c2924c44b4988af4942942bcc115a55896a9a047a4a5294d464d125220c5a9533b4698d91c2375470f611231613292939162728831422ac5a815f24aa08ad5a4589452924e4a699a9693123a53c27a0528a391d2248d091304a6a5a091224608750bb494ab08d2dcd11490cd2bc4a9572c4214478bb20c568e53b45a8468b3464508bd484495291d225c5c82964c8e929e15e4642bce914f1bc5c86093e949ca2b4478cd23a494c90af19a4642524f97625a4a466a3a6a8d31ba38543068a3a56c9494f05482249c94950cab94d11d2aca09a2272608e53b44d8ad1429085342922ad8b25a9c8a53b44d9312862b2ad816d5358b3453515f14e60866a9616350d290cd474a7a3219a598394ed2625c9252a602ad394751929a648d50c923a4a49e8b328e52c3f8ed1ca748d71ba38469a7e0304e9364d72620f2a392923a4b4908b51560b53a4c927e3346881a29c94527a5249a854d390ca294b123a5aca199a068854a32524cd08d0b320c988952c42a55f2ae304b7068a325acaba960a5334a1a8227e3c8464d14b4235251392ac464528c12b43351d48424c5493525a5a9290cd0954a455925292504988c1354748d7172768d31c20968b94844a86094e1c4c915a26c708648614c9286534a31822dcd10894948e8d73944ba7608f0cd34450d211724c4948d33b44c8334d1494518c119235c0b34741acc12d64d4a685ca864ecc91da11950c2ccc92524eca68c134423a079485612726094925a28ca691935c1672b6ac9394b49a941157464989292422bc5e91d1724ed25394232504989da344538bb2426a8d91c20bd4943244fce509a89f2ec549533544fc4f93d1ca9482ecd52766c8ed48426a5d85e9b23955f0c124aa78548d31ca8e83544fa7a4a423423c23ca314e25cbd24a27a4d54b1566c85e9623b41124c46a9b25da3274a6e16a0de4d45796f1a64a44e8931362849293b3548e8b916634424268815a12659457982ac860a4a282b68aeac6688b71724d42bd3946430451a3a4c4749ca24a6686a84945694127e50c449391ca68896a964dc608b92343288323a3a49486f13b2921ec1aa9d941464a58790b72c44789b125344cd16a2726048e8a929a2946092934c494bd3b44f49892119227c9a94719a474d91ae1da4a49894f292494558a7296364669ba99830a0448429329287d2349f8a52864f490a5a182042ab22645b96658c24cc12341662748d1949f8358ac89926e2b4b313a3ca32728a11564c4d11922f42cc5c9191422f4569432428e8d31aa1811ae23a5386a8ab4649d892912699291ca0a715e284d32fa51c94a420714848c94727a4a4999252eca59d223266811e5e9293a4a78a11922cc6889d14a3348e9b226c1632b24ecd11827292d02891e2b43d82b4a394a469431194dc51d2d08d394408890988a335c968f22a4244c1484948e91aa0c20b15246915d29426252472a7639850d3d2764c5290692525485192627a5252d0a30e62f456c5295257498a321622b4252568e92246096b2629c9a611914a26c1d28c95223cd317a1dc4988517652c728d52d44ec1a674a3258cc596b2864cc5d858c98949126698588b51128c8e9484a588ca4a354729061a64b51d3b41da4e4d32665bc4289715652c6c8cd3752f))))))
(br 91
(br 105
(k 7 28 0x4ace929e1473a5272c43a4c111e2cc5c8224e932c266748cb0f64c4930939d29a92309a893962748ad29ea6824e74a9a6587b2d44b9312462cc5c8c14940e912e588b94dc478cb28653c598c128e24d1d2523649791b23e324528bd1aa374708e5)
(br 118
(br 140
(k 8 26 0x20cb10f6294708a30bb25426c519a22245c83553b302524a088523e4b4ad89b2cccd14d0cd344748e11baae813b354cd2569993924a214558bb2a44b47096a5449793104cd3b3442a51f1ac7110a598468c21723d84a92218c2cca084aa76418b50f20c24781a45197244831a0d2cca765987b15e5884a8a084e8b14d44b8b9a4a59885059aaa23c428951943c8b524c25457d3308d26a5993613611e448498791b44b93211e26cbb0a3344cd0578d51229c92b1062745aa6232c20ca09310c611f4aca313128223e4c4a34e434824c558fa1a45a8a51c413f4e4a92cc4b49b0a325658c468a89523c81f5410991c4890a92b413a4b535152294598ad2e4689ba3851b0669a23840b546d4b28e4fc29648a3e56c95933172989ca0e629a0a926a14a9d9662ec4d8d10892651b11f16652492a726689784aa7224531028c79344af1314cc748e51c237521)
(br 150
(k 9 25 0xe51121d9224fc289120e29f8d611e2d89729274848a521ec4d92b08913668823ce92ec6c99a384365311ba1b2558234e512b3346c8e14940af126a0883122668dd1362945592b1c23049896a112136304344a51cc3189318a14a54933166514418971d23643440d6449d214a5d827a9d9d25999a3841766894712a3145986c8579222cc6295620c748e51c298825c5d99a394988e12d4a78dd4842946e8ada722aa3544da522444c84899a13d276668994845d8cb1ca3846c89c84c86a89b2ac528a911e4884895e334d10750751c46093314b0934e52b13d5044eccd15518250d2904a8f64884a4b3234658e11b2272244d11ca5ca360929a258ccd156374286182b1a7226c489452b254c55466a5217268868a628d860a663946c8e147c35433446c8f92b28c2193b0a62423344ca8624c5749c9211212c65486d2a6559a21a2234b905ca36354b30cd4cc6c850c4ec90ac253ca0955334a4931256748dd16a3851d)
(br 110
(k 6 14 0xea47cbb8b3166bb972504750b2047d8328cc113a9588512512f0fa9595223e1614953920c504ad4a417230931474708d1)
(br 90
(k 5 16 0x27e2bc548c529225c95a422c43693533452931131354708c1)
(br 85
(k 8 19 0x52cd11824a41e4528a98870344874c54b0ba3a49e8a34941a23a495868a3e9892223e9488d868a3e2ca9b935514d91313944e53d15a4e4d1286262418910d927220c5696547c5352b17609b2353711f13b11f28ea594a344628a9122305451d232c7294f484708688d94744fc1cc498a3484988a685991f4941e447d690875dc21ca914614698a3a2760794ed850ad534ac8a90ad27a8e8c14841dc9091d344d902b4793648d8952764fc3652132c24454a7a46ca9a3a494a58489464c46c8a98a32546588325257854925354244e51d238541)
(br 155
(k 7 23 0xb28910e25044293523e599251624ac2c5391b246c6885989f9d226d210d92ec8d06c9662c49a9250d6166998e12562ec8d8d11aa32c458de24a4a4748e10d947c3851b1824847925e0990d95d4959631362c470859a422bc9f8bb3342426693f46c609064c44e4749251764c4608cb1a21764c44993525214a4a51f1292e49d9b23841761369d9b22244a8c5132244588a9266474498b30cd3a4658e148497)
(br 152
(k 0 0 0x0)
(br 151
(k 0 0 0x0)
(br 160
(k 8 19 0x252599622bd1b2922ec4d84d9723642429d9d2236344428af11b47d250b31b29a84fcaf14627e4ccb314a26c4a45c8d146c344bb4748d1825342364946885192a23c448518e611b4ec528b12ca4d49092510a364b30d12eccd1bc384948d911a4e4728a6a364fc9a8688e9292394ab8d94746087094a1b246d1f15a4847905988f8af29290858a764cc958bb1c226c2ccd913f4d43644ece927e9485993f0629668d8bb1c23651d3346090613d46c9d94917a3849a8c11720a9334a4a52252484428e14744844d93f1c219a9291d47c2c45ca56344658d51b24cc97)
(k 10 29 0x831213a4708d91824d49c84f4a1a422c2484e92b23449291a2421944ec329660a4242668af13641841a9a17c288c127e1bc5b0f21c21c22344fce92568e870a4a11a2884a49094d2a24e4296942d945121272079474e91c2121090a767491a494276598b6d288e0a48e911a3c9430cd47c3345125646c1d23c8de4842db36058252598e96944d94d182418656e413f6e42f9510e92cc528d947495870a3614a4fc598c129a4ed2508d91211a5285f166304a6a4214706b3a4ac93524a3448d272544a6b4a0d1234acab66942358527e90874a925443c9b928a04391a4ed9b4946094d26a328166908e92347081ec8d34a10c2fa3a4a4a68c127e70c5b0a22421d25246c91a34a3c92b0b31c2235250a237811a598e90e94fc4d8c129ad2906e68524749216e43648d8449322cc7491a11a4ac2e51b4a4234688d92723a4708a20d91d24681d246a3a908793724d4650d91c2234dc92b0f24d42352923a2f65999b20c37b5e0b14ec688e91c227647c9992b02552123468a363651d08d2429492e1390e91a2364a4a3a4d49287094a534608f24840d91d2598689461e4294bb334334b935e3784a47081eccd4844da9a1948e86c8e92421ccb31824182925ca724ac33529066a52288d902899a53c959572661e52125c46b2208d3a49c890a5646c1221366c91a948468ca384234ad8e911b29e524ab9471654fc3288d94a4aca1b72016d950e121d5b0d14fc7b0de11a56c890be11a52b9a8e8948e10e92341d26688d4844d89fa3a2bc8312926655ca183c8de144a68a4a72252419350d11c25143a470a6655ca78c14941bd2114d18256c5c91d4ac3851b11ac889761c0e92869ea8e4e47093f03a48d1069085994d18270c6a99b5244853f1214e4b3a762ee3c95729e54c2352b0b327e1e51f26625212a9d9531a22b51b09d9492349993f0469a23853913f242e18468d94a419a909d22424a415e8d8d94f42369f94723e5dc59a72d78908909494ec1632343ca424fc8f91b1ca3653d26626646c688e105991a345774e59b07486556c524791494fc52b0e4ac1e4469532c65dc234688da2242f8a508d2cc3445687091b2244eca52669092b11c484748d11c24ac330e91a23845b06d14a28c598709121e46f1211c23a46c87d15a41a3a2664ac748cb1aa3644ed1b12b2363a46ca524b9255f40598d92444fce92926683351b1b28f84689120c6aa5211220ca48e9286534344748a22944d41528d906598b191b11b50c46d4f1bc708794840894849488d2921d29f83a53f7342eca507b236598448e927229a3d8948f22c24e46d0ca136194a5094a3659b226697d27692829a8da423a4a993b1a23843c817266a362ec748cb1b23552925d73058844a42494948bb1b224a6891a1251b23846899a1b299866a5223a5c8de23a3a4709472862343653529a4fc608e5252484791211c22cc8e8cb47c3a43a4912523849f8748e1484830e91a232c9491f1b24b91b5a41433a44a8c54ecac94f2d62ec4d8e10be27e528c114729ea686aa521e49a8971294cc3652b0e147c18a46a362523647085da7e19a4d870a8a2564b91f15e1c2234b292126a394588d51823651b2769282ccb915936431521292384d796d09093f4ec3c93313b1c2448973a4ab92b4755f0948e9272a687b1c25143655b11a0cd1ed1d0be1d24e47091b046c74ac266870972949430cd47cb308da52528c127e11b11b2e45d8c11963a46a8d94a4975541d23147085f08d062a768d9660e11b2344b49124cc2f95e3043849b0e128e234689332943ca4204ed1b14a534a29492a45c8599d266a5211a344a48b94d4166152948d91363447099a55c4a54f2769282a474949484688e12561623853514a2e40cd47c9d95746c5d8e91963652925d4b))))))))))
(br 112
(k 0 0 0x0)
(br 116
(k 10 27 0xd904dc51c2bc9f8a8a9a25d2b26e12a94a5a4ccb509125622c54455262574a091a2e4cb15a938a48bb3241226ca7a13d4a429e969412ba1b46488d2aa18a9e9494c4234a094528e2ba9984f8d62925d94b4a4c2853d29286bd97116f54c3145d4bb2864f5270a93646d0c54fc9c8aea5aa6896865a520ca1f4bb15a25a4795b2861964e92e14f0b6314ac86715608d0da5cc9305515662867316658d952429e47a5a20c4e82ad3d4fc51d4348c04a8ad27a3089d4a541029a94a9e4e49e9311bcc52cc0c5204504951062cd2d2f652cb8859a764c45791266827c4f45155d27e23533061274cd1123149597a12327a668314314ab32cad8b30fa4ac91a627289484acb55342d5692662a4598c109116a968ad27a4c45e8d91ca48c5ca6a04a84a8a6668a91b22f45c88332c478c909f84f82ec6118a47857a7e4a4cd0b54b54f0b9284334831b40cb98a51c1142b8c924c5da62668335331765e89d1dc15b25254cb2a9e055a8ea791a324cd1b2614234e52cc33416a2c44899619a468b914236872966328324658872ec589331b24b818a5993f062966504524932342cd590469669486597a1764c8658479762cc973341969f8b326e2c54514149c9da7a24e2664fc98a9e1dc4b93d1724dc5f057865a7e4f45e8d949cad8e51663152b13f0830ab2cc6589f91e2eccd0d94ac4fc77050465a9266865865a7e1dcbb16216632ccb93f4a4252668b52a262c5493b162a38334cb4ccb3935256a782f45f11e4c4a793f4dd230a791e24c27a54ccd4b45796726a4ec9582542c54d0b12443997d26a5a85a91a1e42665a95e162548cd1424f44e8bd49c6c866a46176066668af252649129282a2584791f45244796a2bc6585e93a4ac26e93a6616a5689da7a1232f4d9094a6e13a5d8648d626e9285152908f24e24cbb25c4a54d0bb4c42ed230bb50c20cd90bb13f4a4cb0498339b2a093f05548d57c9493a5999a3952105489393f2e458a6631449412525a4ea9e08d1844e8cb27e4b54100f255a9e2b45749d14f4fc6f1220ee9289e92662966264126598cb13a5bd2306592e9982552928632c6d13d0691261bc968d64484e8930bd0791b41e52323ca18cb15604632c972eccd09d24e53c5553d4ac06b1b54f13326265841a7a304919671424ace54740d90974b4a284a85aa4a5144b553244ae91d32c51c6c85a865a9a474890cb4c46095e2f4568928fa4f5270b532416a64a4239519)
(k 10 31 0x2762d46685a84a42d95b5ccdd1464d93111e09357d775cc688ab0a19baa08c529627c9b3044789590e24466a362ec4189489489956409b14124c688a12344c9393751b2963349696615118152428449aae2ceb985f17329295826d6709b2362bc51a86136ad8650a64acc13744188f48c16632a3e1ad4a4ac95129227c9797a14a26c6ea421312b4d50cd24a0da568c50cd14a9f92d16607906d16aa4a3e13c39820cb511a1fc3995a29211a3c8a1a5219aa08990ad4ec57a4a12947d5512519a9692213215a988c511a1324c44a87118a5a9022661aa25e668488e621c4d84895e9295318a46cab11f11f2b45e89d85751f4c45ea821b49c89909b16a9f85053b0794c5251662722824c94a1254ec999532365584cd2525e46ca99430f24e4528b34b4a104719a6899611a13314303091a2664394213a284790a1236408a9a3ea2850a5e12f184912942947b04ea669f82bc0c2528e69985290e2d421c9b27e5042da53ca08e62749a94525a604910504a7a6a29e56a5e5b4a28314914b40c252aba1229fa962660de14f285332946284e9161225aa3614b2ba308b50b292299a3e98830814c30966166a192246c23531091294cd129344cb18248d1901432640aa9575c543504b395d2b68d8af26c2464da5647c0934a47527211b4a51f25a0d12145d2cc4e4949466e8409422f5252325c812912b29698a3627209b57cada622629e84f53148c8f8295314ac4cc412ccdd2325c89124209352c262ac8a58b32652525a24a2d44bc990a52844fc21d7f15614aaf8b317727ea7848a5e10223c59932998a58499664fd1f46447c9880a115657c358c222c4084e93252a3214a5a89c8a131496a66a9852d3f0da1329281b4a14c45292d4ec8d9960929510b51a54b25a509aa02154f24a4cc2ad414ac5955f2a62be64c59c5252b6045953946cdd0ab2d41813748da562e49e92552c8f93b0989333741ba98a4a20c4786ea3e1ba8d93d48c46c9597a464c1474589ca49c6c937)))))
(br 151
(br 118
(br 94
(k 9 21 0x2b54b276748c1136048a629192b24e6c83989713624c3144c8a52629384d8a08a9a62938dd2d447c21c7b2c42b64888313326c56d1f1ca5184d4528fa1364485188723cc1018a4b81d91e9d8a32d626d2714d1334ec5f56b2b614126c9da3e5841e48faf224e5a41914716c26c9da6e3d95a2621364ca56699692b54d2b61454f4a52764e426456a5615210e294568359464898a1415145298218a989a61826e8629432b626d332aa3946b9254a42946093112e12e314418ad58c6b8a1a4e0c52ee26cd328e4b4b4a722729194b27e394cb1272ec2a2438549362445285197257c6c9372824c47293514f17f0f69e937126126b085192b314314871ba10e19d3107b1ba4c44993710e4188f86095a374750acac24dd4d022afe4dc9888700c29b93d1ec1792b15215cad2624b9272445345041122a46124e584c516aad821c9326e9889993530456cb997d24e5dc2d4c12629e8568c13753934c2726e86e848972aa95b23e2949b8e51b29686ca468d8488584a32a45a84ca7214d29451852936147294419522c41362a4510511041522d89b204588529224c85285aa721525184a9222c51b1391392547b34c34c588528952444d8a92ca214ad2aa172265230b535c4eca59d249435c274992ec4e4cb0cb39519)
(br 82
(k 10 28 0x17e4645691d24e23a2b4d30bf1a65188f8b927659851a5617234423a5487e2cc6c8519a612c72a362326581aa8c91a21435c5ca5a28c8b11d0b34646c8cb08e11a688d70489664cc519ca1965f822c670755ec3749893d5ac2246c84488f9823654d1691baca83f93307947c992b453c4f498a4e1cc6588b18c2b447c9eb0648854c54d2d1b2a39334a4242ad91f1695243653d0993751d0a495d27a50c8f89995b23e5fc6e893a7a5154123a5686c85914f27a0f2a18cd9623368e8a28fa254ac89997e568608791622cc5f8ce0ad254915a4969314ec53454c4da3e15a23a34a764b48da32394d31ec34cb50cb1ca364bb0459210aea761228e91913b5151f0ee52c23e59a364ac428e51963d8524a387923a5549588d1ec4294b2423646a9361a647472a5a31a4b4aa92b0ee2146c8d519646cb192e09734cbf1ae1965d8b54dc146688469ca2326e87f14e0ea5987296a2425f83151d0c10f628c568a4a9a0962423d88b1494ac988c112b51c4893215a18a8ea5223a28c60a5a3488ea361120ad4eca70d62568d88f36410c9892b1533142b996394d30cb2ec18c458b335c6f0cb23218a519251663746891b1b213b0488909326287104488f314a4952af81c490932b9835962698a8891282629a646c5887b10a2e5370224c534ccb24a04c9a69092517232c8da323646a83a9ba9586eaaa12234c6ca660dd34c8d8d11723652d1630d332c9492117e4646ca4e14613d13b122b08a4aa2629322a44d8699ba2c4448b92624644792516621434cd91aa04f264cb474364bb0b12327285d85d88d16228ce50e532c599ae49847898946524395950e61ca598a499518c4d8c11b22428d8908d932c45812c3951b0589ae3d9430e54aca30e62a20fa909311824645486b9a24ac9b07b2cc364cb1211962a46b8e51a23a88b60c364658b506596a6b8d10b5394364dd0cb2fc99049463266484d9126344728bf0d11964fc729aeaf8292909ae3446e82629089524e4b9b246c2d4e5535230ad84d9b2395232361ca464394d732c0ad23a2e4d92429186b27646c4592b23232c971490a92345c93134411b2a4a311f2cc968569b2344dd1870498a913cad9872322c424a3a23a3a81787116218a6591908f2d45489b1821ad2b12b1022c4448711221d4608fe0959322a432cb124c9686a04ca3a23c934cc1826c91925a22cad92b2660d5471ca69811d34c9924c6e8771961a296865a4e1d4568b32fc87)
(br 88
(k 9 21 0x931766c8cb1ca8e8b528252c9b8b584a9191275245484d5942558505691d4ecc51394d42626288b1e460c49a8a26a51c13b23a4ad7d5956b11d19662846c9391d314790810419329388d23a5a89c91b23aa285ac932a424c6c92a2361829593306713320d2117526a2d5391635a44c5470499064e465a4e27a3a51d6047290e23a236339471ca2b44ec8d88e96d56c3151f09528e58c8e8e550c2b52b604604e91471476044849391b20c276b18cb6145752b1ca9884e46328e2a45249884c8a4a3a318a921c4b88e92a3949584c95a18a498628a4ad21945a8930674c44d5ac25ca28c512621c4c47d1e44d4328790fa2b44aa32349a611a23a3948748c2d43649704b84c8f218c3055d0454e424ca931474825c4ed5d3144095a132365350c11850875743084992e6288d0fa1bc1f413262926988e915a328608939963a4b507b254d31651d24d492a323949108d12e2fc0ca4b9b25c84b86988f8cb24613a34d39176be893a7e24e47d930974aca58e507408c94612e56afa072a561f45aafa5d8cb1a62cc1d4840b31061ec9f8932eca7a424f4a28bca424c4bb2c25544a95d29215a598a729e9c83da5647c658e54ec24632c5d8d107b2552116a2422cce51310a2938729391a61ca4289ea4e2ec254b30d332c47c659394ec7492624862c1661ecada7624d212ec9c8a314924e91868931394232499a616a4e4cb5441632ed211664fca98a30bb4ac65923494d7)
(k 10 28 0x29c0e65a8873a41d4a30f60b515b3a4891462323d83d8d21d2488224c529a464972a4254bf34c29c7d0cb0cb4c48e8951224d89d0244a310a23a598b546c92931374314d71ca15248c6989597e6c823c5f9362446e84d8dd46c658a334448c23a9c8aaa5250c46d1928c5452b0a32ec2a4b311e3a46585d8dd3445f84a4bf1ba1469a8952824dc479b20289463c9ca2d4b90b302a43e86928a9d9352b4488c507b09d9123144b89b2cc988a747c374a316515226c5f9261125a893a5a13b2b4348811361943888713b1f42765692a4c46291e699191ae3946584d81764e94b26c4853918a1f4488874c4394d71526881a4b51ae314224ad166464e9025cd317e2429195a15a5d85393a12e5488e9ba17e48c438a3292475313640d26984a48f9a628a47d49196242688d928c11e69a7610e1a69d9490dd1068f88524a48c748cb2cc1225188323648c748d949c26a47c9386c84788f96620c7b1d423ea2a52276629a6554a589ca6e1b28d8e91963441f49b93610e28a8f94128652495935374929232b40e626c489a65a8e5304031a4618257c8732c9b93b11d4a45388f0cb1ec9a9b224c5a868a5a464364bb1ae3a426c949ba1313448b0609ba464b32e48d1310144a59a2274598a3484d71d247423a15a909251264c44744d94e23a548b348c48d4b2766c86b8b93943445c88729e4c49386889b24e2e5231d23951b06528c2b86308f12d1a4608f65a432c9731432d3d1125349884e41a5352ca44850c5726651c2729489680da6e8e91b1a413c9da3e629663a447cd90fe39426a3f9330c6534a391f0348dead82d88b23e4784b83988f9210e218a9d8d22a22dab615c1ca329690b0a762444a91a1226b96607325c7f0399614ec6b85b196458f60c526a46895224ad04dc5989b9351d41fc952b43644aad23d8510da2249892d15228c194c126c12a1ccd90964b48f82ccc512a0ac8d84a8b63953b0ad1b247c728c518c4d94e0ae9271310794ac8d87125ca712a22c4dc7b3144d8891b25347292669829c4a84493107b12d1a4b31460d2a48ad25632c8f829cb492e22493314126628658e626c4a8ea2364b5351ca699231ae4183052926a2924b48f9a615a938598d31228e93111f4ac9189a88512a2a4d911b1820a326a9c93b1292cd2d2e46892537407f3043d8348c52b43149334c928314d321c45824cc528c0c10d26283495a699252cc484bb1213a4918cb1a20930d2698d91a26e81668eaa2224b08dd12b23a9086c9a624248c929273046589d9a21649b121026c49a3a5384b0932cc0ca8e97621cd91213141234843a93526caa93f13a494439a2988b92fc49c5985991d3745489c859859ab68e864d3124c0a249a420988c548451cb326a2543151d1cc368c16041314e4488dd23a49a3e13d2922b4890da1969891b1ba938568c523e24c544dd2a4d317616134ce91ca5a82d4728919964ac48d2135c9693323616a16a3491f25a24c368e534c16a1ecd32a434c5a9d229a0f22fc2ec9110e988b90ad14e394d73440c24a8272b089b26249c49d2134c9f96a4944284393a28c8e87d1ca2e4890d309493f2cd611360549266988d966a8847d1b28c34d310d349ca5923256344929ba8c93202545a8dd24a55460a4e488e54b49891d10632c8c8728d91f44d83651d2ccd5))))
(k 10 33 0xb32562528c9510852529e9a2514a79264b40f659a360c65d93b0a896648424cd148c98898894a326584589928c6e87f05751935d1d29405994a28c3d96909916a91814e4c94a5b4b294916a95a324ecd7096a36658890fe166608c52ac14214e1ae508b923a4ccb311e04c9666b8b91164ccafa36132518cb1821fca547ca1855a4a0a114f4c45689491b1c45249589ba46689ae50c335250499a25c89d98a12a8e9620d713f494cb0fa29647c529124f413f0ab31e22c2c6564a9ad24fc8752d1d32c8d95b08e889050963474aa9292e646d7727e6595b294a185299a2bd190994ac1425da4608d35c8c95a14a518929ba0509330f622d4b27646c9092b474579231566286b9622e4bd02c8a5a3a35c24c558d21e45448113114a448468a1564cb132256908988d748c5d9430909ae32cd11826a9ca34c649271b226e1ae1a6a48c951c2fac087d28248d5128a204698b6ab68d8c92c4a68d91aa3944e42bcd329e2245252327e3946ca6a0892820a794e9185aa8e204699ae3641a6538d94d472a369e82cd3d1aa5bcad8d91ca9d8cd1350544a089f8761f49d13f2c451cb34f46989346ca48a89aa3346c89e98a938525232f64ed430938d34f4544939872ee60c29249d7b5fcd598b2aa4dcb98b6ab6a39430468d30d329e5892735c458e526a9189398a3346ca5a0a748d4b012691a6a2c46a8a127a698e51b24ed2b026e4f4b2a36514c513556c5693b34c728d92b251c14e2f656cc52561b2569a639418a4694d15aa091b48c5e8c915118a6a8cd4c40dc2589690e4ec6b8af11b1aea78cd24e26a9e95529650d3317629205a9795241166aaba54d2d27646c324ad28252d271634f4988b905a858a4e11aa892b46c03b12e1f52718256d1b3664e496989274499ae3146c8e508d92649ca58ab17613d2345f937192a082345aada2fc7d13717e4c89b89916716724c55a822cc0964896a6285d8ada821f44c8c513b0993145a97e31849a66668ac820c4b9794b4c950d2902f4711494a4cd2624cc29d3523619a6c92b1ca08b1772ad3313552c9592912b5146c8cd0b519a4d45496317e5d931355210931aa18a9685a8c50d33545da6a18a2c4a8aba2f455496a4e15d3151b053d534b4a68d528e6492b1ca0a7a468d86145a8ab9231f51b11b11b2d46088daf658815d2f4a746c9d11b62c958538aea4ea589351c59c45860a762da14e5b427523166b3a36147574aba6e26e5753914754c9aa7a1535442d430459962ae8934a4699ae24e2ec5e8ada5a4ed21464296a789394535c1cac08d512a6b43c88f14e6985244dc6092b29211e5c53512d48d5b34c938e531414e9ab0e0a48698c12de55d3b1ca464aa94b09259d5b27e534988b324e46cc55746049589129253c9185f8f20d21848f15e302588e50c14f4a68971aeb2846ca5a4e56424d211ca948ad93d1ca4b4bb0968a1126699431233145e8e54cc2f24ccc52f657c5e42b23da662922e49b976a18b324e66a3a04b9371691470732925f96a0a92d48d6042d46b09191a9584192a588ab11e04f91a4c45488b15662a6a1b218a5f824cc520c9889726448d1d34c4e92117a1dc7284982f45c8a92745c5332523148313318a11a448a9143274bf13d0c503155d242498a2274bf2ac18c11d48c3697e204c524e5d8498a917657c9384498a4799a0892d4ad8c50f616223493a621a69192117a394a702ec4b4b98893146c85d8ab2822bc44a52408508770bf27a314931124699a1125a8469ca1d49a8992422c4b302a25bcae963604959a65888513a4ec508bd29616228ea882cd3b2a253cc5a7a9392935c1ae5485898a52c2c52d0d718a9392117a3942c4971662ec94a320b52ec6149399a64a4a7489b))
(br 79
(br 112
(k 0 0 0x0)
(br 116
(k 10 29 0x4c48e92324a23c4b4a19212348d8658d526239439493a464e4958545254b434d830e556c0fe34c9d8b9544ac94117a56c93a9291828cd74949892b10217449a36474b113b0e61425793111a9a81ae48cac96232c9d92b25a2766aaa28c824e698cb2c4959352423348eade16207f1a6588390de4d4498cd2b68daca1ca2e4938474bf11d494cd2365d829d3512e0a592e57d190c14ec5e45392548c3d835891a6e8d857492a6eb784ec8d9824943052b053a32a692349c56c6988d24e4dc24c28a322564949a8a109516c4648d29232d2304e94e28458a9aa79ae127494a188d1966685395a2766a9b204c99a9888126a0d94dc5f8cb1064fc524cd1029182fc734ac2de364728cd2ca5753725a5146927226e3e8870728a71962469593134c668d529a4b49ca762bc2341b22d691a6a4c4d319a2d52706c8cb48c504594cb099224cd06599ab98448cb2bc34d2b0cd1a6938224288611525944899a264ac8b12564d49d8bd2fd25024a6c86ca4e17e43a6e9a8a896226ea096527e394102a499a2f429e66a5a2bd1b0328b520cb900814b4a493b1260de91a9e32c8f2862ac13213a4b457a8623d5b196494830918892649d893099594bf3342a64492526e5256f1aa4ac7281264b453ab69b824d6f27246d2334c93a3a04753b56cae92d1b23946aa6e49c364cb464c50bf23a2429d88f29e1ca9f92d19621c9286a8d31b29582d23051d4d418a698b54ac9689da329b81fc4d4e52862348c8c12724fd1d48c18a4753716a2b47297206c98a2f472a6e0d94dc5a9222bc8e93f46c07b48c14e3f863494d92624749592d27e2320408bd464c12b6234a726a08d304919b24fc58a361b2699ae1424749892d07f07f1bc588468a111e49849a46126318a791d1262349283da464c4a702b5513049888dad29a9ae1060b515d16a274c115a6b852d675c49094e2bc23a494538c112246d672c51910e1260da5088923a14e569a616a13b34d193142f48d8890bd2742754d11b4d414e2f54d1422e52526231435d232422b46a9b223a5da4e15b49457d1d06593a4085e8de0830d64e9261f42f40d66584e941475431431b224a5d93b5b4489390cb4c48d85d85e996968c624a2344716a06f23c558b506f12d09d4fccb16a2f86588d1b41029289f9962b48306d4dc4dc4694322448c9292d0c25f98a0bf1962ac9d0930bf234658318dea185d88e2d52109da424c4968c7a4a1ec23a479252ed273353d011a2b45a9069b86329e5045d88924616c5688316a628630f64799a544388af0fe04587b2bc2d4bb0bb1ccd50a08f624c628b50a4847a6e2244718a5d8af3345345352d20d2709b88d23d250af04196a93a420931121414f44f53129a11248d2d0912d424d253141ac628c624a5099a2e4388e52fc4b411e5d99a08910608a264bf334938c13142fc630d54843f96d1ca8e82d45091d29620d271723949294e1b2958c78d925a4ac9f94f11d14215e56a4e24e628bf0af2d44852310e2e4928e550c02d4a71422bc9149caa931354928b94d431406e4ec9313b11212250523043a929f98a5f8a70c6544578710fe4d49392b46c47519053ccd31418a57a5a4d4335792ba29c2da66891172929962f248c4994129e182ae8cb0690a728457a3613d49d2d0a75249582e84ea369f84c4ad8c129c9fa6a11b49d3912318249cd935d29)
(k 8 31 0x388d12325185f864a4235c52c5595b2c24cc8ea3247c3d88317a26cc11570b918a464688589ae518529361924646b9569182d6464a311934460992a18909192b44746b815698853ad6484389334d44699223aa09aa48cc12ba2469492d27e4e45c8ab15e5146694b11f4ec9993117a48458898a3a17e6a91949405a8a71168c9422c45c9ae4ec46455a824b44642d5234842c51f1264c4172649234a4182649311368e92518a19a464d109891d242294c116211d29cc93551b0a18b5324324d5123464bb394698cb24e4ac4b8d9)))
(br 73
(br 118
(br 144
(k 9 26 0xcd16625a8e85fa864d45a9d24646b8d3266ad89b0cd0448af3348c86c9a6ad96909626d1b29e1d295856ccd16a34c4d94f5ac0a94b51d29432d2723e0d322420ccd2be2cc4d8d716231452a9a02751d4dc92844a4e55c9992b3a48c95f0e932c0ea549a647c6b8a525c2fd3f0214264792fcb492d11e1224948d09b4644e51b3449b8b51ca34c6ca620f627a34c4d80f66689b16a2ec42a7a25ca9025cd33145993219a16a254b310a14a5da324c51b1b2136928e509c91f12549cb119a314d7139099224264a511e4fc3951b1391ec4e411ca50bf1ae3da326884aca91613260b54dcbfab6166b48379732de5dc5f9431ec1220d25a9662ec2d4af4f44f54d058cb52cc4ca92668224a94646c9313a418a2544693f17e5883c9a23945a8b31d265a761311326c8c509898a464a30d93a4658589ae39447428c891ae1c4659a21a63a45793112e5a80a347438a5a505430ea5349d92509d32c4acd926e34c23632c99314224b517635c7294a55853d1b0af0519528d857a861f53d089286a48548c50fa254488548f626c2a54f2cc0a52244387d09893641a362364a8a3256534a49b219a50c3353b14e0765a89d84c96a5ac539454f41669d92222c5582ee5999a8d92726e4ac989d2091314d709132c728958152525432c651a3a32c3144884a9364d5391390a31568e95e3946b9a20a6a6249c728e928c8da32918dd)
(br 146
(k 8 24 0x9181c5331aa4ec91a32504cd2a255c4887123a19a5795917a4ec4a8438992561ec5189699a27a4b53b2b28c8408913142c68c9aa8d8d71ca32c5448e93914656457896844a729d8e53441966ba4e096ab268a6214f074d4f2ccb184b1322465489746c46d6b14f13a5d99a13a28c53a4e4ec2a4730bd1763e88d9432d65793123235ce913b091146254ac8e94c410e5053d1465651d0a723a9384e841aa658c274792464accd0cd0f22945d9310b3a364744c95910e0d6389561763e8b311e4d84c9231aa132102214a88fa224a08d14744387317a2829389199a1765197e6c83551b02cc74ad618c3b94110e1e49126e49c3e8919312fc529b224e8c8959ae23248c8d99a394b1)
(br 84
(k 9 30 0x3a43a449cc54e4224b3838a9a8d87485a912077504c50775244ed3d082bb8a893b1123a52b03aa4e2a64ecaaa365289c89e9326e9a62e4598bb1b23449181dc25c6e9321ac5389b0a325446ca511e3a4d316648c448d50aaaca2aa29e2256114f61491a7625c315490ee668bb06ea8a1d4428598dd2945d88f2aa6c813b584e91466695129249c6c9722ae364d1474314225391270810b518ac295d5043d83b92a3c959122102b08a189a23caa8970914dc20549334a89d24f46a8d71ba2ec2545a8d71ba5c85d9393446ca5a2b63744ec2252b2669c8bb29a2cc428b988ead2272af8912822e429459cdd08e9a64ad411022ecc50a55544e4475514b51b14d23c4ec6e9371562cd1f24626e6c8d712d053d41554a28448b312b1663d97228262a36264cd16d28a2949589114f4741368d923224d54a409f9669c8a3010a762949f93924428d2b09914a668214b32d40e25983d972aa84ed551412d45291e1412766688f12211e5a8851564d84d8b33551b1d235c3a43a54d13b0f61b45592a146a98bd12e13946cdd14a6980b2106598910f26e8b114623c7484daaa8d92b48c244d10dd2ed19)
(br 68
(k 9 29 0x488d50913445885c99609690e314518b117a196a2939236939d211e11b272a08811224c4b51272fc264bb96b2be4c5630a09d25385a85ea7aa9846c6596a3a52b0cb1d2558a301ece949c3c9370e946c19c46493a764384a8aa22c1d232cb51a43e88c8a724457c4e49547cb10cb1221641226587b2f45194a5652726a594279612be4dca79452b62ba1d29aae22b69c82549aa7225d1b1534b428d290cb2942bc51a3e1411d4529312ac06f49d4f2522624884ed5b21c4c4730cb25c32c5195d0f21cca54ac5dc32d271462622ad6b13b57c99865865a3ea9ac66289c9ba698749b21a2464e50439b20f23644b9721a2236504d928c3648f1aa1a2588939964a48c8e50d51965a8e94740e92043095e5948f80b6505692b6578971220af3a51b1469694926a08d3a45f8bd14e294afa5211f26d5309b4ac05b4743d946146949431d291823d5346446cb11b266819a9491d14e464e9156374488b1262394658d1052a826c90a0a787b0d614f2bc488bd93710a969634eccd16a4c48c9d2264528b11724fc8f933005c92a338714ec4386d1bc408c50af252468913343a4972621228c8ab0e92d44c8a502e53b10e234cd12e4c4b146c2d49b0993946a8558bf364b3)
(k 10 31 0x1ca0a30cb12224e5194a2acc5139254d30d72ec35523029e919ae1231b4b52925049e93915e15532c9c8b529e698d511a4d52719a748d91a20cd06595b2764acd74e43a53523e504688d91ca26d2314a2fc5a97232c629390ca2343e94f26e254a188f97aa989511e13954cc527a2bc5f8a994e26c196a993529a4c80925899655a4e0a8a5626ca6aa65281552c47126e59c4d8ab32c5f89517a3a53b34c2f46288b136918a99723446a8919ca18a5a8d94c44e46a9233741f42a628c9b9310a5156659a62ecc501065a996938a73a43a52309d16a4acad9352a64ec518bb23e5c8d50bb3346e8d11b24b87291f2cc2a63a42d48fa62262958a534c6e8b91b23445d8b32469981a64aaaa1ba1623e8d51ca36466a7a2569a8528dd0aa9a6a096316212e9c84c9562569a8bb0914dc5a8851023546698a29e7482d46e8c514a14a375551b22a6958a09d204ece91b5550871d29589714a2444ec749393144f4cb2c4d34c44592317217268a3613219a19a8d93711b50c3354103d86ea3658d5311e4ec6b93f1962952b1ca14119a8d93757c4ed271275248f9724cc0b39ba5043d9721ba9d95926e20c46a362ac938d51ae98832c958a993b26a4c98a4cc8f88105718a244bd0a3374d305199a3944d80f4dd282234938971ca8d8cb48c1aa2144e8950fa2ed310a31ca528b915e21c5f8d73440338468d221c3d95e0d2204852cc5e8bb12e16111a2bc9391b1ec4b9462464c99a1b43347913b10e1c45787d2742921e4cd2d407b32e03ac0a762644e959176669351462ac538af244988629a61226a8d73a46ca5a09714a6288f16a0a79728d88da460a32e45d8b34f405ca9e9d92346c950bb1a648cb14e4164cb0a52ac2647d1ca4c4314d50b90b91352445a8954e4dd058a4608129cdd1661762ea6ea7223c0f2294a18bf13a5184e4dd54c1d47b2765c8399aa6c81462346d4b42ac9c8f24f43093713d48c14a9692327448cd90d92fc6e9a203089d08d8aaa76469020c25d8b92cc4c8a30b915e0f65f83d8da0a21772348113a5841bc612cd5b04ec832cc911491724b99a2c43144a87534c988d53a51d04ac04dab64fd770af2ccc785b1ec53c6f2be28c1f43d92e8d84a91b264cd28632cb91ca0539320f21961788d94e1041ac770da1ec294bd54c5f8af3147288134c0d70952948d93226ca688134c729560a3334378bf11a23c12e8d96649c8f94319639455a4635425c5f8cd04d8a509b5855525633495059a4627a4c89709534c5f93723a9886aa922e4d9017e2354108d09520c8108329e489662645199a2ac4b9270234812cc4a84a98a1cc3e89114e2ad2326208d08d504cd12e2363c85797e4c4b90b932c6b8939aa05c9372563d93323629d5b09d9022749b86112250c8d8b92cc558972628e9d21460d31ec8e86d264b0941102172968853752909c8792c64ac4a96a1225289e97a2ec4ecb111e132519330990b507b2c53914a1ba1622d45287154c910b128cd309c95b29a5886b9221a64e858a4646c5992d16a7484394d2622ec6b8b325a4fc9c91d1362943a44e9626584c9ca16246c749aa09b2ec1e49a8bb12a2c53109b1aa4d4baa72394d10b10279622945f89b23a14a272588a354c309412ec2649107d26a5999a13b1666685d833a6a57c4881ed352b64689a8f225c6e82b22bd350f24c4a7aa6519232ca0795049514a2722542346514a6886688d2d51b1ae2462ed2712339449ccb2e519)))))
(br 116
(br 87
(k 9 25 0x8e82d4a0a7694a4e28a5445493526617e8e864a4e908ad91d13518a46c9497e49c484669471ca3149a96a35c7b18b13d4849d8d91923948e8a09ae51d1905f99a1293348f14e9286c8a221c10c27a2d8da4b49984b06d254288668f62661aa959434843646698a1062ac3e919474484b90cd1ca5f81b49d1b26b83652717e4cc9487b07b4843551d29c2fc2fc7b1292345a93b1162ac9092b14e4643648e8588f62e4d719292a9a2a4728cd5346295926a133485672be55ca392729e46ca08668bf1ae8e84d4d51ae394aea32041a3a669191ae364510d71aa36472a520cd474959272322d6504c917e1aa6b8da08ea665cc2825348d2fc6c8144c54a4cd08d3945385e99235d254c44646c827a8c95112a364948c549ca193325a538e51562d45f9212362424a4c930414e6b8c90b54844c4e512133449c908e51aa4b51d02d892a3a4eccd2924d4958b52326288e88e98a8d8d902994b16c3d93b2ae4849a92d0d511a0a666a4e19a495470668c55043085b23a0bc9290650c4f492866a425a823440861334ab93524e8d92b0411414ac6a99219a08d494c51ca4d4a186f1324ac8e8d72fc25a49c929411aa648d7465292cc23412516a9491a50d6713206691aa38b13243891907d0d24c4668b13942cc950e511a5e8a911b3142cc5f8c52428e8d9224083095a4a58a8e5a931090a6649cd51b22b6534a723a24e09591b2249387b51c5f4a7282588c7a6a25a6a91d314d3)
(k 10 26 0x648969ca2be3145048717a658488cb4c432d1d0c90f65c860923095aca1ec1ed5926a0b151d2313d504c509a8a39829587b2465348da4e4746a8e534c2ac4c8870c24943947d192162304598d935c25a176598c50fa4f5271aa3949291b2d43643c8928b11164e91d07d3548d9211ca314608a91762ac162628d91aa4742cce524420c5996aaf80962725898a3b8e516a20c4b895196284d30604d3354465271433647281829b98a4a4928bd24e4752b07b32c48c8711d18a35451cb52cc2ba5883c9b24a4699ae3254f0279a61426a8bd12249c1f469a3a24e34cc510e18a2f4919962cc4a49d858a5634c2ca535250c21f44c8b1364d75bc7f04890617a6b8929661cc4386aa3a32c276538ab15239449c5a8e50cb2346a9221a649cb906aa4e8e8b30508389b24e82f48ea8222c4a9233044f4a88a098234ca702f51d24693972354d757c28e9186926e0b51521ecb59a63552714214c354354c51ca324910e521c8d8488d51ca2826293b2620d643a3229a355290d31ca8e89591d16a2f49b87b1ca5c86291d2cc13a23231246941304d91aa09d8f62544c92b364bd25a2e48e9290a7252252ae93528e3645e52b49c558d335c65a9e12727a5a9291274649ba4e3244c92b12a52c2d88b13a284558a935416a53a4a2f418248d270ab3549486aa324dcc50958b534c9b8e52464a4b918b29e4dc4a5271064ec5c8874742e4b313732c3646086ca524d41826caa25148e9390b993a4d427aaea5213d59d3b09da4a6c86c93b5ec1722549d4ad271a66bade3789185a94d17a48d271aa3949687d26246c29c3549a8b928e21ca8859a36948469ca16d14749cb5494394713240a6a8e4b4b516224a939921a46a8e52621ecaf85a9968c84687d4740f65c8398991461ec510da22421ca91aa2844cc5049ba461412252707d1b41cc7b1aa5a89b93324e4f51d1ca6981ec919292e41ec5397a29a6c83649193149c39851051214b135c8f091829c7111a1cc509226a8bd16a4ec1423e9ca53c8c94707d0a492d2c49e92126a39858a72051ca48e6292a2a46464ae96228c9a8993144cd1d03d962184468a7354729a60c13145049aa724744ba3604f4c512e184b12664745087d34c9091b21c2369197212325a274a28bd51c9a93b26e4648e92935cbf13912505d93a2851d18c5a89e89502127a34e728d9494be9611334749ba821662747b09697658c6ca4225a1963191d11d2cc6905753d4a444895129484a195f12939450d1d05f94f4a4988c928253420d652f22ba2baad93a0ab12ad396f57c53c39a862f2729210811315747292111257c2ad430a3254614944b83d8951210412425843ba52598208da22413aa797a25c398a31bc146089495291ca1ec4bada2e4a18fa1710a249446d210914b56d2be5a91a1474944945344dd25286585331124f432caea3aba82d4cb23a4ec9bac6364908599550cb266a683124dd3d2aa255492e632d7503dae64f5451494742ccba945665291490b094f4a4bb2d63643593b23a32d2d06597629e20420c991922768e8cb1541546597a2862669b8cb1663883486124a4693a938236b3a3a03c99619646d374cd3111d262a6823d5d56c13aa784eb0a2246c83ba8226632c4489726eb2a4a2de59858c574c0a4a99939282196a28892362cd4708f1b225ca38cb1122cd2d099484a91410ae94616129e9b84c97e204ab09b8ee15ca94c419ccb0525232ac418cb1221dc23c5597613248cb90b997e32c9d0912d44314f27a2525045754d15b5c44504891ab281d420a9e21c938511414a46f0a7a52348a09251632364b5490915951d0594310915c4a08950a294848aba5a96628215b234378692cc99819d492d43e8a31b4474408991522d489314cd))
(k 9 32 0x1566b86e8ac852949392a2164ab1964d51d4c438895112264a493d23e6084ac98a3628ca88c12e435cd109e96d26a2645191f1762acb08952948e8cb2368c9431312c42524691b1722f202ba8e599654a42ee304b326248c5193954c5086694e8c846d192d6534919432729a8235431472368c92315329cbf05197e9d815631a6a232584ab88c8b594b29c4ed332fc1669491a6082348c8a54e4a30bf53423c5f8a146c5ca3a2721468c827a4b4a8a724c93b4fcd132400fe59d5746c1321815ec612ba4e51b53c366af9572e6a396314123a9a853c8d4ec9f8a0aa226a474aea662e6919ba559823445c91f2329285a8ae945262474b8823a5a8cd97e9d92d57c47496aa25085fa364ac918274cb26a2bc9592301cd2326d250c109a9822564d95124698879474ab1320fe588bb01622852335c9f8a716a2452d26a494d104ed4b5248d93f32423a26617e50a6a5592512a1c4a195f04297e4d8d70a71592bcd11961a22acbb484d508d97e29c0a746446a728e85c919484609251aa35c13613d26c958a14748fa36182519ba2325d81190d68e96a2fc5588d091294890a51322c86b8cd1c4087224218510da5256923647c54d3f0aca3a17e8f94a06126c282aa94a21c26c2968e95911a50c894941124d8bf5253b19a35ca1011243a328e9432921121e44688ca3a8f826d1f46c6b9826597a728d326e49c4b8d9)))
(br 67
(br 105
(k 9 29 0x12d05097e25a5484f0a129218c7f2d42466b883254494af08349c8e851ca92b62465a8a39125742a496a6228c2fc3041ac9dab6a383f89611926e2fd474c42929b92b0fe32d232c42aa53cb109ea829893524647460a4e027a8e3b8cb15e5598a364e9252344528bd1ba26e23a588b315e28cb394f29a50c948bd0b116a1ec4c4cb12b2a45e8a32b69389b06ca9e60c2a5270d950c2724cace2f49b92b46c2443889929456c0dc49d550f24d4909370a5475432ee25a32d2b2520770bd6f2e64d490a861fcdf99729e35c9c83f852996958a1b0617a25665a6e22c2f55b13908915b3a46e95e0d63b92b11d3651b5ac2c4608939963a48c8ae5589894312d1222569082b9964745195611b2ac908b123a25651886af8748a199311626cc129a58c94828c1ed390d622c28c628592ad4307b20c1d54d136182958609d293858890a569b84aca34748ca8e11917349c7b13611a51cb58b11369588b095a4ea491b2be9984e48d28202957715d6f28e56c4a4c10ab234304a90c127acd89895b0fe15d210e91a52b13926e3d87494d59418a2d4315752ca2543e9452729595526e1ec749352c426274a320a54ad1d0a923a4853309caca07e08b50c990b61ec4784c9525a45e8ab15e25c528b79966294d1432726e89505bcc550c48a7a16a8c85a8b11161ec5784aa9a74a4e01dcc114aaa98a1ec4c4e91ba6ec4782b93926c1b23047f2cc8e8598628b3272474990ba19c3d9bb11e0d8598860dd10c4d89923ac18aa8a90b103491d614749a12a54f0a957c30453d55152534be9412e69c89e92e29e8ca6627a658604b38fe12a419390aea1a369d9da384648e5)
(br 147
(k 8 29 0x91a5a1064c9350da08d15e25ccb0b996212e2c55119248d2d137484aa8a24aa5a174469352ba324908a695d465292661924644b4c529a11228ea69190da25cb12669296a0cb16248c2d5294b4908a38c918a4cc98a4a4e82d5292b451d1b27a13a8e84c4bb276668d93a46e89b14a2ac5e89687b2962aa1d4a289518a5043c92125a2aa5cc9684e8969329194113f2542ba4c92d2b25045108d25a464a29410ae1ac9708d2240da4aa9a5a8cd16b19a578c10992a4568a33a45e89b14a0866e8928c126255828c48c4a4a32826089b0a91468c8304a34c44644891d2e4dd11e8d82ac7b02aac6448164ad19651ca50a52749895b0892fc12517e4ec99a82b594730413b4848fa824b8a19ba27a262375410dd4ecad97346c46c659312429b8bc92923a13926c5c89513918258cb595a2c68e8fa1062523ea360c11469091b4c4172b78419620fe5f8ad30a658568b10cb484e948cd93b4688e1)
(br 93
(k 7 27 0x119062a8217e9499a4c838a6a1ca8c8908e5252348770fe2a418a669192ac15406297e34885264cd2442824a4cd2421fc549351ca465311192c45c9d247c6589b04699218c62833405f18ccd2fc9924246c8c8e53a417e749562a44d87f4741666494a11e3145592315a5e848c419ca095394b1156314488b935c3a4d90e5344708dd)
(br 112
(k 0 0 0x0)
(br 118
(k 10 30 0x23e48c8ea36214a31b2152374329661466888b04ecd94946e8e523656856846c3c93328e48d1f1b25196116623c5a9721a23745c8ad1b22d5430d93044ec688d932c32c5997e0b92428d8504af086578971722d8548ee49442832a92244389d24ac2e4dd26225260846ccd4643748b13326c4844e49b15268823a4b89d3a4578a51412464844b8b32a43a5292624645c8c1116968d712539447408da423395a224479363044e8dd12923a548bf1212941365ca626c82b428a25452a621acb911e50cd91062bc7491916a2cc2d4e51ae65868856a9215a49499a3e0cd48cb32362524b4c110a2bc244cb0cd15e7481a28e8dd2b460820d214c4949b25191a06f22c12c2c97e1e4448dd0e916616a0666b8b932c364bf0331962d8dd05499a35c8307499622c568b918c5711e0e9196374571b22cc35c6682b9b21bc32aca23c7306c8b92fc568650d732c8d85490637435cb516623c9b09099a394375190dd26c484d91a21b26086c8e50e535c5c9963484b8348a93344d8830b935c578dd28c33419a6c90635c20ccb0d7314519311821ca5988c95e19a5c85194324656c56cb30fe364dd0a9121334bf1ec172668a91252bc9891914635c4a4dd1961523045a8b91ae1346292d1124ccb309d95a242549b2276066688c13948d04cce908d2e46899a1d2418ad26e2fc9585f91617e4d8cb1661466e8568dd2861ba5188f26212519ca1827a53d5111291a661548d91f28e25cb33643351916a3951d2642724ac1121c4cd15e689332623a44b82b69ca426b84c5233944851911d36448d1b28c25c6b27627223e4ec8c9473343348da663a4234e509723a6c9660550ce5449093f0f22751d15e2e4959192fc23a9083c9ae09894a3048d0f250c929b265848c4ec4ed250b647c6508a254a194d364a586b23630424666a4215a2fc92a8e23a6589da324ac748599ae0692cce520c3445f8cd22c5a9620cd17224a2465688f2366c936092a6250c479b212e374b90b94b4a30d92c426c37424a91a626c8e523e2d4c1123146335190394a34e492919256a38cb2f40ea2441cd3b23a0734ecad344428cd898aca5042a446852c54a3e9589c90628a56856902948929224751b04888505990a2c95220c9891d15a8c8d7048ca32864746091b15e215212c41646b9963a426c9492500ea92a762b44193660c9ea3608a9b94323e2444944949125248450c9295523648c9495a47c1a223e51a4a4f4a6868996214b8865ac626ea38568c2a3632c928dd48545294494588bd0cb294188430913042c5510658f658c1f93614b276ac94346c5051f0e909d2552909b48426d494c42762868d91f49414927a9d9855044b91b23e56832a623442244e4b795a51c6584e8894c4518d107b47d2306895a15446ca337415a6e8cb26234450cb38bf49454aaa8e9b208924a4748ca6e3048d923394ab)
(k 9 25 0x5240fa34a3a599564cc4941463b89b1128e88f27a4dd233043752112b2648f82722652135c948a31825286b835d1b146608b12f41fc4ac9b24a5c84942cd3126e8e92d23e2649c8b124262828c5994a2acaf91d11b48c28cc124a8c84ec669622cc4dcd723226c609a22a64ec4cc26e99a4a46c2961cc8e8448a54cc9fa32a388e9374ec46cd709b8ce52c9c8a9ade28d1f2f4988d132c46415e1c48b26a3044752b1191192d69ca462ac51d1b2cc304dd324e51b209b9314649f93b098992192948ad544465231622e49291d3949987f12512329e1ac6084c91a03d8da5a87d2ba1852515d2645a8910fa29e24420cb55b416d2fd25122a8a8e53c3eaf64680da574bf51caba325880e4568951661f4b11fcd723a3951b08d15e4c45c87293a2b48ea420c92cc5a91b23a2b5350cb50c5484b4bf12a1f4548274549061cc519322cc2046b0ea1c4cd0b124a1fc246469191822ac98a9e4d4569b2129324969330c91321f492830855846a564cc9d95e1ecb526246c9c8b139426e9095a17e668a91b24748904c54906948c31889096ab62d69989b9494a452428871594ab0519324a43b8b62663581322cd414b52505188d144234b30da428af1230a32253b3343f919032d3711e4ac59a3a728b1314e9))))))
(br 61
(br 105
(k 10 31 0x60c5a460a8e9396127a4c48c87f14705b2fa51cad23a15aa18950a312a53466d471d445a3e057a8ea19195dc0fa14a56a8655cb09492621963649115e26d6b0589966b849cd92924b4578772c255c60a9e2324c4ac88fa861fd390102a18a1a3a26d4749cb58af56c55c3145893954c54cad0a9aae2551d0bb95e2d66ca9e8d8a38dfa369b81961f49910223d1f15e26c4688f9562fc314a515216912a5345559347c2551926a4742d28f94f26e90851447d4d5a4a08bdaaa28a949352324dc65865a3a9e8bf286a1aba2544b89147c484c52d614a659391491a40971551f4749a9192c4ab8534b112e295332b4162554a48488a52c22aa5148d1565689095528e4e4b0ab216298a3e4b447d2902e8a39625bd1f0ea2aa9b85889ba4220447ca52ae4d4175292b4968bfa669e8bf304112908474c50af2944842ba9091d5249a8f2568bc8ba0ad50c4749c94d524524cb2c432c488d901f46593922cad12e2bc418912c44daaa05a4892b4a3a9a1692825bcad50c5051d4f42b4998a4a7212c4189993d51cbf04315547c9993915223c20cd918a4a81934854d0a9254554b12b448a329384185693609e2442b4d918225c7f0af0c52ac5d0ad07f364950ad0914846291d18225c990b3122314419622ce9c81fc112588c10f2528af1322a44bb5620c1b1310b30ee26cc78af53c54cb2898962b3a660b11324e5670f22ac15edf98a26c2944f12e2ce9992715c15c608b11210ba63ca688c95569c4c8951560ae5895a1612b4aa9315c45543f0952625653947d1b4eced2464940ee24e17e9193514926a5053712d32c26a91ab64c84ca3a08f4d43f85f0d650c418bf0994745791a6288d8630cb04d6b48d98a0c646cb50af8be35a57a4e2546b46b4bf2b453c418cb1ae11b51c9b97e29217d23554139246469ae49c4b4ad0cb26e46cc50c5475812c44ccad8c529a26624e9d9624dc2c456c9b8993144ba363642c45f8a330446ca90ada364849b956769d216b272286162628569474f49894949c9689ea6e4641d51f02544889b1464f48c94f236cd95a51c49d3926ea98d70b10c52445d4614792922325895a0cb2868f85b26a4c4969190609121e44a89149c1851b26e9e8a38591065fa76769231164948e97a34424e162969d21d28e862aa246c6c92923e6a82662f6b996b0ee54ca32b64ec2cc224711b2272488811612e22049904094a3125c499534ad0b316713251851b3e152c888f8a32ac59c5d08e94a358518f215236453c9914a594449394f51b12723e46c55982768d5374708e5)
(br 147
(k 9 27 0xb98cb11626cc185c851cb916215cd38911361bcd7116918a928617699866a561226a91b1820c12a22749888308346c5352119607929a9e9211211f40fa4184eaf646ca319a4da466c9da2cc4dc1b2488b923a4c83b4cb2f40892bc5c8a6a76768929432924c5331b24a429a3648f29628d4f0bd4dc08f2f49d15a0994c491a9e50c358478ee5d813a92a664a46c9962cccd0cb0b93149e8488658b33343e97629cb50b524a474518a70d22b43988e95e3b51903684fd2d0af534b50d21cc918548b60da3284891a12a4cc9186d0d24e8579da2f4cb1721194cc96a3a25c3e9620ad17f2f453d1d1b21b22f52527427a2082329e9822ce919251254c4104d92f42985e95a2629494e27a1064ac5345a8b63049893f2a6092abe19b5e0b6b989292e232a5a8e14d32d510814a48e82f88f48cb105e9312464e88c92329c458a3139234544ad1232e4a69da6b813d4b49909d0a71fc5897a276bc8578c127e53c91a8e15e4fd290b3364d746c12d19a604b888d2b4a08b14a4598a712d26a2d4af26214e3342ec9148425c76a3a06f08d52c2d95e25a768b512e8c8948b135cd53a412a36458a460d5246768c514e4cca399602c850c592944e9da4c4af955364628b10d22bc598bf0fa24521076a464b4598bb2764a4099484ed32cd70d725251ca195f2762fc548b31764cc65a3e095889504569310a5554ed16a28226ca909b354628b317e8d82825195a2644e8b12422cc5f8cb17a2d4548c11aa8e84ed392422a6959da4b4449292c44a8a51361aa4ac991521da658bf23e2cc8d8b51823148ea32334ab02944c9464a49285494b1060c14a44d454881182244990752944a46b08651894856a324aa361324cc8b060a562e65182d9b248cab3b46a8cb1666e8e1)
(br 55
(k 9 26 0x913546c84c4bd23c9d93d15a28c59855a862ec9d0a93649499a23211a6c8911822d4568ab0a74a429e5e85e88d3649d35ce91a22423642a49193b06a9d2484998d92cc2ccb117624a6899a19a4cc1525994d46c568e91aa2f4659234644846ca620a928c2764e48d929474d90d917a748588a91228c84e8914c453cd5196418bf06881f51b4b48ca3a4ec5e8e91961a2254d911655820c6588b1762cd2135ced02ac4ed1b0d2214d117e32c3c8489ae4cc12b344a395606a568ac94e32c3e85696623cd913b2422766c8d1334334bb3b4a504f4a727e224a38a9266748092a7a4188d50c599d228c5599a32c588c52463446c95e15614e12a1e43b49d06b28c539312a4448769221da688769b21da60a36354dd06a8d72c43b45d8d714e23c578d52c648cd109595e748559821563b46a8d732c344a33947082ece91da4645193306b0ed2ec578a70e928c4b4b31621668c8d119635ccd18a1da6e8e12e4152748d71b22c462815aa793b48c4889199a3a46a8558cd35ced1a208d9467691919a35ca18531566e8e125c4ec09d53cbd1da314d71ca1da1ae729aa1ca6582942ac48d1d4ec259da1a46b86b8973a4d9023a539d2908e51ae48c6c8d12bc27a768d91ca6e8b91c23f80bb1a24c88904d28c2f4a705b234cd0bb464ed14a2c4344e517e08d39423ccd354394dd0ed1ba1aa728cd17a5586a8729da1da9d8e9172176668b11ba6586594b19a48c3e853946314478669d24646e9b21b21ca658bf1a2374af0cd0d53645c8d1162598e10559323945e8e90ab32c3a4d50e52c4598e135c73)
(br 63
(k 8 29 0x53aba4ac5f8af27e5e8bb89d93f5745693f5449589da32a388c9025889ba6a6b93123a236474910e64cc2bccb3a48f8c514a26c17a26c6a9962c432caf0e948c6b8a525646c599ca1ca2c49891d196354d1029cab9ca2bd1d25a2a48c8cb1aa6e8464d51622e60c65586e93668847498956276a58dd08d4640732acd15cd2102a4dd1828d88b17e2c5230254dd12248433a36598e919612332cd7123156729da2be1d29592523e354988ab1222948e8a889b0cb0ad4ec3a83c8590994841e4ad121474194474ad4f49b08d9364745f09b1ccab11a0ad2ac51c50d3b0d648d2126208da4248c3ca8227ab49551628e94a76829ce94640114ab4f4ed2968e919374d901da2d5211b2748d12443b4a51ba5d83b4d91191b214b116769ba2fd1b1324945e8d72425c8e1)
(br 112
(k 0 0 0x0)
(br 114
(k 8 19 0x949661314a4a197e23ca4a3631415e55c4d92b14e10aa0a920d2ab966262495332ac9da3a47c768bd0a504ca3e2b49b1563346b93109d95614a5f9da6584744d95620c4783a966264a189298a47c768bd48c51c8d8ed18a30499925286266334cb4643341daa691b35c6e9a2156030873244669969d9630b526c9591b24250c918bb1326a850c9d95e17e15ea18b33342426aa6246c4c5193a435c948d10b33b4929311292442251d19a08f3443886892a2acac91f2761ae9488923a494989763a4b1)
(k 10 27 0x1723545d848a624646c895857cd94643652325a4dc9f9ae0a7a7a05753c9f98292a5a2d43489128a18217e17e3896ab68a88faa38a3afa204b104dd7f0a65ed4708f53ca70a897a3184789b8b31825f85fa7629e4e8274b32bc2ad2946451d3508f364d72628d84dc18cd524a53d3d25a4a4998999523148ca3a13a254488909252646a84f43d03a9961dc4c95627a48459ab646828e5f9761dc4188f09eab66a8570d623a998a197a3184844e9321765e91215e2742ccab4a42745c8ad1666c890855a4a0bd23c2f53709d32c29e4e95613a2b814ccb1d45f86b1aa9985e9122d4a9334e923e34414a9485293b11e29c54923025a9089094a9889a1dc2d95612148c29255c9d93950c14abb89c8a94ed1b147292919560952ac8f8f231e9ba3a11d294bf34409928c4740fa3588ea424884fca307d2443d1212623a9566889da66234418b32bc25a459722664c415e98a36354418bb08d2e4a791d1668c8a191d12a658e90b308d89d24a058a36208ad2cc2e8fa3543a88911a16651c448ad2e229e4e49591a51a3a1cc3c83194a0bb23e27aa395a09c912928a9a52504aa88da56474254d14c44f45253103b2922a5232d255448d4f14b2625643b848a8a9485993b28a276568bb4945bd1d0a323629a3c88e8ad13d1494745911d51521059544494651a215a4949092a23698832982a094a55855815632d511a29189d47415c48c688951552b45491f2aca525c11a658b317a5c9b20af3a456d291254cc15e92a360af3a5650a7a4aa696b024a578d54a4e91494e5532564d42827494f0a49463a447a529182922bc5291a29c4c9352d65356d02fcd128c74a46908518534a09d29298b14a1524a52329e4849aa8e2821522e4a32563652d0495412e25e858a422e43a5291a2a282f4469214b42d27488d14a485251724a45887956411a23c3595e3444a8234af146548a71770909325196b2fc11a749062466a8548bf1aa2e4538ae106588a1a8e1a252a3a27e56ca28a487492e4acad83486ebb85f29e1e43a49d14e5345e8a51625d856c10294a46172484748b6214488b12346a8a52cc4e51904f44a91a2ca0b91555528a5785790612a5e8bb3a4538a793728648d1b0af1b26a890962294214364d50af1aa7489114a2c4b308325c2ec4184a8a52b64c87309fa369984a91b2ee478589aa27e95a329d99a0598598a29469ca46588bb19647c5ccd10a324a669ae7680ba4cc9c9371331462968c84b5311464acbf4842ad1d3444182924e48da621dc568ab344484af28a47c5e94f2769184ecd51062325783991948420d1d2a41e4b916632c2a6302a7a3648423aa9a3e4ac32d4709d88da7292892a3e2729092b0cb51c2aa2ae928cb4c4a2ab21251963a81d95a5284e52553d4b05e9464f44e84c8ca4845284189d11b4853b0952345988d97208d12e51a8a08348446a3a13a2a41649509e11b15cb31315548f95629a0b2958988b3aee2ee9d8b7a9e09d5509d24223698a3a0a3474b8b4e2ce4743f0a29962e48e93b51c5151f1e523364464689ae01f4bf10629d391524c891a4a1b25288f1661212646ca9a07d46c25d191725e8264d11521dc554bd28ccd3b49b02724c9da53460a3a464998b32524b4928cb11633412e304688d913b14a24a9ca321392a45c8c14a41324286115225c810971ac2e828c9c8d959c538d10519528c9561b214a364609463c88c828d29232244aaace4ac8e91a09589b17234499262364a088b29c26c5702a48d17294a3e56c28c0ea51a52244ad95612b2aa948d9172344a98d62864ad350d915a528958a511a2565592315a29a2ad394654b05c8852641192944c94d5c42ac949454e45051d1725484ca6214a264ab95b36468a7a76a36354dd)))))))
(br 85
(br 105
(k 10 27 0x8ea664944cc48c8d8fa628b50398a72469b95b1371329588b034aaa5ac3c862862b0205f1121ccc5554314794dcad0a72d4244cb13318a6a8fe13552495a465749e91907f246a398a266246628d52d69689b8a74944dc99a3a11b1a4b553c364282a388b3146f3a423a1d24c48e8a10fe1b452a56364c52464dc6595e3245e8a79ae26c9d92924e47c6e8658589210a51ba1dc8d1a922448a8656c50d5311625490a8653465891013cd9122564ad5043c856a6e15a9a9652a614a8e8b14ec4dd310fa4b4548a327215a264aa82b55325c9e8dd0448b12b498a9a0751ba56ca30b247408d2a63b83c8b6448a30952446e8399b22c4ad50c1d49086c8772aaa186b2a6122589390358ee519821435bc5259732d2709d95a27622c9c8753045183146e9460d95041d42448b2543f8948ba0a617c791462a61f4771812c4ad0a308b162234ad0b224452921305430c18a30ad252af8519ba1ba9c8af93d16260a8653428c1472b48ea7a28da954c4e57d55c22457c6fc9d8dfa7aa98b12b41453132d1f0bd17527a9c89ca3e3a49ba3208f9961969084b94623e22c950cb64c3594a07932c2b86b0e95dc5dc7f65c1b25294e196368449292320a628cad1d21b45291f2760fd5b0a31d2a389c8588c532c32ce91413642c4bd4c456c3646594a18a9485282984687e3595315f28654c6583e87e2e86f1290b6485774f45b49488a0ee32c1f42d63ea82629462d624447c2b491554b11d260a560a90a9554959362342545488911a4743f94a0ea9c8474608dd1524c474b0a488528749521ac3f95e0c292218c3f88d09428caf66c3144ac8ca422543753923a2c4224e9144224224ad8a9ad21626094d2ee5acad0892cc32c578ad26a4e4c51373a42bc5ea322aa28214132ca51625684d8913049c94d4ed5903743c922196528658d69e853c6f4842b4951552c40ea528388a9244a30ee12232caf50c1d230247cc113215c588ee5940c2568994ec3689aa562ae1b48f8562441324b8e91621e830b260fc16c4ac55cad1dcb282d8754ec48a4e12b30425c912f449caf09b9596ec5d4a30a31ac4a93d1d29c82bc6e8ee2941d44889947c9d94d0912f4a90e91622cc2da3a3ea36768e5)
(br 147
(k 8 22 0xbb2361ae2469c95d1764848e86aa7646c9896250c48c4952b3042464a87d18a52492838a562ec5892123254825260a3e474a492526214129ab18ad09948d1902368c946548ad262264504a19392628f91d4acdd09596a0d64882c9125044092123a50c6086b962658495531362363049891f244b3a4a1cca4856a52a08a0a422fc26d230908658d628c5da4a08a569490a0a36b489ba6224a4a51f13148ca509924a32c50c2c91f2b45f89d4741468d94337411a4889ea520a946cbf84a9964d86584cab25291d0dd27a5649194623a5faaa6c9da2cc998e1)
(br 153
(k 8 30 0x2343ba4a4a53117c918970de0a24a496a524c42649899653d3f08348cc502748d28265abe13d262628525294b4750cb14150cd91292ec11a658a117e4e46c9526684a531057a529f89746c2be14f4dc59cad0ee9f93717c4c4bf314ac8b3a461964b8969766692b14e4d51d0fe0918a73553126a51d210d946417e50ccd0bd4c42f92d4a49c89718229c4491a2444b52325609298a5fa361fc908a926a4648e8fa748a527626c648d11ae3747086a8d711d3246e8c51c223a3246a8cb1ae1ba628e10e923a374658659534646b8c51c239846d251624dc9e9192463a470abec988e8d50c14645792b26218c949230af3a432cc51662c464a962824c494865a3a1ae305191d232470870962ae86b8bf27a314598ad2620a20a24dcc53a45892b1aa3247099a23a57c6b8cb1d23147084d8d71c28c82cd1d1c292a727291f)
(br 55
(k 9 25 0x2bd314a42f9960e60ee2fa6e196275232824085353c950464089693a948a79525982f946668d52566287f14e23a11d354a894e2a42bd3128e3352111219a5d8a3a320c92ec53a367482bd232be17e0a746c5bd2b14148c14e53d1d15e574989d26a85295a4a4355254d409091b2853524a504af83fa466a8c61d24ec54cd532c17e8e8cd46432cc53943a462866a46484588bd2322948e9b23442461235051d1d2254549b24fc968d5141252729210d93441573441768da5a12c39a3a4a4a78c117a3a4728fa23a46c2a4d91a2a28688951852b44a491982484a18568fa39465a762cc4751911623a32c49429cc11212b41ad1d0952426588e8d128c474598cb27606a5183b48cd90cb23a94848ccb0ad21468929152305450cb4fc344152908d9474258751222145da5a464254d514b2364ac919ca529da3844643b4b126a2f45d8cd14246c464465231222c4e5192344708a78a7966749ae04b46c82156546445252059a324a4a91a2364568c15044b44f4d94751b3b431426523394dd)
(k 10 29 0x4b9ae2f4af9350fe48405891a6b8bd54435492a422a49d14e2ec6285f95f24228e4dc9fa522a45d8c54b408d0d622c9f9aea895f1521fc35c9115ea780af4f4d52369092518a35c94a62022cd513a9e8bb11a9092d1523151d040a86041a464a44f490a8e1211969e857a863091a9289707110a50c4f4cb2643e82bcbf12532c4941644f48132cad8282a393d2ca28c8e95e26424a9fa5a5f822863c969492047d1962544c4994a45f15b11d2ca4fca4865a5298a6e0298452052505f2d44a96624a10a2523497e12a598cb48cc514706116a5995b24654804292a8e3142651d0bf2469495f2eccd3a402fcb135c3f93146c35caf3a46292d23a4fc658cd4648f83a4254508ad17ea083a4cb17e1b4a69324d45392b3345e89b28a4648f8a5192474d92763446e8e103e88e94a55ca68d7344928c10244a189b29a988773445d8528914752d0304d14b42451d2722b52b0494591430b2608d72ae68851a3a20caf0918ee1ae68a322142466b8c112252ccb05bc5292b13955ca589b3045683987e15a474cb092a5a464a5a624fcd11062cc91a762469b812528c9c8993448ca625ac5cd3b28620c658b347c748e11ba2824ac9c8d54c4ac9b73025744d86a8c51640c215f17f63d4b1461368fa7298a4a2b4194bb344354a90d52c44f454a5215e26c9185053b4e456a4213615e2624884a8bb28c548ad34459a321223046a8ad1765282a48316212a4888c95a214ada9e1222bc6886894a1aa9886a962485450952aa28ca18af15a65829450c9c8bb2429681e9392aa184b38bb4c49f8b38611214e432d3f0a32a52312d4dcd11414a51d1d228211f28225654946948910c14944c895a7a34a5e459a3a14a2822044888d214214418911c44c8ad4645042a4a315a20498891254474d137470a360228571432b28d9370e9594468328e92c46e81e468a4a24a518cb5049109c8c7ac64891b47ca4a621462b406548c4e8cb0f2928a30650fe1cc3c8a323e50cad0b3112988d111b10a6e89e8ad554ac9222862b4bf4744a49886ea3a2522364a88e85717e9293224a568139494912564c51b046a6248c7917e0acc10564954c44c49b97e262a29964d8276429450592b48f86091b4c42b51d09191d4c45993232c9b4842561ad4b1460658d6a5885085224514ad1454ac5d847cad28d2513b26247d3d12511b0ad50ca3132146918a19965651d0488aaaba6593b15a4a88d91d1964dc2b5234a45048e8dd26e51c5d89d81cc6ea82494590734dc164b2a9a14128ea2a3e0e65995a10a29256a4623a4c83c85932c494164ad30521294709b276813c668ad18231429ca10af35c35c9932c958bb2461da588e119219a4a4969d2046d3154c919aa254629391ae14e264cb2523840bf1c22bd610b597e3841aa31a9e2bd494d43849f94716a2bd310244d529c518b5132236598e12a24a45512a6483e8af09115e3f88b11a1964dc8d8c11121f49588b314539d28e82fd2313615a6b91d12a2366585f9920509412fc4d8ad3546b8fa3842fc708648bd284284598ed2824a49d8e1524384474d51da988cb15a6084d49196d0af1fd1d2627488d8579d24acaf8968c62344d8ed1c2448c54840c146c46c236a492927e5454119219d2b0c928c9c93d474dd0276448cd4dc989965cc5992b23648c6a8a388105fa722449aa364c49d88e9963b40a14c523354c104d93b296608bb25648c46c919515052904082fc358c246859abe264cd1231f45788926a1fce90af19a4e4908e9252588e1494264a584fc29ca532cbd0cb3b45d854c994ac3b5231d238460854c4c5292465f84c8339530d6a79660c153ce90e92d4264748bf29cc9464e5)))))
(br 145
(br 55
(k 9 28 0x334b532c538539ae1ae2cc988cd364e91824c874a32394688dd0a306694639460a36146688cb14b2564ec3f91b1966c82d8348529b23a4669461a2a18668a323c4ec276748ad0ae2d82da3a3048c8dd2cc2b40366696624e294989b28d8a18e92361d86c8fe1dc2e4668dd22c364cb23423424a468d13346c87329c3a43348e9b24ac458cb1823948c8dd1ae41866842a723446092b2369684b9b2464748e51271b26e9460ec3348b0a19163647706c9a22e46e97e1fc22c8f09e9ba5985c8911b26588d895146146668e91ca22c6e9191ae304659064c9da05691d3a4448cb152304991722d49480e2a38cb1167498a3446e8e534c36408d2445a8a917e398c5a5612245883166748a50e9334364cb1ae2bc474e51ba6a80cb172484c510629c9926a50ccd0e93648c92b11a394688dd2ec70811b20c4a8519226c846c7d29a25493a4222c46c9299a2e4364d10319b26586045987917e2946689711e8e9431162e53b3b43b519032d2124e769ae2bc398e506b9ca5d8d31c25885046c8a2816cb91626692b26217274946768bf18a09d46c6c8cd18a3b4d72422bc24e334449d24945892b1b28e8bb1ca24e484488c112e2c45f8c51b2294578a31723b519116354708708cd32c04188a7692b28c5f8af1161fc448731ca4746c9ba34cbd)
(br 49
(k 10 31 0x17a1368e9ca0908dd05fad6a18c1394a094f14e5189b23a49c5692532416a2f4398d1394d70e5334418d512e1fc6c8374668d718a1065f91915e2e45a9321c422c9391b2b42c4c10cd50c3747311b354478688968d71ca2fc4e4cd16a2e49903ca3612519c8d8ad2644e8b936424a484d90b2394c10a70d115e2e47288519a8d8ad20411b234dd1ca3348f8d75ac3348f0d93549b0cd0791aa2fc6e91911b344728cd1ae4d9431621fca50a08cd26cbd06ea4e2148f8e519a48412526d2d10a47c2649699a139334af172688608a712223a4c9290c12b4a6859c9891a8d8afa4a2e4d908d9722fcb088d24250c2fcd124a097364c129426268a3223215a4a4d92f46a8484cd1b21b2355310d14646b962519da384116259191aa394142938d91ca14e648a7a324882587684693a50c568a92fccd0b123a3345b0d935c27e08f4fcb5182364d719a53d1b1c217e22c8d94f2be4fcb902253b1da58c629672f65ac8f06691e9987f0ae11e3348e9430ae1fd4b0cd53c2d4708d710211ec78bd11d2e43f863c8f284608a916253d5b0cd12e19aa597e0c929ea594e0d529c2b94f2664fc8b1cc3345b51c24a2dace2b61b9372ae5dc2b866a9e49cc582dad65ecaf8d70ee17c5f93f266147324a792d23a464998bf1aa2626c85752c2664795f27e1626b8314991aa384bf29e9d849c4b07656ca78d904b52ca715f27e23c728cd1c28d85c8e119a459467484645a96b2bc258b10e929e9491f24a29c324cd0539d2394d709392d14e4e45a9d23351b1362724846b94a314272648d726249c5f88f23e474d10529ca6e8d50129276669312355b29646c8e85714e1fc3349110228e628ad232748d511b1ca14728ccd2c41ba4c88d2e4609da384b309c8bd0fe2fcd723e494a18ad19a35449c354cd1421dc5c8bd1ca46c8c9d23646e8e12ec17a66866a3a19a62890972464608d91362bc8d8a51a23542d45c8a52724b40b90dc518e92343b8910fe20cd9056a4209e9c9ae0a53448c8830fe8d8a097a7691f1c265851c93862a362845a85b11618a4b46b96232c1322053b2fc0d2589aa749291a2364528c917a5bc5791f1ba394d3)
(br 43
(k 9 26 0x364e916a1d2629211364744586b99607488928c524c515e2ecbf1964ac6c8a713666874a324c86b9a647c6e8344a53943646694e3649d875252236364608832642366e9521ba568b526c67364a70ea2046682b16a2e42f8ad0ee5f819c6e8d90fa47c5686ea364d8a6046b262049b1cc20c7f28608d1ba29cd119a4582523049293247c3a9a71022b4b59365784688b2322b46087f29a11aa186c8cd0f28d94a09692a6e8d92cc2de5f8791d235ccb3b427629620ca70b623a1cca783b8a724449cb522c5488e9272ec668d73a4528769ba394658769362ccd51c200e628c459324b494a72689ca29c9394f24a2b4668d51ae20c4d8d323e374709921ae34c5f84b0a616c19ccb03b92735cb31c21f453c9f8e611a324708d322c2440e6a39a6324364699ae3847f016aa4a3632c539ae0fe6c8e120c729621d211d3a45093b25a4a40d25d8d3244669aa53c34d2b0e9494628669da46433476854a8e3543f94f32c1da749b226c6491f14a38497)
(br 37
(k 10 30 0x9b11b304ed0e61532f48e89d23e364a31a22cc648e111d3941462f428c6a88d1ae4d9da4a48f89d18a2cc6ca321c20952bc5c8ad3b425a3549b96f24e768cd23e3146b8d91c24d86a8cd1ca3848f0750b515a768bf0e1314578a914a364730e51c237e768671aa2744c8a51b25986c88f9ba334728d70bd3a43a4c914a5181322343b92746c22cd52422fc5a88f3b4136344ed464598a519235c748e129c334648e125c136769bf0e614c3751d12e0a76fc769aa3f87e1ca698468b19b24945e8d50ed344598c91c217a72846ced17a8c83b441a7e2fc5398715e23235c7298726c1fc9393f1da2bc7089b1cab784587699a3846b9ab15e61c4d91e1caab81313b53d0ea2e44694b1924d88e9163854f06e8cd05a534ed0ea2f43b499192354728648d53a4ab86c8d553c3b4d728c8f8648e10e93543858711a55ca791f2cc270e924e54cc396715e5bc8f8e534c0dd46c938399b2768b38474939366e87311d4849591f0ed3649911d334528c909b354598d71c21c23545287f15e2cce51a625c3f69c1d253c6c9872de59da71ae47c6a826c3f1ae354588bd23e768a51c26583344d8672b61fc8d84e2fcc39571b24fcb38d71ca47c0cd354728a527e2f43f1964dc1227497e47dbf1c2374a79760e51924a4dd1ae4848c8a51a63544b92729e3647089f8cd1c208b484a78bf19a384d514f2de1aa668e119224e16b29e939331066a8e51c246c8f0c94fc0f04955123253cb396249c538731b22ccd70e11ae15b234c905a91e2ec508bf0e15e423ca71214ccd50fc093a9ec597b29c6b8bf34ce908ea4e1d26987499a46c53cd923e2946a8e132d8f0e50d73a46c9ae4745c8a70d92fc6086c9ba2d43044d88e9ba3484949b23623a5f8dd16aa98364bf5942a43453918229692868a32272668e909b364728d723411b3446b91a47846c28ccd1b2394578d72345a8b611a3346c9061b228ca98910ee12a3649b2f411a374a3116399da0993a4b30b91822d4598af1ae2443a49389999a35c9917a47ccb0658bd17e29c3b88b3a4bb0bd34c708484ed0ed32c8c8bb10635c6c8e10579167282a2748d723e539a61c23996212517e768cd24e2d4698d71ca384a50d71965cc9591f11f394528e155c0b3334e92520cb4f49d18a2ec8c9270ed35c588749a61da49c588bf364a791f0e6294970989d21d22c4d32321d22c4d70bd1626c834ce946c8f8731ca384528feaf81463040a74c52d2e6544d11061a22351914a8d806957c8d3444084d531265211252366c9da0a34645f9623244e48e9250ce23ccd04c91626cd516635c998bb1192364946a93b106728d312e2de544b394509e9da4752726246c4743948f4641cc11e93922474928b363c46d4f1a657c4b47297e2e49f8588d31b26b85180365fab6418b316d0833b49385e18a2191b059a4e5d933334e9099929232485492e65949d84fce935c4fcbd14a324768a78749ae3544d8a51da6c89097e1b257a6e1d24641aa749a6364325270458fe26ce555c34c2447692d15e26c8ca4e4f43b51b24a53c3a4d909711e26c9e867256668bd1ae35452996bb86292517a13229616c9d89c9366692711d364334bd3b43b43145d99a1324b5252564744d8669b247c579960d13b46c96211a1da6594a242364748bd24a8c8234276b39624fc8314e53c5982c51b28c9083f9b23144d8a509da4e768cb1766b86283f80fe959d25f9570e946c2fcc514622c599622946c8af23e2f4d30d71da2fc5e9ca38547)
(k 9 21 0x1d96b2964fc958708b634c4bade10c05e11e6a93f162b791632c0762f88f13f22c6591b09e25c6ba661165389f8d51c23f81586681da3a23d3b1661662d84c90222c22cb11ae1066581d820c8f22cd508b32432c4dcd303496a29c698cb35c7286b9da12732c1a4d72f42f46594316666815ab7a5229cc90833540f63c3169588c9ae3345644fd651293353b0b919a658242b299a624a0892a96464958d73b40b6668cb1ae40814e1d9a646c4892729616c244cb0b30d90ec3985a8b64ac1ccd31966b8e52c40ec494668b6648e151c14f4ac2cc7f0864ec2b14625c6993314e23c08d06c8c9ae0b535cb31c2166668d346c27676a9e4c86751ccd23a1dc9987f14e464958e11ae13b4747292d0b14acd30ec4649b8d329e4fc8d8cd22c20c25a5896a4f4408938c54743148e91a116768479ae2f470862897334cb5dc33412236499099334cb02d99a769190489166a828a628b532c7691b0d54748c9620fe29c478831962fc769ae3842765187f12e4ac2d85891632cd357c11b1469485198247ced013276a723048f8bd2e51d0769466c84d9a2394648769aa38409b1661464584895b11658c6746ced25247c628731b28c86b835d2b23214c3f8b30b314635c5b0562fced0b5282274c914e2664ac4b8a708614c1cc6b98f2be2d9aa17a8d81422965aa4e6a92517a0ed3551d1ca2e48d9190a0a5264916384e90a71b2394d30b90629725e8cd1c26587e0b105cd214c45a9aa0398e2464a0894a9e4793f24a6486aa3a0198be3148f1461cca199a0c50e64d49912526a649721f4e914a384bb)))))
(br 157
(br 55
(k 8 32 0x2e41a2b7b0e5ac418bf3949994b2822ec5a8bd15253c9293f26e0a35a4ad8bd24a53ca3a526491d24e0af14e4c8bd0c92ec588a53343347299623649d190cb1210a51969693324e468e514e2fc5a82748f334419da1d23b4d90448479313b49381b46c8bf264538a315e2e5690be7494d0569d2608a51ca2f4649a638409d4644a931304242528bd1c24e44196b0ce46c609162ecad823ca51c220c6491b534a78cb35c1ca116294ed1c2698a30ed464659ba16a0c946c60939176484d70d713a6c8cd2663144848d95326a1529691d2624945f9191ae768cb0e634c52811b54c99172768a7142274628468e24945288518232c519ba384589661da3446c83f286474518cb1a638497)
(br 49
(k 9 27 0x182354528539224648d88d1e4bb15a2bc9b9da1965f8a51422d46e9a212d484a5a3a1da938468a523a4948d9a61da6c8cd04c9da6b8a30c114a354658833941125a8bf19a36434c6c95a18a988b913129c1b444829c8934c1b4cb028ccd176449251962e43697e35c394365314dc4fc8d96a1ae2f86991b4641cc2b53f26e50d2726432c35c1accd234b329a142334334599da4c429c2fc990fa0ba204a14743b46ca3235cd5182748119272688b53b51b23a4cc272769a63345f8d71462ec72a3e3843a42d494a8e3346a8e52de4fc5f91f1ae3747091d1b225cc9022c9d24a46435ca70d719a418538a351c4488c9b21b2398c53a46989b1c212d20c4d92924a464699da11619a478a71464746a89b15a1fccb1765e822476876a7e6591f0e93543445c93f1228d8bf19215d27e74a5a1da908cd1821d26c8a68d91274fc9893517627e768c12426b82fc304ed0c146ce92b61273a44691b23a2b54d11b11b3b49493516a988569b23245e91f34c528e112114653c8f8a695e4fc8e9311762fc418c139410a7486ba5a2fc658730fa2e4608c926647c4e8a5242334628d51a63847696625cb1)
(br 43
(k 9 23 0x34c4e4b346426cd31163051b08b1e4ed04c9da4ccbf25608d3b46e9431666894b08c8af0ad2945f8dd1062cc699da2f5211214746683f9b232c6b8a307317a32c418a314a354e50bf1a632c4193114e56c1069486693128690925089474658ad86ca6295853a3605a9da69a3235c3146c8cd49c19a9884e9ae9f9325343348e8cb1ae5e8658b90fa244ad91b1ae34c35d3f17c12d1272d4d70d73649917e598698d73042844a4910732d48c84699a35cd53a47082cd4d2620568d507f3141783f09e2e92914d2bc6ca4e35c5f93f26246d7d0af23a46c2fc659a609624e9e8d935d6b06595e46c304a69a63845cab218232c5d8d908b0fa464ad87f2622bc9992b23a6986ca367681fc304af1162725085b25a20c35d3f49c4651b08d2fc7288d92734c8106c96632c2cc7708329c3587314653c3642d4d32bc0da6997e256ad93f06b9668d846cd309e98a8c98224e17e4fd252323845f0d30bf16c4191b0d62cc5193f1c2448e551cb1)
(br 37
(k 10 32 0x8c91d14b3b46695b23e54c0185791f17e3b4e502608c1996304edf8e114a25c1d2385bf4cca784e4d90354433b4dd1ae394709361c2364729060648cd0fc8f81f9ca1ac3a48f24a36423c7f04e29c4b8e16fc8c8831cc3a47689b2563247091f04c88d3b4dd0b117a988748e11922f4c114a698728d91ba5187684cced0fc748b11ae19c6a8e114a49cb30629623544d88311e25c6b8bd1da3845294f32c11a0693b4bd23e8d85e89924a69876a322cc6a8c91c23941062fc599da36420ce51c20e62844c49f8c1166a585b2e62fc2444c4599272645e8c10ed4fc831731ae458e1192748458c91c22cc3f8ce1592726e8e5192384749a61389f91f1ba354708ed1ca34c4b96f32c3646b8e51963246a8dd12e51811a699da474658d719a3246a8d92960dc708e51461fb4e0cb19213864a4a46419a3943f14a2f5bf1310b369ced1ae34e6c91f1ba53cbb0d70e5374658b324e3647086b8a711927e35c53932534598a9992192608e105a88b0d65d8b313520c53873266384d50cb1ae29c35c6d0d91964fc6b932262648628d92cc324c11c21061763648f1332bc29cb335411e11e3fa6e2cc2f94b17e30464864a361928c9620786481acb135c7085886697616a399330d614e599aa1626587e0b14dca893324e699d2c7813d3a4b123256d2723e46c2366888d8b346452423d3f17a5ac4d91b334ed0ed24e3344b4b10cd2f4608d732ca78748ae8c13b45e9a61d26c8769ca3844b86c88f9a61293b4bd0ed1a66092516628c659191ca384dd0ed1963947094aaf832c8e91b3a415f32ce927e5885d89d1663648c99a17a728748e524a474c90e529424e949192365f4668c914a4d4728cb136494d50609d21466c8c914a4d44d8cb18a2ec908e535c0af2cc8d2320acb59570a59373a42bccd166364609aa1665885797a1165c8a51ae26c5d87299646ced0d5192c381da0fe989373a43b4a791b534b11323645989714a394648bd34d77057c8f1195fced16646c518d31ae06b2cc9692526649c234669322c48c91b0cd2f42bc10a2751b25a4ac59a7e534989ae0b11b4d3069a324845e8538bf46cc13a4262478b313635c4b9b20da4c4e508c91a2f4928a323632c729ba384196768e129547)
(k 10 25 0x2f49393f26622c538d708326a2cc4748117a6a85fa3627e3545b1190bf2f46b04ca7e2cc539960419326688e9aa35c698ea3844fcc905188b14e4c8810cd13234861d3314e5cc5f81d9066a84653332c4a4c90ed0d929c29ccb0d911932c3b4cd4cc3b4334891922c4484c122c4d46b9460786c86b8671922fc9fade17c278cb0ee5985786584e04e32ca709e1625f8a30ac22c9993f46c08f5bc598990bca78ed16a2d85e86c9ae3344a4c91ac0b114e53cd7116079211ca3248e8fe16204e2d8588d232c2c47514620403c9934d8f05f08315e448a314d053a4e18a999962e4534d72c4162698cd1b21329e9652a29886686699635cbd06996235cc10d90a732cb30969960e6698d719a768e108b12923cc95dc4945a82748f1da458488e12242f84f15e2d23846ba661c2b78458d71fc5f86b94e24a49c9091b4fc4747098211623cbe8d926a0e547492921127464a70891c22c49fade2de29d6b125564a30cd1ae2fc5b0990a72c46a8e12cc4c4608459da384d30578e1122448769331164c53f14e14e59996af85993519a196364728cd1a45a45999a4b49392b262768264cd4a44c4d31ca4948c846cb335c2ee4c9311126591a534608539921921326686b196c483b42d91b1a632cc48a323481026459a364acd71193646981c8ad18a5184954b2e629c5999612235c8d8d6394b11c2a383243e92714b12246c9291d1725bc8b16628e9081da5bcb591e5045a8772346499a748599b238422c6a87f17e29c4c87714a7281fc358772b62fce91ae3248f9731da384528b34cc28c16a494e923a35cc91321ae3f8a51a208f16c608991624cc3f9da3543a4d91c23944f0a30d71fc5a8928af324354669161466e8e119c2d23548c92b1326687f1621726c8e514a1213a46a8bf2664746c8e5324708b31cc1fc1ba468b10fe768a311e1da538469661828f822ced294648e51c26983488d14a4ac60853a3250c6a92514635c648e126c4cc06d06b2d43b48914234cb13a44c8c149c8f91b19a3446b8e5146354528e1136658970fc1963546486a99a131162658e50e53246a91d0c5334333a40fced17a294bb)))))
(br 55
(br 75
(k 7 21 0x16a12727e5d89d4b45689d1122849905b1cc3582f96650c24e94992668398929da47495853a325e83b54b25646cd71b204b16a488cd1ae19a2d86b35419a6481023049d0ed55c275511423552712d4a4d722c3b43048d1163545c9a6748668d9236294698d532c1d8298d714e4ac428b302641aca946c928751822b4ed1a62cca196b28c648d519a6e8e1)
(br 89
(k 7 25 0x2052d3b44e8771422eccd25614e938993a411215aa39925782749488b18a579aa00be53d5b234cd1722ec5f9d28e86a8cd09a9d2a3a3232c14e2343f92d1da74939176334908d535c1d2274d71aa51c4787f262474769b234c3e87314a0d33b42322e4468ad3b43b8af2928d92b1a2284608cb374588e1)
(br 163
(k 8 16 0x1ae13f2349285f866a4a528cd1724c53929a19a35d252644644295a76828d3924a648769961ae698d91c21191253346b9411b47089292932417c11a5e89b871504cd1a62566b8368e524a649ae34cc487519a1766485e8d911428c539da0ae34c7290225a4dc66a82288e14c48f1da20c4a8a915e24a142729921925385e99a16a6583248f17a1fc2297614e488e1224e9046cd73a47086c8bf106384938d329e2d4ed30417e3049291b34c324e5196384dd)
(br 169
(k 8 23 0x13a364628d92ec5788b2643586690650c8d8a717e32c8c92b0d935c2b63443699a22498866931234938d911b20c588989ae32ced0a099a364a50568d70bd2ed271692b620d1b0bb24a518cd1624f48e8d93244a46c93526229c958514988cd23a22c8306b29c6ca424946b8419da46c659aa05755127a4c8d9131132768c13a4588a517a6986982141f4bd1324b4988c11b225a2186088d14a4c52512d4cc3651d1a67698b18a5ac458cb28cdd032ced3446c88324234c5788b1fc3245188d9d24c4324bb08b1462eca89332368e8ed04b54d3248d8991622fc8e8ed17a35d290fe1323b45e8a5464132948b912b4848c8c11463b45890632ce5)
(br 175
(k 8 26 0x23a1e458a3625a469462d44b4cd3b46c87697a4dc27e669d219a6a8af1c20be4dc4646e9464cc579ca0cd3a43543348d8d53b4a31193647091e0b94ac21973252314d706c8a524e3943b4dd1c25197e08d1ba2b4608b90b39da5e8d546c588cd26e4cc728e929c0a34b4608b515a768b10e5354478d717e29c5e8d915e4cc730e91c23f874828cdd14b334ed1ca0c149cd71aa2c47090619a3642e4ed1ca3846e99603c91d17e7688d24e6888906d3645e898856c8f2f46588d1063646b9191626686b9ca384528dd2ec3141167492b3544cc95851a3629ced0ed2f4528e1162394d3)
(br 110
(k 5 16 0x2664588d4e4228d9232504468d328c34c830832f4ed192354578e1125192728cb)
(br 181
(k 7 20 0xcd13a2bd3f2b63943348924e15e1969997a4ac8d81b4b2a52504929692b6648c13a432cd90892c4394a509d14e09d3a426657906908c90fa15e474e514a0e6668d924a46cd50988a729a56ce91b22945d8e535c1aa3648e94317e4a5271ae2945e8c91ca698e1)
(br 187
(k 6 18 0x11b25a50c6099a8c8b917e51943292224993b4264458d7294658d51921721766b93f19a2bc284a3196728769b234c938e1)
(br 193
(k 8 17 0x11901329891a96832cb94649b8cd286768d51c211d1724c85f2b531264cb0da474bd1121411964c97650ccd13f2562fc4195e4644acd51c211915e9a86a8e519a2ed29324e908317632cd708d19a23a5e9311824641b4418748ed4c4298632b66b8749b219a35c768a31b2304991622946a8e149c49c32c959d272931172508b517e464588a51292422529399224e23a688e53b42f45d8cb0bd3b46a8c93344c4a69ae1aa3b4d91cc11a56c29d1b3b46b94f1622f4648a51c2394d3)
(k 10 33 0x4b40ee8dab22c6668a4a3a394162399ae129394a19921da658729aa49c698d91c20d70a512119a294a694696877131524ed192354579270a315916a5c9632e2534398459ae334e50ed3647084ac6c8ed0fe5bc3b0560c9274668e102f93a384b906d1290ee4495e2326286b8a49727691603b8aecb8708c95343f822caf2241cc364708c51da3691e17235c6b2b64fc5b0e52fc538458708b61c28d870a322626494614203491e6693246c8c8938668e2464948538d26484c931474709761c2609d229e39453ced1623245e8e12521da8d8989ae58c3a4958d908b3b48d95b2c6939a61161323652b1c215e4a4ad94b1b2274768a70d66a85a92528229cc90ed35c8312d17e394938518749ca6485bc999461923b4bb23229c728a53341422bc8c8a5236394669166a8748ed3647081cc8b25253ca086b08b3048d85317629c528a79634c4d716729e35c59d2713346cb79630e90b622c6b8e555cd307691608b3b57b0fe2fc23a9991908b15c3fa5602b4ad5b14e192358d720c03024e5d95b3a446452a522b45f8d53248e8464a3116244528b524e2f4ed0e51cc11e4c8ed0ed2ec588c914a464578d51ca668749b238456c2b4bb1821ac3a48b35c39453ced0c135cb79630e91da1468d96349cd30d508b52c3542f4af1da3852b1271c23584e88914e648609ae418362621524191b0b6749d2368cd1c22e4588768261624c41cced1441188322c358a58d78ad3a4ab8d73265d84dc9594f3a4768d710c3b474ab61ca38411635cd51c213a649d246d4d06d1aa3b470a7e05d8e111a2e416cb523c334708b91ae458568831ace917c394a518213c394bf05f9194fc939371920ed194568bf232749331821da6c8d528c5246a8a111923a748e11ae5387683988b354708d91ca3f8938cd1b216c458b114a1ac6b8e10a3394af028a621b4b796324e4cc3b4c115e534529a62582e428ccd1ae768d524e2bc3586b9ca324698e10cc4c435c274c91da262364990cd22460a82384334728c51da304810811b22663b46ca6a29a3657d0668d94c43254d182948709121822629a88927e252a6aca0bf12c266668e128c3587f05b1cc2188911b34c1b43f8c51ae45870982a091a05391912d4b0d715e4597b0cd56c948a90d6116699aa1c25d86a86aa523845e835d591c29986aa6a25a768bb474636cc3245d88b2d20b919a9c91b112146529da32c3b54d1aa364938e10d5099ad21aaa58bb28646d1d13d05793a2246ca423b45bd255041da8e91b1923684c8d52364d470823d4125a648938e1192505594fc8c85d9590d61166a919192385290cd1c26585d89282254b2929499226e8e864a563b4474d508c95e3348b1963854d3a41da13f3b46d0ed2245799a384534a50ed1c28c8d524e3655b023c589121fc538a30969593312d53c4acaf0e9133354948c91da3845e95b49c5296334c1a649ca69293b4528cb1ca4948c8af23a2f4588d51c260b361960579964ac8d8be49c4742eccd2249902ec8f3349598b24e2e4579192f419a4c9590d34d45e84fc669326588da3a98824ea58a5a3a4d44b0ed282458578b61163585a8af4a4d50769a62f45c9311b2ad84a53135c3645e91b2b24a48c91d0a735c9f98238409f8cd504ac976a891926229623cb794f1769495b325a701724c8a54b49b9da11b3b5191064cc15e7499a19a46c8c9aa53c6b829ce91466c8e1039ae62d25348e8a552c22d1b14b55c5188ca9e4ccb19ca1ae29a6c8e11ca294bb0d91ae2c46a8ed29a384384a518246ccb0929d246cb79732c650c998274538af0fe9e8c52668c8749922367687499a1d26c86c97638527083196354a78999ca58c528b124e324709194fc22c4cd690fe28ca68cb06aa66ad8709821da8d8a534d8f))))))))))
(br 49
(br 163
(k 9 29 0x27a31425cbb0bb22499032c992746291a2cccd0b312e4893326e46c5c8d911b13232cd7046cd72f45da32748d102d4e946c9486b1166991d07491d1ae4dc8c8cb2f4e50468510af4e4a19a21a28c8b524e1769f8d905a91a6586c88613917e3a4990af4fc93ab627e1d232c6c91a40809b264a31961cc9397e1b2538832322b45a9120af0f2988d753426c3652d102514a788325249c659821466e8928cb2f456c459a60a304b5632da74ab64c4928ad1323045c9192348e96b1362eca19331964dcb33b42446e91d27250c9f850ced3348c8cb24e35c5e9371a63645d91b0dd2627294a13124a534528cb15a3745a8b93b4418b317a34c5d91b1b28f8e103054b31e5384c8e92624a4a79ca35c9f8bf19a47c4d91d1ba384698d932441a5a6b8bf0b552c5688932c1967496656c458bb04496a25c5d9221d25c93328629449cd30d33049084fc25ca316634c4b4c11766b93514a32d1b12d2b632c5d94326e4ccbd11b3141d26b93126a3b4d908d9d264876a3a47c668768d72624a48e9ca384b1)
(br 93
(k 8 25 0x3344b9aa364b78d71ca37435c6c9432fca59572362de8ca622d44b9270cd56c598dd3b4708a511b1ba2c46a8e11ca468668dd0fe5e817e748e11aec78365771c2bf803ced5bd370e919a12e6a8768d92fc26e768cd1b28c8d70d73946e8988e91ba35d3305946e9da32c6b9a23643f9271aa3948d14a1d25eabe0b12241da6c8d724e9882fce925c35ce51662945e8e11baa980fe4c9d235470a9e0bd3345c8b10545273a42d4b114a354cb2661d27691b1ae394709194fc8f883)
(br 175
(k 8 26 0x8e84945191d264bf1ba768b12a62f5212ae53c9b93f0ed47c375191660dd2961825187d4c4568b90609466e91a2ea5984745c9462d46094a20c2bcd30229465e84691d14aac9da068a3276a421da58a3611b3b46293729e4fca58bd1a6658224518af1962cc589a266832ced35414d3b51f27e4dc659ae0dd2364dc698b13b4478832323545e9b21fc28c2c48e9190b6598295392864949b0b1304a988e97a354418cb3949382369682590a1dccd15a2e4539372660432cc4595e364659191ae2d64dc9383b49388934d1b11b52c8c89f9962cc9913311b3b44592d1b252ca188ea4e4fc8c85393f32c27e938599966b8e52c414227a45a3a1a64849119a4646b9aa1ca106668cb13f19622cd72f4e9)
(br 169
(k 10 26 0x28c6981329684895e5cc2d8851b251a361a6ad8bf0e62324186c91952ced116384474e50cd1ca05f3a4598e16fc2ccd70b31dc6fc708d729c4fc938729164dca191b2bc384728670ee2bc5386b3ae49cbf0d71b24b817a6e8a51622844ba364846b8e90e93346fcd91ca518df851a361da384928d547c46d9f11e1d25783a5bf49c3855726e6987e19a34c4646c8398cd3544a48d99217e36474a3a1333b4d323e138e107492123246c3396f2ae4fc3584e2fc5191f11e1fce50d51c23b48f9660d523a29c9689716a46ce91a62945e8c90fe2fc8f8e122da70bf02f51b3b4a1893a4a27a6c8528ad464dd0bf69c668c91aa4a46b9211c24d8474ed1c23a43b5271ca6588d8c91c213d11d4b46143e9a652d1b1ae20c6c9da23aa18768d34641ba458733a44a4c91c250c8f29e09623cbf0ee2b622c2195e47c334648d91aa1ca364dd09735ca30a59d222c5396f23e3b4709061331a255c9096319247c6ba361da668d91c24d83a45b14b23e8db260dd3246b91923e3853f0219ca3847f0ed0cd1927486b8ed2944d8d51c25988d88d9d23846a9a60781da6993923a50c3b4972323345388b374324e90fe1d235c769061da4d8b349c3b47486e9b246c72996076ab6578d70be29c14e748e51374cc8f91b1c2458bf06c8d726435cad9aa23429cc91c24183a5272863b48d94b23e0d66c8c91c247846ced1ae1da6c921286324709361d2364b78e505f4fc70aae1062c4398d71b23b4b791f0860a53b49b1ca3383446c8c13b4589371923547281acd7192354e90d91ae3246a8e556ca30e51d23b43247289b0d61cc5394353c47870ade55ca59370e11ca8f84f4ed4cc939661a2324768e11b23f84c8d51b22345296f0fe374728e10ad8d646ced23e69834c6b9622946a8e51da37470996138728cd0485193a4769aa3641b2519ba3841da359ae1da3a4770fe1ae30e294dd1c2598304ed1ca1aa7498711b55c3b53734c053962939d2236768e51c2374cb11d1a24ccb78cb2ae4dc9f91f2421ba6c8cd1aa50c709361fb1e052cdd17e2b49b3b4588cd1ae22c418a308cb0e66ca58bf106728e10a30d746c358a714b1cc1cced0d7192418578a726635c8b14b0d646c1825791615e8c8b318735c35cbf75c65cc39572865fc6094f1434fc264a30ee2bcad8b314e2fda73a42cc46ced1ae2362bca71161da2b51f0991fcd30939d25bc8f8e123653c6e9962b8394649ba4946c8d51c2017462916998a75acad87093f13f35d1b01c8d722c22cb111950c32e45a7e116a595b08c9ae34c70a3629646c4fca923234c4b5642326a85999a232364d728634c709021192866a89688f17a8d8e11ac1294b4b691e384929432ae2c42c53f0ad9ca4fc92a9e648cb3a424a4a4e92862f463cd51293246687f2b6364b78bf1ba9389389a9a63244652d15e1aa6589997a35c6c8e14dd77)
(br 181
(k 10 27 0x23a8d8529b224e27a8d9a61c29294b3b4344649ca32c4dc699ba34c74822ced5bcb395727e2429b8a71bf19a728d74cc3946993f2ce16cdf9572cc2cc2cc70a7e5fc6fd332c61d2385370b311e69870aae37e45a361ca1fc478a347c3a4708d306b2bc4787f0cd22d270648e56fc7091d52c2cc72a8632c46c46cd119a32c709361d235c6c8d31960b36fce511626c730e11460b13a4709ae1466c88b1361c26991f25c3f051a3a26c398832e623a5988d9a61369292d1c214a728cb0b31c23941ac598af0b624e29c8b2b674841822caf3a45996f61c3a4708dd32c364728e147c49d5713553c4cd3f0ed1d2698258370ed374364d317f0ed28caf0d34fc3854f06c9da3a4a70d91c24187491647d1b076a3a3545a93f2862fc6591f25a384729361389389b1963649f91f1ba3854b0939da3646989f9ca3843b4cb0fda70a687e20cc393f0d310622cbfab627eb385faae62c55c1f8372ce4dc9f8d746c4d8ad81e5bc3547683f1ae07e6996f01e2cc4da661d24fd4323e1da4fc708d319667c4d8b317e47cb780f49dd70928d33b472834ced4749f86989ca3a494968cd27e19272a661da39469a9e1c2a588ea8632c52c3a44dca69ca458458af56c3a46e83b2b69991f0cd1c235c9b0e14fc22d2711f13f26d1b0ed1d24fc3a4cd0bf344324b791f27e728769623843248d9ae518458c912e3f86b8649d23844cced28659856d1b30e5ecab9330a122c5f8ada9e17e3b53734c4cc6c8628648fe60cb78a735c3a4b323e26c6a8ed1c24183a4b108d35c7291f1da374708d532c0f0334ed28c6a96f1c21cc28cdd0a339423a748e11da2cc6a90635c35c72936266ab86e8d747c1ba8e8d722c1d293a6e1c21aa99a7e23a384728599d22b62cc579ae61c2bd570ed47c35d370e14fd1b0e11ca1ca6ba9e1c226e49ce91ca4fccb11b1462362bd572b615ea788b0c597e9b8748d523cd309c1927286893319a768d90b335c7081ccbd1c215b4a4c911b2c42bc5f8a73042bc4e8c51da4cc3f8a71128e8384588c928cad8bf0ee19a998af17c4b86496619a459d20ed4dc8d86ca4e2bc528b313d24e494dd0ed5bcd311b1a24fc9b94323e32496868a423347093613224e5e96f23e224608dd14a3845346096224e4dc8f8d34fccb0fd8f0599ca26c6b82ccdd09b2fced0c90c92bc3f8b50b625c3b8a71ae0d746c4b9662fc19a518d756ce908d9da39449c8b0e55bc49d630ed236ab9a60c93a422cd51b247c4d8e51daa5852ce923e1d2a194f31e19c5189b1ba65853c5793f0fe56c3b9d21d2658bf14635c8f8d91ba2cc4d8d31cc52c27e358cd17216c6b89394e2665f9d21923348b0ed32c4d9062b86e8bd1923546c8e10a716627e6b8d524e52c5894306b9aa3346b0d70ec7081fd2727e56c8d94f14e2cc46cd712c2c4a7890869a4e50c5888ea966a829cd556c35d1b1c20961ac8d88b0cd534bd17436434d3d0d74cca18a18d31ae45849c669aa27a6b8d6286948e12041aea8853a4e384a19921291b29394f27a659d2121354292354e934ca796f15e2f49f93524a32c6b8e14dd77)
(br 187
(k 8 22 0x4a43943951b1ca8d89919a989252ae50d1d2421ba6991927e32c588d71aa25c938d91c214b15e53ca727e1163f95b11917a3851b0e52924849f927173286504ad850d4129aa58708d746d3d1b21ae385290d52661fcad94b13238434c8c9622f64cc53d8b09656c2cd1b13d232a59290fe35d1d63c24e50c8b2b63146c835ca594322d330d71668d86b8cd4a470b424084784c94e35c35cbd2962fca188e9192520ecad9aa38559035cbf29e62c599aa0d32966a9164fc35d1b1c23589284797f29e29a728774a4c9094a4e3842a24fd272523149e8d729e50cb132ce909111d18a464a09291aa698af0e935c5645c97a1293a4cb26a29429e7494d26a4746b9920a717e46d7f2de6c97b13638537)
(br 193
(k 8 26 0x17e1da588d924e32411d3b43b48d28c3988308e9da4cca79a63249c8d53742d8e11ca1ba3b4709661ca65846ced0dd344295191923146b8cd17a2c4658d39ca3848b012276a36474598769a66e85fb7e2c4648cd1aa364658d70b61167287e0d358c518af12d3045f9a21a28e88316676876a9a172ab8cd0ed364588c92723546b8e111b14626e2c68d93653c418b339423672af623a484598cd1aa53cbd91950c394709964fd8f0599ba2c44b86b1b238457)
(br 43
(k 9 25 0x2cc6982d94617e166df9430b311f34db30b31a64cca79271c2d38d38e120c16c5986b9060768d6999a649d9b02b46b4cc2d8a715e4fca78832ae50d8f0e91ae3946a8e128d5b0dd1c23b4688d70d73143b87d0ce0ee11d28cdd2f4528a916a2b45785194e1fc3664b855db361cb98830d766c47d7312e1854f2c623ead93f0e152425ca10ce1aecd8a90e149cabb7e1ba3b9a70c91c23b58f0ed1a2579660d71fc5798723e2b663ccd9731629397b0af55cd346c2643a4c90e93648c91f1aa106768b31c2166728324528d515e358e51c22cd1b08363d4b0b314b2bc5394f0af14f50da707f63c418a332c14f3a4c90569d26a8e51ba38429c6a885172768214ed29415a649621d2354708a585b39458cb99ae348708a718a3949487f1ae5e86e8e11ca2151f0e927e374709461c21da35d4925a1328f8bd34c1ae748ed162578708d717f01c35d9b0b65cc62d5705b07f55cb98a746c49cd331e47c830ed34e66c8f91b31e659161211ba49c418d73b466943192354518b30ed3644cce51c232c9b)
(br 199
(k 10 31 0x11d0c91a692834d2547c34cc127e0e526c304d329e4fc670494ed4ccad0e13543b527049cd322c62c9b1aa518728ed1a61fc4b8af0ed28c2b67696325a38472a7a1c22b672a3e1653b49691f23a524314e553c28ccd0ad9dab384f4ed1c29393f46c106b98e150c252768e11caa58768d34646583848f15e0c93a4668dd0c92625346e8a539470916066a8664c5688f22cbf08f0ec1d215e2b4479da4586708d3245891e1446088b05646c0f8370ce35d5b3162ae5f84f12e0ec23c70ade2868f87716c1d2668c913f3946c8d51ba1da1aa6ea3638446c9f92735c36472a3e5183248b1b23847f04b26a08f26a748bf23a6c8749921d26a91f1da384830c90519da3a464a36236588d51c21ae3b470a3e0e13254b2cc0ad9da8d9ba23a7295711e47c6a8c91c22366b94326c1da9399315e1fc8d8768e51aead876870ab69b97b093a362fc72aae1ca1ba99ade03f97a8d8939166ac53a9e1ca272768ad1aa8f9a61da26224e4493f3a446c538e11da6ac90a9e394cb03c22c1623948b2bc3a46b070a4e1c21da6e8e52f699872ade5cc3a470ab635c3646ea86519370e91aa394538e14fc3a4374a31ca35c3249995e1cd4f0539d2364708dd52c8f8768e11ca3a4b98d723e4dca793f0ed29e4dc8f9191b23946e8e11aead876a865f8354e90e9364398c923e3b47091e1a2364708fe17a3546c8c92361b27686a9ca3844dc9f95715e53c8f9ae4185ccdd2323246b9431b2394709361d24dc6e8e11373b43b4324e51c2a7870a961c2ab86e8429da998708e547cb3035a9e29e3b58b14f46c0e156d4f61c32456cd51c2394768bd4dc29e538999162bc4b8b311eab872af611eb784c8d547cd31271ba2e649cc3a6e24e1c23f8a752cbd89393753c15149ce91c29f870a3e46ccb09c2b62b4c597f2f658cb38ed16a17c4b93f24e478af26616346c3b4708d717e50d572ce5ccbd94b0ed1ba5384cced5bc11a6b8ed2663955b15b1c22182f51b1ae5ec5895b2663251f28c2bc8d876aae1ca10c8ca7e50c3856f0e529c3951f0e54cc3254b2cc58c648a596659ca19372ae1c232472a7e1466b8748d756c3843b4708d51022f4649d22d4198be5ec1185189e5bc1da6e8a70e23545687747c3247091e1662f4b79572324dc8f8cd1ae354478e114a2c4bd97e1ba578d611b17e7685f9b247c5e876a32334648d51ae13c709360d716c2c4768e91c25986ca963f85187311e1fc39476a3e0e11da6cc57ab69b88faf60ed4dcc988f236ab9271335bc2b635ac6698768b39d214eb18e50e14fc50d1f0e15ec11d2c4e91da3847291f52c8d99609b14b3749b92714a2c4ed1a64646a8bd1923342246e9ca38422458cb391e25c6093f08d1c21626a8c90e12f46b15e0c91a655ca19331da9394b26e538708fe748768d11ca3851f0948ed49c6e8d30b14dccb22c3f)
(k 10 23 0x46cd30d92324d88d96611a36470846a3223660860a4a354a36fca19da39446c4a41b28d93220428ca524a768c10e52f46a94347408d46c2348fa962fc6a9da3943242fc6c9da8e8146768d546ca1a32d98cb025aa59196cc4d8d73b4136d9a3a39422cb796334c658728ed1c25982c4e5066946768c91c21162322b6999aa38449435d192c435458aca2ca18a40a3a2fa9489b88b13f46ca582b47315e94870a9a2325e8a73b452c475330bd56c8d8e14d44a45389694664b661da8f811a449da304709360769164fc8d87f3a43b46c8d72b647d370e63846996f17e26d276fc1c2df8519bf0ed37ea58a58965ecadb661ae3f86b8a3076398df9a61b36fcbf0d323c6cc7093632c7709991b0e91aa3148f966385b31161c26989b3964b87e11b3b4b396f29e5ccbd846ced11620d5b28609ea36768c92f63552d11b4941724cced4a47088e8c9394a583b4a31a650ca5a3232c19a768769b2166728e10abab64cc28d3f29e62c938504cd0a732470849d213545889f92725227ead91909d4ccaba3aa583597315e10cbd87f2664d452c99a3a62c5391674874870a3e3b4a79a61621da939870dd52c3754f0939d2384768d34fc8f9961923b4709191ca1da3848c9ba1da3848323e0c13b4748e12cc3b4cb0769d2698259da9997b2b658c658d528620c938d92ae52c9f86e9ca3848f9368d84e02d94347cb3963166768334ed4ccab93f1aa52c708b78a596655c8f93f23a2fce50e51da65846ced1ca698768699b23852712e1fb4e0c919a0cd324a30e934c6a85fce93648f8e16fc23c5f8af2de47c9f9ca16216614e7489914a2f41f4729aa34c6c91f15b1a647c46c5b3b5a709c1d29294318a4f48c8d92362948f8d51da5bc728e132c0d31ca138cd2366a8bf1962948f8e11da0e92964744b8cd2366a8bf2322948f8d71c23b5bf22c0fc0fce524e3646b8e11da07e46cd304dc5b0fc7301e1974fccb0cd1a63546b8d917e5bc708139ca3b40794613f1272bce9196294768cd1c235c8f80f22dd702726d9b))))))))))
(br 43
(br 163
(k 8 23 0xd7024a98a667693f08d224a19322b46c8929ca46c658a31a62361ac6b8af2421fc5d92b24e06c8d312532d4d14d3148d95b1ca588cd069a9a7686697a368a793f106648568958b128c5e8698d72bc264cb0cb29c3349917a5786697e2b4464a32b61ae15e658bf52c2f46b0e52c45f0cd2ec2bcc904689932c5c8cd12235c5386b0a72ec518959a619a648da9882a4cb1962c54b0b1324ad8bf05b34c7302d9961d8658ce46c32c830c91322fca308319a3246b0589962fc698c92363f88d94e449d20d7232324e90d72f46c89923a296768cb13622cc10114a5a4e2fc299627499652c5691b272304649326b8b5266484628a59ca3648e8d323e3b4b30ad04c95a698851821822b4bd24a46c51828cc9394659ba19615266853992464588d323e3148e8dd25c7082727296646c928c119634c4b87317636432c458dd0f22d45d8b31a61825f9da384a5)
(br 169
(k 8 22 0x9e9a62b4ed2569c8a54e4529662340d33b51b2f4429431828c846ced4942362b2699da1ac428bf2963051d3740a64d99a0d13b4d708d9da6c88b146324474464c917a3b4e51623840bf52c25cbb3344fd5b24e4848d8a71ca50c9588b1620972367689395e6982bcd30af265191c209e11a66866a4e24a9f9920579ca649662a234c8c9352be29c26432495962938959da364d73a42963b4458992bc5d88316625c1722f8aa95eaf9d23043fa4e1d26c8a517a3848d91f1ca374cb)
(br 175
(k 9 28 0x1461c24fcbb0b322c1d2598a356c1b222ce935d272521ae8e8a32b62fc728dd1dab582cd3f5ec23a2fd6b55c3a46b8dd1c23b57313f26c5cccb0e51cc0e62cced2b62c46a8cb14639470a3e08e8459ae1b2524988bb32d2717e748e51c226c3991f0528e62bc5384693632c599da1d2354a330eb1824a364e92924c56b1ca3b44d95b1aa47c7097b2c62ec830599d24749289b14e15e28c5989b18a2ecd72b62fc4848c8bb3b4948e523e3843a4708e523e65a960a735c6c82928e9d26a9212523948f8e11da05daa2939961ccad89753c1967686a91d3a45e8b11c2a180fe659210b135cad9d247c668a511d19a53c419da1d2354769b237470a5609b1ba1cc3045d8f217eb28b512e15a2ec4d80cc9b30421897234418b31627681064c99a35ce91431ba35c28ce529432c9588d23216a5889b23e2cc688d91ae938e10cd1ae3847297a99820c598b508b1a28c8cd3b45e8a3196364474e51d238458a360d523a4942586ca4e4cc8d9d211a3b4af0fe11a6b8bd14a47c50c8f91b146354dd1c2394d3)
(br 181
(k 9 21 0x649ca4fc9092719a3546c86e9ae17625ca59430b619c5787714e1ac458bd2527687299614e2fc5184b99a2cc0b116cc92bc334518b3474176488bf15e3f864872a524745a8cd22c4fc2965986b17a93893ada13d162ae95b29e52495a5a4d42bca71da364d704487f0af0a19252bcb552cb993112e93825c993344b4d732ce902bc4ba4e15e2bced1dc224972deab95b2861da658d53a4598749462ae5f8d708d9da50c989251aa28cdd1ca6988e8699333b4dd17e8d94f04a9da938cb27e3346b8d5296324519431ca4d84aca78bf19a14d2d26595e23a33407f2ecd5484359254fc49cd33a429e748bd19a26c598bf1b24746a99214d29629ce91a63145d8d91ca6b8394c937473029ce94747687492734c364a30e946c5c825216d3105f17a929352fca78939da1526a8b1256668589271da6b8494e91b24cc698d52cc19a998d91ae53c6a8ed32c34c9b1922ec830324e54746b8599da4843988313632d1f)
(br 187
(br 193
(k 6 14 0x728c93746c8e106b2864fc9386ba561ae4586ba362865d8e1474939431194ac45857a3625646ca4aaa2569f8bb1c2ac8ac8d5232314a188d1c29489f99213d52c3f96f2aa464b39492864aca78d732ce9)
(br 37
(k 8 23 0x8d8bf3a43b47714e2bc46c9b1660af3a4729461d2ab8cb1a61d2394ab8d31963f83b4af1cc3a4a583f9aa37434ca58cb2f6768324e91da34c6599b55cada4e0cd25c5393925a4643fa9622c1195715e35cd1993196748d35bc3b42fce553c1a2768769aa32c728d358c236728ed1d21fc938728539daa58ad8975bc325630d324e1967695b192ab86c84d9caa7a561ca1925049494f1664ac8e91b1ae748d34fc2de7492b14a29c648d51a62cca78d91ae37533)
(br 205
(k 9 23 0x1fc578e556cbd8bb2fc418cb3261ca3855712b34c1baab8d346c1ab4ac999d2384970ed16c2ae959335cc2e634cd1a7a534a29392a2504a48bb2c6b386c870a4234c9986e8bf1c2514cbafe46c5797b50c55c17e748e11ae998971061dc6586b95e1963f97b0b6b78688c91da384274d71a69f88e82999a4646b866a7e3254b05d05d1c22568c94347435446a521ae384810b33b42cd250e524a29cc9196a7870859a861ca5d876ac635c2d883346ab85b2ce1fc419971ae5cc3754346c384cb0a35ec0d61cc419572e61fc1d8770b62ecbf56c4d8b994316617eab86b9461dc4186e8ed1fc538af4ac3b4749410d51c2998d31ae32d6f0e51d23b4708d71a69f86b8cd1aa3254b0a31822242f95b0a61ca598408ce17639973092946358a70e122c65a9e0182b4bb2364ac970ed534448a70e619a65870906196b78a30a34cc52c8e8c91fc6084488b0ed32c6095e4fce90e914e2bcb78749960ec22c030860a73a44b88b1ba3985b14620cd31369381c2ab8cb46cc387095720cc98bf0b31973a4659a34ac1c26e8ed1d29f83a465a56b786eab60991c256cb31d248439870a56a7832ce91da4ac6c8939aa25632d1b52c166394dd0769ba9385f94a61c4b8e150c3946a8dd1c299832d4b19a19a6a987266296728e1106b18598a51a210c518d51ca2d8a78a0b4656cb193f35c50c708e52c626646c6588b3a46b87687692e2952b34c1b0649ca4848c8cd24e1a2768d91c20bf3348c8e113f3248e9d20d93a4668e52363846e99627e28c4fce90e153ca68cb2c66b8728ed076a4e749871335bc6b96334c33)
(br 25
(k 8 17 0x38455ce51a65bc658648b62ae418d761c5f8af10626c5189714e65cb7a862562568d9631ae2bc99ace1923b46e8e11ca34d3f032c993347087f19229c4fcd752c50c4c53325646c3f8d70e11ae9f97903b9461cc5d8e229c3b48d8e12cc3347091214e64a9e23628c599572864cc728c91b238453c9f9ae2ae69b960264cb2bc2c465866932bf8bd0af5bc958698cb05c92e5d85d8d61963b8830d329ced27e1fc649d2938768d319a364324e51c232db3)
(k 10 28 0x728d73161fd332862bd8712e16c58cab97e17e41846ced5cc50ccb0bf1960ce5786b2c646c4585b136266418970e11ae76c5794127262d730feb38998e15ec4cc6b9431c23755b08d9d21c2998e534c0fea18430d61cc2b2749430764d43b946266598970b620c62c3853310658cd595b22c3849b13332c3b472aae5ec69ade2c64cc5f9430e51ba50c2f9460bd26616d6f28658c7316313659c998bf5cc19cd30ee1ca34cb30e925c5387683b19222cb390646c2947f1961d236411a769a63944d8c91c2ab8af4ac334768d71c239469a7e1511748c86597e3842bc5f88e9aa385590af50cab87f05d4fc4fcd708d1aa244588992623845c8d73b42e48e9332360d646c6599a0d69f8d71c24083853f25264a960e11628e92517d23623a8c94d0d74948117d1329481162388da961aca12562ec5a8bf1c2ac8949511c2464c912b166768668d714e65a9e0b31cc3f85f9461d2d5850cb30ec374a18bf55cbd82b1161d24cc728d72ec15eb39732ae8d8830334bf3a48d8ed1163846eab61462d8708e532c55cad94334c50c9b0d92ae61c5f86e8fe1dab983f9a61166585f85f20c3b8418648fe5987495728c538af4ac3a46b8e51c234d3f0468a3334334d527e1166b8e113f3254b0bb14e03bab238446872518ac8fe3b4398354a31ac3848b1250ee29cc90bf19a384cb53c030af14626c5387f2ae50c55c0ac7f27e0e928c298730d6578a70e126ca188e0e11ca519430772cc399572fc26c708b61da4183949f96f11c4d96310662c2d967286458708e514a3743953f2ec384769635ec0e928c158bd0a62bc3b8a74ac3f89b0b655c395431162cc5dab615b256324470bb2325fa9e1c250c9f93311d4ac35c9fa4a4644ac9f99227e4aced52c1c22ecb18d761c5f97313616ca7826d732c62ec28cb1b0e53c99a5a5ccb294f2ae2ec2d8d92fc5987095e0e626c7f0ee29d2b08b17ea187690608350c99872a562562d877116ad81d828d1d232385591661c2358c90c92ec4cc8b13f25676a9630ebd80630e52c5382b15e4fc0ec419460d7192a587087f61c58ca58a72b653c3f87095e284d78a7b0e238a58b32b60186b90601cc7874aae458768e11ae2946e8a316629c338832ec4d85b2868d846ced1c24b83b52b2f622cb19670d74cca19a6e584589588b52c6589b076a964186c8d51ae384528bb136999cb0cb1c272c4da86266bd8a193339653c45874a56ad89994310661c2ed4b58c20ca7966296384e597f2864aca792e1162d8708cb3964cd570e91c22943a49927269cbf957286474e59191829f870870a7e35ca305f8b79da294538b34acb39631465ec579331ae72cd30cd30e3845e87092e294538af196296458748e128cbd8d328616ce5a360d83a49714e22c4d8b30334e917622c4da666585b0e158c23a748e11baa185f9730e158c4b87714e52c2e4834ac3b4748e51fc266748e10bf394670c914a63c9a8ed1c24ac6eab60bf3a47094630e2fcad8a35ec1d24b85b25650d1b05a9da0b9394bf31e2666e97b55c17e748e11da266659930e158c3b54326a196ab8325432663747f143464bd85b5bc364728e12bc32c32c32caf22cb989597e1c2324338a117e5d86b16617e1da578b31dc5385f8c91fd4f0cd1ca3853f0e91b23346e83584308e26c5f87f14620ce51c21ca3b4709961c2bd86c8e51ba2947095e0181c2298432ec1ca3853332c578658d6296458a713611620c4d8a71cc5354f0b629638465a8610612eb394f13629d2b2f61d23855b1661c2518a78b314656c2d94346c3b4a189730e16c4192b1c2b186c8e555c37470a7e0d88d85faae5ecb996f2c614e999a6d982d2449291970d329d311761c23544692b53452cc126625650d6f18b0ed52c8d8669964cca192b25c6749697328c5985391b196278a591d1fc22c1124c48b32c0ed32d4b1cc608709660e66995e4fc649d226d27)))))
(br 193
(k 8 19 0x35c1929c9431a64648d8cb1aa6e9271b238424e4b84ac6595b264598d31c22825e95e15e3545f432caf1a64087e27e34c5f12723234c419732b622c6b91b05d4ac35c698e1204998fe0a7a3a6a8d31961b26b8e14d42b65793f06aa82908e1232648be92b26a35cbf14b15e106999491165cc3548dace236ab94315729650c5f91b1fcb792b19f1922ae324cb91b29667c7f2869381fd2735c17e399632661ac938af1160b33549498752c6b86b8b146c35d2b1929fbae2662626594f16655c2cc57a4e4d4a195b23652c732925ccb398b15e58cad95729e46cbf1ae29e95898812e6a9222cd2729e2bc708959ae46cab8fe11d2ec5f8b30d622c9992b135256948af23634d3f09495e4fcc969ce9)
(br 199
(k 8 27 0x6c88918255c9393f14a2e6458b32520ed474969252326e86e9aa35c708c395723e5ecb793f2b653c46c1985b1625994b2c6728729a61c2394a593329e65870946196418728bf81b3b44654b19653c17ecb87f53c4b86b0ce2bc4588517632c1b14f28c998d32e68d81a66e8bd1aa768cb1b253ca594d01b39470aae1c235563053c728d72cc4b87310629c6989b0ce5fcb783652cb996347c16634ca589b146464659ba385430768d11a635441aae61c6b91f0d95ccb396329632ca78a314b266728688d317a61ca6a86198474e51ae5345d8a31aa52ca18e10730d306ced56c324698d51ae3853f04f4ed34c70a4ecd8324e51ae3844b)
(br 205
(br 37
(k 5 9 0x22c6e8d7166384266339ca1ba3951b1571c2394959a632c394a3)
(br 25
(k 9 23 0xd313653c3b4b30c9394658e10ed2fd1d1c28d870a5619c1b87090658cb300d8a650c599a649c3985ecd30d36cc8d99f1570e661cb38aba86c580fcd30dc57870ae61c234cb30e158c8b09398b30e5cc8d91620ccb18717222c374cb23e4cc1b8578d90fe3988352c34c728e126dd70e10d91a6768cb29c1aa3646ebae3846b94f0d1394a3074a66374b1872a7e20c1d23f8e119635c538a313620c52a4e53cbb11d1aa3643b4d30d126c37452cb19aa1ba8d86aa66364bb29e32c970999161c23a47085f106cba9e6ac0e13b4b330e22c7f0e949c53d1f08311699870aae8d83a4b30708c22642d85328c3a435d3322c5bca78a797e3f8518e917e3985994e55d2b15734c116748ed076966418a715e34c6b19615730e998a316659c28cc3a3616c538708d70be1cc459335ccbd8832ec34c938cb26c112658a727e46c518b30b33246a91f1b226c1ba579caa588d8698d722c9f94b1921c25dac61762526a8d929e47c334ed11626c698cb25dbf0698cd0a735c4d4bb060a52649d22942d2749963644d8372f647c7089f8af395a7)
(k 10 30 0x9b3b4708708ad92126a5c55734c418708d3106b78b7b0e35c8da6626c2bd9f0e12aeb18b1af62fe1dab789b0fe1dabd84710616c69b2e0e155c6b95b106b982f97f0e629cb18cfb0e20c5189b06e65cbda862c626c6b87315e5bd671933165cc4d8a707350ccb8519571574cc34c671361dab98aba861dc418a723632d7f2f61ae56d6f2ce958458b317e1161dca1b3e176b186b1ae08e16c5f8e6166385730d71c2578668e51aa374709461c24d86b90634d3f13f28a4746685a9ae29d4b0d91c28fbae0e103847f3a46e9762bca58a58e610c3a4cb0a316c1ccd30a720c17a6b8ed19a32c708dd14d23e3844c8d534cbd91626dd749ca7819a38417cd55f43846697a2e88d9ae14929e4ad4d0890a70489164e89ea9a14e628830b118a578ba2ec6c8588e14a57d49c9989f8cd1a635c948e10538af0fe5e4b78538890feb8b424fc4f469962116628bb1b220c94a4e093a9e314929190b134d3d1b21ae948e15f481014f224795a54108b15e08b2bc9553434c39883554504c10c14a465d5b12712158c8e8770d620ca795b1a69f89f976282538b33b4554608bd1ae56ca68b327e38417c2452714e384d54d44ac2d84ad971dc8d82cc770a34fcbb0b31ac53ca710664b7e17626c29e1fcd507f3649f8cb23e12729eb983994e1dc358b33b44d8e111c3a46a8d91ae3844d89f9da32cab91f2fc3a43b8d50af32c4587f1661666b89b1b211632c5d8b33b4538b60ed06e458a71460e65f9631ae49c35caf23e26cd304c9461fc579330a629c1ac5187624e5d84a5970a72ec9399232c334658d722d4b08b1c235cc589fa4e11265906d387087486b80b1c2459730530af29647c7311c22c670e91ae35bae15e35c5b0c924a4d8bf08f99f22c399a625650ccb1271ae32c8302d95b3a43a48b23e3944d8dd1da116658fe0af3a47688329c0e90ee6a8d9086384728a51baeb83996629c4d8832eca78668e51b238408d2bc528e15a4a68c113620ccb0a514b2ccd70c11662bc4d8bf34c166748749ae3647289b14a3fb4e11223a35cd50cd2f42252929a2562ec5986b10634c4848c8d71a6458bea524088e8939a614e6ba6a13f2bc5988332446c4592b1a656c5d9da1da2f44c89591265b7e19234c668bd1962946a8d91ba3842bce528c0304752707315b2eccd1161aa9591b3a44d8769961322c46a8c51922945e9a63648f94f1ba384970b3129034d5126448a3a594a08d1059a36409251822ca5e9da324708709aa32c46c2b4256699d232c8d95e0dc1cca716f2fe47cb19270ec25611f2bcbf1cc3387706e32c538b60a734c9f9331ac0d65f91b1965ecb19271ae418768a58c59ae1a6958c13a43a4430e946c24e748cd1ae58c8f91b1a6659161c227e7488b0bf1c2ad8748831aaa5870a8632c58cbd95b35ca30c388e27e4cc1dce51b25f8d30770e94ac5b2c61c23a4658be1a653835c5b30e4582b4470e916c5f8569a632c7f0dd1c235c831570e11963f864906272458458992bc3856733e35c9f96347c286698e65987282b5331a6769270ed47cb194b1964dbae1271ba768d10dd36465876972196668769361ba364a529e384971331ba64c9f9c713327ebf9b714b61c3857b33e35ca189f94b59c8d89fac614a385570b39251c24b84328628c398b7a7e5ec5289b1ba20d2729e5d805b3a45f8e614f27e749572ce3f83b0e91ac33870906958959a629cbd8971460833a43589719a3546c88c9ca38469a361aeb183a4cd1aa20c6992723e3855b04a4c93a46a8d91caa58354d71a62948f8e522c25c1625a4e91a63645191f236939960a73a44a4999aa32c6c8e11ae5d8709360bd3945286edf87685d8a599a46c2cc5d9922366b8669161664fd2b2b67487499623a334578d73943b458d570ed49c518bf1ca35c8f9a626c3943769c1b)))
(br 211
(k 10 29 0x709d20b66b91f0e91c2394bf06e1571fca191f34c2cc708a52c635ccb0a193f3a47083b0a61d26980893a4730a69991b23e6595e1da3a4708d72ec1a69f91f0d13946a8d7196384a31430af23ec39732962fca78bb0e92cc6b05d9d238434ced29c33452c669aa1ca648e10e92b66b87482f9da35c1b8a334c8b0bf08e384649360d73a49f8ed11626c3a4bf1c21ae1fc8f93f1362cc5f94b39447c578d734c1169894f1ae47c608b31366586b8e10af3948f9460189f8bf1ca3840e64a54f0ee71c4fcaf11b35c29c4581e16629c45aca14e4ac3b83b88e19c5bc810a71ac458e156427e578d7256cb88c9513241ac3248b50c4fc46cd71fc56c5d91b2567682969f9923845c91d17e35d353a42fe458a71462365f8731ae2bc4d91f34dcb0c58b317c67d3f0fe13c5f8a708b3161225f8a71cc6b906146748e15bc3b49b28616cbd9631a667cb98698fe1c2c38b7a9656c286a58659065fcbd95b1365f84cce92de50caf059c832c61fc5397e61d2b0e51923b48c8d31c29f8578d32565cca194b30e5ecb189b0be8d876a3e0d30b67488317e52c658e555c3543351d24a1c26491926a32d4f0c927e34c8f8e10708b122c3f9731a629c5d8b31361ac418a517e76806d9825228ccd15132416a76ab214f325350af46452c8c9332563948da3a182364d70cd1ae224cb3a455c1fd2b26635c8f9a626c1b05f99a4d43f91915e3644fcc923e1d2364418bb23e6b8a51960ac6989b3663840d71965ecaf61c8f96f1762fc4194b394330d713f29e47cb98b99da35c709161ca5983997e08b17e748d723e53c599572bc3b4a70ed1c23249b13f17e52ca791f2ae46c13c7715e2ec6b03ba6653c8d91f136658b3860aae26c8f9a608b0fe9f9572b625662c8d95b0c11cc5997e1da998a71ae418748e51aa35ca312c0d51a64d476a4246c1767699a1a647557196748d914a26c7094f25c1712cc5c5950c1624988408969963b52911d2f49f8a4929354648658d71aa4fc354c923a9a81026088335c35cd519a4fc354c95040d92cc9901ba82988c127e2562ecd50d92c4354c9564e92b61d23b4959332c656cd31c25ed27)
(k 10 33 0x529da3545e8992524948c8a30c9394708cb031674a660e126c3997e1362386590616c2fc7f15eb399f0659062cc9b384672ce28cbd8af0fe29c398832fc2dade1d2384bd99f2dec38b3a561ca20c7092b56c8d85f8730cd61c8d8af23220c4d8dd1c29f83348eade0e65bcaf33e1fc959872361923547693529a474b396f4fd4b0cb1924648d96f1b23742fec38bf136728ed2962bd570e91c2b988e8749964ac6c8a51c2b182fce907f3545988b10626c658dd1c22b607f10626c5fb0eab85fa7e52cb79ca01822d6733e5bc374538832ec4d8b32560cd22c52cb79762cc4185b15e1ac4da7e07f4fc3b5672de20c4d8a618722c418a702b2bc4d8ce0b31cc5d89b116116c58b3a9658cbd9b707e1662998706b27e22d6f14b0e11ca9f85bc9b11652cd7a6633b261aa3646e8e128c61c99872a7e1d2b797b2c6bf89999611620c599871462fc4d8cb50c2bcc3a360e53a46c8cb1363755706c3b51f03e8e108927e4a44fc2b4c91daa68c122c1fc6c86495e5989f8af26651859caba964ac518b62e66586494e14b4fc730a70fe4fc833a4296768af1ad270cb19a2968d8d91c230e58c8f8cb1065bca58b79667286619a1d21766a919136908d91c21334fcb79ca1aa4cca304ccaf4fc5189b46c3851f0ed0e95cc4191d23236470a4e25bae15e4ac5f89b0fe5ec12c93a661da8d8abab658c8f86e8e50ccd30ed1922fe3b46691b1666a8669964644d83b4589513a4d30e93648f8dd14a0ed374698d92860ac1f8a3196198e125c05d545271254cc19abe97a56c9f89f9272566a9291c22822562d22eafa0bab28d92b64c4395332524c8668e518a0e156c8d8698e116299b4219a6c866a5224e56c948e15f48112929e29693893afa4fc464658e11aaa689fa562cc38469a361762a42c45c8b525c2546595e1725987094e2b5413b42ce93866aa225249c5da421ca8c8e132449c3b4d3093a964acd50d546434d1b0bb4fc70849cbb1ca64a6a16634cab8a30c9394658e10cc06a458bf0be2bc5185fa9e0a7a323b48b19634c4ccbb0d628c6d14e1da2324844ea661fcab92e29e8d8c116608b16f2ecd5a661ac334cb32e67c32d672364ac598354ed2a267d4b0af55c3254f49c2564cd211da19a8d92512b474578b31a69f896dfb660458b32c61dd872e62388c93606c5f94b12e37e29c5b1bf1bf2cc4b13d37e4ccd992b2c650cd303b4708e51a6df8b312ca186720c6fca31760cc3b46c8dd13628c698c905b15e28ca193f3947086041a328c70b2ead96510634d3f31613f0e62bd9736e62c4b0e94cc2fd430e961c1d23989b15e3646e868d7f39464ced15b12c1a67682595e50c2d8831af2fd8b55c38476869ab6bd8a193f5cc3a4708dd1a6b389991b256b1b660970b65cdb30a6366ab8771a620c358030832fc538b333e35c4d92b0ed1c2a188c8961c2519635bc4fc5192b0961cc4d94316622c4b8259a658c4198704b55c1b1b315e55ccf98b10661c3856713650c3a5732c646cb784b0cc3b46a8e50e9474709192f6a5876a3e074a965cc3a4768dd2b629d2d2ca1baab8bd23e34c8b1660b11da3848b0fe34caf06a8d92b6d98e11573b49591b1ae2cc538732ec0e63546eb66384a305d9aa3743b473232364708769a62cc97052c9f9d25edb315e0cc258d626d2775dcb))))))))))
(br 37
(br 163
(k 8 24 0x1ba26647d391a64694d0b33344b429a698a32566e8b305f2ec3b4cd2645280e69691a37466a4a24a4645996232c146769b235c8d892835cb11daa69390b146cab8cb17a7281ac9699a35ca7857d271b234c7294b05f3348d85991b1b26b9321633346b866932ad85384dccb2561765f9192422b4768d91ae242699329894d06b82bccb2be9f8a71462f97327e35c62a5aa69732bc32c5b0fa1ac518910cb4646d13f52c122659662ec6c8958b58da6981b42fc7d1a66ba36394b10b504c8fe6982fc5bd272b62b69f8495274ac5dd372c44948c86b0d22349d12b34c6c9ae1b234c810bb33497046cc51ae49c428af1b23b4b1242394c102c4d74941372349389717ccd0b913f35c6d1820c12626b8cb4644dc2748f27e57c5f86b95e33490a3624e2628c84b8e64ac6587d2423946b0cd28c5d97a748e1)
(br 175
(k 9 27 0x394d713314a2526088b16232c0cd3444c45489119a288c11b24a48d0ea11a5894614c2182a4345391722bc6091a14a4795729a32c730730bb4e40ce16c988734e44948b28c13f4e4589464cc5da9a2b4ab84e5313044c4cb264a78b30d920ced17a38449c4fccd0548c532d310b54d46b86289e99a8e86582353f296668d73b41662ecad87d2651909f96a27e4acd70cb464a58bb0d7364364b90d7474458e52c432c1969295b2621469e99a09893f2e69e8cb1b29392b35c474459825e8e13a41a22445d91d1193066e929234d9846a665cc3a94623a5286e8a62c4464cb16a14a669da14621828ced2f42f4831b223a3b4e50e512e748e146c2326685d83145192523a1fc458cb2f4dd0dd07693323a6e92d28c5d88b0a332c8d14a2fc3b4cd0ed20c58a364843b4d91ae26e728e109991d236484cd25635c709d21962bc58825ccb4cc3e8d92b64a4364d714a3752754c0d91629b89591b26276876a9a0912c4c10958cb4cc35d3d0b13146ca4e7491f17a17a17a8f93111b2649287f24e6e8e114a394d3)
(br 169
(k 9 27 0x232494bd09b1b23a826cbd2044648346c234609a623247425cd31a24c8d53b434cb3116324728e1011a3594676890866946146728d913734c70b7e0d36fc9994e1ca0e56fc478bf19a6a8a51c2458768d31b235c708ee1c21466c8d71a64b8708e51fc0ed34c8c8532964fc959ba051932354ed46c668494ed3646b8a51c24d833469b7e2948f8e12cc3f06cb7e384748dfa564cc3b5271ca6587482c4cd1b2768a517a32419a138d91366a8138d935c598e10b784e55c8f88f0fe2cc659ca1ae3343f8ab9ca53c8f8e122c09c4187309e5bc459872ce5fc3f91f34c16f1333542bcd30d5314e919a47c3a4d904b9d26588d14a16f3a4c909cad87f49da7032c993a4648bd1b20b125c4d8d72b617ca6898866a7e1f8b317a294ed1c21161c21f9ca1d23249983f2ae2f409cd92623846b80f26e47dd71ba53cbb0dd1aa364708408728cd1ae1ae6c9321aa6288c86ba362a48e8c52c41768c992384176668d51c22b60e68c8e1324364d703c35c364b119a3166a8cb1c21f8928af236699d213329e19626e9988329c32c6b12952c5d91b08f364668138cd324e90e934c2e6749371661accd9190b646c4d8cb1b234cd50fe3752763c0a31520a346c9912d2e48e8d1374ed16232c6c826ced334648d52524846b8672661623246a95717a2ec418cb394355192622e45992916aa597312e4b49291d14b0ed2cccd0bd2665d95b2364ac5448c8668d549c929921da2f4544c94fc4ac9f97e27e364d7093a664ac9f848ae635c5f99674876876a7a354578cb0ed3649486ea565bc4fc8d9ca4cc90a9e2560e92bc3b52b2324cc9aa4e63c4ad7f2de2ae6b88d93353c6a8a517a22c3f80d676a366e8e534c0cb0cb23ce949c53cd31721da6c8989362945e816a4c9d22f46a8a51624ac8c8d9334252749551aa53c9a93d23a64832ced5ec578d74dd77)
(br 181
(k 10 26 0x519ca0d346c20c6c8d34741a68d92b3041324a51b204a6847c692f4305253b4648e10e135465808e9463252924a8d92d3746c8d70bd37e728e10cd1923845891d3a43a4b31bf1bf4cc3b53734c3846c8d70708c96fce51cc6fc708d72ae23e9f9332ec384768a50e94ac5889ba6637e8f9961f8374768bf34cbd94b14e1da094a3e3651b374a311e1fc13934c9692b23a6e9361d23b4cb0dd1a64586e8d91c2398b30dd1c25da4e0c939446c46c6c9322cc53cd329a3845e85f9824946a9da32c266358d72b623a35d2b29e47c9f8e920c3847f0e11ac098a732614cb986ba668d841ac619c4746b85e9ba518748e10e949c518dd1ae47ca799617a3449f91f1aa4b4708e526c3947691f26629e6b8e11ba598668d91ae5cc728b329e47c6e8e11cc5bc2664d8cb0feab83fa36146958bf08b256a7876b0e6984e2e61d26b8b317e3948f8dd1c2a583643b4bf16625ca58bd0e68e8d706497e728e10ed266698709961f81aa938689da364728e11ae374270e156c46d572ce1ca384b19572b64fc3f23e53cbb69c0959061acb9b4e13841a7e12b20c70a4e61c8f9672ae4dc33835c768d969c8f937129324338e528c4846b86b89723a2fcd903f3948f8e11cc3b40f0139d23947693f2cc3a41f9870e923628c1fa7e56cb39570ed1ae9993723e5d83549393d23a4ac589371922348d9253a46b80f23e458ab8a6a6e2de0fc35a4e61cbf96701e69bae0e52f4668d31ae354938831b23844dc8d94b2665349f8c10cd24e35c6909393217e6294b25a35d1d04d4cb474549271ae40811e3587135cb10cb34c70845890ae616c5995b17e1ac3988318a384699aa17629c5988302fccd1ae948398d3106484d50bb19a52c6b8d347420c4789f9ae19a98a364c85a82a29f8a5a4e418b335c46cd32c42de4b8b31374fc698bf162658e1135296384c492708d2c4c903c2c42f46999656c13d4fcb396224e94892ab6364d71c23243f3a58f0669273b4242a589b1066a8c925a0bd24a76a7e3646b8dd022c23cbb1cc59a9616c5e8af39423a7494926a35c9293f55c24a4fc5f9552924f4e91da3546e9961d269872a9e24ead8538d11b214672811a55d5135c649d20dd3b49b0ed07f3a4d346c35c17a729ba36426c65851a367683247f0bf56c4b9d21b23a4a78e55bc1795bd5729e46c6c8d514a394648bd252698698d51b241a56131334a494b27a55cad92b1aa2a29091b06595e69869a7e196728d919235c394dd4cc08e9aa2c45ea4e1462e65d8c517a3b4cd0cd0c5234b908f324a789e8659da699d22e63b4698d51928d8d74dd77)
(br 187
(k 8 25 0x1cc46c96946374b99a22ec990a920c598bd125364ed14a1da668b11923546b86706711e55c5cd1b1aa20c648bd3941da1da0a152d7d504ac8bf2bc49d2924a474a791b1721aa11d204928505253b4ac92952c2f51b33412e365191da6b8b68a91ae1fc589272562ed3f08c95123c2524796f49c5254125655c3954f0bb4fcc93a41731da9694117e2945e91b49c668d51ae53c958d91ca374cb12112e39418a49c548a33a45e8bf92e56c4d8b32564d4528b1232668d919235c394dd4cc11b55c5f96f29a58c9992b3a40c14ad5735c4ac6ba9e294648bd11d3540d6769ba394d30ed0d71b22c46a82a499a3a464a08a79b22326b8568bf34c810be99a3546ba521b228217e8e99a24e6a86ba32314588959a6ac834d1d11b3345d859a522525c85c9625345e8d73b40b33145a8d92645c8244b32c46b8bd13f334cb0bca5a5944691929e649d21da2d87695e5ed37)
(br 199
(k 8 17 0x648d70c91a632cdd1aa36470835c668d32641ae988699354fc598c129a348598d70bd17e20ccb1a64d51d0658bf2328e8d31ae408b289495b464c91c223a3247084a9a61a66283648135c729620af5cc5f8831335ec5385b0d626ead823c64a4e3148c8732ec699aa1323843954d17a4c5653122cca68988971662351d1c21a65899619a3854b08f27e8d82e8d935c264264690994748c8b114f2aa6983f8a72b617a6c9ae0ada3a5d9aa3855902653726649ccb0bd35c8e82455b2666a86ba363853515b0bb53c53c5388f0852d4928e14a49f9920786b8c58bd29617a9a91d22c35d5b23611a648668911925d86b99638412e47898a6646c8e9571c234c11e4591b17652c648cb49c46c8e8d31963f8408af35c296479371ae2f86b91d19638469a7e2fcb10fce9)
(k 10 30 0x3369c89108da52569250418a325225269a361a660851a4a09b266348d324aa68459664c88d89b0f22444c91d1a21826988e9b25347504ca5234c598c129a40826c6906934cbd3b4658d519238428c649ca1c235417a34ced0ed47434c6094d2349c8d516632472b0617e594698bd192518cb19f19214619a999730e6768e112119a3a4988334e91aa1cd290e94948d8748e54741d266946146394648d54648f8d91c215e4ccb18b323e698478a717e2bcc396731664cbd96f14646c8f93332db30ed26c19a1a66a8cb18a3648f8e16cc97027e55c8b2de2bce923258c6586b0c915e4642d86b1da538a31b22fc708b19a6d9a4e72c1d2658d92321211461fc732322d49393708d46c659da0c91cc659ca2323348b0cd1da19a6a8d919647cb30ed26c24e7489b2ae2e68d91f34d830e519235470b36df87e08f8698b3474465352646885c8b34a446c6c8ea312234c108e93225460902272594518c12f425269ac21a6252464698d22cc3a941534929da354a58c90c9394708cb0e51634ac698cb16317e52c659731a65189590626c2b67491e1a63f95718716f58c698831666ac5fd8b0e92dea58988c11aebd86baae2fe4d8b19962dead86b91e998bf845aae8d870a3e17e46c34cd753c0d719a3254b1061fc8d9d20d71cc8f95e3b4708cb1ba34c5f8479662de35c628d323e2fc6e8e122cad89b49c3a43a4cd1ca55c5c5871c23745eccf91b14e26cc598710653c938a308f0fe26c2d88358ccb0d523a458d34fc17e3346987f3a46c94f1ba3845fca792732c1592e11b2c6236a78fe0fec397f0708fe28c59a961971fc459bf3562c48d8d34fc49ca78b194f0fe9597b0ed4fc658d61361ca9f97f1460ed3648da9e1b259859a4e22d5b14f0ed1ca26d6327e32cc99571ae34ca70598830fe25d2b16324e71c5e9654fd6f0d316635465a3e2f62f65bc6b91f0cea585bc734ac32c25c831acc382b0d91ae3946594614f20cc391f0ce32d1b0e11aa35c8b0af23e5ccd30c92cd3372c0d92c6cb83655952c5049588ea9e35d331970d952d7d0d94d48d85999656c35ca70b1324e905647c708b784da7e72b6604b4dd28d1b1662f4658c919a35458c8d957364c98d713f2de7294b116cd8708ed26c708a89ae11b3b4d30b66fc5384d96667c34caf1331fc3987491652c6588f55cc98bdade2e63647096f1ae95823aaba3652c5f8e11964ad870dd1060dc5987330e4ad5b11923a22c598d71a63842cc4d4432ae5bc958958d74cce949c55c458aba4e5ec5692b1365fc46c41ab623ca596f1968f8748ed2563854f0cd0bf19a768659ba1ca4d88b1a69fb061389593f2ae364708518b3394b18768e532c698ad8a32c65cc359b327e32c3f8d346c23a588e13965ecb795b2c65ccd995714e19c3b87f00e668916768669461dc8f8c91aa29cb98d719626c7088e3966988f12e9986b8e152c17e728e166c5341da238d33443b4c127232c6a8d72b63645f89706e16ca58659cac18136ab8af0b61cc9596327e56ca58970fe32cdd1161da6c8e149c3f69c0e91aa1d2335210ed4948e826c939da8c95723e32c6c99b0b939470b7e1f81c2b794d0bfac61d2a58bf1c2294a6a4e46c6e86a8cd1ca62c8c8669da3846ea7e1da384a5b0e138748749aa3846b99b30e49d5b2ce1d25bc708d711e2fcc399b55c8f87713f1da3848d91f2c656cab9270d61f94f69cbb)))))))
(br 93
(k 10 37 0x266355732f62cc5199f13662cc993323e1d23547291923a62d3f0ce1923849991d58c375872ae0bead8d711c1d29997e1d2122588e125c324768cb1c235d4b02c4e91c2a595b2c61ba1baa588e0913a4668a51c24b87097e26c6b80610d8f06a84a5273245f86499a1124c49f8972f4709d23943a4c38e51da2fc4c9731c235c730e90a49d26a85f9ca494908d91da3846b8061d2384670c914b3546b9871da3faee69c2662ce384bf92e46cd584bab655c3398713325ab182e5632ce56ca08671661cc99ae614d1c2c59ab2f65fccf95728226cb99632fc8f9930649d23854b086c79a70e927e3b47089f9ca23a23a908a71b232cad8ed17e38527256bb85bd631634fc3f86b09e19cc39570669d23853316346c384bf17756cc991f25608ea5a2f4d51c247d4b00dcb01c20be648533a451a961165f864b0e13c6b84363c46c99870a96296458a732616a1b9631ae4aca18b30708ee5182b30e13c218bf5dc3a47092e26c5dca58bf1cc1babb8ce30e3846b82b1361cc7f34e72c1b07487f16623c4d8a739647c384768a749c5184363cd397716c08135449cc919a2f470b7e0c91dc459432c655cad8a713623c3587f0ce1923740b0b30fe26c478a32361aa4746b8e51469f98b2f658c8f858a6655c5cd5b0dd52ccf88e2c63847297e0e93544d83b1ae364458e125c3743a43b52711e32d4b2ae58cc595b27e47c5b32610d8f34e1921aa08e6491e1629f8e11ba2ce32c6c8d71c24b95725650c3244b8d91ae3b47f1212b655c959271c25f9930b6bb81f06a8c919adf849dbf1bf334b18a51ae385330b91aa3846e89b1ae10d8f34e1d232c3a4668a53546c8e51da3844d8d70dd1c2398670d51923646b8ed1fc2daee018df87712e37e939631ae13c49c8f92b2862cc538b6162384648dd1432cc14e3b96328c6b82b09e16c21b1e37e3389b1871c23f87334e0bd0a61fca183c8ee22c5fa4e0ac3a447a6626c518b30bd2863982f4e925c219572364fc9585b5dc0f836d9824e5e8cd09099a6a8252648cb49c458bf2824ccb115b4745c9d23446c8e51ae3859b11d0e93344a48e8c9162264a091b35495919196364688ed1ae39427b0617e374528e10cb1da3946b92b23e5e8675ac122748244e93544c8a51ae3b4708e50e6af84fc4b8a313f236474b13a47087f54c2f43488117e4644881c527232648e11ba22d470bb97e32c6a8b329e1cc4c49f825c9d49c32d7709d3b48f08e927354328791491aa5a83ca322848d89b9b2071131314990e66692213206599a4c93525ca697206d23c6689d09a25a2d92108f4644b469073284c913111d24232c3989396a6687f2f47083a45bcb196749cab91d1a247c4753323235c708e566cd99a702049123a3248c91f2366a8cb0e911e6c9b31a23946b8ed086c789a84fce94a46688c9b24746592b1a23b4728d734e13d830b91c235c538b319c324688d71c23f87493f19a27e658d91da344708e51ae4ad770489d23846b9632ae4ac8f8675ac3a42c470a9624ec184f2362fc14d573261963853f0ce1c23f870ae629c6b893ac626c11e2f86728c384b323e4ac385330e6af832c5e9d2385530659d219a394c91c235d470fc33)
(br 31
(br 75
(k 6 17 0x5896628cd718a47c45894823ce951c8e8539ae64823ce94842527499a0cd22c959aa34422c3a4d52362f48f9a60b93a4d913632c1d8e1)
(br 163
(k 8 23 0x46cd719a3648c87323a0be728d11c20cd4843751923a76824e359da6994647c35c4848c9da12535cb1050a522c4539921128d8e114d34c8f0728d11a62c458c6e9da5191f0a33241ac731c233823cd923634c4c8e514a0e6768e10ed29c530729463842665e9271c22c4398ed34c34ca723e5f8262698cd3a48e816a335293a4588d723a648d11b21ac728ed2bc3643b4d3132294648ad94e394708fe0b518a4ac6b92d3a46c8649ca1a6768991c21ccb3049ced27a6991924a50c8d8c91c24d83b4d311d3947091605884695e749730af3b44c4d73362fd2726e3346c91f2363447289914a384cb)
(br 169
(k 8 25 0x19a1aa598d906e9ae5187f0968d61ba1ba264589192862328f92d234594a517a358470be2bc2d88f0ce344a346c28cd90fe7688c9163843a49491923a7287685788d8af3b42bcd50750d52348d91e74876a3e1da4c8a50ed2f4708e534c0d69b8709374cc8f8bf08f2bc5987f146394cb0688d313111b4753d0b952ca488da32232958c124a7689595a35c6a94327e3849b08d8579a6768cb1aa22c22428c5f08d08d34c659da0d35bc9995e0d632c46cd329c4fc2e4cb2f41a6464479624a4669162a2266a592b1da1ccd53a42627683aa3a3543b49115a4d852ced1fd27)
(br 175
(k 9 35 0x748e11ae64cd198b0760ccd9a9610cb99372b60d71c23583b19716c3847724e5bc35d5b2e60cc2196314e9591f2860cd3a49b8bf2b64acd98ed1ca47c7091615b28c3715b17c939bb0e970cc58af1ac959b32f63948f8a70861fca197332658c19a3616a3744dcbd25646c588a51c2236518a61464d835c2b14a26c1d8433661ae384528331ac2987f1161ca3851b4cc1322c43b85346cad8e113623c2f85b0468e11ae518d514a2bc198d629c3f8729160d8458e172c6cc728e60ed0bd2de4ac9991e2a4275270912c46b8998e12bc22c773a415e588d51c235ca191b1b23f8bf23e099a4e35ce929c6cc7313628c729961da1461820be8d9621da9885895e35c6a85893d2e6364998a32362bd273a45e8e1132266528e534c2c46a8e11ba1b33b46a8e10cc6cc72a3e17e4d8d73961cc9996609e8cd17c579d236419a7499628c708599ae25635cd30d5166264658a51ae3840306a9d23644acd314a394708360d53a4708d317a3589b0928e91c2518519ae47c384af11f14c4cc8f0b31d25385b0d51623847f12b34c358709161ca2bc6b99626c3306585d17a1a4469350669169e9d2256354948d734c8f874a663644d95b1c2938708e6cd80ea2b4d32c61311a68d8ad4748c8d71667693919635403591a769a622ca594327e4648e8cb1433346a8d73a432ce513102ca8ca364a4ed01151b3b51d27232c599ba334688d51ae958748d71a693b0606c9da2520d93b51d46cdd0b11da658d11c21967284cced1ca2568d9a60d31da2f45f4dc4ac4accb1664dc4d8d335c2662f46993d3a48d8cd13d35c948d123e3644d8a52b6385270e11cd6b)
(br 181
(k 8 20 0x46a3611a358b33b45e92d0fe192728e10d708d9463945f8b52c45e8e104dc9397723d290d20ee5886b324e90669272b25043f9d224e9a8bf18a47c6886ea3a4941666e9da4581dced4cc74aae35ca192b0ce13c8d8af08b2fc49c1dc348bd3b4a30ab9169b82cd3324a3a44c92b2364dc6b87495e3f84691e69811a7691d192948c12922b40bd4f4ed2e2524d308d9da9294325a3849b1272e434c9115e1fc478a706d0b6988bf2c44ac668d72f4244349122cc6e89914a3848f89b32c49c3249f8d71ca47435cd32c424a649462ae5f81b51d24249ca885f26219a4493318a364bd1ba26c4c8b314a38473)
(br 187
(k 10 29 0x11d62c3948e8cd52c2bd2b1ba08c70835c7088119211e58a6e2bc23c49c668e51c256c8b09595e01937316238648fe5cc73039a660ac9b84f0be19c5797b2ae2ae23c9ba560e63b9272fc4747089395e3741194e0b11ac1d8768c91aa02c7f11e1aa334709161cc999660d50762564848c8bd1c24583597e29c2c47096611e649d2298668d91c235c728668ed1b238472b960d61ae3854b0860ec298748e122cbdb6650ca30b60e91c235c5308b29c158458ce17c49c748ee10c518339b307624a28c749169584592b08f1c2a58bf08b2bcbd8d6116304939392962bc518b61b2394b99cb0b66cc7f12719a364708e53661fc6b8af1cc330708ee1ac5783b2662563f81aa162468bd1ac8f1661fc7312b2ae3b45983991e50c9b94b24e5f89b94e16c1ac35c70a960ccbd8430a650c2d94630e52c5f8a319a344769160d8ad9372ae5ec3985b16617e9588b11e0a33a46b8e511e9980eca30fe29c17e99937256458b30e610c1585b00c0812fc3f94e5ec398b30b617e9588b11ee593525208f2864cce92c64d45f95b49c4acaf028d3756c2f9570e62cc5785b0af4ac4589591e286bd88c92b26a2a46b8b311e9992908f49cc99cb06c4ac4ad3712b56c17e538af11e9985b01ad3324ead92b12b55cb78360a4a663595724e22d6332623abdb660b11c274870a8664cb197b366199a608b14b069a7e27e359311b408e578fe0fe449621624786697a162598e13a45f8a30e911a2f46c8a51aa35c9593f1c2538e532c49c9b03b0e11ae3392703b1dc2989f8dd11e4586b8e11aa27e648b514a0e1192294a3326d99431ac49c6e8672342383b0ee1e4508c91ae518430a34dca185300c3f85194e266384468dd2864dcaf03595b2664dc9f8af0ce29c4588f1ae519430a60d85888c9923846e856d6707f4dcab92b72c3846e823aae4fc959933960d89b81fd374b40d8a11b21dc3397b11e56cab92b0c91ba29d3f6cca19332cc0ee4594324e4dc1c2458a50be3586b8dd1fc3a4af0b36cc3746b9372e652ca19b324e5186611628c5b0a711e6981999606652ce598726d1b0d514e0d72047089f8e13246e83391b0cca30a3072992354588d60764793306b06cb30e919a3848b0d5236364b795b1c23b83246c8e51aa5986b8b3256698fe0cd192749371b22cc6b8a31c2298728729662d89b8e532c4d86e874996364688e11ae1d2698e61923340acd91a23542cce50b619a4589b196a58668474d552c9591b1920579d24dd512ca5bc9591b19a354cb17e16c518d31a23644d95b1c293b3611e52cad8bf0729461ba5387611e2984dc5f8761ba8d8a74ac3f8430a30ac0acb308f19a4746e8599da4588d85187622c9382b2c65ec9b9a61ba236589330ed36428ca50769ba5e84a4e93246885f8a715e6a83a4a335c3b4589665ec6b08d9da3649b0e516c364768e532d83)
(k 10 33 0x3b4a3232474e58e1033394394768e12cc316384c98d50ccb19a60bd394648e166c65826c698b3146146236528ad5942528d8d323434c8da3a768c91aa4e46585e9cac180fe13f52c6491e0dc5b14b2fc4d9a33265ccc58768d91ca5cd5b06b8bf16c4d97300c8f8e60e119249c5b23c23a9b8e11daa58adb461dac591f28664cb986717e3997b14e2bc6b14b26e3b45f8cd1c22967289b23e458430768cd22c2189b4cc26c2d4648b10ee2a45291f09e2bc6b0fe2fc4784346c3346c89b9193944fc6c9ae26c3983b86b1ba17e6b86711e1cc4d80619a3846c8479ca1cdb326647cb30998d6294648bd0fe2c4948d90b635c938534d50fe4d5372f626c8d8e114d3b48f8e534c0bd22c8d17e0b92f54d15e29c34893826ed6a4ea696204d24489166594708dd1366586b9732c656c728cb1a65ec1aeab9370c916255cb197b14a59c6b46c3748d9371961d23854b14b5ec6bd7314a939930d71c234c53a7e0dd3b44c8a519232c6c8e11ca64d330a58cb8b1a668d9d232c3855b0b135c030b79d258cab8e50459d2998ab97334c4d8ab96746c6588dab64fdcb0d72e656c728cb1a61371ad1b11b5ecb1846c6b1ba5bd270d71c234c53a7e1a655ca593f2ce32cada6629658c4d8cb2f66acb78a72b61bb0ecd186b2b632d3303e019936cc8f9430865185ecb991610cd19930a758c3353307291664c6b963076d586b0a708c9d2458d91daa58a5b661d25186e88b2661fc358a596326e72cd991f2865984597e1d257a3609aae62fce926e16ca59b30e936428cd727ec5845899af65cc9b8d91ae16c3f86491e47c519b31ca10c5f8e60d511a264648a517a47c8b0ed46cd304588f17a3346c8a51aa28d271da3946b9b332c4cca193f24e4d86611e35c2f8af17e4dc8f933052d271ca5797f1ae61cc994313f23c8f93717e3988d8ee1d20fe23cd73962bc6b13729c33846c3b4d7192748e11ca50ca30e926e47c768bf166458430b31163165f97b08b61c22c6ea961463946b91f26e64ce59b30862fc730cc374b184dc76ab646d4d0c15ec528b32866989393614e22c9b91b3260cd22c529871c2a1845a6608c698430a62fc598a305b0a622c518b31a664c8d937266578a58ed27e264b78bd0cce5822c478a32fe938d308914e9b98723e24e3756f066d98d7136658360361ca34c1a6359d228c35d372ce26e3945b56cbd8668e52e63848b13627e6580d6bf98b30e5cd3f0e155c3a5330a3166728479a632d1b0649d21164dce51a626c658661ca8f8668d32363446c91f1c2a186a8d3074a4a504518d32f6334b291f2363446a99635c6c89b1c29387487499a3944d85e9963443a4d923e4cd4b66c5cc5185348b34cad83940eced2824dc589461fc3348b05623d1b08b1a6398699330565ecb30ed52c0dd28ca68d33b4478af0ed17e6b86e97a1da59828ced294648749aa13cc997b1ac0a335c6a8c93a434cb33162d81228d9da2b46a8c91ae4e4a193f26c4dc998b11aa65b06c789f91b29629c4589899656c35c4fccb0cb3b4504768658d34fc35c59c2bd2712729ccb53435d71252368768769aead829c34c8b17e4a46d2362e9621a61025188b26a6084586699635c6097a11a1627691b0fa3348909f9ae2fc668af2cc52c2452b24e2662bcd31da1dc1cc7f14e2963668e92906990299898ae6266c78669da4584696635cd51c224a4d44b45897b23649c9595706691646c9595e9495b1414fcc96fc3b4708649ca192384330b30998033b4d30699161da4d8a31662946591a3246a85b06652c2f4e560da7)))))))
(k 10 23 0x1ac7089a9aa32432e3548912e28c5789d13294832c8f27e5885988f11628c5798aab94f25649c9f87093a3145894b2360c90be5992b0672fc6b8b60ec53c9f99617a384589571ad830d73642561d80e69391e4fc5f8b31ac5784c84c8af1b2398970d62d82c44495e3049f86b08e25c1aa5891e274628d322d6f0458d5564708ac97a0d53144b8d94d44648e8d312e58823c8b15e46c95ad635c2242bd311ae53c34d3f1c265835c8316a34c23c9713d3302d48b49c9591b0d63847f0458c91634cc1dade53cab8d71965381a6588939ae3588b11911914eb98bf26e33422cd30b620c6b9aa0af14234c4b93710635c35c8f22c3f8a726439416ca793f4d4a18b133662c479273241626b84799234c3247f2668d84c4990d624e5342c48927e25d331da1332e4bd32c5bc4a4c90fe1271fc23cc915e17a4646691d27a4485e94e31449c539da1ca5891605d35cb38bf29e2cc698b11923b451a360769a645a6615e0938aa4496217e988ed0d72f411e9993f1da4b8234a71ae5999607b1e0478d61cccd15e5bc9588b0548d6698328d932c34c7f14e4646b89f8334971741748926211218a9f9020fe22ced08b52c598518d70c51da6988b1668d83644325649c3345a93f15236462a6619a2d4508af5bc5986294e1ca3148932c9904310209734c1b2409ae3597b0519a68d86ba9607694f0fe3487315e698e5296ac829cd311d2ae49c9712d224599252964fc728ba1ae1d81120b53b462ade4c43ba4e5786b08923c5984494e6581dcd30892bc7291b0fe459620a88d920d1b0e627e9294d07649c9091d11922c13325cb932c2ba6594f0a63b43999a5e8e103594e0e23845892711a24e5443b0d647892a7e64aee2964942bd2119a2cc8c8d714e0d935c9091915e16c4c4cd0970714c4d30d92cc4642ccb51422fc4fccd12e29c2d4d70ed224cb26405a9969294527a2ba8c8b914b3b5270d323217c5a89124a9591b1b224e182959312724fc9681cd4b1a6928a5ad62fc20c49c390b52348c8a30c134c20c8146c2d4cb35c7296213219a4492523616a504b112720c4fc9d14e648e151c2668e9252624dc8c92b0cd46c6c8cb14e14e2bc22ccb0478b614ccd1060be196988a712e488579312cc9906289392e658ed182534b90b51a6364d70a714d1828e88b29646451c52c3fa4e1b28c91d35c20c458a715109e5bc5a86d49c35d330b34fc1a64891265851c99a4e28c3f88b2bc494988699da2d47292d2328d9621b226a9089ea3a3b48c8cd1ae6a8e105f99612e668a315e1fc7082748b11a2c46c9ae5e84589588d9da22cd32322bc2cccd11d091354668d624e0d65889e94e364d70b108d19a628e513d2f42e4ed1ae658e12055f))))))))))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi hr hb hs h3 h16
  have h1 : 100 ≤ p := hlo
  have h2 : p ≤ 100 := hhi
  have hc : p = 99 + 1 := by omega
  rcases hc with rfl
  · exact one_case (by decide) closed99 (redAt hr) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1.result
