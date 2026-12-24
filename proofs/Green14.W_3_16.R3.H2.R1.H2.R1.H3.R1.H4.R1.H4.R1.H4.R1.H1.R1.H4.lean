import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4`: the innermost unequal reflection pair
is p in [33, 41]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4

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
    ClosedState 33 238 (Nat.shiftLeft 1 32, Nat.shiftLeft 1 205) ∧
    ClosedState 34 238 (Nat.shiftLeft 1 33, Nat.shiftLeft 1 204) ∧
    ClosedState 35 238 (Nat.shiftLeft 1 34, Nat.shiftLeft 1 203) ∧
    ClosedState 36 238 (Nat.shiftLeft 1 35, Nat.shiftLeft 1 202) ∧
    ClosedState 37 238 (Nat.shiftLeft 1 36, Nat.shiftLeft 1 201) ∧
    ClosedState 38 238 (Nat.shiftLeft 1 37, Nat.shiftLeft 1 200) ∧
    ClosedState 39 238 (Nat.shiftLeft 1 38, Nat.shiftLeft 1 199) ∧
    ClosedState 40 238 (Nat.shiftLeft 1 39, Nat.shiftLeft 1 198) ∧
    ClosedState 41 238 (Nat.shiftLeft 1 40, Nat.shiftLeft 1 197) :=
  ⟨(br 118
(br 114
(k 7 22 0x608c912215e1ac4c9a22e4548ab1861925e8548af1722f49b0d52fc284cf0731863046a8c515a2bccb182508c31a223c304d50731a24d8618fe142538609c219630c9d0af2a4638bf13e1c2568b120c30c2c4d11962b4678c11322ac850ab162384578c919e2a4668c71862e4890a10cf2ac6489911e254708ad16a21c528b913e29c5e9b21021b24e88f17231c678b10b12ac5d8d515a304a308919e1526189f1322f45c8c919a2b4b3)
(k 10 31 0x21c38cb50e32e46b8951860ce3744e8af04a35ca90a32c42c4d50a91723746a8b11365f87388717211c318659322b46b9a216a1666b8c30e62bc538a91462b4678b73a42d46e8c31522c47487497217e658de1ae3a4688dd2ec7098e1e4478c51423241726d8e90aa1ec4f8cf17628c538c70e214a28c5785393e31c31c8739c5e8678cb1d236c5396a1ce32cb10a12cc39cb70a715e2cc5d9920e716e5188d17a2d42c8b115a0de748c91a26e83889f14a33c314cb0f616a518b116e3241ccbd166708598911b6324678b1354c11865085995e234708d10af36c2dc730e21dc4c83987b3a40e65b92609d1142f8931c2518314e914639c388b1204182508951a2314288b32ec29c5b8e712636c408d50931e4398c31b42845785b91a1e44f94a0ce28c5b8a526c24c6488d0932ec618d50a72843a4b318a2e44f0d50b30ae3144f8793a4384a30b9264688b11923f8738af0b61945e89b1c2638338b31861e45b8db0ee16639cc10b331430465079324304e108f10231c529760f23044c8c714624c5f1bc2847487913a1a43b8d117213a498749761265b8c52fc2646a8e91c22ec6d96a0f66b8e333416a214318a30b6244438a118a142234dd1b632c588d114e33c0fe418bb29432c5186b1ba3145d87116221ce706116a2144c9aa608c31ae2044a89b2ac1ae2545a8bb04f24c4589f2b46286b0a221c204568c50fe38c6e89b28c3345694e10a5f8244ad2f42b4c715612638c2985d12a2f4648a12c4368438ab0bb39c4f8dd09f2f4668c70b528c5885091a156284538ad1624298216639c438ab13e142608a71c628c1661590a1fc2b4930e32fc39c508b50fe36c5d8ab1261c48f0f217a638608ad17a284389ba4c839c268650fa21c3f8830be31c5987b136244a310a3146e95e1563043f8369ce31c5a86709f2f42d48f0bd162498588b526c578bf0c52842d4558f26582488908918e2c44f8a30e25a84495a2144386399e2443d8ab0af31423ccd0a13045d9d2698568b309f2e4738678b91ce4886991e1ba5486a8ad1724a8738dd2c42cc588e71bc31ca51a21a63747397617634c5b8d114631c6e9361ce3b8678b316e31c53887152274528b92f4658748c10bd34c2dccb0ee1745189507333c588bb1ce558284558bb102698dd1361366585d94a1743b8b117a3545c8e71525a82cc5090e13a5389511224c34c9b0b31743b8b50b7182558811621825d9921462b45b8a70fe39c398399560fa4e8678b721c22c6909d1b4448810a135439cb51a632c3545a8a926c2ac4c8a12c42744488b10e5c97e1921924a87515a294438b90cf2845e8b514e2c4e10d10671bc3c8c71ce26424ca10e22d44789f16229c5d8e1334d90b919636430cd51b63a44d8750d524c3a4458a12ac3545c95e2ec19c438559aa4885c8289426482895218e5e82545117a5686396e1323545c88b0a22fc2f45c95e0f2548618fa24c418b715a718c50b714230c214bf0bd1cc698618b733430c6d9521862fc930d920c6b8bb0c33242c46a98a3a46d0cb1262e4588ad1b61425d8cd1ae3147494a19a36c5687318e314578d70c52ec6585691a1aa518658c61465c8e92cc28432c509b20ce588d31661a6408a91aa1a6468498a1334348c90c935c2cc6998a15634cdb0d918a578658db27428c719723a4890950bd2444e8d91aa136548490c31c43f88b0d52c4658531763145c8bf0b929442830cc91562ec628d711434cdb0911522dc6d8b90de38c518d73342e48d0c90d7224528bb16e36c718cb146498334b91b2638e91ecdf))
(br 116
(k 10 32 0x658659626e8ab15a2fc6a8db19213e3545f8ee1ba2cc568db2ec29c36c8b14a25c508b517e324bd0408dd2bc5e88b1722d4c504297212e5b85c91a2c4438c333c2842f4cf11a2144f8a7116314568c916a689d617a2fc3f8451ba36c338a31762dc6185d9aa19e4986d8dd2d4628e31ae184738e115e5485e89f0a11922f4e70af36c5f8c50751d630c718b318a1945d9a218a3b85c87395a2fc3e8c514a1725a8790b530c649c20a734427c7f11236c598598aa13e4e86d91a17a3b8b917e2c4d70711522f46b8e308b2c43186b95e14a618c933c2146b8b31723845a85998632424c6b91a14e5f83a8af314dd3044c87386d8e72b46b84589927436c7186b1d635ca90e328c39c2c47f1522982048d1822c4b30e70fe2a45192e1322b4c908b11a11a378be13a5b8234519ce6184689932c2b4a70609ae2c4738db10e32424c990e72741fc4e99613c30c648b110e27c2b8a712639c6d89d2bc274b71525a85a84696613e658af1722fc518db1d66284e8b519239c1284f0fa5d8498b311a30c539a10a2142358db0f62ec4b85f0912fcd51c263826cbd15611e658bf1461ec548e304f982688609721762243c8d120432c1acd11c6338498d12cc6e8598cb0e72bc5f8a51462e47598a1321aa25ca915a2845c8430ea1b47189f0d219c5999e0f233c548d10ba2ec1dcc52dc27c5f87918a2bc2bcbb1ce354648e31fc19c234af0e23145d8b50fa2b44886b12e384c70bb16e0be10a4c97a17e638328c71ac608578cb182628659ba132314a50c515e3f8468a52cc284659a216e738529aa15e284638d51ce374a90ad1a27093a6683acd10448608be538d11865a897132182558498ca1ce5c8db08d2042d439c46982204304d111e1ec5c89b1b63a8738fe10a1865787d2c426c5f8e733c5d84f85096229c26c4595214e34863932384558589a22ecad0bb1a22d4cd0851861ec5c87f1362bc5886b1b62fcc50b51622ec6d87b1521b64c8438a9314708cd354d309f1661dc2cc7910a204488c707d166284d50b51aa2e8730f628c2dc758a11622cc8b15639c30c558d316a344328e73141b65a93618a354528e72643142e97216635c7386996a0da528629562c45c8551461e84588f2a414a6b8e718a1945d9820d72dc6587598a354698d11ce4e85d8b3142214608ab1222245888f18e39c538d12b417c758c515a1246d8750d72dc1745594a1b65c8479761b66a97a0811322f45296e2ec508b31aa39c284c71522d4cd0a5079314d18470aa2d41e86593a1024d8a91461d44b8b9126284438c119a2b4dd364bf182294388d118a30c4f87b10e1744c85095a2745d85f936132588678bb22c2fcb90ad2a45985915617e1ba558cf1363ac374b31021d6688638eb29c2ac638eb21c31c669161ba344bb0eb16615c3e8bf176264448c730c13e618c538c8516a23c334648d515638c4d8bb1862a4234ad09b314478418c31324085988b1d626ca716a5785089914e2ac5f96e14e14a668b50cf23c3c8649561362dc7587119e264598bf274204618bf15633c9118e192294bb32c2cc668ab16e2ec438cf1ba294588bf0eb354568d11462e46092e1d62fc658dd16e27426c448af0c61dc5892e23c6085b8af3342bc5d99217e2ecd50c52e4bd0ab0b330c6e85b96a1ec448871062b42f4c11622e4508d5364e5)
(br 114
(k 10 35 0x2bc33c6892e2f46a8cd18a31c6e8b52643448709a2183346d88635c6e8f618e4486a8d719629c5a9820cb17a39c344d7122354448b514e2183128436cab0db1a20864d9620df19621c478d71623545e89f1ce2d45d8862ac771d61424e86d08a1aa26c6d8bd16235c759721563acbf0bb0ad2f44289f18231c628cb0bb13e374a11d62fc2845c85c96e36c2fcdd0773143746293e35c758d611a1be4389f1ba2fc7591615a1ae508bf16e2a46e8eb1ec2dc5f8af2c42fc26cc514a2bc5b8a916a1be458b11d6559c61c61426a8659b633c2d4d707937c5f8670c11c41e4bd11e16e6282d462996304679121b6304e70d534435c6d9620db32c8b0e31ce0f26d8d71a22946a8738d51823347b2643546093e1622ec4d0e317a284738d11ae2fca90d518e3046b8d11ce2746d9723ac630b91ce3146e84c9ae2ac5f86e942162688a70a10c51426f85f0f61e45c8a926c2b4264cd18a2f4508d10ad33c35cbb15e2fccb0d71be2dc2fcdd0bd2a44b8cb182314e31d63986786a85c96e26cd11821ce6f8344b7374638478e736c36c6f8c10ae21c508ab1ba6b833c6b96a1ce528d51a216e33ca10ad1ae3f8689be15a6386895e2fccb0d70d126ca907f15e1be35cb918e2dc608bf16a2c46e9c63ac830628678e72d45f8af17a658bb0cb38c29cc110620418c6e9be17e6a829ce321c38c2fcab1ba3d8628e72645885797227c2c4228e21c6548579a231c759921ce32c6886397211e4f87b0b13042a45f12a1722c4a10d114a4b85896e1a22c46d8cb26c2dc5094e14a2bce30c714a2a44e8b92fc2c4214bf19e27cdd0af1962944a8bb1ba2a429cbf1561a4438e318a1a2314b90af06f284df3246a8eb28c19e6e8bf13a1be6b8518d22542f49706121c37c8f1561fc638a70ad334648648bd1b66585e8c91b62c45c8df1526086b8cb19e36c6f89b16213637cb914e2a46093209928c568c127c39c28c638d614a6589d1362b46e8cd17635c609a23acb303297a0bd38ca91921c64186f0e313a4381595e18a538cf0bd2d42445a94a1325d8598a913a1d45289b2e42f45f0cb3446389f0e71be3146d8a71961ce6385f99e1ce559461c6244348b310a3243a8cf13e1f4cd0e3152344668c71ce2d4b708d13a27c248cf1ae1e43e82ecc9264398bd12236c548b518e2e46691217a35c3e87f09a20c2e85f12a3342948d1762dc518b5156324254659ce0fe5c8cf1be608eb30c3546d84e8b52dc588dd1421962846e94616e32c3b8c51b65386d8c52ac38cb306594e64821cb51ba3545699e15217a284678cb1c620c6096e374354a311e1aa3f8459560712dc508cf192378488dd29c28c5598a2ccbf09b1460b93145f0cb2ac17c7b0de1f4274cf166304324950d727c6d86096a18232ca517a618e73641be5c86c8b32f46b8d50b91ae3545a9061be6086f8e71ec36c36ca731426c26cd51b62ac458991065b84c86333437cc905f12e22c28c7b0e639c468c50c5324448458a12ac314558ee1523142e8b92c45997e1023045585193a2344f8891662f4578b530c26c738628b92bc5189f0d72043b8b50ad2f42f4630ad27435ca515615e5984097e166649763ace1)
(br 112
(k 10 30 0x17a2fc5b8a10ab2b4284b913617a32c4b9062642fc6d9661b6344a30d12c40e65388711a1444b8a112626c4188113a2cc6d8d10b933c6b9166f84e8cf1b627c418790b21f44a8b33242845b8dd0b332c3749304b93e254428dd16e5e8599920852844989733c2f4c30bd15a1f45886110a1fcd534c142374b31723241724a8c912e34c7197a192528658dd2142f4698c92fc2fc5c8b133c28cc33ac2846486992622c1a46108b2e4284bf16236c34c6e83c9be20c518d521434c6f8d5274284499a212634c9f0eb29429c5f89313a2c4528dd13e38c6d97a13a1be678dd1a23b8718bf1923f86f9ce1cc6b9520cf14e344ad0db0ee29c658bd37c528679ae1fc5886894612e6e86797219633ceb0df1a619e34cd121c3ac6f8b91523446b8bd1c61fc791861727395e1a62dc6a8a715e21cd38c913a2ac2f8dd0c225c5c8a50bd13a22c5f9d61d61266a8a51326f86f8a91fc738db2d41326987907230c3e8bf14615e6f8529961be3444e9260ca6484996e19e4f8e30d32d42dc37cd119625c578e31865e8678cb1862fc6889d1c635c5a8ee1ae33c3f8a90e22bc5286fb921dc2f86712e2f46587914630c7189d2141665f9ce374bb0509462cc678691ce2f4268810ca2c4578b50b722c4e8d717615e28cad19227c5f8d11b632c4c98a19635c2c4bf106114648af0f21ce3742ac7713e5d85d8fa152528588f612a3885d97230c2ec6187b1721e44789f09f3545f96613e5a8738bf1762e4b707b1962d45c8a31661ce5f8eb16e6285f83f926214698af1762942dc8315218c5686291a18a278b30b730c6a9c61ce25c5d8dd12615e3544b96627425ccb2f432c5b8b90e61ec254710731bc264a50e31322a44309530c22c630bf24c1ecc91a6354cf1be608499962a4a70ab27433c970a91421785f902152518c311a19e5683b85492a4d8508da1ba1963390a15624c284cf08913a4284e9aa2044b0a33462c84a8a929425cb50cf1863a85695e19e3742acbf2ec2a45b8c315e24c4e8fe136588578a51ba37cd105b9962fc5a8bb1a21946184095e6285b8ad152196578c50be15e5285289d1a6518c336c30c6d8af0ee2c4758bf16a204568bb18247824c670f23042283b93a2943a85a92e1125b8b11b62ec578d11365e8e333432c30cb31922e4498b10ae2f42f4870d517c144771162945385c8cb1661dc4c8931423244d8b137c2b46f98212e324a30ad2d438c4e8c31a62645488114215a678cb14a2d4538db1464f84584d0ad32c5a8c31923f83a97615a1d64e8370da22c5087d16a134648430aa1e46098a0f617a3ac7195636c4e8c518624c6a87510233c5d99a13e32c5d89711629c4389b1be24c509ae39cd9)
(br 110
(k 9 32 0xbf0e72a45b8bd18633c4c8a71723145593a13a588d70762542a86b9262442b85b0f629c378284b1196254388c709a1cc6b8c90c72b4284718c91aa1bc5488e196738ce19630c7938c618a90a624c268850e620c3b8d708a234248711922e8648e321c32c8917212635c5696606d196638b1126254718cf15229c4b85d1aa51839cb11962e432ca10b1136438d722cdf0a11722dc6889517a18a4f8d50c51662fc2c8d71a25484995a30c6d9a617233c4b8c913e24c6d89118e1c633c558db1866986a8c21926286288b0c22a44189113e36c328932c45e95e0d516e2ac3089713629c5c8ad38c268d10e221c4f89d1ce18619e518a71aa14e5585d16e21c568e737c114718db0da2f45f85f12e22c4189f2c4b50b719630c5c8718c71ac6b8870e62744b85689d2ac6d86a94619631cb30c21ce32c6396a1c6628af0b918e344518b31b6698c91fc1622ac688ad1722a464865946738738bd1a22cc990bd18e29c188751b630cb51a6234628df30437c37ce30fe17c3583912e19c548b91aa1be648b71ae2fc5689309a314618db13e3445e94a0d6186538d71621dc1fcd118a33c408a91b634c33cb306f9665285193e2fc7199a14e294588a91362ac37c5087518a38c2b4ab10e2fc428ce1c6154a30659be2fc8b07719e35c638870e32fc628ad07a1e47105899625c448870e6314648c71fc28cc31a61625c85196a1462ac6187f1ae1e45385f10e2b46283d1723345a8d327438c9f17a304739b21b632c68c6f96226c31cd506a8fa36c7b09b17e36ca506b1dc4b8588bf18e3648705a8ea21c1d4c306e3446993e0ee15a6591a09f1acb70528a2364a90d51a227c528b119a28c6c9421822dc4a86c94e234ab081186254698a91b2628588608cd29c508a91a225c4d8d318e21c628bf14a598268a90f22cc538d11221525a85a90e2bc45871172364628a52f4eb)
(br 108
(k 9 31 0x5d9aa33c688b91922fc638cb1ae7587d0de2ac4a8cf1023444f8c30f632c6a8a518a668471321b41863e8a114a17e6a88912a29c5c8c50c732c5e85e9066f8688bf14635c6f8cb12620c588810ee25c5489518a354e30559c61426a8bf1720b73ac619ae14a418718c20e2588668b1344344719321566587592a3247f02b4c517238c6b8cf1a2758cb214670b918633c6b875996344428471320ad18a5e8b111e36c6185c942166558d119e6f8bb13e17a15a5f8c510a35c688db38c669160f414a27c3e86699635410c2c8952b45586a9420fa32cb30b312a114408a710635c4d0bb2f42f4bf3ac638d119e1cc238990bf18a354598a117232c1425998616e6b85c8c30f65e85c9a21726785f8891961ec528cf2acdf0b71a232c498a118e1565d8db0b73241b4d507f25c1545b8df0fa284bf09717e31cc50d518a29c5f8df18e3b9c63c81f46b8cb14a2e46d8f229cb50508b913630c17ccb1062cc588a50cb354354ad0d732435e5b85f2d42dc6198a10e13e6b94e2ac35c228d515a14c6590a758568650f220c5387b09e24c4f8970fa324528d518a6d8d117a2645181622ac3897a36c4997e1ec59875146204508509aa1724a8488ba1b64785c8ee2942943a87732c324c50bd0ad3245094e1121744a8a70ee6b8258a1172689be1660ce2e47918a24c238751423245f8a717a344678d71b62a4278993349d0e30de2fc6288f17a32c6d89f13a2ac448b91be608254b316a29c4d8c90e32c44885f142344558c317a33c568b91b6698e7)
(br 106
(k 9 30 0x1a62a45c84f11226c5a8db0cf0d6268770ca12a5986798a264324a714a28430c4388d0ee2646287d06b2945c8b51a617a5b84699233c539827187188515e0ec528cf0b21dc258791723445f8a118a478cd1ae31c5889d0a91c62e43b8d11621565a8db14e29430c3c8a9102112558b11a22ec5a90a1a623c2a83899a1f46b86990e358718d30ca29c428cf244648428d318a18c528c91c61941a86f16233c549361a62f45b0d115636c538a51a62ec548c924c38c618c907934430cb918a5085589511a056508cf18a2e43c84e9260966186b9661721ae5d88f0d62cc68906579be27c568648b91761a6548c51122744f8b10ee29427c4b88316224c3785b0d629c448549563446486117e6086d8698ea2243c9be17a1a66d8ab12a324498cb15233c6892208f14e18cd31563245499a0b934c2f87519a32c6890a166509ce1b634c124df0b71e46484495208a24c6488738c36c324df23434c811ae10a4d86f8d70d23446489514a2fcb30df1662dc5f8d728439c39c508c61dc6295e15e39c39cc10ee2cc6b8c91842cccb0c127c568718a11ce668668d327421c448db2d4638fe0e717a27c491760926183908a14439c6199a1864e87b0bd1ae2f8598cd15e2ec6495618e3a86b96e15235c5991e18e0925985993e2dc579360ee30c408e70f637c698a916e2f4638f207f126538d30ea2dc5d85995217a588d71be4a84a8c90de2742544909517a2f8a70c9294224a90c91124887b1862dcc50891ae2cc2f49310232c27cc30bd3345886596a20ca103e93a0c6308d307d31c26cb10a9192274c511e20c5a95a1260fe4e8a90d62844688f0752142ac910bb31c2345904195e30c5d8961762bcad08f2d421ca7344eb)
(br 104
(k 9 23 0x518b734c6587197a2fc678bb18e0d32143b87f1162445989b0fa284638bb1826b85a8c11ae2c4558611a62ecad0e3264668a913a1962bc3b87f15235c5b83b97a13a1d4588992ac4988f1220752ac11cd715e2c4388d31722644688338c1246399213a0c2274ab1522bca10e30e32542c4c71ae1dc4888d15236c648fa55996338d71762fc2c8b718e3242dcb90e316e328770e307324c658bb0d25e83a89d2342dc850850fe478db1b431cc50af10e2345c88b15223c5599e6f8304a116a33c5f87716e32c518cd0ce2ac4e8a92942f45785396a1b45d8c50e22142eccf0fa27c37c6d91e1fc37c7190e1be5f8a50528e33144f8b916a2fca319a0ae2d45386d0be334508a90fe2fc628df304638578628df2f45285319a2ac548db10623cad3ac2c99632c512ac3688507f23c418eb0b522c678b30b3156488a110e11a0d61f4b30e221c6d88f196334539462f432422ceb2943ac2ccc71a62545e93a14a548538b30fa23c668ab2bc2bc508cf1664c8658ab11e0ea5f8851062a43284f94a2bc2fcb707514a6b86997a1964c827c9928c63982314e7)
(br 102
(k 8 24 0x3a9924a87b34c32c9d1462642a4710a72842a48112216a678c509f1965884998e172264609761a65e8298608bd29c358851963143398614e254548b717a28c678bb2ace71b62fc528698b91ae2dc6185c99e1963a826c6732433c638f61a630c648a711e358658d318c2cc7f0671dc6d8a90cf19236c658a70892e41dc4287511a29cb30499b632ca50c935c638f21722ac568911ce2dc5289711a2d43b8c9152589be0933042dca711a0b729c7908d284284b118611a30c339662b424c538b117a28c2e8bb1664d85b8c11761f45688116662835cb707932c568658b22945f85e99217a5387b0b718a398678a718a2ec950db30c35c539662a84089f0fa29c4a8cf1421722ccc51921825e85f9864e8738b71ae314528ab1922345f8610b330c6d8fe758e3)
(br 100
(k 8 34 0x19c2fc538bd14a16a5698222419cb90bd2ec558c313e11a6985198a7189d1ae2641ec6b0e612c2b85d10e224298629962fc2788336c5a8a30b626c3b8c30422445d8a902bcdb2b46589218a508c70a12dc6b8698a71765e82b4a119e2ec578db0e2499be0cb304528ad16a1a44086f1323145c8d718e34c950b907b37c7185a9ae17a3285e92a13638c7d0ee28c2b45798a1be378bf0af1ae2fccb0b51ae32c6985d11a1d4518bb18a5b9d61a636c6b8a70f62e4508751862b4b30a10a30c223c5c82f09a2f44a8e31261e45a8eb0a22a46d95a1a6488c30d332c1863a8ae0d32b4388c312227c6b0d30ce5b86989f17e1945c8470e630c478cb16e294718eb1ec284488cb0ee2245f8bd14a538b113214e34c548973422f4148890a127c3ac5f18e18e2a83e8ba17a2a4698a5162568991862bc5f982314e7)
(k 10 35 0x14224c35c9f10a30c528559be31c4686111e264458950c72fce31362dc4b8d30b933c22c698a919e26c4387b2b431c6997620431c4787197e2ac598ad1362ec468970be2dc678571a6264cb13e29c12a6f88b15a2dc38ca10df294254c70df2bc34c9d136204294cb12e33c5c89f14e6b97a0df18621ce31562145987f12e27c5386198e2ec2f8af0e32dc288590ae2a46986999e3782b46b89f31c38cd30fe244278b317e32c3c8cf13a15c2287116c1be2ace31ae21c368b714627c698ad2d40bd21cc31962bc1be7196a15232c528a710233c5798e1726986f8c31362ec478cf0ae1544f8a7102274528c716a32cd70a11d42d45489a3586f86b8a509223c3989d14e1be5c8b312e5e8bf0af11629c4e8a30e22fc6596a0fc37c750fe15c2e4810b6234558718d733c31cad0b71861c45f8c71522b45a8cf34c3d8ba08b0bf37c618830aa7187199633c3d85c9760df38cd708e1c63a86f9a61ae30c6987f17611c4883518e32c7919438c2f4cb13a2d416a6f97e1c6408490912b42d87192e194348a913e2bc5b8c714a35c3f89b14633cb10af1f42e4429b61961766f8a116e28c1525685d96e0f230c5f9be10e34c6f98e1be2ec712f431c284df29434c9f0659be5885f85b88f38c638b10d318e658658d30aa2a44791615231c7194a1a637cbd1b618e4f8699ae5a85c8cf1a61a6718c71b627c588d7196428368b91b61c44282d0ad2345f8e31621a62b86f90215e4c8ab0df294498489961f46b8ea0d338c6f85798e2c4508831ae2747f02b88134ca739c34c4f8cf18e1ce2bcdb04f93a6b835c8b17e2447184594217e3387393a36cb50c71762946b85317e16a418911a636c408ad10c35c5c88b1b61ec3f89e17636c4089508138c5f8de19e518478499ae164a70b718e254408bf19630c288ad13e38c850cf18e32c7d0a721c2e4658e326c1a628c6f8af2e436cad0fa21c5f8c20e71965a85099e36c6b8af13e1b65385c8cb1ae468679a64485b8e71b633c5f8d72a45984a86591624c368b318e29c6d8659ae34c578318b51ae23c6d8cf23432c9b1c62145285112e21c38ca30204b314230ccb14a25c5f8db15e28c4d9be19639c5193e0fe26c698a32b4549621ae5586b83c8d733c5587d14621c5f8c31b61fc5d8b31c431c2fc31c791262a4588811421c6678b937c3e86d9362cc6984588d1360ea698698df25c5985f93a12a538b532cbd3ac0bf2544585697a24c5a8b10b131c5184f8bb0fa0e4638b51a6264528c332c1e429ccb17a2fc618da7384f95e1765c8cf0a50c7284328b912e2c44c84589939c4a8a70950fa6186d96e13230c8f0af1866785d86195e32c678b72f431c508ad12a36c25c6199e186478618aa28c5396a0ea31c678851622ecd338c31cb31561ce11634c2e9ae28c7186b94a0a727c6d8c314a38c750e3284274529261ce5687385c9ae38c438db2d432c738a71f4162658e314a36c8315613e39c5397a15e598588a51ae22c558b30a936c718e714e32cbf3ac6f9820e325c508468a132c38cb50ee1c6528570c71a628c3a88f0f233c5b972142294bf1ae0b938c3397a30c4e89115e13232c528b716a1865c8890db0f234ccf0bb12a32c6b8ad0e22945b97a1862945c8a9166589be1be2cc1d4db0db32c36c598cb22c31c9f19e1664e8608be13a5a8b10c135c22c8d0bb284578659862ace706d83c8b930c658a11761ce568b537c6b8630c70ce7185b93e1ce38cbf2045384d8b10df294678d31ae1c44a8598529c65188d0be2ac294448e317a2a45195a29c15e6b8a315629c599821c6234678d711629cb73acc5))))))))))),
(br 115
(br 117
(k 8 21 0x18236c6787d0df3145b8bb0cb18a2ecd50c317233c6d8c11ac2dc509662b4354678db18a1465c83a93629c37c8b0df2a429cc10d32b4bd0ad152294478cb136638cb30c46996458c51aa1664286a9220be1d46388b2a43544e93e1ae37cc113211632cad0b336c26c6f84d1865d86599e2e4b10df1322444789f0fa30c6b8cb1761fc678c72fc2846a84f9821825f89b1722643a8c734417a518c115a15a588b90d232c22ca909b31c5f8b73241ae608609461cc4988f136176658539622dc648ad186668b5)
(k 10 36 0x1d233c388bb1362ac5881fc5d93a314cb09f0de1dc438b7112274579a21d25084f9ba38ccd0d119e38c528bd1421843c8bb13a5188b0cb1d233c718c913e2dcd59a50b62ec5189d15e3685b8bd102618162658d51723c8c91ba21c448731c6094368b71162944e8af0cd28c4889e19a38c5884b0d6294468cb16e2f47689d2b45f8a90b914627c2dca70c617a388658a3192768768cd1f42e4990b724c32c32c6d1d235c459521726185e8ad10e2844184f09a2e45b8c338c30c5e9c21c21466889f1ae5f82a4ab1c26a84887d1aa13e668e31ae294b10688e300e6c46a87d14ed28550da17c1f4448c2146508ab1322fc438931621b84883c95614e3b4c91ae2e4244b71d230c5f89f1cc2c4438cd1d238c708791222fc5c98a19a24435ca114638c5c8a51322c43349f1861f4334ed1ba5d84f8519ae20c5285d0e62444389316210e5685397e1526187d1d238c628399aa1c6314e11923f8658cd17a3146a8e11d22b420cd70bd1764c86697215a30c6b90e1aa30ca10731966487696e14235c6593e1c2314619c634497304b71c60c4578c30c123c248b10ad2ac498bf0ab3141c49b19e1826884988b16e3145594a15e66823c619923685683e98218c6189319e2c42c4d118a2fc610b12742c4cb0b7196468478891c62b4648cb09d2dc5f9d238410e608409d218c5688d1da2f421ce31ba32421ca3186384a902b9862a43e86094a1b43f8b713617a4e8ab19a0762a4d118a384a10e91c62f4508bf1521a4658e118a1f47308909d32c7484f0a63b4558731ba1ec5f9766382f435c5e8ab1626885e8e2284498ed19238c1b4cf0cb314568c33345d8a90e91c632c3445794626c5b86294a2b426c5b8d1152648dd0dd1da3e8589761622a4ab0892f47098e1923746a8cf1ae3846188f0d62e44c8b715a2f4388691221ccbf1823383a4708519a21d221cc50d12fc1b4268cf17e2a4578dd0ce648749766387912227c539660d709f2ec628910a117629ce30bb3b427cd1196608dd0922745189b16633c5790a0812b44489312e3446489f0e61f4538a50f22bc468991722c4488a110a6d81925698e1066087d0c6182324578ab3b43b8930ad2442b4890159822b45b8cb29c142648529222044d8d715e2ac449c616e1d4284cd27c1f4668a505b1226488315e24c650a11da2b4850e32342b4324c70810fa29416c8733e2142b46d304658529d21d25786592215a468ab1ae5485093219e38cbb0ad0c91d4b30ed11e2b44083f0ad26c6b99b0d62644886111a16e31c890e61423049f0a32cc0ae3f8991062843e88d1ec182769a11525586097615a6797a1466d84486d0c938c538e919624c5d8cf14a5c8478c90ba36c5187f1ae14a558598d621c2cc6b8cd2bc0ac7b0c931c23c1e8cb1ae499a20b936c538ad11e1f4388c1126204548cf354d309d0bd0ab13629453976508e91c215e2ec5f9aa1423846787f1a62dc568a51d2428258e11d2354a90b31c23a4539621d24f84e8b132c13e698e9196668658459862a4dd0b11462ec2ec9f0cb2fc749726f8708c119226c384d10b924c37cb10df28437c7311a24424c9f0bf15e37c8b0c11be4b8688e114e234b70a313627c588c91be3143c877264374608931a25486f99e2b42b4608df16e0ac518930f61f44f8bf14a2a4709561be2dc28cc91622b4538bd2cc1723144f8bd10e608df1ba31c679761723045485d116294304c918a31c4689b19a33cc3075176284628bd0c52642c4af1262a4294b90a71845b85e966132294548f614e2cc851226d86286295636c54846966152648558ad1ec2b4599322dc28c669a226c37c4d88d1a22a4a50c52ec63996728b5))
(br 117
(br 109
(k 7 26 0x5c8b119220c338579a61ba4f8790b926c2f4748dd31c2b49105798e3a46e8d919a1d24f9021bc294a905f2ec0ea5e89b28c26c5e8d313e3248709f15e428578b117a5084d8992ac294c30dd19a598568a117219a5996e1be10a5b88b0b73643449117617c618d318e2c41dcaf2fc2546e87491627c328c3136214518b71a631c4e8b11be538ed05790a3b4458810892846689b126324d7)
(br 90
(k 0 0 0x0)
(br 102
(k 8 31 0x438d514e1c219e5e9821c23a86c95a0a72f4a30d51ac2ec990c117a2ec568ee172328748cf1c22b46a8891863f82e4c115a17459936146174568890d630c3d8d92fc3045e8e111a17a3f87d1362e45886518a182678b6324364d70dd0bb3645e8530e23846090218219c6e8c917e52824c9d16629c6185598a1822d87b0da166438648e22e44a85d9c233c2cca50de1266e8990d6234b72cc673647484e902184d58bb0fa2b45e8931061bc2e8751361665185b0dd1c41bcb90a72c44c8550da14e608599ae6586e8e117a0c6254178e127427ccf1060fc328679361743a8870aa2245282cc538871565b9261966a84f8872c42fc294b307d29cc30b919e6b83b8d91ae1545c8710ca33cc50ab344790cb156264618cf0d935c388c51a2384a105d996284588508731221ac5d88314e6c8498d9142354518bb09620c810c5166368608e21b21dc408fe16e5c8499921024c8e123c718ed)
(k 10 35 0xd91562e4408d115e1b46586886097a17a658e1192364748659ba4a8718689062d838c571ec27c578d615632c8f09a12a37c268d924c32c2b8af22c3746f8af1b22fc648fe1c23245589907268c268b111238c4686b34c2544f82f97e2c42683f07f2bc3588f0b11d2d28d31766782b8af0952fc688891c623c6f9663b433c5f8bb15e37c2fcc91b23b4a5024ccf2945f8cb26c15c2385297e2c4718651da2ec2c8e11966185e8bf0a52b42b424cbd19e2b8749be1824785298615a588a11962e47086f96614a6e8bb1da5182bc409be2ec598c30c223c488459d236428cd10bd34c558e30e9234608528419621547184b17a678679c23b4c50559d2254138b113e13e6587b0ab13e1a2749161963a4478b118a508548d915e568559221a232c6e8c511a2443d9763b4d50950cb37c6c8811563a46e8479861be718579c21c2498679a617a1264a8e3344448c90e915a6a43187b12222432ca116234c2b9aa15e2ac5193216211a4e8d920c1d44c8d108a3846487b10638c618d307317c4f97e0ea3445e86f8d327c3c8651061ec9b0d515e364498ab112344648bf0722ec478dd0a20fc618de19e2b43a4bd1aa3242f4579a21bc718cb2142546c8d12942fc6a8a51be598528bb15e34c1d857946224378590c63846c8b319e38cc51823b46706194a2643749f1c21422b4d509f32427c6e97a1ba4a83a8c51aa2544e976196718708d515a27c748a507532434c950bd2e4314dd07f1124583a99638c6c95e1d22ec7088f13e1726584a9c611e4c84193634c6c99e0bd3a4568c90d127c6983a9ba30c38ca52fc768ee0dd2f42b4d1132324748e10b3354384b109330c5286198a05f3546e9761563544f9a61a2314618e92842f4e30e10d1284324689161a2618569c6364af0e90a5304388d109a28c618d9126384cf0c91a238c628d509330c254629761924f8cf09538424c55936374749be3b4870df0b3314558811122744a89b0b21ba5f8629b20dd2c4a90f616632c628ab15e18a748651be3544e9161165284a8cf38c3746a8c11be1be5c8e91a64f84288b1b224c749061ba354719760ab17c3e8dd1061943d874916116548d90bb3841e4bf2f41963145f19e488ed29c1724284e996284294718cf364384931462ec274c90d927c408488bf0bb384ad0bf1be5983a4cf2341a43887b10e28c448d317e2945c8a937439e568871561ac6e8e10de176538c909d2ccd50670d62cc38cd319222c518dd19623c9909b0a3384368a512223c618d5093364354a108b1ec558708d912c354518e929c3a4649662342ece319e628508751923544f9823b4b70e91323642741ec5b05e2645f8a31761b43788f1be294b71362841dc28ca10e307b23c6f811294678b13142c45084799237c852443a9a70661a41a8b11462842e8651c619e4a88514a18c3f86f09a2ec258831121f44c8a72e43a4254a316e6984f89d2ac294588a70ae37c4187518a608748c114622c678c916e23c698670a626ccb0b717638c5595a13a13a598b118a2244c8429826a8ed35c2b420c5685c962384a10b92a42dc458da1c2298708f63246e85c8c91ba384538bb19e3b4bd0bb16e6285e8b718426c6f9ae10e324568951a23b44784a99e384710bd16e324768d71624985c8dd1c2314458b119235c258ed10e184598d21422c4628990ae3445387f0da2a45e8bb1da2ac709aa15a2c4768b31ba2dc358d50932a4478710952ec7099611a2bc4a8ad06317c648b711e1fc678671722ec628bf3a4c7))))
(br 113
(k 9 31 0x35cb93546e8a30db2dc538b114a1ae4185b8d725c2dcbf0af16e36c518ad32c2645c8dd31432c4285f95e2f46b98612e172628870a129c4889509f30cc93946786d8cb08517a6186191e344628478db14e3a4cf0cb186588768a72cc25c6a8db16226452946196294598691a2264628be0c93b4ad0bb17230cb704599629c5997e11e25c678bf384c127c528ad14e2f45988b0e917a5785311e28c5f8629ae17a2bc6b8a20e5182508af0be29c3d8b926c2f4bb05295e6884696e0611160fcbd14a2ec5f9921ca6d8578479926786498617e768628a125c7098e0b72f4578ed0fa094278b91b63445f8911c22946188b0e62646a8dd10a2c49d0a715e2fc5d8e116235c2fcc507d30c28cad0c3196354388b90da3842a8911fc354628c322c6e85c8cb25c598bd0be3b44c8d113a33cab0b10c107d32c5898a1926a82f94e1aa448658d52643d82e96e0d52143d89b21c3b46794238427cc70c10af3543d8b10ed2848d1a20872bc4786e90a3445089f17e3b4950dd0521c44486e9a23145384a942196258b91562c4374608c514e2e44d8be3846494a05c9a25b8c535c729a606498a394a51762cc7085b97a18e2dc4f95a12a478b10ad37431cd10d31ca314588bb2842b45e8dd18a2847286e94e36c588bb1c2558264b719615a6e856992166438569763045382f8dd2ac1f4b11b65f83f8c517e2c43d89f12e21c3a87d1422544488b35cd90a517e3646b8d50d52ec364650d92643647d0ab1e45086c8559ba394cb0bf2741963b4a91623742c49517e6184199e17e6385f820c6f35c2e8a315e2dc5488d19e3b46597a0d63b46a8c317a1ca5084a93a154548c70c71aa4f8589ba0e2354830cb142528b708514e1945e85514a32c4f8a12acb90ad19e2645e8ab1aa1a65b8770ab28c26ca10d31d42c47909b1fc3284f9ae31cd11d26f8b5)
(br 111
(br 116
(k 0 0 0x0)
(br 109
(k 8 27 0x5f90e6c8ed14e384698cd0ee3542dcc70b118a398810b11b24a86c8b11ca264510d91f42dccf13e0ae33c4e8891022dc638cd1da394ad0bf1c23946a8ed16234c409560a5214b30852ec618a30bf1c2116648c30c319e5685f9da0924f85489d18e2246708b2ec7285f8e12ac30c8d0d534c3847688d18a1546999a498648cf1361565f8e5186254768d92bc13e3289b0e61644085710613a5884b91a1e42885515631c3b8cf1ca658588ed1ca21c274c512a18a5b8a915a1166189f0c3364314d505392e35466893176294699925085d86593a2245b8bf152354d1)
(k 10 38 0xe52bc528b52fc5c8c9106104288ed18a274528dd19a458670a61266384996e1123e8688fe1624686895a162508144409922846a8a519a1a2638830922542388d11e174588b925c2dca705c8b110e234668673445b93e1ae2dca90bd1d43546e8bd19a3585c99e172102538a512610235cb71a21922fc6b9521a24a8498d12b42dc568d10ea1ac5c8a92841bcb10b116e24c2dca127cd90af05b893224bf1b217e588710fa16e25ca704a92e358538fe17e468688ea1ae29c6a9061a224c8f0a71e42fc6d13a10a2bc4999e1421ca688a71b23546b86b93a0e63a8cd0812342e47d19e2d47b0418ee2743187b152529c21a20c62f4729b512609c3685f11e0be689922a44a8a70ea234234e10fa334334648710d63844497e1c25685f8af294284708d10aa4b8629ae13e768b50cd33c324dd1aa5182bccf0e12dc5f8c70871c25083690229c324d512a35c324708d51526c84a85f84a96e688d91524186e8649c25285b8a13b417e689620cf0b720cd10da194538ed27c33ce508b1a22c43f8990f61945f8a915e08c678c70da3943b8d73142fc688e111e3145899a1a229c7287f12e294668d7152192508e11aa3b4a316a4d83449b0671c22c46c97e12a5385e94217a5685e8fe1c22f4710e120415e708d52142b4cf0d91d4354708cf2643549f0b13742c4e50b11f4354ed14a05895e5f82b0e22f43945305311c3c86a90616c3d8671523b46c8a50e525c1e4a70d61da438e59461424f85f96e10627cd110237427ccf2e41166887315e2dc4e88514a12c6e85b14627c539ae0d9344528cf1ae1d43e8b117227c6a89712628ccd16a5585f8ad18a1526e8811da3945189f14235c224bd0c51da18c678dd14625c418bd17e2344499a2d4b30bd0b7274728d50b93b46285c86a8b9204c902898a3649b19a31c3246c9ba0a24f8164bf2cc204ad0b92343643387690a314518b518e2bcb10e51623645a8cd2541462b43c8a226cd70d51ae134478bd15e214378b70e21f4174ed18e2ac4f8ad0ed2cc2b4730ed2c44686497215a314cd0cd2545a94215a2e4cf30c0e2688c90ab2f4628b50bf2b426c8114a15e2b4709620579562345a9a24a83894e30c17e324cd84119e224850ee204528c513e19c5a8c318e5c83b8b717a518649da2cc2ac3b4729ae31422c6298e28c3b47d1662e45a9420cf264558a51ae254568d514e28c278c716a3b4598bd20c6e97619a186628e51723b45f8af0fa2ec5283c99e1dc2a4830b915633cd909518c2a4528cd18a4986284e98629c5786319e2549b0cd1862e4638a11764f8668c712612c2c8bb0e216c328e50ee2f4d116a17233427ced1b23945a8d123424c5a8a53741663386d0ae2e4528bb15e18e508c508b14217c478de0ab334631da1ba3448d0d92a41f46c97e30c5a96209225c458228ea17c6184e875284314570771cc538bb17e13a23cb10dd1e427c328b12e4294d717a2d4c90ab0a72fc6485394620c278af17635c5283e8ee15c28cb3384cb0ed17a17a4987694a1763185696632c2f4648ad0ba14c2a8a310e3145c8e51665085c94e2dc22476956142324568a31561424c93e12a2342f4991ac12e7689917e1dc448d512a2cc7288d2c42f4cf0891ca17e4a8cf0fe2cc5683496e2c4e10499021565888713e20c728a70d52cc24cc51ba162394b919e32c850b91422dc5584693e1965888317e2b4648c5344d3)))
(br 109
(k 9 32 0xe12f465863926244428a11661c24d84989e2042dccd2f4318931322c42ac668cf2844882dc2ac931e45c89e1623b8558b921c26c5c8d61ec1e4ad08d22431cc309917224c9f0cb1aa214a707d0921642986b112384618c51cc2c4488991ba29c428e12cc214264c1294e50c518e26c538c31c21cc5b97e13219e558bd15a1dc528748551ca538618e92dc304618cd1963a44693e2fcd90c50c52dc6a8cb19e294648648e131c3946393e1ca6e85e9ae1d227c5598230c5f8cd22c1aa12a5b8a71622842cc9f19e264e50cd1ec24cdd14a1ba294ad06e16e2b4678b31ba708bf0aa2147487098e1d26492e1721d22b4e127410a2e44b8931960de5e83f9021ae558b308d3844f8ad14a7286288d3a4374cd1aa518638d91c20b13745c8e13943846e89b166408728e1264364a50e5196618c913e35ca90cd0c21322e4708a90632f4618871662c4e509b1522b4709ba1961ca5e8cf172488708c3196408670dd1c226c278a70cb234558a1166388508e11ae32c8513a15a7487097e3246c95e08d394538d519a1ca30cbd0d714c5989d0af3a4294830e9244588d917e3246e9760bf1142d87110e2044487515e27c618bd12a2dc508dd0dd3843744d1362ec598c919a394d30579c234cd10bd0c1284234af10a15e2f4d30b919a458698b912a27c579561423c8498e910235c6889f2ec1242f8a12c434ca70891a62bcb30d326c5f858986182568cb0cd354ed)
(br 107
(k 9 27 0x24c508bd3944e8af13e18c6485e8931ca3843d8af34c3b49b14e1c231c649165685697e2d4628cd0fe20c31c5c8579ca1ca1ec699c21ca2c86297e162384698c31fc3b4910ed26c3b4830b918a3b4a70e53745987094a22c6487699a33c5a9460ed2b46984a9c20f45a87f18a20c750a3186364418891662f43f8bf162324668dd0d90bf2145c89514620ce111634c5a8c53042b46086d1ba27c1d88709a154648518ad192374609c21a25f8c50d9274304bd19a2ac5a932182374698ed2dc2e4394a516e3b4194b307b2f41ecad1ba34c3b4728dd17a298a30b92ac0ca528531462b43b8d31a412e3c9861ca384930bd1b22dc6e85a9da4d86c8bb16e2e43f8b317a16a729321b26482b4c72c44f9960bf182384568498de1765c85c8fe224384ab13e14c2e87d196728b71ba3246189d19a2d4599aa1422544186089e1cc4b8910ce16227c5e9b23542c4458fa0fe30c768c912a3544b8b117232c850c10da4486388b23c3549317e162364af0d91a24c8ab07695e4e83c89d2dc3b4a309515a2ac5189315e2fc6587d1322dc5c9a62d4e9)
(br 105
(k 9 32 0x3a84a95a638cd19e19e528b70750a52dca916a748dd1361b23742b4cf0b7254588870ad2a47484189310a2944a8dd26c374588e91bc1b4588d91fc3a4811462d4e108d14a30c4f85e8b525425cb10af21c2bcbb12616a1462bc5f26c3047499a15630c578bb16a3a44a8449524784d8c11762941f87305717c248338b62142a49505f24431cb116a569da16e3843a4cf19a11230c408b71dc4b8c11362a45d8bd15614a176668bd0a51024b8b1186244548870e92542c4851562bced0cf19a4f8b52843a43a4911322d4578a3136374638e10e914a768c30ed1c4374a90cf2dc5e8d92fc749262442e8610de264548c708214c428ab15e1ac3b4cf1ba15e6a8bb14230c5e8d916a26cc50569d22fc638a114a304588cf13616c354678bb1b2708608d927c21cc50d5334314608499421ac5881312a0e6638509122bc224c317e26c304cd3b45a94e0dd2b46a8b714227c428568dd19e29c509da1ba3587699a182628769562d44c9660ed2c45e8d911e2ac3b4af0a2264538539c22dc6e827c5f94a334e90c52a43a4768a712e2dc638c51465087687526c5a8d532c12e678910c63044f8a516a2546186c90e1143b89916e1423645e9c20c32b485162314658d514631cc906587f1261ac3b8853a4628b517a2b4268b11b23741761acaf1261d4588bf384638c93442a4588af0ca25c4c8bb10210a6a8c712a32c5a86294a1aa33c5f9b2344448c31362f46487f1ba5c8e5)
(br 103
(k 9 29 0x5c8a517e2dc4c8c91a22144e9d2384182498e11ba2f4428d11963144e8e61c2558748e1156418748e11d4324b30609862fc518cb1a23843a83f1662dc4e8991aa20c5595a11630c709621c22c43a82f0c22145e89f146354688e91ba20c4e8a913c14230ce913a18c398bd196182498ab10a338498c310a22c558a318a32c6e8e10ce3449705e8ed3046487b17e2ac628cb1a2354708dd13a2c43a8831663c83b4933361a45888b19620c5589911e30c20c5385b0e61aa458558fe1163584289523c468469261d44b8589861aa439c227c6e8d1364142324ed17e1d4418b3116274658bd1463143b4d51623446e93607d3245f89b10616c468c11621ba4b84d95621c3042ac9530c32c558c511620c748b11b20fca108b0549965f8dd12e156508c7186528508851b22fc6293e0693446e86f12a3a45f96e14232c5b95a728508b119218c3d8dd1261cc5286b18a26c68992344268631462544986516e234598dd09625c628689361ba324b11561a2618518c311a569ca2f45c8a71c2364af0831d2184458d51a219c3d8870b130c14224ce51323642e8d5234344ab0a52cc24cb70a53245c86c87698218c5584f10e17c2148b16e32461875384192528e512a354468ab16e20c6186118e3986a8c91a218c338751622e4558e11b2578bd0e91da4e8dd2ec15a508bf18a2cc6e8a307f3a4384609361c23a4358b315615c6a85b0de2945796e1c22b46a94e0a7384509b21d25e874972668b5)
(br 101
(k 9 39 0x359aa2cc6487d16a2fc478568a111e08c258751823645a8a315e5586dcd51923f85b98e1921aa508e212a4c84698a19a2d46497a294e51ba2e4314334d91822fc2ccbb0bf2e43645d8c63441ec5394a14e3c8669ba1b42cc25cbb1b24785d8d92bc2b453942126264b73840ee6687d0af3943d8e107b2ac6886c8689ca528669ba0a61ba3b85f11e5387297a15e2cc488a514e3645c86691e1f4394bd061344708dd23431c334e51a22f46e97e19a2ac578571c21564184b08e194498bd14a11a478a931425c479922d4e90e907f17e2bc4b8bd0f614a409ca3843946698a3543441fc669ca2fc5e8d52ac2ac5793a0d9384748c917c25ca107719a608628ab14a2746a8cd28c182728cd2b4364b90ad19a3442e8b913a294408c51aa498b507916a6e9860d50b72f46186198a1f44a8b50960fa6c8bb132304478479a2728a51ba2b45c8c926c3346e8c50ca1b22b8668da1d23741a86135a0bc328570ee2bc810e924c4a8dd244d28751061943683735a1ec2e8950c215c318c715e2e4a50aa15e3e8a717e1ba5d86c98619a4b8a10cd12e5e83c9a212c4d8c115a2a4648a31aa4f8274e9172204478670fa2a4628d109a26c318c31221bc3c8a31922b4538cd1763543a4d92c414c7085b9a22843046506917c304689361f46a87298a14a3b8344a50fa5686c93e2c45184b8ab1c2304518bd18a284b90d11b22cc748e1142314af0d51ca498638af09d15a6c8b7136394bf1862d4ed)
(k 10 32 0x669ca2d4394284c53045485a9a21c2568628530ee344b90d12c41ca3444e8950f612c5a8bd2eca30c51fc384428bd1ac2ecd90a10a31825d8b51262c4a70cd16a3449f05b9c23446c8770e229c588cd17c0892dc5a89513a2843d8d1384318a90e216c5689f0e11a2519920e11262e43b8893944f8a10b73642e87d0de2746286710a344648b53543844d8c50be2d45689d0bb33429cbd13e344ab05d9c23244a8d91422a44e86f156354628b52cc0946884115a20c3d8a719a314518bd16a6e8728cd1562642e89508e1fc5689f0c628c588709721726a86a9a21ca5289d14e1f4648b31ba2d4338d92bc538ab15a6ac188890ca20c4f98232462830448926668991b20de364a50cd2741fce11423545a84f8b51ca304670a128c142668d92bc16c6c8bd0be29c234ab0bd3741666686691a0b66e98a19a3b8599a20b619a6889511a18c518dd2943946b0cd384508669922d4b70fa1ec1c45b8bd19a3742e4668f61ba334ad04c99a384648dd1b25784a8b70cd25c6a87314a214338b91ba4e8b52ece90931aa10e668e90c1384728568e527c3247290a1b25587091a192354a90bd374528c50e91b2384688ab0f6374284910dd0d93a4a50c1314304cd2ec3645088918a2542584b9d224c568870c127c6a89b1ba4186c8c919a314770d119a51824ccd2743445e89d1c23346c8b31261aa2e85e8b928c4487d1ba15c2047089714e374458c9156244548d93a429c6889b0a9354368910ea094278d919c3548504e99a5d8a52bc1825e8e50c91126c8608d11925086894a17a2846d07924c1cc508e52144a84b8e519a358708cd0ee2546c8b60ce0e63c9d21b2384a90cd2746e8708d50d5394628dd12a274ab0650b61bc368950d63a4688d513e334418e515619a528dd22c3447294619a2ac6e8a5234184708a311a294368851222a4508e51b2578648cd1b219c324c50791cc518930cd2345689d1ba5d96e2d4ed0c51a215e5989f14e28c3a4ed1162645d8d510a1da5c8669922b4334dd0fa2c4378a90d511a20c3588f1723345688712a2dc538749ba2a46489f1a2608598d50d626c5d8ab16e2446889918223cd905c8ab0721acc115e1dc5d88b1da1161243381317a20cc919a126384a70a73741066091a14e748608e11926286093e07924c4288d18a2f4374e92dc354628c917a0fa5988d3643a4608c91c22bc6c9520e237415623c931b225cd51d2589ca0933343a4e51822dc3a4991925285c8cd0962c44a873176244628af0da26c558bd2745a97e027495126364354bd334354c138417a668d12fc5288b13e1ba314408690c218a4285b0ee1b2488d11663846486e9762c4374950d92dc304a3142354438ad15e2fce90e917a304a90cd0793546e89317a1542d87f1462c4598850cd1845288b122204558b90ee2a4ed16a0b32343988917a2e4768810b70bd2cce114e1d25f8689461ec3a4598ed0de2fcc90d114e1b2648ed2942dc7495e1825585585b97225c6898a1562cc538ed0ba3a44f88b14a2243c95a14a3045e8c50d62accd16a729860d10af2cc628b11561926a8688ab204374648fe2f4324bf0c10bb2845f9361823747d0298dd142518bf0fe304b90a32942e4c33946c8970931862a43585f0c6162374559b21b25e86c8bd3043344b8e51825c8608932943446c95e7683b4cd0b93946a8b30cd1b2254508b12bc314ab0d529c568729861b23584785395e3345684f3241427287b03220c558490aa364648fe1625f8498559b25d85f8c93043546092e1aa548334af17225c2bcab274e916a384c7)))))))))),
(br 116
(br 118
(k 8 25 0x1666c83648714e608528c30ee28c314ab0ea22c204a10c10da2b8a934c2346d8559a62f42a8a71b257834c6d1964786999e19e364518cb14e2d46e8e11a223cbb0d92dc5f8d505a9962a47087b1723645585f9aa1aa598630d3156388579161c26085a976172254a719e6385d86096a649422544780f0bb29414a31c7b2cc3e8b90e128c3c8b508f1d44185d88124c2bc9f18a166488711a21664d8b702a97e1f4638b51763246d09534c1dcc10d12f4cd)
(k 10 30 0xd11863145e8db1ae1722f44e99e0f222c6d8d719e204710cf1ba4c85a8b91863143f94e1265b83e8b714e244cb0a117a5f85e8b91ba2b44e8b72ec2b4c906a98a2dc3e88d1ae1ba5985899610e678830bd2fc2348514e579d61d62846a8c51ce32c5587597a2c45a8e30c235c4d8a315e5484e9d635c648ad0d211ccf10216c6d8bb0691c62d48716624c2044e8a91b629c3287d37436c679221661366b96219e35cb90a71622746d8bb17a30ca50a70d65584489d1c60de6d8d11ae5f86e98a17e7086b88514e1f44a8730b619233c9110e1b63285e9122ec33c8105b2c435ca90a92fc558e30573846295e18631429cc91ae3445e8ab1767398211a19e30c7599211a6b8468fe23c298b70cf1f4658bb1c214623c46952166558990cf2e435ca70eb17236c738a3182324598d70c129c3485c8f60cf184650af224324c31c24a8738e12fc2844c83195e14c5486b17e2ac6b84c8d23849d0b11c235c9f0cb0af3244f8e11720fc2bc870571bc254e70c914e2887091e13e3243d89913a3846d1d613e234c31b62a4b509f1623846d8b70e12e4518739562647598a0bb22c5386d17e1ec3384c8b52bc274578de1122fc588e633c2d4618af17e33c5d93e15e284398bb19e488c51c26a98e1720f2678830f63844886d1aa23c5a8ab17638c11e338e319e598ad0771662ac7195e17633c719461c633c7387530426432c670822446487915626c378b50cf2cc708e31fc1f4dd0339a233c5b8bb1aa1c42e8c11c238c810d11c65483a8e331c33c3b85b9d61fc6e85f1321ec2fc5b8cf19c608609562a42a4d504c9962bc6786931c2f4658bb2942dc5d8c1156294418d528c1bcb309f08319437885344708e32740de558e309f2cc4a8b70b337438c24caf1c41262acb318e2a47191e0932cc548ad1b45c85794612639cc109304b32c718ad294688499d66299a5f88b16e1a46188315e2443f8991122ec668e113e18e27cb50c73043844c92a1125684984499e2445f89f1063848109f32c5583a85d9aa31c5b8a519a30c5f9521aa31c5087713632c5a89f15a5882e8cb17e2945c8d51321d4458c33142c43f89f35c224558a51623143b8bf176304759a217231c6289f1766d9a60d72e417cc5182224284a511628c2a85c93613e1fc770b91f41fcb107f25434c9d15212a5e86195614e568bb0a518a2642a84b13a0be658b90fa20c4384c9562a44989b1422b4dd05a93e32c5d99a10e2747505c9961364184d9ae0fe558669262ec334a91a2224698529862c42aca71425b8418a71ae2c4598911822ec4498e07927c2a8690ea22c668a90ce21c448ad12a2745e9aa39cd90bf0eb2dc398a30992ec2648914e23c528910c71d63745b87519a4587b16a2a4568ab0ba2cc3546484918a33c758629361323e8910c91d63d875956192538b30cf2b4324bb1c62a45a8bf2bc3244688709b2ac4184d0de3741f4bf112244408ad1d629c5490a1d6334558b917e2dc6e8ad16a23c6293e19a38c5f8cf0b7284568870cf3542e4a31d633a2b4bb0eb2d4548b124c3145f87b1163ac5d85f8d62d45285d9922c45697a0b32fc3a8cd1c631c648a51022c45e8a916a314c10771922d45e9860e6334528bb1261d65a86791e1d61a4528cd2cc23c5f97a13a2245295231ccb0758cb2cc518a11262a4284a70fa1863ac9f0f219e4d86591e166668b73441fc618a716e20c448cb11a2f4508d5364e5))
(br 118
(k 10 36 0xb90bf18a274cb15a18a6d84890a26c2744891a11a25c6a96212e184488811366484689717e35c428c91fcdf02fccb1626f8db18635c678e70e6324359122841e4678a505293e2ac1a86916239c678db2f42f4a111a204618c90970852844886794630c458a50812c4ad052996196508c316643837cbd1ce284950ad23c2b4bf34c2e44d8bf166106618b70ab2c437cc90cb314e50e71c625c6d87b0da2946a8b706493a1e4529be1125f8699422e4324568d518a284e50df1ca3247f0c51cc6b9520e52846b8629be196698bd0d328c3546f9561ca5b8e71c636caf26c6b8cb0ce1a64a8a510e2fc3087f0ba31434ccf0b236c4889f1521a632cad13a324538d504198635c648ad17e2944f8c51b629cdf0df2e434c588da09332c558b113672832ce51564b96a07d2c434ca115229c4088f0df30c3a88513e2bc5b86992e1b46486999e28c34c790f627433c628c9394bb0e517235c508bb15e324488bd17e2acd106a8d11b6274678c5244308850ab39426c3994a1ca2bc751521a256825c679425c8528d61422a4bb0b728c28c688d539c2ac548a10a12e4598a315e4685d8972c428c6a8cf1ca36cb503699e394398af11639cc90ab19e294588bb0ad1bc4799b0e71041d4870fe162368478a21566d85198a18a25cb308712e549a637cc104e9222c4538df1ae1be32c6992a1c635c7b0e70bd2dc558a71d419c4894a13a35cbb0c339430cd50a92fc11a658d714a2f4b90ab0a3152738bb1ae688cf31c2c42c4db1a217c4885b93624c698b31c61fc6287516a2e44083d8bb17235c598a91a638c5794616e6486d85a9862dc4a8c518e2e45e9be1a236c718d30b91c61fc5b94630c5d87b1ca388718770e73144d8a7192394598b91be6085d8b31a61fc588d11062546189317e2d44094217227c528b719231c3c8711022445a8538a930c719aa668398b90b922c6484b936254548498cf1a62c4638bb1ac1a63194a39c1647396e0d66885c8e728c2fc3289b12a37c638731162dc518d31ce438678e71524885c89119634c648bb18e1ca2eca50a513e358469621924a85d95228c688e71f4164738f614a2243d83e93e126438d11ce4184d8a31a65e8698a50c92545c8e713e5983e84599e1aa4d8d31ce294394910612cc24c5d11a344408b909b3043549508717233c738bb0c63d8608b729ca106388717e3946784b873324b705c9126f86f8e711a2d4608b11a63889f1461be4a95612a3545b8591422eccd36415a698459b2136448c90d3284688810b22c4628d50751aa2b4468850ab3244d8d11626086085e95a354618b90f612c3b85913e3446291e0791d46485311e30c5f88318a2945689f2dc6b9ba0ad2145e8a115223c578b516e10a324318cf1662f4578b51462e4c10b72fc106328db186344628a13341d4cb12a08319e27cb30c128c3b8891422a4538ab16a2ec588cd364e1)
(br 114
(k 10 33 0x2f46b8db1ba1ba528b519a0bb14635c2484d97a29c3a8cd0cd2949918e21c5784096e19c378bf08913a2cc30cbd2f42f84d3a60b41d8090a61c4538751b65a8274bd2fc2a86694a0d2638af19e489961b633c4f8af14a18c4786110622c5383d1322ac5d9aa1b639c4f88b19a0be22c6698609d32cb70669b6248659761be5e85b91e1062744798a12e6a8449561326b8dd146568294c31aa186558529022341866f8d52d46e8618dd21c3746a8d72b42b46a8db18628c639160bf2f4c50c314a36c568b71ba31c629327185686109326c528ab03928c6384d10238c36cb30598be1bc718e61b639c5d8d51ae3a836cb51ba35c39ca71aa4485f8e314e5b87398a16e16e6e8db1ce2ec528cf1ae4c8df05f19e2ec6b8631022246686d92e264638a50e329c29ce70d70ea518ab1be2dcc33042f4334348a31ae0a4388831022bccb18e22c4289909b33c528ab0890fa2dc538991166a89f0cf39c3142f49b0c132c4b8a713e2ec738b715e6d8224c12fc26c738cf15e27c4588114a2acdd0bd18231c5d85693224c4e8530db2d45f8c51ba2ace328424c26cbd16e15e6d8479ce29436cdd0c528c438ab0e72cc2dcbf0e719636c538e30cd2dc314871aa37cc103f9962f42a8a308739c6686f14a19622cbf0df2ac13a5f8cb21421c358e329c38c658b3304c30db27c6b9521ce334538b517a37c638d51ae15a374bb0d728c39c6e89b1ae21c208a716a354669421aa1ba5b95e1ba31cc5063982354224d715e2cc3085999e1826e8a30cf1ce458df2ac3746b8ab106314e32c40bf2dcc119a2f4738599be2d416e5e85b95a304448ab1766d8738df28c1bc4487d19a1425e8e716a27c304ab3141c64987917636c4d88113e14436c719422f4d50bd1262143e8dd35a1442682f05a0d4568911621e437875102132388ab0d621cd70df1ce1165e86b95a27c35cbf1462d428c9314a31c4e9865c86f8bf0df2e4498c71c62845586f8e7156142378c50df30c22ca50be29c374e328c1acb30df24425c24ce717e2cc638cf1be608508c717638cd504996a2ec2e8971662f4528790fa1ce2487109a19e3a83e95238c6a85394218230c598bd1c62848d15e15e629966482e46e8569ae5d8af166304488e705c8ea29c3d8e71221c43e84110e1dc39c491e435c1726a9764183a96a19239c6b08515e39c418790b62a84f8b313a2b44d0c1284528678c90821cc548739322745685491e0ca4688332c126538b109a354378671965b84f99a3142ec5c8910f63342a86f09a6d4138b50b514c538c113a21c3748d0c12941a46f9622a4598d726c374528c70fa2b45887397233c2886507e1ec398af083284468d71aa2d4448c920439c578a116211a4d84690e1925c8a51821065b84993e1926284d8a60813249d0a11f4568d528c1bc32c8318233c5b8c70832e41a8638f21964086694a324234a318a619a213e2e4548b514a3744c8c51c61ec4387711a304538d70c517a27c3f9462b436ccb0c12ac2e45696617a588d105e8c11165f8a71b617219c218591520ec4286d14629c589423143d8ab0fe2b4658991a25b82f8b717e25c274a91722cc5287d13e13a3246b87513e1eca316a2ac5e85e982618e70ad13e2ac4b88113a2244c8518ea1245b88b142354588dd1b6679b23ac2f435cd51821ae3b86b9461664689f0519be6886b8d520c15e22cd71b629c8f0fe15e6285183e8df10a5c881096182548ad14e23c1f4629062ac4c96e15e26c5387511a668539921122e4648730a12ac468558ee2d4578b313e35c6297e17239c4489f11a274288970ad304538810c61825b8a52ec28c102428bd2b4628559ae17a5c85693a3445f9863ace1)
(br 112
(k 10 32 0x2fc658b708336c33cc91a228c2e4739321a25885f8cb1922dc6897a0cf2cc5c8ad1623546b93a6f9966e95a2c42d84d10a2fc5b86788312e5285f8ad14a3444191e19e2946b05f94236c3585d1963247f0db17e4081d4ad16e4a86798617a2c4d50d10ad1a232c7505b3743446b19e1963f8810b1294294c911c3545890e2642cc5e8db1ba4d86894635c214e334c20c588e30751626786a8d31861cc5187b16e4f8679162fc3545897a13a649d66589f17e22c318411ba1d65086f8c226c34c6d97a1be4284f9061be558a31621aa68824897294718698eb1be3245896e0bd17e6f8eb1a62cc8709d10e36c588d11cc1be658c91fc2f45f9ce35ca90568db2cc28410221cdf2b46e99e15a2e84089f1ac36cb70ad38c36cbf0e320c33cd70b728c37c8b0e319e5885f84c9be68834cb717e3446d97a17e1be658d1122184208a10bd34c2a8e31ba22c3987f1ae5486f9ce578698e31d62fc5e8a70951a22e4df1ce1fc6d96a15a34c5f8d70fa0921ae5b9961be458398ee2c421cbd0d734432c6b90628c14a6599215e152658a31a235c59067996318e31862e45a85b86791628c658630f219c6189713a38c850cf39c6e9761461d62dcaf14e1d65d8950d52f45a89b13e3445f8db196264c50850ad2fc2a87112e3ac248b50d61d4628e70732bc2fc8114630c2bc4888b07e2542dc850ea0ea4b86317219e6189b1aa7185b956162698254b12a40de578e718610a5b87d14a15e6286b8e72e4518dd2ec64822c851c61d4488b518a30c6a8dd2741c65796616e374738c31563243d89d2f41c6678e70a62fc5a8d50ea2a44e8dd1ae18610a678e716e374bb0e73142c4d31663247f05998a2ec5488f17a658df3042dc25cc30ee2d4328c91322944d88311a1d45e8619621b44085b8c32ec6e8508af0bf0863546e93218c4a8c90d230ccf02693a1dc5a8f607f26c6e87b15a2bc6485b9521a42a46792e1be3a8c336c274558df34428c658af3147199a15a2cc4f8bd09f2943688515220c4c88d1561562cc4f8991366f86f8d52c419e598df1923f8558b90d52b4a10c928c27c598ee0fe5a8c11761966282accf3342b46788512a2c45284284293220c488a93342b4628fe18a5d889136156438a116a38ca70c119e29c7184e92e1764c88311226c28ca110e13a5c9ae39cd9)
(br 110
(k 9 29 0x38c38ca311a20c648459ce2544f8ab0e725c6889d14e2b41866484e96629c214b912a294738718d12b424c688cb1a62cc9f09317239c2e88f14a344ab37c38c558a515a5086397a1a224c2d8e714236c6b8551162fc5e8c71a61cca90e30c90e332c548b71566f87b11619650838cd31845e8bf1ce36c39cc72bc38c478710c232c628db12a2fc3d8a712e1fc4389f1ce31c13e688e315239c1e8a50b22b4df2d404a9c62cc62996324df0cb16c2e8991162ac4b8a90df34437cd51722b4418931422f46b9623f8a912630c598db0e7254478510a621c39c2693218e348738de2fc428b916a18e6584a9a234c4d88d13a3146f9820a229c2a4b31ae1ce478344e71ae214409321ce344630c31a61be598951263a85396a1622a47f0e236c264a5093314648c708533c508af17e2747199a07932c638c317e2145586f95a1563886390e1ae5487b0c322c2c4b916a19235c678cb18e1844b88516a38ca30870f25e8388cb12e31c6987317e2d45e8411022c45593e146508c11ce6c84a8458b31aa3445c8771645f8588bf2f405e6692617c5b85f95608d15e2fcbd14e1aa628658872c42fc588aa2e4668ea1aa2bc5b8b12843346891e1a62fc6692e17e6382c95217a2c44c8c711a25c528a71026d84682bcb12f4498c30ba1dc3d8d10a32ac30ccd18a3645f8db20c2f421cd11b62dc578a917e364ad04597a30c5f8d10d123c2f4af19a2e42f46906510a254b31b6152588478cb1665385389d2d432cd927ceb)
(br 108
(k 9 36 0x29c6b8d519e36c3246d95a15a36cbf1362142f46188d18a2b46d89f1aa1ae4c86294a26c25c529921aa5886b94e33cdf05f95a3246289b1b6354e30d52ec66916186334648cf1ae36c2b86114e31c288b70ea26c719423443ac6286a9c635c29432cc9172166618c51ae6f8758c61062e4528eb2f436c6483d95635c628b91aa3ac7199a15a2f46385b9be2ac508c527c344658d71422b4598d533c2dc5589f1862846689b1a231c5c8a91b62045d8cb19e354bf0d71aa18c35cbd0872545385f9b6086258b109532c638439c61c636c9b0c530c3aca50bf184648fe07d14e264688d73ac5489b196428ce0f42dc528c71423444a8649aa30c6588d19a2e44f8cf0d10ca2245c86b8fa2344a85897a29430cd509b2fc3444a93216e30c9314e11a6785b99214a629be0d718a5b8d517a2fc678d13ac314688c31d633c638cb1aa38cdb1e45a86796e0742b8990be284558930f6254598b908b35c588ad18a0ad2dcd50d520c2fcc93ac2789b0cb29416e759b6234688bd1460f233c224c91962c430cb91462942c46b91a16e4d8ad1b62ac2245589b09b36c598b90d632cbf0d717a2ac830bf35433c648d729c2c45c9a26f84c88d15627c538d719e2a44d8db09e6685f8ab1922f45285395a16e628a11b6354689c61921a4438a518a2e4618d119e35c6d96a4e85f87198e36c6a8b71862f4448ab1be6082fce318a2ac638d712a2d4468c317a33c5689f1b6698e7)
(br 106
(k 9 31 0x2dc5589710229c688b10fa738bd0c61ec4c8a711e1b46897614a34c3e8551322e48b0d320c34c8519e32c2ec4d8910ce1cc3f897116294609b6324618459ae2840a532c4a89934c6089314233c5e9c61ce2e439cb110225c4885992630c718338911765e82ecb917e36c2c87f0b9162698cf17a2444d90a1362c4790b10e734c5985312638ca50b335c314c90ab0f2689be1661ce6987f1c61ce5e8698ba29c5b83098626c398a11921a6658d72a425c22c558df39c4186f91e09e6987397e1ce538678d12cc39c689920952ec598a71a235c3d8bf0aa3085897a1ce628a119657832424cdb1c630c264b30752a42f4598a5184589be2845d8d31964e87189318633c5f8b91821b4458d316232c4b8a11a11c635cbb1b65a8738b91922cc678bf1b630c6b84110217c508cb16e2f49f0e719633c588890e627c288c310e2846889d1ae2d45d8db1c6568698c10de29c3685d1522f46b85310230c598b514a17a33cdf1422746d8e333422c5e8c331c2d41a82e8fa20434c8b15a24c1625692e15625c6385914235c7f0d719269c588ad02435c8f047244668991860c30d4bb0bb09d3446186510224c568c51cc69c248a1116334638811ae418174c518e5b8568d109524c428d718a2845e8af18e1e4750b119a2545b8bb13a1b43e87f0e71622542c8096f41a9a718a2bca70830d12cc5d8c91322442eca50ab2b42acc70c70de478649ab1ec31c429861925a85d8c320434cb707f1763445a92e1865386888b1cc6106f9622dc3a8a50b12b46883c8d32443145993a15a618a72242746f8ad1ae2dc4484398631c334638b71ce53830cb31e439cbb27c1f4698a70cd2cc578a115a18429c599860ea3686997a07f2f46309d2d42dcc732ceb)
(br 104
(k 9 23 0x2d46085198a21c468d312a35c35cb90b72ac2dcbd1062b4e30732641a66b9623345483d83d9022b45c8a71ae1725b8c70b91ae31c578b515a7185f91e0e334c648c719a2e44c8c51520fa4796214e1c65785f1361f4568b911a678648d317228c588870cf0d25a8cd1ae5e85a8bf1ae13a5e85b9021cc588cf09d2b44789909329c3a8cd13e31cab37c284324c71323042d8670fa2b4628bf17a3344f8cf152528af1242f88d1c6176438468a10aa36c6193e2244086f11e1942bcc516a1d42046d8b913238ccf07195a36c3686913a3045c8c311a2d45494a146304b308919e2bc628a5182538608ad0ba194368711021f45e8a133436c5e8c119e34c3189f1865f8c73ac32c668669362942a8871ae1ac5389311a2643d8851562f4488a10578d63242cc8d16a33c32cc70b92f45589314a5186392a19a19c578b11322f4488931b61d45f8a72dc1641b4538ea3345e8d70bf0bf24c6989510a35c91304e7)
(br 102
(k 8 26 0x671a632c2d4b911e0ce5886f1221ec628c312a2a4538588d31ae2ac428bd19e314538f22ec2c432ca718a2ec518c90bb2f4c10b131ce71b62fc52819cad11a26cd30d239c5a8972c44a87b08519639c8110619e2f4990db17233c739220912cc4c9261725f8d70bd0db19cc90658ce538a90c318a24c5387b19e324214659b619e4c8314b91322c4648db186368629ae31c7937c35c678a311a27c3d8bb09f32c398658c12cc32c5187f0e22ec6094e1ce33c588bb1663046b09316632c5d87314e3b8738659662e45d87b1b61c4568cf24433c5992a1ce28c568a720c33ca503c99e5f8378b73242fc5d93213e29c4a8bb0b733c2c4c50d72cc5504f9963045d97a7585489513e3145d8cb18e1dc528a10d22fc598bd1b657835cb71861d629ccb19e2bc30ca50c32c46489917a28c638a91a64e8e3)
(br 100
(k 9 25 0x14e5b84e8d333c458db14a22434c850bf30c2f44e8fa16e5485f95a2ace31ae2641ecdb33c2e8910de2145f8bd07d0a527c2c8db0be65832cb91ac13e6594618e6185c9621b654833c5e9962b43a8db18e3282dcaf20428c639ae0be36c5b83e91635c6189b1762a49337c3045f8b716a27c188830de1a42d8b91a635c6389925417a6f8e30c11be2dcd70bd18e328608e31965a8578d71c636c558b51a65685c8d72642e4a50a315a2ec588af1c64186d8df16e38cbf3accf10222c4f83896e12427cc30af2c42045e8691964888d0a52ec5a8459ae1162d8950c613a54824cdf15e2f4549d619e6d8759561b65f8a73142fc638b915a3146b89f16e264579421a636c5689b14230c3a8b90f629c679661d61c66386396e15a2889b0b927c234234eb2c41b65995e0ea498a50af30424c758d30ce1dc7d0932d438c608db16627c4497a1d634c608b71224c87197e16a1e4498730fa32c3d8891321b46399e0e31f43594e314e7)
(k 10 40 0x1222ac538a312626c5789711e15625c2a8531462748912a718811521fc4f8851766f8274df1462943c8b314e26c4089f15e264cb0e32d431cb10214df0c226c4986f38c348c71522d4d30274b91661642e4b10b31c65a9be2dc3286714a18c2e4c70a928c2e4bb0b6224538d313e618659421be2e46599e07112a2a44d8bb12627c478a312e15cbd19e2846989916e17c4085e9963a83881f88d0df2744386510a25c4a8991367187f1461c65b8a710216c508b111e27c5a8cb0ea33cd70e31221bc528af0ca1b43084912e1d4df1a616437c6b15223c3b8a31862c4148bb19e1ec4d97a32c4089d13e174508b52b42e4529b60d32dc5685c9be31c33c719160bd1026f96212a2b4630ad0b137c638d21be2dc568a910218e6d8cb1ae448638df1ec37c5e93e17a1526f8811622786f8bf1963c85b8ad18e5085e8e328c5784c84595a38c33cdf18e176124679960892ccd70df27c6d96a19e2e44f8b71862fc5d8c716236c6590a0d332c718bb0bb37c6d8c31ae2dc589260a12dc6f85f10226c678b119617a23cad0e616e518619c635c428af1fc2e4638df0b12b4518af1c61ec2147115217a5f85c8f21a649869932204658d71d436c698639462b422c549be124408d710a2c4498af20c539ce0e728c4086d14e19c38c9113a2ec588b31be2a437c6990a2fc2e4cb19e1ce6b8db15a3e84a8e71020fe6b8a109327c518d30e718c35c739661ae3687391618e30c8d14a07f1866599e15a2ccdb0c720c33c4986b94613a12a338b332c568db2d42d4738d71b61dc388cb0b22b4850719962746b8d315a548739b50fa2845285d19e19e518418e32b44f89316619e1265a8991661e44686d13e126548639a62b4cb1b65e8718cf19634c63837c9513e5884f8e30d324c3d09f1c62e8538e613e33c639221be2b44989a18e3883c8d71321ac4b86f9622b48f0931ce31c6b95229437c6b8e720c2dc618771ae2c42687d1062b4db0c31ce33c6d85093a368498e3142558509161561964f88b1b65e8678679ae38c528db2d42f4a30e71be38c6b8db15a274bb2e4eb0478588950d331cbd1021f42eccb15a1765385d9260fa398408619ae368af39c39c5397e1422fcab0539ce5c89b11a2745986186196236c568578db19e468568c311c39c690ad2cc39ca305799e36cb50cf26c11a638db17633c9705898636c9d07d0de2d45e88d15a2bc6d8ea18e39c358bb2e41ce1424698e33c3483f94e2dc3897e04d39c2fc590ea2a44d8b119e2ecd338c32c32c428a12fc2c4e71a619e5e8ab15e12a6d86d9721b64684c8a317229c589ae17e528738d72b4599d637cc10529c62ac4486f0da32c588a305a9c6678b70e335c34cbb15a1f428c6b8bf1621d46997a1c6264a90b630c4f89115e0db2cc2547b17628c36c8f0d21525e86507a1bc3889f0da34c678b118e19e448618fa26c6b82f8890d22c4679721a632ca50d30d324cbf0932dc2ec5495e6f817c670cb06736cdf0491e42a48b0fe2bc5d8e315618c5082d46f97e31c578ab30437cb90bb30ce70db29c31c294e71ae38c588a903c8b137c5287110e2547196611e3a8d30c62ac4684a8df08f1626786788f38c5c8679862cca309313a39c698e32b4538678e314e2ccc10df0e324c538518a5284b73acc5))))))))))),
(br 117
(br 115
(k 8 25 0xb318e1b65a86a9a216a6785188b23434ca90db0d52cc9d0ad1aa3f86893e1d43544e9761be2b4790d51be344950d52bc538568751425c84f84e9722cc568c714e658598a71765b86889d2fc23c658a30c62bc5588b1662fc4387d30c1a65384f90e13e6b87911e2ac2e87d17e1aa518c31be2b46298218211a5c8c516e2045a8ad1866682f87d10e20c4989b04198e5683e99629c6d89513e3546b8af07d15e1e4619760b24e86296a1be27c6b89313a548cd09d33cb10770a334c3c87511631c2fcdf1623344389d12a27c608d515614620ca703c9465d8c52f41aa5985e946304478b90b132c5b8c519a2fcc9)
(br 107
(k 9 32 0x6089d1ad2e43385d1be204648d50273145d84589d2846b491027334214b50273641a43285d0b24d86c8c519e2ec4e8950e9354364b519219e528cd10410a5b8ab0b927c648810c5364488648813342cc6f9aa1b25a822c931425296e27c5985b92a31c4585697e28c274ab08b2841825b8d62ec29c4590214e578649be35a314254df35424c7488515e28ca50852d42dc9b73c2f0fe234116748e30e337c2986c8da17e5087319a3545d8fa12a2346087f1926d8830b519e22c6687d18a38c274731061fc1f4bb0e929422cc70c51c633c6c89314c648db0910fa5c8d30c91a622caf0d316e4282c94e0a72146d9821c62bc429be2d8498cf16e3a4648579821126a8870c92cc5a8438e93642dcdb0a115a34c608da08124c6c8e33342bc5b8d3214354bb124334678e31b2182628ad0851b22249b0c531c334bb01898a5585d9aa136314569260579265b87d1765c8428af34c630b51162346a8bb10e26c6687f1a637c5692e16a2845b8af17226c608d315a6582489516a17c5387d0491fc528568b2092468cd1c63141962ec318fa2d462942588ed)
(k 10 40 0xc62846a8831ba23c4d8718c927c304274c90bd29c4488111e11a718e91422c4708d92bc37c5e88f0b62c4568d90a6194748cd1ba29c7b3744887111210c2c8810d21545c8e91621ec5a8e11b23146489d11e354668a10ee4986e8d51923145a8cd1a24b8ed0ed1cc37ca909d089192688a310a38c354c509f364016628d11aa324970e31925485c8871464886e86a98a468548d918a74824c6c8d12f44485698a2a46f89e17a3546287b192164950dd1be314730e917a3046f94e3b4ab0579aa17a6e8a511a17a538e31b21aa6287491e18a708459be1425486f8e32e4588cd1923b44b8fe09d314384ad1da1126f8dd0a91da314d514e1263b45c8c933413e6a8a92843246a8c519a1b476916192748126568c5354718e91726c86289314e364768a11aa5196e18a18a2dccd0c9304314d50ae0ca4e8a90b73842748914e16e3545a8ab19227c7089d1b40f2498e210a3548d05199a488539a21a2508234cd16226c688a137429c354b71ba324a50668f22c4224c11921cc6e82e9c2438629c61a25786a9be3b4b30a71be24c5b8d515e1aa748b91ba1922e48f0d92843246a9661ba588a90c51b27086f9c616e37c5e8dd1522c4508ab0fc354628731d22243c8dd1ac314648dd294314538bd1ba2949d0d51d2244548a10de37c628891c61b45c8c91623846e8fe1aa18a708e9192284718b91a23745892e16e668ed2ec2b45b8e10b32142c4e90b12543d8a10913442545b93a1a23a4718d90ee3745686c9025e821cb717a37c599923b4bf0b317e28c354d10e91fc1266e8d1294374af0d115e3646e91a19a608294931b2224a70791162bc608a721c294629721a233424cd52b42b47496218a6f8528c538c37c688b11ba334748d514a5d8568e307937c488bb14e304a91da6185786b0ee2244b87b0ad1a2458690e62a422c831c223c22c578bd15220c479920d62acb30c91c2588a70df2fc5d8588c51522ec5f8a716a748598a51be38424cdd0dd28424cbd068976628648e21763e84f8d229c588589d23385e8ad2e47698e12631c628629422bc598588da1aa3b8588c5214354a30b127c13e6396e1625f8a706916629c588d10e62fc950ad2e43145799217e1466289f18e1a42b4b10c51fc384a51723244d8d51825e85b9c63b4d306e8d514e30c6996211629c3a8388f23a46997a15a4b83f95e1622b448879364254c10a119a598374ad1dc2b45089514e5b8b90b31b25485e8dd15a3845c86931c364c90cd1622e4508a918e4782c49f1ba2045c8c31922cc3b89b37c3a4508a71ba30c308771662b4638d91825a86f8d51522e44d8bf1ba31c668b72ec364598690b22ec4186c936284608b10b72a42cca70e137c5f8b5095324354710bf14e0e46497a0ea2dcb91a64e8508a710230c5f86395a2dce31da6581e49d0e12542e4cd11e28c2bc8d18e1b45a85b9b21742dc749421d25884684e9c25d8748830fa30c4d8c116a204688e10ae29c638b115e528538d112a2747186f98a2043a4a110e18a5884b84b9d23a8c71761425a83d9a6364bd0b712a3047497e0ce3846086f0c23643c83c9622ec37caf0d916a384608bb27437c9b0572e42747709d2dccb1da6786f8b71b225c4187715e1826e8a708531c468a306b2b4204688b714620c6f8a71a631c6491e16e5086e9761be618648a91b2284428951823e86899e1a22dc4d8c90ea6684d88312a3346397212a2fc4e8dd1262b45d8cd18e34cb10d116e16e344cd19231c5c8578b933c24ca908515e608618b719a274bb29412a748670fa2944587510e174608539ba12a6988113a14e588748f62845f85f8a52b46397a3b4db)))
(br 115
(br 114
(k 8 20 0x2dca73046484d9a22c437c890a723c30c8b0c12a45a8618991822d45488b24c4e8cf06190629c5b89319a3744e8b111e31cad0d11c22dc4586397a1f42249915a1be548c128c304548890a71c26189b1622d45189116e33cab0c709911e28cd11862a45f8c92cc1a46889b1565084d8c314e2f43f8a30b72842dcab15e1364c8b336c29c1cc9d18633c30c568870ea598678a614e3e83a8b32544086896e13a2dc599061024585a9361522dcbf0c91165185698e1822a45a8ad16e28c61956099152478cf0d62745a8c315a5299644942628611ba2e45f85c93610e3d88b1261364c8af16a2cc4e89519e2c430cb70b732cbb)
(k 10 35 0x790e92bccf1963745385c9a21622e46e8571aa164768871422346b8cf15e2f49d0b71962842e4af1d22d4628dd2ec33cc30791a2368e333419a5789d15a294718a90f22d41b8d528c45889156688951862b46688319635c1d4a50e12a432c870cd2dc24c990731a46a86b9020d71cc688cd2f42f4770d11c24e8748e119624c910b90ee214548732fc24c4f8a9324344658cd1ae1e45c98a1162f4628990c6324b50a713e13a458c9152768648479963843c89317a2dc5f85f92217e4c8b513a314e30c317e186538e310e2f434454887374344d709d38430c890d73146a8748a710e2e47195e14e2aced0e90a513c6b8b510a2e49f1923f8458479c62bc768cd0e321c558a70ed2dc194610e31cc27cc90c92f4448c31ae354a30930a92644383714e1a4218629c61263b8791862f417c708d703270c3d8691862f4a50991c238c3e8cd2bc38ca30bf1aa21c658b90f22bc1787b27c254418891265b84f87f1c6768ab1ba5d9821c624c1d8b713e0e65f8c319a1c67484f99211638c9b08b1826887687d1d23345e87328c28c648cd06e244569521d2468cf0911963443a8dd19a2b4418a919e4e8748ad0d2144678651521f46889d09e588e10c916a3343a8891ba274568a513619268838cc130c344b10b133c7095e0af3a4768519822fc2885f9922343249b0c132c304c319a33c7091e116274748e11862a45897613a2ec428489d23345a8c50ad2945585f09e3446e8b7284c70499da2c47189d1c214a6587b0cb2d430c5a8a513e2e47094618e688638cd23c2dc578b11720ec708cf1ae448d50cd18e28c5c8b71aa348638cb1462041889f1aa2845c8e31c23247f05099a628668e32b43a4658c318a3244487b10a2d46b8a10c738c334ad0e32745c8e113c33c6892a18e38c5b8d52f42f44f8c915e2544c86916e35c388c32fc28c5b86d186558718bf19667c4e87498a2bc6e8c907a3844a85b1723546b9521d22f46286d1ba2545c8af1aa5d8668638922dc6488917a344558368cd3a46b8b51523848b182338648569122a45589f12615a478c30f21fc578a712a2344c8b914221c519b60579d23446e8e11920ce3a45a8ad2845486e9961d25d98e1e4344708af15a2d4a31da2e4618db1aa2546b88713e29cb306d19a28c2d4e31a231c1125a8a7186254639da0cb324529161023047188314a244688c724c5b82445d9da5585d9aa1365984c8e90b33543888316e30c638a50a7324354ab1ae1466895e15e134648ed36c172538609262dc618769662242e8af1362ac38c9118e18e748d505d0ea2ac599a2146354db23c30432c6491e264368d70b52cc258a10c92dc4d85995e16a638688b52ac6d85b9c64f8408284b528c4187b0ee2ec598669aa1445599e14a334284ed16a31c658d710a2ac4c8559662dc2bcd50cf18e4d853972568568489461cc3289f0c713627c890a315a608609ae15a5c8609a2182308518c32646d8bb05597631c668db1465b84d86d0fe12c479aa5e9a61362c47088914a19a468710f617a2cc7488d0fa5081fc791d41e47491e1864a831c792fc384a707919a4f86396e1363a4850b30fe2c46e8c518e358678e92442ecd507928c438374b10dd30c708cd1063a48b0a9186186458e92ac29c124b917e30c748b72bc1727093a0d222c33c79162204538bf18626c30c730cf186598458cd0e61d4708bf2543846b156658568b90cf23c538cd0b21c46a85d9361d2418991962145989f34c2a4569c10e61dc3f88717608c2d8ab04e28c578a716223c4f89511a2844c88936cdf))
(br 113
(k 10 27 0xe91ae13a518ad1da1b65f8499223142e4498649465e8568e918a1dc810af2943a4518cf1424c8479861862bc748db2dc2845f8af16e658748a311a2dc971c26387910e10617a618c71963445c83596a1a2598578d512631cdb11e33c30ca718a15e234538cf17a314e908f07d2bc7086d28c28c6d93a1b62f4678ed06e314368679c229cad09319e2d436caf196274bf026c9333c658d50e22946d8c3324c108b0af2ac2bcb717a1e46e84d89114a658578cb1c416a2844888f132234d525c2aca70db2242f49d0a117a2345298e15e518b30c11965f8508dd0dd2f45f8b515a628468811722fc4d89914e6b82f87497a32c6085e932102438670cb3146388316e194c30a314e21c608ab0ee156234a50cb14e548b916a30cc939431c648d718a1722bc5b9aa15e4d86299618a6185785b9ae324bd0e51865a8639da18a708214578a1394ab1ba5d8518d71762dc578e11b6314358b519e30c688ed0fa32cb105c85b9923a435cc50d72fc5d8508d712e4886499e1ae6886491e12e3445e8c9294618e131c3c8dd1623b43b8871664f8768cb182384688b91ba1ba134d50cb15e354608c71361e4518a72943b4c904d98a3749f0d51ba5b86589f19e16c354af07e14c33c6b192284294b10c53b4538b504923c5f8c11b42dc6e8cb146324478b50ed304224649aa4282e4b735c729a61222ac698e11621cc4f8c50b517e31cad0629c23248505b922384bd0629c2324698cb16227c830c718a29c5f8d3284244608a91362644f88310a234648e51021d44b8d51b6284708d321c27c4c89d1121ec4b86b0c628c548831362d46d86a94231c708fa16e6884e87d08328c4988918a2845988d35c16a2fc4895a2c42b8771261f44b9ba6c8698509561626e85090e25c284c30c303f2bc7d0558fa518699121b2374b70b10cb3947694e1ca30c768d51ba4188d0a12d44e86c97e16e5685698e13a6785f86a8a515e35cab16a0e22844c986234224b70c333cbd0e517a3546187b0992ec4086a9422a4538cb15a196638a513e5c820cb51ae16a4885a9361063e88f06f1fc26c5e8ea31c2c48b0c72642bccb0af1c4244d30851965c9a23a4df)
(br 111
(k 10 36 0x2e4d90b13244085f0e62f42c45e98e0dd3446b86c9021a43e85717a244728b912a5b85e8568459a22dcd910a1c42b87b1ca5f8b514a17e35ca90d11ba114408b91ca3b45a91e0b91061f4d10b72c46e8d916a2045295e172344cf06895e0d44888119e35c394b70fe1ec5889f0d72742fc8f0cf2942fc678d716e4d8678e210a3e8b538419e2e42e47b16a708e51621726886c9221a2478649ae0c9384810cf1c4368688e131c26ca50813b426cdd0bf1f45094e1a231422c4799217e4486490e20c4c87d09d2c42fc8d16a13a2e4e10e12b42e48114a142324d705f1b2678688d91724f8688bd25c324588cf14a1cc408d71c2638ed1aa334a31426a86c97a27c248690e21041984f13a264588e10af17a688b50ea172568a716e374408c70a12942e4a90e10892e4689a5132244358370be1d44e8c714e3b4438689b215e548ad16e5f86e8ad12202c1888505612c478a91ca2d45f8e11aa184408a526c38426c7095e678578bd16e6b95614a1626e8ed1222bc6783389d15e1e4528d52e45a8578679b270825cd9142518e51ae598648729722f4768e11561a26b85c8ab2242545589b11e28c0f85b0d2394768bd1421fc528c51cc344a713e1565b86b9660e12f4628ce156254548a31da2cc3389b2fc6785c8e10d12fc678c91521d44685314e294598bd0ab284264d70ab1ae5b8ed2bc0fa2986b1ae1a4338a11663145c8a319e3b4c71ba5d83b433942314354af0c52f46b85c95a33c2ec990b91423c8548af2cc2ac4b8b32c4254628bf1ca2b46b8b319e488518990fa19c3a8d719a3145a8a919227c678b116625c558fe15e6e84f815962284318468be11a2c4790b92a4354a319e2545e86e9566c86c86294235c6a87f1763946788312a4d84d85c9422ec5185710625c458bd16a639861b23843d8d70cf3745c83a9a21ba2e46c8811ca2446288b1ae1dc870d1284274bf0791a21225188317635cbd09b15e2d45c8c517a3445f8dd3242845e9da19a3442046c9ba18c768ab1661666283d92a31c549621c2146688d90c22c4628971422e40fa5284509a3744786f1426483c8960ce26ccd0a131c294d70d91627693e116364768451ae1dc258af0be3946e8b519218a2d4a1097334599866581ecc50b1354418dd13216e598d11ca15e2946e8b32ec3145c8c316e374688d60e62cc728dd2b432c3446b1aa26c598e52ac15e4a8a123c3545986498a374688e50972dc750588992f46586e93e384728a11a217a2cc589563247f07f186374438ab0c22bc588b32041cc5985e98a35c6e8e50d12ac214d52242ac324a1172344a70648892bc2b4bd33c2945584092a1cc478770f21642f48914e142598af0ab2645f8588bd142569da6986c8bf19a0e43f8cf18e20c2dc771aa23c2e85116228c4f8951da2644087d14a1c4598bb07312a224478d51321022a4b30b31fc3e87098e16610c5494a1a6538bb1ca4284d95630c2b4264cf08d11e26c378711161cc3b89f102214c912a3b46c95e1b2324588c519a20ccb05892e294768d50d514a628b310a2b4668528e518a3c8668c9364a10d910a1c2678cb13a354669a26d8e9)
(br 109
(k 9 32 0xb71523146e85f0e132c12e768d128c25c384b726c3a85789d2b46b85297a1da598769aa324cd06713a3a4528990ee30c4197233c2dcbb0418cb15a2dc5e8cf12a668bb11a2e46a82f1d2248668b90fe2a44c8971461242f89b1ba3a4610b70ce4f88b1122ac19a428478d119e2b43795e2ac5e8d712a16614a6b8b93a4498599ba1724c8cb192354619821822a44289d16e18c408bd12a26c6197e1922bc6b89d14a26c618dd1c2638314e912a2dc768871665386694218a19a3a4709461d424cc10b12641d4c716e3242acd5050946384bd1a218a5c9a61962e45b89f14626c548ab08715634ce91762845f8d13643544b8b31422242ccd70d731c32c5491e1ba538b11462ac2dc4c88f1122ac599c219a2ac598cf08f2c433c990fa2f44584c98e1326a8dd26c5d86089918e2ac448a317a2cc5494a0de1e4348a31c219635ca91761365b8709b22cc628e618e1cc528930cf1962f4539461624b8709662ec6c95e19a19a5e89911e19a6a86a90a1466087098e0fa4185495a18e4e8639122ec5997217a314608bb16e0dc388a919a2b44184b99618a538a516619a384af30ce5)
(br 107
(k 9 32 0x1da112728ab1663145789b1c22d42ec698699c23146c82f0a62344d87089216426c810d922c5987294a1da3b8cf28c1c2578bb1b4384e51da26c5387f0c71cc0d86c9162d44b8b319e294a30d91dc2086d0ce1bc2b19a324324314d919e4187297e071394a10588c317a374e516a3342e4568b53b43749f1563246c8bf0cd344990e518627c6e86912e1fc528710e51365e86c95e1b2458d30ee314648cd3041c2294569ca2f45a85699a14a688729361c26e8d91920dd384c10ad27c850cd1662e4618dd18215e708d3142364b70728e21767689f1a63846c87696a0fe1ec378bb09a21c5789f1562e4698cd1c23646e8b7264254568af0ee22c6289f1a62cc6e8c7172334c10931323146e8c31b24d8699621b26499606f0bf2e4708ab16a26c508cb394628b718627c6e8c91666a86397a2142587b1123742a89719e1cc518b31722fcc10cf18e344611562c422c7710e204658589421da4983388517e2bc458fa1ba2049b0a52542f43f8c31623445a8b30ee122459b216a344990a10920fc3285313215c3889510e2f4398b31aa3743b4b90d9224688cf0950761b4459822fc558a52345b83c8af1da2ac4d85795a24c124950fe2fc298771162645b8b934ce9)
(br 105
(k 9 30 0x15e5e8c116a30c5b8873844d8bf0e22a4598c70c228415a6a827cc72d4548910ee2dc4a8a510a748a315615a4b8c25e9061ba30c9f0a22a427c619162cc2a45989f264284af09f186438748cb2143a46b0e9116284ab0c31d24a8618a12fc2f45489910e16a459460752b46e83a986106458a312e1cc558a612a2a43a4a11dced0b51523642fc658ad3a43649f1862f42b4891361da6e8b712a3043742fcbd38411225ced18e3c92615621c4b89f0ea1cc578d916e3547089b0d518e254bf0489da5e8b32c41266a84f88738458855142144598d91561b22843a8733b43a4b71ba1623c86a8ed1ba5f83b4ad0ed3045182f0e21bc3d8b31aa2bc5896a15a284bd33c2ac5710a16421ca117a254148510d20d24986716a1bced19e19e3c87697e31c3049b0e9354618dd1b26286785694a30c6a8569c22c45e8dd05f0da304589da19e3a4b71666685a8498749b22bc3c95a28c5b8cb10a1ac2d86794a31424c5f8d90ca32c3f85b11e2dcc10e92ac598cd0439162cc2d8b1182334509da5385285299a33c4787496a2fc598890b71da4a8304ed19e1bc6588716a25c5b8f62ac2543a4931b2304318b114a2dc418cb1666a86598a2f46e9761b233c768a318e354c90730bd0892bc668bf3845885b94e1c22885e94614a27cc10892cc558c7192688658d517e264318a50ee29c638c51b22cc3f8bd192344448af1ba5c8e5)
(br 103
(k 9 31 0x923543845f0ea24c358ab11a344508b73645d86106593a1b25085f0d9154318731021ac3c8c31062ac5d87714e1b25b87d3b4628a51466c8c911a2ac2c8831522fc6e8711aa19c3d89f1661ac618bb18a2c46887d14a5a8af1360a510e254348930b6274cb0a128c2843e8dd1ec324658ce12a344b705a8be1d46e8b723c2dc4685d89d3446a88f1ba4d8438a51363746892e13a3644c8891262a4518b10f62acad0d13141945a88312e1d4c30a11922ec5986b1ba26c3c8891aa2c4bf3940a92fce51da15a528c31c2254628528d505e1f4438ad26c5c89d12e1dc2fc708a51aa2e45a8c51242ec768e52dc294af14e344c10a11a23b46e86e93625c5a8a718a2e47089f31c24c6e88d18a2fc658d11aa2c44d8af1765e84987110629c5b86095a3146e8b11761b4508b31aa3645c8b517a27c5199a14a2843247f1321ec3c89715a26c2bc5b8710b62945d9522e44f83b85e90219c184a114a25c5b8710d62fc2c8568f61425d8a306327c5999a1ca688618468c926c5486f1723444f8bf1da6085e94e15e16c508bd0fa27cb1028caf1aa2e4728cd2843187b0e23044b98e14214a5d8af1622e45389f32ce9)
(br 101
(k 9 26 0x17a3444189b16a1bc508dd0bd23ccd17e7487495e21c538748b514a2e4648bd10e2844e897176628ad0b514a1a45989d15a17c4f8c32a4374ab1aa28c13a668bd1a22045988b0f62a44f8ab0cd09527c5689915623c3c9b2122274549261164385d97e708618d90652d4648d11421f45285f93a10e3443447d35428474936166324bb09d1d215c408d51dc2cc30ca52b43545d87b17e3784991e314132324970963342d4e914a10225cc30a52b43788f1aa5e86689710615e748d90f21ec618689661bc4c96e15e24c3a47f1661924e86d11e1aa568a717e1ec61956728394b313a1ac458bb17a12e7084d97e2e4628dd15e344c10548bd3344d8b9146294608af1a21366a8749b225c5a8dd1c263831ce90dd364b107497e14a5b8b90a52f45986c9c223c2fc9f0d1304394c50e51bc22c4892a1b23942b9062c43642e4c118e1c43e8c510224c72956172384558c517a354589461c22944a8b12ec21c6c8d515e5a8688b51322f4588ab0ce1643c8e91722cca108b30ced)
(k 10 34 0x609ca2542f885192364588708d928c5a8a10ab344668d51523741ba5c8cd0de1f45d8729c21c25886692a1cc374c517a224408a10b928c394a90931c25586293a17a648599b21262b4508d9192224468c51a22cc6e9aa2942f49f2dc384668dd0a32846c8691721ca6a8c917a27c2c87f1ec36416e608ab15a2d43d8810b63446a8a33842f8a70d52cc344dd0fe3348b0498bd1ca2d4588cd1523644887b12a2846a9761c2688b9156374770478a51122a43f8a7156384598a1394668d91ba578264cd0ab1366a85e99219a528448af3843846c94e1a23646696a37439426c4699a19a6e866932106488629c21dc508c91a21b25888914a5b8728b510e2245385a95e2b44f8691222947085385a9266885d9421922d4990e53642bc1944f8e52d45c8bb1c2364608ce19a408468e12ac344408990ea1bc708a711228c2acd91922945096e2c422c1263c8c11a20ee4288715a668a30b5364648891562945898a16a334d52cc2346095274829c5298213e6688311a19a518708cd2441825193a146588dd0c113e2ec668c90c62342ec6a926314244334c5214314558851cc354a50912243a4274cd0d519c44942374b30890a73a44f8668c92cc384519721b24e8a50d92d43346892a1b26e8324891a23644695618214a458891dc364a10669d22344e89112636452872956344608dd354af15a19a12e608609921ec468669660e6518a90b325423cb108d0f21b42f8e5274334d50c117a3646a9221b24484e9422b42ccdd0e91b23444a88d142274728c51ba5582f4cd294334608e511228c708dd1d2364af2dced0e11760cd384458770fe2d45d8631461ac568334e1214328d511e1bc5598a2e4508a919229c5e8d1026c26cdd16c5198a1b46a8d117a2843386a976264264af1721ba3e86f15229ce913a0af1423445d871334334430cd6642bc9315219a2a8668f21aa4e84996e22c5a8ad1121bc3e8ab3b45884983b95a10e598a31763443b4c916e1925586e96223c5e89b122304d90ab18a3845c8b71221724d8bb0c52245a8af09113a2043488b0932ac4487f0e22bc4a87b07b324358bb16a6a8b30e104a8b938444926364628c9304182708a916e3646291e0fa304e90b30b73a4508950a2314cd0b91263643c8b30a92dc4a8b11162d45e8c9374e52fc384628d51721fc438a70d52dc5685695e344508a50e11aa5f8384c12cc3088b0890e12f46a8dd1662bc5a8ad1060fa324708d1304508b114a2dc4c8bf3a454819ccd16e28c548bb0ee2245c8811561e4ed0c51c20c66089916a22c598d10ed3242e4304e11bc1f4830931663146c88b2341823a43c883136314688be4b8748bb1722cc5f86b1da3a8498c11b25b86c88d2ac224648ab0ea2a45b8d92bc528398ed1922fc6299a729862e43a85d0fe29c5888d1823546e8bd19a1a25284595a204354910fa0dd324bf0dd1ec324ab0d11a4344c50b91ba294bb394548d912e2d44f83b88f18a354354910832c43346b0bf2ac234579661b2448548c5214394ad06f11a3d8c10e51563348b0bf1561cc6c86a9223f86294e25c1fc448a71821a4b507111a29c6686096a2dc559921163342e4e52ece906c9221a23645497e3745686696a19a5e8668d2294478528dd2cc1a24889311a3a4548bd1b2578688cd1ca11e748a52e4ed0cd1923446a8dd1b227c3946c9d225c1d26a9426185e84c9a22341f86914e1943f8bf15630c4b8a51aa164648b515227c56936384c7)))))))))),
(br 118
(k 10 35 0xb31ec4185096624c528bd16a1664b83d93e2545c8710fa7484f92215e36c348450ea24c3f8e31923844887b1521c4c30af1c65385788118a2842989f0561d4388b90d6214718db14e30c8f1ce3445885787716a1b45e8c512e29c738b31522c4718d528c17e688e11222c4478a5106324718d52642ccd716e6684e8d719e36c508e114a2fc4c8c50cd3443687315227c3f8e31ba19c3c97632c568284cd1ce2f4748cf14a1667089f0db1ce20c7186d166144cb09737436c539a219e2cca90e918a11e2cc419c23245c8a50dd2ac6586b1aa344718268348ea344169b61a27395e09a21c134cb35215c388b313e374748d114a33c32c3a9c22b4538c91fc1dc738a51c233c558c90a73a4688751ba5d8b73042d432ce70cd24c4c8cf0cb1ce3384e9561966084994e1966b87484e9961f4608c319e5c85995a0431726585d8ce38c4986911e3046b8ad14e30cd10d13742b4588d11c61b45a8e9196428658dd2f424c468cb1ce2f46e87f15a16c3488516a194558e62dc7098e1821262d4cb1721ba3a8659d22fc568c50cb1d238c5c8953542ec6099e1aa4f831cc11762b4749a21ce618578e70de648659ae07f2bce105d9a238c658d515e1824f8cf0cb254374d70c1384304c918a2fc610d11ce32c7089f1aa314579462dc35c618e914e38c278c5196284578e1192428578e91ba33c5b89518635c5a95212e384738bf102214618d51726d91618e18e2943896a6743e8cd0e923c23c8b18a1d2558748f614c39c36c588af05e20c890d221c3d8610be33c6189118e518679661625e85297611218e5289f0e628c3a8bd17e1f4508af1761ec2c8b332c1ae658b119e1a4738db10e2847492e1162245389116218a5d82d8bb24c5a8c712a39c5e95a15a6e8638ab12a314598dd11e2b4214a110e08717e6594a2ec38cb10b51b438ccd0b136c9907310a25cc909117625c6d8c50e72ac3783b8f62c44f8738e21426786d8b119a4483e8c516c2cc611d21421d4308810fa16c5d95a11e264c71ba0ee4698269817cd30a922c33c264d31d23747d0dd17e5086591214222c6305f1424987b07d3445a8e70c115a32c518c70f62a4538c917a2cc7390e0a121c5a8c11323241a8851125584a8b310e2846e8ab1523446388917a2d47394a09f32c328dd1d2234588950c228c638c10f629c5e83a9562847397213e2b4468b10ae21c5e87b126224508b916a7085c89f17e2c4688e717629c3c99a2dcd90d315e12630c749421c64b8750b21fc38c871aa29c588408a63424889f0c60f42b45f88714e2a44e8af36c1aa2c4db19230c4e8e312a17c748d61d2244830b33642c4509721923547184117217e6c8d714e1ae598e922c0ec5e8b517e3a45c94a18a36c648e90a91666187f0e922c6c86197214a5f87496217a718f60b32b43d85998a3245485d1c63a4369761422d4588d910234c748d71765582f8971622d4468588b236c3a86998a30c498730c51b24086d8d920c36ca11661625e8bb0bd35ccb0590ab22c6b8830ad2244683d1763a4c716e6f85f86f1a2324508a50c6234418d90c10e12b44f86b0ea314bb0c9244384b50c51a2658648439963445c8d9254234568d72cc2945a8d71926784a99a1a232c7085e9723245a8cf19a618518c71ae2fc5985709e20c5e8b515a33c6f8cb0bb19633ca11aa17e6c8cd24c5b82fcb91be35c5d8c31c23246082c88d0f6244cb1b219230cb30c11c2638b72ace5)
(br 116
(br 112
(k 6 27 0x5e8c510e3443a8a914632c2bc9d0fa2ec418a10e729413a718750ca2345285f18a608439723242ec8f0e72c42ec8b0bb27c38cb50c130c344d30b116a314b31b6176538b7)
(br 102
(k 8 32 0x60902628550d618a4786506a18a4a85d8af1c4304ad0e320c2c86791217e39c678d52a42a45f8e313424c9114a1ce184d90d52e42fca10ab15224c2a8e7176294cb01b91a09a5f8eb1a42bc5f8bb0e61fcbd08d1962bc728e70812b42585108d21c358b91c617639cbd0cb21438c4d0b31ca5282e8e320c24c598a308a2ec4286b09a20c3d85109621c5e8d21c62f4cf0ab3546f0b314a39c578f20de15e629ba0ce1bc579920e233c970678ee23c5d8e70f23644f85f08619c728eb0e21a46e84d1223542ec2ecbd1923f8890ab234234549461d627cc518e38c7d0bb136354468c5196394d306b12a154578410fa1c4648a917a39c2bccb1c631c6996a10a13e658730ee1543287f0da0ee5e8a90b32ac7385f90e1c44a8e51c6688b7)
(k 10 32 0xc7196304738479722f424c9717e12a2a44f095152418468d21ba254729021223042fcc71ae3ac6c9121823945f8c71aa36813c5f9523a86b93e1ca17a5790a0831722acc117e2447295a0d721c4f8d510a28c578bd1ca4e86c8e517e1cccc891086274bb05489f1b232c7391a19e6e8349721ba35c870a91ca364569261b21b26b8e72f4294970bd1ae2945106b3542744088912e3ac718cb0c135c438ad1b22cc5d8e726c1966c8c70d73044f8d50d725c35c911d432c6b8d52ac6f0eb1ca2ec328d70a225c609921e4142728d908d1b27589117231c26c5292a17a3486390611a324ad0eb1b22947192e196324ab0c71d62ec5e8cf1726a8294bd1722b4418cf3742bce729c33c6b8739c6324518690ce15c284d50d6214354eb1761d6478679ba1d63a86797e32c2ec5497a15233c5d869192304569ca1ca33c3f8bd1c625c6094a0a72941e46e97a35c508c71aa2cc739b26193e6e91a17a6c8c10d61dc4885d9aa39c354c707f18e5f85591217a2b46c8c11aa4085f8cb17a2d8528d52742b45e9ae17a31cd491e1ba304528f61ae2fc658c120c234759921422f4758509823646488f1ce4d83882a9d6234638d91ae27c5684b982294750eb1ca2742eca11963046c9721ca3046c8cf18e23c738831ae548538d51b219e5287290631c2b48f1ce1b23749b07292a648d730c2fc738d711a294658ab0cf25c648638b614e5c88f1aa718fa18635c538db0eb1826784f97220c3acd506d97a3486b8a721430ce50eb1b22e4cb0c32cc394e30cf186304910e532433c659621ae638538d51b42e46e85f0b636c3c8830d53ac374d908338c5585d92e1926385e9ae1aa35c5e91212e35cc11c429c558c319227c588d72b42bc758870f236420cc30ee17a5386e9761641f4529521824885d1b62ac638ad05098e6a86b9c63247f05e8d93046585c98e3249d0cf17a17629c618b3364718cb0b919630ce50d936c2f46a9d61ba6493618235c2f4cb16230c7186c8c33942f4b903c8ee35c2e8a514e38ccf0eb1ae28c6198e18e364558639ae4e86e86e9ca3ac538af2cc29c728dd186648568c310e3646e8e31b62e4d52342c4608c311a32447897146354538bd15226c579ce45831c5386c8b927c31cd511220c394bf0ab23c2acc10d528c5287597a196488930d936c1bc30ce5324738be154588a90af0dd3ac48865848966694518d530c3948f09f1bc2e8bf0cb2f4244db0cb2e4174c10bd2c43acc91ced4831cb90c739c618a538c162428cb15218cd28d514a16c498ad08f364758e71d411a758e30cb30c498a51621ac6a89d1ce15e4f89118236c3ac738d51b66391662839420ce32bc428729421aa6c8618d61c6498718c33144e8a90d527c588578599b228c4f84a96212a4d8508c21d63987511e6b86b9721b21d66b8dd0c929c2349315213a628b932c324e70a71aa24c3287d09e2c422c8f09327c10e7393a32c618a931c6d96a18239c2ecd50c12ac33c911ae2543a84a8a11ae4786a8de14a4f8af0e714214e4f8af17e3642fcbb0bb22c22c639721b231c690bb07529c5792a17633c912b43546c8e71ae1444488113e2ac578c312a428cb0711421ce354d91962bc4889514636cb509f0d533c4689b10e2d4578cb17e154b109f09111a538830f632c358690aa18231cbf0ad1d44a98a394d30e51d63242ccd70e51dc2ec87091354294a90d724c35c950e51663ac5d8d21526586493a39c39cd30c11aa5587398a1ae1ae5e8c510e3949f0c50c50fe608d31ca17a5185e97632c548c91c65386987f1422c43b88910e2a475875176354bf0d71aa324738d308f29c5887d17a32c7196a688b7)))
(br 114
(k 10 33 0xdb06916a234b30fe1646c88b1562045d8d114a28422c688bd1ba36cb106b0db2f4b90559862ec598af19a2044789f35c172618db18a0d2668d914227ce10d71ba3645a8c538c7595a3243a87b0a11d61c6638b11b22e436c5d9c21b62e46e8d71763186c952116172638d70be224718a51d65f83f8eb0b1364738e11bc3746b8db18e3ac598bb27c36c6b92a1ce2f46b85d12a27c6d85d9c24e83d8ab0dd38c738a71c22cc5d8eb3242ec3e8e11d6628648c50a92cc5d8db0fa3accf0e115622c5d88114a31c2546285f1726483c88d14e2bcdb19e3acc30619c2324578e7152162678708e71fc4487394e23c598eb06f1c24f865344a30c51c63ac5f8a10e318a468a508d33c4a89f0d60c91c6399521423749b0cf1d64484d8e318a488558bd1ce244758a93843847397214a688758bd35c2b4384931a2254b30b113e20c629b617a12a738db1521cc5d8e117235c678eb1a26185e8dd1ce34436c9f0eb3145c8bf19e2cc7181d4c71c62844f8d117a498234933841f45488d09b384758db0c63446282fce717a478688e127c384688ad2cc691923f8b50738c31c6254688a11ae2cc1e4ad17a27d9919e36cd9304384648cf18a2a46e8b31b22f4668518bb18273828c6089f374708bb36c2cc588c51c22ec678ad22c1ce628c714a344648bd07318e4686099a146234cf30c3046d8dd1161444e87d15a3444988514618228cc319a6b85685e9ba718638a313618e5e87f11e27c628519920e131c1289f0fe2f46d8d727426cdd12238c35c4789f1ba608cd2e430c6086f14227c6d8b11365a8688c31b6094498b91ae70c13cad36e1844886b9c215a5a86d91e2c433ca919a364af1d64c99a3145485d1b215c2682cc7f14e6187399e19e40873916186368bf0e728c29c598db1f433c9b0c117e36c750db35c36c6a49d21c5d85f8db2bc304678de19e2fc5d87318e29c438d7132224a10a916a36c388910da2844d8870f23642b8cd18235c638bb2341bc284bf0ce2cc578d7182364538cd18e21ca502f1221ce4688712a284538a314a2d44e8c50de1426b8af1b255830ca50a22ec3289312a3046289938c2a4718b30a126c608871121663e83c90218620875087136488448ca0f62a8448d736c6297a0f61224e8a50a530c2986917e22c71843982122254ab0a12f41666191a08d0be2fc7339cc91d66583f8d71721163887194e13e5583f97e0a71fc9d08314235c91071132398388a71b2328558e31ae4386d8d914a2683e8db1c63c853976156648558af1c63046c88119e2ec6491a1562943987719a2e4578458c624464867932196438469762385584699636c6c8b91925a8558cf1ae5484f8a11ae2bc304cf1960c6558558bf2542f4db18e15636c4a93a1c635c5d8b10de4385794e4d8528cf0af32c5d8c9344182498ab384759aa2dc19633c2ecad17a2546b8d50893842f48f17e2942ccb11a21a26486198a10e30cb917c11e29c5f12626c128b31963146d8411860cc1387b10c6e84d13e2ac3e86a8cf17632433cc308f314324bd0c9186344529320db33c5585904a23c5289f18a218558e12fc33c6d8bb2cc2ac6d8c51322ccb109f1865c8559ba18632cd70b51b62c44c8790993445e8dd19209a2c46490e2e42c48f18a27d996a4324708bf11a39c618589562546e84789f2cc32c648c31ae27c688e10ca1f4430c917a538de9b63a84d8cb18a2b4738db1762946e8ab1725084289315e2644d88f11a21c6e85f8a5254538770559222ecb916227c569c615a2fc38cc31722846d8dd1662c4628e11a23247f0991721fc3d8b11b62ac38ca513e26c508cf14e32c172709a2196648dd18a398738830b12ac508931b629c468a51ae26c678508c9344324dd1660b12fc6887512229c4f8c91b62344d8b338414a5e8d51ba26c408c314e7185f8c5192659162dcdf)
(br 112
(k 10 31 0x4b86c9ae2c4288712bc478bf16e1622fc930d91262dc6e89d0d232cbb0578b133c5b8471962ec850ad39c3644998a30c5a8a306f1721ec4487106297e4985a92e1262dca306d16e3c87390615e34c8510e234364d50e71722dc4494a1aa2b46794e1a66e9c61262b438c658bf1820de578b11aa628589ba37c3748f0a339c14e568c50f61f4618c10be2345d88f1262fc6e8cb33c2b4738dd21c5b8ee0832b4618b904a37433cbb16e2d46299217e2bc6e8cf1ce488718bf0d92d4588bb0e61f46a8c11ce2dc6e95612e19a578a719228c6b85298219a4885d8c514c35c8f0af2fc19e30caf0de35c6a8a111e568628ad2d42b48707f39c6e8628cf11219e5688714a1f430ce71ba7185d8bf1be35cab16e4098239c5085b11e3545887395e2d42a8850b137c758a314e324314cb0df19635c6a90e1962c4758bb11e25c6b8d51ce6c85d9a617e18a6b8df14e32c738d31923d8588bb1022bc478df1ce274538d733c33cdd0d70d524c4e8d9176214698e71ba718b722c32c558d713a29c5886f96a1563e88714638c5d85a97e1a62c429cb510e2fc7195a3742c42846b85f364678bf1222d46e98a1962ac6e8c5142648b727c32c142648cb37c558eb116354428679623747384d8eb2b4438e30dd2e432c39cc11be374bb0cd28c19cb50ad1be2bc5188116a2c4bf1ae2dca90dd1a636461887156324314a71ce1b26784f8c909e2a443893142194618ab0f233c739960d91e4698bb15a2d4df05a8cb27c568e71a624c539aa0cf284628dd1ce37c559622dcb30af1be3542fc930bf2e43e8c90c929c324cb08717e3c8508bf15a488bb0af1b2628608a115a38c6c91e1a63ac3e8699123046c84b8c12ec5a8e315e3149f05399638cdd0df1a62ec378cb334354568bf1c62ec628cb1726186f9ce2dcbd0ab13a39c1f4bd1361c4618730bb33c35c8f0df2445887394619a5a86694a38c6e82ac4e8c91b4718a919e374ad05d8b11ae174df17e264668e32242bcb30429762d4718c31ae39c3a89b14a24c519721566a8c53443741ba6584b946668c917219a5487d19e27c4788717a08f12e668bd1ba2ccad0ad1a64c8bf0890a723c4e8871521b2344658cd25c2a47f10624c2b4810871f42fcab0ad2ccdf1ae2dcdb)
(br 110
(k 9 34 0x599c62fc678971ae23c5b8a115a6985b86731c32c638c318a2cc27cb908935c34cad0b918a508459922dcdf0e70891a23245c9be3146d8e316e34c9d0591b60c42a8970f627c2b89514a33c32ce31aa2dc5386996a518598b91462d42a88b16e2f4639520cb33c4e8ab0df314548a115a196538610d324434ca317a2fc6d8e716e578df1c61e4338810d22accb13a2d45686f9a225c4c8b91aa314548b31ce36c5f8cf16e20c328d717a28cb10618ab13a35c568c915e2c45c9ce2dcc10b11be31c6b89f19230c324ad0e72a4528b71721ce5e8c519e2cc6d8e30e7214578a31fc1c6538528e32cc38c6d8ee0df2cc810c31ce38c8f0e31ae648b90e32bc37c598e327c214cf0e328c5f83398e2dccd0e316210631c618c537c2ac718f61a63086f8961863143d92e12a4286390e1c65f85f91210a264a909d0f2184448d32b430c7d0df23c32c6b8e317e23c710b10b137c549022d42aca10b12e438c5f9460a538cbd18239cd90a71b63443482b04a24429c6d8d16a45286a95a0e42f42f4d11b629c618ea1a628c6f8971161bc3c8b31dc22c5f8ab1be2cc4d89f08a14e6590215e478538cb1a62fc3c8d116626c4789f17c2bc830831b62e8638af2242f4638b315e4280d9421a231c5097215624447883314156568cb186284628a53641e44c8629be2bc4483f94629437c971722b45f8d91b6588508d918a214528910fe548618db0cb2cc3687d112184608659423145c99a2dceb)
(br 108
(k 8 24 0xc913215c5e8d119a17c208d516e2cc658c310e33c508b907719635c528a713e2ac598b115a2e42e4cf17a38c314509a22dcdf27438c38c9b1261c4628cd19e35c5b8db0a217c618a10fa2e4528668c517a33c1f4b910e1026184d8c63246d8bf15613e5685f8d719e4c8679a22dceb19c06f3546d8d716e24c36c8f19e16e5585e8a716e4f84c9627586a8b717e1fc6b8bd18e2546d98634410e558b91422044689f14e3245284f9ae2f45b8508d1172589be0cb37c5b83e8b72fc37c5b8cb1c43b85b98a36c2dcd514e31ce30bf2d4790619d63145f8a716e1d6678758bf2f44782dceb36c36cad0b72ac6882fcbd14a2cc588569361024c85e9a224c6a8831b61b65586d94e2dc3145b93e106679be17e32c568569be12e448510df2ac408b10d724c688a71b6354e322c3545b8b51862845588917237cc10a511a354478bf0be2dc618bd17233c568a11b6698e7)
(br 106
(k 9 37 0x698951b63145e848976488950b60ec628db09a13c3386d16620c458790e61e8d10bd1a436c688b925c438810af324e713a0d12fc4a8cf1721ce5785d8f212a4385d906184648c31362cc468db30439cd709110e10621c36c8d16e29c369821963e8bb0c12f4648cf15a7181cce72c44f8a109315e33c408a71c616c2c4bd172284688d71921923149f0d318434c5e9761a63144487d11a36c7189f14e35c508408d73440f4509724583c8d313e344718831262f46b85c94226c648cf2443442fcb11a629c468c91ae30c30cbd13e38c9d37c304558af1c62f45886f0952e46b8cb0d722c17c9b0611ac3145886f18632c6b8e61c62ec5e8cb1ae2249f12233c5b8ad2a427c438d719234c658b117e1b45b8ad12e36cb50771ce2843788d1721e4598b719e35c4b87388b0c61ac4187112627c4d88d16633c6d8df304182738e632c39caf0c227422c6088115e2746d9c63247f0d30bf0a72cc1e4c51726f83c8ee17c2ccb519624c106699c61722fc7385908224c6587913a5d8588bb19636cbd0df1c632c5099e0db2d4d10719762e45f8650de324698d11422946588930c3f82bc678bd11a6f9520c338c508d116a2e4658cf1b639c589ae11229c5e8c51261943b85f19e22c324e31a22ec5a8d709e32c618da4285d8d31122dc6b8cf16a2946f8b313e30c6d8bf1c6668508509ae3246288917e13c528b119a2f4c709309327c5386f9621ce3683f91a0e216a6b8a710e448638ee1822c4950ab06f31c910d71d431cad0a10fa2b4698e714e1224c97a1ce35c1b8971962d4528469162b4638851225483897618e3244a8a716614e5d9a21622bc598ab1ae3244885894e2ecc506395a2ec6586f30c284588911022645d86597a2143c99a2dceb)
(br 104
(k 9 28 0x638638c516e2f4d30ea35c38cad0bd12a2b4c10d716e1a4568c72c45f8bb1321fc668a115214e284318870e6172698bb13218e4d86591223c23cb51ae38c22c2e4bf1422d4658e318a2ecbd0d717e4982f88919a204569b619a224638db1c64f8b709f1362e4cf0af0e62744884a9ae1c65a85d93e15e5c87f10233427ccb09d31c1cc7509929c5b9566f82545398233c6388705e95e6f86f86d97a4c8498da07914e5e8a50b21bc699160a32f4530b91be2f84c8a31dc37cab0a32cc37c8f0df09538c678bf19236cb50bd122324c51520af37c5e8b60c11be5e8b304d164a10bd2ec294c30358e31363245295e2ec6395a24c2f89b1721342e87b2bc37cc91121024c86493e1465985e90e1b46388f03333c5a8578d32945086f0ad30c34c5b1524284f8851462b43299a758658ab17e17c378cf15e29c598911922e4428bd14222c4785f8a517a2e4358a91962642f4cd0a523c2f4a708b3245094611e1262645c97e35c538cd17a608304933141fc669622dce7)
(br 102
(k 8 31 0x4c86195235c448d31362bc5382aca72542c85d10e3242c4cf0c928c304bb03c9964686985d9825e8b739c6d8bf14a0b31ce30c648d70a12f4658b717e17a5c9a616639c658d71722fc62b32154234738cb1ae33c528691322dc5c8c91022fc5e89510c4887384a9b633c6485597230c4c8871ae1a630cc517e2dc7937c1dc518db12a244598b715a19e4c8508e70d22dc8109327c1e45690a19e36cbd0b31761c43d8d71ce658338c10e2204658d711e2ac5d97e0a732c608c50da0ce3f8851762b432c992c42ecc90db30ceb0658c319cc72a4608af0ae10c4888517628c6288112a29c5c85d97a2b430ccf0a623c4f8b70f21145f8b3156294648db1a64e8e3)
(br 100
(k 8 27 0xb916e21cc72f4418810ad1522dc6990a2ac28cc514e7189914205f314134db19e1b63285e8cb24436c9910e19e5686d90618a5f832ccf26c0ea6d9520da33cbb0b914e34c4d91e1b6274c30ea274db10a2445289f11614a628b51861165c8bb11e1b63c8bf0da3e82f8c514a1045687717250821cdb0c33143d90235c2e46d8d731c5b9be17a2845c89916e314428d718e34c9506f97a25c4f8bf0a31ae21c36cb12bc36c8f1560e331435cdb0ee2546389b1322fc8508b2a46585e9762dceb0759a636c3a8a70f6284618b715a33cb30bd0699d636cad09b2042f45f0bd29c398568de1ec32c8d0cb2443aca30c12a42c46d95e1462c4538c10b1294830ad16a2bc468a50c2338568279b62c4238650f632c850c136a2cc658db1d63e80d626cad34c57865196678bf0eb1824c87598a2dce7)
(br 98
(k 8 29 0xcb2e44b9c6294588810fe2fc3c831ce312e27c408b124c2e47719e1c66b8304519c65a8ad11e1f44286b86f16625c408a52f46185f1422bc4882cc7919612e678a10b319e568bf18e1865d80f2599866d85d8bf142528658bb2241426596215e24c5f8cb14a3e825ccb27c2244085094a6b9be16636c5f89709635c2987511e1223c88b1422c42d8bb11a16238c548a131c558658db1521dc5e8a11862cc3d87f17625c4c8ce2bc1325d8ab15a2bcc139c538678478df35c35832867962518678be182538459a61165686395630c24c478cf38c38c770e31be4b8608a72a437c568e32f4244698e32cc38cbb0c31c639c6385b0a30e26987195629c5490a758b7)
(k 10 32 0xad32c990de1dc4e8a911e29c5b8a312e2bc5a85d1062546186197a32c4897e1bc2fc930ea20c4d89f15629438cb51522bc2f45f8cb0ea2446916e6f8810b52841c65c8b71461d4638830d22d4d309512e2fc508b533c17e6f89913628c538b31762e42745389716e1a43b9962046986f99e6c42f8ad06231c3686710627824c2c9c6204508cb14617a3486f8d61c6428670bd2bc418b516e23c678750379c634c4789b12e1d44e8a319e2d4ad35c0cb2fc4789738c38c5f8ad34c2fc7b14213c558b70d333c37cb50bd18e61837ce31a623c678c70ea244d7106328132698ab15a26c348a51522d46189d0cb18e34c4d83711e35c5a8a319e2a42e91618e208b3102718fa1be116274618af1522845a8a70ce1be3f8a32f45d88f0e331c37c7d0cb204678d30b62dc7105a89913a17c348650e332c35c3f86928438cad11e27c4b83895e2045c8d314629c6786716e2ec3e8c72f4790469960e3254bf0fe1942e4bb11e294498ab1422a44f8a71022d4638b31ae26c518b70d220c679620c72e4569b61a62f41b6639461a64385c8a137c31c658df1e437c2f48929434c4e8c31261e43687d12a35c4f0df16e288718bb25c31c698489be2dc690d31be408ab05e9a637cad0bb15a37ca90cf2bc37cb10d319d1be33c698a50da28c5f996146718ad1422e4548db1ae2dc4b96a0b934c34cad16e2c46f8bb19631c850b50b332c2185510a2fc38cc718618e568699421842c8639b62ac4b8bb1622dc578a91be4585c8ad0bd36c528b108b2a426c851962dc6b8ea18e2b422cdf1fc34c718cb1022a4588df29c37c5d906738658a70cb21c234db0cb33c6b8e31a6294234a30a11ce568116738ea2945693615a4986f93e0d7234b30af17e12a38ca30e72b44f89309f18e37c4d8d332c37c22ccb1fc32c6789f29c1f4509661ce2bc5f8450821f43884c95a6d97a2dc618ab0b119e2643b8c30b21bc478df1ae28c598e314e2445288708b2f45589f16e36c36c7195a0e706932ccf0ba26c4987714e2f4718ab13e2dc568db14a3396a1c6186638d716a2ac6d8e70cf174538a30db19e32c9f0c709935c738e31b62ac698a31764a8678e71b628c5d8ab1c63b85184f86f19e658589be2b4578e32f45b9721a62b436c698cb12637c7197a18e36c711761423785690617a2f86d8d31dc34c891662dc28c6d8cb1061a4598b72d433c6d8b10f234c5b8a523439c8f0cb19e37c36ce716a29c518bb16e5c85c95630c6d0e315a26c6f8c70ad1be5c86390e0c717e5e8e219e37c8f0bf1be2645b0b939c35c678c728431cb316e2d42dc718b318e528c31964285c8bd0c620c598e708a38c5588718e36c5288511e37c4c8ad1ae2dca93ac36c618bd14a1c66586d98e2ec678ad1422ac448d71be1520ca588a70f61c4568e31a635c35c698df29434ca10e323c38caf1561c65a85d8951c62b44789714e5e8244cb17e2ac6188917a2c4c739c39c588d317a2d44685f8b505131c568bd1b617a2d4c338c2f4659121c65d85d9ae37c7516e18e12631ce70da2fc4685e95a2a4558a11162e44485f99636c284b316e1ce5d8cf1be3e86f8d708e15cce83f09a23c3888d0ee1ec578db1261a45c83485517e34ccf08d1bc1dca10df29c38cb30cf1f435c34ca739c35c678a129437c678db1ce5e8ab0ad1b6618b73acc1)))))))))))),
(br 109
(k 10 35 0x354578578e61964286695221c15e768559c23a44c96e16e448708ed0ee264409862b4334384b71aa2247489e19a6786a92227c458bb13a28c429723442f87b0ed3344b8a30d11e43b4990ed15e468830ab224588ad1ae2744a8dd0b908335c589d212e35c6689d1ba658c9186608374c12fc2bc4b87d1162dc528c913e30c4d8dd1c2638458af1c23b4448d116e21c4e94e1d23842accd1221d2518d11aa2b43349b11219432c970a91341aa2dccd1e431cc317e264384749922ec608ce0449da2bccd2cc3b4558cf17a3344185e91219e2a8429aa30c6e8318ed1d43a46b0af1424b825c67843106cb8c31123745187b10a3349b0d5134638b30e938419e748d516e374618c71e4688c934c23c4b8d319a3244d8ad14232c23ce10ad33c468c313e3445f9b208d3647088f1a2314698ed1622cc538568c50a50f2598e114e21c5488d214518bb1561621a62ec399923b4568a31b221c5b85698a18a6a94215a5f8c303c99e3446c95e1522c4518a11862cc7688309733419cc515631c679963a4df0c11da2fc6c8d518627c6b8a51361862fc7098e15a13a63906196214a71621da6786b946176558dd166718608d91862b45c8619461823d86b8479b25484e88d14c2745c8ad20c30c659121964c8234ab0c33646d0cb1d42e4618351ae1d4668c722c304618690ee35c288b718e4a86699e18633c910d729c32cdf0a92cc364a50971561941d8df16629c9f0418d72e43c8e116e234658df2145d82e4852c438c6b8cb17211a568910431864b84b966364af0b915e2dc5189118a2c430ca714a2cc7097a17a15e2f44194629c4e8b31022b4dd3940e6338ab1362942f8433322044186391625c1787513a21c2d8790fe28c5788d1120a932c5e8b30bd224294a70c517a2748d15e25c488b113e2ece50791aa17a5489519231c4f87d34c354b70a328414a628ab0ba1fc438a71aa32c3588d11e2744f873112284588bf37c34cd11ae7385f8dd19e23c5288d13e0cf1a239cbd0633743994630c638478e71322c4648a117e568578d11ba39c678c70822f44286f10e2cc748a71a61fc770e935c6684a88d13a374668ad1922f43e8ab1862c4c108f17e3a46b8a3166334738c714e5b85f84f95a2cc3d8a310e22c748d119e284559be3b4eb)
(br 117
(br 116
(k 8 19 0xb7294364d5106304698931922c46b86b8931ba1fca70d90f2274cb0ad19a374538a11965d84688b1762dc608d31122746b8b11b232caf0d115a5f8f23644983793a23c6884b90219a20c4b8871ac264911762c4618a704792e2dc2f8b11862ac4c8d714e2ec670d72fc30c498bb14e5796614e156578bf1061ba4688b1322a4658a11622e44e8a51925e85a8ad15e2144888118a1bc354a709318c2aca90ab1f45b8c317e2ecc70a10711a25e86714e35c28c8506723c5785f0fe24c25c7b069254638cd16e30ccf)
(br 107
(k 8 24 0xa322c528628ce1a43589f12e21431c2c96a1aa5989d1da18a1c4768e333438c7695a07d27c6284f12e3b4378b30ee106328cb3241c44684598a538538ed2bc314769a612a2ac6a8b519229c4289f1c63b4890b514e3b47193213234c628ed0de29c6797219e34c3187511a2e45b8d515a3246f89930433c3f88d12e34c338531c616a6384a95a2cc6a8598ad17238c991da5884c87b332164498770a32043585f91227c3786109d2144b8498e70ca134408890fa0d45512a2c46588d0cb2e4d9)
(br 100
(k 7 17 0x6f8e31da1c632cbf14a1da4b8668b70aa1c4769661da698768d51be4083e97a15a6385b8b31da32c4b8c71621ec528de0fa1625686b0de2f43d8bf11a224e70c71c634c328a51621ac498e720c27c668ed1ce5c84b85696e3b45e8b90bd37c738a931418e6f8d515a2645f8ed3442dc3e8cb1723445f8df18e3b4bb)
(br 93
(k 8 26 0x6286c9aa1a45e88913e38437cb919e1a24a8549ce1021e4b30b71ce354cb03c932294598d108127c27cb914215a3543a8b723c448598cb1c22ac930c425432cd51a23645e86a96639caf364708df0fe17c5489f0f633c738a10cf2e42b4cb12a1666886f97a18e4386c8d10de2e4678cb1c237caf1dc1cc618b718a2cc488891721b45494e1c25f85e8d9156314619c61862b44f8a717239c328cf0fa1bc5b8e317e4e85b8e319e37c658b91ce354a307116e30c6887f1c225c628e3334768dd)
(k 10 34 0x5e8dd1aa578b50d11bc478ed1862ac5b86c8d32342bcdf0da2a428c498df22c2545b0c516e354768fe16a4e86284e92a3b4558d133c28c0ccb702e274578d515611c5d0cb1c633c5b8851523642b8d30ba314328ab0c5224388d51da3443d8e121c2c45b8c31be3544e84f15623c2ac871da2a4790ee0be2d4738b310e24c314791122645b85e8c62e4528dd1aa1ce3746a8b50bd1ce678c12c4768608cb19e428770e10bd314528af1163641b25e9aa19633c7f0fa1566e86a9ce1662bc6796215e688739723b46092a182354538e70f22dc618cb0e318c58857966162678ed34c671126a8a51b20fc4c82f0fa09c478339463843d8b70670d51625e87716e6986a99630c5485899e0bd32c6a8a91c2d6870972162738698fe0bd2c4df1da344970b111e0bc3b8af0a732c438dd126184368970c63545586f8ed15e2ac708631ba3548b16e638738cf18a38c558a513223c23c8b186384768629be0ca224439ba11e304b50bd0bd374608e71be1166188f07d1863748114a34cb10c50ee23c528b51863b4708b125c384588b510222c558df31c3844396e1826885e8d11263b4638c3354750d919615c1a8491ba254588a30fa2046085b95230c738589a623c558588c331c39cb90810b22e46c95e18e0a6529a20ee6f831cb7196264518df162718ed2b438c304274a11b2678d31c21e4388af07b2f4688ed0bd16e23c4b9ba1da408708c12ac638a50ab37c3746f8b71c21c4768d130c2dcb31a30ea2ac478b51822cc6c8dd1da5184e8b112a2cc528df1da344709121ba16e658af1c237c528c31da568598a315a30c439ce5f82cc689aa3146c8cb1c617a6f8b509315a314538b51a22945892e1aa3446593215a354c70cb1ba29c6897e0f22c4548c518e1be32cb330c32c6f85a9a21c42946f98a1465387192614a6986898631ccf0599aa37c37ccf0c1314568c31621be638598cf24c354cb39c2bc6a8e70e21a4518739a2146628b51b238c3b8df0a329c8d0c51aa25c3f8a9132364718b514e33c6f9c20df2fc628c10bd354618ad08b31cab09517a33c3188d1622b4152658c3146738dd0cf15e374558ee38c5385898e5c8ed20c37c708c50c539c4c89517a28c2cc618e30ee1d42a83b16a31c264ad1be1a4549a216e2fc588a718e30c6d05f94639c588e10e621c718771522645b9a61a65585e8c51a231cdd0c51562dc5383498e2645a8639626a8314b71aa13c708a311a39cd90d10ea254588991b238c639723b4679220c335423ccb0fa38432ce303f1b2384b70b71862b43d8ee1ba488719a61c24487099e0f223cb90bd39c7685b88912638c4886a9be3b4b309d1da2f4c10e73442345996a29c196304a7142174418d311a25c638d90e114e34c2e8fe38c6787d08d2e433cb50c13447692a14e1be708b91b22d4344e70cb1662e85a99e19619c2b97a0b533c6f8631c2608538d918639c3f88915a31cd51da3582f4d31da30c254b91a222c478b518237c738b71aa51867889146364548b31a631c384e30b33445a8ed21c33c708e314e39c6e8609a216e488569a61965e8658dd19429cc71da5f8658cf18239c638ad0cb3744b8a312211e6a8539be1ba39c5f96a14e37cb91da5893e17e20c558b10672d4518589861b25b86085399e2f43e8b111e2046a8c32641cc619a2196344b90bf1a22e45891217e1b25b8a71022c4689663b430c4f8950de1f42acd50c129c318559c2284364710b32f45c8b10bd264408d12740ce294b70ea204608ed3142dc518e718a2e46e87b1c22c42a88f1aa08e2fc408b91321dc5b86f0b623c4b99620c768fe38ccd)))))
(br 115
(k 10 35 0x4f8c516a1b44b8589561743d88515e33c32c679d22f4538d50d521c33c910d12dc3a4891860f26487494238ccd0628b11d221c678ab1722f4508d114e35c7199a2bc4889e1a23b4448dd19e35c5089d1c62a43c8ad1aa294a31162fc29c6586698a3843a42aca72c425ced0af2542546b0ab2dc32c709c61c63a4578f61d223c5883f15638c4498619a12e5397a1c6384748bd2743a4b50c317a2ac708e310e2d44f8e918a284648fe1423246297e1921c24985f9c6488418c31d22dcd70a71562c4144cb10e244648dd16e1967687496a17a6b8bf0e127c628e6112324d506b1961263a8a918a1943e8e91ae2f4509a20d72f45b89310a2c43b86b9c221c6484e97e15e628629561ae568539c617a35cc319a15229c688d73742dc559da4586887699a204658b51d23243248309327c32cad0bd2745f8549c617a618d71aa519822343242dc648c10c920c46821cc122c26c810c116c304930f61825489f38c304d109325438c730d12c4304ab1c209d2a4608e318a3844d99616e3846483f8af0d6204b108b2143344e8e11dc24c7d06b0ea2144387d1162748d17e18a32cab0cb25c678468c91622ac3e8cf12a244ad3a414a408e30d130438ced1ba2144b86495a14a578e9156234658608ed1a221452952518518930b526c2f8ab196192548498cb2c41f4458ea0ce668658c5136298719da13632c748f61d24a8649ba182688314671463983f8b11261526489b11a334398dd1da32c831c2348568830af11e7486b19a3244e8dd1c61825e89b1c26198e1ae182448a11c614e708a313e374254b90e33143a4930e935438c5e93613a284bf04f9826586a8b9184528519da1822e4768c50a113a668e31ba4884f8cb1aa2846e8611363c8254c119635c6e8912a4678b511a15238c748cb18a384c72ec16a344708750b11c21548d0e11a24e87315228c618ed0c51c24185b9ba1d223c6895e1c219ccb08b0ea19cc90cf1ba3844d87710e5d98e16e30c4886b0ce28c7689d176314708cb1a22bc970f229c6b8d517a2245c89f2cc29c2a4cb0c138c2a4608ab1a42545a8e9174508768cd15e3a86098633c3b44a8fe0ed19624cc125c3b4a50c71c64d8548c114e2946386f16a6481ec5d96a4683a4a90c916a768cf136488548e319e3b46691616e32cb30c7126142678b711a224528ab15e14a7486389526c304558cf2443a476916568578cf1522342a4ad12a30c529720cd2545988d0b31e44985f0862b42cccf354142324a31662e44a85c86135426c8b15230c1acc11ae5e8608cd0fa0be3f88d13e1e4294930cd17a5c84f87f31c579a269819c488e1176334b90a522c3a8931562fc4d8ad1d20b31725e8831d23345687d13e69834c9d18a384cb0bd1026185e8d519a1f44f8a51962d4638e92c409e1263c9961266189710e274488dd0ab294538af2a4df09717e2145a89f1762f4568538ab10217c4f9c216a468408850c1224a316e1265786594a146598528b319248842916274384950a526c274538599462445b8c51826882ccc91021666189d1be18a14e5988f32c37cbd12238437c9f0df2bc2cc65956196529521263342ccc71361c4708a51a2324b108f0bf18a27c5f1522446889b1260925187512a2b4608cd2e4e5)
(br 113
(k 10 31 0xdd1a214a5e8b316a1aa32cb90cb2147486e96e1963e8598b735c1743b8b51721263285c9021ec4d87d16e35c2d8e91966185c86b8b72246587b10e29c748ed1462d4bf37cb735cbd13e2b44c89510e2e42f4dd0af35422cc909932c628578bd13235ca90bd1be28c6b87926c32c5785b192164298951266185e8a9146172498cb19c2bc618a915a3143e96a0a332c6a8b11ae374649020bf1725e8b11922ac6e8a70fa2049d0dd18637c6a8bd17235c3183c8e22bc468a71662dc588cb21437c5b8d51722f42f88711a2142fcc90bf2c430ca912a3745692272830c648b917e35c598558d718c539ca11a15a6b8bf37c214b51da284488dd2ec1ca618ed11a28c5d8991423a4394518df3742bcb90e51be6a8579a21162043a8b11a228c5d9ae196648618bb192488418a71462b4488dd1921b4768870b6284598b91ae2eca90c31a22ec368951d222c488a91925a8c51cc1525b85e9be3546586f9361aa518c90bd0f63146597e13628cd70b9156324ed0c31ae3146a8770e5224408a914e1b4649161ba3542e8551163249d0931ca5a85f8c31922d46b9d21ae5085e8a31da324618a513a20cd10bf16e3446a89d1923a4429221ca3a4394d51ae3745a8ed142344af0cb1be21c3186f0b9204468d716a3b4508d1192244628e61aa2e4288e91922140f873122374458af2ec7f0ab0df374368c31ae21c648a112a2c45f99e08d1062e45095e1ec30ce5162274154cf0a129c5b8c50c31622b42f8a10f6234768991ca1426a8cf18a5a81f4b528c19e284a70762f42a89d0ba1e44685f09e3545b8851222ec4d82dcb128c23cc31166485683b8b1116678c51722bcbf1be608428a91ae2e427cbd1361d24986b8e91ec324a51462cc3244896e32c3786b8b71d20fc5186b1865785699e34435c5e86f31417a4d8e912217a3e8c91a22cc1f4cf0671cc578a528429c4d8ad09e15a5785b0c93443a46f0d12043e8bb142294548c52d43a4628911023044585c9921925d8b51da5f98e1ba214368890ca154408790cb1a44d8518ab32427c7309b2ec3742a4c921c1924d87311a304488de1563147294a16e3e86f8bb2845981f44c8ab1525b8dd14a5a85a92a192294c70ad1be2dc2dc99182374658558ae16e3387306e9ca518810c516e204b31760c92dcb10bd31c31ca116a5f86f8529462dc3b87309d2c4284850b718e3149f0b72ec4689535cd90729962fc5b86a96a18a394850c51123185b89f20c1c46c9661aa2dc950890e2244658d528c394a70dd1aa364af0ed1560ee6e8e514e2bca907118a32c5d8ea0e2678c70cf1da24c374cb1be29c6c94218a18a3546e9462944d8bb1be31c8b09935c146768b51ca588768b708533c354951be6086286a95627c234b70b72ec638a30b735c7288b32421c5f8630be0a4578b31522144a8429562c45285518e3946b8c92e41ae5b8a1116244294af1be2e4348b30ea304658dd344d304285913219c4487f1d22ec5e8b31365b83f8cf15a2bc4686297618c6a8a917a1d44e98214a4f86a9b22ac33c578a113e26c6e8d11aa2ac5985d11221c6c8d71d24786b8d51662ac478bf16a124a70d519e35c5f8b311229c5589f30ce1)
(br 111
(k 10 31 0x1946a87307a1ec274d716e294468a93645386b94213e2e48f0a91ac0a2458b10d61ec728910ea0ac3f85514e2dc97083204344cf05c9a235c3986b1522741b86715a1d46e85316a294428ed11a5782a46694e15e6785311a35c3249f0b913e33c6b8cd22c2b45c8c608333c5d0830d92bc710a115e2f46b05695e5f8b50572dce10e131c2fc284d51da27c3845699e2d4548dd0bf0a91acc50d514a1d4768a712e19e338bd17e14a5899a13e6b9660a52fc6885c8a104617c3a8b713e648598ed23c2cc6893a1b26e85e99e1925a85086c9ba3b4b104599b324628a51da2fcc712e1422dcd71aa334a30991a20732fc7686394e20c388810bf2f42fc8f12212e629921b26a86b95208b3242fc7b294344af0910f65a8cf1ba1b235cb30b51ae2cc688bf16e708488a10e22fc1e4c91c228ccd24c3b4324dd1c22cc1926795219e4c87f09329c2b4b10b722433caf0d935c7286c97e2d41625085f9263845b8cf1b268831c339da33c708d1146668508b71666293615e2f4154d910a1b2328449421aa6686692e1aa5183298e19a4d8810893942446696e1726787085c85b15e6a8ed27c3b47d0ea1b2568639ba15e5a85c8dd2a4394d72ac166708c91a22346a8508f61ae1bc8f0d11924386a8e11923f8708c91425c86885b15a35c930c519276859864972358728508ed324358670e23447d0688b916633c6a9164886a9561563445c8ed2fc2cc688ad1723845b8ab31c2f4a31ba5d8648479262a42f8971061ca2443189f2cc364b70dd2ec3a85d8d71ba2d4850d92bc35c6f1da18a2a46b97a1da314cd0711661dc5b86715e1cc3e8629322d4bf0d715e364ab07d18e1166e8b32c417a728c5091214648ed1623646386719e27c5d97218a33c5d8dd0e631c588471562e45795a6182f86c9863944484e9c21cc538ed0fa2944f82f95606514a1987310e1fc3e88133c17c6896a12617c5c98a0b917cb105f15e24cdd0c917a2d4318bf14a17c5585a9ba31c768439621ba468438af2e424cc504695e2945b0931cc3f86189f15624c3e8cf1da15c3785b0e62bc2f8c514e3443f92e1ae3446e8b11c2448920550b12945a8bd1863959308e24c638f218a2a41b4b117a294558d71c23b4750b11922f46b87913623431cb9067314528b50b13b4384688ed2bc2f4528b91da5d9420b12845e8e117e1dc688971723146e8c3146669963247b0bf3141b43d92e2643188d14e1663b8508ea13e568b71a214a1ca4f8771a22dc790b30aa35c7107b1662dc8306515e3785b8d617e3147f05d94a394458ed1f418a3246685d1322bcbd1a2394b90b91ca438328850be6189b0e51a230cdd07687d294374971362fc728a71ae30c438b71c2344930a117627c418ad0c91bc5b8bf0d621c6285897230c224dd0b9344730cb1da3946e9560e2324cf0a50991222ec4b97221c5f85895e3844688312629c6e9aa698e9)
(br 107
(k 9 28 0x2cc6711625c6e89f1562d4468e106197a2cc26456996728668649462cc558c31aa22c1789b1a24983b4cd1ca2f4324930cd22c3b4608921ca558b516c1967292a1962cc668d118a3747686a8c128c334b10ed3243b4610ed2dc558e116a39996304518c50ca234368993461826e86592e1ca4a8588a50da4988b0ba324172609c2116398a119a2dcd90ad1621d4358a319a1b25a8ed0c11c22046e86b10e2e46c8264b928c659ca428588b318613619e568d5394458c90a32d4394a71422f4668b727433c264709ca2e41d8931462cc5e867142196768468e119a5587696e196354668c11c2314508b71062ac7113a364af0c310a33c729823643b83b93a1a4458c517e24c688b538433c7b0e528c5986516e132384ed0e51da4a8709560c1172729aa1ca5e8a11ba5d8538b91a23744b8728408ce2bc6885d12e214ed0a522c334830a52ec5a89b18a2846c8e11926386e8d117a31c5a8c90ca2bc598a315627c384d90ab0da31c6e89710a16c61873176324ed172394d30c118628c3b4af0ce1824687690212a4d86491215e5588711e16a4e85786396a354438ab1ba13c4789d19e4584e9721da4984e8518ce3e85a88d13630cb309b16a14661893364364990b52dc106609a213a30c5384712a2b43d8ab116528bf09712a2b468899136304364b908d172558b734ce9)
(br 105
(k 9 36 0x5b94a528c50cb24c2949f0a51ec288750bf264468890a52f4488850bd28c2087f0b6768630bd1dc3b49506530c6483294e14e2c45d8ad09f2345484f99218c358e91263645f8e10852f4618749a22545b9821da1da328e919a458324850b7364334cb0b61c4438bf0f23785d8c50e93642b45b8bf0aa1ec46897384658bd1926a8748c50be1ac5687516a1ec448e113e284658650653b42f45b0e918a3886a94e2a43186a8ee3446c95e17a28c4889b09127c3b4870e22bc6286c97e32c3844d0e11dc3b45e8ad1c23c8459a2334618b737428c568a519232c3c8631622dcc98d50ee0b72446a84a8da3645d8a914e2fce10d52d41d4509ba196688cd2cc30c578410a21ec6c89716e344468c119a314658bf17a2cc6e84b8af14e364254b30e921c6e8d138429c7d19217e0f64b8870de234488a7192304374609760b224c7f0d61d24a83d8a61166185097a334ed0b519a3744b8c90a71966a8bd16e314598ee0ed15e568c510a30c688cd16e4f8e61aa17c2a891182164378a30da2c4658a50f218c3e89f16a0e917c2c89112a29c4584a97630ced0cb284284c915218a284bd0ed1466e86a99a2dc568b32ac15a768bb1c21267486f0b129c458c90e914a10e648e11461d2668d913e508368e92bc284548bf1dc24cc50ad1da598528e91da1dc3788b18a39842956142304428af0a50d53a4769262cc628578de142648ab26c384dd0649825e86096a678608b11aa2ac618b714212a21c2bced1962fc508cf0cb25c1843994e16a5b8c33a43745897a1ba598d113e3846498e0851266a8a1146334638cb0fe2fc568749b230c5e8c91a22cc448af1ba5c8e5)
(br 103
(k 9 24 0xcb034946648cd04c95e5a86693e1962bc6c92e1a226ca50389964981f4d919226cbf0dd19243820ccb1a226c458dd1561625b8a319a16e5f9660b22acad3945c8a704f8b13042e4d906099a4986593a1825682b4d91823385891e05b24cbf0cd1325b86c99212a19c4f8b11ba344648b72a42bc4e94e1d42bc4e94a09f3546e84719217c538a518a18c5b89b17e599c21548716e25c4d8708c9146608648ca29c4a8b306c9463086c8e11b42fce504315a324a10ad16e304728a32a43a8508e520c19624cd91523244f8a710a2ac348a10e622cb514a1ba2d4418e10dd28cc73b41322d4cb1c23046884e9060be5688f14e3546e8ed0ed2e42b4b130c2b4688d90529c230c3d9da156388709661da5a8728499da364c90752e4304344c92743b4a119a374bb09b0a1374668d51a22c4458af1765e868865992354588950d21fc458a317a2844987295e2b4428b91520f615c3b8690fe2dc1f4c91aa2fc52826c7513a4c8548b917a2ec218bf18426cb33345383289703b97a668af1622e45f8d11866085b8a912e30c668c931ce9)
(br 101
(k 9 30 0xde2b4498cd0b72746286892e1d44d8871aa1a212e618c53243448f0930ee1c4568599a22a44084310626c668fa05930cbf06f17e1662344b89b30c6a8ad2ac2344987917e2dcbd0cd15e1dc338870ea3446a8bf254639ca142314568688ea29c6484b92a2ac2ecbd0c612e4985690615e3f85e8f21764783a9aa1765b8608af2fc59887384651361a24e89909d324274870d11cc378e10692ac26c7297a1ca2d48d09b2043247b0b730c3945a9123145082acc519a18c5086693a1ec598e12bc18c2bc7293a21c3b97e1523443f893176364438b518a2cc570a92e43343e8b50a22e45d8b71862bc6c8c515220c8f0a517e2d44a8e11421a42b85a9662aca70b71722bc7098e748668559b2344598bd1aa31cdd0e51a23142644485915a1e460881152344288ab11e618bd16a284278b919a354a306c9aa31c328cd1463049f02bcc70aa19c3b8811262fc558c92d4548dd0f2224378ad13e29c5e8a31823346a9620e131c4a8e51b228c1789f0ee0ea254728368a517225c608609c21ca388920ca478936a4394690e515e3f8708b91e4394609360ea5684c828cd92e4708bf0b92b4498be04d9566c8a51aa5a8608b512e2fc708e61c22944a976079364708992dc12a16e4b9b214a7287297e3e85b85b98e304b114230ced)
(k 10 34 0xc62b4558930850ca24c668ab314418b11421c25c8608d53241c24989b1821645886f19a284418bd102688689ba1aa3145d8d11921166e8ab16c2ec688c51ba3583445c8c53946e8e6176314688f60709ca2a46296e3742dcc91a22845c94e16e384b30b31a23546e9460cd15a2e46e8d10f65d86313a2c4528a716a20c598a11462ac6a95e17623cd90d918a19a5e8669a23946e8334bd3843349d0ea32419a478669aa264648dd1c2314394ad07722436421ccd1bc334af0a51ca5b9661723242ac6897a3543f94607124c6c8ad0c92442cc6f0f61cc3e88f1461fc5e8d63043346c94215e3646e9021565386c8e517a384394c909d09d264cd1421fc6e8378e11ba364af0cd1c2558688dd1f42f42bccd1c23443a8e51ba5b8a90b51563246e94e1c2374728d11b2609761ca16e6c8af16a588324e51ba3046c8810f6469d20e10629d266875172254598d11263946c95e1b2334418d1156156729161d2374728d92242f4254598d90ee29ccd1923146e8c10e23442a8ce1d22f46a8c106a0fc438770da14c538d91ca2d4558dd20417a1ec2bc931322e4558a73a4648751ca2544187115c364708d1192314538e519a19c5e87324415e4b8c51ca1544a8b52a43546c8a91c23445393e2c43946889b1aa25c6c8a91625183546499a3783c8e51b2344378b12343a4a50d91f41aa6495a0cd0c9304e90c12b4468c5093394304d10d115a4a8468e92ac3344d8d1152254559220e24f855946374bb0c91c220c284a507321c2e89f1160e51b2608510ea174358e90f214c4393629c1ccb30c12c4568950d1112364508751922cc538e5194324398af24c3948d0cd1825183a8c937424c608bb0892bc6287512a2cc314e515a2646e8d11423645291e19218223c2f8bb1ca294d918a3745185312a558508d914a2cc4a8e519a6a8364cd182384728b3146374a92dced0669aa0f2528d53b4478e10ea2dc4e8d111a29ce90cd16e5986a9921122bc2988d14e2f46487b12e3545b98a1c234457922172418294d128c2ec950fa2b42f4628ed2ac354b513e19a6e88b1621bc0bb384c515a27c588b510e2ac5b88314629c648d11ba2745098205c8a13544689917628c374b50ae0aa19c7707310e1dc668a32dced0b72ac628bd12223cd90d91aa3a4628559921924e86a8c918a234749121d25986c8629225b84d8f61465386c8b71d2588748d51b23146b0d52d41562e4d53843145c8e12ec1567089f1d23146e83e9b22e4378388d92dc24c668c50de3645187d16c4098212611e708af254e52fc14e6a8b91021dc3845c9b219a354c11a21c2598ad0ca22c518314d916a2c4708c91a22ec6a86094e1aa5686c94a20c2d4b71662645f9d22a4334708b10c21fc4589116a28c548bb11a1dc408b9156768628a717a2fc768e11a22e44986289b192344769461d21d2528b91263b85c8e117a6082945f1824f868966334126598d91825b85f8b727413229c579c224c518ed112294ad394c30e50dd3244785d1761ec528a1162334618d51a2364548c50e52dc5a85b8dd1721aa5286c92a23c3646f0d9214364590b72f4364ab16a15629c6888f16a2e4c108b16e1d4478832b43446c9767686e8d11aa3649705d94e3242446496a21c668b90d519a7687292a12e4e86488d14619c588ed0b621c368649ca2744b8729723348b0bf1aa628668d918a234b70d51923644b9862a4334214e51f4e90729262bc5e85d11a3545a8a914225c5893e384c7)))))))))),
(br 118
(k 10 31 0x14a132688c30af23438ce70a5354344dd0a31d2354a719e14a3586e95211a3a46e9761ce2a48309113230c748dd2ac39cbd1c2638658e91ae33c6e8ab18626c338bd0aa2a4718a31b63846296a11638c488d117a224338af25c3c8a1162324579a238c6e8550c22f42d4cb13e3243846e8bd0c232c6284512e558708de0d2324cf0e722425c738e32b4314b30648d65b8648771066a43187b1121bc568b60a10ee578ab1061f45e86f0ba224db0af1c2324658cf0e126c39cbd0af25c20ca10e72b42bcdb1ba3c8718c50fe1dc6d8a51ce2b4b9035883244c707904d95e648a51b631cd50e30bb39c648e11ba2d45e9621ba172558d11c21225b89b15a0ee5d8b10dd2cc32cc50b936c678d528c2ec508c51663745e8c719e344649d26083686b16e254688d50e61e4648c30bf15e508488af3a4344990791b626ca90b71d2498488d11ae2fc4b98e1a230c6d9991222a44c8c7294254354a11d214c4485092631c2849118a294538bd1525981e4db19230cb10a53843a4bb0a509b2dc368550de16c238319b61d4598d50862e43b8b10b3314518bd1ce608e30b31a22545f87913621c6486f0ee39c304a30af284388639aa1823542e8a90e2314438e70f228c9917a2c4354db1ae38c810b91b62cc748971c61e44c8c30ae3247f33415213627c5e8ce2042b8932b4538af17e1dc3e84a83d97a2d45f8af0fe518568bf1662bc7187d2144386b0cf1ba21c3e8951c6284c507b334314a50a314a5886d0931422c4358a30fa08f284458972a431caf0ee1ec24ccd08929c629d20e22144887b1122f4538a114a36c368e906b95a3745090215a5d8448e3334589321761b421cb518a25c3144f97a18e5187491e2fc314b332c2b44299217a146738db11a32c5084f90a1b639c308591761ac4c9522c439c5a95a1466286694a18a598c70853a428cdd304d30e9196324314bb1061d25b8a313e2a42a49b10e1865884792a2344c85f9c61c438c910a10f22bc748a3122264224751862547190212a3a44b8cd22c2047189729c1e4588db2d432c194bd1422ec498991ae1cc538e916e2bcab09711638cad0db17a284718cb15223c578e915659810e4f8b132c538a31660fa62862932186558ad17e2bc649721862a4578b909b2d43084495619a36c3388728436cb118a6a85c8e916e32cc737c2942dcc91461c46e8bf17227c4b8a70fe21c4a8568bf09717e5c8890e22646e85c94614a4186e97a1962fc5d08511a374658a32c44a85d992344608ce12a1d231cb912e2b4344bf176172588398b91d2254a111e1d25e850932374790c917e1ac5d88f1ba0cc748b71620f43485d94a344409520b71961ec4c85711a28c589562b45086f9822144f8691ba0f24b8a50c233c549220f2304e109f1962fc4c89118234426cb7083156284a50ad1422944a9aa3748b0e110e33c6a8c912e2946096a12a26c6e8711162444b87d09727c304850609d2528870a711e26c4689509b224b50cb2fc3a4b134c73826c688ce2fc5c8e71521744c8a109b29c388b11023845a8bb334d905a9962ac158750660d45787f10a15a2d4628cf0622543c9422f4298a30cb1162dcc30792ec32cb31261c25488f0a51c25885999a0e66a85b83c9362ec708429662a4518cd30431c658b71aa19a608c5146688358bb0e12fc4f8bd16623c6184798a254688cf324136508e11022fc2fc9f0cb2243f8970b72c4478a717a2b4528b51a26c8578a117e3646084998e18e5e8d10b332462837cbd30c24ccd2e4e5)
(br 116
(k 10 34 0xbd0e33345288f07a35c6c8dd19218e27c558af0c214a394719822b42fcdb1ba1724887297a1ca4386d9b21942f4678e50ca2e43c8dd1226483e86b1b62e4559aa32c7391a46996728af0da2ec6684692231c438c915a192738270ca1ec3c881112354348d914c3545e8559ca2cc568531b23ac3c8e71d42f42f4d71b21ae388cb1ca23c5c86590e1724b86e9761423ac5598e1ba578638d72b4274659ce11a1ba5d9aa3348b03e9d639423cd91ce2b45f96213a33c6c86b17a22c4986599a1b435c578fe1665285e88d18e354bf066996558224631962942c86717a32455976196254e71c612e35c638d511a0ee5e85d9ce1d4528e31623893212e17a5d85f1ce2cc3c8c91462bc5689912a0c92b4c70e53746b8b90bd17631c518e736431c6c8d71ba39c648fe0a53546c8d73ac3accf06a8c910a638cb1d61925e8dd0991d66c91a5385287199e3542c8539961825d82e4cf0cb33431c8115a2bc6a8de0893345b093244304eb0e71d6334d905319a38c7595615e31cdb0bf37433c6587715a39c498a71822ec6d8dd17e308728c11d63746a8cd22c3ac4585699a15a6a8af14e38c738d92642fc658cf1ce364b10e519e36c638d90752c42f4729c639c2247199a3e9520a115221c449aa2545688b12e1c43e85d8cf3ac5287513e2c46e8738b114a3244f8d71d6374c109719e3745386b11e18c6a8691325e86a8bd0c211c3a8870f62ec488ab1422a46388112a2c4608e73645f85f8830fa27c32c851b21945e8530cf25c3c8871761066087192a17a3647506f15e648ad394c30e50653ac638590da244718db07f2945e8568ab30c33499162324364439aa0dd1fc758759ca22c638b914624c6494e13a2ac548b117a1d44c8cd39c354198759923944388b1ce3646695e0b61ce6384f0fa2c4578a917a29c728c3146354bf314374628af0c513a2ac38ca931c3148309d25c3acbf0fa0d232c4c851156324448af334284a50c519a4586294e0cd2749f0eb36c334e717a14a112668eb15614a4387d14230c739b21b239cb10dd18a31c3accb0b122c4b86599a27c32c6697a13a598d91867296e1ca32429ceb1822ec3489108531429cbd0a52b43ac8b0bb24c3e8ab19a0ee738418730e5284334ab12639c468b127c6c8508bd0cb166294cd1ca33c6496e19628c548931d62846188d14e2ec6a8b12fc264528ad10a2444089516e29c558771262fc3e9ae688538609ae364688638992242b4738990e2344328c12a42fca109918e6285686c96e2a4518cf18a5284389f14a33c3b8d9116314b10a515e2844a8751123d82b4c717e2945b87711217e5787f0ad364618bb0d235c8f0bf0c32c4738cf0f62945b8528ad23c6d8d125c1dc2949f33431c5f8cd18a6585d8a518a1ce4588f0492541cc379721623e8498aa1e43ac2a8d921422c8d08f1263a87b0bf15a2bc5393211e15a3a95217e668db354729a6192192274c70b72f4588a30c717c2c4e70d92ec6e8d30e513a294618bd1ba12a6285e95210e6485b9621ba5d8d108d39c6984b99a6582f972192578588d3192394394cb0cb374324bb0bb1ca5e8ad23c304274bd14a23c1fc9f1322447588b0c331c508ad1721d4689ae0e63645d8e51963ac3d8dd18e314498ad0c73243acd115e5382bc931ca364364d714e11a7585793a23c324c50cd32c638638c5264264dd09515a3044b89922412a489ce598698a718e2bc3a89d1ca24c2e4539761ca648bd16218e6b8dd1a26a8738c91762942ecd518a1422bcc30a52a417c9917a2c431cb71a2718db2d438c2bc5d97e15e16a498a31762945e8ab19218c6e98217e468cb13e15e618950b52dc6d85f8d51b62dcd303b95e27cb30d51722f4a70d31762c4738bd0b212c558dd19220c658b923ce1)
(br 114
(k 10 34 0x1ce1165d8bd1ba36439c7198a1b65485e8fe2cc2e4508db13a2cc5398e3ac14a4089d17a1c25c8b51ae164548eb30c294598a11262c46e8a91d6364d12b4678c90ea1f4294c915229c4189b17e3645c88715a0f6294e10e124c3848d64c2d8248e127c2886489519e16c22865172408248a91b22ccbd0cf2c4384db0b918a558970cf1b639c39cc90db2cc234c70c729c750c51a226c2bcdb0c51a4548649721f4558ad1c25083e8b914e6e8708b91b633c3b8b135c2e41725e8c72fc598e10e139c688d7162458eb28c3845c89f1b209f26cd71ce1ba558db0891ae678970dd1ae36c568fe32417e708db19e2b45e95217e2a4cd0db1c26385d89b38c36c718e71c2628708c71b61946b9663ac2cc738db1c63acb50e717a29464cb91b61d420c2347535c2f4e319233c759861423645186c90639c638891262ccd13040dd24cc10a61044f86f10e244628669a2364334e715a19a364a707b182618599b61ce5a86695e13611a688bf16a2545694231c0fa6c8a915a24c6e8c72f433c284dd1822447386311e2fc344c50c10a66d8872c424c5e8e714e2fc568af16a36c6183d98a284e11d617e17a6e8a7186254498b10bd244638eb15e7196e15630c668db15a22c518528c336430c6d86788b0f24896a0ce1f423cb511a4486c97e106314568c11121944a8731462fca10c51426385297612236c6c96618a2946c94e13a2941e4cf11a2243e88b15a28c5986b0b336c2fca114e23ca905a8a133c638ad1766885388b1522446d8c3176718308d911e234628570fe2d46d86b0de156548cf1a20ce3d8c71c61525f818c69152508678bf1ce1e4752dc75823c8d08733c5186d08f08f234a717e1763d8469a230c33c3b89105a2345f88f1864e8eb3241165089b18e38c224a90a72945d8ad18223c5185a96615a2845189d25c6486198a3acbd32c2c4578669163041c4b90fa2f435c658bb19e4d8c70951725f82fc9b1ec12e1e44385d11632c9b156196668951c6234578c72dc2e45f8b117636c9308932432c324ab1c62dc588bb29c2845c8db0a91925386d94a2b42e4af19e35cb50cf15e22c5a8590fa2945487b13a2dc5c9a23ac27c22c498852fc5687b14e234558d114a274759c26a85086197a1966d8d50911b635c5d9c21b6314b10ab0db2cc5e8d50661dc4f8ad186314a90950ca21c4e87d0f22d4c98a10fe244408e70bd384628c31665c8dd0c333c374508e11932fc284cb0cb1544889d0cb29c498c332421422caf0c22843389312227c3f85896e2b4328318d529c658d734432c558d51ba25c4585f972234478b30b92f42e46b8dd07a508498d5224568b138cdf)
(br 112
(k 10 31 0x5c8a11623546b8f21625e89315a1b62c4648b90b92b46b93a05f112354468911665f85c9961664d89f1b635c2f4b722cdf22c6b8d506a1c44e89335a27c4888d16632c368730f21ac6e8bd16c0b12fc6d8cf16e19e538911062cc2e4599021dc2ac5987714e20cbd0d12b4df1ba2742d87a1aa33c3f87b146204478c3192284598d10b314e568dd0a732c1be5b8d52f4d30bf0ad32c498b718633c32c891321c633c8509d1fc508ab08b1464184a972324eb0771262cc1e4499be0de6585f8d619e488830d527c2dc5e8bf096458599b619e354759561a6718759721be688678eb37437c6586a9a6518678db17e3ac4e8dd1a2184648fe0f2738658d51ce1e44f8d1146399520e31a22f4438b11922341b8cf1aa698b91b635c5594a1ce2fc528cf1161e45c8ab10615a2e4698569a22ac508b71ae6f8c30df16622ceb1ba5787189f1ba2345e8610e23ac27cc315620c648b90b137c38cad0e32bc34cd70a31a6688e70df1fc6d96a1962fc578df19223c3e8bd15615a2f46506b95a14a6593215a35cd10bd2d437c5a92613a5185c85c9a233c408a31963244e8792143acc30cb39c718dd2ec15e5b8a30ae2f4468ad106194718a51662e46e85d16a274298459aa2ec658993142a4488b315e1e42fc6b8e710628c5996213a08a588e20b52bc5909d1ec2ccb90e72ac6181e4589ce1946989b1322541ce5896e2fc4e8d538c24c5787709f2fc6b8c91ba5d8328d71ba6584f89317639c458dd16e5e82fce314617e598d50da294328830b13ac6e8d70af39c4e84088d14a374bb0d71ce318578e72b4374cb3142fc428951ae2043c8af09d38c254cb0d73142fcb933c6f9821261024e89b13229c108350b713a34c2d8ad25433c6d0eb05f2fc6e8510ca30c3c98a17633c910b71ec2bc6794218a304698af0f6528678b72c42dc678ad1821b4588a12246f8558b11ba2b45289d36c254b50cf1562fc5b8831821e43a8b10c614c5a8813540f2448d313a3044d97a1a629c6f8db1021a45685b9961cc5a8d51062ac354a10c12fc489521462fc568559be374d11c6668618b309533c354a10ca1d427ca51722b430cb512222c558851763342e44d8cb1aa0b4388b313e6f86a94610e10a6f8fe1123245988310a2945e8b915a2ec5a8d31c630ca70cb1866285d84296a2c4528a114622c438b90b918a409ae39cd9)
(br 110
(k 9 33 0x5e8ad1922745988d0fa1e44c8970e32e4508c514e0ea29c7187f12223c618688e31ce568649121864c8478a11c61a43b8e72e434c618a30f62447388f24c6285c8e32ccdf0c91662dc738e30d61cc5e85511636c5f8c71a654833cdf18e1ce5f86f8d335437c7b0df29c37c8b0cf314324ab0c2578678d10da27c438970af31c5e88b1a61226286f87195a5c86994613e6a8db2d4cb38c871ce144298ab1322dc5686f9862e44b8af19231454837ccb28c3586f9663546d8cf1062fc328bd12635cb10770be34c4e8db1961ec6b8d10e72c4598511722b45487397e2bc39c930a31922fc6b8cb102274598db23c6a89b11a314508df30438c3f8cf18a1d43b8ab0d61844889d16a36c288a708219c518e71922c46b94a13e162658c911236c518931862bc4e8418c712630ce714a38ccd09918e154458590d618c6b87519218e5083388b2ac37c810a71c64e8588d119a3246188917e3887190a1be38c558c91fc30c8f0fa1566285388b19e2fc6987d21c2c4b90ad2f413a314df2a41c66594a1be22ca316a304739b210a2cc6888b0d218e578a70c336434c6191e1b63647f0a52e4234c50bf1b2668568cd11a2cc9d142172294518a118e2ac2dcb324c2646f8a320c2dccb0a50a528c488a112625c458691561745a88707f1dc608c52f432c31c6895a21c3d8a714a6a84589b18a21c5e8a912618633845972364528ad08b28c37c8d0871ec2bcdb2c4eb)
(br 108
(k 9 34 0x1c615a5f8750ad234508d110a26c4a8d519a33c6b8c51862e43443446399a1365f8d513e2e42fcc311e29c23ccb0ad1724684198a33c26cc90bd35cdf0d515a1b4658b911a254234d711e132408cf186344eb0bf19a2444a8c918a31c284c31726d85e8eb19e1962c44486911a6f82f4e312e2245c8e6324628c309b34438c758c91864a8db18e3e8758d5172344298c7186324658cf1ae5d8f219e38c5384d97e23436cb907d1726387197617e478a10b735c2e4cb0569d63585589b1d63184385b93229c4488f1b632c4f8e2132334c50e31be3146b87d1422cc5d9921d631c688c930c3ac718b91426a83e83c93632c3184d94e14e2a83e8e223c334c31ae34426cb70c7224628e61662642988914e2845b86d18a1f4830730e22dc298c31a22345d8e312a5882b45f843972314648e337ca90d515a36c1d44d8438be2844c8831ae6f89f0d538c2f4b707d3146892e0cb1aa38c688ad18a35ceb15227c3690a0b73146585b1ae36c548c70a63544f9463382dc6718a2f464881176354638c319629c2c8ab12227c7194a18a32c4f8b114e2ac5c8d11ae36c2989110a17e30c5b8cb1b6284558d11061aa30c9b14e1666b9be1ae2dc558bf12236c3989f10a30c6d17617e3146f8851ae3446d8d538c6691605b9c63c96a758a11666542b89911e2ac538c51aa25c2984f13e2545288311a2c45e86599e11e6d8b909935c688a308710628c5689f1561965884192a19e5c86185f1725e85f8a6112478649421b66a84189b1565985f8a11725384b8891666b9be32e1bc648a10fa20c6a86b12a29c5c8b119e35c2989f1b62a4278d133412e5f8d708d31436ca51061426a8d138c314658c918633c688b90fe28c6b89f1b65a93a0c92dc4a8d51ae33c3189f1862ac448b91be608294b71a2254358c318a18c344b51722b4508cf1b6698e7)
(br 106
(k 9 26 0x1525792a264558550fa36c6488513a2d45088309517636c6486519e608bd13e718cd1ae2ac6184c9a21ec4385918a2ccaf16a1725384a8bb11e678c70fa22430c548559622e42c85a97631c2e4c90c935c35c649a21a66d90a18615e628c711a33c4b8751063446d8d70fa2248104195635c648d310223c6187d0ea314678db1123486185a9a23246d85992e34c224bf24c1d42acb11ae27c448c912631c38cb50d72cc2ccdb2842846d8c30ea38c6b8ab1521a45f99a1c62a43b843962264418d310234434cbb2f4df0db1a6528ad0df1522e4688831121b63c8a710224c4589d0d6294568468a515e2f45d8a910e2b4658a734c2bcc90b112627c4a86f17a204308890d6324558d33041b46996e19e29c5d8d310e1e456881192224cd39c32c6b8870c532434c9d0d72cc2b4bd0b30de2dc4492a12a2dc4b8890de2784a8432bc102628c717a308598811922a46b0c50f22a46b89d166458438bd196418648cb15a3145a8af2c42c4628f60b72cc5e8c71862d43d926162668648c510230c478c715232cbb0a90df2c44988f18a30c418af0952344c8b50cd112558b718e538578a70ca1c4598a909210ac98a51321d45088b1122d45e8ad344eb)
(br 104
(k 9 26 0xc91ae1e42dcd311a19e36cb50c71ec35c8b1062f4559c60d72dcb10c72645482f4a70810e3224b70ee15c568538ce35c28c6309b1923346d8ad0b228c3896a1964f8568b52444c86498e3145486986997a2649d05917a5c8588c917624c6d8bf18e28c7d0c518e2742f4b91c62dc224d715e3280764a9ae2b43289109b1fc668a913227c5c82e4e329c5186b8630ea418338a716a658718fa1966395616a2e42f8c51362345e87f33cdf06296e2b4658bd0a235c558a319e2a4a528c5285698a30c314930aa194458ab0e6254378a116a2f43a8a917629c33c4085d9920f65e84d91a19b09c9d09529c2f48b05f28c24ca91421f4df0a50912f4678a11fc598718df14e1f45998e1be28c2f4c914e33c548c31425f8264a7334eb0389023245c88919e31c3e88314a1146681ccd318e5b8a90c72ac2dc750bd1a63245c88d1524a83f82e479334699960af0c62e45e8650e21a42a89511a1d4548793ac6b8b726431c518bd1a62a44a8cf27427c3a88516e2d4398911161325285f8a535c4e83e97a6086086097e2746b8b31362649304f1721ac4686f12a2944988b15e2dcb1093314e7)
(br 102
(k 8 26 0x26c658c50c12f4558659522bc32ca70d724c314ad0811a64386096e17a32cc30a917a2bc6b8cf14e4186586993220c61887182358608558c132c5d8bd186588c70c717a2a4588c115a16461885324e71b62845f8538c91022e419cab1522f436c588910c22a4409961b6418738db19e3245e8c31262dc628c71e432cd70c30f234cbf03c8b71a64089f16a31c5587509732c6b85897a2fcb337cdb16e1026286f0d72cc3047d12e3241f4b109b1d4348a119626439cbd0cb1324a82f46d8c919c5996a19e3d8588d7166244678730b6418628b71ce1ec4c87515a438264b70b732ca706796e26c388c915a2045997e17a2fc6786d1662ac628ad10236c308c91fc619d612636c3aca10ee2f42986f16a1d6538c915630c578c70b227c658a91a6528e3)
(k 10 41 0x13a5f877132204538a31661745d97a09515a5c9a620c5489b0e30de224188a915a26ca112627cdf0bf2bc38c750bf12e224cb11e20c4085c9420cc2786f14e1dc4e87138c518b31a624c4a8a90ba1ac5798e17e3085690a08737cb502d45c9be254398770ca2ec5389b2f4ab0cb2dc18e1be4386307f25c3a8810e22a4558b51761acbd13627c37c85037c9538ca10ce0e32f44e86b0d217c4c8670ee25ccb09d18e3285c95a15a6988915e2dc5398618e2f46994a15e2743189916234c228550be1d45488511e28c59883176294208b70df1a61045185f0e629c598bb0c22745b99619c38cb51f41ec658b133c2842b41c4ab12a1bc439ad38c2c83898e1cc1ccd30ab25c3f8b71021ac4d89f14e2e43185b0fa2d46587514a2c4478cf10a6b85c9b61a611a264558cf32c498e31b619619e2ecdf0da2b4288db0df1a47197227c0f6658e30b5264568bf1ae3085a84915a3886d8e32dc31ca51060c736c548e31322ec2dc718d61a6518488cf1b65c834ca326cbd0bf08934c718c718636c6b90a1a616e2b4bd1c62ec5588512e1b65489f106184498639462fc578df22c37c548db18e2dc418cb08a2cc5788512633c6b89f1c62fc8105e8b334c36cad12a2fc6783d1be1be5d85c8be1be2b4710fa32c36cb71ae3a8568b319e38c658d71061f45b8951565382ec5499638c358a70c225c2f4c3116264568af16e35c6786512620c52962738658e70df2846788d0e31061ac348bb102638518fa18e5289b0a317e1dc679a62cc4984c84d9466d8678e729c33c63831136294418639ae17a5989318638c38cad1b65a8718b31b6428658c712234c6d88514a24c5b9521862545e89910a25c174db1462bc30ce30db2d42fcb314a1be538116739962cc8d09b146678618cb19e294a912619e2b4d30739962b4499ae588678c71862b45d8811b62845487915e558638cb05a194448b10e71be31c32976294538a309719629cbd0c738c18c30cc722c34c568cb19e4d8678c712a22caf0ad24c33cab0cf1b628c4a96a13228c659ae5c9d60bb0c32f42ecd31521f4478ad0d318632cc70d718c22cb139c1627395e18e498739722344d8cf1421962545287b12623c5686911a2d46d82f4e7186638d30a528430ccf0ad1ce1242546d8271262ecc319e5789b05f9a631c68c6d9861e44d8bd2dc30c6d8af18e5c9c62ac5986d85f9462e4698a909532c5a87b0db2b47385b9c61c64185f8b70be204658e71d436cc30db19e4986d9661b6558738679ae2ccb10db2f4eb1be60831c659ce174518af0ea1ce608d712e1ce4c8b917a2c4678b71862844a8d30910cb39c1dcdb17634c2e4a30bd2b42645497e12639c658d326c36c698a917e20c5d0cb17a23c5c87118e5086195e1b630c3496a1b65b825c8f172136598b52c423cd737c46828ccf18e26c528a70cf2c4558c103b99e204558ad0c6164508a71622e428c9535c37c5186918e0726796e162598c30678b30fe31cbd1862846b8c134ceb0eb1822b4298438eb31c31c7d1a61d62dcd71721822b46b93212e304738d71d413a5288716234cbf0c10bd32c568ab1865d9c662831c1745a9822b45f8bb17a18e388a717226c214d338c38cd71463144c86584e8af314678b50ce2245f8770cf2dc5389f09f2b429c5881e97630c518ad10a204508892e4314d706713a6384186508123ca937c38c35cd31324a838cc119633c6b8a315e264a50c517213a314e31121964a85a95228c32cbb14a08f214578d331c274bd0db15a2dcbf3ac1126b8db15a1ec3a8a114e2e4b305698e2dc3e8718ad13e33c4d8db34c34c678a31ec34cc30c706f36c678a90fa27c5b95e12258838c499522f43189518634cc1049966136718bd19e15e3acb11b65a8678699b624c9909b15a32c4f8a91122fc418bd0f6538c539cc9)))))))))),
(br 117
(br 93
(k 8 35 0x1e46886114a28c3588d11e364408ab0ad37c3f8890793a41e49f05f2cc378b10df38c27cdb1721be508e119a1aa658658e114a364628df18635471889172334a704d8f232ccf07918a1bc348731922544f8df0fe28c678cd11a284b70d919a2c41b8b31b62e43f9ae0f20f25088d1262a4618c50ea2e46687f16e738748c50ae0fc478ab0fa1ac3788910215a708a51ae36c6c85299e1b2648b113e1be6586c9421425986c8bd38c20c598c539c37cd1172578ed1ba1d237c658ed13e39c668dd2fc39c568cd0b718623c4c9aa1d22b45b94a31c17a579662fc18cd70af11a588e319219635c6688911a38c598bf18e29c9b0ad17a7085e81f0f21fc558c91c639c668c73146e8ed1a22e497)
(k 10 36 0x1ba354638bf156334689d238c4189112e3745f87d34e14c6392a126618cf09323c5883b0e217c4c84985598a29c708e319e31c31c870cd23c334c31b61c24c8639a21c26a8678b316e31ca50bf0b3354b121430c5f8cd18e33ca10df18a31c6e8c31aa56838c568e115227c688a72146f84294a244314d511231c3e8952341c6668c719e314d70bf19e2646887d0d13a46e8b313e244568cd1aa31cbd1da2e4790cd18a3443e8db1862c45f8c71c219a5986c94e33c6a8ed0ad16e38c6389b13e1c6538bf1662c4528588b30c6254d50d935c2dcdb0b5344254cf0d514a36c378d714e68c5f8cf20c1b2668b51623449906391a2946b8830fa2fc6e8cf1b6748ed214334638b11c218e718638e326c16e6694e19a6d8a50b71d2354709661c22cc2545f11e294719be19a38c6f8de0f20f27199e3b4930b319a2b4718bf16e35c2dc619021c6678ed0c316e3548d0cd374a10d10de26c428490fa2943c86b0d229c638b30931b26a8e317e0d218e718b337c33c6e9b704a2143286f0c626c568b51424c84f84d19e7482f8d114e6d8ed2f45c8ce0c516e14e678e31661f4588d515a15a618a51b637c930ca2346b8990a50db2dc29cb311a3245887518a3846a8c30cf2ac24c538bf1ae33c5893e1b6568679c6428478bf16e24c6787b1c63446f94216633c6d8c91c62b4708df1ba5e8ed1726084b8b50a737c3a86d10216a678a918e1c229c5a89b09a2044c8611ba12e598c118e5e8d70c118e568588a71b26686f9c60f2374638a71ae3345a8cf1325b8b91da658608d51be2fc6b86099623c284890df37435cdb0a72ac6384f95a1ba618718db1be244638531d229c6c8971962b44c8cd2dc19e37c418d714e22471982628b91923b47f0a11aa224678a515635c748db19a2b42b89b18a38c1ae628bf1c236c678cd364314a719219e30c6089f1aa2b4314df1b63246692619e14e628629d2264334b31861ec378db1ae26c478bf1ba234b71721aa15a4985496229c5f8539be33c668b91c66585f8c50ab37c4c87b192196748e11661966e8a10e90ea204930751d22fcd10df0cb1be3a90e2b416a678d914e2b43f8e327c5c8529b6334bd1da458102748d518e6286e91218a2243c8df11e27c558dd384254d70df2cc24c638951662f4630c130c31c9917e1aa1aa468d71c25387094217e3a46b87d1ba27c4d8c31025884985f0933545288711629c558a11866883443897a3744d89f1623244b86197e21c558c716e35cdb0b318e658d90c5106164498950df2244c8e90e925c20c298ee2dc618a11c232c6c99e3b43046f88d13631c5b8971c2224568cb1622fc618d71b2718b92bc30c164c50fa1b43f89f1ba2dc5688b0b11aa30c408ab1362dc2dce30dd3849307f1624c83145587713e384af234598bf0499ba2b4619421261f4508dd17e3147305198a678639b615a648ed0ad18a1dc3f8ed0da2044588735c2cc5685696238c478a71da658638d11823b431ccb0ed2cc4c8bf19e314264d51b65e8628bd10e2dc638610de204708c91c61dc16e6a92a18e4d8ab0bd2942b4e91321c65984991e2fc294a711a1966b8d11b633c768f22e4d30d51b62b4528649523043045b8870f2538639222fc4c8a105f883146204c118e21c354b30bf264469a2182558344931b6184b50cb33c284568548c71062b44586705e264cb1ae25c5a8cf1b65886f8569b634c2b8cb12629c3a8cf0e22dc5f8ab14625c3b87b30c2344484194e35c6786095630cc50568970fa518c708b21c2f83a9561b4488638f227c2acc116608337ca70df2a429cd50a9314bd0a70d12f4628ad1262c4658b719230c3f99a2e4e7))
(br 113
(k 10 30 0xe90e92b4708dd1263446a8b92bc628490c206f14e234618ed1d22e47098e152628d119c4b87f0f22c44a89d11618e3a4284970f61b43b4db1a21366786896e29c28c5384d98e2dcc90c92543248b0b714e0c22346d92e3245e8cf3543243b8648cf1aa2ec6d8a72847f0b714233cbf0bf04994236c569922947488517a3449d0b314e2dc6d84319611c3d8911761fc4088f18e33c58986093294c506a9462cc428ad15e2f4e10c70ed29c578c30c31c24985f96e1924a85f98a18e3b8628912c4254bb17a18e5085b8ed18e384a30539864e83e8ed14624c578e11964b9ce2e4c106395a28c648a518a25c2a87f0f22e45889d12a224459ae15e1ac708dd0ee33c408bf1721fc548c50f63243c8d51b61544e86711628c4a8b12d4708a12d4738711da16e3685093e16e468508f62fc3f8730a11c2344970d11925287391615e4d8284d12c434451926314374bb06f14231c28ced07a2cc5d8bf0a5314678b11c2608790c517e3b4738890811126e864952658438cb126304528c916a6a8b934c63c7386d14a2bc708b31b62c46b88d13a2ec5f8b90ea2f474883186214568912ac1f44e8d30da2042949f11a2b4314e114218a5586991e1663a88309724427cbd05b9a60fe568bd1c2638658ad1262044b9ba0a53544b88f10231c288659ba3b84294e2c4314698dd11a31c314bd14e2ccbf04296e254688a112e1d4469ae39c2c4648539462847086b1ce254468b315a2146a8db2d4d90a10dd1f42bc6e96e2345582dcdd1726285b8af2ec2dc578dd1262e4549360fa3745c86b1262bc830a918a2e4588bd1262ec770c90d9314508a51762bc1f4cb2fc2845c8c911e24c5b98e17e19631ca10ee25c288c91762dc588ab09b3146e8b91bc2fc6e8d92cc2fcd70bb172324658b31ae2fc6e9161761b25f8c71662bc548b11822b45b8d729c1e45b89717217a5985c8de136538ab0912745d8c71b62bc6b9860a1354618b71622fc628b91b65a9ca17a3743742c9ca21c5686a9ae0c21c495052902398a30bd15a4585b9b21ba2b44a8d916e33c6f0810f62ac1dc7119e28c4588f1b22349d0d51ba1bcbb0d916a5f8678bd1ae3745688d09d2fc408bb16e17e769121462246c89515a26c4087d0c32d44689f16e2ec768d51ba32c6792231c374729a6196122618b50fa37430c8714e1ca4f88d09f13a1fc9309f1765986a9462b4698c71b2508398a107532c4f8d91ca2b4b10870952d45b86994e17c27c9b0d224c4189117a0ea29cab1ae31cd11d22e4df)
(br 115
(k 10 35 0x15629c6e8730c6254498b31a23245f85598612e1265487319e22425c679662945588b08723c378248751b42a44b95a658a117627c1a46589916236c6196e2f4e514614e30c1f4e11561625786e94627c5f8bb0e112a1165e9061ca3484a932156768a51422742ec5b8dd14e284448c9354176458459863845b88110a23c5889f1466b8348e917e1166b85d9aa6284989d14e204568971321da5186294a0da558bf09908929ce50a703d3145293e324619960af2445f85e93e17e7487d08b2142945199615e2fcd70933142845393a1ae28cb70991d24a8e5344c10c90ce394518893563a45a8c519e2c428cbd0648d128c608b51561a2598c51d21ba658408bd14a44867962248648e92342443049514a2a45e8b517c24c528a91b61545e8c92fc17c6888d1922f4368cf146254498b50fe1bc9f0ae18230c5487f16a27ca11c20c92cc618810a21ec388ab19638419ce914a2d46d96e17a32c7686d19e36c7088d1664b8748cb0de394708a519e30c7688d1b62cc5186d17a2d83386d9923945886917e152658339d233c5a87f12a3845e8c51cc24c344cb0c128c648b3152234748e11d411e618689262ac3d8a51ba28c5f8b310e1923a8419da1866d874952384af0e11d224465976638538c31523c8970b6304338631866584f90e0a24186590a1624086b0a718e6886892a1621ca61932186264b70c32346786897a1962dc638cf10a304569d21862ac428811a22dc608f622419e304933240ce658c91122f4b50ad28432c478dd18e1524984993e1ec6789517a224648a118a398ed0cb35c30c748d11da2645484c88132c158549ba1da3d8d728c6a825465ca3304368931963147487f1ba5d99a2e429c14e648ed17663c2ecbd09f25c30c771a21a2294930d11ac6b8ab304468af0830a7324768af14a35ca3028cc1294398c312e2ac4686087311a2a4bd15e1da6486491612a6b91e36c35c508509462a4578e92641d4b30a719231c234a51ae2ec4c8b31b65b8478a917a2cc528991da3244f8cf1b65a85a8c71b6324378b31e43045a8cd14e2dc4c85a8a53b45d8768e619a4587f166324cb07b1461ac5a88911e334748930c33046b86094e18e2cccb0b326415c1acc11025e8528d70e2334749160da264608932acad0cd17a1265684a8fa1164785d95e1c4678db354728b934c29c5088f0912cc5c89f16e3742fcdb0b93144085c99e156156254b117e23c308711b62845c9861620be5a8831760d65987285513e3846e8932ac538bf0930ea22ca50c51b63985a9461ba618b932c2a4658b911228ccd0b314212a5d8db0e227c4987d14e21c728d515e32c5c9a63a428419cb11d2384428bf31cdf)
(br 111
(k 10 36 0x18a618bf0c33b45e8499a21a2708a70ea264588588c314635c871a62f87516222c384a11ae1ae5f81ccd12542f4c30492ec538990bd3b4348d305f12a21c499b2196728289b65585e8bf0fc2847702a8d93448d0ab17e2ec698c51c25b8708cb27c3787d0a31922d45b8508a335c2c87096230c1566b8d11c42746890e1ae4f8388d10fa4184f99a1ae2d4618b125427cbb0b117628c418b70e21b2558cd1267682f4d11ae2dc5a8631764686884e99618c4a8ed0b228ca905892a5f82c4c33141da618769423646b8c913e38434c709a22ac8f04e96e2c4204c31962d45f84098a4d85b86198a3945f9b63d8508bb0bb30c458db0db2641a236c6932a4683487d17e12c8f0bf14e488e10a712a2ec3b87306a3849b0b52c430ccd0af17e6285e9b219224c2ec8b0a136c30c8719a1bc2fc9b1621626cb4e15230c8309315e2f4d30c30d12c45a8d71763842c45d8db26430ca90c91fc2d48d0c920c36c4a9a6116628cd0d31a22ec6297a1626cb320d230c5f8750e635c3b8cd0b121c344e10bf314698be1862a45d8af0af34c668e114436c708c527c0c2768e50fe1f44888b17e3445d89f18a2c46c85f9c213e6d8d31ecd50831563245d8bd1c21f4468a91a615c4f87f19a5682145697a2d45f84798a28c3149d09b1c24a8569b21c2314b70b717a4885e8ed13214c628569b223c630a11963b44289111e72835ccb2a43245f8bb1ca264db0d71b23b47286513217a5d8db16e34cab0af16e2ac9f0db1a632c5d8c52c426c5f8b11a66a91217e3544f87314e28c558a11ae17e5a8db1761ae568d30bf2dc284b10a11b62fc558cb3842fc618a11326c86586f1c234c5f8d914e196384538d32acbd0db0a13547688d17e2b46b8bd1b26696604d9a62a46c85d926768ab17e2c42fcb70b527c354a70cd2b41426c89f35c17a558488bb24c3889f0d33146b99609f314428830a61dc478d51522fc6c8d719a0cc4687b0ea29c508ad1ca2ecc90ad18a354238e516a35c379320a715a6485b146204558d907914219ccd0cd3142ace51326d94a1b608726c34ce11b2394ad17a17a5987097617a19c538851ca364709061c26a85984e9c22ec6a8ae1c24585689b1ac334950db2d42bc4e8b5264152408db1a43847b05699a364ab08330c294698db1aa2145498a0871261543599230c458e132c28c5589b1c23645d88b132688648af1962546c88b1863341d4264cd2ac2bcd327ccf05099634c6c8810612dc688509561b24a89113214a5a86995a1924684d8af1462aca90cf142598598670d22645a8a912a1ac4f8d908b3444d8b718a354569620b13645589916a314578cf0a324c5686b9662dc6a9866e823c4a8c919e13e254930a515a314388952ec0de668dd2643748d04799a3243e8db21c324890d73b436cbf0cb2f4364598db15a32c4a906338e131c748b9)
(br 109
(k 9 26 0x1267498e3043a4dd14226c398c31c233c991ba26c628571c20f6618429661c25b86189910a224708c119c5c9ca1d22dc708bb1840e12844d8b9394408c71bc3944689b1623745688f0891962dc4988d3845d84d93e2945c99a08f3842e4e509b30c3947088d27c384cf0e51c24c87496e1ca2d8618b91fc5f9b21ca3646589b1723246b86b9821823c8c317e37466916142364158c11d21ba4c88d18a1d25f8568b330c394e10dd1b23847f0e11843a4bb17233c910e51ae26c35cdd18a35418c418c33341b85689106e7085394a1c24285d9d22fc2942accb1761ec618cf17e6c8c918e4b8558cd32ce517a3543d8610e122c4689f14a2c45d8d71923a41ca668e92dc374629822fc5c93a182162708d914e1b25086695a1d2528c31322f46a8b928c0b3112668e118623c6e8a53944b8a317e31c748bb1ae2e4a90dd1d23842eca10bd2343c8bf1ae32435cc10e514e528b913a364af0e907d31c678cd1c23745e8ab1662e4729a61a6688698c1093284678890f21cc4e8b316e3842f4d70b71a64d8304bb294304398a91464286085992e34caf02b8d3304589561762bc911861866a86095a2e42a4bf0d329ced)
(br 107
(k 9 32 0x3949b04d9ca6c8c304d8bb364e115e1b233c5287f11e21cc50d2324c10c134c1ca609660ea284578d11922e45583311a3144a85719e3b47094e1822bc8b0ce15e08713e628dd1022ace117e2ec678cd1422e4529461da304428cf17a17a394d30d32bc2f4c50d32d41a67099210a618cd172568708c10e11862745a8af1162b4e50e520c34ca314a15e5d8304e11bc4385198a2ac6685088517a768b90bb2fc364d126433c628c917214c558a711a1cc4e8b519a364598d30cd3b4b71327682b17a16c358af14e142728e11b20f64487698a0f6478508fe18a4185e92e37434c728e11b22dc3490e1da3845b8a616e3b8529461da4d829cc115a284c30e133c16a768c714e33c6e8e51c25585393e1da1da638d91ba588c917265820c3986314232c449ca3745c86e96e334648b335417a294d918629c488af15a1e42b46c8b31a213e5282f94e1a21445392e09217c950aa1b23a84587f2745898232c5a817cc31da1625a8cb31c2b4ab17218e5f822cd91a24c85a96e1962bc6c88116e1fc538bf1a2304568b934ce9)
(br 105
(k 9 24 0xc519a2b45a84a93613e458538c72a431cd505297e2dcbb05395a2fccf24c24c6a92e22426c5a8b118a29c4c85596e204d90951362ec2c45f10229c5f8a91322ac5b95e09f11e528b50a92bc3e85290225c3f9962e4e9166374334538bf1022344d8970cf196364478b30f2234d509919a438598bb1b224c3b8b114621c5f8b72bc2ccdd0479262fc3185513e1443c8c9102284668dd2546883445792e2fc3b89b12a3546c97a1b229c688b1102374b5384d9166294364870e629c3a48b0d923c364890cf2d42b4b10749b2558790a50b321c6e8b51622ac4a94215a618509521d22b4588cd18a2ac618c724c2b44a8669825e86685d9d22ac3a495186374628a917a2d4648ee09217c3a8a51661ac648a1156578498991b22bc5088b12a2ccbf0cf0d66b41b8dd05e1fcc888b0f6254418bf16626c2d4af17a2ac3883b9825182c49318a2b45d8629161422b4970a32f424c7493610e598af0b12ac5f996768e5)
(br 103
(k 9 29 0x16a40865956284334990c51cc288c70ea18a6485d0af20c32cd509b2c43246192608b3444d94a1864a8429ba2242bc6c8c32b43042dcd9116324364b107f2246285296a30cbf0559961325b8af1361c4448bf192599ca29c2546284d9623744e84d8a71422c43f89d3343045c8cb1e43a8d10b72a4364af0d9196304364af10a1b24b89b0cd2a45c95a0ab364c90d515a0c45c85f1ba18c2a8b719226c5f8890f22a4b30ad0f22cc578c920ce10cb17e2e43c8ab14e2942b49b0932d4364648993943945c8a50f216a439161ca4a8264e5192418728c917226c539662a46184a8c11ca639da14a304568cd1b219220c4a84194a1cc5584717e1ec619da1da32cb30cd0e52dcc71522e4264d11aa374bb07698232c6289f19a354688bf1162ecbd0ed0ed3742c8430da2a44d8c7182314668c90ae294588d11aa27c5794607b2b45d8b31822944583b9922dc324af1963444f8419861363245b8609da2645486118631c388cb1a24b87296214a30c458d11961d4548b713e20ca70608a513e2c4448c33946697e2e4e9)
(br 101
(k 9 31 0x3a46e89f1521fc5e8bf1921542c8570de19c45897142344568364973843c8930bd1562dc3489f13616e3446c8c50f60da5e8b50bd23ce909d18a1645e8a90e217a3c8570c216c4d8a7294274b315a1c25099a1322f42743a4bd16a22c668a90a21dcc30fa23c448628c30e23442b84891e154398a90a66486f06f17a528294619d2224bf08917e264148831a22045294214a1d4668c516a18c448a12ac30c558b52b430c748a90fa3345f8598ea23c688548d105e508288a11ec4c96e7287487b11e2cc688a11062fc3a8729562b45287913a19c4f8e11ba364af0e919227c3f84e99a344418e10e9364364ad1522446e97615e3146687714a1ca598c91b21a45f8a11a2374c103e8d10b51523241d4af2845285295a728771661ca2d4418b31a25e8bb0753341ca5a8e13644f8c5186374d50a517e16e2a45099a354688d91ba384c70c119a314648bd0962944488716a26c688d528c3a4639621c22846884b95a1fc1a23a49726c294438b70aa31c730ad1c24c8438b612e21c770e13142846c8d10762cc4c86c9d21c42bcc52ac3846c94614a3482bca1354588748c718a2acb505a9ca4983d8d918e2d43f89b1c25f872986768b9)
(k 10 32 0xe111e2a43844f9762e4384d50b90bb27cd90bb2cc33426c509826e8568e109f3646e8c5172438648c10c9314324d11b2374af07098a364338331ba354688b91dc116708fe1ca3343b86b12a2845e82b0dd2cc1ba2bc3e8e1394d115a2e43445c8b31ba6a8709921726c8a524c164668e10ee0fc5788d16a0a1384d51922e45e8610bb3146c8f618215e7280b0b617c528d50fe3346c8a91422543d8c91a2374830cd1b25182ec6c9c23042dcc91a22e4518b329c2e43346c85b94e344bb1ba5586e87299a3542d4d91c2122394668b92dc529ca304628b10962ac354791223245e8991fc3642e8cd14a20c5e86a90a388608e51c22d45e8ab1724a85b8e529c29c890b516e29c608dd172378668ad1822242dca71622445e8b91dc334428c11323245e8b92741aa6c85999a5186c90219a3645c8b11f424c628c9172398728d91aa5784f8c90633544d86499a19a708608cd2746e84c8d91ba3245b95e182488b92ec204458510b5214608e10cd182308264b32743e8910e52bc3946708521c394b10cd28c448a71b22e48d0b72a4e90ab19221c1dce90361c2628a714a354688b91ca19c4e8d90a109312e568e91563943948914e1ba348950a110a468a313a264548d514a2e42744d8a30a13044b99a598608cd1d23643a4e10e21a23e85091a142528b113628c1bcad0e13142b4508d11ca33462926182344911ba2a4bb0710611826c8c51aa3945d895162344364910c91dc368588b610a24c599c226425ca50d93a424c8d0931b2354a30853740f66a8c90ee254294d114e24c4e899166374709421aa28c6884c9ca364af0cd2a42cc688609ca22424c2ec3b3641766c9325596e768669262c4158710e12bc3b86b0da3345b8691421bc6a9822a4648a71562cc5e8d114a2744186485d8850561e4d88711021ac4b8cd09f284e111a1c2558dd18a1261cc5996e14224c4e8a50c620c598c91fc2ac770e12d45784497a2a4e50e518a304668d11761ba5786892e1823986e8d124419c1dcc13841823946e98a3445d83f0e2384449560be24c3c86514a2a4398dd1c219a384d486d0ea0cc8d0de2bc530e52c4384b30e52dc394a70bd18a3446e8a9122194588af1664c9d22e424c4487114629c3b88d142324314ab1622cc5e89919a3445c8bb36424c384b71ca354688ab17610a518dd1622bc2ac1c4c91aa28c6e9b219216e26cd91522945d8b11ba344748fa1b25a8b93b4bf0314d909d1b26686a96a1ec688810d92bc25c5788d2cc314bb0cd2b43042d4d515a5e9c212e3544088b1062444e8b10de1dc6c97e1a41166c8c51aa2ec374670f22b44183647084d9165e8873042f48f16e2d44c8bf3a4548334d516628c5489317a16c458dd1761dc488811562bced06892e2ac5f8851262743147089d1da5b82f4c52b425c5694e14e16e2ace1304384668bf0ce2445a89d1522bc5e8991da2b4b33945c9860bb1a22a4629aa1824d8a312a1c44386108f2dc588498a5162354b30f618a558d90689ca618b90c10c31ac558b11b23142c4d50429ca2bcad0ab1ec2c47d0c12fc2dc4787d15a314cd0e52ec264588619aa3345d8c1192328a9172748468d50a93344486304695e2fc991620b13945b091304304bd0c11ba364618e92ac096558b32943946095a23c3886e8e52ec5c9da0b73744c8a907e2844a8c51762e44f8c31923346c8bd1d24b87496a384c7)))))))))),
(br 98
(k 10 34 0x638d719a26c35ca50e718e18442889176688739b633c5b8bd16630c5c8951ba65986738a119e31c5a8b71ae1c432c508b724c2c42c4792f42e49f15a0d72a45c94a1522c4498c617a578589a216230c3889919621cdb0bd1865f8678678f236c588711ba1624f89709d2fc528b90cb3342e4b715e5985c8dd17a2cc568b119e4486b8c316a374318db17e244bb37c30c4e82ccbf17618c1c84115a2dc6b8651961143b8428f239c5798219a304610578ad11a27c368b7162184c120c2dc890bb2d45c9c21be17c4486f16e18c3486d0419be4f8d717a33c688b50a917a33c3789932c274db0a52ec37cdd0f22cc708a712a6484b8649261be20ca51b62b4598b50de29c468e705d93e1966b8e712e334509c21c25e86d8d117231cb73641266f86e9b231c6d8b11361bc308e110a27c508650db186384478ce27413e7098229c3644e89713e29c5b8c713636cbd15e15e3746f9760bb3846688f16e2646c91a17236c609ce3247f0c91062c45f8cd1b626c2a4b3182192658d71a21bc5a8a718e364469a615a2c4648b70d932c5c8d31ba5586c8b70b731c4a8d31961260d22cc9915a2dc679821ce34cb1032ce71362ecc11ba35c618c923c2b46993e7185d85d9922a4374e318e1962ac548bd1c63748919e1565886f97e11238ccd0891922645b8d912e2fc3286b19e27c9107b384688658bd1522ac384ad0ab2bc156659122fc688cf30c38c558e11625c8548b71562c47189f12e2fc6084c9721ba30cbb1a21b22c4af0df3243045b94e102304e120ce50dd0e52ac394e316a2cc3186e857966394c10e326c2dc3f8339ba2ac7199a1ca2bc6685e97e39c5b8912241ca578cb136478578e324c1666694a11a0aa6e87916629c498650de20c5a8ad18239cd90e52e41566c9b61962d4738e31322ac6687397e384c708508d304638b115e2a4668770f626c304570cb1d429cb9132394d33a4374448599ce3444d85f0b31766486397a15e5581645d8ad19c5d0c71ba5b8489a71b43448d0af0ee31c649ae0c3176528b317a6c86c8b729c1dce10ad0c73a44787d11221c2e86d1623247381a43b8f26f90a1b22dc6e8d11ce35c6383c9be3241dc5e8df1b2488c218e7183c8af1621bc7089519235c638e32e41862f8e30ca1fc488d72a42146f99e0df19c678a90672cc7486d1c61846b8b91b21f44696a1ae38c2dcc915a2ac6e8a716630c468a517a2ec708e72742dc2b4c91ce31c4a8ab1a215631c4697a0f27186f9860ea2b4b107933c3f8a725c1b22ac3589b1c25b8cf14e35c738e31626685389334c3a4538df0b32dc568d11a633c6b83d9ce609d61761ba0f6708e9162184418db1426085d99633c648e30bb14e0ac4c8bd0c21bc448950f22bc658e91ae324d30cb2d432c748d615a5f8749261021d236c14895196104318cd0c22a4a50f6132598b510e1665c8b116e6f85d8d71ce2c4648b71a238c6e8e923c1a67495615a2ac658991522e4e53b434c5d8e70d315e748b713e23c38c739b20d33644087915e33c5b8d11ac2cced0e31ce438468d31d2204428cf0d3244588c911e3645b8ab12e30c6d0af176568d708d15e32c5d89b1ba1ecc705d9ce1666c8bd15e31c4e8a10af1a636c5f05992e39c768990d2244309521665c85d9ae33c689be136244e104695e0f22cc950aa3245e8d91121125484688929417c9d0d92dc2343b87b13a2dc449221022445d936122708c10af0ea5885d89718e1c44e8ab1522246c8c91c230c5895a15e6b8ed3acd5)
(br 116
(k 10 34 0x6d8cb1aa30c2e4cf17e2b425c539970e22143f85395e14e6e8ab17e32c5a8d51925e9d605197a7589508620c2a8b7162264569a21d62f422ccb09e184568951062042dc910fe6446a8c91621cc6885710a3846186715e368558cf11e21c4b8e31220f2294d50d52bc648c317e3847388b10a3745a9760eb2fc3388f1061144a8911562dc6e8d518632c738b51ae1ba33c3382d0ca204568e717e2d46a8d710e5c8b11c628c7086115e548a10e31ae33c30c950d72c41bc618da1b630c910d715435ca90a71f41f4750ad2fc30c6b91a17e35cd11061c624cb908b17e1264288117630c418650ea28435cd11b63245a94a12a294498eb0d21f4418b515e1fc27cd11c63243a8b11b6234bd0ad0792f45f9c209538c708d713e2ec5f8930733445a8b939c30c598db15235c5c8a717e6e9821ae0d24689908b11e12a29c508992bc6d96a11a15e22c5096a5b84885792a35c468ba16a36c458e318229c408991f428c338c11d439c718d72a43046d8c91ae4187383e8e73044c8cf25c39cab0e72fc38c6484794e36c234b119e56822caf1122b4478589421ac5f8cf354132488d70e719ccb08d152204498cf17e2b4b90e70ce33c618a312a32440976384c707917e114398c917a2d47087b156294468bb0bf3444483c9661ac5b8831421a22145e8cf196244368e119c2ec708d11c62cc738c930419c508d510a38c5c87d28c2a4dd0871c238c738b319232c5b8a91ba5782f4670f66644f87599617e678659662d4578e112237a26c708a51225d8dd1c63247f0671122bcc73342a411e468e131c608d70d72c44585f10a2fc29ca517615e31c5c88517e6a85d86b9ce4f85888914e27c528469521ec6d8bb0af354b50ab12a304cd05a91e1e4518850ae17c23c890a517e28c3283330439c8118609e358771621ec294ab1763acd10a71aa2144f8b70852c4358348e72944b8638529724988333cd33ac5587d1a22a42a8a10bd30436854972116224348de24c6585e9020ab0e2154bd20c214b30b52c430c7f11e06d13e5b89310a3045a8db1020fc449990b516e2184c8292f4a50a716e4386b8b51d429c0a4529ae32c3a91a13e2d4688611262e427c689ae25c598cb132204294750b72c42146511a2e83688f0c22e43e88d24427c770972b430cc70db0db2943f8990861c4408639520ce5e8b11422445c9aa1ae23c5389f15614a6588716a24c5c8a11822b4dd07f0a510a2d44c8f21bc438ad0e22846a8c706720c3a8638fa3745499a39cd90d115a192578eb10e25c6c8930f228c2bc5694e2c4344658ad2d431c6591e0cf0e47589327c6e8618cb2f418e539421422d4175a91ba30c758c98f22043644f8fa194192458eb1a22c4478cf1824b8508eb24c324758e6192638e21ba284608651661a4478b11aa5f8cd0c318e2fc6e84599e3ac294950a52c415cc10a52d432c558c31824388f0a10fa6884c99a468214a5142192578649621ec408639322f431c4697e17a4b8d90af1662ac63887192618598eb1424f86891e12e354668a5254294b50b519230c43897132718fe14631c4c97219a11233cc312223c588eb10e24c508559ba2d4538af09138c28cb91b25484b86696623c588d90452044f87d0de2d419c991c6152618a70cd344b739432c578589a61a63a8dd1aa1a6528a10d316e6c8458d31622946e8d921422431c8d1aa36c458b10a7244364970cb1a6528e11ba5a831ca909b364708dd2ec22c6395a17225cb31a22f42843e8e119e15e5e84d96215e384830d92e434ca70b92946898215e648448b30da0844886f0ea2d44b8399aa324284bb0e21764c88314a31c284bf0d92dc3445f8f21b25c84d97a182294d3334ed)
(br 110
(k 9 31 0xb91662145b8ad13a2343c8a50ab1c630c648324a12dc2dc5d0ad1dc3f8638c3234324890519864c88f0e72e424c5594a14a1ae32c9d19e599be18e5e8688c90aa1bc5e8bf11616e698c71ae548718c90df32c448611221fc2444a9a61ec498db18e2f4af06a9c639c5786a9be31c2fcd10ab2b433c6706889537c6388127428cb70d11ce4386397a1a64587393e16638c638fe36cb5186738671221bc2487b0da2845c8a919e192578d51a22d46d8651062fc6b89317a588a70c70b61ce4986d1a21a45f8b9122214548b51a628c4d88d1be6086586593e29c6b8b919e224648d31522c46d8871462cc5f8e3334ab1c639c528439221744483b0fa1963c85c9061be5886593e1ce3787394e19a2743c8b114e4c86f9020c91726f95213e21c19c73956388738bf15a4786596a17232c3086f14e2d4718e718e3247f0df1c65186f8a916232c2c4bf19e2e4668e722c39cc117a34cd909d0e328c6d89116215e5689b1262f434cc10b316233c951ae15e2dc568d71824785190e1a62f44a8db1ae1a4568b110e4f8c917219e538ab3843046481d48513a324528771022844a8890fa37cd11c636c3644597a16636ccf08513e39c378551162bc6c8db1ae33c5e8e324c33c57922182344c70b718e324ab0c12fc24c508af0e32f46d8a71b235c36cc70c71ae2e4c107b15229cbf28ce506a92a116cc86b1b61aa4c8458c2102478478b51b65985a9a212a344a509f1661825794e13e2bc598c11b6344638fe2e4354b10852a413e5b8c31c22945c8609522ac32cc71624983f89307718c6d86b091134528bf0f23445a8378a529c5897a15629c5888913e21c3e8b514a6c9d60c71525185e8cf05f1164c8a51026c86c9561865b8e1192284478b30a31b23843c89b17a2b454859162344c10a3254364638e115a4184c879122304d30d335ced)
(br 118
(k 10 33 0x6b8db1c61be598738db1be31c990ad1742646b8d21263b8830d31b63a8a70df1ae548718719be4385586f91238c8f0db1862fc6994230cc70732942b4a90962345b8af11215a498568ee186478a73322ac418b20db0ce6f8fe1524b82bc5089917e1743f88f32c5a8a93941ae3946395a30c7d0e51b62cc518b718620c488da1c6152728f61ce15e6d8a116a1424c8a717638ccd0a10e734c34cdb0c738c4c86d91e1963c8659020a137c638b524c0be698c70ee284ab0c719a254738db1fc26c618e31c435c6995213216e6d8e31525186f92e1be5685a9ca29cbd05289d37c5189b11e1866386395a14634cd70a316e30c6d0e329c34c638bd1465585684c9be5f85d9ca1ae37c7190e588378df0c730c7186f9422ac6d8a716618631ce50e50c737c730cb1ca31c8b0cb13a36c498a12fc2cc6f92e39c31c9b06f0f637ccd0df1422bc7385911e24c6b9525c83a8e311e16e5984398e37c2bccb0a11ce698b11021c634ca70db2d42dca30cb2b415a6d8d31525281e4cd1962b45a8711a637c9b0b739431c3c84388d36c738df1ca5c9820651722fcdf16e224478a7182142718b50932bc37c1acc134c3045696618225c3c8570fa1bc619762acc909b1c632c6387194e0f238cb70a11ac4785c8a11965586d932156648334a112a2ac4d88f1be1424e8cb14a2344c8ad2cc21c378e716e1424d9520a137c21ccd11a12c378bf1561e42bc811722b46398619239c4296215632c37cdb1c62e426cb11ce2a4618b7224d505b99a2a42345d8bd28c5685f8e731c31c8f14215a20c5b8e711a31cc10c716e28c9309d1ae33428cb90d723c529ca13a558c93442a42ecad19619215a5d89b1b61a651877172608639061925b8639aa1764a8d70a91823245b9ca6785686797e1bc638610b33043b8a319622433c811061662fca70f2142468678d234c324ab0cb17e2842c88910a34cb50d32c4478e70c919e284698e715a32c910ad2f41f4739760f239cd10ad1a21bc6a8b71222f4558559a639c9b0729562b4284b71aa2d4408a91a239ca50bf0cb26c32cab0ba31c538a30632c4354b30c714e4985597a39cb90b71a239c598b9334d90c31961942ec5c8cf16a5686d8a325c364890872a42b4c916e10a2a4950c91966745c88d1ec3649b0b710a33c5c8cb15e2d4c10af17626c559a22fc25c294b7182364508b5334e1)
(br 114
(k 10 30 0x5f8c10b139c6b8639b63346a8b31763ac33c648e30c919e498264cb182324e70d515a37833c57996304950cf18238cbf1d627c2aca70b329439c5097a182588db2d436c608ad11e324b90db20c2b46b8db28c2c8668c10679222e4608db19a5687394a2ec15a4c8b91f427cbd0e72bc4b8658d728c2cc3b87d364304e306b9460f25683292e39c438751662bc2ccc90ad3342b4ab0cd33c2ac598970fa2e4334c92542f4d906f19a1ce658af1ae33c8365475820ccb2fc30438c9917a10a4f85c8de1826787192e1723a8659460ca28c3e8cf35c27cbf1763ac5530c35c658e71c6324638cf17e132599262fc24ca117227c738bb16a2cc6791608b1bc738b10fa27c6a8cf11e2486b93a19232c718b121433c39ccb1aa27c4790e1426d836cb51e4608eb0db2946682fcc91c62ec5289d11e12e568649ce2d45989f0b11ce6d8cd1d61c6264d529c2cc518ad19a1925f8bb0c91ac3346c99633c22c718cd264759863883047397e35c5c8a50ce2ac6d8cd14e214458870bb1ae3346c8c31d65685f8c91663046c89f14e36ca30c91862f4758cd27430c2ccc11222ec5e8cd19224c758bf10e308618cd1263245f8eb0f2364890d72841e46b9aa70830c2e4db1c22fc648cf3045e8a70ce22c17a6d85298633c649460e32ac708db1922f4d50db1863245e8af0bf31c2fc950c939c7b0b917a294738c923c0fa5f8e11922e4618e727436c718bd16220c618b314e214cd0a11b220c608c9186132668559ce0992d4649161822646f0c9254638668c32f4cb1d63f82fccf1c6122294cb1c215e2ec678b11c26d8718a51b633c588659ae0fa418e121c36c588e1254284678db10a204c10db1962547199a1b64c866899176166588e139c32c568a519e2ec32cab12a334638751c217624c658b3304c31d64684a86f1ce2b45988f0e72fc608a317215e718648e727c39c7193217e5886a90e15a2f4930a515a0f66599e182708d707f17a19666865932194338d91c639c428870bd28c234c115e1965689f0cd10e678b91ae618eb2a419a738a915e17c4c8739b231c31c8f1461c2508ab14e146384bd0c12342f4558af1b26a87092612a354b50c7186354498d63ac31c3d87f1062cc274b916a28c538eb1567183c88314215c1e88b1262345a8af1b217c478e31d61d6618599ce31c5e89932c32c7599e5b84184986f13233c3e85394a2bccb0ad2c424cc90479ce35c5b8c12cc2bc738c7102274b90c916e4f8648af16635c7b0cb33435ce10c916e33c528b91c2518578871c235c5688d18229cbb06590618e498b708319a35cb312a2ec578c91c2192384a306f1b25c9863acd106d89e38410cd716a32c308c9073156508951120e110cd50931ce30cbf0cf0866886a82f8cf1a2279021325c8738d1172478558c313e23c4a88d16e24c4c9c6176368708a51a22e4718d52742bc508e325c32c678d108a2e43689d0461723246917e30c30c9715a1867186d9aa1866b8b217e39c688b90d517e4585f93a1c23e85f8b22cc618ad0bf38c30cd70e31923846b90e32c650c91ae38424cbf1662dc6d84e9861c2738f618638c648b91422945b8e11b62b46b8d519e488344708c92ec65820ce330c30cad19e2dc244558a52cc284708c916e33c659161aa294db214176688c91222cc5f8e316e588718e10aa1865f86911e0ca5c8ad16239c528b72f4df)
(br 112
(k 9 29 0x304d70bb1ae2fc589be11a35c6708d1ae688548d721c1626b96e1be64825cdf2e425c204850c12a46f8b9142344649ce1ae5383b8b112e38c738871722ac5b8891d637c304cf13e2842eccb0cf324324db0cf17632c488db1361bc5885d11e1d4739b215e6886c94e568738930cb18237c5c88d1ce1824f85c9262cccf0c115a7187599215a618d70df28c508db07934427ca70c11a26992a0609b26b8539962ec448ab1c6196364ad0eb2bc598a10cb39c3648f1b61722cc4b8a31562bc4d8d71626f85c8c910233c598c309a2842b8a30de0f42d8e30fe39c5d9a234c9d224c124c4388f12e1823649b0c12c45c8630d71be11e6586327439c7f0cf1dc0ea659661be4a83a9461b26d85d9560df304338be29c37ceb06728432c6c8c12bc1fc678cb2dc19e508af18224c658d934c6894a1ce1664f8a717214e4a8739c61ce5886b95e17e508508e32dc3646f9522ac6885788f13e2945987b08a2ec689a636cb50db0a53443d8c117612a26ccf0cf0f64385d9d619e348528cf28437c2a4b717e3448904a95a32c9d0df36426c5b8cb16a1a42f84a9d628c3d8bb29c2bc5689d1822d45f8a7176344971c6668648418ab0f61d46c8bb1226f85c93a12a27c5f92626c378c309f18637c6698236c2b4a709f14a23c334a717e1ec5c8db1866586f8d31b638cb70df39cbd06796630c5f8c114217e2f4548c13340ea2fcb31e421c5e96e16e29c608bf19e4885096a182204488b71522f45a8a71c62845f93e16625467891294254549720b21566689711e2047585717e2d4718bd14e5686f9ae16617a6f8cd15a3ac33cd30713642c84f8b719e3c8d7172294b10ab344d5)
(br 108
(k 9 32 0x569c617a20c648db1c632c32ca537c6784b8b714a33c599d61c63ac2dc9f18633cd70eb1961866f8cf1b638cd50d7192508cd22c6886d8a515a3442dcd70d724c3ac831521d64685b93e31c2fc5690e17e649910b71bc294b311e32c308d50cd16231c6b89b1922dcc30ae1b450833c61972294438ad1921866b8db09b1b6688568a524c294cb37c670a50b236c588b917e35c3986b91e1d64c8ab10a324408571262f4678d10fe31c2e44d8ad16e204588a51921a24986d8c90ad2fc990b91666a86188935cdf0c90b735c5d8648eb2b4408db18e25c6a9c61b62e46f8e30bd30c2f4c912612e6b8d111e17e3ac6b932156668c71c432c7186318e538f20719363c96a6587f0eb2fc678991921ac4988316213c4b8ab0852cc5c85714a29c3acdb11a2f46b8a314210e2a46b8b70c32cc5288d13e2c45e85b9722b4678439966f8264cb17a1bc43865986324538cf1ae36c2b8a909e284cd0a10b735c2dc6492226c6a9c617e3ac718a53443545f85d11a1c4528cb1663445189713e15c5c8d719e36cb527415a4d85699236c528c313e2e46f9820a113e718bf12e30c638cf1722f4528db1aa698e7)
(br 106
(k 9 31 0xe71c62ec6886f8d3254344719021a252834ce733c34c6f0e729c16a698d6122254c90af1a66586f8d317629c688b50da33c3d96221c38c6486f10e34c5298617a34c890df10234c38cb90e3304648b110e1a6324e70c117233c5887197a1c65086f1a232c2c45f8e609137cd714a21c38cc90679a62cc648d139c2b0e30d728465912d88668d31b6344608c317a37c7190a26439c5d8cf1621ce608af10214c4387b1921a63244d8a510e334609b63441b8d7332598b916a16c3485306e6645e8af1a21f4162598d1214358689021324384f99235cdf14212235c6d8bb192718508bd30c33471996cb8718d30d119a2ec2e4b11a62343a8a519226c6d8bf37c4f8719962f87185f8d11621a46d8c937c304bb0de2dc538a5166334344e719634c9d05d8b339c688b70cd33c39ccb0449ce11e579a61a239cd888d25c2bc739720cd39c730df166618699361c62f8698de1a25a8d72a42ec438df14a12e6d8cb0b31527386d90a1b606a6991e32a34c7392a1ce36c990df1ce45822ce72c434c6f8e333c36c508e31762442f8811ae10e6586f17e1525386d8e71be29c198a917a268b102a44d39c6307b32436cb50df344610b31162ac5b8530be38c618cf0ca34436cdf0df2047305d8df39c4893e1a637c5e8a11a22d4658bf10e1ac648d713e448408718ea1c4648730d31b6324890e727c3d88b2e439c398c11c61ce35c718d137c508fa228578df17e2c44f87714a34c678b90c32f4658548cd12e1ec37cdb13a2bc264bb17e1ae608bd1a27386996e3c87395a1b6344c70cd0772546b8d109d3242d4cb0b72044d85d95a1924885a8ad05929c9f0459ce32ca90ad2f431cd308716e25c358ad0ee1244885517a37c318990c2344608d311631c7905497631c4f88b13613a658bd0f234c7505795a32cc30b31ae26439ca70da2543d962152196324b310a2ac638658e729c254d10cb30c27cd7224eb)
(br 104
(k 9 25 0x16e6b8db19e26c508bd0d32343247f06995e588990d327c619c62ac34c8317e21c668a90bb10228c4c8c915a31c5f86993a2a428cb90b91c63186b9361c64382f8b923c2746485f91e6d8648db1762844488f27c1cc26c9d11e2a45f84499a2e46396212a2146486517e1923a8d71b631c7d0bf09d32c548ad0e62843e8b91622f45d84a8671762f45a95e15e19c6506718e1043f8a90e62747193234cab087172679be19e28c558df1523243046f9361565d99224c4d8810b6224ce8ab1c65785e9320be33c7d0cf1bc156538df1fc254830c133438c5e8ab19a1b43e8a90ca5685596607928c698b30be2a43a8831125f8568539b64782acad31c2b4518bf21c334569867583acc717a1bc438cf1b6234668ab0be1644f8b71622846b94a05f98e6586599a19a4186591a1964c8a71922cc428b117a2842d434ca51721944d8810c931c668ab1322ccb703593e2fc658810fa18c328990b220c6b8cd0d32f435c5396e126638af304e7)
(k 10 30 0x6395e32c3b837cc31021846986397e0d331ccb0ce17e528970df12e34ccf1361be20c4b8c71a61546786914a204658b935c3789f14e5e838c3d8a91961d4ce83f146294568ab15e21c4f88516e6f9420911c66f89710e27c6996a2fc4f9be25cc32f45787718e2dc528b51761bc1685c9a60bb122718cb16a6b85b95229c5586d0e333c5992a05e9722944f8b316e17e659be2bc2fcc70df2d4428bb19e17e698698c719e1d4488a535c418ca0d32e4558b317e33c6185e9961be5087914a17a5a8851763e84b8698618bf37ce30e32143288313e29c548c716a26c528cf2c42e4db0b711232c2ec2fc9d37c34c6f8bb13a3f85b8911f437c710bd2a42e4791261a65385e9361be4f85c96218e56887037ccb2cc1964e98e34c5b86797a1c65d8b11b61be4f8659ae25cb50df16224c6b8bf0ae1f4658498911be5b8ad1d437c658c71ae2fc438db1361fc5d8972142846f8bf1ae122658cf1b61d42c8a70db2b44f8659c61c637cb11662a48b0b11b637c568c31ae579ce18e18e618e31ae27c4d8bf14e28c6985299e1ce132658870cf24c2e8679be23c4d8b10d731c39cad09327c33ca50df2cc6d96a1be3f838cad15e4182fccf1ae2446995213655831c3d84099e6f8d31b615a37c4b9321c62f86f8fe1bc498af0a329c4f829c9f1be16a29c29c7933c5486d18e2b4699965e8678a51be20c6d8c706793e31c698af1b64a82dc791c426c6591216e18e658ca2ac538a306591636cc30c738c37c5187918e4b87385898e38c6f8972b41be27ccf18e38c478ee18e5a85183b8a72dc418cf1b62945a9ae17a31c678d31ae5497275830c32c631322f4478710d71762f4d30419765087d10e14263834cbb244579ce1ae56812a619ce5887397217c196738c72fc34cb519e2344d821c2a4951760a4358bf0d22445b8cb132738b111a17e234cf1361b633c7395a17625420caf19633c5b85091a5e8638ad1b65a8678bf0932c4518bb34ce316612a39c428b51c62e433cb70b123433ca50591f438c658ea14a35c4f8b121c32ca30cb0e333c9315e2b42e45f8b136c14e6b8cb20c32c678db2f42dc5a9661b62b471883166619d637cc10658b71462a43e86385f99e36c4b8a117630cc10ad21c5c89f38c10a719a619c528990b70cb2e42a8410ee2d43888115a33c5e8678db31c36c5c90618e2e4678db1941ac5696213a28c6197e1ae164658cf22435c5e8cb0e623c5788316a17c678b724c32cbb0d719e549be0d32dc34cc117e32c188671322946792a1961ac3a8c71261965687d15e2c42b4db1562f437cbf0bd0ca3b8548db26437c559060b71c636c4b8a312220cd718e2fc4c92a1b61b65694a0c72dc698a51be1c64b88f156264518b11b65c8bb3ac32c6d8b52cc14e254579821c65685796616e758670d31ec2b45886115e428478ad1bc36c9f0c132c2b45b8eb22429c698f21d634c910e317a2bc29cad1962cc3395215a4c8bf19e1a636e2a4e31962c46d96a15e2a41d6478af0fa244c11b61bc6786798e2fc4c926739920d31062242f4c307132c2dc8118e15a5885b8cb2ac1125d9222e42dc658b91a64d8c939c6d8a517e0cb14221cdb19e2a439cbd0e726436c599121963b86197e0b927cc90b319e36c971ae6f8538db1721cc4886d88528c33cb70b71ac36c810db1464485d95a2cc2dccb0e71962344d8b10be2243e8ad1922645f93a0cb2ccc306719e36c528bf1861f4308b31923f9d638ccd))))))))))⟩

theorem closed32 : ClosedState 33 238 (Nat.shiftLeft 1 32, Nat.shiftLeft 1 205) := closedAll.1
theorem closed33 : ClosedState 34 238 (Nat.shiftLeft 1 33, Nat.shiftLeft 1 204) := closedAll.2.1
theorem closed34 : ClosedState 35 238 (Nat.shiftLeft 1 34, Nat.shiftLeft 1 203) := closedAll.2.2.1
theorem closed35 : ClosedState 36 238 (Nat.shiftLeft 1 35, Nat.shiftLeft 1 202) := closedAll.2.2.2.1
theorem closed36 : ClosedState 37 238 (Nat.shiftLeft 1 36, Nat.shiftLeft 1 201) := closedAll.2.2.2.2.1
theorem closed37 : ClosedState 38 238 (Nat.shiftLeft 1 37, Nat.shiftLeft 1 200) := closedAll.2.2.2.2.2.1
theorem closed38 : ClosedState 39 238 (Nat.shiftLeft 1 38, Nat.shiftLeft 1 199) := closedAll.2.2.2.2.2.2.1
theorem closed39 : ClosedState 40 238 (Nat.shiftLeft 1 39, Nat.shiftLeft 1 198) := closedAll.2.2.2.2.2.2.2.1
theorem closed40 : ClosedState 41 238 (Nat.shiftLeft 1 40, Nat.shiftLeft 1 197) := closedAll.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro c p hlo hhi hr hb hs h3 h16
  have h1 : 33 ≤ p := hlo
  have h2 : p ≤ 41 := hhi
  have hc : p = 32 + 1 ∨ p = 33 + 1 ∨ p = 34 + 1 ∨ p = 35 + 1 ∨ p = 36 + 1 ∨ p = 37 + 1 ∨ p = 38 + 1 ∨ p = 39 + 1 ∨ p = 40 + 1 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closed32 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed33 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed34 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed35 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed36 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed37 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed38 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed39 (redAt hr) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closed40 (redAt hr) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4.result
