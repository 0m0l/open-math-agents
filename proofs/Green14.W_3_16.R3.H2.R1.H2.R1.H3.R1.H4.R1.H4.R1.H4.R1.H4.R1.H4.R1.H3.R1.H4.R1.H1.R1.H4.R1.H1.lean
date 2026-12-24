import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 3 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1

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
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 115)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 133))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 115))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 97)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117))) :=
⟨(br 137
(br 102
(br 148
(br 88
(k 9 29 0x16a3444c90709b30647ca396e5eca331641ca793b05593e688a91c656ca384e87525a6d86d8a18a3a762345598b14241c51c671c69092e45c484578a916a0fe839172a658ca38e323c05a5fc9f2aa1d48b85c92e4caae1a22c66da5e20e1b61212dc264db27c9b8908db51c20d2f55c25e344af1463aa2a2c634436c9718645c97a9a0235572be66cad91529a55aaa4ec688931b620eb1841a5e99815619d2125a26c9aa0e146b18479b611e4cc68a5e0d1164bd8a32648b8b1a9a17d2ac9f5bc1749693522a0fe5543c89d20e634a383509253c9798f22e2648a93515253446a661cccb045c814b4ab8b72b416e36c9f07d0d128e54ca7a862a451d610ee2a64c99619654d4d03f9b65fc908cf26638c458ab20c51ca097f1965ed2f06593e54c6b0db28454d1f0b50ab996909332a66642c96d29a26497aaa0b508350c4ba4222c5794d16e4bc8f15545c196cc9533224bcb09151361fc9994109d1164542ac7f266408a32b464468a6a93855cad15712112149ccb51c8f8cf1472bc484a326aa585693316f26652caf49424a20e689992bcbd88115a2a49093311932c2bc0af22c5696e4f4aa8a122eab93326a33d4b29a9584844ca565e4b791f11e0dcaa8a289937aa382ea4a2b616e1d42dcdb15f41cd12de28e3784caaa1b647895a4a38d570908ce256aa96a09936c688e323e4d43a8c316c4ac36caf833a422a468a8e4bccb0cea4236c6893519615e958478ee1bc23c4b9250ba2a8548d1256838b3a5e9982a65792f23e418b518624c929461164d45149d12e4cc4d8a325656a362362f2928a888e13a264af28647ce5)
(br 104
(k 9 34 0x3387f15227c9505b95e59c4cd472641f52b05793232c3595115349c5909f4944acb514208127ca312747ca1816e2bc9915226ca69512862d4508fe9c81d4b08a11464ac9c8fe9085187518451d1b1271324693507f09ca5a454a38612a212cc687b1472541f52b1575a455c7f07527c28d0924252cb74e48d96d34a664849152a262c9093531a5fcb19171432545187d0a347ca5a4e1462a8c709c8518ce144b72662e44f91a0b746c519250f65449a8c72561f44f88122c12736d3913e25c468c70a395e2869c92f22a4b42bc990b927c4096e1329292b03e8af25a264b71468d8979864d85186728416e6d89712a3485191b07f49cb787512a13e358c72666582dd2b2d44ec46ccb2662e43d9524484e419c5191a5f92323e2a46d8510ea266a39670d625c4d84854713514b0964b4b48b21ac4b9651b626d3924a22c308890b0a4e4084fa460964d43e8db2c248ca932c4d4378db25e2a62654730c1cc25cc31ec4d492a560a318e558a928428c4090a03a87230c46cdb2644a88324a2844d8852bc41c27c991465c93a0994e49289b04b81ba3e12e9796e2846d85b9861bc19c508b526d1b07512128e4ccaf8230fa4d45aa362a4af11527c26c13c42a36454378bf02e95e3589f0774941dc3508514c236a18ce2368f897a66284c709f0ea0ae5b8c308d2fca586708d4e43589916a65814c8d22a11a4094613227c4d8b517e2acb38c31962045794b23e28c19d394b49304da4a164a787d24e31c8f91b17e1544095126a2545489a91a27ce5)
(br 80
(k 7 23 0xa91b64542885d12e498ab08f2bc2bcc316a26c126478c31164948110727c236205211b64284984098633c4f89b22a1fc9392f24a3384086384195e15e848a9282908b51725184189f0fa1846193224a8b89c93529a31c928994ac55957296a996728a4541c85d15e2246193928e48c288174ab1a4534932365c49a92b09f36cad)
(br 92
(k 8 24 0x9384fa422c9412661b4a78b512e494338499212664191713e2b4c708b95a41c9299e14131c8b9271dc2bc9911b4ac09e6389f24249d3504089096e498692a427c8d899266728938cf08126a49d1723647c5488d917484484b72ac18e2a4a68b510a2648912623c2ad1b12f4cc30823c8128224cad1211272049b084a42144188a924a0c2349172824e8a8849a424bc188450da494549412bcdb12108924a2b4810ca23e5587b0b22d4188451522744c840a6a518e3)
(k 9 33 0x8a8e32862ac4fac228a5c4929433025a496a8255c4e9b65549594b272394518c716a4841c6d49170a19272b4418db0812dca994b265411461b42c98116a4e4189a9704148c7016e938670994e5412666d832cad0cb205172044a8a998656c4591724e38c238cf1b623c5789329a638409461412b48b8db2725a9a51ad2aa5f46d83116a204b88aa0aa902254ad24a534612241322543a8812249b2f20da1b655c990c2c884ea422343c8338e319e274a188309d2dc5f8a311a2b46392158472a124d426425a3085698e0b7204830ad1fc46cc393719c11649a6ab0834815a5950931ca28a32964d4815c44d5190835e42c84986a0419b64d43d8a31362ac3e8675842c8b51242b51f0cb15646ce5024902468638db27a234b291226695939155050d39104248de0e48f82c8fa4b41049d2f2112288b09020ab1f4670cb17e46c8b13911420c610934242c23486a1462726587d16e624408fe13919cb51554ad2104795a39497a2e2ce3954d1c654813e29a5b83da6a19ca90f25c49584da723948d10a2723a8ad016e498cf08420c9d2ce1d49a8e55843786b23e6a41485912a2244581c64fa1223c5193517e47cc389b19e2ac5b95a2148104d52d22a12a908e32a4242b08ad4244cce52561071964686a1022c897a3e214212448ba1d54f054a668c82a431c50cdb2b4d4859204958352725342e96a13e39525051d0931c3c8b70ce1d48a92d3325f49096126a4ac8c8db30c1432050950551)))))
(br 88
(br 178
(k 5 20 0x22aa092f23e68963454a592b2865e4ae94d172a39451524cc8b85ca6a4f4aa89115a3948791b)
(k 9 33 0x2ac9f07124e48c3e91f25e31692840a2a2d29b8a0a8a5b8c4afa24e6585b87d28647d350cb4ccd12aa3948785a8a31968d844868a6a554878e524abc89111e22e4ac8a8a31434ccab8490623124098206916e2ae286659251362dca895519e9384bb3a18250c679254cc3050f15e28d6913321e167204bc87355c26ec484093e4cd4305d27626a22cc146c43c4f92729655c46d8922e0e6a09692569289989aa6ed88674550f33248ca09550fa16c4989f204378b515f2dc6648b2d2244998af1573626d8cf0cb45c8f1c6448a18a095114511ea38914943a85bafa24a2482286125643caa8a30de28299899afa33c9d8ba16e688a1a4628e8d8a590f2362dd3522e5ca4210f4f49b8af13e22ca59572565b4199224b6a4221e4f8db2569a85c5890929193b25e15e4cd1709121e5b49595b2662e8999891725a57d09daa28a8b19335350711b24a41c5b95725e5341949a9a25b44cd4119622c6089092d2b653451d251214cc678d224a2443492f2b64cca68c143c2dd151cab084acab26a38c9688391b29656c958e515727aa38912764b48b14f276a88a88711bc1b6b08ab4cc1164ec87ad68a8484379993129a86113654c919151249788a9353326248f8493445a84ecd15348b95204493eb495a04f9965f48a8af34479028e93ad250cbc9991724cd4125a0d14b48f94d26652c93985172b18912aa45c5695d0d14ac2c90f236394468a92642c251cc492527630c5b97f15a5c4878cf4d4918a3aa24ac9792716714514654c4987d4949d9331965c4a1892a6a33c979611322b54112d24ea6833d4356c49c99a2e38c4946141f49f2e26c4b797b19662d570b218c504771525848792b4541451229a845a562642bcc3121175471c650c8aa362c24b4504a38970ca5bcad93349c7191512b282928559332e22e48a95a1251325341b8970b628abf890ade4cc2e92f51c378e317b4551b36d19))
(k 9 34 0xe313e33c728c722e848b712f344928638d124a4cc7291725638c285550a11a24c9912c2469451221391ca4949991a5145b97d25aa88c113a45440921027c518a10d14b454d272668a82dd391ac4794315f0d12dca1ace5545c95d13905b93e84a3e2b421299a2e1b61a2ab8ad22e2bcad8930d152d2506895d27c8b96326652d3d10907f49c5c95d26e47c47d39266a384ea56212678e326463951242060a4e5e4cc84cac650c49c8f94609949c9d07d28624859d633529685b98e1a4d10a34845a8a114724e5c849cb9122678e30b928e3442a8711216e450896a5e242d4a660b72661a42489d116245210b93048b8db28a5d4c48992c24bc65aaa24a56828c9d17e2d441a424cc479c11362dcd08952b6594a889f082558b92ce574a996113336c638a10b74bc45cad0c724e1829097d2ce54cbd8a99262aa6d897a8e6a44594b47c31c97a2a38c51c999512ce67831cad5c5091254ac8150413927c7291711a2546d8c33529981d46d8b71865047294518e9ca3e2d23097109d4f449c8115214345c2f2224810e24e9990a943c2e989061b2a51c5f8db2824942e55f22e2ac2668d9528f82acc123e624305435a40ee6084d902488b888b4e42dc9e82797230c1f4ab0f645c45c751176248d48411a998f208112a234448c71869983fa3e36c2ac9f136163204a307f2a42ac4f93d24265854ae21961722ac57889146998a934a48c3053d2d22c2b8881274484658a350445d07060a423489396e688409872aa244959172861e4b18af25a43ca692f0de41ccf1070ab10733c8f846946102618638cf2bc41d991229094d25e1524e4d12822b46094238d3514126627c488b72e22fc519170a092127631d3311a624c697129a5c8878959326780b192630c2750f4d49c9372361b49584f956282458ea394aba6648c5b91529a6088a8c72e250cbc87913a48460933424a889995238d19)))
(br 99
(br 96
(br 94
(k 9 29 0x4544889711e6244a92f0e61845a9792125ec4844bd392964544844855130d011514cc4056d0f22665488a92149c2a22c6aca8e30c2bc950ab204548b70e64e451d1b11e8c8564448751f4509710d62544787922c51c8ca9a2c22a28a88a96e2044552b24a46c878e50c28e85647f14b2b20fed986151c4789108b2544f8ac95221230d4d0ab47493a3e16e2448789f0c62722a44897b21e5fc8489f4544786112a2b28ca7621249cbd893a964ec9591d09f2a42588b14d09649c9293b28a8c88f0c28b820c4e4508fe22ca88349225593d11e2bc2ac9395a2044a8ae8af23a30c9d92b13952cad8458da604a894d25e07f30d1b1732b22052522e0ee405331791869e90f1ca4484b89521e4944794d25e27c5b93b23615635a32266548790c29a84047d0b21a41c9452a212cb083ea7222e8c84b9161e4309251332b427c5687324a1e454ab22d449d0912a18b4649d82eaa249c3e8b50a9475151026589c8a192522e254ac89f13d4cc8928a2b461c93a1247427c3988b2426acb597f2762b4a588f8c4aaa4bc890b74e45442b5190d21f41748932c27ca9af6474425710a108910251c8eaa246484ace8a83f8b5a4e9a8658c2a0822aa9a02204909390408d69a89c9351d44254113549c4254d0751e42dd3b1092a4a3)
(br 142
(k 8 27 0x29653c4bc1f42ad394d5331176246188d9020febd861a2a26a454d1087a72a18a89353065c4bd95b25a24c9588b16a45cb592f2c2534289330348fe4d5594042b28aa3e286a082864d46324c8b8d12825c49d88723e5c811235831276b88c32423a85d0d146ca387f0b89a255a2a2d436822d0105fc8790125e449a2214225212aa5845aa2ac488a8922029a880a562024b4590c392145487ab2202b494d1725b84ccab25e55c4f9431164eca694118621c5b92d2028c85591711228c8c8b310f24ca9)
(br 64
(k 9 28 0x2762ae8a87d4648d96109a5597b1861a42fd4123623c29a66134c18c596b454618b54845544f96e16e2b25586d09ac4855849c52cab2f65e515505951891d415a9a90e24e25e44a2e2ba116bf97b25e28eb38cb24245c4656312f56d0908c88da42999092ae21c5bada1562ce848ad1ca2ba9396f2f656c24e998d652cc4872ab243c8d8870b64ed431170b76242ac27d2d17e56c9d9371264bc8ba1252c22e5fa664ac4cc7288f0da4bcc0a6a5653d0931e4504b905ba421fc172504c296d15d5e52113a5144ed590fe14757472a4a2363c9810c29a94b22a0ae94b2ac3f93528e22d412369392f47c47c5b5332a44944d44382dc55a3e4cc31af21fc24989484c189a93a4541635fca592b1252b54156450c659592c246d7d0871568c88c98923e32c5a9592369788d91f22a9d879152a885b88a89313a32c9596329611f4847292f11e1843ea6a5d45685ba121fc8905658423e44ab2186504b90da2a5710e524e5e48d8352ae50ccc9611661465c9170fa16434892a2a424d1)
(k 9 26 0x9c8e24ea7632c624969261545559522e0e24386889110e45c458569962726192b5a44ec4f94d0922e443ac204f484a69391162384fa4e121272998fe0d22d212227493a725544ba661f43292b04cd396e5513122b4249560af29a4893b2a21942789c8c30849593d3122765c868b2aa381fc9311e1f4278650d622c6589515a2cc4398924e1c44e49d1445b82ac9d91727a2423f8721262a88b12e1176644897929a348274b91242e4210b90aa28869d395b41fc7903e9569383f8c08e23282ada124e6240e21cc3e9569c8d11335b4248558ca30c345790422e4569122722e4b747c1a2575332a62dc3287d2c2274438544ab2662b4519552ba1caa68b72245985588929a458d383913e4bcb09796643949092b24e664791211ca274b09332da0859513918429a44a2e039224491391560e4c340450cad94b29a644aeb329c9b520211f2ac5982d20227224a4493b2844e461186278808fa16f4857d12a2b4969610552e45a430c46d734e47f039096584598af12a4046509e901172554478932243e8a12d25b862472912b6828c891722bc4883927a1fd7911f26e51c4f94f0c256c9d8cb16925c4e57911f4b4a5829e9098113e584b94f48b8808fa5b4458c58a31164893a20295ae22d252c2748fad649cc488b0da4bcb098108f93a9c8929392e2a897b2562d265899a5a56d41))))
(br 101
(br 104
(k 8 25 0xb3072234ab3125c4a6a722664493d12a9a85d102164349092ea2d44b416a97a0251c9591b0924cc4049c85f2da4aca39560e29085d49b1a49282fd212345984ea4e0bf276534ae92d4cc9e9590713953507113329e559125284853316a14a8085d0fe5643488150436880a3a27226a17e4ec9790f3069993d13e21424d1729a52887ae21bc3f9890d218c28880a3a5485594d2824d4b70a91261d515059c4393a454bc9561bc348a192a11a4289b0a912a27cbf04f8ab2742a4691f43945d084843a7252c8a8732ac4d8e51122147509d24e46c9086914b51c6b09993a2143490107e734db84ea5e598b396a22a2343a8bf16640440a3a034a2a8e88d8ae2149688121249c9c8308ea10a808b32dd29)
(br 128
(br 84
(k 7 25 0x4a52f22e52c15dbf2de64c8c9512ce5c4715451094ccae92b28e1292f44293948413e8b92938c2f4559172a249cb08ad28a0ab4cc7f4d41bc949261351c65ea1e0ae1544996b3161e44bca52ba51c9a884a8a5a4a592b10a5d4a8a9a1354cc45d4f1554a4214b54742525596b25e60c198930c61844a51705204f4d44296b2ea574a896d14a55c8121e4e83f863286424ab822481114a892721e5352d021855171424bd08a4cc968930ce27515)
(k 9 30 0x1c49798b24226a87897ade25e938a790f12622c9ca3213a4f80a91e16a4d89c9b6528550c61fc0c21c53915623c438e522a1fc139424b725c31872936136368184a5212c585589b1743945ba9a14a5689987d27cbd0b9a122b42a8a312627c3c88525a1444bc7513a949122cc14aac85d0a894a394a594559449c49c97ae628c378210626c49e95925a4aca595150417ece8a30aa4b42b96d1b60c4728610f24644d8b33129484b8a51c45a9930714cc2ea121843c9472962fa2945aa4214aba90f129394a894512d4656109d09d2ac274550e621cc497514626c4789222e4b55d094ac29a83686b0aa0d65191716f1849593528e52c28d3321e1c4136519ca0c2528ba86d1565a97a28627412e5a8e227c5183589f1465285291e1842747d0611742d4592241272ac13c8717aa18b314a1844d95a2862745647292d294a090a40834a29a9c8c21b442830aba624485351091c4294e509f45427c391264482c8448d62a817aa18a512644877116674bca321122dc3b9360d4238528bd02a4cc3691e2cc12711651c9596b2324e96e52c9987922e2cc3690f2ea0d6184bd26a3945684eaba14a2745b9592d658cb89532ce4a4e485eabaa082dc9d0a61bc328550da0d44286108a17459941514810bd13a2b4bf1a42b4294710712ac5049334251c0de38a6a1f42fc471171565a86d14126a318550fe14a3954d13e0e23a84bd410fe2ba1594b115116a39211394d44e54d12745c9588a9352129985506f11e25e2ac4f83791e17c6b12e1fc62cad29a38d192f425e5294112e55cb386d2ba27c908750fe18c3e92b26a1168a9b607d05d11c9597a36c409350d2534498ad26c10221d2722a4e49a8752749109492d15a5a88b17e4bca696b28245c4d8750d228c4f89e92b0c25e48b94d28250c9497a1225293326a4651d))
(k 9 29 0x1123951524e27c59933544a195528a4b49286930245c3894d0728a92b4958448ad10e2fc5188b11e2544f8712f42a45123a2144548d0b51a43aa52084a2a4ad513125f4a094d26a474348b34640b28a90c225c6da124088524a3952926a43c3a93a22e4544549f17a4749694d21eb080a92243a91b4a5510d22047903f9412fa1d4455332ba8492b22e5349a89d2440814a45b9524945448e8752828a93524c1ca45c5491924e26c5b95d2a68494a2521521b6a897d16e13ea09252860e522529069274ac8568e510e27c7115945c24ad0912594a29414a43a99d06a624b098b0da5d487891205090379524988a91a252a391d29a4d452ae209f28243c9c844a52849471ca5c49591d26a9e81c42a2948b521e2dc930712f4c397513307f2f494a2a0ce24d6b2ba45c849521ac0b72123493b0a245c409523949588531643c489751162d4be93a4942e84d48ea665284ea32122a0a422a24bc4e52905fa7223a9496f30253c8b9252d41b53727a252a093523223446c9c96f29e2d53312922e4948c9350de6045f9411464cc4689f51451c23c9f12e28c4696728260c3585922e2444391d4844bc51ca90f22243e890a721524d88e96a23a5b84894a11a2c89295a16aa08752f4e3)))
(br 91
(br 113
(k 8 22 0xab8bd2f5214a4978578c6534339352843688d0db2b45281ad572741066daf662c2844dab62a42ae2752129a5c54b1214942f4549721832849789c92920c8c9350509862525a8a311a338a51391524d44195a0ad2d4308a55442b447d391c44e51d08e96a5e92512f2e51b05a8a912f46d2920428e28ea791e47c1f8a9a4e58c9b84854746c4dcad09e1bc47c47d390761ac9b8fe15ac7851d5528228cbf9872f64f411a8d87f4dc485530e631e9394f2bc19c9b09e9474a49b91f1474944d86327d09)
(br 128
(k 9 34 0x1294745e8a19b62aa459274845ad6706130c4dd5d061a3a49d512321b604328e5d4cba4266cbd8932b6a795d4e44854513913625cc49613266accb88115551c12eaaa86694275912fa948a52d25d4a894536cae85b4d587d12a2d444850d575552911666cba9452ba59d212d60a8aa6b2a4e2ae4853742455c2cd471869585acae9092724dc6194531eab94f454212949391864546da3e09d36c5795b23a5ac5a8a52565752d07d2724ac9682f47d57461a6a26a22ca791f2c22a422ca525660c35a1e0614743a9392e251442855a120c22148121e2569a91534421249cab0ae2a6b88af11524e25c429461364184a84294a6888aa562d65989318610a5651d05597a4749395213908959459d9d2ea654b08bdab2614559710e22524f4bd9192042a495424b58ad0612941fca19510c24e89c9865543e91f28a4b48e8852b66d893a6a978a184082b8af22a2744a9852ac2aca514328c1fd612f25a52714f2728c88face56c61cab9b651460c5593902bc6b0fe11e9c8ab12e51d092f4b189b28a214938b54bc0e62f4528752ae5acbd9452b6624bc8854bc50ae20c1a4e2ae8a8db1ad5749ca1256d2d0bd84bace22c5788915a54c55a1213a9c8b510a56d291594744a4d10ab4d460d2b50414f17b4bcb58a31162acbd2e21c44bd532aa1523496926e17a8c90f424428848ea47c4dd5d28a4b4959351a24754d)
(br 140
(k 4 6 0x2a4949522e49d24243c8e8a5)
(br 138
(k 8 22 0x5a89485120c5e97a594750ce2b459d550bd5f4939421422f4951556140ceacae22fe142a3aba13915aa996109b2f4338c22aa2b44f9612a50909d1292a48f8b50ce2b4db0b54ac28c49a3a0af4e44e98323e1fc4989b1562a45e98902ea3a5a9272ba22c92a4207f4245788910927c8788f08a1523791f0848ea52c398930ce43c958db1f428c84a9e22cb585496a388509210a7b3a51c24c3aace1390ce28e2a8ea1b444869092508498fe27d2924a11d24c909092724ecc590f23e26cb504d8d2428949526889c84b4891265845a9a25a4ac9090674bc9284d93a11227cb08670fe2744bcaa91d312614968891d46d8a890910a2ac4593b3122d46da7214292a521364e4bc95932e6249497b2b622c6d94b1465e8338a12b541)
(br 142
(k 6 18 0x1f44a8d1116272156448ba46cb0a425ec3446d0d15c424c929022b411e5a9521392365849b94b11655d212342d45497a06148429e429865842488b29a2f4569251d48f935)
(k 9 31 0x11213e5c90909c86113c398712561fc478812962bd710ee28c4d88f0751b4595412960c40ea478c24d4752421fcad94b26a2422c83ea3649c1dc3e9b615a2863a8c30fa4d492884a36a394225e2b48112119c53d2b0b911e1f46195e4e82bc1a4db2e44087f15a1f44594d0da428a792f20c53c950ad069484b51091b656c9394b2362bc958930fe1cc298b514620ca906da1227228c618de2542987d1162d52d11b027a369c88b25a2d49088108da725797f2966886892f0b942415ca114b53c968b51742849095b24e20c5193e2f40a79863452129a27c1d52725a2548513a142468689021f4146468db1261c4a91212f4458908a92d446cad0d14941574e4a68ea0da50410831362348b50e26145c8a913e11ab88559551164ec6d8715441f42a54d30a5ecb18af16a6c44597113e494bd0a1a721425496311e554b387d12628c4589d1361c46103aa7249ce29b11161243884b906534349a22e258c979472042726d8ce15656847a4284912948a089f0ab4245494a26a2850f0a524a1474851b08da52276b8892a8e5353912916ab18a1ab24bc2866d98529a62d4109d2362a57b1662522369092616a494329592829688b024ca10461b640a52326a08504c9a529095d0ea29a1c88d8a12942366d97a2a62ac4955d242534418a31169382345eaa625cc9855aba29446ca99630da104e29b10ba2c827cae8a50b26d95512a5c4b18932a6bd8a089f204294948e20b2534aa8c31462044a9712d24b43897528e0b2b1ace252234cc8ce1595d52105e9414e4388ea14a49d25055a36569128484b51b14d49c54a6a1121d44a8b309624cc584fb425d43688d8ce252cc9a20c2951484a195b2da5ec939556dca994f2ba2d44592d2c62b44a46d3163454b068a6a13a908688a32945e8b343d1f))))))
(br 86
(br 128
(k 8 30 0x11926626c54d2742453c9d2d624e5ac45a3e214424b52965149a8e5072a6a8784248116a4d4b31351ca424a894d1e42a693aae1229585a8408972fa2cd092c24ad29018c4d90259c9986f424308b512e52cada82214a28e50f226a5294d2d2a182ac9397d424b38b52e222ca596526a9492b28413625d190e54a493a5a10922e4d9521271535acb39192565e87912734e4649985e94124430d2d28a0ea4e84d9ca9a849d5b3365149b95929a1b48f9332ce1e4a590f30a15b49d351ca38d470a52cc1bca916d29a594a592b14f4d472a529c8b59331862bc7292b1528a80a12f5394249493517549c43ca6a6653c49d1710f1664d49704d902a288b90a12250430d292742f4425272665044b8851865c49a9670ce55840840a525a81ac6189b1565ea2a13629426d3522a9689a95b1c6548619154ad2f0bda725a4c49a732a27c5595328a4b49595d0ea5c4ac8c336c5651d)
(k 9 33 0x38c3c98f11a2944d94335a186dc9a10e362430c5caca2762e5350718a652c9593b1362cc468872a44cc810a923e309710db0585292e4c313e2ac9d1292a653cae8bd2aa5348b22e1721292564cc5e97223c5593b2ae585391662852509289389b2aa2cca993b1422ad512862345493513a9c9221c62451d12711b38cb509493aa2822e54a52294b09334b42524d99e136244968b522e294e50e55640cf2e4928634e438d331ca5145a92d0c22a45988b1022850f09993a8a84a52523a20c3793329e4ec2c8c31121724e86792262c5591512736c458b34644d41b67189393a9c8b510245c339592864742e4b493924a9492d50428ea188f8ae9869c8a315d4ec8b94525a0fea08a89814cc2249705754130a44a4e46459825ea89462a2a99472da5048b95d0fe142554ae96d2ac11255a4e1592242c88d2da1125e88f9062a2aa88f16c284b333c50c3893327433c4789c8752825086725a17a40955166564a189d26c548518ab2aa1a4598a112f26cb583f91a0a8942574a79370ce4b4c293334a978712325c4cf07f6244649d0ea5b49391b1523951504f22a15610247d432842848d0b7a8e30855b12102c2846b1e1e41857b1432a2518a88a32e4be89716f45c50cb3071147236db9332fa6143086f15e5ec51a4e0a11535b4bd92d33cbe92731e5545988d0ea0da4e943072504565170f21c4579852e22549b06911a072519523952909991f4e45052706f19e9483898611f4e49f11f49426c8114d234534a938d09))
(br 81
(br 141
(k 8 18 0x4e8e52ca55c2a4534d11ca1a24cd0929455ca101c5352e4750d1474424810ab152106394d11724dc8e847c5c8952a225ca5a6a3a9574844251909089d2c6508d112147442495232126548bf1723952908925e55a3e18cbe85793a284439650ea11f2950911f0ab2943a8af484535190549268e92213b4249c88495e2e452893a4a4744584bd3b29a1d53338c0af59caba12344409272328a8a892715131e9c87512e204285151392e4244a92864d4bd)
(br 146
(k 7 20 0x26a464a5266514a892d13653497855a4e2125349094b23e87813a2e43c8891d4ac881484849421c65c5570b924e4e5411192764847197a0cf11224c912428a859ca1102504be94b10a4d48c8b94a44e51d09ca6a4744ed293944e45282952f136878a10cf1354e4848b9244ab8b8a9a136395290a52fea0867a3a454d1)
(br 156
(k 9 27 0xbd24e63c9397a63c258bf29a21d2f0bd1d4598ab10a2121221ac4706b15638855916394a594a04ba5e5e93656425e848f218c2448d08ca1226ca18e525a23255a7617a11ca59591361564492d0de504729192e24ec46a6a135072464429591122b2528cf404b8a420b20b20c50924225c3688522a6182ca1f4a693649c33ad617aac88f93b50c5580ea61a425e4ad9653421b448448a025443c8e506d07238c3e88326d3502443911238c72a6a5644388b2bc0fa319261454d47291a1212348a84512e5994216d26a45472942504ad97b2a22948ca3a13a0c34d49786f1164ec279572b6634c497b23a2aea286d18f2124d44853350c428b6a2a26a93951284285414a410e808439c62764f8908612f4498630892ac3792923a4544695200f5594bc488244b093d29a5a4a59375d4dc95913ab29332da2eaa194a48430c166488870ee1f44b88b136528931ca564484625271ca20c891331e422a6a1224244286d0b255ca112113624cac9350630f49686d12d30c9b8ab4748a84d826ccf26653527276114ad863142455410619352344749b4a42029788313e4ccac84b0de1143194b2764749495d05324c8a9526884cca19892942951f13613343d35049a124ecaca522765c57b12949c8c8499522f4b9)
(k 9 25 0x2d658c3184b9152a6ad96f1514cc2ac8ab3622a4a58d1151d4425452ceb19a31422e44e8852da61cb789128abf92d1531564549e9332825fd271011012aca0a6a0d121255aba21246822a4dc8c96133a2cc4294d25a2955326a808b589aa0229aa997f49cb39361362a28a959038901425191a2274454a917222a9493d0d11634a45c8bd514b788aa5a2149aae212949d5504896129a2949696f27a38c949595c53b10113b30c46896a1228a16cbd1014645bca9172276998e322a8788c8a7a2a8e88e82a48d14a4745b0891d415816ca511a4e8bd0a92ba474a089740443c808bd52c1c49d95b30c2cccf05490e2e42049d18623cab8910da2025e88d1091ca4d5290812fc4bd4123a17a5789481d480ada508a5106194a08af17a2428c99e4d8b795b1bc23c618b91ca59c4e91d17e234932661722124f94525e5342750f10f49c484b592f2ce534aea66112418b3232244678bd1ca12f0bd575091ca4d4a2894a424b44284895e15e448678c31e433cb311925227c4892f1664ea020892847291a10a4cca693b2824a48f91925a2f447cb94742949090126a1e44f89a97218c30d2902e8914851d282688d6081202908389290405535052729a14aae88d2764bd090939a224e84a5a2122424e8bd142b89670914d433c359352528c91d01d52923a54c4f92d276909451262344e919214224224a50fa27cb393b17a34446952212224c310924e5f956a188b))))
(br 85
(k 5 19 0x11f24a274ae92729e1f4ac88d94a5044591712a244a692f0d22d48c901)
(br 71
(br 146
(k 8 29 0x244bd1861e48f8cf0c21c44097a1d451d510ce1368d88516a22cab94122a2448794d22e5c49a8e52842f49f08b09b2845794a13e295190908e513e20c8ca124d49d0a124c5f91d14704f11b242514ae89751cb792f22e33cb5b5e2f41d49b2322664f84e94129a45c97881212cc84f8a1a725bcc596b2f6694a5919266485571714742952d0bd27224c379ca11913c848bd43c2f4912e44642f52123a424e30a123219e5c8bf2661c6578830e32948794d22e9384749b2424a49a9450529292e51911a07aa586792914a20c8122a22cb3)
(k 9 34 0x9d15724226e2ce9aa66544274af29625c4cd0f2e4544bd97e1724d8528a12d44cc8104e88d3125ec99972194a8a3e26a2e56b030d392e45a96557426c57a32172394bd24e23a2044d92102cec79262f45f9574cd292a48a88a89486922455487063d292345f92610640844a762725a90f0a92949385e9362524e45a97d1422523a93a8484687512a24c5a84d94a1c47d1b112922a8489d22c4248c8af13622ca686110e2e45a93b1061bc8e8a513a488a387126a2941c49a8a54ec5a87f04b26c5348d0b22763a8aba6613347ca2af61225345a89331e26cbb9455cc2425488d2a21fcab861ae2b38b69514742a4469352a2a58619334642452738c21e1b69994f22e5743c97a1470ba808670ea2444983191527a45c404a923e274455731266d8ac84d942244b38552e24550123e4ccbd2e643c419435ac45c2944e49b2f45b1590db284691152e25b48c9595f50908a8cf4243a89d27a9d887820284a2a2d4bd2ba2449d8a886b46441885126408878a91424f4aa91723436d4506d91909b11936d7511a8493322e21e2a8852ba126a28b519ea685e8a512e1bc5784498617a535332aa43c454911151d44649b09b2d44649d46c424b30a68cf2320e50923e5f42957110217a418912aa43cac97220243d2d15304988346cb892d1362a261a7207119f19e21c9b8af13650a72584152498af20c33855cb915e6186bc619b62a65ea0213a5f8b3276848b51012ae5349697311a5f4c9a2e2368ca5212d2a29490147447c8c84da0233d3509da122522045293658caa8832022768b98b0af04ec890ee2450927a20c3897a1bc2949317e2142949d0a52e4454811154b4db26aa082e42d4bd26c9485e95e17a3989d0961bc26c8d0809365294d09c9369a98b26620d271672d655cac95329a1d4438cf1b64d4949332324f48e97129e45c8094138d2f))
(k 8 28 0x12529a5ec5494302e4a54855929aa897b2a64ec4f89d14a4acab95919e484485434e4272928ea2723489593b2049689089b092a72a88cf15138d1d0e345c5349392b2f650c4095925a4752f2da45412b12f30cb916a2a47185c9211522049b1162ae51c8f99922a92830ca15f51b049a4a728b313e49d291252f2534495290e54749c9150fa27c4a83e9528c861c4ac4e852a8e5ca424bcab95b252454bd91d232a081642364ac752e48f88b12e27c508950e52cc5a88d89b14246a52139121564c188b51c9d94d2f645ca509591b4a4ac94314a9789489b5b4256a099522e27c4192949c3c86915268901))))))))
(br 114
(br 101
(k 9 35 0x5284b93a12e51885004c8b2f44c95f2a61844cc234bf32a17a28d4f1360c22a88512a11d2913345c4e89304ca86234ad0b0a3245c4ca3a29e0d24797912a1fd67046a522c825cbd1463e95204c93a409172ac1572644391d18422c8d17a1a43e9352cc0ad2647f12a1a4b505487114a2d43597524a1332a53910e5e8549561f4892421194744747d08f0fe1749c813c891f49ea6a1c425c530be43c2ac370811e45988c90a2a6a889507f266454a90c22b22328e9151464c82ac812fc0fe90899152b889c9372b44749396a608998c1136654b595d22e1743a88925a21c468a52e24954d1611821b4a28b52861d446894aa21ec5189b10e0fc53d210bd2fc6790f14a9d81ca522644a5592ae5997d2d6166498598f64ec228850a24f42524d4b34943796110e2244d85f94a454968584a954450d371450d29084c8ba11a4849522e252494248652b25849696513a544b51291d425c3489d0f21f44d88711a26481081304d111d17a1fc4a8b51362b4b88512d21d44689d14a0814d45e9520c15e43087513a45469145264232a88ab22e1e4a289913a4ed650bd5544954d244264ac95d2d22a2305191521174f56513323446455a7224254c5695d1525953b28a28a958265192744849392b4542f5711335342952d0999560c123c15c8c979182564afac24e44497d06e15629851aa65e8204bd1d42de49ca58450fa4795911254c559432721e4a508b2cc204a195a122a28458ad2742cc4e9a29a840817d432664b44999d1165c48c8730fa4c9610812ac1614cc555572ca5e89a9562ce49952156348750ab2344285587510a1e4b494525aa6899855a9e49c4989b4e41365593a2ce09745c5189b50c4595a1262645e84c96a5985a8690fe6883f83f96a2ac5189b0f224c478d10ea2b4bf4a501)
(br 103
(k 8 27 0xd1265290ca2748a84a4994643a8a51065789711e2fc5a8b11172444cc852764d41a2a184053948caf8892c253cb590f065162968bf0972d4569330d11ecad891a322322649122a5188791925a49c9988317e344588852044549d89c95aa889d8b51625584e4992665848a8b516245ca123a0a3464598b10a292e1325e859a960f41c84f0c25a4cc93b2561ec2c51504d9466882ccd124d2917e2d44a4851294e48e8a14942c4a18af08f2f428c9316a51c5985e8b11062bcaf8a29a22949b93627291893a2e1a22ad2910a16abd91d2324ad21)
(br 95
(k 8 23 0x14323626c8d16a1f44f85115109d4e4a50d24543a9a21365e899a320a54ec4f86113656ca58b522e5c8409562322364ec5a94b11e10a55a52584bc88b26a1ec468bd2421f5250ab2762743088325a5342a91527217c3d88b26a1a45295a0a5344b304e9212be9286f08f22cae96b12955c4954d0ad5445a95b15215226d1b276344b1051972214a68a915a474910ad1293445989b1261d43089116245c5aa022c25444653520250c1488eae2174465792aa5345a4b111926a3e829a722cc308b5093344c1)
(k 9 39 0x80826d372522e4a691d26a4ed390994940b91c45988b2bc80ae21464b84ac59a7225ca28f6202288458d21d4908792a21361321e49a87f2564ec998712be94880946588928b122425252cab94527645cb124e57c8c86d0821f43d9392ac2acb502491923c810b946c23c3c8531362949d9230c21f43791713e1c44c94316a25c28cb92841560a628cb91329291b29a488948b1142544285012861c43095228a12b474a284c9472a21452ad255641f52723650c515234644cc52d5934e5e4929992ae11ebb89f15956cc795d28a46c59c23d192aa47ca192728a5756b2464ad390c228e5a828d5911b2ac308752a2a98475395c41532ad1945c63c938ac9372365b4b09392a68c97114648c544932869084e446c939392249e89307257c0a23e8fe08f1d4af15927254d4f1334042668cac20a914c1fc7709e2b81fc90a4a0fab09422c2515172ac4e45e8a595b25650c9e97917a1c42ad192c206c3c891052928558fa15e2f4371ac30a6a2962f89a91b3125748b94f26e54cab9610895645492b2861c49195b2961848a89513258814c429190d623c9c83aa021023e95625ca189a94626a8d9531172643092320c4d4515190990991cc478612f45c84e519474af8a9a4210a264ab0ab172a8890847a322e52711d2a449cb51625989282a93927cb69510ae2c45a8990fa9d8bc98d1225a4879572a24e45c91b28a1525e89a9461c4938b524a4754d3042e450c09750cb34e4b695f26413607b26cbd93254c4fa861c44893d22a5b4af1161dc4392109f2352321e1bc3f94f2660f6af95128c12b4a458a4a15e15e4d88b2643d92616652828ca39665488a9822528b93b08d13a2c49d8651829a858a6e2d44091b34427645c245331172e4458b10b14a42ac9b23e0f2598809421663085c8a31bc12b1fc3887b1161644495e2c4990c120422d1b1525e8831262d4ad))))
(br 96
(br 138
(br 94
(k 9 25 0x4254708f0c34ec9c85159127227c9da8e56d1911213928251451d5325e59c9391e3f8a3ae247430cb58a393b13e2b5194dc23c710b327652c23c8b26e4e44487f18643c3891d2e291893a561392326193b23a59c95a362a4202ac82c44cd0113e43d47276152b788904b54c54d2f23c49c5d1472d62a44f84591e9b88ca362b224eb794148c8e9960a30ad0b143cc30fe46d190d2232938458c3424b395511924425d2b159264464890ad5c42891d1a21c4549020b59061fcadaae1ec93897116514a590f13946ca389ba3a12a4792b1125b848480a7a2ae8c8a2ace2324cc771012666554b12f5441fca30754e45f46896f2029d8449211464cc978593324647113b272464aca562e22665c54727247c8d92f1334ac8495207d1614951916a1a4cc90949c2aeb88a3a965e49085b95e112b78578ad5644f83f94610654884abe15e58851a0212f2252703e95e5bc398a913e4dc569012be28c5652f2728caa604a25e4849392f16a578b3142a38a391e2b6a791f3323e97915356411ea391f1426a49f1252c254d5f1592b424e58d895540ea8c9514e416e3eae22aa565b10c288f96e448a113e4ccaf8a30a268a820b72242a4aa9334841dd5923620211290aa2112958a3474ab)
(k 9 27 0x2aa146b192704b9572fe48c9b9592c6574b092f2b659c4fa8e8c847a122c6498559591463f851d4b30c0bf27a6cccb9852be5594b2ba1fd572aa56c3197b28a4bcb08ad4cc0d65b94715d12716eb1844a8e4e42dd6734449d5518909d345712320fa1220e4ab1422cc4a85b0f624e458c59674dc479192bc2ac8f92e4cc46559382694b6859d474ac1565b899a32809322a615321e404b72642a91f24252ca39372de5449991b4ec044a8e939671194ccab16a5c44a8909461a2bf9092aa2b47104e966548505212b243c4c8918b3b2a5fc5192329659c808a95cca785994f5c48793d484464a9a4e2329b95555c23c5987f24e47cb397115e5fc5492327c282b8899ab230d070c3a1e52c55c57a8e2a4a7887ad64cc93a562824cd990cb29e52c5b8870ea664c494527a2424b49395f14128d532a24dd6117f28204715e5596118b4ac8f8b32962dc878991590fe224b79512c26e4ae93d1322bd5f51c515710ea242939234948d84a859a32574265712c246c5193324e5052f2c4224b792b0891562424589f2aa59c3c899202ab8cb25e1169c8acac22422043f952057ae22723a90f2dcbe96d2024b4b78712a248414f2969b96e5bc2d5510b3a6e4e5211424487912127254850a56688478812cc16e1a2a898727655d6710262c998c30fa2fc4795546d1d))
(br 132
(k 8 23 0x2ae1562aaa185593e2cc12ea0a3232c56a661265789991614b4cd211335b491899a8e2fa5b8a18a5823d0143ca095f1121fc992362bd530266beaae37ea194f04fa7a8b8950ab4dc5c96116e48c978ad27254d4149c24ca995239290aaa404569452de48c9d95328e58c548a99172cc25c3fa9a1329790f24a4e48da3e09790f13a57c9ba0251ca087f12e2bc8d93924a4c9215c46889d91929649c54d2f15d47c47d5b12749441c618a31961849c97b2862a4ae92525e272a6a7a13d232485011cc2dc4e45b91928c8785bafa2ba9395b24a918a39674cc2025592326e0a94f5330b530c488b32322b45786145c30c8106847f4e490a3613d2ac919175144cca3939504bd)
(br 76
(k 6 20 0x126165012742b87f17246d0f1192c4408bd1012a48f88fa4a4cc8e854896a3657c4e9a22faae88793949c8b941)
(br 135
(k 8 23 0x14730d3b15e1f44eccb24a54c5c49ea9619693849d3d48c30c9da3e588cc92690825c5497a274968549162a68f89daa22faa29270bd46450d674042aa58a56202a685ea5e4cc52c404534a7a9617aa89622368f88089e1669388088b2a430c58ad22e425627cb787d17a4b8a946407a22454962152ac96909e1528c8972366582f50115e2dc658a617a5bc5982999646c186a29812045c94b24e5a4a8a6618634a5884f16632c9594b3029280e5191625a4611211011622845c89514b204a692b30c4952711f14c204a9266101266478b12f4ac9810c29ea6a0b754c2dca983f8cb23627c5b97a58446c9315e2e417a8089113a2768f927116194b34d454d3d121514404a90b94ad3908f8b32f222c938633121fc80a6a2dc5195928a0b74d45990217447c691522bc659a21861392424f53524cbe8bd1215bd1d)
(br 144
(br 88
(k 9 28 0x312464a8857a86559371270b558cab89393e24e4e8938d211958c5ad5d20e99849c998b72248cb260fa574a593d08b575272f216c9e8c316e4dc49867225470224af93e2bcab29e0912ac8f25c286a3a3e0c654d555041162fa5e52512630cbda8228cb1a8a2022443a9771062cc838c30d20aca5ade08ca8e4057d2569d8aa96345c10214ac2112112808bf312918296a391e8d8a904494660cb787f08b48c2ae6196e296a384054b28e20caf94312e9e8398a92bc224a3a4a27a8b8a0a3e0971262744896b1522dc2a47d28a4945fa8e8dae214627c598a39863c828eae89ead62f48b15530ca791720214116d202b59452ba4581565ea022bc2a86523628c9e95113e24ca90a1a9649d170488e669ca297b20227c938b316e53ca0a3e11b15e44986c482acb789f2be50d6928e194a08a1afa152b088b8f24ec5e9014cc25c498ab0839562bc45d4518c18d6107a13332d2715528630ca597f27a47ca395d5a445c449335ac186448cb46c24c9509f12251c9d161202164598951025a4b591b23e1a44e9411f45843988310e50c4b89516654c4b56d16728c5791b1260d21e45991b1462bc2287d22ca9061a364eca59272dd7909f061a8e0cb51d270910acb89695e42247313a2dca08710aa928578a19694cc6193b23617a30c0f4cb07219632a8e28ea082ad7f4944cd174653513309311645ca90b312630c51d3325c58d8d14b5c451c4cd4b29e958618352bc52d5309f15e518494bf93b27c9594b2c248c8b8e61072be2fa1c8a94ccbd8998b32f465854a5652c5baaa1464cc4989d16a15e8b89a91626a4b8aea8e60c958aeaae232116574a18bd2a62bc29a6ab6850d4b48c28c5796e8088093347d59)
(br 94
(k 8 25 0xfa578b70972a65989125632c9394b16a2844d4488694e42bc890390ea2246516f15e22ca940416caa95111632c9288f8808fe4cca18af4e49d89ca820fe2bca90a3a4e174a893b1521b5190755c46251d08fa661dca891909e54c54ab2107624aa9332f209622d592c25049289aa72a585789293949cb715247d43276504b59252c24ac9c83f91f1f457875122202938551612dc4e51925c0ea808a928cab956106a28489020891529a8448ea4ec5a8951468d879)
(k 9 35 0x1728f95512232c83963256102102558a32822742887917e21c8b08127c2dc5f89f146b18a11272e4a18951528f8b31794045ccaf07517423e9c83aa362844a879146464548af1f42bc1162744b95662c80a3e1e447c933441722544099915e8d9192726182752745c65827447c8151d3b022c9d4f54b4d40e5570a10d21562749f15e0fa59868a722542248b17d17222c83a8207f27c5986512a1e45cb2a0b92744591b14629657b4e2be8c8a18b496b5545051932649ca5a2e2c21e48c8a340425c1e94b20249c9c842272274a58af27a2544599522e1e45109f05192622c4b87f28e2444e85c93e0baa4e1dc9d464ab08b9725a824d412cc224cb1190b32e4c305caf247c6908ba323c8af9170ca5498d2564082cca5a726543c96927a2e42e88914f47ca89571529da6602f659c488bf276bc82748b5a51f1428d93916652c8ba6a27c288a92ae2bc80ae20448791066544a89f0ab2bcd11020ab404b697b0f6514a8a9e0ea5193d1961026188d8815c40892369c8af20e5c44093d166112a58ea5146591614747ca893d28632c598a917e27d3b28220e8b9614d4abb120fe4d46188f12e53c518aaac25bc504b907f18ccd94b23e48c4393b31a5fcb892b5644d4224578851661e47513e114b08a92b208103a8632e5432720d254831ad249824c692362b2408b92729a8a593930d330a913e30c598549162bc9a8a20ab2029987508b9562a4bf14630cbf88907541c8d834a72266578fe26eab84493713312e0692ad7d29e5bcb0a022cc3c8b90732bcab91b2722022ac550b92045d0af2dd1d)))
(k 7 28 0xa892b17e2dd1933260440961146554bc9692e24f49c89d12628e5492d25e047c931722bc7528a688cb1462a43699915a1a430c9996d1525ed390a32dcd89451222b430c6107f574da8b147c3c98115e32cbd0a297a2a4a193b2a64e4a6a3215147c8cad20394e4a993b2be5c4aa858a8eb0824d1905892647d471334ac548a32e24a82848ca6615a54843a562dc5c8692746253d4d42a4a888f2aa534af88112a5a51d))))))
(br 132
(br 90
(br 94
(k 9 27 0x1531961460a349c54449d2f1fc1fc5191641c7f306564cb91528e47cb715714132c83afa296a092f2fa52c4a8a349cad91f5d428c4314b4f55312e2c213d2045d0fa51c8385190752c20441276134108914840a32cc6b1865089e9471614a48387b12e264a94042dc9f0558d116e1e4518fe578559392428d86582dc6594314259c83a022be32c912b6a994d27a47c4e4c312e4848911528e4e533153065a7251c9e94d12e27c9294b0961ec68a4e41c404c326667841c970ab49c578890e62cc4589ba9619e9086793d27659ca795f2865644b9960cf32ca58892764dc9996f31a488a928a5348fa2e07d14b1562dc8b1428094316656c678a1889166344b291529a33a6792f27256d270cf25c51d3313946c5d4a9a3e122196809752365f4a68892b64cca1865a4247c404b728e2cd6707f20e8b85b93eb1832c911562840a10e65b9470ca2c91f15626c4091245c909b619e51c5495116e0fe9793b23e2a64491b29a4cd0f)
(k 9 31 0x2dd2113913926657c558a32c22454d15532c2454527648c928b1a421865c890a4e7189f27a45457c9092712151c41c7712527c3899e19e599010404cf36e6a43497f2ae254508b92c62fc4982ad330fe2e5431b615a61a8222c5489f20e5345789b45c68813e3f8a311610728ca596e2cc57cad07f2fc2dce30a595a494890ad46c8103fa5e41c9299e11234436d252ae15a618a1a0e15a3451b1a458455c8394317e4f8aa95a53451c8954428e24c6915a4d89086893e4045695215f24e2be689a110141c4a92f16617d48533204484d89272a2144c48b32a65f48382a45189315a21c2a90259c4e87d20e145612caaa8af8215214cc449070a22ccb28951a23392529a0afa4249c339452ae544719252042b55325e41c4d8951744cc218951c633cac85d0de48c8389315226c45a2e1023491b1b6658558af2a62cc5189d0db19c388ad13e2fc8085d1a233d391171c62bc6d89d1422a4518b313e13e6889b272102289729488d86186189138cad0da2829c87189136c44849c9132c12732d4111750c49c892ce54c8f8a314330c282718bf2dc591392849e9150810bf244b302052708125c1fcc3116196569070cb2fd171462dd0103f97f45c5f8e325430c4b87f20224445854cb396f2365844a88130cdb51c0ce0ce5986f1425aca69471c628d2724a41c0fe9395a0da9c8772ce6783f8a31c64f838d61202549321c6878a68144ac8b73445c8a1132644b09a107d62433cb34e4408bf0bf27c9183f93950441c658cf45c494e308116665993332a089714224c579072b228ca193b17e26ca893911613649cd113e272548b72ce4b50108b87f404c314307119e4bcb18db23e4dc5ca8224ca692d11628c8d9251864e4a88b71362025488b9a251c670678b316e22d5313251c4791b13624c5c94d19630c548e343c41c26c919962dc9282455133c28d3d13b27ac491b484a5))
(br 84
(br 101
(k 8 26 0x1129c8b712f4049989ea2e5e84794a1445989e93a2e26884e89994aac81b8910da4543f95314643c932421014f4a29331265644498125a4844289f15a17ab887f3124088094d0525ccc490f15a274a2959102918e21a9022c2b9821127624598950c22149c85ec8b97128a4e845264274551332b44e54b29a14445c594db2f41cc45aa622e0b71849394b1562664ca025445703724236c5b95324c2f42f52128c58438a2a1266884b88113a2542a9550ce17a568d10a224c428a32242b434a369483f8bf12e59c2951b16e2b4e3)
(k 9 36 0x23e29a5f92f12e43c9991715e09b25c999b61c412e294a30b312a36c9396e26cba87115e688518a69468f97a1c4404852aa19c838910ab2e2478a393211e408970808a32f49eaba5bc2f55713e09ba8e9c9551024649684c8bd2c2214a688d4a446ca6a7a55c4bc4088b28c2f97e10751ca9a9643c2acae8d12bc4053305904049991e5e9b628e508b2aba11e488419461bc4086713e2e22448f89513e554559321c4428d145415e6d91b21e28c689360db2dc23c8095e43d6704091f4a4688a54841012864dd392525e8a12962dc9694d13e43c29a5789f2b652c878a12aa2049694525e2dd5d23e17a90a4620e2fc4ccdb13322c68a2e3f84a53924259c8b96f1b6272285151154cc87ab22a25e42726451b2444e4a32422049e96116e0b719c5285b09e57c3f87d146564a686312723e5ccad94f27a57cdb22e48c5790627ce30a313d16e4a4528a10bf28c4f8970ae43c2dc4b89f21e28cd147c4d8b311e41cb908096e24e1fc8395910e52c5188b0b74048aa7217a4b89108f8b72529c90123c9988f97220e8b82ba1e27c2946d9361592f4a992908ba5249ca98b911a4b487891236a68a12bc404948ce4842e47111f214718812242362dc439231231062ca9ca520b246871871294265590b72364285b93b2962bd070db26c20c9c96611a2dd010a53444051708b27cbf21e4e84e4b71b64044889f20e574b289b2b225c458691662bc930e3272464a292d22a50cb38890a31c6ae9530b22844e8930612ccad))
(k 9 32 0x2b613ab795d10a11aa385848f2e29c919133194399322e25592709d49423cb88751425048914746cdb08d24a57ca69c62028381d94624e1868b95a2024cc2b22949924e6d8732a2284b30e3166545531414542a61d4a084c9426d94b1065445689c9c617445c8d15628c2745095117e28c8a8932cc275274a42524a8db17e17e71a42272494504e32e438c808990ad5b4389151662449391626c4f85982cc94aa63587f11a2824e8a103a96614c448710ba244418ad11a4d85c8ad27c274a5099a5e8b8978f62ac83894a42678a98389532945f8b9116564bd89b86d8b326e1fcc495f112244398b91d44590a1074a5231395b44bc3f9460559722544890f22a3aa362ca93894a2e1724d9a213938c21410c892f619c4b86336c1d47b11624c06d4a5572366e4c48392e25644a89334455cb90d14544548d1292b41d49f1152029390f2dc1b42e25b8b24948397b28a2ccb09331462723e8cf14a2344549902ba82568a18f223c0b398b26e46d572dcc694b2f65bc4693311e448510c22b49e8cf16628d5113327c25e2826d89c92f09b5954716549c504d9afa14691a2a1b65f85590e1b6998a5166124a192213287867a4204693d29a4c87b2ba6d8b708f58426d370db5c44f85b91620c124d11392cc59c33d5d11e518aea0e12723cad0492ac1852104c8db0c2b08ad1275bc505372fa234909228082b41648c93253ca594108d0bc4183d09b29683891404a98a69564844f8791a25151702349126c9093d2a21cc3c83d2362dc418751b62ac2c90f26623c568a32e4bd)))
(br 84
(k 8 28 0x2f48089f15a4e43d9152c2474918b305e9290e63f92d1a216e5f9591322f4a590f454b108b2ac5684ba0e50c2f44890111213b5650f11549c132878bd19443c690672ac968ac9026586592d15a23c5f894a4e28c4c88aa023086894a17e2dc1465444ca2a658d11b68e89c8d147c2c5614acb11c4ae9452ea2144089115a1964c86daca2525f92d05ea2a9c93d14a47d1b166534b50ac846c6917a9495f15a25240865a4e5944c91f11d404a195114a2ccb52325349aa661622b808e2c28e8a123e2cca896513e23c878871464045696a26515102234a6935232498e30b32745c917)
(br 135
(k 9 26 0x13b23c519075644f5232c49a86784592b2bc4b96f0922dcbd08f5a434847a724745447348ccf26616a9c97125e4ec8a88d23a5185192e146428c33442d42d52146c46c93024c614849c8cf0ee2144091f16e30cb904d52130c3689f0f62b46788512128d190af25a47445915232204991152361dc518478cf0da2843585923a1dcb91261726887310247c910af01224c972294af2a228c5085a92d3449091d26a4eccf23e23c568b71625985145748aab246d212ca5348e8931324e4204cf32c25e6892114a0a8902484c312132cb089f0e62726896a0c307f32c5796a2b45bd2f2322ccbd05eaa6272b387511a264ae93313947c9392d2325181365e8b713e484b51461cc679613120992d4659611024bc2d4b30b52dc46ab22a6484d12564b5231455c4a685e8d14d5010b91390b30b330ca524246c4d91f22a22cd10979075446789b11e2b44c8951261dc458b32c4132ac93509e1b44f9530ee2144789315a22c5987540434458a761a430c8109aa425b8959354644043449092324e51cbc9626585c91a4e8e3)
(k 8 33 0x2a21168396d25e2dc8d8588cb07f08b32c20e5897a2bc67a524ccce8854ac1fc5e93e1868e81b62dcb117e1e48d9252ba54cb28bd51c4fa4e16e9c8b305151b12e4cc1162852b0d2339671fcca95b19e53cb48b2aa2142908b130a274a9ac204959c339211f44ac59038a5612b1c4b48d626cb0b6228eb684d867142428b34a451d4133a15e2a2b38670fa514b09410af0fa09610c8e96f59c12c9b04b54c2bd210af2de2fc8b16f24251a5267459b122424ad272f21572c6475670fa284599792c20645b8ab8722f43189b2662529393e11227cb48f203ea3a398790bd46c248890b24ac3296d266275393442f48d89c8f21c44e88f102214b48a12444ac658bd2645684e48397a2964483f9322bc2f4d113a17a408838a32c44bd5f09b1862045191d17e32c2e82752b264b726628212f55cbd49d01))))))))
(br 135
(br 113
(k 0 0 0x0)
(br 101
(br 141
(br 88
(k 8 30 0x55d1717ac496f2d25494b1694ec518b72a24fc5452f1175e45753515a0a71265498d15151445d2b2b62d4c112f18245d5f2ea0c115caf95125e2b46196f14e2a2bca9208b1a12d5512446248b97512220c3e8c30b257ccd1be1691829e85a44ed5705724653a7a1f5352562c6838b498627a3c95f0a30e212a6197a2de2a45daa225e48d4915d5d4312a38a91475845745ea46112978c4b3230416eb0af245cb54841951c4aeae227a4c45a9824ac8b9490ea534ada5a182112a39572c21d4af951121524bb96529a56c9192b49451c9594535228cbc8a70895c45a9691492f4a89a211719a174518bd0c11a21fc9fa465f49799729a5ec9289d28e9e9322be24c345431025a4518c11165f4cb9b32f654445cbd25a1fc9192f24a51c9aa6613328a4b4bc9772fe26a9f963644ab92b25e624a697128656c50d47147484ba89999a37d19)
(k 9 28 0x28d1d1765bcad9332ca548ad19a4ec2e836845c934745a94331635c5693b2ca23a23ab199f31635c9d98d2a298919176608458a74d4af9472a250c518378814cc31982262bb829d3b464485251330dc1232a4a726231d631351ca398538a92d44849b054a32488a3931264bd04644649c81e9124c4348930fe9a98226a9582aa2e26c4294e6189093a2321192f44d491a62154a709524c4888519a5748b8df0c13946384093a26c751190bd2ecad8484a951c4e9251861d4b711923a054a2e2f4a48e52325445253530424cc70932443989b08b30d310c123a4488ea8e2dd4d050d17474c694528e1843a8892a2244ba8712b65942a4bd1023946692529a37c6189d23423215d22eb087d2be2f4c194727228c4295b2ca37c999765486b0ea5345394a18e1464cc24d2f1312a25749f8714f4318b70fe5485e85d0d64bc3f8c33223485d8ea0a32ecd095b17a4888b92f126c48529023044fc26654a765742a4bb2ce2545b5172c630c4989129c624998811829186093112257c8c9752861c44d85d0fe1ac3a88931e22c4a92319a2d45282b4a913648c932645bc4c53d4842425553b22eb8a120e529416a3487925a2444e939186224bc9690630690f24843993930c3f97913619aa388d116244988b71ca9a87294a16e3594e23a5488e932424d1))
(br 99
(k 9 27 0x8c9515649787d27a2d43084ad2d24a4c4d10bb24c344b292145c3449107d22e1f4b30394e44f8951121c437869344358931334642a52b0ba2424084e96e2b53505d9524646322a2322322ed3327a52c5a89f84b4bb4ec9394b25e454468352c65d49ca424943585d1022b51d01553322a8e85f24e2749d9821314d4394a511a3a8448278909765485d12a07d2ec9994658c408752f44c46093353409b45cbb24e224465512722c2ac844a5a2dc9282ed59484b188b8b32744cc2a531242498938a934428649c2cca91361d4568bd2941d49316e534909314bc14d4b4bb27258c928d125e2f57105449d2949386330245c24561312344b8902305090a913e2b428822e9a8f256cb18b2a4e4cca8854a9a22e2e88b8d61228493925a51c1e484a32232b885a8b095226a5992b484a50408892947508118c49c4cca528c1524853515a60ca696e2660714244653314d4d42a49b272272a58d125612e26c998a92d43a8424512dc232a1a4e52a5e26a0ba16e2ea4b8bb1361122e8b52b290a8656c45d2b2661caa68a195a07116e26c29426c5a96e408831092a456a8612e2053325697818c4d88f4248a88b143464a30c494652d3914312f28c54844a422d4c12f501)
(br 162
(br 94
(k 8 30 0x1c49a8a704da5e1769d8652665945e54d14619e485352c49c8398914242c52304252f4c4991210549769d95b0ba1fc8a9351328c85491951c11659ca38592ca5344c95d22e4cc599092d48a93926a4648f05d0a74849996516e424b88ad05185912a588e22649a9192047284b9191514d4549932b645c23d3324a6042a290a4e5345e42c51726a9884851927e4f5470c32668a85889396b484a69712b25b49aa461661464789512e262538992d2534ac890a2a594b6a9613e265390a94245d9ae2ccb89493125d4ab90729e4aca692f24652cb387d149424a18998fe2125955b09e5fc28ce51212be9e829c3b9521fd3911927a938a39332e259c6194f27a4d49292f286a88ca2a22c41b9073424eca391529a4e45d8c26085a87319e2dc409592462c416e53a4a16a4889c8a724a4544894619e8b84da124d4d1)
(k 9 36 0x14660a662b4668e54642a4668952ba3955f1365c43f82a4c12be41d2f181624404b713352c5f52511a1ca304d1119454455471434e49684c4c11521ca90846840946809390a92dc204cd0e51be334c49690b24e45495a15d394548cd4642421c4e49712b22b5012ed3513519e4252307918225e4cc569092464949691513b11a8c8711be2144aab21a4478bb19a4845d0388c14cc398548a328e564489852ba2dc5685d0e6808e50cd4d4404bb19e5454d0548219611be175174f42c9251435244ac538b32de52c519491224c92d08ba624fcb49274542dd590b2a7aaf8959434ec2a4479212d2174ac9822baad8a4848d1749d330c4ae257c9993b51c4cc9d8acabe5253515913d4ec9a9335444b4730d723c318b796624cad85f13630c5393f15b28622c3588314e60c4793e8b97f29e2ca9892508149cb98a195d29e37c9392518629ca48cf57c244990bb55cb182e646ab250c19aac9b32fe50d490a74d45ba7626633d2b12b5449086f935242264668c1624256b28df4544d42cd2b266be85753551d190a917516ea493b039a2a50c9d99a16a9e83c91a5443892513b5a490848c679432b65949993d2d5590994b49a9a22ca4cc5a85913227c918a92b6304164549593065bc9a8ca4fc1868c935544b89475344bc30d2109f4ac458812d64cc2cc6f94d1354acc187e0c65a8939a20f2678609320bb13e15a998c34d4aa93d13337c5ad2125e1525a85da6249c50cba8c111e22cb78d112727c61aca2ba2752b1c513537c9892b2051716725607e9a88b29a454ae8df58c3049a8df51c24e8b95956c176609b51352742a5732ba29c478c315a0a94d4df08f266a688b8518ee2b83b8df1cc4854713f2d424223c5d16a4585cc8b2dc2966f92d2f24fc811613453b404b1))
(br 176
(br 64
(k 8 34 0xc10a51be4052d11949425e92a96604295230a95746684c91916e27a8b8c309d2a45392312a266274a915a5542e89f12a3044fccd16e1aca587f136464990963443450113348cb88cf5642945ba4a5750918726625e8c92d39414a928a193b46551060a662c49d8cd2aa52c91880a7a575470a50a909b45d5924e2ea9786693f51ca8852a3219e8495d1ca9882ba72a0225c9288ba5a2dc938cf1864ec588791be1caac86fa92254688969824f4c08a493b544668a191719e58c939514c45e46fa461be34a6a16619a548bc9472462f29a84d4c145c9285d19a5880712d4c388b13ab88c110a54b52124cc8494b1296ac81095912a664928910d25289a8a2152a8872a32152a487299e24684a4211937c9e9211a24682648b9822d49194b2921a41829ea421826888ca8649d1d)
(k 9 31 0x194930c12325881d2a2494404a6a7a2024588492a2029c8988255313044b5190c152cb49251014246f89745c2c46b0b11fc2941fd2525a4c42c5710d20d6848c134420258aba09528e15246501524344b313d16a1a4848c312e8b85d27216e5295129c09e609270fe1013043faca2144b8a316e4e4a895d1be3a825cc11be20ca4a464b43492525e5c46891928e654af87324e5a44b53b2ba15d3353314326615cdf2c41be8094a262a8852a7227a5ba6a0772c48c8919be46828ca726a4651d0518b8a02564b12624743452f0d10d12c5631675449c91911a5751504d9324645b91524a52c9a88ca3a72857cc49191164b4928a19175645f523091ab24949eb5a202528ac95d14a5f4a4a76544b111547445c688ba053952404ae84ecc151c50db72b2588a389a5443346b0d11fc334932723948ea6a2c6469094845c4033d336453524e58915464a884a8999435449f96716a3349e915594295391171a4162574349512f2244575674d48a9392b63450113d4241095251728e4049ca9625a594990d101f4b1146244c898316a52cba9764e460a025948a8cf1894244c89548c264e510919a48ca589198251c305751014544252d24a162688849192eaa188c91525433c808694d41a24ca7223272ab20b12e2808d11321a26691a0b390150cae92d27a2344f4cd24e494b12a224450ca38c30cd1163492324a344538a32b21e4729390d123417c1f47716e25c4f8a7abe29c929760f2b1852aa210483a6a2462d4a89272d2464a1925272679094842126092513630c938ad28e2dc8095116227e8a85949c9150c65fc519325c4a1a3233c2645289345cae8304a94845744e4ac8a72c65c44d9230621fc318cf1666896a14a464e50549623948ba6a26a2a49508b9194d4528e51d414a5988492114a548912ba1d48c88499a4d44a8d22464848d4bc9d))
(br 142
(k 0 0 0x0)
(br 183
(br 71
(k 9 30 0xc65cc608cd0b38c6295470c335c4047315224c598989ca53c24a8aa2e534bb830d2f2e653c30d4727a0cd30d1727229e30c669734842ccb3ac69a830d2f4245ec598b88bd51c3996219a4d82c57d28c358751472343345d0b12dc2c4991495342f4e51272cc205a702ccb168c5189b57c630b12422f4c31212324e85994724c24c61844890952524618c6182af8729662026f9392329a83188c8b74bc939a1135162264c58a685730ca79274042c461aa20b12f49ab6626a4989e12660c6195f16251ca5099202b585d4a495f3062dc4c8bd1662746886b51c9f50c4bc2c4d113d146424bd0bd1d4ca94d0df23249ca68575495ac61a2e29213d2a51729a30c4f8de29e30cb31392624985a4809391864b4498c0a2e6095d29a22e6fa6a9981cc5e94e2dc5248ca6a1a2ae8910d15c40c253a8e2345355113d0ba254519352325282cca7484306ba92d2ca49c9789ea6a26a689190c351ca496332626a45ca395d27a2cc98a662fea68999475cc6f96211206f5ac6685d2fa5cc9788d1be49c999652c43a898a2e2324c92d1214e49e858aba1625b8334b13451509393d13e594979190b296aa88df2c4a6939212a185e8485592ca50c266db97b2c65e96a1625989f22e5344693508c8725242c46f0754e428d2f1355342424d49794d25a5884f89e54858ab20de4c98222e6fa029d8b89592da5942c4c119a17a162909754f428eac96d0ea969250c14e427ac4a2a4cc4689c8a52644f4b6a2e2ca334c4880a2e9388b9275342023692f2d60f44e9651012a4a692d19a302999250c117a9c89caba26d351be266484ae89342523)
(k 8 25 0xcf3448b8952422b4a191916e3345d81669dab248c8b8992a460850ca52762dc90a7a2328a86096719e1a4919270ea2449c94332a575330b52724644ed211be3050108b1be3344891a9e919484a1a5a1e45687513b5f4b99672ba58cad9251174bc4c8aca9249c5253312108b2d4d10929431a2335495942ecac8491665248c96e09093d5c54324c242c48b748cb108c932728a48b115f2762be9292f20e909932c6152394568df27aa191909695d29659c9ea2e9986089f11659cac8b71524649089094a9c92313b0a513e224bb182176276524ae8fa37cb10df18c2cc6f90215d2c4ad0df30c50c9692f2dc3048b90725e1443055915a30c4493914a2043aa46808458d133d35))
(k 8 26 0x9da424544ed1924a2422a48a88d232232608cd4bc4a8528b722a728a192148d5919127e48821238861266574b51522543f86318213292915344aca8e454398cf2b64cc978cd1be5e44c88a95d3125484ed21266b488aa961154accc9892f252c549492ba24297aa21014bd550678aca7690a461524853d24e09f484a78731be49cb48992464f52513b1492ec6faca1592d48a899125594d12c44fc1be58866a928c8e52024f4750a914a2023045da3252c9188d0a54944887524e254d092122a8b89e85886920ec48ad1025949192b0b14cc27a5892b266594688893043a868a920ea2a55112b117524b3852a424bc8c95d08d395010d133d35)))))))
(br 97
(br 141
(br 143
(k 8 30 0x4642b42b4294a131c6f89d1463049f8cd42428d7d25a2c49882765891269cc88732da1644986111a2845288523231cbe90913a2e25a8cd4846892b0b12c4328873266049887d07d29c1e45e4dc92e4a85394614e2381124aa42b785e92b184465650894e42569c9426085e8b118c0c65e8da126568644c12721e44493a0f21a49c9a22424e48c99a1a212a9088b2344e4a505b521224515192ca494ae8a515a19a988731422f43190237c0a3484a11a22045e8a51762b48c98e9a825a3042944494d23d3508d21c4093331cba94b1462c4c48b520e164848959a22f4368a72e42f499)
(k 9 37 0x1510bb292224182a3a6a9094d21209a9aea888f296050a8e48c2388f0a762cc1262234a1851cbb42438ace28612123c5d86124635cc12625885394611e5a97a1621765e9362645c81491aeca92e909530a71aeb79811721ae5a88d15a2944289b1be3345093113242481119084a8e6143e8d70e250c5a9192f46689b132b280a134660ace23426a5899a48c1fc470ce294388b713219a9c8430f617c298918bd20c4da8e4c4848851466885a811e2047507e21c5cace46455cb14d4b28990da35c9d0989623457f13529254c6882ecbd19a274a484d8b484ea921f45da6a538908909624a8a4a76a389a9712ce26c5a89d27621c51a721624c85d97228a8494d2ca8385b88709aa422f43c8872c4a693b2ca35c9c9310fe4244c91922c2545393116226c289391324245c97f1352049312f0b1304968df27295917066a861711468ea42286bf93131c3044d47911e53982144919710c21b4bd14226c5c5791ae1624582789516e26c3095d0e42c42c4539823483c91a2142f4a30bd2d4668c48146449829a89511a214508b517a408c72569081794d4b4a424aca88d72c45e8b22aa284478b12a226c5a54311a2149892d18e6886385a46386b9129a9072569093a0f22c45e8d3a625282da8b83b25e14496893176b393b0b241c95a922562f46397217208b12a5c440a425253510a5fc5b8d70d109745ccd85111a5a43897510a19c8908b24c9894313631c5a8594744fc8b84d9a24c84d81425e8cd25ab897622c5b8991264ac4ea7227222e334b159411a4ecbb2a2848609172621426392b26a524838b95353d0810b2ace176a197a54c9a86682bcbd29d191311b44648b18e042517534be91950c9a9261ae53466a722321ae98a5618e5c89f9172ea4bd1d13541c1490d260a6a4744290911a31ca188b99a688a196727a22cd398b29241cc192b22e6548489927533))
(br 145
(k 9 27 0x16a8390129e35c8b85645653548429cd1143404848a51be4084096d1322dc8b0d147c3049d935272294578df2cc4054d0992928e83582dcd154c4e45bd4d1be9a868a121150752c57123a9088717b1be16a45a7627a2f62f6809531aca491f50c4d46fa2e1ec4d4b12ba52d011424949c8a69322664691d26213237c518cd2a625aa488b2424e53d08d4240b322cb711a50c5394b51c254588fe16645c1ac3d9824cc6f9022020f24a9390af2cc848a514251c4c92616e8aac24788b8d116e534368a722a4e44a90916a4d8909760814048f858a429584e41c48b2922769987314e574a384595e4792b2121ec45c9b22a2345d97a16e34447d0909951c37c8d0995243453d13533c2f52122a132296688358b350c29647d311824852b08aa92328264b74ec484989365881ccb117a2b4538589825da8a1491be9a8335070b12ec5a93f07e2dc288b30812945c4d122e37c92ab217652475052d012c422e9091507e4f45b93b32aac8d13043445093319e404578bb2ba294890b32b2344991350ea5c42ed21071295390409322844a8d14241366899514a1028491512a2c4525175949d02d855102524a192b22e608710934cc4e8a519e1fc4d88d1624244e4df1762f4b9)
(br 149
(k 9 34 0x1824c89d1021bebe9a93125549e94510620e305592744c8492ba1e4448284df0b3274730df1743046f8720459be1c4679892a64b51907d304ac9022b25a88a94d16a4f5492c411f19e53c308a754d012ba528cd05daa65149e95d19a5243d88548454d3926219a4e4a99a20bb464bd0891a26385a8ae8652ca37c928609021534546f8a7464449551215244553d19a588a4a624e413a334b13442348c8cd33c202a98d11be5282d4428cd2b239a9a0cf514454812025e8498499662744186891a63a5e0c729a1eccf0fe1b45989925a2dc4ecdf1824f45e9724cc1824ccb68b5296a28a52a628ac08bb1365745688d19a2023985298e182968ab9314543452510a292534df1192e5170b10296a193a8094d20e2bc275392b440463afa25a6888095928a534b2939296344b724a25e5c838a7a33447cbe94d0a5907514348791121843aa02344565511332e45645ca7213a12e58a5e13a668688b94f45449c899a9620c3c92f172254ac845a922044bd1931cc115123e988275012666644bcb937d35)
(br 153
(k 9 23 0xa585e883916a3854d2f2cc1bea5a2e1a22c4968a72022c237c5191f27e33463a329d85e8a1a0217a4c8519a21423583f94e41c8f8f60ad45c839470da404639762e457ca197b11631cae86f2d6544a992d24a4fca381eca5a1297863a72a68978b91432d62e4a89a231c4545387f2de2cea297a11658884a9625e53c8f88d54c50d3f0bd1724fcb5a9a2a637c988c71a24fc8f93920e57caea7628a23e54cc72ec424608b119a6ac6894529611aa492d05dace5389e9ae4549888b05da329d8df45d5915127e2cc468b518e2f68c9171768e89cad66085cd5f5eca894b119564a4860b2a33ca69170c12ec458a511a25e23222cb129e2a61532c5952761845083a8f245c9514625e4688fa7212a44852c44a5e47cc740437c3044e98e5c8479452a64048c83da5e2ec588612ba1cc5c97a11e544a995d13a9e84a99a0391d4514dc8f22342f4a313d4ec5892d15f3345c892a9220e67897a2e276349a212f3044e93d1620f68094b11613a929070a32966f8cd20535)
(br 157
(br 131
(k 4 11 0xc117a5a45c93f2725849e868a5a4548e909)
(br 107
(k 7 23 0x4793650c9f9530812dc6791f13503191e5889925a0864b91d0c22c29885253d22e408852322328a91f3042dc8b0809829c8b79392b440a6a5248a92d2d65849787b0f226c369651162c28e8a5232234a68992725189c82b495274bb02c49d25a1ec5e94d13222cb29821948f93923a4c48a8cf0b14044689b14a284b3)
(k 9 28 0x9eab22964c49eac26088d19a1666f890a7216260d2f0404c19395cc9693f564990b095525a54ca297525e608df45c25e4849eae64fc9a8d10df45d7d0b31174d49c93f25aa68598a793948432880a622345cc8c902264a68bd94d4b4344b91215149fa8e0d153c4d5195fc202978d127e1be9a9475941352e614d6f3045695312a20c668a3a724486f93614d2724787315a51c8494525e2345c89b2f437cc757c9c8158d62a66f95109528c468a9a9a2943d89b0ac9625a8809320df2954913514a8b84e5351b43046f84f48f09d1ac5290925425cb7aa22e44046d0b61cc4c8ae059ade6097a202564d106928a264409492a64249c91929a668344b10c119aa989d12a2e489135404a495948430496a7a2344d85895a2844bcd114d2648484b97a5749c84b91245c528851721cc83060a6a63a8612e27aa7a3a2324c4a492d27215953d211395144d8a789b2f48e8b891d31c31cd14540d10f62145993665cb28732f645c98919202a18b91326bc2f88b2120b31629793111662cbf92d26a31cdf0c720c5a8a733c09a9061369092a4e44d54d0ad2f4368731092e54322a12a8e9311165d8274608ad2ca515430c718260c2f521424a5856962264484d1143334809152624745640baaf953182372a7a424042ed4d1692b43057f169574459512629a833d5328a17a9089d1212c44c8b29a24c46691523aba8908ac9622f4599312d42da1729a9751a25546696529aa18a71622645691d2624048cad617a17a908a536a2344e89908b2ec848b514d334175a73469c82cc84aa631c8c9be0609622945688916a2848ea9a4249896b242344144a2972212a98608fa2044e98b4fd1f)))
(k 9 25 0xbfa964e45ec5249688116f485012724645ca6a2d4c752c8f14226ab784e92651c2bd1917216c6b94a11752c52c37d012cc6b931232469530b314aa68908b31a24c49e9953062649f94d0b345c304d7172494b1098962535510c112f4d4830b541c37c31c518f65346b8a516254ccf0978d118e4e5712da28e11e1ec9098e5346f89719a9a890ab21a231ca693924ab28678c119a3440c280a8eb18358688b117b33c3b2a6258329460830c754c9ca022642056716c20e588a504e4e4368a698ea8897a962a29f8d75ac13916d484b790919a29a6089a9a252c6b15d2722d496951212204928f6264ba98301ca6a58ad68f823c468a31426394517254c8b97a1720c74fcc125a59c4993522e524a391915e18ebd9312428e85c8518d133c988a989d28a584b11355246f8b50ab96227a6793f5642c490aa20fe4c83452f5948486fa320c74f46fa2e18ea682242e8a50a55949c8aea5a45c4b4ad31c5895729a41c46845d350ca6f868932808428689594851d13d2424942b53126a474689191724e4bd26c0ad4646692d09b484274c12624e5352121622f5170ad1e43688923a2e423e9a85085ca3a9088fa32136a389e92120c9686fa925945e85ea1223aa69171214c42950131c117255352324e49286515a474d704e9472548092d41cbb))))))
(br 93
(br 141
(k 9 29 0x8c9232ce54c9e92d2722669a838a420ae539250da41c4585d15a4740d28e90a1d43d85b8a92841ed1735c4d52b28e13324a35c19422d2b2c44950706329c6fa6a2d64d5171214741ae9a8a30f62dca593d10e2329591724241c6f8a708e54822c4aa7a1432c4a920e51c99a460612a495a72608549720911124f452a2e47ca889316e4eca38c124284811a928df2662d5430ee2322942a652a1252d1f08345c45d31171122284c88cd0a52a4c194b10959c9aaca2868e85b87b23a23e5c917212908999192429598e047d3114e5183d8b596e48c47d5d1394f43e8b1484a9047c9e9392a4a361c2d651cb511261cae91962414e519232ca474a694330e1e45a89220e5341ed19244ba85d15149419f4d49d96b162245212a21c4838518f222c5ac7b2462d4574a92b6684b294d167474a10a196241d3322e0512864944aa321744494b076284a397522e48c8e9392b413b47c3d8970a962c3f94e10e4188b1394cc2c449441a4259d7713363c4f57d04b2dca3853ab6266579230af50c292a196745c2a4918a4a8622ea99391872dcb689aaa2106b58b3a661534d51935c18c2bd1927260ca58b70924852b0872765b4a195f30e5ad073045c4a993d29a16e1ec9517520e4f53b1432a64c4a8a961b9254ad0e621c50cbea2e1424849b13b10756c50d3d28c182919212322dca8890b126b8a985cd532dc6098502ea769087f2b64fcb691909da7a52d4326659d1f424bd)
(br 145
(k 8 28 0x254a32f40f22a53102a5312c4652b24549c8a58b697a56438a121621624cca38df2a49590722a5649eaca17a2dc691314d5450bd0a326a9094217a4482c5750498bd2dcd722e33c42a022b42022dcb11124e49d12113a292588ad2623a82449d20235c928b71522865e94715a2849894a98a665897b22e1e4289a72ce4fca992135a654228588ba13ab08534a4a8a248988ae17aac89e8b113a494229150ba6e4c49652b25857d09d4d453c8b8b5a6a80875112424c10df0b541c569490a5424548b11465c8609350da1e4a68b926645c5692508d4e48499a23e2cc5694f16a2a51d)
(k 9 31 0x1d4c186b89d45c11d5309d4943d89a97a14c27ca4a7224c5c98233c47c84901262574a4a9a1cc6388d06b29429424450cbd28a1dca987512633c951822e42864e962166a58cd14e35cad0b927a52c5493f0ca1cc6b8bd29a2549888bac28e85982b982254a88c729229c4d4bd14226a3053929a23e5c909262518589be0b92029a915162838639491515642cd754249689b296274ac88f8a937c4185995a528a48b91d45091502ccdf2948f95d4f4574a4a622324b5351092dc2125284d9093064f48a96e9086fa0212147cc109f29c838808c120e6b89a9511423068497527a48545047cc127c4a8830ca1cc8394518e594ac909262284cd0b31173040de2a40fd1720c4f88b2ba1069991f16a28c9d1011744649b1192ae50cad09d33c3988c9be1352750709f3344646f9724c4b109389c871312909332325187b2d618229626a8fa725d4a793d09b50cae8908a3544650508308a90925244d96e24293a124cc5a88b0f617cc704f0e64e48904856b31c9122e18e8a8a1851a425889c8732b6224488a122a51cae95529eab84fca32ae24284a021424fc999094c41bc9391712a4c45b93522a52cad20e5e8518c115229c485311422425b8d720e8ea7615213a1668b95d15a55c8a95116b29e9d8df2c4449710e60e62489a8ae149304998853062b46f9754c43045d14252c9e828a4e8df2c43042d1455342285c4c13124f4ac8a7142224510721743d89f07724c26a4e8930f61743492a1e42ba0212522e4b45a95129a1242e9312c4cf04e93e668a51510a9142528852b22dc6689324a4ecc70a52e417237c5b89546445c4f9153025c44888554c4582e535304a593d1422f4638ea0b92b45b90720237c8d0299972662a43f8d723e9a9712ea33431c6f8c119e60cad9720ba234c197529aa2831c5ba6a8c93127a9c822cc117a1cc638854852b)))
(br 89
(br 145
(k 9 29 0x244554528ad13a494a18df42437d3527a4548085e9ca09b4045396a2c28e850ccf1729087291e101394b107299e37d310bd13a4c4909ae17a5b8a911729a52c6b95247c9794313d22aa79251be4cc5252727e588a28d61ec14e9094b20247c6fa6a135202478b51be4948faf61622055b1312b295828a8b8812b259d312c23949f8b0a924c85891716a2f4ab90123e50c53d2b2b62655305b88f16a4944cac28e8194bd08f2648e8b524e9c84857123e4ccb6858a2a5142c57d26a184429271be494b2854a724e84ed350b5474b90b72021028f9330ea49c29cbd0d72748b921424c10a508f39454828d5924a5944d5392742945749d584265450e52e416e728d209933cbd22a1525382f50114e33cb5027499564478b922a1542e92726a184c1035887304508732624244d88511a2645289a9ca3a8938478b729c3588d13650c5a8cf474132538b513a40822ce50e64c41e52516e2864956f1022e4939612c4d1)
(k 9 30 0x2646785489f12628480909029da924e2948f2e44a85b12f2645684e99e37c18e9793524e4742da9a1194d4c589aa0247c8a9831ca3449f94707b31c3189d304b79535ec4d4a30e52c41ecbd16508e8b8578cf1ca37c5a884a9a514172275171625dc9384b3040f6978ad2ca294b79530965e88ca3a22e45857c8f8cf2948e8a90c624c6095331d5b09d15e51456cc72a62c45288d0afab6689830c123a51ca994d39e37c518b15dc458be94d0a531c8ea4e18e8b8731ac69c1ac5890127254c51ab64bc679ae2722de5e8928d1234234a52fa584808a91011825f527080a6a2a4499022641ca5ea122faca89cb062023954d16754c4953d22a47c30417a3ca121ac8a8df45c135495672a24bd470c72a2584b794d22e8e8305351a2588729434c54b029d192024c4a588b2be4543595229cb4951072684a385518b5140f91527a404b108f4742c5351315345651f1724e4c111a294294234a32b647c9891d182534c70ad33c08e6796a2726f89788aa4e5344693519e5e80d6938852962f48108e2842c4a92d25742a52d27a4544691d14a4d48093929a33cd74ec4bc5c85485e9254bc4655915353c5a8b924e608df10124a2dc2f4c134437c5ca9a4cc132728d129a2e44584e8e52149999e1ca2d44e8851a247c998df1cc34458849a6249c5a8d71362344c4bd0ad33ca68578e62e4345251be8b82b66f86f93a15a6793b23e4cca5182638404c723e4b4729591522c48b95d2d24c44cd450c728a4bc7295d464294d111a2a2344bd0a29826b88099e11740428a8c92f2964f493982344810c71cc4e45b8d12e4404df4d52b))
(br 142
(k 7 28 0x34421c6888d13641ca893302a9825488d4f4394b489b27ecd825a96614b587d2be27299899aa2564bd29e10e6b946172394908d12be1369194f11e5b89095b2724cc5ea7653868a8e18235c5ea2a50c2dd1f029ca9123484a32ca544a3840a2a50c8f89f1ca45c9313331c67919)
(br 139
(k 5 15 0x1432bc274c725654cad8990bd1492a4b10b11326b866a9a19ab28344bd29a84a7a214568df)
(br 141
(k 9 36 0xa9a1257431853a42174469970f21c4488849322b44257d1391d42a5190a72e468a3e1ac919672b650c668af1ae2244989d01c53d19a234b496b2ca265710b754447cd11234fcad8e51721a2928af2be4642bc8c8b51a21c43f9432b6494bd2c41523049e8b91a24e43887f24a56cbd19a50d3309d9ca08909190e2465e95216b224751162bc3f8908c653872a4a344c111f16256853972125152608d124661cb295d41c1a28f9311ca2f4b7015ca747c3a99a1822bc438bd50c20e689435242545485913a4c4468a515a4942c4cd2926b81524fc5892d13a152a286119a18cc12c255ca494e574578b924a8c85e860962284aa8a52862e49e9510d12bd3309097a17a57a729a81212d5512f2588891724b48c9392121f4578cd13215b2f53d1713444985ea661ae2ce9e8ad15e5745b89317a2e4b98cd2be4e48c87d0d117a998834d435c9d14a9784e89310e424a8814a9d8ae9024943a84b15a1825c8bd4d4499191355944d5310894251f2b64bcc704587d2c4484a713256ca88a382dce5242295492e61ca2e24eccd4f42dc2bd3d13248d311212f4a885243c96b2be54cb128e544b494556cd115a0bd51ccc95110e4ec9792b2c24c46692d2f22843c8a92d448417a57962394838b527613d2a2688852dcad972152b28a882bca92c5191be172638588a724c15e6889a98e56c8c93a2420b0a42588811164944953525e9e91914a6b8b29354e45945493b2e22e4668c71263450926c27a5e84c49da3e494848a993531e4953d13b4ccad89b20e50c5a853a461392be5389b23250d490a92324cc5a9ae294a30464cd2a24d4a751c112464a32ba23c464609ae41cad9532920b1a3e5e94925e5bc3587f12648ca1a1251cb71194ac1525392511a2645a92b16224c609192e4304e51be02a28ca3e4489325e3045e94656ca392b31d4d)
(k 8 29 0xc10b6a5a4c4d121224c999010d133c9924227a689650ca13c488df276a189f23e41cad8a729a1dc458c10d12424049991f27e50ca9083a7a22aa491f0814044e94d2dc484b9034549595272c4534688c125447c585211d41724d84595e4848f9ca08333c568770af41c4d8b90cf3945494d29413d305210c64fcb595b19e2c2808752da5949992524e4e44a89915e2348494d35c0a1ade5894f3442a5072ca4cc56857a0211e08f29c929072c4c10af4e416268a3e0ea5c826ccf2762b45489d172524a5060a026b8a78a72de5ac569251be5948f93319e4048114515e1525aca7ac2525314d411f52d450909394d42bc808991225bc8a8cf16a4248f8a952c53cb754c5b4730a726a4d826cd11523044190920223ca789f23e2dd4309b2e441c2a4b91432048aab608a916a28cf0ee5b4a189f0e659c5cb2e15e56c4588129e2e49a87716e9382e4af16e3d8a29152124049888f4ecbd)))))))))
(br 131
(br 111
(br 101
(k 8 30 0x1211f44a567099ab290aaeb393326e4b49e8b4aa22ce9f8998c32b459cbb2b658d2929a252a08ac92a2ce54863d2b2668b84d454a4613e909632a2bc85da965889b94a040a42242339625c4a293d2ca5748a899aa62b43a94d2b62b64cd172c652d8b0a98a959cc592d2825453b12b52417624ca94241334d52129a5049117126a28e9097b1472664f9672ba4fc674a3a76212ad858a965246b02ac9f12221c61883484a08bb0e62d45c53d2ca56ca894922a4ac5693b28a274a687555448c8488d4e430c60d2b161484a689aaf262c4d54702cab24fc9d9632a24f44889d95211a4ecaa8a9524a683ea561d533272186274275332c64ecafa522c24ad2d0b12764ad1512142501)
(k 9 43 0x9592126621cbb95f27a60ca99352ac3695b22e2bc9689d4a4a68913125e42c87912a2244c9492c64ecb08a52b224c51941045cb113e2249589914294a464e4849010ee07d13522e58c198872e4a08a711e4f8950ea2b45249113316c41813e909625595b2022669c87b1012a2504448ab4ec2469488f14e2bc6695b12928cae883272524b99161e44d893121424484812a6264cf27e045a022d456875126274c49025149294d27e5e49d826458943404242998cd2ca1024eab20f29d89db128b8aca4609b2ec5182344d450892588ab0f2142408932b22fc4787d1464586510a101204a39232d42c44d82488f22c5f8a310a2288a8da2422c65aa8609241826c8b895a4258cb13342c440459d3522a5449694f22cc195928e4f49987910623c5f93a0f24044188d2e2114428af17624c0b3a8ab297b1761acb69412e258c3aa564b4a891512651c8b0da2d4a795a0ce116a386d2b24d44995328620c5188b95a9f84b5010e42b617b5156708b4f4c18792da454a888312e958b512b484b793329e08b2565f43ca2e4f563090a5620ca893320216d531214fc24ab392127a2fc5194d5041068b95150c45d5f0691b459019c815f43695f28625c428418f22fc578a31764b46315924615a24c4091651c9693f264322589632a65049196d0d8aca3c9511324f53b4a41711474a4b2941176958850ab2b44a49d0ab81da2e485294d4ac89912623c8b5a445c9093b14a54c08b484b112d5045a8a527e349510f222e4c92325426c90840a565c8205292824ac4052122a5e4aa9251162ed490cf10624c5d94124225a9184c8a119a948909725249f9254242c2509454e4c30af1620ab116908a323e4e48497129a1846248715a176489671232748089196258c2ed5d0a35249f9531325f89b27624ca9))
(br 132
(br 94
(br 84
(k 8 26 0x1060fe204578a1051d6115a948812ba4f4a489146c9b93b2668a9232da3042362445189936c408ad13e25c9d9331822ad1f11f48407f2851b26e47c918c12964cc2f247c90815c36942948949215c41ecad22a4189b28c578cb13e5389c94d0db47c908a3266585431492524f49f9432da22c7f1462aea691f24210253832a465d48a95d29265448c8f96d29a1fcaeae208a94640afa25e4f54b36c4a53b1492da50c6ba6629617129a584a717e50ca323c25c6592124652c4091217e9b8458a32ac57a022fa1294848d94513e1e4448ca26c488a112915c1b62b96e246658b89822b44a48708d14f23e9194609f48c9491f10129e6da7627651d151372522951706d9424cc8b84d072454528af13e26c448872e252c8f9230761449b89b982ac84e5292c22442de6da8e30450d172acbb)
(k 9 29 0x7f46c4886b81fcd70ce4489136c36c8d936236418752662344041b694a861e42795d0aa47cc33121563185785ba025388d93315630cc10ab296524a79572b64dcb183aa765648b92f2825cc2993311a30d1509ca8647c8a84f17e2b44f8830db28c3a86109b30c5390111aaf84fcb52961843384312e252619230c628c9991532c26ccf09b2861b613d50ca114315cb898913345c91a521424dc41031a522b43b05526e252a386107247c919252ea524b887923428856494971282448574844fc50c9e8ca4cca58db11a1e56d090a3e22ca489f16a2bc3f8db2ac27e58c4f8284db0c2234b68ad50cb8a52282a59491434849293712148c6596e0ae58c2ac94a6626c6583385d19e234c32460ecb68651a457c50c2b4be9474fccb9a116562436d7f15f63c4cd8516557457d170b70bc5fcab2761391251f28450d232da2bcb8a3612151ca094d0ab36c5ad171432945952311b26c6592213f122c8946684b593d29a53c9b8c322e0db4a45697326e1b6aca865bca59422d622eacac2286b8857cc351c3228d96158c52d411962c29981cada2525b5230761954505b8b8a86a38a32b227c6194f1962369d8618ae4fca083fa3e24299917304bb))
(br 148
(br 109
(k 9 36 0x284b71463985192e19c558d110a454498a70519a22842dc6927c0e2274a696e24c5395108a9c81153f26c2020fe4e8390f61068a8a30a32245393912e5b88529a114a903898618635c1784f2de4491b156184a78a7106404478398feab82c91b0ad9394fc892c248c9089f8b5156224a908128c499511a20fa4185ba0229c28c9f32c4540e61ae4193a2aa8f8a708a4e4a69010c6286ad9522c21fd230a926c1fcab1013444f8932fc2a41fc992e43a81ae25427cb5604c4885204aa9910a18fe14328c8d88f12a5b92d2a20d4c48855c45394d2723121d4d10b926c50c2d53f5842649707548415b27c8924653c9d8490fa25c4a955312534a3883272214479610ea3449091b14eab81fcb5284548908b51322849c87f2ae348cc8811521ae8d9572723445093a1322d44e9391a26585a85b9320ea5184b94e6184e91514e5599a07f27c5845a82249f2e4cd17e16a9c86892a16a6b8a10b725c6584f875132539011749e8a10fa4e42090128a14c1e8b72a44b8490aa11b4848509316a3384e4a92742a433a8628c2a45a8750a94858505924212c3b96914650ca69012ca1083f9211523084e44291528a50c928492d21dc691e46689083f9210ee29ccf9425c89ca82142274909470932148a8a719a4ed510710b61d4a8862282092908856645f44f89094e1f455893202514af897146544669412ca50d710a28d24a824c9183896a2e6bd9431ad4e44f87d142494690a91e4259690ee1243094105728ca885519a0e25c88a0350e22542d3121f4584750a14e44280e25a9150ce3485490a6142a4950c61542d8cd0fa1dc45092184a090128a1e4a894d07f2e45105389d1d4b29410a22d44a8722421211c4b896a1d49c9252a21243f94d1212e45491216e5144a85506219cb687f1725442845b871164228b5174bb)
(k 9 31 0x4f822c7111b27e4ccbf17c1f93b0de4bc5f81f93e658612a625c1232743e86d12e215212dc6b5392a446c5d95a33c1962252133424c13a5b8a70b72fc2accd1268d85588a242a39010cd1564f93b0a29529189519e408409860b732c4d8bb0a908b1524ccd89760a92ecd70999863349f8d707132c2251b2044042d4842ec9f2d41842a501282a696501ae909761dc4b9332a628c484cb06924ca918633c6694d2ca224790289ae242a389f0da1dc4a8ad0961bc2c25da464ec409010bb2425b87112e26c678c32a61212244288b15648ccd23432c27c569122e812a5d91a1ae1c481038976548668ba2b44f93b19e5081268d8515232ed2116a13e518c30a25c80ad4cc8091b1066591f0cb35ca92822845c8c326414227d21196404568991d408527e548ab09621c918490e2274a090115a22c5b8892ec2e8c30a92844f8b50aa89193e2a48d3342e44f8a954c5b4cf13257811291863d332424dc8d0469422e85495626cbb0de1524c88d8ab2e422a6b8b52042ad570508cd234379534fc46c970235232fcb485d1421b49e8b519a54c558b913e1bcaf0bf11a498508cd1d448c9f9330952bc13a578b523e2fcd08c099a2e54330c2ecbe9590fe54c1fc81152af8b0901136284cf13316a5ccad9532e22545688da4635cc48bb0a92242a55f0ba1d4669968b85185593a06710a1a4518c617e29c5194323e2dc8d172618274bf23e91866a2a0b25b95b12e5bcb49212ae29c3a91a19c3193310a2844a9471162e4579121864bc710bf156548b18fe33c2bc930af12a8085493e06946c5496a15655c8d8892be174a88a313a1d45a93932cd1))
(k 9 37 0xa18b709faa66b8cb10e4f4979612ae58cad92d36c5c844a2a33c36cab1864dc9193b22e23ea189b50427e32c9927c28628c4f9532924fc91a829984f91a2ec8d8d10ea0c20929b622c4aae22844e5992922644b8d115a1426191a22e97846c8d28c1764d99e28a8092d2822d411a1328d9b627c13ccd20219a3a85097154451cd107f5751f534099a82a1a2e0c32464c82829f9328f8408c61324b89f90145c5952536c33cbea422ec4691b1363443a93a0ab2762ec8d877116344c319660848c234c317146c30c668ea8b93925a4bca3915146494a89211a25786d85f8544b905451f2026d9672b65eca9a8a5841b6459a21764051719a172a488f26e4689b09c91a5582ed1f4f448c6953427d150cd1ae408918a332c45c9d94d25c5788089193223c5c8a106051714647c99564a194722a344a8a660aaa3e272a391a55c5a97b2ba1a49b95b29232c6895322e14e2ed3309dac245d3d0d124d1b2425485f8db15313907f4fcdb47ca08519861864b88b9960cb45ca1a661230c34849c95327a38925143544a588b0fe2345495e0d112626ca487f2d44e9171061d4569212468d84d89f16e5386599e2761415944888d2aa564a697d16e9193f16112231254a5a22c4e447d2d186558a0a7a23e28c951412a299822e998b7585490a68b095151c2fd2314228c9e85453947cbe9b632c8b8a8a668d8af94315f46ca8a6e2a22dc5192326626d2512327a5d49b85c8b795621c2f8af17e69ccc92312a4dcbd93f13ea18750c34cc4cccf0a932c202a193d45c2ad6124a46d212eca5)))
(br 138
(br 153
(k 7 27 0x2aa4aca992f484568991962ec6b8d22bc5f8a30bb2342ecbd2d6524ba85ec5e95d2ec578cd5f4d88ad058976334bdac20cd58450a361614a46f122156408bd932126264d1051c6587311e9093d564308a31265243791b276344c12a45650110130cb2941)
(br 96
(k 7 24 0xa945cb99470ca306559490891d447d534ac16a9097a2569c8589462644845395110e1743a9652722b24c91717a6582a4cb344478a99022763444796f146204c313d1961749968c5687528c359b116761c28c28d390d661c8b0f221c4a8cb1372f49e92b2d68e9171765e4618b146c2245b87f13e34541)
(br 102
(k 8 25 0x3287524253c9e92d15a584b299922e1465793f1322364ec95a9256426ca109599658420c2d45188328e07f4fd2513f4ac2d56f2c42057913f45cdb0a70d715a51c2d4518a736cb12f21628b85bb022551b0830dc248b507d28cb10b107451c5d1528d9252721ac538950ac1c85191b11c26455a561472c45511b2044fc750752fc56c5189fa5616e6588b11e2fc7f0752de2ac6334416f4fc9b9472766d92b15516a8d8950b52a44694f54416e8d88d0c24fcb188d93657826d5f15e5084c87d0d612e46cb10d12bc26ca30db45c4aca111a6189596113f58c468af1424e455a4294851c518c311646c9d9511365f49094f0e25ac0c49091f08a5aca796e1294ac9dab258895272244bb02d492a424aca39652d25886da2e5245d91b2724ed4b)
(k 9 29 0x24c6188b9b6256928a30a4ab692962584428951162b4b19a314216e6188d4fc162959952da254b1ae62e66597914e53c058a562bd4727e524a28732f2574539612d6ac96315945c3a8a348418626e57c579529094f47428a22c548a32c45f85193e0faa797914e18650a760a94a5390b71210a92c44f8cf29e2bd2919652cb193b2f40db4754b2442b616336cb70fe45c4d885196948bd1224749ca8205fa769b93f14e4b4a795d2a25e4a49392b226ea08234db2ac2345489308d36d4509d25a6584dd175841544197a808aa8a907d30c4945b8ad17e22c619b629c1748b9425e51b058a6e23ca294713a4943c95f25628ea992f17a2bc474a311766452d7918624a5085b8bf16128c554a289f12519e554a319615557d2b26e25626c4598653c20495a8e06f30cbd11e588478732642564dc6194f1cd170bb0a932c618cf16e53c3092625651c5793f54c25628cb110a2b4a991713e33ca115318690a5232a474254bb3466d93710251c428ad24a2bc68cb193b0ba4b4b995f15e254aaa3619546cbf19e32a9091d11e28432d5302052b2425898653d29122a8830eb0826cd712627c4782ea762a44c9372c42dc548935544744fa2e54c099554b14aca786d8af9ae92895a425e52915a52c48a92095a5253ca39522bc36ca30a14ec1c4990bd46c448912a2174b28c34e45146591d17a54c13b30cb128e4744f8ad97a276b986d99645c3f8932a62b5291322bc9ca821962a42d244824ca99562a62c4cb142948949025252b059d3f07253c9b9472b62bca9a522dc3c91727c21ca31220730e2948a48a395b2964dd1b5843c838912252bc93f0a20e65482e8af484cea3a1569c84a53f08924aa89471261962c54b15e4e5410db0a32dcbd3445c44b8579560ba4e4b09760de5185597a16e618ab91e2742ac8113f50452551404b5))))
(br 102
(br 178
(k 7 22 0x16a2be1ae514b716f29c9282b36c0e89b0630ee8b895aae22e9980ee24a2e4696250c5196216c5a87b2ae4cc5385107211c3688b11a4c89a89d037a2ec08af23e2241595131a2e2458a707229a468472842c41f4b75842353912230438895)
(br 144
(br 148
(k 9 22 0x1560bf4cc539961ac2a4891361d420ca78972862723a9b62665d91708f9525a84b84591b0ce2664697626c48ca328422c46c1a91a50c8b8db2a26184cc4913647c3f9170d61d4458b916a30c810c32aa4cd2b02c91629c8b88916a2544086917e4284e84288d0ce284c308b1a443846a5617e9189f06111b144cb09593a5486196e0bf1861ec53961274358611522dca305f9962dc579433123f83a8a913a6d8352518a7092618db16a2bc969126884d4a1923284478a31021169599e048c9991a4f8752ec8d85596e11227c5189736c45c9b123176c48234bb2464ac4d92d2da36c3a8b70fe2248b1962d433c8117450ca38a3a4608e6d8d716f45c36c998b71b6b7906aa98f46c28d3f0fe2464cd470492364b84cc472ac5548dae214f20c3aafe0b546c274cb02136cd70cb27c2aa8d95e1065542387319635c3e8b513e4dac205222e2497622c664999812f2564b48b699628e6d8a7afe2b251c3e88a4bc554a893354c50cd49471b65a45d9a32f24fd7d05786927c4184911a3063a86508315627ca71352e42fe4fada2665dac22662365195f19612e5a8af1766b89f85391746c205431062e49b0a3a4612ea191b51436c48d4f0d746ca386b91b0be1dcbc8832fa544659762c648c4d91750c4d4d10bb14657b122e89f9334ac0db50c27d232dc36c3b94f1a2338a903f88f1066d85491626c619460fe20c9992e1162a4cb0b71462346588712e2ec2a8b513f26c4cca90b535c5551746c19d2b0d4b1)
(k 9 22 0xdb23e48c35c67a9655c1ad3327a2bc6888b0af12e22c99a562444f89e9332ec2ec3443a94926e584b796330c6585c54336c25657aa624aa586185d88f2aa5846097d28655a662564cccf13334691a8e147186458a716a5849299909b2e51b0bb0bb33c2a53313327c13e5e53d1d49289145c1466d846cb923445cc113628436c50cb918228cbb08d17645c4a93d2364a95f2aa4fc5589d3725a4bc8a31166098623eac85b97129651c8b8af2a4344cb05c9562c246925272174518186468b92acd108b9722543e9250a2564508a327c4e4cb1392a46ba661172e4c4a4604195235d1b13652c3d89999627c919711222845c9021161fc4d94b2462665c8a333c50c196a3a3624a519931725cc28ec4a3e3125d8a391f30c32ca3ad20754f4a38a913a5a45589f3046c435d5352c4fd5909104f97d55c55da90d7034bc94712229cab11208913ab48811d41a5251729983892517630c55d472d22e4b095313e5646b86b8b92b299aa205d89f2253d2a655c538912aa2de54a4631235c5389128e54c4f925286584cf2c535))
(br 96
(k 5 17 0x46c998911724e4b886946cd11522dcac89f27a1a29292f0d148c8b8b1)
(br 150
(k 8 33 0x46c2755111b2a22bc449521648f88f8832461ac670fe13348cb114e5fc3d85b90255ccc9690db1843f95f1361ae47c449332e2344a912330ca315e2ac4b8bd82a4810a31562bc61962418418aa28ab8841a3e2663596706d93a568b50cb22412328ca915a5382645188119651c618d12c43445b1122d44e96e2de1524d48f17e2bc459ae1022d49b05b26a47c7546c0b51f4619b64cc4d88515a224bb1610c308da8e6896235cc394f14d4cc5d88d8ea2be9d97113ea884c87f07a164568bb0ea5c44f935255292ba52c0c346d472469589a8e22562dca58a32364ec91a4a07f47cb895d08a55c539612564f4678bb2925449a8754e460c9c94d27a564af92f2d658ca5933292584b892b2769f809b2ec4b87710257c558cb0a91574d51b27e5a448c7f056a6a2ed332c468a522362ac5d9721c517147136584678bb26620491)
(k 9 33 0x47c8d061a8e2a68f89f88f17251d3313928c1555d16e1624e5450a1962b8a6a26a3489aa46264d10b71511452a25b8b514d264b68790f632a634b887966430d5708e6d93327223428c5196e19c2a93f2c48f9470af4e4428ab1721465381f4991242645b0a8aae2dc8f8ea162235330b12d4186468830ce2bc32cb11b626a5587d274d1055c9286328e4acbc94504e8fa5b9632c4239b64cd81014a6a264b186896e16e1f5393020c66b8b50b72ec3cac20224b72345c9331ae5c45dade22c3085b951494345450ce2d4568793021f49a8da24a57c19c689990db2aeb79394d43689916a2e4a108d1962725199915e1f45a97e0339a24e8c682b56f28e2ac3c9b6588a12ae0c69982c4d154435cb50b711e4682d4d11b4544bf0b12ed434a42c44d4b933248c348a1139156584458bb0d22849d1321b47111f17e2e40493446715a06e458b51221a2518b92c4344519252565b89a8b91c4224992044d86593515e28c5b9452ea2144ad1f132112338910e24a816a36c514d715a5885f8af48cbe846aaa1b635c9912a344554d097d1562ec4495f1721dc6db1a948912ea57438a2e059544338c48469325c4cc846aa21a45094d1462c636c558af0b70e65441e8cb35c448a39a226c26571133145344a6aaa14628e688ce15e8b962142344a8a56147264264558a32aaa68db2e21a4509612465a88b9332b5292ea5741a44cc894e4488b90830b128c1e8588fa1a45092b05b91e688cb1225395205a8a29170ee55435c419b64c86d8ea4acb11124945d85d9872e42c4c3858aaea6850c2896e55c3689b11a45caab1a142428c688126ab09394a4284950e25453d)))))
(br 141
(br 96
(k 9 36 0x579562c5212c63446196d1965e85e854c274d117aaa95b28a17a3c8518bb50c22cbf2561124aa3e52cb08538bb0d124c6b89508b09e1e4224bd2726e4bc84a9a2618bf12132d4714752447cb94d41352f51f4ec51d2322e17654cad95714e675d313a67c2c451af25f41a58536222e2f4ad8b1644ae89cb72514c082d6b49955bc578a3584484790588d71469097e4ec09322e908ea689990d12e434549256255354cc13316267c7517e2ecc59994d4bc9430a221cca94525a5f4c18b885b8558bb1ae554618774d4999430fe3a84490e12acc9a937203a91254c658d713a30c5ba6a0ecc28bf08e6e443af260c2c55f08934428a421a29d8b90b152551087028d1f1872da574c0ab663c5bace1bc5a95318729ca397a60d650176588634d4a38d74841c85ea6617a8b8b8a921bc5b89315a4ec688a32a42243a829c51cab0a730c2a56d1961aecc9b9266909611722445692b4d457c79147171544ada8a0755e44897d302514d49991ae4ad2513352422451cb128a47ccc98124a184ad97a0934cd231351628b89aa76594810378be8a712617a5b8b5196a38a1af2664554266aa85eb3668ccf97f5a422ca313f6544cca92962d6a98a9a8e112a1a6a14ea285d9375b4b185e4549622f45f84e996918548932aaa8835c35cb114e156a3912156659830419528b844ac6106624bd20451c999432466a4bc953102514b19831ae544790a94ac48ca59872a69ca4228e5c8be91728e5c5492ca4ed3d02f829cbd2922dcc304492a2e8510de61c174ab4843f8538d249450c55a962d45a4a4a2e2e42425d952186658619a216e5f822c4d4bd4f4a304d5572929094b05d5443f86928648c3e86116a4948713d59424a17a9f976ad81bc5795f2249c9490fe2e4318a90fa51c5a9251a21174846895656cb288f24c186479652b61ac8147447499)
(br 144
(br 88
(k 8 22 0x2e255d555a53328e5e45852d28a9a81753350c4484e9476245b83c98622e51d251472e430d5f14508951d1f2921522e49294954422e9989b08b97e28a6b96348c59c6bada57ca886d87123ede81dc9b5e44ac4e8db11618cc326a4a94515625c4d9b123e624b695f1862a4bd11f27e256aa95f69c30c27ac48e24489f8bf1ae6244389b0c217cbc95f32c36ca30732dd291350cb4949102fd954a463c5f94705d45c5595f26e4b4a2ac20e2919331472f451832ca18a34a4438bf05d1cc175232be1b6295171562c25e8a39234cc7f17d6744a51f147494b506191216a548492461743c9b11964945c9a3332524998a32f245d75)
(k 9 26 0x2de6184b8c30491863d96b14a1741749b0a5136174710c328c5ac4d96e2669197a186558b50c31cc4289d2a217c474a395117157c3f89c94a1c41fda31562d65e83e8934940fe9a85f16a58c42aba2529189f93d0f68b9b609494527224d3f4d45281a44fcbd2ee29c49a6a26c6d9232fe294cb9710bd47c6116a1e44d4918f62144d43fa3a4582e8585294d45594b28a252a888fb1224c918b096e5acaf95d14a2149513508d16e4a95e2fc211b6234aa88b26a2bc4fca70215ac50821d2935c5189185847b36ca38cb1172ac29cb71462488b94a16113d5ac495d425224aa22529a89345c5b85a9435bcaf89d28e5d4268611125ac16a349292d68e8af2a2388b0aba28e8f82d449af229c518b711d09d4a4448711466d8af1352953905091a17e5295112618cbaa6603321caf96b2e622c5552907f14620d630c632c4d5331296744a421cb5584112388b72bc21c578d748c1f49a8b695527a295334e422e919365e85f88b9b61f45389496e5dc45d5f2d657499951129234252af97111aa38a395e1b68f89c94735c5090a5484d55d0ab4cc1125e8a394a28c2353323e548a70692144cd2324a45c9107712514e294508a916a2522acd18a12baa188f91a14a3f89297e12950c529251428b8bca466d84a4db0da29caf86d9528e857571156654c19632d62a4a192916a25c99aa225245c9a8a312e13c9f8af14247c2f86d0c64942e87559cb9))
(k 9 36 0x1165fa2e12c9f88d23e51c518ad0c62dca893a0112b465a6a9987b13628c1843910a1c49e830a2e21c554a19952de1ec9a8a293327651ca1957146654569ae9186b9230722d58713324c35cb72a44d4750919332a4c48ad12a57c8f839096174a38b70da524bd016a5152312654a2e6742d4ad0ea2344286d2a2b885a8498b6a6a664a489d0a96245b8ad2c42e8752e21b442af213545c2f445c1389d2c44688515a54851926162a88951e41853906117a5389a8b728e48c579831461e45e9860692a4b94a44cca502a4b92d51d0b1494ae82a40b21243896a2b4579332c430d3d0c34d42e95f10a4e5290a912ab884a8ea2aa35d4914e5acae84ea2e2942a4bd11711692854a3a4b4ba94b4ac1ae2d49e9872f21ecb88872a44585a9432be2ac3d88b45c5385a89530c5a52515a174349391721d44286d23a2745285a91724a5e8548c25748901869a92a5e448d170f62b4368b9272948a30d61745385491a2864d4bd0b122c2c47914a21417a4d5292a29285ca3a5d4a595d28417e8e93516a3493b34a4fcb695f28e5345197925a12630858c732761dc246b38770ea4ec568a34b42d49707d5e4419622861e58d13b1524484496e1b42548505c4b694d5a4589265c84392d6042d49d0711429c8a1a6a0a9284a74a40e65491f28e24c8b8a126a29c8b04b96a24c53889142614ab9810da13c9c8a517a4d44e91d30c4a428cb118622c538895241428eaea0bc87f2c42b51714e1ec2e85a8619425b8854a45f88d2c2a2808f84a8b25c4a49890d65a8ad2c4428b9654afa522849e8a723a16abc8a511a515512d60754d55d1391290b92d44eaa20c22c53516e5d44d55d0b75145e88d25a929b60a736c91)))
(k 9 26 0x1620f25e89f12f4aca391f0a5ab2a88559062e412e5e8d2296af85195223e5b84592b24c2dd6327e035a66349372d650c51849169224c488716e2543c8a084dd5907e5acb088b26a25caf28e15ea08958ee2fc5649a93e28c1fc970a950c35956998b708b5c44395f18314f5c52303893a174b895f1568b9620915a4bea6a1dc538998fa266419491472a44395615c4d5612be2dc5196322e14e9197a2a217a5494351422e28d332e4bb071146089544a19792d627c24c5397220c4595750450cbd0a72a4b78bf0752dc9a8d72c64fc810458ab152254b087517245ca89762f49f8a309324622c4a8bd0ae4d4b0a9650c478814742bc17a4783a8a713a664588bb2ac5757d2a61564085eb562e53304796f25e2e5336ec45c550711168f856423c6327e4f41d5572fa5742a85dac21166b9531029987928e2e48eb1608b17aaa96129e5149b94727e2049e87923a6245c9532f221d6b0af0aa2e5710bd2a62e4558a48b92045084b89d15e2549c9531723a85d86345c204a30ab0e6688958ab475430ab1462562ac564bb0b522c3c96126a5891d1435e4688a18710812ac9791d11d3444e8ea1025c9495441163a8511a2524959830d22045c96e12627450cb112b1764b85d94654d5f30c27e5645e96230cab9611562c61aeb789f26e53c618ab51c5185da3a13a2ad01081091256588ab27220c4f95714b40553040a822f5331331168b89b91d17a9182ac2754b5640a92c448a661645399b2fe409713122965d85e8bb48c54c7926e5145c4aa8ab1a24cc54aa20794cd470aa93333627c5e9711862acb128eb4855a721565851d4d4cb))))))
(br 128
(br 139
(br 113
(k 6 23 0x127292505752de514b99813264f4b495d2ae2ec9f8126c38852aa1f43d9572a4b785497a65865a6613e2844e8ce1364597b2c62fca695b)
(br 111
(br 101
(k 9 29 0x2942cc2cd3d09d2ac24d212a4275590458f26789f0499521dc4589e24248855912242274bb0ab1224382ac810770be2ac4b88f13e4688718e4549e8d613a14b2743b88f2ca4ac8c9662acc3059caca925e463a6a1021061ac4390927e49cb4a8611a9988904e89b13e20c498bb12ebe93515234849af20f21182f96610228a52454ad1351748b25649c9984eac2164348852a64ecc09792d24248c96d13e454ae95527a234a689114a3a84392726614919e4095914a2b29a83395321c61a9610e9589f0892ec9e85d50411a5489a94a2b46197e0598c357d29316574939731b72a4449690de2c252893aa60a94d56b0a9a56d0895aea0afa8615d2927a5d55922a13a4ac9fa3212962c48a42135514b496f2a630eac9614ec4d49485494526a4f49d13f5d4448a988d14a1dcb38bb2ba4849dab2535332c456427e395434a49d894a66149204c38a91241cc891336742964cc8114a1dc9d8a956c504b314b2422944cce559c2c4c4aaa0e521d2b03b9629e84cd412444a4be8f2454b5)
(k 9 33 0xa59564f44a4753065d48c8890b30872043d86b35660d410f29589f0ab2440a92952b1225d85d8ab234174990731561fcb10b32bc498599292d25544c88f1364849e96a0e624c3d85f2e623c5586d1ca20d592760a9a7a4c8959352662344091528422d412c25149083aa521161fcab0750cc2644110e1021a46b081564284af0338a11cc4cc831164f44c87f11e56ca589b15706b132bd88b34e59c2b2409291e41383889623c2ad1f11c2fa2348a9024d44a9192d29585995e21c9d06b14a5d8205352921142887523e2948a9090d221c4c84bc2648310e1fc5d88b04e1543ba8223c8f88f8721e4504a509d2844683ca6a23814b5f43b88d11e4088b07615450c4e88b564205a1135284b490911d2912906cad07309b5ec930c70952945d92126a154ac8ba0ee5f85092915a5fc5794309d2ac1e49327a1f45289712918e2948f10e2523b91f12948429452d7d2ba1f48aa561324d8bf141254b496a2b61661664e9790b51e5432a65a45f8338ee2bc5d88b08f14515cb294d2824cc1c9354ec2fc9b0a526651457a5623e2544592b252274991292b24ec9598f1568c9626189a8ba89b0ba4098625cb49192ba1629086d10a2c24a8a550c3296f0ee4fc979270bb47c4ec45aa62a6b989f05da3e3985698e4dc2c48915e01ac672ea4f46386d25e254c350c2c51f14a5ccb595b13624c9b8892ac1ac830b3244cf))
(br 101
(br 70
(k 7 34 0x1334c49d99934a594a7923256474a496f2964d44cc411b64bc9e8b128a264a90e527415272a7e0731321b84928a428728bd1b42d83945b6041ca9a9231b652ca48b123a4bc910979ca9382945f9ca90854a8612650c97127454b08ac98910a3945e8cf12e2b44fc890249ca59d291271ca4745e87929a2b49491627cbb)
(br 114
(k 8 24 0x4f4a98b095d32a9993122a49ca928a484ac82f4adab25151917318c49d2b1192b652d4116913a2248a97913218c909452b25053b02f2408690aa2b4a92b20d68c87525299989133534bf94f1b618c95a6a15f1f49b09109926cb59330aa1c4c989d2ce5349a87308f0812d4a50b525c4285a8fa4ccc9ac2574989892a6464a69350e62444283713a5485a9330da1e44894d2ce2145e8a524e31c4b95a0a52b44b8cf3665643287328223c9a90616a6085297612726423c998db2be20c9f9522b44e85e9762484e8971894bd3b0bd1d543)
(br 132
(k 9 29 0x732664c84492e18e3193f2043789317e48c24ca90aa29c4f89b008e35a4e2ca9f8591cc1cca912e2fa6385494310a4ecbda9a18eb884bace16a2a48b12748c9094a24e67438863a9a6885f4c72ec0e618c4d932a2822c8117e294ad0a50c61c42b4a198e6b49d89324626c5d8be8470da2fc918d71164c8db27452c3c93d14e09e5496a2fc52c54a42286514c9b42296d485aace27a248ad13322c2a53f14331c8112127aa994d01e4a90b5484972d2152638548c713a52c070a94fc2e863116498998972d25bcab87118e21c689891bc24c9b05356126645a460c71554cc989521e43e9452ca1142494d1a21ac2a4890aa214288a71862cc2e9b60932a4bb4a415a9493f1664f4a092f37e0c992928a2b44d9571c4a5899276a18cf14e1dc498b30c6154b511648c2b4bb56414a2ec6da825ac9193b2ca2a431d4d46449c239711526089081c9430c222c4b8a195a36ca689b31c2044d9592525845585914e5a8939a214311c99119176609670979614cc59c9989f50c9d899aa611236c730db22c36c1824b8894843694e2da9180f69789f15623c3989e938938592fc5f4bb2a4bd0a08ad1666392929e54c4386329a13d504448c11222b4a696537ea193b24622cb389929646475)
(k 9 30 0x7908f2a4938549121523041bc892b636c9f82fa5496b02eafa49d4348456a3a5c4b287909986717ca50a522c564224a91265245695b4d452c9e8ea1829598e11e0754d4ac98e4fcb89655bc2a42ac26622d2129e4ac6098e2b57d0a24fcb29712b21e55d054815b125645da6a5c4b1013e2ec3586119ebe8b327e29c4d88b14a48cbd4843c8ac9621d55305491228624eba93315aa48baa7e2143c845aca5c4ac8549261529a8752049f94f31a2ec9e8a72ea5b4aa9b935254c2a658ab25a4be8b50f226a5289b112908751215249d0b50ab525410b1152594b489aa8626aaca8a09d0fa2fcdf86f2a456852c9396f06a54c1e4854846d8a1a6656c9590228654c4296d1442d4569161262e89fa3a27e6882aa4ea42344a28b55a4c08308a92f43aa522641bc4bcb697b17e49c358be89b1742f4db31c3c8b59621223042f4a91272c449c7923c2b45d8892d22c45aae20c74745d8b0aca3282ecb156447448d275042f4608791d404e47849c8f3049f91d2b24c8548bb2da49d451591272d66095606d85a5895909631c305952751504289113e574308ab1825ac4e9450a1a6a5485d5531222a4bf8771566249794f28a5889a9334ec23d23135156b8927484b285fa82474948990ea8c94d))))
(br 96
(k 9 30 0x4749894923249ca282c41dc7327a474498af11d31c93a424ac8a845aa65c449d6512123211e9a97a22aa2890a7e26a22c8f95b2564c4aa9712ca4f4bf97531213a93822d612a4a18af48c4848c93d424b30e55342546513520c348af0fa1fc548a1a461bc4d4911432245689706f22c54d331615bcb114224cbe87b11514e558454b12ba2baa1a6e28aa690915f06bab22f66252126a9b8b095615d4853d06721c4d4afa962cc2129ba7e2a658854a2a39448d270e54ac565572f43329a89aaae524ac86312e24c4891524e4ac9d2ec2a4465331622f48e97b2be2669387f0ab2465ed2b1ca4c86396f0c72c2ac88e8f254c50d690b148c1544a9372a61121c85d14211c9193b2f42ac9e87716629c4e88b27624c58a9215607b50d352ae4ec2e92f464564176a192f12e47c458fe55c8c96f2e2ba844a2a53448c8c88c95729622c3a9434cc9d8a14242762ea8a2460ba4543ca664ec459320bb08923c54cd71162b2b08a9a5e2969d9230f24242f5190bb1dd2128a5347118f4acc3)
(k 9 36 0xb6a12534c697528a35c488bf52c539572320af0a1a12bd98655cb79451ae29d3310660c4245092611ab591e2c436cb5847a3213a6396608495e284a289923c488d719e2c45e8e214b31c6b8832d62cc2d8732e655c9b09891e55826652d092d626c30a865a852cc7029452cb51325ec4e91e618b150cb795715e235630c754c5ec6383f96336d150b517a5d48c8d119e4dca994356c25d3b1330c750c538af10e35c5591514a4c44cc99109344a9899a762525a8b12a431c31d332862846b8ab27611e5a8cf2144a46782d44a49b106285092f53f0c34ac18ea191f2564ecad8772de18ca288313a2aca98b510a33c499ca15e1764d88512222c31d632e64fc3f833ce50db31c8309b48c0bd2ece511e4dc8e92f28a5486393a0a191e47ce513e2c4919374cc11f2f44596114e2a426c9510e514418c713a5da121064cd1510911d31c630a19ca4985e88f98e4acb30812d416654855a3255caf8b11024d44e8c71b6394bf1232ae4a450cbb2622864686d13a2d4979452de4ec6d92b08e9411fc5794d252524988a71664dc959670af50c50cbb2765748ca66102508509162864d8b126a6195a1431ca568bf05e8a54ac9798e22d27)))))
(br 143
(br 111
(k 8 29 0x4d44bd29242958b5176166a58638f22524595912628c468b12761624e93528e554529392a24844ad5329e5ac23d6f07350c570d0a42518a69212a6c582cc414bc02b4ac47b16b384ec8f52c4d44d4909423684bc9596259575129286418484b11394d49589c9429989d8b5a6a4ac559192124e55d1390812564d5290ba59cba89516a29a5295915952cc598e6184389516a204978931462c4ac9652764489a92213b0ba4b4979431021664e89596a1b454d5d0fe619471264cc538a31ca2a49f93229a166559831322ecbf)
(br 151
(k 9 27 0xd114635c678bf14e5145889726a5bc5683049a98e13a5285e96a09d31c4ba2a534455450c71e44853911d2b4c3055a425443487923220cc315a22a5e98e2c417aac89d1a2254a59152ea544ad9825148e94d4cc28d290a9a4231c4557b2b64a46d8a32965988d054d2131c9496f11536cb70c12640c1484c31b61c46886311a50c95a760ad4ac468b114e2649d84692e5349a96f286166999520db0714ccba8851826395b0db474568b11322d49c94d28296847823d6725a9994a1525e88c95a1d42d81cc8f1fc1a2484a68ab4cc548f617a5b9290a51562b45b97b50c4398e272b188d10a1525986da76266a585b9321864b8a59291325ac545532765ec5b8d11525a85e859a662a4c14241b61ec4989d16e54859919304a193525691851aa648c14cc72be6d97308d252599431412662545694f13a2dc3f8465ecad863a9616e4185b09617c5388712e10625d2b12608f2cca593318e6889196a08f18e5bcb330436d8b0a74ece5)
(br 156
(k 8 23 0x9b8b7829a51a6e684bd8a1a825946da468492d24e4cc23c9b9ca1763954515d30c2652b0c1484a382ec4cd995bcbf8479ca11e6d8ad0e513a5292b4d40e5504849b6050a8211c3c89d28c428d10fe2a4a6a6626a938ae9270a34844294d2ac2dcb30ad186b18619821ca2dc988cf2c62ac6195f2b248493a5652c52d4728a63851a9e728d10f2504394891324fc9695b2965ec6b8a114b1325489f1261dc598a336caf94511e2b44b8d11ca8489d96a13255872a4233c2b66d8d116652c968e531c17a908550fe2c64492d11a344c312149d29)
(k 9 38 0x28672a9e618bd2624b44689f0e61fc5891e57c4587294e2145f8d136ca89631294ac344b32b21caa082f4a08bf2a2464b196b394908d110223c9b89d2b222422472872942214a08a91a222cc72dc29a62535282ad8a6a961865a92728e4741764a4514a313a5ac408d13953b0c324e5582ba30cb195931e5ec4f8754849588f07931c309651a24fc5a94d306a197f1351caa28a9a8e4c42c52d29649c8e98214d17a5bd3515260cb3861a4225ca58728ad1ae3445f9b62ac5a88c97621428c729125a49d856a4e5648ea66095a322949f8e52622a4c7146514ac8db0bd484618b15d414b36ce5264302505532622869498934a66417e23ce51b69689f9022869b89d16a5d4ac899a9630d230db1451cc1b6a092915224cc39232c621c4a5590f21945f8b32ec574c31a225c7285298e244ad8638918548a10e2215292c649cb72a225c46852812e249765e85d96648c5aa761232ccd114107b17a9498614131c9d95aa1828c6ba86a58618e51d428c394619b6166688549ae2148112d12d2465d94b2c6544909272625157504a54d2769f8bf2ea33c4b9632962b4728c32641b6a193b2461b652ca31ca2d44b8ab13249c8f0970bb32e614af9892f62ccb8965156344a59532425b4ba97a49c4e8c728a6089b8c12fa5144c8b52a64ecbd927296a38a093f28636c91a6684915))))
(br 166
(k 8 29 0x152a5811925e5f8b318212d36d4314330ca7ade12caf0bd32c54ca30b79432c66d95323454d4923c36d3f17b1822846789f15a2dccb9590922f44fc3f8e623c5ec429815d44d9462dca39813064bc5083d15a1d45297510a27c5495e50cb79891269b8ba9525ea864c450851a72122a08510ba1c43d88516e15c5f9894dc2dc6902a5371065194a36c598cb15a5d836ca30bd96e2ccaa94f2621b6c494363454d6d0db21428c5495b34436c2d8c317e1e84ca5a0a11246188f2b42f4478ad32d2909b92916d54c9f92d26254a663950926a9191d)
(br 145
(br 142
(k 7 26 0x2861210d260ac25e4469191152a44d8b71b629229226a8a9275245ad5919324c42a422a43492b0bd15916b2f5211862422e92b2865d98216a4d88ab0236c8ca6e0a4a2aaba7e0c1485330b382b946609412b22344d93f2564c828cb727e4086095a127304bc89911a26c5b9431b64d48c8bb32c2f25644da5e264174cb19426226eac93d2c22945a8cb10233c4da424acbc9191b6ba8182b088145460d272564fc328db176968e3)
(br 114
(k 7 16 0x2422324ac7354cb30c12fc4dc8b1532dc16a51875122254609a2146166ab8a0a6e26c95a2a08f2662d4689669784d45f9664e89792617a50cbb05195350c5f9152b624c9589d25e328ab92f2042c4548bb15a4e4998b52829484dc5052f2528c88113a484db)
(br 132
(br 148
(k 8 27 0x5b9526d8519464ec3a895142a1823cdb2dc5d889102174bd031aab9b6754a90da4cc93854b122cd53046976ca859a426142a45d88d11eaa84aa5a08d05a5b88f0ea22c5986d2964844093a21428c4fc5193327652c4786b32e624939374e49095512626c5d97e1466789089b96e6182f4234a92dcd10af17e5684e4116b68a315a2fcb394b584c493116549c2fc90aaa05a2652d1210ae52c969651465d9523443a9960a32f41acb314e2dc49c5b9ae2c26785b97e1a249d5509924c1325e8cb26c52cc30aaa965643997b27630c458b7166214215a130a4cce289b15e9086595a2ecb502fcb724e9d93728e504998ad15e5b57d)
(k 9 37 0x52ca189b0cb05b57519e4fcbd2ba454a31a230c4fcb70a906b9a5296518ad2ceba9632da9793b07a51c52d3f2f4c482f4a31660e4b384314e30c49a82282aa843aba2828a91925ab085089387f2d5330b08fe36d6f09f21414a19ccb13e1965f8b30d61d4498cf1a24881525e88313e344504b728c4d85f9b624c618e6408a194b3045844d8770e2214204a71661243285497e2b49c8c122c2a424ea08a9204349330ea304570a308aac2214568b31164095b196194be89b2325bc50d4b1b54cc6dab22bc17e33cb30b332c2bcd10b717434875051a8609d9465a99619e598b08af26c448a70cb2dcbd1572866d832d211662b4618b5ace4b4989472965ec9d9552725046b8db1a299828ebe832c518b75f4a18af2ba9093122a26c569392ca5e89f0ae1b6448871262cc42955276624a90bd05e95e1312bc352aa1314bcbf2761dca99b632c17eb2a4e05ea7252c4287310e55c599b65c4b588311626cd38711122dc538ad24e1d54112720452cb50b38fe2fc658c116e618185674cc50c2fd2753d6f23c13323c2a97d1365bcac8c31660da989212f44291a05757b1ed573164ecad9a532e1522bc4289f26c6896f26616e9398927e1592f49396f27e624979334648a8aea721462aeba95d10e62c9d95b12a146a185e95a24497a822342dd5514124d370731662ea26ea193f22a49c9d9332da5f42a47b2aa4b56112626c4ec8916a2843c8910a1982b289b9431664fc2497d17e33ca30bd26e49cc193b0f69c89b91a19e388b2b121124281225197a4fc5794f26652c428bf2fa5bc388571b61a54115a32cbb06d8fe1322fc2de4c9b618c5d8691425b859a4e0a4afa4ca3226c09f0b24c8631422ecaf2342fc810da254689210ea2a49d))
(k 9 37 0x12a438a49754dca58318b318b52c4f89516e1442287f23c1144d5374fc2543ea4e4cc14e479ad1162549f927266c184596a09d94626aa588b0a92325744d55932c28d3913e116bd91e5cc5d85d9ae23295810e65946a1823ca3176b885da7e0fa2324d4a711e5d4b88a10d21526b8892862326192f2729b81fc448e650c6b93512a20c4796e0448448d2be895142478bb17d4dc5b94f1a22d49ca4e0f61625186b24e22c2dd7f1764fcb89665e81f40d2a485bab2399d50da2d4bd0ae32cc48aca762e8478458c328627e49cb30bd52c1ac5b1612869da6a04a54d490f64ac1194d4a34dc654932e23a8ab8c11371621372dc2a42d6bd9272f49997624e598b0a3217a618bf3041869bade26c2dc4c96a182bc89389594b3052f17d5b47310a1375c46d8bd9ae4cc938ca2b46589e8659492f44f53b25a2769b8c316526c5685ea5e1964653316e36c8f11911e2a49ba7235a594be8a92c249d89099830c59a66479552766093d2721464d89c976176958958ca36c9fab28a85e82dcbd2ec4785999626ec492f2321d46da8208cafa0835fc4387f15ca382d2ea5252137260c52c53cbb372664ba89aaf24542ec515c42ba908c60bb53c169490fe2554327e29e50cb58951662443f9671154fdad3041769089b05a4643c8b3196618d114322a5a8519322b497962065a3226497ab22b43fa661354ec4c8ea2764cd39026a574bb2921fc9f99f2a4a38b526628c619624552d0b0a769384cb2a176a093a16e23c4ac518162a594626a5997113e08f4d43784513e21c498bf16e144599164ad211154fc0d65e88729656c5b89f49c548398bd2565d85d88b08f2565e93910630c65304428a495a1373049900f65e93930459a421444c89f1262b45bc8a88527a52c9c983564ad8a91b62425da6626a96858a8216a4e95e16126eab9392345285b85b97a2a4588ad1264ac458c320471929))))
(br 97
(k 0 0 0x0)
(br 132
(k 9 36 0x2d6266204478c72cc9f8c1149594688e52ba1be50c608b725e1dc47aa62864a55b1410a1a5e2ec2ea584ab8632be638df27e2ec0a3205612d255caa95f1324e84ecb321c4ccbf5054913d56c5056b0bf5747280612a4689514ec728c74bc458bb33255caa9912625d4a0aa614a0aa678df0f256c348e50ba2246095f1492a468a9613b14152d5327a2a472b12484060ac24f53b2d6464b193f62cce89eab65e47312e224a88e51492e640963153454ce8a0ad64649093d4bc9c8a9a622fa418978a4a824e49093d33a4c48c94a15333c2a9312424e45d8e512e27c6096625e0e64797312e2fc458b313e57c8c860a7a2ec72840a824c5331611614bc27a97a664e4b596563c3169e87f13e3045696d2725d4c793f2622825596512c12e154bb96b1522b4d08c113e5bd8b2f26749898e151276979311330fe2eca8a823949095350cbd0e5097a8223d4927a4fc6889f0a996a3953b17e2ec9096e1ab37e4c4c892d28257cc58bb1a32425a4a099f32222cc5931176a996e2caa58a9aaa102be8a9ab6143205330a910a2b49895b1323445b97e3952932c282a49573565ac9d915152554a59211a24a4608e551c2a652cc49413064b4c38952b69497d2ca0ea9782669796d27a5bc4f9792bebe965524728a5a7e574a3a9e01cd4112e2acbd13a27ccb17e4e45d8b70ea234132554558b713e684be9331332da684b4a42659394a4378af0b3304265472ba6ba4e27237d371265c4ac8db)
(br 147
(br 138
(k 7 26 0x26e5e84ac9992f2deaba3a2745594111e1625241745549d93f11aa5aa6296a385fd472922a47291e2a62585f9472924bcbaa661945251d02f51d4cc8c94910e2dcc714f13131d2b0b10b14eca486918ea287293a65851c9093d2b64dca795f5f4a487515e2cc9f89d2645885e8722a4d393317625e518a095a664b48c72be1a4a4a961491a49b8952b61e456899474378a385e8b14ccc111a2045bac20c7504df)
(k 9 38 0x544a396b302a193532c9b99130631215653d4927e1e43492952cb497509989b0de1f52f14228ce309c98930453cdf2fe2dc52c558772fe2045b9351362fca78c72f426a55c5b9432ed530b31163045b93b2d617422cbd07f12e4eca288b3941f4550da2523c88509ca6a294910c11022143c93511451c9988113650c5d93b10a2743c8b757409117a638fa5ac5b93b14a0fa5d9521394d45e852a9650c52cc134422c6891a2664d4b48b4b1250c4f93b2c42c4529391124f4988a93124a45309487f32a5d44d97a2dcae8529ca3446114726a5cc55d432666f8978a484081492eb088710a274b487927a26c4f4891a22c4a2a5225eb593914a5a99609d4d4c482c469072144ba93925e25ca18a30f627c8f16a2dca29ae1824d44ecdf2724c53706882a4ab4ccb994f0d498e448c490233c2253b32c625992de2965d8d71334dcbc8638aa952a185d8c71e428ea197d52453c9988b1429486596e18e2dc558951421e44f8a91362fc678d72e628c9b93b0892f4b515e8e8519390bd4bc459c6908659291494bcbc9692aeb289a949286a08ce91d03454914253d1d17d15e5ccb48b327e33c42a86574c725a4c41668eb160b5266ba95a0892a2a1a8216a58865a761829b8e313a5142665ad7d1caa99351be4e52b13217a1ca525430721b4b596d2ae2445e9392ea1caa095d26453c8b3221ca5f84a4e51e42989f32c5d8af14619657ca992931c2b4b598516e5745f89918e6f84598228a9f91d0bd1565952b0519964384cc6fa825944787511a264608bd25233c950a19be5886fa7617f57459a422ba504979c635d19))
(k 9 35 0xbd30454ccb13229e948df4ac518518599430d66586591e252568659394bc32d2b30a634b489908f18e4dc5789513a27c558c12922655d2a226a1cd590ab514ba8514cb30a6549c9612ea5b4ae8a32ce544ad96b1221d44f8af25e6f8548a52a242a6625657453cab2ea28d890659291664bc31d391be958a359425e2722a4ad2c22ccb78a316e9a899a7e5444c84bd6d0f25a45bab22b2408a8a6e5d4c48409355944bd29135514db031c41a9e9792b13614a29c4bc42a5222c584428a51842dc7132c4a831c5188b36ca11450cb2253b0f22446f8514999962f4448912d42446f9661960e65b9a20db28cb112b0bd4a4cf1190fe20c6585ea6637c9f87510a5bc9e9452766081ac62c9c9430c2344608b11665dd9333e37ca3a66604b78971369a84eccb2fa51cab9292ea2529c8df2fc37c51a6e9086592b1434bd31032d3546426a10a5492b32c6fa66102244db26e3445a85ba762c52d016255a5636c4e95f2a21fc4d95d2c223d5910231c5f85993717318e14e5588f0912cc2aca34bcbd2f23451505ea5e33c688bf2d231c4d9312be3049da9625622a0ee1f51917e5854f12b37c4dcb5aca28a455872f226a2755d1292d44ad3f2965d8484a98a71554ec5a93126a37c689494bcb488b1362ec1b6979731354c4a3aae232ad86d9565745892d28a19653d290bb1b6514639472525e4ae8d129e1dc5f89b4fc132658c116a344b312f52d711322ac638712de1f4578db17a25e4797f29e59c2952b12b5144acb72a68c93d0a52544ad3514325e9b89599e1be948bf1a24ecaa94b2624b45a8b117628541))))))))
(br 132
(br 141
(br 113
(br 99
(k 8 26 0x2925f854a6226c3f94a234c897d2da514928c312628e288b717113b1c40a29cabe514a4823d3b5842e52536c204508b91d421c5c4a32b426c3a86da76644a89a724a2e82fc548871ec6587f15e26c1fcb51422b4294a31e42bea385fa9255c9998f1a124e234a3a3e5e44ec57cb996917230cae89316a2dd43136928af0fe56c4c5510bf5145144e4bf262554a48931365b45b8af0fe56ca8aceba85b86d9522e45a89b0de1fc5793f0f232c498ad18c0ea5e5312e22e41c426c91594568b88a95ec595611962ea4485d09c95a15a5488d2d2a885d84496e5aa9a13b11a3d8a314723c5089b27e1fc5796d0632dd2118f34211aa385faaa2425b8aaafa27e98843a9a11a2a4aaa8a17e5a85b88316a2fc9d88712725c4e47b11624c5c8cb0bb28c5c49fa621463a8af36c57c6da4a9484a40dabc8725149b97e184b286716a1d44e88914225c5949091e26c498c30908ba24c871964fd17)
(br 58
(k 5 14 0x8d0be19c438519726d8a703f93f2de554db2945789503926c6585095a5d97b)
(k 9 32 0x11e3e8af2443286932a114be88106d15ea38a71960af21cad0ba15a3784c8b22c62a85696e5f89b12615a61836c1f4911321323b8932a4318610ba1546acb7136214448592d230d550489212a44594731a1ac4985913a468bc8af14e26c4288b24a5244e8b718610e2c94a28e204a289093a4a85692e2a22b62bc4c4a884c94b3224fc911fc2f69396e1164c4190b71322b4a9054922398548aa5f8244990aa18c5489710a1f4448822a20f24e45288512e23c4d9634c41525f8499b620452922584cb09115a30c9516912222e65a425a85b89524226c4386728409911e988b724e0822048d0a21ac2c91f1314844eca38e215e2655b2fc4982b49922c36c8501dcbf4c4a51362246189d0bf4942ae57c8b8854c4b692723e4cca38145594a915a5f9472a29c8590baa6221453af2072c885d0d61e432d2124a2244e89b244a48971422548304084a94a4fc53a761fc2e86f1261642a4ad0a92dc2a441a9a2246d8a113a21c5794603d92220c5289915e2962a49395a0d69297e0ae9525fa3e2844b9720e20db534a311649c9c81dd3b08728c4a88b294245472de15232c9989528a484a396d1b61a4a194d4fc47c338952144ec9708711a254488a512e3f8244a92da2545194e1164d8af1271bc13c1c48b152254ad08d14a5b85694531a25c4d86f2d24842e88d07b244630590d650cad8ad0f609536d1f27457ca692325219c5193f1362b4658410952dc1ed3b2d40f6292569432fca69452664a44492113a2151708f852a8621c578e2524aa8528c22dc5a856a626184e8514a30452a49f89d36c5f8af12e26c2fc8d29211a1bc36c7b244544a50912b4b907b11a13932a234a2aa2574c69490a9184db0a948450c7115e26c23e3d93a1526583d88d16e30d3114414d2dc4188b12a214b29b62444c4618671525141447f246254908f62949d8ad13127650caa91a16e48cbe93a286ad917284bb)))
(br 148
(br 104
(k 8 29 0x2e48f15645cb8983296254278559522d49f8a9a3e0ea31c7f07522c5e8850a919a6d8499531dc1bc1fcab20c1873349b0fe22caa8bd16a2a56713919a618558c70b220d5b1391521d4cb0658951a45ea2a0fe2a4bf01d46191a2844a8b51962a45f99a5389e83daaa50c2ad1f1b614e428a11522d431c8f2742b657c4499a2dc3351f0931142345d17232c4948122a29c2fca90fe0b25a94635e59c16e1365e9122844ea8617c458a710a14312a3a9862be6d830c44836ae2254978bd1d4458ab10649c5485e96e4c48f17e28caf)
(br 84
(k 9 29 0x1c423e6d89b17e56c9984695a5349889331c8a8408fe29c32c43a7e14331cbb0bf18e4fc5789b14e56c2055329a164b38ad176a39390235531b66387b22a2bc5a85197629c4d96715a5081465b8b519a235610de0de2d4ad95323e4bc568e221c4d84e9561b62293929a2ecd703516a2246588d204d715e1ec63840926714a296510e1b61c4ab13f0e235c4a87711e4c4205152b647c5086d9121ec6708326c4fc85042164a69390d72ec510811ae4fca58af16a334428979961ae32cad29a08d554a68892a6644d09810b29e8639231ae5da2e0bf36c6b82dc2dc7d27625c20ccb36cb38398c21e42f8aa8b24e84590e1565189b04fc9d27a5f99112e64cb39310ce8b82dc8329c2ac930aa94532cad07113629caf1391265a8204d715a27a8b947272164cd26409d19647c5a8e27645c8544d75b4509a13025e4c484ea8a59c6253d08324ce288d2041966b96d11e1552049328eb0827a5b8bf15e1ec438cd1725c44d8935841e94e1642dcbb05785f10e4fc4092314e176518db1365f8cb2152109c88324c36cbf3165fc2fc9c93a59cad86f93616327249996126988554cb454242204bf23e538978a193d15547c8a89519a6d9390da25c9982dc811325a8870992ac2288d29a1964d9ae1023345b4a293929a3353f18e2344387b23e284ad0aa89d14e2da46a464f4ad9531424e45b8909ae2866386b9360fe31c2dd3947c2dc310d72725586d86d906498a196d4cc254539332be49ca191f0c22843b88313624c5b8d71cc2421c48f8b71262acdb13635c5696a09b50cbe8bf2aa31c3c9965d8d20b754c1ec519762ac35c5386d28a27ea68419322ac6597b1726d89c86d93f284b185baa62a23388f0826c4b88992622a26b8ad47c2a698a4613d04215a8f94e0f45a94318e19c5590228a2665d89915a8b815a4ed1f0f24f4a12fa1044081ea9a4480429fa7a9085d8d72a654456945454bd)
(br 92
(k 7 27 0x83176908813626742ed6115e6d94529a1262ec450891b636857a7229c47c510bb102b382865d8eac285d85da3e514ab8774fc5685d85a9861dd170812342ed25051a864d89eab62e25f8368234bb484438909261365b95b0bb2422049e91f3341124d84d8ea1dc8f93317426c90b0a09347d2f0810f655c419461460630e20e43d8ea2ed431392dc939b60da36c4e97e6385a9171465845689b0db1466193216e0a7184518992bc2a8ab14247cbd)
(br 80
(k 9 32 0x18e37c9f813663863a7e5b87b2962144c8df50c37c810af8c726cad0568df31c4c99a176458be8811264c4b19471be3b824e63a86aa84997d2aa1bc26d2345c2ec2f52710e65c498c318e6d808cbb11a51cbf8af31e52cb38cd09e1c44e89322e2643d84d95a2d46f8be07b27e5bc6185bb0a554578852ec6f8cd29c30c50cdb0fe26c408932964bc6686714345c51d210ee1864a8df16a22c31c4d97a15e418ab23c17428c20c9c96e518970e62769f9252ecbd13a2044988711630c389550f61b62045f0db10630c2f88b10249ca389e13930c3d91e2144c8df0224bd1326daf60bb164cd0c717617a5b86d0e2274428df13219a9c8c30f6558a983a9b620ca70bd19c28e514af8a9ada644bdb126a44085d8ea0ba5bc3a86d13a5ec6f8a37146684090a0bb2dc3f88d1121d4b493d58caa8b54843349f9672b51f01b43e89515e5a83d13a29c2786111e5b8c315a26c2e88311a1d455847cdb13d2ce4fc339432fa1069094b0be0fa4487b0a20aa3a83d93a454b71432e6274a59150f6938d09562425783fa2e26c4584a91a2b4999760b736c6189b25e2d43688b13219c479460bb36c9099a0b70fe29cdb09621c4583f97a23c448c322a2b48b88311a1d45589b204d7)
(k 8 30 0x36c4f48f93f24a2fc2d42dcb299a2bc8f89350c979450cd51cdb5c4990b51145552114731c2644184c9ae3494d0ba17112a5545393237c638ea1120993357129a17434921184515a10b511216a9085d24e605910a993222c4194514651c4989b2b613a578754e40ea0d2674710929092508a1849c96529a49cc085d2ec4540872d4db27e4e8a7136b0830c9d05946390220c716c418e484b38752b64089229c578bb19a2149c94d24a175510538a188323e6d9323c84d892899121334832ce2425d8668ea112478a8a7229c6b89517e22cb091a24e2dc3f93f28698826c928af1845a93d2c223e98917146484bd0610af50c9389716e1c44e8df11228c102a198e18e2aa40aa218e9285b51714631c8b0c72862fc4993147cad)))))
(br 64
(k 8 25 0x1122442ac22a6198e1cc488a39b61b630d431322864b831d1f4cc1272ac912d4454609ae16a5f850c5f933106305472a4bd09118e4e82dcbd172344908df13254c6693623e2ca244bd28c6585e8d713630cae8d12625549098919691826d7d14225c618c727a1ac4189d09b35c44a2e05f8a94ed1f27a18ca88a50feb186b92336c24622c4487b2a5470a32dc1fcab0a92d425e999961464d836ca91321242e8c112e57c3aa2e0a92464657128e5697a06a2c25191a274aa8911be53893)
(br 94
(br 93
(k 9 28 0x52c9e8c16248c9332c250d3b18e5249f89993d0cedc9a11b621c29d230c14c44cc8308910e548304951b61429e9690a931c14489296308918af26c304549961ae50c36ca914226c9fa2e0c2296288c49420e479167095276a18cb06f20c145231360cb48c3924425428eb3a4649c312b3a2e28ec1848aea1829e8609420831fc9186f2a65b86b9b62c64e4a19252620fe6dabe2469f84aa661828f89c95d12a5146388327e4cd51137052cb728450ccd9390ce51c56aa28f917292584254a59822a29f9331369d89196713345ccb5340a918d54c8c835ace021284b714a3051f27e5253b26e56c6589b07e6e43f94648408d08521090a4a5148a95b2a26249dade58cb086f0fe56ca89274f4a10121062c29095211a2a53107b53422a34a4612e0fe448a929a48cad98223e1fcad9371ae1ec484afac630c918af52c2849b1211821c8608a932c4ec608919524381522847b0841c8692463c83b8831b65245793f2de56c918919ae54c31ccb13648860860abe49c2449b11a8b8ad94b2b425c4181782e906bf83f09e12eb988fb1a524379670a929c47c6b1675344d8cb2b6304cd9b927e51afa02518e2a2305214ec4d89c96a5843f95b175296152b092526e1bc304304a891290860a7e1824a89b51c304ad13b18e4844da6209e24252c0f68f956a38732463044d86f1b6488a896732c15f2a44c43e89e1b6c386d8a623ed787509145447d7f15a1dc4a96726e2329f9234ec5a8a894e23e608a899626c1f95b15b1fca314724a4dc4d89510e20c18692a425a4a29312bd71)
(k 9 29 0xb715347cb38992c65487b0b2152a1a8e23e3587311925c338a98a30a70a88c2518a12420d2a395b24e548874bc35c9b04da8e5785c8ea0d70db262579630e646459c5095f2a24dc8f95b0e62fd7d14a28e3d88b0d22d4a7286998538990a31d4c3041a8e47cad0998fe50c91050a8e11e284c32622445198e1311426b8b545c1372a6a38872a425e54921116524688954f44b86b18e1b62a4639492420a224841ab6174890b714e6b8488ea4cc574ad1462bc8b9562622dcaf95112e0a95449087f4bcb88a30ea344cb013f28c8347c999522d43a86712e16ea19671222b49b84888f1524f49b8750ce2b4518bf2ac1649893d26e1d4688bf0ce264519861524d8569969d82ac5b841a424fc438538de8f89eab60feb38539860ab51d7d0a394e568911ae48c6582a4a728e48d330a3912a1844a4e45cc10a9122674b38398b554451d1f14720c2a4a4ac20db4ed730b707f4e43a94612f5fcb996127215a9daa62a251d5b09c92258451a3217e35c60a4a11626423c9b19656c4a8ad07630c518a70d72dc688751829183386d87f18e22c618d112a32c830ea2b44d85a8a9244d99a10c15ac5d4d74c4524a2a462acaf9631862d444a8e52c9395d25e60451d5127e54c17e488d71962252509912f2ad1f0999224b8a894610628cb3865aa6638538b70ea24a65a7610623e9c8919962446b92730435c2a45128414e165391821b64893b0ea56cd096b13f35d3159435c35d4945c2fc1223f8690f6a38418a12649d8b09515c436cd70d71422d4a70d71d44bcc10c11222d46395324a6582bd251714652303f95236c2444c96a30c5793307f31d3116315e2d48f8791a22844c8a911f29c5f86728c55ca995b29649c3053d196225175f515))
(br 138
(k 0 0 0x0)
(br 144
(k 0 0 0x0)
(br 166
(br 82
(k 8 26 0x17e4f44a91924e2a424aaea863126895117e21c508f62bed78aeb061cd2f0c712f36c9113254c9f8978bf2b4aa8df049543524978ad2a254d3306da3e4185f94e14e50c6da2e26c152999960a8a32639252aa5849896f26e45c244a19a21d49e8992924cc4189b19637c5fa762ba0c71c536d1f11629c4d8cb26eb88df0929b60255c5192964dd4717128e4a84fc5aae2495b104aa3e29c6faa64ccaa85fab64f431c99a621555c5811472e254cad95d5844ec4ecc72844f4999272be8b8b39712721d46585c51724a4e55b1124ec2a58110e2e45193d524bb0464a397e37cb793f2ec2ecdb1a24cd23)
(k 9 34 0x8d4cca395a114a893d036d472924c46d86717331cbf0e61e4bb25e468b714633425e518c74f42da5d88f25e334559434cc2b49b1965480c25d88f1ae4684ca62244950bb19a358c68e20548638b295229c3c9225d88f13630c8d1711c4176b0a2e6040893d0c25c827e5d97e1cc3587b12e2dc998c70a92ac658cd1861c4690992625445d0db27a0b25c8ea2d43344fcd0a7a2646181104a544228288691be2c8c70951d4c289b2ba5086b9822661224586694668810e5443c8b895a6b97657c9b86915623c2e4a88950b192328e5d88f156574a916e1c4bf13328c2a52f1be2866389b18632c5a8c11a23f80a94f44c91a2a2a18b524a554389b626c9b8c70ba664c295b0a9176998b88b222c8b95d075344a4869196244609121763043597310618ca18a90a925445c5f98e54c5189b25e28e538999965742a25c4b91422d4548a391e32cdb0998df11e2dc538a3234a3a460c30a331d33136689260c74ec3787f28e1be5585d09127e334d116a1522eca718235c344b895312a20c5d96f17e35c53986614ae861933286224a98a324e16a6b8cd2aa31c3353b05c5654ec3c9a7112114669760995c4951434fc152b88c733623cb68a1a8e35c5087b09559d511716145c5810991743345f9a2262ae9b613219a688ad30a5c4ae8df1823a8a993f1a22d46095d1a51f))
(k 8 27 0x1330a393d0e24c4bf13b5c4a989510e5d89323e6244fc2754913354caa98104fc8f976489469d8b91534ccab9552cea8851ab61fc50d470a1976176448a623e6189394726c51c54c9115132c9313b4f4c712f136508b893217e2bc47d2f2aa4ec1ecb727a112264c30b09526245447124a4e88faa620c14b286b8a3e5549e9492de4fc999532e659c5798317e664bb13b106659b613d2ce1ed3b2c21964886d94256c8b098a662c24c44f499b425d9711128b822e5f93956c9f88ca6630c928a11b69185a8919172eca7))))))))
(br 145
(br 113
(k 8 35 0x1ed4349ca39592e2484a28cb0962869f97e59c4182644597e4c49d87b55436c438b753c1fd1f02044e8951fc4897e0a9264a588522cc594f27612cb514319647815a2753f24265cba98911e20cad97b0f621c7f24c22c5b0b723416a9f93624e528750cb27c508c588b29c1165496607f1329f98606736c264b297e26c4289f0ea234b595e16e49c578e603d94150ca293b2d65f97211616e57a4a0d22442a4cb16a2741e4c328a1524285f93e2346d8224db0892d4b707133e5146d97212936ca1050ca91425ba425d933)
(br 148
(br 76
(k 8 27 0xd72da56a8635c93ac247d3f171164d488927233c5c8a195e27ec8832cab89b1669fa820af184408cb2f41845e8519525154d06590228cb505493a1525a8e20cd15e4fa4a0af33c6697b17a1fca109f9466f85e8df30c15249ccb1861cc2747f2c619a4f820ca19866f8339ae8b8a58bd0cd65c6f93324e988af2b251c3697d274a68310b50ba2889ca4a5841465042e9332e26b9020e64d85f8cb27c2bcb90b52f42546113928632ca90938ce8a86b94202dd4324a9f8fe5bc65c8b0d68f84e9061025387504a96e22c4d8a08519412725bc508a38b710623cb78755c5431fc5c44a95e4cc27244a4e2b6b0840a2a16e5384095266853a626d8e5)
(k 9 31 0x51ac2468af10e1464ec4f8872f436c418e21b6458931361ca4785b96613a2348506b8c21c4ab8a327622c7289b17a23cad14329a668a18711b66448f8a719a55472a7205d8aa24c2084e8bb22a5143f0db4e4568908c253415d3117a348a332c106388b892a47c3b83897e764bc8a70c2604988cd14d0770fe5b88d0e622c1a8b52624cd6113126c32cb30692141ae3491e2bc72836c2287919a394468d29c88714432c469471ca2bcdf065a4e4dca188316a1e427d3319a14e568bd11a21c4789b0db4549885f8cd0ce27c3894328c8f850cad10626c930cb37c729020bb24e5e85e8a736c2f465c9c83ab1224abd9b649c1fc5da8619ca32fa2345e85d2ce5bc358a74849b84a84197a55c3a88d102454339372429d86d91f11f2ecbd88d22a3d85d9365b89092616e1d4998bd11a6186d93e12a15c438a7242274548810bb36c5b96622c30c5e95a05915227cbb2142b48f0554db1766b8c31665784d92733c28c5699a2862a450cb345c30c909be508284189b620c2286d0ba282174cd24a23c6c4810692b415a20c4f8a732d170db4cc2b4284db2f42ec6195e102554998af10a21c3c895176334a90cb37c2ec8d12515a32c678df06e214a693915e30c5d9551421863a9461be1ae5a8850ba19a4687517a908e522428c36c1464e88933a24c5da422349c91f1426694d16a1dc5484097e176618df0c32cc37ccf08f9462bcbd028d572045ea820a32a44f95a0bb37d171ca5c811227ca3234b19470e209f28cb726649c678a70bd2d43349287b0c252c8a9330e6214a693915e274db0c31a436c36ca78a72dc751431465984f99605190653952394d1))
(br 94
(k 9 37 0xfe4c94d27212129ca30922243a8cf1ca146464af0612ec194c313323e55c4c92f0c34e4b785d86925e266408a110e224a912226e5788c8c32ae4bd4716e13b28d15030c978ca21cc096f16e4544c891464490bb35cc105394635c8f8bf0a34bcb78b7116568464a313e5b42793915e26c728b504bc65514cf08b2ecb30a91191525d91516e6589b8d729e5b4908cb1764e4ad94d262292b284099e93823e5d9823445088911f1245785da8e4bc1fc579322b45b961196a182ecb311a27cbd8530ba19c4594258c9894b10e254539190da5ac3c8d11452a45989147c4085d92529a2249c87f4cc2dd2f08f9ae4c8bf16d2f622a14ea78a28e547c30a82166c7859939294182a98b725e29cbdace1ca5f87285fa3e929461761ae8aa4e28a2ec2855326c4e48c9251a23945a88933c1422664648f98223428cb72ec454af0912fc678990bb4942bc8b2ae4bc2925d936266b7a6e0bb29c518d12de2845a9861412ecc082eca3304689311024846195724e2bca5961136a18e60db11227d1f16e2cc0a3464af1332a4a58b716a27ca711923e618cb0e533c4d9430b313928d271331123944bc608609460a254854996166b88e54641ca6da962342bcb70cb25e2845489b1469386091f26e61a2a478438db1461228f889186394b9)
(br 82
(k 8 24 0x19e26c8c8b7286254548a31b61ca17e8b8479b633c68a3e19e3954719609c946494d156c33c72b9215237c7285249d28668840b1a1522d44fcdf1c447d370995846584e9372ec5bc9288c952bc85d8a39be3952108d1ca50ab2146272938ad2322044e92d18613a659254cc4b45085d8e23443a8e53125c84e8b70bb51c6f8a308cab26b490966394224db0be9763951f06f8a333ca391f1ca3a8574244812744aac21761d47285d9122b4b904849d554bd8e525a1fd3305b8df1d4a15054b0d64943887f1121ec4589515245c274df1ca15228cd10a32d42fc8f9b60b3464508d12aa2545a8a31b661847c9d2dc2d45fa8626c2bc6f94e0c333c2cd1916e6586785855b2324e95911945cd899113f504464a19b6286988a11ca254bb054d1f2ae4bca31263444d8c314e51c6788f16e37c8b8e52e565)
(k 9 30 0x28cc10a12349980e627c5851912721c319753046195b28e2669789b28637d4115e1be678bb0f25982cc8d25e524608b519a2bc998a313a5c8555331be908e509b97e37c478b7126334a90e53441524cc668a11a22fc4d88f2342251536c23235c3187f30621cc492f2fe5c4ad89b2862dc9d13324c6f8db32c19a2a45db426242b57931a4e4b29330a211aac87311e2f2b685d8d227410a5d8cd1d4658b798216a4dcb70b32324bc6d89b454484df29c1ca2ecb70da2445697b16a304979330e523c2fcdf0a591a1762fc9f8c319e2d4609255144fd4323223c9989c8ea37cbd95d172394a313a8f85244cca729e574b30af13a49cdb0a596619a6596715a1665b9751534e49788b3121fc388c30cd36d1505b9371968a8952da4c46196a1b628e60ab622a13e6693613a2e4658b516e49851897a321dc4087f19a678624c123233c66a2e2aa66436d4b11e4dca989522e4cd1f0519666f94304f8609668f88d04f99e6f87f09f29cb08950f656c13f2a4c14cc37c1c51f2868b8146549822dca1a9226c13e13f464a92aa9995b272624598b72866584794223219a2fc9786514e19ca90d624c8f8a10e609d3045a8a104e9823988d0c127cb306726c2cd4b0b32bc6182cc812b42cc5791e2da8ba2a11523e50c6f89319e29c4d8af16a9f8ad14230c8909c9162544f89b07719c449430fe37d4705f89faa68f88f2662cc1023389f1ae54847cb51ac5844f8b72bc2d4a10af29c47c5f9066dab213f0cd36d1f12a15c3288b1be49c304a9051a3e2d49388b17e598519334dc36d490db23214e9f8b72862244f8b50ce49c8f88b1be4dd4730a2a4b09312ba25447883116464a7aca224488c122e50c938df15e1d4539491663985793632c172578ad24e224388770fe32c518b51be67a9a39499)))))
(br 139
(br 111
(k 6 17 0xac9565492150c265411722442e97d11a1bc15b32cb287d1424b48f99f2eca502e4c30ea2fc488cd50ca4ae22c22854d0cb1425987299e5ac554504ad2c65c4504489761ca5c8a90bb47c4842454d23433c990cf3353b)
(br 101
(k 9 26 0x4f8cd3445994b14e20ca095a334d09913024843189f0f234431c9d10a52c5391235c4584d89714a344b50e32445e8e50e30e30711c6528bf2c25144e93150c484bd15515a5b4ae94928a4b4908b522a1d42a8cf12652c3189d17a489761c60e325d431ca4c8999820d71cc534bb0ad1ca4b8c71162ae9d8b284189915a99af6039867564418c11124c5331ca2b44890206ba7a999375b427ab699118256c9d92d2be4c4594a5524584a6a8a13d0c216c5293b2ae52ccd95b2fe4c4991ca978458bb484176adae26248a84a8998d72745348b0d736c2cca71ca2fa4f83348131c27c4e8ad1161f4979120665da5214e4488b0ee12c4d89f29e56ca69310ce2acb59ae2ec41897a862442ed1517e36c7297a16127c948989764844b890926214a68ad12a2ac4c85f91613e999c654872835c9d17e2f4b792f1ca13aab94f50433d3b2fe56c394aa94118e2cd4d0cf2ec262b5a8628614d2ed3313d2744c84e8bb28656c9789b2d42757f0cf2f4568e5294394a08d72de5345e8b336c4c4b286d973166a0a2a1324cc36cc7a86102598cd17a1d4224ad22a4c4678638ba31e689531ca2ed2949c0732f4d71212ecc48912821ae668751336a4bf85657f294294cf1ca28633d711531264bc3a8cd1822654d0cd36d19)
(k 9 33 0x50c529332fcb394b11263c3a9a11ae5d92911e2854d2b25046685f8489b63946ba5e266394aa8cd2a650d57059a666781225d8b34ec871331664589f06d9722fc6895b116244284bb0cd18e2eca923249817648a9a5049483f9122e4ab92f19a19a394448cf16a479560e558c988730ce1d4568a113e2622fc3591f15a2d4d714a54c9d8970b533c459320c719e568970e65946d850cbf19e4c8e519a4084dc8aac231c448548a511a504438ab284c893117220435c4487527620c548e518e2ac33a5e10639820c9955c122998b518e3944591e5e89892927e4b4ab85f95216c2fd590a92d43388b2de2144b9272661e4679c61ae2fc5e89d1a233c4589718e19e5d95711e4d8638a6819a31c815049f94d2c224c33499262a18a117a23e5293b12926c468b79292bc8a88b0a0893142a188d1724c4bb0a1ab2214e32b46d98608114320c2fcb315a52c6b8909162325e82e9760aab5a665c45045945c95328a2845da8617a639930995fc1fd890de1765997b2d622cb8a3e19a1672f5432faa684cd1f29635c458e20552eca185d8991865987111631ca59571191324e8484bb6244cd7b27a9d86b92f4545546b8bb49c2425d8ab0fe274498d72e2554568812a4c1)))
(br 143
(br 113
(k 9 30 0x11a56421d7d0de24c484a90ad4a49e98e254b787f27e1d45594b17525a4f43f8792b218c28ca905d48436d292ec18e5194213b28c28cb293d0e61fd412741ec438ab1662e44096317e9384ed7125c52d9b055946294b550c2fc5288b12625ca5a8e18e1464392729658ca389310622d5309f14d08914305aa9a6d942068448721424b84493a294bb0908a916a1f4378731261fd4308c242b6ac613e4089e97260c144518938a12ba60c5c95f2e26d8f616331c831470fe5f82fca92b4b70c68791421424c43c8972d43d9212ec12e5b93b1021d43c98e1cc45986187153534bd87f31c61cdb1162ac5554b23c554c6851ac6998146554cc8a12e251cdb30619c4087509e244b193315a25d4326223c851272624c85f81fc989329394b11214a07e2acbf13a2d456893132518174a328414a52c9f8671b65f8b316a2dc508891260fa4c85f29e5bc36ad61421e4850a32d64784f88704897e528a111e24c4289913a39814a5b976618938db146458970c316650c9388f4cc27a49c3ca8659c3a9bb10e2fc4886d96b2f6518ac91614657c9ea9a1469985ba8e66c2a53b31d3909c9271565699e08d2ec2ed2708f57c30c5f8c713a3f8a51212dc2ed311472644cc9895a24e50cb28b73025653909f9b62ba908ad15f564678a18b929a5f9310bb2b2b785c9830f65b8995c525)
(br 109
(br 146
(k 7 19 0x1a2a68c708b17607f27256ca131c7297a13254c7109ca762fc9686729624c4f87110a56ca1a7e27429ea18a8a7e1421d54b1ae1ae52d530cc85b97a509763949d1ca224ac87d16a27e4c88128a2f4beae218e0fea886b96e394b8b2213f28d3108b2726885a94b0b72ec204c71ca9da522763953319918e2744e4ab1469385585da8e49c3d8bf14731c2ecb911e0bb2dcbd09d10a28c810a3344978992664e4a5)
(br 151
(k 7 25 0xa50f61a45c95b17e2ac4698e2f45494d156574b898e3445f95b4e45982e25298e4e88510229c5a85f8c3264264d708f3344e45e8912322cc7503fa725b52904e9ae62c5c94528653c618372a61cc2f8bf0de23c3596f0fe29cb705197a2048314330ea38e5)
(br 156
(k 8 33 0x832842d4ae851224b58651721e4ad85090e29647872a664c46897a1c44989113a17217249d7b33e6d4598932d4a694b18616eb39715041c4a30891141889d8b92845055d17a0fea29190c22a47289387f2449893228203f96a4c8b90c2948e51525c4488712a23444e88f1764282240d24487f284b897a334328b51165344395b0f22446187b13e1c44e8932664c4c701645c89d0d6bd93f18623c16e6397a071275714a44c8e519a4c4488d12663a84885d8a198e08b0fe29ca596e6195b26634448ade17c30c932942765b85ba96244ae88f12931d4705453b1166d4538a52dc4e8710f623ca587f2b64cc428911321714ec4989d514688cd1ca6648d)
(k 9 35 0x634cd15227e1ae27449c19ca095f10a534ae9ae4496e2825c8b31a20fe5f851ae230c30c548cd0d216c5f9511565344296f166a589350c4a4a59271cc13a264b71264c44a8c31d45048b1ca2441422a4b71725d85b8bf92716628caa943126a686710e14331624c3297d2ec43855af64fc4e97120c4c89f1222045f94a0cd4a45d9752ba394488b910634452ab6234028c892dc33879294278b928a2a45385ba52454bb08922c4f89499a20450c991554fc728529223445fa760a59022e446899122344a68e517e57452a863d8276bf971504176448a30a309f284b89870812e54116d6242dc9d0548d224e528fe2aaa6a861123b8930891d44548d0c0a522ecae9712ea61cb296b2be534528f627649d5b1ca152488bf31c31c504948b887f2ee2cc5f8cd2420d29493f2dca289929612127ea597b35ca68bd91a345432deac81bc831291420924a444956558771243787b14622c184830fa1424685aa6213f20ca91416a44a435534108448ba66c2a5711754842a4692ec1fc811a22e4b70c72442a49905d96e3a9150a329c7297a18e2520a64f88d17a265431ca4780fe50861112334549810e22ea19c812a2344675211755641c5710bb2145ec8d0a9a4e5285a8a926431d4d50cd597d33e4fca28c3296252458b351c39533))))
(br 163
(k 6 19 0x224b2a864b4559672b66392516a2729f8df182252304c38608c30cd2eaa689e890a4aa19292ce2969c84a9be9d9760ad50c948a1aca5f4a296727e37c81063b16498a1892afa5989f93215aa0953)
(br 73
(k 6 20 0xb529a5295311a1764bc94860aa618c4f8ad50c2357b15237c638b330cc786716e3046f97d29a2a48c97b2d62953f0a522c2ccab2ba1864c8e5)
(k 9 34 0x17a978e527e2a4af8548e55342a41465e93919a2244e4a88a99390c620c8a87528a1749295a2b21c4528cd27a25433942b99533224c4bd8712e208c1c9c519a4942f4a90f65b88c8b72b24f45a85b97a2fe93a826382445491919a1744a98e328850a137c504a99af14e2443789f1be5c8294c7274bb05b92712a2445695f54c979390ca23c638a90bb5acc10a99421c4a098b12a2e437a5202dc83534a08449672a65e9291274941ccc12665da7e02345387b10649cc993316625c3c8490ca244bd2ecc48cd12728c388b931a928df4840a32425b8a50c62d4488850b72b44a9762a6a88bfa821c48c8b90bb2a45f89d19e4e4978cd1be1220b7534a09425fc58d6b2723345f85b9522669092f1be304c7252558e51273453b1192824c8ac941152408554304484254c127c2dca90bd1242946505482798261d7b12e57c6f93756417c6301cd592f4b59662745c82824e4b71ac3c8a9035a4225c3c8a92945c8871be11251857c6b09e1946faa62cc5648d054ca32949131c2b29097e0b7485294ec484cd296394bb1324fd430c10ad15b2829c9552fa6394d24a282908318c72722b4c395b0bb05546b5bc4798e4e454cbd5040c7224b5aba2dcd89451422d490a5e18e6249795b2d65949c8a515ab185548c939504c10c12cc2ecdf03054131d3350c56c9c98b33654cbf85d10252c63d4d10a464928df1825f45296b1669f89f9531be2dc9913922c634a192108358c24a9094a4fc2ecdf13f5346082b4c7286a085d85396e232a095f17eb38242a197614a5693f29a37ca588b1432f460ae21beaa86f8b715a5984fcd088331caf919156714a294315f5ac60a720c198e4fc6f94a20caa85517118c608bd57437c2cd3f2653b01d452a76304a584b2ea5143fa72272998bd344c3)))))
(br 97
(k 0 0 0x0)
(br 172
(k 0 0 0x0)
(br 184
(k 0 0 0x0)
(br 147
(br 113
(k 9 36 0x14d27250ca093b0224bb29e1ec42a9a21c458972964ccad89c9464ec4e88912e624b093117e5d84a9421763889d2ca234a987914d2149d887132a19571361f44e43e906132599b62725788f0a92b42865d93d10a23c5687f16e5049995716a284a506d9765c8a18ea14a2d4bf8ad13217e9da4a2862a4929020b50f658cc58db1765f88d2f654c4094b29a23c36d431314f4508b91362141766d96e5a42fc950b525c99892a421d54705a9311b62ac2a8a30fe0ee5d88d09da4ac894d15228e5f5512fc9095324419c9c8751065ecc788127626c558a12c607f2fc3c88136663c4e98d27221c4e4a32b4cf0a318317f36d5b0db674b1851a5220436d430811ec534bf2822523f89ca7a1120db20c284971022bc5293713a2b47f2dc1e44e88912e26c508910ea33c9ea8e0a114a524ba9611432ec9b8b32e61f4408ad2dca993124a2444595b0f22fc4387a1292dc4da422a64cc8f051a72494c888f2425053b1391125cca98a90bb484468a511e4cc3c8912b633c9d88717e276a68751a4c7)
(br 109
(k 9 29 0x6585849d0a893a9c8bd11551d6509f4942947295724a51ca1aa617a2e48d0a91ca6042c9191722245e93119a284991ae0c750ca587715b28cbb10a1431964e9511ae2844884191231ca983349d14218c578c71722fca398327657d3309915332d150d71ca224bd1491caa784ea720558fe2943289d15e2fc5ca865da821410fe2949f8b313d2ac3a89126652c9d95b0ee4e4bb0e62a66b89b17e4bc658995340519ae4494f27ea087118e56c35c63857296c0875155544675212c23449882acc72748a8284bd1725d82f466a72358518ee1769982f4bb1a22e48a9661121a4284bb2140923765d8a6a7e509212c21c49698e2e4428af1a23943449099a1125a8449414bc5b4b292d172548282449064082f4892644e8b350c50d3112113954c159912be4bc50d4b0bd13267d4d0994b4be851d432725355512f2429e86b0694c48a9ae0c593154cd71dcb702053f16e544689210e64e8bd26220ca687b18e2ecbf050d552d4a98490fa16e2cc2cab08638bf1c41a8b310a408a316a4e85d0f21ac53c1fc4b93e0b52753f25e15241932156a68ce97a08954c57caa9529c8518a93445ed1514b4c414313655c97883342644518690f235c9d08a5446399a1a24a8b317a3a8e532d29)
(k 9 36 0x13a242478ad0d25acaf9531ca4dc2d44e837cada92594b796b28e4b44f5632aa334a59335349cac22c25d49c92d2de52c998cd54cd88e527e1be394a988527e288528e20b337d910bd2dc342b995b2aa62cca97d1426249b93d5449089b9825d9154ec58c285392fe4fc7294729622a17a37c989763957350425e4949d19e56c8109d99e2724e8c12a64544bd4d26414b2644fa9223cad9370bb2f4909ae2663949093127a9485e84e8bb2723354722a57c4485da5252c7292153c29414128c568891422e414d2b53b17a2245087f31ca78a39be5285496e3046b82445c9af0fe37ca798e5eccc8a113a4dcb58d727a6248d19a52cc79764bc52c990d0976948b7aa63447293f50c5aca99891ae2b49c95f09612e28ccf1532ec1464e49f9764f4c70a983425985db16a48c5aa64fcc48991a29d94f27a395650df1532eca789915a27c7299e2323889eaaa1ca908729494dc9894a13a39456b1e1ca0ba1ca5449c97f2c64f4aa8b31125286795623d3b0e52644fc7112f27aa585d96e14b294728a918e1fc5b9a260433d3118263d4d1250b294a678e52041512945b9764f49098f266a18598574bb2a62ac478d716653d510fe4bc17c1129093a25e6782e97e4e53319a4f418e11cbb0fe5e86796f29258d3f1612a24cca997f52c54c998c719a4f475055a421569e95f2ba18ca6856a7621c2047529635cbf93927e60809d204aa875524ba93d12a464ae93f2cc5e9320bd5aca595d4542741acbd19a20458d152722ccb71caa084f897844906152c58750ba2fca58b31a25b95f0bb4ec1764e496aa6175a11a121c2eca096126228c5f9a12425e8a58ad2aa1d4204b72766ccd085d12a2f4990bb4542f4cf2b62aa99809f2a48116a90899a961d45693129e56c2a4bb0babe8e54a4cb)))
(k 0 0 0x0)))))))))
(br 138
(br 88
(br 148
(br 111
(k 6 17 0x14f242a087908f2049b845a562d46694714748413a6593e132518bf1332ec28caf48c24a256668af1764dd2314e26c4f927284b3931)
(br 114
(k 6 16 0x12529d1b24228cb093b0994bc344b30b348ca089d9532569b8b3a2e166a78918ab966544a793715e5f89299e16636c9191b2ec48d27)
(br 102
(k 9 27 0x2966d8a93462346b93f2da2c28c836c918b72da688124a09b620432d231ae26e51d216244bcb096f1896c4508af27ead8b49a24dccb3625cc4f99916d56c5088f16a4c8d69b113a548a48a395711e6592f13e4659549c106464b1aae53825e6daae568246b08ad32c9d89715e4bd4f09795b1ae6d88f1022b44594f2ac49c27ccb0ee5d8a7a561ae56c9597329e24c524bb61c09955cbd93f2324acc58ad102624b70b2284469862c21a21b926255ccb26eb19ab30e25c57a4e24646893b6230c5d8ad102674af92b4cc4c425d2b24e24e35ccb12764c4bd7f15224e4f8bb45c48c3f91915e5a4af86583fa6e46495a7e15e9789592e5bc5c48b9764cca8a4a032cd155493868a8e362ad91755c8c8631174ac264689255145d84591e0b657cad06885b2dc4e92512745c074ad09b11443879176248a29670ea5245d8a2a563b8a28cb2ce494a31b10db46445c8f0de2bcb395f1641569586f11e4082dd2b17628c4096a1b62dc418a31366b8b0a660bb1328b91a10616c554b50d128ca28a3a660a723cad8b516e4bd8716354c28c35ccb2ce544a28d10b29f86da5616a265172a51b)
(k 9 32 0x51c9593f054cb6a361e4908a332c9b15711b494619412f65445a98b0621961235253f19e2aca797a4dc32c950cb27c909760ae9782d52b0570bb484398bf1a29188d0d14943a8ad13e2042eca31665b82ac4988d88d9ae0d43887324a54c4d96e27c9b8979462ecb50aa2b446d1936c32c830959a22b42d4c31062fc5e87957c2dc24aa3923362338619ae164611471a222cdb96712a4c4a793725e54c5b95f13e47825412ac58db32c9784aa5a4c432a204a7ac29f86595629ea996a28432c8f0a592f16153cb52a64ec2ec51aae5e8750b527c8d88db0e20c59846c65ac21649b92f262284d89530e628cd115a1662aa4e2c61b65a8c311e27c9094f1664b84aca996146c5388319e2fc618bd0a32da46cdb1954bc28c6898717e53d270b21e45588f2bc2363fa46284af8630922549b81852330cb52a624c1268da561b6246585411861b69299620c1ae9f86f0fe20ca30c324e28c7512727c5854f1b129e4952f09399628e8d9a21b646cad23223259828c4a9ae33c6188317e344af14723c2cc8d2744ac4f8a98a49964642dd3713e4ac25c47a5e1ae53b2a12b32db10bb0bb5248c93714e154468bd116554a305ba36c389310653c5982dc9396f2964fc4993768c4092b17628c5854f16620d231232bcce95217349cb68a12ce56c9b8a70cb35c2f495856cbb98f0cf2cd2723264c9691b362674664bd119236378548b34fcb38b6a5665895abe2566189391b2d4bb2f61490624ac5ea3256445997102345250a92da57c9295318647865a5e16a57a6618624e2468d9332a61272da918cf29e27cbb0e631249996152ce837837a4e6244995a176ac8958b50fe49d7b1594bc4085389311e26c3f9b625c27d2505f976af8af45c48c5092f0af1863126596d4ac48d2711e27c30cb719e28c99))))
(br 140
(k 9 32 0x1251232f4a382f4578bf59491a361962a8b3824cad46c46d3b5c42b4ab02f4a315a91a821ae5b835c3e92b17e1c5252362a42ccad16e30c9d0ad47c5142c232d455752313257cb199914728a9093b2625457d1456842c206c619a92f4d092f2be4ec969312a29b9ad0ca2742ae32d730a328e4bc9394f0c5afab196548c48c2ea918af2669092f17651d372622765dcb294f3162fc4987728eb382f5234941862cd23585410484bd4cd9509d88314e246b195d32a25c5795f2da4c4b0a42c482469995135a654c493113aaeab628e2ea2d62f4cf8b0a6e5ecbfaca9186596158cb7899ab6282d69891454ec4959516530cafa9216148cb79a9332544ae8598bb17e57ca79c72d656c32d7f1575bc499252a26154125e163524af9832a24c4b3aca1769d8b1b12a985e8cb0659312a62fd335049b99b17655862d2124a24657ccc861644bf93115759c55d751864bd2b1991831372f451c4992359c5b92752426ea283b27624c4796f17e5457d16726eaf8658ab4ac2f465aa61869782ba5eaa25145bd3f4c44acbe8b5a76c4a3617b12f28d1b28a8f98213728c51c59aca47c5b94136c0e61761763985d9671ae5191f08b23c5253b07f4bc24a4cc65132254458bb17a659820a325634e54cbb2c26089b2e232c32cb70cb2349793a2a65786599e918478d72562ccb88cf23e25c57986266558db56424a9b8732be5ac196a09590e636c5d9671ae18c36d254844dc4948f4bc116525234ac36c658ee1ae4ec4589b13224e4196b1224acca9521b6559310132a4a76b5851a4a122959991475445ad2f16b4c436cc346c2e66b8a71322b4ad92b1b61460ea49c8f2562eccb2622ac9f12147ccd04797113a5b4b18a3ab20ad0d69f9025145b8bf09d30c8fa464bcb389b176594ad8ab0b72465152b13149cdf)
(br 144
(k 8 29 0x50423c7335c8914620c59892a9254caaa82316a385053b304124bf29e9393f13b45c61832c6d8c2a9254cdc9473429b94f27a5544696d48c49c4ed691e439423c72ad28f8609694aca282baab9311b69391f2a46259913706da8e65ac237c2c6a08b32463949599929e5b4d09b92c25552f0c106691230cb194b2aeb48a90db45c54c22d4b32c4dc9e8312ae93d3048b8b51551c4a90cb6644e8df29e91855d7d2da624a88b72be36c4691f51437c8b94213d15e32cb696722e918b72be4c4468a5b2a53c66ac2b88b48065a92a3881246ab8db2fa5ad272be1c49791f5053312b054d4f5b4be94531252453c6319e2f44bcb5af6919310a347c29e91a6613e6f828c6d88f32661c4f8d74ec30d4b2ae5bc9989b1964ad250b894f48cc196d19e26ca39891be654af925262b0847d2f1be51c4d8a92ae4aca4961196558608aa9492ecc491f26257c32d2f0cb4941125d9be1966d8e545d59)
(k 9 36 0xb30d6714579752ca2f4a7a462a62aac2554b78ab0d751d492d64dc6f93f49c4484f835d8945c5e87f1494cccb24a27e9795b1894ec389590265490e24dc44a460925196e3325255f0b726e32cc32a22668f8a89ca1560b514f57d1709728a8f93f1469797d0ac9b69296117137c2b228c5692555cb08df1172acbb057d254eca98df5a42646fa8e24a4ac8ba4e1b611f36d4b09945c72a8208b9b69394552451ca483fa561bc4988b9b61b645ccd1534fc5d93b2e25645b9371be6582dd4917a1fc4d92715d5f411aa489b5c44084fc6d85a8925d53b14e20c57829c9f9495ac5a99a0519769daba2922765e98254836c125492a46186915e37c4c8ad17a4a8136659a92a4afa560a92d44a92619f4ecb487f13649c578c113b2f46f8ba17649c2a49399a11e6b8af8fe1765e8af936165075334991cc1fc618558ad0ba4fc9e8a7186499273044bc5cc6f2a62f44d93f186174cb45c256548cb1be0e68b85496a654304bb0b8b126b85aad249ca88790ba52456b320b74ece546c16a2c25496b1b6a395d2ce4fc32d2b3322342aab591b45c525a51615649d91f1be99a6219a4ac494a09991524cc5aa46262518b30a30a3a922c610624a824fc5fd95165495270e61b6338b51232f42a571256658495231252d45495e2568b8c4a3e13217b20d4116a19a5793317a4acb8a5e08325629254c988bd32d2716630c579715441469789f24a5a4a888315e584abafa16f2c2599ca0b70a92d4be8bd3024943a86691228a4c8a33325a47285a8e54c57146cd1))))
(br 104
(br 142
(k 9 28 0x3494e5841f4691421e45d1670840d4bd1495c49f8518db02e8fe6582114293890824c29585b111b4ec29d3316616e46d231291665ad2b0b2142244349230f249c9f933124ce85452f22446c1f42c89726666448996312959230f23882be3f84496e284518933728d94f2822cc949334e40349264d8ab2f68d9271026751709793617a3f8ab0930fe29c9d8a253c10e224cb49c23694a2e0fe9988d9021365991e0ad96e55ca892b0d21e42fc9f97b0fa18cb992b2be4c46188f5245249146c5985b8a71262249f92f1374e41125ba364ad230890bf524cb26602dd3129c5b5390b723c16e5597e1021e4618395445252715132d1b282484264a4a563f8658a8a724cc3492116f49c710939561bc9d97b0e263c909411962ccb5a2e6089c92313f30d1f11712732c4f49985a9261bc40a361269c8a111e10251828c9b30c46c12a8d91226c988a4ace284525791374e45a86909532ca796e24e5989ca3e63831c124a71061e45fa3649c8f9232ea28ca88892722bc0a4a365c42581508a21c7d22e47c1c8fe22449851304a9)
(k 9 34 0x11233d230c12963349e96725e4fca7937142514499820cb12222cc116e5189b38233c2dca748c1d44e8e213649c9d95326e584e515616e4b860a661ca57932266116608af30c5fcb886f1262bc9cad213224e91a2e06189f2dc9947c4cd5f0a59962048f8fe13214e5b89f15e45c488b50b26d86380fe1cc2e897a666593b2ac4995f0f62845a8813345992b0674941324d98606596a4986b24e1d41a4cd0b51bc4084093a11e3d83a97e12e1ccaf8892564c8a10b5132284478810fe5381fcab11229cb488530d1b12f0490fe1b122c3f87314e4c84c91b2245556716a32a9599a24e262959212fe23cb395531c28a959312aa20c9324a09b0d623cb189946ca108d92b32cb38892ca2fca929e4dc5996e23629c5994611b2dc2dc9994726446c7112b20c6188516628c5a8a92bc0db49c2e99a25c398a309d31c4988115e2cc4952b27c52c2565b99a1c43f9471b62a45aa721460ea28c539672728d92b29e27c264cb0af2a442846cb51a428d250aa09207522c3986714620c4794f25632ca28a7264264a906749427cb51425b83496614638a4604c9965992527246c20c4989f2ae4fca997f13f4ac5f94f04293f4acb311b49c2ae5993948c4092114f28cb712727428cc71122bc2655f3952905b9312ee3343d89d32a49c3882851b2142b65087111e484af13e29c5a85a8bf10630c5793911e6d94f26e4ec598538c71b61ac6189f0ab164428b3112658a30b7395290f22a48faa20b29825c494a560c604aa88951362fc6d83196e1b61cc671711d44192746c5f4c3094a3630d3304a91229c578591061d44fa4614149c5787b25e4a49c89b2cc15e619320b546c9792b0d21e49c96b0ea2366d893a520e63784ba2e2cc2ad7d08f27c27d2312726c544a70672dc4c9960b74e46792728cbd))
(br 96
(br 142
(k 8 29 0x25646d890c66644982dd2b1fc48853ca93945192302cc65a4e4b4d69555046195b2d62acd296f0659528d917256a493f26627616e5852323e45c99af6127256c498e1572664dca094727e11eac94b14b47c72a622c25993b0a92b653c6b85597e5fcc789897651c5993d2b2a492757cb68918a3a92918812ea4c4dc9992e224ec4a6e1fc28cb50b750449cb31275bcac8a7a5e2768b8ab12716e9589398e30caf8aa93d2da4accc8aca4699a420ae1525d96116b46c918484bd0d29985d1591e45a86b0c20a92ec659261d4a08e21524bca798712b1d4619210e2504ac8a4a4e47d51141141123524c58832b64ecb889927e57c7298122e26e958c755c4992f2b214ea896f12130c8f8a0a6646c890918af2a414e518e517635c5f8910a91fd1b13e48446c728bf2be2dc8f0bd15e5449789f24255814946ca30b53b1232cc638a492330c31d1f13750430d4f1214cd39)
(br 94
(k 9 29 0x15d26e35c9f92b11e514638691568d88112f02a4a746d6b12253c5aa721fc4f5170a95e416e559122764c82ac5d9374ec3fa9227254d470538bb0fe5e4449712c257589117524a89960754aca5a4e22e2049586f292684a3a6625618e4ed1f2ae58447899a2e5eca4ab225e1462dc28c6b1cc478af1969189d893835d455ec57a465442ed3731251c408939372ac49d2f11e1125e41cca91594cc1fd2326e524cb05d85d8695ecc58b53322bc978cb102919515c42ec999371569c89d8b73124dc4bd2b47d210918d21244c52717d2ecb313928e55cb0897a3648c46d7b19652422eafa42618538a29532cc6195f29e20c6b8b38b728eac93127e47c23c9b8d716654c8f91b27216ea8a5e2364486b91b49c4e49b89128a55c978d095954c908c74ec2bc6392528e4dc3f8aba364cc93a5609d8ba979571631ca4dca890226e5b92728a584a492512f4e41d5a1097a364ac9d88951cab07f23e0ae5391b0ea1462cd830a21465592722c2628d95324e2b25199613327e32ca28d73164c48fab26e4af9271b946c2b9472ec61c2565656527655d2f3625bc9098128a574659271655e4b0b121230ab14e599022569f8919162ec65890a8a28ac4829d454ec23610aa212315d4846f24a2aca8872196514599321763944089d91e35c98891a8e15c558c75644844584191e614338d712e2ecc18ab14661afa8c82de54c4ca6693829c238bb28c5242ec9d9390d68c88c93b23cbf966146ad8710bb35d230bb57c4e491a3e0a2a325192726e35c578bb11e57cb71192241244a897132494b098313b4bc14e2a91e61828c3e8672de22d2308b30ca588f2be26e938939332b66b8fe2664944656125e2b899893a3e30cab02ad5f2ec1d4b345c1121fc8f2f64fc48d2f2b62729d94b0fa5148b8ab32c2326598e0cb28e2964c9490de2dc4095323e93b122e659cad95324a4e49b91f54541)
(k 8 39 0x4642c254d232cc4cca5a8e16652c9797d2de5c44493d19c4643592b08c9664e9492be9f89d9334c44ecab0aba567282753f29625c558732f62469c9962568b82322e89d92a1acb31172b53314951c9f9711ae22c5194b28ab996b2a659cbf94f26e24c44825cb332cad88b8fe564388b713b02555728c28db708b5fc49a4251cb88df1321263d893b1652cad85b86b27a2544f8550f652c488390b2554ac89e94927e18c4bc51a320e44647b2964c8a3a42081464a4a7616e27629c48a326b8a485524252c57945072b888c90e23237c932cc07b55c6195329622ca38ad24a37c8122449c49cb332c28c4f8fe173264569712ce35c9b95b0e25644487f2f624c65a2e91859a7226652c9393947c2dc658b33944ccc70c7545410c30cb2622dc959321528f865a724843a8395412661c4b684ca4e2a5231a45d91b)))
(br 141
(k 8 29 0x1762665ad3124a524ae828c48c585172663888905197a5089994527e334458b512b284931232dc1f434a9224e2c25091a0bf1ca1f466ac24c85b9892f65a4b6933654185192a422e2d46d8792ce56c9fac21d444949176bc86b97b2a45e87522e624b695f1062bc4d8aa9ca28c46ac22ac958bb11253872b0231a4ac1062f4db10a19a6388f08d1262f4999552fa0e28b9962322645e97e1b66b8bc83496a32c5e96e5485d9420549264c8bd142126c485d32e2dc9b09917645c5f87549d311be149395254a417a0831b65f89598e0fa4d88f232394a90b528425c669ae37c2f5254a42c24745692b10626c4985a99a49c358e524a37d290ea988334729331be4b4638950ba949252ba4f424912252c09020812a4265711ca48854c66b2a32c578bb2e620c4988d18e4e44896b2f24946f85d0ea4755106da6237cc3)
(br 139
(k 7 28 0x539965d4579632ae334568e552cad84990220c4a427eb09292ea55cb2aaa56c408af19a9984987f24431c5ea7a13d32d3b090a524ecbb23e0fe4cc9da621962aa9089127614b32c5395b15a1849395f1028e8bf2cc508658a11894c52b05aa429188e827e9491d485612ea2b44c9312caa4952504928df)
(br 142
(k 7 28 0x9fac61e4bc9872965bc578b09420b74dc6d8832de28c599790a92ad27272152638938ab1b6478ac86b952224488c70b532ca88db2724ed2f0448a79963949f98749c95a52b0883166564499792e227c9f92b090a4e5b855d3748cba851ccb5ac3c86b9021b6b78ab1222469c8c722c1b64acd596b0ea2bc598cf4845d9752ca6449e99930211e91a661026184cd3750453d310e52645691f)
(k 9 32 0x30891a9e14f14961c2cd2b2dc53d2755c19a4694626e9c97906ba46508bd92718e55cc893f2ce524af92b4cc0c25397114297828c6d98715a26c5595155c998e52040a31392eca08e515e22447a4657ca8897a4e524bd196044996266469410de4ed270ea17a26e5b94929e26e53c388b528e658548f22f22f4c389528235ccb92729253c891396743aa4614e36c81053c832a52f0b54ad2905ec6395f4e4ae8c32c236c999512f49381765497aab8791965244eaea26e16b26e4a4bd27a584bc94913a2cc91a4ec4833d2912949c6588921417a5b93315630c478ba12924e5d89486b96a07e99a8e9493b256574ac97625ccb073196668c71275d448d6b1261762dd392a44a52f07d1d449c81186059a4e548c323c2465b8c35042745a91234830d2937c16a5ea4a90840823883102165230fa2cc5792f14f256524e526416151c28e2f26d98314620c5997349cc39334a4ba95d1262f253853d574ecb59392a43a9711865053103f8c70ce154a78af2a49104e45b9762a4bd186214a392b04491e6d8df47c1be9984bc939324cc408d70ea6d86f9864ac2fa6f8a099a394125334ac965166584539322443a9b62346b84c9964ac90a4631c5d8184a09ca054a46658ad93105692f584b494518448d2536c5053b1864accd0cb2ec36c890e51c43948113331c30cdf08d24ea8a520ab9324dc9c94f15e1d45392128c479452c22244bc8f92907350492812272932494a29210ea29cb0a4625c939b60e64c49397614136ccb08b2ac63863a661572ec9194124a9d8c32f519)))))))
(br 96
(k 8 39 0x2ac23a55855a822f43b9831621352ad3113e31c4c49325a46d2b13548437c558bf4ec4ac9dae62824d45d8b13069e8909192565049e87b18e2f44c8810bea185dade06fa56558b48bb2fc5e85f14e9989891e4dc6b8d10991a12f2634538992acb88bd2861e423a99952152308b511b0ab4cc891caa194f2fe4fca591b26e1f4b394d0ab26a988d12e22d48e925112b285384c8972865589356c2f49a89923a2a53d0549022425e875132aa8d71762622f4ad13e2c4cb45c2364843c8752ca4b48c890959282465352de53c358cb2ec6b96126e4f4998b714e23c5c8811324752305da5624c9194b27e4b49393323a2dc478c71a22044c9592368f9491162cc4e8a318651ca8939)
(br 156
(k 5 20 0x9b8cb17659ca19612ca31c7292b2a28c9312424f4ac8bd2522846891b)
(br 168
(k 8 42 0x2829d92f14a4b428248a4e53c958ad15a9d93725258c968ab1761be4a94d18b234ae87f25e1629095311e21463825e6f85d2ca574ac94d4ac568930ea5c8a32822944498614a6d8a71521be49d331ae1225e89795e32c2dc5e8af2764a430c8512213a2dca72ea32c518a911e1672ec5791f2ea99830a9d96d10e5c4224c325a5d8af5e44cc5d2ba28e978574bf0a736c9589525e2c457a9a37c3a8ad1ae8d8e50b11c666a3255423d1d27a4d4928d1)
(br 142
(k 7 31 0x12150c5993729225caf97b2c62b49694d1566394b25630cab8bb14332c1722ea9682152f2d2484a68a712a19cb517a718ab1ae18e6187108d32c25c4395a1769985ca7a8d93513125653c9d95b2e258c4f498a5e47c488a12a45ec9a85fa4e9289f92b26e5249d94d2864951904f4e55845085ab022449297525a50c568d717e2cc619492624c88c95e142a0a2e28c5b8d1)
(br 139
(br 107
(k 0 0 0x0)
(br 104
(k 6 20 0x19e31c9985295247c4187526a234428a082764d94a5485a94b5643a8810a716a9485a99e5f8948a74bc60c9aa4a2844f8ab96223653c67a5615291824d292e44c8af)
(br 140
(k 9 39 0x6188b1024e89b8a295d24aa1865a5625c5788b29a5885699a31c32ca90cb2244cc5c4bf9021bc50d6126e16cb584b126224cf2420b119e999220ad0992743a88917a098926a187310e23c4489717a9499622cb79451332ac27541065a665384cca94ac50c9989317e29c4e8832bc5149889117e2accd143136b18c70948c717a9292f2c213641855a9e55c6f8a717e5c9ca0912cd8b2f62b6a19a53321b43f9450e64c4a493729e604b192b2de1be678952ce19666a5216657865a4e48430c659374cc9a895a9a2945e8a71b617a4da463160e62f5431225044bcab11659c638b9246a9808b48c969595c44b93325e484cf2ce30c9586799a534638a92c69d84acc302bab89861d44688512e224df2b4678a918e3349b96b29a24430d2f25a122999312424d4a08a517a2866da3e04ec2b2c49088732c669671ca0cb19a59cdf4cc19e65a9a53ca99631294ac468af0b32e46393514a29c5e8bf2b647c9f0a909984fa86515290ea5ac4a88924250413e2547315a0b24e8a1a821a148d7112358c50d2b09d30c2b44e9722acb1099a521c4a0afa2664dcaf92d112504909490ea50c93129266504618966f8569b62869a86594a2f4669761761026597b15954c5295b26658ce3)
(br 76
(k 8 32 0xe529c5588b24e5b4b12c21b43885e96a1b6578bf10a2745985f9be2cc568792665e45f91f27e23ca19be1be499a12fa5641c8af2c26184ac669622f4a14a43952d055962678cb10204e9be958e506f36ccc8492d25645f95d0e51c649ca09251411c6a18728ce234388a133446d2d08d9ca3a97217a27a16aa199656c9b92b095604338e30671f48f84e9562525885e95e1ca2c895a8a29e47cb18b14b4598bf2a45a430cdf16633c428a11625749292d2822f4832aa1c64f82e4df52448931)
(br 111
(k 9 33 0xb885647326a5d8999562cc6385d97219640845a3e23e18e2049f89b0c25c9061d42c4e513313f27ac584fa862a4bf82309f4dcb1143394cb12e1766785f9061769085895e23c17c5488f12e27c998af0af2fcb30a92241524989f2d42fcb90c69625c4578e51065f4498bf1162a4ab143246b1858a3e0b155c99a561624ac3d86d15e58c5989326c15a60ca995b2ce52c3989b266196959622fcb191f19e66855834a5633c498892421743a98e948b397f286224b191f29225c2c4e51062e41ac4b8b916695a9a1554cc5d8892924882a4598af0f626c908b50de1d449a5248c448bb28452c2e2658cd17e2952312355455844a764cc2ec4aab220c2c4e513358c2be65a562aa488c7292a083580eec595f2c42996308b17c4ba56302be961040a6a5644592336eb889197628ad08af2921023688314b2b60f28f98e04b4ac419361165f85ca6628609d48d2b2b220c679832921629e91f3425f4978bf0722d4b308b1762cc3c9261062ed21159116624678630b25e4b494d27a11657d351660e42e87711a5044988f16a254cb14a4ecc3)
(k 9 34 0x18d2b42b4b528a684c78bb0cb09105d90e5f9312ce534498489362c4b78549969688d1422f49482da5d99657cb58b91421ec4789325ea282154529c2ecc312e2e2928bb1721643e99d28a624c894d0ba29c408cb1265f8a12c24a4568c316d2c4b51251672ec9d46c2b54126625a5a4b5961254ac89f27a0961762f49ba364cc2ed590de1743c85490e2044b8a19331262344d93e17e4dc4bac617a538cf1862aa5c87511b494598ab12a0de588639420bb46c9d09d13662432c9f23c2f421450ccb2ec9791f11e27c9296a24a9397b4841bd2b0929b6534a0817226cdb08657439a864cc418a191b2843e92723c5a85c95a29c4f84a4b92fc2fc8b2a613d2fcab2b64ec95850a621b622cad92b28247c4189f1422152309512627c5285fa86224508752b217e4685691b19c3586318e29c908909362f426d412ec2ac6d8932d22b446d2f256594a694124426c7b0136918ab2eca99271162bc97a522043d8932764cc4899e32c53450c2b48d2a64fc4992725a52c9189889336c2fc5a89313647c959231722ae5e9021265845e88b2462e44f85f9562bc95a6612f2f45f8ab23c2b415a22c8f8a72ae58c5c89f2462ac812d5710856042ac5f9620bd2464d93f23e27c578db25e3fa52294a93940db28658a4a2a49682fce51b68d858aea1351365885110e2ac394a90ca1144a87d0d22854d0b123436c9994b11a26c8da5e12914324e56962234ac8ab3222845d0e31d44f847cdb19c4a44d8c715e27c318752e29587197630c4c49999605691b4a4a91723d8928cb26a28456a82236388604a08792b25a4a688d28a32c2896d24e22450a524c485292484cd))))))
(k 9 52 0x14913332ca095d2e2564b39be4bc6b86f9862bc09147ccc9612de4bcdf4845293517a54c6d84382a6534a32ec4cd6313b5044bc8f49c21c671415c42748b05da4e4dcad84ea4a5b89f12937c5586f98632c32cad31c262549ca1862c49992f25a35c729712a62ec6d9353341866f9271ca35ca98bd19636c9901669483ea9a254d08b92c4548c724e24e3f8911062245389b1765d4af965292504df141574ac8a6a5e1be9686fa4255c928db15e32c6b8bd19e04f93724260c578991722ed2737d331ca9582b2514991462244a8cb2ba4e8409730fa50cac97f2ae264b18a711630c9594d0e62542cc9116e9f93125e47c5c55d16312b30d4515723eb2830d2956c32d470b19661f48f8c32e699867a6e08b47c9997e23cdf2c41326f8a313e578d712b2e24a4ae9612de4dc368bf1461e49f97614d37cb914121428a618cf2662744d8bb14666837d3f13f2cc4d92f0e61fc578659464c44ed331ae549672a65246d82de5d4369b534224c618cd2f2564cf112b88832da13b17528c4d8db16eb794717e2149f0f227e4580acdf2a437d2b15e4cc6b9631372eca289d48451cb196b1362ecad9652a65246d8d749c504e526a2945ea4613531c2f44d4c728c495230ba0c728c5f94a20449853a8e17a174498a512e1c4928fa1472425e91e0de2e464525214494b10c709d1f4b712d13a3a8584bb0ea4c45b88916228e908998b116e20d630951724888f17e2c63e9b616e49490a560bf244638b70b128c4d88f1262544b8a725e06131ca69525fc9599612326a36cb5890a3e5d89514e204498971362143e8a513a23c519160a931c438b717222c2e87514a1525e8b114e57821c4988b0b226c9f87f14e19c5789090a4e87d2622945888109d12a2c48319623c5e8bf30c6f89919a394568d746d19)))))))))))),
(br 109
(br 129
(br 96
(br 107
(k 9 36 0x5448c8692ec58a46694ba8246a0a4a524969090b14653d1414e4ad8a694151c26246492aca24ea0a2e614274b509d11aac8a090a25a4a9550952322665a8852aa4c448ca92a24c8869192aa49493119266524aa92d08ca46588ea1322c4545412b65bc435472aa4f48989321eab8b2899a8244848d411252a48ca3e2a225448c1529895f2a222d4d25a26d6530a5549996b404d689d14627c289532ca2fc17618c4f972a88a910e4ed2503893a234610bb56c4954111624aa689b12a2b6b083e91f4044c44388b2b228cb513117e9381f49d14d2ba8093219aa382ec8d0bf264a692728e9984c84c93a4c42c94d2924050d08fa4a27423e9287218e309a12e626ca394d45c96845cbb0a31d4309250714cc8fa3228221e4c9511163342a8b52ea49c8b8752241725789929a5645a8954e405da46a79970d624cca891a66665012de5445453727a5a4b5843d4f1894ec3a96519a4f51910f49cad94716a2028f896a8223e4653922e58a6a11910e2329688f15255c28d7113a26c5a9331572649d9314d447d2529a5b4a088124e44d4304951709eaaa4383512a50c24c7547c3193b09f2c42a29289b2c255c43b1e24aa68262a8a4a117225352b20d42a49507b4244948111f2c45347511727a47c3da3211f4948494627651c21d1f13d2fc4a93350cbb0898c724c5789b2864285341bc9f4cca1947147584518af14729a458918f6266232a1a3e29a58a0214d0b6588a12d51d)
(br 99
(k 7 31 0x7d272184891554bcad8a0b2a51cc184490a6244a855a12112998b5474bc9592324dc224710a257d1f04492547d171410ea918979172649d823a578bf0ce20c2d8b512a23a4f89909f4644cca90754dd1f29a58c4da6a23a2b4a18631121d4bf96129a26c4744fa4e11a9b88ea2e58c4c48ea8e11e4ca160930a620c56a3e5e857861a3a2165084495a2ac51c8f9521c420c9a97a2aa0c29b936089265190990c24f4b695d2864642990944d01)
(br 95
(k 8 37 0x26a0bb114b908b10e5d41b92d31a6249ca3e44c8693d2ca564af9090de4f8d221413a9a96a5c44a91915e2b45489b09a93a4249c85d21a1a4510ad13e43cb0a1625e3182750f21243489919534494349312da2a44d98b29650cd494f2be4b4c697f2c6624be89aae25944d55915a214b39392a65348490d22649cab09f4044d53b12513613140535049c338ca989330465748691925a10e4f94342c534a189e202d7885a8226a42d1f09aa023b82751f55c991652864e4272b2ace4042ec9ca6a0ae5a91f11f55c47c96a5e24ea09132c440440415c9f55c05690e2e91227c4592500fa44aae9a8ea21280a3e12a4d4671510a92ec4a902044aa659cbb9332fe5353f25ea184a8c607d19c549622022d4548b396d2ec5884f46427e2c55726c2822ce1c90e8584089f29a11e3a8448fa2144a8af16a26c47c8b2762c50f0554a92243e96f2a656c9d94d27a3445a93313616a8589549d1d)
(k 9 29 0x29a9b8b930657c9d8871422a49189aa2e1dc8f26a4e44f8ad46491891aae13e8695525e11e5352510e17c3597613b13512a8591e2d4aa90d24a48c3b8870ba49ca308c9624088b8a324aad8464868772622548f1722d4938a92aa494ad8a310621c990b114d45c6892f13e4344395524a4d880a262ce1762b93b26a59433927216344518c322e8ea1e51c999410d114915a2f654a4a5644589ba7202a8ee11a1ec4991d494b5aee2a41414948d05b11d2b628c388ee3a8951153508d5c45496d28e1528497955c13511a9288eaa269cac9392ee2294b28e20c8714722c09a8ea92912144ac94749c5dd1915703aaae84a162b22165c4a49830ca22c9287110e255351025b48985f156216939392325a819c6f0ca4b4bb8ad28e2545488b2325893e2124e4b588f2b60ec299772ce2ec4d4872264dd5f05c41dd314d41950d2124e41b9010b521c5893e4b448d192aa4dc498a92648ba3e2f4a1820226a5348f35e26d3727626e2029da32176b698343c9f8bd25a424a19470931362343b92516289889a824341995bd010a62f4b998328e918928929434bd1d11d56c4948709a89a89524a6bc23d412aa284af8bd2724bd372ed1709524a11a45c1ac9290e9a843b761172354103590e5e8a88bd2da4bd67131264234b10571352864395226a21d7712f12f22e43c8d2865b4af8a0a7252451c990d65644c4a903eaba808809624b53712528e50cbb85e34e4bc28ea192f12f59cab0ca156428c192a21226a3aabe2cea588ea1e1bc56d771354dc4d44aa461394d51716a22e4dc919772ce424549510a2928e22022c4929435e44d42ce8e91721cca97726e5651947caf))))
(br 146
(br 143
(br 142
(k 8 34 0x5c4c890f15e27c8487d0d21dc9884fd692a4870ce4bc3b87513e10e1f85d8bf2b42fd430a92bc3291215a53823453ae22888b1ae08f2a44f87521e1dc5392618e508b588d1ae1ac9888b1423882a5410fa448595449c97b21250c3984f0ce1d4498a50c25dc5084698e22c539562823f8225432f656c528a12140ad2248705491e5d97714e22c21caf1ae1c4508f614e2d256b2a2d6c1822c639510ea184ad08916429c690fe1e431d3914235d270bfa861129396a05f8a72a452943142479a21524f42acbb0da19ca195b0f201bcbb224a9234ca8610ea1dc4987f14e4e445a6a1435c4978b50ce22c5781f9ae49cca9461452b4579652d665c2253f2962d46b87730a5cc6893945c11e438711272b4988a315660ccd)
(k 9 27 0xb88aba821322942642e4ad0fe2ec5083f9465e418c9d5c4504d119aa89a513f65cae85484f93215a468d1146334bf82a4ad2ed2f0b511a428449391c419a132214c70a90fe5f89315e2ae9c9555041324694e694cb956176d3819a6ccad0d66395d0fe67caa97f226424a28a32eea1887b06047976bd8af2421a4a494b2aa5fc6b88127e2d4d29971328b88483daa221c5f8ea08b94b2d26844f93d1ae35291945272a0af62ca45d8934a65c3aafa13e21c31c5788366c979411215c49b89d0e22469c8224a79768b8448a222e5286385e5c84dc752fc31c6301dcbb55d0f18121c2ec8b9550b92fca909d60c8f01f9724dc9e8af35c2bcb5045c8d2ec559490f22d46b99a13714e2bc2e4c7554b488b1462345484196a2aea082fc711462a4638af14e2d42fd7126e614d714321e35c870690bf55443c3b86532a28c5a93e235730d721e66818e5c8bf6ec5184496a1a53905f8e22a4668d64c84e835d4f2fa484ae98b26e5cc6695525e45c559721e4b48a914e2ae27c548a723c27c5598e172498518bf156504668870c62a4389172ec0bf1c4992d42e4aba9298a6a2a21572749b9392fc9e8890f629c4697710e654668ab15131ca485f8ab5542fc538c72d527))
(k 9 33 0x48c26a2649e8a92a62bc3f87b0c62145197221c4089a98e6b8ab16a16a938639274746889187f13a61829cd724ea082e49398f35c9f8971a230d3b26a4390a25c9c8ab1a21d45a8b913a15aa886711d31c214a5106102a1973296539130e226a9d88f13535c4d49f95109658c9c8ad106a7937081504bf0938aa852a7e568871525389b0ba234c49411322bca793b2261c43d8a311e4dc2653522427e9a91d24c13e2649a8cd2743d8a326e2346391d2822b52f058c8f4d50f22e2a243c10635c4f8a7234046a7a6b89f1d4b98ab2e45a93b2869a82e5350360b4318a92762ad2f07531c28c8109e9ae31d4110f25e2844f8871a44d4bf22e11714f33625c9090d272468b54d44099f13531c4fd130c653431d192862aebf8bf13e43ca8ab6097aa2548b55e44dc9d9232865e44492f29415618c438a75448c93f13f25e9b93b0be25e5785297e26e9085294145c5350f0b907e9e95a27e4dc529772a627c3d9192864bd3307509797e25e4651309e97e9f83c850861544d72b42847f023c61cbf2465cca681b0de9f9530a60fd5128656c9d8a89561fc4ecaf0f64bc5295214318343c578cd5445593b5dc25e4fcbf4cc1d49f03a91e10e4ecc49191562944f97e67cc71731ae2353509191e464b994317e1fc3d8ab29c08e43caba7e8b8a3474bb))
(br 86
(br 151
(k 8 29 0x5490b47cae92d24e50ca89471a21726194911325c1768f94a2929e846a720af45c4d8c324c42d0f1410a52ecbf13e2d45e8d119a48c8b9471862ac638af0e20f63aa622544689b29e50c8997d2e24e4529321212ec4f93929a42d3310b24e50cae9120c4a163345c91715e25c549324e88f85fa1648c4689b21e45cb10af2860a916a8f88fa2e4e4c721e2fc4d8b113e49c61a3a11f15229a504c72642947511a15e2343a88508e42c6397a33428a6385323e99830a7a25a4f81dcaf30c2fcb117913142c4d91343c295210c32868e84e4bd34501)
(br 166
(k 9 33 0x29e2649c8939624cc9d90f0a54844c54110a2d4aa94301aca70e25f9732aa9f92327656ca18a128e26d3d11e1e4668d715e232638a1a6234449c63a6618687a3a26e968931271272a49091d0d65a43b90f2be4cc419491368b8998bf44c47448cd709b94f4651713d51ca08409170e21d419ccc8790ea4695516a988468a94845148c93d4e41e4bf08d4cc31e6b89fa3a4f4bf95b2765dc6894122651c87aa222e4cc5f94157c22e475194b457d4911d14e345432ec4f48c97b3125249c8992821dc4b9732b64c49692112d4dc5094718e53c4695f1360754dc8791d292294469191621ac9fa4650d0104ca62246809172424e88793109715d23cad94118e55ca595f25a4fcb8a2e4042945750f1060ea3589b14e52cbb9632da5c45488790a2969e8cd17531624454a7e2d44f84fd3d2de25c63a3a26e4fd451a217e17e2ed0f1363346395313e98a3225a2fd3306391e5048e92d27e9182aa0d6b297e26c2044394e51c8b83a8bd43c6694516a34446a622c49f85a9514f52708b15221c4b97130e5ac5193d3223345d8d129e2d44691d50c46521052a5a2fcab94713e5049093324649c9e8c6a6213a5a8b2952102689555250b)
(k 9 38 0x1510a48b147cb689f0752bc2c498aa252c8795324e2fc8996327eb295b047ca79791329895f2a22c4bd51c545a11654f44648b9472cab898513d232968b5047d4533258d2116a56c9989b2a2a0955063a4e5445093112e24c578710c623c282538c728a5d91321e2d429c9b10f2c452cc3023ead962514a987910e458c316a14c479132622ecbf1331162c45a9ae23e344bd89f1865145a8bf5c418e8f88f29630c5a94526249d1713312229c389632c254c5294b28a23c5185892e2bc8785d90e114308539133442ec538892d46b82e98e33261899a2e8ca3a26645c90947132234a48adae2514ae8bd2825553b0464a710e5044788d18e2d51f0891562aa3e69c318812fc9e8a50964587b0bd2a429c5f047cbd29c870c210e4f4b51462322349e8a93440514876751f1462442f99736e59ca993d29cbb1360b894ed391e34e28c9399a31e42c5a80f10e58c969532ee59cc70874c429d474744fd4f03a91d34e294a4a16514988ab24e465210bf57c4b49912e1195c5371191769d88f94744c2ee5388f97648411d4722625caf89929e4dc4e95e07b4744788b0c729c4b94f2264c49b89d2420a929c9995d11e59ca993729ed39472be264d750c17a6253919524e4f4a718554c8794f1865d44e4938932d42fa44c9f83c91a5e4ba9872964f51d2d22e45494f59449d5513927e30c998972de27c879691725c45495551caf8991392aa4f44c94f2be2c4b293f5042ea5444799b29648c4f98f2c643c499472d630ca0a3aa28a1a7623e858b193145cae94926e275571390514a0861474b494927253d430c622cca9832be51c3a89914331c3b95d0992f51f21e4ec4f8c31622fd01)))
(br 151
(br 79
(k 7 25 0x4044e8e22a44993d0752ec5a89a96233418e8f8bb23411e2ed1f1ec2e45da4618ea387f0b928c2fc8511326c0c708c418b51328f841a8e8581c4b0aa2424a697f2765dc9894716a8e86389b28e17680a4225c2829893926a2c463a4e30c5790f)
(br 142
(k 6 25 0x13d47c329612f654847a860a19524797615698863a2618e47c7b05498e4988f91a18e50c9b0af2841f4b10ab4d4a389897a3345a84790a30c2968fa2e2fe87927)
(br 144
(k 7 23 0x914dd8b2fa704509af2665e429e9aaaa4ec9695d292202a189a93747c5581628fabe6244b8c311f4d51711f1868588b91f4c461c234c75348f0638b90ee2ac408d147c57cbf25a61cb889b1065349d97724e58c4b94750447cbd)
(k 9 33 0x8493b0f20bb02fc3f22e4ecc712e4087927e4f4688b92a54519a274508899620bb2c52d0b12442fc751132023448f91718e244af0b111f17eafa722ca0ea808d117630cac90b0e225aba92318e4258508bab24a88b8b143caa8424c726e51cab91717a5492713608a87a8a19c4895d2724b4508cd0c70ca498c317228a4489d055ab226c2e4bf1123446193121e404750a925443c5494712a48c9390b22e47cb110112d254328a6aaa224468a92822022a5450a911a26c3a9232ba50453d4d4c44b4a291f42447c7712e29a8788993a2be8b95e4c825c939131624cc9f97e4e4b505e8c728e4c8a91422e44993916a33410642c8093255ca2947272154388a916a5251f18617a9186390b45c2ac548a116a4090f27a49c30c8d2143448780ce4dca2aa257c51d4329a43caf1622a45d9271065e90b28c1452fc508a28b889caba63a121f40ea5fa5a1ec419571622e466a3e0bf1728f92d13a2c44187e23e5593b06b05fa02a287128630c2f55d15104ea3e24c50895404a98b92aa2f43584e90650d2d1364c8639375341a28fa8e2ec1551dcbf17a3341564d86b0bd6143284c97e214534aa952136448910bf50c4698e25aaf87b1622ed130424bf2ae42d011434b4570a0a024e4b29452aa4eca6a9213287811e5fa024e4588ab32e24c5087d16a51c578bd1a22ec8792e26e08f31d1f45c23ca324e528b78bb0264a294a2a4bf17a2e45d87b19a5745aa3e2022ec3b8a91012fd0f10f26c13226e8fa02554cb880a1e57847cc74cc404aa8932824cc5e8c31762acb18b113a584cb89b4b44dd770772aa4c49b97129658cb796111226c99a2e23ea384dc5fa164b858d0f2ba5acaf89b18e3345c8ab29e9e84f4a79231065e88f19a18b43cc328c2bc63a8649d35))))
(k 9 35 0x1350528b14844d466a8225ca589aa021322f87913523ca89570792328e88e9521769884596a424d70b53442428f9872124349894b0de23c438a511a4048e95e2ac51c8588715657c4d49085ca16c3832aee2162eca29512124b54f10955c3182f32e216688712f417a2d4404bb4d4a89451354b4bc8d132e58435c68a3214e3794d2764c44ba6e26c07935e4b4a7475270a712d24652cda858ace53931474b894110618c3887747caa8a52b624c8c8892024d423e5e97603aa3e538d10e218c3b92d14a424b91562d4af829cbd112504558952322945aa9e14728611a2e4c194e57c17d3507f21c5a95511d18c8c8a11128f8a511e1dca795e17a9b93b0969764dc9889b2326ac8093d2ea234a888b21229cd70b527c26aa79860a50a50a51729a912284ac86b0c72f421cbf091172538744711d456c9316214f31ca18930d62445888516a286a390916c2a2969455e468a3e26a10d186b5a9e0e26b83897a744c78872ca344bc9432825352703f91947c18e8c92d594b095528e25c6192708fa329aa2e0c71868c899aa2554a98bf28656c388bd2b2504a392d4dc29e4fd272865448fa62286464528d12aa4249194f22e4c53b11944c23e2fc3b8c7276514a9a6a0a52d69a89f0f628ca1a3223e9995911a30c849370c72320a54d4af97a918a8a6217a508919a244d0113121a50c6891913328642486a0244c9b26539)))))
(br 128
(br 151
(br 107
(k 9 32 0x2bcaa932534b89292864eca39491764b48e92122a0c2176a789947c1766089921e4e8519221324f86094225c2648523614a28ca08892d64f4949591364d4a191928a57c504bb23a454564b7a1e56cb70a0a46246a791b2ac43c8f94f14c0c22ad1b28656c498bb12a5144a51f13643c8e8a533426a9187310658ca98a11362ec3792122a638b295704e86131e33463b0aa082dcd58c719a304b5b0a54c94a5a50ccb8aba7a1323e848a322842651f44c2dc428bb2765244854f12931c8e8a108518e8f8a0a7a29e8d84c9465482755f27e48cbf94f28624c3051f04ca3e9a8968ab24651cacace54c90858a920a55448ca3616e9da660534644e8899532a43d8630a92c44cd1f0c22c6a784c8b1232474c116b43c44c4cc7321e0ee3789f29e1ecb726a26cbf06108994d514c11851d48c91d12e2ac594bb0ab932329af3321762265ba7a24448cc70af252215410264b7534a09332a220c518ab46c534a2b3a11a8a8999132fc1aca38971562eca786517e4548c9991225052d0bf1828f84c8950b74549d0b752509)
(br 99
(k 9 33 0xa2844847a9a15e47c429521a424d5f50455884a724f44ccbd12a5542a47d052a6690884a321bc2042ae61d1315e5249091f284cc87b2823345fa5215a2ecb289312a2145785da122aca98bd4b424653c2954323c4193d28a1ec24647a822f44f98617115a24c4286915e2ad414544646189b2d25642b5570fa2a4b28af1230c68488f9561a4948bd26e8e827c30c8f29e554578a7a12529150af44c418859292fc5589997a14a3e86f1d447c12ca90c25849c85129a266858952861249ea6a21603fa462a4579572941d53723c8a8bd12e10928285936266af84da3a2ac948618771ac27c2f63793f2ce5c44f91d10a4cca2942112cd839ad653442c9991e50466823d231424cc3594a2b448c9b0949421143788517a4b82f50908e66caf0a51412f5371551096242844489514cb394312e55a2627e4b455d3326a4848c8a0a2a54ca795f26e26e61ab65b89691d11f4a44f95311f24c4249ea26226aa81d54f0f2a686510a4d46d444cb717e27c23c6f1565253315a0ad1d4c330423257c9a9824f41c4c322a674a0a560a55040a68f85f9652c22242250b19914547cc797f34a2454f115465130bf15e1f45086f12a4c4b3af60a62a25f8a11124a53f26a23e0f8fe0ee284c992616544c968bd58c51449a6e232618a68934ac2b461a8614210a549352c62b4a189320c4549c92d2f64dc94889a122b444896a3257ca193554c24c24c94a1612c54aae30a969532c64fcab8652de4e5130a65849994722a57c5498b0a547c8c95914f4d41fc831864c45689a9154ac9b94348c5444a44b4bd94d44d4f2be42c0e4bf0f6194448858bf0ee9a8859224ac56824a2a3a85287f2462144a87526a4645795715a15a8a8a7a5610a449360ad44ca795b1062fc3492928612a578c697a1d48c8569454542948525628a18c958830e24651f0b73043688c898a3e9a85688f94a5582bcbd16442ca28958bd44ca118499)
(br 95
(k 9 28 0x27d0b0c613246d19039282a888fa6a2161189d9522ec25c7b08eace60a664c44d8b394923e47856d2d0612f442cd13562ec9d9062aa63c9691f51c2145e8b12f25ac9a87b1365fc57a1e10925ab388f89f2122128d91d11f236cb8ab11f23cac93b2ee9989b10f20c13a1ac858a917a2bc4d88318c2b8972365fd8764c3782b44caee5fc8d8a61674cc8f93515b43c4798b04614c4daae2325446894f1365bc1324b8af28253c3384c8b23193508e57cbba5605ea36b395511b4b4bd96b0766bc46da32ae59437997063136a793b11e4c4c58532b643cb7068a1e4ed370b717625c475670de4c49594f54c23625a8c884aa2514a69554cc9a95b3162362990f09f1bc4d93725620c7309d16712250423c42cb72664748a8832828da5a1644b46b1120fc06946c9713d2fe8589d2c411e09142d2d0e60f63891d1121e45b94a3b89688f0ee4f931048a5a5688d8770d65788d96f4ec4dcad93355c264b393b2624d52b11516246c1850b0aa1d4264ad08e5e98629a12d16e5289526e454ac91e17b264295292be5a4b089b55c5e81d49baa28f97d096957504b48b496247cac8ab2fa4a54509baf69e94712d282aa868a3a23e2548a959252554a2885a8e4f48e91911f2a41dcbb054aae578a089928e47d370b72f42665bc858af0fe2ec8f17a25a2c8890bd2a45883f8a917a8d8ad1a2474975c4294214b732e4dcab8890ea51c588478de2ae3b8bd141554688a095a1528f84797628aa7aca28a504b58a90fe2f68489d0ea664aa91d4c4312aa9570d5aaaa79311762b5531414ad13)
(br 65
(k 5 21 0x23e4649194d15a4d44c8ab08a1bc9f2c625c3387d14a0fa424bd09730ca084d50f2c45d943)
(br 91
(k 9 27 0x50c9733628cc38772ce16c39a1657c558a88c326a216a197f0a8a8684939242242ce85da3a45450c4d85317a1ac568991864f49ca5a918a1aa64eca389198251c8e95723265c1dcbb30c948a097a076a784789922a2a45306b62c23c7312e07748c4294517a8586188f3349d82651b26265ca38bb3664ec9183b28c0c661853176b588aa8614942cab9552d265cd99ab2f65ac9c96323a484a291526c1dc1dc9954d3709b28626a918c32321ac8e94122a4ed3313729e2f44b92156c1426189715e51c5d95b14654c5e82f55b26c66993246878a08348bc94f28266a5a2aa4489686f21404294a2c5412622b49c99ab283795e112848559570360b45c5552841ec998a78de474951322aa4b412a59c4694f55d4529a16426599162474c114d182454a08ad0c6474588992a427a0974b4a12ae2146089889726cb0a125541fc5d8de12a4c96b09929a4dc358a51762ac4b86f27a5789f8991c442d4106b2b42b4a92f513)
(k 9 33 0x93344508a31520a493708a4848a98628ca095a4a49a8568950fa4a4848692f41c4234c346c548850ad50c2f5131350bb30c30ca111b3445491e2461ac9b2bc23e4b4aa8590fa0ca1c46b06150c1dcc326a5789aa320ee0ee5e9a21132f444d1f0da1cc3c94314228c688852be4649b86b1361389d2162a4478ab26413228c909192ee46c898ce0bd1324a9450aa1d43c9352323b88913e2462f4c31420d64e87b10a26c548fe0a323e6886f1021fc3e88913a1cc2b54313723c2b523156286428a193654c998ae23a424378ab2760ee4c854a2628e94891a5a23cca8ad27246c9d9312ee59ca29573462ae9191d47c1d9632b64ac11e11e3e86884724d3715627c3fa2623a7143d8bd25618c918ce14750caf9194243789491926a1fcbc827c7548ca184a97a0fe4c88f0de0ca9b8d612b212359452522844694f28646cc3137246264ad9352ee4ac3f91926c5548f826e2acadaa24b44c86b47d352525144644dcc32528e85e8b89324a5132120bd5e4aa94b2b6524959352322349b1dcaf30426453c33847112126618950ae1bc1f49b14206730c4d8d609b19c89a8211e30c359765782bd1f0f6254264c129e44c378a11363f93315a5889c91b1324645487913a2245087111e2c4294bb25c132478a510a244b79351a32165184986b1423e8d115225ca9868a562f43045728e18222a68ab625623cbb0c31fc1ad090d10d13048a89915a5551309aa562129494d2ca294568ab9864f82929a9191a2214508ad22a57c9d95b23ca387f17a54d6b05e9352c62b64c86b13524c478c4aee1d49195e25c528a915a4d858cb78aba162a43e84714256c51a6e25c5d9932a62f49187f08f44c9594713e15cb143c23e9488d0bb504a68a50d14ac589372661842994313630ccd))))))
(br 141
(br 107
(k 9 34 0xb7264b10c254c518770e221c998548730fe1ec5192a2acc28a70952842dc812321b426499894a124c4750fa0358d247c5093d10e2ac518a72a48b2a20af5948d0a925c2a4910574aa8b14a41e54d2dc408a71225b4329772465444693a0952dcb31232ca4289483488f1132aa5348b14d114ab86b2dc1ac5315313a5982dd292463085ba66276bb87b08529c4687d1625282dc4ec892949e8550d2234ae85bd3b5ec4e89eb0a14a949430b712e28cb105ba76aa91f0429321f4489510b7116528b114e47caf0a30b72a4b350422ca0844837a762665f88315e15e3f8ab2a42bc8d0fa246538578ee4b42bca105396e3d8970a128c10a594d284d0da1541585d07e1c44b8a10fa294298af2a4519662ca29c519628e82bd1d142274348a18b74a4275790a948c4743a91a2325555d0ae8b896e3a84521a524cc9511525b54f13d2524dcab97b0da5b44e88d152545850992c44a43f91f25a21c389311061dc5187521a1092643a8b10e2a684c97e2746505ba525744691d1544747d05b845a3aaa9192a219491a6630a4a4b31570e21160ea84865266116c18450a25b83a90e27a2c48d0772642bd51254c10a909194d2424e4969490ee1ec8512114e5295511d1d422c9514215e5885291d262518b792323222c5f90f2924e5092dc10a8496647d750a316513b252448ab0be1bc1948112a4b429cb12dc0de9d91a28428cc112925c2144a99f31e5fc538772325985bc4ed3f2dc27e2c4a98a32dd232a21f55713b1c45049488f26e51ca888d4741f50f08d47ccd0ab92d4745f89b89526651c3b89715616e5988d0fa28c5791f4ed15)
(br 145
(k 7 25 0xeea4a6eb290914a5048a87318629c8f13762caf86053714a474548c11324244a90a11e13a6195f15a294a12524b413f2a4a72f40cd22ca715227451873182b996e14ea397f0fe08f0d2216948a51a34ec13a5093b11628cc32dcb98bd05397a344619291dc62d470a31fc2992d286a78295372823048e85f1862c4b695f15262c9f84dcb1282234528a723c8c87f0a650c948d12bc418ab)
(br 138
(k 7 25 0xbf0610691221f4b5846a3e2a4bd1a22244747517b2742dc8f9629b85fb0624c8c93747caa8750f25acb38951522c43784786f10e60cb68830e625c990fa17e224a19a21ac9693d12669869a660b31a24f4c38ab0be20c4ba762765f94151c16e4748c962264a08432662445189330c958378bf29c3f953)
(br 135
(k 8 19 0x2fc5996e5f4af8a90aa0b72f4950c31372dca50bf05723d4f08d0d630cc18b118c2a421afe17e41846a3e2be26ea88a696e254710a51628c8609554ed4715355c21d3d157574bf2be24c2fc579820bf554bd08b2c4a914612e8c8cd1860b2a122ca4597e18544c4c98229e3185796228c378cd1861864ecc191e5ba525d42f45999330629e17e2cd312ce64cc1973534be898ac655c58c5fa5257c4f55328e2a62cd3f05091e2ae5996e29e28c9b92947d0b)
(k 9 28 0x3099a9f86f14211d4ccc11621a6a48509862644fcbd22614619a858ee4b4266224b5a3a216a085997a44d8f14115513cb587b12e34c29d7311e4cd4f01d9862f44a95e51caf8b98b302f16558c26495286b79ab0a78eea3a762424ac8c93915e504ab8a9a522c49895d10925213b2a4aa8af15a988b328e4e4504b1226b28c28a92e64c4ae95727a3044488f13a2bc588aa1522dc998a710a276a98a4a1651caf9612a25e42f56723227ab89552542fe53d4134a614b69392422929491925644ca50a09a6ba8b28b72125e49896714a129214538c1156224588a515e10a5b9792822e29d9315b45cd890d117a898b6a5614a28e9daa21552f469a168e8a38c311d34c474d11472640d151d3b6ac2a4430d627e5385e9574cc2247118916f4ed410955444344c94729414e5e8409222825892d1822b40ca5e9321322c5790b11e4264b287929434d1d08e9a62665e9522aa25c3c8770912944a93123a2c4b31652250b27214a1d44ecc329e276b88a7226604b1933465372fc2761bc49a825d4b287f2564644095d12a2344390b14269a765998f24269440871147614ca8a510e544468538f65d45090b10621620c9b8912564e4529470571669d9465e84a44297a254a907510a5585493b2b410b2f4468a514653962155156a38772da544ca93121a4b48c9672ee23451d6526e6089489d8953448f0d31475042b53f26e2829d84b4952c42f4549411942761bcd31d4ab91305749525a6a4549a66041956503a932538249553024649d8a92145a4429664c42156d4a44b49b9290ea4ec8994a25a2cc51d414342a45e8811621dcb38ad0f61526995126e434732665f8215293351f)))))
(br 96
(br 135
(k 9 28 0x9ca6a499ae09935c7516d5244d53b13b21c5146923e9488d2ee5d428d6710d26a29a948a69162549ea460ea24cad8b327e2349d8fa2b448c5988d0d65dc4196730c4ec9a894a9e9584ad532f258c598c31526bca886911a47c9d9994dc47c53cb5932654c38b314d4243e8c32eaa38569091362dc4a5370fa5d45352b15530c4197a25212a508af0fa5ac2aaa6a6e4fc9595123e2345357544c51453d3529247c534bd13523453d5912a1ae9d97913528e44c5d85715a2744991f292254acaea17a4d45698921a4fcb3ad61a531035d3b4d4ce9692a2564ba84d30a63cc0893292292264368ea28a94894af225428a9caca29a42835d4d4f45b51f2128c8a78aca46246579852ea514618b32b615e35e9da6e1344ec9310a4349e86908329e958a2af229a8494709544caaac22720ea3629591f30e65ca3a6a4a49b9a22464a4508bd14d4d44189497e51c8fa160a6a624e52317e56c598932d630ccc8d130a1c49b91f152524264234a32e61ac2193b02ecb9a9ea89392920af544751362c41986748cb189596624c15e959869a821cc2a56a988f94d2b2a289aa8e17653c6189b1662dc5088528a584ad93742c5653d0858b10fa54c9593253cb58b5858a9e13a8497b28e15ca908e09d4d47527a26a618654b128a2a8848e215e264d104ca8a4acaa84ca6a4c4688a10aa4f49b0c306195e9b8a10c35245484d0a94242ccd115526442ca987d13259453d3526c54c988a28c24e4b29552d2b58cd90a34a520af2cc688a921626a4d95312630c4197a2aa4e4be96728e4fc329592a2344c290d12a4f4a98a9a8a1c4bb88d44d57)
(br 143
(k 9 26 0x469452a225abb94f0ea2b42bcbb10a2a26385e857535264479091a62ec558bf98e11abc89695a2fe6894f5944a41acd12beaa89a92910e5445e91d11e2b4a303aaca2549a8b2979252574611a62ac6388d51c2844fd7f42c16b5c4d686527e42cc69192da2f495a523126895d5a45655d29e28c308d71125b45447d1762ce5484f96213ec994928a4b427c4ca6609f1dc4c9651762cc5484c8c22c4bf0a931d3508d068ae22fd592aa214508b108d2a4519b132a1843e8c71352bc98969474142ac8b313a11a578d717e2a4ae93129257d0904f97e1a25188513a1a428d090aa162598bb1260b32fc3311d28447434c3b9326387d12d2bc4d54313535c284265452a434ccd4a45242cd092162a4a78a79762c4688ad07128c9997aab8379591513125ac348b12ba2ae968c4a7e6648ca6a11e458ac8ab10a26a3ba3a11d2bc8cafe1575145c52d2628485e94323a5acc72d20d155c568a32925e4af95d09f2c4b494f17a1f44593142d7513509aa462b21a29aaba4f8a296d53c08d3449f5ac1d4610b31a25e979022cd30aa4f94311e9489484c9a234c66c8f2862c43f88b1bc57c2f4aca4684891a6e129284478b98ee4d4428890af4ac4d56b19b53c4f8ad31c264aa94530a5445453535c3761a259a6a31d33016d4534a1d4638874d51903f8d3264a48b115a544ac97e9c8515392922fc2a95509f2aa699290e24648697114f0ce2dab58d133e64ccb98126229ea387d30e1ae998ac97e274a8a6a2a26251d26e6553b)
(k 9 28 0x1672265fc4a9592ae554b99312524d4b28af11308f534b12520ea8e97e25a9a87709928442c9fa862ba265231491732856f12612944c23cbaa16514b28a312616e4393555c4d4948992bc42cd10fa11e4b4999550ee6188991d24686a6e2265947f1452a22269f95926255c5089315e4345452329623442d332864d55f11310b2149f0d125257484a562c243489893142234a189b9432bc91a8e15f4cc4cc26955264868bb0de5e85784653f27a59c9888697a5ac4dd61091a6e9495510b51448d2d14d51c8496e1fc42c9f1064aca1a9e2b248c959452ca27c8c9354e429a9b9431d44a89ba521a4ad949286998c297a23aba89f89fa52615791590954a55d18622650d091331324fd610a2a3a1eca89752c250c61a5623a86823d330899092553f48c0ad42c750ca1742f86b2e62f48489f847a164b5432c220c3b90d17eb288e8aca7eaa84cd290994dc868c30a2a5284955256af8948bd0894dc6194553c2164b53f0ee57ca792b4d45653911305d514aa8aba862e64c57509f2fca492d1751861c44295d29e1a44c92311d44d2b11d6144750d09f1132624ca1623ab28a7a6aa389685b9322bd1931c286224aba12096a9a475231628984aa522fcad96b055c992ce54446a8e50c9fa8a4f4424a2a66614474a6aaa32e3789992d2de5e4af93f2d65749eac213f534b091629a564549712c2a784b52908b474b294f4dca485d44ca46615191194d426a4c88b0aa6a43c94b266664449792d25249b885126554a296b23a868574990d257c4288d26a594a694921a53d3935c296a787510a22c618d11525e4999692b25ac9c94314f4642a29aa6e2f4949092aa5153b)))
(br 91
(br 135
(k 8 29 0x5349aa465549887f12a2b44c95310a5154f04c8bb0fe14c8998b2e64249f93d48cd702853127e5249ea464d46b0d722c44d190d726c12326d4d2f45354713b4dc534b3061a762245087f28eb595b02653516255c84a9a5f829435d651320b31a4bd55c29aa78f61ae4589193a0d7534b19830422841bc7b0ae4dc358b328e1ae848a6abaa982fccba12d685083a95e2542a8a52925882948527c2463490917a2944a97629a6682945889955c4ecbf19a5cc224a130d2914d0464d7112a79af3169a8cd07f4fca29210c32fc5995b21244c4d5470992544293d07b4dcaaac22762bc898a798651c30cbf0af2f45b5790bd5d4a885e83c94235ca3845292235090b32b45749aa46332669314e40ee5d89b9452e651c9a96317e6192114d2f4988948b342430d750695848ca161494d515)
(br 133
(k 9 33 0xd3011c9b10a1fc19a862822ae2f52d2d223431d1d2b22c49e9192424c5132d62cc5394f0388d32825743285f3162b5131131ac1f92332e1cc4f4a104797e4d8948b62ec1ad43044d6531d671652525985ea9e1212fc8ca9227aab84d99aa6a7e2aa9995b3029498930a5d4ac9230ca30c568992ba27ea794121a2529e96114351498973157252a49351315448c84cc2ec56a869f89906130cb0a5a029a86478c71321432ec6f1423346194f16c2342b48b0e61ec5189714a08b50c9b14225429c45a660bcb78b32f45f82953f2e60a72525aca096927a2ca5fa7e30d1d13f2641329992944c5c4cd0a9132575452b213f14d492620bcb0e2153f2ba5d4b8941226334ac85cca54cc5953126acf85951d5bc4a54f11d4340852a4ac8b8a922c44ca7e09e5282a89d2ba508c313f2ea2986f26a9195b0bf28a4b55106987b4b519535370949232ca2ee26691a9a4d498891b462aeb998f0791168e84cac22aeba8bd13317ca984e97e2aebd8a8aba56c2b2a6a8a46455c99a5a19d370fe27c77)
(k 9 28 0x6153921a5c4b29310af485470de272a992d0bd19b4dc96a665dc4cd671472a6424a891513e5dcba96725a50d4104e58514a9b89f2ca50d4f13717a15ea1ac22aa474ba9452a22348a977099594a6815eae912a0899b0a4f49c9311295ec5150d18f59ca9857cb98a510a2ec4b8d32f626d2927c4cd4f55c14d4cd3728e424ba94f2c24e43f97e1a71852b2a689525a5153311631ea1989157224b29752329f8c194703b9571368995e30c9996f2be23c0a7454a4a6a2baa888aaf212a9893d1590865ec3b94732a5849e9314749485c51d4cc29c2bc8717a18c4c89b2de4eca3933252a08bf8a53122bcae9792f4478bb19a274528b115e284b093d2ba9f8a0933264a49291494649aa9a11d4fc509292769081acac9211464c55d17629c998a527a3348ca72276242579511151dca3890942282a6852a664e4c34dc0be424a0a7e30c9996f2be3f84793e2824f44a91904caa2524b09792625949495d29a4fc9e9633169b8a6a1214abf89ba8e4844fd4353c284b2935276252968af2a25044c85497542457d1512d1592745955d0af4744eca918314e9a82a54123a8a82bc6f25a5884b50d3344742bd152265daae12a504bc9094e413a2c48491d55c4eca928e4fc9b8a79422143f8cd4cc23a8488d0ae1ac114a50992745485502ba9e9a837a823345d81463a94253852899176424668a726e57c50a66146234a08cd15e27e4e95f0cd294274992154d35d23)))
(br 107
(k 6 20 0x1f49c8812ec8aa3e2543b90f142534334a71162bc3a93516624489830a4625cbf8a34e41dd0f14226c3a88d13a2a49915317e9985fac20fa5845790947428c85)
(br 86
(k 9 28 0x5149184ed191a655c498a12622346688792b2722769093330c6892322629c4842325292148c9898e10b25651cc717e34c59849152344855344cc59466aba31d1f0d115d2ca6a4509812c207298a46294ca869aea29ab689093642c5497a10f276a691918e55c4a9451129e85951911a5149d8995c434c4d8bd30a5d45294f27e4dca690b50444c574618a7464908a32ae53c4854715e4e41dd1f4b422cbc95115e4ec39854891896a6ebc96931c8982f4c74cc4fc189733026b49089317a1155912323251c6113b50468a3a45454451cac99126e8e95f1714ccbd9492424c49c9530475150bd234234a52ea1322957f0bd28c5953916214e66a3e54c57cc348c1163345e94926631d1f13296857a7a26e24657a9a1320308d645aca2ed3b08fae260c5985f17163c898ab2f6484689492ba5ac6189ba7659ca98b129a57d4512323248429d2d1062fe2aca893125a5cc5fd871068e96927a0a547c969532ce4f56b165132698d102151d2165399a23a9984c847d7923220c9e8631123445da3aa284c8af27a0a73351d21c2145791a2cc234b14fc54519292574c70ea5342b8a12721e44c8474a28871324542328e93f1325751331d7f0962ac2328e97619a6885d9461029e96911a2c49d8b318647823263a4642d4f14f25d43)
(k 9 39 0x26a1352f4d119a167264c316257c53c7b0a4ace56ca796b19a5e43da3223c2bc26ca34a44ac8c90a2769093104d95e91a1e31ca194128e27e294869552624b4a191916653d134e44fcb29452aa4c46988d29e4d48c8a329c9991d21615e13248c4a9570e25dc3486f0ae1749d8d311a22c41a720fa03b9665e43289ca821c4af0f60c71fca710642c3e9322822b8810294af0634253923a42cd12f429c17a264b30aa1944a87b1069c8c7216488698504d32cc4685b31e1c42f487116358408991d429c999232241ac4187714e4cc8c93b16649838814e52a6a22c3f9232765dc469324744289c9a621cab06397f2648e8d31022ac4691e07d22c699520962243e8911520fcca9712ec3a9432aa4ccb596d0694b48693128a4c8b28ba65cc39672ea55c31c7111e2ba434aa9752d655c479450aa538a90a72cc429771761ec4ad1d27642ca104c92a3443a88909515c9487b10a5b48c8931422ed0f04c9a24f83190b2741c4cd0a703299a24c4c8a122a2420bc5990b2f42e8a528c4f88f21e1ec5d9620612cc6982ccbd1064cdc11516ac294d59a226a8c89f0672c48997e8f8262ae9455bc3594112651c5190d2424548e93b26a29c2344591901662a45332eb997a0a72ccd128c345130871ac14e9195b2963b8931122325d850cd1176478988af31c668d497e8f8c321e2264b9330bd42c95a6e0578c32a2464ba8bb0c31bd0f4e44594722617e9b92d19a1f46894114e28e639311520bd43d091134cc0a544c6893514e4653948c5dd2123a42d4d02645794910a2544d8774acb283f97e3345da1e0d6918a718e5549e92d242654c497117a504a393326e4548990b23a53561)))))))
(br 132
(br 151
(br 133
(k 8 26 0xbb0990c72fe28c31cb8acea08630ea1769497747c4a54d2c60b729a5da86132a389722e548bb142274a38b50ea19c5287b16125a5b82ecb71dc27c8506393e4c80f64793e6984c92209931c2ec6f24c1765bb0e57c11e5b92e0c72ec5ba2e8981dcb712e53c6894927a50c2395b0d646c428991225e84786393e28c9b14f13234c5c8bd14650c6089b20c2442dc9d2321325c91f1132a41865a84b9524184c98226c4784c4990d12f4a7ac613247c9f11f1324484286b2ce47c8d9490bd5fca504296e2f52908f90251cbb2fc4f44a4bf24617aab8b728a1a22fc608b728a48cb89595250f)
(br 93
(k 9 31 0x9544c989191ec1c97d0ca5c4ba8a924a2b62525493929a5d4a29612dd1325a35e5844493145c5452323215232aca24a8a88994d22a5848cab2244204469511224f449a821022525090621e504a313d1171422243895250d1d17e4ec9582be5484aa5228c5591e1528b9972565dca38a19ae19c578bf1250c62a49d2328f88a89d9526648f90f2e459c9194f25644caf94d17e2a48b9a219324643c9584d0de23a2f94645c1ed131221464b81c4a327c498c717e5a89ea9204ba9e4f42ac508532542556102331e228a289523454a260ee8789c95e24c4895b0ca19c6887d10647cbd0811854742dd5f11a23e8c859d1f4f40d15948d17e4a42aa9a11d48c9489f2ce56c5f854a3e9288e8474b71ed2d0672ca9d851d2912935c650b28ca4ec3b8b722e0cab0855256a094905b92a2ac5488114645c4189321e5e9822c65342ad47282474b78b2a525dc4b83598e27c388a6b1e24c968b8a6615eb391723256c5c87d2765244183fa3e2fca5)
(br 138
(k 7 25 0x13a8cacaa189b1521fc990a923c44cb72fc47c5d0994b4518244bf25626caf0d245c13a4a49591928657c5490245c4885d23e6b82bcc322e3a847c9593d2ae4eca90ea5645b98e0992fc3591723e31c3a92a1522746b926096698b194723e5c84f49d0b951c9d88312a25c488c72561d42a47f186468928c334428c4ad3d08f11a8fa3a0f60774ac4acbf0931acbd8bd92217e8f932474af9630ea2d45593d28626c519791472dcbd)
(br 143
(k 9 25 0xa1831c488571a64495208323a638bf0bf51c27a4995219c8b87723250cc106b1264285f860b1ea082fcc70ee45c3c92b28e20c3a8ab10a528b3a36051cd33049f24650c8b9a211d24ca314309131c4a88e92646c508d1049a3a6088e9461263044acbf04950c8b8770c628d290c7564af05f14257c4f5290925f44647515d50ca88bf236494559ae1121522fc51cc72561d4a527a5c81ac89a8e3448d89110629444c992365293d23a304558731252a4495430c74ccbf0c72841232948989131c770832664982948e89131c4193d11d2a44e4a11134a43b9971563448f07728e3045488d0ea57c508935dc4cc69a2e28651831cc11a60dc3c8a51463443b93e0ce504548590aa3043291711e4ac4189110a1d49e8af0e25c8fe0c11c45f8b928a2a46389913e5a89e8a8a5228c2a5250d750c50d2d22e14a5c87512b1826883896a14a4693a0a351c3586086b24c5c98f03c8fe3b8831321325f860aae2561ac3ba2e244bd)
(k 9 31 0x2265b8c70a92fc2dc5a8c726caf889a8a12ebf8d30bf1fc56c5e5132248d8c28cea4aa786994f17b56c3f93945c13ea794b27e5049c94715756c8b90a9496111a252226bd9892a231c618bf2d294a4a57c698898fe132bf82d4b2ab65e4be97f0fe51d310813442dc8d15f58459498a9ea688da7659c595591292365d4c28136ad97f43c46d970b7564558a6952b296716553c4a52502f25bb2e27455c638878ee2842ae4da721fc6895f5ed290914fd1310f4ec999510d715744cad94f2a25d4b393b50415d44ca38bf4a49d9a69e8ad82f2b28bc8a11a29298b33a948639268993b2942f6544c48d34a48ba3a08b89d44c9894714609d1971ae4c51355c44c4f28a1ecb715762426c89926948bd88928e584b3a8217b17e899612ce528ab96728253d5111a1268e898a76061494a89592825348e92322e5fcb096734d8f0d70fe45cb396114a53c8e92328e4952d11d46427a344488b2a5228c4f4b91862d44a4af2ba4ec9d50c17e1a6498d709331c609851572764e8c7a624f44ed5f14527a5a463a86948a18fe95899a923164c4a692d09b20c4891d28e43c25663a7a18e3b8c590a584bc96729228cbd)))))
(br 139
(k 9 33 0x4cc6bac24a422ca72dc2dcb30814a44c97316622c4b8c72c22e4b721a52d4f0af214b593b113252448a0a9229e59d5712615e2352b09909929c478b91663446b9361651323a8104d72143488110d2d4a489514a43c9d08d0610a757cbd0e28f88685651f0aa5dc2e87110a14e47cd588511a528294992cc47cb907724c618618f6534a490d26234424cbd4e4d304e8a55345395256c44c5943a88512a4693b25a5544089489d0ca234991472f457d3909520c252c49662524d8bfa5621e2345baae12b57c8915f5242be25a6b8b30be99a1a0948bd2bc89abe1562a45a98534a65cc747c0be224c72c2534d330423e9c94d46414f1a6504b78b327e19cb72bea68910bd43c418a70b74b44988529625aab887ab6102a491923e8589991f13323e30c6889b12e1d4538a52762445493f2b253519252232958d30c142d1d155155504252aaa9e4fc504bd8a530a57c5baae5d41a635d295949d899a922be13951ca70b735ca793b43453c9fa160b54cc4ccd721659c4294730a5d452a9a8d8554a49570de2e4469652e635c5b88f2768d94112b43515)
(br 107
(k 9 31 0x5b92b02143b96d2dd4d28a2a48ca661a411a5394228eac853aa25244480e25ca828f82829996e23cab08d23e578504c124a6382dc465252343a91f2ec4a85848d4542ec8a8750d22828f96a09f246a989911327c578390a2624aaaae5b8a909d2fca18a8a3e136638578551fc23e6085512a54c1c4af16a112638631142a45b95116c24a4e8448f64ac2288f08fa861dca894d1562cc5a89b16e4c94224a8a81ecb71462cc9589929c50c5b8494a129a3d9711434ac479760a32844b88f2e21842689f09f264ab85b8a9224224771360fe5791517449412a23d433042d8970aa22c539152ae1764e8af15612a2ca4e96e14d6247711f2641c46096a1534f409d55cb74949f8a725647c9f0a713e57cc70a121e4d8ea0af3045396d15216e3d88f95314e4ac5d94616e26c5d8791123b84ea9a0e24793915c1125c4990ca5148a85d11f4f54109914347c9ca5a2ae2543a89b24a236494a98929693041ed3d11323d4313d0fe4943a892acaae9150ee182968a984eaba57c54cb511b4fc1d47f1234cca095509d43c1422bd3d2240f49194e2269685aa2a5b8d29482a654a562bc329330ea53457d1322a29c5583496629a5d9510a115247d2524c1424943b946224968952ce584a6851a722bcbf89f2de4fcab93317e11a2522ec5184394251c968af2a659d4310f5843585494355c2a45b51f34a4e4c492610a1f89593f18c2bc4f84faca9189e9294cc10a438b5464254948a19463a89493325aa689589593d24c9b3042ec8c85da7a2ac6390d2864cc8f05da7a554cc96b2ce51c9994315e4648688528255cb70b51572dca712b0a30b6434459671432a49197333e23ca746c1348d8b74551d)
(br 135
(k 9 30 0x2f451d1f0c110e28c5e9232d61eca383a8b52ae6e4598931590c155ca28755c4a88518b69825d892b2a2a23189297e2a25e8bba768fa3a0772ec5c8bf2262f49585da465acb09572f6534af94a2764b84949896f2ca25c179492aa2d4349424f44a8a5112474b712526423e9193a23254d1b13614523a609892fe5ac8d94d14a2649c8ab8a6844c8709d20d570731fccb82b9130c65aca688551cbf9522ca66c4e95e2a2b197e28c21cb30ea13a2044c87f1421d49b11d0f63043a86927624a4f8ce10e0af47c89989146548990ce4ac3a926157554ae94514a28ca689b272af8478991462145084296624c63cc11dc2fc6249925c24aab93d0bf51cc30bf272284a68c316626cbd023e60a8e549510a34e4bb13b07315544c599310b323d65131624a991d0215734f4c30770d6214750b32840724e8fe1420f22549e95d44cbb01c8528751ec8e96b2da5d9972ae18c518c32bc262ab8af26c5e96e948a38970ea14f2cd291762e45d4bd0ee4c45289914610a2f43a86b1861dc5c8bb2dc3455502dd3f2ce53d652ea18cad9612b2574988a52fc474ada3248c4c5492ae9e9892ba56ca59512aa53c27d451422ae5a95f0b51d446923132294a394917a13e5184cafe2523b9752d62e45d93147d0b)
(br 143
(br 141
(k 7 23 0x10b2f4549972ee59c4688314110b2f43887b0ee65c44a8e2444789d1292949d86983d852885a82a38b519c5056510b038a8e5288b10b204ab8ab23241853894a7a22ca91474e451c9c87921a454ab8852f422c4c5412444796714713a9d97e0cda522bc7b2aa4acbe9852f69495d2ea4348a9192624fc9c8916249d96711e5dc469a228242c3a89894e5c825844d550ee5b469a8e654c289524a594cb8b313a2044798709920cbb96717a42cc1)
(br 133
(k 6 25 0x9e97a2744c88f106129474a595f28634cb3a7a574968b913a28c5997313253ca48bf94910a6348e97329e28c4997150451cbd3055702493d5d4bb1225545f8a5)
(br 146
(k 8 22 0x27c51a76344c78b30b927434cc70ee0ae5387f0a316a2bc1d46086390628c598b530eb285f8e229c31c528990a52cc5785297e2745a93e12627ca90a88c727c6090224650d3f4a434c20cbf2944f8591021dc4384f98216934caf1421d44989d09f2a42a4b54a429d231a42fd7709d98e46811e2e87715e948750d20fa6096732e5dc4a5510c6234bb06394211a614af0826246886096618c2669e84698255421d7317929c6885396628ca908f08f146bd93330629c3a87f16611ec493e18e2bca508f0d12a46508f1dc3045496a2864286093b0e251c13e6098f276bd8a50ca2a4304d10f628cd30bca86152699952fd1d)
(k 9 32 0x850214872925e8a1124448910872a48c8b529c1782f4a75044a44296611429cd313a1c42e8991724ec2ec4745386891a2444288e8154429850d21dc4a94e438911a234c55a4604929c7b11d55cbd1262240ee53c7f11220cc70a75049d85e88d0fe5c834c9927c1fc5c8e20891c4b503f4653909c97631c5c89f23c2824497e07f2ae509332e25d4c798e48c27c890ae19c518b916659cd310e2f40be4f97757c57c449292bc32669a760af234bb15704748927c5e8bb262a29750fa1c4428b311d2bc5aa820ab11e59cac8a324655c5d88e91a9c8af0755e4694ab97a2cc1fc870519a69d89ca82166234551552ae4ec4757518e204716240fe31c4ec890aa2d4c295534a2ccbc93d4e427cd30d31a43a88111d2f4389295fc474b28d129e5c4ca9850ca2d43a9552525056b13b2fc24ca908d27451c3491d0de23cab8b31461462245090e18e2847f0890871fc698ea15e15e4494510a4681fd2907f504990bf5dc07f474752465049d8491a220c5997726655cbd13aa18bb95911d31c4089c97e27224d3b32a57d1930431c3188f1a620c3295729e2d431c3d8b517a20d2913e3442f51d0d34ec5f81f8a708a15c438d110616a5f94712227c8e9120fe5d89d0a70ee4285e8bb11c2a85753917627d190b323417e31c94a724acab8750d211c5389d1762344fabe2a4a5))))
(k 8 30 0x4a42dc29d292e64e42dc9fa4626ca1292292a089f92628e16e8993d1470c144c489392fd2d11328eaf84e46098e24cc794910a95814742d3f1821129589fa8215f4ac859262fca498e1dc4289d22aab85a52946c28e544aca5646c4991516e23c5989d4ec51c608b722646ca093d2162ae1534945cc3b8a9a7e4493129a1ec4798e42d29051d2931ca48a72721ec9590b2ec46a9e0a52724c45089513a11c318a90e22cc6092b2365054712530cad94f27a4c4a393b0ea9f8b32ca18c4d9531a60ee2845493148c3d9550c73041d51309b27d29095a5226c9309f4541122945a98512a4f4a68a92624ec4da525b8bb2bc2469f8971062444991515e2649584aca296513648ca72261d4858bb22a9493b0f627e42cc12f44ac2949589104284291b28e5b9512ce494bf2e64ac61a7a1c49c8d114256c2165f8a3a562ccaa9829f92d2762163a9192461825d895925232534539390f64990d22a8e8a3))))))
(br 133
(br 141
(br 95
(k 9 27 0x2146358b27a96a6e29459d0f1714ccb18a4a9e316a189a94d604a9941087a7a4d43395f4a4232a48a7282bf8a495328625e58a2a0b595f166c59334b49496d10658cbf9432a653d550aaa5a4a4a7a4e10a05e4d362d712da386a499317950ca0a5a10abf8832a649cb190f29ea3894a422be51c2ca2448516a0ea51ca525a25a264b10cfa5a9a8c14dc4196343449c97894a6a50c4ca620b310a5a4a090d2be574a88b6a66b885c52d2b4a79532c6554419212624a5731312529f8b4842943106b88771551ecc68a185c8b12921325987b4b4b5a8e2864385052d2049793f27a162908265412b4077545472862aab497d3064849f92f1492ce5449088f1625f49babe5283a93d53c1fc698c9a1a60d270598a4a6a488852ca29497a320a88b3264b995f5553113729e5aca3a1e24e34c9a98327e50d2947c2ceb892728e4b4b089fa8663cb990f1125a43b8a694a1fc868b12628e85485692e11c4dcb52520d11ad2729e26e27e418c329c25d2f0ad254878978fe26e34cb70214974f43c8ad0d24c4b31352940f62cd3727e43c8e92926a06c5a9272c41fc4554715a54c4a97114e20c9f898a5e58c878549624a4a793228205328e2cd3719d29c618975944a9870b95c45899108e2d4419212520a92d51d13d1fcb194f50c51c504688992444387928625a4596929e4c420ca70d32a487853a5224e4c4b547c2d424e3f8a6a6e4888b12a132244b11491223a8588b216a5384c8a71e4244b914728653c989062dc8e963434bd)
(br 151
(k 6 18 0xd318619c4891728e5fcc343c2317a1ec30c6303b25c398d323e51c16e61a2a48d370c314c4988f8fe1ac41927)
(k 9 31 0x51c9b8b12c2524c78c329a1660ce5248508547ca74dca88504d12e65852d0b3174554a34349182151f4841461a6a397347ca485d29a58490a6a0ce1fd1514726a30cb794d2462ae9690626e389290952524d45e8712a65bd311730bd1065cc548b147c698911ec1a630cb29351422555524653491102234549150ca538b112153c53c8fa624a45191e15547cb89374fc23e54c1628f8988b12c2af94f11f4a4a3aaa1229f8a38f653a4e0baaaa5e842a5a454245352c24a49f85891e25a9b94d4f41552f51f2de1fc6193f11f26e264298b50ca1dc69a4e1864786721c08f0ce9895f29d6315113d11e9f95725a63cb79292e68e88f94117a28c4a87915258ca992324e19f29cb29275249993f16a30ca691523a33a9885384c99a294508bd1461714b51f22a2d461807d1f1dc29d8712a08f29c2f4dc45c588a5132a78b32b46084dd5729a574af89d2924a44c9730ae1325697713745c2cca929e25c3b85994a29e5e8568c12c430d210b32d44dc4c4c32e42cccd43c534b298f3025bca89672e63048f8b50d61fc3b8cd14e20c47d3f2be4c49192919758ca993325a03aa6e8788730e584b794d16a48c969332a625d3546411e195371651312849492343c5246711759cb894127e614b08891492b411e304a08b50c21a4b998f474850429493364fc6992153cbb91526a2f4a08b52665ac5351d2ce5cd3d2a611d29a5ccc58672a2574a48b526a2645e94f27a43d3755c0d68ea4e186b18a7a8e07523a61c4a84f0de0ee668c117a5cd374341a68e9352424c45a86719a22c37889186584a386693114a2cc9f9412524854f0fe23ca701a5490ee87a321a69696e0bd0d12fe26eaf8ea26a4c88fa825b451c8305f2b43794f22a46494847cb90fa33456ae223c2b53f29a584344909224c48e866986538c112e58d43)))
(br 151
(br 95
(k 8 25 0x3588f115514a3894aaa50c2b4ad1065295b0a51a42b5191222e2948464750d61dc9f0c12ec61d410b750c2644889f1062ecb924e51d2d05c95914a968b2a662ec3493f28e5549394121e5156712953c10a5652d16a2a44b5190ee5d4b08b929a244569154f44646185d93e20ca394519943c13e9490f4f44a543524464244294264954645c5151374a46455508e2324f830c5b2c21a53d1455042dcb924e51d2d2c413e26c2e49912e31c548b514a2ec60a324f4cd94721e555350a54844a4698754c414351c2b29b9353265dca191e3452d12d14a5d8a2a621bc3b823c63976214698b528a948a393e0d351c8314759c5052147c15a9894f23e5242385713115a524670ee4dc1fcb709928630c9994f17944c2b81ed131fc5b94925c9e85b8ea16249d2921e484bd)
(k 9 31 0x87a1e9893d14b4644294522a504c7a6e4798651cab92d0bb1dc2924bab658cc99232661fc4a4a78a544c6991f03452d47c1724d4a2a3e2d4448a91a623c618c12645285696223e2c53d2424542c428d2d464514898d318658c99a525344b93e16343c6694f14644c9b1311291869b9132f456c89a4e50c4b40e65693d1621fcc31464cc34d192c619c6689693326c30d0f1820a326c9997a1a6554554c327e58c998d611e17a5685b0d6a1896843d494dc8c8a4a9e286998b522e2f4bb0989492aa59c939870fe25c2d85f08e1dd4f27c48d47012cc32b64fc5a89f1762f4518772c659db329e4cc9a99324e1aca397122e48d5703aa522641d49e85d95a968a916a12e5e88d14f1fc2d42981a47534c950bd1328a85a91211e1d4b905915a13caa88926249c3587f1322e4770989763383a93615a2e4449452824c41bcbb33423cc11291322f48516512e1fcaba8e19a12e5da3225a264428b5136284a79332324c44b86b27d132dc25210a2f4ad2b29b8c592727e5755b0fe24c528a129a4d4a482e51725259ca08570fe22e3599b1a64cd2d12311726d3114358c9083349912d2921dcad2528c8568d31592524c49e8b51d43fa3e31614225d430fa45c5a8949264ccb19760ee4554711923e60824d1f2461bc998c327c2ec1763bb0a50c4a53d0ca09f1323a9361369885dac22aa2944098d2fe584b888517215ca28611762d4a08a911a0d65e93d1125685a88f12d2b4449221322b498a3e1126083ba8e1324b45e8610fa4a42f4b509924c10a568ce8a88a92d1172951944cc7))
(br 96
(br 176
(k 7 27 0xc343d3727e2eca995d0ab91e2ed172824f49994715a20c4d94921a4988993e48c938b71310ba57cbe94f29a54cb895d14d4349f85651d13a574b890d1722243491a4f4a494217627c9e88315a57c938c74b415a9689523a5f89381ac3f96e2844988315a1864fa3a2665f8a389f2642652d2924285f84f8bf4b4638ad21e4c4650ad2be2c45d83f96653cbd)
(k 9 32 0x1a29489485488d4744c9425044dd19034ca14dd170a14342c54909916c26cbd0bd27e8989ba5a09b89916a5256d22e879991a65045e95321a4cc969472264982854712d4fc2b4bd2ca52411e28a508bd25a8e9471329b89babe2269398e10f24c9197122e4b53509b22e4184fd2d11d25a9b842a8e43c9e9310aa2d4a49352fc15a9689992d1628e8a48fe2cc4349a8968a92965145886391e8e8691662651f043a3a5088c831d654756311d1624c43494d2522144c90608925a8e8a115a57c9b11d30c5181d52911d4b427a9f942524a296e11d2b43a9292d22643f8c31462cc4197a1374cc6888715a23ea084cc9d1a4468a308f2841d4c317a5d94f50c4d424c0ea5cc6886f326174b68939322929a8d327c5da3e2dcb1a5226c5cc5ba6e14f10f0d121d1f2a6252938b71864f87d11f0c329e8788531a614ba88fa8a5fc3e91e26e4c96328e3482cd290938834a4b893e11e6194d2c415d23cbc94b28a1f4519534a4a688796229e4d97f2ce49cb18ad28e2152313523408a8f93d2fa24cc688d06f2eca39352c62b44d9375044dd3312310623c2d4930c21063794514634c2b25aca59472d25151f2cc4294d18615a9b827d3d2dc23e4fa4e15b43c9b0d11f42528f9595044f44da664351d17a0d1474a297115a58ca393329a2ec4781fa6e26c498bd2ba24e4cd0d44c47c689672e25cc4191d2c62b44d8b9a6e9685b94f2922b44988323e1bd1717a50ae25a4b526c3ca3a624bc894ab230a3e91711d534ae84da8a2e423ca908f2344dc4f12927a47cac88d2ca5e45c84b504a48a0a1a1522d53513257c47c8993e23a968a3ae621a3285a91717222e4394911a30c3095a11e45c4dac61123798e11318e28a9491e11e5695f17a28e278b313228c4194f50d57))
(br 91
(br 166
(k 9 39 0x1171551572525651d08b2d4a8894ad2264aea6e16f55d450ac89955d0d14f6440f2bcac20bf2b21e48790aa38ab82aeb88f25645f8b507a104e094f2c29b8994fc23a27d5721aa083b8ad13a2ec7105a8c5aca94a7a12921e5d4810790fe52a922c41a62ccb083597e164b996f4744f87f29243ca917108b524638d32b22c4a095128a55cb919927e61cb18a4a525cca7a8627a908ada6226e4c41d50d1361571d4988d3554264ad27a262908948c71fc2b46387f28e938599294fc434618c727c2c226e3c95b27a4c4d32a215123c26d3f06b2a4b3943171184c716f49c5d89f4741765145696114648c9093130d0f0bb21e2b4aa93f13e49c3588710a2644d83b98e5a84fc5329e34cb1894ab659c5992313350cb892121aa49422ae2ec9b90f4d417507552d3727a428cd18e58cae92327e4c45d9352422c4a8a3208e23a2e817656579294b09710792322e4ad13a5242322d89d1361fcb10bb4d414a9ba525040752b555264574b394358d3f08989d4fc9f1551a64dc539422ce2e29b9512e656c9494924eab83a88f4c44c5470ee968568a91362953f32226e2c94b2a249c398a3474b08a116656cb989face58c4f54713f44c26e8ea4614ea284753728ea18b92924d422c474b8a7e574a085f0fe58cab8a312e51c50a5a09e97e9fa421361fc8ea6202d4bf4749893514651c59a6eb780c25c9290ce29454a7e6384d89ba2655cb78772ce4c4a58972b65cc59a2e2424a4ad95d28a1fcab9712c645c2b53f53c4c45c85914258c918a922e2cd0f016a408ee9b8872864fc3f82354f29cbb0791490a72e4b88ea5143394108d4745aa1a17e06b4c4ad264bd)
(k 9 33 0x61cad2525649a8b2a3a52cd782f51d34ecf85f8c31462f8cd1132ca2ca484ad07118130e2f4388ad1622aabca6e544899591714651d4fc56454553075434b895d19ac688e89e9372325694b0472d43789691e25ca08c30f616cc709ea3a23a898fe1291862cc3f93d0ea9f95315959c4e8a72c2264ae89ea5a4848694208711e285372ec4b4cf8bf5cc25a9b99333e574bf9151335545e90d2424d43fa9211d5acac9350a74cc4c9292ba464a48bb58c15a8a8595374745185da4627e599b72c64856f0ad53c555b32d2564ae9531a69b97509ea529f8598ce1864f8b513d1295549b2ce5842664b5375444b443d552a62ccba9612ce56c4fa92252a284fcbb50c4dd410478c34a49e98332659ca199b2824cd3514358c5692309b0c3099943554a297526a26c892b25841369f8a32e654c668a54a423c4f1295045a89697a2a64a50f1992b25a4949ab16ab78a94dc4f89992710e5ac479668e84b53717654c9196728649c4cd6f17a27d1522e0de5fc3099f18f34c5893d2a258c4e92312e09b25a8e8b92a648cae9451325845c48eab254415a96a820ea9e84f4fc4fc9994106e2d4bb0a91325e8b58b94545454f24e2e25cc4b94f2664a49f44c4b434c4f45e8b53124b4aa94308f2b43789b16228444a7e5851d29e26e3b82aa94a6e53c9aa92454b192717f27ca70a49175548a9412fe26649c8ba3a19c29e9b8c712a204544a128627cbb09f4b42ecbd435571371320a9474b49452ba4cc4c8b393f21a5149a9534dc598a324625ca097a0baa4856b0653d3102fcbd1314b4a48439664f4265132ae28491a8665425a5f93f5c49087713e26a9394f22e43d47))
(br 135
(k 5 12 0xbb1262ed191424849195b23c5f8b9052986a489909327a5e957)
(br 75
(k 7 28 0x49d1305f87ead97324250c29c47a5a49c5394722a0628e97114d504bf22e1cc51a6e4f44b4afab213750ca91431462a49894528256c9e9210bf51c93a922d44485e8ee099534a39271464f45a87b284ad0909172f4a493313254486935252a78930a11164f8a6aae13c3787f)
(br 81
(k 7 22 0xa792d2f44290d19a4a48e8b2a3210a6889683a8cd5d5351472642e41d4bb2440fa5e92a2a24740796a23a5c54547c22cd31865385eac217621429c9d1621bc5c87f19a24e52c9b86f10a335750bb14210e688a51722645e9470b54dca4ad627a4a4868bb26e54c8aaae34cb09660872ec474752522c4428b923c49877)
(k 9 31 0x51c9face25a474d594e27eb297345ca98638f60bd4fd7f2b2232a48b528210a9e8538bd4c466d511195bc91a6e11e418968ee14e4f94f15b2b220ca494f2aa26c4dc4fa6293845ca714a4fd2111902ecac91e63a5a51c988bd2be53d131661554845ac51453a3264ca39210f696848a624cca085052d2322f51316a0ba2f4a39412aa17a988a913a2d44f94f264152b285d3225644f9132822d426e96a328e84b48ea6e5e490ae65f84747528a2263589f0c74849e88e95252427d5b0f62cca79421711334dd1911260c5a86711d5fc4753d12d57c4c94117a2fe14eb884fc8b1a25e97a2fc5c95f2b22c4bb11a17a5285c5af08651496b0a2e24c829c329514f4308bb19a6145c9372d44745fa820a528a8caba5251f06710e4f44197716a8985c45c9592928fa8e09d2fcc889f88b22422c4e90e1126685f0ba48c689334844745e88ea5a6184dc8997a9882f57f28eb789b830a3e5984740dd372425f88d10e4789b14226e514b095127a17a918b2ab221c4dca117257c11290a8e2462fd1313727aa095d29214e4ccac941292484a3a6222647c5053d17621c1d48f1024752d042a9a27e8ea3209e953474428472045d8a70c21ec3a8b92be26ca496a2320c24f51d085234a08bd28e618988b28614649931c5c4b285fa8230c5989b11e0bb47cbd29a59c998a1262a7a8611e26e8c8991222a4ad8b524c4fc5fc6388d2aa4f4528b11665745ea3e44c4fd3314129a69c9ea6e25a18e9b8f211e5c8ca8b926423d8f17157c47d6f0ee27ca491729e49d5714102fe5e8b92fca59455945a92311e9b854a3a2342f53d1122c4ab91930656515))))))))
(br 135
(br 138
(k 9 36 0x9d2dc13d2dc752143f8790af2c44888d16623cba8bb09aaae5788112221c5195323a5e4a39294dc2490d2622d4598832566184bcb116c11e2dc44962b086b92f0fa1a45f89b09b274674950bf214b08b30f22444797511a3b85795216e23cb91350c32fc5c96725644c5a89f34426e6183184b98665c2fd2b13e26d2f0c34d44a4d108558454caf16359c564419611621cd5b13151cc18589612cc2bc7f0bf15155c4bd4716663cc097517258434a261a2519232d64c9730d712930c91a9207f1460ee25d130bf4dc9e8850ea2dc2ba5e0fe1d44c8bf26c5d8b32f426e256618bb4bd1711611e28c1764e96e13a6185da325146885f8a29a26045d8fe15e5942bcbb2a428a4c93616e146a592b1064dc4788b12e1f45d9190af2a4a29ae9282bcc3047a5e5d88b0fe21c4b83a93e5cc2c55b2b211e8e828d252a45a8850772f42f5131362cc9305786196e2a4bf1721845d8b324635caf89b11a0d74751708ba5e58857a5618645cbd292131316214af89b22659c468d71764f5594646888b24a5691f)
(br 143
(br 141
(k 8 23 0xb3021c3d9472945a8419329a8851022c48988766d13356548b30ce1dc2ccd70ea1471123daa214a4183f962948ad0b30fe8c97e24c2fc494af2320b144c498b30aa1523458907b5b42bd5f0ee16a23849a32948598c4a26389822ae53caf858a762ca5a89114a51ca304c83791e28c578934d42396d15263caf9720b513266cb29474d4cd0cd0608d12bc1a4b31621468ca6abb85189a9665746694f2fa3448d113089a8e5f977166234868a30714ecbd)
(br 146
(k 9 31 0x173060952b88d78ab9870e2554379a72bad9828ca90fed187731e2a26b851a8e215290a883b98294b2e1465dca39a718c2b459c9f9852ba53cad84085d2d629494ae21ec5caa2215130d728ec98a58b922651d830750b2a526086b8ba1a45286310a2b4668b517260d230608d11711d52914a4f45f95715a2e59503f91e22c2ec13e608439a251c69087224305230ae5486090e5487929e1943f8750f62843b88b28e15c428d12045443b84f8d22884793a1525685d96a126318b919a1372a45a89f27a6543b9472fc12655c8f1722ec669470b9214a50930fe6baf606884f97e548518a911e24cc48af1fc5aa525dc5c8cd26410e0ee15e27d131062cc519971266086310a176569834744e99519a2e44c91a16a10e4fa4e17223c1232926097222ca387d24e28c132609124849f25224649ca90518f649cd196526e4fc8e8a911a6b85194a30627cbf03b9462fc8708f1122745309f182668b2841838946919272d41fc6309b9a24a441887033ae61fc9b97e3347301dc9d23c1987f15728c5c8b50a32a4218531062fca39371ae2bc528632ec30a5dc3991d3763341984e90e2d4548a51321822198b10614c938d755c9094726e2fd7b0224c10872ec8f28e20c6b9262cd35)
(k 8 28 0x2f6aa9272d6614b38a7a925c44690d09f1d4549712ec518af1124dc4397b09943428c5796a1a2af846aee51c13a3a9912ca26454b0609927d6b09d2cc4a4598a92c41c4bd8d12fd3515f26a234a3a7a27a4c51317a11256c6c5132964c45e959162654b59692da11293a3a2564984d4a305ac7f2524d44997a1d49510a4644f8a116a1ac4184c99a0672bc9b9572761ac668b51625985c8cd2241724c9232524744288b35c1e4bb11d0d12ec498b119a4786b8b50d112926417d1d17a2d49d8b128c4786b0478b64188e9472cc35c2764f9a25d88e9a344c4a57904d4948992be688b51621fc6bb469198213b49c9a95109944c8e949176344398b32fd390344a8a3a5e49389530a5245ad5928a51c3448d2622c45e95f1325553929e5742ed23242274ad)))
(br 93
(br 96
(k 9 32 0x13e34427c9d92528e255351a21f48d252252518a7ada464275490a21743f8ad1dc18c4394713527cac95b12f08724aab95b2c2548d20ea03da9e3449d2ea514b28a921a51d230c644c598a315a1f88c94d15a57c5493b2041130772ccd11515a43787d146ab8632524643f8a94742a23baf20a94a51704494d23a254d71520c2479132dc4ec8b8a313445c4ec6915a2dc4f84326e14c51ad613e2dcc315115224a0da18c4e8ea5141fc451062cc9583a9ae948b891a11a4754d08d3442347d0b745c27c5ba1a5b42b23aabe0fa45c418ba2524a94226a11e20d3b06945c8990d146254b111d1254d44bc630a14ec23c872b211e24a89863166948439a211a2882854f17423a5b93d0ae21c2f94730c2a44695a1130ee17cb891949430c599a21bc3f8b727c1d4951230c6254899572c4252619315ac56c958b70f6224478751624a461a2e57823214d172cc89892846aa24a48696d1294649e83891d184ac8cf9314d42048b8fa2544d4b12e64ecd71171315942796d26a254b993b2ae2b8a583f27628c9590e25245cb996b11756c9d92f0b29aea989516244d3712915e5dc38894a7a474b392f22e1fcc328e0ae11c9893d23228cbc88991e2c4af85112a4ecb586f27c9311716e2b4548a30be4bcb58d118620cbd)
(br 91
(k 9 26 0xb5a52284c313148c61a5207a508948a621ca28cd4944689184e92330c549590de9e91e28c4955312929424a94a3a51c28e47454863494c1ab629a5a89481d4928de65c22942574494a928e0408a64a4a110e51c27c77474668274532941534a4772d416a508a556458a261514745895927a56c8c94929e2d4ad02289496a2a41144e9424488e91a584ac851129534af89496218728ea98b12ba564b295a24a0791dc4ba3a9b855d2330614c8f0c630ca48aba6a3588c84484953d4a48ca262c4c992326a0752aa46494a2652cc998f534518512925ac618632be9782d53712930c8c8aba5e4e53b13725218cb593f2c22c49c92a0b21e41d43c8b111250855d7330a465290ada4a4f44d01e4a14a54f129094a4a3c8631623481fc534fc54424a3d8492321745486927e1ac43a5216a448ad11e25423cb1524151224774d412506f0ed4f48c5b08991e2b44949d2b610c3189511257814654d1d2524649f96a5ac4688f4ecd709509caa24a49084b0c25343c87310e19452a262a44687f27e2bc5189715a5e89185313135d17)
(k 9 32 0x23234405d4a4a92b64994f13e48ca482cc3c86d09a5487f1a48f129344318cd0ea2944b8948af1dc5a8948812844d454863235250a34e4b6897abe1ae56c43050a2648c599792b24649a88d0a12e4b593904f942a793b12a16a12eab9812e614a2ae2d4978812ca234931523121ae8e88d2ee508b94944a492a9216a5753b10e008a2e94a9293923a1d44a8ee2565a88d11e2a49f06ba4a18c2587d2b617c4bc8329e2cc9b8950de2345c8a110ca30a308f284d11251254749d88716c44c9b92f2b24a49c85108d2844a96b29e2cc9d95e0fa5889a97730661cab9672d654c9191d0d62d45287f13e4ac4b986a884949485454b2420ea91849a5222466c4f55729225c3e96f1a4289651229a91e1130fa3494f29a5544a8d12a42d5591292044a53b06b8ee5296d2be2c43193a077544bd0498d25744691d1a22cc23a92a2628421d3712930c285391624ed3f13712f49456c3448d1524dc978494a9534345192da25e1e4579394ec2ca6b93916a24a8c84315e4ec931868e84e52523a1e4b68952925649094f2765295f0b32f4464b12b42cc1292a43453128a13c978752ae92824c5991a4942c49292f2568c93f14d2f44e95a4dd5b0934d43d8c314f48c9ca2e1462344995d2922c490811a9295a548bd2761f45a8c329e45caf90d09529a2ae44c978692344e92e48c9487f26a27d47)))
(br 88
(k 9 30 0x51cb726e20c46827a329d8bd14224c5185f89111e55c8e96615e6b846d4d12255cad8d71524e4990b526c2d48c8a92e261cca88f0fa485130c332a9589d9492724852309daa256c5489b2aa2b48993f2324ad5d13701868c9970fe51c548f65793b11d13cabaa21a4aa8a128a2f4a49214bc23a9b9271372cc6b92b2466c448c9591d126c388e92714626c4992322c9795d2424653513702da3257c5495517a4d4c989ca429d96524e55ca695315126a9191311956d4f034986464c330ca4ac62e4aaaea1265989d0c15e4465830b557c4645b092232308ac97955c1668c8b52922a49a88c98235d4d0a958424cad0a69865086097a276908aa82265ba3abca721ae2f4950a2a321869a88a11923a6185b9ae0c3464c108328c6f0c334658ccd95f30654c909472aa44c939570fea786b94f48c2ca8c94912f4e42495715a5655d4f411b2cc9395b434908891721ec5e8ad15e3051709b86513635c8b889126978a10aa12e3f8898ce136af89f06b932668a892f27653c8b89f49c53535055226478c798b4642fcb30a35244ac9b9861494649d85f97a2bc5188c9861168ea3611e2844f8b313630caf9270c319a51a7a09935c6194904798628c4dcaf2e61469a945624918b3153142a688b0d746c14255d3727646caa94553c2845aa7a27a09b28caf4e42bc4ca265b89e84e9571a42cc4588330c9596b1462ae4989aa8a18697824c918a35244a8991164d8aba4e25e8c88c8bf1168e88c93d256a68498fe24624c9593e44c24c339131130c69b89b9520ca5b8225574f45347f14922c5cc95986226a386b88f45c27aa6a3227a2d48c92b22e8d95e0692249d97926a49d39055c9b1f4bd30529)
(br 68
(k 9 34 0x9b8609890c1265132b61a245d2b0c123c398830d127c2dc9d0d728c54c398830fa674bc89f11e344a8a3a25c22626d3725627c9e99a16e514688a326a45c4b8a149c4dc1ad3530c27aa995d51c204a917116e4dc9593f2a65749a8731865f82a5133224fc8b99d2943043048503c96e508609a20924f8970851ae518509862ae4d52b1451a225c8b95d14a24654ca789b35c56ca30c14ac9e8bf18629eaf9352bc2842dc850f266a722725e4ad8a12d644c4d8b51524981ac6189b95e56c4e8930b728c30c991a227c4b86197e20c9587d0a52a41c53955d3b1370750b54d4c11465b440830cc15145495d14aa49190308530e651c579531461dc554b50c32fc2d4d72dc3e8a909b3444c88ba5623a3f86089b9865ad5105aa3a23aa99512928c86746182796e9d93927a3355d13d49c2fc95a8a2ae574b289f11e15555cb29452643053d13d3445752b12689a5e16e294524ab96527a304cd0fe5ac2d99d15e45c6883597e30c2926b91e0d74f4a8a9e2322fd790b72145089a8959ae2fc3f95f554499470691ae63cc084299a1f45b4c10c157c6891912689810a5297e344a9068a7a1f4498aaa8e5e48b8a31868ea361692dc9d0d66048e94523204b5eccd126544ad8669a24785796a2ae3e8618be5e41fca108f27c30c4309326c5185d28e2ae23ca39490fe48ca987111625c8c89315e5444f92b1dc27c8309f0e620c458870b61a4319552322bc4287112626d1306d0312a622c428af1462744f96e17b26d4919a1421ac990a11fc388d1057b029a857a5609f29255475544474450a31328c84ca8a35e4089a8fa608a906314a1ec6889918210a5a9450a55448e9810851f4295191195e44f4a9047152186479792bc4197e92a5224a4690d)
(br 95
(k 8 24 0xbd8548478d62ae6195e4ac3184fa921862384c9824f4264a9a4e28e3056d12719c25e578fe0d24d86095d2d62c62cca391315b54cc1a4a1c427c991134bc6196e94811e5ca4a034986928ab932564b68a529a69c29e92aa69484f44a5571ae4dd252da264a696e5841574c52946c4883c93d182564b68a793251c48961594958a9a5e9a8978e22a41ac6515356c1f4c12da949b513d20430d6b0b71825945713749c4bca50c626a959752c2534a3a7625e2dd2102944dd5512a53cacaae52cd782a69295955d493062aea387f09b0c69e8525651944952b4a4908548872bc4f53b2145690d)
(br 173
(k 8 27 0x45c2aebd9172325249595319a9288b8ba272429470ea11e1a43e88b8ba1d48c93d2bc4582b96a1514945a93e6089594625c039664b68204d7166ab83492e27c2648f1166144a96e5445a866a7616e508a68e20d25492b15713e2dc3192f10616a8984c9460d25093b3042cc609a2125594328850ea2d45189724c136a695e4e87710a2f65988f132545252761f44589716a644388a12564644f8a915e10a334d128a4749c94a2a63042393d2fe1dc5197a9488d)
(br 107
(k 8 33 0x4085993624a3f87d26a15e1e939304508608d201e2542e95215c3886516b1ec5948f13d22c4b95d028475594c49691525242893b08a66d3109193512a1dc389752d2585cf2a634894b525b44a5590e65bcb701ecb70ae144a9a5251894926182468255292ba11e4c99a2144b8468949261f45a8a3132598ad02dca9a6a28c56a4a5ccaa95916a5744297204c5251dc10e154772d45bc4da5e3341ec5b0fa9488d09b1a44b89312a2529d8949522b4429020ea4d52121a4e8928a91428e8102518650f22cc4187d1264e88f0e244c4b8af1524ac8e9191424e4a5)
(k 9 40 0xc30c11770a4a52564a683b0a65445095730c3996316f1250694a466c93129304c34dc53ca31a22e653d671522b48f08d27c3048121a4e8518be20c0b9304289892da57c938791421a49d152234688c30c346c56a5609d14d2dca792328a4349c8ad172aba2616a2ae5b9322922322544f89703596e0428d6618e20e2498951524ea521734a47f1131743b8b911a578a78479a22dc899270ee3344a9191062845494a02dd2f06915e4983e95310e4c88313e60a522e42bc8d09d1d44a4d10aa99a528948fe4d82a4af08b92f13755d7b0ca5b49b27628c8d9510fe2944b8c347426c3e88527211c9e85923628c3b8a118620cbd08d2b20d206b25e214b70966087329a24c9d12e204a291d0508d24d91e10c2285d0348a113625c9d1d493811e5b982668a51460b7274348a51423b84e94f1162944288115230cb50549828c8951a227c2744792728a4e4459512322a5130264930ea2948c8a11a29b94f06b2dc5a8772bc05723c5793a2944a9190be1ac5489f1a228c2788724e26c7f0c120c1368997a9490d2ceb285b85e89d0af27a2dcc111a6049ca2628c6185b94a59424d3523a434b3a8e13b2424689da8e2a44ecd12aa2545088515e2d4a4855c27ca3a4a6084ea360e29a88701ca4a1941a55709b186a68712dc1a4608fa13e8e857c9d2bc1fcae92a1025085795209f304b505793a46c9908128c0e24c9a216e4dd271354e427251cc111e45c5d09929e23c689270b719c9593906b27c8c91310e52838861a7246cbd4a4b3)))))))))
(br 139
(k 9 29 0x9a8cd0fe1625e8c71a223e3a822c3fa3eac89aafa15e388398b12244658d13b49c2c69998626c9284daf24c826aa38bfada4dc9591327617a29c3fa6611c2a8448e22ae4da7234d4108547447ca5aca12e2ea2bca724a1626b84c98e26c699192925954d03fa4ead89393a2ec276b998528e57c579130af56c2665883a9765082cd4753c5245da3226c30c5d8d3224614850b895928256d4929c53c27299b0a1cc698af2e626c8997a12a2ec4ed3310a14e5e8990bb2842ec89584276524b98b324eada4a13929c3a9712b24644d8bd2c227499a5a02945c9312d226c5093a998d35349a8bd28a2c434d1d16953c5788925a2624949992d2ed6508f04cc79112ad97657c598d328eab96e11f29c3b8c31665fc508b5102047cc74d4598bd0892bc254b14e4a687713629c619652644691913a56c5d92624a5fcb78d326a4ac8f9752d657cac8b117a8a8ab8958a12ca4dc469862dc4ac770cd2c45a825ca72f419a5b8de20c23d7315616e1322dd730914ac41966166694cb93b26e5ecb68630f61c4b188d0ee2749588353c0a68fea78d12ae60ca749c59c9584c91a0fe5c8b51a21745988515618c388b72bc1412dc08f172b783f1624e92b5b53307f53c9698f1232bc5585894f2d4d712b09d2cc4097b2da2ac9383f94e282bb8a091a594418b10de2dc2045c8b135c2826891e11a23c5385396e2f4d185b9664acc34544ac2dd33099a5624c578b12463f8830de55ca787b34d1b1352261ae56c558a108944c9c97620c5144091e16e2f86f12b1028c89d06b9195bc9b86bb2e56c2cdaf1971eca08bd2264acaba6629a474a089d9192c4ab91b126bf8276524d7275270b721c638d308f07f35c9b0b71365340725fd3326a4dc9587b2d62d48d95724c55d1310e31c478a109616e2c4a691b2745eabe15516a22c47abe0b1515351354744756b08995e2cc4195659450844a4a34c4089d47cc1)
(br 145
(k 9 28 0x4dd2719aa784494229ec792d1a259cb0899a3a31cab8af050cc72648aa4a2a23794e0b717a4dca6a8e898c10cd2744d4a7857a8e4f8a893607f18ea386f13e26c8990614e47814f46c8e93329d272440a891e2845e8952dc90892a2a2a2a184a8be2f2898a79412ba484a1ab211253c5289524a23ca717216e8c84947728d372c220c3f89f2ec53d6325608d1464b48d95e0fc2d86924e23613260ca28a50fa2ec4d8a32bc46ccd0e22aeb089f2be0a3b3e5ba9a31c27c96828246a8a4d4ae85523a5783f3055105b86f13e49ca69191365885b13a15e8d96a15e2a22dd2d29c55c5b8ee0af2ec2bca687753c4785b9324ec4da4a19a2d4959252141722c45289119a5243a973112a78630fe5fc0992824d4264bf94f2e41d5492755709d51c5587f09d1352c2a7a5a2921c44a8ab334274b52dc2c49b18e16e494bb0b914a429370ab9322c44491d18e2ac9da4e27610ab0abe0b72148e94135e4d4af88929c10ab69350ee2ad1b0694653304f95f25a5b8890ea1e4518910fe16e584af0b75d4c78bb0b949463a2a6b81995046b91a5d45a9a92ba0bb2566a4c68d70e251c5aaaea89821d4a48a509aaae2bcc697f27659cba97b25a624a2866a8e524a58294668fe3444783fa6a09d23cbb0990772e4d7046932608bb8c169c6347154431d5d18934d250928c10c6214348991a6a090211e146698d72c43044892b18e2e4bd0a319a304a086310a31cb689547424a5155114e35c4898516a214529125bc4c86529e5fc689495045451d2ba594b695f2ea2f57912b165475190a710e2d45d8715651f)
(br 142
(k 9 28 0x5a8c31422353b19a5b95b1125649b89b49c5e8832560d326a2844697f46c2dc2dc892725448d85f97a9395923216e5894e1626b85895e1c425635cb128c4e45e98226e478ad95928617a589252324e4478c12e62bc7f12731c545130c12325949d8af1462c48d9260894acb297914225cac94323223c5b8bd14e27c639761a22043e88b1392d4578638bb0a129c519270e214a5985599a2d5250a31642fc69068ae6205190c71a6204388929662444a82fd392565c4a09731025b4b523224c850d09792ce245392f40bd51ca713e174958812c42242265d8b309228c224a108b2bc6b9652341fc8508725426a6887d11628a49421c6888b27c368c71ae2148d12a11a1088a1a28c82bc6b8ba1e48c89da6627cb28d113b4949316a0d12b6448b51664cc3e8851421fca59552ca49c49c4398d2d6b48791a6348a29252324082cc2d9374ecb109a97511e345391462724f92516a204348a897e624aa8a22725e9822865cc3b8d113e15e248b50812ec958d75651f)
(br 137
(k 0 0 0x0)
(br 157
(k 9 32 0x6f16217a2ce50cac8c32fe56c4387713e1c49914d16aa2a8e4849c835a6a534bf1ae56cb117a2842fc772dc2fc8314346c26a16cb114250c8914d21468a4e162a78b896326a27cac94d28656d190ac9a332e58c1862c43c89f49d7f1125c49a8571a2574999732825fa2a15153c8f0a78589432fc6997f2321c4b996310a49d1b28211e6b8c12b6565370911ae1ae234a99392ae34cb128e60caf0b31ae16e5794f2865181474ccbc94d2742785f0de204469212fa6a49ba4e2ae4798f28220ca19892722bca7a4a0b129e5055129a4dc2b89d0e221492860a8e9585892624e6381165f8b30f228c668714e4544c730e34c5aca08b11026086397a13e2fc872ca139224939190a32ca9a9592ea0c634cb120c34c910359734e46387717e2cc28c911a657863cbc9371a24c89f10e1c4639651d414626a4ca7213eb5883102564b28751622fc9b91e18211a304b29494d40308ce479121d4a510213e52c639452642652749450c5454128a2c4a392124e95849489018e6994a9288d1464dd410a0a7250cc110e204850bd13e8a89c89ca6a28c27246982272239491391542d69aa3230693858ab2282428812ca1d4d716518250ca097512523c295792b22c44cc992742cc1544c97e28c4e84288f11c3884ccbf29e698274bf15c50c4791a17ea384c90e28434d7d16a2ca6683a9a224c4d446982272115544d717ea08234932f51b47c4e40c15046891a494a48631334649b8bf47c53d61102182ab9592ca2f43054d12e0c62354318e2dcbb)
(br 143
(k 9 23 0x3f99a11a0fe2a29c97a2ac588771061666694614610e6693e0cd1c43d87f15e2c4d184c966234d70d714e5d8538a8ad6638a78d115e1e44f96b2a22c45997e05c99a5dc5f8a798e2cd39176478148af87e6983f8a287e99855051aaa29e55c68452ab65acdaa722d656d71302272a484189309f2642bc5d96614e2aca309935c132c597751c60446af634d5108d13211e1549f0f62d423c7108f31ca48d74cd2508d09c91964cd39371452cc4697511e4c8438f634c62c468c7176554969812b25148a89d2caa186696235827c8d34a2d42ad2506893e3483105a0fa1f81fc9d2642ac19c992922ec2391908934c5b0ab1c45cd370d309d494bf0ab0ee2d42346921c1fc43a860fe2ac2e48d31c1265586886b264af0a2aca2c49996b2a25e9822f4d68b53365cc2f4234a719c3b8830a721ca4b1649c5984cada5942f4d30a317a5885199a302608cd9671820f6265433024dc5883d8e64642653316634cbf17116221c66838b12494608669324e44691e08f5c49c9470479a21eca711a4ac5884c97a20c23ccd0a74642bc87182bb84184c96618c8c9392921063d8b594608e2343899715e2ac3193951c2cd2b09914e1c53335d1b)
(k 8 26 0x454a394d11a1c4518bf1ae5a4a89a32de9b81ac3b8b51a635d371d4b996e22a479532668d96124a4e428e17e0ea3b94d25658d3326e4e45395f1466b9432b6ab8968fe2664f86184f9970bf5440f2cf96f29aa4a664acb595f1394b429c7b26e2568d857d5130e6545acd72b627cb78b5266534b10e21ae13295a2a30e1dc5a89c96e5349289f28c2342acb1305270a38d12a655c4e452c6ba921a6968c31572ccb706b9622346189f2ca494a30e2535270b10a49626049894d2a29388d304b993723223ca1a9e16246c5acad987544b38870a74dc999630e2061a56345272b24ccb1a2a304bd035d4113a2f46995f1a22fd1b0c32a62dd152b252c8c8a3a8656c4f895a72494af099aae4986b8af0bf29eab9760ab92d29c479652864dc9916e304c7))))))))))))
(br 133
(br 97
(br 131
(br 94
(br 95
(k 8 25 0x4296519c6c8a746c5c4a49461225c8a493e2923c80e50d2644345354949c1a46c9275f45245c52d1722923a8c54d428c63458a920c64c92718a3654109f14129229a9fa1a1e4beaf214a5552f135135524a397129a8084b53527e3885550d2e22aa9a9471622365c9631321c49d92f5a42d55d01157118a294a6a5a504c895d26a1c43c85926e4bd4505aa925e45c93f1469e84c83a93e13e528790a61325889a95629c27caa946096248b69a210209252a9210642a5208e29c4f8850b25149f86b2b431e4889684912d5049996127a5142c92f51c9a89a8f25e4244b90aa87226a488d317229c4593214151cad2528a82583a8d927c314ab1492c4454be90213e3c8a090d0752e46294a1729a84fa521b25e427c6717224429ae22f23645396914a4a45cb22146245011430791acad07108b2b45183a93e0d23592709f0fc27d6b0912942c49711d21)
(k 9 31 0x2c50d2fa2acc796b24e5c426a5da5210e3b85d05d4842589d829d414845a93324e2529a8b91452942d8571674f44589e9a92c249c9a9751225f49d8d911634cb38b51dc4a4990b513b14246c2e97d0d649cb88d32c49993d0a10ee2d52906b4845288b4fc49c909295bc12e3146c93b11aa78871324287113c2ec4898e16229c2e8d91323050105d2b458c34c770c6304459460994fc5d9290574f43b8850a159c4f43896710a2e44b54557c4356f13d26a2e4358832525fcb787710e265151151674b4359462b422c19ca0a925c4505792de4d45349fa521464289314f3645c87115a9089083b976638a19351494b501115019c9753cb68d917220c5896f15a908930d65fcb2a662f86985d95645cb5929126264588558a32d44a4438811761744c98f28e5081dc93294a7820ca117611c6c84b4bb18e2ac5a91711a4d4418991f428c750aa176628365210830bc56d2926e08e2ac3b2860a545c948a615d53c518be162245a30c61b2b38cca924f44845952905f364a487d4b45ac4987e2929a8ce4b84c843a425684b94912231e1466c9491a23385098e5042447116a2b44c8c12ca4f49aa022d612e9a8339491b21c460a025fc3597b27e2d65684b98e18a528a349c1264c8ab0e22b4b94bc59c9712212e6c84315524cad8b913259cb4961282146d98ad17d4544a57131e22a4a56b156978570a30d64384993f25a6cc9396b2ce2e53d13d252258aaa6a22e4bd470518991b25ad2d17349ca788322e4cd0d068b166ec5251518225e8b8a127a5ccbb028c9127a20c608ad52416c992f25a45d8d92d625ab895d28e80853c4714514a25a239421dc1a4910c702c11cbb12957c0b66387d5245243e8930ee2e8234673641b21d4712e40a157c6717222c1f0bb0a311c4595607919c6c8ab0aa22c498691422e49710a0f22849e86b26a4042147520c20c358a32b521093252264428c129c9f))
(br 134
(br 88
(k 8 22 0x14e5044495911a0ceb88b711e28c08c21c4bae25fc19c4711e1b20de3aaaa28e5a88d14a3142e2aa96e05fa8eb88d316ed291612236419cd30671a6bf8479022aa5b84897215528ca38c616e4c84591a25a938c11342444b8c514a2645184c86c9222348f08116a2944d0d95f44b4a70ba97f19a6c8892821b22e2969163a89694927e4ec4387e08b4b451ab25556304c90612e2748f0ea2dca11164c849106134cc979172524d89630de674b08d909d0ba0724c92711a284538ce0ea5184c8b227e5546285f8ba4889a9823685385f11a11c5b89711e10e23c8324c544484a0a9e4d49688716e11e1564dc874fc6083f08718cbb)
(k 9 28 0xe2488b94b413d450a38874b4650755c4b4896aa22d461d152b64c94f14d50c9984fa422665d8892922ce25a51c5946888b2ce27cbf18e614499452aa3068a932234b48a692d48427eb296d2c257c5d88118a61451d152aa53ca1ab25254105fab221c388c128a5245d91b29a9b8968b71761d46fa2e1652648a8c118a2d4a494f17646c9b92146409155420855172615591555a4378a69022d4a78a6aa23145551528a5f4a492149c6948d9412b24fc2b25f8891594644988b18e1dc6f85955914e1d49f1595245c8348a36252d099a82be899a9a2aa9b81dcdf93e14d2722e145224292caab22e4558b9afa292a69a5034922344449792c246ca7aaa465210688264815fc4297e49c4ed5537e1223b87652122e4f893116418ac8490b937cbb1b51124b4a129428a5192124e2e453aea2c20394fc5f9451064c87109d3441ac814b427ca12a253ca1818e96932938c5564554892d214a8c8a8ae225a6c84ca662ec8d97d242668aa9670dca5a60cca96d2b6534a799b1465bca297506fa5a8db1215648852b020d24542052d29e49d4905fa5a515411475a42ce519260b94b4bb060d553429689f12656c3453b17237ca194f102234ba96f2d2314a295122aac8b38a719a8b85188310e8c8a78c13520752648c89133428cc50992d42688aa926642d5690a324c45d590770bf2644996f18237ca794522e5c88d5c535))
(br 104
(br 148
(k 8 25 0x4854d0fa5b49688d2ba624248991160cd11a2fca494e143214a4aca22c9789614e4089313f15b4b4a887aa6842b8a2423484fa3225a4fd9d29213eae8aab1218e334bf84186399519c9f4bc45c072aaa42c6829c1cc8f2a25755514c31c9904f93a20c2597f09a5f94a2aa1165288f2ac2fc27caa94a22c439571c40eaaa97617634a4589f0bb19d3513515526a668ae91ab88ac8428d22ac2a87d1714d42843e99a6084eca694927c458bf2ae292938c11325c49a91b26e1345394314214a3b946006a924b4a51325c4a793b2ba276468acaae25a6696509212660a0212f26515)
(k 9 34 0x49d650bf9012c65a4a893329e4dc9f85914250cb59472aab288b90a08ba9a1d5654645455d0e24c88ca36202ba8b2a924844cc0d2a484787713a28c309b246423d6d14363cb983497e1b25c889484535510ba96d484a394f29a4fc9991b14e1122e456a2e2fc45951504ab8979014ec2a29792729ab2937364a48890e62144988b33628c5589914e22e4789f97e17ec68aaa7614d27d6312f4dca18978a32c657453943116a08a095948448451856d2127c97a8e19a4bcad1495442fc63c9091e8d82149f09da9a6c9370c2276a884f8fa13e1f57908f2b40724ec9f1dc27c90b3611ea189789319a63890b4215a53a3223614d59ca89571464cc9ba32584568290e2224938c59320e43b2b3a824ed014b4a5040452555116694508d29060c2638ad12f51c27d6d31e33e57d730852fd21101544ab88ca7625eb294a21d7d025ab290a4cae2282276654538a31425448d84785293e1d4b999d2d2909a52aea689915d5949391a157024967276ba8ab2a225e569a519a9687310a25aa19851195f45082b87513a1c4308c71122ac538cd17e5455512d404575891165288d0f221cb88aa087524ae8a71561a4a398511210e2aa5f9322748b927172654be9214544cc5252718b5341dd592aa29c9f84caa23346084c93a5a4292809120a34b4999752ba5a4a887729e4fd3b0995c42322d8a484929a3044c95d2e24fc6919a4bc750a324c1d51717251c2448ca3609928c978b90d28a81264e8a34641d515202554bb0c49192952107d2424045447914e0f25c86b25e28ca194723535))
(br 99
(k 9 32 0x3caaa97aa255cae9450ea58c5a88b1a6a48978bb4fc558a70a116a2148912f5c4564c105aa7e16a25ea298227eae88526e4ec939432aa9ea522e4276aa9325d44885d0528a75fc5543483a8d789e24c524890ca56424c47b3226e56c811a6529710b726455a5e07510222c9d84d1761dcb08892949105293e5c8aaa7a27a5645c86530420460a8214a2aa978ab1761f4b88b95d4a1a5a0a727a0e4e099917659436a5a224294c58b930a5544ca825444bd712ba50cad0a48d615640ace1274f45049494d4bc60860ae25745dd431411741e4994042b41122a2a484fb0a18469819c6b574a512225c5d8ab4bc4c8429822e45fc8096a5149e856ae28c80d34b455a4e514c58bb4bcb793f28645c9495727666c9e8ac982172b885589922e5aa6a2324f49984f53b4bc50941035a7a2945d93533a5cc9b9434a42b52723428426a9e9190a218c8b8d650cc69552522642d44f1728a8508aa8fa5241bc85156224808510ba244a081d5491294b452452563504ae8559175144bcb19191722ec9fa9a0b94fd5b26a16313e5ac4b55f2de56d4d28a29d0115510152527145175555731291565cca098f2322e4ac93550ca51552e6b884f91917249c4287922a4f4b895a24e46a420a14b457551129514b09431222b44b51930a2522524f9190d62ec4894d5c49388cace24e808564a113f4a4a196924e9083aa7a2ae05927c4487d286949212344ec9684f94e4bc5b96f4d4cd)
(br 139
(br 59
(k 8 25 0x27e1025c4aeab22aa4fd292c25241764189e156b38409495d44fc8f1595044b96f16314a9d9493864fcb894d2520ba55883172968aaa6e2b4438204a492e5845593715aa289b96e9785c897ab22d44a4cd28e9a84191a0cd4fd4f04d54d2ee9794910e55c1f4628a726e21c2f89911a13ca4afe53c5fc364cd1a64bc41a7e29a4d4cd97f15955c2f88d16e53c43ace0834fd454648d83c8558b5264c19732da55ca786b3225d49b94912f21c5385a8d32dc4b54726a8a85086b37c14aa28524a294a97853a7e21c2aa5291e14a558458bb2dc53d470a15c410a529792aa1c44486b06621c5585296ea08a387909e20c3982949711e5d95515634c438b7066454b88ba0f2174ad13f096a52979713343645d97227e23cad8cd2365dcc38972ce5bc998b8a5e53d350971451264f89126617cae9150a54bc558a70d963c5693511e468c695537d21)
(br 64
(k 8 25 0xb197661c2b85b08e22cb38ad0f225c5c4b13822329aa5a2144c8b196a0b123c3e94a14d2ed2916314ac182c5632528a83595a2922ed2108929c6108f09e5b86ac8f13a2845589710e29c908be0972c417c871325d54712f1bb2e2af93e11e0975cdab30620c6acb712121c7049ba7e5d44fb36087184cd2b225e4fcab858d292366c937336232999670853342848a8c510a2b448a4213e4cc9ba8e2ba9d85c4589269a91a06159c469be11914d58ca08df135454a39622144f8a4a42264454a10b52326bc4499d2f236450b524dc4652f1455944a48cab230a5244399d23231627cad8994d45156711548460ae2121284cd5a416e5295916a08d11235aea25a2528a96214d5e5190a690e3e85d98a1594b48a93326e2522f94e09e0d6ac8c55b4704a696d30a51ca78592665245095723629c5651559458c4bd5922a53ca0aba37c4bc5b8872d246c4693b59c0d6948c2887564b48533357f)
(k 9 25 0x9aa5a5a42291e3642c94122a5c40ce2857115a11e9697f11a2e86d2c4be82c48f2b62e4558ad29e1b4b89690834a4a093511a90850a8e24c2b425d4727e6f8558ad27e24c4c8909be2b89084b95923c328890e22e46281f28e0b62396e0df1ac870870d610e5894f16923c4b84b0df1e42343b2522f834caf8ab14a4a53f12e6682852d2fe238b90a520c48a5e2cab48238ba25eba88d0a11648c824d291f414a174239b7266978ab23c09e52a8225e8a8aa94921c23c5ed2f33651d3512d0525594b52f0da5c4a08b8a6a21d6701e58b2945b9690b62141794928e554488712b65242088512e529690ec5057317317c558a28c388f2949f8ab2e4142529291be23c439712aa2ac830ada5a5c4448bb15653d350872b52108f0f251c2e88b28a5044684488d116908ad22a4d4365292d221c284b71ac4bc2e45b8ab564990ad94a51c5b9352325a8224bb0d62322e8948fa142558b50972dc6084c8892b416c853349f121050a522645c8790562355905b2941f44d43c8890a13343905614a4289a932234670cd2dc4982149d20ca7)))
(br 144
(br 64
(k 8 28 0x2329985a5434a43568aa92286ae85094a29e294ad98f1be3b8a4aea1415251b0b39693ae224bc9595253f14125224c5d97119a314294b118427ed595b2325642389f96250d4514928e518c195d2525052f0b14f49a9754fd45332625670d229cb69d73425cc8d9332ba4a44d4574a528a29cb699916d5e5431671dc5c4b3a82146ac8508a51be27caf94128a4fd5b09f214224a095951c28659d4d252214d48a3ab275c4a56328aa4894a7a2320ee478931424cc389472f25646f8852821769498a968a4a4e14d4cca19472341ab1dc6702994a5188d0d613a5f8891060ea4782a9755c42dc5d1291c427c9490a1468a81c48c8732be19cbb11e2245f88710a2742254131430e18a9989717e51ca28d325aa6a0249cd9)
(k 9 26 0x969632024a4b12ba0915544a4d31061a680862ac6202a2a9a2141f4224910a134c4988528e1dc56c8096e28e6f9bf2941452c42d8855344995a2524a4d931e28cbb83bafa5642eb4a2acaf88524e4fc488932c6b68588ad2c68a8534b14f455434a821621b25f8df1472843b8b711e2146d0472520de3990e20217e584d3147504504350a13342848311225a56869b3228ab689e9414544b4910b11262842e8891b2628855c42c4528a30ba2dc67c8f2524046f9272de53d351331013644182396e4685285c8b38bb29461d1914158cac897ac25b419d551415e52d0932b457ca69425149e8ad9454a41121124e9792322ecb893d4b4295294fc14a5cd2953c4a51509694a28ca394527a5c46654d39a1191d5b32144d459d4128a4682345c93328ea692d0755540e44784f28a51c11218d2f11cb98aa8d625e3a85352f4a4418b1a661424286e4968c6b08418472325ccb09456cc1a55d14d27eb694a454d912927a4fc2be4a55529a6ca4e12f624ba8873660f20d656c5d94227459d752daa693d1295e423cb933a13f535191120bb2954115a1990e4508a333a2b4d98752821b44393d232428c295614aa29155249f))
(k 9 30 0x4657f2829f93d14e23c204a12b69e8bc97e504a891913d14e3654517949c51a522fe3e84f4479594fd4f11e9e9190fa56cb097f29a5d4ab8cd15a5049a9276148caf2bf8971560d25f8d1abe5452931e2faab8bca822fea7850a4e2f23e85295a28d4912d2520a54fc7d15a2844796129e28d9d17f24e11c4b95f29eb3a92674b095930e2d43b94129a17ea896b28a55cc794f35e17e8c8a31268098d050a7e59c3e84714625cab8872ec4d4594594b526a6244c8b5a8a55cce8c2ab228d29282b88a688cac617f4b49aab2232568245195c44d5af2be12d49d4902d4a113a234558b91229f97f29a59c5693b4f449cb3a82544a78bb31a09d12d1a43c9592d693a022c6195454bc07d21d015cc0c894aa684b58516a25ea68979b2386c384395614a5f8bb13d2b65645da8a94896b662b6464990ab1295c5352829f8472e65958b13b06c8994b49e95913511e19a3e8adaf25649e8bca9224c674ac9422f22846093b53d290b19425c4a69411764d448a5e9f89d946ae8938d9a7e57cab9612d62d4b48591274046f9792e22e2a796328a504aeaaa0669494fca795913f2ec47a52584dd8ad31a15d4a4a68948f24b57113559c2fd011575541c449a7a0aca329f97115a2ec4b8ab2ce6349e9012aa514a694f4bc4a466ae62aa4bcb28bf2525a45c96b19a9389ea829983b851b3a8a947)))))))
(br 95
(br 111
(k 4 9 0x22c5c8b51224542c921434a4929)
(br 141
(br 94
(k 8 29 0x29c4882e8ea1c4a39092521e410d0114a1743f8ee07e45811a1e0ce0e226e3293d29e2e48487922d4314e14a2048504ba1e27aa390d07e57c56c6713c2444b8ae0914dc38848a8e1e4628a70fe26e4291d2c657c8694321e2994614e1d85290614a2526286911610c1f9661b2214b506292e438528914fc2e4339092524d419c989152b64bc389353641b84728621c6287708522c528a7202558b10544394dc3f84d53f2c4258b51721c42ce9b8b226a27ea390642494848a5e08e9b22e4b1a6a98893865404434575010fa4548110121a528428b295f25ca705c8a32762ccc78814c4a6898aa251c4d4d111d5c4ae94f16240494a1e4c809aa49652444dd551461d451cb914a4fc8e83f9321328085ca4229cad)
(k 9 31 0x5349e894a6a26a5898f13557480843c85081404c894f2e245498893a6a29a9484296aa483f09491e3b8428a52b44d47123a0d22149917513b2024a4a523a56ca09552624d5212143b98d2fe21caf88918a2d4348b728611d24259a1e5c4a79152c62e49394729222a588752520b32c4af94f0e21dcb29291722d4c391516e8c8a32026c8654a4a6e4a4ad94314e5742399134e2252d0871192643693716e28ccb816cc1a922c42c91d1b728c6ac990a38ee5ad6514913751cb095d306c786c94113c4c49b9212c22ceb89351b45250114120d8b13b11e28e0ed372424c40ed015ec2dc4c8a31372148b2c614e22c528ab1465fc27abe3164ec9fa9e0aa96e9d89d91e0594dcd91561165189f90a2942aa4c8ab14a504b08a747422c8324258da31470772f69b86d24211e9a89714613caf96314c244808ab23253c4b94932a2045286110651cd589b8ee3349088eb22598bf9690d1aaa5fd3f3021b29b89aa922768095f1372cc988428a351c5354f49c24459859a8e14651cc59812044fc6d2622e24d4529212c251ca0a3a20ca796350c4d45749a9555c45955f1654042496110a2ca4196328296a1a14a4d498a5e1220d91dc554a3ace4c97d1375242247117125aa089ea4e0a34d48f0811464282ac6c8791469a972276b19010a0a02574be8890a793b4bc4197f1121f4598852ba4fdab21a4d451d432c65284484dd3521a0e29f9553645289b91526a644908ab4b48493d0b68e842827877264a70690993650f0a54a4d1))
(br 151
(k 9 35 0x2022b696851a6a43c6c92903ba324c4ad28229a484a48b507e45444971262364a0836527262b390f0be1942c87d10658c991120eaa798b31e5c44c52122a0b7365191312e4364810812025c46990f0d24b44b49d156224b0a9224e4b4cd11921e53ca54d44fc8092721e574a29152aa4c53b01d88c93156c4382046689d17293ace9a898ab229eae98b14a43c26a93a925345693b5944652927c59c4e8b3887276a68d311936493896932594aa9475fc2dc968b94f424e30e9e8a527c8504c80fc879322e455a625c4b198f2d2484264794d459d3f2fe2b44d55d13f42418b25d311624fc0ba5192221d491014f424e485490622d49f85193e264a798f2142645c90928a3143e95d2fe1e44293f4b41e43f955132484878ad2e22151512129448487a525e82452d1b20670b925d3116a2c45588a90e1324297711529a5c4558b50d68492d252294bd16ea1828d352aa26a3182b46343c9e92d21221c5a8a52024a41dc710760a343c96a9221242a6e0239224f8b924234c1dca50ca454a0852a4e4ec21e3384894a1b43c8892042952926e1b21225e89da2a5c4a191911204fa3233891294455550a52764546c9414841dc8503ba2a22537052a029490f28c1b25590e17a49c27c4dc8097a43c55a6a2ba9d8a529a2144dd29048a2a4043a86b1062ac4f9675c44044ed274b440423d352768c84e86521c59c2950f24e9f8518a3a6e21d43264d1031527151266cc8992964dc68d832f21ac5c4b795f306544a6b16809630b5091484b293759c5e97f1712b44283489a85a97a524b484b04b2e4316b394627d0f0ee2b24049e96b16b4d44f93f0b9555274c426a2b22949aaaa14968d3d10a2025692149c9f89f2ba5c4b198b26ea08584aca4e4d44fa5a42503)
(k 9 32 0x5248e97b0a65acc6893a8e14aa787f11d514475812824d4c595b2e258c8793d135292435190a4a1a9995d21227a4344295523a085434a52b69085757f2c65bc9a93324e4dcaaa52292252485354c42da4c8474b513a9f97119a3145c8b12b628e9a9492ba58cc189aa3214927d2917123a9085c8b10b12cc3589926e879413644dc4ed492e2424b3877266434a391d5cc0a527cbca7e2cc9a8c5296504999772e656cbd94724e4c52d1450d260c5386527a21a5295b29e58c3c8cd21e3145c94928221a988b521208713e5548e9662944ca525748c92d5944dc43d3b4045245245894b11e40c999853125152113d4745b97114950449c9931623a9f95916727e53c40d214644750904ca7e9689d92d29417290ae62aa4c48eab614aae8528b927a424a08878591165c45ba32474475591195aca388192d212504b89a128e564998b55753704b53740d012b41154d46890917223cac9491454fc428d3a1a9894129a2acb888aa765dc3495f09885910a244878792c21c44b4b722c59851ab22b4bc90909d8bd454b894d52421a8ea7e16e4fcb90274671321849d9092e22148b3444d5690d116e4548791216e5a85041d47f12d474aa94b28a42429549167296b8886ab20ea4282ba1e2b4a31152e44748f2d221c9f8b318d370879a22cc9f8ad4644fd290bd05ba762f50f1720f25188521a908454bd0ba4249f95f2665948c88f1214b423d352b227e428d12824a53d0a697a63cbe9592ca1a43653526617a428d114a5048692953d43))))
(br 89
(br 91
(k 9 30 0x1612362fe26a1823829aa3a1e8b997f2122c9291295742c44b0a0842a4858a3223a9e83b8269b88e8ce13a2c4938711262844c83f2b42328e94518a2c45294126a434eb92935e364a49c331646cab8cdab62362b23346c8b49595945386c9621b28c8c11654f452a3a1444744ca4e165534aba522361dd0d4dc465874fc0872b45c86913a25c588a11b229cab95d0de4d54d2e25242b51b34e4ec56d2722a265470868cd51c9d93527a454ab9432961649493f232a78475571495346c90d27c51cb993f14750c2391b12752d211610fe52c179972522942c8970ee2b44d4a792128a4dc3f8b125263c8ea320bf8a7252164ad9094dc9394f1fc4b86693e4844354b2ae08d14a4f9372524751953427cb994f2c26bcc7aaa23a1314dd4f46c2dea695729e23ab89550b125c86921236478c593b3064c44f91b2ae26eada7e8b8938691268c9951722c2ae9551424f453c8ba4e19a8085d15a234364a5119214364992124fc252a78ad212c1aae22e182a4afe2ae8e812eab8d94d4a295524e4248091d32622eb997f2ba5253b14f27a8a836a6226a2964dc4a43154b2925c4aba2e6aca8ae626ebd8a115a584aa96f18710a22cba9552ca4ecb496f28aa789d94b27a5453128e0d98b2bd9194fc5245252949c2526c9310d621ca58652f2584a884d30a4f4538ad2ca5549388560c0b29f95d05e264aa9170854c45294b2e24ed7f0a593f33255cb7a6e5ed1d13f2924ecc1a121195cd015344dc9a8a72de55cbd91728e6ccc98a12124c4808a695d4a51b0a11734d49495528a49cb793f26247452820435871262215193645b50122a52d2102052136425d1514f2641f93f14b4c4bf82c91a1b22684ca3a4f4538ad1652424545290a14f4d48495d22a4746caae182364a1137155484510a594a2c54950d0f)
(k 9 32 0x2b215a2146c89303f98e18e465652023654d0aa454628b513a408a187e07f2b45c90d23212ca28429590963345ca9a274628832024686694e1a40f2a594310623c6682f21a4ecab94a4d425cbd252252a784f0de26a2348e94b25229c358568d91161c49490e25c669591422f429259c9b8ad46c4784f453d312322b437a364a54d2c213d46d570bd5544a44ba3a63c5294b2b25148a90a87814953cc0a9a4ec4b97122e634bf9412aa4a45e8a125a4748a9010974351b28e5885682c28ba36589830ee1aca595918e4c82e92119a4f89b88ea7a14d2b23f84b22a0e4528338d62f45895a2364c84ba1a22eab9012e69386688eaae09311cbd9270d227c4296508133419c6b0671262e8428a65fc5949487124e27c5087f21d0f09a92652c8f2ca1fc50a1e21e4297f13149c568429a25744dd4917a504b893d2124b56121a08f4d501069d3143c8690151c24ca78de1262151b2d623aa189e89881c9329389ea02524194b12522024244f5291624b4a293f55c13242a3223a8d8b29472360c54314908527c508bd28e50cb8a9e29e8684649391d1261f494a1e5ac5095f29e1bc5149aab2634bf8acae209343c3794914240c3990d2144754708da1e5889a89d21a4745ea029b853d193221cc23d1d13e23a9881cd372ce43858b4e126ab89ba364351708528e47449834a8a6694e1264f43596a08e10e4c85d156284a385f02c9263782e8fe093174538d62023484991a1941423594911e404ad31cc1))
(br 83
(br 141
(k 8 21 0x2ce28e869461e44391d26e2b41d8408b14fc4784c9412526888e99a9393512648428420c28d4f00725cbd0bd3445285ea6a2928c85ea6e17a5949b8cd16c2ce5e92613d2f411afe8781bd0f252404cf83ca9e56c8c9472be2dc3b8cd55c4c459d3724e4a49a8a795b10225c529353061fca48ee1429090f0b2a6e5e85e9a255d1711d22e4d4669210ee2dd2d0a488f15a474138992aa1bc428b714a5941d89e94268d0f08e95d29a8789d1225948a8a515621c628a4a422848125a43543)
(br 134
(k 7 21 0xca214c12d64b48188f0bd1a45c9192b216e202a79022246446d2861463b86093e0ee40c5e8d111227caf9172c243845c534be93549cc10bb50c21d591461463b858a9e16ea3ace28e908475271625a4b89792824649b8592b224c3a8a50ee668c7)
(br 81
(k 6 27 0x12723a28221e8e88d232614a29352aa3154d10e62d0328650c4c93743c2987d346584358c52aa2145c8792be514a08278532c21acafa620f22651d25a5ec8a9292f426e81ab617a13c235034843b8b7)
(br 96
(k 8 23 0x3445ea4e5345952910a4246695d28216726a12759c8134e13e8496b2529e82997a1f51d14d4b426ab389ba068c85e9375142144649928e0f2808408850fa348bd282a7852c9e95943ca78b3887a9e9a8cc99a2ce688bf9a657ca295d4c457c4d4d113551c9fab610343c6685526617aa295d0994b42651d0c4a5a809490694f48cac204397a8ea860a14dc49c9a859214368552062f49aa3a4053d13f5148c89f8ca2964484785e8f25684d5375cc49d3104493f26ead967246a3849c99246464ae8552925049a83ca7a24634ac227a404a384295a2254331c40c53d3510f4dca19620a143cb716726e2fe98898a1250421d290592c44484a5312b2b284fd3126e31c2a90917ab0853498aea0875344492906a565652c24d493a3a1095349893512955d490abab62dca39592ea12c3696117a0c29b96917227c9390f19aa28b28b1135334a595753d17)
(k 9 25 0x10f2928c92731e5fc45d3f2aa21ca39370c514d17232194b386f11e4d49689309e26243c4096907612c9386b17224c5093e21c21e90a7a4745889699a29e62c3595526a4b4299374fc19a5549f85918a2845c94b45c9e9491024847753449c90a0214224245c485732961fc4392d53462d672ec4fd430da27a4b44e893172224a4941132334528215434642749f10e49c31c1e4ac89198e2b28b9491214fc56c988c74657509950c27a3c8b729250c9faca1262655503ca2e4fc4113f21c5944c49933451c9393f51459c909492954d0639031312968b8b2a7ea692113d504a488b94a206439431264788b9031a2294a48a197a2750f0792ae334a48bd14aa784f8b711a5043b92717a8085dc5049888f45c1cd590812dc2dd270a52e45554f07957ca4a9a43c19a51cac9490c2639152462dd43066afe75c3695724e40c8703b8c72be48ca7959534208bb1031e4a08d10c750c499152341ac3c8992f431c8490108e53c358b72aa3344990321e5148a92d4f53710316e1d4aa8cd2c4ad)))))
(br 155
(br 94
(k 3 5 0x6395a91a5e53c5191b)
(br 134
(k 6 22 0x16229a34c449421325a86d14a4788b0de2c43fa3a334a796e16e53c670588992dd0114b51c5d89d17f29e5189105b9272c497)
(br 81
(k 5 18 0x6d1a227a81a6a9788515a5ac529092524550f10322ca189912e46c8e95b)
(br 69
(k 5 15 0x50a7a5698e25ca7a9a10458850a3618246d0f0ad344264639290be66860a0618ea1887)
(br 71
(k 9 29 0x1a225e344812864fca48d314a424369332824b49191525247420618d2f2464549492d23a9a84892e1dc21e5a8972b230a5d858a8253c2ec3b850a1253cb28a78b71e443da30974b4ad9b34bc2948e867122aa88eac22121e5030b71722d46d0b508d206454588a10ce4fc969025689d0879026082952f26a68a2e09940c529452aa16e9a91d2865048493322a4a44b92d24663c3baae13140c9e92d2824a48e8a50ee4fc588972d69385a8608b8aceab8d322e34440a3a264a122a504ba820487286284224a191a45c688c1246264ad1412063042b48725a2524c87d4bc40d35043942348978a6a32424a09432525284a4a1060899aae8e8490a2504a19351172942d52f1ac2b4d10a11c4348995642d24a4a4845202144a096e0da4c88b92f282529351a2aa84084494a404388fe02a8a6164b987521c534979554f4a087122a5d4329610d21f4468d114a1fc4292614a2b42c9721172b214d564a894922e40c988ea194ad0d22b20a15651d26413256a5e23a3f8608d124c4f469aaa16e448508852aa949351723c81dd1d22a184c78470e65ac3792304a224224b294123a529351722643a8792442348187529250c968a12ec14210a4086d27650c2854b07f3451d0a55a48192f14d45c48896a9228a14a68a3211a5c8b89491024bcb514b454344368b50e22444288710250c34a8225e9a84d52f0da2349397116e2e4a295523a50c2b4a122a21c2dc9796a4c8ba0f214a2ec80a5e4b98e12e1028e8ad1a24fccf93d28649d1b)
(k 8 30 0x7522e2e4a595b0be224264cd06b584628d90fe15aa39012dc488bb14a0a107f2522ed170a15bc3685f18a0bc9e9612dc9305699a1ac2a88522a2943e88718a2445a9020d6c7863a9253c3351b12e2369a85283f9452322944553b18a072509010f218e968cca92234505350c5194b70992446c80bca51724b9570c710e1f80bcb72ec2dc5f4bc0d650850a5e4d4ba8cd0852246f0ab95a8185b94909f96e52494b0a1b41fc810b74d43390112263ca7a4e0a14bcd1))))))
(k 9 32 0x5ccdf13f43431c8e97f11d181284d592d16e28c559411624ec97a7a18eb98971212e22c4aa93f5741a5350c752422c9ea1e25a09ea1eb38c716e18e97a428085b84c9be8688eaae21e6c850c8a931127404284a51322922749384b0a652c9f94313136426a6a5b8671460ad5350304fa5e2b45189a98227a5093b0c140c28d431322956704fa5e3b845a3608d4f44a50109f4d4df10f12f2dd770b7049ca1485670a137c978d92c424e4bc5c8a54d4919150a62acae8a315a46c5894327eab82dd3d1222ec808a50a61b43b9412ae234518809030ba2c42dd3d2824d43b8b52049992725e2ac4c92e2822dd0d53c27a2648ea864d452863a022746c8ab23628c8189313e1dc869a24788d97a0a79be234a0a422f4668b11825fc6892f51c0b51765752f08d58ca2921081a5e9a88313a5cc5688b4c49f84f8792e6608a692143c2dc3ca5212125e4348a9832ba5149f9634c54912f46c5285b96252caba2e0294d129a8792923a2649d98f2ee10612f2945a93d2962ec6289d1625b9770c616e2424592e13e338a59a2434608a5a0621a4c845d03276568305174fc11687a86a78a489795a63809e528b927a214c704d2644b8d913a2ac5890d4b44bc5b8ee2528792f0ce4045d899106574999231a62445594353c688c115a2c44b88ba064b44391d18e16e35aae058a9e8795b0ee43494a362865189323d19))))))
(br 94
(br 131
(br 128
(br 148
(k 8 25 0x12d27e50cd697936a5f4b49410c53122fc711492d25045d15d0a94d54d02ba524588929ab120a31244b30a234508936942fc9913f30424c850694f431c20d210852ad5504598a1f42e93d126142a492a0fa554d496a08997e4f4aa94329a348ce94228c5a89305a265650bb53cae89fb3a5252134a614575132ca0faaa842a9a1166884f8bb29e21c5513f2d4468519a62262c82e88b1a620c438a711a0baa6962312535910b122660860a7a0853121484927a5542c8611a25345a97e0bf2d45189729a304428931a64cada12e10a1a4c098a4f431435a8629e264a70a71fc3a8a691a16d2045507f30462ca90c52544f8b2af226650842aaa17e5a92f2dc4bcbd9911322fc688a7a6a46c538951352c66383faa603f9761a4a11a221463471146908c393f2d4242b193514f46ca90b722c554968d133a2d4978bf2ae5944c94144ca5)
(k 9 30 0x13518b27eb39552de2a4a793b2fa17e45ae65f8a727e418ba9462da5b8c709a8ba524d31830d33452d1892aa34cdc8a0b324c8aa853aea654b598714230496850499665650b514f5245b8870bf3442dcd32d656caf835acac0820d2d5e41a64b49f9874d4b59753324aa4e27ec88968594990da9395326e5f453c554bf4d453ca0952282298a1176a584b51f17654d572c616e34c5097916722d3304cc938d327653d492a66e4d499f5051b1350554695ac538d128227cb68a30b269cc896518a66428ccca6a9694b2f2b881465f89da3658d4109f2c20c4239654b4c09372665e55d14909996a57cb094114e5ad2712762caa92d2869e8b28a08d23449f9332da1f48f9bd32a625690344a34b45a94f0aa1274d5752de26aa58a91273044b57127a2f2999692c64fd2f06b0b211c62943296624d48b0a5a644bd84cae253cc082845f95d4fcb38c50b21543e9472665c4a78b52ea5ad7909954c6897d27a89825a8f97e49c9789b2861dc498bb14a132294a188d152214519472925b824eb2a82aa82e8fa2aa294a188b2d4a78a092e0bf49c9f2761a62ec5b9814dc294baa362babe893aa62825753336425a9f96b14e5c4ae8d914f524b494b2a65b44b53327a4d54d1553026f4be85f94f05d4cc16ea794e2041749113316b5349f11f2d2ba89aafa548b487208b4d4aa97506211c3a8955741169a93f2fe11c4a92f266dc81ec97845a9e56cc39b32fe58c8d9692a44a93f6a410ab4a7a2aa308999a212f5349e92729ea484fcaaa922aa9994a102b68ae8349a2969990bf09b13e2fc568950fa998bb1a228c2b4d324e3525b44ccbb4b42fc96b121431f55d364099aaab0ae252ca192733a6a4c096d25a1c4569890925a4529495e521))
(br 134
(br 93
(k 7 19 0x5249f5954f1524fd610e21b22c54d1493053308aa66a084b90616e438a793f182a18b1a3e292535750b8a3e312a0a762669b853d2116a518b8853d152966648b93314a155492aa61c9fa6a05d266b88b10e26248b92127e5052d)
(k 9 34 0x4b5412fa5a4af95b2ae534a998b1564844d45149d85d26a5153313b2dc558d14b49f096a92c7845aee09e8d94d2b6266ab8b5aa612231d210bb97e514ad8b71463f8beabeb886383e93e4985f9754dc2fc5a5352ea3145a896b165dc9d8d92ae4854314908b46c439532ae52c318931334856f22e16b4ccb98d125a2945aa4e0a32dc4ba9e17e484238ab2969f828c8dae21343094314a07b1462d44094d14d26442ae249c5257d0914844b4a513b5142953f2fc4990611617e9994f18e344d309695b2962969d957242b894f24e5145293f47c2665b85ba6a53899869a3e13e524525414b44b4a0ac213f4b5890bf5148a851a9a5f45d4524a08b122a53c5193e13ea6a420ea5389985fad62d48f8a4a765342fd210b51d4508409361dc264a708729a5844f8772425285389d8f621ca322e53c49906b185f86146c96e28c3188329e3443e85b96a16eb593e1fc1fcab12731c454558a09522645189517e364910ab09907f134a49892ee5f8c716e27c4994a14a2fa508ab1842942a8b52929a826535135254584549792fa454c494d16a2856b0b524cb103c93520ca70a50d2624ba8b52d20b71a4d914d6543e8498a5244508b89620d95a47107917429d411654d47555413e4993509f1165188317550c1264f852cb71fd3309526a60890abe2eab78a7a362969b8418530d611cba8a710e57ca5a7e25a50d1f2c60634ccb7862b1a2d48a8a32a610aa48b3a82171504b596f2e65f4c8ac63129f8c48920994cca193f2aa9d8b2a6e146a58c4af22c65b49f9652f2ba8caad21793124fcb49325d4a5a8a1065044d4b51a25aca1a3e28a54cc78a0a7e27cb18631466b44fd3b2ea52cbc8d1584714a49753124fc4554128a9089992114558d4d2fd47))
(br 138
(br 95
(k 8 25 0x4f8fa4a4a293d12231c5145aaba484515490912b4244390b88612b42b49916a5b89494912216a5b87911c2b450d4562c604488b22865c8a4933099674518d32529aa82b4a6a0ce9085507d2e40b2b39a20b2ad8c2aee4dcd393b32244c52459d65135644a993b226484504d150c9e8c08995745041f48b3165dc9d9136a41f57b12d141524525210b94d41f448962302b486b0f22385853327644c9b93d51462ccf94928a2eaae8b383254cb98a9ab613e594429851622ac5685919cc8845a7a44cdc9376542e41898b29c624a09132d54704cc7d12e27c9ea8e242488a716254c184d104b4d951c4b1471e4d89873a25e40f25b8c729249c1f52151451c9992f25a664c38ba2bab48245332f24c84895d0e42dd29554244c5)
(k 9 32 0x1262c60fa8988b067254548969333649f16a0632ec9712d1471f49f12e50c318a12ec8d8339161d43088116a5185585d8be1f84f9720fa2c64f9360be2986b0b193e1742eca317226cd789309f5fc4088b1dc05351c2592e24cd310a2642642d4951172ec4588709f26c498c08d3236cf85083209527c2d0bb0be3644288b0a127c550971425c85ca862666296e17554c99845a262c2b884f9524d4409431a6264c701e4bb1622d49731222c4c87110a1dc3480f8be2e44d86b1265fc154ab10e418a28c70f22e4d784733e5fca19471061dc9989b10e28c558bf96e15613e45869a2e2054f171264688bb2b45f41642b4d317c948831260ea4393518eb780c65d9130aa5ac2189322e2144d93e14c308b51162923393724e13e2929693531c19c6390218e22ea38830f2214498b511621c4f14f1dc2ad6f2362649105314657ca183c9264a4c485b90a13e638991065381f4bb15246c4a88b0ce1764d83496e2645385d45593e5184b89534c164ad09730e5c49a8bb5142643387115228c4589b14e2ac4986920c2264f8851062845491b1322b44d92222634c518a72a650c9491b26e49ca293516e16c8704cabe5f49a92915244cc709715649c22cc72ca5f49a8a316e242a2883252b7845cb295a22c5097d26a1d45385193e28e5b9721262524f41a4c38bb44cba86b152638898f22e6a383496e1365cc8705329c518b923620c2e4554b734c2ec815fc7f17d021c319431a2338ba1b23457509b1c45688b9525d8b18d927a44c9f14317525d470d90ce3f80b2b19991525d833b0e1849e9262e24a4b08934b463c54a6a27a27c468f202c9763e89b07d10c488610f24d4548c496a664a317226412610658881050abaa383b25c264a90972ac568b29722ce9a9a613e1845748b95a2a4629431462e49a8530a293345c4385f13e28cb894126a50c909762de5a96e13228a949a912d244568a91795d4698b931d2f))
(br 144
(br 79
(k 8 21 0x2dc2e2a985c96e4cc8982197e47c8b06b0e422cd908520c0fcb109488b31cb994b28e4d4c184326633845a9e15508e459560ce47c358832c6518899765199d09645c9983f0bb1ec2e8250d91764d85a5753125242e89327e1fd6b0751291c4c70710e41c56d038a52252aa8d917551c624ab33a5c5790d90691ec2eac214526a2547b2ea26cb1051a520f29981d4631a428cd906b2942357319c1e4518d92147d15508d1d41e8550bb0bb364951721723c8a1122252558c4af22b4428a534424c52cc71162aca7)
(br 46
(k 8 23 0x628c5364524790d22e45888e0472eca1286176998548d92521a46b0ad1761a4a48b90e25aca1a3e12e2b45d8762921d4568851722a41b93628e2ec219430c6504428349164fc3f89b19c0ea2a51717c12e5088b15a176588b90fe26c4290607b10e5d8b11722a4388fa1ab1454a4aaa822dc5694606734c3e94924450c21d290d31a426cb715a12e9984b9722a4ab0204a10ea3143587f2d2364b710e1764183e9722a41d49110a2984cca0a9229a0a1534bb4a44282952926ac48a0ae209b142114bb2a42448b1492b45c4b931c2944a555292364d1)
(k 9 25 0x1365d9b22045086c8d12da5154d068a52388949062ea655690a52e4bc83a8a29b25684b8b75546b34c5295a0365f88b96b51c2b443008d6b2fc6312d28c0e2aa8fa2ba9485b8a605c95a4b85f946418770b71a643806c698ea5583e89f8625d8a392d24e4fcaf94b1562eca48a90bb11f51ca329c146aa88333a4f4538b12e25d4b09471522d65ca6a07525e0d9291474d42948310a68af65044886c84fc7d22e5d81c4d951c1c48b0d914d4a44d1362042ecbc8f21b20c2a095d3025b4a689b27a2045095a15a2fc4b9430fa4d4bd97229a5f5490bb12e2b41a6568bf0ad25c5d858ad20971d4b769c54d49136b584b87125e0f24989b0bb2ac4288b0fe4182ac871062b49a8853441723d88317626a558ad07226c4085692626a4a8a51555245248514648867155129129314688d9106a68aa9360872944589b2fc22cb70835140a69f8d114d4a4a19761225183c8d92b44a4a6a7a23e4bcb4aba1721d494a6a2d62b571644470a2a8e244c79952aa14e1c8a38961a65288525226c9a8710a728c26c58c319461ec8985315a45c9f8710865d83d95322618c4587110a4fc4d9435ac2865687513d136628d326625eae85694200295aa68bb2944a8b1a522529a82f8971132b4548a113329c6985312a0d24a56928eaa96e07514ea389110a4fc4d87f2520ce28c2193527e5d8711f418c5c9692923449f8792e21465d9631434a44296b0e28f812c5d83195a29c9711612e338258fe12e2b87110a26c214ab20d4f)))
(br 148
(k 9 36 0x53ca491f0ceb7a14e22e998d3292979932de3649d8a71165744dd7b1d45751f0bf344a529e3068d9352d20a54cd5317b16a6448997914e53c6894614aab81e51349c44c4ed835b445caea8a17e294995544bc8fa7e05d22e0baa48c120c518a715658828ca519103594625458ac645ca79062842fcb71261dc1c4418a7a2e54ca189344c3385f98e146538961551744988109934c518a70851d45b8b21351024bc34c4d8b529e44c688a3174831261dc25cab05f9064cc978fe29c638c116eb8856d3f60431c5152f26a5249984589925c518d11062c40ba54d552b61a2968b88854fc1165196e2ba8989fa6a2aa9397e063ab6978d12a657ca487b11621c418b10a298eb9942116a78294a337653cb99ad0fe2c49a99127e1dc4697f2ae49c0249347c2a49994d17e22cd699f1424bcd091331a2146097f2a65582948329c9f13f1b118229c418bf1565349f2863149a8b192d15d515554f458c8985b89753c0f2a6a6629ab9820d9147c64d9d15d60c4ccc12764dca189996352457458d870ba50c609461453057109f26658d3f1553444fd3514e0c14fd3d0a6a26254c894518a12f2668baaa6c4c193b14647ca094312f52425ea29825c45acd127e4d43268b9624f44f4a74b4bb)
(k 9 30 0x2fc5553f12e1444991714e31c5586c96e2e4b182e5652c6364c7b720d90d28b93f1a2154b98a72ec24cb10b72c61297513e30434881332365650569722c4608691023a91f0b76344fd4709faf251d4513f14e22e6c94a28e6288991758451c8991f2ec5d4b693f2ca2e94309917e214d127aa08a284fa8251cc894b32a63c8fb422c26144585b5132ce50cc291f236b199114e27eb583154132abf85d8f2366bd85cd1718e1328988b594295550b1282c081ad1751d8911b24e47d3516513e1d44a93d26a554bd991302534bcaba09f12e8f83a8c528a104b385913f504b094d10a0e4998d12fc5089b0d924c4085c8d223e3c8ab1754d42146ca360951b25e4bf12e2145c8bca8a2442e49f1361a2898932641e46893529c47c5ac9907f2b43589518a0f2409a126a2ec5398e04a9322ec3a8691728994714e4d4b75c44d449c498b12aa2549a93e26aa1846d812ee4bc518952863025fb2213e4d51f18d0d35acbcaf651429c69811cbf13e688ab1554cc638b7282b881068f967266b597916e504a29274f549))))))
(br 91
(br 137
(br 151
(k 8 24 0xa2aba1e4428773649b8c72a25349e8c21452848a85327eba9152e225c27eb39521e4ad02f55c2856510a2ca284569571851649527a3150907f0c25c8968968568a55046155442427e6c8a314a3149ea821412b4c893332e6158f2ae195470be94d424b88592aa5449ea9e155284b51890a127a544bd8c126226c315372ec699714a42a4698b93226bccd92d0364cc55c9706e1e49495527c25a1a698834d154244aaba1e448d3f13e26c518509264a4990988ab53c9896111a25c3f942164329760a656829a820ad4c4849672f213c509720c10bc9b0ad2123045f056a62504d90532aa628ab93f0975546b04695a25c4a898a12284a78872f24a4d30930931ac9f15525a23a2e29a284176918d928256ca8a7e28c5a9551524f44b93129e4a5010a914627c5589f9a6424bf)
(k 9 32 0x5345742d6575652fcc997105f932474a38c52aaa694b28a2e2c383b82e9166385f8be1512fd411294cc5442fc1d54d4cca292d14d4042645935e63d0d0612ec22cb513353c14a574a58752f25b4a89292622548aafe51c6293d28a246a78b526684a6e26e23a4b46c875176404bc8dea124358528a6a4cb97326212d2129bac22d44dace1569082f23b9320be4d96118a51c5d8751372b4a895d09915d405413522825c88e96a53c50c428a912d26e58453485152314b6a0253ca88b5062ae2a28a6ac651d091432ba0e68e8b54f46245d9472c229a8092d0a12a50d05caca98899a4213250c3497512a1643c8ab09b2e4528569522d46297e1795c44b50111a5445853135e23ac38b2a1a2d426c4717652c5597d29e484919b29f807a4da02164b993d0f21945d94515212aa78a18ea4a4c106998e22c4c94f2525ac9f0950cc89f212624bc8471762d4bd9752ce58d7f1365042ac4baa625aa595b2424a4a28a0a9e1724243a97923a2a4948b30ad634a7afe604ae94721a11a5d8fe15aba8c116a25c4d94b0bb5153705dac25b4a794116627ca390d23a4853f14f3154d35e63d170bf84f8bf2a24f4485331662842b46129e4fc2c90d2e42feaaa5225245ca909f2d42d4aa932252628868773721845a8c530a2fcd5890a7aa3a9a36480a4e13e364a088b9725ac5a8869525744741acd321a5cca58972644354712d4f40ea9f9474246284cd3f1525d8698c708e18e8484f17623a5a93d14626e549472e625d010b8951474a08c51722028494325a91823a282b2a6e27d3f09b50c4fd451416048496b12d54c17967096a7e868a0a2e25a55947296c791513353c4348092d27a25a8ba4e22e53cb19510994b45cd5318e50ccb93d26e4248e9714a557))
(br 95
(br 141
(k 8 25 0x5544550929e36412aaaa62484a98431169f84a9322663286988553c4cd2118a1b25584295225ab98a50811524b8555b7096a9a0227e5a84d94613d42499884ace33ed98bdb262d42195b16b4b49a953242a382ca598a92aa29451cc8a662ad3f04361c4cd3513d424a097314648423a3a16628c4584c8d655428d670b212c5a8b388b10c698b92a686828e5990916a4fc5ca6e2a64f4519472c259484a3a21aaa89ea9ea183c94e13f2142c8ab10e2544b88114e14e3c88ea8616a1e45594f2a629c99a8e2869489995a3a8cf88e8b586734c9921a29c4748b1494f44353509b2d4474aa851a6a4349f97315a3a869a8e9396306288528c28c9508b2125ac9f95d0d23149b1b20812cc9708b18a5749f9532d64046c8ad26a2944308b2d42cc4d4a32024ca1e2021464cc3bace21c4d9211334fc4c869a6243d2f)
(k 9 36 0x4d48e9872da2e4bc9532de2ea3a8a52d6544a58b089994951d2d14b55497a6e25a2c94511d5c422c968661532d6b28ab2fa5c42e95a424ae8432c64f4a7a8648414f484b49512920991164cca988514e2a4558dab0e4b51d28a4d53112d5c497a8625a5c5372c251d3f021cb526e52c5953d474b88970ba4d49094929e4bd2913127c0a690a0203c94e4d4ae8a39525246c8971661844c4b516b22a4c88aa6e26a2e84925ea1897a124a480a1e2124a44393f242698518a0a624844d85aab65ec5583b27e0f669a4e2021723a949276544b28c514a27c29e5ac8b3644c92708734c24e4cc2998d4757913f514ae8869275044cc9397b2ba5258b0429b24043f8d314a59880a6a29e0d32153d4a4b995b09f966474a59532ba265670d325c294aa94326a3085a4a09291021c53f292574b89632de5149a9732b653cb39470f65a851d8b2b64d4559412922e49088114a4a4a31214bc264458909664d425cd32a21272b567099434ae81e4991a6574908a727c9d9012e650cb191d4c42929f94342450c5192914a27c598971433649d8298a52525143889714662898af224254d6b1312d44c52713126a4c89fa121469782d5531b227c598994750f13f2922943c8972e656ca18a30ad49d2d0aaa6243c1aca094f116146629092862cc52d314a44253d13159cb885387707954c06ca5a66724ca9412125851d087a52252b2aba16a23a2ccaa973264a19350ea4cca59310f25c4a48b92a28684cd1d51c1dd2f4dd4d))
(br 89
(k 9 32 0x45ca693f0458bfa2eb395b22a4244a8992b42589f982266279711414041fd8f28610919ca09352fe2ce939292de10922cad09e9822c8569b225c2b42029e89522e9f97f22acd89e8f212e17d8f10928ca583649e8a712abf93518219c1169e93328a50c4f54b03d34c4cc954fc5fca1a1a2fe0f4a31655851d1290d952c9389e8d629c4b4dc53459c9b8c12e663c2394b45ca18a309e4044b823a9baca424238a32f613cd399121a40490ade4f456d2751c5346c89907a12c2c9090a52549490d14d314538a318250ca5a9e01a4a49554f4328b2936584568b90ba505371b24a4a790d4fc304792e62acc898305e25ca58a324e51cb7aae2420d624c4c94e0aaa9629c3589745d0d2024245193e10e09e14c438a34f4938770e64dc9f85907a4094e2342e8ad14a27c4d8428ad1464a8948e228427a4590914a234b910924249c3495d07f46c970790e2174930a705390e27c2e8ad0e24fd3d126ab822ca713d4244a85d2b649c38a0207729c990a194e1fc8e884a9a26c90a96094ada1a419d094f44c94526227a9a85394650cba834a3a6081a5210909163c8c12f24549f92910e594c99373068b83c8b92865a48a9652e25448d88114a474949572f222e53d373650f)
(br 83
(k 9 33 0x3f0b090e25498879172b385f09b28c58456afe9182554f5cc59d330331274f44549eaea12ab987721a27a23aa989504d92a4f49a9a91724a52313d40408548d6727a294a28b918a2849892d0f2b0a7e0ee5844753d28c2eaa6a9e10e0a110e8090948c404951721e4258b39751723a94f4fccf9932e6cd8671360bc51a3629e4f48d8a99434fc4a92935eaa8918918a92622129ea7e4b49394f22a2e48d8992b537322236c18286474568fe5748a90d26a9b89317124e33a434a89412ce56c98a3a27a919834fcb1a9613d1762022128ea462b4c49550c127a998c48b550c5c8a193d2a4ada7e1721263582b01e07caa82f3261ed7b15309190e26c56ace3994b24e30651aae06527e2ce99a8649c5599130624c60d5763c26e4b48e99129604c999152b6bf848d2753cab89351c24c998948c152caba2e0610eaa68931464a42ad3d0be63c809431769089a91d28a22c939572aa644b588eaea5248d91516b13d56c939174c445c9a95128a63c3283b24e46c4598227ac183068d8e69093f04f52929245ca8a6e22c6089e97312a5aca124e51ca293522a4848d8a6aaaa9824d1b58c27e8da0248c0f2129604a4a42454848bb314c498b28a674bc8ad16a1fc5484854926a2f6ae91727e988118b22943141e53123446c9913d1524545a88d2842369ea6e0824c4535375ac08c9514d30428d5712952d4f11d26a13f4c4b290118227e48484a464745e4c493f22a2425c9692123048eaa6c085adaf1522baa39096d41e4425471214c48e9535344c8349492124a891a960a34c58f17513f4753750d0f14b1491671211164cc9f89b1231ac734f426c8d08e264a58b3921434b194725a45d4d0990f6ab84850f24c55d011572549f)
(br 77
(k 9 34 0xa32d462897404a586b1b25ac50d552ba091b6e4fd2f2ec2924fc4f4cc16a30a6a16a22a84ace21e08743ca11b22e4405330e625c7512629e2aa9eaa610a10f4044f56c04f59c9fa5e07c37098a460ec5c93d0bb4a4ad89722a4b4998a612e1768795a2128e82ce2b4b8a122d43d88d1721d4c58a1afe1dcb18731269798e14224c5c93d10a4544bd331465546095723a2f89f84fd31142878c715a4742f94b2ce4c8ab85553d26224d0f31e5bc475670be4cc3f097a9e2125d8809264f84fcc72ce4748d83724627c42a4208aa625e4d48852e24b452d492b651452901236554388b91324cc9493f4bc8e92150461c1b2314bc84f484a4848cd94c42e92912928c438a4838a529e90914d2e44ca1e27a3589eace242b08879822464f93322c22c3652314613c4c84cd552fe4b4608c711680880aa62469f91d098a9a5ac979352028786b49c034a8653d212f23042b55316a27aa482097247453d6b2962864a89e9431725c48ea1224c4c92743cb0821ca118aab9670be31c35ae613e0b931c9994f4fd0d04c926242a993345c4f423a07e9ea9a55d2309546c4f5552b612aa189e8260b54f5530c109e19d4b03996a1829e9751164c46284aa863650f05689527a4cc4056122e4b49894b4fcaa9932e6cd89e92307c2a69e85e050a7a808ad07343d4f0c118e1cc8088ea7a25c5f05a9091d4869411094044c86b2ce4746c9462662d4879670c1424ba9170c12540a69f97550cbb05312d346808972ce12626250c4f2964b4bb1721422463095a264398a1a1e53c0751dcb5172176a092d29e3468099307748c404990a65184248aace28c608532022f9174bd37)
(k 8 24 0xa789ea361fc3468092a9f97f17251c5da466241798f07f04f55d3321e2aec9843d7554c27e2a46c97323a63d1b5842542654f2ce14c4597f34c2b4ba8be26623a84a962a614c2790d0d634c9197b28222cb385f2c253c525a328c1463f8c5126164848ad05e2d44394f21e504ab8b90a617ca5ade29621e8e8a5a524046397125a2963593110f574a493521a12d2848488b10a252264b88bb2d48682328a4d53f06b27e4f5671330fe4f4b90ad11645c439312e65bc2b50f21a2d57503593d4fd2308707f2845f10f132518c50a316a45c9a90d2622944c8b953d4d0a321214aa085c89a087184d909331c46c5296a212146c98494a4142a48f230a8b85a9170530f21fcb094f424bb0a34b52f))))))
(br 96
(br 105
(k 6 19 0x9325e20c4c8b124e4cc3087d11621ca69612d605d44c3a897a3e52447d0d04e13e258810c224d1726e1ac2643f8a61665191b)
(br 81
(k 7 31 0x11f21c2384d0820742f843cb31e43e87527a2844589505da3e4749393d1422d43a80b07e2542b0f62a44994e11f0f6539271fc23e538a924e56847ca708c51d6104756c22c3f89310f21c5307b48c1951b032840a1e284468710ba2b4b30471f421d1b0ce17cb087f0ea254832262ac2ad2f04d5570fa46d1f1ac21c9b)
(k 9 29 0x5982cc9aa5210eb289545c0952cd1715a4f45a9621791324242f91308712cb301f1cc2d89a93622c41859926b083395626a3d923012a98913296598158be22694889aae1ed175ac252418ea1ac5842122ae94a1e2841f87b1295acb092d4f451d0d10d4cc4a4a3a9e2ae9189e869202558a58bb1562c51705f27e35845cb590e2ac919332b653c9f86717f2022b487a4e2fe1d45a8ab29e4fc43a961ec4aa6253827a4049face59855a4e21e58a362362369ea8603c90e1a4532d650c3e8878ce22c328732c21fc5d843abe1ac9385729e0fc1fc7b2469b889a5e05887f2125249e96627a458ad14351c268d114227ca713d48c214931432544fc279761740ae1ed431525e4568d111612c468f213d29c0f8d61751a21ec8715a2844583307e48cb38571264f53714749c8991706b1262d48489910a1ec214154854f4b198366c24d671a21ec3a9350792524249504a976248a29321f44a4a29620930be03e2a9664b48110303c2ed4f15a538b191311c132598832340e64fa4628a548438919a21261453d1522ec89956ab889a5e8f82ae49a7e54cb98ab15a57ca682b69e8954fc19d23103534b983da4e17c49c3329c52c4fc9550c49ca18ba04d29c4f07f21c435170871354f413649ace2ae5a83f93f1264a83f89e18c3a9474dc26a9e8ad28e0d62683706544929c43ad62961947d16b59c21c538930d64dc5583740c4f52347c13529c819230a662c47d6755c29d0d13d4cc9894d11d50c24c610a94dc388539421f4468990a722c2545087d13e12c318931fc438f228610950d0122e40c50c6b0ea4cc2d64d92651c405374bc10e5a89e8ea282184ad053194408710b20ca3e84f90a2122b4951291e427c9913d16a8e88f89f08524e55cc287d26ca944cc7)))
(br 141
(br 139
(k 5 21 0x15a3649a94f0ceb38fe504948772cc29c878a926a9093f1620fe869630b334c3887b0a713cc192f)
(br 151
(k 7 29 0xa79a64c4b190121e2b4628f660c908d10fa2646c84b8d610cc987f1dcbf84b90e30e9f8a3ab609128c8086721e16c26a518a69b8bd9372fe53cb186626c28cc1a4e10e58c3f18f4cc212518d316263c9683b2ba10e568ae93225a5285187e1a690843a6a1464d8428a513226cb89012424d53f09e95a99847cd351c34d932c6b3849ca30910ce28c832acbf09e18c91893)
(br 95
(br 61
(k 8 26 0x14f04f25a8f83ea424f49721a67d7b2de5fd470698775ec4a8b515626c5198315c17b4dc5768c948a3a1e5ac458b988b0fc21a644909832fa58cb5af653d5f10f0ee43814d1f08690e9ba860a31a62d4671361fcbd853cb8a3e1a69b89514f1e49492e14750c5714726eed84dd4f3065fcb99290764744196368cb5819d4322d8f026841a12ae91d29e2c69484d51f21c23e9a96131e53d310698c21f5210833441a2909912625850d2be10d47ca790f2421e46892912ea1b0e286286a3826a4b468a8eb1973306146a1a3e286af8c9a6e0459469bb460765294e2f610e434db88b14e3b94f2d62b4af94749c51c9a8a520263c1986b0fa314cb95f2622e669aa614967d33)
(br 43
(k 9 31 0x2445a9091a2254aa96b0f2524548a495a4f44d86994668c0fecf8a32aa26cb5ade4fd370c9ade5cc568ab2b612cd78951dc3a8a7059902998831351a25ccd09a32be4249e8d09351362a481156524428a705d27e5953313520210a9b9470ad34d6b09aa622182a25aa7e868d1946b380d128c28d0d59c5aa6e554438430ad0438610fe5ccb3a6e2b4911365c48e96634226c8515620c9ea861a62e2404a391d2cc34c4b0fe28ea19910aea6e505650a32a44dcb50d12828684b90a10a1fc3b06b4cc2185b13735264ca89362ac41b1e21a51cb8afa28e28c28d1d14e20c388ad14d4242d453a0221a969351415749092929410a18a519554dcb597d15620c5ad6728e50d4f041a02106358670fe252ad96b2be27aa78a710e64c2984193514ab982e241ace4dc53a7e2aca384894714ea185b486880a624a43494f2649e8529a21f43f9661a614e518d12622544387d1d4664a485d27a364a79210a7294ad08715d2b41dc5993f51cb8a128f829c8529ea9828c9eb060eea794705482547f14e1d4a359c2d8b514a2b49da861464d8538262b6bd89e8989324a480a7e2b61d8b584c490ace9f8b3a6a4a4430a61461dd5304cb064049493d06e484b788529254c4b93b28e43859d432ca53cbd93f27a16d3732608353cad93b26e5ec4ed8f5cd0f)
(br 37
(k 8 23 0x21a4a47720c9d92d4d451d0d29e22c5a93125c59d270ce106438c788b50c34cc38370fe29c0794f0ce56c4598f4fc34cc78b528619c2302608321c332be0ce2ce43843a8643c5a85c91621886a2a2e69b869aa61b21d459ca704a4811b21e46727aad88f94a1b229c9906e12a4b84089914a1b42e8371a61c447d8f20c13543c9495508b61c5391514a435431a63f8a198f68c23ab3a4e16351c93af603f47c6996328604c238b50ba358a1898916a9863c63c8b47ca99672d64755f10f0a52024d4d98d32f6c783f08145459d6b1a74f421269d4316a434a79873365ac9e97b51c3ca6e5181d43f90f34664cb995315221c58916294358ad9434fc1d8830459324b84187f1dc0ee64433932698a611652452829cc7a3e0dca18810a721c832be27e9b851c2e91651828c4b9064dc2c8472be0ed6b167212218ae8beace22a989210ea28cd30871469389892731e4545294354cad)
(k 9 40 0x29e6c8ba2864a8772c61f4ab16a12a348970b3164ae9092523442cc7905d2c45c82e9522822ad9310914f174689216842158310f5cc47c2145d5ac156a38691722a45a95d1c42824390f16a344a7aa6156538559362d650c50d532642a62149f8a751c231091326989386610a1522d54325225c4c87d2125cc16a8790d6846896b1a658ca7825c8728e8f89b8d30cc2142324e12225c3495d0ee1ac4d8459562d43e8cb86b2646887913d23a455290c513643c6887d2ba2545a915202be82ac4c89b23e4292125a474359912864a4879b21c44544d162599020854fc122b58b58ad21a265471471f4524772421472655d0a3a12be94f1a21472aa4a49395f5249094f2ba3442713610e2e96660c2645384ca1e345530990b52447110f58c132429a61c8a19530ee4344d87904c9221f4389210d24a43c96609c3a85248495323e49c8786715a1c4968752520fe4c8792421f487214628a712e52829a4096b0e24843a848a7e4388504ca86a3847cb527e13c1381d18a53c3f87511626c4b88503c5750f16710e1984394a418434a6a8e6cc9e8a929e29533109276504948ada4e5184c86b13614c8e92125216a879630ea2c43c8409521dc538a19061326997d15628c2155b26610aa784188749c1747113d0d6a987e11511f0a5434912a24a4989531364396314e262879331310e21ac6287f14e00c198972b62621f8b929249c5290616b594588d90e256ca1a3a4f43a8274d42949f9330b60fc689292620dd8f))))
(k 7 30 0x530ce13d4a4518b929218c21c204a7146439b14f42546342430e518ee4d46c8b113d0c6ae884a9e10a47c3e93123a554c38b12425749f88b26a3f84984590e1dc3f8ce3450f13549c528438ae21256809e424294b90ce4592926a2d51f12a534508b12ac2ad611951741e4938b12642144c8d608125c2e89313218c9f9361c4029a8645a3e3d8d3))))
(br 76
(br 171
(k 6 20 0x49a5e4ec9992326e4fc8094d12f050a268098e18e2f880a6a1228a92911f47447c808a757c5354f12f49c2b50f10123e4f90d)
(br 95
(br 176
(k 7 20 0xa3ace44c2caa1850d154d4b594d22616550c359412b49988aaba2aabd9034dc12ca991349c8a86b16b6ac2493b4bc2b92d2e212ca995d14e4749f11d32253cae94a28e84850c7f1134bc4d9350fa27cc712f2129f849c35a5e8090d)
(br 181
(k 7 23 0x12f47c4f9652a653c999452822ca8e93f1312b428d4d12f43c26e4bd1f1095dc4754d11f51ca30ce2b46988b0f623e4b84b25a515311371a325d13052aaa2b4370ad21c43d4f1fc2825289a27e474a69352a69485c89aa5e588aa94311f474c706ca620fe9783d9461f45991d25244c8fa4e26e3650d0aa89aa3e0b520c51a624b4bc909266979712a65748991d25222c86a021272b4a7)
(k 9 29 0x3f9222949490928a44c3f92d14506c4b515129554294ad4bc4a49bb8a26a2d54d09136443c8f89631e49ca70060c8a3e4dd4322640493b4222658c58c8088094a2824a5550b514a878b94bc44c4b1674741028e95525e6c81fd1d0d62e4bf93f18e49caa9130c447c9b94e23e097a620d93f06244c811b229a80927101474ad08994a50c6c92924e47c9a806b288f9552624fc9b94d26629cbf90f24e25e94897a2aa78454a68a78b51729a8ad21e978a70a750c2583186b2521882a1015449f1012c40c4294575312124b4295294bc568aa8b55342622d4b49094bc9388722a2ba9485aa8626ab88662021f85aa3a5fc47c4b135364538b393703f8ae2b49883f4bc3081b07f5344d45f0a194a4bd3b083136878a1afe25e4d48704095a1468fb4226a6c8014ad10e538569350c5650811551229789d94a23e8797f53c4c48096921e4549f1012c43906326e868a081fd1f1a2988d92ee5c442498a6e54c4bcc72fe4fc9394d25215a8988f84d47f4bd0f1311b243c9f1350862629394d15a4b4c09711276a46c89aa1e44cbf909252714d096d4044dd0d1152c45d1710314d4568a52c65544d41a2b89312d2504568d0af24244249694ab2a860ee29453a9e25a4d48e8ad36458858d3540414a89a9a25e404b51852024f89a898898a6a3f86b2da2868f8b8a5a14f5450110f2c4aa94d1742450d13529e44c9b91f22a4345395523a93aea2f223e688b126a6442f89baaa2aa2e49a96916a4ec8aa860bea2884a9e54c879331374742ba97a2611d50c8989f5fca689a851a5a604b697327634c458b32fe54c8495d26647487a0226a4b48fa7e146938518a784f9a2554ad9434bca59792120b29a2978ad43c4d5010d15fc9393f2264b45051d26624ea688aaa627e43ca74c44b48f97143547)))
(k 8 29 0x1261268f9352fe4748a9290ae639310f63b88b2862ce11634d7f09e27c2e49323e21251c9795a27c534d31fc498b54fc31d971375cc1f4650771a622ca18404ad126439295743da260fe938d916220ca786b16625226aa785f2fe16659c1949f2fe4fcaa88498e23e31c4085f10e9789522a568978ee8b84a94e14e518454b143c29cd1050cad2624d49496314e1f4c712924625e8995d4046a44f1010a52b49aaaa1271fd1d07f1422f84dcc712a4d51701749a8fe638a10f64f86b1462c44194f21e4d90d)))
(br 147
(k 8 25 0x2aabe96527a664bda621848089884f9034053521e282a388096a202d18a52fc69913068a622945ca4221c25aa88dca42554d485485fa7a2856113d43cc494f14f5246c8bf8a397e4bc9b8c72a6a697f2aa4fcc489b1a6b58a69b228e9988b14ea69333366a46c98f2aa4849f949514878954c48a90112d25e22c2f94f0b221c4f8a127e2a5131a25684c56b28e4745285fa7a44cb3090a8a5549689504fa62584b592107e22c509471661ed1321e4548ea2e11d2b428256a26ab8a489b2269491f)
(br 86
(br 151
(k 8 29 0x14a31ca493f2464542049f28221c1a8550ca2149e89547ca192d0a89ad47d7111f1468985295623e808750ab48c9f89b17628a0da2e889a8e1e450847c555f451c8115d22a3a847c972fc514650bf902528a0a021422268fa7a11a2444546120227c9531c2844dc89989206528a291a20c5185f93e51c4b93d10a53d4d08324d090a292d142594be94d0f22c44993d20236420449a7e89a66282908102989792c2a2840a82282528b108998e96869a9231a5ac69a6e1651755514d25a5244d9372ec25c5c88d11f1ac6c8b129a56c0be4ba265fc4d88724c0d325c5888147c3c8bb10621c34c9f061624a794d4848aa2e0a48fe5fa1e14645cd1)
(k 9 28 0x1022e452447d492ca25ca394526eb58962428783922a05584729c8b0c22544890210347d09096acaae8c894a0b59474853d27643c5298926244c84a9e08e27aa795323aa08b595d13d43ca29132760e45294f282be97e26c07f474d78b2a3e53890afa5c4a09132ec2ac878e61654b44f57120227e8985fa62116be89b2422ec5d16527e47533043956918b38b8a26554b297d17e22658cb909b93644ca503c9532fd4708a9222855d098a124849f843a465484c565246a484083c8fe52c3985497e1569f8919720e44dca529c47413d425a72049d89ea822fa5c89ea8e25a918a4aba2268085c94959429ca947cc712123e4542588527e29447d0934422c4dc545412e24f422d1f29e29e8497d13747422c470ae9168797e344b31210b594e9f9092765746894126614e988aaae61a65755b10626c594b313d18e1c94505f9912e6a3a260bf0c750d3f2944fd571531332828985dc1b424425a716b1cc688a394e11ca4a6e2fa51c909011a2364a493117407b2e43aa2627cbc89b06104b4c4c71562dead8424972cc176b38d31565046395b1368e8d911352c5885984fa2690826e848fe408988bb29c4dc5d521162a484b5132129fa2e22e2cc9b8a2a264f54f14329e1641e9010e60b917355448a425948097e5149d95d26e4248b89b10922e5989093e1664dc5d14a878879131722a4a590127a28c9f9211a626c5392615f4dc5153f1a64849e86388b2e431d7915224c518b11764cc6c8d10d620c5394f48d4d))
(br 135
(k 7 25 0x1ec3185998951d092024c4525210495f442490a5ea18474bf2944759d14d25e5482d53125eb5854a6a14f07f424bf1525345892110e2e84251f55c4bc598a945417c3e88b1223444848f94f2024745f8a52d21fc319092cc2190a1523883a8a526a22ca6822c8a8f65383f1662c4399572e491818c7f16a14a808c54a4498474a484f4a729e3c81f936292628a69422c44249110914d29c9a8b217423e84ad221254a864a43b8710865d89f)
(br 171
(k 4 7 0x4f4bb0831dc42844c9f53c388898a73442c4d3)
(br 181
(k 8 31 0x5550314e474808712fc2fc9f15d61428642a7a3444dc9b2a622c25cb312f51c20422c6295125e424a79212ee58c474a708fa86a389ba0254c12e6c93e5f8d30492c57508111f23a5444dc7529e5ec3150307522c15ca714f1c44dc9092f51ca981d51f27cbf62412e89a9a25ca49312ba4d4c19b120653ca18794bca288b2a22ea8e8b303163194f47c5391d2fd892f652c4c5b712121a44c8a88b246ce84b1a6534cface25e25e6c88b2125348e8a758449852497a6e51c22d4d08e5ec398a38be20c4b9032a62620c68f94b28a4344bc9708e4248a92311644ca68a723ab388194758415c9b0572cc7f0b32ec30aa18a122620c218372de19c8485d0e225c87)
(k 9 33 0x772523e8c59a2558b52b6194175130d69783b90a22c9b8b30d112c12c6887b20402ca50850ba69812468a8e8f9131069688fa824f44b53118f674a79450791a244c25d3511f674424632069784884c52d174a2b4225ebf847d2f2064b4a28b8aeaaa84d52d1a252ca290327a2d4ce90927c1b296a0226a0ba27cb282e9b2978490fe29c2587504f9a21d41258112f44d4105d20c505550a3a6e968a39416851511f0b951c4d52d0f2674898811c44d49b8baa8e8e847c47ca49414d52f21a44c8e84b14ed882448a94b51c899a112f42447d012065144f91d2142261094c4a8a86a393d2924ec5392d21a47480ac203ea6a1721e44894b27a5051f1091b252cae9513448197114b5244f57708313e8988fa029784b21a29d7d07912d2e4175574a893b594b394128a66cc697f20684854a3a1c41e5351034044dd612942122128e94527a58d4329e404a49352faa688f896972204344792d2524548a092f2c64f4d899d13627cb089222c1e4a711f21451d7f019d4727aba88b0961e4b08815c48091d14726aa6a4209720c4f91d1371748088b1015c4539a111354c9aa525f85389e966344558c38ee2944b90e226498214ab2264a48e8532ee4dc438831432ed23)))))))))))
(br 91
(br 108
(br 139
(k 9 28 0xcd28e19d2ce4344090f52ca38a590e53ca08164ad2624d49499a0b524cc50872a54d2d62c53713e55c27c568aba6a27e528b7937634c78b3afe2aea795922a8c94d0e21dc428a90fe21c4593713a8688f15715710252a1e1a6908515715244dd4717121e8d88c843d1910a4dcb288b1a64b4a08595348d972081464c511d4c459c992cc21e9ba5e58c1520ee4bc8793f0de11c3984f534a7a6e60ca983b13e5d823ab8a5a4dc16256ab249c988978bb23a5b437a822ae948235312323f8a2a9e484869472d622d1304c51326e978870be26e52c9689ba5e232898ee2263388b13146c44cb11a6264294b313151c1325993e23211e9aaae176868598933156105ca822240a65d96211e13e5094a2822941dcbb08b2c4ad05dace224cd12d1122d42c51908f4543888514a17c239020ee2043792f1526988a85694a2049788f1ac4b428489976628668a697686834cb895a51c8a93229219a9b9132a65cca795b4a507)
(br 134
(k 8 41 0x11d4dc4dca58cd2e65f4a19133065c4288ab0e29989b9334d44756713509b94d166429132b6564a59432a27141d4650bf4d4a289bb5e8e8a1a5a48c8a93228646d4f0d31592de8eaae26e17ea68a118a55ca194f19a808aaaba2b24d4a6a7e164589190da4c43899512e2ac438892d65cc398932464d4328a32a646c0ad6d14d564a29512b61b92fd1335e136ab87b474508c52d434c6291a1432fc535330de234558a118a08b4cca188d162654a98ab2b68d95d24248c8989aa2a19aa78930ab2e43d95751c265611352764f8a68a68a116a46d1d11d132ad84c96653c468598a795b17248c9fa9aa3834cbf2a42cd6104854d53cc69a308d0bf2648aafe59cb98b527c276ab96111a5944ca0244d2709b11619a5ccc796b0e653c9f93b2ca564554a327c3288f1521c43b94711228422c4786d2e422c8d12631469a0e29a11e26c9d95120e4c48a9132d4535330fe27cbb)
(br 144
(k 8 27 0x19a4b4752c4ae85c929294554c511a1a68a894a8a52c298bb10e8396115512911e459471421766295b04f95d41c428a32ce5fa9a1164a4588a946c294294aaa9a2ac4291528a21c9d92918a0b141c428c51465fa9226693827d2f4d453c5f97943c2fc0de4d9531a64fc5593b11e4cc8d8a90baa7a6213553ca397f2b25549489f2cc05da0e43c3588f314989552ce2b54d10709996d41c5592321e56cb3a9a21c9d94a2a441cd30c52fc5557910f57443cb34044c51d08b17e2345593b2524d44487310211e8782350f4c48e92314613114d41c5691621c9d8ab1464750110f14a59840a5e2ed431452aa1bc3895d10a252528568ee5d4439611562cc8ea2608b14d11227c752aa60c94844c4f962214bf10e3150709f204338838c52865543397515a5d88389993e4d4a914d075554698a946c27d2723a2cd41)
(k 9 30 0x4dcbf29e11934c9f0b524c4cd2d2464c41a61375ccad9012a48f14d0d327c51887282584bf11933427cb918a9a82c48e97e13127c6f1140b54c47317e4d8998d329e43cb388d14a284569531728d84741acbf16217c468a508a1fc91a7e54c5c8a350c14a514a90bf28658c6986f4a50703590103484f50c6989f0ca4cc50c851465497e2ac49827d350ea43c2f91e1a6408731122944d8a699a41c509321840532ce50c328752761b49892910e9f95d14634ca792d22a5f87913608c91523660c58a6a54893246878cd09493e594ac85328e5550718a458204a926a46c5696125a55c2ec2b50725e3151910714c2c54303588b14234ca39332053708390f27ca512325e2a4568a1262315010c2a485e4b5a622ea5945ad672f6284528a099a9f8a18d328a9aa3a2caac93b30e9b88eaa226ea584756b1432fd2d1412868a84fc4d9852e21ccbdad69489bac246450c46c4754d4dc8a91926a1cca5a6614b2ca8e9592664048a856a6251d2709f88ea364ec8c92922a52c405354dca3aae14a4a55d13f53c4d4264bf27c2ae14a94973322594aca9e554a894729650c8a8a688515a154ac97e4c44c92713f2628d9012f24750f0caa6a28c8a88ca862764394b2b214a8098315626693893a822b294931524b30bf0b30ae8ca2949929e266ab8808a21325592324e51c5d8408a54bc5150711d4653f2521d513))))
(br 99
(br 131
(k 9 28 0x16a314428ea2e4c68591822a4bf9631420972243c8412422544f8ce89f16a2aa4294216a408458b5164b684fab24f42d44fb622de4fc9e94117c1bcc109f26c2d4a904a8ea66a521a6b993e5088527a50c9fa52314b28a927617f4a58121a464b8894a8a5b46684da6a2e54d037942195284a693f2823a8b912c12d2844288b03e26cb985744c4b93521a4ec2381841e4530e23a90d1560852ea5349a89f21a4fc7545c1d48b0692d49d941152aa84f89518a12c478b62263b94a25e27c4d86509f164a28850ae1dc26813c751a622d150a124c2946109f09f44c892320ea86833034c29276aa8ab11617c4d90d0b24643296d28a2049519a4c846422e4580a5544b41f0722ac388a491225aa093b2949e820a2a2d411e5283aab226c4b5411a64c8529425689787f2ba4f48a89321a29a9088a92150422e4989b25e455350a14a42143f8de46825c4bd33226334908792da2352909992f19a5ed2905564cc191345c29a94a7a276544a4a82434545150b995250c628cd27e9a8454a119a5345688f35629a3b94327a27c315414b426e16d2f0868a60a6408971fca188d07626c1b84716a4ec4f94a5d89f9271a654405d2053315aa489a8a51d4898a29320935655d0c526644d4d0b526644c9e967133574a894216a214a4a8228a534a894927a2526992728214d266409191494a44a94a25e49d35286968ac8628c39432942aa5294234d3327a2c29a850926252aea42266484668a51265448992d2c656cbf845a6e54c5bd272f2266b58bfa826bc5a98f5cd01)
(br 137
(br 150
(k 9 29 0x2848693113224c1ad9711e59ca888b27a0c2a6e26c8695d21217c949412a661c558d355d8f17611e3f94316716711e8e82054d2948486f14d574475591562a6948a695d1725644297355c4050d2c603fa6e4c88902e8698fe9b94a2145353330e5cc45553156568949532b25d921142254d31851942f9752ba564285531371ac6288925213c379272b660cb68bb2c655d17056a4ea081bd4d27d7f1592122ca5691d1264cc42448c568870d656c5755508f2945586f1d45d89355c0ca2b55745c534bcaea09a4045da320f2264cd11d0ea60819499212304424a55042ec5683889940449ac22c2266b88868a994aa08b6a323043f88b24e4484cc84afe5742a6c49212945751950c2ae3a89f1265c8529013149ea7e11d0995041bca534e2ec54cac9412968baae2325fd290ac90955c94a6e25c4fc8b026d3718266cb190110a48c4b8d313e4789333e5cc2b95327a14ca088b0deb58295372523fb5e14a0892b5171720730731fc14cd319a568890a119c534932524c8ac87542412a568b21bc4dcae84da9a164478ad2b25c4294a194259cbb27a0d224c478470d621541077176224499410de2ca298508d62ce9989713712c2c89513649c9e96b25280845c6f25234c4b96717211e4c93e978bc8568bb62498895126554b884ca9a15aac89f0d62e4df)
(br 171
(k 9 35 0x3a89961cae8ad03b95d554699564653311d264b995d27a4348cafe1e4668b90be2cc358478b5204144a918f2ec2646f11d2545fc4085fd3f31e12a2653323c2d5191554244cc67176132288b92d64985c9092341bc23c8c88d2ba19c56afe63c5d94a9b82a68e97b2b658d3f21a234b98972122adaf13f67c475150a0a2a4242e25547729a8093d11a34d2f1330448ad05e50c628b34ccab09f8de809af2965cc4b95322aa389793e2964fd1710918245ce79bf2fe5b49e9972e625c6989f35e474cf85f0de50ca9a5223a202137475892ba28a848d31720eaaab52252ac8c48de5344cc9793e266225971175ccb082d51d2b44dd1511d32e5accc9af29645c4b95b2e254ca197351c534ca9792f62e4cc96b22a424979292ba9e8534535974ccb0915434a112f12f0a1424d7ace1bca294b28651ca990d23a17c404504bc89f4741dd83119514c38b9075424b08bc8a5142ae8c50bd8de869434fc94a461750f23b8ab28e54c8b88ba525349ea4e24627a978a137c16a9b95335e67ca29472462822824c835699b0aaa88e96a0a55045ab9a19450491a1a2b2dd84db2e266246c28ab28e34d4d0a92b42b5170ad584152ac9234640d61846728e58d4509327d3f14149c16ab39551a62ac469174bc4bcdf1592025848c89f1be23cb597b3064bc93a7a0ce8a84c92f4a485)
(k 8 24 0x5344f827caa9270b51a64ca9a2544694535e302c785a93d09e51d4318f14d34c3791d5ac8a8b68d3294a1137504284df25e132189534534a912a989232964cc2151508529ab889faa611aae846a7a1328c84393329426629a9f94b22e49c8513e2ecc7a1a152534534b5172132aca12b8926b697522e27c569192d62a46999f1121195346909f58424c989191a6584ac8ca0caa289bb1e544d791547427c4bc932f6224b88b327a1dca195d4a4264938ad2aa6f84793f09b0ee8692713e2524c480a5e34c514ae91226214d7315a4f42f29f8d322e584c39514742aa9793725254c86927454534df28565)))
(br 79
(k 4 7 0x16c6096a4984304622445847)
(br 89
(k 8 20 0x16525249c2b95b276535331372944754126a4548c833a52252ae89b91d4242952711a3f850d010ae56d571320bf9328e8808c20bc254592e650c2e53d2424783f85288f2ba46446a9a504ab93b1325681e5312924d4cf92116519a9b95722a4a4d789b1574645bcc145c13651c949174749384d8ab25249d0115ac789b88f24e0f4258592764b44991711a628a6943143132b594b28242486967534595172a22d6504d32762ad1d09b28a4652913312d1fc988ab2822649d8de23aad812a84a5221c4254d02322c21d6115626e6989aaba56c5654107715a4ca021324644f48c93b474b589d8ca2ce33890ac25746093115756c5685712c2544dc8b212304c515751d3f)
(br 163
(k 2 2 0x17353523)
(br 139
(k 5 17 0x988cd9732ea4797f534cf93f25e3353709fa9a25867047a665d89baa660cb18d3)
(br 155
(k 9 30 0x8e88e8be21c4a95d2929f9411232949a82053f11a498628c12469481990a14d474509291765a8194ab8ea0941985d1573341186110e23a49898a1a4c8a686722c474a084d46687e1a45294d2de2648692355c282474869314fc6524e27e4f52d1161ed010b508d4244f0b50f20b7a664fc6089952c751a60ea328a5a3224e8088094d2b62588ea462860b526c4c8895fc47442a3250449d2321c2644592d276504a590967c23a4b56b2861ac475790de524ae88b099404849415d42656115507321c9694b08ea464988b2760f269933052d1d50c699331ac4242d86b10e178ab896b384485310225cac94d0794644c8b2016a1ea9a99a3a5749493512e9e8294428b525a4c4aaa024d4a293b22a574258d34bc10a2024c9294644753d1094bc264650a20d69d89e8ea4a97301d51d21250852d1d4b4ae89da5e2968a8cda465241aca5096a3a2648713b254a085348b214ad0a69264ec4249512e2b44f4a10f22ae2851d11d1424a53311d2ba96976478278a890914a4fc5ed232c222ca5a920ea9e9552ea5ecc4a3a4d49391509ea665ecc99194041843a97605e0fd0914b4a42795b1092f6334a58cda460f25d9755bc27e4649494b4cd7f55c2522124fd41525a317f08f1334f44a8cd0d64a4b093124e9f97b25e52cad859d2322ad1aca14d4f4918cd2b6254525612ea0f69788b1323784a41bccd2c24344aa7e5dca5a5a4ec5fc534b393d2ec9aae6232614ae894a7a4d4cb97b2465340ad0fc6b334284c52b6254989552965845daa607504ca7e8e91e22494935087132a089e9161325c9a61021a623a26423d294ccc3941159334a984c8de32aba894a5eab93b2e6c7826ca08872c23084d9321025bc9888714c9d9730f634ca59750aba7e1ec699754245f14b2b2214979412ea5844488b19a24c4a8979322669695d1fc77)
(k 7 28 0x9e9369193306615a558968d658c1324245d92126c9186b0c208c328be0eaa584796a09b0ce264732c62662f90a296a486bd3d1bc48c7f50c55caa92634d3f08a8949364842929492325a615bb1215852929a484c38c1152334989592ba4549e97116a8c8a4a6a2e446880932a18808a0a9249823c5046150c50d3109b1ac48d3d08f234ad1a62c6aba5e25e3b93b24e12125258c33ab61dd73))))))))
(br 105
(br 131
(k 8 18 0x12a2c42695a52a5a1322344a8ee22e3485690a112102908952842b2504ad16d4fd651672429a896a7a1210ad4b51705d4d4284498690de624b08852f2a4a2a1212c48a85b10a10a22ca53025cca79650ee8c84691e4a48684cafea5a5e4fca49410aa252525210b14d41624d48b3341754b5174dc22c4d05394145c45cb1604a88254b11425350d1d42fe9685b0f212d1421e49b90d1463a88925442845295550a12a424cb12aa90844a9223c6097915a12654829a9e1342043a8ad1dc12a909425045248513f2642848d09359501)
(br 151
(k 6 18 0x4f48ca92a79672ae4d416d2d26624c5093e29e568568a61ac9b90922e25a1424f93117223c5f89f8850c24f48c9150894244a95a1524645282f0b24545884b09e1a4948671351312d13152547)
(br 139
(k 9 23 0x2de162a785297f43427d592521668e88e8a60ad4dc6b11d2524849d92d2c651cbf89f4fc13e53a3219a27c1e5672c651ca78aca124a42ca3ca6228a52c2c4b34641665257f21c4cc29d3710e174668712de3a88697211a4741e4b3162174ad09f15929cb28de2aa1668ca422b259cbfa3a2b41794124e5992926248408a9baaa2caa493521a12cb18a91261d46b014e66af223a3a82652d11a284a08a92b5371552c4555492526dccd89f26a4ec9096328e9fa9a29e2948c93f28a42453c8ca6a4a4b30b60eeaa87b1262844493e21c8e8530d613eb194715aab88e82cc51d6512d2b53f35625c0f82f0ce11921a4e9290e21ec5093e14258817c9f26eb9a9a0969664e8b909d162568aa8ea6bca28b49122feb984752d0be8c899a960dea38a0a4e4249488491912a5ecdb9852ce5749f90d162a7aae23a10d1d54f13e5d44a89e13227e04d0ee56835877214599810b327d7f12953c2b49b916434264b95347f017caa91d1dc306969662945894755c178670f64dcb592111613c9487f63d13)
(k 9 31 0x4041a42644fa9a2e49ea5a5243a8591014342a86b2362764b5550994c42b680a5251c226a68a52324c422c7521a2551d0969322a4ad15720223c04284b534594479325051d2c22fc2ae4ca264c459c5096b46c55d294fcb993b13352444c404bf04c24c8a9490bc4cd472a42d68e8c209310a2548d9312822fca4a7e1445093b22a5682fe2a51d534a714a04b1dc4043f26455d410b1584a789995a9f825a9223a6091b0584a723a5ac5553314f5153f2ba28c1328e25cb785683d2324a47f08d23a525352760992b42b43d1a71642583fa9e5f8ab839a264796617e2348992d2ba5544a91514a4744c929424172102a48b103b9192929f8d9a265bc94966544ae84794a23a9d94528ea682f09fa9a9a8bf8fe29a498950b24585f88d8348852fc8a92923a55cb319c59caa8ea1555342b259cbf8cd162808249123048a91914a0772b2284668c14fc47a3a5398f2de0b116680842a3a45829c3393514612c478971722754d0ea2c452858aaa4b4288532fc9da1a9b84649e933534aa91d31e2d6969132b65052110d1494d41675244c8872765e50114f56c27d2d1014dc4050d31a2cabf847a3aab84494f10a304a092927ab584355754c4d53f12d1625049e89510a5f854c9a982a393115744c9081e89f9425049d95713754c5953d0ea19c9a92129253c48d472ce0ea898a4a6221a5544692115751c508349622628992923a2829d89927c30a4fa5aa689f86b11e2545393d1315248a89ea4244cad05489fa3a534259352fc63c9fa6e14e3a89fa1a2525254f09919c4d5670612b45354746d27))))
(br 102
(br 150
(k 9 32 0x9b9668b94130649c29ca304348b8bb52d070de22c8093127a51ca089ea4e4f963117107179534535295fcac94126a9983792726c9184a41669b91915625c93822a96a695b28a8b92344c49c2648c829c98a2e2e45291d2a25849a93e314aa84fa5258c5d9015355310d0bf8a341c9f25244ca09476bc21a14b12eb3a326bcb6844d0d5049d94545c5d84bac621aad859a6a48c518bf9262b6a396127a55480aae20e26a999412964049896312654c8993722e2cd8f0b126e8c9792662e4b1a9a5ac628bc96629a528c3859a6eac8bc91940422e899022f2948409372262c56d1754f44653500deaba328bab62aa1768395622655d67089a321769491d0692cca592a2b2869311570dea09270b129a4c4ae9351260cc239570ce52c5d8b314d4dc56941584585234fc8d89489b8852522e4869234fc4349928e505430839434a429444a3251c45cb914333e9a858ac22625991b23a505210c58732ce2e289a2e20e40883afe58426d5b11714d44cb08a60e618a2c5134fc59d3728e24c2e45688993e51c471460932aa8ba4227e80889a824f49184a96550d2f09e9214cca18ad28e2542ad1d0a6156a98a72ce0fc2d806927d3310283a6a17254cbf9792ba29c409132b214c1f90117f16d0d15915d4d53710d49c434a31992b22685e54d1dc4749a899a525985993f5044649093f4bcbf)
(br 157
(k 8 26 0x86845d530e646ca097f2de59c54d0d4dcc196314d484998a5162a695109a204bf9551354c48e92911755c869412022fc939332cc2ba5990f2ae45c868b51322ce999634fc2022024e96643c8b88912a264519822ae1cc998b611943c4c8852822d42da860b90ad2cd3102d54d2c287a324a4ab9212024cca093d21a59c931311191628b8b528255486858ac216680890a7a4a44488b13229a9393e26e53d2f099a6a15927c9ba322b4b19432364bc45d4d27a0a192a1bd354a4434bf28e40507)
(k 9 33 0x52c4c50f02053328a52d1733249cc295d1731fcb78b92364f42aa989332825fc89a7e166b0aca0b327cbf12953c45d19053a1e9a807743d3112a8b845d0f2cc4c40fe9493f205172aa1662c94f2e26154d1294f44a4690813043688b92a27ed49591125845c8879550ee4a53517eb282d5174653716304989f4c51314648c5f9334bc43c07929cb315a584ac8895945a89525e4cd0111d21ea1846d2941c0b2955264a5a6e564a28b513e428b12c24649393520e23a24cba96b14a2c48c9692b2574a594524e4d4bf87f17627d1743427c4cca79272fe51c5586b44c8d8811134fc568a2a32266b78a320243ca183c88e982204868b91122643a96f2522b5370b32c22b4a2823a322d44489f0b343445d132542268ea4623226d2f04f99929e5992f2822d53d1532024f413d3318a1d45d8b513e52cc996313251cb993505e5372cc4f95d2d658c5a89eab68792308eaa666c239b310216c4b8ab2962d4c99331362ecb09472e6868505332a62e4b09512965145989fa3248c8092927a8982cd1d1414ccc99632a65cc4b8ab29646c9189fa6a63d6710f09f2cd6f117226979261460ab4744cc8da8266ca294d30656c949354fc33851a4e26626689a9e58c2fe3989327c45cad09f90d45d471372e649cbc94f0b231456d1743c21e9aa7a1554a42ca5e0ea21c4f92f23243c4692914e808214628ad26a5545295b13e9f9472e652c4cc6f24e5bca78bc91714a5fcaa93708d53cae852a021c456a1e13e5c9663baae2c204c4b34dd3f10d5044c886a9e19c4cd2315a0bf4fc9f0b324c0b3214a19634fc3a88913294894a0e1324a88388ea6258c498ad2265144a49f24e0854a45694f2f22e4a098553441c8711d14d170ad1fc2cd5d5944dd191374d48b13111945d21)))
(br 98
(br 128
(k 8 32 0x12d28612a4d8550e6194298b5524164932c46f8bb0c228c26aa49820e449c8d9652da5549890f524a29132f24592127628c5d89708b26a968459be3c85a8e206a4e841d592344ed6910d21409b5a4ac92d17e34a8214146c9383496224e9a8b5ab22d28992112643c214a72cc29e2d45193f2c4a108114d22c499330d2564609132861352549d8a6a9e838879664dc2cd571211572cd271334bc4fd4109337c5aa520b11a4948711292ec898bf25e2529089713b37c25c29d290d623c2e8610d2508a329414a458b290a4ecab90f042a42a781e4838654d4a68d22429789688520e43c9786129a6082c50f26641c5f95729e2544089d1763049194e2d51910d24e43cba853a422428d89094241c41c868932c25d829c5287b11ea69270ba594bf09d4bc2ec529331214a49792a11a4285993729e41c9388b5043a84a87937c1e4a31352d4770a512a4a509)
(k 9 25 0x55c4fd0d28614a44ca197e37c97849943254294a34d4a38bf2261cc4988511a17c242aa9230e6938a12ae28e48c39a9e0c22fc53883a42424a309523c08624d5514e14ea69310ca4648687707114c2f850a9e55d1709310a408949472d42548ba5e28e6f89a9823a8184948ab0821744397311e5150709685f4d4308a329e555352924f4519432762844ba5e4a89aa620954b44b49315d6049d88109359cab9492628b90909f9432ea54c52d7f14c9e93106621c398a32925389184fcb524c398a30be081262554399474d4a72129b855c1548125a4c424d190532942049b45c2f8408c24251308c917204539492aa584a193127a22e898a30fc0d28992109b902978591131b49a93b27a48c5387328628c6f040a2e6f85384dc9345c4cd0713b17c28c6f28622e54c5397f1462252d0a7095234c108d2b22046d04937c45ca68ab2760fc2f88f2e21b42c94286976292294268a312e1642fd2d10a55c848932cc4aa8645c409371554cc9191312d2942fcb311223410c8f2ae4bc4b49b1472840ea968a125c28645ac224c1d4df0e628c49c9693d2266096217927e4dc3a8b924e9e852d453028c8a117e50c9182c5210214b314d2aa49ca58712e260cbf8d29e94517355d2914d2854f0a316225290aba5ac14b465292764849391b25e5b4aaa2e102254b293f14d45c97a6222e8a88c9292d414b45c5c853ae611e5893d2a653d372460fc398608a7a9a49c304a6a5251c9888ba3613a1f84988b5744b8a32cc12a9da8612a1dcbf1572322688b834a862fc3b9231721cc5b0b912690a6a059a9a8c91b17e58c4648b1462324a8312860bb22e23c8d937464a18b625c269231424bca501a4a5966949374250f))
(br 95
(br 150
(k 8 26 0xe251c9d202504588ad23a17454c990b144c528588908ad2748105b2aa5149894108644c3f8a52cea6811e458839132baaa98b4fcb39312964ec9f1212ce09d27d41136294a393723a2e48503a96741ca992e2f29384f89b0f65ec849434bc13528645a0e2649387e1342829084042993d22699a5e1ec9b8ee26a6f84293129251c3d89a943254c10b914a4249891d26e3044c94609913550c750a528c938771712ce5244b93324ea98c110a4044fd610a537c28e6fab209937d1306fa8e41ca198d3065c49d9135040b61a44b88114e564529272768393e868808808258d610a4d98225c9b85508e9623291508b5541748f1561823f84292a28c214a50991dc13f60c4fd41404b293a0d2135226474a2895304ae8711024c87714a26c518970ae59c5346b28e0fc9f11914327e4c8a29620fc5295a2ca2aa2b51325250ca3915424b3)
(br 157
(k 8 23 0x21a4fd4d08750c1dc7b10141ca7aa6232085524a923a4d4a312f4841151ac8eafe3043384f26251c4b94f15341d330c21622661192a09d2045192f1522b4ab14914622442a1229e54caa94714629a6a2c4a095121229a9f890a6612a948b1a2a0a69388086941c1d47710f46c13f47498947534908a6a6641cae94f2324548d834a862250d10a4584847727c1324cc9e9092624649486927427d4105cd1d714ae90929e548950a513a5684296d13a6089f8ae1414749e9090c24a44d14d23a4a48785709a23abf89526a56c6082951b4dd010a0a364d44251d6bc27aa09372325889a843d1914a434bf955202574a0933535830ad4544848c91d2824245692950cb3)
(k 9 31 0x2944f53320e4bc6f89998225c3d89ea862d44e852a2613a2cc6711d58c2a48eae209927e4f43684116a1dc4b87b1560d659a3a2755303f93225c5f0a503f2a50f0404a2907286504b89a54349921222c8794606b2ccb18a30b354c5a83d2261844493611d4344d89d25424e8694327a4a48392f21e0d60fe59a7e5ac4a8971be2745a8a721c29422c991d42aa3b88b2e45682cd0d0f2939292ce5e4568a95345197125e58ca58b52125148e91523243c2d87b20e4042b89b1292245393e1be19d411165c49e9310ca2c49a9092324e88916a30497829a90884a361949d16a14d19cb10ab224304870a554c9892f22aa38608814a414d6309488110a808a51824a8b914112916a50417a661562cc130aa0d2439630528d2298599625482cc25259a9a3489610a29a5945aa024a4979192c628290894aaa2e40d2948852a45908d966a185281952922a50c428a52cc978599432050f0a69431565c48089d0ba868ea2422c48689494a2d4338589330ba3047504a8a5404b309b1011272cc6f8b54a45c90a14d2c2a796b2ba21cb69150f623c5c8892c62145287516a8781d50d2424648a9292122a54310c1522cc8112a22c5895a1024a45884587510a086989712320f69783496a16a2cc7721229c8aa664f84a8b526258cae91b21e424538892c237c2f88b141127434599091162544f8590be428c128d49)))
(br 134
(k 7 21 0x4fcab91928a2d444951474b883fa8e11d14650ca693b0ce9b94928e9a89193e1014dd7909957423c5953f20210a4a94914228c9694e29aa7827644a3aa08b88cca6a24e5a89312a16c8d919282474b1059844a264f85331e2ac11ca591e2fe37856d4723a9f81bc9f5bc22449d4753c56c56d1d22653c9689d2624d8a997f4dc8da2e1264744cd371374d4a18a72ec4b45896f29e5fc9b8650aa2d44385fc6917613e49a2e2844291b24e838df)
(k 9 30 0x2b2a2926a49621a4329312ca424428ab04b0854f48d95743c989452c641c979331bea4943059442a924bc448390ba28c89952808979421264dc8d14525e27a598df5c52914951c23c538a10ba5d8538b32122c45da8208543c990a71372cd6717f4b416625e949071bea48675745a87510f0599192ba41c2114316625a521be43d4d083a521e82350119453d3b087a8a2c8598df2662029d9432da534b1123262165142348892ea8088092a37c84a9227a2c498a8e0878ce4cc899272cc8116a1d448c29c732764cc979672322ba24d070ab95b34670cd793b2fe5aca5a5259c4995d266464b32262ce8493e28e4a483a821072a4899192762543084fa125d84f90722627a918ac92a12f44d7115629a9b859a5251c5d9434b53f17f26e13d2a410921c852522caa588d03f232514a91571524a8b14dc5585989b0a64584da5a5049d89195349c44a7e1454cc4492944c4f87516a8e81a50727e48c4a92f09f92f27c918b94b48d89192d49c27c9f9660d24c54709ba5a8e8adac637c10114d166514c58894a4a9a924748d88725e1acc38992862d46943c23c07f2552320e4c419cb32964ed3f28227e4f9631234bca38bb0478b52ae5389f43c465331be49a6a0ccae622c3294108e54c9f81ea661648da6e27c2b6499992664d4ae832a6e274b898328259832a8e29a3a847ac629a2c29984f0de4fc439532b25d8b088727e0b343c1e57328e4ccc78b0afe0feb38bb4dc1e459aae16659ca383a91e4a827d7321e2244d88f2c2588ab95b166425490a92848d94e0854654f0bca662824d44c92628413e50a522cea9a0e24e2d24b41e4b3564ae9450b328a4a89b2c64fc4755315914e9989ab062b2a791b4c41cc4649b92655c8794f4bc28a53c9f9952ea2d48ca9605f27ea598f4749392f1614c42145fd474dc5044594f58c5cc5086614d474ab04f8ab24c508948aa194bb04713e5cca384aa3a2d4b144d17))))))))
(br 85
(br 111
(k 8 33 0x8f9a2254b28731362149911f29447cbb1591242fd2122a48c295290b11a22642a4a505f8ea2c444941262a189090a4cc8a85da521cc918d20d24688faae11a9d84490245c4f8ad05317e21c4a84c83994e49c98893a5a21cab8bb27a48c6909917ca985293614e469550a727c4c4a095a22a1f89a89a2525948686f0ba2649893d2ae2340e25287d29a205472aa27c918952142548fa76176404a931c136a1a025c4a385f14e1b42e87d0872ec6885d8aa19cc722a554b181a234a6a4a8349521024f85f9061021f8a30811342a4224c722a5c4aa89f0872b4ac87f27a28c4a90a14ea68254bf2442fc9d52408b2548388089b294a398e23c4e883146244568b11524989a829c2048327e9a89113a224692f248c3455927a26c428a92524bc24c9914a28c5896a0a7234418a512e4c48b89f1325c82948113224c31c7524618e5d89d21a22ca389113e18e538ad1522545188311e2e4a1)
(br 131
(br 128
(k 9 28 0x5485492d14e6289d4d4a689310a1021024e85390a24c5486917b2c4214890ba9082e8851465348fa9229a2c579051a423145494a0734d423ca32365349f93322654d4f0c559414e2526292a534a886d0bf2a4bb08b17e0b24487d17644c4b87329ea08348bb13a13a2d91f1464f88f91a1461a4214a9264514a10a72b42a42a53f2d42840e4b68752642986110e5145cca718a2d43e85cd6d22621c8b28e24cc104e8a11528f9792e654ca589328e21c9e92d266504448b12ca12a538852921fc4c8ad34c4b4164a72ba0b108114262a4254c9d955182295290a75945a99a102174508a92ba2b41bc4d45f14923eac89f10a2b4951355942de9aa960fe9397928212d252999791829782044a8ad1163045d2d44cc4a91f0be29c990a114aa684bd452aa54cae93324225e94834d4d2824a4a1a5a2ce27ca994531eb989544c204509354f42aa252628ad4b4a982ca9247cbf0408a54a49999a6386631c2fc470ea18cb284590621ca99130ee34c44cb98d310e3f84a92612d24c7d0d31645485293a50c484a18409a65049789f11e21d1f08f94a5185288c97e668898a719a5b41c8a30ba608ae93b2342b26683f28e4ec6089311e574ad0a507f1ec254d31062a44489f12629c31d1f06a2b4a08870998d24789d1463054908108f10e50ca589318e30453a6a1648d893a524cc4d48c91f4bc4a8cd2262a4b51891292ea4cc2e91f129485352a22caa084a9265845b4c115a276a69552ecd1)
(br 163
(k 9 38 0x8f98a34c1a4cd16a15a5c84eade26aa789091f0ce9f93b0594cc484851595845752f0b9264254b894f13f4d49da3617f29c4993328628c5c8993042249a8294d11fc1fca328a112b989919f2c4485b70d119cac85d0a72545cd7b0d1594b793f10a4eca997e1a22eca9058a4219c4289697e2d45d8a31824f828296aea514a78cd18a2144f9611824bcb28b52b29e84bc5f89f4d4998852c25645484d4bf2649085096234d150a50a51fc14a9093f2fc4f89910a3145cd3509f53cb68b52ca55c485452761429ea9a081484488ad1622d4518164c52764f4519435644c8950992424ecb499a27ca98a92924b82f89f22a344b693f27a334b093b2ae5946089929a468a089f44c3444ccb3aa2504a29552fe5b4bc94b1675cc42975085524aca5a5a44cc45a3629a5a52108327cbf13328405322d3329cbd84fa2e1dc63ca189f1bc2fc9d96957c14ca194610628c4f90e0fe49890aa60b68832e65652d24262c1189f2fc218b98a673c525af11a1bcbd95329a284c787722e46c9d8a3126db89986e2fe54c8d93355c3454f06318a19aa792e2364b4a494d19a24cba94b24221cac95b4fc22c504a194f18a3449d841982b9818d4325c4993f47d0d)
(br 170
(k 9 29 0x19d0711a42482847514e1fc439425cc5a95d2a629c4387f24c4b8639120ea4293d0d14d48d89d1520753445497e28c1bc47cb5335291892442544e83928a244338388290bf0de59ca593f2a644c86941574335571463a82fca992f1064a49f0ea44c2e8a3114508851290a1565150952264984496a1292fc968630ee45c8a8a32828d86692e4c86742a83457317e6f4668ea23eaea5229a4883f0cd25c5491b48418e27c4d88711e5cc428830d11892bac38ea0e45f85f8d12744b84f8752245485fa365452921abe8638932b43444a9130be2b44b8390de23c2b49113a4345488734c29e2828f9331125e50d28a1544b5210552a4a48268722b44348f84508b504548ba23e5d88696a23e4b5170a734c13a5f92a4541bca11265884b4033224711463344a8ea0e42543494207d1d4338711744ea520ba588a922a6284fd3328654cae9292de1787b11f24c538488fe2429f8ae9322fe2523093b24e54cbf0bf0fe8981d4991123798e12a4388f13a28c0771d55d13a154cd039a521fc6693f0a41d51b03e93214e1792e18e25c3498a0530ee6389714229c4791619a2ca484a098929a6395a17e5488698314224c5195125a4a4a191322e254459061a2334334872d419c1c41fc471332265f98e06e4389496a29c2a2948a90a44a4971172b42fca32eca5)
(br 184
(k 9 32 0x1f4a99211166689527a4fc29c810de19c97831c9910a0ea4aa66142898870c714247c468770b93345d11e0632644a8852fc31c890b920c4b85f9520691d4b5066899152348a112e588a303783a89d9a29a88115213e538550752549088905490d4cc4f8232f2504909152c42c48f87e5f84347507f1744493d2a64848998e26a5a89685185b4d490895334504850cd234509220ea2c4428a134c2c43a89d91f0a34b49e94d2eaac89510a29a4688a9a22d45c95a25212a429752822a45d4b50552e4b085a8a153421559034a324a48a8b5242588204cd26a28c8a94115220c5c8b123469afa0972e44788712a28c5484896a2c44192924c2844a4968a3224264a713b2342686110d2c45a8568a347c2b28f8cd2965144a51725e10a968a3286252899061650a34d52d16a344750b525a5949aa7a46c499823142668c821146122688b91122841dc898932664545191f1424848d1592c494854853c6692f4d4d10a745c9e8a28b111a3345c8a14342a46893d44cc11872fa22a28c4351f25e9a93d0a130420d3f0a49a2244668a11729684793f10e49853d2944c4a55911311e20ca7a2e22e1029691511544c9ea660aa2a230529234b0896a9a28219a96a422520ce6292e09f2265f8cd2c45d08116a1dc308951a22e4469192b4bb)
(k 9 36 0x9692129a11e2fc4b92f18e21c9d8cd2ba2844a94a25a5044b42642384a912699332a628c28cbf2261322c95a0a51a654d6753444c6691a2649991f2e617c9d98e29c8b8d10d22a4439490a60be69953146254a115d23e534bc85f99a2a44e8a34a43e8999131bc30290853a529e8408ad142418aca1a1a63344297225225a215592fa2ba508948aa5d43e90d304252334a59272766cc4285d27cd093d09f534434c70c22245296abf809a18e4295a254294cd0fa1bc5a90d1721d41d43e8a52657f2441a25c8c124c6284992112d5fc948911521544a8c52c40ea63a2a4d4174a08ce87d25425aa09732964ecb694f27a154d08a11648c8a5a3e11aa68baa1a11f504b794d2be584b393d3065f4a791312645c14d2f14614e5f98a23253cb991f2ce4ec5393d2964345345d2d420c11c668a71fc18a348b98b65f83f95253c31d1f2943162e8c592e27e638ad1820d25f89f0830a6d184841a52d21a4543f87511a418770c616d8312f64c0a69683b90662ca30298eeb984a49f9594b4a7847ae68985cc47a5227c9e8a721a28ca10970ee29c28c7f294282ab94f2768fb36135304548bf97e18c4b89f08f45c5cc5fa3e2848a89516a58845c524c71a2948b523e11a66450a423144a5150931629685455d12e524488b90522b42a49d29415252a1ac685295905d31c8692d50cbb)))))
(br 99
(k 9 32 0xd111f03394a34434a5a4a440c89aaa28e66868a2a42477165202b085048fa8e4d49da620ee8c8a0889a8e282aa93312d2021c87b2320b2449152fc10a3a8a10764644b88d50c12359cac93526252c9393320650d011cc47c1c4bf24446480842a622842fd032ae4d8898284819363a93e20211f2249fa422849d93322a19a9885d10e07e23e5fa2619a2fc899152762145086a23e4fc30a1228e2428f8a14f411f474a38a14f48a8a52924849d89faa6ac83f88ea1222aa096607511289aae1325249e93610309a55d2d0950c24fd1f1472ae244998714f42a9152762665094917c11f4f4899020e49893327616a2e98f2ce484a495d25a23e5295322a8c8ac88088983f94a52480ab23b8352421849e850c98a125548088f83b99a174b893f2aa164a183f202244991790e62d44f89712211caa89b40c5653d10a23ea492150403eac85926248cb889516a4f48a8bb4642fc0ee4044a94a0ee2382952d59caaa3e484265192e24f4894bc07c44c9b1131fd1708ba5a484988d3112938a189ea3e17c428612ae1d44d8bb14e2544f91a2024244bc91a2627cad95517f5652d1a14645988512f57c50d5328e3f86127a1134fc52b025cc8193b11921240cbb155212ab89e94e48444c3a9970be29d1709949c4b48493b25e44c5f995123594509452aa485310508fe29c9791a24220252a92a695a1260a2a9a14c9395f26a232b3a3a5985085347c3d83385322c2854315722414c9aac21124c847c8906a2844c8be2342022043f8ab8ce50c469614fc9b13d08944c9f1130994052f08116a0fe469232b25244d88f8aa214ad15d09e902a398a0932ba424628a12b28f86f15a1fc0e48d13e404a49311134a44f5651034d43d94d25e3a8a70631314cc25e99ace1f45fd0d15b4ec264b312f40c40d7322628a8f85388193b0fa4c88925226c97a8613e28a4595a08951cc52fcc1)
(br 95
(br 151
(k 9 30 0x689321fc429490b18b1b322e51f30651847922304848ad028d2d296244d1242425013261229986887b24264cd189b2c2c388f29e14680a6a2c4998338de07c0e4372122149f099ace9f89aa7a21c282969311224ec8483ba4221cb28b146c4d4364993465dc439331621a29da2a14a38a21c989a26846c8c514f11f0774b4364a327a25aa4ace46c3d8c110e9a8b384f53514a4c4d12c6b289f93332618cd78770f6ac8998990de1ec3f8c12c5190484d128c4d4908ad132224a294f10a4f4b294159c9d8568854544248750c25a689150d950442a260ad145404c39552c652ca1852d2d60c59c471415c42945747c9e94d1212c2314a694327a5886654f4d5031470a327651c2494347c8995d08f4fc2651906e1328a8529354842028d95923e514a193327a46447d4124226a2c8bb1332456708485527e1644f8ee81881962548564991a24d45254716210a898a52660059a2b397b27e1a225a9a9062aa4f43053518a29e264aa9692de4fd3125a8183050326c282c59335fc2989a89156c56513135132514609622923da024544046ca4293821c8c93d26253ca0ac65249f841b064cc60d2703e8ee898a493e50d29)
(k 9 25 0xa3853ca9a36a490d14e4cc46d1d08527c4f55911b27616d350a494126a53ca3a36564b29330b66884357f23a4b48da9a29a132a39290ee244aa9614c434446d4929a23a9e90d32627ca3058a92294ad13d484535131131414049e851d4d10d25296885226474c131e29ab284292d2524d543059a325285049a95919ca198f04f9825388f2aa1823a89514a4c84084c93a2ec9e8ee29a2a228e808b3a429d884a624a49e83bab64641a2b38a721256c9094124e4f4989295245f54f09d94a4a4459b31365049093127a14ebeaa616514c5b14950c51caea6a276c7a369f850499a7e2823457d2e22b6d098f29214749d3513f2c427ea3ac257463d4f1274a4ac9771350ad49d4d135464899b206094e8c826a8c982174388990ae2144895550ca08a512d59c182a19592a68e8bf91d13f1469a891336182408a531a555271191dc2052140c2cc2eca38853048089f12a141304555352c420d951720831ec218c113e40c898ea04a902a19460d14d4969215dc1a29aace13546c8f037aaa9385c891146a3a42404989191123044289092a40cb289f21249cad0ad24228d590a19462b8938b1a8e29c0ea9a8a721222c9da865145695926420c4c92731e51c428ad2023b82793f10e19c26486859a6a29ca793b10d4fc525972122b51b11e21ab38b2a4e46429ca79732423448c95b2be544b19ab404435590ad2eca5090a0229c9f9771633045d89f4a44246885694e2944c90d4751f))
(br 139
(k 9 28 0x890be252a78a3a1a3443453519a1a2598869360e22148189b2762cd191332ec0ad464a396628a2ca50a262265a89486096623c850be9822e46893605d44cbeaaa182a4834a6a22686a9a069a9eab866a062146f03a99a284588732765243f94f089982be84e860962d088fa6a1722b447cc11124844e8b140c4a498b262ec11e8189936411e26a8f8c6204d10ad1022543e86f1a269828a28440982898890855f49a8b12924ec8190623299a5e14a46c53c9913f0cd204688b32962f2464aeae623a9489aad22ec19d030812145ca3e10e19c5888127d570561665d4ad94524e4cca596757c3f88c856a3e4249394753c21c9a8f664c21d1b30411b264688bb3349488da3a2342cc9323e1a44093f4c408155c3f82ae4392627933304938b911a29412d40c348b923658a9a2649889123c26a98a4215a3446292a5385984e92d0ee89853cb9a6a2749087b2c428a4f84f90a4bc10971464424a4893132568912aa1826891512a1663051b0a726a5c844c9f15a5d8599b2236628a558427c3f819a8992122a184848892b4589031729791b0ad1321bc5c91f2cc4d82b55f2c229c3e8951522049a8a509e2244d87f0de8e856a92172868a398a0c64783b97613212a334ad11634ca391d21a31423cb336497)
(k 9 30 0x13d162404968890ee2be4fca78392fe5546288d14a2e56109f2ae438950809824785a88f3444347b1552b42c2a78b3a9a818b38bfa3a46c528851032b4a9ae620620659d0d26451c21d4d26a23694a6248408b3345d86113a244478b92aa68855d191665148088515a1125d90926249c40c1d5092d22244581d1192c51d0934a44990e5649a89d27a68c4784f1020ac508b503a11200c33901116074408d2688b9304334a511a182214a397530658c3d8ad46c46c5288f18a10a948bb11290846ccd34c20423a275190b1224688bb304428b90ee06a3a88d24256452a1a0753040732e48e8ad3448199a214528771024c88d8c5246564a388d23a1cc4e8cd10a1ec5d8992542d40ea4bc8c8539a228c08f62d031064485393aab9821323b85c9b24840ce25e6087d1d46c91d3341350fc5aaae25e3483e99a284b98771b249c90a520ba59820c1550308f1a45488193a24429c890ba17c5989955c4587d14218c6c9551725886892a20613d206245351625048483b4bc398a70a75cc319a32ec27a53c979822cc2e97312a4843b8d91462248505a90328eab9450ba214598b90c63644a86899a5542d499116484ad028c5f19a2cc53aae1dcd327c116668a510e4a44e8b11522ec9a8b30e221429ca2858ab213e9a84307e1ec2f86724624cc10b123cb38d90c134c2b8770ba28c2e42a8852522c4608d310e48d2f24e3f88d8b90f634c2e8710b32646c8a30948ad334ada5e1a6478a92062ec8e92e8f860839a7e5f4379651092022e4988a321aac87725213a5992712e48513))))))
(br 111
(k 7 25 0x26a8f8a930609a5195326648c398968c617e3388995a14322c5192e9089b17644ca392d08758c1897e4cc9186f2a623e4c8731364544492a26ab98909732a64985f96a1165095707315224c48895246408b908b4ec4f917)
(br 95
(br 131
(k 9 26 0xb59671270318a743422cd3076b598329a4a44d04b13c15a26912435212c230447c5d29a4048a92905ca1a9aa8203d90653af624234ca18c12aa1745295929a4a49a86f3069f826a7611626c939320ce26a4c93e09f20c4045d8c64345295215211624e2a43f20cb509aa1a2e494a6611211d132a62540ba0b549d4d2b24649a971434979291352ec3a8c6a8e17b524448a70ce808a38bb0c66084188f0c64f91304f89229a9988948420445837a1a274368c50a51a62747d1332541d42997b2e24a44393527e53845982968998585354649789aa5250c405410d426c18c3f9161944a86f22634ca98b509982a174a926420c29c418923044f88f16a1062e8699321063045d92115251c27841932a184a87d14322cb18c68f8d20351164f83732211406a9087f07e51c489532922a4108491bc308b58a6252bd84cc9f17434c5f44084908a194c79474cd0d083083534a985d09b4fca39432265a81223092a544a69750965549098f10d5644cd3f09161c29a3aaf2154329292820c61d44a86f27c8a84f96a338bd89093e5684a82e9335141c94d16a4bc8995312d454a0929264d9)
(k 9 23 0x96848a7e28a332365352642650f0b54f44f44ba6611e555412521b22a51503e88712e8c90323e1bca0a420ce69829e2d5771a6364c38bb0ce43c6313e3d91311513d2824b5031a644d3710310325c4708308f27a8192d22a4a4aa87b08f4ec4557f29a56c898d31b29384b51f51c1ec4fd450ca28eaa94112e1494f52706ca8a5553710f45440c908614bc4fca194e12d22ca78992065149785cab24048e93f10329c5146513e8f83083c92e21c4489f29423e21ca388114a4bc9ba8608722cb326649c5389f254ad21a13b1b25a89b0a653c9b92d28212e458c38a1a8e10e9b8f634c998439660a096625c3f92f0f63065a91e14ca79471a6938a494e03648729a2cc37a1a25c8f0ba13c5383f0da22c671551331522748784546f2cc9d87d1729a8368439525a825c8b1d44ec47c6908b0fe2a50d14e2cc952644644746ca1a4cc9e93f54c1161164b8f661c5390d266584a983da1e2cc9f96748408b16c6c92f25a34c438b34841899123a11644933132174409152b51b1710ac8b8a1a968b0a3a2a420d1b12d13746d470674cc4cd2f1774a45b08744c19cb309f0874349e95f28e44c118b311c19d4f08743c4ec4f96f2be53cc391308e2cc5394721e1f815234c874dc2594f13e20c8993314e2cd7314749c292809290a4a4e5353510d4ec4053d4ecae95329e164c697121aa294308095297853d3f58c27cbb1491494a50f08da1a4bc35063154434b50b547427d1308b1d46906289621c5c4a2846d6329e5453543421d2f0d310612c9510d1ec4344709516629cb38d319c26a8d841a1a1f89a93e15a93a3e0ea4cc13e53a6a4ecaf94f0a74dc59c8eada0acace8ca5a194a089d9671065343286110e2024c8a70a71acbc9410fa2d52708ea6a4dd0d02d90e564b4a3e26e49c878a73144f4a687d28249d2f40cc1))
(br 105
(k 9 29 0x5f04349b87528eab8651a4bf89529cc127a44c2b51b0992849d8d90ad23226a4f92613714e364ad1022545493521a4b82540b68b84d49f09f2648b88b8752546054509a26a26a4189311248d2929c515130691263585389682e49ca087d0ea48c3593d236b38538934344d40fca715a2344a84d2cd573044347f14a55445a3e14e58caf86728e464bf95b0c654c5687e44c9b96b0ea6094d2c21fc4393b142364a304f84649f47d1722a14c3593724297858ca794e1823924988b16618d1f2aa182a68912762848985d25e6284c860a2e14c568930fe554b094d0fa1ac438a118a4dc8d8f60c511722c3595321a2444a86925c24c45c465212e22ea868ce21a6685652d5844394e07e21c8310d2a419c7f0299422a4348930be1fc4487d1063d84848b2b49f8992922021014a49a95928e18ca095226a8b87509a2b4868a33046ca0e04b95a45d072aa1d42987b27e1b49a85d2ae2641ed0d0b346c9384b8de4bcb9)
(k 9 33 0x43c4991e45d1b20612729c8c84f89483e83ea3e4992d08f49c23c651465388792a29e81933276ab80a28194530249d0f14f1a4b595d2824cca390d23a4ec8992d53427c7f029c6911e26c8c8650faab88b29a2345689521e438630a723a4a42e8730fe27c2388b2c24cc3f16111e14c8e89b055157254930ca4ec568c51370ba54c938ad27660cbf86529e879692ae3348e94d3021a4ada6a234b598d24e4ccbf92d2e2574569472828188e89f47d1712721e45c8e89a08698a4d4a728247456a3660823d1f25c46c818cd040ca70fa504c51825188ea9a4a423d3b11b21e348879612924ed370c6174998ad50c46c28d0f2e412e5694213e6c82ea6084992a4343d88d2a68b93d172284b986110626c9b84348b84710618c9e92d0a91943a98228c3d94f1572542e94d2420671f44d8c111e4f83e94212d45c9741c05cc9f22e13e868a91f4228971741fc612aa1250710626c25c258a622e57c4d93f25e1fc8c95d0ca17c6305313e05b23c4189723a4d48c92d45c338239461fc308f626621a8b97d2822a40a112e2ea2e4648f0831145183f8c20c64d935054a0e9bac22660932a63e89094626caa97308a16c9189727c4191d26a4dc869035341263987f23e54c5193520648c8689f13617cae90e6c81824b48aa0e8b95523a56823d3710629e20c8f8fa8780ec8f0860cc3995324624c2f88310e51c3f8971461ec299332263346f09b04193707611d170de20e4f8a32aa14c4d95d2a64d48e91f3645345494126a27d0d21e40cb50608a293e14c8686923e8b87d1462846c9660259b263c3d86313325c349350d92a41fa0e334ae821a83863364b50de2b4a98b3206a19760a089f47c45d0325a0c4498ac92a12a8e83689514c10e8792d26c29c4d304aa91515a25c99))))))))
(br 97
(br 139
(br 131
(br 102
(k 9 25 0xb723223c5087111217915b4848d89ca8e4cd4d1395d4ab8a6a765948d16a4acaa9490d943411e4e4d913904e4971dc2b24b96553c5588b0d623d2d1551a44e4892566284f8c529c12f27cd92f2468a388134c23c62879292274b18850ad9b23597d28a60c4c8711212664bcbb04c94e569391128c8b88ac98a51d0d29416e4492f242534ac87d10d23c23cc50694642dc6d08f36446832a4b98a21ca1056a328181c94e588a38628d917618a4b8c7a326cca51192ac364990c534d2508684845d91e0ea4f89d464a48c492d55430ea6975312ac8c29492ba97ab6292a385892121ab48a3a7213f51d1b0a4a8e958a69491564e4699af15b30427d7315b4bc4653f09751c55d6f2569984aca72324c8448b889f26659cc183a8e221c4bc5b464b7862aca276a39210894ac40c9d16246a6a0ee14734c51d5f26a26a3e84caaa08d19cc5097294a716a27419cab16227e14aa791616319c8f23214e5b8524278ee16e428279162f29f91908b3141f4d91d418a2f87716e304ad9022729782347531c4b9425248c8630ea30e558a726621c588b1ab251c204b703b89e528a28a78235347b13a16e608645454945b44795f16e2c4558c126a9c83386b10e23c3f0a115b4d48c9a25d84d55f4ac23c16c559190d6bc8b99b261c17123d5b57c2746312e2be56c47099554a9829cb710a16e3b95711a448468fa29253cab95f4d42346ca5629a514a127d29)
(br 144
(br 148
(k 8 22 0x624aa94f2be1a54f25e5549f96934cbd8b72a610a5cc0969685bb3a25a99aaa06958d4f0872ac7508b2742f4628892a62dcb114929e408aa8b70d94e5711891392aa32aa798a524d5830abe5a4559762aa53ca98b1a92b68b99631452baa38a51764cc8d0a3aaa112a996d29e2acc58d117a16e4693e14f5e4aa90613e9a8a38aaa5a58c9997126a524b68df27e4e51b16f2c60a7615472d218a574b7973302c48468b114a2156d292176625791a728eaa8aa881674176b19894bc554b487d302b888308337d5b)
(br 138
(k 6 14 0xa79413144495e27c478d113a0b256846ae22665b8978ce8bd504b116914f51d351792d2aa8a285ea5e50834c811412dd49)
(k 9 26 0x2b2624469750c5514928df2a64fc176c6987534204831592842825d88966cb984bd4d0c54fcb4953282342928855c44b49f0a5112505552921592ec2b5412921425885d94e554c39732dc4657d0428b9314bd0912065d97d2ee684b695e5145d49f2826242ecc9ab22ea4b4a68892be5388192631229d9d1a212e4e823d032c453d732d220cb38bd1695553518b05295e2f48194e2063885b8be11a2f46990259c14e5cd8b17a40caaa6a15e4b456cbc92d2f4a4845aaa14e5b9032c45549693929a16e5886997a2244293724a2742f8af0e2508b190305086991b29c2d8630972144f11614e588818f611a55a9e27419c819760ee9f85891214a272b995330256c9b8aca8a162bc89faaa494969411121911e4a09552f42069ca6a578504a526a5b84e8ac89e4085595321cc50c527227c9a8bb37d4714d126224aa8aa89689d2aa564a54d411e968ee2325d89f88b3146c48112d2aace863c8f2c4176529192b42953908d2324284789d5bc34c448b713e11658885284156aa89f2ee59c9b95328e465030a118a13eac9392f429a2eda51612b65dca6a6a1a69c825c9358c5688532e2dc8ca5e15565c294d32322f54912d09f1e48c94937d3309789e0ce6985f0a12bc438528ea14d5d4b7041ada2045b91e1451424686d13a5742e89c88a2c82e54d0a10a12dc4498b08b1ac478832949f056d5f1064cc9b96d234968338b91024dc418d115ea088f0b72c4bb0b6a8a12625ca98b90ee4ccd31765e8145391125ec349472be13a2c881159106204a10ea2f43e90a15e2e65045794a29e56cb793353412e7043587d09224c448b7294b08b910e2752d0da14a458644670fa29c9c94132622c1dc5c99d0be234752f428e5390a2664fc9687529a4784693912f27e2bcbb0ea274593142943b8b934a4e425d7b1061a469a4a097142274c508d2142a87510617a6993725a494710a694a60c62979464d9)))
(br 88
(k 9 27 0x468b716a29c1f8d31590a753d151352ec29d3309713f244268d325662851c34cad17ca7820c5f2d4234419b218a488bb0c52e656c8a88d21a224670baa387b17620c9a9531194ec9b93325c0d259c550c6169244d916a4a458c948bb20c4dc931672342f82349722a4cc3593f2dc2483a98222a5685a9423148f1290932444ccbb167674b69be1a637c5152926620c9d8d918a959022bc1d432a9b8b48611ac55848ace4785f12d37ca383311a34c3148704d1222dc471671122dc9315f4ac454478df2b4314554969be23c9993f2844b4478a127615a95811c8f126234672ce03f19c9d8912a66bccd85710e17c499be0cc4f06916e4b4a38d953c112338a39be23c1a4751394cc1723393311a56cb79264b88a8478308d69c8870fa0d63149111a4ac5095e0912824545791e1b4508d320c8b09a92d2be47963292504a284b9334e46c97f2de26a4e54f02992e2843d8d908e4dc9c9761222acaf0ad29c3688705398a2bd4740c08f1635148f4b4a4863266274972dc2346b089464b39761f4558478ad22a488969061224384b9a615a2dc5f2042048c98a29295856d2d2ca40c439a90be2e53527255457a5e0ea0932bcc515625c34ca109120c56c4715915e9485792921ab788b01383d9265789c872204358a10924684b83394218a498b51761422e89157c34c4b48315e4c833896939252204d30f210c4888d26a1323e98325e56c2b8bb53c264488b50ea5544085d25a314498469429f8d694f2e4234c115a12e24c3147b04b8f60e44083cabe4fc358a123419c99156304418ad29cbd)
(br 151
(k 9 33 0x8c94a2beb197135e9687730e5a4579411564dc46949106948af9292928488ca7654c8184fc4ed87156525194cc0934a4b74e42357509696e4cd4525626658c57d2d15a25aad93b5542c25d9550e22ac4e94d0bb2922e2acab653c8192b2729a84a4b72aa4d4c79035bc33a9497a2aa030a72574bb94115625cb494533a5255516e272a9a524244b433ac22042a69ca6e2b4bd94f14913220cbd96313a958498fa1a54b56726a10231c5787d464d312926a34c819454941269b8c78bd2c223c3188d1024949b89f32e2ed450aaac6595410814ec63d5b29e5ec12958d651225644692b57c2842dcad0c6184418d10ee2e43e93326e2445ea5a1412bc5ea6a8a8a29612ea266a68b28ba91a5245796f2665153908c959294a68a69222329d8b1a8a4cd2d14d1c42525b93209693e5ba8216e2525084f96a2e5150a51222d4c69af172274a98710b727c8a90327e2652503395e69859cd34ac4a49697a6c82449c8aa9632825288715b4eca985f0bd65c4995e1122c88535e0911dc4684f0ba454438bd066214a11372e40464ccbd0ca234428750fa17c4487111e09494a228bd97a3060794a4bd4e42945e9220c477057ab21d4a69a11724942f5b31640ce22a325042e2ad9334d44392e11e3682122349294510ab18934dc9d9832b64d48a8332664fc2796e1352bc5096a1a314f58cbd92e176339833764d42ed5b16a1ac4388f57c11558c8f0a50252a7a5a535632824d4999151122d48193b2ec5645d25c2f88710a4088a8d90af1b256c2851526a5e95f0da20463c871722d49da560b70bc5785f11e4e824c4a46b30659c9f9610af4b48a94f2f45c8630da4d49989d34c56c21d1525a4a4175552acc5)
(k 9 29 0x28a9aa76274409650af46c4c9032a617cbf8a3abe26a4f896a1215a3152b0d94642ec9a9be2952d2be9d89f17a2789d2c65bcab82794f2ca5b4ab9374a43152b12d12d58c9d96f256305392662524b44dd8713e9f85088d1632aa9492b17c2345b94d18c2f653d2954c2f42dd5f45424c204a70962bc4588d0ee2449915f3442bc5d9152b414d2345e98a38883077142524235392a659caa97f13a4cc9f94f34c4a4df14913a14e5e88d2e429c4544898a3444196519d5549c89f9152de998df4d44e4a289929e454b394913922a9a8408990ea57d2d2aa20c8f0b789f364848ad28221426e868baa9227c6f96151c2445d8ad15650565163554a6860d9f2f65b4bf89f1474fc6f95f19d5bcab9612ce9c8968d115a2ac5d88311e37d3b094aaa4ed150c513928e698ad28a20434d1512927d2b115155314688c14d48190e30a314ba83ca8a534b295d21a14aa494f0a494a2653b03c97653c9985f2fe9b856cc54d43145d46559)))))
(br 149
(k 8 28 0xac92f0c107b57cbf9810498b329d57464988a12aa2323d85bc9f14e2ae4687f3069a892afe19ab6a1e11943d2f0aa98258866b2a25e494970c11dc4d42cccd46d2911b56c93849466a522f45294126a2c4ac98a0ee46c9a9254542bc8da8e14b4e46097f4cc49446cd92c253429cb106c94e9c83598a2ec46c8711b10e5785d8af26a46c2c5332726088da1e0ce51c9f11b4541ed594341e4438bb22a2fe9298e0c2454609251091d48d88913a50452d3328e5346692716256818e9494910a2449a8205292745c95b52c4b894a5e2644a4a50771e44589a9231814a4b109698a3f84b4b115a2f8a4858a6a2657509d13e2ecb18974cc2845892d15e5d4529660ba8d658935454df)
(br 155
(br 129
(k 6 15 0x1191212329c85dabe4d429d2516225c4cc994d45c8852c22f4589592a651cb697f11a57cd910f4bc6152f2423342bd5b16543c538792c22724bc8d23c5893328e2f4c5)
(k 9 37 0x2aa0a72963c8af90e224499412b49f8acab60a756d1913a1749485a8948810f26fcc496135e63c9fa965d42bd471a65042ba9cace2be2eca494e22c51c9d1291b4b708f25c21c214774bc56c272a586d2dc488a717a6284c89c96e59843a3609da8a554b72824a45e8d32be2cc53a2a06529ca50461e4469ad2ce3144989a8b72ce534ca8c5091234a716a2e45d94749429e5b9712125b4669672845892129216e0d92045897910e47a3611e1029292e252296538b52aa514b39352922e4588da564204a68bb2da59c629470da4246695529256490aa62369d84091b18c2369a95e2cab088ca721624849491616329c5794909c93552c5c97f32e534d906c9350532845a94915ea59212fe948a3aa62449d8484b719a8d8b284e573364bf9d3276236c99632a65e49486cac2b68948948ca4249298a0d9494a388d34415307927448a4a22ca2aca53c2e8b512e0a729e9499a2c4a48b2a722bce99971324ec90959464b3135011a96408af11d1a29d91b4bc6742052f45429c9a8bb22a314bd0af23617c3587511227458987276454ad43c0ea9c92f22a11e5b98e0b294e0b34a4791625854b3760b308e53b3e162ba96711910a668579765244a4a117a4ec8d85391b42497894abe34c2e8c295517a574b394511a5d43f9191dc6395b2666082ca21d4b494ac84112e2c4ad8c7057947314274a715314d0754e469a96104598b13644eca38a719c918a5ab614d0ee27eb295f12554ca3858af229aad9b24651d2aa5b83583b95314e5fc929230a721c6394f2dcbb04b45d94ea398227211e588772825fcb293f4cc112a38c50ba24ccb84104656c18a47a9e2cc6893346c0b72651d0ea284aa8a50a551c4d54911b18aa085ba7234c8c8afab21425953311d27643ca48b3142204c10b714e5d82dd1b166588c733408d5c4b14550d))
(br 89
(k 9 38 0x2a60a54949d9312422444b8af2726291b024aa6a8e4d4a71a24648d14b23c315671822b44c8b143cad94117a12729d1d13156411a92afe09723cad8bd28227c8e9591622b460a0614524cbe84742c53925a3143f94928a25c9fa32818b7a9a554bf91b4cc2e6b28b096924e2e54b13560d0f10a6349c9452765e4a989aa8e7044d5b313569423c8eb1211ead887afe1355bc578672f2534a295b27651c5bace21e23c9a9654641274fc8528a4ec57853a6a3585e4811c40c687932928a5a824b43353110f5643351b17a272589b245464c1710b951c3b91d322564bf8d631c4b88b534b706c96e6689289298a4784942dc588d111e6cae633422d334e429e2dc8e96243cb48b915b2641fd9f15e8d843d471064744f8a7304274629be1612c49d8bd10a31c5790f13e4945ba2a868a089284c8878672dd7316540c5e4b29712b24087f292314495410b54645e9b22725888e93516a19cac9552922f46293b0c54343b9031625fd471571622344f97f3044951b15a4548708e8465831356452515716911a13ac488509d19a8ca4a2bc20a962d42d44690e0d9334d117a2842d47112516a4c81fc4d56f4945a85f15e22c38987376554a39a72ae49c6b1535642e68c927119524c58b5116554c108d2b25353105aa969ca1e0204d943c5085ba8e344a498b2aa21c939535349cb2e05cd53334a293930a65c6896d14a26493a1ebf834a3629224c5291d2c453d1526656c3b9214a40ad1e5192aa5349493118a46d09)
(k 9 37 0x13240d4b1822b49c88689f093a4a514ac93926287881976234a092d092a1a57c4b95929a2655b0c55e456d191822b4cd1a11d743c56d712d2584aa939292714c79232b25e45691b4844840994d50f1212dcbc8b3aa648c53c8d17634d2508793260868903564335190a08994949a9472da59cb088d2b2ad859c5b86b206989192b42b6ab9934d42e5210f65242c87d15b2145097908e2f4b695f11a6c8d31252dc9395515a304a392d52c2429a96d2ca2dd1b0205253648c8b721c12123c3644853527e5e50f2045e8650ee4e4438cd0f6564a098a2720ee5b826456cc49352dd471354e42dc552c65d4508531251b28e8d333452c8f1271252dcb18d35fc58d5916928256d4d14d4641425b8af2fe53c52976145364acac20cd1dcb190f1225048d94f2fe11ab098a2f41328784c8bd18a3f8af13e23c3b91908f4e458cbb21c1dc928f62b61fca78512be2e4a485510234c8c89c8d260a1a53862862a4a97890808f2b69aa9648c698c50ee14cbf8b2a9e9287b24246c608ad29c43c5d14f5649790629e087a9e6287b1322bc25aa79b28d973232292608a28c52f4465390d92ecab8868d640c978df15a5884287f27e4e44f8410d6564568792ae5cc11e4c44694514a3143f86b40d1929a485330668d105b99a8c84687d132224234792aa13eb48a118a928530c15fc3645d9232b213a53853a3225c8112554c5348327246c578b153c458c717a21c9092f0d61dd290bd17153c4950f10e8a8998b29192ae56c9f97352c628c12361024348722a4a509)))))
(br 131
(k 0 0 0x0)
(br 145
(br 111
(k 6 14 0x5d81e5352568a93f24224c508ac9194cc465291152c4434c522a5888aa561328692912954c3b97712123c49d3508ca429f8b718e458a5)
(br 135
(br 101
(k 9 27 0x7f28c339672624344c87f28c9593e0dc5349a90d1322256f05e13211e948ae47424e3f97a0fe23d7704ea065a88e9272b425e3a89da422644690d25258827c5892949d1504f56708f4046724c15c6f1b22ae5785e9292ea2d46c91509f4945350d0948ae4c94316747459cb151c40c5789324a4fc9590d0da6284f4750668a6a7a454a390d2a24f8612fe564518af8a226a818869623f8b390127a2024c48696740d2703fa6a264668555b40b11fd2b50c4d43045687b1022a92528a214518992ca68824e9a95127c1fd311425fc518991624ad290850a206c1a5154841624c8a11262142a97a0750d92645144892b10a1e4d11b44e8518b122a5c48193d4d457c8115f4a440c368de1b2a68ba9294845346883ea56296a78992d626a614ae93f2561f45094f584ba94522a1a20929aa6228e92868a1a22a908ad27c262a393d24e454a19792520ec4a48a94327a9597a4684a4818a215c49840a9629a348b115e334518a48ea434234234b10825b48497a1024798a5382848491520248427a9aa620f23293e116a190d25e098a7a22c8493a50c448ea13c1648698a1748e88a95a2d44a42529ea6a3144090129e2029094323a1c4278b515a6682b5252b24c48693211522c9e84f1025884753f5fcb7)
(br 149
(k 7 22 0xc115e4f45697f17a22c3d9a70de50c1ac4bc9f10a69cb390e08d55cd397f3125eca19ab0f62b48aa4a11a5183706b5bc628bb0a615c2f4272214bd09a5189a9a24f42f52914a0991b4948a54945349490216226422885252434c798217a535211591b24f859d3512550c5450d0ce654488a11b22948a8c51544f4524aca622142a8990a54048a85724a27cad29c27c40487027d291ab4048196f1ad5709f2ec1ac7f0d150c628bd1c427d77)
(k 9 29 0x5d90d0d629a5892f2dc4a5771272862ed3519740c46ca191511a3143f84d17622a4f57b0b725e46ca127e5dc81a4209950cd107f2bc34415d0318a4bc9f8b155c24eb784f2022bc87127135202a18c50b143415d0310a2063face08b20659c50b2e0d6ab88714f6fc578ce478b397a24c11c33a8e1620872c42864e53d1434fc8d1752644fcc1099434bd0bd14aa492510127a584ab93924a24d35143344284a48990fe668434a48a511e2b4c8a863446692926a93840486a864fc9288f19a2042153d2c26285e94d125434b89290bd4e4434c118f27e9a8a1a4e51ca9a9614216c5d54f2dc0524c46c89126a65ca6a8629abd9491434f42dd6113d26256898aae0d150c98ae61a29cab217a28ea688d24a315030a48bd53c1b25bb026242158b092674b59311312b450c6d1534342048f081224b093908d344286a79611a249c4994617b50c6c9293464e42dd3f1262bc50cbd5cc2b58f2069089e8498bd1b28d96b202544238a48af4d416c4189d2366095707f19c4348f0a311a9384289e98219c468aa18281820531594209432a6604be9591065745c8932f45893f040c792b2304ca97a2251d0aca7ac28525314242b242a4210a2a95a10a5283c8214bd46c5c5392064245288f102628a79351b22b45293d4941fc8188514a564a693109e194568328852f49905798257cc691b30a5e4b796515a2645185ea4e2844e4d910a29446c5ea8e24a404a38c140cd159c0672ae5bcb28a54d4468cd28e928b724e45426a534a8a4a9485b8c14c416e9aa0218281898a4226a9c8bd0b72642f44e95a2423350d27ca7)))
(br 99
(k 8 27 0x26e16e4e451d3d1824947908491e9782bc794fc4f49a91d14a2bc9f92f4640ee9b85f13e438a390611e184608992a6a182dd371424951529612529c5d99a25e4dd211512428689ba5218d272539291069386996a594a790d22a65c998bb0a51bcb726a4643f88b0579824987b119244558bd87f1061424d4791a64c8244bd2ae1ec8c89950caf89e93e0f21428e9412522dc9a95f14a27c9ca4e1331e40462321e4534dcd582ea6613c5343b1a349c41a5e4e42bc8713765c4bc16e5449a8512be205371372644345d2724a4431161fc27921106b78979370f255c57830a92a1897a962de59cb087f15a53c9c9294f450c9b97647846440c7523a4a44991e6681fd370cd27a4845d91e2bc5591513d50c9a89f17c242a18c10c15644b53908c9329a856a7a2726691529d01)
(br 132
(k 6 24 0x6291d0852f47711624caf2be23cb986d10211e28d0d10134417695a7e20c4f8808b732cb282ecbd0fe2944493f11e2643688118a22c8695750c2dc9d0b717a8a8a48cb29c99929)
(br 65
(k 6 23 0x93a1a2048e9822346287b0e2214334990ee5cc9589395a24e9e9291434844051527225653c5892946451d3f24a28e6588b)
(br 91
(k 8 29 0x14e1312745287749c5c51b25a5352103b8d92fa1045883b8a6524cb0a694623caf93327e334908cb0991463285796211ea1a6e15e1b4bb0891329b9352da4cc368892864c4609412a258465a3a26e23d010cb27c0fe3bae22925d94e10149c5248b2762bca585f27e29a4f87753d0d12714a5684d5274f44849ea72132364544b89764cd2504c99650c4753f18a2b49c8434a70ee2949d89911e9b8af10d53c9e9352528c95708e87b0cb13d212829786593b2be5048c9211214bc9e95724a58c405371762b44851d0da4a515)
(k 9 31 0x9aa5e08d1325445eace4accb25a304a39412ae80ace21c50ca724265c4088f21a12f21a2d495a02364cb126256a3854ccb21abc8959764ccc5a3a01fc9923ab09964eca097b2ae14ea19712ba54c95afe23a50d731652425149a8a1a8e614b98d12ae4ad49065afe4ac2f51d1723044c8869022ceab99711e5cd311274f4434a18cb14748537151292314b09474fc9485e8af4e429c2cebfa1a4fc405370be23c988538ee2b49e929101344c592146c0b14044f94505ea1a9894126a5cc3c94e24e908cb2664a449d3d2e22b4b189091b4dc5d92b27ea784bc27d0d5fcc584fa564d4bb97310d4dc4d53d13728657440aae24ea793f2528c81fc9f162564bc90d0ba214568d328e314434bd12f464c594927a15e9b8264404bd29cbd9291764d495a8621a40813d011a24d51b4549283b8a726a55c1565fca73044dd210628d6b18bb13d474156538bd0ee4d4afa7229e29a4686b36e474628762a20a65385f2be55d4713762c4b53f1474344fca78ad5cc14d28e264968fe1391fc3907f194278572ee5145345517711c4dc8749cd38710af10a28c448b5142274288b10da6289aae227a1029a94d1624748693754447486a7e57c28c4c8a110e5dc2d87b2f4cb07709a8ee19662a02484af8d14ac202a888709a84c9351fd312722f4608ab0e62952713123cd785e91d16a52452af211e53d3f31657c8693e11a264ab88129e544b28b913d2b460866aea2c48088e9563144e4a546418a524772f22644fa4a8188b)))))))
(br 135
(br 101
(k 9 31 0x61c4e5431352b2484b1112162234ba94e3a85c47540c215210e24d44b8b70bf0fc464818c60c6a586897a27ea6a7a27a57d271392c628651cb124e52c44b1e135465b10b709aa96a897930e49893b2a0bf2c41d5312e22dcab9192fe21a59d27139564b4955112b582323ab06654b8a4a0af09f8fe668b1102174234a313f2fca1883116a39190c62062b8710a72dc27c890b724c4b9320af0b3344435632b24f547116484b893f2322253706b42428a1a2358a3a4a4dd3f0cd2fc518b517a2aa9089096249d290688bd2425a54727a14e2f2a3a7257c849292ae2529884ca6e26e3187131e28e5ba360af2cc2c48b17e162908890bf60c4647508b2f44b89f1a29d89093f26a40d2f01669a9329b8589611a290826531126214569712f45c55513e1a29ea2a14724e8686330a24e8c8931732d449cb30bf25c2985f8b10bf1acb70af93b24e479034f49788d0b148414c819421221352a23688696e4c858a9a132469290514848c94e0972fc9e9212bc4948909916e22416e50a7a27a9093b0b743419d1927c4ec3a8990ae48418c67091334389191121329b8578c21164b8a394249c1948d344d9)
(br 95
(k 9 28 0xa1a6e26e26e8da1a2b4478b7232588579a22624649290d31e4f45886d112244408a30aa2dc25c4f29c49c4f4d155c27e54d432424289293e2522dc5296626e4c454cac8b32762d45888950cb89570992dc4fa2a09f94e6545a9451952729aa8e14e9e89f90a4942a95713d49c449190e223d6711905390211e979594f43893540c11e2e853264939661548a9550532d42647526e2dc428cd07f25c458b12e22762dd3d0b29325384786d16e2c4578fe14e59cd133a5c49b86316b6545a53506349c60cb32c64c83f92e2fa564bc9692e224aa896d14d49cb1aa632a9da1a1321324c51b29a1c49e8912ae2bd8713508b5445896d2768184394326e4f4428911629789ea420fa1591acc394d2da62c7116e4f4b885b8819274949e848a5e2cec591e0e24293e09393e2cc8f21a2bc3f9530f6344588a710a8c81fc910c640c4f8cd1021325b85b94e4848903f9321ec46c97a8611c1ec3f8e24f4264910b325c4f9272f4d9)
(br 89
(k 8 30 0x9283892e2ae13f1454dcb12c24d4a889aa32434229264c4928852dc4f83044c8528914655713f19c238468fe27a9a89889957c9086096208d2c4408a51425b94e14e4dc928710852dc8cb1615f29ca39091474941face27e252334a7060926264948a52c44dc7f15e3448f09094e544478b721a63c9895f2524ed1b159122334b09390ce2c4be83f31e4842e9352be2bc52830485242a387111e04390a5396e2329da864948f1062bc4f88712e0fc339472f21745a9670da4e43e89105a8794648532a14e508528b512224e428a6102388bd0298e25649904c93d28e929a211e13d50cb713259ccea36151132344b284712e1fc429552c60fd2540cd907f20656815abc8d950d15)
(k 9 29 0x14710a584a68cd13528e9b84f2a622c318712fe26a9d853a620bd147344a2886a4e28e9a88693e154a71676144c42d4d95b43448688e1a326e40cb297313e1a29894e20c3187117c14e468a628e4dd614e459ca897611b26ea396130424293a521824a51902ec5944188191a2244f8c121224cc285514a5148da8eb388f2aa4849394e5686ca5e28e0a306c8fe2953529ca68630e22343454559c59d2712740c3651909894e5a4bc881206464cd2e24a49788b494112539952765349491912523651c812ae4bcb08ad2dc09c91b2f63648d19a1cc4490a194aa94529c688b3a6a22c4f84655323651c469822a6a88d395328e5449488b4945f4ac9212724a4d195511627d270d14ec5ed2f2be2dd3d093824abea7a63c989392b22a2a3a0627c9b840d1924c1fcaf0993643455f0d94d42629ca42538b70990a7364578750c653419c9f14b57c5891916e224b9a1a22c9d92925e3582bd2f4541225691b2fe2c49388d0da2044289910d16525e15c93858aa216e5d94d08d4fc2e244b064842bd790a89a28c9b21425189091608c9221d4318510de5bc93881344608ad1621a25087f4f42dc8690a478568d914a5e95301e5752e22ec5094554caa95f27e5653d09aa8e46d2114a13d46cd924e5e8b724a1b28688691221a4f551089244b091913d28e0530ae19c3995a28a5197a182af84895e17a2d8a513f4d42345111b3641fc2bd4714a51456446a6a49c992326894e13717526a2ec4b9a734657c9793f4f4a890d0fa5e8579b24ec509610852243648f08d22c3891908511e31814e5ea8e3649d8710c622c4b86c91e908408d91ac5f09e9451622f42b5592c234444a422b2c48990a31322dd3545543))))
(br 129
(k 9 32 0x1351262d4a28b114a8087f1560658fe2144790e29431829d3d4642646c81ad83033a7a202958fe0ea98a5e1662c53924a10e8c96f0a8ad65382946756ca9ace2fa1322c49eaa25bc4955b14612c5290152c264528ae101564244b08b514a624b7afa3b8978cb94e9a97e25e9d8b39512d6244928851964249689325c2ce95a8e0554bcc70ad12f31cbb05f81629797eb3959262584adaa214e8c94b2e65bc9092b29a4e417e97abe2cc60897a8e9989f91912e0914fc2387b11e5bca713f2bc9d9610e228d6d08c9222d44052f14a52c9d84711959c29d5b12f4ac264b3125214508539621ec464ad146304498bb28eab82949aa5657c4986b21a15e9d92527e4249c96d2325cc6c9572b62cc998a72340a893292afe4d4b29532aa564b6892ab659c959192ae1736fc43ace9293d2b25849a86f12556caa8364994342fd2b16b63c56c28d7354c3d94e57cc382644f4bf2566c88f16657c29ca332c27c519354bc23c4c96a272ba85195a4b44582d62ad3d35e55c3586514e26a4897e1f45989ca1a27a5a87b14217e17e8c95715a4c8a51461bc59d2f0cb4acb108b16a234c792f0793642fe9793d26a56c458b52ae488a11560fe5bc5293515621c4595b28c654b30f617e4bcad256808998d7a7a59c808ab93f25a5049293531e43427d332025bd6b16754c4c9820cd27c6086f13228c07c5693916628cb78fe61c66d0d17f11cd78ab51c0711966c88711e4f4bf0a1133264792ea17e5885fb0e22c968afa0251c9792e29a6bc4392513e2ac9795f31d27)
(br 128
(k 9 36 0x99122224b28b514a1a22395f1510ec2796d2fc4688b057cc131cc798312e27c0a34d449b0e1bcaf8b112e4dc55c52c9f364aca6a334528911376c44dda32123225785515a2c4bf0bd15e27c2fcad1263f8b3982063145344bf252658658832349083f98e15115e4d5674652f0529211d45a91512622c46a360d90d64c9692525b48c8d32be18e9b8bb16a20c5451b1621352bcc12823e84f92f2844c4608d314253a5613d2425f91e05291a4648a9652aa97a76102534b70488a327a234af26a0d6af97b09e17c4b8a12a655c3688f10222c53852897142264c750c4ac304c714e5982ea958b72761945a941262234a99592c652ca29352869ba1a2565445a88b16629c6096d21a50c264c711a27c8c8a3a8a4d533029cd117a25c554a316a2048d9960b2c787d0f62364788d933276514a58b3aae26ab08a556c59d6f07f2cebd84796628432c2c4529662848d87f2dc55c6895a1964d53d0cb2b2bf832c9d96154d191532369b88d93b26e2cc50a560d946c9a8de0b5aaa4d4a594533a5d4cb0bd5644cc9a9591565d4a2877142b395b0d94dcb492b1512243889a95911a514c097329633452829499594b48bd5850d0a70cb344264bd1454ac29c5eade26a23414eab8871d4a295b27c5a98226e13227c9a92b3043f85b17a6384cca98a8a6a5d49693b2361b29e97e204a394b05f8bd31a644ba8ad2f220c68aa252c3c9ab28e4ecb293d2c217a55447ab24b4b49291676148d8c156c52c9ea3231cc787d1425ed2f0449966249a87517a294698c70ba996ac8539b29084f4a123222c4c92912e16cb99571664b4978c197f2de0d697897a4255c60cb359c5e886a8e16e4a4cb0de2de9d84a4a71961bd531590d95bd2b50d27)
(br 138
(k 5 15 0xaf18e27cab97b0ee5e45b8a71964cc18e9791b16ea389baaa23cb88b3)
(br 151
(k 4 9 0x1dd3b31d2b1332844b89f1965e4478bf)
(br 93
(k 1 0 0x7f)
(br 140
(k 6 20 0x81365272a2264cb0b728c49c7709927c16a938ab4fc608a50d916a594ac90a869252ae5c4579351264f4948c7)
(br 171
(k 3 6 0x13d2352b28e2fc5194b)
(br 152
(k 5 18 0x2dc5b96b2724943e8d119a4dc9d9472669f8d33645a8632b25f8c7)
(k 9 34 0x994aca18264cd4cc1acbd11219a2145e9b234c8d86f09b91a28e2f47f11e5d4608d328c12b3341fc6b264508672361bca387518e6045e8c11a62953f0bd1b29086595118223cc093314a2246c96253a4e8697325a4ec634b2824e668fe58c519092864dc24e2d232c9a92106222c59a7e3f96307f12724a5383f94626e688b32423351b0929321ec4284111e25cb88590ea1c89f36451c5e89719a2a846c7f24e998489121224e4a51332d40ca2ac4c9b21b41963f97a09926e1ec2c8fe236479161221c88d92e224528b52c41960cb264d91a22cd272c6424408ab14a224999251463189b84fcd949d3b0a310a2948486c97a69a1a24a28caf82d65ccbf95f2fa46cc79593645293b4345393261c0fe588a314e27c688bd2c6224cb04c8b50992c42651b1128698f14a4ec51a860b1153256166a19b2514ac865a66424295390b12ac4947b434b39350f20d91569f8791663345a8a52768d85551c364d325aa88ad0e25f804dc99334c088111234c2652514752c5e86698246c6e4b28d32fa6c460946197194b08892c5274343c8bf25a53ab617e03449b8bd2b2294991fc5a82a64acaca8e3f9964ec32c5510a5f86caf214e518470d934c60a1a0fe424b387908eb2895ab61c44695e18249849c508730f628e3f94b32a484478872e214ca69810ca34c46812c3b8b50e61ec5188b0b25f95b166194469211421aca594726661cad9730bf50ca68ada36224993321ec3343294e2360f4339324cca28592fca595f276484518550de23c8506725c1b4388890ea4f8a184294e5083598111e4684387f1432fc47999242334b307734d27364285610cd304334a506c93b1b44e4be94505646c2e9751825843194d2761ec37a4e25c518a111e0ca23450966294408892c45784487724d0d18e5b85e8c116a284bd89f2d65949d9530a731d3d12b12b50d29)))))))))))))
(br 139
(br 91
(br 131
(br 107
(br 148
(k 9 22 0x13f06918c3989915223c448950660f660c318a912a13c929152844fc508d94cc484d91822925489d212af88b13e162c18af9091162655913f6bc479262be4649f9252b64cd2f0630298890f622d531bc3989329e13c3f92f0663b8b596d13352427ec3ab646ca79af4b42644a89d2d670c4486911a63ca787b25e22c1995e16d54cb289d2aa484ad941066534968afac667c9793344c22c1dc2d5412da578629424b41cc9d0930e622c8990e0664a8978f62668a8a9a3629266956097a66558cd2361ec3f94713e53c9f98316c304554b6a4257432667d132ca5bcb1a120fe3140f9bf14a2d44e9190335246ca6608d5645b08d1629a8908ab23c8d8485354fc29a3054933456c2549f28244c58a5a155284968af116334ac8a98ee23c5596f18a51c4a96353d730908375cc848990de0f63888b0931dc2543b0a12422985246914f0fe3b99a14d5246b15529eac8a98a6a929983ba3206cadaa39392e68983598f2d668c6c91314d524a7a5e494d3)
(k 9 33 0x9694b2b657ccb8613565b52d29ab29832de05aa395332a154ba88516a5544684684295516d4350928a5245b52d0ea2b26982356d5fc97a6612f3643f90e102628498b7abe34cc094f2aa52496a2a0a58735046992d2721e434d4514154c26513172c486caf6694cb8a0aca28262a4a133534cd17146c2da6c9452924b45953316a494448bb3068c89514925e5949d92d2e61152a44cc812542929996a13a4c86989d3045c84f1652764944699a115274870458609192343f92625e2988719a2e49286325a62a6a032aa4b1257cb69453643148922a65c898850f2126478ab1492ec4d8a495a10a999022542752d19a2bc5c8a148411c5046f0774fcb293b07f2829291b1134b44958301bc5325e57c4b41f3066c837a762845789531424a898afac61ac8d93b51c1ac4fc97aa6a583593629611cbb04b46b14c0f99f0964fc4a8bb0fe0de3189f05322d3304a88a1a44f87b11a4bca5899a324944e8b62a63325b53324a5580585b0af2ac9d89511a27d73046565282565532965cc5cc31a262a6558899762e64653312a27d390d92be53c365210e21b24848924a21c1f8a115e4bc4cc81152234d30628a58a6565652b627d0d09796f4cc9d87b13e23457a6a5285c828a6cac2644c29790a955434d6709244ca7a5e54c2bd3f115312a49731551155054709f1521362545d102504675734cc61d3b1331525cc2493b0452e535050a2a568c11322421ec4688f14226ca786ca664eca9a360815949a89d2ea1d45a8a51365c4978c51322bc34a3228a27ca093315e554628b52ca2a49d93553451c6c8a292a9c8308930c627c5c9134b45cc9d9332921a48d92d1332e424ca68b9136a985792d0de57c6988d4e4234d913509d4cc35434b1))
(br 93
(br 137
(k 8 27 0x6113c4987f27e23c3a88d31c4a5af15612e53d832da14a3d81c4baa5aaf8848328a14b4950ab0c54dd8f12929a668c494d6042849293927e334af92906b424c089d0f64f84b55f312a084788d26e21c254933045484fd65182564c09411dc30547129129304af05086610e4d9470460d6c19ab06b0f20bcca8871024b8595092b651c948951522bc4f8372340d8930a506a1422548111a3045486915e1c424c9b14c52c3b15612625c9487b11a27c470af8fe52c908430764fc4383f15e27c1f09712a24c178c10ca1a43564e5370e259cad83b2964fc1f87516a358871562424f8a788e5044b0acab64bc25d332b40fe4bc9f92d07e27ccd81f13751ca115e61c558ad26615e4d8ee5e8a284099a5883a92d0e24e4295370a11dc2c44508f4a41dc610a11b45a894a3208e9284792e0ee568a594131414f4b4972f4d9)
(k 9 25 0x8118a278238f251c8a8408da2742584d92a4ec438d91521dc31c1f09d10e0cc2d84707e2c4af85e04f3147b0b48771149f08a92a304af0968aca524843d9424949a8872822c4568a091e4542043b8712721b43a9250772844b89f08d224568bd3640eead8750bd4a55503697a2244e8791621944a89f26c23432650a525049a850a2a63856ca388e4949c92f0b60c62345e8a11472b6c082f2320c258a964ec15f17a1dd5b212238461424bb0613a26a23495162534a08871368684a8298fe23ca083f08f08f2bd6313517a205a308f0ee2a89785e0eec183c88e21c29a46936629260ee3643d88f0ea2c4438b1b264245e8498c526c4e8a50763343596a29c27c4e484a6e60c5bccd13766c4dd212760fe5292d09f1214dcc1afe1420a62857f1b24b8ac99b13e5e890a8214e17ab7a6a2b25fc4dc5accd26a5bcad89baaa2d63fb0e58c5e8b28b660c9094713766ca0a7e09727c3face0fe4fccf956292304588cd05bc6b28e8496526a2de3c97a11e6c93b13a4b54b02b647ab2334bf87b12e61c3599f28e5ad3763c17a3f85b1652841a41192e3f9672c64fcc38a51ac9d89d0348fe318930a5234294424969192fe58c4483498a298508b659c9f89e3341424b89614b26a2c49312e4784b8c798e1c4668bd30e2742f45b1824d86084db0e398cb87338661c47819a964f82d82992e204399492ce27cad9bb07c17a52496a6a3b8cb91926a61c4e93f182514c586291e334ab4bd33))
(br 86
(k 8 28 0x1aca0a9622c9092f0a7254239491322049093f1ac12d454d31fc1d94f14525a4cc209412dab289b1651265383888e0934249094713e2bca08711d4554538952ca104578870f22c8699654e4bd04ca2a3184d8a98d663854849a2a5349291915ead85e82c9a65c852c852941a6555151cc454892261a66683345c94f0be1e52d0fe2425087308145422d5b27625c4a89f2c42c44c8a129a4ec929190772e48493a2822c48f022d650fe2752d2ba11e909130e21743286d0ee2a45e82f54524c2322c9a61a62f4850bc94d1a6908bd16221c8d022c750ca4cca29620cc1ec772a61b4cd16a11e9285e8459628a8529320751a6484a4a5a28a4684494a1943692f1520aa26e9086994a5e8294b146459cc58b3a2623d41089a42428b5069a664dca0a2a14933497a4a3588a92d284d9)
(br 58
(br 156
(k 9 25 0x24c9293514a484c19670863343182985750924ab284997a3342c52d0b94d454cb1ab26285e8c553c2c42c52d2122242c44d17a24cd30530c64949a9a32829d8534aa84bd2d2f4ac8b12826294f0b14844c92544c10d24ac483f85e92612aa395907718ca0aca226588b2a6a27e5398a14a51c3fade22666b3e28e5a87307f2e663c478b11095249d89f2823169a92f135464465654cc2bc31c930e22845a9690ee264a98b119a27ca484b97a4d8b19136a49995915f3155529e14744cd996f3469b84b589504314ac94a3225945a98525eb8835e3498a46c9987f12e30495173484328ae862aaa234388951423d8aa85555925e498aaa26698ab3141e4a513e25cbc87f0b25943089b14242453d2d1a62d46097a1591532e659442a26484c498a2344c8b5282226848d353456496899142142608b529c2fe9684b48944ccd0951820c2969622669a8698c54952926e23caf86f08e504a52ea4b4294870e627c668279261b44289716a43423c999530ca4345a88711a25cb10712642e4a69422829285097534c29429525224d9)
(k 9 29 0x6685c90d29a6c94f24a56c1dc3355d162364a693524a94863a821161ccc105899a328bf89a982538358b945459c4cca112a1fc5390d29e4d4bd0cd2e657c5e96724a52d1329a27d292f22e45894b2ea4fca496728226414a62929494b2862a121268a85889312a8685892910c4953b094a1246cc10811723644a89925296822c3d98a3041084513e10a3b9691320b9314b12a618a8691518c4349691333459c4f97331e2929f9412de9989692518154cd9959156534c99832ce5cc86af60c515e25c3f89f22a2749989924ca49290c5305350af0fe3645888114a454a693517a26e4a83f8771850ee22453102132358bd2264cc92942142494495292264d53f0358771264d44f11c46c0d63b8a52d65fd2d1624ccaface113494a78de69a8e29213216214abca666a4aca5a24c5647707b12d34c398614d452569133424485410b531c48434d2d29a1dcc488513624c47857cb796914d484d32d656ca99732ba508b514f27c4b48992f2a6504c11893063125396f0352c45a84d2a625a429690b1484cd0af25e57cb795b3065cc4f94f29a524a99415942ca669491262bca08669628d86084fb1234cb2a12948538b128257cc49692b224c9aa1a050926215591824b43f86914d294bd12949417442869892184928ac8ac9534a47128223c1c8890b1264255090bd2d5150b98f652c99837b06252a6894a42242a989987229c14eac8a1031254ca97a49414d4bcb291b4a42e93b3025c4109250bfa5abc897a420c63b9352944d44513b03e58894a8226e51c9991b2ea59c9f93b296114595534244946131555))
(k 9 31 0x588998aa4d4398229162664683b15e49442855559594a697a4cc154b10bd0e444846ae21623485ea8216212e5e8951b42345090a0a61d89284b4b15949988522c266594534d41ac6331454c5e96a2ac1411629983c8890f6898af0d24d45a98a34c126998710de17a628790f62d42bcc72543187317c18aa7824c2d84326a2d469aca978630e622c5953f0de2384a849a664c822cc51dc5048f1211a6155594a294f11e588731325385e8869624649a8b92264bcc108d266314898853342845a94515e5ecb693529e144a08691a43c88d28e46c9f88515542431c5d16a5e49694d26a31ea283d91328ea783cada112a08633142f4990af2c41a48f0bd1dc53844c998851126286529e2ac5cc710ee29c9688f1324589a8a11264b44c8bd1551e4398c72f229c458508ee0e2429a609511a54d65162668d4a4a94853850a7e18c8987312e34c284af11e141484b90692d422cb106691a8c92d24a224d90cd26a2349c8bd09d4644d81325653337e204bfa5a17a9094f35e52caf88911e5386692d2c426635a122ca3351324a25e16a0c644c1989b09e379af0a75cc5cd530998de3999a11e498af0a913214e2c8710de5e867c9994e23c5786327e26c978b606a2926696208e4ba5211e2f44cc6b59c2c44cd650a72f26089d2825348c95924a8689985aa524849294d0e223c3781f12e18c578850e6126468358fe2644488114a2c4a101c97a1fc3286694e11c4cca124a294b90b915e264d189716a22c4da2a129142434968710b6484bc88908d424a5884a2a08a9a8999724988b1131bc2847f10918c44ca5089264c708b1390a522a5ca660cc1655328e1fc164479472c64fc2094e13a498668be25e5e81985a97a14e3986325e358478e212f23c3b8851021c413cbd0fe1ad67141224294a13649f)))))
(br 134
(br 108
(k 9 29 0x11d1a630a30a2653721c898b511e16616a16aa38ee5c4c185311e27cd71721531dc3289f14e2cccd18a1661ae3895f1725249da6a1371d4411352c4162598c4a26a782266b93223a5e8c55e447458a3226e34c89a6616d246a59393366241e49f2a62cc11ea598528a8e852d1d13a4d426a299ae2964f9a61271dca29532464c8b8a9e28a23c4d43a9a65883b84991e2e63c8871ec0a58f222cb31dc5d87516a1666297a16623a27c468f234cbd84f0f65ac9194f0b92c44dc870bca96a985893f2924c493aca296c894e11a0fe3b9352464ec29d2709351cad8b129e23c52d731235656703c8ee99a9a02f9665886b0a654c3287710a1624684b14f2641668797a14e56c668b214b2b25fca28593522347951c17a598d311a23c9d8a116a5151d0ea1629c81ad711a64b43398b2b663c27d7f082194578ab2e61d49cace0ee4fc9d87324614cbf8590ea13c378af11e43821d2315e25c498b12ec27232877159264a7a26ab81b4508652ae9c88717629c9396d3025c4214ab9272dabc93306986b4e53522a26e8c95b29e2729695d07b5243c965102448538475692ba6044758511e3b869a9a68c4e5732461325983351d2e6bc8b9850b2e8982986b8a730634cab8b32463b95d28a53531066a3a3c826234d1d2465cc7718a2e4410932e6a481dc3492726a1143a86d474548510a72044e89f2f22e469879292448a5a9e928628478d72da55c3d83494e48c59cb2aa66688d29e0ca5883b94f2cc35d4d17a8d82ec879392b6538b30d32c4625590aa2d46299b2a66b4cfa9a29ac892d31a56c8a9332325d4c1862a7223654c650588cab28411126b84ca260b355c5392d2664d4cd91b27221cbd1730b891a6b9150d7264899492724b54b11349561)
(br 138
(k 7 18 0x24976a488916a2bcd709d1d4a78c711b34c51cbd2aa07f51ca11570d314e4a93e1ae46ca91572e42ae4d4a710e1049b8652e214f2f54711234c4d88f1ae3c85389b11254ca08b910e1d4990d71a68d9551262bcbf9535245c8a928a5044c95913e2ecb115714f2f50f)
(br 153
(k 9 25 0x14b376304bd29c6993e14e478b7a9a1745847f11d5cca38594ad89dae613c69a9a29a2f824d4d26a5047f37e524969ae11e57d1b05d91d56d8f0a75fc2965e9572fe1c4d294d2765cd390b783ca3a3154b3364b4a496508f46ca997f2829b8bc8b39ae67cbf93931e55ca0b0615729a4f94117a1ac9b849a9a6b8bd23a29c319532d64dc2e94109f1ad6f09319c3053916f1ae268adabe314b30b0a760fe4654930a0da2995f1022725fcaf8c5020982274d70ae9662754d0b32e452c60a32b988909326c235570932762e4304d756c182224478b92be6bace16746444827cc124c584ababe538a494d2ca9b8504c51ae8d83495717246d2d09c9662e44c95b13a2ec4d9425883494d14d4ec8d9390c155cc795f1424dc6f11b26a2e45854d0b926c4491d26e4653f0b30ab91e272328b513222cb10932244e8c50b21d45d8699351674e4a71552e2968ad8855942b69a849a3a23ab287b1ae2c49b14913f136194c299725a6b84e91d2244eca4ace0dea38afa72136c7a362825944e51d1655ac4754b2a65fc5da6e668ab84fa721262caa289b2aa4e4cd97116535c5a80694a1822725e9761ae698528d21395c4c50d713e2f4468378ee4ca9a12611eb29b31362e4668c715734c55cc517a2ec9ca821573049c9120a90bd5e49328a126b49391551fc57ca11615945ccab81c97ab68d34744e4698b91ae2a4609620a55044a9652d6314264751ae96a2618a1132a44c89f102b28b914255c8c94914d554a393926a254df)
(br 105
(k 0 0 0x0)
(br 163
(k 9 35 0x26a1453049c95725a0caae659a6a5b44b8af2c4a08194d74745a85894a2725243888113225435c892e65a49d957334294a285999a29db30a0a9e4e4b32aa55ca49710f66d4d086b336504a593116a294b48cd15e9ab062ca3b83291d2a625c2085354f08523a25d61276292498408ee598588a605329c890c119ab986695614e9bab616230429867262292668599264e85cd391be1c43b95756414927ca759c145152598ca25c358a50b3334458b515e254498c61454e4aba2623a5086684d4cd2c4b9054cc192655ca794e44c7519524e29a194a99ae1625c86ba5a0a29622645594e6084991a2bc9d8710609624a8a114d1dc899572e691848d4b2ce5644dc9395726a5483c9661265a97a1122949d9230e2614ac94d02556544c9694916a4ecad8cd13b224a78504894dc335571dc53cbd01dcbd2ae8994225a23a3b95729c9a86b9621121123b8a118c29c48cd723a2269293b26ab097613714c4a98e0a50b294a21c4b8ce54c4284a94b2f452c8d07a09718229c672c4b30b217a2342986530617a598329622e6b09261371dc7502c42c46919c2c55310a5345c8bd282234b30962ac84859ab21ec3aa9e0531d52314b0ac94d1dc9a8934dcbb173246b38a593522415631852a462149d8af1890c6a69350810a64d4848a752c24cb109326a3689c9350f624c9535c17f4e5732ba5949f9570bd28298832a4e1275cd4f1234245ccab9121392952544cc5)
(k 8 33 0x2251335c4a8a696266444d57232282c18a09570921643a931232564cd1255242c52d12511a25cab94a23a9a83c94229c1e4a50b62bc4293135c9b83308718c15eb3a82296b994f2fe1ae66891aea22c2e51312726e29ca79192764c42cab219c3685d92a136584b104c481234ac86096222c4a92627e60cb89272ae2ae5354523229a55c8c91b23492909262878a783b9ae2349b8b92e61ae8d9590c149d3514b0a53342249392544c44d7308d1b48785392a1ae1ae609623269aab66282c426a3b8971361944a92728a6693114554c52c8d0c10b13342593112a4ec469832ae34aca214849661625643351327c29a4744693126e27c5c9270d221457a264ec918992e62ccc714f0b0aae6149d93524ead90f18210f3153709727cb98629361268d8b32f444cc498326aaa939))))))
(br 132
(k 9 32 0x18158c305531a62ce988a695d2b260c449452969193b11d5ac14a1825e94e24c4e93f15a27cb315953c272564968952fe5b4468b88b8ab2654b49a92da5e51d18516a2956b13a505371ae3144e54f112514c89834a44dd1b2ae0822364a8bb11e4a5650284c597929a1fcac8734dc58c8934660c58cd73223062258f1376752927655c6996715a5852f04ecc7894a5a9b9830c627c1acc711e15e6b89b9a6978a096629cab95945428ab294129a56497a921820af4dd292765ccab894a9a27c59d412ca525550d298516a3153728a17acd8cd91d584a98a2982454285551594b4a093b2ca025573475372ca505670a0a6ea4856a7e2e2bf99130627c8d95725e9986985988e982b38c717635c9b94f10e23a2044695d26e9794d4644dcb2817a17ab98594e42844992d11e52ca393f2da4c4469761668c8b88ba2145b541594c518f58454898a9a28a4e49f15a2044fc4f88f17957cb585ab021392f45d97f5942ceafa5e272b98afaae2242f4c523299862aaa2ca4c85d8a12e64b4578c535c11a4c96d16a2bc4a8a52ae2849d1a60509732ae2648c926999a506a2d44e87512a12aae97518a554c102f6ce96d0ea54ca12625554d3525c4554a79123526982598a65c4cca5ae6173224a6a8e2aa6b84484b55553cab8930098591762a635af66ccaf16609b166a99372c64cc5d9472da264c7b4a0756145e56516a514a696d65c53c770952826085a8c16b4594d308512d3062d44285d9361763fa9e22c4986d05d9423b85d8d62cc4cb121760da3b89511a1649996d23c2d44c85508d314d709717a112a793e9c85b54d09f5549d02547511aa78a516a214a09450c7896a725054f2f44b46b12d5c42f4548b513a5c4578ee5f4b485e4bb53498b122bc4b88d27221c548a5282534d58752d22644292d2d65ec3f97132e274498895943044b93e34c224d726655d2f4a513)
(br 135
(br 140
(k 9 26 0x4d8a684b94d32a13a928c13024bc9889a94d1629daca14e428af0989665c49c95326a4bc4aaae6295913247414b56c4b8c1116628ad8529622345a83a9822644499a2ca4386b49324a2a445afe1ec3356b1762ca1534954916a22cc192735c3342a44399118a294989664285ccc1135314950459265782cccd15b26c630b31d754c4696508560c458af1760c65889553c2ccb9aca6b4c497916a294318c51b3534c98b119a2ec2cc49aa6a597f2da5244aa6e2e655c9b95b306594a795356465cad8b28c526223d3727e2a6a49832ae97a520ad93730625c58881152b98a714a5145d94f1662b624ca595352449cb9aca29255d2f149215292762e4458e626e2ca598114a510a2d45688911a4e4bc99a2b65c8a9a420a74a49a93b272594bc88f27c27c751520b32ca4ed7311a56c9b9020da4d4468b547447429a59a6a1d42d8b5272594bc9620b11265c9161ec2969b96d0ca1ec5898318c6642952916a5d498859a6a4e4b28e60c52f25342c9812da53c9d92116255d532ec18aa99791624d4a693b07724c988a94bc2c649862c318ee5b453aa606554c5254b0c608cb69521cca7894ae615315a2999a13a9084096209d4a454ccb8ad5949d8931625985994f0b54fd830790a5162b293127eb082c54d166205790b34e454c8b35cd9)
(br 146
(k 9 28 0x4bc4a4534d912938a5ed630a55d4595af15b29cd72ae2364c4c106b926c1858d8115e4e4b094935c4d863316a597f2e25d45291d65c60573065cd758cb9a6a53c2c22b4a79ae0f24e95714a514b314d49c54cb909a9662842c93905321c35a8e32e24d151970a73064e4938d752c299750d713640853a6a53c2929a893272624428938aa5145c96111a174b31166281ac7711e14d624439352cc5c83196a10a2cc9b0852243649a87b25e4dc3592e2b449c9a9972e6104228b51722b44d88927c14aa48d90b21b45a8ad1822e44489b0f6538215290e22e4448532340733647711a2e4a78890b25c44088f0a72144d93213629c2f2538ad11a26c4b95554c4f8b3474132214449374a43493508a1ec0bc8113a13211a6294e5241dc539b20c2264539bb35c4b86b8c61365cd530c0a52c18329a51b260c538851725998515a498498a516a2144b894b061c4c295713265c2744689310e1b43085990a2d46089929c262538ca0a7234b90932b429c8914f18c29c7b51c62c4d9812626246294f25265c9a852a925d99a30a07958c772a6634a295d30e5ecba9832e22b4252428b28611760f2469750eea58c8a9aa789aade5849c8c5a62136bf8a590e5e453d1509b5cca3a4609f172a38319ae2e6ad86caa626c4d57115e1cc5d9492f245521)
(k 9 35 0x19a272b995359452d971596945a8791855d490859a8e0ea215790cd224d90d72c51d1533044e830aa9947474bb1694ec4d94f175574ad9490792f22c4b683595353414d5cd652925accd14b35c35cb514b1ae2f4a992a14a54c2ca668a129e35d4d1822964a97f292598c2a42948332ad89b159574932ca0bc97a30435a3a35c4795d5ec27249b469789c8ac85ab524848e96d54cc093b2b6aa82aa52d652b26e4dd8d70d694ac629614e1b26688b27253ca4a9a5ac3197525e4ecb198a0b34e54506054b29294a6a2a65cc4d5215842b68e95d2aa16629c6c94d0f65954725e18ca4a3612e1575cc594565572924ecaa9452cccd12921c2ccac92a22c3d8a6ad629ec1862a722b611a59a362b456d611352c25345693929e0bd254c50f623d750931690612cca29492d649ccd0d267c2e4c517a5d44e99b0f653c9b09491a6b8498a726e35c7312923a5646315b0c54dc9c94d3765249d87f306306cb93515a9782754d046a9a62a420d717a4e4ab97f2cac992918a5d8b29592ba4d41655348da9e9493948c1354bc931324e4a787317a17635d1d13e29c918b79661952d255c4ba3a2b44689f29e1ac4789d0b2284a492f2c24283ca522b65a80ee4993529a524ab98b13e97aca07756c468b916335cc18bb0f61323188da9e48c5999a1ae4a4a49a928e4dc429392ae2f4b086929e18c5988b314d94c413123a97926584a395926a15712f6a4c29612be5b45c95926a6049315b31e3194758c30a3149893528a23d2f1ae6eca39592c2c598332e48c5394929e2cd15)))
(k 8 27 0x4dcb198322630a4dd532b260c9b1291ac4392308b44c3c9613144a45291a2a44a8991292c42829b93f4cc0ea58aaa0a518e898952b62a44089913a525730950c526c548994644dcb90971322344a9662b44f94714114a5149d9492c21025d87b16a49426652913314aa89b8b313e5bc499254e44948d133464438c5854d4b4dc999590a48d28c85651963c5257f18f2b2ad927153514b688c90e28221d8116d292968a9a42948448bb252a384cd294543149535c1666b854926554589232e64cd35)))))
(br 131
(br 105
(br 99
(k 8 26 0x8a850a521d425ca120cc597312f5ac3e94b0f654c4684293612914a484a121a99811d290cc11c5c88d15e8a88b24c1fcad11f1321c49a94b0a626c8687d252204528a915c1f45084b94a4a8998a51724542c87d21a1065084995e10612a57a962588a88b019ca123e4b42e87d4bc2593f0ae504a98970f62142549c9552bc47d150b210a54926358548751152545c8de0d608e958af0921943685f0a508e2e4750fa1a43088d0761424d85310212626cc98a112a1f4910531364ac8b07525c2bc851290ea4cc958b911a204458498ce378aa87115c23e489526288f8af13615c468930da25c428a9182204568388fe07f174250932442829487d292434548ad104ab1651392ad13)
(br 87
(k 9 22 0x8a8d90850419295945652f0744d92623e3495312f2ce6283c8f625259c990670f63645c88d22626c378530cc2544d9561260ee6290e021c671ac3da7226c4196210e24c4189a8a61ec4d92218a51c8982444e448935315a910a3d9290d92640ba629622ac4a82552906b51c870c52522c44aaaa10eb3894936248968a98949264b41d15912424ca0a1a44c588874ac1ac419152261e426d210921dcad03f9222c48f98a174ac8b11729689692a23e29426e4895327e5056343447c47c772ac3143585921423e298954242551509518a2c62c51f22aaa8588558f64b82988690e9589c9360ce0bc931530ee294b486111a12a2c885095344315094a41acad05c921236554ab88724c4b8a512a2c4831d412625c3c8674549082e8fe4e4488178aa9266284995a09795a296235392aa4ac4a9260f62999b47c23e3d92b4d419b1ed1f0ba258ae8910aa2428f91312e5580b49316212c3f8499220f65683926a3583d886896a724996b15a504be862a424a41ecbea3e122548973645f)
(k 9 27 0x1292561268a86911a5084907f22c3d8850ce136284608a911658891084a520ce588ea0ea20c4894a0aa8711fcc51624545489498219c20454d294bc489561474e41fcb11821e44890922a2643588b09ebd816295a2a2a441a1a0ea106589b20d616222c932e646c2c56b0ea12f24ca105726c21c4b0932365acab0930948ba508611361f429ac6194b991b22626e3a98a25e20d1526a20420c4b16122646ca994d26e48491049a7226a284949491025052f226435331163d833848a660f68f8de2ca2c4204a512926c8a91f1263f848899a7212d10e4dca696558ca996b2262a494a5e4ac4ad152de4342f87f3642ea2948f8b111f0eac48771063d890ac253457c9315606b2c46f12b59c54a8e1062c42947f0529065c8298de10e2587707d44c489320fe47c142b19371021d4528c526a56418ab1a4228e8d96b07544c0d8298fe1473144b4d910647c911363da9e07e47c1ec8fa5e126848b5aca0fe25e4989c8a913222d551b25953316723eb78155452822344d92b26e1ed1500fd6300615d1f2de6444aca3a2a5955f05d23ea788a83647b484498961b28985292a0b12422953305d454ab2b41591324987b282534aa86d0a620437a5e51c4d8ab10e44c4e4c51b24344a92921497)))
(br 99
(k 9 24 0x121152284b6854826c470672b20fe258a5284284590a10ea2bc558b5182264428fa2429aa52498a49355d454c908351422523e9652ea5389aa0632a07cb99ab17209681a5a0ae24d4b14b4344d4309792521452924fc7f07f4e4428c4a9e2b52114129cb28b69652ea0e29a91a2ea1265ad030d65d81c53511abd84692b12d4e54b1212f217915a2bc5c8a115620cb2a0664c959291fc9da5e2b21265b54558cc4a8a1269496b1565cc5155b2ae53c9f96d29252ca088516a2f28695526a54a3e26a53cb58a4abe4a4aa95315f14c6041acbb31ac985db461552557313565c555210a0aea4244592d276bf89793528a4dd7b15a8a83589f0bb1f49f89c8ea514b2890af24b4484a91212728f85929642447d0d0754bc4b44590d45450a6615a0f29484589b1721d43e9264b51304e4aaab24ec79152172978a108d0a65047107f3065d83892226c2786b07b07f0de2152f4cc59499824d7343435a960e21392bcc396d3124fd5929a584ba88aa12244a094b54c4e4272b289b2c2534ad8a593b13653c5094d2b6b18359766ad2d13b214b7884a665f42e5350ba81822c2fe25a5a4cc711725941562852931263cbe9412da184468a51765944b8b91369c89121289850838892534ad94111617ca9854c7111a244308578f2504408ea23e5c849a2a34a998528620ea2e8969931021e45592922a5148548429c408528f614c2ac8b1361365c84d8af58c1ec9104b272594a092f0aa204a583c922554359261221564cc9da72378848b92524e4998532824bd2b19cc5)
(br 93
(k 9 34 0x2a92643a6a1354bc9b1420f6086906234ac96731e4849795b2cac1a6a2b41d89b26e5784687b29c25827e9a95b30ec189f91a25c3d9c33462b89a9561260979068a94723e64c4d9290924381994e4dc558a12a42bc4d89a92ea7819c8d1361d44e53518225c5093e2b619c508ad09f26c2349725eaf80ce578468e21ec9787507e11c4d9261acaf8570ee284538a602543e8e20bc2d93e4dc4086116223493136284a683509225c60c2c55f2b4212c187d26e20cc10c114c284a90b11ec5586b030b0619c2e85915268c1784b21c5397b1fc0bf8d64bc3327c9b9870ee2ac4bc830a613eb196f09b4fc5f4849930ea2943b98726e4fc558531063f8ad0beab226a3d8ad242538568932a429653982285330b794e2941dd1f09792e52c8691f12f24c489750ba2988715257c4ac7129e2669f8a595e10c15e044930871dca795f1022a45083b0d629d63136628358b69b225cb28438d90d696849ab611a568831651dc484a912127c4d827d6d4cc27cc116d03897957c5a9650f64f955356184c383fa6e2be558531061872849704a86d0ca1f46c8690b2204388f60cc4985735626c5598a1563b84995218a1c43585d14a2a4af4a51302055f47c7f13e5b4b096b226a395729e56c1fd3f2664ec2b9af38666c64c46a6e11a2a9870b615e2840d647c7b29cc512613e55851c0d68fa7212d1fd452ae4fd5f0a1314c393b07f4dc470a10b292f1b255ca395b2764cc9730e1a4c51622344b42d94e2985581fc7527c6c8e2266418b29395a44849c90914e2d4aaa820e24d8588ad2a44b4c103053947c5ed5926e4ec548b4ab65bc999654d503)
(br 85
(k 9 27 0x5e49f2824eca590d3045a88b12e27c0ec470ee23486858a769c94915213e0ea26c348a15545a8711822a53304fa6618a58ab6272b788193318a1362c53911ab2821c3785d10a1c44d8c14e4978a914c25440c8742421c4687f11f27c4a8a92f246c4096511f2c483019d2d5944fb26121314608a910e4255304faaa3043897914220c378af0a621c5051f090aaa49899a5e0ac941554af93f2923a88d29e5b4408a1152305534a44841c4c494b32e5d49f8a14e48484b2da4cc418a913e56c60a261721fc40cad9492bcb298d1422145497f2a62548988d11f27c4d9220a51523048310a1c41622a48321c24d5f15f34484843a5216220cb90a92843b83392e1064f83889f0f689824c8d2121dc4888512e44c950a954c27d33081962234ad860926564af94b1062be4388516a284a994e2421032c4b90b21a494890a2609646c5090e252515530872a6869092662a4c551c54c628b10fe10608d31493136214af15325c17ca725e0835cca98ea4cc26a4193e8a858824c1fcb140c3891512121ca993f07629d5f22626cad)
(k 9 33 0x147049a8a8f8a09450a6244aa890af64dc2e88aaa62942c8a094d5b42ce8aa565488fa72272b28418255455b4aa9491594e43a8549412b258841a2a8686ca264b444c3b9832421263895904296920ca912a2d45156525a13e8a841aaa12c338754a40fa2947f09a63c2d94d0c221c4b8b511a244338950951293122e4ba8e20d6b094d24c4a4c112f0fe4c84a4934e421c46aca0fe22c868418f668c8f841b065544c82a92a588528b9926326468949821fc4c94e28e3063d83514a1dc20d290835542e8992a5350aa9b510e5ac5554725e5bc9d94b2c24dcad8c11329a96715a58cc68a91375e44dd6540c24c8a83eafa1d454d7b2ce1528690326c2064887d14e6542c9411522345c84589121a5148a86132a5cc2d84b172234a58e24a4538b916217c359411d4a591f2764bcc390928a2a4429370de1640ea2c92e1094e5030860d628e9092b0fa534910912aa9a805918445a7217ca3b8229c95a5a4542de95a1a3d85289128e56c3f8438963b8258ce2262449b07f10a2764ac530a715b14b51cb38b126e5c8ce17229a908aea52424a089caca0f21f52d26a3a83a9361b351c8f829a1a26c8a96310d1361e445aca48859c548b1194388911ac0ea94aaa0f21c44886b1212e44b24cc5)))))
(br 96
(k 9 23 0x23e15526d29098936b297640c4345596217c4d4819671532c43897913644c849661d4424434589062d61062b48d44c21241aca15f24d29029a263a8848849069185d90d26c2c64d87910e4dc9194743c29a2ca849392ae46c9b21aa989689b14744c2b45f40c4dc86903135584b390923644cb304d48d226184aa8952ca5d89b1661d48d8ee578898b49792622ed0d212998a38ad20621a95a4e07b0834bc9f8790e215c4a5572aa4d51f03f2c42c54f13621cd31392f64bd0927251c4394b0f25942288512a1d4b0894abe5fc4251f24c57c5f26a40c9398e0551525ec29259abe4c49f95751c0ee1fd2b04f8fe5983d91b2a69b8988b312654d0d04094726e439768783fa3e26247cb394b40c4e52d05988b2fe46c4c8a92521ec639592e64c547206938938b14cc594345674242c49593628e2524d93303ca1a46c989590ea4a5351092529b83fa3e2b26384da0623655c8792349c1311fd47103184999271324dd61254a7)
(br 141
(k 7 19 0xb52549486b07e1e43790a4dc59d2b1672cc9f8b10e269a1a4c84a9b224c548750a72c44188e93622a3881a50d2826292f0c54a45595e09c95e504b08ab2c484857a5e67c999291ec31429c6296615e4d8438e229a958b11651ec4bd2943c4bc2ccd922a568a38699b2504555292662568a92f1471414ac3d9332c684857967524264710d92b58304d4932bd21)
(k 9 33 0x2524d9264e43b88a92e5b46754f2ca23453853a8e2a4819550979a663c9b8872fe5d4bc9652aa2d48a96b0af2beb98b98e21a6328d12ae1dc4bd351528f84bd094cc24c9989b0d654d0d034c532c6554af91d0ca55c6890d47d1315f26a44c3b9270e21ac31d0d15222a69846aae4f84a509136598539471661cc4195b0e21664992715227c86a1e10d0ca55c29c8d17257857ac256c999271222a45a92d22a34cb1079095a5257828e5aca7122468932cc81858a2618e9387115225269857ab6a6805992a86933252294538b125e25c46a729a92722620c8a8a91a640cd9051c8d23e8494913f0850a92352f24c31c7513e11a9092d0638bca12358bb0ea212529594bc9985f242899532465ac45817caf24c1d84711f2ac0d66649f92d0be27d4d156b085492f20c2ec771092cc7f084abe2ed570a94ac4dd0f0c70934dc9f92d2662ac95843a0653854852d372764b49793316b25e8985d9661d42acc725627d4d56c15e27d1f0ea28e879131c45349b93310e40cab92b2ca43c9093615644cb110f15626eaf9133644244c56517d52c909591332622825b48e9210aa1d42ca4747f5e4539592628f8a29232c22e44896211a6cabe16d47c988e21a326eb68b113e284388b343c4249b0132afaf2564c8896ada24c5e51d1b2584a78fe5283656d61425a4c55f55426d49030a3e95825c579095b46c89f25a294aa9a10ea2c5134e444c3c94514b5e410607565c6886b132504269261741856347c6396129e4c489889a6e26c40a5e534d300e43f8935642a48142455841ab61dcaa88fad62ae4b49b29e1a6205310af595151030a7484699492564548e92d49cad)))))
(br 135
(br 104
(k 8 28 0x5950cad22620c8703f8a31472344886921c898488e25d83d9360c12ec6308d182206a19350d2654b32b60a5176a19b236228e1662d49a97648c3aa72272b589b15a49c304a71b24f849c47c9f4e52911f2ae137254af24e9d88985d85da265784726e49c3387b4bc51c364ad4545f0fa2844a8810d21243b89c8fe20c2996b25226c1bc84a5e3642b5150ea19cb188b0392bc18c9a8491363d8a725c21c53818c599452bc4da860f6978c112a0954bc9197b0e61c51511f1664f93b26412f2644395e2d4938a514e27cbf051d8327c2b90d09a4f4948610ea5cc599632ae50c47d232424dc8985445509248cc38c12520ee9f89194e25e8493706350cbb0774ec5f897a2a65897891a8e4ed1b)
(br 132
(k 7 33 0xb713d2ae5394b0fa534509451324a4d197f21c9c8bf8284ac969176539a527251d370428b335e21d3d0c6a184a96d1dcb754c14354d3d59c50c5985115a59c24ca2a8e518b38b326c2dc972d6040aa65b89357c2ed3b02dd7516a1eccaaa657c5193b54428d5b094a9650cba9672deb888313e16d51caba3e05dab2569631329182ec24caf5cc1dcb713216e4d91b43427c8689e96e2a44ec9732c14250cbb4bc21cbf)
(br 181
(k 9 25 0x4589b023e4a8be25254c5aa2649844c9b2c42d4832bc15eb989b25c5cc22d532dc47c5888209307f27d1f2b407212c4d8939960544091b08b2b4b110a2dc519312fc4d42fc4851315b15948446a621e4b71210c24384fc354ec81826c5a8ad2dc2309b48c2bc931132a637824caf2462f849ace2b64f85bc5f9361fc3086f2422341164d92e1323c8910b727c65c7116217c49a1a28e5a49a88d0c21fc3788b21a27cad89313649c830b716415a5fa3e0992fc7d364164988908aa9132b654c518472dc91936132508830ad32c4f87d04d996b998523e8a821cb709f28cbb0bb1432422a656451c08c9caf6a19731469b89897e28e5096e13f0874844c53551caf08aa864d4b485b97e28c5d8af1821bc430b497f29658c5196eaf8484a68932b6554a28672a246c6093f51d6709327c2dc24c950de26c5f8731430ec5189f32c36523057a7226a60856996196589271462fd1f11b15a1369b8651532fc5455b23eca8194a31622043496910aa38519323045490e5546c8932b632c2b49f32e2fc379272a68181166c8a327e5b98f20658c49836463d392a228cb713259c4f95b142a989513755caf8b114732c1e4bb09b48c28c5f8a147c6091b434a7)
(br 143
(k 7 21 0x5382bd430ded395e58d3f48d790a924c17d5f0ee4dc40cb324e1392862d4cb93f51c939a3434bb849a761664ec97086a725f81472c49e87517668449a7248d790bf29c9f0b314630a53838996166318a924e2fd670cb4d412314c55cad2ce4dc3b94e22cc79770bb57c9493b30432d95)
(br 90
(k 8 32 0x1cc50cbf0a72dca8863136244d08a10c24bc4a9594f49c89954c29d2310613611c2c93126e17c4087d152184438970de2949188344c26244cb71d44a4c113717e4e4a309917e57861c5e44dc899429496e2a65489bb2a09b2dcd90fa20c930a997e1ec609620992fc1c53713e24c518c113129c3e9394d44d444c9914e5ecc499d1874c4b8a2a17e29c8a9391353642bd1b59c31e53853af226c3a96726e25cca8bf32c4c42fcaf40c2765f91310617e5398324627c498af157236a395b09b0bf2dd3914b1c42c4a318216265a1a17e26c4f96605d4950de50c3d9422944f8a71360d24a449aaa2044f497a6212ab8843a6a10228449b2a1422550d2dc2ea5b8622c410ca317925cbb)
(k 9 41 0xe64f427a45543142d396e24c5658f1375949a89e9a746c3e8cba1a6a456c0215432dd3d364b896954cb698925263c9a89964424caf0aca8651d570565534dd9b054d3d142594948932c65b92757c43416ea188e5943999b1764fcad91b4c44345d8650e665c3bb060f62ec5897121a28e9f9962ae54d0315b27e4d4a993e59c28e19686843a7aac8991312b48d9150c8a425944c9712b229a988a51626c8abb529188d80e62c94354cb70826a49899b0ad60c50d57136264418af19628c8197e13926e58cb896720663cc189b84853d132ba8850962ccad865136284b7152535432ce49d530b3242af8594815fc27e5b9954c44f827e9e952ab89715e1532dd5115b4343394e029d592d25b9312be1bc8196709924c54aca4f49189f29a1474e4259633061e4ac93115957cb38539261bcc292324e2264c43088330640cb389730a51d4327a4284dd434843a9b21c4012d4728a10cb88952dd43079164564d913619c22d632a22845d8771434c42dd0d10624c4f8af206539131ec1945f96209ca4253407f21c792da544a683c96e16437881147594b495924e2a49ba7a58c4f55714324e8189b1532fcad89315b434a713e5181b226c5893251491a725547d09f1322425494304f2dcbb84f97e2444b8bb32c54c9e81575ec5f96ea995513665c939892ee9ba522864dc94a761b20da9895511350c9b9034bc1b24c46528a2624dc9185d8bf30a49d6713932c0fe30255c369c536a16eb288e3c89f8b22645489f8a3b4a6c4af8552b66f4b19272ea485592a213d1b24e4518512ae56ca89650721644caea9889ea06a189b83ca866244c95b51422c9893e2b25a44c9272a6aa8918aca8615151d312b624c4f8cb1622fd4d29c3652f2b40d948c5989b15e5543e87712e24c4f92925e2fcadaa665cbb92727624e48537262226b38cb45579))))))
(br 128
(br 143
(k 9 27 0x28e44c5193326a4fc948a909f18e1031544692b22a4cc5a9962bc50535212364212a38bf2a49b8ba84934d570c115707f5d5592f236523189183054982a5967226194408a512a2fd5708414e26a5499617e8a85f8fe34c578b512a2949906b17e1222044689514a688770c22ec3f8d91321a2578e22562d65388993726657c939822543f8d30d32fc8509f0bf1ac29c931622ae31c870c11d45789514a364ad1560a921c1822b4ba94b37644c8713514728c9f87f344818a721c9695711a4d46c8b11524a4b18994ac2b4571231bc2b45f2bc40c518539a2558919a610e2bcb308992b51d9712b49c51cc714b0ac90e2845995525253996a186586389f1a22bc53a8e15a5293712663c9704f8bf1622656b0ee25d3b0c113534417951ccc959167365511514c44ad7b2e220c9d8a39592ca555432ee2a2ab9851131dc2c4a90d909f2645a8b1099254468688fa2a5352bc25a9aa6e07d15a424af25c1462461dc9f28668956051a6a124992522a4848a88733649b8ad15152c2d56916216a3a93b10a132af97e2a24ec4289329650cb183b9769989694b2764cc5a84c90e2a4b4868a564a44ed092866582645f8610f6a88851826149b9572961329a8b38a9424545431434ac4cd690991f4948b531d2f)
(br 147
(k 9 28 0x27c21c4ad590b32c494842a422429f8730b58d11a48b1020f65a99627ea18a50de46c0d24d4c12f24846889b2ac59cd908b166518658992b49b8a38658658fe30434c5f0de4395b07f27e9084f4cb2824d4b793f13c27a1562f85953f2b44d8a1182538b51660c3b029e8de13f564992c22429994150c14326c9993228629d591a62cc9a92108b1a43047f25434c6093f1423649494116a2649f09513d564528b52862a49496755c1bc9a90d2521169091b13e5196e16621c90a7616f26c569212ce1325493d26a0ee2a4558d92861fd5b146978154b70b719c519511160d4568d316221cb085b93227c8d92e27a2b24392f0de2d42c8a093d4a45fc7709b2541dc2049b1a63043d86f13e4c85b9331529086089f87f26d3709199653829c99242254ad09f4acc71525e44b8d91a65043f89f0b54d44a86f2425b9471a21a69985b9322764186320626e236a998728222c6887f25640c909462b64b44ec4b535744a394b0a896edd8545352d2214bc93b6941ad3f0a348428d7f13340c2dc999614f41bd1b039aa640c870f6978aa87b15b27c438d328229c9588e0992dc4a8b094e4d45887f17928cc19212ea5643194b11b51c4fa1a2ce4bcad034cb709918c2dc7b1ac5e48b24246cb58d109f29c06a459622361fc6988b14725e2d4b11362b45390e0991ad3b0a70999525b8b50fe4bd690588d11a45a8ea11b5544bd3f4a4cb0458d91524a49d94746c4d48694618c818ad2665584c8b10d6114b284cad6584568911562d46888b2ccbf)
(br 151
(br 99
(k 7 20 0x992a4988a12b21965a81f4819612649b0b2206af8b3a6a18544c359332dc26c418a12ce1954312d4dc56c54a7a152264bf09922656c9b93d2b227c264b70309329195a2260c24c8d2142164359431769585654338217550d532ca55c4ad4727e6545d54d12b16532d3d12328e3b8b096e2569b95b07b2fd09026d094ac5f9372d64cc5bad20b54ad29)
(k 9 32 0x1430b095b2dc9b0b759c1dc1425b9362459730a6a49905aa269488989b0b21d45889114a48c3d93d2b2958ad0991f4132a18670be4d426c770ea554d10948b744c958fe0fa264970c10c21b4488851621dc5087312e3482d5134cc44c26c8993d2d4cb04da4628e396b09bb35226caf96b2526144b87f16107d3445a8770f62344a49b2bd131134cd790af196b48234508359324c44a53d15a5b89112e294665352d64844387d2062c45189b256548568711362a446935030e5a93344c9b0de136918731521fc909352ce5b87d2962869583452b25c1132dc9b5ac344568852aa2864ac9b2d621c4b9466c88985b9352c25a44a96a1f446d291524cc508ad2ac0de24d1307f2562dc2ce89abe2c44993d30e1466c8a92525a461c68a2a2ce9693b0d152c4ac51ab6484b59552bc3653309926a658919561328193e15e5e4988ad14259c3592b24252ca9a6e1592d45289111a26c2d43910a5e4b489715a2a43447d20c1025a87b15a254438a32a65ac339212d225c8188326e4ac689290fa5d820c7f4ac5495711a2dcaf1361cc2bc7b0a91dc4ac590991363e820cad2ec1ac9335e46cc597908213c26c3b8bb28c20cab11b56c4ac2dc9b1761cc518ab0ee4b895a6e2ca50816d4354c2c29199624651c9d94b0fa4cca994d31640c5093e8482dc9b2766a432e5b9472b22c55317f1ac3642621ac9e96aa98ad07532cb0aa216ac493711327e6889893e30e147654c38a562d2b1554842a24c8b512b2a45fca540c5445b8d116210e6c8a326614a4f97910356455ace1671ac3d86f16e0debca1209116a959590f61dc5b9334d4bf))
(br 81
(k 4 9 0x24258c5384da464549a8a1ade3445692b)
(br 129
(k 6 12 0x1521524fc3a8950f656835899242a19332be22cb593e48c5390932c4d49304fc5a8931624f8a51765492355c9d8d9)
(k 9 32 0xd311644cb39510991b20d6a999931e6244c9695cc8498b2ce2e61fd6b0961d4a38951b244c598ad9a68d9772dc46c86a560569525b8998a72564c9962a6196699222a62be56cb49cb0ce2b68996b46cb199b26c2142dd1315a4f8958c64d416a4f5132861a6998951130a694344cc28a90fa4095f2d620c4f93213344cad3124843595b14e29a6252b12b286849690c14a42844a96b1064cca19692124a45695b0b714a2b4412564d4548a090925a56c9a88327e2b4958771fc44cb5a9a2d69085b8c12122784cccb1132d4a18872d21ec56860a123585486b09e3049a94ea38a68af16a2944d93514e5f98e06c87546c229290bf294a19652f22bc309090fa3445389f25a2d44a9234fcb093513f3043d8b12ac2cc458730ea244318aa9a6132998950992c44f95b26a2b53b044d572ca5ec9a96309b264a08c144ca188b0ae4a4b787f2b61b2998848898bb2b64c49995555c9492a59c29a2a5135cc50c8995a2269e84aad62665fa7e584b489193d4544cc39a5a2c215f44d6b484b7060933264949691132a4a18a392d2665a42395a4d4254504b596f17651c56a265a57509185baae50cb593115a9f83fb124d4a3969564af891a7a1763785a8d652c9089e9211ec5f98e07b1165f9610ee2cebb88d2f626cb19430b7266698aaa7a21a918b11331335544988715e1f469a4208b2fc9e8ad0ee4b8d146c26457c17eafa1a34c4896546cb0845af60feac89f95a164a98899332d6a18a998221a54c9725216e848af1a22d49a96611b1dc6893516252c90a7615712357c378532822cc54d3d08493d55c9513f6245854325a1594fcaf93d4d4364aca425549498f1232824f49a943252554ac95316663cb097f22a4cc96ad61025f96e16e29a9189326a50d4714331c5794b1625384992327e1bc9a93b4ad37))))))
(br 129
(br 143
(k 9 25 0x1760ca9c8930b30fa5dc9398222c27d090a613e568992ce1966394306589c93e32997212659312aa25cbc8848af27cad0658ca5a866ca761c1fcc70a090927c2f0a710418c4c8c714c4f407cad24c28a11a8497316a32d395fc0b129cad21255995054a7a2b40e2ab8ad18ea087d116424ca8993040871eccb4ac14e1ec870a7304508b316a18c4b89909931c37829c8728c65a86a3832e6588b21c29c991261e46c90909a88d0e259826acc97f544b689f2bc5b46f0ad3042b4c7070c652cc3da4e09f194cb093b4e9ea721965e4388af1265484f44587d16a4244c89313d1262f89e9b21665793e0be194c714744c5cc5357c2c4598930ad29c9a8a909528c579560fe2acb99910ca28e8495f2965648984398e25c4c85596228e6c8cb50d6b02b45385f2bc4994b1665542ca5192d2565049896b32a514aaaa2305472ae0b33052719628632c348991b24689734429c28e5394130a5149a8a132e2d4998539969c8af9560caab85453931c5cc410a7344958578a728a0fe5043c9451a24384698255c29cab08731cad0ad16734a564b297907f28cc28d14e4498c12ae2a2b1a1214e2ecd901bd5712222c3887b32ca948c2ac359670ea1c4428a30b150c2ac9a86f364408a514e5f8254568a91022844298f2c615e4e4bb0a93050908d15e308578fa0530be28c5495a2bc349591021bc3e92e15a5585ac918fe59cb194b2ae51ca188d32c14a438ab2fc0be4987b31e58cab897176304d116710e184ab87d0ad2662fc438c1544349312d22a471048d4718e25c3095e28424c8317e32c2bc9f2c6234991334d44d4a196a10e4d49585196a0bc508c12662b4b105f9462b45288d28651c3d8ab3652f)
(k 7 28 0x42459d43056a561ed2f42426cb512f4ccab86f041a8e4f8af12b5fc2a4c12766384f90a2864c824653a568693f12f44c4acb10ad2ac5995b09f89f0bfa7aa38950ae56c27d5310220cb38a529cb789f9562d659855a8615648c3f89b1bc27d2b12e4ecaf92f49c2644bc0d665aa24f4408ad0ad56cb110a1fc528ab0e25f85892728c26449c8709617e4f8ab13f2b4528bb0f651c919b21760a0a566098e256998d91662b493))
(br 134
(k 9 32 0xcb0bb0ac8a948c9584132c3c92115628652c908c72dcb38a1a721d4304932765cd4714744c51c2ecc72269b8b384a822665b32226ab92656c9398e17924c9f9411a649c37a6e1d4196bc97628e255690bb4ac909430b742426e498ab24e5bc9aa72998116999391a2564c1a4e28e4c895a7e4dcb18531062acbf1670b70f65f95114349cc895b12e16e908612268d88d8c116e44caf03f85989395626d1b2fc698bb12e1c42d64d812d3700f5132cc358812fc1ad4326a0d444c8b14b1cc3f9321320ee9b84ba4e204a396a0a65584c91a132548908d489caf29394e12e2b23c93e165644ca95b2ce2343883b9331a654cad94b2ca48527534b707913346c9304dcb532e55cbd9472be5ac2c8af8ca9b91b26a5c4c893109b50ca894e4ccb729644c4f8d10fa20d230b728634c8d8f62365792b3642a44fc5951b2c219c99865a564ec5649c854a8e1fc116658c62042646f49c46cd92fc1ec43a4617e598bb12b2bc558c11265885f850d2731e0bf15129d2727217e8d9710a717e3f84111b22c299b22a6b08b0ab617e4d84c93e5048496e1845885fa5634c21c9199617e5bd131562bc498bb28c2bc328c104998227c504652d62a49386f14e09313e594aa93728cd113518249d850ab9264dc468771b229c9396b1522d4990af212a1824c611b21d4850b18a8a865789c93e2868996b24e3da8e2a2304c7060a8695828c4ac28c870a31c49f95e31d431512a4b597948c2c448cc134c0599464f8b10f62ecb997712a14c6384995e9c92e0a328628693a725f868825c7b13e519330715e42fc75139214918a39262a495877176304a090913734c63a762d621227d2b12331c2646b12b2ec4cc972264e424c1cca704fa6a3f843a4e1a4849331a65dca19132466889192b2c49d89d9473122144b96932a28c5397e6584f9130b21c45388516650c3489712a1026c8b108208a5f8c72ad1f)
(k 9 36 0x56415a438a195e5c4af9591229193b34e5ec398b50baa465d8ab8ea56cc683fa524f426cc14bc182639a6958a994e2ac19d17658c52a5e24c53a564f85693712642848d374cc2ed391662e60834bc10e95a8616725621cd491548c4c95e5683b92617922a568950f6214c793f2c621c5d87527c50cd105da8659859aae27e5589c84383fa729f8b52ae272638850de1ec21d2b15224c5994e0b89a2578b313e4e4559a62520d60d697abe28e0fe9192f276a1829cc70ab214a909792a21459943272698b53051f29a1a64ac26e12697a5612b48d153165e44ad4309e2862b49e86992327c5a93b47c23e978c623e5398e23e54891891a5e50c6b1231a6a59962ce4a51b03fa861dca697911a091a72b394302b8870ee29caf4ac6983ba6e28e598b18b355c27d6b04f9a2658ab47c4551b14354c4d865952518a38548d315e0cb47c578d34ac24c9925a15eb089b4bc32c850d11761fca30af4dca6859c16a51b221a450941132674b693e2bc9e9852e650d391560d632d530638932a62bd2f25a5ac27d391565352905492b1a20c757d3947cb696129a2144d8b32862aca39372a69991b11b29c9707f12f1961ccb68832e64ccb18b30cb34c3191b26e2d4aba565ac21d3f13627e5593b13e5f859d15296079564a18b32969989f9334f4b29512522fcb7))))))))),
(br 111
(br 131
(br 144
(k 9 25 0x32ca389f31a5c4aa89315506724e588ad22c1f5a51351142b56d0af24e1a4750952ac05a56858aaa1c4be8c0a6a2ad7502a96226c9717531c0d24a92726a114bb14f494162254679ad53c53c752da2b45592226a5c4635752aa1142a9251261bc5596d6541221554f19e27c3e8ab0d22a2b692934240826a96a9e5c850c9197619e56929156286d697d0a12524084ab2a5c42558508a122928b94244f4d09512525c42292529e24c9389297107a2e4938512b42b4690a11f4424a6b021272859512a1ec1c90a15e25c348611366043a853c858bb15e1ec488ea0ea1f877272134a11470de25a91a522723589509a8fa2523a87719e2547910b1765457713968423c4986f15e1ac4d8bb0ee5883c88112a33c5d877272b68a38cf2e44e4ab2d40f23a82544789128e1c49f95e25c5d4aa89a08b2bc730ab19ca183a89528e50cbb0bb4b425c558670fc54c4895a26c32a4892d15a6585697124cb107527c634b919d26aa883a8a8972694a699515e2543c83921559)
(br 158
(k 9 31 0x264ab28e06b4944cd2312a114265511651e43a9352b41c49394a2552327e5249c95924e4242996338661cd299118e0e2244792d225c48c9d0911a51f1514b42944b92528a2ac9aa520912943c86b364122918c211e8c84e94724a5142b44d883123254690825c42288f94a4d4254612ec26458c910ce1b2418309762463c85293e23e6584fa5a26c289552322e83c92358454451d1f13e11c9184285928a4b45d2ea154928a526a584b912712d2fe4ec4c96126a5bca527254cb58932aa51c2549a97928e554948990f231c57a462761745799614f29457ae20d64d449d0b2b449cb9056a525584a96721c58c9c94753414a8492e2765c4a49572c6264a09552865349f8974cc554a39350935a45c4ad05d97153d2312e116558b924e8f94214a4ec9386d12a2461162389d5b423c9b10e264b48b68de24c48c5926a15f2549a95b3325685da4a08a61cbf95b55c55c2a68f9165585595f60c57c1d4928deb189c87205d142294bb0da5ac2ec671564d44986f1ec24aac8a526a3c88f99511f2b4858a11362655513925c61c5e523077104b1856a4e2eea29831232540ce478772aa2c8991362e4910658ea2465d8451322e42c89528a8c8929592d257c48c592324a48f94f51cb1)
(br 88
(k 9 28 0x1272ac22d5f07546457d632ec22c6f16342c4ed8d12e176465231512b225c919571330f6d0a8e2b212ad8922176176acac22ca2544992328a2ce52ae21574ec25863116122a29272d22ac51cbb29e4b49aa4a1234b4b196727e584b884ba4a544a29470af24450aaa2762e49693f3122a6bc99916142c9389517115554ccc97b15f51c8588b24e4fc4aab228eb68a7a8608251c5cad217615516438947172929612d25954515915958c2e5711265fd190999765549f96d2e22454d09d14323e664bb125584a39af4d4464a39715457513b1735b447d2326a2c69283c9612ce4fd9d0712c2cc89394257c57c929232b6ab8d49221424d44992350c2da59c714b458459da928622ca98a12ae5b49f95125aaa89697d4a5390b19615549283b97b2ce22c9f95b2fa57cb19534e40aa9ca4e5c45789332a26c4b857aaa9a8ab95656ca69871234b449d8d0955c44e5632161574e496a4a2aa2b4670555b5590ad6642d49289ab2a9489d88b12e26c4a4ad16125293829a4a5291904093b2ac0f84b08f48c11c772be0aa654a11272942bc36a520ee928939252b44d97600888123c3ba4a54458c49559464938b8865a324d85a8b22e2528a69232545688ca86488968a114a5cb2227e4a42ad393025dcac8952da534c395f2860d612e39a3e5448c94714f64c5d89c850d395ec0c6559762764897f3262723991949c51c9f89b58d83)
(k 9 31 0x14111f0ea408a0891a125c42ed0d28e50c4d4870d90ee4f893284554ab1350508aa4e96a23e424a696d2aa51486aa21020e4ad14928221a8f9221232743aa322545c98d28a5544b4ab2a24a4872e223c4b89f15e14f4d4b52720ea4b5274e4139410ce5c45696321250c5049d9af1365c4aa87b2663789aa162fa9482797627ca10a999b47c4ea8e26ab581dc6585b13625c439090ea4a8ab0872161ec5d8612ca176559422c694a1a12c2eca50950ea12c528632642542bca5132204289410d627c8589d2526c8184952d60c43a85109527421c9915e10425a3212a554b099111f294285712a2144b69191e42b46dc0541ca6a23ea38812845c84d84295a2bd290ad5ac2ad1904e12c544a50a12be6c89393215a294791c4464a088caca574a895f2aa51449d390871e425922b382849394121a4a86b2461840ea5292215e4c9511361225a9191021225c8142529b219c6383b0c622c3589109527c4d95110a204284b51725d879174928134bb15a2141e8452a20ab2742748525404921cad1d4425550f24e4c687d12e1062daa895e5c42125343a92a1069287910a4884ec869455449292731a1364e8928ea2ac545412942b57907513a4349686b0a20c4aa89b10a104494811766c84d55113a244b909c94526a5f49683f2a226cc08b92be504a517559))))
(br 133
(br 149
(k 9 27 0x2dc6d0ad2549f8b514a0ee4f84eca512232c988a12aa2645c8b525c13a27d6758c196b3b062ea35859c950fe25c5b89d16a1425c90622c0f8eea6aae22ca193b10e23eb694512d4fc2844ed57059544bd92e19c1bc5117151c645270a5172e18aa8b72ce6ac9494d26a264bd9274c429561050a4ea08939229e849cad05094a25a568bd9962453d0ad22c5a88e0ad087274c6ace54459d4d1162ea5a8a5252be81dc2956b0970ee4fd8f1162f610c45b0e5553d1022b459d8332e58ca789896721a9386b16521c5ec9e88b51c2557d12d2d55f0432f622c399570fa29e568a10ce6445a87748c2dc4b8950632525a83995a5042849ea461022552d13f0754241e52d27c27c20ca122c30a5093d5ec1b4419962ae1724b92735628243a769084e81bc8b0fa0d43a8368ce5092509d5d425cd91322d44883788b1224a85c8be14225c4c8870ea12c488b512a48c770484951724b9630a6ac64a45ab0e26a918568562c64fd3b24e8f82d45292d12a4b83bac62b4b713132cb104186158c2c57b1720fe3583716710c1bd2134e2c6cb93f12119c2853d09763c2b8428bd845b229a96516a244a489927a63d2708748c5284097d1694d425ca503f18458c3703f49c6148b12148c952ac59cd590924251459d3f12a15caf84c94f2fe56cb09452be5052716324e57c96a920d24b54716329404e4592e09947cb08711624b44388b1dc524c396b28257c2b86728e5144b922262bd822d470ee58c4187f24e07f2644196e6c847c5904d1291a4ad14a14a3b9211232ac5a8438ab2c42ac459b221824487091294a28b132cbf)
(br 86
(k 9 29 0x13128541252938a52d66149f96f28654449d651412fc21c931962ce9d84c5274b453c989772124ed710d0a7a14aa1abe27a16350d672e2ab8989415641c49502848b49cb10d38b24ec1295d51c1a4b29571622d4509225540a1262a191668cc784b0ce5dc5fd4716e49c6c53d0a1a5a3f8ab8d22625a89a98e214488968bf122b285cd315ec1fccb0c709149d3f48c1d42284253d554989471724ec2ea9e9411226158d24e908678392ea644a09270aca5a988968e2262b885c9274ec65831a7a24c24e214632c64ec4f43b19655cc78a52446b49a87548424c458632fc09355c8b2c52509d92d51c11d4f0b149c558b898714a4d4288232521d4244a19831fc09c8f07e2ca378d3956246bb87322c1162456507f2944a4550751145c46d08755449cb55b409d3f08724e2ca5453f15c2fc5884787949c49b1e27eab8138a591e2d41e8488b62fa52c7f13b1ccb98a59272ac4193f162b38ac95527a24cb593528e9083288314a214b71230711634c54b1272841e53d1231cc1ac438b61312a22e54b19e4ecb393d16e238a5a426389e8b125a10e2b848a4227a849272551f)
(br 163
(k 8 28 0x16e1325a83384aa9a484ab9351c15c57710d574928bf94525a25c4a893a424d4b11270a147d69067091135174b112a9e85c5770915349689534e1c419ca11064e86e49118e5345aa8612227e58abe15f574a505893d16a489434ec254c52724a4248693533248c279a72be55cb09432ba5046746b058a4616230ae25a45c4a588f0b122c4194d24e9684590e23e2c5671711229084c97125409e244b128220c2b89514a1a4658930da21cbf1d458c5088334e294284990992145553b09912caf86925a5c89e8b91022444e96913529259c3a93b0f20ad4313225452896a1a4f88f814a5fa624f4435712445b87128251413249a461d42444989e296ab9251b22042d479042972364871712542943a96713d504a109389712a2e49127a5885fd2527a4f8a69572924ecb4941544494b49412a29a89292711f2e4428a126a1d44a90916e1424f94148459)
(k 9 29 0xab0b11870b14c4b294909d4949e94127624c872524b57116a24a06b172292968a152c15c790ab2542d5210474ec9f31a2c49e91f55c4841455c4a59223ba7e16a204b09492d2574ad95f2ae5049e94330a4b4b294526a4345fd2959c1752824b44993d30a9092324a2ac94ae25dc671512d4989250f2255591b22c44e8610ea122379650aba3eb594108724cb4858a7a2429695f21a4a4970b52be4d4869251262146c88113263850c791674f49194a27a5c49190d2b2534285312dc93823e4a53f14a1fd672f622c239a731e5bc47c439292f663cd388b0ce3a94f24a23e21cbd9a731e5045892555caf9770910912745a84892a16a3a87711609121ca131e10e3c84589626216a508ba13519e63c6c8851564193211f4c4b10770fe2fcbb83f93222c558270fa2c4a549c1254a54b27c5b49f8a531c2449889ea3e59c9692918e4d53b02654b12a0e4ac89f2824f45049e9422e45287f20c9288713a2c4b709f172494638b50f22944a8b117e47cbba86b182a89321a5049a9250ac931244b289528255c9296a2424d85ca5a09955d230b121c6384389e9325b8589b213d282514989062f290887286434484b50b7132338b128426424d8f4ec1fc43957157514b193b2624b49a843ace19cab05649e8a113291922af855cb50ab4b45652529257c4b4a10a143452c991214f448cd927c0ae5095b28222c6c84b95605f25cb114362c4388fa462548688f9572824c84c98e57c244338c712656491a7a0932ae48a4a24a4d85583ca424f49f1d555))))
(br 143
(br 154
(k 5 15 0x970aa958cf1325cc9185b1161065592a32c49c9488f2ec294711552a2ac8bf)
(k 9 29 0x752544284e8b3942256a5b021c45f4912ca29abc8a6aa225aa38286a3a5a29e99ae229a0e2a5a72149274a88939224e5590a148c58c43a52097184a504896a2dc6c92714a16aa392d2464a4bf08715109913a24c579222042744390a175652621065f8550912542ca578f248418f58c7524e4eca19652fa1762555916e2e43e92908a2e2a38932c429a4a8831760fa429a92464a460458ab2c284084b92a564258cb1335945c92924631c5b893106265951311662c44081dcaf28e1fc1dc9308120c4292228e31c8f09316c15ccb0b12ac2fc971472ae5a4408c19474ac24d7525a684bc95d2864ccaca421622acbb09d96304aa889d0721223489318d5242c445040aa290841a5a2769187925424ca484ad6b2fc29a98a8e4cca197701f49c5593b11e254990909221225f84325a274b92d5190a3a9629494843902928ad0850a1a5a24449d4d2724a84a9391e4b284297210a9889da522e29192505f0ee1fc284b70b72744b86c8852ca439470b72ec1a52509524c5acb89511516149c891aaa254b393b09351c9395a12548c4945590251c2a8a116561cb90429b22ec5d52c0aa9494915612a9d90d2ba4944ad3103c8e22852d09551ca501e47718e30e4b8692ce9d87f0a50ba9884cb660f2678ab0c71ac4ec4990e1325b8aa8bb5349c850969172494558874a4272a187116524c2895512a495474f451d2b1e43488f122134358cb1b222c3685293a2e41a82b95621c20cb28912ea63cc194915151c65125104a69811251475c451055cba94ab895116b51cb393d2da574a494d2c69885514d5545449192a5f8508ad2865441755512a24c254aab222142ae569960bab89850e613b2960c4239422aca18cb0ea2ccb895153494a422e25e49e8510b89222149d19e534b284d2a20914949e89e92a53417549079114349a1614ba9811490ba1e44894d204604412aa31a5e52156509))
(k 9 23 0x4ca6213a504910c21c44a82583090e508a396a1475d52709515353ca390226219c968af0be24ca095515f1165f8ee0ab5153f12517949d9109112a2fc578d90ba0fc2ec5790e2dd590931422964c8ab295590ea0b24e88109327c1e49519621449c9916e1dc245310b72cc2c4a3a7e2761dd2b32a252a59432a20be9d9590772ec5657f3324a55713b5944c5950ce1325b84ed7f51c2bd272d45649e8450912c472d2b0ee4a4caa8a2ca132275452764fc939472e51904ecb921c3c8b52421dc3a8b314a284aa98e2b49c8a38ac94a32cba8411431b24a86718e0ca674872aa16624a4aca090213b564910a3a4a555310812dc338c72b4286a59551661ac610ee2764e450d7549c1224e8d91665d465a1a12223c988ba0ee0ae2ae3b8d61e45586716e31c5e44aa4e36e439312ca5081785f11e2de3b97f33e614af8510ce50c5d5272ca4a48698d0764c8a5895943254569254fc15e4384c95a294b793f0ce2fe4954716e49c3652d19614a604771792ca175552fc2445948525a2b49d89d0bf174508a52e451c9397d27e156aa89f92b654b892948509))))
(br 108
(br 131
(br 144
(br 98
(k 8 20 0x57b068e8790ce1d423a5b8ee0ce25c630f60a12bd3307522c1d4950b747c19c8d91e2724e84582e89532c8593e0af1652711b2044d819c9f0814748f89b13f55c9c89c91d32a19c8b08a14425c750952d657899a4628a0f68e89f2665b8504b746c2bc1dc9723a46c4a91e29a9396a08927ca984a8ea1dc3c8870f649c4d88f2f416e4b857a462c60d49f11e139515411416041128e90208912a4bada13e25c388aa8f2284a79435640af5143c9092364744d93d48c338960ee10a4f88e86125c4a85ba9a0665e88109722c3d88707709647ae62462545cd1f12e53c4d93f49cbb)
(k 9 32 0x4b89c88b071284972ec9b9230f24a84a94517c514250bb0d442c47196176338348951962286f0a286f12e9386919619c8e95d2aa5d4af097494494930378ea4d88e9270d24942096d1b424e578fa0ea2bc4a9011062a81c4938b7a360951c4bb19623c49caf2c487060d3925a4dcb18a292e48c8d8af2c49d08f0aa42c49c9d31c24e579120f220c13c8085f13a12e5785907d09b4744e9272525549c889155450a11b44085888349408aa29765b8655430c72dc6552527c28627c56c16e4fa8a5748e8722863a88711d13c20c6f23e14ca10509832dd2717b28654cca8cb24a49c07251ca987729a21c4b94249c65a8a22c252cc9361428f8531121a5af0c724e8585b86f1ec1ec952ae5448508909f1061bc3591f24a5d44790a42c26cb10bb2544dc37a361369385d95e5e83381765b88a49d450be13a3d9752aa1365e8cb11e12651cbd8b70f6174408a110e1cc5d88e8de1422c9a511e25c8509b18e4f96d08554432c9507919626cb115e538174378810ee4b84191d49c4fc9309722c26d1b09b2ec2145d92527260c8b8390ea174ab8550e625c3b93e03c9769391d28e0f24fc6106145cb889695524a144448da27e8d87714f24e1bc8f91b1cc24ec793f12c23c930479764d89d11740432a5d89727cb708524e11e8597a2264cc9396b2b612cab87509726c80aa604f2dc09e2c9265442e89711e27c4a90111619c5e8752bcb5))
(br 137
(k 8 22 0x1394749f98f4ec4e54715b4944cd590a7a72809531251dc13a999254f42d5092822765dd370c74a491846d25252af85088f21c9b09b92a578928439834e4bb93d2f62ecac89ba2e15ea989fa1248c23cb395510e9489c96b2a663cbf85da7e8e88dabe5b815e50a662669f91b27a23c4e4871331c42bcbd0872dc2955108f12c5044a49c8752848d95f071544bb0388a12bca094f48c1392bca79451166bcaf86f2845d95117a8e88d8b72522ec5e8a2494184929026285854101bcaf574a095133e2a6a79454e414aa797f4a4848d58a095e9289e8bb4fc60d1b49c16d0b)
(br 88
(k 9 29 0x25ca99370ea254b491f25c4595325245c4c896aae272919370faa184b49754450c174bb11c13c7315324a26d33145021c4da9e2793f1324b84d9769382664aa3e56c4c87d0d632c50c8b05f26c13c670962946301d47125c2b248c9e9369384b0d61cc2389319620c6f15f27226c5505c53f25d0b0ab93f514999270bb2164cc9385526e45c918a10d61f439858c7147c4c92a09cad8ee0550fa2454f07324e378631320f23882794212748d4314747c50c2f9764dd1b15f07b0912ec13a4e09d9432ee1749982b49cb897d2aa5acb986f1cc630388634ec999472d61bc9704b0ea24a339361510f24fcc7a4e294378972d624c8f8ee2d257d1709b09b11c2547124a30e2a86f1064584b841a662b293aa603e136379270552ea24c528e614a12d8306720c1bd9b2868d84fc554974b49391f1251454b4499172b249c732528591e1232ec31e5dc508951225d9370d621c2f52325206321c0e43f2ee9d8389670d63788d94a93841ad61454ed5309551c25c3b09522c474991965788d84195e1b44090b1361ec26c8592e12e2d4430654cc0450e4835540392bc27a3a50c4089b26642d470af1dc1ec58c578431068d89c8d642c25d3316407a56c65a3a1789d08f0118f21832d4528c20d620455284b68710a50e258c3d8550d61cc3b84f19425c104651b49181c48310223c9b14310d11e554939364397615e0665d9370b224ca98990af20c4b2dc4fc1e43789726c658992be2944a88f0e623a5b84b8be2bca7)
(br 158
(k 9 24 0x2669c933244ab94d18a1594e4c4862ac6b8896af654c1c463a8a0e2b0862ada18e9b93f2ae9992d26e57c4cd9129e2729193f14f54cb68628c217a4895b45c2444e8af16e56c8f98929e1445292d1611e52512d20453491aa229ea085b92d10e23c48d430b725cb69572c62bd010c718a55c12a9696d2ae5d94522e9d858cb695335256c52a726c4a089b276534929611029483145445b8c5246b88911746589b17a1ad1d05d099ad25d95505d5d427c99133176a086111f20c2dc8108526c5fc6ac9da5255cb1ac216e16e5daa22c247d5d08ba66b782c62fa429425bcaab225d4a68990c25142948118e8e8a38b723a9b8b48a6aaa504378af26e26c911432529685849d14a2652542412e50850a9e132578632a22be53c20caf252b3862a665e45ed431011064748f0af1aca083388714e2845e9b109b264638852f253492837ac650c62a760af56d3f23e07112212caf16e53ca189b14e15b1dc8f08f31c584a894d2869f848a4611e2f4872ed27)
(k 9 33 0x9f91b0caa1a8f88da126292313a21c5388d93611e47c4fa5a28680850ca121226c459512361942d86f13a3888d81da72212919492024b4af12708f4e4a3838a3623eb789320245c12e5d8a550c23c9390128650450d3f0deaf9230afa4e29465a5a2725149691723e4f83b89695e49c8d89fabe24e91aa20c228a8491b5542445d93618a1c44a88112651c8f8cb0a112a18c68881126308388bb1dc2bc8f0f6214af82d95f24624c6882a9061428e84e5272744b8bb2dc2544193224e46cb195727656c4489112a264afa8626c254378910f6264428932f448c4195f1022149d94309e25c3397b27c87099886a7247456d272bc53c7b2be5aca188f12726c63aa6b38938970a113a1d48712209123ca521a4fc4f86b09d22c338c724a8585b94a1c442a4e5dcb596d2aa53c24e50a6e55ca395307548c9d8512a214a3449113a4942949da3e12223cbd0bd50c495330a542c2eca898a0ce9424ccb73124749d97b30a644b695317a244a18c51a28b893ac212725a508d111e1c4b096d2aa2745b88ea865141dd230a213e5a4a98830ce23c4887531a5b48e89d45c475510d15c40a25d9270ce23c4e93b0ea494c54248082f53924e56c47cb4a7624ea1850a2e4cc27d5f14a59431555139514545410388a895e93a5a10a9b8a8a0224e17a4f95114a24c4187b11645caf94348c0ea938452d63149d14e12e4d847a164a83e8cb2be24c32cc512242407638a7623c344670cb55c3d8810c522c1c49f10a50c27c389270c52545b9432ec2442bc8f09e1f4ba87911616c3d89310a57ca197a42c4e4938a125a4d8338d112a27c4593a1762bca721d59)))))
(br 101
(br 139
(k 8 27 0x147147294bf8ab2561c50b27221c5f8b10e629c9982948f937256398a72be11e4c89310e44c4854f0992fc9f84286519c4f84293f44c655212a6106969452565648096a21c4046527a27c528998a51e4214529a213e20c990a525623a4c8b52de8492e2424b44f8a549408f2d4b784f30216d1b2c4b7040810c5d1025b87b1321d43b8409564249582e93e0ee44ca510927253c9525c3584fc972423c83390e62824c4796e2949f8771011e4859470f621c2d89518a2ac4f8aa2be4fc63096a16488254a50c25a43b93d2461ac20d212b61543192d23621c588ab91b2fc8b)
(k 9 33 0x1232160ce42c091a124c8ab52c4a90b1fcab88492e5743997e21245890a9e4e49e84e45b97e1bc3d8b114a2ac224af14226c52c7905792a26d210af23a43852aba16c2548b14b4242783f90a12ab788e91e2a22649a89518a26c859092765bc5595f25d130b384f10e1cd1b1d45445892212b2ce54c218a513624c2bd4b03387a9f88b09b0ac4889744cbd85ba1a58c429432aea385b84ec338af2964e4848710c6474558912fd3f4b41fc508ab14a4349c8af27c10b2d47f2361cc3888518a2848686285d16a3443e90b2b248489827d43041484868bf2262269c92e16a9691b2dc48827c9e96e4e4a511b17e1546892d12a2448709e8d125cab08712e458418b721a5888989d82c87d26a246b78b8a9689a7223626e89abe12e9f862a1227eb1825d0d4ac18c4e4c54741064741f5445449aa5a2da2d21848e8b24b414483256264b707f24424ab493b2c613c389352724f83153f25621cab92528e4e4b18b126a0fe48a7a27e2dc4b03fa96534488c52de55c55d2b21a51cb193554c112534b194712e5b89f1629095e8f889971424b19972ee504ac8af94a4843a93b122284c389515622c25cac937282494a693923a6291b26a15458855caf2d663c2589144d1f0ee19c23e5ba4623a4fc3a8910ce22d4311b26c2dd4f07751d3311d27253901))
(br 91
(br 139
(br 141
(k 7 20 0x9f9621065a88903527493843ace3142755f1310964c8988da938399621644981a82ca4e4e85a8c20ee4183705624c2189d25612c9931428a4e8368b12d49288094e0fe62a720b224cb32fc2d458812c265011cc9d24a3144194723c2748509317e4ac538c50c21dc2fc7f2461e490833a8e1628e82aa023444f09ba3a4344792305e21c1e44f2be27216c3d96325620caf90a508a798e05520c5397614223ca5)
(k 9 30 0x17e6644847f0a71422650107b275270bf4e44e5750972b641816a418f696810e2da4e274898b128e28444c970974e46714d4242743c84e8be5049084b0ce44caba6647c4f8938aba6648c9b94d29e0be9c84f8aa09c9090ac970b14cccd9872464dc9d01e4972661591f0aa24e849872461b849c55d0925c3b12713a2d49c84b9624749994d4b40f65fa2627249c4b03da9e3145387707b57c5f8731334244254107312c9189e18a26240424a5349e93aa0883098abe3c84e8aa938672ea13a2952d0bf61c919371fd2b0b192e0b18565349290128a4ccc394125d2b09621c2d85298e25aadb1615d1fd3f0c08fe5f9752120ceab9450bf4e43d92d10a5bc239af2462be2f89f26e958a108617e404899212de17c8e84716227c5089e24c4785b3164fc638d606714a3f93f2e65c4a185a49386729e4b91311eab84bb5629e2199311f1cc9b84b93e12e2d84849f31c5150142c2265a8850f257cb493d1a205d50c9682f29a2245a89f84b89e9089f88a11e21423d3f12714c8107b10411eaf8d621a318909332564b491a722721331753f13953c0f90944c31458d3913f2d51f28416a16a4b85b0355a49c9421c41cc8309747c9196225a4e43185b1622044b83c8b150ca504192d25c14c8f0d61cc204d10ee226449b30a52c623c908d24ac49d5b2469289f9210f22d4b48550b64f4104830ee1ac918528650a21c48511e19c968d11fc57c4187f11e538589090fe4383c83ba421c4298690fe2124843496331423c4705d344485250d62244f4a527cbb))
(br 143
(k 9 29 0x898af1624ccaa92d0d25d4509632e24f4a09312d6484958b143443895a5223cbb92328e306b585b262226b688997616a3283fa6a22662844c9d1a452d414e41068984b97658c598d10972c52516f24e176898f612154caf98b2aa4e4b585791e31c4e93f142ab8b887f0d22144349d05f93a95a360a892e4a48309664c4794b2aa50c2194710e16c928c72368582fc3e9712624ac42c6913f43499889a72418af2646748988718e1fc434af0aa284ba8792c609954491927266674b18af28e9c92d47452caf8af2c62649593f094a262643194b0fe4ad1b0635641ed1d2de4b4a194a0b5125434628a529ea591d0f22644b8bf27a4cc9f15509714a4297513f15d20c4386b2641fc4312112e998899a22569685b0a531c5785e49b90b55c9385d2d444c5f8d12de4845988711e8d84c94211225c4188f1a24a45097613228450cbf4341cca58c70b625c858c50721ec528bb0974844c4710813452501ad2b204b58bb18a59cd09910724f43d840aa20f2508871a28e8282419312644b87b1761540ee5a8bf27c5987114221c68a9a17e2d4428a514244c8d88727509)
(br 147
(k 9 34 0xbf0a3a8a4c977109224428cfa46344479352722ec5789b46c5089185aa024aca0ace16f21c6310d4a4528969230c1a8aa39432a64a44b8532c45146b10d5649e8b393f29e25c28e2bd1b282404992fe14151c9e96169c3587b14726cac80ad8313246c51cbf15e1ac2652b11b4dd390a39324dcbdaae136a994b0bba565fcac91b3065059507b1369185789b0fe5d84ccb395127a4c45087b2f65041451b4ac4388f13623618a92961161564bb0ab8964c8a293d13656cc490d26a2d457a02af8a386297631c2c4af0fe2fcb08429326345a8a526e94a2613944c2586b1832ec8089ca6a176588b513629e948a0a56226ca9434842daa3afa5cc969232ee504b092126e52da72265fc4d843b2a60c1f92b1a2284528850e64a4ab84952b1fc6385910123c3793f42c4344195911e57c9994314910b2fc53a5617e9c94b0871fc4e48512b4842c4af0b12ec16a8d97f42446cc70731ac9ea9a24a17e0592fc4d2960dc605310f20fe8d89b2ce55c688a525231d0b26e2ae808b3a7e50ca995f1764e49e8af58c57c595432022ce9a95333a5fcac8b3a7253446d4724a2364049c8632a61ecad87316223c4b97e1ac1fd3d2424a51d)
(k 9 33 0x594495414e430a261329a97931e4b45e490aaa4744e56b08627226d53139256564bc9552de5744292d57c44caf11d2564e41f92115e2144da464a429686a9a24a46c91929162278a593d16c44d3312b42cb188690927cb490123a29e94890a7e57ca4842a1a16c9894324a2943d89d25a48c8495d2de2d28589f1295fc50d5327a6388da9a09f8830de63a2657cb79630f650c628b52ae4cc4f8af11b48c58a724ad47084943272474474631364cd3f25c3980fa5794f2de5351b065594264b526a29428e5849694324a2d5c10bf5a4258a713a2950906f26c358a2a7e2be1fc852ba23a5354b2b2202998b10a797715e4fc3f88eabe2725a4b2a828d86b09cae2a58a592955c28230a023069a95d44c1411aca59574e41fd2516757c2d8a710e26cc194329a4b57f145296474a389910e31cab95f25c1dc55d2b05090e80a1617e4b4949390c752c9092b27c4e4a59332c651ca792d29a4945f8970964ad5315727e5ac849472c631c3985b1364d49691d2b627c9294d050a2680a7a9b88d8285470ca1fc92a26404bb))))
(br 141
(br 66
(k 6 19 0x474bd92924a57ca192309e216a394d0e2174166a38832464fc5ea1a31429c44cbb1a247c6289d14a93859a42424274b389110617c5290b1668b8b512125616495)
(br 93
(k 5 18 0x5794d0c6544a188fa421fc484bd10e10e4d8d11272c48092322e11e5385791f2545a8a5)
(br 76
(k 8 24 0x1844ac628578fe20c22611c5b1291fc57c710af55c4583b96227442cb314715e86a960c24397e07e8088984d438a262cc2448717a4054b106638628b116a338a710b18e17e3f87118a8b83f96a1225993f07f48caa96b10e27e5397e19c5794b0b2a8660c508a71a25ac5294d2aa52d372a216a89857a3e2c40ce538c614e9a8a89430634d4c70b326d390950afa262c4b484884e12a44d4b26e0674dd7d09648c51c8ea0212a5395e28a8b8811d44883d8ce23c588a71060b6258338861024747f10914151caf1471c41a5231232544e4919475140ce5ec948810961ec4726216a6287f44c51c89a6a1472bc5987b10d48c6293510244d5f0928b551caf93726251491a1623a2725a85aa8a8097e101276579352164248b94a09ba260e24395e1945988093614a5e87b10629cc749c0f214a808671622448b88110623d270be5d44251f18a42c73)
(k 9 36 0xb0a8e0bc59a9659c9494d23a9387311304aa4e21cbd9490f22ccb38c551c1b2d625a52d3509624c538430f622c03d7530e12a3791e02b8a723c3b91313a1145987118c2a9870de21c499232c414b49c51126254c1975424a185b22e42c4d82f44b4952625543792b1062449face24e4048e95e1c43b8fe0c547c9a85b0de48d2108092b23e4343092a554a393523a0965788327e080a2e10caa93523e22e4182051723ca392a55c24c372964fc15caf2d42bcb113908f1fc6291615e15438909256404409171060752bc951dc2bc4993a0fe2bc87009d472be0943285b0e61d41ba4e55c1fc870af15c91917286204498b12442bc274808770af2d4488bd06e4ad2707610c2d8730de15e4598f2462048b83d9262388f96742c1e4a72fc2f424e4ec6f31e2bcab85a8bd10242c42cb10c250c598252e24a5470af15c4583f2fc399770af21c1eca70b648c4989b22e33812151cbf9712754b0da22c4d8450ca2041285d0c226a49cc094a11e4489092724657d390af2842bc6722e1044388988724226cbd14e63937))))
(br 83
(k 6 15 0x638f658d3b2b64c8bf49c1ed2d043a4e5584fcd12ec4a93345c0f248cac8fe2ec5792d26695842a425449a909)
(br 146
(k 9 30 0x6393f1765ec6291d21a53ca2852a4e4e42ac25cbb2d249c3589314a1543c85d98e1764584848b4fc1fd5b13f4ec49d0b45c42c63aaa10927ca395b28a4e493a960b525c31c4ea4e8989b1131390d61e4aa98f28e27cb5a7e52c40852d090c750c868d12823168ba3e12e9d8aba162269a89b0bd97e1ac398b18fe899732ba56ca296933e57c398a515655cc187f42c4d88ba7a23e0fd4b0970ce848a588b8fe8e88589b0fe43a4e12e2ac8589b0e611749d452c499093a7615b27293a265ac44c7f12631caf25a56ca598e484a78bd14744c9f88b16a2c44845f92e12634851d1f2bc29a4b48493d252a3a8a17e558968b118a4fc498ab2122bc9a87343450c5f9352b2514a788fa423f8858ab0af424590d394d17a56cc18b52d62144b93f2524f49d94315ea38ce1530bf4fc9d8970be24c4d493a8e31d1313f5ec5995f12750c96a7218e5ac52d093164ecbd95b18a51498a3a01d4b149c9a8c544c848259564ec408852862d4bb0c7055a3ea583ba1a2fc3393e139514628790ce4fc0e25897612c484be92d22c25c693661262947f052a72162408830965595b12117b10224c5295b50c9f1272765cc8988b47456c49d2d1622aca29832425d4459950971dcb49ab0fe1cd0b45c176939211472cc9b23c212579352420aca18852ae2c48995b28a51c56c5d98e19c5647b1369982444c50b1a20e4a293f17a4f84ca3a484a98af24e504968b12720b14fd174dc1e4664bf09758c4597527e5544dd0911727ca58bb26624e5792d2429585f94b15e4f4439472161cc8b84c916226638bb1624cc9a89b0f64b523)
(k 7 20 0x2765f84895e2769387b47c9992b18a55c6389314a4f49b8ab0fe9385f29622c14c9da3e13a31c4191d16a5553f2560ce2fe298bb8fe48c4987d2aa21cbf1355ac9387126a4ccaa9535fc9594b2d622da506728e47c4713f23e49c8f055a4e4ac9faae24e22c388ab2d69b89386108b55c5e98a26a3da260bd92e3894714a4ec5ec3393b3149982eabe27e9386b09648c22c9e9232662549f11331c24e25cb51fc2952b093a4655a2e2464fc9b)))))))
(br 99
(br 132
(br 131
(k 9 26 0x14a0a549c4b26e26456d652aa136c39690569222e4ad91d194174938da51414a2e86d0ea49c488811725a4328c24941741d55b282204b292924a23a49cb930e2bcb4ac2126504408a51325b8a293a13728427c4d87b07122426ca7102528508a511448caf0a50e25683189b6042942853d2dc49cd10912c22244f9370e247c528b4a8627a5b91b1545842955907b26c5b8a192d2c64cc9191b6bc3456d59c2944c9750e2514308ca24e4f49d89915956d2516a3c82bc8f9272824dd3d2ca2d4aaaa22aa13627a5687b0e2344751724945a8821361429395527625aa186116e09b4dca1827c9b474b38cf15e27a9385b8715d47921a2762769ea3e27a5cc4190d13d47cb39510af49c565752a63586455b09e2ec4197d3421ec5b8ad10247c5c9414a48d8b560c4f4515290bb2241a427cb508a568a70a124c248610b5244184b90e20c64fc2849b3565cc8f8771262d47511f5442dcaf2ae27a23e33c9b9730de48c5796a938a282796e49c9d19d4952105a84496e15a31a42194688688e22a2528610da26571049ca54e49b86927a63c23c27976154c093b09b2d44dc9f15d544b88d7857aa2a285ec48a76aa8a285796a2948b96e16e9285049b1942945b89f13b4fc9309d16ab68ad8712e22b55744c4b8a11c44e83d9760e29f8890ce2e25c8388b917c23c9b047a72a289cb1a2f62a97f05f58c9282e51f49c2ec8312747449c3888f0da19c4d8a7106a88b489b24a5b433aaa15529c6f04851f1329396a0ea2ec3c98127225c4e8992aa5145384794a2d439838aa24f8a685291216a4c81e49f2722044183508a1848e94216a20c8e8da16a928aa8a50f21148f0a123e4b42ec8f13616c3d93a0da1ccb92dcdb)
(br 91
(k 9 28 0x1391124f41b62281fc4519c4d83cac24c4a08712748d8770fe524bb0daa28b90a112e41892a3a42c9384ea3e13a4f82e8452b40da929a206d2b45c90210b24a44c9691f0fe228bb0af24a4752113e2045682a09f2b57504f48322e2ec4f9312722c20d43d2e24a545102544a08491a2aa82bec1aea4742284b29a57420cbb15729ab09691660f209e3486897644c338258da568508a21432849b95d21a544a092926644c3094d1a247459a8a0bb2baaa8ad1a22e51b24e18312620c2851b0622e9290f621c2c91d092344970419422ec2892921a544688e24941e4448fe28a1125093a1831b4ba86124e48c0b88907a5342845d08313edb8310b24745d8b32361fc8115421625ca89311b628a41aae58cb389b30603449441a721b64f91d2824c825c4cc9193e6d8508972ec9b84b9362e205c87e2ec55d392468f92928aaf82d11f4fc4a54721ab582244d97655d6108fa2e8e88f93724e1ec9e881252928c183b22e898bf91742c47c1dcbb27e55c8b8af46c4e43885b1361a44087f0f24c81fd3d1022241fc2256b1765443d8f22bc8d95a52827cbb21625c9c85110b15a2083b09e15a4e49885686a49d2d0961263d84d0b65245787712126c134898ba2264cca19171064844b8998d9a3e5d81bc909764b48e93749c1e5230bb0bb1e44f14357c20c5b2ae2428594215a4c847d3917625c8b94911e57d1b0512424b447c41899102134a189caae5084f0f60fe4e84b13f19c2251d11f27c49c9713f26c27d0b36cb5)
(br 86
(k 8 30 0x14256423e9c95b26654c528910de204c78fe534c89412c25cc4954914256d3d28e2729fabe4ec2769e87f2ae574284998134508a53062744c88b4f4a988e27a409471590ccb98458b60f29d83f90e8f8c09572929b86f50c0aa9e94d09a2d5510af93d11f26260ca9a7250cb997655cbd93b26e29aad86f49c32623eaa9711cc9893b25a23e0e63582b2c249c98aba29ac096f12d08707324e3f9472e256d592c21665c435a764c52516a8581d527276176a890b2c250c5aace15950c939311272945a92512512c5ca4631648c939670a5544af15546c5cc11c7324e1742ea8f83ca7a2d8205752aa9884093d0ea418399552b69b85a8962164dd2513f1bc2ec67a360a150c969532a29189395e9082949d8b54e44dd3d09b09b49d4d06919429a9392327a5ccb58aa2ea4ed571572363f88d93947c47c5d93b49429a9392342d13)
(k 9 33 0xa52fa43455c4da62554294aaa468986da6657ca4852823cdb44c9195515521a27c5d0f2284b18b347c7042757f50ca291d093a1613a57c4089f132294498af1b61763f85b47c23c25ca51764847704c94a484b189f1763884ec6da3e4183b9a2286614b796112624449d0b12e5c89394e2be25c9993f17629c4185b26c216ab8aea8e27ca293b2664744d84da7223e5c8bb03f91e9fa4628642c674942721224491d1068f93b12e2ec5984846d86923c7914e24a4d892a9a1061286f19e1042e86b1a22e47b04d93a28426cb90f64388fa7229cab98110251c1fc8b0612e45a82d54725c37a860a225848aa20b54e4830b514a8985a8a19722080854313c1c43f8f22be5243c8972462cc988a6a7e1b6b39572b623c9d94349c27ea18ce2862a8a3ac6474284bb1250cf1944e9390721543a8bb15e4383b810261428abe21d1f08b16c489571064749186f12e29c49c25d4351cdb27619c498cf1ec23e27ea39b614736c9292249cb1a160cf44c9b0a1a7e16a8f88f9552aea890b15e90a3615e136898b50e614a93893a3e42ca192d0d6494ac9214dc2946891f0f658c90844c992b620c4d8a12aa4b4a2a7224a5989ca6e29c47cbb1729e85cc8d84d96a5245986b10e2ed3911355c4e53b2be4b48f85521656517))))
(br 141
(br 109
(br 90
(k 8 27 0x3791244c1788113a5b8418a12642dc7d11f0fc9b893afe24e4585b818c851163b95e0af2263182f07e274ab85f14c142579872762e92d0b70dea18488f624c26447c8911f44c7f06307d2dc5d8752764d53f0bb26a50c9b8ce12547c2987d242174ab8af25a19c3c9292761d4498911540ee4c88126224e3f93f09750c9087d25a19c244af0974dc47c7b04512252a320a51228c9721552dc2f86f13a25c4588fa6a5fc9f89305296e8c82a9221d414237a3a19d0708b0af26a3792d2861ec41d872e217cad03f24e2e22b4a1957316184c399b2fe8f89716e51d0b)
(k 9 29 0x2be4297647c1797b0be1f447c7710e1392843891d2464943c9370d21bcaf08e24cb68428f61220912947123c1c5210af10a9c9212843d85f04b1f49f8671061120ba5d8af0d225ca09310f61f48f24a1944e46d0e22042951f04089710a5088709a20c8f86715e9696e16e20e2dc9392529247c37887262434bb0ce24c3d8af4d42949a85b0ee24c578850ce5384089f88f14a49cb194247cbf86742c53c4d56928622c8999510e52c4d452a7229c488890810a11a4a08af2ba58498a4e1271457f12723e298488a540407a9694b28e67c4298f2c62249f97f42cad0568a124e142a2893112434a69250a11c53910a42c9a93210a1452145788114e23c4c8479222b4a508f1321bd0b07b2e21c4438830fa1384296e10a36842a4215a9aaa210642c24ca70851c409a4395a1ec8985094a1065b8992e4244869392021b4969211fc2d21849a91e296578bf8f629c4d4ad0af58c98886a8a2265b889b2a55c27257a6e0b6d589a97210a37812ea184096e9685312d514b092521a20c5253924214f57c4189347c44d831355444d57f41c2b40b448925674348272621f4b192d08f95a58c5386f1162944b95107e15a34a0e0de13257a8a0de5da4e26a0a22449d9471061f4c3a2652c9195f24e50d3f13907547c7f03a8de47c338a509e5fc4b9630fe8585788f20e42c2952d0a5154498711232163a87f4049d07103d94a23c9111f20c338af12d404928b726a48519))
(br 137
(br 90
(k 8 22 0x91534535512d6184bc8b91025144e5350b74842ed8f1654044d4c7a3a202ab84c8a0a4e2ee9a9212a25145ea8e15a9d81f95b09723c5347f1724d81840c8b70e44d4a78462da60d51139474484bb183214488650992f44dc4a4b755c13a5093628a61d3b1e40b720ca5a7e41c55d2712e29aa789384c96e5789399e24223a98a6a1472bc9f94b1774a460d070af1a45346f12753c63ccf28412eb381d8932962845ca8e5445d85b60c9a9212aa5444994b29e28e5b93366cc787f19e2b51f0630af14b47c4b96e1bc3f90710763d6b18f0cf27e53d772f42caa5849a7e25c9b04d91e18c9f94f23e9d86609315e2e4489322b40c65794f27e484498cf28418c7d07d1d42dc5514716e2b45da4e24e808c193624aab84c97a3929d88215e11e08324415d2448323c4c95e16e23c4c9260851f46f129405470fe1326789f9764c519)
(k 9 36 0xa3847937214ad96d2f25043a8cf24a2645295e4043f95513617f29e4fd51262b8852aee488a29762b428ea8a3a10a5088e8a39425b8a3a521652c2428a3aa24a4b69315ac31ea79272ba2248097728e33a9485d145434329410bd2948c8751842ea508752aa4a4689811752e4929910822b5690a51222b420c4897a16e8e9311e436e14518159d474649123a5542e49b2ba2ec5094f15a9d815ea290a4a44b84093224c5b85b9421763f96d1b49a8988cd8cd95e939872b6554a5893a9e24a2947f07724c41c9396e093595690911a24c4244a126c2156b1811322845b86514a3082149b4ec244938971266793509b13f30e528ad11e15a6787f3020fa4382953f2dc60d3712228e938c09a2276a78b395123a5e8f29c81745c8a52e24a4bd87f29e59c9b8a15149895520216e5d8ad2d2ab868cc1883127574aa98b26653c2b45bad64d43363c8b613129e4292552cc3a722d655492a8263c12238a768f852cb2a32434928ad26a056a6aa39710e24042b5511360fe5c8a513f2dc23c4f29e41d5d0928a516ea39011e42dc97041a32428bb833a7626aa3843b0a404bb083102294929370ea2b41a4b747c2ec5a4a08a2a7656ca5a6a0a6a887f1692dc2145fd352d22dc4587f2628f81a8b721c26ccf1229c8c795b3062043f97b2ce4fca59370ad33c52850a6a2cabb85954730659c8c8c0a024959b08f14d2bca7aae09760ca698f16e4dc9f96711652c3f9572622ed1f49c9d0a885ca324e82249d55c2e91f272624b69012aa4745148c89b2f414f514ba95e28ac49391222ec5c85b91e33c8f91d17a4eca105b9420c22749c95e1068fa6a08b2bc5c8ea0ce2a2c28c2aaa224b689a8ea6c4929012b521))
(br 144
(k 9 31 0x4d8678578b51dcae87b0b55a4c083e9720af4ed3751c5e4929762a23f85c96e1474645e8b912e26c3d8bb58c3a8a12722b4aa94f03890a2464d8918bd30656c7f2fa2dc1741591e252a693323211725d2525a1bca59671174dc246ba94d2a24cc569392529fa8627e33c5e93b0fe8e8a197523a56c475371554b4c69292a22bc2c6a19292e24e457a8ab685b81e49d23d350a199e22e9f9792ee2f2a797d0de5ac9195115e4d5310bb14d2d4ba8b313b2445e94147c5982709622ca093512627421c3908e8f91907e13cb682b0be1c4bb87f0ce10a8b9230de514514a1a7e13b47ca194d28a4d43793f10e988ba85d23c2b4b742c2d416eaa8b553c3b83c99e28ea58a28e22ec9c8a39392b445c7f181232578a293922e1c43a92d4dc0ba5a89693a3d85a86126e1ecbd4044a49b84f12e53450c5054529aa793f1812c62e8318b72ec2153908229e55c604750ee674d28af2a25b45aaaa49466d3518306150c3d8bb12e204498912da544a78b51728e85054517648c3799711e6243c95709b99e3a8ad16a4945151913f42c5797a02788f53cbb2ba33c5146f0bb69409ea786f25c6059f26e4d4624ad9233025b49a9374742a24295e968c9885ac624a5d8792724d4c192947d07)
(k 9 27 0x1221d4949630aa2bc9c8a117a24e5686050d2b64c42468587b244435432524dc51d190b92ec851514741d45b8a10aa2745454740424c2746f0809421b49c96e2cc2e91d2521fc464bd1472e42450b51451c4dd0112d47c2ed0d5541fc578a12622a28f8bca1a9a823c912162cc3f89b1721c41d45d0a10ba12233ca48712624a4d08bb23a5c89d2149a85d96e08f9021743f929286524988b726a9695a1372845e89a93a30823c508bd17217d4715a5552309917613a568752244890a434449350ba1a4ab93707e1dc2d94512e2164c89316e2f4418af1b44d44d8bd4e42f54f05514527423c988af142154ad40414a488968a3a8a4d4a18d126216a9fa322623a89895a1252ca5a54729259c9494309d2ec9889193b07e2bcbf96a4d52715f04895ea3ac617549cbe955098a4e5688ca8e4d4b5aa24749c94f0ad12926250c9685f29e24c2b4cf2d451561093a5a4e85a92215eaa8a3a7226247537043aea2b45502d86e328b28e23461fca54044c48c8b52fa51c9283491949c5ac92a5220c294bb29e4e51f11923e1664785da8a5544984c90628aab84f15e53c8e9392dc7952c83917))))
(br 144
(br 131
(br 87
(k 6 16 0x615346792722c65cb70720ad23c338712c6b685b88b2ae1d43586716c49c4f2a20aa498a70830d64e84590a464224bd08c92722c91)
(br 94
(k 8 23 0xa11364e45d2b21ac2d89e122318a78de11e3b8488d212223c791392de42c710b52ec0f43084d96a4488303a94253c1c58f19e47c9f90b2c69383c94e09e1e45d8711ec50c3885d89f26c1a86b0999222ec3d86b0b622c948790c25a845a4e47c4186f2140f20d4388891064f86114e51422858c4f86b0d24fc2d93707e5f42f9365aada0455144289f2e414311e3caea2e45389104b42c1385d09126c2295a16a4f44996327e47c80a3213e49c4890b1195645d8b90de5ad25)
(k 9 29 0x8160d354b48088baae20c2889aa525c42b54d1a4ca82b46925a448428324941a44295324e224410ad09695a1e48526a404ca8971362a85b83a9a52f2534b8ad255ca993d1125455516926a8e85d8830bb2146112d514494569370de25c4f97111d2149111f1f427c9310107522e514288471010964093e1063491d1692ec5a44795a4e45356f09a8f242d1f11f184448428930124749692e2d64d55304e86a5843a885216ca88f90b49c09a4f86910a45c36c80a324749115d1764cc3488f24625cb79365a84d90b11620c428458b62163789333c2ec20cad18d1544885107d1769285d08a15a3a848a8a24c710db12926c7704089d2024952d28a1043e856912184214910b249c3b885aae5388f84e9765c4a284296a13a4f90b09d13e488b712d0725384fa6a14e3b83a8568bb11c9b06d97127c6788314326c5b93524c2465d48516a8e97209d0e26d834863122214bb1830ea1dcad8db19e3c8ab9352824582526d95a24c2989728a0ba458aa15a5a827820d8f27e5cc8f0de1411bc5d8770ea6d89723e93823c632c655c2598912e1065d856442976388cf1412d56b06729c1142784bb0620ca089d094b0e5345553f2e20e41cc85083312b183ba4e6d89685aa824749a85aa9a2e61184f1ac4fca2a2e1764fc3586f1062d8a08db47cb70b18de4a429d3f03790a4f85b16f5ccb09770cf13eac8b919f2dc5bccf93d48c5544fa2633a8085ba3e1223892718124e33cad1452469aa16127106a784b87e244338a78d205527d8910213e3a90b027a8616eac8a1a8a42c8e8ada4e4fc8f14324642c9f87526e18350c4890a4cd2d14304b49ccf18309e23c1c8c1ab663c8e8c08ea33d3526ca1)))
(br 91
(k 9 26 0x4a41a453426d712726d82897652c2a937282a294227e28aab8a595e3c89c9011765ac9b9333029a84e5454a4142a69022ae284a09831b61551f05789e60cab971252504ad44c968ab84289747c5d53d2626dc53501342858b197526647c48d4724e53d4306313e24c3d8812b621c2e8790fa0852ec8302b26c6053908910517034a2e44ca698d2164f4675350692b4108569020692b5292a20aa42d4508315e2da89901102288a1a7210a20c808ad13d45c3e87b2a22284e4a6ada0aea19332a22269a889a3e42ca087b225550ad0ca93e1cd7316611c379371064f43d85b12e26c96855cad42c4987749425c26c8314745c9690b08713e1bc419292aa5697206126e49ca2b024d4919391724b51d12518f23e24c4382d136ba8b915e4d44b4450ba404214834640972242251947c9184f89745c2244ea1616c20c930891131124184f95a23c4290213345c9b23a0a245d010ee2522749b8632e227c1d96323a56c9184b0b660c49d012bc23c3796333624e9996f24636c4f97926e31249cb19471365549b86f40445c208db266a186d89726e5751f11323eb584fd4d4d49694b11f09f36d0b0b6a2e8e849d4d1b64e4af284b5)
(k 9 27 0x14351c27cbd10e1723a844a1617a2889689211eac84309617a2d449c27c8f51c8584fab212e218a724426c2449f22c51c8c95e1362bc4398d2c62245510b1370b929d1715e3384793d0752d4c68b312e26c488f21220f43c8b9216154710631725f42889117542c2d92d13619ca18aba66464438af2744644791f11652c47ca3a164e442d130a725c9b89d15e49849d1314e2d48c9372826d82748f14e2e42992d286216b794f26e2bc6f0930599552d43389b14e1764e89f2144490232a33d350aba2e2eca198726e1062f49b0b552c50c9294b26e4cd3b08b2bc276a18471768f89395726e6d8478de04794f45d7548c1768f844841a4a5049b97a52c5786f1fc081215171422669b86f2de10a679810ab9b658cc394b47c47c7f093a729184e54d2bd851130f22149e91f55496844d394741c48991730a534b087f12755c578bd40423e56c26c298508aa52d930e21369d87f15e8991d24a29cab9372869a84d45a9312b65b48e98728250d4d544174b9850d1f24aa583f8cf16c52c8f11f0e636cd586711e45d6f0852969f89f8732ba378a58ab8b69392342cad042c852a64d46f0db52cb08bd10b55c2382450b28255cae951136aaaae2ccc49451435bc5394126a14742c8f10b52cad9531362bc9fa4a26a4194f1762da9c892a7615a99885a024dc4dd2323ab5833c16cbd0fe26c50d8705b47c47d370ba97a9184d92e4b4214932328b95126a4047b)))
(br 131
(k 9 30 0xccb4628a2f49b9510472943587d4b4c2850aca0ea9a860d352f61c54f03d28a5255d0a52ca514911354044d53335e14a40448a321a34b4be97558c4ed430278a724650cb194234459ca795a2445ea3a13a9282ba488811429d9532861c48e9510a64651f0a895a8585f4b3b466bcba8a2a1659453cbaa464d42853b1394cc928405451ac2b65088f2042b6508a62028c896af20af56c1e5455444ccad90b276b08918678d6a1880863d4527642ca134a644c28c7a665944054f0d628ad78a7a86122bc848a3206129442aa24d45852517456c8c9430bd2b68093715b4b41ac532f22e456aba13b4651f0695053d057d2d122ac84f19e47cb0b4a50cb486912d5d44ec4c929202ae84da322f4474d11e41229c8ba1390d2528c20f256d4f28207956c6d32a15d5653521a27a928822d44049f833c37a7226ca691924a4cc9e82d90151448c9156cd78b712e3365ec8f2f213920cdb95b2ae0fcdd9ab31e5dc264b51365e44e9162024e46b06f302a88284a689723c919292ec136c18af5fc2de809452ae85a260ad20c53c489432b61ec1fa5a544b785094e22c4b837a322dea28991360ad2845a8b72322644e49715b26c2d4b90d2302a28418910ad22c5c841a3a50c9b84892e29d2d4fc47c5389729e66c91881282244a50b914a2b41f85b0ea55c2a2a78b725c2c6664d799f14a55cc794121648d2d2c250c5b93d0d226ca293908650825c6f5bc9d87710b29c8f89e27e1bc0ad5346f26aad8538a65145846924655c1bd3b1410a72443e88309710629ca104b5842855d2a22c626837a8a14d5f149037a725095727654456c530b75144947d5fc25ab19392464ec2f1322728f93a1832761f99b14e48ca78832ecdb)
(br 91
(k 9 27 0x22e51c44c9f8db26e1f479284ad89b95e26e2bcaf95724a504a1b3654410eb99371dc44c6d08f26e919494e4b1842a3a15ea586da3e1768c8b91230da1e45094d23a4dca19671b652c8fa5a14b2464787f14a0f2948db27e45d0b0bb15144ca58690fe1ec3e8871064750d11322e2bc8e90b4044e48f841a2652ca090b26411744cbb25a16cad93709942c42c3f90e2163784f4ad13c5782ca5094d31e4c4ab89b0fa51c3fa266d82250b47c42c9892d0fa57ca7a962262728ba4621647d6315b27242d0108ba7a22e5da8620210e5d925216112a5a1a2024c43494b2c22e4408a524a26457a324e81315d4bb44c2ec4b94b2861f49f88fa8e6d82eca1102bd886a5a22651caf12915ead87b11348c306898f213a534a094312e1769ca2e1172ec9b1171132725089622620c990db0f248d1d15958c1b6379730f24dcc18991362b28b889a46474969432b42848989915e2b25da02226544ac889a02292a68db42cb5)
(k 9 28 0xc692928e2a2cd9412ca58c5e93b2921375750b286a68a3abe159286a691729266d752e60b544d691591b6968a6a7a48c3c84ea0215703faae1424dc3b8a61a4a29b61f45348f08f26c5d42957316f48cacab608f2bc284478530fe56a6a8994311717a544578bb1166148084c95b55cbf842a861ac594a195b1fc4c4db2ce2cd3d1311eca481e5314b49da7226612325aa195a8e814d134340b62987f07e42c96891085a9a64d370b557c478bb26625cb99532764343d91d2868f826244d5908121c2d4be92947cb185d27a50d4d15d51c44d610f236c5292318f4754b2321b62ca272264568cf14c13964c5347ca9a2621ab98a3a8a5245e93b0538a62f49da2e0ad45d2d14b47447c23e4dcbc94110a16cb184290e5857f07f1c4398772d225c4c8a64ec5e8cf28a858a591f1764b444cad2c657c9d814cae94b14b1fd1f28a8582b2858fe2bcb316353c47ccf55c5fc488d12824ec5e92d2ae474b1a3215b51c2b45a89928a2241fcd10b51d42444c99d2742748742c8c8a990607120cbb0874342163fa3e22e9c8af018caf136a396915a1362b48588b0f24288727210e4e83cac20ba4c84e8e24d42d43e96928a5043b8de13215a4894a27e40a2617a8e91e09125c9894115a2d427a8b8b6434ad92d0de4dc6d94b50c2622d4c084b4a9ab24896327633ca0a2e15acf8990aca2e4e591091474868db1ed25))))))
(br 132
(br 93
(br 131
(br 91
(k 8 23 0x7c4b94508f88725c9d05791247c4fa4615e5295f27a0e627d6911f24e2d82951f20c484578831dc12e408770d62b43982c93a23c4d8a50ba27c8996a0970c24a92527a36c2394503f2d54912302f9450c26d8332b2204899332246292108e13a388314952bc2545b1064f45108308e2922d48f10e16a2149b0b513c47c7712e2424f896a8a13a5783d91f2421744d8693141dc5785ab0652894a6613e57c1287724a13eaa92129c7918c4785aa3647c23d132f658c1171ec974cc4d86b0e61dc13c36d1f16c25c4cc8f61c18c9993e20c23e3da4628e242c195e2864845a91314a16a8b92315e51494a822c623c8e97b15e08c8d93324693824eb19430c65a49187b36c36c8f2f616a50d670462528993d2b2af81285b13e06eaf94e5084284fca113323caf8af19d48c8f91b30623e27d69254332998ba12a4cd1308515a60c3d87309a16c4b8478ee44c4f8890aa47c4905b12e12ab490e494d1)
(k 9 27 0x9f2e44a82e93b3444ec6706e4844884e89a10a568972841745b0be2e49d973097097204a287927416c670961212e447c19c9f2844089f8b63446324608527c2b8b90ce12a2f8d1116558489231ac39823e4f4428e24f90e0e221ca48a12aa2142e5b728a36cb397b0ae19c7b14e08e4fcad50c5140926d86b1d4898872422ac228811692a22ac9504f9a24284eada4948f05c93e3b81c54321a2b48986b08e48c13d1a48b2762465691e11e4385097214213c2858727c2847706309e2d93628a2742893d10e12a2e95e11f13e46c9195f27652494aa213e08f92e4a8a122e4a53d0d65ec448b950c2442d90a13e6d816c9b15e8989988915e18c2998904a1ec4886b1423b8ad09b29ca502bc8b07657c8f86310a1569f89b1631dc21c9709d494910d129a9984790211f14250c2b8ab13611c9108b4cc1d93f09148cad0a15f4204b902395a4fc3d9290ae57ca50710438272bca18c61ec2593f0ce15c9184a9130ce26c771022d8a084b2fa60caf92308b2bc3f0a094d66cbe91d12e4fc9e88148450c4b9b627e26ca749c26c48c9f2fa5ac4a82e92e294408db23e5a8a080cc9186e4843b84e95e26c5591e0508c62743c969156388998ea4b825092242c18850388792bc4e5831732ca9f95f23e26c9d9410c21c81c4390e66044596915e4f49d89d30613cbd93e11e27cb503c8e23280923895eb68908a127a0ea4f844b0e0c63c8ab19c47c4b836c3708f2d4484610b218c242308ee214129422ac47c5f0ce2947b07723e2143987b24636c9d97206712a9091f10a2e4349652be0949d90e2fa12c2b8ab13a23e4285108a17c3c8730d21ac4fc670f61724389b16cc5))
(br 79
(k 8 32 0x4a40f941102b48b19334f4c19252dc282a196361c4acaf1172669c8571251dc5595b03884f55950d3d22e584b39592924c442a9a3328e99f143292c39af16922eb18b1ada25aa29292f612b5a54b14360c9296eaf84290e27a22ea096d256244c186514323eb4a8e0b728264c4783c8de0f2b1a3e1dcc186512215c2381f09e67c4cd872b62ac4b27611f2dcb69453125d452891142584628a5a724acad99f1365bcbd93b44c2146707709c8ee5ba4623e49447d6d15e56c9997b18a5449596111f4e44f5872be26c9d84b91744c25c270ae16e3b8ab12548c33a7e0ee2945092108e538b9)
(br 146
(k 6 23 0x13322646c9118a9386712e2dc408cc8cc93a1c848a5a24e5a84f0ca0e218c4b84f1a21dc7b1722c211b47c9495e52847d274ec2be5ba5610a5583f94e16e9189b)
(br 91
(k 9 31 0x165534534b544c2b48714a2cac78a690a18cb791d28623a4a4a08d122629a5083fa628d81fc851024a4a08772265bc1fd4d2364842549086b06612e899231065bc3b91e21c98a2e05110e52cb489515e45c3f93f5344fd552d64e49194523a5645649fa86af88b88530651c2d88b8fe4853d11711746ca39214ac50c2b4478478d24f49c8429128b94b11714516a5aca584f23d1b1330a2a389194126221ca591b1dc2f86f11b2565784f4a18792be478630b64c4958af23636ca598328448c61cafa864ad3f52444d7304ad174e41fd3d21a5ccb18812965a4a29332d64845ed434b45c4209172be0a2214068fe1343599d11e40a9a11e3983510e624ba87708120c2e80fe45c9e95f10e224952464083f90623cad07f24611c1f86f2be21c2148f1e44849491d27a108524b50c61fc2682c822242b59892ea1bc4483314d1048984a90e20c9e85d25c16a10a4b9126284082891e188af0ad2a2224a509509d27a5a4c51061dc504a510248c6109d4c41e413a9987f2245681e4972944cc4724609d2554d10d2461cc4288316c3b8af2623883d896a5612eb68b50d20fea0828a9a21c1144291e10a5685aa622664e93d07f12a1e44b07f16d39094895aca10a448510d21dc9192a12ed783d8ba2565794d3442bed981702f1692d43088507623c23c6b15e2923b93914d20c2d4b6ad648c9592a16a1894216a1022844e92126216a428710c20f64fd3310e12ab489f92e2825787f15a2265543492110a2049f8460c2b88d1534294b4aba2725045296d27e5752914b0615044e9754ac66c6d8771af4ad4746d1f)
(k 7 18 0xac9232664ac1fd550c6a494e5cc3894b2424ec4c49f82be6d94e15a5787b16a9384fd6723c90a3604848f45c4d92315a52c37a3615a579424f428e3628d9390ca3145297316a1ec86a4e5951313d0c65a45a933142204908712d650d2d0c98428a528e8d84790e5ac4cc9098a252534972bc5a83f0f650d1f)))))
(br 87
(br 147
(k 9 25 0x10d10a868bf24222c5a93d13213a56a4a254535670db5e42dc959422ae59c5f9252624dc3392b21a9c84c8a695a1a220c4aa1a15a508511d42d42b52508b63c5fd4b1b6254910b39392dcc515b15b4e42fcad0ce66c5b91e0acb0664c2896f5fcd98cf242125242a58d18b318aab93951c51c51cad264c68568db66c16e92ae615736d331575dca985b94709996eaf90d19e95a3e12b1324849494d282899561b656452a7628e26e27e6d8ab12a3149da729182a6488ab2e622c9982ac9123c2b59b14215ab68db0728f899a725ec1f867242584ad92b4744a4644c087515a1c46294b2c233a524a695b3023145b8db0ab8e2b0a4a0c5525690b52540bf4344aa92a892951c14c56a8217e918a0a6e24a1d4b68a525248caea6229a52459d8518a15f31aa6aca18d47d291472925ed0d02254d2d43a8c514ad8868a4a24a9d8c6a469c85850d4ac28452d0d10d5d44ad6724a1222d4bf19d4ec5ec928a23442fd231492969ba3a8d89d83c93b29a214a08389222e92316a1394b4a692a18a48c429690722d49d84c92a8e83b93f1ac5649f9561672549f89498a25821c459224f4272525235ecb49a11675f49f8b51bc4fc629772ae908434bc96711e2de4a92956c2b53b18c61c48d1d63c5d45053d1235645a94a29a1bcc78ada7248c534ae9af27247cad11d29422c7913259c5348ea76a98c0854cab2469c98f44c5b89d8ada924fca093746d07)
(br 98
(k 9 23 0xa38528d789e838294498951c4209814e4418750ce0772142949523a41c2796e0d610a4a8412725a818cb88875f4909651062949d11d0872be8d87526648ca492b10632d610ab89624c8388b04221c2e8750ce2564eada10a24c228cb16a20c3a9810829284289309d41c4199e1961390ee1cc3096e4941651b0969b90d0a5164cb2520c4b282e90a10a2892504196e388aa9251164eca88cb2822944393e2423a85ba1a08732d1d47c33c0f52358446c6584292e1843b8ce16e1c44e8310ce21413e38a261e48e84f8951560724b894a465b4a0a420b2474610752ba2829991d2de4fca98770c228a0e4486581d8c210a388658610e2898248851449293d1a446c6589596e988bd96d15720e1c48e88b2763c883b3211233865a625048f11b0de15555c2949709709c14d5d15621c27c418de3a29190d0ee8f821d1f4745bd4711b19c55c4849ea560c69c89f2ba1215546591f11354c4f843aae9b88d87e2368e835a6624246c4fa460ce9496e0cf51c91ac230613c13d4709746c4f5b118361415b4858327a2543995d28a9b894a464ec46d9914750444c4748dade4ed390870944584286f28248c3b88b10e25c9f15723e5ac9988b32a2ac9d92356507284474bf)
(br 91
(k 9 24 0xb8a46344af969306aa85aa26226528ad0a2a3629295a8e266a98a881f951142449492daac8899455e427c55c8515aae84cd234a413932c27d6b18351c5695d44caca9a2fe54cac93329231ea392b52c5e495850aaa9e92d0908d11428d8a3a961ac9493d47405d25423695989266428610f216cd101fd712949312e4b92d2544f53309a0e42d8abaa2224d10d1184710529a298856a821391849903d5b43441686890a184a083b0a21e4b28da4841a44b44b5291334f41856f14746c86841a9a25c25a9590d21427c432545694234a5b44292a23cac8a691246c1d9470b6484968791dc5683508554c484a8931282418448722aa2241790d2822649c8a14acb516d1a24ad1d47c12147c9893d2c20b668aae27e8d890b12694bd92b09e9286888d9334e49b8bd942236b68a0ad60790da9c8851411ccad096a7e8e88d95310e2782d449a362b42892d2b25fc9e953266a3809e9986d32c3993e8382b51304aaae1429e91b16a12a16a3e434338a515714746c969312bea289ba461129288f8a115a1c4928508ce13d4d03886147c9593224a2149ca0e26e14704ad331444c8210d61b49091224c398ad12d1f2622d45292327c9d)
(k 9 28 0x1dc47c59d714dcb09810322525e49e86f4c41228f90e0f21412628f95a1455d0770a50a54951f1c4264289311cc26e4c8c223e494958ababa1849ba261224dc388873024281dd1b29c0e29e93b24627e14a1fc4b86d0ad634474872aa2d51f30629c17e4acc597347c899652625649daae157264452a69c82721962ac972ba3892116a5551f5ac4dc5551f2ea25c1e55d0a529c2d5570975144288fa762568ea36123554a293d08e18c9d91d58433a8f96121a4c4c28fe4c4b090d23a19c4b8872264c8a589a2ae2283f8924f430855cb521453945535510a527214a48c309451fc1a84524a26e5a88304519c1fc8f08e26e31af62ba2b4ba95351c21450447c9e9225284509523ca684a9125949b96111d0d64ec5593760c27652af2435070890724743192d27a05aaa2ab8aa93746cc983fade23c46c3990e1223a854c7f2d623c630db1dd1f03d04484b2d48695327a32c5642b0cea887514e9f8dca0e2aaae84f12e184a39455b4087264388af94b15636c9589514a8f8fe13c4b8612420e247823a8e19c5448508d94a254a29232422b44ca0e4e88d92b2ee59c418770e652c259392ae26e564338830ee55c9986105147920e22c5584110e1ac851224348e94d1960b42e8991c55124a678b48488048872b47f26646c3b89720e51409532c4cd071b652c568a75449694a0ee9281cccb06592aa895b23652ca292514e4ad3710723655d230a887511e1dc228890c625c4e90747ca288e04aa0e20e89aa252c6d93d0ea5540fe8f8852521d4aa8510ce4b4cb24a9f85295d23a4357b0455b41223f99e688a1))))
(br 75
(k 9 27 0x1390509968b87713e16e8388eaea012858110285531742dd290722743a92b14d42c34a4219e1082ae6794d4848392203143a94254434a425fc4887f28626c5d16e8d85b895a422865051b25a33d2705d10b20c9585f16e274348b31361dd2507f0a109141c9392d4844f89096e12aac9250d22086581962dc592825b49691d1165841fd1b12a18c410ee0671bc5ba0e9084a8690c6488929070ea1248114223c89042c63d372768d92d4842f95f10b1272dc96a3e24ea188f89e1224f93952c4c83a93907f09332ca886d296484c524a55c318aa8cf42c4d84e52549c4a827e4192712b18ca105924a18841a422729b8aa9021963396e23e18a3a89c99623cb397f1162044d8951060ce6144592b49c3b96f2ae4ed1b12513947c9d95705932c3b89513624c9112503b2dc9f0a99424a490850ad21dc60d272be4944f88112283a2624e24e23a50955276b792510651c1bc3a9424b4a897127632c2dc810d20cb54c9312719d074fc17c9294526449c772620de48892aae1064f94b2664ac3f8b3a166d88f86786290a8d9672da13c8e88ea0e2264ac8ea4e4b44b49b12142c51c969550fe4ac92a861424f97204d23e6582e9024a41348fa4e2164483d91e25223d310cb24a9086313a31416320c9c91d49c908cb01224c9496e13a2044ec488aaa56544929452e28d89311b18a4182c82d8ee1b44487b1023f83d881262a183f87b0ee1b44488132c0ee94a3a1b64f80444119622c9894314a1ec3686913a2253913918c504bf9312dc990858368fe5044e84d13e4c83d922484968632e4bf)
(br 141
(k 9 24 0x4c92a1e4318938a20c41e5670938fe10c5289d36c36c7304151c24e0ecad0ba44c8103f95547d2b04aa5251c3ca421292051d07f24232d170899322929b8ad19626c6715f1571370fe132204b747c3523a2ca25849a922969d88b06919c0f8a8a7216ea381123f8c521656c9093b6ac4088b2ae655170695fc52cb912b2724744899d31e42c55c8faca45c3393b2921cc23cb30f63b88e87723e86937166094859292ca4c92509a2748b84c481292474269615342053b0a68fe29a3d92322e4c4224568d24744792224a4c5571492761a43ba829382dc9b87a11cab9212822d28f88f8f20ee4884a8aa2941023f8a50642dc7321619c9d91732cbf16910a4dcaf8a394d49c8e94522e23c8994224208f48459850926504c50de57c4ac8e89115a5f850a720b68984754b24244c479650ce226bb8fe28e4e51713f11f5342fd3b11e4348e8851420fe89a4e6783789393947c8b84e8931063988f1161d46789093619c23c458830b62dd1309524507)
(br 147
(k 8 26 0x3f97e988952a2484b392926e4fc4e5130bf55c5b96e4c94b2fe214288a51221d45587b1fd1f08596e96842cb714b2647314d58436d430a197e959231311495348992145c2565b963095aa251d1f43451c4286703f97e3b92123c2fc458db2f6484b092b1362ac2fd1747411c6296521a49485a7609c9b63991711e48436d4d07352c4a9132842dc48cc792d106458ab27657c8f85b2fe58c274db41c4948f8792721ec8b850a261024c94b21a23e8e8929162b647489a0e24a9589293951ccf)
(k 9 31 0x6b0b70a096e23c35a722451f0ea12c8b8ab0f613f2428f96e57c4795b0962ac3d87a2e44893153457c929161172dc2dc9ca3ea184c5391b622c928b311f2b42b4b90a62449f052c8f96e064951260dc34820c5f87a4c87511611c3b8ab12265829aa995925a0d42797708e50d331721128b857d3317250c90a4624c2728f91e2445f8563f810632c4cc8914226652a3e24c258bf2dc1e45f87b23c47c32cbf15416e8f93e22e1dcb911639832cb58fe12a998ab27628428622c9085ca66b599b2a60b709f22c4a4990b62cd431424c43b9510a68fe99a960fe5595f2768f8398f60e632d170398fe95a6e17e13e8b87b19623c278ce0b72664a45587511e6597313e2849d9252be55c8b82525ba9657ccd99331a45d1f0258bf1562893113e1a43c8210cb2449d9531310648b8a14e42dc2b0b603d2dc8b8791722449d8a109e33a262de32d0728e0831cc20c8393e23c2782725094927c8b0992fc1fc13350ca9a3e1449926e44c3393b28aa5836d390ce44c4988f20e22c1b6838b70ea5085ba96142b481cd33144a289f8b72fd570bf0ce1d4b09070751e5250f611f0e62852b11e4e49886722e20c3a8ab32c1acb93144e413d0726c22e32c7f24a0ca8389110716e18a57c988811222ac3145b8cb45c41c8f12c41d23107024117254478a114a1e43396e244ac86a36d332961693141c8810c613c989512fe06a4747f0121d44885093e8f83189914a20c4787509596e449310d251c57d1718a1e45089154c5c83f826440a661ac5093b0b62ad1f0a619c2787b1222728b83999613e4794720e22c7707f04f41c9b21413947c2887b2b2284c508f899314cb0ce5342141329f9968982ac8b41c5699e0e616e0bf2ae5688f2c6594b384196ea585ba5a8f88f84f95a1589b8ce13c50839a2e0ad112314478791722853f21447c4c87726e658484cb29647c5f87933d0b))))))
(br 131
(br 145
(k 8 25 0x26c508c5093855284488d11121174b4509472724e92503b9425e84a92128a5b90e2043a94f10a1e49493b09e45c5b9ab1425691e0ad4845f14a1434848c9291454744e9352aa4942dc43a9e4e4b10cf96f2ce4782558f7049487507712c5e9950b749c3385b9360da1e4871a22943f1725fc2723881c4b10ea36809d2759c2548507127457519167232908555670ad4d44712107321cc516729e4ccb72bc2445b9392ba544938850be51415b2548f13967c1f9570be5fcae9512de2e493aea11e31e488c522e2145c8b396e2947757c21c4844283893a50c8c99523c2f8479222b4bf8b914a49cdb06d8c255c5e93523a4ec258b90ee49c5797f121464a708f17549c4e9452424a419d170b14ec49d4f04091eca8b92fe36cb5)
(br 175
(k 9 37 0x10a9c87709a314408b923e1a4a8823ca1a5a29ea09291723144e9c33620dcbb896a7625aae92526a12eb684ba3a23e3145bb0e08f59c6da4e10a9f8da0aaa5a9d93f23e58d5711707c12a588690389391b4a117a5745c89b14a26a1672549708e17c49d831722949d0348925381e459cb147c8b88b0ba0da628bd21c09726a8fad230a9395714a26c2dd3f14e1287e13a13921569172294588a79422f4abb3e14226a9394763c9492527259c1d88b0da164a19625dc4e94f1b6134254508751b69f823c772044747907755c254bd15a142208b390a0ee474a505f1a417c9fa7612eb185047712e14c2385f2c64ec4589d8f62ce47a3e2e4b516708514d2d4a486d0b526ac789b0852748f03e17ca08cfaae22e5e82945f29c22e4790e12d2764e8b515555c8e8968da1dc23d9312d2f44b4850b149429e47a4e11e45d395d54515711e53cae93927e59c12eb28c524a25425836a6ab48368a14740f64b8ee06a2842f93f2925b8508bd06e4959f0d09511b651d2d33e2ca9a9290cc8f29c92527e2f54511d1422c4a195d17a4fd830b729c4f0a120255cb78b2a3a11e9a8a89014ec178a397a13a4389d89e8984a89fa3260c28a8c9a123ab3858aa249423c9b06d85e07c5085727e93847a2624a2388f9472261c43c8ee0db4649f8470c6b583894a29c91)
(br 195
(k 7 20 0x2263145c8a524e12723c17d3f09e4645c90616e178b111c5b92726619c408a50c62c44a91710a4fc5393a1dcbf85086327e514be96b0b14646284093a1434fc8c81f10a528b924e24e4b49c8c1a525b862afe27e8992e11d4fca78bd2ee44d6f17747c4ec588588b72fe2e43b91f08503c8992e16e139770b145cb5)
(br 75
(k 9 26 0x45c40a9e6ecd69912423ae5b88537e2da4cccb95123250c5791e4d411770cabad2a381d9695ac1848b94f2869f8dd96711770cb18ee32209d2c45089116a2141dc5089b18a55c8b96312ab3baebf8c784fc8b96250c9a896afe2953b06321c63d212c62dd830850ce3029087717c3561424fca1ad24d463d191696542dc2f18958c26bae5fc438ab96931e5fc8c8871a4a48770be6d8a78e3a7e89875d8349cb782dc2dc4f4b42c42dc612bc1ec77226252ab8318b124a9d8508c51d41422ddc10ea494a791316a077704c5174214968772046543b84892a528478388c23144b4950ee4645a9b629a504a296d23258c45d4311725a279133064fc1b647a7617818517306294b584b4b736c3b8af24a44dab14f1130c52bca7a8e11e8b8a50772d44853f07c0851844745554f28a9fa422d4929330db4ec4fc7723216a5286d88f16a4ccab8a52329687e21a0baa889b18a36c808b52de45d7f13b27e36d276bc17c0beaba424b4439c32e418a2e4a196d16259c5b97f51c1f8c28c60c66dcd99ab24264cd7a9e4fc58c3b9332fe6549d96726ac79272de8f8968969455a4529ab32a524b28850ee121315332ae4a4928a2a7614d25ac784ea269a8b191314153cb88a5356514429972769c83142514118a3390122e4b492afe26a294b59711622425b96f47c2c41d8b722e5bc45d4f3065fc898db2d4488b91570b112a514184db12d48444a9e47cc1a860588c622caf31e36ca791f49d9b)
(k 8 25 0x13c31e2f44595b13cb691333e23256d2723cbf8a50c61511c44582735665493847c8f0ce2425146303e9a84294a28e17d4e5350ba554351190951422741d81c8aa9a885122b495e14a18c458be24e56c428a128e3363196e063254b68671162745088f24ea78588b396e1ec898544af11c3385712723c2944f6bc2dcaf1a22d49d957254899191570ca1ec5aa6a1d42848517a5fc5c88106323e2542f9412944384f116226488ee09e12921d2726a1dc3391936c8b85b91724e9f89a93f29c21c9b)))))
(br 139
(k 7 17 0xd207120451c5a84e936588790c5484136348c55f48f0710fc10a484811fc9709612a5284a95a25a0bd50d2148c23c1fd2d24a1544a87118a2145e8771624383f92b4b4929450c225c5a8d225a4e84847f07e4a8a29a229420c908ee21a26290a7e2460b548c8f2c40feb38d1106224928c514a2d4b787710a4fc2748f1344349f8610f21b429d1d10160cab92902a91e4fcc09570da5884194f484485310890aa9692b284b7)
(k 9 35 0x33614a144378872be25cb88d115e12e5886d85f2742958f27e5ba2629a5244e84f11652ca89290b726a95ac62e416e28a6203bb3657c9a9292dca10b1062a265445a9475349895d23c10a0ec552c62950d13511eb78464514ec0ec215192aa4942387f24458c534438a3abe26ab68db2dc9490d29e69cc3a5a1b658d430478962e49a95a06310686b0a4743c9492be4a49a94126210e44c1387f66c9184aa7625ab78a28a25789b27e12d4351f28619c29caf9230db2b53906706714e4293a21a29cca9832be4a48f94325a1fc9d92e272d884e433a265bc9d9231674b48f86f10250c8f08567c28a92aae2265884592b21a4c4c897514e59c2bd5125a2c48f93f0af19c4d84792e2043f8578de122528688a736c2154346454415e2c48f4b48995d28a25d0116a11310d262428a72a22b434a9a14d434b107f55c14d47cb292311e4c4339412d519036d132245293128628529119344284479021b6142868ad0ba15ec1858a261784a9391c41145a93923a5bc79119162294568a129e5bd2d11f58c4b418c8e83ba525aa0210a43871d2910e2269c9232de50c968c18c6474b18da0db12e379472de10a1e4af05a8791bc369391625bc968950c6af8868e629ca588f27e296ab8aba462268093a5ba4e09523e2c4db99f2ae22d5f12723c8691329e0b749c8095736cb593b07721a9192111f22623e4b86105f214a292113a0fc3390120c278478af901284388a693a294208a704e22c2787917a4849d8de12747cb184114a4ec8e94512763c3396f29e59c4b9d72fe0b149c9d8bd04e22c6f17213c91a8e2447b)))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 115) (hq (116, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 117) (hq (118, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 113) (hq (114, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1.result
