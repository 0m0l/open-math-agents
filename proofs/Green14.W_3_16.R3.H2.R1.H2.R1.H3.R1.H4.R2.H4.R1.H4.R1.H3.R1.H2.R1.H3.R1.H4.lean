import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 3 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4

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
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 110)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 117))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 132)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 104)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 132))) :=
⟨(br 115
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 111
(br 101
(br 97
(br 88
(k 8 27 0x11509144c9c967089a6a969071920b4338b385950714650c968ea43d2b1071c64c4a594127e3068994722a2888a9132568588595628e8890504acb194f41cab94b28e50c9f90522c85915222948489670be274509430ce1cca590f03b92210f0be2954312a2bc3b84546b12ac598925a0ceb38949429e83b8ea0ee3e84f4ada468391608d07a9a8cf25a24c3395b2a61d48f0c3a6a4b547107164254488a6226408285472221dc578530a510c22c711221164a8578e605722d432de9583d9568b809d4153928a2ca968b2902122ad92b45c4ad2922a4c51908c95e0ee36ea192b24654d1714641d27)
(br 82
(k 8 29 0x4a86ba26164a78672ae226a1889a469a94909f49c848859c6334408a4a0e27e41c7183c8e3216988410c22052909688318a5a43a9972e6524a095b5c435d8318357ca68888ce2849185049541c18d090832be48c3389ea0e9494312d49c26c28c7528619c6b82d0a24a50b1112e26bc4d8a130e424ba851a1622c2382b9062229e83785a20e94860c4324ea5885a464f82bc952ac15c4a91313a1ec988e32162443989f19a20c2552743d2b08b0d722212648b3e2743988504a98a579430950648789e99e10643c7d113049a268393d18a43c6105788515ca109e9161cc4e94317c2848989319c50ca384599e2bd6702852b26a2448b33407922d2b2264085795608552c938591024a48f12b1064f44787d12b2964f4a114b4442544304359c9f45c14245891a6a424a795125252505)
(br 77
(k 5 21 0x2563249390f28e54cad94329617c3fa1a4d43683b91620e5091320a27c33847)
(br 87
(k 7 18 0x27a2849f11e22c0fa4f94604748c9692924e4ac2c8430ae23c3e8ee0fa1dc869133141c45099a05653543496957212464839130ee3a8505513346292a08b12a9591710616c379150cd2265445188f25a4a4c50ba13a244c94442323888b8a14e4bf9672d658c49d412aa22e89951252444a4877414434e3)
(k 8 27 0x2a849c6691e4893125651c27c8507118c3d8358b618422e509192624450912b10ca88cf0de17c398468fe4b40d64449f0fe234948410ca13e9e8a10be4e84f84442992245c234710be055434a12326688f13a33827c9e8850f61cc3295b28e50c95867274d713d06b244c908b94927d05094838a564e9552a61dc0ee6498a0ae88895a621569691522613a4a93508c8ee6688994213e1dc95a1648c4349192d28a454af91919a2844591312a53d07094941156959191222546694310d42c889152464684654110d4d4194c92624440fe52c9f26a948628c916c51c3aa5611e27cab19e28527095414a3)))))
(br 88
(br 104
(br 149
(k 7 21 0xa3ae21c6889392ca44c13654c89a724f5372462868c9451431951f517119204504334732aa57c9c94b15261ca993722612a579452461428ba6a2324448587d2764f4a28af22e57d2709b28a2b44a8568fe1642b87d23427d0707f0ce2aa838e311315c8c93128651c8b0732462aca7)
(k 8 30 0x26e04d53b4c433c7331a2aca2a8621caa89daa6594b893f4540fa2b51524cc19392963065644f5352e25aca985313752c52d1107343d1713958c2bc15a24c4e8955c452d411a14d433a6257c5051713b43cc1857a6e10f4c5791171352bd650af58c45d1144c27a9aa0a26aa889ca0e14712622a89a62694c28b899a624a289da6e4444e51716d59428eaea0a8c89d9c610e38c3999721e11c21d672ee19c8389d91350cb19572a28588c82547328a0ea68457aca5542bd0516758c4548bb16a191126a52c3b93f0a620aa990b2be27652cb3a0e9384f9131372265795f2826843698d2c62fac584b03ca26504c58690da5695b29e2b6544b289f41c515191191424d4558cea2e3a889a62296aa90b13d23215ea2a0a14e55c508791022344e8cd24e45c4f49893e8782c8cd0872b42e89c8aa1dc3347509f1a48789eaaa1e44dc7d45523))
(br 139
(br 137
(k 7 23 0x1412ce04ea0abc9610ce1d4d283a8915941f54526a1225e56709f9161f58313f1524d43b8af1c462c1643a8675e4b390725428a8ca8612a50a721054e42454514a2f29a8c5a762b29b83d87a122c68a125a9e824c968a52ca4d4488774e43c89c86f0acaf91e1394142a47d0e22844883c91e21c8c86d3242de3ea5605111450d3d14517c3782a942164b78cf2b459481)
(br 145
(k 8 25 0xfa9b95910e5bca595b0cd4a4569192822ac9a93d13908a17c9d9732b65044998525a1545053d14b27a82825452d055e4ad8ad276a284fd5912667cba9272de5cc5589f2ca55ca295b0ea4a4a0a2a26e9a88c88d27a41ccd1ac093334c993b27c27a9a846a8a454528438ea10e649530339264f8568b21226791613e218438b6232408bf86713e4a88c8232ac4dcaf0faa18c585284f92aa192943c15c0be45a86958185452c24fc9b9650e211619c9694527e295391392342d8750f22729a8839020de19c6489f0eaa088715615327caf02c9164ac2d95b254a1)
(k 8 21 0xfa2843b89e8c38a127e4b53728227a9d9262c22184dd3d23cb5849ab60a14dd3524e1162843b95b27a1bd2b05793d2844895710e56c4988f222564bc8e626e94826e82b06504c995b19243c488ad27e4b41cc9524e4a4b58752568c867ace28a28a52c3a9150b29484994b4d423c3c89566c584c0a1e1162d806645a3233ca98c921e2ac9a8e62329d89f82348b0aa2745594b2b43c8af0862a44f8ba9454641e48f4dc1cc9b93b27e465730a0a324082189fa3243c4f8cd15a938398af4ad43)))
(br 149
(k 8 25 0x5540fc1971fd5f2725c415d0735645a262764d93128627657c7192343c41d2910f11a59c509632821fc4d89109650c7189507e5388394651c9384a83987e26c3b8898730be1fc3b8a71c60feb382994a4584e89514e594528fa07e519294444d433a1628648c7193714619d29507252036888b192a12a5792727c01b284b389507e8393514e4dc9e9132965d4c189caaa50c9393151418344d552b628c3b86d20e0b2b8806d22d131fcadace20eb789f12328444d3107138c9484f8b8a0e858839372e60cc219650da19cb38a125222271a8e50c50c48d131c68782990b49c7507310b14e5cc468351525c4718a125459d4714648cab1272466749493709551d19)
(br 135
(k 7 25 0x8aa62262c394b2a258c4e9111c69a95f11348c9511523c254a71021442ae918cf27623c4d86794e58ca39372ce5481452313750c888e315262c1693e41461d39036a261545395728e42c4f8e32861f49e9314b42620a52a55f0e642cb1a6a4dcc5a5213e93919)
(br 154
(k 8 26 0xa32aa54c9b905306544938858932545d410e2bc9f4152312722a39824cb795927d4b115051d754549f15e58c9f9712aa52d4310557c15e91a5226e4f4b194111548c1428aa5254427d111315c448d552be09f4454b22c414810412a42bd2d095216718a0854459d6f2864a90b2f215a9ea62282b1819e4a9224c4a18a348c115504889511424ab2e0ac22ab188226e2b85688f2be33c289055dc2b52d10289833c3b88f2ba544bc9532542842c94311e1dcbc90e53c2b94b2aa2a45dd232222acad8a72ae51caf92913e49d39)
(k 8 26 0x7a2ac4390b1165bcb09692c6654299512b625a9e98507d254b2845843a5a5149c8af0a21d49b8ab262918a991928a4b47189ba2256c54c71a1611927c9392a1044c4719532bc4f4a08c929e4dcac92d272594aa82ca2a2943ea4657d3f12d2763988a9392822048ca8644c1131224a8a52ea9f85115654c9894713e41c93889a16548a18e302949f41d0b1234f445857945464a59114a442c9485c519155454b19272824ecb28a528e4a48888a93b2ae56c4550b0ee594a388125252c4ed1128a158412be9f851d192a422a919592b65547193b2969b84f9271524dd530a544c48c8ca72ae905))))))
(br 85
(br 113
(k 4 10 0x1a4246a1852d234349c90e4f4bb9371314444b4a7)
(br 133
(k 8 34 0x44449c5c4a88532fe4fc4186114219a938850398ce279452543344193e50ca392d127424445314ac58ca312612a8a92924655c05c4671ccca81a4b18e63a8532544d8ad11227c9889d4ac918a30fe2144982b01d430896a224a9551ae704ca89f13a958932465a42b4a30feba858d6749c255150668e628c5094323429451a52222c598e25626a688cd11a1942845185f1262146694a1ae4488f1922e8918a31ac3444a90e10e2b46886baea4542e88556449c6b85299a548408a0aea45464a9204e9232e658495a4e053564cd0cd5453516351c4984aa5a4542553115928c3354309524e50896a920ea2752910a2a45cc444d11ae4ac5491a3250d)
(br 145
(k 8 30 0x27a2520e22453d4d4a69412121374d4b88a94fc529a31050a14dc1eca52520d652c9f45c22e9e848952648c59022fe10aa18a1aca2fea283aaf20d6519150a9254165234c297722ac593715a5fcb89a20a58d68b9632a282a3227e10e29d430c914211d170fec789e93514e5fc9c88b8b61ac9b96356c5944fd37346425550a5ade29d2b1392524d43343f8a727e95894a1227ac59791431d424ca52c65548298e18e9883584319e65c5393126e57c5795b22a1fc3688505e5ccba9190ca1049484399231c52c4f12718e518509521221d4cd0a74ac0a69a97922a4ac329192550d)
(br 161
(k 8 24 0x68a2e0cd0a9415191024244fc9ea521374149488345c4fc359464f84098e0cd464a284112a34432a1a1375249c9294d415a9491514b4d468893a0a5c44a53d0d718d4dc9393914b4a45790545c13e82a121465d43695f28e59c8b90d20a64aee09a8ea9485d4c446486a5a1290850da425bf27c28cc94ac4245348d20a52846894a322b4aa9390ca4d4ac8a699a26a8a84549f32422e508c94144d44d5292c6344ba8c92569e92d05093e4150905190221cb886120a13a5487115a3343453f15e15eb092d0d14248a88a27a52aca12a2ca424679472522bd2711712a4253d0a92944f5050c95644156711922ea48415174dc0ea2551911256458d3b0ca6889b9194e44f44aa2a5545bc465652f24557526206d1425fcaa8a914a204ac9574dc4693d13a4ad35066a3219a68aa24b541)
(br 157
(k 8 39 0x1170d70ea244529262bc6493924e4b4a88aaa561268493f25225652cc59552524c4c712d21c4a49592d60c32463a0a0a12a2564649051cc439292045482a4d7094926d78ad192272a08d113f4c43d92b4644f83344acd70a61d4648cf13a24cad9550e22242e8d122a8895728e66cb2829d2b25a2249c93e23c359271154dca8863a5218eac831a960c71ac870c74140c688b5e28449c6889327e4a50929206331c68a321ae54ac60be1494e49f1494a4968a4a821355bd310a924c5784f90e5942926ba56306849270a933ca3)
(br 138
(k 1 0 0x0)
(br 149
(k 8 26 0x16315f2aa19a8688611a9489f2924b4a096f0fe22284863a9621a1784694210d60ca3051a22334848a94dc32628d0d04e0dc298ad32e21a9393729250417c4751c59c8694e2ce0952b6b394720c298a32aa5cc549274f42e63451121a988ba86910223464a320a092a234aa9451021448494915a2145099a28c949192962a44f94735c4f4544b785295126a534648811514f48492d29c33565112215632522a4a484aa3249ca381d49f0be1bc4082f86a5181a8fe27a28d3102f20c6302199a4b4ce88d29a49c8696728e52d17)
(k 7 24 0x12912951c2529f951464b384aa6e146ba8ad10d514445390814b44a50910d28a1ecc9066a1aaa86b8ac992a48ba945504528a48b28a52ee9f9091429e849cb2ac660caa94926e564849a211a1a2ac89b1425c49c9412a235c5292915a4f5350711730d221c830a342531084a328284dd1910d4a4968ad2124149313509ea6a4992910a52421a4992228e9389393e66c49cc926e4e517))))))))
(br 100
(br 130
(k 5 15 0xc51232848895e5c40e29195223240a2e26c949650f629c51951)
(br 84
(k 8 18 0x4e8a289f98a34a8227c1948d11308f1a417ca71ae27c2589b2042464a5612263e8104c556428844c329165d44188f041a96628b8a320ca4d8e208f282898af13e49c3d90721e20c8594a0575948695324641c62927216232478378a50be5348390627c1842f8832b246838a5a5185f444d39514ca94d0fa246528528ba11644ca996715eb2852a1e27a9390b14924e4aca699527286851ab24888c9410d62326b87d14a17d28c8590f0fe45c479224289692927220c91846a921f4a1)
(k 8 28 0x14113d15e35c3c8732a21f43d8690af2a2528a0a2614622e89ae21463883ea2227a438294a3222ae9161423681f4a0a2e48844c8888d10a8b8a127435c9b18323c5c42b48727a2243e88c9220e2b294d1454a4455490af28445d412a205706613c5195e1e4a890908643c8594a2ce1ad1127c11e174438a384f5231ac3b8359062760d88b8ae1ec3e95e0fa444432164f8730fe2143c89b2266283b8870e6104578a329c246318a10ba1cc5784888d286284a594642c4b51343427c08a468a990d07711522c3aa4648893a9212327c892bc969292a22145c45c51725a44c289270da524ad5645641429187952c81)))
(br 103
(k 8 29 0x6b08a94526a1cc8d10a5542084f24c2a87f2121e44392d262294254489370e21dc8390922a41414a4a90524ebc84d4592a43e9511051135043d8691064f4d11051ac12a45c3c9372125243e94a9689aaaa11a8c854c5295724e29cbb87b1062a44894727a9aa6257824ca94a44d49887b2b655441a2204722253c3da6a15a54c919193443f883111144a693d2521a48294914a29c5488d29622c9d0898ea2a4454888832322b4469a20ea8290714e43ca488b14a4d88f0aa93a1ec4593911a2224aa1a15a51c8a91920e21c4188b292434a303ba6a85881)
(br 82
(br 98
(k 8 29 0xb2244b189526e19ca195b29235c9d90709f49c3ca7e44c1122de51cc181f89228e35c938ae1ec951ab0e648a22574b28a90910a62ce849312be284c1a16222a5885a0e4a44e85193615e1d43e8912ca42d1305792a538791095252b08f13e8784f8a9204256859712b615c3b87b13a29c4988309f4f43c8812264c48788748c2bc12aa0a7a15e88891a5a23c408610cd2a43352909121c5049d049952898408f28b8888a095249d050518572ce284348810f612a4f95b14e2752b27a13624d0f06924654c2c851102544791235944f487a4e21e9483c92b0f62a54b07945c43c8b85913e6684e82886128c33a0e10f4f50512b07928c3e86322e4151310f2522528b91118328c505130fa204829ae0c612a26ca313d24c8ba8e27a444988732922049392310b4a44f49f21cc7)
(br 99
(k 8 29 0xa925265c9e85692915cc194713a23444c9313126c3d92713127c22698a1e306458898a092627c94a2e2828489889b2262388b91321616c3995f116212c1891ab628227c9489d0f2424858ae11249a8628650407e4aa62174a714109345c4e51313e62c8492714e48c35d6541c25429d311f41850504aa62a88899431464084984f9411122b49c93f11a9187d1232143a8948e654c22c6f24e06f48d1722642c4d9420c64c51108b913284255410b242487)
(br 64
(k 1 0 0x0)
(k 8 26 0x2764c51105114709d18310c7184594eb389f07728c694a98a34dd114ac54cc188727a5dc9f88b14e4dc71a6a222c59231235e44789e94209f19a91a0e256a18c1859d2b1225049520e21d131412a4a484dc65d3d2849c8164a128e13e9b99a1f4439112261064784dd8318c2846691341c284b9943226b381f4478834447709511e548a18a122659c9145c2ba9b89ca465fca39632a2152948a741456c45d3d10e4c45192320e4144c49f49c4ac4887929262cbc822c42845a86a0843913164244af0f28b806d1759c0ae8b88e22e9388393e1228584889b14e2144f85115e22d3114126249c85a120959361dc42893226145312d24249c92d2ca45c4d48b43c43c41c414a427c15c4482aa7a44c9a89111a4583988e13e4182b8be0a6a58338722263a89b284ad09ca821ae5848793f4f4c09793125f4b49091424a45949184592d272284488792528b86913629d71141252284518a721242d490914c461))))
(br 136
(k 5 19 0x51c11c314572de59d2b06628e2186b14e0d2a590f1061fc718812e642c63893)
(br 72
(k 5 15 0x1c61e43a83a8d657871ace26a4a8cd0af28ca587f21629c40893)
(br 81
(k 5 17 0xa191929a5148594126a15e868d70514544783a8ad22426a5792a2524548590d23217454a621f4828c5)
(br 86
(k 7 26 0x504754dca98832e24b4ca9452aa52443c8a91a9a90b24e2829590721246404a8671c63a9369a89325a48c258af21246531071091a62234b28f294871824685a6a9894911a1c64a84aa121644a54b22e2968c89ab0e4389a81a4d143ca097123241caa9152da424a289aa629e81e4632a64ac4989535c129654c0a7a4aca58890da504b68352622144d90b21e42414c751ae24ca11171c6514a49072124f48a9191424a4cd)
(k 8 33 0xae5099a674c58792aa1f43a863286584a89192ce5648691a274688345232de51c8ca0a2760d86688611650c3a8770b21e4448d613a3488298a2467184690f13a11422e285432462462bcd121e24d0511718eb88a087d4a42bc2bc7d0662747108ba7ea588290a19a24e48c94a0a434a48a131434466ac24b4a90af18a1d531041ca109591921a2a4d12342988918a274c70c54c47194e1190c541448d0710f4ac8688b25a26ca90f25544285510510a14c8494254c9a8e30ea408448d10ba334414a10f222c1c48d13d54ca38b39c61fc4288121631ca590e00d64f4692ce1f4a495508a28e4482e94241d053448692b0572342de4d48c98322e2350507c4ec3b02eab22349c93525a4348c92b0723143a8e21a27195e52c4084992331c3147f0c72144149d09d4c495)))))))))))
(br 113
(k 8 29 0xb29450aa21611642c4d89115651ca79352624ac4b962216a0893a960ee12d13252c9513651c2ea4e8698625651c9884b9620ab4349694926257aea1629483f85893a194428a526e5b89488596225c4d861ace244a394910749c42c9526e434790850f22749a92728e2544889b4bc1429195513e58ca3a7a0baae2534af92732a6349d9394c45c45792712e264a093b29a57c448ab4ac2bc752b24bc08b1d4a585793e20c344ab0d69893d11a224a888525aaa8588a51560674ac96aaa23c9504c92a8686192f10643430d2b53c2642aa429a226c968af0aa1645285293e2244689d1565b83a95937a61cb2881112234a094d26649c3289d0b14d4c28854dd111552762544696508b41ca190b28e1944294912243458c8321c1cc27a25657a4e2569188f0d655449d0d29a26c42c938a52dc25652a2214a26c9ea620a52863ca520ce52cab30c2dd5910e848428871452c4a713d0b110948d0b2b4548a3)
(br 133
(br 131
(br 104
(k 1 1 0x151)
(br 88
(k 5 15 0x6144d9410a2a5659c3a94a51c9697512255426c27ca53246549515954c498cf)
(k 8 33 0xa14a4a50ba35c358790a1594ba9691365c4439492962925c94704785a53f2664b4a794928a0eeb1a525c4c310e24c31c20d2b0fe21c478a90ba1c4b88a12e41869487f264a39465540c32462e4aa88328ca58cd10e2149f5641654a452946648cf0c3099186554a68cd1362944093e62894965129284438b912656891031cc3082324a311311e5287f12213e568548f612d28c9b10618ea58930a122656ca79472761b4a591618eac889a46152ae8870ad33ca495550415a18a4fa7e21c31cb9454011c918890b214ca50c33152b28e274508934b44ec9f0c552caaa825ec31d492ba132b897d0e2132ac8870c733c4689119a28222c918831265692a18ea98998a12923144994729621c3145c88d2e6254a59551224f8604ab971266949490f252cc928a1869681720ea5094661aa212d29225aa892922a1226286f1065189d19e1e44394b2650d)))
(br 137
(br 136
(k 7 28 0x19a5c44c9311512e463a565ccb72be21cab94b19e09d2dc3a867192224c285d0b759432a5a0c72dd2f0a596e9989894a18314a958992e657c9793319eb189595f35c478999262442624d50d06f28c5c8868c655c6b94106531c25a5199219218e9594a33cc30c30332966389114a3243198a0d74acb18c72be21caa8cf13a5c4950b714a62c9996311e57c4389112628c679621262149897718e57c9d92f16221cab94b2b2254d1)
(br 152
(k 7 25 0x83041a6a4acd709a94a4ac688831525693b0e21f422c9508b1ec35c688a92844b8299510d624ca311e0aaade63cb585b8ce69c6ad3f0fa4cc96a56274be94b03e96eb9850ac261826a6896e434549515644ad5f03b8b74acbe87b0e64ecac88711e24c548ad2c44ac508a52441529d8d12e428cc5043a6a4b4a893f0ca174348670f6264b98771722dc868d112267831da712b6449988318a2b45c89594a16eac85b92b3445488712b4349b)
(br 160
(k 8 26 0xca8d110e164a7b3a9a93b0cd454b684c92d0de55c4393b29625c4992322ca188f1ae57c4a863843a6a264498831a730cb69332be334a50c316e254b112b18e5485d45c4c331c6b8ad11a2c49995d19a3459105b8c335d7914316726c9198b2f223c408d126630c5899e045a6a618ad24412b2dc5894f1060ce4595328656467a6a48c4d53f2ae57c9d93355435c6398a0baada6752d2465e4588a911554c328850a92946284c92b4bc28d33322554c9)
(k 8 28 0x5ccc5a562a2868930c098e3343e8892ca62499aaa26a2c8a2b2212b544d70a15e420c544c90da4cc668d70ca215710aca5a14a28535584308b12dc4883a92a27e4340192a2605551d4338590c620c1d4a11ae0ea5285199e9a8aa8a35e433c4355924428a6395f2861b45890d3240a3162a8a6a69c6785098e14a64971584c30b73140b7106a888718633c529611ae9a972123604b08b91ae4cc2e4914541926395a1ae324628850b1244a90102959952f29a9772be2caa295729e52ca193f25e555510a10b95647115118668ca594f2f26c420991324628611621ae549810958c74d5611634556905b97915a50c48a6a33cd1))))
(br 134
(br 107
(k 7 28 0x4c4b928a12aa8897a9a186ac8958f6614b08770fe22ca594922a4a42e48f0f221ca784b49889598625a888872e44c8731064f8429520ab52cc90b954c30c4e8b3a5a25ac78532561dc30c6313e1923995111620ca987910e4d825a8892929a524a8945262454ad8c331c930cd25e62861c988468815454b25e2668883ca56454b7)
(k 8 25 0x28e2a4968a38652ac2085591248c9792710e11633c9787b14328c358ab2e428c7714322a68848d435cc3149318e2dc52cc382dcb91923c8648d621c26a938c928a2844bcab0d660cba94b2c254499aaa26a325430aea2249ca8875192a3831d5b25445459d29262314a386f0c6254c388724e31ca30b909f4a52d032a5249ca926c19a2e44d4b75449f9272ba2a4aa87728a4b44d855a6253446831c6284c49a8971d5295a4448950995544889a87748c18a94abe252418639561325485b8452e42bea6929234a31692ba4fd2f04b4c32542aca30ee04199a5cc9918e5b88d122186628d10f219513a0b44d86f1562a86d12e0e4b284518a214b99290d217446972172af8aaa5e8880cd4fd6528625d292a6554a292f3252b))
(br 149
(br 102
(br 84
(k 5 19 0x2dc2465b946654a68c726a1065584093e2c41a8a14a45289518a5d4d4985)
(k 8 24 0xad284419355942dca5172948a1b4a0ce86b5a5292825ccb8a8a0974a44d4c717cba84198a55413e30c671512525b84a48317c4d4c70c31f457c4193f28c879330835142e54724eb0827e51a52544b39332c65cca990f2be2c2aa9271dc3244d4b91612b4628b72a66b83986b1411466194f35243c918770752b49504196e164448a11553144a8518b70ee5bc3895a132b88b90ba98e594429551ad49cd48711722dc4594714a558284ab35d0902856510650c9993b35a5289919215aaa8aaaba6d4d2846aea14aa283aae22e458b221b118a0d6638771724d5292e25544a87d5342c21554d5732d226a5284c96248cb295f192a8b0a142504568b1132534d10c52be14d0b74a483146504c30956443d85f0e20d655830c5b8d6638b117219b03e5c43889112ab385f28e31c4b8ab2be2c45c91618e4d45c95316e18cd704ccab2dc4f8b134511))
(br 151
(k 8 30 0x13e0f26b8518ee14a58caa9731ae6285196e0550aeac64c4670ad86f13e6b9494244256910916c3c9511cc238cd9552222743493127e5a5af08489529a10a94935292212d793f2ac5195550c26c3989f0de5285bcab25c3b85187705e29423828d932b64fc9b12e5b8518fa16e6286b8a308e14c7b1431365c98e13f4c4146218b10f6525292a44d4628750e62044a86b94a318558138b605c2f8570ce51c53c9708e5cd870d71461ae5bcb992e11c25d4316215b1ccb185cb5e2445184327e18c4b9562a22229f94328a535550ab086a383b8d717c2ac37b0e13e3383b8fe12e5b8518952aa514a196f27e2ac379366185742dd351864d909162324555112762ce949832c61fc3d8a943c18e0ea9894d2b62a49f8ee254c384729e17c55a4613f2a265c9b2124442f87b16e48cd1)
(br 88
(k 7 21 0x9f0c30ea4d9532be4449d8619022ac9389888889b1cc5553332e22ca99872461534c44593f28258c3f9232dcd11674a41d48899226259c4ca8a24e5281b4c31364cc409271dc1041593324e2644085ba5217c5595f28c26c9d8992662ac518ad0ab2e42f92e0fa5481fc4b85b0e62a44893625a4595324650ca28670f61362a44b9564ec950d10c361c9d8b92865cc50c9724e28d47)
(br 81
(k 8 31 0x1670ea27c1398e164998b90a61ecb70661fc324c190648caf84f8b92ac324ad12e0e6a785c89b1322aca504495625c2b8b914a48c4c8be18c4a41025c96e306638c51362444b5312a40a520c9885313215cb722c59c5592a06f31c5599b30e156254a097b2c65149a8591221744f89918a1fd670e60dc1992316e25ca798611628a2a69895218ecd862a524d420cad17209c3f854abe254618ee0c71bc58c27ace1fc1b83310648c4bb3e51c294a28c92765242f89b0ae26428a4f86507528a528c927617c4d8972dc4685b9562ce56859c9f30c12e6192a19207527c97186a384c4c52a4106b3a6a0ee14c4e8c51520fa2c8549922e4324ad0b90b64f83babe08d2b4ab31d75)
(k 8 28 0xb3a6a5acaf98929a4445086f0ae1ec93899167023509073262889832ac408971426383513a6acd70c314c07350c4c8c3069186a684254364c449470de25c488a092d2b4939564d8630d74cca99230fe046a82639493065448487b31254c8892327c1a522c559862442b9830de49c1749713e116b184f95a156399532660e42ac531421ec9194a12e0f663983142244c50c31322b44f8a113a0fc77049c4084912214c559865285f0ae60c4f86192e1561fca10ce3444e8ad20c444bf89a8408c21ae88859cab60c9198e15c3f86192e1865088335654c3b8c55c4294a9)))))
(k 8 29 0xb94448f0c3454558ad25e17258861ab6222678559110ae2a4c39772964bc3b8cf344938b718e12931c5b868a2a22a22a30cb72844a4871221564a894a9a14325254c2ac9f13a63933296a08a3063a52528a590f33c14a9a8ada1e5c85352f31414327c458cf26643c51a5256ca915929a4a454a4e4b410610e2e4d12ee24c4589728e2946192f53c4a891156314518c7444167344999530e65644d46d12a8a87722256c4e8912ee286678c314625c2661cca8967344b71522669492d0d149cc89624d82529796128e618ad29e5645589a93e25262850d292a459d2d0558ea8a83c8a510e4b44195f2b64ec62a2225e5b9332a66b923)))))
(br 97
(br 149
(br 99
(br 92
(k 7 18 0x13e27427441c6b94a1c4468f226a2ca429020592944690d13e27a9ab2a14f1e43e89b1420fc428aa15b2844089b0a127d850a51350fc88aea29a464888771115952f0d713e288b883c94a32859c6b93126a25d1144c22ea683f0a24445d052a2227c41d29009214a314d08d44555)
(br 91
(k 7 24 0x5d12f1232624bd1323245d5b09b28c20d8300dab603887827ca112926aca8692da5141f894a62a58af8ee49c3251921202b28498a2622e9e842881184518cd1ac45ca509910d22650894a7a27acb8cd06b28c44ca50cd4248c8ae0a22ce2855b11365c2843f10a524af94d06b4a452d1703aa264e864b1626a20d311131062b927232a08b79830a30a2358a54442942824c90644c7f)
(br 82
(k 7 26 0xa156c2b8953061fcc5a26139142898fa57ca68972924c49487b28624625d0922212e22c839492e657c408a10ae1ec4d9ae2229385087d22613c2f9630a652cad86711360c3f9110e60ad1713108b0ae06c299ae19c3989b43c26c3f8a59ae4f811a88936a3825511142424ab)
(br 62
(k 4 9 0x14d12a2643b96f10249c89923)
(br 63
(k 4 9 0x8a4c93100e27a20c9d0ea2041f92f)
(k 8 29 0x8d28c429421645b4810ba11a3490f1ac56c1b00fc6b274969090464f4b186111c4bc670558d645c3792321e1e42f9071cc1ac348f62b6458970ee1132845711311735c4e9071364c83a85513a2acaf91729219c8785ed1720ea0ade0952de48c8c9564f8518338d60e61dc3d86f12e22cc185921e4aa222120ab1ac95050c951ac810ae2644b83a8ee41ccd0274c18d64d8b784245528c429420d60d89711956c1149f3240a32ca514838792746b19a15c4244289f12e4bc4694927a2649a94522e43ca114b22e4249e9191324bd5b4a42ea58d5b24e27445d3d22260c58d6738e4a42225fc08d5b1ad4b1322220d6b193114219c8b89b2864a4a58475bc0988b0364182544b89b25e0dc6685d2ac1463248b89709735c3c8be60c9e92f19a1742c8375cc2586cc830f62786b8de19c20c9f0951021bdab09515d470a38559364c89693a2a24085109556c28c8d09d45cb2851a521466484c8ee19c43))))))
(br 134
(br 136
(k 7 28 0x53446ace2649995b25260c4e88b08e14c4184930e4bc614ab0a324e53ccd1331464b8b3a8e1062f85705599a3384a84a95e22d1706322e60c1dc9944c244b98ab0de6b84d84f9925d413a408771362bcc512f08e4c84da6a1324185192e10a6696e1ae12445869d4b18a61ca996e0fc948a5ace4bc49cb38de45c4185188d22e35c62a2608528c970a318a2e82c6979470be20c8b88b25ab38a32acb9)
(br 137
(k 6 17 0x96a6ab895110226a16e1f95d3222849915f234b5846aca102c1857b2a69c4d44696512a6b8b90a226ac4917)
(br 100
(k 6 16 0x948c523220c5948d1565842dc4e8c51321c5670a2b025c5750a328a08113a3a94713e22cc2a52508195452445bc8c8ba132424af19a2caaa81ad550e2334948450ca5c539)
(k 8 31 0x28c1351ad4b2844c46d0d216f274228910d24b48b92a2042dc4084aaa21f448989035d8b2465c43886512a66caa989286a896f13a41c51c9b25a519320ab544b7841135142518812b61a498b020912542e98932a5c4c888b0fa2ce45ca389712241c992bc28cc28338ba876a899a27228626233a6a62446a5e12f2b6116a58693024e457a6a2342049791725a1f4a12aa21420ccd5a43341429a8390d25d49522e654b8931296b086688d2da25aa587d59412e285513142960d4349314d4b92121728c83a8a10628d6978cd92f1dc3149788a266cf8518aa1944cd851674d40948d0a88a12dc1b8470ae16e458712c64fca38970b935c2dc830a31dc5947d1651ae654ae897424595610a14c42e4690451026285c95615b5952f52c19c8b90716707d13625ca31d428c770755b427c550ca29a979316442749a95e146284cd06b26a0a35b4848cd314988af26529))))
(br 139
(br 59
(k 8 24 0x9484185096208b2943a8951452c4408361425b85095ead83a89615b4a47d02548b56c9388625cc5852c8312e2dcc513e16e2269188327a116a58ae92e10c4faca13d222424b9ab627cd704b8792525085937e1d4248b916e2145d4a28b10ea5785b99a2723e83325a076154d39630fa258afa2635ca5a6601759f33a4e4b49291022e43b28425cb107b3341984f96e2e61cd6707b5ec20c4ba9612e898578ae35d6f019ca522c2b997102214398591720facf88324e3144f9732de25c7f05b94244c889630e63343d87f07f27a1540f8470ea2849f1220a122c489622be244af0b12546b)
(br 137
(k 6 24 0x8c8fa272889161c4649350d72e42c8631321169e8c514225cb986490257c12e458672724b417c7f0c60ad410974cc2856f0b712a2e43f9530a6574b98c51ae3689c94116e2e422d6718a1b48c90611641caf)
(k 8 30 0xaf5d44c91131a60c950fe59ca395b0f630a1e45f12e2e4338b716711612e2bc950b91e49489ca222222e45f0953153d04594a1163c8750da0be1fc4b92a2745b8c511112a4088e14d2547d1292de162578910a119c2844a9020862bcc188b27c3c87b10a1fc52c2849f09d22cb707f16e2442bca120c1162dc4fa965c841805cab27c338558be13e5b84a8ca2865c832aca16e42a7a32e05cacea593332e584338751322846689127c4a97f3146b01424b962238cd2ce214b485895f1f4b986507d14c198af05748c2c4710af1ac1425293e3062bc4f90613e204948cd3144f4b941c14d1429e96325256cb391652c4281f13a1f43886d2ca3140c84d0661ac5c85c9025cc5cc730a10a14f4156b397241c9f0ce0c21f45c933222284b70a112a4a4388c52661cc1acb943cd7)))
(br 69
(br 136
(k 7 28 0x16529a2156708e5049e9b334e5ecc5841b064fc2e46706709914b274b710a17466891083294588af56c3363b8de0ba558238b143c4c54f02641455b3565044094a1463585ca6a0aa2ad551ab2ca9686691313228d830f6b384da9e3f84d8860864b84b8ae07f2941acb913615c518ab17c20c89b6e08e0f24b84e90614a2b8ab15ea38318ab08325c950b90b925a5599b0fa53c4b91316e43cd7)
(br 163
(k 4 14 0x1c45c88315e33450931023514529072aa5d49a93d)
(br 107
(k 7 23 0x6ad2952c42935132284529092a6504df9970b925a19c5083249d4655f0b91bc44c971652265344ba7a15f44c9e8990a54a44b87113687832e3ba261d44e871136132359873361f45086d2ea1e4b194929a53d5b052a268389a8dea1e4a8ab)
(k 8 27 0x18513944c59d351dca099b25a5345598330e0c62b82448486f59c648811722144e89f1366dc5598730615d1910950c57c4c9291628782c4a78b94d4879291ab2b69e889b4e26a3b94d15b504db8cd37e0b2962b3a322aca4857212339230b28d62e4648af13e3340311ac755d4a2897132294172919533065151327a4d4a0894a620762c82b8b912e29465d3115e418af93f11353d5511306662c419a50da4f56714b3562e45287f42459c9f94513544c849360a214a3e9551365142c4750b0a26b29632922aa0224d9495042754d12e4a55b2dc2ce465290ee25431887a9a284518ab24628618c5717c5042b63e9450a28ae2e2ad88112a44cba9b10fa1e4a148cb48a2aaa282b38a0a7e524a18358a4ab6254baa124b507))))
(br 74
(k 8 26 0xaf0518d72b61749e88330626c34a6a1064c89e933272504c189916f16f0ed6720e5288d09b07f1dc8393d06b57ca296232e2c46bb0a1f51329212e8c83a91929e60c999351ae2654d28e0b111cab07d2324c49a92d49c4f4b78ab24684827ca51562624b8912aa2ce9383194d06f2acaa8558721b42b83993e6b82387d33449c2f8d609919a1641f927306534a50d66284b93a063314669412aa2644695e12e58a2212d1369a91129a61cb398313a27c4c83b24e1ad0f)
(k 8 36 0xcd01024e96e0f40f8cd0e63586d0ea1bc4298a27e4189b0991dc3883e9221025c8a11192bc558a50b58d68783348792f1ae1dc52885136284b70d71e42e95315628d6f12d4d41561bc3ba5204d972b3a1e338948a59091ac3795326a20c338ae04e2828ca4e25e14a1dc5ca121f435c628b94644318716f35c9707707f081274cb98709e1cc8786f08e2bc488250e219c2753d0ba334c511a0c69a88514a13f0d61e4b70e62742785d20c0ac5b93615e218334c51362143883b9464c85187715c154528710fa314a788110a2641ad2f3366b8b3835936558cb98716f35c970a349d1102dd0f13a13ca590649c4d85c8d62bc49ca31ae51455a660c60ac3689914a5d4999670ae19c37828d19222a584da7a1725083a8ba2ac25c8319a2bc93a8e24e61c3589728e554b9a0e0b9314aa94f26a294428cd27a2645ad0f14235650d0702b13a1fc830862ad23))))))
(br 137
(br 134
(k 7 25 0x1510a34bc4bd3515e2468b85447115e96828d3516e5089a8d716e654c19a731e5dc979912d645d3311519e5c85445bae262c288b93125e4d399530656cb59530bcaa24695922a33c50d172d2c0828c4d8b74d442995312204acac208d5448a88525e2845c9175944b41555512a28c488b992d4bc35d1719e0ee5796112d3251106b86ba6a5188319e0ee578850d72742745309943c5086797258531)
(br 99
(k 8 21 0xa5826c289170d7504a504332435852a220a535cb90752052d06b9468c89aa2a1921369ca5e12e4e464ab60ea1165286319e1f44d8b92229889689926224c378471161fc679832b64555507702f942324a08992de33c3786d0e20ee52ca32d69c87f2620ea24ca08670feaaa460cf4d48316526a254aa95d2f64549e92f31648ca586b20a5648c88343c1ac3254b2f65ac4288d0474bcad84c9151554d4a086b4c430a4ea321069183f93129418cb906b45cb7)
(br 181
(k 1 0 0x0)
(br 135
(k 2 2 0x5dc22cd7)
(k 8 34 0xa552c2de528f633c3189319a23c4c89d0972c429e3d8760b6b38bd8c2a2a4581d4a31ae3589988b12e50cc39310f228c4e9751324d833d5b2bc16c59dbd06e274aa89b0d64189889148c4d40bfaae8c8673361b4a99430974fd392c44c858942172528338338bca7e4f4cd8c2a960ce4ea7233c2547f2de56c6285897291852848cc3b169c90620e2e43d8b14b428a246529166489a902141296444ac86b4d4444649352b25052d35c2e41d44186b94a13f56d35192458a110225c3d96e15b22cb995301ec6b2449ca462729695e171464be9691326bcc19112ce54cb99592824f43895f25a116a58529723144e48313918c2e46d0c91065b8a5ade35c106a588f4d4324af16566c2b09c95b1ec4197f1920aca592d1ae9984e84ccd71425b8960af0ee4d43697348ccd96f2661795ecd5a7e2462843e94556c504d70c64b416245a963141535ec8b0d756ca089925a52c5087525422c8116d17)))))
(br 145
(k 7 32 0xb95745190916e454a58ab23227203b9222c2508452c44c92913a2725292d2821229e8c71022b62bc9516320c62841972838b71392ac4f42ac8b324a5a2e18e9f883aaa11750c4a8ac95e58c3b8b91332865192f4344354f14b4d49889ea1e14627a45c8686b0ab464578b7126419330ee5ec9f)
(br 161
(br 134
(k 7 24 0x4a90655951262244a38c50a332449d3321e1365651506545c2e894865334254518cd46412a174519563349f08b89f32e25c648a30d6558a612a234af133033992558584ab2845785588d2544a48b0a326c1949923c31ca3a9e2964d4428590ce43ca78411351744197212218e4f8b924e204cb85089689e23846a1e09c2f8974bc254136cd9465ad07)
(k 8 36 0x20ca38c282c54b12e254a297b1728ca725643697313d49c11e35a6613d0834ccab1722949f08b1044644f8a6094916559330da56c5789614722c4fa6a156232948752665cc5c93517c156a58b120452c5b45c1e49a9052f65445190935ca78b0823282a721924e44f94918a9489490220a998d745c2c5350c913e50827d3d29284835d29544aaa7e26a9692f08b117142464a09564a4cd97b1025251504e4ad8d708b20c4fa521748284b19e1ac22caf12a6bc99a2e4b45197324e8386b89995941d6b0464b114a35c999350b68ba1e26aa984f42ad194fc5290910652c464d71022744587f1462c42394712e43c9b14b1190a55c4a99392fe4b4a094d24e51c8793e9882e4514b293a8c9550fa2828a8cd12a0d68b8a126a1729889a8ea13d49c4fd1525253c3e93222e5282952917b12e5197341c2f65294b0be45c8a88d2721746686b2b2204b28c917b35c8c98b43cc7))
(k 8 31 0x88a620a0a2e54d3d29627a4d4db95328e60ca294d3365ecaf9592925053f09f274b19511114b427d4f13d5acd720a5549482828289d2e6ad8b10c622ebd8a329e26c9e95127255496a0e2b64089789736e5dc359632fe2aca385d0a32be2745583ba962524088522a6b89489f60c4b48892a20c5d51712912a838af11522e66a1a21a4b49889122a13e3c9410ab09f4f44b9af3362041ad4b25a174a0a221ae4a89492d22e4c4a09423345783350d13e839050952c46d0979072624f4b1ab69384bc478834350f)))))
(br 137
(br 81
(br 134
(k 6 19 0x11119e5c40775bcaf11a5e48a87f59c9893512e31c6b95110224c5c84c55325e31c3d89b13510a5c89a99e153544265110ca584a28893348a8449922a42344c9425b8c5)
(br 153
(k 5 24 0x429525643d92f0e2284488751022569a9052222c42a4c519226a9c81f0aa1e44e9511372bc4d4b9)
(br 138
(k 5 15 0x1352b42c8c910226a668911321ec3c96318a2e4578b1)
(br 63
(k 6 21 0x289622343789707a20c2dca508b35c4d86b85babe2e4a904acd72dc990cd2b43347505ca96bc96f0753142dc9310e4142a4cf)
(k 8 31 0x324548549ae12d6aca199511a152af8d590a1d4ae959132544888b12aa1928293109b1629a83b81d48b334ad1412bc6b0d724c27e9e99e2824d49caf20570c62b44ec8513224c9a9314fc67ade1160889169a95510a3597213f1acc50628d71724144894b2762c46489b2a44b44d8c55bc4fccf1025448894a1ae162324958af0a29165ac35d2b2dd9711e26c4c466ade126628cf54c2346688b0b79ae2b4b087d152959791024a88896f08b1d42d84b29626c1381b0b72761023a93d2de3582b8c927a594a98950b63143f12d2b44ac9c8de17112e2b835d7122c0d9a705f4ec4d94a16f0ae9d8b72323189d8a92343250506b0d715d2f02c8d715c4684b10626c978b72824385b8831924c8314a50de1162992616e06b2dd2d0a52b42b53109f9364b85309895a2649c8a94d42b48311a0969185b33cc7)))))
(br 88
(k 8 31 0x649372bc368674eca0a56454828872de1fc52caa99e5e4a1843c568872553113241c978a11264cc9b0b208b2b44687d28a1dc43c2728a92f2560ce564b759c2da5643088b27621c368994e47d0b92b24ac3d07d12c4558507510f26a27571222504ac8934c416e33a8a0f222c4995a03b43c5693f2ee55c4586750c1f41acaf1161fc499420d221e4e53528a454498ad0af2842504595e1f4469330cf274c287f0af19c5526c1fc33c958ea15cab90713921c5687b1164a822caf58c829a216e6682745793619e6496325622c2c8b719a5484d49684b17222c509071924d864a564082bcd145c26c8f)
(br 69
(k 8 29 0x6b1653248a840a6a0c931c8d0de1923a86490e4c40bca51222842dc6495a04511a6495e12e3257720a02398e28457aa6256469320c71024d4a59712dc4390506608131c9a8d64dd4108a9324149b9852321f41acad3440ad264469a241c4885f14249810c9686b192454b088112613526cd12dc50a1a0ad31c7f0d115c3d82b4d118e6686392a16e31d1706b0cd15a4990f106204a90a908d2b6a0875232434a88891022448890522a1c43e89514231cd7)
(br 104
(k 8 37 0x12e04c57f1124cca190726e15c869264bcaf264b183a8f21f41365692a16e2c84ca1e1fc1d415a43d350ca1b43e96e224b198e2b2b28851654ac2e84e4569410aa58c1cca123214c4b87f2dc8d12b4441d45b0990fa4444699a04c93526c9985d2461323584cb161326696b0994ac449652dc214a106615c4ac8d0b6254830b708526c7b09b2740b72642dc6727626c9312a2748784995e1ec2e92b2a42644dc9b20e15c418ad24450424c9920411a679722b631c4a89726e4bc2d9432f62642c25b9364ed05)
(br 77
(br 74
(k 5 17 0x838aa88314a18e18e9a93320e21c8c95a67843a5e4ac504c511a20454d111114344887b)
(br 82
(k 6 18 0x6484f42b55b152a095108e43c4981d4471424c4b8a722728385b8fa1728890510f0ea4c48884315221c828933144acc931c99883)
(k 8 28 0x1110ea0ca23c4184d25a2743e8871391524dc888874345b88a9025444299216eae8b08af4d4554878811b454ca104ac5c53907a4c50d1b44350f10a244568652765c84d43a93d2ba54c8a96e0ea9690d0a120c27539050a82368a2a0e14127260d2b25a4644288210a52c67883444142a2951222604990690d65741a95515a434509155b44ac7d0a2a72548a08ad1924348887128621454ab209915a1d4bb90f0ce1f4508332dc54a6208d2a69a885262454b915130e192d58219322b4989412220d64b96f0852a42da5e6380b7324878990c910d2f2962728c99731c678912a64dc579334142e47f04198e4b43387d2b21e46489585e18ecb86393a13d2625b9422569990f20a5bc488a910d2bc3f98a00ee9790525a4541ea1e20c30965066224b08a1135234c71394445784c9113148c93313921e9b897a825b8a91222b493)))
(k 8 33 0x2748d2322241ae9a91525a1549c8750f211a308972aa544869310812846b06b2b42a445c6b2629d83599e1f4b70c719e1d8065234a9142b28c725e4643c95112e6684ea222442b49510f3142b42ee258678d644448a9621ac48c51354bc5083b84d43296e50c368752b44488f1425544291512a54462a824c82824a8d62444788d18a578a088f0751dc5089112a4444c8f609925e0d64e4a92aa2965089ca762f61cc428831123344c9ae0fa8796e16e5786b98a2544895341433c638638a90be23cbf96315e20c8798a1dca501ae444c5294c708f2bc489550da2045b))))))
(br 71
(k 1 0 0x0)
(br 153
(k 7 32 0x14f08699a1a46884682dca35444e94952c2359f0b1a6a4f8a5111324435ad0d1504434af15a16e1426698f15e8b888866a1a284aa93133e6652712d0c928ca28a52ea21a3493924e344568af08d0b74a4b78a924e25ccd292c186888b992334988b914e49caa8a34f44448692a1613449684aa224a44895126251c648b9146554b113716e4344292727a274548c928e35c9b2464bc4dd0510d454ab0b71dc678a598a13d26227ca724c87907)
(br 145
(br 81
(k 8 29 0x18a868ad464378992725544987521245457806b3250d4dc8c93d2625b89517229458865d3727c26413e458b914aa198e1164a497881162684ce9812f2424aa9512c25ec4f97f19726e254578c73168ca0a26e29d7315d4ec29c9d886af69a863cc91ec4fc9a93115e55841aa609498a60c2985f2ca2850913a3066389112a5bc5794d15a2a4212b294518e1222144c9410fe6295525a2a42ad430c75bcc91191325384086295319a59450828509324b70c92bc28a2456529c20cab25e8684a4408a11325045499a2b42f827d195bc48829c5ba3221a1ccc71421c4569922bc8d02b8cd2dd3502a8ab4d4b909f18e4c49b94a15a29cb127a958ae81dc5715e25250c6b13223450ca90752841fc4c8432aa1c4c18a10d62b49c92a958a710e2045ec21264a568681ac9f14e284b10c71432c44a87f142458a984f9392a64f42187b4ac539192b221c868b12e44986393b33d07)
(k 8 27 0x8b8d150c3a88115227a33419a8b94b2861543a9351193452b1acbb95715119a424c71170b9142244498938d61ec833125dc2e48d4345945c89a99a4386690d4dc4f4a50c715a15b45c868a52fe2bd2b0f65dc9b92a1755949a87512abc863841a1a4d49baaa2824e4669552e2ac89a8c94bc6fc669414543348ba0a0af344a29551925888ca622f21624fc94a3228498840a1a232504b9863aba2c48d10d10d50d3514a1a28288696e10d4fcb989915a5fc5fd452aa4f4208b114a6484590916e464bf93115a22a9a90d08b3244aa6e0cd234334c929628ac2886aaa4d4988c492f264464a5935262264410cd2940c2234c714a4a8a5a5a12a5893d4aca7))
(br 132
(k 7 35 0x4a45281423226b92a67ccea824fc9694928e5549894317528c93813eaa92a45ca4a7a322ad8a0ae22eac188bb1213a174398a15945bc51a5e11a8c897a52132284a1b0a12f4a48ca8a28629c8894a638a0a9618528a5cc8314211720c3f8692045385094a26c514529114bc4455532411a26c9789913a638b9a62214528a10cd45c6b8a72dc1c46495e25210a5088d2ba2244c9192aa4b4578cd2622550d045aca28c42846a1a29497972095554d1)
(br 136
(k 8 29 0x850752643292f0e625c0811463593d28e419170ce22caa8731324bc238d723420c214b90d72647116510a1d4639121722144590d18e4b42f8811124bca703f9061725187304331c2ea46846a6a1466b90d1852144d49922e66ac610620451889262194539220449464f44f86710a4bcc72742242392f29420c5c95e16319a8693d1ae25c5198b0b91064281548d3442e4890852643a93114a2e83483d89931c27445a820ea868a0a2e2de9783693e6480e4388890ea60c4692f2f649c5cd9733a28c4194b0830aa265470cd10668c9694b0e2224c590d083264470a728e9898e146105550a618e1842a8813121ec428970a618e518892aa4bc9889114e3584193a17320c9892f14e6895b0c64a83381329e8510aa324c73264bc4e95b26e4e4368d106b2dc938e62bc5c9361a226ca38911160941a8b919229cb1)
(br 134
(k 7 22 0x3246b8a891a1352e4a326226a2849488513e4c43f85d15226cc71712623492f0830a350c5ca8e14ead86493210218e518d72624bc4589b14e5b84bc6b1362746b89f16506c65c2f0da22c218a716356c730a32bc56ca887328e688488a104197226450902324b98b8a324bccd0a2aa22869889123220495)
(k 8 28 0x19a06b089204a33243484f9221ae5c44f8cd504102a2aea106579171320ad3347514a2e29a8224569511222743488511a8c8e22522944f9722ca16359c6bade54469d8326e19a4b83f97222e3066ba8629418d350b1a329388bab62f6a383588ea58358a5a86514389394f41ac5ca5e0c71614d45d53d24ea09831175345180721b44598308651d191ae6391a2bc3895114a244950448c22864089109d3245c94e12a4bc5c93612a45c5c96219222c3351727a4bc1195944b89d1ac5695b1324a42a87514a4d49793d0a6638b2a4e54420cb913629cb70a0ade11a16209b2c4752b6ba9c53126d4b49493064e42456534a53420ca18b719a624a39a551431a32083675351352642869a8954f4d100bd734f42b6b98579624f42bd432ca1ec5c8851ac5cca19ae296a381548306a1d4528cd1fca10b112a98955))))))))))))
(br 138
(k 1 0 0x0)
(br 130
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 96
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 132
(br 131
(br 97
(k 6 19 0xa2ab60e2a88b709132cab89193e58ca188511e15e27d330cb1ec2949703a8f24d83189b196538264af19626c6704fa86458b5)
(br 100
(k 6 25 0x870c507f2c21ec444690e62224da7a15452d411274dc9997112748c4f51725a5b93b0ea56c28ccb0ca2440ad28d112c24fc319172462849394a14647c938a507e18cb088721a45c91891102284950aa95a28ca7)
(k 8 33 0x8e8504a484b53727e8e95e26c498791161fccb0a325c1d48f0cb282b1816d1d51c5548e8f61c4428810a32821446295112e2542c96a16a4744b04c98a9e85a8ce2344e84b8246a59962842852927e4b49988d13a578851322d42244448d0fa1bc348791022144c89d14258c2a93f12c28c7b09ba9647c3789d22e4b4b18970f6b686593614aa188b27c32c831672be568514569232824b54b2ba4cc4b88b0aa58ca18855642945a9a213752c51452c4c94a578b513a0c54fd5d0af5bc4744f54b23e4b82d8cb1cc9992713327e49ca69372526888b89e93724e4b4949170b620d1d2ce23a5a9a6023a528c51fc4fcaf18cbf88d0a22d44c8730b62754b5ec4f4628f609ea3e14291a9645ca19412520fe9383f91f2864a48b97b58c5647b13a438a688892332ca08b5155154ad0a193d26e1dc9fa3a20ca30c526cb709191d2949109f99628ca7)))
(br 136
(br 98
(br 147
(k 3 7 0x2b2a594715e294a189b)
(br 139
(k 3 4 0x9716e1fc254ab)
(br 105
(k 5 19 0x9f2f632cab9569b9672a61f4419470992fc28ca52a250427d3b18342cb2889)
(br 152
(k 6 12 0x27c42c234bf1261f442a9615e0d65b96709728c4395731a2aea38674f417ed293d07d51cd98a5abe56ccb855a162be998ee08f4cd65)
(k 8 35 0x5c460c2aaa589f2ce1ecbb96b2a68f94656c859a918d12e07328c8513a9589518651c1064742caaa4f41e89d2941544e97e2aace8b1b2227abc84b84755527a2645ac9d0da1d485a96b689589596eb7857d4b5842f2a899d0932de2fc3e84387a19c4795f28eaa98519714b2356d151584c683893a56c3a95e25613eb09812e234abca6615e05c49f28c5ba3a2fcde98d2de44869044a3a4389d12a09f4cd3d56425c1544285549ea3ea598d09f274a994608911a23c4b8612f6634a9b4a5795b13353c4f46d2c242d7d038a5658c339611921d4b895913d51d7508e84f82ac852dc5297552ca3a56256b889d0ea21c85aca0c90b21444e8a79372acc8a7a2243a8872caa089994b2aa4dc4e979286504b0ad217552c2099f352644c19592a659c52d3d2d24acb793310a9d89e96b21654d57)))))
(br 100
(k 8 22 0x3695627a28ca59170e64a8a1a661f44e85594a29631804b55c439372543f95632c8b87d14a4f8cb89526c4f45949988b2ac2891730c21c8d0952ca32a569371651e52709b91727a2aa9591f254458988ca0e2594a691f0fa634ae89d2eaab84a91a5f8bd8518fe1dc4b9bd0e653c23ccb127644286a5aca2ca999410875d4468989363a8ae88d0e2079255270da15a4e95b07a1a43e8611220fe428a5aea5942d89b2de0fe61ace27a25658c3e94f26e4a895aca0fe519552ea1844694e2965545553d085234b7)
(k 8 32 0x13e07f2942ac8b15925649caf0632fcc312719c2fc478731942949b15511e538418af0ce228528aa24e254458f6296554a311a15e27c1548d2b422c578911462342fd0b5d43a80a360c5f8ab554d098515e9b97531a17ead96527a53ccb95d30e54427c5795114a50498a3e23abb87715f2a22952b14e14e59c9dade42c8b9961160fe5290a0fe2fc85885a4e1c44684e9364ecaa95914d2ac294d106892a5784a95a1ac438a30ea4b8968a58af0af4b4a8a6e654338650ee5645f896aea42cb29172ae25ca393324e234429a608725c6996725a2bcb29270a592d2de49caf08734420c358c325c4f4d313e2568b84d86b4cca508527449c8e94627a4cc5188d2ea59495ab22fcb7)))
(br 101
(br 105
(k 7 21 0x3148702795628c9f30e23cb386716f1412925d4b7aaa578b78ab90aac89b94324426e21cab14a65ca79872a25d51d0a69568589b8c545c2944395321611444867282564b70a121a9688b8b715e4753d11d2d42769e90609f2ac5b95325a20c5a93d22e9883988313e574bf)
(br 87
(k 7 17 0x2a2555572fe5ac575372824f42aa3f89d98a2aa30a3e2a2a6816e8fa965693f04d8d898a2dc2548fb122b4af94552c5355b010a96918aea7e13230a5213247c2b4b71cc0d6528c50b54fc918bf47413e5643a93b29254433ac22de4b49527a296ba83b9462969b8bf14e1cd2b)
(k 8 33 0x2dc11215a4c8a11365145dcb51fcc38568ba5fcaba962541fc5715d1bc528ae815a458c54dc5598752c1fd5712a4f80249b64cba8324b715664c488a51dc1325b8ab1222945b0770ab1fc4f82b95a5181f40c52dc568b54fd4b14226c488fe23c2b44732615c2d4a559c5c51714e11f32423ea191d0ee24452cad136518aaab61369d855a1616c214a514515647486ac613eb392313245c538b721c23e61d4b05298a2d450c4c4a32b4c38c34dc61d7511f23c1469b93b246b591714e2dda504f8ab12a5a43ba962d4a287a0c918a18a3b946174498c304390b1065d48b956358792ce23a5b895077294458c212d0b8a5a919414fca490b2fe5d49d94d23e4f48b95714321d6f05190e1fc5a87722e5bc618b727a29c7308587728c438a716e5f89e8a32b22d44382b55d13c5f87307f22c67)))
(br 91
(br 171
(k 7 23 0x326b190b0aa89895d14aa592d4a4ba965051aaa5d50b27e216a28a5a462a2ac868a9a296296259634f44cd0d12345c9f10e13329621c918af26e2d4d127e12c8595a1462bc4e8b52de13c9f8851a625cab0bf13d2b5270a598a23e9e90d2a22aca6855117514408ad13329612d750a35541552d0ad42cc9)
(br 87
(k 1 1 0x145)
(br 161
(k 8 30 0x2144b9a259c538228a51e425cc30b642c4d8ab0a11fc0f24f9320d64e82d87f2d412e9e84b84346b27c55a9648cc513d25a938698aa98a49c5597e0c30f24b8bf0fe34c5590b136338174514d2a5207f4a49889926e19c4e95d5c4c506a1543155f29a1144ac4c885112534b50c2204144a125a49c558a51a626ca310e10a27c0fe509750a69a2a2a961425353d2e2112a8893ace1c410e408712641fc4f40f4a125cd08a5b0259c438cea4e3423098a0a29422c8ab112564a688114e26cba89928c264bf0d11452845197107a25c5585197e5aa3a10a674388532e252452d752da57491868a3a2741747f16a4b49893f28256865ca10a11b4478468f218a0a85084a5c4a68350aa0c42148b8790f621c8108a42c22e429561f45f89b14e0e25684297127c0ba428731022844392718c29a508318f227c5f84915a50436881274c9)
(k 6 16 0xd69e8731561554a48f92752c3386488524e1f44c94610a4757105d09928c9f08527ab189391727447cbf07d14b2fcb50d313727d0b14510e6884cc8524e2d4ad))))
(k 8 33 0x4481d4c90ca2088b0fe4742661d43888f8c95c43c93f50c5043991d27a3f84a8ca141325272b42b4850c95442ac8f0fa049c85a86518692fc238630fe2149102c8ad122505433021fc8d05692732417cc50c521c3e85faaa988244850be1925f8732821f4a68a20bf3246109520449c9b0c503393e3244188b11e2043488d28a18c2387722e21cbf12e4e80c914d430e64ac3088d0de25ca99611164fc2289b0fa1dca30ba1e44a942058cbf33e19c489972ce1e44787f10e5ecab93f0c220450a8651926142184628912941271464fc4788d254c289314a5694e04f8972ae11c8b90b2ba5ec2d8631162549386910e5bc1e97e26c3f87310aa187514a4c88e8a11124349892d2ce22c4885f89b90e574488a525a4f9a613710218aa09332de4fc4d85fa6223a6988f22e1469384094aa18698939562643b8970d32fc41aae2845396a2bc688c3)))))
(br 147
(br 131
(k 8 25 0x5b8bd56c2c29d89da5e4f4a8a720d6588970c294516ab088714a644595112a22849b05b8b6ca89e9112444b5792820f22542c84a96312c4f5ab0955ec278b50ea23c5884a92e1acc309c93314e5842597a25ca893d16e5058b0574b70e62f64ba724bcc589114e1fc9d8a31ec16e9f9492822544b84b9865649d92f42c34c4894927a5045951152c11e2544b8b70a55145b16a2c45346b0b742c2d52f08352cd10a510b4a49d8a314e13b2f45ba7226c9e92d16a1ecad18a0b168c29d5932a66ca986192e4bc4387f3162b42dcd10d113630c5897a1a26985655b25e6c4d19950ea30c9e8c51625782dcd317a29c6887912e2726185d2d42bcc592d2a25ccb18d328c26c5187f12e2bca88d12c635897897a922d4b492d15a12c589590d1514c29a31363149ea968e8a08a70fa18c2c49b21a14e548550ea14e5e8c508698a4e4b70b72145ec4da3a14e0f25b81447b2c44d86730cc9)
(br 136
(br 134
(k 7 18 0x8f23a2c413a5f8951432c45a54d30cae830c953242549aa660992fc750c32f451ca198529a8b84791715469858935344594518952142545b8bf11e1d44d8d315e65c4388eaf24bca389988f28c30cc90ab45cc517d30e45cae8c917a34539)
(br 151
(k 4 10 0x968952c256c279332823443b91d)
(br 143
(k 7 18 0x58d672ac2fcb715a17e30c990ad156518bd0f217eae8850a897a30ca50c32da589331670ab55ca694328e688a68c518612a9c9310f22b4bc8871a22c4a0ab218a15ec897915a29a998a68ea15ada83190a344d497b262a585293518a3451d)
(k 8 27 0x2f423c3f8b710e34c574d117a5344c88e8b12940c255946146c5a864cc336295674ec33e2ad65186264bf0a3992858b995f2724755b11d2622bc5293328e6286483ca86262698c52a24746190a13159ca68caa3a18cc687734654c629a90ad5fca3a9608150cc690b27657ca59a32e65fca3855a3a1a4c3868b3a17ab689894b18cad87712a6542ad2d5644b4b284a9862b26894d0ea26442830d1d314295311654cca0a6e2966349b97f2b22bc594ad1a651cc28b10f226252ac21a24749895132a18a4c4969951d4419412665749ca6a282296618ad0ea3244d44b4bf254d198b14b26a2bc4c94621428c4c98a2f41fc18a4c86f0a621453b020a662cd28c62ce9a852c6360c52c4d53417e96a2e0b498a618bd146ac8968c30c9294b10b715e18c568c914e2943c9911621f4c5a6616e2bc4289534406e558b717a18a1092d17e12d2546330a29468879162a18b38851333149a8d118762c545434752b))))
(br 91
(br 142
(k 8 31 0x4c8448a1ab2688a35142e88119209950cc530a1a2b285e94e13261868a6a09b156a89331465a80e2caa864283455143456917099aa25bcad9852da2d4c692d1435e4b493d292a683c8c229a18a9e9332ca2949694326a0faa2942042aa2156388a150cb4821543525a10a19a29b8a88a13168f89b8b515b068932a5868a2e4cc51a860f28f99b316c084094b2fc564c389926a514869232a62bc4cc7914627e644d095931a52499a96296ad8194d125a5a49a8e247d7b1510ad95aa194514a2ca389620ca4f4538b509b4342c42e98621a3589ba661622945f97b1863d886a2e27a5958b10d54445d430ab47d390204632fc998a6942184688a50f214aa491727a2c52b)
(k 8 26 0x25cbf27a0d32c65585596a4d53931a2c6a988b8791629986884c5352fc5795313d50c58861844a2e2852d27e1e4519374ac4f4b298713d2ac45c871461ec5a8b112c53494a9610a1866745e8a514652c299871a21e49fa5655c4388b9564189a898a5650cc512b2c6ad89b02d48330e5e44395d14a252a4ac6214a58ad2ca56c4d4d127e2569b89aa622c50b1432164f44c52b26a58d6114323e6484ad391a6584a09992a22bc9f8792be5cc51885a5a4dc9489b2964d5450558a18d118a9e97b3361cd170f22c45f834d171ec4189b2964dc9aa4629a29a28c9f85f14e61c3c8b515f2fc968a1a2e958870c966c4c45f8c90c91c5390bf96d2b230c41a9a594629452f24cc43aa20c930e5454d2041744289916a4fc3c9a222e4e44cd352c42d48b93321656d5704e5452f42e9952525f49f94b2ca3158d4341949c98d1325fc9485aab642cca93d2c62952f))
(br 86
(k 7 25 0x9e839a3a2fcae8a12825843a8a932a5344d89d12e06b17e2388d11d19c488551365845e89c92a588295173245182aca529a2625ea3e13121ca589523e4289f91d143324274d148c254af02c51f4e53509942c4d49691d14223c3989b14e28c5796a23a3252f)
(br 133
(k 4 12 0x91262344ad8732fe63cb387f15628e338c9)
(br 151
(k 7 18 0x1221322f45884c9a21a25286894e1ec56c6297e2145445f8ab162344b99692d51d055a1a4b4578bf1612c4488ea23a6d4689354e43145cd4b4c44e53b14514e1568e9925042f2ad86728a244b99412ae1d4b095d26252d23)
(k 8 26 0x21c2569e9532f626cad98623a58858a1a2fe9a84b87f17a504b50a296250448855a3a45cbf27e26a4f4d31430c5a1a4f4bd12e47c6285e91a2042f4990bd68c4ccca8914ec5f8870c50ab1022f4b55741622144b93318a264b50a64f4508911022352b0b116a474ae94e1222c4a511d07f30252c9897a31579139504a308b899986344574bd10a9c88731e52cc695328e56c4353b55c514c28aea864d498a4617e1322a24c567122594a285525a2844ea721e4468a510a1469e9231394748b8a891e564264d30a298634c4e88709a1e45288f2b2588f60c296a4ec6895f3521329a88ba8a644528be93b574695312825953915d48cac93727a52ca6ac221a21a475332f2504c9)))))))
(br 153
(br 105
(br 72
(k 5 16 0x52ca312a4dc3b889a0e2b68895d12d294294a90530c620c4a8ab1a21848507948c444992f48b897)
(br 91
(k 8 25 0x18c106555530b23590725211e898a308333a41c2c8418d23b81b03e8774744f1374fc0af1dc8329e4bc218888c64f84a49f23a07c1b96f11e25cd193f17c47441a2e56c20c4bd3916c13152caa9434748391325233a8b88eab627ca509c851a868e91326a27c88ac62a62b250c88a3a224b193f22e56c4faf60b14e4ab94d27a09c258a30d24bc8884f0c627c6706b48c4745083ba2613e52889a2e272bd89d08312e1523e9620fa5182f97b2b24454d0610a545d3d1ec34a284a68710d225c8ba3a0f62d4d10a511a2f84dd1325e4484489628cab)
(k 7 20 0x13111e51a3a2544e8a90f62264284a9a29c89b98a2724b889a1a25251d2f113057a265e8972ea18ca585eab2524a08c527a54c2594d41c14626e4d86313227c2244b0674ecbd0da14b2265292e14a04f25c8998a558989a22264583a8f21564e88e9352ea4c43e8a514658a222621468e852a224a45493d12e9683b818c6741d2309710a2ac448a129a254548b520e31517)))
(br 97
(br 131
(k 6 17 0x26c972264a46286b1161363384d93e13631494b160f6ac84d97a12e29cb10b1097254398e2116314af0af2261623d8c92dc2ba918b727a16e8991718a50d5b)
(k 8 28 0x4353513606b0af47d4b1512726544e8a50d251498a7a65c1cd1714d5ec9a92d0854a42d69e8ce16ab08a68dba8a48cc59b32526743497b0a25acc391725a4fc5a95b0f619c4ba1a26cb70f212b29a2749c90d25256cb72960e647ccb93e16e8b8538b64fc3389b1564dca383193d1325343a92914e16e8b8ab21a4b89550c1170c527d1f3164fcc38c909e19c4b93525256cb755c15e0f62244c84ca6a2ac4789b25caba7251c8b95f31e4fc2a8c544c10a8986b08992eb289f09d1ecad84295613a2ad3515122c4885d0ab0b745cb1025c7126a1a4ab0ee1e43987d13223c9508b15412a3143c93e5d4378830b62acbd0ab16e4d86485d16e1cc4786b13d45c23c951222964f84597a2c4a509a92e0b65b8ab29c18a4a84ca6a13a2a8a728e5641f4b12f60d64783e96e24423c4c94a27a2881f88f13219cbd2bd11))
(br 104
(k 8 28 0x2f44d4a39134e42c49a8ae55c5289711103a92e4d8888aa4c43494514a244ab11318c2bd4d09529c09b25cab86d29620c2587d0f25889f0aa5144889d11e1cc8d05694e3d84690a13e44cb50a554447c2c48693d29244c56a6a978a1a0e1620ce4dd130b192b45c084449412aa5cd6b26e57ca6833a7a54c19c6325c214958aa2be1eca689e0972a289b0e0851ad4b08356c0f64284312c2b4ab11106329a3989f0d648c9b033a5652c0f84f17a1545b04b29a2729e8ba29604f9062947d12e47c5683e9321741547109589f26a359129c81ad1f21a4789aa7a256a683488926e1b4388ad0ce12c5888f0a2534ac85b136265112bc162a194d10a48c9491320e9f84e55111d2aca58ad4bc0ca9a96114e27c4689b11d114264850fa5545654527e2242a8339422862d82d97a2b652d5715e16950cb510d41c2652f1e4b7)
(br 100
(br 98
(k 6 18 0x25c5191311d184b70f22541cd2f24647c8386903b8e65e9170de2a428c8e95723e48c898950ba4bc238792c241c5487d22e194a5)
(br 91
(k 8 27 0x4286109d22e4b4a684dabe56d4527e14545c430850624b95114e2563e8baaf613944c228a6a3a5045892f23e29a9695b222b481cc8553c1f40f2a29360ac26ca324612c4f0418429469589b08525c3683487318c2145197a0e62184e97513c20d5b07329c250a6a8a1e44088f14521426c430d426c298632b64ac5387d19421a48c8e93d0caa288b90a2aaadb0a10a286a2839a9a13aaf84292e2aaa8a960a70791f4359450864b4732aa5344baca011d134ac0d89f09f48c478e614c418971ec474888b125e10c919070d24fc968398aa47c8b83192e2d8328850aa2225e91f12e45c2d8ce28a26cab)
(k 7 21 0x8895a4743288f0a24354316248caa813d2448692a4b8a51625589186341c444a8a961542c44591a20e5443b94b2624ac8f89f2ca214a915144ca282f44587726c9584b0bd1363988693e47c23c5e885096194529220772f4568aa12e55844d3928e4ac9694326e41c4b9522b2514a728c11e1bca30ea56c5587d0a326d2f)))
(br 94
(br 87
(k 7 19 0x994444444450d2aa5245451326c4688895a0ae308aa81cc6f0c22ac2ea222641f84695aaf8bba5e2a2ab82786e2f6474a70b52b21e4aa8aca264bcab92305547c5284f84f444294192dc09948cce97911e2468694729a4a49b25e4f48f8b4a228383590d146564b289791115a23c7116a5549887a21a2dc4c9520ba8e25b812c9513629497a2223a9185ba26554a4812d114f44f50714b4a412c3ca620fa47898aba2a4c5)
(k 8 31 0x1dc6295613915a18a6cc3a92d32e57498a2216b4dd4321a51cbd9070c54ec1f4a5916294a316a4f85587e09511ea18ae0ee41ca392b25e2249b8c50c22645695215aaf86307320e4dc9b07907927a8892d2520468e2594baa3a106528cba221063b8a290a51819a5e2b4132184979464d83c83ca22ad89695229a1f49689b0ba56c4488f2ae4bcb096a0fa296518a581f2645a85190629aab8510314e45c52f08319c315112aa8684fa0e11a5596e222272958ab20e22c568630399464d846abe3782151d06121a5b8a50854442e8950b756426d2f03b4ec55822d1118c6155d15211d2c52911141ca708696e2a49b91f12a244838b11569185b89588b13e9e9110a92c44893b12a10a558c545c4e41b87726e5bcab89586651c1e51720e0ec9f88b0de27e4d84d8c616c9d84688f2ac26c5596f15251c3a8ad4bd13))
(br 163
(k 4 13 0x14a8e90d29a4ec8395d10a2a43c88e93214a89917)
(br 131
(k 3 6 0x2fe5c51f27c8b929)
(br 139
(k 3 3 0x25614a8e89f)
(br 91
(k 8 22 0xb08578a30a51cc2e8a6b2e5aca2a5614b5c55716b27a3393f09ea56134ae94529e524ad9612d64dcab93f58c0af4d45a4614ac3e95d28a5ad130f22229784ad4b4a4918ab94d5545344c88d09f07108aa69bd28c5085190d4bc4f4a5a8a2040d63390a30a4c4b296f3020f45095914b5145d0a8a5e5a8889512b2554988b528a284c7963302204b5a262565bd3f0992963ca3a29629612c1ed6b0aa23a9493e0963195b13623aaa95f15616c23ea5a5627a23a52cb49494ac4789b2c24c48692f1e425e4faea23a2569e93112f434949112b633854440a7a5d49492f4fd43)
(k 7 23 0x26e8e92f50c9d89b2a65188fa5611c1468e8ee20c25458cb8aae5dc4753708a0712bc6f0d20de1123094a1b425c9d10226c14a5584b2b21a42f86d0aa4bc7b0a51f425c8f0a511e4c8854444bd552460970fa2344c88f444ab88510226c474631422d45493f2aa20d13028c77444ac8410a2554408710f621423867142534548b50774bc73))))))))))
(br 156
(br 105
(br 139
(br 101
(k 7 29 0x474b7061254ba85f0d2294448888ea2ac9f855d452ba53c3e889286524af96f28e10e5892327e254591325ac2dc770b11bc4182a93d27c2fa57c55d492de5582b0e60a24587d13217c4184392610e3b9222265a84c4872d29d860448962224348458950ae13cb79bb27a528992d64fc5aaa622608a589520e212a1cc489622dc6dcc39674dc20c434910c25f45d4751122dc872fc2fd4d)
(k 8 30 0x17e3580ce165131622c64194d5ac4e8bf0762c62ac5893d1061c4650b65b89513e1131624b87f0961dc548830aa2245589d1221624f8930652fc4a8f614a14a2fd314442647501ec3184b2840f64392309e4fcb59590ce144ab0ee274348bd1520d64c827a2c9422f45489d0d2c58595131f4448899065b91112627c4a90a09d2dc4f94f2c650c5f92d26e534868952d42d44a8730b24343e8a114a5d42849f10e19c4b96510a2ac8b0b70b612c2a88524660cb386f0fe2244c8b513a1d4338a91221dc4189527a2f449a0e15d48d3b))
(br 137
(k 8 32 0x2d49b27e20c518730ae244a787d0de0672acd111d0952d4449112621c4c39352ba1321dcd10ab24412a244772c44195e10a2c4488b20ce0852d47713c2ac7b0244cb14657848caf41ca511125c344888910b12540de57996bd80fa0fa4a95e294398890af2d4cb10a1ec4189718c2ac529590fa244a38712222c44290722c1565a93a02593d0fa658612c4ae83d1125045587f12220c14a68a3a15e2783ea6212222d1113a1624c89710a282518a78274bc4d44284f29e194a09451442646321c0c25289923c20c5595225e21c9b89520e0fa4d857a522ac6889493210d5ac6892f27e8e894a9e136265232f40fa398a08ce14a578ab0871fc518b196a14a1785ab4a1c4588bd07d2a42244b0b51a28e8a092e0b29f81f45923c28c2ac6717a4fc9916726a4fca795b23a4185a93a5b83a89516a2f4ad93b10e4442c6aa9322f6a78a38910ea4ec5e91e4bcbf)
(br 160
(k 5 17 0x83813a9192f41cb728e1d45f93727e57c9d92929a4d4a78b5)
(br 134
(k 6 20 0x2d425c5aa3a2744a94336223ab593b1536143525aa5a29e4747d1a528621c3889d2525b8519291a242897a8a25e345351751552f43988512e41cc69852868882d52f2229883e84c4b54b4a2aba26a53c8b)
(k 8 27 0x2c8509a250c4c98b1365d49e8a68458c196a1624c8b593128d370a151c4798b14f1169e898a920c28cb4dca799728e54d6b27a13c47a8616e2f44894314f2c5070b71422ac588d625c1f45c53726250c870615452841844b94a26c4f88f17a16e2c49908b2ac595311454bc2ac9107b20e2c4b504b88b0fe2f4a51329e9353444bc9b85ad370910fa14a9b99d1751d45a9a25081f44787f0ee1a44196a2f4baa620aaa49352bd1d2aa1671534bc558752965ec5195f12210a4caaa5c45d51d11d594695431315345ad851652ea554b388513a8392d26a8884742c4b54dcc597b2ce0eaaa92912a4d49197e0af41c2c651caf9432d25256727a28c9b8832949488b13e274548ab16253c5f8b526a4fc54d315742622f4a515619c4b8bf30a4d53b)))))
(br 87
(br 104
(br 131
(k 5 16 0x12f17a3623585d1862c42583512f2d45151325210e224a28511320d45686d29a2d4cb1161d49d895)
(k 8 24 0x5449514a3f91d0ea2d4a394504fcb14749b13754c52c4da221364443888712a4dca49ab2ae58c1fd1f0bd294a2a5e2629d83fa561329184d91f2762d49192f2b41621c4cb12a514568a544c21a658ab92f5a4a9886a964ec44d231695845a55b25211f4355f0a712e9585a5132be58cad9572faae83f8a529a2d44b8a71361643088f92aaa865a8210e4ec9796f29a514a589d52447c9f91e12a52c4991314a56a6a3224d45a88995b5b49189ab0a132564af9712825b48905521cba8ce8da0fa5d5650e258495858d2b25e55caf92312b4dc4d5612de23d4509aa3e5a4a99752ca1b491a9227e264a2a6215a44c559491321c44daba28a4fd4d035a9a574388b110e174ba86d1328684ca7a2965749e9412625ac918990ce12c4195b13d4ac5686d09e534a28b52a64fd5503594a5749884109e1363e98513544cac83e962594a693d15a1c4ba86d444b7))
(br 154
(k 6 19 0xae86191358c5b85ba5611691821c619452b228491ade584d38b7226a091d15121aa58a6861a3e2c6ae92923abb8b194111e57ca692d2de4ec91858cb747c2849d23a5a88e90d4fc32c8895329656c9d95d55c4fca7)
(k 8 25 0x26c2954504c4591f4368552b219c8e8105870c6574b50b52b49e96e1363a826c7728c2649f111056aaa53491a824b43388314221cac8910aa2945a8ab2542b44d8a322c52c5b82dd370ce5456b14a55cb79a32c621c23c4f89b132ae9622ba254a886d15f2d6458e212a26e4d94e11d0c24c4919a32d44c51f06221c44c7111d07147c8b13129c26c3383143416a8f90d23c264ad0b096a47d07044c9b0ea2ac8b2440ea264529855acdf9a31368885a8a515614a3584d86a0fe3a85ba0e10e3193b27e1323884da5213658aba5e83f8910ce154ac8a111e0cc278b120e0fa24c4f8a110626e9e89491f58c4788909f2741f4711132524f425889b062645103fa3e4349b8991122743892357c4f54d2dc0e2a8899254554294b70a52641c4b14443a9860839065285d13223c95818ca50912f42e89544c44c5296e0fab290d14e2b4a90958c29520b28994128a4a8a721a474ae9550ea2d4bf)))
(br 81
(br 101
(k 7 18 0x8987113e1921d44f8ee12c3e89103ea3e2ad3707f13e1069f8572923388fa6a2945ac3fa2216244c9b18713226c44cad21c0ea5a8ad14a2c44fa0e2c62564c94e0991dc4583917e27c5393547422c4f92922244c9d8a512641c9a88705f2ac55)
(k 8 25 0x1410891631f4b704c96e8989315609f2d49d15a2543a82c8899520a2a9a4dd4b10e9884c47d4b4bd0610fa504a28ad10e1545287f4a42d62acbf0a0a3e5ba8623e10e8992228421cb10a0a2628230a5493b47cc904597a838988b72a223c2c889043992559a32ca1bc22d410c92b41c8b117e8884dc8b1322d45b93609897a19c5894712eb58bf0b52dd1d064a3a2dc9d8a92aa44c2d52f09f2645ad2b12e41cda9292829f8b182a5511442089310e2c48389b936284488aaa2257417a86992504a705ac3a89112a55cbd22c2fcae93218944c8688714241d4515d2ea514898953242baa88de26c4745944c97a9f85ac8b1325882f4992dc7111f05f50535))
(br 159
(k 8 27 0x156388658b513a4dca693b1262f44c8ad13e29c559361565b8478714a42dc559071964346b05ba26958b58cb08b4f51707106b2dc5d11708b4349508b8ab22624c4c8b15d45a8bd16e548558cb08b30c4a95d2825845b9294d42dc969315544f45389548c9784f430d3720e4bca69291ac2dd8709e29ca79412ba4344bd2b04ea1a5a87510d25414e2ad3d45c25a86aaa2a2254aa92d29e48c97a6a10a1f4e885b1122444c8ae95210a3887512a2944588f12e0d123a9b9362aa594c3065ac69a86890d27a5c4528ad0ae41c4b8bd6ec1326193a16e62d1744c7f)
(k 8 25 0x6587f0b51564c95704b21a3249696530e2944989f156548548bf2b4222b59452aa5ec4dcaa90e52486977256a186589f16221c5716b2864446896f2be50421c6485d0a669caf94117a3f8898ae30c9190d18c0ee8f9292624754711308751d3507f41c09f4749a92d32c5487724641c5a8bd0d64349b0a789b21c8507f26a57c5485055151c9683255715ca48ad20e30e4f89b286478474a2a6e4ec2751711d47caa97514a16214a688b197e51454d1d12d434b70ab0a195661899252434294d111d2fc9daa209530c4f51706b15a688fe0f614aa58a112223c344ad2aa16e6487512a16c9d8339562964e88889930c5756f1168983f81ed131562742d96e22c3b96a2a62548893b159296514d114f2de8991d4d4324458328f62445592b10e47c498d39621129a85893e2942295211316e4d43a92930c9b0a5af626c45a0e4b8a7)))))
(br 105
(k 8 28 0x2dc32c2969b87b15626c4dca32d43888b0b71dd1d0cb21ca48972ce55c4bc5b8cb4344355d0b529e379411372628b82dc2dd6b4345192929a474830988ba6243894d2861fc2ac870cb27c528bd12e4885d4a6a2e4bd470aa891434b885d282534a3897a3a478b59474f405d2dcb515e2a21a94d0e21624585897a694548970a557422c9112950420c4ba2e8380bd1d43b8911f432852a0e4f4baaba4dc27d172ca17a5589895e25c45cb71315041d49d15d4d511)
(br 87
(k 8 20 0x14b26e5e9072524fcae91f25e50441cb512e29a4448e90d16a41cae96e16e9a8aea761374d45392923e5045a90d2fc41d2309b2b4548458a88db96ea584f93651c9a8a911f5041cc4d54b28e9584454b09b152b59410ce41c43af616e30c3a94726a26c54ade2a64dc88a5e16e41cb98b528e1222c43b90727a2a5635749d8ae88396a4c46195f2565049aa4626e5353f15f0b52dc5493526e1cc56839ac64fc9daae0492d42e8a12562444389f186868174b129ccb)
(br 81
(k 8 24 0x12b2c64fc858949025a810b51d6b2fc5b93111e2ba9f8baa1a21c2625a92e15147d5750c5083896b2c42a2474b50b52c52f0bd0fe1c4508a90e625c9795a26a25685a82058cbd2ae858ad26a4bc9eaba5049584da6e25d110329914445a87141c2d45289b12241c9585aa3a16285858926504a684f95a16a5585a8fe1525f9960fe2ac5a8bf0e62ba5e89b12e37852c445370c223e5489b27e1dc4394d22c22d2b0e625c17ea08de0fe8e92f20e2dcc90a91622565b8ad0954444b93517e26ca7)
(k 8 28 0x14327a47c549472522d44dcbf05f95711ea190b022cc925c30cb128e17443873098a6e4acbf16e1864dca508732d110528a932cbaa3e2821564dc8b5345344dccb2d4174548b521622c7f52c9d84d43faae9189b88f2f43247b0bf2224a43489114a4ec8588f8972aa4ec25d0b1224ac948a50974749a8439361a413c4b95648c222658fe59d4b16e1bcad03596e23eb1a2e29629e1224b8c90de45c549622d42d8670fe2f45ba0e29c978b18cb26a50caa91d25648c32d4b13e1965385895221a254c906591625cad0972ac10b30c64a9655c588ab0ce5b8558a99968b8648cb53415a8ba7a1921925ba5e1522d45683f95629c2a4b12f53f))))))))
(k 1 0 0x0)))))))))),
(br 115
(k 1 0 0x0)
(br 113
(br 139
(br 130
(br 104
(br 166
(k 7 27 0x588244428734ccb729e4dc4982453346c5d4ab31a1612354513d2cc2364cd3723e3e89b8bfa7a35cad8ab2ea1f4a2ade16ec089e91f31c09e96eda96d10aa48da1d413e8d92a16e8a8a29492d41a68da761452dc8f875156618b885d92a2ac368b532c29c5ac4b8ab16a5b85a97654cad85a93f29e5251b07d2245985a91b2da2448f13d26e28c3e94211a9d87519630d1d057c8d30a32cb710b4dd2d)
(br 150
(k 5 12 0x34c8e85281a85d2665149f846a7a1f412e28d2b1c5572dc9b8bb)
(br 190
(k 4 7 0xa12da4f45d88da3a28a91975)
(br 101
(k 6 19 0xa71cc498872c227cbf8ab31a1762949714631c254528c715621ca79a64dc54451a3a2b25a88f92b0d6224508752365d4a18b55241864a86d23ab690b)
(k 8 29 0x6f44b9155e45a89110e2acba97127e58c8592307305245193328e5a8c50fa244638c31751d31255c9193b27e584b4a3636a314598c30ba1943a8ab1221f42a9151c44a96502dd6d2d42565b96d26e4693d12aa289987f1a6244b990a2c22aec6aa218a214ad84f976254268a70a2a5611a9991f2462da9b9650921264298516a314b70a72ea12a388490932148f05ba7a47d61011a4f97f27e23cb296e2cd9310a2545a8c4aa226eb08c51f45b49e8812465d44f49510a8a825cab91a1745d97523e4fc9193b2662154950c624588ab0b75d4b09571574f42ae6744091b1625b8650ba22450c62a3a5843a87f22a254598e226e46c489450b723646846a7a2545d4a513d5844dc4fd431225d4388955b43788f28c25c999432a25849f97f29e2ec6b93b26e4284f48d31d6b09e96230c5289eac21a4ad8a112a314559712ca58c5a97502456d16a21cb291f2462944296e4f5490ba96e9989e98e35c6d)))))
(br 98
(br 141
(k 6 13 0xc2b785451d2ec598a51652842657d0c31c460c9d08eab2958ac96b246634be93b0fa8a8b68b716a284618932ca6145289d22aa085058123a5f44e8b1a92544c7)
(br 106
(k 6 19 0x4e89d91a908cb1124fcbc828d414dd5d2ca44c51ca1ada12e21d4908d2aec692b1414cc4cd7d09990e8a869)
(k 8 30 0x13e528832f69e92326e47414a9ea66544289210f20f2558550a51b421c672da17c5a8474ae93f0be12444d3d25c258550825449084f4999230f64ac9faae5ecc313f16c4cc558ce2464cc30d2b22620cbb2dc0c223a4f94a2d48b0990974f44e88d2ba51c4f84b0b62cc2a96b1164fc7109193e2948e8550be2d4959a61865f85b82349e94328e10c6993b2564baae56c4a81574f4cb27eb08772944785b06592e2d53312b1fc3248b1663e85d8d208f2ecd70a10a54cc419712422ae42ca796e4fc9189317f242544419334dc3888d13a2ae898bf1666385282953b2822fcaf88f12a5b423a248970aa2849085d4fc658d350c485571154cc898aba5608d35c2e8cb5ac16eb092b26e4ccd8991157544388439429e838846ac234813d4312a1848996b2ae10627e4696e1545a8e292b294545810a527e2d49d9332264ac9ea823e847d57274a3)))
(br 158
(k 8 24 0x998a896b2ce6c4b08ab34c5d8a10d30b11a64542a8a12d62ae5f91d14a658699325743187f0658871ae4757b2665d93f0951622948e91aa184f98e27425c4ad43266474648b10b11c448807a699590b232485142244c49611aec885295728c4cd4d01f52b55c9991a0a35ad3f12b10ad884c98e149584638bdaa24e8428478c92c25ed570fe2d69b95129e4fc6b865a3e898999451332348992b25a5d8998bb2acb704aca55844e88d28e534164a695d132104b0a8619541)
(br 137
(k 5 17 0x1572ba0b74ac699232764dc998b69aa5f4b886a97635d490ca0c92dc7d0d31424a98d)
(br 164
(k 8 29 0x28628a28e9996f32e5b451132104409152ba132174bb13b42c2645aa7e176d08a990a087274558930ba6848e89f10a518a096f1766b82163994621c61826a7e2cc2051b0812ed6101b5412d4cb0b7184265911612825286a9220b18bf46caba56504ba96f1ae244be95d1234fc50d4d12317e2953b1574b42dd330454bf3025bc4b93310a294a696e9b86ba161372fc4b90e04fd1d074458550e2504ba93350cb095729a614be92d11b274858652da618ab8a329a47c8e86751d2da575432661c4cb28427621c99a9a4acd68958d51562cca693f5b42c47109d2445352d05197e8581c4308991662c43a8911768d94d30c1b4859962946b92a23e5b44e9652ea55c5a97d28a4cc8d84b9ad30a16a4a95d27632c99a6e1328e8b1544534968752ae32c9987114661ca289d2b635cc70952862446597916248c9996710a35c4384aa9a4ec5297d2ba474d3)
(k 6 15 0xb19472dc9082dc35d454fc648a528e5054311f55c3029b93f2fe454528c946c5346594f2a656cab96d16abe8a193a27e5fc6babe0cb50cbea4614511ab68bb302214618a522a1b52b))))))
(br 134
(br 145
(br 137
(k 6 22 0x2dd57514308b7a7616e57ccb0b75a4ad95d1695645695313152455d290b751c938949aa28a6b8324d31932dcbb23e28a2c2a3a7e12b2ae5ec3f88b10621c6195b28e264afa8a2ec938b0a7e35d7f)
(br 95
(k 8 23 0xd509d57425c5b94918212c658ab10e4ed5713b1968a9a532e1866286298e0974fc6588728e694ae8c7192a185d4970a192ec893b1cc4fc56af609716e9586a8b522a4ec9f1ae6986a8698949aa4a87b132314638c22ae50c2b4ab0915fc6489692e34c6ba4e16552464c7313b2868a8a8a7e5ac355811453240f29393b18e4fc62a8e8d84f8d32f6514508ab0bc8e6588bd9322869f822a4e15ab08b50912cc6480d82348346c3f90e2366284899635cbb)
(br 148
(k 6 17 0x1570abaa24c49f25a13ea187f2ba2bebd8afaa61812baba860ace8f94f30616210e4cc951ae4b4d317f49c6393f)
(k 8 32 0xb28968d14546489694324e4aca395f16631cc296528a604408d7087284514469a234c1e55117128a64ab20b72b53112730c2b4990c885683192e2fe4face274558b0a2a12e5085b98e35c23507107142a28be8c9184454d121cc511b2a224c4689d24e314658b71925a85b8bb14e32c648ad3046a85097108d97134261c4b84bacaa185098a10ec08abac251c27d2b071292354b0b261a659d33312bf8d08c911a2d5af0a493e83853af618ab798f095a8aa78698de2ae8f8c898d3025eca3a7e31a1a6baabe28a53c61832d7547caf96f2565649f8b554434cd7060ae26845d8ad3225644f8c320e96859cc31922ad2725450c2f9592662929f96f0b78c157c5b8bb2a64fd2d14949c16e4689534a645510508b7a8a1f48d4c41dc8d93e25a50d1f0c7614192d689f13a264468451865a8a891b27e2dc9389f0854c4ad0ad13e2dc3e95d16b4b42f8c326231c1f4b532cb1))))
(br 150
(br 131
(k 6 21 0xa796d2f6574c497d2ca5c4a391f14728cac95b27e2ea574b29a51aa5245ad832ceaf8c316e1a651d331654f46593b)
(br 196
(k 7 20 0xb5839aae4cc5187d0d52341662c4c149c32d6d0ab1625b82dc711e4164b50cb192354410ab27412a9e95a27a514a39652ba5b451d6727e53cacabe28a4546a8a215a1fda10469aa5b4d08cb1861f42c4c90b2564610468399a649c659152ba6087d0ea27c5a84113a4084a8ad0bb32ca1)
(k 8 32 0x15617e4ecb79470c22ac4685389d94617e3f8bb304648c30812ccd511e2e2b689494749c3c89991218213e3046495d28a698791ae31cb688f18649c7105f889354b68790e25b8408952d42fc0bf354890a25a84d2ca1c43ca6217e514a49470814ec4995b1ae2ae4f8bb11219227c951860b75249d95d0a49aac89310d52d4ad94728a5b57559c11a64a7a0b52dcd106496e5085b8b50972549396513e5b4ae9621222e24f9311d43445aab225628a5a8fa28a5642555729254c2f8b716a31c9f87d1866585f835499ae231c50abe2b69385bab24ec5ed3d15761457c750a12d449c95127156608559a22c4ad0ab0c12d65b85b9624c4d896d1a25749d)))
(br 105
(br 185
(k 6 24 0x196304a18c72ba5645997f09e54c8a94f27a5249d8bf0d14c4628a11330e65648a9920951aa55a4e1928d89e94332a5b43a9851665245f9651963251d08e9492dcb5)
(k 8 27 0x1433161bcb58d732658cbdafe67cc791b04fa7ab78933065648995313d49c5f88d94326663ca79652a635c6485196e3048995706f4f4304bf0854746aa561ad4f4c69832e216e8a96318f544a99812ae594ae90729a5246a8fe0b799654d3308a8b74ac304ab31a9e8c723627aa68bf29e266304c196d1922fcaca3a167514ac94d2d44f5272920912344382dc8d3243e985342534b19654c42c64696b19629c4a8c141c4ac49ca3226454a49aa1462ac938939824acd757c15329e989a92fe634ab8c71ae3055f22a16aa488aa7a2363f8bf13d474ac9655f450c988c714e2842545093e2d42fcc187914259ca994f2dc3985ba2612258858d431316cc589c55345a45ba7a11a4385b96b2d2534ae9510ea53c378bb63c2fc5b92614d2dd7d0b735d2914317e46c509590973246a9071826293b))
(br 200
(k 8 24 0x939431822d46a8988519922845593f2ca1aa3a84b98a2ca574a495915a8a95b15d5ec1d48aa660975ac99099aaeb789986aa569385b85d4c9186354ad971292a1ac224e4ac4cca1992354b295327e474c1050cad1221ccb49923549f91d2ca4a4a486296e544cb0a19921d4b18990f61f465965143314c7051a628385199313327e4b95b2a65bc8f92924e5848a9492d415a2926a98518e1926296d2b659cb08b13125652713150cb787512a45499a362155f)
(k 8 33 0x51a6254495aae4a417850c9e9131431ec9f92955c6192e6942d91d10e1432ba518be95d4c4a494f2b21829f94558c2dca194928a2ac988c9a8e5f44393f1135ecd296b5842ac22aaba5658d270cfac655ca8a9a3164f44c54531c23a5c4a788f0a74ac989672b2938958c250c4a94522a8d85a8d532c51cad8c1ac25b4a68a2913392604db99d29e4c42269988d1cc4ccc71315e4c68a1ab6326c18c9a3628a308605311fd5f08d94d57cb694f0fe2556f2ba0cb28c8d98d2b659c4395d29e4ac3c9132de254b48bb3544c45195d31414d4cca38c529e184ae95312aafae60cb4c48d98d12a5cca69951aa9f85c54d0f21fc6296d29e60c5f93f2ba8a8518db84b4ccb4899a8a12e9f8c70ca18aae84a9765348aa7a14d3aa98862a7a17e8d8bb31a5745351549c4ac9eab21675345f94f18e32a9f8612ba156535272ae2eab49151314f4acafa1154f4ae97f2265b46a8c547c284e0a3a4ecc9)))))
(br 138
(br 158
(br 98
(k 8 30 0xbe2564f91f1425ec3f88f10e222504c78ad2b224cb69672926b888ab6574a985d96e53c54cc712b2fc4dd3b27e25693847c9524e2dc5696d1412fcad93f3524ad430d31334dc9f9590b75ac5fd7d35226ec692b156658998c714223cba97b2b224c349272b635c5f8c314150c69ae625654cad93b1264fc5296b2fa4cd5705994131230c3c8b714a59c65a665acb68ad1535e4a793f143284ae9571574ecac85b5571424fd1f14149c35dc1141634d48529434acc915722268857cd30c14dd1d)
(k 8 26 0xc102f96e1a69594a0c15048f8c311e344518b725a5d8658ca1a65046d04194a55812aaba5a4885ba6e182a68bf03c895176528bf1568884aca51114dcb990a22218e6091a1a68e8d713304596b57c888b3156609690da14227ccb1732825745594f27e2ed2716e6482e88d5b428228c3987f1322849d97b24e4a8444c935c658b718e13e6987d17e15f324254d32a62dd2b14d6a457cd127e1968ea8618e36a68c4194916e99864a4e634d4847cc95fc3d850488992ad8adad629a574bc9752d6624d491f0e22448898d4ec2be938c116e5f84f8b71463045580c6608792d6398af9464eca98693246b8b34ac18ec8a3a18e28c4cd6b2da9b8649b726e2bea6a7e2822ac888c114a5acbb0648e612e2f89f0b74cca9854d1121ca78999ae11aad857cc149c5753b17b5d450a5a0924dc8893b1762be609430f2688c89112ae14a96843ac2254609410b72ec5388b1432fcb98a332cad))
(br 143
(k 7 24 0x15d4dc5b52d15f55cc497b29e3248e854d6733a5e4b996153429e524b75049d93f0a350c234c71632ce644c195d16d5d48897326e15aa196128232e6252318e15abd93b2fc2dc16e568aba862866591d143254a6a926242557b0aba5ab68c956450425ca49a52cec6888b3a4acb19431232f659c9daba1aebe850ca34dc21c7d1432d431c9f97e1aeb9851949246af8438da2ce5651d0b3a92b681c4a13242b4d116d254c5)
(br 149
(k 7 32 0x96aea50cb68134d508d9aa50c5992224c659811025844285f96a3044c89394a14a6985f92d2542b4ba8b69a65945aad225a688c504aa5a1825a98616e564608933265bcb58a51964b51d0c09611a267cc68c513258cbf8971223555f28653cba8932d6294b7b062762f25fa6e2866ba9223a5653313729e2fc345112362646a9432c2b389985b56950c8e9654a41a611d27d1b19653cb79334dd450c53242544a4ad1a24b523)
(br 104
(k 5 22 0x6991d0b694d46c438ad2fa644948a10e248c9691111b29c638971ae32c46cb74dc558c3)
(br 150
(k 2 2 0x58d49)
(br 155
(k 8 24 0x20cb70309462cca68c316e2d49f09529c558b38888b3ac24f89125c0fe448d7102244658952223c84a8c513e1aea69420a35246f16106b94662a66236474bc96f11b5245053329a222b695a17b57ccf90b2b646c5b9812d22d646d4917c2b46298e2d62828da7e53c674c88ad0e23545754115d5b4408911965c4b48474b894103fb8624c609412b4a293f46c4b86a946246ae848cad31c1ccd31aea497d11b6245b529056a82514ae84c9821cc46cc315632c228bf9633542e6b19815f4292518b735d610b50914fc6b85092a5f4638c92b64ed4d0870a12b44b8c72fe3248597b2525145585098628c6595d1aa1429f8b88b723a4a4a093b28a284b195d12e2246392235cc4b5a1a614d5851b444bf)
(k 7 24 0x123091a922fe13ea495321cd48a32e62fe4793b2c657d5d2362d49f945045a462ba5d8b09aa27c49c7d2ca18aa286a9a62d49d9632365f84b8a525459d3305fd67504b99792be4fd4d0918a0a9ab088d1a6948568b49592225fcd32e6b685699215957d1d)))))))
(br 106
(br 150
(k 8 28 0x13f1474ac83832e5b97612b2f24a9a64fc0b75b4c1a565f869b42306af8698b330459c9f8d342c2fc4088d0373043f94126634ca3524938a392744434c9f83f94d2d6514b2899966b38458b38970c623c5d94f2b49103182eace568ab11e4fdbb13f6741925184fd6d13e5f9571a6c185f859ca697e0ba4b88f2b4a296518355c1d0a716e2ae2b410e9384a4ecbf1562cc9d0ad0c910e5f95b1562ce2fc5993f29c4f8cb1a6209ad13f16e6945190b24ec88958b5adada8208b58ad24e1646929a5bcb520e17e062448ab83597e19c4399f32a48c56d3327656856a1615ab78d35d42760dc5b97e34c104b50733244784e8e241c3503f95a2683248894d2ea104bf0ea2ecc3020c6b1a630c4497e21c838ca0858a32b41a8b559ca54c417e2b44595b2a64fc998610d353d6b29a41c3055d4dc0bb2dc3895a25d21)
(br 144
(k 6 23 0x46827c9b8fa5bc598ab12330cc51821472fe58d9d14e6948509d2545d94116a5354514d1a439827c918bf2b6324c088f2de988bb2ae42c999270ca47ca0afa13ab297532234658573)
(br 200
(k 1 0 0x0)
(br 186
(k 6 32 0x17e04b4c4ad534c699d22603599255cb79331322d42fcd35348886120e6748991f1023048d0f219450495046a9a9d84cd4d5a417e56a5217412e185312926292b14719250d231230ba2b5790c52dab09650235312b55d)
(k 8 27 0x25648c9d1570b30af94f5ac32cb5b3e5f9a510e4aca092e13a2c86115f2ec51cb59532ae1fc9f93744c2cc5a90a20eb784689a23650c9b94f2de26ed69412aeb386986497e91a622fac682c6b595308711aa194116741c23464aae48d31276132948c1574294d689f93a13a64899a461345056716a2ba2094931a1e56113717109f10b25d3723428c7915d4ec4fc9d0438a52a246a522ba2ed412364cc28c5f84e96715f2b65f9474c4608b395d2a2bc879282524abafa41c25ca08bb4ac4c56f15d14a34d131412ac2864ac9895b29246c5d93e2564e87911b2cc558852de295233141e42948d2925bc9488f176176a08ab14948c5390714944c951235a450c938a4856a6eb38a1a52324a29330a08ad1471056716e5ac2ec9387d2a25e4c297d2ba10b2c62365d97e68c65b3eaf8b585fa8ed68ab09395b2fcd497912e5c42fd4716334cb78a3266648698bf4dd310d312e838a196347d4d)))))
(br 142
(br 98
(k 8 21 0x65907064a0e4cc1969993f182605432ba4a493827d1b2864f52b16b47c4f56d57c4f5491710b788d96e3226092b29e25c6594228ab8850ad6ac813e55a8666cbd93b25660c10aac8a128ab58a506146cb69460c114232c6199b2f6a190727656d5d13f0b731c9996f29e266658c30ad46c698b59829084b91b051982c09a24a41f456d072de9ea6e0aeae213e13d371ae46d4314227e5d86919254413d7315630c25cb72fa29250d272fc5b45b4971a6214b5)
(k 8 30 0x1825d43f9952a25ecae96f2c631c5d81a6a1951176304c6abe142a29650b75a49f96f1690a127a214a99872d24ec2855d2562acb7a6e5cc9f95152415aaf869ad2ba899ace15d17632c2c95a518619125292709e98e5bc2929ba7e4cc939652742429ea9a15f0a51a617c61b4a31c58d850e22b24489d2e228cc8a6e49d1b1492ca5f8608b195a1d44e8ab17e1c4a98d329a4ad2d09e8cab682c42b4bf1865d49494525a5085f2e2544608608bf13e5c42f95116232c648d328c3487d11b484b50b70b741c6587119350c28c7f1335ec5356f16d3221fccaa7e1825358110729a5d858a36544938b994f0a50ba28d751822b29b9493121c426eaca9a6984dd6d1566544784915a514a894930a1c4790528d32c434c871d414aa795b1822bea192714528ca6967292b2832cd34f4d1))
(br 150
(br 105
(k 4 9 0x2ed07039a623449396e28c4ac3f8a32fcc48c1)
(br 147
(k 5 17 0x13b5fd3d0ad4c4a39890b52742dd4f0e2262888888ea30ab6895baa162d29b505553434565)
(k 8 29 0x1760e630d310fa6449b8c92562acb708907d292838bf65c8586514d1072f6399372b24acab8a692e42cd10518bb5d464ada05d91a398c31924a9890524b10b12ce5289338a2f65b858b0a2cc6493b41cc48bf05f96e2acca84127e28cb505aca52f64dc559972dc5d8a32da688468e26d464cb79591a22dd4d09729a8582ea46ada2fc9992b0825049089119242c952b42c6af95b26e2c62c656cc72665b54927653425d0b17ed286105296d16e2ed3110b5241fc6517e4dd5d17b12b2dc9d8713125b53d058d0729e3444785b0f64ac0e8ab16a35c5f85290717635cb38bf1fcad1851d45247113a5344acc928a5946182945a89555cad9370c235d0b1070fa5b9893040e6324558932da2fc9f8a32d43a8c711615a1d4528870ad28c639a52666249e8bb1824b84b92a16a3184a8e26584f44b8c705926246858b2e25425d670bb18e5194a1c4c48752da6d511)))
(br 158
(br 155
(k 7 22 0x52a2612e5ac418d12c21a4a98bf94f284ad28a56c2666593e12e9d8648a792e468ab09f2d6958bf15d27e6082ea8e19215930cdb8ad0fa17c9d89990e4b94f0a51fc51856b1a51c5fa222261465288712a53cbd95d1422ac444851332562648396f32c609a608d10e558b72821b4688d312630c6087f27e2845f94f18e574d7)
(br 160
(k 8 23 0x4445b90707d1752ba48591132106508508832742b2c895d6346352709d254948e0a56c282dc97176234ec8bf18e34cae87903150c938990b7145510ad1423243c895104264ba8c2aae49ca796f0a356c44d074c415d2b57f0ad2225d8c310613e2ec1845d94f11e1dc8893131a2aca51064b86d0be14a958690fa12a2b43699265856a925840ab1a4619762fc2668892e29e35cd30d731c34c1ae47a66838b0aba266a18ada8e2862ec64a4e198234438a115a304bb16e182ae9492262baab85f0b729e9387d0c134c1432acad16e3045088f25c27cc31572866384b8c3182274b795b15a28445a0e1562666487d25634c608bb32c67)
(k 8 28 0xbf29e12e64c13e25d3328a1f428cd72da16eab84f8a30ee35cd30a51562b48309725434c5f18e1764acbf4449f85d9a22842ecd291f3044ad290b757410e609512b634d2714553d5f09f8a51a651c6b97f0c94cc6186990a2fe9589fab653d5f24ea18ce899850d4f0be544bf9112ae1dcd32b65bc2951f161214568324528652524b956156478459821764c85d8d22665b8999862a6c6834c25b4a2ed2b57c9f8c732c2ec4a9572a232c13e988bb32507)))
(k 8 23 0x1595858d1614ec6495f29217ea18a1a7e28cb396d028465971226d097f0e25042fcbfac2ae8b7a2234435c48cada222dc5c54310a44c2dd0723460d490cb2d603719669ace44c22d4718635c83ada2ce64d1b4dc2ce5b5074a426426e46c8d27c574832262ac2354308361427d6d16a12e2d4c90a1a46428949762da10e83947236305410aa1766b8c34844dc6491318b25ca488f2825bc658bb2ea99844c2ec4ba2232ca4afa574235572861762aeaeac22d617eb0889a821762ad1115d32444d7d11128e46cab94159c44cabade1a626ada2a2504b898d5d4444444bf26650c8da4624626eb0975485310b78a5192564898851432dcab91a958518ae93712127cb714a5bc459071662d42dc5a8ab14a4b84b98e30446c8304f12e46c8897e17e22691a5616e28c6397d2825bc2850735c9d))))))))
(br 131
(br 145
(br 111
(k 7 21 0x2b4508550c21764a85d84c4bb494a507b0d65985294e03c942504328712f24948e9512e24a575262214c30c327430cc70aa93e2843d89d1261e48d0578a292a6886f08d31c55cb30be29c528910fa32c554a10a14c424450986322949622aa4c49914125a4c4d5)
(br 134
(br 88
(k 8 32 0x2ec25cd706f34c0e254450a9e32c4cc5991f2765ec8d8a11bc3c8c91061dc8706f29c3244987d1a232c6b86f0f220c22cd317c238e087513a1ae1a64b9592a24c4a18c354c1cc7b1531f4658a709d17c5089926c638a18a9aa25682492d24a624be8a10f23049d8992f657808a578d314921cc79312f20c63b8970ae50cbb14553c3d8930d32523781954f31c21c2bcd30de23ebc8ea27410e6babe176428a70be25a514d11712aa24c999313248d0378b8a8a08d69cb88a70fa10e6b8630af244bb9970be3244b55f2542b8a48f60be289a647ca389915a4ec9489d5fc142a18970bb5449f14f2367084a4ba89713a428c715e27c5381e95a32c5fd252dc57c5789d2b212ac68c923a4c4be96f11a938618ba94e34c5b88f97615e4f927125324b5)
(br 74
(k 8 23 0x12e2b2648611422d46086f10e59c659291ae2b2618c6856a4e5785d8ad31a624579332b22ae9693e14b26d250c351452c494ac8e22845a8c10b3324c196731415e9697110e24c5a95325250ca29a62525c4c49c533a16f2bd652b2a88aa8c53844b4b794329e1fcaf9571265445a88d2961762866292926619c4193e1826b82849f32c5688f8af2de53cc78b312611a4f86f19612e6195f18a384d50afa5a5ecc9133252514a19a6ba847cbb1422bc3d8a716a49499)
(k 8 35 0x1d45109f09eaf88b0d525c2ec2324a286ab89914f24c6586509f2442dcaf0a895e20c658c90d52ec3284f91a3188e857aa249ca797b2be9d857c9f1ae13e488de1712dcd308114909152c1ec6307e34cb712618a284b304f2d42be35d4b28e2ec6394323e265830a115a9d85a88d95a2749988b19631c9f04e96e264af0b516627c7505aa76324af92d354948e11e41364695b14212e564aa92525a204c487713650c8d8791324f87b0c11943a85b8fa13e4184f99616e5989301fd4b236314b713e194d79831591665d8931825686281495a2868e99209752c5091619211632cad1ae4cc468832a2ab89993a08d1145089330655c3a98913e578568a598a9385b8c515e698e10bb0c5284c304c4c527c6495525223e1bc99126176578c31a61333143d89b23e4a4aa94f2dc2624293b32c2529d92728ebf84c8ba95aa48468754b420c9d59c870bb0cb2b4638971a649c618af1c2354a7)))
(br 142
(br 144
(k 6 25 0xbb5757916a1bc659530538c731ea196732654c08b5bd432e65acb3a36176a788da8e25c418cb5545bd2d0c55fc2dccc95e26e698b88aaa86a58a193a18a2145d94b28654469ab259430aa7a4e2e2a28b396f25a5fd95)
(br 186
(k 6 18 0xa5a8609daf6545551662bc5396f09f50c234c712d2dc555592b42c4d315f24a5a8a1a8a29659cbd9a128a234889712a244871)
(br 88
(k 7 21 0x143021d1f29e5d89716e614ad1550a75bcc716f4dc345651555a42b49d28a2d44ec5e54549429ea4a4e0fa5c4af0ad8d72b45b94724e2bc5a9455445e45685ba4a388a294918221446d3724e50c509690a22bc4c9510e25c4d3)
(k 8 20 0xa280721e4c54ec9697b2b613b494832a225a93a9609752d43057c5d88898a9da9649c509433241456155f0c55c5370790c1314508659326984485f14e4dc2dcd107913e2bcc52344ec928792865a9790d104c92271460caf1261764fa962b26b89d19615a638c19820f2698c1a6e0f23889d87949461a921a22764b54b0468bcaba15a68850a36c88a514e4b5431694dc46cbd96925a4dd9d12d0c532c5388b0bb26c4dd1b2be54452d435542b252937276a28514c512e22c8d93a14a27cb285b9960cb15e52857ab224c5b8410a5164389820812943a87112e2cc6b912127294d128a27461a9228a12e9d97b0c146c5ec5b90692814f13ca528a2dd590e22ec295430a52a65bd2712d1bc294af1320c55152534c87))))
(br 106
(br 146
(k 6 17 0x2ec30452cc912e4d82624b9762fe5b95514e1928d95731aaf85d8af44c52cbe96a30607925cababa6285686d12a296af9bd33a63457932113174aa8648fa2ba4c85992a1b4c69a62ba948e1)
(br 170
(k 8 29 0x9f1211823a852cd32bc53a5a15a9b9333025846354128a544288c68bda5a59d3b0254af1a629c4f97625a658c316a304b08854a4197504c49792864cc6999d36a544289293224dc8d31448418ca595a3e8908c52964c8a89430ad52c699652826054904ca429886289084858318cad5f45d45458d57c3141224b95a0f2529892864dc618b30d329ca495f182ae8e104692a32c428c30da1f4ae97d16a12e359790951149b9120ad133236948811829096e15a2dc698890a757c6494f3121a652c9d8bb2be264c50c52be52c9509355d130752be11a6997919244c628a3a425a43e91b2fa08d60ca4a6e0f21065a49512e9d8c88c12ea214a29112c21f462a9625a4853328638559)
(k 7 23 0xc12d211a18a5e4bb16617698a8a13b2826e545161574be9a716a384948ba18ac286d14727425591089159255830254bb694da8b52f24a44c49f276b380c11d5492eca38b50da44cbc9852c222662aea2524c47d079262568655450c52ed2109f262b28c9)))
(br 146
(k 8 26 0xc927c35cbb18e15a1062b4bb1a21766598f2a622c18352cad0f62c44c92e1923885689955c2ecd718615a63abe2bc1824d96a28e4cc4f84da964e8ab85daf62bca7a2610e25c3e84889692e2c4a391b1594dc999531ae56856a261924e85113726409ea596a2269496e06311254c8714e5644a8ac8b625ac581eaf24dc2ecb312d12d16e54c8715e174ce8b21492558d2261e464852d2d28a6343c8952622c47d16a0874b43c8930da5544287d5f44c9291ae6983f96f15d2be1e4b797f1ae2a65697b52c379af04ba626749b8bb2224ccc906393325cab8ad0f25ecb0ab22665bc8d8c72c23d82eca534c6749531415eac8792be254e1)
(br 150
(k 8 29 0xa4857cb55d54b252192318a490e56422225c75182204488930aa29c2ed9118632a5b82dcad28416856a626b5552ca142a28a5812c831424446493b28250cbd888a6215e1a95a224a50608c75eca28cb12e57c5b82c57f18e2245094a3e8589a60aa1d43296528a6545094f31234c2b5294842deaa8a72922aa608b515e0c65d8530ba15a2ec5089b2663d89332a16a31c5796e0ad2dc8909493114e2c44985f2ae4cc3795a1f42c4c71313243589f1422bc52cb7294a28d323457cda9290c950c7108704b96218c2947f0ee5d8d705692eab843a662f6378a493e24c618af14234c950a127456c5a95f2fa5c4989492ba564578d297b0d615aa5888a662bca50872b6108c28ba1e42b4538af2542b43504b95a2489d0e2594a28d30af304d10ad04c45897655ca194f06b3446396f2764a4ad294618d719259527)
(k 6 15 0x2f93713a35c5bd5b0b71422ecac89d14135c6995f57456c9bafa2865fd4b0949312ec2dcd70aaaba3e89d44c187694af96f2265643c8bf942ae8b532c44c2744f92163495060afa2143896126250d75)))))))
(br 97
(br 100
(k 8 22 0x8313609d16d0d1668d94e1dc49412c928330be318830d6478552a235c24a3996e11b434478e21aa338af86f27e2845298a21a242628952d41bd1f08515f18a2dc732ba4f86284d92a1273545a9661272cc710b327c4ec9e9832ea4848985d0da4c4a185911e53805cce92a49c5b93116a5889e89525a2669294a03d314658d713b18a4a9420e203d4fc9d98a4351d01ed3d3144f94d25a49ca1aae4b84f46aa1a2ce5649089f2be1aa9293d0aa96931125294a884349531421a1c43995f254479620c657c9895525a508939252864449095111e1ec3289b1065ccaa8951aa42829ca89694f49096d24a1c44392d10243458a3a1274349885d27a47442a9a21a314b50d509514262a825d88e86094a04e9621e4654943394125a4848995116e1c4c7)
(br 90
(k 6 23 0xb10a11065b96d24a16425c890234dc4f88d95e2da4852707255c1423b8ca28e4a81b495384474429510e651c8d8bb2525f4b491f26649cb093b2be4c4ba90d121494c528209749513)
(br 106
(k 7 28 0x51c8695f25cab95327637c419512522bc999852f24448d96128a3140c14b4a18df1162749b8af106584a092a24e628a52224cc8dab24c449d2104d966434488872a2214a08991c24c4368af16e2942c8c555412d4344585d0da4849528221c4f8831121bc6f8af16e444b08852364c4528c55d424a969491361349b859112584368850ba5f4ae8871272745b89b98a2642ed211e435913)
(br 66
(k 5 17 0xb31bc9f8c549c6b89f2aa26e29c5284f2524c4aa85f11e4951b09722cab862a6647c6f8bb)
(br 160
(k 6 25 0x196508b33145b91324e0d53d0c55145396d222094a7a4fa6e18a328811122424448f9272262949d06293f16e509ae3044892d0a120ca494d)
(k 8 28 0x4a8388b71664753d31429d0d09398ab3824e629610da51caaa6e46ca690d0a54a4b388f1be4cc9891f2844345543d04a5b4a68c70aa22cbe94523a19c6f8512d25889b8c51a222423649d3724a4396712a37c2791f26235c35d0d2742844745298a35c5648326223a688598a5194474751252c44a9671be3c8bb13b1422e226c9d97b04aa7aaf92513b564c18af8ac89d11e5e4b8a7693a1a1e432c508af14e2cc4795512227c26c952f656c999711a2224a194a13d254a28d109f1c52929a44449c444a54741425296e9686284c525294a894329a56c4b5290d1474a991126646c09f50d2d26631caf8df29a54c9891d23686aea13716e32d1d12a5b4b08d1262116474c52221592d25244d8b71964a52d23e4c48e9534343152526635851cb891d0e1274478d712a2ecc548419d13))))))
(br 91
(br 181
(br 105
(k 6 18 0x9689690d06489e4cc379625a8911665644b93d11d18e528c18c61662bc529aa11d1f49911b1532d4998af1aa948284b5262264ae87112e4f446a4227a35513)
(br 100
(k 7 20 0x18c2b4a88a686313cb682796a13a06838ae250448a9612e434b114d24a9985a9762c653c8f8504795645d9aa2e254ca891f07221448947036a1a588a1176564511710929311f450a9a15a8e9333266545da42073236aa825d834948e98a12e60c484315832c23053f15f144a0890a6224425c7326643496a7a0974f5130929132b4c7)
(k 8 29 0xaf9831530358e2a7e61cd99772de564a5a7a5c43c98a26c5e54504e87229e4fca589e8e8949aa51c4f4910cb2da1aaa594120c2968e89618954c5094d2da5ec4684b98a4a4af09725299a6e43414ab884d8504ad0fca196d26eaf88685a5940fd2514b4cc908554ad5342b4609633541e4358a22be64d294b413cc18911765d460857c9494308d35c9f92124a9695306352c1554d05a264ad1591768686393a23a578852c42be60d3746c26c50a2625a0bb2c55f2a62b49985883587f24a0b14956d29268852c5124c52c9b1253554d0bb1e4535290508b12a29f93125251499996081162176b88c12521f85915a1148314d065a9a4ccb10b160d370732de50c4b90d1060ec3b95327e3d86593102d494d19910725b4608a123a1122889498a25a584929454dc41a422425346aa8203d0e6b68a1306494588832643444ccad44cb5)))
(br 187
(k 8 23 0x688bb18a13e9296a236c18ad22654c9e85093d2264cc4192532c2d49d0a6a426a90d08eabe0508fe3588d28e2140fcad26e15e5889d1ae15a5d8144b528c9ea9a2824c8870c62cd4b11b26624e2369b933093a3653a4a5744cd3d0c52ec2745a88d28c50850d5f0c528c2751b1428e8b69270cb57c8e95527a8685551b2964f44f4bb504639920d394a47c938b132a5c4928bb47455443a1a10e5344e9aa26494922175344cd9333065ecac9132ba29423a93a962a6b387109122452d3d1591532d454d1d2aa4a4658d543412c6a96631c2363453725259cb096d28244c9892127a4cca690d18cd3)
(br 169
(br 101
(k 7 26 0x14b13721c9987b2b42885a9064b8d313215a5285692224aac8a113f434192a59374745357525210d4cca491d59c34c2bd87192588a592123aa2815a92a6e9e8aa94527a898648b50fe4a42889b14a2844c86328a6288e8ad22626cac8930a25bca694510626e5098e0c72b4b084b9aa0a25a8d325251541)
(k 8 31 0x25a9a6489287e15a868c50c626418a4b90e12e998a114a21a488d306b1a62b4d708e93d53c8f8832962b4c395f2c629e9f85187f35c52d135ec49443a6e0b513a20cb891d52cb98a713228c2d4c111a10e62821cad112344434c51322346906491d1f4b79595a4528912664a4a194911d4dc6985188311a6b8a149c1661ac9727e20c529492864dc4884953f28e50ca48b51e4a293308326e6992929e44cd5052c4092e6489110d18c448a509d31423a438d530432456a9a1921e46289baaa475712522641a43f0c920c2b46091a12e5084b92907e5a8318649aa2448f04e18aa289f9ae4d84d84d95a6382d4ad0544d15351d11d1a63183198a23a5085113224a4a4308c118a57466c9714d4749e94526c3446a92223a244a293327a51c319294342b58b1ae5789e825c60b36514d504c54d3549ea9634d41))
(br 175
(br 141
(k 6 16 0xb127e584a794707f13756451c588a34fc56a4a26e6a89fa8619252c6995118e285310c75144c575064a62b385d93124e89827cb52868f858c9296a9486a94b29a56541)
(br 155
(k 5 12 0x25c4fc8984746f31ccb19b49cd98870d32c40deb19465cc31943)
(br 137
(k 4 8 0xa516a2ec1469e99224a568bda5228449527)
(k 8 30 0xbf92e24e9f9113162febd85294229eba96514e4a42fe27cb88d728e12c3e90d1a25942b49d52c9e8b114631d6d0d51ec30aa5a3a5552d24a2146289385d8961472ecb798f66caa89291d1aa514b397b2aa9f9b311d2643d9292d42d49f99627e14610e6287f15a4442d48309fa9a5fca797110e314ac8d627e8e83147f1822c45089b21a20c6309727e20c1a49b35418c21c9714612c7313f32c3148e8b52ec1e45196527a4fc62a8224a21c4e84d2454b11f1ec63992252b984f4a49a326249c928630fe5d87718e32cbd9a6151314938891a22844896d3062aa245251255d4a485aa622943368e9624a46394504196a2844f86b33e2349f8c715a0fc4a47913a15a9e8cb0ad4442b5590d147411abd8ad21d2d0c199b13f5348895d292b69453323149e8c180352527ab688898a648a50512444c887142a58638cb27e534a295513d19698a8218e1dcd3069ab227c1e58335563))))
(k 8 23 0x21c5793d1ae51451821d3312e47d710cfa3e10e29a5095e18a9f8c4857a9a5a82b4d518a1a49e860b365144849313e4dc9706a8b51a2294628d2304355454943365187709f26c398972ce50459a661361a431421c9d304258c6a58aa9374a41aa579a6316a18399492fe11e294d338620cae8373066bca08970974fc5bc4bac61a65344bb363d85a8911a65049909b15e8984380b4b552c288288ad1a243411452cd521c1c4770875b45b45514a9688e91f5a4534c196f50c66cb1b660971ae5c4b193f4b4628a708723c4f85a8a22c6648831ec4b4649420d521ca28a116a2048fa821922e250c4f9454b463141264484318529aa6984948744c2425a9410c647cb189f27e495292ec292508ad1aa16a8682bca319d3252528647c132aa9694fc51469a5224234d7114b5051b)))))
(br 157
(br 61
(br 111
(k 4 13 0x4ba5a5646a97128e4c4928c72aa47c8e8d1)
(k 8 30 0xbb0284971024348e8d116a5342787129e50c2949f2ec4e84f966968932a22644d88e98a06f13f2e24b89d2ae5190d24e708cb05d95a4fc4d89d12627a6291f2a23848d94d5042ec2ec418cb2548f88f236274598b511a6a85392544c0d15ecbb24e2749991b1365446290e0ad122344a289d21a2c4a09492342c4a48968ad494a091f13e2748e92e24c419811662646298e0970a326c56d3d1512ed1d26622292892a9a5cc24a56a4e12531c9d0bb1514f4950c524a5a8998b4a4a44c8d94d5848685991d21a56c554c72e655c93a8629a988b39752266a847c3f98d2865348db4a55c6393f16a49d4109296749ca1847a7a504988a1a9e2864f91d4b429c2ae3f87121a1a4ad87d1025848d93f12292848a4e594508939252c421a938b12545745393e12a4285293f314434ba931604564d50b12ce5a85753f32c2828f8832ca13c5392d1624fc35462a4a2d43151d2362c2508c72ec55d1357cc9))
(br 137
(k 4 11 0xaf03148731e31c5da7a6489ea6e2c45a8d5)
(br 79
(br 100
(k 7 21 0x4a85d8a5888a4a568a313a2d57b0b51766a896a1a15d12e50c4688e92531cad0309aa5d85694128c2b43e89b1765aabe1aa50c61d2512255ca08a315725c538aca6e5984349716a6044e962038ac2184cf97b30e9e957098a3eae89d1254344f4511416049b97114224a4c41ca220728d850a3a62835eaa8bda7a2451d26e4c551)
(k 8 32 0x344aea6e514af92e5e4ad94912255c539412ea59c4188e942444b09310315871665ec278a716214e6f8cb1065152922252c2aa7a2545d8d50d127a12e5885515e5ec43895296252444cb1762226a825cd54c52d08d5645553308d1962ec6a88515e4cc6295123a29d0d11d46c12ea0a3e0bf95d58c3ca6e5d44e8d515d1c247d4b1a24cc9f91b15e37c6397b2be2be968910d12c45d85d8e113c32c8314e26d250c50a587f2b6584a49312525a4429453448694626e278a112a2ec4354d1832ae5a54314b21aaf8a4ace2962ed2d2822a26a89b88d10a3c83589525a2946a92526c7085d96229cb5))
(br 112
(k 4 6 0x14b4fc2b49495e49ca7971)
(br 73
(k 7 19 0x14e15a09b4fca7a4a4c48890d32452cd514b344554324c532c49caf0cb21a5089ea82236a185092531c494948c716246c8e89b2c627a93857ab22a6648a314250d3708e892a7e1c43256749c2bc3b0aa15e318579363542bcb309d31e638578fe32ca7a5a0ad344df)
(k 8 26 0x2c43f823c3faf650c1fd2723a29e9996324a17cbb0d52bd2d14b54c28ca10a11aa599510631422cc5d98a26e25aa58a132c24e5689388f4942ae4786331426c47a3a2a64b8629962f6a893111d2ca8d8938bfa5a20ca39532ba56cb99551364f48e931434a183188e8d512a5549289133e65830af64344e8a104f29c434929651aa25c6294b2ce93853aae2ce8d8b131e24e2eca989b2ce3148f14b1252b4ba8a711a214a19592ce294588bb153314ad85f28d5f1112be50c4351b11a15f3548697312e544a18c50b31a4bb0468a515a4d95720c4e95353cc90518c128649ccc8911624cc4086312514a66cb9955266244a69662544e8a58a59666a892a360f2274568b1312284b896714b4f48e88d2868684a85198249c31abe14a4742541484f1468685298a5a4bb13d2c25344e8c1142a09922bd1f06891a284df13d14231499))))))
(br 163
(br 67
(br 111
(k 4 11 0x4746a9412b64a43c97b2a64c492897)
(br 98
(k 7 24 0x2aeaf851a961764a88fa825449b88b13224a7097114126e24a9995f13a6a89295711652d3113d24a18ca988b44c94892a3626628c25c9f1326b8a58e1514608608a513e5085088992124a12c8f91b52caf0b314b4dcb79452862ec2bd1b0c949494a3a0951166a9292622146093724a1aa5989314228c234a51ae0d14951d0af1b411e4c847ada9e82c8950ee33a6ccb30de14a519712da649a615a3248d8a11312ed0d)
(k 8 32 0x1aa03752cad0f65cc4a95d2d2484ab88e9314343554326e46ca0853c8f28254c4fa666485284a4a1a3e23cad9930c652c4f94d2be5d88914f045a3e17c8d0de29c478338bb28c498234bb18c2ec711634944f95a08b2c44f9492c629460a3a04b8a189e469673b6704d983310658c26c6716f5a427c772221364084b2ec2ec4708d1542355b35425d5709f11e25c3792508f0de25cc94cd2d0968ad23a46cc92842b44b4a5982578a48a50fa324b6827a1f4458b2124968bb2942ec410d2144388791229289690214d4948910a0ba4f4931492343253114609297696913236234ae85d0da1dc319532624f43e8932bc19c578bb0ba23420d3d2643044284d2a6588a112d252494c186088357c5d8af474d30304539330ce4d87313e354c911a4e8296469162ec28cd30d32cc498af12a1a64b88513a2868689f3443245d94913a2c46890d544354e1)))
(k 8 33 0xd504a4972bcab96314619c4a84b31653cad98a5342a8630e24b45083a891106304509a61a65887708d15b34ca70a71ec4fcd70d716627e29c7b3242bc3546996a4fc868771423245987146c3146a8992da16a494a58d534c34ca10e229634d2d23c15e988a5a4a434a096327e15e62857a5a1dc1dca58b3324508d726c23cb589714146d431be0478472622444b93d1622852d24a1aa8691d2ec1429b9452e257c4c98a0d14b4a313314237ca68992a229c8d89b1bc59847c5f26e1344c9412621dc578a712a15e14b46c3d9332e22544c93128222ca312e23a5d83aa1a6283445d4b43c83152126c15a909aa12a5896a0b5344831ae2be1aa2d4998ad26c07e4d94b1cc4f54314f25c26c510d55442ec2894616612e0a2a58a32ecc503f18a28c318831363d8629ae6493e13f2fa2d5250d73145994f05192e604a68a72960ad14a214458b53152527c1a635cac93d1669296247ce1))
(br 137
(k 4 10 0x1921929298a296938d72ba282509710b55144f551)
(br 79
(k 8 21 0x5ad3f4b44288e863ad6575372f62d453d5b13f18a5d8c9943176142629711115ecae9612a264858d372f63148898712a59cba94f176c08889aa1294b4868950f65ecdf0d525a604ac8df5044a5570c925a5049ba6212d1a28e95728266c315312b2a5868851a6e31c539752b22445d89fa5a2c48894f1c29282349896d2824f4259832ae27486a960fe568a30c935c444c287d2b235486955314638118638649762d47b14d5b46a83254d0bb2d450a6225ae186492227acc896a1a176a495758c29a96a5225a18e2ecc914a354254a1292a1a3e252296315312ae32c9f86aa82564c08a10c94743145a8c91629b88e98e37d1b)
(k 8 31 0xd304ca6eb69b12b259c3f89b2ea21464818325d214fc698c995e4a4baa4a26e989510929554fc6991d192254429314f4a494129a2aa3854515d09553d43092aba47834d3718418a9f9433542bac794369412958c9728618a639572c25046894f15e34c989496045549893d4341c2928911ae534ba9671622844851d292434bb9572c634c4fc9294d18e294bb8c92d6474b186f33632d3d2625a443ade29e2ae9ba220c9142574948d52a259cb790d286ad84da9a5249886b31650527092a6e5346a93d2823841f84b2ee26c3f81c29faaa2aad794d21a26e8e8d12825785c48e89d29a4344a89b28223c51b5e438a113f32c4dcd3049c971bc438572ee34cc913f35ca2a960d7284df))))))))
(br 111
(br 133
(br 95
(k 8 21 0x282196989272c25fc49d472c635c2b549131171524b384c87d15e2b4969ae2924b8af8ba60c504a3a6a2ac60d27161191554b713148d2b0af95515a0966a8b115649c2acb74ac4395929a52c82ada147354468b125a2aa508ad14953cac8414912544c4a78ab4ac4fccb04c92ab48a385d50c53ca3a4e262918a4ac28f83e8d52d2544c29792fe2346b92b12b4b49396126a888988d52c29483e8aa95a4d422caf0f624ca28c30ca14b49cab12a25c274772d228c4a45696e1562756114760424c6106922525)
(k 8 31 0x1230b12b43990e14210e55983316524ba9592ce44555106106518439224fc3b89a93113e5b410e5599626c5194d2760b1116224409562dc9189b13a1cc3b94f28e19c42a4a24a48d270b720c2dd4913120a4891134448c529692222043b90525c14a8f90524a07d5549289f0de24a4b8509234c4b131c5d4658b714a1dc244974ac4146392b24625493a8224a04ba4a4b55528a2843b94910627ccb2562b4498b713a49c415470b14c44ad4111a578828ada464c84b5050ca3443895b26a27ca78ad24a57cb38972824ac4a94335c142a1848cab47c47c992e251c12e495430e24f9752ce12d554889290961c4938672c44944a4a3a3e52861c5092a51c389351ae6b4cf98324e20cb094910a294b3a56191284214ab4c427458d05164156a59493064ac2852d125414285552ce3289596e1424ac91a82618918af149414988710fa264d5))
(br 145
(br 130
(k 8 29 0x508a285e4c0aaeaa98d16e6893f28e155284388bf28e30c6a94f2ca56c4eac26c45e51d3220b7344910b747c50d2914723e6448e8832ec312689750e25e4a194b2b2584448850b113e658590752cc5b8c31062fc4e82fd693028e82fc952ec1a2ac92228e94813e589a22ecba89d4d41c45f8910913442c87f0ca58444aba9282c4a19a251c9491f1552448e9915441424948f959106688589762ca565474b46a44b4aa9a2674c89850d1584ba86d15e53c4195b13a4a43454714347571)
(br 95
(k 8 34 0x418a70962ec3f9432aca38970c61543e893112084244b105a53c254995545b8be8afb2a5685115521c2552d09947c4e8ba8caa8a2acc686aaaa49c194bb10e32249c20dab2f64aca38b706a56a6208728e56c5a5a71561441e4910ab2ecb11861623b9950ad58415656a6212a30a4a1222c43e86a991264a292d28259450a5205907d4c4caaaab885584b4ad2c45548708a0a42c87109522421c6524e53c6451f13a2aa5b8d52524682b4912622842849518615651d252c20fa30829c912c24c4d50a732d0d125058922594c09565c4a886926a144468558e2164449272225151d)
(br 106
(k 5 16 0xa294125a61c9393b28e2565d92a29c9b8a513a1f45b931)
(br 88
(k 8 29 0x27c8e8910da294870de61c9594715e262639270a54dc9286b0a129c31c970be1dc4ac0ea0be4b8355544392730ca38a71422aa4f89309119c5692a12a32c710aa92a49c9b89123a2b44f9660ee49c928c70e25d84a8ad1424e831c9591d126568ab14e4dc8d16e03986109649d3528ac186f15b14e4689bb5a11acf98b1556448f839a220ea9286d087474254508a7095114af15f09d12aa184a95e2349f9271551429b87b14e116959562862ae92856aaa2144992729e51c5d88d19627d4b1554c4d114510a2644387914a24c9495d18351ca897114e4742bc3448d10aaa89108d2b4ac8b316e4947d)
(k 8 30 0x7124a23452840ac21561e449c8704392d2ec4184892555c9f94f13b4dcd106b15a5787b0ab17640896a3e51c66c5691a1cc2547d1612955905397655ca110d2b22e8438a72642949313a17504989725aba99127e49c3f8ea4d4950ba194368a523e2c29288530c2ac618618aa92e49c952cc98853ccf87127e62c8690656caa8d111a29e2948692a204938a989f1761a29f88d09f24a30e8f92a12a93827c3189527e6598b1020dc2588911a49d0d2565584b91624e09f32cab2842b42ad7124c344b31311a21fcb292528a2444692712a3e8494bb1dc0a14aca510e434938bb2e24742552530c25492892986a38558b311a1743b8ad10e29e8e93a0a253c959430d61e4ab88d156262938930ee14a598970fa4ca9610e1e42b45912b2345987d2825d4888510c22042e8891411a21f4910872842949907930c53ca713a4dcb704695a20c5b8a7176294c7)))))
(br 130
(k 8 24 0x9b89d8ab254388688ea4943686890a10e5084c9ae174be9590fa0fa638a18a12fc31cb31471564e85ad1d11260cab9471621ec5d8689911624dd3d1634b4b889e8415644f56d0b1494b708712a604929712c22c4224508f65ac2b8b30ee25c9f8b730655c9b88e8fa5283455514a1128e8509766584e89d92a6a8488bb14d284588752e20e6b084ab7a12a9684a8e24fc1885295949420ccb0914745b9861622965b8cb1862ac4c8509ae2445856d176142328d52e254529)
(br 157
(k 6 21 0x1862ed870ce254ab09b8a52ac54c7915d5c4222bdaaa18cd198f1766586891a06891152c618952ac528d515e93844a7e2ccbb92b2ce51c6387b)
(k 8 26 0x1632f6588d510654c578b585f81c8d14b49f931252176928af2fa204889ae2c44b52708897e1661fd8317b17ccf9271361d42359115e9b85f84727454c8505797e2ccd52ac54ca798b2d64b8a509105508d344588a10a11f4b8aaa4ac4b89d0811834dc3b85909a1743e85f16220c6890a51c494b58ab0c64ac4b89d2fc5285f92b25a6a96e25a142294b731c09b0672445787f34e28d530572953731e03f254c198b2ae15c5ad8f23a1ac4292e296438bf32c2541a1254a14b4989470bb2c44885d8ca12a262969251625284a93228e2d24a96b2fc4c41d52d2c21e4d50b11aa204c095123a4449e886932494239315545348e95916244452957214c30196ac89d17e4a4ab17b2cc2d88d1422946a8770e61564b94d17b50c2ac6b0af22d3728e2ec4386a98655d77)))))
(br 143
(br 107
(br 86
(br 146
(br 100
(k 7 24 0x628564710b22549695d2aa6848893d26244c52d212ac156a593609f28c4ba8e2a612ea18b3136318a998e2be3148998348c4fc4f8a9a963f8918999568a83c94f22650c59a4e0ce1eca194f2462461fcbb94755c4f8b317b13e44cc742c274b7)
(k 8 24 0x16b24642c15e44d11246111555950796949f93d12228c09948d955a48e84c8ba5f84f8bb18a378445231d42fd2d0694bf24258c96969096214a589f27e4dd431464cc3796216248c4fd4354c4fc8593617e2be3d87f15e26c2c54749c2225545ac79314488b127e18c8685194b27e5f84cc9715d27ea189148c5352d088a464d8a98a9a969383792317e858858972461ec4285b2ccab09493d1a218a9b93f1225587d0c61ec96819c8598a2c5a715349c869470ba1cc49c6289397e4dc9710b15651c3793d1661643c8b12423449693e1fc2ac9b0970f64fcbd92d26224425c578910d642c5dabe18e5884b93691afa0914b44393324626c4f8af0631fcb7))
(br 134
(k 5 17 0x12d1564ac4d8b311628c2d8650de31c4a8971852ec534589922fc192af92718a534c1)
(br 137
(k 3 6 0x1cc2ea7a5845890b)
(br 138
(k 7 18 0xa1911142156648d118e1cc4f8a18b73156b08d1741561c44687b2e2648444ab3145786f1762565babe11a4441e53d12e2541f43c88d12a4fc234ab27c6311114b156a18b72fc1c46891126e31c648ea2ae52cbd8bb09e2cc6384fa664385b821d4b2ac25cbf1921ac8889526e918c1)
(k 8 22 0x2964f42ae216b8a5a1bd5514b1c409542cc092912d67ca8921306564a6a86b689905598a25a5d96e16eb084b85f1768885ed0b3042ae4aa4610b0af97e42c458af18e4fa5a2b2a98468be16d5acab0bf1bc2552312d2dc4c9615d416e9b84dcc91828890a04902c44b2fc5d85f8de4a85d28e4f52d04aa9667cd6959182c29830b88a1aae5b52d2b212a6086f5d41697d2c210e554b71435744dc85132a482da286aaa6e4a5812ea684b893d2a215550cd11692aa888998ab2142c52b09e95652cba94d54c4dc2ed6d2dc296574c529a5e4314d11c45b49bb460bb266aaa4619248cc109f2de1ec52d2b0852965bcb697d2d69f8a196e5a452d2725a10e6093d5251d)))))
(br 98
(br 133
(k 5 18 0x9b95648c3e8bf182414494c984111230c9887b13654c4285b182444a192b10e264b7)
(br 136
(k 7 20 0x50c9881b4ab11a0ee4b87d3261cc3d8c710e9e9770c951c554c30af146474c797728e484618b72ea2fc9f16d4ac54ca189b0ea1c46393125649cb19332d251c8e9762aa17c890bf48c50cb192b12b2243385d2e2474608710da156428558bf3243257711d48c2dc7d13d30d15)
(k 8 22 0xb588526e54c6491504e1744549e96b2fc21cbb50c9198d2fa4345784e8bd93f22a07d5b52b2a6214a304ac41a0a48d4b2bc274368d12ac55c2348313266c578419420769593704689955cab4f44fc5b04dd4b0772ad3d24655533042abe54c4ca4e14127a508850bf27491937304252a592b1928684f8ab20a20c9b0a320a4f450cd1132434bb0439762144d93315e3196e10a4145f92718e28e4596b12a25c2d6ac956132948b0875132274c995f2aa1ec829470faa98484bf6042dca3955061414bb04e97e2ec558554ab54d3119b17e2dc9f87d2869184e9a21562dcaf0b7305250bb27a4948a84f0b626c4a89f11625c214ab0c9434c30c910a2aa4dc3992910e2fcaf82ca964cc9396e51c264c102f9762652327a132928af02dc4387f0f651c91925192a19511c41fca118e2bc9f10517e27c9988319222c4b8ab30d1d)))
(br 130
(k 8 30 0xbb13e24210a11a534a12a21242565089d2640e64e8851c429a5086aa486d09fa9ada96e2541515241d0f62cc3688b12e2145d8c35e450c5b97b2be204518af34260428c4c8613021ecbf1769284288d09a1462645088d274264bf252544b10a329a29a579430b72cc1465b97e27c534c32a254c2fd254f424412a61962484b89592821fca88a111a3280fe4e9ad0da9292b2525045792d1425347506312a12912b4fc8994333628c278950c62043791a5088b2a625c9285b86f11618c9297616e588b30ca30c3aada0578731462144acbb23a18c899212dc599422543a85098623a32aaa09293a20c3586f17e0ee508890f61462bc8d16d4acb710e54c2750b12a22c4b8fa162095aae4689b08d5843194d27e27e9b85d9561568996e1bc28c9f2a61624b8b30794949190b0a112e48cc30ca1b44b49506f1d4458af3442c4244711430e2534a590b25a5b44b94219426c8b0da1d4a887d32430cc7)
(k 7 26 0x8692a55a4e50c1fc9f0ab2c4324630c91622ec6090a17e4c886a4651c06f10e6092a1e43687510a2bc4f88695650c448991464d849c6045d494204ab0e2224b72a21925544b8af0ca10a588990b229a4a8ab1121d4a19112624686094202a97e18c9589b15e1948a8754344389510a2cc458c712e27c6884f99250c509111f428648c12e608b30b7324328a3060a9627c918650af2c4bf0bf0e255a4a2249d13f554d09711a2544ba91122a8e90b))))
(br 99
(br 98
(br 112
(k 1 0 0x0)
(br 134
(k 5 13 0xcb21c48c29291a765f8af16e4fc2651324e24a44d2909f28c9993d)
(br 91
(k 7 22 0x106829130b619c4e9411252b48e9470832ec4d865aa62348894304ba2a2aa898591252865d94713a12e8e8928b60d1494790834142349f48c266658a093341432d3d23a4dca389b13750ca108886d2864849b2264943398203e87a4697d112264938ad15f1fc9492513a8d811a398af1962744487b27c4d91310e484b197315a16c938c10f2858475330f251c9f95714a5449493113e27469)
(k 8 25 0x4dc1692fa9290e48c2a97e32a23438961454ad12317c2b4730ad1d4b889d0794742344849192e4f42b4444b688313a58ca391d12e42c8704848587a46c8723a22d250e65f8918fe4f84f4bf13a42c939131963482fd1d30448c9b09907b05327cbf28c27615a494af9232e2474872d627a4948e92128246c9f0e65f84b99613e5185f1365d85d9212e2344a896b2ae504ac88d0991492ed1b16682804b20c8748caf013e6593f25245447a0ab094113a2645d91d0ca5440b28e93d4449882c95a0f6a182269ba2246830a3626e4f448d1d304a513d1591434f438a76264be9632a62ec8e82653d286a396b14323a55cb589d0e251c5da46246898a1a4210e1ccbf0530fe4750514642ca1))))
(br 86
(br 138
(k 7 24 0x14106d4f468891142234504a68d1112b388b17660c6583393d4dca490e5acba832492a7632c0be43a865284ec8744c5652d2da1112345645d95f2842856b23619646d130a1136648488a15344dc9183f82a44c972dc2ecaf861c990fa524265254ec399592265b4bf0c90a50e622c4d9232849297108d19238826d3d44425a4dace282284b88532223586586b5ac26cb716b236b68a19a24f82949389b0ae5ac20c7b24a44cb6853324a3)
(br 160
(k 4 9 0x19616650c56493a165292117e20ca68c9)
(br 146
(k 7 20 0xae897176192162b486d0ae2243c8912be9d858c9b96b25c5896e09756441aaa5d461c9f2264a43022ecb789716950d5925244d2312107f48c9911107d32425d2316e4a44c83d24244d0b1231622aa48c258bdad24385553b1760f55f08714c46d6d1272bc045264870fa324264911468589e93e13e3997e18222c988b495525a4b88915927c222aca46136ba8b71324a44b4648d11122649493750ca5)
(k 8 24 0x750b150c0e6574a52ea28c908a1b4a30442c2be39a8613c574b71430fc8d252121182399292c64cca98ea28e32d231232b25da5a4ec554969062aa4c81824693f19615548d590a15fccaa8628c5551147415426458a3a4441952d2165f85288584dd5514a2d2a48d12a6a181950b3052d09f4349d8a49592ae32c2c50b22691890932058ad64a52d2265b9611232fc8892e0aa89742c292554751a24f8b7176968bf1324ec86a9a15f2349b9431492fe2fc4196d0ca4845d8c119696a7a11d12eaa84f9231065352d16e1c4899922ae3049d8c928e4c4b091123644d27))))
(k 8 32 0x4b8af23c598bf13628e93a4a09b234618c113e6884caaa0974948d8cb2823245192d32a5547509b5d4534bb112146192608b32461925b94d13227649cbf0b72ec0aa5f9510ca8d8cb4342fe44cc124618250c9e8a325a474a0959102a49532228a83245351525a2fcba89193251c3a8b14344f98502dc8d0e632445887136384388650ea54c7f276828c30a632ca102eafe13c648751461a4b89792da184aa87319646c27c4d8a33450b11d0244a11328e850a7aa19052ae58420a2c25096e196ba82e91a1ec4793e097344608cb28c304618ca44c15e6589912d304750cb2ec2851b11523644c5191208aa6e44c974441d423d0515532c6092724630e4d848c652cc4f8bb11238525030c588bb57c369810c322a15cb991d574be81fd3b0da53ca3ad22346512516491892aaa4b44f90b0c11f4a09710a160c3c96706d44c82892a36544305611466494a13a57cba93725a61d31)))
(br 95
(br 98
(br 146
(k 8 28 0x2ae4fcc087924e2da07b4ecacac22ac5b4510a342d630974a44ed310ab0a327622c4a92127d4b04c49f51cae89520a6355f07748c17421cbe9325d827c71176b48a395744442c3d8ab2ae2dc2552711646c51827a4aac2ac8bb22a574c908907d1464f84d12a444398c31562bca48c9176aa84f8bb3845543689d3042b24ec614341a4be9230e658c3e89d26e3245b95708f49c8591b0da4fc2784b93e13e518649115a44445989f2ac1fc649160d257855d47276708599825684c88320a5645d90d13a1ec619211825a4b505d9270f622c64b32156264c107d5549484caba2d49d9490f22251d)
(br 106
(k 7 25 0x970fa52427d6d1322cc2683d0e616e3f9271762ac57819c3c90e20a3995706d16d4aca39150b21bcaf24e46c5b8558fe10e4c827c7d28c4c42bd1b31e25c28d0b2460ee5d9631c249c38afa468aa99226e1a45182924e20c5783488d09a88873292246388e12b4544afa1a0ab2345b8971551b45987d30411a2acab9215048593b246544949492963247087137a6948882507a49c869852540e68d88d8ee0e6518a091a3249d)
(br 136
(k 7 20 0xa889594b1164ec25c958a320d3d083156484bb1515a41124b95715a276b0aaa1555b44d0a5a7a5b49da822aa1f42ec8d13a4a88ab6a08352c4aa461462d64597727657c559232169b851c7111d11e558a32163043e8ad17657864420db952d310870af4ec5b8c344c2b228e61a3a3252715f0954ed1b)
(k 8 27 0x1fc304a322618c52c9727e4dd3d1212c63055509732457c5b10e42c9d82763496b4f4ab0c15d44585553d2ec4ece108712b0aca9228e6094114b4a4aa8959060c6898954f49baae16e9188b1764ec73050a566183084687b19214c438e2284559212824dd0523a15a1271869b81ec7d28c9fa3a5a4ba9612424a4a084fc7b0965ec0a63887f28c5588b10e82843843a3a5d8474711166046086d0b25a4ba961282348a395f2de49c8e94b14711d13e5bb2210e6093b2429e84fc6094b134558a328e2ec504ad27aaa852c5591527e49ca327642c918c310e4aa8628625252c5b91d3041cd512d6182474b08d21842849f15130c50cc94345543688721a1bc8e90b28e5782bd550a493e2dca886d1325ad6d1764ec2823855f15e4fc9b99d4546189593a22abe8ad14132424e52d494345f4aaa524c51b))))
(br 106
(br 134
(k 7 18 0x2465553f09faaab695934a27ec48b1af6154524630c316e9382055112726448a7613b51c3b94d2ae2ac9394916eaf8a48c124a5b45588718632c3f89104d2dc93a8616d584a8a5611a2549395a11a16e518b31564ac569922e2304244b710e2d46185190218d2d)
(br 146
(k 7 17 0x12e8584196e2545585195a2963184183f95a5782cd470ad4b52705b90642cc112715a4a49193b4fc4fc9387116658d4304795a2aa3d92325a2acbb0568712224a8519021021f49d1866484e8990991c4e09a10a30ee4a91113b3244b4bb0ca31e5582795a48825c5d92114b18c9fa861f42786715628c9f09d95a1662b54709f92e57c9f1764b42ccc11272ace1)
(br 86
(k 8 24 0x4384b16e48c5584b8731121b44e8b553408846a365542bc410410e211c338872f659c598971fc4b45791b286564a389f07125c2095110b196908621712164c44186f0d62ac8d70415e96846a624ecaab2a2262ac25976098a5a2bc4a50b1c455d372264ec90a4e12716e192a68822344f803956485411271a51c4918afada614bc8c945442c5b92711a0de8a96d1291b42357b25607f2ac5d86d28e25c1b87315e59d2d13229a4392227e1211fd4d2d62545984890655c3984685baaa8d8b5a762bca383f9552ac4ecbb0992964b45da464543513728e1370ad0b12e174254c907b2cc8a89f28c25c4a8ab2466149d9272f2252aa8bb38411aaa8aa90e122d18c7a265b4234952562aaa189f0aa8c65b8ab0e249d11)
(k 8 27 0x21c5342445da5a0ee4e92a42c9182ec952ac25c5596e14d20a4a94612209751c952462043f8da30229aa08712f648ca89910f20f4c694b24e2ed8514d28ebe84391b2a24ec618e15d41fd5d07102509f1c44183553489a6216e0415349132427c7d0951110fa2248d2160ce42c2287b28c618519560a34852d0950724884f8da11c2464a8fe12e7097d2ba2dd550b392710e378ba8a4aaa4143843e92a1b54705512a408c303486d122b589d24e5746195612e919320ab0da2cc888811321561e88d2542685d30a5f4ae8c90fa25a988ca1462cc28d55304111254a687142c4b52714128e4c42888120a48c8897d2343224a8971021862ac43aaa414910711311f49908717642cc10beaaa415510a0aaa5f420d4d2da49c5d8c15841c55d2bc44c1f547186414224832d427d15))))
(br 90
(k 8 23 0x61a8e47416241a3693833a86186a883d8fe1641fcbb2563841c28d93e0de1c24f95a0e15249890d2344942349f55c30c2650b2b25c4709412624b4a888d48c11b4ec7b12542c708ad30412542c276858fa5448e90d03746c9f24e2846087f15e5188d8970bbaaa8688d8ce16443549246296a39410991fc318518970fe3d88da4e0b10f62256b4741ec518b613e1acc307d42c27444a562425684b94b25612551d27186165310958e63044f9425b81ccb70fa2bc5888b26e25c30c455411822c451ad22b29d85d06186a106ab93b16219cb789720416e3f8c31623784b8b7102154418b12763d85ba162eccb)
(br 152
(k 6 22 0x4942ec6329a5c4b192b2ceaf825162242a3822c3fa4a5ec3398515e46cb18cb2ce4ac9fa1627651855aea27e4f89389731e534398b30f246cb385913e284a092b2ea5b83514d234a893d)
(br 86
(br 87
(k 5 17 0x43a4a13b455112a24a4509412fa66c9e95909151c9588aa3a0d48692d)
(br 138
(k 7 29 0x3f9710aa15ccf98b2c644c2594d27616d4b2364acb38b389f1ecbb8bd97628c9f850c9f1f425c50cbb2564fcc59131923185d8de116b68438bb0ce4fcab0af883292438590da25c5d84f27e4ac518444ab2452713f07b2569389f2462348d8b32dc2dc45814c9f2345d895a4e30473)
(k 8 23 0x474b12ba5349e891a1a058976439630974dc8991a12e648918e24fc22cab08d2f65191b10d2869d84743290e2ac2ac570ce25c7f0c949c51c4ec2ccbb22628e55d4b2364392913b57c5183f8a32ac25d6b0bda229188db1e14b18c6d09ba862c43d95719246c5187d22c48c93a7e928bd92b2964fc8d8afa4e122b5ada11a4943193b2365748e88b21a12e2355527c2445541548d2c4909411922aca698526e1c493aa212a1062c4558559169292b30a28c25a4b93e14125d751554fc554992368585d89390e2344f8af8f624ac984bac224e4a896a4612349455aae29a48cc109f46ce10318992aa46c4183192e2225987904a1ec55c3d8b321c4848f13e24458a4a1644952d13f0d4b7)))
(br 74
(k 8 20 0x23449d3b09944428c1f49f32457849cc92ac27c3909da2222c6307112522293986286b58324871861b44485d0e65b4578fe21a4952d0a109f2644fc8d26e4452315f2861cc488c324a49d470919822869d8ab19630c4f92524e244b10ba962a88e12160af93e22a6186350c1c54731a48c5597b13f15e858b6a5a09f28c598af15651c5896f24a9e89e89729228d511250af534e10831c228c524b10ae1dcab99d10b5b49693d03849946c9f2462ac4b91a8285589f21618c9d)
(k 8 23 0x25cc11222bc558899924a44e8b143428e86ada2c64552d23404fa1a268c91622ac8d146a182dd55474c291126e1c428c5b8812d248c318ab08f0ab2dca18578b31cc5189706302b2ac8b1068e88e8ce21a1c49f1474b411d1f4b715628cc924214d30561018620491a862dd4b27e8e96329a5849092d22485a4a0aa93b28e1843e88719222a8998203446ca693209a968352345342930a1c49b9420559462dc39864c7346c9d0b7604aa86122a0488fe0e29596e384618ab13e50851c9d132454918ab22c494b11613240e620c518c92dc598b11423844389125c274af0871c22c455976828cb)))))))
(br 91
(br 85
(br 87
(k 7 26 0xc108305910625c2346722610443aae2ec1b4c12ba2568698a32c2952d111474a68aa8bb49411a2421b49292320a1c43c90623c4b89b0de114c53544946a9221112948101c4cb2846310526423a5288712212292867176534d10d119622a8e8c511a354475251325a89e9211424c4289412ba3549d)
(br 93
(k 7 22 0x169124744685288d0c628c9098a29a2143894912d484ad0a541489831a7a12b2948984112e23c9e88511a4085dd274340e2569220a0a2623ca59aa204428888834f4928c918215a5a844a9a14a1c89685a0d2388bba0a14d0d54954b0c228c4288311a4f4829220ad10a48a1a2c8475430820b4d197f21a314568792425b44091329a5082a8512aa10e488488451e48894d1822045a8a314216a468b0a0a4acd1)
(br 81
(k 6 17 0x474891224544b84890e44c3387110a2744c8c112b087164c50773242041648d0c24543886a8ee418628afa3a18a868810c5274a1)
(br 75
(k 8 23 0x851144e881132224468c198a5b4a08688228892c22347913230440a2a136208568104b308aac8812524b40f662a3a25249d3d21c24e43826c54c872b44493f0761154b0c23044288d35426c6496a0792cc3546b11a246bb83b12d4f5750a59a23544285690e3046288f1025280f4368f223430859166264608564ad344164a50ad214910d10873250504952d2b42b53d11a1966a9054844fc18a4e899112344468a554c18cad11119c49527182898244790e24845283c9a236e9e88e886a7abb8c505f4152b0912560568d25342082a2244381a44392b2b4453444089910a2344e8c10438912b4d50cb22610e44cd10762045a94a0532cc3198a196304628894842b4318570a21843d8c1132204468d113d244455130b21ac428a098a2d4670714145641ecc508a4b48686b1020264e92b1aa2d48285691320a314630b513a354828c54fc2b48f32557)
(k 8 25 0xa0868a5a4dc85913031849414a688a9966045652702e04b20c692ea21449c4fd632228981e8790d249cba89fa2605c5f09103bab2414d189fb026acae8f2216aa96f0c92144fcae882ab8fe10a12526c9ea4e90853cb19532fe214a69a32429f89f8ee66c1055523a4145992b0b532453d0b048882378172bea581829594a2143c92122620c294d51963242b49b1ac2848e892a9e19c4557714f42ca681b12d43441892a424f466d130ee4388e8a7aa64ad33)))))
(br 96
(k 8 26 0x16d474434c92ae20c959370d110a2749bae22ae5294121608111a5048314227427443428a9a3384b1762444ac8aa3a102164d504d8b2648688c50b42d4a509d2cca30a124a4cc54d0d27e34416a260512262ed5f48c176161284c523a5355f05a344928c91664353d02848316623c5d9410e2a6a4216a47496820caa96a5187113748ca0844cd131444c9f94125a46c6d16325a9e86aa4212e59a5211329a5a8a311e16a648971a2314388b30a14a49e84b9222081f87711a0ee2892927a2945996212545452cc50fe2964884b1370d61b4618852461d84293619c48c4ba1a1424e83448d22259ca688f162204bb21646c4f4968bb504314d50408fa2822c8411421dcc90852cc8712502d58520c8e94324a1f47716625c258911022ec99)
(br 184
(br 130
(k 8 28 0x9d0e2544ba9150da5548e827c19d5d31a3550b2d62948a9331361ec524a09554ac5251d3144b4bb1470e28980af234388a312e2c2449512b2ae92b3148e8bb2665f4969060aaa6e5a494aba4b4cb0712144b49096a1aa488b1046a92474c88a187d25c949152264dc524cb2ba0b16458905793f2ae24aaa2ba428ae943292b0828d5751c234c49b52525548a9851572143792223a5d9a208528658c9f8af1371bc2e86d28e6bcb994b1490da8e8cb344c287d2c21224e883282a681c49d0da544308b11965545f5291062ec909410468a396a68a9a8d80ba5a91b38a4dca684296244c1f471344c48d506a83a4e88eaa22ba4755510658490af214725612c26e578aba7e4f91d13612e2164687928c5a98a24227cbb0895542245d9472ae4a49691d2a2554c48af0e23184b96646ca6891162b68c9)
(br 100
(k 6 25 0x79354469912f22ecac84b4971c489821d2d43413623c872362ec898c54541a49f12128c4c5612a218aa08c308d1f44544c4ad44425c5112d21a4e8438c208a8f26a9220fa5884c4d529a2b485)
(br 137
(k 4 12 0x91a92554ba89b2b25846a91b1768a90d)
(br 144
(k 5 14 0x17f0b50b228c3c856a6e6a8a693a314428b11325044496d)
(br 90
(k 6 19 0x3e857cd52ea4ac4fa624a45245d90d1445348514926416286aa2292ac85d2c24548e8ba83e89ba8e5454d25226e8e88521a0b1474cb34418c12e3189f29a5b54b2525041964dcd11646a8891325441095a1a2454c5)
(k 8 29 0x15a14d09faae5d4a696b252554ad3226a86a99606f21cd10fa14430a5a444122a5a3a26455421d6d3144281761cc9b8cb0da5548e89f11a264ad18a2a6889610151aa2354d25d15021c5292e9b822226e60c87354b492725c9491d0972944283898a568591321dc830a48b492e5ad1d09120c4ac99943554475750d10faab89b8cb5842868e8ba3324555d2521960d121ca54b43149d48c0a495a438514b4a695d2c255425d375042829680898a5182b446811a56a5a46c3b90e10e25ca505928c629aa2aa4284b8f248c688994c422a4a43549386596b32e62493aa651c949434b4ad1322740e24b8cb10627c4d98a133314a88cb2aa624688d51448d8469465350d0568910ce6445190d06a30c6596d0e21f44ea8646cab94d07d20cb1))))))
(br 63
(br 130
(k 8 25 0x4ac4ac6594221c919212521042d45926e4b42e86d24a2924ac5a8509221b49b8872144e84f8770c24844192b2aa474b68a496a618b30e22c66a85fccb1f4244484a12da2eca892d2562d4c918325263450c4697616d4a55f2460e23d88d93a27e6488aafa10612cd18972ba4a49186f0a530d3701845d27c5788f2aa3243c8a132c2c2af9af16f6343789727e2beab84ba522ec57d4b09932c91a561428e98a0974b44b52b0914fc3785b12b5dc4acaf1434a4314712264dc58cc6a3616a658524a105d2449f8c522617c5797614a1126298614658c95895aaa1b50b34453c3592514b286b084fb061ec5ac5daf60bb284cb0c5186578b585da9a55d5113f176898398ab9a230c6586f0b65ec28cb0ac6474948689764fc57d4b4ac294ab8cb5053d)
(br 100
(k 7 26 0x13d27cc52142089d22a2223c86b0e22cc0d62c87d0be12c2d92b24e42c2287b04b9aa16c9591d22a49c3d8451045984f87d18c4e854c9190b52d1114b22a4451b13d10a1e48f2b41c46a88f0825b43592d29a2cc4e9861064682144689d314a310227a8684388d98a504368412422344e96d1064b40a8451151545194208735491)
(br 90
(k 8 23 0x24e19646c2c23ca56174631aa09d0a1564908909aa654632b44c56308d06a925196a5a5a5d825d4324a8e81769088d1a46187315e4dc4089d142a681f81a54d2ec418a12161ec959460a3344509371965b46287d0a11e44186726244ca08d512d485290d507d3062c8811a23148684f8534971964dcd39954843b8af1a24aca091521a314690d14745343e91d28c27c518f22ae454a110410232c929570424c54b26e0f43b89f09a3143c89095a286519410ce44c9914d13e344ce885039976518c508935465868a4a14633895a4244c51)
(k 8 26 0x8910e4a48d15f20c20c7d29452c468bb22224e689130e24841e42621c52d3542c90b1272cc5351514b2169b8468e627c9581ac870b217c399111225649593f25265892a7a25a8e80cb4952d21c3189f0f2454d11232b242891a264b95a2a24acac86323a6044789f11a5549e8ac9a2204a68a34340b62ec9592e474868d10ee0a50d21c446a463455916611a5793d13e484478a33141b44f93d1664ac8694d11e2bc5192d1440ad1b426e628c64b8244972943b8811464c84b54b0fa264af9412465ecb59131464f4868910f62826292b14a46c9d09b98a214938bb10226e5289f8bb1965b49587d50421a65a2605a90850ca505a144869214b448c9691a10e4dd1b04ca6e4b44888d534314a311d274a1))))
(br 52
(br 206
(k 7 17 0x912c24441aaaa8b6a9a989131320a31965a89d4945351512d10e4a4d10ad25a45523125155454c505a9a28e85692518a584a8888a3a25a46896a424c47913f28e2b25aa1a2264c5410568cb2a24b8c318a2748e90d4f44f48a9231225042d51d1414fc214469764b4355310b52229286a86a95a504b699517628c2d525484c9)
(br 228
(k 8 31 0x1371373542da2ec4289d2be31855d3113a5e54d13e13a518afa262629496a2943089110244449496a4612d4c456aea2623c89896d1c42d44f82c95a4682f896a4a688c085a8c6184c68831aa5347045da4210a3886890e16ab689293a13e8889113325a50c9f91348c2888d5642b43c88d1a24b51509694f2da174898411224849888319656a7a14b2d4a691110e4f44689d25a8e8bf8cb0b5494948c312220cc88d50e2274b689927a5350d1152daa08494b523a3544546a91a1c4b693d21a4c4c508895a1e4c896d25a0792d4438850ee27c46a622740855e4ad4f4ac94109894146cc504f859314bb0c513d274ac9151441dca68b328c4089114d434c9)
(k 7 21 0xa51310ad4b48daaa344898a310a4f41a2aa8d527a1a296a2a1468e8234d14342b54111308d21cc50c51442625693a16d4549913325a9285d92d09a0e69b90d12e20cca92309744ca88968bb2424ad290bb26446d271272b26291d0a34545343190215aa096a11310e6a8c510a0ce9293d0c528c5351d12d4343146113d322505150c52ecc9)))
(br 206
(br 30
(br 75
(k 8 32 0x3153d0a512b1611c4c51762450504698a2e82ae6293f2d64750512230c2d8bb2462d44e87914a114990658fa3589e8da0fa2d54d0468713155903891524a474aa94116a2145298aa481f53d25a28e928bb2161ac8f1212b219620ca686b13a4743c93e1b449d251224b48913d4344dc8592d16a48c9495a2562941c48d0d6434414cb11d03e5a92d15a0e23c9a210559c86a261062b4b110511e2c46891124e1ac6a84793a2445285890d1374f49095a266898c606d2b48e88990b20a6290d0c6266888b1b1e50c9290e087354494c514d414b3)
(k 8 38 0x13e2641aa0e21f4948671961142d879082b093d314359132a24449290d29a18c4388113223c8e95e1b448844a5a0de46c5993329a1b4339a22c42b227caf1a25345892127a46cad027c9598a2042d93d1622441ccc34149f90d15a4e89b84f91b2565349ba664fc8689915a132658d52142442244685d2949093d29a2464c87121a4b458821c8d2b4bb10d1622ecc90d109d3252708da0a26457941256324898a6976274aa8d510545434492a3a49c27cad162434b5))
(k 8 38 0x4b427c5da0a14a2652307d2d44147911e27414a999411aa2b49089d25a1e45a88d2d61641654d11e44caf0991b413e354af03f2b4648c31ac27c4b0971774fc5b02f92e0bb30d3f226c7832d0515e2648893d28244cd284b286c182bd055ec2bc2bc4886b0da0d520a3e8811222c42d0be1762892e19641857af63386891328c4cc5349f0de28c5d85b18648c7314d1762bc4e8c911a20c519430ec2ec998ee09158c4ca8e2665982643ead6244245050b132c6191319212ca38c613216258448c6a8b128220c5d91d5244755524232c25d3d1932824844e8d52aa3e86896d2f6484a191d28251d9b16d60505082a3a8a9111053252b0ad2564b527050d2b0c651c898a3ac63245692e2ecdb882b4e49c2a2b5a9a3d80fa274c52ba5350526e4b4488c313f354988d115a29a938c942c25c9e885a0a51ca18a3256694414bb0bb49d291571270768594323a4cca38b319263cbd87b0ee28c87))
(k 8 27 0x4fade44ca19761052ec4cc9922244c1842655327a444c78c332c970b56dc41547016a4f92eb584b18650c899b728e226b395355c25c32d574a42266586f0b658c4fa6e266438c4b061763b8b313326ebd85084fa0a53c889250ad13e5a8a995555c282a6a5a6dc2657b2522aa4386588744cc19472bc454a3830daf2ec2d9510bb4cca18b5b1644c2ed7b26e70d3f10509693e4b91311319c8e8c90b666cc58b128e50c4387327e918534bb49c0912343687d1a22746447134a5ec578cb2668293115a25286882a8220a6bca991102e274d28b336e9e88e9921235246aa5a06b25c4185dd054ccbd9670de16d9b09760c4b5274ac2443548313a4dc3e8a515e21ca30c913f0a125623443aae5bc4e8911924c45689f9aa27ea99111664b85a8d549c2644b4a34950b)))))))
(br 79
(br 101
(br 75
(k 8 28 0x4386b1322445d83881c4692ac5085690a10e5d9211224ed4309ea1aa88388c212110e12a3093f2ae2647f354354324ab4143544a91130c5784dc95056a2258c339433065d41d87b11655cac8612522144a8579424f4870aa95a2544c93d2ac4749e91510a1aa3684299222c3f89930c5845093d23a50c649251325a50509e90e2243097609485a9e88912a654b68bb20a9098a0648e21e43e83e8148e21ac4485d0f20e23a8951fca08d525a56899176244a30610ad28c4c52d27e8588893d12a27aa19510d61e4828d11222046a91d09507d27a57c368912524c4c48ba084ba9110f221461c8591526e1e44aa4a27aa185f1161ac6a91d18496821c610ea4b4a305098a0e84a9761a4a5)
(br 93
(k 4 12 0x4ec3144a8991121d48729a474968648c53545296b)
(br 67
(k 7 29 0x1845592a0dc238510fa10d2bcad0ce58c4282248290d2aca310215a688911322225292d13b3241fc8689122a458415511e40ba5792321a2ac3e92d08b2be5691d29a508579835b42b2224688793265bd5f0c64b440891132254828a12460dc52856916a185688b2c44d8628578c5414b38ad42c2946488315a29a8a8569aa15a8691146c42c23a309112ae5042a86d20a4f48d9631922644298a22cc3)
(k 8 24 0x10d0ce0fea594322a0dc588c32a226c3150b122216b793b1871bc42c8314305694d4ec3150b2beb78339624742bca32c627a474c3015cc52bc6a8b115a2846493327e09c1b91b2a2a589109e92d2bca50ad0c52ac52d430a34142bca54553703f8ad4dc618af2ce16d1412228a87d4dc57d570ad324c52a2bb8338a5276142494688791022644885794a9b90d0a54b48e9432ee142b188296215f14a314909420f4ad0ad146414618a13255d0474ad28c508628d11122648e96712a2847f162244868d50b1414618a52144dc544528951aa20a4cc4a8ae26e8a8aca7e15a338b117952caf10b2444dd1110a9180c6314a54144089125a434388991422b415c9b8fe484518b10a62148b))))
(br 106
(k 8 29 0x7141483067324324970f61ac3f86485795a48ca69054ec0fa598f20fe2bc9b25a06d2bc988550c92743c84b95a12e4488896615e3f9561564c8918e620a708911051552ac4395f1834ec95857923252388c909195e8a891a1a1ac4d8811c224420a9189d2c63848893121a26c908e615e8d94d25a4681926289528ca50510ad2343b89921a204708ab2d426451c2aa96abe4443392a5849d9312a23846286f0895745581c4c52ba4b4409110de454918b6a92246399310aa0c2528309922664b4479c22440c4628c92422044887126c8d16a10e4ec649232ee59c21d511232645a8c5434bb01566488128e1852d22a1548d8850e62cd432ba4444e8e1105264418af1495442ec9b0c90ba254c514314b13264cab9330664b82b0ab20c6489b11e1cc8d8da2a231444a6212a2869691b13612c12a558b33244186b43418c4494a2d4c3)
(br 136
(k 8 32 0x9d1a227613b28666d4b2624943a97d13727aac826e8e89e24ab68aca2a264479552561ed5f1155d44dd2113610e61858d5f2e24ad572ac52d0b13b59cbb8a5a8e1332d655d59157554c68992fa59cba9312a29198a13a3c842cd12c40ad23a145432164b84b87527a12e8e8a331425c7913646c528bb2cc12e6295d10623c1c410e585434f4a88c50aa5f4d68252b42e84b8da2c2254790971464e8438ce09e95a20c479232ac8b04a90eb390b11a0e2588911360a195a314a3294314a5a4212e4843898615f25c2542f9252425542698d125474b8846ada294c50ce5a49195d29a2c4bb08d1462944d96726e19c918b12ba5c4a6846aaa988628fa2aa8d9920b225455c28c61992634a38af4f455c9eaaa10e4dc8905591aba857ada115324bb0a557420d310ea53541)
(br 141
(k 7 20 0x2b42cc70a9a28c2345198a2bc534bb14b13aa48ab94717757d0d0bb29a384b6933256b385350d5d4434b112522a2eca589298a15aa487111a30cd114d14b51d212a20c528d311612d25543b9574a457c9d85199252d410ab9a2192345470c221c1cca542c1a25a8851424944a412a92a9a29a9d976146528a8afa05d2bc688fa0fa5985a85b4a3314bea161a21f4908a52525883e99215e2cc9d04b0ba2bcb68a511e2ecc314d1b505)
(br 146
(br 98
(k 7 25 0x9d8a309720a2ba415212cc998829765d451d7d071266434be93d302ac83797d4a43255f0ab5241bcaf14a14a2acae8bb4c40fa575611320f4988ab0da434288c247407128cc90712cc579212b4414618b09052ac5299b20c27664838a0ab4828c6119213751d2112a4755508332655c4b9052d650c4aa462c22ea348c92d41d423c510974145a895137214919a2133242569490f62ece1)
(k 8 28 0x23c1542743f8a595a649812ba16a5286710e0d142cb10915dc30868a2a1f4a32461929f83f98613f186558c61462b43b8e61564d86888f1921843d93b2f619c3b8a34cc4ec3450b0c61ec918ab13630cb304a8ad16218c9989b3449195e25a0f6648b51465d83f8d12fa5748688b0c928c8e8b50e614652847262262484ad06b20c2b4558c31225344ea1615a274618568e2b68438c909a1743687716a2445285d8c609c4e8832c44487d15e18642c9d8b590b28c309664b84b8618a392a8288696a4c43e8ad26430ce1))
(k 8 33 0x1a4a30e65244a84b82d51d21a4549e89da0a1025584b122294d110ea18891421432b4b30bb1c4418569625b4318e113608215aaf8b10952ec2b55720a2943b8850c60fe10e4a95620c2aca12621f44d951324254454d12a25ac3450d2da55c2865199226c70ac20558c926620a5293728c9489bad61a2288a096a2855f1660959464f563282434b7a7662812d4b11a4fd2315d05195a5bca793b1125744889b142524398a513734443851962146598559165354310a858324b50ba9461768283912255caa94109742c4d86296628428d7b1165fccd937246a193f51c0a3314858b150c314b52464c851837e6cd57176518d9a1619ccd97b0ab2f6274588ad16a2948a94b3362cc3187b13619d872d62aea396f27e2ee45a862863984d2ce2644191e16a578c3))))))
(br 97
(k 8 24 0x23a04ba4a5449e8e2889412aa5344a8b521a41470896a1624e25a5bca09150b24acb510e2568285a8fe1c4a885a9c22ec564c505098a2885aa3a11d4949d09518a5dc9585110e0e4ab0c512a8891e14a2da9591d2220e2488bb264254aa892882a3a12c2c90d31448855c6d24a8599621629a24e1fcaaa5a2ac51d231764a8be947434554869412465f4ae94d54449c388ab08e5449d063252528939252cc434918b210621c91a6221a51c9197d2ba4544e98a2d4d5)
(br 133
(k 8 24 0x16f18a2546893b27eaa9410e25c46089115a16a9583e8ad0ce2ac9f9711662449592e15a5091b0a509732c4b52b27e46c5548d96217448a0a1664ac9d05a99651c608b31222b488a9a28e2444e92b15a4c88d1c214b14b2acab9292364fca48812a24845989089895a5aaaa0ad4c49f9572ba4ec91a8e13b3149284a996828555212a25249888d10e41438a9a0e62425aa5a1493149d8cb26251c518968c29585d4951464889894d49c25c4a8a514626c4886d0b212c419232c22ac5248d304d5)
(br 141
(k 4 12 0x1370629aa274928b315a2c4a690d24e30547)
(br 85
(k 8 27 0x2f64449192723423d3d3149284794a2044948908d264488a30a598a57c9e88125628d0d0954b42654d14218a6889d029e889552ba5249493f52c9d96b2565dc339233145092d29a8e8389622d64546a8a3132204488d123a1462845049591e384a525a5348698220a1821462744a8714445acd50c15dc9d8e12460ea48c92ac2628531329b815f55490843ada468891422aa9e8438670ea28cc1067494c51a214a4894d21a2745889955c314474c10a54ac3a893a9a2544c8d52d408a8ea4daaa4ac5088714a2aa21c4dd3d1335dc2968e93d5740b695ade10eab92121a6280ce4a9364889590d14221cab86aa5a574b7895a0a204314831c4cb)
(k 8 25 0x1bc2d45eca5abe0dea892b28e12c828533545082b87712e51c8897b166ab8d10ad3140ad4dccb0ee264ab89525a5284c98215122237962095053314d513a5f44355d0ba2d62d5130634b48a91d13716a4444a8a12b45444891525a2d5050713045ed5f12b55c5891a24a3043595f1761472ecd526e28c2ba2b4a52f628c478811122549e90d29a4744899611a4c852cd51c403c95a918c111e28cb385107619cc50e22cc3589955c51c9191d28452d6d10d2c42342ecd54b4870b114a2ec2854749c1bce1))))))))))
(br 107
(br 133
(br 130
(k 7 23 0x791570b13244586996612a4c8bf98a1fc23caf0a395e44c9194326e574bf04f09b1e46294d15620c698610fe50c648912c6164b74941324a93709922c494c92fa19555029a254d32146195f26e2bd2518a6881e44eaae50c89073106508314c692d2aa25aa395d0c6a564b5230fa544a0857a6a535570b658ca585b45895e948852860d3224a187d1fc6891a13a4dc279130e63446489125a4a4c7)
(br 98
(k 8 28 0x26a30416d52d4324213c3795f22c988670f623c8992b1a651c938af28a2dc135252675434546484f2561ac908c31a649c898af28a1132561f4af28621c5696eab8950208b72464acb488524e9a86398234c9915d594296644ba95929e57c9b9490f2a19232562bcb08952264c4699455544546997f2b244c958530ce1ec478852c626aab94f04ba6a5686d13549c4547d1363042ac8986b0ba1b45695e24e5b89aa428884c85796e4e823c23d31242444ab0e609915650d5f2ae17e9b8aba264843245599524ea58958b619c484731a229670863a46568429861c2578be9a617e34c919371c23242e8990fa214950af3042b44c8872dd25)
(br 91
(k 5 16 0x17e484ba9130aa4c42ad251291fcaa88528e22a3989928621cad)
(br 70
(k 6 31 0x304a4a5a2ac2c95d0f2244a894113e444919292aa584454479471152fcc729e1494b460a962aa9884a4559310ae9ba9a1626888a855a6a939132b4698af13a214a2899)
(br 162
(k 1 0 0x0)
(br 62
(k 6 31 0x7095a9294309e4843d89127ca08892aa26c41957115284598751253244a91325615a25cc10c94440f2928990ea44c909292a2534bc985282204448a112a9385690a0c749c3996214b264af1a622a68965)
(br 154
(k 7 19 0x9394b1265046391117312549c9891311248d950bf21c22c4b91110e27c44956192508a58c1454a385549198e0caa59572642acd12b45248a863a4a1445088315653c688c31825a54d052c939370da569111824c42789d324b489918620c5090a132578d3)
(br 54
(k 6 29 0xf24c8b110e13e1e8730ea045444a894936a4a49387f11e2fc509212964b89b15e2964a91512524c4b59514f5d4494e11432ac222b691328e4c4a89613242c4649821566895a18242965)
(br 66
(k 5 20 0x3242b427d594dca199d29a28e959651474c4325232d29288914252452d551a230c6985d)
(br 178
(k 1 1 0xc9)
(br 50
(k 7 32 0x55419218ca9815d1754726e454c297b2ea4c4a9abe638454c71d42fd831372cc25ca5963222aa84caae2ae918a1b2a14b2fc93252384ad1572acb499d494049ca1a4aaf9950ea284c72ea26c2c91512a5044994b116568e10fe968c317504b45f97525c57cc924622cca845a96569814942e92110612e70843a52204b48c31325045098234c2b4d1)
(k 8 27 0x648d1022ca9a6e096a38b305fa4ea489917f27d25093a8e19cbf9292d627d63142544a0894a8625a07f4dc90947324a89492fe2cc4f8a114326e264a48a1252a594155c0c14952d5340994949192929259caba96aa815f23c4f9624852503fa4a648350aa4a4c19670972fca88928970fe59cac8bf07f54cbfa86047a5a4ba9a13e324949492aa23c2a87a50406491e4ba86ba89b94244cc70c114b24e1ccab93257824cbf14b324b192b15617e4b8a5a4e44c57a2a296284d12b416622ca593250cab93113e2845887505683aa8657c95a4a51ca89411274c450851324448569a234d4f))))))))))))
(br 137
(br 136
(k 6 19 0x49c27a644a992724a13d55c472ac3e9770ad2e234d47176628a716225628c4699315e2eca089e97e5b85b846956a282ad3d1126195d0d315e4dd23)
(br 155
(k 6 31 0x13f0a4961414588ab30a16e5693324e25c4c885242544ac89d04c9291265ba7a0c64f5452de9594b10e1a6c181fcc530ca085baa624614624c578ad2de25c4394b18e20a3698a16e28d152623588b55c4a935)
(br 146
(k 8 24 0x2b223cb716f4d4418970a394631c9308f54c18aaf95617e9182dc9d15a2fcaf0c716e3f84284e8bb2dc318bf1922ac3f8c52da8281469a8c951c3d87f2be25c5d9232662ac9510d13a2dc588bb2466186494b06710257cab0ab0ce9189a9234142647d0bf1863f8628b115e2fc1f46295326a4345593a4cc648ad1765ba7e2462dd1507917e5f4b48c90f625454c2a64e96e4fc5d95b2661ecb787d10a1565689508f17e1fc999862a6bea1a1562ec588a72ae54c578ad60c132568c616e156649592ba1743e8ad2924f49316118a0c61dc4a95b2fc498c715e2ed470c910a156628c195a4cca49470fa3a84aa2a9385f85598a08751c518bf4143f8518fa2bc2552722a2dcd3)
(k 8 29 0x9f91524e54cac887252344909331a6504508ad0ea082a525244a55d22a214b71232526882848a99317e5644e96f4ac43ada324454ad08691a4b94118e21a999210a9a8a48d3108284151557c868c92ba5b8930c654ca088710515e94931145274639214f416b4f45695d1235144196e324b6848c4196e869532824c43188718e4857b0454a095a5ba4e24e4fd510868c10ca25c3189928e2ac48c949313444494124e4cc8d1421d4d312328e126938d31425049502c85fa7a514909310d14a42fc6d15a126578c08278922fcab09323c1ec1ec511569f8a0a665b83f828c829452aa19d2b2fcb78d324623c4b0ea31c4a8608af18c2ac6490e56c1ec2dc63264c515f22c2fc82986ab935))))
(br 138
(k 8 26 0x4b8ab1430d60bb4149598a2444dc49d431a65f96e1426482aaa196e314b89612fa4dc85039a962bc5388526a5149593f4344a842862a0a24425cad12a30cd10959612dc538952b6ba8584998bb2dc4a88295eb585089f09f31c8289521a34c9990e1552b43a8b31865f42cc9509112e5f8510c2604408e11929285689524a4dc6993324e0bf2b4638bb2521d53f10d59c378d12925843e83598a27e618af1c2608509490a715d10a53cba8439761f5433121228696e55428aabac220cad85f982254304ae89f15615a4888112b434a297d3023852556449c494a2aae17e9b8d31454cc57c57a5612a689754452327a23c5194d)
(br 130
(k 7 31 0xb7256a79672ae0fc2f86f102244be9a61629f8bf0fe63434c3289098a4c81e4b70e62fc588b327425cd112b2864682c48d4b450827c712a25149a94911a59ca783d0c220caa93718d24a628891a6344598bf12e578a189292d4fcbb0c531d2312a18a9e85d9462424794d)
(br 166
(k 4 10 0x5687b10e54c5096b24227461937)
(br 145
(br 134
(k 8 25 0x992541f42bc4fc952666082f8f656c3f8af9c20fe4c8c713e2ad570952ec304d104b9613044f8ab3241c2ab8af0e12c49d0d31820c134c708992fcda97f18e56c6189b1762cc55ad625a4d45753f56455c254af1c22ed4704a83d95b0b752d35156ab84a8fa1e4da9a50ca615270ea09d2bcb585b18e34c9587b10a16e4c89f13621c4b8bb2b6254c5060a965249985fa8e24e2f8991561bc4f82c5573065644f89b15610c9985b2969f8af18e2ecad017e5b8ad52c538674fc29c9715621c5885f89492a7095b0b74cc25d4702b4af4fc9b0b715ea784a8a595a3241a2a592e15a3257534a9a87089a97e26aa79760e13044fcbb1862dc8507b1762ac5b8708b71fc2d8730932bc1e46092a13a64828a666284a4a38f653cad89b176638999570a61441f85f0ea1fc578b713e2acd309b1c22dc31d571a626a6294556525)
(br 74
(k 7 27 0x1430bca5a9f95b2a251cc098d0ad1cc4e86126e55c27e0c917652ca0a86494a985fa52968c8a6e384ad3062ae52cce89d2d2504a392d6b4635612a24b857d4344419226cb09110ce5444699d2b5331250c12c2524971761b4a8921222428af1a649c494990fa59444545)
(br 98
(k 7 23 0x8d444bf2b652421d1d1822643c95d15a2fe575212ce49ca58524559a51a25151d0f22dc2ba9f945132584a79272ec98893b0a15a63855aca2f6439571a628a888a288ea7e2b4a7aaa0d12922643b9672ca56d1d16ea5a8628644575060aae2dc52c6dd210d63453f1a64cc52d271769a85f87f18e26c5d8a59312b4288af0c21562ec578c33442fc558bb2dc4fc7b09308325d110973842b4c109d0a99565a4ad16e14b2b4bf0a2324608e156525)
(k 8 30 0x3062149598d25a56c579a532a614bc86516e4cca888924e2840ab8932fd550fe6f46883a93e2143255913f52d4330a15550d4f1575ac579332622aa88888a6e5842ecbc87b0c657c9688899256ca397b088abe63831a7e10a4449f02fc7b31c488b1126048388bb12c25c58aa62bc12eaba6617652c2fc731544fc2454b26c26cb714b176192ab97b13e0b125d3f17e2dcab0b113f2fce14949395a24a25c429892fe31cb59832e22ac4c8af112614329275944ac26e53c63aaa59c4fd590ba0be5f8aaa5227e544992820c0a7e52c2c85d0e256cab9292825689f89f3453504f95a44a864c48896123424aa4a8a05d95d326a194b2ce55c9892b15553c9395a69455d8532a18eba8c126e20c3896528a58521))))
(k 7 35 0x28693945116a3849c5392622c4888f0ea21449cc14942b851d254d43d893abe1fc5788114228e58849c569832ee1fc9318c3048d28229628655a521569b8558de13728e2fd250f2284a78b127c4943148688f11660aa61572a61e46098a9984dd4717e53c5890d21c3049d0c5156908d30929565acbb03690d494c304ac9a97e56887266224a994915e2843a87b26e34c4e85698230d2d)))))))
(br 147
(br 99
(br 98
(k 7 23 0x378a089aa1656ca78752a61bc9d9421ec5f88d8bb222918cea865942868a931226ae85fa4a24c2368988da4aa38419a605b92346c4994f2a62fc48d112da4a437a6e4951d02dc2dd1b21c5f9432b69187524a44c69a1a28e9e8e1)
(br 142
(k 7 23 0x568932fe25d0d11a15a609150fa294688b702948729e50cb7897524c497f32211b524a994f2525c4b495d13225d8517e9b9110bf5b44dca30588a1294d30bf5344ed25059451d5949436a3659cc19812da294468a122254ca195d2a25348a9924b49093d)
(br 158
(k 2 2 0x64915)
(br 144
(k 1 0 0x0)
(br 134
(k 7 20 0x6082ec64a369a84cae258c2fd471c219261814e8d92d2862847095912628c65192b2815a43a36244b28bb2524b464afe2364547d0a4a464d4998b128e594b70b4a368985bac21a622a2b5232263a8594c95342c42caaf8bf2864c4a697d25a6489317634d25)
(k 8 36 0x96857d252c65443497e1d4c196727e2bc3f8892c22850b2d220c468419674545d89b08a9425b85892d1ec51817942d472764dc5993f16e62c3f88322292933142544c1967087454c90968c92a65449f93b2521d43998314255cd39912ce2348a94942d5b13b5044ed4312553c4d4a3971106234509412ce9888a885a6e8989b8650ea4c44c8bf16244d232b4b282b41a6a38b72a6275592664dc9f9694949a859306284454d129e48c505131495c40fa9b95924ab089197625aa1844ca18d1454518b10f234ca39632ca2751b09d842cc10fe54cad94f27eaf93725a165250da4cc889512824d4a19832ce48cc9096a92324a09512ba34cb08992ca4d421d134c4a5))))))
(br 95
(br 133
(k 8 28 0x88a6a1225b4ca935534354c52ca58c0ad6049488f0c66a877106444508a693714735455a6a28e62856ac24fd3106292d0fa585113240790b32dc25cd50b346c468968b228c6084c86d244234ab2f25685692a30d371921aa5a9634544c4b0a26055a5a384ad242544b28b49412ca628b52622852b0a491e08f4b4a58ee1ac2b5351474c42b53b2d24dc51c4989510606723c4ec7f1aa20c3d95f18c4c4b722a0ce62836a3628d7b0479064085593b1620c6569920ce2b44c8c9147354628fa2f61344a8a316e2c44e8c936e1f44793b1024888da9e1561f429abda8e3849d86322a27819c5789b93228cad0970fe28c9894f23c288518ca52419cd3034d4951cc6a5a5a46496616a2b22bea385648f12e614c6a769683b94644c13b30a47b5e484a48f22766483552d664c9856b0228ec3868d2d302b68a396658c628b68c95845b4d316e15956d6915f53c2bea792d4dc34d354ad25)
(br 145
(k 8 27 0x183524bc85b956628651494d42dd694743e95d31255c6a8a1846cb34546a98d08aa922749095109e3697d05651b23a56c908b127e9b8d5182292bc9894d446d2914318cad0c5143354bb137176988a19312e2504ae99218aa384fc5b89d0be204588a496a2eca09292621b43e8c92b6244538d550cbeaca1664544c4d518220c6498926a5952d0d515a26a9b92a23a544aea2215b2b45c549286b082c26a95a898a3967051c673543d859aae544538832f22748a99358455c5895a3243253526214b14219ca889114e568c928e1925596e4741041ccb30c521c654245652a24a9710413243245d91d09521d6714e27461a8606aafea1a7e13220c588c12f62cc23a5b86516aa48708a118a568a3a9e0b51e571135254488a49aa2cab084c9714541bca58418e121ca79472de4fcbb02b53b4d4c90bb1925c53146c4fc9a94744d0d)
(br 137
(k 8 25 0x558bda8230c8682da6344553d18a434a8abe24ab4937282ac85e4628a121a0d255951262af9770c32bd954ac324a08a087e5f49b9512622b51b01dabe494619312b62ac8711526450462ae227e60ca08912e2b28a58c51821ec3996310e484698c908746c13241829d2b0f62c4d18e60c30fc4b27e64c60d7f10e16a354418ee2be3184ac4b5dc1a4ab0ce27e5696e186c4a6a0f62ac2b51b186948b09760b7314314ad0fa2ecae84d4ad2acb8a220771bf1252c24546a90d2640d9572e2958975dc4391b0b656c3d8ab9562ee949260b5086a5616a9a96eaf89292234c494c928212526aaf9412b44a911092b366043e89515a46cd5026a4946aa564fcb72c64c42dabe34d8305a8afa1a9ab1614926a4944aabe62831aba236ad82dcc54f4494868c909e2bc398c524c4aca5ae226a9483b90e2ed47)
(br 141
(br 157
(k 7 22 0x26e18a20ca188f2ca2ec8ea9257c648a8af212ca38568de2c42cc64986186278a08f64fcb08568bd96223c8a8c90952042ccb50da1263253f1493542cd430b33152504ca9262cc098531213cbc9591673546494d2c207b15f1fd7f49451da30c390e23c5d8c32cc5ec398379264fc2587b5cc588589a650d0d)
(br 163
(k 8 29 0x182644a89610da3144d4a114d1dc578b116a2644a8d30928628832652b12a34cbe9592a2534488d5192a597122208f49462d0d12a2bd49286122708bb2522864acad16f0773145a85129a2be5bcd198343457cc915a2ec534d325250d1d0ad12665c098271063243388f2524745d862a9615edb8d32864384754b1461cc338bb0333246996611e3144a8b514b2dc888d510d5249494307091d1cc4c9714ac4746730c21c122869250592d48e8ad2dc6994d1665c44c89325250c7b18d0b752541)
(k 8 28 0x958c306d0a88b6895a6e9a96e2bc3dabe384c525250c28403b94261a3a629414540f66291a18a20d312c216ea687d0e10fa314102618c38ee24c9893a9284c8b292b182494a5818a9596e9a84c8f65ccbf8cd90e53cb09312c6af8e115f53449867434256869315c42644392911e5349511d1824945888d2825c48a87d1261424a9921350c33249284b2dc338932522644a8af35413a1b52507b25450865262444a088691a0fa25515252488bb0439710fe23c9f8b212c29ab78f620c92899256568b3)))
(k 7 23 0x12a2cc2c94d132204608468de5c4d08ab84c8af0da5c45199b1254344ec5193d2824a4c52b4d081cd4712cc992612b24d8315934255c60afe0de27ea692d0ad304928810961843c8af2ac2be1321b49fa8e56aee09e98a24a9a94d2ee684a3a7633855d4709715a6a90e342256a397f2c6276ac88750c4ac9e92d29a2d4c308117d35424d472862ae6188d24423c318ab146234508b5147314bb)))))
(br 91
(br 133
(k 7 28 0x25a5fc8d94d15314752c3b84f12d2cc4ca4a29ab88928715a458492a2a0b32b4c513508344d4115748c2ae0fe559592de2d42ad2d2525848d8a5a4a13552c5927e66c21c57a9a0da0fe43ace2645895a9b89b892868a5a444495612a24c453d412acb389289d2645893f24295825c4d8931e41d8451861cc308770b21c4278c109a5744286293a28c2e92d102244468a11621f4c9)
(br 137
(br 146
(k 7 22 0x25654c9991e53c30c1dcc91a23145299d12234c1f46291510e3545a464a664c50d2ba634a4864a7a27a5d8558c92b55f06485110226c5d87704d8a2164688831762b4b09492d55f2a614d4717709d10d52c274970fe2926995d27a2ba528399152a656abe3182744196a2b45d93204ac5f0d262cc09632ba55cbd8e62ec9895357c3f94960c63c0c6a38b695626c5d9832a62b55f1865783e84887d1aa46cc90fe3025d84993219d3f)
(k 8 30 0x26215f2ac4b8d130a2362bc144971269b9590ce2825d8b1b264a44c8c106d354c518634c58c6bc60a561bcb996708d34c4ad4b25219c1fcbb2d44c40da628ad26658d4133e544a9949156bb9891691aa5ecbb8bb1a6bf85c54907f4d4ac8469a65846089b8fa5042b4d50c319c3157d12b5fc1492048d2ed1514924446c58d9d51c0b2348512da5644087718218c8a823cad131314909aa2843e957324584b899b2c651c8893157455c4546b2ca1f4cd98b1364c44e9111222ed230ab9334c4594aba8e246a48a59a645451d4f2b2544c493503544c8a70f62853557ca49831222ecc39712ae53c618b6a8e8d855860a4646c7f1475fd0d051992262a09371154acb197112e2aca99231471f4ae9892fe9f825651d8f30a18c3b8d355c9b8a08bb15a8a93f29e4d53d))
(br 158
(k 1 0 0x0)
(br 144
(k 2 2 0x9f961)
(br 141
(br 88
(k 6 24 0x9b060a4a23a95892a861346194f2ce15f53495a1a1a2a49511714c45e48693f2d253ca19492e2a38992525a8b687a21a9183244e923304851252945087103ca4a56935)
(br 165
(k 8 32 0x4c828d3f1cb63cb528214623a5281bc868a331e624c29612626fca89654ac4351d1595c4c396312572cb51515055f25202b52b0ee2ec5f2e650c9496a5f4a68a134663d8306b3069b86fc958830fe61cb18b68a24a4b524c6254f0528a334c4f04eabe648af90d21c57cc3086a6221a5793f06b50d23060b4618c34d2b03b8872525044694634c918ad05e3497116623d470af8ad4d4918509490d148d1d11d3249b88a83247f4d52509d1155b4c30a08d2346b097151c2d45251d2ee584c88d511d5b4a3aa24a479)
(k 7 21 0x2be0a515f3153721c57cd11375c41e4bb04ea6a5c4a8a5659421cd3137584564d515f0c32be4392b27e8692909d53418aac9613242ec5c5370d534cb18834c4304325430d12d5250872ca4ac5b56951c5349285282854927e6cd3729aaf8c193213a4385252b58c948699222eca3828e6445352557cab9712c250d830de564c9166518958ce89891518ac189115aaf8c3246324a392929e584c89432e253541)))
(k 7 26 0x5fc4c55f3360a5afe5bcb99672ccc898d336a78ac95e51c4543d8c310e27e284ad1361cc6988e80ee3fa925948ea2a296869760e2d78618ad6141c452d0d53c23a3c8ad19c2b44e8d52440672ac94a7e2ecd126223a5c45248715960c968d52625386293132460d6f28ea18b387f20c14e17c60a865886888ea9688823a439569b8354a18869a2568832ca29251c5a9432de57ca78872f25d8a5aa2444a08c92624dd61))))))
(br 83
(br 145
(k 7 22 0x2851b10d4548e94f156624698c916755c50c11a8d8ad434b10ad6142c4ac9a218346cc998d2a255c948c92822c53710d1925749b94758445496a222de4345a91b4c4234568b3a1a30c8893126430513061a865848994111a2cc3e8b52fa6148a93713a324ae9313541062d45285d95a3551b29e4c45649f98b1565cca79532ba504a88b12b64dcc92269a921)
(k 8 33 0x1c256896896a4a1624189926e354489351426087923a21a56450d4d2824dcc90a3192598c79a60de20cb496d2a212d1aa4986f2da28486ab24a4c197f26a53c5795f2824743c8af8b492664a8e276125564b399245416526aa38992a2524a187f0ee8d967434304af25a4393107b15f2b48688d31a4d53d11b2762643793f14a59c9e851abe4b4bb0c12ac4dcd11570868955642b9924c4a18928a14fcb695d2662d2368b491523c5657d15e5cc355370d55043251d132192588830f223a5285092e2ac9693d30c909530b0a824dc8d9470649869a855cc12b62c55d15926a9e8618b0aa61fc579310d30c346c398d11621fc578bb2ba2145695316a2a630d57146af8648fa2a649899495130af9712a6262559aa25cae8b32765348a91d25a34511))
(br 142
(k 5 18 0x1350b5246675372da34c958c509930c295890d318a30d25123444a98971564b49093d)
(br 93
(k 6 22 0x18251c21a44d152a24849a8b12620d3524a78b095a2cc629512ba504909352626aa462822989d91e0d5434a89412422045295609544d1113b15692889a7a262a692d)
(k 8 27 0xd518a11b0a695f1f50b08f3444496a2644e8a594a21c6284c9869286aaba0ea304889491311824ba5a1a64888991a2849ea8e454558b891b11b2d50d0c324a544ac861953236869472622942962d4a3a266a9210a9a4a6993b08d1834d50b06e4b4ada9a9254441b94950b1f426a8d9470ab57c529111aa4ec85897085a4a544909714dc49444cd56344d48d042d254dd9d1424e89291321a52d3d0b6a22274518d529246c5089916f2d49d87d5040479aa4542c87d2ca61444a16ab8ac89d0d1294254d52da1463544e8d14dca793f28e1f42d4d3494509672964c49e90d4b52b11b1aa44c8a8891a23149093526e44523048c44d1524a26285820a365a87110e6a88327a244508929c21268892d12a12e6884d48aaae1bc889611371c29196d17d4942957129a4849e89da1a2d4a9947304ad)))))))
(br 99
(br 155
(br 150
(k 6 27 0xae9671621b430e4b95719254cc28af3062844697f2e2222aa9352524fc5c426a4f97e3445ba2a2ba454aface56843a9224a345050564ad07d415252750b27a4848e933)
(br 133
(br 100
(k 3 6 0x17eaf95a45446935)
(br 130
(k 7 21 0x2fe14a6585d4a48994529215f55d230b705ba2a5098933a1c4a88d116630c588a51151d51b0948ea4556b027c688b3294ac8bf5748da4a0c55549f91526a544a4867142174a28650e2be89d0af95b191265252a25154715528e2446592553412355cb719653571)
(k 8 31 0x8989f15d2ce5e44f95b28646cb8808d5ed1b226574a9b1aa49112fa2e2a0827cbf4fcb79310af96b5ec5fcb3aae3449294308a97eb79531234fd5511516d282b397d181282469554d42842dd131cc5747909f24a519512b42b5590a551ca2812e4ca6a5a43b87327e22c4d8af25255c608cb16e16e4fc5f91144c51891ab251448d471471695652514724c2228aae222a284698792fa19c4997117e51ca28b23844d45f45695d0a21bca311b22a50c9496b1255fc1aca12fc4d89295e5c45148a92528224c5197d2b2888509710de6589d88d95a246ae87d14532c4dace2dc9f11515f27e568bf1b4c50b30652b4b105909912e9291b1224e8b38265152fc59c7530a24aaa891262514b89471625654d)))
(br 141
(k 8 34 0x2da504c51421bcac882afa16e6093b06a1943a9231262c46884ca221545f4a530a32467421cc120a1a65b4b70a55e43e8250da324588609a218a88a3a0da635610c50182438c694aa495b2ee614aa97d2c2508579065c4294d31262763589d9924fd6709f09d8652c25c4872be1bc6487d27e568911265f888ada38431470ad615548cb693535e63cab96b2865046993f13e53c6496e0a138a614d696b264314b0a92624708910e2324b897d26a2aaa0a0a1a614a829a22fa18a4d4ad20a5b5134542b415a9d9512e24749f97e15a3e83191224c688e12d60914544c8ad1125b8b128e5654d05f94611a9d85194a1329187512216e8985556123a8294d1c25c4688c9514988498564908b1184568aca3ac0a4a16e6189d)
(k 8 35 0x27e286494cb1c20c9a2a384a894719257c46945584192474ad3065c44595128a23a65955186a186293a2cc2c2659252dc5754f21c1674ccbc8b4aaa53c4e8bdade22c32d252a24c48744426a12cb88b8aaa5f44e94519222c8755c494ae8a1a3ab5831832d2534c569671254d4a88e116e5249888d2c445412c4f8234c51cc498af14e2cc9a8a10ce30465a7664c6995128610e1bc20c9f1962445786922c55c459510a650c9d065a3a5897e2de16f50c538b78b730264d6b474b08ae99613e2ba8e9910ca29ca097d61c2fcd31114cc27d571434c464a4216e1454741f45b8a7136aa862b8218a3b88332c3387113a51c6488d415231464f41692464f42da2a5683486f2e2358792b229c518c10c14ec264672a226c46855d2927e4cc3396f27a22d611a62fc16e6290616e8885288351432d6308324ca3852858cad5ad3504ba224e8508a524426d0516222a648889868994d))))
(br 159
(k 8 29 0x5fa3a1966293508ea92588d10c258425c25cad26a1c2628628c22ed0d1430bf1f46189b1c21d45b8a513a928c597b276344469711925ac508bb41450c8ea429182e8c119656cb59531862dc5286b2668a8a326253422a314929613024d431461262554608af2fc4c4489422042b4579623842b45096116251c989250fa648928929925284691524c2ed210b1192484b70a130ca081f5254144ea364f43245293d10d584b692516d274a888a92331423c619712a228c91aba236455411052465d858cc532c4943245ba2a4eca88aca6a4f4ad11b246314bf44c554555612b65f4b696b13e5c4bf85f9135149d93526222a8d84b93a15a6494d16209495a2dcb89632dea19672621629194d2425652d1134150b)
(br 133
(k 8 31 0xa18194aea5a26c68861c2f92e5684bafa2be918afada1b42b47d0c92fc25c529323852519f2b24696728209f25c4687114248c579412fe9082fd5d12117e4b93a058839992929230bf2443244b9512625d4918ca504528a12b45248d12556c27b4a2b23844c9230da2744baca246898929214d41f4611252ba5045082b49913a908b72d25c4918e13145756104f89d06557430868a6a1b45849912e25a38823d2d1461c2528fa9296d282234509234142768295511a444a1931058a4a4d4495114b4b68d35344c44b47085296157c4e92113292852a262dc9a9050c5284a6a8a2865051b)
(br 150
(k 6 20 0xac8c194f2d22bcad21a38450ca79a513e2ec8891a12511a5697e2ea5ed1d098b2268c418d329255499ace918aaa424f48297f2d623c5194d)
(br 137
(k 6 18 0xc529e1bc5795115a2ec5b89b1625849a8c90d329426c4489d1762bc6296d16e2fc5b49a87116e5690d4941c4689671421f462a0a2aa2ec649250b71b449891062aaa284ad13a1f4578a546c494c3)
(k 8 38 0x15957c708994945783364ed3328a92a9e13a5f8acac218aba85294e182ad9510a54a4a48a115a504c188d029e5897b17e5943a8590bf2cc1a8610ee1f5252e2284ba9612825246288d2b654d5d149544b4a8613a5153117b59c1946282341d4b114e56a864947089b07b2dc53c929762922dd594352313316e2ecc697527658c479692fe5aca89452823445096d11a4750524228c9a94d12527660c949351061bcb39612d2634689211122fcb68e1246504a78a18329251464d4ad13e5a4a285c4bf1465946289b28a4d50d1423846188e94a16e649412ec26a5da9a18a3683151d2c2484a78bf2825b4a68fa1352b21746489316e264b493b2ca544909292c259ca78692e256ca094d14252581414294af13a8d93d))))))
(br 95
(br 159
(br 133
(k 8 22 0x25c8d88d8c2161132a198a22c578309460af9555b49a92326e4ba8a236a58829455f4ae9470b714950c489452965749d9295342825f4af94b226629232366088d97d226504ae94d2b42b4a495d14928c9893b15e51c9b9294b44ac5699616d5845256b2861229492d14748429a5c53746c50c9bace2924c4a395515644c408c52dc4c44c5132365185544156b2bd2b0ab122146c692d11b5f43147d18259c5b94d2ba324610931962642bc9d95a28c2548113b1ec2bc98986324234b7129534973542dc6445684f8fa508569aa5c4608c528244c7093515e1435b4af963102594828b3a465648984dd6d524a595d2825540fa568d532cbe89ba9a385610b88a5aaa132828c1afe4d45c4d514d30d372ce3249493b46d15)
(br 137
(k 8 23 0x2561ec454a2a46af97f011a8a94516a274a09312963e8ab1aa9596e2562dc558b51154dc2dc97314141314ad93b15e25557262618354b703496e4c50d32c5149e9311162acb793b15e5755116d27a909350a392327629d350832bc18aa592e12e38858a0a16ab186596e12e3152b0b712c314be95b1214d49e96320a274ae96f1fc5542dd311822c45595a0fa314519652c6324558811868aa4a24632c5897107f4ac48caf27a28ca39412762829885bb2615a4b96f115414a58952a2488349052ba4346293527a2c45797611a57c5b8a328a634278aaa2a2bc1684c922186ac88a8b25fc338c902ba1a0fe539154ec5557109a9264549d8c19863244ea0a1514ecad0a713a2dc5787d15a235930692ed1b)
(br 141
(br 138
(k 6 16 0x1612dc1fc1fca096a6187115a2b2624be97115f434a094d31ec5827c7d53c50ca792b16162c828c328259d290c32bc27c619732e24745da760fa27c584869864ecc513b21a9a8e1)
(br 93
(k 4 9 0xa38a1a4620a4f8c532e2c44d5671672bc51ce1)
(br 165
(k 7 23 0x1860c560c9a8d52aa0eea396e22c24ca31735ac584aaa4607130caf05f0932bc3f98711c51c9591d146b38264c34dc4dd7117d23a53462a5212628e59c419862b49b857ad648cb510d18422c256a3b164a45a8772ce4dc9f092a4650c458af13ea78239c224a5fd3b)
(k 8 29 0x12a20a18b2dc4c4d526a4e8e113c14e2793b26a468274c92aa6284e8cb19c4dc8b07f1ec2744593e1920fe21a4e93528e16e9284e9352fe1ec9d98a256aa8995bc4184e93e385813aa11a16e19c13cd513211a4a8a39c2b78830fe05b9aa8689520a51ca188d3241844f98a18a20a51c629b532a494a7ade2be46830bb620a51d6b2e254453d6513a4845bd9d0af64c989294ac6d09313e30caf8b706d2e24dc9884ea464d49495f13c2750d32603d1b45bc0f50526a20cc989e434604e12bc51b6e06d2822c49a96e1ec468d513248c9d88309d2767241e95f0f24f84ea8e29e2744cb6e13ac99553aa28c5505109d414468b11422da9094921a20a709671674d4989710d55343553708d15e0f6868931222dc4ec7d2e21aa948c0a9a14d254164c530c28c3149f3846163451c619512ce256629212aa2349a93713e20a919832e211e9d87b474a28b513b067384ad))))
(br 152
(k 1 0 0x0)
(br 138
(k 7 23 0x25c3f81324892e1c45244c91658482a8612e9d86a98612b17d370608b526e4743f8fa284b89413144ac218609710d63254b3262acb705b8fa0fe61af615a354af1434d470a4625630cc198f07087120a958c31924dd431962bc6295b27616cb18ce15e3843d9764f45194d)
(br 145
(br 93
(k 6 21 0x18a17947543282bb96727618a50d2b08353c50892a922c48683384b384584434929aa3785849514225ca1892932658539920de4885a93e2ce14e9d8f60f624547)
(br 75
(k 7 21 0x1aa28421a6a92526a52c2995e1aa20c409161641a4569922c4338459252922843193512a24a1a4ad27c07124d431062bc4a95f2441d822cd530c2b44ac4d4ad55c6094714e0fa2b48b1ec18a2745691d20a2d5690b598a4343491a4944143d83e5b88e899122284264ad12a3244f87115e65856893186086a39c205615a7095f2561ec8e86726a32d3b)
(k 8 27 0x62cbb8b718a2c250cb39375ac1420e24dc911fc9a996ae94708319234886a561962d60dc9296e304274d50d508c2588692522ce3895ace51c2dd492c2a584c94b5ec26e51c5a8ad2ae0c253896c989586112508b1843554b3222544f81848b35668c9b95d2c22dc658508b716227c7d1dd7738e316d996728e3165399314b2ce3548294713c2dc3daf6b782645f38423a434a29052925b8c0a4a296ae89510d22c185570614dc185350244ab16a324a486126e5c42dd0512a22c7f0b755cc984707d19653845a6a59c4f0b71051f4509291325744a89f3261ecb395731470a9e2ba0f653a760d625463c991562c44f8a115d29c9b9470c5184c30610d518aae98b2764842352b16f5ac32d7113b51c3151d0c989e10cad0615ec0a692a9657824a9a95e24a5ac8b14252413d611960ad13c45aa206122d4309a95e27cbd94725650c430612dc67)))
(k 6 22 0x12930414b4ad0d3546190526a53413e2d4569a125a9d87f0de12e3d95f0b15744346118a2bc4587713d2ac5da4a2522ed670c520a2b52104ecad49557)))))))
(br 133
(br 105
(k 6 17 0x25c2cc3192322a0a32352b2642c8519261325a81649520415d2ccd50b232c60915126438a10951464ec18a8d935234264b51425749f07d244254928b54b40d25a96e25627cb1)
(br 141
(k 7 24 0x17f0be1669d84c95e13ca7a962c43389f2822fe8286a8b0a0a18a928628d55bca586d0fe304588a49411824a89118429a6aa8a1aa296989810995545689f16a2c4b0ae20aa8ce4f97d19624c6099f14f2dcb882865548733e504af9672643685709624c9d85912a12a22c9f1465684f96a08d2b4af056ae26aa2a0995345b89106d354c08c5131274c3105162284519350c2504a28c322a2b4c9)
(k 8 25 0x14d06e2aa4d4628a129a2051509910524a2aca38b11862d44494d19c2b4b3346244354588b529a244771152fa4149695d2be534cb64c0ce958fe07e2b4244776ac4985990e1a316230d931266ac9703387764c4089129a53c6184892b15a4cad617f10e1f8ab20a0de488b5aba51c3087722c182156234ae9832621fc438913542c4b519c56af60d54949d86aa520a30dc9f09f53c2b4991622842ee1b83eb3e1dc9a94f4544ec8d0888c90dcb393b28e2849d1251aa2b4b529202b4a34c4d5292285130b51aa6189298209e17cb704c89f122bf9313261a44e94721c3244444b5a11321b48a95a1552b4608c922a2553511553c27c9d1861465a4b515512a534a192d4a4509492264b82ac5691625c30d71226304a789927621c27c4c8ab106304b70a3262ae8889451948a84f8c10975552931413c3544897118a4b4469291862c56b22a08d244a316f1dc264872bd4b)))
(br 141
(br 138
(k 8 23 0x1492b46a8612fa614bc96d0c501fcc52b53b04aaaa468b3ada116a28aaa9a2dd110ad2d42b45b90528a5f44a8a316ab086490215a6086492213e4ec16e398960ccc195b1265089da4a13b12a22ca595a13e508c90b7494498b31bc11a314ad1021964a86f2fa2dc2dc3f16a2e232451122155285050c9355230a115a3144ecb31aa20c408b512a15a458b1a56146204368710f22445b8d316a4f93210211a4c9352bc3145087d0ee8985b87f089354629232824442d43f881474c3)
(br 57
(k 7 24 0x498af85196a20cb711d27c0912dc2d2b42d48e8fe2d24748705995a3284188713a4c44747d2a264857c9d96aa28a6892a3a6182841a8451262dc3295a44c648892342d46192a038abe5b87d079284458b315e1244993b2c20874d45b96d2562345988b2b44ed870c913eaa84fa4a1864955b12a13e2b6af9461462dd45087304c509f5c425616a1fcd29131dc469450c211a519712dc27c952760ee618b10c332d05)
(k 8 22 0x2a234c3fa7608e93e17c5984f89e1fd3b2fa5b43ba9629a1669d816cb71a63554b08b58c5554f51c1269d84c89f0f46486707f2dc1f98a1a14d52307713e28e244b72fe8286588b57c4ec24d4720a57d1304fa762dc3b8b321c2de24aa398f53c3b9a7302264b89832c60dc9188764c2962443b9aa2d4418672565148e88e9621aa919052be578828af1aa262314276508c54145b90e0afb1aaa8c11624eca68fa1aa10e4f8911b44c44c4871bc2622bc699350aaaa9261aa2de4c5352fa9189083698aa5828c9f12aa282dc598af10e3e8d506d264488c91824ec918b14946111d13e4c44a91111d13e1b4c514e19c6597110e1dcaf8b48628c2494d5062a3a2046594d2864c4588a11922446a8a714b2544f8670f428462859414c3)))
(br 166
(k 1 0 0x0)
(br 91
(k 6 22 0x11332c1935ac64d230965bcbd95126a222618cb0975b496aae34c55d4b091aae4b4a59aa958514b890522a3044e91153cae99f1965ec6188723a3586292b18621d2528616c1dcab)
(k 8 29 0x888ad5aca38870a590619c3e862aba224588a11222645acad0ad4f42b4cb2bc30cb50e62ae5846592e0c32bd1512b2de4d5051a60ad2bc2bcc52ee30c55c5688986a95e24a9a8c3182158610634c555caf89e9585bcaf5f42bd5d1051451f48a8630ad2bc2a86112b15a3043791a2e2ae88722c2224ad5710ecd8ab8a603f22c358875ec4ad5b1252ae30c2a8ce0c498a5ed570ce9d856841a5622c4088712230c648fe18212b5bcd5132284298672ac2b44c4aea6a154a29050fa65813c2de604c697d3265149755cd504f32c8295d54413e5682bca288912a304c50a619d112b62c45a9512f6414730c796f2e29da8604f9aa1aa4acc5142468be96a09118a468871b4a18cb0d0932314438a11625c55d34c162234aa9435bc5a86715a284a48aa93232d1d48c52c13cab11625c3b95122a0beaf8958de5ec6994613552d63))))))
(br 133
(br 87
(k 8 33 0x8282246296d0821449a8b50c5505052a21c4968a327c8889112d1a4a689d082aaa5094512515730e284288a3314968d32221a52b0c52564b45a8a11861e4a894122234d4718213a1868293211212b20cc525a20a52c4c94d13a509561053144545294d1aaaa844a92284870525230714a557312544ac9450712742c88728e256564d5222534a591b1824b4488995c40b527c888ab1322745c4c5122a5a6224a274528989425885a9552224c4b8898a9a2ac959591424d44a4509594b46084190e25a488b134425221d4b14248c8d87322a0fc3493f2562646895a2c232c20c4552b27e2346a94113a0da569592a2112a28628b254d571614c4a38d326a44513)
(k 8 28 0x16f0ec29eaa8d127d0507d3241bd69167262b88ad10515a314990aa8fa6ad1517120a3245bc9b13a5dc9a8ad099534cf83f88629ad1864b1e51d4b1052ce438649661c11711cc0e64f91a82853d2925a4954b0b52c44089b10e0be2d24f9664b86286295921c968831925ec1325354b27c958b11a28885bd4b18f18a38261a0a122588b888621c418ee14b16f4145a8c546c4192b16ca982457124a4546cca785731eaa92d13a2d4608659aa24a6484a4971053245598a09d1423251b08d2c4948ab16a3392b13cbf8418258d50e63c827d4d2e2264b12ce17c439a606a9a6a782faae898345131223148d92d09f14a244379672a65dd9f11b1cc4e8871365183150506191b2da82868a9a2d5550aca46bf84fa5a1a25885355528c5584ba5222a32d2b11511a294968c11322c4910890c34acd5062a0a648a2a621621fcac95a105146344b695d2a6ab8cb2b23549a93144d3f))
(br 137
(br 136
(k 5 15 0x628a334e514c18992be55c55d310e65ec3551b14534a264b398129630cb89474cc918d3)
(br 141
(k 7 21 0xad056abe5449f9a54d4529451a221c2b47d296142ac97128e1356244c8a131a214a099d2aa32c64a0a192c088293a105524d50d51322b531046850a0a2d4830c15a4604a312b12c1463389e1422c8c993a22a428318b52b40e6af9053244ad4b13f264c5)
(k 8 27 0x1969f96313f64c95851b4a60455d4b1571cc1552562f69e9a731e2aac198a54cc0aae32c489472bc4fc6a96a15a2ba4a415ab6ad658ca48252aa9494ad5f2f652c5ed5327a27ea093355c15e629aa27a344a313f3251506b0c309e97b2b269446abe4a4645550de5156b13a5052b13652c27a95a661124cc4e9451226a8af923324a3a0a27e2d25b4909892b2514c19771aa504a8a56181282565972a25b4b19775fc4a57b1574f44f54b2ba57ca3953266a789584192b2a630cb695f149705152b2544bc9550a9a5652d3d11a2744f54519228c908449213544f5331234c452d470284b512e564908fa514918ab2ba1b4469710e2274a38c9305610578d552d350959aa3449e8b68d52d4d3)))
(br 158
(k 1 0 0x0)
(br 141
(br 138
(k 7 25 0x7e5a9715ac830b527c438338c25a4429112c629a5c4429632224d4a4b0648c4882847d16a344a50c53242d48d1aa142584534528551021e4388910b094d1f4853445348e8810c21c45d1922c2629352823542c2c697123a5343889110246a0a16a2944c9430e2284b683b8ba1ac3c8d31923545b4c5149234b49110d55049a99d0d23683f83195e568b589fa6a60c2dab88c1534648b8aaa10ea78bbb225843251152c52d25)
(br 183
(br 130
(k 7 22 0x494234c509f17709f0f44393f234b5b0e1aa3782354d312544909411963557107311a6ac8502b08914a2e268881132296a786b14e1bc658e62924296a2842d44f8a69422cc5dca09210be1c45289304ca5634452ad613a474a1166628628a11321c44985295e1643e94d18453485039aee6588ea461422744c8ce21c214911aa16a2944886130c7f09289d122214474a126a24643b560d4599512e219cc9)
(k 8 21 0x33a1112fa1832759d17d52c688c319d6f4235c9314284991829a80632843ba6a0fe8886160c484990fac696d1a627e26a26ab58508a38fa3b8c112107c51c3516d13a4c4a89492c648ca38a207f2eea5ad23364695f0792158316959cb50a589b60c628c12c651c489b913a21c0ad60c929430c22447f0ce59cbc93116626cc911a6a8a0ae21921424395f28252488a9a09f2d4c396215f524dc8d12d224a57c3f88d3423443c96a21c88858ae2142568b8ace0875649189f2ce2d4c51714851d))
(br 159
(k 7 18 0x4146191d0c50d11e4588ad142274648c16041e482aa20f230c7f12b1925184297153c6057903094548cb6a4229aa58688af9814d448d252e21815e51d1833145e4c0a9e266534c3155296a88649056357717b23a4ac989412b257cb694506190ac989594129a6a4569312bc9a898b1a53d6b)
(br 106
(k 6 15 0x2be296989251315345353514b2a2214324c534a2255514b0c52148d12518a21caf125414958a39632565354912120ac685aada10e5b4ad)
(br 192
(k 7 24 0x11a11a324a489d1822143042747f284a58609412224cca89055f4c50629422146186913a10e6094a584b889a850a3a688474469612423b6aa95113a30cc55b41491962cc7f18250a9a0c1284414c52825c4a69511f42bc3f9120fe9888e80a48e8fe508d11625c4ad0afa3a52468a460fe07a1a23fa0a63d2504c8b110a828d114a27459931112534508691825c4648ad53c2be2bc3f899474988892864d4d3)
(k 8 23 0x31e429931492344e88294a2646196b0d13265a8c38850c631e3f98a31e52c4896d0cfaf2c9a3a0be474399a60a228cd28b8a3a3143187f1a6278b5aae2ee54430c58547292315452f65cc1a65b54723a304475712e62e2a895709e31e95a964cc30c63c5554b2d46bcc539e18aa384f1054949983157914648431a3ab595e0c367cb890548c27c8e827c6cc99a3a584730af186829432c6c98829465b43243f95a4c427ce796d0fe4d482963192628c1a4a0c128451d4d0a34944e8c907f2b462999122cf83fa5655d5f177161085344a48b533e644b18c5262504ac95115a444b48c3b4e13e4c85250518a2aaac98522218412d9f1824c55f2960e691b264954f))))))
(k 8 28 0x32c1e42c221d930b64cc2e8cb13511a3597d2aa494355a516a4b8ababa15e0be5546310e5f48e9992ba2564749295d15a6acab16659c5553f16b2ae584928ce26c9982db360f2b882d47913e65ade0432565c46188734a574a88f227e2d8feac97b01a216caf1e44d9330a650c6095d34e0f2b89875643f97b1cc55c143222684a09595bc418cb2f22acc52e20b2d2857aaa21498857abaa297d16f11a2acad0ad25250c315571929a83149f95e8e8aa9574cd2119b11d4cd1501bb30d7f29eab88706a6592534651c48873166274bd93f04d58d34a6048d4ac4ac7708d16c15eae846922324ab0b7a7e8e8929362525243452513a514a8a668285686087115a9285a9962562b4a12865884c8b51aa4a4256528b50da2652530610e55967242454d3)))))))))))))
(br 90
(br 101
(k 1 0 0x0)
(br 139
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 68
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 112
(br 109
(k 1 0 0x0)
(br 144
(br 98
(br 102
(k 4 10 0x9520e234338bb0ea144c311621e4bcbf)
(k 8 29 0x30d1b27d6d28a28c59896a3e304838ad0ca20e22c169652aa0e42a84f90a1443c8990ca1f43691f21e2b628a979192aa44d3524a414bf10727411a24a1c85d19242c609055b44c92a17e4ec4e88392b27625c5d9864d432a7a27a93827c3a92541c4a44287d24a5644ea3e24c8593b20a4b49a84b4c343c329231822b445aa613e24a4ac13e88a7a41427d2d30c4ad3b246304568654dc15e20c6492710a50cab9350ce1742c98624a8788b15a28c3d9230f2304ab04b49f0bb15cbf26e2ac5989d29c50c4952f17e4a4494569a12a24f49495b0ab1648b15b5d45155712f28c4bc5f12730c1ed1b01c5552b41a86d27a17caf8c310a888af911614296b690b0fa4a84f45910a27e3689e8fa4642099d13a6482553d2228386493d28a42c9689d1441f4790ad30446c174948bca6a5681c5250ca2143b88217c27c7d1275543c98505d524288c912d15a608c3129255590c148cd7))
(br 140
(k 8 34 0x8785348f2925943298b2aa4b4c2897aee4f41a64793e1025587135c4ec5f13d30cad8a516f2cc91815a4d52f1cc9e94f10225e44c9593d26648c969ae12f5bc6b98b30a4f49aa96678678ad17a4f4a190f1ae4e81026ba4aa288296f47c33c14e67963216968514bd12e524678b10e2174968ad35c4e8c316608b33c29d0515e2ccab2aa1929e92330425e1b44391e1d44988d0fa1a44d94321e254cd055a5e9381944bcc90813046192335c8504b4d725c538b312633c9e94515a2949197602ec4f8d723d2d2e20f4268955bc5688d2aa11eb688507d2f412ccd27a28a1c4b58cd4149a9232fc21e35c54d3f2ea19a9995b4d4a18979351ae4fd4d12f12a26c5292b28624c878ad17a3356f10553c3346b94b24aa48aba8a0bf21435c7348c27c919760d31764ad050bb2fca28ad17a8f86ba7a8d8a692f0bf33446c999ae4b48593d27634c5384b95649ca308b1ae4f45f8d313e24caa91b28a30d07)
(br 146
(br 86
(k 8 33 0x2962de25e27cbe9132aa4ac9e93327e13cc920e5649a9ae1925793b0e220e1b4991072cc43c9330249c07d0964d436841132254d31264f90f14e41d3709f0d244c218a70ca4d43d8712144b83490e33423c9790b0ca0543e9350da11e4c97e28a2ccbb0bf1ae8d82c8389765ac8592723e3349d8b30bb264369561a61062760d2265370ee3047327c668399760b42cc7b08329c4d4590ca2144b8399260854dc3292b0f61dcbb8a72ae2ec4982d2ac214c905923c1644ca36174cf)
(br 50
(k 7 23 0x9a92f0538cf12d4452b1066142c888b524d42f4a281e4bd132304b285910e47a7a27a64867a0e6b8858fa2224984bccf34c12f2165e95935c9b064a7a4acb304092d29c33cb34ec42ca293b0214bcaa96526a5f84bc5fa5620c4390b26e2ca23cb324e25caa90f1362545e99a06d33d1b04091e2ac5382e9322e69a8cd16226c5293d12646cbb)
(br 56
(k 8 26 0x41cb317d0964447312d19e2ed651114f44dd4503e981444aca9a2fc09f0845986d0f22c462553534aa81d2561d40da5f8d316629c4b8bb4b40856506d4dc13e5f8c112e41c439371f44ec958b14f48f14d0d71b45fa6a2b24d452d9934a5bcda94928a2ec2669aa9a4f43aa3619e35cab12b17607735c5d84387d2cc8391b1352fc5354527c538750f4132458bf3344d45f4d71740c343ca291b2fe23c578a70ce4ac30c1c9ae5540ab321f4348d497e2c48285d27a4a895857847b52254959052ca1643a83d25a1dc4accd5bc17b23c9697d226b787519e8783eaaa2ec20e4f93d2aa2144b8bb25a2543a87d54c5184f92d20e4ad370cf2565583e8bf29ca286b8a6a0e4f45d87d25a334ac87517481)
(k 8 27 0x10710b040b525e85e99217a5596d0414f46044d07d12b52599097a2242c518976445354508127e9b885afa12a829351bd33a56cb29052b24bca283d87abc88592b12e30c9b8a315641ca292d07d2049e8b26b8b307327a4d42e94d20e03da3e56ca490752c6089321628c7d0b315552d8113529a879a61794f4cb9852165cc959052fa4ec5989d9a693830d4d0d21862c93d1320d76a45d2bc2cccd0d709726c4dc8727a24cbb0c926a694b78a51822ae698bb26e5ac5e8cd2be24c8790746c4fc42c899592224f4959330e61b45d84798225c59ade22261861a6a4ec8392f28a5f8cf))))
(br 164
(k 5 23 0x16546d0511b28d4d26e27427d6b12625e878bd0ba5d48393d0ca5143a8cf176304aa92d)
(br 130
(k 1 0 0x0)
(k 8 35 0x34c15333c558cd0ce56433c66a5e4453521e0d2aa92324e04b9ae2acaa8cd24643d3550c0d222cd711a274a288313234d4d2b46082c97609495b4d4aa88d17666cb797928a4f42e92328649c6b8952b44e8c111e34c710bb47c8383b8b330c30c879370a217c368770e623ca288b1764bc8f8af14a304698b320e4d833c498c911a4ec609232b4699071665388d9110a643c978cd2042569e846c09c8f12e24c8993b1552764a9790822653521648ca295a234bf0d302b635c8714e43c2ca6a57c2fc698f6624be9592a24a49eada2acc293b2aa42c918bb89aa7a5e44e82d28a42c3499e568c120e328b5935236544ce88132a6248885faf2704bd04f92927659466a7a3e81ae1e4bc9650e2888c319e2ac4e945252554528be9829eb221351821ec348592fa4dc499572d61b4304d323e33447c9797e216c293b1551326792302699e4449189717e598c88d72769e84589fa1e2cc8fa9a5686097a2052d))))))
(br 149
(br 79
(br 93
(k 6 20 0x33c2fc518cf1aa5988514e3e8a103225a28c4c8d528a4d42d2d22d24b46498507a29ca284d26a43c5088524e20a2fa320fa5e85194a20a2149a92d1aa28c510993143148d)
(br 82
(k 3 5 0x12d27a28c5e89d)
(br 103
(k 8 23 0xda20c4c8b10ea1f417e458d30fe6143d89315620c5385915a4289d12527a16f29c9f8c34bcb58990fe2bc4193529626a5687b1ae14c52c9ea0e2783582046d0fe1ec4184921419c4f0855aca28b29354a44148f12f20a4f4b591b0326756114e2362b47d12641ca10ad1054f409e9b8d310627a538d72ce1ec83a9615a11e2c44085926e20c8299d292928a728a354850ad46414ea593a1585692521ec68465052aa4a4649071ae468a593d1621f4a488f20a4d52d)
(br 105
(k 7 23 0x126494a983d11a9e89293b64cbb9612aa3548c92d052d1f51c28e5fa4e24e968772cc4bc1f4bf2b44b5371270bf4945112f18226a928ad1aa53817a39a5e5788892f2aa4650f0bd0e22b48509792a24e9296b21e2143051912735c618be26a1fc3e8a725a47ca1)
(k 8 27 0xa393f2fc998a308b29c9b8ab0c52bc52c9991b41c2966190b0ee2ac5391143c41c9d10f23e51ca593732696896828d3b1664789d23e62c6291b15a29c559371432bc83a4e28613d236234d69712fc8ca4e24a889452a652c9b85995e28e9789d15629d05051d3f0e61f43a87f494a48a32aa1ec4699d26e25e8392715647c5385fa8a4448512f29612a0e646c5654b4944e894a8a464c115927a204469194144452d04f12f30c99a7e42c2b2829332aa5ac888c5216428304a3a0a64c5596b20e939ae01a4409ae8293b4f48f9512525145990715e5842ccc505a274aa91910a2da3e89295a234c912712f2164ec9484d0ea165252a64dc4e83d1561cc6194511b464b4846cd730420caf07d4b4bd0a390724e5f88326e43c8f94525a29c4b4810594146f4852b23042cc6192f2525649b90f14e2745687b14741c71125444559aa0c351d35)))))
(br 94
(k 7 23 0x6692f0e65f8a59869e91121e35c5590b24635496843cd72364ccb18831664dca3849a762ac21e5f96315635c4189b18246ca39861ae8585f8d748c1f4a30bf1ae0bf4ec8f0a741d27095129222839a6295250bf0b317e4a8a71ae2953507d0ab43cbb09d92f2bca38a71762fcc293f32a334b896905798624c8f8bf5849189d0bf4d4a285f94646c29ca28bb21e5a4d510f14e48c48d3b1f519)
(br 89
(k 8 25 0xc313b09790b30d250c311e1d43d8814148c89d24613a628a510524c30d35066a4e2643d8a513a5149a9532469695e1f4568a31762de0b23f9332162ec2ec858772641dc9329624a2ee5653b0e655c9aa4e19a8d89389619a52cb791b1aa4a424d232da83824caf26a0ce41d1b132514969111aa6197e1250c62362ec4c9264f4264c320e2d241c4b15a5f8979a64d4649370ea2954714e2ac17e458791066049a9110ce4dc3687f23623c408af07d2ec41ca10bf2b4558a508f0ea05d8ce46c3f8594943a8ca1042689d86d2b420c790459263e8568e21168385695e15a41ca107d071354a73343544d4ad28a2848387511b1c4b692f15629c529050f413c6a91b1761e4990459aa28488907274cf)
(br 74
(k 8 26 0xbf16f125252a598620e186a598a192428831164cc15d270a30bf49d3b1110c34151f0d723649c7d0b598687846c939592d24649d9372a66199a0cd52c9d94e22230c5195610215c41cc517e56441d452d217e828a30ce20c6b8c12bc20a51488af213d12cbb8b64dc930b6a0e44460aaa20a24c24d072ee204aa9a616f494519292a2444aa94518a2ad0b1451ae4152305193d30c8792714e4e82c9292364bc48cd71a627e858c11561144695a0ad55d35)
(k 8 28 0x7310716f0d53348590715e9f9530a61323991f21e4cc8d8a2a96274304c90d723c7b28e0990b6ace5242f8430d61944795708f51d3f1625f87f0cd29c3991b29647c630ad34c5b448c2bd3f0f61cca72924141cd3b0ce1fc2b4cd29e54c8590f1922749313f15c55829c8d97e2b48f9761769a88794a09915e1dccd106514b39290bf4bc51c3b9762ac4948d9ae2741762ba9619a5385388c82047d4946b89e46cc11251234bc9da0e14b29c6b97126a888b08cd0d248c4189314e41c6095506d2ac9d91107d4a4a288d2140cd494a72aa4d44193b14a51413f5bca721e46ca293514ac68990da0b69688293a29647866ac62eca7885354cf)))))
(br 94
(br 140
(k 8 31 0x51c538195530ab16b54d2f05d08992f23cb3a161a4438792c2968a69926b8a306541c59857a3e1024bcbf2e21824e92723602fd2f524538c10bf41d4721e24cd503545920e5a52f0b34b42589330c2929792a05d92e2cc3687b12a9790717e6686494723e35c9293348c35d450bf14714a29c9f15e4bc878c910f4b53b01acc336a2ed2f09a24c5282c94e1f41769790f1ad2fd2511b2542fc59b0a28e2fd2312f3245bca390709a4cca49a113a46cc298d2e2654d70bf30a35d6908f12a43d0b0d55153f0bf28e14e558af10627ca1811e6b8b22545fa4a2ded49632ce274838c902c88135c35cc90d74cc35d1b23e52c669a92c62ed5311b28c54d454f427e5a45d94b29a27c43899a464f45892d0be134d717e17e4a84bd3f31a55cc294d2365c4b285f1a61365299d17e8788d93a17e5186ba8a1470bf27c92865164268ab1a621c5889d24620c5d89735535)
(br 146
(br 50
(k 8 29 0x69854d2f10b02153525abba1e226a38af26649c1ed2f12958443d1113559c3492e1564dc5f2365ecd709a8af35d2323e166a486b93526c29cd50a3842a526992712e2ca878a712f48c2cd3b41c49c3c85dd0b43c6b97e10f34ca505e4d70a292f55ca591b23ca4aa647c1ecc930225e9493b246136838979560ea579270af2cc5298228e13610a558b10f26a4608978f6097214b095f0f61e44a9430ae19c359866b91f015c975843c8931aa5f825d2f24641c6054727624ca594e06b92e56cc30ce1e48f8a512622c75058cbc98611e5592e2be3d93727648c8fade0b2668a587526e1ae91a3628e0ae6190749c27aa3a9212e4dc9485724610a538d50429ae4d891a3e2948d8932ec2fcb78cd2764dc6195e0ea2fcb30a50bb2ac918af27641c498b33253f)
(br 77
(k 7 25 0x1ec559490ab2148d897a462528386490e6b86491e11e3a91319a12e5d8d50bb12e8f8a30d50f64443b93f0ea10e8396612e24c6d15e0925f84bcbf12a2526b83509a1d4558af1463344b8bb2c42ec5194a1a646c9b947252444ac8930be2bc598bf1629a80b24ba1e134c3)
(k 8 31 0x8583913e444d710b07913f6a4859230ce1263d84f96625427ca309f1cc4fd1b2fc48d5312f2762ccb09a63e86baf20d71f4c10bf1a427a4b8d319a24c5189192a2c8204a38af35d6710727a2fc8d92915e2cc6089f06b91e2c8a330c4f42990f1792fc34a6a0d7164a48d31792fc3d09f1530b24dca296120e2c4d723627e9185f95e2ac1e8671aa28c698c100a2080f26b9864d45586b95e47c5182f0a6584254d321e1dc8304220e27c8793b2464fc588931463a85289524621c588cd26a43c5f8af1860f4108a31341566b84124624c5191f15e41cc91492ec13e5d8d50a23044b8b31461ec27cbf09f4ec255070d5102498164bb59c579351452aca7)))
(k 8 30 0x3d92f35ca79432a629c5788308f43c9b86988381744b88b254538f612e4386735c578b308705d18d4bc8f51c4982e9560590fa6b893156328558930d4534b390730c20e948af12e4182114b0d720e4a91314e49c49d3f15e648b1a769e8a387d13b13a42d4926e2ac6188522648cb88751922bc5394611b174c494716653435d2351435ca4a5a09723647cb192d29629c52451a4e24c838af08323e28c578b31a627d291569e98206710746c5792a6685bcd71a64b49b96328e1b4998c314a2cc51827a0e3048f8af07d25c6693544413f4bca491e46c3196714a5d8d5)))
(br 89
(br 159
(br 83
(k 6 24 0x11e5d93528a0f4918ab14a978414339532464a49a97628c4988b09e6a85da220fa6483e8931566687b15e2746289714225460907)
(br 103
(k 8 24 0x25e27413c3889f09f29e24cbb28a2754904f11e2744f8da14a99832a221764c822d254f45083b8668fe104ad0a397603f91ea399a5dc470cd0ee1c44e8a113e0f48886e07f59c59c8b15c2ee11e568bb8a51f45dd7d13554c3c93d28a08ac89ab2ec3f899a522848707d0a50e26683d0ee1948889913a2842ac4989913a27cad0b61fc24c4583b976b7a3611e10e8d81c43f87d21c21c410b6284a497610e1b83f91610e2796752c0ae5d84f8592b44c85b13a2369e8792922da5084f4dc1fc59c8b1ec46c1d4cd14a22ca489d2aa5bc1e4990cd1dcaf0a515a1e49b87d1265eca48568ea13c9983895e28557)
(br 100
(k 4 10 0xaf3349a9862542686d1453145687d)
(k 8 26 0x4f44a413d1115e5548584a9824ec5592314a8f8cd0ca55c5688893528a3548584b25210e1aa4948c8c12c24bc9492e24a4a897a6a5696f0b216d1aa0964089b4bc8f8a2a1646c3c87711e4f86a8cd15a514b7a4621612e4f89e15a25c23d572364984c88f28a4d49483295a24a9686aa9a28a118a30814440e4918994bc5350b06aa162782049aa4a4f897a7a10e2164f9770ca2649a9291b3132928a118a0b25686251b24d6d2ec0ce278858ad0408fa4f87f25cab84999a9d8354970929295b43b88f27cc32fc12a4f90b0ce194ab8cd14a48c56a6e12e0cd2ae4ec8f843a4aa393309e24ca591b2fc0d52524b8cc98613cbf0f21dc4793713a54cb589315e46c3f93e186b78a541c4949692313a2b46690b20e26a978ea0929652fcb892918a464aa89527a4d48f8ca2943a89d26e46c858a30e2925194af15627d2706691b2de41c2b52928a58c4097e0ad4bc0ce5f8571569d90b14641c9e9af49c7b))))
(br 154
(br 136
(k 4 10 0x9e84a54723667897a6e4b4c2867aaa17e628a7)
(k 8 36 0xc3125302554558a514224c2d8830fe4a46989d28e4cc9d92325a1ec44c2b5250b22844088b13a4b4a493d4bc21c2652f13e5d8368324872b43895525a5349d88b13a479050f20a111b23cad0f2294cd33c10223d2f12630c9d92325a5dcaa856a525f82da524bf0571eca99370c62b2619812262ac4e9231929792a15a44d4f0bf1474f4bf94f2aa1869293b25a1869b89d15693815a8d9292aa4ec6697e51827d2f28e5549d92d28a53ca98ab13a4dcc509ba4e4b82bc8f1765384f8ada3634c8988f11652412f21cad24624c2891310233c1c42912753cc292d292334bc8498b25f8a5a6e03290e1dc3f869246334711025d8388f217648c4592d2521643c94920c538a513a6a84088f0a11aa43852c6d19a25a5d8710ea0f424c648832b45099e14b46c9d066a665382fc53a5e3d85695e13e51cc30790e64ec4f95529e204ab11b5142fc970bf28d19))
(br 98
(k 5 15 0x839862bd3d20a3349687b24e28c3e8a397e304538ad)
(br 164
(br 93
(k 7 22 0x408968a69aa4cc9f22626c528932461447d09325e66833c7d1a64951b04f892a662e6b68fa26c1a8932464b4288a5414a283889a20a42c2694629a4c84c89791f41466a7a02468ca5e4cc7d53496847a7a1942894519a25e5294e4dc264a1)
(k 8 23 0x9f4152515533420d2326e19e8d8952ae25c46cc304f98693843905236578a30c330426c8ca1624e20e2c693a4a24ca296d25a46caa90b2fc49c1cc42d2714d22621c829a62aca9a4a4dc60892a0e216b6849cd34f41cc9d0558e68d8939234b42766799a09d4147512730c41c9392313a54c5590526e29c9751c052a4e6a923464b69571324dca292d21630451d1b5c441c4cc4cca8a8e55c8587f08f3028c91324604799e3391613e8d8e62665183995e06995123d4735a44c528af20e46c55a4e13e4e851d2730c534d698d2ea194b6893a5a4ec1cc95182264a2ae227a20e92b2617e26c9b90712a5b54b0ab91e5c43a8af14e2ac918478c324628c4e8d50ea3192e0032fcb78c314229c998a33352f))
(k 8 23 0x1e4439852324f95714e25e50852d2530c14ea588715e9e95529e342a388cb0220a0595d44186523cbb0c325e8382054d14a2643c88c86d5b451d0731a5142052d186274d501fcd325a41c559234bca695527a614ad22608c95e6199a08f4949d93325a25e83894a3620e3c83e89a17611e4084f09a9e89908128452c9d13d1144f41c44c90b2464ec97a4a5c4968650ea27a648829423684e8918d521cad0bb12f4b4c29370f61764dca3a7a13c9d8a744c53581052906276498c90ea2bc5587d0f608c94a24d4b23c24cad12546c6153d10715a5099a6784384949f2362bc2588734c4f4a389f2aa8392a09e9852aaa5865226274ab895246334414af26629c3ea3e2b497)))))
(br 154
(br 106
(k 7 21 0x971c46187910a49ca484112620c4d825c398c32fcbc85129254c93a5e4dc518ab020c51d4b2b40da5f87f26e53cb11c42888114d5244dd1b11e1e44292d33c5d8d30bf11e29c4d8850bf1ec938a30a2524408b22941c49d)
(br 64
(k 7 25 0x4b8ba43c3d88d84a49f4f4a4842838a36369452fc41817e9e94f10e0742085935cd308312e918a506b97e5182195612e2fc650d727a34caf0878ba0ba5f8ab28a34d192aa2224e84e99217e668428369421ac9987b15634c4947330a4dca78771065548899e17e284478d30b245848c9507a5388ca5a17e4b4bb)
(br 93
(k 5 16 0xe221e33c3b8a72aa53c93867a6e19e9e89a2ac288c513d25c888a3)
(br 102
(k 4 12 0xcc90e30c648832ee48c5184baa64dc558a7)
(br 74
(k 8 21 0x2b49f08f30c26ca493d1255b4aa8ad18114b4fc9795328ea183d81e0573063d84a14b4fc3b07319cd70a59ae634c5043d2f35c33b4a18618642b260771114f43f887ae626cc305d5648c9330ce28c5692e0c31a613e46c7b35c3393b0674bc4389712531449a4e10f284628a32aa2743391127a18a6b8ad2bc4948d9632524cc9f8c09275544b89329e46462a4615a48c558b11265142e91110a2bc4b89e98a5389f81b48f2fe594ac94b29e55499a1e44430c7b27627e91891b4a31426656d2f27e51c34c29a36a8e30c6294952c4bd2315b55d1b04c9ae9e827c5692946c6284f29260c1ec928c50b44f4650fe4ec9193314e43caa89749c23648cad514bf)
(br 136
(k 6 16 0x146514a98ab15e4cc8d8c31ae27633cb292f2ea54cd095118631525332352c286b8cf12f3145f8795e4698a5)
(br 78
(k 4 13 0x4642f2464ad0e225c679ae15a878a714a14458879)
(k 8 25 0xad05692728a4a4c297d3144f4a78991462b56d0a134c1288d8762b6604a5a8625e8c85f35c5281c4978751a626452d1b2b45284390a23c828b10f225e1dc6994928a4cc8c849a365094f33c2865694e12f4652d16d1592364eca392d10a49c9795a29c5595529e26c478c52862950f015c23284628a305a464c306793f0cf51cc98c526659d1b046c7b52cdb8570be50d1909e29cc083da4e25c2b43983b14e1ecad8cf10f23c2b51b34a49d2906d4b4bf0278698da8787b18533c5393d06d25ca7887a4e3240e264d1b30229c3487905a53c2f89924e23643ca111b1ec9789728a4ecbf14308f4dca292914b1ec4952704294752c9384299e2846989946c1b49735c1c5550bf28c2852d0d31264b4c094f2a63241a6a99ae28c1b497a4e2a61d88307129c9d8a1956296879450d74dc4b89f94725e514a79370b24eca986710f2ac4992d12d464cf2b54d))))))))
(br 147
(k 5 15 0x25c5197e286299630a32ac338a1bb64f43f90b15e51c618bb)
(br 158
(k 6 17 0x18635c5b4a30d750c528af0c34dc970c352c49897a661165389791f1565d8614ad1022646189320a23c5d99e04eb6e64d2926623c9b94914e838c28a3a968d835c5191f12612e6198d2c6d785397646c5786b8f633d11)
(br 93
(k 5 15 0x16d19e05f1f525252284a7850a5a0e26287711b28c01a5091e25a29a5f9360fa47ca7105144354a5)
(br 83
(k 5 11 0x5fa6626c4790705f91642821483916a989508158c1e87f)
(br 39
(k 7 27 0x2b420a64c9296f09308c2f95f2162fea38572fd331360bf3546308154c4a89d11e50c1d43549297e1e44385f89a2543584391e26c8289d30c30a15cbf31430c458fe19e41caf11918a24a3144aa965b42fc8c93b6dc25d0511942c9789d10e2bca30cf23e55849a6e2223144ccc91022c4ac94929e2fc8c9810a352c16c4b53351c26d370a330c3f84449710252d072aa25e0a6a98c3414d7)
(k 8 26 0x18a08f2fc0965f43686315a5f92e17e8d94328a4dc648c52a623622cd749428cab05348116241497125142428a992a20ac689b18a2522852d28a24a5684bcd72ac4786b93a3d825ccf2bc61825412c25e4aa5246c55a4a4642b52d12d5c4a4a8e1ec25a5f9262bc1ad4a4c288f2369299e126c984bcbf082214558af09735c8112532425e968bf10246cc094d0644b412c8f32a5c4a48c5236a5833d2d42c2b5592aa1472fc8588f1362848f93704990a678af2964b4628c32b219e64a0ab680e4bf1332861dc931430cc2fc6704b97eb184b8c61fca982143930c478569462acd5))))))))))))
(k 1 0 0x0)))))))))
(br 105
(br 139
(k 1 0 0x0)
(br 98
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 145
(k 1 0 0x0)
(br 112
(br 109
(k 2 2 0x47cbd)
(br 134
(br 151
(br 106
(k 8 26 0x3b014a6a4b44693b0964f85909f24a22cad2fc2449b0a232c5884384fa4e598489021d45a52b05697e5d8a585f823d2714e4f9790c6408c324a4a42e92b30426a1bc9692929c9988b11e15cab8872ee2ec5e8ad1962c50f0d08c149c9b8ad2ae25cb994f26aad85681bcbf26e2346084a962204a993e1d4958c31b424e25cc11462546592b12912e569370ad56d6b019c588b31bd4d23252446481256838564599692b45f87d1762523c88b11e224618c126626e408a729a1629a885081234cf)
(br 94
(k 8 24 0x4a42b4c91452444095e02795e2cc458de4b8488ad4d4428b3a1e15e958579760f615a9388f10a4f823c4b95a60c518bb5ac06f2bc950be15cb68852265242cd075dc2bc2bc64856ace3d88b2565ac42aae1929b883883a4a22c2e8850fa43c8705692e27c438c620e61859c254ad12244c9ea6a21c4796f12e166ac8b793330622d7708b24a8385bcad5ac43c810d616f41cb4a565f8378b311618c8789f3042244944f8c92be09a2344d4892bc5f839936524244571163d82e8c60ba5882e90a09b1ecc10c10545243909511b0d6578cb92e214898631690bc4588f0428ae4f89588613e2bc15e3dace0bc12e278d618c2bd6d11e5ec45ab63786089a93e618a590e1364d442a6605d1948104b8de4942f85715e23c458872ecd7)
(br 86
(k 8 30 0x478258929350969b9570ce26a4b8928ba12e3183a8b2514cf12a224488851821bc2c4d716749c2c44a95b2862244886343c51833c37a4a2549b95e32c33cbb12504b8915ac6794d2c48c96928a5f86094e14e3045887f0725ac1fccb0fa1d45983a94533c054a104513b2543f8960eab088512d12d33c6088f2f26052518111e254c906f1922769b89589653c9e892ac221496a524f859c4b90f09218c6f0ae1c49b9132b6194968b10bf1ec5ac1d92d24e44c3d84926e43c2e8650ae608838ea214678bb23409e19c358753249a84f8da2ec3f95716229c838891662fc8b)
(k 8 25 0x9611e49c538570a14ac5782c850b8aa284b0c6408508f615eba8a312e19eb889110e10a17e6093e145204d70852c41a1514c108b1948995b0aa2bc5389f1bc136838c1324284750252b28b127a32982644a680de879022c51909598222c2c8670ea4685f97124243d6b08d21c20452449c4b8de8c96b0fe2149f09b1668d8538c35142c5252b21e40f608529cc311656c4fa1e2cc5a52b23625ca10bf1ae2245a50f4d421e2444b87d2042e8672b235c3a88726a0fe5f91e04f9824648116b5a49287910a1d4ac93528c35c0fe618a6aea4ec19c5d1794949388d29c2084da660e65088b0c11ec4386d08f0fe1271bc8994e599350a7514c9050a5656c3c9711ae2248d8b313e186478cb2bc95))))
(br 148
(br 96
(k 8 28 0x30c13eb58538a69ae389430d741c4592a13343c83a4a21e9d89697e24abe8494ad5840d63790a1071925699e0e2254539022765e82fd6b3543545d0ad24e484a593d29e26c07a28c568e283830c9510ad486d0ba144be92d10f13e46897056a6e4ccb092d27a6a4468468da174d713d33c214bf17a498a690f27a1ec3784d12e53c3092713341ca18511aa32a354550d2174968650c3214598bf27615a678aa8855845844997a15a44c9094b19635c8393d16628c2a8c35f441)
(k 8 29 0x3993d41c53c7b16228421e5693e52c4285e90e26e4b92704b85d4a710f2c4408972553716749c338bd2d65843d91313e4b49a94b1ae6189b92b2265849693526652cc79251ae5ac4b94f28c153254898b12b4a588512e21c518518af0be4ac4289f12e61847ad620ea793524aa1830c9313e1b4bb98f2d644ca587b1462c4d517609541c29d2724a44c9990f2fc0f64a90f20e6585785e8bf25d3b1660bf354838af27a21c3c86a82b4928965353721e22c5383891a5882b489a6e594a105095a23cad86a92d10e9b8591921e5350a1204cf))
(br 131
(k 1 0 0x0)
(br 157
(k 8 29 0x9b1821e49e9210ba24c4088911e2bc648a10a12fc24a4b4b7962534a893323252c478af27a24a908478f619c53d1314e18c4595a50c518cb12a2f427c30463d4324a20c958a124cad8af16615e29c46943126ac85fa6a16663d5715b1826486484b1264ac31885182354bd093342b585642c4930911424093e1cc27ca30bf5541885f96617e3043d85d2d63383d97a06aade5f92e0b1142488ad4d42b5b70c197eb389999220c55424c9511a5784996f13e47a9a938ad85689297e63c8c9495344088b0ad28c0259224f88d49c49d6b2ea55ca2982049a4a5f97a15a27cba88b2aeaf8538ae26c658971bc12a4f4588a11069388d17e4ac3a8c915e2f44d98606093e33cbb97e22c49ccb096916ab8abaa617a9b9211552664d4bb85946aa4e4d49b933534b58a9aae22c950909825bd2b0bf0bf354790cf44d0f)
(k 8 25 0x2b41774cc8785098693a9a2bea181dd4d54c17aa690e17e18643c8935457c618a129c2f42f48914417a29a5fabe32c5f14d21e24a618c92a636861ab603244089110aaf87517a2c42b98325a4f8bb14e9385ea366b85349f53c43d570a997a3545881b49f2b453a6e2ee17aa992e03981b53725c428bb2c4284632b4538591262246188992b2fc5793d10e0da3c825c429623a8811160ea478399926782c43a93311619c3d8811426795712e5dc578c912252c938bd12a29cb3)))))
(br 94
(br 146
(br 107
(k 8 29 0x13713609f1829680b992464a69832b2674a2a5e21c04b2b49390f1363998324c61860a8e0d42fc4307b1444645f06093e0f69794925408f13e2fd5b2660e4ac86f12651c2594d10a464ad12a4b89795f12142c618870f217cbb06092f2b43047b0de21c958c30f2328a38978ad4dc3c87b0de5881ec3991919212cad13e5144186f06f1d43c8951625249595e03054526651da5302464a69652ce5743199129221cb08b14bd0705792a15b1d48395a584a699112212a3ca521868d83787b30a27c6194923246d35)
(br 95
(k 7 25 0x871263e8938b327c2250f15e13b1474bc8895f2aeae84b12f47c27d0f20e464d515723251c618934ac25e4fa8a2221cc4d0851362bca292f0ba1e4889070840912566a91241d67252147126224af97b332d499128a47c25e3ca0e59ca492a0b3354be92d0f416612843c97a5a4649d9aa5148f92930a41cad07348451c3c8c321e214858b10f625cad9211942922968c844aba25cd50a219495893b0a2153517d29243c8c92125641d1b)
(k 8 31 0x11127c9a88511e1bc9485d0d64f4898950f657c5d83d927306254c89134bc9d8c912213e528a312724c0f612c47a5a15343c4ba320ea6495e12e24c6509512743cc11594ac12e97a0e09494d4dc8d93527c3b92b2d624c0854bd372364a44a91343c4bc608de15e3048f2ae25e25437a8e29409e28c8f41c23cc312d25c4a4d504ba0e24c9a8ca0bf95ea6a764d83248514643841c43cad24c2f86f23e146858c309b25a49c5187910e4649f292c2827c4aace1e4ab91b19228c6a92905795a4d48f0304b58b113c6a9351462549f4dc2248708741c1cd9b0895243b810e19d074bcb793551c4bc5fc5793e42c970d511e2b4bb0792324b4be83f2ae5743796b24e4849a91128eb181e52f4acb3)))
(br 158
(k 8 29 0x28a25c578a505794712e4a820caf294839132b4438438958c2498c314509f1472b51f4ec12e97aca29a4bc8d90749c2945048c87910254c9b92a28a5184f8ae0de8385daca0f623c630ee28e58c971071945648c90e5982252b12f28a1949991f23615a0e697a56534a492a5f847c57a8a10e9b8bf2da44d11097a8e47cb292703d92a5f8fa0c195b12ec68c94bc5d94f12662ca388dafa4449d861a6e50d3504bd1b3225f49988d2ba22c8992b2422ba9498525a5689b89522456d4510e252498c32c225e514ca9820f62c447aca28a30c9397d2c246cb2887292225071354642549484109f524838a8a36534b28579531765944d9850ba41ca68c313e448572fa124b0879232a084485148956d1109f1f4d7)
(k 8 28 0x48415e9aa5e13535c7b10a4ac898c10c143c8d95f0d725e27d4d1aa12f4b4a6a3e15d4bc6aac21825149594d28e3541aca530a2c4269131462144a97942c4bd3b0d549c09a2551b12e44c5894f0ca4ac528b31754b48596127647c6084cd4d2fa2c4969aa28d49052444a369a97708a58cbc93b0d544c8590f23e4ac4d427ca3895a4e44c85891524b31355746452904f8851260f46b90f15e235491022824a92928aa692103d4442b425ca49aa96856c89832a926a8a310a4448d85f2ea5946b855584bf0a491f0f25f88721620c9b9532da43c43c9092b24e5342cd4910e4ec888a31022fd2d10a5944a8fa0c4a5e5346aa5a04a8d52dab494b2fcad8af2ba54c5d89794d26c43d570bc95a528a38ad2cc21e6aa9e26651c972769a8528855843544b53b30a484a091b49c2ba978939aa5185691b35c35cc104f92b35456a3e23e12aa3a8a8c8a291912b52507)))
(br 106
(br 89
(br 164
(k 8 25 0x1b44b84a8b19691b44149728219e8c95514e4f83994a2ec494a390b2d646cab94f26e50425412e4f8a72d68c9592aa4cc46c12c555049b84c80d33d4d04aa4e52c4b8da1322949b94b0f621cb28cf226ba81bc9f28e17e1bd2f19e555051f42945913323e46c9a8770ca2549b88920c3047528a4ac1c45d82fc4b93e2ec898a312729c8909393247cb59372ae28c52a5611333c8290613e4acb10890da25caa8a310e49c188ea1552241aa321061c4b191f0a21fc609190ee5049a92b0f61d44f87a03687549c1a8830f654c6788b2248114714613ca092b17e1d41d52720a42c388b29688f809e36a5e2049531a25e968cf26e5156d0069621c44b85914e55c6094f10242c1e860a560894949528244c5d95528a11296867a6e20c3aaba25650507)
(k 8 26 0x8e0da1532b49d92507d2c25144490525e1e5592228f94d2ba4d42c93e1ec1e4a514e132858871020fe15c3387d2aa2ec43823c7306d1fc21c7d2944647101b47d25a9291129e44d5d039a6ab68690569623a84f856a26448a98b122c2956104f962958a992b29c4082b8b097625a92892b0a26a458812640dab68f26789285356d47cc106711929cac95710225609f2b46710b5743e8812fc9b8a994d1025acab86f2ba4d5550f621c9515506d1e4b49112fa5042954529a25e8c87b41c15aaa89723228e4ad2508142c3d91f25e41d27))
(br 169
(k 6 23 0x43c29c9688d09f2c4cf4ac8587b10f21c21e234a494e2326798625a2551f12e13e46c258631261ec889430ce4ec539570ba4dc4a92f23e2248588f20e568cb)
(k 8 35 0x5342644942e8751326092d4ac3d8970da0aa92a4642887b13247c678972c25f4b68712ba23233c9795d1b42c8552fc25a29d252443e93e09549c8c92f32c41c5191a21e11929a9a84f92b11a1ed5513533c4d492a5e07327c958590e21ed6d23e0da255072fc5a561216568928972f22048f8cf2325289682b4bf1829588d12e5d82d66790f2b2545250a6a329a8cb092a56465550ca09d92e18c9b92f136694c09550ba1a5351321bcae87d12228c4989a8932fc8587b2ae49c0972fd350f64a9910cb29c388bb2b44b51f15541cb108c92f26e26c9296d12e33c3388317624436a9a234c305da3e44c8c95b12e2565293714620a588a393b5340955343692d2fc60a4e25abe85552757426a9683688d254329862da3e8ae8c12c630c5d95515d27642ccab1a25ca695b09f134be91f4942c4cb14541d49)))
(br 130
(br 103
(k 6 31 0x1710134891cc41a8e2144d90b2941355f02b47c4f85d0e2234308771764788112e55ca78c315e2fc588598fa3240da5989728a5344485d46429c464c11922fc8887b1621c521)
(k 8 25 0x18d134a482e8b30b32fc43935061a569395f0b32bd1b127166ae897051c9f09f4ac167524518794bc4395e5991908927a9a85d12e5284f8ea16629428e9e84aa92494a695f18649c35cad9470b24643a92b1669aa360ca448972c22046d027ca51022fd1f1ae244588971f42168fafa1ae458978d72925f52111f0950338872cc2e9120f63e91913623e4794a2c4a787712e55c2c43d9ae2366184bc994ac2948d9920da5542aa2949f14d25e55d3d0ae46c328750ba8f92d304232d89a72aa524bf9752d655cb0943216494ae9111765f49689351d5304aa7a08911b2eca51929795718251c4b92117e1d4ae9192b64d46b94d51402fc6d5351b28a3244ba6a29c5d96111e15d464c12aa1943897d0d72245287d23e428518a296f25e21445961122444bf1762bc528972a629ca68255215248d))
(br 64
(k 1 0 0x0)
(br 146
(br 86
(br 144
(k 7 32 0x5388f26e12f26e6090b30a29ca68a314a2c4c19352be2cc47cc92d64ec224af27c11f445372664d4abafa1ae3288f8ee2ec42c4f8b322c0e64f97e13756d0f24e0f683819c7304b25c8992b2664d44ac194969665543b85d26a4cd3707f55c878a712f41c27cc933c56ca284fa6e25c578bb08f33c5f9072664ec931530ad8e6978bf20e634c193d2fa4cc9d92746427d1b)
(k 8 30 0x1596143e92d28e06526c9aa5e1bc4786733c4bd572260948f8af17e49c4b8a312a11e4989b89d89ba6a4b4939431960734d5852c449849cb12144bc3304a0679425888221e5f8aeac25144488f035c938b32fc659534d51b15e23e4bc9514619e12a5299225a6093e1534bc5fa222a6458a38cf42c0752328591127a082978d094e194184a53043b9352762bc448649662166152717611e2c4bf064a5e54d0709f09b90a26c968991223048c8bb2c45396128a24c4788397e2bc2e86b33c1622cc519071ae5084f92a8da5619e08f2bcaa96327622c6b94310a46c878971261ac2e88f90f12e4faa642c7b))
(k 7 18 0x17623660890a4e25c29c6520e12a43c9a92928e42c325074ac44822c329822eccf0cf0679624f94212f2844a95e14e1f41f49f09a4b419257aae4ac8d8cf28e2369386787d12f49c8f91e047a8e4392b12a47c6d061067a7a0ce4849994521d2f2925f493a0e25e8985d8a72c415c23c4f9351922691b28cb3))
(k 7 25 0xcf2264cca19552224ec948a5a5e9094f28e08f52c94a6a23e51c8994329e24c538d72ec1cc771211331354bc418ea44c5f83514e2949d89099e4b85144b92928e2346b8314bc2c98514e4ec36877126464650598a70ae60c9488b54c3b98b2fa55c85aba19e9e84fa5617623239a1e49c25e47c87aa6256a2ade09f484bf96f27a32ca18909ae43c8f9471451594d52f21622295a6e14a174be94d0da44cba92925e1d561))))))))
(k 1 0 0x0))))))))
(br 138
(k 1 0 0x0)
(br 111
(br 133
(br 137
(br 109
(k 7 31 0x65a7e514a5594679531762dcca8851122744c840afa53ca88952ba5249889f8508629494b41451726225a3685d90a254a506512a5789fac233d41145192214bf0b710232d7112d102574ca8952e233c8d0b7564708579aa18617b284bf1962dc5d852a62354a994f19e9a8708c928a55c3b97311230cb59592ce2eca79412a6aa8d1)
(br 104
(k 7 27 0x2b41949293515e2346b92b04c4d726a4444693a59cab89896ebe85b8af0ae1fc448d7116a984195a0b748c578d72be398bb2f42356904888d48ccf01ae4e92655c8b92b15a33cbd5bc2346912d2a25249a90211a3a84b49197a2445686f07324cc48690952044d95d16e17a4295112b4944954958448d5912b15a5882dd2d19e6386795b161286176969022fc588c71ae8289a896962584a1)
(br 99
(k 8 31 0x2e40de459621cc4a80d93f0b911f2c425ca30ae1bc3ea465643495a1ac1fc4799617e2e4a107a22409948cb12ec2fc590a12040ae1bc658ad4b44c8870c6284a50c524c32c750b09410935cc4c92f11e1dcbb0de25c5f8b14145a49b04b0265410d64452b2b25c4b198a1165686720a2ec498772dc1622b4478892e45d91a0bb2fc2ecb10ea4142f4629462dc529aa3842ec5e89d117294c30414cd2c2509450d61d43c88f13526c348730fa6145897110230c5b8bd1352b4529921411412b497142414a995523e45c939690be2ec448b913130c658e135c2e4cf)
(br 139
(k 7 22 0xbd28cb912e4d44c8a50e2504508b10b92ae59cb695f30c338751490a1504589790b15dc528b7244089142969725d8a08a50f65649f8ad32c0a158c618b4976a487512e828b08b093f32cc905f9262dc508c31926b8a285dafa28217e244bd20ab6848af2142bb8568c6122b888292a122b78959aa1924fc710c96145c98a1924145e88314630ccf)
(br 94
(k 8 33 0x2222dc24416eb8ac25fc5f4ad1aa294515651454452324a2462444692727e59c98a6a0518f22044886b13a18c3f8a7a56254ab88d15a1b5232be59ca1ac62fa4c54909723cb912610e15a25c369870f630c4197223c2b5270913542449d12d4ac25e9a92b4942c69f893a562b4b72fc2e2a288f10254cb395716ea0892a0a1d417e5699216e097282918e6292938a991e122bb96f05f96e1e4d508319232896848946b38a085ba22ab82ca2564b946919492e45045f90e1920915c49717e5bcad0aba5608349cbf30c50492a0a628cf04b93a2e44087511e2545284595a16e5787b11a106828632ce49c4399b19e24c890648d510e629052ec2d6458af18a444958b92ba2b49a8ad9921571c24b9ab0b623c6488110a594bd9632a24bc92935296254ae892a0a49c9309308b23c8893524e14957c8323e1ec5c8afa565f80a08a24d4bf4c446891274c316e2ecd7)
(k 7 25 0x2ca12e8882a2514a4986458a30d52dc9d8bb24e5c8b29112642be49d3f0b1514a88c524a524b288f2fc5085f8b72c2a0825ca52ae54c9686332c11a0f62ec2b8932922644ac5d88335422c8f13f5149297e2465296712e2849d8938ea2aa8292a33c53cb74d44d45dc499412fa584448b712e5f94914233cad02b98a5842fd45324384a98ad0c92ae574b796723e50ca588319624ca49311c24b8bb1352e4bb90516e224d7))))))
(br 143
(br 104
(br 103
(k 5 11 0x8d4fca482453f17a8292f1054944150f12f214888589114c42a252498a1e61cb394d17a45d3b)
(br 94
(k 7 24 0x10510528c5d8a991a2c4878518d72742444a818c8e851224bd93f0a64093105d17c0a8c884e189254731310da1c8be8d612a8889895a2865f88296e15a5184a95317d4948ea46558888889052d652c9192a2144949d0bb2c42ac4094313a2bc3191e3143b8ad17e1562fcb75bc22c22d2d04447b5d4a194d2ac8e93f12548cb9)
(br 152
(k 6 22 0x5888b13a23c3e89b2e6b8888b2a534be8cd24a214628162b19731761f4428892a28792f29a52c928c51d44acad142156a989296e14251891)
(k 8 30 0xa4831d4917e2ecae8a324e284c494b2a25544493b2544893f414554b905c891276a6aea5f44e84148d2a6574ac9a511e26c1d99530a5d4a68550be32d1d0b9334334750438d728e4ec48a0a274c797b10549c2552f3122e4bea4a0b948cad04fd55154116bf8b92a62ecc592f2562bd230bfa462ec459a90e61ec751420e648c318bb15e684c29ad0ba414950cb09dae2558bf2fa2844788b34a654ba9a930a1ec5e4aa8752ed4d018c8734e5ac47553296aa92b2ce45c9395729e1cc9793b20a5d4adb2212a554a19532b25c49f92b08a644c297d5a447432c5da0a5188792349420a49c9da3a28c878bf2d231c5e54d1424acad88f0f62555d11d0abaaa50c9594d48d5113b214b103a85592a9187314656cc28b91ae2ec52d2713f4ac3288525e31487a2215a24428ca98c517ea49691622e448d250b9444b7))))
(br 99
(k 8 30 0x14727e28c3d858a624442e85698b1422244e8952562ac1b89748c26d491c219f48c8b96734e52419d910ba0e2444ab10f2242c856a3a2845d8e10ab3544d90e12b48c4487b12e2849389b1465c97e2dc5293b2a61cc43c828ab94221e9485694617a958988f6564aa91d1053545d91107b1324748292515a2844448b2fc3898a129222878b8a5a12518a398bb41431888a620ba649ae2b24a4b396d2625349f8c50e65242ac9290518a5842c5314b49d8399832e22c45f89d17659c4b88f256878588a121e5ac8b855b1e2fd430bf04391d2ad2313b414a496b18aaa8aa8b1444709962b24bc25d05192618cf)
(br 139
(k 8 27 0x30d712d654ca39a116e2f42fc23ac22ec568731ae534678a514d14235c890bf12e1746799225ab99811222c22943547123a5ecb485f8c54a4294c912233c3142d66a8c5644a387515a294508c92f69f93b52c17a6a94512aa8831962176658658652e6224810508c335c5245098a142564b888e823ae22844598a18a64a7e112a382954950c1929f8912e62f45d2f616e3998111d28ea88628d713a978b11a92046582548f19629240a762922fca18a55e505)
(br 80
(k 5 17 0x15a35cc90ea234b98811722c4515232aa2c27092d262524658b7)
(br 64
(k 5 23 0xb08b92925dca69732b24bc1950513a2bc5b89b186554649ae2945196711e4fc444cb)
(br 164
(k 7 23 0x4a8478c321e6144492b0ca5a498945048a9649c9590f14d2ac61925147254bf04b93f2865dc9392b2fca68a528e5c843c828ab1852d14723a5aca68822625d97a1564d860d7d1464b45283108233caa95a0c51442f49110e2fa3088291a17a4c86f1632dc60c82931224a691d35c35c710bf38465959)
(br 101
(k 2 2 0x2c44ecab)
(br 107
(k 5 16 0x4b451ca9a622a28782ea9a1bc2f4a594d2dc43ca58951564c88d0e217a8e91110f554ac862a0a12925cc9)
(k 8 28 0x172a2aaa544bc90f2b65b4969111563344288930a574b08631c25f8989473064b4a18c32ae25c4c50f11148c978752764a9290e12ae25c5c8b72b42fcc914a0a28558b12e464844abab18b6b464bc2545595a5d42990508912e9289692f60c58c29a474a3a7ea295b2524b497892a629185b8835cc2d65c9252da6144fd7150c49425c25d310da9f9865f85a470a8a5acb68a185fa8e9686a91225ac495d2764748890f25232452a562ecbd05e94a48ca68cf27ea98ae91105fa5652ca1895a7e2c21472f53122254c144b75152316b5b42fca99430ce5b4b48613122ed2512347415d48d312522549596d23a26cd50870ca1e44b89b17e30d0f0bd15a2244789b14a091a8e54cb587910e6457108352c6453f4c448d8921e474948714b4ac82e4d525a1e48e8512763345baaa1220af23c4e9452f4444510da4b42f4610e2554ac992094a765ac4e89524651c4496f2a6b08bb30a144b492d414c5)))))))))
(br 146
(br 109
(k 5 14 0x25c654d698529432d351a2254315590972fc448659c2474988cf)
(br 104
(k 8 24 0x67843c679964bc9394729631c2ac9b11e2626ba6a03da6ab797e156a489196e286af93b1690274bf10f17c478c2956be9534c4c496524e4eca18a98bf48c28c91b4a6446797a28e54c9195925e59c2f5432762846d0abad26449d92f1675f447824cbf144890a5b426549d8692a62545092319e2044d9612b232d2d0ab9962865f89193e49ca78af8bf2f43b856c5797a4785f98e276112a185f29e3a84790a112628ad87713e31c9b1ae162b385096e17a67a0a0b72acb09491232fca38aaab62863a8a1a5a4ed2b0aea8631c3b8a8aa65ecc286b16e15548d350a9a46224a3aee49ca589b29235cb388f18a4ed1d)
(br 103
(k 1 1 0xb9)
(br 99
(k 7 24 0x2dc8298a2fc408b12a24d448d3104fa8613e156a18bb14662ca992b48c2555f28a2fc3d8ada4e4b42ad491811424ad3b15120a4b8a492b28a4a44fac212a4484d50f2be988e132c2f4102194ab25c6287d0c22e45d8ad13e17a4d531142384d7025d3525251d0f14227c528b70ad324449731464b4918a8a0a2c52f)
(k 8 31 0x25c30c9d8c91222c4246a892e9a89b0c916228c498bb53c2e52712b56cb092d28a6582550521c5d53113526230c27cb925e52c648ee256415491350af92932c9f12621c5c92704f99656c98891294a488f0be2ecad12312e5247097e0bea384ac4d8cd1262bc5d8c915a5f4c092929e1dc5fa6a6b84a9122dc254294a13140949ae649230bf5845584bd233848e8aaa6a958950a52e4384891625dc989160bb146568830a21e4a4852454d61314910c215ac29811725444082ac2ace113e2e49730258456d2924e15b25d2f25a6b85684898a448ad8a99ae2552b0c92fa334828613225944e92d2966044094f1725849785fa5691856c972869a859d51020441a6a1d4a78732fa6843c8932c21dc5f85c93a314d725a27c518b71924b84d497254c892314a225690a513a2ba4d44f9ae1494d4ab1631cc4b8be9290ee574c314617eb9943276654a98144d74b491a622c4bd)))))
(br 149
(br 109
(k 7 29 0x5042ca5298669cb08c515d624ab94f56caf88d1c25c4a1852a9247450c31c4d94a9f8adaa618a4bd0f11227e5b8a49762fc214504a494705a614b28a30ea0c661951136514325171834745b94a2ec4a8bf11a2240a5505170b2a2e165a531a254c19952da614c492d0ea274a98a298a2fca11c2b4828a8b95325e34e96ab643ca1a6a050aba5c4669350d2a08bf0c669c658754c414a648892be234a493515e6a8d1)
(br 82
(k 7 35 0x638891926589b0971063346398a16530a314cd2842b45f0a32e42e5350cb1623694909f2924085d9162f414331c5887727e53c9396b2be284cb2c20879963aace4442c553116186418988c6156518a495e2c28b861a462be5c89914160cc483a91731432c96af2143292625752b45d82dea083927e544918612ae65c3499625c6194713e45c4097918a668bd1aa4a92f)
(br 107
(k 8 24 0x12f1612bca99751a22e4a2825cb94b42f5670bd2b427426a4a94328e444a08a12ac284c30cc96d1366450f2f2444948af142514b1a5e3442849f09d15b334c9176b482ac4f8770b21ac668652f45c8c61862343585b3262925546387d12a4c89b2f653c568af17658c5597e3845b8318e115a2844f85e8509c22b6a09562dc505530bf6148e8cd2242c2cf855a2258c50c4b93251415d286a095658d2f0bf5aca88a10ab18e9a95524e53c11130232c628ad5d4b58bf58cb097343c43c5d43d88b17ea09850e22b4428c52aa2242f4b91425accd16322294818c8b59c19a4d48887729e49c951364a4aa8b92ce4f80974d50f2ac4f9470bb1565085e8429323692714157c2e44f89d1762842f488b2296888a5217a289861492ac4449a97a29897845a1e2fcb70ab54d31)
(br 151
(k 5 15 0x918a3a6a98889222246ad94128a314948d519230c4b93f)
(br 104
(k 8 28 0x12d2c48780b75c575143654b114654d311022aa31cb098b32257ca3a460988f662cb12c226a4c4b096d43da11234fc2544c49f9a52a6574328ba1143c8810fa334288b717516e144d289f2343a94f10a2aa9aa2216216250ca395319a9893f0b148c418a1102194428da15548d891315243222dca9aaa5d42aa919628e88e98a19a1d462947276524b48c18ca56c428a121e6b448d352ea59d6508d13a2aaba88f26245c4f8691221f44287518a334ad967142448a18a197e53c9f99111a6d4ae9a52925444c52331225a51cab96733a2444f95d2a2b291d16e1d420cc526a2464c50f0a32ecbd)
(k 8 32 0xd517655c2ac4d45586910660cba8570de2224b92a2a6519490ba9562c481055a826689a8972fc17261a4624e59cbaac21674fd452ca1628e84ba522924749493f246ab84d4c319a2b45f8b10971ed1712907b2fc30d231123b8919926585189522c525470989750de594d0893a6a174a39564744094911623c102659422ec3e96717217e2623994322e2ec28a9196d1721d49386b11e1cc9f10251c10d3f13128c458972c4468991923546198e19245cc51272465e8b7))))))
(br 145
(k 6 19 0x96868aba4d4d1821cd150c4081a2bbae25748b08727c3349a99626a5b89714726a63898aa62625685f98a262c8844531554ab93f)
(br 148
(k 5 17 0x18e17a49a6217a9394f30650ca996520a17a9a9ae2946784f9454fc40917)
(br 136
(k 7 29 0xd1254a5a625f89711a24e35cac98317e30c9795143c28a5f44c8c34bc5bd3528e584a7a820938a0a5e234ab35cb08a32ae4ec5c8d131c64856c4c4d716e1dc9396d2c233c3a8d528a5546396532260cac95725e25d714b419e689831464ec9794114a325670a0a623449f0a7a1e25a9d96d306194488c92a2504a28a51866584794119662898aa62629f91d)
(k 8 36 0x5351727e26a30d5b1465548e89f19623aa187d0af22428a5f98a2f4688ab2a606397e50d0f27e09b4fccb1436143b94b12a3445e88922e9688ea9e5845686d8a112a354c18bf1865cc8e95322e4d44d8c506512a5e8d149c12a939ae33c5c89392f15a27c5184597a544a587505d50cb09530bd26a0a198e4d4b195620cd397311e1632ac5da4e879552ce22c09d43c50a5e6184ea9618eb58aaa8e2de6889f14b322a98a996e26a22cb904a956b094535c43d4f020d3543cc289398a18a2acc313e21ea79452aa24e968a32a62857d09909526a2b4ae84b2f4b094f25c21e5894332c52cb0a7e1326d8a51aa988988bd22e53c8e8b918a50d3b))))))))
(br 137
(br 109
(br 112
(k 4 9 0x66966554479531964d4438c9)
(br 140
(k 5 21 0x1652825dcc4859a5e1920c32cc5093b0d21743a951254bb90712e33c5b9431264fc9ea2e5f445cc7)
(br 170
(k 5 27 0x1764695b2be264a4a5ac990f2fe5acc494312230ca088527655cc584d52d54c4096128a5f46a959)
(br 172
(k 5 16 0x1660a75a4315411aa26c5984c8d50fa2ec6395311a5a46489543c254a50c72a66784e9a297883)
(br 139
(k 7 29 0x2fc59c2da30c3989d17e25d451923342fc954ac628cb2f657c6797727ea08b0a7a55cb9832d355bc868ad8c53125c4418cb17e2ec3a98e09595e5f859a5e5ccb48b714a6a8a0a8619325ea0a760c94bc2cc274a11125154127633cc290710623c658d12ba5857d)
(br 151
(k 8 27 0x30c5794a15c5d8d50ce0a52844b87926a28a10209b5c440a762766aad24d45d9923344490d29c192b493511a4fcbf15f2fa58c9a9a72b625c3e8c5176544b39692a633452a6209929c224d55dc07d5146514a6783149906919e56c2986b0e21bc398811162fc5d87d4b44a89d186354c708d27629c228cd1aa214284c517e5b81922ec5b8c7294a11363343e80be1fca55c450899292628a9b2a28a46842902192868579aa27a44864a7633c511a20a10993545293d19ea09660289aad09792de59cb294327a5440f2989772ca214489432ce9a84c9664ec2e64b94a204678d118c2641dd5f19a31c469950c95c44a95119e224988d51a22cc750a518e2fc24cb31311d4648811354349d8a08b3aae6a856d3b54c56d5f19e3450f)
(k 8 27 0x528abade0cb4d4c92ba4c45f93f4ac4096128651462c6496b2c253c2856721e4d454cba86919e3353118a2fd4113131c10d5dc5b8b8a7e336c286198e62467a6a5842ceb09892925b45f97518ea08c4aa608f2944a8bf21a598d10fa31238aa09ad3143245f8a128226ac48750fa2cc6293d2625b4c893214a284811630cf514ad9410f25842848121a1044347106794a6d45b93d1662847d18931c28a59d3b13b3245b90d10265c468c754c68aca9682bc5095b2e230d2d16e434ae951282674268b30c50a798a57c8396136a13150465153514408b32942697b2ba544a488d12d4d53b14f20c31430edd96511a65d4120e1dcba9632ba53ca889143c688eb97e22466afa1922569a9072ae434ad94f29216e628892a650cd5)))))))
(br 112
(k 8 33 0x1762461925f8d719610e568bb14f176544ab8d719a4fd5b123136a989a94f15a59a1a2a253cbcafa23c43cd51854dc2c616692a7e2c45d88f1aa4dcb58de16315a9fac227e24a5eada1668294b08f26e5c4a89534ec585410b116649c5f9792c24b4b796523e2469285bccb11e26c6baa63255522201bd8f3425652f5945f93530a4b4224d514a4fc8f8d0a4a1766b89520a176a088f19a5f4b093712f54cb195510632d490cd0872b45d93711e554b09634f424656883059a6a50c3989d54c528bd2e24dcb294924e1426486911a3544d85694624a5893d20a13548d410bd0ea504a49352ca3549ea5a2a249cb7891a82494459052ec2f4648ad2b6504bf21e26a6b91124c5049e9252922ec4890f13d47caf94b2224ec1b448a5e09d11232c2e91127619d7715c2cc8f0a512e4d85bcb32a607a8f92f2829b82ed0d19a22481086966918929412464bc5894e17643897923324cf)
(br 130
(br 104
(br 50
(k 6 26 0x9195e0fe428cf0d219e3342f8b311624c3c89515e5188707b1cc1665791217650c8d1231ae5397a12f224970ce2468787d0ea1662343a8a715e4884998a32c638a1)
(k 8 27 0x25a0b1946102578b114e5e8a10faa2897a6e32c4d87527631c1f45982c47b214c29772c222c488919061743a8a713603d926589672924a8c506f21c1ed690952241ec48cbd234bb0a89624f4489592d657c9294913658431a1e23e06b96624c572469b89b11f2ec4d4a493d4bc35d6512d5c42462b96d29626cab8418f61029f89d8a4a5e4d49e897a6e488518bb2f42cc3e87f08a5c445875125452d21425884d92e26e8785d8509066396e1ae10235c3c8b10812bc428890e61023793d0aa0f6628750fa5985790e0b307b20cbd12625c6293b19a1f4448d728c204a10b12342ecc719626d53028c359232324dc9a92517a45c910912cc8109a93724e21c8b86d244598488f224eb88e619c2cc752de19b0ae4886d1364bcaf039922448cb0419662ec378a32f24984694e1762cc968cb0ae8784696217126c448b10d632c9709231ccf))
(br 103
(k 8 33 0x7b16325a514b5965246214d08ca464c088c93d16e4dc832e227ea088ca2e0ea6a8bb0408ca244bd2cc554a713f4443084649196645c3788224a43cae8752822bc8b8bb13443ccd08c8910de4e8d515e388106398cb43c3687d2aa21e26c2cca50de2dc348712224e88f14e17a408af2321d42cc9792324e2dc2e88724a4644987b08a26caa8750fa23c34976354292a099a448b38af10e2dc5199914e5544d97d19a9a83e98e0912ccb112e0ee6488d)
(br 89
(br 107
(k 7 25 0x27a4e84ea3256c429432de47c318a08815dc49827450a8a978978ca4d49284e8ea1c401b2b650ca596b1446586f2b25049a89a8ea2f49d30c2145449d264494c70bd117274638892545049e9852221c43b8811322255306b0f622c7d1190570bd4bd4914145c3293522230aa98c712a1265d8711962853709b97a54ccd)
(br 135
(k 7 24 0x25c11e4996f2b65dc30c9786b1bc65862a7653cc717a1cc5548132e0de5dd3712f29c29c7b23e27a24ca0a4e24a30c9796e2969184d8930bf25e618bd09329c3d8508ee14a9397d0734dc5ba6a051194a08b10c326cac8731022645e8771124dca7ace155504d5)
(k 8 28 0x49c5111716e48cb885ba5e2326198d1595844c94124e4ec9125a4d414a628c326a1bc49899254244a9a4a0e631c244c514a9e830c911d450449491246bf849d532465c463935444504d5091132388bb8c30d548c5147526a2e29384aa822864f49d9494645852519aaa825e8c92316e22cbd132134578711121f4338c72aa4ec4d84a8ea5fc2f5251253346590209d1d45546198e4bc45cbf196508489190f21f4bf92f22e58c4986f09522e5f93d0e2264d09621232544c85e83ea2e554b89192463784104b51714215c3b98d08249cb8955282b093d25e1447b12324c146cd9711495844d96d27a4dcb29412aa46491a8a1374f44dcc54441ec8f0918890e63287d1232f42646f18a17a889aa1060fe23c8ca2e488a493d2aa314b392523e4bc4bc772221048c8831366382851725e48caa9274d42325089527a4d4429851321344889b2c44d41dc328af1351cd172fcbb)))
(br 68
(k 6 19 0x2a61414dcb09765143153d12e1ae5189d06532c545250c5284478204a52542f4bf13f29c2322ecbf3544d955)
(br 139
(k 8 27 0x2f9222f20f6628952fc4787d102518628912dc58c20cbf2642468cac20932dc6d04dc8b314af16318a4d4a494216e3384a8991d407728cc30a15841424e8c518e4dcbf08b2bc3e83596e4643996b35c2465bc509373143187d0ee2b65f87f2a623c3986b8f619c1dc751022466386d5dc255690c91233144696929230c5e8d711e2045b9762c2314cb0bf8cb27e52cab8bd0da1c4b8a46324ad9412c4514628518519a930cb58b735c588cb1769e82848b1192f46588111a2dc588670ea5244a92e17612a176628a132c22c5f17123c22c830ea2f4b184a92213d4449a941292584398b116e20463ae61dca5)
(k 8 23 0x4bc35c8c8ca282282b28b79372a6a888cace0614bc928652765049ba924b4ae9110d7264c50af09130c4b92a2f613aadac613f5448c95d1514dc9d8d528a4b44096148c56c3154943c5882449325e4b4a08b706530ca510f1ae538628a094a2dca28772c248cbb05e89197e186658619232944dca7254be94516e9a849832976126508879963542ecb72aa29c0b1574cb15d4dc9aa461554d4a093d1832ec518590de354a497e2464189799202f6919261bcbb99226cbf16e4ed3f0930978da9f941292264629a111a254b499330a20cbb8cb1766b822cbd30cc7))))))
(br 136
(br 100
(k 7 29 0x7b14a1175449793f3322a2b893d24e1794f44bca50ea5f4b88614bd5444287b16454d2317927e2f252ade0a51222648f8bd2b64593b24662cb79812faec896ad2382a089689f8a70e66553d1042f5a92ca2da6a82c8d497a4f4a096914ea2829448cbd51422897a7a27a3694f13649cb4965644c508b28a3b8a9aaa18a28c710a55849a8c7)
(br 103
(k 5 19 0x4b4988c32cc5d95f0f64197212e6896d26a5546388f2824f44d8cb)
(br 95
(k 8 21 0x2dc2555f09b2cca28bb1351768b8a29551452cd7111f1742465d89d2342e25b9260b92ec870bb2aa5f45187b13620cb78892ba22cb88c52643283d848a5e47cbb94122e4dc2f2959612ccb78871265e8a28bd23c4c45998e1664bc6397114526a4fc4e88d2da2c4a0a2e12229cb70a3172318a0b1a176bf89890e10e4d85d9260954ad5535424c2cd2f16e5bcaa92b1462e46388f10e2ecd713f13f1aa958c1a4e5dc978870c524416691a8a1228f895a2e2aa9e85e93f25e25ac191f11f45cb9059a5633823462a7e47cb59272ae4ac5b96f2c22f4d712b25a504b49552de1669891f23cc3)
(br 101
(k 2 2 0x48c4b52b)
(br 107
(k 5 14 0x16b13f1664c52d0f64f4aa8bb10e45c418a713f2dc2ccb9)
(br 160
(k 4 9 0x554c50d68ad97a628989625845392e2625d88d)
(br 106
(k 6 23 0x25a629664c4b285eabe5b4b0898aba59c4c53720c48cc325e21c8b93b2e223c9a89b0f22c218317a235612aa21c9d96711e5bc9a97109526c14a469765dc62a5a244ae9851534c4b9)
(br 88
(k 6 17 0x8d48caa8c717a4fc519722ccb687926226c5385e88d0b29725545996d4b52b02ccb925e958912629b85992314a1e4b295128a23cb18911761f475)
(k 8 31 0x1061f48ba462644782e42e4448730b70e6a992e1992fa514972743d96623c2e4c731430c850f24d41949505ca462e89b0d20c525c7504aaaa4b44c9022464384789b0ada5a4595f27a2bc4a91a0c748c298770fa2243991710223c9a8a3136498b299a0512762649889348c8b88f18e564a894526a57c9e88d2944c44697612d4ac669a211a166a294e18617217152d2b24e5dc9793f29e58418ac2aa2694ac82625293f2e52d48c3a88f091a5a5146295125452c6291212e538969a2234498988c72ecb68bca6a5e84bd512c25645391f2be5ac4a8d12de45ca593f2d251434931153256344a295548c2952d13b5dc28c8d4dc2e41062ccb28a712a4b4328d12d6a294f2b60bd1534c5792b65bcb28bb27ea58988bd4dc2a662aa218eaa84b48318a204aa9992b6264b78d118e55c9b9314ad231364bd63)))))))))
(br 77
(k 8 38 0x12d0172688590da9a865056899126878e259421e5c902494349310ea244194b31aa678c50de1225f93f23211a43cb14bc4d4b29952760b24092d2c252c3a88d4ac18e4645d8870ea41c679aa2044a92d1624ecb093721e5545695127a20c4ba8207d2ea2e44c97924a29c628954bc5888b0ce1d49f8832565286293532408512216c9299b25a234a28d54bc9d897b1a678cd116254638af2fe5c4328a517630c958c902d69aa1e678670962dc3193f15a4acb90de554a58cb18a41c98883282a98a1)
(br 139
(br 100
(k 8 30 0x5792f122544bb88f95b1322344188f1225445192e2f425e2a25e9464ac274cb3145b8b108c98a2c4c31760969424596111a2dc4e8bd162218918a29692b29f8a22e210d2846288f95a56c245850912f4588c4a32a2839850a1a2f4ada5a0c5544618b12d2564512fc2c232d2d1b41dc5e8b12326789684898a52848961354545070bb0ce41c2695119e32c9b88c9aa2954106d1590ae23c628596144e84ba1a70428aacac22b2c097512b18aca85d462937665410cb33c32d074f45c43a8d517a55ca98b713a5449e93b0fa22c589070a124c8c8c314a504c704bca14dc638658bf1424f49fa1a9a82bca094b17a284ca87510656c15a2849313218cc50c530c5b8c713d4d53f04dc97a7e1dc8f95b2d62f93521a519ae20e119274389962c45095b1aa4d481)
(br 106
(k 8 40 0x141020cb358c3e97910e2bcd497111e1c4bf84b47913a28aa08b70890ca5a4c8971176b284e91e5e438a56176838cd4644c8a505255b3565dc4387f30657c678bf2de1c4578672fa55c9392f2764dc9f87d286256478bb4644fd233225740a3204b8ac219cc897d0a2a298126a294b913f17e8685f9191192ecc50950b32462749d94319e4fca0a3219c3a907132434504c5302294c30811860e28c9412342549196217258cb88515232ec4e8cf20e4d4408a50b92542fc7921a2c491)
(br 103
(k 7 27 0x1221350bd4b4d11235c42f5650bd4ec2f54b0ee41c4491a1f43d8cd13a106a093d1452fe6346385ea8215a4e97930a1646687d2ea8c8468689765882cca493d20c9908d04891a5689d0f23344c9190fa498244ad23c25a46972172528689350e62c49e9190f652cb28cd15e5043e8a508e1a29b8890ee23c5c92e0b313a4b4b930c464cb)
(br 97
(k 8 33 0x3ca6a052d0d4b4a895d2ce5e4a0a6a5ec3c99130a0aa2e4a4aca282575610d22b64348d15b5b49e91905b8d64f4598752c44b4a0a0e2e24648f09692e48c48d4b11e2c4bd88b32e28c5051932c504c54ac286a08ada6a3346297e10a244b88a512a1d45885090d17e6293213a5057d0234a52ca2924d4a10a15f44388f12231451972264515412ec48c5d88d2824b559031541464584bd9772de5cc4a97f2ea234b39792864fc8f92f544b6895a5a119595491656243150d151162505351265f4ac97a21a4d4a88599221b4388bb14927a3144794221a5b8628a141c2f4b91351d42cc83a320952ea24ca89191721b4b789923e5092f204d7)
(br 101
(k 1 0 0x0)
(br 80
(k 6 28 0x1ed2b1260a2aca4dc8696125a4f4a495715a3589927e52cbe84b2a617e3d8932cca08a09221266b86b8860589a2919763145291f)
(br 91
(k 7 24 0x13b1514ac2f52d028d6526e4ec578970d24bc4acc51225e8ad2e215a58a322ca4d46b9372b2504448a35a459449a7a16624c991410d721a9f8b92344b51f1592ec0974d56526e56425c9132e1664c97912d54c1ac6916124c1f4b11192b42f45849747c3448691a0913142f44693b23e314569a25d831519505230b316508d1ec458730fa0fa588c51064983d845966958132a587335c430a59668f8b92fc2e4a5)
(br 93
(k 6 17 0x2349b94329621d0d18a604a088f2da5246b810457906166488d70d741c968ad2764bd190af12a52c519672765449b94909592712a41a322b4d10d12c4314a5)
(k 8 32 0x232334a892f25a5ac3144890d48c8f96728c368751122c45281ac9729658c3452d0fe15c5f9190d12c45289d8a9ab6234479265bcad0510ad41c528a592e2965fb3612e48c4656517e5c84585f8612b44e9191021aca99ae09759415cb925e23425cad26e2fcc4891a8217e48d0706f2952b058d230c5464c589aace1464684b112ad85e52b21a5f8518ea22c479830bf0bf56cd71195bc2fd1f1ec5442fd4126e15c4992d1622046b98e0274b084e9029587531a4ec15caf11e0ae4ba3263cbe95313229449aca2c49f91f2864bc515372b22465857f0be9370de1cc8315a5d4a989592e334bf8a55041624b94b2c64bca09494d41a225d610a2644478b112a524be858ab207b20d63132504498a54b41e41e48535c54415c9104d4d44a8ad14515b5854109d3445144ea3212f15d370cd1ae4343156524e34435c7b24c2b4b12fcb3)))))))))
(br 145
(br 106
(k 8 34 0x4b4b94ac20cc512612a8690f26a17e638ad8a2a6e43cab95513a2546384192641c126ad92b18e15e5d9791462b6cd87d16f18cbf13516ea985e8bb47c9da622c23c84352d26a4680651dd352a65e46393b2b66548fa6241cc49650ea56446b022c212d2e48318e5648104a8bd4c45c92b27e5885555b2c262ca19910aba625555d0f2234a993f50425a869921722ecb289d2fa50c638c505ea56a098126224d19041c9914a2744a94532a29ccc97723e22c2ec4e8952f49392f28656c20d0d2ae16126aa597923e4bcaaa1e013241adea2b2a2dcbc86514e6b4d09534ad31312594ac82648318a5f4c495926a4352d0f228ac18b195d27e4acd3851075514678990836148105fa625893b087ab621ea988126a4fd410a28a2aca958b2a824c4638bb464b3)
(br 100
(k 8 34 0x18a9297a4dc5390d0c898a32c32856d0d22c6793b14e06b0d25fc2b95726e1945398a1dc2ec7d0c532cb08418c65541f5255144344d3124883144988d0ee1f4538cb514868b24b4a0851428d652f465a320c19262de5e8b7184ad09d2a2505350958cb3025945d8914348c84398a3886596209922c6286726e1644b95b08732c4187515e28c5d92b16e5448c94128422cbb8b727661cab92730c1261265085f95b0a221cc30bf244c8838ac28693b17a2c44353708b5044ad191b41a41650f6b08652bc618a126a60438853434a091920422c678a72a2204a08bd16e2c43e8c312b4649295314a4ec5d98e2a631d07)
(br 93
(k 7 27 0xd617a244988c30349793448f95554c830ee204244978930ae5984195e15aa08868fa1465884897216616613c83294cf0ae91a2f5070bd2828c83085e9a22cc579410ad2942f4a09121a2295070892e431c7d141464458ca21a62883a5611a4a89594232c538bf)
(br 97
(k 8 23 0x2cca08a0a7e2e42c4274588a8a32564a08bf2f44c8710ca28a8688d1962849114a1661662e28684696248858a5e1d4554cb17349420ca14d40ea5998e04b5452f43888d23243571102554352b79622f2c484ba762baaf8b8b1a28430ad59bf2de41c8695f5445049d90728a61d5b0ad8ea514bc92f2322b6af8c50a52821c43a8c55c44c8419072b61ac468c72f425c5b95f2fc4bd0d59415b2e4aa84b8ceaf8bf4d52b0aa8c7564988489628f8555350bd15f4ad4b13516661c5b9432aea889db1247c2cc388b15944344c8652842e45e8a610d4c4c509590d2e55d13b1166385895119e5c48f94354c4ed070598bf2f45b8c70b914c4c89898a57c5895725e4b483afa58441c13a4597eac825d3517e294cb1515050f)
(k 7 32 0x11a5e84d43596f14e869852325849291f0ee5149d93727e274434c713241c528b896215b4357f0d152ca095a2241263593f18eb18a9a1e15aaa82826393556c5bd3b0c73449f848aca20420d250b146424ea9ac20b6595450b293120d6321a4dc4d415d451224dc6b10f4bcb308513a5c88c8a99a2434cb)))))
(k 8 43 0x2c48526a66c9b9660959621f4869652b24fcbf15e4644090711204aa9217e98a5e24c43cbb28a21eac8750f61869694b10f5dcb311e21aaa82552f57cb08578b126a2543d88920e48830c952e44bd5308c8f26789a94e6a89595f20c2e4a98d50f6528165524988bd10250c969712e64644a88b18a3450f1764ad2f4ec03321e10c2885d2a24f44086f1862952f2ec2596b25623c9d85f0da1ecaa94b23220c4e89511629c4c8bf0d124c4d53f16235c8391a25a43c9702ed2f2ca5644c8afab62343c88719e6a92d1194eca98a50ea47c4b84dcd12b42354b0bf5546b85c9065449e9460950a4ab6ae9670d62b62fd2b0ada568c9350bf4fc2eca726e18a968a54bc9d95320e0c71aa4c50f2a65149b8bb11e679611354f42fc8d2aa35c418975044348c8b12a2584aa93d24a54c4188111e2f46b8ad324658a1))))))))
(br 131
(br 112
(k 8 34 0x51cad89351422d7724e4949486d48c659652824dc4e89f2a617e9f93b13b0fa1d42b9ad14266c3186d0f65dc4388d2ea594a9947296504a691f17e48cc909589527ca509f2c44085892327a20c4792726e5042a648cb688330eb186f12694865a1a28a9596627e3245f8810f6534579ae0ae11a918aea8a1ec66d2b27e2c4a985196652cb28a5a760ad51cd709295a2343c96114e274b28891ae4f8a192b3125c4d499127e5742b88f13a49c4f87925448c4aa9a28aa097a1472825f9aa24a27a60c6587521e254ad91f28e2b4be8d526e544a6a7666847ccd10d4a44399e1254ec354cd2be5ac488d721e33ca390d10e2fd49)
(br 109
(k 8 36 0x9698a6b4688952ba5c4a89414eca194928a3545991918e20c2ccbf0638c325c4f8a30e21d4a896b2c64ec3e95d102234599551aa54c0a330c5f8692a24e84eb0a2046388d19e64862a4a2ec688cd0b32142351911217e48a3a2829e8599321411875144b96f3121bc504832e652c5f8b32928b89d2fa54c929422561aa18aa997d2cc5d9552328784089911a524a193f282ac8aa8a518e224488cd132284428952b65f4879612a64f48b8d55344b531)
(br 145
(br 97
(br 186
(k 8 25 0xe22624a84aa4a324468a12aa08b514a095554cbd82e55d56c3146b176282658458c52a2294638a285f91643ca897217e928cb0bd3346a82557118aca812a9897232c5f95310258892b122a24956511a262314494b111a6244a9421966484a8cb2c254c509255542e51d1610da8cb5856f0d54c4a98bb28ea0a560a34ac3255318e4c46a84ac6d2c4acaf211a2cc5f98508d17128ac2a52334ac979162535170c71662c435481172474aa9252628c82e2a297a2e25c95324a51cc095523254428eca97d2a29894d1914a44685f94214627cc91313343549690232d0d)
(k 8 24 0x514a18d5322184ac8952fc25449c911432565549288d5145ac712b68685794714a5449587712b2cc4ac9513e8b8494b32b6a9881092a8a508bb0b332c1422fd452c45845ac6592b1065f92916154c2c858951252598811535c45da8217e17a6a95d464171644b124e5f4928d52523143550d2c2574a989f2e40a167d432826b4588bb13e4b4a99612aaa684349497e2d66a8a10b12e45292518a5dc3a894a1e5f45754108f97e284be94128c5c55519612aa98bb13e9882cc8b8c52bac89611aa2e53b0acafe234589552b62f451d252762548e858a3224a4088ca2e232a684952932ccd09501d4b1644389662048e95d2b24946788d0f624c648bb12520c2e51723219a8695b13e28cc7))
(br 101
(k 6 22 0x5195e2ec1f4a50bb2140e24f95a29a36992262434b30750fa1e4529021413245689d1ac434a095328a4c4870a32842bc8b1a21923448789710e8e83c97225a45c598d1232588aa97e3344a8c7)
(br 93
(k 8 29 0x6385e8474d117d52ca0965234cf0a32244087b0ad4ac33c5d1161064985695e2824a8579661312b49914529c29c9f1723145f82cc958af19f2b24b4a093245cbf0611d41cc810bf07d3154b0a218a4885997a16c14e24c9523457c4a88d1665c8cf10d12a4f9aa05988d2f49489915e5643899e03ea8a41a3a254878c51722fc4f8a75c44b49389f2824dcc29431664acaa88b92a2f49493124a204b113124a08d354952945081ccc50b09713144088d106868af14211a5f8968bf10a2bc5292b1f409f555432828c811a96a1a2fc388992764dc50d9110a294c0951282ac8314a094621ca5862ab653441a2e2c4c9)
(br 81
(k 8 33 0x1dcac89124e50c9d875256504122a295a4dc4ac973065e8989195d4448a094e55427d2512a0b290629cbd2625d4aa8890fa2554d028a329a25e8a2a4a24c2cc9714327c959554741062b4bd2821ec9d94526225d290cf0bd2525698e2aa17a6896219e17a598ad3342548693215b25cc50a098a4c4a51420ee2341c51c57128252cad082274584bd11914431d250a72560a7434398851ac32883244554b108ba5652ca105eaca284ac8c7204c914d35a67c289912e22ca5f4a98a5a3a688a29625d4474cd24a4a4989721650f623a5c9712862b44ac56a823244c9312f456c930b297a2649494d26250c9b9894345ed27048a1a2243e8cd12a31c38951132284aa91a14b0c22b49890d2f4514a58ad1924344a9174ac630e615cbf)
(k 8 27 0x504458574a9a1e5649693724a6794515d4642c49717126254ccd041a969583344f8491625e89721e3585e88b43433425d4b14a23258a2e09120c879252624a4a28f61414ac989712f649c5897e2564a82c4b929a5f4b095904a93e6694b2aa5046389319e256378988952fc20c8b058a568b8a0b1a17e3340d82b14e1fcac89313a1aca083592a0464585c94a26258ac62fa5548b88124e1e4968a29314aca087f31a68c458b11ec29c3d8bd14a2c6378932b227cc5066a5624c585174ec09f3344aa6218a94886a9a54c12a95a8219e53a1e0972c51d0419550e22e4c68af24e86a326a8a1)))))
(br 103
(k 5 19 0x688cb29252c2ec30c65a3a51caaa324f49293111d0f29b88ea8257431d2921a27aa98a713b324418d5)
(br 139
(br 97
(k 8 30 0x16127a3244096912651c9f95d2b2234a68912a24742e462ada4a46b862aa60b328e25a4ba7a21cac8254a10c5134ac95f10eb0840a522c48e88d5044745b0b920c25c2c46489523a51438862a5a20c5ca564fcb699614a4f57912b0a123a15b31541325430a528e4b4b293b30a514be97129a5645e8d523aa485045c96129a2569e9290b664d4727e32451d632f65f4ac85ea3a2cc6597e0811924a4b9a56474a69592fa54c9d8d398a8f82fd431474b49e95929a5ccbe9492a24fd0d02e5831834b45d85b4ec2c4b309624c59d910b15d46b8cb13b3244eccd28257c418bf0934f519)
(k 7 27 0x914344e8b125221a5799621ab189ea762764785d8e6176408c712b2f452c52906648d1172594a28951162d64ecb312b10e1f44c8af1121c4318731422e4b28a5106468b89452b6574b191d1224a4af94118a544a388ca76324438cd2a66a82b428cc92eca593d252284ac87912ea18969412a24a4a693d1624dc4686a8ba28c9f95b28e52cbe95910e24cbf))
(k 8 39 0xc5094943314a34ac638871024c4448d71722b45997643c8c8a12b226c458971061bc499490f23349f8b12a62d62ec439aa2fc4ac21e256459410be2943b89f12b4b4c5474a494d10f4ec4188d1411625c4aea322326382e858a7627c4754724a5743542c52d2769588c96614a8797223aa981c52b11a294b58bb2ea564a086d10226c3c8cd18e3545888317e648504d556c27d3d15f4c4294a130c1762843692d09622c4996b0de2744088311a26c598b930c5e9590ba5f46693710a1e42ecbf21e8689512b3440d1234bb52c2cc1c49497102453d26e55c878b10fa21a3da525bc96a561b4a099256c4a8c71a22fccb))))))
(br 135
(br 109
(br 112
(k 2 3 0x2564bcbf)
(br 139
(k 8 29 0x18302c94a2243a8c918b19442ade2345089a92a334a38bb19e24c2cd0d095a6a5f859afa5ac4ec47ab60c31322944bd5b2be4ecab8872ee535412e6244468c928e1669a9aa196638d10528c35043486f0ee5dc438930ea324a39733141969585f8cb11e20c2fab6344bd95f28e5ac439b32ac1669785f8ab2de2844c90d2ae186a49854ac4d57717d314638cf1922ea2249a8a118e564678ada5e24cbe94a2b6a68d128eb182852b12b2cd190c50aba562446298521a4f4508bf2b24d41ac990ea10cb32d6464a68d128e33cb7)
(k 8 36 0x1ac9a83394a0e6ad8cf1122542f88729a2a65586312652cb381534b450aca1aa9aa5660c132c3a825dc2f96716710c30d972b25344995b0d535e0fc2789f08e16c59c6f36e61c2585f2ee4ec4d9571422b6cb89594127656c6692e1569e8934bc4ec4ca960ab4bd2513b33cb305b98a0a533c4d4d50ba1a42b88113e334449251e43289509598a56cbf95527a194b08cd12aa08a10a093d19e534c39772ce9798e23426cc910e3b82ccc320c1564ed2b29a4789a9610ee31c4ec5990d1569599618a20c478bb96621c9d97618a31d470a098a2769598329620cb1a9e1664acd106a966524868978b704da56c997d30a5dc46a6a584478c717651c5092d0ada5e558c910d16f56d4d30653c928872fc166534508bb136978872c251c2ccab0f633c4489111a32ca789596e49519)))
(br 101
(br 112
(k 3 5 0x92a962fc66895)
(br 130
(k 6 22 0x28431c3da924b450d712521629e96513b5dc379412be29e50d351351564989193e59c25cc3059a7631d3713535c4d46899e2828b8c9)
(br 103
(k 5 15 0x2143ca6a12313a68868956588c91974a4a694114a26a9e91916545ca490d)
(k 8 27 0xea688a115a1143288518aae9352ca504948d726e4645292516f50c175505110c75546685caae53ca18abac21865052901ec5712327cc791f1162deb08b130c5d87716f29c6ba960c31a253d11252c186385895635d3d1231865f853ab61512cd374ac2de9a8bf0c53350d18326a49cb187529e534bb8c71a24dcadace5242929a97f2ce4b4a08a52ae5acad93b2860e616f5fcba9a721a5840811e54b26a948478b32c46151117e59c5955730c2cd5b0b364c44830d6f3062c22f8bf25a56d2318350c25248cc35052b1794dc5da2e17d4d48b93714b4651d0b122245cb094123a4a445d1927631ca795b26e2ac5292605887118a35c50a524343d9770d656cac89352c5954312921a1043893722e24656a6a2e23682750d534968958c55049d8a6a3213b21a4994315658c1c4869869e845c9d3165d49b88f13630c4b87d10a2acbf0bf24a8e8314a5444c9))))
(br 97
(br 103
(k 1 1 0x149)
(br 107
(k 6 24 0x979431724a4a593d05056f4ac5a5532fa5944192911a274bf8a12964953519252450d1f23a5348c90d0408992b24d48288329a59821942314868ab0ae5ecc98bb1268b977)
(br 98
(k 7 35 0x21a4ac25c4c8d52d65f486895a4a0aea1a9661cbb8bb0bd51c93a462562555f08fa524388f9852e6434439431aaa99551434b4c184592928e1929292d0ca294a9a5e4ec4d8cd1432762fd051294f44943892317e8e8a98b71721748e93117a55c43947444a082963596e55c48d432aa4b48e95310e4448294128e4f49d89b27c5c4a089517aa488292921ab389d8d5464246869472924f45cd3b10d50d17)
(br 82
(k 1 0 0x0)
(k 8 41 0x4740b496659c478d624e4a95519a4b464a565344382cd174650d11951ca08a394b4ec23e5ca92173059a462e23aa5659c479474343491109d4a44c8b12821e4a495527647d310a5a46928135234b91aa444a09494acb58bb24a51c8f8932762c88692312620c469892fa5dc9689d2aa26aa596b2ca1e46696724a47caf92910e55ca494727623c59426a86a564a49693b28e8b8c923a504889051763285450d2624a4a38c92824446696720a4ed610b94f428607b13e4c54b4acc28970b320c8c85d2c25d420c8d28e8688f0f221c2cd3d129334435671624ec8f941192414a111926c5ac5eca58b323e28eae886a5691848d4b55c5352f27a25e12e346a397f0ae1ad2310e4f4928b119218cc389b2ae4ad4312b59ca091d11d46482850c9e848c7f30625d2b2ce8695712351c4ad7b28204ab465fc6a8b91625054312e4a54d2ee21a3da2e2864749a905524bf0a19352cc49c8ba5626cc293d10e32553)))))
(br 93
(k 8 29 0xa189f2aa7093d12a5cc6a8b9a6226241829d114ec4c54113161454c418f64a427cb30b321a9a8434b315a224508c50962dc43a2e474648438a193d2ac5ba0a059aa68faee1424ec59a9a0994345691717a1743593120a4f4a59192e62a6688b333c1568287d18e4d45989517e504a788d05fa4a5888293e26447cc911f4ac8b8538bf22e56c558d123e2f4418b312a86892953554888b90c0a8631cce9852f2554598bd2a617a264a1a6a47496827d4f16e959912224bc9d905162504d50bd23e5682cc5395d2565541f4c718a1bc5b9aa17e288750d227c438b1085344344bd2822b4509254c447c8699e91827c588c554c9190518e2cc538ab12b52421d3b0874f46a88112a4dc988b922e5282851726a534385730d62fc9491d20a20c5988735c2461665fa1a414589191ae4f493)
(br 145
(k 8 31 0x11f0bd4c4a99351170a595128e9894322e274aa86a92b244bf11756c27c4a89913a358a895a25e3885fa3e21c51ccd2e229a50cc892d2b61c43aac215a678811353450d14b28e26252cd122e54ca8a225044ed1d0a195325668a4a05ea864949389297eae92f2525349a95322e8281629290d256334d114a504988b9284286286262bea9a17a6685e8f217a328b4a522450d2e2286a9897aca04ca526aa56284aa88699e21a96835498895a9e5645f8b7a865c4688914345095510d33d35098a1a2544c9712aa24c4898a286588a689897e53c4347b2ee2c468a3e29450d051431054d5251250c750d1d1771a24746690514a594ac91729a254a992d4444d49889f12a3544c862a3a5d450d052b29d9412cc47c244494a10e25c48b97e4d49d9412a6204c9)
(br 149
(k 8 34 0x58a62505112a64344c4d50c62fc2c45fa6a24ec18ad92e22ea18ad1312823548695524a0d14bd6527a4484b85ca222b4435171425b835c52cd117e2c4ae94304364d352764649693d12a314a989689d2e21f4ab93d33a644a78892da5844f55530a254628992a2888a714b47c4455b05f8b12f44c8d729e50c21a8ba6a0fe9787113d56c5393b24ab28b28c526a31cb08752a6554a893d13256c5393b13e2c54104353726a8b9612ca114588c528253c4f925276948a597930a1f44496d326644b289d1323144354312f4a4969532b626a9b94f276574b091f162504aa9113545c4ae8aa91f444355352522446ba62598978cd38454c4ec2744a9565c4d11ae20c7094326c2549295123e26c5b8b92224f4ad93122e528868a50d725cc9)
(k 7 33 0x9d8568b4a6a51c49997102164b387713e20ca794914e4ecb98711321264e92e3544d8cf09a897a52869921ae27d4d2c25542d6868a395a5f8334ad1f44342ad2f30a47c9285e99a59c4c95313e20c4d9112c2554678ad22425ea69631264a48f92d1125049d8832844bca098510e54c9493529e26c3c87d142354679612942f4b1)))))))
(br 139
(br 109
(br 149
(k 8 32 0x13529429447a820ab2966a8b71462443e88119a2943a9852cc354529120b3254559892da574b28b71222fc658c9464468a389a97e2347b075344504528cd19d15e64c3687d0ea25c4e8cb19a314638cc94a5ccba95725e26ac485997e14131cc913569cb5ab662c5158521a508398629412955f0558d52cc225194742dc23cb394a354a486b0c950c5148d0a52765995d21a4f4c487d0b3254b285999a1ec0a28a22ec0e8610f259431d8b1876f49d94a1742accd14521464863aba1b44a9952de4f45156d5044e98917e4343a9420b32766aa3234569)
(k 8 31 0x27a558a585994b2ce2dc5d93f2f2474a29aa51cb58c721a5f87d19614515ead9632de3545d8b714a28c2845296631cb585f8cb2ac6784393d4fc32d7f09729a5e48694951c32d434d44bc52cbf22428614aa58731569a893146286b19910bf5f42f87b17633c2fcb30bf5fc4f53f3162248f0b30b32fc5096f17626a6199f27e58cc5b0a03344797f13a51465966a08bb1925593512f28446a762b662829a6a9662442aca105f98a8ea3217e2dc2ccab0e627a6496b28e67cc584d57350c448c52324196108d0fa1cc6688118a2dc59823d1d26a9d8af27a6883242954b32c3d8bb12a27e30cbf0e64bcb08d111258c8c8b718aaf8066a82559661d48e95f0ca25c9e8770fa50ca29670ab284468c94bcc29612325fc478cb10634569))
(br 149
(br 145
(br 134
(k 8 31 0x14b12914268d432fe264ad95705caa22342899535a224bd0afa86c8864d512de4897916526aba9891750836442cd8111233450b062868c82e54b2be5d5711752ae5b83c8b72fea981725196f13a57c44aa22548c88d1429b85b8c3574644bf8955842a25c97f26e624b88953145c52d0830835454703597a54cb882f54b2e4629895140be5e95a0a110252c488c328c558d526a334c9046989514a185783f9862aca3aca2a2628c19ab2ba5fca39aa2525085452928a6053712a17a2dc48a6a1aa2ac1ec912ec284b89354b4bf0518c5a963669a94328e54c5d8cd26e26a4f97a67c629892e26885c89f15e142668952de1e49b8bf3062eccb)
(br 140
(k 8 29 0x16f28632ab09a72b64eca0937544508590da25417251cad97f2deca85f8815843e89d051282b28750a08810fa595611845048d0bf1c4314911415d4504c9141285450409432f256c509990da674a0aca5886495a2de30ccb03154114162c568bb2de5e48f8b32f43a8cb0a31962b4b12ea18a514c95742542c2162c28bf28230c3484a90a274469c13545b99915a2445095d1962ba1642b59134264a8a1b42e48131a102ba9656242dc64ae22ea32ccd05ba8a674c48af106694ca86518a67c658cd12a634d1)
(k 7 27 0x5091f18e51ca88812521862c26586d3462ac9698b102a58b911a264544d50c92f43145d1752a2575110cb1aa4a8b0b221ac1924a51f31a172969372fc58565058d452a22bc9d85f1766b4ca93733a5e99f196624b88953445c45146a972284648a52ea4a4619620b297a28ac19a2284ae94314a3246a9750e69a8619752e22a25c4a286b13209498660c9d9964dc369922fcc516e5e4969651122f45c4b912a354545111624d5851932dea08cd)))
(br 180
(br 89
(k 8 29 0x650bd292a08689652f21e5351495c41948308a17a4b8b68ea4f41565ea1a17ab58b59411423453712d354302544b09532d68686194255ca18972da4f4a28b0a82948b69412f28e8a59620b9286286b5aca306ad91d12a12a52d712ce4bcb695703296b1461c4c7972514c089d0651466889517e3345696d2ea285491452e2ae96115b17e968ad94b2e24bcabb1225e9b816e2f88f2ce25437897a3a5c8cd2ea9da3217151494a3e2c25245c98d27a47425858a324b4cb04194252911)
(k 8 31 0xc925c4d49519a1860a130c4a87d1721bc5d996474c596352c295370409565e84b92d31ea4830d3d156254b696202c4d525c5d86d2e4b69752ba5242e432c6a92e51cbaaca0b92046696b0fa8e8c4ac22851902f48686125c509862643796b1622ac5d8c92fc524324cf96d28a4d44287509649c378c713e334558b103a508bb5041471021e49d96710a5e95d12e8c91f1461d44f93725a4f4668a512a584a08a1196264890b391f324508b123a51c9a8952e25245c85e9352e2544334714348c8bb2b42ca5584682854b27a2e4668892ac26a6186d2c25f8690a312c285531474b42ac6f56c9b91911926a3a85cae20d4986644b69712524f43186f1ec9912d5ac2ad1d0ab32c4f8c935c5944d52d2322fca18559464dcd107b29626a58a22081282444688a12ac2e4c309743413a4494621a6a855a6a294b7))
(br 91
(k 7 27 0xb686a85bc6b14228d930b92c45bc5251d28a59cbaa761aa594ba92f1ae5045f87f60c49ca096f20c504418ea5e51914a4d49e86b8d10d1524a996f27a9683f8d1134464618669726289aa1a0d52225046b06b434a98d14dc2fc9e82051d5251f1ab1ae1aa5596130647ca28a526e4d4584bc90d0bd60c569891322849e91d16535c9493723e1aea986ba6a4b452b0a0fe2921fc48a324d527151232629410ab3454b2cca38bb)
(br 173
(br 82
(k 6 22 0x14b0a58b3284504952764443e88915a2e4504648672d6968308812822544514b1a49b89d8de1922b43d962658bd2c64bc6a88d)
(k 8 31 0x1472c2968bf3021472fc588911024ec869aa544508b090d1461b36545ad490b34ecd529606aaca5992f2a212ab89751624ec638a12042f48d1270d52045793b2ec2ed474641a160cba8b2b225444c953142a2b124dc9e82bc7328ea082cc4b8a14352914b3662cc938559622ec369851273549d93d14250535058a5a4a4a894127a888c905994b10625c62a222bc3248132c15a25a5048896b28e4dc349530ce4bc2cc3daea17eaf9563144a4968da1532ac9d0672343b8378fe17e6388f13216657859976324bd146284659ae14217a2ca5254125a408cd16f4bcc89672f26cc544c496719a4bc2a2559292050d1620559ae9a9612523549d9722829e81566b9812f2a59832ce4f4285412ae0cc338cd162a38948d547c0b12e5650b3354659414645046b8b9292252515351665f84f495282888508b132428e5f9191724349e85fa5a0cc5998528a5442fcc9314c3))
(k 8 35 0x1922222c4324408c713a1814f48892d13a31c9389112a628519722b4b38cd11118625496962142254ab0c347c4d5492944449d9766588897e2226b866a1a23a8cb0a0f26888d2821190970d64bc8690265ca98409564dca08bf18a19a5149d93717eb58bcb6621a948c8a3e2de4a827ca88a32e49489ba1a5d4204cd0ab47c568bf0d74b44a84898ac28195a51794b4c08b112a5046ba6a294b30d123e889470b32ec468c92f417214b2924bc2fb421643e87112a2c4ba92d28a408cd17e275192a64ec464c518514a55937028c419912e65c8c713e2ecba8cd162c98a497e17e2c9292ba54c5954326e4356b10d18a2fc9d9864d4489112be17ea094711a324d50bf30a2542e440895322434d51222645281bc2954b372289611e46893d0d09492cd2d2be14a9b8558bf18a295410ba28288820d192eca388d14232c89)))))
(br 145
(br 134
(br 101
(k 6 20 0x15e464969510c314222c9d1a231c3682b97e2b255828c55992a5885166192678648fa2e433c52d2d2e650c8c93726a214a88d112228cad0cf2ec4a8cd)
(br 89
(k 7 21 0x419861f4cd86f09125450897024c8358cbf09128c3389f8f227c545370968c313e5e9831422fc4cafe13e5349a841aa250cd503daea5645194b1262e44c89f1225d8b70b714617c358711422fc5795a06513e419651863545599e1122b4cd)
(k 8 31 0x16328c4dc33c628359a251855aca1925d82f96521c4dca10c952c50c930f610e6185092a26e6a9060d14dcad8af15a1ec43897142234678c31565c4b90629760e212e4887d28c9b862a5a17a4486292a0c31aa254a32324a461102146508bb8d60c21c4448970a22044686b17621c4a8bd19e4594d1191424b4a288d19e30cb905697a254a68811aa30cc0991142324ab0a33451f09102f9225592d13750c2445916e4d4b284dc32956a39810915c42acc3159024461b3e2dc3b8572b263435af6a898115e28ac8855ae23244b82ad472d6518458b760c22d9b20c1dc244c32844dc9a91f0d6688458851a25c4b094317a286b28c324c2f4244ab2b42e415e4ca6e5d84896108350c498d12ee5949a85f1422ed4b0d51862ec464912545845d9191425c4939352523d97e0d547ccd)))
(br 140
(br 160
(k 6 23 0x166a29650c92844f8a295a1941162ec9d98b60cab8c314552cb786d1965c426e5e96f12aae98a2963a8649623342c5751375cc4dc5996e192408cf0af2862cc2bcbb13e4dc648b119a204d5)
(k 8 28 0x344b089104aa0a286a39775445857f1055bc1ed271432cc57583067334ab859a9626e628b48b34ec18a13728c5597a5755112618abb96513b2cc5085d96e30c2ecb2962334a5ac610633a53466a6e5849f1050b12eccb0584b49572ba3345da0aa193b18ab885f8d18b947c2fd7f14335458cb98cd2cc9b98318a64465a7e2b4534574af9a92fe5acb19272ae52c9f93b31656c588c315682865ade51cb89a532a31c584d515a6486689b98a2b4b088d18529a6a8aeafe58c40aea1a2276628bf0bf62cb285f9835e44142f4d51462fea682889534431cb950c2842fc9d0852c45c89135231c6889532c314324cb2de2c45c93e0c54ecb315a2fe56c56d8351c1aa1c45097e166534b115d163584af94734220432d51414684c515a151414c89a20b9354b598911a194344408d22b4bf8610e223e488cb1425357d4dd45))
(k 8 25 0x5ea8a3321ec17a5faee17aac9531aa2343c8baaa225251d7d20ab08628da18a4a8810828ad1724a4a9ac25089db1a028d47314888a52d223482895137285611055142b4890bb6443553b2865ccacaba28a2ee6588d0ab35452d530c52cc1428297618aac88128e968312564c52962dc668bf0c51dcc90f61b4408cd8bf2f413a324c5414678415372ba1e4ab97f2865149d94b1921b44b87135428a4a43c84897e1cd632fe5c46585e95a4b4668cf2cc314444d525415a5f9562b2bcb0a1962f46a85c92a61464a9a17e5882bc58a0a444b88cf0952f44b89d05596252ca999d25a2ed470af2b44682ac588be534889532c61ac3d8b70eec584b8b115a4286589115c3685698a68864496943252354588a52e4b998d2765fc32cc9166614ac83552d0bf15d5844b46d19a2f52915b54414b5157150c2453b0648ca658a194b51c585731512e4c50314c92e25656112a3a8124772ecc3)))
(br 134
(k 7 24 0x584cb27a29a354bf14b25cc318a2bc8c9472a64b45693715f17e2e224460d4b17e4d46185093a6584fa9a2b240850cc312e51831ca3144142659561226a9921693249914b2f40bd1324d4be8930832fc6a98613a968cd1461e44b93d52cbf8ad26e598cf176344448b7)
(br 95
(k 6 28 0x23e50482a864d44a9110f62e4a497312f0973543297d2c250447d3d24e4b4949352e65ec559630cb1b450c8328e1ec5e8d717214b5649a92a618c59663445d889)
(br 177
(k 7 34 0x2ccb48a519e534a394b0ce82971524345110828b30d65d94d19e52c52a8a5e4b68559725ec9f9731ae8f8830ee49c17a09118a599861bc30cab0b350c4745f15b16668a7635c36a321860ab20a5d46886f2fa5ac5ba32314bc9664dcce95d222514ac96d4bc9a929059a762dc9f8d7504af88c96114a648508284bb2cc648230766ecbdaa6166968ad)
(br 86
(k 6 20 0x18a47c3c873324a28589a26588f1721266b8508cf16224c6889f2922644694154c47c08ca8a6899667929286524478b91ae234a312926e4744688f122524398831724b45594a224294b316e2549a8bd)
(br 150
(k 5 14 0xd7414284c92524d45293d32c4ecb1222504474d10598c3464529531ae5d947)
(br 160
(k 5 22 0x639862c44a94526e3549e96f14d2ecad8c919e336584b7a962769f862a5e2dd192a64d494947)
(k 8 26 0x50c368970ab1ae1d46a97d27a4dc6296b20a1bcb31421372f4d10bb33c2cc7712720c5ba3214a26e05597a5a4588a52ec1aa5d96614a9e81ecd12541d871414b897305d98a33c468711722546a86aae21e4244970ce1d5190c517d3b05d35c1563443d93f3065cc2d86f0c51e4528974ed470c51596f4830bb16650ca147c13b1435148cb221b44e9bd2f68f92725227c6b96929a1f467937156648559490bb23a4f49f8ab0ab27a6b8ae8b08c551422c7d1761b45591d324224cf1728f8a4ae62965887708e971414d124e28605593a8e8cf4ec50c8314235c20aa194949c214b8a7e1ae9e95b17630a1564b8cf324614649792b62446396f27e4dcc193d19e2c4286828891a2428b91b4ba84fc474af324c50ab1626684f92a8c86494b3365a4bf8b91a22ac6b9714445c42962c51f11d294b88cf13e1dcc94a43253532c20a4f46889750d5f))))))))))
(br 143
(br 149
(br 112
(k 5 15 0x29297852a7a3248893f2aa20cb59472a614727e4ecb089d1023245d8832a62c55548c9392d)
(br 136
(k 7 24 0x1862aaa382ea949162ea224bd0a3aa2294c192a18a538619892d6598554b73062654f14b54c3153f0aa98a8e88e962918a39360d516e918b12ec0ca354b90951aaaa8510952cc1e51d2d655851c1664a95d52cbf0b9474949534bc4c4aa8aa93148cd10d5186574b79911622ad3b0aa96f30a5f8c725254c5292f4f4344ba82ad55254ad8992764a49e96914a468545233064745294f2a64f49484ba9665822c4a4c311e354c5324324d7)
(br 106
(k 8 26 0xbf4a430a628654bf4c5232762e21b4c4a322a2166a5ada2e2b985c8289232965e4c89752da17a588a7464d286114a614948914741472fd195144644bcc189127656c52ae251c51cc72a6265490b306f4bc2f52311e51c61902246147464c197e2441e8751324ec4c44198a5743c9532924a8a48a29494648d16b3066145d9471562ba205231755842459114756c5ad3117152ca9aaa12e4fca5891aa6624244b728e5e45455d0ab5c4388952da5cc4095525e8688e8bf13259c52931162246a395b11d30d2d0488bf434c9)
(br 74
(k 4 8 0x4885e97e434435190ae31c528cb)
(br 82
(k 5 18 0x2c45e9450ee61864946918ad10233420cb30c34f45b91d11a5245592f)
(k 8 30 0x2141726181e55328e2e2cd864b122045c8d152c30c7515560d230c559c468cd0b4a5297897a7a5241062fc8c97a1472fcc892f0bd29c949530ab2b4408cb1ae24663992186b38d127aa28891471454a53110d26c1564a463a46524988d117a59c9e8892ec3144b4972cc05148b30d7114e2649486348c688b317a5885b44a52351451418664a526285149e986c497310d46425cb30bd4b4a48992aa3446f026cc31424c4bf18e2f45d8c49462d2b38cd27a4bc408d716212eb68d12922e4b709492f3253b02fcc552c122a2a321b40a32de3ca322ec9489189da32a28612da17ec28cd14e5e8c29512042052d1530ab2e5550a28b92f43a89931c2aa5c9626043145599217e2c4cb0fa1512f42fcb11965681ad5122430e55cb795114563c968b728e2ed232765ac48d530b11d4d1474344122264c52765548c8b123a2ac22c28a5c8652348693d2924c4bf11e26c234d7196284314cd30d75))))))
(br 145
(br 134
(k 8 25 0xac9224642ecbf15a33c558b8b02142a6828c234c9112244438c21c4274c516e5dc2f4ab0c7284a6ac219a4bc6d2a22525988112a31217e5d93f06d24416e55a8e5fc535551920974a4c50814b44a47125e252c09aa05e902518ab1222742f48d14d254629691516449292d28a2b4508a6ae25c821cad1420ad494ab08d274494510d22242fc990a15345e8559226045b885102544264b30bd2e44a91604891661c6690654c2445c8ee2e2369810975842e4610bf2ac20c950951c43a8264972cc25c810bf252508518bf0d65344688106b2dc5599213212a5097604f2ccc730c065244298ad14b284c929a5d48c84597e2ee25cc316631c6689532c234d1)
(br 100
(k 6 21 0x990bfa7e628a7122554468711aa2c4568568e114a244388990be4ec57956146a9831cab1b41444887117e2c4771532ec3e85f94230c408cb)
(br 104
(br 103
(k 7 28 0x2b20aca8a22cadae2224ab1221742b4690731d431c7d29a1dc1f4b31452eca98518b132c1941f43a91aae84bcaa937474a68af316584575190f2166a993169452c66c96a8a574acb2a1452c5850ab2041564ea2209d2ad2505191a5e85995b0ce1b43a8c717a1465d8ab11232d050a309115c85)
(br 86
(k 3 6 0x5441d5792d64ec5d919)
(br 101
(k 4 11 0x1112ac3c897112164508850c72ec5c891)
(k 8 28 0x1d4156ae855aa62045c99d222624c085eae22de8c97d25a5e4a6815d2ac891025448c95316228cbd0bd2dc2cc750e22443ea8a8e89510a15d1d459aaa04a95654d112ec2ba50c9f94f3525bcbe9892ae5643e99d474b495116e534474750654643696111d554428912a6468a10bc8328b12bd4512e4fc5198b0da314244570914742c49288712a3a81625e88b3165ac4baba162519550a712e1f46295747419c570bb1d42855b4dc17a5d89729621cab87528e2855309117629c3a96f0bb194b086d2342544b85314e1625998e0ca0a712e4ec358a31228e8bc8910f66b4978810d656c8892d24a4497a17e4a8bc92551c15c29c2c4bf26e4448d0caaa81ac8e9431421755d08d224bb09517e4fc968672aa17eb885f8e25788e8bb31c2442445d98b0a62bca392a2dc7508e94e0c09514747114658ca69622848899a12e0756acb0959312654cd29a5143d93f1224bcb896922223a448a12cc225532ad05))))
(br 99
(k 7 30 0x1292624442f86d26e2544e93b0e229c458419662622fca386aa52624ac94d222ae88d0c54641aab09312ac928aa84c9255451d10217a12a4c4c55c44745d94a11a5089b8c294a6584c8ab2223349883e9aa2944b8a12a612a598b717a1d4b111d13a204528a111a2cc659723842e4cf08330c33cad)
(br 64
(k 5 12 0x51caa91d1961962f492b0656482a7e166554584b92e621c5b9470ee53d530cb2ec20ca1)
(br 93
(k 5 16 0x4dcc505198a0a3245052f21228c88c92a4c45897a29c658a11562e4468bf)
(br 94
(k 8 23 0xb928e5c4ae94d116515191772ba9295b30a18624a30cb920a5644bc46430cc52e44ed375742e4929560b930d2919e096254234bf3549114e24a254be84d29a28c949592e2614b1062a8a4b42c52523a308b084891d11d2fca3a7e888e10144bf23233c912229884b4bf232384ad06148b10e5ec979973141168e8655cca595b28e2c498852c5190520c348cd2b6b08474c522418a488a30ca4a9790a519c2c4ad11a15a5d4c697119a644578892ad530c508328c2b49f9664748c88d13a2ac75)
(k 8 32 0x52c8290614ca28a30d60fe6692f14b2224bd1d09798a3893b1622ac508474b14640e22b97e1571c29fa4a56c25c8c8b10914149d8e12542c65f8b918a33ccf8a996e56c9da6e232c38528b72761624b8a12a62e4ad8e15dc65c104b730e2a6ab9792322769b93108333416e628e62c44e8a115633c750c52961380ea618e114a33cdd8270f62bc52c4bb0a53d53122464589962d641430ccb1c22962ae628cb2768e84197e18a2dc3d95723256c659371c233c910e61b807b3153f172b58b113f1d4bc8a12aa27ea194525e0c530d4b2622969297f2b63b8264b898a22c464b71962847094e1224742447b2a63344a931172574979190ad9062fc8c9aa284588e119ebd8888b9070a7e6584c99e1964b89d96e4c4398ce1552c22fcb8945384ad))))))))
(br 134
(k 5 23 0xb916111a5c4488d52a2204538b94a5431122cc678d715a5f4b99372322ecaa8b7)
(br 91
(k 5 18 0xa32ac4d8a10da2b45289713a4a46a95327e20a598b90c531c678c9)
(br 104
(k 7 28 0x2ad112a2464a493d055a0a27444a3a2442a652417a2bc3d89b41428c8718e449194ec1ecb32ec0a191249cc39832e658c628c728e59c4da0a156518829665c456a7652d5b2624fc06b2349fa3a5644091113a2f49788533c2742b8ad1223c84483a996508a992e19e968bf)
(k 8 29 0x4a4658a51022ecc314e4bc3221cc5d85d8b30e24fcaaa76828cb26e25c5f8a131432cab0bb2e435547065825563112558cd2aa156334b893f4146a8bf2cc43853a8e2ece10b313725217a9788d2aaa98832ce1bcad04b859a76489692325fca692910229c5889d99614a9b9550bf2aca38b915aae81728c8a520a29ca99370ee51c9794f5244d8619190c34ec969372ee21ca398a2762f4bb0b32fc5881bc2b8bd28e61a7e2b51d09d9c2648aa9271621dc4b8af2e22645191d10e26c539471aa334988b918a2962e4c30b32ecae88d17e325110588418a294a2c45d85895a4a4ab9c23542ed2f0e15c42451117a59888a3a30c989190cb2e44694712e324cf055a0a2642c45594a5cc9b8d51064a45e91115a33c968c917e384c710504145096130c4ca922b29f865a52050896618810815a4b993754c2857b29e17464a8620a378890c31eca38bb262444d7))))))
(br 145
(br 134
(k 8 30 0x15a15a2acb18930da17c9294d2542b82b9666243d8b7a5e15ab084297f22415a468b328c58c790bd274564518ac8a324e4dc3283514e494558932b43e94f2de11a3c9922a62342ac955541452f52f4ac0bd4bc5195f2fa5699f2aa16f2b4a687d5d436a8e2645d43787b15a2cc4288d284234518a288b10e4d4a38b7ab6534a7a5e1441dc8312f29ea985196632cbb0bd0a32cc51c951226a8a792f12e51c4bc498b32b4cf09ba564bc56cc912b1d4659470fa214114564a9a6a568558d22a24bc9911234a4d46497a354cd017d9f17150cb59631594fc5455f166256d6a8a35414eaf9ad2ae9a8a3a4e2869689a8d54a42ae9595f1ec57caba5e15aa78af8af2ea15e27ed095f5e42855112d1b4aa81b4ad1661dc5d87b2563245714727e57c97a8692868477132644b194f2aa5fc4a8348f64ac59ade1431223487b32cbf)
(k 8 20 0x1474ac9b9512fa5d4ac85cd454fca989d06aa7e1832fd2b0d4a6a669051355642c55b0952b65055312b5bc505472eaaa8aca9a0824089f8a39574aca112b4444bc5555b28e968574c295a9484fccd2b650c4dca98ac8cd2b495a6a5142c4cf12b26e978a9858a565d89f94326a5f85399212a2fccfa8e0da1945fa522ee156979530651954bc4995a0ca9b8ac99a14e4089fa5228c1e4951625ea4a27e24a9b92b28651c2b4cd1921925f94d2223547d))
(br 147
(k 8 22 0x24c284a50835e4b281ed0d1352cc528bd2c24b492859a5617e4f529059a7a1ac5d96124a56d6315b5242f5432ac43421a5e8bb27c5987d2865054d09515f4d4294498d50a64f9252b65dd8309e9564489584497a5545887d1425c42749e95a1594d49f9492544f4a496127c4fd2909f3541e4c94ec1669a8bb0fa224668bf3165842cd791aa5950513f06494619a2f47b0a75c45684a9661665da1a0bb434a087519a2c4a78b33544346ba52978594a691225429cd50da56cca92d2f24fc4fc97a4a4a49e8a12aa14624a25ea195627caa96310624d0d0bfa7e142528831465542f4950bf355350a09121aa52a56a38db)
(br 149
(k 7 24 0x2a64a4b28cd17e35c3d95714e3249f89489f969192a2853a6a354a89490b33064dc3f8d70b329c5da4a978224649352a61b52f57c1294fd2f306234d29451aa4b4b88c926a614a789a92f13e28d5f2d25844f458ad65282ed6906ba7e51a8e08d2fc494cd36c26c324a725e28c4a89295a25e9b8c0a6a5c4969510b799a9e850a9217ab495514351c588d54ec14a56a8227a25e2f53f3424a4968c92d22ed11)
(br 136
(k 4 9 0x48a6e4bc6b94719a324aa935)
(br 109
(k 5 18 0x16621a9784395651ca295510a5245f53515521a51c9517e53ca689111a2744c941)
(br 67
(k 6 20 0x17a9288b1322c44953f19226c494bb0a71ec2b65e94a5344954915333417e6494217e27e928a328a5345da6a24a2fd3d0bd2542924d99e17e4a4d5)
(br 146
(k 8 27 0x1924f9550c951d374d4c497b09f2244d50d05dc9f06599b2a2c292d15e599b71ae555370b3434ad98f2de51d5329217a17a4a9470d24355f0a316650cad8c69263346b8c927a2b6a990517e9f83587d09a96215a528af112598851373343386910225c8694911651ccf0bd26a554162bc9a133650cbd93f1125bcc49614dca889d95119224c5d98d2aa5bd53058d352fa5853721a24cc689bafe544b79452864fc648970652f52909d9665249f8810ea244648bd55c6b84dd5d2a6524588bb27e5646b90d51c1764f85999e2144096f0ee4fc498972aa55c6b94719222ca48cd4145f8ae28e5546485397ab285e9530bb1625982ed8d28e4f82ecb328c4a85e97e26a51d3f056a8e66854c9f17a6488692d27626c64a860bf2acd74bc58c3b8752a61922b89316619c4b8d72aa20c7b)
(k 7 25 0x5d5370f2a98a104f26e598599aa1534bd3f0d629c2ed432c620c27d4b09f1565186b8f612e2cc5697e24c6582b44f50d3365fc5d88110a3545ea6e51c5b4599462762954302b467a1a594458810f26145ea6a354528b35640a11269ea6e5887b17e165324a799528e354a293d14a97a5208528c8693d10d4fcca96519a2fc6a94520ab09790b9ade35c2f54727e24c4193d524aa895))))))))))))))
(br 139
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 112
(br 109
(br 101
(k 7 35 0x1611332943791925c4984e99a48cae94d0a5494418a10ea1ec488891162044788719230c598a327a04799a9796f0cd2468f866a1629aa08c92ba4d44f49d142244af13f33c664b894129253cae93513a42c8ca8a07f29c4b89d54c43c678af27c2742d2a29752ca4945093d19e978c543429c7d0a79352ac9188f14621a314449670f642ca99230e622ca595714621ccd19e428bf)
(k 8 27 0x2149197e2cc668c313e10a6793505297a8789d8e2276be85f8f60bd23cae8c319a50d0b13f17e628a30c5515250c912e254628bf21e4c86794d19230ca58af30a56c9d92b2d22cc539132468694113a53c1425f9610fe1d49e8b315e1f49685e8a127a51c538953342fc7112212a4685593a30c28d4513e17a5284fa3e54c6796f08697e11219a9297528629c29ca112b2544348d26a274166b094a2de2753f15643caf0bf44c21a92a8a0e630d530b32a62fc9294547c334cf23c29a5f92327e28c5989d0a70952fc30cb315611a6493f3025791f0bf1666793221a4b4a595127e26cb395722630c368bd10f123434bf28a5a459852a3e28c29c9d3152f))
(br 107
(br 134
(br 145
(br 94
(k 8 23 0xf2176191494972b4a4a5e58c4951b02912a21489125144418930790912525ac3c9671269284d2265f8928f60ab534d092d2b2584ab94711a5244189314e23662a4e1364e82187b12a55c4bd272bc2ec5f1450672ee13642a6615aa392b0674bd070bf25e2bc44c83a4e27495abe25e0f28d825d2f2269289296215a5385597e17c24a538f62362a85692628a5784ba5a25ec6897a8e2745e4578932a2938a6a529f82ed3f28e61c9389a92e41cb195f2526184b52f29e12510a97a8a274af89295e46c494978c328e53c9f88512e3249516749cc1)
(br 93
(k 7 23 0x568ab4bc3f8830fa46c494b110233c7708e5fc578194c519e2fc4487d29e4dc9b0cf19c33ccb07724c1bc5887d22628c198830ad24c61982232a68428911453044bd5b0ca5ac3144d10644c959550af2044bca32344c8a7)
(br 74
(k 8 34 0x3d98224c5795725e244ac86d31a5a45889d14e2b52708d5d426649caa96317e6092b0ad544a38e62ac9a81ecbf10e2ac9a92146c544cb12b51417e29cad25c2ac4b93512631a9398a2ea12727e1fca88af234b488313a29c2d8cb1271bc588870cd5d07f2d22aaa889318266c4b98604caa2628f21621624b8af0af3143e8ea2b64a49a865aa25143a8cd92e32851c3a8ab8e6518c0a364d41dc5f86520e4dca389a95a9384993f28a998ab32424e51d2f26616c3e86f10621c4987f0bf46c554af12b1c441c970912c44e88d986256538be1962ac2f83294d322224ad08a29a1e50729e162978c50ba304850349530971ec5d4b12b2aa95d25e31425c7913215728cc196b2ea56c949772c654c2ad333244bca38c91265746093769415d2fd3f30c20e39a360e21e45343d0ca174608c521525)
(br 83
(k 4 13 0x4e8c90fa6a4be85f0fe2ac5784299654432925)
(br 44
(k 6 21 0x4843b85b24a4984990e18c8d8a31060da25e6288315e5585693614426cc90f22265f83b8af23420e3b88315a2fc4d94d09a54c679120bf24c44cc51466088104aca30fe0ec49891314c3)
(br 49
(k 6 21 0x21c678b109f95a214184cf34a1443499925c3c8569121f48d82b49714620c8d8893044bc9113249c3144c97f25e658c48a30f266c4c9532366482c45590725c2151b0ce1fc2a92b0ea2649383697e324a28a323432481)
(br 85
(k 6 18 0x1464281ec6295a196314771126641145893230c9706d19c3c88d87324446ca891a18a578c90cb274224658cf0cb19e324499852645f8235272ea604a68c90ca25c690a330c9587b1625544892517c5149a92510a26481)
(br 66
(k 6 24 0x1ec498910ea51cad02a46424d3308a5543991b07730421c9b13a1443c8831320f251851c7717e464aa86530c1dc4e8a329246881)
(k 8 32 0x498992bcaa83d946196588304ad2fc554cf10e12f2fcc306d0c564d750b114651c3c8c349424a369362aa1265689b18628c8d0a31272749a9020812bc61a8a0b11dc0ca9292124e0f60ca4986599e3b95a0932b43b98a25e2c48d1861225184e9024b8678cb2c215c9291b07b4bc4d88307b28c3c86f10e30c32449caf2a6174898870e64883691a1271dcb11023a85f8a31361552fcc092730a1bca688913a26c6088725c408fa1960fe5891b25e2443d8c524e15a5f81fcad32424ca310612e49cc310e1e430c6791228a554418992926088d0552041963b84f0821c4448830f626c518872923e8c214719e604898b3a52484c195b26e464379512aa27eb194f2b4bd8830f21262923b95e18a9389f9861252b4bf0c522451d0704b86f25e568c92aa2c4c10678c924e32c4386d29e4dcad1f4a681d53f2d6a288385f9825146194d146468275452055d)))))))))
(br 151
(br 97
(k 8 25 0x971464f446d4518229c408c9051ab617ea38610a31ac28c8d21e22421e6094e14649c9910a10f3046508d2c423c29ca39824b92a0992d210c2383d0de43cb78810da33c32889564234971223a9190269624f4a28ab1442c44fa5a1690ca20496ade144b586d0cb2ac8d82894651427d352742ac41c41d6d2562243d8590a38a246c772320d6968a397e0f61dd8328c2d2ae9a518c4fca388729625c3292d2362244d86f2442345593a1563696f21e29cc509d08d29c60cc519c2c4628449465d81950f0892eca389fa4a0bf43c9490710749c909451374949703a95b1ed1b09527a52452419929594909250ce32a2e890a8a60823c4bad256d3513d0bf59519065145147224c14b4bd)
(br 137
(k 8 24 0x54c5594912223c3d84b96b21e4cc9393f2f4c7844a3615a4f4b28ee08b564b58a710a4c85e93a12e2f4b11492664fca393d10a60428893ab29a84948d8a76943c89925418a2e94627e54ca48c51761443789a9166584c84697a40844849d6b25ca388511a4dc4a88f1022c46d0409561565193534a2c4b586f2fc4fc4585690e1ec3785511214e428948ea56c1ec564bc99331e43cab13f32c1ec4b8e610e3a84594610e5f98a196408194269161d43e96f0a228c408852ed690ba8ad2d22748791b19624e9a8bf1ec4389a8e61bc949921352d62649b9491024f49716b26a4e846976156a385599229ccf0ad19e29c5d88528e5d46288b146324c1)
(br 153
(k 8 32 0x2f2a38851793149084f0b625c318712a62642549d0f24f8751621161364297a1622585f95e0de5685d0a6a8e558514b488551c2acc515a56cbb0bb19c13629c5691a274ba92127a4a49286733c22c22c409762ac568a30961bccf90f29655c6c4511252f4db86730243817a288ad2242b46d16205f5a4b6949464ad85686525c56d2505f85d98ab493233d35045a8e49427cbd0bd2ec568a327a3e83184d09f92e64c9495a15ab78569763044d4a30cf1472ec5f8ba1825e84c8ad4952d13515a2ac628790fa0de4a99618212a3984f95a09b0de578ee08c27cbd0bd1441bc4f94e15e3685f8a60ee9f8670bd17e3144a8ad09e458458bd196218658bd21c264ab0cb49c27c5f9450864fc288ab28cc9)
(br 81
(k 7 30 0xad05d2342ac5a53514e26ac189a8538baad845b262e660c3c8ee628c1a0e09593eb597b11663cad84314e15cab86302a64cb99821824944c99312a408b109f08125ccb1a326a51cb988929a264838b121c19334616c399610ea1dd5b49c9094f26e51c609252ea534a292b064d3f66c9b94f30653449cbf57430422c7b46cbd95719328a09f4fcbf52c1ecad94b5cc60ca590e236304558ce306289920ab314bb)
(br 169
(k 8 27 0x893158108b5744fc573165242b5a11025bc4f855af61e4288558da27e928ba91e116a6845a0e26422cc10972c419c4b88b33c25c1dc4595605d234cf10215ab78992ec2eccb11b0658ca16455cad33c2344d14e4dc5a5350792243247d08d15432c60a961564284b8c12f463c9aa9a17a4b4b294708519e60a4a1162ac3247b2541246583c9162f492845956bd85a54b09a234b591b2f664c648ab956628b78950ea4d492ab615e5bcad8cf41c2ac4b9352d6564358b10da15e26a5889933c2f4870bd224ad8a5a0e3150f08919e51ca596f14e2bc4d9763986784594725c08b4fd47314a68a5a0e07533ccb062a7e2449593d23635883b0611e40819ccf1566484d8af0e61aca58f61561924d4cf11e8783886792e5249b85129a52c658812ec53)
(k 7 23 0xcb0af1ec6086709695e8786b2361022f49717e63c17a198578f6b382687b26c4acb128e2ce67895ad649c234568bd2ec22c870bb19626c67af61162ecab09b08b12c46cab28e63cb79272563b8ad94d0b15bca384d97617e838558ad33c63))))))
(br 154
(br 141
(k 7 22 0xbe86d15a22c5197304a899694d88cb1923145696b2ae18627d2714717e2b54b5a46ac6b1272260a5946a3986614339591161ecb9852cc31321ec5697311627d774fc5785f8af15a2c47f26630627e448c18f659cab94754c24423cbd15a5d8275812b22c45f89933c2ac289490f655c2d6c2a4e5655b)
(k 8 29 0xc18f609f8f661a4a2b4898afab606d2c47f11629a57855aee1569b8bb1370bd1361dcc32e61569392e0ad324bb8c18c55f4b48af18332c4593e24ea7852d4d2b2604bd9452be56c2d6bea7e29ab488314b32456c9f29ea98aa893992518b983b8ad13226ca48a31925552551c1626145f88f4945d8a329a2880a228ea59591366e4c389f25ca4a4a324a294f2d2ba828c970bf53464a661968c89389392e4dc8787b13f302a9aae14b51c5d87b2d643c9b86289549c9e89993a2964fca398621e8c8be03d92e43c4791932cb28af18629c5f8bb01d95a32c8c96209a4088b125264cf11326e49d2d0bf13e4492b))
(br 166
(k 7 23 0x14e2ea4cca792a5f4458bd24a608cf09a1643d9d912528e8389399624a30cb98bf10e1ec838cf43c6044dc9f24e09524c93a8e12a2c83990e13e228353b212a4b8ab0951b43d859d2533cad12524e43d611533566053f05cd472a69f8792fa584aa8a39554cc51cb09534f45597504aa7e52d0f09d33d9515527ac283246a4aa96349ca590f2a25a432d332542552512558565)
(k 8 18 0x8799627ea589527a15e2c45e8ab0ab2b4c193349c174bfa8e13343d750a74aca78588954dc2aa30c9f87d116608950ba147186b092b12a498870f62aca314704fa9621e99867a6e56823c972f4b287b13312a54c589652a22f43c8554fc30452c650f23682f49313e1b4750c5a7e27ebb8752b2614ad9613222ec288cf2fa1b4c313f1821b4304368a30ea5d4a89532b43d8bd3152515b18618624a51a7e22caa9771a313f58d471475cc27d4f0b12d2a98a98735bc27e4b9252f464c3263087328d2b097186878568a30932c5331252aa6784f8cb0e61266cd3331e61c19c830f643c274cf0de5cc519272bd07)))))
(br 94
(br 146
(br 86
(br 30
(k 7 25 0xde368951823247317e16c49c6709748c9f8208be897164a895943c4b4648c226e57842a8a2ec43c9b8972964ac9f8c124e26c858c19764bc1743112a2bc9104b92313e4bc9fb6e4b59113527e50c9190b25e644959452a6948428308e621c938bb12c8389493512a8d88d84daa625c83a320558dabe92d236324a29072522ec128c11241a4608950c2136649070850d23045f8af0c23d83986717625c930c14b465)
(k 8 26 0x25e10b25c90a5a1bc4bd592be12c9394725628a126b0a7e2a6a68478af32409696b2227a4bc9097513d57442c3292d6842b632ab21334bd4d28e60432a85ac225e379822964f42a69691e51c4cd4527ebe82be998932c6a995727e9182bc5fa164bca193d13e246324b789f0de1ec4993d534a389189649c4bd2b0654fd190970428ca4999113625e649590de0caaf9470960dea684fa7e10eb18bea469b89785fa1648c3db061952329789ea7e61460d4d15948460c32a1625422c919921762592b08795754cbd8bf097484958a8a7e10a4589f0962545da2255818d2f2466049394b32227cae94d1928381263a99204d982648fa2ac588691222ec4b86d4a448c4288746c1563689f89f10a22c5d9d94642145f56d1a41a4291431d4949b913d56c64842b0a232919512b26945654d0c92544884b87b286564a89792ba6141953d5d535))
(br 98
(k 6 27 0x2361610594643695b0fa26c4aa5e27caf90f2562fca59270be1a44645f89f2563d855a7e24464848ca71cc2da44d3f46c852522bc46d07)
(br 50
(k 8 23 0x30c43c0c624e4a9829785f0ae2222329793d2969f92d0878f64fc7d29c3046f17e0f656d210970f64382a68786f29ca38bf2464986d12f11e1829192d2bc23c3d86a5213044aa162b62269f9330de12a878bf306564938c92320c90da4653f13f144d290f26e978978be25ebd85d889a7e60cac8930be6745f8af48c25e5945dab625c42d194844fd1b06124e3252b25a5580f697aa612e9491b23225ebd84bace2369197d12f2469f849a425880a2429432b219c1e92e2fa918bf12f26c0da4b89522c49caf07b3249483da360c794b5f4ab810b72429cd1196f417d2ac58adac08bca6e3245e53d08f2bc4a9292225453f0af1363aa6a2522bc2c49312a48507)
(k 8 32 0xc30859568985b0ae1cc938c1976244b394b10e0278a74bc8526ca286f27a2165343393d25616c3788312652ca38214ab0da52d350e649c4d8310f6304a291e0e64f85385f2322fc338378c14bc04a458f610a4b4970bb48c948fa13610a4bca70f419c025464c12ec4d04f87d2146495b0ae1346093f0da4a49b88a13e055a5e27c8504b4fc3687b1647907d1d448c3ea3610a13e9584188510224cc10ee0f646cbf0aeb0a1dc5f92b27e12c25c9f2363c8428790540f225cab0a44d4ae92b0ee305232924a8232858b21bc3d99d2b24d4299333060b24989f2364a425d112b648cbe92d097a329595e23227c938c30ce2148da0e0e61262548f2664fc9184f92f54c8d84920e4a49a8af12e2acb1))))
(br 158
(br 98
(k 6 23 0x26a54c5bcc98bf1366ac9aa36236b99832c611b2ad1316b5a49595d29622693829a0e24c44d5f1eca389b88b05fa2625e3d8c4a8e25e9390729e25e5789f12f4dd5b0558da2a69ba7e20e4dd690a28f65395a23641cc3)
(k 8 30 0x2d62262a68c8c924e9795710250cae89d11b0944cc55a9a15649832a422962a8be9869a9892c211215a25d352ba2ec1a94d1868884d4a591e50d4711130426a8c88b27c444450ba912154a694559409d46c8992b2929a9270be624609611354642294d5045050708d98624e2349f29e4fc27c5b15624e444a794526e57c99aa20f24cc9720e2662f8b38499351064f95e2a62a63d9160572d25144da3659c46d730db8c69f8a49862262f89392e3164fd5709f57c46c6495d182444b497b26aba839a5626aa184d8ab2bc54c9f9354cc20457a0e97841d1110652c9a89b95624c46d2b24ea392a2b64dc978a724e03288b28e44449b5261448b4a0d45694d11b324a08578b22ba3c8208594fcb492a09513aa29a50596041a8578a72261e4c693728e58d750e612a4b9a92fa484369656445d9614a403d9165392a61454c9313e2b47d))
(br 154
(k 8 22 0x5591b1752b62ecda84d2dab484aa9a4aca7a920a2c28c925a25e329291532368c871453a329f842a2227e1534646495b23c9992728a5f5790b689bad2bc9412264b4959272522da49d850938f68d89f97928e49c54c44c973169794f0974dc5882e9221924ab522262d255a322262264fd1922461425c4853f5b4ce97509751c4491924e4989792b2ba50caf88ca8e54493aae2324a44a9792a24b4c288b1222254d2b4162428ad12629c9995d12e57c5a57929a44c9593f29e2f220d192522f256cab94950d23)
(k 8 33 0x12f21e1bca384b29e48cb48615d45892e2444485715615488832a4229c1134b494a864dcae850c308ab0a287b28651ca5897a2653c249574b55b0d2568852d2b6891af230a44854c6541c6749d24e12315356ca295a1a42e9590f22242f8bf10641d6131425e224752f65c4c28a72224849391e2664b4c288511e8c842aca1451534bc379470522c4539192b4b2856a4260895042a0e2aec2a362362528391111129d2b0ad12f0d215b5151109110a9b84d22614e8c896a8215a8398a0ab4bc839115744a49d1021232b47d11e2542ed1b1825953f09f28a3142e8ab102674b289510a25e2ed1b5242b54d))))
(br 93
(k 7 31 0x9793f26a1542645588930a5a4a6897a7e126948978e651c2b88d4b4224850a217ca481211c4ad2524149e9410de20c3c8570d242c2a8852ac3996928e1266088d08946c6598a2041265690b29a15c5387310246c2890521c5081424287d4accf22c58923)
(br 130
(br 144
(k 8 25 0x4c92a1748596519e25c57a9aa48a48959865bc378a49022645893f19e11e8d88b2742bc6504d92a3e8c90a32364bc9182aa6591b674c293f3122fc1a899254c50cb12e1ccab95335a4d44594b26e49c4099115e23cc68da12f3152d05bcc32ca54c5bd4d11646c9786d25485982031471674d89890c53046793a13a458b10da46cbaaf2236be828c8d98a25ea48ac9555341b4c119eb68d49931163142bccf11e30c4296717e32449c3252f17e46c3286d15e608428ea5f429d6d0fa0e24d4b127e8c83e92d29a8884fd1b1462ac32527077174314971024dc12aa6932132be82acc510a5f44091633c07b254588811b44b95513228cc10ab4b525)
(br 62
(k 4 12 0x27d3f19e8d87326e23c919530cf2c44b8cb)
(br 149
(k 7 21 0x2922ba3151927a2924e84792618a858c324e28e9b8304c544422ca704e8c3464850aa9822748112f28446c5586091654d250c12c45149293d26a314c9246051aae30c3f9350da54d230c546ca596d11e444494888c5a5e1b446897a3624aa48b9a8e236a08af13a48ca2a7e27e46cb108da5e27aa3851a6e13729ca08b130c2e861926192a98c6aaa1862bc5191a13e29c9d24615ea290b304951252222c44e845a362bccf)
(k 8 23 0x11b24e4f4a299324a33ca98630c113d28ca2992286b186188914e50429a6e24eac84f44a84aaba51453a5e58c4295529a8889b8c328a22c4b8cf2a64444446d24c49c2fca18af14652c9b855494a2854d5b30651c2245fa9a2a63d84e99e8d89b829a5f90a3145195315e50d1b11924a9f89a162314752220aea8655449867274c296d27a0d450832a4a13d4fcaf87f14e23c508558c51dc48d4f10219423caf17425c1d96208532c19c4584312656cab125314a38da24630c458ab0ab214a38c51231749906d27a554aea2214613a9e85191b134c91270a38da56c4492327e50d1b2aa25cae97e514954d42ee27a97a7e1bc4994b19e51cb69252165252d))))
(br 64
(k 1 0 0x0)
(br 98
(br 79
(br 133
(k 4 7 0x15e2b4ad8872aa5a44852d)
(br 154
(k 7 18 0x9391b0649272328d8a117e15a49cab4fc2ac4ad5928624c891534b44949597d57446d4501acab5ac9095d29650c21495871136284c32a64949794714e9b89387b2229481265789110e4649d27a5d42bc6d2221fc538a22422ba0e22b21686d2b42b53d1272644a956266126a193a30c5f92e1332b4939372f6614b191125646c73)
(k 8 21 0x1569f89725e8889f92f1144fd472965744bd0714b24a09e41c5141887f22253c4914328e96a7e25a9981ec970e65a4ab12d0fa245854a4304c292d27411a889252aa4cc09d27a948e615d2b07b2ac4489492e4a897ae227e8c89fa821294bc9e8c10a34dc9584bd2d4fcc18ac8de25e61888abe10a2891928218652d070932741b44fc7b20e4ccc94841c46056916b2a62de978a32da51ccc8852969f8a2a422de5155b12b41c928be8a189ea969f838ad224a83a528d84fc488994f4c284b0de24ccc9191064ccc18a72824943995513d4ad2712b2d228c6593f28e25cae91904949ca18978634b44fd2512f1bcbe89092655549)))
(br 96
(k 6 22 0x25e4688b08a164858ad1471472541e94907625c8990f27e1a42c86309249c2b89ba1648c93093232928265214b42b44e92f1b425477)
(k 8 28 0x50c4292f0be909551960af24d07097a8a4b86f1072b626449a4a5f441d472d225650549097ab66144888920e30a9e84d0c91b44bc972fa5a4a388d4444bc0da215534fcae9852364ac5745f2b651d35090a8a54cc294129e43ca49471362850b12513a12e24a5f8274a31dc8d89b15d225352560a32ac9589b2c62fca991b2ea12e9293348c4aca70bf28a1c5574ab28213a8d82ba429564a52f16d48417492b120fe53a7e12e88899032d35146514b78c92a62e93f14162417497aea0f2928bf16916d24a3d9530de9584483d2653d053a563e83689d0ab27e1fc3985b10649450892a461bc4b8ba54c859110ea57848d452ba1cc8d1250ae98649c4287d2be519231126d44c89b2a62742fc97a4211a5788741c9502bd531594bc25c932ba25e2aa2243f85754c41ade12e92897a5212ec28790fa15a3682797e25615a978f62744d8a7484485492fa12154d3513f32c519472d22352d)))
(br 174
(k 8 32 0x13526e3042dead8972c657c5199924e254c597d2965143053728e0954844f99629667a4a28ac2811660a4249c571125a452d0724624257c83aaa24294822c978a312e1ec3a8cb32a6142fcac95625454d1124e4f9552829f8554cb27432429d2958450c4f9293065ccb189313a083b72444a193725a1b52554c4b4ab12524e859412d20ab324b1a4617e5888911a6549a85799e95843c4d49f09f4bc544c4981484b084fa6e48d2513533c485450b3a7ec289d32a5d41aa9a20e05d4acaca7e12e5f9210910b48c9750974d4448c12d2654469412aa0d53d)
(br 146
(k 8 26 0x4d94d14e2164986923628c1822ad2112644c9a8a32361214bc3f8a312646cbf2521564d442d4d2521929591b2547b0ab2de46c578731dc9b94708548c2465f95b232285810cda6a938428218a325a978931814d44ad6b24e51c91a7e0a297e9092e0c954c10a48cc918246c50a5683825d352fa584a587315e43cb794520e12e604b59131464dc919613224b48c93f4bc22c932163048d9291426589a89e96d194b110b12a4b48d9372520f4a38a10954ac609272462c46d19e08b4bca38978da4dc4a89aa4e11b33c938952bc46c938fe19e58849c7f23665895864a228383d894a5e5189b8a1a22aa8aa91b26e4cca396d1291c43496127a164c09271112424bd4d2fa1b43a9821424bc609110cf1cc5f92e10763c9a8af2c624c9991b2aa51519090ade2a628d2f24e51d2d16f0c65843f9832f659c9489328e4dca993342c9f)
(k 6 18 0x1142744792f304538cb0ab19e4bc0deb698229c3d8bf13f4f45545515325eb0888a562668c89ba164f8b69372c24f45f8ab1b41a89a8bf19442d27)))))))))
(br 103
(br 134
(br 106
(br 96
(k 7 20 0x9f21e21e9587305f9474ed330a725c359372362ec07726c3589192e5d9370ce24655840a2655c51cab94e14729d0f091936208538ba4ad2f03e97e26e8789b2564b4b113325a1b4898a393e234448bb20c1864dcbb9072ae29d2f12e4782fc99aaa4b4b48aa87d584498478a744d29)
(br 70
(k 4 9 0x13e12925e5d95a1e425ca70bb22c36881)
(br 88
(k 8 26 0x44c1b4cd34a5754717e174bf88f4bc1dc4788726e11c4f88b17e1e4aa97625a9588508b0fe2ec4289f0f24c8329562664181952325c46c1dcbb32c4cd0f026825a7e4590f10a538aa8a385bc539756452f4b4a79332365686449716622c5384ba4a59425c91a320ea2644b8bca4a6045686d10a27d330baa8ea4a7613b0caa488711e25c3b93f2f24ac5690f13e5643caa20bb15a0da4ca4643c92a9a10a2cc368b89592665445395a0a49584108523c26c8b1190e62ec3695b1342aa3293227c0bb1c4cd0cd2b46584c8ca2fc5388f020c6d2da29c4588f17e8c92e0772b45d09f29e428a48bb44c2b4a4a4abe81e85d89a1b48789f12e3c83c86d21e4fcac9654b53508509f10f2461bc9a93f29a53839936388350526a43288f07125c568428822ea9688388f1061947f06509b07a3e85d1562aa5692d2ed29)
(k 8 26 0x15724c9b8cc8930da9a88f13f1a4a889fa5a1263e94d0ab0772ed2f07f21c1d48d8e613f236499122c616d3b1252362ec96a1e2262ec339374cc17e4646d25a4ccaa863056d19136104659372b24b4918da1bcaaa6a0ab1dd2f06d1ac1ec4d88321c9701cd2f12e24c7f0612fc9588327c2ec1372eca39662d2668854d43589f0cb2460cc2688f08244c3e8891022de5986b0969664588519a9789aaa214707a4dc9189f2761b4a796641c66a921120ca458870ee2b42b49709992e5449a949166368368fe3344289a8cd2acbf0558b31494bc4287aa681fcad13510e6449b97610a559364c817659ac21669a89aa361f40fc599361132365987b12e3989a8bf43ca88abb223c8429231021649588313e2cc4594e0b34bc44cbb2662d25f92d4a44fc8784295644c668239762ccc3))))
(br 102
(br 151
(k 8 24 0x4c88b21e2fc3688915e274559361363d8590ce3242a88511b040aca1b4ac8592142a85d10f17613c3d95b07b4cc28a6a22c2ed2332a4649684c9925084594e176324b288914e4cc508af2cc2ae8d9232de4fcce95d2c2958968b313d14719cbc9332d22fd3514e5685ad6527a83896a421a9264648618b1033b425d8af042a1e3d8d0a5a192ab94212e4793710f192538a3a5615e9d8b28648ca1764295708b1ec95838b2a604908a72f29f83d9332764b44b8bb11e55c9f8870a12642891226659848ca38998da215610776ac57575372604909790c9564ab8aca6e4ecad165292564bc88f4d525)
(k 8 27 0x458b315e2842c643c9f9492f21442b24caaa9a89d91666c3254714762451c2565d8c911240a4607b1162aca121e2fccd8174a14eca38da0bb0ee5087b21e554288bf14e61826a9f97712b2ecad186204b304295a3485796f2ae51c478bf18643d074944e8998c905d9570429763b8af28423c8916627a28e92859a6e56cb883b232568598a22fd350d28d89588330a4ec48c1b4115350e215a4294211e96a4a1351b50f1355f4465950770ad4d5552c40991252150f11625c4187f2b632451cbb2ae23c959425a4968284bf15e26d3b13529c1455512b1f42c49d11b2cca7851d2541d651071532b4b89692b253c95937232524968929862745884945d15a9d850851d2541d650a11622b48f0ee328aa8a495513a6545da464fc9588511e1362cc5885110a1e53507110a4856512e4b475))
(br 86
(br 89
(k 7 23 0x2ae4ad531572362642590710e588349572bc264418e62fc89823c4d88727a5d84395e11c4f8bf07a2acd694d2321232ec27c4b27a1eca10bb10e9989287f3241d51b4bc27e0de21c499761cc839334952913f1531592c49592d17e32ca79762bc9789b93e0e6aba6a15e604c9899a7e9d8b789a9622364bc94a4244c9d)
(br 59
(k 8 28 0x2a64cc2c5131292fc3583d90e32464d6125a46490890a5687894b4e0b5a6a3d9612b251c499554fc54c8f0bf1252c55713f1134d45353710e264cb0b146c27a9a95e12e23c5789b0fa224438932ec4cc60a9e0a12c44288727a8385d8c12564683f8671262bc3d89f2ae15e4b8ea256a28a284da4a11e9a84d8fe0fe898998632366083695304b1cc4b53328a2665788d25c42829a560ab1929294526aa389282bab259cd78a3aa64acb59769784d9372360e6579330ab2c42c41cc32955234bb11b56c3245788555c1d8838af20c2bccb18924c2ec4d84715e15e648a29550a65ac559850ce4b48312632c35aa62fc1623247327e234a71370ab4bc4d96329a5ac26c5792f17e4d44288d55c4fc4bcaf1ac9703a8ba30a589592ce2fca992b53c29c9785daba214870971372ecd98c944d23)
(k 8 30 0x4507a29a5f88f2421941062c42e84507b2fc3192e0f649843a362244c88f12d26d3509709792e5888f17e3986584a13532c350971424e84b4b11322244d89319630865ade15415144ccb30a41c8d92112626c7509d324608c08892de20c9092910e578215750cb4b48c92b15e6555d10f27e21c9784b86717e51cae8992ac4489306526c3488f09b07520c658690f623c498fe1571947308792e484ad9334b443c97a561424b49093b112264898b7a661629f8a687a23c49aa60ca608588c0a6a8d89083da5e4ac399292bd2505525a64cac84b025a52429531334849e94f0c92424f4ac899a769f8228854bc4bcaab0646c51c2149714e23c4e92d1334bc1ec870b117e3989b10f20d351250e64ec948392bc26cac8cb1923048d84d95e128a39351d42fc8792912d4844e8af0ea4993e17e4ec60c57a5e29c5bc632ba4844189dac6a28bb)))
(br 146
(k 1 0 0x0)
(br 70
(k 8 29 0x22626e2e81949b94912e978811561c44bc2ecc3285451261bc27caf12f26e6480e245976176509071561565f86d226918918b2026cc11260f44ca8a19c878ee1648385f9021a85d8a120c3e81fc9f04f9822641a936448214bf1761769b8830e644c550c12364e8464439423a8a38bb17e3044196217e2ac1562852f0a141c4e879204ad84d9762bc1c4b109b1d42842f8bf32451c51d1b44c41c6f10624d6504992d2b21ecb094d08a5789f95625c8786093e2ed550bf013881194bb0de3243a8930c620c4f95520e4783784d96223c4989f12f2ac6485504790a50838a7e13741caf4a42c451c2052f0ba24d0f28a2bc308579920ee2149911e25ca7)
(k 8 25 0x3b825c8788310a458812aa44c4f9821e45788705886d2c259c49a1e21c3a89095e25a9786311627c1929791311624c9dade11643c2153512e5389f91310e4bc4b8670c620436a461923e9960e21263ba360e629c458c30da14e4b88326a21c3a8af26c26c8f0970cb2144784594e5086086499627c554a72f6256b192912943d5d11b1471cc65891aaa6043d8ababa4a46a48f26a20cb304292b2aa51d652c65449089330a1212bc5889bad6654649470c94bc9ea5226621c97a4617421c978ea15e18239a8a2422ca9796b25251c649631824f445aba46d07))))))
(br 89
(br 102
(br 86
(k 8 26 0x1bcd51fd3f07f54c62c5da6a1a44d46707111e3987b1372bc8383ea6626643823d351b44181b4d52aa4cc930bf1064cc8901ba6a41c908b697e16c325530ca644c29592a25851b04851b23d3d0369aa24c338690560da4790707d4cc968c907b2bc4643e92d0d221c7307120c23c419129289b86a9072364449785b192398648aa10c20c672260e41cc4f5372fe494898830b63689b1250e641c8f0891fc2bc56c899251b41fcd51129f8a993f26e0b2329112360e4bb1190da25e185792c4554328ea5282949a89b46cb192d28e2c43b8928fe18c194bb06724c4d47b07f1f44189ba0e5089a82ed532948d8752da137495550652363888308f26a55453c8326641c9d9aa9584981a41b91e5ec7f25a1bc2084f2aa2c44d81153f1c41371fc3284f0e25544992d0869f8c229eba87b0e612526a1ed3f284998832ac2aa9a81d1621245549991b22241c908e220c4d4af0d20243e86a88a1949d)
(k 8 29 0x139124849b85713d2424d4a694a58c96833a4a204a58a720e4795507a12c10728e9286f0ea29c3c8690e247892b1211eba847a9a4587d07526a5893309d09d2561042d97520e8c86d0a552c3488706d236328b68f226a399330792c41029586f0b224c7d0670f43f82289d11e1b4ae8811263a9aa1262049e87324a3d88c8294d513341c8b08e1dc4382662768392b2943696b09e6a91220e3f87b26e2ac4986720c24a4f49d93529a1d44190709a0d48f32413a325072bc2941020ca9595e58c9994d0c65245291b4948292d26a20ca103c848c8b06e16c2389b0de10626c7706521c4957712542c19537119504a53543547108f1374bc7d14124c9e8c915e284bb082a4a4cc5791b176534ae9350f61c511))
(br 106
(br 86
(k 8 26 0x24a8d8ca08746c21c3b93623c448932ec2ec6f0b12ac4180ca438614fd0b11b123264bf0b127419d3b1a124a20c5894b0ae1b43ba3e24a47c21cac9354fcb794b2ba1b48c89aa5e4ed770530bb46c4d44d4712e21b4c892d2c42edaf13560c978a0ade25eb083f8561764fc614dc0571fc5f89310e4b44b4414fcba87313220c2469f9112b256c8d8271a34d4a58a39265745049aa9e5bc1b89b0674bc46d3708f1dc25a858ae5d83093710e64cae83d17e20c2d8731b51320e24a1ab5753f23e20cc996f25eab89282ec5b2c52b09a8339269f94b1061cca989fa3e11c4d85b25e0ae5893709a8e64e86d2562fd33)
(k 8 24 0x4190517e21c2742ec871161040950509e4486904d184274418f22262c80b25d94d2943f87b12646c538ab2c626c3d0da0dea4a5d4a69762924487b11e1764983c93629c208bf20a2923984f1f420d6d02968d93f4649d27c1125d88b5743a81068c89e2fc92a560da4ac9285d8a693a5d42a89f0f2184b68a708b1b45b52b1f44644ea6a0ea20c5daba2aa268aa86d14a32823cbb4b4b108b0fa27e09a1763283d5244f92b2361cc9a9854944b4612da0ce3684193a1e499))
(br 130
(k 7 19 0x11b4dccb24a449470b224427c224a523c224750890911061ed3d1f41e4bb0a5a8e294b3a3214a13a3e8a38e25881ed4b26620c659250912bc4f8b129c27c494bb25e14c8894727e1fc4890e07323c2825d8b393a13c3893514e5bccb07317688865a4a3383292b14e244a29372aa1e48885d8fa6482948c8910fa4954b1372ec3892b27e51ca1)
(br 78
(k 4 9 0x16211288890a9a4f4a38a12c223297913)
(br 69
(k 5 13 0x14b0652ec3990b0874bc4bd2115623c52ca119222495883)
(br 60
(k 1 0 0x0)
(br 164
(k 5 12 0x5d95532c4d49793214e898a10811f4b787f15623c4fd1b)
(br 86
(br 149
(k 6 23 0x25e25e0ae5897714a9f8990f655c57889126928ab91e25e888ab05da4a5f857a6615e9a8494bf19c8389aa3615e41841)
(k 8 22 0x2960da46ca293d0e62369aa8e5649096714b11b2c49097722242c9d9474dc8f843a5e0ca4c8830b7923222514128e69989095503792152cb388faae6dc998670676a45558121c9e88fb1a18513d3f14b24c1946112f276b795e2de23cae89f24224c4c91f12146cbf0dc93f246ae9112362aa9090b089973242a98b125e9a8a9a3e2524d49fb0a27e21c4a5352665f97626a1372aa4f52115326e8f836a5214ac9852d374d410e9ba9e5796311115542c2952928a4cd3f07351c27c4fd6f0fe3b8106578e64a4898ce28a0ca1cd531294849a8555350ac99685a6e10e9284dd2127e88854d711234844485b1424d52f032a5ea397615726a9b93f12f4a41cd210499254dc4193d13c5faba0f626a26a4852f2225d81994a55c8f09114a55a5a09095ea598130a0ccab93b17e48cb785728e58c5888f12946d07))
(k 6 27 0x10610b194be8472c646c9192928e2429f93529a444bb2ba1bc484c923209a838081195534b42b8c90b2264911631b45090e1225887f0b123c4fd2b)))))))))
(br 79
(br 97
(k 5 8 0x29c4650517e26c2ec9909d4f41d45f87114e2bc9ea4a14e25ca1)
(br 106
(k 8 23 0x2ec2664da3224a18c4c8852fc4e89f99609f8bf32c6306584b25ca98752de51c528592369988d1364acad04b912304468878d654c538671161fc4289113a1e493018c872ec658a713310a5f90552409d122235332a64153f10a5245d87f11e26c8c8a71161443c8a51f424a096198bb0ea2156d2aa1149d95925223c5395d29a10e0963d88f1361d4ad0928ad2d65f8fa294b102668c8da4b49487b04f0d61dccb0b25243c8ab25623c45a6a26c2c4a710a4188c89d0830f65688110a2445288f17624c73)
(k 8 25 0x2362244442a8649112829b86484a0e63a9470c924c1c5291292945f51b2b44784ccad29c26c4587b0ea23c5d91b10224ca106d04512d2ac225372521c44dc7507546c52c3d9671062a88f2b45381c9769a8a684d49da4220cb395d1424bc3029a9551822c433a1e51c23c19cab4fcad09fa6654c50ade1444990a23623c838c1162a4823c4b8932b47d046c2b87b2325688c91e15a538609021625582087110a648588fa15a97a4a2ed2b0770c61f43a8731821a45588c96226a1543e8a712ca38609264ac9d1472343c85dc8885386e12c4393b1322364989711e9297e1764b43a8af11b1f4524cb2321c4418810b12ac3d8134bb14a4848c93d25a2c4578830e21ec9b033a6a4e84ea2216253826c5392b2144186594a1d4c103da3618cbf05890a2943e8e6196304538bf15e4984bc8d9361829089113a29c2c8a123505)))
(k 8 26 0x4cc9288927648c162a9a5e1332c48791911219a5d8af1261ecb386697e246978ee10511e588bf15e538428968ca1743a8711122fc8d9820a72951106697e14c9989110624c888a71824b46712f2465b4a092928a554428c141c142304514854144c91a052d352c42c4ac935574a707d26c2c46d0ca1bc3a8790b24b44983e9021821829291219a468559320c25288507d2ecd509794203a5388126a324528932742045d8828590e625c2e87127a20c4145d87310f20e4191660829c9d32420a4591e176468751862fc2fc4090a2c44642ec8908f29c2bc5286712e274588a71564c897a0e444cd48420aaa90726e18c499710ee020465236574a694a465252ec878c317e2ac538c92da1c44649d162658ad))))
(br 101
(br 134
(br 131
(br 145
(k 7 17 0x4cc244af14228c2445893a28a28cc519a1292fc22caf0af1fc2c4a30ee1b4b58632b42fc55caf2d6a4815ab397e1623f8b88ee1266a98f2de9384dca3116af85694929a5ad2f0a695e26e4384a97e17c979922fe54c3f94928a2bc64a360acaaa10e5687b0672746688b2bc9d8510fa24c2f95f10a35483)
(br 151
(k 8 29 0xc55642bcbf0955bc5884fad65142fcb79330f2584ac94d28ab884f8a221e3e827c25d0f29c998791592c4b58c51666a8254af0fa1d4318b13340e618c29cc30fa22d0f061a4a4884f8ea2b26299b2a628ca29420b69370ee5392a68cc19672b60fe588c50a625c3188b0998a64f94b2e612a519530ea5accd9452142542548798652c9e93f0c3334a28c50814cca98a31742845982116221c3a89131a2bc27d9b2742641cc871370de598b11252fc0a4a715927c5198326656818d4f52726e534a59752424955921e27a52d6f3065cca98bca660ea0b43c89f0e62b42e8992ca5344095e16614c3687907f27c7d0c52de30c9d050a4a288518518e630c3e8af2fcc9)
(br 141
(k 1 0 0x0)
(br 157
(br 135
(k 6 19 0x9985d08630c398632c4d188b2ae19225c579372ba544ac9570f2ba9611612fca5849d5552415b565275342c53f129314524cd)
(k 8 34 0x19292a661923141265f9ad36e534ad1792c4599532b25453f15b2d6c983fabe464bb8b39810c613ed29931662b24594929a5157f0a31922744191930c27c99b0e1b14cc6295e12e24c730498ac95a2ccc195b4942f87f15e5fd5713315e5f43a8810de668aa8c52325ac488ad2a65849f8498b5a7e325792ae2aab38b1abe4f4bf95152c2fd7109f18607b0ec9493d06e14cab97319a2bcd783332619c51843186599770a763caf85d0960fe1ec3295735e10c539261863985f1792a257cb99290d656cb39c332630c594ac8b1166518cd4fc1624f8af0f61cc648da0ce354668578f659d3309314627c618cd2fc29c4b8ae0598fe4f8a32ee15c5685d31e17c278730ea3464997308620c6349c12912260c9f29a5157f24a2bc2bd5b2ee13e2b857b5e252378a592657ca995709f63d37))
(k 6 19 0x2b65ecb988715919266cc79672deb1a7e2fe9386197e0fe09730c58a4eb582fcc355439837916058abe61a1e3022558310f12727caf13709f2bc87aee27e2bd33)))))
(br 135
(br 151
(k 8 25 0x1490951671dc3357705327c318c92d62ecaea7e6ccd19270e62ba61861a7611650d4b3060ab0bf26659c7b1162c449caf2542f8939aa2864ed3f2c214e56a9a0f64ed570bf29a55c3996f1422ecad8c35cc27c1ec4d14e2b937099902266559592964dcb58cb9372dea185711359c31e4d53329a52c6f18a0a66a84097616129cc30ab17744c5f8752e615c0ec7b1863984091614b4ccad9673661e4b78bb26e564b59a315a50c9f25c4cc4e85589510c254c32262142542887d0ca2fc578bb2c26949690212a3246f06f314c1)
(k 8 31 0x4fcb58254b589f99a5f98616749c538e613e2ac831275cc24e53a262968c8afa421294fd2d09752409fb266cca698b0fe5fc1589f2ac399672c64b9492962845d8a72a22bd370af93e2fd1b13760c60d570a750c30d6f0a727e0ce6091319a1cc579734cc2c24fd5f56c45832e94aaa2aa9a9732b2266ad94928612e3345fa5a2b6908c78c615a2c432895186564969492864d46a94e0f64d4b5b0e0952b2aa8aa93a1b42556519a3149a8d506355cb987326693863c9392a544508ad30a52cbc96115b554594d51162929a827a665cd4d0948608c365c2752d19a1b4bbac25444a93530e524585572425353f09495a09f53466a4e484898c34dd3b))
(br 95
(br 102
(k 6 19 0x4aa4e264aa98f2920951ec499351564ec1ec6707b1a53f0f2246508510be132124498792b22bc9d851146126508590ce5542b92e5944fc558ee10e408c3)
(br 97
(k 5 16 0x1421ec9507725cba9221448d8a88d51642f8630da27c554af0851924c867)
(k 8 26 0xd516b06614e2bc4394b07b44c44d3d26628d3f29a2d66095a12e2b84390a0b7a4622c9995a5b4508950de28d630af10e0af0fe22c7b18261cad2ca28d5506d0e65582663d95a28c608a115d2ac670d5204554518991421cc3048b18c1cc999650fa14412a9186111e2443e84c9163d8568da0f62b4871566481352f15a304bb19b11304f4ec438c907f2acad10a2ec9313516f4bc60c25c870be9984594e2acb593e16148c4297f1215345bd432d628ca583d92e192498ab13e0fe1461fc8994e13e4b98d15e66d2f12f2ecaaa52142276648630a327c2c4399262bc1ccab05589f2541923d87f4ec2556b0951f448cc119c142a686326a0febc8a32662141dca68349924984fd3b11404e9186d2c40d23d90e1351dcab2f613525c9f09a9255ad2f0a6a6a27caa89d9563053d2b427ab593f2ce1aab094318d4bc255a10c112e4f8af4a424c2649f2ed27)))
(br 147
(k 8 29 0x1664ccb88ac8d089111e26a4ea5e5f55b16126a6556904888315a5f4c532abb899abe6245fd4d1436146084e93209f2b4a1aaa0ee2e8508508ad21c21c97a6a28cc2a462aa2b65649a8712aa304949925356503ca7631a97a4a0ea5881224eae20861fc4e98924264925132534aa89792e304589860c50773245093a164ac9252ac25a2689f2045cc5992512e0ee4f93d12325e4ecad12f13e6092a186204588ab25e1b4cd12f09504792a26a9799225e254c54f425497a462fa324b2850a5e8c8aa94d1642442e8591262ca3147729ab084cd192ee16c24d5f25e4f82684f9353158512f12a928464952142547d19a14625c2c8672762543d8811666a84a83393b07b1622552314631443a7e18c4f8572662bc1dccf8a30c65349aa5e5694e10e0be27c29c4c9661d52f1022c41a8831265d96b)
(k 7 21 0xb782ba3ba865344586d26e3045999212a40848a4a12e5fd35062ade918315351423043095d246968a68e60ea246379760f624a52d350b313f302ad94d1820da9b87f3244d4bb13f48c48c1cc9b90e9695a15a5745cd710ea0963b8439761322ec5592e31a5bc9196555c2b4b8953186a58811972c254c9e9431462ec9f5642544b8990d21e42584c8a30f23a8770661342188f0be2742c81b8da0de408b11862accd)))))
(br 144
(br 130
(k 7 24 0x4e892919266254b896d53429c4bb2613b27d8509993e51555133176b189799230a3285d91b12a32429d1956c255730aa8c52924b51f28610c498a353c13e4b906192ab84957d15e4b4b688fa5e9b8a68cd24a3b8a4864a329189b86493a314368850fa25c494bf855aaa4dc6293e276b18cd176938a689f14f4ec4b8831262329191615730419cb79571b4968cd0f611eaa92312e514bf)
(br 102
(k 7 22 0x6189a9564dc42c236195192ca524bca5e4944c8a9aaa49c5887b27a30c254ab2bc49c5d91e09549d63040a464bc9291b41c0e61ec9511e5f45389720e5f82aaa6857c97a9a8c93b2164a90722225ec584aa6a6449b8a4a5a5f50f)
(br 95
(k 4 8 0x1944954512a1121ecab0da41c9191b)
(br 98
(k 8 24 0x14e2bc22c8c9792a22746b45291b27e59d0727625e8f84599214e9295a4f4295550ce49c57c9394f24c23e529072c649c6d08742c21c9190630c5584e897a0e4d4368af12e4a8b69550934b50f12512f292968931925b48d852949232a09550a5444575951932229e85294e2662ac8daca2aa296a0854d55514515193060deaf82b8993250710f26621455a162a625a9b94527a9a85552d30a5749b8451922ecca89fa7a214529354a447ca090726e76c619992b229c494ae97f4d49790b49c9f)
(k 8 29 0x5149f5548893514e48c9d88b25e12f116568c312621cc99810fa52c1cd330b325c428a9aaa25e9f99b0ad58c2b4ab11e46c4084785290b25e5591b1868788785387b10e42cad10a5f4534811371f483a4e0a99374bcaf21e2a69a88523649c478932ec13c5d8492ba20e978ab21e23c938558a54d4618c6825cab58c47a7612729487a1646c9f49443c9d08392d4bc87847d2f2ac27d7d13a24c8591b08d92a2746495e4a4a084b52f156614a68854d56d025a8893e14529a56a7692813e8f8c9494ab17630caa92913a5053d)))))
(br 89
(br 131
(k 8 26 0xde20452a5e4cc53a7e3244e8931861869e96310624a24a2d697892a96294ac8b126e9f83695e0fe274a31254f48d93e27e13e6a91110e4f494aaa1aa9189294914e46c5552333425c6349f90e1929786d29a46c408a58f610e39891afe2c4634aa99a1264bd710aba3eb18578cd4ec1ec9d11b18c46c4196312e1d4c30952664bc4a4c923224c5287918146c5888127c12e4392507901507a1444e9411331e48c88fb224b95d14a24cc18b127c6687309f1ecb78c324655c8d8a735553)
(br 143
(br 159
(k 7 21 0x8716421c5693d0fa4946186d2963284f9024ec3151312325427a56879226294ab04ba4a2bd4d09f46c44c9d11e07927c5648892a2941fc6f06d2ac5dd1b17642c9191335446c539622aa15e9194d27a23cb18631862accd)
(k 8 26 0x21c65125224bb14210e8c840a7a2542b88f0da27456813a829021b45694b09f2963545682b49f224c6a222825b4be99731a4f4968815644b4ac98648c8592e15a2545288f08f4b44e88109d4145ad6f13320a3389696f5dc27c3050511e5dd3b24610e3d8438e625a5c44a98d2fa23c4095928a5044e98120a3157b0c929c2944f8ad30a5049197626e8595e26652c858c32c618c5599a0bb0d527c4089d1622852d1561768593b08f17612ab685d94e4ecb5a0a25aaa85d9332c221c508915342c261cb5a5a4cca59854944ec5290b11e2544e84f8870d52ec971f44bc3ea7a0af554cd0af48c14d414971765ac66ac6a484bc2fe8599a23c4e881296244619492ce1bc9e95e282aa8ab24658c6a93355c12f54c408972c60e65290e1026686713a23c9d8578f64582bc21c5792a08727ca513a13e568731aa23c668ab54d1b14d19a42d27))
(k 8 31 0x2950508d95a040a5a9294f26e144ac89bafe29e4f59b13d414495352e209294aa9a3246d2f12515aaa8978aaa0a4e866cbb524af08884bd2d2945388b25213549c3c89a5791b1465b43482bcbb4f430c9d0c613a3d96309a90e5144e93d276568568de0da244b8856a4e30c8590528a6489308da5e524828750f64b44986f1062244e93e2645598a18a155494af04191b49cb7a0a24c950a510b25e5791e13e494828fa10e06523248c2ed1b24a5bc9fa5e524418811375544e88f0ad4ec3389f98613a8595e24c559633341762d8ab35421625a10e1e44a8ca4952f0bb4fc4fc3b8a128a4d4aa8830d25344887924a9484bc870de398509020954bd0511e022491a6e93891314c32bc3e80ee4fa5e25eb592310244c668832c64e8ab12635497)))
(br 154
(br 169
(k 4 12 0x2665ec8d99b2963245d95714e1cc918cd)
(br 79
(k 8 18 0x1165690508b1b42b48d98319c24e8295d2bc2aa92a6e1aa49d2d0b12ec9486a8f625a2b4948bb27a2ac4bd3725c4149e93a1aa0929aa2b4890a24a4509490f624d2729c46c49d25126464a50978ad17660caf12746ca19751322142ad2528a3542bd292324ecc506aa760830ceaf93b254524a18534bc13c4a9262ec0de6a97d10223c8d92914213c559860ad28449456aaaac8295552322844e94925e588278b14b435446d191e41aa2551924a30ca491b2fd0f)
(br 130
(k 3 6 0x1b45589d12e25e53875)
(br 100
(k 4 9 0xc51162144091b28a23c4e86d)
(k 8 32 0x878af89f9432c65dc57d1343ca78bf0bf18c2be8794a559452520ab29c7b23628c458539262ae10f2aca72ce22c2ac790ca1aa4086a93a2845282ac56a6628c8992e12ea793d2ca28694853a6e26e379454ec0e65586313228c4a49314ab5853825cd523624caa8a328a5f8fe0539872ee8c9251254dc4894935429a6aa4e4a45095b28a46c2e86a8da4f43b8a330c14222c5197e09f9569d85b0e25389328a46c9b9410ab5ac6701dc93af25450f1861cc458992aa25c3f92913a56c528a311929c9e91e023244b46534b487b14a27442a5e5149b95a438232568912ba194d503da32d2848a8228415a6aaaa4f46189d2c4156668c30d6574aa85d13a1869b93d14621c9489b95a5149d95e0bc8b58cd49ca195713a21c9b95a295552922844cd1911b4bd2309f8ab30c6a8a51431aa5652f10f4ecad88b0fe28c25ca70c64f4918990f624c4398a10f19a579431264ec8306195e1ec498628874bc75)))))
(k 8 29 0x24a2143a89315d2943da52464aa95a2ba5584ea7a14a188928da56447d112825c4a489518615e47ca296d14e214ae94912608747c59d0708524a64a522521691914b43c43c8f8a310a5acab0c912693849d2d23eac858cab504c51071565f85284a94916d4bc87883a4a6297146c28c299020812662ad252ce24c4e95928230d4d12721e4783d8a5a0e2b24b8511761e48c93b0bb2c42c52f1021bc25cab1330ab4bd0f10724cb3897a86126af85394349c11116c558510ce5384f30c5184c86f13b25a4989d94d2aa2ac4389531e57d3312f1463189dac624a464949112ba24cc32fcd512f12d30c3c93314624c588bf10223d0b)))))
(br 97
(br 95
(br 134
(br 131
(k 8 30 0x534c925e9d94304a94d4ecb584d4f4ba853ad217c29a5397f1aa2144f57909525e1ad251265ad3f0a325ea284a92b5bc4956d1255242555513d18f276a69552da5aca2a321265bc970a1881276538431922bc5bd8d2e65acb196708d1aa359772322dec18979251aa3157909e14e4f8571264acaaa1e2aa534b08c519a51551024a538b113e878b328a9789d9462fab192b2a212a9e86950f465470428a312e5549393e21e244aa88d0f65849594e2fa9282c8ca2cc314af1a520411e13c4987b43c9f93d2864acb184ab0e2bc438b32841224a92b2c42cc28c9524e1b4309929489e897a7e232a695512b5144489919152492a4246c55428653a4e4ac4a4a2ac62cc8d8b18a751d23)
(br 151
(k 8 25 0x16f0971021bc9a9830ce4f88f23610c9e8a68284cd16f25c574a30ca29c9192d31e6ac8984bae69f8918e63565ccc59132f62cc8d8a124453460ca112e50cb591312d494918509229384f8970a149453a960ee1423149f17a08623c488cd14259848af62c45589f89f246538284670e62c9675dd470a70a728c428d627e19c4fc5998a3347f0670671321946a94b32211a909191424953f1665dc39a5617a33459ca692528c8d84b2bc0954fc4c9465dc4d52307b16c33861081234328a592224e3984887b46c1dc510992cc4f8254b323c2543f8af1b4c90a704c8fe214952ea0fe2c92518a1ac6486709725a23440949136534bd0a7244354510671b45344a88d12250817c8506951c52c358da6ac9f0538a692e6a8e6099254b108927e11c52c7f46c13e509832f61cc8984312a1b4558b1256bb84a95e27e1325394d09949c234970954ac949770d62f47b14d15e2c44f92b23d0f)
(br 135
(k 7 25 0x53525092aee2c56b12532624cc185f2ea46c46d69192264951272cebf91319711b19aa3a7e0be1026aa3229c49c7b09f93e0fe1424a8d51623242acbd15e1ed2514e60c899274a429aa39775249089aa5a2369583148558425c49d4d4ec4d543)
(k 8 32 0x35458ca70f621c508b122650c1251a4912766044c94b29a1bc494850f61ac1082f11a192a18649021aa3389d99a252b68a38c619a25cbd14361ca314712c29c6a88511e2346286d12225c354b3123534588fe09111a2556732e61c438972bc59c6aca59652264f4469492daa39212568d84a4b195150ccb94d2de51c9d96b11e19a3f86d10e2468d8971642bc44caa8af1924ac915dc276a38b32ee5bc2445e92e21c358a727c2f4268c0a364ac524c52d609919c4fca112e2c4214969221422449a98a92852535256b88a693516458c8d09924aaa846cb492223cbc9211ad5249e8a3126164c891911a24aaa8992541569d8a718a1dcbb88d9664f4b488d0da648a6a8618a16329a9f84d354968a6aaa5bc51d433022f26496b48c2f29f9212e22ccb08c92868986a8144d529d2909f98a26a2ccd511a14625c950b34a45391b27d27))))
(br 94
(br 98
(k 7 24 0x20ea396f2b624c9e911041c57214a59461224b84b8760769795711b2cc27ca711b2bc1ec428e609b4ac650af47c46c9296149c525710215254a50f0928f648c2590f166558559114b44fc12e4f9130f60bca315629c8c91b0ce06d4fd2b07b0da9283ca3e0691561cc3ca6a2449697743c0da19d2706a1a48f92b0861e43990f13644c9191213e8384f8952ccd5)
(br 140
(k 7 24 0xa311e46c28c4792b21e29cae8974d443c6719a4b44fc598878730f648c2e92a1a4ab92725a5249586711a0d44084d08104f842234c69125b48992d2565142694e26c519aa19a2bc1cc7b13e2465188f0ce55810a5387b15e23d4d2b628c558a68a328242cad8af2962f8b324623648887aca1aa838a5a8a25c5353d107574958b208927c27c495272daa389115624a8d8af14d28d61)
(k 8 21 0x910a309f224369aa122a388119a12283827c9511f5d42452f312154b29454f44d52b13d2bc0e64a90a1aa3284a96f43c27ac382715e5141e86906a3384f54558425643d494b462c5794d12e5d4908671474d42897d25a8882445387b126254a581e93e0ce8d873256236878ab12b28a2ac4b8952bc3544292325e2ac3d91b0e68f9122c446c8f85d0f64ac8783d0e623c538ab15b20e0b68d94d24610c2987b24e6943984496621e5392b25458819c2521e4a4488970da054224452c2578f21662ac5389b08125c26c850a21a44a82ad7d20e87887962328c88208732c649da928d25)))
(br 106
(k 8 29 0x21e4ac9190712e2929f824e494974d4a68a328a414b095523e29a2683384b90524e4ac6d09a0bebe84bac243c245250255251c4428592c23c8629469f851caa92502a2441c86f4fc5104954d43ca2892a360da4ba0e1321c4628ae86d234234510f49f0fe11a10a4f89729c27e2c92509656c838971222e81c8a326a2c224ea1824471112aa89fa9212e8f844a566289fa9a1343ca5a12527ca49692fa584338910ca4b43690203c86910e1c42588f12626c559454fc1a8432542e8730f648c204971274ac3b86733a5f49687f4640e2194970791121a43194b10e5f42686f1561ec4d893314ae8b6a3615425c4387b1321a4409450ca414218612aa4a8730fe4642c96603d94e5944c9250f21b448d2b24e4a8972c25244682105e26c3b8810ce28ccd)
(k 8 27 0x1221644494d2fe5c41561cc9f92a6488d16f574aa97d0a3236a2846a4225c4ac938af1661462cc3b95612a4489708d9664883f932214be98a08f92a27a6488d46ca1839a5e25ca38488972146d0ce0c52ac59c494c514d49cb5888a7a2251b0f225c9f06285391a4f92506d11a9585d584256ab9712c65549397d0ce25c488888993146509392a24e3f86715e2345189723c51c52c444b35152d12d13546d0f10216643c648a084951b2ee23cb387f4fc4bc7708e56c4fc8711f48c4482d92b2cc5389a92f49c2ad5512e4a8928b319c19d610b35f4cd05b5455044292f2ba28a9295529212a4797d29a4449d8478b320419a46ca09192925988f5850713f0da1660f628c3f95b25e2cc938971274849506d19cba84aa229e97d08d21408d25d6d21ecc89f89a61443ca193d4d42ccaa851a7a2bc9390f26aae8488a34b529))))
(br 131
(br 134
(br 141
(k 2 2 0x324af)
(br 145
(k 5 10 0x564b392f16628451449c9128656c4ad29050c955bcb399f554af13758c4d947)
(br 148
(k 8 25 0x1ac46ade6244797529a4945bca692a09e4382784b27c308b117a12a21c4f96611eb18565631025ac9719b2c62be4ec9796113e5383252f276bf9370c92cc5884a9062c25747508f674c684fb1229a5e98549c15d16228c9714e9f8610e6694bda8e13a494194579921d4a3aaa2c601ccae89d3244886512e4a94e938af17a5f43688d30429c27c4994728c328671825d429d2116214e4184eaaa4ac8503724892e11a95a7e24c4195513e4d8358c11630bd5d4ca8c12ca25e9f8aea766145652b12f324b092129caa85393a142b38b396b28e15e4a9650954eca889fa42628368134a704b2843287b1824a81b4a11ccbe9628785446045eab225c9384f8c62c63b812aaca1e51d3f29c1d4b32ce26cd5)
(br 151
(k 8 27 0x952d25148c9750a1494af0ce2f46a8c098a18a1924a8d524aae88cb2614e0a33242897f2924646a8654fccd10a02856f13a234478b319a9595e4647512521c4949e87310a464910b49464f862ae218a27cd88b7ab2192909431654641cc518b32762bd4d1654f5270c55ac2cc5393f25c0a34949714e564bd92b51c51c649190d654c9b1730ba8815bc6b55f2ce6ac23d4716f5acb9a921655653f1492bc494b789d6c4525371654ec29c594b598f2ce49cb6ade6049f997192a18538539425e4c88c92d2b08928bd3145d42885bc954943a8c516f4843689f0a7192bc96b57429c5954746449583007329cb6a8618444aca10c489020e64b8a48ba14e378508a21b450c9f0ce5642557513209e9289b8a12c45d4c909d2bd4d0489691a551caf96119a174ac84c8e611aae9910a2194a73550f)
(k 7 23 0x2564a95b2fa27c28e9289f2aa694a195f0e6b384da9a4dc495591825c4c19870ad93f49429d792ce2bc63d551492aa5989f16553418abcb06938a6a1e2fa5e4aaa3224a27d750db9594fd4514d19aa88b28a309f15e28c49d5f5544d89398a24e4b9472ea5153d)))))
(br 106
(k 7 24 0x9304313a59cb18b182992f2f4c995b1264f862ab2234495270ba4b8730a693e538592ea0972f491106123524bd8c9aa6464b387313a4fd570928a298a4fa361114fd5513f25e2644a91f0ee21c2c87524e444276a49530e64955533424a93a56256334979191195342f49f1321e4368c12ea59d0f)
(br 166
(k 6 24 0x16623214e6684944089529c890972cc9b8929192ea2d97a4a419d3d0972442cc7310f3243351b1195142546695e24a4449486113a5145789727c2444f93d28c4c89e96212a38859947554324a1)
(br 170
(k 6 24 0x14e13b314b192711a26e4f8c14ac314870ca256a288f13618a4b92323251c2555313b22223c93a7e166408a9a4a2c4a490f)
(br 146
(k 8 22 0x19d3f25e26e57447a1e13f51c9109128c29d2b2f44c89b93b27e4ac488a32c45089f8951b421e4095e16158c4c8b11425bc6497d49c55c5bccd95f4fcb185e93f09544458a1e46455c57a76256938599922565199a21e23c598a992a26e4b8a31422bc9f05799a06694e5791f28e524b32fa1d4428a324e398166bf89fac6136518c52f426832a9217a958991421cd452360ce10a5195d1061cc578b2a1e18adc85e93e0c51e46d13d5f45f4c10851c4588a11929485249f887a8e21e49823caf4ac4ac9524e28c3a97a2c4368911321cc29ca12362e8428888f224e649a50855f48c85e90246d21)
(k 8 24 0x32a8a0af23c2f49728e2342e8990ee21c5189f04f97a49c3d8990e21742583d0e65392a2366489d92f4653d0a289493a1d43297a4dc8d92719212718127cb79294f48da5613e29d5309f34a1e48f9572a6324b792912e49c9192f4842ce9596f28a2f44b97f0921943d95e12eb889d84aa5636829ca99852ce9e838a4203315e4dd3d30a0749d8752a25048c92a264b313d18959cab94326e1743a97d2a24ec585412a61248c92309d4844a5755744ac8899a43cc508d97d2c21464fcaea7643c3a8852464bcbd52406295e95927236504ce85d4f4429792925d4b091913e43ca1))))))
(br 135
(br 98
(k 7 28 0x9725e52cbd4649b92d24e9a84d48c93e8686523e5b49497309f5842244b976176aa85d8fe2e625ca711944c9584a84f8bb1192f53f0e60bd5dc8692d14e5846492925626cab0a71122e826c4490a334648ce42d250868ab5a49491f2ce8d8b699d3226149489fa4a47c4b5610a74ac66864a4225aaaa2214e50829d3f25a5dc328910f21cc2e8cd13a2ac21c9706a10c9904493e584af)
(br 83
(br 136
(k 4 13 0x3c92d192264b687119a27e9596911a5843289d)
(br 106
(k 7 25 0x12525425412acc8ab05725c61c7b2ea20cda97d2ca8c8914d41ed2b0ba2343284189288c943534c19812e219cab9372262e297927256594ac9514d4a09752f426a4494157428e4bcba91f256205194b40850a29789f2cab488d1265f4aa93b12f0a69125d4aa94315f51d3511a20c60a3257451d5912f5bca884f96f3165b4bf95d2b21ecaa9130e23049fa5a1354bd2b0aa8ca9288c9256150d0892324942e89d2ba334a0ac213f49529)
(k 8 27 0x4653f2ea13f46409fa6aa9a322c41a84d4851942696f2f41952912f4ad2513f3244889f93a58426c9f1191951a917b3022ecbaa32b29252fa5542552913b6145552b4344a55914d174ab832ac2504c104dd3504d84aa32608a6a6a324ae9292ea3350d2b25852f5a409513a8694d23ca11251253052d08519a304a699725a274b097312e4c85342be2ac90965316524ac9511476953521a47cb7a4a0d49693b185304305750855a4bd1320ba2a84bd430a6a1a61448a4a143555370f206089f0de2f50d19a97ad2032a5ea48795bc5589d2544bd412240854fc6492b23c8d)))
(k 8 31 0x2ea11212e2ac97a7e928214973044646713e5e8910f21ec468c912f274494b103d8892f51b0cd4ac10a12e928929825d44398511a1ec891629084652519a10c498b1254388a126c26c990955543f84b95e584494978cd0ea06712f25cbd192244a89291624789913e49c4bc2144f9824dc239272ee5548d06d10a2044f9291325549d0b11fc2f40c2479762c4368832ee4382f44390a3242e89d0d62c42846d1325542aa9a1622645585cc972565092a06d23c15c972bc1824b8af1ec4dc12eb29826143a9552ee4ac9a8af24e9da1a09697a2ac32a4a888d5)))
(br 143
(br 102
(k 6 28 0x11e24a0ca969632da4ec46485354938af2ae5392113a4ac9e97a1c4368a11322544fd111021aaaa91b0a73243a8c5)
(br 87
(k 6 22 0x2f427a979552ea5984ac4a93f2fe8883dae227abe9230ba5244acbd0ea628bb1112aaa6847a4a2c4444c912f4b44944144153d1924b4329666084f8c90ee4b4469321324bca1)
(br 80
(k 2 3 0x20a5d92b)
(br 74
(k 7 25 0xa64fa0a21c0bd1020e41e96d14c97106194b99aa5989910a4840d527c9e92510a4b89924e6282cd3d23c49c7b2ae27e1cd2b0cb9aa9785e91125e4149b8c50ee2246488d46c2cc6492118a264ab87b0ca2145588d13a2f49593623627e6a86a92e20a5ac4287b25e5d49092528a1744693d5242cc6a8750ee4642e8850f6234c510e2d8b1)
(k 8 25 0x9b18a4f414e44932242979570f620a1e43d8630ba1d49e87723c10a4f92e3244e86d0ca0c506b12510e24a32a5e53853a3212e9f9760f2ab8182b788d13a1d448a5e55c730bb49c24262ad624229892a7a13f4944481948c94e6a8751222741e44d22211925e5346089d25653a7a1b48f092a4e3d97a1112ec4e92b2d22429795711e3248c87b2465344d8c120a3880a65d93e18ab586d0ee1ec4e92f16c214b10628912342a8850ea1125e92709e2743687346c18a2325e92e1ec6a93f01c9aa4444e859089304355191021e4275210870f21342c93d09e46c4897a23c9f19210229d2b2cc2cc13a4444c8538964fa0a3249e88d04f20a4a4268731222344e8830ab56c4385330a0da6a8a71591aa1d46496648c3c85d0f66288111e2c47f)))))
(br 77
(k 1 0 0x0)
(br 141
(k 6 20 0x12f28228c869112b621ab892911909f28c88a6a24e91848a9a2c42ccc928a26a9284a93224e4d4a690512b2545994212b246939352a6524c189317a5349089533411e4097627a434c1)
(br 93
(k 8 31 0x2243285d49c18a3b8852864844385f2a2554a59452ea494a994d26a4dc478438972644fa1a4f4468c929c3a8b10a733415e0f24345794526e9a8630be54c1355252725c16c399610c650c4ba8e0d663cc108915ea0893a52314a713528c1aa978c525251c29d370e61ac558792a613c959450be49523025e449aa12e5196b49c3287924a112a3857a6e13c2f88f1dc1aa14e97a4e54c9496b28e42c338a3246438929060919415252718a57c49d3727a20cba945182468930d510a4f8751222c4bd1254440970aa1cc488512ea534a29230ea868c54bc51877081214a1)
(br 96
(k 8 27 0x27e4bc9511e264aa8c91221d404d5bcac9294ac2144f43249d156204b09474ac494978a19472fa9e89db0a256b08a4a4686886a5a938868af28a4b4bd0868bd4bca39631564b4134d513a4dd3f12520a4f4830b61262f44f92113a4f42e8410fe414670952564142085917a5184a84b03292a4f4354bd07343463d2f09525e57882a469384aa8e1068985b1464494e1464f4898b113a1149088528a554122355272544f87520a4b88682929785d25a214b19672962c4be95d2424f4a703994e51c9e8a312e58c9f15f2c25349697f20c20d550a750451d230d541453429d0d2d6574919052542cc50c95244126484a73243aa4e8c88d)
(br 75
(k 7 30 0x27e9296729644c4c87f0f61c4a19711622844e8af1225543684511a13f334319552ce52cd50bd28c82829c6a8a10e21ec518592d68690517a2343689d19a4aa4e48488823d2f1d42649f09792527e1ecb196b4342ccb18ce2c651d372a610a5e8630da484aa9110ea27cc5)
(k 8 25 0x24a0f24f92b1021fc898871424484ea0a55427c951bb1ec19ca311a0850fe5345589514656cbea8e1eccd02f52526a4dc6755c4ac1049f50c2744bc20892a0a4dc95032a1a5f49b8a12644f88d0a26483b92b166628524b31322ce62922091314ab8cd20a13a5985192a2f5230650378ce28e4e91213c598958a20ceaa83b8e21ec9283398a25420a338e61323f84a824a4a8fe4493e0868fe57c3986725a1dc89244d50b30fe41840840a561124a88311a274828510da27c246534a126425495aae29a5984fca59414ac4f97a0ee4444fcbd25a1444ad052b65340651029591e59814e5e89d12519c48a56114828871ec5887513e2560712d295a220ce3d89aa321469198a03c9664e88d0a731a5dc369712ce534ab88719a1d4952641462649513a55c42ccd2b65345988725a3144894218a48cc490b2a2334b294d20a4f45596f252494508b309f2652710d0d619a5391920a4848884f98a2ccc94bcaf))))))))))
(br 95
(br 134
(br 151
(br 52
(br 137
(k 6 15 0x598c90928c959451d354fc4489aad227aae8b08b226a48859a521274a46493d3045752310f2862049aa5a1274b571)
(br 146
(k 8 34 0x6f4bd2444f857c2ae59a662acba8870ae484bb8b2a0e4a84d57928a629431472ae50c9990770419a26ac248cc90da0f23e8a69aa2c46089910a19a18a648d512e3044287a11e3045889910a12e25860922328648bd2ca2c4a68a2286694909812be5d4a295d0a24d4a6b9a14d3243696519a2642104aa9620e3992314b5746a92712e2c46089910a14410935302dc8b58c92ce4fca199130255c9a89f1465743694d2b41cc5788b1462448793328a2042b5474b45d4b094d147146d28654a4304342b0a5a6e49a98129a14489)
(k 8 30 0x2641948d0fa2c428cd505d5746681989907a1b4468b58672143188708616c3f89721e26c4092309117a59844a561943e89195e10e6a844887a8e2444c95609643cb107b0854accd17c5143149111e1f4669922b44648d92128a534335bf11b64c9489b0a317c20e5189b0c65149486d10e59c57b06156a18535471922bd230671322143192322c2524593f16625c910f620e55c5591b4ac2cc2cd47116b7837a761568784094728643c9393e13e49ca785927a116bb8a3a7e324838b8a4643c4684696d2861e422cc92764f442a9a4a451d9114d48448d454cc9513b20e15a1cc4092b0ca1f4428af1622244c87f1ec4fc9118315c2588716543c3248b18215a4f8ab0a318c43d4714713f2969a9570895345352924241ca28a3945584484a299227e9ea661324b8534c9085514958d515a15f4acb3a7e2f29a8cd1474b44fd4348ca7)))
(br 195
(br 85
(k 7 25 0x2b47b12a10cbd96b28e44c102519120fe2449996613e1ba4e12719c2b58121c9581fcb48c246d570c0a668785691b0ad224959472ba0fe878e607f4fc5199a266224a7099a7e21c398890ad24447aee10f4fc1fc890e64ac8509108d264af04091229a3b8ad2ec086315270952144fccd1331ac244598e6224192b993f1fc23caf1b40a351c771470393152710a2265695714e534908aeb1e64c9d8a2902324c1)
(br 61
(k 8 29 0x15e28c5c4b329621c668ad0ca44c4b887a7e5acab851aca9a93d252166c69ab09223c39825c2f226b788982596659c4f8a326a10ca1ab216944c43c730ce2449f8a30963f856852d5950c62d330e641c608a329c4d446d834ac29c19d3315e1fc63c9a94614e2585e92210a2bcc110714d2f4b312e1193049f060a1e899022665349a94514227c4a93f07759cb584a9790b34cc359692d61dca313329a5dcd59672d22669faae43c09a4aa361664382653f0a341c4f96f21e1cca7083a9a564ae98d2d620e9ea861332542ccc54a426417a5399a60c4692910e8984a8432ce102519433561dc4f8b2a661465389a93f18a4c82cd2527e32828ca744d2704f8b61663f91e14624e5985d286154329132ea2bc309453043343992b20e29c3b89f0c221c5e8c50b20c2469350da1f41fca12b4c9)
(k 8 24 0x354177194992cc5394d1621365e88d09725427e2849b2142cc4c8da1923b859922226166625250fe5a42994b06e484a185b10a29cad0bd1ac0632cd2507d0cc19c31946066c59590bb18a258929930be254c1ad60c653864856946358a7a561660be51a362364cc9f9070333256709518a508354814ec0c62c45083198a23cbb0ce2549088119208ca7833276a185989285d8be4b4d50a23065e84b95a28e4783e8c623428e2f90a24e2664ba0e366438408da1ac5300fc2d8664ed3313518c479071664d8448c102318218cbb2ee4ec83a1e4f8324a316d07241cc984f92a36664cb78470ce46d9b0be15cb32ce2d6958bb943146224608ee28e41c9b01f4392cc5d8a318c27c8d0a30c941c5d8660ae9d81b4912562b43295720e258135070ee25c9285f2e62bc4cc4396613e2593b19a18c4495717a408214c129c2ec50a2617473)))
(br 182
(br 61
(k 7 23 0x24a4d49f2ba2bc5dd4b17f594ab97314e14329d2b09f296c18aeb1a2baac91b226266948a1883ae6514a68972264cd6f0812b24fc8d14b07d5a429cbba7e27eb98b291369c63d5715941d0f053a1e5c4b78c793525cc188789941ccd1835ac5142f52503d0e64a85e89a5ac89857a5217953581107574668a68994d412a4c8bd1942bc8391e0e629cae861304c9)
(br 85
(k 6 15 0x27c64c8c95d5e41cd211422ba438c908553446da515728c4ccb30b3182355810b32f411351c4cd0f1922ec428a34fccd)
(k 8 25 0x2ec25c339aa28464a660ce24a47899976266264d5142598c08bb60c18c338a121460c4fc57ace51c83a8614e19cb589b08b284479830da8786342eca6a8e324a786617a318a79662669a81c92e2663544a8b31450a1254812422de649353025744cd9366cac84cc6303e6dc6494f10e4d41b89752c5bd2b0cd8ce25c3194621e5dd6b10f0a5a6a3196b2561765bcc592b26659895b2632451a7e20e10f50cc5a8e25814259a8e60c51a364f85d84890f35442a260a3ae64d89f1450318332ecc10a341cb895709b19c9aa6646c3f8cd95e53c41c87022ca6a662c4409b7304508a30fe20e5791b06355c438e61461cc2f8a610766c430458b797628d330a61fc2449595e53c9a88760c1cc26c9f1921fc6d0bb12c2ec9fad61162bc3f8672ba1f43984f85187f51c28cc911621c95067125314bb11b17658851cd511b27cbd05192a668a12cc1252d25993525221448a8e53cb88a744c6f)))
(br 26
(br 221
(k 7 17 0xbc9332462cc4084899219239833aca3d859a8e0f60ce9f89fa1e48c19cb32ac0b61fc7b2fe23ca38b30993244d25628e8d82f52512a2b44795e18a62c4d8af19a2645997607729c3690719219c3247b0b61fc5988f0a728e52cb88772ce2e23f92a0f21fc468a7176214489192ce2bc558e61662ed2b0910af3243185397623c9b09546c6f)
(br 208
(k 7 21 0x13f24e3349528c4892510a25c28c569324d41dcb10c91b417c92935162578838c907f49cb30950e625c9a8852047b06751c51c534a1a1e494b884a92232421e3f99a0fe9589395e28c44d1b1025589288119a2bc6489b13217c4b8b31225d85384889f9924a84d8da18c4ac648ee0a7204bb04a8be598598990a32543687d10a9284fc28d2b28e4a91b1763385d99a28e29c6684aace568b795d2d24b49493b44c6f)
(k 8 26 0x10233851a5615a29a0a75949a89b15e4a49e9334fca286d32460c9109718c1ac27ea194e43c8d9354ac4ac998e624e4f49495d29e244c1a2620e49c5acad48c4ac5889121e3f83f893a66598f6132204bb14322648c9399728e2ec51cb312c27e959471021b41b9270c62363f883b0615a60849d4725a4852306095a998a3a2611a5d85d8770bb1021cc9386751cb314d0a3254669690fa1b4608ad26a514469210a34a4166998e60a749d3d18314e9584a92746c4fc93a2611a5d992378325270c9032a38ad1271ec4293b0c93346082f08f1275dc4c9660ad2f64ac670fe5386097655851c5592a4b4a78b114d2b45d9331474f45992b2c24d519)))
(br 208
(br 13
(br 131
(k 6 14 0x27c19a2089f1363d94728c5884a87d18a514258d52cc27c9707b166568af14b27e958292408ad1aa9997f14e50d0f)
(k 8 23 0x4d49f94529a276a18ad09727e518998a31dc25cacb2227e4cd2507b29c21cb88999921dcc692b15a50d230c113223c3b85989b0e64f8ad11b2ac1386a89f16623c398ad21c1fc4709f14962c6716f25426c5d94e0e6a589287343c48d4314b27e5189284aa9224ab785753f48cac8c12528982f8bb1364b889833a9213e8da9ea384cd470c52cc19cad0d609f4cc8990f1ec5cc9291313f48dab13352c2668783d92ed7887b0621e9585794e18a2662047713218a5988f0b32c43547d01956f355251421aa264cd0770de5acad2ed77062a8e1822049991332427c8d15e18ab884c9252ec165990c521432462aca10a2344b86319448c398ab10a2ec4689f0c653862a1e29a4b5350c93061945d9b51223e8b10b10972cc494a493e164338d294625420451ace24657ca713364c27d0f35443c5d8c933527))
(br 55
(k 8 23 0x6286287d19c4687b0b323c2ec270c10dc4ecad0be0c616ca704f8c94cc1b92a0c209b2ccbb2763f85686a8951165d54706e4eca7a2604d22c256b79666044f8b3b262386499a0c122c4789f29a1ec318a70992cca784ca663b84a8ad0ad264af08b0c12ec2cc5752c2ec2ec668c14fca794d16627ea59461495bca696526a65ca58cd46c1f44a8810c1234328730a30723143f8651762bcb307713e2ccab0b311a3d84c99a29a2cc539130b253c9096136a27e6291919a4a4c949c15e4a9673265e4b09291694cc11abaaca1f4628459aa6346353f12b51451d23183574254408591125a4c8979252464b09491621946a88d0a327d2713f25612a5194e081324b28a733507)
(k 8 28 0x15a49417c3552511a4f892a8a14e9a8228ba18226629c3b94b1020e46311e2bc8792a2422ccc505393521e3194b15a2543f91b15e9585749107712215cbd91b60c908bfa524ccb284fb1a4d48c80d0c54b43e86094e2844b49911b5d42e8ad28c4ac608ad1946688384a8c648c6486115e3148d84095d2969f8578ee09b18c970c914e314a194b29e5dc168652b42b53508dade1463fad61335bc8d90f60c494648c197f3142648db1a24a318928ca4b49aa4e0a6a664a8fa0a750c5184aa4a5149a825073194325335942b42342e9351fc8f09999229d29041d6f2ca194a132a1644c8b095a5e4ba8a4b4a144b49212324b49a8c53347b0314c912a24ea48ad26a3d99712551c948bb44c51c468928ee0bb51cc508d49c2452908d5945a4a6a6a2cc0ee608b313e2c44c9aa0891dc3d8a72544d8194c12040c226c408b34fc28873334ab)))
(k 8 20 0x8113459c9f12e2f44d8998a113e2bc9592a29e276a496612a48c5692b21e838998b34a42ecc186b2462b49590f252bb82cd490bb0c543c2494b2564a49f28a28456a8e0e62542193f0a148c254b32ac10e3987b15643c9d98b2de4a4a7027d3318a3d97328e2242549b0af3344ccd509f2b41ec5107713e4b86092b2ac27eb38bcaae102a38ab48c1e46a8af12e48c4d97a2e62fe99a0e1aa3145683795e14c644990270ee21cab9931ec41caba662acb3494354354568992663b83b8f62542049b17a179494a493b1565983ba5218d13))))))
(br 145
(br 131
(k 8 23 0x17b04f10228e2a209e10ea39164ed3319a4aaaa266d18a8820a8eb38bb8d50f6b08a285083995a28e1a4972ae28ebe9611952442b5a129a9985689128c354518fe16f2ee5695e28e5bcc49512525ec4b4940de21c66853adea387f1aa12c588af1331ec4d0a287b2524887f15e28c5f1330a299313c43922a48998d5312234b88b38ad254669592928d8a69452de28a57993252a182b49992a5bca189309a57cbc92114e2aaa497b49c51c534555472c299899aee4845bcbba5228e3f88716750cd69922de0955543c8a134a64cd098d0ae2f4429431575454518958c4ed812d62ae3198325251d2b)
(br 159
(br 52
(k 7 26 0x55c155644ad19a5e4b4812e4c91b10a20525584574c92321646296b24e55d890b3244624c117a12a4684ad2950c29d350910913046685f44aa4a24a3288d1822acad0ad2a22c856992bb81ed551894945e9351225154d18916f15d5e4ea99f33653d7d3726d404abeaaa2ded69851613324b4aeb2a1645bcd0a562ba4a98115525a998a1a5225a4ad69147544335190912a29a8538ab8dea69aa15d3541955517a2548c94d2362bcb1)
(br 39
(k 8 22 0xa182b84baae24c4d99f17759c5187f49459d4d13317ccb92707b44ca48a70ab2ec25d4714715509559c36885534bb8c52d6182b08aaa862aa10aa6a4228a4a52b04a9826491a11a494a392746c0974945395a50c1b89b06d12a6092709546c2685f0536145e8af11a5245d9620952b45745a4b7a8e3344b9772ce49c2445f09a228bc85e05e2c856855a8e25cb79335342aca70ab1824644a92610208a3b97624e15aa3a2612a524ab9670de44c938938ce31851a560ce082568bb14744c264959561192ed492ccd5)
(k 8 19 0x234972b458579166534cb853ac628a5d833a8e1628d862a4e24e234a315131a6e4c28ad37a07abf92926a2d69684b5474941845da5629a8c9aa08b3545d8a4ac649ccd1590a7574a68cd24e07a49c953241ec2cc4a8a314e58cd50b32c4255770bb25c254c504c9461fc7715c25453413624c66b764a881354264c903291a29a498ab304064a693b0c6115250d511abb88d966067354bd0d54ac2cc2149517a588538c12ae5dc4389715e46c7b06c19a928668f625a2ba929512322b2aa85d8aea4ac785d9660ce66894840976959aa484234c908d2aa2645891928a214908c9534155254b48b12fe5acc28c9232514755215346095a0d519c648ad11a1ecb795744c0829492b50c5fc51cd514749d1b058d4d28a4a99109a2ecb084aa861462f8589822a289828a4a24a28cc90d518249458a8e24a5151b68435)))
(k 7 21 0xa19462bd5509d99251c508871566b45792a2f4bb8b304a8a6a6664410543226aa92d0a712aca95a08d304a48ca14e50c5698a28e8d82b4950952ccb59430da2f4b114d0a895559c8994f254a4a6a179234409762aa1dc524554115475ecb78de1ac5885595a0beb38bd8961563f89707f1551674a4ad09a3d809cab2ec2b42f027aaa4985547b68c1145d8c606f1045d8998c62b4d68932cc4a455d4744cd5)))
(br 157
(br 131
(br 61
(k 8 20 0x2565545d5594a45793f18317ca194923252cab8cd14919a52cd08ad1924f4ab9514cc12928cc184d12e645632ae52c8794957434a95a8a53427c27cd534624c538ad0c9174af9af1554ac14e9498a16329d3f49c2546a9550ae2b46292928a4ac4ac932c22bcb313314632428c6312613e3988b0a625c0e6498962ea488d285e87a1b4314851aa15c498b15e42454505881e992b28fe256614d295d0ce524225793343249992b12223c4a86528a5685998314655d8d0baac69482453355525)
(k 8 23 0xa1051c7f0e65697725628cb2a4a5c46483495e12a3545f0ad2aa4ac649892865449eaae234a484aa3224a166324628ad11a518c1a32214204971591029f85f0a5a8e4c9430cf94649858ca191951c4b18726c09628d4b22c28e9fa564f824d2b43c668648b31671254ac5984f09543c0f25193e498b98a357c4945d0ad12a3f8a487328661cab95f0fe5ccb189612a5344f84f966134a486b2c63785944f8a3494a894925258d3f0534c94ccd38732b25ac25afe9380c4a328e5342b98312718c8c85189f1cc4958f0ce25c3f8959162aea184fa5261c49d0f13613e55c9390f2523353310f29649c9989958ca7))
(br 135
(k 6 16 0x69c7b29c22c9518f55c4fd5d2b22c6a889fa6a1cc5bd431574845d490a9a2de55cb99352d6958a1a92286684628af3165ccda8538f64ccb099112e0f6a497f1a361527)
(br 159
(br 106
(k 7 18 0x1492660bd244494ae93e1641ed5728c1a56304b93e5983ca261464d84b851a8e12c29c9f22c27c4595609510224d25095166a38fe1914944cd472a22928c8a38b362451d292b21469584f8b628e898ce1461fc498ab5ac264a49332fea68204b304e14c259670c66ac3d96f12b58cb99772be2d6498a70b364d27)
(k 8 23 0x1474b4a682aa4a9829395126a1669488cb6a166c88568954ac166609565cc2cca6a9225a4849a8cd25255d33226336314b39570b193ea387f1462fa534a3a660de1743f94d2149a8d699b4a41ecbf957256b284b87d0fe28c4787909f21432b1209722cb10ad0ca264278a329c4084f8c90fe22c49c7b0a325c1fc672c629c2846498a29a4884c8b32ac2aa598ab11428c5d1470c924d131654cc948155790da684509294d429c3388b12e3292a2ca51c2f2b290a514578652561e4514c92f42ca368568f6096498b789314e2641a85128e649331472562b8abb5a2caaa8999814d41b54933525))
(br 85
(k 6 24 0x11e0d6494a384698a2544ccb32be4f8244b31cc5884d49f2243064f9472be574b995127a5ac569492aa23c449435dc182598c6166166488c92861b892b0a4ac2c6598fe146498428730fe538af)
(k 8 24 0x29c55c1cc2ea9a30453a665aca188f0b58e6b79a70a757c5784a92515a64864a561fc256538c904b12e4f8a113213e25c6495a1fc57926093154968b3824cd511e1ac3e93e3044694315a2fa51c3595712659c19cabb1650c53b0609524da735e57469c7f5343549294314e59cbd06b342958d0b3e342af827d7f614a30ad11228c2c64a8a318327c998af06293e2b42585328e23c578ce1acc109f18c59c398da378608182bf92a4f8cd17a13212a264aaa661949586d1422bc3244f98a33435a4f95a23cd5a4a28e28e4b8af2ae0d82040ce6093e998bd11e06c1785b1421323c8cd0c52bc4b9855bc2aa9296117ac48378fe0950fe9289724c1fc4b96203633e998c13261a43188135e12e1792b30a24c51c7f354b3)))))
(br 96
(k 6 15 0x24e43cb293f162184a687d2fa1942b42cc899221566285393e134248815844a813e3697d0a2d48d490a58421469095354588651a91f4268820822b4105551223243e8b10c90a43d8810ca50d25)
(br 154
(k 8 29 0x945543f5352727a524b688732e29cbb852d331ccb4893a524649589b1161122b22fe554a48d527aa699f226938cd11915f46c4f89125a4a49390f4fc4fcbb2ac4fcb312e2fe2fe29646c5daf259c9e9732524b48ca7e69449c970d55a4ce8598a31aa4b49498b2be514b88912d22beaa9af2da4649593d30659ca4ad615567c958c92e660c525252c64f4e49b72daab97504958349c4fd3d2ea59c524d553459cc196d2ee5ccaa9a71735ac68da511b5244951314e29a9384992e14e2ac67125306aba1e24e46c878bb2ea264538c91421555a48d95a17646c4c8c9256314538a15945189384297714255c53a7e5d5253354705fd5f2d655d4d27ea78226494aca7e46cab8733062ecab0cd51c494972564a543)
(k 8 26 0xb49469f8998bbb4a60cbd845ac608b4cc4cc9330e69c4790e50c15a3553319269c3396b11e58d6f2962ed4729e14651cda86d286938838a32be4fd7f1431261cc458f60458ad41cdb9a711e4ac354a32eea38b9ade5ac3f8bb30a0fea695930652c5794349425c2ba43a7e28c2f8bb2962c25552713f4acb314305f27e6a8a734a2c2ae88f0fe22c578bb2da146959252ac05b57341c9394f24c3389b1761732c44f8be0855b4b99672aa5bc588ad4cc16ca7156a397f0f64b495a1e16649513))))))
(br 94
(br 146
(br 135
(k 7 28 0x9792712707b4bcb595625e6a8a896b4d41566a84d25e484b78670f623e458c50ab5243547d0ca26a3989b1b428685b0a26ab392b0a391f2663345392d1266aa7e09313e29c459aa1569f89b17c5785585453f35439a222864cc9a93f2261cc428a715e5244d899a5e4b8a693f0ae24c4d8910fa25c538d5204112a38af2966151b0ad08f24ca68ab1921ec8592f2664ad290b1aba52507)
(br 100
(k 7 25 0x27c254a58088c52c64d4a68410d242c570c23348c95728c2cd1b0e614646d2712327642cae87324e5f4b096f1164083387329c29c458ca10246c4795e2ba1b728d3f15e5843294b2424648da8a24e0432544989b236428af0be0f617c498490e6184288530d62042552f28c1948f0c511e1dc40966558579672464a4a283d93f2ce42c5792919a51c9191646d1f06907b46c3e8730a349c5983491e2bcad)
(br 149
(k 7 21 0x1b915e322444dca7e24e8393502f13e5852f11120e918354918f22041d857156254a309110a52d450a30c249cad040a0e27cab94727e12a6a8853221e810a518f25bc369a515e1a4a29330422446292f13f52c1e8ad4a43129f96524252485933296564585114b40ae10cb19ab1564ccb31cc51d1b)
(br 163
(k 8 26 0x4bd5d01bd273549f31e5f489851a7625e8388b10209f2226a90e2deb189788c9468581aa93a5e28d7b06aa32644968954cc322488ad232a2859949127224ab0a2a5e91827cb58ad41d670791274ec2cc6f2fa18c1b4338960f4428cd08b21c28c930ab14612d230ad15c0845689107a998444b324644cb18cd13621c3192e1262246a9029f8a5822c7915d28c6a8b115a9fa521224a51b08c8da1aa488b11272ac408950d51e455c9395b1222b52f2529a81125992e1f4a588b1222c45587312a2b48da3e1160b10d2be92e4bcdc8cd0971e42b50713f4b465)
(k 8 28 0x9f5ac2b46a86a9332221bc6688514e9f95f4ec8989984f8de464b58acade0dea695b13f1741e5354bc0ad1cd270ce25c8f1021568d897a522764fd571772d621c2cd3b41c09f2d6938a72ee59cc793324255c1753f26a1bc408398348ce558839169d89f88b20eaf8518ab1621a8b5a360794fd292dab1883855a7e4bc650af8c50da0f29482b49a94d58d3325e2045791b4fc839512929182b21b4baafa22c3ca7648cd295f2364b51f12609f25e48d7f2924850b)))))
(br 98
(br 162
(k 7 23 0x4844cc42c919210ba56c4f946256a19610d513432a7e52c4fca3a362465786aae228e46d1f13f2465685684fd2b48c2f8972b652c8f8790b627ca70d515a2143549f28e194a5873236b18958b7a7e256a585692e2442b95d04928c2151b41c0beb089527a29c569a50e65b4a59354442ee55c518f65845782914e25eae857ade244a394b1660f656895876144c9)
(br 131
(k 4 11 0x57cb19472664648f9412764ac88921)
(k 8 26 0xb89aa42c8c86aa9e48d6122615a5598528e25225256a7a0ab50d2113f46c35491897a8e194ce85d1565954908b12329d2b097254112968309561cca391b2a2485110354a713e2bc4b4a30d24a4b18c92ca9f95d5f43550f16127a5257509492e5e4b19612961aa53c6495f22642c4a9794fc4fcb30d55244fd2b2424456d10a33a27e2269394b2926a8af089156568a707b5dc9d887aae0da598a492b48c49c214d50ba28c918e618b21e4ac44b2648ca484294b4649393d4bc2bc244a08c928e5f42ad3d2929390f63452c93a5a2f252d111490d51125e49e8c915a9f8b315e15ec68730a74442aca30f210a6748c8c90e64449560452c9e98129253c8988527648ccc97d5d44bc429571924ac338af29e1cc8796b24651c9da861aa24697aba1431aa9f8b492349d2902f9aa55c909272da6149e88ca9244c4bd432ea14e8786512d2528892e9a89f8a388b5244f48da422151f)))
(br 140
(k 8 27 0x13d0cd10f18b23c854d44f52710e614538534ad9130ad2cc3024a94333644d3f4d422cc9a822ce9191f24e61430a27a9a90f0da2bc3e84a90aa699a8d8972ba0cd46c5690b2cab792d09d9232b65b4c888d35a42ca09493122bd3f12e52c9ea8a12a46ca2a0e11648c6695f25e524428a5a8e1cc25d0f28246cc289d90b13f4bc12d2306d2b439819d4728c2929fafe15a9695b5345148da5612f29a5148d957254224254a692d19c55c6690f4fd470ab92ab5843c9558cc28534954ec0759d0518972543510f27e2684a8a3116568205335244fd131470950d245ab628a91897a569a80f49509f21c3d8932826749d9852be42cad94529ab289d8ad25e43c7d09fa764bc99a0e15a524409332ca43ca392b49cd50919475143e92f028d491161e4c99aa28e4288f0d552c57a9a29ab28539022d64884799a3244b52b2ba46d61)
(br 86
(k 8 24 0xa28a283d8871462261ccca935266979211260f64f92a28e44c971572ea9d81a8da9e8ae86aa7e61432a5a43c428ad91303b27e43cb494d2f21353528a0518f62452f0488f64384395e43c22c852545d44a5352424b41a4d525c4d451d3f24c12e1cc950972149693e15e25c3e8d5156538a592d2265350b5b44ccad87315e46cba88525691857c8d9611621841646721e1047b0da12a4492b12b2bc918972422ce9697f08d12a5386510a5e52708f04593d2769494b23e0f48da8a194208892ea484a697924621507)
(k 8 33 0x27c8b24e51c2cd3d11e234408ab1621cc2c83e9222bd4906a12b224a731226a4283992711ebc85148917c4f51313d57451d1119228c27a1929383d1748992110a1121ec4b93b24232494a6a2b64857921628e49d2311b27a9f88d93e06a41ca2883992888a489e8b32165a52b07a5c4908c906a5d49188547c950505272466a9630d561c4085510a10a58c5109747c2243d127122469211a50ab11b4bd3508a594a4a7a5154d023ca388d2d258d3d12642c5d4a68f648c448970c949c258a4a0e6641e92a5f42569a9aa2363288533412b4f41a9112ca2144854d11b2d29a89ea7e4a90b5b412727c27aa4a5644911122324898a358414d46d3543c1561aa478af29aa491130a0d4b290f2da28d2d)))))
(br 144
(br 130
(k 7 20 0x978772acae9674ac5384f9772ec234a48b110a2542ed1b1943345d9022465c48717758c4b862a4e25e49c304b695628c4391112e2648f05592a2ae8d8af22228c668a71326481624789f18a2156f12712725e958a719a2ec649569288588f92712a55aaa12e2ec399572365e41e95d1924449786529211a42a8a12346c494ab28a4b57d)
(br 102
(k 7 30 0x29e5689794b19219cb1a3643c9d84bc9a92a4ec858a326629c464a7b16a683da220ab4657d2b25444d55d0fa264468bb25a194464969792a258cae92723e194468558e643cc52ca25e2cd490c54ac12a55853a222228f88712e2245da7a27a4082464cc8595a47c3987d11a43c449495355512341c0da9787722228cb38a721613f27642c25e8ca9a47c218b32aa4a89598a2ec4bc2aaa692a24c888432b4ab12e166838871574d525)
(k 8 31 0x23e24a97815625e96a9a25cc888fa8a29a859812f2126b6951096956aca4a28aba896a2223242ade2b2544650534ab42d550d6a769e88f92f62ca08e2a521565b49791a25e514b588f2f24f4a88872ce25caf92725243d3510f46c325072461571669687910a15a9a85707a324c384c93e15a5051b157554234a714121c2869a89a5744b89520e1761765b52f12f27cb187914655c0e6aca3e2149295d07a13e83809e8389f27642c22c4b9234bc4491a494ad09915659827d412ae4bd1b0ab09f1cc9511f3242b4ada6aa28324a0a3653c8f92d2ba25c838da1f44fc9d93510e25ca090713f46d3d12d26a8784a89e93e93825e445452264ac4a9332c646d6d11b4d457d3d2aa2224bd0f24e2464bc93a0e9498a24a2acab933045a4a9f8732a257415659a4e1661569d8c9126215450bb5d48789faaa50424e27e4296d176558b10ae44c3291121e25ca0a6a4a48d907246be881)))
(br 149
(br 89
(k 8 23 0xa2b2a6b44f85789f1cc9990b0b11b44ecab13b49d250929a53244949393d0f25586489a25a3280a42685a494ae92d2caa298a17c0e660a920578e29e9252228d88116d23c2543f8af14624e2551b0892364456128a2ec255674141764952f06e5549d92325a24e55a6a0a34bc28e4582a92627c338aaa161e460a7e0e63691f0ad0da93856a6628a8d838840aba5d8ae899a4a828a3a6a15a2543d0ad125264368388731766084988b0712649a98a126a593312528d2d093a3225a2ba938bb4945f05d8fa0772ec2a91923e19c9da8e1461685887a2549991b20e1b4a589292d49d493542364a83388d92f22c3f9611025591f12325e508aa9460932ad0b1612164482548b1020f29390b25e11624c998da46c3989397612a8f9aa14246c3552341ccd)
(br 74
(br 154
(k 4 14 0x112335692ca4cca39aa4449e91b24a5b447929)
(br 130
(k 7 19 0x51c932ba4ecb18498a396946d2714e28e24a9faae12523693a862ba8889293311a44460aee1161cc9d8a318224aae9aa2765754529e27e85860860a668f842873145236608b7a869788c8bb99307a134bd9552ae11a609632f2ae8992224943696723e9185741e8854fc8c9552821fc4952723e284ce93d0ae23c7d)
(k 8 24 0xc54a4578e62645889f41c9994f15624a64cc593d2220ad4942bade252838928652aa42c7f2969f8b19330931624cc3687d4948594f27e6085793347c42d0f0a189b0be53c5888d51c9795f46c4952708d8a72865bc4490723e49c999771114949d963246554a090b4fccd12320450c6089f25e5049490b2d228c494588af14646c4f94541c8f10f07b41cb694928e23223219a929652de50cac9115544956d0a311451c518b628e83897a1e22285a7e27e36894a660a7146aa8732666084f8a321ea5818d3f21651cb69672c6504d29291435bc8389fa664948c88507a52d4507347c2146693321627e518aa9829388394746cd5)))
(br 79
(k 8 19 0x9f855a4a4a43e90713235a4288f236234538524c120e15d4a48c91f51449d1b2220da9289f8c912541cc69852825544688a28213d5248d0592148889914e1763e8b6927664b89852aab288593b28643c499114b4c505252d236559070fa4a4c29552da6548888f1022156911b11a236628a2844a7a4945b48514e6088d8fa27e4792f0c508c2ac468a318c3147330a2922156923e828a2a6a0931462242aa4a47c8389291b21e5fc49d6325e18c4d4a314e33a8398a25a21e499630f218c4089910a4d4a4862946b685d9272be9983e85520e1e4aa98526a588968b69822344489698a4d51903b9072245387b0da0f4399272b4d5)
(k 8 24 0x11227a51c96862a46609350ad354928a30d5105214524b686a94e5444092923643ca58a12344947d0a5982368a29235a44945156d2b414691a6a15d31492a7a978156338a748cb194b2661b48d99a2ae4981c4a4a4612c4ec8294b1aa3343541c46731e334648bfa169183891f1b49ea8e216b68ab9251465042595f216b191b10b50c28e33a6610c4ec930cd07119c3e89319226ca58851762c4578a117c59c518ad26646c5584b1ec28c5586e10a31419cab0ab3542f94705914f324cd1472ec1265d9620a342c4a5232bc2c6b684f2360dc5591f28e568a38963b81ed23032ab2504b69572224148f9655dc9993d09192612c9996d27aaf8aba8e0bb27655a5e1122b4a30ab0ad48c5099a12f3152910525e244888ab2524f45090253a7e2e62526288d13b354c988119a46c1cd332c60c555d2312347d07))))
(br 131
(k 8 32 0x5ac498cd2aa13e55c48a8e4f42766a8938584d521d2f0ad31448803e89311ecc96643c318854ec5396d10e6a89b0929aa458aaa22296575410939aa204c5ac6102a18a327c04a978ca09d856926598c111a21429a4fa661744ed6b2b212693892a2226c379aa3357d08f4f44ecb189d8a327c4f5b30975cc6b533056a4aa684987a24a4294324e61440a5221e28c948b325e334a18f69f851abe12924e5253f12218a3d9712322c439941141354c19632aa47cbbade12527d1b0ae86aa4a2ba629712aa24ac984ba6628e8f9491414643266a91e19457c97a7a0f6b791b4fc4085d51435523)
(br 89
(br 159
(br 106
(br 93
(k 7 27 0x535192c41881d0ca6f43495507a1644b8870e20943c93525a0ca4089784091248c9a9412641f56d28a102ae82d16d2264cc8c9232364a48893525e27ca3945182126ae98a16d5c413d5d0714d44d523282164664892b424ccd)
(k 8 26 0x264b78518a38550f23e88712712e3693e0871bd2d04aa8e1dc4395511655815c6f33427c27c6f22421c32a162ba5f51105508b0338413346f2764a88f13216c4b83343f95523c4a85b0fa25c318721124f8449462160ccae9132362244788b15627c51a225682284a95a91819c9191219a458990f221605a3f85b0fa22c9510e3d81644785712e1c4ab9331162ae918458f611651d1b2b4a487924c0ce5343692a0da48c2549723e5683d8b62323c84449d92e1ec4984f95615a6689aaaa11691a4a09719c2a8650a2a4856a5225e2c89612e0a2a9a4a94b25a1544495d27c6687911f1fc459020a3a4e184bc96d232a685b0ca2ac4586909f554a595712625c1e87b2ba1fc3884a9021f4c104f13b12d096104970fa154218bc87a13c25c5b1192261ec9182d0fa4ec1b85524a45845a660fe9395a24e8d9491821e4b1))
(br 64
(k 4 12 0x648518b69421ec55911216668991821b49492d)
(br 102
(k 7 25 0x8592f0da0dc2886922c19c12a559052929796123c4d8558f21f423c9308b18a43862afa2bc51825e56a6a29a0a306e9a8b20f2889ab15e564950fa504c898514d48cb094918a24c28d2520a8d84a92555446c4991225c28cbb)
(k 8 26 0xad024cad4b4c08c0a6a1352b4b68d693513e2646d49426a978c92c6554c294928a9e83f87a15a4a8872ac1b49a8264568c1232494c549cb894928224a9194546c24a36a9615a51831a56b02888a284bcc294946c5198a5d8a388d95a48d570ad12a304971932821bc919111f44d4ac94f2964ecb08d69351b41a8592b642ca092f332254938504ad27a0bb44497a5a13e5198a595290232504969562ec4b8af2b4a488a0c998a2c4648dabe892aaa0fe1e85689a18a3e892a6a1425185592a24a8896557409f1b49a94502d2552517625c8591b23c16f2c29791f09e55ca2911494ac96729e2529e897ada164b8892b0a24a9a91b24642ca08c2aaaa684882789e83e87f23c57a4e11e438608ca5dc19cab25427a9394759c51d7d13d5844f54509f2ec3b91125a25d05))))
(br 164
(k 8 29 0x23604f8faa384b0de24c9198a42c9d9552ba4b4244ab10223c51c8f81e84b86d26491851c4f3043f88b0391cc49c27d2f6bc13d1b09f12c3d897a82a6824e24c9aa9a4f8871162c89398a0974bd6d13b52c26611231492a4e13c535412ea52c2656d1f49a97651426c4394b0b6034148ab12623c4f87b0bb3144cc890e61fc2a88b1465b4314448338da1fc458a30f6268448b224e8ca5a08f49c6283d55c2ac0e21b48906d2549f2461328587b1261683e8388bb1191f49f0ca5883e84a8ce52c6856309f314b69552aeae9aa0a1156554b0a8e3141b93b0f624ccd)
(k 8 30 0x5354709983a0c915b326d1913334a592746c5889113207b68c0755b132628bb0a114428c5d89709a4fa5e4b451d252ba232bb813e4b88b09723627cab84b3161bcad14644c44c9995613e3c8a89621fc695270ad2ec408994bc2c4511266a8558a3a4abe83703f879125314d54ec24e4ecc51334652308c9aa49cc297d06e4f48993b53c3552914d0cf9411021c4b38820975acc514d2645d91314d49451d3335419c5d8a3132194408ab1922444397948c5793d20aaa945)))
(br 143
(k 4 11 0xb19aa9d8bb28e23c6321669c8d993)
(br 154
(br 148
(k 6 22 0xb6809735a5dc6d5b4c52ba4ec5d88f22228c50c5d4fc969550c549c5894d03daaa2beb484cd4727624a59c8da7e49c5393d14d56c4cd4327cad056a4e91881)
(br 75
(k 7 28 0x465231194947b2b48887325e21c3c9aa1644d831a1e28aa38811421aa6282da319550821443b87910a2044891107a2244a92713324e65cad95d28e5253b2d608127645a866a8570ad28c5d93e25a494355191424993d12324a1645789128e2844d88119447905)
(br 162
(k 3 5 0x9789527648c4655d)
(br 74
(br 106
(k 8 27 0x29a14627e46c51a8e14d51c449410be29cab1022ce3d8a39ad4cc4d965464334c39592a25d43294b34a504a6ab619a9188cb0a49cce95d0a8a4e43c45855a66246269130ee21c4c89b0568a34fc48d271565389388b0fe21c3c8850ce13547051a8e2faaa3142254902f655a4e4ec2b88b5546294924415a1955528215a8c94714d17ca496215b5a4b89630ca504a392710a2445a4c52922e8232368c202b48b1b4b5a7e16ca19411265244d8a73343f88c8e614151c4da9608c9569f8992861343c95b1625248514755451829d3f1ed6d07b07b0daa68429260854fc6724e0daae8c389115a4485692f2ea5744894128c9f)
(k 8 26 0x2846694918a8d83149e93f1568d8f61561ec46d4d20a5b48c92512206d0f69f98a5544f828e8995b2ac3f8631464288d95a4ec4bc4c9492aa9194b0a322243ca38e614746c4f9261685690f0ae2c44f97713322649c5794913f2ce232ad95746c5250f24613e334c54bc4fd3b286da8a392511117c878ca10e59cb182ea4e29c8895511b43ca38351224082329f87b2aa6692721e58c998c512507b0baa5e4290f464c294116224a4f92313f49c63d690cd524334c546d99027d3d19a0b243cad46c409550ca4484988989316227cb194d2ac3193b0ab22c1b4731464795d))
(k 7 16 0x11b494519111320da3144647917628c0dc590c55745f4810c50c52ba2ed3f1462c42a9226a88f0b141424a1334fd1b25a24c6d2840969329395d2326a91110546c1e89321e448888994f457c9f95525e24a1468d911314478a3a8625e96821d5b28e6a82a92610a10e3d8e62be4bc938d529cad)))))
(br 177
(k 6 14 0x2fe0d249424ea3a0a4ccaf94643c538252928d23546312d292a0896ada05598ab0a1625a415430ab1252b46a9452b24f56b)
(k 8 28 0xc0a6629c07b4cd1b5b4c68972ba12c8593b25a14693a0a2c24b5b514927a5aca6b2a292be83e84620ab78828c6614aa8a395512e2845389524c2324691112a4f4518970c65754525230a464a48a39494f424d931855dc8594f276574aa98a09da8e4bd4d2b65149684b31e29c388aea1e21e2989b10e05249312a59d1b51cbc8a712e5dcb092d27643caaa6624e3184bd614449483229692ea784b52f21e2b4629112aa1ec4991b50cd50870a7a3243c40a66266aa95d0d528c4291b0c125e938464d553446488a0a2666a4509932860f44888521e4a85d8aa83b94651cc54f451c6d2ac1029984ed330ae1dcbd8a72de52c9796b21e21c5d9270bb26c51c6f0c66a89391e19212a26c199551425bc6492920431a8628e498066a3967126998a3a4e8d8bb92711150c1b8232521469d8872ac08b3552f12e51c1b53b12d25))))))))))
(br 135
(br 79
(k 7 22 0x9782acd521c958628e20be49cbb96b0b0932438c62a64bc5317a14e4284c8449aa0fe2d86f0a221a38875143214408820538234bc40847224b59430d63049082a84385f314a696b0fa1d45e8c6278528631e433a3c8a69aa3984dcc524c2248f0a52c4264a100a65b49495314a1dd3315e4dca19274bc50d211261f45e88508521cc50f22c497)
(br 80
(k 5 14 0x25d2f18a234a991b15e1442248f43422462956504858a5)
(br 94
(br 82
(k 5 16 0x14e13f4b44491908742c9a941125614ad043a5a88855a922323c88123614e668c1)
(k 8 28 0x10b13551c378850c608f2260f494a4a234a89692825748c9350af434ad125354b3818c4bd532b259c9fa4a0b39828595d27e4d896919534214930930652ad3517735425e4289b2ca20c9a8978ea2043e8899352242c4d511e868a9a923343c92e12f0411aa5585f15e42c44c791364b91b3142b48989311e50c23cab0be5252712510d15d1474fca68773549092b0732265693705f0e625c9394911e2349592129a558c94bc4188987312f56c6494d15a25e93a8615694810255a5e4344185d0fa1544bcd50ab4a4c1041a4a8894e25e4dca9854d2f156564d50a70891192aca39592fe9f9372ee898998c620c14e449251744d54130a53c4882193611e1f89f9772b653439ad612e9484b92611e858b11352bc3549a9192fe0fa9788b10d0834d48909a12e8986aa7e12e0ca9791949425cab12f24a4d41594e5689a92f46c07a56856a5a5a44d84690a2f2a698544487))
(k 7 26 0x9782b44283b89618250c3c94e5587d077244668998ea3242ac991061565891b15e868a994a0ab1dd2b053a5eaf81494346a8c530649ca68a5256558af2e6978fe22622c930570de444a388314e47844d0d1564084588118a5aca094322257c5295310a14714e534aaa1a44ca08853049593618a0932b4558a70ee0cd29c890af46cb5a1a11b4bc2b4ab24e4dc44883149264a521c32e4b8c514a3350b))))
(br 143
(br 87
(k 7 26 0x12559d2f10b54c159514629192d656c09e2652d29aa488f2529793f2221329e8a499a097a4a17b194ad2224393f2de3055309b26e8d9661322b45088d1361dcbb8971822042b2a9a4299829c998872f4478a157c514c99372e6298438bdaa64185e92d2669580ca2345387754c97896856568c12323142f5492562c42650548c1663241329090e2048883894e10e5ea5e23c8b064911234a688114224a5e8a527c4841dc4f9372d66092317a23cab)
(br 79
(k 8 27 0x264488999821e4589aa11a304558c9222495051054f4224510c11543a8af83b890982a98870460963189f97a29c9498a11a2f4538e607926c850c124a27e6a93d17a0de6294a13d4446a8e214e24226c388d557c1bc7d17c18ca98bd10e4b8484c125661c3a87710e17c539273461c48f03795302590ea38a9a222922688286617a288550fe20a6092b3549093d0264d51f4908e620a478ba85e9aa3c8448b624a9484b92207d354b10993242648107942c21c3e94a59829a5b485414a1)
(k 8 32 0x494bd2265143f9190d64ac4689b1530379492f4cd0ba24a9692915f204614a5256514359130f2919550bd0d54bc8720a3244883898a4f450848cd514909eade5b48103a534dea5e0668889ea821a49914910e4ac8c90a0bd2e64cd2f27e608a68870e21f49588d19a54c8c892a224a52103992b1bc4395a0958de978712422142b4871923049f8ee08748c444ad22c2644b94b20a0652f44290e304908a115a4ac4591e25e24226e54ccfa5e5e86288995a338bfa7e15a25e908c61164bd3d13d1aa4b519048d2f2265e9272c63249f8831dc44497a56112304710bd0899114bc82891494810a52640652f49ea263342f8710864ac8c91e284ab)))
(br 79
(k 7 31 0x112234c10b3053912414528970d52cc2f53d4bcaf9a70d523d2708f4acd18414c164c265532165ac3151b0334442349b03a982a78578868bd11a46c589821f46a88f4dc1cc8508f58c18a4d88f50c222628b114a29823d2716225ca18732840826a9052f24ac3c8a118c498a3)
(br 73
(k 5 16 0x19a4f48c9490ea4145588128609c8d8c524a0ec9595f)
(br 85
(k 7 26 0x7312e4444c8bd0408cd0be23ca08991aa57ca714a04b9aa919130be0cc998730c610a4086a91a2443545690e044a7e538c112e4780de9187924a294a70be6289290609c48c104d50f22045888d10e2be5686710669c478ee14e9590b2d646c5197a28527)
(br 149
(k 6 21 0x10213218248c468c527e0e617a5995a14c205111bca5a5e20c99824a861668d817a9790d19c5387e25e4795e0cca9947)
(br 147
(br 175
(k 5 18 0x2466a92534e2448d93d11e5ac4184b08751c5889194627a494c12f4858a1)
(br 64
(k 6 25 0x20844d2327a4a44684388914618c469430d548c1bc850bd1a42f4598894ccd08af0972649489106f3052f12511e265210d51325294e09694e51c4693d4fc9a9372368296b12542c508cd)
(k 8 35 0x99182314b34bc5894311a13217a4bc8726e0de52886aaa23c4d5252b40de6a8870668c111e8688515a1252949187110a2444691918a264208ad3544d46933621a2b4434435492326a8af0379aa628468ae0deb786a8d24941aaa488f18a1e55907d182648a52f52f0d541411e8293525a4f45688d0a225cb78770ce15a0b33549288d10a25cae9132ca0fc06d3f10d48cbd2b6684828910b3314648a8932978568494a4a5e4fcad97927a10e9a9652f4488c91324154d0cd2941aa919820ee0f891a8616610a439230e22443383314618c648c10d5264528be21a3fa8e18a2b42088f18229429a518c110d3541a58526a294bd4a44342f4ad24a3244c93d2824d4478a520a908a68a6a1a48482a6e5384c8af2844944953725253d0b)))
(k 8 28 0x928a70fe4dc4888911e1120a4484a70fe1843a88f0963995a2642984c8ad032a420ca5e9491124142b4cd0ad0a41943d08f0744b53d13724a9491b097464134c521c24a4796f25246c298a51e4264c90b6144b312124a4d82944c90e2cc8289b0be15a9284387322440a221250912cc5395a2c4166234928652b4bd0a7204194c94342ba9b98228409086b2f4651225388d0ba46c888770ea0538ca46c3a9122944396614c9a810e59a4a29c004a526a10d4952312514e3b91b10d0a52f42cd250ee2348da6e568569420b34948c9712ba26ca4a0a0ca2f45399a07721c4d8a70f221a4885308d19c508948bd2940764fcad4446498a3784884b8490e60992cc6506e26c2d88d14e10e3b85990b2241bd350b321648ca18530d61cc5389b0fe1bc468ae568a111e304588c910d20471))))))))))))))
(k 1 0 0x0)))))))))))),
(br 115
(k 1 0 0x0)
(br 144
(br 130
(k 1 0 0x0)
(br 136
(k 1 0 0x0)
(br 88
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 117
(br 109
(k 7 22 0xad10f2f4b9857a864ccad867a162cc15a4b8b34ac8989194e21e48ca292f28e4f5390a699e8d82bd3529653caf9490ea65429539057a6a2243f8854bc4f88f28a49456a3e19e468234cf2ca43d0d087a6a0d646c9ca4626a5389f11e42c5694556417a2bd432aa5ac5993321644c8da3a09d2b25b48d90d1722ac5393d23a4543a97a5f8cd)
(br 146
(k 6 29 0x4d452ca396528a56c508a924e33ca68a39a64b443cc52fe4e423cab1ae454438618c51a635c6d23e52830d0f4bc4a90d27a2b48993b)
(br 103
(k 8 34 0x13a8d843ca72f4c495d2d659c93887a5e53c4185e84754330a29c419533121c50f24e9b89aac210a4dd2310f5944348f09a955474cb0bd4e424650c8528e5946592f1764754d02651d11e48d1b24e5949a887a5e3a86194315e2fca788f2aa2ec32875272a294916528a4d53d14519696843d2f4544d4419232b251c5388f1964e4a287527a4a84c88ea1a6b94110d26a46c879471965149e93322a8f89ea522165281d4a18cb3126549394d23e6749d11a5249e96127645432c9b8755149c8952524b4a08a525e95886a3209943c9c91f14a4b517)
(br 154
(k 7 26 0x1762864bc4c97a2948c88518620c438af08d3150b0ab21e47843cbd2e4b689714e48c8e81674fc9d9432a68d94f42c554b09632862eca294b29e54ca38ee48c4394d24e17d56ca78b928621c479193462166292323a9789712329d310cd32c23a61a6e04f94685a2a23a9e8d7)
(br 101
(k 5 20 0x52ca2a3a5849ca1a2bc8d9832764f44754d0ba4b48c94125e4a483915)
(br 97
(k 8 29 0x14ab192f27e2745942e94110624c8d266838a90cd176b6866a368b90d16620e47883a722fc3f927117464a180ce51c97a0e8b9410ea56c0b197a2bc478a12da838cd45caea6e524a191b25a20c0bd29c4191a2ac2e87d22a2bc3a88915250cbb17e14a8c98a4ecaa88a84c9274344684e82156d2b65e8a30ee2a45d8aa90e644a485197225e4e4ac8692bc13e5e91a10a478518de8382e4419495348d88d45c27286a321ab41d2d083ab62144396d2925545d88311e564c509f25a2e42682f50720cac8ad99a49c3f9392942b65e94d08a97aa49670b24e4c296d11a3154121e85887a7a26e50cad94b2465949391728a2ea5153925e2951d1452ea23c428c514a464a091525e41d2b042d5b11a6346453915b50cd18c52568385554d22a50c4392727225c5fada2162687113929ca294711525ac284b48b97d2b21bc938cd28683a9243c9b92323a4f529)
(br 142
(k 6 18 0xaf0b3216147554bf46c4b826cbd2b448d1529a2268b8a315549c4fd4510f4dc5ed2f09c95e46ca50a523c6b92b)
(br 158
(k 1 0 0x0)
(br 145
(k 1 1 0x10b)
(br 135
(k 1 1 0xbd)
(br 157
(k 5 19 0x93a9a26247c939152864bc3796b2b25e91914a4ac9b8971ae514a0929)
(br 172
(k 7 31 0x234a294113a28e27d650be15e418b29664a4508cd45c868af94e26c5fa5a614aa88f1552522551b0cd4e42f54d0d34dc4285e94a28a2344b8a50d62cca489b23e4c43a8a70ba17a8d8851064e4ae85ea9a554478bf252628d72560662bc538671464a44287514a18aa292b28e49c4b91f1ae2fcae91b44c2bd43)
(br 131
(k 8 27 0x29e698871264bca692e15abe88513a1543883305995a3f82b44c9265d89885d98a538b388f9a63525697b29e1bcaf014a968925993e16b0965d86b14e2143791a15a05a698be12625c3c88d10a2545c89d13e57c75051c5d8feaf99a15e51c4988708e29cb793f13e5fc5d90629a9c85945691b2da574af92f2665dc5554b2865242aa27c714a4594594b32621f4a19322aa8f85f98a16b31541098aca555611315352d272146428aa8ea15e504a686914b14416856a3e0c26288509a2e43a93929425e5d8ad1062cca79492ca2662cc9f32a1320d4568d49a1174ca94929650d3105b1a620ca50b349c654604791320ead18a594a15e5c8bf0d2a084984194a27d2904f97e42a2a12d55427c27c83172a389894656c2bc5d2721325688ab1215e47c429550a23a8beb1e3142bc3a8650a228c9311a0fa274469a607521cbb4350b)
(k 6 21 0x21a236286968391324e4ca98911f50494851cbf534bd14d25237897a2a13246ca693945c4784291a22e44c9305697a454a523285945))))))))))))))
(k 1 0 0x0))))))
(br 117
(br 109
(br 103
(k 7 29 0x5283f87b048a6a57896aaa1c4b29492ba5342650d11b54c3187311b24c1acbb12e099136578a745441847d2d12a0a547c4bd2b2969a811c2b9368a88a94e46ca308315e878a193525e57cb690f4f446c295431368e97a12a5485e97212a55847ca523c4ec579532ba1c43d93523a2645d90d49423cbf)
(br 83
(k 6 19 0xb3232514aa90d12a2143489c8b34d45c8bf10232a474a78850389322e44e9372661048ea6a5e8a191d17aac8919852ea52caa93313a44c598cd28a23c8aabe23a4d57147ca691b)
(br 81
(k 7 28 0x528650de0fc47c6312621c5589505542ad1d50c8a8d30de4ec5553915909d122c99394d4438b347c5649ca1a2729593d0a7a168d97a0a22cc5589525628e9d85f29e4f82868a97a4d89a8a5102a6824a8f89b152174cd94f172528ab12a2ec6691e0a51669696529a17a4dcd692b2a234c498791122543f8272965353528a13521a57a2a17a4388fa4a26c548ab10a2ec990bb23441897)
(br 166
(k 5 16 0x5ea3a2fc8588ea365785793e1432464d4bd8d32f44188f13e2cd1511b4342164e90a21c6688d)
(k 8 36 0x951dcb08b3272244a989d2765b4a094308f8ee9a9321d4428a19550ae2e48f84710634c9d8851368a89d9352a65949189d4341665790e25e9e8ab2f41724ea4a1350fa1372269792b2365849d91928670430a5a5b44e85711f1ec239452bc5989aa4a20c4386d1362ac2e8b910a5285f88728626c8f8b311f10e2ccce91528e2bc9f0da25e3e81d48f1c45589797a2ec24a3a23421ccd0919414b49d97515613e23e50c488bb0e29687915697857a7e5b4ae88f23221459897a8a2829e859a4a0bb504872b23345650d05e92f2bc8d88f474544ae90d0da2a44e89510a1e4418ab2325249c89928a21c4788e99a4947511d1744695a12f2ee494af0b21bc9a94713e464468cd10a0bd2b4698a91861fc388950b21bc4f8851668a90d25c15e9a89527a23c9789e95a2a48c88d19a49448c23c5989f2729a87d11a46c9d94a26a19a9290e11f4d4b29491024f45491911e494bf0bd0a52b51512342d0f)))))
(br 133
(br 103
(k 8 35 0x59d4318658c9b92723e4e496823e8691d24621c4594926e5948c9311122fc508914e421a9c94d2324a43288fa3aa89271354b42d4438914544c52f10d55423c618bf26e22c8510d0bf4744291724e17e8f93a13159c9c93731226a949172ae23c8c8978672c65543591729e49d152b24a802720d6723a13ca992f23ea189697e1ac8b9271a447c8e93722a22e4194a22a17a9a91d21a2f9460c997a9a8550bd454ac89ba3a1d43d8870de2949b0a516a2749c92d1dc051a725e8af5ac4d8392521dca091d0ea17a21a9ca6a1068a88f13a1311869a92d0e24cc4784b4bc434810de13aac8194bd2949902fc5187b2f21f4a8a3a234b496313e53cb0a1a1354dcb1a9a2145e90f1222469c88eaee17e33941252524978869374b42525e92a29412a2953525a2fd1909525e8a856d83172554c894f282524488a52524544a92f49c4dc2b29a8bd1368e94f0f619c3589525a47c979154c418653c8f45d1b)
(br 97
(br 131
(k 8 29 0x4f8a52624dc5f8712ba10e629552e22eca385e85e85e95e2341a48f0962fcb584896622410c8108d284c515919a234550cd0ca4c8b906297a4e8b2a8e19a15e439411262844088d11e5648306711e2f4a504794a4fa5a13e294988ea0595d41321943aa6e68c448a11522948b97b0a658d2f12f17c2bcbb05f27cb68b90a55243148510617a27c5993726210aa4848b225b41323e8910c5214b6a9a28e264989272fabd86d09f1d45c9291122a4378a12fc5545c89923d150cd05d22a13929ab8a8e1a43283e8ea13a4886b1025e8931122845d8a905e97e10a4f94613e3b85189d2bc1222754d1152644d0af17d28cc523215ead82fca32e42ea5e8e215210e518bd2343785189923d0d)
(k 8 34 0x27c51c1d44bc4bd0f10f574bf89bab24c9190694a4bf22e4e462a622369688d14a13921e4b44e9413143688d13e2648f0e205e93913e1ad3113a1c45295e13e5244c53728e204bf1765182724fc4784c8a322a43d1b2fccea6253446857a2e2944389f0992cc3895724e8e813926a5e94d46c46d332c6574a894b2e619ab389aa7e5f42655917f1324e84e4b1a364d4a3a621394dc3b94b2665f4a68be17a0fe5197205d46c9a915584154265352fa9689fa3259424e8d84e8ea26a2696529a8e82f5372fe52c968cb9464641464e8a115242965172454a7a8613728cc52ee0471d4b19612ee1dc348812724797e18a335170bf10a45c8711a868e3))
(br 71
(k 7 24 0x27c8a92924e23e9c8e313255846a36555350c51c6968102234a30aa1bc598911765589917e868224b522e8e84c8da1f42cc851492740ba55855a1a454a195a24c15620caf25a5282864c45c9492aab39774bc8f95724e1f44e82d4ab2b42ac9943c9b907)
(br 94
(br 95
(br 131
(k 8 26 0x1311312c2a38b510a4fc1754913a264c482c90203e8ba69c5aa2a22a2c96514744c4099d0ca5b44ea823145e4455312c210a25a574b28ba6749894b25e1c54924427c4cad613246ccd08d92a265390b8ad69385c4c091b0d25b4ca97d1654c4a093f19aa3aaa1462443593f2c22e4b588b17327c4e899166194a084aaaa8f88a8c50914e48f95509f334a9885262948a489510a2bc7501c9475844b54910228e428b488731427d411152649396d19a2da94894ad625a4e8669274c49ca9a03fa8e8d95f2a652cb2955041a8e9689690222a268999872f254d370852e427d6b161274366a396d13a5aca6862a5a16427c751152449ca622d620c9ca4e47d0d)
(br 152
(k 7 22 0x55427d2f2fe594ae88da1e4a48a92d09f47421eec9b12c244c5c895156179264558a6a1823a4b4a350d4733a26a4bcb184ca8ea682985d09551d390ea2362ce2b85189a93e15c4a51b1748508aa5e0e49c92d29a2c68d90f5f449c4c93728edf88d8da25e27c8710f10e5247b)
(k 8 28 0x13523a9c9270c29794e46451d2d2584aa91b28cb38bf88328e8696507713951d7d04d5042554909ca4e9493309924e1d4afa2623e28e54c9994b2929a90a26a438a39512925844d44d4a35c46285192a594a08711354a41321753944c3a854d3921443a6e11b28c27caa94b2fe51d272c624ea893310e584bea9a02659f15e52cba9634348f97d4e4a19612aa59ca49412ca57446d4d53c43414ca48710968d9131569f8244a308d9432268f85f2761d4b28c526a5b46698129e4cc4296113f1564d499a1aa394d1ec49c49cb8946594ae9792824a4a49632fa4751513543c14728c4e44c9752c29a9412521b52d0951143289a98a09c5a96524e21447c9a9022f68a87521e5352f)))
(br 87
(br 131
(k 8 22 0x57445d4714a2049494931226438821afa13e5248bb462524c59f11764428d1b1790b4674be95d52c2628b88b2ba525610d326e52d4d11312928ca5ae229a5c424d4b1a668c0beb094b2f2a08b909345c5dd2915d2522e5314bc454a38a3939594aa89dae260c4548109212a8d8aa8512828f8146408b94ed4d08f92a35251a5209317cc9a26147574d09651066545051729a528b888322e0ec9f94d16621d6b14b22a4fc4e82d29a1c48b91b2525dc44c9897752412a27c5d1262946293958421c2b4d347c254b95f44e42b53704b20c8f97313e45a5a1552b65e4388b92868a83898a2c28b8650ea2d4a99892d22e28d88da9a2728f8a598f4c50d)
(k 8 26 0x4f89195a264ad94328e5dca786283e95a2729a8af8d61163c87517619ca584b4c515a4885a93e0628f25186b0a31948706526a27c699320a328e9697529e4ec27d492a252c628969562d43c93125426a4a87518a4e45dd5f0c52b42b4651a61a69b8baa5252c5a9314bc1e46984ca3a2ac5a9354fd1f163047d1d15620ca512a2d42ccc50994c5390ab5241fd0d2b653c58c9ca6a8b89481c9a1276524c497d28252c4d52928c9f89aa3a1ec1388f95a4344b49a86b12c4d88312d38c49aaa2e22fe21cad2ee45c9484b0ce1d438d55276226a394b26a22e5d91d13e54c418b32924351508ea7213697a1e1351022652d21a48c499530f626cb892912f1acbb94f27e4542cd1721e1351dca396b2764fc9b9310d653c8b91512648c9510623e7191d46c4349791d2ee524b195d2ae454a589b3064b49f8e30f650d4d))
(k 8 31 0x1660b307128c69a2a1ac328990ea3f817c69a2a1d5131134cc554176519430d611c4596b4552f07f49c4fc8a90218a4fd2912d07f2cca503c9668f8234bb2542948699a23e5a89d0968a5a624a42f9512cc3a95512d22a544a79314344c55b051d07116544ce96b2525249898b1265557546c41d3f028d0715a524b289110a5c4ab94d1721c51527e43567107262574a085f1264b4cd12a0c2a5a2344a846a524ccb58cd41c4c9763169789892d38c56c4e471172524a09312524bcae8a39310964aa3e15a19a2e5071464e4a498f28e47c4a92f49c12d236be9550ea334a092947ca69560830a219cad96638ca50c5a5a1aca79292622d52312326c9f04b45297117246ca31322cd1f11f434a782cd934e45d94d2461d42d86b29620c4da6a0b547c56a3a14a4d50f)))
(k 8 31 0x10d4d413a868ea56c8f89511f4bc8a9325f84e8bf17256ca593122a4744a8832bc719561322bd170ab2d407196a17c204bf0d64aa3e17e869150bf22a4b48b91f4c447d1d0ca1f45c8a398a0be5989b28c27c948b913646426a5196a49c6685197e19aa688da2a19a8e8e205199a1328d9152ac7f0e321c2ac8e8cd17226c5992713252845ce30aa93e4745d8b918a8f91914a5688e92f25a2ecb08b31722744548e97e5ad13021a8f94626433426a8ea8e434bf166559530bf4fc28d5709959c2bc8715aa18bf8952464a49f92f22a4282b4b51c64680ad22e98a3a2629c92f29e524719564644d4b510e15a8a88d14a31442a1e14a9b838cab22e49907)))))
(br 103
(br 150
(k 5 24 0x14e2eca7ab2454bf86915e224508b910250c8b8b086528a5e95524a23c3697527a1f45f939)
(br 134
(br 142
(br 90
(k 8 32 0x4944680752a5472b25f8832e22740ea438a749c5646b272272469962b22fc9e91e46415227c578ab28a464b8849256564ad8ea2743093d4d44952308d0d424e46847c972b212c5452315e10c878d71524389f2322ac4e8e22f40b1a363791a5f41684b0ca6345c47d0a20b2a1846c9b8ded189c9272861a51f0a724c0e29c96728a55cc38310c248c9b93d2aa5f4a19d92a224ed09812e24c4168388b21953514d2728c8378712fa0c4208128c2144259230714d41c463139464a18bf0ca1a4450cb2862489c9352245082c9a322e49cc685123e4d4a9151494a3)
(k 8 35 0x4f89592523e50c3b96514715e264cb0820fe4382a2494c34d4a71251440de51aaa26c9d028e8da6a24c308690f24eca30ee20c2288d8d6094248872ce594bd0439324945509d24a5085795208d95e5186913629c479560a3234bb02ac3f8532f25c4c795919650c538772641cc3788308a518411422a4aa8590f210e1fc0ee5493232820c398791865c5350de28c2a5432aa4789b2321325e93a1a4be87b2fc0b22e85f8de5dcc089b53422e468ab15e634ae81511e09430889142174564874e44e417a5184399624c5089c9861324794d1430941a8229561e48d15e2fc5492551421c3c89712655c44883136464b887108732c3486b2722ec9e88f1b411448ccb12350c554bf2fa23c3785d2363e8196286197236658fe21c1f95219c60ca12ae196479192fc3c86f2464e8931360544bf32c9d1f455cab0872bc3d84f1121c4358bb2722f475))
(br 95
(k 1 0 0x0)
(br 146
(k 5 27 0x1516049c88f0f630c658bb0fe224ca85513226c508a93926b4b09912621acba86d09b1d45c869)
(br 71
(k 5 18 0x46c1ae8d87d2ce1942a91a0e4bb85d1862843d9650d21d44c8b9)
(k 8 37 0x46c538832355124e1e4448a128c559832ce30c578b90da1594e43b97a5f44e87f15247c8c8534378832344dd4513e918870ba5940ca10e28c938812d45483d21e27c2c89b23e2e42e879234cb0872ca4f45504acb51ae2243189d1422643f8a928cb28f61322d48d8ea16727a5ea2a5540e221c5a8a927a11a2882a8ba10e3a8af32c4482eccb20458c4f93f07943c21c5a8ea35c9d0b90a31e51b1432f416a29ca30d68b8235595d428c7b08dada9ca6a22e0a189f1ae4ad234d448c3589e8a335c4da3628428d4509e17432d652343a8990751464f43f91f286514bd2aa14210646a7211b28c3a8a113225c3b8832ce47d750a321c850a3048cb52ca246b391a2bc5c89d534ba8baa364f48a9550234cb13e918a92ee54c3d8659865d45596d2b62e45b48fa369a88d8cb13230cba8af1a40b932c5aa463a8958972ae4dc9e841a8621cad8b92f53b)))))
(k 8 34 0x4c447421c264bf0e24e86b494b584cab257c9393b24645c264619591725249b9414bc47416a1c42f8890e618c8b8af4940e64ca6e4e9230f21ac5c88307929c9e9492529a84c8fa13a8f88ea7226c4d52b1171352148108da6a2a4939592624a85a91f0f24ac4a91a26e474aa8732a630c5383b85f98656ca18a9a568d8832f435c5748e89d23e11c43a4a18c4a8ab2362d44689b17a2e4a5092854a86106529322d48f93d4545cd1912f07b0bf30c4493723e1c45d84f9420f63695904193a464548bb0921c420c3884d2e26745d8891422e95908947c4d89115e3a83a88333a4e43892714e25c4d97123e9189889d08a30c7d03e92e3586f4742463589e92e18c9b8830b52744d89f122194508bb17246830cbf2864c82ea56097474a584ba8e29cac85d1a44751512922a4284a49192723e49434a2a464ac86d13a4a88f8690fa464979021e4cb)))
(br 97
(br 71
(br 98
(k 7 21 0x8d2c214a9b84694515e25d311071d44e5191252445588302e4d44bc8c84096d0ea584a897d4943e93b10e8789a81c51b0959468388110643c8d43453441c93102294929411221a45593512e20d2d14d0ba60cbe98d2da4d486a2a12513a43446a1ea5a2e4f422ea590d2d64dc9e9592e25548c88d2864a48d8a320e938bf)
(br 138
(k 1 1 0x12f)
(br 139
(k 7 35 0x5a49a97f0ba4c4be9410cd5944652f2da58458d6f0b4a821fc4c96d3065f56724e0a5464335354ac52c6d27656c23a97aa263d2509a9190e2544cd2fa63cb186b4e43e88e91a10f4749295b29e1fc93a3624c1c68eab225e474af1251664392d28a5345180ca468a7081294488993350704c8a71262cc4e9653345a429ccd1664dc969312764e43a945102928a11721764688529a1f44d44949d28c2444e90e146b0843a0e4650d)
(k 8 29 0x2c6159174a69550da19a13acb93251460c751560d6468a3126938b592e0ea57a1a4bcab8a50bf0bf49c9888109657c378b314e24e2954b09d4dcac8e30a5ad68686584bd4b49d4327213a4d51b12f21c3084e50d2361e48c91a17115f245350e22ec539290a25645599d2721b4aa8811429e84f45bd352fc4d5432be23450c469191965385f8ca25e5d89294a1bc718538469324a53711b1969d8a192727632cb33350f47411b29a938a2a7e494ab8a54752b08697e234668fa4b442907))))
(br 131
(k 8 23 0x21c21c51cac8992bd2d0b225e295250a521420c9d0c529c2bc949252b246c4889d13220458c34d470a514e488970472ec29d2b4b4a30a524a3145d04884991a628851061d45085d0af2744089924a3c84689294a51519051a4a4f857825c5298a65cbd95f1729784c86b306698548d321c418518be18a5389f4541143a8a52be1645349892b0ea6284fd4d29e16c565310fa2cc4c49f0c54b42349892e20497a520be314bb8a511c4fca78871021741c847166294bb821a5a10a4fada18a318538aa5242ed250c51c413e122bb94a4e51933434c12b23462abe2e4548831022f82f0ee0fc2149f1374fc579830ea09624c2e93b1471261f4af0c520421c6b13b4fc09e51afa0ea4f97a3350d)
(br 148
(k 7 28 0x1f466a1e4c94910a34c32d1911a5640b345c3b8bf335350a3a96aa814e9291d132879392a22343b95517e1f491a6e14a45caf0659233353d125232438bd0cd23a2bcaa8710ee8d94529a17f2fc9b95313e57ca488527a234958bd19a9792d12f454a1829c23653a2e2f4a69432149798a236938a3)
(br 134
(br 139
(k 8 29 0x15e51825ca31dc27209d11d544bc95b28e4689600c0a8571351a49189307f20446c4984510a5e84995e5948a80a2338852344e846c7f10a958bb152284489230ee2bcc509d494a30154ada6a10aac8bd12746c4d436963246b294526425c9308e4646299a5385789d18a2345d09288783f264a70ea25c3390e0a5a9a16c5585524a214a712243c4b8690ee29abe853ae25942f4488b9102234b093f4d42bc8a92526a51cc193f31614c4890f46c3a853a3a1042e97309e21c7b042ab252cb308720c264e3)
(br 145
(k 6 23 0x6684746b2326248a96b13110a438b3a4a1ec49432d3528a4545d94d50c71892a562ac4954729ca785d0872bc628bd0659430de9a9251722a43a88d22a314a68771c62bd1b14328c1bd37)
(br 66
(k 1 0 0x0)
(br 98
(k 1 0 0x0)
(br 142
(br 70
(k 5 11 0x2869384d5274e45654d10f1061dd372761969593316746c3a85d)
(br 87
(k 6 19 0x51c0fe4c82364ca6a4dc518928c64e91910f4e418d2b2be534bf0e20d646c5192b1ec3e828e658471564643593a25c9c8ea24a43945)
(k 8 30 0x7f1a62845491b2bea89792325644984f27a4e417a4ec5586d2665e4a397129a5451b04d4a593232cce94d2861bd512b26c49e97949c8c9392fc1252fe50d5126e5b46582e8da5f4ae97109e5e4ac86b26437939142878ac9830329252625e4b897e13c4948726432d330ee151264670de57c9e8b592528c2654d59417e2e8438cb264249391465349f06505f9964f49d25c06532c36859142224bf12e4f4a68939464944986f554a2843c50a8e59c598890ee5449992b12509f32c498b327217e5595b49c9b84c8545250a227c4e8611120547f1261bc508bd29ca28878ca24e4b84952714e224af96b2725f44996311646c5e8870be25c4f9461228c99a0335352a221c929328788125622c498228da19443c970de2249e86593a13a518a90ba3886584e46594e2fccd27a1742fd1b1c65142f52b1463d815c5489726e50cbf0ce4e4498449561dc508bb17a13a438710de3a8aa8499965147d)))
(k 1 0 0x0))))))
(br 81
(k 1 0 0x0)
(br 98
(k 5 22 0x29c0fe8791527a48cad8bb1522ac9d92f0ea9295d2aa564a28a529a4b457919)
(k 8 40 0x18d512464c93d2361bd2527228649ca54742653704c4a187b2462946697f494aa892b462969789ca6e16437979474a493d59417e9393f2ba1323f8b929e4dc43949272294750991f41fd3b11d57c1324c49e8a514e4dc248594743e9525c413a65ab22f446806b54d6723626212c939962ac418812e256432a9286124e6682ea7a4e51d17a5841965391a2e45284749e9474944f51b25e2fc5c8bd0a723543051c994949c8cd10e5c4b3292132a784c4cb4dd350474a88672fe53c9887b4948d89399a5845087d264a492f45c52c918cb2724ecc49712b25744697917e5549e866a364bd2b02cccd4d4af88d27a11aa189e9062a49d8cb26e4bc5f9552140b3474558450f646c2888730203694e4ca725a4a493d1512043aa4a1f4be8bd1c4718b29352aa5444dd3d2722ec538690fa2944691b4650f29a5149684945e9190f221d0f27a46d15)))))))
(br 135
(k 8 35 0x43a1a1cc9c83fa264c4918e31660a194a5695614a3382629796d23eaa8872724f827cad1d426c2bca525c48c3d87f14e328aaa4e25e5f82944394750c868b32f22869c8992aa19c9493b13e4f415e27c48cab2b4aa8a71222753117e49c71aca13e29c8d11b0ea4f446c6510248c7191319a2fc7114315659c9c91f10e1d45293725e9a8bd8625432f2568712525c49aa2a5e829cbd17e4ec978af14a1c45d8b32b62a48f9192ce49c9b8d712e0942084f0d621cb50ba8e88505a8c5434a49290850cd265352ca38c3589522a17a978d72328b96111e41c65925)
(br 140
(k 1 0 0x0)
(br 94
(br 161
(k 6 37 0xab026e694b996f2aec398d38a764c8a8a9198f2ea6245155128e49c9f9353624e4b5a3e4c51d17e1462fd3b1474cc29d2b23653d0d10a4a497907)
(br 145
(k 6 17 0x698ad454b592d1561ec5390d11a4d44289729a46c93846cad22a514b292726a21c4c88512e34c7193923e44d17)
(br 131
(br 79
(k 6 25 0x96845459a5a4a45c8950be29c8d95b1155cc5292f0f658c4ac5989d2e658cad92f14e46c9357ca981c47f16a1d4a985f2b64fc9da1a07f22a2b4b1abe2542f92f4c44b57b26610c418af)
(br 102
(k 4 11 0x14e2722ec9592f0f62347f08614cb1933)
(br 105
(k 8 27 0x1f4199490fe96941226534a988529646ca32d62644e8a50978ce594490c52662143f9292cabe88307f2caa381fc8fa5a5684a53909b9464a45292d1471ec988a3afa5ac970972641e82b9312b44184dc215630f621c970f251cc58a5292204b59331324a4388952964fc41926a28568ea0952b43791f09592e979931295f4a58830ea8a823e13d390ae0f48d937106518ad2964fc3f89d1dc0ce0665ac529221ed2d067514515470875344e92b10d1d44dd150950be4a48312d59c28c3d89cafa9884a92b2642441995a22a22a2c848a624a44b52b3220f66750d13925e1994724caf)
(br 196
(k 6 21 0x276a28af2da46d5929a1d4418b52664544a91325e52c1728a97d5845a5650204af3062744898a44c43a5252431541)
(k 8 24 0x52c4995309615c958fe1ac1663fa260b34b4970b353c21cb5a3e11a3d889a5e0ce378750be2621764a41bd3144c8a80914b4b397d0fabd8ad28a2524a8332bc4dc8990e57ca30592a60965189d10a4b82445186612e2493b2cc2cc2eca311f0be2545390e2b88fa6627215e949310ba2b2868239761dc46926628599532962942f8750af2ce56c5993731428c8d0acafa56ca58932a64aca7266a68b58438932b24a44e89125651cb325e0b654c3a8a726245419c6f09e2742f92f10d2724bc4346126e15a988b0a2a27259496a52272254352bcc50752764685d93b0ea1ac4a88d25e13c2f97b0c529c5765c4182ec8709f8a74b40cd0d29e12d0cc7b0a32ce2444a80e124c516b0870aa4dca723425a15d39092378a78af0fe1669d8492a64341bd7d10a4cc971590ae54ca494516a388518be07b175256198853144681d11362c0cd590be4c5291310b3434a59590c5214998a55356d)))))
(br 75
(k 6 25 0x2b2598d315b02f87d2262e5452fa4d4439511220ca4087516a8b8204468750f61ac5aa2e9d82b4af8931666995313e1fc439471024283394e14e9e8cd13226a9688b4e422e1e4ad2bc264bf)
(br 134
(k 8 29 0x7189ba720b08d3514de8592ca2289109f14e1f498aea1328a8a58f22622e8350ea23a2b26245151d1c415e2cc1aa6a49c991721f44749116f5dc12c8d1452fa2445155927c1aca289e26a27c5d0ea0af28a389272d429cab4e429ce3034cb31c63142987f28c4385d26e274358992140aa5399a18a1d42ce4d449a5651c5395b0a66a4be8a98d31fc3b93b24e11c4ac49cb507e2449d9150fe5984e8b33144694622a7183c89d8a30a338c9f09e14c9f8028fe4e4358b926e4289a89f0ea244cd1568da2e2369e81ec9da362acbf07f23615e5693327a5149b91d27e1d44c8852e257c5f9152ca898a29270c52bc5a93519a1f45c8d31221d4aa89b2361325f84749a95e5fc5c9374ec4289c91d08e2ac9a9271a61e49e89c86311734c4747d1351dc9385d22a518a28d32aa1e48a9272b45c8bf27d1f)
(k 7 24 0x8f88aa365844e5570ee594ae9552624fc4394d2964f48994526e22a07151c4a88b13e244a30ea2b41bc670f614a47d170992ec54477022aafa264ec4f94b2bc9c95529a5149687b22e1946990e11d2bcab09923423a1d4a7a6e4da5e49c23a8b95513e2349588ba362545794e22e47c85))))))
(k 8 37 0x6286b94a4c43689d26a13a8689725a53c9992304e49785d44cbd93b24624caa94f22a5b4579ae5444c88a9364b4ad0ad13a9589491a53415a62a8615a2654708aa5e4e49294347421a4945788d23a254a194d25a56a7e12618a5591e21410e5699624a096234488a32ae4b4a897b24a2549aa3e25e5d93e15a15a8f91511f29462966097aae51c4689d0ee3151f2468d84f8ab1465a889847c5996d25a54c4ba2a5289d11a2d53709a9252a64bc968910de474ab10a265270494ad28649c5188513a6b8a516a5386989d29a154318710ce23c3d8932a249c8982269294d0b2568929124a4508b30fa146a288131427c8509f1ae4c89294e29a27cb50c51464684e92d25418a4948a86f2ecc387d1a6274234a526e2443f88523a2d52f0ab8a515a1dc229412721943887f28c428752924b48a94f26e4bc9287b24e2644a8c546d17))))))))
(br 111
(br 109
(br 137
(br 135
(k 6 18 0x244959953262828aa6a0cf175455350ad302598cb17e3988912a12262848a5e16640840ada1026687d14126a21c39ab209b2cc4c8bf12a1f42e88d274504a9)
(br 78
(k 6 25 0xb68e64744da5a5ec4dd391335643a88517e5985527e12f2043986f052504368790a6154858950ca578911370fa8384c8ba2a441c5790e102658164a72342fc890971ec1d4ad)
(k 8 26 0x888868af1360972a4be95927a2cc4d8329322543ca221753709917e3990b09517e2fa2fd0d4d415a1f44994112a50c62a6e1745705f86907d33d370f621c2ea3a16e0b22a43997e4684c8504ad16608a3ea8a5b41a51d0da2540734d4ad15e4745717e099444c508d2a42dc4b9070cf23a4348395a50c2c8710f21b46596d17e132628a90a29692c254c6588d4447d1944345d4b412e14f4b49c95b2d223545444a195d2162443c95129211a8e96122a25a314428cd0d62cc438995040fa2344a92e24553021545266584ae94f28622c3c97d0ea5a48a8cd122234972725450d11d132418cb1764082a56509b8b3a0e64cae94f5149589daa228a5244989b2569693327e8e88e8f623ab586297e4544a95f1452142dc498cf11abb8a4b122be9784b8ad23a12e62862a2218a5f89f90e2545452f0b2a8a9d8bb82c99e4cc5995b5f44ad9513b4554111d2ba234888f25c519)))
(br 76
(k 6 21 0xa08bf0aa6542fc910f221423c55a1e2826284b8fa21e1f485ada15613a5f8c510a1f44895321eac82ad2f554a583150f4b44188d10e53c8390d)
(br 131
(k 6 28 0xbc85da6e5b4a695d2b25449f97522a49437955282314408891962cc488790c55bc1764883e96f1024689baea5542cc7508711a548a28e65f46584699a4951908d274296a297e18a17e59aa68e90f)
(br 167
(k 4 11 0xc53344f8bb43c568bf27e2bca28cf)
(br 133
(k 4 8 0x8d4fc678af2c2434b495b)
(br 150
(k 2 2 0x4a88d)
(br 154
(k 5 16 0x15b19ed287b1062ac2fd4b45cac89591d6e432c958b317e26c4ea8217445c658bf2565349f91a57caa885)
(k 8 27 0x9581bc8f334449564344e8474b322233c1226691d0862244e95618a41a6e1562744885529a1f44299612e08113aa095919e20c9b12a2ec548ad09d1f443a1e04e8951522b53710e20c6594325c4542f93716612a54883112274ab0ab5842cc8509752d4504e96606515227443a3a2a253428939112564af9965588896e12ab4833d371662746595e43c46483136554750464ad1d43e95b0ca454959252d2574a482c902434b095313a2144a8204c5534aa89b0878652046592b2b21448c88524a16e23c3d89310e28c3983990a6291112a29c448a595aa08f22821948887d22a4dc868cf16e3144283aa1e29c5d8951744dc2c64fcc2a3a8c93927a28aa089d222214aa8951452561e4b18550f62143b8a326e23c8789514e224cd21a4682dc5586d0a2504448730d21224692522a2225796112a56c8688545cbf))))))))
(br 103
(br 137
(br 130
(br 99
(k 5 19 0xee2544397662c8f871136144428518ca4fc3c89712605d91a4fc4b9521b43a94113624d1d09b20c538b3)
(br 155
(k 7 21 0x468830ee1bc1dcb72ecb38751625ac4b90f0b10832ec2eca30961645b93f10a16e1cc9129e4d89a94e0661cc244852cc15e5d8920fa548194bb11a12e214538a926ccb0a913f2351d03f91a1bc318830f216c4489714e43c8f8b316e12c9f96b15c15315c4a8630e2518650af24c2ed1d05f2345b8b127e1e48796b12e29cbd)
(k 8 31 0x2c615e244bb0bb1f45984b0bd1ec4b8489521222d85da3a0a94b45e85552c12ccb0434648880f645c27949106469750ca2b2578890ba4445b8510b61bcbb0b126c1f45ea3a112598418f212c2f4590ce1364990f0b31361e4910bd25c538e60af20c1225797a1225b8690a2122378470e62163c87f08f85792aa88489660912543894f12614d870bd49441d7724e2dca30a30fa438488bb12c24a488b70ca5a4888872322c8598931d4254851960832bc5985b0b21bc3a9120a1906a88cb2341aca712e16e2822ec8d24a4bca98a725a50c1d4af0a216c4b88910614c658b310e4d81f4bb1223382544d91a2ccb10bb13326c5b8b343c81)))
(br 135
(br 142
(k 8 24 0xfa1d4990d22443587b0ad1768a8890378ea4e82ca4c8ca5f43587b0fe21c4d8960ea0ca61c3487f10e1ac9917453896952153454b116548c13a2eb0a1362cd250b709d4dc4397a1512ec8d04e9665c81365c8c70ae468b71524ec3284e8fe494274832621741ac990c71d42e25d8a713a4dc7305c9364944c8651522dc7b0398ca26c978b733a1d41395307a4dc2747f25a2ecb30439762e4bd4d40752ec8d136658524235791524d93112226426c5b863a6a3a84ea4a196968670fa4545e86510648c97)
(k 8 26 0x2dc0b931c2f8914d44e50d14148c4e8a9015172538978fa4683e90612c2c45d2961365985487d12a2746f08d2464346910d1232dca08a723e2a426c328bb2cc10a978960e65884d4731bc2cc6b2962749909d09b11a4b48c91512a2dcc58bb24a4344387d4bc3286f20443426c4e97216c548651663d82ca5d4a491526a568952ec258b913a1ecb58a72f426c4d47313a1fc9b9492a62f43d8951762353b0b332c09d2c45b9810f61125c90d2a6454b6936136348910ce1f43989917a20c97))
(br 140
(k 8 22 0x5144b85d8544c728a52cc797927e9184889b9452ea468cb2968ba820d6888590834c4598569711063e84184b91a5c84d8a5a2e544a493f2e2614ba9252fe2a45c8b125e1945693a0bb5948a81bd1715e4e5450734ec2bd8910e07b20c9d09ca8a8892f09d2e4b897a0bd2b4274b12223c82bc2bc7527426e4b8e621c5d49b99613a4d89b92226e548b104eaca1749195d2344ddc50a896e1cc658af0870e60a23e89115226cbb0752c425d1114b17691848966a2829616e4ba2eb2863d4b2224bca1ace28aa481bcaf575a51676544b4234a91962cc4d84188d274488b16141aca28751662b8a589d09f93a1bc588b713659c97494494889450d22b42ce3291a0d64b8b711126c98972151292574ccade5c4b685d0a917229c4d92333a50c2a89313a44459aca5e45898e2221a42445b87b15e2f4568ea28c2a98518e1ac5c9951e51d)
(br 145
(br 65
(k 8 29 0x5181d96e0d650c568572441cd3905b29c3e8868691220d622e4090d27e1dc02685aa65e87d2bc28c214bd4445141cc6b111434408570fa0cca59661660b64c98e1255151d26e26210d11a4c84523a569430e21643088910210d12d4d4730d61642348111217ca31312864885e9660ca21c490da1312647509124c18e8e80c74b559514348452725a4888312624c8fa15a2452522a0bd1cc858751121a4ac88d15a1b43b89312242857cb7043a6a14126a41c990ee585450be5685d0d21b41cc85126454888811124946703910e624858930ba4443a88d0d61944087d1224a8568950fa4444085e922434af2ec216b78c714e15c4695328214c4a87337a144579072742f44e88d0b3444b9)
(k 8 31 0x5b91a4749390721a3986f0a617c9f83b87d10a0ee9a90e22422ea290b22a1b49f8672de54c838850ea2b44985f2648881644b9461d49383b96e41c4484b9265e89a91d28224ca90772c69b84b902046aa2164cc91510a204a32c61dc41c6f07612c2a4630ce4449f853126638468770972f42f8690de4549887d2c425c9d0a30d642c8688118e2dc338750ee3c80d65d8750be4f44b91a4dc9f87916e274910772e421c1ac7329c194514b922a49415a4684b8ae28c2285d1832ec9ca6a1e41749d05c91a1942792522a288468d22045885da824c4889960752b4888444b916e29c3c8774744a8b117a1ccc597b1535acad89d0c6578b3))
(br 89
(k 1 0 0x0)
(br 136
(k 5 20 0x9d0ca45c868a730a14c9e86d0f24d45e826d1d4b44d49306521ab283a91d20c4e46705928c42895)
(br 175
(k 6 19 0xaf1061cc4e89b9962045c823a5c87d11d2b4b28a895942ca0945276968910ea6449e91a62c4bd0d1415844dd31)
(br 150
(br 146
(k 1 1 0xcb)
(br 101
(k 6 25 0x1c8950b2184589412b42f91a1ec1547d0975ac17d0d09615a4986d065204448469360f62e87914e16956436851262224d084b2d617c499411362c48695211a4e8af)
(k 8 28 0x28ab394f2860ca868308be568519321643d88b84f0b250ca587b0a29352961a43ba2e2042c9432ec8312e4680d65c93b2821a4bb2a45386d15e07b306204a48652347d13a11a1f44c9260bb4d4b296d2862dc20c838770bb1ac990b74dc2dc5d0b724c3d8514bb2c41f4a914e1b40b71cc4b91a29cbd13a2bc4d4549722a29da3a0b726a5249e9531061dc992161ec154b915e28a588610fe23a4484b126204548408451f44749d0da4d82ca5694107a0b44389923443455112274578b10d21744086d17a1ec258831261f4338f24c41592650d0bb2e463851902174499432f21045484993a2bd39041c3b96235e5185c9521a4a085f08321c4b91a2740e625c8d2b42e4652d61464087914e2bc25e568830f64d86f05d94f082274a192f28cbd1264c495)))
(k 6 15 0xcb27e1351e46383f8e62f45143c9330fa4e86513f0b64983c9468e829c9b2762044c8bd126a5865ad611a4d43c93b146978ac9351722144a88120c23e9a9392f24349898b16226d51)))))))))
(br 133
(br 130
(k 6 20 0x14625449cbd09509287508222c8b9024191f17616c37893922474af04095e5885d9522dc2928e98e095244ab053caf564438a91625f42588f93f18e2c561292544a18b711e1b43e88d04b4749b)
(br 135
(k 7 18 0x504cb444b286593113231cbe94b22254d3508718e8e8bd05c9965888e8ca2a632c6f11a18e2ae399831560e65b88eaee23ab38a187910a246988aaa723022a6589674d5590ab102156638bd18c1e45319612d2a6ac99117a2c4aa97322260ca593949d1f05647318e61d1f11f50cbd9170fe60c2a65c91d2ae4589f09b2a64745c95632c9994b4ec2ad2f)
(k 8 32 0x868b9032c9b17a9686396f2a61f49f8919961c51d0d24cc9788104aa5a62c8395b266114419852e447c9aa9215547575091a3aa1843aca09aa925f5552d2584ba8952ca2f43492f19441ca9a9e25a0832aeac9232d224e97a6a1a43e86543441c910951963a821d0d2148d22a1729289a91d0bd434af222093a0e2dc5892f2b61bcbc879125475232da31ca489b5044448e8838e61945c8b717a9880af036ace40a4ea093132c32d3f2664bc45d4308f52c5b8a193209d26d110a099650d4912748c4684d8a591a05b8f29692325e194349252721b4988750de264478bb2b418c6588f24e26c9111728c49c9d22224e57a3e28628c9796d1321d449d1f262869561272b2614bd95d2e2594a688d2b6454ab23a1bc8893f16e2828b92f2665243c84aa0e21c9a94b23e53d3b)))
(br 101
(br 131
(k 6 24 0x17228c2e44748725a1acaa8a7126524519410a5a464ec652ce4cc2149d2348688c8e6065282a5a2e2bc2464690211a2c47911d43c123254674832bc398a716656c4288e96252d051190b143d31)
(br 70
(k 7 25 0x28a2544885688c9621ec5386510a1644894b10e28cb194f30a5d43a95524e12e15aa892306b146558a59761744dcb914929632852d234642acbc9195d51d47c2468f88ca9a5d4b295526a26d3d09b12a23a9d93513e1e48ba1e09aa461a43e8752a64b55928a4e443a1a22ea085489b23221d05)
(k 8 41 0x7509714709b9621bc2895722a1e45986529e22c4488baee1a4750f621c5192d2bc2592702e4ab2c4baa328f94b16326c54c5917615e4f88a9220b91628fa3a15ea08a281a4bb0ab554a494f2961e42b87b47c3788f4140974143791115948c518b31762c449d4b0f22451f1f424e5790628e24427d3917620d3d02bc9a94114749c9ea2e2823499b2ca5589a90653c2bcbb2c65549988713614747d0522a4c425d1d4944280e25189f2621dc3f89d0a248c5c89b0fa644aa89190e4b51d1625689d92728e13a1ac2ee9992a0e6588650ea2661d4ab16760c4cca914e2ec59923444a4893a8616292892a2e5942c64aa821192049117d1628e88ea0a8789183487545d0d)))
(br 75
(k 5 30 0x15d172345b98f2f6204828a325e558af07318c3a93107631ca985347ca78bd10a2743e88711624c3b883)
(br 77
(k 6 25 0x21e0790fa1dc13a3a414a28b91262044e9112ae1564649a9452c2504a594927a2bc9892f49c2ad2528e29c438a313110e28c9290a25447c47d0523443d0d4cc4646f)
(br 145
(br 89
(k 7 20 0x21e489070e6454518f21223583290a2a48b89789f26a1cc9d85717654c2dd1d11620454972115474b1016256c2ea1e4e9724646f07907920cad08796249d3d0a30bd464af0938fa47c2445ea32494ad8b110a8284e9252324348a91713d1cc88881162414ab)
(k 8 31 0x8b2351d0d64948692f27a2bc1e41224684744897235822e3a92a1ac469622b297848b1e22e9f84894615e4583b06715a5388b86911629956214474bd18e0be2bcaa8a30ea454928b110a5b84e88d21c234638fa1628395347c4c423e469728788388b95e62cb593d16e145494989564182aa5586b47c9289f14e4745e94b18e4448b96b21e56d0510d15e1f4a98ada6e4f42487521e31c5b94f0832e498a4e1dc2c6544aaa6e1192825792f2962a28e885514254a8a762324dd4f13731c8781dc438832ba4692d2224543292f2aa5c93d0574b910a15a4a93d1022649b90522e28c8d11d2bd1f11d4d443c8b8b754c45d2511704a8d622c5195347c4695615e08541c834c420e468b915628d0d0870be23a495050ab43c1d88fab64c49390d1bcbb0568bb18e8387711720c41d2514b4c49e8ab21a4bc93))
(k 8 23 0x26e5188f4744754324e22c9793d0ba2dca08932a64d411947cb6a3a1761374751f2d656c49a0a09526a4451f2e423a4151f2969388294e23e9e95f11d1761ccad92720c07d1e4b30795543991523e214b19350852c44a89aab24150f10549453d0d02c48ca3a56ca296625449a62048a0a264a793121e4ec5897683a660e624c5188f1bc2764788d0964343c86b0be1cc1328e88e91a2c488a3e4142ed2f08f1d41e49d09d20c07b1064893d10245c888b120a2dcb321a8782f95e11f474a72ac23ca988fa8a1d49a88512a0ec2f95b22a2bc9e92508d4148693122220c87)))))))
(br 94
(br 133
(br 95
(br 85
(br 152
(k 8 22 0x1e4d708724e5dc9a95e1263686b11e1043f8a30b394b2a243c8e8f235c2a8210824e89199a12a674a989a8f65b4114cd052434435750cd4944d5150390d44487f2442c6246ae9272a69a82d0d626a4e9431231b4454890cd1122185b86634e8e8bd8892eaa5859c795554109a92212a3283d0d60ce1b9270d21fc5194d22212a3c8c21121064cc4481f9264443d88f35c5b8a30fe334348a210e15e479622461ac4386512a35ca184fc871ae2dc1c94320c368495a12244d54d1554740e51504585d1123c86523a1b4a68a2079254478891164fd111625c835c87867254a691d0d612a3d814c3c9231464cca692a5c86d14123e52ca3955272928b10b91fd2d)
(k 7 22 0x12548c8b9672e262c56c4d48ea564b56311e2a2a18928da53410e9291227eb086692b10623c4488ea4a9c89293523e938a6893a56a489c92b0b7555150cd24c5450d09591f4e45348a9334d44552508926aa8892a822824991d35c2a64493523e1eca59331262569199130a21c4d50d2d224ec095b44456c4a9632a2594928a696e524a19852ee5f449844a1a2c48e896a7e4156d))
(br 88
(k 5 14 0x1d5312ce17c8b88726648c2c90f24e44c8e84592521e1d49588512a19c9d)
(br 81
(k 7 20 0x850be4950d09d1e40b44e8772bc1223da8e1fc41c428551c4132578ca254091334898ae274830831224781688d20a4b43292b19a348c38298be5c43f87b19a8e89882dd310b74fcaf95529a45c38898a0e4182b8f645424a83a721311748f107106458aa81dcaa88b2920fc3f8572dc8b9252be50c8307b454838632140b25b86b0ee0e42149286b0722f85d2442ee3d863254b9)
(br 49
(k 6 17 0x4a91e274338770fe13219c6b87121e4384e906234b388509d23a23442a4e1a46687b1121474740181f2ce2148a92f25623cb9)
(k 8 31 0x4ac9888911a09ca684126a17c8693f2c248c1f844c8d0c254c388831121748a87920a4888522202093941c13c2583c8750b25548e94d26aa9a6222c4c4770834fc888898af27e918438d70b41ae2884123a1dc9188725a2f89191d1c424a3685f2449d19f2240e24891a4982450d1551b41dc850d71c44358b25643c1786709320c2bc488d6077274a9ade04941c8e93f22a2243892f15c1e87f0b64c824c890aa5c44c8f621a12526a13c2bc512749f8614c44484e8be2d69788d01faf61dc8b9151124fc388852443264e8790fe1c49923a415270871ae144b7057889106644990ea494cd0d71a435c9503294925644c9293a4c4c49110a221412d070f22244a87b05e20c5b8692e409d54cbe96122a1b43c88935c13a1e5532e25848687f27e1c426241c5793a4e4388ea54423a9299d1315f44743d26a5c4829150fea488a9324984990a2344c44e92a2562bc550d744414c910d22e48f)))))
(br 85
(br 113
(k 5 11 0x9335c126a5922444588af13912252c950d245482923)
(br 107
(k 8 23 0x50424c49d1525e0f2d1a6226a28893abe54c16158ca9a8268c418f62c2448a09752be14c359330f20b0a62a0aaa62c97915346958b3a9a29a0955041c94d222474a9a62644c19492be0b4288876343346d1155dc1311122196113124c4c48716eba94d0da0b451c8894936e4ac4957716e584a894129ab39651754d48ea5a0a9a1eba94d0d621cc19390a650c369731354bd1f15b12659499a1a21a22420c2eabd92698841a1e4bc5251d1315bcc1892a8629a50d1f11d12d49449575272624b29492822049aa66a584942188d11e24ca1ab622505)
(k 8 30 0x59c02d3348b98324e59d8b2a643d2b04323c334172a1a6249d3513149448c5bb4622a23c4493f0da4381e54126a2248b866aea544a49151721470ce48cada826145b88717228c8aa62495612ee28610e988cd0da17c9196209891d21e959175d4399232b66445b9670892ca939771674d42e4871434952d0cd1354c50d25e24a3348ea961230b7a7e52421d312561442b87f2e45b9172b421c8f29a1ec578398ce22448cbb14b1d448c9103594704321c51a4649ccd06b4ec2e49388113a55c3d93b29a2ec4485ca3a24458c8f0ce24619c9395e31851aa628e55cb392b2b62242b93b0e649c48ccd16e54d0f0cd22ea183168e86b0da11d230a250ca982faae28e3985722e2965b8a9a5a29a3e0a9923474878bb12a5a4b0a3e604b691524e50505)))
(br 130
(k 7 21 0x50458a0e50c1732c249a0e66cbe91e0c6c39350a49268988996157c4fd5111348c54c7315311e8f95e23450c5849291e47ca89692b61ec6688a8e610e91892a4e518be86ba4a454b79352a248c9f1132dc15e0f24898110a2c5250ca48ce3)
(k 8 36 0x32a5188796e27cb093108b2e41871725544296f35a57ccf99104e5dca3841a0e4391f25624439895b065188b09923a0989392aa5c8870be4196f05160ca391f28c488459512ae51c8e93125a52c4396f23e5d96e1464a92f04390650c138950a247c20d07256106c192f27433828c4ea0e4ac9793e1768784a96291828c83a5a4c48f08984096e4c4af94649cab94713e2244886711350c5d8952bc48ce30870af1811220b49ca1a1242b88b0fe2744a96d1468997516223c44c7324c12b11a5b9312c663caf906474aa86d2ee1c46b5472ae2628387510e2243c9430ce0b7434990b720e19c3c92247c8784392a11a58820e21c9393912a919060f25c82d11a444a08490ae4f8771c66682dc8d13e38cd7))))
(br 113
(br 149
(k 3 6 0x12a48c2bd372aca0883)
(br 131
(k 7 26 0x51c27c91a8647c2f9732f61ecb18b8a761d51d105494ad81e53b25a59c4ed1f33662ca689197656caf1231aeb582bc969ae9f93310509f4ed3714909f2b22b2a39234743a88512a2766b9572666044186751d24aa29712f25349110515e23a9d849a9255cad933106534a2aa614735c41a824e428a91a1a15e98812a9190e504c79872c623c9f96716635c9b95315e24d27)
(br 147
(k 5 24 0x8311a1dc5993f0e624d2315a4944e9632722446b8a343442891a3a25425537123454b3941)
(k 8 35 0x15e15eac86922a544a68a88bf8710ab326448770d75e44797108e50caca0a0dea38b58ea08f2ac4ccaf4951d02246f1ae274a894d24a5587f2d22c44287715a2644a8559465f4bd8ac96e2d69d94711a9b808e6ba0a274569254b42dc7306f1ae4b4518ba02651d1768294735c568a30ea2744292512a5a4652720ab4b50d1151ae888a58b753c2ee4b51d07e6e4be8af4c412517b116a190e53c2a96b0794dc54422d251665d8415256044949b89928e2c45d8a717c9d8928d61a414e4390526ebc8a891f2664ec614b127e2dd7110524a399390874c44c4834748695b089048a0a8f92f08fa0aa985913b2cc224992d2274588ad14e4c4ad90d0aa9812724cc9fab24dc8e9150b21ac8308ea0a3b95e20a47c950564a296527220d872aa4b4989472a28e95b12a4fcaba960af4c48f89521a2351148c45541))))
(br 139
(br 93
(k 8 20 0x43459848a0e0ae1bc4c87b0aa2dcd70da20e9b96908d53444d270329324491508706b08641ca193b23e518ad12a1062443a84916e41c8f9371dc598b113e91841c9190e3381745b87b15a1cc8391d44c4646526623caf09593329a6b94112214435c4a9432bc47d2526a12a23c7b1334648e84889510628d370512822824448691f29228c419755a51508323e91956048c6b2bd3b10735ca9832a6e2c44f8a324e14324e4643f8851463289f2cc49d3311d23448c771271ae4748315b15e0de12657873096584b320e1dc3484c86b0b720c839461232860ec9b9270da418892440ee24c489662b85191a15e4a84696289841caca7654cb488fa22464a895b24e2cc1d88323d051372562648a87715a2cc4f8b12464750f)
(br 89
(br 137
(k 8 25 0x2da5043a91d1220470b23d87523a232a587f0b923a1ec184811bc274892861274649309354c2e50d0c2a8a5f4ca94327e2d65c91135c10c5709d1cc10a498b64182b8930854ec1bc5b23e5d49aa6e2c424cad0932644ac1cc9c9375444649d2ea0d65788f87948c4ed7f04b0d65682b835a729f85fd2356c444928928208de398af2960ae15815c654d4628934b454c9b92d0de52c258731222d92e0d74349191926e47c968552724742b84b15e0579ae3d9322b25042d9220ae4b83d8e628a2644b8790312455b1620b29aea595b1624bc0d93310a28c4b87f15e1cc9d2fc5ac316b58851622449f8b0a46a289d883246a985796b25c16d370912c21029b9531231bc4dc4908125c58a962a608535d4556d05)
(br 145
(k 7 24 0x58ca089728a6683d93b25a505592ac1986696219a3787710f2144e8a28b199a2143a89d27643c9f022835a965c89d2244944649292227c9313210a33495946272578a295b06521a11c838d62aca082f12641841866866ac60f2a09222744c8b12fc2b24d45896128a20d6328627d0515a23250c879532824e527)
(br 149
(k 7 25 0x2ca8e97e224c58730fe2145682fc9d0a62b43f88528c4bc8113e11e1e45c92e0f2a585d0972dc2828e84756b464a583996e1749116b14b1e45fa4e122504244790e649cab12d25e2bc28d374ec23a9284d2c42ac5fa2213549c88a1e17e1ac3d90f26a0f24949a9224641cc8505b8f6a582b8fe25e4f91135c28252c4890d22a559371395ac428a89120f25f89f0ab0c423d111410269a85b4869392ac550bf28c204af145464cd)
(k 8 34 0x12e8e8c510a1d4334650b623a30aac8474ab23224c9787b0b65b4b299a27c62885244419111454348a94d26a28aa5847c9b94d2e6594ce8510ce1945186b58c41a925844652715126a19ab19154e41068c93756c434ad14b272a0882a0e11d4652d10d19a4d50f0ad92217ca589ba3a43c465272fe41cbf01ad19274668a292219a1748f9110e61ac448ca26e8a85fa6a13a4285ba7625ead88c8ab5041e4274894b45688693229683855a1e6b824cb9897464af9071065048683dab64dcaf))))
(br 142
(k 6 21 0x2dc2769f88f96752cbb9390be5186d0bd9465645c93a28ab58358e662c23e2dd4b4dc2bcd70438d719a2dc578b12f24987323e5f92b44c4f8514a5a264dc9988f17227c4e91f2ee4488f94526ea6915)
(br 85
(k 8 26 0x2e4578b124a1a4c688fa8e594a994109511a2e447ca98515594342346907b4e4912822c4bf05c84699a0af564bf8410da56c668d66346b5470d28f9052ca54ca08ce0bf4e44188cafe6348294121aa189f08f9770a61aca19532ca27c99ab25682fd4343c17eac82fd434652709115a9d8c88a2a2a524af91911a1a44494b21e4bc398bf0398a325c448d611c51d43079244a08a691126a28ccf8b149c112a58b11b423c514a688f2e44489708e454878f615e28a8ca3e0b15149c90d34a6548a91124a4d43494112252d2318b2761ec869192d258c1eca326a0a323c8d0e2454878bf1151cc455430a9a963688a94328e4352311114d4651f11549ccd11514d1122349296526a2041ec9d1cc4554314d244454cd09ba2a198a0ab60d21c8929151b44cd4b11514c50d2f35d2b)
(k 8 29 0xbf172838a5a3e24e8c85cafe23e4656b12750c0624890733441c5b26e0af20c2f86292225c25d190e650c8f9114ac58893925162164a18ad20e5042d9372563c8244b90f22bd3b04899a46821d3f11956c8f9ab12e0b91645f8c512250c8f8ada1a0fea9a9621a1ac5b2fe12eb5862a760de21a23439a5a568544408c54b52b04b19a08d274668de2dc5c8731791722c8812a64945051115110656d0d08d5649d82190e2a2504ad09747c20ca088d19a2e40d8bf2a623e21a7250d2313921a2b443456a7e16e6b8b102fc891ec3589195a4645895e2a6bb851a0e21a5ac5709123225c811391ae1c43b93f0d74641986b0a21cc5786b8f65fc4b93a18a2b4a98d74ec9313f2b24b4a893312e254cd88326a224348ad16e2c45c91f1ae4ec579230e64ad3744c0e60e66b84194b0b2234b088f9464093744c28c2c89512250c9b85b2fc50d470ce25c58a0a23c1dc9596315e4149b88d24e4f90f)))))
(br 130
(br 71
(k 6 31 0x2ec47cab27e07b06691d13e4b42aab2604bc9491621a48a8af2acb89414cc52d070bb5f4458a354c4ccad90e15e8885d91146422c6f0bb24c47493a8e10f1062cc9a9762bc3189319a54ca5a8620eaf8d7)
(br 137
(br 135
(k 4 10 0x1769b8a712e48c41c7b0ae2c44a887)
(br 155
(k 7 21 0x23215d22c12d3b4749992d22249cbf88fa6a59c4755311916c58845a5e0de64cbb2cc24ca992f13b5046245253b4744184197628ab0a2a08faf65448b0d217c2d97f3361644186f4fc1229da0e0af0e625e8c9762a2a986314e45447c5d93b2a68e848a7e44523)
(br 64
(k 8 23 0x1662ee4ec469ae4bc8a9230a2464ac9490939663783792212a3c89708d163244a314513548c57cd720cc68378b123e4bcba9512b24b51d0d70574a3474ac8952e6584a188e9265b4ad8b190612724c419aea298d08e926bf89da969f8a28539762345889692a144a1883ade25d670489672dc1a88d23e5dca18a709335c48cbb10e5bc2cd2f18a1232ec950b725c5891d5c42cc47428a6b9662ec9324e47cad9770de28c0eea8a4615148d710972b655cb392722a97849a221070fe598d724e4bc8f88d2ceb1817621946438a88bb2c553)
(k 8 26 0x41a4649c2bc9382cc652dc8a8950ae4fc5f85911d10e2645d86923e4ec389432a60de838af24e254a30952c42465ac650ae584419412ce24e9a9112b26745f94e2a60865194b10e4b84b4b75b42141735e46523e50c8e9652962c4c889748d7111d14348d2f0651661c42c892a284ec585230b24d4ce97110a2c44689518b4fcad9150aea29260a8853ab649c88919194838b092f0bf1ec4bd931061fc319a10892dcce83290a41cb322aa29ae1662dc91))))
(br 145
(k 8 32 0x2a62a61226686d2ac334b30b20f64dc0bec886d0f24dcbc8bcb0a2a2a98691370e2929b51912c4ab0b70a722d7119d2646445d92519a2cc654751f30201a4bb2bd455a41cd4f0731552acb49814ec4983994b2e20e20e25c51d0f652c3295b16e04b334a715551c4b8ca966254ab2d241ca78591264ec5d92546421c4745d8992e26046697f1265794f1242bc830b30a9a4a0412ac3895356441d1911f29d1d15320cc0829d1d145334a894f4dc28aac95319a20ca79511221644a9812b6315471255a426e29d1d20e5d8138a7aa25a48a92d11f1432a257ab220c6695b5c49a8558a1aa24d53b08d24c8113e2c666441c5fc1c5532e217c9793b10655a3a5f50f02bda129e7649b88935a574b2a8a20e4ec58a4a4b48a89f584564a2a4e0af2ed11)
(k 7 27 0x5dc5bab22145f92251c9a9792825c488949159334a792d0de2a63d88722a22ca19690a49562ce35ca49792224b48a9120939222bca988922229c5da661dc3f88513253c6b9431162c4b30aa96f2a653c3b92f276998b125a264a894711a21ca491511617654ca488b22aa2a3a166b084bd332b64fd4b0454ab0ca1bc5995b2ec4b8f60ab244a347c49806551447d492b215cbe89113e5853b2ed07))))
(br 142
(br 137
(br 93
(k 5 19 0x20c359430958831ccad2621bc9b8a30be116488459662c52309215c6b82c5231661ed0f08d4bc444af)
(br 89
(k 8 23 0x2221391126b83c95a3345192e2445c87b1351534bd0f15326ea084e87b09d4bc8f9330ae5bc2d86325628c24c3d95e0f66697e0a2398668c48a099a1844887922c9d82ba3226e878458fe0e69984b8bf1024552b0328b29350da2592e1042389b89a114ac89112b1643b9152e42e47b10f29c0f24b9451acb70b913724c5387f0e615c358c58a5ad68c85b19322a52d2b1512744647b0de43cc19060c62dc6291507e1d4a287115a0f2408af13212e4888b0f60591ec4c8550be244578731161bc159494b922a1cc6b31a34e6149286f4d48305c94e87895aa617216e358a5a8a4ec3d89d92229c4ea3e09d47cbf04095e2742dccd0791dc5392611924c258a30ee16c3187327629c4196f4dd23)
(k 8 28 0x1190959721dc538c528a1cc2f96e296b58594a2a329d85c90e50c2fc8c8ad07a1449c88ca5e988a293710ea081021e4652865b45692e4c45148d0793142dc9897e2bd2d0a720c20c4ba2a23e4ac11a3d93729c4dc510860e64b85f9721724dd3109749412e5c96e28a1bc9b9250992dc8304594b47c9b88354c29c3b9022322fc18c9750c14e1ed6f5944d41e441b0e47c1e5b704b5dc2888b0ee1bc588ad0e22345785f06a2442a8c50af274398d62828aa4618a524b393131a1bca9898ade4944e8572b24543fa0e16f20e1250ca2592d54c57c5114b17c9d0b65ec3d8cd0b592e35c54d072bc204518d74ec28a57879316234274a31712fc98a3206a5886b95a1ae2fc9a94e13534635d452625b91504ba7608d1ec286a28d72be5dc8b2664ed6b0d745425d7b097464730c58b72ee5149789a84b8a29190722c2c96f0ae91128254d774ec2dc919412ea20d312661162fc3c9231068aa6e4990f)))
(br 73
(k 4 10 0x2bc988bb13a17c28c8727e524478d7)
(br 65
(k 6 29 0x230cd04955352c2d87b28663c279232e24d43387325a998431332fc3f88b2cc5d89992e1ae4391529246414151448d2b1ae23c9b95352c13a91b46455071236340ac95ea399f09e49c51c870e63145d86b48c6f)
(br 131
(k 6 15 0x20427d2b0c594b2fc358cd1022622743284ec6f2cc358f227c25c7b06514e468a289d21c0ca1e4a326e2c45f89d4644b4bb48c54d0f)
(br 155
(k 8 31 0x668ac8f225e34a1e43a9a1112534aa8564cd24ac888aaf21535549ca2215917caf13a55846946918bb045848caab5653422d3f26a634ba985336514c58bb11e55ab22eec497b2440e6594a397b3021dd532d64e50f0246aaa3e4b46691531a1bc4e88b1794d448cb115e25a478a32acc387f0ab4bca1a62156a08918bbaba55cc692d262624b594d2ce43c979654644945d9152469385392d16c0c6baa962469d807925c5d966999432ce4fc4e88b0fe23c4694726a6b81e53327ca492b)
(br 140
(k 8 26 0xcf891b0666ca897729a0c1ade5152355448d6b1832a24ad3b16f4bc2cd4914759c28cc50a717261c6b98d3126449693929a514a393b2ce574a4a968f860c24621c97ade6655531e51ca6a3e59c5bd911454ec6294913ea1829d45292314478b32625d88f8515231663892f18a2ecb68ea0b91232acc494d25a4e45dd4329655cb39712925ac978a2a764c4c2a3e2cd8b0b928a315270ab17e2b45892f0b720428cb593b2de0ab2baa285b9469fa461663a85998a2aa878bb0b349c53d6d25699853d774942cd65)
(br 143
(br 164
(k 4 9 0x2a65349d88128e2ed2b14d28e9690f)
(br 172
(k 8 23 0x43c4baa63143594529629cb992d0b35ac9794d12d4fc2cca310e2aa059aa65594f27251c56a4a04590ed58990ee388559462fe4954b14e24a5ecb912509f956aa8bf1551ed4509726acd82b4554b42aa4b5355ac29c9297614662a460bb9450c6559350d25e4b987b17f2444585393a1dca787317254d2308714e534479465d48d0792a6154b89672624fcba92d18ac5829ca88790794949a9530a292e3992f29e2bc628539461dc5f855aae1565da4617254d0f0bf51d43)
(k 8 28 0x2964d4a293f22a4ec514204555510e25c8c88aa93f27650ca58b11024b42dca69452a22fca9977644b930a2ba9285fa6a1d4ab1252b44c89d03395612525c4495315a2044e9722f25f89914e578668aa9352e53105f1512ac4692207925ca19532d669c9594b30e5fc48860d5526a2742a9911621725798508a1d4bf9152ad710a72fe494a99432621455fc2de92aa22b462d3115311a28c4597212e1c458a8615a454979352de1cc6687929c29cc886b27e969564381875759128651ca5957514a69152a24fc629310654942adb925a9c8458ee91822c2c4654c893f29a5c9565e5233061563d9752ce28c48d4b1914ecc4852c97aaa59cc8873162b8832a72055b2291a8a37ad281ac3c8b15449c8af4b42729297e07918a28c4e9850ea2bc4c87148c3d8bf15343c6ba220668a3194b92fe4b42ea98a961c45f89aa22959662462462bc6b8a32ac4887311e45459931316262a98a58b143cbb)))
(k 6 20 0xb710299a96274135494888b74ccab0860f2544b9941286a988b0fe1bcb3099a4a2344c88f2fcb58aa8ab4ec438439760794cc5c9ae2768a949))))))))
(br 137
(k 8 21 0x23233628a4695b17950458a461e4ba8bf2ee4ec4b82dd2b4d45752f23e28a20c5f93109931495a7225435c5044fc2bd4535c5897e2041652311a1e448d1913a58c2c6a99061ae4645888113f48c5189193a15eb1af612a4d435d3f4dc2a69ca961ae464ae9352464dd3b24c17e4982a6a297e6b8968e621a668b90b74644e53b29626a3c89a85ba564ed371452569188c9332b6b184dd3914548cb1a3e5981cc8d04194629c9786f1662c48f96f2761d41d8952324dc2f8af08718a654ae88523e4084948cbb)
(k 8 28 0x455331724d4a99370b312f5049c8a099a26e9a82cccd20c5bc504cd0d74bc9da622da2ccbf0d70954c462a5a25a4e84a976959471312965049c98725a1d44a89d28e3145da460ab0a59564649d98b4c52b26e28a19c10a5ca5625419c4fd452ac5156311a156254bb8a313253c4294b25666866d2b4ec2ac2e49515eac80ce5888b01e1acaf1662729b99b2ee1165b8770661144687b18a3aa462762566695927222c554a9a4651c2e57726e2764e94f43c17e54c8c93311a3352b1326b8239372a61566b8b313228ca590f2ed1f13516b22a56c4694d2960ab61c9c92d10a2344c94d262a9887a76584a3a566649f89d15e13e2dca693f26251ca088d2c220c5f8de1665192f0cd48ca290d17693807b48c19cb92ac12ca7145434279351394cc9f86347c3b88f29e21e9388313e59c4ccd714643893)))))))
(br 91
(br 113
(k 8 31 0x11a30e2924951d2b64ac358469ae59c54ca392f18e1f49f91f25627ca795542c4944f27a568a3056a164d83c9022240ca5552312b35c990d750448d1109187d5649e8a34dc4744d96226a5544d93d26e2928f94223a4d423a2852325628c831565781892d293a7a584aa91f24a4ac9ca464746b89fa825d51504dc7d11d26d1f15e20c5095f29e2929793528225e8a8a72da56c859254142345094b0870fa9392520aa280b1b02829ae42c4b9952b253c3d8bb24a2c45692b0d28f843a464280fa41a460be48d272ce1328f84acad2ce4b85d1122464b44196d0521345385d23e508a30872144ad3d1620fa8885592f1429b9750af51531)
(br 133
(br 134
(k 8 28 0x5f093ab2a58b91274d49985faee1362e46b846a6a4cca8a5a11715228c348755647b15e1552565f8893342b24bc992721949695b0f6b68a68b91274fd4f01948d4b513111146244a698a49417ea389aa7e4bcad94f12d5d49292b4c42349594d1ae53c8987510a3144c9021762e4558a790623e544a796512628cc895b25a0ea898890da1f444c5593227c578ab99aac88990225a8892b11317e98848895a62574c28bb28e4b43e8cd2aa328958bf12217ea698a4952304c898a969a9392aa2bc6296525a50915)
(br 137
(k 7 19 0x9914128448d2d12347c285171050b1234504cd25a35c6289916112d5b44fd0535250902142142a988898a246568b0a7e0a6328a912424650a6224a1429a88b2924444b53f23a2764b4b08a12d24949a8510e682882a2a56c1f4668c54e4284ad01dd230d64144d91a0fa414b686b13650ae60734d44da626388b89aa465c852c8715248cbf)
(br 143
(k 7 19 0x12d15611224e9691d2221dc29282a9a2b2335311cc4948297652c4b431d4b156518b193b26a474668a32724fc889310ab52c5f1351624749294d2964fcb908923a0be11656972534888ad8ea2c4c287d08d2149283e9463144750515e2ec50a460764940ca559112e41b54918a1f4bf)
(k 8 35 0x28879153264d74c456c812aca68a927e4b4588a9a9e224628851462821569889128428c408ee08326654c968911465342ea622044297248c1232de4c9531534744d88b1111941f8b92c249444a62214588c52fc26c48cab4144948a90531c56c414a110f35c5f8ab0bf475490c729a3e88d0ada1e21e2acb9054c9923a534299562442f82d0b24946284dac21ec3e8b11522142049f1122aa43c8d055a624e4b91461351024743a89920d230a319412360cad9061ec8b3341ec454ab18a474a693f0fa48c5898e24a4d4919311025089f81f462936518ad2464c455a5a19a1068e93509dab69694f0b119a98826c5892d5056d2e6162928b959c2643154129a224d708d055a4e53cb69170f24549889120c19a5594d4743349914235c2e49b0a099a15432a6629a3e88524a3143a8b12fc58c358c74bd2b))))
(br 139
(br 137
(br 89
(k 8 24 0x1ae8289104ed4518e3e9352225042485f8914e4ad8829ae2581d4c51ec25c1fc82a760963c8510de2fc9a9113341ed0d09112e3347308311125cb904b8890f6258670fe264249232b620c429352c22446b8b921a5484bcd70ce54c4190d0d71cc1ec812fe4e4a109c8ca0f29d90d2b41ecad93715a2e43c8850562fcb10b90ba12e4c9050e64d4589410970f26684990a1325683e94225a868829ae358a281994212c2b52d0b12fc142408751ec88888a1a0fea988c8b12e44d53715735652c178b90994449a8888563146689148d2b)
(br 86
(k 5 12 0x11a24a588514a14d4a98c504c8b126aa29760930be9a84b4342bd2b0da474638b9)
(br 93
(k 7 21 0x37a8a07cb087708e14b56c9c942448469351323989698e222869370a104c8e64683d8ee2a52308d1422986b9056144142a92220a6284281447310e08a468930ee1b5230c72a4224910f604490a3987d0da434488c52848e90624628a3b8a913221c9b86918e5884c8a9149194414a12b6504af0431231ec5783d96224431c6d25a47519)
(k 8 21 0x5942c9411392821e43d9672be49c97af64743993d12e35c27e8289ca464d4d596725e272b593747c47c9b93d272272919674ec48c4189692e314a0a56276284628d721a998b189714226a6b835c259421a41cc8f93225c3e91a1ae5c497953276ac89107327e25c488b92fc35ca099a2c62caa0a321ae9286b88d2ca5ac4886b8e61ae4089725e4ed0506918e2568698a2c55b10d0468f65f8812764dc378349061e45c89692e1069c91d1fc35c2f852c4b514b187917e19c3b84887d13f08152cd713510ab48af1522c47b0578814e46b048902284234428d6418a2a3a27e1124644ba961cc3395b2461522998e0ca4ec8e9234dc35c52d3943493))))
(br 93
(k 7 25 0x3e815651ab6584ac91f126614878ada0a10a99882a2a1121490d16d464d704d1dc1cc319150864bc368ab12619c4ecaf08d47c4ed5308156420457a6611528c4707721e2acb1a3a2b458a6e1461d8244d724a49c2186d0ab4548312d15b08929a969ae1442185552c22a518af0e6564558ad27a2c48286b106b4847d4d15b434b696727a5a41d92722a4945790e26e47d23)
(br 87
(k 3 5 0x19a2b449a460f63151f)
(br 67
(k 5 22 0x1721943a91a2048891510a4948293b18a66ca9a3e2645894112616c93877)
(k 8 31 0x638be08a9234ac3d99a47c5185fa9225c408a1112558959060d69d96d0c5494091b1266c9795324a454519568f9272ce14c48c6b21e164234831121224ac9a92e1569d86d1271f45889f15a5c89a8cd0d218c5493308d194378790da19a3a89908d5049291515a6b88a8bf4743b80fa4cd1921a214b90ea2b45f8a11222c2494509672769a88c9ae2328286b9320791f4628ad474a484453302590d4ccb58b64945ca6e1fc2e49193b29256c6b9530f62851f09923a1cc4f851899244474b910f2b4918879620992825451d25c1224c98a0a0935162158751e49183110a1624744094518e3584f8f612e2d8890aa2fc518a933435c4087d2852b052c2054112b266399350ce4880b04a26a474b187f43c1e4ad334888a90d612e4c8a1106224ab2cc14b2cc4288ca4e2c44687b4cc1d8690a8852cab4fc338b12cc4687933419a91a76122398828b149435d490cd28c93)))))
(br 86
(k 1 0 0x0)
(br 136
(br 137
(br 98
(k 7 25 0x21a22c4486b8512564749184ca7e19cbf0bf21c3693b1390ce33497097124264750972bc2fca70339120ca19c992c64345396612e22c198870f61a44b4bf15e132498a710a39812c5993258c438d70b320c578de2a617e869360974b420c992044fd1904388525c9d91f31c4ac539190fa17c3687521a1ec6b89309921c5789b2ec4fd05)
(k 8 27 0x990ad91214e918775144583512621a3a86d0a72142a5352340934fc992ce585050f21ec988399660518932148b24629ca58732fc4dd190468e658828a9691d2648f87b2322cc828832624d84689b25c4e44386d1792326748697723e4c5711462cc28cd72e45789893925a4f43985530a6542893b17626c13923a5492d11a328328aa2bc5d8570e624c4da8a0a225c5f90a0e65884d92d1e419439a3208325c8105d93f2da15cbf88b1661ecb8a8a2c5050b2a561125d9055840c614443867594ca8b105a14528c450832bc1ec5f9312762a88d2e47d0b309948c988750755d49d860d411625c4468992764c4970c2aca8e8b8a7211d2fc9b08d46448d9511d133464b895311d2ca4f431c46ac6918a995f56c4649b11d2fc48c350b92142cc8c9aea289e9312462c428d411542fc3d9391334acad93b4d44cc2ccd7414cd))
(k 8 25 0x54c418b32ca5043287d25a958871162245d8c514e31c12b1f4b318a4c49a8bb4dc12d2cd2b10e22c5f86b0ee29cb112b1729191907d20a54822c9394b16220c918cd1729593118e25c4385521412e9585c90527a44855a464685c8a58b1a1e1f4459662bc25d450ab264448878de2ec4389594612eaa85d9550be4dc8d0cd29c2cc4c89714621c4690a14556c5388d17222cbf1334142fc2053320a2bcc5027e5187b0c64b86d14e43cb915628a474c28a9065234195633343342c8aa23a6290509921e28c850214b32564544c87917e668ea1164ac539550f22ad310ab0ce4385595e1565da468f893))
(br 107
(k 7 22 0x8f828c7d06522c4984c89d926668328a152c22d6914156c2829d8cd0cd22d6105092f23e6ac3793b30e5d45791d14e08e8ca2a5d85d8598a34dc7313f26e59c4088b2342964c87515e1bc368bb2ee1e4598d623a47c9781e4a125e40969232564234910e6142578488732325657d1ec4ec5d840916264c544cb78ab)
(br 160
(k 7 19 0x4092226e20c454b390a56d6316b1b44dd1d0bb4ec5c45da5e312144acaee116474474730ae1b44b93d1372448d0599165ecb397f1022eccd93b314454469252ca4f45098324e5a4ad88506b20c9798e2760e626c419372b22a49788d31c5d87b43c49c26e8a9422c4928bb9273345d93b2b24b56144cb78ab)
(br 137
(br 99
(k 7 18 0x5d94231425a4dd230da4ec7d19a4d4b394909615228c4ec9907d314c1881142214ad96612e358418a91621323988d2c22850f0bb123234428c52ce4d45094921e4ec3590e21e21e2793613b23e3e88b1422344281951d3344d841aae60c9e95b4fc1bc628832464d4978752d25c4588a12c22ed15)
(k 8 25 0x9f83da9210a1763383393b26c214489460ce0786684a336288429260ca5f848a321425892d5145249688b43c10248ab22a447c4bc8f94f31e25c8c9712ce52424423e3299a9f8489362c69e82455f106232bfab6a289aa1e468968da19323a4bc4992717624e23eb8a46292292b1a2a2bead813648aa256c26d491624653f1672b22d2a4a76a290f1f4628bb85642ee9794b28ac4a3a4d49e8315894645891666cbf88a91926c2c48104d92f474030a227e4283f82988d13659c1792322c5794531a5d4ab92d4ecb095112f13d1fd0f1191894744d8932fe43ca590629248c48cb125e4b49a91f296224b08c517b544bb9592ed37))
(k 8 32 0xad99aac9512c249c1191562762ad3748c4d9254741954f10a2a22444dc29c9ba46598514ca93f27652c910fe22c3088728e27e5386b14626429c8d2ac4fc9b2ce6690f099840a462ad1d2ec2feb794526e9a82329ba3a2ac9e93510a53ca58a75e451423a3355d27e2acac8b3a769b9352bc2ac4fca314259c4d98e057ab299a4e1593349683aa7e5449289b5a42ac48c8d2b625c0ae918ab2f2214d694653c508af16252cb392758414548ca394e31cad8af5c428ab199b2e22fcb08b195619c8794729653cad88d5251f)))))))))
(br 88
(br 133
(br 95
(br 73
(k 4 8 0x3ea2620e92892a6222e1426392a234428ab)
(br 92
(k 7 23 0xaa16493aaa2bc8b88720e1ec2e24449a82794324644c29a9190f1ecc196d2224ac939354b446893a2e5d92a23e1649593608722e60cbb4945541643529a4fd1d03685d4c41086b2561bc8b87f047c470de5d91715e4cca189b0d61fd5927e1c43c91d2ac20e4a87a12a8a848c31aaa0412ed6922e23c9f94d0f223485)
(k 8 28 0x4553104ac9891514750c8b88f0ee3a95e1561d87d21e53c3d92a05a8e85303a92b11e4a9170ee53c0ce48d311ec8e9521e42548b11d11d47c21d2324a246ad865817ccb21c889332f61749189387205121c2f84b2bc2792b063136378999231ac4c89991e1dc17ca99611f53112308710d4f011c9c9369892322c9d09589526c4388f26a48c3d91a1270a6474a190e23d0704392a4d4af92b09b49c2c98523e1dc8b8968fa89850cab0f65bc8e91f0fa14c4d9130c65d8899471764284e89c8871f44584ea264d4429150d210e0ea899320918864395f22e4141f95b29a454aa93f28e11a4583d21e4ac8392a07d44ca111d23c21c6b0f62acc7)))
(br 85
(br 113
(k 3 4 0x9d89589195a9388b)
(br 143
(k 7 19 0x4956351c8e8b1aea1d4978cd276445312960e64745798504a1441a84513a19c66a9a10e4b53508718e2743387309892a57831c4391632ccd14211d17c3d86912a62c4e87314c35a4619a0f60f63889548d3f12350c0725688d102444a68990f645c5789d09195a9a94619a4ed05)
(k 8 25 0xcd14115a1e44597d26a2bd152da544455111725dc8e959088a820fe19a498730a121c2a83d92a544579962869786685554724e50c8a93526d2b11d06b3344c95122aaf88b09523c21cb90cb31d31026c452fa368958f60b49a85123a174578254b415e26ab3859c9aa8e43c999392864d828c9999622ca88c75d421c9f09b09b4b487a564bd312741ec28c2b4674ac9a88b10e54c498a0ab623ca1a7e08e50c519270e64686589893f22e4bc999751d45c91d11a24cac8cd286144c293522aa6826d4352c82813e4391d0ea4fc4686b0e26683712a2e65c89892b2a65782e45f5dc4ad7f08712a28e988c70a6a1866a4e1cd23)))
(br 80
(k 8 22 0x9288395e4cca194d2d62ce495315044984c54d0ee91898afa24e53cbe9232a6a591f059d3124e644408c72a295ae210a535850cb29e4944e86d1264c43d88b2541969885d2da204669070fa53495a2a1254c48a97d019d150be45c8392b504c70952045849288d2be26496895262918495072fa1f4918c727420e56a9689821c9915e47c4089b0af53c26527040a2648ca39572aa2deb398329a47d5313f262be863899334605330c08aa4c56125a4ed35026d3132c5da1e25a25a4a9c610a234b688f24e24a41d1315b23e6690f14f38d05)
(k 8 33 0x176098aaa2a93523a4f95b08f2345489910213e2ec950c88a68ad2e49f8a910214d1f21c4fc3e92349c32c958a949431c9899a22a27c28632d3124a4acb927e534a984c50f04e10c2f94f26650c4097652c9b065a1e19666923176a081962aaaa0f69a94624c4749196124a1443694f28645442847d233350508ea5a2764b4a389328623cad96110a254a793324a505050872ec272c284b0b24ac8e9752e498a0e0de840ae25f4369410be9691115a604584bc9415643a82d19a4696d2560931f466a3a11a518510f22464153503692a1ecb91362564e55b10a23a92915262898aa84a87d54c478bb0a257847cc70e626ca69410f228c2a258463a3e2e4ba93327652ca090f4d432d311260994d51308541c5684d8ea1f49289507927c5793a0f2234e3))))
(br 149
(k 8 32 0x9f27654c4a88d04cc59a1e234a994d27aba8a58a9a1e4fd550952e45a4764aba6214c9988d2b6535352da5589a8b31968e8598fa2bc518bb22625eb28a7887a769b81728792a4d4b28251465345991d15e1152d15351c1ec234ab29a53c4b95f2fc4641f50f266156668852ca2fc4693f14644d270b194f2761f42a9330795bc334cb1168784d8de254428bb23a2bc5185597e8a8454ab2724d45c87d11a4f44b89a94d2829d8bf22626e8c92d02047523c658710aa5945193d1d14d4b08bb17e1f44e92d5d45344b91517e44c9545c71a2215d4ece689d33a1f4a79712f244ca09192a222a8e8ad2864b44a8444cb26e58c6395b14e2545688511d4ec66aaa15e334a6a625149a92548c838a1)
(br 86
(k 5 18 0x9284f48c196c1a5a1963e93102741d1d11f664ad827a6e29c2288512a5b4ab8a1)
(br 113
(k 7 36 0x48c1ec19648c2354f2e250c4fa0e60432d1f09a4cc28c4f93364460d370839263689b09ba3e9789194e8285d0791d441d5926a11f1e4ab09b25d1d04eca2a0a16caf254234bb0974e42bc3ea7a15e41d250230ab26cab87b2da4f44a92d1230ee23c4a92f27c3e93a13d2542d88b0da2ac2e93513a47c5d891a7256cb187b14e5b44694223a2849b892a3e9382acaf10e48c9395b2da1f496846a7a5151107d1364bc9388715698885)
(br 136
(br 137
(k 7 23 0x14512e3a8a99170e61fc3687d2344dc8c936272c292d098b2a10e9192a2d2c68a987518eb184691d28c246a28a31662bc9699527a4c4c69374ec1149313323a26ec291f1665849e93119a9a88520a0731f43591f2965043691918e4dc17e1ecb291d1023e8a91462643585b0991b44151f1051bc428408be50498a460732fcb31054ecbb0932324ec79)
(br 169
(k 6 18 0x1ed2320a554474c719a49cb3891a1e11e2cc474cb4ec65d4b13327631c9392f60c2ac9191d55c2fd1709507b1566594f26249cb384699a1cc8788f136a3a3e0919172cd1f25c4c4a3)
(k 8 25 0x26621e24610a5999a22ead83c8fa21eb3931464aa84c4cb5742ce3aa3a2f24385597e1664989195b2bc45845c919371664c48ea325d86694e0b91e42cd6720a4dc5fa9e2764dc8b822d390ab254aa85585599a4f53f0ee1565f82ae31d1d14e4391a1f40fa8e9662b2988196aea721f44e9172e523061d3923aaea5e2144ed0506585e43392a4dcaf29e31c18cb926229c6682f8cb27a5e45ca2e9188bae6a388b93b25e51c5550559c0acaba5bd2347499939172a588a90510e20a598550b922d0f0438bf11e5546594f2549d86f0f60359565d49511e4ccb9296214b983aa3a15e938b32ed1f0aead656cca89920a4f49d84dc988c62ce415331162cd1f1194bc234bb0b34fc4993602accb47c14eb994f2ce56c7b13e2142da760e6468bf0ab21e9989725a2768b92f1269a827d052ce24611a2749a8974751f0b9214a3)))
(br 140
(k 8 24 0x2bc0e227e2ba8e99a2545f87b27a1425d8a3a7615e8b88e83ea6e29c579172b65188547d230a753c25493037a3e9389f0bb08e9373352310259817cbb23c4d8368c708d16d13e494a0877335170c756c4088f07b1cc27cb314d24e27d7b06d26c48d1532c25c50c9b95e24c2ed331162ccbe96f24a52ca094f18e55445d1d24e2de4756727e8389184753705daf2594b68cb0be5a4214b312e4fc234cd5149293d45c45d2f14526e2465d84590a176b798b0f6ae82cd2312a26c7511d5f448c9dad628a0de5d93759c1769b848c579425f4b58a712e24cb988b51423a918c724a4cc3daba53c9e93f1363384553d5c513)
(k 8 27 0x22612327c5044f8a8aaa0863585f12e4a88b11e1b42595e28c5988f80811ec7d0ea59d5107312628c4095b1662461eca996d24a3aa2e1441f45f07331c17127a9197d26a1d49288b282a88de08b9331cd510964ec4993725e31c8509192634856c7b21c36a2623c9389ea2a1132da8b89189196115e8b99d2da52caa915266a291f24a142b388f0a249d072ec2461ec8a8399662a4538cb0cb20e5ad9512e4dd1343c048d4545c51d5327e50d072b65049a92f544b09550b347cb88a892649c87897a26454cd043a26226658bb26c23413332c9191312309345c7351444c1ed23196a9aa224e48c47af2674c28a9ada2a2135251455f424632c1bc4688723e898bfa4a534b3aa225eb889194d28e32c4f86f22e59caa9275e4c71074dc36a3a27e009a55d1d0711d52307532ccd30a1ed1f1452545d90f2da4f44daa249cab)))))))
(br 137
(k 1 0 0x0)
(br 135
(br 130
(k 7 36 0x1754cc2a96d2aa525592cc348c712332cbc9712c22248591525a5a49e87513222ca888d1764ec12a6b9712ce4d450933292244668c70bb1aead8a992e0a72443f89b11e32cbc9692c25985da2a8f8a396929650c9e97723a4549d8b350447c46a2238cab10a1f462907)
(k 8 38 0x25656cd72248e9231064945a4cb13b2449a83595a12b4d41962fd234949d9752226688f92b23a93811147c872b649c958bf28e32d2311e64cc296722e35cb49724cc0cd4d4358a132e4ccbf92f29631c93a4635cadaee2b65654912b27235cb18ad2922648ea2a0632fc9388732a584be9a305105fac6274328891ae4c98e474b688ea9217e49c8313550c50d151272229992502a49b444cb05a45491d4d48f99a06f18c3994326c938a103918e5bc9911206689935eba8b3a2a2b2aa865106144448a90fe21c9192f29656c8eac623d112a222c2fc11132d6326c508991064e8659221111cc9292f2962745f883112474d712717544419ccb4cc7504e9ae17e4893324621c349272222e85a49524e5d86549a915444959492a25a4929552e5311c6858972ac628b3))
(br 85
(br 113
(k 7 27 0x2762aa15321c469992c624c4e8792b447c9714b2be6597509d35c35ca327e26eb389b8a34ad1d035d59136234b293552ca2a1a03c9669193749c0aa54ca6832d1d4d49193147c9593b4b4a0848a0a13a88826a4bc37a0a48c93a3e4449509142c32c28a9b89708e4fc9591f48cb69631ae23e9789924e42cae90d262474af)
(br 133
(br 134
(k 7 28 0x23e1274d42ee106658b93461ed352b647ca886698e26a9794748c8bab21b4448a59ae57c2961129395755539093a9a17e9aa2222224e26449d232864ad351ae2bd2d15b5b41352fd3f11148c398d71025b435c9909f9231d450891902579511121ec9d13926a328938d72562e46583aaea9885685ca4692915)
(br 143
(k 8 28 0x2455948c50d5332c5d85f95e5a4b094908d35cad92f272aa83492a06918c1bc9b0d72bc9911d4ec17e31c4dab256c32927122475310bb1511234bca49392ae204b3aaa0af1ed2d27649c48c5f08750d350254d7564989232ce474488e62ea55432823c2f91a35d351550724ec3785108a154348da23a4082aa964c4b90bf11d48d2503aa6211d554bb95708d584475851354c44c8b0a8e918a691d262a5848d1d26a31c8b8d7276a18369315d4644474814940a25655728e54ca18871cccd09527e4ec32d1d24e1554746d123065a3aacb2215e4fd610af22423a5f9222a24d4bb0752762852512523a1ae9a96927ea4a0a15e1230f4cd10e2745c94615b2ea32d530af48c9d853523262668b909c94b254bb15519a49d85066a724c4730bb28c6b93544410e2468e89b24e1d4ad8d72762f8bb29226a31cba8bb1465245c8aaa5a9882b29198b2b65243989b24e4ecba87512a469962aa2646d075494ad)
(br 146
(k 7 20 0x1942fc9d09524e35cbb89111e4088e89d0c24bc939692eeaa81ae5f93a2844a89b2b6a58195312a4262504ab91725e49cb495b274449591d45d8b9050caea6248c7517233421c3a96729623c4d9471ae408aba2e4ec93a6a24e968285232821d49d94911e49c6b85f9128284d5312b448c2a28ea8625e9892710535c2541a83d25a4ac369052ec1c4b90a309548c81105224690cd13b31d15)
(br 130
(k 1 0 0x0)
(br 138
(k 6 21 0x26a1964d42e819a658ea17488889142264286554cb254978889ae57c67d270996d4a4a8298888a9a2e491881)
(br 152
(br 194
(k 6 24 0x4b42fd5528628e55493a4612d49c4d80a8e78ba48cb99612c622c9395919a714afa8e2b29c97d27625a9f93506b9272b24a8e655428a222b4254aa8871725754b)
(k 8 23 0xc7025449d231d4bf13631cd19494d413a4fd350ba4b4cb11d1ec1d46d01bd270da1e4a58c70f626c1eccb24615917eca86505f5d4dc89b26a5792a04b4be9ae4aabe12a93865127554918e60aa0f23a8651451103985d8a698e6b92a25635caf0d756c49c1d4af25a6587f1751941685123a4481752fd352862245d86d1d49114b24650831ca39772b659c3992a27c478bb2861ac31c9393534e28ea995113a4eca583d9064cc4cd7528612d31c2fc6325e50d2b35c17e6ba3a28c54cb7a46316489320ea0eaac84a932256ba8658d64bc51818cc752cad02686529a52c4d862564ce9772861fcb484524e4d4b9075073246a396d12a56c509690994bc57417c65a6a9388ea8626a2ba9392f4ac24c1c8bea8e2557504d36a2e8b91351412a635c999471d49c9270c21542e96d36a2e4a5a2206d2224cc4895325648c750aa2222882d2c252c5084d1721755f14d14b1d49188a22217c5c895194cd))
(k 8 26 0x5f941032a93a2231d2d25e59449d412b615205d2c2524a8955254469334b49c88125e14c1956535c4891216d1026b8552b62e4a49331065949c8a311a32c488af16d2fc9f8f60ba96d17e9692a2742285527217ea0965122204978da2b41942764aaea5b49c95b33444433413623c4c98d0de2ec6387313a88a4e25e6b91728ea088112216349d3f2a23a820cbf16f18e2e25fa7e4b4a4a3a2c22aa63a4624635ca194929a444b49530d7584a39270a34ed35)))))))
(br 147
(k 6 18 0x2324689da8e22a54c888c70ce474539768f857a464944744896525e27cc597928a5a4419612e2444b314d50445d2d13d4fc254d7)
(br 146
(k 6 23 0x1512325b4b494129259c4799a47428e338286599552b662ca5a464f4a38af244475491475845653b27e1ecb4a3e22456c751062465d8d7)
(k 8 33 0x2765784791d266524b395b2e258c9f8b31ae1232cc8e922074549152d25042699d0cb5b44dd11102264cd25a4d4224368af2465d9610d725a9e844ab21631594748c88e9195dcb891529219c2f8af222225330d256c454d70bba764394708b1ec21cbf2962340aa4a8a122a6384889b91529a4d4c4865012ebfa3a4d559137464b310e046a7e25c30a3a5395b10226e6381c51d2bc464488d21662bca6915584d688b95726e4555308d2a6b489b8a722aa3859942668c592a0d24dc2f8c7076284ad8a72ec3351148c03391a4d5230f223c235332a6246518368e62662f99a12333447ac62cc8a87b25a22448c2a5472bc1d4a132d1f0d70890d635c4b85f18e2aa668a708119a8ea3e142598ad93328a4dd491335052f02323aa760964693d25a4cc55511102284cb1ae1ac9b)))))
(k 8 37 0xf21d44290711d414ab88b29e56c0a11051422446b1071f453ca3a7a60c88996265232c64348e8730cb27ab584b091a0aa584f48295e4589e93a2769588527c2465989e95e9885994613e56cb192b2b253cab93b2629789198e13e4686394e1050a2a0a57a4628c9888310a5d84a80cb2349f48d1d2924ec479312ce4f48a94111528486885222274538a32b654c9791f12208348c8f9491024d48a9392224349e9252b21d4a089525a2a698976438254911ec4f48282b46b0961749793e214968a728e28c3488312a1cc468a110e15a6592624a23a12e8f89510e829372b620c9991521a4445392b35c2cc9b09692b1464f923122858a58859424dd27)))))))))
(br 103
(k 1 0 0x0)
(br 140
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 113
(br 141
(br 105
(br 87
(br 131
(k 8 27 0x5b89e0ccc59333024e4a59a32f62965188ea7e296928771660de0dea287529e4a4538610e624cb3a4644c475311291629382951d0734144e88f0c724c23d6d0bd4c448c9514549c898c624641427e8e8b724c89891a4a49c4a94d60c56caa9952c255c3793129e2ccb39292824cc9387512a2744145a9452822549496748d770588b72725e8a314e2844ea1a07953c988a11321cc948b129a0eea38918ea23a4e8a5a8a17a898aa92a29623a3b8a3ace44c3a8b32d56b03192326244cbd0d61fc3b8610e649c4098a0fe4fc938b133a56c3c89cafe1394b57109d564494c518f2544fd0510551d0b09910523c898b10ea254598a1102314bb)
(br 130
(k 6 26 0x5345989128e958bd5b44c89599614a538c88e229aa496f0910ce8987508f2542f4bb0753152f2b248c85853a761dc39925)
(br 99
(k 5 13 0x1661f53711d44c454a112242c42d2529a10b28c8e98a1323c88e96213a0fc3a8cb16e23d0d)
(k 8 36 0x5a9622645e82845dd1128c0de5dc8e9354341ac4acb54544c94924a2442625194a938b589e10d14668ca0a4e2e82d46327e5245d9550a24a4b592513227cb113127249486a165b8a7051ae29d85b8710b14dd230868af96e29527216ab852c9199149cac83c92742c658a72ea4ed4f10b2ce48cc514b137444c89290a65c49d9832ea514b394f27ea383b91525416a8e86d27e2ec8692544c0aaa6e144ca99d31e6649993b2264b51128a4a49a8bb2a24e4be991474488a10c792b4449a88f0f21b45098a26e5a92729e53428c8e84d09353c5086b1362cc18c949111662f84498a2ec53d670ea1669d8474bd29e3888f12b32c4751314e49d1514b26e4d4a294d4c42f418c4ca6e2c49d95926a49cab94725423a06e62a6e29c8994f29a4e837a9218a4b4bb88f27e564938b728e2d50b03e96a2ccab9751762d24895509f122449350ba1b45084f98a2743a84e90b23c658a74352f))))
(br 99
(k 8 26 0x468c522645d1d2224d49686122a26c5384296227c9889491506594928c0fa4987f4dc53d754744bc6b08f41c4883786b4944bc8e8ea0b34443e89d24a52cb110a11d4950508296e8994a1822dc41ca287b1021d49697f28629ca487f14762c9b897a9e5289126a14626d250a3946454a1a7608f2944c92f27e644a78752ce4d44da4e16e89832ca288128653cba91132a4d4308b713e29c3b88324a19d1d2c4226be90a18aa6a7220a0a7226475715149692526a5543d927091304c68892fe1b4588751664e44749d22a3150d)
(br 91
(br 82
(k 7 21 0x18b22a4c4ba9550e61fc2be95a9667c478aa91527c4dd770bd22a27d4f1172344888a92b4bc1f5131154d40895b52b2264b4b786d2b24fcaa8910c09a55150724a828398588b62442345f16f28c9c8452962ccbb859a4e20a478989054bc0f49384b45422abca262568885995930a554a49392624949a8b11464fc9198f2965dc9f0832261fc20ca309f48d374744949387d12251cac9051274b50b)
(br 47
(k 7 27 0x8516a22e0ba0932d50d28c369852aa1fcba9130c64a453a3a05aa3a5452f246146969572525648b9412c2524a795514e8293524a0fa398bb1120fa8a88f09fa0a434ab87709e32c3c8a70e21cc418b12164dca488924a4f8a288992f2d45d93524a53c3688110a608b3)
(k 8 28 0x26e20a07353c9c88330a1dc4795b296554bb8a2a6e20a8a9110b541c2ee259462964dd1310722e4bca147441485117226445311f40a5a3a564a094725a5a88f1324bc988851f52726a49411d49cb787311d284b091126623a5344f88f0e22cc229694e49688ba622be429151f4aa8bb14e8685180965e82f52c2c9170c61328992f2461ed1d09e2245988f12627c5d8a71a44bc4bc28d271320aab6a8a5e45a4b328623a48d0712f20e2e88e8da15122652c839832464cca39432f22ccbe89f5148514310aa488ea52284a08a0a7208528c3ca6224e4bd2d12f26232c9690b5544b537105132554bc90b26e2cc9c8792623284f894a0a4b4368a70ca44c28d2749441c508a723c91)))
(k 8 36 0x11d21a4dc494295432564dcbd11a1664c8a2a6210a5382d4611420d4b492b24a20c9b8a70e2264b111d1e49f09f2548888e88291d2c49294d22a4343887511219c358991061e44a89132c0a50fe13960c831322043ca6e2145dd2b20a26eb394321a2629282d4a517a4e898a165243149514522416a8e9052924b44c87924a5bc4296224409e5e9151c4658428a292d1254e48287d4ecbb89da16454b327ca324e25e608539768b89b00b517c9f17612c39a3a49d1712a24ea3893a4642c2787f1dc4743c8a320a8394b09109324e5292b17626c4f92f23c43513))))
(br 130
(br 87
(br 131
(k 7 21 0x89474244a685b1844796e30c294a104f24c9d8710a542c3382450b2542f46198a0fa3149190d28a2d4388ea0b728a1d51d252314a090b26619cabb4a0fa181184a29422f4288398f21c45a93e1512162558120c09542d3b14a5f4b587514731442cbbab20e6b18a8a3a2dc4b5710b744c42d2312d5154b03c97a264a88b1142254bb)
(br 65
(k 6 23 0x474aa8215c4d58389611fc52c4925a0fea69252dc6582e9421422f492945604bf8530d29b86b21a2545d88f)
(k 8 28 0x4993e3e8771124b44085091d1fc4883b9321c4928494775540da474a512c6247915507d23a11c77146494bd1892925d4ab82451d57c5bd4d0e2584b494125a42c2d50d2a24d40c20fa5294d126434b714207a5a95f26a54433a8a30226ea59352166456315f26a53c9513713626e859514ec26ab7a2613e0b527c4988f122504aa89925a2c25e96e14a658950952c22449b037abe5b47114f42c9aa2a19628c388791263223588f0a51744ec9525a14e8689112d2f0a50b51f432c951d448c434b72ec0da29a8e9351362945d99d14d4341e96e2544792512f1c42d87527630c52cbd3142aa16eb192b2f46583c92a29eab85ea6e22a338c0a8e17a1e44a8c344c2dcbb12d2842d87510b5342dcc50968f21bd0d09f28e5a84894629a176a38c321a9da3e0508fa314a509f2dc3c85392223c3884ca4a47c9694d21a19cc7)))
(br 99
(k 8 29 0x18609116d2351323e5046353524a13321492a1a5b85d88691a9d82dc4fd1321613c7d24a588619131d42dc5092f20e47ceb84726e16c5888d0de28d4d1131326292d0af91a12d24653497851d4b4dc2f82e83d3143d88f2345446296d2f25650d2dc3a84c96249461a3a23a18a898a69868a84c89f1a426c1fc4d9130da4549691d244a70910c3284b30852764cc9793522a51c454469472666c4b08a718a5442c87730a264519492da4d44886d2829b8b307d16c329250454c54dca2812c7f2844dc6f136234928a5a522aa6144d92f28e5ed7502ea964cd591235451d05ba964dd2d12d47ca5)
(br 91
(br 97
(k 7 17 0xba494a593711525221a28a9baaa4949588ba9a44c28563214534bb0991370c2508a513e628418c50c23f81f54d21a44c62ad210aca89593714241c3c84c92207f2951d07f2ec968ca26e1dc4dca690a5a4338791763784892d0911945d8c51624348989b1322851f)
(br 93
(k 6 18 0x25e44c249592865849295710d17a8f93f0be21a4288b89b2864942fa9a25e62883246057d1d234448850be47c4792310648a0e2aa44c4c97909223c4d9610be21545)
(br 143
(k 3 6 0x2965e91531a43491)
(br 137
(k 7 18 0x9102456d4bc5e8fe2da3995931a4949a897a8e0a320c4a49a9414ac5154732626e48abe29e3124bd452ea4a4929514740fa5198112636ca3a7e11a4bcbe93f07325e2e29fa3a10a4886b19c2b6a294928e26ea085f36e4fc9293341c06f19d452e656c4987f4344dd4b)
(br 142
(br 77
(k 5 11 0xa6a9e57c1c4a485aa9a8a85148d6053733a5d44dc3393230292943)
(k 8 28 0x20c1cc8d2ce9b90d27e11a4fc1fd6f24a4a50711e08f27c4f11209e598a58ca26e538a78a48e65144dd4b10615406929284146a58a5a1a978baa2a29624c4c8a71b42344b49ba960dc2a9b734a20c9f86722a204b78c516a11a97846b2a16f5c4bc9290b25444186f089454628afa0e518b30bc9912da4fc8a8830daa694214320e518b52aa5882e8c517ac08399951461c4589436740de4696f2a250c6293f25e52c9908d26e53ca294725e4cc9f97917917a2785928625aa88bc9328b8fa0b217460494896b0aa587117a29611a514a492f28c2d86f142194368212aa0d4479224941ccb1184494524a892329651c99ade29251499b0222e9f822525073174ad9712f24b53706f05b26ea593212d117564a8ade31a54494b12514b510728648c16d2926652ca393f0830991fc9fa6ec983783f85d13e1bca792d3629ba2a2961468a895ade4a42e92d2a2978398449460dca78a12cca5))
(k 7 20 0x1170a309f1fc5886116a0e6b384d06a17d2da5aa862565089131a0853265b58d23421a6e1462344d86513c57c2f53f1b623c9493524614f4ad1708d4bc296469222d84f9752c2234146b08990d6c692f064214509661170d52d))))))
(k 8 28 0x214278911621f412c8327e1d4508950b62f25d98610a528a30be1bc26e2868e9252944a8670e22441ec8f13221a21a2587b1661945448f12616ca198617a4ec5a98f2d6204b69763f8518c30fa4344894d2e210a33a16042ab22ecbd21632ca78b31462c4338b528e8f822e28ca5955126264478fe52a5e05396a8b8990832ec8d0529462cc8f84f0e648c458a117662827c4c8b11861865e8a48e25351d07f58c2c4950928e2428618a505293e428a58fe2d4214a31b651d4509b97ac082968e94629c8d125252534969931422c42da1613e30cc510b32c2d416623a4b4db8bd27ca30c616c474c5132528518f61d43c8519221c4494c090a2a2538db19630e619434ec085284c32ed0706f2c69a8468a126c5bd13))))
(br 90
(br 87
(br 109
(k 1 0 0x0)
(br 131
(k 7 19 0x1bd3b0a793e2169d89da8e51453c8ea4a14652927246a58b5947246435670b72763c8528ea2ce495290930fa1bc3c89d85ba62434a38a3a8a1468e8b58ea49d4b09da964759114928eb3885a465e8a7847a4e674aa83d23a11e01a4f87924a20cb727614c27e5ba8a5883492d10b29e4f9232540a213e8691d52c409750f20fcb39230a34a43a98a18a51d13)
(br 86
(k 6 13 0x6b14f25e3c84f91312523c1b41441f4a14544dc7918c52c8a94125a48d292dc51c8990b24e12c5389d11e1689503fa5e9d88a90b28c07c75)
(k 8 29 0x47411d5ad4b30658cab93126a504a32b227e8992308aabe3182896222a2725897914a08425826d371164f85392626e628588ea0a58a3534b717a1d40c63eabe29d2b062aaa11d28d3719c2dcadab24cc256b89390b743453ade272a085ba52139474a6a5a5445fc3b8a72824b49b8952aa9a89ca1611d4dc629392a29d94902dd4b434ab92b29229ca09554c44548e8b118a434b7a269785b9692a24d44a929282524a791325a2964e5370b75bc4793b24aa3827cb70c61469b8b112a59ca388aa5e44c9a90d04ea6e9d8a7a568f89d89294f292505470a3294c8823c9f92542cb112a2c68a886a3a106b3896a5e093505130b8a169b8c18524b6a56494ad9832c629a2891f29e68c1acb11255654b08ea96a39292e627e8586710b50452d3712d26e9c898a5e2ce4344ac9aada8996e0832dc9b93148d27))))
(br 91
(br 145
(k 5 22 0xa107712718caa91d1065ec359362944f94f07e4fca48bd252494a19370a541c8b8db)
(br 82
(k 8 21 0x4789785643babe59d1327e3f9550a14dc8589f0b223a5882ca3e11d44c2de969550f6504a58e6282858a586e0b50712f2964dc4312d11a23c4dc7f2828b88e93913e4d4929632aa42c411b622e25a98859d172ea52d1d16f0bd4750711713e409351634bc8f88ba5231627c19052cbd0de4183f49c4745ea260830b25e90a22a4e49b14b25a1148d2f222a8594608d52c17c42a2e1065e87f11e53c8f88ea5e24e8588e8c623a22e9689b096214a59292aa4d48f96236c5b)
(k 8 24 0x13f28e16caa95f4344b4868632f659c5d94b4e4494ad10b27c2b45389f0f65049b9551e449441ac621aa783e96d2c6524a19370ce8a84bca39392c65aca49292aa504af9432ed4505ea6e08bace9b8ad1362e2a588aa5e6744dd5528a4a4a89792863e8959172fa5ccaa8b11ac1b55454d1760cac793908a5e453a1a296a48ac8b6a5a50c629950f22b4979492a24d4ba93f176554a5a624951d04fa964b42d9372f22b4508cb41c6d8959390c608957c2b45d93619c499294d49284d8da0a28689297a0ad5049c93f23e5e4929a92924d4868afada8a89b95f22a5e45d86747513)))
(k 7 27 0x27213928d072ce4bc47856d6d25e2e94f14d5549892b1454543d9431624f9230c615510614b20c3e82aa624f92b10a4fca2883a3a0690ee25a3e93e4ac2f88310a2247f09bace8a9462769a87509b9469786312326e5394a20e3c8b38a724652c3192f49c29c9b12a20e6584da261365d8db)))
(br 80
(br 150
(k 7 25 0x2e85b94a5ec9a90b2864ac8f8b892f20e56c9b8a7102938839711969887b12f24c20e569622861225b87f13642c93b3a26a8688a86a51426e4ac42d0705a528a1a7629c3d94521a6089787f2161ac9388f30a5d48392b2621cc5da2e0c64ec9507d22e618578568b718c5891707e114408c11864c4a282d1263c813ed58b72d24d440a2a1b43b9072625148e88d53431ca293a16e26ca3)
(br 71
(k 3 4 0x9d04a8a547d15)
(br 74
(k 5 13 0xc10c30a51fc9395e2ed151474d44690725248c5889d)
(br 78
(k 2 3 0x26e2c51d)
(k 8 32 0x2bc174b70b74ac93a5e21416e8e88e94725e31465897a6a4a46255f0d65bca524e47c428524b099d2e2635152ea1142d92923a568629768984bc57a6e9d89b9310ea4ec5692f23e2ec4586304f2764bcb7a3a1bc8d0ad1ec26e2da5048f89326a568610ad3152f0ee26e1f45d88517439891106524a193e04989b93b2943b89e9791d13220ca49435541394bd1d1552bc4193b29291815a978b709e8a92723e4c50b06596e4fcbf93b0e620c2dcaf4345344dd451765d49389398a8b857d1d13e6149199d2aa214c196721a5d49494d41c12f1132dc44d3511a9b941294a7086815eb6a6e8a8c714926a9395a196ac856a265d415a8aa820af2b50722e0c64885ba8a1ec2648104c9364986290a29c790528c727259c3e9274749197522e47c4f955282214a690d30c2dc41cad29a2644d97526a14a8990d2c41594749898324e9b862a164a49d94514541c44c7b0ca214408a70de45c498910fa434a3)))))
(br 137
(k 1 0 0x0)
(br 145
(k 8 25 0x2c42625e8710588f241d272bc2949b26a05797a8391124e1bc9a8a510a5b815a5e9550b15ecb388e92513a5a48894a4d41b88b0ce578d60af434c51451914749289f14a9f85691124e164988811262c46194926e15a8395518a6385b885863a22304a50b10bb1e424d3f0c7a1aa789fa865249b9312520b7434a1a5aa285b8ca14a3589d044555474969070e649c4c8a70d65e83388b0e641c42c790e22745393e15a3a8989471625fcaa93b2142a28e94529250c9b93b25a9a843485a5e16e3c98a468628b111a8b856a2a20e49c4692a23a234db)
(k 7 22 0xa316e14a49945262644a78790a385293e638b72525354b05b94d0c68893615f28c9397a1450b72954b2564d44894726e1365c46089328a3cb2607e2f44889b0c653ca693b5bc2dcbb0a317a53815aaa852a4e534388cb42d1f0ad0b15bc4f94f3261e45d8bd45c2224eca694923e9b94f122654ba8bb28a978478c72561dc3f8a721647c6093a0b149c2c4b896e4c50d0a536c30495)))))))
(br 138
(br 139
(br 107
(k 8 24 0x1b4b72845684b46f12f59c4096102dd2f4b412a97a2224e4bca69614f48f93f2ec286a097527a99859c8897691896946558204a12142ad0b13e16e3f89692b2864cc3190b0de1b4428c124649ca50b19562c6998c317a42c91a6e05b893146568c32847302861fcb085527e5ac9c9334f4a523e508731664948887b1761ac518c331c25428c60860a8621cbe88323a0fe9d8c713d4944eca70448f65989992b1ac4eca1a221b44f4609372924ac1fca12142150b0952aca504947916e5342890a25e498830a53044dc8906113e4a8ab1765e85e94f2da49453a1a6985b8a1a7a16e4bcbb25a2f4a792316325a5bd2b10642c2dc5e8428a34bc5d92d29a6983e93f1569b81fcbd1cc4fc8f0a185d28c9513731d05)
(br 97
(k 6 18 0x4b416e9387f123314295370c54748685597a9e8c721611d4f45345da5627a9194125a4ec9b8b194527a4b4bb93b4cc598ab0bb29c50cb18e62466390b12a2f505)
(br 74
(k 5 19 0x8f9825f45e87900e94e1d4b694d23e204a10a34149184f9262148889919624e568529561a65d8b5)
(br 142
(k 8 30 0x2fa50c9988f5cc1534e4a18bb2524b4d30f25255f1735945dd630a32d4ad897a562b4b389115f47c58cb38a2af2272c88bd15b2d43c94f2924f41e458d2f34c31d8715b2f2b7828cb724453ca1a7e19650d334dc58c528d32ee4bcc39672b61f4be95329e634538c72f61a114abca8a5bc9f852ae22d45e48f2da594c092d09932cbaa0a1271422b421c6d0e220a448811374e44dd290968fa3983eabe34cb70b71a64985a98252461cb195f27e27c568c12e66ccb585f0d21d4398970da4c8829565d425e5a97a15a15a4b4b72454d)
(k 8 28 0x408a494d0ad4bcab0e625e509a3053a5e5c54112b34c15625a4896e684888d30e65d87510b12d4ac7d09795a6385290a17614a1f4ad1a66282b56122255d2312b30e55c9993f2163143152712b1b4b18628fa2869c87517653486821cab06294a4b8a1a6e27c8595a0a12945690a13e2145d8912f42b4888f218a49c53cd31761e49fa469d84bc509232e24f94912e2569396a2924b50504bc5e8c70bd24a4f46293e20c1f4970ea69831c7d12eb695724e24427d3f13d304a50bd2ec2f4b511120a21c658bb24a23c9789f27619c4153f28235820a6995727e5f43294912f49450c971962ac2149fa7a31c4784dd7d3142f49124e52816e5e94a2a86718228449448a8251869a9a434244428751421f4958b51e545)))))
(br 133
(br 107
(k 8 31 0x9285092d03b86b292559132943387512618c2f4950a548c2e87d10627c5995e14a23cc110a1423994310e1564b4598a59822f48b0871fc050aae08461282256b484b06a5b86329a1dc4a8b31168287b02dc294bd2bcab0f6174a69670fa304428730fe50c43a2208998221caa8890ee1426289b2721aca50da534598c321a19c3887b2226384f89589d85ea221bc9f16610a5b8c74bc3596d10230418e1fc9b8b34940faaa90a4d48884952f3043d9390b1a5ea08a7a9210a304a0ace0ba9594a0bd12b2952f0ce59cab08924a524b68c109f1f47908944c16e23caa92b0fa979390f2524a692d28424a2569791e27c3d8a12ce4dc3b91310a4a86289d97a829a61420632bd2f17a27c6384789f21c11313e214a48515fc10e44d2f38265428943256259421e45e9164443589392a5d4ad)
(br 99
(k 7 29 0x9b8b6a7225e4d4939692dc69893a4607d10e5244788b1461d49d95ab897d07d5344288112650826e9c8b719623c69942194489232ba5d4b3847a4e24caf96904dca15fcb495f29648d2f1465f4a50af55434c9f14150c928928aa95a5c49f92724696852a0a0872b44fa1a226414c3)
(br 161
(k 1 0 0x0)
(br 79
(k 6 24 0x51a6e4e452887155444b1862b0e2cc508994bc1bcad2bcba90d27e1cc3388b29214b10d15a1c4a08cb24626eab9250ce0ce698ab0b51a649a5e296b7882a7e578ab9164444147353c3b967)
(k 8 24 0x1225189f89b89b922276aa889a1a2aa4fcb19235dc2944b15549453cb707d2ba534968bd2aa2cc674bc44c5b89b2c64343c8869324444a8931374fc5192d17a494ad2bc2ae8993f20c0bd2b4b198221a18cab16626425eb190d16355c48860a922ae96848a6e5b8488ea056942524968a32dd4d0b744453c978358c52bd2512521a2ae4bcb694924a2545195a1dc55ca50c11d49b8b32d52715711313518a14655d272bc314bd1669b85696d25425e89abe09922d5513724e9d89b9275bc53c938de58c494889390be969752ce9585780ce5595e49d2f0af28421d6723c5548995d21a2145993b0ee1f44389797a14a2565ba4e17a6289592f1641c4750cb25444d6711e6984acaf1290af2441f4672de16ea697d4bc26e57aba226a093510629e698899352769f851a921a6b38b18ee16e4389d91e4b50505292721a4b4b72ea4ec4788b0fe58cc3)))))
(br 137
(br 107
(k 8 29 0x25c18e9d9872f61ecb190e52c25c69a46614288671161a6538bb15e1c43f89185155c938438de28a48c9f8670a220493a4a0ab94a9d87124c3c81ec9aa765843788724e4948308915a4ec2b5250f65044a8bb14b1bc938911021412f2979372c22bc3a93b4d42ed231392f4ab05e9821fcc31292824dc5596926a2bca28770f2204488a114e214388bb41429c5285190a5ac8e93326a47c15e8284b52c295750c11444ac650bd14a9786f08514228c418872925d4388a70ce614d30a12469c82f52b0de4e46988714e48c41a6e106868698af14228c3389327e5584fd234944d4a494527a0bace8518339429c85797a1f41f4a50a126e6085090a494c512f1561c4428872b4b7)
(br 99
(k 8 24 0x438cb0e22dc53818a2dd232d64ed1f23a246319791394bc2b5a50c50ce4994223a2b4d287110e378919065b4182629350964bc1b46710a0852dc978c50de4fc32c6507d14412c750b725e25e62932142a595a15e2b4830a109b18a60a769b85052f49c2dc1ac4d942618b4a1a032cb7285372ea494c496d25e1ac4087512630c2852727e2644b88b2764881168e8cb1364a4d29692825152f12e29c618710ea4d4418852c255d0508f96e30c939760b208b264658a32b629c6094b2ea1d45e53f47459d6110a19c9290d10649cd3)
(br 91
(br 82
(k 8 23 0x6d8cb4dc949232ce4cc519271270cb1614e4beaa647412d1f0af5047d0af272c48938939413046b13725248c93ad224eaf8918428db2925149e91f1969b941122ab82728f99305648c2795f1461d9272ae4fcab11d2ae8282bd632ee4a4b392326649cab93f10c050a7232cb3933146cda6e57c8295727e47c55137246699751051a60d32145387718210c4d887282282518964cc9389107d59c284ad0d34dc1f4c510547cab82651d15a245234bc4ad25)
(br 159
(k 7 21 0x9634cad87b2824748f8bb1b64d44d84895624e57cab8ab1a636caf13943426c48caf31436cafa0a13d19347cad32c19c2ecb517d5045e8959220a14f49a86918a4e48504b34c504ad4bc11426cc530c25e82aea2464e525)
(k 8 25 0x31458cad1b654c8e92b10a16a2726089784acc52ce578772f62723986092e18aa5ac6272998db0ad0ad624cb03e96a24c6d8508c52b4a5aae2662b45190a2661af06a1e4ad18a5783398212c3149a8790be4195f1332143147f15d28c510ab16a24c5197a1534ac9a93d1573144284b2662448e8cb5e53714116a54c4295738e6c4bb0ab976304508b50fa0a148cc395a141584978db2dab18509222ae9583e92b4dc18aa0a4a9385e85595aba8318ab1272f49792521a142338a712e6980963eac64d49994b1961425d8d30bb2d45156d14b20c174388a11222651d14f2ae474c52ea828659252461e4244428c56148e862a720792ac509232b455c929352c21dc9c98223a4e45d96a0aa2824bcab95a524929390ee2f4828c10aba464dd8114612c5109a92f1462a68ea6e1bc938910b52ec3b862a0a24e4292319d1f)))
(k 8 27 0x17a978b50bd05092b294418b092f2543e89596a25eb685da3e26a8e89ea1a079474c530448c4c8951c4af09a8c5136509270af20c504ab1b656857857956ba829e224b493313257cb095629c12697aae1229195e1c4418ad5ac4742ac994143d89790a0584ad1b630d352bc5d9332ae5eccb03e94a47c5a9750da474b587f20a1ec428a30a52b49705d8a515a6093f2c64ac9b96d13d314ba97d2d64749d93552c27e9a8a326655c3f94f16b52c3689aa821f4868bd1065b4bda7208691d32c5a88b4bc28cbd1272ec428c10ee1ec4b88334c29648cab18a2b4bf92f33615e5a92b2f65b44d8979a64e525))))
(br 143
(br 107
(k 8 23 0xc10ad284388632ea4b42b48b1661943792715e1162e8bb04b4a5304c1853166284c31231ac12a618f210e1491748ea7a5b85b89f28c294295410a307a2b4c51861469d89ea6a1461a54d0ad4342dc6d13d25a3d89509508928d110314790ce2ccc19572b43593515e2545ba4610e3a95607126e628910a594a504cc93326a5fc578952b428cb725615e9187d0b74b42acb30a115a4f8c718218e42a5e0ab29407917ca326e19c368958a52bc398a49765b8750a496e428af9220d2284ab9631661d44887d5342bd230a54ec2444b8811c41765592a31c4fc5089f30c55d4f4142bc4d8458a5a864445b88295e558731431fc19d270b70fe2947b10a304bd)
(br 87
(br 147
(k 5 12 0x5ba9a5845685ba7a4ec929110bd12a5192b0b8a5a3424454129a3429b888a762228ea9624a474b5)
(br 142
(k 7 20 0x181524b7052a921829b8995c41465a9360b52565b8bb2761d45d26a26ebc8524aa94a1d49e99625e57c9c89ba7a1429a85f2b4284558f216a1365692e02ac48658bd2ba4b43a8b54141532dcaa996ba8a5897ae216e8293d0bd5e4c4a9a0f236a8293929a3889a83c96e5f42b4cb444524285390fa1565a850a0a272478828e21e42a69e95529a9785095a4d40c15c52f0e225c9a93f292918b89852a64acbf9232664f4a793929a1743e8ad444c5)
(k 8 22 0x132132254551561a40ae3496a32a5e89594a30e1354dc65a762eca99570ec18e528c530c0ec58ccb2568289a8ad16a26c9ba5a25a3b89184a9563382953b20a53cd298922232c7d0529424e4658870ce2925689aa461c4929371552ac5e83e96a16a348a78ad24a59caf93760432da506f6245196e15f18a4d49da9e2ac264630ea16e314a50e230c1c49505b8d24d92e092aa619c2096b2561743e8792dc9d93731220a6192305ea764d8a799628c4a86192e69491)))
(br 90
(k 5 10 0x14a9b96709a494a7957052a0a23aa58ad0f24bc928a49765b895)
(br 74
(k 3 3 0xc32ec32ca5)
(br 147
(k 6 17 0x2a62ce28c5e85595a23aa585d4dc0f256a8212210ea097614b2a65685d1465c4c897f21a50c5351d1672952d15f1434b49ea5625a4dcc32dc2b53b)
(br 71
(k 5 19 0x5554952c82a3a68c3e96e5fc888a325e0751c49f0b76042ac414c325ca08828ab4ec0a5414b732c2ad25)
(k 8 35 0x18618c2949f25e1e45b9630cb1630fe2ec9d98619c45a0a1c492882a6e1962852d1460244872c652a7605b8bb1225243a95358c9d9861b4458670e24b50525c558bd1051893021569cad653c294a12a657c9991125e0971461ec40ac62f8558d220a3989b0a321c4dd990da20a3e94d1372b42aca995d2aa534bc90525e9684b92d32c25d7509715a156519751965349787d24441421d3719c5246593f48c3142b4872ec1f4a485f12203d29497304322244cea924447903c95a304518ab20a20a4c8e2091136a4937132304b8851a5e4449c8732fe48cbd1872ea4bc96852a0a22c21cab097a0a5e85984089b2ad1110530c3145092d1434143a9760a52846188912212e5b8bb20a6593e1822ec5684bc9e88b132528bb0ce5d44dca493b13725eb594d2722769f95a0ad4e4ba85129a50c9d875137314c12842945f13727622ca31492463d89b9862923150531d1d)))))))
(br 109
(k 1 1 0x12f)
(br 107
(br 130
(k 4 9 0x53a5e17c419490a18e29f87326e0bd2bd57)
(br 151
(k 7 21 0x13709992527c5592d23a3045985ea4e6988114e0b64ac4994326e1b44387b2ae194a512d0fa1b44292a08726cbb0bd2440f6214a528424c5585ea4e204ab93f26a244508b719c10a928a71261c4888911764dcc709290a304448931228684fc9395624c428c113e2bcad)
(k 8 28 0x178ab1bb1454945b2ce1062ad790e231c15630d8f14b69c388a7ace182938b38ae18c4942b5432dc4f1670ad1432ac6184196e9f9a51660bc1f0a196e27692abe27eab8418b0af2494494a78b62cc2f4488e219c2f49515a5782f49334a2ac3d8c31572dcc085ba8a2cc8ea7213d07ea78530f6254558a796e4ac4945b8d32bc6f0af13d1573153f3021ec8e92717c0772f496a4a1cc4884b95e31c9a8532ae5e4b384b8d350c4f4b727c4cc4cd3d4440a5a4a5295b0e21e49a8bd08527cb38832ae166558730ab2ec57d3353c378279430ad27d6109f05c298378c719c1666996e4e431d110be4384d89f1254fc2f42e89534c4382b53d2ac0ad3b28631cab84aa4e53d37)))
(br 157
(k 4 6 0x9b90e63852d2755c9c905)
(br 146
(k 5 21 0x1372dc2dd8727a6242acc52ae5dc4dcb52bc459430e630c2dc910bb29c4189727225e638ad)
(br 147
(k 7 25 0x2b41c5432dc2d4af1862942dc5792e0ce1f4830a712e558750a505096e5689730a6a45e88321a4882f52f15e2d4b789314a1d44bc9e95a30c4189766c15a9787535250c4198e1768898d0a515a1e4c192d30a15ac495328a604608aea224d4b289712f59c50d4b1433145a85f1068e816e5687d2864b50d0ea2144b4bd18631c5a8a512aab8b391d5244f48895723a50d37)
(br 134
(k 5 19 0xbfa9eb08c314e3044c95e4f44b8872ae59c4196b10a50c488ad)
(br 171
(k 4 8 0x1f4b396e4e4a1a6e28a958ad)
(k 8 27 0x174a184e45d05696e155474af21c59d7f27e272b585b9395844454f16a13e82855a869b888a56286a586b12a0b719114519cbd18a4cc4587712a284af0ad21c28a958850f622c2dccb2b665c498ad1222854f05098a05ba8ab796a32c2bc8715a2144885e91618a82a6e23aa584c91d29c47413e17cb70951669b8c51822b41f4a10d32d4af133296a788e94e1824585e51d4d44d4699260ec9689b2944754315b26a4dc1969b8672ce1ec5989eab61c4538b725a6994b02890e53c5387116e1943389113d2b49fa861372949f92d2961c43a8911964d5050608fa4298e2ce20a8e89518a2b45a9761a61c42841f4d31962ccb72ce4fc9988515a52c3b8af9761a653857a6a17a45857937314255910d317652c4d8cb21c2be5792250c7908e83051d22253d372bc828bb0f619cae8650ea26e5e8951320c51c49f19623a36891060a6e264459330f61ac6589527e26ca794b0765292d0bb50c568a72ad2f))))))))))))
(br 147
(br 145
(br 134
(br 131
(k 6 13 0x25a06f52c53c9115b4745846b51429ca2a6250c29eb2ace26614e31cbb4bc214a594364416e8e95112e2ec25c991864a49898a0ad2bcb5)
(br 136
(k 7 18 0x17617f51c5588757c608b4a9ea28ad0ada62b28514a727413aa289b1d459cd2a3a0d7176a29671b64c59511d1ae304c504d89d10e2ec5389912ea291d18a57896a8605d91a5bca186916662c498a79a32e65bc5b98b26ca58af1434b5450fa2b52f)
(k 8 31 0x2a2568b79220e242c3e8bd1022243b94f28a30451c9b06098a6242e86d2ec3049123a30c6d8b113a57838a8616750c8993d1b62ec9d95f26a29eab94e28655cc706715e31c5d8910ab44ca38be1d453ca189d1621d46d8c309719c698bb2141562fa2e0830fa1949986d1022c44693b0ea214628578beab89d27a25cd7057859a9e5b93229614ea18b506ba7a4d4c192914e1e43e93b2164b4ac89123abf9a931a51c2e8b10be9f869446a8a18a948b526a6446d8de1ae1b4538bb0912f45741564c8c10a726ca5a8a1829686084d86f2dd3509117c2ac6d85b18a278968ba4687d06091a13a508bd14e1b4498af0fa244ad02eca70539768990b2b65649a8b12345989a8c72b46d90a28a56c628db17a21c264c71d40ce3128e96e44c9887509b15e568ad9765a8508a7166274b088521616e6b87515e3144d8558c10ea2145889d18a26cbd34d2f)))
(br 142
(k 8 22 0x83883ab24b426e59d5b1e4564ab096ab6514ce9591569c89b1821112c4339a732656418a8396e3044d8ab644a19350a19b91422f56514a514a4a9e2d464414a5ba0e9785092f1621494bd450de4d45a9762be08d41c5a98132a4d4a2a5e63c0b657afe292234c88be292418a192f28a68c9a9332a22d4c795b106a786650717a2ec558b526a6156752c2ca5e459d2f06553c3e84d0e231460d8514f5ccce85da865bd070968a5a76838839764bd9115626cd18d64fc6d93d)
(k 8 23 0x1564f45ba5e1ae41caf10655c35c418af2fe51d5f0ab2fe5682bd132a29498a27218e9e98218aa78264c54fca1850c14450a7253c98a7a17cab93b45c2dc4ea220bb1ae27a9c89e93253c9f8ad31494b1a28e5a90b0b70578574bb2dc63a5e29c29c2d4b74e42dca4b1a89862aae9a8245071392546088d06f16210e1069894f16629c4d94a29e3c8ab041a622342a89b4441bc952b441d430c70a541d2f0358568a535cce979166284988638b31a629c618bb1950728626c55a921072dcac8ab17653c4b8a7286294b516f16a295171792b6594c69c52b260c5894730a6748b9315149f8db27a4d52d)))
(br 105
(br 131
(k 8 24 0x16226424a304578c514252849a824c435d0d16a5342bc4bc4bd3f2fe53c9994d1acbd092a7e4189293225e8885995157c5da96092b422d54b4b42d812a5e8478a718e17a2d492a3a444b490d1329784798a2ec5b0af4dc8994b162ad84946f29e16d8b04444b434979133061b4b18a52ee0a50d6af82594f54c56d2f1628e84bd1d12f28d3905197a428a58a511d1aeaf8a0b1a296bf835a5e122294a690a4e44e50d2262c525059d2f2bc5148d2ec23aa583597908e8fab1a7e0d61d8730ee63cb39131765a96e1650a3272528528da14a488792f4508b129a2724289902dd4b2f42f52f2726441944388f0b14e4a50a09aec785ba26063295590a54dc24c5792a9286b96512a4346712d10ab888d05184f31e1e44e94d60ca786f12a2525888d12652c9796716657c4796a0d72945053926e6943c8852d2284a68b527e4a4b888d12a14a0fa4997a3a857898a1a1a43987d11a204ac8a53150b)
(br 133
(br 90
(k 7 24 0x4941ac4948312b29a06b0fc832dc4ad5714b23c598630ae5782dcaf1cc2262dc4495f4e49282f29e2ccb38730f22544988d11e37828c8311e1cc468951dc44d2f04a4af21a5b9250de59c598631562544785197a234670ab30451c750bd2142ad17)
(k 8 32 0x2dc2dc7752c2f94f09e1bc5586294a1ae978c109345c0d64896618a2ba5bab230a2dc489461ae58a4a16313151c419652a6928b130a154b38c519c1e5372e20b717a35d25162959290ac8c5294888c10ab17a5b91727e28497a720a3314398930ce1e4588c116e9a858ca510217a4e89108f21c314ab2b259c959131422c4294c12524e48b8ea25616e328fa0c50d64b4c28892c62dc9c87709d44d250f228438892a6e0e6268a3097a8e4c49c9832ce44c3b8710f2204508b2047887295251b45887d31c11e2943795f0ee4acc68c74945189d18a2443e8a121416e928b327225e6b88529e4fc8b8c73222c45092b2ce1f4ac93553418e9a91a1112c420ca312511135c469652f4234b70bd1a46084b4b72442747d1630de564979350da284478c52ce3043e88511a4385b93f13a8b85898e868478a58872264fcb39172561f49c97a25a609290854d495))
(br 71
(k 1 0 0x0)
(br 139
(k 8 27 0x156978888de1465387310e25c15629cd72942acbd12517335c999432c25b835c608dea78b50c527666c5287d25a2d4a78b72864f416e488a30fa3143a82f12a2744c88516a1ccbd4e44ec4b8c716e58c3a94305e24435c8893916e2d50d5c44e43f0d718a2f4a78b713318a57ca513c2dc3785b09e2745a84b18a1744a88513218a44c530ea50c1fb1651c418684ab13d1329794d30656496a3a16e29a888951321d49c87728621c4b89116a35816eaf92d12a9294d08996e8683f12d35c1060de518892225dc468992ae54d5f29e2cc4e85b8e667c28d671622542b8b39265e85b92e06f294c5092ab24f46b8934752b12f21a2844b95923a2ac5a94f2624f4a191317a1f43b86b13d2dd3f02dc6f2f4ac8770ea2d4968b11422ac4a89712f314bb)
(k 7 25 0x9e979ae1f44d8559221cc438830c5136505390d72ec2347711125c2643309919c13c9fb0617a3188698e25ea384390a1566085894e17a2ac6096a18abb89289e95712b494284cd96a24a2785e976af93f27216a2ec1d8a34bc26a9593d0834943b8978e214ac18872723365d8d60ee2ac9a98f2f256c468a52c251cb391121a31c279396142d4528c28a14d57712f19c5145a92f1f4b7)))))
(br 150
(br 109
(k 1 0 0x0)
(br 131
(k 8 30 0x29a0a327641a16234538b329601bca3272694b2a160be358af294598a70b124cad0a109a15a5aa5e0a503f20cb52743c83585296a2965083f8a58a12952f2f68e85292a29a2d5450a715a0a595a2343e94d14e20c5196e14a6094224c514b10b12743c88eaca254870b12c6928654b528a2350d0a6860c318b32c6a594521c5389d12aaf89315e50c9716319c10e42c9f9672942352f31e167295c514e2bca69b52760a121c2952f0a12bc408a323aca83598f0b6c285089724c3c84390b18224d6505293b2b4b305a5143e89521a2749104790b16352caf96a216234a596e29c3385aa5e56419c870452445697a16e1bc5898f15e2cc8585289a1c44189d0f21628694d2ca4944a8bd12e6b8594b70a2b0a5e8af1022d45097629a25cc3)
(br 142
(k 1 1 0x117)
(br 161
(k 1 1 0xb5)
(br 133
(k 8 26 0x15a0ad4445791f29a30420d2527e5b85591e14aa39712561569c89291f112174ac90d13a5c44d9471664d45694617a58858a2e0ab2b45e9ae0bd434494b74bc3e84194d04d42bca15b41bd850ca2f41050d0a51f5390af2565644e893304a333a1e42dc2764aca362c8f94d494162aca8e16e4952f12b59c2ae57a9625e8b851966106534608b701b5640fe9294a1cc2c47d0de26c68d4b2ce45c9791e09325e5795a5a8558bd1ae244ac8a518621c3f9671424bc5691725414a2d4b718216aa68419464fc5e95f22e2549791a09c8c115e434a113a5689b1461c43c8d725e24ca68c324a444c7)
(k 8 28 0x56d312761cc958ca5689586f2942c48d0a552427252a7a21a4e84b8fa0792b44a9ae27a97895846962a2858986156a68b2828ca5092174bc95b0e230486911292b385592a60c4e53d0f20ab4454509553414a9ea5e5e89895b31c2569c8c12d48f8a3a6a0970d6256ac8a290d0b219c3c819c9721c5d8c716a588acab63725e853891186304438ad17a56c3fb068b843a5e0bb2ac4f4912724ac4190d28e1cc4b95918e16a588c32dc2da9794d2f654c588c118627a5e89d13d4ac9d88333e17a2b4398911061fcd18c716eac94714a6b8af4942d421c868ca514a693726a2549794224a4d84b95316a5454b))))))
(br 155
(k 8 27 0x49416a578aca721f49f97120e51963159444488c714e29e6b88d0284a356d1d15925c2cc564265250874449495e6fccf85b8a52525dd3f17f234494bd31e53c2853525635c2b4ab286a58929861310b72850712535c4691128625cb10579562c4a587517b14652c8e95a0f2619390ad42c2b4b50889461565797a1564e55d1428f862852c8f8531222d456a4a2c4438a72aca187d1424a89a94d282594b695d10b584ab8951222d4958d714e50c9cace17a4e4b8a8a04295a35c609772fe42c619712562d49498a2f49c9572ba898949352969e8db)
(br 131
(k 6 26 0x24c5e82f92f2dc58a3a5054b0bd5146293112a4a42b452d634942b50b2d2106898b314e216315392d4488c32b221c6d8bb)
(br 142
(k 4 11 0x24a2663151114a6149e9490fa284a3943)
(br 83
(k 6 17 0x26205144c44cb511351d250a559cae88ba7a16ed184a8b527a59c99ade16f2ac9ea760ad16a9292e1254f54d146234508db)
(br 160
(br 80
(k 5 15 0x2929795714513a635132762525a53d2560ad2c653c3694d2be51c9dada615391452bab0889a3e62943)
(br 99
(k 1 0 0x0)
(br 166
(k 5 21 0x5b53d31a4c4c093f16a2bc42d6f3065591f22252c45c83494b388d25218aa2939)
(br 162
(k 6 18 0x2dd25026cab296444c52f268ca886737a585130b530416a8995127e60c9d9591b6c689c8bd57415e978bb2a651c6d8c310e27e5b84d2a29a8488d723c3047d)
(br 70
(k 5 19 0x1132dc3a8a50fe21c27e9a95a4ac608970c12d44895623c9d9291b650c31517)
(k 8 35 0xd72a642c3f97723e2ed1328cab132174ab93d1b630c8b804a91362cac93b28c28d1f0ea5a8d70ab3142f41505e14c3195e2641ae2544098a174318bd28e1cc488ce0ad3151713625e5986d27a1ae264bb0af30c6da4a21c1132ac5189116630c8f9474944d8db08935c3e92e18a5646188712e2b42e95723e4f55d02d45b462a16254ac94712e2b4af16630c8fa4a35cae93530413d25d2550c0931b444c87166928d71762bc609571464bc594aba7a50c0bd49452aca30459953286564b392f2f24cca89292728b8911252c6b78294bd09b2b4ac8911465842496742c4e485aba1390b6a264e4ce92f34a5bcc69171b5251b61742bc811460da529792ce50c8f9512ba5a87d2dc1ae156a58a30b54bc9e91f27e2744ba4a5749a92923c0952bc2565797a1462bc870c525c3149d16650d2504ba2e5d88f0ad47c9c8978792ca59c519ae57511))))))
(k 8 32 0x2ec4e92b12a524989290b19530d763c434aeaca4fd252a20a2a2862a5224abb89f8d725253c4a86e0f2c4a260a22b292a9a1ae1822dd2542c14a5787f29e6ac4a95716e4fc3147929a54460a6a0598fe54c4ba4a27416e89aae4ec9494d14629a9f83f93f08743494a3e5446095a1132226290b14a1d4b093b12a29ea291a1312dc60886835a4a66c1f8632fe1dc4d87d28a4a4a3892b1228e858494af5343053b09b2142bc9720c53571057a265685685695e8f8858ea2265d8db2d416a5b911176049a8e30c4892926a859112bc3e94523c21616a2b50d2c65b8d712e2548f9421ae3144289517a5c49495129a284a385795a1f44687f10e2452f1352ca4a4ab94d4f4a18c7)))))))))
(br 153
(br 131
(br 98
(k 7 20 0x9d34c6ba8a28a13e4ec948fa4b86b93230c48cb70f22ecba8949420faaa8898da0a12bd4d12f11328e28ca689908f2946b90e47c8b93b1862dc4f97a2b41e448c8d0974c50d0619765549194f0bb1324a4528754944f88d0af53486a0a15a13e494568672bcb5)
(br 105
(k 8 27 0x22214a919470872743d94d2724a448d5513244c3a81594b44eb4e438a39392aa5ac528a391e2964c8578bb07e2ccc78d713213c4b13a1325893f14b28c21c8b08715c4bc7b12f44cbd0a59222ec3a98f18e1325896b5342dc2892312e43448a5292828c56ca594a48c5897a27485088a8a2529891a06b97a5792f1461b44e8a712e4fc21c8f2ce50c5087d11a4a85b90d45c2ec1f448d454bc235552b228a44d4f0af13c8b8ada7e4b444d2529a23c52d0d41415e494b721a4b4b5)
(k 8 28 0x26213159c9d92f0a552cda84c4ad69435d5909f1e42948329a2bcb28c34b44b5450ae98618691a0a4e44b4ac93150c52d1101ae52aa2469315044358912314a9b89897a49415a928544569290d652a5a3041f421cad2bc5d92f1462baa2857a1a53410d13e6192324a47ca7a0a2b4978c1214434578f202d9312bc8325e624428a714a50c3d8a32f44b45291a05da5a0be5685b29a469251426b8568469ae515412dc27e2bc5da0a27419751c97a0a20a3197b27627456aba8984b4144af09f2f48996f0bd4e44b4ad1765b87529a0b74b5171054ec2050d14550cb5)))
(br 139
(br 105
(k 8 31 0x196414b196757c9b96125a55c5a94921a5344e4b110a20a489430ee4445e8991390cf8be8e8a6ac63028296e51c474415632c213c9c94744c196489390ce51c4189516a5380c25b91112a4dc89abe0be4299b3162646094335c4353b16f27214e3028688e93d44ca092d20a226b78b52ac21c9c8bd29a27a8e8994ec35c4148729a4283588731c4742d53932c2729e8bc90a226b3889ac258c4a8752763d82f53d20aa488ea869782dcbd20a29a8e8950d74e4294b514e9580fc4a9ae264598a294e1ec349852ca122828c50d71dc988b512e5d8488528bba3a5ec5253128c3c87512a2564b88890e2c69784349c9ae48c598752ac4749905ea56274438c514a42814ab7a7a29c4a8a12d214686a7614e1d45899623a4ec8696a2de1545a84b8b51852d0a1a3a14a50cb8963156264cda5e828428872ec9f)
(br 98
(k 7 35 0x13950414a2725444c88d2566645d98135c474972c64fc9489ea6227a479564ec3d9461744284398627a3589e8f20a34dc9513105593e9bace28a28a98aea26e6387d09ca7a2b43c93f09f4452315f2ae2146392923a898a2a5e02354d2dca19514741e9570b744c5286d2ea5242ae89a824ed051051465ac959312b62149c91310525e23ca28d72625da1a105474b5)
(k 8 28 0x4444bc658c10cb25c6386baea9693b2522741ae445454348d2ca2845a9130bd30c25ca28a6a6e5951d2720b527d4307105d8a718e18eb5853996294b7a3a25e8985290a302ab91a30d0508d1114b4a28c3272a0825c5596b3164fcb189918228ca516a604a19452c24a49c88f855a8617665a3a146a685d90a1ae23e91a1a15a14a5ea821454b486a5e13d2948e8d72865345150d1312d4c093910aba84753727e8989c98618e256428ab19668c4383991e27e5896b07b2fe2acb488e9962eca094947c21c6d048ade2f847c6196928e4ad4d2ea57c3c8550da614b297d282525810bf9372f25451d28a504a4ac610a1864b8c7146528bd0cf8ab5bc2c4bb2c647c42a5e0be4dc529591765a4a097510a614a496a2a2564b496517a56ca49412c621410a439764dc419472564fd1315914158ca394d09143557414b7)))
(br 137
(br 109
(k 1 1 0x137)
(br 61
(k 6 20 0x7d16a4743b8c524a9781f52f0a324a8e88341408e978d319c5ac972f611d47c6308e8c639897a9e4acb71865bc1f93b)
(br 91
(k 8 25 0x949429b87933a4c4df86b24a2b4a099f0a52822145e95d017cd74f4948cb14263c27aaeaf8a28bd256a38af92b53c4749c96a4349a89b9860af4744288d2c255c9a92521a504c71472ae8286b85e9054dc3baee05ead61951d1a35dcbd88e98e43425d110c55049a8328a5a4a5dcaba0a26e414c30c712228d8f1412d65ec9b86b35c4942be3baee5da3e20a47c92a7e1562ec57947346294698bd0d30ce2883396a0a1474b499b3462b4c78d60d32ec3384e2ceac8a28b528e2445693d0bb1ac528cb0faa086990a2b62b55f03ea0a34d3f0559a6122828a718c1844746b176136558ee3461c4b39694e52f)
(k 7 25 0x18a18a68cd314e4949589da9620c314970b49a62b8ad2bcbb88d0bb27628c1412de21a9a95f28c9292b067264c510d2c45e8ad23e15957d4b1674ecab35c4bd4f0d70d34bd3f0a323e18c4b8bb11f264958854141394ecc51224348e8b10a54144ed7309e2bc47d4b1762b44198e0699ae55d5f31e4fca78cb4dc4dc4dc889ae504829861161362ec6198e4ec315250a513c538ad0af4dc868bd1ae57c2f93f14125d4703b8672bcb5))))
(br 143
(br 150
(k 6 18 0xbc95905a8912565ba9a29ad884b97529e48ca992f674c2a3a55c33a5b9860a358d250b52ed051822b4988d7)
(br 160
(k 4 9 0xbb4f49594d3144bc63a0a4e45a931)
(br 130
(k 8 27 0x2a21764bcae89b276195351512f432cb505e86523c2bd5725662865a6e1363d84a8a50fa26c5a92e05291e6298e0f612a5d91a19617661a8606292e66c1c4912e657c508791762bc32cb54745fcc304891a52c5aa6e1361dc658c516a63cab17a0cb18e8e94a48c30d5715919d14c2bcab0a557c9f94d0da2d5250a895e53ca594d16631cb49254bc29a055234cb27e1c51d136244618bd2ae5a492a1a186a4861a6a5b816e9285526e5443d30e5c44a8ac9511222849f27618665863a5e42816e2be2ad6b17ca993b4744281f4b716216e468c70b74dcb48851c45d55510225e5284d8af0b757c42a4a32c2acbb0974aca49352ae254a3)
(k 8 27 0x16e2c431451132cc86b90a30c4753b1251d45f4950f218ad784a8f64b862a7213ab495d2562625e97501ec35c8d21c979390da5d4c50f25a4ae82889194335c21cbd0c517a578389861ae4d87b4946582f4a5971256ac89d15a4ecba9391635344692a5589e8cb03d4949c8bd2942dc52c972562149d82dda531422c928852ea6b8951949a89282f4cc951474638af3165d44286296915e9296f09726c27d4325655d4b1915dc0a34748d32c16e4d4959570ce5796a2965ecc49352722c4af8bd53c2dc48c19ccb234a192216e234474a69390ba30cc5286544234cb26a59c9e8559222688892505128619c4e58519623aba9692ac429351c405996aa5863a5e4f41d89d09a6151d29e30c7d13558d0d08d19948ca1))))
(br 156
(k 5 20 0xd318e52ca895d28e2f57d2c24ec989492ae5a4a08a12aa2d492935)
(br 107
(k 7 23 0x27c8d15661c2c4af18a5b85b9a627a4b89e92a26e298ac91d5ac53c6744457428a2dcd343434d552b256c9694109913e20448a4a4d44a89294a2b42349d2a252450a5e12f13c5587730e31c3988312e18aa39352f6544b38ad52c6043e92927620c4b8b113225e33a7e0f21022152525a2c42dd2912e2844e83895a234a0869aaa18a528952924dcc4834a6a5455704e86997a2944a87114e9794926e1cc5089727e30cc1)
(k 8 31 0x8885e95e5045a8911a6214a881548d0ce07134cbd0fa52ca092d26a2b4628b514549441459c5289b34c434bc87d31229cb3a221a64a9511454d42649d145314a384f96a18a508ad2825785e8b75240d349462a3aac8854bc6186642dd3d2a2504a495d2964944e98b11632c8895910a97ad60b707d4344a92513a62c6d88b10d32ca495910a97a7e11117a2b44294914a978db12a60830c2dd45444568a296a4fc5095514e234a49512524d44bac222225e82aae2b298818124aa385944fa8eac95d4c4a093d444979351252b221a97a8a28eab89a8852963144bd25196294ab93753c2b55512f4fc4d4c30b14a414a97971292564a393718655c388af18a8298e2ce55c888c529e4d48e8a72b6294ac8b11471829296b2924f53b)))))))
(br 156
(br 105
(br 131
(br 142
(k 8 26 0x4b87f07b5ec408a316a20c5388f052d2535c931252265b8578ea0fa4585aa2e3144882dc8984ca5e48cc18b50ea2bc1bcb311ea585b12f05d24c5a8af16e52d5b0a494326e56d230b6bd8898f625e9483d8b32c40fa5b84c926518638972be8b94a0ca1664bc2442d8a326e26e1cd5b2dc2f88f10624c58ca707f25c11ea595e25eae8c28a1246674c122e52845c4c8ca1ec5798a16623c3da4a25e56c5107b1623047521c16a5089114620c3b8a70a12c43885093210e988438aa1cc2045f0fe14260ca687f0ee28c3886f132578918b716a54ca691732a28cb29590b557c9f87f05aada979451f4cb12f17d2d452cb722e2450d0b52ec4bc439132ea594928b10ea5144c85289d11e264389130a51a52644e86b0f64384c962328bb12d2bc23c9786b2ea1d4898b111645c5d96a244bd)
(br 134
(k 4 10 0x35c4b49308597a4bcaf0a14a4888750af314a2943)
(br 166
(k 2 2 0x5652d)
(br 136
(k 4 12 0x45c4bc8b8bb2be5741066b94a264bd14e2742e8b1)
(k 8 30 0x2b29691348c0614d75bc519131bc3383f17655c279832f40d64995915b19c518cb2bd251314dc2de4dd250b10ea35d230494875bc4193718a5e83a95e32ca50932d43f84391e50c2c6c5a7e17a17a6b945163134b695d10a28c2f5372261fc4794327e5b824d5314556c6586b2264fc5a95d2aa59ca194b2eea78918a518a50cae93f2ce44d2908984e84a95e6b95f16629c314a32a624658a4a042a8e6b9230f650c9b8a3a265dc48d5f05ea4a948a129454cb504394a224498a72e2214898b113235624aa594330e2faa994f2f422d5d1252ec628a14c45d006f44c9d05ba5a2148712a54ca5057a261fcc18b2898a8e54d4b2522969b9230d757cbd0bd09935cb1057a46ae84e95d5652527e85844d234bc28aaa8a312e51ca99850fe23c9f8cb2da53c588b72162bc988fa17a0bb2f4518b516692923286176628968bd0be2849b8a314f25a9895718e24aaf93f0bd2d50b12d1f44b52f12532d17)))))
(br 139
(br 107
(k 8 25 0x89a3a4ec958ab0ce1cc5d85593a03d2643298a2fa929410ab18a2f44489d56425e4e8911122be1983d14253c8e93d0fa17c4fa8a07b3156705e9325a4a086518a31c6b0b9a3a31c9289e11d0e64c96217a5f4508bb14e2ac4e92a0653144fca9863a868e937016c3d16e2ccda93724abea7a18a509411430fe5153b0a54acb494604913f2c43186b14259c3e88929428c9517631c262a9a3a4bd2d13112d4f5110b28a24c4ba8af84aad2a285e8d64ec858c71761252d24dd4527e4bc6502f244538a308327a48c438b125e174959a51121f45394a2848508518a5148ea9a1122c42768897a2ec57cb71732444ac7d25a3050d)
(k 8 27 0x13116e5148989916a2c4a50a32746085893b50d2525e2d2868bb29a16a2cc3f86b29e54c608990a5096162a789e8e65b8a9a5e2c689851a5a12e4e85b8974dc2044b89113e558508a79961fc9789f16643832c8994a1cc5194e25a32c3e8b528a9d85a8a196e868bb47414a27d1d1d40d62d5251822c45b87d1765348511d24a57c4e9692465044f53125a21a5a93b0ea10605920c244b328c28c852262624489dace4444c8c112d4f4a507127a44c730a32c4bd0a52542640f49f858d5f27e21c9b92b28ca504a2ec9d852b1a48ca0975099274294a08a127c2952f04ba829289b96a2f427652a22534868853140f64c44f49f26e5289114229c588b71964b4a6829458d3127a196a192d57c9b850a260c1226b593a4ed1d0274a54950b17d1964284e91d434c7))
(br 83
(k 5 23 0xfe06f48d6f0ce8997f11e27ca793f13610e5782844a9a544c4f8521662894d2d22149595f2aa504968b5)
(br 133
(k 8 31 0x4c86310627c9d0a59ae628890ea44d252222ae94843a5a18e9892b1834bc658a111119628c9795e5544287d0af434294534d72ac2bc950d72c44b4b705b8d709f2150d0ea5744454d2ca254a48a5a4a48c166ab89f30e58cb2883252314a995d09e254899112461f4bb8a329455497a622625d4b297129254ca787d18a5a4519112ba53489a8e5e8314aaa1a9f857931226254a49352d41ae31d2509916e58875142314494950c75643e81745ea4a2dd5d27e2d49794d2ee44d37)
(br 90
(k 4 11 0x3e8630b743445a263152f25a23c4f925)
(br 146
(k 5 18 0x35d470c74ec2f90d44c05735c5ba269f89f8fe50c44d2b29e5549688f13e54caf937)
(k 8 39 0x1452f0ca4c4b38cb2b650cab82968e93d31cb189b1761fc2ac5187b2ae244438752762c45e8cb2c2214a48bb0fe14418cb717d4f4ba86bace26d2f062a3aa78ca8558b725ebe8bd26e2143a9754fc2f50d0638bb1961451d16e148294a297d2a255c2ac5ba6258456d4917d4f4b390d2ea26d2f2f652c4bb4a18a1465289b28e2ec658b72ea5943a84bd3d23a5e8872760a48695e89813721cc70ce1dd131562dc4c8970b753c315290b718e2ac658bb0f61d47f10a0bc1325b84b17620c9487527e2ac6b8671465795f11e27ca1031c9d166978af11e2264b851286594429291262c44f8b717ab48615135040b14dd3d55451c6ba5a10d4bc8895f1622dc44cbd28223c4989f2aa4b52b29a2e621a6948e95328e5446586ba9223d2f14752c4fcb711d53c48d4114157414a6b9291262c45b95d5a4af95710a27caa94d25a50d35051a5e48ca78cb26e5943b8971624d495)))))))
(br 90
(br 93
(k 2 2 0x47c4bc9b)
(br 87
(k 8 25 0x9fa4658c518a3a9636d132d2226a09572ca13a928b31134acaf88f2aa4b436c2dc968948ce5dc0c65ea8e2629b93518a1f51f1354bd0b13153423a9786b0ae19c4b95727e28ca98a725636c988a5aaa8685551f4ec44c475375145fc899691b612c4bd5312f1d4518952b447c8e9372a61294b50d0b72faa58858a21574eca591d4944dc4c4968a325e858ada3a0b63797a10b4b52309da164a89d88597a8989191326e4bc568ea2760ad4ed4b2ce2548990b31417a8692525222c6593b51507)
(k 8 30 0x9585ec41d4b2d2554a09372565ba7e6ec2dda507f534a289513a4ec6d88b95619c598528295170a541c9f12512544c20ea589f23e1ac3d852c7d25257c4494907b45c0f4ab0a5494ceac68e941131554a696e518658ab1464785b82ca5a44c479232864bc514c529aab85b93b28632c589134344dc631134d403f8c14944ec5ea3e25a8b9132943e889a6e4bc6293515a534869468584f8db21645844c978fe4d4a194e2824dc8695f29a5549690b24a5144dd230ea4ec4787f13e22c9b)))
(br 85
(br 139
(k 7 37 0x28d3131659ca7ac65b85ea264f45086d2ae32c588b32d24ec3187105884baae9695a226a094d0bd514478898b729c2b54312d42c2f49f0ea35c23a5e92b13e4fc929410b18bd28c6092b2a653cc69412a28986d27a628929452ce2c49da461414fcc314125a4a84a835c55d13494b727650c47c6325e12a9e8a08d73143a85ea8a27c444c30c50c544c7f29a0fe8e97626e1ae9f83151325c5986316213e8e86ba5a226538bd2164e90d)
(br 83
(k 4 8 0x9795a8989d21a50ca7937)
(br 107
(k 8 23 0x21608b47cbb93507e8984351f2742785b10d4bd4b16e1571328995528242c47d251621444e8952bc3d835692a964788590d1323388e93527a435110490458ab91e5642597a4d44e95e25ca791d4b412d2f48895e4f48ea4611352c41881112244508770c62bc4c9532ce2dca08aba4650caf94f11e5d88982d8ad48c9b8a116225444d3d29a24630d350a21763d892a8257caa96f25a26ca188f4fc54414247cb71374fc9793514530aa0a2650caf9550ad4b4a3)
(k 8 26 0x16e47415e47d2f23a12a6198a8894f1374ac288651465345094126a4a49f827e2f53724625c3396f1161c44da3a5943a88e93a2ecab89508e96e47c4b9832222643d92b2ae5a42bc418811325dc5d93f12e30c43a7a4ec18222cd2a3a9183297a23e9a89d3142dc511455051311f42c14a20c388bb2522549195929e474bd2769685192d27a0af2c6254ac92d42c338608b72f45986293e4ec9e91d47c4b8aba7e2ec95a4a14f52c2d2629431321444395f23a4ec508651365542dc9126a32d1f2625150d11304fd1323a8f90d25c6d8b112a4bc4790b182274458a31764ecad))))
(br 134
(k 4 6 0x16e2844d4979072748b8bd)
(br 133
(k 6 27 0xd7043a6291835256744889292944a857a4a604bb96312530c4289897a10e3f93b29e2ae89850a7e2864ac9d94f28e47c92a6a02c5311ae53c4989911e32c8995a5088512a2f4928ca15e284979172745194d)
(br 75
(br 160
(k 6 18 0x41c5b8af13630c9f92922651465d6122e4dc4d52b29a5548f8db0c513a09d94a3f9534b4368a326e16e4d94326a36d25)
(br 154
(k 5 17 0xd724a694ab91d2fa4acaf9552c652c5094d2da514a7947)
(br 139
(k 6 21 0x4742dc2da5b8f6529230c62752d28a14aa189512d30c388c512544c3153b0528b74b52b26e0b72465699625a30cbb0ad1864ed69)
(k 8 29 0x65862a3e1360fe2dcc544c928a31070f46d89280b61ac519872dc45a3a4944993b294b584e98654c474711b626d2d0a502bc9fa2628d1d11326caba6e23aa197524a1b69d8b10a54455d10a12d41c95107136a28a9a9a0a10da1f49f9650fe2744289522229c4f95f2a2495370c50f53d0928951072943f8930a530c9f96b2a64dc4da5a44ca693d10a2a627ca6925314a29ae16e4949694329a4ec44cd72225156904b507296928d72ee5ac4d8a1276444a694527aaa85692d2a62643e88512a274988d72221d4a189f27657ca695528a95823e4896f0e28e89f2aa25a2b52513a35c47d4311d1d42dc851830f64d82c49b2ae4ac6d9514dc2769692a2b2306899452621f460c44d570f4328a103ba0e8e889ace0652962bd1d44410e14a8995113ec1a7a3064a92b314474628d71bb4ec4e8950ea4a42dd512be50caa92d4fd23))))
(br 82
(k 7 37 0x5b89686394b16e58c8f9b513e614a79314dc9f95f27625a8b94328a15e2524888b0c760c9d8930c717b25e44ca488f166a58b109132c4c86525224c52d2d0d64ec4bd5f28615e1948b0b74fd0713f26e32d3d15f29c3d84c95d3561dc539a50feb6813cc70c75b49b13b26e8ba3a1294f46194f2c647c4789f0f64ecaf93f22e4b55712d55445d4116d4d4a114b4442565b97a15e928a3)
(k 8 29 0x23a2b43e8a32dc638750ca5b49594f0fe10e284a291d45ca8943123026537057a6e5b9424945ea2657c0f5110d71ac0b7474a12d21b43e95f2222f4478b31763284c95b28c0af4dc6b9429598a0c544c889430fe28c5e92b12545c9d05ba6e654a79570c552cb09432be12329662a9227cc287d16232d1f09288f27e444c52de53cae96d2be5443f9431b628c8fa8253448c92a6a021d132dc9d89d3143f87523e5a4429952be4d45d8a729a2444f9751135043e94b4bc05da26629830a157c4dcc31621b46147d0a350c3d85092229c10e50b3a1132854928a1442bc9d4743896d2ea2f49295141c28488aaa0ad27a4ac5193f4c49b96d2c630c4e847a3a53c9d91125e1c43f94323e4d52d0d70919ae2bca10a141c95))))))))
(br 131
(br 107
(br 130
(k 8 27 0x23e634a596b0de5b92311725e8594a24c42c9f2760fe5087904f22c3395706f1a620c929511164ecaf0af0f66384696224a4b82e89f1cc175524a12da4ec918972ec2d2698af29a22c3f8351461749509730c2462549d90b24a1543e87927e20c4784b98e2dcb10aeab652c6389724a4ec5794612a4f87f11630c448b31c40712bc3e89512222caf9ab52ce2845a862342dc579a61252440147d0d88e2b484591aae8c30d315e5985288b1ec338859232b65a4a28c31664ec3d8872be27ca188d2c411e578b12ecbd)
(k 8 33 0x10e10e1623d92f11e45c4995a1823686121a19c554730c71fc1848b29a46852a8a1452347103fa3a48cce88b0ba5345693a3262948304694a2443087328a4349f15e2cc1063891d2ec10e24c9728a4342e92f22e0d43f88d08a3c85289d8bb2460342e9452c44e90d15e2cc388aa0234952c4bb0b6594ae89d14a24c598af0de1fcbd1860bb1452c4888ad0fe1465292929a468aaac61765e9650de2bcb724a14b31c92a1625e06089e4396e24c868af0a24a4a69670b708f11624a5987d11214a4fd5516b51446a5e50c2f657a46296b385b83d9664397a28e0f69794609352c518518f62dc338598c25889790b147294468b10f6224a195f2464a8929230f64b85890b45c15e4e8951cc0f618c2b90d1824443f88b1122ccbd11e4745b9766985281b4ad1343f85690e1f4328792ca20c5194d12a274a1))
(br 97
(k 6 20 0x25c11f26e48c9d9512bca50e215eb789f92e27ea18b14144e86716328648ca894d2228e858a1a15d42cbd0859432944187931c2f4bb)
(br 142
(br 82
(br 105
(k 7 18 0x25e15e1ac6325258c3989704b1965885794b51c0c697b0607e4447b07d09e1ac3d88f2861fc1392f12e096c781accb2ea2845387b22c23cb321c23c6588328c3044383ea22184599232f411ead94327e5144b94b362544a49234145ad17)
(k 8 27 0x126b798e2f4598b11b632c27c57c60d3b234a18db52c538870a358c21c154a598e48c5a8b313e36c658a71cc45c4787a12f31c2c47367426e519751b6284588cb1661546103fa9636c43b2607f28c4189f0421966d8b520a29c5892e0c752c3d97b10651c8b859ad629e52c58a7e12f31c988a729267c439636740fea595a2ce0f65894b1cc52ccb0ad25c918db2dc06125c1f4a59465b93b24612e5689216e18227c6d9c53622dc4088914e2525886db3a2748d0691542351716616eb28b509da9641846a4651482aa208720aa58598c21826d9231291cc5e89722c11a48c828bf96e50c29646a7625cc70b721c2486118c0cb1065e4b1897afeba8c126e16c568bfa465b8a394622c9d95e19622ca38870ad28c4789f0972dc57d230cb20c538b315e2f511))
(br 130
(k 7 23 0x11f14b2c44989f1c46593b0fe31c362244b384952cec9c50915749f8a70912bc50c7d07a5e89717623e2e81a91206a5085b4b72d414ea48c70fa53c2dd3f1a650ca28b312e2c4524af67408f96e31c9132232ca88b51625e43491a1761f45390e13f2c4d30c70a72ed6b069af26449f94910e498a8a761b4a58af5342ecdb)
(k 8 33 0xaf046adaa587b097a9a2525796e0e6ce82dd6f22e64cb29492525c49d9b132a589450af3045357514e1825d4538b111a5e96a07d2dc9d87b10229c45185244ac81f58521c5d8538978a39751022849193b2a2534af0f66745396a56456852cba96e4a44093b0b74bc3d8aa106146468ad21c1e8a58e616a1430a3946468b715ea595a674a689127c52416e568a11545a9762526385692328e4fc9d87717a27c5d8b311e5d41e8610da24c5388133a5141084929a20c578a10b534cb15542965b8792221b4ac89110e2c49701a8aa1a65a93a03e96e1fc5d8a32b44899d2764bca88352ea204448b102ecbd16e4387701a4fc4b8c712210e5383e86a4684b8922d42845a8ba0a321c1e9b129e32c6386d1762cc538970e6204509651225d4d30b1274564a499d2f2a286989713a2347119452cdb)))
(br 87
(k 7 22 0x17a4196a0a3a629292912f5142452334c52c9f05aa9616a48c9b885a8e4bc8f97a28e3e898ade53c4955b0b532cb703596f27e4bcae8aaa9e6990b0ce27c3cab216a534a104f8d64b80aa439a61e4979762462ec8592a14aa885a9232a25343f92912a2f416aa596328e4dcbaa1628c9795a0b752c918b19a642d0508682f50d282544589692525aa162848889717648d3b)
(k 8 24 0xca6985b95a07a34c4bc4f8871b642c50851a3e1a6919630b517a9da9617a262a5a7e1462c49796329e2849491728a638aea0a5285b852c8d33a304948871a6414a569414a92871102304588791425144ed051052343049521a3089899d08d4449493f22e47c869051f407a4ec34851a8614c4187f0a32dc948588b721c2b49509215a52cc11935144ed052945986596a2ec6d90d25c11a08d4453b07e494318a70fe2965b9292462844583589d92e1fcc70a5a4aa2829698a4a6988b91f29e51c458971a68294a2ec868e608722e12e2dcad14e2cc45cb10690fc45c91942528a2a9e2ec3c90d29a4bc166294b39114c43886523e1f43c8b114e2b4bd0bd18e25c5893a254338db20a2d56f)))))
(br 133
(br 107
(k 8 24 0x4bc1f44485d4bd24a5b8952bc5689d0ad2842f54d24650c24a57a6224a434618bd12a5a4a1ac611e30c3998e1ec608638b125e23c4e89517a2ac5b9052344bc8687b0ce1cc3f87d0f220c5088d12a50c2bd250a1304610a512a4c4a192332622c3e9472ce3043f8ad0ad1cc41a220c125e2dc9491e27c494b315e45c9b92b0ee2243887d09f4343994d05b886aae2954b2a25249b94d14b4ec95847a625e85e962284304a496326e284ac8b10c24a82544bc8f2f45092b2622bc558b1274d3)
(k 8 29 0x1f52f1a61554bd5d20a1dca38a128c6585e8cb2444bc8f09f19c4192b0a5a62568a5af630451cabac6694af125196534478ad45c50d3f1162de4142bd4b30c45c1969895e3985784a4a195b1664fc8ba765248f92315e2ba4c4a11a65289309e14725e11c1bcaf1820e42d8ad29458a4a15e3049d051d1129a494ad6942b4519360af27d0d09f19c284c331c28c28c6595e0a3a4a2b53145c28d5911e4fcb69572864446092f64c11f4c4a696d2fe51caf11134ca193f0ca2346395722e1868693520a0aa956928c72524148b89faae2626591118218e5694a4bcb7))
(br 139
(br 93
(k 6 23 0x9282225b92f2f43685b48d4145696509106f23eb78a31062c5251114ec514828fe48c4149794224a444d30ad30429a4aaa26b85898e24a4b89f09596f27e4ecb694f262194388c1234978ad474618b5)
(k 8 28 0xa29370a555cb715a5cc2dd2310e23cad81bcd332c49423e928cb12a31c3f8a320a06b2dcad11a528294cb5443e94d0b520a32d1d09f15a3882951d3049707124a9d85b89885913e5146992e88869869a22414d725e0b74942cc1462853124a58c6092f2b4308469962629f9450b72225e82795624a9594a11a4a8a29254342b46592f0e2184a291121a5347d14541410d26e34ca993b4bca324a23c3689d12a1fc294c10d322213cbd0a32cc34d4d2a207b2f47312f29a2cc414a531c2dca104a91a594928ab2b4d705b9a64ec8f8c111e1fc4f89da5e5a892816ccb08709f494ba8732c64dc958a32dca5182254388d321a2768289d16a5349706154d28a468a6aa25ec9d96d25625e60a3ab7812b2dc4194a828a11824748688e93a2f4c3))
(br 155
(k 3 3 0xe230c50d4d)
(br 149
(k 6 20 0x2965246196e0b72d49e95e2ea8684f8e22865e89d12a30456931046a1a2844597515e25c1a6524b728a5e832a225b44152513a2226088892a23e5288f0af96e5189f91f47427ca5895534d7)
(br 161
(k 7 28 0x6598e2ec2768893e18e5bd4f0d72ceab8a793a29e4a86b97a13d35d4526a47d231452768686391f2844787f14621a9f8b508e9ae1492d6468a68a49b1092174bc8bb2a25351d0aa2c63e86d2dc2dc8f29e2c652851a4a16e6184b9968f89503e96e5a86594e16ea290d2da4ed05)
(br 159
(k 5 23 0x8fa9e5141350fa274af8972eaac96f35c9292929630c47d4f434ad86bac64ec434cb29a474b6931)
(br 142
(k 6 26 0x12f14929a5455f2e68f9452a629aa5852ccb53c2dcaf14e18552c8f12f35c5d57b0b11c41c4bd2b68296d2aa4c431d111821966993b)
(k 8 28 0x35c9782dd472622b655c5d92f35c5c4ae9792ca59c710978e2ca84c4c762d112a24d45a91f48c828a312f0c709ea5e4c49da22162494494a5193554a596510d27c4e9ae5449a8b509747d2315f254a481792f51f35c3e8b52ce25c63a0a20a1ae9294620a5fc2dd2f292674a893b2d659cd296f56d592da07d0e225c529465245a89795a25e2ac439831422d4af12ab188f13b24a4444a89d11662c5695914a28c3f88f12e29c294c72925b4b198209d8a531c699932fe514ba96b2f64d44a8b551c4452f2da58ccb02bcab85b9a6545230aa869312ca2d4ba88f85696e20c4bcb50fe5ecc89492825b5251234a448d4712a294658123494a596d2b220cbf96e2f66b87d17f434a995e2544687b0db2c65fd5728a82886a7623c294a5a22a786ba9a0b718e1ec9a92934a20c558bd2a25288f12a5ecb69452623044e93b21a444c3))))))))))))))
(k 1 0 0x0)))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (redAt hr) (redAt (p := 110) (hq (111, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (redAt hr) (redAt (p := 132) (hq (133, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (redAt hr) (redAt (p := 104) (hq (105, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4.result
