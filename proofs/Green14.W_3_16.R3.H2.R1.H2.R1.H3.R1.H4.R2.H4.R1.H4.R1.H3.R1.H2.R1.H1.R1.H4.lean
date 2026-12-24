import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 3 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 48)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 69)) (Nat.shiftLeft 1 87)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 96)) (Nat.shiftLeft 1 90))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 165)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 48))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165))) :=
⟨(br 72
(br 45
(br 141
(br 150
(k 8 30 0x21a4f84d0bf554a3865b460443a57d06352468ccf15a17c899291ce65c5dc8586f31e59c8f1434dc83882a3e14e33c508fa1ae29c5f90d20e44c4791f1ba48d6b0e916e294739a223234486a5e2524448298521a4ac6d85b9c650d4f0c514f4747192917e444859351baa088c8a117e33c898e74944ac749231868b8658c30e253c5f8b915f26a5385387613639c718cf18c4d44d88e1923e86a8cb504688658bf1ce504a78db50c53d170a52863457314349430c719171564449a96e29226c890db24a45caa8e31ba234bd13535c44c86917186166a78a11b6254478bf23e35c6e8e73141bca78891424bc868db17235c6898520e4951909916e33ca99171ba39d0b66417282885a322ac6590d17e494598559d20ab32c6790b16e888a492538c20c559b617e1a2468c513642c5b8e30a54644448690516e38c3790b32447c5f90661895a2e39d87)
(br 162
(k 7 23 0x2dc2dccb0cb26c5c93521635c688bd10b30c48c5f1231c448d430c3314234838a71b6504598c51722849e90d464284a788720c2e45b85694247888a3e222314444b71c642cc909b1a20ee618cf1aa38c8891713236d0507d15a4949e91921a41c8b97e39c39cdd)
(k 8 22 0x2ac8d08f26c588ad17a142344528bd192598508e94d448cd71ce1425f8989132224ec8e85391a4d45e892aaa35c738e21ce414b9087a3a2ac6192f25239c4a5051c645c889352dc2fcdd0c917e41c4a92315a2f47488e96e4945c8a11b635c738dd3144bc9491127a48c828db1724351908e96e4646b8c32224346a95322e3a46e8e742c156658e9166286509231c63444a49e99224a475351ae1ae4d468a0a1365c8e70cf0ad444bf092a3a2e46193115639c48d051c645c8896e17e6e85086199232c324b722e36c6b8e71ba6282228999e4145c923192314838db21a8c85e93b20a474464931864448b90d1d254c6e8e742d810559962f4748e326a15659832cb32842ccd114326a6484d97239c45c739112fc41cb89612924bc9a91f0d14c473894a0a38c8b9112dc6e8598c921a36c5c8b71ae3747398a2825549293d1862e46d90d46420e91861a324348891d1d23246e8e742d75)))
(br 186
(k 8 25 0x1bcc313633c418931624444f87196635c4350715a1ae2846491720a9a8479d217a6e8599a220a30cb91ce1ce444bf0ab0ca284db07120e15630ccb13e1928693d0c92fca189b1ae254688b920a36c9289495a15a74a3221a2e4619111d2374648e742c19243c1d88f20e48d1117a494858ad1d236c738810812e4c50629191a242cc30c34ec5291d1d21023783150f23c234a10831863a45e8bf2e441c959293247383e8a714a2f45092b4142845c84ca4a4f45e94d27648c32d1720a3a4ab0419422ac8590515a2fcd50a138cb7)
(br 231
(br 150
(br 189
(k 7 20 0xe91868c8b117235c388d517a36c0e25f90514a2c45e88f50c6e88584c986648898871323546d83918618c464c932c7188889924a2b49b1ce1aa344558749623245e8e723436c618e910e14e2e4cb1ae42c7398a262344948b92562cc494e327645c7390518642cb7)
(br 195
(k 7 20 0xd732c568b111e33c7486596611a23cc90e94d46e8659a22466d86a97239c26c839352fc2fc658c91b630c5ca3212935c73a1611d41c7190522e24a558e92762e48596e13b2dc6188113642c9b8d717a2e46e8a11b639cc5)
(k 8 24 0x5b85ba22414619171561ce928e90ab1368685e9b610636c868619922845f8dd1ce35cc5062a2241c748d12c24a5130d11ce36c6e9711aa35d3507120e142899310c530c689351074bc4bcad2563a4928d721a2e46da3227620e6b8c31ba39d0b08891330c8392f24626c4447493e27e8588f1cea18658649661ba558e90712b4588b91c615a6b8e710728635c9f0cf1ce4788890d1115b4719051ba39c9b1111c630cbf0c90be284388869862e46d89b24a8c8588c31ce8581ecc31b635c9190b1022e4928ad1d239cc51611d222292907172414858e32dda51251622f4a68e314a3547484da461d29a8559660c6508469353246e8e70349666886488d1a2374568e711e388928db1ce5c8889252fc1562b4958e933c6d8499862e492a3212630c8891d1ba39d0b06598641c6d9492162045c92515a3a47398a111464838e92762e441d0b14f4ac828e32dd99)))
(br 162
(br 110
(k 1 1 0xe9)
(br 115
(k 1 0 0x0)
(br 195
(k 7 21 0xb718a1ae858ad2865b438d4d11a4d449474a2229a9882852529a838628b74f445c859414a438cbd21a11e2b4328811724a486a3212f42c508e3106aa8838d71b638c3d8d1414434658e30e32846793b14a42cc90c31aa20e498cb16235c718ab17226cbf)
(k 8 21 0x4743285091a4dc30cd527a4a4718509b61aa53846962216a690d17a08923c3786588e0e43192f11a1662248e94d33c42c6793e1ae2dd351132f4ab0c321a31417cb71c642cc905b9722ac354e31b6828589131aa1868b8b727638cbf09f1aa2544c8b317224a5096d117216444ad08d2c4868bd11317a29c6b88f08f33c38d4d1192168e84d8d727c2f46b8b74d4ab0c521a232678b117a3545588896e38c859921a235c6d8e341444c6a861a2e41c868e32fd9911326e216918d114a132618a729a1b65c8859624f4868bd0cf1362dc858e91ae29e4748f0b94342dca710b27c35d352ac33c6a8e32fc1ae618d117a1b65ca0a19e21a618d117a314499051b642c91a2e28621a8889925e3545290521664b0216632c2cd1911736c8590d16235c718c30e309f234748d526a2dc859562f42ac868c51c62dc8599221a36c8c91f19e35c6891141443444c618b720e494a08cb4446a8e32fd7b))))
(br 192
(k 7 29 0x226344a78a51724ec6e92b17e4c46b84454315a2645e8e248c928cf1ce3a45b51d1c624a4747190d1ba39c9b0d119639c5fa2e28638d071114144349e93136c226648a511a2e49193d24a3a4568db46435c618d11922e473a162322b4738d71b64bc494d5132375350b31112fc568db1ae42c928e717a204504b931429c464cb2463a4508419aa2225989597e23a4a4c90a545c73861a0a1963a4ab0a138cb7)
(k 8 24 0x8e9290de0e2888d52162c44654110b28441d051432ee318559b61562b48594d1629a8bd0c3156186588bd2346e86e85291130c5599238c73845d19071444738e32fc2da8c91d1ba2842f50b20a38c5c83898639c9b08c9863a40ea598ad22e658d71ba39cc50b32163a44c5111864f44c49ea32142718a7a2e2f4828598810e92ac46505252262718659aa5ac8591714a39d1d2dc33c6b8e31b6354828b31052e426cc31a248c344748d715a285351052f4186869923747383447498636c6e8bd1ae39c7191a1111c4738e32fc474688899923a423c8695a4145c8db4642b45c8e9142374648e742c36c29cc323a42c748598b915a45ccb1ae39cc504c533136284b317229e8592b25e172498e70b3216918ab1aa29443841ca11562948c8ad0d52e4cb10b4ec3a5171074144648791120a564858e930c30ce32dda5))))
(br 150
(br 189
(k 7 25 0xa11ae494869431323a46889b16242c5c8509b60f6828d51923747186a8cb1622ac4d8992762846e8e318c2e46190b0de3744a8d111a2b4710c911a374bd1ce23230ca189b16239c6a97e1863a4408db1724946b90b1ce628838e31362cc4f92922e414618839d21569d95317242cb7)
(k 8 25 0xab16630c254a51622e430d0b0e93542e4db192374718464cb12626c8593b1b638c4c8dd1d2318648d718620c8586f12a3746888d15a3886488d1ba5e8e711922226c738d52fc4746b8db1863a47398a1862cc558e324a20e5c9592763a48596e09b32c8889921a494839351d2284136559663542e4db19237471850c8c92510e26caa9964ec6d907142264748dd1c631830cc92161bc328951a2374468ad1c442c648dd11a5e8e711115a3245c8d116239c6a97e1ae36c618e91ce628888888b341c9591917254c85852a2e14a30c9f1073a441c5fa765bb3214d36c738bf0ab4942f4318ab11a42c4c85999e314978db23a8885f9aa38c2649b0c314a2b4598d71362e4559961662ac589d219e324658b91c629c6d8bf41c27c4450720a3545c90b1622a64393b1563a44ad172dd87))
(br 162
(k 7 23 0xd21324694d11e4dc9e91d14a0ca5084197211a378509aa38c2e4db0832c4868bd05ba1638c6d9351362344f82e8631b66785b89b2cc35cbd2ac30c5b89f16224c5991327648c5e8e3216648618d721636c71a0a15a32c5b9071114ec465171114d49593d1423547197e39c3a4dd)
(k 8 29 0x419662546b8cb11a3a46884d95a1c65086188d1124d4c90c31920ae5e8e22e4738718e726a5f8568a51ae1944a89b0ea1744688714e5044089f27a2da6491d21a222618d120a2e46da320bd35c838e914232473a16087a1a6188d15a2f4408db0bd2e48592314235c7398a0b912c444c311153ca18e722e29e9585ca4623e9d847a160b9475070439966a88b8be24a39c8897d26c284e30d112b2e5052dc3a4dd0d51c635c898e92c2284ce8ab113644738c920a0fa949490512da4c4ad12b18638c8990b1ce524649051a2aa8948ad5946b44c464ada2351908d0cf119494ac8db1a2568c313215a6aa6a082134388951aa4642cc7d1743546d93125244c928c51d29e89585fa2635c948db1c65e86590711e2844f8ab22e414858d51ae36c73a1a0a71862acc913e2943252b22e4149d9231d22c45e8839aa1867190b26a26473a3a37581))))))
(br 39
(br 162
(br 110
(k 3 4 0x23626c748ad)
(br 115
(k 1 0 0x0)
(br 141
(k 7 17 0x618b916218a838cf119071284b30c520e4bc478b32dc718918b92f42dc8b8db102264a68b32524dc97911186314cb0ad1322e4749171b62f4658b72ac30c4f8b117a1ec469352162945b8cf24638cc911311330c5093b1a248c959251c635c8390d17245cbf)
(br 171
(k 7 18 0x9933c6a88c9862e4868db14a414414b10b12344c48296e16e7188991918a30c4d8811325349490d32c234bd0e916e2248b8cb11a4345e8e319e5588e88b8b732c86905276354719922622222dcc327638c928b91ae2224d93520e434bf)
(br 186
(k 7 15 0xbe96d09b284345050ad36c49450a7a38c4942dd1932ca690d0b32c45e8414b91192dc30d0b06533c3a5351aa129464ad17a2344bcd72ac4448e90d20a2f46a8e3324434588a116e41c2dcbd11e19e56888a6a19e6b8d51c62e4bf)
(br 183
(k 6 13 0x2b4db05294e48cc322635c48c5096638c354a093732c44cbd0e90b732c6b90511a36c32ce312345c3a4c32ac2cc8993b1aa38cc90c514f44c9290d20e38cbf)
(br 192
(k 6 17 0x16628423cb71862346290d1b64a4718b91622f411d2dccb1864d46b89f0d72f42dc8d0cb15a534cf2ac35c5e8d11622e5050c50c544c8b8d11ae41c8c93d29a434958e32fc5849195b19e5346a8a520a38cc9)
(k 8 21 0xf6598a116e2e4948d721a172828839b618644c678b11ae378e31132f42947188f172314408992524449b90d1862cccb0cf14a2dc44cb31b642c918e90cf53471861a1a35c4687493e16e42c8ba5e2265e95610d32c8f888a265849594d25e4146a8e327664859d190ea28444c8d2fa17c6b93b21a186628e316e2e430c9b2fc36c5c90b1d2284898d70ad142598e317a1aa5049b91d32c23e27c9194d30c464b725e354718b132430c6b8db117252474569962325b92308d38ca68e92ac31e898b311a35c478be9862e4588929aa5e49b8c911119286861a6a38cbf6643145b85b972284898d704c906294948b12cc7188997a2322e462881132434888c31666586d88e9962dc7490b0b72e45e8d72ac222598979962dc719921262a6899171424ec958d1131434928b920e35c7189b2fd87))))))))
(br 186
(k 8 30 0x2acaa95a35c142465ad494418b918617a9d86db221f47388c91a3243a443d250fa3157d0e747c2f50b20e17a4d5111114144449883251920a345351321f44d48c9310fa2c5251193a44948c95a292718b913535449485829322464508a51aa3245e9495856d0588bd1424652518a17a9a85eaca2342f5051aaa08628e91c62e4688c91ce4154d1171d238c5c8d50b936c32c94992262628d74f4156618ad11e524929071424bc688cb18a36c5c861a0a4646b82c4c9156858e743424a559310fa2241172828c92b24a6592313e5c498a7a20c6a854c498c9107354b70e220c919132844d8bd1622565c8658a5246564a68992363544d9860b32dc9b8c322685887a3e2162e4e91070cb4650d09b4143a48d12538c15659a6a39d1d0e719e38cdd)
(br 150
(br 141
(br 201
(k 6 18 0x17232c53cd723a4c48886293220c6e8bf11949474865a1a2766d8929c622244c59859a323243d91f25e12a5294d2461d2678d710d1c635d05216618658c31d28b8e7)
(br 195
(k 6 15 0x24635c5f88c99e434928e914113144c7494f44426455a0a21a2229891d30a33ca690514a42c9198624a414e30cb45c6d8e7)
(br 183
(k 8 22 0x2ccc322629c6b9291d22da8c8898d114e988b5a3a2761665b9431b64654f0b912a2846291d1ba4a485a8223228491a4a24a4349da2e39c4642f885a1a1321996b0c31d46d88c9ae4142b4a116e38c2dd3b16b4744ec2ccb728636c8ca9e1ae41c718dd252a088c8a1156928678c345c73b6e18614a898dd172414434d73222b2689291d219e8c8bc8d14c438d1d0e32e630ca1a9e1c6286829111563749a90b5044645f92349449486a2e39dab0ad1b612a618e911e1863887d0b31aa5388288d5b430cb9192156658469a227636d4f0c32225b85ba4a0a72351711723a44c5c8dd1ce36c6b98a262494a7a322324749d8dd21a45c738c342d99)
(k 7 24 0x6d8858bf44435d050be284cb8e32863445b9352523a44c5190e91a229c8fa261d28e8b395f16e4646d8dd0b738c9594353c3245c8a112a314888ab1baa088590d2269288692b45c73b561963a4828db1ce38c444828631062ac438c926a61886a2e0e729c59a5e20a6b9250e322e4449796e2621868e91317235c6e8e71b6628444c319233c868db17235c839254642f4558b91864746e8e742d99))))
(br 171
(k 6 20 0x222838db1c61b68690522e3243a46d8b722e9d882a3e22e9a833d114648588b8e920e32c8f90547441c7192f1862b4659ae1d21568c8a12861946293717217c4391f24a43448cd511e42c6ba261c66e8e7)
(br 201
(k 7 23 0x898cf1ba4d4a188720a26a618d71c60bd30c711b617e598e712528430c599a211e5c88999208126c618b31922e45f99611132c568bf12f1c46b8db1d24951906aa0e38c828b91a245c748e72dc2f4434659862845b8b91ba48c928d71b639cc509911130c5b8d51ba39d0b)
(br 195
(k 7 20 0x1ba2225f8db1ce30c958e90e9354718598c31ce388a1a1a1866883897221a64888859a0e5b8b691f21a4ac92a2e17e16e5094315635c8699618623c2851d21a2e4989251ae8c82dccf27635c8e8dd1ce8582ccc32624749b8bd1ae2e4918dd1b639cc5)
(br 183
(k 7 20 0x14a8984d96635c738e30c636c2344d93530c1aa3a4c329c39cb90b30a730c478b91ce388619921d241cd11310e341cb70e90d133c73a2e22650c838d721a658898c926235c928b91b68c85f83687b30c6e8bd16648c6d8d71ce628ac86aa1a4648891d1ba39d0b)
(k 8 26 0x22e658c320a1868688bb2e1726d85b9661862fc648dd1ce48cc516d11a1ce34a2615a4a8829ae2da44c9194f25e37473a8615a226658b71d24bc919172ac2dc888e91aa5c46ba6a156474528572622848388f21a2e46d8d724a8c84c8889863545b8dd1ce8588c9251252625994f25e4ec858859ae3146889896e2046e8929724ac4ad0d0cf4148e89d8b71aa35cc30c3156374e91ce14f45c8e95b14f4449895f28641c2ad0d17220e6a8869366585f8c311a2dce30b92464348c9b6d285f8cf18618c828dd1ae1232fc6b91a39c354e30bd2222c456936166688619b6186464b910718639c6aa161294646b9592824ec8e8c30c626c4c8b91aa324cb0cb18648c408b921617a6b8db1ce6288e89897e38c838a119242c82832d074ec748e72dd99))))))
(br 192
(br 110
(k 2 2 0x828e9)
(br 141
(k 7 20 0x45d0d17211a6d8b725238c688e909896e9285f8c33149a8295112824a5190e32224348c93d15a2849b0c327a564c90d50ab444b28e92324f486a260ab4945e93d21a6b8e70b91ae38c478d52222650511724a1bc2ccc515630c85859a6a2264193711a48c749051c639d1d)
(k 8 27 0x8f9432163144a51926a17e9e85fa5617e568a511f29e38c8d12528438d230e920e48c8691927a29a6d86d98a4d468a6221a314ac99224a0bf2b4cf1a23146193d1921112b5190d518633c8d0b32e4494bd15538d130cf216434828e335c5ac324324c532c4fcb70b742c1f53b22e234918e920a38d1d1ce17253425288a621b69e90720a48c8585cab209b4946d8e926a9d8829ae11a2dc9a90b1d26a86b9c62324f47483ea4a8984d4a199e354a988d1114c49e94d25e47c478b1256314748db17235c688e72b445c2ad251b638cbd0449aa3248392b1b64148c90b0c335c73a1a16e504408ab1124dc928a111e45c6a8e91c639d1d64c494495311ce414558e90e9246414648ab14a6b51116d27a8c8928e911a8589d9c62624947393d44c2345693d35c44c6b8db16e38cbd0cb1b6414858d71ce8686784d8b719e65867a0e4ac868d522e48c748e747557)))
(br 210
(br 171
(k 7 20 0x8890d1d238c6d8b90b942c528929352848b86197748c445050cb0bf5b45b90b4ec444869051868c8568c320e4348293d1c66b8629920cb1c69293d21a2166488d111594624b8a321aa56a260b32dc2accb19e3245e8990cb3548890511a172838e908d2c486a3a1d26e8e7)
(k 8 28 0x4d8e30e913b47cc310742c6293525e20e528a12561c69185f8a6a22434434ab107554629354c4414444ad21a8c842d0715a32cd710d2b2648928c5286464b6898a6a3a44348c8c517732445cbf11a19283856a4638c5ea2221a68a261662dc988a520e156444cf0ab22250499141354a6867a6e16274862a46414494e30c34d430c7191a8e8e70e93742229892926e4f49a8d120e262658989d2222ac92317a2326d8b911945c3450510d1962dc6d9354ec34465a4a24a6789e9c61d28588588295638ca793118a30c659ae2b22e4b08e91254c4949490fa1aa878ada1a26a508c916d2aa8c85ea7a38d130a696e30c7493522226443cc519e0de5e8b10cf1aa508a68c893217458855a22354c9246414468929c68e8e70e937593))
(br 110
(k 3 4 0x17e33c748ad)
(br 141
(k 7 20 0x4d8bf08897e3a46791a4d44bcd713555430d0508d38c434a10a736c474619961b65c8c910511d494718c31a24d4b70899923a4928b91424346d8d731433c6b90d1aa444618e942c7386893127a4346b98520e504918db20a2e519)
(br 171
(k 7 29 0x13d1725349a898a4a1aa33c5b89f11e2f49b923166216354ab1624ac74a3a2625f8619415644c494b220e91a26191a43430cdb0cb5542dc679420c532cc920a20e7185594f0b732c859371c64d53b16529250c9e955246284568bd0711dc438bf21a4946a89b21638d130ad0cf264628c31966b8e7)
(k 8 24 0x4c49d88b9564d45b8d11c63a45f5250b341c41d5514a21a5090b0db17e5c8b690d4642e461a0a20e38c978ad1966b85990b18a21aac9921aa13655923192156524aa8c31928c864a7a1365e8d12c242d130cb2224944c8d521a1926294d1193a4315230b738c3a4718ab23438d0547473836cc324645c479292aa186528e30e32dc688c51d217a5c86293b1669289891146417a6da0a186858688ad11e2fc5c8c518632cd70b30c3564c90ab1c64a42e80e51926e5693d0ad3545c8bd1193248688698a24a4648b85d31e1bc6192921a57d0b44c5349790719e1969285c9aa684465110b94c45888c9d210b2cc3e8890a23145acc9222be84494a18a4692308d38c82a3a39d93)))))))))
(br 27
(br 141
(br 150
(k 8 23 0x658b5a1a41c598e31a23a444d190e947468c7d25616e59c2fd3b1ae1dd4f0c32766d8988e32224746e9351ae42d41123216928a7a2e39c35c26cb71d238c284cb0469866288695a11a5e8628c336c36c988cf14241c92a3220a38c8f0c3142598898c314a48c718b13241868892f2be42ca692326a3a46d8b72ac23256c678c54446892529a5049191720e5f8dd1ced588e8829ae32c748e71c621a2868891d1d24d471986286928828e32224d4a98ab2dc2dc9aa2e1866d8898bf21a2e4478a119613e6d8951ae47c6e8e73142dc6494f25236c978d71a26148392546441c2ad25232434a98dd1ce45d0b6642dc2dcc51623a4174b91ae1966791314a38c172828c52842e4db0a523c2e4718b72f43a46d8b911e568294c31962e492a32246284b30529962dc718b132444430d0d1964bc748db2ac46467888a1a494718d713641cbf1ba39d87)
(br 162
(k 7 21 0x1170a132c4ac8ba9e4bc6d89f1c635c5390d16230c44c8890d0e91aa618db22e32c5b95619635c6787d1b638c8f06da328f8bd09b1a2246618cf1aa38c888991b68288891921a414918e332447ca992b27a4d49291920e4348b97e39c414dd)
(br 186
(k 7 25 0x2323a4839232164a4a0898a4a2e4b2888a9a5f49e90d11936c53d0509b2648b882887a222fc68886a3242c9186587b2ac5e85f9c63a4c311921a6483a4aa99e4445c8d52863146493d21a8982c4ad1292f43151911a4349e9ae20e2ac328b921a44c5e8c326e14432c8d26a3a48592320a32471a3a39c414dd)
(k 8 26 0x21a2626d91924a3a45c92313234483892a2e172858888e92162f44954d4a4828e314112947c688bf26a21a8c88ba7a22426806cbf174464ab0d542c5e8aa9c63a4c31232862c42f505186434d710d1c62f4c916d232444648bd0bd3149e90d44c16e879170b32626193514a42c294cf252444748b5a4641471a3a39c4c4739ba0c5444928e31d23445094f1651f4738c92265242352908d4642348ca6a1622ad0514d2e46b83e85d0d5494748db1329e8aa9190bf16e9290b1d241c42cd71b62e4508d11ce568929131564146d8e32f42e4839311b62cc6b9131ce868878831622cc5e90b21a0d2648c325244455862a2648c8285b91a16eb58929c619e9a9171d239d1d0e737581))))
(br 171
(br 115
(k 1 0 0x0)
(br 162
(k 6 20 0x22e2c48386f0a133c68846a2642c748d70d1414868528ad0d5284db08d2f448c5096611e2b46a8bd19e2166b91311a32c8695623a2224345093b3148999220e71848c4c513276888cb19e41c868e32fc2fcdd)
(br 150
(k 8 23 0x869b62e48591719230c6a8919562dc958cb1d223e43529061a628c88c90b20a44462a3a2863148f92923235c8594f44c718918ab1964bc619291d21b68f9350ab46430d0b1191562cc6192920a42d1d1051232ac618cb35c2fca995b22e48c8c88721623c6ba2638da508c96e3a4344c32623245f8748bf186888859ae20e82865a1a2226d8e30d716632c6189d9b63a436c85a1a38c2fc6190b1194a46ba261d22cc83a3ae78678cb1d219e6193117e1062265f94f20e888d71074144ecdb10716642d0d1c6d58858d715632c6188e9d24c448cdb17e1b642d0d12318632c8b86f10e42c42c8f1ae898e36956f10d10d36c5c91725230c9a8e91114646485ba0a42c3a44650b22e41495a3a0bf30c8c9170bf1bc6288711e42d131c6162414718c31966bb32216474a49132524345f8a78c31928c886a62226748598c31d211e648ab21a295110b936c2fce361c3a4dd)
(br 186
(k 7 22 0x6d93117e262658a5276196414c31922ac43ce91312da4351908790732c7490b11a2165c8b10e92646a89e9924148895f26a4345ea3a0ab464888e921a1126a8ad17a26c8592544c534e30cf1624145e8e318a30c6593d35c2fcdd)
(k 8 31 0x534b92222fc4d93515930c7492921a286444355251424d49e8a6a8224aaaa62186828a793d21a8c841cad0b12cc718c31966b89d9922163a48c9110d7435130cb22e42c6a89917a234678a525641c74874962434704589924151d0bf37406d44491a622b48b85d2fa2e45590b12553c535290b92f4b288ba7a2942628891a11a50898a6a1aa86871a0a26248c6191714a3a471a761112b48690546433c918b31c630c659ae276648b292515a2f49490b2fa47cc295b27a45c5552344c0cb1751911a4bc508713425349b9310b747c959130cb354889050c541c588a49313a486a3a17e6eb4a18a20c8f8b728232c45d2525248c5f8c920a21e5590b1a23a44f4b6a3238c4c42fd2517a38c9ea2622236c8290b43433c5588d17a4148693d35c4bc314b714244c7489f14a35433d071621665e8810c94351d0bf37581)))))
(br 186
(k 8 26 0x226648d120a35ca70f636c2fcad11e17e5c88893633c5287496238c36c508a5192598e708f16238c5988912a294568e91862e46495617e6e8568468f65e861889a4a444648d51d29a84bcab13e30c599231d21866889e9021966b864a1a14a6d8b920a14a11a5589f1b63a44d90d4442fc56a4a8c87485999e41c9194d0fa414868d511a2f4648dd1ce8586491911e4c44487b22e48c6b90b0cb2cc5f8b915a3a4928dd1ce628b082c4832e4a2888a521865392b11132c475170831724788897e22e5088591123a2e4528bd142598264cb32473826d0741425e45ccb276444a68bd2462e48290b1d25585091f15a2fcd50a138cb7)
(br 192
(k 7 27 0x1131422cc3d8e32761424d9350b69111f53107d1742e4db1ae30c42d0504189a1d46a8db5343789914d2947385b86d8ca15c6291a12a588749192ac33c6a88999626c468a525642c6d88993219e6b86a97224a508d11ce5682fd251252ac6d8c920a38cbd0c523216e2ac4c9922347483a9424142dd1713e166528b10ab2f4284e30cb35473a3a0cb3241ecc517223c5694f1624146892507b35430c8920e42c6b8e74343a4dd)
(br 150
(br 183
(k 6 22 0xd51623a46293b13e42c5e8c914a2e48b8dd1251ba3a4ab12535c3550d20a2223545b8b31a23a4c30b72224644d95b26235c838a50d52e45999616e49455855a2226ce31ce2224bc568ab21a464db)
(br 195
(k 6 19 0x2fd1324a45c3d9292162ac8f90d12326c8e88391918a35c5c94321a26ccb0cf16627c565313a4828868bea223a46b9190e92dc8f8869194bc35d0530c2dc929071367186193b2466d8e7)
(k 8 27 0x2fc33d1111a47c8b92316e222618b91aa1568e883a0a226958619d21d22cca106a9864ac50a1a186314838a53246e88385f0ab2fc8f8dd1a2434828d720c444618991923a49288ca1a53c2dcd512f50c5288f0d523a988d711d1aa5c99622223a5b9c626248c8691936c7384cd1124642c628dd20e344408a52562e45f51d12535c9492f0ab3544a495a1a16e2ad050b721a5f42fcd525e35cc304f98633c6e9d239c50c5dd190cf4448395b21a35c3548691f4c445cb932c4445b9c617a48c5687b1324348c9b6d28868839b62628f8dd19e2cc738e91c60e94452310534448d2b1114a4324868e744c26c88b1211a8e8658db5041d2678bf1869a8a190d494234b6a2e19e2842acc91b630c5c92546435c618d117220c648dd1ce8582648d14248c568bf21635c5e8b91ba39cc512317e44426ccb15645ca78e90ab5249e89798620e54c6894f30a5245c92323a39ca3a621868f8a7a5641441ce32dd99)))
(br 162
(k 8 25 0x2e48993714a2b42dd23166222618d725238c6d90d14e2c45e83788f2fe21c2cd4f1415344649f09f2f48688d0d71c6979560d52e4558db1c6828b094d137444869051c6648558c322618a8b9191074f4868e32fc27c414a704d2cc508d719e2943146f0ba434234ad1052c47188297a282658618b91962dc7194d1d20f6474478e921a8c9561662266590d20a3547199213644c8385ca3220e9e888a6a222868e32fd9909f0a730c528b914225e0faa09961967184196221a284b31052f44346d91d1d238c5b88e9965585585b96638cc9061a3213e3888d0a62cc628b70be41c7189b2fd870bd1312dc2e50514e3a46b8a10a12cc4a4a099638c32c898db1ae2f48e8e329a3a4ab12316638cc91132322828390d1c65fade39c3a4dd)
(br 210
(k 8 24 0xb31292fc4092f22e35441d0b08c95a234a687b25e4745b9562265385c93117e628d10a71662ac6a9d220e528558e918a9d89596d17a6b8dd0c91aa868688b94143142650d1aa2dc5c8d11ae3a4c31ce12f222558d50d541c355890e926ebe8a7a2e192388494ab23a1c44d0ab1743a48d11750c3547d0c94a49e88b9311974645f94322635c2f91e11e324c508c9663550d1171aa5c99620e264889252261745e8dd38c18a9885398633c5e856972464db)
(k 8 22 0x558bf0ab32c528bd2aa504828e70713747189a94219630cd50e7156598949a232443c0b4bf0a74bc354cf0be1b62b94f1ce17e4f8568b30ec2fc810db23c6b8319c617e6ea8623a3748296d2e4172749171172fc508c91ce1964ac8b956282534e320a262619352dc3a48e90d0b7276648db26a45c50850a4635c738dd314444898658c92ac23ce90ae08323d071a20cf4c4bf0ad24c32d1713630c44c8e92527a1d46511d20430cb91174344a4d720a36d190e923241c529132aa3445688d2764142b4d717a3243550d1ba39d0b))))))))
(br 150
(br 201
(k 7 25 0x1130ab22e8e90728248c3450527650c979311ba21641cd70b1186868328c516e374990cb35432d4d1192b45f830cb118a2cc85861992474438bd14a1965589f0bf2625b9054442cc5b8c3156374e911d222374e3111156156858c5232928e710d196102194c317239cdb)
(br 189
(k 8 22 0x2fc59a224bc50cd724a1565b8469aa1ba8e8648bf1aa2dc928ab21a35ccb0b30d532c559d24145f4a492f2461c43a85d31242c8293b09f2646a94d16e3a4c30bf0872dc468c3252718e71232621dc5c8c31ce6d891853d112fc558a19ae4945b8929aa2328e83151326e4ec5b8b91aa1aa9290d1ae658658b714d4c4e920a0c532cbe87512f1749193b09f264858d529a232748b720a618494b72864a4619c639c29c828bd1324ec678e736dcf08d19636c2b8e30d129432d0d0cb4646b8b92162cc30ca789f17a4ac678e32ac2ac658e323c4c433d1921a36c719251d2314a108d44c2dc6590d1c66489291717230c9a8d71c65f8719ba39d57)
(br 204
(br 141
(k 7 24 0x869111d226a949c1179584509910c34c426c390fa222a085fa0e1c6a188890d53c2fc738b314238c6b8e21ce689250b31c61c68296e1963a51706f36c41c8890d1b635c8f8dd1ce628a985b9864a46d92f1ae344c290724a8c85b91924a434a98dd1ce45d0b)
(k 8 22 0x26c718e71d22228e90511d4ac0c689a521b6132a1a461ce3245fa6a20a26cc310534439d171134944447190522e2ac749352a65b888899192354738cb43426c619491b611a5688f21a2cc5e8b914235c6e8e73142cc5b87b0b732c4d86595619e959911d22e4508d11ae36c92a3219e11e898d722e4945590d1ba39d0b08e8b946444c8b97e3449d8ab1ba434958529ae48c2ad0513716e114978d51ae6188c8cf17a2fc6aa4a39c41c2ad1122e4f48f861a1a50c9288b9aa15643531256658828dd2527186783d98a0766587110e1bc5e8e736c194988ab142374e973c30c888ad1724148685c9b61b630c508b7314898e30d710d414719621b65e8508cf1c65986788c99638c5890d32432c42cb329a48c989111d238c6795626244c9192926a35c869071c65f8719ba39d57))
(k 7 28 0x1134644094f22e3545c8930b74749793b1563748694125648c6b883a0a2d6464a68d530c2846e8ab1aa4a4e908b97e2ac978479ae2848ca4a39c45c9488b9564dc8388ba1a23a5c8d51132524348d32c2fc1c4b724a30ce307127627c3d8e736c2ac5e8a099e1ae8391714a4c42fd111ba48c48c8b90b16632d13117226374e9107414264748899922ac858d720a6185b9c639c23e508831ce33cdb55da5))))
(br 162
(br 171
(k 8 23 0x2164448291729a234718b121a36c618748b721a32c679172ac234bd0a131430c8999229e5ac929172322b48390d2fc3a4958cf23e44cbc9410a136c71923088a264646b8cb1c63a4c31053442ac5f8c520a36c85a2e23248c898cb1c645d2573c7388e8ad1d26e8b0891a324ec9e92f26a28430d311194ac558d121a2466b8478b7132354a690d414434dd0ab3a44445b9c61ae106858d51172ac6591321a38d250ad36c73b321a219642c82a324449b92b262186898ab1d241c2dce311d20e3a446525262678889051c69789e8ad17a6b90d1b62da4948c93d1a232c9591717235c8390d1c65f8e711d1d26eb0223a24a898ab21619674885a1a17a6b855a0a2222645b8e930c2fcdd11316e718569b639d7b)
(br 141
(k 8 29 0x869111b62866493716e38c918a0a0e47c5f892a2621a688718992824d468a0a09f30c5b4b71962fc6da321424146a8b91b635c6790d18611a588e317a32c36ca70d721a29cc28db1863547495622638c6599226a48cbf6dc738829ba186294678d124637517071136444628b72624acbc94326a4a4689230c946417e8c95a1363153d0e32f443474a3a23e4186a942216464435111112fc898db20e2854f0e32fa475410db45c41c2ad0b2322848691f4946e8e76642dc5c8469864448e8e914336c464b31c622e464cb0a13145e8478cf1963546d8b71d2558a78c31c64646b90d20e5f8a086a8ab102194379864145e9231c6294c91ce1ce6eb0220e4446a8e91c64346d86b96245c35c8c8651261f43b87116e618d117a47c30c2e47d21a2c45e91d4144345098a0c5186658b71c66485b9312324346890722e5f8e711d37575)
(br 186
(k 7 24 0x16e508d51192b43a4ab0b936c888e31ae1aa3e88ba9a15a4685ca461062acb121a23238c388e916e47cc30a13445e8838d71b638d050b91426288e8b7186354978a532404d4cd1122648c948bd24a2b49a8d71723547197e39c3a4dd)
(br 231
(k 8 23 0x16e14e618d719e1d2588e30a126e16e679960b733cb317a19633c9a8b71d235c5e95619627a8c90d20a48c7199222245c6186aa4a196869410d54d47188896e41c6b97e21632c9b9130fa35c4f4c3162534868db0a52cc113464832b4414bd0cb19e2dc918e329a42c748d70d74d45e9561b648c3d87711e35c868bd13e284c50ab21a196628b72464147199208c986888b9246354838e32fd9905599e2dc6a8b929a234748e31ae1429e8d121a1ae2acb113117235c8998a2f442c3151930c2dc839192823444c91141432cad8b714a48c32ccf1c6648bb8cf22e30c8390d1c65fb0239c3a4dd)
(k 8 22 0x35c4c4c316632ca18e90cb434899370d1414414e311318a38ca191714a2dcc91291c64d48697e25e6d8a09ba39c2cc34505156434648c50d72264348311d234354bf26a1362ac61a323a425e6592315645c749054444d48890d11a988869ba2264945f9c639c464538e736db710523a2c2a49190a11c43149926a2b46a93106511d324869411aa2049197d0a52ac82a2227a7188e91915a26488a5218a19e568d515635c2acbd21a38d251ce09a276318a51ce6d8dd0ab1ba74b321ae1865c9131d2284718db0b732c1945296611a2cc6198a2f4464a996730a354718991b64ac32d1726a3a4ab0c513b4348992311733c71899324196888889862ac868b320e38cbf1ce1d26eb0216e14e618d719e1d2588e30b715a6582851d2cc5e8658cf11a42c979350cb2dc5e8e92ac33c1ecc516e48c718b132423216289a22494234d51112dc6b9071c65f8749ba39d7b)))))
(br 186
(k 8 21 0x658ad17e2cc929431a241c2fc618d1166869051c639c1c4db0c335c2f42fcb108d2644785f996254194ad1a236c7393615a1c46b8e72e42ac1366599e14a619230bf1ec4a8d11d22622349195a14a6b90517236d190cf0ad35c8988e97245c6887d29a4346a8bd11a32473a162161922644087b11e42d110c32f4748db14235c928e731432c49849a0e1ec46c9b0cb2ac18d1909b4144a49da162627184b10e30c444838e354c2fc8e8a119239c1d84395632c718c32cc10f4749299641c50ce923e23e918568a735471a7e216324414a10de3a46a8e327c29e6593b45cb70e719e38cdd)
(br 192
(k 8 34 0x8588327645c4a5131aa92892af21f46899d1ce15a5088d065584838c92e2414b68e915916d4d51113530c41488aca2dac285f8c517236c828d116e324c291724a30d1905108ca22b6a621c63549a8b72ca234828995044aca49132e21c4b08a514e47c6a90726213442d6d192234bc8e318634482846a32aa85c8cb2764d4688b317e20a6b88ca26314988e94f43445b8e918a2cc588bd0bd12a314169312aa134b909d8d15544695a15a494bf19239d4d1170c33246a8db1421868c9050c335c858e74340cb2ccc30932dc194b117a26c919051562942ac8694238c2ac6193218a4651708d232748659aa39d1d11b20a3a4dd)
(br 210
(br 171
(k 7 21 0x91895a1e56c9794f14a4648386196623c20ccf1423247187197e1963a48385d27a2347190d1b626691892a829889493119e24a5348ba8216e8f92b20a19e838d50c5444444e908d2c45290d4742ac4c8c52565b49e8a520a2f4718c31966b8468599922844192317e1629290d10e35c71a2639c3a4dd)
(k 8 27 0x838e90b94644f8629421d25588d1aa2f44c4d114a47c4a4494ab35c958a7a2e1ae8290d1ba3242ac888d52fc4dc33c8f14e4442649b1723142cce914a2f4868499aa898868b723221a4c9131aa3a4c31ce22e33c33d370ab30c5f8c914127ab08878ab22e948748fa262868ad0b7354434838bf19e469960bf234618b738c2cc29d31172294a188323239cdb0cb0a12cc4a4c914e54c4dcc517a2046a88994a34432cb90c948c48cbf0b91621d26a92317e98853c464e911a4ac5f9964ecab11d17248c858e945c5045293d2624a45e8cb35c2ac5f8d743435483a0a22218a6489b15627c588b921626432cb325e2625b9051a235c749863744c48992920a374e31ce17a2e4618651061dc678e736d93))
(k 8 36 0x32c888e22b444cd529a494a095903895a988c8a3a1924388f0a12549d8d70cf344408c893208e528e31b60c3464508c60c64f88c8d711930ca693b2ac2fcbd1622325c88ca0a1322b47485c91e27c3d8888e2226319231422f464a1639c264588a117e17e4f8ad0be324438e31ce36c858bd234132558bd11a2c44a85c8cb2b432cd10ad24a508e726c1962647487b102618db2461b6474379252f4478b914235c7398a15624a8891927a3a45e87491947443c8f90b54c2cc65a0e23a2f48c8e70c65c8284cb354284e30e31a28285c84d91a1bc3d8e327c1a24f8738c61bc4387b04e4bc4190b1962cc41ce30c544430d190b354c55a3623247412d1f1d28b96e19e2fc3889315a3a4dd)))))))))
(br 45
(br 141
(br 162
(br 195
(k 7 18 0x14e618a50cb2ac36cb909b2fc678d70ad14219e528cb4642345f97a21a8e8dd1ce1ae41c498e742c2f45f8dd1ce3a53510d11a42c718dd32441432d071c64ec9291d22e42c26cdd1565b8b092529238c6d8b326a3a44d531232344c5)
(br 192
(k 7 18 0x568568bf26c828e921a29c738db10519e6588997a45c48c718659663545e935216474588c929439c828888fa6889192510536c598bf1ce5c8599132866b8738ab0cb1f45f8d70e22f46291d27a17e5b9172164647498620a3a4dd)
(br 177
(k 7 24 0x2dcc31ae5f42e47d4149892922620a9e8c52163a442c3ea4a29a9a85b90b11a4446297a172295190d72323a46d8e72b4295170e719636d0d0b91c630c748cf4742dc928e912b282265050e9474538529924345f8e712538c4bcdb1771c629c598cf18a5049a8e926242c64923232474738bf30c30c52a2edb8859ba24a444599131a23546b8cf1d216e8e90d17e39c494e312f36c2951707d0ba2f4468ab17e3a48591927a474c310b37599)
(k 8 20 0xbf23e2528c9350b91964786199e24629d0709b4dca1882847a222543a90d1ce3a4d116d2324d5470a3afe3445e91d1864648f98a2d69788f8b0a62264439772524ed5f10742c464a4858a3a4444453130a434718629b6a783e9112324d4718e92fa2f48ea8221638c5f90d23e36c73a4a23a2946e9232568b8718cb15a33c559351d2434234db1ce1ce50c8b90d08e41c5097e1ce5c91d068a2241c7192523a45c9a96e35c45c8e90d1b62fc8f8e731430c2b4d11b6414a790d24a5051909b1732dcdd0ad24a41c978e92224346e8e742d99))))
(br 192
(k 7 23 0x658cf1b63a4738e31621425f856a9e15a6a85297a13639c7194323229e67a2619e39c898650ba4f48287d34442c9d8449964c4898b317e39cb90b324650cd705d23a314b39491a71aa469591c644c39c82a7a1aa9a9c109511a3e8444cb22415c6a8ab18a3d89e97a35c2351922e42c749861ce3a4dd)
(br 177
(k 7 20 0x20c5993511f30c7490d28638c5f8e71b618633c689111c63245f8ab22e374b71ae1c639c6d8cb18626c348558c310e2dc538a133a584ada1e156af91f0c9434534951ae344c51051115b49293518a2fca091321a8c86b9191d243473a1622632c928e91c62fc8b8dd21a39c48cdb10d35c44c868ad4642f48e9111c64949d9171ba5b88c8e921a39d0b11723a374648e717e19286898a3e35c68919315a5)
(br 150
(k 8 29 0x30c9d94726a1ec6291f1ae4bc6a91d1ce186859231ba11144cb311941c17e888e71132ac8f8a120a3756b0bf1ce8683e9d223e464a78e91ba1f5291c618a6d88e8db1c630c889351d242d4111917e57ca78e74944142dd111354644659523a534568d51112643e88291153c42c829192223a8a788fae294883889a2242c828dd5ac1f4e90e71ae868e30711322b4748d52844748f8e32223a5410b936c2e4898e7495a5111186434738829963145acb716622235d1d1c63a42c5291111f432c42cd71c64454110b1a28c8db0e91ba41c7190d1b6a787391323e4c46ba4acc841cb72162ac6b8bf1663a4868cb11923a888e709b38c3a4828e316e3148c90b30c6db0e25632d17)
(k 7 18 0x474528bf15a22e658dd1d2286718b921a39c6d8878d117e1f45c8c31924149d8ab22e374b714335c1c65651d15a344868e71b6628838db2224f48290d4642e46b8c3162444748dd21a39d0b08d1255349e85ca9e4c439d131d211a30cbea2211a6b8cea321b64649e9171ce568598e922238cbd0e719636c59a1a21633c618e922e4446490d1c639d1d10b375a5)))))
(br 231
(br 162
(k 7 26 0x1961265f8b31d22ac6d8e31ce48c32cd71ba11a1c50708d1728691d11d33c21a344568ab4448e9251c639c9b059a2245c5f9431b630c928e946423c5e8a50a52b46a8dd1d29a8599110a532cc908c95615c3e8d514e4c4598c31623245e9231c6474a692517e34441cb92763a46e96e20e2b46d8c319639c41ce931457c5b92f19e444868dd1d239d0b)
(br 192
(k 7 23 0x8893632c26d0d24a38c74874a92222a093d0cb12930c7188f1ce35d431131862e48316d24ac485e8c3414142898e719e8b89890541c41c74a3a11a6d8528bf0a530c5c9251b64351906517e39c688db1ba38d3512b1294c441d232762f47492523a186718749ba5b830c2f5071d28e874a322e46493521a2b46d8e73142ba949050d7474c295535a1d2a693513b1ae9290d1ba39d0b)
(br 27
(br 204
(k 7 20 0xad13235438c711ba2e48291d24a23450ce90bf2225c4a092515a3253521a39c2e4db09b17e2ac678438c3234cb11125e45c8991d1724147492529e36d190e31022c4508659aa2346489922e374444ad0e31ba5e855a765b88b8b31b62644d8c319639c7498a09b41c8991113e494868e91ba39d0b)
(br 210
(k 7 20 0x26c8e88d0cb434828e711148c50cd51434ac415891d21aa39d250dd38c234db0a115a354478e91ba4945fa6a15a30c7487121a4946da3216630cbd0b911a344838e922e374374e30dd2f42ad3b2dc0b341d1d21a2b46d8e71d221a8c98a23a4645691113e494868e91ba39d0b)
(k 8 26 0x38d050b7444af92332e3a46284cccb1c68388e8c52cc3150d111262898af9b615a2dc6a8e92e29a85b8c314a35ca790d17236d1909f1862ce5b8e742c30c8589b2da48c4f8cb25e53c73a8611a27c5986b95a2763187524a28439c9b1351bac48e309b18635c929561c635467897a6a34441cc911aaf86a9052e433c528db4643747497a20e35c73a1625620e7190522e5649d8dd24a42cb70e91ce32c6d91921a62b0e0991862f4648a510e8891725e18a858d11ae1ae868a11ba4141428c9052863545b8c521a324cb11720a44d2b1072b244c678dd1ae9189893b1ba7485f89b23a35d2512517e32c618ab22635ce31ce1726d818d1114221c528d724a2e44d8dd20a4347385c9b617e45c4699619e294828db46435c738c942c7184bce319648c5989198663c4f865a2e42cb7071a0e2b48c9171b639c618cb0993a4c561d5d)))
(br 150
(br 195
(k 6 13 0x9291d21a35ca18889d241435c4c51332c44c6592514e4344f90b4647383a5112c22dc858d11ae4645c90530c4ecdb14324a354e3)
(br 189
(k 7 26 0x1d238c978871422266e89f14e3447390515636c444cb0d5196868569ae1ce5c86a8cb47c2e5070cb10d444838e31ce4d8898e7494444a696124a3a5170a516630c5c8db46435c55a1619635c618e91ce628918719962cc9d8e918642cb7)
(br 204
(k 7 21 0x43468a222348f92323a38c50cd514323a3546491e1964c4868479621b6568d51c44454d1293a42f4b688d41c30c659721a22f4c4a4a11a57d170ad16630c5c8db46438c8b8dd17a494838b920a4ecb70e71b62ac618cb1d262883883a0a4449290d1ba39d0b)
(k 8 25 0x888cb26e4bc8f8d72564a450d0d1ce38c9191d1b63a4374828d11b69a888a4a22626d070c323a4c4af9352765b86e8cb11a435171071ce36c8698a222344509712ee5b4a79311ae41c868b91b68c84a4d716e5046e8e742c0fa748c319641447c9b0b343424c5989b4ac44498a26196948629b6186718898ad16e354749714d433c584c32e20ca988d729e4345c8db46424c6184996e39d0b0b31862fc7196d0c332caf92f29e39d436ac33c618dd1ae4147392b0e748c5093b1b638c50ce911f6243a44da3a2223a4688dd1c62b438a6a1ae39d2514d19e48c6ea2e14a30c5c8db4642e4618e742c3a4738db232434c5059a0e45c5e8e91ba22271883a161c69293b2dda5))))
(br 174
(k 7 18 0x19e32ca18dd1d22b43a49f11d29c738db12515a6b845ccb11e4d4bf07d0c3474988e314237430cc91172fc30c8ea6a3884d8e718636cb9067a224bc838d117e50c294c31d24946da321c615a2951120a56421e98a4a41c3a471a3a2b26a88ea2e20e9d96e16e2b47490d1ba39c64a1620e38c6b94315a45c658db1ce30c264e910d254c5)
(k 8 23 0x2222228993b23a374738e30ad35c2b5351921668385697a4947485294335422e6588f26a5f8538c31ae36c5f9231c639c6e8a10db1c69a8e21aa32c389722ca53c9288117214a9e90523a36c86a321254448e8bd1d238c82883a76374b711709b41c568db18632c738e9314474285252324447490d1ba39d0b1110bd50c828dd1ce4ac57d2314262450ce91bf1295f51d0934ec35486a4a14226ce308d36c36c658c317e3751711d1aa264718dd15a3a5350a51862e46d8cb21a8c85f882a0e4648e8bd1d214a8b8e31ba5b8ac83da2e41c6e90d1b639c6485c97a6284c8e92226b4a685ca4a4346e8e742da5))))))
(br 192
(k 7 21 0x19e11d24d0b226264629430b93a46a9171ba4342dd050d729c374c914316635c6791916e5f85b8872263144d94322e35ccb1ce17e2645b85b98a344464b90b93545e8d71d2618658c917e3146b8c320a374e30cb1724648884d21a33cdb)
(br 162
(br 189
(k 6 17 0xb717e1ec4388d1ba2ac858d71111d28c858a1a414414988b91d24346b996262464748d730c26c378d717e718e708c972294db)
(k 8 27 0x8591119e3a442d050b70b72cc74a3a29c314c921a2fc8b8e711914a6d84d8a794a718918650721563d91d17e35c7190b17a3a4c30e93741425992b1724ec6a91708891933ca191718a8990b19243474905052a2245c6a94324a3147490d192658888b71721945e87b1323547498621a6e88394326a5b4a08b32227185c9b639d5d05fa22344528b925632c47d051ae374508e30b348c6a9250d11322b4928cb1c637473a864747484154323e495071111864748b8c91564d4748dd2dc494658e720e868599b61074748693515a36c738e9314196528bf15a2dc298b91b63148e90d27a20a36ca14643a43a4cf1922dc6e8e742dab092a223a4738d71c6234234cb15617e86844ccf23a35c618dd1c64d4928e726c4c48f92522e4749a8e91ba5b8469b623a4349a8ad1b639c7498a0cf41c30c65a2250c444db3523440d4a10e24947490d4642b45b8cf2223a46e8e742d99))
(br 177
(br 174
(k 8 21 0x2521968291922242c9d9310dd3a42cc74a3a2223448b8bd17e42c6b986222494138990e232c899430ee35ce30c536c738558e9232414a18829861866b8619924ec44c61a4616e30d0b0c545c6e89297e26244c928ab222718658dd16644498a1a1726d8e76ac44c748c322e2fc868d71b639c6e84685c95a918618db22e44c5fa320ee718618cb1724ec958e922e374b710d1c62644d8c323239c688a11b66285b8c31ba39d0b69430c6b92b1d244c738db1251d236d351ba172495230c31d22b46d9172262fd190d738c30c284e32324141389f2564ec749171ba5b8568b31b626c618cb1ce3a4c51131863a46e8e742d99)
(k 7 21 0x1d229a8890521a2f295894a461ce8b9890e71c68e88ea8213635d250e917e32c8e8871ce33c558c636c494718db1ba3a5350c324a3a48e8509c61c69a8dd2dc2b4598db1ce26c618cb1d26283151d1724146b8db17e44c86a321ae2dc618dd1ce8583749319e2cc528d52862644387d22e26c2dd2b14e24a5f8444a51724146b99639c2325c9b638c314464cb1322fc6a8d717a38c858e930da5))
(br 237
(br 174
(br 189
(k 6 20 0x5b8998a519e35cb30d74ac869432762fc19e35c93216898870ab2264d90506313614a898d51ae324cb06b9564eca18d52269188c9111d22dc689051ae6185597111e35ce31ce0c52e4db)
(br 204
(k 7 15 0xc91c61366588896623a3a4718d730c738839112fc234284e31d25249495f21a262658e211a6d8738dd2e43a45c9611aa414558509c61c69a8dd2dc2946189520e204328a11724146890d1b68c88b85ea0e2b46d8c319639c7498a0ab314498e91ba39d0b)
(k 8 21 0x30c444cb192374748619a22b430cb312933c35d1d1252e4738a18e722e57cbf1b61ba38c748e71b69a8658c31d24746e8b89c61d25596e282192838cb15a36c738e931433c5b8c311e194828d10c32e46d90d46415a6b87d16e39d0b0d519e11144c5c9174648e8e90d51924750d10e23a6b855a0a1ae9d8a18cf42c24c2e4b31ae9184f9191d22dcac8d12164146b98616e50c6196d15635c9a9c639c2e4db6ac2ac9d8dd1412348292b2461ae8e86ba4a4a4748e7189136718db0bf1aa38c6e8d11362b4388e94d41c45685c9863a4928db464414598c31d21968b8619c6374b70ad1d24346e8e71928585b84da0e2b48b8db1ce30c658e9315a5)))
(br 150
(k 8 24 0x315131ba1368f871292414958b30b7196838619d21663150d10d4a4294db09b18671838d111aa3a5350cb17e344988a118a1944790d17236d1908f26e41d0b0bf13e35c8695f2da4148588f25e53c73a8620e21a8991f24639c445291431423195325638c234db1433a414a888e3276565890d71368e82951129a56cac9054d443426d1149433c738bf1ba8b8568bf1862e46da321864745e93b1d238c6e84da4a5b8618e91ce36c8c90d31423c678b71ba39d0b69426c33d111862347393b1d236c7192b0e31ae9184da3a0e9444828c94d43445fa4a1865b5170e32764745c9351ba5b85b86b95a284868b91b68c8a091921a344508e71b66284185c96e33c6e8e742d9909296e26c444cf1172ac44d3b0cb50c9a8e90ab17e8c9052162323a45b8d121635c8298639c444929c614a30c8891936d7b)
(k 8 21 0x6188d07718c5386915a29430cb90ad33c558871ce1726d8569ae2626584353123a4146e9071c64947393620a17435cad23a4946d90d46432c5c9072562f474874a7623a718dd2dc234838a112a1c44c94315a32c738e93142b4a685096e33c7490d1ba39d0b0991aa45c828d11b62e46b83291e374568619d2222868559960e235c5fa0e22244c828c324a38c6e8e726c4745c8ad24a36c86a3220a2cc619172762f430ce90c338c6e96e246464508dd21a36c738c917a628558c31d21f45b94d24a4346e8e742da5)))
(k 8 23 0xd5156156659131d24943a4c50c54341f4748cb11a3186ea521427182ccc518638c6a8b91c4738af9b615a2dc6a8e94d4284b0867a6e23c9490d17236d190c326e41d0b0c31ae4147189b1964bca78e750c3245b8dd2321ae6785b95621c9a8598cb29426659abe19635d430cb1624d841a0a4ec33d0b0b31ae9184091323e50c5c8d51d215cc30b11664dce31b639d5d0b311124a898b921635c45d4310b4bc3252b1aa17274895a1a16e8288890516e50c6291732c4c48e8c523245c678a517a564859051ae618e707111a3148c88f21a6d81f49b14a30c6b9c6d28618479a22f46e87d1d243426cbf0d211a648599c629433c718e918c1c4b91ce1aa2e4db06191a658658c31d24148e8509c61c69a8dd2dc2946b8d117e23a5b8c3172414868db4642b4598db13630c658e71d26286b8b720e3a46e8e742d99)))))))
(br 39
(br 162
(br 110
(k 3 5 0x10b13638c86917)
(br 141
(br 195
(k 6 19 0xb31c6234558c52161964d91314133c7490d07d2fc464286829962fcb90a545c3148c9b619e26cd11ce19e17a5988f15a32cd7069c951f4648b90ba1362dc9909a2ac38cb10b71aa468bd27a4746b9172163a4c3)
(k 8 25 0x8896b23a5e4898cf1d247c718db1ce1c65f85c8509363149a90b2323a49da8220e264d705d1623142688d1aa1f45c8b717a4f48e8e91ae232859860fa26a889191d26888991129e36c6b95a1565049890723248c508db1ce9289884d97e39c6da1a18636c85a2ed58718ad1192cc5588f21647c648c522629c7490d24a16e38c67a3a2265f9170cb2323a48693117e5c8869052261943a8c525e45cd11ce2326d8688cf17a32c5f8ad35c2dc4c8b11722cc20c5d0fa3544b55910535c5e93d23a5348b90b1d261b3217239c648a50bd4147491128231452535125464535310db21646579107111464354e315a494234db5b42e51710522e39c98a7a1362e50d09b2264348b8e73442dc71a3a1562f4679051962fc569ae11a38c649231ce2ac6b91923a2f4858e930d81))
(br 171
(br 192
(k 6 22 0x33c4d4b717e4ec9e8ad1923546891f25644c869051070b7414869964c4748689131d2414868c90cf21d110a538c42c8c86296e3546b8cb2763a4719862866d8e7)
(k 8 26 0x67852a3235c8e9311ce30c5dc918b7262978828cb1ae4788695a20e898d512b22e6d88e9d218642c6d8e944444ce311925245c9d94319648c898d12624447189b1ce9286b9251192dc6891f1aa32c8b93b24644c504e917e4c42ac5fa2243444ce31ce22e444db0991aa32c718b71d261b9e25e2326592526a16e5251d286196959290cf2c4c8882ae23445f93b2624443246591944c7486ba1a18a2e4db07d222494e30b730a2646588caee5346b8cf25e4c4748d51c6618e76ac26c7390521a2dc748db0e94d45291d0cb41c2ac6d91a38c434d709b17a39c64a261c64346d8e91ce6282dd6115a1a2889072263a49290d464284444e919e35c9292f21a39d0b66414a5b8cf2224ac898d510b4147490d052a3226c899071ae4c4cb11119644c8e9311d235cc31ce1ce30c234a536c1c4628b738d87))
(br 231
(k 7 24 0x4c483864856936898e720a1368f93d1b64ac41489a523a426c5fa4a1c62b46d88311e2cc658e924a2e8bd0e920a8e86da1a2261368297218636d1712535c4742fd0721a36c7398a0c32fc839051b62846b85f92544c2e4a512320a2fc9b89b1c63190d1cea18529131323546d8bd23a3a5350ab0cb2dc414b90b930c688c511136c509251d215a2347121a8c8464b30ab3145e85b99e23c8991119230c6a90d1d239d0b)
(br 192
(k 6 20 0x52856a3215a4d86aa264f4588bf0c514a3e8678934143a4bd088a264689e94217e8683a51348c2dc74a3a20e32c5f8ad35c44cc918b13644c9d8bf1ae1bce306509914a6588c96e2f46a8e31d2618e7)
(br 204
(k 6 13 0xcb1c614a345111132b450d0d1d21aa39c5e8e34942e51d0c317233cdb10520e38c649351d25b84791d21a36c7398a196444568889b6284389251d28c88c9252261726b8c31d239d0b)
(k 8 23 0x6ba0e4447187198639c4944d91117e45c9592313229c688c32765b84bc9936c22214a2ea5a1f45996d0e25348f85ba4a434649961721725b91323a42c9a9aa1727483e8b916e48c5289b1b635cad0e316632c898cf23e1968b85ba161969d8e921a2265f84c8cb0de2b4d711914a3a4658ad1aa4348b89b2622fcb90cb226688298e322e6d8314cb1aa2dc474e31d2618a188396e2328992b26a3149291f0b92fc465310b74742cd0b1d243432c5f8b738c2e47188f15a32cd713b36c648689192862e44643e9961ec978b71d2324c357473b6e20e222658b718a2f48f85e97e41426cd11d2434314db0b723232c448a51b626c4193117e5c84d8a51aa7185c8ad15632c988e335c47452992222254469351323246290b2322dc7498639dab)))))))
(br 192
(k 7 23 0x25430cb117a23c6a8a10c34748290d1d238c528db06a97e5c8dd1ce07d2b41f4c314a2e42e99618664833c82a36172658e915645c528c9186186718719ba5b88291d1431c4d713124a38c6d8a117e324568e921a3747398a112254508a525232c26c6b95a0d7294b91b643519062a3a3a4b0861a0a354aa94d1a21663442e4a791d2dc6a889494315351191a28890d1ba39d0b)
(br 42
(br 210
(k 7 23 0xab24a36c4685d1d239c9487d27a45c6488894a14a8c89591124647c8c8cf1b6828529c62f41925b8e31aa464748a54740fa2b4cf1d23249e91d0bf38c688e744c29c1d4b311a2c4558b91c642c6a8b71193a4c313117e39c8ea1a0e21622945d09a2f4468629322169290d15a6b85f89b15a38cdd)
(br 201
(k 7 21 0x8891d1c6374738d723e45c898af8b71aa6185598a16e44d290b72cc374e909b49439c4da1a1c6234db0cf1c636c738d5186186888618b344d430e71b62dc718bd1aa3a46ea6a1662845f8c317236c629314643246289b1261725b8d518639d0b)
(br 183
(br 141
(k 6 21 0x83871a82494898d52b245cbc8e92c2196829291a22a645c5ba2216eb88629ae22236c928e750c2cc958e32823a46ea6a2622cd0d0db46448c2acd710624c6e90d1ce30d0b)
(k 8 22 0x6b90b18639c314cb1072dc4952b1134c48c8619d21866a85f8ad43430c929c627630cdb0c32262cc5092b20a32c39d0d15646430cdb0c938c39c6ba4a1ba5e8619aa0fa74833c5992544c738d51ae56b920b730c598cb1b61ae44c8f0c515a868ab14f38c1c6529aa23a7484449b1ae928678db465ab0b30be224738a51ba4c44d8db2325c844513196414868469b6246958989c61966a8629d21369285f9371424bc918dd1ce415430e91c636cb892b1ba9a86da3224a2765b8d5186374868e742dcf0d718624c42d0719626c898ab23a21a6a8558c31b6888b711d3a433d190d538c32c6b8e323239d2510524a39c9a89296e2ac8e8c311f1ae29c498cb23a2dd2f1c61c630c659aa3a444c6193514a4346d8e344433d1973c2fc618b31d239c5b92b1962226d86e8e71aa8686a9c616e38c6b8e749433d196ad57))
(br 195
(k 7 17 0x30c8891311149430ce918a18639c6b8e34744a4b313b36c2dc738cf1968b8889711b62cc68a6a1562cc738db4342e4988d723a31492a3225e2dc6a8c32324450b0b31b639c618b71c615a2e4d50c33a444c88a4a1ce36d0d0b728644ccb16d26a32d1711d1862e452a3225e2dc6a8c32324450b55c42c678bf23e374598e91c618a2fd25135166688e7111286314cb0cf4646d8889191a2234588b920a38c6a8e916e42cc30cb45d1b)
(k 8 20 0x474354e315a2ac3551311d314a6862a4a1c6598839d220e444528b91ce5c482a861ce18a558b3434414469b62223446d9714d433c508db0b930c389254643545b8bd1263745c8c31ce858494e315644c618719aa1ae4c87395a1862dccb0c33a4354738991928689288d36c3245c8ad1422f49888911e628568a11a2194868b921623c6d8c54642b12516e464618e71c620e38d050bf23256498a1a26a314db1313a430c6d8b714a38d1108f1022e4869a2ab8658859ae4c4a08cf11d2dc6e8e71b638c50caf91118a2dc9a90b30c30ca7a321962dc388d517a3789a911142688599d21ae26c658b31b62dcad0d722639d250bf25632d1746dab)))))
(br 237
(br 150
(br 141
(k 7 22 0x68a2236c4d91d20a162294738c91aa2345e8e91566188e91341c2843e8e95044744da9e1ba5c88e9111ba5b84da1a136928a189b35c2944c4cf1b68c8658c345c474a090d1ce32c6d91931448ca1883a3a4ec6e9171ce30d0b)
(br 171
(k 8 22 0xe91c62dd1120a4ac598cb23e26c444db24a1b657d070b91ce32c6e8cf45c41c6d8e71d26284f8e71aa2c50d0cf4642cc494b71aa24c619171ce858598db1132b46589b1564745b885a3221a6a88e9d21364748390d1b62951118938c32c6b8e31ce92b8619e3a4718e719630c47c9a92b45c234db11144c6b8618e915a23c5f8cb2c2324738db21a6283a4ab0e2434478c51962e5191431ae30c6e92f1ce85b5619e30c6e8e920a35c9a8e710738c30cd51b613665856a320ca204619a226a6486e91d1ce464b90991ce30c6aa161863a4738db232434c512923238c828dd2165bb4a18626c8c8e920a4d48e8659ae1aa928e71b62265b53b1072223550b1c622e42c8c91d1ba5b85b891a4a434738db31587)
(br 231
(br 195
(k 6 17 0xe917e35c5c90d1ce36c5f4b30bf28436c9b12f1666585c8db06533d191191aa26d250ab136718839111aa858889172323a46e90b0d5494b711d21630c8c90d1ce36cc5)
(br 183
(k 6 16 0x828618db4446a8e311e25e44ccb1d217e26c718b116683873a2e1ba2628891725e5b84da4a17e286658d71ce868838e924a36c8698a17236c67a3213b35c8e8d514a45c6190d1ba39d0b)
(k 8 23 0x39c8893b32e18c719892564d4344b08a12924c5131354744148e96e1ba7485ba5217e2346ba1a2262264d8d74942dc8691f24a8b8899251b6434c50bf16e30c688b921a36d190b316e4ec498e71863550b088a263a46b8ad1132cc5b49a9562e438c9b14320a838829962268b92511d1ba30cb70e31368f8659431ce8684d9b61d223a5b8e71b6434c511116e14a5094f1a2434628b91b68c892867a264ec498dd17230c73a16d58568bf1864346e8e9068986468d71ce20e718439aa36c30cb90c31ae44c8b8b32762869899619e294408c317236d1913532445c929071d2414718dd2dc41c504db1ce3a48c90d3142dc92911126354618e742da50688db4447198926a172828e909b26a8e85ea4a1d28b88292523a54c8b9291d24d46e96e28636c73a1a1423742692521a2345c8e720a4a8719ae16e14a508d1172494868db4644948c93515a36c738e931423c8388e96e504ac93b126354618e742d99)))
(br 204
(k 6 17 0xcb17e2dc8e8e90d5434828db0b94ec36c8d1ce14a4744d9c61c66b8a18cb16e3547498623a3a4868e71b66282b4cf1312e4628d124a2846da322b633c6b8c31ba39d0b)
(br 210
(k 6 18 0x598bd1ae2fc718e7074a26618d10b3434434c91b61865c84d89b9562fc599961ce33c65a2e13b1c6839172a64a4748dd2dc294568a11724346da3220e2826d8e71d24648698a16e11e6b8c31ba39d0b)
(k 8 24 0x14f1b638d1120a4ac18ccb0b95b48e8889aa11a74838c8d2ce48c318d141c33d17083a3a45cb709b494324658d71ce8687490d14236c7398a22e33c6da3216e30c6e90d1ce858658d7286464464cf13650432c4da224c47486b8e94744a4559251aa918688688b9464a691f20a4c4c311d13635c619c62626d8e7071a2236c598ad11326c658e90bf1368384d5051ce23867a2e1ba2e49d8cb1865b88889b494474558a12863245f8cb1ce36cc50db166868988cf1b68c8498cf186374868e742d6f6dc44c749051ba39c718d511e32444cbf1722264d87194320a838b6a2e2266592511d1ba30cb70cb1c626d1f1432be39d0d09b36c4c45096119239c6d90d314294988a1102434478c517236d190d716e30c6e8e742dab))))))
(br 174
(br 171
(k 7 23 0x828d726a5049190723a3242ccb727630c30d132623a46e88c97e11930c648b71a23a51113518a2dce30b321644d0d1ce16642c6b9131d23742cd0d20a1052e48990d20e324cb08123a2ac6b8991d2324829861aa4449291338c73b4a2e230cdb12b1ae3a46491f1ba44c444bf0d54348288993b1ae4c4cb11323a414748d730c7385b94318a494e30838a61a48f8cf36d87)
(br 231
(br 195
(k 6 16 0x44c6785c9b617e928dd1d24348e8e71ae136658568b921a23c928db4643a46b8d11ba324868d51ce8583548d38c2ac618e91ba38c49455a461668596e0ab42c868bf1ce36c6e8e31252624d48c96644c68856942254c5)
(br 204
(k 7 18 0x5f84449b2cc828e31922e46d8e70e31323a4c30ad11a2648e8dd1d24d4738d21564148b92f0c62cc9d8c932c4449291d22e3a46e96e19630c468e7254414d708f16e2845c8d120a36c86a320e341c658989d22842f49a95a254c513b186584588d714a374868e71423550b)
(k 8 24 0x13111147c898e911349447d2f1111c43a4738a6262ad89a9114a44d51d11341c30c748db1968b8888c8a464948b8e91ba5b83e88d1ba134950cb0e28684d9ae2261567190d0c336c7398a0c319e2e9251d214a8885b95a36c86a3220e35c738c31d23550b0e31aa1ec6e8e717e4c49588f11145c5688989b32c7486b89b4944d529074a3a3746196e11a49430c9b47c32ca18e74342e4469b623a45c868db1ce2844d45e95a254c505594a30c3288f17241445d4f1b6435191131ae374618e71d23550b6ac32c3d8b912a294478e9052a222646b8bf162568751aa162264228e215a2e8988a54d41f48990d23a318e70bf374374444bf2f40e25f8d71c636c8d19222e4ec9886595630c748e31ba5b86b8b71ba39c618e91aa858618e924a38c6e90d1b639c648bd315a5)))
(k 8 23 0xa0874907474919250cf2846e8c91251d28588c90223232d711292fc588d10ad0fa1629893b10e474688e91928886189b15642c6ea0a13e2944d8d518635ce31131963550d06a9726d8e71251ae24a5f8d12a6354509071725049b8528c316e2e5191923a46e8564cb15630c6ea0a196354838a516e2cc889c61ba3248e9191ae42c82a1a1422325c9b639dab0bf1c6222618d122e3a4868dd0c335c30d050c32e4648e70bf1561c4cb09918633c469b60e232c618e911e434928db4642ac828e328e4ac6492322e3a46e96e28238c9290d1a22846d8e717a628678c31ae204528dd21a39c6aa16d28748b124a4146b8bf1c60cf26ccb23a3245c8e713124a1728e93b1d2374b71110b926c9a8e916e6185f89b1ae39d0d0ad11a1c4db0a519623c5c8c31a2284868db4644642f50715a36c618cb1ce3a44a98a16e33c6b8c31ba3a4508d542d99)))
(br 210
(br 171
(k 6 17 0x4f49289ea52314a693126a1c6468649255b42ace91312263245f97d444415190b91b64ec898e71ae56844d252223a49a97a22639c648c521636c6ba1a1722cc5e8c319e4c474874a2232435cb121a39d1d0e921a38cdd)
(k 8 21 0xb119e4ec688bd113284829890a54d43a51d09b2e438c4c8cb1d2618e70bf3743a4658ad16703a5587121a8c89a99215635c468e91ba39d0b1070ad32c748c31a238c42cdd2dc0a25b9171c64346d8c323e2fc6e8e71922f4c50ab17e374528d720a23a7184c8e930c738db0dd17e5c89a9921362b426ca122e174388c91662fccb11123a2ac74923192374b71890e23a4b08ad22236c86a3224a36c8c9071ba434738c917a6282dcb929a50c888d5226166838cf1863a46e8e742c2b0c31c63a43192322e43438d051b611a26cd709b2be658b90bf3747385290d15a8c89a99222241c468bd1c64746e96e23235c5590d1aa3a4618e71ba8588e9311ba584868db1ce324689193151b))
(k 8 22 0x33ca68dd2462fc928e31ce2f42fcc31d23542fca1859a0e26c538991d23182fd1120a6888899228621c389371663242e99620e44438d1d18645c748dd2dc136838ad1b630c658e71d26288b850a26194478b920a36c86a3224a4445588d1aa344a68e921a2846e8e742c14a26cb31c63245c8db1ce13644ccb0e31963543548d1563a4c314111a3a4988d115a2c46912b24a3a48e9351c63246e96e15a234868b90c639c8292a286414d70b70bd41c568db18632c738e93142345685b9721945088f1ae4146d90d4642325b91317a4344193b08f35c618e914239c6ea161586185699e3447490d1ba17e38c8d1132ac738619b615657ccb135324374b90b924a344718c31ba5b8af91121a39c828dd2545b4d7055a3a4346d8e71d217a4d4ad1a2628b68c329e4945c8db21a8c8839250d12dc8c90d1d230c738dd42d1b))))
(br 150
(br 141
(k 7 24 0x11115a2945c8d120a374868e719638c414d709b17e224438b919638c6f14341c26c7d0cb1c64454109b53c30c38d1d222374b709b4946d85286899e36d190c3196495170d119e4646e8e71868588e8c31d2434738cb23236cc5)
(br 171
(k 6 21 0x434bf20e33c659a926a35c7485c8cf46426ca11ce36c3a85f8db2621d46787b1ce27c2588708d26c63089ada36c65a761aa26d250d738c3a4688e320a374b70d718632c568e913636c7398a1562dc6a8c31ba39d0b)
(br 231
(br 195
(k 6 16 0xcf0e930c8291d1ae39c718db0b320a6588e9720b930c658db46420eaf97a32441c888d542c4a48e91922e3a46e90b117494b70cb21630c8c90d1ce36cc5)
(k 8 30 0x38d0719623a898bd26a35444c8d0ab2b430ce90ab2da8b850a4a1964ec6e8c32dc26d0d09b2764d4db0c311f36c928e912a4344d98a17e30c5b90729e434628b91b68c84bcd72823545c8c31ba39d0b0cf1861428e8d720a38c738d514a36c2ac4785d0fa624598bf32c41c8e9722522fc618b91b68c83e9921d25e86191923a3a4828e31ba5b8838db1ce3748c90d3144bc5b93b1aa30c6e8e742da508110e1145b91d1122e428839312222528288fa0fa2e8c911d1566a864a5e1869a8898871364d46a8c61c66e86e8c3286294690e91ba3a86e8b922630cbd0ab1d236c8d0cf2261c64d8b91ce414950e324a6b8528d71862e48e9251b68c8618cb1d226c6d8e73144945b93b28644c6a8c31ba39d0b6642c2898db2322dc53d1123a48c35d7116214e98874862996a08a091142c464868e7344504e309b17238c6b8e749411e5b8e745c50c314cb16e42c6a8e930d6f))
(k 8 21 0x4448c8e71aa3a48289d94f36c36c888e9252a08a79132868685b8e742c2dc588b31ce6886a9c617235c73a4a0cb2dc678e745c2fc8c8d71aa21c928859192e41668ea462224749b119196418e90cb1aa41c8c8d12624445388713686855a0a2163a43889b1069d89d9b62862dce31ced58898a196632c32d110b323a4d88588899635c8b8dd14c464889414a441c85a0a18a4646b9061662ad231d226235c42cb91421f5250b936c7386a92528271b4a1252cc23cd71364447490d20a324418438b71361c4648c532c4746e8d738c4449d9b639c11e898cb1ce38c468d52fd990710a52e44087b16e38c6a84f9d242cc3))))
(br 174
(br 171
(k 8 25 0x2322cc5f9251622f4628e326a32445cb71131c69d86885fa263a46b9051c6324c30b316e30c7493b20a3246aa1617e6e86e91d2624449d913434738838cb12621cbb8ad192354354b916e45c5f865a76216899311d20b72fc52a220d544c7494d2623248298617e6e8898dd20a2f4e31ced286590d0cf35c35d0b10b2cc5f9352524ec35d2310b44c9885c9d217e2dc7488744435c8c8cb0ab3a45290530c2fcdd093142294e31cecc85c8d712b2ac918b30d544c9886e9d223a8888991d20a3a46b986186314e31cec38618e720a48cdb)
(br 231
(k 8 20 0x898ab196374628e906b99e8c85091926c2ad0510711d2dc658a51aa7185b8c51a23a46ea161962646a8e91c66186592b2263550d0c3276464db1ce1622fc6186da6a21a2c48d14a1866b8e309b32c6e8e70cb1863a4928db464648838e92da5e8928d120e3a4718dd2dc2ac7491914a324868e71aa3750b131141464868a11b639c5e8e3315a508d0d126c2c4c323a2945c856996374738658c31d253c928db4646487497a2522324c4cb1c630c688e91ba5b84d8e315a36c618cb1ce3a4c50cf1861626b905232324528dd1ce3550b66445c4a50d216464464cf1d21d29885fa221d233d1d0ab1aa4148e8e91ae61862943196718619b639d87)
(k 8 22 0x15644c8585f1ae0fa35c3585f21a23c42c871725988991d26c35c8320a17245c898d50e23146b8c932c354588bd126294599c622e44c8889b0ab42c4645e8c92cc4ec82a461ae2dc65a5222232c649061aa35c5ba4a232748838d725e35474a3a0fa16eb08d518a494e36942b4888bd12645c5c88d1d2354508c921a374828830cf0992dc4d8c51926584d8d71ba7187187d13623426cb71923545c97ecc8e711913126c9d9b61963543285727a1345b8e317a3a4c3)))
(br 210
(k 8 22 0x22e23e829352624a439d130b911a6a8e909898644d1107d2268c88987d1ae2947395a1d244473919186858498e920a38cbd0cb1ae44c858e743420e858c322633c8f8839ae16e4790d0c338c6a8e7474354558e92324f41f517119294508c913133c2e5050e90b9464649371122848290719e2c51d1131963a53b10536c2c48991d43430ce30cf0e34bc658c315a6b8e755c42c4f50518648c5f9352624444f5190a52b44d57d09b2342250d0c3246494868ad35c6485e96d27a435130b909b2dc618e91c68e8e746c44c2625b8cb2e44d85299e2fc2fc7d0bf20c4bca1065972828658e92169d90d0b936c33c748db234314899c61662644d8cb17e38c569ae196294c90d5156414718bf17a3a48c8c930c7385621638cdd)
(k 8 26 0x14d4443e93d1d21369287397223e2e50508d35c35d191612223449aa261362c46b8a51ce568889051c63a4bd09b1ce2c48c90b1b635d0d0e324a4448f90d22620e6b8c30b7534678d51d239d1d1252321725b8bf276434898d520a16635c8990732c7485ba6223a294898c90cf21d111ce11932c5b8d51d26185c93b186434db0bd16e71aae0b91f4a68bd16e2225285b85a24a4d888a161b63a48391a2da4d485a0a2526b8888c34642e46d8e714a35cad1191ae44c858e743435c988b897233c618e32223a473a3a8d8598ad2524c46891114a19e658b11062846a9051d24346d86588ea162f48b87115a44c7490d11236c989720872e46591319e3486799211a2f48b8691aa3248c8b92fc26c629c639c17a5986793226c6587d17e38c569ae12a23a4c88d19635432cb91192dc718bd1d26185619e3a4dd))))))))
(br 27
(br 141
(br 150
(br 183
(k 6 26 0xad42c9793519226c679230b74746293b2624a4898dd17e4447485fa1a14e53d190b11ae2e4629a21968b8e71112623a48290b22e618829c623230cdb)
(br 195
(k 6 19 0x4ac9194121654c898dd21a2fc94867a324c4748868d123a888529c639c2e4db0e322657c9a8e916e3148c8a29b642cc30c319633d17)
(k 8 24 0x30c2b4d12c21a2888e909dada9882951165c44474b1217e43473abe23a628888cf4644446196e1d221a888fa2766d85b98f1b657c9793b53c1ec679531b6374958ea1b6614678e921a42c8c9070db53c1728c935216df8538fa23e5b9231bab58ca9c61a219e4c8ad23236c6a8e92844ac8391123a38c9a8e950442c8f95f29e39d250bf1964ad170cf2161626b8ab1d24343552509b2fc2ac5f8d744c24c55aa620e33c630d723a26c438a517247cb30cf45c414414b72324946299639c4ecdb11d38c2948c8d11922e45e89918a5346a8e928242c6d91730da5089a2243430c8d25654c8284c51120a38da30e3226435bf11121ab5888a6a2be838af911504234db24a1b6344619251728c88c8ab18654c498dd1ce858868db23232c738d123e628658c31d28b82ad051a242c888e324a54c8b8dd2dd99)))
(br 162
(k 8 25 0x2dccb216324898d517e33c7490d1232166b84d9c61c633c5ca3a45c314db1192222f4628e3216474748bf22e618e709d9615b4295110c52f49a92915a39c918e90bd0fa28473a4a15a39c2e9ad4c417e468ab18a2dc8593525249439cad17aa685688d14a4a51916122e41c98a7a105284b89411d24451d0d71ce36d0d6ac4c48c9072262e49e8bd1923546288ca164944951d22e3a4868319b61422fc649c639c5b48592518a2f4d716d29a42c8e91927a45c74986cc8a7941222136688d51922f4465131323142226897e0b942d250b74748b8e921a136474e31ce2326d867855a0a2f4d71111aa2f48591927a45c8e8e930d8111911748cbf9110d723ca78a11964bc868e311936c13e558db2348f85b8ab18635c918db0bd38d0511117235c4d97e16644c5299239c234569131ae534618bd23a3a4cf61c42cdd)
(k 8 23 0x3442b5131351365f8e3192434528e91ce36c156618a5226658618e72e44d4bd0b90cf474888c9186142718ab22e4d4b70389866b845d1d1d24346d8d11ce628499ba2824444092320a3143a88d21a8c86891d20a4dc8c91121a30c748dd1ce8583e8e717a0fa8293511a3a444d111251115b5310bd4a4354618db20a4d4948c95342b4d70ad46429e838d122e44c648e74f4224898d71ce868679050b935c629172523a471861a624344351111132473a3a2166eb4a1364344c4a514d30c899491434a4c494120a4944353d0e747444c8e9251c639d350d51865c89a97a2b24ec345111c61c68e8c915645cb70c335c26250450917474868db1ce62883856a2248c828c524a36c86a323740ad2e44da4a4648890d1863a46e8e742d81)))
(br 171
(br 192
(k 7 18 0x498d70992ac42c6296e3245385699e1a22e46b85fa0e4ac8996616e2e46b8dd20c6a82ccb93a437455a1a16e8282dc2b4cf4647492532c11a5b91129a4745e8991aa1567498639c3743e8d717a718568b926e29c434a120a39cdb)
(br 204
(k 7 21 0x21624a6b885a2647c6e9070b90b943c5f913142598898dd1ae94867a563242cc3e8ad13644c8388ea3235c889060cf2ad2f1aa1727486e92b4342e45ba0a1194148f90f2524c4868c5166324898d524a3a4cb0c522e32c749110cf2fc9d9591a216e828829ae6188391124a44ce31ce15a314659251ce29c8b91121a33cdb)
(br 210
(k 7 24 0xbd246166344b72762349891f256284295172222fc2fd131923546e8948509727486b92b4342dd05082972494868b319e41c899311ae6586888c9d21d2988cb16e45cac93b20a2326b98639c4c4889252267189d92320a39cdb)
(br 150
(k 8 21 0x11f0d7494898c320a246838d517e262868e71172264c48389b286658929c6246434db1293a430c344b71d2294718c921a36d110cb10b4148e883a821669493b0ab48c4651317e1ae868a09d216e4d9310ab17e888e70cb1666d89a9c620a614a991726a38cc488b98a42c74986e788c8cf09d97e8890524647c35d0d14f614a094d0ad19e988dd1190b32fc65a0e18645c9589913e2cce91111962dd2511f26a718678a51726d8e76ac2b4658b71664a4868bf10b464988e90a54442e4db0e923e3544f8a51a22e44d8cb1b618a55897a164146b98637432c5b9c639d87)
(br 174
(k 7 18 0x23e5048c86ba1641c6e85c966192868bf0cb1aa2cd132622327488ea2221644c7493d2623444d90519635cc30b718a718919b639c17e888cf23a2267490d1920cf16e65a0a16e33d0b0b74ec44ce309b36c46442cb71c62f45287b0de5346592f26233c2ace930c414978e318632c868ad35c42c749ba39dab)
(k 8 26 0x18a57ca49052c24aca19911425b48c93d26a4c46e88c9891625251d2e23a444ce316d36c50c9790724a8689284695a1c4738e934444c3a4c323a294718c921a36d110dd1c641c5f9191252b47388e99e29c315171861132fc5693535474847d051d24645689b32c32c73a1a24a11a568711ce3a4d111f36c11a2f4c314a4746490d1b688b9e23242c838a122635c42c444c3414564a091332c3a53113122648c8292b27a9488899229a26cbf05996e18a8e9131ae4c52510b3742f46e93d38c2c464a1a20a6d8e76ac20e9192f26e4f49a9432565248693b2522fc32d131d24c4475110c523a20a658bd1323547498639c4dc739b617e6e8388b738d87))))))
(br 231
(br 192
(k 7 24 0x88966504629251a22f45c9171062ac2e54d1922524646b9071923750b0c54bc6a86a847972748888d525e8686b90741426433ca51aa3a42e5050b74ec414d721a3246299639c474a688299618a4c84ca7a1726a8bd16f3a4c30cb186314648bd1ba718989352222228c90d27633cdb)
(br 204
(k 7 21 0x13620e5b8c91ba156324bf0bf53453892a5620e444688c517a284444bf2563245c966156978d50b93a437495a1a1ae8285288c99e19e4d8d51d20cf5150527620a6b90d192314cb1ce22215c5b89917a314534d114d2e46a8559d26186185fa8626c8e8c917a3142dcdd38c32c50cc311a31430d352222228c89d99e434db)
(br 210
(k 7 18 0x26c888ab1312dc42d4d14e4ac33c5b8bf1922e45096620e82855a5e16e4644c9862222c50d0c3354738828a0a3216e9d90d06795698898ab221a6b92518a658888b72863146e85b97a354e30cb27630c888d526a464679b61412e4988ad1a2444e9)
(br 174
(k 8 22 0xb319616282832a8643426cdb08938c4753714348c6e8e709b1b639c7491d28430cd508d32436c688b3192495350c31d25e8739131b657cb90ad1724747493b1922acac8dd2dc30c6d8cb1ce38c8984c8e328439cad1d2628b396120e14a888711420cf444ad1d24946da321061665b8ab1924341191317a504498c31aa3a46e8e742c30c494bf1ae26c828c91ce36c1c4b907113236c748a11363186b89b22636c838b323e658678c31421d47492517e8c85e8c31aa3a4868c91ba39d0b1c614a42c618e90e9474718dd09307e3749da465b82dd2320e2cc738bf17a38c898dd2623a44485e95a34439c718ad2844c49531587)
(br 162
(k 8 28 0x15f29e4ac30d0b23e48c5b861a2e2328392f11915a67855a6e15647c67afa4ec2dc6189f0a52ac8d0cb35c4bca119217230c6890b20e2ad0510b37430c6a92b26244cbf12b1968685e9411623449d85e9ae28498a4a39c4946e90711d414e30e30c52e46192f1aa4d4679b610b494888bf06b9668c85f9362168292f0ab16e264c31073542ac6e9d22228688c89920a2e4444ad1d216e928b31ae26c648c527a434cb1ce1922ac4d8c517e44ce310520e4648b91121a6db0e2322cc2dd2517e4c4688cf1d21562fd110d145c2ad0509b0649265295b2622cc6b8c532c32d0d1ce222102688b91aa4747490b1ae414c311d222494599c6172294888cf1562b4598e336d6f)
(k 8 21 0x22216e718d515a1ec958cb22e23455888a4a186748a1855a228985989b1ce2e50d0cb19e6d8838db1ce45c8698a0d1444829491ba36cb8a6a18633c3a8b71424946da320b333c4f89b16e30c6e8e742c50c88888a3a1668c92f1aa3a44450d10726c35d050b91312948c89b1ae658e71112321d2949171962ac4d90b1aa35c8f90530c4948e90513671830d3b36d8711d0bf4445b92913e45c4751f20a16e9584da4a20e5990d12336c41c868db1ce3a4c514924a354e3091a6247c838c51724346d86d99e23c978e713e35c82a8616638c958e91ba5c46da6a17236c67a3219e3749d91323a45c618e742d6f))))))
(br 192
(k 7 26 0x2c4528991422b4749491114a4868d70cb494738869921d25c9410a18fa17e5c89f14a5b47193b1862ac3788718c2e465a0a21a39c74a7a17e6e84da3a0ad186898e71b6375351351ae5e8838d519e444918c31d24742cce326a3243a4dd2dc35c5285296e2e4828db11111a6183a94247486a3224a3a46e9071c626c8c871942254868db0812e4568e73142b42e44ca4a44c888d520e0fa7490d1ba39d0b)
(br 204
(k 7 23 0x678ad0b92dc6e8d12861568c889a2e3246a87d07d3a416e9297e14a888205070a7314508d51a23748990e10733c4451326c31455a1a1a282852852a0a2cc46871105444688a11324ec8f9131aa4947490d192314cb11919e4c4588d51726148b94d0e9344828a51ae618e708e96e3245e8bf18a4446e9c618a30c528d51051aa5c859a1a33cdb)
(br 210
(k 7 29 0x2e49193525250c8f92b2264c4539170b93a4464cf087234688a11aa1266e8c91132fc88859888a264d86e8b34342ad0513112b2944d88b8cf414978c51ae6587491918a344649051ae12a2f45c97e618658bf20a44c8e8c917a3146e9c639c48c618b914a354af91926a33cdb)
(br 213
(k 8 23 0x14a2845b8c521627c6a865a0a2c45e862a463a42dcd11132fc16e498b30ca29c5e9132862325f8e921a4c46d89b2e444c8e9c623a42c4c9051962b4d711114a648469112463545f8e317a246978a68d525e558889923a4c30e937473821c91a2641c4d89294233c44d370b93a44953d0b9156828749054a42c46aa1a0b32e4294cf1ae3445f91312a3151911318a295350679ae1ae498e942c26c989b618a6489e8528ba3145351d11a3545e8629323241ec978d529a558e930c42c749ba39d5d0589c6192888d12563a46e874956222928558e9252445170cb43417e888e9156898e70cb19e6d85b8e913623c5f8c91ce32e6d94321a6286e8e316e3a4738db4d433c508b91861c46d8e924a8c823cb319e30c6e8e742d2d)
(k 8 20 0x11920e26c71996474598e91a219e4948e8e91c6898718ad27a9890d04988f22e27cb71924350b10515626c6590d17e4c4719ae39c5048b9192226d88e868a22354718b714d2fc858c91d239cc30931d26e89289b2be47457d131563a46e8d71ce1d2598509b643430c7490d13639c6d98a38c30c53d112262ccb39851051c635d072561ce86889a4a19262a8615a4ac918b71aa3a5350cf22245c688b91b6495190d50b341c8c91724a4346e8e742d2d))))))))
(br 162
(br 141
(k 8 25 0x4156d16e42ca18dd27a3a46285fa1a20abc861a6220a444d10c31a28c8b089b21632c6ba4a2a6a08679b62324dc4c9131ba505350a517235c8c92528639c4da5620a1c6ca90d2f246439d431d21d29e8bea521ce95874a3a4c430c6792f31e0ec958e91ba59d4f0cf1866d84c97d17a3a48ea822322ac509412564346da4adb8618e716e48c678d11ba8bac673c4148e8bf111234658e71c61bc8b89e91130cbc8d196b2f241471a6a2bea0891a4a36c4c461882972474528dd2dc4346d8b71662b47493523e39c41d1d1a262833cc329e314918d121a494a0a3220e35c2b4cf1864bc869111d237473a16cc88287194a44cbc8829723a4868b58e947416e858e323e4352512322668852a2e39c234db055972162828bd17e6b83e8b718a2348b8e715642c8c8bd1d2618738e937581)
(br 171
(k 8 21 0x21c38ca51ba43426cbf24a3442fc888e32321bc9b88716642d130b336c2cc5f91926236cb912f20e32c9d8e335c44c888bf13e5346a8e316e3a4c30db14a2dc8593b19e2568e8c91ba2fc2fc4da4621c294e30cb2760fc378a510e4748c90b1c689842d2520e38c659ae1a232c8c89f1aa38c5b8e930dcf0cf1d24745990d17e136888988cb494414db18b2ce9d8658a513646485a2625e41c928cb35c444898d738c35c7191721c4648887b1aa38c5b8e930dc31ce25642c8692523a2165b8bf27654c35d23125196899310b93a43a4528d14444945b90e0e22dc4f8829964ec6b8991aa3a4c3105226718e70c51962ccdb6644c4444d519e4d46285c96e222598872164747490d1c6196166858c517a4c45f8e335c44cc908d11332c718bd29a4ec8591d25e35c7498620a6d8e70e937581)
(br 231
(br 192
(k 6 20 0x8891918a2f444cbf1724ac648d50b32dc2e4e914a3743250d10b4144644d8992762ac97883a0a324868d732c7383451113d1948e8bd29a2e4558d51d26189291d20e4146e9c62564ec9792526239cdb)
(k 8 23 0x26c658c315a4d4a68d520e3a49291d1ce35c2265f8cb50c6d8af97219221ab69662621668391d22e3a46e9352dc24a8e90d1b62b4738e931419432d0528230c9592528636c74a321625c48894129e3a4868dd1ce8585f8cf1131ce588e329a2cc8e8469921665e84d98617a928e914335417a30d2f1aa3a5350b111a68826cdb1ce474749172e430c5991d17245c528dd2dc38c6d8e71664d48e8ad1d26288987522e27c2e4b71b630c62c4527a48c438b09421c4928e946435c8c8b718a30c9790521a374748e742d9908897e2162fcb3192374a08e90ad14a235190d618a3a4ab0cf1568b859a1a156828295110c944c8690725e45c9d8d732c4448c8991aa5345b8e930c49426d072260ec6a8cb256504829c639c2848c87720a2ac678e736d7b))
(br 189
(k 6 18 0x44c9286ba1648c559171ba22e86892a5619e294928b918a345191aa16674855a0a2262228c8e924a2cc8690725e35ccb1112324bc6a94d16e3a4c311124616e8391317e414e30b919e4ec2b4a51866d8e7)
(k 8 23 0x41430d231c63747490d0e744c6d88b93120e2ac868db31459c92a6e1ba45c89a521b632c678d514a26c97a561ba45c6d90513e26c73a862223a4558e31b6475351131d22b46d92927a435190ab1868584d8ab23a14e438b92461665f8e921a2267185e83791e294568cb35c41432cd51c63e89d9b63242fc8f88d1922ac8c8e930c434718a737473aba0d133c6b8d514a414928e91c611a374bd1b64744144d97239c264889922be414c311715a35474a6a22230c5c91714a374b711d21a344508e71b64d4568e93143448687d28221c5c91d20e2848b90518a36c619251d28c8a68c792f4948291121a3a46e8e742d9905fa22166858d519629c5e8a518623438cab11147c958e921a36c4948691d45c30c3151316e21cc912b1b64d4858b71c6828e70b919621c6b92b14a1f4618db2863a5190e937581)))))
(br 192
(k 8 30 0x17235c4991d09b1945585599e1ae4c83a8b721c4484f91a254528d50fa13662867a6e1ae5e91f0b90b726ca70ab4ac6488897e14e2e46b86b18a2b4858889368988c8d10ab474629250d12dc46cbf10f4ac648a51723a4869660ab444898a51114647485ca0a2326b8c521a324cb1ce23a26c829131ba7186589518a13e468bf2da534464ab26e42c8282d11d222328224651c42dcb90fa354414e30e32f4354e930c29c5c90d15a2ac3789f1ce33cdb)
(br 177
(br 174
(k 8 23 0x354888a520a4641f50b07d3a43a51d11f20a4dc8598639c44492941226718918cf36c44c9291128248c61889a32246285310dd45c44d0d0c31568588c8d71c6528858cf11f30c5283e9c635486a3a1866d8838d524a4c46d8ad2863a46e97239db714313630c7492307d494529050d11369d84d8c3474438e70c336c2fc898e71865c83a86511a2b4528dd1d245cb714335c35c599432464ac6d91346432c539171d22544d8d115a284738db3142ac61a16cc84d8b91194948e8a50871bca189f0fa29c6b883a161d26791717e19633d2b12548c7385985f18a39cdb0cb216314739a220a4bc54d11156354718e930c2cc4388313642c918e7262464888e344d93)
(br 210
(k 8 22 0x21630cbc8d11ae4947391917e20e9188c96653c68d4313732c494a1a2e18626c598e322e8f855a1a17e38c65a561922fc658a723245c738d71c6898978cf36c2e45993b2622946b8ab1d233c8886793616e828828a50cf26ca092b25e4ec6b99619627c8b8bf216618e714124a2fc899c61962e44d85999e6d8562e225e4f51d222554445291ba1495e50d11346443473a622222ac828dd17e434b38db53ca68b68bd14f4f4a693126a475410db21648c8c8bd22647c5fa4a10e294918dd45d1b)
(k 8 27 0x20e2227194f1a250447c5fa464945983b08e1dc4d83b9962824a492ace4342fc65a3222230c689792ca5256d11f45c47c6b89313632c559174ec20e9d8b114a2ac678dd16639c5f92318c2347189b1a246465a5625e38d430cf10e434db0cb0cf26ca18e722e46471a2628635c8691318637473a1619635c2cc9b17e29c8b88e8e92e46a8598b132426d251252f426cc31111c639c618db1d29a88693d312494d10509c63a4659172dc156718e921a344568a11ce36cc510523a5b4958db2264351906795630d0b0ac564a487395a1ae869612aa34423486a325f45ad291112f46e830d191a29e888a9a29a16e8e9111c64d48ca82262374aa9192c25b49e90d1b6a788e93b226216b09311b6345250c31b64449d9291d22dc918dd45d1b)))
(br 237
(br 204
(k 8 32 0x11d11d4c42651317247c5e9172762346492b1aa3a46e859a1a19e8288c8b920a4ec44cd721a324cb0c916e2fc8fa4639c2644ed1116e3547482ba62618b09411664c4888ab38c30c3b8e713e33c8c9b62221728c8859563746494d25e45c2ac85a461569d897a563542e4e90dd1668685ba0a14a19e4d8b920a41c978d732c7382043294e42c3788713627c558d50ab3a4c308313627c558b3222718598cf1723148c9b6158688bf1121043e8950d62ac9d91d0de354438a51322f4498b924a29c648c509f09b2e4b70cf18c2645b91d25e3a4868d72cc2e46b8c9226494cb0bf1968b8e70bf16e7188c9b623a4147490b12d2228c93d10b2f409c6a91a2326d91730d1b)
(br 210
(br 141
(k 7 19 0x2dc558bf0a72cc678e71ae38c6d838894ac2464ca8b12621f4748aa9192623a48fa2223e5e93d29a1023548d30c4648889514232c5684129a3a48390d18a688558d512b414568cb1d2226888bf21a36d4f0c516e32c5c51d1c62fc8893523235442ce950463c5b88c91e38c6d91f17e39d2512314a33c948e91ba32d17)
(k 8 28 0x8e84c9662ac6285c9d23545e88d19247c8b8a525637441cbf11124a35474a2615686883a0a1a2464748ab20a35cc31ce226464ad8a122e2e4838c921a4149d8829ae314cb071222494558b326a30c2e8991aa718598b919633cdb10719e35ca68dd14a47c9892f24644c568bf22219e464559361569d889a563541543e9d21ba2cd0d10721a3745392b19e8289d85fa264c48690725e35ccb11322e2345590b1924146b98639c4ec899111ae49426d0738c2b4528e711f26c4f8cf36c2b0c520e48caf86f1a233c9892f11d4448b8a517a3248f8dd256222898d505f0fa7485f8d51568686ba0a23245c8990732c2ac5f9172165649d8c920a35cc31ce11a414739b620a4449291338d57))
(br 141
(k 1 0 0x0)
(br 189
(br 174
(k 8 22 0x2842fcc30cf21c41cd712a1864f8ad10b2ac5285f8689868c83588e39c718db0d732c21c528299862ac38d1d1b64688c8c32e40be6587b15642c6196e16630c438bd11a1a43e8479721564486b95a254c5089a2236c618cb1ce41432ce30c51665b8918b91ae44caf91917e8393627619e4d90b1172ac2ad1925635433ce90ab166869051111aa3a4869051ae324cb1111d25dc9194d262414c31111964ec558d738c738658c319e6d85622617a6b8d11723146a8c90d72fc9d89b16e16e45c898c920e6584d919216918749310ae5646a91330c1ac559c639c2cc618e736d57)
(k 7 21 0x2262268890b2822ac8c8e909b1668690511322e4ec9892f1ae658e70e92222fc5590b16e15c5c8d520a6189289da0e414e30b919e30c8c9b616e2ac44cbf1ae19e8c92b1aa3a444d0d20a21a16e5c8d51364c4978d732c3a42e51926242c6b90530c4449290720a718e70b919e30c719b6158598e923e4ac5c93129e4948b8d10f629c4d8bf09b1ae8988691320e4c4cb0b936c738929c62164447492322659c5f85716e2e46a8e330d57))
(k 8 20 0x20a13530cbf1962945591d0cb38c30cc91ce35c22e5f8cb50c6d88996d2e4444b30a51962ce618e924a36d190ad11933c689531ba3a4868e742c2945c9172765346e8c910e48c3d89d95620e8596e11a11a4d8a08ab464418c91ba2cc738bf11216e2ac5c94214e3e8ad0e32f42e49531444c7489b1ba31486925232232509410c3196366b69ae0b74647187b1ba528168692b230c3e9a225223c868dd1c631450a6226241c888c9186534748d521a8e8619b619641c568e92862fc868b31b61866a97239c2b)))))
(br 210
(k 7 23 0x99314828cf1a24c49484d9ba2b41ed1919245c2b51317e156345111aa0bd2e4e91051aa868828ab1114647492521a3543e8c932c7385b8d717a3743e8bf1667185c865a764147388d36c32c388c50ba26a4c8af8bf4f45e87d11a42c2e4b711d5344f8d50ab3a4c3)
(br 189
(k 8 26 0x598bf23a414a090b1052ac2fc628b94647486a90b434738628cf36c504928d538c1ae33ccb0f627c6a8b71d26185290b17235c618bf1ba3a426c710c6196a18888a14642fc5b8874d4254d105d1f42645891a07732c598a71d2568e70b919e6d8448dd1c66486e8e911a2645697a11e39c4d8a11b6374749192622244a98adb833d1323a42c5591920a136464828b325e35ccb1d21ae3550d1ce25214a408ab1723544f8b720a618d094138c39c4f91119e6db9e19e2cc9d91d16e29c8291f1ba15a32cd717e50432d252620ab30ce90d71aa868e714124a354e30e31726db262b232c3550d25233c8e941262464748748bf444738658b936c494e31372264446a8e91c62dcc311120a4ac6792328242c5b8e910b16e928259b639c35ce3137226444718d51d22dcc370c216599131963a435c6aa1a216928a99b639c35ce311322221c4f857156534718d516e3a4c364d57)
(k 7 22 0x658e92dc26cb10b730c57c73a261366885b9722c2444ab0e74942dd170e92f42dcb30e74342e4db10d32430c8b8e71b6204648bd31414a888e31b64bc6b8e70d74154309b1ce30c718b31b62ac5b8d51d29a8898cb1862e46d8c52628c88c8991594146887b2262b46a94d0d14444454324a4346e8e742d93))))))))))),
(br 39
(br 115
(k 1 0 0x0)
(br 69
(br 109
(k 6 20 0x8913617426d0715a4446a87b0e25649a83d8ab29e38c888932bc2e45597a13e8785ca6223441ca988310e1ecc50af48c32c5c8af11a618cf)
(br 113
(k 7 18 0x32c4d85a9861c4588b317a3742f4c90bd1ba254988c923441cd708f15a17a838cb3144d488888a6230c92888a6e47ca691d1252468d86198a14f445431ae32cbf09f17a2c45a89314a28426a899aa2263152525e41430d4313623c2946a8c32ac315070b146c63)
(br 101
(br 130
(k 7 28 0x6751d27a204a52c2444284cf1a22551929a05d4653521a2324749d0fa11d2845984e96a2547111d26446420d1753c4749305149d1ae2bcb6a3228a50d0d1295445451d30c126978d708d88f13a979665389aab20c350cd509d0c61c4449071422046a89311e21cb905099e4d88691f14235c5c8a51369d843c1664e972354651024ec2cd1d14e2d42e48891929430d4d13606e4785295e16a474528f605ca66db90f0f6378c911d33cb7)
(br 100
(k 7 26 0x44486886a7a5ac30d5f0be4b4ac9412a24ec9a83884ea224b4a8a2621e478810330b74751b1192249b84991915d2be1e43e8c52a223d31197564a083ea9e5244753526e4b4a6a5e2269584c43e9512364445a96e21a30a9891d17e2bd191020fa4e89d8be4d5290c09112cc879331315543c9350c620c4492b56c1268c8c329426286898a266a82e90d25a5348895b45c464464b52a22dc8d8810a12bc9b87d2b24eccf)
(br 106
(k 6 17 0x15e92a224ec5291d15a11221c44ca114a9a8a8a560cf2fd1b1435344d8e91314344ec979452625645294112644d0709d13646ca18510de30c5789117245c3c8a52dc2dc5691d17229449461a6a44d0f)
(k 8 30 0x9291d0ae41cb708f14a4c5112d44449d1ae26c4889508b96e5c8530b544c568838e91a226c3888f09a3143d89515a3c85b9262222f85b8a52cc2dc578d725647c8d85f22e464898ca11d2dc99052a1e4188388395e8681649d13246c4d85f1722cc4645c8f2232748d10b544c2d46513135c474889550864b42883b932244688651362e459a1a2328f86b8b320c23a166888512d44086f21c1f44c83e8d112a1741694a5798614a4489785aa1e9b8144910ba2049a92908653c2224e9862bc688ad112254bf1420634449289511d1294dc6195310228641cb798529263ca9a8a8c92b0b71454651711d10eac84aa7616e4c85249d1c4464529422328d81c4c323a14a4744c95926a9488e8fa0ec4084e9224ec2ccb707112a3788c8ca46c474a126e8789a85ad0f25a50c154a5464d7043cc32949b02e8750d24e91b1222224a8b72fccf))))
(br 97
(br 116
(k 5 17 0x1351134c425e4a43d9352ac968710be2545c8b52cca689f27a216678b7)
(br 106
(k 5 23 0x11a0444511264345ca265fa865b4a894d1062544c90b10e2dca789b13e33c978a5)
(br 92
(k 4 7 0x87a3211d4bcb0a0a43462917)
(k 8 29 0xc504d02d0ca628ab4444086f1ae18a4e85599e226498889a2111344b10d613a4186293e046d0b1261ac2a8c50d102124c87194314570651a29a96621aa680ca5a8d129a858631441663b94d23a18c4a89205a3d8810772ac1c48d02f9664e85a87111a2044e97a1665888892f1a2324af13d27c2cc9a86890f2761ec9786927a46c8b8ab2748e99e4c821a8d9251061665a93233c4e93126c07b16694848c5f2742542d0c569c4cc6511954c17a27c4aa325648e91746c9d8ab4449e82444649d0651564a817c9d1263148d8ab4c44645a89115646c5107b4951144c13a4ecbf95928a4a44954326a8893d156a684e9310421bc2a89b09a524a085921e494168930ea234a991d156254cf1250468e224d4529253cac93127a44c489a235c222469a3232474598ab434bf0d103ea366b90b2940869187b1a226407123a0fc9291129a8693a3443c8c50871a20b4628c92461249912515c58966294b7))))
(br 107
(k 7 27 0x26e829452b25350b25633c2865844794f0992bc3e8a142c238b918a46495a4a29c4d93b17e4c48f85985589293226a5088114a679730993442988f27660c6e86f11a2fc628464cf23e3144793117ea98b914e14e4c48346c2f421d2544c1252d4a99591422950b11f4142645288f0f68e8858a613a9d8b918a2fc26d2b226838948a1a364943884c99e0cc6e87b10b54c9891f17e4f8414ab25e868ad)
(br 103
(k 7 25 0x11b274b71625989f14924c4449507d5642f8870b328442c7b14a126294409a207117a5995e1252a2839111264d45b8c921e46c468812524c8929aa4ec10612ca513e16c968bd0de2bc4693b3a413a598b51922945792d1aa2044a8a111a50c9a8d125246c8ca5608ea9246c2bd3725217cad96618c4188ca22254498d54148b84190b374244ab)
(br 95
(k 8 37 0x26d5f12a5987d2d64dc8f90728e54c2989f04612c318830491ba2740d9490a22343a83707e204508951061bc3185d13e24c374ab19208c8f84b48c2f859a860bd0f627c6ea3a3888da762224944e93b1021bc3194311a26c8387d08124d130c916641c5595e1ba2c4598c90e21f4a19071360588ab4cca79665b89f23c2444d863286494838b14ac232114a690713a1948f92b0e2314869222dcad055a262dc8d8710fa8b848c2ae319360f622447a6a8989a87120e43c86a865445b94f25645c288234928a12c218d132acd50dd1312acb9)
(br 106
(k 4 8 0x20e48c4792b1264cc5587b)
(k 8 39 0x474529132a24d423d112623444885598a1610fa8c90f27a1744088f13220e096a9e47448b1229e2f56111e5345885d1d2598991e40692e43285909a1744e8992cca69560bba9e599511624b487a5614e1e49b15a14f3a51703c9d28881668397226c528828caac82ad0b01c4a89432e5192223a44d97a4ac5889d22e2b5250929668681f48688125a8e90b10f26c959172226283c8513443147b0c51563a46890548c20e5c8b14c426c5296a20e3a42953123404c54f11e524a68994748292f2162c4b30d6869920e923c5e8ad2a648c499051a21a24d9ba5b84d8345073a46e8ab4ec1dc294b517c8f82e411d1d13a4349290525626c91a0e18c3d91b1bc2f48290d2a64bc8b85316a4cc4985c92922e4149290d4ec4ed0b0a7144378c90f62166e93e13208f41c8c8ad2dc438931a256c5389f2564142dca51624c49d89b23e44c5c86f12548c48d1d22e4dc6e8ab142324af)))))))))
(br 87
(br 109
(k 6 22 0x51414a274cb4144d8a2919304a692525e4443787112614233ca694125a4685697a182284b92621964649b88d172558998cb4ec2ace313148c4b4c3)
(br 113
(k 7 21 0x9888f18262888a6a2b4a685a8ad3544d5290ab4bc4c52d12d11147ca09292565249e93116aa8892860a464cc8f94d26e5449d9852924ac9e92f4740de8993702b2ac9988326c2264a88f14a2b43e92b0e247c5f9962da23e96863a462cc4a93d18227a8e85a98a13e92887196838838469aa2c44f94125a4bca10ad0e211a3e8a11565b85b9ba24632c48cd511d2dca68b09124d505)
(br 101
(br 130
(k 7 30 0xc116e4b4a092925e50c959372b2194aa94913a16e68895172284254ab0888e25985999222447ca516d33c30430cb314a2ac9b8b753c26c5453316e5ac52a0e2764f46788f9124355314335c345350d10b533c5386f11263c558871924dc1ecc105614c5157332628aa9899b0a53c585490a531c838a9a5e28a5c8679ae1921ae679452cc2945249530d19)
(br 136
(k 8 34 0x62a2e14c2b6628632aa13a8989b0de186608448cf26418650447959132cb91d2763a4a505b4bc30d0d0aca2ea695612f2ad3111734457c86a8621a6a87d15a1190aa2868b8870fa5549799e304a68a2a1a564274c509d53c4651d0712245555314d112254ab09d08917d3109513256838a760fa0fa438d10de534b70d12325289d9133a4538ad8712aa434a194d2620ac6088316644c8f047a626a89b2d418a53c6094314a5a8d115a4ec4489b2be8f84e8d51362665b86341c3542664c4cf2d45991928654c62a6e26a50c8b97e10d26297844a6623e8b9292762fc4cc9d92d2d61dca78b31062250719e4dca891308f4d454c8f9371334bc9888ba268c899862a264bc9d9312ac224a5107264c9)
(br 77
(k 4 12 0x8985590d1ec5b907354408bf2e650c8f941)
(br 131
(k 5 25 0x990de5b8332ee4f49d897a3e504b59372326bc528cf15307d33c6308653d1d0a8a3a598bf25a44c99925)
(k 8 27 0x64a3a0d2494ae9671322b48e87d33c988559611322b44a87d2944784b5353a43a4c51252fc54c679422a23a4aba762522943a88f186a18474474cf15a8c9430c92240de8ca5a28630cc986d18e4748992d09d4a4a88ad4d44c8464a1a8a4a44389915a2e46194f2dc9d9590b91294641a261a6a4744782a8de224968b74942b49a87153416e8e84792f324a18c313225e4a8890fa2b4a6959276528559291820ee8c8833a428a4747b0e229c4a8751222841ece9182224649133145ac929292865fa2e0ad3024c496a6a544528b7125534474e915f2fc44cc93541af5acab2a62c2679512869b81928c9432fa2a6b5862a9a16a9291345c59983132192979312762a26aa3e22e0813543e86912a564b514220c9695b0b730c5f82da9892929217d1d25a51430d5b2be4dc8f91727620cc913146412a8c86495660862a261854743e96616e4c86a93150d0d)))))
(br 97
(k 8 30 0x5521a42c5732450c652442483d91a17e5e83d9022c44384190d2264642994f262194c50c14bc3049f02cc7118a888b10ca4a8a509891a49417c608ca4bc8b93b29c24460a0a22616c3a92512a63830463a324d4528a703890b2c2ae93b22e1b4be96d0c62486520a2cc9791f10543447cb125a2fc629a20652cc4887d27627c3d8c927a1664a8a71254d44088d18548c9904a86291a8989911729c598570652d4e904c4c5051344ac81d0821a22996d26a1651129e4ec238652162fc48c989530a653c9d8628bf65c858c719e11350c9e96d18a57ca687d2d651c9a90b29e1d4b321a17ca48e21112cd2f0bf29e2642fcb321a5349493b22e4bcc29492e64f51d12a05f2fc5994e222468629922168293a17e3a4ab0bf23e48c10d112da4bc8e85faa2192869052166a8b7)
(br 89
(k 8 36 0x42c5088314e16a4449910e24a20c3186b12a20e4381b4992844d883a0a24c41424a24c99a22584a893109a154318592d45089b1ec18e26507324cf088a0e4f84c94a0c942c8f0222464228332a65349b92b24624c4f93a2328396a544ac92d17a6785714212632855136294478c723e5683a85a97a11e4c98203d83884ea322884707d42c639590d64b4348870ad24d1114a2844c90533c4789b29e6885e87b22227c2285314e4f48392d0ee4ac9892923a33c639d23141ec6493725610732424c4d8c512a4dc4ea223e8d12fc5c84390717e4bc5391329a54c4f8b518a4ad0d)
(br 85
(k 7 25 0x14292895232224354bd29a22662857cd52328692f060a2e5b8355132be224529832664bc5ba9e08f2dc4197241426c5f9ba22e444b51132641aa37513262254828a8a1a4cc2556b08e1bcb394129e2e45a92f1322dd3b0c742c2265f88f4dc2164791335c4bc899530c624c418d52224648b99e11318a524a093d25a5dca698e1a4ad9332522544f8b925e4c45290b0f623ce9)
(k 8 37 0x41c7d4648894111e11427d171324942986311929ce91a21d2858d518a2325b91f0d54dc464d717226641c8886327a204a993125e45c95820c931ae4ac929a211e749371aa4748f8c514e2e4b506790629a68a0a18e2dc5389b172358304b10b52dc468a715a314449312568684946099e2dc6391f262314958d515a50820ce9374234c90d511a017849b1e4d83da6a53c538513546386aad641ca8a7628e5e84c46392618c6f0ee2529583ea2e14f3042a90d18a1c441925224a18dd2b65f82d49b09323a33c1111824c4bf2764a42986f0ee59c4953526c9589505255f1eca11312342d8cf354358870c1344858d744c35cb106b8ad17a9291111a354990cf27c2351707b3145286ba0a4bc6486296e37523)))))))
(br 90
(br 109
(k 1 0 0x0)
(br 42
(br 113
(k 4 8 0x23a1ba254ab0bd41c8f83b9862cc30d05)
(br 97
(k 7 30 0x33c812543e8830ba12a3895908a1446491d1aa659230711aa5f84d8cf2ac3a88c88c9724f865a6a1828584f89b0c1254b31111362ac598512b21d48e90b13e6289286092a1448c8ab35c2548292f126588868651021363d8c126a50c42c9f07b324515232c21061ac3da2e12a82865c2399612c3589326a42d1107b2225588e8930f64b4b091725e32c8899e19e6a9321623044c8591564686084993242c9196e232528e9)
(k 8 28 0x10703899e328a511e1ae4bcab0ab2c426e679421565689310229c628dd22e10b494b70cf3242dd111aa16e6883e9d21aa1ba24d0b43431435d0b2e42f42843e8bd11a4348c82f26e15ca69362e43592b22e27c588b70b333cbf09f9334448f81c44d93d2da6a8a4a0a4dc9a9294748786a9052ac26c6308f90711e4ac9490f3543b906112648b3026d354ec648a12a62544c88f135136b589ea5289889a2e1134d45b8ab12a678e908711d324408ad4644dc4da8608ea325588f13250c4d8889aa11e6892916e17474874a9a5288c89b1562fcb904984e4cc36815a6aa2223a829361445c8c111d17c54c6309944c4944d8b92263e8888ab45c8c8b30b7324a1a1a08e94e254c91312dcc50cf232474838710fa4346289b35ccb)))
(br 60
(br 162
(br 96
(k 6 12 0x324344cf23a3148588596e3a49289291121a4644f8b71622ccbf0b30a527c658cf35c0ee4d82e8cb21c35c9f1322541f48d26a3a45b9860b723ce3)
(br 171
(k 6 18 0x1ae598ab11933c5b8b91363548286791916e324898d532c748898599d233d11047447d252fc9a887444858a50bf2dc9788c9963545c85ca0a222678e930c414e3)
(k 8 34 0xbf1ba314538ad0e226c0ba598bd35c5589909b2dc2944f5172264a49290d18a658689d209b2fc44ccb19e2765284f9d223485a2226a2229284945d4643d8929aa264464b718a166858b109935c5c888a0a3a4c3098a26474619c609b1665f85699e2ac4c86e9312dc4d48c8b7117434928d518a658a09d21aa1c44d88716e16e9d88d0874d474859a1688888865a264d48e8306a18930fa54d1123a0fc2b8ab10e5ac8b9a90ea0e292a3214c464b7125264a692f12535462859a162c444cd717213e7490530c4946a8c916671b9e1052cc4c91115a354478a71562dc7486b97226c11a6a97e1412222843e94a19e8988cb0a2269888c9ae2b46292521a6584451323a1968c8b70b25342c25f8a529a5051711731497889a162c4264d71194145c8d51d26184953138c49)))
(br 192
(k 8 25 0x294d711e4ac899363142e91725e24c648bd13223a4646099e216558ad024d1d21a54c678b922e5f88d132504828a510e27c568ab35435ca70dd2dc0a535d1926a45c5c93b13b26c6a92516e4c4628c932c2dce90cb0cf2b253cb3156125354659361965b8a71a242c47ca51d28883884087b2da8c91f1622944f88d1822644ecb71192ac43c898b11324d887a5e2323051d12523262889a1623a25285860a326b8929aa12945cb91190b732d051d26183e88d23a2945992f28627c5b84da0e414e3)
(br 27
(br 171
(k 8 22 0x6593b0d742c898d11ba33c598a6a521ba5885b8ab16691865a623a41f4748cf4442dc0e25fa2232c6a8a51722c46b9051d26189894316644c2a65c8d7226658478bf20c3446a8b748c4a4e90aa94a888464cb09b444858d517241474986d285593116644c2e46b9131aa494cb13b17e4185b8629562cd231d222626c52a22046a2224cb693b1025f88c996264264d72b2354528b920a3a4c36344d45b9c62164ec59929262204898989561ba5888fa8216e2ac59a463a444c4d8a544449446489a222326590b20a2e46a8e930c2dce35742949d8d72520e2598811a22c4558aca8223a988598ab20a918e911d14a8889291319e4c4888e930c71a5a13635c8e867a16204898ab0dd2c42b285a821ae2ac59a463a43a467a22246222898929ae2e46590518a3a4c30b738d69)
(br 36
(br 150
(k 6 22 0x32c528bd26a3248e8ab21633c388b3252464408d10dd2c49883751d48c7488c8cf16e42c8e8e9444204889291722946a8e930c2dce3)
(br 174
(k 8 18 0x1662ac464cb1922326785596e2828e8679134c474826d1311a4d4858a51d288832ccf0a21965f89918a2945c8b71aa3a4c31531667188b92323a41c598558b31868288986316e7188c9d216e44d0d11306326a989252be4ec5b91d4442228990726e4145890d23433c618b718a374748d542dab0bf1112cc659051722b4688dd09b35c444e90b143447430c83a620d45c90d4644ec6191d1ba5b8618d12263a4528dd42c3244c8a11a24d4c508f1072dc9a9c6c684dd192c22b49494d24a1866a8618899961aa438a51a28888e8d72525650508f13e748478c516e718598b743587)
(k 7 19 0xd52822e45f9131a22326785596e2822c51d11d4c47489d91d2462ac858d124a3a452a22262564468d72525344091d132314528b91aa2c45b8e930c1622049d1927185f8839662ac4d48c92921a354629960d5475230d15342ac6aa4a1727485f8cb16e4d49d855a4642c688a51d28882fc710f62544c8929190e2658d71723145b8e930c23c628b738d8d)))
(br 231
(br 150
(k 7 18 0x2e45985699e32c5b8d11ba2866b8a1a524ac19e8992b17242c92a3220e32c88a0a3a42cc85913192868658508fa2e46b90526a4c42cd1d2762342cd0b0dd14a5b8748bf19e2cd231312224a45c8d520a2c474986cc85f8cb23a35c558b914a1ae9d89f11326c8586e8a52dc3a46ba46131444749051ae61b0e20e2c292885a825c4588d11664c42cd231134a44746193b4142626590b186888e90b316e35d0d5bc2dce3)
(br 180
(k 7 32 0xb320a2c4538c920e23c8e8658e24344f8ab11a3149d89b0ab42c26cb70ab166918e90c911333c5b8a51d28886587511a2f4ac97d27657cb685929a354b08512e22c42b8812822dc8f8494cb45c8592f1ae4f45c9051d2314c30c30fa294e3)
(br 174
(k 8 20 0x26c598c512532c5b8ab17242c748dd11d29442c6899e1966b88894f08320e9891d16e26c5ca3229e474ac93b186828318b71964dce311111942c898c94342844a51323a35c9889f1362ac4090b0e93441ba4996e1ba5886a8b748c32c33d132163a511089a3247c97888a3a45c628d72162e46a8e920a6188295316671b4a14a2dc678bf1664a42cd1d10d2c444c59a4619e988e904da262349793521629474a22226129444bf16e2ac8b8c525e35c85905172354748b130c414a98b338d9911316632c4447494a2166b8aca4a26c35d0509b1568e8629192e444432d131aa3a46b98620a3146194338d87)
(k 7 18 0x32c20cd712542c409131a22c4374b70ab2262cd230ab4c474844cb320e56c9893519e2951111d2320832fd111022dc5c8d520a3a45898616644c828c938c4348c8e925250442ca50d54749889b1312ac408374932dc374b10d11aa2dc74a4619619e8990b1d2888658bf11a2dc4c92f1563146b90b172354828e930c4146e91d38da5))))
(br 180
(k 6 15 0x20e21c5f88b8bf30c4d883a0a1729789311e3547490d1190d210e618b920e35c4d8c532c2ac9891d1865b8a08b1142294e3)
(k 8 25 0x2ad131ba35c284c52161963886a9721965f89b1621664a48e9051726185f8c3204414e3113172688a692f24a284588cb1a223a294ac855a2641c9d88714e2b468a222264d86b91d2b24ec61a0a22674832d071664c4648b91ba868478c516e7186b8a515621c4d8b70d74ec5c8598cb2fc2dd0b099252354528b920a3a4c310538d2d6ac19ea08a517214d104c31ae37489892a624a4568829421c4588829a220ab085f9291622b483a861962c4a493143435c2051d2264c4688ad46444c828a51864dce31d20e22624a8870fa234538b71562b4868d12163a51166433c33cd711e0fa5f93510e26c1aa2e4bf0d72647498609933c6b8b9136354838a1107294688c918a6585286598a41c5692b1d23446e96e20e3145993538d8d12f11333c388d713e2ac468c527626c8584d96e1363545ba461a274865867a2642c4a8e94444646b84f97e1ae4c8d52162dc828e930c5845692538da5)))))
(br 150
(br 171
(k 8 20 0x899190cf45c6e90724632c35d0510738c415291d217e35d0d0b9226688618e91562951114327623a6b92b226344589312462266194115a15630d111133a45dcb69311724652510738dc31131ae464658c90ab41456889a222dc2ad3b1192264c488986196958899d21ae2e46ea1a20e71b560cb564354712522c46890524a5049888e93124a918e909b14a888928b7222354588e930c41ce363420a6592f2522cc858cf0cf20a918e90a5444444748b120a35cc30b738d87)
(br 36
(k 6 16 0xcb10b2e48e9190cb204289251412ac6886e9624c41ba8ea463a41928989899e2dc9d91d1d28885584ca22204529051723547498623a414e3)
(br 231
(k 8 24 0x44c30d591424ec8e8c51ae41c6e850a92144444b11a25044749ba621aa5c8659292b244461a0a3a4374898d7434414e31132164c48c97117d50432d291a258425426d1326a5648589d98649430c871a2888838cb222828e90b717e44c64a1a09b41ce36ac4142f4bf16e33c8e88e9663442acb10cf4c47488689b196295110929314445b8b91aa414588e930c414e366432c44ccf20e2e46b9052764c42ad1d2161ba294b711f19e2cd231312223a4828d730c5b4e361c494465610a15642893b18622ea089596219e689292e24c4555230d723a4ecaca0a196474528c3444654e90b316e35d0d10538d6f)
(k 8 22 0x414929612264349485123a174a685b52521a588b0a32082568e910d14a41c8ea222525c4648b1222388ce99527a5546291930a5b471a6217235cd10cb1ae2626793511a26c3546597e1926293b216262474b709b0ab2cc5c8510f62946793130c414e311920a1aa8e9111775646e883a461865b865a9e18632d3109b19630cbf0b91ba35d3b11d196958e90b3226868829c6b7b6e1aa464b89612824a432d050dd29a8b85596209b41ce31d225632c8993143432c5f92520e3a4868ad14a8884d8b9345ab10d14135c5f91919e1c450529107474688b12623a432c7490b19e29511098a2247c6b8511d242c828b130c414e36642941c4839ae23c5f8b913620a3547498611330c6b9312766586191d1ba42cb710538d8d))))
(br 174
(k 7 28 0x13733c609252b2444568d114e314588c910223c558b722e4ec498d51ba3a44750d1720a112a498b318a29c588ad12327c5b97e14a21c4c44711935c5c89b18a2dc649961961c4558d512326cbb96d0c14745c888a86222ac8929324ec264d70d51822645591a42c6282b8d523a314a996e276828e930c44c9a84da0e414e3)
(br 198
(k 8 23 0x17e2cc2cd0b16e1361366b90d1aa314cb0ab1669184c8cb4942e4e910b0cb44c748cf14a888829112925f49290b23a2f4468991aa5346289896e2c4749861622628990538c2fc6b86ba0e26c4c43da5220e9d833cb34dc408a70d72ac5c8919aa1365688f2563a43750d0619361ae8c9352764c4868c918a658658932a629c958e91a2374b707d20e4145291d1867185621649450cb72261362866b93119244ccb062a3a4a49895913146482a463a442c4d8a54442528c86ba3a4ecac9131aa2e4828e930c44c619c6ab8868b31963249d88d10e2dc4ed0b0cb294474cf09b2462ccd710b232172898812a64d455917196414ac91116e3547498638cc1)
(br 210
(k 8 18 0xb31323545c8c51132fc4d88396e4ec2e46b9132b2494cb1312262ac5ba462827485649b14a4c51104e9432fa4f4bf11132c584c51ae42c5c8d51d2414c309da0e414e312510735c568bf1aa4ec4342ad1916e314cb0d10ad2cd230cb1664d8689d219621c9da2219e45ca689923a42c5b9051aa3a4c30cb13b41c829c61586b8475072cc5b88ba5644c4ec6b9132b2494cb13121644c688dd48c504e90e913688865919113444858d51d2414c31131ba71aae0b941442cb319e1668e89b024cd521a898b32fc32c599ae25247c4a87d0951942b8812223a46a98638cc1)
(k 8 22 0x8d2322fc6490d1a22dc414cf0e21262ad1d14124a9485596223a988e911323a33c9d9052ca4d452a2223a44c9296129a4bc50c89a2e22e6290b17235c828e91626186590720a7188c90b1194145b85ba762b2c8889a6a232b88a08b347432d0d11d1c45052916219e988e90cb23a33c52a221962326787116e54c32cc51563544f88c97235c859051d22c4c30cb20e414a18c338c2b0cf0694644645ca821568e88e8e24a4288d10dd2c4475311d2136136658e914a888889312aa4149d8d72162345e91d29a264628b91aa2c45b8e930c4d4828dd38c490cb20a136598b70b34749888e99e19648c48cb335c42c2b2928cf44cb0917196414888d51d22dcc30bf38cc1))))))))
(br 27
(br 113
(k 3 5 0x478379052dc5f8c3)
(br 97
(k 7 23 0x24a2cc3788715624c4d93b17e4c45c859a1a234264899551724350b06295928224d2512a4c4268f64148c81dd2316624c50c7b0de0f64384387b45c264cf0bf43c4350b276355110711365b86ba5e18a33c4185723e1aca18628ee12f2751921e17c378389ae1d42553106d2fc1d49316e1324d84c89d0b235c378bf1442e4a532c42ce9)
(k 8 32 0x48c628dd14253c888ad1aa4dc688e920e47c35d430889a235c6289b44c4aca70e918c1361bc9a88f354628772a6234348d70e25f85f9720b64188382b47b20a4ac35c8e8590be1dc95a324d44486b26e2f44f89310b2641c523095194cf0c613a688a50ad26c748bf11e2ac868839923145c96609321c538951aa1bc5f88291e19e3e86a93619e288319320b946467882936144ab07d14e648a98358e90ba1a49314a60c688510de2a613a4987b2b631852a865b88e8a505e1149b85b2221a4648b31561043586f14e2644a83e8951422cc4d90e2e42e4830e41ec4d89511e4142f8690ee33ca18831662e47105592f324c507135ccb)))
(br 12
(br 113
(k 4 14 0x4744694314a48c9a92b2524ec8f855a262fc61905)
(br 97
(k 8 38 0x1820d7246609930ca418cf2ae2743052506344c264ab25e1bc3b8888b321c4bc931192344444d8990b23d8d516e013e409310fa4b4a98bd0de8c8e22344da2210c3694927a0b42b8930ca5348f84e8cf354288b316235c8687709b1ec2c4591725f8304d71664c46491719e1b45f92a16e1dc859352464f45f94909f9329292f12335c21cb30ca1112dc4c93610e5581ec9d0b21d519172254c509d07d2dc388570ca10c4448e9592761ac3e99e1443787718221e598408da0ca464948750d64ec8786f2868f8b91192ac474d711f26c222988cf35433c4a893414204a504e8d721e6294916e354679052642644645986b2764e898a2226c4947d1194f46095709317e8e845c8716662a260c521c5b8bf0b22e42325b8871c41192747b1ac3b85b0de2b24fc9b08610e2881c47b5c4204ab1663044a860a920d23246aa62869961661b4e9)
(k 8 29 0x21692931286414568711a247c839191824ec9591722644415a474829292c256443d311a25992b1024ec319110444498f64e95910b2645f8bd10218c2d93544c6086b9561564699e10b304b89611423146891f1724c44992b2262b44c91126c41ca509d1ba24c5f96232409491d0da4acbf11e5b4648a521621c9344c559aa1aa45ca70a71ba5b82cd110fa1bce90929ae2c442cb71aa44c64a1a08333c1022247494a2844a88294e0d2988bf11e14a4749790f26264a320ab44cd50d51c423c45c9313250c868be22229c528572824343b88f1f4294648d50faa793b04cc839532741985b0de23c218ab1328e8a99192762649285d0d214498841156134568d10e222e3190e50cb70ab17e5c88e89996e10c2dc530d64c454c690ee20c5984395635cc514320e13f16e2ad1123e41c959430b253444529282284d520a2e44c8d709d2942dd1926ccb)))
(br 113
(k 5 13 0x919252ac5985351d0a218c5592b2525b93b20a47c5f8c3)
(br 97
(br 116
(k 1 1 0x10b)
(br 101
(k 8 22 0x6b88893127422e4a49f93a26ca4852a664bc50cd709d4c44450f09b4b44156d464368a288124c33c4994d2623543b9491662e4888d7136232828ab474444990b90fa464b695126a254a186b0de18a3b84097e2325983e96e0fa1028c92613a43c9b13119e6aa4a1aa0cf2549d1721f41ed4314a1ac3787716f0b93549b09b2fc21cd7035e8890e9f8812621d4c544c1a45b87d0ea544a18ab0b724c3b84e8e20e28286f086304226889361366a85108713a4eca186b0ea1443b89f902304990872cc2dc4d9310ee354bf08135d0d)
(k 8 32 0x464d711942c879171560b68889d13209942c4d84a89d0714444982d8ee1bd131022e435c9f22e9289d8b92924f4af8b58b309b4cc8b93b0c11362a2888b597238bb60b61f888a8a23442d2f232182264468950f6a1a1a13e6a8b70444691025249d0da44ca688c91a2da8685b89b1642263886d20c12cb11661dc274950498b716c7b17235c1c4226474a8a224c49a8d72761bc3586d09a14c3290626c5b94907117c1f4b30d7144144598ea0fa498988b31068687705d2542dc7b11f2c4204b9494bf11d05997e14c9787721a264438b72468888e840a4a53d171ae1ae8585f89544c16e4ea3216e3281b4898951061dc3e87b444b091d0b24d8b90992acc5)))
(br 101
(k 8 26 0x2ad1911911916e41c2894d18223243511474bc8a9aaa47c8293111d1c40ee8999e2cc558d721ca185389484393f54c478a70c656c9e92b29e4b42e96e0f61c5431432cc5683892a35c7d04fc7d2a618c3b93a264898d72323a4688ad1662244a82dc7b10e3886ba8634865c688c622e9594320a35c8f90706d133204219110d213a4985b95618c2ac890b3156898439928c85b9193a4a508e93a41c889430da53c8987710611316e43814c870ea10d3f13218c418c12ac59888a6262850d051aa5c85283692610c318d111e1121c452859172524b094329a5446044ed1128a435311515aca08a13544c84ccb727647c959434149b)
(k 8 34 0x1aa03da324e82b006114cf26a0bc9b8710c10c148c469072564d8871ae19e3589914a31464a260bd246294508dd21a182419111aa3449b09b4ec318304dd24c6791317285826cc50ee20c9b91317212533c204c52a620c829ae3a4ab0a7049831e888f61645089312a1749d1121dc1593510e1942389944ccf0ae414a78948ad2622844a86514e20c438d120a0da608a535c226678c62222f49a8c12fc1f444c494d72a611c9592f0c641c5299e12a5f86ba0a9b89791e0991821dcaf9812c247cac94514a23c8991120a5e89326c35cab21a0b664885972314b3)))))))))
(br 78
(br 109
(k 6 16 0x32c3b89f2623545088f26e48c10e9189922e5048289f31250c6198e20a5c85c97a1862e4c50bd2344c4528c70c62cc8d917132314ab)
(br 140
(br 162
(k 8 29 0x16e3a433d250a616e5388d11b2842fc9f0ab3142acc90b7434504b08a724621c6291116e8b82fc9b2f441d0509b42c2f42f4ab15a6b86787d07b122388959332dc1225ba9e19e4d8498b76840a2929560fa5081066797730a26c8f88f0ea2fc4f9221f45ba5235cb08888692a6114bd12329e47c9589b5049a85b94e03eaee27ca990d156888a11ae4d531107414b30e908f2cc6b85b996144649172941bc29ea08c71e45288d9424ac989131062b46b8bf19645c44972052a22599a21661174a52329218c6291d2662f4b986f0ea21caf94f20a2228685997217e8f863a262ac6b8cb10d18e35c7b0a7172528ab87b23621cb98650de5046b8ab11a414444cb0ea48c5e8a533c0cf14452a222e4469a22262c25c8a542cc3)
(br 137
(k 7 32 0x1ec8b87732ca786b0be20c838d124642c638a517a0c65385391724a1a4e90b31f42ac4193614e2f4870e91bc1666198a23a46cd70e91864683d8bd1d22986591728430c3497e2e448c3e81748e86f17a1ec68a2235cc314245c748cb1723883d8c51862fc8386f1061f4c911122e3248f054c911a4438d10a24d45c8a10e226cad)
(k 8 30 0x1831660a7324306888ab11a1e4a392f0f66186599e186378ad099b5a222948cf1f42226590e19695830d5d48c3145688f10e29cd11d2989170b72043a40f2325310c31d25391732ca504699e0d2658c941c2dd6516b41407d1061bc8b88920e8292515a2fc1f43a88310e4c492986a79721865e8678928890be314618439061ac3b85b98e658658e21964d93723e1564cc9297e17e5e86f17729e1966189b24a538868cf3224c52b05996e3e86191729427e659311052cc4497209316614cb713622e9591e1662ac888a517a7485bcbf23e5245092b48c1f4928a09962e4a786f41d1d08f0b715630c9794331410d17a474b71e4508892e48b86f07b1dc4f8c90b92949b88314133c688e942c129294468872a64d50f25e5bca1865a0a1863889f1a224a8586f0fa48c4150717231443ca708e8e25e8bf11e2b4d7)))
(br 133
(k 8 31 0xd70d7494678950fa41c1ae9294245c4747111e1362cd0f0ab2f41665ba9e166a18c9097a0e4cd050cf1669b8494b71ae5c849448d1d41c930629aeb88928c72864dca988f1251065c93f18a4cc31d0d19245d6109321e3249b8994ec0d64c90d12a24c6488f172948a510f09933c4794f0fa234488b93440d133cb318a2e4528bd19289826c8796616e41cc514a3249da220688514832cc991132ad2520a46c4994f10e18a8686f16e21a4d88d14a2545c8c930c264dd1aa1372cce9)
(br 98
(k 8 33 0x2b21ec86949226284c8a4a3443888f1664c48389b0a098610f48c1325bab2132898ac93760424b2217443d8910716416517352196449710e215b30c5b98126e4bc869711564ad4914224a29a5ba628e89fac22b419223c6d23a4cccd95928627c32c7d11a2649187b0cb15623c4d96e1dc6380e29191327e6193726646c2e8230a61dc4d90d2fc1f4d10cb22444d0715a17e2f46196601665f8a70da38b2e114be8530be504438c930c878cb0992ac869372262243d87712226c6388f15a41a2216627c4686f08730c5592b236222408bd22641c5085d0512b46b9c616644c6e9d217a4c4b9)
(br 91
(k 8 40 0x23a65821a49843d25262244a994f2861443587132c2cc8f13e5f91b44441d3d26a4bc4c86594e21e1021d50d30c5e813f2ce65a4a4f4a48592524d4bf3544386189da0e8286a89b2b432c236828b121a8393f26230cb90c31bc26c3e8990f64149d88715a91848cc338c111434bf14e41c8d0d505cca9931474cb29e1ec918ad1664cc2ccb92868393511d4344785994e1bc71942088a5e2649e84b10f564a48a129e868a7a5221a2f8cf10f0f6af85384c9268d829865a624f46790f21c4a5050cb03e99646c4087911a1ec32c4caa656d1d13e1bc4793314e83841d3d6249a861a46648658988a64fc358928f61965989899e5044cd050de222718992465582a6838b325223455859a0a21a99a3a53ca1837859a3a5c92326a172878e34ac2fc2b2869960cb0bf4445ca1a54c478a12829f8ab0c34cc3d8cf25648c56a2e11a2e49286f156748828e337426c41c3d93523a6584d9ba38ca5)
(br 97
(k 7 24 0x10f495292e25848696d2b2474a088786ba6a1064d92f29e47c89a36136378434829ae4688e90532c5c85389b2fc4c49187105997e4fc3788d2624749d86d0be29443a3e29c166194a79172524ec8ea1e24c43887a6a6586893202e9662045387b1c46386b12621c528cb132899050bf4351108ba2632c9187b14a414469aa04f8e25f9c605fa22234528b31ae48c9b23a1949a85d135264c49051c6558c9)
(k 8 39 0x10f2863440144ab07a9a99e2043485f4948887d29e8985590e47c4789f11d1aa838a50de0d14448e9621965388397a22219e83891a8634447426c0cf2844191f1024da3a1f49196117a4448385125250c53877354445651661745688f2a68997e19614255a2e2867184899228e4ec6589f2a62ac6492f2464a41963448da4a2f4949451924ad3522ec48dd055a2238c8d05987150c8787d156748558e3414494b909a93638c83859a2650c538a1a0a23c26cd117224a659ae1434450d048c9b28251c9a94f26647c3b94224647487889a222462cd0727631ccf0d51252649789f2b4438a701ed312cc6a96245c468e314909b494bd0cb32438d05018cb31f46894a2e46e823a4d94f10e48c0952224a4bf23659c3b87b15a4d851192234529aa2f5131c62648b8dd2ac11a898b91ba2ace90cb4355f)))))))
(br 72
(br 109
(k 7 15 0x658c309f2cc478cf0ad14e51440905132639171451322cc5390520e46c5591f29414e9888f0ea28440917314166618ad4645e8568a0a325c8618d51822645e87b1662942cc618991724385c860a6245c6186f0e21429daee33c63)
(br 97
(br 130
(k 7 20 0x8f82f4d723a2345388c98e24650cd13044745396e3240ba4742696111a48d191ae1b4648cf12a3284d91b12f16e598609921669985883296ea18b94344346b88fa36a689989f96e8883e8468438711061068586b1363284199227c3d8b14345e8a52644646b9563541f4e3)
(br 135
(k 7 24 0x2868986f10e3045384449b2866588898a1aa5c9170c52dc3152f0899322dc638d519e4a43d8a518218a888c929a192294559594c497a6a42c1962fd1d059a3a6085f8fa4bca185fa2e46c678bd2c217e888c54640ca598b118a2ac5c84d99629cd71110813148d14114e294859a226632ca896729e4948f88312a1c44c88e94d2cc1c4b918216e8d913136162468d11ae1966288ba86868e3)
(br 140
(k 7 26 0xc10cb05d2dcc924a3a45f8444bf2164948b8c524633c748c71f43a89b102344a093503d97e4686088d12a55832d2d2943a4a194528e4cc6791b24649498a7a25a5c8a28c12f4194434c912542c20ce91362345e88698a266988cf10d1965f92347427cd708e9664445e8a794a1bc628d70812223148e99618231c4388d18a4c49187b14a64835cab5fc5853f0ab2fc2f43a8cb27e1bc8d8651569284c4c12e513)
(k 8 29 0x3146091b44c348750c6226314c925e598444c9132658bd12617a4d91713e11132cd516229426c32c4aa265584c4599961d44f8992761749495115617e6a8b109b50c60871434324588c523416624d2f16218c9d89f0cb2fc9287b0c526c222868c726a18d5b0bf50c32d3f13b1aa9e88e9821e42224a460a1a2c4a187b45ca08a52465b82223b8ab2ce1743c893106314b324a1bc438b71362346a8a528633c91a160bf45cd108e97e17e8690b1662f45894123e3446292f2e4132928859566b8444bf1567182aca71662dce9))))
(br 113
(k 5 16 0x2b45b4b70ad5249e96b1424a44750512a29447cd70711368986a9115044cd431ba11d2ad25)
(br 101
(br 107
(k 2 2 0x898b3)
(br 100
(k 7 18 0x889072b233c4c94f23e45c8995108988a1a43d82ea8a43497941464434d512f3142762224393116b41cb716b5444ed1f0c545c2f88391753c9b84cd774ac1c51314a22e1c42d6538c6194998c5132444b699516e9a8b5867a663042f894a9e45cc48869420e41828b8e23151907d26223c559332364d4888c525645c8f8a55051d)
(k 8 28 0x3c9d21d49286329a4b42944d27611e4487d12a16e6888b95a1823288c90610643d431110e4388a193641c5f88e9421a24948b94116e28446c5f86f474284a51321ec4188111d1822b4a68692524444081b94a24a9888ca822765b8830ad26c11c992accf10f13123a88a1a0814746088922641c4a87d15a2ccb904d84da6225426ca713255886aa25048f91d0fa05512a1d486a261f4494318752a64ec9b9792d621ccf2845c92f11110d4cc6796e15a2848f90d1725451711750c22e5ca9a0a12628e91115a50ca508b97e3882a6a08bf2268e96d29a23a968830f24cc4a89915a2942b51141c0f65588f1265349793b2525043e9171d24343191112a2265285691d2dc2dcb9286879aa10645cc5)))
(br 89
(br 107
(k 5 12 0x2fc50a4a17a3e8d103d9a22f50508315a4c8a70ad26a5888c94a43448cc1)
(br 137
(k 6 23 0x494558792224c855af224ab587533c4781c4830f28c89297e20e508950932e4608c511d0e224c888b90c6314a78872a64d49190b2f424ca709915329c5f9921d25285289934442d0d)
(k 8 34 0x10f4657725609f4444a95129a50c838c515a8691b2d62365e8b1021a949922f44a8ad0d650c388fa3143b8b153c5588390e0fa8591f1071622b48f89991f21621cbd0be2168688e98a4ad25023d071f5050b708d92916b2668e96e54412cc526a47cc90d606521c3595650ca700acad2a79565349fa162f4530ae1262594310516c3182d8be0752ac8f0d620c3b82593e2e25382d82f51921a4dc3b88713e828831252ac29a3614e58823a9294d0b61949e96e6093105158b2b2504bb94d0c61c4b74ac8f8c52e42ac539352360ee859072f25ac8c9d2093414d10829a252842c3e85f4749a88718a4ac5687117a10d2dc858ab2224b4919290be4dc9a99220c435050c933c8f8d12643142ac2ac388c125247c4797a4ac32a3a2545686793217e58899a0a13e5c8d111d2849b)))
(br 145
(k 7 35 0x929191064a49590f2fc9b2760c797e1429a9432a21743a8810f6265252224a48c8710b624a5e86311a8988723e294136929ae156588e91924cc2fc678630e22c44389f23e8b9051171366e8838770fa354648bd10e2948991123a24c8ca1617a62824c8d90b20a37432899304629a20ab2329287d2860dc2f8632663248890522e344bf85314542c958e914a21cb7)
(k 8 29 0x14e3a41aa4995a1c44a88f08388d1024a488a264645393626a4c8870a127c41cb70c729426cb909b2c410724d130b72e4bd13b47c46c31c931422e4539a211a14e8c99216e44c5e89f1422fc648cf23647d17044c968ad29a2e4a388326c4c90f2328d8871a254c978c922e86845d1b3742dc67a0a3146b85c8bd1621ec26c4f93f3062c43187710e23c898951321ac3da0e33c4688310535c2dcc52a6294748c91ba8582dc988469362c50d2823246789298e4d45290514f42c4c82650b20a6b8569ba4442dc0b7354a72e61ec9a97e35c85826cd52169291714a33c6ea362663182be112434c126c508750ba2b4285190cf45c4448d0d52f42f28c9925f88711e18c4c90b1192e46e8d744c31c6088e9124fc6e8950f642c4f8b911e7495625229c4f8b70e91368890f17219e8b86a9424349790505b8d526c8b87711a3144f8b113220c5ea1619e958508bf14e2b49590735c2f4a50bf37543)))))))
(br 60
(br 162
(br 133
(k 7 32 0x5b85989353ca187112a17c3b94d11257c4189914a23231d132463245884487d0f648c4c93527644ca109b1bc4a5051aa16611e44caf9531065c93341c23d371254bc4742dd59162868438c327c464cf09b11933c494ab0cf4142ac6f1194a42e4528c530c2ad130ab23c2cd2f21a6b8494c33a41d25986f0e9264608c918e23c4d8b721a2c49d88d44426cdd)
(br 140
(k 8 25 0x8d943182445050f61bc9292315a1665e8529d23144ad17045cb720aa79852b617c2987111e2cc928c104529ca099617a304d709b47c2e46b89b2fc11a528bf1ae9882f45598e2945f8d714226c65a261232dc8b9a20888d10a23485d2b413e88881126528c111a1669a84507d5048e85697a1025090509b1666b8ab0ab45ccf0a52621d4918cf222136598d713e1965b87b1a22345f85988d0f64a86097a3a42e42f48d12a20c7111d314c30ad1052e4db)
(br 161
(k 7 32 0x13638d1122647caa92f1aa33c8b8bd2c2564a493d18a4a4928619661862c46a861a3e41c8b8bd27a52444d292564d4628ad1c65f88894a32c5097926e1426d8b91ae3a436c36d1b27a2e44ad491ae4bc5352311f4a430d110d738d050e33741365b9131492e50d)
(k 8 39 0x5599610d26cbf1ba11e718d70b58e326c8392b1924bd4f07d2cc20a838cb2564346e8d726419e82af20cf4c45ca8211126c6b94e29e2be598cb1921ae718bd17229c710b109b33cd122e13623e44c6495f292b68e323a45cc31d20c130c32c504ab1726a85b4652c447461a361aa5690d4941052465992541c5692908f2fc584e32224c44c48d1921c65582fcb31921ec928c12622626592b434434d122e24a6188e8a52ba5c4a687b162304678751aa26c378532764945e8bf15660ca9859a464a47191111a2b4688c319245d890a520a234a4853d0715a3444693d17e49498a360e2718c319e45c64ada2366e8e92dc2ac8988b98624a658e31132cc838ad0dd3a4c50718d526c234c318e186608cf2364bc9b91718a6d832cab26217c9d9a92824dc9794925638c5b8710e332462844cab46c8e8bf14248c829171131d26e8899a25e535))))
(br 192
(br 97
(k 8 24 0x1a235c718bf1d24c42546a97212a5389e95620a4442e4d517e534988e220a859350b90c114e4d4b32622045b8d117e2864a8ca29a628750c122238c5f8e918a8e826cb912a1d5190953241c6254c126a0fc3d9111aa324858b71325347494a0c72cc558c514a354719311724140ea43a32324464b717e1bc3d8ba0ca588898cb089a1e608cf29a1ec9883e92a35442c6594d2943051d1c61665f868962324930d713e21e4c8d51c62e47497a23214a408b715614e748db18a3548d)
(br 107
(k 6 19 0x2f43e850962254568a505d33c52431c5ea4a3749912550c4950d26217233d0511a1252acc510538c26c828e31321c46f09b29c20c48d05344414cb)
(br 113
(k 5 12 0xfa2f48394907d26c44d2520a2dc6e83ea3a0faa0943)
(br 95
(k 7 21 0x1131724d8dd20e0be224cb17a3246792b1134641624d89f2ba5dc628a115a51ca994124a324558cb1729888891912544c568c948c44c649661591622049b19e5045e9191924d46295316624a4488f11a0fa4185f14e45d1d)
(br 109
(k 3 7 0x24a9d93126a2948c917)
(k 8 46 0x25e57c5e90726e47c8ba0a3754f2b25c9251aa17c5687118a54ca18b112a224469352623241f4e92221964642b94a26411b41cb30be3a51d0a720c2947b0cb172264ac88d18a3b8528b91bc11e5b93e1a29180829663e9265b8c926a48c5088911a4dc3d8830de3744fa160b8a3223a83a362649f8828a5252859171921ec6888326e47c9a9112464c44689f1ba438659050b34749b92b24647c6e88326c24a4993125248c558831d22948e8dd23e9d8568a72163445e885972325130e914126e8c8599414740fa8d9a2204828dd0cb45c474ab33c53c4ac8c88112a4dca69530c642c9d91f0e248c4c8a726a1ec4689f0a726c67a0a15a5648f90b444928831623545e8c915631409b41c8f93114e444678a516259a3a11d33c888bd23e23c538cb17235464a2620a6e85e8b93a4c70b10b72e45988d11b32c6289da3a47c9e85ba524dc565430b74ac6e88ea3209b44465a6211a648648d544d0d))))))
(br 42
(br 150
(br 201
(k 7 24 0xa08d71322b42e4b7196434435311d24642cc6592517e464710b72264745f90b162888839252224146a9c61aa32c9b94326a47c5f8ad10e48c898dd1ae216928e323a21a629312325082cd131d22324d8d723a374cf0829ae434988b923244cd113b36c1569283d9024442e8bf1a22f4388e916e38c5888d1aa1362dcb9095324c3)
(br 141
(k 6 27 0x859430e28291f10535c9192f26a314468dd1922fc6793125245c8c88ca2212535c5c9133447485c9131ae868858629ae45c325311ba4a46a9111d28e85291d38c464db0cf0e22cca68d721648c31559192474c3)
(br 171
(br 195
(k 5 16 0x35d0b21a4746e8b110b2cc2dcd126233c4c51907d3a43a51111d2323a45b8b129a35cc30b738c30cdb)
(br 198
(k 6 16 0x25241444d2b216474688b126248c9288ea823a442c74a222766d8e30d727653c889592263545b8e919e38cc3)
(k 8 26 0x828ac8acae21c4bc94229c355173221729484c8a2344414b1107504988ad09b0d542c6ba4a2267487490b4444ecdb12538c32c42cb32222dca687b1ae4746a8e919e618565252a64d48b92325e4aca18ad1a224a6a8b721a4a48c86899e20e828ac919262658689d21d242d1112538c4ecdb1172b253c648b321644c8c91d1aa3a467986d28ac91d21a42c388b33224a4288d10b32c49892310b44448d4110530c474e911710b504888bf262465251191665646e94d19e4c491885a822b261882a522622cc89a1a3a430c98913445cf0c338c53cdb0712f25642dc81252144c893124a3442ccb1131504474e90a5216888a79b638c42c8891f2263545b91d1d238c67986d2889855a222be8392f11347c9d92b26233c828cb14f36c9a88596e374494d71114a4474e91131aa35c6ea1a2163449294f46430ce36ad6f)))
(br 231
(k 8 21 0x2cc444cb23a2f26b865a621968c8e908127633c6b8b12223a56b2822764c46b9c61c616e5c8d72329286b8b7172688598cb28238c5c97e2766d8a78ab08144c9d8d11722dc6a8e91c61d28e8d730c2842dcb31ae17e588cf1134a48c88590222668894a824c474885a2220e2224d9191d24948291f25e35ccb0d71aa4a43e8dd1d23452313123a494e30cf1726d86588123a4a4748d51623445c94d1c635c5355930da50ab1665049488299e4c48c8e910b4443145c93114a4149d89b1ae6586b8b31d2345231110b9464748b716235cc314122230c829c61866db0e18a1865b8bf1ba34442d1911732c988cf2521ae4746193b4141563451323a4648390b444344e90b916644d0d12518671830d4f36d6f)
(k 8 21 0x494829071ba434899350bf1c42dd0b19e19e345191613a4494e305395944c748ad0cb2947191d216888868ad11e32c9491935c2fc468c51a24348c8b94c4102858b125632c33cd12764c42ad23085a4a464c3125262718658c31a2898619d218617e30d130c31c69d871a461c630cb723a3a485a22d28b09591131928894123a27c2e4b316242c504e31111aa2dc7490514a38c5898620e464748dd33c4644349915a32cd714124a3145ca621623a4658c315a234d16342468295923a1c4718ad2321969294223a4448394123e3a46e867a3228230c5c97e1ba588a09c622630c5c9191323152510d24a2b4659ae10750492a6222635c619a224644c558cb2322b4538e324a50ade11a4c4db)))))
(br 180
(k 8 30 0x38c1aa08a9a99633c4ca2641c8e8a717a20e5b85e96619e9889a99223438d430bd46438c539194143248ca2e2266e86e8cb1664650d0ab1962cce9091a22614be9172ca5249e94124a414438cb09b4ec899a211d2cc3e89b1c6344c514f19e27c838679ba24c528e91131054348c9612822f4588d114a3a4b3082919474748d11ba4785990685826d1b0fa34426cb323238c5681f4379362cc68a2645c1f4cb14e5f89d8a536c4ac8d8cb0d52b2868d11420c66d9131d21b68c93110d374494bf0bd314b90bf2261f442cb323238c998829a223256842cc71822fc62a4a25265855a1a19e989ae136314748b927a1728c8950fa2f442c229261aea083e90e1d21a28591a17e42d4d11d0c144c8b8bf22238c5b8d548c26a928409822325285992a234888469a22fc4f8710d72f447cb11aa2163546d97227a4746596e38d0f14f14f2cc4394d0f64ecac91d11a42c559351aa38c5ba0a324c3)
(br 210
(k 8 27 0x166828e315a49441a0e4442dc5f9963242fc8d12510e55856a6a20a294db1d20bf07d2dca99294ec6492b26236d0d0a5246a186498a23a2cc868db24a21a438ad4641412dc6792326a4ec948832222951d1d2858858e945c4d45090b1d24745986594e22264899a6219e9e84d97e1aa8686090b4942ace344c48c899a215625286894a1647c8b886a4a20a6d8e91413148986da321965f9312e4464598e310610e658b111a2fc6a855a9a1722e8c50c1172858588951c45b89e8cb1a24449909ea761f438c9517a234688cf23a8284c9d2324c30a513223a618b10992f44688e97e232898509132ac41cc511907b2ac5c8bf20e928a09c61052ac7191e2b4524cb21a232989ae0fa44c6891715a38cdd)
(k 8 32 0x14310b41cb913221c26c8312a234568b12a61965291f1a23142dd312462f4648dd12519674832d051924944a4e92cc41c7490d20a4c4468c91122c43b89f23e1d2528dd1aa20d1d0509962f468917192898688a0a3a414cf05b9231564ac9b26244c598a510b1922343d8ab1128e83549b47c2dcc50b72163144f8d12862246a8ad172868959ba1727498e18a33c748859a232c828b94644ac529230c52e48c90536c2ac495131254445891910617c688ad0cf2cc5391719621a5c97e058a764d8a523a49449462a26718948a0a3a15a8c8b914a24646837a923144a5530ab434464bd26244c658e335c2648891917a2164085e89921c588a50bf2344754d11d5641566089f2223445f8d516e2c452a4614947494891a3e44c8c8d51722044695526a2325e8b119e294a693b222226ac8e343c4d4235191ae38c8ea0a324c3))))
(br 27
(br 21
(br 210
(k 8 24 0x558932222da4d83e8cf44c3146926a2268c8898349aed48e91351362dce309b18a2dc9a94920a50c9e8d711a3a4d48b11a2464409861ae05a8994f1ba9486b892a264bc8588990e344494c309f45c195292563755909919630c6e8e92944ecdb083882a32284b695313e4acb710b35c8f8bf22e1366d85f98644c448dd2e416230c71937444748c51ba1c65088891b26e234cf1194a42dcc91114343a4b90a51866da622161728c85fa1a1745291f22635c44cc30f6172388679d232424cdd0d71f42225f8d722426c558e91864688b8a71661c4c50c31d24146787d1ba4c86e8cf25e314a111138d1d)
(br 198
(k 8 23 0x1a26b9130d71c4468890932f44657104222232c4c85b9c650433cc31195246bada20a464a10d7226374618c556432c2ccd71c62ac2ac8716e30c5109b0e930c810929ae41cb10e32564a47491129443c41c9b1ba186719130c32262252518a1c6508951ae47c3a488a329883549b1662fc315131ae42d0d0cf08f35c898d507d2f4448a51313a44084489b314494748b714a354828c9102444679321626e85f8c5284494e347423c5293b36c42c4986f23e2c446482961106474873162544d8bf0a52042dcd111930c898a99422249884d9b635c30c7109b14e2845e98a374b9)
(br 204
(k 8 22 0x19e1ae689351c61c638871871a26345111d21131f5191112b2b88444951a26183e86ba76a086b9594a420a68864899444468bd1a435ca0874a22234618a20b7564418e92323247189518640834962196276748659ae3745894a2e644c6b8dd16646443a1a1866d85b8a6a1a166928c527a2b48f91922e2243891317e35c6e8e92e432c5886895a374868e31b61867487d14d3144648687d1a25086b91e49429d130cf224444951729885e8a09724c48f8832264346184d9aa1ec24ce90b90bf2f43a85126a1ec3893123c24cdd08f35c24ccf0dd3244c43e9120c32fc6e8711d24686188d1362243898a3223a4535411623749911138d1d)
(br 180
(br 213
(k 7 24 0x32c44ccf08f2fc344b71922842ac8d17a4ac2b5190bf53c2847d18a276838dd09935c16e9d9591ba828658d72941bc3e94124a192618a5166718e909b1ae2dd0d0bf07d2dc2acc30d72c46e8619d229414c3b0bf1ba314314e920435ca111138c2fcd54744ecdb08c9662ac5686310647c6194319622eac8e921a102898d726236c26c8e98a0de3886a942374b9)
(k 8 23 0xa117e44c4c4c31ae464679171ba20e658528dd3a448cd10b91ae42c6193b1ba20455a0a232254468ad0fa4745e9072163a452a22282494e308585088d24cb71ae868988c336c30c3151d0e323e588bd232434748710874c430cc90c91660b5130c310438cdd0872244c46893b29e4a8474b7136354658db1f426c658dd1b62fc3495a09b33c5f8409861a43e84d9b612a26c409c62f85e8c51a24348c871262236618cb35c2dc5f8cb1ae3446791928433c618879ae42c7488117a2c4648dd1c65288691924a4c48e8b11ae2fc5e858a5210435d0b102136388b098a1aa508dd2e5c9))
(k 8 23 0x6a89197e222619350c342c6e8b30dd4a46b8858629862dc6ea3a0de30ccf11d3a430c5094329e4ec9a911156475051111424c46792546432c8890b1324ec8b923186374a514f24a7188893b36c1965b8b32263a43a51d2d61c46b865a86234858a08e92326786793617244c6b9a21192dc6ba4a0cb26c348d71562cc445252fc414a09c611a53cdb0b71254c4ac91313147474986e783891127621c32c9b08d0ae354a990b1ae21d131252c48b86b9a20d135c690598ab44cac9051c66186b8dd2942cd410e318644c4d88891a46474a62162232888b71d25048f8a0a0e35471a3a2766d88d90d15a4dcb091f256494618ab1ae44ca18c52321c40fa5b9424c46e8db2e5ab11d262354928b10d5284689410cb1132b45e8872622c4648a51a28882dcb311932c8593b1862c46a9111ba8284c88d2264ec6e9d211d2225990b1aa57ca193b2268684d8d71862f4528b738c30c9d91936d5d)))))
(br 141
(br 180
(k 7 23 0x859131d246426d051ae17e6791712316224aa08a126244c679171d25584d91921a68842d4124a5849486b9624648f8d1226324568e90714345288e8c94c450966058a624d94129a4745e90b1d246452a2217241426d3b2263246b8c532c494e305ca866d88e8ac93b2263549891d4948885f96233c5291f0d1414648bd16d38c234e9131464c3)
(br 150
(k 7 30 0x13212a2fc6588f14eb68891ba276508b689935c354710ea17426cad1922f41eca691a1ae3484d8a708244c4694318c26c61a6a1362648593521c2f519083a76374b716d125564c522e0b724c6b8dd16638c6d8fa15a276718829ae374a50a70de3448c8bf18636c8b9251ae44c6e9722ee29c618d119e324a69411b6314928e91729882e2839132da4d8c31ae4d44690b141314a68812524c4888e922e3751d)
(br 198
(k 7 19 0x1d24942164d8e31869d91904c93b30c690692f4a78679ae0b15b44ec2d17a828618d75346e89d8d724a9e8b68ad0a14649293d1d253c6b8db1ba988828d71622cc678c917a45c5b90b1863a46e94a13135c89a1a20e5348588914a29e948d718644c988dd2e442c6b88389b2e43250d1d22248988d10d4c46e9351070bd2647498a1ae33c9a859a9e1f4538c52843a51112538d1d)
(k 8 29 0x21e9289aa221865e8b92824f42e44c51146430d23087986be89190f5344450d1922625b4558c327a264648a121a2e51311123241c678a721a3448b97e21a5b4718b926a42c8ca0a16641c4955929e4349891335c6e85390d29e444c490b22e136928c32263a43253503db123a44c98a374494e34742ac1f44a89f26c6a88d2161bc474cf0961a420a6594a2b4628db1d214e53cbf13b38c4c49da46226434918db49449467a321b6286538b324a38c2991317c2464d9a245c42c949170a149442d1d1d247c8683697e44c448db2625c8389310e34148e8c909b44c444ab1d242c8c9862562824dd0b23241c91850a7623a8993121a2b4d7105375a5))))
(br 171
(br 198
(k 7 33 0x1a48e8cf2c22c4ac90d192374a98772762fc528a722e4dc8f8831ae41c41d1325621a42cd510b4bc2ccad0b319e748a18d54142e4898c914a5646b90732c1365f8e910e8883148d12627c648951322c45288e9ae564829861114c49d9b616e4d4e3)
(br 150
(k 6 16 0x17e598b711130c464d714a22e6588f8c341430c2b5133542dce30e3232948619d2136354858dd434166748bf16e29424cdd1aa35d1d0c336c22432ca52322cc838db262374b9)
(br 180
(br 225
(k 7 18 0xa518644c508dd18a2268c88cb523a444c38d1122e41c9b8b6a322852509b1ae8682945996e30c6b9131ba3a4b914336c2c4678dd1d236c919414c42cc858c30c3234528c92222225e883962262928858fa20e508cf1ae26a564949252642fd170e9192414509175051d)
(k 8 27 0x838598bf494619430d74bc568d510732c30c6b8dd27648d051193a441c5f9134442dc598d7434314929c620a6d8858dd1ae44ca697120e0c5175191254c42ccad113354564988a164441c8cac224a48cd110b0d130c9d8dd4142e4409413a42ac2f46197e2dc528e94444649492b196584599111a24c50d0b718a494e313b18a6db560c51a250c6a92f42c528c923e4c42e51722637467885a0e16e9d85ba0a172434898c520e6586b8649962cc830d516e3448ca4614a748828bf10e8886a83da323a4978cb2822c4688979ae47c314c920a6189a8c538c2e4829b6d2868888a261a2928b718a41c3e8dd08f15a33c9e92935c494cb0d72943749da0a22630c529c63a44c46ba1a10e1f43a4c3192292a08a52622c46ea3a1866d88e8d5161494839311d2434828db1192844488e97e262898dd2e599))
(br 174
(k 8 21 0x17e928d520e1728c86a91e226568a11112dc95883996226294e90cb3246e84d8ab18637505111226494e309b14d42c9590727644d0d10b1562169192b14217e8988319237417e8990711e4345c8c914259868a0a2324342e51722641c6499622647c48d172162946793d23232c2ace9192414c30ab26a314929c6d285f8569ae2dc564cf0cf4443a53b1114c4648dd1112622c46e9071423452310d2623749190e1aa2e46b8b1192374a50d54142946b91326241c649961a24bc5b8b91aa1aa658469d2324829860fa30c6292538d9911d0ad35c9d8b9106284648dd2261362ccbf0d74144ec9891316641c648d732c2645b8e927a324978cb20a35cc30d718a71b0e1862e4db)
(k 8 27 0x23a2c48987d2cc314d717e4ac9a92914235435ccf0cf44444d3b089a22988c90bf374284628dd1a220e6ba4624a534538d12b6444569291aa4bc6e93723e4ec8990722e48c870b909b1ba5b8d719252868a0a1664c46b91f19244c839961664444a4b71a21c46a86899611a748c920a618889131622b45e8dd38c30c5c90d20a6d8918ab1b6414958b912542c9e85ea523a44ac8292319630d1914d2622250d1312767185f85f9231c4688a11c689842cc51862326590719e2b4d70e93743a44ac26d0b1665b8bf12b28426d130a54442947b10b1664448391321c2cc831111aa33c978a51d24145898624a41cd7475a5)))))
(br 231
(br 180
(k 7 20 0x5893b07132c5b88d14246430d311133246e89d8c31a22846e99e2322acd706ba32528838c31ba828529d212a314588bd15a374509c60d544c6ba1a0bf2dc4d8c318a284978dd0c33a452861855a5e6b8889c620e3a46ba8220e6aa3a2766d84951923e45c618e921a4ac659371193442cca11b623a2ac858e95044751310716e2f42f94d2fc4486da62374b9)
(br 174
(br 109
(k 2 3 0x30c5c919)
(br 195
(k 6 14 0x748559ae1ae414b310e2265c8558e924c1366b8e92343a4dd19220c3545589b2fc18c294b70e23144d8d71926584a5111d22ac828d730c30c48cb718a494e3)
(k 8 30 0xd511d30c898c915658444d0b162344a0826cad09f3545e8872622c46486594a345110a69662326590b22230c9d8dd4144744685ca264ec6e8d13a41f4628a516e4746192538c2224acb311142c6a95f2864ec89a1a23a2ac95855a2629c50c4d97222e438569ae20a4188888725217ca990d11e0fa2b4b70e929420e82972284b311719e3548293b0714d420cd718a324cb10524a464ac8c50e22c46888c9721569898616e504628c324a71b4a15a27c4d8d121a5044c87b1062c4558d51424bc8b8d711d4149d8c91ba0bd44c6ba4620a4693505c94f2524dc8989f23e5990e18a23a5b8b1276654898e91aa3250b0b320a42c888d51623746494a15626c464a517247c828d7192658929192c2504688b11722943a53130c47c889252262f48e8c538d99)))
(br 150
(br 183
(k 6 16 0x14123a48c2dcc325650c568cb10b2826a88ca521ae2928e8c3276828558c309b2fc529072168888e9d213132c898d7434494619c62224ecdb)
(k 8 22 0x6b8cb24a4ec7186922e252898a51d24642f4294cf1d2888898b318a3a46b95930ca08839111aa3a51d1252323a4868e34c44dc4785ba1a6889d9b620a2268e92523242c6b8ad0d5162388205712825852926236cb90ab0cf44c9a8c525642c8c86a855a26618659ae3a44947d11f1868286e90223e444e30e31ba1f48ca5222635c6ea1a113444978bf29a47c6b9071aa38d1d0e31866d8175071053544156122e2b4a6885a4a4c46e8db2e5a50cb19e3448c8bd11a3243549d986222ac871a6a1ae3486193b13544c748c61a223c6ba162264dcc508d1864ec3e96e23235c718dd29444c6b8dd434234619b617e1aa869191ba36c989720e3444838d51d28eb3221a47ca189f10620e5f90b12535c6e8a50bf20a2165c93114247cb30b918a2949d89b1ae658958b31a235d230cf1d22269891f2164146b98626216e889250cb26ce30c336d87))
(k 8 20 0x4d90514a2c2505110a150c3489293d30c5e8c52162da1f5190db23431474a9a24a20a4c8ad1966b8829ba20e1626b8dd43435c509131aa24a8c8db20a374b912522627a8c90714236c5c92321a375310a716d4442fcc322e33c4c8b1262324828988bf4346e93b10735c2cd2b14944c444e347432c32cac98644c478899ae12326c7d0b6a268c89d9c61ae4ec8994920ad484393b434434a69594a4414dd08bada4653d1592269a8648cf16e30c6e8889d2464a51072162948f9172262fc4494d1ae374b913d1861928992b2324a4748db0db4346b871a462e46ea622824c4534d52222942fd071071ec41ccf25e374234918dd3a441c2ad2f35c444e3475a5))))
(br 109
(k 2 3 0x30c5c919)
(br 150
(br 198
(k 6 16 0x23e41c959131a245c26cad156156a6849a5e48c315250933a442c5991314a3a511125222464528b72623a48298624a30ce3)
(br 195
(k 6 18 0x26650ca78a717e4ac98913156232928859aa24a5692f1d214a8885c85594a4ec4d8d732c232345111d24146b98615626ce3)
(br 183
(k 8 21 0x8691914f2cc9d91314e4c441d1d1562769794d2462266185995a23a7489891318648c858e944430ce3055a162fc628a1232928a793105ea3250c6793544c3a48c89b26a29d2b09b35c2e50b0bf48c504e30e321645c8ca4a1ae26c529311724d4b3105162204d10a1a4a4c45b8e326a3a4c30cb1d23245e8c3315c910521638c888a194e4d48b8ad1ba1866884d90b4942168391a17a7488e9593142cc658c9226868888b914a474a7931465ab1171314448e93b2463a432d051411ae858859132625986b9232266888884da76344988d7494494e305592f17e928b71d22947190530d99)
(k 7 19 0x22667858a1630c5b92b10b204a0898996344b08b325212a26c3485f91a2dc5e9190fa1865295923a888858cb1a2445050a71867485b8b319244d0d11d1364d4569c62865b438d1126a3748986aa1a2b44752f0c3234748408a09aa92886a2e2624745c91721a374b70e921a6283e8711a22b4508a521a2e46ba3221a464bb8810d14ec8e943226354888dd42d99))))
(br 174
(k 8 22 0xac8e91714748290d25250426c558e90b12cd0b0ab0b93a5310599364c48e8c91d28885b8ab1ae1ec858991ba1bca50d51112945c9051ae1c4628c932c2649789896e354658a51d26184d89311127c829c61aa4745250522e504948b71ba1ba414e31132342649a88d14a3245e8b74442ace911120e2b4688b91372948b8a10d74142cd4f11d2dd1909b2268686b8b318644c8e8dd1d23550b6ac4c4a087d17a2c4538d11324ec648558d542c44d230c920a5988b95a1a2a6858a4a1963745c9d21962cc7491314a8889788c96e354658a51d2618a79250fa35c619c6c682ad0b1d22e46b92921a216828c91ba19e3a48291f222284649662222ccbf0991192945b8c513635c6499611912a2351120a3a46b98616e314528c338d87)
(k 7 21 0x5687d21e28491a4a2f4444469ad4649e868b52276528e913d414a685650b11941c6587115a6b8dd1131ae3750d119159414928e91ba5c8888e91c630c898d11424345c8dd4c45348386197e44c678c91ae2649a8dd12538c2047498a8e88988391d42c6a925085a0e6b88b95a18e978528b93a43445991343432482889972294ac8d732c32c599131d232452a221412dc629c62761328e8b71aa564719130c90e2658e930d8d))))))))
(br 150
(br 171
(br 195
(k 6 19 0x918bd2824a4355251664648b92b26232435ccf07d3a453c49a0a22e44c988d732c295111112862b68991f216414c3125222718db)
(br 198
(k 6 21 0xb31ae20ca195b2263246a8a511d374958a0a464c4374cf11d3a447494a0a1ae434899072626582949b23a4bd110b936c1f4e31132465344c97720a2229893b1c62dc6a8e91192224c458a3a564c3)
(k 8 23 0x56442d0723e54c6e92b1666448997126229e4749aa323a41869891d20e4ec89a221d24148ca5217e3746ba1a16229c418b312f30c678d716e4ac8288995625e659350dd3a441c748ad28632cc50b917a33c858d126a8c8858b32462fc98919495c311124a718a79b62262625f95f1d233c9794f19647c958e31ba35c44c98a3226244c6592b41c2526ba0a21638c828dd29432442cd71aa2dc6ea1a14e25e4c9111aa2627493b10b2dcaca3a2766d86590720a2fc4494d26236c6e972d5888888a261baa48e31ae2268c86ba821c620e2b51123232d311113a41f4aca5220e42c565051c6374a50b110535c6e9131aa8683a850b3a18a4c94d23e4bc6a8b71ba262748a0a768e8619b62b62165994d0d541cc88d117e4c46d8dd2e5a5)))
(br 141
(k 7 34 0x1a25b94726a4bc919532aa50c9e863a6e47c56895956314868d51922fc6e92527644c325312523a48c87491916e4a44c99e1563a5171130b126c8e8e910e8882dcb91aa4c4898c51ae658989c62326d8989771b64a4a392f2765649294d2461968b8e320a3248f8d711942cc3)
(br 36
(k 7 24 0x1431a4588aa94a374749492c214a8c8ac8a51f4464598b726a4bc6590529e564718ad292b694109b42c504529ae3140a5205616a417a3e88d15a388898a50a5464928d51b65086191311e6888690b17e30c8988ba4a16e8c8db1ba314b90cb1621629290d1925346d8b90b729a9d91f1d21968c8c54c4444838b92562227189926a42c6294d1ba3a51d)
(br 231
(br 183
(k 6 18 0x2164dc8f9071435248993123223a2fc8f1134a44a4ad11732c35c8e8c3276828e90658c344ca991d2461865f9072163a51105999644c6ba1a24a246619c62224ecdb)
(br 195
(k 6 14 0x1661665b8a51ae1ae958d50b32e4374c9125166444bf11111345c9d93113635ccb0c909b2dc688979669188e868a322269891f2164146b98623e50c8e8c338c26cdb)
(br 204
(k 7 24 0xb326e324a9a263556d25e53c6e94d2ee136ac88d20a41c2c4718c34c44d53b0d72b2858888c32765b82ad1327648c4695316635c948572162dca69070ad38c6a8dd29435c6e9131aa36d0d08ca2241c6a8e947453cac8ab19645c898c31055346d93117e374b9)
(k 8 24 0x618d71716a48c8a1086a225e4948c5352524c8a2620e464748e347422eb693b1ba5356108f21a6884d8dd1ae38ca19a91a22dab08db53c286719232be584868cb1b644c61a6219641c6b8889c6474828dd2941428c949282344988db1ba5c8ac883a8238c989192c23a44ed050d726286898a2613650c9795f24641c3a8be91a38c9d93510e434858b723a26274a2214a1ae658cf2321aa858c528435c619a22766d8858c325644c6b8929961aa5f8ad0cb1868b8db262374b96ac4944d8348a109b5b5130e20d258941107276a783496135c35cd10c329c20a50929282344618fa222344628d721a3248c8c3226988749111aa2fc838e31ae8e88891922e142898899aa474858dd294232658b096635c389251122b44154d17e4c46d8dd2e5a5))))
(br 183
(k 6 17 0x9291323233ca793112350c5653b2562326586aa5225635c6193b156828b09d22321922acada26474529072163a4a9a2221644c6ba1a1aa494619c62224ecdb)
(br 198
(k 6 13 0x11319e558bf0be1f444c9b08ea164ac679232cc2e48b88ba262946b9960fa494e309b36c2045289d8d25b4588d11725dc6b95926238cc3)
(k 8 29 0x49465905252294a091919e16e26d11113246988e90b319e3a46ba3a0cf464928e9292504588d11ae47c8293130c1f4888d52824d46192538c4c4db04da4a3a4989292322b42acb114a2da7186ba0a1021ae5893143456445c33d1944c9d8e326a21c858b721a47474a2223a2fc6791921629c6294226e434d113b36c1aa869071ae3148991927616e858db262374b96ac2ac4c90b16e21c648bd1ba31456889942414749192821f4284d707d2263886b8692c444cd10e30ab4448ca621ae565290ab232284958d7216222719051ba5288592b19244c6aa1a20e186748cf23e3745f8d51ae38d1d0c51866d8494839192dc6191f14f36c448bf262374b969430c30c9da223a482888a3235c56541113344374b10cb20e464898c5186988d49594a44445b8b311138c4c9051ba5286e9131aa868889071aa3a51d0c336c23a4146a96e30c568aca9a224564d117e36c988dd2e599)))))))
(br 174
(k 8 35 0xb6850d231c626c67ab22848391f2ee216a793f25e4ac9b93b3a22344442b5131c64ad3509b186a4888b2a324a085ea0a252286a09ae374186ac8dd32aa68619d21352a64acd493744cb8985246174bb9651134a4a090516d53c40869464414929192763a41f5294f407b11a8893630c6d8751c61a25888f0ad18a4a8679ae37438ca11929884c4b315632c8b8d50d544c648db4341826193b1251825f8d708f4bc4a4b70b341c4d5371134ac3044d51120a7182dc82966868899aa0fa264e90cf18a41c44cc31ae2b2a09171aa3a50b4741866b9371320f68383e99609227c3b9430fa42c4c97d2762f4e91621364ec8108c9d245ca794d1925043d8b313248c5593d20a35c9509915c4c48911d0fa508658c32dc6a8748c12222645b8b1276568dd06311a2dc4491d1ba7194a19617e618529d2494508d116226c494d52864342c25b93d23a4342665998e344618959ae4ed050c34c44649d9b6374b9)
(br 198
(br 171
(k 8 28 0x29e2dd1d2ce53483917092a3ab992b2a6216a18ad23e16e9184f9d21366e88385b9d25288e99e4ec45c838cf1924d4a690d2b2658629b61d2314a190d1b62463a5352da4953108891946c26cb923e4948b85ca1632c9d9a21ba26c6a9231025c49891118a2ac8b8a72be216378cb1a23251307d24a45c8c8cf1195049d8649963449a84da221662328d8ab26a9197e26e5349e88ca5250c62891b2a4949593b0bd44cb08b9196294b693135c4d4629c61314a44f52525e5dcb69112e2262a6897aca564162988a54d46488ca0a26238c419a11b657d3b0c109b2e4528c929a2fc6288f9323545b9111133a4342a4b52262ac8b1474c3)
(br 21
(k 8 25 0x29e19e8986894d20e31e6b94f24a17e6a92b1ba2e4629364ec53d0b18525e5dca693b2a648c438d7216264678a51d25582dc8685894e1f4b90a72f41f5592464d45288290b26435cd10a73243253111d4444449b1054ac345130c92fc4c49b99e598988cf1aa264648a520a26a9d8c51ae6589d93114a45c9289936c494314d711a4d4e30c110e2646b840a1632447cc51191c61826b9355b44ec6928610535d7711d24c38d590b3172898cf0d71c65885c89f4c4414bb8712622049d92a22635c5b8cf19242c7494a1ae2541c4bf16e2ac2dcc52a63a46a8d1234c3)
(br 141
(k 8 25 0x1291ba2e68e8e9106314b08a0ada29c9a95921a2468c9312761ba29c68a263241aa4d97e0b749449513232434988cf1d25585590d1414148c8cf1a24d49888399219e898e90b71ae929661322b43e8932162ac2f9592a65ac8b91f27629c898e914a8884d8b920a19e6b93b226324629960fa494e308d2326d86b9432322fc5e91f2da16e9d8c5126286ac84088c972898c90e32c443c5c93d226464648c54c42464d90b1d25285f8d123216e628ab1aa3a48d1772324ec98917254c3)
(k 8 32 0xa6a164749a8c918a5646e91f1721664791922e24c538bf16e16e9593112544c44cd515a14a2e4e91134ec20c5991343426c5c8a51ae6584d855a262951114118a2829a9c615a6d8748bd14e254599772b24c42cc44d312e4344b111f1c65286591d35cc305e8b92cc4c8ad0f620c21cab22e3448f86f0a79264785f09196e3545c9360e91a217cb727c2cc6eab218e5384d9051aa2cd2b19615632d3b11320e3451111d33c26a4eca492f22229d1d1aa47c5e8c919e1aa42c67a26b686a85c95648c598cb2fc29c5b8a10ea2c45586f24a2e5310a19252c4678c511a6b83791138c234db046a223a45b8d71b638ca50d72522c4408929724f48e90516d464254390a7172688588e22325e85891a2b25b8469d2354648e330cc1))))
(br 210
(br 142
(k 8 23 0x1710b74c46e9492262fc6a8cf1d213229c74a222e26b8889c61aa2fc678e328442c5e829962136628c914a1d23785b9322222c4989861665087499e24a3e8979ae222718562e2464748a145c49430d3121a4445b8e30ab3a45c5051ba29e354988bf113494539421366291746c41c8889aa323a49e874a92564be92510b16648c538c32c44946a9421aa42c89907102495a9149222285890d51d23e85c52945c444868e92b64ac9e92520e4caae21a314859191714a46b92f19e252619230c34ec644e916d7444ad4d0e94d42dd3d1070cf30c92a62112888629c66082ac8c95f42c3794719e4ec9a93d2a629e9592326624a619310b347c8b8bf1194442fcd50c33a541)
(k 7 28 0x45cab27633c9a8db2461b69889d9c617a62874a162fc4948b9350e247c9e8b711a17e988bd21633c7498626a4142dd3b21650842d6d28e4bc679232a66149493527a30d190db1aa45c508a4a0a54c9790b2768684149785d504a49711622325e8ad29a5f47195524a216558928e23144688ca46232948bf2764c42ad0d35c38cc912517e19e8c83897a22eb68d11d226a4649892317e88853d2542c5f48d1113243550d44c1368683ea0a38cdd))
(br 142
(k 7 26 0x53a626844097111f504262b6b3a18aa48559aa2d69a91912f1325b4898dd1413545bb1238c2ca8c9d20c5564c28b726a2044d57d2da1c4448a7494226838c32161c44194d23e4dc8290d19248c6788c9ae1ae4693509b3146e84d8ab2fc3144486917a2c43a9662160ea5b8c31ae2f43e8a70e24d48c929262928a096d0b7314991c66089a859a623a49294d0e24346488396238d11)
(k 8 32 0x2224a513020ab22f45f92312a624388811a210f5651114259cbca4a082b08305255242ca4a51315a2051907d504324628bd5dc2f5ad10b17e2dd3b0e92344ed4d13b41429abb913092a32b69ae20a6e8829292263448ca7a0a14647194f059a328989d9d2252888318812f45b50b29a2dc414dd113186ac94a10e26c44cd71b64650d06aa4a29a8b90d097a168291f1054dc16ea0a7620a9e9131d22326d8c797e374b90e91c62228c9130e9232538679ae53c3e9411a22221c656a4a246294db0ab1b6868b910d37531))))))))))
(br 96
(br 42
(br 76
(k 5 12 0x16632c2dcc925223c6883286f35c324a50c944c33c8d1b6112234ab)
(br 152
(k 5 17 0xa7324588d52462dc628dd11a0de5f86e8a5504494b90451f46885b89f1562c44d96611a6d8d7)
(k 8 30 0x43444cad112148871721560de20c2921a2e45354314f31464aaa1663245c8870ea1c4588e92c25248688914eb68538a535c2e474ab21923e8148a51d28e8929291d2314aca2e23a314748ab5041864d90b16e50455a0a166314324cb13e33c6d8d70d7414a0840a4a2e51908314a2ac478b30fa48c2b49311932458905144136314719051ae40826d0f1f45884195a156448c917223c650cf1aa3248b90d1725f84f8ab3743a4618dd23420c558e312a3544788121a2244d858a4a18aac8530fa0b32543898615635c868c31025643882a504224a0a3a112255050a71ae1f5370bd15633c929411b68c848d193244ecac8752da35c898ad0ee1f4478db112254b90ac96220442c599191f4648539122e4478ca15626a898cb1c65f8748c32346eaa211a20421cb70e21d45687d12a224478b90a7194598bf1ba688858b70de38c658530be36c6787513d0931f51710d34433cd724a2e4a1)))
(br 168
(k 7 25 0x9d91328219e41c71a3a17c3a48e94a21e858828e335ca18c50e21568c826c8e9ae4ac6588f1563546d8e91c614e5986b912136568c520c1363787d16e27a4d53b23a2c42d0588ca2953109892a224628990b73447491a19636c858e91c64141bcd728221a6884f8cb1562ccc31a444c5b8cf1622647189f14a42c4699213735c35d1d26236c3e90d28419d474c31b622432ca10ca4dc598d71aa5c84c9ba16629c558d519638cbf)
(br 186
(k 7 25 0x9aa3a264a793b15a11ccb11a344748dd0ab48c33c8b89f1624ec9a91f20e48c6597e0fa388c50919565b8d709b10e35c6896638c6d88e8d714d344748dd42c4346d919216344b911d0e344c678cb1062fc989190fa2846d8b949444c44c9b2462dc468d712550cc3)
(br 198
(k 7 20 0x46c9914e45c418a5172136324cb0b93449d89d8dd1568585589b2fc4eccf0cb132344d7042c5e8fa8e8d72cc2e4db1c60a4a324d51d149434b0955222234989791a28982ad132162c48e9191ae15a679311a2264508db4942aa4d88594309f48caf8b120c9a8ab0e21022e498923156328498a226442cc91111d2468469052dcc3)
(br 210
(k 8 25 0x32a22298885a9232c6d93d4349a94d06f2947183e9d22ee45d191195042322850717e1aa8993b2162345586919e2948b86793b32c294e911737471a3a0c72646a8b11d238c6d8ad1662fc2fd3b0ee27c3884114e2985b8b31b62fc659720b3264d70b71ba6886b8d113d4746e9111b6828224358ad26c2f8b919e35c33c7d0831b62f4678b70b643c9f12a16e4749a8d719615a678e31665f88993210d42c6d8b928468a4a23a216222538631624ed0f09b48c9a92f19e2f45984d95614e3886b8e927c4c8859921925b8828e9234c3)
(k 8 35 0x20e46c888e32523a46ea3a584a683932a554ac9350be50cbc8474a715633d130e917e1d46e8a119636c34a6214e5c8888a519633c599a22862dc8ca2e16e9d8688b2972564a08b314e534378899191d23748b9351c62cd1d0a51aa36d3111c344d71351024445c98a1d223a9b91728e2dc979351a235c629232821729dad6282474c588e8a753c53d6d1121722091326a0fa2f93b0d235c414d114c21a4d8cb2da1ae9a94322236c9911d19645c6d89b1ae194918a11ba344710435311ae33cac91d27645d1b1c62ac6d91a2b226e56474a525e4b082651d52445d3513b5050b11320e33c9d90b18a32c5b8559c62cc5688997a2646b84c94236d251130de47c9892526a5044692317a38c648e90950fa598988c911a388828c92dc42cb910d2acc3))))))
(br 42
(k 7 19 0xa71623a4718db0952cc21a4c8d50f63a4c307491a898c515a112204628b111a21c8b9411865584d8a50b1234388db2324746ba6215a4183789b1064646288912a3e86197209b0ee23c3e883414719130b333c2dcad1724c46d9420991f4618a7324414dd11d15a254508c90d22c46b9251a22e4bf)
(br 27
(k 7 23 0xb30d523a558d10be1a46b8b10ab12a24c4393b2268586aa621c42544d90650c1024c8711063a4c309b0de5b813261871226688ab10e3a48d0b31062dc388fa1c62cc29d13186234c911337419e494474b72cc4145295650c8b8ad25e0fa658569c636ca10e321a45c539111b62cc8998a1b630c508dd2e4246558cb1422c4598c91c6344bf)
(br 12
(br 150
(k 7 24 0x14f26c8988d14e1bc9a94317a2c48e88711d21a828719ae0a72343e9310de2dc719351aa3a4c30b314a474619430ab44c6a8b742c0fa508e208d156898cb1ae4946da322626286a8ad16235c628db07130c8311911120e898e332442cb910d3742ac6a8c91c62ccbf)
(br 168
(br 201
(k 6 19 0x35c35d5927a41c2ad2325647c20c7d2da0c32228294a15689833d131ae5085587713e20c468bd11e38c449234742ac508db4c42ac5e90516e24c6d931464474618e332442cb90c91c65f8dd)
(br 36
(k 7 24 0xd2234528711a220a14a46b0e104928290b15641c4628a213230c688e91ae49486b1a11aa08379051943e84686f4642ac8ca621ae32c71a3a18a35c6191d20c5c852867a26474988db172508618e3324354718c92fc4bcdd)
(br 98
(k 4 9 0x29d131ae254509411b6344204b9)
(br 21
(k 8 18 0x38c2b44d8b944c5b8d711116e3545c8e930c414711ba1ae2945c8c31ba1ec71a3a1962cc7491114a4146d8e308d16e3a45c98635c344928e22da35c8ea32b786b8c3226374388d51728586886f14e35ca68db17230d3106da624ec88850a262e48588d1d227a8c84d8b91b62fc7197a14a35c5e8bf0a629c5c8c31c68e86b8d124a4ac8b90b2261048e8a1172868529191724ec4449b1ae38c6d86b8b91aa858298e22f236c648d14c56d1bad288291313648c354cb12621a474648d223a529311d224a295110b91ae32498a3236c7184c8c91aa1c4468e930d8d099099204988951a22b4354830b72846d88c99212320c711d23747d)
(k 8 21 0xa71ae26c8987d1191bca184c88f1365b88ea6216e194c30e20cf44c6b8c320c41c718e923426c3790b2e441cc911917226cbf0e924a284a08929ae4141f4c316e2e435d4d10526a9e84d90b4342b4749410fa4946ba320fa35c5291117230c71a3a20a1f45f8e229e34461a62b78979ba1322b4748951a22c438c6196e12a1bca50c335c35d431051c43e87199223a43c6488d42c4bc6591320a2946b9421865c85c89b2fc6e86589b17227c558d71b68cb1a1561c6468d724a20c899192622b435c9894219638c508a54742ccc910b2e43247197e37587)))))
(br 180
(k 7 22 0x1661424d91710629c5f8d510b3245888994a2e46e8d70d532c7486e8cb166828858b31ae44c418c943435c5f8a51923d837925282718db04c90d2842c4692c2444a086ba622226a84c8de4741bc8722e1ae474a52ac35c4c8a523e38c8993510d50c388d51d22e4c3)
(br 210
(br 141
(k 7 17 0x26238c57d3b1074749a8e91ba16e26d0d13535c8984d9721062845f8dd26a2347107d09926c538d117235ca188e97e3756d08ea6e8588b8d727a344c50d11ae2e51910b1362166b91f0be44c618858de1365c84d97e46525)
(k 8 22 0x50c9a91112632c749051c62cc2351d1351d2618618e92c426c4694a20a6b82f45599e324828d74646d86e9192e41ec2cc508d11624c8bd1ba3545ca161421366186594a2e46e96e22626a43853262504238a71a250c11a5389530c29c710a11ba5c88394335c44c44c7191a4c4418a120e2e45f8dd26c33c898c30be1448e8631422c45e8b916e1bc5f8d749426c3791d1ae45c5c8db4642cc6b8d117230c6aa1616630ca195b12a35c8c9130410a24653114142c264d10a11ba3885091947420ce91f42b111282254468a71b63445c98a1362169d9590d72ac2954f0e211a9886ba8623a35c650bd31420d130d723a415190b71f42cc235073244746b9130e24c4718db284464b909f1c6324bf0ad37557))
(k 7 20 0xad1561565e94112a4144ec9916e1ae8e8b107d3245c88e9ba09b414389130be50c8c8c51a2494588db1725085689f09635c4a93b172378538ab22e344378e3126468558b316e1c45c8d52224ec8991742c2844f51d10b16e558c911a528898d718a3a49293109926d3506f1561c44188891a2dc748c91c62e4c3)))))
(br 186
(k 7 24 0x2345b8d11060db2ac5686914a5045e88d1a24d8508be1c4254c91131f44d50509b156324469862626b82ac64a1a49430cd12768582dd2521aa184691331444c3d8cb22e3a4928d118a36c26cb715a8c8b90b9226434dd10d07d324718cb1aa344bf)
(br 150
(k 7 17 0x4651d11a314688d71051366584c8a732435c4d8a14c4284829c636c13698898a3a4ec35c8725218c4c51304ca266795611f2645586f16e4746a91319238c749861421865891d1921f4569062165c85e9312862b4388b93741aa4d8ad142344588cb1c62ccbf)
(br 198
(br 171
(k 6 15 0x98a6a20e2951d0e91c6618618e21f46b86b8b318685864a260fa33d430b72266288990d374374b916d16632c629251c65f88b9253523446793116e2e519)
(k 8 27 0x29e26c928d710e114b886922e5042851d0d72c420c5f8a11ba5c84da221d25048894d26a4ac829290d21c4a185f11d4ec6b9322222e48991d29426c5b8dd192464378c511a4d46ba6222635c348b91ba2fcd10bd132324898e31724946a8ab1d2618474ab16e4143790b0a135c1ec559861c438c839921b6a186b89b12a418619722865f8dd14d2221c46a8bf1c63a48d05e89b44c5c8d71b633d1904da6244c688db1726285614e2aca193121612c2f91720a1a43e86f17e3741f4c910b20a444a194a1ba44c872762925b4d7123142414648e21322b44391719229474a6a0e944c858e32342dc9291328620c3888d1aa3a4c30e91a22845c8d715a8c89291112a284ac8db1724346898a248b68a52522dc2c5312764d4474e309b4944951309b2be6884691350c4d4a188311a3a4c316d26a6b8898c32764bc6b8871c41425b97224a36c869111a245cc509da4a1569ba1611326c5c8d74651b))
(br 210
(k 8 24 0x26c474ab27611a2acc31051f4388b69ae10735d0b16d44c4dc91a8622635cc50d714241489a322324d44692f1aa2dc1f50d14e648859722266e8558cb1c62ccbf0690ad20c5e8b116621c36cb908330c30cb72161352946199217a38cbf119142828dd05291326c4187510221c3792f2321ec5f91716e42c6e8c32ac29c5b8bf1ba3a47191a22236c898509726285b8a517230c718712169d84c8ab11e2b4659ae1586a91323236c858b91d24144c84151935c8b8dd1132e22c46b93111a534888e921638d1d09b17235c89a1a2261428e8db2522fc7189a89b20c918d72329282350f26a1bc5b87120a47c6a9131d2324718b930d1b)
(br 141
(k 6 17 0x9e874aaa4ec9a94d1324148588c9ae262a09171723742e489a1a2824346e8cb29e38c8b8e94742846b91323a92835cab0d74148890b0de4d45b8711aa44c748c91c62e4c3)
(k 8 28 0x14e9d8888c944c4484c9021c42dc7d17e3146b88c9051ba554409112b25349dac21611f49a93d0d2374a697a276a084d8d711a494a111f1ae4d4b10ad0d52344787d192284a094a142494418c317e374b90e91a21c4aa90d15a2243e8c51252849e888a322fc6b8b91ba988588811d2464468dd1124c4264a547435c26d1322e12c2f87d10e18cbb855abe504a184a9194c436d4f0e22165c8568b916241858a0a4ec35444c991d26188e8989561ec5c86f2dc2dc1c5073243245e8e32fc6e88589898638c7491a09b4c4898d11b61b65c98a1588686a99641c324b311d4c4a683e9d22264745c8bd49426c55a220c629a354989362dc930d72344f4569c636c2ac4c8d51923a4469860a52cc264d71723746aa161421c44091122636c5c8d131449)))))))))))))))))
(br 72
(k 1 0 0x0)
(br 21
(br 69
(br 115
(k 1 0 0x0)
(br 109
(k 6 23 0x9791729a4cc9d88712654c4e8c332c9a90f0f227c9188283c94a54c918ad09b354b90af1053549b8e30da1ec9189513a27c8d0b915a628629561422e4988ad1561bc2e4c52a6142718c331c2bccf05c95a29cbd)
(br 113
(k 7 27 0xc4a466396127a53c9b94d23a46c9494113235420e5e8a1236354a1a0a3745a8ab1660d5234bf0d532424ccb11b30c48c27d0749444c2bcd519626c4c4c313e4bc58951282375351311422ac6198a11d1262bc288791c4a792d11e234a88ad13544cc18992a62622652313157c2bd2f12511a5586494a19630d430c526d11)
(br 136
(br 97
(br 116
(k 4 12 0x8c83e96a2ac9b8cb0d65cc6789f18a232688b7)
(k 8 40 0x5982cc17a89983252464a7931276232b888cad617a8d8951132ccb693a1143c87b1c42cc4941948d9661642a8692a22546486b1c49309d5341242cc9d17a8f859a1a0988510f6388810d620c168932d43290d2342544c48e9512344186326a5883891734e254af16929a434469312325597e15c1921e4b321c2525f86f1064ec179050fa5343690d1124d8096ab89993b1448b88115148cbf25e112b085fa361b44d90d15e4f86498e0f626c495230512ccb7059a3e16e978891562265790f2461124f9321562f4578b713e6a845c9d252134aa86f0d648c8d82d0b21544d83897a4b45589533c5289a8c50b34644c8930c925a414a29191025b94d05f0894c4bf0c51bc8989291918a5785a91a05f4c46796d26c50450423294cb0599962c42348118a27c63827c918b32fc439410ca564988a527444c990cb4141948c8bf43447c5984a97e3d85884d12a5743e88d1e4d1))
(k 8 26 0x538cb1f4234a18771366a92f0de0c6438d108133c6289909b27c44c8305999e3a4868930c6234b10cf23629c4f87d23e45c979230432fc32d070a21eca988e8832cc21c932dc20c898cf31c19648c9b19e136598c712a264344870b32b46a89343c48d050c542c0c66786596e4ec4cd072462542dc659360b743cb30cb1d23c8a2a162165683a4659662b53706f19e5e8d5098a52514318772864dc6a89512612c4d89f16248c32d1b21617c8d0b344c20e8591919e26c59854c6f2dcc70a991932c4a89b414a505a8bf0871bc2952f16e659170bf48c194c721627c6799223a5586387491a56c43c859130faa1833cb52cc27cc508d29c3453723e23c47c9196e4346a8898993243548789a88133c388990a5324868c50832dc4783795a6588993614f32c9d91f21a828224e92ac20e0e2204d523229e6490d0d6498d114e20cad84491e53448cb323e26c9b8cb2fcaf))
(br 134
(k 8 23 0x2164146892b1ba224b91421c44c8c526250c8985f08d3543549b0bf27c2e46e88924a29c4a8a10e226c568d513217ca18b32bc2dc8d92520e2b42dcb925616e3e88593e20e6a86a9361568b98e25e20e8295b10626420e6a9264a4a18b311d0a2648a8a2617c475171a26582ac512366b811865ac2234b58b10ca1964c52f24a10560c4ca761323d892a261052645f92550c4744c57125e464a1a361512648904ca5e1bc4f9191720e26ba1629a264810b6a9a265170890ab1444c89535416e24c97a0a2bc3e88123227c5c89d17e2349887b344c3)
(br 130
(k 8 27 0x9b1864d457893256474318a717223430cb711b1868c9170d733c14d2cc4993b1125649b92b3453304694a21c4d8af2a230c4ad1d23e23e30ca199223e688b911b172474b7044a3e8b86b853d5d30c5782ea8a30246ca08249ae9e8528a128230c8f8b314162433c711925451d12f0d1624ce91b5b40ca5091b2b629c498c7102344344c30d12dc8d0a293a28440ac21ae33ca88d12c21c46d464cb05e8ad99e30cd70c62dc7b0a6a8a16e8c9512ee474aca4626e26e20c318870d72cc9189319214aac8c31028d94f2762c48e823cb92dd0b0af1a24cc3894f26e4f44489516a2846795317a1743d9430b70f2151294cf0bd2bc4dca12cc2665989315e344a711b0b94bc4795323e4f4d710b4ec5042e49b4ac4bca088329a4f4969472764ac8d85ba92344ac88eaa211a8784392b4cc4d91f32d070a711e2dcab04da0e2bc5588908933c9492318642cd505e8ab46cdd)
(br 142
(br 88
(k 5 12 0x8587499e2166e8c71aa324235130532262ccbf0cf2ac8f8749860c32fd35)
(br 80
(k 6 17 0x44c545071d21ec2945799e1ae858ab23e48c6e8529720cb354749020a528a67867a162e5190cf13544cbf06ba1e48c659312564648391f0fa2745c8bf0e944cb30d52a24bc8c90b3242fcc5)
(br 64
(k 7 24 0x1252245a4cb0d541c604839d21b43a43a44799629ca50ab18616e879a52fa1e45a8d52366444792b2b62fc898c94f442c9296720ea6874a463744944d92323259c354c322641c858dd5442dc61a3e14d3a45e89b13a35461862b1e21c6488f0a798a858dd07b20e8fa820e932c4c8c917a1943890b1365dc5c9411ba47ca89250f62fd29)
(k 8 28 0x24a0f22d45117e2bc4d88d0ba29c4f8ab25e46c0a543ccb0f223495953246988858652dc32d1729a08ca1626cc48b51ae23255a8224c989720b932c5587929a2f44e91f13642c5b9860a7a165ac5e91b14a5349192f2e245c4692b23e289320bd1444d88d20e8981e45ba8232c9889b11a2e4ce8fa028a628d9ba0cb464969231122645c9170b342c468dd3a40e943c5f85f0f632d410ba30c4e90b232264a8917226224c509a88f4c48d88d2a242c5b8c53244d4524cb3544bc4e91b29a29c8587d11f494478c91723548385c9d21963245f91b20e628dd05aa262466a90719e3746289788d3253112321630c7485f8c311a8d8749aa1d24e8679194a46e8c92f471))))
(br 140
(k 8 27 0x618578678c32942956d25e21c538b318a658e915a2846b82f457ada31c498ad10624aa28ab11a2c294847a9e2dc618c51d220e40a161d230c6b8bf11256c33ca110b41c5eaa209a8af42ccf18668833c7b2862dc658e917e344409072b645d0f1172b642cc90ad0811661c4e918a1712f50717e236648538ad34442d5b0c9285130a79172dcc585f15e5c441cd71122b4a19132562fc618529963445097226c11a9a8c328a1b4a991328e5846487d27a2b42bc748749a223c558bf08f44c3a489ac21966b8ad1729492d4c42cc638578cf42c988c913630d23)
(br 100
(k 1 0 0x0)
(br 143
(k 5 17 0x32ca291345cc32a226c688b321e56ca78d714246c83931)
(br 141
(k 7 38 0x4d4990e21f44a96b18e3142994714e27c3788311e6b8b916e24c918bf1622f429ea09772465345b88116257d452762b46584eca7a828b867a6235442c679d20ab3546b8bd2b621c4794744c2626a9369288d14a374354a38c527635d07)
(k 8 28 0x166618ad0c316e85828913172282409d21d2388628b35843a4a110f2461bc3c8b515e588bf113061a6a5f8b7354584a2937226112578b91426582cc899725a44f8a729a1ec4393b14a13227c878b730c4792b1232f4468749aa10f3a4899960d544cbf4a405f2645e9661563d9ae1aa3a43a4a68ad25e23c658bf16a21e6a83193a5149e95f4a43a5350ad104628a125635d310899d221e44cc310f32c6b8a12562fcd10d50ad1725ba0e374286a0859a464ac6596112335461855a2616a38861962216688578d51965086a97e24674891a624d4468dd14a9684c45985715e23d1321e4d80a889d194b08d11352845e9ae858d52564c43191706332c74a4a1865f868a4641c43c9b16e21e4688594a374cf))))))))))))
(br 87
(br 115
(k 1 0 0x0)
(br 78
(br 45
(k 8 34 0x10719e2846b8749564dc4c86b2521065c90d0d526c26cd1192374828a705a9d2126678b913631441c5a9a229c3e90d142598648bd1565f82d488a321d24494d1414c420d070522329284398a26421cb7088a0e4146b8ad29e1d44c8470464dc8992b17e0d48b85f1121c43b8831f420cd106329c35817cb71921dc4c871106298899361d247c9293150c2dc8b8ab4344d4b332c20c20c5ad430fa24cac8628b545c3788f992888ab052a2282898a824bc414378c929c9189a88d2644a8b111316748caf95914a2c4d10688f69d89d8b322e5f8529aa1a28586296e618568b7226314224bd0954445f85b986718414cb15648c718ad1722ccdb)
(br 30
(k 8 37 0x107444438450631ec348812525048b8b1256294478bf08b97e5e899107354468c515637464844ccf16a16a889171ba2ace90b3434226838bd35c2566ba0a2dc0b541c20cd11265991d2922f4359712c24a44383da822044a88f0fa1bc6388d1422e4588ab1923146a8378833a43250d22e20e5ba160598d14645f8332d614c4645f8964bc4a50b21a2169b85985e9121665f96a265110b3254648ab20a29c6a8b730c26e678ad17e1f44651729e2242983ea3a2326293b1320c655867a562dc494d508922274852a0a35c30c6a8b707618d1f03b99e10e618e924a194508299aa0ee234438891865283191e2fc3a4ab44c14c21c63142344928d517e17c4188299e8385b93620e8685a8990fa23c8c82c86b30cb332c186628ad071162504979234d42350716e284958dd20a7189d8a112330c5e8b91362ccdb)
(br 162
(k 7 27 0x6b8cf0cf3a42acbf21a1aa4d8991ba1ae828a704c99e2b4748711363145c888a0a2fc8687d14259867a2e2260f6889a20b32d42386309619e232919062c4a083d9a221c48c6f12a2865389aa762769b859a5e222468c920a2ac858991aa6181d2678ee5dc4ac8316e20a5986b13656c5c51721a16e33d070890fa3a4a505f986284d10b723ccb1312224149e8dd38c30cdb)
(br 174
(k 7 32 0x4645392b0e91bc4a4bd0fa56450889a4a47c8e93b1aa17e4d8b911a4d48b8ab1613146e90d1ae3242cd0516e1ae2646389d9d224c868c91aa45c568b742c33c888b1344464a192322e4749b93b25e3245588d18a42c828b71aa618a994324a44c4c85b8a230c30c4ac8333c448328832ac2dc9b107286ad84391343420cb302c99e8b87486b1121f44394a16e478899a2658469411412d4828dd38c30c5e87d1722ccdb)
(br 186
(k 8 28 0x888d1256474478ad13229c5c8c51ba2c44688997e324558d522e166464678ab3a433cd7123414868b709920a44c3595517a23c8b87d276474638c50de2345c8b11aa2ac2cce921a20e5b8c942c4c448c7b232504688951920d65f91d28611a9790516e354c30530c623a9886791219e829550cf4945984c48330c47483a1a2864145b9412329486786345c4780222ca321ac3e8892942d45f94f2264ec4d8991426899623a16a92846a22374829c61362acdb)
(k 8 31 0x7b2d51323a6789f14a4dc9d867a462844c8919aa2c42cc9d97e374648749562266b859a0a4345b8838ad0fa24c7488396e21a4c9171a22950b08c93116e888b523e5345f85ba3a23a9290d0c51a42d52f192254559050b32646a9860b51dc5f91f15620c33d051362dc8389a90e18624a8991d25253c828b946420c439074340b267a2e23c224a50c322e6899617e314495111ba414e30c71862e4599b619e24a5344791f26e5044f94f17e598ad25e45c5c8c510722e958928b90ab314e90c719e9d867a6a3746b85ca0a434468b70a09ae3445891d21a314378b91423242e5050d72ac418ad1aa1727491716e8586283297e0e28c862a3a5542650d2be4ec9a8c915642c4692f16e354829860832266786b16e26c449070cf20a2da838ab1124386791d45c478464830d641c9e8870fa224a50bf119294d132c1f4448810e22fc1c5132564146e9c620a35a918b336d99))))))
(br 42
(br 109
(k 6 16 0xc6099414c150c8785328231c304930c748c5e849972172598318a7282494598a11722f4979234647185e8a516632cc3)
(br 113
(k 6 14 0x5f89b2a212a5592b11f53c838839412342dca11ba29e30c5e91d414162929054d414a608cb1aa2b45e8b711d414b507d09b2343553d15a49499)
(br 101
(k 8 31 0x324444950ee2844d88f6549e8379326085f2b6089324b30c32ac43ca520e2765b88c99e4dc474648ca99e95883ab220e6a85a9d216a5c8559ae06796a1d2889196553106191d21c378cf1aa4c4839431d24ac232648ab19533c4d4c321a5b4a18e92565a86891d1aa29c7713623d130c11122dca38b31a229429d3104655c678ab1ae26e51c9892d464465350d5182434598d128655c67a2625a444990cf2329583b9d2bc855887192222678c32c6464464b30ab1dc1668ea5e2261d819a8616e9588793126a50c5992d25644ce953c25a50c61a323145b92b20a47430d2f0c90c33051f12b53444559119156868448469822e44a9d28b82d4cf1072044a90d22220e3e88f14e25a43c9908345c33c419120ea59888888a863548e9351322dcc31072fd25)
(k 8 32 0x5e82b51123223c4385895f4945591711217a648a51661665095344c97822283a266789293224a94817a498b12fc9b92910e4bca70bf47c2ccc50d52e46e84a48e91310653837a4a19e508b92d610659846a9e1725a8dd0992ac0de89a2e314e90b50de2344f8a116226c559ae04da265f943172314598dd20e54c4f8d725e86895907414102234e92dc24a6b8630ee54ca496125e2944690523241c5888111e31c3787d1922e46a889956314888929293a42cd0d22e1d22e45596e8584c85296641c889a20868ca6888e8b512a23a42c4f895434888868c9414378a8a762269a9821121ecc50953a420c538b5234344b71aa1d25588b92329a4dc4a8ab2fcc3))))
(br 113
(k 6 12 0xd51232a28889b1111bc234db11f2dc4ed05055a4a10688a3a16e106389862462225b93b1422226198a05e96a9191d26e494494c520a16d2dd1f12f53d07)
(br 109
(k 5 14 0x4645050f15a4448b850a3e24c264b329e2325c86aa462f42349b8b330c29d3b)
(br 97
(k 7 31 0x14d14a0634348c91111211c3597750c3453523a19692868a265ac9787114e11a1964a8de0c13452304a87532c2b92518e434b094d2d633c9190e0e21061c4589a2498304b31622944388d18e106408f62ac4442226592a29cc51131a24944388115611a6593209518a38a760bd12a5dca68c523e43465a2204e5393715618cbf08d0e26a8658949312b24741b85120c9d89f25e7484196e18244ca785715633c918c71325ac978d508e3a50b)
(k 8 34 0x7484991a2548b8b51a22c46a8419420c69186b14e4345c8c920a1d26e8498b92dc478838e921a254ad8230c61dc898c742c20cc50e911e5593723e0830ca29c6792623cb382315a14c9584990744c629430ee6b85c8899ba41c9b04496a5046090f0b52643e8a71422941f438a522261f4c912a2464f889a6e19e4d86491e2e4868c52cc3046e8a3a0e60c26c8b8ab224324b312a284444ad29a12641cd50b312a2846a89b50cbf02847519e4d454d1920c348650ee2225684392a1064487124a3442846f06f26443d2f09915c3585b91e29c1c4230a510645c4682691e0e2678390ea1dc21c6f08d2542944391724a5385293216e5c8c611e1dc8b8661072dcc50c507721e318872ac6b8468378cf3a433d0708d3545b43e8a74c486867a4a10e23845cc93151306494a4141f8d50d62254305b8c921c6880b2b60d42343e96a1564485f1062b4234951322988992b0cf2ac9b0cf2cccb)))))))
(br 78
(br 99
(br 115
(k 1 0 0x0)
(br 54
(br 27
(k 8 29 0x1ae13226cab0ab294234c30d723a82855a9e11a17c5584690527c6789b14347ca7838a2623c26d190c51ae344498e91b638c6f08d2942ac6b89b0a620c8b8c30e23456d6944746b8d10e20bc6286919e50c35c8313617c478558de53c5288e9314643a421c379568989889b14a30c37ada14a35c388d111a26461a6eb488e8c313623a8294f14a3442dc439314643142b467956898538c31320a2378b123e1c56d5d44647d0e91ae36c928d119e5086197209b354bf0e33246e88b91914e26c4c85f20a1a423a8298619e688618871a22b46f0fa1b61f4a10d12945c8c90d51362e4bf10d3758d)
(k 8 23 0x4689b0c3414a79190e31568e88c94a10e20c5888d14a29c354c3095276828558a5186565375a41625590535c2ac2acd7136b68538fa1d235c6d93128430cb90d52fc38cc91ba1ae1ae619051411a447842cd71a2378a50559364c51912311d35c9b8d10ab18698834a861ae4153b14a1564c51969447455a9e26a35c528711314644690d44c2ac35ca713230c68ada1ae29c349170b31ae38cc31593444c48e8c316e378a563420c538fa156234588d70d245c378990e3071414c3119294688829191f42ac4d8d70fa30d6d5d44146b8db26250861972324414dd0509262ac718b31962e4bf76c4444ccd710e49476d130de1f4598db1a22e4c5))
(br 45
(br 162
(k 6 22 0x1669289922e1ec538b110635c35c2f98619634883a5e27c2166b85998626cab09795633ca50d516e3e85e8b11ae478b910b13235c378db1361322dc858d530c474e30a745c67a0a0bd35c4d97e1c6648dd)
(br 192
(k 6 18 0x9b10e42c868b71722943d8dd192216828a71131ba26c6b9561ae1f4528bf2cc44c5b90d20a41ccb07d20a35ce30b936c2c4828b911a2ac6b8e3192354c3)
(br 237
(br 198
(k 7 17 0x4d44d488a261c644cc310d35c21c6ba322323743e8bf1865c8898d72462aca6a4a16e1f4898a70f64bc4f88d1622525c8d714a36c2345b986988558a723216e6a8bf1c6434828990a545c2acc309b23248c408cf20c414b10c542c38cc90ab14e2844c8c32351d)
(br 186
(k 7 18 0x22621c1a4d72da24a4d91911344435c719861ae588588bf0c35b4d1113282464468690de34448cc31ae37430cc90d741d311071961ec3789f17a4ec718508cb35c5f8b10cb18c858871d28e8828c31132325587d192374a506d86f14a30d0517e374b9)
(br 174
(k 8 22 0xb314e14e618a11561864f8618de4142ac858c335c6e86e99213635cbf0a71321ec408b10fa2846a8cb2823a51d0658b0a32828bf1ba5c8558c310626c8f8870db2846b86da1a22636c478fa16638c348cb1b683891a2e15a1ae49a1626a42c5b8cb11e33c71a0a3246e86e90716632c7197e2322845f8dd1b65cb561561f49d917186234648979ba18644c6ba4605a8c8558d11ba52850d131861ec6a97f21a4ac658db1d23153107191e324558c30f632c504d50cb284858e94744145f8dd0de30cb96942ac5f869192374829772760fa6b889a322223446e94a22241c658e318a2fc6b92b1d24346d8dd4c420c538c31c6314588871ae1023e8e9474464414a117e374b966447c9d91326e3246e8959130fa91844513464444688dd29419e898c31aa2ac8692b19636c74a6225e29a8394122232c6a8e9474196828dd17e344378c32e57b)
(k 7 17 0x24c6790b1923745988ba0a21c538438d72ac2cd111251563449b0ab16e414839960fa2945f8d738c2e4db067a22222828ab16e3246a98610b2e46e8b320a2166b88714e16621c6b956156888928ab1a24d86b88914a41ccb12538c2e4db1130b3444718bf9a235c648d530da5))))
(br 198
(k 6 17 0x44c21d190a720c318a511d414465430873143e82ac9b28447461a163246e84d97e16630c8590715a1f4659ae0cb4145f8dd2e426c5c8c3192374b7)
(br 204
(k 6 15 0x6486590e2fc6e86ea0a0d2468648d51f435d5f16e24a1043e93610e35d19119276374a5065a0a2c4618d124a5c84d8c310e2e4658991021f4448d51d28e8918c323229c3485594a2e46b87d17e37531)
(br 210
(k 7 18 0xd71425046190512522244d350d72fc5b88691a3246e8438d74643449d8dd29442c618a117e374b90c31c63245f93719e2b46a86a9964ac6d8e91ba988528e31ae32c1d89317223c828810fa284748749aa1968b8c90cb2fd1d)
(k 8 22 0x123156112529190cf26c234c30a51862f8748d51f423c8c84fa46418c912f37450c598e31965f86e8bd13636c6886f1865c852855a263745985990b1965c883a760b12e4830dd1ec32c528be38c6d85f8d120a20c468a726c414718ab1922345c9861564bc838ad1966b86b91d0b326c5386b8599566188c94a15a348559321568b85b8fa23242c58935414648dd11118a38c659192fc20c918a117e374b96ad691231aa414718d717a36c4443d9863148588c91a11a464691375b438ca52761ae1661f89f19e26cab0b91ae5f85f9923743a4495191721a2858d70ab11c5985e98a14a888688a513229c8d1b638c50c6490b232618568cb26c2848291917e264689171ba1f47108590e464648bf10b35c3549b23e3756d0a51362e4618c91ba5bb9214e2ac6b8db16611e92892936264294d11051aa3e84388d30c23c8c92320c648dd0e3136464bf0c310b4145f8891ba294b96ad75)))))))
(br 110
(k 2 2 0x5590d)
(br 30
(br 100
(k 1 1 0xe3)
(br 162
(k 6 20 0x678c322214e41882962232928419052646a8db19638c748c508718a5b8ad0d7262294898690c630c678e913655853882a323e8858b31865c84d8d72fc26c3551d1b62c4538b91a235ca1)
(br 192
(k 6 20 0xcb0ad41c6b8659062c4718db252234688e921a2268b84d8811d238c388691622cc4c8d14442acc30c311a35c5ba321565286197216242c478559962dc4091d1323548888d1c682826c7d17235cbf)
(br 237
(br 174
(k 8 21 0x1862324687d0b74149d9590d208d1128c8cf16644d1d0b723a5048c8b91ae29c2c4d12842e430d1929444c3d8c3136294ab09b1ae5f83151323a35c2ad3116e4dc344a51361362946188346434438ca518635c389375b44647d1192e42dc438b91b633c4d9421362e4bf6ac33c468ab10e26c4151f14323e8988e9312da9b88f13117c224a50d11f430d190c32e44646a8d71565084d8d72fda51230d2246439371a24c457c5f19e26c4151f11e26e898a50a51ae20c61a321561bd4f1191f4464b909b1ae5f84d8d71aa50b320b31c636d2326e29c2886f11930c348b91ad16b35cac94f2aa4a467a0a172464a508726230c4d8a519e558888d52fd7b)
(k 7 19 0x2b247430c6b9561569b86b98a50c38855936089474a18c526a4186b90d4c447440846a628c829434a222c4388d15b42ac37a9e09b2ac30d1914a8988c8fa1b62c4b909b1ae5f8858d517235ca10c312335c8295912326c2f8cf11e1aea78a51a213620d310b3156898688fa0a730d190db1865c8589191b62ac6789b1ae5084d8d72fda5))
(k 8 25 0x25e27c379171c64ac8991f20e50c5b93719e23c2f89b089294294618834644647d0b12e44644d8db21a35c5c9421ae2e4478cb2fc35c8c9050c31a48b8a50d718638c6f0c32e43e88e93718656c870cf2164ac918e944c234989131d22e4388d1162b685c8d72fc4146d92b22629c719411d2a785b89b1a22e45890d1ae5084686b9560d6438710ab314a18830a747c29c8293e23c2f8389361112345290515a2dd190c32e43e88c86d93635c5c94213635c5c97ed5ad218a474558870ab26c528d10c51069882ac8d44c2ac378ca0c642c628d70e2344a1a6e1f430cb908346426c6b8b91b64646894213635cbf6945b48e84389b2ac35d4f12320a418a51593443885590d4c41ae5592f19e3448f9072869b855a2621630c82a322323e8419192e426c6b97e19e2e46b8d128599)))))
(br 100
(k 1 1 0xe3)
(br 27
(k 8 18 0x19e504418618a1464348b914a27c1ec35c6f1b627c4189b19e38c46a0a1862b4748b719e21c4d95620a4c436ca123c35c5c97e1862ac6788f2261bc828690a71f436d4f13128424a9790714232cd70499365f84750517e5c8718ab2959909b15930c688869424143484c8869621c4568cb1a26b8568fa1ae5f85090517a2ccb90ad041464438d120e4346d8b91622845fa6220a52b1a11a29c5088715a2f43488992f0cb21c4d956156528508fa1065c8a79331b62ac4c87b19e45c438a51864ec8e8e34141f45c8d72fd75)
(br 237
(br 186
(k 6 14 0x16644c6b8a110e2b45e8690569ae26cab04d9423e853840956528b90b32b2216839232324743d8cf14a44471a0a17235cbf)
(br 174
(k 8 20 0x1424949490d2321864686f2b22e49b8464b941423469049a0e4143787b1c633d1d08929435c6587b16e3a46289b2ac26c6b97e0d51f46791722236c2349b08330c5c8598b71963549a9110b328467a0a1051946906191ab684694a0d221c6189b2ac35c5c97ed586186ba0a4dc2e51919e08d1068ca3a262b684694a1368984750523c26d4f04f9ae4bc679171d226cab0b91ae5fb32136166618d72c2232a09170d71bc6887d03ea3a26c6b9421ae5f8828b32e42ac38cc321a36c5c8a117e9885594ac6882882a9e1bc1bd2307d57c465311295042352f11d25eb589da6e33c68841d2344c4785990d1d24946d9192842324694a0a535c4d8c319e558888d52fd7b)
(k 7 16 0x4645590511e4ec438d10a71f4a784d94222e5f841d0b105264568cb35c11e2cd0517e344b909b0b330c1c4d71a21f44744d8d72840e2618b70fa4346d8ad14218658a62232828618d71323145694f22e1f4690db1425c86b8b92fd8d0ab18d234a5)))
(k 8 21 0xb923a18c6291916e2f4538439561a4468990b70b31ec4c8d51566185c97e20a42c3e8d1186264538ab15a32cd70ab2942846192f20a1a4558438c34745f89890715a32cd705ba0a2fc3797214216e2f8c30c34141f88f13e2ac978658c34743446f09b2fc4948c871a0e156568cb35c196828bd2e5b710523a2e4a18c511a21c9b8db21626c16e6a8b119e234478d10de29c6d8d72842346908d5b435c4d8b319e30cab0d71725fb56172474828cf10526c42d2f2da10e5586911a1c6464559861725f8868cb17e13e838ad35d9315915935c35ca10c36548b8a715926c688588ab1321bd6d0ad1f435cbf105166224b90a70d130c6b87d26e41c6d8b921a2845fa62c685c8ab2955d)))))))))
(br 27
(br 115
(k 1 0 0x0)
(br 54
(br 180
(k 8 29 0x9a90e5042646d8cf1aa3445591717e16a2dc504bf156929351c622e4d51330c388ac93521a36c9b08895926d4f0e31f4564d71d22daa48b691326a9e85982ad134945ba5232a5646ea0a0e23446e8c51d21f45ba161d235ca506486f0c92dd1128227c3892b1662c4508d12522fc9185fa0e1866d87d14a35c6e93d1d2988438a50b74c51908299618653830d312fc4350725e0ab32c872160828c86910b2324c4d71350c34c4349191aa444510ab5045288c864a223e861902162718929423a51d10b1864645a8a11ba36cb9)
(br 186
(k 8 32 0xcb0e22625049e89f324c315a2845f9292be4ac45d432b641c2c49b1ba16e9189196635444ccf11112519e5c4a48ad0e26593d1424ac6e8bf4d4494d709b1862dc4086938c4946787126a5048887d16e858348dd186828a51253a45b4988d714f29440a3207d2d43789f2460845e8891862cc0fc4f9412ac8288899e1365f8991190fa2888891a196b88678949863888690226a588989ae21a35c5f85b9925085b9c614a1f4648d51025c50b0a53a51d08f36c2fc5a8a118a3748c88c94a36cb9)
(br 198
(k 8 26 0x44419294b2e868c508718626d250692b2a08619591d2a683ea7a17e2849594f13635d350888e30fa1c4838d10ea2d450a4a36c7494921a35c6eada1ae32a61a0a2b2444a08dd0fa3a45ba160fa30ca505590e35d1906898632c4d94317e1f44451320e35cc283a9255b422262aaa29430c6591a21a9e85c51114d38d35232196748619b6988504ac95f0e24d51111a27c5e8991622946788692526c41d8912535c35c86a162825f85b9c62044946b88d28435d4d1412e26a8e94744645f8a11ba36cb9)
(k 8 25 0x20e564988d516e20e4d8b1192444319170ab29444c7d0b33a442c6ba1a11e35c5f0dd21c42cb907d1ae41859a0a1412942d47d22631433c9b1312ac2550509b3445f87114219e6b8b932c10e6589b14e2cc48cbf13144c26c6f216414af92f09b33c528b90b135c689862261928890720a294e31311862e4db0899361666184d8c33146b87d0c32b25b8949ba4f44153506b1061ec6e9071c636c5591f19e24c3787d13e318628e21172226188d20e4f4a089b1b637474888a1a35ca4ada1592c44085f20a4444387d0b330c7494116e8586b8874643a46194a05f32c1a4b710d4bc689292462845f85f9c620e6b87d14a3744d53d075464c28659d21426da621d230c658db2e448c2e4b71ae38c2ad130c64141c46191720a434b10a2262468991594d4b289aae2282c49190c31261964d8e31662951110d09b41c810b918635d0b1d23123a4a1475a5))))
(br 60
(k 8 29 0x1070b544c3d90d13227c688a717a3a48b905192314858691ba25e19e8391b13226cd70c60932fc7d05b9362f84990e2161365f97217226c8311b17211e5b8a52623444d9110bd2fc2dc888fa19e509660b74644d90519e2224c85ba4a4342dcb914145c628678e22266b8d132c2326b882996314504bf2b2132859130b72c4465371021326882889f1252243588107120c5589b11d1bc3489510e0c6678688f624a4c90b1472dc52a220b344c2fccb09333c9786f07b3444395f13e0b25b8b918a35d310678e21364a9aa618448928e22044a8a115a1dc828828fa26c5e8c51ae1668386e94a7185c85c9422acdb)
(br 45
(k 8 37 0x4a9ae5589b11f2dc4f84997e0d711a2dc3487d24c6e90b1a23141191e1362f84d90e21635cb90b718c4aca70bf1ac2fc4f90b14e4186b8688e218c628b914e2645b87d2cc1644784493622e528631a22fc598830e211e6b8b932c0a711b314899291c4a08650a65f86910226c648b10ea2344988725e4344c85399617e5b8cf08d3443445ba4616e5281065f86b17a1944d83322615c6585f19e2d47114e5984c95623e21c2f86f19e3d86588719e8290b17204e6b9861ae30c5592f07d11e30cb70c354c44d2b08997e1749d8c61ba529c611a30cdb)
(br 36
(br 198
(k 8 41 0x9294117a3445a8ab14135c4c87b14e1a44f8c50cf42c3e91719221c5b86314a3a46e86ba0a17e5c864911156418858b74342fc2643490533c5288318a2e45b87d2cc46417cb70cf26c568b313229433d170a5414314d717e2e41f4a10cf1c4294d132c14e24a4f93523211c2ba225844989b0bf2cc858cf25e4345584514a4144a85d0b23246b86b96214e658888d622247c990cb5042fc6909f236584648a515616435941162174978d720a42c6f0b32dc3a83190e1252fc3589b156434588a52b25044392f12a1745b8990bf29c811112826a8439721962041bc7b1326898617e44c5889a9921025a92b1ba414e30bd17230cdb)
(br 186
(k 8 40 0x5a8d110711e1dc3489f0c61368c8ab2fc569170fa29c648b718a414748dd0bf2e426c5590616e8685891117a19e8293114a23c418c51722dc2fc7d2cc1dc4787d0ad33c33c9b0cf35c1f4a117e2625c8d11171c4cb0b32160e26293517a4942095923a33ca192f0425845584520a2944a85d0b23246b8528a732c33cb11111ac33c5393211a349410c50d6174978d72820846f0b32dc3a88708c94327c224a72042d4b90830f66888f8812824a438905354c3064a222946e90538c30cdb)
(br 204
(k 7 17 0x8307d2fc294cf11a3242fcab21a4144382dca50fa0c6898679362cc5c85c94222433c710bf344cb09b1667189d9b623e44c45cd521a1ec4c8e31a22c432c474468e22dc4088f8f61a2678a510e38d1110d57c1ac68a5e36cc305ea2630c8388d2160faa08991623448688591941448ca135c3a4dd)
(br 174
(k 7 22 0x14e12b26cc495f18a1ac3189f2fc5b85295621c2b4d71ba32435d0521a0d22dc4487d18a2645c8678e2344414a10bf3246b9960991a26b8c91ba3a50b0bf07b1362f8cf0c60f65984390622282888aa614369c2b89916e1f8438bf2ac4fc6793520a2e4628d71bc85837abe1a24f8989252164148e9aa13e35c5585f2463452f30c18c889051923146e9c626a30cdb)
(k 8 34 0x9188989b33c8890b1072dc7490521a45c33c465251d2434b30a516e2224d8d720a2e4688bf21a6583551116e32c528b320a33ca084c9ae106689862224146e9c622233ca08a70fa2e46b8d11ba2268386b8a71c45c48691d1565f84f8bf23c464ad092a269582dcc335433ce913110768c8c92b2c25e4a79172e24f4b68d11d25045099616e2822891138dc90b936c17e498b319e234354a109b20c8b8c90a52ac2dd0510e14a20c5083190e26c3b8678e2132689960cf2c48e92b2da4d48c8829423144d8cb2e2434528d12626b8469351561ac5286919248c8b8212824142e87510e1bc678628f62c4858b71314342dd5f1732c29785a8b727c314449320cf2ee48d110a26a8918891aa408204bf344c30ab3742c4495110e2374e315f36dab)))))
(br 210
(k 8 21 0xbf24c2989f0cf0992ac569ae1565285f8d61923e8a70ab11b26cb70bf45c0cc5f09b21c1f4558c616e26cb90d71564185e85a99e2ac4a8bf11e20c508c51722dc3e96619e2225289b0a629c3e90d141414388559ae1668f86797e2e450467a2e19e689960d620c4d8711661666b82cd1127c144570872c4408d117220a538659920e23788e91924a4a4408b921a56418c5989f14e435312fc144588812dc32cd530c1c46287d20e44c44cd720a294e307710e23cdb)
(br 192
(k 8 34 0x44c7111a888770d22ac2f88f2fc30ccb09b21c18692a2e29c5692b0fa29419e5893d2824c43d92f14e2b4528cb16a6886a88d162508b9092a3a6b84951b25623c438a725e32c26d6d41c32c55a1a1667483e9c61426d83e86591a648869ba17225486a0a0cf172499231861ec284b31562941f4e926a3742043e9c65b82ac478bf4445b9170e238c7492b11f11e89838cbf1f42fd071a22846d89b1ae3745c98a19e126618a50599865b85b98a34423cd70a70c335c6288d1a23d8a10c332413e619061122e45386794a324508b70e2658ad08d3a5190b31ae18a35c3da4a41c568a51721f4438d51d22dc4648f1923750b)
(br 204
(k 7 18 0x559ae24c5b87d17e45c438b910d3743544c8c514a29c5b8c94ac41d0508397e4643a90513221c529061ae24c1c4891362545f88f1063145c87d16e284b30a520e0a226487136136688b31121c4508b90a519e47455a0a1566b99617e216598991ae22227c5386f34433d2f17232c4486594a0b3444318cf0ea54cb089f4c42fcd530c44c0ca619434448390514a7185c86f0a523cdb)
(br 180
(br 109
(k 2 3 0x4ec528c3)
(br 213
(k 7 22 0x21c5c8c517a2dc3d8a193615685889a56226508e90b74343548319221a6e88d8ab4142fc6b0679261ae5588748c1626b8d11062e43e8b71425984686308926c2f8bf2322cc528b914541433c710bf3446b99619e16a4f83a90e2e46489894e2223784447124a2046290d2be5f81bc51162204b70930ab32c8b94314e978899aa618444bf1ba2846b90513d294e3)
(k 8 24 0x3888993623e44d112161ec5b889a32126a989f14e3a42dd0d22e126828988b11a21f45b8a121a5984d8c916e2e4529051ae2cc6890d32c4fcb389f13254c5b87b14e24a858d71664f45c97113117e29c64a1a0e28b8389021966a8b108321a6890530c4748983e94a30ce302f88307527c6a8b71726183188332c27c930d11bc3b88f11333c33ca10b315a3145b95618a2e46586899e284558ad1aa4d8829ba1965346a8990722f4a786f27a1667492b2822ac53905192374a50c338c2e4414b310644ca18e31a226c7d0c31c6474af9250dd2dc9d94d21a45c958b911d41c16e44d1148c2e4ad15615626c5c87132c30c658ba22617a4d9aa5f856886a4a1326890717a28458858a0a0e230d6135dc9)))
(br 174
(k 7 19 0xb115623226c9586b0fa17cbf16e13226c888b71424343e966324445050590c60fa5989b1922ac5f8830ee19e3885f9a219e6b9961ae2942f8dd1921a2498d52e221c3188342c20c2fc5f22e18a43867aa64146b89294e42c1d45888115c29c5f95617eaf89f95320a42c5c8c51ae3783893e19647c558d74bc32cd530c186a192f0be2dc558a538c30cdb)
(k 8 31 0x35c5585596e48c2985f0c61ac3549597e2764d89590645c2c4688a12625983148716e26c5c8d71662846899617e17e4f8d71aa32c5b8a51666189a96d18a50ce30ab36c226678bd18a50c8f92f22e48c528678cb30c538d50fa4ec9590b1664148e8b91293a46e865a1a1862e48e88f13e26c5997e22642c4c8cb1422b4d710b1664ac748889962e4b710523a444509c620a6db921ae44c6e86b8bf26c2fc5b9562562ac830ab226a988591308733c8f89597e918918ab45c2644c4d71a220c348c51721f45b8a12cc1d42947d22626c4184d8ee0825c8678e235c6899604193e888cf1924142b8650de42c3597d1364bc928811561664c8d714e21c2047510522e3d8599232dc2fcd530c1663e9111ae294e310536dab)))))))))))
(br 162
(k 8 34 0x2f49b21610744c2897e1ae558890ee2942e49f0be10e3d8479061a225646cbf1ae2ac8b8991ba3a4cf0d729c35c3d85a8e21a4318478a62e417e4988f2dc2dcc514e2644447d0a1434b308f23a2943e85396e1a417d0710616a2dc9b0a50c6598ad0632ac33cd709b2fc26cb932c1443594f2c24ec378bf22e31486847c46d192262d46783f0de5ac2cc391c44690d25e21c33c5f9962ac32c899aa1ec2fcb705aa6232cc914a8888b8c5166295410bf2c416e62a4616229c9790d22e0e227c528cb10e4951934432c26ca719e8290b10b17e5c8464b335cc306f23a44c294ab0ab26c20cc308f35ce30469866d8e7)
(br 177
(k 8 28 0x35c930d726c5593723e14a2e42f88f0a626d131aa08f2dc7d132222688928b71ac2e55322e50c318494569071aa898ab2fc33c4d9172a648c4c87b0be1dc9d89f23641812667a269586b94e14a29c5f8b91ae4144c87d2cc2ad0d0598a518c538530e231447c479672562cca796e2b4558bf1052e4a188312b26c6b9960cb46407cc92760fa1f86293e2ac979590b16149a89311914ea18a0a0a1bc2c4d707145c2228f90525e918cf08d871464d10cb2e445cbf098a3e6a86ba16618828ab17e35ce30b91866d8e7)
(br 192
(k 8 31 0x9da2605ca16838632dc6b89895611e448a50be3748b8898f613e45c8590617e6889905e8831aa2b49b1132ac8590522e2646e8e933c2aca70a517e1a22d4d716e29c318990fa314868b92cc23c528ad0872ac418448fa19e4d90528614a598bf1431066b882972658e70bf262564a691d14a12629cbe8752cc9d8c52822342fcb5156434286538f63242648b91b21c26d2317239c14e88a5e13250c978d1192434918a51725649f11335c46488a0a19e294494a71922fc5c8ab32c2650b02c8bf4c45990517239c8b87b14a48c8596e0a232c4d8a1a3e12a6488d14a1ec9190b20a6a98616e26c6a91315f2fc4a8ab25e4ec2dcc314a35ce31051ce284db)
(br 174
(k 8 23 0x44c558d70ab1aa2dc358832fc2f88382306621c4194321a48c6e8c515a35c5b93629c3a44d8839ae2dc8f90d18a1f4b30869668288287113e50c6e8b50de34498961106494568bf2763a4b909b17e23c8f92f16e14c0cc8992b4cc86907106414598438c650c44d171052e433cd732c324444869432265f8992462ac8293725e2e4688468c919e14a5a89896e564558b320a18ccb0ab42c1965f844a3e6a8a191319e232688f62826b98613630c8990727635c4750538c6d8e7)
(br 186
(k 8 27 0x6b94f26e859132562266785b95645c648d518a50c2e4bf0be11e3e86787d0ee2c41991f10e20c6e8c51a24348298328648c568b71ae4d8a70a510735c5c83d96e414538990fa434b308994a2b42f8a70c92dc2dca10cf2ac3549b17e4342cd0511310e6b8829726585f89896e6149f895035ae21924385f936658439562262988c8b34bc2dd6b05b9663d8988a526e33c978ab4ec2d49a94127625447cc553432d0508348c434b91192d61ecd110d35c2650b0d12624945fa861966a98639c44c35d0720a444529c61ce30cdb)
(br 198
(k 7 24 0x2ac598e921a444928858fa21c8f83452326c6a94327619e41c4d95919214c3e9431aa3a48691f44c3751714e19e41c6489f22e50c6e98316e23a5997e15629c5f90719214c3197321a47c978b730622e418b31ae414a18b932c738b58bf11945c33d232865fc2e52f20a13b4c50d0b335c858b59232a61bc3d88fa2e8988f9aa618a7855a4a4d4529412762826b899186414e30ab1ce284db)
(k 8 24 0x35c35cab16e1ac8f86b90617c3e8a713610733c8b8dd16e5f885a0a19e26c5b87d0892f45c85ca0a16e868569ae5982cc5b8c929423c8703326c508a0a0a19e26cab17e20a5c8599ae658e710d22221a2d53115617ebb87b10d57c978d11922947392311133c4ed0511d25e495191ae42c5ac4c91f22e50cc28872a61bc91a260cb33cd530c2cc2fcc313644c8393b1ae414e30b918639cdb06ba162ac21d1322e26433cd10b74442f87d23e29c4d826d2b0fa4ec318b913e50c8b8dd16e5f90508f19e294414d7113434538990fa5985288896e22643841a2e136558679ae2fc5c99639c4444ccbf11147ca193522e222ac92f19e344528e711148c8288e92346433cd50b335c8586589910e48ca986f0f63551330c41c598d717e44435cc338c234618e736da5)))))))))
(br 90
(br 109
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 60
(br 45
(k 7 39 0x329aa2841f89f0a2499190ee50ca988912a29c4689925e2f46490522e33c5288d9ba18c9187115a42c628ab1663a4354b9055a2620c2949b35c2fc232599ae354438b71ec2e4538bf11e2cc2e4ab0d520e898cf10535c26d3110d324cb11112a32c6792325e3046a8a5156234828b909b35c439530d70e24f84aa2e2dc32c9918a18a858e930c23c2a65ba0e414e3)
(br 27
(k 7 29 0x9b2fc8392b20a14d1b0ee54c3189922e2f46486914a42c6e8cf15a314558e911317a6b8409720951321328e99e50c528c91d24345c91f18a2fc4d96624a2943893b1061f433c38ada50c1c4b903b26c6883196e222988869922866b8c532c26415cd70932fc1c49f16e314224510510b427c889563544086b9722c47498614a30c1f49da0e414e3)
(br 162
(br 192
(k 6 11 0x628cf1366b8bf0b311345c3250d24a6585b9d219617e8990b19e3a5110b315619e8990e1262045586f13e354304659723a4c310720a50ce3)
(br 198
(k 7 23 0x2fd1120e3551b26c958dd14a44c858e90ee1562945e9ae1ba6784d8be1ae3587d1721ae4946491120a2947490d18a26c8f8bf2cc11a8993518a4644d8b721a6585f84fa2235c8586ba26294504cf16224627c978cf4c47498620e414e3)
(br 189
(k 6 19 0x1ae14a35ccf22e3544689316e1ba348418be1265c87d0d647c4d89197e20a1aa3b88f09326c5b8cf1ae6585f85f13e4bc6a8b71d26184189f2762ace3)
(k 8 22 0x2fc888cf0e22b44c8a518a32426c5596e1263e85f9aa14a192898d732c2fc35cab48c354b90bf16e1968b90b16235c82986222748509c611e35c9d8871363148e8bf1aa2329185fa6a45c374cf0cf42c32c859112623a4c309f38c5645f86322e2f4748a51c6374b70d713614a678ab16e06f5ac978b718a61883a561aea184d8c31924ac678d532c30c5b9d22da2f4a09c6ae8629130b741c6a96125e234659431364d49885b98308730c3d94117a2b468a2217223259cd719e5f45b8d1414414e31ba222748648b7435696dcab82cc2850b35c4d8d522e1f46e8c51922940ca4d86b0a618c5296e2e42945b847a2635c5f93119e2e4cb0bf156375231191ae2cc658b718a1c45f8512e21968888899e0c1465311626184c84996e7486e90538d99))))
(br 192
(k 6 15 0x8399e304568d510b2dc7491121a1f44d8494931662e4bf07d27643450cd70a72349a8499363145b9961662166b8bf22635442c659723a4c310720a2ace3)
(br 177
(br 198
(k 6 21 0xd517a45c828c52561f4859131ae2cc648cf14a3745c8e90ab43429c3b8cf1ae2dccb09f17e4648b90b2223a46798620a44ce3)
(k 8 40 0x18c5589f1660c665853a7633c2cc8721615632cd70b719e9885f92313e20a6b9172162c4888e919e6188291338c35c838bf0b717e4d8b319233c989111d216286851d131721dc678d732c2c46b90b22233c989861ba44ce369418c5993723e45c888e920e0bc568531022641f85f08e1c44388f14e1ac9d88311a3143d89b15627c5b90b0cf2166b889a4619642c888e919e4c49b98616e1dce30679962cc9286f17235c4d88718a4ec4f8659562dc2fd230cf42c32c4f8cf26235ca993717e6188990538db706a97e1aa6593b1922ac4f8b719e21c8588290b35c2fc55a4616e9886a90521632c599111d233cc30b70ee71b320cb4149186ba163548b8d119e2fca1865a5637432d130b73a430c4d9c621632d0d64d5d1110d52fc5e8b319245c5590d20a17e988cf0b721c2ac6592319e6b867a1617235c8591730c44c6e8c338d69))
(br 42
(k 8 21 0x22617226c528b732c6b8b30d721c2fc688dd10e2945c8d727c35d0b04f8bf26c7b0b71ae3a4ab0ad20a32c5589533c42c6591316212a8886296e3a4c31131ba2ac619c61aa1722accb1362dc3a4a513b27c8585299e16e2cc8590e1662f4558cb35c2fc8c91d18a204898b122256474986226414a08c338d8d11d15625e59897a1a2dc1f50527625e92889a16067966a38ab136314d70ab48c7488e89b17e8881bcd717e24c8985f10e2dc628e930c44c6e8c338d69041d132b635c6e9231d21ae92b1a0d744c9d95b23253c838cf1263744648294ac984d88898635c949051d24357b0b712330ca6a3a17e32d31216262186888b11d2558a087498644c988d12cc414e30cb262344388ad2e52d)
(br 204
(k 7 20 0xc3089936889072162ac35cb325632c494d519215632c6b8b319286835d1333c32cb90a122e2228594a226748839c621a2828c93511a2dc7191f11e828598cf156264889250c516626c5f9861327186e8651365b8619aa8e88986596e4d48b87123e1066288899e38d3b)
(k 8 22 0xa71562cc41cd726226c2ccbf1051722dc678e9192658948d7172354658ab0654dc988e930c414899c61661566b8b724617c3e8599721ac4d8bf0bf22633c5b9311ae324cb0cb2224945b9051ae27c749861822ace306790e18a6b8598be1ac3e8b923e26c5f88289b1724bc6b99622233c32d191ae3a48298620a71a5abd82dc9b1562949b91f2860ec3e9130ee4ac294cf0d117e4ac898c535c358b90cf1ae26cb30b92621c42347d1ae3144d8b732c32c6b91317e2da679771115642ad311d2618839052762ace369414a6b91d15618c959130dd33c0bcbf0fa2e410e678d713659841a7611a4c42347d1723144d8b732c16e8c8b91964ec828d718a226859591d26188390538d8d))))))))
(br 36
(br 113
(k 5 16 0x4c452a0e2243b8952764d4949252261364c4ab1662fc61905)
(br 97
(k 7 22 0x391660dc658cf14a3544bc990874d44648d0b950c24c6f08693e4d8989190b927c5889b10248c37a3e08732c6091d21a50c6a87111a17c588a51062ac4da260da3d8b7040a3e4dc388951562cc4494f19644cc50b304a86506e8886f24c2245993618c4c45993e13e234d51965f821d0b2c25545c93121a2348c8c51192ac3787108726c5f8468870fa2328593e10626c439966b8299190aa4bca79130f6224e9)
(k 8 25 0xbf0345112dc2344a85a23c27d430d544c0d85f8dd0dd44c4497a21a4c90526ca98631051aa3745e89910223ca51921dc6786790e1365590b09191f1624c4a98cf22647462a364cc8582544f99e29c5f87d2c22846893117a1c460a4a2b4415070bd1ac8692b35c294828632e414e254528990a11949b8219822acd72623242b44950b20e2f4648c144c2f49b1133a42f47d0434445c8c517e434b311d02d99233c568a144c21c99083a3a5b83889b12a33c978510d22b4508754c421d5b09b0cba0e43498a3a24c468691326a841a2e1428284a8cf20a5581bc5f87120a56c319aa1266785f2241f4b311d15325623a8c8b3414414ab10f4c441cd511d44c26ca702da324eca1a2e232648678c92265545b9411aa235110893a4a505291e1c4628772e40cc5595928e54c8f9252262a64143ea3a4ec838a713619e4390d35ccb)))
(br 30
(br 113
(k 3 7 0x474898cb20e2cc61905)
(br 97
(k 7 20 0x4492a20c328810e217c1c49b1aa2c418a2cc3892908643881286354498ab1364c84194a0b65c83050d1432e46a87d27c5b85c87d09f26c8c8cf19644c4481544326248c928b9254254631112ccbf09b0552cc8c90b1961324188d14a0271bcab0c127c2164f97212a389ae08327ce9)
(br 101
(k 7 22 0x2da648cf1aa8982cc4990e26c8b8c147433c538432dc33c64a0a1365584749b5341368e91723e4149d86910229c5592f2564942187d1d24485bd472be53c8f93b21e142498378862fc0aa8e99e23231431a5e988438ad1362f83051d132584aa93b0d14f4988c90fa0da3451111d2840fa8e9aa2ac2ace92944645f8871564ec629720ab2944c93120e47c8989aa4a4348e87d13621cd7)
(k 8 31 0x6e8bf0ee29c474d70be12658c13b444c99630bf354478bd0a629c55a36b38b3b4660cc79192661628989daf621c6b9430b7222354c092b2f621c55a462463450506ba362fc9b8468713541c4a714d5cca193327c304479332563b93623241c498dd22e4ac648d5262444898e9294162374608d512a414568932ac3187122221c5091920e3445b8bf33c1d4408a51aa26cb902b88335c4a8932624446488f1560991421b88312a4bc2186d12623a4784794a1ae5584c85714a9184aa0a2b421d111a26788f9363145c87d21a2fcb3))))
(br 113
(k 6 23 0x4d89515a53c2f87d17e898c5113294ab88d29a2dc4f889a3e4bc8d9430a511e27ca68bd27644d0716623a828c3)
(br 97
(k 8 26 0x47c1c42b911216598810b62e42ccc113553c5b88d15635449855a5e11f315170de438a50ab111182868810832e42e493075354468b70fa4f84399e19e3041c462863264af94f0371bc1c4d5172234558750fa20416c8b90610e2f85594a24c218b71366584454d11f2344a89309b1ec26ccb0b946445c8911933c8984a8c60f6598388b72c4bf0598f644c8586090e16c3047d16210ea99430994bc21c4d89f25426c8307b2345281bc7b24a5584189b10e65842c9f0e25c9ae08327ce9)
(br 101
(br 107
(k 5 15 0x4c49299e20a8c90f0a650c33c8308354c8393b14e4344d887)
(br 92
(k 4 11 0x4bc4a95323a21c5586f23226c9d8c5)
(br 82
(k 6 16 0x13120a1134c51d20e0b64d86896e2a24c4978d105a41c354b72842266890220e2b84454358455868a521a2aa896844a3a4a44086911a4f450826a0a1021a85d4642ace9)
(br 47
(k 4 8 0x4394e2851d0d226c568cf)
(br 152
(k 6 15 0x4342345ba3a21e2dc5091e2fc26c438b691e47ca890f21a1c49794302ca3a444b72526a844c21c9b354688631922cc4a8d20a1474cf)
(k 8 24 0x5a4304c92a62d28f92f0870de9d8bf11d41444c4d956226c984d96e22626c6490525e8382d99e56c192439661aa26c45c8728254c9789e969107434928bf1192dc4ed930c93051d08756c47cb371c4742fc1544320e26c8fa26264828879562dc3554d2b62cc54ccf25ed988981dc3725244d1d16e50ca981bc930868383bab623a67828487132598e962c324304a69051aa4951d1135fc44d6f2b643c4ecb702741c26cbf06333c26d2b11d0fa59aee0ab19e4943e8c11422fc498431aa4d51d1360fa3445096eb68898c90c916e26c419290c623c4c94d1568e86488e93744c7491f2564bc26d052242dd5b043a3a598ad97e20e1268999eb1843454c67a264392f21e45c648b304d9123e8c120a3a5590d513656c648ab19e2cc47d0511d41c21d2f1072dd4f0c907e2cc5584986316626c2cc9921c3550f0952fc69))))))
(k 8 29 0x751ba2fc246b388393e4dc5285a18a4c90502735c16c27c8688fa0a4648896e4dc3885310535c3b10e1114346e8c510e414298d75cc4449d91d10d2fc828b90d11725285fb464ad6308ca463b8368dd17e5e8828bf50c9b22e54c31a360b11aa2844a8ad14e20c9d8c528641c8c97e136918154931dc8889593b11e51c3587b0dcb395322e21c4c8a544c4750b19224a2046e8c12c22249e89b14e4c4889230d71171ba6291912644d1b1aa1aa56898a6e3a4ab12515a1ec3486b0c6254438a111b344958dd2861c4494898ad1aa204609112328585f13e2dc5f99e02a912344508ad12a20cd71564c46488f043aa228456869282087194318a10ea20c3b89f07515c2f48f1540dcab0b634420e8294a14a8899e12a5f8c510f17e4d84f8ad2223e836972434b3)))))))))
(br 60
(br 115
(k 1 0 0x0)
(br 45
(br 97
(k 7 24 0xbf0bf1668888712a45c474c514a2e42fcd51112dc29a889492624f49b9a217224a5ba4612a3448e93e23a6785f91132447c6a89523444d0b0c524a50c859ae11f1949e8b911732cac86b8ae35455a0a23a49491859a0a32c1665ca8242c32d1107b23424c810933448b8bf0b73141ec6592a18228642c969724f8194268512248e93105a4a4418cb1a226c3e8b912a38a3226a2dce305993e748598a711a1bcdb)
(k 8 36 0x4348291f2324ac8e8dd25e354929072a618c9983046a92320e4d92544c8b83446e96e20c208630a245c979252321743888f1122848394e25433cad1922f42dca51073a427c6e9231a211c3897b27e1dc5e95326618c7488da3244cb905b9361aa2f474895192294931f42acc511350c2dc7b0d121c494688dd18a50c8985591e8583450b17e33c2b4ab2362364d84da8641cd709f17a29c2f8690f62ac888891621c49894307d44c5682c49335c4a82e4b726c29ca51324d41d28e88933c26cc506296e33c8999259844cd5142222678e921a2e42e43ea0a14a3552f10534444c6793220a53852a2e0bf44cc911335ccb03e89b1ba5b8478de1363b86aa6a35c41cc50d750c24d1b12349444cbf38c3145989f0a529c4c9352761c4db))
(br 27
(br 109
(k 5 10 0x13623445c5c94a3544c82045c94e618378a54ec2346a93e136478cf)
(br 113
(k 5 11 0x9b09f30c64864a862c43b84a97e2f450cd72261ae41cc5)
(br 97
(k 7 27 0x14e688539ae1a24386f12633c4f85727a2f443cc50b32546488d0a72045286891223e5c84988d2fc504d504da826583d86594e2944fa3211d46c658c94c443c43c6519e4b48291317e14e2864d531324324890bf15c1b49f17a0b32f45393116e32c94a322946aa2210b27ce90b319633c21c6f17e0b26a89f1023a4ab)
(k 8 26 0xab1672465b849a564c44f8890b746c2f848c3688f0e22b46aa3641c9f9432662248987718a4d8236689364148399e20e3a4a50d119e2549289922e47ca18630e2354528bd2263d84d8cf4dc6488b8d121c1ba5ba1613224a478ad25641c6788d9366b85b8464b724a584b92862640ba5b9a21727490d032a0a35c6894244c5f85fa224c4264c926a172628829362263a48c91133c06d2e45e8c941c8688918a2b4528869321c42e4d122627c872cc0992dc7494a1365688f1aa1aa898528a216e3e9430e2132598d10a12fc2ac224d514a3a4689191364c4b909b1566b882992314cb))))
(br 162
(br 192
(k 8 21 0x2ac5086d93619e6b891a261b65c8a7a7a156538bd0db1f4444d10cf30c8b888a1a1b64686da3e08ba4a898c51a24d465861a62284678ab11d35c958469c6434bf09f0ad35c0ecbf16e22e42cb911b172388650e920430c30d1721635c9e92b53c2dc8591e1868f84a8a515a6783e8c3282688679424342e4db4641964451911a3448687b08c9233044d93e1668f88e932196478d50bd41c978e309f16611a618cf25e474528e32dc1866b89942c3448ca6a8288890d0fa50c8290b16e648748e31a245cdd)
(br 198
(k 7 22 0x5990d22e2b49b91f26250c958cb1b62565286f0c919e898529d22264aca78cf22e354bf1231232dc829a219620a598bf11220a6d8a194a26c22e5ba1620a689312e426427c9b38c48c33d0b09f464568c51564c4928e3196434d709aa264142c4bf0932dc6290b2462944c82546f2ac4748c8ab23417c5f91326c1ec2f9b618235c6d8d51c64bc858b71d24f986226434718ad20a45cdd)
(br 189
(k 7 21 0x9b33c7186f24a45c8c8658b316e38ca50e31f4345231172fc4a43e89b1ba28471a6217e33c8b8b71d2558608cf36c26c6d8d10de44cc507d13e4746e8ab324136868899a2438868e942c14e828db15623c959132322fc4652305f42cb908c97a2164c89b18a38c4ccab15a434659ae0c1464828c51ae2e44c8cb1d2354a98889b64ec27d230bf1968b8e325e14e0c64f89b10e5585f96e324c3)
(br 204
(k 8 26 0x32c36c8b8b7262444a516241c414a10fa354465131133245e86d98a16e3151d2460fa2dce91131422ac5b8cf22e29c5888b9aa5f88d90d10d2dc8386518a4bc8b87d20a688528931d2858839332261dca992b18a50c2ad1715f32c868e926220a354529b624a859720ee27c5f86f16e7184651d2162c4928c51c613e5592f15a19e6590d35c2cc438b71024d4a986314a33c44cb111f264978c918a48c8583187b2ac464748811aa2326b8ab0b74449a8bf19238c9f1191262ac4387d18a42d1708c9a242c8291a08d3044c8d525e6d98611b26c748e322e2b4dd)
(br 171
(k 1 0 0x0)
(br 219
(k 8 21 0x1a22fc32cb71563a4438c517a18a858344b30b732c749312e47182f4bf1f42cc8c92b22638c464ab15a32cd70b70a14750d0e310d1f48e88716e648504b914a6d8689310bf494948bd23238c7488c92f22235474a3a36cc30b70fa29c689173743442cd1d14a44c3e8e921a0be6d84d97e20a464658e926222e6d90d2165c88989b38c32c4d84fa1633c539ae23a2dc528e3324234688d71d238c6290b17e45c6d9861d26eac623e30c9493526223e9191714a0e24d5130e328617e89a4a16d2fd071ba3a436c6591343450cd70e326a8e85e91d12530c9d9231c6294748dd26a5b86590d12545c838e91b66283d8bd3064a4b694f222504748c91ba8585c85c96e584a190725633c27ce90cf16e568678c316e45c5f18b32c6b8838e92f254cc891d31e4943487126ad483e93d21a2b4d10ab216508db4655d)
(k 7 20 0x4190522632c7185e9665049b92514218a3e92308e9362cc5e8e315a32c509192fc4346890e22633d0b0a52a645ca089f26221c5895617a17a5b8e92625c85e8c521a464988b319e344568cb35c2c498889a223444094d17238c978ab1aa0de45ccb1d2618658ab15a464db)))))))
(br 177
(br 174
(k 6 16 0x5c8ab1ae3a412cb30d62264d87494e17e86859a0a26a26c8b8cf4ac24c5b89b09b29c4792f17e33c33cd72564346499616e1bc6b92538c26c4c8a723233cdb1252321268292317e45c6291d1aa3a43050b1b638cc3)
(br 192
(k 7 17 0x2d638c89852a823a429cdd089a9e658749315e46b8658bf1ae8c891882a325c8a7a1a1726d86a84d97e1d28e91110e42c2acd72624ac7184d9b69288d8db1ba3a5170a6936414438b91ba4343e9a22324142225393713615ccb19e2b26b8bf0d72f462859a3a36c2f4e32163a4c3)
(br 180
(k 7 28 0x5b96b23a3145e8870c654c2991746c3b84fa163243786b88f2ac41cbf0d7294325130e91133448b99e16e5386b8cf20a958858fa10e444344cf1ae4143e90d0cf2fcb3098a224648f90d20a3243e92b25e35ccb09aa224148c92319e1925f8bd23a246628918cf35c6a8e9216618828dd1422fc899c62762e48c93121a33cdb)
(k 8 33 0x1d2a78a1162564918691aa324678c50a61424c94127641c3a47d20a42c438dd09b35c35d0d09b21a5f8a09c62321d28e90d1364c4b9141172464db1611361725e9112564bc858871ae38c6da4a10e192498cf1b68b8a092521a464d1059996196689170cb4ec6792326a23a6289189f35c1f4e921638c6d98628220a4c8a70b7474748ab11143429cdd17920e5f8474b71ae2fd190b738c4c45c9b6246196899112564bc858871ae38c464db4942fc464b71b647d1709b17e32c6b8cf34427a8c91d18a29c8b8bf19e4c4748e321636cc369414e2dd1d1364ac859050de33c6e8a092935c32d0d06f21a5f88894138c4c45c9b614e42d1311d282156888b321635c7185c9b69286e88c96e36c8fa2e26244c5c8d70d7504928e92322fc869a222e234499050cb464628c92b22fc6785fa46159414d70cb3542ccdb1d21367190b30d8d))))
(br 192
(k 8 25 0x18a2fc26cdd0b732c264e30a542c598598fa1ba14a658bf28241c258692461f4718cf4c416e65871a76378558b31aa2643e90e12326c26d3b18a4944390b0fa32cd10cf12346426cbf1ba3146491714e3a44ed0d1c6898435311c66d8658e91ba47c9193725644c38874a8616e5f89193624647c6e94d1aa1c49b92b414415192622326d85e98a5c8558464c12cc68860a461c45f84999e24a4d86091b4ec2ad5f0b34ac414cb0cb29c2cd1311950c2acc51c66b809c47cb346c9d8e314d32c558630be1328586f1d22dc6a8a51131ae3d8c503e94e3588c92a14a2ac8d01388e17c439361022e46a89514a54ca68b326e2526485709342c3450515635c718e94fc2e4db0c11ae4648e91117e38c5b8e927cc3)
(br 42
(br 150
(k 8 22 0x113186226588a51724ec5b8dd0999368385ba1611d41c8c90b15a344b31192ac344889314342e46b91923a1c4a1059986748918d718623e4d9312329283792518671b4a22617e4d8d711933c528bd11b2dc748678d1414266598ab1aa3a51d14116129a345051aa32c989192e4172538b715627c858b31623248298623a35c619c6c982851d11d4645c9a91a25848b88ca5229e35d0510529441d3b0a0a3a375591254c441c898bd11930c448c923a294a9a220a730ce91431ae3748c8c52623248992b4341f4619c6c686588e90254c5992920a2e4868dd29a21a9585f89b1866a8378b314e345070c348c30ce912314232c8c8b31ae9285c8d7232474989231d25584d86f282494619c6bd8868b91c61ec3b8b319e4c4db)
(br 180
(k 7 23 0x16e1d25583790742c3b8630530ec53cd528632424a5397e4ac14e5f89b44c3a4cf143106194478a70a23145c90b10e2fcd10bd0b92525b94326a314348a51a21a24c89b2264c4648cf17e5985585c97e8b88585e8b92cc7d11714a2644153b22229c9888991a17c688648fa4bc6b9960fa194414b9125504408c51191ec8b8b717e282ac892919444226929620ca688889aa16674986282444898c3132414e30a12624948c8c51c6434db)
(k 8 30 0x4949488b96e3a48e85fa222266785990e0b114a345114c41aa5f8b31f444c2dc8732441d0510536c41424cb71622f46485b95642c678e92269d84d89916e1bce309917e24c8285599e14e4d88ea9a36c3449f09f4ec27d0b16e18a6485589f234c30c50c11268c87b2262323895f0b350c414cb1052c43049b0cf2fc568588bd1c632d071193443453121a6b82dc9b1d238c689ba1d235c29e498d742c568a718a1263a4a98cf2462fcab0d616e494898d719e4d82dc9b20a35c5f9a217e3e8688bd11d10d564b70fa4c4648bf19e5985b8a79d24346485ca0a4642f92f1ae658a08d7132324389c611a29424c5ca766d821c5387b1a242d0f0ea4641f4bd18a0fc5c8d514f2dc2b86f0a72542ccbf1132c4679231132943446b93e2322fc688e9234314c91415647184d8e30de21cab30d8d)))
(br 204
(k 8 23 0x4356d22617a35d191025c43488c9231c653456889a4a8886b9195dc5b46ba9e1567488989b22e4bcbb8d7352374a78d490d12a044289195c4414b119e534409914a41f5410c310e2dc6789b1c617e8892f1ba414a7862a76ac85f8448ad4643452309b41c6b8e318a222558dd111162868a14c430c558e31ae27c74827c8d1f426c828bf232304b307d1c435c5f8e90a21f42ad192242ac61a620e21a425941186264b147433cdb119082a366b8b31b615c569111aa16629ce916e20a4bce314142c2dc8293227a6483790b16626c418872ac4646da2e1626e94a18a464839492363549d94f1172fc6e9432264ac464838b1156314d70b8a3a388aca1a2b441441d5932c30d311233a429ca789f36cb9)
(br 198
(k 7 25 0x5351109f29c928d514d14ca08bd1922cc2364d93242c8b84d8cf21c378598fa4ec14e4d91732c2fc9d95604526ce30cb1233a46e84f9c65e4a094a2762acdb08695644c509191a24c46e85b8b34144ecdb05b966859722521328e91917e1bc2ad2510b1f4658a5262314719ae14e3246785c9622544c8ab0631bc1728c9532461d4648651c6354628539564486494a2322fc6a8a51564682f8bf26c4ecdb0d704142c469192624bc5b8e927cc3)
(br 210
(k 8 23 0x4945b4869ae2468985ea325349a869030d6d4b4928bf2464d4a68ab1c68888c9d21a944c9d8ab4a44148c8a11662fc46a822160d28c8e921a45c88aee1360fa33cd718a3754f0691865b86185097e38c9794f10e4146eab207d4649d9131aa38c2dcdd29430cdb05888f21a47c52a22284504e31113a42ad250bf186136719191d24946b8c5142898a687d41c434558a136d310bd07742c568631363545b891ab245c5f93b1ba17e8985b8dd23241468a1a4c427ce90a72326d8a7919314b912f1ae16e8388f083a4a45d0b23e2365f92b09b44c3a48b99e1d28885f8fa18a11e5c8d717e26c6787d2cc46c8c90b22233c7488d14d414c310724a3045591138d1d)
(br 189
(k 8 24 0x19626c494c30a138c246898c3644b88e90dd16d44d610c35345b53d28224a434d718513635d1909b8e944c6b8c916e48c718dd2b252830c23c9b2268891f30a33c26e94a32226748a68d741d310c31ae18a558e925216e868d512538d1d10713e6d88390d18a504389432623a46e88285f9868c8539b65c8538cb21630ca489f20a2ac524d71c65dc5b85ba763a4a086ba9e119654b0a5217e30c30d7115656d590618d1226888c521a465310e91ba47c6b9071c63551d0e336c33c618d71b6374718d516e528a68d524a504859431ae2b48384d8c3344988db2e52d)
(k 7 22 0xcb0e32fc558a11924dc9589da0a45c858871ba1c68383e9d2136868508bba0a53cb69ae22617a949371562dc4090d4642c46b8dd1860fa7186198a186648a14c442c524c509b4345f941262444445130539668386b8c338c1f4d50a73a51d0e30b31dc6584f99e216378ab06f21c32cb713f0de26ca192b13e53874a2e20a6e94a1c630cdb0c316e16e6592b26237430d2311935c8394311d1964ac899661567486a94136cb9))))))))))))
(br 99
(br 42
(br 150
(br 210
(k 7 23 0x26c618d718a2945e8ad1661ae344aca0a2264345895615630c6a8b70e248c5e8e92b23152f0991f42ad190e94742828399216e4148f11b1c630c8f91923a36c9f09b1925f8b91ce2c26e86b8e32320d46891315b4745c8db1d2494a10cb23a374718c51663a48c888a1a35c3e8db17239d31)
(k 8 25 0x234918cf0e31bc628ad10d44c508ab23a1d28c8568cb23e6b85e8d720a478718db22e5648693e0de28531053a0e64861972374494658d52fc7382b4838e944c92905156156888b10ab166438b91ae21a4945c8b71d2444c311138c6d8b68b91ae65882925222474a086b9865dc9d9171aa858a18d12822cc738db0e21f4a78c523298b92b786189a96632c8e8e911d35c35d310ab26c35cc509b1925f8b91ba39c2c4408cb2223a47191a1623a430d052322e45f8e73442cc2651d2322b4718cb1b649474942d582c4b32264442342cd0530c30ce90b14742345ea32226355310832e45f88399224a718dd1ce1ce6d8858d516e464888cb1364148b8bf19e374ab5ec2b4508bd1a239c8b88991e24c1a49519215629c8d05590e378b111d1a22b4a511724a858b90e915a3249296617e26c658b319239c7d08f9ae4749907d38c39cdb02cc4393233ca687517a828b119238c898d51d220c5c8e730d8d))
(br 168
(br 198
(k 7 20 0x16621c5c889936374738c90d714a4344f8b718a2b45c8d11bc494bf0a706f42cab1aa2463a5170919553245e8d51363e885885a3a4c85289b1ae4c45c91332c39c989b620a2fce309520a294899430c12647188d156324888d51d239cc3)
(br 201
(k 7 24 0x13b14a36c718b326e42cac86f13d35c959250d72ac264978891823144a8ad24a3e8a7a320b319e55a261ae2949d89b19e5086b8a1156988828449864449190b1c64ac5e8d522e5051d1292165c85b8e332438c6497e2866e8e7)
(k 8 23 0x22e4bc4986b9322b49d94308f44c2e46b8b1276495070b31ce9589298644430ce90e917e6a8618e736c2dce31311b61428e8b91ae44c749961421ae558b0a2611e419430e215a888c51254d430ce90d71d24693117e17e648e711d3742cc749252222b44f88310e2ac5c89b4642329790729a5846a8dd4142fc828c338c2e4739b614223a4d8a511d35c988db17244c74996db88688f99653492852a2e324678e70cb35432d110d70d74949d91716e3548891d42c32473a8620a2328ea46172ac86ba5614239cdb0d738c4741953522220c39c8f11a24a9e8bd0c922243473a861ce958cb44c474889190a63449288c9ae4ac868e31b62e50711d1c61426d8e74c430ce90a7375a5)))
(br 180
(k 8 25 0x33cad11b37426ccb0fa35c718b31b639c264738d1156618558c61022b4688952fc30cc90ad1ba36c318e92f4444a50a11ce354719710cb444a08dd20a3a53508d26a294928db19234473a621ae284688e920e4c42f8630d2294b10e71865c8888c921a38c568b317a2845f89297236c325291ae37473a8627630c284cb17239c4750509b1968388e94a142718e90ab374b70cf0d121c414d70fa36c5c93146444c6b8a52da142ac86bac246421cd11ba2e43b85991e504495071aa4450b11126235c204b922639cc5)
(br 198
(k 7 33 0x33c738d51921c4348ad17a2545c847a2e23446c9f16208917a2351b19614c8e92b2261749885107e23c4a8a11922c4378631725388994a03888d26c478c90ea254588a546c7b13742c29c739660cb414859ae08326c658b317244c528b117e39cd106a936374748d717232c988b31a239c7d0d70d72cc85863246234689412863a44aca526439cdb09b14a2345e94138c42c9a89b13e2f4528ab06535c3046f11a14e888b708338c5c8d51d239cc3)
(k 8 31 0x6485d0d23543d89f0d72245e9290a72944a86091a1824c8810a51aa6586b962262b0832ca544441474a821251828e8d720c4d4e30a6b2a1f47107d14a35c73a8636c1568290d16e1f44ccdd113222b586ea5250c8c899a4620ea085fa4a33c494e31b62cc739361022f45989521a36c7398a1ae44c528870fa4ec9487b102314889411ba8584d8db1ce2c4659721962ac4f8b1119294918cf1ba2e43d90b1b68b84d8d71723745f8e73442ac4187b0d1234a09432221c45b8e310d3245c8d51d239cc3)))))
(br 27
(br 210
(k 8 27 0x870d71c455864a321049586b0e915a57c1c4b31f435c470a71ce35c5689f162a18478be2945c85c8d50ab294cb04a8712cc7b0b936c43c748871660de82883172324738ab1aa61839cb3172132658a51252ac8f8c313e5b85f8b7186718558b320e464a19372265dc3585f11e20e2cc898e72862346492f5442cc4117a2dca08892224ec44cc31ba2e4408d542c38c898a12822045b8b91ce2ccc511d0ab166448830b7284678284ab44c688419ae1869886187d11e344418b211a4c49491910248c5e87d1c45c88397e39c9b)
(br 198
(k 8 30 0x30c8288317e374648b92b6172a092f0d235c4a93108f1441447491a1c6504618de1ae2944d9422263a4719621321dc2f47514e298408db25e144598e31d23e88691150c2dc748cb14a1f41a493074986374990c321c630dd0fa144a0a161861f45f8c91ce186828b91c42dc6186b962222868ad14233c3e8b91ba3a45f8e7344444868e7314324898bc9ae42c678d111d2dc5c8db4645b46189b1ae2044c8588811d28e9190fa19636cb91411b6508bf1ce9284191f17e32c958990d623c528479b642d17)
(br 204
(k 7 22 0x3d8e929c348ab11e27c438559ba0fa30c4396607130cb092b22641c929431666b82394a14a2accb15a20a24ce30cb2e439cdb0711322b4234a50fa4c48e8d519611a4789297e36c5c8e726c5845694112a4444488114236c438d11724c5190a11062e44388d22e2c426c439321364f8658b323c1ce4d8bd10e2c49309f30c30ce32dc2947388d1122045e8b10e227c35cdd09341c2f84f98623c6a8b71728585089f16e26c5c8951b639cc5)
(br 213
(k 8 28 0x2dc658688b7234838e31d22b41969a8e21d229459a862846e8bf0bd11f30c558db26e44c9a8a11c650c5f9360e24745b93b1f4234388a12626b86184d9062fc6e8a18e25c8494b1102444a090717237452a160a14745c8db2628c87189b16644c6d86f10b2e46898a16d26c1a513082136509430fa16e132618c61c65885356d2b63888998a0fa564688cb35c5349a8d120a444a08dd42c42c6b94a13e36c869722da35d1913d1434346892515a6146d8c51d24646ea620b72645093121a26246859a164a46e8e90cb2165c8748b94643545b89918638ca514145d1d5d430c8695f20e5ac4391713b2dca79ad11e4a4234a1a2616e3484d98a1c644d970e31d29a9050b713636c7d0b71ba17a4da3a20a2dc3e8bf17a2c421c8d18a2ac630991422c45688f1962f4629ae292226ac9112823748ea161361a2468b723a42c8b94a1a226c988d71b6495190dd21645c61972968e7)
(br 228
(k 8 19 0x478b70e920a6588e8e94ac2dc63073a264d874a4657c4c44f8b91ae39d430b71d2b58918f616e48cab0d52222c525068926504928b922e858a79b624a718828ab10635429ce916e4d45c8c91c639cc304da3a2344d54319626a8286eabe166618e30b93a41f48e94341c32c9291715630c918619d238cb70cb1c61c69a8e94442ac5b8b91a245c7398a262324294d72263a4628bf15a2e5190c31ce2e4db1251ae0fa5b90711323c5e8c51ba2e46a8ad0d727d0b5d44444756d1d24341c47496d2cc26d3b2562228288299615a718619b62d644c659561111aa32d131ae38c6e8e920a9a8949722624ec648a11d239c6e8ab0e948c204c31c65b86b93122636d1916d306504648870fa39c8c89f17a2dc528b91ba3550b0cb1362cc898db0de2e4688e731569)
(k 7 22 0x2645e83499241c6a8599623a46e8bf19611e5289f1c614a6d8469171865586d8e32b428444c6b8d1264718ad1b614e6a8cb08d23c5f8e726c284388e72e44744d8a51ae36c5ca321ce2644088d106324748bd1ba1ce374ad1621662f4739721562e84f9862de7196e0b69ae558c33061ec5e94128641c64889aee2e4738dd42c32c4d8db22e1365c9131a239cc5))))))
(br 237
(br 150
(k 7 19 0x21a4c473843a2209b445230d541c21c838dd42c49449a7632c4446592927a1f45092b16741ca51d22262263e8e919621c928b7464434d705e9ae828c48a10dd264658411aa4c4a691116216e74a3a23a32cb90d714a414e31311ce6d8418978539d22f48f91a414858b723a35c718ab17239cc3)
(br 186
(k 8 27 0x21c4686e8e72224146d8e326c234528de10d474319352762284d8dd1922cc588ad12a1ba3a88f0ee20c4146e8fa1bc5304da3a5049d8e749421c6589914a4ec46cdd0de3a47196e22636c74a2e2926b817cb31ae2048b9411ce3750b0991ae14236c7d1c424a898dd1cea184d8d70fa36c7398a29e4448997922e2fc48c8591732421d4124a314868ad4644d48e88d1ce4a43787194a1928c88ca2228e89828a4a2c42c4d74c42846e8e70b120cb90b926235c52865a0a3745f8e73441f45288309525e648bd11a2ac6a8e917239cc3)
(br 198
(k 7 29 0x24cb7106354648bd14a27cb591116218d1b14e54c8b83e89b19e2946e8c918a39d1308986324c6f0dd24aa08928d514e2946b91716e55826cd726410e314ab16e9d848c6e90d24a4d8559ae4bc8b8632a64ec8f8f612644c918739a22dcc18b942c21c898a51ae3144d9051722fc739662224748b8d5226276828d732c4c4db0c5083494828b72827181c455982414528ac93247c8986891a2dc7188690b3245c8d51d239cc3)
(br 210
(k 8 23 0x26cb708997a26ca71aa39c649230bf0bf20c9f0d72c414e345131ce2e4a511b2b435c4d8dd2642264198a182374568991ae3145b95608e3144cc9f09b1c4648898c62265385f1ce2c45b8b914c1f44c9051a2314608a11062b45f8b91ae65841c4c52323a4d8559ae4bc8b93b2a64cc3191f1ec2465590711e4446a9592b64dca091730650c2f8b910744d0b1190d742c42d1308e1c42f8c516e1942ac9b22247c44ccf1061061a2898ab21c5f8b91ce5985c8e736c24a8e8d717e44ce30989a24d44d88e94a42c4f8b71c616e5c88293212a44cc915611a678d51d239cc3)
(k 8 33 0xa515614e6183e9d223c354cb0b1156438ad11d063494888e72cc234829ae20a234e30e736c2cc3d8bf28e4d4919672e2504888d119e17c348951ae2944f8ab1421ae5690d1964146d88d2628c85e8b123a5c88e84c98632c5289f0c338c23c7b1252acb70b312521c35cab16d5e48c8558de5848884c8d1294a091712514935cc30d74ec295071728584389f16e36c504b91ce6288881f4bd304178b72822b44c86191a16e68830d0f29432c810c317c2ad4f19e17a898988e219e5089197223a6e85b90523c354898b911e284658b31a25f8619b639c9b)))))
(br 98
(k 4 11 0x10d22221c92841a2645c5c8509b639c4a8d1)
(br 150
(k 7 23 0x16230c1a50523430c659ae47492852a323a429c831b611a718b310b23a33c718db1d24c4a10c30c32cc8e8831942cc8293b10e4344c8e332435c448c92f41363490b1ae294ad1721363547197e374738264d70cf1ae4c45f8bd26c658d511349442c8710b0de528448c614a8b86a9861ae30c6789f234ab)
(br 168
(br 198
(k 6 14 0x11324a30c5594d1ce35430ce91071d28890506a8a54745c9312266585f9c61ce2acdb0b320e5dc9d9131562b48b8c32223550b)
(k 8 28 0x26c2b4b325e4142b51112f23439d2b11124c294cb0c32766a8988e736c2b4e31d2162234538bf1923544d8b91b633d070c9222414558c312b48c748dd09b17283843a1638cb70b329e11a8983e94a504508ab0b31424d51d09491aa188e9ae222414710ab1264750b17723a8c86a8db186988418c314236c5e9192e4354bf1071c6648979ba39d7b0c32261bc74859a3228430d051564c46b8bf1ba2268e86a8b323a9586191332444c988b917e374710ad38c30cdb0c321a4648e91142c73ade1294449293d28247c91868ab245ca692f2564ec2cc468ab2162164ca3a23a5b8b911732c988e71071962dc5e9592224650513136c504e30ab0b720c468c90e239cc310b0db26c619aa186748dd6944644388c92526c5e93d29a434a08559ae1aa35d3118619635c7191f32a464b6a0a1ae2dc4f8d5119294588bd1c620d1d0e92e420e5999219238cbf1ba39d93))
(br 180
(k 7 21 0x26461814a3d98621cd120e23c6e8e31d236c2accb0a7162388528991ce414b30898fa1c4a10870fa568618dd2e42cc4684c4ad2ac6e8e71422e436ccb0e31ae3749f09f354494bf0bf1ce478828db17a2e467a0e4d8438a51ae2e498a321ce4642cccb19228426cdd1d21421d4b90b92f4284b113b1728389594a38cb70990b335c5588f16e4441a26b87130c5e8dd1723550b)
(k 8 21 0x44c6184c9660d1234b110e2265286a99627c234e315a36c30cab0e71b65c8719231665646b8d11424ac435130c34c420450a4a2fc5c8e71ba4d84c8a515627c9d91d10e2e46e8ad45c2846589b1ae344988b94644ec738a09563a46588d1aa1666491717a0ea2045e97217a888649861425885ca0e1867181f4b31c630ca52dc284928710931ecbb93b286464888dd17223c8983d95a24aa08d512541c8ba160d12463d8688dd2646a90711e3a42accb1b6286718618871ce5982f88d1d25084789f2e42544c8872b443c29c8d0ad28436c6591319e5589886b9562849f17223c5f8e71ba4d8648a519624a4d8d717236d190ab10e1a24a9170fa1ac469430d71a24989f12541c4094117223c6aa161d24ec988b91ba39c468b113e132529170a51bc14a4d8b325e1a4c30c342c2cc6586f2ac294e32dda5))))))))
(br 33
(k 7 31 0x52a364143493719e658e91ae11120a679361ae92849aa61ae94835ca526214c3e8a72b45e8b10a727c8684d96e16e33d0b0d7136598d50b738c294db0710cb2345b89b2463547198622e42c6a8e31b648c569131062846783d91e4c44689896e324650a71b635c658c32e424c4a49b1664d4658d722e33cbf09b22642cdd1ce04521c6e8b30a532c678e71b61966186283b1663746d93638cab)
(br 177
(br 186
(k 6 19 0x474494cf1d247c868d522e19e888c516e35c32d050cf1ae9193b0b742c7386b9c61726d81bca720a27c5586899e2dc648e91c639cc3)
(br 198
(k 6 22 0x9b19e14133ccb17a45c918d10ab2dc628dd0b73a426c55a1a17a598659ae1ba35d050ab09b2fc6b92f0f69d82fcd52e42dd0b11338c7384c9b606529c5888796e48c4f8b31aa2ac648e31d239cc3)
(br 204
(k 6 21 0x2ac474cb2623548b87d13e29c46444c9b2fc27d431131964184d90d18a9d855a4617e5986a97219e6b8498d742c44ce31ce22e6d8539051ae234658ab1b61562044693e33c648e31d239cc3)
(br 168
(k 7 21 0x19620a6191323a14a558479a231430cb922e4c46e8e90829ae2e498a323540f66191316650c65a1a22e2ccbf0cf166958e70c338c414619b61a230c628e916636c4dcd7262156474a6a5218636d0d08f1f46a8558b71865c8e31131c64a4858c33242acdd11916638c6597e39db7)
(k 8 23 0xcb0cb1bc344cf1ae2cc4c8658fa1ae539172762dc738648d71434348b8e720a3a4c30b71ce2fc33ccb4ac444e311936c29c8b87d24a204569190cf20a4d8b691a2845c8d11c435c738829863a50b08997e2a6658e91a238c9d85fa2e35c2acc3172192868869ba39c32c61a0a1862cc738cb1d238c5c9191c430cdb09310d30c55a16db8a19131d237445cbf11926c828e71590fa6144dd352862fc8c99610550c9d8e71963a48c8e210530c5b8e742c2cc5c8cb1ce45c4da56226718db6ac26c48cab1ce36c5398a0cb264928711ae3445b8678d70cf32c9b1661f42ac2946499635d1914131432d431aa45c12645c68a262ac598cb2fc1366a97216e858899c639c53cdb0b711a32c858d710d0ae828ab19238c748e730da5)))))
(br 237
(br 186
(k 6 18 0x6789315626c5b83e9663547185e9ae14232d0d1ba23a3546b8b31c632cbf10d1aa5c8598cb4142ac5ba1639c6d88983795648c9d8d71aa3a45c8d11c639cc3)
(br 168
(k 8 23 0x1564745988e9964ec7490d0cb4442ac40a462e46a865a0a126858e70a720a33ca98b727635c415230d727c649171d239cc30c338c45c619b616144c6786b9962cc829231d219688865a1a4c45c8c51aa26248c9d8872565b86b8ab42c18a889c639c414db06314d414949432c24bc6a90b22254c435170d727c648e91c636c73986cc88992516632c7488e94a41c869111614ec5c8d520a156858899c639c45cdb0d716620c438b717254c4f8db22e21a689411923a4718e730d8d1370c3414415612523145c8dd0b93a4464ab0b9142554568a71322ac8c8bd4945f850cc327644c599112322ac5f92b08d32d0d1ce186284db1071b66a85f92338d7b)
(k 8 29 0x8f20a658b30ca54c4090d1aa11d33cab0d738c628838e310e1bc628d10be5b86b8cb4c42ac9f12b2c241c8c94322e2cc718cb2fc44c55a761aa5c86b8ab42c738469b60ca1ae4185b91a504528811d22e46a86595638c17d130cb3247398620a33c414cb2a6204868d50cf2ac29c5089f15632cbf0d52e41422ccbf1ae32c678e21ae9d8c50b30994ac528872dc24d0b1ce20e7188b9b614e2c45b95317248c6a9171d236c5989499211a44cab1c639cc36941f48e8d11322f49786f13e234919351ae1366788714a4148885984951d44ccb0d52e42fc658d724a988c50ab09b4acb70bf4ec2ad0b1ce20e282889c622e6d82b89b8ca2046a8b910d2ac2ccb71c61ae38d2310d196648e730d8d)))
(br 95
(k 4 11 0x4644d91719e494348d71c63445c8e7)
(br 168
(k 6 19 0x30c9a865a2636c74892a7a38c3a471a521b630d0d0891d238c4f91a2da434d710d28435c94881156435050cb2268c823ccf111434838d71c63551d0db4c441c719921d26e8e7)
(k 8 25 0xdb1c615a438a716e156234c326250430ce921616e42cb906aa1a2846503e8de284d711150c35c718a115a2348b8e916632c679061ae5649d9072824750513510d2dc4690b19e38cc91ce13642c739ba23a13e618749424c41d4b92161562cd1308d1dc30ca70a750c505170a12163e84690e0c3234508cf35c3a4598d7196284718cf20c2644a4a095930c8ea0a10d2dc9a90b1c6648e7117375a50444cf32c5b9231c62846d8b30a115a2cc989432261947d2823a42acb908d1426b8838619ae8586b8cb1aa3a4718cf20c2ac618cf2164d4719920a54a4a0959414738958e926e47c4f94322639cdd5a45b42949b1ae44ca188f17211e859311ba39cd10d5102186649051a2374738e22226284786f21a3245e8e918a2b42994114e2cc3e93117236d19))))))))))))
(br 87
(br 78
(br 171
(br 115
(k 1 0 0x0)
(br 162
(k 7 35 0x2cd071366793126a31c3788d25e29c8f8c52262e4444bf11e3449588594217a528345112c4869171ba20e828c90992ac4acb70bd18a45c12cbf0b24ec9a94f21632455899111584ac9292822044a8b127a5341ecd125e29c828b730c41cd511915674867943186294b89372e63a4a48a49125348693112544c4d4d11132cc839962223148390538c294db)
(br 180
(k 7 21 0x19e65850a0e1aa898899562868b8c9172374474d70d523444ca1a1a2be828888888e23546591d20a234c30a113b32cb69b626a718b69d221e2c2838bf0a70cb474c313e2942f49321a14a898619a226c33cd711d414508b946453c27cc318e23433cd721e4145588f142434648b91d23550b11d1422aca491128624cac90b24633c5c8e31ba3a4b703897117a888e315627a748590dd2dc1a54111e2e4508c90c324a4d4cb15a344c5)
(br 174
(k 7 26 0x8c8b316135c4744751133c86888962414648344345251328884997e17e378950963244693d26e4145392f18a618a1a561325589590b2dc4c48995a0bf41cd508ca3a534678529354c49d841a0e50c2ac999ae14343c86966166898d132c256678529962cc559d224a3149a9c61722346589b0f62ccdb)
(br 192
(k 7 26 0x20a2cc838bf22e4f4868d517208345ccb12530c53ce90d12324351111138c6d86b8b72324152315310724c619231c63145b8e94ec53c9792b2a61ec4d90729a4a4918db47c464ac93b21a5949e92944c2349a9ad33a4ac7491927a434284db4c430c9790d27a324408ab22e4a44d8bf14e26a6595911e264a49410c310b2cc658c92564c42351325e414224ab29a2883e9aa21a588928c19aa5086796e22e284e94743a4dd)
(br 210
(k 7 20 0xbf0b134442cd719641442c99a0e0f65592b0b12e419ea7a2e1ae918879b638c444e90b343416e42c9aa4a45c5293d2523a486a760b31c68896527a324508b11d2435131351aa246a693d20e3a44646d935444324c50b143436c8880aada4345f95a98883826d314947490521a24aa49192524d4ca97d312252b293d0d51d242c839191864145894d504434990b68e94c45b5592826248c96526a88a3a2263a4dd)
(k 8 34 0x19d1a28c832ca54a45c85ba0a494252344b8afa4d482b2a1668685ca9a29a4d48996114a2f51110d3744642852527a6446e90d2aa294349711623445c94d1d2b68838e330a6d4ca8b52465ac958d72266b4ce888ada5c4948d11623a4a490d142324525051ba234528b90d718a6b4c2a821bab28628e320a9aab22e2464172928815045892b1d22fa9e86aa46246a48629191d2c283e94a2251d11f046ada8884da9a2da928a12aa674a193513533a1aa8e95527a464565411255e41c638a9a1964da1e2466d90d0e937531)))))))
(br 201
(br 174
(k 8 30 0x42c8999e1ac9d9290b526c4748310b414868b918a136468a122e374445232622c45f8c91112ac5b8e703d953344434b526e39c539051920d65f8ab11a3145b986117444a699b20e614465050fa6a4ca840a52232528239a252420a9da822e42045ad7118928488a3a186464629434c43248b97e1426b99620e474928ab26a294ac86197e48c858933542629d8c31ce24c5e8b90e726c599b611a314558dd20a2666d9c613229c958b509653c588b311d41c0ed110cf2848b8d52b242c5b850956374e9)
(br 180
(br 98
(k 6 22 0xb521e8898642c444b71563745f85f97a3a44445ba86262c28618b746418644ab21ba30c5f8821965c8a1089a22648558c9434688e7)
(k 8 44 0x444988a12462c42fc9311d0ca1a4828a1266324958bf21a4c4ac86f22621c32d171722c45e89913e4bc8393b09642c498dd2463183451123a16a348a11324ec4f8c92162c45e9231ba3d830d1923e5ac8b925111344a78650d24ec898d713217c9785a8ee222265051722fc5392b17a27c465070c31bc91883a1628430cb111e374710bf22e4f4a1959119216899232762329a8a71424aca689921a35c2592f1723742cd0705fa224987239c12a1c4829966a8988b3106748264cb1ba3a46b9560c3164388989d25348690711e5045887497a3541a4cf10d284ac8e707120e5f9232161966b893234494e30ab0e2284db0d516627c6d8e71c6568888659aa36c5985f17e2c46e81f4cb33c19e389a21b6568e726c41c3d94d2b22b49d8e31ba24c919432163a432cb90a530cb7))
(br 192
(k 8 27 0x286324cb0cb26c4148f0cb264498889b61b68f86da5e132918889051b624c9192f2824688891d0db47c9b8a525e24c918bf3544944451321a4745f86591d3544949925e36c648a71ce48c4d505123344c31251327185991f1c62fc6e8db21a0e47395a262748a1a0e22e47489889a624945995515333c47852a0a0c332d1f0c32f432d2b1ae4bc5c88b9d2166838659362b430d0d0ad24c2b5234640c63a482a3a2f47386f2b2434a78b91ba38c284ab13624c919431865b8898e92c21c4a194125647c978618712e2524a096127a1649596a111225170b34644950d07b2dc2d5071722844c4b0917041504509923446e8e73142d44d8d12b62cc5c5370b524655855a4a21c4bcc322e3550b)
(br 210
(k 8 37 0x24c0892cd1123233c9491724621e6893b216618a51622544d88d20a324538a117235c6e859a0e2269586b89b23c30cbf0992ac7384d8ab2dc26cad0ab354534a1843a223445f87d25645c4c88e95529a4d4cf10d2dc4755b0cf2cc2fd0714d2c2828b901da32528538bf12945c82ae626a444d508894d2764c43a935156318a11aa2264d84da0e26462a4a11a584988a198a26c890a12326b9960a718c5287b1362cc739b6063246889070d544c2f46b14a1f4a092b20a2226d9c61964ac8388d1422ac8b8d52b20765990b16e374e9)
(k 7 22 0x5b95619e2ace914e2b45c8d10d724c6a8c91ba2168289197e39c2225a9051ae4c46885317e2847396618a2dcaa92927a4946894d06b2fc4a92f20a42c448ab14e20a4c8d530c5048e831451494104e929241c869610a5414464bc971262584a08678a55351116d2844948689b25254caa899276688b90712326b99618a41c6e90511a7182888d2762e4598c30e239cdb)))))
(br 36
(br 162
(k 8 34 0x41ca791f0fa504508b9256474928d529a2949a92f1324142650b10b2dc678ad14e3a46e85fa1a069082678d71111444d8c51721ae828bf21a284b308c87b33c2cd253447384c56d0722943293519239c8e9292b24648b94d21a084b088125e504588598f629a314be94126a688ab20a42c2e8a71322dcc308c96a119444c316e16a6a86aa0e19e648bf1132841ed0d171414444828992cc1c433d192c22c244971252415171191d2224a50b50a5464d110535ccb0bd16e314929c60f630cdb)
(br 204
(k 8 28 0x20e1668890d22e106638a114e2e42ccbd18a2346e823cbd2fc528469324146481bc710f65542fcc529a584438b112a204a088914e13268986192958e70dd2ac26c374ab2dc568919aa11a26c599b62262466290720a15a5b8dd38c2221d42ea620fa348d11022c253d5b07b43433cb716f41c30c3a88d4dc494ab08d26433c3d9662845f8285192b664892935051474d50812241a5050318d14644494a1862acdb1726584186f18a18ca78b31622ac5a8b7142374e9)
(br 195
(k 7 27 0x88867882986598989ae2545f8a71723246e8a12762224c86b91a4ac738ab16e3145845b93616239c8f15a3542cc444b51ba2ace9088a2647c6251d20a2cc4c88e94e2244448998622292850d1120c688469422228688291116e33c629922fc47433d1345c6b996051314889c611a26cdb)
(br 189
(k 7 23 0xb30b305fa626190523a41d1114a174648e716e2225587391e2621f45b83ea6618682867966222a18444b544c5857315b45c1f43446316e52888a4a1865f89295619e6b99617e0e2988a525e4ac1c4d111e614a68b91ae2ac930c920a1bc448ab16e374469322b447432d2511a41453893186534ac8a524642c144bf35432c1ec7122226c599b611a2ac6e9251b635c41cc538c4a41f4cf1625045e8cb16a2e4628b7156374e9)
(k 8 27 0x928d126a434b893125258458867a222225f8a51922ac5b8e70b693150c0d91310e5049a85d0f64ec858ab0d64dc5388d18a618858b316e2349915a15a6a89888c99e194444c305120cb088c99229c4443d90223a8b86197e24a5588ca0a14e23252a522624752b0cf2625085f9193445854932c2e44d8711962ccdb16d16e374928c538c41c41c7b2762e44eccb16e374559d222215a1eccf0b53a4948a1162354af9171563146e8559ae434649051ce2dc2ccb094d2824a48290d276344af92f18a29c2cc9916e61850c97a62262678c92322dc829851d24ac4c50d0b392f4455b11319e8b82dd1918a838b91ae658bf97731e57c9794f2521626b93710e3550b1412263745891138c444ac8e736dab)))))
(br 231
(br 109
(k 4 7 0x14332c32cc317238c598e7)
(k 8 29 0x499a223c5389f25e2e48e8bd22e374628c915618a5b864a1a15641cbf1073541063e8a511a2244c8b117a45c2988f14e3745a8b918a7486ba0a0238752b224a85a22294cf12a0d1444930a60e21f4631492644d83d8444cf224bd11e2e4444e918a2fc868a12cc73818a598bf13534412c2d8878f627c2ba8617eb68224b307134450cbf46450c4703d98a468ab14342c2cd3709d8f69782d4b32641f4954445385316e354c30870ea2ac314618f62048693d15a112928a12562642cc6320e28a41d411113a44d8619532dca4841c7b3549483e83893505d1028c96a43c648ab0a12349d8b707d26c445052e26786791920e44ca78bf3445c8224b683917e4943aa223244788715626c4442294120e2ac5391a2226a89aa923a40f68890d24a2fcad4c408d01d112521d2188468a24d44c8c91560848282e912344a507b28244c4185335ccb11d0814949a86281f97e88889a56414e3))
(br 162
(k 8 35 0x410ba41511132204cf136254378389ae2342988f1112f45383889b2525688e94245c414b121a2e4628498b32fc648ab0932dc738898bf22e5348692f2822c4408d110e1111c46892f23e21c5886f11a3247b12a42c5590514e264c30b717e6a8224c303324a4088715620a4d8c5132234a484c88958433c445254c42225a9732520ec298ab20a534b70630768385a9a22942d42d51114a4c46289b1323e85b859102314a099223a5086197e20e284b983ea0a6a9962862844d8b936c6e85b8c524a4149a8dd38c0de20511156374e9)
(br 180
(k 8 44 0x7b0d10bf9431c43e83890242cc307e434b592f20e26c3a86916221c4a833cb312a554a688721a204589072d434493444528d707b2f42cc99107414468c914229c2c4b91ba2163445991e20a46452a5618645c9d8a11022242b86f1ba0fc588c90b341cbf1ce1ba558628931865b89484fa22568619aa23216e88864a921a416e88a4a192b98ab22e4a41743488c9022346494d1324744747111d284b8888925344cf07d2321a44d9251a24485091115a4d492869354186888c52864d426e61a324a4e09732c22869289a9aa19e5688ea7a19286a621122326894a20a294989ae2e4cb0d516650c638c31726d85688898a4d46e84aa0a294e306f22e194928a111233c4c852966112558b516e374e9)
(br 174
(k 8 35 0x13150d1111e2c45c92b1322f45683e9aa4bc8b9411ae41c9b85ca0a47437816288a62468319d2222868919b61b65082b64a43e89530c5fa2248c528929a223c568d720e0cb30c9294322e6785f97a1962cd05105194378a11728c84643548d2866599239c2242887b2ac2e2598ad1ae246498e90c3414508bd11a2ac738c942c6e86e9c60fa2843892929a5644f89321633c479231c62b46e86f1723a4b70a1262104b08bd1ce434648d13141f45091922624c448bd2162c43784997e48c628b91660f66d8679a239c6e86d94e2b49b)
(br 192
(k 8 26 0x1a235c494e914e45c5c8b7156314868c912515a41cbf1ba1aa8288e849a222644f8a517a5849b89b0b523a6b8b910b414628bf21a284b310723e4ac33d1922e23420d051192cc324c521a14a33c58c7b29e5b8288d514245c1ec711a22cc5309b1d24486791750c5c88896523a4f49595330a4ecb088cad63a433cb320e434315251a28982991335ccb1ce23a166554b096519e5dc8b94d1921664ed37083345111195043155909a9962628c88d14a948e710d41450c9f07148c2b66594d2dc2dd0b0a53544c98616e2226285aa0e4ac6e90538c30c5c8b32da39cdb)
(k 8 30 0xbd15a0b31c433c9b13e8888d14e3145c8a117e2225892b08d26442d0d22e2228285891e20a528c915614a5b8e709a8c93149297d17a414aa93d29a4a4ac94114a1a45888125e21e6889511229c2cc9930c30cd5061a863144c88f0ee26c445190ae112439850c32aca79131310a20b4b989929e2255b16e2768385696d24a3248e8a11021a4cf11d0834444c96626241c6789b1123147d1954142048891d354344a517221a494d732c48c558c31ce414528bd1722ccdb1ba0e217e9890720a2543e8a114a374e30419021c4598a11620fa5a8b7156374e9)))))))))
(br 54
(br 150
(br 171
(k 6 21 0x568b31171c445c8c97e2dc284cb1024a433cd12461a2585250dd20ea08918d54c42f441ccf35c44cc310b1861925988c99e4751107109630c598cb3a47386b8a6996828469c621a444db)
(br 201
(k 7 21 0x91864a223448c89316e11a474a98d52046b90b1612841ae8e8d12624786a9d225e444629561d29482acd52165c8749ba13b32c6b8d1232284948b71ba2fd0d1ce1664aca68d724642c8e8c34144445692538c2845e8a51322b4db)
(br 231
(k 7 24 0x17a3886599e2fc928db0dd1ae32c99067996558e71051962fc5598638c17e898c319e4d4719aa1ba74848cb914238c678c325e50c6e8e720a3242c5352221725e8388559864c8a50c31ce858e918c1326793109941c5e98910223ca69291aa2527486d8e95043a48b8c31122f51116d38c8d0bf13642c6e8e72b441c9591d12538cac8dd2462c4748c30a13442acb92165b86588c86f444509251d23444a8ad0fa2e4c5)
(k 8 25 0x8585ea262268c93122e374468d7113474284989291ba504ab0c54442acb71ce11a12a6a8b730c1366ba0a24a444569c6262444569b614a2848b8ab2262fc3e886a0a132284c91194741c489119494628d7172658928c32322cc659d214a2dc688ad172106858c51ae19426ca121a0ea598839922fc6e86a9112ac73855a0a22247450ccf2b62cc6a89da62224558e911149444d0d17235ccb0c50c52545890b1322dc5e8e930c37414c8d38c2e4db61c4ec928d11ba35c534ab25e4a4888b70713a444d0d10d4147389290d2862223251320e35c6a8b92626587490d1ce494b30d124a4348e8e720a2fc6a8e930c494619c62622e4db5bc2843a4a70d6434628a517248c444d11ae42c599050993246e86a97e2dc738918dd2ac1424091d10531c5855b0ca14a478d521a2cc325311122e45f8ab1ae494cb0c50c5234868bf14a2ac7390530c2344154f26a7185c8e736d7b))))
(br 168
(br 96
(k 7 25 0x11120a1d25e8a516e3148586295a20aa988d2921564144953d2faa08648fa16d444e31255844dc9e96108f35c89a3220a4644686917a408929aa24a38c5f8e911a9486a9722da988658d720a36c4693b2623a4719115346a46d894a0a35442cb916235c989191422fd0d11324a4bc4f48293526226c9299630c284ab1aa2e47385596e196888e347439cdd)
(br 201
(k 7 27 0x1d22e42ccd70e92dc35cab0d7314498859a2354648dd1252fc3a51709d96e868558b341435d310c52264f45b84c9a22fc988e930c4ec45d0d2aa2668c89dac250ca78e922633c44cab1134d44352b0cf4944354913b33654d371a9125474d511d24a204a6b2a0c34345f0d52b429a6a97220e988a19ae6583e8b517a314a08bf256374e31ce1564345c88694239cdb)
(k 8 32 0x2f426c9920e44441483a1a21a5b88f08f3a430cd51052ac464b912f1562e51d1ba39c2b4838d52fc2c24091123223c559352ee14c748d515a2aa86855ab620a4348e9861861aa67a4a20a6b88e91226a9884790d262598b932c22241439023314958bf282374e313116632c508b91ce6d8838a51424dc6495913e2c45e889a3224c4bc8b9563446e94d11d2cc464e90cf16f3a5111113142fd0d0a9a3a4346a89b19e534ac8529563744996e27a20e8f93526e4c4498bf25e3445e8dd13e53474a762263a52911d35c2345b8d5232224558cf17a24ca69591ba8288988894333c5b8b348c3446b8b317243426cb722e1aa4986311a32435cab42c7385f89290d0be6589f24621a59865a0a4bc32cd10d142c29cc516e3a4c313d25244c889411ba718659311c62cc464b919e1ec618e736dcf)))
(br 180
(br 96
(k 7 23 0x1a20c6464cb1d237429505172494868d50b948c35c678d124c3246ba520cb26c26ccf2ac32c5086599e2ac499231d24684d51d24643c8f9170ea5348394311a46450c659925f8e714f15a284498b336c474af9c614e2cc688951aa38c4f8e91566182f4d710f3448291919e2845c8ab1ce3a50b125222234c514f1564f48b91923a20c918dd0ab2e4748c323e38cb7)
(br 171
(k 7 27 0x111092a2636c7393645c618e311a1b6658a1ac223a83888a5e41447c9291d534b28829115547498911d29ea084d9492629e86a856a1a38c435114a420a658d71d2374719114d42cc9b86b996584869292462e49891346420e599292325c4888bd0d733c33cd11ce132619350cf54c8b8409d23550b0a49964f4a091f2164acc88b12c2444498ad0833a49d8c31ba38cb71411114d48692b262324598d118632c749191ce2e4c5)
(br 201
(k 8 24 0x17245c2cccf1aa3745585597e156868d10b122241c599361d22fd3b067a2631c62a4624a4448689f25e45c9594f50c37455a5223a4988e9ae19e828e70dd2dc0e2888d118a2fc558b71aa3a4c311316e2b4475491114c4449351533a4294828cf46425450919494104444ad12a23a988a126c26c414b72562228990d0e24c4448fa1d25c85b98a35ccb11d24a4d4889c613741c7388e99e1a28884c96e16e3785b9561662ad2f088966618d51073a43a51742c32c5c8a12222b4db)
(k 8 32 0x9aa3a16a749412622c4648bd1a219e598dd20a286868b929e5649d8bf1ae2b24449a9262229186786a9d28585fa5239c2648589f14a15c5e8a72b2504948d517e3a4c30a136c444e311119638c6e961172354ab12f1324a45e94d2d60f6889071c622e5f8989d20d24c4d523432c2651d14e374918b91232fc5e8b31ae2848c8d113e2c44149d9b61ae858e726c11e658419d238c2acbd0e34440a66591a2223d86f0a51562f4568dd17243833ccb26c38c55ac21d2494559052523753b1115644f8b112648c618958c334426d0b2dc16e30c71a2239c6e888a1a4f4689191d22e4c5))))
(br 210
(br 96
(k 7 22 0x2cc6b8cf15614a23c4d99611932c929591ae33c598a21923e8d50cb25e27c919051ae375430d11ae2cc930cb19e3a48d07d20e1d43551d1a21bc408cb11a46429cc92fc73843c8ca4a6d89294138c444c5049a26192658cf246444748c51ce29e6d89f2768b84c8b31a2354354951c62ac4f8e930c2e46e8839d238c8c96e0de344418cf0c6314558b31ce1a2618949d22822f4a691d48d0b)
(br 171
(k 7 23 0x2464d9aa8985ea32444978ab123286678af8ab4ec2fc8d26a13e628679411723146894f42c50c6e96e1132ac8e93135c12a2946a9062348892913227ce91ce1322345b8d526a3a4c306ba1630d0510d09945c6a96d20a644688c1905266a796117214a9d867a8623a898b310530c6b8e932c31488862abe4d45b9c614226a879052da39cdb)
(br 201
(k 8 27 0x918bd1412ac528a11924bc948dd0dd2dc4c91115a20e678a707b0b54ace90c519e6b826d1346435c931133442ad051ce21a294494a117a314748d70a1344988b917e39cb30c91a2294628951622049d93d2522345392f17e504988ab10d3545b8e930c5345052526a4ac9e9050b74644ac7d1253a40a2355114c429e82a9222e0ec52898a6a26c5f87d1aa2dc5f44688921a5348108d13288a3a1d25c8d732c444628b71ba2fc829c61c62469d8c716633c5c8c323239cdb)
(k 8 24 0x8c9661aa678688bf30c6e8618b34343753b11916691844d2328e5044f8d11022644790d1423749b1ae1868284d9560c3444c50d51863a48d1ce21a3744ace920a47c689192dc23aa08c9262314a18e90a52e2888ad12b4d44c51312526abc88e8cf26ab2864ac22324d452aaa1929e88e9251724351714927a4ed0510535ccb0c50c541c5b8dd20a718838d11664349d8d51952b4628b91ce2a65b8598e916e39d4f42c32c9d8e317a33c598b923239cdb))))
(br 171
(k 8 25 0x1b64d447438a2e2e4948d11ba2867490721a35c235051261ce89874a2218639c658d6222434658db2cc19e44ccb1d23445688e8f627c5e8bf246166498899ae434829311728c8468cb21a558658e91ae48caf9134ec4d4e311f21a4146e86aa0e0bf354b096527a4dc598bd44c43495a521668885fa321966b8e726c3a46e8932762ac918c31c65b87185a8bd26a889491d24646e90d27a2e47398a2320d72ad590b31568e91115a10733c8314a166688d51721365b8e922e39c44c749861ae4948c913282474a78c324d0b)
(br 201
(k 8 33 0x1d21d23244388319e255191a218ea18659aa56412a59a162325c8658e92843a53b0cb4c450d0d0b54a46b82ccc71ae20c9311936c1666b8cb2764449aa0a1422ccbf1ba39c5352314316a42c5389324639c1c4bf14a2b24f8e930c414348c138c38c6e8a119621c4a86e932354ab0bf196444508889d241c918e31b61b635c98a321d2858a6a82468608892622543888113e2f4588a1172374494869192fc524658ad2642acb596120e464a189353c41c6ea8211e598a71231554c45c9b6226494858cb34420432c7b1b64dc498b313e3e8e726c2866591115a48c718dd0cb3a453cd10e330c32c53ca5464b70bd12512a889652923a48c8d11254346e93d1ce2e4c5)
(br 96
(k 8 29 0x32c1c447a3a4446e8b921a14cac8bf09f2cc738d510d1f42352924a142414db1351b64c854cbf276234569351b639c6e9261ba46459a4621a2846d8dd172558899c626a464114db21a4a45c89320e2b44f88e96223a828bd1ba196538d70db2cc9b1111ce6284691923a374738e91b62e49d88898a8b86789b21a314d10bd0ca29c4a911282344948e31d2618628dd18638c8c96e1421368786b96a2ac738c917a17a5986898624ab09051d21a22cc3791d1728c85e91d5050b)
(br 36
(k 8 28 0x143434c311d354a69072522b45c868926222748d715b2fc508e71ba18691861a0a18647c8394f0fa224568a117a2fc748d7226132928e71725983888d36c3248e83d99e27c5e88896624c494d124623a5f90d09635c8293117236d190dd38c2541a44c996444648d52c22fc5c956312354a49592c22cc948931b614a4c86595a25e2594d24638c748528951a23a47192917a565111493124bca096527a48cb087b4ed5f086a2650cb09191a22cc678db222414414d710d1aa4748299637436c6a90713e5694d1ce4d83e840a32284568dd1261ba718e916248c6189e9a220e8696e2620e2888590fa2b45e8c91422e4738d13141426b92513533c8884d96e14a6188c9111c42526895a18a35cab1aa1425b4e91192e42e46b8894750b)
(k 8 26 0x898d517210247444c8f20a5846a87d2861aa9886aa1a2e4cb0cb2fc9489292f29a294a793b11a4985088691a5586e8d548c33caf96115a444a188f14932c8291929a2cc4f9362762cc464b919e414db1ce1a22f4989ae1422d4b094d20e35c588d517a718538cb14a33ca69231122625989897e54c2fd290bf15c1dcab1a238c749862da4f4868a0ad650c38d2520e2f4568e917239c6898a19e162328689863a4478931aa2ac2ccb91ce8585c8a115638c6a8418fa2225347188214a288718cb1c43784c8a515643871ac20e23d89283b0a118c8b94d4ec918930c530c38c9f1070714ac5092326c4346e8e956438cb108f136688bf94f42cb7)))))))))
(br 42
(br 171
(br 150
(br 195
(k 6 18 0x508b119216e8e8ab2562cc495230d75042dca7a22156748589a21a28286893d2323a4c31611d24c4a194d26a3448299616e7189190d20a6d8e7)
(k 8 27 0x85a3a44c8b93b2564a4a18ad08344455855a4a1928689a8cf3545b8559d2216828598cf29a41c989962aa132928e927a4d4c31ce2d66d86b85599e3a46e91914e2fc4ad4f0b73443a51720a16633c8393132c2fc20d131d24d4c31ce22232cdb73c494e308997e49457cd517224a6b8ad30618a5b93529e33c3e8dd0a13a426ca08e92644aca70a11d2494868412cc33cd11ce29a4645b8d51d2414c30e92323449294d2626585b9c611a414739b6d28264d719e3a4444bf2861364451314e172434929662e24a441494ac24c49299613132c589a217e32c3a4ab25e2cc3285f20a354499862224d4e30a136c73b2619e1266491d1624c4a0923222414444c313b3a428461a4a25626c658b32fc42c6b90d2523a4ab1c636c464988e91b650435cab2161963a4c31c6468899ba39d7b))
(br 162
(br 192
(k 6 27 0x11d11d354558a1a32444628d116232448d1f25e4d49e9311194a44952b09945c465050ab43448cb71ce17e2dc6a93d2526188c9252924c48399626e39cdb08d17a534e31ba1671dce9)
(k 8 24 0x23223a928d52224348b88696e3a48288290715a5f48699639c22e9194d23a2f45993d1d26189190720a7183b8e336c2646491113624a5f8ab25e3549490d22e2dc749050a711a2dc9a90530c464868b31d241ccb12320e414e31ce22e39cdb70c2a6858b31864dc8f9131aa4c48c859a0e22e4a49890732c2ace90a136c42c6194d19e41c6d8e923a345110e93744d48990538c2fc598859ae41c4d94916e4c4828989564a42ace929a2266e889a1a20a584a493120e3a4cb0b3226414e31b639dc35ec33c20cc70b344c5592f1ae4d49e93125237435d0d16e4ac5e4e90d7414688464d11d23145598624a1868c93120e5847499624641c829c62226d8e76ac44c4750b2324d4978b12223a45b885a1a324465051ba45c444929432fc688689311d25348393b32c738888e916e32cb09291a23549e94d20a618888e736c16e8890538d87))
(br 180
(k 8 25 0x450cb3248c8cf0c944432d371ae39c4650513d30c5654d0e72329284c48ea3218289a5250408930d1919e414888ad1622f4868e7192374a68e223a374658e94ec2348ca4638c29e658e31ba3a4b7061a2648c978c921a39cb30e723e246829b62f25f4888712465646489f1ae24c4d8e71b64dc44cdd166a186588ea322c4888d11ae414718dd4d4474225111921bc928d123229c618b912a39c5e98a21a4a4738c91622944693520a464464bd1aa136888e912529250439c618bd3147493525235c828b14750b)
(br 210
(k 8 34 0x414bc9352fa584b69252aa5c4a08c92923543e8ad1b615630c6d95343c4650b16620a839230c31b64155911a38c748838e94444d4aca9a1b642cc291919641c5994d4342348894326a2c474886a3213e9e89a9c6192628d14c4262869071b630c918b69c624a6293d0db45c7486596e9d886861ada2f49899d11a4644352907d2522cc648a111a5c41754914a2f4688b126ebe888aca22e9ea26292494435311325044d4d52562628986aa162dc234e911927a26c6a8ab26a2fc468448ba2dc2dcc51d26085b8c31d28886b83899e3545b8cb0633a4a10e92c51d1ce226106748e320a344dd)
(k 7 32 0x4748897d2c22f4628b92864bca088ea4623a748ad2aa5349e92919e3743142ccc943444486851282534838cf4944ac7496e18a6b93520a31e19e598c91262c46a8b90d72ac888c521a23a5b9170b33a50b1ce15a19e599a21a22cc24cbf18a2ac4c8d51d24a4c3135117464988a12922326488ba1a1425b8b313b22e4c4bc9551d254ccf0a519e5350514941c30cd132c48c6e907166414e30a719626c5094316639cdb)))))
(br 96
(br 168
(k 7 31 0x156829252221f45089e9a214c5384d9320ae204c911e6589f12619e8590d18a2e4444b71623541962348c93d2826545896d2545284393227c558932b2354c302ba1a2846b8bf26a4bc9183b11e2e4329660ae5684697a39c4345091f1962cc5c9b627a2fc4a8c5156718949d217e39cdd)
(br 180
(k 7 34 0xa11125b48889521a264a089f23e294949172164145c8b116e3446294d1ae464678e711907d344868d5156618828d52224684a4c326a0ca8c88294e4c45f8c9142132b08c717223c4c4ab03ea524649b292314cb0a511a568bd06f119234354a136c44c889071565049592917a7180ee55a3a7484748b95621cdd)
(k 8 29 0x8e9292da898889962b4468509922c45e8dd09f43426d050cf13220e928d148c24c658e22266b94116639c3449298626e24a344c3192354838b117a374a08b31cea188e9d214e254568bd10f12c838d10ca48c4f89b1262fc32cd71052cc4f48f09f4345ca321723a4b70b31862e46b8d514a3443288d15a2f4558949d24450b1170fa2247391131424a5b8ad11a314e30bd11a2b47189894f284db0b6a22226a7917132584a49410ca15a5e90716e42c949050ad2ca8c8a694e344354a0a4a10b24c5f8a70e226c2299d1122845689926236c6488d2aa5948c8fa15644c8c8528449966187d2da5845c8b71c6524414db26239d3d08798636c568c91422cc36c9b13e464858ab17e2dc6ba1a12a748c510719e2dc738ac986204be85ba761662b29aa165343146b862a0ea0838a52142748469c617e315110812f44d4d547439c284ab375a5)))
(br 201
(br 150
(k 7 20 0x2ac48c55a2618a74885a4a1566b86ea861ae498a708f172434b30b7344224568c512a12a748710e9284538a1a4a1565f852a3221a8285b972262688509ae658e7062a224748c8e90be24c859051aa4344f8659666185b8b31aa60c9a92b28230c929c61ce38cdb)
(br 168
(k 7 19 0x10b2523445f8929662e44790d20a2165b8d50931663444a8991aa618e70bea22494a789d94e464c185353b43444d2b0a12a64448c88f2524344cd051668e8b911335c4d53110d0a54449b91919223c988b95b4cb1051726d88891d0e24a48992b17a7185b9ba24a29a94919142374e9)
(br 180
(k 7 30 0x1d22b4468d71a2314b08b92322325e8b126216a8891712611e8285ea46226948888a73542ccc91ba166868918b32fc7384d96e11e2169283da22354748992ac33c33c408b91569489496e3541c54919228441c92a62534614475171aa2e4e9117434cb11108932c60c9513e2acac86391a48c858b12824bc5e8b718a0ca538b31aa18e2ace930c3148888d26a4a46e90538c11a6a9051c639cdb)
(br 192
(k 8 23 0x31c2524d99e262468c517e45c86855a2220e31c6494d14a27c8b95319e9d84d8b31ba9a8d706a8ad1724a48c8d714731d1325e91863a0a39c3747496e16657cc197713e2dc9790d22e12c958e750c2646a9072864ec4087124c4dc31d1d09b4ec748b710d11aa18931ce0de2acd722e8584f8ab0ab3a44c8d10d62dc6a98610221e988a511224a898d120a524445070951a24f4cf0cf186324568a7464524b31192841f4625171aa749960994445e8b11425046292325641c6e90538c4c4719230ca39cdb)
(k 7 28 0x9a8d122217a264b3102294b088f17248c988b125245c49885a0a10b31cd51921668687496e16e6e8e70d51624448691922e3247388e9265f86b8b717e284b59230de5841ed111aa3a44c9560952fc2ace91a2434358b71aa618928ad20a314bc8a527a3a4132a6ac246423cd111d56c4450713b28441d491472925986a97220a6b84d9352864646488390e9899620e222628b7226374829c61962b44bca123239cdb)))))
(br 231
(br 150
(k 8 22 0x5b84d9ae2267489322e4145c8d119229c5f88890722614a8c840a3a0c6829730cf50c298e929215a654b8a6265886897a321a24c8b71aa3a44998621a6e8e7105083434478bf17239cb31331862cc929c614a2845c9231ce6d85f8d11ae4645692921a17e88886a0a20e374b71ce1323145b8d529a6189291920e53c8e8d12e2614b09492b635c355310cf4a4cb0cb186434db07116e30c929c622e374599073a5a50bf1563742ace920a35c858328e911e4345c96616e688445051921945f88f1722ac6a8889d21a2508839051668686a8e94c42dd2532c56c928d521a33c82867a321669185994a27c4994d30c4448392b24a718e70c317a2e4828e736d7b0d711133c748c51664646e8c914e2fc44d4f0d51d28b85b9a220a33c899071664ec6b9311d21429299639c48c658b336c53ce30950e21964c88d156494628b71c62f46a8e930d6f)
(br 162
(k 7 26 0x222898c517a2e4a092f16e20e858929ae4d435d2921a3248f8d10ab3741725e88999e8c86ba0a19e464828bf2cc7385b90d0931ec298a71563544c8b330c2e28e8838d52e2828c09054a4989351191428b8648cf23a434988a9a0e11a5286795a2626aa226586a856a32194739b624644c9e91d26a2f46e9c62161668c92f20e374e9)
(br 168
(k 7 17 0x8692f22641c3148687116e88824d0b2b4828838bf2cc2acd50a6902434948b71aa618e70cf1532046181eccf4a4478ab17214a6a883a1a2cc988c912f20e54c448a50d54c49485f4d533c54cb3474cb0a51964c4508cf1ce6d88894118a4ac5e8dd38c26a88919252374e9)
(br 180
(k 7 26 0x10b21a21a8892506ba266788596e47c6e856a3219e748678ab414264749610ae4145f88f21a598588b334424a949712aa2b4b691f2c226a4948ea222fc4a5051922e45994911141c474a104099e8c85990743424a6788691d354748a729e345310509026b99639c32c8c89e8bd2fc2ace9111354a08c5081344222448d14344f874966618a08afa4644c9a9291ba414e309b0c32345091919e39cdb)
(k 8 22 0x6b8b90538f65f92b25e31441cb709299e749371ba1ae868928c51ae374749561626886e9234143244c9492461ec748bf11e434b31ce1923547491119e19e9a833c814a46b85a83d9aa3a4b68a729e988679a22322cd0532c102678e911d2945e94d1252fc2fd232823445350d18a27c59986039444918bd12341c9492b1ba2cc829c61c653c6187b26250c8c8e736c494888cf10d42c5b8a51a247c6e86b8b718a8384348ba26a185fa3219e374e90cf4142f44148f172434b318514214a8c8cf0a5222948b911144c4456111d1aaad8829ae3444746a91320e2e4a19792c22b43550d26a5549ea62658e71532523145f88926e43c898498ca41433d110ae16e9185f9aa43447d4d13e2ccc30d519641c9a8b71ba414e30a70e332c5c8b314233c8c8e736da5)))))
(br 150
(k 8 25 0x9922233c6e85b8a62ac7486589b5842ad4124621a598829b619262859a160d21d440a4a17a3244f9074642224646d8d514d3105338c17e234cb126504559230a22c44f89a9c6294858829b618a648de10b264444cf16e494628b913e38c32ce91ce3e8648508db2344997d2ce4ec9a89b18a2c46b8bf24a3747394e106414598e73444444a8a51322aca094d24a38c5b8d51623a47386a8e9234c308d15648c5092510b5043e8c917e45c958dd29e26418e558cf3a4294a71ce1d239c869252cc414d11432323a49290d2922225b9910cf3445990532c2648c88c9962dc6a8e930c4449496d38c2e4b68a124a39c389b6c38558a71664ac9292f050a4a91883a821668f87492b45c4948e9111174ac930e734482873a1a19e1425989316e45c468ab1ae39d0b113071464509492622cc7485fa4a6585f91f24a354869411663a4c314f24a4d4e30ad132282508e736d6f)
(br 162
(k 7 25 0x14e2b467a262e4a092916e3142c4d723e156868bd0d532442d05232344738478ad17a39c6496616e2fc678a714a3544c8b330c4f48688ca0a24a8e9311aa5244a4b712521a5b42d4ad0ca4742b47d08d32412a6197e3551132c4dc464a11ce6d8dd0b72da3149e91d26a2f46e9c61862ac23c770de374e9)
(br 192
(k 7 32 0x4749285d2fc468992162b4a689521a2f4628b9282224958a525235c444cf10b4146e8254cf3a426d190cf11e434b311134473818d3113241c5b883a2614c2f8a528614a8b852a3229a4484c96634445c1c495113264468a11a22cccf08d18a2d4899193a4cb0928952d4748c90e22645e8b12823146890d13e2ccc3056a6a2dc628dd20a718878e321a2e45094323239cdb)
(br 213
(k 7 25 0x558930d733c6e8b711d19e748c90e946435d230711aa5f8888d61ec2c4d11234147388391d1d2494868e72cc222928e90cf46423d6d17e11a5594d0d526c33c71322584204c920e4346289a886ae25b8899a22e4828d732c32c528529a21a24c8b718a2cc6a88c8b53a4c30b70713149a8b1142718828b691a39cdb)
(br 219
(k 8 22 0xe90e94741c5491a237430d0d19d5e44751f2c210d30d4d16b1a29e8868ac9a2958538d11ba4ac71a522524348c97911a26a61888b3a1745251d12f564464bd1ba2f29e89491153448c689612222f48c8db5ac7496a25629a8e8db18a4447188d26a256748dd50422233c6b94117e4d4b52465548c8d116639c748db4c420c6192b166504718869292564ed13061a5e8f8a0a7a2865393116f3a44349e9b6a782b51123a28433d192821ce464db06f3a43a4dd45c2fc658c89563143890d252444644890a14c4568b31c6584284db1a229c2044a98639d25)
(br 225
(k 8 26 0xa18db20a23457d1109b5344c5231116244454125222239c828dd29a35c979261b6598888509b633c4a89f4943546592f1ba5588e9c62aa618889d219e45ca18929aa31c9493712626c6b8b317e2c4688bd19238c738749ba226919054d43249294115639c8297121a24c5892318611e6896e1121126489515a39c5c8bd31429c3288124a23c5e8870ea26c30cbf11d2844f90d17236d19083a3223aa095929a4d4748a08e926a929290951d2888619a23550b)
(k 8 29 0x4a9311d22ac9792b2523445c8d72464346e8b31c613e4d52508d284444db0434d52222645288d50ca693b1d21428e8749622f46e8c61b68f8a78dd4144d49892528235c5e8dd20a47c7190d1b6af882a0e15a474a79290cf4c4688a12c25249290527a27c6b90d17236d1906591933c5f8b920a2c4a089f17a35c5984799736c73936125129344868b91423a4cb162504ac8dd12648c618839c65b8568c92223444d8951ce1945c8bd3142668391124a3a4688c321a11e5592908f4dc5b8d542c2fc6186296e2e4538899a24144c85f9aa35c6e88590522283838a3213232461966112344314ab10d2845c8e712a928679111aa39c5b8bd2b44647390536c2045b8a12524d4589c608ea6236c2e96a4149e8bf0cf2b44c4951052649596d16d262b08b9192192628869252925b8678db4645b4868ad344474679171b6324a132c20c5283b9562d46e8b93a5c9)))))))))))
(br 96
(br 192
(k 7 25 0x16e7486399e2b49490d0b71d24f49b91f2624ac899722f4588d514e3246e89a89b28e3748f9072323249d87b1a21bc6297e1a2828859ae0c944c748c723e2ac2994320e4448290d24a20c6b8b918a658928899a22e48b8dd1aa47d231ce0b720c928c920a15c9491f0950ae658bd23a23415ce91592ac2550d1aa6189894f1861868f93b36c444628b738c2326189915f4344790517a38c738db17226cb3)
(br 168
(k 7 27 0xc917a4346a8dd11a314918b729a2b45391f1a220c8392f08696e54c319372262b50b09b35c598e910b4144a44c43e88130a679432c23a48392508999e4c53711f226464689252224781bccf35c868b932c32c32c950d627c32d050e22cc2b86f0ca20a5393b26a30a25ea187d2b24d49d88d4dc4949bac225291841a1613e5b8c90892ac748d530c2ac839c639c5644d4a11a34c49d8e31662e4db)
(br 180
(k 8 23 0x2521a2888e924a196828d511743430c9f20e1065c86b1130bf4d46e8e720a35c931351324448296618623431cb3252918468bf1ba4147490d2ac284db0c313732c498639664a4478650821f46d894ac211a86894a622e51912515630c8f92f1ae36d3b0239a235c748e742c22241d6d38c14c9588298928e2e48699641c31d0b2324ec9194313e2f4599361233445c83d9863a4468e32dc1d2558a11ba4349e8b9112112928bf0fa2b44a8a71a239cc5)
(br 174
(k 8 29 0x4acc932c30d4322e33c839591ae2fc56844d3524c44d231ba222598e91b622e3a46d94219630c8ea4a19e1a26182f9d21a2498c91ae2fc324b30ca22e44c8f0cf28441483a6e22e2cd0d1b68c857dbb25e69c2356b4ec35c44cc342c22432ca117e434918e91261ac6e95611a41c509c6286354b905324a3542b4cf156156659191664d8e7094a163748b911232434204c31d247c7196e24a0f65b8691c6344538410b21945c8710fa2245689516639cc5)
(br 210
(k 8 24 0x8d14336c4a4658c611aa98830c324ca49231312528987389e98636d2513524a4148695641c4146dada18632d410cb20a44c9a93b1aa48c61925474224558c33a441c468d14443544195f286444a08d11022344f9051ae1bc678679964d815cc31113245e93717236c739661d218e6591317e19450861a6e584568b30a517a47859a1a17a4d8db1728c88391138c27c478a11362e420ce91c65b8748e31662b44a8d114e4649289f1ce6288b8650b72e45e8ad19e18c628ab1293a47386891330d0b)
(k 8 27 0x50c6d892a6a2e4688e72463746b850cd52be39d130c31b68f9070dd1b68286b90720a45c6a93d24a24c9195914e2fc5c9130e23751d08d1ba41d410dd2527485b48d1a24d51110d1b639c8288298e2e48e96611d33c5b4c31d22845f8829ae19e9884a8ca19e27a61a6e192598324cb16635c5e91e20ab0859a1a11a6d8b946435c738a69863a46aa1622271847887905226659432464ec4f90b20e2f44a4589ae1968c8b326c38c858e731429a688c51d24ec6e8c323e38cb7))))))
(br 36
(br 150
(br 189
(k 7 24 0x7d16633c528c91322565594114e4142ccd10bf45c2acb721a19e3a4ad91921a41c4748308d07d41c8b8bf1aa2ac3b08914c33cb31b7112bb8345114c45386493115a434388c520e4bcbb8de2e4355251ae65868913232324468d716e4990b07129a4bc529251062344c8d516e3a45590b20a618a6925162718e710d23247cdb)
(k 8 24 0x62925216354588bd15626437862a2e16e868b30b3156828c91ba1665f85994e39c54c41d131063a45988924a434828b91ae6589a9111966d89287d38c2344c8711b64ec918d516e38c628559d242cc310b1964643d89f0950744487d1d217a5685f8c3112284478951c642c688dd1b639c7106f09518c6190b15639c918e31ba438508dd2164c86790510b3545e8ab16639c6e93615a1f44c86f21629c618db24617a7184c8d2196648e70cb1c6254568a12948d067996294838ab1d2374918c30ad38cb7069172374b08318c31d2388411114c44a8a11a262b3217a45c4d9331ba33c5b87d21a13685849932126688509661562cd050c53240cc898e923e3246f0b31565f88e94e1a2232508e911925445c8c8e922426d2515a31456c7104091a284c913143433cb306f2e46b9961962347493b29a17e68888a6e4bc4392323e414868a71323545b90b30c41c8895f38c2cc9d9b639d87))
(br 162
(k 7 20 0x6b9072261ae678dd1d214c41c6a97e264538888bf20a17e928a7132434b310711e2645b9053444444a8991125c4468678e21564156d0c52cc9e8d09412862245997125e524a108927a688d18d50d641c5c91f4c4464ad0c920e8699639c3445b8628ab32c598bd12526432ca70932fc254d509f3a43a50b30c314a08a0a0e4146e9c606357ca191916639cdb)
(br 168
(br 195
(k 6 19 0xb719e2ac6a8bf1664bc464e90b343448c598d521a42d1115323e4648b8ab30a53c9b9051662e49890d1ae6585b89f11a32c538991aa3a45598611a2f4958bf282374e314f2766d8e7)
(br 189
(k 6 21 0x284e917e2ac5b90b1ae0b34448691d13683859a4a14941c33d1920a5b4ad8b312f4c42f8ab14f3a4928ad129434474b91ae65827c4c8cb44432ca52623446a8b71d21d25598639c474a691138c2644a8b9232284db)
(k 8 24 0x156434898c31ba1565f855a562cc30c85a0a2528889889295623ca19051664dc8890d2aa41c4349b9291949583196e2e430cd532c7385990514232cdb1232265fcb091138c4c48c93b2222e4e9129156534888e92fa4f48e86a97e3748290d12f19e6bc4bd5b30a5dc6b9311662b48699626e48c749312166188894d2be718e713b26239cdb1111661aa5f9291a224a6b8dd0b34148689791920e4dc928b917e354378a71a24146b90d32c4444dcb319e222529231d24c48598608e2565b9c6156414db1cedbac623216e8687d14a4745391f2624ac62867a26112748c91ba444354bf20a1ae33c5f9661134647491123a41c9b894a621026a88910735c5990d2aa4145c99639c232254389963444f90b16e3a4324c524620a598888712169b9862823748991138c47c9890536d99)))
(br 204
(k 8 26 0x688e920e2e44444a8e247430cbf20a324738dd1352844486584f9d229c478bd1ae41423cb309b96a3285997e13e64864942142868b9464444599350c6355230e72326d8e30a12ac31c3a4c31ce35d0b0508c9464538b91562326190b1ce36c918e31ba438529592da1a48590726438c444c320a504408db1ce156679232161c66b8b10b3a3243c6a9d21b650865992222504568db2f48d11315a1966a8d717e112558d116239c6e9361963a43a51d13341c5c89321a48c6887b27647c3a4c31ba15a7196e11e13e388ad14e1043e8591ce3245c895142344c5)
(br 195
(k 7 19 0x5986a99e19e858989ae504948ab11e1565b88c9071ba74874a2e08f3451113b1665f8e71311434bca08832563249e91f17e1d28b855a6e2e4828d732c224838b32168683e8b98e9254448468f621c464932462865b8a71326185b8ad08f314e313b1ce2e4db)
(br 189
(k 7 25 0xa69310e933c6b90716647c2cc2ccd14443a5170b7434444bf10b3246e859a0a39c43c2994722e53c44513063324868c528621a5b883166224558679d22da8285b97220e928d732c26431cb315a444738d516e9184a89f1d2088a326591a3143550d0bf11a498469322328290b16e61841d312822c4889c62762822f45391a464db)
(k 8 26 0x12b21644c464ad24a2c4558639aa1a25b8948ab166142929d20c72cc868ab2162dd111191665f8e712505a8c6678b722e56ca794313120ca496116618a74889a1a222448989a22e4828d732c25432c8918a2c46889316e48c6a88e97e21c3444494e21a4c98620a2624448d2326d8838b71ba2f4629c613544c6b8bf2da3243550d2be2dc33d2b22e2625288f92b41430d4d0b716d44d071313146e8828bf14226cb30889664bc5b8ab48c4a48e9d218a56cb890725e7189d95936c35c618ad18a3a4a08c920a8588f8cb1434bc32d131416143a51713629e8589288f13131d071a72c2ad850863a0e5546510b43435c63a46246444569250ea2f44796613632d371052e46da3239dab)))))))
(br 231
(br 109
(k 5 17 0x15a4c469461a864144994d1326249195912a2f448cb916633c9d8e7)
(br 113
(k 6 15 0x186888992c24a444cc192923a47ccb1114d46a8318a126a2ac6ea5e16e315250c51aa20ca683bafe2dc2354157c4d45b8c511a1c8b312f4ac25505)
(k 8 27 0x35c1ecd522e15a88883b164a424cd109354cb09370ae23c588ab18a1d241cb70ab414648498ab2e46e81265ba0e868a70ad20e494bf1190fa4c45389526e26ca18c52c235c5f86291e2e4869662624ac8f8989aa1311c446a3a222838409175dc45c34481464465610cf2229b83286491eb6874a8625e45d4f11d1122350506aa5e50c5991322e8684748d2924c43790d2ac26a6aa4a0cf4746a8832624d864864a2e628a197220e23a998e924a414b68511562a69490d15a17c3d8b92dc4446a85099e2dc9586aa0e262558530b7494418a3ae61112dc8cac22fe20d831254bc465431663a44642252d08950c6a88c8de5cd0501da0e45c55a1aa28528ad35ccb1ce0344711951114e2223182655b1662545293132c2944385a9329b8344711964c4bf099354264570633a43450b1561d26281325590d32c1dcc50a520c4f91f14e24c2f91a2dcc3)))
(br 150
(br 189
(k 7 22 0x33c928419d218a5589923e4343a4dd0e92342ac4d96e11a3a45c8b717e1bc91a0e29c44cd111d35c35d050d50c9464508289d21ac2248324a2fc4c4ab21a14a8294d0ab0b74947490d23234433d050cf22433cc90e25341c53151433cb30b72e46b99642c444919311aa474354e924a3145584c8b34345b90b20a618a692529e718e708f1435cc928bd17224cdb)
(br 225
(k 7 20 0x2c24444346d89f29e39d4311153448cd515f38c50ce90e930c444749054d450c739a228648c738bd49432c7192341c2351706192b2a6474cb1ba38c9a8299d250cb711126239c559591111646494112a2e4508d13142b430c83166254749611364945f8b914236d19037926284928831a254c8b9191ce30d0b)
(k 8 23 0x48c5854325e2349b91f20a2226d8889c624a9592911123a3a46ea6a11a3a5171131022e46a8bf14247c928e32468388f90722e3a46e96e23a628988dd2aa39c6a9291b641d0d111186324b08812564345c9290ca2f45389b24a36d1910d0fa3245e8c520e114445251aa2648b8689868588890d1ce234444db1d23745086a9c60d550d1f143081235050cf24639c9d8891ba2849b05fa222f4b6a4a19638c91a0e156414508e323a2e46e93b2463a4588c30a13444f96e082524289312822545c8a11a26284690710650c7496124a2f45f8a117236d1908318e35c558e71862648ba16cc88394124a1ae5588f0fa2648b8dd16e4649583148319e748859a21a2828a709b1922f4479051725982dc67a324948f94120e4bca18b311322e7494913d41456c98a1a2e46b99616626a31468a220be8c8559d22dc8590530c22241cb738c32c6792317a2e4499b639d87)))
(br 162
(k 8 26 0x688a686b1722849b9962861b688a3e35c9188888d44c3552517a1b69e87395a28617a888db1ce2e4b30bf41c748dd111474126618db1423246e8ad20e39d0d10723e434828d11ae33c598cb1ba39c9b0950e230c4f8bf1b63442ccad21a23c838b91112f42344099219e4d89e9d28c89a8bd2da7182f4ad10735c618c91ce85820ab191112b45c464831252aaa19962e49d90b0ab3a441c5312612f41d231ba30c444929c65b85588899638c4d8a708d30c7388897a17a568619d22541644a8a117aa085e972344c5)
(br 180
(k 8 27 0x9a99626a43468a2228450c8f2760cf32d2b15608f2d45e8a14944452310536c4bd071c626a7480f66196a3a430cbd17e2e46d8a146436c8291d21a2fc838e31d26a8434c315631c6b8e742c24c718db1ce20c5f8a12b42b4658688ad33c588bd17e374598e726c1567489b9b639c348d517a18e38888932196355290e90d2a088c8e9204588569c619e354538db29250874a1623a464d707d0bd1c458899414284c92340a141c2883b29a4a4284ab11e50c1f4a532c5e8ad1623444f8b92161964d89327617241d231ba30c2b4928a138cb709aae256426c73a621948c8410b223a508929c61c63e888ac209f4450d12a0fa104288a15041d473972344c5)
(br 174
(k 8 26 0x1662944c8c90fa11c17a1bc5c8e24483d91e20e4148992515a1bc930392fc17e464c322633c9db16374738829b61b62323892513244c5894212a2c4568bd1723745088f14c12a318c321c2cc4186b0de27c4388125224c6193548c24c9a8db1d26a84795614a7187489b98635c738c942c224c588713e35c588a11aa38c8292312642c5585314e36c474bd0991d26188c99246848cad0829aa658b914e3445884997e19e598dd1ce4d833c6a899045294cb15a2c46890b13e24c4d93b246162618829c620e5c8719ba5b8509610ba234568e717a504748b912a344c5)
(br 192
(k 7 21 0x9b15633c42cd710b2b4988598b744435d290b319e748838b73543a4dd05596e868a187118a374599192fc2346a8d1a325542d4e924a26a5588c8d622e86852a0e2224d82898a15341c8b8d10a250c5296e16e5c88ca0a1666b99639c29c4690d14a12a6a8991d21d2558b70d142c4f84498a48c4dc4c9666185b88d20e374829c626a464498b31c61c432c8f21a2e4db)
(k 8 28 0x111117222618bd1252fc8e8cf065a1a648dd1ce26a37483a0a28439cdb06494a1924489514219e568b69b62e486a320b13a4498ad1b629c658a111e298828631864381c45e98e4a46e8b91869186e9c611e5589a90d20a4ec5e91d15638c6d8e93543442f4c31ae39d0b094996524538bd1264dc558c325641c6d8839c642c73871a4632438cb10e92045f5411312846b8408c929229c6b9412462f4858c31b68c84aa0a468858ad13b354559231a2246588b31ba39c9b0890e205a509311860e27484f95a2541d4b90fa39c6898a14a4cc7487499e2ac5648ea464342047b10d4ec8f8629863744146e8a138cb7))))))))))))
(br 99
(br 78
(br 141
(br 162
(br 45
(k 8 26 0x8d21a38c658e914e36c8390523a20eaf8d71234945c9410c31aa32c5696d1ce4d8a78a124a8c89aad611a8b86b8dd42c2843a871292264378c3102444588e32dc36cb0931222374688e731430c4689b0fa46438d052462fc6b90b1052e432c4f88f22e36c568d517e41841d8909b5b46b90b0d73149a9430c346435c8f0a14c441cb90a123241850a3e19e2ad130d52fdb719237473ac619e4bc5589f23230c2848310b1bc5c91f15f13e4bc4a8b913633c858e34144dc828d723c35c5c97e3246e8e76ac48c41c9b14e53c898ab0de27c9784d91929430cb91ae47c35c4d8951562465c8a511a33d0513720a35c8e91e1ae2e4bf19237473b0e13e33c468a52321bc6b8c30a120c5c91f117161464859352824446a8cf1328286d90523a35c8f0b91365f8c91ce37581)
(br 27
(k 8 27 0xc31ae2e44d8a08fa13e2984f94e262224678e3246978828992824788ca3e222688538d1284648dd1ce1113446597e14244c8690b1ce465250c321632d17037a0a1ae4f8db2163148e88d03d966918af95644c17c9b142232414568e933c294829170fa35c8f0c521657c9b9231c69788b9111aa5f8c91ba39dab11d20a2cc928a705e6bcc792b1964dc27c8329e2ac6b91310547c5088c90515a3a4cf1291174146d91d1ae47c8f0c320a48c71a5e17226cbf19237473b0e26a444868db18635c91891a0e324828e71ba11159c5090517e32492a320cf494618d522245c6ea1624a39c888ab13245c378dd15a38cb709b1ae2e46e8e731581)
(br 3
(k 8 24 0x41439c7b18636c8e861a2232c6a8e90db23cbc8a6ada22630c990c31bc9a89aa8226ab589294120e4446aa1614e1c485a2e2824948b96b16653c378c31c65b85f8ab132374508b71b639cc50b90a52cc418ab22221c2f4859ae45c294558d532c23c6a87b1a232c33c2115a4449b1b614a71847cd7123344718b71b62e4738c91aa61b026dc444c59a10e750c4c4888a557c48d071256544946f26a2beb5892a824746d861a160e23748593214d584d09312e24d4ca911135504978678b118639cd108d1bcb5883a163186d90b45c1f4618e30e31bc4c9171ba5b83e961262264888d128636c7398a2be2ac32d2f11e4dc9190710753c30c9b1170be508598e933c4148ca3e1568986a97e3246e8e76dd63)
(k 8 20 0x29e504b08a12f2434988e90d517e2f4b089924639d251624442fc6590b45c29c92a3216629e6b8e319239c678b91aa618888a117e374868e7344294558cb26e44c508509251564d89197235c57c85a5e2328f8718cb1722cc67a0a0de14e4951910636c6891e17226cbf19237473b5615630c32d191232e48985c9422324d8d723e20e1ae4f8618de36c7189b23e2ac9a8cf4142dc378a11a21f48f0b91365f8c91ba39d8713517e2e4918d723a504c4907192414738dd1671424145f8c92822f492a322be264619111aa3748ba162822825091115a48c738c915645c4c8dd0de38cb707d1ae45c5389917239c688dd31581))))
(br 180
(br 27
(k 7 22 0x8b91d2221d24689daaa51cb292f0c3434958c91ce374475370db4f428641a5213682835c32cab2b645d2522238c6e9054d41ec2e4d115a53c5387d24a2845fa320fa24aa08d110e2e4618dd22e3550b06a8fa0faa08450a25c48b86f23230c5891115a374408e32dc4744c8a10e2434888d11ce36cc5)
(br 177
(br 45
(k 8 24 0xfa53c628a720e2e44d5131ae14e57d6b13530c858618a72224d82994f50c4a4889a21a230c828834642045f84d95635c9188323247d250bf10630d1714d18932e57c98a9e4d42dd4110d2226884144d89953cca8a71a23e89a8dd13238c748d16fc29c4d5411a24bcb88c632e30c9894368c4350b11121a5b5190d716e53c6e8a71d247cafad61b6284988d11d2444c50ab0894745c8a12262fc9d99d10b35c8f9194944aca18db17e8bb920b7494b091314e4d4b891116218aa08989411a44a49294150c29ca514345c378538992348c86ea1620a6b83789294220c5f8a51ba39c589720b31ec4c9411ae38c6a98614e172418a118a3745f8e7345a50b70bf2ac2f48713227c4d57112a31e51db311d1ceaf8678678fa3192f1411a444c73a8614e528a1a2e1bc1bc4c91a46441d0b07d20a6b8858a724a5c886911232688434b31725046b8e31ce324678d530d81)
(br 3
(br 192
(k 6 13 0xa785c96e20a9a86f11a444858285072262fc8691f49436c5f88345c495190598f62646b8e31aa6184c8b91ae44c739111ba6287491121a39cd1)
(k 8 25 0xba2b250c5f0d114430d410d11943484693221c2644508d15c26c6b17319d494a09432a621ab88c61b651c4db4611a378828dd1022848896e24a26a6194314c2dc828dd1ce3e89a9071c614c89ad61d2584988bd1b626c888d11ce6285f84fa868b84d8929ae24a83a16222434b6a322524d426d4129e0a6b58990d221c26ca507d2e450da322e1724748b96e35c3785289b1ae468498ab42c29d190b31ae2dc7191119e354c313507d474509311b644c739113142cc4d85291a32c328d712620c918a129a44c6e8bf1ce68b262821c65b92507d26c5393509b4c43784c9412345050b0d50ea21c5c93d1922046b90d11a5084c96214a8882aca71068b853a320f650c3182f2b61bc9b91f2be53c4f8992162e45b8cf1aa38cc311d26236cb2955232434898e70e2444c50792221bc5091918a3745f8e7345a5))
(k 7 17 0x13216e3e92517a29c468d721614e4147390b2224d82dd1d0b144c4690b114354538991624448594a143504508b126236cb90a717e4ad1706f14e8c8718538f618c5b8b91ce33c6a98626a0fa8e8a126236c898e7222628879191d24346e8bf18a39cd1)))
(br 192
(k 8 27 0x2e4294b3106444558a790e2166b88f8d532c1c43e8b70a6344738ad1aa4449b1b614a718888389111328291326e2ac738c91aa6185387d0a726c468e921a13250543222464858859132322e46b90d1ce928748b728642d170d717244c739111ba6289290d1ce688598d71a238c5b8b91ce3246a9860983e8509362048996d0a6314324870ba2243493514a20a374992222c42dd170e71ba3886f0a7132469190dd42c3745f8e7232284589252e44143e92535c464868e73442cc558e31ae2e48589b16e39c648d530c5b)
(k 8 21 0x438718fa1969a8d70a629c4d85ca3242c42c42cb92262fc8c8d71ce9285b8e91b642d170b923a4c46d9131ce5848898a24a3a46b87d196434739a226a50c8c90b22238c558b71922e4738d530c0d26188711a1863449b1251b63a53115f10e8e88294335c1ba408b11a2444a50c312950cb90b72c250cc89311a236c6e8e71f4494988db1ce584888b91a2628618d1252444a08dd22e8589896d14a8c844ca50a52ac4188ea0e1a4918cf1ba17c3d8d713742c33c828ab2222dc5f96610b4946a8d11ce2b48893636c294e30b311a2ac5b8b91ce3246a986d284c89b23235c8e86f26a14eb590b0ab1aa20cb09311b69286e859a9e38cb70dd1d243441a2e1c635c5c98624a284988db2aa4448998a39c4448c8e921a314a68bf1ba39cd164c07))))
(br 210
(br 27
(k 7 21 0x61844d1122ea18619562fc508690fa21c5c88e9ae324738dd09b41419e3446b8871ce929111c637482a6a2ce2228290d21e1bc418a119241d1909b1662e4568c31ba45c6aa160fa20e508b11564444087b13233c8b8dd0de2b47196e1ba2cc718cb1d2464888d11ce36cc5)
(br 45
(k 7 20 0xc313629c92847a3a2864c853a2621c6b8898e718621c718bd1ba35c82a6a18639cb9043a6a298558c31bc18c738c920a3a45696d1f420c44c6f17e2851915f0c350d1708f0f635488a162864945991924630c8b8b122238cb711d17a4c48c91121a36c688e731421c3e8cf1662b4348b113e4bc4154f22e29c24c598e3232528228a724a5c8a190b35c33c739a21922949909f1562346b8b91ce3246a98637581)
(br 9
(k 8 22 0x10f18a4d4858b711a26c4c51911d17245ca10cf1365988791914230c650ad1a432c598b941430ca511d186294ab09b2fc414264ab1622f48f88f1422fcd70bf324738dd14f0e94ec989412464742fd832a624a598e31252628988e8a51365385c8e7344324529322166b86b9231322ac718b7172324738d530c6eb022221564d9431422fc648dd1ce354838e920a16641c988a50de284648bf4647185599636c57ca1a2e186434498d52b641d0b0b323232c888e31ba45cb70b71412f4265112324f46e93121a344738db31563)
(k 8 23 0xb10c5504a68711aa2b450961113464748a4a1a14e9888ba221425049b0790b719e2ac6b94226a418bf2c239d251b614a7184d9192be4dc8f8a7226232599111722dc718cf1aa61887858a2641c869172162e46b8bf1ba39cd10a50fa2cc2ccb909323c50c59a9e1722988314f21c2f8418988f66b83e91122e658828cf12542c688e72224d8db14138c1bc3888d1562dc5c8e7192354c30644945589296e45c6a8a71663a4568539171c45047493222e3a482941232b888310532c2ccb1222156378db12538c0f6598d713e2e47191119e354c3061906434509191ba2fc739a2b182dca50a72e47185313526453d130b94642cd0b117132628539362166b841c9b21617e8993b2322e46b8e749433c739a223219e8882e899222828ab1ce3246a98637581))))
(k 8 31 0x648ab1ba39c355050de0fa8c84c91a42c3148c8ab1ce9285f90d2324147393617e14c5b94115629c468b9284264b10a5444294748db2168b89290d1ae39cd11172221c635d052262e4678ab1ce3246a9860fa50c6a93528245c1ed0b1254644686a8de1ba2c247c479424647196e12645c598e23a44a4ad10d2c41bd111051ba324991170e22044d8dd1423246d92f29c33c588dd19639cd10d114e2c49190b1322ac718b717239c648d530c1309b17e2e4628990de19e5587196e1a4468a51ae1662acc308f942a088e90d26a8285b99239c414dd1110b330c5c8d7464494a0919186444439171aa8586e0b74744188d0de1443489918a45c588d10e250c9493529e4c4888a517230c6b88e8b926a8285588397e8984699239c6e8828c317e20c648a120e4351908f24624c618dd42c5b))))
(br 171
(br 15
(br 192
(k 6 24 0xad0cf2dc299110de2646191742c5f94f23e3749892b0ad44c19e59a0e35445ccb1d216e20c3d91121a32c5f8e919233c738dd4a441c858c31323750511320a4ece3098a4639cdb)
(br 162
(k 7 21 0x8295322619e2ac830cb24c44cb112b12c3d889a1614e264b31131966888692523a41453936226295110d516e61888856a3230c5b93b2564dc508bf1aa20e658e91ce32441c65a0a2b62dc738c9262868859bacc89786e96e1668388391e414418c31aa26245ccb1d20d130d1161c44c8283b38c26cdb)
(k 8 23 0x1ae30c2ccbf26a26c9b90521a3246e8e70dd1d218cab0b320e33ca111d1ba27c9d96e0be26c4f92f1ba44d0b0992c2284688e73142cc568991aa41c828e921a11e17c5f9964443442fcab23e2cc8692b14e32c7393616e354c35a441435c4f9564646191326e23c2b4cf11124a6886a97e18632853992374738678ad0ad2ac598a71963a4a1694414899c60de47cdb11d2322f4a08e921a2fc649051ba1ba44d230cf2cc888259c636c4bc6a8d130c2ac354cb21641c598d11d21ae928b08b1142439111132463449b0d71a2618e30c336d7b1ce0f628639c389661668c8692561669a8d710e4ec468378990c65586a98614a15682996286718db0d11561f4228a716639c444c315a4d832d412b24447486f2c238c9d96e232444509311a236c5c8dd1ce62b4aed999)))
(br 3
(br 192
(k 6 22 0x1232cc9584989b23e2cc588e71ba8988d26a24a8687b20a16650426cd12a635c468872761ae41c9325e2645591313e0f6378d522e858528b320e1f42f8bf1a26589189b36c44ce30992264945b8e7192354c3)
(br 204
(k 6 18 0x10b1262cc899072564c4418c31aa32c718e910b41445c4c8c31d258856891936295110e924a2845f8dd18a39c659a226a39cdb)
(k 8 27 0x1721664186b98624c4f88695626c6793b11d17233c55a0a11a528618ab1bc47d1306f1a24785c89b2fc2fcc910b0be1ae5097731626cc794f0de2949b83795633c4353b0e327c36c528cf246254718529728288fa261425048f0b91ae5f861992ae8dd1ce1a214a9d8d711720a4352f0ad1662f96d0c34c43e8650cf26c48c46a3e1868c8748ad16e194b908344c36d4f0cf17226c8b8d7156508508db26e4785c89b2fc2fcc91ba39da528a0c8508c30de1868c8bf18a2dc468ab1963a42dd0d0cb156828c91ba0d6718db1ce1262cc4d8ab0ab29441cd7192374464598f64142fc2f99622635cc307d38c30cdb1ceae8858b306a9424d83e97e4343793b1ae294468dd19239c828598b725644c5f8d51d25586891120e2cc9793d2761bc8b8a723e4c47b12f11e2fc448b332c26cdb11338c35c8992516e354c3695db)))
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 100
(k 1 1 0xe3)
(br 162
(k 8 16 0x10b16615a508cb11a36c718e921a0d12943e85b9724946b8c31428c89a8b723232d051111aa5f89290d12b45c8391314223c30d1f0e9216444659250de20c618a146436c8392319e38c88a0a13635cbf66447483883a222849591311e2468f874a5243459c1f4b724a47c618a14642952f0cb1b638c858ab41426c6b97ec385591f25e48c8988f0d216e2346f0b730c48cb90b91ae44c618a14642ac5c89b2fc2328892329430c6d8cb22233c718ab41581)
(br 192
(k 6 16 0x8f8db0d2444284cf25e16e9191311e16e35c6f08d30c48cb909b0d130c5e87d17235c50a321aa1f42f4d72fc30c5b9231aa1f4478991c65285385ba1636c888cf1c62ad05)
(br 180
(k 7 21 0x1724744188d25647c5b9592da53ca19310cf284898528b714220d190cf4dc2846886f23c1f44d97e22630c6b85b93e464508cf08d2945c86b8b916e32d0511119e4d8658d721a44c378b91b69b87191e1ae2e4bf6ac2ac868689ae50c3886518a1f44d8b922616e8c88b8cf2844dc6886f23c2e46b97ed28928e91c650c9a91121a26c918c308d17a2851908d29438c9f17219638c2dcb941430c30d1921a9b9130a11a24785c8d72fd93)
(k 8 20 0x2846d92319e27c288650d21bc6186b8c32ac32ca50a12e42dc859351c633c88a0a14247d130a11a24786b8b92fc464918d726e53c9786f11d1ae30cab0cb29445cb90d717238c888cf4142848fa261425048f0b91365fb562161c69193719e4ac8389b23e1f433ca10c34bc32ca517219636c8890b19e38d0511f44c1a25091e13e45cbf61c2242cc658e92ac234832da1ae989430b31c4328c50b31f44d8b92261868c88b91919e5088e8e30de4785c8d72fda5)))))))))
(br 201
(br 3
(br 192
(k 7 23 0x14122650c9794d1d2434229792222ac2fc5589f10e2e473a4a2c447c919130be3a485a2e10624c4da9e1ce6d85c8a52cc2b4e308f0fa6b8749051923749906b99644c4f8db192538528dd0fa35c738cb3442f44f4990e32dc928e7192354c3)
(br 177
(k 8 25 0x12322e2844c929172524bc87d14e3a414e879231ae42c8b8dd50444cb11254c444c6590b344504988d719242d190b722e20c5f8cf19237473a9e1bc2dc3e9c61366d848d111ae2dc718db1aa6182848c8b3262928a72e23a48690522e08a888889321963a46b8bf232444810b314e45c498e225632c73a9e2265886f12538c43cdb0b716638c888cf1aa61830d251d2434509192563745f8e719668b4a232162a18a12c252453d072f229c4a5251133542e4cb1d224a30ca7a6219638c628e944426435467a4a29c378e918638c8b8dd1cea0848d251d2434509191ba2fc738cb34426cdb5a4234898ab1365346a8529963a433c3789f2468384c8b3196a18e30cb2762ac618e31d2374b712515a3446e9171864750b10f36c474988a119636c688e73155d)
(k 8 21 0x598739362ac6a86aa6a246af86b9321bc5b826d251f42cd4322e0e24987491a20e2649286f1563548ba1614f2dc92913262354478bf1123442f99624a718739b60f6132468c91412dc6a9861924943889910213291855a2242c3783790b13237493073a8232c7d08114e10e6a9422c4494e30ab1ce6d8528cf1ba24c6d90b45c42c4d88111a1ac3d8d71ce32cd107111a2dc738c91aa61b4a15641ca18b113e4bc498b72a629c9588590525639cb30ab20c3754d0d1113444738c930c35cb89c60a745ccb12514e2b4d513114239ca79b63a55d)))
(br 192
(k 6 17 0x30c4689b25238c74888a1a36c648658db41c6e8e71071ba828748a517230c648e71ba5b84f86f17e3747398a192166618cb1d28c830d110a62dc8392f10724c474888dd1422e45b9070fc2b49f22e3550b)
(br 177
(k 8 25 0xcb0d530c898dd1ce414718979b648c0a64d8871862345f8e320a375350bd19230d190cb18638c558c91ce48c509171ba5b85b8dd1ae26c7190d1b63447398a24644c4949b1863548ba161ae22e898cb1d23747390512f36c719230d10a744c6d85113e4ec658871c637482a6a17a324344c346424c2acad1aa8583e89b13e21c8f87b1561bc618e322e374b710b23a284889311b63447398ad284c91714e2e43e93b1065c49790b10724c59897885a4a3a5410cb16653486919226584c8a5621a49531053126918989191d2434739111ae388749621ae2946f12538c43cdb0991c636c988d530c132618e921a3745f8e719668ad22221968e8931ae38c3744f4b72942946b9311928c8839131ba8582f468a2635c869051664ac539362c2284589431ba4c4689232e46d8b09111c62dc6a98639d5d)
(k 8 30 0x8988898632c6a8dd09b41c5989aa0a3a445c32d0d20e3a46e96e226718739b620e4c4509111b63447398a226284378c326220c5fa320a641c4d9711ba21c475191421ae9191322e3550b0db14e24c7192511323c4d8529aa2be38d071112cc50c6d9961ae1369a8e7172568618cb46441456911226374838b91423550b0bd1ba41c508cb1b63447398a11d284558c91ce374b71d2d286b91326a374928a11362dcb08710fa5b49e9492821ae8c861a6223c44d070b72946a85399621630c4a8ac9668286b8a538c30cdb1d23124bc4c54d24a354888a51d28e83788317e3746197239d5d))))
(br 192
(k 1 0 0x0)
(br 210
(k 1 0 0x0)
(br 36
(br 204
(br 177
(k 6 22 0x18c8e8d50b326c4691310e2943e89d9422fc5c89aa0a35c738c91ba20e3a45fa461d24148b8dd142444b71311b6284888d1314324598cb1863446b9314644648e8b70a14944d8c32223550b)
(k 8 26 0x26c8387d16e1bc3491710e5342acd70d54c426c5f19e3741bca515a0fa494e30e32c44146b96623a216438b714a3246e93209b3546d8d71923745994e23226c9d8d718a39c659a222218c204b70e24946a9861662b42fd111062ac2cc990b31ec9d92309930c4684c90541c50ce307136c4c4cb0a519e234858713541f4e90d515a204388a12c2464888e91c65b8468b91ae374738d11426283e1aa3445987d08a2b4558e916e2342ad1710b1ec24c4d9061664c88e94e10e2dc828d732c1f49289938c6d81c85996e2346b8d530c5b0c30c32cc26c8f1322b4558d511a14a658afa0a3a41c4e313b16630c678812463a4719111ba5b85c89b36c494b08db1423448898a23a44c6793115a27c528d71422fc3788319216e61a3222226c5b9072be16e9785595a27c3445991e226438d542c37))
(br 195
(br 27
(k 6 15 0x8397a2ac7390516e4bc7490d222222354c31051aa45c68852a3e2fccb04b38c23cdb10724a30cb092f2223550b)
(br 177
(k 8 24 0x42cb09252221a231861abe50c344888e95f4465a910b4ec10e8883a282494888a22c44448d1111aa32c749195c4464748dd1965b85c89b23230d310c92622cc67925284718db0a11a26286a90b1963a4719111b63888285f9563a46b90d19230c738dd24617a30c5f8a11928c8838cb1d24a46e96e20e24c618d522247497a1638c6d85b8a11b6344c504c47c2dccb22221c468631064ec444c310724c30c6ba4626c32d0d08f17e33c8f8d528637473a2620a718db09b1863548892f42c5b)
(k 7 17 0x1050e723c6a93b11a1ec414cb22236c7186a88d30c7486e93511a4c848d591c63a4889290e24ec6e9612dc234988a11a26285b898a0e32c39c8f2262b42e4b118623a6a8839b61b6718e90b30d12945ba22232584b88b122e216688b714e4446d8dd1c41f1051961864186a97e42c648e71ba222504ab13523a494a10d511a2c4888c90de30d310d709944c7391723a2aca691109916e6188991e3544142f8bf32c1304b18a718379b63a419)))
(br 189
(br 237
(k 8 28 0x6b8ab0d224c378990cb21c495230a726c33c5b8fa0d67185c9b60f68588890513229cb309b14a35c5c8e7344166888b71c6354c313123a44c5c8c31322c42b50b0d221c528c91ba39c0a64d97e136204a709311e14c5109945c2241088316242c4088a22e30c7491a222354838db1d2378468d131426c6193b1ba21a5c8ad2dc1aa988d11d22dc658c51c63e84c51d21a5848c8b31d2494649421aa42c658e92da444718691b63883e1622946488717a27c26cab0b32dc628599321bc1ae658a71ec26c6b91a4ec2645b8d524c444829c642c6d8434b71a238c6b8d530c5b)
(k 7 20 0x8888f16e354294cb0c30e41ec9914341c2dd3b2be2ac434928bd18639c539360e72cc558dd42c294858c323441cdb11d17a628928e721644c9491728630ca085b9261562fd110a132c196838a53542e4619b60f841cb324a2b49494d1562644189498616ea085b92524c30c68a223541aa4d88e96e2948c99614e30ca18c536dc906b38c01ce9))
(br 213
(k 8 23 0x35c6588f1aa2f45b8a715a2e462841a1a38c35c5c97e19e688719923747384d8ab1962cca10ab2224648293b1c63242e4719863446e8e714115632ca10e7226958929072223552358c39c2f4c536c2dc558e720a32c6e9310f6136958b30d14442cc830e730c41c4da7620a7185c8b322e47c619111aa9189292f0b34444188995a17e8392b1aa17e2dccb11321617c8b91f1864446aa4628671bb636c5b071061a223d88f20a42c468c511341c494ab10b20e444b70e74ac26cad10b15629c4792b4bc6a86a88896e6586490538c314db0dc44ce9)
(br 177
(k 8 24 0xab0d74148691326e50c5f8c91ce374234e30a11a26288295f48c3449291718616e5086f17e20c64a3220e6d88386892630c378dd22285855861a321565b8212163144688ca6235c42cb10833446790d0d52fc4653710b26a46488a0a374738618e332433c83889166494a11350b74a46591111a4646d8e920444cca8d7172414348dd1b63883e09b2ac414b720e5b4418c517e50ca09110e3324738dd09b22641caf91f48c29c508cb24a344378bf1063251910713630c6a91142c5b)
(k 8 24 0x10724c678e744c19e8c96649450ce30cb29c4446f15616644c6a8ad196434828e726c29c6591723426cdb0711a23544698628607c528dd1ae1f4990b324a2b4948929562f4a0859a22166618d542c464e915910707c859351021c4948cb2220fa7186f1563a426cdd2dc584509311b61744c8d13142c48e9111ce1746a91709b2ac3d8a1996196af868a761366d86f1c61c64686a87114e11caf88d30c2349a93211e2aca089f0de45c9489322230c6aa163a41666193b08f2e41d8ab1d232c4c8dd2dc4c4508db132344c501c444658d507136c918dd29a0e49790706f23461846932252568618cb4642b4888d113227c3791712630c6aa1611a7184c8ab1b62f4c51352824a4438dd23238c8896e12641ca194f2224ec5c883a5620e8989495a22241859a62584a689791112a4dc898a730c42cd50ab14a26c478bf0be35ccb11320a718988c31ce2ac1f86f36c070073a419))))))
(br 162
(k 6 22 0x92a0e2164d85c8fa53c8b8a710b26495858a2618a888831252b441c92a62162688418d71422ac5f8a51ce5982ac68a2239c649862166a84c8a51422ac448bf32c2648390538c2b45c8a518a6d8e9)
(br 174
(br 116
(k 1 1 0xc5)
(br 177
(k 8 20 0x41c898ab22230c2cc6196e136494ad1aa26e414cb1252462cc8391318620a888494ab2b441cd502941d354cb01c2ac5990726244c61882a2222226cad1aa17e414cb16c26cdb0899ae21c529c619e4145590b1864ec6b8bf19220a2dce31053747385f91914a3446e8c91ce16e42cab0ab1bc4ad170c930c30c41a7616e718b62821ae5590b232324618dd1ce17282883a7618621c529c61ce32d2b04c41c6191717e5ac8990b1aa9185c89b36dab11921630aa192526241c898688599368888889b2b44c48e9c635430c5c9b624a4146d8d132d990b716641c899252222fc4444d90b2b439c8f1073544448299616e30ce30c336d87)
(br 89
(k 4 10 0xb71562626189b20a0e2348839722fc528e7)
(br 27
(k 7 19 0x8692511e4447190710744c5684da562266a85591d26235c899961562868985ca0a46435cc30cb17c678a119239c42cdd1072223445f8d548c21c618a538c39c5ba56d585c89b36c49426cad13241c538831723149585596e3548285585ba0a65865a3216e354c3062a3a294e30b91366db321ce2ac6a89921a41465865a9223a32d190d520c8885b8d530c50ce312336d87)
(br 9
(k 1 0 0x0)
(br 237
(k 8 21 0x3228989294258426d490cb34444cb110b50444c6aa621968c85b8d530c2ac8990b54c26cdb05118a20420871142344b091107d26c4353117d14239d2510b46435c5c9861366db3219626a6a92f11d4444ad890ab0e45695f2a62465b88291a1c48c849a161ae3545b986bd8359051b67185b8c324a23c8890714332c30cdb08898618a2acb711e36c83888a261b665b3224a4444790719620e6db0e09b41c658b11592dcc490b18617e88af6162264ad0d714a30ce30db2262946190b11a6a83e6ac24c558dd1963247390530654c35c739861863742c4d118a918a19c614a2ac1f49308a264688cb11320c378a70b91ae6185f94338db70d516e32ca1a561726d89a89b15a2ac6a8b70f632c26c830b71aa6185291d38c2e4db66444c838ab1aa2643d90d196216829110d516e618558c354c41cdb0bf38d87113126324738dd19e60c3d93b21636c2dc6a98618624ce35ec5b)
(k 7 19 0x15644c658989b630c2fd110ab24a23c838db2220a12dccb6dc4948888f20e32c30cdb61c2c44c95a20a4446d9c61b644c528c3216234d50e71a22465590517e2e4958cb1aa1aa39c8888944c2b4cf0ad3742e465a0e17230cdb11115a494509c618a23e5b88f2262b4658989aa15a678569ba1968382249b36c36ce35ec44450d250ad284b084da9219668865a3214a588a1a821969885b8d517a618988c336c4942b45f89671b6e039ab)))))))
(br 204
(br 177
(k 6 19 0x710cb26ca188d1d22842850d0de2fc648e720a3747187489b48c32c3a5111ce324829171ba5b8558b913639c6b8dd3142f46186f1a220c5f8a11928c8a08b91ba3445691723211241c9b1863550b)
(k 8 25 0x21644c29cb310648c74852a2226c41c7d0bd1ae4742f8b710e1f4738b949441ca18559663d85b8d5111414508bf1a2658658a11062fc6486f4642648286f38c20c5c9b61561665b8c91aa6185987d0b724c4f8a722208114c6a8d111a29c9b0810faa08738f61268b86a8b732c32c5994a14a44c85a761623486f0a122212c588510ba45c378692ac4c45c9b61ba4c8408b11422648711314a71859859a5e494898a71aa61858859a8232c988d11866b83e11e2b4314498fa504558e90932dc378599320d68b86b893136418858f615a5388990516e344cb125132718db07b232444718d71aa618b6226234ac87d125344528871c62fc6b8e912526a8e90d08d3245c8e720a1964744752b18648c748811c65b8a08a1222344988db1ce628618bf20a20c508c946456c6b90511a41c898e71923550b0ab37437))
(br 177
(br 213
(k 8 24 0x35c628b717e5589b0e750c478930d11664ec7b0d61562e48991914a3445f8d732c44c618a538c48c65a5620e35c89a1636c24c3e8d526a2fcac9892be50c858d72f245c2cc73a56196a78831352162c4b691117239c7491944c35d3b0b922635c858bf1aa3a5230b91ae504689862862dce30c336c370cb1662ac4f8bf2b245c4989b1314ac41d0b0de35c5394f0d52625b4889291964ac7491944c33c659061ae9d86b8b320a3548b8e948c2e46b9411a26185b9c636c5b)
(k 8 31 0x2842847d2dc949192c25c4988c515a4d4209111122345e8c91021aa348719620fa38c748dd264354bf09b1b635ca7016a4a5044c8e92c2464bc9311622283e8dd222264a51311b62847390b2f22c4b910b17e4d4468b71d247c8ca2e1ba2c47390b1966888c9111c6354c311112542c828e91ba434738c912f10e35c4d8bf2d6354749562262cd190b9166418839051ae4342949932c264929c61ce6d88c87196e354c370c24c658ab2461a2528d70b718a3e88390523420d191411a2858678831562fc468a721a39c9b0de20a718739b615639c6a89930c45c32d1328641c7490d2221068c847a1624a20c468d11562fc73936256378529c61366d8869191aa264c307c2cc499051ce234648bf27645c45c4395620c5388890532c37452932216378899c60466d8678e3132354c316db7))
(br 27
(k 8 22 0xd14bc2fd2322641c568d50a132c748618e915a4a45f8cb1428c82e4cb1862c4918e9102374b70a124a718618b936c4748893114236c688e7314264a08d10e74948b8d542c2ac438b914a35c6e87387d11e20cb31172463d85ba0a24a4446a98623a11a508712622fc68996286314e309b36c4dc48d071923748991922e4946aa16e184d9111052cc4449929a1dc6e8a717e35c166918b941c42c8f099222898ad1431ce958838c326e29c95a5e20e6a85088896e658a18c5186718529b63a5ab)
(k 7 24 0x11111121a5b41d87107c89859a56222918929c61325586ba0e3545683e99616616661a321ae2cc4c9111aa858db0cf1963548689a91e34444c68a22222618ad26c748434a11ce324378ab186644408b8a3215a889591623a46e8e32dc2224c8591424c45389b1723443e98a16630c6a90728632c354568cb14223c7393620e4446e8d542c6d8469c63a44643290713620e9d8990de2b4ac8e91ba38cb711d10e26c5c87d2263447398ae19ab))))))))))))
(br 60
(br 27
(br 141
(br 180
(k 7 24 0x5993236c298ab14e1bc719131414d48584d8b730c30d1106da9e2f51911914e5685354107d264618bf5e4748a79051866a8888d519623c5f8ad29e264538d71baa185b8b69722c4898bf142374738e934450caf90b13235c739194342645e9411b64747498a0b343c30cbd1aa2dc3794f0e24dc448ad17e5845593114247c6d9191ce928a188f17e32d17)
(br 192
(k 7 17 0x20e23a9d8464cb294a792322633c6d82651d38c136494992c244c388b114e59833d3b3441c4bd07d1d22c4868ad17a44c738db18a5c8828b117a6b88889b14a35c658db17239c74a62119344464d722642c5b917172444718e91aa618dd)
(br 204
(k 7 25 0xd12ccc3081256828e31d24346d8d51ce3742b4bf0b332444c4d942186588bd0de19638c5f9111d237482a6a2866b87397214a2b45e86f1a235c5094121a495190c30c632d1709b24a30c8894120e33c6e8d522e8586193d29220e5c8cb141464a79352222768687b15a4a48e8929c61725e8dd2dc2e48e8ab0dd284689311ce36cc5)
(br 150
(k 8 25 0x12511a2dc144a1a82186208531251bc4a51926a166888ac90d2762b47491d1ae374991292225050b0991c629cb10b32225cc8c8a728638c6da9e20a2e4618832322fc739a214e264688e92f24946d94216e36c5e8e7314434929411b638c42cc319614a839371aa1a241492a3e1a25048e9251f423ca08a726a38c9288593eb586f1252fc8c8618d133c54c918e32829788291d21a36c8c92f53c7489d91317a3a48e8bf4444745e9251d21c4c56944ac65a2e13650c59846992224444d11aa13639c6d8d513e568419622fc30cbd08f1bc26c3753521c44ca1a9e23a6b8b90db4942e46e8d1186494b70a724a345190cb45c30c678dd25e858838b71b653c6e8cb1662b48b8d522238ca50e71662f4558db31587)
(k 8 25 0x14d0c528442d2911a50c588a49254344a46192546438c8ea6a2529e8e91131863a511095a0a35c8c8a11b648c678d522238c748c95045046d8e3186494889191963a5310c30c3414509131ae2fc6e8e71966885391d14a4949a8ad09b2842353718a35ca190b0bd1864f5191231ae30d3111e19e8984dd0516648c5097221a53c44ccf2ac38c9a8c32169787199217235c4d97e39c20a4d85ea3e2b4628cf1412849b94326a1bc858528a7186345191191429886b91e19e898a788926220c4649f2462848f97213e57c6795621a6483547d1365f8828b711a3249190b4bc73b0e37545)))))
(br 150
(k 8 27 0x59852a2236c9a89915618c29c5591a27e47cc31aa20a6583889893635c8f10714e2ac658db4bc718e905ca9e4ec748dd1565b88589b22249457cab26a1569785691a1ae8c8d519638c6d8979251aa6189d91d1ba2acb7052a22534928cb1ce988e96642e45293510635c3551d0d212529c410de1363e850ada4148b859a1617e8888589b30c374464a12dc284208bd2223241d1411d24688b8a713230cb10b915a0e43188914430c6b87d17239cd11952da4645e91120e20c6d86a8825c45c8e212341c659251a298ade28620a658b3246494749110e928626c5b9861663a4659251ae8c8e31b609341c928d10a630c978d522285b0e23a2f4c5)
(k 8 19 0x5ca0e42c568b7156444444c31aa20e6d8899111b64785b8db17e6588c8c314e4346e90b20e978508bd23a6288290d2222fc2ccad0ad1328985ba7616e958d51b616e16e4986f1ae36c52a0e1862dc558bf1aa2b46d87e13636c598a11922dc8f0d72626584c4cb18629c6e847a0e31495a5ed58a18b738c2e4e90bf1352cc6a8cb11157c7490d0ad09b2cc918a5256234658e91aea189a8cb1d2414ab11d186374b714338c30cdb1131863a46d92517a5c8738db142344c50b712a2b43888d17e2f426c9f14e314508db4642dc24d0724a16255868a5e20e37917186232888d542d99)))
(br 15
(br 96
(br 192
(k 7 24 0x4d895a4624c26d2526e47c4794f2a61f45f8a71061ce2c45b8992cc33c5e8b124a39d130b11328b86f04b10e2241f49b2165345889f0ea2162cd1d14d2543d88d17a3a4c3196142142899c6286186858bd19e3a4658e30512cc38cc91ba2fc738529423146b07d35430cdb09f03f22e438a51863a4ab)
(br 237
(br 174
(k 8 24 0x16624a858c922e2e4748e31b626e6586498623a30c858a70e24d46da0a36617cbb9232ce2845b92517a20c658db4644145c83a94229461852a32226a785c8e21b6628598cb1b630c7186f21c42c47d1914253cd70b10d24653110523a4687199217226cbf694166618a516223a5c8b70d223a3e8718cb5044650b11935c354bf21a1c6ac8619920d7464474b31964d46da0a23236c8584d21a50b3220e3a4658b314238c5c8db216504628b70d15641ed3b07d1a42cc8e8c319e8285e8c31c632c5890d26253cd70b12fc4c461992bd83589b08942c568b31062846a9170761863d8c52563a4868c917e32c12ce31b6c38869ba39c234528c314e26c5b8bf13e3a4ab)
(k 8 26 0x991aa36c2587b186474988690de2045e88f0932c45689511a1c632c3d94a10e42cab0811924149d83b1962ac6b8a529c42c294c31562fc9f049986374868db15a2847397224a4648690515a4444682f94a2aca78db0d133c36d0719647c5f88f1aa4d8498e91c617c468bd1621c4508a5276374b70e313610e558db17239cc511d216374739052523a41f51914a0a542c828e72e43a4948a71a289868a2216644c929114c429d3b0de45c29c438a52ac658a09c636c20a6b88fa461bc9793b1d244c6788d156324718e730da5))
(k 8 27 0x13d0e71f4468b114a4648986515a4ac5b49ea6229c8286aa1a20a2c49890d35c1aea092b3224449891921a2344f8a7162294169291023551d1d2186294468e32b25347486aa1a16230cd70872b44446d90d4c41428e9191f4434c909f1ae5f8e770c4344385993630c569291ae4645293119638c6d8588ad25624c558a7196898e96dc5045287d21a2b4b90ad2f426cdd0a69861bc9a84532a56488844a3a2cc5888c95a18a4c89e917284688bd0d54342647d0ad1d24344491a13621c4f95632448c508db232988e70a71a25f86a84396e30c4a8db17229c5691926239d2510b375a5)))
(br 141
(br 192
(k 7 28 0x28226c2852518a3a4888db1aa5342e8c90d22344a86f1562b4538b107d14e2dc5691d2942951717a11e2544f8db18a2245e91313639cb90598fa38c38c3e94a1ec6792322e438528ab17a6b87191313635c658db17239c74a622822b2688b11922f45c91122638c748d530c414dd)
(br 162
(k 8 28 0x16d0c32dc5e9351c64c45690b23a3a4a18c514e4945b4a117e15a2f5191054f44651321a24633c5b8bf13e3a4ab0bf3246e8e70b91a2136508d71564d436c559231c6439110e329444491a6214e8985b8a11b62f4b692546438cc91ce20e344a79192fc2948ea2e23224a4c8e71561bc4f8cf1d2354c3131375692ae11a10e8e8859ae464208b718a14c388a093614a5386bb222c236c388b11665c852a2224a8984c8e91aa2dc589863745048c8fa12f222a78c32822e5310d524a4649a871162434538991ae374a105c96e29c448b1063234568c514244c6b8bf1ba39cd16642945b8c329e38c7491f06336c6a8c515f48c678445192b430cb10a720c465250d519e36c5391f28430c4f8e91ae5582ac9918697895a2e21a6483e9171725f8dd1ce20a434588389722b4509131ae2fc6e8e734587)
(br 177
(br 180
(k 8 22 0x30c504cf11e24a37865abe1c64dd6b12547c4ac61a5e136388978a62fc41d4f14e14e495190509322ac7391f17a628bb8e71b642d430c317233c588bf1ce374869a20e330c6b8b914e3a4898dd0d51d28e90d12f2daa784c8db1426285e8993122dca69352226547109b26a374748bf1ae4dc89ad627a3747390d3444350b1352224a5190a4a824ecc89611a235c9891923e92b921b653c5f92b45c45c5b8992d657c378a729e2348c9791292c49a8a7a221aa1ec749860715847d071b5e35c53d791d2444a18c95042648e8bd31429c928c31963a5311050b92dc678b117e39c6e90d345a513b26a5046e93d1d221a898a0a9a2828e9290a722e264b113b4445b48890d34444d190e91b639d310d124a27c3b94f26e2e48f8b71d235c718d530d99)
(k 7 18 0x1362cc738e91414148c8cb0d14444646f11d24a8591712514e264378531d242c6b95636c294e30539a24449a8b90b12dc748e31aa618375490e94a4888a6ada584bc89ba1a21aa78618dd246aa8584a149430c92a3222e252b08fa1429e8a78598e9474619231ae46464a8214e30c928e72323a53110526244c868d71ba2fc738cb345a5))
(br 237
(br 150
(k 8 24 0x123136222a18db09b2cc445130de38c3445308d30c35d4124a2825e4689252dc57c838cf1ba32ca38e32264dc5e87132e63c9292f18c474a098a16e30c65a2e186434a08dd24a45c9491142c36c688c316e495191411864648ba6acc859949252494738c31c636c7489d91314a2dc748bf4444a4619251a28c86193545c4ec6b8dd2a62cd0b0bd3145c4a08e929a30c989111c68eb4a1362868990d1964148c90b0c920a264b310b2c445d110b31323a45b9862b239c598b914e4c45e98a1364bc4f8e919e558db0c338d87)
(k 7 25 0x16114e282688991aa2b4a48a10e245c8693b1964a474852a22464354928d144c1668596219e2c473a621ae20c3d89b25e27c4386f16e33cab1b614f294e30990d7414344b72164448b9351c644c748d530c1aa20ea0a3a1ba82882a7a29c38882ac220a948b11135c444d191d2434434899251ce989110c91bc8b85b99617e27c748cf1ae558db0a538c17c8f9110d74bc4f93d19e44c748d530da5))
(k 8 32 0x1ae828d515a50c6590d22223a445311b621a29cb31c63a434461a3229a2646aa4a23a62b0e31224ab087135e63c1f91f29e32c6a8528ba2b45e8aca9a16e9e89da6a29ebf87391e2764f8829ae2fc3250d1d229e888cf0a10ca4946a88d1923a4449111622f4528c54742951915b14a33c5990744c6e87192521a36c739111963a5316943a43a4c30b72e4898d70a642c9294317e4dc648e71ba24a53c4d9411ae374a10dd11a53848c9931425253a3216e35464871112464618b90a22347d13d2224945f90d1ce374659a220e2fa5355929e29439d13222222568bd1d235c35d0d1ba0ab284678c333a6843d8c914a174448bd11a4d49494d1022c46a9111d28e861a322324a4589252e5c91230a74ec8e8d51ae2ac5e8c515a2c4529190d144c4f49da3e17226cbf1254dc648e70d70ab4943896114e344748bf15a39c8c90d2846eb4a24a29c688e71b6314658e94c569)))))
(br 171
(br 115
(k 1 0 0x0)
(br 109
(k 2 3 0x30c5c923)
(br 85
(k 4 13 0x4f8a522e29c4d94f0a51bc918c32262fc748cf)
(br 192
(k 6 15 0x1261192cc49a16234658e91114342f4bf1ae0d144474986172444658d519e4ad05113186718868a71c6648dd)
(br 162
(k 7 21 0x5b9111963a48290b11124a4647496617e868dd0b317e648659c623222261861a0a5fca792b2264bc6a8e926a17a6286b91a1665f8829130767186b8a51366588699224a38c6a9423759907b14a32c4493122241c678e921a2fc648dd08713624c4c88f25e494418bf142598628cb38d87)
(k 8 19 0x8e96644c618cb1aa2b42fd1111d3a430d250bd15930c888bf2265346a9071d22322fccb21a186648dd5a42c4264c317a2dc628d50b93a42cd0d1921665f8688b91ae4c4cb1bad28899050d671835d0b18632ca093110b186888618cb4a47489588c9861f4539171d28e844cb32224ac918a7186414414cb141186948e91131d28eb0e18671889859a1a4148589923a35c6e8828cb41c30c658d71ba4185c9d21662f52511d17a6288586aa3a4a4b09310bf494a08659074642e4e91131922b4748bf4457b04b196494e357417a9291120e354958e921a1368986a8bd1864346b10d32444cbf1ba0b72e5050b714a6588990719671b4aed999))))))
(br 177
(k 8 23 0x10516e2845e917186224a693119e1ec5f8c91ce3745ac8991148c44c828e92ac32d0d10538c53caf88f36c50c6191319e41d0b0e92224ac33d131862fc648e71ba23e4bc9491d27627c6ea461d24143189b2ac4745e98a196868829c61726d8af86b92630d0b61c354658e922e504508d721a2fc648e70cb166828dd11916e44c74a4620a7185e8b7136628689231962dc5e89f1623d8828cb1ce9585c9b618626c4388d07e53c678bf13e4bc5b8e92ac2dc18c9920e444618d542d99)
(br 174
(k 8 25 0x1bc658991c636c8c90b16608a928469ae14c264470a11325c4a094d2c24449b09b16e44c8c90b11a2046b98611e1263189b24a11d311191d236ca705994211c748e31962347d0bd222354648b121638c38c6f1b6388618b717229c5f90d1ce374569a21422ac5e8db17239cc504c9662dc9d86b11233c6e85ca0e222988888e20ec2e48f0b3262568888ad18a8985b85b926958cb0b936c1ec979111962dcab0bf20a324e30ad17e1c4d50b93a5990c31d226c6a8bf2da1a2568b109b2349d8b709f25e30c6ea161669584d88f22e1bc9d8990d730c4b0b30b741c989961322f4c50b936c4bc3d9251362fc5b89f1d2558988c528671b0e1962943e8691ae21c9d88d13e2c45b8598b712c35d2303616644d0b0d51d22dcc30b90d6958888710c62845889f2461d86598a1967185c9b617e42c5b8c51d2558208d51863445c8c515a284738538b936c3547126d7b)
(k 8 23 0x3444c84d90b2b4658bf0cf4648b84997a2c426535093196378748b32dc26ca70ad13229c5887d234354748b730c26c6b889a162dc748632ac50ce31b610e20c588e71a227c444932761ec5b8898a542c46835a2e126378990e916e0fc3792f13e4dc6b98616e354cb12538c2e4db0cb1ae42c6a8e92ad7b11d17a6285c85991324c888a51ae216414888e71a229c9293611a26c6a87b5041ad170931bc474599321729d84c8b71d2354c30b7076314e30a51aa3145b8a732c21c5c9b610e42c628531361ec5b8e92ad99))))))
(br 9
(br 162
(br 171
(k 8 23 0xd516e33c5e90b16219e5985e97e17e6482cd13126918898a52ac26c5ca621962c2859ae1622e4598e919233cc31ba0fa4944c9c639c29c6b8b71722ac98868a22126528dd0931569185e9192162951310b2c429c295191922fc7396625e53c8f89f16e3a46a98624a718558d126239cc510d24a33c738d52859918528227683882ab2494868d5112524948c9125232918cf1ba23259892a623a434443a2218a50ce31cec386890b14a2fc838cb2262249a90d0d115a48c83a321ce9886899e3a4344748bf44414a8891d162264648a111e2fc739661366e88291311a71b0219e39cdb)
(br 192
(k 7 24 0x4d86889d9865ac1f8838aeaf8530e723c17c471190bc41c6f17e1ce92830d5f50c234538cb26a2e44d8c62be1bcb70871862ac6da9e1868585291d1863a48288733c30ca992323a8b85c8bf1ce53cc50cb16636c888a11ce8f8748c921a3148592317d35c5c8e74bc42cdd)
(br 195
(k 6 27 0x1191564f4829352564a49b92521a4ec618e918a20e89852a4623c38c74a3a13e6b88699222635cbf0b11421064f8bf1865c8598db2228f8658b924642c61a5e3747385885b97244c6b8bf1ba39cd1)
(k 8 25 0xa7846a3a324378ab1ae2be9184da6214e898450a713e5c8a38a639c39c5e94f2fc39c889a214a26c6899e11a50468a5e14a475170db13639c6491147c2f46a9110f64747494d11a324739862626e8598cf21a414688d71860cb4151f0c320c2cc6b85e216378a78c327a434628d14641868c89b1ae9888f067a9e898568a71b619e4d8bd4dc3a46795614a30c989231c697836d051661b6508892465c87199222635c5c97e1366e8e76ac42c6e9192822c25049b0a71043759111907450cc91190dd204618e32dc4656d26a2e2468ad0a71862648b9622d23245292323e534718bf4445046d8e30ea3a4b68d724a30c5ca6225a2e4528cf2324f4868d714e374a10a117a2ac738db31430c5c8b118a2846b91317e374868e734599))))
(br 177
(br 96
(k 8 24 0x4eca1882a324d45e8dd11a0f67491121a16619e4da261369584d9561261aa4d8ab1ac658e311d1ae30c898ab42c38c5c89b0ea3745296e1866d87188b95636c5c8e731426c5c8d52322f46488d0f62946b8bf1ba39c294538992ac24c5591f48c35c6f10532c494e31b61a22825c8a719223e6b8e71563a49e86f1c661b4a17244c6b88d1622643189f1064ec858a510519e3546893645c29c2cc62a4a264ab0991262944f90b1569186b8de32c44ce31b61ce4643e88d17a4ec8890b15636c8e8e31d261b021ce36c619052824a4598e910518636d190d1444414cb1111aa2f52507138c35c558c323a3750b0e317226c3a8dd156294b70b71362e46e8bf1ae39cc557412c3d8d711a2c44c89f1064ec2c50b14a2563546793610e26c7388314c8b88591714e264ab1131ae42c55a4617237882996226718db083252474059232762cc29c7b1ae26c8890b1563a46d8e330d69)
(br 141
(br 180
(k 7 20 0xb31354942dd4f0e9504988b113544c26c531411bc26ca721635c374738d750c29c558e71b6174348ad17a6285390b2864347386f1b6314b91432162fd1707d22e42c82881066314a08e91ae1bc918e32344944d8e71ba35c869a21a2495190d11661948587d23a2f4888d71c62dc678b91d2354c3)
(k 8 24 0x11d29a5e430d3b25650c9b9553122869492327a27aa088894314c50d25179282494619054d457c6f13d14e1866894121a495190c31b68b86195b20e858888c323a2f4718ab1ba5b8a091d1a2284988e71b66284f8c31664ac4451d11e11e6b9370a629c8b88b97e11e45c5f8db1aea785f8e744c41c898e933c41c5f8b30ad294918e72e429c6192523244474a621ce44471a3e16e48c829191ce42d2f1ba11930c5b8cf23e374738cb345a504d8cb2f23a49909b4946886297217e8b852a2220e3894309b10e39d130ab42c41c52a9e46442cd70919a24645e8b913e2946b91116e474718d51d21bc6798637429c688c30e2464628e71b6494658e94c581))
(br 201
(k 8 30 0x12514e5c4b091717e1c48f91928644c48d0715a4c4948b311e354658619d21963a4254d14446e84d8cb2324c50d14318a4642ccb71964c52b10517e27ce307391144c978bd0d730c4453b27a534678e91434c448c8c8c52861bc5392517a8389786324614c8b9191863550b1ba2c24448c9314342dc659171ce3549191324a958828cb38da507d186264db0c31d24ec2cd1d1252328994d0cb1d2558929ae3245f8e70d720e828858e9186918dd10b15639d0d0b9226494658d71ce9584c8cb38c30c5c89936d810d715a444478cb1aa33c35c5ca0e196598e90d129e4947391914e3a5131ba16632d0d10718a4d48c8cb2464946a9130e726d2b11318627ce31190fa30cdb5a444c858ad24a26a6a93123232c4c4db0d730c2264d93b18636c8ea222267188993119239c8c8bd1ae4785c9d223a30c748ab21638c6e96e1421668e91921a4c46d8e73155d)
(k 8 23 0x10b10530ca788f22e2cc8f88326e4ac42d1319e1bc648e313b22e5f8dd0b326a3745f8c5226918e706f19e2fc5b8e920a27cab0c317223c679b623a41433d131861d2314ab11120a468d72524345f8c91ce374414e311125e4946aa461726d88988995630c8892f42d8709b17a2944a88915a15a588510fa256b683e94220a6888889b0fa2349a8e22e4264688e915a2846e96e1622b4388b90cf26c6d92321a2845f8e74c44745e8991a26283d89b1964f4b691d25644c6d90d46424c2986f1a24448b8c342d99))))
(br 192
(br 141
(k 7 30 0x132598599a21269288d0b3136b98c50dd20c3188eb0650c4150d0b353c5052903629c39d132a6216918648a63a44c51122e1ae354cb0b717a33d190de2b2614859772fe3544995f2761aca78830d72fc8b89f0928a64386f09b2dc6795636c14a8e9c624a2268e9190b14142c50b16e1aea78898de1ae4f88c97a1825c8cf22e444718d51d236cc3)
(k 8 26 0x4148c9251ce4dc478bf23e53c5384d4b320a35c739294ac474888e744c42d5311320c35c6f22e1ae444749051aa3247398613b26c529131ae658888c31d232d311071723a4568bf48c1444094d222354658b71d2558649050b71ace30d5162434a08b92522f45f91112b29444c8d1ae126828898e930c21c61992374738a18c31ba2349a92b07b20c749050c64ec5ba4613e30c30c6f17e12c2b46929e18c5b89b14a2cc679560fa4944c9c6ab8618b936c26c2f4d70ee41c419131422c45392b0761ac4783e88705f30c568479362e47396613642c468b1246294630c52162885386f20e53c958b1192434888a11a21ae1bc9f07e23c738cf1ba4984d97e28644c85a2e1326585091138c29c14c87186414528cb1d2558d50b936cc1))
(br 150
(k 8 25 0x57c17cb728647c738831262ac2dc6f18963c45c89a6a1668585393521638d2f11723a4f83e91e1ce5f8858b717a5c88e98a19e8c8dd14920a4a4d7105226196838cf1b638c30cb32462228e88ea9a21648cd71aa3a430c6b9131ce465251bad28738a51c633c30cb30892e4414d723a48c6e86491d1ae2fc8c8d122683888917282a685f9aa3a45046b8d54941c444d352864646d94e23a36cc561c29c928d11963a462a621661c442d412864d45b8dd32234498868a2222e658e90bd3528c84c8b9494294e31b616e2b45c8ab23236c6a8e71ba2fc9b0e31b64346a8d114e3a48c9421324746d8b931557)
(br 210
(k 7 19 0x20a2b4528b68ad21a5c91111a24a4f47398618632ca08e95342e473a6231430d190c32f41868c88d15a314a192515f48c558a12622fc869ae27a50c8c8c51d21325e85f91e43473867a168981d48c8c50fa234c117a246564a48c9264314868a52dc948e30e74c45894d1aa44474a3a29242cdd)
(br 201
(k 7 20 0xd11ba1aa8688da22182898618b722637450a7a48c658a48e227a435290b738c434c51d20e7235310e71aa9286e8b924a39c528d71c6a185f8e716e3544994d252294658e314e4146e8bd1d29a8598ad1a2314508b917a43498a320fa434db09310e2945c87d0a61bc6889291930c8889d96e1dc6e91322e3550b)
(br 213
(k 8 35 0x11d11d47c30cd719e4ec29c43a5e20e4646f0b323c8986790b1b62cd3708924633cab0d72da45c8f91d14e4f8d696d27a47486a6216664832c7d1365f8e70c32261f48390b1a26b4a794927a3a42cca7a821c6828b721a20a26c528db2165c8c50a52f41664c8c517a294948e30a2444748b1474414d71232264446da322223a4928db1ce98a3615a6e8658d11ce2fc558a70d24d46487520a444a19292323144489529a0fa868d511d2046b87194a14a2e85b91a1aa30c5593e2c42c46b8e72b47486b87d18a26c73a6221a2b44a87d18a5c87497a374c1)
(br 225
(k 8 22 0x85864a0e30c8991115a3547488291917e6586b898a5e444a78e919e27cab12f1863548c8e717e928414d738c314db0c323a3a48689497223acb9432162866b855a262c49b8c91ce3741f433c9b16e48ca08b914a35c538dd2844948e8db31422289a3227a444928bf21a39c6e9a224a1f4738d11963a53146c1668c8d10d5284568ab1d2434414294c335c565370cf1b6435310b71aa4647d0b33241f4bf1ce1d25e83e91915a4346d8e72e44744c98a374c1)
(k 7 26 0x8698b2ee45d1d0cf4ecbc89f09b29c8c85b9a21a229d1309b2fc4145f8bd2e4414d711d28235d2f09b11a68cb98a523244c6d8e32862fc434c91aea789d8d7262324898e72224951f0a513248c558b117a2e4748e71926188c8d705f2cc5892914a1948f92b14e2fc829111b632c7187193b1ae838888b34342ac8c94f0be2fc8f8c91ce44467a2622235cad09b1ce35c9e8a514e1f5311d215a5e8534a50ea4949b8a117e39cb9304414dd)))))))))
(br 162
(br 171
(k 8 25 0x6aa3a2b28690519634442d4126219e2f5191d22262951111338c0fcc786f19e57cc3065a0a44c868bf1424c46494e39c17a535251aa1072c50d0c3414bc96d3124f42f5191961c49a91d25224a216838ab16e53c8b935196355410e7186988e90899564645e8d520a324588bf14a888898c338c16e508ab1a24c47398acc89891d18a2845586896e2fc588bd0ab35c538c91072942dcb91ce17242d050ab1bc44d171071122cc9888f17e6584c9250b32dc989111d2354c31ba16e3145088d38d810cf17239cdb)
(br 192
(k 6 21 0xa08a710723242d2514129488883ad623a29c451411bc5052f0db53c29ca7a2617239ca797e1d253ca099e282264b110b1968b8a09254c442cd708993639c6b9a214a27c26c978f64c4888b329e33c6a8e930c414dd)
(k 8 26 0x1792da2229a95f2162c2a086d961314445430bf24639d250db15648d17135282495311292225e5191131ba2e46b8e734426c3d8db23a2ac9a92f13e33c858b71723a46a98614a30c748c520e2cc2dc2f1a21a24d85289b33c89830d052e453d371190de4788585091e2983449924a354504a126e2b47d0db29c4a48ca3e1c6648e70d529e344bf1432568b8dd10b0992ac928bf1a2234918d718613614f41cb71ae42c918e326a8286d94e50c2b49e8bd1864949490b17e435190bf2868b87199237473b6eb183e9250cf20a39c6a93614a33cab0e91bc4145110b2c48891710720a658539254c4464a79231422946791f17e598db05b94a718718b31ae2e4748d530c30c828b9162314509131ae2fc6e8e734599)))
(br 192
(br 141
(k 7 21 0x2761f5051c63a48885ca32252ac883afa276b58444d144c2e4bd09b16e23c598a11d242ca19352642945047d47442c5e91935c26a50d0f2262468c8bd2164445b8e31aa3a4c311d3743443e8a71ae2e50d0558bd1d28e90d1ce36cc512b15636c5f8cb45c2164389b1aa2f4618ad156186355130c353c8f93b0b92fc2cc5e9ae1b6988b6a3239d25)
(k 8 24 0x2322dc658e913144442c42cb35641f52b24a39c32cbf09f16e14d230ad22232c748b717e33cab12523a6a8658a513e48c85a2e2262ac6f073a4a2dc6e93d2324449d93119e1bc8b8bf14e53c23d2b107222658d524c4745e8a71724c48291925e444748d530c44c829231867188586aa26314588bd10b2e4538c911f29442cd71ba39c226859112ac2ac6f1074143544c8e945c1ec448b32626582ccb72223a46a9860fa4944c9c6ab85c8c31aa6d82aca113e2344d8ad26219e3e8b10c524a4c88594a17a2c4958831366b94f14e1661923e86793635c5c8e744c2ac6f09912a246528b7172534829350d11d42e88d1052f4559111d26186b9312266586191138c1f4d50b936cc1))
(br 177
(br 180
(br 141
(br 139
(k 3 4 0xc350c6d8bf)
(k 8 20 0x12326c4746e96e15637871a5213653882888af2505350d1132298b693b26e4c5a30e721a4454310d42c345191051b64448591d28238c6a8e930c2b24c9192f23447390d3142ac3a51d2f24ec6b8d117e4348993123247d2512516650c498cb1b623a7186790526c26492a162be1423e8a714a35c85ad61ae3a4828e330c5644747d1c6444b713d14e4951913d1ae26c8c8e924a2fc738dd21a688558c31c64348c8a721637b2626a44c2856d17250c738bf14e2dc6e8a7a1a11130d19061a0a3746590d3443444c94121a6286b91313630d250d520a48c9d9131ae8384ed0723243497a16d284685b8961ec5983b1b62da358ab0b72beb588694e2da298678c31aa39c5f85f14e4d89a861a7a29d190c342c4f48c8e71ba434d10a726e63c898b309b14a30d0f10e0fc17cb910727c8f8cf1d22f46e8294a7132508c611d2646d8d121a62836c858c310b26d0f17e4ec509130bd35c8c91f49599))
(br 201
(k 6 23 0x24c8f1ae414304ab16e53c8b8a717e23a8386190614229d1912544c39cad16625e464a690716e50c92a5626a6a88294f32c7488391338c32c8990b0b330c528e34444148c8c5246434db)
(k 8 31 0xb6a16194918b69361aea098317a6fc2dc9793717e55889a2e4ec74868886a1650c7b09b53c2ac8311329c4d48c8c52869586f0a532c444e311736c48c538b91d235c859111b638cc310b222474264b30fa4a4869251561bc8b8a7106222658e311736c14e688b91ae38c7498623e33c9594f22e344539191d289b6e11744c8e9412464944953114a282494d71171665c84950b156d1885a76136a7859906226538898b7232234629434ac3788899624a718db0b91a229c559372222cc5b8e31d261b4a21635c839670ee48cad93723e12c30c63076246494b31aa2fc3e86f29e29c30d171d20fa9490d0e921a558a190638c2169293727a4a4988d114e3a48ca2616e464468c52861bd2b0c336c4146d93132d99)))
(br 174
(k 8 24 0x119226494738c31aa4ec658e90e91a2888888cb434414e314f11e33cdb10d14a33c8386f1ba4450b0ab20e1a25991324a30c6a882996166888829c61862e4db1d2cc841c50c929368584c9864c44785f9aa2cc2cccb1d22864646593123a30c74a2225e2dc6a9071964952b11320a718658c326239c7497218629c4c9b6c986e8e717e26c598c311a41448d3b2622ac4650d1d20c32cd1110713544d2b11132c44ce30b936c42c558e71b66285993513630c8293b0e21869485691a4c4558e911943423259a222862ad2b11132c2e4db0b321630c7496e11a718858ab1ce36cc56dc2864645989b44c9d8c31d243448d110d732c284e30b936c25e688c324a2ac8b86f42d9910b12535c9194f14e2fc989131aa226838b31d2166888828ab18a234a186f4ac414cb0c336c324e364cc1)
(k 8 30 0x2cc2cc8893117e4645e88911a2c44fa3a2ac33c828d526c1324da1619e39c8290b1923748c8bd16229c9307d1bc354cb1c620e32c7189f14e2dc6e94a2525049294f14e4c4d710b17a3a4418e72625c842c930bf2ad1710b22635c988cf2222324d8e73442825c9b620a47c6d90b1053445391723a07e5c8b70a71bc27d1119e3544dce91c66188584ca0e2b4b088316615a959130ab494494e314f32c2e4db0b70de618658ad3542cc658e314e30c8b8e23a42cc658e90de38c6890544414c42cd718a56c8b93716e47c5f94310b26c5985f0f61664bc8f8cf0ee27c55a460be44c87083a169d84993526e47c9785f166478679060d626d4f09b29c44c5b8c5232234a1a561bc444cb12538c6d8588a71a22dc598e31d2324558e730cc10e923230c4793711953c5587499e47c2dcac883a3a38d050599869787491a1c663c97a7611a42cd71072ce35d230d52fc42c528c33246e8e746da5)))
(br 210
(br 42
(k 8 23 0x434a6861a76314568ab192284739230a51ce315310c32f443434485a0a30cd70a526236c86a3215615a888d520e2f4718cb14e3a5131251252824c94d22235474a3a3744bc534b321a232899171062dc9285693120a33cab0ab17438889986232658659aa3a4344748bf44456ce31170e94748691926239cc50991ce414db55c5049291914e48c348d10b330c29c658b341429d3111d1bc33c8e8d51f44153b0e32344bc439561ae30c9f10d3247387389b2fc4644f50521a2b4508bf1ce5c8dd30443433d4f24a39c85953246172a09191d214e2ad0522217e8b84d8ab20c2dc738b13442e46a99611e17c679192463a45f9252cc6d8a09c61261bc438831562cc4f8b929a1c45e8cf2222dc6a8e930d1b)
(k 8 27 0x24c4d88391e2fc6e8cf0be1aa2dc5590e1bc1a24d8f62628886b94a47ca785f8ad1f417c478cf17e39c6b96610b35d050ab45c3a45992529c4146a8a796e6588f8e916e44c6a98620e44ce31351ce314619b625626c388dd19239cbe905087126918528361ba3188c8961d424c4d8b3284af8529561d24683a4c31ec658619b62be9d8469c614a39c508dd11a1ec5e8b115a2ac59a1623a23e598e91a253c9d8dd2dc42c558e71b6629821262dc5889927606cb59170de2ac438cb0d529420da31ae24a17a6291919650c73a261962aca188320e2985b9431ec33d0b1071ba444299170de2ac748bf25e918558cb136538898d720e2dc8c90b23ea984d91f2622fc688b911317c928d72cc294db14138c4644650b22238c598cf1aa3a48991730d1b))
(br 237
(br 141
(k 7 31 0x1dc928b713e23cca9a32d635c558871791d23746789f18c26c5f12512c3d8a1b0616e3788890550450d0b0e92822e46ea461968b8898d720c26c5b8e717e2c448c3b89f24c858cb1ae6884d8ab25e1bc5889928235c3e91f29e20c658a615626c6588329c4448b9072164c4a091f0fa345531351414745c8a724a4bc50cd723e2fcb31b60b7294e30af93650c3449f23e1c435d1911944c27d530de1a28883ba5e33c9a8b71aa3a48b8e330d99)
(br 150
(br 189
(k 7 21 0x1aa8589196e3a45c5191062ac3a51d0e73441c51110b35c18c748b730c4d48588903620c2947b0e22c41c43b11c49486919222a18869194c4444295131aa4ac658ab1ce4d8889c62626d88e8bd31430c445310e95045890b1c6468918b325644ca195325e16e618cb0cb3547488292315a2ac748bf44439cdb0c338d57)
(k 8 25 0x9b0632da2849911e4647485f9aa324284ad1412e453d611621ba4ec6196e17a2845056d16e534af88d1622383e91115a4a4b08411723884d9194c41ce598bf15a2dc538b90faa186b8811625048892522e30c2ac9f0de3750b0d71422fc73919172204d111313b4bc658db1c630c32cd51d22b2505250a51868888287d0ad1a4d10b322632c928d511a4d4718e90e9534470cb16e30c929722c25c48c8a11a244471111232988648ad1aa2264c8d110b30c888b11ae4645b8b950c1061c4588b344c558b717257c3d86313132c414d727615650c8d11116e3a4c312538c4c4db14124a24a508d12e24a48c91722285b6eb7850cafa1a39c5b8ab2463a426d1d0d549432d170331d2468a19131ae3a4c30cf18632c8e93124a3446ba3224a718989b60f627c5289b0be2ac679170de30c6a868a223750b6644745e98a55c49))
(br 204
(k 8 20 0x568b92324446a89b1422041d49511d2241f4c905314e5e85e8ab23a374658e31b61569d9321aa1f44c9111c627ca50b922642c6f0a71563a47191a29a0da4a8b90fa2346a8e930c42c6193b15632c508a51ba5b8738d114236cc506aa261cea185996e3a48885289b4c49d95f0d72622dc9a9131d26187491a125444e30e91ce38cc510532c4c4db05e8b714a618b319636d190b310f26c6b8a509b0be6191110744c678688c327c30d3b1132ac3791742cc1)
(br 228
(k 6 22 0x1d2354598c913232c5f8ad0714ac1c4b90c327c4acb10a52842cd230529662584695615632c6196e1132cc618b71563750b06b38c6d847895132284c51111a22fc4f8a71b622261861a4a284388e70bf3549b)
(k 8 29 0x1324d8dd26e4349e93111323c9d92b0ba4bc568d510517a388a1a921aaaf92911a1aa658cb94338c57cdb11111e2b46da3223220a9791d1864942cd1117a3546ea163a412c6191d1c62946e96e2762e46b91d26239cc516735223237473a260ecaf8a125632c2e4db0cb2ac2846d8cb0cb17c8991118c36c3891917a9288e88d5f426c8c9662264d4438ea23e57d3b14338c2f4528ad1862ac59a161ba30c9d8e32dc474558db26239cc53044145893514a2e4748d515a324a18e71ba1662dc529312845f840893464204528992f4264748cb15a35c3e94e21617c950b917a2b4508951c42e48c912142254c50c517235c6d8c91ce478988d71864685b8cb15630c6a8c515a4343552514239c29c5c9b64d88e8ad19638c838d51d20e286850b221ce45c9490d232928898a71963a4928c34c444c8592521a2fc739a21663445b8c91564145f8e34442e4db55d7b)))))
(br 150
(k 1 0 0x0)
(br 201
(k 7 27 0x2161ae2ac33c6aa262946e87b2564a51d14e1ce42d0d0ab1122884d8e219e418b1107414494d126215926c2fcab2f24c45e87b1625c468849a821bc5386ea0a172419172a68d8839591ae50c9a9252262fc988e72cc26d191d21363445f8a544435c5b8d532c444899c60812e4db04d27a27a4a86091a33c4f9250a62642e47d0e22f4888b71d2354c3)
(k 8 30 0x1ce4bc568c523e4148b8a71a24a442d3b17250c2f94f1d244439d3110632c528529b638c324858cf1ce354b094322e1148c8d114e3a51310b14e2345f88324a3443e89b13e6b85b8a50ea1742951d072354468e917a618dd10514a27a508ab21a1ae9b9191ce1ae5f8c90d12c45688c96d1ce31468a2622239c928db4c436c588e724a30cb9068a0a2fc648951ce464468892623e85093d1ce41446894a321ae56856a221928689e8e71a24949a9134c441c9a87d162204468d518a44471a3a14e29a528652e4c11d215630c7497a0f642cdd724bd957)))))))))))
(br 150
(br 141
(br 140
(k 3 4 0x2224c46b8d1)
(br 27
(k 8 29 0x9b30c598b9156734df883a824bc2343b14314c1564da9e2fc2344d94e1725e84dae62866b86f24a21a4148888f24a5b8b99132821c4af8bf0de0ec358e308a14c92ad621a1ae8392542c4148e92519639c718db1d23e8a08dd1d229d350b913630c738e92525648286a8b720a8e8a19ae1c634474a221ce4451313721a41ca092542c30ca08e94d5a51352226285f8cb45c35c6e8e70c32343450514f624df86ea8208930c4c8a621a3e8588de20a4346e96e16e4356b24a1b635c8e8b941c39d131411863a5350bf1968b8688a11b6294618e317e2cc479311062b4284b909b164264690e725439c890631042dc418a111e2e47111c2f4889253142346e99123a5c48b925156204389412524450b664584a09251b639c4350b25238c7487190b20a29d1d0e728626d1318a10e2dc858c54444ad1709922245c748c34d587)
(br 210
(k 8 26 0x1312be44c39d4313e1368e93b37e0cf26d4f16d35c41ca1b1221c38c6f1114d43a49da821365c84c8fa20a234888739a24d471073ada132af8cf26a3a46a98621a44d2511d20a4448696e21a2dd171412b257c6792f21a3749491142c2f48898a2224344690716e16e5b51d16d564828838b74ec6b888a262226285b8cb1868b86e9252824a488a160e9264538c34d41f0831592622948d0de1d29a83896e1f43a51d0ab194474a118a222898838e332436cb91ba39c29ea18d126a314bf0a517230c739292b241474883a3a14a30d111ae2864451306e9329a8528e91868b88898a23a494a09292228583e2624742948e9310e24a55f0e9624a184da2635c3a5350d731448cb91ba39c2cc6e8e332431439c9b2fc26e495592524450b16c19)
(br 3
(k 6 22 0xdb2e4739291a24148886f11a2da8e8928d114c4c8748b74ec6b873a261425053511117a628868e945c414748ab1063245c9351ce61886907292494a99172225050b665db)
(br 15
(k 8 26 0x20a344a194f2263246e8e717e2ac9286f159105504888e324a5b856c478cf5c44f8e322641ccb8530d16749b92512563c55871a5e3188898a21a2dd170d724a33c6e90742c30c7491314245d350b90ab26c6d88b9862cc6294ecc8191251ce4149d8e92524445f8e30e762ccb888a6235c30c6ba86286a788898a29e30c988e94744946894344c4ad1710522244c8ba6a0e2474749251b6538618e70cf2948f89f0a6186378618c61a23888f17e49439cb916d65c30c74a3a186988d71111aea191308d0de164949431b6a788898a2568b8828c52865388291122645d3506587)
(k 8 33 0x4149b186132388b90e92f42f4a70710ec23482a820710ecac8fa06926c388951721c83a88d10e30cdf87127638c6310511a54c97ae62866b8898e94d43a49a8de286928688aca1a374719112dc4d495a2e26a4448b98a2864dd0b0ac9320d42e8d50a650c8889f1d22c42c4210e22fc5c84d97a1361c4a70a11362f41486515a2283887608d344748dd172a08828fa1321c44a8b90e430c4149b18c2344dae62866b84c8e920a9a8468a7246324738ab17e57c6f09b49441c8292b2c24a46e8e32225b8888bd31432d1710d1ae4949491142d87))))))
(br 45
(k 1 0 0x0)
(br 171
(br 237
(k 8 22 0x2ac35ccb21644c8c8a10fa17c5c8678e7192444b30d712632d431111a239c828a70cf2ac9b0d714239d250931721f46489b1ce2986787d10e2e4830e736c7188988d1d23548f9860cb2e4618cf1ba3a47193b2dc44c5994325639c8e8d51d24bc8f8ac889a222fc958d52523a48ba4621a1ac89a760d620c4da0e0a5354cb0c3196828619c61ce6daf624644c688e924a39c88888986196828ad88fabe465170e91aa2643892916e9d86b91d2b24ec8b8c32268588291123229c8ba6a286718db0c51924146e8e717e26a5889f0dd2e49d86a8e930c132598b94ac3a44d94220a658619c61ce6d85686f19e2fc6a8dd1964d4ab095a3a5647193b2dda506ba1644c47891a5635442d071d21362cc618a72263a46aa3a21a2dccb11d186828619c61ce6daf60f9ab)
(k 8 25 0x6b136599251ce45c444ab0b35ac47d410f641441c8986f22e8588395b29a4c4cb1c61ae3543d8e9226618db0e70f62b4889051062626d94d0711742346e9324ec4bc6789f1ba2fcab0ab32c7188898614e30c529aa3a42324ad1d2763747196ed285e8a721a44c8c9310872c4418b715a2cc35c989421963a48890b4745c8db0b719e4bcab10732438c6497e37473b0e1922c4828832c24bc389352865346d91118a2342e8419861ba558858cf1b63747395a156658619c622642c8e8c33547488e88727627c678dd1863a47196e039ab))
(br 98
(k 2 2 0x2f423511)
(br 27
(k 8 23 0x23a898e91ba39c82882a561d2918ab12f32c1d2a09114d450ce313136c2cc6589b1b68c8838d115a39c5c8dd1aa858658c32462ac408dd1c63a4689112765b81687d2321a45288d10d4ec6b8b923a28450cb109b56418c5389918645c919052923746a8e94d42c48389924a4746a91142c23a588892c22e45083a24a35474867a0e1662f8bf1964bc3788e91e23868883a1a2b48f8a11564ac8c8dd1c63a4b7171136286b691911a1bc92a622762e4738dd1424c4b0885a4a24a888d511aa0b3215a294598631562fc5e85fa761aa3a488a6a0c6348b10db1965c88c94326a444978c90d2a785e8b915a2c47112321618c5f1051ce3246e8e32324385689b16218c509191720e88589b10e4684689b2166189788f19e27c618e91ba38cb710b2864d46591935d87091a5e41c899311aa2b4888829963a42b4e30d717239d2509316632d1911936c2e45089924a2ac5f8e726d6f)
(br 237
(k 8 24 0x8890d1112ac4d41f88f2da222a19192a639d130ab16639c418898fa3593b1231563d8648e730c3a48d0d5136294cb0d723a8284690538c4c4db09924a1bca08dd17245c6886b9131ce5985b9864446aa16162344749491122dac8852ac253c6b86b8e21625c82e4834642947d1112348e8435591922c4689422b24447191922629ca18cb1aab88a791d1ba38c6a8cb2762354110713636c6e8e715a46450a620a52b4a08e719218c5c8bd1562c42948b96e23a374990bd14a3244c8e71b62e45884a9561c8528992323788b8cb1ae44d3509923435c978cf2261ec74986232234588e31ce36d1f0a515f1b64d9350de2354f0e921a374a68b324a36ca761c21c528d71724145e8bf1ba39c354c9111216558858cb1d2468469c61ae3443d8e930c4348893d25250c748dd1c65baf60f9ab)
(k 8 21 0x11309342c658989aa2ac9592323a1323552511d20aa686b9132624750713136c2b4e31d21d2344328c910688832865956324748a72321365f8b91ba39c30c748e31324688e8db0a2204588b91922948c8e92842946e87d112464284ad1aa3a498839222414348b111447c4784d97e374648c307117c5311920a26c738a13457b0929262cc3e8ab132344618928ab2224eca68d50f641d0b08d38c6d84c8d124a2846d8e71864d83e93b1a21348b8b118624c718e92dc2b4588b913e2944483e8a528426d590cb474468648b114a8885887510e2084783911a1ac3d8a218644c5e91d2323748108d2329885589b12632c6d8b329c2845e8b109617c438b91c5b70bf1072b45586f12623c6a898996444718db10b17226cc31d223a374748d11964eca18e32dc4746e94d24a2cc5589b1b653b0e0f9ab)))))))
(br 180
(br 27
(br 98
(k 3 5 0xbd11a4443e8d1)
(br 213
(k 7 27 0x1591024d8a09422fc5c8b112a0e7654508951d2468bf88d11ce697916b22421aa1b462daa78829ae1723444c8211c45043188d0ec4a4a79415cc234bd0a51bc2f45c8a119e2b45586f11e222598cb20e48c6e8e32dc474b69431c63e84dd0d13b41d0b0d72628c8618b926a44c5f89528642c8c8e74944d45b94318642d17)
(br 204
(k 7 21 0xb689b0512b450861a2e35ca08b923a23a414990d2222528868d71ba2e44150742c45c8889953c24c8b8c31024447491a0b942c468a51bc294988a10c62e47d0a724a8c83a48d15a32c4d8a11ba2fc739a217a29423c4d87d2647484c9aa0825684c8ad1723886d8e714a264a111c4a45c8aca1a4148e8b128e584888e31ba464b7)
(k 8 30 0x2344d8ad1aa584a69291594441059507d4c4494511622042284d8e73443785b50530c50c918bf1061bc6e8e711c47d8f08d1d22e44d8ad0e44142acc322621c3e8b91aecb8889952863a492b120a70bea188113227c618bd16221cb892f1ae1045c8e2276b58a1a2e2222fc8b8e91ae37482a6a26244d190991ae4bc6789f1723748c8d542c434688e317a21c5c8ad1ce3748c96e18614a538a6a6a14cc286897e1264c8d508e29aac9a31350ec5e9730af936a7868b1212a264b68a14942fc6909b35c234528e71ba4346ba8625239cb90a51bc1365f8b91663e85c9314644d4a99113424343490510d2356b0e91b630c5ca2e1ae344478b92763746aa160ca1ec5e85ca82474408b122238c6e9192dda5))))
(br 177
(br 15
(k 8 23 0x6fc4349b18617eb68a70e237e6884da9e29ea187394768c4146e9252dc57c5b8dd20a3e88f90717e35c9b94f5ac4d45e9111366282f45391a24a5b8e71bc4146d8b7464474b58d121a4d4bc85ba7a346988a189923a564468bd2d64d4a68d51d2318618d12b23a49aa8215a2647d0a11d2538688b74642845889914e48c9d91129a5ac9a9311c41f4c511d14236c9186f2322fc9d91f1ae92b4a1a22768290d1ae5ac8e94f0d714c2ac6f26a1a22dc6a8b91c63a4c303796e26c390d52e62246b90d17ebc84c8ad1aa3e88694e1a24151907d3141f426c9914e2e46b8e2246186559432322fc5093b1ae47d256643a46d8bf16e8b84d87d1a22dc498c32222c50b)
(br 3
(k 8 24 0x18618c838e71662ac919051354ec26a4193b57c30c8d1d218644d110b3464414cb08d38c2e4db1250d7284528c31622ad0b08d2226286885ca4a15691855a264c49793707b4ec5f9bf22e47c264b30c929c46433d2520a1f4d19174ac2945f8a11566585991319e27c5c8d720c294558de22632c4d92953c474e30b91ce6d84d84da8642c5b9351aa3a473986c98a184c94f26c4385328220a9a89a9415ac564a1a4a20a6b86895f286324718e91ce618739721c637892907222374b71051ce3748688eada38c6d8fa0990ab494918bd1a24d84c94a11a438d70d7166324718e91ce618739721c6378888cb20e4146e96e0de17e419431ce374828fad28a785b48d50498859a3a14cbc8bca6a1a2899a309b5ac26c508bf4943744d90e35c39cb90e31bc222688dd08f1bcb712319e50c6e8e70dd4146d8fac98989134643443e89b31430c748db16e8b86b8b927624c618dd42d1b)
(k 8 28 0x5984da2621c528b91ae1c48c8bd11a3a4738dd0b343441d2b20a25e2dc4695620a658469c626a4447198a18a6d86188d37e374298e71252fc57cdf9a22aaa787d05350c4eca18e768c4d46f10720a374b713b26e2349aad626a2f48898a26244d190c310553cbc93103614e14989099114688a1ab268c4bda715950439c3b2e61c630c6e96e35c38c498de18623eb59a32da2dc6883b2e65e42e46f18c504a189914e344828fa26244d190d131448c949350a141c898bf21a4649d8d723e92b4a1364c4a796d28668cbc8aca821ce1d97310535c2e4618dd2dc38c6f0d119239c6e88311a17237875142318738b71ba5b4828fa16e29d191110fa6285c91d29a1428390d25244c8c8d717e4ec8fa4acc8618e917e8ba361361f4689170d724c2acc30f63750b)))
(br 45
(k 8 25 0x688a70a63748693d08a0e4a089923a35c14e468dd1ceb684149b30c1c4929054d4284558b113e29c5c853a863180ec4991a37830d5f1ae6cc9b9735ac50c658c345c41c8690526a32c6e9111c65b85e93522262898913464344445431422f45f8e31963a4839131ae37435d0d1055245b53d1231ce21c6ba4a22635c658e31d23753508d14e2c4234a11668e8b90c317248c5991d31241c9a8cb1ba38cb70b91121f4689113142946b931465ab0509663544f8bf1ae2f4568a50e71863e8b10bf344234a70bd2e448c928db1ba2fc4f90d1cea186188311e2cc5f8d50a62e45887d2da8e89891346417a30c8d2322e4558de28632c61a2e1ce32c4350522e41c9d8dd2222c4719192dc2f48898ad289186b9862ac6a87b16254d0b)
(br 15
(k 8 28 0xc91ce38c5e8a712544c5c895956222618989b61b66585f9aa3a41424d8d71ba39cad0b91ba32c618e32765b89a91111a62867855986474588ad14a23c4751f0ab4c447d1329e16e8c8528fa21a1ae8e9191b6508378b71865c88c92323a3286d9352329b8599073243547197e39c6eb4a24a14a688c908a17c5886910e2646b8739724743a44c8873124684698624a415350dd1ce4147d09b276b5832c9a8e92346f14345c4148691122e30c6e8e32dc30c9d88396635c6ea1626a2f4888b93144c489a32125474a08b117245c284415412222c47196e17238c858de1ba388929ae44c50c92a9e0e25388b8992223a48d1253144948691134444d1909b18a4d4928e71b64653109921a2dc719131ce35474986d2a365ece49b7)
(br 219
(k 7 20 0x712cc618498e71ba2f45c86b11e27c6aa162b4414cb1c636c0ca4c956232538354c31962fc748e323420c6a8ad1422fc6e8e71561b66593605e0fc2cc8f19e27c9d8bd0de2b4558cb10e374748e32dc2ac6d8691ce27c4a8871721f4c5)
(br 228
(k 7 20 0x11914a598e713e2f4af8c30c31ae39c898dd1aa858ad0dd1d29d861a46286658e306336c18c5095618632c6a9071c63a48d12b16621c6593b1423748388f1c65b8298a70fa1a45c8d12226285b9131ae4c46a8cf1a22b45288f1422e46e8e70e72fc9b)
(br 183
(k 6 15 0xa11361ec918c917e374739050992462b4898d520a444ab10720a44ccb058a262e4828d720c44ce30e736c4445b8d51d239cc3)
(k 8 26 0x7e23a4ed230ca20c3e8b935e5fc17ca10ab4dc47898a3e44c45d4f08346426ccf111172618618cb1b64ec558e34144c4839921c6324bf1ce2166e8468691662b415a6893114232c9b10d35c444988c31c42824d8c310429c6196d4742644d8c321c39cb694a1ba5c8438c31bc39c8290d2223747196e21a26c6b8e7226374829311f411e6b90720a3548890d1ba858868c31b63a485a2e26244d191412222e4c546c2ac254b319641c478d513e3a46e88914211e5e8bf1722b42e44190714232c478871ba38cb708315611e85a26132344d70dd26239c508e20952e42f84b26a2989490d20a5386e8cb1aa2b4a4894a1a4742e52526236c7d0a51ae4c45c8db46435c5387d1a26286b8c516632c899311b63542f83d8d5196558cf1062b442ca111323c5c8829ba39c39cbf26d93))))))))
(br 210
(br 27
(k 7 23 0x2849b10618c39cc3131186468aa90d1ce68829c6193638d6b0c316234426c9914c23a4da9e262284b68e74941c49a9ae1922946e90d1ce35d4309b24a5b4870ab1a42525f8b31f43747397213e3784d8a51ae2e5191432562fc65a2e1ae344478b92760a6568dd1aa858658b91ce414b08c325223a67868a46374888e32325b85e9110bd494c5)
(br 177
(br 15
(k 7 23 0x1612621044685316634453869162222264a504da3aa08af90e35c1ec318d51ce3a4c30e72e4374508e720a3e8889051b68c89a8cb15a2ac8c8b91bc3a46d8bf45c2e4718e720a4448b8dd2325b8a0911172344c51431724ec498c31ba4450b)
(br 3
(k 8 23 0x14242c828bf192374738509112625045b8a710e55889a2e2162c42dcab16645c539261ce414558cb22e958898b91ae48c8307b156378958cb136a78929c615639cdb07b11a2dc6a8e71d26185388e9664ec4d8e920a39c889250a72ac4688589b17e6886f0ab45c156858932563d86a8b320c2accb18a24a718db0b711a414689431922ac748e730cc10608199322f49b14a1621cea19a211a438d70d72864d46a8e91ce6187397213620c739051f432c6f0e31a22e46193525239c829111ba5b8528d71728c84387d1a2628958db2868b86b8b927624c618dd42d1b)
(k 7 25 0x6b9432da30c739231351ceaf9050b74ec748828b34441664989b4643447491a20a658c511338c294db0a4a3a4c44ad4d27a14e9a8bd1311c42f4688995b4565410e70ec4ed7310e35c43c5f8a11ae9284c943162234529251423186d8e72e448c738a120a3e89191120a36d1906da3230c718de21a3a46d8bf45c474718e720a4448b8dd2325b8a0911172344c546c4746b9131aa4bc3d86b91324c9d88898645d0b)))
(br 12
(br 45
(k 7 20 0xc31062e4568ab0e72fc5982b92614e1f8528b91ae8c8539191ae2fc8e8831ec1ec4182f07e3188c88d1ba438618e92324f85c88713636ca18e71ae478af8cb17e2b4295191722ac6f0d11b61c46e8bf1968b87391720a3745890d22238c8c96e2824445c8d13142b45b8a192630c588d50f654d0b)
(br 15
(k 7 19 0x14e234748ab12a314568588ad4c42ad130d74642947d0cf1c63a48c8db2842946d8c317a5c88e89b26e328599073243545e97e39c2b4dd1912e2344828b12c25046291115b4347488894f1728c8929191623a46b8c52222e4688e74c441c559051ae658db11338c344868b71c639c6a8e930d1b)
(k 8 20 0x42c4ec9923a2dc8290d0ab0d130d290d7464504b114d1c42b455a2622671892a6213644c618a51c68883e91d10617c9893b04b38c5c8db41c2fc568a535430ce904d91343c9b8871564142f8bf1ae658689131ce3145f8dd0cf4642cc8f25619242c4f85f172838d50a13a42cc898e71aa20c5ca1a1aa6585b8cb15637505105226718629b61b61ae828a11562fc738dd26d570c329e68c9e9490e94745349e9115ac35c89a3228657c8c8ab2d638d290ad16626483a162d69a85c86f11a2844c8d118638c74a822320fab699d21a354568bf13b53c464a71723757909510b35c8e91326a4c44a5430831c44a54f23e2fc8c8e74944946898a1861eca190b18a48c678dd45d1b)))
(br 45
(k 7 23 0x99136136558c511a0fa26c6aa262f4568b113e15652852972132438d704686e9324d8bd30654ca091742c1f53b15316620c5889f276314a70de16629c5f91f1ec658a09c62626d86b8a517229c598651922ac678e31d239cc3)
(br 15
(k 8 22 0x3195629442c3196610423c5f09906324c870ad4ac2cc7117220a658a19c61c63547491330c6d8828a1156374738bf19614a226538991866a9361ae44c5c8e7314434ac91119e4146e8cb1c64ecb717120a474c8883a8231426d611624444f50d1d22222e5190ab1664946b8b913639d3114316e658db0a538c2cc688e71561bc4f8e319e44c6b8d51d261a360e223414a689363145b9410dd42c29cab0e717a928558de0de438538be2e424a5e9ae17239c558b11ae26cb306311d3749910b18a504388b720e2643da7632c6d8a09c6192126688bd14e2dc5c86f15638c748e730cc1)
(k 8 27 0x1c46b8e72cc3a4c3196414868889352ac21c958c301e33c6e93b2dc414e311905f23e35a261c6444c508e9ae44c8388f16e2e4619171aa858439b60ca36ca790b11e4dc8c8a115633c6e8e70ab1965f9360d14c4948e920a4442dc6f1114d485898a8235c4a4a495926250474a3a20a5b4889311c453c6ba3217e3445386f0be2c4530e710632c6d97211a414558c91721bc858b71aa38c748e730c2e44a51d2764c45e8d72864d4898bf23239d251412222e4c50c329a4ec5f92329e33c6e90b45d1b09b09b0c61d44785344c26d3109914e5584d88217e3a46909b504264870be15a294509ae0a72ad3b0738b724d4f05f45c5c82dc7d0a62c46b8b920c24c558de1362dc9a94311a45c1384d91e0fc2f8c50de958898d717239c4d96632c6d8a09c61362645289301e1ec6b83f0b927c8585b91a4bc378ab1c633c748e730cc1))))))
(br 171
(k 1 0 0x0)
(br 201
(k 7 23 0x7d1963a49490d2462ac468e322635c538988d746429cc50d742c1564c91115a1043893123220c538a117e53c7393619220c5f8d50be2f45086f09944c988e715635c888b114e2986a99128238c9790727647ca188998a42c8c8d74941a4528e945c44c869311ae3745f8e73442f4418cb2e426c5c91725e5ac828e7232264db15f22e36c9191d2164d4648e31722dc678d51d239cc3)
(br 96
(br 177
(k 7 22 0x2cc928472822dcaf9171563144688993232c378509c636c35d0b0bd1aa264828a117e2349b0cf20a374868e734429c6b90513e294858b9156324468e31d239cc307d1362cc678e91ce4148885fa4a42c6288d10b136234d10a711e8b88b8a71a24183490b15621c7b0de32c6d85f9c61364d45b88d1c63a4558e730c5b)
(k 8 25 0xb31a212c3d8e909b4746b8bf0a12946e8b91ce1bc2fcaf95623a4693b0a532c50ce31b6172234748c91662ac7398612a1ba4d8a50be1c45c8871862324686f22e858ac92911f374839192223a47193b2dc2348898a12642c558832224642ac4a89f11a4385394a2e4658a19c636c1dc858e31662ac5391f30c4145e8a19ba4643287d106284678619b63542acbf26c18626d1d2523a49d8dd1c65b84f88d2226283e1322849d85f1722346b8ad14a21c588374992ac4f841d1329c29c55a2e1bc35c858f61aa2c4298b720c658889c636c1ae468831922ac858b916e38c748e730c5b))
(br 141
(br 27
(k 7 26 0x222989591ba5b4318bd142196374990994744754f09b50450cd70c31d24686188d29429461a2e32e3782948d17e39cd10a51a42b45f8690a21c4648e31663e88e8c329e2043e8a12b62946792320e2f4718dd2dc1ae5583194a36c418411c6082618b317e1a426c4694d0d25e85095a10626c5912a1424485b88f1663888e1ce2f4469111a26283189b10d2845f8e71ba1c4b916d1724c5191251ce4149790d2524446e9191aa45d0b)
(br 177
(k 8 24 0xb130c2852517a3242b55913153c8e838858a3a4c86908d1ce5285287117e39cd10d150429c528c319250c738dd05711a558c61963787397223a414b68b914e3e892868a0a4446e96e19253c98a3210e1f46898a25636ca1a2e0a71ce4d93508d47433d13143494414d70ab0c6354738e930c474738c917e5b4388a51f439cb90e31bc3a46d8bf45c50473871a0a4448b8dd2dc434538d11721f4c50c929e4c51907c5b4a19350e25241c53114e26a9289491147457d410ab14e30c418b113e21c630e72e4414b68b923a5047d0e31bc36c748dd17e8b8878e720a4448b8dd2dc1b6929171a26286494f2628c8b60c62e4498c32224750b)
(k 8 25 0x1d24348c9111b65e44d91d0b923a928929665b408a92a621362cc5f91f2da4ec3584d8fa45d6b16507d26c4691918aa789287d1aa474648ad0be2c45307d54c4c4d7088a3a35ca18e91ba4c8588e91aa4348390528645c6d93b18a5388e9c61354944a51918a50c738b12228985289b20a35c6e8bf1ce6888691d24a35c558c91724d4719131ce354749860de0e32048896e20c5388915a25444d191ae4c4204a09311ba39c5c9361328584c94112a35c9891a16e4646e8bf1564d4858d711a288678db21a39c858d71d2508c504097244c6b91d1ce928a18b71ae42ca08bf0a6588a78991aa4a44f8bd2e229c588d71724447110d14a32c6d90b45c2944d9051ae3745f8e734443c5883d9564bc5b8b913e324718cf0de354748e730c07)))
(br 27
(k 7 23 0x1ec358a515a2cc958cb15636c33c739051b657c6189926c0ee2049b0b21863884a8f62f41c8871d23748e85a0bd1c43183891a2c44b0c311a414d70d2192284568a51f4474b908e9963a4508e71563747196e14e2b4528990ca0ca3186f1560de5f8e71ba0d6508388ee11a1c45f91e2384683897a444c50a113635c5c8db2628c8468ab2264745c8c91ce3750b)
(br 177
(k 7 20 0x2925851329a41492853a761bc2651d0d235c11a6a8a14c4265111621922b4558e7142528418cb1b65c84387d0e245c1943921617c3786e8c61d40ca4c8f622447d2518a22e2645291a2286a8b72222e47498615a1bc5c8a51ba2845f8e718a688a0856a6a23caf89927630c468e90871368888790532c30c658e9142374b708d38c48ca19b617a444c50c91ae2e4988db46426ca18c32263746a90742c1f)
(k 8 25 0xb313227c418a71962347186917e2ac20cc31ae2b421c6b95f2c4208598871c46d8a197210e23c4f87b11324c558ad2223550b0648d51c47d0c31663a4558dd19638cb707d17a444468b93141129891d14a1c4468d71722fc738dd0cb132234a10e715a32c889a223a20c6788d14e4945fa0e4d8208630d21c4738dd17e2b4478a10858f65284f8be2241bd1910608f50cb90508e22548c8a51120e84950b15630c2cd111aa32c870c315632c748e30d24683d8db24a264478e31aa32c7d0c31724648e8e91423747196e11a2f48898a15635c9890d18a3446d8cb16e2e46e8e70e72fc2fcd50dd1ce20cad26c07))))))))))))
(br 45
(br 90
(br 109
(k 1 0 0x0)
(br 141
(br 113
(k 2 2 0x41c30d13)
(br 107
(k 6 22 0x10511927a618dd29a5648e92324a4c48685d0d61063d83d956106898a3a560e233c558a5226598b391d2824ec5092513642d4504da0a838868a09296146294332c33cad)
(br 115
(k 1 0 0x0)
(br 162
(br 195
(k 6 20 0x22241d1315623a4d8dd1d2222869170d10d132d0508c99e4c4b30bf2e43750b1191664d49e92f22e33c4d90b246474ac9291622dca08d51723a4c3)
(k 8 26 0x13633c9d92f2863144f8a71052dc498ab21a1ec749070b742c474dd10748c33c5f8a72cc32cb910d21621a8c9051022c48e9251315046a8b91d2618445130b720c2dc4f9362ac6e9231663a48693b09b1663144f87b20e45cbf0dd42c32cb911316e17e868c516648c8b90b20a1aa5c8e930dab065a0e30c868bf19e4a4588dd1d221a3a49191d44432c378b114e2fc498b90b726cd11071862fd3b11121a988658cf1ba41ca1a262568b865862888a326191d0a244c9593117e45c74925107186a088594237444c558b3186678749622262cc414919363a45390d22e68b6e2622b2869072162e45f852a2e2c4948dd1d214a2cd0508c96e33c5f90d24a2e4d1665631112aa4649e8ad2923149d92f1723245e90724635465d1d26228292882a2e19e858c49ba3a459c8b90b20a4bc5092b2da2dd0d09f14a45c5f91329c186868cb22e374588e92ad69))
(br 180
(br 85
(k 4 9 0x3544948689b16e658c522e16e6e8e9)
(br 133
(k 3 5 0xc51ba33c74907)
(br 42
(k 6 18 0x9b09530c648cf252464528b32461968b9410b73445e84d9ba3a448cb68cf26251ca69551a25848c91341c464868d141420a4f8829662fcb9)
(br 177
(k 7 23 0x13e194b692b282344464b714e33c5f8bd1ba3a447432c9b41c5052522e2863144d91944c196889070b717e3146ea3a50c5c9191d24142fd3b0cb4348b83150d17e2e48293d2da2f4a08e930c4646594ee4853ccb16626ca191918a20a5b888986564688b90d52fc6e8e90cf16e9289894d1aa8691769432c56498a1a2b4588a12763448986491e2dc44ccf14e19e5f8bd282374749250cb2322fc82a0e19e2dc4da5645d99)
(k 8 27 0x9925e18a4389b2463544349f1112dc5693b2c2284409411623445291717a186748dd0cb41c3450507498624cb914e08919e888d5111434839172fc226658b30d526c918e921a41c26cb722e2768284c8b711a1443d8950e22944089f2e22c45e9411d26186188e96e4ec9a9172da33c2e4a528624c6e8e910d4642cc658c91c530c9d88d2ce29ca1a26e18618cf23e3448c8dd0d543430d2f2461868b8e911341c4ec434c3415ab08e91332c4c49b186464464839132524ad4f0c34948b8dd1193a430c928b72da45d0d69419)))))
(k 8 29 0x4ec6288396e33c6e9230dd42c5986e94a3a441d050cf14a8c86597222212618c59a622549192928227c8b90b20a2268c8a51d261823d130b72468385b99e2fc8b90b1ba3a435489a1a0c5166868cb2da5045b91717e2f4678e930d6309f28e1365b8cf25e374918b30cb2944ed170dd42c74888a3222233c868d52523149192f13e45ca090b1d26183e93b41421a618cb20a5c88892516e10e5351d1ba156679230dd42c5988e94a2268c8e909b4142fc6597218326c4f8b711a42c629592824645e8e930c190a4a7650ca695518633cb693725e226ac9352c24f4a091921634426d310cb45c444a50cb23a45d291ba3a44349da0a10d226618bf2e4550ab19e16e6a92b2c250c9791f0cf4446891920a1965c917216374748828d543431424d11252232658bf22e5046795917a3a4c358da5))))))
(br 96
(br 113
(k 1 1 0xc5)
(br 95
(k 4 11 0x4eca19190de45c408b113e39c5b8cb)
(br 115
(k 1 0 0x0)
(br 106
(k 2 2 0x27cb9)
(br 192
(k 6 16 0x6e8e90a6a1650c9591335c414cb0cb3242ad250cb44444d310832264bc8589f2761f51708291732ccf0d124c32c468b313e204528cf051264748b71266188c9051362ac9594920e2cc6288f14e32cb9)
(br 177
(k 8 33 0x143464888bd15a194558c51d249430d0b1ba41c9893b11e4ac32d1314e196678a189f2aa5246288f12629c5892b2162ac89a1a16650c898cb256614ac8c52924c4679ae15630d171250b930c898b31d21668688f87511a26421c618be2ac1d8a124a33ccb69448ca18b719e24c9d8b31d243426c6b90b14a24c5589f1052e45b8e922e61aba12532c8c89f21626c5c90511125e618b718a374598e91290c332d0d14e19648c4bd0b11e2c48990719e29cd75441f442cd72a61ec494952465644989915a2f4508d118a2c4648b71ba3a48393110d2cc4c51126e16e4792b22629c67886867a0a4946191f20e26c5383b32c2dc658c31d25588e8c345d69)
(br 42
(k 7 22 0x35c8b8a115a50c628d11ba2e426d250994344f8a70ab2dc35c61a1618649885a0e07b35cb31d218633c62a221022ac2948590e2264d9430cb35c5984f97216e4988b89f2825b49d91d1562945c851126564749860ea234408fad284189b11a23c598811121bc43874ab218a4c8528a21325086489b1f45684f95333c44ca70891723146e94915a3a4ab0b724d69)
(br 180
(k 1 0 0x0)
(br 237
(k 8 24 0x9f1662ac648b71d24c4ac865a4a44432d170ab33c29c9313b2324c48891319e56447d171d22dcc310b23a1f4648ab29e44c8b86e96e3a4889590ab33c9d88c90d1ae5dcb693b2aa2265c9591d22dcc30dd14a30c9311119e234588c54c5990cf1564346e87118a4ec9189f21620c4d88596e3a459847ccb23a2cc8698609f42c65972226538658869862cc3e8cf35c19e8990d18a48c4d89f21619e558b71ba3a45985590d13617c8f8b313e2dcc3085a3a5c89591329c52430d851664d41d9070fa32c6792b35d990cf156232434c31622f45b8dd18a4ec958e916623a828a71050cf32c958a713e4eca190b35c2dc4bcc314a88b0e2262cc478ab0872dc2accf2762e48585b9261ae32ca191725e33c5595912654c5989f1d22dcc35ed51086a3a21a32c749862b28885984399689889a76222988528a11a2678a714319e3148590535d5d)
(k 8 22 0x4c94315626c4f9592164ec508ad1a23145b8dd1192e4748a71132162cc629ae2162849d92516229c5586e96e3a49891115333c2dc931312b244427d1913642c9a8bd2823a45b986db84688f1ae26c5b92311333c8589311715626cac89316642c4f8419d22dcc35ec42c658c916e4742accf0b724c3521951928242cac91117a2dc74986c38a78ab2a61ec538b327644c2accb1d249488865a2e14267893065a324c4498b32fa5dc91959226132328bd27642c5b8e930da5))))))))))
(br 36
(br 162
(k 7 27 0x4146b92522e434288a9a0e2549d8ad98a48c4f8ad162374748658d729c444b303199626c6b8b318a29c928b1276688538b34c44148c8d72e410e658b90cb5846b8a116220c6890b14e26d130a524c2264d8b318a27ca68b92fc738b085f8951562944986296e21c4fa22102ac85e86526432d410bf2c46a8b907d35c7498617e2c4e3)
(br 168
(k 8 27 0xe90ab35c8e90d192314599310d126c6a95914e1565b86ba761664986a8b32fc354b909907b32c5b93b0e22866b92f2621366a8bd2822e47498639c31413665a262fc838a114e534568d12762b28592310b2e43149d8b913642c5e88e96ea7844ccf4c42acdd1130ab48cb30b90c32dce9087276828e708f19630c598ad2466bb3223a1ce265251964c482833ccb20a8c8659aa2cc4948ea0e16e7488c8bd23a53474a221862646a88396e42c598e74357b06aa162ac7486ba0a45c9d8658e9136898679261665f852a2239c47c919611134646593125e35c5c8d51d261b0e17e25e659130c333c9d84a90d4442e45f897898a0e6593b25648c558464cb44d991ba22233cb3067a2624c4d8bf12f30c568c51a22e46e86796620e9190b107196444b70ab4edb70ab19e172619232161965b8b30c318a295110cb4ad870b73a432c838d1414738658ad35d630a516e30ce3)
(br 204
(k 7 23 0xb888c90d4a49e94d1d2102928b0a0e24a9a858a3a41423a839192c245cac8e31baa086589b18623441cc526a46473a620b135c659131d2314739a20fa16633c4989930c6a87b31227c2cc5110e294918b70c34ec1457d0cf2ac5e94d2163a51111d0cf44c6289593618a558b320a48c8593b1ba2e42dce9089996868568cb35c7386792f1662e47392316e414a08812162c45f8d722e3a4c30b738d63)
(br 113
(k 3 4 0xc34c458941)
(br 177
(k 7 23 0x26c658889862cc7488896e2e43545b8bd18a30c5894129a45d1d1ae39c32c9e93522e2ac9b8cf1a220e6ba0a0d620c6ba7623a30c678e742c41c658b74ac4148688698645ca08ab052996888888c347439c9309b19633c438d71ce8985b8d74ec474618cf1ce85b6e16630c6b8e748c2ac8289b1ba47c6b89f1262cc958bf28645c4bd2318a1ae8588c96e4ec2dce9119166868e70cb1aa4445e8e930d87)
(br 237
(k 8 24 0x508a79962c4648d514e56432cb72761969888c8dd166678529261aa2ccbf05f166918e70650f613e3893b11a2dc444390715b4589411723149790b1ae2f4749861ae504388a1222324588d514e14a5b9592764c432c5b93b13e54c839232163745999e16649844c9b16e2ccbf1ce0f61943889f1192dc4d8b918a262b6888932232828b128242c6b8bd1d261b6e1d232c868b119229c6a92910e4745590b0bd26c464b722e4449d8a18b326a3148588310e29c4da261a24985e89b16e2ccbf1ce18a2cc6a89892f32c858b11323a4c361c4748290b1865c4b08828c918626d191ba24a9888296619633c5f90b16e8388c9d207d1365f91d2b248c6790b1562dc30ce944425e6190b1ae2dc6e8e74357b)
(k 8 20 0x2164648891724635424ccf166232658c90d7414748b70524b714a2fccb4744746a97239c23460c9f12644c9283893619465c9516218a4c8bd1d2618628899963246a93b21621c4d818d1d2dc6e9312462324c4838d113e2dc5993b216374cf0b324c4444d8b32fc7381ecbf12a2cc4c8b91ae314858bd1d261b6e1d232c8890d2461664d88696e19e8b93b12542c498bf0cb14e2fc6b89b18a42d131ce09532c528992163145887113e2f45b8e930d7b11723a2ac6b89f29a4ec8584d96e3743253124614a2cccf0d124c354888b32fc7384689b1262dc2dc9f1622544c8e930d87)))))))
(br 231
(k 8 30 0xfa11e528469561a49d92322e3246a8c516e16e4d90d10e29c4cc8c8431d24dc95829ca553c8693f0a650c434888479aa524284cf15a898868812ac66d07086956988558d22624fc8f9072860a643936077264b311920a6b9961562ccb90929560ee1ba9993633c3191342c07e29e479964c49d8b919e35c8984c96648c4a8ad16226c1ec7714e42c8304794a1f4468a718a21c86923162196474b72765645c89b17c35c839231562cc9885999e3544091723e29c9f03e99e294858dd24c2dc6a8712862e48c89b17a2c4a693513e35c444b32fc7384387b0b12fc4d865956534114d50e22dc32ca509d33c33c5f9661663549f14313e14ca795908a4dc6a93525221c1f8cf16e4ec9902f57744c2951f25227e5b85ba764dc738be09b2dc3151748c2fc2547b166498928389aa5c88f84fa1a2e48e93b4142ac33c991aa2dc5ca5e2324350b16123a6b84f9d26185f859a0e414e3)
(br 162
(k 7 25 0x2ac21c5585291e41c6b98513614a6a95532c314568e90f620d0b0e93742b43d93e1569d82aca50b721c6e99e142538688a10e2314868c92cc44455a621362ccb9043996354588832be35c464cf23e4344690b1368985b92622626c598d71725f8e706908717e6589b1532dc4f8ab14a2265985b8a21025e82dd1113e2f4b68a5246614498cf264445591115044c4d50cb414354b90b72c4858d71d261850ca51862dce3)
(br 168
(br 113
(k 2 3 0x1f4568a5)
(br 192
(k 7 27 0xb711e2ac568d525e33c528d10a532c7489e8a118a2fc539490a718626c44a1a2cc49a3a4ac5c8858d5256838839ae21a35c528d14142fc6b8e914e4d449a7621a32d3109fa22614ad9250a23446b90b252284498a711e21a568bd16626498867a0e2c4738e9172898749ba1ba23a5b91f18635d23)
(br 177
(k 7 25 0x8e84951332c355311ba4345c90b12f30c2cc61a4611932c8691720e27c418b91662fc4989b28623a2fcc3216156374b70b318691b6e17e4744350722e2e4508b12163446e9310a519e42d136642fc658cf1ba2cc4bc598a520e42c33d13445870ab4ec27ce910d166828e70ad19648cd7)
(br 42
(k 8 24 0x6b85599e21a5989b21629c3e89187d2dc284749aa0faac8538e94ec2ccb912616e2ccbf1ce25e0ae658a51562649e855ada5045c8d51622f47498619e494648bd20a48c2ad0b2c223a4c8ad08f3a4888409aa45c4985b8b32fc2fd590d71d29d8e707b16e294559411722646a8b117a3a4c36dc30c8f8b711e27c45cbf0a533c106618f60cf14a6590e1aa9885c926172598898b0ab65dc8383b1724ec9892b53c738474cb15a6b8749bac3830d1317e17c498e711333c9590b1a22264d9230d52e4528739661968293110d15a6b8bd1ba2462dc4d91341c748479292aa4344f8b94657b)
(k 8 24 0x14a27c5b86920e344468254c32ac748dd15a1963e8a709f2cc132618811c4498254c31662944993b1a2374748c623a30d0b10719630cd710d1562c4b08651aa4d8859292322046a97239c2dc30ccb16639c6a93b2fc222678ab1072dc8b89f14d19e438899261669190b1d217e9d8599721122cc264cb14a2e427ce91264bc9890b30c30d051ce11332c8290715a6b82ac5988f2626595921a1aa5f89f1362264992927648c374b70dd42c474898e92ee464988cf25e42c49986186828e70679962b4d761c1aa2e4749862cc44d1d10e29c6b8598ab33c494889371564344d95517241c4c4d515a1865b99616e2cc5592639c4346b93b4142046a8b91ba47c6ba4615653c4f87b10624d0b5eddb)))))
(br 180
(k 8 24 0x929072220fa5b8899d219686865a0a42c3a53b0c51d2ac85993e1d25c85992512532c568b135c26a26c26d1314a2e4cb13e42c749aa11d32c8c90d15a48c389592163746889f06b1065b93b45c2849886596644c9d94e1663749305399626c23cb32fc738508a538c0f65f91309b0f62045289532c4dcc52822828292f1370ea4f4a09052cc444ab1ae2e47185f8e33542dd0b0e326417e1c4cb12620417cb71aa42c44a1a17245c8c9315b4164bd1623a4c3)
(br 192
(k 7 24 0x1f46b86e90629c3d84c8c910714c318a532ca786b96650c19652a6210621c464b333c3545997219e26a324cb136234629432163a486a261a2374930cb13619e598b913e5f8e70289964bc6795917e0e2a181dccb26c9d8b721648c32ca512612a4f84f8bf126598a19ae2e42e44d8a50966a8b11323a4c311320a30ce3)
(k 8 33 0x13119e2629a9110c51f46a88d10550c2cc6a93626253867a2e2664f86ba4620e2acb70ab4ec37467ab211a4985b89b1665f8e710d125464b0959119504445051621964445885111224c46a623a4c314114a284619c61ae1ae224c31ba524678e742c464a192b0e24348388f12a2cc4d89f0c32dc27d230c342c1f4a52b22849d8a715a204588899a216e6e85988f3a42dc33ccb16641c9d8a12fc475050bf1d2464b91ce10532c5692335c2cc3148f17e7186e19e3a45591120a1a432cb91131ba41c9d92321c4f90b1231124d8a70cb24a6b8659061962ad0d22e16e4984d8b32fc73888894a1a4c4a088116245c5f90b1ae3a4c30b738d63))))))))))
(br 78
(br 141
(br 162
(br 192
(k 7 19 0x26c4ed5f1ae2229a94131250c5c9231ce3742f5071354144142f51119e3a45686797e3245092546424a61a2e36c324618e742c43461892a82464648a511a39c24cab0b348c6e8e32dc26c6184d91a284418db15627c6b8b91ce374c5)
(br 195
(k 7 19 0x9885b94a38c6b8bd18a20c1bc469862be30d1306f0b733c5389f46430cb923e0931945294d1b62ac6790707b1bc6b8b124638d0509b0534144c91723a35c8f0e315642c499921865346796b23a1568988ca4a53c5390d22e26c838b92fc6e8e7)
(br 180
(k 8 22 0x10d11150c4688ba4a414415351d21424145f9254642349917d07530c929491d250c9d8b918c83892935474738619c61726d86b8e742c41c2e4b322e4a48892319e2946e8e32dc2dc3e8712622e4538db1ba39c508739a23a45698a17a0bd53d111625b4b08e928226abc8b08c32225049dad625248c9a97919e8c8a091929c434539414c44c5251311414945c8ad162464a10ad142434838dd17239cd10c336c2dc468711ba36c85a2ee482cd5f20a48cb69171ba35c9a8e912317e4145092546430c9910519630c9d8c91563746320e21a4d446a3a1863750b1ce1867185f8cf0b341c8c8a50ab374918e32dc6d85f9231561c44f8a71b6374738a10e7344748ad315ab)
(k 8 21 0x6789f30c6b8a710b4bc30d1d08ca6eb58bf10b494495131052825c8d10c310535c5f8e31b641892892a3a29c6d91f2844bc2cd5f32e50c8596753c295171ba39c504a785ba16444688e921a35c828688871064c89494e17e718db22e19e234558629ae3246a8e31a22fc5391724636cc310537473b6e1422fc2828ea0e20e9188d1132648685299229c2c45c93b1ae48d050a538c6d91709f112294ad8b319e6149191d1c64946a859a261ae8584fa2e36cc31ba39dab))))
(br 192
(k 7 27 0x47c2fcd12522f4508b91ae4aca48e714e4f44451d1ba3a45b473a1a1d2a084a51328639d2531224683883a0a0832cc5283d97a41c478a11d22b45c925464284db0e71b62fc5e9231ba3a5170b917a3a46e8c91ce858828aca1a2848592322224a2851913245c6e8e32dc4645b86197e26c508db15620e6b8b91ce374c5)
(br 210
(k 8 27 0x23a388e30e32046b8dd1ce1ba67861919104504ab11920a598a0a6a282474b10c910630c504d72266589289d9aa45ca08b91c6464a11d20e28688e861907136928c52322b45888d1d218686a6217e4746a95922623c3b88729e38c5689914a3a48ba2216230c678a114e2fc8b8dd1ce688629b62322642c54f2c24f4868a1038a3a538948fa216929171d226a18a53892a264647496d29e4353111921a45c378e34441aa42d492464d46b97d2c2534b892f2ca256c790527629461917252464888e91c6a0830c830d72345091919645c538bf1ba39cd108d36d63)
(br 225
(k 7 22 0x3b83e9662fc49859a5659c7383e99620c4f85994e14e1bd1307d19626c4988726a2985b9c613e264a98b30f6354c3083083414538e30a639c5f87611930c718dd1ce32c678c60c52842851321627c8c9611ce92824cbf142374739a20de6d8a190b2be27c5fa2e17e192659351ba4146b9431ce38c41423c9b286598658d114e4951914331e54d0b1b61b630c5fa2e0b94148591114e2fc6e8e322e5b84c4c91562fc5c8dd1ce284264d131563)
(br 177
(k 7 21 0x1c432c8d10e1bc738d71c62ac3e8bf11d29c35c61ad60e29294f16d1962fc568d528639c9b02898629c658bf2da8c8379b629e50c5fa2e172324588e742c464474a126a5c4588dd22238c8b96e1662dc649191562fc898d7172374508e708d344c5)
(k 8 25 0x992c229c508e353c1bc718991ba3a54107192b17a3a4b68a72c2a794d26a35491ace1325895309927c29c509231323a48cad617e32c4d89310e38c858a633650c2f8bf06f54c4f8992b227abe8599264bc44c8c8d75ac6a94130c262628b728642c379910e24348c9611ce928889251d24346e8e7344314db0b71562b45e89f17e8b8598a0a562644395313e0e21bc438d516e60c222b693e1644c8812822f4c309f1022cc5886f25644c451411dc1443894e23a504a1097a9e4ec539130ec30c5387d1261ae598a129e4ed6b0b319648c5286f1d2186718dd1ce33c630511352843892b1312fc8690b1025848c8e7494132618cf10b4949e8e921a374739a211e0a65fa2e36dab))))))
(br 36
(br 162
(k 7 21 0x26c6b8679421ae9791111130c30c9f0db1ae8f9170e92165290d08d222196418e915a8c850861a3e2046d8770de2dc7d0a12e433c6b8a529a48c838bd0b12e4378d51c6828a097110e32c509131c636c8f0b7186314c912509b11e3148b8a193e1f511192174658ab1aa2b4474b70b74ec474d717238cbf1ce25e3a4dd)
(br 204
(k 8 24 0x8b8948be936474bf2462fa9a9550b141444c6f142324224ab1ba1361665fa1a196468e906197e19e5989894e28430cd11ae48c474b920a3a456a3239c234e30e736c2f4264c31aa2ac748dd19239d0b0d71864c4468ab1b639c6e8c9142344c51331021c4658870a6166a78505111023e96122e17e9d8990e3374538a12dc41435cab1422348b8991a21566e8c910620e2acbf14e19e2948e8b714e3445c8d732c738888cb18543c5f88920a33ca695921635c4450d06599e988659aa6188e8a538c2f450cb936d63)
(br 177
(k 7 22 0x2222325090516219e8b8d10de434718558e322e35cbf0e322e2648d0e33246d8314b714e35c6786f1aa2fc71871956618719ba39c44c9490b23245c588e92222cc5c86ba0a43424cc910b4ec4142ad112163445f91730c6e8e70ab16647c619111ce35523107286718619b6d58319232262ac465250bf4c4588929a22cc374469d21a232c43a22136868e70cb0cb4444c8d530c18ad69c636d87)
(br 189
(k 7 24 0x4786791d29e136559964ec6e8d70a648c4c90b0cb2344643918a0b34648690523a3145c8d721632c468a724a2f47115a39c50ce30ad1c66a8739b619e7482cccf19629c5f93b19242c718db41c5047491125238cb08a71ba284b7)
(k 8 30 0x22224a5f8b91ae1425985fa3a1868686f192414a48dd09b2ac355410a723430c46a52172748b089891330c528a097248c648ad1d28c8e713538c4d4db0d11ae39c5e8c942c36c838bd1d22b44c8d13142c4a08e90bf444948a71ba144388a111d11d4451911d38c4ed612dc17e8c8b318620e659432fa504508d525e2269a93b0bf45c30d050b31869183889b43441c6f192374224ab0509963a43a4a52b21a48d1ce26a718db0d11ae39c5e8c942c30cac93b2163747486e9c62ac30d612dc4945846e8e2264648a11a262b5607d33c5c9231ae1565e8b720a3742dd1719216620e4d8ab2fc4c8a70a511d26c5b8b91ae414868c932c7386589d97e2dcaf94d09916e978d530c44ce30e736d87)))))
(br 231
(br 162
(k 7 19 0x13618a5b8e90fa2e4418839112fc538c910d3742ad050a51363145e8b91622dc41d051112fc868a12cc2dc538bf11d41ca788910616e4d931156294464b30ad35c5c99639c2dc2fc679965346885f89796617e5b8cf0f644c27c870b7295110cb12333d3111f354c311d16144c8394320a718828c31ce284db)
(br 192
(k 7 27 0xfa11d1aa32cbf30c5590d10e1962848d15a21a6b8b91ba41c749050d111e1f49e94917229c2988323a32ca08ad11328432d051ae4346e8599564d85c8a528e4ac8385991133c408479072f44f85ca461863792f1423a4568c911a8c8e708d186718074c31ce4ec439b61ae30c5c8dd19239d0b0990ab32c838e31722b4738619b63a4c513b09b2ac528e91c61d26e8a709b14a414958510f65dccb093142294739662c239c588a12e4b7)
(br 27
(br 180
(k 7 20 0xcf15611e1a46b97e2dc2dca513245c26c7d0ab3242aca710e2e42fc830888fa5c4988b11a2284b30b705319e43883166264464a511d45c26c7120a3445c8d732c738378468e22c46887b25e252444cb20a08d1061948b8870ea1ed1d464408d713f13e13e598ac88a988899aa61821d1117f44c8390514a718b68c51024dcdb)
(br 174
(k 8 27 0x14e2ac498d117a17c6b85ea321045986914a2824ed050b71f424c52992196418829ba1262ac2ccb72be314a189f22e4ecbf1051ba5c8598d71aa20d2304187b19621d11162504b090b2862761c5310cb4bc1c4d51ae618618c5286294e31b639c2265f8589ae374748ad1431f426cc50b729c648871060b70b726c41a3a2946b99622632cb90bf1aa262658b718a48c344a50632e49d8d730c738558bf1ae2e44d888a0a1f4508e72cc30c898a538c39cdb69426c26cbf18a2dc528990dd45c438898fa29c6488307d26235c5299622632cb911119e29459d3120a434a692f0632e4474d51ae618e707107d4c44194327a554a3935246414508e72cc4bc898a538c1c4739b6cc8558cb10726c44c6e92650c315230ad42c4189f16611e32c4f92b2466b8858cf21c4c4508b11a25c865888a3a264ac93b16e3546b98625e50ce31b639d87)
(k 8 21 0x33c2264d97e314648b714a14a8b8991131f44384d97216e538830d71112fc828a12cc44c44c9b10654c8b95b14a2cc5c8d732c738688a19964943795f0cb4bc264cf17e19e8b84c9112da5645c8b71443448911929427c4bccf4c4474d530c1a45e53526250c529c60de43c479b611e4446a8b71d2344648838ad16e45c888dd2fc4386e97216e5388311117e284869052cc33c4d9072622b4418a516615a6b8bf1a22e4cb1ce13623a658d717e224599590bf196344a195944427c17cb3159115310bf354c3113186166478a538c0de618b936da5)))
(br 174
(k 7 27 0xd523a1063e8e24ecac8690cb11e41c6a8d72fc464ad098a6a5888b93520a318a10a721c20e8c97226a2e4a51ba196648898949ae91861a16286718e706336c2046b9561aa21a444c30a7344838e91b638c8d0c311323c858d515a0a730ccb0b32ac73936262584285251323443894915a3a4c50a52462566590b20e3747488896623a7183e8930a26151913b584b7)
(k 8 29 0x9ba3a07d2fc52a222f45c9231aa2c42fd551314a4226a1afa186a08498c31bc4eca10a132446430ccb4346e88ea0a13e33d0b1ce286718619b610235cab0db1a2222354cb1922c4748e31424685386896230c6a9051ba48c5588595a39c9b09b11132c718d11662fca48ad1b639c7498a18a4343753328e4d49593d1aa41c928e91595845085fa7623a445192dc2f44f8ab16e3a45c8831a220e45c888dd2fc2ac990ab29c4747483ea322f4888a720a5988e95b2862fc4193114a2cc5c8d732c738928cb2262c468847523286534bba222862fd31125354c311126a2948294338c234618e736da5)))))
(br 162
(k 7 23 0x42c35c8d18a2dc508379361ae8f8d10c32cc1bca70a727c32c7d0e32222f84f8e91ae32c6d94f14e4188390b1ae16641ccf14a3a4568bd0de8c85091e1560f65b8e33243146786f1a217c3e88d286284718d711e47c838db4dc41c8c972232166659072222946d8cf1aa38d0518b13614c9e959135354a48588c34c4628658b750c4649aa561868b861a764a46b8b91c65f8e712f1c63a4dd)
(br 192
(k 7 31 0x10e2224d8598b113ea188e91a2b45282ccbf3449d92b2462e4828829ae0b320a2e49b196838dd08d3a432c618ab4342866182f8bf32c26d2b17227c918a11d22b464a321a22e43a4bd1ba3250b1ce186234e30e71726d81ed110c332c838e315a39c6d8e917262824a8389914a4448291706675cc4a3a3742f86f0d65649d8ab0a648c8594f28627c498e30591022947190b2466184d97a1862fc528e72cc39c508b12e4b7)
(br 174
(br 177
(k 8 23 0x17e4644d91111a1bc558a51724348293b0b948c44d0b0d120a38c539ae21632cc91b61962dc4151111a3245395315638c9b91717e0fa6a9861d26e8e70b32162ac7490d26e1426b8dd0b941464859a5620a4946190d23223c688a71ae2fccb0b312618a618d71aa918929ad226718db1ced58a086aa6a1964694320a35c6e8e914220a4450d1ce1369d86ba4638c444619251563a46e8e31425b88e8a11a24c4c5074a222b66594f1424c46b913464314618b71aa3a46e8e742c2e4db6644c4928839435648c93b0b742c32d491662327485b8bf4a4172899432163745992616e32c32d1d4447388288896e264858d71aa618d69c636d87)
(br 237
(br 189
(k 6 18 0x6b88c99e30c7482fcc310e2b47488d4446e8499921ae8285f8c32e435c6185f10e23c6291f14f45c8389897e11a8986795a2e4cb08f20e718e70b936c474589111d242c719070e94f42e4a1111494b7)
(br 195
(k 6 16 0x35c48c5e99e2dc6e859a0a1ae5c85ba2e32441c6e8b31565f8a71312322fc5b90517235c6499639c23e5991716e57c32c5ba5e354c311338c2e4db)
(k 8 28 0x2862926589915a1362fc48d4311a3251108d45c4d488a521ba4d5051d211a38d070c31ce3250d0bd08330c30c9b24621c3785993e196648529d22b5190b936c23c6b8e717a3250b18924a2fc5589915a3a4c514d162434a18d51021c4509111114949588899627674852a325b82fc9b1262ac20cb313112c5283e9922262f86590e2e48293b0ab48c26d0b14338c6d84ecb70f611a4386f20a2864f92f14e33c505190cf14e9883e895354c3107186284688b135c414749ba39dab11723a23aaf91f256554a49372764bc918dd1924f47388b91a414718888711aa235351d21d2445290cb1362b4838ab1ce86829461a225549e9411ba38cbc838972284b711d1423449898a0832cc6582cccb30c234b70ca1bc4d90d11d2e482865992285190b936c2f4618b71aa3a46e8e742d99)))
(k 8 24 0x28645c918dd20a4dc7392f09b4744bcab1074ec9492b11124a4f45e92b1ce324918d51ba415351d2196444ac85ca563747493b2465b88991120e7188e8e321a5847398a07b0a2618bd1d22b45b8a14642e4db0d71862dc748d51ce85844cbf1564648b8872162945c855a0a18a6e86b90b1ec6488e8870b726c529052322e46b9961ae32c830b31ae35441a4617e32c91865a0a3242fcab0a55844094111117e988d71aa61883905226718db1ced589a925286414468dd1423445685f8c32462ac828c911a8889a8714a450c5f95f434748e711338c5244ec61a22204588e91ba23a718a12dc284689412626284451d2c25b4a7852a2e50c33d3108f4bc748ad4642dc2c4d118a3746a8e91ce8585c9b6cc844c9b2162645b90d2a650c418b30cf3a421c4189aa262e46b99623a4ec5f9134442fc538872be27c378b71ae354c312f286718e708f36d87)))
(br 204
(br 177
(k 7 21 0x1562f42acb71724643e86511a2846e874a2e166688c91062263548385b9565f8a70478712dc33c9b14a29c688b91ae658e703e996614739352b250c828d72761965f8438a74344f867a2e0e2858889320fa6a98616e44ce30c31ce2e4db)
(k 8 25 0x988cf0e23745690707113e888e92761124691d1ce11a718468a121c50c9a9ae1625c88883e9aa2848288f1ba2cc568e726c2943d86f0b330c748a709f2b48685e9720ba3288d20a28464a3226a234db093186354748dd19239d0b05fa2222e659071c62b4738db1362e47498a0cb0e28e8dd0dd38c5288115a3a42fd3b0711bc53855a4a0e25c8a111d2828c96e1662644f90d162324528bd1ae2e457d1d20a37432c8d09b2ac748e707115a39c5e8d5192414448dd4d450ce31330b34ac918e31ba3a41f4388bf286144cb1425b85e888ab2504718e90d1524474451421d2988b931444c27d112c250c2294f0cb2dc4453108f4bc748ad4642ac6191319e204688831aa3a4648dd1ce858618b936c37))
(br 177
(k 8 23 0x13624c898c909b2fc2fcb910b20c3a48890521a598a70e92224648690517235ccb12510e1bce31ce1726d88691928224cac8ab19e4d49b8e709948c8b8d51c636c8598616616e16631455a3a658a52323a46e9050831965c90d11924a2846897e1d29d844d071962b4d70d117e8b8e708d16e7185c9b610532c5c8d119e35c9d8e311142c868930d11c64c88e94e1965f8db0b745c5e83e9aa61b9213526c35cab1663a42ad0514e2622266a94325e4a4528e92324145c8d732c32d0d27639c50ce30528b92dc418d71ce9185390510e35c5f8cf2a639c4f838a1648c8b93b1112646a8e330c39cdb6ac44c929312324ec858e917237424c8c97e24a6b865a1a2228285f9231bc3245fa2e39c474528d738c2e4db09f0c92dc6b8cf1c64dc5592517e1c66a8e730db7)
(br 213
(k 7 25 0x589864ac538dd17248cc493b20a2f46b8cf23a2ac23457d1110d26c9d9075b450c888d517a15a558c920a375351433a4738a19c61862fc959231c641c9d8dd1d211d21c468e911e5c4a19965b8474989862345094126a4dc6e9071364ac6b87d24639c4743e9c62e4c504da222dc1d8b320a53c4c5430a545c2947d10214e898929428c850cc31ae2c49b8cf1ba3a46a8e742c39cdb)
(k 8 24 0x222a191d2da2346e8e9088986868748d74ec50d2b1ce2223244390517e35c6791d32c4443a4b36243a4af956186718888bf11e234558ad1c62f4738c91ba48c6a9054d432c5c8b114210e6193b246374748619c617e1f44d9025b8929231c60e4149490e24c474861ac22b44d8d7141164508469a22e4c50a515a4345b8bd1725b48e8a146439c5c9b616244c23cd719e374748d51ce85892891a2215f26d07286196829170cf11122e618d72864bc5e88d246354649054d46e8929d21368685f88696629c5e8b90ca19e8288d1428c8e713538c1bcdb0d115635d0b0a71421865588715a26c3e8e71b626e468b08e32f45c98a1324944687d2922046a8ad18a1c4474a11c624ac897112943474861a3218a4348384da4a53c9d8ad14a3a5112ddc3))))))))))
(br 177
(br 168
(k 8 29 0x1c64349d8ab16629c50943256504898ac96d4dc30c630e21f430cc916e46433c32d0d1aa4a471a3a21620c9b9192e44346da621566e8e71171c62cc6597e26a444c5083a3a4946d8d71862fc8b9611ce11e474408ab414858748b917e9485f9aa156324bd0bf38c2acdd0cb1b621661a1adb8688b920a4d432c5c9864dc8893b0cb44c30cab22e4c46e8e91aa15642c8b913196868e70e720e3449d9252fc24c558679964346a8d71ce2cd2b10738c45c619b6cc86786799616e8c9171ba4147389a86b92618c558c31ce8593b10b1ae30d2311a3a4276618cb4342b459a2231430ce31171866db4a19232c679052465345c943276354858b708327c8b8689862cc748618cb43430c52a2239c474e30c336d87)
(k 8 26 0x8585599e474538d5252196649051661666b9311ba3a43246b8b74648685893521a4646497e1562fd171ce2267188b9b621a234a19351ae1c4918c921611a678b71c63a4739860b726c5f8d10d519e898ab11d374628589ae2cc2cc2ccd74147486ba621a2888828cf14e2ac5f89b172658e714138c264db111196434468929ae21a828c915638c748e730da5082996136474cf13e284538711aa1865c9171ae20a9a86b9660c332c6ba863747488694319e9485894322e1969a97e14a8c8e71c62326d8678529ae39d0b10b1072e4524d112b4a48b852a224d48c8bf1ba2ac748e32dc4d44691131569))
(br 168
(k 8 27 0x35d0b11a2c45e8c90a545c42d410de264538b31d24448285593721a4c45c99639c45cdb1c60532161c50f0d727c3294123e26c29d430ab4bc5b8c912911a2ac6a8d14147398609f35c5091714e3143e9592562e4434dd0cf44c26ccb1663a432c6ea0a2268886b8e94ec41c8b8d5172324bf0d54c4738889c619e6d85993b14e354328b911d2ac529591c63a421d130e332443432a6239cc36643246784199648c6a8b31863a47388e93b2b248c6ea0a0de26461867aa618c8b92f1ce85859a222226288e92338c30cdb61c26a929110c338c6a8bea522b4a686a9291a23a55918a2264d8d70d7414414dd0c31ae16289a1a246434748bf1ce284b91371728c89490d1263545089f11e41c2c4d719e2dc6e8e71c68e89290d142374a68c511a4646b8db4c57b)
(k 8 22 0x1a2234c31964443b8d511e2fc7384799e186718529b614e5585297221c4746b8298ab30c4f92320e2f46a8b926a2cc5f8dd1424d86b8cb1922fc4748121a36c988b9464464828a10f62b4748c91ba54c558e742c2cc738cb1b66289e8618994945093521a23e949051613748c8e91c65b84149b16635c5e8d522e2c44f86f0dd2ac2cc588929561bcbf0dd2642262c4bf1664142ccb729c35ca48e9282192988b932c738a09c622e6d88785591a50c8584693e1666b8b710d3242246a88d156828e730da5)))))
(br 33
(br 60
(br 109
(k 5 12 0x38c6a88718252860a7633c15cc515618a20a608d52e4378e7)
(br 162
(br 141
(br 192
(k 6 18 0x33c6b88e97e464618cb192344978e31d2374738949190c32f4be91d29a374ac8d51c68287392523253d0d0a518644c418ad1323248ea222168b84491d20a434989112463a4ab)
(k 8 23 0xd1111414a693d2522f46e8a123a3a45393128216e2b45ea320b13450d0d10d72848c941494344928e74ac2cc958ab2324345f8dd2cea78738c345c4148f89ea3244c6290b24a48c868bf14e21647c8ca0e1662848c8bf21a4ad4f10d45c6e8e710517e71b6e137474888e921a5b49593d0e7216928a4a6a2c2628a4af214225682911504444bca8624a50461a6224a30c5ea3213644c618b91ba434739a226a42c6e93d2868b8b88c2a3a5045256122e37424a3151d2c2c88b0a7a434435111113a4445190cf18650492a621724649288127a374868e7345c95a4ab88292911d504388ad21a3a48c82cd4f28223261a220fa29c39d67186988629c62822ac9193149435c8b91921a2b4738cf284414414b70b74448692522e30c628e734599))
(br 231
(br 192
(k 6 17 0x494898cb19e34444d170b129a948e90e908744c85a2215632c7491f504474529922166e86785b9362ac74a4639c42c888711323a4628b11a261844d11186434928a11ce988619131ba414e3)
(br 204
(k 6 19 0x2dc5592f0d74145f93519645c6e88e99e06f2dc8e84997a8c8a0a5222616e4d8ab48c74867a622263245f90b196294748ab444738888d118a1665c888a16222388b110b16e978929aa23274858a6261883913156444e3)
(br 189
(k 6 19 0x1a224a6b85c9d248c33c9b12647c4652b14e45c2dd0d1ba32445cbf0d70bd464928e921a898649191d2434688a124a2dc9d8829ae6584c832a22204558b913e3545b8e930c11e8991d20a718e7)
(k 8 29 0x4446897127a4a4469351aa534a192f2562c4445312760e21ed2311942c294e90c3216a088c9312564bd371313242c48591343445c86925222558859ba16e24a6a8cf23229c689310fa5086287d112284468a515632ce31ce1714a4688cba3a4942aca12825b462895a1a584495311d214a474295131d230c71a2226245c829114d44c42f5111a25b49293d21a47450a3216e16e5c8c319e44c6287b282374748e742c1aa4d91d226374958e71d238c3a52327a16e5ad290b721a5b52511324a4347398a22649444d1121a39d430cb2868b89891d2225e48ba6a1a22f46b8c51725948e90d1428c8558c926e4648994311a5343e8b898633c6e8632a645c6a8e91ce85b861aa3445e92f28231450889a0e19e859291ae45c494ab1962c214a889072862f5191193a4648dd0b30b12e432cc321648c6a8ab1ba8284c8cb13e2ac6b8ad4347388291322271b6eb4957))))
(k 8 20 0xb71562866b8598d742c98855a464eca99131193a43a5111252223545b8e91926186189938c2d6899191ae4346e9072f23249b8b31c65f88690b16633c688e923244442d1705299653845ccb11e8985c8b721c196598b920a3547d0e922244c828b7192618928c338c2dc9490d22250c838d716638cbf70c73852882a322c4a08cf1a22325985ba3a21ab8892a76119505291072269193111d3a417e898a544432c388992e24449e8e92622c46898639c444899c6cc8858d720e32c8988997e2c464859956216868d10cf0cb29444a2e37441c2fcd516e4bc568d11ba91892a62156374e905f9861865990b20a2ac748a54447388891338d81)))
(br 192
(k 8 31 0x48cb9112254354c11622349a91d18a2f48b8688d721a1bc9314a32426cdd1d20872dc4986e93653824cd74643e84751b2fc9892b0b11364dc438d118a2b44c8c92163a5130d117e4148c88912a4c4648bd1d221c52a2226246426c7d16e294379171ba2828e8ab1d26782828e9325aca7852a3223c298bd14e2e455860a0a47c928e918a12546c4950b2dc2dd0d0c92fcb305f14e1dc8b8c11122cc4ec8894a44c678678a54c4294c911935ccb1ce0822c44f8890cb2644a8529360ae5b85e98a0baa688b8d5135414899614f43149ea621364444c8570d52dc9a8bf4a40824a8bd11242c5889f134468464c116e39c8585d26227c4650526a4ec468d557c29c264c511f2cc4f8bf0e22c4888b71aa8e8559d26182651123a30c30d131ba414e3)
(br 177
(br 141
(k 8 24 0xc52622dd1d1d2444bc9051a223a9e8828bd14e8c89e882a3238d4108ea824644da5622216268a1a1d24648892b1ba4354f09890b282878830c1464388bf09934442ca11aa47cb092b4942928e9111ae374aa94d2c23a49889e8a746442c8c8a74a49589591923a444718e95043450d12f186474aa8e926242c888bf2263748696753c48c1bd0b1864648f93122643495a4ad28355251c63a494979232282859130e3232828678e31ae374749132764c8979670ec35c598c31d26fc5393517e38c9f0e32268888c90724642c2cce92264bc6e8e715633c6311f17e33c8c8e711f26e618e35ac4950d12f28246461aa61661963b92f2d663c4c9591aa1f44d5411b332e26c7398a234a190b0c31ae0ed5314c166af9193125b4a183b2164bc86a9e17e33c538e323239c92a5609f30c5c8a716233c898e71ba434d15a439ca790d2862fd17)
(br 113
(k 3 5 0x8288ea2250492913)
(br 201
(k 8 25 0x6b8cf1664dc7491122648c9e8c91234147386a97e4ec658dd1111962cc5094947c46455a621ae26c3e91923e2fc538d124a83892911232414738cf12535c494b322e374294889171a274861a1612542c658a741c41c8ca8617e26c658e722e89b322162ac828cb222474738cf26229c5f88fa2e23e9d861a6e354598dd11122e4ec9190b26e7484950b19629d07107232a18658e71d246492a26b486290b26e56ca788315a29c5f8d528632c838dd2262cc374cf10b2ac988408d5156888528ab1862e46e9d239d5d10b22245c4f8e74342cc6592f1ce4952b)
(k 8 22 0x6e89a97e46432d0524a2ac9d855a163144ecb71191569188c90b22e3549898639c29c4d83793e33c598e910b2ac26c859052322ad0d2222264648f93b2ce4949599639c2168c91122e354c369448c8988f2562fc6a83b1ba35c30d05113434558e707714a234508ad0fa434558a71ae2fc679252566585c83e9ae30c6e8ab21a39d0b0e7132494c509b19e35c8293b0d10fa434cb1561bc2fd1724a1ae858c50b32323a4b71ce0ab414858d530dc307d19635c4c88ca0a2ac86865a4a19e494bf10d20a444679a219e2ad171ce22242c6a986db89191d2221bc5587d14e3a4345190cf1568b842cb71262fc65a4a39c4a45c8e70cb2ac9b8d530da55a42ac3e8870be16e4d8a510b35c414cb19e2cc2ac5c9d24c42cc68a2239c204b085b97232c59835a6e2ac748d530d99))))
(br 42
(br 150
(k 8 25 0x19e30c39d1315632c2ac2acad444448b0a9a37446431541222288b09661ce1ce53a620de718388fa262748a09072222fc5993123292841d4f26235c8990d34441c868628a21c4659912322b432c8691915a68865a625342dc5fa2221a6a8559d222248c8c8e722e9286b8c338d571071ae564948cf1ba44cc891d2e25346a8ad21a44450468a623a42f43aa3238c156a09314951b694434829192161a25986ab22276d08948a22ac5891d0d550432d3114149474861865a26294438b71d24751106f1aa494e35ec24c2049b1ce38c2945b8991d23145e98610221c589561362ad310532cc46488a4a18614c2f8bf0e21bc98882042204748891322541491918a4c4388ad23c30c6b8dd2624f8505052e2464589311d239ca70538e22dc378e913e2246288a0821c47d0c316218aa08e32624943e8cf1d215a2945ea221d2408a2136434928b31d2464988d71ce68b262162b26a8d119e4c4588e31d2434a1)
(br 210
(k 8 27 0x10d1592ac1f5051924648f8a52cc35c9504e156378d515310650ca788d2322f49289b12a4ac649021361f4cb07d16418a6b8760fa3185986f1dc264494d70fa4f8528bd16e3746492529c738998e724a4448c8e32fc1f46e8e745c16e4d8d71ba39cd108296622e558d11963145f85fa321f4988e91ce5c8598bf18a3542e4bd11a1663e8508a713689859a3e1ae2e4cb09f2641f46e8811aa2accf0658b745ca50cb1561ac6f0b71567188a12a1ec4989917a47c5f92f0fa232658b71aa3a43a5111251d2a68748d5234c3)
(k 8 24 0x9289935c3b8cf0dd24c3e89f0dd2dc1f46f1aa166314568299c64ec8888914a1f55904c9668986b8ab1661f48989329c33d310dd19e648538ad1562cc478829ae2dccb1ce0fa26c928ab14e2f4348d71ce4647197e1962fc73a2e2623748984c8fa4946b8e73442dc8289f1ae1626884d9ba136538bf0bd464988e918a39c3e9721262945386290e32c468991ba344354539360b92dc9f0bf4c40d65b8d213e3e83e8d50ae374748ab33c7385f8ab38c450c11aa464889590b91f48586aa3a24a4c8b719223a628d11621aa4686097a3a4c3)))
(br 204
(k 8 23 0x42d4f12547467867a561f4748a12c21aeb68374b723aac89597e32c284928b11a2898658d11563a45fa221ae16e658ab4ec2c435c9499e37455a6215620e5b8c931e47c5fa4639c444928b71723544eccb0ab3a41953130c30c839052267188e88c852a62a7885a4a5844c50d1410fa8286b8d51ce32c67942132505110bf12323a5b8a12262266793b1ceb581bcb71ce2f4679621ce3a465a2e24a44ce311911a474888e31d22dc44d2518a2328585b8bf23e1ec9791168c8b9862b21868890d1ce226658618fa1ce5f8175052e442d0709196e928c53451b06e8bf26c648b32f21ae53d410b95844156d0b74642fc7d11d33c2dcab0cf4ec324cb1d221a33d310b323a88829c3e8c932c5b89929444ce31ce0b90be12a3292516e8c8c9156354718e730cc1)
(br 210
(br 96
(k 7 23 0x16e3546490511d2642e5170d51f43787714e17c9d8cb0ad33c528678b323274867a2213623a5987d14a44c8709b2322cc658a118a494d70bf1421d4658ab2f23449490d24a445311ce10224c2ccc920a564738ab11323e32cac90b45c6a98622230ce3)
(k 8 22 0x9b19e1564996d22e53c8891f26229c29d132562565f8838749724c423d131924345f9661269d8988b91362dc828d732c1568596b22645cc78bf23e918e710522232c6a85ca262c444d610cb4c44c54d0ab3a4c312522244c6194120a71850cb71ba24a6b8e920e47c5392b17e17e26d130871362fc6b8cf1922943e85594e598a791722641ccb0b72323547489915632c9d8c920a35cc31ce20a41c4691338d5705ba4a18a6b8dd226226678e921a4643a45c8de39c5f8658d71ce5389a9291c4464898dd1323a4acae223a4345654f28245cb10cf282495310cb136888899c611a2cc4d8c524a2ac5b9052162268c865a2e618ac8c31ba2fc5088d15a44c989251ce3a4868988c3444504c53451b))
(br 234
(k 1 0 0x0)
(br 141
(k 1 0 0x0)
(br 225
(k 6 16 0x6b86baee53c959132da4c4749112b2282444a50d716e8e88c9112262dc6490530c4943e9c622630c659292324d46490d1ba41c6b8b31c65f8e7)
(br 189
(k 8 23 0x2fc6b8949362946e8c90e92ac3a4b70b31d25c89b8ab1124c5250ab4ec464828ab2761365b8829ae324cb11305f26c85a4639c32c2ad111aa27c5b8e920a618658ab38c226ac91d26237444c8591d434474d728219e2b483a32252748618b31563a5111ce186264e355c2dc2e4b31ae17e8986b8d615644c9b12b226538898b913635ccb0cf15647d23119172414558d519261847892a22718e7304434a091119e4746b92b11a4c464846a263742ad23059a262e4629351ae5f8e90bd19e59d190d72163545ba4a39c42c44d111d2464688b11722dc829860fa35c5289b2842ac5990b16e3a42ad050b70d52e4529311666586b8b74947388c859a1635c6591320a6183e8d714a26ca155c444928c338d2d)
(k 8 21 0x14338c53917172344749051ba1368390d1ae25e57cb31ce16638c618dd21a5b8748e31ce6284784da3a30c30cb90fa2529891121a8c84f8c324a4a43e90d1561669784711e14c27c6f1aa19e319171ce858658b716644464849a3a4ec1f44d8cb0de6785f89b12c26c7b11d2ac44d2326a19e4386e8b31d28585e89f0932cc558cb18a6b865888a26136408ab2b24c42b8dd2945845358b25e4ec629412da2ac2ace92ee56444d3130c2ac9290520e44c659c639dcf))))))))))))
(br 109
(k 2 3 0x262438c3)
(br 90
(br 54
(br 177
(k 8 19 0x26e4a44dc304c31962dc98a4a54c444e90c34142f435d134641c43e91712654c948dd4741f4304c313e29c958b3226464a18e743426c32cc316639cbf19314a1966b8b32624743250d0b72fc7387618614a0fa8e99627c688a11ba4085b8a514e44c918e910e42c558ad3542dce309b07d494868a51d2414438e70b135c7182353118a32c4094122238c7498616e2fc658c31023a47110521a474738cf1868586e8e921650d170bf1ae8ca3613642c528e718a464b9)
(br 168
(k 8 27 0x32c32ccf07130c558659361aa5f8618d7414738b70ab1ae26c618cf15a39d0b0b31861c44d8dd11a1ba5b8e90b32fc7384793b1ae4c4a788999e2fccb66435c4d88696647c4792b1262ac35ccf17e39c29c6b92515626c9890722647c478bf19e65af61d22e46a8ab1ba47c5fa46222628a188b9131ce92895a5e1aa9a8a52623745f5610c521a2f4bba221aea686a86aa4a918b69d221a1aa8ea0a13635c98a0e12544c8694325e5845291118a3a42955b10b35c2b2929352244746b8e95343a4dd1134c44bc8591d21a39cb31251d239d2b0dd252445230d109b35d0511d1ae4c45fa0ecc86292523a374738bf09b35c35cd49852aa1f42cccb2da39d0d11f4144746b8bf41c32461a62bd8528d710247486a321ae30c658e91ce5cb9e14a30ce3)
(br 210
(k 8 22 0xc322650c6594916619e30c4d8d71ba3550b16d1969888898a131444868d529a4685b9611a24c424cd525e2b46589da8221a8887398a21a42c8991123557059a26375350a53a430c6ba0a1ce32c619351d21ce32c61a4a1ba3a886942136b686ba0a11a5593b16e23a25e5989f252354a991742c2ac6b8c317e918c530433c658bf16e2b49890d464414e309b1ae2048893117e1ae658e341c1ae858cb14a39c629192e42dc318c32a635c74897a5211e928e70c31964148899e38c4bca189b18a5985b91121a4947392947c44c3b90721a4f49497e26e4349a8c325238c989111d25649f11319e4c449a320e242c5587711a26c6291121a2dc5f92953c18c3894311a38c558c513639d2b0c519639c618bf45d1b)
(k 8 22 0xb326a1c48c9232622fc9d8b910e35c468e709330c23cab08d38c4ec898b91ae39cc50ab19638c8c9072dc48c599130cb1564dc5c853166618a11ce4d86189ba763748391d1ce2926b8d514123a5ca1623a494618b70c626a629192222266786b0dd1ae558c91ce31e59cc296d17e1445c8d70fa0ec6286aa5650c53d1732c27c6187719e39c31a162267188e91313635c5093117e59818c9b13245c618871aa1f4408a117238a3617e26c5b8c31ce1366b889ada1ae8288d1d2222628e308d11350c4d8c517e658658b718a38c46a0e1ba35c748e719e3550b09b1ae2cc3290d16e2fc98a321aa474529192e4c1))))
(br 180
(k 7 28 0x41c6b90514e33c569530d74ac8f8aca1a16ea18510cf2cc41cd511d2fc355131051f48b89d89b19235c558b732c4744494a13632433ccb16e2f48286914a3745890b24c35c5688e99626c5f90d464294e909f0a526c26cb718a14a689410c542c434ab17a21c74a2239c44c829c61361266584c8a20b4329411ae2fc58871093204434d517a38c7498613e24c478d720e29c558bf1ba3a4568e718a1c4b9)
(br 162
(br 141
(k 7 24 0x16e4d8c31724a4828bd14a374748d114e2ac26c619ae186318e712f31e59ccb0c338c50433cd1262284b314318a4648583b16ea78658e313639d2b11d222414869791aa4f48385090d524584889a21062564d8b31c47493112b20ea084f88f23e2fd1913116741c9591921a30cb0a4a0ee42c9488d2320eca18dd16e59c98a9edb85b8c345d63)
(br 171
(k 6 20 0x345111134745e94d14e35c8392b20a20a5588f96e4a46e8e9113434738388a12924c4838e932c41ce311124a41c5b8d50dd48c898bc8b32fc7490505ea22204588d71d2618e712520e4349d9051a23a4cb10738d81)
(k 8 19 0x5586b98654c5985b9d21569591712623a6e888a1a24a30cbf1ce09b306889491d246433d1332c44ce30ab0ab35c619611624447485097e166689311ce20a19e888e92922cc8391932c44ce36dc41c598bd0bf354979312522b4869110dd2dc2e46b8b330c2dce91ce113204509310a544433d3b1d214a68867a5621aaa86aa0e658528c338d8110d15a23a9291123e4a46885fa262228c8899aa50c2cd070c33a4738648a51864ec598a1292464838989ae554354b91d2658559c6bd82b50b126374374b71a23a46a8b911113627c5b9172465f8628d71622cc7498639c24a8c8e9292284868b326219e30d1312961433cd10d541ccb0a51867188990b156294598cf0b3534a18899aa374838619d2166988e70a52323a4a48b314213698886aaa19e9d90713135c414949312e4cb10720a30ce35edcf)))
(br 168
(br 113
(k 2 3 0x41c828a5)
(br 201
(k 6 19 0x11d10b35c558a1966494868c511d2dcac9231ba24a26d131253a426c89a222462ccb90cb4c43545992317a5f8598870de5046289f1ae354354bf0c52dc978bd1d2618e7)
(br 96
(k 7 23 0x2321f45b8e91661666b90d0d71d261862a2e39c2cc6597e20a344538ad1564448b95918a374748b6a1a226598868c319e8e9311ce1ce32cbf6dc196478c313e42c538ad16e344628dd1d239c26cbf08f2cc2cc4fa1a1ce3145b9231ba29474956d28528dd15930c498ad14e2ac8b8c52563a48888997e39c166618d723a4345f89b32d8104999e4146190b1d22fc73847966196868628dd1ce29474956bd8618a52e42fcd5)
(br 231
(k 7 22 0x33c598ab16242c648d51363145f8bd1d219e8884da1a1aa4386596e39c35c6595b17e434b08a529a2cc588711aa3a4c30e93742529290d2325c8688b315619e8c90521a2e46a88c9d24c48888897e10d4742acd72762e44d8b732c7385c8710711ec408d70b344c2e4390a52822885bada2c45e8e930d810c509b2dc2accf22e354988b91262fc1c4649371661a49d8b91ae658e704087b32cb68b72522c4389411723545e8e930d7b)
(k 8 26 0x4bc838c91aa2dc749110559364ec5c8d72266588c8d71322dc6a91706547c9d8bd21a42c7498639c3544d8e92322f444cd7113294888ab13e45c5c90b10b4344385296e14d444869172162f47498623a6e8e76dc35c4d90522e4eca99071a227c628bf12944c588bd24619e858b91d22168684990e05932cb71ce282204434d516e2cc4f96d0e22645e8b11d2618749bac082cccf15a4446a8869252ac5b8e917e23a4ec4d91311e2dc678b91ae658888409961c45c8b71aa2c47498639d7b)))))
(k 8 29 0x35c989130f64ec8b923192584329291022b46a90d1563145b8dd0ab2e444ca71193a434474a221362c4679371665f86088997235c5f8b71aa3a4c31ce1561aa4d94326223a528b91ae16e83886a0a24a958b30b7524b68c511d186648b69d2161294888d12622844dccf1922b51932c294619c612335c2364f8d51561646b8952f64d85f8d517242c3e8c654c3b84d94e21a8b855a561ae948bd19221a345051d21ae8c8558bf0dd42ccf10523a1f4558c921a2f45f8e92cc14a8c8829ae2626a90d2c2264749491564442ac9b18a12a648bf0a52dccb1ce226414e30c10b94649486b9021c45b9110b92fc6a8e30b71361dc598ab32c588e930da5)))))
(br 177
(k 8 25 0x17e2dc35c468b12324145b936374628ab1663a41a4a4a1a1a28886ba6216e2cc7498639c444e313113630c558a71662fc3e9431ae314cb05ba3a50c988d50bf26c868e718a464b90bf11329c568dd2223145286f11132c598539d223282833cd7344474748c55043748597219e8b86e956222325310bf1aa32d0d1ce2827189a8d121635c6a8b91c63a473986d28508659322e45b4c311a38c738bf3121c63784d85291a688838b315638c494a11ba3a4b70a50e72847d0b72263a517068a4a1366b8c31ce858618b71d21f48689593635c7394e26a2348898a16e4145fa32b488b92f0cb4749592328642c8988e90d41c2fcd512f1134a5610d71968c8e909b996315110b91aa30c678d717a44d250ab38d51)
(k 8 24 0x5f8559365344390b18a35c5e83e9ba1bc468c90b917e46c5894d21a45c6b90621659846a620f67485b8dd41488826d1d16635c988b932c738899c621626c828d716e1c4898c91ce6184d86911a314858d116e16e2848c9132e45286499616e7485c8ab18a2346485f14aa0865a0a21633d3b07d2cc2cc89a221ba2cc528ad18a1f48990e1ba65437919083494688c535c324888d524a988e711138c48c42cc915638c328d50fa39cc369444c33d0b13b2dc658b91862acb085ad1d524474828dd4a44ec948b5a3a4bc42c899411964345ca32d29351194c420e8e85599e23a8c88c9724a4434c326a232988bf5ec2fcd5055a1a20a6b959262a68e905ba1626e6793118644c5ea4a0cf32d111ce2226285f8ab38d51)))))
(br 78
(br 210
(br 141
(k 8 33 0xcb2fc5398633c8392b27a5245e9251421f4c4898a46196648569aa4bc8b88e889a8694861972286828dd038a3a6b826289a221134752515a284444d511121c494bd14348c6491720a375351d225e316888832465248690520e2e5190cf15a28618c418d515a928e92762e443893186444868dd42c7389a9c611d5042cc839422c45053b286276528ab10214a948c32460b3475592221868c8559ba38cb70ab36c1444648ba820c343511098a22504210a0a3aa484c9a2192508db0e317236c468bd13635d2b111554c5)
(br 171
(k 7 21 0x17a16e568c51d2374538bf06a9362c46b8dd1321ac6490b1568985b90e1365c8354bf2322949590613326c9590b17244c418e91a223a58888a1a284b30ab41445c6790f0d544c7490d20a0a2b8883ac220a6b8b31720a22e4a51a2658658b310e196898a72be31423a6596e18aac8b91a22224c88ca0a24a32cd70c525e29c5c8d11ae2dc9f08716e44d0b0cb354c3061a2241c4453514a2dce30871aa25e6588f14e6d8e7)
(k 8 22 0xcf11e21c569110dd17e5b88593e29c14a55a5617e17a4d8d72c24d45890d111414464b9142598538cf4bc4185b90b18a20c1062593e1264c86f0d62ac3d88712529c3452f1721666b98628629c5b87d1561443d8a52166a8e711d21e5ac2624a48c99e5044189918692889912584474c9129434494b31531663249896121a838a78d541421c498d520e2b4474b709b33c224a516645d110cf222689960962f4298d515a24a5b87d0764ac6b888a762d68990520e718878c30de1dc478e736c50c678b324a464e9)))
(br 162
(br 133
(k 6 20 0x2f4166a09230de434b716216e61861a5e1ae678589562b46a85985299e2ac56a22226b88679d21ae1ae679023246e8e7)
(k 8 36 0x2225b4508690fa21c5289f20e35c41c1f99e4bc46cab0a64ac4c8b90ba23c568cb0678b144cb294d23e46c5386893e4f4948b91ae614b388d25e41ca492b142a18618bf4341964699219e32c918ab31e54c4f92b3541254445688f2564345597e11a658b923a8b8659d23744c4e31ce1866d86d8888b130c71989156374678d741438c44c5685a9a2889051b64753510d0cb50441d611d22b42aa17e20cb323e2d48685730c30ccb0fa414438a515a3a5111412e40b31d232ccf352889412ce29c5ca620c31366789f1ae2e4d112322e508509928c82e441c5fa3a658b10cb30c5e89f24617230c7388f2cc2cc1f4b9144558a09421868b8142929964d4a19292aa54c9e9170ba2b45590533c30c5c87d29441c810ab3a42fcdd0a11ba7196e18632c478a71661862886196e1c424a47c899311c4bf20e1964c48b8fa35c0b71c4c3192b08469a2192508e71b61124d85a972374c5))
(br 180
(br 141
(k 7 25 0x989551234949e84ca5235424694a86324979171434146e8e916d28627d0d043996558e71c610550c869ae24a35cad84384d99e898989622ac958ad1424bc918c91aa45c738bd1ba41471a6a19e20e8e861a0a434409171ba4447196e0e947461861a224347388e9c628421ccb13624a38c7491121a344738c6628898cb1862265f8d724641c868a70d7102828a116e2e492a3220e204598948e25c41c50d1a22c4888d50b33a46e8e742c314db)
(br 171
(br 192
(k 7 19 0x2e4748559ae3246e8a717e17e2c455a260ab2fc8c8a525641835c55a1626c5291f16e2e4868a12cc42d0509924645c3d8d122635c4392f14e4145b8b91aa618e712923250c868a520a41c628d11174d4cb1110c318ce308723e23cdb)
(br 204
(k 7 44 0x1861bca395f2a6594a69171a21ec3b89f10e284aa8ad14a504a48a70d133c9593d1ae14e948c925e1668e8ab11d32cc48dd08d3a4869051ce24a4c4b89051ba445351c614332cdb0e720a5c848ca196529e8890d20e2b430ccb2263a46b961142415190cb13353c9d9110a24ac829590f64346e8e32dc2e21869aa22224b090d192284958db1ba41c6b8ad1c611d43ccb1a239c7498a10623c8c8928d135c869131ba41c6a85c9d239d0b)
(k 8 30 0x23a4ec89a2245c6e9191d2113474b320a4347388290d16641ccb11124a41ce312523a41c889531aa3a46e90d16e53c8b8e742c5b4629b611a41418d431663a48684450726a50c869362222225e88e98641450a3224a2ac889071aa3a46490d1ba858e711f2da6d89a9c623a222618870fa32c738db0bf26c2f4b9314136598b91861269191714a32c585050cb33c748dd1c64ecb770c262444cf1622624ec859432b21ec6b98616642d1310e2842c4b914a3246e8a70a74bc5686e9562228288e89a91930c8b905286324cb09a9966a88c9d2192868b69b62be71838cc310e26c658d714236c30cb91a2628e702cd111961c4508d52528e862ab22228692b1022c4749911ba38cb093b2ddab)))
(br 231
(k 8 32 0x4d8db06197e2f4678db4442e89909b5249e883a0a4a4b584088f494444ad1c63a43a45f9aa13107b44ccf29a47c1ec2ba4641c5392b19253c979171724146e8e90c943412c9f1ce20a6b8389c61866da8608744c599412924f49198929a4bc538bd1925642fd1d22e4ac344a51ce2841c4d508738c478ad1ba24a38cd720a9a8228b89662f49788120e344538e90d72b430c9f0c32e48294f0cf17a4ac9183906a3a4a5075285190ab2560f624a678b30a2294cb27648c1262ccaf95b474b093310e23a9da0e2c4295351ba222748508c313e4cc918510ba2f4a3a3222230ce310d1863a44d9025b8418c31321c4988e71d258417a618ab10617d110510f64f8918e312c4945ea562223e820d112cc444d11b611a4d84f8c32e4c502990735c8c87d13644444ccf0b32dc528599721664784dae221c6e8e91ce3550b)
(br 109
(k 4 8 0xb943c3792f07e50c2b88f)
(br 204
(k 7 30 0x32ca68a125e4ac9e8d10c30d22052511123491867a0e2e45e8c915f3548b8dd21a39c828928a12b253c9789920e4d4568b1136196618b920a23c648dd14e4344f8d711a39d431d215a374e30990c332c838e311e2b4748e731410449462a222cc445592924a45c8b114a3747486e9c6222558748c32041f4408514ac5096e2224d4d496d03da22988d114a4145e8ad1d258450a321a22cc41ccf09f1326b8a510e3742ace91ce3550b)
(br 192
(k 7 32 0x2fc6a87b13e5044c92917a3248b91f0be1a45390d18a2946887d11335c858b71723747486b8bf46442d0507d2222c42f49b21a2ac529050b72e4509660be26cb586b0de21c2fc358572b24c4438a629c2ccb721a4bc828b91ae354c31ce0cf17e888b315a5843a87114e24c2ccb7132136a09071aa16e508444c53246886285b9111368e8fa3a45ac2dcc923245c688a14342dc748d52564a46494a2e433cd70710c34450532c44c628dd20a284e3)
(br 213
(k 8 32 0xbf50c6a8ad14e2845e8c920e1f4b6917172196828a51ba1862fd0d1ae266414a393611a32d1d0d54ec35d2b11348c1ae659560cf2d44f88f14e2f426cab106354918c911a4146ea6a3a4738af9c620e444294e31722ac9d8dd1d223a2e4568a12e2294868e929e6596e10e2620f62dd1130c9b8bf2c235c30cd11421f47388887711e7189b1726288889b11330c8b888a1a4a45c88e8b92f46b8832c223a1d505081285190c31721a2678689ae21c6e8e91ce3550b)
(k 8 33 0x11115a24a444539611728991713217e6a8c51924bc5b8679d21ae868b8a0a39c48c7388897e29c9d94d172344978d709944c8285ba322ac6a9862da5e4c895529244c4d8511422b4448d714a2e49887121a16e4c44d8b91aea184c91a414286888a523ab88b68a5136b08679a2262628e9067a22474b290516e2851932c504888a5102284e30ab0d133c978a517220e6b8871ba3a4738d542c41c82846a2232450ccb09b30c568d51074bc2352922e37457cab065a62624b594314a2649e8d72824ac8b95925e4a4a48bd15a354918c91ba415351d2136868e70cb186504474a122e2945c8b12e24146e8889d25b89a8dd142294e307b16644c658ab1d2504b08d114235c5e8e711338c32c89a0e26c174b931430c5985f96e4146b8b910622e1d28894a0964f88897a1d250a320ee2e430ccf1ae23a478871ba3a4738d542dc3))))))))
(br 174
(br 192
(k 8 26 0x6b82fcd71aa2ad130bf1f452856906324438b91ba4142fc3e89b20a2e45096611148c8b90b2264dc5589925e35c6a98639c16e55892a3226a498ad1ae20a5c89b14d61466d370fa3543545b97e106b088685ba22a188c98a17e6888e8d528414e988ab142649960c94446e90538c2348c8b910e5844f94d1071ae4d849a1631433c6314e1265b85fa8623a1626b8a52622e4509664bc41812d4311126ca986b0ae2223d8d3a5e4dc5598613629c568c33542e4679d239c4944756d0a64dc9a93d25628497850a92222b8888ac2344629171d2262a089a874a229488ea0a20a33c6192516e284284c9464cb0c51561865b9c6e785e8c922e4dc8f91120e18c95913088a262dc5c8dd2fca18a719e1a24c45b8bf2264ac5c8a12cc828831292a650cbe93715621c4a92f0f629c628d71662dc5c9861132fc8f9aa19e748e71191ae5049d8e924a4c4355131a2658558b738d570c317239cdb)
(br 195
(k 8 22 0x344679111d24146e868a1a20a8c84d906324126928b32862acbf071172284679131562fc4d49b1ae6588885395314a658d71661bc4f9671112dc6a98623a50ce31ce1362826b8d10b30b742c558dd1d245ccf1aa324438749721ae4185990722250c5597e10e15667862a26276a784988f2342dc7113b47c2e4bf1a22264d8d732c7386793129a4dc9190b18a674b08b313e1a24c8b72be23e978d530c44ca19c6e78b09050bd4945b8c922e2ac978d52221667485590623a444af9431565f888a1a16e42c3d89925e3546b98639c23423cb704118c288a10fa2e45850507722418d251ae1aa4d8c50b70be26c2dcb91ae3889a9a26589894338c4906a9251d221c5b92f42c5392b22e47c898838b32fc828509412763a4989131a22cccb0b723a8885f8cb23a2646b8d516e618a19c639d570e711e21cdb)
(br 204
(br 171
(k 7 22 0x35cb325648c588b909b216898888bf30c5389a90b4a45588c95a4348286b8c34bc41cd50b33a433c6888e9865348296124a2846a90d192658618b936c41c9a9c639c2ccc295b10d534288a519e374748cb0b9284d092b2c238cb7)
(br 36
(k 7 25 0x444435131ce0d11312fd111ce32482959282684af89930c8e88e91a19644c38a9222232cab0bf1074443b8870de29c5c8d11ae1a247888a1a2b473936222948469d21ba718989252c22846898a24632c4347110231474859a22374474e31425b84a4cf14323a4949b889352294538d718a2e4c31924ac978e915a20a19e8891d31e4ac5c91711744c449251ae658649428c8314c312335c5b91d1aa3a4438dd1ce8585e8539862e4db)
(k 8 32 0x12511126caf892a6a2f4648b90cb414388dd0c317e868869ae39c41c9296d4744445591a0c61c5291d20e27182ad31142344a098a1862ac4093d25618aa092914a3a46e8e31115e4504b90415245096e16e26c6188d0bf16e2cccb21a0de5c8388ca18641888a0a32450a3219e43c6b8831aa3a4828c91ba39d0b13b18639cdb10d0cf474958a1246504af9171313445c8bd1ba39c264db2aa07d26549143262525611116249e8468db3544446da0a4a426c444bd2262ac73a4a1961c44c8d51ae2346d8dd4d4226889291aa4d47395a0e27185c9d217a2944f8a717235c5986595330cb091729e414648ad1d28c8584b30a535c438d51ba3a473a1610736c658b32e2374988d115a3a4c50710b312f41d1114225e9d838a9a22228859d412942fc839021d21668696256c294cf0e937430ce32ddcf)))
(br 115
(k 1 0 0x0)
(br 171
(k 7 19 0x688b6a261a26e9491421426b8b6ac226a9e8aca0a3a44a5410e32224aca514f16d44d19088a263146b8389c6464538cf1132ac748cb25643444d2926a9888890d22621c6a9352163144c865a822628388394a156748d74742b4db1071ba50c4d90518a36cb9)
(br 36
(k 7 22 0xb123cbf1562dc464888b72cc29d2f15a20c6a8599d22168684d8870bf354444b714145c44ca11193244450d17223a828d11ae6588c9352aa2229489524a29c6b8c516d344b08b92b212a588888cb4bc494ab0b950432ca18ab0f64bc868b910e35c5389f2be315310bf354c3041a22374829c61562e4db)
(k 8 22 0x50c9a8c514e35c858b714a21a6e91920a162418c91720fa4145288307d344414b90be284b312518a2844d91323220c5f8d52862e4828d732c4644751127642c628d11ae44cac9231112643788899217e5585b9025044345fa62354c30ab226374829c611e1dcdb07d09aa22b69a929a5244a4b10dd344509711115047484a51310b186868c922e4d46e9051aa50474ab21ba3a46894a2a653d1911321a0be235112763a4b38a124a314718718979861ac658a71c450c8c95f2522849b92b26d310b70e25643d9712821962fca997d444538c4a9a16e4c8d526a2944c4d70b32e2858e3189314464e94742acdb08e9662b24c4c31d244c6d8c52e5cf)))))))
(br 192
(br 109
(k 3 5 0x62837a7623c618e7)
(br 141
(k 7 20 0x11107d41c29e67a3229c6e8e71d21562dc4c8b12221bd050b11924750d0a538c1365f91316627c9b94318a15685889a322e4868e74941ae3d8b729a54c2590b15617e658658c521c32d251052646788c8d719647c5f96614e24d2f11913d2649f131354c3061a222225f913142374739a218632c949111ba3a517)
(br 171
(k 7 22 0x9b0ab35c8f92b192374538bf09593635c5c88722e3746486b2162ad1306a97e4645292b20c41c9b94329e23c9e9312263a46292b23e2dc5c90d14259885a0a1324ec3d8d122621c6b92f14e2dc6a905172618e70e92322a683864a1a2266a8388b74146888ea6a6584c4c526a2dce3)
(k 8 33 0x1072161622f4a68c514e2b46a9361ae5584d96e45c6489190e2945c8dd1d20bd2fc5ba322168288e8bd1622ac1f5111063145c90d20a17e5b8a12cc42c5b9172b24f4a1931226504438cf07b3144449925229c9790517235c6a98639c22e29cc5088a3a5b8a51ae2e44d83b91a16620c444b71c4688a110d52444ce904c9111665b8a51368385ca0a16a1c45986196e2e4508c905d2942e4d11d22b51932c2dc838dd20a71817a4d94f132898d50cf1f4469351133446286b22e4346e8a720a2944f8688cf42c648b710d2263547495614a1f5530ab21c53c6b9720d524c831112fa2ac35cbf2563a4869051721625b8a12cc0c62dc4da221664c86f0d62ac3d88725e29c828b90b335c6a98639c2c2898b72da192868b0a2e3a43142d5350c32dc7491f20e50c2dc7d10d45c568b3107295110cf344475050b510e24c30cb314e0be5290529e324628ad0a52dc5ca326582dd1d0d544c8390538dcf))))
(br 171
(k 7 26 0x13619e559172223246888e96e3a46e8a717e25617c6ba2616e4384d8fa1ba5c85f91914a4ac8305ca1635c474bf226344418b12624ac294e90b7434509661568284d9051aa19e6b8a12263245c84c8d52e23a48b94a344cb1252322fca6889102254ad94327a4ec899551ae2b6b08b1119344828ac97229447c9198523257cac9552864f4b099d2264a531131354c31ce2221c418d1320e4ac829c62762946187714e39cdb)
(br 36
(k 8 27 0x26422668a22a191727621c5e95f1922e4828dd0c314332d0d14335c44d1d0a6ada35c8d0cb2ac2cce91ce04d996928e71924146ea6a0e27184189b11e3445085d17229c558d71322b4838cb1d239cc5088996314388b32464d4718ab1023742ace909aa8214440a56284b70b314a16a2cc9313621c4688320a3242cc5b87b286614aa92f30c186324b51072dca792b0ee1866281d97e494568b31122e46b90532c324a14642cc504d7186444568c50c334435ca50cf3a46a8871ba39d0b0cb17a2e4db)
(br 231
(k 8 25 0x8683d8cf444928e91c614a658929b60e29586aa52222829551074f436d411610b34c45c55921a29c958dd0c33244c48d29e3a4528b920a39c6b8e30c336d430712223446e9291d22566d925624262388e714e17c4687713e28429c7190e2d65294d1ae23c5685f9ba4153513b0cb474599232e257cac8e90872ac3a4811ba186718a11172222c482a6a5b89891116e38c21d071171f4444c91421965c8d11b62224d8e707b3a46e98a1861a24445999e2da6489f2865845692b11d45ca7849a5e222919051d223a246b89612dd1914f0c32cc5693b19e3442cd1314a3747484c8ad20e6b8839aa39d0b)
(k 8 27 0x1964d51111e4a426d2516741c978bd14232435c8d1aa45c958dd1ce2224d52320a3a42cc978dd20e0ec5c8a50b333c18631a2e41432d672563a44f8be91a39c6ba86186718444bf1862626594915a3a47398a0d21449a94d2aa1c44956d3125e4b8888ab24a4528b91232c4748889563742943e9c60fa3a48107d1021452b0cb0e2375491425b8888a508d30c438a71d22b430c9f0cb2dc2dd0d0c32e44450508132430c6b90520c50a3219e30c688b912311e6b8559d23246a8dd1ce8584d93b18639cdb)))))))))
(br 90
(br 109
(k 1 0 0x0)
(br 54
(br 168
(br 231
(k 8 24 0xc947c9e93725639c9a92f2622162164bd370fa928e90a5584435050d723a8c85b90b15a4452911d2fa918558c32041968e93117e6a85690d11f32c839112321961a4988e74dc4348709b25647865ac22223a5290ab24a4a4749110c51a47391744c5649493148c2dc838ad22221c618e942c3247d0a71864082e94d2223a4a514308d30c8587d14a3a4ac9aad28498b325e3545b8ab0a9a3a658e913b4142cd0d0d711a4346a89b16e9586ba1612627c6910b23a2aca50d54c4738565110822dc6a8a52622c4408e930d9911d06324c658d51562224d88e96e32a33c74a1622624c7490d1aa2dc691371ae52864a6239c494434cb222294988d51d261ade19623a438d71361365994d0cf1664a52315916633c97a1613227c6a8d2222474a50cb4c47389490d1322dc988d51d261b0e226314e30d513642c629191d239cb9)
(k 8 23 0x30c67899142344858dd10d35c375290d52b45291916e196435110cb2cc23ce910b276564618bd156828e71c6222186a69492825949e8e920a4a430ca51254d435d952622da4c5190b59862ac6ea3a39c314e35bc28239d25276654888a50a54149a8e90cb24a6b84d8fa0fa3888886321a534858bf1862942ad23474494888b31d22b45b93721a8c8dd0d512f30c73a62222628a68c538d990d7117222658d521a4c45b93b1ba16ea684c95a14a30ce908c9964c491a5e1262044790d16e8388e85b99e30c7492f1ba39d0b1252264647490d1ce958629c6c384d8711a2284598e718a464b9))
(br 180
(k 8 20 0x888b722e858b925644c2fcd515a1ae2fd071d21ae828e708ba82524988b326e41c898a11d265894865a2e48c749111ce1d250c5b98617e132618cb1d239c8ca261ba3a4838d71ce0c630ccf42c41c6b8d1415a511922244c838b91aa16e8685b91e2b4958889d21ae828e710d18621a989131ae584508e932dab0679aa2dc9188d11d41c2dc8692542c628618c52268886b8dd4d42dc7391d26a958e90b717a8c86893b18682b3218a7182dc7d1ae1664d89190e2e426cbf26239c14a6a8c51323a4c3088a3a4c41d5191d2186b096d14a1aaa08529a235c294a11192e44c4c532c284618a538dcf0b70b745c4d868a0a3a486873a621aa5c850a3216226c508510ae1ac3b8b21424486498a16229a688e92341f44a8722e2284689610825b4988b09962cc3e8b923245c748e21ba30c749191ce35d0b0dd1862fc719190e24084d84c46930c5291d4451b)
(br 210
(k 8 22 0x5c90d09f30c32c9b20a1368e84da7624a9582c49b5b427ce90bf1ae4d5290712bec486b8a509b44c5c93117e8c84d95606333c6b88f42c444c51ce18a718434cb1864a45588108f42c14ab9a9e38cb70988c344442c61a9a15c4c8389aa3a48d13b16630c898d711121a2dc990d72b42e45f9aa23274861a0a39c53c1f51d0c34c46b8d1226284628e932c2dce355c52426d1d26a20ab888125235cac850a26234858dd18a2268c8a48a11ce8688e883a1a588529c63a44746a93d11a434718e72329886b8b9262434658b71ce688618628d2474748a54451b)
(k 8 25 0x26c6186313e17e9192b14e57c474cf09b35c30d2909f3a430d0511323a26c5c92921a20498a32136558e71071d24acad8dd0c348c8c96e20a7186b8c31362e47398a16e374618e90e22e47384f9ae8588588328648c618991023547491a0b91ae2fc7494130c2cc618bf12326c558d71ce8988886aa623443554115635c354b90a5284cb16d21a414648e716e2ac469354ac444c511318a71859868a263745c91d09f35c73a16248388dd11a41430d0d13135cb08d113132c509411d223e57d111ce222678598a199629c4f8e718c71835c9b2da558588aca7630c949611564446e8e32dc164254711364445c88893214a5088895616e408e311c4344d8dd27a3446b8b91ce628888d72628c8a785999e1ae618dd1d239d0b46c2ac35cc319626230d970e71965b5130e72cc256878dd4d4c488ea0e1a2888e90a69ae30d051c61863746893d1ae2e47398a23a4445c931464474618e91721626b8e742d57))))
(br 141
(br 162
(k 8 25 0x1625048b88d474828cb15a1c4b08b0a1a4d48c8738c91aa988e31d2183654a797d22e2f4a08a51d2888528cf162374868e734427c8e9130bd2fc648872162e46b85310d18c8b89291721a4448399639c18a889411623a4c30d10e91c4509312cc294e311121a5b49a94916648c6e889a622dabc9411d219630c5fa3219e9283b9252a6858b390523244c8692b19683861a2e18671ac6e195709316626c8e88114245c4f8b114e42c558c517a3747490d0b30b726cbf1111965c4a08b11d2618988c317e5c8e71612922ac989ae20a71b5628644c2f8830b732c27ccf1262e45f865a2e1d288856865a324345b90e18a32c5c8d516e2c474986374738a08d1262284b311338d87)
(br 210
(k 6 20 0x9aa3a989411325e4ac8ad0d719e166988e74942ac8114130c41d711a258430c5c8d1196354aca0a16e39d0d0a527a4c46490d1422b51910538c2cce914d2464c48e8a517a3a511)
(k 8 27 0x32c24a98a2639ca08bd0c542c618b11a25844a49591d1125650508ea528b8a688ea623450d0a51862f5190a538c748c18cf2461ec528d122e5045e8e94441c4a085111d1ce98862a163a48c84d889a4a4347389f14a464a10e31d218c829621968b86290d0f633c8c94117a29474a2214a35c5c8811ba434739a2136256a08811563a48c8cb1c644c598678c911a27c528e74c44648e89b14a374868e72844c49a8e320a58865a2e1312fc6592314a3a51105b99639c6b8b3345cf5bc30cb891912629c678ad1ce2fc42c838e22ac8b8dd1962e2598a4a1a44cac8e31d21aa1c4648a51ce9888c90721a45c748e71c6508988e30c645c749052c42dc4d8e91ce374869a209b2fc688a519645c5e8e9445c30928b728645ccb17a42c628d114a37432c5992322e5f8e911346432cb911d21a464b68b324a2c4a08e930c738588a11a24c4d70a538dab)))
(br 171
(br 162
(k 8 23 0x12b44c598d720a3747490d1131ae2944d8c528630c748b332c738899c624a186888b11d239d0b1112162fc8b90d1922dc5c89291130c41cd51d2186828e710720a3a48699622671b9e0c548c44cb320e2945c92f1ae4a4689352623748692b1d2216828e71192e2344828c32c23a4cb11338dab0b310b35c958e92223548b8932262fc4646b8e930c738649311664ec5b8c31d26585b9c6c385c88599e17a4d917126344538d525644c5f84085fa22354589863a4738989291a23a4cb11338d81)
(k 7 23 0x10711e374598c91aa4c418ccf10e29c4991317e19e2cc6b8a52da2c45c8e930c738678c914a35c5c9051a244c618e932c41c6e9c620a1ae558c50c64c4648d523a0c6678a722e15a958e922224c898bf0991ae2dc6a8b11d2618e709899e3545091717230c828e91a2658828dd38d8106a99633c5b8679422c42c45c89b2921c50b166196b88d111358427665a0a2162f51910b156a08e90bf444738589111022e46a8bd1d26188291338d69))
(br 231
(br 180
(k 7 25 0x3e8544a118a17ca19190fa584688e932c33d3b22219e284544b314e584408d1162898898dd23e464838b34c424c898b117a2cca193619e9189f0cb2fc4146a97223a2dc4da161961569292f15a6b8e70448a21c42fcd511a172408bd1623a4c311314a30ce3)
(br 162
(k 8 20 0x26c4990b156414598d11d21d2528dd0e94a49887497215a2ac619ae39c474b68a12624d44686498a50c53cb3a6e20a5999620e44c529c62324bc928931ba3145b85b9d2434648d51722fc26c628b91622cc7498639c444b895b1a229450867a6222e41c89a9e1d259874b0a658618a538d811071662dc7490d2622e44d8bf10d172314598e930c7385989b18a56c989191422229a88d32c474828a538d6f0d70cf49442cb7106584978d51d24445f86a8b71d2618e717d21a3248e9492324144989e986292598e932c50c4c8a538d87)
(br 168
(k 8 29 0x16e3146b89b1662fc61861a5e23274855a6217a2b474a2239c24a8e8a530a56c8693120e2564d8d71722cc6899619e2ac5990721629c588ad1a2314648bd1d21968885e9365840c6659aa1965f8811192e44c50d0529965b8e711d2462e48694d14a35c32cb317a3a4c30e9375a510b1261268389b2864bc6a91117e17e2dc598d71726189d8b33a4738438b32621a45591119230c1bc3d8a214a082618d51924ac328ee14a5c8d132d810d722624c6e8a717a20c628d52222dc7490d17226c5f8a186a8e22c4a08812164149492f1ae2e4749861074444353b262324b690514a35c5999639d6f0568fa30ce3)
(k 7 19 0x19e1ae928ad0c52dc41d0509b50cb092f1aa23274885a221665f85f8b71ae2e4588b31d2618e70b31360e2618390b21443e846842104528d11722844f4e91ae1ae44c6a8b91369899620e4143e9c620e35c4c8ad1922dc6a88c9d218a8885997e19e35c5c8b11663a4c31ce0e21446795b0fa2cc528d11312e4444c31ae22e3a4a132c44c828c338da5))))
(br 113
(k 2 3 0x44c828c3)
(br 162
(br 195
(k 5 12 0x21a24a598ab2222fc618558c34bc4948f089a0e6a8619d239c1928c94918a2dc618389663a4cb)
(k 8 25 0x1ba35c8393119e2fc5c83e9aa284688509662262acad1d239c16e50d1127a0e45392b2c24c48396d292464508d51d2658558d10bd35c898d51263745c8a71d21365f84c8b71aa3a4c31ce1112cea19352da2cc7491914265ade24a4f45c9171a22b46a91f26244cb09192223a4868bf067a22354748b130c508e706787b1d2888d50b7284b88529a26586e8b316e5847490d11d2fc35c5b8d51d2618599a2284738208d12924c4b68e9232284cb58c1668e8859ae2dc868889262e44d85997e1723149e8b11663a4c31ce32e3149a96d1663a48c8a132d6f70c2328386296e3445c8dd1d24342ccbf0b71722cc6b8e9162618e718311d1c49588b942104284348ca20a5396d1d265b5624a2ac628b71aa24c5c8e91ba4345f85b8c516635c748b130c2cca11ce132284528d11724143886a8ab11241893166166618e932d81))
(br 168
(k 8 26 0x4746e91921a35c988b91362fc3449887d20e4344d9051ae2e4cb13d1854949b93b17a434858e930c7382ac4c99e45c6291117e26c9190d1922dc6a8e90cf14a2e4828d732c314389411622045c8b31ae2947498639d6f10725e24c888d51362dc5392b1d21362ccbf0d516e3a4c31ce112264568538fa2624a89b1422946b8b9166344cb61c464828d118a4a45c89f14e18c4194321a48c928b713616e5691108f2fc6a85f8b71722cc6b986186748e70510b71c42b9310d21363290d0b228460c4c9aa1aa5c8d132d810d116e41c4d96117e30c2f5110cf2b46a8619d239c2cc618ab2862dc3193b1362946b8b92623542c88e8d5284294d132d69)
(k 8 21 0x56925156584978d522218c418e921a16e4985997e2222e4678a51ae2c4598e930c738628c310e2dc749192da2946b8b9093284294d132c1ae6789b24621c528dd1d22e426c598bd16e444bf1ce2221c4408d714a2cc5c8b11d261892889286584598b914a45c8396d292284748d09114641450514321ab88529a265b920ad35c2849296626c6a8a72563a45c85997e2824345c8b116635c7498639c60c8e9351ae53c959310c3464354a71355b4445050b734474996d589285596e20e5996115a1928c8d51d21368884d8b32fc2fc5b8b914a2c4598d71d2618e708f20a3543448d0fa2e44d8c51112dc33cd70b9082144c332d81)))))))))
(br 141
(k 8 26 0x18a1a24f906374b708335c4ac4f8d718a15c2fa860f65384987621c35c770539364acbf0d710624c230d714c33c558d744c1a23146496e3548893121637474877226318558b71aea986b8a51322c48e88ea4a2ac474a1125434628c926a44c74833d134444446ba6216e8f84d97e5982fcab1d28b8598a094a2e4558d51422268683ea6229c414c924a45c6b8c532c73835d0b2ce1bc9b88d25e2fc8f8c919e3546591d23244c388b10b92322245e92d0d12c49b91d1aa5650511324a2e48ca622622864c88d26a354858b714a4645e91d44432d170a72327498616e4d4629252267184691915a1c4478cf156314db)
(br 171
(k 8 25 0x3549b13e0d12dd0b08331435c6b0ee45c958bd0f63245388719e08f35c5691121a44c529311d233c648872ac29c12cb719221c8f90717e44d5308ca1641c41ccf1a22c49a93115a324869112261365f92b1d259817252a0a2fc9b8d121a43c9d85ca62494838829ae44c648b332c354a293b11a44c5e8c91562643d8b114e314494cb1114144486594a222678628d10e22c45c93d19e54c8c90535c4446892518a2e467a6215627ce930c30c4a8b11422b45287d0be4ec4388f25632c6b8c520e44ce30539862e4a184d91e0fc9d86f19e6d8e7)
(br 231
(k 8 28 0x33c0725897e4142564d9311125c87717a2164f8871ba17e6b8c519229c35c8b8ad0b14344493119e44c888d514a3a4ab02ea3a23a889350b1414b59532c25345283e8d12e4538ab0b74942dd0d0c917a5f8e92cc20c468528a111233c8708a1428c8a2a6a4dc3b84988919e3888f14e2225f852966282a185c87114419e888d52c28985b9a213621c8c8b94c4434c918a35ccb1410950c52dca68891669285ba321a29b9131413544a4711195c42e4b12620ca5144a8871123244989f11a32c948ab14a4645e8811aa888234ab13e7498639c4448e92520e2f430cc51ae16221d1338c464528991864446a93b15a1c4468ab0993142b5351ce33cdb)
(br 204
(k 8 30 0x20a4448687117e186344b124a45c6a8a71d2374568a11721862fc979291aa4145c90d2563a42cccb1122b46e8a111a294414d714ea18e707138c234318c31ba6487497a1d2474538c31662c4719051ba39c64a6a0b9276828c323a3a46488d17a564568a10cb4341f4e30e3374b7061a622844a89b1ce3246898a0c32dc5388d1d22845686197a19e30c931131863d85ea5220e6b88b91109a494748890ca2fc388ad1a223c538c51426590d4641a233d071192b45292f22244c8b8ab0814946a8c918a3a4444464e9162504979591ae314948d530c6e8e742c32c628c3172464db)
(br 195
(k 7 21 0x20e2fc928ab12535427c9596e4bc20c949d20d142d0d0bf444464838a126e2ac9a91319233c929311d24448f8bf2cc2325c90d17e2ac649311d20b72cd110d5494504d718a658e71191562e44d8c52162dc46888a521968285997a474a686893220a6a8d709f14e7498614a2dc628ab10e71846855a761c47388f23233cdb)
(br 213
(k 8 26 0x1a21c41c51120e264528898cb2762e4444c326c2fc8d14e20e6b8ad141136445250b114a2b465a5211124ab695615a284e91071d24451d1ce0c31c4e30ad2f4494568889d2324588e321e414688dd1ce9a86187d15a4ec8e8e311a3a4918c921e1c66e8a1156434b709295643c4a90d1362645091731427c948e91121c43287721a23c9b8bf1a2196568bd226061a0a5c8d121a2b4b30c329c6285c9428c86b85150717a45c6891326e4bcb906530c9485ba1a186928d515a43c2b48d1921ae558c51ba14a514e90d71a2408e742c3148894d1aa1a4438c3172464db)
(br 174
(k 1 0 0x0)
(br 183
(k 8 22 0x16e132284cb1052cc409312462ac74865a221ae464889a2196444918b32fc2dc8e8bf18a3448c8b314e4d86a90b49442c98885a224145392926a3a45b98639c444929c61414c4db16d20a2f4568dd20e434598e923a39c39c8e8e94d48b8e30b32924a48691d1563a46e8e32dc26a988a122e344c51051d24449291746433c868c31d2444408dd1ce35d0b11122e33c8c9b6a2826c929111d24355f20a39c6d92b1c632c494738e90bf44432d2b13e24a7185c9b6186a0a861d25e89189b1d244c9290f21a39cb30b145c2b4618d11924c4888bd1ba3a492a6a22226c688ab1c6374284e91865b838864a6220c4c8b923a2845b8e91a26286785c91d2dc5e89f1664146da320d72c48c9411a245c619251561a2408d50ab3a4888e742dc9)
(k 7 24 0x50d1f21a3249492514e2fc568ab14236c738dd2464744948f8e720e4148e86325e4ec26d2318636ca09531c6af8a1a2e2f42345689f14a38c648bd23a3a46ea6a0b9156828c326a4a48e8e91ba38cb71311b639c619171d2344c50b71d22545f93118a3446593d1422b4868db46441c5b8cf1d2324868c51ba39d0b)))))))))))))))))),
(br 135
(br 69
(br 113
(k 1 0 0x0)
(br 109
(k 3 4 0xb993624c1a4c3)
(br 115
(k 1 0 0x0)
(br 183
(br 57
(k 6 18 0x54c30c5f8b74ec3a50b2322761114eccb23a45c6e90718a4653110b2e6ad8494cb18a2fc8395b2a64644da562164c52314e17e2e4988c3286598749562162b45992b35c3a513)
(br 207
(k 7 24 0x12f02542c598ab2323748990725635444ccb2761ae344a991124630c6a91d20e2fc6ea0a04a44ce90d515a2dcad95320e2cd0d0025d4068679772b226e618c91aa45c9e91d1ba47c839130cb3a432d2b1132fc42c2f4e91a256c6592b1925989793723e41d05068ab2918959134c447c89a7628635c978b322621c4da1a3389d8a523a35c5588f91119e619071ba56c598528c51863750b12b4c43a51308898633c6a8ab48c61)
(br 12
(br 48
(k 8 19 0x2cca190b1d2474a992317e26261859a1a2864ec6b8ab21654c918bf1861368688e931186434478c92cc0d0bd1868986b86ba164ac918dd20e186898e92321ae44c6188f21a5984d88114a3548c9052e4464889252fc8509599633c6b90b11130c8e88ea461ae5f8dd20e23a5986191920e4d8e90cb256868748c344dc912b24a2cc9b9191721268e855a46354839131ba2224748c9d218a26d0d0c30c62dc558b322611a7489b2222223750b18a22691aea23242c8e9130cf3a49d885a0a44441d2311118a434a087b30c8511119644c6297edb8659430ab42ca98dd20e48c59885a3a2626191315923a464689113a42cc4da1a1963a45989f23a42c868d5192262678b110d22650cc31131ae5588598a19644c30d052fc44c62a46ba86a8cb2162b49285b9721ae5589b10b4643451111109b32cbf0c344c33ce9215a5)
(br 51
(k 6 17 0x142929310cb2e4689112462cc8e88ea3e216629071ba0b342ca198b13e20c8b9071924c45b86b9968c855a2622632c679d22e250c979192b64ac298b322626d0d)
(k 8 22 0x2766190b16648c468ab23a3142cd071ba23a8988e8cb2268c86591920e23c9b13c33c5b8a122274835e6191918a56c9589b13c298b322686850cd71054ec7486ba3a1aea990d0c62ac8984d874a3a35cb30d722698862a4619e44c5997e2522cc629231434944350523a2ac50cd710d54c48d130d742cc30ac1963a45994118a494888b98b335c50c599361728e86315648c5f8c195312542c919861863a51310b1964ec888ab23a17a8986b9131ba6886b9134c49188997e2e650c8891d24a24a8592322661b7a1722cc928e92322ac8e865a261ae44d3124624644cbf10d25e276c19431aa6bc3d94122242cc36dc4449192b11142c629071aa3a46e850cc34342fc474c344c2e4494c314a26c749112b631489996d285612532c8591d10b44447d2318a3742e485a3216632ca194d20e2b49b11d44c44c8e9d225247ca79172324746b95b0a629c5996d25644d0d13d75)))
(br 222
(br 39
(k 6 21 0x12b50c494c323e2229d8ab2a629c568c523a44c9190716237428661905252464ad92b0a644cd104c53b4449194726e23c569072a644cbf0c328642c5e919192598ac92f23e7488e94316644d0d)
(br 21
(k 8 24 0x32c6b86ea1633c4d8ab2262cc33cb10b322654c318c513e21cd10d722698883a4624644cbf1250812dc859131964346a9862324ec6b91d226494388b111924a68889ac22269886791343488883a4624644cbf09796e444918a51564948990b30c850b91a2414195292c254c5592b22223432c5710224a6288ea26166568dd1132168c888a0e21644c8f1073544bc899d21ae44d0d1e4276a19831663a42cd0d0d718c559532261ae8e9231132fc33c9b8a1a6248c8591330cb5)
(k 7 19 0xc535c5f8cf1964c49193b10b47432cc322616e7486191343448c828a9a764ac898899d22ac35d0b0ab2163188b98a25644c6490b4649d12b1ae25e9d91110e26c9191d0c62ac4946193742c898658b73a445cc50d72864ac898c94642519c60c5c865a8618688865ab654c565230b326c30d1d15624a4449ba1644c44c8e9d20fa62895847a1644c64a3222235c4ad2523a46444461a16166838dd12b434748748c3196898f2d8885)))
(br 21
(k 8 28 0x82a82464989112463446a8dd20e44c44ce908ea224c5250c52843888996213b0ad50ccb162344a98ab24626c839131ba23a33ce909430c4ecb743430c30d3b1aa26c45ccb25641c898e91ba1565689f0cb18642cb70c31133452321435c1c4cb35a284aa8d114a23c5695b16e3144d8ab2164ac918dd20e196898e90cb26244c6490d1728c88690b14a50c6e8c622633c619265a85294e13150c918c52324ac89861a3a196c79071925f88391f26e50c6590b12530c4a4d729e17295861a262469888f21a324b3)
(k 8 22 0x17242c2e4d723a444558ad2263742ac5ca3217244c4d91e226838d5137226748959131aa8688584c9863448f9231aa374838a199620e3748890b24c41c8faa6186898474b33a44ec89919136868658e913150ca9897a22414cd865a5624644d6b0cb56c30d3b15615a3a50b11320e3188598a25644c4f8c90e942d190d727644c569074349d0cb24a276888d116648c42c9b23e1ae8e8c520e3741ae85a3244c32c679d228644c44cc31aa8684a33856d431294445588ca16474a68d51ba41c8986e8cf3a432c9586321644d250c32268689190b18632c959432324c4868c92cc610a51432766195315621662885a3a26c4ec8eae623249868a46246899071ba196748a7065a22494839132fc2ac9b8d729e4c48f8c5a2632c958c92cc2dc4194309653c599134344f))))))
(br 189
(k 8 26 0x7491922e4dc50d2b23a47c829470b708741d2309b53c20d3b21a246898a71132fc1aa50cbf24a13a3551112f3144950b1252865989b96d17a4d4a091154c2949895346450c9b12548c48d1330c4ac978c90de35c50c8f99d20e4dcb895914335c50c93414565831314444445313b6cc4c488ae62224d8889663a42646a9352569286190d26e5ac33d2b4644ec49830c3d8a71929da1a3a48c8b34a453cc50c320e2cc8c90d13b6cd1d0c4a86ad84dd1d44ccb)
(br 207
(br 48
(k 7 24 0x13b12550c8291129e29453d1d32c222a19860b74ed5313b286298a19661862dc632321664ec5ca562e630d710cf35c24aa19112322f42594f10e27c3197323a54d5b1192566289d9562569a88c9251d23549d8dd42c3a5130bf11d30c858ab12531523)
(br 45
(k 7 31 0x35d0b15a144c5953196284588c914a34442d111aa2e4558659d247c30cb320e1aa95861aee1d2898dd14f22232c898d556c30c495131aa868a190d192464dd98b2ee4d49491d09629c4389f162314318831262fc559731361aa959131ae9883750b33c30c8f92f2162ac8ea0a11f2dc5095b14a14c9886b14e3745689b22242c899074ec49430cd122641d23)
(br 33
(br 66
(k 6 20 0x8114a2dc3893b21a144508d519227c6787495619635c899862763a46291934442c928ab2329585b8cf2c43a51112b2265f8898bf20e33d23)
(br 90
(k 7 24 0x918cf1064744795315642c898dd1d228644c569071566b86b8c32cc4448388f16e354bf04353b2561bc8887b19e24c5999635c5c88698618a8584dd0b474749131ba1aa2f488a0e2269186b8e92adb114321a41c8e895ae64943189b16648c89a620c932c8f90724a2948895319e2cca78d711142c7486ba320c54ecc31074746e9231232fc5cca18b32469886191d44d75)
(k 8 33 0x2e4e91ae30c9d86e99e41486885a5612a264448a512b4643e88c94229c444ad12f24c598c513b4744d8d718644ccb0c348c32c898c32fc30ca188ea26186858b71d228e4eca199e2863a5112461d2196839aa14e558748ab14e24c6eaa618623a7492b2265984d8d71434ec5b8c32268684654314332cad892a5621ca79131661963a44f8d52e44949b0d52565f833ccb414354689070c63146e95326e44d3b0b727661889a4611135cab0c92522c4418d50c621c4d91d1ae30c898ad4340d12f2d64ec958d11ba29c648bd08e24c32cb92b62fc1c8872a644c6b89b166166829350c62ac33cc315b4442ad23119314232628cf1d23750b5d41911116626c319132524d4558899861863a50b1413144ac858c32268c8929111662e6858d51074ec7491d18620e9186597e1d2465136c432c4d91343479)))
(k 8 36 0xa194f14f4648f9311564ec6e90722635442ce90c343423c5fa5618626442d1115a2e48e9311ba4ec8f9072263542e4e908c90a44d0d08893a1ba8596e1a244c83a462324948b92912a374a98ad0a22c4508d527a62c988d120e2e4898859d2216ad8a714333c8f9050b32329589597e22630d3b0d122641d230c322686832338b50f223e35c85885a322e4ad8928952b654d232c22769b85f8f623c56931256232558dd12544c2cd071aa21654c599d22562765b8a126256c6b90715a44d0d09426c9493126e2cc4451f0d54945ace905796e19e4d8a7434494434128670f29d98628626295a3218633cd705331416ead97f31645cb396d28235c9291926e2cca791f28e60d1d0c344ccb))))
(br 231
(k 8 24 0x54c4dd2528e2fc8984dd251a2354c313144444c619411924451925e16ead8a1a9e23a82882a1a1864bcd7068a224a46a93729a1aa5c89919e6cc6b8a118a4bc2995b1ba2b483a7620a9582e50527a4c430c82a524d452852a32256a783988310530cd710526c838b31d212f2dd251312321f4568e924a26c4ed29444252869371864444ed3124a51c9a9191666cd1d1252866289a93b44ccb04796e44c888e92465586b86b9a3494569232a62325b8e91aa3750b)
(br 66
(br 12
(k 8 20 0x105222494688bf19637489907065a0a495430cb3a42ac6192518a2c4838ad22244d610b719630c1c5191d25c8959aa23a33c898c34342cc5c882996354678b11923144ac8596e4442cd2311d2265f8a091f0b7414888d1232354869130f66185625e4948e8d721633c6491115a45c6a9071ba3a441c6b8cf2163747492629c56cb592b2fc4c4958d718a474898a715a658b629a49489859a8641c6a8599d226c42d050cb43488883a4620a4346a90b2321ec899862464c4959132fc61)
(br 192
(k 8 22 0x294559ae4c4688b90e218c4f8d519e2c4648c518b0838869d9532865b86597e27616e8683922e464a19252222ac4ed531aa6182e4d148c47432cc31d289842cc321a344499291723745690722635450ce914e0ba286618b31924ec538c515a6588b9132fc32c85a0a2263452313c50c4c4c51723545584da56374749072262225f8a70b918644cb30c30b34ac89996226918b62624948591d2762b4838869aa44426c679d21868288c97e1d28986890748c61)
(br 222
(k 8 27 0x2f4d719e2165b8b12222d6434d99532e62cc89986186464628d523a2dcb90c348c32c898c32fc2cc5c882996354678b11923144ac8596e4443452312b2265f865897a4644c8c953216444558d530c2b06193148c8588126e32c6e91315a41c5b4a190b44418c8991e24644cab1aa1664948990b4ac24a6191925644c858fa1967482dcc31562cc89a1a0c34348c9252525acad9532264746b8c52e44f1251ae2945c90526e4745e8c521a2b48b88f1924649585ba16354838cf1ba44c748a716b2565f84d94f25635c8e91332c5b)
(k 8 26 0x1722f4414cb1aa33c588c918a1965b91110b48c44cbf13b23a45c8288fa464948c9132166186791d222434508b114e4ac568ab11142c928e920e374ad84d8d7186434830ad186276bb8ab21656c749071ba1ba134cf0c334441c4d94a0686b8dd1d2318a197e11f30d2311d1d2464a790b1ae4ac8696617a3a513184344588bd1232dc568a119e24c6e8d520e3a453845d432fc53c619431ae44c9589b21a598839131d22fc6b9192e41865b8b30c335c568a51362768e8c52266589e14330c628b915a2ac298932e653cad95325648c678dd1d241c898478b72b64ac6496629c2cc618d723a44c628a715a658959132fc5b))))
(br 186
(br 48
(k 7 33 0x1131724746a8d719e2866186a9434ec4344da0a276888b88dd42c45c749131414746185ba764d44d86190d4143a45b87719e5589aa2215a30c6ea160c86188323e464588a115a2f4928a71ba41c4d8b919e316748bf0a618c4995b2a62ac6b9350dd44c324b30d54448595e1a2464a69772b6474588a114e2b4838bd19e18c4d8e92a62ac9a8dd1ae1ae2b46ea162564d4bf1432cc2f5131cc2dc6598a20e31523)
(br 90
(k 8 22 0x3d9964ec5c88714a35c4d8632a63a48991d1622ac1ae4d4cb14d47c8c92530c4c51111348c464c50b319e30c6e8e942c196388b71aa41c9295b256196499132461865986599e1ae888ab1113a44ac8994346423e619232b64ac6309196e6286b8c31ba3150b0ac50c50d0d156374838b30dd42c919251d224a4c48ca2244c354a10dd2c4294678b734447492888a764ac919131ba2b483888a0a3547485588f98621c898c54344148e8d52e5bd065a522565585ca0a2cc85885a223a44ac4dd0b49442d1d0e944c2b5236044f)
(k 8 33 0x42c888e9262374839231232fc5052b0c344c2cca1153226b08858c32463a4b112f25644cd109b1112948e8d718644c629962a64ec6b8dd15a4745c9071aa2168888e977136748619532168286a97e48c2f474a26c08534cb0d14a44c5192561968289312b2cc8891d0c348c4ed5b13742c5589590b35c3a461a26578b095b2ee60c5293524a2c45e8630cb464678d113644430d1f1373a45395315621c6b861a16314838dd2461865f89590b23a284b30e944c73032d3b434569a32ee35c6891f26a2d68c865b0615a4989aa3a54c6e9070bd2cc8989e88fa527488692b56c4649b1132869286b861a263185c8c319233cab0cb4442dc83a4619215e8c98a1865046e8e942c1905e96e226618dd1a2172344558ad35c6a8c918a29c3a46b99e1aa44c569072b64acbf07111a26c8891f20e2cc74925232172958679ae186898c532c1868f8c548c9d)))
(br 216
(br 87
(k 6 22 0x50d0d1434147499618c8c96b2a641c6e89898a44c30c888b117a54c6a95b1365f87492620a45c648b117a18ca9893232958828871265985f8b348c196869232566788995642c15a958cf19644cd7)
(br 57
(k 7 26 0x1191ae2b46891f0c350c989610c32e442d2b0b932c6a86594a1724dc9b10b16e48cab0c316e5c4ad89f1922f4588a115a54c9b92f14e2ac6791d1aa9d821a0e37416e3890b26e33ce906aa561846491d18635d0d13a25e162a18d113e1967489b15b33c62861a1621c6e9070cb35c3546889917a314648b11ae9592315629c4acb597e17235c6190b00332cb30943a513)
(k 8 27 0x10223c5593721a15a5c91d0c548c6e891a0e20e898839aa0a699656c67953256868b323a48c88891a0e37450c82a6a3144ad1915623285883a261585a85c8ab1e42ccb719e42ce913a30647c4654311f4eca6885a0a44c6e865a0e226ad8a1a5620e9189184d9d244cdd95b25642c444d72cc286b98b315623c898ad20e3550d113246444bf13c13b444c31ae2328592b14e2ac42c931431865991d11148c8982cd1141c434d50871367486191315a3548897e2d8858d723a3a4678811ba41c918ad0ab4443a4d51434344c48c90d1d2374a68a6a5648d291112fc32c61a2611150c858d712344c959663088595b29e44c6596128643448c61956226958858c335448c8990e9288893724a4ac8588f18a354838dd10b46454c989d224aa189e9411aa1aa928ad1ba3a4b905b98650c558b343420e8e8e944d81)))
(br 21
(k 8 33 0x32c6aa8641c749111834742e69d94314c4455315624a9196b13733c62c9197e1662acd718b46454d5b13b1aa26c678a51ae9588e8659d248d1311124a37474a1613b1294344ed3132c928a10c6186688b117a24c5288f20e374538659d229e5985baa624a918919563168c96b13733c30c6597e1862acd71232a6ad85cc4694332c3d9071623544d95317a33c528d74ac47426ce92468985688897a2dc748c91623546ea160c89893b0bd4ac3184da3a21c35d0b226132688749421c44f8659aa1d2678a0956196648859622166285b90b48c32c8997e1622045b8659724dc5590b17a1ec6a9863c84451f09b434928bd2d624c599531ba56c4792b2462c432d1320e2b44acd50bf12b20ca988f2dc35ca999e2265585b9d22624ac898a119e8c86a91119e2dc6e8e942cb5)
(br 48
(k 6 16 0xc3172264868d520e286748dd19e4ac30cd70c310d57c958b328e50c5c54d1aa2e68385b98a6582e54316620c91ab62764c491a6a1863a5130bd18a3750b)
(br 89
(k 5 10 0x5f8a9a4632c53d2b22635c42c6b8d108647c8695315644cc3)
(br 39
(k 8 31 0xb713150ca694710e354c320e44c748dd0cb1866783e92628435cad0d72ac5389d88ea2654c418b10b73a43a46ba22196568748dd18a318859131d2558534c34141969590724c13630ccb10e35c5e90b1923742e4c52b6132958a10cb2b41dcab0dd216498688ab1d231861a26c08a70942e4828b114a4dc478d51922f46795b2a64ac8385318a42c898dd0cf3a42745f05b9965686b8b71aa3186794216e4f8618cf16e5582e4cb186498a7064315231530d235cad92b0c344cbf)
(k 8 33 0x20d431923144f88728e1ae858cf2ee47c9594f31656c498a70d72ac42d3b24644c54c65937226264558d530c1326191343432c888d50c65acad95318a41c5692923a2844f8cf1264acbf06296e23c858d51d2374839130c31aa3a49591332c344899621ae3542dd0b226374838e90d51d24ac8990532c374618772c441d23604538858e923a41c9d923226196618b11ba1866895e1964ac899074344c48997e1284a86a9723446e8a1256196568659264d48e8c91622f426a57ad627c1c8a72b654c6b874a1616e3188598a21c8986598619644cbf0c348c42c44ccb26c444539561aa3a42349ba8624c8e8872a61d2858d70721ae6286322618332cc30c319e354568d116254c41a1a2765388997e19642c9b11348c1266b9560c8861362e4678cb3164ac538ab27644c474bf24611f4ec918d72262ac858d530c9d)))))))))))))))
(br 113
(k 1 0 0x0)
(br 177
(br 109
(k 5 24 0x32c2569d94f0865c4af0ad2ac4ac9920e21c9f94726e2f44a8c509b48c8c895a2e20c4989d98654c30cb3)
(br 133
(k 6 22 0x534a19490fa584a38b71065b4a7a4a24a509410cb26a82865a3a31456c32d4313553c6b8e746435d5314323a6a8979294ec748dd)
(br 137
(k 5 19 0x74874a6e23a564ad8b32629294f2c247c9593d08e94733d0d0cf48c2c4d718a17a8c892a8617a838e7)
(k 8 37 0x50c2c223ad3a225b46793d29223c4f4b091f13633d0d32ca795b1113a49b98b4fc474af0c321a318dd09a8a72c2658ad20e53c1d8b94944dc9a865a3e5fcc594f1ba9489f89d996c78838689064f89fa3211950d6706589b33c8e96b0de51c4f89317a3748391f10653c5c8ee0b926c8e91914e15e658a19a24d4a78c323e434649660a493147431a7623c5698b2823446e97b24a56c599072fc2fe7495f2324bcc593721a4d4318c919e53c61956098a764a4a498b166464c335c2864a45e9111434bcc328253c6789323a56c598dd20e8284ecc345c28635c418c90a19292b24dc9789b4146483994a10c5596d1ae20a49a7620a678a6a6a5445b53124a53ccb22e4643186b966958a692f15a41c5e95b24a2cc9598a136504499352761ecb5861a9a09b1a2618d7494678ad09d44435cbe92928247488956355230a69865b4af97b19e62cbf88f1ae374a79071262cc5589aa4620a958c5232a98e7))))
(br 57
(br 183
(br 109
(k 2 3 0x53c6a911)
(br 115
(k 1 0 0x0)
(br 186
(br 48
(k 6 17 0x2b235c859311862562ac8e8cf4ec4d94d1433a4838dd143136868659112fc2f48e96619e2f51311348c464c5)
(k 8 19 0x1262ac528b310b30c748a7a224742fc4accb2169d85586ea163185fa4617e32c59a262326283196725648c5993616633c42cc32464ec30cd118a464898dd20e45c474e913b22686826d3b1ae24a6191322e658321862226b92b1a23148c9131ba41c8b8899d227644d0d0599862e4958d12624ec888a522645ccb0c42dc5c8b31aa3a48e86310b314918bf2261922f45b8bf33c35cc312b2268682e4cb1560e4628c30c348c4ad3b0c32fc2fc9f0c318c0ec831672564d88591d1a244cb304c464928b9222474918b311f30ca193b0b313b30d0d13144c5246ea0a22e324538d52844a4749113441911111e23e91892a1644c568dd1aa41c8b88e9d22268683b92b192354888c331e2328b9131666584a0b730c528b923a26c30d0b24644c6e9071aa13674861a1a27635c5987717244ccb0c49d))
(br 201
(k 6 19 0x494d71a253c9e93123e41c95883a86286898959432268c88b84b16630c830ab54c42c9592324c26c659d20c33453b0cb0cb4ac8391d1ba48cb58ab0d742d05083196172958b31ae44d0d)
(br 51
(k 6 23 0x6b92522e444ac91f29e3246a90714a2e45f8b708ba9e658858b314a5ac4f8a717e2e46891727a54c3d9864c430d2311920e8e8958dd4ec495130b73a450c5992b22626d0d)
(br 77
(k 4 9 0x21618c5298f1562263b83b9964ec42d2b)
(br 21
(k 8 20 0x1ac47d3b0cf44c858dd1d243415a85a3217e958618859ae50c2cd3112b4ec899962462b4a18b70d742c8c8a511e4ac6e91320e35442ce915343430ca19312261729d8e932c1912b0d50e26592317e2cc4c4559232dc50cc311f19644d3b0ab186374478c618646435d251d28588588f98632c689073143112f12550c5c88f1aa4ec958a52263748385b9d216629445cc312b4ec898e932c35c89a1a3c86193b2262fc358b31251d285889a5622e4ec988c918a30c898b332c3d)
(k 8 20 0x6ea5623c8f8a720e44c4acbf0ab31430c830ab56c47430d0b2cc2dc2b5172262942ac7716665830cb72162b4528dd1aa41c8988f1d216630c3891918a2345291332c4ac8b8c9216314679231862228e865a7641c6e865a2611d2dce918450c61913434172658bd16e1968b8d114e196628c30c348c4ad3b1132fc2fc9f0c318c0ec8310b23a44cb3274130679ae1ae618c51a2294839131ba22244d1906b3a444d0d0599864ac47d3b18a42c5291332c250649662ac898859d229c8893b21a2945f86a8b72162acc305ca564eca18c318a42c898a532c31))))))))
(br 201
(k 8 31 0x2ee0d725e2f45f9171a2aca4a4f42dd2b1ba2948f85995f0d742c6e91141442d5b1051865c895ad619e314a18bf1a247d230a196e445310cb0cb4dd1d08e9234951311721635c3192f2264948f0d10f6264568c51ba32c5591322e9d889a0e13e4ac9292319e42cd503153b3168f93720e464ad92b15626e85aa610b172584a79ae2dc6a95317e4148e93b20e3749307726e54c9790b3a415629a98a2e47caa99725e5ac9489dabe18667861a3a56c18d4914326c30d53232256598d712544c62a1a39c2bc598c324654cdb)
(br 207
(br 186
(br 78
(k 8 27 0x4ac318b70ab48c2cc658cf1ae858658c31ec32d3b0cb57c4ec55a6a2166286290615a2e4930c544c39c6b9130de5080e4c316623c6892b17244c710c31563a4988dd1722fc30d3b21a4ac7386b87116e2946191d10b4ec5c8c532c3a4509612628982fd1707d1c43188d0de4983229e4ec2bc7116e4746b83913e18c5595316d44c45d5f10639c4645b9861569189596616e2ac388b31ce3589280e9ae3a4828dd42c3446e8d74d4464a098a1286194f26e0e44a497a162169d865b1613ead88ca562ac30c858c61563b8b30e744c3446e8d74d435c7486f1ba24c838b711e468858e7314504988a12a62346a91118a918b622641c42cc316639c5f8d70e216e39d3b13122650c4711323439d2b10b2864ec6b823a5647cd198f22659c3b88d18a6583da6a2161f4618d711a2ac379261883e88d0a6294378bd14e2ac5b8e726c30cdb)
(k 8 24 0xd14ec45c9d99656c4d87713e2ac32c82a561866b91118a1ae918e712315626cb314317a3a473a261661029294325e2c4829111aa3a46ea162d64ec4650b22641c6e9310679aead8619062622e4e91434342ad2b1ce2b6232a194f1ae444858bb9860ee8e895a7619e898c532c41c659190bd494748e726c2507129e2624d9b616725635d0d24a27c435531ce3a44dd1d0c318c558749364446288fa4631650cb31254d44ad1911923a3a473a261624648e8d720a4446a8e91ba8584453136c3114308fa86658b71362ac7491118a156918629432cc48d2914f13150d1913b1569a8a18e91ce2f51311d11d494588d720a4446a8e91ba8584453136c61))
(br 51
(k 6 20 0x59c8292b16627c41d230e944c3245ea323141a29196e26e6183e8cb0a098635cb30c621c4d88e8d624a9186baa627c528dd1d2858559131869d86590b2764ac31887246375170cb25644c5690716e27c59a1a39c4c4db)
(br 216
(br 24
(k 7 19 0xb71295ac22e5ba7648c4f95b1232cc3b86591a19695895956166474a1a321964ac9193617e35c5995b25648c6311d2a650cc5061a769a8928a99d2474919072562cc73a2626e35c35d2b0d60e45e86baa645c4f8a52763a46ea161074ec4dd310f623cdb)
(br 48
(k 8 26 0x30c50ccb10b4ec6e89d9a216e4095b0392ac5e90710b18c4ed35346196598658ee1564d51309da3e4948391348c4748c9311ce628498e918648c8690723442c7493e1aa17a6b8bf2269588c9b60ee2cc6d9231722ac898e70653a49b0ab0d530c5b89f22e20c494bf25639c4c49596615662850c8d1172dc9d95f226314cb0cb0f60e45e8d71ba3a50b05ba8644c598e91ce4d8a78c336c250c916e4ac3185b95644c5f89f19e57c9d93518a2cc738a190d23232cc314f1864749d861a2e27ca98e91ba858858e71862ad2307119614c598a51ce2dc9b12b36c5b1190950d623c838dd1a22c45591a2f43184197e2765b8589ae2564d889a6a3144f855a462cc7386598628635c50c7b26e0e45e8c313e4ec6e8e942c24c598c336c43)
(k 8 30 0x2cc2cccb1262ac9d89f0e945c22665ad61569586597e39c32cc311321620d230631ce2ac5b9361923449a8c50c629cb989f21630c9193b13633c50cbf1262cc32c55a5639c50c5690735c50c838e944c9d0c336c3545b88d25e264568c50d61dc47937262374838d72263a48c9250ab56c8b8831532cc46474a16216958e705c96e1c4858d71864ec35d2b11731650c3b91a19e8988598a65891857a766d842d251b648c5c8a51a24148394114e39c18ce926c25)))
(k 7 22 0x28654c618a1a761d226c9d93544c20cad8c346448d05111088986928e942c4bc928ad13623c8383b0d686885a5621a4ec9296b20a24c4152b11953cac8b09ae474558d1a2630c1c48ba1620a33c9b0712cc4ecb712b314cb1ce16e186659070f623cdb))))
(br 231
(k 8 33 0x7492922247c9792320e3548b89f17229c558559ae11e598c91860d14445c89b1ba41c89a7624a6284d98b1868c83553b1ae8685f90d41495845cb394f50c689a30ee41c5386f12660c5c88d14a2ac8f8e924a2862b45ca321fc50c8c96b30c0eea19ae47423a67a2622ec78888992cc6299639c2e66594f23e26cc595b0762568b8b314f54c8e98f28e57c4744da4632e4f83449197e314a68cb2be53cbf91924a4bc5994730cb70b116e2845cccb173584a194117a1ec48c45d4f2b44652f12f1868289292328288865a762561f4d50773a4a98dd42c5cc628cb10e24c9186298654cdb)
(br 186
(br 78
(k 8 24 0x65865a865b89596608e619230ad2ac2cc558c612532c7494915a3750b13144c32c6185f8e2468b098a1131f47485f9862e4378dd24c2c48897128214a538e726c1f46a853192508948e922239cd1125286474828d128221a949111d239c39cb30451262cc619231565046e96e29e44ca18e71868c86b8cb1d22b46ea1623239cc50943a4869052e62e46b89b0cb44c558b31aa39c8e855a4622e48cc32221ce2ad3b0b318657c9daa622630c930e731435c6588ca4a3a45693b1ba858b61862566595311e2cc2dd2315a41c6a88ca2223a46488a1614e33c7393616e7483ea260bd48ca190d25644cb0a4a0fa2dc37853192508929111d239cd10c430cdb)
(k 8 36 0x2766592f31e49456830c5b9191265792945c3b86313e2c45e86594a54c689111192ac32ce917e21c4ec9b153474838dd0cb33c738d709b48c32c958e7136598678e91ce8987398a18b32c9193718a5c4a090522254c6a8e91ba858918c336c2dcad9230e944c5985ba560bd35c618dd42c42cc50c32fc738618cf14a42ca7868a4a414948829723a48891d09ba569d89491d44c629962464148890d1ce4d89589b36c19065a1a21c32cb913e2c45e8c32a62fc689071ba35c6789b1ce2a67489da222768e92311d2224ac739661664ac688dd2762946188d18c50ca79112a635c8e8c3464474474e917a4ac538b31ce8987398a2324949b8c51aa3a46ea1625626cdb0c44ec4a4cb226262b6861a9226c928b32b616255961282262958e91234440d67489b11f30c6592b0cb2ac6e96e1ae50ca7894a268c8618569569a87398a2e256435cb12824446a8e91ba8586189b36c61))
(br 21
(k 8 30 0x42cad93b262284528bd17224a628cf0b32dcb08ad1ba41c8988f1aa3a4868ad97e1ae9585c8b721635c6786898629c748b9a3a1734ad3b0cf0764ec958b344ccb09ba165ac48d432764c46e90722623c6a85b9d218a868ad97e1ae958a19311662e46b8cf18629c748a3a3a14733d13086a2e9d8c532c1916b2162164c4b31563748391311e35441c579d22a6868ad97e0b135d2b14326230c5c8a50463a451d1d1174ec2351332c3116b16e166858ab14e3748391311e354748898d543456cbf0b7216958a79431862e49788b94e2acc188ba6233c4a53b23a0de74867a266587a39c1266b8d111e354ad9610d61ec558b90d748c8e95323e4c432d3b0d51ae9586ba0e37432cbf0d720e4385b8ab18652867a261967484eccb226868e71e42b45993711e41ca992336c56ca18b32562e66d8e70ab48c9b)
(br 24
(k 6 23 0x474858679ae2ac6186b9322228f88fa7637489864a0e3545acad8ab09b44ce908b98644d0d12b28630c599832be4d4ad88ba4a2528c91119e2946b89b1d247462895a160e933d1332c738508889362ccdb)
(br 48
(k 8 37 0x1aa344958b90452dc648a114e2fca98b117a21c528e71ae0e42dcab07130c4ad9731e1dc30d350ab27c32d5f1662328989d8ab18c39cc50931ce30c4accb1d23750b09890b50c5293b0cb4ac2f4630e92344651318a4d4471111292a65b91315a41c6aa462464ecdb0ab2262cc738631b648c839111d24d88685b9d244c5f91925639c4acb30e71866287494312b2dc8c98f16644c3b8c532c564a09492222c4748dd42c15e6587b20e23cdb14316636c898e728248c838e926c25086a862629591319e1dc4f95317e2c244d730b720c32d8b1112ccaf9351ce2a6618418ab4ec39cc50d515654c748dd42c494978ad22241c6a87b48c46442d2520e444b08e90e239c9b13136c5b0cb2864ac648a71ba1ac568bd1721065f89b0c62ac4ecb70ab35c9a8c513e16e9186598639c4acb3153252354658e91ba858598c336c43)
(k 8 33 0x2dc6888111a658bd3162948286310e26c6789929e1bc538b323a54c3d8d715620e918931ce1962e48e92917e35c8f9371aa61868a761961967490727629c958b31ce898948b128254c888e92763750b1312764ac1d294a263148e89f0b748c48c9298639c324899662a62dc949371aa32c6e8e942c79088a626d88b8c908d354344c314f56c588bd15a41c1dca51562b6748a7a3a15a4ad5310718c43874936276678dd18a26250cbf12b35c2ad231ce2864148393721a4a48c89b0d74ac739660e933c918bd13229c958b31ce898928d718a2b48c8bd2822c4888e91ba8581f4cb18a54c5987b11e26a4353136c25)))))))))
(br 189
(br 109
(k 3 4 0x918918659869d953)
(br 101
(k 8 31 0x14f1170d54444c50d2aaa1886a7a57c495472e64a428e4a497a4a328a710d1172526193529e60c41a7624a5c89b2820d74ec5c92f2528e8a50a1a1a51d6b1113444ed0511d0c321a354649312525cca793524a42c3b1a26cc41a6e15e35c7709513a29c5b87d1423449b88f15e324869412522e49e9312cc4ed1f20e05293a4dc40a865bc50cd728e57c306a7aee24a8e90d252216b589b1728c83d94f56c26e5b4af94333d131292b247ca39d22ee29a5a4838950de2ac52a7611c9a88d13b2bc6785ca623144c4c908d464434d70529268586b96620a4d84dd6b44d2b)
(k 7 31 0x24654c888a710626cac891a3a3448f9311924f4a391728641c5c8cf0cf44c948d51312264bc8f8a722e354859d22322dd2b29e2269d883937216828919132fc35c8994720e54c8e9054344443449b2522fcb594927a2dc5c8d523a4144bcaf92929e3552514e2869b89b98a2768b89f0ab2cc494c194f282858a1929222a9853d0b2628c891a26618e7)))
(br 201
(br 109
(k 3 5 0x578659862ccad953)
(br 33
(br 115
(k 1 0 0x0)
(br 87
(k 6 31 0x26235c8e81b20e47c3796b2524dcd1865a1627c9793b31e54c318932560c624cab1a21965385ba9e2ce18c9b0a648c0cf4a49d996898898cb30c1866597e21630c4189f0d621cb3)
(br 192
(k 7 28 0x4649e9371a241c8f8c92622e46a85599e216919131075ac8b94f0a19363245c93120e2cc9aa562269d885a0a16e868a71232fc4948892317e4346a91330c2bec593727a51c8397f346444a79971063164a57311f4d4b38c52b61dc8b8b32864948c92b0b72be56c59a0a1554944dcd72864ec74a161861292d4cf44ccb)
(br 207
(k 7 25 0x25619e858ad95611e598b918a3246a89f16e45ca7889ad622691889a7629c5f88586ba4a4ec899861ae14aa18c51562765b845cb91a22d44c8570de1ec3a8890fa42c4a8810be4ac8c8d712c2944991a16e4d8b08d72d661845d431dc33cb08c344ccb)
(br 12
(k 7 28 0x918b30fa564389ae3a442cb720e25633c9b2621569d94f1a220c2c5130e923444d3522e3546485b98a1ae17a67a8624a414648d514a53c419071ba33c7492629c5f89289da22434a98bf1aa44cc30619312b69b9470b34ac5cc6192b22e9d83e8c31722f861a9e252262619362be314b595b4342dc8889b99e354598c950c14a2fccf44ccb)
(k 8 27 0xd719e48c8995b1075ac434629074aca791714e2fc35c2cd0b17e26c8998621622e9d94f2623246a8b30d130c33d1313b47430c6ba226585e92b2c23245394f26247c6e8c51a2354838831262fc5b855a4644c7490d0d70d742c8998611f27e618619ae4ac30c8591126c30d4f1721ae2e459a8619e899965a84a4748dd42c2ad231231bc8b94f10b4ac988a717e27635c4450b17e2e46a91330c48c8591924c5b4a78b72d64746189890d1422b46294927a41cb986b92642c9b92b28645d3b0469d2899961e85b88f9962869292917e374898ad1192628886591317e374570ad2e45ac92a561ae4749291e1928388f90735432c599d225244d0d1e4524a094f27a4a4a98d107d4649891f1114eca188f17235442d051192fc838dd091986465130d70cb4ec89ab623248c8592619e196829351924ec838d52629585c8b33a42c26594d0b144ca98ad25e41c6a95b0cb50c8c8b343485))))))
(br 21
(br 115
(k 1 0 0x0)
(br 87
(k 6 23 0x8fa763144792b23a2c2898ad1723746b95b0d642ca99230bf1ec838559261865983d90b3a4314a18932a64ac8c8a11668682b46899e2fcc787d16e2cc9b)
(br 192
(k 7 26 0xad8b91292dc2991f18a3246a93521625e6b9110b72169184d90621649849a8645ca7892a562269d90d0b3216828a71232fc2169293117e5846889b22248ca98a1a762dc44cb90b74342e44ec7b354c3041c934ec9b9352ce26c65c35d6730cbf88397357c57c95a3e276a389f92b53c42c8b8d515a2845c8a5136a182ccc344ccb)
(br 12
(k 8 22 0xd11ae4ac919131aa33c1bc408991ba4994f0cf45c538bf13b0d742c919131aa6185288698635c4643e9724d44d868a2223242ca195a19e898678c31361d47113b1254748998a65844cab19e2dc6e8c918a24c9590711315c26c8f1024346a88997229c5f86b94316e26c558b323244c8598627650c5689b13b4349b88c97256c958890c32cc1f4d712b2863b88f05c98624c529061194a51332c4f0b30d72f4588599a2444345311192e435d230cb4d46a8c918a1562cc319232dc4ac8989f14e1ec9a9112465f89d8cb16e3149889fa2e23e9191124a28285885a321565ad1330c85)
(br 222
(br 60
(k 7 19 0x26c32cb328629c2b86f13e5ac8988b99e2b655889a46216a987b11119e318ac93129e4744a51310b48c32cb92a62dc9d86ba0a2166a986196204414b92221ec5f8b71aa41c6e9261564748990b3a44ec8992518a464979531924750d)
(br 90
(k 8 19 0x74850a2650c5890521a44444d1d11d20c988888d515a41c898cb4ec20d530ab21691832c834ac2946190d1ba2e49310b09332c418b30bf0d7434c318a3a44751913b256a7835ccb2464ad310c52e43445092b1668989e1864ec6b88f16627655885a3a19635c59a261564ac89a621ae9186186199635cbf0cb2565c8fe2262cc44c599ae4c44a46b9131aa5ac9d9232a61ec588ab30c5c8858d731430c30ccb2fc30c7489f25e54c9188715647cb719c59c918b311e17a8987716e4ac9b)
(k 8 23 0x10b1ae2a69586f1a24eca18bf22615667889a465ac35c658b71664989d91353c172658c922248c4388f45c1966b8bf2265389b8cb0b74eca9923226354c310b12530c5048e99644c30c89a6221633ce90c31ae3a51106f1321f4618dd2dc32c35d0b2265086798f2f24dc4f8630d64bc5b92b24621c41488966314d113c24a689231ae2e45588f15a1ac62859a16374838b0a262168c859ab61362cc539d2226534a1a1a19e958598ab0c3434838dd24c30c30d3b22e1ae8587716620e8e8a197219e89851d133a4cb0f426c598cb13e42c3d84c8cf2ac2ac6f0d75ac35d5310b48c166888811622fc9308c996a785c8bf45c35c5f91329c20c5990b2dc2dc6591117245c949231294948588ea322522d68ea2617a2e4d530c85)))
(k 7 18 0x33c8e8979ae2dc5c93111348c4191729e1ae48d2b1231d24984da862269d8a70b32fc22659889912226628d114e15c4097310624aa189d97e18a4d84196e2462dcb911f354c309f97325645d3b2162cc4ed832b616ea789fb1628e4d88693b1ae2e44da861d226a9492b44ccb))))))
(br 115
(k 1 0 0x0)
(br 87
(k 6 16 0x1860bf30d3b2ce35c4d87725613647474a2627c5cc6191318c44d230cb226358748d742c42c9306499620c4789b10e1acb3)
(br 192
(br 30
(k 7 31 0x23a4950b222344978a50f645c30cab2522dc4793d1aa3748391f11d2d6748a197227aa788b92f306474948ab4c450d2b21a22e4186a9172b64dc5591d2923146892f1322b4b990b25637483a762522327490728689830d1121a4ac74aa625e5648891d292374838b321682889892a1691832d3b2164ac5994913247442d2320e37493)
(br 48
(k 7 24 0x1250c3474b094d1ba3445f8b316e4d4988b9246216829530c950c4952f15925256847d3b286474a9a2220a44c8f0b341c2e48e93d2b24d49490b126494d50d516632c5c9d206a354a68632b654c928b322623ca192f20e2b50d)
(br 63
(k 6 18 0x3446b8c51ba44c8e92f20e23c6a9230d511e5f8599d21ba5246596e20a5c8659134342e45989b16229415c859860a641d6b0c318c2f5130c354c2cc6795618642cb71d225642c5c8afa1a82855a465a80d)
(br 51
(k 8 21 0x1d2216444d719e44c2ccc51922266894f22e2269188314e2fc4348c86893244c6a9860a51f4648a112a1dc628a4956172148530c32cc14cad0c329c30cd10cf44ccb07116244447d3b1ba41c898659d21ae67898a5624a554c489f20e3a45c9021962e45b8a22562b483a460c91f4a111134430c4d93b2fc32c5990b4144ec899291565b48ca1a128858ad081444294cb2462dca98958cb18648c8995610224c558dd15c32cb911323c32d071073542dc599d218a2b49790724a474648d54347906b96611a678b72622e4418bf05fa4a2cc5b8d51726184c4b59864ec4a89d90663c3b95b25631e29867a26126314b332cb5)
(k 7 21 0x2f525123137414c314a3748993123a2b447c989191a28886597222647889a0e20a41cd50cb166748a18ad25e41c6491d24a3550d0cb2564ec32cd713b30c4ed111192224ec898b350c32cc50d521a4ec8e92f256374b708c9863a4a992b1533149d8dd42c32c858c32221868f8dd41444c68a4627632cb39472a6524838c50d6464ad97326e2cc8e861a264ac829232fc4f)))))
(br 12
(k 8 24 0xb70b342c95829aa618c26c748f62269191711353c1aea9a7620a2cd4326229c418bf1432762646a90d14e44cc303da762b4539731063a49586b931276a188e8e914a899961ae196858872762c28386596654c9186f0b92ac588dd24c3a4558689661d25b93b11343442d0514e4444192311922650c5b8d530c42c47d3b2562be30c30d17166a185b8c324c33d1332c196a191316656c62919093474a99232fc4f12507b3a45b889a5653ca690722e50c9d90d20a44442d231aa3242acc510629c5f89d8b91323545391330c2869d91d13235c648a188fa3a4448598629411a74a260a55845683885a234928028b2499963082dd0b0b12222e4479071a26b9131aa3243a4cf11348ca7895a2e20c538bf13b24642c53913156354c30c51ae1f44192513615f4ecc31a229c2dd6b0b753c274b69310ca2c24090d2b24dc47a860ab33d1332c67)
(br 30
(k 7 19 0x25644c47ce91aa33c48c7b22e1aea191129e1ba9d888aa64c45388317e08fa2235c8ea7644c629192166188591123241c6e926262444958b6a1656c679711aa51c30d1d0a6256b586b862d3f30c8b92b2869d8474e944ccb)
(br 51
(k 8 20 0xfa8591311333ca7867a2e226918d5192314418a717e286494888d1172354c314f28635c85882a76474355110cf44ccb10b0b932c50d3b20e44c464cf11922246889ad61aa958958c32dc2ac6a8dd18c42c61a0a12542d2311954c2e4619232162846e92616e2cce90b724a41c8c8d525e54c628c923a868f21ae2e49d85699e20c598bf0bf18a2dc6a98631e45c4fd3b2d65cc498b90ee56c26d2b0c314c324b310b31433d1332cb51430cf3a4a79171254acb593b21a414889532461563186b94e20c5f86b8c513646442cb71aa618889310a620c4992b11229e289130ca23430c51c591c41c49507d1192dc8110b31424a6191320a285351113441c44ac93156314b332c9d)
(k 8 35 0x30d2517a324678bf18a2dc6e96110b464a69312262328e88291d23c494d511341c17e618cb2161566b8a520e88832cb72162cce912925e41ca68c91aa4948ea1a1362dc959251ae54c264ab29e2568b88314e48c1ec888d530c4646b8531a22166189a8c94c4898c523a1aa8899619650c8895324615a9d92b0d71ba41c88a0a0cb4ec749231ba5b88893b1863750b09b2262cca10d72c4494888c33443545b8c523a324a98b1166868f217226c598d704d9964445c8b330c32c9d93711a44d4314354c32c618dd1d2858618c623226c5995325e375350d148c2ac6b98a0cb434958d11ba41c7496e5a84ecc322e42c8c8cf20a56c958632262164c95315621a6489f10e2849192f18a2c45e8ad11e374838e91432325b42c50b35c21a618a511e374838e92465b86191313635cb3058a5644c4387113e30c689532e49d095a0a0d14c51124a45c629532321668e9232fc4f))))))))))
(br 159
(br 109
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 207
(k 5 12 0x35c50d2322642c6e8d520e1722ac679d222686885a5611d30c8997e22662ce59292d656c9593729e42ccb)
(br 192
(k 6 20 0x12923a4dc5998b1aa2aca99230e944c3d85591324c9d8748dd42ca791714e2fc14d4ec8897f47c8c98b24a44ca190b30c354a798b13144cb595b25642ccb)
(br 216
(k 6 23 0x49444d531a224c9d9232524ac4ad0526a354648c522e50c889190dd42c50cac93b2264dc6a90b30c30c89a1a1ae24a8994e10d4ec8997e13145c8e8b5a52186898d525642ccb)
(br 222
(k 8 25 0x4ec898e919241c4ecbf1352ccad92b0c331430d190d52264acbb94f1926586595b24653c6193b2dc4ec61a160cf32c9788716627c53cb7156156918958c62b6358918f654c4996b2162269d89493124a4dca991922642cc312925644c8291d2a642c2ad3b2461961f4d711329c4ec6b94322642cc306414a5c8bf16627c3d96b16e2aca988ea161569d88590e48c494d711329c4c4918c523244c859861e85629a434648d520a504889292b20d28e96b2a642c9d89324624a6b8a71132fc444899232166185b8cb1ae33c8e9532462328593b0e944c5388997e17244c9190b30c19065a8621c9a9132d64749d8932a648c4ac558810f65ac498872a64ec9196e1ba8584d91324642cc309427644cc32b62226594125216e749052562c262889ada2268c86e8c342c9d19c222558cf1922dc8586b93b2264dc6a90b30c35c4951329c4ec8997e2624ac8591332c85)
(k 7 25 0x3a45592911348c4152b232444538bf12330c44c7b1134ec44d0d0a19aa1868992b32c2ee6586a98635ca992323a2569d9190cb20e3a49593b2c28989596b2a630c9196ee786598b136464dd86319e56c9491d10e5dca78ab16648c95892859b1656c95a262b64acb715b29ea988991f4ec2b12323e41c989532b633c4951316b3a45386b11d32c186a1a1a2465b92911323e9d86ba0a1965f8679254ac4ad1921444c619261ba32d0b)))))))
(br 207
(br 109
(k 1 1 0x13b)
(br 115
(k 1 0 0x0)
(br 66
(k 6 21 0x15644c599531ba2e47491913e45c538c51aa3245f93b2521565b90d11917e344869532ee25e9d95922661844cab1863142ad0b15a216c78b71052cccb)
(br 51
(k 5 16 0x2cc959231561bc2cc55ace27c32d1713254c32ccf0a499e8988994e1965f93b13b07b49432d132ee48cc3)
(k 8 23 0x16648c35cab1251d28991710b50c5393b1072fc868678aca4642cb691330c4a49596b23a42c67895a2622e33c979865dc8399624620c9b94f0ee62c8f90b0ab35c59874a2645c4952b10b414538538f64ec33cbf21a13625e9d8d722661867894a5650c4d90531e31485861a2e23a6a89896e41ccb03442c8c88e9d250c45cb713e192598a1a221262dd530b7216828558cf48c5cc89a1a2562cc838d52225f885a7612f4ec6b941222464899860ee35c9590b28622e5b89f0b754c44c8e96630642d050b319e9185991323a868838cb16e5f885a762865649d91330c310b322642c4648e9d21969588291d56442c9b8cb17a48c5c8d512692859913186868858869869d8c222e3a45b8631662168891d0cb44c42c9599e11333d530b319e918599134341268997e1569d8bb8d727644cc3275b1)))))
(br 231
(k 7 26 0x27a1ae6794309599e8988e9664148f90d1ba41c2cc4d97220ea0883a7617a6289190b2dc50d4f10b3542ccc90cf2464ac6293b0f668855a2e29c2dc6797e24a222a19470a74bc9b90d09d97e6a86893218a5b8a196615689862a2e618e7052a2e44c95895a5e226a38b5a3a23a85852a9e1364ac85ab62d6bb90732c4ecdb)
(br 66
(k 6 27 0x12531645ca394f26e464a99112b624a8592b15a4ec35c59a3e24c6785997e3742626192944c325071aa2267486192f15641c4951343443430d132564bcbb90b0ab35c4ad0531e18635cb332c738db)
(br 21
(k 8 31 0x3164aca19730de54c318c917a2b432cbf16627cb587b1260c6558c51472dc43865a16166918589411a21bcd71134ec44ca71771ae4c48f85ba1a26c3d8bf2a64648998624a47c8c8d70c342c4792b17e37430d130c941c6a86796b216748618b712544d0d17325650c5386f21626244cc31475dc2dc85a9e658320b32dc5c89911e374568ab226192838d50b32d642ce912f2864ad0d11120a324c786f16e45c67889ae66ec95895a16256d084d91d56c83977117216a799618833c899965648e98b0832944390b1ae2c23a4ab0de5ac33d231131660ec558532461f44386f26c2ac7b27622e33c9314e2862229d95907b44c44d311aa618b588ea265f87a39c4ecdb)
(br 6
(k 6 23 0x23a0b74ec8ea222644792b22e3245c90519e2fc498dd22641c6a84d8ab2d642c8b9d22862765b9134340f65788317e2b444cab1664145b8c91722166a83556731661859b1e31630ca7a2e5dc8399639c4ecdb)
(k 8 22 0x1610e72e4918d52224a49b873a564d4498749561a29d8a18c31ce868bb95b25648d530b59d22fc658c32e239d1312326e354a79531d23750b13b36c5ac6798b0f639c6188b99623e358d71562ce24655a562569b8a1a9e11f1ae619174ec1ac9d92b1ba4989d95b25648d531190b14744c96710e2ccd192327653c868a718639d13049956354a79531d23750b14f36c2510b13624c558d7153444678bf1ba44c325071aa0a544c988d51ba7484ecb71aa2b483a1a12b4c48591d11d44c83859aee21644d4f1aa658e713b36c3113b31e1dc30ccb0c656c414b30c3464a78c53164ac4acab0b91aa4a5230ab1864ed531352d63a4a192327641c73a26232504508d524a444a79531d23750b13136c9d)))))))))))))
(br 150
(br 133
(k 8 30 0x11130c9298329a50c4a89b11e3545093b19e1ec174ac92515a1c4a194d26a22626ab68a6ab215a4489b1aa88867886ada4a8ac9514dc4ec9294227664996276828bd12531432d190bd15e654a494329a2c459a565043546294d12b264c48cf2822c42cd1147432c8e94334648c828b3226355070ac85691144c648af434a688117a414a091923a41c6908c88995a8890523a2c4a50a191944cbe98b2c259cbb947246564a69492564bc2cc4ed132466a5251192846293709930c2c29d92325e5249ba521623890515112f2c40994ecc316654c4ec67996888c50b14ad0d111474415411610e6839ae2a26e8e7)
(br 109
(k 3 4 0x23243483911)
(br 113
(k 5 12 0x8890724650c24683a3a2bc142579aa4944449b0a1a626188b91d41430cd7)
(br 137
(k 8 33 0x5844a492a2e2cc0991121f4d14344089d9962942b47315f2ac112af96a276318618e21365789d8d129e2b43895b2c24a4bf11e1a22ce555614d45b49fa321865984d861a7e54c2bc8d4c44a45690d17b56492919166a8a2208f156888dd2a24a49a8b32f44a48ba7a5242353709f98635c9287d26a2045e95114a1a28c8cb0b893f2fa4c4b39a95857913f2cc479371725254306ba2250c564b926a22255a460ab464be9290ba2c49d9371422e4a489947411a8e9352c24ac8c894aa2554a18a18cf44450d3f11d284929d221a32cc50b0a22838e7)
(k 8 29 0x1230d720e8e8314c3494738688ab1ae41c73a564445849898b18a5bc5c8d120a4749593519e4f4558c316f2e6494618d52228b8b0a3e50c6b99629e2ac619612863145689926a324988e724a444b30cb14123a8291154c2562e68b99633c628e720e35c9792523c47495a6e4a46e8658d12c2544aa94928e26c5994326e4ac9291120e7489891d10750d190589170c35dcbc9852a250d3b18a2b29f8dd2d225eb095b23e41ca4931232061955173344cb1ae9d99515a15c3b88f17e51c4193f0d257c559312a246483a2227630c9b06a9969588896639d0d)))))
(br 115
(k 1 0 0x0)
(br 159
(br 109
(k 1 1 0x123)
(br 81
(k 8 27 0x5f85ea76315252324bcc593720e21c4ecb706f4ac52874a163246e84c8dd43457c9191926e4aca99612825346a92f2525ac52889a163a44a4dd33c5584ed132562464645288d13650444c3d94117e4a51125e534a199e53c5c8c513e41c599ae08c9721bc4c95126e1948e895a5e9190b1234ec479291aa216869172c2444444ab20e3750504da765388e88899b27a57ca08d725e17a9190232447d051114a450d8b0a1a0a9b8919562226a84d92923a44cb90a7a0a3249492f43456cc51133a444c314bf45c20a16286835cbaa22aaa3e29c5e8829725b45585e8b944caf882a5e5945553118a24a8b85f8d11aea0847cd515664a7642cc3088a3e4c49492f2264748b88f95929e4d44392923a4ecc9256292a08888b6a2e4bc64845c6542c4d54125247c44d2b1728c84ad1d145464d78a729e35c9891f2269b90732c2945f86ba0a504648dd26e2ace3)
(br 177
(k 8 29 0xb94ac748c52c250c9291129e1ec9891312333c48d292161d2529170599d25590d14324644c8890b4644bc6889915a44c918c129a4948695332e2349a95f286354888a50f61566790b24c53824a55a265ac9594318a6b8958dd2169d82465fad62929d96d14e474ac9412622da8688ca2e24a628b314d2765cc928a1a2256cb695918a57ca093126ccd8869562325853708893123262d1f27a2cca793754c45ce92166184c44bca095b2da8e85fa4a47c9a9594ec57d431660ad9aa8e90d4ac555132523a42be8e92525241d370c323a57c4d885ade2cc9291f26e41c5f93110b50c898b946419e979ae6585b90515a2aca1935252494899171ba504e3)
(br 201
(br 33
(k 7 18 0x689362ac5984acab35c16289a7629c48cbf1111232326b90b16144c5f89293b2e44455326e2626a82f9d2618ac93128623a8993b2aa4445b8aaa3e1d25c94111345c42d070b598624a8994346444cd732c25635ccb16650ca98870cb30c4648393b42c6e9261aa32ce3)
(br 21
(br 192
(k 8 29 0x284cb1132868c8632d62cc979110f650444cab2a61112fc8b91d2569d8839411664ed0b07d10b2cc378a729e50cc910d37412f2cc68a5682835cab48c0cb2dd1d17e554a194f15a29c688b91ae3745592324c0cb45c4da264f44c87b29a66c8f93b135286aa88c8ab48c47c919aa21a5c9a7113232b088ca522be48d531111822cc4c93d33682862a8221a444bf9671664f4b99192dc2ad2f15126a314599612a659c9e9195ac474b0955276504828d521a85885913286495371d2618a98ab2465ace3)
(br 12
(br 66
(k 7 19 0x3a5372164a49291703ea0ea095522217e8c85299237482855a4616653c9887b1564ec4d8832465b85f9231231234ed1313b41464891a3223ea1860a6e28665891a5220a48cd51234bc48c9a93d2b24dc8c891956b584451942c47ca1aa62167498624632c8586f1aa2ac4f8cf1ba4984d89b9965ace3)
(k 8 34 0x959132222325582cd1942c5053b0a53246e90524616620a9590b1ba4988891922e1729194d25e5ac6493720a43432d4316e1134650b0cb286a98d507b3a4c30cb2a648ce30cb0bd2cc5095522e324a78dd0c629c584988d514e564a799b30c42d0510b54c2e56b1ae1ae91888961262234a696b11e3544c92f2525645b8c928254c868e91ba414918919ae53c5395621644c918d6136226618e91ec494868b720e4c495861a2642c65a7619633c588b314e30c8284da464183d8a113e2e48f8c51ae4dc6088f15a41c5b88999618c3592b1665f84ac32d0b2468e8c3262374930ac93732c9186313e24c9792b12342c6ea8616e2ac9196b38c4f))
(br 222
(br 30
(k 6 18 0x46432cbf13e4bc5b9412a62ac5050b0afa269d8c91ba156918658ab14e41cd712b4142cc4acb91ae3745592324c51c32d131112c29d9171432644ed531232acb689298a2765b89da5e5ac4350b1373a4c30ab28648ce3)
(br 60
(k 6 27 0x98867a322946a862a3a5aca68a125e2d6918b71ae262ac855a922224654111132494861a0a15659937256196858dd0cb216344a791341c42c6e9d226e4645392f19242c6e90543432ca98919565ace3)
(br 66
(k 6 18 0x8995525e226888899d22349490d2565b4628dd0c94648288e91914a3749190542c3443793b0c648cb714329a494589550bd48c978991a25048289189aa765ac858c9444444d509b3a4c31432465ace3)
(k 8 31 0x12b22650c979530b7444a088ca161569d8c91ba41445d2312b216498265110f62dc9889b1aa3a4c30c30d75ace310d13744c6e90516e48c6b8899661969588698a1134449790746448d530a114a30c6ea1618644c858dd246a186b8529965ace313c464648ab13242c898dd20a4942ad2308ca4a1968b9261bc538a190b2d62c48292f1323449292316e354c3055a324dc598c913e284588bd19e2dc9592f1a248c828b91ba1ec2dc8f1ae1968388895a1966a86e9d218a30c9ba4a278678bd26e23c348ad2d656c358b313e2dc9584da1a41c8b8631262e44ed0510535cbf0a504f30ce309319614a5590516648c5c91709b2fc2ac6f14e1966b832d110f62dc4350b10b414978d530c2ace31fc9d))))
(k 7 34 0x444cf29e47c8b87b18a4c4948b72822c4ad8d525e4ac6e8c911116e918888b718c1ed0d14e2464acbf2d619648d432a622659865a762762264393724a35c4f92f41c25e59a0a10732c1f5132323748292342c2628891911941447cb713b354d39530ab62c53855966232658c526e3a454d0d0cb246a186587b1563a5171371965649da166189591728642c1868c94a54c6786192b172599231562764ac659ae196a789d90e374931232d632ce3))))
(br 192
(k 8 25 0x3a419e8ca228989f16e504989431aa2e48b8a08b70e94dd0b1114ec3ae4eccd8332be5dcaa94329e35ccb54c54ca18d72264187491d2325282c5132a62cc9b9432565f82cc7d14a648299ba12f4ac688d741411935cad48c13b355110be9565544449d44cac889a6269c44c4c8c5292535612522dab58e90e94dc414415114349782f5172be524a695926e48d4309ba1a32432c898bd14a2dcbba325544dce925e48d0b30c42c9591925e444828bd19e354528ab12b2e44c48724a2b4688a711935c5f88598610b4654311948c434dd24c54c8994f1ae26ce3)
(br 12
(br 51
(k 6 25 0x3a48990717e17e8892f22e1ae2cc6288ea162545f8bd14e1c4478a115a26c5c8b70c34c483a3217e20c61a76186216a18a5324434dd1432168286b8318f6918a192b262324859071ba4986589b0c35ace3)
(br 48
(k 7 21 0x2ac44cb317e354a18bb96e3243194f09b1d25049792922e6786594a4ec33cdd24622248c5990735c35c8592354c45c2dcd51623246e89f24641855a0a0d5474558b92c21bc588bf1ae4d4918dd24c42c444b0a2645c9488e9d2504829532460ea44c7b1354ec48cb91173142e44096e19647c5b9aa618a996b156374e3)
(k 8 32 0x2161c4a08952865a9071a227c588a10cf26c2ace91722f4628631662e64acb7137564988a711d13126cbf1292566b8c910d37444523083216828659430c542ca693b16e08a2be6786f1ecb088c94e1a242d411432c2a996b13b216918889d223a44c2ad172462dcb58e926e21a858c55f429ca1a5e618838b30cb50c2b50b2462ac6e9260d644ce310728635c958295552325951313b3246e8a7a0a1ae4ac6e93b192354828b712654cab049abe4dcaa86328622e2f5131d237482a1612535d23183252354a39531354ecb59050bf45c44d5f0ab48c628629323065b89da5e1966488994e5042528ca16282749861262ac9196b38c4f)))
(br 30
(k 7 21 0x33c7489d96e4f48b888a1a324948dd0b34142cd1910b50c9895314e20c4ecbf04a8d74448688f96e4bc48d2513b4a4858899553a42dd1930c1ec5990b1ba50c9312b14120e889131d25b45048892942c8b8a096110b50c5b9071928c996156354af9432d635ce3)
(br 48
(k 7 19 0xcf13616a658b71413a49b90721a50c6e8c910d2fc32c4c8b117a2dc6b88f29e2fc64966196a988b93b22627c919064142768e8b117e35c378dd26a48c930e922617aaa92311347c4455317e3242e5050e92269b84c89d8994450d0a0a223a48e92f2466a9862d61966188393635ce3)
(br 51
(k 8 22 0x22650c9795322214a85885a822269d8c91ba4149188c9112162dc44cbf19248ca090525e1966b8d530c21a6793720e2f46a93111345c6488897125e50c589071d2858b91ba2168285591348c039555112a645c828652c25b44c93717a504918b91aa3a4c32d4464aa92f2565649494120e4dc444b311913744c4c9071d2858889ae23a648dd1432168285c8cf48c196a190b1d250432c85a321ae918d130c250cb15648ca19c625642c679131132fc2fd3b1923742cc4c8d520e445050ab48c44c6596125e18a8b937216354748c920a618d596b38c79)
(k 8 26 0x204748b11374946a88ca8214ab0874a52282aa8c91ba232508d1068a5630c6a90b41411930c9d1562cc838b71aa50c32d0b2523a51110b2264746a92522253d0d02999626ce30b121a4f4899711a24d47496124a2163a4918d74a44ac8990b1868c85b94315648c858e911935caca2220e4646b897986374929610b921630d0d15944c414d11d221621a898d708947474959444b508b99620cb595314e2323548b9864bc948930d148c6b92b11331445c9292f2464ad431431d248c691431d248cb70bf4144747493b1122f4628a11623750b1590e94746b966232196a191318a284b9274226aa91716d5048c92b12b226868dd1134dd310d72d630c4d9c60c344c59889996276918889d24a4b588caa65b46292b0d54141966192b1ba48d4312b22e374b71131d25649d8dd42c5649d8d714e1bca791341c2cc2e4cb1ae44d0d1371565ace31e44f))))))))
(br 45
(br 237
(k 8 43 0xa19192dc8b90b156444344cf0d148c33d4f06793637513113166868495131112cc689070fa50c419050ab26cd70899563145b8f629c30645cb08a715a66d13312314a692b2b25dcb28992be47c3d92f20e2228587d252434b595b16e50c2dc8314325662c86937106aa89b9313545cc8c92b504474c91292e4598899ae6585b8b354c2be898c922e41c6a87b20a50c4f9532fc60ca9a7614f4149191315a4444391713e324529531aa4ec374cf0f642c931451234948c88fb1657c648cf1aa27a9483d8d7156868cb18a18150c868a525e5fcb991145c435492da052a2e495432224a4a98ab2b65553110d56448d1d0988c54ed411a72469b847488afe5ccb295934650cd995304957f464b993d26233ca48b356c2b90d33615532d5f23e2649d937246898949372c2858aa9d2618928d713b30c4d88396e32ce3)
(k 7 22 0x33c85874a824a48b8a19ba4642ac889ae1563d88599216e82857cab2565ac82917216918a717e16147ca1859cada76b597f1322ac9289d925246888c526218223248c869534449d96144c2fc92a2e17ed3855a5e286858899d261860d0b2265545551128629c6288c96e45c5f841abe14a6484f4c90bea864348891d13542c94a3228a324d51132fcc30c92264388f931256a086191d2cc354b90d541c232619ae6589d85ba0e4944954325248ce3))
(k 7 23 0x4ac748859ba494918d11ae24a44435d191ba8982cd2b4143a46f0e91ec2dd1709b1073469597e2265384ecb697335c232928c144c6a94129e2dc6481d89196e5fc8c9732265f85c90629c5984b2162ced3891a863362269d9363a4c31112aa50c41d0b256534a488ca5e226232a1a2e22e5c88eab22324749a8bf20e44443977136af8e918325694885a822224a4d732c494af94126e262838dd0d5414e3))))))
(br 168
(br 110
(k 3 5 0x43460886a8622674905)
(br 130
(k 7 27 0x12f2ee4d405bac29da7a5fca0975292464196619614bc4ed4d091a76524a689eaa6a18ad89e96132c8cada8f89186baaa8888b94353c09916a54c9b9492462dc588c91aa6046b8bd1829da3e948949372cc345590c92c22bc9ba0e25e4781aa658b1166a4a3a2325588385b85ac32c5d2c29d8a71622c2b686bab63443b9864dc8ea3e33c8c8ab16686841d2f1194dc9195923a354a194d22e4d50b12336c47c52889252474e3)
(br 140
(k 8 30 0x23a20ead8d72c21ae51c568cf20e859853162a6bb9a9097a825c4c59615b425ebb98b20e30cb991f2dea78b0897a9e41d4308391d42c618bd524474659432e49e84752b2b6314688bf1726ccbb98f16635c4d8c32be48d311414dc1d2be8bd25660c599231296044996b1290d742c658ce9d226e48c6918aa3848ca5302b89af1b75dcad8528e92d6d48b78949968b89ba9e25232d4920e0d22f52514326e5dcb92da14a45c594932b612b595c54c4256b59232de28e678a12fa56ca98a52ea4c483a3a067a5248c2b91d51d1127a8985852943445cdb)
(br 145
(k 7 29 0x2f52905596a554988a327a6b99123a1866285fa2e226888a14944c51f0c55346d8b72fa54c979430c33544c46da0e0cf42d3711129441c64c5ba6250c44d3d22e5aca09352527185551316a16a8e9712ca5f4508a5282534978d520e5c8d1)
(k 8 36 0x42c4952b6a498aaa51cc89432e25b4ca9652fa564528b91d2534a981823a4c329e2e6b692b17258d252924c40cf3a46599f0cf5fc4d93b29e57c5c8af1ae2fcc2a528986ab5e584a195b0cf5345ea6e2628f93d12541c226aa89896a71811a0575dcb52da2f460a7633c599352c650c50d255544ece320e3a48595914a88894a8212b4dcb694d286234a997d23e44469d3b11157c528d118a4f4a08b92629784d5250cf1d25045291f26244c9da6e5086a94124a4bcad94325642c74a2e21a09493525e534c342c5e92b2269b93127a21a6a8b714e0859869b9d25045285a92f444718b918a45cab1312166484ec679352623547194d0bf45d5f2b64ac978ab192071abe27c3197d2269d88f2d65248691124a4ad072168e8db)))))
(br 109
(k 5 16 0x45c45d431354ecbe8ad18a5ccaf8b0a824dc889312aa49483953)
(br 113
(k 7 34 0x98959494b48b514a3544491348c4697929e41c6585a9822acb68898c1554264c51315c42c54910728431448d5f2e265cb396319654ca791716e8e94d2c229a494988b12869b891a7a2629488b92332445d411114d427a9195523a828dd)
(br 101
(br 130
(k 7 20 0x10d23ab591f11d5246a95f1494bc19e5096b0a13549b8a31262044acc142c474aa88591d5248689323283860cd1a76464c308ca568b8838c91564bc6aaa60ba3546b89a9423049ea865c44ac8e90d2823449aab22aa5248c8cf316354b891d4a45854d08391716159c279431169d95325253c5a57126a46511)
(k 8 30 0x958958b8a6e3049da1a41cb693d13721645d2511747c30d1314a24a949551a258443531060a6e4a4a09d21d29a84ec5b9472b6704a08cf24aaa98913b0c3254608ad21a5acb994f28e33cbf12635c4a50b1322940de8f99224a8b89da3a4d4988e9171186898648ad1aa4749896d11a4d48b9412ad1110b17d2a64944751144ccb9731610b9a1692a9e21654cc2ab64c447485a6e0b72052b1375042d6c5992040869262295350d66345ca2e1814d50b19229c68925222a18c59312824749488ea568f843a1a12a2264ac2f8a71a24e8ad18a45c5084096e5045c96311d56c45c8598628e598569822164458521a2569893714f19e4ac8d0c322e5f91f19229894a7a41d19))
(br 97
(br 116
(k 5 20 0xa19024dc689532622e44c8b12e2354ac94d23a52494894a825549793d)
(br 133
(k 6 23 0x24a2945596d25e5244649a9052cc35cb11494344a8494d74a44954d119584b8833cd729e435110c121a4949b91326c64897aaa314434b7137504518d5)
(k 8 34 0x2223446a94d20a3128f8b91ae5249e9730918b92caad94d0ae262688d505658c608a313235c4d959292a196708ca0aaf88fa9e22e9494714304192a24692a225bc6794722e106a09591254a49a95f27a9d882b3628645c9897335e324c19412da59c9a9291662dca695f2c229c9e8b920a4eca494f1aabd85b92531423288a3a031a62a18a69432328fa1a2224345b94d22e314ac9412623469194f1252cc9aa5e2463242e5191aa59c6293528e4756b1172ac2b223260a0a2fca096129a3546293124a9b8a1888a6a51c988a327a524a987523e28e23e9192949447cb39254ec246389162228e89295624a47cb91112645fca396f25253cb391f26a29cc591d2da30455a2e3142321625ca4a29c628929a259448cab2e24c45f93522e22d5f1554349b84d49891f2768889b21a1ec6093758513)))
(br 107
(k 8 34 0x3fa4a2cd5f48c5f96127a4a44594126a2228c96d26e06b0ee5ec9e91d5ac59d3b2a619e5e91f16b2f62f65184f2a62743988307b47c9aa4623c1ac9913556c48d0716629433d2b0b322c464929563749b88cac28989290723e0fa5e8bf0cf50c52859a8223c9b93624a97827638946444538af17e504b08991662f45f49d98219e5096706887d27a28483a463d88b11e828aa8dd26e2ac9790516626c8ca1a2266282d51107512a4bcd08c2a462743e8464bd0fa57860a92222c485993e9296529a1bc2b48b2b25c4509611194d44182d543246678585194dc0bd48d2529a2a667a3a0cf2c6585252da44ca493219e5550d0ab232628dd119222a082221e440a3214c338a516227c4e8ab132504bd29a5244187114253c8692f1ba4988ca0a10217b2ce5552509e56cc7a225bca994f11e22c3789f2c24bc4c93b2565243894112a20cb88a118a5643990d41d0b)
(br 130
(k 6 28 0x23241c4487d2aa1c44a9491424745889948c6a92f11933cb8911252504b088b21a0fa344588c913e264175610c65345585f93621c9a92922254cb315e29c6e90b)
(br 116
(k 6 23 0x9b5bcd798f2a65fcaf9374641f48889b15e54ca399e4f49892f23e41c68826e8599b2e2564b299e2648e8b126a3442f91f2a622d130bd2d4538889563545c8dd)
(k 8 34 0xd10aa8cf22e888afa523448f88f0cf46422258ccf2e23448693123e4eca329a2228397e2849b8871322944f92f2822dc2fc344cf02f4a30b544c8e9630688b32dd1f0fe1bc5684f0ee4d89f13211a52a2205f9365b8be11d26c8b01cd1144c931252849a858a2e2222861465e97e1bc2f4b70ae2544e8a113222c4f82f51d2cc9782dc9588b1326889b2947d0888b713e1ec9790726a6890e9185998a3744945e96d2be26cb896125e2845a95511634458937226434b911129c08d13a53cb8a263041ec9d8b133c8f9074445c8c526e17a8e8870cf4342c51729a23c4c8dd14a5044f92f16e578928dd19e5586e9113242e4d505ba46123314aaa4a2acb89610629412c2b794f33e5552b25e2869a88ca2257c4650d16218a648a526e3742b5131aa4a50b)))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (redAt (p := 48) (hq (49, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 69) (hq (70, 1) (by decide)))) (blueAt (p := 87) (hq (88, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 96) (hq (97, 1) (by decide)))) (blueAt (p := 90) (hq (91, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 165) (hq (166, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 48) (hq (49, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 75) (hq (76, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4.result
