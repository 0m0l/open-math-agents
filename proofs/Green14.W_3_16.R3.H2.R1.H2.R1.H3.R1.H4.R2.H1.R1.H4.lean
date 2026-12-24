import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H1.R1.H4`: the innermost unequal reflection pair
is p in [33, 41]. The pairs inside p are folded and all cells outside are free.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H4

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
(k 7 23 0x1823244885786b132688b91522ac6186497a1522bc5c8bd26c354bf0a133c1cc618c11aa314568af32c182508c31a223c304d50731a24d8618fe142538609c219630c9d0af2a4638bf13e1c2568b120c30c2c4d11962b4678c11322ac850ab162384578c919e2a4668c71862e4890a10cf2ac6489911e254708ad16a21c528b913e29c5e9b21021b24e88f17231c678b10b12ac5d8d515a304a308919e1526189f1322f45c8c919a2b4b3)
(br 111
(k 8 27 0x2e4658d90c33546d8e91361d4354930e9116284ab0d5172578bb06710e1566a9221720a2509920a25486397a0951445e95a18e5b84c8d517222c288bf0bd1725783c9521863e8931062dc569c63142dc508c30852fc2f4731a61862dccd0c31b6548618bf24c364831ae2ec30cc90b11aa628e91b432c498b91622b46d8509763346b8c51d2528668db15a1cc638c515e35c314bb19615a4686a946196318519723a4b30a10cb1426c83396234c598699022a46a86991a126284cd0d2324324d70b31a6628558d336c3646295e19636c9d0a31c65c8e92242542f49113a3646a84d95212430c710fe22c354b119614c5d8c51722fc2e4a510a0c3324558bb18a35c450d336c244548b71b62e4378e314635ccd0b923432435c8914a2ec5b8db1c632c519260cd2e46c98e3a47b)
(br 108
(k 8 24 0x15a2cc27cb91ce19e2e4739221a64786e9521aa2b45c92a1ce374b10b316239c6f0c7294688698dd1ce5d85d8d316e344518c71ba4d8738ee19e2cc5b8c714e21c5489d14a2e4bd1961d23042f4d30b732c3b85d1462541cccf1622ec739560a11562ec409a63744d84d9961765285d0ee2c45e8d517239c5496a0b31424384e94e254448930d326c2cc5d0ee2d42dc6095620458860976648518ad16e29c3f8e70e60e65583e93a19e2dc8708b1a42746d112204284d50e72d4698cb0d516a2a49b0ab132284b109d11222c439725f86486492a1d4568a510e2e433ca117a2d4538b138434419c6f0f231c73899093284388b511e27c588a7176384cd)
(br 105
(k 8 25 0xd712a2d45d82792622c4f95a3143585110e1022b46287f1c63744d94619a2b4a70852fc1225697a15a638ab0931c614c2e89517a324509621b421c5585d9ce27c6e84f97a3346385a9462c42848d0ab14229c568b1214c10b31ce21c5589f0a1304538e31460b30ac850fe15a4987197e1ce2845a87f1b62ec558930e2478790bd31c304568bd1421c4dd2641ce1343287d10e1fc4185f18e2cc3d89b1225188518a374af0ab1821fc1b4e718e2d43384f97a16a4785e8b124c2c45a9362bc5f86294216a2ac7932c124448448c716227c518712d4224ad10a21c31ccf1221ec5585798a11e668509822ece9)
(br 85
(k 6 25 0x16a214318a30b6244438a118a142234dd1b632c588d114e33c0fe418bb29432c5186b1ba3145d87116221ce706116a2144c9aa608c31ae2044a89b)
(br 102
(k 8 27 0x1865085995e234708d10af36c2dc730e21dc4c83987b3a40e65b92609d1142f8931c2518314e914639c388b1204182508951a2314288b32ec29c5b8e712636c408d50931e4398c31b42845785b91a1e44f94a0ce28c5b8a526c24c6488d0932ec618d50a72843a4b318a2e44f0d50b30ae3144f8793a4384a30b9264688b11923f8738af0b61945e89b1c2638338b31861e45b8db0ee16639cc10b331430465079324304e108f10231c529760f23044c8c714624c5f1bc2847487913a1a43b8d117213a498749761265b8c52fc2646a8e91c22ec6d96a0f66b8e3)
(k 8 23 0x21c38cb50e32e46b8951860ce3744e8af04a35ca90a32c42c4d50a91723746a8b11365f87388717211c318659322b46b9a216a1666b8c30e62bc538a91462b4678b73a42d46e8c31522c47487497217e658de1ae3a4688dd2ec7098e1e4478c51423241726d8e90aa1ec4f8cf17628c538c70e214a28c5785393e31c31c8739c5e8678cb1d236c5396a1ce32cb10a12cc39cb70a715e2cc5d9920e716e5188d17a2d42c8b115a0de748c91a26e83889f14a33c314cb0f616a518b116e3241ccbd166708598911b6324678b1354c1)))))))
(br 116
(br 114
(k 8 32 0x2fc608a50e2344628c313e1ec4385d1321425689d17617e4d84c96219e2ec8b0bf2e42b4a91661645585f86e95633c4d8eb0dd2cc408759a218e3aca70ab18e3ac870c719a4586e8d12ec3ac598570fa2fc5d89911231cc304f986314e32145a88f0cd192354558e31362ec618a908d2b426cc511e10630c4c90216622c7589b29c5a95e142264538ab17e5b85385299a2d433c8f0f21925584d8b71d61c4678991662fc9d0811862fc558cf244638648a52eccb0b319a2ac5b8bb10e33c6e8a51622fc3acd515a344518b91824b8758bf1963745b89d09b1122bc318771624b88f18216e2bccd0af1766485f8bb354314b92f42ac2ccc31ba16e5a87b11221c418ad0bd304588b9142354d9)
(br 108
(k 8 28 0x9f1661dc2cc7910a204488c707d166284d50b51aa2e8730f628c2dc758a11622cc8b15639c30c558d316a344328e73141b65a93618a354528e72643142e97216635c7386996a0da528629562c45c8551461e84588f2a414a6b8e718a1945d9820d72dc6587598a354698d11ce4e85d8b3142214608ab1222245888f18e39c538d12b417c758c515a1246d8750d72dc1745594a1b65c8479761b66a97a0811322f45296e2ec508b31aa39c284c71522d4cd0a5079314d18470aa2d41e86593a1024d8a91461d44b8b9126284438c119a2b4dd)
(br 105
(k 7 22 0xeb3441121822f94e3446196a25c4c8609561263287397236c234810b50e711a608810c13444787b17226c6d8ea1ce3f84286195e1f4b109b17e39ccf17613e142588a709b116548538d218e4c8e1156162688bb2b42ec688b53342146187b1721fc4d8af1621ac6d8bf3142d4588bb1b61ec5486d93210e2a4c51c2334d5)
(br 102
(k 8 21 0x1365e8ab08f32c5f8a30f62a471827cc1344304b90bb1121e4689021960d6688e319c24c689663742cc6587395e2fc528a31723acc50990d512e548ad1422e4218750da38c4f8690ce2cccf07919e2a46885d1760ee6296e13e2fc3c8c515e15e5d8e71aa324718fe0ce11a5787118a2ec5a87d15a244358971c26385d8b705f085264bd0bf31c194638d63042bc658c131432cdd09918a528628af1fc2345296614232cd10b739c294d50af14231c6a8e71ba548568d13849d)
(br 99
(k 7 21 0x39c36c7395a35c22c4c93a1b638c358eb1ae548719461ce1623f8a914c102468c11625987387f15228c9709915a6484588d08d1bc5f09d2dc11a28ce730c2344c99615a538304d716239c6d8871921264c87393a0fe274cb09e1863245888713e15c538931ce36c4e95e13a5b8a92d42d4234b309f32c578b917e28c6d8eb3142745a8c91ce0942787d2ec24c5988d18629cd08510a11ac6d87b17625c2f84897e6a8e1)
(k 8 24 0xcb0cb2c4dd1562b45f8d51b632427c6a8bf1dc374598ad1b65d85386d9162944b8a116a2fc6497a0811ba578bd1162e45a98a0852e425cb70b9234588871866785085e99e2344289f14e22c628ad1922d4d13ac2f45f87f08a3746d8671462ec5b8c30bb35433c930db1ba5a8c51c635c308e71c22bca90bd13e1423245e9ce15e6d8bf18a0ea3ac618e3166314328bb344314770b90e72b45f87d18a2942e4b50f216a618c938414e6884f8fe2246d8b30b315427c9d0db2342f4771722fc589ae0e22a45e8d71c6116588630d72bc294c3192678428d71662e4708b50b330c648498d723429cbf07515e629ba60899))))))
(br 114
(br 112
(k 7 18 0x6f9721b22ccbd1ae3542e46b8d516a4186f9821be39c7b0db0db29cc509b09b3546d8ab1162644196e13218ccd0df32417c4b88b0a31ec398e711a314314c9112116284ab0c51563b8548c50ba2e4b11665f8408c11561464e88d13e224598bd15e2d4c309b1ce18a2e4af14627c35c810ee2d42b4bd0bd18c2b49d0d7294558579661025f8599925d8eb)
(br 108
(k 7 20 0x3546d84e8b52dc588dd1421962846e94616e32c3b8c51b65386d8c52ac38cb306594e64821cb51ba3545699e15217a284678cb1c620c6096e374354a311e1aa3f8459560712dc508cf192378488dd29c28c5598a2ccbf09b1460b93145f0cb2ac17c7b0de1f4274cf166304324950d727c6d86096a18232ca517a618e7)
(br 97
(k 7 24 0x3297a0bd38ca91921c64186f0e313a4381595e18a538cf0bd2d42445a94a1325d8598a913a1d45289b2e42f45f0cb3446389f0e71be3146d8a71961ce6385f99e1ce559461c6244348b310a3243a8cf13e1f4cd0e3152344668c71ce2d4b708d13a27c248cf1ae1e43e82ecc9264398bd12236c548b518e2e46691217a35c3e87f09a20c2e85f12a3342948d1762dc518b5156324254659ce0fe5c8cf1be608eb)
(br 89
(k 7 22 0x679ba2fc4e86f9ae146348950bd25c184870df23c5587f18e29c2b4cd1921922f46d99617a3246d8b117237c549821ae32c678db1be26c5884d8df2e4538a91824c8264a315a3049f0e70a318e358529962744d8ad1ba3345d8d7182688eb)
(br 81
(k 7 20 0x1ce32c6886397211e4f87b0b13042a45f12a1722c4a10d114a4b85896e1a22c46d8cb26c2dc5094e14a2bce30c714a2a44e8b92fc2c4214bf19e27cdd0af1962944a8bb1ba2a429cbf1561a4438e318a1a2314b90af06f284df3246a8eb)
(br 100
(k 6 25 0xc50cf1ce5a8bf15e2f4cb1761967185398220c408318dd37c2fcd50539c64387185f9563747b0c51ce4c8b10af2e44f8588451c438ca90af344638eb)
(br 65
(k 7 16 0x19e1aa1725b89b344608739be0d12dcdd18e11e39cdb0db1be3042b8871422ac6e9ae0cf1ae5a87394a3546885b8cf2842b46b8fe1a26f85698e1a2578bf32c35c3449b2a41fc5786f8d72e4638b71822fc5a8b11ba718eb)
(br 57
(k 6 14 0x5c8e718a374264d71562fc374a10b1344538508628a137c2f87b0f22e45493615a132668c517a2846885699e1ae5d8af17e6586b8df16e17e6e85e95225c658c118a718eb)
(k 8 28 0xaf0cf06892e2f46a8cd18a31c6e8b52643448709a2183346d88635c6e8f618e4486a8d719629c5a9820cb17a39c344d7122354448b514e2183128436cab0db1a20864d9620df19621c478d71623545e89f1ce2d45d8862ac771d61424e86d08a1aa26c6d8bd16235c759721563acbf0bb0ad2f44289f18231c628cb0bb13e374a11d62fc2845c85c96e36c2fcdd0773143746293e35c758d611a1be4389f1ba2fc7591615a1ae508bf16e2a46e8eb1ec2dc5f8af2c42fc26cc514a2bc5b8a916a1be458b11d6559c61c61426a8659b633c2d4d707937c5f8670c11c41e4bd11e16e6282d462996304679121b6304e70d534435c6d9620db32c8b0e31ce0f26d8d71a22946a8738d51823347b2643546093e1622ec4d0e317a284738d11ae2fca90d518e3046b8d11ce2746d9723ac63)))))))))
(br 112
(br 108
(k 7 25 0xcb0c32cc648b91262c42b8bd0bd21c3545f0511dc458a514e17232c5987713224c508c91362c4df0ad1be6084b8c928c2b4b50e313a30c698991522045085699e32c528b514e36c5193e1161342b4cb16a30c648fe0ea5d85687593a0dc3688b1421f45a84d19210c2a8791826283d85e8eb1c6558db13a314618931aa1d4408cf1766684f8cb17625c458a710e26c6f8931426b8e7)
(br 102
(k 8 29 0x1261962a4a70ab27433c970a91421785f902152518c311a19e5683b85492a4d8508da1ba1963390a15624c284cf08913a4284e9aa2044b0a33462c84a8a929425cb50cf1863a85695e19e3742acbf2ec2a45b8c315e24c4e8fe136588578a51ba37cd105b9962fc5a8bb1a21946184095e6285b8ad152196578c50be15e5285289d1a6518c336c30c6d8af0ee2c4758bf16a204568bb18247824c670f23042283b93a2943a85a92e1125b8b11b62ec578d11365e8e3)
(br 96
(k 7 23 0xcb1ae1625f88308a324578790e71ba1563b89f2ec2ec7d0a92942c47b0951c42ecb918617630c3d8b90f223c4f84f9aa2fcb309f2d439c5f8bb1725b83d8cb16a2e4518b30e72fc758b73142fc1fc9310a34c578bb14a16e418a90c62b43148d0c513c5985b986354e30e712e2ec6e8930af1aa25cb313a12e6597a1962dc5c8730f612a388398de132528718991522184a9861163185f9260f6648d31aa678df)
(br 98
(k 5 25 0xa128c598cf0d239c5e84d102194588af16a16e4589d1ae2ec2bc5195a3244f8bf1a236c65899)
(br 93
(k 7 22 0x4c9a61e41c8c30fa2fc518579be14a6586f8d113a498329921265b86793e38c34cb50b70df3446589715e38c6197a19e32c618bf1a2274718d716a3b86b8cf0fe2a4388af14a1bee48770be19c4b8bd1961e4518c31c62748505997e738dd)
(k 8 25 0x5e8bf16e2842acad0a12e44d85e8cb12e418990bf1b65986d8d128c344b103994e21c4685112e2844989b1062044e8b31b63442e4cf1ae459be13a33c6d89f1061e42c87d12a2ccc90a116e3742cccb0dd24c12e4f89510a3745b97a166648214a112625ccf0bd30c2f45687d1621844287f354d30508dd2cc5c8c905c92a3244b8d31c65e86494a196374850bd1a6324bf0bf1722c4cf0a330ceb0a11921a64988b06918422cb90a12fc588db0d31ba0f26f883146354850d31be3549d0a1126688498d327c3aca50a717e24c4e8b114a3744f8e31b65e84e86f99e374688ee1c62fc648fe1be738731ae54833c538d12b436c3b8a71962f4df14a19e6b87f1621a25184b9ba19e5c8658cf3ac37c698678d3344870eb1be2e4548d11ae2f47187f1e46185c9ce578698b71aa29c5788734e3244e8ab0be374308971722942f44e88b17e758758499aa2944c9be1be2a47f1ce36cb5))))))
(br 110
(br 117
(k 7 19 0x6d8cb1a31be5889b0c73541aa3e8db1ec26c5f8db2941ac7712e1622fc638d921c16a3a88707530c1b8d11a64f83b85699646827c6b2dc14a288d92a43546889f14a2c4668a31b2508608b712a1b25388d2ac204618951a62a46c98a162182334a71422a46889713634c6388718a2fc5296609a2a43c8b314e3444885496a16a438af1161c45c8d918a294bd)
(br 108
(k 7 23 0x29c528b115226c5586f8a10ea3147185695621c5f88519c38c2a9460cb37c5f9160ee33c6b8c710e1c65f8c515a0f43c8e20b132c4b88910e1cc628c918e3f85198634c2c4b90a32d428c558c30fe35c3c8a70be21c568c507a2e4668b51a64e87193e2f4608e7)
(br 102
(k 5 17 0x1ac30ca71ae2c43b83f9a23146788115236c698679660df2cca50a327c5f8e3)
(br 82
(k 5 24 0x6f86f9c61fc2f86b07225c338a917235437cc916e35c5f8ad126134628c31b627c688bd)
(br 96
(k 5 15 0x1622ac688ad1722a464865946738738bd1a22cc990bd18e29c188751b630cb51a6234628df)
(k 8 28 0x2fc39ca916e2f4618cf13229c5c8c505593a13a588d70762542a86b9262442b85b0f629c378284b1196254388c709a1cc6b8c90c72b4284718c91aa1bc5488e196738ce19630c790e31862a42989309a214398830ee35c2288d0921c4648ba19238c870cb2245c8498d715a5981b46598e2c4498951c633c548a712e1746a9460e72c4658b90cb2842c44d90e35c8b37c2845c8b71a22545e86293e354314598bf0b235c68952126568c31b66985c8cf12e3244f8931b6244638718cf15636c619a61aa3086498a18a22c308a91062444f8db0ca24cb117a5783545b8ab0c225c4d8a71722b4e309a3443888713e2747386186794629c6a8539561745b88715a39cdf0451c636c368bd17e17c4b88b10627cb12d42dc658c31721c631c6b1ae21c3989d12e15a274ab1b61aa518658c72cc308738cb18e5a87198a2bc2e4638d11462cc6d9a63247f))))))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 5 18 0x12a598b514e26c648719622442f8a11a22ac618bd19e2b45c8db)
(br 96
(k 4 14 0x7186f17e314478bd19636c4f89d1562245c8df)
(br 78
(k 7 26 0x1422e44d8c305f32c418b316229432cd50d52b435cc90d796e17cb50b71866284384f9ae538ab0d708a35456853196429d615a1943c88314e1ec2789313e25c3e8c914a354629b63445e8991460588ab0e25e8db1265f87b1661d4518811421426a85c92a1222e86d91e1723b8a50a50ea1dccb0c93142f42b4c91425384485d12a29c3b9ae0962845c9a26f8598338b91e46289308e1d4508c917e29c5e8d119e35c6d8a909e264cd)
(k 8 28 0x1766a8cf1a22e4648bf18e32c6b87587d0de2ac4a8cf1023444f8c30f632c6a8a518a668471321b41863e8a114a17e6a88912a29c5c8c50c732c5e85e9066f8688bf14635c6f8cb12620c588810ee25c5489518a354e30559c61426a8bf1720b73ac619ae14a418718c20e2588668b1344344719321566587592a3247f02b4c517238c6b8cf1a2758cb214670b918633c6b875996344428471320ad18a5e8b111e36c6185c942166558d119e6f8bb13e17a15a5f8c510a35c688db38c669160f414a27c3e86699635410c2c8952b45586a9420fa32cb30b312a114408a710635c4d0bb2f42f4bf3ac638d119e1cc238990bf18a354598a117232c1425998616e6b85c8c30f65e85c9a21726785f8891961ec528cf2acdf0b71a232c498a118e1565d8db0b73241b4d507f25c1545b8df0fa284bf09717e31cc50d518a29c5f8df18e3b9c63c81f46b8cb14a2e46d8f229cb5)))))
(br 106
(br 117
(k 8 24 0x39c5e89f1245d8249860e4228510e71866686193a1ec2f46b8be166334578bb192558638ea1ae5b8548d7166478638249661664f8b715e4d83b8c310239c3d8df1a62a45b8bd18e3c81fc4994e34c3a8b71761665485e96235c6f92a12a3243789d0951242545e8be29c324a50892a4324449221ec618b73142246b8b30bd24c408cb09f30c2f4cd1621965a8832840fa4e8318c234c1f4c709b2c42a46489d3144788316a5684983f93a2a4358a111a23c1d4850ab2442ecc708d164106578c31762585d8af2b423cb508729cd1)
(br 63
(k 7 22 0x36c698249be16e3c8c90892a4114498c910e7186d8649be4686990235c2149b0df1ae1a4688c912a2945f9661be2cc5b8bf1ae508738738a118c3b8c52bc2bc738739821dc598d7192308599961824f8ad0e314239ccd0cd1a64e8438891b65a8c7)
(k 8 29 0xd31522e4278891362d46d86786b1343b8650952cc33cc5132192538a514218621c468771323143e83594a2e45a8d30bd2dc234c919e29cc138c38c428af076294678590ee12c3c8b91a22fc508c523c668d718e2c44e8548e31721dc688b10ab2d46d8a714a1861e4548810892ac588d11762d4850d311e1541c4cd0fa35c34c871ac38c6986514e21467922324214698c50c6294648e30ca0d4378b119e2a49b0d317a2d8688ab1b629c528d31762a4649261c630c6483c9a21865c8c52842ac4a88d02b284678c51721e42749304b30c35cb30b90d72ec4786b166344832bcdf13e2b43245c8bb0d32a46288913a27c5887714a13e25c418b11261bc2d86b14e2242a4ab1a2324308bf30436c34c751121e4df0bd0d336c5589519224c658a919e344910478a70c6698ab1922a4cd05c9a617c3a8cd196344850b3284e7)))
(br 104
(br 115
(k 7 23 0x2c9960cb144ab0da2141fc8f1063ac2d48b19e2cc2cc559222844384683587d2cc388871b623c658cd14e518bd0c908b3aca50eb0b331c6989517a4e85295214e2cc3e88f19a2acaf0af14233c599321962ac4783a97e214418a90ca13e528af0bf2dc1d4529ae1a65e86593209f264a318e608c5)
(k 8 23 0x1462dcd31961c65e8bf19e2ec63834c850ee1fc4589116626c3e8a118e2ec609ae16a3046b8b1156184698bb2b438c9919a2a44e8658af0ee1fc548d716e0ee5e84e875162264ab12623c4881d4ab04735c578b10e234c5c89911a20ce304918e6484e83089d2ac548af28438c38c950b131c6b877122234548db1923e8558658ce35c5d8bf0b22dc638c90b72e438c5b8ca1dc38c1cc931962ec3497a0ea2748d0b72142143f91e36c6d0c73142bc4388d17222c5488f156679be0c12845a8cf17e1dc5b8cb146334338ab13a2a4a50bd15e14e5a86d176314388850bb33c3e89f0df1b64787f0df1c64386f97e29414a38cc513e2e45a8bf28c6682b8b514e1b42f8cd1422a43f8bf18a37cc118e15e18a37cbd14a14c668ab15236c4188f2b4eb))
(br 102
(k 8 25 0xea6484a87b34c32c9d1462642a4710a72842a48112216a678c509f1965884998e172264609761a65e8298608bd29c358851963143398614e254548b717a28c678bb2ace71b62fc528698b91ae2dc6185c99e1963a826c6732433c638f61a630c648a711e358658d318c2cc7f0671dc6d8a90cf19236c658a70892e41dc4287511a29cb30499b632ca50c935c638f21722ac568911ce2dc5289711a2d43b8c9152589be0933042dca711a0b729c7908d284284b118611a30c339662b424c538b117a28c2e8bb1664d85b8c11761f45688116662835cb707932c568658b22945f85e99217a5387b0b718a398678a718a2ec950db30c35c539662a84089f0fa29c4a8cf1421722ccc51921825e85f9864e8738b71ae314528ab1922345f8610b330c6d8fe758e3)
(br 100
(k 8 35 0x670bf14e2f45285a95a608890672e42f4bb15630c4f8469a6146629c62746b89907b06b0e612c2b85d10e224298629962fc2788336c5a8a30b626c3b8c30422445d8a902bcdb2b46589218a508c70a12dc6b8698a71765e82b4a119e2ec578db0e2499be0cb304528ad16a1a44086f1323145c8d718e34c950b907b37c7185a9ae17a3285e92a13638c7d0ee28c2b45798a1be378bf0af1ae2fccb0b51ae32c6985d11a1d4518bb18a5b9d61a636c6b8a70f62e4508751862b4b30a10a30c223c5c82f09a2f44a8e31261e45a8eb0a22a46d95a1a6488c30d332c1863a8ae0d32b4388c312227c6b0d30ce5b86989f17e1945c8470e630c478cb16e294718eb1ec284488cb0ee2245f8bd14a538b113214e34c548973422f4148890a127c3ac5f18e18e2a83e8ba17a2a4698a5162568991862bc5f982314e7)
(br 98
(k 8 21 0x38c9714211a284cb0e32d43b87194a15c31c698a30ea23c3c8cf16e5c8508a52fc6b82e4e30ce5e8c313a2445784c8cb14a2dc5a86197222436c3c8d333c2ec4a8cb1ae2b4388a516e5e8618a51722a4599626f86f8b307536c36ccb0db16632c8b0c727c6785993a1822f84e96a2c4304d708b2342eca115e196618ab39c1b60f22e4c31962845d87395a2d4df1ae18c31c339c616e4f8738e32fc8114e1362c437ca519e34c6b87112a16614a719462342f8ab0a511238c5e8a9146568a70579ae28c558a71666087188d19e35c458a72dceb)
(br 96
(k 8 22 0x17e4a88b0ad2f4498b5162162638a309f1761f41c8c716a34c4c8a51866583c8539962f45f8c31b4e709f2bc2ecb919e14a18e5086517225c5889908b1327389514e12a1f4c30db2dc2646191e15e30ccf0bb0c32bc658cf16e5e8638a115a2546d84b8c333c30c8f0c3154518a72d41d4638cf10a2c45d9a6718639662ac39c22c6985d35c518e30d729414e4f8db186294718ea1c65084e8a524c39cad0e70b935c718871b65a8658e714e3e82c4cb1c62946d9062ac27c738a72f42bcb30b114a35c458ab1661526d8e31ce29c6597e758df)
(br 117
(k 8 29 0x34c4f8cf18e1ce2bcdb04f93a6b835c8b17e2447184594217e3387393a36cb50c71762946b85317e16a418911a636c408ad10c35c5c88b1b61ec3f89e17636c4089508138c5f8de19e518478499ae164a70b718e254408bf19630c288ad13e38c850cf18e32c7d0a721c2e4658e326c1a628c6f8af2e436cad0fa21c5f8c20e71965a85099e36c6b8af13e1b65385c8cb1ae468679a64485b8e71b633c5f8d72a45984a86591624c368b318e29c6d8659ae34c578318b51ae23c6d8cf23432c9b1c62145285112e21c38ca30204b314230ccb14a25c5f8db15e28c4d9be19639c5193e0fe26c698a32b4549621ae5586b83c8d733c5587d14621c5f8c31b61fc5d8b31c431c2fc31c791262a4588811421c6678b937c3e86d9362cc6984588d1360ea698698df25c5985f93a12a538b532cbd)
(br 115
(k 7 22 0x1961766f8a116e28c1525685d96e0f230c5f9be10e34c6f98e1be2ec712f431c284df29434c9f0659be5885f85b88f38c638b10d318e658658d30aa2a44791615231c7194a1a637cbd1b618e4f8699ae5a85c8cf1a61a6718c71b627c588d7196428368b91b61c44282d0ad2345f8e31621a62b86f90215e4c8ab0df294498489961f46b8ea0d338c6f85798e2c4508831ae2747f02b88134ca7)
(br 109
(k 2 2 0x5c885)
(br 62
(k 1 1 0xaf)
(br 88
(k 5 23 0xe30bd32c4e8b505a9be5f871902124244ad0b61c64b8650d22a44f8af16e31c528d70fe26c518cf)
(br 50
(k 6 15 0x8b0bf37c618830aa7187199633c3d85c9760df38cd708e1c63a86f9a61ae30c6987f17611c4883518e32c79)
(k 8 28 0x2844986b93e214618a50ab0df18e2343088f13222c4a86397e7189b16e25c6985c99e11634c548cf13621c3d95a18e34cbb10218e23c38cbf1562cc5689b1762344b85f16e33c2b8d31326589f14e09537c458ad16e1c65086f94a12a6386f95e1a64e89b10214a6589719e2e44f8a735cbd06f8c310e718ab10a2cc3f89713e29c30cc717617c5787196e1442c85715234c34ccf1bc15a35c4f98e1c66987f12213c598bf1961e46789d0ae114388b60df156718d710e1b45b8a313e34c5696a05e90e618cb15e0df38cb50a91962945388119e2bcc70b934c37c6189b17623c678570aa27c5388113a294638b51966b8508ea16a2a44d1ac37c35c5284911e1cc4e8a70df2e4598972f45f85788b14e2745187117e32cb507e1be3a87f0ae1724085b11a2ac38c6b99e18e5685b8c30e22fc638a915a2d4679a61ec5d))))))))))))))))))),
(br 115
(br 117
(k 8 22 0x18236c6787d0df3145b8bb0cb18a2ecd50c317233c6d8c11ac2dc509662b4354678db18a1465c83a93629c37c8b0df2a429cc10d32b4bd0ad152294478cb13663832cc3046996458c51aa1664286a9220be1d46388b2a43544e93e1ae37cc113211632cad0b336c26c6f84d1865d86599e2e4b10df1322444789f0fa30c6b8cb1761fc678c72fc2846a84f9821825f89b1722643a8c734417a518c115a15a588b90d232c22ca909b31c5f8b73241ae608609461cc4988f136176658539622dc648ad186668b5)
(br 90
(k 1 0 0x0)
(br 114
(k 8 25 0x384608c91361c26885c9261be5886f9421be3988d1221264f85f8af1be458608df25c344708a711a5b85189b13e2c4648df18a1e43b9321ba304498d12a437ccf15a15a3046f8b705628c4987b0fa27c5f8a5152384ab0df16e146648b115a29c5e9660b918a27c5e8873046f8dd18e33cbb0b91822a42e88b14a182648c518e2344d8cd19e6183a8bb1423145e8629321625789315214a5c8538c22dc2f4b309914a2a47b0a71664289136c314314ab1b62a4234b30a93242ac568f615a2cc9916e146334d11361be26c468d11525286297631ccb)
(br 111
(k 6 17 0x4e85e85589b14a29cbb284748e10af1762fcd50a11c233c3f8d316e2b4528e921412c708e91aa548598e11d229cb10e927c2745899609f34c748cb33432c22cc31526e8588a31761764f86597e3a4b9)
(br 105
(k 8 26 0x6495a638419821f4318608c915e2aced0ee24c2b4910ad224056608ad16e32ca705099214a4888113635c578ab1127185b8750a13349f07d19a29416c4899220c57893194284768ad21438c8d0ad0c931c2043e8a505b21ccf8850ad1b4c119614a7487495e1964885691a2ac6b9521424c8678e32ec2b4324752cc3b4478ad1020fc2b49b1ae66c358991221844685b8c7224398508c127c28cb302b8fe264418a10fa2347b0609da684549561825d85699e5e8519b61121b4324e314e3a46589317633c5297211e3242e8db1461fc6b852956166358870b31ae334af02b1ec324c708f07a32c6b9266882e4db14e2b44787d0e23044988115233cd5)
(br 109
(k 5 21 0x4095a224498971a23244f8730fa29c5287915e2344c8b916224450885)
(br 66
(k 5 17 0x1ae13e5d8c51221422ec539c61767684f9a232cc11ba1244e8a31362cc678af)
(br 89
(k 5 15 0x748e10a33443a44398a1a25f83684d19e2fc548af1ba19cc90e92ecc70f22444f8a7)
(br 51
(k 7 21 0x17a1ae2f4558b13442f47114224c768c91c60da6786598a2b46199a2ec548748e31961a22bca31362dc314a515a1362dc688a93246e86e8ed1f42c4bb0b11525584497a384c70c91ba354678d71c230c4786b1722645b8ad17a1c4348910e65f8c1)
(br 99
(k 7 28 0x5b8e30622bc6186091e1245885695624c5f85598a0e24d8cf0c134424c458b718a2aca50af33411e30cc91b42b41f4c10c630c498cf162162688c517e3085893a1626585b8cb23423c448e315a3246584e96e2fce91c2087304204e90c62b4468ed17a10e718dd19210e518c31c254815cc31521f4304a50da1fc5b89b0bd274558cd03b152688c51c2508748e317a2845f8a90d232c708c50fa3984484e9963a4278531da2ac398dd0f62fcbb)
(br 96
(k 8 25 0xb914627c2dca70c617a388658a3192768768cd1f42e4990b724c32c32c6d1d235c459521726185e8ad10e2844184f09a2e45b8c338c30c5e9c21c21466889f1ae5f82a4ab1c26a84887d1aa13e668e31ae294b10688e300e6c46a87d14ed28550da17c1f4448c2146508ab1322fc438931621b84883c95614e3b4c91ae2e4244b71d230c5f89f1cc2c4438cd1d238c708791222fc5c98a19a24435ca114638c5c8a51322c43349f1861f4334ed1ba5d84f8519ae20c5285d0e62444389316210e5685397e1526187d1d238c628399aa1c6314e11923f8658cd17a3146a8e11d22b420cd70bd1764c86697215a30c6b90e1aa30ca10731966487696e14235c6593e1c2314619c634497)
(k 7 24 0x1d233c388bb1362ac5881fc5d93a314cb09f0de1dc438b7112274579a21d25084f9ba38ccd0d119e38c528bd1421843c8bb13a5188b0cb1d233c718c913e2dcd59a50b62ec5189d15e3685b8bd102618162658d51723c8c91ba21c448731c6094368b71162944e8af0cd28c4889e19a38c5884b0d6294468cb16e2f47689d2b45f8a9))))))))))))
(br 117
(br 109
(k 7 27 0x5c8b119220c338579a61ba4f8790b926c2f4748dd31c2b49105798e3a46e8d919a1d24f9021bc294a905f2ec0ea5e89b28c26c5e8d313e3248709f15e428578b117a5084d8992ac294c30dd19a598568a117219a5996e1be10a5b88b0b73643449117617c618d318e2c41dcaf2fc2546e87491627c328c3136214518b71a631c4e8b11be538ed05790a3b4458810892846689b126324d7)
(br 90
(k 1 0 0x0)
(br 102
(k 8 32 0x438d514e1c219e5e9821c23a86c95a0a72f4a30d51ac2ec990c117a2ec568ee172328748cf1c22b46a8891863f82e4c115a17459936146174568890d630c3d8d92fc3045e8e111a17a3f87d1362e45886518a182678b6324364d70dd0bb3645e8530e23846090218219c6e8c917e52824c9d16629c6185598a1822d87b0da166438648e22e44a85d9c233c2cca50de1266e8990d6234b70b30673647484e902184d58bb0fa2b45e8931061bc2e8751361665185b0dd1c41bcb90a72c44c8550da14e608599ae6586e8e117a0c6254178e127427ccf1060fc328679361743a8870aa2245282cc538871565b9261966a84f8872c42fc294b307d29cc30b919e6b83b8d91ae1545c8710ca33cc50ab344790cb156264618cf0d935c388c51a2384a105d996284588508731221ac5d88314e6c8498d9142354518bb09620c810c5166368608e21b21dc408fe16e5c8499921024c8e123c718ed)
(br 99
(k 7 21 0xad08315a172588e12842e4a90b7116368708a61c23d8c91ba1723246e8e114e2ec678ed2f42ec5b98a17a2dc6109b1be6b8438c915a254688ed11e12a678e11c42f45b8c91da35c58926172374708c51162c4648d70963b443861166348508b118a2642b8d114e1fc368a917a2ec768ab1c26a8568b11da2cc6e8b70d635424ca911e1c4254bb1c2658468af12a2b418c5f1922dc4787f19e19c5c8bb18a2fce9)
(br 107
(k 7 34 0x3a44c8d909d07b16c1789917e28c5d86d0de23c6f8a52dc4d8a10770a328438c1ec8f1be044a519e2c4c50b114211e648df2142443a9a70661a41a8b11462842e8651c619e4a88514a18c3f86f09a2ec258831121f44c8a72e43a4254a316e6984f89d2ac294588a70ae37c4187518a608748c114622c678c916e23c698670a626ccb0b717638c5595a13a13a598b118a2244c8429826a8ed)
(br 91
(k 7 21 0x5c90a13a658a10a51c633cd90e124c518bb09d3243649f1021222fc2ece12b42fc6f9660e933c8d0690e21ec438a311234c5f8a51722a4dd0e795a21c5586b1ba3843785d94e324274b335419c358b30e334c6488b1463746588f26426c28ce10da2944888f18635424cd90d528422c7b1561c23644b0d51463a4a70e91925988d0bb38c6798a1421d4648d513e608ed)
(br 83
(k 7 22 0xdf0b3314558811122744a89b0b21ba5f8629b20dd2c4a90f616632c628ab15e18a748651be3544e9161165284a8cf38c3746a8c11be1be5c8e91a64f84288b1b224c749061ba354719760ab17c3e8dd1061943d874916116548d90bb3841e4bf2f41963145f19e488ed)
(br 67
(k 7 20 0x374bd0ad3444c8c91d23842ccd50e12c424cc314a18662817cd51ba5d8558d513e698688c51863a4a10bd38c384344a10c91a24586898615a718d92bc3a4294c10e2344268a3186364498e133c324688e318a35424cc309518a5d86493e33c254e10931564d8dd1d26f8ed)
(br 59
(k 7 18 0xc32944c86e93e384284569aa13e6484f8dd2f43749507518a3544a89d2ec32ce30e11aa2b44f8e914a0ea6486992a17a5c8629ba0fe2248b07532c718d92bc3a45d8e111e27c2e4cb09538c23c9908326c698d933c17a748ad1921a24f8d30753746187194a5f8ed)
(br 51
(k 8 27 0x25432cdf1b2204558e91ba11e6186f9c615e7087092619e6985e84992a38cd11123243a4569a90c61ec488890cb284588d30ae6a8578ab1464c85884693a36483075132344228e11921ec418e318634c1cc5f13e5f83a8d117a1be34c9f0f21944187b26c354578d91262ac448d11922fc1c8bb11e3742883f186378678ad0e92f46a8c90bd15e6886f1c632c850951b2344a50bf1aa2946f96614a2ec578d307615e518890de164318e11b22cc678e3314608ed)
(k 8 27 0xd91562e4408d115e1b46586886097a17a658e1192364748659ba4a8718689062d838c571ec27c578d615632c8f09a12a37c268d924c32c2b8af22c3746f8af1b22fc648fe1c23245589907268c268b111238c4686b34c2544f82f97e2c42683f07f2bc3588f0b11d2d28d31766782b8af0952fc688891c623c6f9663b433c5f8bb15e37c2fcc91b23b4a5024ccf2945f8cb26c15c2385297e2c4718651da2ec2c8e11966185e8bf0a52b42b424cbd19e2b8749be1824785298615a588a11962e47086f96614a6e8bb1da5182bc409be2ec598c30c223c488459d236428cd10bd34c558e30e9234608528419621547184b17a678679c23b4c50559d2254138b113e13e6587b0ab13e1a2749161963a4478b118a508548d915e568559221a232c6e8c511a2443d9763b4d5)))))))))))
(br 113
(br 90
(k 1 0 0x0)
(br 111
(k 7 20 0x528bf1b235c6a86a9761b23286c9321b23e8558f22843642acdd1ca6585f93a0cb1da548b11ba1624a8bf30c20ccf0bf31c2fc106379ae174518af16e2a4468cf1da32cbd06b1da354618bd0e52842549d0aa2a4638638d527c2c4dd0711aa418658a12945b8428a70ca2f42a8a519627c509565c8568cf1322f4558d50d32dc3b855946136508698ea1623c84d8fe19427cd718e688e9)
(br 108
(k 7 17 0x192628e52945d8b31c216e5e8638b713e5684a91e2c42b4dd0c734434c728c51622eca10ad17a374628a11ca1ba538db1622ec709560992dc658569ba15a6485990e15a5d8c114e0be374ab07d2c46d97e0fe3145f8b10f627c4b8870ea1f45089511222cd7)
(br 105
(k 7 20 0x1621820fa658b1314324d505f29c354890cb1aa4c87b05d2dc1aa4287b136438768cf2847084f98e18215e6a87b1621da5091a34410e5788f0dd214688a113e2fc7692a1ba0a4388890dd344628a709528432c4b1722ac5886e8c118a29c5c89b17c708c92940b9344b718a6b8e5)
(k 8 28 0xd72e4d51ba28c36cb714e2c45286b90616e35c970b72fc2bc5b8db1462b4cb099172374c50cb10a17e578bd1ae6184b85c98a21c284a712225427cc3324e519e1b632c2145e986186478d118a11e36c538e933c32c619621da29cb30971aa36c5889914a518658a51661a46889918a2f8324ed2b42ec5c8c32dc116658a71665f84789719e2fce130427c528ad14e2f45988b0e917a5785311e28c5f8629ae17a2bc6b8a20e5182508af0be29c3d8b926c2f4bb05295e6884696e0611160fcbd14a2ec5f9921ca6d8578479926786498617e768628a125c7098e0b72f4578ed0fa094278b91b63445f8911c22946188b0e62646a8dd10a2c49d0a715e2fc5d8e116235c2fcc507d30c28cad0c3196354388b90da3842a8911fc354628c322c6e85c8cb25c598bd0be3b44c8d113a33cab)))))
(br 111
(br 116
(k 1 0 0x0)
(br 109
(k 8 28 0x17e10e6c8ed14e384698cd0ee3542dcc70b118a398810b11b24a86c8b11ca264510d91f42dccf13e0ae33c4e8891022dc638cd1da394ad0bf1c23946a8ed16234c409560a5214b30852ec618a30bf1c2116648c30c319e5685f9da0924f85489d18e2246708b2ec7285f8e12ac30c8d0d534c3847688d18a1546999a498648cf1361565f8e5186254768d92bc13e3289b0e61644085710613a5884b91a1e42885515631c3b8cf1ca658588ed1ca21c274c512a18a5b8a915a1166189f0c3364314d505392e35466893176294699925085d86593a2245b8bf152354d1)
(br 105
(k 7 23 0x3b45e85e9261da5285d8c615a598cb0bd1922b42e8530aa28c438c517239459942172538b70891da558508c915a28c558509324f84a88d0bd2646b04b9da2645f8771123544a8b31ca234b10bd33c2247285f92a33c3f8b315a0d25b8b13841264085596221c4f8831ca29c354b30933146e8588e52e4678cb2142e4508b715611a4f86596220c5f8ad192314d1)
(br 101
(k 8 25 0x6686198a3945c8ed17e2bc3e8bb14a0f2678770a920c2e4558cf364254630a914a3346292618a13a618a715e18c6789526c334618b918e2845d93e19a31c4984b0b22ec3885b0ca3943b8bd3445a85c8cd09f3b46c8e516a3448d09316a294dd0598ce1b42b8b914a2ec5786394231422c5085f11e3782accd18c7686e8d1234364a907d1b25f8c316a5882489711608a3a85f18613a1d4a10c515c1dc7314e2ec5f84e88f2c43747909f0ca2c4b90a535c5e8b53242ac29cbf19214e5188309e2bc5d8d714a0fa3b8570a32cce1)
(br 93
(k 7 23 0x1c4d11921565e8c516a17e5684d9022942bc568e12c40af2ac468b53449507129c6182fc6499b08233c4490a1dc408a518a27c338b518631cb907716e2f4a30c93b4598558768e535c628458c531c518768fa2cc5c8b528419e4c8ab14a35c4a8ad1aa29c5184f18e2d4768b317a418dd)
(br 97
(k 7 26 0xbd0b7274728d50b93b46285c86a8b9204c902898a3649b19a31c3246c9ba0a24f8164bf2cc204ad0b92343643387690a314518b518e2bcb10e51623645a8cd2541462b43c8a226cd70d51ae134478bd15e214378b70e21f4174ed18e2ac4f8ad0ed2cc2b4730ed2c44686497215a314cd0cd2545a94215a2e4cf)
(br 89
(k 5 14 0x17e2b4628549ba204768e514627c508d70892f43147686319e374518971062f45f88d112668b5)
(br 85
(k 7 32 0x1a24d8338e1162364bf09529c2f4a10bd2b42f47f0e117a388709020af3846a90a15a6786c8ea1aa384679321aa4f8589ba162728588fa1aa768a502c4af2fc1587117a1ca2982988e1e4354830b61ec338a91da3645287292e0f25386b0ed21c72ca30a127c2fcb708313e688811ba13e6797208b344398af16e274428a50963742d8a313e29cd706c9a2294678d70ea1f4588b913e3544b893146668b5)
(br 77
(k 7 22 0x15e6787096e2fc638438e12841b48114e1926a8951ae1923846a8a93642542fc254b73446c8a920c374324e12942dc509da0bf344b106785b9066886d0ca29c7693e19e728458d11621fc4c87b0ca2fc548af04633c6386d1ca1dc6b98a17e3447088f18a2c4cd0d114e3943f89714a3346b8a90c9284708d51da518b5)
(k 8 32 0x7295e2945a85f8b919220c208511da3144e8a51ba3348b0ce14c24cc70932dc2247d0d11fc2c48d0d12b42c4a1028881324508d514a334344c71061244a84711a23c2e8b11724b85b94e0b916221c468cd0ce688b727c35c5b95217a3a86a8dd17a3346b0b933c2e4204a714a24c2046b96e3443245f8d72a4344950931a25685b8ad1a21d4358b9152508379621622dc4985b9424f9b215e0b71264497e3642fcb10e21f42dc4b94e09525c6b0a71fc2fc8d0d11d435c538d520c3444991e14e3c85f8da2742145789333c284394d114e3646a8d70d72741cc7519a1024685c8fa33c5a8f60831dc4e8630f62a4a538434418c5e8e536a24c1386d0be23c17cd13245489514e1d4468469c21f4668668c90e21ac708892fc384ad0bf15e528508e11a2154970c535c27ced16a19a678649ba354a3))))))))))
(br 109
(br 118
(k 6 18 0x2f4304a108d2bc428578bd34c2e4669161a62e44a89f15e558508f21263a4408d71a227cbb0490be284b10d329c224698af2cc34c9b17e1626186095a32c334d5)
(br 104
(k 2 3 0x15e708d3)
(br 105
(k 5 24 0x2fc450b61c4438811121d45789f1862f44a8b7142374374e10dd1344d8bb166324668e5)
(br 93
(k 5 17 0x11a728a71aa3343946197a1ae298b313a15e748529061d2488b11b22fc648dd)
(br 87
(k 6 21 0x19a1842645c8e11520c65e8c310e2cc589ca1362a4568e137432c394bd19e2e4910e118632c810ce1ba3844d84f14e196468ab1422cc710a11c235c6590a2742b4e90e12fc648d9)
(k 8 28 0x384bd19618e4989110a28459870936126278810b73342f4318931322c42ac668cf2844882dc2ac931e45c89e1623b8558b921c26c5c8d61ec1e4ad08d22431cc309917224c9f0cb1aa214a707d0921642986b112384618c51cc2c4488991ba29c428e12cc214264c1294e50c518e26c538c31c21cc5b97e13219e558bd15a1dc528748551ca538618e92dc304618cd1963a44693e2fcd90c50c52dc6a8cb19e294648648e131c3946393e1ca6e85e9ae1d227c5598230c5f8cd22c1aa12a5b8a71622842cc9f19e264e50cd1ec24cdd14a1ba294ad06e16e2b4678b31ba708bf0aa2147487098e1d26492e1721d22b4e127410a2e44b8931960de5e83f9021ae558b308d3844f8ad14a7286288d3a4374cd1aa518638d91c20b13745c8e13943846e89b166408728e1264364a50e5196618c913e35ca9))))))
(br 107
(br 116
(k 7 24 0x508951061822787312e2443385889f17a6c8d50b11163e83f8c31da3244a8d512e2c45c8cb2143043691218e22c8f0d524c5f8588d92bc364689322ac1da5793a0f2274b70ed28c254568ab14624c578bf1961f44c8b7172698b5)
(k 8 27 0x1262845e9ca2745789f0c63242f4498e51c21ec579a61da4d8a70e118e3248b2b42b4bf16a3146687f10618e2e42bce50e50f634ce10e5164314bf0b11c234c618fe1da488769361da4185c8c51da538729ba2cc384a51163243b4cd19e2d4a307695a34c254e107a2d43f8c51063a8518c31b220c448b317a1fc5f8b11923346e86c85f90a2e44a8a31067088b1a62d46298215a304368dd13e0ec4384d0aa32428c568c91ba304e10d12fc6286c93a1825e8cd1562d4990c11ba34c7696e1721ca528b71da0ca5983d97a0f6568dd1a61da3946e8bd14c5185c956065294298a315a1dc698d20971e4c30e51c24985e8d916e3742d4ed26c3645d8b71721fc598bd0b5394990d932415a6396227ccb05f8c11c22b424c6f0bb2e42e47f1121c25589f0a61743e8cb3945b8dd19230c4e8cd16a2ccd5))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 23 0x1522c45786512e2645d881085354638951962d4314a50d519e2fcd91a22246189b17a3243f8dd)
(br 104
(k 5 18 0x6587f1261ac3b8853a4628b517a2b4268b11b23741761acaf1261d4588bf384638c9)
(br 100
(k 5 23 0x4b99e244318c113e2945a8951861b2438450ee2645b8508d917a70830cad214588c5196354518c7)
(br 101
(k 6 19 0xed2c45e8d911e2ac3b4af0a2264538539c22dc6e827c5f94a334e90c52a43a4768a712e2dc638c51465087687526c5a8d5)
(br 89
(k 5 14 0x1ba568d516e2844f8850ad1ba33c538a13b43746b0ed334304c50ed2ac5a899)
(k 8 27 0x750952b4c719a33c33ca516e0ea14a5b9522d4e91ba26c3646e85699e16e4a8b110e15a548e9083126214528951ba4d86e8b11d2378368b11b23f87490228c5a9c211a2946189f0bd16a4a84b96215e4385797624c2d428c578be4d8608e93342ac618af1762d4748950892a48f09b1822ec5283f0e60ae2f84906716c4285492a0be488639622d4ad3b42dc7087499e3342246188116e3b89718226c548bb17a2ac2942eccd17a14a2049716230c488a910e1d24a85890a2ac579da19e3349f16a508748749222645a8af14626c6e8c71c21d2294ed1861da3886e95219e5b8bd1b25f83a4931221743086f1322a4638410a6214558af0d61da678dd0af3545d8a11862f46c8b51366282b4e917e31c508a51822c46789b0b61aa33c5d8d93843046c93e10e6286a99a18a30424ca10d62c40989507331c2848915e112618bf136182669da2d4a7)))))))
(br 103
(br 90
(k 1 0 0x0)
(br 102
(k 6 16 0xad2845f8c51663745183f9d21c23049b0e11d21ac598ab0ae3542d86f14a2bcb70e115a354a70539c2284d90e92f43a4b9)
(br 93
(k 7 22 0x831d2184458d51a219c3d8870b130c14224ce51323642e8d5234344ab0a52cc24cb70a53245c86c87698218c5584f10e17c2148b16e32461875384192528e512a354468ab16e20c6186118e3986a8c91a218c338751622e4558e11b2578bd0e91da4e8dd)
(br 87
(k 6 26 0x508b119218c3d8dd1261cc5286b18a26c688648d109a18c518951261945b88d1663742589718a1a24d86e8c92c45586898614630c4695a728bd17229c708d9)
(k 8 25 0xb914a2fc5b8991923444289d3a4708304931c23745e8851a232c6289d1cc384ab0e91c22ac830e91c23a8649660c130c5f8a31963447087507e2cc5b89d132354418ab2b422c618e12c43845887505e184428bd13e28c6a8d11d23744189d152278284619d22743187317a32c3049315621467093186214458ab146314658dd1c219c6892e0bd1da608c90f62fc558c51963446a8e11ba274588751062cc7907692666c348b111632c418ab13223c618418a70b61cc3548b0ab1fc22c6b08512a4788d08d24c3a8970b130c354873844f8dd1a26c8284649da2fc3a88316622c4e8cb17a28c628769aa2c4688dd26c0fa648bf13620c2d88d1822c43749709b2ac4386085592a618658ab18a22c418e91623641f9421160a932cbf1ba25c2aca118e30ca50a110a3645f8c527c0d2688dd0de254748bf2dc284658b72b4e5)))))
(br 101
(br 118
(k 6 21 0x531c216e688a10c11941a45f0c11a24d87d1aa1ca628528ee0d12943e95a1b24f8b114612e2ac708c11462f4628a12e43446c8b31d2384508c52bc3547292618e2bc274569b22dc4d8e52fc618b5)
(br 88
(k 5 25 0x274e9172204478670fa2a4628d109a26c318c31221bc3c8a31922b4538cd1763543a4d9)
(br 79
(k 7 37 0x668dd18a194364570cd1b43a46e8350c26b4178650ae1dc579021d24989506e9226943a8830ca1b41b9ad0f61744a8610ae18c638af172528550af1f4538bf0dd2ec364c30cd25c508668972f41e4d109626c608ad152324518d5)
(k 8 26 0xd66a8b31921f45a8bf11e15a284478230961d4608d916a28c579561b7354648fe16e6386486a9423884a93211a628668b51925e8a53946e8b90c50cd364608bf0b32ec2fcb90d9176318d107b14e528538f219a6e86d0b30972ec6c91e176364af0ad14e508498992dce103b99a1f42bce50f63841ecab1a21b21a27294a19a6e82986e8ee17c4794e1ca5e8578b3122294538d917219a4787d0e52f4184d11c23748d0c70cd394688bd1ba5f8668ab15e15c7085590612c238651262f45284691e2a4c509711e648b53a43a41fc5f8af12e2f43d852902728e10e519a628d50d107f19a728bf17a354ab0ab15e4e8364e11d23245f0972841dc6698218a2ac5289d1aa334a30609ca334ad0d92e42b4668d10ba2e44e8a51023146a9262d41e45a9ba6183542dcbd1861866287d12a2d42583e9b22ec4c8c111e11e689ca2946e8ad1723249b))))
(br 99
(k 8 22 0x3442bcb318a2c4558649aa1a22ac810dd1923f8bd0c92fc3042eca117e4d8608dd1f40a6374509462fc3f8c12e428ca50b930ce51b225c24c618a90d617c318588dd1566c86c97a1b22f4c10cd12e3946097218224ca50d11b2579da0ed3342e4e51aa2cc3346c8951422c4af0c52ac354a715a1ca6186c8d611e14e578cd15a13cc90509ca1ec0c8831561242a8d91923f85897e1261566c97617e324c10d51824b86a9520cd2bc5c8970af2ac9d3a45a8e1)
(br 97
(k 8 29 0x4e92a24c6c86a97a6686a9827082f4cd1a25f8a511627c374628810d2184314850b61dc364911a22cc708c90dd2ec5886e92a1b25b8609462846a88715a2bc5f9d21d22f46095219a0f26a8dd1262f42a85b0fe28c588b310a19a308a5116244408ab1721dc549da2d4166468731122f45c8ed10216e17a599c229c3a4bf0d128c3d8748b31da1bc5f9921a229c364c91da5285b8e92bc304ab0ab0b72e44b8d13142ac598a71da1747489f116294448792b4294608bd18a1ac5599a2d4e5)
(br 95
(k 8 26 0x18a3442bcb313e29c518749da22c4c8bb1aa2143b4b90cd324568669ba1f45886f1521aa2344186b11e2e4668ad10e2545b8a70e9374548c913e344c10b31aa1ac4d8bb1562dc488d1132304479b20b91560e4359822bc3b8bb1163b422c248670262f44199233424c7094e14e6e820cc123429ce90c11c2324c50c127c0f24988511a3145e86e9d25b86a8c51922f41f4b311a6c8748c1192384578d92a41c46e82ac479263644b9aa3a4b1394126668749ca3045b874932324a50b919a12c588950e62ec488c515e1b44d8ab17a4e8b5)
(br 118
(k 8 24 0x24c6a84399a3a4304e11ca15a3949f0c91ca4286c9561c2468648d52a42f4dd14a3143a46c8e11a22ac3d8dd0a1244374364e9294304c50c1334bb0d91422246289509612e7489315a21c3049f1aa26c6e9061b2324668c51dc344669460933349d0d117a274708cd1b22cc4986a8ba17a2e4a31121f46e8570811c225c538dd11632455891152364e90a71a226c2a4d50da2443a82509e364670d521413a66976294af06097a394324449b2182344649421a25285e8a11b41e4930731423948512a12e394668d61c23343b8951b22d8338398f27486c8e12a43349d1ba1c2354354e518a3744a89d2ac1942d86f0da254358e91a23544f8cd1063945586694a3748b0d11ca518668ab1ba2948d0611c228c468a50da214488a91423946c95e1923346c8670c93141e47314624c3348d15a2746e9765b8b5)
(br 116
(k 7 28 0x14e2ac569ab0622243288313e608c918a0c11224999a2646c8378d92943349d07f384508d516a13e2d4728c119c284a305099a364af05b1b22f42f8a708d2ac2f4dd05999a19a4682d9ba628668ee1666882d8669a225446863146374a50e51ac334e114219a648b52dc3e87b07116e2f4668dd0b919a3d86e8cd2b4132668e11923746c95e12a2dc334971aa1cc528850ce2e46e93a2d4bb)
(k 8 27 0x19a728b50e50a1314c115216a6887095a18a14c3b8d12e4344b10728d113a2543d84b16a2f4bb28c3147f0e110a2f46b0bb36428428c609762d4498b129c3345a8d127c16e708d11b21dc388a71623345f0224b716a2544e8a10f6344e10c62a43885b15a27c38468946648384498b90ee224e513e2842dcd90ba1f43789d18a19c428d11922d4d50e11363142f8b515a2742eccd0a72f44f8d12ac176708c912a364508a913a1bc558d518a2d4b30251a2104568830f629c668c51462f45a9ba1ca334558990ba2542387f15a27c318a31621c25c85c9aa1aa6887294a2745387d1922cc6e8b50ce364af))))))))))))))),
(br 116
(br 118
(k 8 26 0x599b20d921c5398214a30c3b8a30c52ac3a88b081284304368ae2a4d308d1b6156698bd0aa29c6c95e0d31b46591e1a6678678d914632c538b51ba3846888f2ec364b717e35416a658a91c21ec5c8d915617e6a86a96618c34c558e215e4587098216a5d85c89529c6798e1761825a9921422544780f0bb29414a31c7b2cc3e8b90e128c3c8b508f1d44185d88124c2bc9f18a166488711a21664d8b702a97e1f4638b51763246d09534c1dcc10d12f4cd)
(br 114
(k 8 29 0x2fc3acb70e628c264bb0992245388f14a24431c758dd16e1d4669161ec5a8a915a2ac2e8b30d5192124628cf1d618a4d84c8fa244324758f61d65586494e2cc33cad0c92ec718a916a2fcaf0c911a21c26cab106134378dd07d2fc448911022b4758a7152428758cd1562e45f8b71ba2b45a88f18a4f8668e317e33c2dca115a21c33cd50b928c758ce8ad2ec3acb51522c4930c517e1ec458eb17617e358b514a176648b115a5e82ccbf0ea334718c7192294408b117a2a45a8c53041dc648b517a618398cd14a2ec4987596a19e4787586914a334b308f17e5e84e88914a548c732c1d632cb3146284498a90a129c3e8618eb27c3c8679361964785999a2dcd107f18629c5b88311232c468bd142354d9)
(br 108
(k 7 27 0x35cb905f314608890a1294458a30aa1724d84f87f1dc2e47d07f2c41fc950d32745484a97a1865585395a2ec294628990aa12c4e82f9962e43e88310e132558a912626c508ad37416a4f8cb1766684389d1d41726584d9061366b83f95619a498bb0cd2a4688891a614a618b10ab29c5096e10629c6b8b1166244608bb1126381e49f0aa1a43a88b19a2a4338871122b44a89d17a6a8e7)
(br 105
(k 7 28 0xbf1162dc348c31062bc4887f1322245d8cd1c227c31c4f96a18e60870899254224ad09308933c488bf13e20c7090213e658ab0750bb354638b714a334618bf2a4354638a10ee26c658b513e2b4b105d1962fc528b91aa2643a88b1866285887f13e6b8448ab14a2c46287717e2ec608eb3442e4638c513e2ecdb)
(br 102
(k 8 25 0x2e41e4cf1061ec708910da354478b51562ec71823c671c633cb315a0ee2cc558e32bc2ec678e328c38c678e70ea6084c8658ce104488c90f22ac4d86f16a19e598e11c63f83e9ba067344678b71763543885d182384719021a238ca90751c6638678770b73ac3f8dd0be2643d85f8b719e338c10c12ac548549aa09932c578cf0d26385e8cb1765285b8bb1822ac528831aa5183796613e1063286f10a688e11c64e81bcab1c613e5989516e1666e87184995e38824c5596631c548e323c126598a915a368b90af28c24c73982126096658e315a528d10933acc5)
(br 99
(k 8 25 0x23433c618eb324234d708d1fc4785316e19e3e8cb17638428c4788d2a42ccab13219e5c86b94e1d62e46d8e7146304648b31ae182538690b91ec19e308ca15e44864986384950e71c25f8508990632bc298a90d62fc558d70991a47093a1623846b93e19615e6489f1c22e41f85790e0ae3784a9ce19229c510e123c27c6487b132274708da3ac27c4698636c5496a13e2c4708db16e1c25c8a30e72ac4c8eb314176458a70da2fc3d86709916a5784e8af1bc2245f8b11cc6785a8c315e2fc678bb27c2bc5087317633c9118a384d5)
(k 8 26 0x1a230c628bd1b635c2e45e89d33c1e4458db1ae33c408e219e374990b517230c6287f29c24cb707d16e29c489961422f4bf0bd1723745689d16e5d8569920d53145b87d11a35c374b30b132c21ccf10617a5f84690a29caf3ac3ac508d518a39c658ab0eb2f4588b51c61846b89b1462bca909d0eb1ae3245686908e678810b636c5d8348e316a438b3126102274548db14e1943e9ba1b633c910b309b35cb10cf1ae5c8538b113a36c5d8bd1865285386b2ac2244e8e306f36c688d72fc374c50bf38435c428a70fa2543985b0c919e488870db1942f48917619e4082d9621ae5485497e2ac7182b9c2314af0c318a14e648d71a22f4558bb39cc1)))))))
(br 118
(br 112
(k 6 16 0x2b48517a2845488f15e2d45b8428c90c633c598bd15e2d4518b93042dcbf0418ca36c618d118a284cd07532c4a820c6789f2cc304a30ee224508a914e2ac5a8bb162334d9)
(br 110
(k 6 16 0x2b4d308b36426c891921a6508d1102164588c51aa0ea3545688d10a1566489b1a22c4c10c10bd2b46a8c31721ec258770b227c688c523c0f23a8c90a623c618bf106314528ad13e5b8d7)
(br 108
(k 8 23 0x398b90b922c6484b936254548498cf1a62c4638bb1ac1a63194a39c1647396e0d66885c8e728c2fc3289b12a37c638731162dc518d31ce438678e71524885c89119634c648bb18e1ca2eca50a513e358469621924a85d95228c688e71f4164738f614a2243d83e93e126438d11ce4184d8a31a65e8698a50c92545c8e713e5983e84599e1aa4d8d31ce294394910612cc24c5d11a344408b909b3043549508717233c738bb0c63d8608b729ca106388717e3946784b873324b705c9126f86f8e711a2d4608b11a63889f1461be4a95612a3545b8591422eccd)
(br 102
(k 7 23 0x1621626d8d10be2442dc9b12634c598e30fe3143a8b51722041ec5d8b91ae2cc548d31c62bca30b732436c2d4c316e254628c71722f4df0d11b638c6985c8e30fe2dca31862ec3d8e51c438c3b87398a26c538c91ca2cc5c8df3042ec598d30fe2c46888312a30c498bf16a204a10b913e2945b8c918e1e4388811222d429c5498638cd5)
(br 99
(k 6 17 0x4e9222c4538df1ae1be32c6992a1c635c7b0e70bd2dc558a71d419c4894a13a35cbb0c339430cd50a92fc11a658d714a2f4b90ab0a3152738bb1ae688cf)
(br 96
(k 7 25 0x1aa3446d89d19e314910c22142ace509b0e6528728af1d45486895a09719e5097214a358508a92ec2dca30a31a2354e70ab152284284b916628c5791a17625cb10a31aa33c728db2d40da678e50e62bc458e73242ac678a51622ec2b46f11e66c39c4107521c3f8588da11e288559b6146628628972cc21c4b952698df)
(br 104
(k 4 11 0x3945c8d71422ec578c91222f45f8ab)
(k 8 30 0x2e42fc6289d32c568629b61224289b09d122468468971aa5884b8611222044d99211a25c5f8d710a3247f37c0bf32c589be36c618d719e39c398c90d6448a107919e29414a4f8ab06a1a4588e719e36cbd0bd2844688118632425c214a112219e518c3116294204b12b414a6586594230c5990e0df2f4738a12542b48f0ad2fcd30b91362fc598419862dc2acb10df32432cc539439c718971b61ec368a51aa2dc1924e87914a6f84497e1a6508b90c915a354628a139437c728c91fc314731ae548394a11ae18a6f8659a62f434ca30d51be5587296e39c718db2bc26c6b8cb0ce1a64a8a510e2fc3087f0ba31434ccf0b236c4889f1521a632cad13a324538d504198635c648ad17e2944f8c51b629cdf0df2e434c588da09332c558b113672832ce51564b96a07d2c434ca115229c4088f0df30c3a88513e2bc5b86992e1b46486999e28c34c790f627433c628c9394bb))))))))
(br 114
(br 112
(k 7 20 0xbd0d73546086b8ee1ae5185991a27c1466f9a21ae3548305788b35c6d8a723c3f85798a1460fa37c42972204258609522b45388f07d18a418ab1325b85789b14e1d44699a14e648448b91921cc284ab11a1563b8b515e2cc4f8d718a5f85c8e711227c4689d0a225c2b4c114e2043186096e294bb0a304090a2f4ad18a1566b85e97215a4e8d117e618eb)
(br 117
(k 1 0 0x0)
(br 108
(k 7 27 0x27c5c8a916a2946e89918a38c3d8870ee234608a71ae18a2f44f87f28c5686d9961825585c8ad2cc2f4b11a20bd18222cbf14e36c2e4338430b22a41d8850da28c538b12846287b1561fc568cb132344b705f16e2fc4b84e9522e4598a50fa27c274648d70ea27c3d9462d4558bd0bd304c31ce15a27c55897102274448990a31d4248b71162846a8b11ba36ccf)
(br 104
(k 8 28 0x5c8dd0ad35cbb15e2cc608911ce0b91d45387b1ce2443887d08221c3b8738923c86b82e4d52ec830752d4324738d610a2bc738830f216c5509f1662745689a182508a50cf192104398a90e72644e8ad0a923c1948d10665824ca71621346a86f0ce32cb709f3346285d8b91221ec668550de134da82716a16a298a71822744386e91a182528348df2c4548b31ae4d86e8a518e1f4568b10e72e4678510ca0fc3d87315e1065088d1ae3545a889192408738af1422c42349b08d21c324b914a30420cb709327c324c509b14c1026493a1423e8ad1aa51837865906304678b718e1065c8350c71e432c810cd29464846946314c3)
(br 100
(k 7 22 0x37c5f86f97224c638e31422ac37c738ab0a11bc6286f9861165285f14e1ba719460d65986f92212e126738bf16631c678df304284638bb1c66a824cb51761744b8b317a2943c87d0e71243884d0cf1d41f4a91c635429ca10c11862cc5e8e3142468af0af314cb)
(br 92
(k 7 24 0x5f96e608cd17a39c2ccdf16a0b72f42dcad182224558bb36c39c6f9460de2243e8cd0a12f4738b513e1825598a0e324c3c8bb1b626c4089f0a21b638ca117a6a85e89310a1f46e9ad0a21341782d06a2b4488b10f21bc3a8810991c45586b10e6b86f8e708b2f435cad13e1ae5f8a316a146498a518e274c3)
(br 88
(k 6 16 0x1ce334538b517a37c638d51ae15a374bb0d728c39c6e89b1ae21c208a716a354669421aa1ba5b95e1ba31cc5063982354224d715e2cc3085999e1826e8a30cf1ce458df2ac3746b8ab106314e3)
(br 84
(k 6 17 0x4984d97a2dc2bcdb08f39c5286d9ba18a518871561ce5985b97e1ce32c6d8a71c619a5b86290e3546f98207f32c5e85514610e738cd0de29432c4597e1be558274bf1964284386b1c6538718cb166609861b64f8d7)
(br 80
(k 7 24 0x2f4334348a31ae0a4388831022bccb18e22c4289909b33c528ab0890fa2dc538991166a89f0cf39c3142f49b0c132c4b8a713e2ec738b715e6d8224c12fc26c738cf15e27c4588114a2acdd0bd18231c5d85693224c4e8530db2d45f8c51ba2ace3)
(k 8 25 0x2f46b8db1ba1ba528b519a0bb14635c2484d97a29c3a8cd0cd2949918e21c5784096e19c378bf08913a2cc30cbd0bd0be134e982d0760242987114e1d46d96a09d2f4bf0aa19a5283498e2bc679226586d8cf13e2bc5286311e1844188b14e0f44c8ab1766a86d8e713e22c6682f88b19a618274cb2dc19a6d8921965d86f97a16e4784189d11e6284b9aa1125584c9ae3745195a0a530c6a86195614a4088d0619be354b51ba186374870dd1aa35cad0ad1aa36c618a318e4582fcbd31430c528db15a2dc6e8c718a4c9c615a18424c9b14a2ac0e4a318e134408e30db2cc1662f86f1c63986d8e71763546b8ea0db2d46e8d70e729c6a91217e38c5396e1ce6285b85b9ba36c738bb14a33c6b93237c17c678bb1ae18c4088919a1b64b89918e29438ca70a739c35c3a9462ac6f8b730cc1))))))))))
(br 112
(br 108
(k 7 26 0x568b313e2f427ca50da21454883132234558558b313e2644d9be1be354b106796637c648fe1562e4354ad284324a309f1663b83f96a3045d86598a0ab33ccd0ad19e2144a8b114a10a10a4c8831222a4cd0ad18a3f8629762244d85590e2845a8e329c304678a71c613a4b85d93220c4489b0a32844384e9726b8e7)
(br 102
(k 7 24 0x5b84b9861dc5a8651922645289b1062343a8bd0c32c4368810b71865d8dd0a115e17e10c6a8dd264318951921a46199e04d2743b8b51ec0fe4d8dd0f62b4578c90b72a4348548cf25c37c751866d84e8ab1be688518cb15e628e3)
(br 96
(k 7 28 0x850ad2fc2a87112e3ac248b50d61d4628e70732bc2fc8114630c2bc4888b07e2542dc850ea0ea4b86317219e6189b1aa7185b956162698254b12a40de578e718610a5b87d14a15e6286b8e72e4518dd2ec64822c851c61d4488b518a30c6a8dd2741c65796616e374738c31563243d89d2f41c6678e70a62fc5a8d50ea2a44e8dd1ae18610a678e716e374bb0e73142c4d31663247f05998a2ec5488f17a658df)
(br 98
(k 5 15 0x518758b72bc53875976254354bd16a26c4f8d117e36c65899)
(br 93
(k 6 23 0x2b4698bf1ae1f412435cb732c37c8b0731dc5884397a1ae688658d720c518294cb3242bc2a4cb1463446b8b20cf32c631c630c5c8b50b70cf22c518cb0c61e4338c312e2747190a19e738dd)
(br 90
(k 4 10 0xd31c63ac5f8bd14e12a3445c9be39c3f8db)
(k 8 27 0x17e32c5b8419b619e648d114617239c990d12c42fc658c916e344bd0679662e4568b11aa35c9d37c32c374ad16216c2688517e2dc33c418972942fc568a51a220c8f0cf14a3582fca11b61ac2e8cb1923f86d8bf2040ea568b725433cc30bd1626a8688568d11963a82d9ba1a2358cf0cb1fc4085894a14a6488e1aa2c4871321662f46d8dd26c344a31ae10a719a61062c47183a8b133c354698c30e628c3d8b727c33c8b17e1aa2c4bd09d324eb0cb13e2fc458630823743aca10df1844d8698db2f437c8509f20c37cab1462c4354d104912e528e30d31d637c648b12dc17a2fcdf1d634c5990e13a21c6d8b11a239837ccb1923f85e8bf39c6b9520ad1b6598508204439be568dd33c2b45d08113e3586d96e15a7186d97e1c6418679ae16e5186f9161c633cb10bf09937cd106996e2fc688db2f42fc37ccb1a22443084114217a698551c6374458730fe35ca90df39caf)))))))
(br 110
(br 117
(k 7 23 0x12a1162cc6a8d11721dc5917e1622fcbd01799a4985f16e17e558234578bf2f45386a98a19621cb10bf1622a8b919a3a86a8af16e2c4a10cd1a2478698bf19a4b85f98e0b25485e8b113231c4689714a29c409b611a0af2c4bd12630c2e8770f634428cab0c3334628d917e36c830bd0873446d8b715e2a45f8d92b41165e8c317e3443448f0bd2bc668b90bd1a4194428952cc6d85496211e32c5994e14e274b50cb3649f)
(br 108
(k 6 21 0x3c99631c618bf10a2ac37cad0ab1c431c870d72a43d8619161625c8b50c91ae33c658c70c225c428b51c6518438792f41c46589718e34c398bf16a2f4208811622ac9f0a3284608e7)
(k 8 28 0x71871946234418c908b39c4a89f1561ce4b8d113a29c56830cc909d2cc53842972254528e70e31a2568498d119634c5993e1262e47385d11e294689566f8718ab14a2b4a10c72f43444985b1ce2846d8d70aa22c5f8bd18e34c399521c61921c6658a916e2acdf0f622c32ca10719a6308bd17e39c6d87398e5787188f0e2184658c51b62545f87b14e25c3f88713e39c63827cd11c62a47383d14a164569be5a809538c598c532c649be1962d85d13222c558971521be6886f9aa2e4568831262845e8d72c41fc548931862cc6d87392a23c2885310e1ce134990c71a439c6f17e2145c8b50c732c254d11a626c4689d18a37cc105114e152598d70e723c1a2738d710a204990e71a2318618d30df2cc4a8931d429cb50b11523f8711b61325284998a3246384299e284578bf13a38ccd)))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 4 15 0x17e718c515631c6b89516a234618bd19e2b44f8db)
(br 96
(k 4 10 0x2fc38cc71b63545b8c317a224558df)
(br 78
(k 7 33 0x33cb703a15c4c85f1422ac4987b12a2cc5c8459ae2c4568c505696e6a86a90617e649d613c4d86594a0b73acdb11a3445e8a307919e112648cb1621865c8a314a16235c8d0b726c568db1561122ac4d84d9b62cc5c86b1965f86b8bd1564185f9aa19e3246b94e1622e4d137c264468ab13e29c6b8cf15226c6d84f3342fc558c917a29429cad0b7314508db1aa344e30c90d221c528c517230c688cf1ae36cb5)
(k 8 26 0x538d71aa33c6d8648db2b42b46d97e26c4285e8c311a314568db13e35435c990c52944d84b8a5324354b10d729c679be0bf2b4648c513636c6a9c61aa5d8cd22c30c668c919e35c6d8570c229c6385116e1d44d8e3284688758c50d538c6b8528659922e42ccc318a35cdf0eb18c20c5c8a51d65e86d8c907b2ac6b8c5172354758e33342b45e8c70b737c558a118a4f8688cb1ae284568b31aa6785b8ab13e30c508cd136344638b915236c408bb19633c6a97e1ae3543186b97a10e4a8a70bf36c10c4b16212a658c708738c38c6d93618a6187594a17e308c91fc0fa29c4c8d11ae758a913632c8519c1e85b8a518e284688950c9354618cb11a3345c89f19e1a2194448b90d71f4468950b12f4528619aa1365f8688952642dc6192629c234cf0b7324294c537c1ae314b71aa2f45f8cf1a2758628d11863ac678c7196354719b63c8b5)))))
(br 106
(br 117
(k 8 25 0xb506a0ba3e8810d322c5689305895a4b85589718e164508d71fc35c649a71622b4090d723c11c9119a26461830c352ec2ec274d11861944089315a314731a7092284458cd18e2046b90605d3146396e15a3442549310a35c628a117a2bc638791d42c46689516e2ec4e86d0fa1fc39c588950b2025bd06a69c628af29c20c344b31763244c8910bb2942acad0ab31c31c3791e1926ac7b0c710a6186496a17630c810d32dc1fc5d8d116a4b86194e1a222c731841be588b70ea2942c4ad1a20f234c910c51664e85698629c8909d1be2b46b8b711210e618c70cd18e2dc7394e0c32cc790e72ec9f07d1a629c334b315e284568610a71666183a8da1a65e81fcbd18c274b50b731ccb)
(br 99
(k 2 3 0x22c5e8c3)
(br 102
(k 5 20 0x698c10de29c3685d1522f46b85310230c598b514a17a33cdf1422746d8e3)
(k 8 29 0x16e2ac4b88114e3445881f4e717a18c3d89914e23c368d12ec2946987d0aa2645c9161a64186990a33c6585d89b12219c3987f12e22c528c136c648c308b35c50814a65895132698c1126284678bd38c39c5c8739622044b8910b324c618e30671222ecbd05d9722fc6d8590fe1722c4d319e2f44889b21426c588f21621ce698b30a624c7194a1666b8629921561e4d137c2cc39cd30fe38c39cbd0d3174538b706130c4d87314232434ccb1ae5484b8458ab1be738830df23c13cd30e72fc39ca70cf1a2598738d132412a5d8b314e3446b87b17e154610b12f439cc514232caf0648499b638c6184c9660ea5485e8b314a308b137c508bb1a632c9d0e312630c678bf1723043688b1a62c46589714234238c6b97636cb50e7172324598cf17e36c618d70822042f8a11962dc5e93e1ce32c678b11121cc4f85118621c508d113a35c5a8bb1b638cad))))
(br 104
(br 115
(k 7 22 0xcb19a19a4d8a50aa21c6b86b14e24c468990f6214558bd12228415e358c90b32345a8cf0cb31c2e4bd15624c5294618e4a86686715e2c44c8bd12224c6d87517e29cb705906d14e3a8cd17a35c2fc2fc931a6254428d7244c1)
(k 8 23 0x2d46085198a21c468d312a35c35cb90b72ac2dcbd1062b4e30732641a66b9623345483d83d9022b45c8a71ae1725b8c70b91ae31c578b515a7185f91e0e334c648c719a2e44c8c51520fa4796214e1c65785f1361f4568b911a678648d317228c588870cf0d25a8cd1ae5e85a8bf1ae13a5e85b9021cc588cf09d2b44789909329c3a8cd13e31cab37c284324c71323042d8670fa2b4628bf17a3344f8cf1525282bc490be2347185d90e11a2842a8db1864f8891021bc478650af3145a8750811b62e44c8e333c1c6568db0da1a44e8c117230c468b5152528518c12cc224678af18a2946094e1822b42e8650da1c44087d17a284cd0db17a304678d30c627c6197e31ceb))
(br 102
(k 8 27 0x19c698cb0b52e4478339621bc4887b18a30c4a8a914e16234c6b8ab10a2f4678c514e3c8bb0b10cb29c628bb1463242ecbd3042c4c739c6d8bf14a0670ad11a26cd30d239c5a8972c44a87b08519639c8110619e2f4990db17233c739220912cc4c9261725f8d70bd0db19cc90658ce538a90c318a24c5387b19e324214659b619e4c8314b91322c4648db186368629ae31c7937c35c678a311a27c3d8bb09f32c398658c12cc32c5187f0e22ec6094e1ce33c588bb1663046b09316632c5d87314e3b8738659662e45d87b1b61c4568cf24433c5992a1ce28c568a720c33ca503c99e5f8378b73242fc5d93213e29c4a8bb0b733c2c4c50d72cc5504f9963045d97a7585489513e3145d8cb18e1dc528a10d22fc598bd1b657835cb71861d629ccb19e2bc30ca50c32c46489917a28c638a91a64e8e3)
(br 100
(br 115
(k 6 19 0x7587198e18e5b8568a226c2e49f08d08d3acb106d9665783a9262942bcc10931d634c338771f424cb50e318236c5989f1125e8758d31822dc489321c65f85a8791261cc3e8cb0f62244c86d18e67838c7d0d6538c5)
(k 8 25 0xa72dc2746999e22c6d8a51121a64285f98617a2747d0b72a42fcad156718d713203d9b66785d1221bc428bf17a0fa14a4f8591b617ccb06597235827ccb28c31cc30b92c436ca90678bd32c568751b631c6505b95e408518c735c17c6d8b707d22c6b8c31362ec549266f8608bf16e2d44f8311061bc3485b17234c6b8c71324a82f4df1c618237c5b9ae17a31c650c11c632cb50af1ae38c6d8ab16a34cad0b91ae4c85c94a1462b45d8b115e38c830db1be2dc7197e7586788111627c1c4b709213e618579621022f4348cb244468529762d422cd708b16c4a86309d2a41266f8af17a2a4eb0cf36c3acab0db2fc5398a17e31c5c8ad18a35c4f8b71322bca10d31b62b44d8a11861d45c87b14e33cb3))
(br 98
(k 8 31 0x14a718ab1121bc368cb16228c16a7199e2dc38cd70d32ec5687d0a31ae2fc588751a65e8718992a42d8c313e24457836cb30951ec5d8a30db23c3485497a1941e86f0e227c368d319e2c4638679121863e89b1ae0be224348b119e5c8698cb29434c34c932fc24cb70bb152579be05f19c32c19cdb37c124790a922c3f8af17638c558631420b51be5f8c715e2acc10df2e42ecc339c36ca70c70a539c6b8e31622a40f22c4df14a1c4438951c6598478ea34c318ab11a12a37c23c5899e19e23ce317219e618b328c24c4e8e71a638cad14e19e38c538b330437c38c9314e146294a12dceb)
(br 96
(k 8 24 0x11e16225434cc72f44087d0bb32c5685d94e1764983e8e61021866b8da2bce70e714e5f8508bf2ac14e7397226c4689d166186186588db15a15e36c6791a15a30c470e71a42b4b30e728c15e678db2d433c9b04698e36c5d8cf25c162618db2741f4378b517a234568af1b63a8638e70d62ecb907385091a638cf0d20fe538b70e25f8134e70bf1643a8a91362c4678bb34ce30cb0cb10a284bf0b139c6986797a2ac5784a9b61b65c86d91a13228c5c8a71626b85f94a1ce35cad166758df)
(br 117
(k 8 25 0x12a39c4083f9ae28424c9f14634c39c630d71ce5986b8da1ce458638c32345281fc61996678568b336c31c830cf1261ae5184e84a8ce2cccb15a36cb50b51ce35c6d8770e232c2c8ad2141c66589d1ae34c569521ce6d43e8a114a1746786794610638cad13e24c5986784996a2645987911a1b44f84995218e698ad32c6d97a1c633c658d318e0df2544f96213e38c34c930f427c718ba14e3984f8cf18e4886f8ad126268638e20f235c4c86b12e1be588ad23c24c738c71ae548a50df1ae39c830b71861dc6b8b109a1f4418ad36c30c738cf1b61424e8da12638c509561424585586593e22c6d97a19e19e6b8e314a36cb50bd28c39c6f8e31ae36c5689d2ecb9)
(br 62
(k 5 20 0x73946204368a70ce1c64889d1762c4598df1521be34c8517e172658cf0e735c6d8ad)
(br 115
(k 8 24 0x1a65b8ad0b937c638678e322c17a204df2c4254568c615a1626f8c71a437c5b8ad15220431cdb19635c890c71be3d86f8bd27c2f42a4df1022c44f0df17e32c790b715a31ca10bd1c6518af09908b2b4718679be31c2ec248cf32c112599ae1be4f8db2d433c5c89f16e30c5f8bb18e2c46d8cb2141a6658e31761766f8db18635c5b8b124c1425b8df0be2044d8cf16232c2f44795a1cc2dca30c338c6b88515e3f85c8c71be162568a315e38c3d8428e22a42f4bf0b91e434c930d3264408cb1ae3a86d8d30c728c568458a937c248811ae2145889315e418a7)
(k 8 36 0x244558a714624c4d8af12e23c2ac4b8550a628c4e912254e31022a43f89f10a2ecdf04e9be28c5287916629c4d88113e2bc4c9961c65a8639620429be1844d8930de7186918e2a45a9a604e9722cc2c85c96216638cb537c5b8650ce2943185c98e1525185c97616c448a71a627cc30cb28437c5c8cb33c0e22545489b17624c4f88f14625c2b97a33c508d31322dc2f8810bd32c7507103f11a1be4e8870ca2144b89513226ce30fe28c38cb714e2042d8a116223c4f8b51961d4679ae0718910de294578650da184248970ea6f8d30b21be358a911e1dc518c31620a45d8cf0f626cbd1962044e89f0ba2845a95a172294db)))))))))))))))),
(br 117
(br 115
(k 8 26 0xb318e1b65a86a9a216a6785188b23434ca90db0d52cc9d0ad1aa3f86893e1d43544e9761be2b4790d51be344950d52bc538568751425c84f84e9722cc568c714e658598a71765b86889d2fc23c658a30c62bc5588b1662fc4387d30c1a65384f90e13e6b87911e2ac2e87d17e1aa518c31be2b46298218211a5c8c516e2045a8ad1866682f87d10e20c4989b04198e5683e99629c6d89513e3546b8af07d15e1e4619760b24e86296a1be27c6b89313a548cd09d33cb10770a334c3c87511631c2fcdf1623344389d12a27c608d515614620ca703c9465d8c52f41aa5985e946304478b90b132c5b8c519a2fcc9)
(br 107
(br 118
(k 1 0 0x0)
(br 88
(k 5 14 0x1244a8b50be29c3e8248fe2942b459049234668e318a0cb17618c7d16a314a1)
(br 101
(k 4 9 0xb51422dc578b9136304698ad)
(br 75
(k 4 12 0x16a22c468d517621c4d8cd0fe34c6f8ad)
(k 8 29 0x1822746b4b90ce1746f88119235409cc5176116274a11ad24409ccd0852d409cd90690ca1742c9361b2314678bb13a2543a4d50d92d46486794a3344104296e2ac2e49f192204314d9122192204cd0b31be6a86c96a08b24c5094a16e27c5985b92a31c4585697e28c274ab08b2841825b8d62ec29c4590214e578649be35a314254df35424c7488515e28ca50852d42dc9b73c2f0fe234116748e30e337c2986c8da17e5087319a3545d8fa12a2346087f1926d8830b519e22c6687d18a38c274731061fc1f4bb0e929422cc70c51c633c6c89314c648db0910fa5c8d30c91a622caf0d316e4282c94e0a72146d9821c62bc429be2d8498cf16e3a4648579821126a8870c92cc5a8438e93642dcdb0a115a34c608da08124c6c8e33342bc5b8d3214354bb124334678e31b2182628ad0851b22249b0c531c334bb01898a5585d9aa136314569260579265b87d1765c8428af34c63)))))
(br 109
(k 7 25 0x1be2dc6c8971061dc578609ba29c214c711a28c1acad0811a22dc518831be29c698c71924785b9421ba5d86f9861922a46c8a110a254608fa1a2678688b71363243a99a13620c4a8cd18e5c84a8bf13a374498ad176334638d32c43445b85b8d1334648c717215e2e4cf0932a4214579821862dc6689d2eca504a9d219c3e8a51161d44385d18214e6e84a9a62044e8539621d23d8a117e17e294ad18e5e8ed)
(br 103
(k 7 20 0xf24e87092a1726688f14615e468c70da2d42dcd90ba16e3a4a10e92c4234274e12ec3a44187d18626c608b51023447085714e31c588af29429c6889513a38c37cc51021d2508870c52c425c25ce91d4638bb0a12d41ecd31b25e85b8951823a4bf0671c2304378611b21e41e4b11761be5786c8b51c23045d93a1be4d82b97213a3b84e96e658ed)
(br 101
(k 8 25 0x3746a8a718634cb108b14e1d41c4791d234cbd0ad25c1fcaf0b115a2443c9b212a608508cd2cc1ba568ee15a2844a8a72dc5c8598d92a42f46e8ad1c22e43498e1b2648668b1172284548c723c1624f8dd1022e4618c91661dc4d9be1d2284538dd1861843b8b315a31c6c8c12d437c6a8a917226c5f8dd18e3345b9761b22cc3485917620c3649b1423045885b952166538709be2fc5a84a9921aa3885f8a7072324bd07516e5c8d3274284538811862fc31cad16e718ed)
(br 105
(k 6 20 0x498c718a18a508af1661623686a8ee162314850d528c2c49f04f98e5b85897e29c1a4598a7162344398bf2542b4b90c515e6485f85198a27c638690ad2c43147f0e12945c8c91363546097a16e718ed)
(br 99
(k 7 23 0xaf0d61dc448970f615a3448b0d21cc54845906384478458af17a2a44188f3241ac55966192384b114e1be5f8bb0b118a2a45d8bf14e2d4e90b314a37c708499ba1ba5084997a0d12ecc50c91c42ec7d09f1a4538b10b13a4670bd15a5c8ed)
(br 97
(k 7 19 0x598bf1461aa688748fe0933746894a1ba578688af1b23748d0cd30414a498d91125383c88b15e3045390e14a314b90d119a1266a95a15a3a4b10c537c294629c61be344588dd19a3a46a8a52ec2b47183c9be2445d8a7182548ed)
(br 95
(k 6 13 0xad16e3842cc850b13a42c4950f6284244d109516e4e8688e91c63643b8dd15a1b24097a0872dc5e8df166648ed)
(br 93
(k 7 24 0xa71be24c5b8d515e1aa748b91ba1922e48f0d92843246a9661ba588a90c51b27086f9c616e37c5e8dd1522c4508ab0fc354628731d22243c8dd1ac314648dd294314538bd1ba2949d0d51d2244548a10de37c628891c61b45c8c91623846e8fe1aa18a708e9192284718b91a23745892e16e668ed)
(br 89
(k 7 24 0x628628b7334324c10c53542b83293a2a42dce109d2245385b8d516a2ac6489f1c22746d03c926388428d52341466692214e6886894208d3345889b1a2284dd0a70d52dc6e8c929419a3c8b1089304648731ba0ba7090e18a7186895e1aa6f8ed)
(k 8 32 0x18c508d51063744789b0e31924f86084e99217a5388910223c234e31d2284588e11b25786f8bd11e16c588ad1b214c328e919a374538f61ba24438889086164408690aa2e4748b10f62d4708d918a3244e88f1aa3345087724c3746a8c918a2d4668d125c768768e61be5484e8448c9344518851c61aa6284f9b200b314688d51924b8718c92a42e4438a3244374354c52342a46c8c53a41263646897a2242b4c515237c4f0bd1aa3143d8c90b24a86e8df18a398748bd18237ca71da5582bcd50bd3745288d0bd29c718d90d53143a48f0c538422cdf0a12a437c719722c4668c91da25c7f04e98a1c2568ed08937c6e8548ed18a6a8a70931da2e46499a09f35454942192354628cd0da3b48b0c93a40932b4629aa38c748b9364314498a71b23b4508d528cb7))))))))))))
(br 115
(br 114
(k 8 21 0xb70a73046484d9a22c437c890a723c30c8b0c12a45a8618991822d45488b24c4e8cf06190629c5b89319a3744e8b111e31cad0d11c22dc4586397a1f42249915a1be548c128c304548890a71c26189b1622d45189116e33cab0c709911e28cd11862a45f8c92cc1a46889b1565084d8c314e2f43f8a30b72842dcab15e1364c8b336c29c1cc9d18633c30c568870ea598678a614e3e83a8b32544086896e13a2dc599061024585a9361522dcbf0c91165185698e1822a45a8ad16e28c61956099152478cf0d62745a8c315a52996112142628611ba2e45f85c93610e3d88b1261364c8af16a2cc4e89519e2c430cb70b732cbb)
(br 111
(k 8 29 0x4d8b11c22245286691a1c43d85e8b31d22343e94207f1e4750791d24786192a0c71e4bf0e129c1e46693e18e5b84d8e92142cc3f8b11ba314638d619e3a4910bb3541e4a310e0dd2c4374c31c2334418e922c2a4618619163a4ab0a70492e45f8c31d22dcaf05c9c24e83488b0cf1e45888114e2fc6189b0c31cc33c61966116334398751c22fc950e11ac5599615a2e433c8f14e3342c8711aa1764d8749062646588516627cd30a915a704398770fe21c5d8230b62ac138a315e29c5888f13e254468a1132224db)
(br 105
(k 8 22 0xda3345185a9c6344638224b514e30c4a8c73b4196648a522c204608e3106294488d118e498b70488bb3b4ab0bb35426cb30991d21666a8711062dc618c714a14e6486a95635c28cd12bc2bc268c91da6d82e4a70c124c5b8c30ed2cc4485d15e26c5587192231c31ce91aa0ba1d4558b334428c6a9b6478608658c923c4c86d1ae16a5984b1421925b89b0b32bc2d4c70d116a558db0b738c9f08105096a518830f61dc5d8b30cd354288ab33c294668509da2d4638cb1ae214558990ab2cc5b8579aa19e31c9b0a72e4ad0ad09128c3986513e18e26c4f9121462b4c10c135c2b4b90c1344304610a31864c8db1760ab2ec638cd1b628cb709b0da1fc2588f354bd)
(br 89
(k 6 23 0x15e748d11ba384648338e916a2b4a11521ba65874976638790d11c22bc568b528c768b918636c6a8951ae21c4f8a7)
(br 109
(k 5 19 0xc90ad224548ab13e24c2b48f1861e43f8af14e25446899172284438a3)
(br 51
(k 8 27 0x24ced16238c4e8e10a532c3d86596a1862d45289f172384a30c734431c6691e16e2bc588b9076384678d72246a8668c71462e45b8d51a431c658a31020c44f8d51422e4718e11923f8284cd3143347195a1d232c618c51922243d88516a35c508639c619a5687193a2e47089e19e344950c71c62dc6a97a17a27c648af12a264348b71ae1c46197e1462dc368c32ac38c5f8cb33e2743a4c515e3746483d1c22542d8b91aa35ca90e917a314368dd12a2e4578d52ec33431c4916e324448bd1a22ac1b4669d235c5a8a91c2458c1)
(br 99
(k 7 23 0x718930762dc4f83997e30c668719d213e648458e326c22c609a21da1f4748cd17a1cca30a31923341b89115a5487491a33c244658d10ea374668ad1062a46793a1d22b43485119e1945487d1a2274279623843245a8cd0ea2246e89d15a2944d8649a20e3304c30d12c42c4cf1c25782bce91da146608bf0a217e6488d0c926c304cb0c130c668cf1c24784589d1d2384618a91625d84e8bb10a122748cd16a3142b4a515617c278d11ba2dca1)
(br 96
(k 8 29 0xd112a30c568cd10632c6b83a94a1c25486590e19a5b8499320e6348d50d72041ae398d119a5e85e8ee1a23849d0e91c232c499221721dc428a90e65f84989f152648688cb19a35c3c8b931422c5e8c513218c6496a14e27c2748b1922a4ed0c908f32c708791262f45b8bf0bf2442fc9916a274629c61862fc30ca71c621c5e8688a910e6e8689ae13a708619121ae628d50e914e21c5c8e32bc29c559da1d214a278d716a2145c93e3247f08b08f38c578ed19a1c6438ab14e1da5b8328c21c63984f9921925e88918635c6a9461261524c88706e29c348430c538c24c770f230c5e82f8e11ae064e187b0d230c5e94a1323847187d19a5787194617e354438cb1721e45782f0f64f84a88311224cb709f0fe38ced156374bb)
(k 6 24 0x3c87495e678cb1ba29c2e4d10b11723742b8d50b23b4438a111a35c678af17a4e85b8cb142172578e916a3146e97619e6183c8d11b47199a0cd2bc4e8ad14a38c5487916a0dc6a94622c448ab)))))))))
(br 113
(br 111
(k 7 23 0x1a6142558589ba142438970a130c30c0fcaf1f41563e9461a64486c8dd2dc2c432ce51da538728c31da3546e906234284b513a1b25f85b95a15a6384e99e17e1aa294578d72ac5a8388a11326188d0892dc30ccf2f43945e8d51861ec264bb1021aa508a914e32c5686598e2944f9720832d46b85a92216a4d8418fa23c1bc7f09b17a3a8c70b122c31c990af32c2bc7109134c21465972688e9)
(br 108
(k 7 24 0x9115634c708b10e627c6285a8bf18e568314e11924282dc911c25e8314e119234c658b113e418638c514e2fc699421223045489b13227c4188511a324728810ea25c6a8db1423846990e13e2644e8890f625c358631462a44189b16a36c354a118e3847d0b73442743e84194624c448c51422cc469ae0b517e244ad16215c3b8930fa25cdd)
(br 105
(k 7 21 0xed196304708d1172374374269aa1962bc6a8c118e26c3c8a314e5287699209b3146e93e1aa374b70cb13e33c2d86a95e0fc298678d63245085296218a768a716a092478bf1823685b8dd19628c6488f16a1da608448c93548505c96e6b8e5)
(br 79
(k 6 21 0x2e42dcc91d21ae6286b97e2ec2846b897244324cf0d73443248f0971a22f46494a30c7098e1e46e8b11da1dc438b3)
(br 88
(k 5 16 0x14635c5d8b715e3846d8c50d62d4678c31a23b43e8cb)
(k 8 23 0x1d235c274a315a3b436cbf0932446285c8930c928cbd0ad1d23143b90215e528748a319e2849908f30c30c578e91b65b8508bf15e2dccb0e91462345b92e384c70f221c20c2f4c318e32c688b906b2d4344b30af1aa24c639b623c6786194e3142bc468a719e2f4629d211e0fa578e10da518518db27436c5e8cf1da0dc6286d0cf3845395a12633c5a86d95e32c4e97e04d926678cb1aa1c4528db1866498211615e5585796e2f43c8dd09b122294cb0af1963882d45089111e264469aa4b85594e1b64485e93a1422f4468a531c2bca316618232cbf0a11ba1ba5e8bf16a2b4c508d1022e45f89b13229cd705f0e92f4658c10bd264204870ce196628c71062dc3298614629c438c11561dc2ac4694a19629ca91722d461992728638c91ae3142e4578b73542bc9b0c532c314c30af0b735c6497a1ca30cb50c73b4314e10428af14272956374bb))))))
(br 111
(br 116
(k 1 0 0x0)
(br 109
(k 7 32 0x3645f8cd0721fc678c710616e3b8d511e174288b114627c4a8ed1322043e8a50e22cc5d83989511223c6a899081152598598fe1f4384c70b30862a4a50d329c5d8e521426cab18615a1326784688f1361bc3888b0e61dc4f88110a648951da364af0d91922c4628cd1066582c49714a3b46a86a8a53145988515a334294728c51e4334649b25086c8850e133c6589d1aa334d1)
(br 105
(k 7 21 0xf6628589aa20c6e8990b72cc688e50af14a3745997618a2e4618b71ba3446b0731663946e95a1961a2358d51362cc729560af2545091e1aa2cc324c51ba3447284b96e3a82c44c97a32c3749f1c2394508d10bd1662c4ab1923f83f8c31ba21c5586115e2c4599020e62cc2f4c51ae3747286895610a6a912156192508b91a25383244495e15a5e99e14a2ac204950e623c3b8790b217a448a70a12cc578559322fc2c45e8a12b4ed)
(br 101
(k 7 19 0xd91c21ec6b8679ba2e41d4d10dd172364408e5122314458d70ee4386894213a5f83c8d109128c418bb1ae5e84d8af16a2e4628bd1a22fc6e9921422f4ed0cd1a2102364dd0c63b4558b30b33141ec9518e2a4b10e10a33446c8611623144b8a117207d2942284d1ba23c378a13241e44b0671366685098e14a6b86c8b13b49f08b1b23b4228d70ee12c5785f1ca3745a8c90c516a5084b99a2ccc3)
(br 97
(k 7 22 0x768672846286a95e18a5e8d70b92b46785d932172284790a915e598558971665884a8c517e394568d716633c910a31321f4338751ae334628b51523244f8cf1622cc4b8ab1fc2bcdd09f02b2c45086308d17c234588f21725486a94633c4a8bd0dd2acd90d90c52846b8d50fe2ec728cf1062549b09b0b92845d8a30ae20c4b88b17a2d4c7)
(br 93
(k 7 26 0x324394b917a3b4708ab0d135c2e45591212a2ac4d88f14607c2d8691ca3b45e8a10fe294628e61a25389f0ab2dc35cb307097a314670ab12a2a4518ed16619c4d97e33c2e47086897e33c648a90ea234298a714a2cc5e8559421326b8558d72dc7695e07d14c358d70d219c508b318a2e4518cf1da638dd)
(br 89
(k 5 12 0xa50b13747689115e33c19c4e8af0f22946a9722d42bc33cd938412e6c8a128c728d7)
(br 85
(k 7 29 0x284d50d92f44f8490d21c42083309e2744c8b11c215e2f4d116a1d42e4ad14e2dc6e88118e1425285c9521c21125c8d134a2644886b06e17c3a89d18e29c768870d13642bca915a2dcbf0dd15a2440583110a0ac2588f1523945a8bf1c23543088114a4d87084d8e12bccf0af17a2dcd7)
(k 8 24 0x2e4d90b13244085f0e62f42c45e98e0dd3446b86c9021a43e85717a244728b912a5b85e8568459a22dcd910a1c42b87b1ca5f8b514a17e35ca90d11ba114408b91ca3b45a91e0b91061f4d10b72c46e8d916a2045295e172344cf06895e0d44888119e35c394b70fe1ec5889f0d72742fc8f0cf2942fc678d716e4d8678e210a3e8b538419e2e42e47b16a708e51621726886c9221a2478649ae0c9384810cf1c4368688e131c26ca50813b426cdd0bf1f45094e1a231422c4799217e4486490e20c4c87d09d2c42fc8d16a13a2e4e10e12b42e48114a142324d705f1b2678688d91724f8688bd25c324588cf14a1cc408d71c2638ed1aa334a3)))))))))
(br 109
(br 114
(k 8 20 0xd512e2cc508890b335c35cc70cb1524786e94e2c4518ab0b713223c448ab166708668ab16633c23cb10cf2643e8bd1161326384c9aa3749b176182264638ab11228c5e8b3152528378790d228c708658d72a45d84d96e1c26c8b318a3986387314a24c33c658bd14e5185892e1c2598bb1b25786686697a264478669aa1aa428519821c26383e9061525686393a18e448bb1665c85e8c51822ec5b8370e22a4668ad10612e6586294e294598668e12bcc3)
(k 8 32 0x2dc548c51ba17c384cb04b9da344a30970e12dc9b0ea15e274ad1ae14a5e8769661da6a8c933419c4e8e914a2643b8c31065c8cf0b72ec10632c568b717a33c4a99a2ec468b91aa0bc7489219a2e43f8a913225c518490be26c6e8e91842dc3393e22c448ab06690a11e344678ad0de578ab17a35c4a8598529ae2e4e91261666e85c93232c648d5186608608a910a2745b8631022f44a89b1865f8648af1ae2745289b1863747098e0c53a44a8b71da21c5994e19a508628668e91c2518750933042c49907531c5b8c90ab354142518e12f468862972698658b916e27c5189b1522ac21c558d33a45d8a117e344d9))
(br 107
(br 116
(k 7 32 0x6385e8850961ec448dd0aa25c678731462cc5c8bf30433c638d1184558b108b1dc43881196162508769260ce2145f8af1163e86e88126c294950bd0fe30c588d116a2cc3b8489166c85a8d12642842483f0ca14c4c8570e2254438bd0e62cc6a8dd0ed2e4364891a233c2541d86d116608bf1562948d16e0f22bc768ab13615e568930492543f8bf0a61dc4589916e2e4d3)
(k 8 32 0xed089394558b318a2bc4d8e116a17634c34ce118a3641785311a26c384490b21364086c9162cc394a50ed1dc679460e12bc5d8da0709ca3b44d8a70fe18e3981b0d922c5a89716633c529461b23b8410da19c37856334648648629b233c830e52fc0e2729420b11862f46e9ca2d46685c8ad16a7686e93e2ac648d917e19a689321ca30c4f8dd0d225c3f8a50e21ca26cbd0d92bc3648b1a61dc628c919a608384528ad3945e8b50ad334294d10e526c384dd1b23241ba7098215a4f90a19a2cc5c8c31ba3042bce11a62846c96e0e51c42eced13e34c708d90ed2d41fc3d86f176134438af13e2ac5c8d319a3846c8dd16e4c84a8ad15e1dc458c513e34c598dd18e2e466982126264628dd1863649b0d32c4364c932c0de17e5c8e11562d44d8a1196728c516e30c4f8dd1922ccd5))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 19 0x32c6a8bf13218c5287714e31c628d91661fc5e8c91a2224578dd)
(br 104
(k 5 14 0x3985e84495e3345f9c22c42dca70e11442f4a30a513e608449662ac638c9)
(br 100
(k 3 6 0x6c8cf1da28c638d5)
(br 93
(k 6 15 0xa50a53346788f0e92d45f8b311216e3b4950609da33c378cb10e2d44b8b71ec5584a874926364608631622945b8831962ccd50cb3145e8dd)
(br 83
(k 6 18 0x2d424c3a4d915e1e4ad1462dc658850d616c33ca518a1262fc6c8651961fc2d88f16e608749562cc66821c8b16616c588c119a284ed)
(k 8 25 0xaf2f4608b51862dc439c226c5f8711522cc638611420ad35413e6396a2a44887716e254528853a4518ab0ad0970612f4830dd1864f85115213e30c8b1661522cc4f9321425784f8c321c3a46590a1d23587488b142558618e925430c5097e17a2a44c8870b522ca303a95a3741d4c308322c518970e62ac530951521d2508ee7685a8a91b217e32c569d21b24f8c317a15a4489b0ed3745b8951821ba17e5e9c208912e768c71e4930ab10e25c4f8750e62bc6c8b71aa3844d86a8c712a5f8244ed2f45996209335427c439c22c42a8a10a22cc6c8ab0d91421d4399da1d25b8dd0b11e4354768dd2fc1da5687698228c178710de1ec598d515e2c4b50ad1425e99e1560ae2142c8439422f44a8290a21a41a4930ce2d4379da33c33c790ed2fc638609361d26a8c31ba364c50cf0ad294618d50ad384588bd1ba0be1b4608b13b433c7496e2cccd)))))))
(br 103
(br 116
(k 7 23 0x528a10c91fc4c87b0f225c5689b0af16e1c42d8a5176548b913e0ee17a408670612845289716e1c4358bf0b215a3d85097628c18c9f166668729a218611a3249b1521bc5c8d113e2fc7698217a5385785b1422f43e89f2c40a32bc6a8b91ca334a10c61ec388c112e638508529762bc588b914e27ccb)
(k 8 31 0x1246a8708be1d44986b156234688a116e6c8bb0c20cb274364a10be1b22a8630e62043587918620c558bb0ee29c364b70fa768c514a28c3646488d156164418a917e374388d50ce1ec4f8b30d630c5d8c51623443e8a52d45789b05288712a1a44985b13a658509461421f46e8f619232c670951a25b82d45f0ea3745b91e16e2342ec4e9a2354478dd26c21c5289b1ba3449709d1b22644489315228c5887b1565686898a0ca2d4418970ea618508c91762cc358dd1361e4448d51625f9ca05497e728ed0ad294618e112a3142946a82f0fa21c569362e44e8970ee17e384528d51722d4628921763b47296e14a578a71a2608508d11da3743749b12e2d4538c51723844f98e126374468c517e32c688d516226c578bb2f424c3888314e2dc304ad18a374588bb0da284598d51b22e45a8bd13e28ccd))
(br 101
(br 118
(k 7 21 0x1d25f85296e2e4294bd1661b27088f0bf27c344c10e53143946f08b1224a86c8e50ae418b10d90b9304638710fa314408931ca5585c8e11563145e8d5162518708a512a2c4bb0871b23545796a1a22d44c8bd1622ac338590f23a45c8b328422cc3)
(k 8 26 0x17a3444189b16a1bc508dd0bd23ccd17e7487495e21c538748b514a2e4648bd10e2844e897176628ad0b514a1a45989d15a17c4f8c32a4374ab1aa28c13a668bd1a22045988b0f62a44f8ab0cd09527c5689915623c3c9b2122274549261164385d97e708618d90652d4648d11421f45285f93a10e3443447d35428474936166324bb09d1d215c408d51dc2cc30ca52b43545d87b17e3784991e314132324970963342d4e914a10225cc30a52b43788f1aa5e86689710615e748d90f21ec618689661bc4c96e15e24c3a47f1661924e86d11e1aa568a717e1ec61956728394b313a1ac458bb17a12e7084d97e2e4628dd15e344c10548bd3344d8b9146294608af1a21366a8749b225c5a8dd1c263831ce90dd364b1))
(br 99
(k 8 34 0xb90ea1743f8a7162234608d51ba2f46686894a116568810d52443e8374c92fc3747b0c92ac344690d13142e46e8a52ece51523644b8b513e0ee23c628d50d524420cb10cd1ac2fcab08d15e5986c912152314850e52b41bc468f6304394558cd22c2fc558731b21aa488fe18a5389707f11229c608692d41c4468a719a1825a8b7156648458cd0b9394bb3a41b2488688d91525f8dd15a19a5a86697a19a348a511e14a374b306892224c468e91522f46c95e1a2334728479d2294b93b4334648d11aa3746c89f0e51b2748970749aa5098617a1326888d07e1a4538650fe2fc558c312e2946a8591922d45489f15a4d8e1)
(br 97
(k 7 21 0x708c51aa2e43f88714e1aa5b8ad0ad2bc688a114a1c2354bf070982598611161121c25e8d51ba2cc578b515a20c1f4648e11a2608a11622945b89917e748a903399a2dc518a91761dc448b91022ac3c9da18a38418cc11322d4458b31a21da6485c8609c23783e9061262cc628d91164683047487910626c628d117c970e91762e4598bf0d63b475093182364b70d911a558448c91561d4548b71b2578a50731da3245f8c5334e5)
(br 95
(k 8 31 0xe11760cd384458770fe2d45d8631461ac568334e1214328d511e1bc5598a2e4508a919229c5e8d1026c26cdd16c5198a1b46a8d117a2843386a976264264af1721ba3e86f15229ce913a0af1423445d871334334430cd6642bc9315219a2a8668f21aa4e84996e22c5a8ad1121bc3e8ab3b45884983b95a10e598a31763443b4c916e1925586e96223c5e89b122304d90ab18a3845c8b71221724d8bb0c52245a8af09113a2043488b0932ac4487f0e22bc4a87b07b324358bb16a6a8b30e104a8b938444926364628c9304182708a916e3646291e0fa304e90b30b73a4508950a2314cd0b91263643c8b30a92dc4a8b11162d45e8c9374e5)
(br 118
(k 8 21 0xa714a6084f99a20c468669461c2334910609464e8519623743044f8bb19a3243188d0bb1aa498c50910cd314850c5156214730d5294244890e909d33435467112508dd2cc22429ce913e19a324b30e11465c86c93a294364b50cd1a24a86c9ba0c9224688d911a55860852916224770d928419a7488d13a244498d914a1ca558d1182374d52bc5686684b9821826487b11a19a598399462a42cc9508f2c42343c86d0be3949d0cd3543045e8d91aa4886c91213a508ad0b33743a46c8d112a2345089d1ca3146e9560bd334a50cd182394448a31c2374748d92bcb7)
(br 116
(k 7 25 0x1326685589b3542f4c90cd294224579c21c2364a70d11b2334b51ba1ca136234cd0cd37433499083244314e10ee284648d10d92c4448a52dc3945a88711229c2d4af15a27c3489114a38429c2d4933442eca10c916a4c8729b215e0ca27c7296a2e45d8e11b2304670cd204234709561a22044c8750de384538891461566c8c914a284b71621160931e4608d1077214438ad3345185a9b2324448ab14a2c4c50b519a6a96611a304a9)
(k 8 29 0xc13944a85f10a3246c8b10e11b2518b5142156688cd1aa2a46e8374b919a1bc3e8bb0e5384384b10cd2543986e98a2f44488114217251872952126384ab0c52742f4c90b336424c568a11b23244488d18a344598dd3545285e93e5b8708cd1ba146508d90d22e4394d51922f44f8590fe3d86c82dcc11562b45a87b10216c688d51467085f14e1aa598689ba1fc6691609317a3945a8b119a2a46c8910f6254508d52ec384d11722ac6e8ee08f14a2245487f14e2ac708b3142728cd1b2374af))))))))))))))),
(br 118
(br 114
(k 7 22 0x17e1bc688c91422943188d106364304384ad13e1ac3a8c52ec324910e12d43146899619210e658d11723649508d15a35cb30a516a35c6499e12a668688cb1c217a5c8c916a33c6698614631c6b8bf16615c2788317a2d4568cf1be32c2ec658cf2846a85f9b23349316e0bf2e46f8d717630c708c91820b22343d89132c6c8648c32cc3047098e2dcab)
(br 111
(k 8 30 0x698af0931863a4a10e325c3a8590fe1c6438d514e2c4204531a12444f86307a15a2fc438a7152274579b60d51626d8c9186274718950be3a46b0e9122418599b2162284b90c91aa38c208b90bf3646b8a70d72cc749160762f45a8bf1d22e4a50c51b6324748548b330c3f87491636430cb90a52fc3a4b10bd38c7b05995a1ec2ccc51922a42e8e31d21b4bb0a116a2c46c8811a63a46b8bb2ac17c4b8b116a2342c4591b61d434cc518624c398628d920436c6c9061b6508b30b12f45d85e9ae6582c85591635c418569122341e8bb1d2638b7)
(br 108
(k 7 22 0x5f34c2a48b0cf09934c748dd1f43745f9421964485088b18c17c509261ec1f4d116a39c304568cb14631c3d8a914e3245e8b31ce4382848716a3044c8c906a2144495612a2cc438a11ba2ac548d118e2245e8b51ce52827ccb0ca3747488d162254308a318e3043d8a717a0ea558a11ce5c84f8ad11a2c42b88717a1ec498891422e45a9c217227c5f8b11a239c5d8a70f2668b7)
(br 105
(k 8 26 0xc70c714a1c4b533a1f46687491e11e458c50e92ac3a47b0a61ce1b62c45782f1064486910e1ec3085f19e30c488c728c33cb30b12f4294bb0890c72944f8731461d45e8bf0fa284578bb0f6164599960d732c588cf0d239c6d8871423a49708b11229c488b10c52ec16c5d9262d4638951ce2f4ad0ad37431c5589518a2cc6e88f15a10a508870438bf32ca51761c65885a8da1c6668589b64c83988512e648488bb12e36c628739561bc1dc7b16227c39c710a133c36c588cd2241f4628b6166308e90a10ea1844087d0b62ecad08f132638dd077234c1)
(br 69
(k 7 23 0x30424c5a9962e4374750cb3a45f8ad18a1963a4718b912a6a85d8c133c3549f0639822ec568e934439cc30af1ce1bcc90cb35c0fe579c20bb344718cb1aa2bc3049f19e1964a86e9ae182708609923145f8c21a239c658e113e354628af28c5b86b8c31d229c7184f18a32c508af1c2324850af1d2374678b712a30c6b8b52a425c708e717e204428c31aa2e4db)
(br 99
(k 7 20 0x5a8659ce19a4989919e19639c6709d2ac32cc109329c32cd70e909d32c3e8c118633cb90b32b40862e4cb0bb19c718930d223c608d715a29c619a21a26e8568b11a238c368b51d232c850cb1ba5e84988d19639c5e8dd0fe2b42d86910a2d4328ab1cc5b8e1)
(k 8 30 0xb307b1061425989314a2f45a85992e0f64f8951721c43e9d213e488578db0d21143a8930fe38c648e11221ec5487130c2bc7194e15e204628a10a627c158750e22e4358851c636c538c323c738d116215e1dc5a86d17a3144b8a71ce2cc548b11c6354a305f9a2384488b111e294418c91c6354990b335c5b99a13a35c678db142384528bf132314334d10da1cc5489f0fe38c6e8670f25d8cb15a0a1334738bd1d233c528599c227c36c738831c61b45985132c25cdd0db14e688678b32a43a4628478b3106708c9172294374ab1961ac6a8d11c609a0d23a8d105a6d8689ce5782688704d32cd48570e22cc4f8dd1d2344528cf0cb0ea708ad14e3247f0771ce294708cf15632429ce91a21d46e9762dcc1)))))))
(br 116
(br 112
(k 6 28 0x5e8c510e3443a8a914632c2bc9d0fa2ec418a10e729413a718750ca2345285f18a608439723242ec8f0e72c42ec8b0bb27c38cb50c130c344d30b116a314b31b6176538b7)
(br 102
(k 8 33 0x182102628550d618a4786506a18a4a85d8af1c4304ad0e320c2c86791217e39c678d52a42a45f8e313424c9114a1ce184d90d52e42fca10ab15224c2a8e7176294cb01b91a09a5f8eb1a42bc5f8bb0e61fcbd08d1962bc728e70812b42585108d21c358b91c617639cbd0cb21438c4d0b31ca5282e8e320c24c598a308a2ec4286b09a20c3d85109621c5e8d21c62f4cf0ab3546f0b314a39c578f20de15e629ba0ce1bc579920e233c970678ee23c5d8e70f23644f85f08619c728eb0e21a46e84d1223542ec2ecbd1923f8890ab234234549461d627cc518e38c7d0bb136354468c5196394d306b12a154578410fa1c4648a917a39c2bccb1c631c6996a10a13e658730ee1543287f0da0ee5e8a90b32ac7385f90e1c44a8e51c6688b7)
(br 91
(k 1 0 0x0)
(br 104
(k 7 21 0x728eb1921666b8728ee176438489aa14a5486b9261ae4a8728b31d62ec690a932c3249d1ce1ce698608d52ac39cc50d70d72f4628871ca4f86286287f304698e50bd28c2f4bb1962a4648e329c34c3f8a11621dc448871523ac3a8bb1aa5f86b8d519239c6984794e2c43e8bd19638cb5)
(br 105
(k 7 19 0x608e70bb354304ab0cf2446b8950ea12a2846b91e1aa3785293e2bc39c5085393e2bc5f8d90bf2ec2ec8b08b18e5c86c8c71a42ec1d4a715e4a85d8cf244ad0d51b239c6b8511122044f8ab15e30c4a90a32c1c4508738d5364658af122254518db2d427c354cf11a26c438b515e32c5f8552c427c2444694e20c3d8cb0d61a42a8608c72fc2b47512a628e5)
(br 90
(k 7 19 0x728419c6578850e5284354d90c31ac38c930e31866289d1521aa4f8b10af0b33645189f0952c42549b0a11843ac730ea23cd70d72e43643acd71ba192538469262a4274c5172658649ce14e354498650fa13c5884591e1264f821ce7274658c3152638db)
(br 98
(k 7 25 0x18e29c3645c93e18e6a8891061ca5f85591e1566086a9462943acbd0cb2444986c9b60de1867299239c5f0aa2c45485786e9d624432c244b334a28c6a9861ca4784f8de1745f86597a1226d8659720ba6085e9621d6648e76a418e5c8639ce30c529c60b1214658a90c66946a8a50b624c568479b23ac738ea08d3ac7186598624c528b10d63544e8e70af27c488c11b61d639c6a8db31c8b)
(br 69
(k 8 26 0xc31ae29c6d8758c133c27cb91061d66a836cbd1a435c5390a186728758d9172658619661ca718678c31824887299219e32cb10d731c29c6a8da1723742f85b1b61e44186a9d61ba6c8419c62ac2ec970c931c2f4d70d51ae2f4890971ae608e214e2ac618c913e2c46b95a15e3ac438791b2106618770bd29c374bb0b20fa294a90c12442e8db15631c568284c735435ce31923f82f46c98232c2e4c71924e8678bd0bb14e30c599b238c6585c8cb1867286c9b617a354eb0dd3249b0c11ae17a658b118638c364619ca17a5c81e4771ae174528a71c6678758d714630cc70c71b22ac31cd7274374374e51d629c5796614e3946e8c33242b4618871b2374718db1726a91a1623046188d19223c4b8a31aa29c5e8a91362bce7)
(br 62
(k 8 26 0x9f0dd2342f4d91821ac3b8910bb3547386a98e0fe31cbf0ab2242f4568d9182354810bf1962f45b0a51aa4e8568bd35c2f4639a923c374608a51ec35c5f8cb182418468eb3242845e8eb0a13046c8c911e39c9b0710553ac468c71b235c4f8ad097304528ea1d63944e85d94232c608d92e4394608d919e31c478e710635ca90a71aa36433ca50e520c6385691e39c3646e9360e5254c91ae6185f8e71ae234528cb15619e4b8c90c716c29cb911e354e3)
(k 8 25 0x18e32c608e708f2e45e84992e2fc2545489e12a2a48308d1a43744a8e52042446085f98e35c758d9224304728bf18e3546d0278bf2a4750d727c3942f4af2141062e4559822fc488e52b41ae4389f1aa214518af17a3949d0d91ca2fc3999912210c4e9760a913e364658e723433cdd0692e43746b90e1523946c8ad24c364364d71ce5e85292e17a35c528a20d66a84e88111225c758e31961826b88715a364598bb1ce4d832cd918e1ae6089f1aa1ae4b86b9223a8658d71aa558de1d63945d8651ae1444b8c13243c8284e51b211a364eb1222e46384d8a52542f4690c720c2346495a1d6364528e325c32c6495618e3ac5d8bd19e2e4d505297a2e45688319e6e8579ce538678d70e738c648a30d219c2b8509aa1ac4286a9d62ec3ac8f0cf3743ac750cf2fc6585d8a92f42a4678bb0d2324608ad3943946787f17a38c4b8c129414e5283c8dd2f46b8a118e354598e7364c3))))))))))
(br 114
(br 111
(br 91
(k 1 0 0x0)
(br 69
(k 6 18 0xe7106162558a112636c5388d14a35c4d8cf0a1192688649ba2cc1625f8d10ea2445389f19236c4689b166708294bd1aa3744d88118629ce30bf18a324cb)
(k 8 29 0x32c6785d95a2f44a8d71aa1127085e91e2fc52859962344344c90c331421c619722f823c538be24c4d82516632c628db08230c198270f6218dd09a27c5587d0d519e2ec6486798611e6286497a19230c688a52641b6678ab0b2094478a513e314430ab1c25f8678db176598558db18a2645996213e30cb90ab37430c659ae16a36c588990f2132688bd1ba324134588c921c5c85891e3144fb32d48648e117e234738c30b12ac4a8dd08f13e598658c918635c4f8d11c21943e8861922f4a71bd36c7509b196314568e71b62ec528dd1562e4a10851262bc4c89b11e234438dd0bf14a4a8a70ee0ab2445d9722c44f8ad38c2b45f8719862e4508db1ba2cc588c51c2344648fe1322e43f87b16236c5587194a27c4d8a119e29c6582e4e134432cc91ba31473)))
(br 91
(k 1 0 0x0)
(br 106
(k 7 24 0x7f1ae2e422c710e329c27cab07f2fc14e3f93a1062846b9220e22647307114e364650ab1c635c870db1b22944d07d1b638c790a72ec2acc90ab15e38c608d910233c5d8c92342ac528730ee3345c8af08b18c488c90cf26432c8708d2ec470ab08d32c6d8d9172324b50ab19e35ca909f14235c5786099e32c18cab0ab17e4a85e9b631c2ac6d89527438c6b8bb1621bc870af29c9b0a519e15e658bb19268830493156708eb)
(br 101
(k 8 30 0xcd18a2a42e8d90ae1341663f8a730c39ccf0cf20439c8b0c31b45f87394614e2cc6d8fa19e4d8608bf1b63a86d9ae1b63524e90e2ec2fc6d95e18233c6f0cf17e2ec398c714e21c6b899112508548b51b61c44886d14226c438791b215c668c11ae31c5d91a0de1425f8671662bc6b8c11b229c668c710e528178910e72344389514229c518a516a2746286f0a135c578d92ac18652851176194498951823144c9c615238c59850936304438890b31f41e4810c31043a84389b2442246507b1542246b9b6314bd07b0912745285298614c348bf11638c21cc109112a5585097a0b330c8d04685f17e399ce648eb)
(br 76
(k 8 21 0x1c2324678c5152374598d917a33428c5d8c139c1463044f9ba3845d9b61662c4628e117633c569160e7314638a51a23245e8398c7234304cd0a311a6798618236c6e88b0a22743e8ad1a224c428a30c1146618cd35c2b42f4dd38c31c5189b0c72f43f88f13e31428cc907098e0944f87f17a36c6b93a1366e8911c61ae23c4f8dd30466972186304378a113e36c5889b2d4344618db04a24c5c8d738609e569b70c224435ce10ad2d436c8f16219e548cd1b2578eb)
(br 96
(k 8 25 0xc51c63ac5f8a10e318a468a508d33c4a89f0d60c91c6399521423749b0cf1d64484d8e318a488558bd1ce244758a93843847397214a688758bd35c2b4384931a2254b30b113e20c629b617a12a738db1521cc5d8e117235c678eb1a26185e8dd1ce34436c9f0eb3145c8bf19e2cc7181d4c71c62844f8d117a498234933841f45488d09b384758db0c63446282fce717a478688e127c384688ad2cc691923f8b50738c31c6254688a11ae2cc1e4ad17a27d9919e36cd9)
(k 8 25 0xdb06916a234b30fe1646c88b1562045d8d114a28422c688bd1ba36cb106b0db2f4b90559862ec598af19a2044789f35c172618db18a0d2668d914227ce10d71ba3645a8c538c7595a3243a87b0a11d61c6638b11b22e436c5d9c21b62e46e8d71763186c952116172638d70be224718a51d65f83f8eb0b1364738e11bc3746b8db18e3ac598bb27c36c6b92a1ce2f46b85d12a27c6d85d9c24e83d8ab0dd38c738a71c22cc5d8eb3242ec3e8e11d6628648c50a92cc5d8db0fa3accf0e115622c5d88114a31c2546285f1726483c88d14e2bcdb19e3acc30619c2324578e7152162678708e71fc4487394e23c598eb06f1c24f865344a3)))))))
(br 112
(br 109
(k 6 19 0xdd06e99612e5199a3245c8669521f46789f11e21c5e823c4b99a2f46e8b32b42b4699322fc22429c8f13a21c5486c8d1196334970a91fc418930ad20421c7d0bf2ac2b4b337c6b8b7)
(br 104
(k 6 23 0xab13a39c1f4bd1361c4618730bb33c35c8f0df2445887394619a5a86694a38c6e82ac4e8c91b4718a919e374ad05d8b11ae174df17e264668e32242bcb30429762d4718c31ae39c3a89b14a24c519721566a8c5)
(br 94
(k 7 20 0x2bc6f8d50bf24c2fcb90fa324324a70c932c21c5f8f21422fc569222ec2bc6c98a182284568e31b2478698eb0fa1a6448c11b212e304bb16a38c578c527c14e658e337437c698bb0de32ccd0d515a2fc718bb18a32c5c9861be738b7)
(br 89
(k 6 18 0x374698d918621c558c90c529c7386c99e13e324278a910e24c508651862ac3c8cf1ce658364791a62ec568b537c16a32c9f15a39c6989314e6a833ca118a374738df156588b7)
(br 84
(k 6 22 0xcb05099232cdf1563ac458d510a19e588dd1ce1363acad10e38c374b90cb0e73046f8dd2ec334a30672d42b46f8af1462045a8b12fc6b8b7)
(br 79
(k 6 18 0x32c558d713a29c5886f96a1563e88714638c5d85a97e1a62c429cb510e2fc7195a3742c42846b85f364678bf1222d46e98a1962ac6e8c5142648b7)
(br 69
(k 7 25 0x18239c5085b11e3545887395e2d42a8850b137c758a314e324314cb0df19635c6a90e1962c4758bb11e25c6b8d51ce6c85d9a617e18a6b8df14e32c738d31923d8588bb1022bc478df1ce274538d733c33cdd0d70d524c4e8d9176214698e71ba718b7)
(k 8 23 0x970d935c588510e25788f17e2dc2c45f9261b224c5b8dd13a1a4659760af162678b708e32c5d90a15a7386c893314618b51460de2e43d8890e20c52fc930b525c24c5b9460da2dc790e720c2bc6990a21c4686c9aa1ce2e45b889294354568cf29c34cdd38c24c568718cb17e3041bcaf162354c50b13746f86e91e14673829cad18a1ec3e8c318217c468bb11e24c5f8dd196678568e71ba438b71dc106568c31720946e8679762dc5a8c53242fc578dd19e39c910e317e1b25a8b11761cc3e8d518239c5b8dd2ac25c334af14e324518d70a5304334910bb18a2986b91e15e5f833c6195e1bc6b8d514223cad0c515a5a85690e0fe738dd0c519e22433cad10e2943e8619ce374e30bb17e37c6b9562dc81))))))))
(br 110
(br 117
(k 7 28 0x29c6d8d10d20ac128910a71b6345a914a1aa568390bd0bd3446d8a71863a8698a31be25c4586f0f22cc7708b17e2ac6f8b313627c228539964085791e14e32c698bf0f23445989b11e27c5f0af20c20c6d8ba18e2bc890bd18e2cc5790a036508688c71425c85589111e20cc505595a32c618a118a294d907913218a6f8af1120fe518a50df25c5c8ad17e3646d9621423646288514a2443f95218636c32cb30da1f444861182196508c5172668b7)
(br 108
(k 6 26 0x38c588418c7186314df0ab1c63d8698c21be258618c50f64b84a90a18e4387197e17e448428992a42743c86111234cad0c31f437c8f0cb1ae38c5f88f1c42c42c4df152408b50ab2842c4b90e317e518294e32f4608e7)
(k 8 33 0x166718bf19e25c6b88f16e284569a616e19cc70cb18e30c628b309f2e4224d70d32b42e462942116648b737c39c224688c91726f8c51b638c5b8d32741646d8310aa25c3d89f0ae254528cf0cb38c6a8b714e1a65a9461662e4518b50aa22c5b8bd18e54832ccf13a2ac37cc51522845686594e18434c910d328c5e8bf1b639c5b95e0df1c61e4338810d22accb13a2d45686f9a225c4c8b91aa314548b31ce36c5f8cf16e20c328d717a28cb10618ab13a35c568c915e2c45c9ce2dcc10b11be31c6b89f19230c324ad0e72a4528b71721ce5e8c519e2cc6d8e30e7214578a31fc1c6538528e32cc38c6d8ee0df2cc810c31ce38c8f0e31ae648b90e32bc37c598e327c214cf0e328c5f83398e2dccd)))
(br 108
(k 8 25 0xc913215c5e8d119a17c208d516e2cc658c310e33c508b907719635c528a713e2ac598b115a2e42e4cf17a38c314509a22dcdf27438c38c9b1261c4628cd19e35c5b8db0a217c618a10fa2e4528668c517a33c1f4b910e1026184d8c63246d8bf15613e5685f8d719e4c8679a22dceb19c06f3546d8d716e24c36c8f19e16e5585e8a716e4f84c9627586a8b717e1fc6b8bd18e2546d98634410e558b91422044689f14e3245284f9ae2f45b8508d1172589be0cb37c5b83e8b72fc37c5b8cb1c43b85b98a36c2dcd514e31ce30bf2d4790619d63145f8a716e1d6678758bf2f44782dceb36c36cad0b72ac6882fcbd14a2cc588569361024c85e9a224c6a8831b61b65586d94e2dc3145b93e106679be17e32c568569be12e448510df2ac408b10d724c688a71b6354e322c3545b8b51862845588917237cc10a511a354478bf0be2dc618bd17233c568a11b6698e7)
(br 106
(br 117
(k 7 20 0x24c24c9f14e1be588738da0fe4683885a9ae29c4391218e3b8608b12542ac1bcc724435c750c72b42843e8ad1a639c538489325e8738d706e25c658b514a11a458ad18e214489520e25d8638c912a29c59853976688588af1662ac6b8c9122162538bb31418e568bb1961bcc30a1162244408991761965e8850f2668b7)
(br 99
(k 4 11 0x1421426b8c918a2245f84f14a2c4668bd)
(br 102
(k 4 15 0x2ec6988916e35c678b514a37c5989f18636c5f8e3)
(br 66
(k 7 20 0x6985f8539660f2628b937c1e4770be1665a8cb12608334ce30b917e39c2c84112632c3c89d2ec2c45d8cb1b65e86f8e3196284cf06d96a68838cbb1722fc3286f19234c688a114a32c449861fc15e33c5e88d37ca90619c6284688b517232c678db1ce2c4d708914e2f4628930ca1dc2f8cf116192718d11762d46b84f19630c6d)
(k 8 34 0x1a62546d8c517a1225d8488950b60ec628db09a13c3386d16620c458790e61e8d10bd1a436c688b925c438810af324e713a0d12fc4a8cf1721ce5785d8f212a4385d906184648c31362cc468db30439cd709110e10621c36c8d16e29c369821963e8bb0c12f4648cf15a7181cce72c44f8a109315e33c408a71c616c2c4bd172284688d71921923149f0d318434c5e9761a63144487d11a36c7189f14e35c508408d73440f4509724583c8d313e344718831262f46b85c94226c648cf2443442fcb11a629c468c91ae30c30cbd13e38c9d37c304558af1c62f45886f0952e46b8cb0d722c17c9b0611ac3145886f18632c6b8e61c62ec5e8cb1ae2249f12233c5b8ad2a427c438d719234c658b117e1b45b8ad12e36cb50771ce2843788d1721e4598b719e35c4b87388b0c61ac4187112627c4d88d16633c6d8df304182738e632c39caf0c227422c6088115e2746d9c63247f)))))
(br 104
(br 115
(k 6 22 0x1962ac5f85f0de33c578a7166244648b910a2f45088b11e17e2945e8b90d62a4658990bd3342948f0bd29c22cc9142518478498991725f8d714e3345e9820c124cc507f19a588b7)
(k 8 28 0x31c31c628b717a698751ae1c65685e89515a6086b8b70d22b4639622fc5d8990fe334508a90a714218c438730b934c5d8990c726c32c8911e11e5a8d71c61161725f8a116a32c718c51765e86b8bf24c17c448cd1022b4db0cd11231c6d8e327c5b84f89b1726785787313a244254d70e32d42ec9f0af2e43f88119a13e6584e98e0e63a84c94e2dcab37c12a29cc119e31c4382f4af37c37c36cbd26424c6d03c8a72f4528590de34c8b05197a2985c8df17c264518ee1be558519661be4786f84a9c633c5f8c91b65a85e891192628a90579be2f45b0608df2f4598268b25085e97614a6181ac7189b192294af17631cad04985f1362e42685d0f65786f992224204990c927c28cb30bd21c368c711e066678b50af1a6528a10de15a618698b62a48509f10a28c56865334eb))
(br 102
(k 8 32 0x132186548d711234c4d8af14e0ab29c950b2174438c90b133c324a30c12ec0f26591a1a61766097a2dce71b62fc5282cc738c319235c284bd1962dc5f85e972698598e719635c5c8bf18acc85508d1ce32c6b8cf14a1a44c8b7172324408bf17a254431221ce12a6d8cf1921565c8c313221c6b8698c33145f8b71e4df07714636c4a8911662dc5686793214239c348b720424c9f07915a428678db2f42cc5d8710f635c739960ce3043888119635c478ab1765f829ccb182314368338fe2145d8ad0cb264b10bb32436cc33ac19630c6731c2a4608af0ae10c4888517628c6288112a29c5c85d97a2b430ccf0a623c4f8b70f21145f8b3156294648db1a64e8e3)
(br 100
(k 8 28 0x2e45b88731cbd1062042b4548b71a6428ab0a3314539c626450817cc504d36c6786d8ca17a32c910db2644386795a1b64186297e0cb33c9b03a9b6548368cf2ec2e4538d31364786d89d30c0ea274db10a2445289f11614a628b51861165c8bb11e1b63c8bf0da3e82f8c514a1045687717250821cdb0c33143d90235c2e46d8d731c5b9be17a2845c89916e314428d718e34c9506f97a25c4f8bf0a31ae21c36cb12bc36c8f1560e331435cdb0ee2546389b1322fc8508b2a46585e9762dceb0759a636c3a8a70f6284618b715a33cb30bd0699d636cad09b2042f45f0bd29c398568de1ec32c8d0cb2443aca30c12a42c46d95e1462c4538c10b1294830ad16a2bc468a50c2338568279b62c4238650f632c850c136a2cc658db1d63e80d626cad34c57865196678bf0eb1824c87598a2dce7)
(br 98
(k 8 30 0xcb2e44b9c6294588810fe2fc3c831ce312e27c408b124c2e47719e1c66b8304519c65a8ad11e1f44286b86f16625c408a52f46185f1422bc4882cc7919612e678a10b319e568bf18e1865d80f2599866d85d8bf142528658bb2241426596215e24c5f8cb14a3e825ccb27c2244085094a6b9be16636c5f89709635c2987511e1223c88b1422c42d8bb11a16238c548a131c558658db1521dc5e8a11862cc3d87f17625c4c8ce2bc1325d8ab15a2bcc139c538678478df35c35832867962518678be182538459a61165686395630c24c478cf38c38c770e31be4b8608a72a437c568e32f4244698e32cc38cbb0c31c639c6385b0a30e26987195629c5490a758b7)
(br 96
(k 8 30 0xdb1862f4528719961b6638bb19e2b4508ab11235c6f85483296229c3d87115a38c698d70d71a637ca50d328438c8f0e32bc5587196a176254718ad11e25c5397a09132c5f8ab1862245e8b131ce70e716234c5e8b511a17e2d4144c715a2f46d85e8b530ce30bd196448719761766b8df1d45b8638498c739c368bf11a17a568a9156284458b911217e658db0a12cc5b87397633c6f8fa1be35c2385733a0fc2688f0e22343b87b15e36c498691720d21545f8d333c2346f07728437ca70e32cc33c7d0d70d329ce70d719e284a50df19e36c7397a2ac2b46d9862dceb)
(br 117
(br 84
(k 5 20 0x1722f43188316639c228e315621c638db14a214478df1322b46b8b7)
(br 66
(k 6 18 0x718ad13637c638568df2e431c870638bf2f4710cf1be4785f8df1322d85c9ce1ae33c6394218e598b716a16e38c598c7294618cb)
(k 8 27 0x658a70cb21c234db0cb33c6b8e31a6294234a30a11ce568116738ea2945693615a4986f93e0d7234b30af17e12a38ca30e72b44f89309f18e37c4d8d332c37c22ccb1fc32c6789f29c1f4509661ce2bc5f8450821f43884c95a6d97a2dc618ab0b119e2643b8c30b21bc478df1ae28c598e314e2445288708b2f45589f16e36c36c7195a0e706932ccf0ba26c4987714e2f4718ab13e2dc568db14a3396a1c6186638d716a2ac6d8e70cf174538a30db19e32c9f0c709935c738e31b62ac698a31764a8678e71b628c5d8ab1c63b85184f86f19e658589be2b4578e32f45b9721a62b436c698cb12637c7197a18e36c711761423785690617a2f86d8d31dc34c891662dc28c6d8cb1061a4598b72d433c6d8b10f234c5b8a523439c8f0cb19e37c36ce716a29c518bb16e5c85c95630c6d)))
(br 115
(k 8 26 0xd317a0db31ca30d321c2e4509be18e32c6f8f21be17a4494a1a6274618930f21b43e8951ae2786f8b714438c5d92e18e34c244df16e348698df2045582f4d31be5685d8ad1be5486795e1be588698ce8df19e34c5286d1462fccb0a338c568a11722a46d8d716e25cb505c9a61a6568b716237c5d8cb18e4285a85999610c2a88517e1c6638c30c72b434ca10c216431cdb15625c5d8b116e2bc548df22c2e45685e9b629458845952136428cb16e35c750c715a1166f8fe1a638c658811522c46f94e1be2ec83)
(br 109
(k 2 3 0x18e5c8ad)
(br 88
(k 5 25 0x8d32c1c64a97e1fc3285c97623c528931562845489f14e2045a8c716635c4d8a316e1a4418cf)
(k 8 28 0xad0cb2643787713a2a4478a716e28c4b8af16a1744189518618617a32c4897e1bc2fc930ea20c4d89f15629438cb51522bc2f45f8cb0ea2446916e6f8810b52841c65c8b71461d4638830d22d4d309512e2fc508b533c17e6f89913628c538b31762e42745389716e1a43b9962046986f99e6c42f8ad06231c3686710627824c2c9c6204508cb14617a3486f8d61c6428670bd2bc418b516e23c678750379c634c4789b12e1d44e8a319e2d4ad35c0cb2fc4789738c38c5f8ad34c2fc7b14213c558b70d333c37cb50bd18e61837ce31a623c678c70ea244d7106328132698ab15a26c348a51522d46189d0cb18e34c4d83711e35c5a8a319e2a42e91618e208b3102718fa1be116274618af1522845a8a70ce1be3f8a32f45d88f0e331c37c7d0cb204678d30b62dc7105a89913a17c348650e332c35c3f86928438cad11e27c4b83895e2045c8d314629c6786716e2ec3e8c72f479))))))))))))))))),
(br 109
(br 117
(k 7 23 0x17e3746788f14a2344f833c688e72f418cdd0e6518c318e11e39c4c8b11922845f95a15e3446e8e719e31c208bd10a1bc438b31d229c6987f1dc3a4d719a12a2344e8dd19a2b4648bd0fa2ac618b130423c5f8e91ae28c598cd1ce31c5396e17e13e568b30f628c4388b1d2344678a11566f8ed)
(br 115
(k 7 30 0x7319c5589b14a17c2199910220c31c8b12e0bc3a89d10e16c3c87f1462bc468890549962f45985e91214a538628bd13a468af12e2445889f1767283c8d50bd2a44a8c918e27c3e9a61aa5b8519420a53145585d0fe21c538d51961ac4688f13a27c398891422c45f9be1a6688d7)
(br 114
(k 7 29 0x608d91862b45c8619461823d86b8479b25484e88d14c2745c8ad20c30c659121964c8234ab0c33646d0cb1d42e4618351ae1d4668c722c304618690ee35c288b718e4a86699e18633c910d729c32cdf0a92cc364a50971561941d8df16629c9f0418d72e43c8e116e234658df2145d82e4852c438c6b8cb17211a568910431864b84b966364af0b915e2dc5189118a2c430ca714a2cc7097a17a15e2f44194629c4e8b31022b4dd)
(br 113
(k 5 19 0x608ed17e3646a8c313e35c5289b0c317e384c70ad09d31c830cb10a538b10ed33c35ca30bb2ac6e8b3)
(br 111
(k 7 21 0x234d91c223c688c51a63b4588b314e15a3142943c96638453887152234851462ec558588698bb0e6648ed15a28c6c88716e15a628629aa5085697e30c0f2678d11b2578548b1146284618b31da20c25ccd067314558c719e658e9)
(k 8 31 0x6a8af0af1cc32c850cd2a44382bced0ab384748992dc2dc890e11da1dc4c88130c5686687096e354448e913c334cf0d52444f88b176274518214b91a217c3d87699a25c518688f21da4c8768af234418559122c4568d713a2546e85c8419ae2c4e90971ae3344e8dd32c648c33041ba6097e15e25c3e88b16e2946489f18626c6e8e131c22c578e11da224688b710e274a70e91c2156668910e928c688d515a19a4d8890ca1964b85489a0d516e668f218e618bf1321c23a4c9176304670224ed15e669661da2ac678bd19a20c2f4890cf154214d518637418c768ea1d2358578a125c12e33c2188365c618891ba28c3d88519a4d86a89a31c598749c20cf3a46a8b71ba30c638f2344649a611e25c698cd19226c568a119611e7085699e2346189f1a22fcd9))))))
(br 117
(br 116
(k 8 20 0x2dca50d9354418c11a624c648b11ae1ae24c6e87f29c3643c89d32c2b4668dd14e2846597611a22c5d8b718234c4489d1ae2c46c8cb2bc3445697e0f23644983793a23c6884b90219a20c4b8871ac264911762c4618a704792e2dc2f8b11862ac4c8d714e2ec670d72fc30c498bb14e5796614e156578bf1061ba4688b1322a4658a11622e44e8a51925e85a8ad15e2144888118a1bc354a709318c2aca90ab1f45b8c317e2ecc70a10711a25e86714e35c28c8506723c5785f0fe24c25c7b069254638cd16e30ccf)
(br 107
(k 8 25 0xa322c528628ce1a43589f12e21431c2c96a1aa5989d1da18a1c4768e333438c7695a07d27c6284f12e3b4378b30ee106328cb3241c44684598a538538ed2bc314769a612a2ac6a8b519229c4289f1c63b4890b514e3b47193213234c628ed0de29c6797219e34c3187511a2e45b8d515a3246f89930433c3f88d12e34c338531c616a6384a95a2cc6a8598ad17238c991da5884c87b332164498770a32043585f91227c3786109d2144b8498e70ca134408890fa0d45512a2c46588d0cb2e4d9)
(br 100
(k 7 18 0x6f8e31da1c632cbf14a1da4b8668b70aa1c4769661da698768d51be4083e97a15a6385b8b31da32c4b8c71621ec528de0fa1625686b0de2f43d8bf11a224e70c71c634c328a51621ac498e720c27c668ed1ce5c84b85696e3b45e8b90bd37c738a931418e6f8d515a2645f8ed3442dc3e8cb1723445f8df18e3b4bb)
(br 93
(k 8 27 0x18a1b26a86917a2244f8e10df2e46786892a152738408792cc2dc738d532c0f24c8a51663442049f09f2e4508568d50ea2dc8f11216632c708ab24c310950cb354688d917a1aa598e72bc364708df0fe17c5489f0f633c738a10cf2e42b4cb12a1666886f97a18e4386c8d10de2e4678cb1c237caf1dc1cc618b718a2cc488891721b45494e1c25f85e8d9156314619c61862b44f8a717239c328cf0fa1bc5b8e317e4e85b8e319e37c658b91ce354a307116e30c6887f1c225c628e3334768dd)
(br 102
(k 7 21 0x5f8831562c419cb51461626186c96e18214e678bd0fa2c4478811aa30c99073186688658d12e42fc688b91624485f86c96e29c408b11a2598ed0c313e2543787d0ab354304a70c6156708a10d91c42ccbd1722c42f4991023449d0338a52dc3a8811823b4c50b714639c628b91ba1ec708b10aa23c6a8238bf1022e44c87716e1bc2d88f12e658831da3f8e3)
(br 79
(k 8 26 0x1866a8479961f4708659c607e3647096e16e30c5687b1dc374910e334c384890e133c1e44797217a738ed0b711224c718910d537c7696613a3b45e9821ce688468b32d453832c6094e2842e8831a62344b8c71b21c229c6985d1fc718cf0fa11a5c86796a182688ed25429c37ce11723645a8689ce1962cc5d0b533c32c338572f416a678df0c6384c10a71b230c7387f1122b4639aa3b46b05e9a63b46184a9723444588f16a3046f8e716e354a30cf11228c6c8a916634c638709c6166688b51da438678e11c629c738dd0c13442dc910ad34c32cbd0cb1ba3285398e3b4bf0cb19e304738c715a1966e89714624423cd50a737c374738bf2d429c6f9723b4b1)
(br 72
(k 7 23 0x6f8e118a18a7389912a2f4518598c31c61dc3a8550762d46384c95a37c348a93442dc5f8b114e31c618da0bf28c738b11c21cc438e30ee2a44c8b734c34cab0bd18a344639ba18a2ac5b8a706931c4c8b50c72c4d506296e354278e1146234739b21a21d44a8b1132364718c72e4768cf)
(br 65
(k 8 21 0x2cc689aa3146c8cb1c617a6f8b509315a314538b51a22945892e1aa3446593215a354c70cb1ba29c6897e0f22c4548c518e1be32cb330c32c6f85a9a21c42946f98a1465387192614a6986898631ccf0599aa37c37ccf0c1314568c31621be638598cf24c354cb39c2bc6a8e70e21a4518739a2146628b51b238c3b8df0a329c8d0c51aa25c3f8a9132364718b514e33c6f9c20df2fc628c10bd354618ad08b31cab09517a33c3188d1622b4152658c3146738dd0cf15e374558ee38c5385898e5c8ed)
(br 95
(k 7 24 0x1c618213a508d933c698e10f21c45783d97a3447685e8b711e25cdd0ed2043846095631c528559be1ba37c5b8e10e23b46898616e598d187515623c5a8c11663646e8ed28c274588951662946f8ed1a2384890dd0b732c578e11be294618ed2b42cc518ad18621ce7)
(br 86
(k 6 25 0xd919615c1a8491ba254588a30fa2046085b95230c738589a623c558588c331c39cb90810b22e46c95e18e0a6529a20ee6f831cb7196264518df162718ed)
(br 58
(k 7 21 0x1ce33c628e31562944c88f08f22c618e11da18a6f83288910e6e8478c12d42f42f4dd18239c6f84598623c1f4618dd204528d32c43143b88f14a2d4618ed1c22c4970e11622d44088b15637cc70e110e5b8609a217a344498ed18e30cd5)
(k 8 28 0x2f46e8d52bc5a8688de23c768c31562dc3646991a15e6f86d15214624c6f91612a2d8628b71aa3b47f0b5274314274951da2ac6899e1460665b81713a2bc6a8ab08e2e8658e319e2dc428a91b215c6985d18a194558629121c46a8ed1a21ec7090e1622dc618df1aa274278ab11e156438ed1523c87705f16a39c5988712618a3c8891322dc2f4631722946e8d50e71ba3545a85e8e733c609623b4304658cf2143b87085e98a2945788b1b20d92f4d50cb19e3f87d0ab374354e70b315e33cb10af34439cb91da304950c11aa29c7387916e30c658718c62c42bcb30b133c769a6338224d514a3641f89905e1f41388f06728c7087b16e0ce1aa2c4bd0ee2dcd30d532c618a90b133c17a658d5152385ad0e12e42c4e70d31fc17a589be3b46892e16223c1787715e14e658871ba24c3086d12e18c6a8ab0df1da2bc558e10c63746a9162dcc7))))))))))))
(br 115
(br 114
(k 7 24 0x25c5f88516a27c5d8bd15a14e2ac4085f13e7085a91a1022143048928c5b84995e1965285196614a2cc6492210a4589d0e12542949b09d14e1665189116e314609a20b3324408599862746f86285396623ccb0df2f4488e10df27c37caf0b31965586594a548498cd0b331c4d8711c2294688c92c423c2fc6289f17c548911a226c498249461d44a8ad182334b9)
(br 111
(k 6 19 0x671223845d8cd2e42948b0ea24c558bf1362b47482cc5c97a20c748cd15a1f44f9a60d3274628e132c2f44098617a3546687d13e294658b518e3a4b10278498f26584998625c4389d1223742aca514e2bca9)
(br 105
(k 8 23 0x14e152658609c6152304558d212a2d4748ba2843b4668af1d4304c319e1da2547f0768cb1266092e1da528638e326c2a4608a714a31c378b53240f62ecb52341d2548648b53b46789b2442a4718cf1da3348b0b7196598638930a133c5b88d112294558af0a53a431c4a9361822ac679221d23b48b2b42bc678a911a15256895186294b906692a2cc468598f224c2f84315a166679aa0a1192518b31722542e4309aa136458a91860d6608d72f43046687d05f1fc4689f0f214a498668bd2e427c3f98e2bcd1)
(br 89
(k 6 27 0x16a344708750b11c21548d0e11a24e87315228c618ed0c51c24185b9ba1d223c6895e1c219ccb08b0ea19cc90cf1ba3844d87710e5d98e16e30c4886b0ce28c7689d176314708cb1a22bc970f229c6b8d517a2245c89f)
(br 93
(k 7 25 0x1ae182448a11c614e708a313e374254b90e33143a4930e935438c5e93613a284bf04f9826586a8b9184528519da1822e4768c50a113a668e31ba4884f8cb1aa2846e8611363c8254c119635c6e8912a4678b511a15238c748cb18a384c7)
(br 99
(k 8 24 0x6485b8c91821924188d0439824584d9021822d8609261ec304a913e718609a21264a8718e61a25886095638413a548c11c63147089b32c2dc708c907f15e1ac409621164286689d1c23b8498fa0d61d4428870fa22c4e91a2fc314659561964b8cf08d1922c45587d19e2544895a748294811c61a2608719da374428970c92b4294af1d22ac468cb0c11da344428a52a4a30a312616a4d85f15632c324a90931965883e88b1d419ccd0cb18a26c530e33b426c658e91ec3a4950c9374304d10628ce28c7307f16224c2a4c9136234668731ba3b465906384690ad10615e23ce90d63346489d1ba38c304bd136384c3)
(k 8 30 0x13e3145a86d12e1625585d0f6214578cf0cb19e748bd14e354354870cf244344b70e92246183c9921d2508e333418a2c47488719e2ac5c8bd142344538d71c6668af122278688ed112374678d7142274718a90f22b46a8a528c458bf0a719619a628e10e90ab29cb10973b42bc950951ac2acb70cb1c2718718e915e3d87488f1620fc558e31126186684b94e5e8718e11d22f49d0e92d430c5e8ab1c238c438b513e3a4628a11923f8508c918a5f86487092617e7192210630c748b735c29c558b105132c438911923745b8659da1d25a85e9ae2fc3849f18a398448c93541ac658498ea2a4628650fa3a46b8bd14268835cbd16e24c428b10ee1ae7088719213a5f85798a18a5586b95a14e7185e8d730c668548a71a235cdd0b7156769161a21da668811962d4748c90c920c24c9f0cb2b42f49d17e1527185e98635c6a9466088d)))))))
(br 113
(br 112
(k 7 19 0x10a1644c8671121fc748bb17a2cc4d96e0fe33c568af11a18a5d8631aa2a45e87513a6085293e1aa6c8ab0cf15e2844f89b1ba3446a8ab166174448871b235c7491e1ae354598ab11e2fc5a84929c354678d717e2cc448a715627cc3)
(br 105
(k 8 25 0x1ca658bf16e1aa5a8628e5214314448c616e27c830711b25986a8b725422438891196354a30e529c3746a8d92bc3b45583b9ba394538af2a41c4628cb1763a83899e31c33c768930dd32c6f8a71b2508628628d51ba518a51362ec6f8c722c264d70519da2d4729621da2dc214cf0d52546f98218a1aa5589f08d2dc2dcbb18e28c2dcd71ca22cc908717e18c2f82915e2cc5488512a10a558b114a154638e51ae324b906b96e284458910a52bc6f8b90d22cc3a8c1196374d1)
(br 108
(k 7 24 0x6e8850da224328551021e432c691361462acc909f1cc26cbb0dd0a9324870649361cc468c1122378558c51ca5285b8fa1be2eca116607d1322ac5496e3745296a16a4a8648a531c2b46f8b70b7264608dd1961562b85b8ce1cc1ba729462043145b8812cc5d8324b72c42f4c70c72845a97e1be14a518b70ee1cc274b10a12142dc638c527c2dcbb11a254d7)
(br 99
(k 7 21 0x8515235c5c84f97a26c3a4930d71d23d86494a28c598648912dc6586f0d716e3a41f8a30d630caf0ad33c6886b8bd0de6282f49b1d22442f47d1923445983e99e0ce398af14a5085389b15a13c2b4af0b6192688748de1a24087d176284528a918a5a8748c51222046088b0b9324324bb16a3b4bf)
(br 96
(k 7 24 0x46883172284af0f6186728b113a0aa6785094e2dc628618b115a17c5087b11a3b44c8e50a1354678c52d40fa5a9460cf1425383b17a1544e85d0f22342f84f1aa2dc4289117626c16e5894611e6188b3242b41dc5888b33c628b915e5f8df)
(br 103
(k 4 11 0x1561be6e86d18635c438c9142254588bf)
(br 63
(k 7 21 0x5496e17a6f8d51961be4d86a9463242f43d8c51965f84d8a335c2e4558c93b430c6b8c51aa1dc394891022a45386d1924586e8d50ba154458c927424c7296a17e30c648b51ae7486b94217a28c768c91862944e8833442fc5b8d11aa274648e910a488728e90e53546b8dd16a3b4508d12bc32c6f8870c61bc2e48111a35c5a8ed1423446489118a3986a8b90a23a46488503e1cc488dd1162bcbb)
(k 8 25 0x3746885297a2cc5a86a8cb2e432c851d21ba5b8658fa1662dcd705d0ee2d45c8498ca1724087b1361f45b8d70b63a4659861721ae2dc891961ec438a71d23b4518b52fcdf0b70d72f44f8ad132254438b90bd3742bcd508b324264cb18a15e2f44c8d72a42f46f8a31ae1e49b0cb15e16c648590a62544998617a2a45185c92632c670af1862a4568c50fa5a828ccb1aa2c46b8dd1924082fc5c97a2c4648ab1ba29c3e881274374618df1aa2f45c8d70c60f2388af11a29c598b716232c850df16e3545c8bd0be21c468850bf3242fcb10c32a44a8dd15a489ca0c31922e45f8d716615635c6314e728468569ae2fcdf0852d4768a1122374bb0729863b4468a3176264508e90e514637cdd0af2e43946f9aa15e688458810ea2c4688a31766b8659921862ec6492210629c518ad1223746486d1da21c2d8a11662e46b8bb2a430c688bb0da2547488b1222a46496a31473))))))))
(br 111
(br 116
(k 1 0 0x0)
(br 105
(k 8 30 0x1923d85f98a0da1ec9713218c468a70b31dc2847509f2b45b8d10a50e527c3b8d116e3c8598551ae3883d8b316e418328af1bc2dc6b0bf18a3f82eca51ca22c768fa0c51923342e89915e5e8d11ca5c85c8e521c1944285f30c4d8728d11866e83b43e94a1ba4b89b17e394538d718621c5b8e11a2498508bb13e20c568648de2dc5f86b10e3142c4b91861126e85c9a2398658ed1ca374ab0711926785284c89117625cb910e2fc2c4af1c22344189314e374d5)
(br 101
(k 8 25 0x5f0d930c7288909d384398a71da1f45289f05f2ac0ca294330e621c3f87d1026782f8d12d424c2f8b93141722f9620be2bc499ba1922f45a86317e2942f8ab0b5374638ed0872c43748d08715e5c84998a08d2bc528b61263987f0c313e2ac4987d19e3b42b86f0b61cc5785f18a29c6887f25c35c688dd162384891240aa162528b517a30c72b2611c498c71e4314548369622f4528ab1ae384768ea1623245e8d70f226c468639720ce628a516a162768708d11da5785e8a51723b4bb284162508bd1c22fc3b8d112e2e4628dd18628ccd)
(br 97
(k 7 21 0x32423c9315217c4b8830e512218c4f9661b25b86e9761d42ec6b8dd16a4286c95e1ae378ed0c515235cbd0ed18a668388b30ee2dc338af0e61f43149916a5f86b8af1b25583e8c708b374599620bd3946284890a324768b11b231c338cf13e2ecb90c519e2ec6e87318e2c4238ab1722bcad)
(br 93
(k 7 21 0xb3384648d111a3542847b0d70de478688c921c354708c91fc384648a12e43442d8ad1ae498628c93b42cc324b91ac394284769921ac338711a23e83445c8b319e3548b244354ab0ab1a22e47697e166344568b91c22dc5598e17a518dd)
(br 85
(k 6 23 0x15e2f4154d910a1b2328449421aa6686692e1aa5183298e19a4d8810893942446696e1726787085c85b15e6a8ed27c3b47d0ea1b2568639ba15e5a85c8dd2a4394d7)
(br 77
(k 6 18 0x768649ba384598324cf2a433c990fe1265385696216e4486795e1b26b8e50d92fc5a82c4a10bf24c708b719e364d10638673b4678e11a228ccd0a116e2ccc5)
(k 8 24 0x651aa1cc1e87b09d35c5b8a511a2a4d914e1ae5084f8b923c2a46b0289162c43587b1ca2443a82b0fe154538b725c20c810d133c172688d70e61ac5489d06e19c568751ba14c5a8a510a3b44695e0a919a5385799e14c468d70c927c2e44f8cf1ae3348b0ad17231820ccf17420c364af1c4284578bd1ac15a5797e2d415cb7384384c70bf0a13547689f0e115a678b51523742fc2a46b314354528751da29c4b8678ce2f45f8529626684f9ae598294bf1a21722841185f0ea2dc4f9921663b48f0b31a24e86c9ba17a6786496a1421b26e8ed2c411666cc918a294768bf31c4b8508b735c6a8cd28c2646881ccbf1da18e538830e22042fcbd0bf23c4884b98a6486c9aa1ae54822cc90bf1eca50d12bc2443d96a33c6e86c8d72cc2d46b8b31a22fc5b9c2122284388bf079324708a333493))))))))
(br 107
(br 116
(k 7 25 0x304618a30ed2bc3386091a1da4084a9361924485795621c4785a93a15e18e5a8d510e2ac6e84f11e2746791613a5c87692613a146338fa16a2344d8c32cc26c5a85198624cd90d92642d4b70419826884e8c314e11c4a8ad0f62ac4594a2fc25c4a8ad1a22644d8c10d92e42345c9562dcd3)
(br 105
(k 5 16 0x1ba3445e8c716a324328af16628c5589f0e13642ac368c71ba25c4285b1861cc5d8c93b45c8e5)
(k 8 27 0x598ce22c4b8dd13e2ac5a88d1c20c32f45984c8ad32ce50cd0c928c598ab1863544582f1363449307699a3945e86492619a458768c1124394ab16a2d832ce525432c598cd1a23146e8ed0d5182518669621da648768c21da5b8ab1c22d4730cb18228c6286511a1b44c9a30c137432c970e52542c45286d24c4585d1920b9304e108b1cc508cd16e6c8568b10ea1ac518cd0d92d4768608e1102374358871723641325c94632ce52142c4598c309b0cf2b46a9ca22c6485196a1ca538a117a3345b93a19e132384e51720ec498a31662f4338a10cb3b4234708cd2ac3b4b70cb1aa334608e118a2845b8831563889d1b25786188519e0e53046c8770772743488b18a2fc498d116a708678f61ca518b30ca2dc264709da1ca3b4950e12ac1822e4e5354394bd142374bb0a71723446e8970e508119c578d10ba25c429da14a4586690614a5d8b5136314508d91c2324c7)))
(br 105
(br 114
(k 1 0 0x0)
(br 92
(k 5 20 0x42893354508a319a31c6587f17e2b43a4d91862f4648d1166224578dd)
(br 99
(k 6 18 0xc1162354558c316e284254438579da32c5f8a119e1964b83087329c2d4b71867486e8b12f4374b31a227c708c9)
(br 103
(k 7 20 0xad3b45d8e10933a43785894e22c648748a5087324708a30e93346c89f2841b47495e1422a45f8ee126628568ed2cc294748ed0ee1bc458c51cc214ab0a11822145785286a9d23b4931663142bc6f0a1324559361c26e8324c12f4304b5)
(br 85
(k 6 27 0x1aa17c2a891182164378a30da2c4658a50f218c3e89f16a0e917c2c89112a29c4584a97630ced0cb284284c915218a284bd0ed1466e86a99a2dc568b3)
(br 57
(k 7 24 0x618af0821443d8d912e2dc6888d182334628cb17e2f4598dd09715e29c6c84a9661d2438dd1a2708538fa3242fc1ec9710e1bc4689114e3246086e8c12ec164498fe1ac3a49507b14c22cc30a12f4669da16a3346e89719214e32cd517a2dc628b31dc1da2bcad18a214618d119a2dc9f)
(k 8 31 0x5b94a14a31432c930a527c2947b0a21d42fc9911a224294bd1222142f4a30821fc2d9da18c2f4770ed254194c31920ca538538b11762b427c8d15213e648630d63a4498d917e384214bd1861d26889516e608768768ca3a4669160c92142dcd90cd32c2d87110e2fc3c8de1763143a4d90ad16e2fc2a87b11a25ce11962f4649aa1d23142f86b15a1d45a87b1123844f8a1196194194ed0bd16c3a4628e21aa538a90c61aa3b8d11b25785e8a312226c2449f0ed21c388af18a1b25f8cb0e1134384770ed17a2b4708f2116688cd1862dcdd0a315a294648cb0f218c588b73263543b82dc911aa12a368d91762a4538bf384354b50751426e8659a2334b3)))))))
(br 103
(br 116
(k 7 21 0x1a2196648d51622543487f11628c5e8a11261ca578ad10a2e45483d8570ee1a43f8b707d3246a8bf14a09b1d44e9321522e45e8bb0862fc6109b2cccd14e0ca25c0ee5e99a2bc588b917e3446198216e2a44b8c319a324c7)
(k 8 24 0x6581a4a3324668264af2d43349f0cb15e364970d11365281c4cb24c0fa6c8c91365f86e8c921c106658d113622c6e8ab0b12dc518cd0b72fcb3059156569ca2e453827c589821726c8304cd24c32c9d0c12b415a6c8c119c2c48f02d9265f8668992dc364c90950ce27c588dd1a23245b95215e274a70ea15e274a504f9aa374238c90be29c528c50c62dc4d8bf2cce102a90e2dc4b89b0e119228cc10c9194538951660d928c610d91c23685f9ca0862b46494215a2dc608e5146548750a11ca41832c499b22a46489f14e214558691421cc4596a2943745a8831c21ba5198e7682645a996384608d109d20c17cad11e29c6a8dd1da1da5c856962618568d11b20a53846187b3b42ac710e12cc3b4b50e50933b46c9920ea5c8608689924e8769423346e9761361426e8cd1aa3445888b15e2ecbd))
(br 101
(br 118
(k 7 25 0x384c712a3946c8a305e27c3b83a8951ca0da2945c897182182708728e22483291e24da90e51a4394578fe1c22e4790e51824d83a95a1320a3364b91c22fc2e4ad1262f8136559b22946a96a1822d44b8bf1c2398708a512a5d81e4d91c2264b704a85b92e6c8529ca1ca5f8fa16e16e638c12c4508c3)
(br 88
(k 5 24 0x5798e1543387710224c5f8ab1925a8a91ba1e44486f15a27c538bd146304668d5)
(k 8 29 0x378ad1263342dc9d18a1a24b87513621c6a86884b986314c90d123c24c3b87115a166688a910210c4189b19a3e8164c32fc1bc5f85988d12e26cc31aa2b4ab08d1261e45f8b72f4334578770ce21c3a8d11aa2fc9518e728508c515a1a23a8a719212e4a8ab0bb2f43184b92615a418578fe17a3c85d91e0ea6a85d96e1822bcbf16621ce10651361a24e89909d324274870d11cc378e10692ac26c7297a1ca2d48d09b2043247b0b730c3945a9123145082acc519a18c5086693a1ec598e12bc18c2bc7293a21c3b97e1523443f893176364438b518a2cc570a92e43343e8b50a22e45d8b71862bc6c8c515220c8f0a517e2d44a8e11421a42b85a9662aca70b71722bc7098e748668559b2344598bd1aa31cdd0e51a23142644485915a1e460881152344288ab11e618bd16a284278b919a354a306c9aa31c328cd1463049f)))
(br 99
(k 7 23 0x394374c911e1745d87b14a284588cd186354688d9152314394b716a16e3745c86a94a1b24a88f0d91bc364850d91642dcbd0d92ac5a8558a71a223c5a8b930422c5b87511e20cad0d11b25d9da1ba3446a8d925c176538c90911925a88719a2e4354669da1ca4a84b93a192234518671623b42d8870da1927289d12e1ca5c8cd22c2fc6a98a19a3646288d2dc354648d912e618a90cd0853947d3a41ca498af17a174468d516a2a4508971624f8e1)
(br 97
(k 7 21 0x539aa2e4408770e11726c8668d5304688709662b43288b1460c53645a8b11c2324688bb1aa1825386a95a1b2528830b52dc5989917e748a90cd1c22c43087f1162445a8a31522ec468771022e4559da18a29c5e8bf1da384688b912618a26c648d11da5187487494a2e4498ee1723845e9820a517c6093e1a2598cd0499663646096e17e2dc9d04c8a715e708931463b4448a52b4e5)
(br 95
(k 8 32 0x19a6a80f2528d53b4478e10ea2dc4e8d111a29ce90cd16e5986a9921122bc2988d14e2f46487b12e3545b98a1c234457922172418294d128c2ec950fa2b42f4628ed2ac354b513e19a6e88b1621bc0bb384c515a27c588b510e2ac5b88314629c648d11ba2745098205c8a13544689917628c374b50ae0aa19c7707310e1dc668a32dced0b72ac628bd12223cd90d91aa3a4628559921924e86a8c918a234749121d25986c8629225b84d8f61465386c8b71d2588748d51b23146b0d52d41562e4d53843145c8e12ec1567089f1d23146e83e9b22e4378388d92dc24c668c50de3645187d16c4098212611e708af254e5)
(br 118
(br 91
(k 7 26 0xc91c220c284a507321c2e89f1160e51b2608510ea174358e90f214c4393629c1ccb30c12c4568950d1112364508751922cc538e5194324398af24c3948d0cd1825183a8c937424c608bb0892bc6287512a2cc314e515a2646e8d11423645291e19218223c2f8bb1ca294d918a3745185312a558508d914a2cc4a8e519a6a8364cd182384728b3146374a9)
(k 8 29 0xe10629d266875172254598d11263946c95e1b2334418d1156156729161d2374728d92242f4254598d90ee29ccd1923146e8c10e23442a8ce1d22f46a8c106a0fc438770da14c538d91ca2d4558dd20417a1ec2bc931322e4558a73a4648751ca2544187115c364708d1192314538e519a19c5e87324415e4b8c51ca1544a8b52a43546c8a91c23445393e2c43946889b1aa25c6c8a91625183546499a3783c8e51b2344378b12343a4a50d91f41aa6495a0cd0c9304e90c12b4468c5093394304d10d115a4a8468e92ac3344d8d1152254559220e24f855946374bb))
(k 8 24 0x6315a2ac498428651263345598a20c588a10e12e43046a9920e124c4d8c10b22c4378cd14220c5e881344344dd0d518a2ec688c908b374558b6176344628dd1ac1a22e4629ca374730bb18a3447b0384e5152314b71ba16e648d11422e4a70b71c2598598d11aa374a30668ad1723746887b2ec3189d162294538b51062cc508a3156354af0bb11e6c86c8c50cd2f4334d11ca37419a5e9c219a4e8751920cd23c334d51323246e8e118a1ca5683b9121b210e668de19a578528e52dcb30b9192156344bd1aa1fca3038926364568649221663787b0e61f4478a30fe2f46b18219a364a10af1b2374810ab29c364728bd1c21ca6484e84e932668a10fe3741bc708dd1b2578668e12ac3446e8fa17a15e668e11a21d4728dd2dc5485a8ab192374a70e11ba394688d9304bb0e50b7364578b52c4192728dd1823644087b234e9)))))))))))))),
(br 118
(br 114
(k 7 28 0x16a658ab0561d41983515e1fc428568b518a33c188950f2508bd0a628c32c458b730c1e4bb0cb2cc4987095223c29470962166668399aa16e0f24d8bb1c210a598a9146334c10c71962dc6a866982314519a20d62ec384bf13e2f45988f18611e628951a233cc904d942384408bf0bf27c32c890fe25c2dcb111e29c5e8ad14a2d4689b215e2845f8d91821266386397a3442ccc918a0df2f4c3093334b9)
(br 108
(k 8 28 0xa50b7324518711ba2fc5c89f12e29c3f88712a15a2fc25c5f972224388991ba172518529061ba5e8658bf174214468dd19628cb112a176648d11823384a8748c72e44b8ad0d12fc5d85c9620e62e4748952844787497a1424c8dd1e43245f86b17623c6e8331d22dc5883d0d2176528d11025482dc6587b13215c468a3162558ad1421be6088513e1a46e83c92e294308cf1524883c8c138427c658bf132244608d109b2dc20c558a12942b4508a512a6a8dd22c384438cf1aa3244b8a51825a84a89b1ba1c44589112e1f425c9f0c12141827494a21c29c4789b11a25426c892d432cbf0e92c4d31ce09b1a2338bf17239c5485d13228426ca70e22c4408e116a2eccd)
(br 111
(k 7 28 0xe9196324314bb1061d25b8a313e2a42a49b10e1865884792a2344c85f9c61c438c910a10f22bc748a3122264224751862547190212a3a44b8cd22c2047189729c1e4588db2d432c194bd1422ec498991ae1cc538e916e2bcab09711638cad0db17a284718cb15223c578e915659810e4f8b132c538a31660fa62862932186558ad17e2bc649721862a4578b909b2d43084495619a36c3388728436cb118a6a85c8e916e32cc7)
(br 105
(k 8 27 0x5484d89f17a338810ae24cad14e2bc5f8770fa12a0f65e8b517e2bc3f94615a2fc598af1c61f48510e1ac33c6e8870fa254718a13141eccd0c529428c529621b424c508b10d628c3e823ca111625ca90c72bc3b87b093334224a718a748388851221ec448bd14e284528db0da3a41ae568dd1424085697611238ccd1624c85d86d0872d4628970c513e5e8639461d2478bf0c52cccb0ad10a6485e8519ce36c468cb14213e4286d8e70c21645d86b132548b10e716a5685198a19a5286296631c214e90a3374c1)
(br 102
(k 8 25 0x3686b16e254688d50e61e4648c30bf15e508488af3a4344990791b626ca90b71d2498488d11ae2fc4b98e1a230c6d9991222a44c8c7294254354a11d214c4485092631c2849118a294538bd1525981e4db19230cb10a53843a4bb0a509b2dc368550de16c238319b61d4598d50862e43b8b10b3314518bd1ce608e30b31a22545f87913621c6486f0ee39c304a30af284388639aa1823542e8a90e2314438e70f228c9917a2c4354db1ae38c810b91b62cc748971c61e44c8c30ae3247f)
(k 8 27 0xa50993446185791a1c6738529aa1a26e8518e91aa538cf0a51ac374a908d1d2374bb0e7152418488991863a46e9561ce5e8e131c32c748d719e374558c313619c5e85515238c518db1c2314b508b1c6244688bd11219c5792e1e4508b11920af344718dd0aa1845e85a99627c648708dd17a184658c508a25cab0e11bc1a46499e1ce4484b8e71c6568629660c91acb70c90ee20cd48630f6224378ad16c1421dcaf15620c3e8bd0de174449b615e384648cb19e1c24d87397a15e4b8419421ce568579b6374790e318a1fc3b8db14a39c5697206b1064898e0f209b2bcc914a36c639aa1c6176738c91c23745a8bd2c43742e4ab1a2384244b71362b41dcbb1621ba5986598a1726d8cf1aa5185d8a118a2cc6e8bd18e33c688c93a4c1))))))
(br 116
(br 112
(k 6 22 0xe30af1765f85785a92628c5d8a517a2ac648631ba6085f91a32c4f8579862542d4b71b617e3546d8b734c0ee5789f2cc3545c8bd29c34c5d8b11ce2f42c84b156374648831962e48f)
(br 90
(k 8 25 0x192192274c70b72f4588a30c717c2c4e70d92ec6e8d30e513a294618bd1ba12a6285e95210e6485b9621ba5d8d108d39c6984b99a6582f972192578588d3192394394cb0cb374324bb0bb1ca5e8ad23c304274bd14a23c1fc9f1322447588b0c331c508ad1721d4689ae0e63645d8e51963ac3d8dd18e314498ad0c73243acd115e5382bc931ca364364d714e11a7585793a23c324c50cd32c638638c5264264dd09515a3044b89922412a489ce598698a718e2bc3a89d1ca24c2e4539761ca648bd16218e6b8dd1a26a8738c91762942ecd518a1422bcc30a52a417c9917a2c431cb71a2718db)
(br 105
(k 7 20 0xa70c135c6c8d10c7132448568e71321c4688651825485f94213231cc50ad0d92dc548a319e314a508713e294678771b222c6296214a2bc508950ea2247b05698e2fc528b70ee2242fcaf0fe15a6c8c31761a46b91e17e186588e719e1ec528b70a515a478db1a24b83b85293e668638bf19a314cb0bb14a31439c8b11e0924a83986f2e42c47d0931543c8758551b24284591a11e24c750f617e2b4578a726423c2b4752a42fccd1b66a8e5)
(br 104
(k 7 21 0xe519214e758c11761a44884298a14e5e85295a1d64585d9261f4558cd07739c20c3987294219a558931ce2345893e3642845e8658b314a668e519e324b70cb1462a4498eb14230c468a71763545897e132294568851222044a8b714e2ac3b89317e1f4d7)
(br 91
(k 7 20 0x6e8c515e18a274558719526386290613a4b87597e1f41a4658990a22ac6488915e6685094a18a3348b0c529c19a4e93e1d66d8669ce2f4294224cd1d62ac294870fa284618e7364364739621ba31463875996162458970cb3344f8658cd2f4274b31b230ce5)
(br 98
(k 7 19 0xe50653ac638590da244718db07f2945e8568ab30c33499162324364439aa0dd1fc758759ca22c638b914624c6494e13a2ac548b117a1d44c8cd39c354198759923944388b1ce3646695e0b61ce6384f0fa2c4578a917a29c728c3146354bf)
(br 97
(k 7 22 0x284548871126a89515a22c4b8710fa17633ceb14a1d44f8b11ba1ce2c4528c913e35c758dd30425c678dd14e1ac478631aa1a44c97a1aa2f4308470ea21c3d8bb1222ac508a918e2044a8b118239cd917e17e20c3e89f0cb2146c86517a14c33c970f221c5d8419821c64a85e8d91d41bc579922b4e5)
(br 84
(k 7 20 0xa50e333c6a8590a732c304bb05c99e196668639022b4578d51bc112668b6126488609d61ce3ac669b20a6334718eb2ac2bc639b617e6e8678cb0ee2b47389314e3045d8db1ba2fc610e51823ac6e8d519a4587588b0ad3342b4d515e29c718e71b24c85f8cb19e39c6c9621ca33c6d8c71b20ea5885e8e538c738448e33347d)
(k 8 27 0x17a1c6668a511e0f46b8d91ba32431c4f8ab15e184294728e33045685f9b63742e4910e52f4394870db3643285e8cf1ca1945c8791ba244c907d0d636c5c8ab354658e723423432ce515e1b45d8cd08d244638871922b4324e704e1943d8791022246a8691b22986a8bd0ab394598ad0a6364758791ce3a85e85e9ae36435c71196394478b90cb21c2e4970dd2ec284758ab31c374af0c71ae5684e8cb39c234374bb3546691607d3ac728479b239c568bf2c4274678d90d62f4458930cb3343686b8af1fc2cca50bd11a31c6a97e0cd32cab0448c632c528590ce2f4648ab2ec32c4a9ce38c25c6b8c71aa2341dcbd0bb39c3a8a51c62c47126425c2f4bb0be39c5987919228c578ad1322541925698e1ca6e8d717217a2ec638a31ce6c8638d91ae374738c91fc14a6a8d91ae7587599e0d5192214c71963ac324bd1ba1323acd9234a7)))))))))
(br 114
(br 111
(k 7 23 0x1421865e8659b63542446d8d71767086d8c52c42ac36cb317a3541987713e2b4618c52a42543288713a1f43c8b53262843f89110239c2f4e118a30c5997237430ccf0dd14238464cbf0a132c32c5512227432ca712630cc908508b2bc308a10ce24c4889f0fe1625b8ad0ca0c6354a719635cd10cb1563546e89711617e5c88d11e2cc2e4bd0b91ae3741e9421263548915a2c4e3)
(br 106
(k 7 22 0x1622bc3348b1820e25c87d17a1ae32c5d8cf26c6384a8b92fc17e4d8f60970f221c2e88b1964d8ab0cb3344a8e311a2bc6396e1722fc588bb1b649844992196192558e316e2c45d94e1422e46d8548c929c36ca515a172578cf1ae5a8678af1162d42c87d14a2a43d89d16e2e4d11d613e11624c4297e2b43d8a711a2ac688a513a3ace1)
(br 101
(k 8 24 0x15630c668db15a22c518528c336430c6d86788b0f24896a0ce1f423cb511a4486c97e106314568c11121944a8731462fca10c51426385297612236c6c96618a2946c94e13a2941e4cf11a2243e88b15a28c5986b0b336c2fca114e23ca905a8a133c638ad1766885388b1522446d8c3176718308d911e234628570fe2d46d86b0de156548cf1a20ce3d8c71c61525f818c69152508678bf1ce1e4752dc75823c8d08733c5186d08f08f234a717e1763d8469a230c33c3b89105a2345f88f1864e8eb3241165089b18e38c224a90a72945d8ad18223c5185a96615a2845189d25c6486198a3acbd)
(br 91
(k 7 26 0x1ba4998214c2089f0de21c488c50cd3446c8669ce2b43346c94e0f6304c30b336c39cb50cd2bc26c234d117e2d44a8ad2846381f4d91522b4498dd18e5e8678509ba304488e70c623c5f86898a18214cdb10e588498bd1ce29c5f8ad15e2d46d8c307b314509c23ac2fc2f4dd14e30c4a89316217a488c71d62bce3)
(k 8 31 0x1ce1165d8bd1ba36439c7198a1b65485e8fe2cc2e4508db13a2cc5398e3ac14a4089d17a1c25c8b51ae164548eb30c294598a11262c46e8a91d6364d12b4678c90ea1f4294324548a710626c5f8d917221c5683d8a5384384930e1235930b60923849f0a21922546785b08a1945c9020922a46c8b32f433cb10e136c2e46295625c33c6d8e70e732436cb308d31c31ca71d43146889b0af36c314691521925c87d1562b4709420fa2e4539ba1c22e46d8cf0ee2c4d70b905c97a31cbf166384384e71a235c589163aca30e117227c6c827c9b35c7386e95636c2246b99e25c3746b8db15a3f8c905f9c236c678ad17a5485f8a933436c7098e17626ce30db1c639c7098a1c231c6d8651ae598eb0b31ce36c718eb2d439c5e8a51932e46d87508308d1d4d70bd38c648cf1d6618508d91461b2418e718e224498b3344c1)))))
(br 112
(br 108
(k 7 23 0x1862cc254cf0d52843287509f2945c8ad0c32d44888b1562145d8cd0b913632c6a82d0e22cc4f9be1aa518438429be3f8448c916620c428a517a2e4568bb16a34c718c329c32c6198a17610a5a8b114a2845188b10e2e42e4629026b8e7)
(br 102
(k 7 24 0x930812744d89914e0841a85b89d1a616c5692a19e3687582f97e374288651861e4c50bb19e4885b8f615e33ca10c518234c5787b29433c5b96216e33c568c10da2c45091237c2ac588dd15a2944e9b612a5a8678ab17e2dc418c10f21d4588630a62d4409aa0792246989d18226cbd0d314e37c6d8810d22b42dccb0e62d46a8831561aa5086097e244a90a317e2b42acdf1ba688e3)
(br 96
(k 7 21 0x548911662bc3c85f8d71ce20c518b32c4274114b11c416a578b213a3d8599721ce558c303c8b139c328d31362644a839cb12dc5f89d1aa718498af0ee13e5f8d7192374bb0651ae374cb09f1262ec7388b1ba2dcbd05f9c628c2fcb31aa1b452865106162758dd1ae15e7389d08111a2946e9761ae39c630af1ce5686e9966285f88512a35c4087915e13a7184a9961ae6285f972678df)
(br 98
(k 5 22 0x15e5b8a30ae2f4468ad106194718a51662e46e85d16a274298459aa2ec65899)
(br 93
(k 6 20 0x1962fc578df19223c3e8bd15615a2f46506b95a14a6593215a35cd10bd2d437c5a92613a5185c85c9a233c408a31963244e8792143acc30cb39c718dd)
(br 90
(k 5 21 0xe313e374468bd0c21c47584f9862ac418c91721626f87195a1c6578699ae14634cd11ce1be3f8db)
(k 8 26 0x2e4508b11aa35c790b12f4498ad0db1623245c85c95a35c9d02f8891aa234488b32fc2e4cb0b326c4f8db1ae17a5b9166f8458d71aa0d43889d1266b44f89111a2cc6586d0e61e4358dd17a2d81625f8db19e2dc33ca712220c5985c8b32043b8558b30ee29c4197a1a2569be3744e85b0f43546787f0f628c4088f186324508b31a216629cad1ba14e65837cb71aa5e9a617e15a6589316e30c6786591226438c6790a13a3f8a115611628c830952e4649d60ee24c5983c89337c1bccb0bf1ac33c911061aa4f85b8bd17e12c8b0b336c33c6a8eb2ac34ce30eb2e437cd10cf1d66e86f8cb0d534ca30cf1b62fc7589d1ba344308c91fc1e4e70cb1aa39c3c89f1a228c732a41c63445e8871623244683719e354d317236c6b8ab29439c5f8a519e22c3c8b915620c2b45c8d30ad344558a116e35cdf1861be2cc459d6374af)))))))
(br 110
(br 117
(k 7 21 0x428b31a222c3486395e29c30cd90d31864786d8d91fc294b908d3142fc6c99a15a334468b32745085c8a5146284638ab0b72cc930991be28c830b732c294294a3122284498971161a45585d16a21c1fc77182314bd0cb0c71a2568870f629c529aa11626c6288717a2a4498618ce1165c8d914a2b422ca30df23421c7b0af36cb1)
(br 108
(k 7 29 0x13231c2a88b0b21ac318d70ea32431ca10671165586f90214e38c9d0b11a2334648c31122fc710e321437c718ab1923f86191e1f42acc50a711633c5f8d30fa4385897215a5e8274629be54838ccb29437c459462d4608e7)
(k 8 32 0x5e8ad1922745988d0fa1e44c8970e32e4508c514e0ea29c7187f12223c618688e31ce568649121864c8478a11c61a43b8e72e434c618a30f62447388f24c6285c8e32ccdf0c91662dc738e30d61cc5e85511636c5f8c71a654833cdf18e1ce5f86f8d335437c7b0df29c37c8b0cf314324ab0c2578678d10da27c438970af31c5e88b1a61226286f87195a5c86994613e6a8db2d432c38c871ce144298ab1322dc5686f9862e44b8af19231454837ccb28c3586f9663546d8cf1062fc328bd12635cb10770be34c4e8db1961ec6b8d10e72c4598511722b45487397e2bc39c930a31922fc6b8cb102274598db23c6a89b11a314508df30438c3f8cf18a1d43b8ab0d61844889d16a36c288a708219c518e71922c46b94a13e162658c911236c518931862bc4e8418c712630ce714a38ccd)))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 4 14 0x14a5b8d112a1ac618c50c61a25a8b915a284678db)
(br 96
(k 4 13 0x6496e2546a8d719e18c4f8c31562245c8df)
(br 78
(k 7 31 0xeb1422ccca85713223c558a718a3544b85309e27c4a8a5106234588bd0cb33c23cdb1721326b8d114610e20c518ad13e2ac32cb108325433cb90c30be2e4bd0bf14c2248f0c928436cd50831362acb30bf1422e4a70971122ccd737c65c378c91421f4418d50d6254538b916233c6b85313e36c5484f1a266825cbf1ae11a6286d94a20c284d51a2718628cb19230c678d11721fc518d713e36cb5)
(br 90
(k 2 3 0xb738c79)
(br 69
(k 6 18 0x3146589f16229c558b91a235c6d8531222142fc618b719636c508ab1a220c3546193629c2ccd737c35c5b8ab17e2446d87313e214618da2ec2fc628df10a35c688db1aa718cd)
(br 82
(k 5 17 0x5b8ce3145e8c91022ec6a8c718632c538591562444f8e3)
(br 51
(k 8 26 0xcf1c629c26cbf11a1b65c83e8b931c38cbb0bf23c5085b9ae1726582b4eb1ac2ac4d8eb18c21c2dc9914e224478db19627c7109919a628718df18a35c3e8a11662ecc90eb18e344649861d638c5c8a13541f41e49b19618c26ca70a71541f47111e19a618d71a21365b863912314730b313214c448a71422dc368c50fa4183987116e14c618d111a2ec718952c415a2fc21cb918a324719be5486a8ad1b60ea26c21c5f142264418d737c4f86a9c617a5b83e98a344970658d51c6344568c51ae758a913e1b48505b98a32c2d8d71b62a4638531aa27ca3)
(k 7 22 0xe30ad2fc3a85691a284688851362546a8cd19e35c628c31721a21a231ccd09b2fc6a89f17217e6188f14e11e658568b923420cc519e1366485e9ae6f86a8ad0da32c5c88d12a11a6b88f099204678c31a27585f8cd122254648c518e142618b936c2f4758cf0cb1622243488d37c17a718971122e4731923146184d9a21c63ac648c32546d8c71f43ac6a8b91a214c638c319232c678d72ec79)))))))))
(br 106
(br 117
(k 7 21 0xcb1ae21c314c90d327435cb30ad2f42cc378b71124a84a8b712e2243789e12a10caf04098a31c5e8c2166204648a91ac3143c8a91ae2745991610e2f46590619232c568c516a2bcb10b118a3d82dcb317a31c618b50f64985899a192314408c311e31c548cb2ec2a437cb112623c628c31062bc2548d1322d4334449562dc6394e15e29c328711662a424842b262944c87514222c448b517a2b4d1)
(k 8 26 0x1525792a264558550fa36c6488513a2d45088309517636c6486519e608bd13e718cd1ae0ab1861326887b10e164628b32bc5a85c94e12a2ec4799e31c3e8890c3152156588b90b216a5d8c70b9324324d70d7192688699b64286185798a31c468cf12e1d4418d11b635c3e889204106558d719234c4088f1861f43a8c519e36c448d218616a688c91b61664b8d30892fc930750ab2c46b89f112324498c70e32d435cb30b336ca10a11b630c3a8e31ae2ac5486917e668718a90ee10e5889910634c408d10d32ecbd37c36c6994a2b437c548b91a220c4486d8f229c40893116274358a515a11a294578bd1762a4438ad19629cd30af3242c44989f12a1bc5e8810c2224358c915634cc106d1a65b8678a717634c4387915a20464889334e7))
(br 104
(br 115
(k 7 24 0xe2408c9172224678c70fa20c5284519a07334c6396e2a431cab0b71d42f4698c91722345492a0fe0b91e4cd1a66582bc318b917a194388690aa254468751521e4eb1ae2dc990c71462f4698a912a33c9d09f0ea2145b8b50e62444584c94a17e294d713a0fa5e9821821825f89d1ae2cc4d89924c13c5c86b11a1bc4a8a512622c578b72c424cc5)
(k 8 26 0x3246b8790b734c468678db2d431c7b0d722c418bd15671835cb72c431c991520bd29c20438c892dc3b85715a14e338d70a318c26c648cd1b62b42c8a30e25a86593e15a2d491132192638c51521a61a65e8992741645e9721623245d8931b62fc638a31f43146389d0bd2e4718b708935c578ca01d92a6b8ad0ca24426c7f19a2a44c89f1720b938ca71461ae18c3a9060ce29c5a9961c63e86598e5585a8b90be3144d88d17a1fccf37c18a5b8ad1962f4288d715628c678a929428c5285698a30c314930aa194458ab0e6254378a116a2f43a8a917629c33c4085d9920f65e84d91a19b09c9d09529c2f48b05f28c24ca91421f4df0a50912f4678a11fc598718df14e1f45998e1be28c2f4c914e33c548c31425f8264a7334eb))
(br 102
(k 8 27 0x9b196314304bd156196548af0cb29c35c930c52b42046990e1825b85e8cb30c2a45e8af1ae33c539061961a64c88318621c608d6182156304cb1762f46196231c31c5e8a916230456859186214c939c6d8a117e14e324408b90672ac548bd0db162244308a91026586d9061ce36c678c917a30c498b718a31c790cb35c30c3c8d32fc0f22dc6990227c5a8c71561d425ccb1ae1625e8bf2ccdf0db16e1026286f0d72cc3047d12e3241f4b109b1d4348a119626439cbd0cb1324a82f46d8c919c5996a19e3d8588d7166244678730b6418628b71ce1ec4c87515a438264b70b732ca706796e26c388c915a2045997e17a2fc6786d1662ac628ad10236c308c91fc619d612636c3aca10ee2f42986f16a1d6538c915630c578c70b227c658a91a6528e3)
(br 100
(k 8 23 0xc705d16a608ad17e2ec5e8638e229c5c89b08534ce30e335c518c513219613a2bcc519e2d43388917e1dc33cb714e27c27cad0a716207a5d8c31462b442881142224b90c535c19c4e98e1061942048f2a4df0e30d734c4c92a0e3304658cf1ae28c578992943145c84e8c538c4486592a16a548a30cb2ec52823c8515e34cc709d2f436c568b72fceb0449ae36c5687b0ea284538b92cc15a638b70fa1c62b44f8cf13636cd30d319e28c7b0d330c31c1bcdb19e2a43e89f16e578489620e3126548bd0c6254618d33041265984d9c62f4678578eb2c46d96a19e1a66d89326426c568cb13e2a4448bf1062f43d94e314e7)
(br 98
(k 8 24 0x18e32ce70ba28c578750e73046b8970e72645c8bd16233c5b8c3142254698488659ce0ee6d8bb1a61725185e95a1322a4bf0931ce32c699361b634c548bf1062e8658bd11e2e4388c728430caf0db1861a4b50db2dc12e478b909b2cc5a96211e6b9be234146678c7136294538679622ac6081dccf1022ac568630b2284538b11721464a9ae1be28c348c703933cb70b12cc61833c5987f18e5e8c314235c609a6758758c115a14c21c7598e18e3e8d30eb16e6b8b90c115a35c9909718239c6b8ea09d294438b11a65f86085e9962b4558c32ece3)
(br 96
(k 7 24 0x5d86197a176698a90fa23c568698c31966386b8c6116589ce0b139caf0c724c39cb911a26c678a10cb12a2943d89311e2b43488d16a36c17a738c331c69852942186678568e709212a36c13893176618cf2bc4d82fcd318e34636cc30f226c5e96e18636c578c72e4e31562cc36c2fca317234c5484a9962d43d86d95a39c2dce30e320c2fc5b85f10232c738ea1b66186d8cf24c36cb30db2ac39c33cd71665886d97a758df)
(br 117
(k 8 23 0xcb1ce1be508cf11a1c620c35869176204c70a31f431ca51361462fc3b8cf34c5989309909b28cdb0cf1ce538678c706226c528830c735c2f4b312630c7187195a36cb50e316636c850cb18e244698db10a294498b72a430c4a8bd1322144b82e9b628c578619c61b65a85f96629437ca7022ce732c5991a13628ccf0c319633c5295224c33c569a60e732c5689335cb10cf18e30c568bb10236c508a90f22bcab0c71960b4328891621ce37c638652ec528a714612e32c5397a18e7183186198e458698ad19633c9b0cf18e2544595e15a4986795619e36c518952d4264518cb35cb9)
(br 115
(k 8 23 0xd308d1322ac6799624c718db0cb0cf1766f86d15a1446d86f8d238cb913e07b32c7185a9322b45f8d71842d4248ad1c436c7196e18e528830639b62a47189917616e38c6b0d328c244678db2e41a6519365e85f8449a638c638c31b635c850d30b715a5e8e31762ac428970db2a44f8830c224c31ca317e2bc6f9161be2a46d8c716e20c658451662bc4289319e35c4f8e317e4082f4599a61b65689517e33c1e8df0df2ec2e45f0df15a3887d1961b65b8d71d42b4598cf1c632c6b8830fa2dc4a8ab29c1762a4cb1c61ac5386112e17a6188b1322b4578b71ae33c32893106294b1)
(k 8 37 0x274bf0ee264408a71462cc2e8bb2f412a2b4b934c418a91361c61bc448311522b44d94224c4f9be17e578718ea05f8971126588f1062042e4a106613c378a70ee274389c628c598d31262545485d0d62bcc70bf1842b4850439be5a816a2e4df12a1cc3b86517629c4d97a5586596e0c70df21c3183f92e1d4408711522ac5a8bb0d65e89b13e1be4281be4a9c65086707197a274358690be2643387712e6584e8c71942e4ad0ad34c448af16e29cc30c717a34ca50af13a18c4c8b11a61142a85f0ea2a44288f1462cc418bb14a1045b86f8d308228c2f87314e2cc5d86113a2dccb0ce1c65a8fa0f632c5899e14215a0e2558950de21cd69c61641c4c70e60e66985592e1fc5b8810d626c4f8a717218c2d87d16a32c3a8a516223c6788535c2e4db))))))))))))))),
(br 117
(br 93
(k 8 36 0x1e46886114a28c3588d11e364408ab0ad37c3f8890793a41e49f05f2cc378b10df38c27cdb1721be508e119a1aa658658e114a364628df18635471889172334a704d8f232ccf07918a1bc348731922544f8df0fe28c678cd11a284b70d919a2c41b8b31b62e43f9ae0f20f25088d1262a4618c50ea2e46687f16e738748c50ae0fc478ab0fa1ac3788910215a708a51ae36c6c85299e1b2648b113e1be6586c9421425986c8bd38c20c598c539c37cd1172578ed1ba1d237c658ed13e39c668dd2fc39c568cd0b718623c4c9aa1d22b45b94a31c17a579662fc18cd70af11a588e319219635c6688911a38c598bf18e29c9b0ad17a7085e81f0f21fc558c91c639c668c73146e8ed1a22e497)
(br 115
(k 7 22 0x3546d8ad14a192548c10c116e21c3c94e18e488bf13228417e20c51881304638870d52cc2fc9911a688609560d124c6d8612d432ccf0a115a15231c418ad11619c1789932c6b89716a33c6d9621be15a6d8d30ae32c498a70ea33c388b717e2ac518970ee1ecc308d112106538d719e182558c331415a25c3e94631c22c870be0ea5586d12218e3c89f0ab30459820cdf29c37ca90a73542a4c52f429c344bd18a2b4498b11962dc648c30fe668b9)
(br 105
(k 8 30 0xc30593143e86d0fe27c6e8b715a22c2c46a8c31022ac4d8b70b738c374e124c1fc589320c51561dc4f8e12bc8d1662fc1266e8ad1865084987d1423745f8c51cc1466299e18e6d8569923b42b4628770fe3b43688111621cd70b315a15a588e311e29c7699618e344608ed0c732c3b4b31322fc678c50993546d97a18a2f4438b718e184378811c23247187705b9aa4a8639362ac2f4a50ad3a44c871966126478bf0a529c468659ae3446d8cf1da3c8b9)
(br 87
(k 7 26 0x102748d518e6286e91218a2243c8df11e27c558dd384254d70df2cc24c638951662f4630c130c31c9917e1aa1aa468d71c25387094217e3a46b87d1ba27c4d8c31025884985f0933545288711629c558a11866883443897a3744d89f1623244b86197e21c558c716e35cdb0b318e658d90c5106164498950df2244c8e90e925c20c298ee2dc618a11c232c6c99e3b43046f88d13631c5b8971c2224568cb1622fc618d71b2718b9)
(br 69
(k 7 24 0x508d511233c528ab1ae3a46d8cd15a15c4d8c51c60d73145f8e11b633c669b218a538c90cf1863044f8d515a18a6f8db192334930cf0a7314314e913219a598c30f61bc6d8d713623c5f8dd11a5b8b90d50ad24c2a4b114e2fc29cdf19e3345c8e332c2fc628559be2643d8c90cb3a4708b30cb374508748751024983a8e917e6886f8658df1d48715a0b533c6c8a715a1fc7193e2e4294db19a5e8ed)
(br 63
(k 6 19 0x1823546f8bf1ae1826588f0a122437cdd0d736c29cab18e13e5686e9861c636c6f89118e14c748a71b225c658ad132334b70678df10635c538891c66098a2e4648ed)
(br 101
(k 6 20 0x25c5a8539be1d4368810b533c548c70e114e2d44d84d102264308dd0972cc608c72f46b8608c72b42c4538d933437ce30791ba31c538d719a2d4678992dc5c8ed)
(br 96
(k 7 23 0x628b70a733c718b30fa2c46a8ad0ad30c528db1be4986511a35c4c85286d96e14e5988d1922c43a8c51c23546186795612629c5f8d719e2c49f0db2b433ce321423c5f8b712633c3d8e31a237ca10b319e36c648e315a3846f8dd2f4768b9)
(br 51
(k 8 25 0x19a3146887d1b630c588bf18e384334b30d929c678d51da15a2dc718c713627c38ca717e2cc588a50b116618c4a9aa1b26b85b9b616a6884a99e1aa2946d86f1ae29cd18bf19e418364cd16a2c4689320c7234528d71061f45f8dd19e36ce91da428668c716238431ce30c71c64d82dccd29c334db14a16e3a46a8e12cc3845984a8be23c528e337c334718df1bc1e41e4e333c76926166334568e317e2dc6b85b8c320438ccf1da1862dc6a91a19a6e9421a21bc4d8850921f4528790d61a4538c7166126364d51c62fc1a431ce31666f8678dd36e094428650de18c4d8ad16a2849909f09a33ce905f1a229cdb1da5e8b9)
(k 7 29 0x6e8d518e2fc558cd1a21d238c4189112e3745f87d34e14c6392a126618cf09323c5883b0e217c4c84985598a29c708e319e31c31c870cd23c334c31b61c24c8639a21c26a8678b316e31ca50bf0b3354b121430c5f8cd18e33ca10df18a31c6e8c31aa56838c568e115227c688a72146f84294a244314d511231c3e8952341c6668c719e314d70bf19e2646887d0d13a46e8b313e244568cd1aa31cbd1da2e479))))))))))
(br 113
(br 111
(k 8 26 0x5e8dd0dd0b27288715a1aa6b83087125414a408e628c2f45691616e6c86e8ad12a3645b8cf1bc2043d8ab0771c4678a311623c6c88d2743546e86f2ec3645a97e19e2f46b8dd15a234274bf1022ec5b85f9da448518891b22545689b1021f430cb511a27c5b8bb1da3546e8cb19e488c70dd1ca698658489862d43e8dd0c321c5387293e23427c4e87f24c27c5d9661aa518ad1a631c6c9420e62841d4cb13e364728ad2c421c254b516e1a65385f09f26c348931062445e83a8a72ac6b8c7344748b9)
(br 114
(k 8 21 0x1421ba3e8578dd2dc468ab05b9ba2e4c50b715e5d85b8af1ba24c5c8a926c1f46e8b90d624c579061523145c8b117a24c5d8ee1921b2628a114a2ec5783e9965f8508b919223c498b731c2fc32c639421dc4b8511922ec5b8b1156136628dd1723785f8dd1b25985f9ae1762e4648cb16635c5f8dd22c2ec364bf18e2cc578a9162304568b71ae5383c8b712e2e42f4b30b91bc26ca71561224e8bb18e36c578d730c1426a8c316e2c45f8c517236cb5)
(br 108
(k 7 25 0x7d13a34c368810a527c468ad0c5384508629561a6478598ea20c25c9109f2f416e6983f95a2f47098e1962b44988112e6e8294d512e23c408c70a21966e8ee10a538b10c51a6374468c70c52f4538b32fc10a5b8951a22844b87511a6b8e70b119214e518a11c21ac7389511a2cc568851aa36cb5)
(br 85
(k 5 23 0x63c7386d14a2bc708b31b62c46b88d13a2ec5f8b90ea2f47488318621456891)
(br 105
(k 7 26 0x708a12d4738711da16e3685093e16e468508f62fc3f8730a11c2344970d11925287391615e4d8284d12c434451926314374bb06f14231c28ced07a2cc5d8bf0a5314678b11c2608790c517e3b4738890811126e864952658438cb126304528c916a6a8b9)
(k 8 25 0x3a43a4ad1c2374498d11aa2e4af18a1243081bc5388d1863b4748b91c26385498a3446712e1fc3c8b112a274458638e90a125c3d86d0ed36c6884d99e1a25b8a70a314e136638b7324324950c922c2dc5383088d1b64b8c917a33cd50c90ee19233c6a8bb1b629ca11fc2dc508cf2fc2fc126508db15a648a51d22145e8d12742cc538b71b610c658470f62445d87f10223c638cf16261824ca53141aa518b310a2b4578bd38431c3b4a715e30c30c7092617e5b86492a17e628638ee18a244b10952ec5e86394216e3b4638e128c14e6193a0fa3b45189315e3846592e738b930418e568a3192294628970aa1fc3c8b91622744a8891166b85786b1c23743b8cf1022fc5c87f1523143d8c90f23546d85513a19c458a312a2c4b5))))))
(br 115
(br 111
(k 7 19 0xa714223c244b317227c5b8dd0bf36c2e4c5102172678558558952c45f88f0c21c46d8a11726185882f96a20c5d8359661ca1544f8e11ba24cab14e2fc24c3a88b2943146d8e616a5186e9862e4cb0a91962e4448a33342cc5084a97636c3889f1261f4538871ca354578cb172698e90a10672c4748e110a2fcc7)
(br 105
(k 8 29 0x29c14e648ed17663c2ecbd09f25c30c771a21a2294930d11ac6b8ab304468af0830a7324768af14a35ca3028cc1294398c312e2ac4686087311a2a4bd15e1da6486491612a6b91e36c35c508509462a4578e92641d4b30a719231c234a51ae2ec4c8b31b65b8478a917a2cc528991da3244f8cf1b65a85a8c71b6324378b31e43045a8cd14e2dc4c85a8a53b45d8768e619a4587f166324cb07b1461ac5a88911e334748930c33046b86094e18e2cccb0b326415c1acc11025e8528d70e2334749160da264608932acad0cd17a1265684a8fa1164785d95e1c4678db354728b9)
(br 92
(k 1 0 0x0)
(br 102
(k 7 32 0x29c618a907912e16c608670c630ccb09f21c144830cb2142c4810d614e31cd10d12542c4394c326430c4c96e186468cf0d12f432c5b8c719e214608ad3a430c558851023445b8c11ec44833c6092664819ccb1922245e96a15a5086588f1ba31c2a49309327c3d8cf12a2f4448c9142314731da1966b8618e91a23b44c8a90991026582b0a93743b47b1ae518d504a8cb9466086d12632c628e90fe374bb)
(br 99
(k 8 27 0x648671ca28c449ab1d22d4628cf1621465e8324689463045a8ab0d12cc628e90dd32c2045e8a522433cb11243247491a1221824a8a51522f45a8be126294548db0aa2f46497e0be344468c917a1b4678a312a24c5a87f0de4f8570c11862a43f8b513e508e106496630c408510f61c4558cb1c20ce748a516a36cb70bd1963b4368cf1b6384468b325c3a46586f1ca384528cf1863b4468db16628c368bd16c19c36cc91ca2c4348bf0a932c19ce919e2d43f8951c22f4628e61261a265860946324598a911a3a4708ea08f30c344931561ec528dd1462fc598870c91d420ced0c336c3a4a91c2578708e912232cbb)
(k 8 22 0x15629c6e8730c6254498b31a23245f85598612e1265487319e22425c679662945588b08723c378248751b42a44b95a658a117627c1a46589916236c6196e2f4e514614e30c1f4e11561625786e94627c5f8bb0e112a1165e9061ca3484a932156768a51422742ec5b8dd14e284448c9354176458459863845b88110a23c5889f1466b8348e917e1166b85d9aa6284989d14e204568971321da5186294a0da558bf09908929ce50a703d3145293e324619960af2445f85e93e17e7487d08b2142945199615e2fcd70933142845393a1ae28cb70991d24a8e5344c1))))))
(br 111
(br 92
(k 1 0 0x0)
(br 116
(k 1 0 0x0)
(br 99
(k 6 16 0x23c4a8c919e13e254930a515a314388952ec0de668dd2643748d04799a3243e8db21c324890d73b436cbf0cb2f4364598db15a32c4a906338e1)
(br 110
(k 6 18 0x284cb1a63644083096e344284ab0d9254488990a52d434cad0c923426c578a3156548678a12cc2cc338691322d4548950d627c6c8459a226c5b8c51aa2b4b10589b22ac4c8b518a2bc678519262b435cb316e354c3)
(br 103
(k 7 25 0x6d821c9b0d33846c8e52b45e85e9661c25d85e86714e214728d91c2418709aa16613a708bb1aa2b87091615a26c6b0cd25436cb50af13a2d49905490236c690e11ec15a668d92ac20cc30a51a636c6a88515262821c498550d6648c3116384cb0a315626c708d917622c4c9a21922bc658951b222c618cd075099334ab0af34c9f)
(br 82
(k 7 25 0x9b34c548d90bb24ced1562fc5885f96e16a4f86a94e19a568284d913e6b82f4ab0911764987113e1a6628d732c13e6288510614c3b88f1aa2a45f8d91ae3341988d0f61d4538a115a3945d99215a3146a8471ca2d46b86f26414e2b4c90b628c408ab1b20f22843399a19a628559ca264db)
(br 89
(k 6 20 0x2fc6a89f0e629c518ab14235c2fcb51b62ec35cad1a617e5b85096214236c5f8ab1967085f8c3142264d90cb0de384698bf1b229c32c708a71a65597a1b61426a8ed11a2fc568d717a364cd)
(br 68
(k 7 20 0x428ad2f45a8bf08f3145186293a136384950ad3643846296e16e2f4910bd1da264298c50ad364478c614232c7688512223ce506b996548648bf1763944c9b61ae364768e50ca2642f4bb1b62dc6995615e2dc5593e1b634c658bb18a5884d8bf16234cd5)
(br 86
(k 4 14 0x418ab1922ec5e8e10fa234548d30ae27c3f8cd)
(br 106
(k 8 23 0x1422ec2ecc311636c36c990688db1a4ca91a0d21f45f84b23c2fc5392238429c4a8bb0ee1cc1a8e126c2d4b10c33342bc5f98a17a6c8648930bb22c284db0c321c6686f0bf26c588589b2d38548c320c24c578bd34c30c344b116a35c5d8e10b117636c990c32a43247f0b5234324830db12a6984598a33434c688bb18a5e8589b2cc8348c317e1d4398d70ee3342c4870d13842fcc51a62f8618a91762bc2bcd319a384510db1c23149f0309da3943f87d12222c5f8d117627c628b11b217e7084f9b634c7b)
(k 8 27 0xc530c5f8619da2f424cd10d1384538751322c42c4618a31ae438d305f0ea2c44587094235c35cbf0399a24a85e9860925d8a713217a768691a60be2544389336432ce505136cab0bd17e1f8508ee0551b26891a1562fc5d8d318a384b70e11964f86f0fa1463245a8b70a11466b8590e12c46182acd71a23884e8d121c35c9f0711a21f48309f33435c5a8c31624a84f9761622ec5188316e1c4364ab19a24ced05e9a235c5b8b50c62ec8d0d109d32c318951da164519520b1254bf0589866283b4c30ed2846c8d719227c708698e13445591e09d2dc5884098632c5a8bf0813149b0b70c3314728bf36c7b)))))))))))
(br 109
(br 118
(k 6 24 0x1a630424ca119e2243c87313a2cc5b8e10bd35c2dc699360c12eca50c10e62a45190a1821664b8d32bc0ae34cc11625585d8af244618619aa182568b90a92fc34ca7)
(br 104
(k 1 1 0xd3)
(br 105
(k 4 11 0x1d20fa638cf19a3846e8bd1562cc5c8e5)
(k 8 24 0x1267498e3043a4dd14226c398c31c20cf2646e89b18a15c7083d98610a5987096e186264428891c230467172728748b71c22ec610384a11362e4e510231c6f0e511a26c588dd15a23c224658b7126234e11761364f8a517266823ce10b939426cc30e51c22349f0e133c394709321d25b8728b61862e47f17e6c8728d919626c5c8c91ae1ae608608f230c5f8dd19a458508d90563047486e9322346287497e15a2ccc30e53843746c8e11fc384610e92ec5c8cf2443946b89b0d7374628d506310630ccd06e15a2441b9c214e5287090a176748bf0a50ab32c5d87b18633c5f9b23246392e1560cd32ce517a3543d8610e122c4689f14a2c45d8d71923a41ca668e92dc374629822fc5c93a182162708d914e1b25086695a1d2528c31322f46a8b928c0b3112668e118623c6e8a53944b8a317e31c748bb1ae2e4a90dd1d23842eca10bd2343c8bf1ae32435cc10e514e528b913a364af))))
(br 107
(br 116
(k 7 22 0x5e8a5364618a71222bc568790ad1b22cc6884f94a0be5386885114e4b82485f2542a86c8ea1161fc9d162608cb16a05f30c7685896a32cc70ad2ac5c86397e08b3646893216a5b8658af1b22045b87f14e2fc688c115a2e4d3)
(k 8 32 0x3949b04d9ca6c8c304d8bb364e115e1b233c5287f11e21cc50d2324c10c134c1ca609660ea284578d11922e45583311a3144a85719e3b47094e1822bc8b0ce15e08713e628dd1022ace117e2ec678cd1422e4529461da304428cf17a17a394d30d32bc2f4c50d32d41a67099210a618cd172568708c10e11862745a8af1162b4e50e520c34ca314a15e5d8304e11bc4385198a2ac6685088517a768b90bb2fc364d126433c628c917214c558a711a1cc4e8b519a364598d30cd3b4b704c9da0ac5e85b0d62bc538509ca3846c83d9121da6283d91e1423f86290617a4b8dd0d31ca3846c8b70d2438768e116e2985b8ee14a518769360a7304568a130c384cf05a9da31c538cf1ba3947095614e4f87687698e3646e9623245c9960830e618c508cb112728dd1721ba5b8cd1922ccd5))
(br 105
(br 114
(k 1 0 0x0)
(br 118
(k 7 23 0x6c8b314a1b24387314e1d24586c91e1b24486796a15a5883a4d92ac3c85285990e3745a8b1156254a10ad30c284a90e915a2c4668c515630c6392615a254334c12f43342ece91561d24a8c31ba314548bd16a324770490be1d4528b30d6324508ab2bc24c4c8d915e284458951665f86786b35a0dc6e82f0fe6444587b12a20c5f8b313616a578bd1561c41dcc128c162498c515a2ec3148b0a115a4b85197a1263a49b0872cc578589562fccb)
(k 8 21 0x314668ad16a12a4d84f91614e31ca90c735414a5f8b72ec14e568bf33c930931aa4b88909b16a2c4628a71321565b8813642544d8bb0b117c408a717e2a44c8ab16e57827c4794a2d42a4af0fa14a408970fe658b93a4598dd0cd14e2fc4088d13625c33c658d911e2cc3c88d3542646690e1662ec6c8930ee2c45188717e2dcaf0b337411e498bf0c61544f8510f2324408a119a374951a20d115e4b8bf0ee26c4a8d51b25e86c8a71a22c4408dd2d4e1)))
(br 103
(br 116
(k 6 19 0x1ecad1762cc608a51160ee648b70c92bc658d113e1066184d8c916e18276899152184618c70e232c6892e1ca588528c3116344658751522dc4f88329c1822944f8b111230ce519a5f8b9)
(k 8 29 0xb520432cab14219a4c8628e6144638750c53242e8579061966a84d96219230c930459a226ca50c3254214dd11215e3646195a18216e6c88b1921b25883f912314294b51865f82accb0992dc5789b0e22245f8c92cce514e12a31426cb11ba27426c538a11621fc4e99a1822e4658f21d46885b9521b25786c8cb1821b2578850d925c4d8669522e4ad0559b26486a8ad0622e42f8dd0c61545b8c91362fc44879152598568791662bc64906708658bf1721e4558a714a15a4d84996a1b23244c9ca1ca2e4528790b521c8b0e5254132728c920c394648b913629cb315230c254608e531ced0a51822b4668d90c910625420ca50e62ac238bf0f630ced0ed1965986687296e638a9172132688d51ba5d83b4c11963144f8cd1aa3445f88b1765e8768769ba1642186d15226c638c118a3346485714a2c4688d513e2bca3))
(br 101
(br 92
(k 1 0 0x0)
(br 118
(k 7 20 0xe114234425cad0fe0d11d24b93614a21c5b85518e398568e126421c5b09710e3b87098a1423646883b166264364e90e215e629561c2364a30a51a415e509aa2c43a4638c51565a82d4e524c1ec6c8c716a1fc4d8e12fc394c3)
(k 8 30 0x1d23744f8a90fe2f45f8c90aa1642b86f0ce22c4b8a11a22b41b24b9c21e44985e8ab16e1a44f89b0b71a23646287b06d2f45a85e91e7484e8c50b22f4548710bd1e42b8610b626c5394a13a598ad0e1284cd09917a13a1d25e8b5116334548510ee6187d11e224314618711a215c2448f0aa1cc54853324378378bd29414a30ce91125f8448bf1320a4418d1102294a10a50ea334628b50c6224509561862ac5a95a1863a45487d19a2fc2cc7511e3442a46882f284144508f6264b73943a43d88f1663445088317e1d4394ab15a2943c89d0ce27c708dd1b2578748c913e1fc274cd1a220c708749b21b2568a9122374bb0af18a3343b8a50e52cc648d90d22fc508d11ba6081f46885a8a91920ea57942294294ad3943b8b30e516a20c598d12f45d83a99a0e52d4709b227c628c31ba6a8528bf0b7152284cd1aa3446c8dd1c2638608cd18a3245e84b14a224438b51363446a9461d231cb1)))
(br 99
(k 7 24 0x2ec688a918a6a86093628c4a87110e18423cb7162126294588d52cc3d8629563641a2729862e430430c6b1562c46c8c50b135410a728af2b42ac7b0b11f4304bf0b711e1f4568c5334394bb0991621866a8cd176304648ca2a45c9d211a3542a4cd11218c11a578bf2645882c4e516c244c10c12f43046e8d91863a4ab0259562cca50e51825688f0e21ba394bb1727682dcdd1322a41f8a112a3145d8b913e30c648cd1b22f47492e1d25a8e1)
(br 97
(k 7 20 0x629b213a364cd0d52d43d8d11021b25784b8af11a5986297619a5686085a9aa2b4bd38425c6a88111620c4889d1621bc3b8d92fc34822cd918a3545d86e8ce1e45688306c8e109b22cbd10e6085e91e2dc5a89917e748a90669aa2cc518a91262f42d88b1ba2ec3b8911022ac579da0d125c558bf10a24c4e8628e113a3b4b705e98a5684b8ad29c29c2dc559c2608708cd17e19c488b513a2a4578bd1323b456966728b9)
(br 95
(k 8 30 0x668498b10561c4384af0ee1ac368cd16e1a45086f1aa608a919229c558b317a3445289d106192176214158793621c44086b12e33427ca138446870956374628498731665b85089313a294318831663247f0ab1dc384b515e1125e8a9394394628c119a3445d86e95e1a24b8608e61ba34491067077304e10608e51ba628d11760fc388e11125582f8930f2194528a90e6374708668e13521b43a833234378af14c394b10e12cc394b70e529c2f4628d11ba2a4488651622bc59932748b90931121c4518a70ee234508c90c52ac588b317a264668d11722ecd90930e12dc728d51a22ac5d842946374588af0ab0713246a8a31ba6c86485b89b364548a51762c46e8d11d23e86c96a2e4ed)
(br 118
(k 8 26 0x558c910e0ee7481b0e1314538a51aa3445c8e50ce2746c8508498972b4748ab1ca1ca448a70dd1a44a8508852345189d1322a46a8a517213a26c5185098225ccd2cc304668e91b21d2708710d11f42848d0a12945889b1460de5687098a15a284688e519a314930c11a2488dd1525d8388308c1364628d51ca2ec4a8b11a21b2488648ee1b42c45b0851262cce113212e5286c9d2126468498d91aa518429ba07b3546487712a14a688a71262744c8b31ba384a10d5146344264e51b257866952166344304e51121261761d9b20bb364992acb7)
(br 116
(k 8 28 0x6e87299a3542d4d91c2122394668b92dc14a728c118a2c4258ab0d51e4488c917a2647f0d90ba3345288317a1aa428e2182394708b517a2ac5c92a16e394a70a72242d45b8a71823745c8de19a2b4608890b729c5889117a2e4770cd10a3044c8c917a2e49d06a9b2166669461b2408668d91722c47d09318a3245c8e61ca3646a95e13e32418cd5136192668669c21823349d1ba1323646e8c916e578609222e4bb0811161442d485182384334608c20992cc9d0fa244394af0e519c214870e52c4334a311229c6c8b92342dca9)
(k 8 22 0x1c223c5487089f2ec5c8709aa1721764f9b21765986684d8a1304dd0ad1c213e6c8dd18a2e4870c9182192628649a23646e95e0e13146c8670663746a8d11723b822ce11fc394668770d6254508bd0561ba5983745787d1c2729a22b45c8688b9166374d50e13242e4d914a4982c8cd1c21dc1f8af11a2d4142709aa3245c8bd0c2176628d91ec3042bce501616c2f8a51aa1fc668d91522844a87b1923446e90619a364a305d8d93846085b9923445c8a31665385c8668d90b729c68976374ab))))))))))))))),
(br 98
(br 106
(k 8 22 0xd317639c34c579d22dc4f88f0e31ce6c834cd91021e4578cf16e3446b0b33b438c7390e11a34c7488110a33c34c91162324478d916e2ac4b8c31b42bc5d95a35c234578cb17626c6e87b31c176738599b22f4578c713a2842bc698db17c1664b8e71da264348910c2548599721766b8cf1a26f84d89138411a5783c8b32542a8c917a3644484495211a224a505f274364b708d0ee1ec4e8b7112488408911764d8489c23042bc3a96217625c6387113a2ac548891b2324708c3162568579ae3b4eb)
(br 118
(k 7 24 0x1761ba0f6708e9162184418db1426085d99633c648e30bb14e0ac4c8bd0c21bc448950f22bc658e91ae324d30cb2d432c748d615a5f8749261021d236c14895196104318cd0c22a4a50f6132598b510e1665c8b116e6f85d8d71ce2c4648b71a238c6e8e923c1a67495615a2ac658991522e4e5)
(br 117
(k 8 29 0x6e8890b339c6889b0be1662ecc90c72f42bcab02c8bb15a338ba18e374b709134e3686891a15e1dc638c935c1862eca51662f4d90d916e5383b9c215a18e7488f0fa2244385d0da2c4648e70348771e4df2143645b8dd1a239c6b8c707937c6483b8bd1be3649118431ce307915e2c4378e112a3246b8c71c65c830c5f1c61943f8911ae548428df33c1be338cf1520ce598e90da38c308d71723643e88d2d435c7185b9922b4558dd14e2cc6188d14a2f45d8e11ce4e85b85699239c638951563442ac6388d2f41e4e30df30c1d4569620f26787f14e4b83645586b136384b719e29c6b8e71c62c4cd0a7126698748a71be1665b8ad1a234c678d707b39cc1)
(br 116
(k 7 18 0xdd0e52ac394e316a2cc3186e857966394c10e326c2dc3f8339ba2ac7199a1ca2bc6685e97e39c5b8912241ca578cb136478578e324c1666694a11a0aa6e87916629c498650de20c5a8ad18239cd90e52e41566c9b61962d4738e31322ac6687397e384c708508d304638b115e2a4668770f626c304570cb1d429cb9132394d3)
(br 114
(k 7 17 0x176176648a90dd38c638658ab1522f4718dd224678559621be5f8448e33342246489916e3644b8bf0ca1ac6789f2441ece11a21962f4548ab0e12b42acaf055996448bf1a233cc30e3156384589721522dc558b11c627c4b8bf1821325c86e8c32ec6886c8b12bc37cc90c116e538408c138483)
(br 113
(k 5 11 0x3645b85b98e254698cb0930691664c8ad16e33cc10e71a65881967389b176608dd1ae30c6491e15a34c9f)
(br 85
(k 4 8 0xad1623245b86c9962e4698dd)
(br 105
(k 5 18 0x19220c588bf19a36c4d854966304324cb1ae344378b514e31c6c88d)
(br 63
(k 6 24 0x499be1ba6c8c71b62c44d86f0c23844289f14219436c618e111e3389d04f9c2608a70d913a25c4f8a716e31c4d8db2f4578578dd1be5d82ece119a23c5b8991b24685c8db182738c9)
(k 8 26 0x18e35c6689b0d729439c6386110a2245d9a21ce6d8cf16e2f4598c31722546e8658619ce284678c716a2dc6b8710cb1422dc930b10b11e4bd0b927c56835ca9172528548b11263185e95e162688588c30e22646588736c2f46197e19e19e3c8db1621c46e85893e25c274bf14a2e432ccd0b92dc579661723745e8b315a2c4679121ae30c5a8dd0c636c5f8912ecdf0c313a0b32fc5d863072104568b71ae194658450ee10a3c8e715e608668c118415e2b44689f0da2dc58861304830b72242ecb51727086f85f1121bc5b8630d21b41066f93e35c5e8cf1a22d42a45e8cf0de264cb09d36c294bb0df3743c8b31c229c4a99212e1924986f8832946d8ad1662d4378a711a39c1764f8659ae39c4b8cd1427087097a1b63445c8c72dcd9))))))))))
(br 116
(br 118
(k 7 24 0xcb15e162698698ea3746a86994a28434c5b9b211634c588a51ba364850890c72346a8db1162c429c910d925c32c6994a3846e96a0c72a426cd91c2374bb08b18e5685c8972cc688bd0a10fa3846785797a136588578e120c364b90d329c2e4a51a2608579921122cc368211221bc3a8b512e0e66a8c90a12ec3885d93220c528c70a12fc364b70d117e3c86c9721365e8608a534ccd)
(br 114
(k 8 26 0xd115a192578eb10e25c6c8930f228c2bc5694e2c4344658ad2d431c6591e0cf0e47589327c6e8618cb2f418e539421422d4175a91ba30c758c98f22043644f8fa194192458eb1a22c4478cf1824b8508eb24c324758e6192638e21ba284608651661a4478b11aa5f8cd0c318e2fc6e84599e3ac294950a52c415cc10a52d432c558c31824388f0a10fa6884c99a468214a5142192578649621ec408639322f431c4697e17a4b8d90af1662ac63887192618598eb1424f86891e12e354668a5254294b50b519230c43897132718fe14631c4c97219a11233cc312223c588eb10e24c508559ba2d4538af09138c28cb91b25484b86696623c588d90452044f87d0de2d419c991c6152618a70cd344b7)
(br 108
(k 8 32 0xeb1561f4688a90aa2842f4c10da1525c8458890d23789319617a4082ac388552f4830852cc2d4b10c31fc4781b44f96e24c428c116a36c4083f1126642d45b8861320a4bd29429c5b90e1ae2d4750a702914a6b8cb0ea4684f8b51a2184498b909f1a26b89716632c4c8810a51d42dcb1085194468ba0da23c308b90fa2349109f1dc25cad0c331c36c36ca50fe2642187110218e5483397a2c4508911726a86b88f14e27c5585299621c5a893172284608ad3741fc294428b51323c86f10e2b4388a11aa31c19c830ea18e3e8dd152668e7)
(br 105
(k 7 20 0xa904791a384c718235c35cb111617c428bf0a72945d8578c71722145f9aa1761ae7393e1622245389f14a11a5487b1b62ec2bcd52d42ac4a8c133416a478791462142b85f08f2242945f8a30ca0ccc10e7204618278d61dc5887b0a52ac5d8eb34429c6a88513e2dc214b10d60d239ca512e18e14a5c92620ccf)
(br 102
(k 7 27 0x7917e114398c917a2d47087b156294468bb0bf3444483c9661ac5b8831421a22145e8cf196244368e119c2ec708d11c62cc738c930419c508d510a38c5c87d28c2a4dd0871c238c738b319232c5b8a91ba5782f4670f66644f87599617e678659662d4578e112237a26c708a51225d8dd1c63247f0671122bcc7)
(br 99
(k 7 22 0x6b83491a26422c4784a8a7142264af1b65a84685788b1425a96e12215e4a8d711a2e85a8db11638c608a71022647d0a30ce304750e71c635ca90c11b63246b9061ce0fa39cc113233c970e72ac39cbf0e319211e538db08d2c46795a08b2bc448ad11e1625086b17e33cd504c92235c39c6732c2345488112633c5f8ad2e439c338cf18628c4a8c91025d8e1)
(k 8 28 0x36c658d5186172678bf15a12e29ccb87110a1fc29caf0a7374558bf1962d46a8c92f4eb028cbd3ac4a8431061545b8b11322b4d10eb17a1166584f0c22b44a88310216e4887f322354648b10e63442b8851c230c338af1b42ac6788f10e25c7189107914a6a86a95e324618bf1c239c458851ba2d4bb07597e19c4788308a254488ab16e3746a8c319639c5a8d70dd19e19c168651022b4738bf16a3546b8872e4588e3146384308af2a4508718d719e1864a86b9620de30c6d0db1864886b8aa1ae548538fa0fa3a85697e18635c8d0bf1ae688830e31265c8458bf093214408bb18620c328751421ae688db1922d4a509514a24c758690fa20c5a8af0fe13e688e31921d4588db11a5e85683c97a2fce104a9c63846b89f1762fc498399a22d45c9ce1862cc6d8a91ae2e4538bf374c1)))))))
(br 110
(br 118
(k 6 18 0x31c5494617a33c17c45932294409b21b25586196e384648a111e2cc28c6c8e10f226c5e8ad152164588d130428c950d918e384569061321e4488c134c34cd7)
(br 117
(k 7 19 0xd525422d990d636c3549908b1842048f08f16a36cb30b53442546894a13e2cc304af29c27c578b318236c688c71fc5c86a96210a54827cb7186384528b90c12a45586598e2c49307f1260ee318db0d6122268a517e1e4688b506f14a538b12f42ac538b111227c4387d16a294d9)
(br 114
(k 7 23 0xc11920752144e8c914a1dc408a112a2243e8df344718db0d91165e8598db33c2144f8e70de154458af1b236c6b8cf17a38c930cf15e488608d131c2dc638c92ac304bf0931422bc38cbd1b629c6c8d70db31c31c6b8b93041ec548a72fca3)
(br 112
(k 6 19 0x9d0e328c6d89116215e5689b1262f434cc10b316233c951ae15e2dc568d71824785190e1a62f44a8db1ae1a4568b110e4f8c917219e538ab)
(k 8 28 0xb91662145b8ad13a2343c8a50ab1c630c648324a12dc2dc5d0ad1dc3f8638c3234324890519864c88f0e72e424c5594a14a1ae32c9d19e599be18e5e8688c90aa1bc5e8bf11616e698c71ae548718c90df32c448611221fc2444a9a61ec498db18e2f4af06a9c639c5786a9be31c2fcd10ab2b433c6706889537c6388127428cb70d11ce4386397a1a64587393e16638c638fe36cb50619ce19c4886f0921ec368a11722a46786495e354688b51b6194418bf1ae24c5e96229c31c2d8739261b46886917e2e4488851522d4698a31362346f9821961964f8a71ae2e46788919234c548b11b621c518b317e38ccd0ab1c639c528439221744483b0fa1963c85c9061be5886593e1ce3787394e19a2743c8b114e4c86f9020c91726f95213e21c19c73956388738bf15a4786596a17232c3086f14e2d4718e718e3247f0df1c65186f8a916232c2c4bf19e2e4668e722c39cc117a34cd9)))))
(br 118
(br 112
(k 6 17 0x30c658650bb17233c5a95a1b628c970d922421ca90ad3245b8428a92543246599d1722347b0d926c2dc428cf17232c578b53042bc5d89b156688bf0970a52dc608d91422d4cd)
(br 108
(k 7 30 0x15a19e5f86f18e1842ccc10ee28c658890cf204418598bf29c3c85091a19e348d30c92ac32c5f8a10b2224428d32d434cb111e39c324678a11a639c568cb2442b4bd07d1ce5d83c8e73442b46886f1aa2dc488bd156156698e726c1ca558ad0a12dc6a8b51022a4688e72942fc32c9b0cb2ac2e8c714e28c18cb10d52cc31c539261565e8e72e42dc688e71662e4cd)
(br 103
(k 5 14 0x152176568cb0c90ad2ec4d8db0d328c3b8b930431c830c92dc31cd50bb2546b8548c11922dce5)
(br 104
(k 6 13 0x5b99a2a42345d8bd28c5685f8e731c31c8f14215a20c5b8e711a31cc10c716e28c9309d1ae33428cb90d723c529ca13a558c9)
(br 106
(k 7 18 0x26c718cb18e1c65383c8e32dc2846b11e172284659561b64c8559920cd2844a8ab13623c6f85093a32c5288d1322b4b30870de39c5b850936548284df0873344684b0de2fc558790af2045c8ad18e618648e710a588558cb0df36c718b909b2c4738a91862dc89)
(br 100
(k 5 16 0x1945c8bf37c5b88911e29c608509c62d424caf0df06b304d30c115a598608970f215c3e86f1865d8ab)
(br 96
(k 6 18 0x751c623c2dcb308731c6f85799614239cd316220438c6994e1b65a85b9461965682b4db1a62a4a503c99a32c568b50e234c6f93616e7286387908711a6d8e71be394b9)
(k 8 27 0x35c6d8e30df2cc39c6d8df18e4c8568ba13235c690931dc418698db1d45386f8d72a438c38cdf21c2ac37c891c64786d8c317e34ca106198e0e65285695212c468b715e2242b4930ad1dc30c8f14e664558831641b619cdf1fc2a4970578a11322fc2e87f11e658b515272835c728c72b4618fa1ca36c598a316e30c418911b438c2a4e51ec39c2bcdb1422d42849914e2ec7199a1421ce698699b618e718990db23c32c790cb2041426f8c716a49817cd318e1dc5095618e3344a8e71b63f84d8c31c63886b8d32a42642dcdb1c62a4a30df25c37cad0b53945397a0a513a6f8a313623c30cc70c72b428c699ae1462dc618da1c6538698c717a28cab0ad09937cbf0bb39435c6f8e321cb106f1be18e618e30df284558db14e2cc30c639ca1ca18e6f8e6196394639161962746d8931425f8598df25c738639360de1ec6f99a1be284578e70b223c498d72a4b9))))))))
(br 114
(br 111
(k 8 28 0x1b6278e104335c5a8cb0c23241cc559422544483844335424c738c32fc33c219a21aa0be33c6889e4084c9721ce3445c91e15630c4f88f12a2345b8931327185d8da1c2294688b91c63549d0af14238c970cb19e344228b90da2741185c8c91a45f8c30c325c568619c61b66a8619ae2c85f8e71a22e43545f91617e4e8708fa17e2c8b31862b42fce30c335c38c648e11ae438cb1943246b8e10932fc598b71b613a618709ce3d8618e31922e4508a516e3846d8ad1ae354679220d11c2324bb19608338cc30c32b4678b7091156294b30a11c23245b8cf1964586a8a536c8505d9a2324488b317e38c5b9621c63842a86197e1a4478329722b4588e714a2dcbd)
(br 104
(k 7 20 0x1061261bc4c8cf0fa14e528af32c2b4b109332411e738d716e304b30af1ce31c4089d2e43245b93e1922bc598d71ec32ccd0d73843245b8cf14a2e47094615e21c708d715a234608a72ec196418639262dc20c668d72cc4a8bb15e324708648e128c1bc6c972618eb)
(br 91
(k 7 23 0xcd39c548af0be26439cd918e18e478a30e1284558a70a31c25e86091a17a2ac578d9354384930951aa5a8638c31aa24c6b1d618e1ec3f88316613a5c8b514629c758ab38c1e4418a10ae0f44589311a2d4578d90be23c718eb0eb30c2cce718e2f44c9961963accf)
(br 84
(k 6 21 0x4a86f1ce2b45988f0e72fc608a317215e718648e727c39c7193217e5886a90e15a2f4930a515a0f66599e182708d707f17a19666865932194338d91c639c428870bd28c234c115e1965689f0cd10e678b91ae618eb)
(br 70
(k 7 16 0x17e678e309114a658e10af17633c588e136c38c528db19e2c432cd707d20c7090e1b62c47092a14233c6d8851026086d8cb12a38ccd0db2643344c8bb0b32c4709ce1962b4528cf1761965589519a31c3a8e10bb12632c59982618eb)
(br 63
(k 7 19 0x1861726d8e117e324679822f4538671160bd36c294c319e324a30719563846d8c917a6a86d8c31922f45785f98e17e4a8649ce3d85c8bd14a39c6491e07d2fc708c917230c7393a1b638c5e8b110630c598a710a668508d9106304648c30993342ace704c96a3248b0c11323786492a31c3346197a658eb)
(br 112
(k 6 21 0x18239cbf1ae2e45286715636c668a710a22c4385d8d719a364618eb2b42fc648b31823644f8a71b6518648c317a3ac6693a186166608911762f4668c91263ac5f88718430c668931922fc758791b24486b9420f235cd5)
(br 56
(k 7 23 0x6b8cb1ce38c648c719e2fc264b309317e126508b913e39c5d8b516633c8b0458de39c5887d13e3546788f12435c9d0c919638c5890a19e1ce658d513e23c870a136c1b65a8f23047586d94a33417e648e31762944e88f0972b4324e716a2cc4f8588e736c668eb0e31326a94e16628c568cd0c92fc5d8648d619a364cb19e11638c669323acc3)
(k 8 21 0x17e3042c4e71ae18e6d8cd1aa2cc5d8eb0cf19238c3246792609932c608c939c354568de0cf15e658c125433c608e32fc7589f0ab29c2cca50e71425e86096236cb50db1822b4478c92e436c830ad1ae36ca30b219a30419e488b918236c6695a1ce528bb0569322e47d09f2f439caf12e19635ca30b30ee1f4d90c138c1ae5183c95a0ca4b8e710e1d4598af0b33242b4cd0ad2ac334cf0ab16625c3e8b90cd324950bd3641bc668739962bc6b8cf20d951d608332cbf0c10e32645e84293e1723786099e1c64b85c8ea196518328a30fa33cd709f2fc5d8eb154c3)))))))))
(br 112
(br 106
(k 7 18 0x19e598c317e3045085f8bd152304cd03a8bf2cc7908717a5b85b8a71822fc679221425a8608811222dc548bd16a29c718a117e4f85989519e244a50951525c82c85599a25c478811d615c5f8b51c62f45395a1be6b85985e9be334568eb0cf34c1c4d90b213e2dc678f235c5c8a52c42acd1)
(br 94
(k 6 19 0x1921062ac3d8751b22ec489be1724e84a89f17e4989b0de30c27c618df19a608db0ad29c27c5288f0cd29c5f87b17236c619961be34c6d8e32dc37ce7)
(br 102
(k 6 16 0x6d8529a21ec608bb0951366786787b21c2eceb0cf1a4294679421be1525b8bf1a2448254ad1964e86f9b21362dc658b50d217c254eb1461ec5d94e15e2b44e8c116a2fc538bb1a24b8e3)
(br 90
(k 6 15 0x7385993e29c5c85392a1ce718739621ae5785f94214238cb70d91be548ab1a215e23c4f8a51661ec228bb1a2698db)
(k 8 26 0x1826b85d8d717e2c4df08d1ae338468d73442a46b90e0b135cb70df32412e6f97212e1024286095237c5c8a11a2324e70d729c1dc588971c639c438b91562dc448eb1be1826789f142176658679921926d8678bb1962446d89b0de2c42e88f0ea39cd90af344364a72b439c498658c11be2e4468e70c127c2e493166678608ad38c3acc90ad30c6b86f9462846d83c9a213e538608d134c950304d935c29ccb176224558e30cb1b25687595e2cc508659ce1b2478db0b916625c518ab15e26c6b8b137c2e46488119e2cc6184d14215c5186f07a16c7187f1ce2ecd11a64e84486092621c478970c11b24d8609622e43186b8df08f32c3193a1ce3f8678ee07532cb30df2541d4a30d936c2ecab06f98219c5f14e1be758339421963646095e0fe33c6596e0cf284578c112632c6c9a6344a5)))))
(br 108
(br 115
(k 1 0 0x0)
(br 105
(k 4 13 0x5089f38c5f89718631c678b917a2946d8d5)
(br 96
(k 4 9 0x2b49b0ad3246d8a518627c5c8df)
(br 78
(k 7 29 0x6587f0eb2fc678991921ac4988316213c4b8ab0852cc5c85714a29c3acdb11a2f46b8a314210e2a46b8b70c32cc5288d13e2c45e85b9722b4678439966f8264cb17a1bc43865986324538cf1ae36c2b8a909e284cd0a10b735c2dc6492226c6a9c617e3ac718a53443545f85d11a1c4528cb1663445189713e15c5c8d719e36cb5)
(k 8 28 0x2b4e30bd1063246d8e3196196529be33c25c5b8a519e2cceb0e31d616e4f8c319e6b8758cb0c337c678db1c66a86b8c92846691634436c528ad1a216e6b86b9261d6418a90eb2342dc9f18e17e2b4870bf324c885b8de14a5988f1961846a8668b118e35c4d8c916e618570da28419e30cb914a21c568c90c335c6d84d8db3442b45292614a659be338528591b62c45c8bf1ae1cc35c8f0eb264558851922042b89317a33c6887f18e17226c568b71022c4528c90d124c36c6485697e4c85c8b335430c449ae6f86485b9ae2ec3247595a2046d8c712e354e30db17237c7185e98617a6489309735c6888f0bf1d635c990ab334638e219638c318c729c79038c9b1e4b5)))))
(br 106
(br 117
(k 7 24 0x3341dc951ae344274c90b532c2dc811361765686492216a2b4164a727c116738cb2a42b4bd0c734c21c5b8970d62b43b8491221545e8df0c6264308d118234c458c71e41525d8c713e22c4d84e9962f43c8d31d415e568cb30c2cc6b8990e729c368950f6588548658c92cc428ab18e19639ca709534432cc309f35c89)
(br 99
(k 2 2 0x6d8d1)
(br 86
(k 1 1 0xe7)
(br 60
(k 5 14 0x2bc6f8bf16227c3b8a51a633c5c86197a32c2a4668970f61be6d89d15e1325d8bf0d73045e8d139c34cb7)
(br 34
(k 8 24 0x17621c6f8a509736c658598a939c36c850db03534c8f1951a639c950e71b64c86f8e722c116739621a637c7199e1b6284718bb12217c408d708732c378bf0a929c36c738df14e0cc548bd134588152269ce3183d9921b65a86f9a23085988b1562dc2985f1c630c678651a21b66f86f9023982ec6f9ce2449f0d31be2f4508d116a32c5f8870d63246b89f22420438c750e2324398698db1924487393e1ec459721ce1cc608e30e71ae38c689be2847d)
(k 8 27 0xe71c62ec6886f8d3254344719021a252834ce733c34c6f0e729c16a698d6122254c90af1a66586f8d317629c688b50da33c3d96221c38c6486f10e34c5298617a34c890df10234c38cb90e3304648b110e1a6324e70c117233c5887197a1c65086f1a232c2c45f8e609137cd714a21c38cc90679a62cc648d139c2b0e30d728465912d88668d31b6344608c317a37c7190a26439c5d8cf1621ce608af10214c4387b1921a63244d8a510e334609b63441b8d73321662e45a85b0d214c1b99917a2bc6887d058966344850d61a24084c90e13e648d737c508488d71b62ec649c61422f4c30cd1c665b2e1c634c344668bb0b92c46988d0ea2946489b1b62fcdf13e1c6658be1c617e344588691b6324df0c12ec378b714e294598cd0d139c658d32741762cce71a22dc334cf0e732c1127384795e698688e7362234970af1ce5c8334e71cc37c599861a64d8718be1a63786896a35ca9))))))
(br 104
(br 115
(k 6 18 0x17e63996196668669061964686593229c648b310a2c45e8a10b50d32945c865136204324c719a2ac4c8b32dc0d64f8bf1962043e8630ca2642c8831ae33434cbd0d714e5b84998e2bcc1)
(k 8 25 0x2dcd71b633c4d8a117a1a6468648fe0d32bcb11321a64f8c338c558699062fc438cd152176204518991922b4638bf0d32745485197217238c630d726c38c8705f1724784e8c90bf23cdb0c91b62ec5088911e4f83984d93a23c548bf0893345c8c72c4254428c90ca2fc324751ae36c638fa17e13a658a915a1cc5087d1722c45e8bb0950ce2ec5e8b52bc2bc338ca0ce31c2087f1521cc4e8e32646995610e2e4cf37c33c518ab1be2a4648608df26c2acbb0c912626c4085b112674558e32bc2f49905f19e3e8678de0ab29c6f8fe12a4186099a1c62f4558cd0da1f4548652b42acb303c94634c5985f1521d4418892fc2b429cdb23c1565698e15a28c5f90e19a2b4c33ac1d6638bd0de21c678db11a3345585f0b227c5b8b114235ca5))
(br 102
(k 7 20 0x34c418890bd30c1c4cb0b72046385696216e32cab044976488b90b71962e469936324e71b62945f832c5088736c678a90e72f439c990db166448658ee1865f82e49f3242cc678db25c6b9be14e36c5c8731221b6214a30cf2dc2dc6b0db20436c51912176568b30b732c39c6588d1362c42f8890fa2b46489917e4e832cb330c19c678db14a2fc6187d0c22cc648fe758e3)
(br 100
(k 8 25 0xcb16e28c5487d0c70bf33c6d8971422ec6198215a438b913e718214e334c338a513216e1965c8550821dc5a8711022b4678bd0cf1b66386d8b920c31c5c8cf1b6328358ad2c4274518c32fc35c2c8cb19e4486b8bd1961cc478af1062d42f8cf16e498659761ae33ca937c1a65b8699822fc658310ce264528cf25432c3587518e24c32cad0fa2bc588569b62ac5e86f97e17a194770a91b64c86f8ab20c16e38c6d897146244419ae31c5f89925436c36cad29418e5b8d314a37c38c9711e2ac4c8a316236cb9176758658db16a59829c4a8af30438cad0af2cc2dceb0ce1a63d8568b10c22bc8508f15a3786d93e182658568b71d6448538d31e43ac699221c62f45785395a32c598672a42b49917e33c34c6dc549c632c588db2d42bc5483ac8f15e1f44898236c378cf0cf31c5f89924ce7)
(br 96
(k 8 27 0xc30cb18c4c8bd11e1c435c5d8bd34c1065d9421f44385098e0d32ec9115e7386b95a04a986739621ce5c85f0659ce31cbf0d32d46788d1360870a92545d8290d62fc3489116e32c4c9ce2c44685f88d33c4d86d8cf1ce5685d8950832bc658cf16e1424697a18e2b46d96a19e2fc24cb11462ecd338c5984a8e710a2d4718b90cf2dc2c48d0cf2941647d0e31963a8528d713e2c4870cb28c32c38ccf24c578ad0b917e2c4db0539ae32c830cb19e36cbd0b716a5986d8ad1c620c59986758df)
(br 117
(k 8 22 0xc70c730c718d713e26c5f8a714634c294cf0e709932c4386792617433cdf11e26c5886b98e1ce5684993e19e5286f96636cb50df1fc1c6568af20c17e678d712234ca909b2ac18e1ec204cf37c698db0ad1be25c990e317c37c7f0de24c5785194e27c14e4f8df0b514e14e3c99e2a4368c715a34ccb2f433c528df10636c63833c9f18e34c578db25416e3c8e213632c890b70c732c6515629c51832c8b1b6618639c61be28c3c8c725c39c2c4c71c637c4b95a0df13e678c71c623c770c72d428c1dc5396e20c678db14a2d4d70bd18e33c698d72a4b9)
(br 115
(k 7 21 0x16e2246585d85f93a6f8698df1762747f0b71223e86f8e217a5485c8f224c34ca70bd26c37c9f0b92c431cad10e06f99659832c9d31c698b70cf2f438cbb16236c37c9f0cb35c4b96a1be2c4498d717e15c3e8cb09312237cb715a3a86f8cb18e35c5f8871b626c3f8bb12e428508df17e35c244cb19e36c3a85914e1b65689f0cb38c38c6f9622cc5491616236c6f8ad18635caf)
(k 8 26 0x6395e32c3b837cc31021846986397e0d331ccb0ce17e528970df12e34ccf1361be20c4b8c71a61546786914a204658b935c3789f14e5e838c3d8a91961d4ce83f146294568ab15e21c4f88516e6f9420911c66f89710e27c6996a0bf13e1be25cc32f45787718e2dc528b51761bc1685c9a60bb122718cb16a6b85b95229c5586d0e333c5992a05e9722944f8b316e17e659be2bc2fcc70df2d4428bb19e17e698698c719e1d4488a535c418ca0d32e4558b317e33c6185e9961be5087914a17a5a8851763e84b8698618bf37ce30e32143288313e29c548c716a26c528cf2c42e4db)))))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1.H4 := by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H1_R1_H4.result
