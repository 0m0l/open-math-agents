import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H2.R1.H3`: cells 110 and 127 are blue and the
innermost unequal reflection pair is p in [101, 101]. The pairs inside p are folded.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H3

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
    ClosedState 102 238 (0x20000000000000000000000000, 0x10080004000000000000000000000000000) :=
(br 115
(br 111
(br 112
(k 5 10 0xa928e4cc9a8949668e84a93b17a2629993f4842a45e9212529193d059172528b1)
(br 102
(k 5 9 0x4ac9a8c728e4645c8988a6a7a4496208ba325898a05d46515)
(br 139
(br 92
(k 8 24 0x4b4b88b29335549b98a2349a84f8c52c414a13b5451d162594b32ec544395435a44cd2305d9623949aa7a1660ad30c9593511233c4fc9598b23a2ecb312b0b34745d0dea58ab8e620c1022cc4ea965448111a27e25c690ae5342e8ab28a2ccb895b09f2ec52cc51512757d1ab05691225c598d623a2b858ab63945dab215b4fd3519ea18a482422f551166a192d13a5851d2b6162274a6a5639533056ab22b22f8cf54c5fc2ec28d711332c49d25a91a522864843145d962102b8830ce517617658a520568449ca948449622cca689499e5554304e9625dab20bb19e49d432424682ed4332e62c9b8c52e65ac5fa3a08eab24e8bf2422aa5885898a2ec2c4aaab611272a661435c42c4c52660b1274a68cf554274bb0f29182d2c796b2c43687b12e5344a9234ad19)
(k 9 22 0x1028e93328aa4aee8e92d24656ca287927a549510795642454d17627e1e4bd0999b6485193149a84acbd14a5442ad35242728408204e525a524a92b42742b4584479665148e8a31569993d0c74ac92935112a0890818626c8109d0ea5144894b27e5983d8d21dcdb0532929088713e1745e8bb31431489052cc329a244558bd25c93957025cc350c50da317e2f4518b4afe9f88c91211299854a5633ca99ca94859d3d25c4dc9ea7e2cc9195d2aa4b4a90695a425a54a921523c85d17a028d8120448952448a50204638a54fc5d88ea5a1e4a91292f52129a544a096a12b48c448449762b28a955151048a862ec999374a42ec91a9a246a082cd294ac564c188b2de5455504ac5d966564a6859a7e8ca8a45454450c91a52565250a5a66186afa6a5e85d8a8a2a2de5544cc8a9232ecbd04f97a9fa422d25644892b29431c999672b650c9582b65984cd5548ca892d0b35342b8c746452ac24549e88a95502c8a948c204b296d2cc5287922ab0827c8f0ec244490ae13e63a42246165244ac8a090a2ca549024b46393d22aa2849891266a9856d3b4dc2b415abf94d0a1a7e515712442cd2b0912245fc9593e45529314b1))
(br 147
(k 8 20 0x18a90a525349d87524a224569411522465e85e85d890872a8e11e5a4bd4a431c9498a36c484485614e4a90b0a52252314528469760ceb49234844fc4094729a242919225ca3a14924213a5f8cf2f4628890ea47452a2a06db162cca684844797a56c59a5217aaa8b492b4c44f46d8591121474a521315152f22a45c96227e949652b64aca38cf97a1e44a93b2a4918a324202fa465f4c89751264ec949526294d2822424fc485410a0aea8a89fa8e22aa684cca38571712fa479371765052129a5144ea4618a948999232fc2524ed3f2ca4545d933256c89622422b651c999622ac6795f0a39626453b1431621629d9234a45d46794717ea68918b897e8e97236d19)
(k 9 23 0x2742a52929a2f49b8a524a14d26e464a4a3a50cb92b64d4a095311926e9081527592111228e5ca3a2c42f5532ca1d6a693914b1d64dc2428e8db5f453cb111551d2904a9494748aa4a1622a4af8ad17217d2c4810b9474b28bd0b35ac2a54729a36c90a322425283ac90a3a46448a821d69aa5613a4ac5689318e314316b09431192865c9712964842c4a898a2f45a933204929a127a484eb0ad36d290eb51c4aca508ca56a6875a8254c2e4758932a62c53726a4553f121262081464969471125896717d5349e9d622a949652820c53ad2124a4d45285a4bd4742c4a90b12525ca5617299a7623a09f0b21245d8ad23aac88a8c517613a3168aa8e28e8e9331a42757911d20451d391152444ac48a522245f97a2941162c26292d48448533272274a90584a91e44c411e548a74842e97a1ac43829ca928c4a8bf4643141f46295511229e31419cbd23d2113a11e564598a79630455d4c887704898a5e8b34ac314585470a395710e30cb68bb22c5a52b6ac176a7b3290a5215922c4ea7e0c7a8e58c27c2a4998b193eae98a4784fa8a2aa5988a94708b2f4b1ae226e26e51caa9430ce909332c64092905d48f2f230c568a9166949471022824a44a5152b629ea39213152b09997a5541692b2425e4555472ea0ec5045e82fa8e5340ee564758a906a5148129a949693148aa7e0962b4908628ea19c5d94715c051d8b0ad3f17e0a360cb288267c2fc4fab25e93a8c85e9612de4cc9b9470ae316315214c431694847a425a9352c40b2a424dc9698a1664fc5da664ad1d13a4d4ad851d2133c56490a520929e8b10b10aa8a3b069f925272654a697a56cb2817a58a7e51d2912929e494aa94d1295a4b189faae56cb29395c413e6295b28e9585192b12a50c3f88516609f9625e98a2ec67aba13b5949c93328e2ed21147475192e523)))))
(br 99
(br 109
(k 7 17 0x4cc9094d29e50c9493509ea665c89f8212942752513f08f2748508f14a4497227e4b87d26245420d5b1412b51715709f25e4fd154ac1192449e85b845aa227490899a32448a94544cd7729e3165fca7822a99a7eb996f09d266a589f8870bf5dcc5ab644d172565e89082a6a09331528a94d2ba53cbd4e40a9454c54b422c4bd21119156295331411124d49894d2521d52507317250c4d4831262ba518999568b8a08a5454e5)
(br 138
(br 112
(k 0 0 0x0)
(br 104
(k 8 18 0x55a9a16e2fa3e84d244548b396a1264e92d09117e44cab09213e5b84f8492fc5d0892542ac4f83930417e2552911417e4a4751442524996a182146558b51132fc591552a42cc5185b89523c559130ab12a4f8d217e44d3947451c51d2b2724c459d6514646c44c518a391e2269c8969cab782e8be1315d4448a6a9222654860a824cc9f18322e22e27c9ca822ad8f0988498b35248f18f13e1d4a909f4e51d0438750a945d3d0a2594a0843834a922a5670891524a86093922e22424ca928d3f0ab14727228e575651412724ccbca3a2494d133164274a69525f94a05d04fca927c7d07a27e3aa922929586684f4aa93a0ce9688d89d0f424e29a968fa2749293ea484e8a6952baae204ead2b8989112be89f8750bea9a2749f1334b52909683e9610f43aae2312958cd26698828e34ad24cc4e9551754a451d4919aa0962156122519390ab14a5f8b712b2c4ed)
(br 116
(k 9 24 0x2d49312e2ec5f8b316e21c1a52915608629a5488b06f0fe25a22cb524c4c48ba3a16a598a397e27c1c4499560de166498b69569484b85a9525b91a06d08d2449f22e4cc428948712d45d8499661265498a2421c498896a522445d92a0692d40b34a4911511492454d1290e29083faca2fc2d4b72341849f1292548e8ba14901c91ab08a7b42a695108ba5a8e8711174c47504582f8692d45924a1f43083112a1228e8751212a4475592742cc628ab12a17e4e8a9024ca9474558ea51c5a982099aae24c8d0b54b425a116b68b20b2c797527453cb393f24abe89294f2dc29222c1e94708b2445b91a2922445d1471d408f244498b25a95d05d154308b526622cbaa4e07f08f49c5d12753c4fb2e08b14422c6122e2d43d03d6242d56d06847f1540c87316a468b48b52246084bd5d08b4ad1925411a5a9172a45cd3d0b58965f44cc24d2b25e628ae8930a95f4a3a4e16144c9596e12a31ea4a523ea9a15d25e4947f23205d46419cba9262fa24d511252624ac3098d5248d0fa14f2a24fd2b2dc194b4824c8b08f0be4acb508d45c5912a1f4254b727411a185330670fa5a898a2e2625b952b289d93f0b50aa5b9510a894f2dc49a564bc30e9289489f91a5a96d2ba11a97892a7aa389d93d0b54bc9591924a4e89f9492765cca992b25e4582dca48fa8982352f0fa22d175c41164e85b89592f18a1696a152a684ea662669e89285ba5625a29695a9e152a393f055aba2ba54a5e152998fa0391f4a88ae93a8b8c392925a0395ecaba564fc4952f12d4cc6a42cada13a5755122e2925744589f3145d564b10534a924c2349f1762acb287513a564cd)
(br 96
(br 118
(k 6 14 0x2aaa08a0aa6938a6a722722aca992d2ae4c5590bd156a38a6a560b51412b4c195521c294aea9a0e31f4a3155294870890f4294958e6144294b513a5e856939122236ca8962b2504b108949d2f)
(k 9 23 0x16a2b45488989f043a824c4484b32722442b44f8d22d4c514605d13a629391122545989f0b30b345c6914649845c4f9331594bc98939314ab09f282126a4a4e0a254a3a04b53147445b125ecb687f29a21ca08a4a4e34c750b5889a9231e2aa89a66a092f2562669891b15d098a2e292a3ae2174be96129a0ae20c15a89a9229a52533276a0838ad69396d15d09e8ba4b4b2b124c41757d14966415aa08d25355117d0710bf93d25e8998aa092b12d4c43151b09d5b5591891274c49695912d45ca8898a92534a908724a49c4ac4cc9fab29d8438458ad4ed130a4a36968a9892a5615a3091b0de61c106a3abaa68494aa8ad44c9786f2b60ab49d33505192c412c4ac16aacaa22e89084482e831a92a0a4e56418d311510e42d5390aaa3851d411591445252712b266244b50aa9476242d5595f4710a8a8263c9c8a0896266a3af61272924e47113911c5457b2b2b58aa89994f2a249c28d170611444b2a45549c838c5154445d410520f446c7f11b2d46f14f27e12f236b28076aa8ba19d7d0870e6ac916056aaa09144d4722c9ca820720c2a82488478b2a3a4a09112e8d84ed1b28e5689f2562a46f4644e44e46f14127c939a65e83889f15a51c95a66694cb823b1224abd89dada5e44595d0fa2d413e4e49885fa76999528d82f8bf038a5e2722768ca663085e916494524b514923a19c559211f5130a905049289d5e41442289323c308ad44d192622662669c8a946c5a87209895238d510fa8b85253314712d14723c5ccac93ea08438532ad131412424cd2f08b837a5e439c611d28e2a44883e91e0ca4f8998c2898a0a5e12e7193f0de9d8aa9394ac9881847308b0c235a3225e25a144328aea32ac94d1554e51b31425a988628bd24224a0e29d85f8bd27a2b53350454a9215624a4cd3b2562f5190488ad28e27d4108e4ac24ca392f17a8c8a944d2705544cd4d28249d131d459d2f2a61c68d89334ca5))
(br 88
(br 140
(k 8 18 0x1ad471465cc44d532621135345e98a4fcad89b9d62ae0ad3ac8b14d2ba242534a3862a52458a8849916122359474bc15a62966342b084b54d525130959532ea5cdb926e56c75a4ea78a685244eaae314ac97a5851325e2148b14d18413a979613344fd5b5042f462c6288551c4986146c3563348b33261c9f8eb15a4b433937062d49584ae92f25a8989baea4ac2524ed3f15b2fc9b92f46d33047a562aaa695308351c4bca312b4cca08b33b41132443794f27e5e8a523626605f85144c9113b25446a8e3343091e26662c8d9da2cd25)
(k 9 20 0x1490968a6a82a483e93d1492f46949cac852449c9f2b2225474ac059565514bc11aa89520912564cd270a8ad25e8cd1473b44ac2f51719aac85a4ac9125b8939512b2574c498a31254455d2713352c56466a7616a5445ea36a484692f19a0fa0bb45c9789699ac4ab205aa764bd895c41068b84b06a5e85e8b52669384b52716a4ed472a5311750bd2ea2d62d5711c42c8ed0710668e22c82c92f5b4aa83896e16a428c50295d5590cd0d249d3119d1575d4928baa2e3b45d4668855645d53f0834bc2f461c3ac6322c52d1702e98a9d8958eb24e978428cd54422c9591717619d750cd155890310aa3345ac85664890b88d23b5610ed19a23422d2715917a334890aaab24e93f2da2b2a885a45e9126289222e504958164b549c5b8a3ab22822ea93aae0b25656105b8b5a264ad8916b5d493a763b54903f9334ec3153f0ab96161d471274bc4bc8b8cd5442f49d04cd472f42f5591d6ba952908a48a48ad2a2a799515515a998998999574cd7d16e5c4bf94d14752452caba9eaa93127e2cd270a78bda662b498a4e2665a96727e9783ad4f4ac4cd25012651d955249f96a20c6244bc2fc8d2624fcbd96a9992716e8d852c8d1521552a4989262a25b5590bb49d170b32a62ae11a5454f25a1225aa2610653ceb0be91322c9693f4cc54cb88a912d49cba8832424fd2f02a5554cd1b08b0a3a2646cb513e4ccba93f4ac2cc1f49315953c46c5f14d49d1731529))
(k 9 28 0x12a8985e95a2ec53d2b11d056a820a20c238d2f5fcb88752aa474a3a820c29488d44cbd0c525238852a624ac759120ad5449987146c2f5170ad0474144ad44d510591844754126251c2b4eb24e2ec1a52b224475172d422e27c598a31561a445c4d97a17a9f92f25649c8912a2952103697a8c8908a095a7689d0b702e93646c46ced28e07d44c8d96e4cc4b97a266504758554a5a3653ced4a417e8d89f464558555132942f2378a545c4a8b30a5a362949d89b1d611e46c3f88b0e225e4d83f8ce4b51315145c26c8b97e21c4a96a4ac98895896a526286295127e254978b513345c768a54842b4628b316a9389d2441f44681f55d12f4cc8c88f46c0fa8d92202c9122747187f44d5108c9469883e844d2914a9997e2524cd2b15148434ceb099a524642752149c4a448825ad61c41bd31052122528510bb1891f4aa82889d2952145c12c10411242a3a51c9ca423ac5341f49117a14aa392d11a2424a51d08d2b51304848d44c2b86f1362943d9172fc23419c93a425d8949131514849fa5614a06738c448294332442347f44c2093d46cb501a44992f53ca69330ae8824cca694a2ac1bc1bc488661fc3e84f88f0faba89d2f51309491d24cb506545c4a45589f26257462d1705ead65649489314a9084996a06f2f44bca52563ac4851753c45c49d3312144c4cd1b4744f314214368bb094ac212698921234952a472825e8c9524c48b8752820959523393f484cd))))))
(br 137
(br 113
(k 8 20 0x27211a12c7d23c63c870be1523f8970a613512c9f4cccf8c1afe27204b23d3361c26a9792923abc8a89391bc13e63d5d0a3a72c19872f24584749c91e4dc152585391a54742dcad1822c52f062a72a48a8a8a5a84a4b5116252bc97e16a2fc5c8ad1824e455c9f49411e468a789b2dc2a24ecb55bc4388e86296e2449f0e918a5485c97e28c2d4c104ed474cc628544b191b314b092527c2b96211e2fca78c584889e1844693e2de4dc7f0713145a8488ac93e13ea387f2a42a45d4912dc0ae5485498a9c84f9361360aa4fa3a5ea4204f475304a513e2d4d3)
(br 117
(k 7 14 0x544b293349c8c97129a5bcb28969411526285489f0eaa89212c44b48d1212f418a1fcbd0c61d4a6a8e11e2247d29e0fa959490590fa16ea9a9a50cb10a396227c27a5889f4ac9509f11e4cc5a952049aa6122959621625b89584591a1d4971361265498a1620852c44fa9e4957103e92227a9c89f4848d2863145a8710ee254548b712e26c2c47f2f5290b30934a51d)
(br 96
(br 98
(k 8 19 0xb927d2d29a5a54108b89f0fe0a649a825244d4e923614a25aa091b4e42c4b55442d22821d539139524749194d422c6151c27c21d392a253c97b2a69c4e5414d4c1895a2e4ec4bd5912f29e1b54d25a998e10708b55fc4f48f2b2524cf92f47472822c9f0ab1350b927c4cc5a82fa8255a9e13ecf84f8935fc810b90fc2a2a782054f05d2d51d08a2781024b89d15227d7f26a4cc7f04fad6b785489f23c2821fcab0a78b227d1d1332a451053d1d12229e4753328e2f88ea2e0fa1f84f12713b2821453313345c3893e5284f9351225c453ca8a5a13e45d3d09eafea396238521)
(k 9 21 0xa79262322324994a2f42f89f04fa6a23c6b0bd1fc1565e89f224126464a55342045fa821414941523e83d11e53c5e8ad0da9a92d1d426a72872aa2272908a929646c9689f474978938bf25a1a213e908aa9692a252c4949f24224e9584fa5a19d412729e827ca492b4848c827d270ea64c4d581127544ae893a9624e9694523234c5ea82be88d8d35641522e4a08d12ee5653d2923a44853925e46496a3a4e8654c181f45fa6a51c4f8d12ac9593a12f2ac7292b30627c930d12821cac792f45c0d353c47a6a2fc978e54ec2c21e45c84989d296a4834d4127cb794f15210e24c24c6d29a9c8890a193e2fcd14d4750930e526a1d4bf13e1352fc96a9a13513e484935bc1269a91953c46d2f011d5d12e52c959390da5349692618541034c8d92f4e4a3a760d34ed7d0aea5ea08671191a6439171391a23a92b274a512104ea425482fce51524ed191af31e4dcab96712121c7f03fa364f92f4741fc22c2d47f0b20c228c8e9270ee978308be2724848ea9e1162324e43923c9d29a5ea663840b69172f28c953256a097149c9d96f153141141494549690ea9393b29a266959672e2a3897aba5f4a696f2f2604a8a4e2a4ac94b28a5c54912b4f4574c083ea8a4f4b782baa252c22464d192d254495a662a4ac858497a4e1ccb798d296514a8a929a8548a084fa7a93a5a2825c4a48bd28e748e105e9435047096f1524f98d1a732a2325e8b5a2e19d3515d56533141236159532fe4ecb889989d8fa3262d22ad332e24882a4bd27c2f4575b3525471471632d299a7a2a2292a3a560bf1fc57484b1))
(br 166
(k 8 22 0x8b85292251c6691b315192724749e9330a396224e147614b52248e8aaa921624a93908918a1492d496962584a90a393549c8d95a22e1bd190b525c1522a2604b5224a0919162514bd1ca9482449c8b5314a093d1910bf544a09614cc2364985e91d2f42f57526624c9118a1c42884e52f3025446289f1d41448d11b1ca2dc691414648908d5852908908b9332252d2c412623a27a5212613cc507e08a2522dc438c22348f030aa25886f2cc2664648b98a5048e8da5c85a8598913142ccb11192a42d49719a7486989c84487f13b1f4a1a92b78a19475fc158528ae1a69982956f1b427c528be0fa5f8b323a688e1)
(br 89
(k 8 18 0xb951c589291d2384df9170b514724e2c5411d245c9312933628e505cb0e56fc8e8a38a3a5221c748e16acd993b08645d930b9504548a396a5ac3788b11d45d211d2384b1b06045c8f294a91ca2522524783791a45c34d351225c8478e518a1f85a9273a46889486285c922908d115a3a41f9623856f0870e94d43a4931a22ac7089e18a27245cb933e1228c85a9d23846988e9cabb828e3842342d49d4a52712922e3853d23a60c8f0b91a63447084f0be475331cac785c85c49a9172a49e94123a1394744388ea2e13c4753d11d4ccb948408d25a629724751916108d3146984ccb949c0de1d4b90ba2ac4f15a172314a48469522ac8e96a18a2fa5213d4840c222c85121174485330de242ab91915a628629331854a4bb93d4b4b1062a3a72827892a8e08f2745f3a470a9e17b2722a2969724949a84a4914644d4a39d234d2f)
(k 9 20 0x2a48e941014d3322e548b54a42748c8699272924b424c814a42d624d272366289a89312b4a48b91a2f25751d2e4748d11c216a12615a27c468468fe948c504f9170a24e88d98a8e9721523a8e91a2055a6a688a08d12b25c9212320f22ac2e4b52322424e42745aaea244688d2091684998ab1d40ea5c9ca2fa62a5209991748462a524646895209f1ca11a2dc62a424e42a22e8c52424882ea825ca3a23a7489992905aa528d9410c516a18a2e84ad3302eb124a46257115626ad699531485292908568cd494688e92c4891c2b486280c52ac2895221c8ba42464a0ad22b4464bd1ca23212645c4493b17722e2c28e935274464814cc34d412e203621cb889313345d2109da4224e9c91b31412607a2d49d18a1d5690812429ca7a5c85b8a90d64e4438968de0b25f91d3443149384384f92b4ec8b961484274d12c497823a4e83495148424d472fc4f96f24a54c9a850ce545c9793b28e8c88cae25c84f8bf34424c1722f461274a905ca722ba1c45585d232474282999474e5213140e2629221721722569d93502d16aa3917071315211a258b0a384a5))))))
(br 139
(br 144
(k 9 26 0x2f46f0911722c4b593e08d0e2184bd28c2f4a91552040e2c49251f42a4439d213b26646c9f23a1725d98a172314b79261522ecb511b11e0912f49f2a60bb27c97ade4d82d474893234ae8748a797242874a7a4743e853cacaa25b4a184683493e2d4298de27656454a325e8589291c2448928e94d56905a9c611b38cb91562f42ae718e12ec9a8384bb4f413e7193524e4bcaf94b59409f4ece311e3845e935296b789314f11e4bcaf96f2969484993a08f5bd3325c0bc2d49708d0fc4f89d19a0d671922254388c516a1f44e8510f220438c7b2f4394bf0e313e2f49a91d2662ec4e9523a4708488b51552f46296212650c0b12e49a9191c237824cb119c4e8a91461c64fa9e17624c4185e1c24385e81787126a474b927a5245488524a4d95f24e44827c629369b835858b060b96045889738c12e7196a062902719524cc5f4fc2d4728b117d2aa474bd0721624082d48e9c64993504d53d2c47199a15224ce91c29880e3244b112eaa91d0a924c6289516a2ac44828c733944f89d30426627ea191b3948e9692622443944998227c548c5162528b3)
(k 9 23 0x12d09f344988c0891184214ad17a3147081751d0e318c9a8c51c26084b9931625a84c44d8e326628c9f04d93e4bc9485fb16258c589b2444c4b694d2b225a68871a6e50ca4a760d12624fa7a0915a49995525a9a84b4e327a4d4948aaafe4189695a1462663a89318a4bd1d2a4958948e12625c4628b924a4d44a8a92b20f25a93d17e2743852d2ec25a252554a5262a8846ae64cc4cca92fcd11763144e85f96a0c8926274a98ad2aa20ca197e4cc24ca318a608498504664a0b4668aa24cc6652b16a1464ac4d49f12b4ccaa98213e9688317650d3d09694d01e9128e88e94a14a23a6092905f2a49f15315157d2b15123a4ad6b3448caea3a497a4e0bf0e32441769895225e6089d0a918a589330ab9c69685da4a4d49ea36ae82ea17e4982f4a35f49795938d1b26615938c7084bce31669493f26618a38460a625049e9195545692b514a582664988f0890219264b53d2de286ad84f92711a24d3316f266288449352ec4cc4f8912ac3324694698962266748588589764cca092526a2049e97238c266a08a311a6899a02f5330da2b244852a564b51928a12b2868c9895045453d24a18a8e9724d4a687b26214318c594a093511e1b4a50aa1a40e6988892323894d0ab14a3a88c97a0ab4cc5191b27652d1d18a26a68982172136274518bb15a44844a322ac98a52234e5))
(br 140
(k 8 23 0x499271c2135266988c116629413b4cccd2869f8a3a4e1333355b0894bcb1058ab60c2a3899a6a234708a523a3a45497614753ca08e92b24bc90866a663949393f2c4ae88925e384999591022948e8c214c4598a1cab2893aa24a471817a69a5e768eb04285d97a4e4bc951494bd1764ec4295f1262ad330e329425e2c4a9935242489393b44a8ad13a3942347189d06f2c44cc6133438ca397913a18437866962548162489c66082944b0a62f4a98931566282455d0bd19a589331da304a993b22c7085c8e112a2b44e8c51ca3b52946c18a51c37a3657c3153317e2369798b11e53ca08eb1d249c4c4ed4dc4cd2b)
(br 142
(k 7 22 0x18202797e4e95114d16428c612f218209f2aca32255d1720ab294a68a193317e108a8a7a3042ac4494654851a5214327665cb19332fe3b55f1774dc57c6b28e14326658d874f53915f0c158c1124f88f175304a30a31824384985594924421c9d24ca51932d4548630be14125a498969464949b9822ba9997e0d61125193f2cc28c2e49313d25aa49332520d64492a939a252c748e51d6484a792f)
(br 141
(k 9 26 0x6334454c5313a3145d93e1fc3b8a995620c458b52ca0a68b10df9269a92564c319a32e614a519333458b0aa9464f44a8d1162484ed04cc931064f490b16a38e10b39a257cab88b16a3b4a38831a69492f038c4b1164953513d3b455d291623043b55312924a4aca19372a62e4608559da1b824c368410dc3f88f26657c4fca3072a9a5c4768b10d32dc948960be3349c9566889693513949494a8e3857715b1774dc38cca92117ea392b18b57cab95315617c7082fa520a6cf92f6cc27a4d4a39622e457c528524b14c43a82baafa6215f4b5495344c4a6a7215929a98a7a15527a558b8a622cea48b3a9a9a83a9392be7684484882f912549394a4d11c227a38460a42b187689316a2ec4e8a5129224908c51252724a4b90b90952d4a902889f88f534931020be9484992914c4a4630953b417ea4a6a28cd11164d84d4ed13e28e1262aa9ea6a25425aa48ab8d34d4af93e27a948a894625217d7509491229428d312c416e2954d05f4a43049ea6a258590529472fc9a9226892f1c252d270b10b14c4718979da162aa8c10b14f44c44a5554cc38d3711615f4c4b384c5594cc9b84dd5d15249d2d13552428d531354e44e52904c4b110c28d351da1129494d50c2b24a5311314d4768769821b42354d18c294949a66883b4a68a5344718bb1ca51c5893f4953b0c10a31729c83b4a507f1da71aaa26c2449c9562541d5290609da5e85e93e0a54e4b51c22c487)
(br 144
(k 7 24 0x276588e14f458c96a8e28e46ad23b4890c51c64b89d8b14d44697d51cb29591472f4708a397638c76a624a4a993726617a3b42ece91c216a58a4e24e6086293312e30476a5e1da59858ced2942ca51cb117634c1769a96f2fa315431474ec528e11da4a47195326e4cc93a7e27a958eb)
(k 9 32 0x2e49a87d4e4162ad93f3443145d9d26684fc0fa3986f2241f45a94d4b41b8d10be27aa7962162468a38d129e548bd50ca58e91c666825e4f424549146143164bb28e344b117a4d4cd2a255c7494b4ec2f5391da22c708c14c40930c51315745053f0a6a62a49622e4276589a2968bd3349a93910e9985a8bd34c4bc34d2d266604428bb2969b81122d45985990a94894a7a16e9a9a24dc9c8bd14a4c4979ca3ac3b417e0d15ac5456129a28c75182385554d43b5751412aa5449a8c51da4f5310b20a50548912945c4bf98231698a6a27a46852aea688bd1c2262544b118a4f85354926226227c5a9a34f54709ea66418ad1762623b45f93d2764d44e8e118a2ed3902624a8b117e5454d0d32729a8489315045fc58a7a164d11d63b4a18e14b415b524689354c49c99a1da09d27cb10d34f455c9529e1daa189897e948528a98baae29682342a65fa5aa69414e470844a5225a9e864c9ea6251c751290913b4d304b57127c5c5292c4344cd1d6cf820ced09ca66608b88b34a434d311290933b434d312440d69a93b25a4a4b928e1fc4e8c51d629258a5e27a51ce91350f22754b49c0a8ae2588ac8a8972409432ae14a57d4d059962a4850d512ea28ea691a688ed16b19a31462457d4d143089504498511a26683a966588cc94a2f4a99471da55d3113d4bc4b4c10e519a2f4568b11723045fd270d14c4af94f25e9a8669272ca3b4608bd25e4d5390b316e2d4558b113e57c54a523a52b0910468a1a924fd471da4d53127252c504b91c64ec9b9532563044b428ccd13a1ca468938395432a649c49902ad8a08ba26a26a9e8ea1021ca468ab0be57c95966073234959332be49ca0a9a26e4c4bf09d0989126696208f27c272b997e4ac2c8b326234ca51da6882cce51021e411a6896a4fc568b14a428658a5e0bb2f4e91d638525)))))))))
(br 93
(br 139
(br 114
(k 8 15 0x4984f4a424d1d0dea18d21a46f2d41ed571432f451a52294a904991d0ea5c9312fc5a421d2950418a278315212de379323060a52fd4305494a5444c893a42a984ca8a1323289091d0de584ac9512e4c119e11b4ec4ed5324e146a092b12752c55498aa230a26228ccf26a25ca795f27e545430a694353c4c53f17e286679454a4c909488d4a46f19258413c3697212e4e89f89913f3243f07713153d5f061132bf85c9292fd4304a53f2a249d4311629c43aa60bf50d5b0c933d19)
(br 102
(k 7 17 0x8a9620d25887524c3787b0da2644d4315410994849f091897274bd05393a0372c43a8630fa4989912412a4e84b97a2b9822323988ca620b14d4998c52b6037a625889518a4ca360ea2c4368990ac9322344d8c526a1624d490a821829e93e5c8e3)
(br 138
(br 112
(k 0 0 0x0)
(br 100
(k 9 24 0xa48912523793d55cc51624c44d885182149252b695265c4dc52c6f1c6a8894af60c54a461d492821c6cb951534c484fd3714954c4dc718de4c49489f95355d750ad93b4fca58b594f296a287e3162525453f3125ec6094109e4c52512313f1bd7f0ac9372aa68ca29572925c4a58be97156ca99291c6a8a3624693894894aa24dc53c5447138c524588e32a44f425246c8726e504358ca6281b4519451225049686b24a27a459c624ca9937252bd810a2c460a8a8d8760e35d43c8c113146d3308daae5acad9332a653d2706088daaa328e316627a628a2a620ca9ba7e4f8ae8a4a6e246505451c65d49482a58918b49c2525486d162544ac86a4dc9ea3614550446d790b212746d2908daa22ceb692705d1451c41c46d5554911c55c94854c38a3652ca6aa21622a8388c6266bd9411ac1825444daa623a5442fa0dab3b12a98aea7e1935455b2662b6c5a361529b92915349d31098aa25ec4a4a88d630493a4a5f85049b26249ccf)
(k 9 16 0x1a44da42112a882d43caa25e8a094a136568278bf93d4fc9084293e628aa89098a0a548453849a5226429e5e890a523389e0cfac255cc4a42378b39550fa3149f1572364a4bf2a42f44995226c378bd13f28ce30a90e327e5a92513e908908ca0ca6284da822746792229e4cc8d85297e27d310bf09b2b2948732ba136a989322c26c955b4252a4aa201c4ac8de94aa25e89496b11b56495a6211b4a44a4bd16627e2f53113e274a91231232fc678a549cb113725651496927266524948ad1451624dc91296484ed131098aae0894c4a493f46d510988e69994b0875eca082584dc37a824fc5849d29646c8709193e4dc8d9454f459c9ea626282628d979296a89410fa5f823a989492962c49197e11b4c53f18a27cbd95204e897504a289994b262c49322245495107313aa48a9a36938a59550bfa4e919331555f4719310548e65444394f18a38c6252314f14f48d2758429616291a8a4dc6283284faaa4e8629c6b5925484c1)))
(k 9 28 0x4fcab86297227a5049f8852749b84f93d2be2fcaba8627e0e69e94f13e1bd5327648c21c1f88527e554ae8c512e718ed09199217e4fd2916a24657d2114630448c59c9493f1649d92d534a32449d92315208d244bf2b25845645118225a5893f55413ea49452525dd2b24a15723416a46a4a1da948c5abe1229188ea7e25a544711ac62862cbc8c54fc969672a24ed2109f8959623b89f8ce29cb38bea420e62788708d1625644eca309d9462c4ac97a17a9084398a4f8b393b27e378258569522b6a897e989c6076a525a4368992f45c8b11924949a9311250c94c4428489da2624b93509f9222a44a8bf4a4568c5076a52564b95144c42c4911524d45faba2744a4989570ce4ec918b909d97e4fca319227e4b8872d460cc127a04bb060f25f49f09e2feab9972ce63ce317e27e378ed27a57d2150c4995315b2624f4b785449e9310da4f99328a9b860a4655ca98af8a52b6286bf80c64fa4256c4293d13a9f84f87e14656c5e8de1469690e09fb2627aa9b3e5bc730548e61291cc7713e5f823013d512fc9e92313e56c4b96f6cc0da294af8330e625dc70de48c24cbf12c21c12cbf2de484398830934a49e957346c58d73851b09f826ea793f4846b98256c46d2d060aa621c5c94514a56cbf384948cf52c4fc60c16f27d8b12d1b11b3661184f8bf0dc2424fd1b2de4f4a294117e4644852d26a2428ea762624849f94326a2fc648af8bf4b418a4d51b6a43791d232438af96f1434fc9693d26abb92b1ae9989e8b9048d3f0bf5fc179c25bc2fe52cad96f2ae70b4657c5d4c895f27a2f49f46c599332a633d27))))
(br 138
(br 103
(k 6 16 0x1273253b2b24c429a9596127254d4713b4a4a08458c916a1f49084fcc38f2154bd24e5d5191366242c4b526410e3242f96ab6a4623216a919d6162748e1)
(br 159
(br 113
(k 7 17 0x909822fa42504c50c5674242ab961554234584bd464224a0871152244b71a6918bc8b998a2398b0958484c526c2594f48c324628d634cbdace1b10ad5644892d48c5f9211462c827691a3234c9e8a32f6999510bf0bf4645481446b0515555108c922324698b25844742fc5f16d2a21ad3b3044ac7105aaa262a360b70e258523182544e9)
(k 9 24 0x2563242324894115a1f46292148c464314b528234d270c924e4c4b11d238425423a539272521468c93311d4ac3599212917e548d32d44a45486b2da5889598a3b427628d192722a6a891d2522c4bd0c908e992988a30c51c42142f87d14e60828c9f2945686d16a13e5881323c8e2272464c10c12fc4753108d2c4a911923a0a29482e9924a8cf887062a52183544c909b4646092668c93a561d8e146c11946c9c9312c65fcb98e551c5992103255351d2711b242a288da5624e18b46474aa6564998a48a897a2445885ea725b42345e89997e2c44aa324951b0544bd46ce08b718a236999a51a69886297b59ca792b4ec264a39da05ad734eca58a5ac293933504505371c22a20c10954c51b17b4ac5457d2da4ccc92823a49088da4e8e81a5612ae494a99191a60a90a9474b518a2f476a361da9b854862a32324a9a663a470a5239849d211da0a948d5d24e154ad95306b4e4bd9925448c862a4234ca588c95d4ac2824e48c921314c5ae63b4192504b89a548d1d4dc1252c4aca7634c9994d0b8a9249cb09210c9504ac8609621828ca463b54502fc9109d88d2a55132459c950c90da5a864a56232588589da2923143e92b2723b48c9821228ea361275146491d3a4048d672446291a4ac1e992504598648ba49c9687d09f3a490892962166484588a911b4749696a296728ed4a4708ca05651948c145212b64eca593325617a8d85e98a2c2668e52645a89083c98a394a90a9544494524ac96a46c2f4b3a5233449ced1665888c82c5192f4264b50993b4910244a9a824ac464928bf4ec27ca349cac93726613208eb58be8bcad69388cada27622d570e22a42824c9193142648ca72232998a0a4a34d2316d24e8e88e92b15209e918fa04386348c9914a2b25e82b2f65446994e0be97a8c96523a17e5493946c769820b10c54a5231a65eca895312916a48527129474999d23849d))
(br 95
(k 8 25 0x23a16a9489d49c0590fa49d490a8a92bc9312a4708949472663849f46c0565292a426cc95242f224caca5a4e49e9255451b2f63ac70ace2a64a4718eb1c2a78a49331622d4ae89d2a6b397f2b64f4236a4ada5497b23254475977179266275272ae53d3b0c109994f2521f4a95242a5314dc2aa292164a923216a3587d13a4885a96207d0aa464a93042a4e92823852305a81f4c12c2939322341612329b98227ca51710aea46939591234cc48d411234a449d751234ecb116d1829c8eb1da28e4ed25119266748e14841523788c9252344e89b14a192938b18f624ce5)
(br 167
(k 9 21 0x548a68732f4328a993b2964cc9c957484728929590e61622cd19292398c1272a68b72a229aa39651753b48ea56266464398e51da474969395842c2909411d29381cd5362c246b896512b5343252712b24608d32549165484650bd504708ed51413c4ac7582a521232255231c22b89f12108b292918950538de21c519ca328908ed123505270b1a562429d8d326655c938b11d639a6e0588bd18a3a470a462569d82a5573ac1d69592e2ae728de0249522a275a562a69d8568a498a4848c8d31c2918be0b10e12c6918649ca37a6e2562560ad2a5492429182b5234dc4ad3b0492a64ec9294d27215cbd1513944f0eb1613947314b1522ae484b12a6254518e90b153472a4e1273244aceb1d23b4708bd97a4fa521472564f9592a6504948a296b1195849c854a5234ca5890a823ac9d8be252278959da2525051d0d306289e5e5490a917c4a82642556d2522788d0c12a42c66088d4652108c9662da4f48e89d94a23494a421f4304b119a4f83151914b1624a52123a9582c519494159182b08b14645040d628a3225c8b119234164a92ce2aa2a4b70ac93d2964c98a232928b51a65ea463a47093a038a46b898127a18a609610584c548d3312b2769085cc9ea4674869a82544e3)
(br 79
(k 8 23 0x11b18aa483e93309924a46c46d2926e14eaa84cd1b63cc90873147688e9823352b1332a20c91c248c49cc146c48ca9a562362baa4a3a50433e3851b15225654c4cd7763cbf92324e4dd290ecbd08d2cc1a6608b11572364a446933554465792f42f4a71a6918609da1f448c9d8eb1a65982c4c11414f43ea4e0a72f4a913d314668e91c24e815204296e2349967c58ca4aae4652312351c33eaba6e04ccd38be08e9d9375cca994724acf9bf11626e1c23e88d0c28d61f4549322c64b94763d270851332d629d8f4ac51c2c6a093b27a33e9b9470b31169387d48c7585283e96295afe3b49d48413d16259d232ee26c75aa61669393b26e2a4324588274b3304768eb19a16674a921923151b0950c12c44dc8d82e8875547592732410a6488c982234938b21523e8ed0c123649c488a931466a5614108c93aac9822348e84e9624a44cced1d63a4668e1484650325672aa8d8458bd48c46c5498a3a4e3)
(br 39
(k 6 15 0x94a364ad672664a4a68e60e6a984b2c621cc58eb55c609da574a488b17a2a472941266bb899b1e4745dd230bd4ec2c537)
(br 89
(k 0 0 0x0)
(br 114
(k 0 0 0x0)
(br 191
(k 8 20 0xbd5144ec919532747184ca522b28d8a926e769da96891a7253455d4111b4ec3b88b27a2461da94891a5a4ec9ea962364a93124e51c9b818a325790912625aa92146325371315744c48d95d2c47495224e4dc324a3a361a64652311b1da948464bea7648c48d2926e3ad531232767197a1632923b49da52304399371d638ca982e2ae8c532a9b9652b2162948e117a38d23147282574a98e31daa8a421292424e4b52ba16a22c608ae98729c55d2119a628948c12425747d0b3a524ec9ca620e348c56490a522529c84ba9a15246c608bd1312d448c7591b3144a4b72f6545672ba49d7909528e2c4989da958fe17a12106297a4852911938d230a91628d88d82e92316e538549190cd0792a57916e4c88daba16e3ea563f8548bc84ba429495d2364ac4ea4e1bc5f)
(k 9 22 0x11b252334338a30c62dc4388d8b754c538589331c64a49b93b24659c771311312c46296727a21d2b11b12b5e43e88dace48ca48e92543685186707693a46d2724651c9b85f07726e418528671ec2c4669230ce4d88c94e19a5b8872f42c65b8c10c125c9b87910e24e338938ee9092559c8e9292822ce9998f2ba524a992b242162a386d0ee1312564cced23a38cbd27648c46d371bc26424cc11123a4648e107e24e4dc770c119c51c9193b1c64a52114723a48c9d9272525b8a710e2564a4719211bc2ee959371412521dc58c6749c4a41e52b1bc4a5210671cc9188763ca98bd22ced46cb1182234628e10f621c648930932b45181625a93232443858926484448b712728c538c60b1182324518b22645388a1333b4708c92562345b8ee0ae1828d92125232455ce31d648cbd0bd1b459cbc99f26e3ac9888d929182939230fa3a49513714d46c4dd492c24a4a98e314e2f48b17525629a2c51b0e6236574b195b2a63ac8e93b24633e9597a1334dd491374842652912b38daf09113246ced12a588588de4f4258668f62247088d19221c4ac9312b2d44a4438994842f45a9472424b88d9462dc53b1e3f8a9))))))))))
(br 140
(k 9 30 0x4fc1621594ec50d412742c54d27c50d2126a14e398468c5890a863145644d54111a9992b27cb90c11432664e9310991ccbd334a98e326e34c94867d41394758718bd0bd242698589d651d2304b4c92664f97d0c622c9097125aab95d256294b795b0e350c9894915d5441c69d92125699ab217a48455d59256b286f0bc8c54ec5bd331c22765cd952fa30e494ae93360ccd8234e357cada7e0dec789d96e0aba8a304458588c11169698f38c9c89da7e2be9595118aa689309f2fe1c66685397e15b6449992119a66d3f04393b14e998998a614e4cce357d3509116210a909353b457438c4aae609b38d6f28621c13e2425b53b38c38c5f1b33144daae33e27d5b2c691855d232be3b5530588bf2b29f957152544728a72de3b5290e314d19a2f871aba32e50c1dc9f8c138c2f8bf49420c3f84629c20ca983792619c5b8bf14e1fc7305f0bd3344a8c588e29cbf82f8e61fc3706f0e32864f89517e24262ac61320bd564908bf1450bd4852538cbf88b14e9d85fc335250d4bc8a708e1646287f17e4da8e13b26aa1a6e0c11162c4116608fe17a5294d5bc3b85f2566ba3612157c29e909a61624849f11b1fc1325c57d172504a699a236958e51294fc324cf0e52fd27)
(br 141
(br 112
(k 8 19 0x7f14a25c1f8a989e1bc5f891ade55c5bd3124a1452424384eac628c630636cc0e4330a64cc51458899a422fc5183724e4984fc6313c0e24e92107d2fca39912453509108733215b28a9f8c66cc5b5634d55312d12e48421c5892111213a5ca7e32498a521824c49b93508d2e51d27c17ea489694a17e8e8afa620bf1fc5182fd4749c9f95348c08d48c4fd312fc2d29f96227a3ca5217e13e8e93d2be514989535741220fe5f8a209d4fc1e55f17e4c48517212658cbb92726228c9f15a9a855cc1a622946093f2520465bd230be13309d4f4608be2345284f51d4c4c5831ac64dd9f1ae909520a667c2583051d4dc4a57f06b51c58c909770464c56f1471ccab89aa4e24226abb843a5262ca6947058a6a51c518e62da51d9f09ea4651d274fc03321c9f10651c27c4b57cbd)
(br 144
(k 8 21 0x6a859cbd27c5c8cd07f246294b51352da2d55f069b3e21c9d8c6abe9982d47f68c18a4d49eace48cb69432763f98f0ee57d332a627d6f04c4b10d33049597a1643046d172172304950b38fe35c3b9b72a64acc793b2a451d5f01fd5f2a45f04d97f1fc8b0d3135544c196f2a648c9d8a1a8e38c9996327d5d05a8b1182ca82f48712b4a48e95f24654c9da669f84a8630ee54c4584f2fe2a42f8b788b0469163142c4991726a8fe14a3548e8b10b12d49986aa5221c4c93b4fc28e5493523a4cd5f1ca1622462c44993309621cd50992e46093ebc8588992fc2de0bd4fcb7b1627e07e3989f57d350be16234c4690e1732869a9b326ca999f1321822f54715135c57c58a762665fa4a13b2d4ed)
(br 152
(k 7 21 0x2ce9d97a68cc7838cbd48c2f49f12a4fc24466a6a22c4d4d518a14a56427d3530457c9a92754c2f42764c9354f4ed02c4bd3542f47916a9482dc5289b2f44395916228c1da9a8b517a4b46092a524c793f17e1b42f46a93528a55c5186d1223047192d27c4599219229cae8ed16a54c60a5639426627a2b460a7e3949513e2664f4b10de2663c8b51462fca917924a5751d)
(k 9 30 0x2aa4aca6876a6e26e3b42a53d2f23949f8c48b393e3b45e819a7a1262f44fad213e29476893565352566081946b87d11224c5e43d052609890822e5251351da0a1a6a54d5b1da4dcaa8e53045c92b28e2a49e876a8ab8876812a27cc117a14495a664f46289d1ca2a476a6a5c4a39456044f45495526a27a244729355156109997a29c458ad18a3345c8b51da09f4d47693b24e54ca3922494958c154454c9b9470c14f44e8b513d5449f8b92aa394958a928a3084d46089daa24fcbd0e32a22746293d18c3684ecc1091182234498d51fc9f89917e4a88b02c8cd3046a8c527c958e509f2a448c4ed6727a35c6293558413e6097a2445689d152b395724e57c5f93f13b3345a8c51ca4ac2a53d28a3089a97251d490a91824f47123a4b41511ae5e93f1da354628f25c417a3c82449912e29d4b1164fc4f8d617a2445692b16a4fc871514f4518cd0a92c24ac6686b10e24a4f97214e13b27ccd0f22e45685e94613e9584f94a24c1fc8b1526085e8a91c4728bf4e45d49a955135644a29a11462fcc09610bd14e2a4c128e4b4a48a685127650cc197525654ca394924a4b45f8a32b22923b53d182a884cd491c417a9e891aa61b44592b16a3945494728a524968c22b210a4cc5852525a6c46129667c5a8412d21b4a284382497a4b4279221c4608a317e9c83e895474c91512c450c6a8b51462fcc089992514629c9f89716a355511da3944e8c501ac5f93e28c5aaa2648649532565244598117e4c82fc9116a5484d44d5790a965427525354648998bf4b45a96204392d1522fd6729628c5886f24413eb38b1152524629432aa4ac3086f544728ed16a5c89f897584135152524aface5545e92b2c2998c50de2664c9430c93b43e8b51c529))))
(br 95
(k 2 1 0x728eb)
(br 142
(k 3 4 0x959d63949994f)
(br 144
(k 9 26 0x2646a850d471473ac988d51a65e8608318772756f0a393a34d652561b4628e30afa8654c54a862e4949632fe3aca9a8e4ec58c5493b2a69586d1272cc718e51162f89e85ea762944999f2c654ca58318c51529589e4cc38c6f26e28e514ac8b91d635404f355354cc9b8e302f9a63ac7194b28649d290bd26e4cc75a7626637953256a785c9291824dc958e32a62569d9330cd49c5d4959d62a47f13328a1732f4eb1c2564b182beb9a8e54468d35075a8e998d314758cd50eb2924f4a5a5250c71851ceb2829583f87589e9b875a7654c93a7e0c11a64e8b32621949f8c504ea86a3834c9d93a2e45993f262938eb2564dc51cd50eb4cc0933ac59967116544d51c23145c94327649d292a638c9f0eb33c34ced064d4f16a6994b2e655c9397f2de13a18c4c9624ec948a516a2f41f8e90be5b9272ea58c54a8e3043accf92731e5fc548fe1611aa668e91c22a4338791823acba9634f427c6a8699525b44692716a3a4588e11d6305331331821fc4f8b12ca5fcab96f09f4f4a39371bc4f53f0274993acab8a51aa3a4cb8b6b122d47092733c304c50b538d23)
(k 8 30 0x4fc95a8a2dcad932554a48a70bd50433d3d13f2564f4a5a6e08d48d2d2be53c48c9f14154448d311234d4599d62a42462e4448991924b52b15238474a7230499813327c27c4d53f2ccd53ac5e8e91722c4708c12be48d2524e05c91a3049512649ca08b713211a38c254989322746a8b74ac9c8b104b4b91329c8275352b20a3a6a5c93f5043498209d4d44c941494304b11aa26a26a60a6238c9f04c93e748494c10734c44c4d50b7a4a4e49d1d238cbd3344fd290e313512d0954d4a49722a44c45497a5944f816556d4b53c7489f2b2a28ae94926a3a5370438954b4e348c14f0448925e85f48c4face4dcaf93d27609989f59caca469aa520954dc19d530a50fc4a54f2be14a2a65e8be5841e4a91292cc4a49f0b32e52734c2522754315a294b689b2a24b4a08504c94ace5))))))))
(br 117
(br 103
(k 8 17 0x22c4aca996a27c5189917e2ae49cbd1412c409f2c45a97b5ac629574ec29c4e8992ba0c65a89a92627261ace2a61531cca097a0e69d9832c630c4ac5f8c313e588a694ea386184796a16a4b8bf146a185889f0b116a9389593527453a7e0a32f451cb114728235cb54dc4844b87912a4d428e4ea4e1bc9b8b52e413230c9d12a4c89b0ea29cb584d893a324f8a389d18c22c9509d13e428458c3282464a1a5609f22cba9025885c92e13e5040aab693230c1e4a7135286286b595722a49c9d2f459c9393728c164a196a27e4843893d47523)
(br 138
(br 94
(k 9 22 0x3254f2f213d2962c45852153c282a48fe29a2b290a5e628a68978fe698535530a3a9255454d4126215b276a48fa5e451c64932ba8b0a6617ea58a3a7a29eab8a7ad60fe5ac2c245a9e15a99a5e14951cb897905893eb5854d5514753d2f48467c6494b157524b549c149274b50de3144f83c8fe2aa4c8c394e2524bc98891a6e2644695130c524274978a712e628d34cd1b051dbf13b0a39b31fc5ba6eb789987e1a6278545471bc4f85ba3a23a4c462b1e13751d7f2468d859d3724656c534918fa2366293d2b25e43245a8d34c52f29eae8a785252329a93829e91aa69b8a78b08b35049e8c514f53453d6b0b74dd471491492f2ab858d5353cbfa5228e8d893893a8e31469a6614948d6708713a5e4244b11552f21f4a88ea16e3584e96a1fd2f23a05352f4dd7112f474c092f162274a929e5ec69ac228ea885baf218aac94b2921a63154502b52f5ec699515044f80d42a44b6244ea664f42b52357449c5b8938a4a8e28e27d892b2b088eaf63152144c59ca38264a90a95745a8b14bc1046f0bd94726231244d672425493e17916a4cd672622cc8d17f155262458b312f152618b5544544588a70ce2a2aba9e11613622c22d4d1bc4382f0c91522742e8fe2cc2a44b8b313a618a71974ccc514f2662d48d91d49d2b)
(k 9 22 0x14f31447a4655416262a8e2364cca6a264c414d53cc90fa9384cc61923534b68c916a94844c49d4d2524cc618495131a64a4505832625649e84a52751c99aa6a791d2760c949c8f2cc01fcc948c3251b2a4a0a92475670a39621412c5291292829993b14115209509d264519252ccce97917e93931266a981321f4b12cc3a88d2b48e8a4ace0ea91858a364f81a31b51b03ea92589132622648e952ae92f12f0274c32a42a48d0a9048a5e23cb513a29c8b1512da4aa521265649907f1522cc4a95a1d44f89b947159246a78bface2e2aa829c7f6fc59c9514f6bccf853cb891611647b1e12a31855d192661fca894714749cb389d27c27cbfa3613659caa8ac98a1164484a93212a2b4aa84593a8ca5e0a7a8e0de31493847a76b88a3a9218a918fa464a88a38ca8de11262a5224c30caaab2049ace4792f234a9129037afa0e6a395953cb32c408b2f6548890950baa8a5e11e4e8a717f2cd1d167021c4d92a97abaa896d24e214ad0de244478c526608d0a8a5e4dcbb8fe5689930c24a4a88989305888f3144d9161363157b0e29796a1164cc9295712249c9f0930de55c4585705692620c4688513204f30c6f09313625c8d9870ae254b511d11a30c3a9160ea2546291d27aaea5e11646c5342c96711e3c8ae92a4cc7f07f27c589522762a233e9293e598544751662d4544b112f0cb8b52ce4b854af62b458a9a628a6a4ea79929584f452451c7d5ac5f52f13b27a264948ba2c2137584978b715251c2a5670fa9184c9612da9393a2b22faaea565882745848c92219cb125627c8d24a47521))
(br 137
(k 9 23 0x24e3245893923227a969660f24944595f1252742a53d0a935416a4bc3f8fa1754d0d54b52901dd3329e94894a826545c88da4e54428e46d294f449ca798a14f4a5232725e82869995125e524a29392465e93d1263142f4b357413926e46ca72464bc588c524aae92d59c29e9e89912749428aa08b511616e314278538bea781623f95f5045184fa9e29e5e44f94e46c504a794b2745e44e96a5e84f8b549424e46ca897a24e2cd4f32a16e92a9294896a320a717922c14e4597a2dc53dcd14f68c5e59513232a5a8b32a294952a98c782895529aaf8d52925149e88713250408f16911a4f4a3952af85e93e8e94111d26ca794e49c2f49295127a2a4978cd1723f852d1d2aeac9272aa2bea894f4cca992325e17a5a53d2e2524475411aa4e93908e95f4cd2d0b3266628545412c429a2cc9294f14ea8a3213a2325982cd5712e4dc4ccb523c53d7f13624c46c4ccb357c2c44a858926978978fe29e1bc2745a91e1fc3b88b29c26c8c95111a2664b89d27c57cd5099899abeaa94f11a2ea5ec7d09b14e628bc8aba9e57c459665e8538554b511e27caf95713a6fc538538ea2eaa5af212ea789794f54411eab846b3e2a21d55f16d29a544a298353c534774cca94a52b0a092229e504cd9a10ba6542c4a0ad62d6be8a0aca25646a7a13e9984cd6b18a5955f07f2644f4d5099a72ac84f86aa82a9853852ca757d1d04fa7ab783349f13d09e9525d4929392b2b8858aba162668a22e416e2cd5f13d2a4d504897d256588cd15d504334a71aa4c91d02f2c48862c24dc95abe5386f296244275330a913e5885884e8fe1f527161162a18488458be6297a09931224ea79432c48e858a821626293924a31a8e097234998a70a7099274bd0912c40fe5e8952562144c91d16227d990b126e9682f44f89d505750999225482f453a8e8d8a395f0c52bea093304f53c51d6f0b319cd54a521)
(k 9 27 0x2ce2cc61ad654c4952b0a715d2f4274b315226a14e668a91412245ca424e449454a6e9e85389aa5614e9093724c0c351c59ad6534a09570bd52c9b9531a631295a620d529d2d0954bc26e9083f82a52127e9a96d0c64bc484598c32a64b4b7276234a193751c484539471529596227e2f4588b326216253ab613925e1e4a48b107922c548b31472f49d9370a39aa30ca793925e95a4256cc5095a7aa880fa13551cb109f1ac3f853c9131458c9304ea9e4c8a088b4ac54c27d2b16653a4256c27a59a4a4ecd516a94855421c9498a2349d8991892a4b695f28630c5f8b948404f93a4687f354648bf2422e45a92f28634d2504898a18a2a55525655ca689aa5e4e4539512be50c9897a998908cd4849e8951524ac5e94d29227a9a96527e14c969620fa628909162d4ad95125249499a4e1624f42c2588a711a4ac5c89913d484648ad27c50c5889ea425e43597a4cc5492918a91814e334468d54f4648bf17230d3513d1aa2d4a90a70c34d52b06aa7a908918618a70c34853d2724c4ad87f2a22d4bd053899256608bd13f1672b4d506aa6a57c979262fc5c8b54cc29c619471591725e89909f27a186ae8a71169089aab65444d52d16a13e484968bf25e4fc5e95f28617a35c4695f2864ac7f4cc1aeaa84ea42234a188f0fa549622560b493e13e5e8a733e9993f2fe57cca829ca95e413e5396e13e929aa2fc6184796a9484c48b25a4d42443555d48427a2c44e8a70fa908bd2042f440a6614e0bd2ba588fe57c9788f0fa5484096a30cc546c12f2d52b1668e919))))
(br 114
(br 104
(k 8 23 0x28c5b8b28b723628ca52663045c46094d4d44085489d146468968a52e455c1243f9152a44eca3266648b91125c4e29b124a5841295931a968a68c10995c51518d2341922a52d1825748a8c222a3a89d07d13a4945f45a9929e85352d4e43256509d0a9304224c929e9aa9204a91a478969352b2528ac847a6a2662ba96a9a07a8aaa61521d4b29495843048108f08f08f454b310211e5a99213628ca68c14dc16656c408b710e9694d2e5510b496e23c40935146272454a50cf0a523c5a96616e2cca70b89660ea928cf10e2049d26e22a26a8b89ba4a608a1925342334b289d0ea25a49d3d2e54105509129a0aa1eca902ea9a4b5152dc4e8b397228c21c4c89d224244214690b9ae254853c5f09c4fca314d6245ccc58a6274b30b31274fc158b787a166278a90f65a83f89933d29)
(br 100
(br 137
(k 9 16 0xb88a888d1529a8b08a69511c51d0a90a891b29c549334d48a89997e514c109728a2665154d2da4f41029d9692ae968a78c526e8e855c5851d5444085493326a60853d355c4a291e33d3905348d94e9a89994629a9689911b4541f547060a6a454b316a06923c678bea9e8e88e8c524e5c9222e22e249c2254327228842b3a09517ea697704cad2b884795524e8a8cf1c429a4b8b3514266a694333a132b883e89392a2f6b894353c25d170b512e8d8b4843a9a1ed4524425412a5a8a325cb88548952cc2cc4b97124467ac20bd14e2e49707a2d44a9452052908f2de45c6144cca295308f30aa393524411ea785d5932de94aa25988e8e231e4cc6f1020974a49c95314a17245ac2308a7aa2598a313529c8b91e14328e4aca9935236528e209e46d5f04ba9e54c8d99f0a522eb78de14650c9c902bb899861a8e26608f64c6d4d42e82649a91e2251d1450beaf9821851bc8b8c30f629c4597e0b7a4e46c9592951c9c85dd290915ad4f45519)
(br 138
(k 8 17 0x45c8f0e605ba96bd8b18a7aae53551179465292d645ca793923c3289c8e65241cc53c8f46453c98a52505530a59514a4ae96b2de30ca095322e9f89494d0fe232b5a4e2624a45a4a885a47328e5754b0fe548a515d20c544c32829b89585756c14a4a48b03f848aa639848a5230ca70a52144dcc112925c4dc5e5291892ae988399392523f9529d85388c84f51725e4a41251d2a5310a71845ed5d155045d892a531054a625ec510c2314c30a92644f4a68bd132262314609492525eca716e464710bda52314a491916e2922dc11a474494c48c94e48a362920a0a52a8a762761829c951292505892325b4a3)
(k 9 25 0x4a5272d4528a1a824e42ccc51462fc2de9e9a12f249c628b52a61822d4468bf28a57433e5f82249e9265aa4e0ce9a860c973265bcaf89aaba1225047328c4d42795329c16a6195310623c3c88b11a244938852666284285384084916a8d8628a723c28c998e626a95a7a15d134c689391b0e6b0a9a1536348d2a5310c524e18a0924ccaf95215252854a4e9889906293b296a984313f4cc2348d9865a88d88d28d2d0c52e408f5349784ba8a565313322e44cc1749692f27e315532966645ca7a13b4f56f14d5f42ba9dac22669aaa209508d2864b96a4d409250c95a622aabe8488234914c4aba9a4b42446187d52c12e4692d27a55c53a7e4cca909915129c9e9352864482a45f2fc2d4a18972f4154318a88e25c825d432a64cc398a928c4accf4a5171430a096a5e4aba52a484f4a946caf85fa6a575172fe544a794727e58c16128c8127e58c998a88e657d3b13b27e58cad94f2a29783128d8a725e4eca7a2e3152b0548c512653ca6a2e5d4ae862a5a1529995f27e58c5b95162ca582a24ac7109725e2544cd312a51714f49c9d87f16e948959724dc0c325cc51575445b93524e5fc2e52b2ea5ac9ba825249ca3a18a2ba1825484683997a30cbb898952a18548bd25c4cc5493225e17aa1889093a8626639aa65bcad94a14328c143214c5a6625ca994a5c89495b28a5384b854a622ea5288e98233d2b45c28d3926e46d19)))
(br 96
(k 9 22 0x8c9520c3282989022d653a6a26a3494d053a325144888c9565e8b915a172232a08a09564ec549320634d45289aa3a28693811e9a9566284f4871e4c524ea88811228d8810da519454d41e5ad0a72aace8aab1a01f5352a53d2820f29389eab25285489a956668618a516a568294a953426a57d1b2c28ea6212718c629321351c4bd044a6a2f4b795305fa7a2865e89946c8e8a1aa2286938aa93d26224e38a6614f474a198a9089a89a854ab2998c515614a958518aea6a26425c518ad50c49c2ad5d0e6528ba0ae15215c8f18b1d425ca2a5629cbd07310a49c6d0bd18650ccd13329e4fc9898b4751945c9c8378930992424948e956296a993f22e2769389d8ca04c4a92ac62a762429396111e3989c9414dc8c8908bd0bd0c528e4c8bea76a985e9394dc8b8a9a9a4752b13114724aac94927a5c48b93b29a47430c5197924a3153946d1511d12623aa391510a54c3154f07f5c42be2ea9d8feac854cbd23a2f8b8ade23a4783f84ca863149e85aa3a49cc29021794f42441fc3891225cbd23a5a5351272fc23a3894a2860892665445197a5a42f56d15a9a830d7f1fc17a9a8815c44841d5352942f49393226a5a54d0aca9e5aca388114a5545199f0be9d85294d2fc3124d56918a8ea7228e24e4dc99851891494298a72f449c9baa61021a119a54ca18ea448c30ba45c1d55d1525e4224488971460e263c8f2f42acad0b31026285e875295350bd14a17a2e86d0bd54c9915727214a14a184870a72ac29cbd22e18a53c9923c2cc5f047a9e08123d390fecf88b8c55fc17d5f1332fd1d46513)
(br 92
(k 9 25 0x994844849597a5249689fa4a504bb8a52b625c938be9590c512f36d411455949492726e1294fc5995b0b317aa08a50b34bcb2a668c94d23a0bd2245a4604204b512255d4309725ea18ab2446d89794f4ac9695728a1221ba9a28c13a2044f4acae21c41d448ac215aa8a862fa52d7914b36d3f13f54c2a4bc8a89124ad334a40e22a4296a6a4e1711b6a1a7e9484ba82314512b609b2646d09389fa7a50543012e4d8bf13249d431469f8712f4d0850d3f64c5058523a31626cb38a798a50d3b0854cd21090a8217a505552ca574484a0a7a4ac9694d13347419ca929425e24ea092931255c2425846b28ac5817d3f3145ccb491e998529414ac4949709d13f4a4ae8cd0ea08f26c1cc3792e12e618bf05728cbd04bab25c4668db1b41b541036a5e152186aaa660da938a0a4252a868ca2e25e2ca909334e425257c342565772de1bc9792116963c9709b1b426ca545c63d4d2b65248c93946c22e4b8c994b0d64e4548ba9612325fc479771694e49717e8e88b97a2ca4b48e8b4aa249cbb89695211d1bc4c8c30d650ca9857d4345d192942b2908a502c28c8c22454f2fe4851d11954caf9661714754d03a8bd24463c488e20fe3089ca4220424c30c928fe23c1449087115f1fc5d08f0fe4082c8b4a8617a47895a321fc6f25c63c24519051d612862e9592e224c9091e09ea882445531eaf827952598bf4a513)
(br 84
(br 140
(k 8 16 0x17d1432b69a8a1a524c426abe9294ac264a50bd5949393708d46c51c53c4a52f13251d2b0aa8e25e85e95b36d150be91b4545e9372662049a95311551d5923a2ee04597a4aca51124a455c959590fe24462a2aa384b84cd2951cacad214a14a3884092e9a82f48b159454455290ea28ea8aa60891562fc8f18a8e824d2904689624c5289d17cb7855891252479352cd1312f2ae27e14c54d5732e4ac1642c29fa622ac44b1618ab588f1572c2aa84fd612a297a6627e56cdb13544c2b454cbd09992215a4d97a2543a8995a45f8348bd5f424c8d14615a4ba5215aae85293123c6680beb0a7e1365287717e23cb488912e6049d50d17)
(k 9 24 0x55425eaba2e11e519690fe2a245d2b09f93a99854d4d4e4968aa89b841895a3a2249f94d2445b94b1568a98926e5cc9d8c355c51a9e22abc88ea4e50c30d1b04dd61454a19322d4998a1849a9646c2d24b56112d25c585512a6a681cc5592e1d491050ca6a9e4b45192e5bd9314f0fa2c2144519351792c2488711b6a18acaa69f89f8ab9512a616a4897a144b888d224122958a9a5e0ad244931464fd1545c51c2b4b308f25c378998a792e1565985904d059584569260f618425c93236bc85e8ab22425c6f2442b428c3a92e122348bd0752247117929e2b2bda2a19d53423a2894313316a54cce917534644912340b21248d2b450c50c5fa8e3a84694d0bf5652d12d23a534474b311e5584548d16f11a618de22a28ea697a14d2ccaa9394d55144c07f16a4f495a264b93311b28614324450cb51b69f89f94631699a2e22650c8d87d266c2902948474a895f11d4acb097928646c9e94d26e49c408b52662e654c644a6a660de5643aa36126a18ac8a88a7a56c791a4d42a64cd4d1026f40959d04f1240fca316a1f44fd3d0b54755f04a89231a2ea498d217e8d88f1560ad1a59d0fa4f412475157474125615a5174a44cca54c40a78c089712a2cd4d24425c244b358429a5e971225132364fc29a48889ac20fa61a2a9489491d02cd134a56126aa888ea624e549))
(k 9 21 0x9917d17a28e5f533484a692d13f4d4a08242628ad93d50496813aac98a5052b0c557c5648d2864c88909093254c27a8a94d5644492b156524bd4bc53c53d694a445499a4a11a08f26c9a84791a5e94504791a26cab1590a7264454538ab2f4c545c1691c52911a45445c279292665595a09b0d62ac538599431d41162e939294bd25a05f2944791a12e29c5598a0bd294710cf08eb088512b454484a9a265984e8e225c2144e8970e25386f1362565b8275171433163585392e07345c9991e1022422424e89129494a2611e29c8e92f28215cb31132de144aca8e36c8f00fe93a26a395b62c2b289a5228e54caca365e4a0a2a5e85983a91e57ca78a309d0e46789716e5588a89f9130e62428a840a3a5381ccbd22aa0844c970e633c8a9560be4d85392222a458959150bd36c8991d2cc2b227e4aca195d2f48ea5e5b98a13a27ea087b2b2454cd26413a50c598c510a26c4a4a315622e20425c2345d17a1155849d35222cc5252ac9322048991b26e4cc1aab250cae92d2724c4a50274a397a26618a9793905a5984b95626c4bca30b31332869786f2ba22a5649c97a529320e294aca33425650c4ccc312b2cc50ccd14354c8a8ae9b64ca8214a9a8f214a2da4b434881484469252a212e12e2949913a5e9291714742cd3526214a488cd2244a4448a5081244a28a7956226454274113185614552909d2e28b83f88b8e24b851c9b933564a519a0bca2a2cc67a520cf4a4c0902488166488921164097a4c89c8914d49895a8c8b5))))))
(br 105
(br 118
(k 8 18 0xa989715a1ccbd1751365549e9312ae2b44b99215a9c89b1469789993e9483255313649c56a320994bd152422a608f54d2713e60854d2f1332de609551662b47194a2ae2b4368c10c128c4a85694a15b52c609221124980d86b264909561552d2484b198d49c485711394cc6489b12f22a56a6e0a5aa61ae1265691211e6089b93d5bc04935c56912558558be13222c6494926e544979412aa4ec6d14b295270ad454b509793d2644a8ad2aa12f12a4f41a8430be5a82548f1b4c90ad294464970ad1225589f0ad28c0991e49f15a12e2329a8510da2949792204d8a2988ad324bd24213e2943293d07a13ebe85109a8a51d41d49a9460ea2c85c4a527c2949155419452c4faaa4f53925e0874e4b509f32450cad3051b)
(br 113
(k 8 17 0x1d55d07f0953245546f48cb914e12a484a909510e3e8ab07d155272ae94f21c484a727210eab8a48fe0ea4c83a9722a5230244a729e91a6e6084852d12d18c559371324a4af8919292bebe96a1712d412a3183b10e13cc915f4e42dc9f5342724b4bface27c28c3056713e5643e92146c2a45ca9a2ac46cb54ec0c13244f8a92722e52329a58d3327a29a2449e93d15226c5291e1742be548be12e5b86f3245044893d574554ab06b09e8fe29437aaa29e6497215207523cb184f1410a95344cd3d3243f9823e8648534c11f43053d4e42d61f4910ce2045281bd332764dc919922820631f4915f4b511b16127a5497d2da1644f49527d13)
(br 104
(k 8 16 0x1d429a8995927a558cd08903a9563d92a0fa21429c0f49f0ca2a4668ea6086094618209a489660ea19a559722ce31e1565bc7d13b1b49680ec755fc8f01dafe2f8489351155549c8aaab22aa36a9e12d494575272365f55f0519662a44f4c12ca4f893859d5315513c5aa9e4dc11c9f2360ea6749289ea622fe60895236478918918b959c5bd1b22637a9a528598b71562a49e89692a27a5aa5203391b19a4493e2944884183e93e4a85709893e2946113d09f2ac4a8910652e258d6719a3a82d489a723583f87916a5197a0e62ce498318bd28c4b5292f49a8a916627c790ae17a3093b0b514a53828d4f0be27d83047a761f4c18bd12557c4f86b4f40952f45bace2cc2cc851521663c8ea2b624c52ab212a1ec255152b222a518fe12a17c3789f44cc9)
(k 9 21 0x6d08e4f9821825492f1ae8d9254d4748cd16a2263352114d15a5040753242144093d27ca58979529a8a5a42608439d21826682b4a9354304908e92ac3245296a12a564528d7013c412a614459cc119a4aa6a0c106f2b4a98b1992668b53065645594d132355491ae4a87626a08f49c95236156668b51323b89091615a3545352709ea4e5341e8ad0c148d352362da9082926a897a6a9195f4b426abe91b2c20f64c99a548334918b38cd46d352421949f24d330c9099030553505231534844e5350408ea27c4a921132558a914a24611ea9891a8a4f4c94cc325510c9354b317a0750910f25e8a92242ac9f0409125685111335417a52c5193d2253112d27a1025699211204088f2256f13e53caca4617a9785d4a585ba5e5e85d49c24e14eaf912112378448ea27c29c2245e92713ea7a4656826a5c91257c9789f14f3252d27a09f15a1562544f83795ab78aa95257c979121aa2885f46d5309f016cbd4d42e45a8ad48c9bade1352f55f25e17a8989a9aa1aa538fe093ad24485ea464f46aa4208116724a316a1856a364f4c92429a92f0a93545a9269485283ea462d456848c5a92f1062b489932598529d212f49c539922629484782a6609321852ce5dc9b96f3244f9294c448d4946c18460a262ba0e62ad1313146c94847897a4ea988d90625e4c49b9292829c825c8f25291912097a3620c93aa628248d5d11b3246b093941093992a991315d07f23c3ea46282a49821e4548248a21273049995324646c504918d24a43cac20fe505510730ae1243c8399925e459929184752f515))))
(br 102
(br 113
(k 0 0 0x0)
(br 104
(k 8 18 0x4945f445c9f95d46d311721232e446cb70c113a40820454a6229c9989d2ac2245d2b22b24c48d0d223650c9e97a9a82349695d2aa8d8450e429c8d16e174ab1392563fab216e449890ea156b2a6203cab298a4a45499041827a6a51cab0ada362f92b059204919151992242ac4c97a1122a44c8125990c260425a4c9528d8a1ad2b89620ab4c4e91792ca2c42c450c892b230450d610b128c7485e9610a330499274264a707f0f65b8b50990f209910cc10be66424e9892d2b22dd611392b29a866458d354c45bad20863684cd8b0814b4276b09823d85b933454ab091858a2a1629a8f222a4b579098ab24081a840982448e95f4182b3856c813124f8b70b11434b48b9272664e49a8d61324b4588a7a6a1a85194311c9f808e2d93e13e358570be13237a4609d4e5552e541)
(br 116
(k 6 13 0x2745f4ab13d4c45aa2ea0828a2a115265710c5a622dc750b5282b2860a425a49d890a464bcac8c12724cc305170f29e97a24a4682448d262584a295d27e5054d)
(br 96
(br 98
(k 8 17 0x145236498b92321644e898821a8628225d331354642c956286156408c61561322e43789d204204b148413a2044492625cad0691325389a8ad11229c5c8da13b22e9684fcb94ac2924ac8b972172a688c899a2e4e4ab2642245ca420a62c24e43793b204465170510ea9e847a8e29d3504ca824e490aca0755048b8d2236112478909352140caa191319c3f8810a7132559624f855824c3ea6a4086902d92329c6305b45ca191e44c4ac8303e91e4481b8a724c3f96208f45cb38932924fc4ba660534cc4984f8de29d3914909391e15d312c246c9f82ca422744093228e4d48b933464a9)
(br 138
(k 7 14 0xab08c93a2c89d91e11e538bd8faac95250445d2716b1252264ac2753f22e4f89083293145c9fa624b49f9232664ad5913132a584312b5acaa48aa93a28e0de9da322aea69525885392a0265274849c85bc354655504ed2b5f4591310f214106f0729dade292a292b46426651c4b49c5052323c2423e9252661628c8b58ea274b892b07129cb39172acbd)
(k 9 20 0xb488d84c54b1fc6302387d32a9a87506b4644ca2648c24a514bd03ba268c854a5a4c45054b23648c24423c5589d27c3883b90229648c8989918654a4209f14e23c2f5676142248104e986264a914312744c22655a4248c54a923f81152115613a14318c4f86f23ca297a13e0fa558c32041f4479523396207f29cb19234fc23648d59028e909231bca59525e8ab13b0a5a42a1891b462acd098b172156428a3abe90a82296548a0ab24e82aa4c97a2468b92b49ca681552a4b494930c0d22d2a09865e89f14e4e9314d44c4a182a41e4ab23c1c49d08346c53a6a0fe9588da7e16f495490a958450c1e4a0a6a2045498128a52492ab212b2a4505174b44eca086183e8ce27c4288915546d351431270fe504bd2c2918338449522645384f8fe49450c91a36a3855820ca930c4293f0479525188d91227c81484b14f424e50c50d1952453c9e96b2a4106a3a7e2464b49292714e5251756c0de3391b0ab1211121023c9492c43a8409321b428c954f453829d3d09795f29e51c4c51729a4b49aa7a0792569eab2242a484513a1fcb10378a74c44eab6464a924c2be3f91729249c57c29c29c9d1450a74e47f27e5e8298a727c27c1fc811625344713d18b50c4ba2e2564e5270af8a727c4e8aa9a82868b8e22249f89f8a0a563f91b14e98825648cb128698847a6a11750cb39270754e4a306e0559269a8fe14324e1ed3113129c9693d52408f29d350391fcb09492ce1f49e93a0b094e9893525ca90931452c429c3162d9350fe5885327c36831623d4922e4f93216245c9a8931351b4a904993246c4e8512620b6ac92a06192f5645b276292a386f02c88f16d350ab12e3a94111b1524481dc9d28c5143d8fe4c41b48b93129cbd46533)))
(br 92
(k 7 19 0x4d4c527e2f413a0ea2544e8bd4646a92209f17a449622044fc8b8bd2862c49c92329a4b5414cc28211a4fcc504f86213e2f9628c8591021b424c951522865e8224b151c45d2556c13a4c83093f04c8fe2749f1025882824fa46a785053f4945aa4207113206b2241547709f265412e22349a93ab48b498a16a8d845cbd14726a5f45e9629f9391aa90858ac2282a494d2b24cd3d)
(br 140
(k 8 16 0x5391b13a4bc712ba30c4c4ac96351c9f95b15615615690855a6213aa2a76585152641ac12b5547145498a9a04ea424fd155048b84ac9f9324848b98a0ab18f1cca09210a92f48b9324889889f830c6126263cae941256ac8479492565e83153145c29c568ab12645c91265330558914cca69311713153509d94127e9997113b51c9a815698a8e26a25a8b8a94cc5f0a392b4c54d13b08f24a53497847a425e8b09212e223c4ed492a45c4a094925a4cc13a90a764bca6a26030c355f53b4ad1514d01bd471264cc5193e29c8dade14ead917224b1)
(br 144
(k 9 18 0x8e50c4098617a9188f18d2643e8a785ea7a44c2f4a3a361354f52329c48c4fc9aa7a9889e92613f11e5e8aa8555590c3164939320a24d93a8a8b19130e620c4d4530c22ac379aa1652aa9a896a4651cb493f22a264c51892f20be45c4494f35226aa18d511254846d991aa4ca465053d12312f0994fc5597928262a922c609928a1a446cb095291a7a6bcc9979292b79852b204e9611aa9189691245d3d156b48b093b0a948c8b8c491214b17c264893143129e8bd117264ac8a1853a6a16a6289e88911ab79528d8312b8a464ed2d4c40d548c5582c8e64c4a905118c48c18c274992d22c29f95235425a989562f82f96927e2869191b2f42b2919490be5049293f1254c449c3f9324f8c382a48f1312f416c6512319cc28548b52056f0e60e69f9692254705549d49c2748993b2461943382d4672c24bc53c9d23ca90a912744c9792b2763142195624608f2a49d0931dd1715705493a8982929393a29e5b8c50ce919251612ac9593e1612753f454b1)
(k 8 18 0x135091314930912ba998a305f13d1272d43991211ea28ad88da6628d4913d2ac8114312318629cc50512ac0ee62a364d41322f88d9129e89e2928a84f48904f18a4094922a264630791564ac4554516f28a1fd490792668d8a314924608a5c4ad8ac9568b9321469f83083cab2524559021126a93e12d22a11a8d89b26a5bd17143266a38b20791992c6a699d2249d917454a59432ba4d42f956047a2e48ca1ade9689aa562ae17c8127e18a264314a709929a5c49a8a227a619231174b429ac088ba464ed3314d2664f451aba8d826a0f20e68da2ec492b27e0918f24c93e29a338a6b3a1561f44088f1c419c9693f5545f51429c30c5e53f2b65aca5a5e4cc9d96925a49c919152bab089993f354a904f52323ca39350b48218912243384ed4951c8a91eb781e58b27a14e9a82fa8e2924ac9da2a558a2899a4a5d4810734fc0894d4ba9452b65258904f48910c28a8657d1b135354bd))))))))
(br 96
(br 138
(br 141
(br 104
(k 5 10 0x23a17e5a8b3a5a8e81a4a51232648f52405b48d492f4bc89f9374e45c496828c895f43ca621324e4ed)
(br 112
(k 0 0 0x0)
(br 140
(k 8 20 0x4594a27c5f8a315d0c309f0e32955d164164350a362c266528a73144ac575555b428eae8d62ba4ac5392a4c45d07f1921cc5285752b16c4fcc314654814913f162aaab2418aba561d4a90a92541234fc9dab24ac9f2742aa132324ca95255c43ab2191256a3953146a685bd574ec22c99a5e9685648b13b1565349f15526652498952594ad161272544a3ab25cc51d2524e5445654926eab81f2ca28c4394d1534ec5ccce98348c51c9f83b96f09655c9398d23c2de3f88f28c4fcac95a28e63d631375fd8b02655d26647a5e3060bea8eaea5e0ee2769f89d89625ea9a662fe4cc54ca32ee55c38c60c3525e9f897a2661aaa27e03f986418ae93229d2f4c4bd)
(k 9 22 0x870e24ec9985b17e29c14aa892e5b425cb512618c4a822d2f264052aaa25d7f5443587d17f704545ab2da5685e8872b6544a58571324cc4993b26e4748994604cd1323cbc99217e4185e8ea17a1a8c48751f45543e95a5483f825a478254b8a5a2c85a11e2951d2aa16754ca395d24a4f48e88e93d12211e3f9454ecbcaa211e2565885a95d18631623c998bd2a4bc8b26357b08e8fe22e5f99108e27c8993d05d2c42f42f4a914b45c8f49c2d42f4a3aba4944f8d66483fada1f549117113264264b515a12f2944b90e628a891313728c5f86444eab22b44b97a27c558a2a96768a71862b299985292aa8a3b3a0593b57902cb322aa5e971123494c397913e1da2094923a2c69993b256b382aced1064ac4f93329247452ada07d29c4bc23a53853a5e51d875ec5546497b07f674c31490ad13b5257928c5e42b4c928ea28b382993d5249596d4cca912b095a662449925a14a5391d04ca565a98a9c85484fa3a18614e1712b29e8bd4ac30d1d16a9793708f2ce2f54917e5bc4f8a489985ea922d4bcace9d84b41323c9555641063a8bf05fa5a23c950bf2148e99231412a51926192a29520c92a45e9628bb1203fa7eae95713f23a146aea5e2baa9854af208ea7e564a909b9464fcab97a2453b13b195474b511d1c49282f4c91530c928c61863256db83a89305189e548910692d461a3a1452b25484497a294499062b21590b4a92ca58a2e2ba2a4c55444bc9e98925a2b4a4816a4f4c95ccb189faa6322a4ae225eb292b0c48ba13f5bc3f953324a497a9384c8aa9592b62d448a5e25e56455a5627c4fc8912f5e49c9713b531))))
(br 147
(br 57
(k 9 22 0x15515513d484a596d2649294f0aba764fd1911944c17aa3a561192c48e95217a2a451c5ea32a888e9d23840fe226d18850b32c4348e92922e85889625e4985183f14113c22cb10b1594a50a52fc708ed06482c44b2cc27a2597351d3b1493725358b2824c54732e162b993d12553d3312f14922e24c649732c4534855542e2978688b35ad631332fa45cbf9712c61925e4b89472a2a692f0c65ada302444b2f464a2647ade296296132978bf2444bd6f12f20c296ae85ea42344a48b351c3b48516b0a94bd1d14f25e2fc499172c44c52b2ac544494494b12a252565282232a684ed7329a296a092d2fa68c2c474a8e65d711330bd0ae24d73324052525346a391e3258f27627e5354b29e3a44cc244a394f484a894b0ea324748a5a6297824d2113345cbf62c2f453c4c8a797aa094d1662a42f52f05497a648a0a5a345130aba8e14746490a9e21c278588fe958959daa9844d4108f0fe2fc9f8ed1925249895352c928a5a9a0a522c648951192a46890a121226528a91a22fc43024521504a68c91525249f92b2c5370b12560fa344484a90b146474a8e13428e909172563a4a48ba1625054d0ab9324ccb594d0f25240a082a2d4991a25443cb121628ca8e5e8276908e92c4a697928224a8c94912c28c254588991d43f8bf1262a4c91c23b5451531332a68c890889953266a493f067464271d20b31192f4b10bd5348e9522fc0e45e95611d132244a99134847491917152419d3f0ea534688a591d1793454124c51c1dc3f9321ec2f4ab10e17abe82ad472d63a89305e85ea923385e8fe5883f93325e3a51d17e2e889921054847a26a39552325f4bd1471ec2cc999564741e47490e152498963844fc0fc9fa2e0ee2f854c5f0b123a9093722c27e458a5a2e278518a4a2e5f8a492122e4a84c8a913345c7091923c19c464a48a91d41d490906474bd0a3a82474d129561)
(br 85
(k 8 16 0x2642a8ba2f447854896384b314a6143b8bea2e2a59f14753c5296f2962429783587923d331da1472424bc8b8d153c9309f04782387b44ca5b1e24a4f8589131c2534a951c6886892614128e688ad23a1dc9097e1621065ea5e3b47f1492324744489914126253d1711723a5488b926126688569da51845c3e9661fc5f89f1215ac1a51d1a205747d484a791929a3454712654850415258a42a39192f445c6889f17e2e8e10a91412428b8bf0b0a926894a18a2a45f4bd12b1e48c8e15e467)
(br 78
(k 8 21 0x1160522caaa23a2f4a9099624c88b096a0b252c4289f22411d51c589172a6494b52766454915508f4f44cc9da2e2aa5e93d6249f92106316651c3912e13e242c48fe166484c52642668b8b096627c1322f44cd175844b91e1fc2c25998a5549b8ab85ea8eb7a92a081c85a85ccbd55413e5183fa4209f0fc5cc6b2fe4585989f25c45cbd504990bd1264eca90b7a82a48ad256bc82a51d1410a25e8a51215e4928a316a2caa4aa21232f42f92b04392f2f428c4cc145232f4164870bd62495819cbd5f49122c1225e89f69c68c2ca909492653b0911323a822cbd4943080e25e81c4bd505550498fe1234fc958144910be5e8875549904c8b797a24c33a422a443b1607722c3396613b22c5e8a313e2b5250a3184b10be8498a92652127e4ac0511348b2f4a54642945042c9132f421c3f9322a4d112b246224ed16123a23a4cc5a94a748e1)
(k 9 22 0x919162b4324bd1da3f8930a918f28c22c7712124d4f1a22422923e8518b514a28228c7d2641665182fc51a8a2e962384162a29172926489f9211a21e88c89b88c8d1534991921fc7089a1195356d03ea42504a69471c23253d1194b44dced194484554a38e90991d25247d2da1554dc3ea9a2ba4dcc925a3b46554d1312aa08d1294265212322463c84b8d62de448e102943d22c8e99221c2660fa4bc9708b254a58ea224908992f4484484bd27c484a49da1fc498bf1213321d4458ed01ad2326e5bd4115d2a65bc52a8e24628e4ec8b4842544b0a513c498ed5241e489061c45a2648422d6f2f422d2314a24d1909987a649622321231fcbd0bd09088b20ca692d1f4b113e162528e10a4ac28e84a92617a2c4c92a42422c85299225c43812ca492314a45cbc8972f46492d051d492c47d1233b4599222c28e96a0fe12615d1475d4bd0a54f449845ca54b42f5255045843e95d59428e5ea9aa482f4b52240c5584a6a920e44f8592662cc34a3a17a31222c9886125a584a89172c42f4a5292344a69523842d4529da1635245cd5315351c1c4972a23842669ea624742d458a6e0eaa29921624b51919c24214aa48912c47091d0b51ac0f25e8a51d44746887913e4982f479292295790588ea4748905887f2c65ea3209a4b49b896aa6122294548b52f48e992266554ed28c8f))))
(br 153
(br 112
(k 0 0 0x0)
(br 140
(k 7 17 0x4855d0ee3a9665492127c4858f2922b22b25bd2f54c28c28cb14dcbd27e5b44dc6508b0932645f8a908b1440ee4584897a116438612c40bd20d5513e58ca3ab21622f47504c9060ce5e875272618a984c94607527c5493b4fc23c3597a2422f44792e5293a0a52f4e348c2ae5e89c85ea8e4f85eade0a355d591212fc5654f1391475253b15d1223249c97b4bd1302acbd44c4e95a25e44d2d0d5945564b295326e4fd2b)
(br 98
(k 7 16 0x45ca289d5bc8e8e308b891a424f890a3a38c9711731e4785984c916a78718974fc625411d28b93f1664e49084596348c4847497d272a788baf69782645889f48c0de3e8692a4bd93f1fc2aa90ada27e9588e89591e07f475212821395049f25e8982de9089144ca98b308b1529587725e4fc73)
(k 9 26 0xb394f276688b0a623128e9592425544852f25ecc83b0b21dc4f98526e6dcb3949068ade55c9b96748c9081a2b7a464dcbb94f19cbda722b46485255523a8b89ca261452a64952f0a323c988959312d4494b312f27423c9594723a4e4d108f0de244958bf25e1c48e8c927e8b9131cc2ca9c9411861cc1d563141534ac8a6a8e2aa4e52f12126295916132b1947264952b265c5897b2422b49c9550bf48c978c954c4bc9c89ca46106aa8419492b64c49bb121633457b12a1642ac9f15a4746494617b25e518e3156258769231625644e52f0ee4848e8e92620ee958c97043b49b86891e1cc718c225e33a9cb2a14689849a7a3f87692f1564ec3897929a5547495923a17e1daa68264b50feb284eab2132aa8ad27a1c48e8c94e56d13908715528c554e30a30f24ac4488513a398a68b12ca1e8588a213a3284e4a306555428ce313a1cc28b227691d03b5914e4b291d1d222e90895ab21da2889caaa24d7b0a31a2604b08aca62be84cb122aa4856d1922a83b807528cbd0d67688914e38c8f03a946174448650fa2145389515a1dc4f8aa059cbd4e4ed19238d450b51a22547189f1fc2f4b292102ca5eac87f23a3a4a093a0a33b44391d126324710a29da10e9091d1923a438ada4f45592e0162918cab693a272a687d25a2428e8ad17a0f211e3284e9592da1e49e8ad1132f4a689eafab78a684f8558bd29a4e48f64413ec88be262be8dc94d1212c451cbd1fd8f23a22e44d550e94b44847489ca269781323f91315a19c3d8fa0651fc898ea22c22c5f0e60e65297ec482b23988b94d2fc14d25458a2e2f48f1c61fc44d2b25e48d8912b1c69c99227e0f244c9ca7a0fec591d11323a08eb168b96327253d61484979471134ac6888e852aaa62ce90bf27a44d495eca9))))
(br 159
(k 8 22 0x8c88ca9a232aca462c4232918fe0b34645499211645ca51c20a54dced1670b7a6e4ec5454b28c29c8b2da25ca28e118a4642a69893d2323152f025c4ca8a3f89314e958e614a0e929454a2e3148c8b112f1525b49b919256458548be8ab94a6283b8528d624c4fafa514619162fc2fc914645147505b4a92956511919c4642449f2c40560d6238690fa2322a9321d4464a50c61c4a5946918958b6827c99316276ac8c51528ca463442c5651fc1470979612c5550971862ca3211925cb308b2a4a596748cbd095a5e54c28c4e52130651c60d4948c28cd13b4484a0862a7254474a3a3849d09117a2b4a883894a24c539170471d21f43a57b2a407d48c9314a62822ca51528c8bb94b2c61fcb691928ce3)
(br 81
(k 8 20 0x50438c91899262978732ee59c6491d27623a324a2a2e19248c9891d27254890a6e0fe48448c29c8f0fe548a797e898e10de5dd492f22a4569552b23242a4a9a624e41c5210a94bc4e54b1c24641fc96868a72484a08524a9921276478ad26e8c81165e8b34643f96d22e30c9d94b27470a4618d45c4397738c25a3886308eaaa4b4a9139152474a0a5e1525f8a48bd11d4847f096aa24bc599551742f4274d148c2a411e91a9211e719920bb97a648b3162274569611496342b44faba17abf8a4a722aa90a323851355c4bc4b414e9796f464498d127a31290aa612f24238464a9e56d1d2621674843f8a952c38444cbd0c94bd370d14ec12f464bd0ca5c459c9da920bd4e42f5192a423ca793d272688548ab8a094f4bd191574ed2105491e1864e8d115c5b48c9671532f5371c291807d2f5550fe4dc9e8590992a52f25a2aa8c93b38d63)
(k 9 21 0x14f32a4bca08ac9955dc45c4653b09f174a389d8fe2764e4a3a464bc76848c89a723b42583094a0de48830aaa25e44cc918647ade09d1c20e65e8c227ca08c91daa28958265131c20e2385231da315451235bc38474a2e226c58d16ac226a48bd25e3443a51724228248498890ac64bc51ca092f44cbd89788f1cca29ab12d611471474e4484242628e150423d2d12117a3fa464c438413ab7a429d88ca56232246628918ba44c3487511322e5e8e11daa2afe09797a899490c545c688ed25655890890afa62cb09452da29a242b797d2c2548a48419132649598a3853d0a88c50c923c3fa260c92a462a2e3b42a43085b15a4652338c2f44a8b328a13a11ebf86a12f2747185eaa2154478c22261c623c7f28a48c7702649d1c60f88991e27628a9186f28e23c7709ca2651c98b2a17a5256f07729e978908e945c256bd917184a911712d16d48c8b92b26254a7a0b31742a41bc489664c85494a4bc4851713b1222828b8ee62a4a554a69412625445f52b27614a1dd372a614a26e5a9c613a524a88e31514ac9b93b2a64f58909b9454ad7b0aaa724aca4897aa22a27193b0774dc3893d2a6b688f04ea9e4dca695311e5641fd471255bc484bf44c23a908c911e51474a2e0ca5894a2f5210fa30c53ce348c9b86482b4968923256d0c92fd13047ade246a78e317e1869785fa6e2d823d6d12338c9b89c92114f38d136341945883a9323254507517f2466184e8be2f4162918fa3f9510c928a8b82c2a78e32de2b259c7f44c53d171132fca392f5eca911713224c4384c8be4ac5f4278a0a8a38c2643ba6e4ec4783392b56438c6f53c1bc7f07f25628e2948f12126437afe25645c5894113221c908ad0fe978294a08b0a3a4e83f9c60ca3784c91723c58a46629163854b))))))
(br 144
(br 118
(k 1 0 0xa3)
(br 113
(k 7 17 0x13b2ae8b89782a52f0de8b91d0fe9994f11b2862a462ae214325c8c88d91d29ec9848ade07d27a4d49d94f20ca94fc9f9864eca784b0831644646713d5c43f91d0aaa3248a4612d46c5bcbd2ae4fc978aea46a386293305ea3697ac625a1525ea564e4a588c93518a2a45fc2c48b19c27a2ae4b86323c2ac2ac4f1222a54b04b28e474488bea788c93514e2a51b13d0a8916a5829c4b46c63d331fc2fea88a9162518458b52fd13)
(br 137
(br 153
(br 208
(k 7 15 0x634b78c696f51c26e8e8bd45c17ac6afa2647085ca8228663ca796f1221262aca192727c5e8b384eade2f53908da7292a6a14a14aa897d16b5049a97908745c5494a2fa2f82fca51442e84748b27c9d07d0ac93913e3893a16a2a893a324084795f13e3584e85fa3a3f82754114f474549122f214a6e49d2fa4c8e11642fa1263f85549d27d412de634ac9352763165bc575570955f42fd6b51c17abe95949424ea08a924a95827ca946cb1)
(k 9 22 0x51c51c4d14122e1741525e93e4b4b136a14a09f2c4bd17e5b496aa217a1472f42a49f2c4969122822c470b5209f312545350bd5642c53b22ec6826a3eaaa2c85047d27645c4f827d471746717d14e958a085e93e9c91d15926a4c94313549c7092d1350f4548aaa722be9d8459464f82ac7714722c27ce119c09f2c4708ce26a9c9660fe28e4d49f2821622c89628e14f4e451caf8b927d3509f5f470b1a45c1540ab2fdab1cc4b83994613e5c84f9324e4708b596126a4e44b5592a51d14111624e5993b22e27c2769aa722be0bf4ec4c8ee1165e91d172a38be9c2488be8c7a824752b27433e25c9f2720bec783385a9722c4d585489f116c791e26e4d54f14762c2be2e53504751c8bade2824d5273142fc27ca396209a96255d4757c2c455a822de49ca095f2565f48702ea8e2829c8428594acaa8af9224c846d390b14d53b16f18f245171413841522658f1665447084e93722c1ccc518f0b94d4a309593a2cc4f8c56bc55c5fa3628e24c9709d91e3f8c895717d5b49e859ad629626459ca90b364d6157d1d5a42a4574256b68c7aba2724ac8f0fe2fd372be13a4ac9d972a08214479672d62fc9593a4ec3e96f2bebe85f95f09f2be4484084f97e4ec27c6dcc6a565055f15d05d0da4f9752aa143275390fa4cab2a38a099f2de0c55749145c968488a0ada27653c2948f03ba8e5f848abe45c24e2a48b0fe46ca189727222e529252c60fe45ca727c9d155091102afa5a9a8628b08ab9615a45658d06193a5c83f8479722ccc50498c559d3704e8fe2b238afaaf8b4819862916635372fa2240ccb963c2c29a84a9526d4538b0b1a3149ba9e07f22e26a4593b274bf47585))
(k 9 20 0xa093549c9d8398478c607364c7f02648b29257c7f0812fc274ab1660fa2325e89508b11c8f49c2babf855d7f2be938b5a9e958a083eaba22c2257119d4711b02652751c8b0ce4f8958d194a5642e51d1624d42765aa362ae2ba2a2aba8225627d1b02ac895753508dab252810a4d48114a0b24ca368e85593b635473145bc95851cbf12b04fad28e89daf254d5f05ea8eb789685f87d1524e427c9d1372f44ba8e152628a3a3a9aa365384d44d4b89622f4912560fe5a51d17e23623a55c8e98a5449aaba2747f0a717e5fd9324e0fc528bd15f15f18a4886717a316264bf2c42fc49c59abe2fe4745998a04b87a2455f11654cc794e2f82f52711d3152313514a1712be58a564e48e88e94e12214e8e848932b48be91d1864940fa589163384897a1623145ea4647a8ea58af83d0a517a4787f16a518494a5a8226a282ab8408e117a58424c359471431fc9a962938d08e126a8d85e94e4f82f4a285f56b5052723654c9da564e401e916c78a5afe0cea795f13e30618aaf89f04b29ca792e09627c7f5a423c4091b059a964e9468e84f817a2c49f18a9394b272458a7a3a28e9d92b48d3d))
(k 8 21 0x2fea192b2f654c29d1909949c5288312727c50cb312622c4b84b859d2f26a4eca38a994e2d45945a83994e458a946c2964589745c5952b0a39162865a96d0fa23a8ba4e48cc527e28c0d70a54b49895f292589550da2745e45a98a24c48a360ba1266b88d8912866297d17a25c46d5727e8b8978b0a2e8e813a8d9628c86748ea2e2ba8c8bd49c95aa20588c691e1bc8312652d5527e1624f91b0fe29c9d9630af94f2748da3a11646c8e98a23a9ca7a12317e27c979c24ec4994728228624d1b13aaf8bf28e23ca793f25e2e49194b2c28e8a726a49c3842252d17a48c4bc9d8d7246588518970ce20c4f8d728e4e46b08525a3f82e92723648c93046c932a24b4a517a3688d92a12f574918b326a2a4c5014a9c9c29d89f88b504b584290235da124e5f4c28bd4bca3897a4656448d1b26a494548c32751925645d33))))
(br 104
(k 8 14 0x31e51cbf93f0de1523c84f4ac93123c63cafa3a23a9f8912545583e9674d4bf3069689f2a21a49cab225a2d4538991568e827c951ac4d4ac8f21567689a97a2d25341d440a6a6442a57d0991da289da5c4b68a70965f4498814b48e8b54f47f04fac61321225e82593e4a8ac8a709f23c7913d4e42729e8912ac29a20c5f26a09f58d33163474d998b2862c62597e2d858ca50b93b45c42243989ea4ea48a94d411e49c9114e2fc3b55927a12a2949f16a988a48990ed4c5250890a54b4bb81a4af87a4b4448164b55644caba2a44b52747453414a5a87908aac96317e49c3e93b1314f44d5794e4a3)
(k 9 24 0x27420c9f51c45a32053a324f98a03fa865449797a9e823c4f9272e29291d384159494a291d3849e8c912629c9592a13e2c54904740de3a83a93e5886d13a968bd272a3a92708a718a4ac649352325485bc4cd1d2f44995313e31427a2ce8e9524cc9392532429c5a42de30e4094e495391395445a5b128a2c5470b117b0bd59c4bc8b2765dca3a722fc0ab29aa3a724f8a392a292a895f4cc9ea6a092a8ea48c50ab1fc51d510c94bc8ea5629a2f41744e861a6a256568458a90e630cbd0c306d15f4ac5e91e13228a5a535192bc86bc8f524a705488b14e95845a6a26ac398aa385542b5590628a629c3093e2644ecbd0a317a648aaabaaf95709f0ae9522be2f4aaa56ac85b46d13a2b4588bd04f8d65a41dc4f91e50c9515f4ad35061325470a917a97a668c82ba4649e9624bc8e8a951ce144c1262749f18a5349c93d1252f53f058856456962969c23141021bc649c28e93514e4cd1704ac8f2a44b412b2f48f25a32629cb795d60c23c6f2c451c998574bf9166495d2c4498870fe2e44b8a930c4b4d19794ac23c9593f29d5946456428d4347422e9693f13f5144653b26e474bf04ac8f17e968c559c4b45f94d2ba9a82c5552be18c4894908711e58ca38519331622a48b0aea925349925625653a32126a291d4bc2642ba0c6969622f45c8a71814ad1914625c3f935494a5939075097aaaa886552f0ad5fcc50992fc30c4ac1747529c1d4368c92fa998628958b21acad1592d213c2c57914d4e4628fa9a89995f2f22f4ae8b12a226a62a9228e28e30e388c557c9b8aa8c51335445aa5e30e15d60c7f63c2d4bf4744d463d4d17a57d4517915d23a4e456a6a928ae8548915342445497a3145344d46d061916a3847a563025e8ea17a17aa29928ca267188b89f29a48c99a6224a15aac8a19464bced))))
(br 141
(br 104
(k 7 14 0x528670aa9465fc3d27e27aa68675249885497e0d658ca8a728e817e3387f5242fd3951c2545e9222fe04e17a9f946098afe5242e86b0f2b391e10a1a45b8a711e224a48e64e423d8f1bc45ca50852724d93f4f44fc4b5670892f49cade64827e498ab474214c91671a49ca521894c41fd490fa27ea68a492d05f8ce1f5475c4262648b24a4b1)
(br 100
(k 9 20 0x22623c544999222a2226489531710ba5342dc6f05d24aa88a88e218a122c5a2eb78b886449111e3893b23a594a3aa2c48a895a0e24cafea48296a897129a5ec54a92059524951462e29ea7e13b06945c5195d5452f0b384f471226a88645132454925ed082c9710ba4942a238843922a483c913132548c228e54423aa88a2ac89f94917a25e449550e208b5444bca393f2ce548870872a25eb222a23589e97915230e3892b5c418c4898a9c8a49711251bd544bd18a49c4acaa9132e25485c426c38aa2144939162a422cc545c24445c3891d544954a41162e8628aab164693f26608b8ba4793f12b25445d2508d2a5492c43128e8c291d2ba07128c574b12a45253f45c1465387f2a2368538b991723a4bd510a958c1c415d5128c29d332f42c43596e12e5c49493f08747421c4c8b70ba2c52f4ac6dc3488f08e8fe24c589521491a53f2522565b88e8910b71752f0b72f4951850518ad1fc11a4e5892522b4a7162549710ad254254b76944fc17c9784991e8b87f25625e5ea4e0b12a445c3130a4f4ae84c88a11722c6d31531)
(k 9 21 0x3162356d5c49994917e5ec898bd12ac59170a718c24d492762545285345691a448c317aa882a2c5923244244951464d8a4923226082978b88bd47447418c9112a448174911a4b711331462c554898c514a45c9d95912a12230aa228ca90478bd1445449115117a9c8f212f27625e8b922d081ad4910e2e229a8e85484a96ea4af22f44fc54a2e1262553314949c628448478a906f45d490950ba21d2b149152aa84897a1552a4c35442fd2505117e28d31053415cc5939235512a4266c89222f4794a4314224ab1c42f416d2345f89b16e2a5712442f47126426428e2b432ab388f16d32a8ea9237a98a5228e629520bd18a309314e56106252d5249f823d332b607f2924784a87f19c9fa524bc4c8978ed0a69520aea896d4a42a5331642a499b3a08b4a4c54ac08b4bc4a49927e3152b04cc6751cbf89927ea4aaa1292644a49194d2c22242349945c4a9a126657424e9497a316a88c514d17a48c2da4ad2945c5b42da4593114a8b94d5c44c48b92aa48428632922ac1dc4a5310fa5348d1472f4a9244b1)))
(br 147
(k 9 26 0xa38ad09e1124a849946a48bf0994fc4fc2b4994bc1553154b2664c444a2e9484a422c8f156488570f219cbd0a593f4a424c9194d5249ea3a294a9256055c9b2f408f24c2347f0712f46718ab092f16b0735853f0bd22c52c9486a1291568e88e88f0f222c8d214a90ba05e9224744a44688f27a2f48b18a5483113a4c8ed24a90941055c8985e8ae93d17a908a519e36d6116b2826e4b086dad2428a48a4aaa4c46d8b0896a520e65e97f62c4c56b19ec48485494944fd4d19d4716b08f19e54ca78c49695ad212924945c5171da5352b0b183caba514aa96d16444aca908bd0b2932b093f25a5442f4ae95125a17152c998db22ec4a62262485491313b4149484b0947574132908c52aa4fd7d25a36c2aced5044c44687d2a4a685b8a0a8e55c585712aa4c42c2908c89524c44bca6b561268ba662140bea08b0a42214e69513626549694f0459268b85609d27e2c94d25a4c424d1715213f0d4bd0ca4c82648b29a1dcc54a4911465882469ea82494a88ab94d5144946daa64dc13b5bc4f54d226478b19514dc61d4519e28e9fa9227a28e25aaba964dc6da62147282a28a7aa64dc678db5ac2265354922e25aa58cf2fe4fd290db27e5bcbc95314f2f25042e6a594f45c9fa520a5aa64a48b0625445cc791295fca795b4c52f32462c4dc67a2613a44c23d2527ea491d14911d2ad3d092a7a44ca31134a49884891d2fcd111708b96f27e1fca2ae25f44a96212e599210beaaa2ccc687d25a53ca98a99212549f89693f166485494a45489582a654a9211ab095117f25e25c9594f45c5991e4fca2824c9516654529534e9)
(br 153
(k 9 20 0xa392b484a0939061534598872620e9129484ac8ed132468a30fe474244c91212565545ac97925324254e91b658ada24a14613c478e608f11d3114d24a6252911327a9c89f94d0c95bc23d252723f89c97e688949312720931122b4a492213922c9f92f22e675211213a43a459ac2155534648469d258ada03392f11eb688b0ac242b68ab11ed98b69294b47193f25c5b49189911348456890ace5246492b1296456d3329c96125e3a4988fe29a129306b092f27e8ea4245c3889119d2c42c54d08b29e74858992b6b8212323a0f28b8949160e2cc8b15b42da9c96158c5853f0b13a4988ad6941cc644b08589923227484dc8f2a612358d294856d65c58c4a4b10971562a6c3a4230e98858b322c66883983248f2269682c4c918751c9c9211a22b4790c38de6644ec4787d15a30d1722c30ea486f2b61565aca6a264c5631472522c2b189da461a2a692d2ae3a4988feb78648e92522c46d8b0a2e1e490a5e25212a22c45c912c46d82b93209122cb197a294bf62408627e338a493d61c4852b1cc2f8bf25e0a74fc4fc9492e2fc4bc8f45c4fc5692923a63c4754d04b4bc9c94f17e5189f85998f0bd13c348ab0c929c7329e22e978bf0be3c8b39a92fa38c2f93725eb185f92f1fc23cc396307959c9689cade31e2f8b38fe2fc5752f44c13931ed287188f0e5130a54dca384aa2e2fc62c8e8c915a51c94a7e22e97844c8b8729586495929a9e916bd95212122c2a41fd235bc48d2f25a2746d8a49661921fc5346d8b308b1bc27ade1b69789d44c22d2b03d1924bc4389d8de4ad1704ea42524485131b645c5b1211912424885694758498a9e2560b31947189d11e45837a2e3389191711322c3f92b0b1a46a78b1a5e1313252d13a4b89785489187f22e458132a2a2e4dc471175ec2a4971944e8459c64ad3f014753cb591695a265843f84a5492a64aca90a94fc324b325e1dc988db1ccc5)
(br 159
(k 9 19 0x54d170db5145253725225232523039839a6e6492919d4743294d3442649d06daaa0ca9189d1325884a4244c52da2c44a5492620b12452145c6d92b14526e5849c8b1049051d6d2c5710ca94832a421121624c9292752302dea786f45c9785f16e359d245864814f5545f2c61cc9791a504484918e926c3a490a564585548b0915ec9595225e4ec7492b5442b49089b256628b738c2aa718618931922c4a29292da29c5489b4ac2c4908929291949c8568d6b692f0994e462862936494e3055c389255b4949624e8b69d22da2ba2b4e32a5230e91b624236c548c90951227184e8e94a56d0e65b8194928b69c615238cc513a9195b2969b86487325236c9d89314654c9b8619c6bd83a52b13a4a4498a32a64dd5112b29254c949310934e4d11fc0719922cd3b23a19494a2e25e12654a9636cb18122a58db12a122b69c624251c9c8c94a5230c91c6398605291210fa719512f61cc98a5627413a369230e352438d2b0e316e4c9d234497)
(br 165
(k 9 22 0x2a2948c908e952908a8a822c5131214ec324a49371514a45257116b55408694a3a0675452145c07924254b1228a3256d48c324588265290e22c5170c944c98a5a274242899472c2494226a892927651c12959ca79525aca6a462de33cc924a55c430479523252f09095223c948949928b825e95917544e90919c658c53c598872c6242a3a262262a5510c911e15290a2e22e748cf19c29e4bc6d99212a22e22e279924ed292722ac95895a2622e7493105c49148c518cf28271a5a2749717916f033952908484a918b24a315292443884d8629522b49928228e24a25248ade2762454f0c563c53d413241323145ea8e32453d2b2c42f45482f48f2724742c499484328a89c63f8588ad272574a3838c5395219c244b124a9097e898549370934a42a49928226e4a4b105052d5bca298f19e4745ec67a526489b8ad2aa4ec9ea9a2ae958b689b495170909b716611e6197345c0c94a5171665697f28258ca384a4911572c4208aaab20e6389792429584ca729782a41625ba42162b0b2e09ca42474b094123c25e549c60a92fc51cb1282484c7a522524eb1212b4a42b847a420b14a4a09921921744c86491e3284ac4138c4e8cf314e32924f48e96b24a4e4b79451da534ac9610e215238c488ed4844e44896f19e6484848f2c41491643587128e5893ab6a4618a14a4a44a48d5c42e28bada122288629292c423ca996e29e38c38ca7a561fc45ca7ade4ec4ad1354453c9e846a5eb089784ca52909d24c48b)
(k 8 17 0x5443242b5292a423a8992d292718b11a24c46d95b0a28c92525058914516732494ada3444a4648d11243457d48c252548545133249885488ea46908b14dc2da91a762c61861372a447ac62422c4485ab1a2b6a46090ac6344a9162325130711c64c4209210c923a8b8db12924a6886896214a4bd3754432419291a2e14145d3b1b615289823cc94c49b8ae9a29686893a4494d2824c48e92928e1328b8718cf11a1fc4d96348c9787108f2269194ea7a522ac53c629c6113514a88e31fc11e4a4431c628c33b1e1b64856f047a4236d2f1870a34a47192d45ca913b18656c12d1c447ae212a4892f48c4ac7309138c6d84a4a4aa25bc234e328236d133244e897854a561514ac4e8fe748d125d57))))))))))))))
(br 117
(br 103
(br 118
(k 0 0 0x0)
(br 112
(k 7 15 0x12509d24a21cbb9352ec274235210ac9523b83a92a0a94745da7a9b89e8b120c4d446c9511a5049f05493d4744fabe08eb2e3b82422c51d4dd8509d584418bf2144dcab91b054a365253d2b23aa7a8e8830951e450cbb0756545845d8b929aa2a460b0ace8e877236998919594c4564292329624f52d11d27e5f89713e1195714e13211d2a453af23293711a00c95227c951dcc28872c292a8e12d0ea4dc999350774942751b51c8c98a1762e4df)
(br 145
(br 163
(br 158
(k 6 14 0x2c2a99b28e98b29cac96ab087f61cb12dc3eb2e1972f4b78c594e93893862cb1aca4b4a494e29a3c8e957c57c2c2af8afaf29f86ca4e6194302e6acad2a1a822b2ae8df)
(br 149
(k 8 19 0x2ae2c4b0aba1834fca728654c584564b6a7e3a54132e2ea8eaa25a4c994d2b24c4a0aa23c8ac8c7aa6b68ac8796dc5459f09a0a965c6304d14e2d431abe0a765cc50b1336b78b68a8a7611a1162bcb1282ac8a697a0b15351d4fd790ac8b12422b259ccda9a9f8a32866182a59715115165c991d25852514107f0c3544b6af21622825e4b4ac255c5c98a242545430a6aa2504a196a11a3a5256b42c4bc8388b51b22e43c8b10fe57551145504235250575891f4a083b96a264a90b123a2645e94150cbb)
(br 50
(k 8 17 0x13729c2f56d1492d422d6728616a9286298610a524286a08cb96a10a618bb5644758d14d10a6544a93324ab38c685d9525642ecb518d2b2cb8cb90a314b38d905490a3644d1431be3c946282748475672da5242865b96a1494fca198628299962b986b42f46291a3a54d0a49826b49f31a6a49f8e93522ed3314d5e43a449d7918a3654524a37d6516d54c49caf93b14514e484afaf250d590b110623454899046a7e28c9f30c534468564a69323145a8339862ca27ea2a66574b10b163492b120618b10dc5a99524a50d9715d17a318548549625da3a0b12a44c94309fada625590f227eb385898a3a5415840b72743185d89905917635c1aca72a47491a11d2b24e93e588a18b0975514968a1a9a28a584a094347450c751512b25e565161179535671413a4bd058946146a08519321324396a1411d42c46915235cc50b536585)
(k 9 18 0x28617a8a8b39211d2998c506727e12cc18832665a8ac8c60c4afe3a4b3a6650cbb14d1971762664f9525a459c791b23a5790711452f4628b11d2a085494137c2a52509f84a8bd21c4b88b24e4195332e2fe9993b1514fcbd0bd316908c58bf91618d4d0b16bc748589512be14e3cace14962c9297f65c4fd1f0b7504670938c320c5a9532646b4b3849d9722d1d1ae14965cb291637c928c35d4215532822f216aab94118616a264269415841d4df56424aba85eb2ec68b2a7e27e23a2c20ce2dd752d43f843986cb8534abb2299879282588a08654a09254fc6bac227ea691559c74ae62984c87497a2daa996129216ab396e1fc928c365c5b42b2b68b51b2b08e9234254748792665055115d35c524b382cea897a5645a8b6952624495971d2b085e972c58545751d24853715d32e494a0a861062f4c50274992e45447488aa865b4bd1591d2c685e8539d22dc85099ace6c821d592ce264b50751ae62b0a17517a4a892ace286ac8cb8439762663c8b20f20fa5d850d9716e5a86095236420cc509513226ac228274831423ab3aa24396d11d2553f5cc77))))
(br 111
(k 5 11 0x2e41764a8a327ab18348ea4643c85a9522ae629731dc1dd610ea57c8c85e95249c9e85e91a2049f)
(br 107
(k 6 18 0x51498973262ac8791d23146c8b128a4b5571351bd5106ca8ab285a8fa4ac13a3045aace2e4b9a7a0c526c608b532a5ac59c93a7a4ac5ca6e09b5949eaba29236525)
(br 143
(k 9 18 0xf22648c8a9234bb0ab95d087624994ac0aec4ac61823a44a8d927c16a4ad411d2408254a093d1021e4508e913e3645c91ab88b393d2a21d22ec53ab2b28b098a2321f4a089909b9325c8e91b23145a8b893d0b5ac655cb923213e5485c9d22b2628b19b2468a0a569a80652643c9761769e91a266348c78b6ace4fc5b57f50409b2ec5391a2a46285b5675059b05653f0c6b288b2ce1324fd9b1612d453ac614e13229c5053d26a35819c8d08b2a4971364f8b39612c657ccb95706714e50caf8972c655c8d4acbd099ac6046ac6b3997146338bc8ae8ce958370318fa23818c58c8d14633b0e09d1522b88b27c0ca469192ec584a08d64f41164caba468959634d42f2358810e40bb1ac8d65c1f4a088e25a16161d5d26c2b2b088b16a8c82f49b11a26ab0ace16a13e5e8522326290e2322662e95d35e3153704d8b88c5574a0a562c26c8468d62324f94e5885744f4ae93f2664a8b293a0995747515d67c4f4852c40aa2ce55d5d27a4a85493d4d4624851355040aa4da4a1625398225c25c5449a9432822a4bb0bb1ac5159714e18c6d53f15167cbd0b1364286b08bc8ba89f90e8c8a32c2ab8ab8a196127ec399524acb81088f08f55c9f94e4dc13f55d2b59c5853d2d51d)
(br 147
(k 7 17 0x4c9720a14f45c89b1325e84e93d1725344c9821362d62096216230d191432e628623c545732c4464b38baae62ce4d952514b994d2a62eaa1ac216a2ca5e96163429c5495916730c8c9734f58709eae6d88c38c32325a430c99654ab8ac95118b2ce5654d0b3a76b08a69614f57915736413d6044f94d0b2ace479535845842a53555c90a668e89e95912a2d4ab945067d3d59c8d9575c48c88dae629a55d3711d2aec685345aace5bcb996b20d9b)
(br 155
(k 9 21 0x13d13c5442824693d0ca2f573165162db9192664848b02b91616f26c278972425442b21c447b022ae2687927ab3ac64648309d26a4645483c9515cc254a29821d859c9e98558c8c8c60c6c784ccbd11a56424a2656320cb789ab1e31e4cd4d15712527a7496f31ea08b18b18d2c689e96332ebf8a093327a2dc538c108358c5a8752b2b88c31dc07f30213c238a658c4784e94d151504775ccac8b5a7a21c26a2d6b692558c4d46288e50c8c95120d3f2a6057af25755927a3a4928a285ea9a14d314a716a58cb88b3a8230c7487487491a5d5251415755124211a26c618a896229a5ea2a167544a08b127a3a42d5154d52b0b909b2c4ca93126a50c26c58ad64a89d1024c86f09d11a99811a5893d1b43b858a9aa080fa4689b2c4594ac92a5484da4a24a266152588810ee4685887d2664a89aa7a6084a88c9627480ee4a9152340a44ac432c4565412662ba9e96a04d9452b2ab97f29a5b4a18b15045a84c88a179264265412864684685d5ac5b4908e927a9997a5d85e4564a195d29a589691532a42b24fcb15d43b91913f1626084ca66b28a99461652ba504afa6650d6716548430c9991b26a5053d0a2af25049292113d4cce913d236514ba9592d51d)
(k 9 20 0x2ba30c214bd15e2d44e8474712862c6474630fe20ace1432f4618af11a2d46c8ac8e92c43647f1940b14745a93d2c226ab1ace29a3f84a95e2aebf8a616a4751904d4955cc2f2b0aca4cca184851d0bd27a1e49b08e9365d85e96358410a5e93e12a474a894111d5653504694d26a5c8d39822f4e959c770bd1d24c8fa4e95123211a465572ec4d8585511672f59b18608d5fcaf09a89a962b3ac60ee2daca8b14743a42f56323a5085884657f27c9a8abac62a21dc9e8691d28e8999650de50c9a83684687f2544989d264195410a0932929761615fc2659b169474bd3042e68e89a8b14644f56116758cb51572ce6c84e8b5314870548c529a57cab8ac90e50c30caea7ab38a685e8ac932ab82c56715724a4a97d27a8e874a82a8a56061c6192b5b59727c346cbaa213e8c8c513d1815355f26a12a4d98b0468a91974d49f0cba6a33895abe315630534b12825bc6ca565fc4aca697a4d4152bfaca2c8b381595454d32a58cc517a5049296f4ac18aa893d2825a8ea2562b2ab93d1651950bd26d5727a3656716d32ebf91b0b51b292a3a11d544465873525ac6197f159594b7a86538cd8c4858976cc84e8d22bc2eca98551721a4428c55fc25416226c992ec6283b8bb0ea57c515972865e95d24a29d650c08bf9255b4bb0952e434afa08d16527a544a197a26c2c2439625d86911629d5908d2a29a8515733361762f45c8c55fcc5a821325a4a092116a173594a196216a2c43b8bb136a884ccbc9628c8ac85aa3246d3d03b97a5cc9e9d20a72c41e855042a7a5e8af17611e749521624f4d9474b7)))))))
(br 142
(br 108
(k 7 14 0xc61461624594225c4c8bb0bb27c3b8588a72dc6c4b18c30fa186ba9571325491a4944fc4c49aaae0caa1aae5343d98336616ed085fb1e2ae9aa660992fcac89726a5387d13f17726a47cbf494162a38aca7e4d4c327450c51cae89cb2a1dc2a44c9195e42dd5b4fc2fa5f91927a998a31ae087146ab89a97e2ae8c8ac93d28e575431354951f15917b26a3689fa8e13a5b8a949cb5)
(br 116
(k 6 16 0x1529f85d97a2bc9f93227ea095d11a2844e8a29824e412aa29624951f13748418924c515194dc0fe5f93d04688b2f44d9454fc9289f92a5b8b11ae18f3049fa3e27e1694fcbd4d533)
(br 96
(k 9 23 0x874ec2320de46aba2a22d4932829c8a3aae1635452504f27e5044fcbf27a27245a862ce27ad08b297e2c533027499154b486b3120992548d1330b24dc929520bd2a4711334644645455f4e5350c32665545f94d11e9984fd472a44eca6b425eca1b3217e28e5489b6241c5811675c45844c96705f2fc9e8a6b42b484db1e09528e438715f417d2a426a662e829c5a53351c2fd2509b264c78d208b09526449461952b384c84a952ba8b09694f4930a9aa24cc2693d1336544cd3514d26e30cb14e44cc2545d465271572661512648f8be91f5a4d08de0ab95d1555445a9324dd9904c975146a889d362c484e88d5045453113305faa2b09415a54705183493324ab39572eab48999571869e89513307f5444e8a32649316724a5045183e93a24e47cb194526e5d4ab9624f535024c95274268685334f4a080955128c2641a49d2fc5445f453ac230cb12a44d44a93717d575194ac0a757c9b8991365884c8ba624b48a90234992c49f8a92ae378bf96908b64427d8914717463c1fc9a87726458ca9254154b52fc2d427e4a843a4e5f8d711abe8718264871c65cd3f1352c61522649d16a5f8238a728c12c4f8a92c628e588b511a28d7d14735d8315524c16151cbe9350aa254a91514cc254491862d4655394f51b)
(br 90
(k 9 19 0x3092a2c40de4c86927a9f82c8508d255cb493718c4985449fa8e27e9f9634cc3190a23c4585757c618971bc2fc3912628c4fc99a6e5489983927e21ca18a90a392a28e5189618f54451d5727a2869f9331bc710bf13f564498b12c228d190b113a4cc9e9592322a258ca94d46b8bc8ac961054926bc93f544565b115327e56d2504b2a6545871791775653d15330e55c30c9cab60b225454a4a9a8498b11394f48c9796542aa4580bc9916724d51135275331252720e6a882b23396206721c458b3926a88b493ab08d98950955d49fa320c61625e5532865f8499332b2266bc93f1ec50c9d89ca661c53d2dc26450d59045838ab23484ec8b12b5449927a2f258aaa30e0bf61c6918c0c62993d17e32ad5a7213d4e44e5534fc14e27a4bb2e50c5a455cbcaa250cacaaa4cc2f65355527663c31b0e4fca951d2713d3062a430641827abdb0e4fc9591912728e4e58f2fa495430e44e4e3146157654c385194326e61c3893d51c4f41c5870b24b8b08a314550ca90bf4953513d13b2fd331251322ba4cc4ca324d44681ac972a455d3724c2649b925043a7e5446b13b5845dc9ba720aa1395f583055564cf93555c4dc9f87e08b584958e318750d4712509367d331430590fa4684c9522721287124a0b1464610710b12568caea0ca21c4ac995455d02a53d1d4564591764cc971bd1f13312b5645653d0c7a724dc60cba85888b2eab0877554718ab97913a31e2c2ab962cb8aaab21872a53d0b70772a4bf1432f663c2fc7727a4dc9ca76a384eca3847b3a4598f15b27a286a3a561475549caa62be54457d2b27a4dc6349c54c519ae13a25638cb105b8e365cbf058892aa2cba6a13554471b960991351d4bf1140990faa897e1d44e45485b2c44e4715f41a4509262be24c9b98717eac8186b49792625493928e5653d4fd1b)
(br 88
(k 9 16 0x4e412a9caba282ad85194e09b58453ac627256c9eaf22f24fca09194ec5753300e553584a685389d2dca185d26a16e2344d80fa4e88b17ca9232116bea6615329abc853916ac828e63d5950c8c93504e8990c63288b1972a48cac25f4c30b71864d423d334e5270a2939574ab92729a15e58ca713530ca09334dc2c263cab89b9863789e8618afa4ea694323e1869b95711f57423eae92a5055905d96110a18c11c42aaa2669f8d7116548a68baac255cae8955645443f8871792345353f1764ca8e1472646197504cd4728a28d61186549592324dca1a6a95838c950c60631bc234754cca087d2c24e493a6a2caa39161422549386913242854c7192a18c3996e08b0c60c6ac92a1a47f09b863234a31392b265c51d632f41945087d17a27c318951361a45b93a0ca254352a38d4a6e10a5e94e104564571ae0a730c4e89549c0b2378b70851863283289b2742747d0a983794e3989b9474cc5b863255792a51b)
(k 9 17 0x58c2a24cd552b22f25d8acaae5049e813a2a499554bf15f48410ebc933242a6a8e0de28e544bf0bca9aac8909262553f15127e55d4303893a1463485ba662665e421c4848b1872744a8259463280e43f89a84e56425cb755450d972fc29c619734fc22c9b26432ea195312617e28ecb89309328c2152130c17ea38b71974d4498a326417c17ec3a424d5332a42644cc6191628d3949c266348a1a820a330638d6117926e4d56317e0a329d430194bf584a1a664c8a283197e141132a888b26e25ca31354cca904689b2643489ea669c84f493051a8e24c9c94e50a3e1c65049a95912630e6ad415553d32228d352ea5944aa8e2c628e485410a94f53713f17513d4d4a889faca55ca76fc28c9b9421520a94fc5183a8ad952a984f547505876c49384f5432e649c51b4609e9524e4a71325959513b28e2ca9089a85fa8e24d831214dc1c4950a94f49ca6626a2141dc991594dc438a10e2159272a38a397e5185fa4e04c88a28ecbb0e27ecaaea1524fc595474f42152130d1b))))))
(br 154
(k 8 20 0x2722dd1b0b50b512a2649716261c25417e4a8c558c4fc5b0c51c557095162438a747cb18aeab9a9133132b885ca725dc438a747c4fd3b17646c8d08f95246c4e4b10e911b314588d9266b699528a4545c93151c0b3a66b18b594e3123894147c9d93f0b6534bd0870c516ab38bb8b555ccb85c9411af5dcca93b2625cc5fa8e29c315250c530d2b11b051a3631973141134aa8bb0a9a822b6c388da8e2dca88a0a5a4c40af2e51b4955712559caf96b35c1f4ac88d9732e4a88832ce57c6c93a24a2f48f8c516223ec385c95124a54cb51865ad371be0b516427a5cad62d69c8a9a4a159274a88a736527)
(br 157
(k 7 19 0xbd2ee45aaa9584aa8a4b4a9a6e26eaf8672660812b2338bf26e1fd670ee25c2344b4ae8ae986494b7879176958a8a66a388a9192d45b823454a8e13c4fa362362728f92526658c3b9533142d42fd252d624a4c49693231e999372322dca0aae24a0e259c6711f4cc1525452b1dc61cc523230e8d87486755c2348716e9f927)
(br 160
(k 8 19 0x27a06511aa38854ac302aa93a2beb28b0846a726b8748b1172969310a29d2929571be2be1d21d219cbd1722c4538874ac9b8a394548451d652620a93a49b8bf4953f22a15b5642f45488d1d4c09612da1142dac28b697a2fc2fc959521524d90a11aca9252aa4544dca3a8a8f9ae2144e84696250c5497d1265645b8991532e46f95f23e4fc564bd46c4e40c6a3a362a29f9431be55c999150a947cb50d71375dc4ad5f30654ca1895a3e5ac6f88d8959612726b93128aa393f1064ccc5)
(k 9 27 0x2c69eabe1a131e9c9454dc54d212a22dcb5965025d530814e4b9af22f21615e49e9734e46c8b957c2dd870a993929c5a96513d272b48d90b72e56b1511374e46c8b716a92a4e6b89928637c9f8bd23e1772a25a84acb527e4094304b8a32049e88717e8f8538f20caa72524a29152625a9420bf4fc9b91f24e548d91d22ae27ab59724dd394f44e92d35cb2951292454a2919262484a193f0b547d5d09390209b93949cd7314548e91423644f4b92864fd5313f256464a292d2a6588a984196a5e859c439374fc9398612e6f8995644fc1624dc17e9093d13655ca897a27c6baa612c40aca24cbe92b1be47c93a6604986c9462d422d2b12b2c24e55349cd71865744c92522a4649093317a15f03fab25f8e90f20ee2e8538de24d2b2422dc439274fc29c146b58c2aa69397332a2b6ae8c31514942a29588516a3145b8bf24e9991917a264989154dc55495a8637d4d051a6e5f45cd2723e31e9f9a12be04796a6b8bf09598a5488f8de12735d4d053a565889f1722f44c8df18654d591591ae2f45d0d72dc4fc9346c29a62c5352522a38cb9a66152304748d909f176588a897222c18a92ada29a4c8152bc8bf2c4a709faf250c4fd332d42c4c316d574314ae8ae96a265590535452b25492125a154318712661fc629430c4af2bb97a2b22f4a69712be5b5954ac0c56b4ca8b54ac5d94327e9885ac19cc52f225c8b09c98a5a851a4a24a548ac92523425cdf0972642a4a747c17a6a47d12d13e0d766d2b27e4cc9cada35261c9f8bd2662c4690c548461c9693f17aac8a992b13e5c8c3a7a1825fa361453a45652d27a4e4a49651634849892522a47c8da6e0a30e624ca716e2c42c4d917232e2c265ca32d4146cb96b5cc2e52549d47))))))))
(br 97
(br 111
(k 7 18 0x3248c85891d2a43c9632722b45189710e056a2a116628a92c52113e8c93517a919490bd4c438c0a1a7aa3a2a52d2311955c05cada21c8c88f2c645a2a4a4b10b94d4b39272aa2c4468b517a11aa8891102192998752b4388589c61572c493a3219292a3a0c39165149088aa9e57c9f94b2ae9198a958ed)
(br 138
(k 8 21 0x10e64966484af049a42b18ad0b8a6a4f8e10fe23c7691d08c8872ba949350d54dc8e8a31628d80bd2109d2a4418752fe262648275211524f85ec5695224c25c8711a5e8b595310627c989194d52f15313e5394b28612129e24225c41a5e12e27d353547689a89729c588e92961da9b91d4cc15a5ba46025d3d4d404b942a89524d41524b98a9783c84b8754bc13a9788621caf12f26e65cbd989484d51da1fc4784394e4749194f4ac0a9584262484c54a46bc27c4397a1425b8495ab2c2958a6a6a97850a7609aa5e4b56b0f252427d8113565cb693b4f4709aa1fc7691d246a3834e4b82737e5dc4f16e21c1924ba5e0d52529094908b2b45c8c9246474748ed27c4d52b0fe23d27018cb54dc978ed13a2b4bf)
(br 118
(k 0 0 0x0)
(br 140
(k 8 19 0x8da6a224498b118a48c4689194e4b5370489c229c2dc8d17e4b495a4e1c24e89f09d214488a9162664a597f5acaf96e6c85349d21c9b92312e29c13a4eafe9e97e6c8932f629c3b88b0b72cc56d532569384e91a8e84749f925152214bf29e234af13d15f1fd6b0b762cbfa5211a5c53d4749ba7e4ec2cc6c93709a2c42ca6a5249592118a38ccd0c519a9784bc4f9231627091d2b425e4fc9f10e09f96e19c57a7a25c438aa9334d49d13f0b713f25e548aaa6a4f887171335290cd0d64cca882dc9a9591324f89a99a9496626a1714a45999a5384f5354846c890929314d5)
(br 141
(k 8 20 0x4f4a381e41664f8bd2149708e1264846f0af2424fc628b721c484a89060c9484485552624fd5f1662bcc52e227ca393329215e27c4849f93a34694a7a0c8a7e9e84e8c5485250c510e27aa394e25213e439129a8274508bd4a42345b9312be5399a6a8bf25e09b96e2f49f94731414727e94a7a6a896a4e2fc66859929494e10668bd4d49093314e4fd1d0d5092a6a54454854a423348e85798a9487f12118a9984395f135334a726e2c4938bf25e958e3)
(k 9 25 0x539c20a2a6238c1c6989674d4a196509716d2be5d4a716a29a948e30e34d462a7a51c5b99a4dc1ac5387f26a4c44d47d1429484c8b751c4f49a9672de958d93349b9431c20b725c418930ee21c5388f1464acc51522b52508149d2325a16e544a495f18a1b29f862a8a5044fd272562f40a25487113227c4182dcd9284284bd0fa13716557cc528e56a420d927e92870d4927c4392b2be292938bd1253153d02f4324a90912dcc54845389f1311523143c82dd2132454d2f4f4959490b498a19a4c84896a2dc534a912f14e59c654944f418d2514e21c669129a86293324e9d85e92b04f96e2b49aa423652d062a6a7089f89f26209f27e5097713f3149da7a13e24c3b85492e9782a4c532404ac6f2cc9703c89b8790d64394f244a39426286495206f2f49f0c513e2a4a709e93e164324c52dc4f44bd2709f2dd4948427c4d40b327c9349c3a8a713a9e9792da0c949d4916b4c4324538bd31424d2f097926274b51f41524f8871922cc890c526a2de1529792e0754bc4896e09d1e43284f0fa4f8a709f1ad2509f89d2dc4b92b2421d46c8b509f2da2dc9a92729c3064f8a118c5e99a949aa2fc14e1b26687d1472cc54869cca87d3652709796e334598d926a4e88113e938e11923284f82649a93e4491a928a094b56c3880b74fc365272744c8e11822352513e484a109f5842cd4314706696d4fcd92864ec9193d26619a4f52f4c424a9392f4ac26626660ca993b2864ac36499a5e5f89328e9284d4d9256938b32d44fcad26e2f4748e34740fa0a948443a522429784848b10e242598a3a565dc4a456cc913a2cc244a92569a82a52525a4a42b410d2b2a24593516361c9fa5e62818a979523a8a2a761224d44d52529c6c9aa13a5a8bf246474af))))))
(br 118
(k 0 0 0x0)
(br 106
(br 112
(k 7 18 0x24a4640fe948a291b24a4cca9892a7e4c48751c0b347c2cd2551d350c61ec1669a89497a9d84382549729646c588a92cc538de15a2f52f13d0aaa52af97109d4f4aa9625144693114213f4a49a97a8f95325e26253845829d63275191292a44eca395a0a997a574599194a4af93126a8d84d4a99669293e06297a4d4aaa5225225e998aa9355cc4d5852f618cb896749c24c9785693e9282752912946cb309f26a524b8875464b7)
(br 151
(br 91
(br 105
(k 3 3 0x15a2f498891)
(br 90
(k 6 11 0x948548bb2a52528aa486c9294fc4a454533226638898c198e9885da2a0ad4fca4a320a25353511513a176274710ca4d4bd)
(br 146
(k 9 25 0x6295d09613e24c8b0274470de549295242845486e2924a8998932266384e8d948460c60c8a95d2a460c8a94b266908999135c46e43a94b4fc2a53b1192f66383a93b49c4388a0ad3643c92923232418eae98a2744a8a2a4224234863a62334611515449fa665ec989192824a4b893b22626627ac1913524274950971cc11c4593712e4985d98327e614b38952e251c999a527624cae91958c454499331b29089984898a4c424d1322a4a4c7714544635152fa4f427c9d1b251c51cb88b892221ca2a6605d25ca389d4a55304f8913322c66c9152843b88998e18e3589889a1424a45d91519a32866a32a682742249f18ca486c95a14c9987322624c52c13a9e8355249b95226627c4a437952a9850a421764d82054b0de25c4488b31425c6545495527c454ad1272f6488629762529898e2522524984d9761424f89498a18a9092ab5858d3f04f88aa586f0d916f4cc4cd4b0de2965d915252548a996325c9b89f91333418a4b9330de16c9b889a2a4a4c7043a2a093315831632ec60cd926690b9e0a253424c192228a909f4cc5d81ac1a6a09fa66549211132ec534d913d4642a5150813141cc498634d44846c89f2521b254854a2a378448c506f5545d83712663863852c8c8c912a4fa7e0f23648ca423346112118e18e18e629212762f65492218e8a862a8218e8c85483a9420ea638d70d626c648ca1762524849113a4a8a9a6a298561160c622a9b82444712a58d8718125ca2a7a18a3644a8c92329685092111222c9a89f2322549d04519b4f44495d0a922a4849d25a1b822cc515226c4a8da15e468c38488a59b2aa9630b1a6e5d9470a99222545d8b610e4a49d92e35c2445499229827c4e9214fc4a4c712a4646108918e27c4a8a92522344b5152324d46f0d9335b1)
(k 8 18 0x3149f8d927a51c8a92124e4d42422c4448319470630531e51515522a94945232a982255d15d18a9694744c51c731bd4f00d49c8c848a5a2b23096f1e41594b52107946493a9612e25a2b48cab21a43109f10ca281bd2d1541223c9456ac46425c5327446496aa2242b193f0288cb97a908ac8a69922b4b191531418a37a26544097484c52924f5271152768cb0e998628bd2660eaa385913e2422b2998bd2625686285697aa78aa85894f12d4ccad1294c5991ae13a332448ad12917a62856465465791532d631427cd92662f44f12d15a534998a9851d535ac5353348444d3d0894d44853113349c9104a5312661955315a2242b5191522c62b42b5331ae909354542242f4c52a24fca98988c54545154926a2be129315532625252113d36499aba0c524e4848a92251444d315048b))))
(br 55
(k 8 21 0x1152324982ba5495f0fa465291ae1424c82348a95212c6b92e1424598e1fc142999190931228a87f27c2a44f9920933251f1290af8ea1324fc7f12928e52c9f9212be47ca91a69886511f11345457c8d09f11627aaf9524cca1093254bd09f0959470a94c48c87f0d634d5108b4d51522657810c2446b15b2329f8ea2ba204a9a5611f58c8991a3194709588998e4647514c574d32bc1dc5453d24c2444f457a564d49092e28e44c2452121c2ba8994f26606b0564887f21c4d858d332ba4ac9707f2a41e8549131d4bd16324251c9a84aaa625812ea99521f4368a78af1dc4689327e1fc4399235cc508b0a912922a4998e47c1b4c513627e4f87f1ae21c649120872d44f9b214723e9e8a91a64d428443a9213d2546b18e2922c8a492927a26a8a8d31f426a9e8c9256334a38872246b826a126da88131c9107521c5052b19235cc5022c952be285212a22c68f896a2626d5505509f204aa8cd464b1)
(br 67
(k 8 19 0x5d18d4b11657c4b93e13a418d704a962488a88b11369584ccb132425454c92a564ccc524e26c41863226454958771f4498909022542ba455532561cc8982e9b2458a589f12e99873c9f13322a51c6ca42034255312564c95a2265449a8308c55042a24ba660c21b89083194b1069289309f44c12a41a6a125545330953147d13125a4548995f0fe2a29f8af9314844cc89a3225629699a6a4c97625626c8c9352d457c1fd1312715f44c8a92651c468a9a6a13a2269491523e51c530751424ec469060bb26c4f481126b184e9354cc2a64587d2d244c2852908b1a425c94a666297a1624d4d3)
(k 9 21 0x14904f264ad24a1dc8c93503f9272f4a112513d4ac4685849aa4a2f44d4c90fe14d530c91dc2b45e9325485692b1312522a89d2d41150b49e93329205a5e95a214b093522c4cc5a97615d54448519054a6613d2a5290faaa91518a16a5e8b19620d32c44b083099aaa5e8b116425a1330fa5089b132524bd152495a52be1529a8938552d447cd307713313d632444d434d4124a2524d49091513247c469132a42a2d99352d52b041a3e1063e83fa620814cdb311f0cc464971250e227e8c87d58c9b89298a0fe4655f2265d98e23e3644f44c42095a5494726a04995f2265094726a5e82c82c8d613c3c82c8c705d5dc5513326c514d9226568cd22c64820c8b23e3644e95e0cd4646491f1525d8164359152665685690603e20c8916b126214a386b1154cc4194258849ca2931122459352bea086c88f91309519292849a42274bb22a1b2508af89331c9384d9272e253498890abe454ad1332be54d351412aa2be52441a525448a9352c45e409724d2713f4f52928e4d4bd1f420c4588aaaa4b490a66104ad19a4c40be075465332b4988cd284488948d91922b4469311f49589895f57423ea89192ec27e9393118e2ed410574a9849aaab5a520a165c4f53312a4c4a0ab224e24e2eaf651cbd1191762c64cd5109331c6489149452c464832bc611330b12a69a88a94726a464494ad2621c80cc2da6628e218219355649882a056aaa2c68c8890fa49439106366c18c61150e5130928832b42c57b031c8fab256a3223225cbb26a2bc4b11f1132ec6c90224a0f2554ad2622bc899924c93e0c557c939510c531cd7))))
(br 148
(br 91
(k 9 24 0x591131130579335ad552c689afe63c5656f192335370c753c8d88d93356c5ac31d4f60d5d13349c22609344c63a6e2255d236af82be388a113327c548b35744493124aa3866a7614f0a122422c9992a51ca08a74b45e4a913311627c5a93a0de29c6488b2cc1160c712ecaa9e5bc350a3a5abf82a48b1dcaf9271315041522cc8b2745cd250c72d453c599251ae9e8ba09312227c7127a06f24444cb513e508999765ea9228a1bc9d92527a34c27d5f28e2622cc2cd253353f03144b4ae92aaa8892442aa4a931324ba9471332ec9282d4c1abe4dd3d19a9a8a685091912a594ae91524a4e93d11a2be23657d132f49f85c4c515958c9e84dd3d4944f58d0b1a26bf8ac91314f574a68b127aaa9221662a44a9251624f4c905e91611a2f46f0b313a9293312e11611a379732baac85e89d29c534b115f4f49f54c0299224aaaa13a122079315a90c564438945554358b309535c4f9161221554b4535242443093f2921224f94209695d2446498a454a48d91bc04e92a488bd19aaa85088d61451cb593f2665d8669665385549128aa084894510a05c4912aab59414b48a95d0458532f55309151ca28d73144b5490c51ae4e8cd5e414e2ba29cc526a2853728a49c4b98304598a0deb189f24e5145d8c919aaf82853712e116628458c557c26e628aaa6a1ac598a709727c314c91bc44d2753c245414f521)
(br 79
(k 9 18 0x13d13a1594544989d05646f0956349710ac782da7e5983183fa264fc6c92b2bc1ac0aa498de27e4484695e1f44a98e22613d31c4a8a91bc2d89d29c27a5659b19b70c5357313a5884f45fd134c44a82264fc4d9164f4999525085cd55282938aaa6a5e89389626a999411161352ccac8ba58ca99255cc2cc6302193a26a588599352ba4f446ad616b2c4ac95e1321385ad352f45490619a1324cd590e4274254b1152224598bb0c2648958bd26a224388fa2846494123249c4c850ab2598cb9161922ed3325c5642f49697927e27e254472ba5044bae612ecd8a49351520faae90627a929269d83f89304a8cd1fcb326627a2922547f2c4254ac8cd16d2c551025c9527a598574b366c12aa895e25a5097315129c7104a97320ca98389664ccbd113173125614b313f266514265352f46c92d10a5445091a08d44c3c9211622f423e38a7a17a5eca105d224a951c0c72856b06f26a8c8c91534c42c42f51319a2741bc3e98e27ea98a397619a2565d9665389083e85894227a5a57933a464b8a26192a98c726a2422245449d9762740763f8de2426696607f14249d212da31c8c931184464639352624ca9e28e4d418b464b12f226a52454aaa24e89ad61624c8a72621324fca789089393f4f49889e94944d6b0a79423197a4581f493b7a6a449c96ada162c094517527e5349ea62a081bd3d0932f49092644c3893f4f4b31323643248911f31c7d07f07f19a598c72842848b09fa7a5485aca3a2623e638bb0932cc2553529c324a385153d24cb994f25654ca893f2f244c8db0a0a12f44848994126a17a2753d1f43529e97624254889a622c6a289a99aaa8a291b27622c2cccd2aa54c51c4b53d44d6d147050966bf8c918e27e5d95113d2a5495755f)
(k 9 19 0xc72ec274a90ee58c2a4630fe35c4584195e0d6a98aca6612a22605319c64966166a89331fc92853aba4aad6264459732d2598771834ac928832669a89a925045a564d49093f4f427e5d85997a262bc8d4adaaf8a12a24689b89289093525c4583894e5980ccb327e4957312158c2cc771211665e84ac6f13a2565787f44cc50af1622d460cbd2661763145a819c970bb26535142142138bf8bb12c26e4c84598a5796607d2545254113227a5a8732662749f8630ee2c4c94ec31422cb504aa6a4ac2ba95a265793b035e4b99263c458de12a9585b5470d6578d72cc2785f0a39214fc29c35cb304888b51c6495ed78fe0a62cc242a3a7e5e83029e859ada574c52921375b4c6aa21665653b1364657f0c957d5321c2c45a8bd03156f11a4b84dc8b1350a14f4971fc538d72cc1ae46b1e1ae2f84f48724a12254a7e0a892e12e6cd1b16a2ecb30b363c2c95b12a2a51f01ae54a92312908aea6a5cd6f1354fc771350c19662baaf8b526a4b88b09ea3e54825c6f29c2f87708712a4dcb693d09566caf866c6f44c235332e6b789e8cd8de47d3f08d35d2b046d1f2cc3b8c731e57c47d3511f27aae84f44ba3e9588c93112a1dc3f88c8c7236b99254fc57d374ec256458d305e88d5bc266508b516f0fa589221a624421cb519c2454704895f2a4750a935e3b8c91bc4844844855f0535643a8c71221454f4648912a45bcb51bc970c515257c4e8639622de545470ea0f221cc91fc34c1bc639221223388d85051b2ba4d4a8abe25c9b88b1a69584ba8e538b885e52124aa38c94fc57c25c6f13d31cd754c93)))
(k 9 19 0x9d2c49f2422ec629150c512d2624ac46abe545471512a6b584f55331c54424cc709324aa989ea562ec62a7604fa8e2cd212dc36e9989e89e992af84f49885ea2a37a561663f821c914fc11a2d698a3e07f2d625657857b1e4383245ea7a264588a947d150c9043b024a829c911812ba3e98a51421c21c4aad2324628a94c521045a2a0fe314d4a425253329e0234c92cc2e2468552649e82bcc94844589ea924384992b242a68538af1163d84c95292a8e13d24a4549131c2ccc91322a4a2a425241413245494f4f4a4abe23614e2ecb31410bd09911aaf96646d1f4c4131485475cc47c448990c92629e88b20c4fca7a662622c4958892a252457c98a7aa98166a38c94c4448930b5a628f9330438bd51c9894d52515133028992534a4a8e0c65c4a911f17620c9949461cb591f2668c93e1274fc2d651c5455f4f51f11f63c2f87709997a1761fc4f4998b591a12eaea3e12747d252cc57cb121ca784f47d11f0fa5d81688f9764c447c8d93f12b59c7d132928464b34540332247d16b464b109931c2624c95222a4585247d1325e93e08347c8c8bb131454458b109f11523e314b309d20c54c8b21c5a95e044a2a989190b13148f88a91f1f452d2515509f4f42c4c51275cca5a6622a494af1ed3b0a3a42314638c184eca92eca0993046a8e5389f8592d4930bb0de24a9f93b09753c11b25a48aaa1ac9f93e0bb3157714b51d3312518c1220f22caaa4f45494911227a51c8aa6216d4cca3a4a27a8caa634c274629150a4a8e539662361312544ecc511a53459a4a07910e2c44996663c57a2a13a2c49691527c09d11a4098a13f21c3192a12aafa422d4c92dd35))))
(br 112
(k 9 22 0x4f86fa268e91923648d5317e47c97857ca693b2b497846c9e8af4dc978df47416e9991f14e5351928a9084a8a38939474bc2a5232b53f29211905893a8f9470a92329e88911f4c42bc989928ea6a1610bb2629e897a5a5d88512a9b89314e25e8f94727e04fa424fd3d49d1308985da5259c4994714e49cb723e4851d28a4d447c47d5f2ae5349195323a4cc9b93f0b90b907124e474648c14f4b093127c5093a27a58a362622b48992123e6f8244a391d2c48d81a69e9621629f92726248446d1f12d1474bc8ea26438b72765f97a08714e54c5d8b31be8996b24246d3f232568952762269194926a2a22cc8f92f12a8e92949446447c90a6a4949494126e44c9383d856a424d411a8f92e232978bd24a9184951351c9d891a361475249d821d1913a51c9692924e9a8b5845a764a4a095311b0815345688ca5a5152f1272cd2113d12326e1629498f2fe9094725e24e96a260a3a5a9781d45d8ad4b4a3896a4e8989babe12e2cc5388528e22c6f28a4d4bd2dcc514714318a2f422658d65484b70b105da425ba5e1eccd)
(br 100
(br 107
(k 8 19 0x25e4aa6a4f52723646cb12dc9396b2be24ca991d2924bc954dc4dc25e2dd2516293892a369089b8a585a93d5445785a96212553c57a524553509313290a460651722dc2749518224d3527c4dc5895316e24caf94f11527a9396604fa529195b0c1a469e94729a22c16e92a4226aa4890a2a2cd310b33a454c969270fa2c48a8d918a8988d8568fe0b54bc2d4ad12f24e11b4bc5692a4e8ae84e96aafa7a25e24a4bcc556c4b4af04e4c523a51421d1b2d43f84a92623657a5218a18a5749292751c23c37ab69081bc5bc8f2b61fc23c870d324c9512151cb10274c12921f529017cd32c44d92724a9e81f49d2bc13a5897228e53cad27c0ba53c8e87d4a4b305195d0fe4586f15e21c26ea7a762c453cb308b166a381163d8c513d1bd2f0da49c22c51a7626e3184bc8b21c4bc4386f1dc5996a2ba1a6a794727c25e4aa468a84949f3652b)
(k 9 29 0x4bc04c90e4f92727e51c9d95a5149aa3e2624693d12a2dc5a93747402645747c9f2a64ec9f87728e21c9b8b72b49a88d25248493a5a0fe4ea4e2d4438a69274bc9e897a524ec599374740989b2568b90894752f2861ac9e8e948ca394f11a254b72420d90d94749e893176979271664acb79472424b91f11e1233644bc438b72764f495855d3f16e4bc9e92b274b38cf92f49c328954749094711a4fa4a04c523534a2a5e6282542552b27c9a87518a4dcbd07192548c748bf25655c10e4f85b85ba4a3152311f47447d2108713e958e92629792928e49d1509796e23e4f95f2a648c9494727e49d1b00ae9e94d25a2049098a9794716e46c8a8bf11a2b45a95e05e8a79292a62cd152be4fd3728e0e34c4998bd15a4b494a8a0ad2529ba7a5b89324a0872f43145c9492622a29e8a6a4a2b4504bf2be4a49696e18a4786292e97843a3e17e4bcaf05345496e1bc4a85b97a9784bd5f4dc4fc6302d4b717a9793728e4385ea3e23c578934741dc1c69784598a57c4f28e27e24c3f07717c5785aaa619c2f48711e2a64b92b24247d2309496e4948a96f26624c9792323e9388e86988eabe8f88e9252fc475152a61491254f4a2a3e4fc4c94d23a9192d15e4a44e92727d130bd12517a27eaa95311227c93a3a4a49e9491892e25e447816262a8e949492ce14748d3724e2464f81464f8b20468fe3187310a5893308726692a3a05848b475471b413327d1d2463b8948bb1624089191d2f42eca909da2a22a48c9e92518aa3941045a4627c9e87d4a5210bf13e4cc5aabe1164f411648c51c9194b1122d56121d1d1021bc908a92528fa5611554c25c9b9572de2a224e54a7e2f450c628871025445eaca1525d84f8bc97a8a84f45948726e628bb0939162f4b79374552102f97a8fa46525130a893349448d1f0e24f4a49294d4df))
(br 94
(br 141
(k 6 23 0x5f8b718a5246fa2a26e37d3b14e57ca39c64f42b5512fd1d13a5252f0b74fc4989793e266a389714e57c8f92719a3149684749994f5548f92725a52462a524f46f95344c9a923)
(br 116
(k 7 22 0x4c92f56c9188ea3e23e4f93e9195d29a0ae9787726e54c2baa894113e524b727e4ac4dc0c55fc9314e27d5115518a5d93f31d2d19a04a94e4d84b8ca8e96f0c551d132662629e86693d0bb12a44c9996e4b52109e93a5f935)
(br 152
(k 7 22 0x157063d6127a51c56a3e09b47d5f09f28e71815a5489d2526f9334ec51d1505698544d530a38a5ad228cb38d2484713125e4488519524a42a4ad37c4b9134ad1d0e34bc11f1c6439372668e92f09f8a88b54bc9b9c62748aa264ecbf09e92f0a8a269194d13d51c5ed45113484af93b25a719350954ac8a98e0a127a2d45c92310a1d44a9450bb3142969499a4b48aa265b927)
(k 9 25 0x27638c51c8f85ba7237c22a8ea5e23a9193f12289838d1d50c96826e4fc99a7e16ea39512846fa264d49d84a8e322626c2855f47c17e09938cb72b22a225cae9471fc1634a4b72851326e97889a861363e8a90df1c51d05f92a37c2c85648e8a92844f89b2828f88f8fa1c4a3a2aaa82f27189b91f27e5093327648d1d28a4d56d1330b08918b22729f8499526f8b086331c575130a95543d89f47c585151234bc5b847c9182dc91a5ea8a2a534a1823e4dc5fa5e4ec6f943455552da4e40b74bc22a5baaa24c31d1f17e8988aa4623ebc84c8b717e29d4309c9262ea4552313e6f8389131232269b891a864ed6d47427cb6a5a7195a136050a3e8a85692148c4dd4d1134a422d3931cc504bc4bd1f454a198e2fc099155632a24fcb70aaa5e25e6393f5349180a198e9793747d7916e968919be51cb908724624cb588b13e29c999292a62dc2a62dc48a6e8993f25e51c4bd3929a4b54904fc9aa3e8e84fcb713e5dcaf890a8e23a484c18934cc51c90a3e23a4cc5b94f2ba50c6289716a978474b750428eb688e92f2dccb8a291d242af8d328618e62a520c71722a46284e4c72be2455d12e2dc8b0d614531c2425698a5d47d11d5e4a094f2522d4a1a464b51306385691618e48c4bc63863ab21bc5f92347c5b8a71764755104398e29e91a8616b47d7b38c9a9474553d09d95a93813737d614742aa1be5b437d55102564ad4748708e8ad0f22a49c9be9d89da922765c893050a8e54ca48b916111d37d2327c2842aac78ad2b225ca39231262aa31ca389747d1519a5252f055c438c747c5393727e48d1d24e51d3d097a7a9a854cbe84aab29e94726a17e8a9552469484bd3d0df47459a263152b))))
(br 91
(br 142
(k 8 27 0x991122c64fc9c94b13f53513246252988a68bf195065534b88a8a522252f46418c664990992fca192a112b38565192a24a4a6af256cb39614bc4bca6aaa16263abe27e8d8978c71134a4a694351c4fca5832a9a4e44fd331194bc5551b24a9b8d71194d43896a24a25e2324c94d4fca5a265b4ad891ac24e44bc91a620914bd4312f46c2329f96513246cad929266226978afa469b89b89913757c9894351c6b93d24a5a87511a509271252624e84e9d20e32262fc284aaa5e22c6396a55ca39311d249d1512f0329324fc2652504ca5e5a9b246c63d3714d1b257c4391b27aa385f93710a5884393731c4dd23097a268a8d723249cad0d72a424a1325d9214fc4fcb304f95b4fd3d16a29c588d928e4d4cd)
(k 9 30 0x4552d16a314a28cd0a08978b1a8e2cd1b0f62ec589ae2344eccd28a4552113b49c22a09d1668dade4b4af92115e53c979ae1d4488bb24e3353511519a94a6e03148b4852719a4bc9491b4c416a1cd1b18e4fc669214f413a3345a8c515a4f48d89535c4dd3535cae95715223c5789f286a58334599aea4857ace1aea79332764843356b17e31c30a6ca4e4fc1bca593719a4cd472a61b231466a5e455250b3145129262ae86391a628bf86b89ba9e2d4938a71162ccc54f431c2cc639531529b8b525249d4d04ca524e85149998e9f851c652723144a8d724e928306a98a594f1714fc4ba8e1d52524e514ad15f132668534568a995222c639211662c53724e51d15065d2505aa2a569c62c4a48569391624f4c71b20de284a099b1625344989518e244568a2abe4dc4b88b31411a928af895116234c513e28a6c93d4a44e8cd4bc5252d44c49c12e63863a9e2a6525274542d5371532749f82bc588afa4e0b34b5370598af4a49544c999353145a45989b28e13ea08a0827c2748d2e22552509f2821bcb309f2653f037a4a2ca314074b35753d2aa2d4625454a43151312549c29e2d44aa52a499a1025046c8991764543352925a4d454a4274809113e929334bc9e9292be4b51329e26a1454d4a79253149987510a25444d2d1764549d92f4dc2ba25ea686d2449a92d2be2c462a361294f45a9132744a427ca7aa6938ad19a8c874925062a4a8994f13a27c5680de5d8b54bc488b90e94845885a9372a49a862a9227c45a2a2ce3a54725a2269382544ca421b22c45a90268c16a988b922a9a85389892a9e84a9d227c8982bc4f8b94d42652f26e51d2535c3a444c9091b24e629194fc3a415e4bc23456a8a628991624f51311348431415e9796a8a849d1524a4a862a9a18a9a862a5a63806d102929852e25243a93e7493924213e4a9432ba4c48993533523))
(br 88
(br 143
(k 7 21 0x4288c8df2269e821cdf2549a8bf13523621c8993d2d42ba2ecdf0af5945a8c726a9186295a5149696124d5508e2fc3787b16148cdf16a28448d3727a3a463810e9d9be4fc56935097b062464c89f8df26a4cd3b15157c4398e10ebb81bcb52bcab927464555134745389f11d27466915)
(br 116
(k 7 21 0x2da535512ba61ca38a492a19c50c9795e15d4bd2d31d1345422a6988e9132bc6082552b2d49394f2341592307224e1f4851275ec49c4712718c49cbd8fe10a09348c8d57c6981951354423491857ad65a98e226474b335c9f89588f2ce0fc2f95313e51c4745451327e578b32744ac598978a788b11e29e9683fa6e0c657891891a5a9793f44cc702d51324e2ba47889a3263893889a5e534a4a2a24e4bca9166a288ca7a628bf)
(k 9 27 0x1fc9085845cca18c0926908a0a4e2d55f15d4548da8e23c5794f1472ae2cc9389385792a4c94f0bb2d457c8e98e9d824253d5f2523f93908146cab849936252454d327613229c6c94f27646c46d3d22a9393e2521321bc698bea364a837a2a1361a69e93e18aa38454950954f5351531a647424c8d26a63a5e25a1492b427cb90b923ab08fe25aa18aba8a4a41e4948953144e4a2a7a15f5249e8b93642bc4d4a1aba1775d44d4254b90c531d6116150c3c92953c50c9e8c54bd1548c4ac0a346c9088da56b797f21c256a08952ba29c9315e14748493abe53c21c46d2b5dc4756b04d52b254908931469784ad2125e4d424d2754c11a2b48118a35636427a958d92523e8c095d51c4989a8d929c9514f14eb5828e509515844acb92644acb694324e09e8d9255614d46296a12a07d45535129132a884a96a0b9272a39150b9284a892923421cad0a71269389493d2722b43485c8931f4c531d234dc13d34d5704b493b664e4ab92613ebe8b516f5ac57aa60b323a3f8609290de639270b0ada958314c717c14d4ac9312b47493abe2563d89e92709e94149d2b27c57a8e15e0992bd6d09506f0c657a5627aa889f13d25aaf8c79a650c27d2748c2d44f416a5447d15e2cea098a63831c9534c4f49f0aeaa22a22d469a7a4095f28649d2f44c091a329f89510e51c57a3a27c1064ac26e23d19474aa9492d44381329f94d2a25a96728e57c4398512a8994513e9793d25a0a7256515230ea11e1ecbb0bb60c1e49f1265dcb592d55d1916d2f22f24acc58a10fa91895ac210e2845ca86af95b2ce484a782b28ca469b95328e12b2c24a9371261d4ad15f0b48a32be4ecad51ca795726eaa848a7a09f2aa8c94324253cb393b2a64dca3a666f831c378930ce1264bc8744c4bc8f2324d49591b314e3)))
(k 9 26 0x1c647c12e24a579c62569192711331d1913a5a8a70d736444cad05d9352ba594ac9472e46387b04891a5349a82bd1331c2bc972d407b47c899592d4a38850fa5f89793a18e2fcad24e29d1519a4b425e5696528e56c4a9272a24f5252664b48c9722ec04cc6712e8f8919be4a89d92f2b4254bf11f2466397235c9388528e8a8a71131ae4fc9e91f27413a929b2132494cd0cd3049f0918c72d422a095a3257a465a89195a46d2f1d22746b92728e11507726e23e3795f48c1bc8f28e23e4b84b0f65a8e913a23e5485a97e35d1319a0d727e2ece923e1766687d142254a38ad27c24a4f9b28e8a388a8d925a16a8e93213e608c521c14d265131ae0ac92a35ce914e18ea393724e8a82e5271364e84ac8d31438ccd15a0972645681164d4b94549f13a31466a3e089a3247c4b93251c5188d1d22742eccd1ae2b51d1be4982265a9320993a52f0891264685a91504688f85f52523a1dd134bc6b9352d4598a71260bf1ae5a9424c8de12531c454e92429185f8e914e2bc7b0132234b523e899d24389d06123e4643793527c166b6859a4e4acaf91926a668928cd36429c5d84696647c9a98a13254a5202bc3b89703da5e4944897e8c96a4b43e89d2644ac4e93525a2ec8f93e1660aa274608b324e4d49f13235c5185097e2d4cd0e92a4334335251522d4439192462348e9b22b425229cc731481))))))))))
(br 113
(br 105
(br 111
(k 6 15 0x1752c457d3d2924b42153108749408b2c44b8fe2bc4b89117924a2c51d21c2c5370a59214ac61c9b977474318672ac29453d772ed232ce5c893029d3d4ac9296727c768e5)
(br 114
(k 0 0 0x0)
(br 118
(k 9 21 0x588284c116a19cc5112126bc8a12c45e4b092a26e9595725a0af315290b50af3149ea429d89d9572ce13746ca590e2b810e4dc5097f46c09d6729655d3b18c24c6f1450da244638bf1823255f13704290e1924ba3a5bc9c8b5aae0873152922a5587b03c99215e4a55f14a0bc9550ee2544d53146d5f2924f4909624f88e82e6a7a7610e65c565372aed986f46c3d98f2d654d330871361792c4438691020a5552c216a4c85a961284284590a12c25282ad5517e19c909822862845883989714212a5daaa2c2608488592d4c909e9922c4968e219264c3c9392aa10aa88d0a8a588a50e625c214a32429e8a109c85f2fa9e84b99260807a8e89f0a325c4e44a9453253d14a284909563e8891ab2ca15529a589650b22245514a2ec0a2abe3e9625944c8a12fa294850bf242284b51394b53108514a0a517610e429624b4710a31d42845196a4f54909716228c1e4358a32943249f096096af8588a50c927c5a8be19c50cbd8afa8a2ba52852a664846f0a312a27c6915d0a54ec2594f2429b8528528a355449830a3a3241949f27221455422d3711b0ee4995f06728cb117b13912118442a865bc4e53b2ac8731517)
(br 106
(k 8 21 0x226525232364b43595312e21c1ecc914a11225c5f0e60fcb70ea2a6418990ce22c4d85b94e26e48c931531262ec6297725a438908c912114d2ec48d2d13d170ae92244cac956a783085a8b9052aaa368aa8988fa4a4a7ada2ba2e45d1335fc45c4a9214b49104aa3629a8b88ba422624cd2525a64899ac6126418de176043891554951532e444cb52dc0fa265212aa1123c83690e44c1e4772ac7f1131252ce4c4b704096d2541644b59124448d49262315550b72661232dd2d2ecaf)
(br 139
(br 98
(k 9 19 0x4980920dc7b5146391b0a524c6c92e19c9083a8933245889586d2361390ce20d4531c31d1513d1628e90e0c90ea9e8c7226064a8a4e44d92e4ac4a55553c5cc1535453d2ba12e9992b57d1d0c74544f44ac648da2ec9c89913d26263ade3784e53d0a54740a54f51d0c11d4419311313241643a846c6d324a316b44c9713d13d1434743388331c498325572ac4f51553c4e40ea19252a7a4b9155bc5f07d0ca04b2a4518bb1422e857c650a14e4c684cc972b20ba14ab5a6e3657f05094a2d64e495a6ec38a497626e14a499929e84392331a1456505084b9529e89927246d410871612943e9412b248d1502948713226c55a7a06d4f44289e8a544c7d1521774cc64852a5621cb68af9761768989eaca27a8a8ba0a51b43e84ba8251afa08515210a4e4b11329e96d28a10e324588614c41b44386928427a3ea421451f44d00da5094a21c3e8a30a12a44a85d8c91060a6548c22653d06d5b409b2a4a189890a9e91b2c45d554282324aa9521d5451265f47d02e8c9514428be0fa8a89097605fca922610a9ea8a2e9361551f41f5712720f49883e93707a9e8612c402ea8a519132a428c6105d2864a45053b4f46c94a2fe262898b10c26544d0ce8a519d14264a8a2ac5897508721428c9ea2a36aba10e254aa92108528c26eb59322842149c83e82bab28d89b2ba588508712b23645885886128ca54749f)
(k 8 19 0x37813d4f0aca9ea28bf0da5a53d0c217e9493328417e09e25d3d284711551bcc10be025d452d24cd3d3040c117d5f29e285611f44f44f55514258807a694974f4c19371a5177286c992d1435745d97e064d6157c4cd4325c1bc855fc3269e92d2ba256b08b153c26e67d432562dca7a365c89e8bb1464f8a2850a866c8458790da48c53c6f0ce13cbf8a912e256474b704a91d256c98255592ce18e9eaf625c13d1cc4ba8a23a6383e946524bf13d2f646c25c50c491431b44dd1b2fc9985f98e276519721432e43c8be12b12e60952528256528a11569e8529722dc9bade1450b74f4950972e412a9e9551bc2f9920a14f49b9b22564f4d105d90e0d9284aa949294448a90fa3449f454262af9432262dc29a44ca192a23a378a11a22e463a9e09550c9ba2a09929a0fa60a2a4b45b931162364bf0648b929a4e4329494b48a88917cb5))
(k 8 18 0xbf2a62268d82847f344348919525b86493e36460823a2793d226a78d11132e41f818c9f2dc1674ed1b095a3a9193d13e5f8a7a5a5281a28d9130b948c548b12546c828cd131c2dd1d2bc48c11d305232fc2fc7f1232bc648ab14f0e644c264d922a29a29a929a24745f96e0952dc5fa5a5a88d89994f1452c51b2622369a9251164a55f2425ac9e91327c3d85891d0610611f4b491d27c15e27ca51324948e88e98d06d5a4b88772c43faba23a2c53948c2bc2bcb11262649e93b54cc5))))))
(br 137
(br 114
(br 140
(k 9 19 0x12b2949a937133051a4a4cc5497a1165789716aa3822ca523a4840ed2908f4c49b8a390ea981bcaf0b0a6a1365e8de4690e26a4785a8bea38438251ec4953d5bc304508b917a288a926429c5a99226a3f8bf27e16f2642de378a912e11e31e6396aa38b598f54c13619afe2a63f82d5614fc51c5c8a92ae54c8b0bd0a117a458988bd0e6ae97e31e26a4ad6f1614fc8d94e0a916aa38970b096a378b90fe2fd2524c1b4748a9ade052cb554d8f10e15c4caae0ee54c5755711d2524c54b1614fd5f0b0abe2fc9f92b49414b4c55326a2c29f9251354ad770ae955494549614cc54c26e28d5316a369252b218f565330b95749582a6c791e5fc2455f17e5e85e93326e9489992b14b5dd1d15314a0854cc9295e2fc8d5acab16113d4944c422c26e3f92e0fe314528f24fc648528b51bc13c9e8916345d0ac985174558915f55f055aae13527a4cc7f27e21c5d5fc2d49e8a91565784f43a8ba134bf0484a99252ad3f0608910deacabe51c484b506f4a41222c97e5e8aa8bf8d6b682654705f2625455f0af4cc4dc7f0c54fc4fcbf474c305e93d51cae9312a20a3494a88c98de5a44c55706f2ae94898a7aaf8628a297a4c52b1212564f58f1295fc1dc5746f4cc4f44f551090ade54c5593131ea28988a2a8e48424a55951142324b98559874c53d2520ab4a4a3afeab82dab79af12211ac0a8a11aa88585455fc28aa385b1451bcbf8ab2f411aa29514c52b04f4a90bfaee4295631ee18b9b5e2e62d96128a51c21454b0e0e637a66478a28aa85097a2d655d454ac14ab6a62147554b08aba62ae84ac50a8a8e81c44789112a285574f425cb0a4206a23d252fc15328a9096d2a2564af97a2daae817242aae9e85745e95f2ad330910c54849991a09305d5745755f06d2ad5706d5b45748d4c457d1d4fd17)
(br 100
(k 8 24 0xb55b455d174c4748988e9046a9a13b4f4c98bd2d62eca68892928e88b95f1864cc448852e430d370870de2be988932d6518b4a96388b5156a882348b08d29c558c34544c4748a148429c52a7218208953c22c63266292388b51862be46d31474aa8af9d20c115629ca11612945a8c3115242748bc83898698ada0e216b2944cca1304559314f42ec5184b96a2149e8c153451c2853b04394e988e9235350a712a30c559350998ab0f654cb595f2769e96509127a214c31336344c53512a3e88d09e93530d4d17a2da32861a2a2da2ac1ccbd0914f48a942548484204b52244f2ac90a9a4a98629a3d85ca2e1743891b13f4e44792e2424585f0d2234474484970972d4468b91163e8bd17612e548a31421cc2e40b6a995f266558af850a728b81bc9730c1bcbb21cc5)
(br 155
(k 9 20 0x29429a29c25d2b17218c3b8c71364c8a315e53d3b4acb78a32fe57c144af13647c14a26c62a8e5087f0a515e468b08b0a5626a55ca111b07a5284c8f21325748d4ec304a72664385284b83d94a9d83d91a5a823a1bca98a9272b695f28421c62a8e4fcbd09090e6a82957b2fc14a5787f090aa24c463cb694928eaa854a3e5f97d0bf09729456a6a17e21c2a4568fe3c84b860a6a2a429425ca915a9889fa7a4cc55c99a52af84a89a94a2e46f04b91f2a412a5f82702754c72c8ea7e152458fe0a92625245297e3182924a8fe5796a03a8b51bc9492e18c1c45c8bd1dc5353f10e26a0754fc970ee3f854a724d81c4af0d61949f8850992e42d49508126c5e85a9521364389095a1e4c530c172bc89b2ce276988dda7e0ad5ac3e9314cc4c5491574f4a283b93f2a65151d14d22a26253499abe2d25544690e12154c74afaa884fd5316326626694abe4ec57c630a35ac6f05285296a5e461a62534a494522a5f49e96b1594842951d0b593623aaf8de14d4c48a952b6840861a72524a283913b4842c690ad62429e93322a12e2bc1ea3a06f12163c9d8fe5acb78966283e92129a0af63c58d4f0af27e52c6c8a512e4caa616154ca6816d4f21ca712957c4845855d15353c1bce96541022a47d0748fa29d531322c64d89895e5a804c9fb2617ea598634e54cc195f29e6dcb0a7606f2bc5f84ba8a20429eb196f0de28c5fa4257d6b4d4ab)
(br 95
(k 8 22 0x3e9522e45685492e2ac1dc2714729408b2a455986c799b129156a883f0ae08b51c6308f23e51c50ad6055aee15ca3952295530711bc12e548a51429d82b5351564985497a14a24a5591a0911fc5083e9520fa4c49f89aa3a22c9291f0fe3d94702ae9494a54a2e1290b94c4224ad1fc528488389691f42b4b52a42761f4b514a8e8224a9145294a48ad4d41fc5689496b2a45453514a8f986028c7d494ab22e4688e82a4c31fc1eca1125234bd57c29c57935028535304af8fa26a1b2af8b912a92815c7d15657c5384d455af216caf8c60ab4d46f2944c49a86308d2ac7b13124a4851715f0911424548d2f414a27a2955f26a3d81f55f02b45c338612ac5789d85e4a545c2ad4f15ca9054902184054910448ad12a1f41f5311772d648952262b68fe2ba13f2d4970948b0a6247d5716146ca908b03faae4888e2362a89493118c4fd3528aaf82daa21474d52130d55)
(k 9 21 0xa68ad0ab23416c7d0e91611f4204c34d424c9114a09b08155cad2ea24cb682da362ae4cd4d0af234b18b682e9751224694a9889d9aa17634251ca9a625e462a8a2f429a0c22dea68a90936b58f15f252584b6afa0fa9a9560c21124897a2766a81fc4ba9a574254488b62526098617a12ab08d51612ac2459108d12a1863e8bd28e12a49982bc80de958afa7e558932c24c46aac6928a2830c9b1562d65356d2a230858cab4d41843d06d12a1f426d7d13f2b45ad1714d1743d8a690251c4d49314526a51c8d25c156c19510de4a430d6b0c351d930bd2ed2112917b06f125304b0ada29aa89262769884989894a9a8c52be0de18a0fa4fc9b131060a9a92ade5fca786295347c1f4a925c25c930a898a57986077262af83b96a19c498271350205352d460418a40aa2b4898a8a3649706724426d8f08518c6f11a0c10de4b8c30672343f09b18a4388eafe25604f57ca897711a4ac8753c18a294378fa2626046097707d5ad3504f2ce3149b29a2444391e13b27226c8126224426d6d0812620a8a693b08126262aa21360de4089710e1dc27037936318948720fa4f4a9092ad26dca796b1324689888d1d25289c83ea625249e898a4a3a44942344798a0fa9e949305352bcab52c10eb689d96f1821f4428790ce5589b1aa51c2d49310ea5a6a17a3f8710479565489989923429e2645ea964ecc50a78992668e93f16a2661fc458a728e98abe45ca1)))))
(br 108
(k 9 21 0x4b8648b495a51c4b8e615a9f96e12e11723e6495d2565b8991560fa2aa0fa4fc244592665ba5e53c12c9b12e2a43992e2ac5485110ab48a08bf244b71350ab0912fcb715325c871468f827ea08c92625ba2e56a4a0992242fcad12a29c8d09287d15a284b70ad45ca509096e29c8b88fa829e8568568568fe10e46a5e13f06d494bf26651c13c5f8948991cc6496a5b8aa861c2453f554bf29c4942dcb545c05e58cb729457412217e324432a24fcb747ca7a968e821c14e558994d4bf1252c20339568f8c911f282244bf11f5542442307d4fc2423186a0fa1d84dc7d13c14448499063244949525685a94a04b1f42ac1bc9903f93f5044fcbf18cad08e89b95a3196a2342fc8f9525096e36d150b70a791521cbf29625ea08db28e45c4d52531c14204524239856a6e5a823a2796a2344b93626e57c999713245286493727e23c2d51f0ce2643f9565b84b82953d4dd173140af942a094b2664fc909252dc0b526c548a51229299222cd5)
(br 138
(br 99
(br 151
(k 9 16 0x1320912648d1b608b2b418c9a83a93548ca09422a42851911d0bb23a509512e4284918de1414e4d129474813230987504504474c148c2ec9a93908b0b5916b7822d6d15a2a51b26a9b8c3a82152998282a69372664fa325084c94f2824dc56856982a898a0de08b1b42a8a91824cc53a3216c3189f15721c53aa22a42b4d29330d646d412e60c624a498a70b68c8b70b90bb4642e68c95546c184c516e09148c8db4a3791a2a213e8c85dca146c8ea6e1711c460b125e89182347d4f4548a124a2fe47cbc82aa6a2845fcbc97a0ad0a246aaa13e549252e406a0de06a4f8735c428446c910aaaa97a8c96d0912aa494918990fe36c54919304bf0d118a1165685b8bd0bd1bcc498a2f43156d1375458755461d33031493554378b717a8d8d38ae8178e91b6238ad61ca6a7e13524c5446f17a5f89b8d117a36c5b0c59264dc998c508d1365845493236c5e8bf26ab984d49915a0c52b4b70b724c6d8bd5042643684ca9a2dc6d8a50910b92ec8d0ac8de06f2846088d9261b5552f49ba32062a3aae87d11d69c1724c8a56542645d91d14a468db16e12613f24c990a5062a7e8e8c61221728e91a2ec5bb062325e82a25c93236cad48cb5)
(k 9 21 0x4ed1b26a4842dc5e93b14a1395fc339261615dc9346ca986f05b832929332422b5872d449454d410484b523aa99515544fb5e296284bb8b615a2aa1724c96a2949d85551d0ea0bc9313e4b81354e46289124ca096a27d7314113e2da2a5552fc6d8a089288d1424f84695a24caa98a1769d8bf16a2a25c8db55c63417e5caaab089289096a2fd3903a94a3148e8ad08d2f4264db0ce608569a20b51f45c9d29184f8928929261643393554c0911645c98918231433855cbd27d55048a4a2a45089731217a52ae224aba84fac291846c9197a19c2464949997a14d184c527cb6a7636c68a320b94749c91905f8aab1e17ebb92311d2e49315e5288e8de0c12368e9571224e48713b27c264b706b2a64ec2dd552d60bf554b5a46246608459422d4ad046c52aa2304aba765ac2c217e569490deaa8b52729184989f2845545ab122662764fa321522c21614744fa3661d770aa624b58c9a4654427d192dcbd059cb710e2644f95a464bc9a229a10a1325a8a31161f42dcbf93f25c21c4291a56819d4d10e46c458c114a8e88c97a15323a9c88ead627e5b86724c24c9186f0872bd3b11b14a4ec60c7d0af1bc08d1449496eb588b0d5ad60c22855748c0a555d714649f315370ad2aa3140c52dcaaa7e5a8bf26a14d15d5ed1d1222dcab8ad4dc16a5c85a98a15129537092af6624a897a2da2724997e27225c5c4bf27c46d354ec17f4ecb517a27c5b8294c10932f44e45a8ad3142e45045aa962f44b96e50ad617a15a0e2b58aa91d5845282f47f2fc9caa216ec4821c56aa2608569422a25a8568750fe2a45aada1729a8b8822c971c421c4c9411820b63e95a1422b428456aaa468a5a3a2ec285390a918292863c992d4c548d1f))
(br 96
(k 8 18 0x2ec8711d18c6189709984d53d1468c85b2ae918a30be5591d4bc14155c9ba5e2ec474572344cc9a92e5282ae5594a36c61853a3252c9ba7e03183b9563e94d13297897a3a12a2ac8d18636cb504d4a121c618b51b65695e07129c3e86307b2a48e81651917946c2a88ea6e3f9192541eca92641772a24c92a2a51f1190ba474464a52d41ec2eca513512f2949b90e1464991a0fa5682a53d2a24d48e84ec9523447c9295a6481522341f48f28c28d451225288714e558db2fc48c5089c8998b54745492b09e5349e88d2ac3198a2f432429c9b13f5440b51a4629264cc9a8c3a8aa081f5552fccf)
(k 9 24 0x1b45e88d4dc164464276a88b23baaa0b91dc7d11b26a5089a92353c0b2bbaae0b924c470a529c6d85791d1222ee5e8c917e1224742b4c515e0fe688ae86e17e219330af26636c731d23253f00612847f5dd371b68d96e11d5746191b11628c8f0bd1a21232e4256558a54dc6d86296e578244bd1fc3b8a51362bcb717232437a362a24dc529571373446d8b62461dc8b13728c1fc294af29c314648af1464785e849a364dc538b70930912dc539371fc172499461b6578ad2fc1dc2acb74cd2f0c305683198aa68578d1152558314af4a4748c92dc1fc4d8c90ee1bc5793b1b68d85088d22c4fc8d8af29c5188f19c0fc30d7714a18a4a4558992dc4782b4b7156578e91a229c9702f5510ad4d46488d0af19c4b88e85fc9730cc51bc1f98f0af18a9782a29f8bd2464e53727619c97aee2eeab88f09515a3a41b4489922a43a4630912f45dc4b8e617a59d331771513245692f46c3a4568991225796e8f83d89f08711b1532c62c6cda320de1224ca462a42f49195a5b83148d2e411a2c8a115a5f8e90508512f4b509f9252662a44a96e2d4459929785289f0662b497054497324a992f09709f314748c917a9189f95304697a91862a9a141244c91d25b84945044baae324c3a464384a8c91252945497e14b06748c2447f06d25c1fca92dc2dc7b25e4ecb547c17e2344d92a142528a08a12f4568af1d25397613f19229ab384b986514b1a820f257864a5e2fc3e8648c315e5b48faaa344cf)))
(br 141
(k 9 17 0x24c0aeaaa544a59225e89790a03f96e448a4a5e194184a118312f26a4c9722b46d96a8e8a3a8215227617a26c5484696ea396a25d2505b4908a914a25d470b72d433a4a4dc97a320854dc07a505210ae8bd52c9b8c24f8bd485454642845b0675444744292ea383c8b6a6e9c89daee13e26e2854724a1e4a913727226e2a4a6a822352f05ca5e51c4b8bb92f0930a126d4d17330e25d831325b8b12d4c506390e35418e6284fd2528a8c82a55f3548f857cbd13b2be544a292f534c923a4f88e8979252b4bf1352d40448be1ccb531410e4bcc546451c97a3a11d2f49a84752f4fc92992242464c182f8af51cd52dcbb0a10a11323068e8b1232638528a72fc4dd1f08c91a5f89912aa389b18a324afa4a2f44e44bc638b68fa264bf5751d28231c9ba3a25ca39190b112b5e41d4c7062a824dd5d4d4b505a8ea3251f17a0a3a7e9a85f8c531c2fd1919292829456a6a494a724c2843143145685aa3a5092514116aa391931c630b530c6d83e84aca092e2fc5396a0b22b416aaaa3aa38af8a298a2fca104994e2f44684a92e11a5a825d472c65cc4fd390b1604b48fa272439921920b62d4a705ab0ea38a397e9789f94709e18a2fc590b12b51f33cc1)
(k 9 20 0x14f26c568ab12e2345ecb509294d4fcab9371764f4bf08d0b50b519228c478bb29c5fa2e27e9aa3a0a92b42d53522e8f86d8c324a2acaf04c855a7e1328f84995a4b98a09117236c4fc8c85c8108fa1822e43e91a9a8db05d09b8fa1a53507a234b70db1375754514724aa69d21b65696a28e4d448cad0b545c2e5373121b6b684b96e3a51d0b72464953d13f08d13d2d651cabaa22aab6a466241824c8baa460915b426eb696a5142dd89474a128227651c2ed554644fc379452e65054d09ca7e176aa9470a90bb2d4608398f20fe488b946424d1f49415458c9294723a27a4955511d2d48d0b594709f48c7d0e6244a9092a8a8c97e5e8a093722d41116578a290a4f8731172b428a5449f25c08b27d3748c57427c514b74dc5d81f48d15e15e508851821e52355c58cab8ad1820bb55d235d410e5e85b81e93e2ec25cad0732f53d4e445d4d13122e28ea693704c86f27c172aba2e29a9f9375151904fa6e0795ac548c12849194d4d418222e509234dca58458214b928457923182b594d4742ec2ed3f13e296ab8974941cc474b911f28e28e4c95309495a54c4795e1325348c93627e09751d4526ec189f83d232534a2a2e5b839a7623a1329ca4613924c51c5b8e617c579625a98a638d5)))))
(br 142
(br 140
(br 114
(br 139
(k 7 14 0x2fc5cc5855b2f263c4bd1f2fe5d416ab09474ac96aa205b03737a9586b2ba4782441cc974acc58c32be5f8bbaa6a2825c428c3326a9a7a055a5a4d92525e24a9293d21464d6b2ba2ec398bf2e6c58b985190abb8bc98625d3f13d2ba5444bc638518c125e528911a525e27a2958f043b4a5855108728eae90a1475749b23c4f45dc15d2148f62c08a42936b58831869f8585931d24bd5f15d2d623c30cbbaa661c3993f47d33)
(k 9 19 0x54c2bd4b033aa65bad64f4748a12a62d63a54b0e94b494abe2d615eb0a8e0c30e6af95328e52c31ebb91edb85b8ab0a531d4715620ca88b519752caf09e1062f85aca395e37854c851fda504d8b7114b98acac6304a895f5aca38358832626190a9f82dca8ad621c578c32be2bea98438a116ea289698552c585475742acaf94737c2c299855ad624a5ac9e94516325cc0abe2be9682bd6315d0aead63fa66bf8748a11565f85acaf0af30d4b03793617eaf85fb06132bf95333e1020d6488c130c98a7e37d3712613d28e245a50a112635e609310932b23149890a9f8648ac893574215495442e2ae84897a2e45aa5a1532925396b0a494ead9692c62629f89f9322a26545455d25a5a925604294c595b0aeaa2438af15158cbb0732ee58c214870c52da579a330e2c6b58998da2664881422f4418bb262ae8b721c5289115e6386088f0af3152509304c8ab58c2f9221262c6b685f2945b4af05f4b4b552d2f1a51531562dc2ee2b257b6e23c97176a28bf12516aa5857a5a5442fccf98f24a25257a8e1772c615656ca49423145cad660ca39314fc6f82ec5ab0e18a1162ec8f5ac30462a4a97a5605fa7e336a88732ba26216ab5a962a69592637c9995f16b08d4cc2662893214b284285332f427a9992d20c24c22c8732452cb54bc14b69c6113d12666c509325e49f8bf0de12229466caf2d4b701bc5b8c92446093152cb086096126a4c55d08b54416e9f93763c2965248b57c4f42f44d8a50bf2dc28a7e4dcaf9a32a2b1817eb4a6e4c49e8578b54b42dd3f0b50b925c578fea98a98511922d53330d1f))
(k 7 24 0x4281ac9726e55842a8e1366183293e11a12e2764685890e91845858a3e6189b8ba8409221acaf93713e4b9564a84394b0c304a91623c870911692c64ec8725447a3e2148d18e4dc2449288524c4f96228c30c8314e17b2469b8a72acbd0a392212212a165232c4518730ca1232acb91025a85f93b29251c48c9b94713f47c99962156518a3ab2769be30497917))
(br 139
(br 150
(k 8 18 0xbb0b553c51864a6e2a226cc146c9982dcbdaa653ca8a3e26e9f89b856a366392108da562369b9395b44ac2dd912b228d1b17b3049fa6e2aa648958e216a908afa9a47c4544dd550b5484a8899a56b58544e508d92e4bc9fa9e2ec638a11331ca8f9710911429b89596216e90af25c812e4691516e5b4638bb1368d9391834bcb595327e365490538a515b2dc56c9b11a2d4e50428752ec498a50c70c757cb90b72fc266244a532417e5d94f2d47682d54d27616ea79ca8d85e8bf29eb58d94c4394e9)
(br 155
(k 8 18 0x17e0b72545386727e60c5f97146c484b591b30e4b85f94606759c9fa6609ea664b87724214346c9e8ab13d4545642aa62a7a1395ed211d24ba7e4bc3244b8c357c26627abd92e28c9795f2424381c51508a8e612eaf91a2369c9212fcc109712f60c9da3613e428970a2942a7842a7e1362dc6297a2b656a4214528421c25d1b0d21cc4d8bd21452a72142368568a5244484bf04da7e15b46d2f2722363591f09e0b90e64697e2c4b50a18528c627e18cc50c52c45ea360c54858730460c5aaf60e609f4849b4cc2fc22c11a6097e25c5193d05c97e5a830ada224a504d9825689f043856a422425c8a329227e5fa865e89089f93d2f4b709f04da7e2f621d333125b49d95b4f413c4393b29e9089f96a10e2f28d9214bcc5454c7)
(k 9 23 0x4b84a96e26616e545871bb1468d82dd1b14e9785b85ba5e9fa2a09529c294a319e60826cc12c430414a5891512e8d97511f4cc61c4f31c2c41724c89f96e13f25cc34544fc61a3604d97a508c50972e4c709b0b614f31cbd18698a4216e08d3946392e57454c9f82b44f922304304a531c2e46d09525c22cb523414a6385298231860946a18b74549c8729392b6c981320a39329f91aaa8e52e4768b10911ca16c9c87129443976153394c99452722a68aad218222a28616257d250ea4549d989143544c124215a14a5c96a0b522a6397a468e50989ca24cb746cbf09295a2443888d1ca6c82dcd90ce484bd9330970484972d53f45428ce52ac13f091254254a2933304304bd50cb682549b10e544b715a14262aaa0a8aaa2d2a791f0b918a9d97627653ca681455155460a7a1825448fa7e4e57b0a18b95542dd5115a314608aca925a860ae60a5234928929360c257c4ba8624a284988b914324a4a84a9da314bb04f8bd1da06126c4397d314bb2621122545c8c12d2a890a1122dc589511da10e629694e42dc6085d9460952ecaf84aad2286539625a8122958c09692849f93b554388c113b2d4a4a2a14324a60850cb157c98ae68d83053d13327a17629e1160ad25cc11769f89f8ab1863053350d151b328c5751b55498a420519724ccad89e8c6a88a116b027eb9aa663c7129e604b5aa247c29d33050a7a4c46313318a46848a36af8204b911e2852b04c49114eaf8bb12e2d457c99a3e17210e9ea565b9ca24a314a88524ad18aa1931364c9)))
(br 138
(br 155
(k 9 24 0xe50a131ca58ad18a2345e8c916a978578b95ac4d8a798a5344d42d2a78a35ad612760c52852f3945a8df2ac4989f0bd8c261811a979ca25c6f8c112627c1694bca1324558e227630c978ad2aa50c9116e16e2c62bcb513e4bc37ca58af2ac2ac5a93217a3148d0e51743953d0ed0af0e530c4f9770bf2dc2f25ca5ec88ad27a4881ca6192227e5b89f14b2a62fcb8a5e2087686f8ed2ac6287298627c2e46284896a978c91441bec88c90e55e4569694ec31472b0208752cb589f22d2f15608731cb712e4ec4eca32c616a5789788b39476845986508578bf0a52762f48713b1ec6484582856b17e58c9f8952643144d96a4985795630c6f9820c5292ae8978c93941465c9be3b44f8b71c51f0a7a7a55ad62c230d5310e5fc30d390a99429782ac64ad64bcb912627c5b853d6b4eca295d29650c569554841213145097f394395610cf9ca978b51be24c4f8c316e958578df10e2963584f94616e9e9772429985b8555210c54f427c2dc6291f2a650cbbac2294b3833ad610e9c8bb88729e978568b907d13b5acc50b74e4af61cc70a7939062a9e28610e5c4b4aa653d2f0a10ad18a90b0625e9c94914f23e9eb0e639162fc2922e816e17a63a9e17257ad6514b98a2aca555212ce186a1850cb38bd30622c5396a4f495061a865fa7e027d5511650d834843a85297a27ebb93b37d23095053ca519250c9aa762865f90e3142e22542f48718228d7717e5098305e89929e5f8c50bf2d45b8df24c2e4629831be3242e4bf1464f85eac20c72e408d2ce528a717d554c114f3b472ada27c0a12f4b52dc648b09794d42d46087d17a294578c096e324c54bc60cc306389f5745b8a72724cc30431c5aa861829a8648aa14a388b72fc2d45a56125431c2d4bf60c6f8aa85aa8a244c0871145302509711af062a8ab09824e52f48d1b)
(br 145
(k 9 23 0x5788f95916e16e5554b0ee9f8a724205cace3f94f23e29cb08972fc4842dc578578ee26d3f2c29789f91f0bb97e3147722c27c21c748de2fc2844b89115e2fc990628a89325b86295e2fcbb93f0ee59d2f03ba5e5a85694e5d82bc5aa5e26a0aa6285b96a18a284af47d3312f1432fd1b1671671329f95d04cd6147c4fd872ee30cb58b0a9e57857830e9995e15ea790e1734f48face17e9fa5e17e5382654325e8d9820608264c51745a8bd172b58bf2365553f03a85c853cb90ba13e4d93216b4f4bd0995542b44db1690a7e13cbb83b42292153c6089faee5f93b50c6d82e5670b95248714f17e2e45e8a112123462826415ac397a3b487179174264608608c2628b398f2f4b58c52425b4314528a2821d61484bd61c5e414ac3b1e5ca9e4b4a10cd90e52d770b91ab3143702e93214f61c3725a2f4b50990568c1604a897a2e4a58c526c2d42ec9b2429f869d4f2ee5fa861ab20c61cc10ad2865b4a105e90650c2864391a18299b1e0ba2653f17e9ea5e3a418a2e85b897943172a589714325e4ccc505298a07d2954b304544a19972cecf84cc4ccc1584a8975286c9811aa18a19825d4122d38b69429796752d5d050a5e04598a2f54b50c9d8ac850959584a493b1514f41321325098a244142ae97297a9e09b11652899304564c4a66c38489da438438456941425c8c506090e2b24f4c553c5a8ed16c30421cbd16a5f8122284872665e8ed16a2fd790c11792fd3f47cc70a19722fc27e12aac9722fc63a3e25623ebb97a2c218eaa8908970bf2425a48f92b10625ca28a52764cc3b4af21cb953cdf)
(k 9 19 0x12f2f44bd6347c4ad1b16e1221bcd91513b43b4df06f0bf29e978b72ba30c999550910a88a88b4ac65d93353c6f1633645182fd692a6458a798230d1f0aa94f18a97a366486c8a988fa7646c46d2f0db29c2b4d916e5f9214fc3248d8df266b982542fc4984996b266156ac92e18a619534fc359612a2184b389fa665b89d98e8f89da36252509512dc958314a146c1f45f9221da2884895112a17ab18b19428f88f9820bf12a958c51dc584a894e9789791b0ab47ca324236d552d40bf53d2b16a27e8d96b2764cc0b5314b71d20d92dc3baee2365749999221c2526c89f50d2f09719221c4cc4fa762aa27d2f18629e4bc6197e0448ab25c6f11a2645292f0932fcb51530e51b25856b0c51222ac4bc6117a17a3596a2662acb087d1c4394bf2dd1f01165e8994bc5a850ca15aca493f27a2a22d44da763145ba3e46c9998ea58172a78a1116b593918e4cc8d82e543143554a7a5e18e05b94252d2f2f66246095117950d55058c15ab1aba4385a956979395b4a480af2dc6f2542da5b94f52c4f8324b72b42dcb90951b25584b94615a2e463a5eb58b58e518261810e296469435b42b5354bc7696b09f1da55860986c1a3e3a52d)))
(br 141
(k 7 17 0xa3a7e5f8c32762d421c4d418cb71325754b0b7364bf1da2649986d96a575550bf57d2f09a97e6386092e09f962272569923144284391a5dc2fd2f04397e4b89994215e29c4b8bf1865a99e0d917e6d8b68b92b65252f26230c9d95f4b42fc304c748c6f937)
(br 145
(k 9 27 0x24a07122c4696221431c08d1d43688f835254871760aa8ce439372ca1c43687513e2a8852c4ad0872ac418b50254ad1472d46713e2ac2344704592a27e5f93b4dc2eeaa89f1122549890e4883385a9223489894a15a08d2f2c39754949f09751c8f86f09f20c8704398752c9f9372ac27caf16a29623e4b986092956a58821562f2489b51120cac88bc8a220430e4b9472be5d4a78ba8b513b2ac3ba8611f5d4bc87d5dc51559544950a585b49550c929372624f8850952d45d09d92b17a2f29a8ca13e25c9510a12a578c316a0af4dc98956908b697905d4615444586d3225c495131224b294a02494a4b8c71761fc2946d065244144b515e27e5597e14a2542944889505e85eb0e2a2ce91628647d2d21c21d5f276a3848829547122458f624a9f93709290e214af09b9552bca899723e4fcab051c12aa3a86458ab234988af27e12223445a6e26e4faee1452440ce1bc619164fc4892a4dc5584884388b2549895e4d45297e11a11a378871dc28a5c45691a4c4c72c4b902fd512625c891028a46a8e1169f94f26ec182446310eaf85b1a71bc2fc2343d122215712761934dc9f9872acb114717e4c4254b126660cb50b11564fc4c4b5484ed37c748c918a26a37cc1)
(k 9 27 0x11f1a12ce3148728610a9f9772561dc0408ce8f9832565dcdf1323149718257c9094f25e2dc26c5b82dd772be59c4b85f4cc286439be12e2dc4c8c547ca79b22ee4f8af19e09352c04aa8e2aa4fc729252521d49892e2c4c30ce0952e42047692e5582f54b15a499be31c5ba3e4bcaf89782eaaa9334bc8f9211621fc9b1b60b147c4784fc6d95f2c64a40774a54352c3947d1325b85ba3e9794a25c36ca736452c0db296136279971f53f2c66c8bb1222f4b714622c6083e9ca2bc5395f2729793b12537c67ae65a82dc9289a95111a5d45d426445a6a29d2f2e60bca6a29c872565956916a14e2d53f01653f2dc5088d2442440de29d2f0a74d4990650b20c4264a12dc1bc5b93eaa95a6c829610e092aaa439625a4638a32f42f4a50f62d51f51c9f8b395602454b22c3f93f1568f89714a0a547cb50911725e84b8e261861abe6f82a250c5b8954bca393f5552103e96e30ce52765f82ac5b85596a2b44b8a511f1ca22c8701f44590e14a4b8b712f3151f27c2dca700fe43a5e1829293f2ca23e495352b42b46912f1cc4897e6c84acb7484679920545792423952b0b915f18624ce54c44c55517a2b4588204931512e412e12e2049517e5c98604396d30a4a87d26a10e529310ea2f214c8d51c498b52c417d21c185711622d698972146c384b98614a5e9568f8b882d5312aa95a76364df25e3a52d0172988908da2b24d44689514ce503eac2484a4955262408711222b45e9562c403392204890a494b10b152c5284892a0ce5f972368b50a62767695651d1f04897a17a5a92627d37))))))
(br 97
(br 114
(br 139
(k 9 21 0x2a40e6418ee1923385b14e2422865a92527a4b450d1925c2864b852a9a4b4b514e21c3287953c2e62d879464239870a914a304628ad16a32e3b90629e1068c85f49716e5aabe16e09e92e5ba9e2d44b4a509709753ca90a7a626291932453c2453313f4ec53cb52422e68c82d55b4948db1e0974b4515195fc4c44c4c90c912ea791b0a792e928475bc4f14525a09751443871464648548b719228654c9709721c514a70b528a528ad4c42aa16e16ea69922b53122a4e45752914d14d2dd2527a08d96e9893b2b62b47493d4b41924b8a929c2a6648a713643a9e29e4e425c8ca5a5bd7f0731362141065a8931dc2d45b8a91e4294c90c929c18a26d5527627a16ab6a624a4968a193b4943a54114327a8c92e9f8be2a250c29e20cb71432d4529920932dd2d15f464325330c921c3253b47c62ccb94f0a792e6283b94f6fc4c41dd196bc4fc314c90bd4658f0a75fc3143bade2e6232ad84baa6af825cc521cab02dc730ee50c5294e1c40fa50ca524a2324a8891720fa0b23a4a52621944984199304d1cc499722864a8430a51610865ca365b92e2f4454ad1560c224a3a49891925cb514322c2d4630a1ab215a9888915725a56c4fcc694d282604aaa624a48f92209cad22524c49122c0f84192ea98a792d08a0fa11656a625a85a56113124a5aa3623647d3b0219222b21748b12a2dc372a4bf)
(k 9 25 0xbe37c2786f10647c9b8bf1928d821d631122e42965b84fcb758c20ca91534b409a5492d13c4592e0952a53b0c507f18a37860a6a14929c54cb91212bc548a51214d4970af1162a51f0628fa524b784d4a1a7e1f85714b2929d88731e5fc3141f84d83798a0ba5488b25d4f09720c8f8f22a29685449528625aa48b90b9314c94dc23e50c648fe29458c2442494a23e649524d425a505532dc2c6c19a707f2c6a9852d8f4dc58d771554ed3f2fcac89d8771162765058f0c93046d97746d1526610a2bc564a90428a95645d34a5fc2d62689928610ad2ac62622a43d29613f4f43a49b112264548b18be29c4387f17455c5507a286554b90ac8babb99505ba8698abe0a54f4af5742bc55d8b2b650cbfa5a0ba52c2e69eabea2831e4295614abf97728e52c2d44fcae90a0fe17ca914352d5f091514bd16b0a9286a085aa8e172ac94517a6f85442eb26314d29152960f456450cac8bf0b52942fd451451bc54d3f15f28a578baae8286a9a625fcb59251d22a24c45a93f14a17e358b9564564af4b41ac1fc5f9d2b68748ae8bf8578760d65faa62e821c5d09cdb85acc186f1753f018ab09255745d1d250c4d13d28e3b96d58c1d25f8a18de2fe1225faf20d614ea1a7e0d64fd6d0735142acc52f53705aac62c69e8295310b194a14a7486512a314608b19729e8b196b07f12e52c488a5a662e9692a43a52d06087a1d22622453d1822684cb3e5a490ada17e5e84b5311325b45e96aa98a98524bb84bb7e2625b9830bd54d3f1530ec4fc5e89e57cdb84fd3d55ca8ac627a3188b25a948b08e92ea4fc5854b2daa0a3e28e0bf22d5f18a18213528232e9993757c5d13717adfaba0fecf820c515352b20fe9b8babf96d04717f286a2a5a25a4cc488a72b655c4b5372ee5b53103155d3164949a98d2faaf94717e14abc96d63c05d22d5d2ee4a4be96d17a8f8df46d19))
(k 9 25 0x2969b96312108b2fc9489702fd215145dd5929625c4d8c548c55d630968fe19c2d93719258c3996e9f89b9632bc9d89ba6609523219c238959632e4a789192e4d41065e9522dcbf2b223c578db46c2fc0de628bf53496829a3a4972fc4d49681749194115cc51da57aae15e1331444b9235c4163296908952829f92d0912bd4d13211954ce917e0e92bc25a7492a3b414d4fc9532414474952152398244e915212d254c925d5903c84a9922a55946cb70a997e2bc324b70b95dd3701bc972bc8d8ae89b2ee9f88f4ed1f0a68a18a9a9aa792327612a314ae8958faac8aca664b80c42188b3143391e12e8d86b07318a3c84b425c8f564e905c92e2dc5e97e8b85f99e29a26647c47a2e48c22c54c1425484aa32bb9210551bc9713521c3f815d192d46241231923a8b925c1924ba7a4b4950971e42f8e9294134b54fc0752a411f2a4951d25288516a4baae27e3381f49692e3b88709723d1705a95e568558a526a4ec13d514972864ec43a2e9ba2a12d2d4b38ad09716a2b517009b50c9595116a4ba2e28255caf15aac937306306a5a2a8d88c97a26e32426648d1524a3245593f52c11651d2b4b40875651547ced08ba2a2ac4551925a514cf3041160732453f13f11691851c914ac4ec255631941424ec9892b25c3b8872142584889727c2524ec9f8ab2146702ad5723e2844f90e1420bf2c4910572a45a82393ea382e48319c20d3f05a92b28aab95527e2ae4f8ee28e08713eaf84128e918675dc2c4ac86729647ca392b4ccbd1470ea20c17298a5657c9f895a7628e9984854748c2621d45a93f1311dd232aebb9da8c854c871333b45284395a15a27c5093f1213b4528b50af1dc2f4ab8772da2669d8f24f52312e2aa34e2f49d8aa95a2b24f8a7a7a32e908c897527a4ed2b48c142458918ae27621c9747cb901064a8ee5e84890e17a5089727aa0a2a59cdf))
(br 92
(br 157
(br 111
(k 6 12 0x21cbb095a46aa8a34542ad2d16227a90896abe12147c95a6e52c2443b97621c6389b146588b50a12f431e25c9b959244ab84886748cab07703491a4b88728e0ba6393727d19)
(br 114
(k 8 16 0x9b15210e36d1b27a2fc9582564997e9694b26e1bc4c8a898a0bd4944897b25aa0892936558aa92b27a46c969428a84dcab24a17ea195f4a40de9b89b26646c5f8a1a5a90809750c504c51bd150fa4ccc901bc932fc454c924a4cc4c809924d410bd1bc36a2a1152f51b1551f4989332851f0498db494629431924dc9592924247cb5097931236152b094d504262a09561322ad2114d2425a838825d312426299212e1423247116a2ac50c5a936b485f8970aaa9a50cb54942fc5486f08da9e4d92f27e09b2ad254b517)
(k 9 24 0x26e92a363b46293313524a26a2f427c5a89097a2a52514a2327695d15a8d98e17e27a315210a928a48446cc125e0a293e9098a4c428d1911b544119485254fc5ac31a7a63890a668b84949198e4cc4a86d8c723e3145596a3547695e1174944391f13e4bc18e8ca424f41452329093d0da2a4c719230424a4f48ca424f8af31445ced1aa5d88d84651b25c6d8ed05555108d2f4544a512111b2f4a91364651716a3447698e15110e8b8ed0c627c2945a8ed31c294c125610e6a97609516a8d85598257a5a12e2444b40da648911254b49f24612327d2145c22812225d232324f93218a3f86489f25a4388ba5e15a28492846ca51420a24c89184c94a3885084ca2e4a8da4841bc265170ee4644f9225f837848c4aa3e55c9f93257811f2acaf4dc5d91b09197e4b8264bf1929f82bc4949715a8f8bb26648cab91b1923386d846c991b65f92b1dc2ae2ec4853f2360c9314a30ad0da4c8bf25c2fca545cb503897625c4f95215618d11f13728ca527a2342b4952561465d82c9324851725c3b8558fe0ee97828c1dc54a3614646c5692e12e48c20d1b176ab94a2464ac8f9170552349907712a18c5696a0ad28cab2fc6d98204f92e45c8f8832b44d4a08ad25ca513d184998d1025d172b46f12217e4182365f95a4cafe26e42817e3782a93e17e4c95a46899a320de5084c9172d426e25c2954111a4f8b53149189183d91b246528504a508713291a2e11a284450311172469f86709946c3692d29a5a8378a527cbb04f8bf23620c4287d11a2445aafe4981432325093e27a96afe0bc93e25a9eafe464bf2465e85a81325f8b50bf0bf1d4a51469ba36236ac8a692f4fcc796b0245254fca09192865acac96713f55c4394f27a919331590c507f2fc4288d24c2fc508c12948c84996a26691a3e1872364fc6f05f97a4996b03e97a968b50bf13f46d2304f9425285445494a60a2e3455531d15)))
(br 152
(k 9 22 0x57451448c20d1948436a2e2329998a4b42329091a2442b228a27a5455514731492a428b84f5192964b53f1552aa8b9232c659ca58e917e5054524a9b8495214bc4b51f145121465332f446c214918439210a92fc5749096296856d1b544a3a2e246484bd0a910a9e9352b4244ed09912312145d1b17e2b4768087495170b12b48fa3696845c87354bb0378970991da63a3636c5196a08b16a4cc9e92d1da8c8d52bc1474649b92526a8f852c6b0a12c45f82aa421162285ea3e5d49293516a918a537c296a991b2aa16ea08b517e4949b85ba8e2ac979212564a41b49e94b12d1414f4a1aa610ea3899830a7a2a6968532dc1165453d4bd190909566d80de969412322324392f0910da28cbf2aca385854104188525e9e838ac2175190fa282c6825e504614f4a116a0308b5175190fa18e284851d2ae8ad15708f90e8c8ad1369694a0a15bc2449691b2862ac1251b52d302575410b3a36534a1a8a4b824d2d2a41c4c715b21410c47d331362663985fa864bd192dc4cc28c062a194a2d455abe504aa8d88ae90a122c48abb3a0e2b68aea5a8c8518870972ac458a13142044889326604d25c6d07d1cc1cca12dcc945ce5)
(br 162
(br 111
(k 6 15 0x95a7a8a84597e17e5e9292e227a5d975162919472be52c9680fc0c64f8ab5dc1c4554ab0a58d64f85587e2aa319292342ac22ca88b12562ec9f50c2845590a1062aa4889f25652cbd48d19)
(br 114
(k 7 13 0x25e92a5a4dc25d1b18a50c9992b2525740b74ac4f56f29a96855855ade928afa862421360fa5b8bd495811255751705453d294a188ba4246c928992ec2dd4b1330a59425546d11727a16e95ade29623690a5a0bac083583994246cbb090a2ea188b94326e55450aba16e16e9e84d1926281c4a513626426452d2b25a4dc9995d28452cab2f519)
(k 9 23 0x60a7e16a8b97e27c7692f46c2328da6a2dc9e82c9aa12545c8c813e325231564dd170fe52c51919484464af12f4cc5488d8af2d45b98a2f40854645a98a1373154929e50c1474dc9f88c812e3088d4dc9f0cf94f11a1bcb5a6e1469f9068b8bb0b68a929a4fa866288da5e9082a254891871061284c513224460a2e0c529e50c8ca2e4282aa8b8bb28e53d2326e55cb591a52c244919472fd3d13525259c978db4cc528a18c51172d4b19730c55041f4bf2961b60bb13ea3937294a78b6a2e0a527e8c91757445d4d015235aaa48c3ea8e5e8aa821454a322d4a789751cc546c2f45a9374cd251da6383245196a13f2d52125e2aa9e8870918de06d1224852327c294b513f5049797629e4bca9043845c3ea362465d9824c89108b93e6489715622e518a91172364946d0e6142978388aa11a609761842d88b8368992ec970974dc1b4a32941763f836a361768b8a51520bb1dc2b87b0ce25c2364c8bb0e68b8932346d96a5f8608284c14bc26e91855a5625e8d96a13748cc512327c6d95e1162825d85296a1764b89b08b12e26c4890e28c1249329a2aa1822fd2b2ac21caf0bf27ced17a2dc4dc5e89082428c9372865f97a4a45d8e948c4dc498db2d416aaa85f852aaa1762948709f3a52317a2da2d45092329a2ed1b4bc12f1432fc949212d656c99afe4f92527a27a91828290a6e4bcac8b592f2ae9e8295432da46cc48a906a304bf141242344608c549460c9e8c110a20c468912422fc97554294494555430fa534bf2d51705faaa7698e8a82f49185ea4a4bcb194b2866393712a4ac26e5a85298e1fc25c9f16e254494a78a7a6e48cbd1174bd1b15e08736c4bd173b416a8b8ed25e48cbb1673552d)))
(br 172
(br 111
(k 7 20 0x4fc25d192be51c4548713e1614849f50ca89711154f45a94b2be51c2f43588710a25c578b54642b51f09289508710aa1a3227cb104f95710621d1922a5584557f2aa9a85aa5a295230bba322329194713e4b53306724639537)
(br 114
(k 8 16 0x28e9684b4b74847484d92d12e928ad84da824bd172a24b51746c99a4a58ca894b27e548c509716a4cc3f95f23652c484bf50c45c2dd2d24295896a9205b90e554494bf29a8b8c90fe314a192b4f4485371570734b445c2ad330649912144cc5d4b48d8b524ac5899a861562844cd4305d4bc92850a5aae8968b524a5043285aada5f44b4a55541562fc9106b484a08c492527a505551425e85e86f12e12e9e8b51920b45084d3151911b286284649192a652c579491554f49f8a092d17a5443248cb16314a18a092d284544830a8a824b47d12d2b52f04d0a14b44b48b89f9431f4a48a1916aa896a4a3142d255c7d2863145088b19253496a960bd495194ad15)
(k 9 24 0x2aa11a5fa2e464628850528c12962f52d1da63852821d1724a464c125c0bd4645f8752ca09731d1712a3552d2444b44b4ed1840b72346292312d46c2151931c0bf25a2aa8c98e8b895256928d548418e17aaa92b12a295170ab091a2e22e5fa362425b860a5e18e8f9334946a95218a3047695e12d31c4b44642326aa5aa397712d0873555f0de1824851725e05f91a25d1725e4d4ad46c45ced2ec1b66392b11b4bc8f8c525a2bc7682951b18e3b51713518e3b53f0c112118e8ba665a93d11f07f05694a4aca31570a51dd1b2fc2fc2b45fa5e22e559da23e03ea3e4949f97e46c9994a12631426691895a5a31428699aaa5285f9da8b8af25c48c5588d1222b46495650c9f83f0254af47c6f14a1ec4992325c25c6d97e46c15e918ed1dc06b2acb5a3e48c5f89319c25a325572821923785bc4b44ad5547c9714a9992f0ed2fc2ac648aba822f6968774fd172d44f88f92313e25c234628b50954b45683884197e17e1bc2d0ee2d42d44b8a12342a49f09992d30487295170a325e11aca94d13e7687695e5d8b708ca4617e6d82f52354c1d45e84699516e2f487087464a684ccbd29a8d85d8910872b4ed0751b60a924d4d2d52f12d05696ea980a522c8729a11a5e9251da96899a322d42d45549f2fd2f14f0a12325bb0614b60c5ea4610e5da3e14216d2b415321d3d5fd2d096976be852ae6043afe96ad21362844f85f8a48a150cbd16eaa8304a517a918c514d2d51731d15)))
(br 111
(k 6 15 0x872fd55152318bd13d21c2f49527c21c4fa560bf21ced1551064cd1f09529413e4397657cb89472962c523)
(br 114
(k 8 15 0x1252821b625c978ab4b4958bf28255cae91b4946495105aa4a325432562863242ed5512155cae95125e9e85e8b58a0a565b895aa246c9289b4b446ca195157d171254dc282ab91f2ba54445d2126616a8d88dabe13d45d2d2964dd291771514bc2d2508b59295e4a6a5a0c7106979510a18d656d1711f46d4111f11f2a60da8ba5a52c4b51b25c2dc2aa5baa652c949410a90e250d170a946c29252d2b2acbf16d0cb98a156978992f65446f14a9b85b89729a0915a496a2e0e2a084b8911762fc978a08fea185e86d22c314748972ca22c38aa210e25ca532515)
(k 9 27 0x12d24221c6d92f26e2dc5fa361064949e98e02d44698e2dd2111b3044a8b494a2425ea4a0c90b531d21252629510978a53162fc15a92ab62d4c72ce64cc196b24647ca992b1571da31c9298214946c588c7316b782a4c72d654d7b0b598e9fa5a2ce6a86389b8b5a4662820c5098e4296512a4946aa7a8b88d8c72bc31c90a66043a466289504391b24a6489ea5a2ae91827c6498a2b52145c3f891a5e15a14a087264711163688b92e0f65089293e1fc45c2645284c8a2324265352423692a037932438a112e27c912fc26408d2b46288321c4b86748c9695e09f2fc33a96a2e7682b8559233b41f5210ce0de48d1f0f61323b48d1260d652876893062a4237a2e046a2e0ae9188da6e0fe4b9322562ec5694d4d424c979da5f82089693f254c90af3a4b509713e4dc13e5d8972fca90911320ce46855809e5288d21c9ea2e27a4a94b26e4b82948711a2a493050c5da2e4dc978a48a90dc319350b6528b508d08722e2ec9514a4d4991565f8438578c624621cab22e34421c4f3b4c116e16a14b0a5a829693712f46c4f4908bf45cad0ed1265ab1a2840de8b94b26622e27d2d0a546c264ed2ec484978e926e52c99817ea892925a3152f2868dafe13e4f409121c8bb360e2528b51425d808b2ec87152cd8b50bb1c42365bd9b14abc8ed17a5f8a5a424dd2316d25e50ca589ba361822444bca991728476a5a2a646c4851725c2b40fe4693315e24c4f87516e4887d10609b3b4c10418ad244bd14a3143042f4912142645e8850ea5b4768a518431450cbd285230528d65a8a884fc949411fc3aac22dea182ed4335660c50d1f4bc4bc9f2ea50c97856ada2844b8c11da918a515725e4389312327c48d2929a4686092f5ccbd825eb0a465a45446dccb96d48d790aba5ebe8a19255dc18c43aca4849b92952c61cb692526e5bc8f97b54c26e91a360630a51d54345c08348ca997b2f4a92fc1325a93d3a55531d15)))))))
(br 152
(br 87
(k 7 18 0xae93325e13e2644695548caf91f25e5d8b116a1622b4d10d1176928cf46c2a216e9094525a4e4c7142354629da1253449581d4949622fd2310e2ac548cf14a6f8e903084b2942946115728427ab192d2ad3314722c6f8a70ab23e224b51574dd192760ae94e22c26a52942315191562b43e8aaa561123145086d0fa4ac9494515a534b529e9785b51917e25e5692d4842b5251b6728d9)
(br 82
(k 9 22 0x5491f1552dcd928212f2866ca7e0ad54d4b1761b2638bf4949e8bd1aa3b412f4dd252824ac948bf2be52d451254cc9692323214535425c6490e1e4324b51b64bc5f86a9461225686a9522c429c272638a10c72d51725e5e82343a962688284c73142ed3511f22e22e628c71426c8564588d124a1c49112d0e25d98d302514ed46c2844dc2ea5385596a4b55d0755042ac5dcaf96e11a25aceaa6504a3a6609a36a3228e9580c2b092f06248d2d44bc71116584890a73a5195b416e388308ae90e0715b52f2342e89325a1429d85b9b68d8a093716d2be4ed1b18e4ac5f8c91564b47d08f91a1f58d025e388934649d8ab1d21f45faba9484ec29c871569692b2522fc9b95a0792a22aca71534cc8f9472824ec4bc999d252c3a4c90a12329688ca5216e3e8ad17e4ad3d02444507d2a49caaa54425c5b2f21c42be468af96e16e9c94f13627216c5594f2f264c2349c90ea885b88d08d17c5489da9ebd857cbf042abea793946d2d1572ea2da5d4a11567149787d0ab04f46d284b713d57c5f85f952b0a8208d07d2a48da5a3a45085d4a92c2a08ae9550fa1769693d1224cc25ca957c5599212f2bea099d11a276ae8ad10aa18b68b08fa045192aa94307d5055d25a5a823427eab90a1c499aba27e51ca8836a862240be21d570b8a7a594afa862a4998e227a27aa1aea4ad9d13d3a4b081b53d1d2585ad0368e20711b5531575d4ad82846d2bac193d1573a56d0bf152324488b517426631c418b517e2a454cb78e22f92b2b69685847111a2ba3162f21755d54c5bc2255d5cc25a38ab62de9586d55c15d55c398a9256389612aab683788550c574e9029d5f0c58d65f85b01b96e4186f1c41e87489a9e8968ca2e728df)
(br 72
(k 9 29 0x1be0ab26648c50a323323aaaa232a297524a6f8a92724845d92f27a33c5b91705151945caa94f1194fc4651f2964949b98e5e845c9b8cf2822fc97a4a25ca58bb2660930ce4dcba9be29c4b8bb25e31c8b94548c2dd1f2d40b123e284df2464cc9e858a4255c518bb25e16a63965464929171a276810a8c98912329aa28b6aea50cbd08d4942868c92527648c568db2d52d1d232405b9921c4bb063a5a27c8d1521765085096a125234bf2322668f92f19e5e8d10a31322c42f45a92512e5d8a1071324ed1be8d88f92312e242648b53541540b12965585b97e16e2595a5652511f2843a93d28a324469b205f8429425b853857c20cb7624a28398de24c7d0a72fc2dc9702d53457ce914627a1265b942224c918e0748965482dcc92143688d2ac12d3247d29a5aa2e0b71349685d02ad3d07129c6d2660e23a4b70970b71423994b4b44b4a912d074a7a8b889214c904d1524682ad2d11a5aa3211b3248b9251566c812d170538a90e62145f8d912d10a4982fc4f2ad172dca59372b424a2dc7d0da534544a595a4f4508a8a421794eca087123e96857cb70ea18d1b3542a42acad36ce5)
(k 9 26 0x1462c49083254516a2422be9796e628909173b4494a90ed4d48f8649aa2a24649b91b060d2f514928b0848cbb1068b8ad2ce4bc48d3729e30e8f9930bb0bd4653f2c652c5549aa369098a242768d131c2d4464bd0919aa284648ed2325d82eca3515330971aa17a64864a7e4bc8f94b1da18a12331431537484a598e2ad3905b8c716219276a3610e106908b123e10a1125a98e5e82461c48ca2e22e5098e2c4558c91d233ca913b22e6aa5a12517711f4954b0791531632ea46cc396a3152f1b6aa862a8a4f4b3862a8e2360f28f93d4fcb714716a058a3ea9941146568a711a5344fd4508d23e0fe9aa5e9b8284c531cd908f96a14b2ac4f9b26f82d4234a12dc9292128e4ec4ec9988d2322142362ec9986d2dcc52421f4b527a4b4448f23a42ac810e216d11a4b4b72842ac8715b05d96e5a91f0b517cad0b524d1726e14147cd901f44b13f0fa408932ac9a92924a53ca194b28e4ec9b91f2365489284496a46c909aa36ce5))))
(br 87
(br 162
(k 8 23 0x11a918a14bc9a84d4a14dc1647d08d2545853d24a9195308d0e226e509354bca5125142558db45414246ca527a6389b855495a7e51c63a468c812a97a2a46d2119e1061424f92113750457491a7e4f45293308d92520c09ba465089fa324f810e9193e4952f31c20cb513d2ed1504853f26653c4853d27214d4553731c4dc9289f4bcb702ac5aa5e2ed154ac6798a2329686389796a57ca092d232748df04b49b8df2ba55929097234235772be21c5bd5313752c2945a95f51c28e5a96e141574564c139237d330a12666d8234a99332ac4498a8c9ca0b21c428e90a323943947d0b72841c4a90793143949d9512924d49691925248c8d96a6a8d9059caba5a5045a9370554a148d152926093d2422c46a88918a768d1)
(br 167
(k 9 22 0x7294b26623c748c527e30491a4a36463848d2537c9c89c93f2462dc628e525a959290b1937282a392f1522c46093f2764cc9594b246364768c548405b9ca51c9d93f1565a94125a364d52468f8608d91ca4dc8f97e1252524dc419393b4968b523e4bc6f8c71b22462b4928d93542aa6d8d92fc62a3623e4ec46c6c8c512f3942646c91a9b84f89a98aa588d8d92fc25e8fad60e518a9d92e1823a4b52b24b42ec31410e608a92356d1551712845498e04b98a5d8c74d4152284c509799125a1e58d25620d3517e2345d95a2d4688df48c2824943e8c107214214b285350c55449689b1bc25ea592d276ac9ca4cc9f91f1b23442ae1391229092e8f9372d43444dcc548cab01591bcc71212d5230fa5249298a0bb12e4fd2325a9593305683c8a10c65a9230a12564398a2ac96a3e0fa4889909e956504a91370b3a9a5aa362664ace91a25b81bc559972c2509ca9793f09790e10eb68a91569b860d2d1565b94904591a2a52526626e26e4392d1562dd2b063a826289f0c72a208718a0de639336cc5598212b07d4dc9f86397e6091f18c0c6608bb12e27ca902ae9b9825688313e5fc4ccbb4d431cb71be9186f91f021c8d3042fd514bc54818a979ad4dd2316e8d8b51b20d91f4918b52ea5bc9f9a22967494a26e083304488494aa869112568970d6524294a112a2448705f98e4c8568952d4554ab13e918d13b515)
(k 8 20 0x23226a8f86084b4ad33c4946294a15a688588c714a1a29792318a36cb546c12d2464b88d46c418bf26e47c485191562d4ed1aa06123229c2a49927e1aa9286f1628d8a118a4bc5f8ed2ec18e918468b6a323149e818e2451b1466089796a9b94a11b4dc3e9331234fc4b93e36c958ab464919251761bc4185505325c2664693d2ba2464649b9250fada94a12a548608bf26e31c4f95a10e294990a52ac464568c52d51f02aaae855ca131c95a5e4fca526a68814a8c852a7a9792d25647ce912f1a21828f99e8a826a51ca134454824a589a25a92923e2349091914a4cc9b92337c25618aa0935292156182174568a95ac5444694a132295354dd1513747c4dcbf16a1214b4a08a136ce5)))
(br 157
(br 77
(k 9 25 0x1460973044bc551225a48c9752a219ea299248c9b885025ccf27e59c9b9473051f0bb14e33c9ba5a48429cb546c2ec3249c8a31764b87692d09709ea794318a24a5386499e29e25a32427cc5494908a129229e315432ec1bc5387692e9ba3624607d25a4e47695146c6894928a4f48c8c523e0ab25c8da7e0ab25c5e91e33cc15bc2824844f52d3048ca668b82ec29d1746c418cf12e2ac5a952091a4a1232f4176919253152145c2469ea664d42348d8a105152112127cbb041a8a1a4508a92f46098a3444849789097a5a8a54642b40a14844bd1945c5397a48c2368b96a16a68a5a0871a28d8c115a7698e10e0c919c2d49713728c9992f0c147c2ac6092105aa429291b11f28c3b92f4fc0c92949721c1565a8d123c4f82ba2b5412f4315212d44892ea09691424f44a86313e0aa5e85e8c511c419920a0a4a64a5a2a250c3c9210a74fc9ea4623e23cc12ed1703249f2f6494a78952de46c518999828b8a70ab1923a4a592d23222e5aa7e4dc2d52f2a422e2fe4e5432462364cc5045195147ca593f25e2469baaa26e2469ea5a11a9297a17a4f45d925042942568470ca28ca512f24614a8fa32047c570f61cc2fa2e5693711e4fc9709909312145cbd15a48cb504fc2355148c9918210e26621d1f13d067152a088545c4dd2305509f1844c8c1484a10ad1422ec971212465a8438a528cc50b5344c708709fa3e45c9725e10e29c5189796b45d33064a5e8d8438fe67a2a27e22e2ac2ac52af66bcc399f04f4cc8da5a22ec78929211250974fc5094345d41045d3f1172d5552863a4628be062a4a59c9c85f45c0ab49450a2e13d2d5bc4cc8d8fe1552365a8a12664a45048da5aaf88aa961150a146cc789ca2e66c45c81504af88a92e52d1f07f02deb59562951523e1d9b709e18c8d87718e63cafa6e7288f93326e454df)
(k 9 22 0x2324f94129e9695d22e4bc638a12ec5f8ad16224a5a812226e929412a28c87131cbd13724a464d105098e6285a8389aa9a84bcbb12d2d4ed5544392916252c9194126e1cc12d12d3b4a8ab24b9391628b8bd25e11a5b49697e24a538a88d131c8f84a92d12517a6391f46448cc511f4d4c1050c6286293728c2b49e92d11a6496d1a24b89f2660c14949e86091e54a2e0d6122298bd91b13311b504c50a94b51715a0c510e6497a3a45a86494e0c545c648e925a508a191f1465142f9821252468b8b526a464968a911711c53a7e27e3b827825d4f14620c3b98f11b5fcc914f29c5a93f55c09f23621c6f25a20cc916a2a4a19192969797605389e94945c8d8c391747c11a488a9494c916a5d8ad26e11915253ca188746c2344ba4612514621d1b2a618c46c4f25e4ac39a6e11b50c2eea1aae2a49fa2e11728c8c8b51528f9821225e97e13e8c86127a154464711325082346111228cc50851221e84649112c314489521425a80a116a8d917244232aaaa21f4928c52f45905097a2d53913d23e236918ea18a1c4314a12ec1512fc7107312e5093511a5683289b92f23e0ea8b846a4a2a5550e226e21c7d27231413745c97046a2e5f9330874bc1f42349a97e8f850d1728425d2303792e5395a6084652f27228cd131d150ae95145c5e94515a2349e816f4f4978e2a891b11a4dd2d11f4d49481514dcad0a729e22e48a5ab68a11922a4a085684692a16d234a10610e4284470c12722868b8aa0fa54aaa155282a192d26a4dc50416aae1371c52f14f0a0aae5f9529e8468bf3a515394284df))
(br 111
(k 2 1 0xac8d9)
(k 9 24 0x24a2464a8309922848c97617e589350c92d43e89282aa3ca322849f88c97e6392f2f412f12e639231928b8aea321f44698a3447684a4db25e0a12569683b4c7ab20ed5647d12a53c9f853b3e2b23b4790ed2c5251a28b82b2929228c8328b50732a4508db25e5f93504ba2e284c530414106f3147696e1da3a4ab88f14e494b515632445a5e19219224a13e508de20cbb16e132584a12a22549eaaa22cbd18a2ac11a27a5085088d19238976918aca828b853c17f48cbb564b3864aaa3b4a0a2e4b8325172a416e978a74dc5045a91926e5181929792b16a45ca08a112f46cbb26e0a145ca99232f47697e3443249b8a784953d4fc9703784d9514fc9748c5552f1592cea08234aea3650406e4b94f25e52cab91b48c5189b84f5432345447d07d5744f42543eaaa46ca945cbf08712325c22c2ac8b92e9289197e296518d10bf2eced01928baaa36c9704b846a36aa84b92353c9a843a5e5f86494e25e45d4108d464a591e6088b89e8912b646c5f9354dca591905d8ba17e4f45d97a2a466d1904fa7a4b94b48c08746c9a93f31418a9ba862445f9511524952f005d285612326246124a4f91a22e26a26e9e8ea22e4889eaa636c8c82a47d0e226a0eaaa94212c2f45918a17e8ca466088b82fd173041394bcc148c1acbb1b65a83e9da344c745405da2a5a94b2dc4b89f11529c648495411568b84bd151623540fa92a2e344284c526a9b89291531c1395c5374f4d909b82fd372844dd5f31650c47a324e49689c947282aa9530b0aba11ea594f2aa4e496a660874dce90478a98bb14b23cbd0971765f86091a4cd191474fc2da5548d8b791e8ca821f49c82ad9f4b4a7a5612d2be4cd191194ac558bf29e3a5291374f4978478464714b44b44c9751365095f0910bd304bf95f29e4fd5515150c999412364bc32539067cb6ade4ccaf93f4649787d29e4f4465435843042aabe93d2549688c8e25052945ce5))))))))))
(br 111
(br 103
(k 9 30 0x2f407948d59061ac25184f4b9315292825142b25e8af12a25245c4a9724f5191374849882e609648c9726a4c4bd16a5ca261635048b9ca2862725c4b084b5494cc534b8a822d21c53d44c26d1902953f05f1652a624a42898872321f5230585391495c44e54d0f6594a9a2646490a3e23e52547171091a2647d2723251cb69722822de9f834ac245c8aa265aca693d24e464b9a4659caf95714927a4dc9f921282a98a992347ca38b0ab627247ca6947232524464a497227e90a86ac8b293d58c2e29c9652a62469382993924e4096313f22ea0a6a24622e47c4f8e228626c8115348407148c2051f5c4909724cca0a520af584528b92ea5c4d193d09b13325ab88b894626650caaac21335ecc595b2b21acbba8214691840a322d248c8ca7a8b88984e899a26a08874d54532426a2b24a45694512a5ca465548994d1926c8648a19174d4988d918a4a4db1392422422e5652e22aa0a8a6a8ba5a4844e48709c96a54c0c68f973324b393f2429385cabe19291ab22e611a91a9a10e5e89aa6227ea08928b1a4e4549e93327e11a908234ac9514b53513f0c92354108728228226a468c928c5049d2e65a864864902af94d05690210e29c8d192918324a314e10e5a97324627cbd44cd11132aa2749985295b1532142a49b88999299890a8624209544c4e8af2b4b1a7e372ab94515f26e26e569514944fc92a62a08b2899a8244d2d044c5c8c95dc50495113192b39494ccad953133494172899254dc2c69b93f4c412a92aae9a82e535282a6812a99a6a4dd470790548b34f44f4648a92423b82786b28e58cad4dc6d85690e0874849ba6694851c9898d62451c51cbc951504af8bc98314e468d156429c14eb091a25c2354726e54c51d414f4106254ba87956412aac8ac90e5785789610e2faae05492a554ad14a15e5d8569929089e89b8a71525689709ea6eaa85389d3251348ce1)
(br 97
(br 108
(br 109
(k 5 8 0x11d23215f4d51316127a54a8a12e5f88f1415bc43a2e14a4c4a3)
(br 139
(k 8 14 0x26a2962fd490c92b23344e545122648459625044a8791dc3245887531a172514b3a722a22c51d2fd2514524a1dcc511f2e251c9c94b14713e16210262992ac89ca82b08284a0a4a4d4d714b1622fc3483691a35ca08669591ae51d6d4f41921924e94a1251953f17223c266294a10a14949ea821331334753f125272bb84ba3e5f8528f60d7284b344c474a282f864a261722a45f85599231458a3a9f82184a5773244e44e889a7e99840ad208e8f94729a4b8bf85f8a31224bab627e2720d62751d204ad9660650852fca099266ca589127a2be9c94748d19)
(k 9 23 0xb6a7eab8974a4b294d28e2cd1927a53c54ca127a53ca6959294648aca7e1d448828cc551caa9150c946412e4549294b324aa93d5151f08f99b1562fc8aa5254ca695f2aa53ca493d23244d3905dd193249e94729ea080971ae55d19324b39474a5330d704a51f16657ca59ae509471729a8315472ce2328fa564c4514aa96118a122336554c698109d4e5571731290aeab29cabebb8a2b16334958cb87710e57ca598b2deb183593329625d3f4945540811d4bb8274873245cb2a18b5455f494b891529aa78a0b0e51c2b64a55705712e9593304aca88ae21d570ceb7858a9e12e2ad4712b1b325c338532ee1dca50b161d3112b052a62a3a7a27218a949591924c42745181441f52922c3a87b2845985983a92a558ae07f1d4648a110a5f85f86e2b206d2c43a97e51c4a4650653242994f27a4384e451a525dc408a51314d4648a6a9e17e3249cab22629e81c4ab0ca4892e8f8146649552722c4a6abe2965351f08f90eb180ae5f858aeaa289f12211a2c4b91456042e44092a1752c5310b11925045152952d571632fac38b08af94d514588b953c4c4948af93d58ca7a8e8ca462965545ad3105192e0b912e234bf21d1f02aa5f9728fa9231408725c9897e08ab065f94b61cb3941192898648b11561293152b17221ca0a8e35c2a214a58992192a083e9312fc27e6498a12e5c821c4b8ca4c4ab055aae1d42e42fd9721d2314135d2514719225c598810e60bf12e2cc5493a204710c91452a4650bf12e4784e86518351cab19a15228c9898a26228e438cd0592fc588668f628ecb8b31ae948174bf1560b12143291a11a40947081314b94651d)))
(br 100
(br 139
(br 138
(k 8 17 0xac92b0a9a924752b2b2b49210b94a48b0774ec47c959432742755518a56549242c38909295f41554ec8b0b495122c3a8b14ad7309d13b13b09349c8b54c948ab28aa082565f93d0a3256b497322cac85ca425046d2661435049589aa7605925c5f84756961d451412865689d9591335056f0b8afa4757305793a5bc4ecb1554db0b89515cc169275514ac50862a424f85192925618a5c8504b12b24582455927c49411e928b91dc9aa7a1b45151f242918d7)
(br 82
(k 9 28 0x26615b1548e98b2daa59210518a6149545872662ac1464e8589413145f84795110652c579b613a36c555152b1575dc09ea59692da59c5f5332825cd5909a9622e49689d16f4e523252a4946084ab84eaa6296c39512720ec9f95f2b2a292126a4ccb992d28228abb83152948d3d095a8a2b2a58a6a922b6998ad9694d49f8b4a7211e909772e65042662ad4d47491a8612b56c2749ead21cc1d43983e93a24c6292e18a2c52d0a891e1954b13948c292adaa62e455a760fa05f0f23164742da522bc5091607d22c690e21232e4508911b4b108b4842e5490459623a84589d24c10619f2e48b48c9d8a2a925f49084e8514be93d3025b5832a23069d91627632a96474c516d17e4f4e547c2566285c8c54f44cd390c5292a192125224d270a30a323c2e49c8276909272e48e916504b10ca2864ec730791212c51f0b15143149315612213556c2996250450839877515290b101d252628a11d423a515290a39292c48e93b12947c3a8949413144794522c590504a29621cc3291628a4ed6f03b962948588ea3181147d252164a48c51221945193a04b93aa084289d2c4558910ca54894894a962d28e852ca08b22a44ec6701d22c50caf16957d451452e2a892136c28c9e8911424849f49457c28c4b972494568a12665044983e8a12c21211dcb91b62a4b109711e8f84912b13e2421b48f1b62a4c503a9832661e44898a0ee2e56f051a8a28a52cc52c254c930499168f8ca23a4ac9986daa22e49192d2721042e425636c729511f53d05c56111e5353d266195391844cc22d392c4489411410b11f52507906d22cc52751304598a11623e3093a1dcd7)
(br 145
(k 9 19 0x1590ca1592b45aa3211a494488458ad0ad2044fa8a1255645096d2a44644793d0ee5aa520ad0ac9ea7649c2b44d56144c52c429275044a4a893513e2449d855cad204534b8935284b0a8a11624492ab25444e41291d49a9512b55912240a3e2de47c52c51a525444a4bf4ac4ec95a821855645f8a92e22d41642b55913e19d21c8114b2a410c654a45453d0a2b164f45ca768c84085115293826a14b47d712829c916116505592de2e20d2a095224a40847d395442e51944c9d24209d0860862d43a90216a3b84992e8c87d04ea325684e8da2e5330ac85c85645146445674b4810cb915a188b489caa2505130b9252908ac857a269a845939077144a09294ac564ae894848a4ab893b47c1f4464b522624a4645116415c24a2e44947d2742e44e83108a484ad12908f5d5351130a15148522c67c3387716a2081f4949162ac4e8a12bc5f013a229721d45794d5149a933282122908ab1b451ca096d12949408d51d8b27628ebf8be24a585511b71354941dc8c8ad4a55b0a2a32a189117517517c15d4b0434a52b1450ba4d4a08af2be8986d26610e2321162b455d19564958c5a962969d8be17289a3e4081f41d49d102458ab14624c0c5192a4b11291392b44e5612e652c52c22c2984095a53422c1e4589022452956432a3e33a1594a51f0ca9e8ad91f2e65149eaa2096514b993d50416f584bb9252aa5fc3b9734e4a193d4ec28aa08a2a7a33a55d294ac9384084891e15b266a2aea14628255d9d096ac8c595906513aa2a9609d13b514a3162938488cca8a9e8a28a8a762a2ac8ac9025ca322c21729d975484286cc8bb98b13d21ca285148b54d9702753d4e45e5412324984b85f28a1645684f9514f56f0a29162051f44cc5)
(k 9 21 0x1871572fc55ab2156b68b0aaa4b5792aa50c3296d16d0e189e48529162c1ab21951f143584b7a9628647d77031557564b69475ec50494a4a16246426c0bd832aa5dcc3855a328f858afe9d82c492a76b98aa93b2e64b4bb93928223e8eaa60a14a4c38ab2de51c20d1f2a65a49694151423eaca7a08158423ea98338a48d24649d1622a6a08a352c314b78b627a5f8274bf5142e64091e8988f82fc95a7257ca1a8a26a9393d1bd58452d5913527aa492d099a8a50c8f8e510a5251d0a5a3e908314299722723489093d54c3143491e524142315392742965ca8a8986853316109cac210e56a9620c274bf47c04e4ea92266a281165c9451392751324e4d444d594f4142408752ad3f05153f18a8993d2de54c5583154b2c22c49e84b4acb494750447cd71b425a4f5592822fa09e14b60d190a581a2ac464234849a94127654c928be4f53f09eab2bb895850c5f93d28e2f95326a4b4a08432be4cd3f5144ad271aead849529272524958851252348f82c8a909f0830ce5485317e3e85488247c2a447c1f4db05744c3c8834948127490841a8224409d47c7d2b24742a4478a344c2c8c211323e5a8a317e4984e828a3a87723e484348b254846946244081554c58751648f88f2d455a3206d8aa2fc458515252a420426aa295736c7508b1b69d93a1024289f04586d9524e8551464994209f234728b51225a424c7d1423883e83082a8d239422c510761143c86d0ba4e8ab11a2a24f8810ee5c88989297f4f43524f45f47c4ed6109128a50ca58ab8548b960d590674741d423d3312617d134644647703ba5222c15ca913a1745c82a5252764642442e9294846d92b0db5148108fab24649d8db0ac97211c9d91643ab62762b652c6da4a50cb69391194cc948a1829a768f852c9e9534946d93308747d590a8aa65f45184d8530965c88f44d7709d25212d44c504aba322866d8afa661b644d2b12d4d31497))))
(k 9 22 0x1830b117218aa3a46256aa8a3a9227e929671234cc6b891a4e14f48c95ad25351d019cba88f32211a9082c88d0ee43ac20aa2d4b913329e94894a4e919450b11562e40c45c88108b1949d1ca28e2469394929a24662d4b2c6bb891a661da908a91b63d862c9d89d942246bc891aaa14f1ec938a3a4695891a66768a91b6ada321ae3689704b854895a9a2a648a921629f85c87f1caa882e4e54e42a52505f2b51d2b648c56c5c8c3821d4b51d2312315552d3f2662a460c51c5f85f8c8916918a315c9f80e28e8588f601f52d3f0c39721d4578716448b09d2fc8708e96293a560a12744a451a562043f92e07b4fc8e96b31e3b4ad933395190aca7e90a3e2da2e49e9164eca497728e4fc9aa524ac9393324a0c547495941242549230ee36c4f94a12103e92122d5115201f4b15452b1520bba725488710227ca0a7e4e84b827d6f15154c9e81f4359512e44789322d2113d2a425c4e48c94127acba566289fa3e918968274b9524bc96d0584e52425ca72554a089082a69fa42c885c93f28a0a6b2e2b92327e9586b54453c9f9ca47c47ca93145248fa4a09f54472a322422ae4ac204875445491f2c429a465452724d4908d74cd1d08f0b8a5a5548c93553427577099aeeb7821d5759c2ce04d25c4394d5dd35102af89d89d89d55ca295f5a4db44c06b4fc4fcb92765bd2313923a171276919193068f94724e9588e9351723b88e9b613e18a0d627d2326a5c91f1b61cd211564a515))
(br 118
(k 8 20 0x5ad2324a9495a524958c517a50822d2922a8f91d2b24e428e28e2ea9495a2525e825256a462528a9310f62d48714b35c4a52702f96a35c939291221ec8f1312560bf30aa597524215d2324e559428c82628ea721554c5150ad12a61c2ee2349d23a15a9dac22722b8309022461ecab0ee4cc1dd5704712b2be52c9983388d23a9189597eb085a89d0ec2442b44a90e12cab03093a2ac5714b12308d19d61205470e0848aaa919311021ed27464b10a7a4623a9c92d2aa4f4a4848d154ac4552705aa728f88e896a3e2fc91a6252c0a38f24892a2844c49d8a39ca2f8c58288aa2fc9e8ab21ca39390874ac1791d04a0d41dcad2541145eaca12a5aa460be948ab851c5f19c4fa9a2563069f93328e4c4aca2a13a1154cc4a8ab14214f2557524422a488420ce178508ca12a8e8488963d8b3464b9)
(br 114
(k 8 19 0x12927e63c3e89524a5f4988b318a252988bd8b3585191ae47c5294d4cc1292ccbea32938a7a262629d9530b30811228998f1668c95f28e4ec47c9da624a4971310a54b45851f29205f205192d449c9895613315f44d3112e23e52852a724a4bf2e41bc5289b2ae2fc488bd4851d26a13d4a42c294a7e2c2ad94d14a08c97a4b8512721a423a11d464a91364b8ab16a23a9090209744d4d04ba2652c0ae8989d2fc5594a23214b25d7725a14552d1f1272b29f93329a28aa9a525c8495592862948e93b50411911d4a4974fcad8aaa9a2522ac7b14a48a2e14145cdb)
(br 102
(k 7 13 0x14719ca5154a1122ba8694a44693b06d92b4a49195223a45c5588b89d9b62f4cc88ba5647d292c49c8ab97513b36d190339b647cb193126a47491b0e09313e2c43295224a8b9190b109899959ca3833ac60ae52ca3aae2da8ba522344a4a3ac26d84b9172ac79)
(br 94
(br 139
(k 9 18 0x30a629555440861ac3b98a918ab17e524a18918bf12e2969f96751c48c16491855d232c49f88323a5f93b036a46568c547c2465fa660b12a21622fd2548c62a2a0c52462aca689d5445f91505fa468f9334ac2ac48d250e24ac544b091524a5f82569185648e8be8f95f2c45495a2d45b452d614b44ac92a920b94942e4973141621915d54b514494bf16a1474945cabe4b4a14a447495848d2b2c54105489197227d1329256c9c94712d05344cc5058a868a92902fd5509152c2588318aac91347c6ba42089902508534c1913284ac84fca15054504b965154276c1913514acafa2444fc3c8a29420f2aca520d71041ec555230852e46c4b31231725a5811c4252599222044fc9c9292565a452c8995548ca68a098315f2c29494d51c296998beb0616644c9328e5a4a6aca12928ea293b2fe5555b28435ca394d1334fc2b2285b124a5c8ac92217244c7b0a148d510a12a228c9189197e23aac88e9522c240a3e4e88984193a48444c6514b0a325c52d2309727e48ca692158425c8993a28ac594222651451489b065657d054a965643ca52142226478812445984f92115920c25c910908952b244c9720408120d4b2263283d8970f2145276a598321c4a84323e226bb8a32420f6939425c98a1a123a24cafad20ce2042044ed4d0a3b168e94517c17ea292629694a7e0b4a524ecaa8f6342b294d56c60c3d89314413a234274a10ee1264890212b1a1594a098b2047925259818a62d5b51c11a4754b0b60ea5f83c95a0ce2e44a89115a5585c8ab1453f0ad11d0be558338ad1e4b35642442452716544c2c8b0a822da3a899a8a226bf83a8c5564a8ab25142c8a302e0c419d4d0a2b3a3a8a2ad228aa084e922a385fd9d4a44a52b05c8be2be458810815041dcb32b5232c519)
(k 9 19 0x15104b4b94cca98a94c4a485c84fd571722cd5112e28a54a320811224fd191626285ca2a0a954c4c52b2624fc9a9532c54716a9f89d2c24c41ec5922a4385a8bf59c232988872442b42b48d0572a44184fd192d42c4bf09f962968439229489713f0a99472fd3112d5a414a0721bc494b12fd3152c2fc4692d4a41674a4a3a5a53c4c4bf1224b8a888b0a33143589d16214752c9d9594c42c4b30b10873153f464b91ae8f85449696224c4b8c515290a3a18a2a62cd2916a274a109315527230e12e9c812a4f8feab98a18a4e895a625c84b8314972e5190142359721724ea2a4c42e449aa2588368a8897484929411262be9881261fd5115f5dcb14647708990e13f13a28c4fc3d851d3f17c1d88b2c48716616210e30e04a145472c45143752cc8a5629624c65d3f1164b81c44590eaca3218a12a2444187b0fe8e89d1192fc4651509118a8985685fa7e17e4b52b02e92213a4188a95a8c8958590ec22c9fa6a17ea990e12e12e62a520911192b48710623aa38a3a520bf4755311cb947c4a44652b272564a9822c4e972284ba8bf25c4a46296217247c8ca2619c3b95291848c17262857256525151628c88ca7218a909352661723143d82cd2b1724fd1911928ea49352722849892147d27))
(k 9 24 0x27e5851f1294ac51d5324210e3060fe1455122a2562b84ea664b82e8254814651f08120c09719d1313e51c41a5a11f44ca52e447cb147450851cab8b14c412e4e44e447c3f0a25284ba625c8b104f9722c4bb887285131215042725c4a089129458a2a23e23a5144e80ae89a3a5c9414ac90a320b908b2c44aca92b23c93d0a928c52c874a52300ce528b14b53b10e464db12316251c9293b1234648e92b29250498859a5236d27081024656448c48d6523e52c99a264b84a9065c891294614b0a3a0d2a08754e42e4b116a020c50952918919624751f2922465a933051ca95645c8a123a5dc93a9657c054a722c224571564a88b111f2852323a92891a820b129625d451b61e4afa569485092d22648c272528912825648e91e050a265291f2e423c5a8b92c42c5294842043021b629a8e82d0ea15d415142886d8b6194a916a1e4588154790b552c0f9620ea918470a216c2c52710624615aac88313e54858a3a1524b9021064e98101aca920458a8a1622cc60c0ee5891f23a598830a240945092274204972442a48e93f2462743c8cab085048102c46d902a28be14435c152274815147b30225c4894214208713f2544fc1dc9525c5c51316240840a8e8e84b8960b325c27c9516a2a44e8a10f22e9230d25c854824e339522bc7b03d9222b4959620f6328c0893ae24acb50860a952c12d231232e45f02b47948d770a91b62c45689f2565986da8a2962049584f88149c5189196236ca105489f564958a59b628c9705c90221c6d8b14752946517)))))))
(br 109
(br 137
(k 9 24 0x4c45ec9703253b23a2627095a1165887f0e12fd5717725a1fc58a9e2cc0d2648349423841a4c50a6096926568c523ab88b11669f96706488530a9d8b312d54c4e4e126207538454cc9474584b2a825d42c4551655f4474a50c90a525cc520424c2aa6491d12eb08d9081344204e10a10e66284997e1a29a8ca1194ec599550732aa1929daa612d204989c2b78bb93b2620aaa7e294c3a7625ca69152324acc90a4a5a14e1ac1d49732535055ca915e12e5393327e464c916619258a3a08513b14a564a987329a4658915e0af1d497165204c95bc54c0a95bc54c974ecc92326285f9b22765bca699a47811e548469350b791e4295e648584a9294598ad0a528412e6497e344464c545c1531662b53b13f4d41a51d25c5885309fa6a5085991a15a6c917075344364284aa91a2c4bf161099ae222e4aca50a51443d82261c0a092e59cc29174cc9596f5c436845d5f162504be95325652a6a0b7b2a9d8c529a0a50a51f41129e54d354b44cd1512b04d5332a6af94a06294a99a822a2b482fc538872ae52a5a0e15347b0af2248a8a60bf14f5348b88914c8a93f12e8e82864fc9e97d22eaf9494cc9591d0c51334d459d173165f495a8225630aa8ad22d28a8d26493a14a040a7e55d1d10e1528c82051925a23254a824b8b104b9872a62753f08b57c21c4ac56a7e368a515709760c734b48ba762769e89e859d414ed3316513f504a7a320b492e66d831265cc2aa439174fc2769f97312e5382da9e30e14e15a4b85690e54d3f0c9b3661c4f8c187e5cc31a9e968eb89fae699a3a13f2ce9d92b454c9119097474d9053425c87152524c91222c44cc6ca2e5bd790b4a3aaa8ad0d92849897e15f09f16708d5e4b088f4b4328194875053f05787d4b4589532561954d22a6484b4c929a4c4a113f2822cd1713f30a53457cd92fd351a23354508e82a51d15a29481314588a09422fc66850a6a384c7)
(br 102
(k 8 17 0x51883154c74ac1622cc5552c58d330b129259c238ab10d6351c142588b355d2911a3844649492b2ae9d87092e2c6c38aca2e14545c56c59c638b39312ad6312e45c17cb34a49c860d2926208359d6311a12e8ba5622ec3894a763382b299a2e282a59390a54aca796326238455c08f51ca58ab8c758c5254f56c5d57f24c12551ca5975504b29061562ae419314ac2c695966175504598b14cd291652c651cbb93305991e8a92b0b7a568b9874ec79)
(br 112
(k 6 19 0x14751547214892a6b4a761ec18c3f9665344ed430b34d498860d3b53c22451c55cbaac212ea79255dc2a4b31534c5334740ab92e55455a761ec5894d2622ee9994f4752d0b495d51c99a52294af93f)
(br 139
(k 9 23 0x2aca518a2826c9551da3440b625c55aee23c56caa9692323069594105352b5048c855a4a554a32bc67c294b14a404b15ea18234af17ca5a4ac58bb82d69a93d57ca695e26aa59292aa3e89f8af2ae15e958e6156314928ad92b15550caf1411a42952921c52c468b1042ab6a084b95e1629493615f18a4b8a08469412da4f55f14675caf1362beaa856d412862c4aa89b2325585489d52d33324232588a518914a314624a195612e23c24c670930433144794a225333164d856a322aea1851a56a084091a13a29652852ae62045596214a23c284ab1cc2c452849a963e88a88912e15a2966288f28e528448976248704d56f0b151d730a360c478505af0ab18919d673465cc56ca2aaa998a289d2e62c40bec39561872ac3311e6fc31855a8ea195e6488c9220a911250935394464ed4ec4cc02a92e62865514949221cc438569561f44d48d13a2bc494a5013aa690e558a9062a9a3e8a684cc9d2422a54b0e630a4ccbea5229656854ae6266286a59511465594a266146b094d28a4a4af024cab1465cd4b4fc1522353f13b14524aa195a15ec282bc8d5342045498a8c8558c515a5251532425623c9d8c185927e52c51c8f28c51d730ab29628e479260734ec6b3248c8b35a410a1121123e95615e50c9993f22a4e826c9d28c2745194b09d26c8d09b314c91662455502247d0a1a8a26647929294464a2a7e13a558379731575a49f95e0e62ad15324b11693b468a3a1620870ad92b1555e5452bc56d591454553302a91d27ea288914513623ca09594cca51190214595144794a62c9314b256b99922ce6c891161344bf)
(k 7 29 0x9a864ad25042757d28a5794b1424b47692953c4a5190ab13346468810ea29561565f87d14a52c6882a4d914a52c8c92162c948c74fc9582b452aee5a455854c4d95669d670c624a5597b2d654cbf94f29250c2ad732324b5450ab4cc3988f4fca6929256648b11da192534a9883256628b34740a39552acd90d92a6998b118e8e9294c41312b4478c728a2fd412d246515072a564653b)))))
(br 118
(br 108
(k 7 14 0x4542629b8a525c912d24acbb9554c51f13728e52cb92aca789b97527caf854423455972a289ea5215625cbb93718e1564f89b9661722acb117e98a4614a09d2fc870972d26486493e0b953c5684ba5651c8f85faaa5046453148d1d)
(br 100
(k 9 20 0x2421a612615e69a7657c4389f25c9393324602051f12149ca8890962b4a7650c998484c189715a1830ee3195e6284088f13a0973143e88f484871791561f4bf23e18aaa89c8814945ca468e89b847a429589092d2726994b2c621cb5a3e49caf94711f50c2b52b26648d5b0a9a3e5049992925648c6294953408711254d6d09d9334847d15e242919551234944889295526648cb105791e2d4568c1926628919728e891a3e9f8a393f0b1a8e4187312e56c6989313f28e2c6156ad9a329612652ca0a9a9389fb0626eb9831a5634d3b03264393749d3b0e6bb9330a6a564cd5f1472ee10e554328ba95e214b28b508f15e9ba4e1272de578d21211025785793a24c9493b53c2c221421cb524a588914745d413a5089d8d627649c5523e5d44ba9623c9e8a596a2fcb948d190af29249c1f53d0b12c25c89d92b46450c699ae29225a938af18a1222c4b938a276ac856cb93942442c43a95326c9489d95eba92504cd194ec90925252c285c8b08a59425655b1222c5451432966b85794325214293857a42276a589c9272b24b4949722a66bad24483489f0259a652c5f869ab2a988d2b615328a999722b69585092115e56d6909302ea3e24c9995b54c52d9b0d621c90a764b8cc89393d1352e449c9109f1024cd6d4a42bc938bf4e422c3329ea4e1568c92b33a60c5156d2d25885cac25442325c8af1554f53b094a4e90a460b11494853b10650c6993347517)
(br 92
(k 9 23 0x52c5f93d02b54b2a257d4925ca189108d28a91846a5612b2fc9694225a8ea2e1665244d54311d4ac9d95623a2445594b14253c9d92b24e48d37027d4f2da9191d2ce21c939594541232c2a196d29e5251d2764cc2d450d371432aaa289baa62929992d24e28630e50d452a227a9ba460bf50d1d2768b84544588a97ea292727695a7205a84388b2762b455112588bd2da2d43c89514691a720a3514a58ad2ac968585392e22c559137525170b108d48d1d09b2851f04ecc295625c958bf05ab5647c9994748c4fa3a49c50a6219314639429a9614608ea7e4e4a59834ed1f1152b47295613b2cc7b13e57c2722c53b29a70c52db30378ab2cd93059a9631896937252ad859ae649c2cc7323a8b8988b19292aca38a391d60c49d731634ec29a51a2e958438a3abe0a12cc1ed2712e8b92901ac589668ba7699852d3b14613b04fa6658d83154438c19464f5550a5827d4b19448aaa9389e8ab69453d95095a7649d750bd0da9885697e2561a149d556142f4ba92b3361a428e5091a1220cc45d3b29e28446819d314ac49d392c44c4bb82f458a62338a5a4e45c9f14b035166a79930de14f52ca117e2ac469631164ed950bb8b113e49c4baaa5692a24e534ba93714f4fc9ca2a058aaa4e4489312a24a8274672fc254ab2ca8e8568b8a7a254938aaa9e28c9891d17e284b548d19)
(k 9 26 0x4acbd13e25418a8b94a1262625587b47c728349190ab2044f9212b427d411190ab0f2568e51373142ec9f0ad2ee13d294931022ec5995513e112558e517a1668ca2e4888f828d4b49c529151ae0d215e1a52111a2769989f29e26ea2855a4e54cad1472a62f54108b93b29e56890a3e17a4551924a948ad8bf13749c9094d22a1194853b28a9580ad12255a4e8c85688ca9e4ed2928a9186b824d492329d95324e5a80752ad270ab244949453224d46b92511f294bd2ce4848aa622564ec8b9ca26e50c9989da3e53ca984989f51445d2b24e49445d292822429888ba8e48cc528426e4d44e42ac5da765349a8ae13b45c812626988ba562345a8bf26649491845d550644aeaf25448f94748cac9554c44e5331314ac46a3a4549382f515266a0831ab495916a5288b95e26c48a7653c999312729b8ab0b08a8a62918c51394cd1d11d4ac2b48ba4e2568f826227e55a464cc93a3a2848f9255f42465594145414a9d8af102b7811229462a3a2d49ea4652c2d5372561e48f8ab11d1f4c709893b2249e92b23e23a48d1723d2113b12713b24e5584fa56256a088f92747499898abe05f2ccbba2e4889d95f0475314aca309124e498d31274cc8b8a38a35bc18ca595f31c871310a397e2349509322e5345095623cb285596a04cd3b23cb5224928a3a2a4d89d91f0ab45caf0ad13313351c47d3f474266b0a7622ca782b42fc594749d35216a9896f0439272d45682c90225449c448baa2e112989564884951d11d2446904f95622e2fc4686725423a4490212a4784f931284254262478912d45f8b214722e2c88d0bf5b4488a11462ac4f87b274af0aa8ad0b24e49f89347460d1f11d4c447c6931d23464b1))))
(br 112
(br 145
(k 9 20 0x1391392ea5c9290ab0832e49c84395a988648329562b4c8ac2098a525689b95610e5c8c19354e44896226a508ad03c8ce52ac61ec3b98b12e53c2349484a9561565290e156518624ad29c11a358a30f629ca91372cc58c259352c53d0998b95d42c2116ae97213a2c2372a98972e42c5990d228d510b1504514ae9515a429c2eca33243245c8aead2c285cae25e81125e8b9574a91252624e40952e4b10b12f5510bf2ec2c4a31391752b492a660b92f4588a892ac8a6a8e8ab9331312ec1725898b14e4cd550a88892e44ba9e49c54d374842349c854cb3242478651920bb1669097206f2cc810478bb126599351169e85d9372a42eeb7a7e16616213f24c5895a21c54c9c8972cd3d0a92ec9d08f09a89d5842b8588ad1529b89ba429e8bb102538448449762e4bd1570c90b1853ae29295529a2aa9eac25a44a8aaab24e53f15311d15a5c84b8b91925e8a90b18bba7eb094e9a858d3f176254ab93d23a4e5370d38ce23a5387f1352ae2b89f8de0de4b9668fa260895444f49d1512e423a8f8b154c10ebe89ea8e0e8489421532b2c28aba425048505092a9384e896842a424e49eb0ad284e8ea16127e4e9592422b2b78c797227ea98ac9020554fcd18952a254cab9560754f547554d1)
(br 157
(k 9 20 0x5789fa4e474988989252429e8939531724dc2b893ab660c44c92ade5942aa89a7a5889b93d29c152599391133249393a2c429d451eca98b903d93a4b88e95e1bc51a660954749389691e4cc9fa8e23a23a5892127a32529051a522525893326251c1629e933252928b924e2745344e828c974a453890ad214e254b306f28e58a3a064a664e84089993a5395312e13aa78b90a7135275670b1262594b78c923a9b8d744c9f058829cc90a72cc2b859a6e898af11325c17a598a705d102548c91671ac58a3a3447b0a48f69394747c1a29f84b89e91f12a4e861d134fc1cc989273444dcb0945224ad0a912e1eca71370e623c4e94a14549c52c51a8e2ee13ea3a6613f5dc6692124e3b8a989d55c504929311614d49f92111f5bca7090a3e9b97a09711f4dd131134ccab88fa4e2264dd2108b27a5396609f4dc9f84e4698e63b8a915125a4948f8b4a3a2ae9c91e27ea388ea4e15a4749d2c412e4c51d0bd4944c5491664fc93890a3e2ee9ea524982b51f0a70951472c4bd0731512a6b1a3e23ea48aea52157544a4a421921525989ca6a4853347409511d4724e29ab29a224e9f86889f4f4ab)
(br 85
(k 8 23 0x4c4912b46d4d44d535262a392a20c498584a9a8ec18a3a7219a4089ea5225221cbd1290474d4a904a97713d54c4085f9522bd350634fc5ead62cd1f11f4cca195f28223e2f44c44c4c691f254b2865155584d12522cd2706523e54c428a52d65049a9294b4262af843a7e2be2c52727a162a98a510a47c5393726a4a4b5a42098a6aa39534940b1685530de1622a57d0988af29a99951484484c90b304aa3e4ba6a2ce1264a5370498972ce5e87f152a989f24223e12aa8966292af927286b5827d3109d1122c4a908904a93ab38cd16213e988bbaba5e94d51c2aaa384ea62154b287b3451d)
(br 79
(k 8 22 0x15d24224e8ea8e4c49e868a5a2ba9498315d5dc928a3ad62ce8992122422c989691b4524a69314dc44c7b0b3a264849b94524a4d49486d4fc5dc9492527e2929b96b24244c5792e2945985889ba4235cbb9470b09315dc24d4d29250c25451cb10b14a5374749f8998b149429a4f4a091d4dca596f27e89aa626e4cc93890a620f6929291511330f6988d128e4d51d1211375044c4908b4a6e26e93a3a266bb893a7e1312f490a5223a929122425289a812a98a3a495332922662ed2727e4f46c8da2a64849a94b24e534a0890a524f43c93f2cc07f1662c53524a938812fa54c5c96f1415441511729a9625bca4a6226a4dc9ea4213549cbe8b92a65bc4d56505ca6a9089aa4a5d8545312ca8e821c2045385693a535610b95f53527a26aa091d26226aae8939a25bc9b88e9374853344d5f)
(k 9 20 0x12d5f44fd1f2624749d24e0891394fc6513f1854c48511f24e4c47513f09893a3a8655d561042895534ad94f12d50c9c87b1274c421d3f2e459c9f84f4872ce10e2b52d47ca58aaa860e6a093526e4945dc4084dc9c8d709d2a4bb8c94cc2c44e9351662a43389747c934741dc9895a152b49265342b46892e24a0ae2251f0972b4a09662e44dc9288b1ae23c4b88713512a8f9422f65282b49f9262cc5c8a518c2623445d85ea9a25c528469664989a93f2623193a30a09355c4ea3a10e9a8b92ce4dc26e49a825882cca68a0a6a4e46b92612a3445d90e9e847c8b2964d41cca596235c2d96310e3d8d944d53043a3a4dc9fa521262f40bf54c3188b0971312d2a99265343354926a59cbd4749f84f4952522042542b49a89a8ea10e4aaea6dc5846d3165244a45710610e379160ad25d1d0aa8a592d4c42e45393125c3794d474b882751d5249f97a8f84fc968b912d5251f0a117a5b5311536cc15ab1b4620cb99432822629c8a32661a30934fd61266938b3a3a688498b117a03395a2c4ab87924c5f96d0de29c4092917a2e53108f925252568b91021465e92e2669f8a52a547)))))
(br 100
(br 137
(br 139
(br 145
(k 9 19 0x4649d15e26a4088f07924a0864645295e11e2f8ad18c10a5c857d3524a5147d1211724484847d17c5f85188523c5bc1dc5f3061e4af045b6e1dc5794a2b82e41ac8b15c0be3593a0ae4d4810810d65790e08b232db92505629ad09262324942e47713e4682b0851024e8b5122d885791229413a2bc488b514ad88a118750c3f0570562585556f39622c8712536e24aba8bcabe1251724649f2859715f24a10e8c9265d8929192f416f23c3108b164534465214dc15c4949c8b6ae2a99210694dc5349ba32408408b5b32282b8a8a0ae2723483c96265c32eca9852aa4b4a293e164b904490e4dc2f80cc8724c504a50438d63484e46b11e21cb92f4c50a5022ade2d452852b064788715a0ae2941f4ad0da4f810a2bb322844888713e2b4958a52e45dc10a5c8b50fac483b82293e3597631211623d3912e464a08a115a5489c85087e23c1142b9411ac1723590e2bc6513717654c569261161974e465cc18c38bba72cc9a709f54c5d9165c8b79712a41b45c539514a08ba945139122ac95529a504625514dcc51410d2179082a084e4c52aa48ae22e252d850928fa548d6a8a2822e2b79451528c810e458ae508a289c8ad0a146571152588a983bade5155126a4ea7a0b917e274528205612ae18a2b457b12348408bb14a2d422cb915e4689e8a115a24c5dcc52a410e4697a9c817d611572240ae9b89c93a15a2fcb90bf24c06b085595844fd3522c5496254d1f)
(br 82
(k 9 27 0x3086148961c8b2b44d4a10ea2a4112142bb8908caa88a8a9a6289093530a5880a59722c4286f05324c5f8891461c43bae61425691f12e2a461cc50ca9e85893d23e4b4508c54cc544142a498a6b85dca1065314bb09ca7a05085915ab88ae1692de58b3a1623a82f03e8a10e25bcbc9624994954c2c4890552ec998e614308d2a68f8bea660ca62a923364dca9a720e65889e89c8e647c2ed4908b17632ad226647c9ba7e2d22b5410cca72a6a8a27a2e61410a4489214dc15c9728a24264425d775bcc50a313d2824cc19c9f5cca291218a3a85bc999214f4b109098a8f89323c18a1e43b89b0572c5512de2345bc89065c1313e588270c61bca488914d3065bcc55cc315330c524a6d51f0208de3943b8a313e1ca4288908d12cbb0c51121510e623444a72b98b12b21484d54b23e065d512c2448c1b0a16295852d714f48b0b12346984f8f22d42ec7308b1dc5f84f8770de5184589f26d9f1831a60ae628b51462fcb782193614d4f45195129244ae621c3f13918a1dc4f810ec198a5845f87711a1a5510c513e9e84fa664b88f847458b0e14c8910e1dcb793317a2564f95a5c89d89e98a1392a472808727d490f22f431aa22a43698a0552ec8f827d49314a08bf17a3948905527a4ccb984f9850771641dcbd5444385e8771160e614c4d90e4b97228a4fc9e8a4aa22a422ca8b0a2c22fc5c8cf976b8812ebbaa262a4a3083287d07d1a44742f45c8d218c27a3e88911e4faa217a6b821d49112628a22e61544dc8f8bf2249109c89f04c29a5845ca724949987e154549410b25893a18a28c439411622b4d9)
(br 159
(br 108
(k 4 6 0x2fc8b16212c5193a20420497)
(br 54
(k 8 17 0x2341165c9620932c5371494741a247d7154c34533121172b898a584ba8e523a3443a8a98b691d394a6a7227a9a8315715243d13a11a4f449c9f2a62c4998d15142c44989d2e65b46895326e524ce9871335e54116128a524224c51372422c49ca7a242998579a226aa08d23425c48e93710227a50858a420578a115a4fa7a30658881314a09610a910e25c2b413aa096111a5e8b1152498284589224f83795e2761acb909d0a2afe554bd1522e44b4cd19)
(k 9 20 0x14118f57c9b93d25a28a15e3793d17e2424955f0c1a729b8c19695cc5b54b14524aa08d227a27aac93b52428c1723184b54418c4308f24c2c56f06b08d0b55648123a1624744388d2e45e8d147c2e42e4908d16253d0d109b2e4578bd19421c5f93d1a24eb0e2de13e1362189d0e6c184dc7313627c588c5073544b08408bd13e26c8f0ca49824c628de2a2b789d4ec1622925a8ad17ea88c60b515aaf85b0de1dc4f84393a26c5c8bf12c554ac8e529a9ea3223a24a09355c68a3e34822d5766461c9e8725c4a28d32821360465c82d4931cc21d332f4b888b27a47c728a90870fc6893a23c47c2f48f13b1a234c4d972177314b8afe10222c6894154c498998e61361cc49a6e37b0608c93a4f58311931409993d3146b13ac19724f8c380e4a0ae24e93711e2e447d454d41cc1f57f0ce1549b8c523e1263949e88f91d3145f90e0b91ac54c4748f282628a9a6e0ea398931bc24c4f4c51024fb3a1332d410e5e87d23e4e8438448d147c4e97209f2746895a09f2753709b85ea32126408b94cc224688a10fa5c4568b92747309d2a424cbf0a923c4b25c16254c2595221c4489317a22c54c588458e55c47308f84b15e524399890730bc6f1870ca2d85697e34c23e4792ea283991f16a0bd3145791ebe847c410411945cd7511f52457ac215e15a628b09622420b52b4548ab9622bd6147c5845858f0aa9220d232ae2b78628d11a6a285796f4648114907d54c17e52d771512c48e9531a44b5451a212531458a82141314259611624f5192745f)))
(br 166
(k 8 18 0x9d6cc2849b9491029a8a627a3494516a17a164728771022a69089f2925c8548a0a561529e98a13d3151902e64b4aab024084f9229c88f962584075286408bd2ec2d4b123e15d192be1025ca323288ca3a276a289b88c8629682b896628e55449e818a555b316227a8c97209eade04b544b94648f0b90d255553484214aa8e55a4102cc84894510a1ccba8b52f4aa9612d24f490a822de4ed4915123e6b9122aa5842742746526a3142ec8f0695bc4e4349412929b8b7a3208b26e52cc513a2ec9a8c283149f14c652aa394b94f46b9450aa8af97d2e41e88f26e0a6b0b662425f4aaae25245849b86950452ca0a8a35d331372e254c52c6917e5843149e8b94844b5490b4912a28d747c6d)
(k 9 22 0xad1491f4688d31362442745a90223c2752517a2b8d11123145f83f1331cc2f454c9b8ae23c6283a9525081cc570731269b95a2d44889b0244c52a49b8d11160a626c810a91425e84d8e62b46f60c464728c513622c3684649d18a54cbd14608f93aa995a4383949d18a0bd09d3944485098a2343888160c5696b1a228c5704f4c561cb8826cc552468815cc54646f2e40ad3157109d10e8c86905ca6e2153d1334d49f044ac24dc4dc464b51cc6c84098a2fc15c4d9520bd15c4dc8f85324c2f4bf0be3144d8282464532665e8e521c0ae3e93e0fa292348d92325046895223221cb5274244a89572661a42a51f13a4783951f09b31418a448a61a44dc929572761dc3153d2668c8688691424e82b8e510e5f9722586282f4c52e49b8930e61714f415a8f8b8a7a2344f8c24e8ab90234413a9694b50455cd96742044385f8548bf2e64ac572824e81a42e4872744689cb129e8408e510a234a88a316a2e44b0810572e46f0af27c23e3e87324c2e4711a214927a1a43b89f11f4e45c5412745c95a2fa2ec4e892a3e4e4729750d14f48e8349251594f41a4d1151475b31251251a234a825242c27289d867ca5a3a8fa925649e8b1282345450a29021ca161395212e4484a111f276514bc96f3321dd250a12745d80daaca725453d0b1176a0857cb9136274d109692527a5bcbb08b30a514d699b11d2351f5258711f35c890ad36569)))))
(br 145
(br 104
(k 5 8 0x2e4b915e3b89305327406328c0d64e9263baee2e22845197949c126938ce1222bca7)
(br 143
(k 6 12 0x18309706521c5f84b95a5e85686513b2a5714fc2c63289d1629f88f5845dd3728a4585714b2aa534a284748121ccbb1e9c953)
(k 9 21 0x5bc9b94e1168c8a29370fc1422569b8c2ae29c95928a9f99113f0bba729ba8213e11661c9da6e26e5e827c438165c84dcaf8861fa420b102c5c4aaa42a98928a109b93b29e2c629acb8a24f9a70ea0a34655f07e172116aa88f30e43a560d2137215191192e52112115e30e69cb894f0a79162aeb8a422b82145690214d3062bc8b2de4fc4851d4ac8711933226e62c4649baaa9095357cbb82b4852da908a1294204870a565c4857128a54c26e4655f23a1ac43a7e494475770512ee4753516115f4dca294e4f9622a64dc4ac8915f284bd1710b96140fa2c88114555c27ecb9720972e57727c232a6859059081272c2a569b8af937126a984f8a184090e07e2324392e554b901eada03f59452a76554afa6e26ea9a4213a514232238974dc25c07b65c9727c27c4590e5c89b8204ad24d530bb16f25d2b0a5119514a72f4c554414e4fd392b26442bd1913f26e54c8ca425dca9061ca719d19d02793e62a9e18ab29554dc49c55565584438a592b2e417293a9a9083122decaa569ba72564242549272b25444b8939164e4bb825c93a422ecbb972274a2ae209f4844989ca6ea982e4b104e96225c508af244548b786b1265342745344398a4f821a569c8b9aa215a11626e49c9f31449a4213e2a4439610ad1252a57104f8a923d210ad26e8c94529d3f05884faa21d4a994d4dcb192d296584bb97124ea082c4c38af93e2e62b49ba4e25c4dc4dc9f29c50ca94844dc9d4d53d0514912a2c294109daee274a28592b2214a08628a12c46d0c52deb88544b918a2a25dd19119284b88a2a822b4bd04f8c189da72c29622aa4285bd395c4a889b96f1645bcbd4ac04bb2ecc82c49f5bc5d9272e409c2b89d89595e2949f17a55416522c5e8c66545d93b2e5374842f45d8479260bd24c9ea8215c26e9ea4229e95aa60ad2d229a509712f25653d4d515)))
(k 9 28 0x5cabe2b24e89f25a2e53f2e622a4f88f0ca53cacaca27e4984fc9f63c4fd8326e0bf4fcafa8212d4fc4fd4126ea98a9ad61151729f88928222aa985053f63c54d832d6d082e55f1592744f857c40a7e194a795959427d8f30627ea09372d6c98a995f15f224b588f28a4dd8504e8d34fc4fd5317223c9b9415dc2e4358a493a09d2a668a2a242b594103195360c4f811a5c89d344a98d957c1a541225691390774848a82053f29c6b8afaee25a4843446f2563122724091f4fc8aad22beb98d32964dd3b07b22a24c5c93f0ae5044f92e23e2929d95f29414a5e91521c50415e3da7e0d1454930c3a7e52c9ba761262b86b8de2d2bb96b0da2764b8a513f27c4ec8713d57d3529a05c933145058afa0c52e499aa2266bca321629b89293326ea09651a24853f149151314a0ad205caa2484c5266a682e5330514c5524a6977282a894aaf93e45427c90849890a922421795448a93e22aa4ae62fa23e49a9e1264d88a9414ac2f44849f0bb4ac873145248a9770c5137454931b247cad13922a08aa726296d24d850bb19d47d611872ce5dcbc93f28236422c4fa2aaa818a5e9492d20fa95935544544b10a947c6ca4a1622ec2ed212e457cd154c3942e69c81727285c97aa4aa223e5dd611224b8b126609aa92a88a90af2ee4d4b48b147c998e5294545410b914a12e544c5029229cc55a5870a7674b696159499a423448c81cac29412a24ac9b98a5548c949534272494a095554c568d129218a8c8a98d129229c8c91f61c644a09732ce5a4b283155112661cc19675245551f1a2a2825c4383593e6289d2322c44653323e2be689729f8aa941145033aaaa0a7e4d4b692b01ccad172a48c3861c8b14eb49413145ea42345154ed1d)))
(br 143
(br 139
(br 107
(k 6 10 0x4e92114d1191a426e34a422422296909dac24b51d224364b4a3a5e86508b1b2bb9711492842924f432aa2574388d2484a5050a864ed15)
(br 142
(k 9 20 0x565431514cc9d9530a334c9a85fa6e3069682f8871464ec5f94b22c7289593b14634cbd54428ca588212e2f45a9351521125c8e51c422c584e50892f59104ec95953584ac8e52241f452ca8959225252056905194b204394b49511562d24092e1ca48b0209b8a4a76c192b1a6b4891514395191195549aac20875a448b02368388811562b414b22451457a7234d615a5850518a490e628438449462fd192d20892d4554bd089314584e52e4322aa8b0a8a394c08daa682e5b705a854d912666286d534892c4146378930c50ab224bd05ea3224a2f54b2aa232554a597ea8844852cc516a514aa93517ea88c614b544e515229624a5249695515a2968c90e2a2ac84db06408464c2a861024985c94634c10e518a189322ca99332242745a85aa522c82e48b14454ca926a5889a85784096254cb49556449c8d92921623642c5450aa19472b4236a7e14952cb48d32662b422ca58e502990e5eaa21ca065544428a88d21b4611a61042e52d28c5f8968e5169292a88a91c42524589d15d2e49a89693b25654d6118a18a549620a90d322cc56042b4729692a22fc5486295117e96afa16234c5e8bf3024cc4e4a94dc4949d8b68bf0439164ec60cbd1cac294d52c69922528a18bd2a62ac6c8ad2d217ea8939454564d1)
(br 157
(k 8 20 0x13f28c485431a627a5c452ada544ae94d2b65f4125635615a49ea421155a45c5452a24cca5a922922668a95b2c24f5551a2a984e93f4e49191906f09d1764fc5a8ad1523184fc632bc28a458bd0da23c5c90e1025184383195e9185c9231369989302bcbb13a458891ca5291a2ce54c5f59b0a11836a49598527a5644fd612a211290818c55a42cdad213f292a994527a4e54b12134c2fe9c94b2b29189f9a229629abba32172242a98a9a9617222d190a922a498a5a6634c2c25c93d1525452309b1524889b851a462428c89baa6242998d32bd891a4272529230a509b94a1234e48c8a6a42164b93142462465c95326e4646307e34d8b05291518c9d0872bc8b26613649818c4e45548ca46332a199324254c464d32e446490a6e458439760de578931b44fc5785c9122444d8a98be01717c5685690e918919a6246499020a32e44889b0a22242a44495e454ab06d344b1)
(br 162
(k 9 22 0x15a2ac15a4b896116534b109e8ab1742741c529143246bb9462341224aca30568651125189ca4a1757731609694654a7a2844b09b83a5f8074bf66c0c25e8a58e224431848916394870429161b4439625285f828c5e8631262a24794abb85e89d1522c4478be1522f49109d21c7286e0274a92c46994a6244b57711a4d8589152a625c418d31460528c6a18bf06352c3148a93514a918aeaa625c8701a491b3e294379461a648d770a123429655cbb94d67c48d2b06d2e2a18959a654c9a815a9192b0de2259f26a948672a21771b5192c45f04fc919351564888512334c998892c45d89709611226a588bb21c224a32042748c8ad11223423243aa2045ab2bb99b2ce13a46ac213a151274872fcbd1292a61a4e52e41b2458630da1420635dce508b1ca5184b98320460c54c91942104a8b1215b2a640ab20c52a445a7a2b891922284408912a2394b793f2ce56d7713d4dc4652b1a61029986c93d1a92e2ac8bf48c544488e52ce48d9b14954c690a30ad1724957108962418c5255526e4885a539177525611142444542b9161c46c89d1123940ae5190246891863123232368a5129094a7a529190da548871560cba32368d32a626c1162f95315628c43a4640814a4586d48c9986f0a62ac891571b28a962578d1)
(k 9 23 0x4085f1762c45295302c4c517c50a521025585e9370dc14a588c506291691867031543246146a9aee20497176162558831714a4bb891aa65ec1384a54729691b3e54d832b6296162464572eea182b87e2d22d2bb8de458ab0ad29611618c9a85902708b4646d48ca48a989a8c514a5889faee25a5d94620c8708d12115c558349532966244690e5e89a8beb0699848cbd08115656ca9aee4cc11a13a1997a438bb12c17cd15642322ee314692f4b88631a21b85882b98a1ac5d8528bd017ca522aa18454b114a9182948aa86568d118c454bf08b14a5d89709d08b29443266ac817c43989564348408c62848308922a344ab62cb90ad1a209105888711515d2315a4584312322a68ca32f6116b5822c44a464688306908b465890458ad48caa91508b485531612462fc50d1956c23c20a660c668ab2394b90588449a2454b914a27454956578528292a18484554a5ae24595b54c22a458892344d533564558139294aa83198a4545793550c21d4b22c959332c4b91a22a49b)))))
(br 104
(k 6 11 0x224b914e474698ada5a0be5594654c219570f650c4711d19c564558b92de54ca7829ca9ab255cc893d545230a30a30ab2aaa492119361c2ac5b22527)
(br 145
(k 8 23 0x14618a5451d2e20a71191514748714b1e421ca989723a5f85f88e9723d91695815a2ec3593b22d1d0972e4579021021720af05711d21c5f0a229d2b1120872e49d8f68c84ad1927e94937161252a989322cb1052d3902e4870c8a9a58a564ed1904e48714e19cb14fc21c388b921cb11422444789714e8c8af1b295b0624c9b9161191724dc49916294bf2a6368205455645653527a27a27a27abb85713d69c9c92551414e9fa762c208b15e4895927e8c8ad474092a6a4fd3918a8e8fa272498b094a5482e51505e49295d2e4569854e4a29370bf296b0a3a5c44e52b05dcb92961723da7e1552e57113759423418aac8a331ebb96521c21d3b0a28a32e45f93b4ac51462862d595444ac4ac2ca95b0a13c35a96565610850852e4bf4751907122a2b450a6a54c0c51468c862ab2494b917e4d4529534a4bd)
(br 148
(k 8 19 0x2fcbd2a622d430bd05eb0a46492a3a4fd4b1624d490822c25ab4a4217a4b8810909164484554c54c524bb88c89114a35d6114b644bd47410a2844897a204d31ca49854c4756124a2e49f8b88934646986ba9256cbd0a9a969093511d2a4728f608b2862fcbe82a645b0aa5a3a95835c5b4a524c9e8b111215325c6baa65dc5194a14a2d243a3a5c454d670544d724d212325e866d210584bd0a1614c524a4f55315e15e2c4bb9a64647b0bb92e2944754b232a4852d191a69f835c9315a2849e852c7b464a926a06f464a98d34ac524e54ec2a43e83185a902152a68b90fa3d85494a56c4b88904382054b14a92a3a11225c569ae2441ae244891c411225c911ae8c83d88e887224b904ec895244ec95a32172a9844a4ac884fd195c4464a12f4524224bd484ab)
(k 9 23 0x28c25ca192754d211212caa390262459429553156535371214d4a289d048440926126a38ab10634c7b14f1492745a850956145224ad30a12656c9089d295530a10932d29d94715b2ac56d855941a43da2a5e89292b14514313921ca297a10e9593551c464931ca1832964d4b39392c62564dc9a93950c33a2aca894a2d2a3aa65e8a3952395610a492659c7294d2564fc6cb2229224c729190ad2ad8100c553444a324393951c558a92c439458d692a250c58d8526eb08911ca2d28a8b19512ce24424ce51c416352c51ad22c26b89120459c72a7e2a29a8b08ad2a54903954926ab08bd05e8e526ab0902534a893f16964469a722c41221eca8a9295828a644939629589597a8ca768e89d9430ab08c828c875853b13b544b397a5645f8b696227e1ec314b12a51d2b64cc4ec2ac59cc89552f428ca48bf58458a3a0d9474a954c4ece55dc2a62768c97a0b0946c196717e54c2d2294872a613f21c8c9564dc4ec9b9ae2ce4ec2948a9565c84644e9120a3314b9244bd08113f274959b28e82f25ea8e17a55a7211d24c5593d0c51ae18a9f8972b68c9521724dc8c9ca16112b54458a3a36450a6a4856b)))))
(br 107
(k 7 20 0x11d314a1aa26249a8a116f5dc50c8b52459d392d60c55254d2a652c2f55b4dc2ee6294316108aa3a9089d052ca191628657841836a421c4a33140ae6295a4f8a988515623ca584e9065ea6e528509b28b852a5213b27aa692917a4848aa3214746527)
(br 140
(br 138
(k 0 0 0x0)
(br 147
(k 8 19 0x8e82c46293d50c56c5654d13e172909065dc56c4997e52c274ab50c890ab0b1224a5a7608b1414a4a38a18c524421d5b0bf1cc2449b24c9da7e13f15b3146d14d28a9e84e95b25a5d9290a195b4a4a393d276449462760a3ac2a593d2b65f53f13d50d730a30a3a9a449734ac204948ac9215f412d7517f4ec5e8c49ca9985e8852b6142146949262d427cbb0a313e628db9622fe51c15a575295d4de8a1b0e0999621585dd2913a5049315565d9906526650d6117527a09d31422cb151c4689f09d16a1b53309d156062588aec582854509d18a9d8b1062a8a5c5570812ac644c0a52ad90e2d6316a3855d2928a2744f5812762ad5b032b625d862ae65784784394d27a0ae4f98a08d51c5349e98a2ac850588af554bb1891892ba3153d514244a293f4a423c628a14cc17cb52e52345c4a47b)
(br 139
(br 142
(k 8 19 0xbaa862a2ac8b1282194b98a1894aa2575835dc364a8abe15150d6b2e64e49728e4b49b8d309728e9d81435dc4d92e65c9ba524eca3a9614665ca39552963152b06288f60c5789d08f52c514bf4cc276a282fd47534728da05fb169994b27665cb993715e05f89721d771a617712e43a6608950c9b1ab2bc286438af65c5654b0c54ec55d7354410e6293b13e2ac498d90e210e2d4274bf17a2a2a58999ca4ec89244574c593725226ea581c89150cb10bb9221434a4c196b54457973143162c594128e34c31658a7615d4a4b596d28e5ccaa95152c5f1551621415553b13b5d45159128652c728d91b53f)
(k 9 23 0xbba6e4f427a10a08d2eeae92211626ea8b0618a5e8aea42555232ae4b428c91a9609213ea892d2aa5f472a66ac85acc50965bc9093d244aa92d0c53125e9575646b4b50ca5dcb692b296a69720204c48308488da2049f242114c511a28631461523266588a39335545a8e52e5592829f82e4c50b90c512507710262a465344289327c15115cb92964f40ae5ca461c499891021d5f2665c93e26c48cce9732b64ccaf5dd5911a5049704488d16226e2fe998928395332249bab6266a58b11a6bb858427d5950cc48629431a42c2c4ad618aad89996234d3f18326695825c3693f50d4d2e409d2a294851c51c630ee544948be2fc518ab13e21c21d4d2c46053314d0b1174518bd314234bb2e5232822523364494125a51c9c850458aaa4e4a3a664dc2b29989fa822669e92d28e4e46d0a1ab64949693d2de1b4aa933272bb89e848a864b8a1a9a34c2fc4a4a092556cca9590bf4dc56cac94616f2b62fa7a0bf2ed4348c1a35ad7532228e9189f0b1504162a18a318a1954d4acaf51448c4cca68488a12c2c499b2824384d93d2ac62ca188f1724f827d3d51c50c9b852c51886918ba8a213d29628c9993e246578da5d893050972534448971262822824489726c2861993d0871234f469087484af0d308f2a2518a3a961729081152312e2bc56a7a15e548baa564f98a0a933a288ad12628e48c564a1845aa2db891ab633a9e8be4cc24c9182049b0812e423c9f6dc3b9121550a33144f8c895933aa29721d4578da0469514fc5f26615b4fc5793d1b44e49092308d564897440d326c44a7e48c14748c8d27a544628698892464089f2e5832c53b))
(k 6 16 0x17212e30a13957d8b48cbd853d23574a48a72ac6286c90e27c50cb10c54a449a7e246a3829c9f09b16b3941b5232ac2c472a8e9989f9232a45e8a189f24623d2b26e8e93b))))
(br 149
(br 139
(br 142
(k 7 15 0x8ab0205184094b2ed495a55114758462983454569a1302584a392530a5285da9a4cc588298588ab956b494318a5242c455a9a10e4b8929495145140b16156130252892aa25259d0629628aa520b12245e462a524cca38710892b43685692e524aaa822a22fcd1)
(br 147
(k 6 10 0x9ea8e448a523cb98c5176a49431414cc515152ec6294114a58445462ab64cc58aa622a688629491465a4b08999434f539)
(br 162
(k 9 20 0x2924b91509716221c525155a53b0751b4315230c553426c8a8bf10e4889c93716260539181284409b912355c4e57121c4e5612a24b468839460d511a65f46056921d2908913945468894ab62a2a693622aa485c49d25213d2c432e2fa5251c628bb48c3989b0a5a52448929295f45e4a8a9a13a1623b89f1a28ab3e22a2c49e9511a20c528d492b62729194d4ecb902e4b113d71cba95732e6288b1752747296152c8716b61c21cd31c75f450c15a58858b026748719d27c675535a49b92d0ad24a0b149487504a480e6588de0eea084b1292de504631561622ec9f09f5242c4ad9524d82347290e116394a102e462aa22849c96121c6109190e1513147108758421ca127c22a919220e21bc6994b4a43b93321c9693709490e9c96203b90e4684cc8722a4f49c94d1691a648d2927c370c50b4a96544a3a4a5843154d50409f1422b82b8a154ca096721c5053317e25822d292c233aa89491695f472856a822a2968e62520728699422ba5250cb3aa65f4a689eb5a14b4a5411291724f44a4b151c2c51517d9f08d1760ad5055b15b2c48a94727a9d94a24a234b08a988722a9c9490a524611a4486922a0891649f0a98ae1a49b94d09f244c528c5240e291a529e84884e53d28445549624314a688909b161534b49462ba4a5235044f4a489e9512b64cca397154ccd8918b4aa69482eca16245842ed2515aa097e3443142942044f8ba98a4f413e219729183b88113e10ab4912948a193529a315872c22aeaa9331a62729b92d03aaaa49460cc52d2a08d12c4af)
(k 8 16 0x15548c628bb15e0af0a35a4d12463060ab2bcb110e2446443152322a5c82ed1518a584b7ace9c88aa9a22a4b55b13d13d2244dcc5176112314aa94d2e44f4875241495a4ad8822855d2a22b4689492fa4e4928d227a0a6ad8d12924949c922162a6a829d89e929043a526289497225254cadb021a49293b10e1724f99f26627657b0a4544556929a9c88d0b894327ca9a922d218a2ba225373222fa508ad4ec5a9790c55244f525504a51412d215d5a49c92d13d16231eb093915d17660d372a65782d452aba4e4ab92218a5c858a2a05f2bcd115527a505494ec25d295b42ec24a2d244aea3449c84e9155242eaa096205da9a56ca512e2928a8813153b1064cc0de162398631a628d3b17e5781554553b27a9c947153534ad9330a3524408579a24a4b90c393d14d2722248a946286ab84baf69d9295b49b))))
(k 8 20 0x12c3d8918c62464fa9e29ea995e4dc5581ec5589f2bca993724a9d94529a21c2242ac29cd14fc224870c55849b840aa62c2c28584d148c5246ca9a8e85793b4a41d4b594d2a64ec14e9da8e4a43b93710e4d89483154548ca50e509d843a7e294a694b5245e443a522c51d2464dc3b88b13e5c8929691255949e92d2e25043125053f5848e8870f64d4528a4a9a9381232e54f594559412e25344397d1532d25345a44389f16248cb908f3151d11d0b3a3a448c527e204ad85391e53491a76246b78a4a6e26c52854c585692245194b2fa4dca093f26650c438a529a27d270b94a5210578b4a76242a7a8e0bf54d2709d29c6c8a4a6a11d17268a462769c93711d4a515))
(br 139
(br 142
(k 7 11 0x1611362c4a895d29217ea096152c6c8a3055a86286a5aa24b93b17d2da5d5912964dc11258b1694a7e1732869f84b8b130a94858ad22ed7909c9625054709f9574a4a084a5413225254b029a52b085cd4b2d2a88519b24eca5)
(br 147
(k 7 13 0x56454d2127627658ab6292689390b10c54f49ca7e2ce5e4a195327ea08ad8d127e505771531561569d94717715956d4b29413e30ea993b32a908a10b4ae6b8824d551722ea5d93b2e64fd7d1213443442d29089151ca52e2908bab3eb98a197e59c51d5954c2f450ca396717ea98ab2e2be94550515)
(k 9 21 0x27a13a27a51c50cc5a5213e578068ee58894894aae408468bb10a274911512f42f4948b118b102b898a918a8855d235c56909ca6e252b484f84b047a7262c5f1292f414c8748c4a54b29417a9ca2a0b152ca39532d25c48aab60c596235a8aa862866282aa8a8c550c5555b54d2114b524242545433445c417557d434a4ac95b0b9544b098916913d4e4a88d92c46882ca82544b15a49fa522e4a398718b5c45257d097204525551a24b4a0aa631e13f2b6af9472948a858aaa5049112915b2eea893712962cc48a8ae25840a950461143316948ae9912a2584a09622ba50828ec5b1eb894a2521625c4a5081544ac9411b248a460b14e46c8d48b89912fac58bb4a4a89bb2f65bca386cab65042c46449cb162ecad9612a2624b8855d6117ea088a93d4dc6ca46344af0872c250414921ca52724f5870a38b121cac9610bd505750970bb8aa5043393d27213ea394a172505230dc5046ca5aa5a8a05d529294a08a984b8a52e4294835642a4931515cd4b27e4544a4a884bae21690b694a11972244244970772922ad15043176abab230651d7315b175514a8a962a256c949154dca0a864d815e26d412ec2e5390518ca2f49b8b98ad1125640eea999311ea485697aa084f94215e62c115392c4272589a21a25ca2a29215b1264d8b395b21c56cb108716257a8222a9b8439022925c98a52c0a552ca1a72312918c59395c4454d126ea385cd7112214a52c0c247a92344a1854c9695b294b482b652a5a585955c4292292b7a2a488b4aae4dd4136e0ab98aa0891b1650c9bb522e49a855d41564a3a7a14611e2e4b1066c9b1225d83794a52c524ab1620a323caf2242e4c50c54fc04556cc51561cc970411561731a261d531562d25291e18a1123149b0bb2bd37023caf5a45d8c52926649f9728a820847a2a28e2a63289b8e62aca51154fc1145298a25c934853b)))
(k 8 21 0x4d54f63ca98be0ab306ac94f2e4d114f2f4af83b8a221c564a39a22fc5ea4659c90868aee4f52312329ca38bd242a78872963d927049d5b15613949c359670ee5c893893ad24d8558bd2449985585c84ea385ca46689120d12a610216487173286ab94714f4d42fcbd48cb392747410e5894114250c9a87315652821c2a26c93357c5f8bd4749094725c18c55a6e1461021942a4a895f266a297d4749a9531369f8a78d30a717a5dcb79670ab0af29c56c7723aaf8488de4484728e9d813693851c912da5a55313b27a17aa39432a25c97d2de24224ea0aae2a2484b4831a822829393b53c2a6a0a466895945457c3d82be8ea86528ada464dd29)))))))
(br 104
(br 94
(k 9 20 0x56cb4aa612d5ac9094949c0965f8d32e42242aaa6ac24ec9fa8e153292a3a2a2764556f08e8f69a8a782fcb12e421c670b95bc53a4626a0b94eca49432f2969412464557d1391272e4cd05d58717516a1cc40a8e488a725a0a98912ea4e97e15c4087349c1125a85f8b512a555150894ac8f102489691a64b56715316a4e51d09a94709327e51c9a96f2faba90e0794d46995f2442451d2ac51c21c51d2723a29259d151274d4bf1a65c82455316a4ad230b90a32fc5a8aa896a3a2d448d352ac4b44b49195526a1cd4723c2aca702e4795349fa4e9082f96724e0b127c4897229c4499a98804490e50c9d554554a314e5f8b295528421c2e421c6d2fc698a10ad1cd2d0aa97e5a85c86716a4ecbe89116310e5f88b9a65a4ab019c4c48767cbf30655c53a4614e28ccd47c34c59c51cb91024485fa4e172bb94123a030912439410aaae213a2e57d0b94749c85cad226a51d412fc2ce93a5a2be5552113512669a6208914129248a4e2a6be9392d22e51515f2ae53cb49470b117e5c8a3a6291811a559622ca4091511266a4a102262262a99422925a97904e4812841cc4396aa0821d5f2e6272488892742d443843902918d30d32465c81265043b9221649c857c7f12a9587527424d1714929c274652fd13)
(br 88
(br 152
(k 9 20 0x19c0c64d8c71e40d2a08550d90d94b5250d91d431c4789d4544e5551395341e5352840f249d712e44844d49d1023342046f11326a2e26691d31c5ca462d219924e5b49592a5784988107921c8e8338d904724e0922a46ca8e5792aa08b907b23a49c5752b1f419c2385f0e627c7f11d0b91b22a48e8c714e4a89c8fe0ce1b24e49d4952d0490f23644d4b922a56824e0a86f26c408a3081284cd2ac1265048912708ea82af9770871eca38e6226918918b98b795ea384487921c10499ace2428e828a4e478a704d90e4cc209361f44089511e48c0864a88f2bc6701f5672a51d0670ea938439121364746694e5589f8a8855ab21244eca91231a49ca3a15357c91a4e334c70b49391443d82915609307d13648c4b063256338a204726c7b1e49d09fa822ac348792e24d44e969454b50410a08fe24c9c87d2741b414327571504998ea4b45544a9355340ee3184e9470511714548f8c60c648d2714f1ec8f2bc11ea387b2661b444abe0c62541143322a1ec4983193602cab21c8b68f20f2a093503ca824d569139246959151b24e90e0f60fe05351c872741242bca91b21842564d81390e4e8ea0f21ec5549aa564547d03a9155c4a687d1b2224210a90bc2e24d5471351331d49b0f4ab028e3a9562242244a86f23c6708f1dc2b2aa8478932d47d0591874e4448d921d1d14e0954b4565550b69762da5551d06a1441e444a824549587b21c1d41f51d2563485651d06d1e43488915229c5f31c5449f8750c72722729f9232de57c870f62bc49c9b23e29d1309285926a4549d005499aaa2e24d56907a10e1ed2d12d534bb05e4a8938aa91521c9b0af13a454851565c97e17126a5585f8872e4d3)
(k 9 25 0xa1aaa4d45553913a31c449612a64389c95e1a42d4a92aa26a5c94f27a33523053455d3f4e4b3a3a2a21ecb92d2968aa8225514b42e4a88cd48d5915919a4ec0aa9a8750de9c8850f25d45785c8cd24e4ecba95609fa3a2853910a968be17e13f5f52d15548c6d1b21534b493a421762aa9d93914d4f45c9a619a2760d2276ad895224335555048e85542249997ea38b5040aa60f64e85a98e08d254b95ac53ca092d5f54d1272764b41a4ca955266a0810e1ccab13abea3a24e2fcb91a69f84ed5b4d429e55c5a90e29e55ca38b5474238cd16119a5389a96311d2d4c748d2b0578ba2e4499890cd71422875096ab2ca89cafa0699122acaf2aa1592246984e52d26d3b15a1566692707b0b25cab611209d8f6ad8cd2fa9caee2829a91d0cd15f31c3a95329e27447850d1d23e14e5f9410bf51ca790e1569e84d4870a797eb88ab06993a2ac34c5a83d97ea9a3a4f4af031d9f23a555510274578f627d712da2ac9a8d9564b90c395f11e29c8723e10eab8cd60d234940cd2d45092117e9281725fa9a5049eaaa3644ec9591d4e453c9388e972335234542742be2fd4304d912b386b5040a731c8907d2b22e4274b52542b25a88a16a2a8851a107b47457a6a07f2d47904a972274bf24a9689f8409391ec2d4639125084fcc723a8a85789c96a12630612a8e90e49c475a70bf0f20f2ac8a95c424c5f8209421e46908d1b4c70474a08bf21c49d8f4e42b55913e57c9d0872e52314d34d13))
(k 9 20 0x55451d270495651b26682569892d22e409362623484395e081494578cd4ec4c45a8aca4a59449498912256a685aa469391512329a4fc48c668c6ab2989151d4564495234f54112747c0b3a829395d2a218d505592469884ea7e13148d1f1313344c466a562463345652523413a4a8c713b234348a719a3d8958a195928e49c5bcac94325620d412a219aaa849c791242ea3c8ae48c2c2938938f2124af0289232ce9391f1a53113124634d4d17f2ce47c9d9332864f4699234fc7509fa6248c0af16aa0a6249c9dad28aa6a1472042fd2317d17e51c5ca7e27e5f56708916a1223e8ad0891843fa424d41a42e52126a525150a8b2a1f4968beb0a0a91d433aaa92a50c1d4b55649a8be9333265ed2b31661547040a5a544ac97106f575870c729c57d7705d1411411a42e48167453a7e4d5751350a95541fd2d12331d2116314e6684549a83f9021d5470b93342d52d0d24fd674c41541fc28d7d05d08728cc72a6585470872c6918a49024d48d0b3a92334a68234a194d0eaaa97e58417e9f9435646c83129f9121a4ac94d5449c8204339594fc2fc7b1120fe9884095a968364752a24d45dc564cb84ab1667d632fc1d4acb063352313b34d1f1550aba860c747d392662c22fc95abe28c2c68fa6205fb3aa9a8e9197513559c48d411a6262364cd4951d)))
(br 114
(k 7 18 0x52943024d4b0b94cca985c8a54ad1d0911ec438294a947c5088ea4244c2b62862c29fa265051928a2d29d9291194742321464092e53452829a4ba264ccad840a5649444d1914b4a52d0735dc8e9532564ec8988ea7e4b89f97e0a344d4d14b2946f02d29c92b2ca2b8b2a5a256a992e56c4653f2425085284652b29629a8992e09744c9291948487044a662762852b2acb945cbd)
(br 94
(br 139
(br 140
(br 88
(k 9 22 0x1ac50b6e5a48f84385f3065cc298912b609149c930a3a864ac7322449c51d4b12950d3f26624e5a47b017c9d9371593a218a7e27c3d85a85fb6e4492205f24409150d595dc4fb0667450c188a592906d03517c93a8616a17c47cce95699a7e09da8a4a42b252c4fb3a55a7e518d30f643862ca6836a96438895a51d11f07909d13e19c2892624e24cab1a64885d0951bcb304a54b2429382ca7660cc88515272a22fe9d94756449d410314b315a4898333a24eb486399d2d22b4c19451a56548c126468a1046a66474aca7e15954448a6e0d627249a9a0b350416a8eaa236eacac22b2918498bc96648cbb0573142b24398e08915c9195f256554998a69666256f0d09664749185998a306438488a14cd6544c5944cc6284cc91544d09694ac6a4242a6922a384f84854710ab296908414d51c91634314a893308f16129a938a8a26489455540da314912be2424898a57cb498f28ab284cc9f51c122b29334ac54492b5a0de1e5a14e4244aa848a8e1a60793144289daaa24ea38545834ad2312b56cb48b35943d13b25651cad84ad3b24a684b4aca062a9a48a8a44d950b0859a9a51c9162428a5b5472569483d86f1332ac28c56cab06f0f691a8e2aa22c9f045a8e44cbf56421c2cac8a7648448d832e62cc2cc4ad4d1cc59452d455dc2849db1213a9985a5230b34cd2714724e4ad2909d12213f244ab1661e44fab22ca698ce1334fc156a2855a465946d1232ca28891a521220f2438488952ac4f9125684e8a30892ac2ac7b13b1561ec95044aa29284948d252564559663151d2e4286c38d31664cccd)
(k 9 23 0x14b08b2766b92b02049b9ae5094d2461ccbb10e2724ac5d9224749383d8508508e623cb312648cc2a260b512e59459a2648c6ba66176ad85da8e0b52452905154b14b122949ad17650893a7660c17d0974e45da6648ca6942899590a135c8f91d27402fa47aa250a264886393f2d65349592344c164bb9434ec3d99f03d93f52c52c8949ca121cc8826618e23c99b2a6ac2462592250a2656ca5b0611e31c9ba425648e8d716662828c52c478ab49c5f9220c5244692261e49689d2a4668949611510ab159484484489528f90a23e3289fa4a2a20f648921254254949212cc1949f08f83d92a604b29510aa4949113328428c5f91312c096b08ae1224f827d454a41948f8851c49d08e92a13a09729ab29462cc2a2ac93e4888e8bb8b309721ca39220872449f07b1754b05704889f48cc495b27ea594d12a5083d85952720cc49590915dc4391d2042442cd8104b8ae1a4ac823c5127d5123a89849cad933594ca8b2a762ca898b297f56521314b9))
(br 107
(k 4 8 0x4ecbb2ccbc92727250893a2a5a521)
(br 137
(k 8 22 0xad0570aa9492246388f1664744788714a2ec8916a28d610b92453947c2eca108f9423a89b80d316f204972461a5510e247d392e4514272b99652e4a6942628629520ac972172288713422a4c081a4b9285391022ec9d11f1422a26284e97e998930628d34e4498bb04789c91d0ae21cbf2e51f26611d13e5c9332cc5a96216261c54c4ccb10bf04a91212d1f2b43d85fa3a27d3f14a13f2e4508d331425462949272594348aaa3ea684a8588588e62453f166498598569a65d85085caa22ca58a4690831c2aa5895a4742c533484958698919625d8639332a22c4a296124a9c89d0c72a541)
(k 9 19 0x17750ca6862a462929da7254c4e57f03d92a5d84b4284bb2949ca4251c4eca92aa4744385691d276484b09552c415a2fd210895549a94523a07b2a223a5945114a1223891211240844a429c8a1048d594e469afa4494d044ab2545550aa8ae2723d88d4b41129ca8a4d434d1d58425a8e8c515a4d45945a4ab11a6949aab22a2315454a42b2246b09330bf484890bf5148ea2a24634c9d8a10d3544aa8bf09197e2b448cab1514cc2b4d30912cc5e4a34e4366ac856b3e2b2c58554ad1423156d0d34ed212c411d2fc22a2b91d2d24ec6992d29648c34c7b5853914523a948454870ce1ec949624e97223e2fc5d8c50b2ada21cb496218a2244aa3a2a4069a522c448d3951462b3e27222a4cc9494713928ea893a1a6554b11511a66290e094b663984490e45462a3a1a6454ad947183544a48a894928d3b2e42c4aa99a49d2b0574a3a421529c89fa3a5288708716a5885f8b118a246142a8a8e1511e4adb564fc50d1d12b4dc4ec4ec969813145893517e3124ed152525443142468f91518a4b8459621625595105452331458969156968589512462464194b2fd590b10bf47c62943475390aaa3a5649da922b22b425a448b32768f89f2a24e459515159315212e416208a9624fd435552114b2ec484c549c1129487933525))))
(br 84
(k 7 20 0x2e42764ad1926a4e458a6654d1324e14ea38ab2461220851fd311022344b8911123143d8b8a32918989565c84b42e5192fc5284f1192ac9d855a922322aca4946246898628910a35a4988a54e561123033912488c52c413f464a992249a3e25a315214742768e8244b08b906b50c5292b2a61725f85594633424cb14751f13e48d29)
(br 137
(k 7 15 0x544ac91a8a8bf262275231994cc1ec439592a66445c52d47ca4811f5448d046a2a2c232b222c29683298a9184552354c99a7212a2d40b225a44849a2a5a8449390c748c3497e4cd310439124ec8d08d08fa3e2755522a484bf0b61ac554bc84aa4a4dc8a91a919725885c49110205654518e9f96b08727695aa25885ca668ca3a048c8d1354cc2c2465512662324883f88aa669892e022c7f48c9da2a1949992d484589728e93e09f57ca1)
(k 9 25 0xae126558bb12e1ec5995f2d612a2ac051c8949459a521c44a955089137126488591291c406d52c4e90e4cc3997e0871a44487326e4b4ab19a98a3e0254b50a217c9b8c715a4e41bc590408ce244459123351f4c4a0a46314b10c549c0f6252262ac825c8910a1294b56512b5544dd155ac9a89894a272112329552622965692b14a9d95616152c0b154d2d16915615696a964dd3113f1569c8b1855a6e9d896a86a386284baa626e3385748915353c24a6556914a5e4ba8aaae25f8b49794d42fc2948710618e4486f15661c9bb220c75552d4c42c2568c18ca17e116049254234912fcb1046962568448ca3155d15d2cd39089046a4a5b4b12b2272a895529e9f82d25d49dac264425cc74c4a2a5691a3e1624f97235c90a3a0558a1821d5115528a594958c712e449710914fd231461ec1fc28c650d64fc4a95613f48cb293a0ae9222054b081564c52e4093972a5a7e614a18c74ec49a3e28e11a2d4538b0aae4dc5585592634c17255d2352c9984ed772862529385aab255c2d4a726e08d21c234b913a2a22eea28b92ac5155704b4dd234fc48cd184688722c5596b05f93b21cb58628a32c65c92905aa525b4aaa969f85852350c66a8e26e48c9d8a72cc06d112a18aa93b1560f64a88518a12a5a9434fc870871cc2fcb931c58c5594533663cc89832ee58c871933062d6c8a769f8d315150c4ecb313f27663af60b90b92ac3da8e156938a709531c9d12a2245f83b0ae5ac3985f97205f584b19561460cc298731632fcc704b4a41c4810558be18a448de2762ac585232d4874ac18a6381d4ab49c5385c8bf13f2ac1644a8c516a6389492b5ac1562d53f4ec875c51f12927cb102240fe55aca8f89d18a27cb95251d2428c81932cc29ea985e5534c49307b09329ea9ab61a4262a5a8e4552112116d52415aada525dd4347c4844e95627ca1))))
(k 7 22 0x20c2b93718a2b8330d21ec28d5323a27a928a736493850815cc545c9d91d47c4ed310872b4090aa65093515e2cc56a3e948ab2944684f5171172cc9a94725218a8a8cba3a31c538ab1374845693124e44c9f0d93348c8b5))))))))))
(br 118
(br 105
(br 139
(br 141
(br 98
(k 8 19 0x4f8b098514b484c916f5cc2424cb420e2aa84f8a30d62de439221224b89513e2ec498830da1f4348af1511295841c4a115a48b0a24225e508f2528b10b316227c4b912057a6e5558509f23a4b877256d7828aa898d1464b815c7910a2d42d86b15e2ac5188728425c990af09921c448a32cc2544383c84b94621c932442cc57962bb82b85693e13e5d85d94a091554b114610e3162593b2a69984389714a559820244710faaa8851125f49f1551dc1dc1f43baaa224958760fa57c90895a5e2b824d432de43812c64aaa5582c53b4dd31)
(br 152
(k 8 16 0x79142272588588589761625297d1562f57f12f1765a83c8b514a3057105a9912c4608bb26667d2b12f2fe0e2ca9a518325650d350d59364a4b0a8a648998b5021c571825a89313e9e8598fa0fa0b54f49510e1a4c90b528c50936294c18432a64d8fa4d45a82f03eb523b83e8bbaba5bca696526a9e84084925424c3e8c8aa20fa648950929585192b29a5146454f2849d962aa8558b112f29e4a85d9624cb5210262453cc949c6a47709f14510a5899d02a9624aa7a27a0a21dc59915264508ae30a5549e9455842ec3e8ae9350fa514c92f42deaa91510a5c45d96a1420812ed4502b8fa9a8b53044a4890b516210e6094ab48b394f2ee136126d58309ab21c5796214f4858514d25e5dd3b12f584162255913061823e97717a3b859d3922537)
(k 9 17 0xa98a32d2256a7a52484a293723a23a5144a992192bf84396a16612e2862725bd4f0a65999212a1f432a2a10e284194b30de1dca685f2d43624acb12b260494824ae212a3e850922264b094a10e27c2b982aa817a94a564486749f053ca548459a3a54c1bc598484934dc4f9334bc12650a561332545da86166284a305089f294454b104e0b12945086a2c2a68124791224b84a8bb2cc284454b128c2a6998bb305551552421f42aa9b9420a32848a9712a29589b9022d22f44c955166488599621774dc50a9a1762cc488ab126a18a794312b28465d372256d2b4156648bb15e29a58828d611392c44f933254910571cc5d85f15e5984888917625c710b10e2528515393040432cc2887909529410ab4912588a5a4225c2c4aa9221462cc4d8aa8a525c5582b90e608952d25145daa2684579910b32f42cc3c96212a2f42cd910da2c4910b348426c55982648fa09790e15c579661dc2f8598891b465cc1176294b507d07d2aa0f24c81bcb4a865894a0ae5982cc991125781f5691dc0c21cc47112122598a88fa23a9092e10a27299858ade1622425297627cc12b53d)))
(br 85
(br 143
(k 7 16 0xcd9bb3564545dd530e626cc583584892a1e4519871d422ad48b12422494b048a961469589b242be8a191d042b3e52c4f4ec1465693110213154c8e92231415c535531364ecc904915328c9d9822969092e07909128c3189512c58943048aee4542449730e1225183ea862f92115707d50d8b09b52c9f0368ae474488aa885262648518952d45284a98a18a4b95e0b55bc27abea964acd7)
(br 183
(k 8 19 0xb54dc4897b26a4b49b9515acc489b96a26a488b29614b4584a6af63363946b8da1512d45257d4e4644b89611caa2a962725ecb995525aaf85553555c29ecd89baee3464fa524c49389889899210c2329c92215c25cad1ca9d81124f5310951d22952d050a5a3a86b98a0770f61c5312c44c5290bc1551744a5972765cd3d296464579491422622844f4c91e44c46495527a1ec5693b232588b49d209f53449d6b35c570731310988f26b8ee13c23858a2a1442f8a50648f24b89124d5303b89710e2853116112a294438a10570949885b16a10e48aee0a15dc9f05f05f574b102c47115d162648bd18a9897f2ea192b08a114a36857c4c8a11ca2fa9ea621774c42c929314568a50871ae3147496a4489884c436a924489514a10e508991311625a9751d28a87485a90e10e589533052b)
(k 9 21 0x2d62863d8448b32c42945996912e5ed1d053c410cacd89c91204c4b9370651d22244c53d08912e2289604b4c4770bbad66baa617b24ebb8d198b2aaab89ca9e8cb56359732564ec0d72bc7493d232968aea7a27a9493b67ca28578574e464c5793b0e915dcf0524a694522ac992967dc33560af4dd8754c2762bae602fecf84f64c6b1ae27c0f45295e70ccd9ab276a9a9e13729454c9c9375345346d02ba9a9d89b9824557b14d49c5748e89ba7226e2ee9c8d627a9489ea4e2928aad61452924dd151d23052b65c294a983b9534c4b29211d22842ca1c4908ee131224908914ec3a8a11141591e4748ae8a84c815c731ca4544d8da245890772423a42b8be2a6256262648e515a3989893617a8a86627a1122ca9597a394244ad2423a42629598a2a65292e121153324970c92429d94322a3a450a3a1312d4224910771f4b1096aa62622a65ac51a8653d272566b84e53b3124a4af89d9620ae2c5430b126e14251498915594b09294ac61caf92726e25cb4827a864ed1d21c9302243d8a10895a41ec7294a1662045092114a2286b8b32c453c58a2ad59611ac9582f13e089182a986096228c4889bad20912246b06b8ae27ca696112a1ac74a2a1ca528cf8572cc16a368a128a2725347485aaa28a8a3122129555690572945989c982bb82b8a692d24e4acb51465a4a2aca0c92bc2b89b0de3042c4d71371395149f06c15c54d51166142a285a9623044f89bad22442f65d4b)))
(br 64
(br 148
(k 6 12 0x2c22449c8c915e1222f4324a114a5987111230472852aaa324998bf3042c8a114d0bb4745bc9c94b55472ac22c2284890892aab68a985792a5995a09992a12a5e9925c49595514a39531)
(br 155
(k 8 18 0x1421b44f454ca89715544a88ea3215eb094a2724482244e4572d421c670b15545d8a993e598348890e626c224af0af1624186310a1ec4f97e2449094d2942d45554d1dc0f6579665689985a85892a5d8890e62149c8bb92f26450a62122748971610b522426cb1122284988285771629597a12e2c425ca10772545dc8e8a20ee5e8438af2d416b21c4844b2a69991f0d61322d4aa8b115c27c4b976162319662b4c905d97e21c3b9530bf0ee244b104dafa1147b02d4a54c4648e214a318959551942d4891d213321c4889b27c1763b89f2b4c1)
(br 176
(k 8 24 0x22415e5085f8892b44a94a21c284930b307a1122b94b14650c4e5530ea2a635843a662de5d9665a835cb314421ca10f610e474958951462562ed2f0572fc3d94a4c83d8a30ad2944cc8729a5e8578d709921c35c8912627c2d4aa850a3a2244f94a0992d4339451421322943d86d20c4f8bd1aea6ad22564e4970a509c8bb0661dc5796a21c0b25a8550da256528710712ec428ae4c8690891ec0b25a9262565089f4c41942949505d94a5689f24407a14a328bd0bf2143a8b52b410e27c712aa28c2a96916a2f5310752642d448489524c112117e748e509f16a2761554ec8c896184a194b2d21ae4753d2a6598a595e04925c214b32842f45a8be1661668c84395e2f46d09b304132484b312a242268932b4c9)
(k 9 24 0x2ccb117aa482d4711465a45e84f9555d47294a1922ea5886507d4e4428714f42244f52d2d22d464955304a68a1850cbb2842ec7d12e5bc5bd572722d257d6b0a5286448c495f0b11f42c56514d2844e4894cc50cd29394bd3105291254490899aaa2d254490a7a038962aa9212f225e1954909e936648b5304b682149f16229418ca3276244b314f534177554c14acad04ed45171294ad30225cb294d2a24e49684f85287b16614a5193e14a4d8d72b43687d2c44c8a697a1dc968b512e162256b585a94a6045e8a12254900b6a48852b4b112e28cc109c94d5549692a04bb022d5771622aa5688907d2ce35ca18a58892f2524aba3e5454d1811221125892d2cc0891bc9b12e27c4cca33053d0950af13616635d512c4254a894a2645342bd51151294a10bd1ca1249713929a44825cb30d6488959332fe5ac35d3911f1ae2ccaaaea60c72848933325710bb94a2f44b9691cac0a3213614a579d20f6224224518931221662c96a2943e84acb1176508599790ce5342569e8ee35cbd06b90a57caa89b16a0ee5d8a111238828d5525a1645a87711260812218cb3254588af0be3044bc591421b45542a8951f4c9057a66748e54c553))))
(br 148
(k 9 20 0x4c4554a10891421841e4ad1ca32454cc10a52629586e0c917e4bcad1674c40dc890ad15528464ada9984285698222c5d8608bd26c5986295e2d8b68c51824f4648e54840992b4508b621c0dca51260b60b6284c112e648b4ae60665152b04995a2866484ba560ba60aae2e2544b0a960952b44c8871ca4c4648bb1661766092219228450d3d1ca908e614f314aa85ad4f514a882b49517b314979554dc2ee325611829e8aa9350a54841e57112a127294af8c13147283c8a12f4254628ad0ee64a8627a182aa85693e1ec27cb30a21e4910a992f6142457729458489069121294c131427d3910e2725e8e50970b31824f85695e6484a842ac22ec554c52854b09128a15a2e228a5094a3945f85097a264254c95dc3145096f176608bb8a118244824ca50e6515150a121d2b17113d324aa92b17e30472a622d222415aaaa86143614b3062a86b68b0b422aa8a85085090e5b462a5616731472a62998921322f49e8518ae897a422144aac21e424c9112114a598908499212847b1351352849f0910912953d1210ee2443d961304584bd2b47285095508709127c9532421c2cca989119256850a2a29a14259850a2a9985097a10e4552b5b43048914f0a329ea593331632628caf0568b09334b4ae83d10e28a57479614a513d4ac0a528c43922256146439420972847b1922c250c9c8712241ac43966bb89a95d0821535753d09e1744ac22a5e26a4c850d71484c131465)
(br 57
(k 8 18 0x3065dc61d8b1390bb5dc3d8bd52c10ebbade0a597ebb92127a57ca6af614b2f62945714b2423a43d8d22965eb5a296b98348a518295861d2b08750c5da5e3264f4978568f6324a5a760923265a8508ad50c4892b1d23251d05e55747c057294ad137182248915e4a686d2f4971060de598d70ee09b166378a11222943b97608a1c44886d29a2ec7292626230450883077534388d7176112528b32d42d42944b8f24c4264891d25785a8af0da2841bcb30368ae3942849325c1769798264aa614d2d44c4909121e45d809e6095a2d45d86082fd7f2b4a105a8c127abb8795541a45855910e8e94a0bb2b44392239413d2243d86926c224a509e9821e4ad0c1524a88728958e52964b9425e8598af06328454d550a115e3481a56f1265691d32545)
(br 50
(br 162
(k 8 22 0x16916b2728a962244729122945e85e8b59211394f41f4632242f4bb14a6094d16b09f2f4244b51cab082c4b8890b2e534895b44e45e9921caaa8958a30c10bd2ec4acb535221549161256b685284f982aa821c42a9228cc49620a9a2aa495d12e5851d08510e648e528414a5f8999460d297afe294a58a31ca47425d5506929a4989995f23a2bd891495641ec42ac250827c4294224c4114b4840a520c458853043c8931c41c452a7a0a3294910608fa1460f24f90622a42827ca54f4304910852422449318f26eb694d04293e599621822aa5ac9b324ad07109e5dc25c9f0631e427c87171050a5612e389435dc9092612129489121099946266439770d64896614a5e84399229609e5698910a3269c8a9abe1663d859912588484a510e5bc42899a7208728c6449f2c4294bb304c5)
(k 9 19 0x21c2865a98960c9e97d25e474afad2b5850d7712e62cb794f1362bd731c312d2a24f5b14ac5bc61d2b1ab50cc18535390e95a48e8c3a2ab5b1a0af5241d2c6aba4e55306ad4315345454d7361c9685cd6115d4bd2b67c08258a7614a4744b9151530c126a368a9b0a292a1824a2ab4862a5613d3142bcb315a1dc2ec2191f30427c972442bc2bc2548aad2a98a190e182958b608a94a5f8af1222724ac9d94310a2d23491d22a4396ac9861c448c150c4b85ac9e94f5753b48417e50ca50a554c244484c11535ac4754357450d4d10a162b78890c14e415a4f8bf10e19116d5545427a6288aaaa3052b5ec2449a91527a67c2448a86d17a325691610911355a42722a5355517b4e42ed2b069136294338aa95e17e2bd7725e0d62e2b593b06b60c870a51362bd3d12b176a996a2e262497a42a58254b30ee4545281223043711603c942588c915a304670411ec9f04e13c484284bf15c484588ee4d82f49b25c29a588509611128a8a51154745a8c5192578628608c91893149f22a16b614aa94d14d454b10b494d0d43b89f1a45651d21d33))
(k 9 20 0xb10692b46485554b2945e8a58da276c680eeaa95a5c450aaa608bd192b493952c25852cb5b669e858b86296cf870d6f4ad450bf09590e1a81f0b31775bc52a7a2965784389654c132a58ee5a8598305772a2a28b78b56842965086d4542d4a1b3e6340e0aaaa5ad65d4979435a498b5635615ea99431430af2b2a988fa96b485689e9765c495a761690931dd432d652c4753d0da0a10c52b51428410ebb92b264528670c94740ce2142790e2ec2a88b1691a43b96254c54caf2d59302d5532bc439732de12c4d92b16c2bc0bb29658b269d95f4841dc1361dc1dc294b52ec3a91d4ec2865f896279b7030a761b822cb586e4f823a9db2e6ac8718d043aaaa59395bc136a59531554ec6705296218a272569120bb50d312bc52c628892c24f52b5ec13e3662248b16a5887b04f23a27cbf0bf25c2623c92112c1e4988bf24213613e4496210a3d95e2a62a62bcb11214744844fac20f6a185e8b512ca50b51311314546bc892c42249f095b5e5291d057ad65984c8a114a4b87491d1ec14a989491423a4c121d33)))))))
(br 151
(br 67
(br 99
(k 7 17 0x5e84ccc1314244930f2504488a88914749398a52852a3206a0ea5e8c12243049b17e050d272248325612c6b91d182294294912d427225d3309111d122628d756c454949821ac3f966132748e50a53642b6938a528a50c9991b041a723c8575c34844c452a5635c2cc52a3a1ae4751509ea4e5244ed312724ac8a8d75ac4c4d595b242664958a51514544ad1b13d4744acd7604b1)
(k 9 20 0x12e1ca3644d1211262fc6309e89a8e8a58c11ca528598e915d284959391b2324394b513316a5751922a22a6089e8e52f48f0972ee35c8e8e522a4f45701fcc55745f85999225c5a8b484b16a3562ccc50c54c4610832621a8b69b75a42d4e958c4ec31543475212720ad98a528244c516a8e87f1829585a8a18b53069882b93e4e48ea2a09cb2aa58294a10b1454bc8974ac4756913916a748418959390d4bd1928c84ed1d2569e8e54dc5dc2ba2b86b0fe18332eaeafe9093307326e8a8c29150a530a3049891515c3988a8748ca22a399490a1474474c56ac1cd7f1464cc4e48112c5842851518a16298ad23944e53d51493810a5d4a294264822a508c25e99524e0fe2f44d92b4f42f4a314a2626c8e50bba5614aa589c94b2cc28c8f08517a23d330a549c4acc13142f49c97e94861c5641f5732d2b38325675fd3d23a0a2ad264a9e0b31671829c91d4f45845987d53c66d9105e8c92843e81229e992304449662d58570416a3253d06489f4f4ad87d2cc58b3a30624cad93723ab68704528935845a8b111e9584f44f96624c528409621663e84498226eb6af21924f426c20c64926bd8bdafe2b64f85d32a5842849103f93e2cc5ab0a1922d4511870fe95a6214228c24e5aa72272bc85e94a27c17cc9064942588ac96616228a3208f4e4126144c90fa988ad93e14a8e85a84991e1fd2b04989f31abb9391394dc4f51d05292e24d2b06d49c571510ae985474b6a9e2564f85284b2d21853713b3242f4b09354e46146096926a2f427c5eafe1829c8c94f4653151b))
(br 55
(k 9 20 0x40936102394a50fa08b464598e6102968264a51628e8a089ca964b495a8a35612cb48e54840fa6492b0cf9925dd3107314a9e93b23a8d88f8958bd3142953d2622cc72a522baae61c1225e8891d23946c89319227c204bb0692cc54c54c653045684884a94a3a46c8c91664842948f05d30473161292394988909d20fa6c8930bb324448b30c111227c6498a182224488ad18a5ea8a026cbd1f4c91660fa608652c22244c4950bb1668c8a51150891223251f0fa0bd4f4c10755e4134b32b51b0710a517d1f164628c92f24995a29e3588f1360e5294518531369881ccad1ca448b30c5122224510c8ada1663153d2f21776154b0a518ab0ab215a4a88e8c90a547d2d4a49701f48a889304244ad17e3648c9322d44e48a83c92222abb88eac65884e456822a5239420855232a783ea7645424cb52c65e83c83c9462725a8b310218a498b10ad166364628bd0991265a89c88a95a4743c962c08608c523c514728c5166948d20571812d46c87911e1fc5e9322fc0409292cd5b0fe4c8c12b4484489263984a899890ab65698109746c3a92915d15a18a2545f9323648c8b51192c51d08c95a8a822d3b11e28c4643888e98a24458926958e5294c70598b0a4255c9912124c484bb11e514728248610f21129884c902252a897a14329654c992d47484a49716621447d3d12a4c42525697a11e5a859a326484f5452c42c4598e931cd7)
(br 79
(k 9 24 0x11b0892d63049b09b0f258c4597717c0bd4c51b11b5342257d1663e854d1f096a28988988d29483c9770632c4b194a1824844cc3093125618a4c4a30a50ec9ea5254c4083a88114f5345e8a79610c555c8f93d2ce948be0519262f8af862b0ea9a360930f632899043204a9b6625607d1323149691d57c95830aafa3694a9e132d98960814acc195b2962624ac4c54b4a44ac4b05d2b2176cd81a4ad14620c5e8f21321d428cbd0a51922f8fa0a52b49307d2551b5dc0b41b22f9020ad194a78371d42589917ab192e242478a596b1261824555312e61c2642b92912c11b0ae3f96b28661c4b07ebb809925d7705a2441f89626c270d995326ccf88b12e61ca782e0972ee0fa258ae6dc8f97b30612e22c4db3e61c0d2356b584c8fa2cc3a84656b2f45716b18c26c811fc47ac60ad25c22a5889713d304568b358c12c458b136e67cc394a2389593d0ae58875252254488792b60ec5d8a50a51ec2d88f54cc1819a3615367cc391f09eb56b585db060ae528ad85ea2a3047509e8ca1846358c1f42649b0c646c4b02845e9197049e8ca0ca629791d24c418d1b53c27a608bd0d202b91225c9929a2582b91f0965289e91b14d5a47d09111d1a4228552521940924b92a17a1f51508f294615dc374dc2f42451b17e2b46282f82fa360be4f48f2425d82f0adaa646456d3d15c5a4a58862a61465e86311b5349305711e3a46289765c2864f4608bb5a4182b4921236628628cda7aa08628c94c446d7d12152d290c5149102a994b27a99a4e090893225290da33e4c48aa8a2524b8514b128c25cb3185314194bd07923cd7)
(br 73
(k 9 26 0x15a0a25a87b4dc518b10bd146214a511ca789b0be2fc02942ecb567cd39736fd3732e4784b2ee59c3984ddbf2362ba3682569b91b1d259dbf4547f3b668c4585f26625246c56d3907f116ae8958c916a3953111e17e604b187326622c7294aab8ae15a0894e48e8a9976394648e927a17a294c51464782a65e91ecc89889b27a8da4e09e18a18a098164c52322494a1292b4348750c20c50f22494a508569222563684891209e264a310215a07b0f22494a1cc4883f87d0da154284911749c8508d606b244a32f4748e506b0e62b43c8bb0fa6489489e93b252568a30a151493894a662047497e4b89586b12a242ae8910c29586d2325a4939390b51229887b29a20c8a93212b1cc244a52f404898a4c94a8e85a97e13274849c454611f41fcb50309063c8939160d2096958aa2b68e82594a27249c529225886283146b24497095951282484b5106474388811224d83a8318bd244a31ca6381ec15d3128a5885f22a4a41245891215a6485898a2b654c9713615a5188f1692ecd7)
(k 9 23 0x2ae2b809e2542849b09b1941248b4dc5f8b31622040b34ed3711c7b0dbad6304a6aae514cb8cda524d8830298f65d8b31161623e86915c7f0c105706d0fa1ac3c9330925e8bf0572644642526480dd591e44a95a2fc730572ec1424cc6c8951d44d894a8a3285e8bb2043a456c731022ae52d370608912b48c97a11d4dc4554514547c8c8ea099ac20ec7530a2fc98a5223a2b45d85e8ae205791ca528f64b80568c923a4d88b1ec598ae295570c125c5f00a58f65d9421f45a8bf1662053716207b264598ae3f84714a17c518c646c01a4bb4ec8a85d97a3947b22a399632562244da6e0e5176364628f64b86305d95312e26c419154dcc10ae508324731325981ecc51825285296a28c8f01f8194bb03aa525089e8732b4971ec2f45f14600e6329763d8c154c2b89b0c52945344a96a28c8f0bb1462f46316246d2702cca7927122116464b14746c8971362fc2440fca508fb1a11f56c792321228e87f09125c990654542954d0ea27a9495a052a765692911e2cc4d9820fa2c41ccb31d2162628c123e2053904d8a512e568991621192724b8b12444797a3947b0732d4015ca523e9d9163043f94f1063d8ad8e52cc22cbf16a2f46314663825cad1660b0a424c86d28a2f4628ae23c518b507b2c42b45e92b31cd7)))))
(br 157
(br 61
(k 9 22 0xbdaaa5d458aba2f6a08a997b6042c2568e55bc54c2b4bda82162a282b4b7b4e3956950c4c4a0a726385bda746412115cc725ca5a3e1bc12e9e8b1232255770ee21c17a12a528b11822aaad8a5a9a1024a4478a6aea31c2bad28f859533162909432ee21c96ace53c2862aa9e858a923942c2baa3a2de56472a8a31a394aaa9a8f8bb14d28aa585754d4c49a812e5a4728b4a7a5bcac8c7a96b087947c5f96b4a431aa6a3254496872a4221d372ae15a2423a4c115e26ea68cd9562663a460aa60ba8e823e9095a2f4478c106515a1ccbb1a731c324af156138645691825884f4c51ca0944f557066292278c11292fc31eb59bf50c7494a18e15328228448aaa569210c72a68c8e51553241dc5780ba86628369210670e923ca514d31d8f0c717e3a49098204f15a52c5faaa0b1554b7a7a0aa748e51293242b66398a27a47cc16fc3f14105695725ca104498a4652117f4f4394810bb09098e5689b11e1dc7283c8c72f4990ad242608e901e91613522c9b8a110a3e89b15619cb101f5372664e43296215a63856a4212e628529563a4af15c294748488a1252648e517e18e5e82b93307d0914dca69392de0ae338c956cb10608ae4e4648912de5590e1432ec8f855464a6e56c6d16b0c91ca36ade2d23a5530b48ab1b4370c54a42ac568a50e92bc5ac9e8ab2fe47c9708f21c910a485298aad8af2322fc5548e9625bc5e84a8430ae2b69e8bf2b4554e931c6149e953296465575dd27)
(br 85
(k 9 21 0xa54743185f10c3bab6086b7862d6f5042bc478770fcc788711d04f2b4b78e52722b86096212e2242c8a50ea3945681b4c91ca4745689e31409732472ad650c62b424e4a49269382c5195355518a4a4a49432de57cbf89ca3a55c3796127a53d5326219205756c891620ba17528457062ab6a091d1322c4314ab8a11621ab421122c44f2a61290a99796849724211e27ab6284aaac250c0d42845a8914741e45097715c252a18a12c2245410c52ae23c5bd4354ca50bba7a50c13d214c408a4642baea56458a72162504949531535bcc14ac55c4887715a0c72be2febb9272b4479650b116f504c916124425d1d10ca9827a56955162cb92115c49d390c519227a10a304c911421c4896215c15c685210f21822ccb12b40b15dd4f4e44dc1f4974747f0648f221c4483253d5342944e489254224b10c94c413c64a4249a3618e15e4749888f254604938b326257d3d0b55dca58a69770de2c215a245551312ee3ca7a4741f45dc6f2549702b91d1220f22e92e29893a4218e5884f414c91192485412a64745883998e50c4787f4dd1f)
(br 73
(k 9 24 0x925694247c285192420e29e8439923942ec5e98a1630e64a89723e64a9a0ee3e89b1321d48e92b1ca2f44881e4972842c4bf1773a4628da12a3a4628bb0b116a21c728c52843244b8c5176ad89b14405d4f49088718a2ec4acbf0ad534971362d4464b10a98c92664b91f05d2444d8b156c748be13d2b412eba9455042b5532ca3a4484c51363941a42369387328421c911651422283caa624e0e695a422d24cc8d89696523293a825a85a44e4c7169574248b48ca5941d263a9a205272a65145ad330638ce8f89ea365891214248472846c9513910e26d6725a4ac55d212d42d49097e19d2722ed1b16757c21c3bade48446d571194ac31ca6a3e14d46caaa6e58a622321655645f94217e9885aa7a08a4a8368248f2628958c23940e6184bf2b41543084929a1125685686158472a4206d31428a448f2394711570ea09ea565e8ae27a8e84b9761a45685e97e0b217e50858c57224a996a39499020d211ca4643990e1e4142315750ca0bb2a649cc51c4450d22b491024246c575d4a694521c9988d891194194bf11d23246c4887129a6386394d15a2151f2c42429b9453a4a5)
(k 8 19 0x2422325885a8c749c1cc4ad5b15329499023ca549c5d92d3142c5310b1304141314294a08aca324e4bd090ab65bcb1098ade4e45bd5b2d42ba30a56cc5294728c916a1fd1d1412422c4c14ac4748ca662aa2c4628a1232ad88f2829b8b785e0a50bc730a096a18216a4d8972422bc2951d4dc19cb7ad22b8aa8c54a427a47a6614a1328e84e4c51123a4570992bc4acad9620992d44aca504485720c458c114a18cb12b6b786095b14a554b291d4ccc749c31c65c639620e6bb8349554dc2c44509b93d65caf97f2e2177294448ea2b865d37272594bf9272be17864b061314e42cc478a114a8c93d0cb8d2262204b125223cc95bc4dc26e4c89b96250c574744e4182a796f25c272aa93d28ab391928299a364384382cc2cd330c72c49487294a56c870971ca9595353c13d2628d87f0975dc8728215ca992d252b3840aae3791f))))
(br 85
(br 169
(br 143
(k 8 18 0x1924ba8212e4f4c114b2ee6949117513155c58c504608ae095aaebb9b315f58c2b47315e4ba7a0c75048e962d48a187535c27abb8bba9a35d7d0a190a27a5d4a58cbafa58418251b5271c6b92e11c52ca352d3d5f49593116d4a45f44914d13d29a322948ea4c5810972820b84a8571621388e8a085985f5753d162d48948beb026b8d488eab8de49c9b858d3d12b26218e9e851a960f24f4588ae69c4aca6a4e2f9371972ee4dc5352713d5d427a4aca35848eafa16158ca0820a4e6b815a6b8be4dd43027c9549c5181f4a31272446c92e1635846153d13d534c71272c66b8eadf8958a582f527255bf12b14129adf96228ca1)
(k 9 20 0x55c572be1789f1365aca7a522bc3e9432de474ad8932724b48c8399292be61c1bc9498753c5e47494115f2445dcd72a24b8949361f435c56c464bd25c5f0c52ae544c9a3a12907331c330c61bc4a46288a04892aad8b09432ae204a31d28e8ab8c715ca504a8894646294311d2946d0ab8ab94b4a49cade56c969494c42245a8a11623a5150e90a34a4c14ac0be11c4b88f12a4f85289e28c2ea4f8b60b14d52b03f13e6b836ad9bf31e0771d43986309109e174988be2843361389a86383b92a55c51896bb8b49ae1983f0565411223c83b946534638422ee25c50a3a03f0be6b863aee13c489624994b1770c11221dd5508caee565391390fc0eebb919474728c79ae358628ad05aab630498a7216c6fc6d0a567ca585a86b8ad2c4a5a9a2841e44c4b50b630a262369975342b41b1bf29a63b1a06e50d691b213e2c557052a8219255d190d70fa38823244a822c4ad141256a88c105a96918262a86137112464af296508a192b09a8fa35cb129698ad62ba4e1260be2bcb117b4f44a95f0d61bc1b85889a94d1dc2a22624d5a915ca597d4f43251923a2ee95aae2824f4ba94d23aa785141ad574f4264790c128c19248889254304a509b0fa164598ad92a568a7855d514f49889e9821125198a4b82f89c93111d17a9e848962a78bb9312ba4ad5715526c24457d392bcc706c8c52a227c9514122427ca10a30ae5688a88914f5b4b113528255460b221555051909f4c44ad4b49d1b))
(k 9 22 0x16f50d2927256c9892d23a5346084f92ea5943162090a86aba824c4ad9a709f282c389e8975dc2864f5412f626cbe9632ca6384aa3a4dd1f29e25213e59458a3e4842951d09091f0ea4749c98a2eab0852aaaa08a597f1714a4aa8c72724853106098a30a6a5312aa9a84b89098a1c12946095b2d22b65bcb9ab2a08aaa6a28258890a622aaa6a6e8dabe14a04f5311e457182017c9b47c9095131c31c142294891824c51b21c46d6f15b27a4e4b1a6ea0831d5b2525bd35062a366a49082de4fb522c2a0a5227aa884fafa282b292eaf9150648ad2a225461cc09a556c748a11376fc25d1f0ad14a2babe684c986d22a8ea56141141554555312fe484ab963296524a793d25a2369481f49f04b92146c5094b504236a0a6e2c51f01e4534dca493d29e594a598125a4a53557c30e324568770af47d5f26e35c8aa8608714a8d9570be1b48c9492c653ca184ba3e2cc8aa3a1ed8324e2524f450d212724c44995b2ae2625bc5bc4986b024d6f17c638609314a48e8c389353429a2f91d2d2adb524dc224324950a5314294ad18111d5c55b1d40b5454b4aaa5b49e89eab653498aa2282474b98ad2854305546b4a44dc572fa18f4a4be9ad33257597262252a18bf886a5a4e46424e56c28c5a96145442aca25c2c44b88c8c9a62b78219821628a9511551552de5893731c4dd454d4529212be2aa284b993713d2be2b61fc8aa6e4fa520da15a1b4a504494a4a4c52be484a489398233aad823ca52b68c8938a12de465315043141783a8c5294a18b10488a121c3186d0ee4985289310c1924b8be13210e528ae29226e4a8e945422a3e8911fd1d4ad6b))
(br 169
(br 79
(k 9 19 0x19812d4d13650cab89e86e8f895b3e29ab3847cb125658d4b0693a42562f8a54ac5549129650c4b4aba3ebb89e86292a5794f08915c5545053d13d2aa2b86ca623c89894f4cd290b09391244ad5735c5ac5d8aca822948e8ab89514155448844a62364608989464c4388a519253c4915a2846083b315290a59294c44dd6d16752455d1953465ce949c2622ec628c11469594f15914635c4c53d47c65d335143a49c93525a0b15348a9622f49c858ae267c2c54d49c47d4b27a23a29458a560912ecab9d29b89b88ea4e24ea69351aea182651d24e27a4554d26a998308c90ad2c25089113d30424e51851a3e256a5848a7a1049b85d14262a52328224c11334d46c8992322846483c8a12625e83d97617a2e8608a50ba9e8b30c51191769386d1664a8629d235c8f05692a1b44884a97628c95851982284127304a329412a93a3a1571264cc248a68a6a323689149c8e9622d87528a29a3d93116615a4286d14a28c488a109989987e59ca2a9a4745bcd70d72661bd572c44645092e1122c424e5195a60a3e18212e5d9d212e14a938c11126c9021762bc2f8890c515a6082244b95a27ab387717614b112285772325e8d91e455c64a4e0125412b48911e55419c4894a282989190f226418a4897a092408b387f08f9224b9825183293509a95a3c89aa7a2ae8c851a3a13d5dc2de47c9c9575dcbd07949d415640faa696d5045e9912f24e4628a5a62939831270da4c895abe2622829393312715da706297a26417c6355c2bc57cabaee296938c11669a849d352aa4f567127474b11290491221b5270270c519caf08524eab849aee18a3b85e8c5122324971671224d849ca515a0612b46c91225c499020a549c8f2551b)
(k 9 19 0x11909731c9b88ca962329694309b18e25d2b08f04d84e3042bcb14cc25c408b10ee23cbb0bb5bc4cc9b8c70a52043f0af0810fc1dcbb0d669dbf0bb14abb85089b12e1552c48115d2704891e4544d85895e2851d0508d715764ca88a14a49717626c5a85aa621ae5882ee629495ac988a0a7a2524f56113155c5894a0c72542b4639462c436a3a12d53c5a8b123a1629ba2a9594d069d592d40fcbb14908aab25a8bb63c23c2f4c72947285285289709c2d55b07e4e49898a0772244b84b9321121464bb1e284ad12b16a18a5285f146132232ac8a331c194bb0a696a3b8ad5dc14255c9cab231c7285096a26c568ae03992a5084d96a2b4c906d16a644518519ae2944886b838b2618a4c48caa21514c48cafa1aec782551d0cc4ac4e4a6a62224572ce638488be0ee3386391511229446481194b149c244948a31621ae568a126e27a1bc98856a8234658aae22a31c9b96a1aedf9330a518a2c41955b22a8e83785298e3944a49e95a282508c904911e0d856a66157504b55843241cc4096a05f2049b8c72c42d4589320fe25ca15351f1390b511f0bd8f23a5542d54d0895e420c9a817cb3906a68aa9314ac8e96229a31e5e94204514ac79551355e48e98a2ce2328a83ba4e1424b97624e55c4b8a518e3884485e83491226a8a9461324a83b9621625295a09b2c4ac89524e2b4c946c93))
(k 9 28 0x2d4c7264609454d4498c52822c42d49ba322945149ba9a1412624aa825346d2c43a87911e638534b119464caf14d5f46c89898a2443988112e26c504a117622a4c89f14a3042c49882c4951b2a688f1421624f89709f304305351321514f4a794a9ba4e1621622729ba6655c21c5551549c4ba3a266121266a189ba521410674a4a28578c6a5831ab65dcb18a592e23c535331410505b34cc9b2c69b8484a51121422bcb18ad4dd430951628e852d2903295a4c45eac26ba3e16229a5041e537182146484970b1294ad14f21c21c9b84492147caaac20a34e49b82853748413290a3a182588449434d4c508718a2bc314a513614a568b09124a8ab8a58a34a46153509b0994d4b129a29a90a628d93e02ba52a3a5dc9aa6e14a8f96f0a52aa29e4b89caee2c22858528612eab8ad9ae9485291e0892f4628b124226a47a622622625889b8b7aee10ead9312ae6285297626a55c25d772b51b16f2ee4dccf95713325c3386285559f55c31450a6e5dd290a12ec4a51f3049f18e95abe11511531ca4a6656cb087327a4c4969572962049b9411314644dd2104092908111d29aab8c58974a450c19d332c69b89b2ce8f8948ee21c4cca182c2a095e50d570894c450d9f06708e8ca2b4af1129b812e50ac21f4614c52622248703b10e22460858a622049b08ea6e21c298ee08921c4db0e8d8a092935d5f27c0a093146c8e92d26a5249e8af25cb184fa6e53ca59430b0a625249e92d23a4dca78ee35c43abe1cc63aee15550c409632be4f4a095b2ae52ca793713e4c44dcaf94f4848c9295ad83))))))
(br 108
(br 112
(k 8 20 0xabab29a89728e2aeb08b1ace4cc26a4f51b4bc2e54908715aaa98128a2ee4aa4615a9e84aab252c4fd4313f09f21cc585f266978978bba4627e4bb3e1b351c4b26e26a27a4a8a1322332aa94905690ec289a93d58460827ca2ada5ca3e28e32e43856a6e23ebb8e61512d6aa89f11f51d270979775b493a369482953d1572528d848d2923612a8fb0a224a7a6213753c515230fa2ae1f58504287b1412944a4ab12f4d4ad0cab68918a29922c49c8bb13e4bd491570ad59ccf0a095a24614a4d5715ac48c22d6360c4dd5f1654e410eaf93e2ae678bb4f521)
(br 142
(br 145
(br 62
(k 8 17 0x2b451c938d51321dca304c95a354971450ad1068d8d113a4388d99227e142a893d1220864fca1524318591225688d2724c52f020c4896618c9914123412e27446932438d131c1a24c44893d0d6468a11aa5c8688329323252114711654c368d510a0ce6389d0c72e43b84c92e52822c4f92718c0ee468c72360a42854721c22c508b609d28e5093912227c63abe12227c438de11a4c83394713d49c92851ca305215c3689d21c6a90614718c4399258890831c991a25194519225e5089f03386d31cb103794631c589022920fca08593541dc22c6386d2c42b49709727c5197225e0634c4a2b064e449c6526624e9f8aa87e07718c5719529e4943b90e4ac678d1274bf)
(k 9 22 0x588524b12d2b597f0d226c4885588b5045051b0a54c44f4b38b12625c8908b95d42629e9490c70c75acb112559c25d7f13d46c2ce8d8a493a908a091b5d415a13a2b4588469422d4124a52e412e5c9024948704393a4c83f8b346c23643a4e1a228e568b131c2ea4392533d9b0ec19e2c45294628e598418ad31c236438b1284236599920872746393d0ee204a989125c21c8d96a1563064e8a0a4a5fc2ad7512527a988a093d2ce8d8a488da9e51d2161431c978811622ac8d93613d5244e8a493d6148d93125e5442ca58a725c8484b595622c28c9d1272628d8529551a24bcc713d1392c45057515a0a32d45d2e42d44c49d1022cc22a38846a725d4b913d1a25549894713a55898a3612f525270b915a6390ed88a214a1064384f97231c494cf0a094605097227c6889d5ac5190e4c459c98a721ac8d19216746cb58c711b295211750ad6bca384e459cad236468d15c469db916b236484418d157c122468de16b21ca114503731c50a4a2be64846c2b4c721c4f9250911bca38c960cb119c4bcbb96b1020655549295b112344baaee484a090e2ee5a49ead6a28ab12519c3b95305585099e4548728254d6708915a4c4c704bc33d4921c558ca664a097f49c1ac10e455492a6b393d2625053915109b09d545892d22a24bd9d17122a5680b53528aa08a0aea0651a20d6b88b55253916b4c42349c93131cb92fc4bc3585c93d2fc48853d2f28e5a49e9452c41fc3aa8233cd5))
(br 100
(k 8 18 0x28ea28b713a4c48d90e13a1c407b13d7707d2fc4394224410eaa85ba9224492825cbf1662444393ea08388854c52906a9294bca9854ca16044a48d89d30a2fd310d551c4c5592646042299e1ca4942f8b515a0ee2fca3aaa28e398cf2a626cab025ca2a924e415445a4a1aa4f90e6549889791f2dc4bd1b2a623e0b32052515d4c52904092929e5242b4429aa979470734c44a4b712546c990a10760fe22c650d21cc5a99e13616b24a9f91b28e43956b484b89b013a948faa496e0de26d5126a27458a5e224a0a4a1364946328e0972fc369211622cc484890d24f8978a7ab60fa9991f28e25226d211625685d8b12446449499e2ac484a087d1121125a8ab16227e25c948a4aa248418ccf2b42cc5582acb313a116678ca22412c971aa394a10ad0c21dc9295119e1b55521d5f)
(k 9 21 0x10e98873292274408e22b456413a5699e1ac25e439aa50827e43ae24f4978a7a625c84faa25b94214421c8109e93eab8b4aa656ca784f8b74cc908d125ca18508b709f204908d12245585c825c5f2740d6978970ce4385c9563453f0a28fa4a4438d7a4226658ca9ae210ea899e0991f44b92f1aa13e13a5b8355952a24d8ca8e62526784b85699e1bc5b87310c558ca8b22ac9288b2661163793511c872840a2a89721361fc9f8ba97222c43ab21322dc5a85909928455a621772e46a87d09f1432ddaf0b71dc5582852f16e2ac871c41aa978664a8a5e439292a617713a4b89b1564f902256494d1554bf037887284a51220b11152fc9f12221c284d5022cb127c948872943d88a8a52722c43d91a1160bf162484a290a28a3548d90e1b4484bb28427c3f0429361dc5988f10e31c458569062449e8b94a42fc2e4639452364391a5b81272fd2927c43821c949531aa55c3549497e17e95833a425093d2dc2892e2be354a996a0339214a4ab8a3162514a994210ec1850ca157c6a93951c18e4fcb1112166508aaa2a085245310a317c624569752aa50c4fce505993f57d1b21c10e4f421a4a10e47ca18612b4988a1242528569312d426c638871226882191b0409ca27a1251b6242885197e0baa18c299d2ae5b4b395513550c5b52923e2d29eaea27e47c5f85f83e568b697923e9c89a8754c4b92ad41)))
(br 92
(k 9 24 0x46c60d2957c9597f27e4bcb79a707911aa3847c4891a63894b16918748bf5049b85548d93d26e2923a44f8a31494f455a462aa97a522a22829c97e9389b893a469a88d9230e9059aaaa0895a964e46a9435145249c92f2fc3a5371234d577023ea092f49c2dd1b17e9494b5b4246a2ac605faaa5b5272d412b284559330ee6140b24d42aac2254528e928a9193d4a41614cc48c572922dca195725e9497e46c368b54c416e23447c9f28e2ba978aa8a592b47c93956948af97e5045aab253c1634d49b8bb5e4a389ba920c1a5e51d41584a58b591b14115ab08a4a8e5fd230a0956b4891b2a0fa26ab09692ba54c979d216714114160d6128e345231834bc959332d21a5550a3956655390ab27223e4ac99aaa0da488b12fa133555731751822545892b13e1c44891a1870b6438b51562c69a92b284948aa867a5e5f8978ab25c2fd690cf13519e4f8749612860f2949566c49c84fc8fad654ca392f3041563a8a514233cb504fa722d59106d2444d4b11395054b5644d4a0855a6e46c524a58a5ad64e4978e948c5044bd23091a8232a60d2f584679292fc24610561149184b51591aa0b71d4a38d52f24d447c635046792928468a8a2c6051d412ac9c9823a5490876dc58c5db160792ac748da18216e959391765f86892b12f10e5f84396a156304571494a5550cf2529985d827d412fc5254714128ea786089797e266a7aaa17e959420cf4e462d411d2b48182b094327c27d2f1621291c4b704885f94327d2f21c16e508dba5ea383894313e55c489564e5374c515)
(br 147
(k 9 20 0x25416d524bf2e228d5528e1922aa9c96a31a918919475442d451ab225e3052f1d25644194246c09759cad48c4782d89709e95a919361672b4c711f2362ce918732ac48c9e8ab2ae4bc5ac33c650cf5b448d411564397e2ed291672b65b4a18664e95548d8bb16747ca51410873245a8043aaa5fd992fd2915512921cc113d2943052f2723a45a8b148d310518a1046d3d48cad09ea8213d48c451321ec4f9592ac254c911b2ed291624883a49f19216b5649e93516755456464a36558648b14bc304cf1550871620e6679312ae9794115654cbf49447c27e167554c107d2fd2317647d290e91762d45f8b12ee9a848c4fa529884892517e564ab9432ac8da6e043852b1614a36956564998690fa6856b1454bc9b99326256c50c524c12d63a4a295151c1f4c0866c3e90e9e9451420f609b6042ac7918ea686386090e3e83db5a9884f5715e45149eb1229a284535675fc50431c4ea62b582843d8ad1932c6a49415344f5792944c46394f1452b52f0a516a514e948c2142c94d33d21)
(br 152
(br 77
(k 9 17 0x60a3621d4b2ac518b38529613047489548c9784c88d9925b8a595725e9b8bb13729a5f8a98aa82ac9f284729391761568da6e1624bc4a8bb13e2acc90791492ac648a598228c5d92e26e4ccbf0ee5589b876156528970c19566488d8ab30452d2907712a3a45893a122638a309baaa19c2ad8312e31c9c97e91a4a2d45142b25594551c9a91b13e31c4bc13e9795912f32455b069b89b97e156a6b0e5590e19c294c128a1569b84f99946c5bc9b8ae1564b85588331c2acbf0c928e5a84684195631c9b92f2364e46482796ab3a469085085b88d88b284852c214a608e512a3a448cb7b163169b89b94d20cd5ac62ec23d2f0b747cab8b18649625645195546c72a4a12947c58c6392948c7295d524998b550412f2fc7325211b16147d4b2ac4bc8f0bf31c2d4970ab06a2fc55c518b10fa46c5f92f3045dc2fd2f23e9288f92f25c2545d96aa0846cb18b52ac31c5597e16a13e438a31252c45d9550b52645f942b48282c3aaa58c58d611164d448433a8e16751c9a92964c11a508971624945a8a39566085889f176ab8a3a7226a8d82645704c8ae0fa8d88f2844b8b50b569d2f4dd15)
(k 8 20 0x2ec0c12352315627c958bb48413e156a393748c5d8b70d12469292b20c2fa4ad2125c1569095925651c9b953020d23484a9a3614d4851f52c2249196a0bb4dc958bea8e8a88a8d12464f56905c51515651ca6a9e11a688b527a4ac91a822824dc3a45b9a21a21dd2316a1569598527aaa8608a10a692a494534428c1504749564dd290648bba4616648c5289194b2ac411234dc25c2952323629a522463b81ccab10e58d3d1a22242c24a93350447c959372aa4bcc5a520c11045992f48c99ac20874a51b1a21b438889284a783d95313e4a4ac9232844d4c91762c4410a11564a8971ad2ca5644d412d2354c48d2f0c930aa091226e3b812a558a113e5548d8c90a32752325e1cd4f0ab0f22746092f143236a089918e2ec51863a4668a4a28216b2ac9b8bb18e3045889f53c0ce5085092f0da5b8c70ab30452c9b9064489b92e2641cc530ee4ac183504ab25e6884acab28246a2a488bf))
(k 8 16 0x2b44394948cb68e90b183b9624ac638a49412b5231d4c48b148d510ad4a45d8b72b225617640969332a0942345250b6a82274408bb292468ac82052523e15c9ba4646c2964acc688714692892812a3e568e91a2c288fa865582b5292a22c4469551291d2a5a7a25215f61457d712c651d410bb25c4aca6b422bead92f14725e9b99309ea364bca68599d291a4224a282909232e2099b32a095d2b4485792da0928ca31c9ba46a48919d23451512f1232b225c9b9d250440955121284b5))))))
(br 114
(br 104
(k 5 11 0x14a2bc465592761191aa5088d1869b9512424e461a76464518bb2ee9688c8c33240994fcc914f454b9)
(br 100
(k 9 27 0xe62ba562564888d1064cd171669889990e5041810970b72349988912a2ad17244156488fa2ec0e62ec9d88b0cca195f2ca5c85ca9a2cca0a624e497a365252d26a13d27253c4bad246cab24460d2d18a2fc46cb51c32e45da7651c20c8da5e56c8f8bba562cc46d374c44b44ac6053b27a4995b15912d5855332228ec3939054c5da625acad91f27a9da62634bd89898d54cd099723e4d49e947306564b5896ab6c985daa2b497345c5846c52b2a2a484281cc48b4e55cb5961272558c51725ec1312444395623cb08c51728d88b08516e5f8bb0d52365a8b09660932452b5042728b8b528299a3a05ca6225c608bd2ee2344cc9924e8b8bb0b947c0b94c42b88745cab276099a622629e91f19e8b92b47459a520970998ab4744cc2d48eb068da6227a3157345cb194324e2cc95a4215306311aa1857312262908a18d25dc4f457d314744ba2e057172949492824c54b1561390c6b493715150426260d1729a55c999414b493841a3e524106c1869484a19294ec2847b2bc0932ae33e5dd532662ee43899a722a697a625ccb58d998b29ead8cf2968b897898a669396309ea6655c9c94f1064c4af2368c8c3)
(br 96
(k 7 19 0x2766793112f4dca195519e2a63794a958678f62ac9b97e22e938a1a4a1574dd3b4a42fc514514ab0bf4949da5230c979372924c54b12925ea0828a9483ca8255a360999362be8d9172aa52c9794f2c2225312564d4a1097a6e276a089bab646c61830d372ac11a8b88914230c4ca864ad2123e1294dc2ac6794722e9884c4ab2bc52d270508b94bc55a8224e2e452c93a2e5046797e2ae4c4a6959272504c34542948b927256554a591f26a524b5)
(br 92
(k 9 20 0x45c0da8b92b1862ac5f9025449b94124e4fc5991f0bf47447c9798112e25ea081c4d72a29584ba368a89d838a2e15f2bec98a12a62b91d0b52a647424c971425282b85e05f92656d1d5e425ca996e0914744b85a94643a2e0af2ae4ac4884488728d173062ccab282968558bf08daa64ac9b895a8e28e4382dca14bc10e96a2eb085586a16e25a8ba720932fc2dd2f12e12e4385fa8e12e2fca1a2e38a2a2822a68a9370ab52c2be55d930912ac25cb74b493933354044a2a4f48b16e2cc3b89b156a58a312249c9991d30d310a327255457a864b4bf1534cc5854b12246c54c8d8b32ac1552929692e978c326e50429e9785fa862ee1a44b91716e161555534ac52c489314dc2822944ca8621d2713114649cab0991568da2a2962969d93125649c8da3e1414b48b95f26647c9e9492764dd1d4a44c44c54b12f2cc294a58b3186a996914b47c4ad3924e0951cc5289d09721c638bb15922c0ba9224394210e4b96614b0651755554f0c18da98a5e16e14643a8e1754bc5e9ae9584c5532ca558508b312f4c4a08d74dc26254d4b47c52c97a4e06312607960c8706d2f42b59514b2652f04c59534e2f52f0b760c49853d2f54c970b74a4272228992ad1b0791312c2458bf15661a2a28e05ec93545610974bc24db14c428d3923e153564a791f52d170294ad854d574c55d03ca629c8a9a962d69389385aa3a97a2e30c5993f4cd19)
(k 8 23 0x4bc0f6418930e62b53b097a6ea1852a3e5a4968438cf16e24cb296a276468bf0af2768b852a821172951d0b094a0a54c51746c2868ba6613115e969492d21cca098a2b2474b494145419e9982ba9996a28c638ab1762cd1d0b552c25caf12f2b45e96312f4544cc95a9e031c5a966a891f256a59271512049089335c2a65644d96e8ba664dc1ccab1162ec938b31470a50a549d332c653c2b24cca0ac21364cc9baae9896a14a57816a8ba4ea59250cf1564ac4c94124e8a84bd270a3a4e9995a26652cbd0b30a351c2cd532be47c938528ab97a2d52f09328e52c5990e6b94225e0bd5042965281b51516a49c99a822153126a5089b46d1908da4e35d39)))))
(br 99
(br 112
(k 0 0 0x0)
(br 107
(k 9 18 0xf25882c46149d48c5a8ab2569892515d0ad16a9182c44096a55891972125544989261622b48507b0b11232e46fd2b24c5696f16a9ca32048d71274b94a409325c4bc234b148ca688b14d2bc5c93a0b148cb53a451c97848c692b22cc4e95a2463d843a562ac49828c59897b0657d4b098afa64c932c256aa258d2f272514126a79372729382c8fa254264d589c8b22961652f4c40ca53ca51195b4c09455752307b25e929622461191062ac9d10a2d4b1058a465684c4b115a3c848c4943886f10a49a321263e8950b12b45994a9d85289909ba4624610e978af0f65284ad231f453c64d2b276988f224e4c4b53142d49784993b052c7b0864bc315276ac5254d2729183d87e1562945f01290a5996240a420518ab1512969197325628e52449957046a4652d3764c48c5f46448d390fa2da4a8a58b59569882c24c49d4ac9792712f2464989592a2623389895e749620a59d2588a30b11472ba535192d25140fa2f5771269ca462469488ca4e24e8f895824d614e414f5852b2968c8aba5297895a6225ea09728a826291972264979251312828a893aa24852d)
(k 9 23 0x5b846cbb26d3114a0da1851d0a1a5a9b8ad0a08614743c8590ea2b492895852a3a4ec2d248895898ac61645791d4b47311d055c9123aae96f4b44754113c4746148426a909592ea55447d2d1592429da7227a4e537009f912a4b062b4a326e26e9ca3a0be4c426c9559c4c49cada14659ca490e0a1ace91a428a9561765c83e88e8bb2da4d85582ad310979764cc9926c2ac5f05921c13624cb4932214a313915313914c998a34c447549043a3a2ec51926504a69728a88e8bb282b188e8bb5642ec8ea761510ab10e9f8a32668a94108915f19c8e8c185054309d58433a3a8a8b491512c504aa8991d5311475644ad3b29419c09950c918a32668e867454b195927624626490851a5a354b19592769c95e5f9a228a27268a869c9692aa47c9589ca468e95929e52c4881f4345154742466895128228c258ac92220caf10e8d8c1123484ab012a9c82c8b904e9325da2a22a95a626882aa5c9232825246a92145442a3a5f89c8b923423a4496a588b892b49c948468b715e2e4378a509c95e256528bb4845449c92209146c9ca7e272559a252c242689471222e53317a9885d85292214a13610e2b437873295630f611eb98afa661365f83995e908d509d1225ca761625a89f85344a9362449ca621224c4aa94a354448a69722f45aa5a132a791d13d2764b456a4e09f94725e5f933236355312b224493a2a8c8e9)))
(br 93
(br 116
(k 3 3 0x1824ec93933)
(br 138
(k 8 18 0x504284608288a107b2a66092115349d37131266a097e1728d89b91d24226e544a08555330b94fd4f05727e5797e23ab185d4bf0a34e52d04e93633eb093760c265392e418caf16917e17e1cc990af4b44dd4928417b2fd3725a2442fd6720c60cb1a5e0318bd5a4a49422e541242989a209b97e504cf2564b497058d372e42e54513749c504731325a8a3850a5e0a14c454d271468d85c8c3a6251c4bcba85797e9b9a226295a3252c4642c6235191514dd6d14b4c4a095b28a262a19622629c9294bc2557712b51c12150d2f49c2c4a493945c162504988ab926262a1a5e1311ed271312968b9726b8e1)
(k 9 23 0x315450964c4be8a189f49d171312745bc6293129eac94127e4cc2d6a795928249d37056a2e2966292710a94897a9a708938972669d8a098324e26e648a32d24d82b95e1ec958989a229e2bc3b8508564a12bc4ec9ba7e1f4488908754746d0c92e41260da12a9b8af4945c8118aa11a3789c90615e42a5a063c95474428da2f43a9253241724aa322329a84e89090a14226c950c90aa5787509b09b4dd1912123228d35051a5a5c8a25053114112526e1252641fc8d2729d8b94b4c10485310934dc568a526c8c85f16a09d92e235191313249912115a2d2608909925081924c53717a304529362d4731390c94c4ac8fa1421314bc4c47932451864a422d54509c99219260a4e09d0fa64a3a12e0860aca824aa725444f53115a5a84bd372aa4e8a113504b92a1e450497a6e5a93924e8c8509825c99e05d4f44e4b10e604b89354d671661dcbb8b11464f8498c61bc6cc4f8a79460cc1bcb31060ab9663788315c1dc630e69789092f165494bb92d0c69b84ba4e13524a98836a8a23255ca88a20bd06d2b250a9a9682f52d097aa624c5690a274970831264880ca3c8854b448897a3225a9488c93a2c4a5133052a663364189313123230641a9aaf860c8358c4ba425b82dc23131126c182b4af09727c418330c624c4f47354c0fa90a8609d4c4a5898ab627c242a19271b425d8328c4d40ba28cad2624b8c289113a284a292d1b4274b95a44f41e49ba5a2f292828a49b069089e89ba8a584d4892af22645c9692baa183992715a53c5c94629e5885c93a52815c1989753cd192f14618c53c484af0e61bc484636cc4bc96aa62444996615e03328c97b3629e1dc4187354c18a599434840de0dea18235dca9b060a6258518b310654c2b94f0b327c938c660a2e0732949284dc734844856309913e284c38be1330be9793a25eac8a99595dc28ab490a679c28d8d7)))
(br 87
(k 9 30 0x5d4d126245c8f9191aa3a43055709896a48d4b25238409f29a13eb19c22b4aa87097232432531131098a7a2944c52548c2d23ca5a2465c95936c172968c1a4625d7712d07f48d6716255cdb02ba468b95916a4dc15c6885dcdb4c49b8b154464a7619227c52d2d1253454112d4d42466d9412ee54c19270a2e4ec9aa52454c12324746aa36123304455312760d69292d26e47c649292322964c45c9aa3a47091d4fc2a61925585c52d36c2ad3b26e48c5b870a2e56c6a8d146c6b8e923aa282ac5689f1671294b44c52336c45d971172044953713d2622e57126a1372acd105f9a258c8d8b12b252c5aa2a6091d2323547489196f35caba721a24542fc12e6d93128a4dd1b48c6491f23223230cd51c23a48e8d74cc29a51c464ab2465a9770f621c4f8589c230c9d9530b528656ca39331d236d1723a355270689410489a20d15bc8712e59c27d572964ec3b95608d51c688a38d12765596748c948811971a24c44392346c0b0ade46c94a462fcdb2621312526dabe2d4968c945c3441568ba964ecb98b51925049191b5140a28f627d711432d248c9891f4e42344f9928b8c31567088b88b98a494b295928258c58cab2524ec61a6e05c56f146709430e156ca39331568ba4e08f345153043048b9d24748c851c630a145c224ab35d21)
(br 150
(k 8 22 0x2960cba76344972b22529994a47c51c1fcd11169886887f0a122c5598645c7484b9c21a24cca79591d252c45a2a0459aea595328648c6080a59aaa39591262dca9a62305151224753319236c454e92d428e49428e4c94a14a4a4db0339121e44c5152521dcc33045c831628a726b9171c24748c8d528c35d2709b85193e4949c92e18c3784949748cab937052ae22de9ca2e7083fa760a3242928a52c64d845c9f1a255c4893d2aa4ac3b97221c3422429480f2a694a235715141dc2e54d4c40ee4ccb39572d2528469729d827ca508d2e453d290ae439b612e45c3848b94622e398494e11dc2ac7f17226c43a4e454c11aa4751b)
(br 90
(k 8 17 0x6748c6193b20c2fca3a4e5541a4ad0ad28220c48cc321c6489b8c34e40c312349c832fe24ea3a4255449d39192998568db2e4cf22e26c7484d54b07330c51c27e98a961e4b924e10e4891b0a54ac5056712f2b258ca2860a624e448c1dc30d6120c0a11a4c32b451d19272908998a0a3626646cc124649c23e93a3222e51d312e415a4cd1924608549d212724c99e1630b8ada4892b4c4b11d22de50c3381b5631e44e95108f28413a5892315a11255a4e1cc49c7f19514645c8b12e0d0a62a5861838916a48468919869c85592e1862ad2712725e4e5412e449cb095112e514478ab162749ae8a91d)
(br 138
(k 7 23 0x1a246c294bf23ea0899a4e11725e090a4e4f8ad284cf23628a242938b325ca78c34dc59c909372364c541344ad95316256427e484d150cb991723e2fc93893aaa4acab0a389b93f286514a3a422c65554949c2929392f08b58cc31552e417ea285c8831e4a4a8234428d4f27291825d233a4a58e1)
(k 9 21 0x57cbf28e2ac33c9b94748c33d4b2824a410a9183396733c91891ace4b969156528679222ae0cf55c9f8b325d4113332436c25ca394a47c7496752c9ba762960f2919462664ac3442deb29874cd2327e14548d470a524659c55a9625e4ad571333244bd3723e98817e284b493125c5194a142998d123e2446494126eac85f84bd4b1424fc9994a32436d232824dd4f08713351c9b814a5184f116919731355a448d5f58c3984cc8b0fe26a51a82282ab94b1926182949d96516b1254bc948a51b651d690ab17e09e4f4a507f2b465545534a526cd184dd9928ab59430692146509b25e116b28c504f93642ada9184184f15a518998c91cc4a4b494727a6199e52cb99411d293855d3b16628c4584d49d24623c94a663249b92745c27c0ba5997324e48c970b893e2b45146f0e6518c90b31469c9331331fc2cd1f01ccc5a964ec4782b45728a938525454a42cc4ba3e8b9331464596304b95a2144e88b4fce108b94a4bc5693b062917159594a28b787f1dcab13b17214f12e22e5dc75554244c51124952325655d310a30a792e29e3ca4662452c991234a4ac8a99655145c8a584a5232b4a1294db0b912f2424f47927214298a823440a0a8a5299e1a298a6e3241215bc25e98921324aa84bd411332429d95a2de9c8a333cac820cab24652c64a4a26e27264a2e4a49b09799e2e236c6493948c929292824dd2712f09727224a4f8a315b1bd1705c45f45c5c8a99170fe4fb060a6a4a4f88f12c23c3789f10650c28d8329a58ca095318c4a44e51726eaf8264971465589489ca7a2c52308904b93e49d294c413e4b9570a30a30be318b8b0612d171170ae3985195617153c45d4548c4dc4bac69086484f95a2e4cf3851b))))))))))
(br 116
(br 103
(k 9 19 0xb915e14209b2544692e5345f92358c6489d0ab92326e2fc22d1951430caf17234409722cbc95517ea28d14fc9994a2d615e6484e4a3a668c850a7e0952bd2d09b14a5f8a38b92ec51c528b948c295374ec11a968a52463245d8d144c1552fc4aa6617eaf85fa5e27e27a9ba4612328a42a828e83257115e0de2fd3b18625e12a1dcbdaaa54d3b14522cab841a5e9985295125d1909da669f89dac65f44bc61ae61334d44bc998999869d89d4b412e27a464aba6629c4cd2f22c3fa462468986484952308e1bc5fa7619214c3789944c26a12a4d9922fc3784a9325c844ca11722fc7d02849d2c48508c88a2464f9731335a4978b8aaa12322c4287d2c44bc5152324aac8265192bc47c51c58a6654c9f8aea5e28eb9a7644ca52ed1507123a565372662cc2823f97e6193b13a1332a49b10e5142a4af02fc9e92e9b9454dca891d304c30c14bc4592110251ca1a3211d464aaa56145205591334eca51a207d15915e144a9474438d108ea824d8811320b34dc5f94a5085292b12930468a262824cd2d13309904cabe61d2f28a5e4999192bc2bcbb09944c5f86896612e284b7324e5)
(br 94
(br 114
(k 9 24 0xb89411422d21a731c598a5a8aa081e86504ea8aa0a3a0c2a489e941144292505472de31c8e942928a08e21412acc114313f5049ea6e1321422824e83fa7a928c14bc24a4dd412765245bca147c474089495596045bd414b42665595306d14132225e504a6b026691914d19aa882d4ab30d2515105a94a8c9530e61f4618b909d63499a4e14a49c5ca7224a266558c74d4282618a699a31ca9861ac29682a4a104594a30c5a44092e28242aa614a3349d1533225c99915330429aa089724e4f44f42a4bf52c53c13a1349a9022d24b8a929416cc328237660a3214d1164d89718696ac20fa2fc558cd31d1d45c4bcaf8a096927e8e85aa4a4b48c91f4844845f4b099513a90953286938939924aca893b554c495d09b594555370b552c0fe3253f2ee055484b0a9a9689f92514d4b46096130aa286385096aac8909372a6564a5ae2296324b293712130c969592a6614bb8c152426e15127e9b8a6aaab089b89b8b34fca6b2e1454fc264c33262cd2d0b513f2ac9b484a5a6a1372e690a72060a965596104b8a21823e8a90ab0c12356d18a9b829a40ac22345989f94d4852d0ab1352be30453a6e15d4fd2d13650a3a07f04f30c2f94514f31cb798225c26a4dd931356855f055aee0279566196f13ac99661822be3f8a531e5bc9593961428a2d49094a4786f46513)
(br 102
(br 142
(k 8 20 0x6086649193f1272862dc4998e09b25c4f8b708d31c4999927e494ab0fe3453d031d211724953d2ea644b895d25a5e4acb6a4e83389d0e624e45c4e4d14f4274551824b53728a2ea59c8b88ba5a3042623b898a2e18ea78c127a12e63a2e29426c8b8ee12eb884c91723c3f89b9432fc9183b8a52dd8b02fa2e0a962cc71262865f89c91e26e23db559c57470a8a4e8529373442e229e5b94113727aa29d138648c9d1312862dd5905fa62da8b94fc09bab21524c89ba2e3449712d23c31ca29375ac26c5594a4e8afa461bc13a8b84dc9d4fc6396ed3a66097154908ada8a69c9e840889a6e3564f4974fc12ead868aea4f58b0a09331a24b98212125c6893f09723c4f8a127424a9f8c125a2744bb3209908925c4a96e2847098e5d84e89f09897e4f44fd4124e384609992ce5253713f28652470a8a27e4c4b909f3451f)
(k 9 20 0x132554852c65341a93b055a8217e428c21146893a0d126e5bc63aca194a68aa13a52a7a5144a8b509904e89da7e53460a8aa084ed455946885149916a3453d04ea9a2c6a2aba28e0bf594b714157c2caa39312be4689fa9a12a4fa5a8f8478688a12741896f2ba53451c4d9432ae1125b84e92e9684c8b70b72d47092731c1cc4089727e14a25cb713a13a2dce113d49c430112a296527aa089d25c689825d81dc6709f2740424b517504204b72725749f8a514b2862042693f08149ca28a54842341143491e5084494527e318d12753d2425d49f95d312514cc991068a825757129a5e4505590d122e9c93127547031a4213e51c2ac4a96e688509264fca48fe0ee2fc2755d1364b469d4909d26248ca684dace40825c20c9d31ca105baf61dc988fe1024c53f046ae22d29f94d2b2448e109b96e68a660a0acaa485754d684bc8d11410c7a7aa6a420a6a425e5451214dcc797530a5ec3c91229a28ea09231729f84086f54125c529b132251c51d3114d4fcac9231a24ea3e12e28a4dc7089d1a23c8504791a24842757b2dc524a2937242d58478890b72744dcd161c0ee51d2109f4dca4a5a13613a5b93d2863849ba7e0771e40de4f89d2dc18cb50448f2938a385725c62c399272844f447266384c72ed25))
(k 8 24 0x9e84dc9ea4e4b51f23a23e0d4a7e57d131273844dd1d25d170e123a978988a71bc29c7709ba6a29c4989d23a12e22c32a7a4f88f88993e3f82e5170539535448c94d26a4848e91749c4fc162296a69372464fd510b12e44b93549d13131131092a626b8c127e2e4464929621f49091729a48d2709b8b52824e460a264649f8b94d496a8e23aad82745398264cb39352566b812b27453982b49394744487d2ee5349885e4a716a4e46d94525a5248ca464848ba4e4fd3d113151464c51c26388b91d12d22e6391f11e1725b8bf1ae9988c87f027e5352713aa882242fa4e5a848449c978fa9fa6a2de49d232624647088c98a8993d31c9989392f27e38425ea894f27e3e89b4b414e70824d2d19289a3e474bb)))
(br 102
(br 112
(k 5 12 0xbf0da8e92d27ea293b15b4941124aa9a17e5d9734843b93328e3148b8d1)
(br 142
(br 104
(k 7 13 0x1563d88110604f29455a6e0812ac15d20d772947709d08112255a2e14a1323f91a07567d3f286b386989e8bb59c9ca9e24a30454833956b193b060956276598598caab8c98a78f62cc53d314dc19c9b9171664a42049d8a926e4884186b304a519326e6152727c22448452a5215c2ec810991292944d8e62e2204bb9852bab084488113226c6d0358e6244ab06714f0ce20cab2ccb7)
(br 139
(k 9 23 0x14d5a4ab4f4a08a90a54c44c59908f31c3329e9262ee9b82dd37224304448bf18e04d8b717e55a662e53129e24cbe825caf90234ccb8b713e11424252861063264698608bf15e264204a5234578bf11e49c318b31a64288a0ab4846507130a3aafa0452942045f83894a26422825ca51957d2cab885b8752e418c4988d1212dc5656531c24c5b9ca9e8156c58a09729ea4a05ba421d448a7a5d46084857d17d50ca51732eabc84f5715945c54f25a2fa062a1a622ca9296b6642665b88f0bf27a0e6cbb1634cb997717153d372742724f8b704e8274814f419d490aebe91a06f5f45291e27a27a5c8a90af2dc24cb331c31c2cc9f1822942e45162c2cc2244794a29e56c998de29e1223796e9b84d85c8c727c2bca08b7234274a51942742e25045f0ba2dd3f04f902102214af3042bca513f05293f26cabab61dc9993714f1854cd6b4c4ab1a662816e5cc9d2b256c39afa16e558c50ad8469722bc4a98213d2e5210acab617e498af0b593d2b6909892b24e8265212e57d142a1856d7318a266c091e2b25a45097153c3046289315e1cc62c8f5242549996b15b0a90a916ebd956be85588f3142b6be89316607a4ea860ea2a42a45b9562fc4b94311a314b94c44fc52c4c55b4f4534ac9552caa184697e33a2f69694353c4c4c594f52411224d43284c745408156cab08f13e498a681024497b6048a89d56cb98ad915112112499220e65ec57a4227e534a7a6212656d6b1b1122604204b308918490856c8d2aa98915624b70398af13a24c8a8b32dc6302e46f13a12d0aea783788115b17c6712d2dc8d27c1bc5b9262ee2ba4e54f14f4b4c713f13a4d853d830ae24c06e4f89b19c7712d13a5044891e0811729893927a0811bc428ab0d2c084095b16ea08468ab27226c529825798a17b12e5049b044b525b8bf1a94dc31c5fb2e9982ae5653d16e0608ae4b8c716ea592627a358b9af653cb593349d29)
(br 114
(k 7 13 0x9eabe26c4f4b718a0c5a4a4dca9063a4aaf84fc971661b4b70b3314530b711a16ea782a48d0811952515e174929522fa628968aa1262048d07b08d3049b0b324a4c4b72ac508c22941525c8c715e1fc316998a69a52f2a794b2264dcab11a1222344a83a94a31c4c51512e5b85589b3146f054af62e4584a089714a5b8a10630972ac528b70ab4fc4fcb918eaf8968a931499)
(k 9 19 0x24a0c20ce2bc6f0ee6289497629eb28528992822045292726e24e8f89127c478b3132628ada4a23ebc95209f3145b92912524d3d0a91328a8938156299662bc1fcb73142cd650a547c2dd150b718a4c8bb254684a08a7a620c14dc4525e0ab4dca184494105fa4a9896e16e2742dc89514bda3e2662b2514991428a83b8b38cba6e5048f3144f455c4b8a1a7a57d450b72869b83b94516e06f5953731423c18aa78bb4dd5b0378ab98a2fc9eafa27a2fd370c51dcab05b8972651527c4f427cab19c4687711e48c4c8b731447c9509b2ec998338992668a97228626e51406727cb38de2945b88d53cc507f2ae8a89b8972ec27c5b8a7a6e564afa825985b8a52b231e18a2645b862a82968ad8a54945ed590992fc9f26694a7e12a04693a9e96b0532ec214948de575550bb5144f4a52ca4542ec14a9e929554a28ad8da59424e2755545424c2045293a224770a4a864b427aa1a8a2a42ec8a87f1522042049d5549f0bb22a2e4548ab11e1a64992a4ca420aea6e548af27a29a4f52706d2dc2a4408a14fc2a42cc930629155849e95627a2244cc932342ac9f9411024ed4f09327a5545da922522ad210999260f655aba0aea66499423084c444923314948bb27c1122925749e926a78bb0751022c22249e9230891314fc4092353c4dd2d0891025d93e25a498172a784127c8d31415e62a660891666281221854f2829f97626652515242574b71bc27e53c8109159415b2048d12224c5049d1429e81eca90c79674dc9318a09d4fcb74cc49c1bcb718a5d8598ab048966224b72b22fc288a14a5250a912d13d4fd1515e15612e548b708d2e49d0a113f4544549d292a78454b70b71d52904292a20c3b839851584584a90831331dc478be628378b495b2865642b96e24cb38a122424c54854921454bf0c50c6242968bf0f649c4e897127284bb264c7))))
(br 148
(br 91
(k 9 22 0x9089098e149204ae8955dc292408511d47289298122e29e638f22cc1e5171ca5b4910991443084b837917244495a16e4494c49450b3524574a28815c49e98169414d1e4c758425419c3280e8f222e0f86127a1911e4e52456504958911240aaa2aa9084fc9505312222627a8b9126396a3484c84c95d31c625651ca9882f64a96d05912a3ba621122f64a91727a22a3ba4213a294638972442448b96614f574c70ea2549fa62524968a7a4622402c8a23b89292a98a2e2aa9083783b93145c9096622e31c45c9f92a2fd156b40ec3b8a50a22042e26393d25a52452aba09d112638bf2f62053f13f2cd7708b93f4c4638b339431c8b8968b8862b028b9020975c55d09e98e1dc52a920b22943e97139431c4095d14ab084551326e56c408448ee2952109d14925a4fc49d1720422e29922394b09212cd892342544b8086a498e0812342888a83e98a3795917e9fa9e12e25a25cbca7e0bf4c5150c55749914f26e1841f4308578a219d3f09714f4c44498e11a11a9f852595644914942545148a93290824c9126e4c45c44094b0ad9224544e8af0c52f6988861891e46b0792ca2746289524d4f0b9ae29392145c9f13f13d27c15e4fc9293e3145a87528e0af44c9f92a4484f49728a494a7844a7e44c49d4931c24a4fc96ab68b8a48a694524a9faee12113a25c1894518a4f88998e28a4857111324a31c5117127e0972e5492424088f849a924848b92a9182355d081079574c50ea52431c3a94925d310ab14b25ce50690811121042ea4994911a2244187f1a4610610dc4b84b83714f49c5754b45c276ba81ba5a37966a0829490a7a27e27eab93b2b2ba852aba0b1a7a9889bab6aa89e966394d1)
(br 98
(k 9 19 0x2663ba2e2244180ce4088b8a29894927e304529560ce28e8b966049a82254b304aa2e2bc378bb10a4085582d96648c8d22a22412a1dc430be4c83494a1722d49123c2ac7f01943ba92598990fa056c8f8bdaae37a9e0dea08ce29e0674dcb38bb4947709ba9e968990890de244234670af0862245d937204918fa9f92714f0b9304988770d60ce0be4e96b1362d6144988a6194b589b24a408892942b8102b893a1ac4a9490e44282144348c274608ba13a294932344c40ae409312ba1ac067304810d64c4ae8860ce244a6a7ea78de1821a4a080ce4688a0b605b2b6cb97b156a79311363790257a2e4f8498225412c2289990b2132a480d24889515649915091265710b8a8207524c448498de598af0b2208454b915e20c5588909148c9f0289563123c84c84cac65c8890a79564e84984891a598af4c4166ba96325a2ec9f8494b32742d86f15e23413a2f859a4a07d2342888512a26498a7e0de919562242ec4f4918bb17215e3792717c234511062249f204c7)
(br 147
(k 8 20 0xa10691e49688b93a4c4c71360531dc228632942842549898e4681a41a411c7924219cb505cd3d1a51729e0d23b88b8504791a44491e294930a48b5037184930ee16c8d2cc1f40a63044a8b924c4da2e16647859841972309020408770a659a92304998fe16a45caf1a212d24cae96a27445417c91a7a05e454532ec4554f09d2242253131c4d87f0ee25a4549509e98e578a512d0454a7a8e989491b257a2e0af13a8aa42344990b3ad6123524b3945504292204af17290826497262ae8c10b0aea514469212cc0792ecc753c1ac52c52c9eae653c9312d2344549d17231c29a4b4509260ea4c51513a6089e95e8b8509a202dae613a60860b162bd172949f)
(k 9 24 0x2ec56c1d427c674f456c8b93716c4dca11765f83a96a11a5984083b8752944949f2ac5d49f8de0575574f49f13227abb8fe39418b2b64fa7a5549992f0ab55c59c92aee3940ab484af13b1824f82ec9f4fc484bf01ed592c655c1a84cc7b51ca79152ac264b914a7293613f2664d84e9363943b97e11c2a8670de1366088f09d2e43184791a988624a08c591a4da9e31626c6344da9e4f8205312b21124c95e10204756c4a87712617e9993627d7745c13122a295172c647ca4936156729131662644989f25c63af65144f413e9ea2e13f27c770730812745c8b517607c6081d49f19c9b0aa0ce478478fe0ee0574b49f97e19c418689822e45984d84f8ce4b42a9562d55711751c2944fa6e10247c2b8891763449708902b921224990772ec6c89d12e0ee4cc6c87f2acaf05ca2e304338950fe22e4f92631c4b42ba5c56325a638584b312a2c663a9222e2d467096a464bc9d9374846084f845d412625845992a10222e4a93f31c608338bf16ab88968b5484204399212948904f8c70c2928598ba9022625c51724c90824cc72d53d04b92612124c9f1fc0821664892d182a48a488a4fc2c8ea17131c309ad0b898e3059906112218e50a2e1312e28b8929412ea9e92d2aa0c26390214a9093a0558af1722945fa7e24a9e93e8f84789e93e6c824d171820911125c44aa2e585311335e41644a88913a4c92112144c5245f863913584b509328e58489a9e1170b2b889892a92a2a1662fcd12356d))))
(br 82
(k 9 27 0x22e3945845a92222e50a2a0e29c88a87162c27a489715f498845c3487b0c12623b86b11a24d150b34f48f84798a3447295622a3645d95d22e908225211ca4082728a88a86082a0a5591028b95d09e96f2628b8832c2908989323449d013e8bab21b43b8b32e29e8e54dc58c1174dc8100d52458d216042aca118118a27a90b3223ec89310558b196e6c80e69b96f2dc4f9a226e498bb5644dc2fcd11222349f9212742ac2cc9b92113aa693f5c5250a91491494ccb5ab24844f857c8f8b5484aca4a4c4728d151447c5b49d2ba58ca2a422c6a38be9a25849d868a7216a9b868a3e9e95929e50c47d492264bcaa9330558d113e9e81a2235210a25644c8ab4f42c8a912a524a795d5f4b09374c41b29094526ea6813662a2e25e6c8a392f0c51b28b94f4dc4dd9905644ea2e5b44848d0d92a53716a4889b9420d60ab2746ca6e6885a8b1a4213e68890a7a11f4848d1215c42ec59942b7a4a3944c45b5170b513a2665f88f9492dd6f0b313a2d472ac229e12e4d83b97e0ea484b709d166485610a7a6272956262152182c5898a7e55891b325bca48a109d58472a86152484598b51695254545565)
(br 76
(k 9 20 0x5bcd12de4e96315ead8578b7394e186889769c5c858cb7ab613a4b98e28e28ead8bc8d1684344b762c59c68a8a0455142dd3705ba6e31d4f11f2fcd0a7e2e213ab3863ac60c558d4927e5152349414931cb78a918b2de8b93f1ca5143156313a9295d4b40f45b5250bf514688275234f424aa291f4fc27a4e8d32764fca2a6e25a316ad9a528e4f4ae842acab4a42022a4ac594526e11728ec59372aa5145d8d953c514bf05ba6e6893d4c4b087289e854b0222e2b6728d91ad5dc7b02ea824484b9476442044f4515c427c8b89398e5085585b9126882acd129231c58cd917298a4a24a18eb389ea2e2e4b094548c9f85c88b82d8365991144b565316638b94c45a56f0c75c4a28488a92d44f4a1896895524638290a239498ac22c20b745c9389f27e05f9522dc2d12f1c4c72c298aaa13f25a638952ca1fc4d84d8b9394a1454048a929696905489712a8b92f16b16553c4b4bf27a63897ac22e531454c883096a504408d11d559045c5d49faaa5a453ca3ace15b45d2d4c4c093d45425a5da422864f4d90b2a4257498a3e31456c4853f33263cb38912d2574a493151409d31c45c9ea7e51cae94928aac9211b23157112d3957d)
(br 172
(k 6 20 0x2a51f694d95a459d8529209d4953d0c28424a9391796b4c6823d1735a5256d2fa5d42ec9c8d15543a84b9ca39aa289286ca92968c59374c49f95d)
(br 58
(k 6 17 0x4cc1f5491e43289d2442dc5358460a2a18e2cd3d26e22a9c88a8c7156b385a51545d4d1ca51429246812a46956594a39a73325149ba7e2c2639171ca96931)
(br 160
(k 9 19 0x6c96e2a44b80aa92395951a20972dc4e98e156a28caa6e13631449c47d750b416caf091b2ab189ba7e2749f09d29205a6291f1ca1f4930918b32ac5d8d593a05151cc509d27e4c4918512dc48cd913f2622746cad618e2748b93128a3949b9262284dce529245c638b311216e1dc49817c498f227428a9e224c508313747c9f0b918a51cbb09d27e6c84e9a22ea4a1171ca1caa28bb1454fc4dd1f0c3a9e47c9396927aa489b8c716e6ca4a5849ca9a0ada2e5ec28e8b9526b4c28b78a923e3654927e3945e46b4c5515252c29683051f18e24a514304699264f88f89b27491824a44a3e2e4aa88f92a5b82dd4551c2aa4945c93724c274b74f426c9e8bf2ac4944a89b365210a284489325a4f51f0852742ac9513d365212ea4c4628e55f40b72beb298528e49c1569e9552149b9132744a8b509e9655345b52d26e8f8a695b3640812744489569c5a8a913d0c21e42bc4fb161dcc50c5898a2e3949f98a484508639210c58f28ba7a2a42ccd12ac4851f0c712109d62d3d2924fc8f9720b34f45485989d394688a485b9ca484c28a39232929e98e29229e51d810a796e24db309d2da918a784998abba2e27a12345cc527c27ca4a3e27a16e59dab16747c96a4eb784fc45d4f3144e8b1a7a47c728a3a429ba4a5848d)
(k 8 24 0x11549d2122647cbc9492ba1bc5a824c8b9894544e8a498111509d4f440a42928a7afa4ccb9093a4ada82e6b6a2e53cae9334e424a8b9334c428690849c9f9954853d34253cbc939090a2a53d712924c429ea498a5c4ad9791125944e8b2ad20815c444a7a28450d214943e9390cfa422865797738222e9394f0716849d8a493924ac0a2a089484b56649998e0988514941c8a11996845a98e30490a5a26630224ea4845d8117131d25244266c086720426658c928b313e47d4905536431c9d28458c5c4a3a2a22e6ac999495a53d0e511552417e31da122e5089d0d0942575794b445cc1033a2a2acb593d09d25e47cb184e8a391e9ea4a5742da4ea2e16a6c889a5a305210a491f4548993329e57496a72b7853c23ea7a7e16a93850a5a2269789f8b728e49c5dd494cd150bb963454654b310227d3d2625756109d28e2ba45c5a57131c4c4e524e4fd37)))))))))
(br 114
(br 138
(br 142
(k 7 15 0xc215260afa048aa61cc7513220c53cb315325d612a4948c73029683487564425e4b553048a5a639292fa26262c94ae626247c5297e4848d12f13153c4d4548b92ba4ecbf11725c4c4289a111a968710ab31490ad21692725244ba6a2dc4e96124e2a49689918e2e4a1)
(br 100
(k 9 23 0x2940e65291a09a4894d25a14a2624891e17e0e65382dd27047a625385394a48823c912ba4c8938c528e4fc8b86f176b991e2dc5fa9e14a29e93893859ae62425d88323c8705252d244ae9572429481cca524e9d8908ae12232aa617e0b7554a5a4e14e1228b8871171224a490a4e988a127425ac595612d1535a4b9a2e2a6a394b0a722e97898839a5e2745bc245530fe22e4e9574ad4f0ababa635192a65cc55d4b25a2dc9aa9e2968b9214a45a44894b13a09d5749e92d4c54313d11a50c9a823c4ea9e9796f5b42d2a8ac608f53d1f1210948a7aa68c88322e2a6242459295542454b23c2a69092d296398a392927a5349d49c5542756925a9d95e13523c142458b78c526423ca72342e69489591e182a7a9a2a22b22d239aa62d2c095708f2442cd29262968a7898a32558458c52622524c93a8984bc5d08ba52268948488ba15e25c4c84c8ae3463988b4b55103fa7a9883282dc4d0ca488952aa4686d02952f2d22a22629694b45c7309219431425c578bf464ab19f2f655cb4898956b889688c89718a22c468af132398820e6122558c2a984bc7324e5cc8c9294841194f4ab2521515342ad3d2de2685991a6098602dd6945c6189a22c4c97d04893d13498a960a8a9a2689924216845d311555444f44acb724ebe85a53d68430c8b89929e3157318d12f5a55911765422e53d69534564979311515354b1b4ae8908a5a4e262484ab92f1225a5170af16e5cca5a8611662899274b9)
(k 8 18 0x1594ac564bf11305592225438a5a2e434a9a05447d12f15e968a12acb4ab24f43689d242234b893214f14930c9e8a7a622ba958a7a2e1224c844caf284ab0a79564c48f06091a628235910a911a1525785498615238927544234a14b5350539821825795111e468b7172262c8860afa1825f898ae61fc4d95612e4e9274a42fc9485b917157044a621c46084e9728b8a72fc4ac6d0c10b92fcc31314841bc971165292d142aa89895d16553c21c579214bc9591308d13209114e9e88d2942342652d4acab09094a2aca102fd1f2949784d48d2bc4a8579422264c91e31c1574c48d4a414729e479531865743994a2352701043425389216d310da24e4a491242528530c214a4c9251424e85782ac548a52340835f45496d2349aa5e49c8f98629c63982021d2f25644d5911a4c8c11534c44d57131519)))
(br 137
(br 140
(k 9 21 0xbb8d228a4c8c118a20426450a526e49889486925c4e5a1674d6894afa2049d0d1156c69890a508b05f32622d65274c697d1424957104594a265712624a4a88d11823155d0ab1bc0a52449d1825a84eb1a14a2757d142ac852898acab68949450a54c49298d09d14525cb485298230d5d0b55b43a89a296305350a50989214d4508c523cc685a8b698d29e4c4489214d4ab0a50c31bd3718e2424e45793a151594408d118a30448afa1563f82d42bcc12ae1fd5d342182c68690912624e8d14a45a4b69772648d09d14a6344d45288d28ab68da2a62c29a8b08a998518e45c991854a409152c995dcb509911a4a4409121694d4a109a932629314b429428e5dc8f2522ac5dd2d28a59894854cb34b58517715e4e85b4c6a2e30c2b2a9a5a14745c8f4c415e469826485283f94f18e5589a93129e31c122b4956578074a52645d8559311222949d02f257a724dd6926a2aca104e94a598a98af040ac214b23c912621fc929561252aca12a44e4a2852d2d57c9702a653a9e558a58a145c45c9314a22e126a591a2be1fc973051d)
(k 9 26 0xb529a15633aa8a6aa597113528417d16563424535324234c708d5744e94352cab87f04b9270ac1275ccc153c5591f0fe16c37897336296b9aa23455d0ae9821fdbd18b15ed683448d0fabe89d1553240ac49c605510fe26ca19732bca4a9a5a82948d1352fa5bc2947d23e6089d2ca16a0a7304c90a730cab8c70971fc4d4ab535374a429a14352cc94a41f4649824d4af96927e2ad4509516623e4b8ab2ee04b986324534af145265290910309121c429a524696a29a628a91429689b89b9920c131d351294b4509694e40af45c4d4ab0fe9499f23e4fcaf96925a156325374c40ab0958d2aa8c713f2954d3122fa186bd9452a24b5290a50c7235351352a62acb48c7264b51020c32641dc5592b2944e84c8a523423c60a529b8a682243b85c86557ccd997256a698728a5cc9ba4e1612244095f0a7089584478c68c61943b8da29acb831afa3453502555f2e6a693725216857d4d0f445c61943174b28a193f31a27ecb8d1256614b98b9a8a3e84282bc5987716a214554d52d0938c65c4a696527408f26a6143e8772bc1dd5f0af28496a2e0972244088f29c4c8b305387d25a409851225cc9b82d0762544c8a516661845a563440695549d2525a91a64a421822346442bc2bcc55a43289d18213507717d1ec4b895132274528912bc49a964844791a0c12344fc7508d1222486f1322747f2ac0894d4389610ab104a52845c89f9390910b39255a4b2a96186248b48fe2be4695626e5095226c4d41d412445c752a4be956254498629320fe4b9210ab0ab204a14b51d))
(br 150
(k 7 20 0xda2a609154c57a9e1142b8b7186aca6204baa69885f986558b0842a6225e2d49756c25d7d3245448d2ca1869a820cb714e21c5f84b88911e3144a8870b7235531261520752a4988f60c54c44391922464cbe90a0af16c5b92a25cab09f95258499040af250a3a29a505250c92b626cb29352d214d5052515629e61ade23a10a9883d932284c705b8a593f49d3d23e364a691d4a5170578c30e6649291532044a89b13228521)
(br 139
(br 142
(k 9 16 0xad8d22646393511a2a44fc4489a8b9a7e9889fafe2969e8608a5136234548aba62a78282be8a0ac254ca916e2824c4c513667cbfa561352829e89ea9e2c29889b57cab1410a95b49a8494a912eaf89e84992b4d4a58a69526085485858f57c9a92930c0e626c4989092e20425c911525c88d2dc30c4885c8ab8da4fc44ad22a43d1214c447c5109b2845f48d57c2ad3514b53c9594a5f847857d334c4a59570ab0c3136409311264485493929e0b6114438a24a46910a2a4289a510eab857842156c091a9994b2144e8468472963982295209d20d2724415e9c8911cc618d60be2884e95215e4580a4558d65f49491a2a62ac1252911a4290209152c1d452c9e92211ebdaa611a408a985f92952caf85b1062649d1c4a50409312aca08a712213130c510ab1ec2249908d2dcc50af0489562544086d2c249c5b85e5611560dcaf16122ca518e5082444bc558b6a593126a2a69c94125c2bc4b84b9b110e17e2663994e5286191a25214a388a924c574a10ae0af5ec12e2847511a6ec5b04a3262849108712425657a665589c8578a121cc730519)
(br 140
(k 9 22 0xc917b2ae2eea893912f5a4a98d9294a085289e992504c10bbaba11a4a4c11125b4b49591510c5a66a98bba522fa4bccc9392a618294a9e15954d6d0d90f53d30c30426a9e8ba3d84f45d25c51c244c916e27ac488d13d085604ac8974f4a89393240a555c55d3329eacaba13d325a115d65435a90b12095324549552da2aa99a8215709d324a8aba46aa666432455464abab081d4574490a71a51337155d1b21d55308d08d54d6d0b70ea2ba272a3aa61c49d091584a55940c587556c5baae4ac909569a8ae8c782945b14e1164e8492a264c4f49112a4282153d05b27416cc10af64c4889e14a08b4f4851862449a88d0a70f4c90c2ab84282fd535753315d13a6ca520952ac3049131d3108f09129654ca09514a416aa09391294f499aba27a5649295f2da54c892c225654cb08da0972045ec610971c4508891224e8508be8618a891aae86d2da2b29e94a16aa0b0a296294295292a6234a7b2615d2a694894933554b6864b160c9274b68750c3295614c40b54bca7a5254c54c5ec99a523655d30527)
(k 8 16 0x2642641ec44a6a618504a69025ca4a29a468c914a15318257c4f4b911e27ea099208d5f49ea4a09f89349425c9e93232541316584a985292f172494b09530b91944f48f2b2aa8aaa6a5a8234b552d2709d0972342746095155416eb08b0aaa2255f14d5b49e84e96e5442758954cc918e17229a324a52ac325690adabe554639274d4929414c411aa58a59864e452c11aa595e2a66486145b30c6857330430d3f29a34215530d4d097a96c293f56452ca789b0a1a965a8a584988d2ba4fcbd86353c4d97e03054f50c9f8ab12ea5ae6bb83054b2d651c25e5dca8aaaa197f2de4fc4789ea9e29a2e664c488a59829e93f3252713515d5445b82155d0e66489713349c63a6205a92e53d270f62629f82d5270c92bcc105cca1a4e2bc6196a4c57713113126c3d997186544ab0988af18629c5f0f62345a8971311563244b951304bf50529)))
(k 7 22 0x11e5a8c92be2944b9612fa54d27024c9b2422765296a24492a5210261829ca5102234619210a73253712725213230cb514a53d1f15652c5f852854cab5a4ac88912e2ccad87f25e2fd3714f4a447c1fd3725eb196112949cc312927436a320b547c0ba1a24e94a564a09351321b51917e3249d9215145785b9721331291292951f08d1432a652a9e186a0a3208f4644a4b749cac94d24a9891d)))))
(br 98
(br 105
(k 8 18 0x1310690a72643e95626a5286349f1564385295e1828ea2e26a93847414a938b129d530ee1bc49c8716f4acb08a9a6e1fc730910e2a28b90998a727a22c4f937294558930ea5044c849c9995e504498ab26e1224fa6a4787d4555113e48c2ba549220a29893222448c538ea06f29c4f98211d264b913d1325a8af09912347424cc115e3484d49921c1374c460a6a1a42544ca3a5584f93307515227c4395d4d4474ab2622464f4ad88923a4ca822324cc9892508e89da5623aa1a2a2869684f9825044ac4ed5d2929e9331414c5270b6ace9185f55d29205d29d5311527a0f4a0849a5a475810a7b0210e2e249a2a1ec4653112c6044d24697853d6d2ba1749e9652822aa8e89e91d25a10e1c98248d172c4c7)
(br 108
(k 7 14 0x2dc4d54f14a5149893d4c45c88b9061fc4c420cb922e5b84c53522a4685ca5e13a0a693e9491a53d2748c2dd55008145cc3172929562465b88d24e9b82953110249c4e84c52916e27a9394e13655820422eb294d2947930c29a294a796504094e618a88a523d3d234145244a505d08113d294368f2262244a791a53a6a24e45c29c8ba621024884291712249c5486f30c9f4644c42e52931c2dcb5)
(k 9 29 0x27c0991c22aca293b16a234a7a2a9198e2bc8c85346196a4b449cc9087182458ab15226a13a5985995e36ca70af27c52cb702bd412ee48c9a8f20c38b625238495855a323f94b2c42ad8907eb797f2a62bc478a98de8a8a2a82a39370a98f22bc37a5a4744ac8c82e6a7a5a22529135296524a6870a3216ea9829d3548c98a2a0e112b19d152d2554559310af156a58c112b2ce919410994d54712d1829b91d23423c2ac564948fe54c9a88f2fea895713561c0b132ab782dafe3f98229e0a717cb10a394d16cbb84992928ea58225294dc4d5231fc0bc3588b29629d5314d2524b45393524a23d4149c544a98de0a2a8e1fca8a9628ab98b326a07f5cc9a81190fc318b608d52cc385b0ccb126a11a2c4ab51d1525a5796a24a2321262329a88e2d25444acb148c5584b4ab1cc0914644729ebd8b48a694507d15e5581f1470cc91ab211a2cea8a6a2ba162aa92d2a2615292d422c578b52aa474604a8a5a2a24b4ab1bd151231e49ba5e63857a3e17326aa38b99355449892325a16e23c4b4988a889592729eac93124a58853cb148c37971092ae24684c8ab2629a8e11791232351d31c0ab52cc708d48c2348b30625a156919451fc5486395e4f82d4c725a9782cc2195e64a2a2465f51f26e9f86485aa560b549c37849d3522432848d154fc0a6225274b4958b98b985891a9f95d10251c5cd4b0b35054f12714b51c70a4a47449c70a3215629a4a458858a5a1d4a396a26a2d5192ba5052f31c9b91f4e513048dad25e5042262ccb52629285aa2a4dc535191564f48e98e011a09f234c11232d497a5214c3292b1591028ca2620c8e91531c3393d28e93a5a8b81352d412f544991261bcb2a5a1e43a88104489692f454b526214149d234a4c71711662749f9922bc122938504790994547098e4d49ba3214e6089f44c8e97612f36c9589522e23c8c8a915e2ed33)))
(br 90
(br 138
(br 95
(k 5 13 0x24c4c85d0631523e87326a13236caf1222e43a947252234c7)
(br 107
(k 7 17 0x53c9185782c45b92a23d4702e4af254c184487513a3048b2b634d4f09d0d323c458fe2349516e26c8c8590c61fc6988b15d2b038a962bcb30588cbb6e2e423c3487b172578b34ad2712b0952bc2846091649ca88b11a6978a89271a616225e9eaba2ba34d4f09488d11e91a921472c52b08512b2c51926a638618b906c9725448b09509749c9d1568f8db)
(k 9 21 0x1568b85796e55c2dc5795d11aa789d27e4ec618b911723ca3812a47aa62e48b87f0a52a61ec1ccb129ca288d49c4b85351918645c5786192e48d1f0870a88979426994b2329a945044a6a5793b08b8fa52c43a5e5943f1195344bc438d65141f54f07d07e9d845caf1594bc4f53b0875f41a6b29950a95f4a58fa1271f5711491a44bd4d246b995d28e5884c8db0d25c89111a638c925225609523c3f9234841fc2745b82d82da9a5892a5789a82393f51d2f03391221c3f96612a1662744595e1fc9707f15923c0732ec17a96a995212a16129e464508b123c3984384a84a992479290fe908479521164ea4e5385088d09189f956514b72a46485ba428f8db0890a9464a785bd472bc2a52f0b71b451c28654c3887f51c21c97274244549510a494b54d274b44b424585152525650af1191144641b4beaa297aba2a225eae96112752c918d24c83e86d1b62dc2dc6913f52c4c84ac9f987296919272342655d12353c0db5cc122bc95d5844c9434bc2e6938ab2bc36c564489329f89f87d2e6564358358eaa7a5a11a2ac5785793257547121038857a4230547235194d425c298b71730d6a784a95d464bb89306904e83985f234692ac26aae921332156a884ea96122be93230491a8e0535bc234a3a9ea484e89695e132468a3a3215e5588a12b2bc2baa88c1554bd84c8910fa96a5e9489493913a59c3892b2bc5b89352c1ccab095a963f94f0574af52c13a579561a443aaa01908257857a561a42568c90e1f49c8b6256256a78c12929182965baa6256a697315955408f23423c7d0d2c385f29a9185782caa22a4368a6a92515254fc0fe578a387f29224c5fca691e2fe465291512929f85ba9ea5814d4928e59c958a494b28ea993f5cc5252349c51c96891ae653411e9194d0d21cc6d8af16c61c4396d0d2256578914644649f9232ac24e57919187664c28a92ba5155509105d2bd294bcb131d13)))
(k 9 22 0x23e1164b4a727e11229c559192bc5f93d04654d1666b8b951c2c52912221c5b89317648527027ea0a4a2354713f2c48c858a9a11a90846aca4b42a64bcb12565051927e5249089784ba8229a58a4a13f5cd4749d51057977058aee64ca29854642dd4d0c153c44a4e4952944c2422cd251474649fa7a13d02c52914e968db2ce2eca392144d271724652304c8db08f24ca092f44c5384c9764ac9e853823449caf224ae8bf25a4fd2912d2525d8046a4e36d6f44d291769192f27a9088985452716e5d93911a4dc9592327a4a5252329a8296969210b306f2248c859a5e4ad2944c4a4544b1058a26a792d49412924e4495d4d42b86113a16e5881472c4b9a269392d16656c94a4a578939724f51731c31d3301521cc9c95331c6885f5374acb113d137534a515135c4f418e9993d2423454d13293a4a45c09316e0ea53a66b6825e6087b31c688b712722e2bca54f413325e2fc6b72c3049184dcd12940c74f4a71b589063a2eb9a9a27a2949912714e5da6a13211645c5585241d46087b1b53d12f56c9c94d24663827952588bb24218e2a45d93724e9aa5a6989f8534c30fe09b94ab787f49c5351f27e13aa088baca14a9496e16e26e9394e16e48c5151f1271b461893a2e1ecb1026e4a56327e61861a2e26c45c1a57f49c26e90941514b70a5052a52505272ba26c23c6d29c2a42464a4b712e3048fa4e45c8d08d2e5351251275049c9491394dca289ba9629e2de938b9332584a2a560fe05949c8f0de162a7a3209d4643f86f55c2c5471191591bd2907f25253c16e3f93a2e52301ecc313625d630570e63c8388a10924589b8399166089a9370735841cd191b4284588951324e84b8952e51f35cd9))
(br 138
(br 82
(k 8 18 0x44d2314254c8c8649191130e64f43e97607344c4d1132244e95e13a1249308b27c4eaae51411a458de04922c3792a36c579ae2ac4788f8e113e039a2690949304478ab25e35ca716e13f36cbf04c4db25c9388b0de2c41ccaf10e2544f8a745c0a729e30432aa68b8b902786f45cb711e0da2a4af08b27ca2823d2f2fcd30ab28a5349185b9862e48b891a9e55423d4b14f34c2b2918972a61a68b93e24652d4712b28616e2c51f14e11aa78a791e514d708b94d29e235231a69f86991f4bcd9)
(br 100
(k 5 17 0x14b23d3516e5249f89d24247d132546b8baa562145f85f9b645c468af)
(br 78
(k 8 26 0x29e4bd5722c4a8b335c5b8a90538b71728e8ab022c9f16b246588db49c539ae24425a2ac990558368b62652d05a54f28649ca12d69184382a47d2ac4c8ca0be1fc17ca115646962246348d707f077264478950a62964587d24425e53c8b143264928919425c84b43e861574a7846a9628453d2314e25a29cab305130499ae142514b693111654cb10d229c4c8a90a596248c559228c98e0b925ca99692422ac8c9231b68f8a5a2e09909492b2ad4716e50ca78899514fd4b2764bc9393322e588a131c162558a1016cb1234508b70b12ac6da2645d2d005b26450a2625e494999565898e29c599214643c8b910625caf04cc96936544c11320e65c8af2fc708d3)
(k 9 26 0x13529c6f25649c578b130423a589422923e98e0a731c8b0b12e42c4d309f364172609861a6558db02aea591626a09a9664591324620c4ad6b0c24998e6087d13623c5380fa8983ea464ac8c98e5885989f0f230c4d41669791630c8f89e895a9e30c9191f27cc11625c811663a5e1824f91f29e1844789b16e30c5380da4992331c2d8730ce588db49c13e9787f23e23c6c8a725c14e638d92bc17cab2341355145c9ae12f4ac2462a942498871821fc96a2613524289846982598a70c127c5b8ab021c1547d2852d28e35c5b8b904ad1316e508ab48c1ae0fe9f8459820fd1303e93f13f21c6ba26968ab03e8ba2244992b4bc8d2c44198e22614b1592965ac5d12551c9998e45c258b7106588a72bc23402eab21a4c394202aab21a4a10caae82e92f2acc70c72ccb146415d2ca5c4a6ade18e2dc4cc8b95e2ac1841b4af10a4f88e972aa88b8c65143f96201b5552ba27cc71550c745caf28a1fcb126411d2e52b2626b8958d714e9793504755515527c2698e2e4c134c4b431c91982488514399862e45384f9a62dc9704b43e8b91264d45392344c5b91f1825087912e5d8618d326655c9f92f0b145c4c84695624a9185c92313229c478ab47c30d19364951c21270b747458834c99096a5e498b7057aaa2ac3f92317623cb1172244c72ae51c9f84fc2dc538ea0fa4c91931c1d5270a395e58a2614e8f80e63a8890c72c4d32462444d84c94e30c2ac9716e1a65c88f45c12d0ab0611cc928a70fab689aa6289896a3a12118289a462e4c7234708d7254a9))))
(br 142
(k 8 24 0xb32ba4e8a722e2542fd211c222e26e2949f17e13a97808d1c22c49d22c3e98e024c8b234d712a948a709745c52a4e6081a24ea422545b9134fc8f8384c722e34429c9b94a99826e909330ea1fc448a716247cc105289526e31cc114e4646b96516247c9d2a41272747098e968284c704e98e2548ba4e4648991f2bc274bb08b89b96e574555270be93e18d05f2d2af94f45c27c8ba6e2fd3d28a408a79371cca7304548b915e060868a6e5153d2562a48113d1cc5c8af24e5889e9271722c44f9261620a1ac28b94e4dc25c688a92fc29c8f0b128a57a66029ea994326a5849ba2e484a713e608af1520af17e27c9397d28a9e8b92c52f12715213e9b9761724bca78af13e2ec5f88f594a5052c68a6e528c756cd3)
(k 9 24 0x3440ea688689629b8a715e698699761a69c8698bf26e9093f28e44c6ba4a47c8b94a0b1020d2927a2048b0419622bc3c87f2649d0850f253860a460b144c9505345c89ead258959274988a712a25d250a702746d24658a9a3e98e1829a8a917602bc735449e9330ae9a22a45d91e2e463a4a4b4d349c2a253c13aa78a516e57c664994f416e9ba921822dc4f4a54d52309d52c545472821429c89ea5650c294294174814f4458a28b91f44f54d0ea0b91f46092a162282608b705b94a254b91341cc9b9611b42dca085847d282588c12751f08f9575ac2dc60aba4dc2949e98618512e64d1f49d290a50c314e6149185296614a4fa7a0b32946d0c153430cb706d14a5885985993e16e45852982284638b127423ca689d1d51904f97210a538ad8b32645b85996227a9180bca15341a6589230c716225c8114114d2c43d95314e2e44783da3e5093a0d12468f88315657c29c3c85492e13e9184b9234c493a2e0c6a5955093a6e2ac9a8a693530c94a3213e16f49c9f1061cd4d2528c8ab093a324789b92357c2ac4dc5589d106d9a3e2c6b2827291ab22be61a2e1a248d311195544c53f13111930d4b2dc49c4f8b12ca5342f86f29e4bcd309491908f49cc313611e5b89d0632e41b423ca793a589ae52a4a6c82a62d229e9a9722751f29626a13529a52a329b860a5613a2c45c96316ea09390c12c22e52309f28626e9192b15347ca485ba82bb8608458a50be1bd1f2b61863d8a492e23e91a526c8af25a44c9281b260a6e2bc3648f25254c2dd3512e2e4458db166014e36a4a9696227c1048c8b1246608609b20a74b45985d26a4a43c8b9264c70619b216c4587d24a528a91220b9262929231b62dc538a51522622cc6c95e47c8c84f93d1b2608d122e4ea4e4848d)))))))))
(br 112
(br 105
(k 9 20 0xa28c2a422242c65385b9669e95726616348499a4e4d412e5351f2325746482cd4526e5d8649534d52f12f23e94813e928ae4cc2a6968aa9254d5292362422423446c89094e57840a6a0de3647312d0e644cbfa6e46d2f022cb32dcad8c112e24c53a3a15e2dc979612361514dc9492f4d4968529a29389296ea99412ee57c2a6968950e62052f1252bc5489314e05735e4f8a719451427c9da6e978b7494a08812364a5211a225e24c5ba3a8f824a8fa8a24cbe96b29e5049493511b474485272fcad024237825aa64b8a511e46c89044a5227a2943792e23cbb13712e5249682546726e4952124c2ec4dd252c24b48d8d149c3451d08ea6e29a0f2bba3e4d428a2547b4a447d452a64844f51f2f25c48c9252b447d371495fc2544944aa5255ca794126a25293ac6448525350185694bc9ba7a11e9280be97ad22525ad2f4f4569535dcb782448994d4f44dd29097aa699a9e12f2d2a9a3e11693822a424b8408a2854d2f6344dd4d2c69e92513d25e5153513d024a7a9796324a4dd29294bb2dc23e0a2a52b1a7a25a5fd2f12f4948926a25228ab892604aa5247c49c6d24c8d92f474bf11f2364dc2fc94a5e1bcab8772a65897a05b89793e56c3da6a5bc499622ec28a97a426b88f93b26615e689353341532b5350268a98b72aaa89654d48f9620a4a3a5545696211d4bd1f2cc2dc498a0a3a57421d352f46c85e817c3f91f54c5742558d17a495352dc2b52f4a4d5)
(br 108
(br 107
(k 8 21 0x14d2c2938c114622c9f07f55ca593757cbb96b0b7a86a9829d2751c3782954726a4dc8701fd470304b951d4109e4f82953926a55d5314714760c890c11bc29426a5ca8e2ec872ee8d858825ca51623783f0be186518618b104694228c4b9763f84e97529d2304ea4e25c9b97714a898588a713e57c9099e15d14514f24e9a93a5b45bd4111a1129eab61b45049a97f2ea28aa49191494844d56b2942baad96d0a714a9e89e8a214a36a6e13a30a588bb4e413e9a8b4a8646c8c96f282bb8af89b89bb061ec53a7a1c44489ca4e26e4e56107b2e44f454537272a082344e862aba2045ca728c8a088caba2e5213041025d8c313a28c5ac4f48d17)
(br 106
(k 7 15 0x4582949f1714cc06f2b49748c2469e8cf1623344f49f51d1912349c9b8aa99911a2845684a8caa3aea4f41165885282553d2c49f0b348c67a32106b38a39632aaac84b8a930d2909fa8e27a5689ea822c428e9ea5215a9196545c2b52f)
(br 139
(k 7 16 0x17d0a7514518b90b292ea288909f3042d6a2ab629c8d027d9b2ec510a725e3c85989d1126482749f2f225c9ea6a13d25d234845953915aa29865148994e0beb795f1451b615a2757547c29c6d8ee09e47c30c9ca8a23ea995f2de28e94a7a05f20427a329652524b8de2d658430c258358be49c4d5210c12549d13912a182909612049f09f2c2514469728c8cd31447887)
(k 9 20 0x29c1563346194712114727e2249e93a4f88711e4c51f4d48d9230a74a40b14d4ab1862ec2829a8b1051c948ce4b98a8f92310e12a17728ea692305d2469ea3e29a3342c65148998a54c9193a5dc05d0f648c39a9a2149c98a50c954d427a9189f19a8f8b1a5217ccf977226628871b65294e13d29c4f95a8c866a6e2c22626689f4bc28625d870414a4a994d0b0a26286284b58b11762ea324874a44a5595dc15a2ec8746c27ac399948c11a162316bb95a9485699210e4d4a492346461850d3144c5655529c176439451861d464933226b384693108985d2142aa3291a4f52913d514b284fc651d419d3127e57c64a26534aa9452864cd3513d46416144c9e93a66444c9e8ca8d8c189a842a52595631295dca282152959c2a2558751422a45d83292e26446821d2929d131b6568b98509510ad50c538b99432aacba522e6a68948654f429d2315946c5dd19255470cfa7e28eb193108d8a4a8e5657530636d3527a13d2ee9f84c5352ee58a32485570c92424d45884b0b22145d89f09d1d427e4c4ab94d2b2a39450918eaaa91b2521562263b8b33241429493e10e44cbb5cc56448c274755142cd130c329aaa9290da2521d4c083a93a554a695728ab2811a3aaea534949551f44fca295723627d350588ea2ec5090ab084fa7a08d2aa899450c89694fc9989aa36574215292aa4f4a69216a413a8992310e46ca105d0733244cd131b648d672b52f33c19a514534989354bc4386193e4f45355f0af85556b4d49f28a334a0a3e90830d3d12e5946d88713e11ea094546527))))
(br 102
(br 109
(k 8 18 0x25a2a453c2729d8d1a5e4cd6f14d5f4ab04ea5a2b41529682752d44ca39392ac31533232b085598b4942eab784ed2d5349f84ed2d4e45351f05b57728e4c5852aa89896a32b78831869782247712e4e48f8b4a8eb08a383b9475852523c8b85188c8a4a7614a2ad2f12f4e42b5310ab494494494ad27215a979524b82a4448b1a4a4c49709725e5094d15a6184b93115a8b813a3c88f1024b84b93b25e559170fe3ba8a0594971869da5a5249c9312ce47c9289684b854a5a5353324a0cc4b45330614a518518ce262276b1aae14d12e32986a081dc5689993a23d2d08f49427425d7129a146c29490754fc98a8a146c58c34bc30cc58a2b065cd172bc1e45bc8f14928215b53d6f1615344bd470a55f52d09d5541134b5491124c48112f2622928995634a58c29825d2d2324c5710b0ae2c2a7625e2764c4c30a950545028897266524a68794b48c9471125155d1450c34bc99a4a45cb7)
(br 140
(k 9 22 0x3141e43283e28ab798b0ae1cc51973067c9d29d470a323c23c23ca324a5882dc25c3784b93f2acc50b71fc2acaf1262365f88f030d4512e2954709723c6292f29c2741564e8b751cd54d4b788e8498d54ec60d4713b029d8515e2fc448934fc63cd50731aa46c478c69a9862ee5248e8c31265b858caf9334d424d475ed1f16b32e66c46d2f56c13a14e23cc30e6a398b45c951170928a698618d4504789a4bc4691d2925589a9aa08da5e18c418de5da8e0389aa16c3997d30c2546329c518a291e1868b88301cc8511210c5194e3ba8e1ec9d0b782191d11d5148d976a18330a6176898832dc2828b87305291e3045593f08d5f423c8987312e5d85b93a5dc61a8e46c9308e92f1aa5384e8f612e0978b64e8ee5b84e8d51d412cc19761774d49d91d24c09a5593b25e5fa6615614224c339331569f8bb10617d27e24cc30590ce4ccab29c1cc5589318c51c9d91b126478338539564cd7b0932dd1f0262b791b16b45c9aa8e27e8f87b23c998d52c4bd0ae92d2acd1)
(k 9 19 0x13102749511e2ad311311320634c56947c5896127211f25c1428f8d52244a8b124a0c327415a2f6b0ad28f8b115e46caea62548bb4d446c1632c22acb72bebd825ca6986b38b095b29a31a3e4bc47c5ccb195b2ee535670a92c246c630ee3041434b4b49634dcb994f17e46cbd0bd08f16e0ee59d37224b1176a3a9209924a4498a2aa4c45f48f1421865158b24a060a8aa4857a4a147205310da24a5e84e857945204368bd594bb16215b286988c1a722622ed252929b85241795252529e2b449456a62264bb152ada360a7982a49472f21121324b825c932055b3151705a4a095525cad8c12a45e5312722d24aa6615e4e428626e8b95e51d312ee2ca2eaaa967584d10939561370a30bf20424a939260ee57a2e204af26e5cc3189d23653c4196ead856c891432dcbd2ec0498409121265687308128d1717a0b5a4a4c44ea8697976ad9355e40478bd45cbb16e5355b0fe2a4538ab2c41261762c4a329a176979732c6ad93b2cab789514f2e60812ac61a7211b09f9861d8772bc890950ad24c61a2e26e29a278630ab2942547728a45cb70c30892dc5a57312a2b425d172640b190255a9215e0ee49a2e112b4824cab4e425c7f0572920ee25e31902077225170954e4b709d96e1432052f11a504255170971fc9956c0a345c770954dc398ab29cc50c30b1b1e15637a6a1864989b8ab4b42054d09d5bc10c17d5345ad4159cc314f5ec504a78c6c1827e5386317aa6831a4e4dd3b09d89eaf82fd351132c646c632be5b8d147d21)))
(br 141
(br 96
(br 107
(k 7 13 0x8b2bcc50af1bc47a2e51c0a31066288945c66d234bc45c5792a0a3294295172264f84f89e816caf2424a8a78af3145685293e8b9192c428cc3029e2788f28c1925193e2c4264a51768b8b92324e8ab8529234bc5a54112d51c44d370ad2425c827cad14a648a9947464cf)
(k 9 20 0xc297a524ab9274b49fa3e09e92e2c4948988ca84a49f27ea29654f45897a27a5fa2e2da9794d04a4ad4b51f48447c9b89ea2e2248c95e0b32bc5149b825d4f28a21425a2bd4f0c61dc4b43293e5d8195792b45953945c27d4d2c62820bb4b52f47d2104f88baa6534a087f2ae0a595353d1725c9b8a7a462acb1a4249c2554709f12e51d2f4f4c50544bf27a0be6293326e47c0bb5449e8c545cb1aa62ac61a425349482b459ab62b66293d2ca2c498a2e4cc8f94d4846195e51c919274942421862ae18a51a7a18a4a5210c521447a9e16524a21529129274495470451492424988131428c274ad0489265dc409413153d27c23c51c324988ad040a9e9e8b92743781bc1b8a792e948a398a448649264f92a10228c4945d9610bb4f46295a57849cb48378bd13a2546292724c5793e234b145c2bc2ec628bd13a13a2426293e23c810579022e857a4e30a4f4579332ca6492328e9782c424258894a9e4983995e8b8a92660a28de8b9470711d4549252465d8648514932ec595211524cc918ab54c0e2498bb49cbf4744dc61827c5fc9324658c484c94dc4589091325d4109754c16244d3753458c5744cd132de31a9e88b047226514c90ae8ee5445688b2c54151c6dc5795327e2da2c62945893d13344d472ae06b2263b89eb0a9b84945294551d5314726e25c8c95a13c2945893aa097632e28a5683f82c5411dc1ba8e28e4b858b0e5dc077494bf0ad4dd5713318a898a39454f51d08507714713e6494a2b41e4c512a05891d51cb98af1dc4086313e324919166fc1245689f24630c9726e978368a09532ca5f84992315eab84f0ca0da0dc9502d97e5dc578c360c1946485d8af0e65289515128a5694704592a5451d11d3153d1530c630d2f45ccf))
(br 144
(br 103
(k 6 13 0x852b69bb1e2c6528a192e494a2899a5e2264bd5313712e6cc4dc3b95e58c58d45099aae9fa4630a594a2a3a32e4dc568af2265b8ab96f2464dcd7)
(br 107
(k 5 9 0x628b726e48c8b8a514a2244b843aa62656d2f2475234bc4bd7f0fe23d5b)
(br 139
(k 9 19 0x9a84c8a49125d462c27c8704b2bc504b8a5a324a50bf4c45d54f56c13e2bcb914ab285ca522ca0c5a7e2fc6515e32455d4115b5bca50a494a3e852a6a166a79310e24b53d04bab62b6a09530529455b49e925052ada4f40ded7a4a57820d8d27a24cb712510a2823792f5bd2d07713d2625a45ca5ab285949f93d13d27ea2923194a79311252ca514855445b4969452624f53509e8af5a4598650468ca4b8195795145b4850a890a98a3a054d452ca2758d1622a54f27e50c59467d454f4595790c299353ca193f172429354a4ad1b308762ccf82a6a49432dc2b4a09892ca9e8428baa3a98a9e09629e4e9350fa25c8f09f99f4f45145d4a52da36652c58a92a78d98545754748527c16d21da912e928732f4046498224af96605324c6cc671260ce43b26598a328612e42a9e4f92304fa9e56d3f0c192e978ad8ad92648c4b11d14f1591249293527c3c8ee28a03321d9325e10e9fb3e0ce3064b92f0c668c4fc4f966c5848c24c54416a464bd8d10a52c4194314aa78ad93e5b81184590619c56c9190e1022b8ad8ee19229843832eadb1a4e48e93d296a98332cc544112c1ab64d4a188527c21d3f2bcc5)
(k 9 23 0x2249913a0da4593121c548152ba93513a96ada2255b15b4c4a4845a3259c5bab64649b8771162ce598438ae1664698a57816eb38912bc1165b94928a52c3255726e17cc52625285289d2f52f0c509895a4dc4d4474c19452e64ccb716655c60d3705b95e8c98a9783797a4955f059d2d23a0fe246b395a0da4b45484b46510a448a5123514315192625b9374bc9ea9e054cb72752f23c05b8b32bc3b98a04190e5786911a1dc5295a2f41f84584196e2b84b02b16632e16753d9b36e54cb70b76cd2312d1bd2f25c1fc9192617202993559c26ab3866579852320be318a33145e93104d4b71132f459abe2e49692527a9b93e14527a94857d674d42da4398528a4dcd9a5e29e2529e93123204f21d2f2f437859ca798a4984f94149454c2daa9a5a6ccad0932262b4419a32c62be24d6711366c24d8f0c615b14d4648926a29212d53d5b163464c50c6a5a4d4a695a23212f464bd5a456c44d414944d53154cb747c1534bc9193d26e57a7e01dc1cc545234b4874bc4bca92b449497a3e27cbf))))
(br 140
(k 7 14 0x9e8b726a54cb727e48cc515e4945f8d70629252924d49f2465986b99e14a97929274429270c54f42bd350cda6a514bd17e49448cd757418a0b32bd570c525c1663a95a9789997a17ec1844ca989f15a9794f19e5b84bc2b4cf28a43897b16166a7827ca52fcb1a8e09a96e8f8af17e17a59a5217a17a97a4e96826a4fa5e48c928b717e35d39)
(br 72
(k 6 14 0x3149f097a6a48c438972269784ba8e49cbd2dc02a324651024dc4bcad13a59821caf0b12f45984f8438af2cc278b731454cc78a18a313d54d4f16623c2ccaf25c1922349f16e4ea2e22e126b488129a48cbf19e8e8a5)
(br 156
(k 5 12 0xaf15327ca38474989525b8bf23e1264595a13a59ad22a42b4b4a628e8c524a15e52857a468b93f)
(br 142
(k 8 20 0x57569225612a24c4a4833c4082e48d1b45187726aa284a5170d2204514892b46490a3141466293e1492dc06f5144796e2c445c9f214bd0af25e2e44696626625e5b9310d61dc8908927c21820d5325c5b89794f18c478448e616e27c930af0af56c2c53150c56c989468b8a784cc8989e5b8969170c69785b92f49cbd15308f1924dc27a9e57cb3a4615e27c898b10c649c519232cc6b8149174a110e50430a8a1dc51d5115a28a214991726793a04bd132461dc9996e24c19245c579275a4998b927c6b93a08345c45ca592f1174c4b7051a2e5f8931ae5685f8d723407f0c9162a98931cc2c4af22635c8d2d20bb8ee2e9351322145841947713e0fa27a5e30e26e27a260ca5893a12627a3589ba262fc45d2f2b4cf027a2e91a678338af2264e8b114649cb301ac4f2265b835a4e0de918a32f4a9)
(br 148
(k 0 0 0x0)
(br 94
(k 0 0 0x0)
(br 98
(k 1 0 0xa3)
(br 84
(k 9 22 0x51c6b91726e09298ad256425e9896522e26229245d6f2ca4cd5d55c2749995a13145c97aa212f2347f19d09d4fcad5a4598990ad5e4b891719d524b080ee978d72621fc59ad25c4a994961410a2fcb08a15a4b286b8fe4c456ada1172fd7d0b18d751c4bd3712f4fc4bd2324e0855945faae049674ad9634c42147f574baa822b214758451d334bc9b88b94254c25e3ba7e25ec288ba922e4a784697e0af584498b32b44488ba62a2811624c64a8a2e8514492a21748d0524cf1f45f84126205bac23e89f12620d6928a5b4a506f28a1f499055c7d1d5750cf2ae584c08a2aea0b0a8a6793a192528978fe4cc1244986789f2745993f5a46511204999eb4846aba514358b495e4c45f95a9e81131471ae978775a4ab8b49410d74bd3d0795141ae32962678892741945c93103287d264366a3889afe58d610494c45cad22fc449752943f86b89315e25e47cb70d75d4a293117e5695d4d40d72342289f25e3f91709b8d725e45ccf1660cf4f4ce93a0ee45d611122e4988678331662fcad1b52d06794a15e35c55c6b89f1fc8d27a2c2ae86ba6622ea285995a928a3)
(k 9 20 0x19e25c9f93126a1dc3888913e17e508b08c926253c448aba7a22e2cc2c5411122e45d53d5442a2a49411664c46d0588a11124c45caa29a8a489a9312c45c889192c682845c94d2e62cd5d0a09429a94f1121dd690195355449f1460a4a7e4bc49ac26789ea621a4a10e22cca787713e2245ca8a4e8a98369424c49a89d0812e4b382c45099e4c41726793a458770508da5984e8b307f2c42fcb90b14d4518f20b92749f112968504bf29e4d43b9612625244f8c90b219e2fc2997313e53ca11120a283899eae86527e9ead25e49a8f21065154908732435cb91124e8a32ea06d2642a60fa3ca5eb093709d26e1323ea2e31a2c82147927c0da4c85d2cc38821c4e8b333c4f9612e40bf4cc591722742c42e46110247c3e93d0e23684293e2cd4901e4cf1322e46d0cf21413d514cf0cf1322e46d14c51c9b91f16e9984293e08a5f9420bf45d311462252d2942042ccd19352ce1668b8d19170e259ca996d6645c877153166264b69171649888b8631721dcb490a2252d026a4c9611b4cf26218c598770d22249d11656826e67ab226e5c9491472fc8f8890651162c46b86326e0cf22d1711219e568448ee22e4091f0a527c851494fc4dcb30f24d525)))))))))))
(br 103
(k 9 19 0x16f5ad5754ca18a72464ec3245d89488605225c830c955c635232bc2b4c302b44e8e62bc9293b3244b82fcc917652861d3b46491a663f89f0ca13e3b85ac9f2a41e84989e2764cc3baae2764582747f12611a578e616b2a43712f2262382bd232262669797615a54412a164ad01c85a4f4a509793e6289d6342b5550bf91327c3b865c9f58c619552142c69191325e5d89788c95aab85d9630e615a999551863792e2662660974ccad22630c58a7638a91b0e27a1bc1bd570ee274c903792a15e15e5489d0452260ee3492e129214812b4464b111627ca74fc23a378578970f2429290bb27c6485d82a4bb13e4289702ec6f13e4bc41194134628b2c284f8c28830bb1cc3f8ee48cb11131250de2f630aab95e3bb7625212a30a578aba4a4a47714c2c4a88588a50652147713a255a91290c91972ec772469f82ecb14f4475330a914a09e378a984286f094b285ca824955117d5e44e84b8d23142a53d16b27647497a522665885946f324ad4dc4bc5d95312f48cd7)
(br 107
(k 7 15 0x15a22c14656a2e2ca49a4ead95303294a979232e4a882b48145c4bc7314f08122427cad4dcc51172a21725290a24613e528919461265d824cc5172b29311274649d125044aa228c4e88b2b454d1913e5383985293e5881b9124dc2686314a6286511d2a2aa96d262112539250ee2b495)
(br 139
(br 98
(k 9 19 0x428ad065294ac811a4988225a898b113b13b4e4898aca8651845a4aa5820ca313d1952713929649d6b04f0c4a7a4dc9c92d04b2b224ca9af62baa5a9e4fc408928499025651308d49cbb09f26e26e5bcc6a9e0ad22c2945f4e44dd3b12f08d16b2cca1a9614a2e84e54f276294ad5142e297aba0bf9711043b8815ac244794b42052513b2262cc4a8814742d62d696955226a59934a4ad88b23e4ec9f92f2720ba8ca8a27e575252e40ae2cc4a424c4bc5752c9f53c8987728c54c5691d08b1021dc9327e1550934754f27e5c8278f608e5ed2f0a7af628aa18deab8ad8b896b25e2b68ea966fc4fda32de15a0ba8e881215270b305291601e2cc6f05d2041645444f12c1bc2cc651dd4f08f9262cd1312f49c10408c3284f53c4b51308d474224408772742243b9460ca9393e5d92e10213a4b84b844d4b24632aa606512e40842a8a9f85984fa265d88e89d49c51827d2725a2b42591d1272ec4f45d91d44d291512764fd3729c102a294123a05d25c8e8ad0a523a488a71ec0815747b2824b459d1d4dc0491749c848c294a4448ca12a408a311f54c8d03d85d0812cc9708d254b90652c4092194b30b59a12b6c18b7aa649c8304f2045297328626e5193e0812ec968c292316628c8d0530412cc5195a2c414b1763784b10254d590a626e5293e1462e4a285316654d1d15caf)
(k 9 18 0xc6825c4117e164bb13d1068f8a31371763e89e9262e4234a095311f23eabaa627ca71654dc5c822c5d93d594930a2a3e448225550adaaa5d93b4bc54c102579120a756c54cbf12e5d88f8a34dcbb2f25491954c6483791247c9ba7a06f17627d1f2e41029e84584492e8f8b324d252b42fc1945d85f95a9296217e11a5642142bcbf4b4bb14625c2bc9f1254f427c2ed2524c5889294ea88376c68a7b0aa58528bdaaab597f4a425c9d0428938bd840a5e24c2ec2aad6a58428af0aa62c6f4a4215570890aa5895a04bcb2a969496b2ae44a9209d17e5da6204e92eaa8aa94612e468af4f51d15315347c24a6253d232a28b90911550912142a95d52d2904e4a715a3253d24e5285f91d15e588b584f88f0a725d55027cc912ea59a34f45893a4a82942947d13a5d8911122542ec5ed5725e8f88c8732b42551d0be893ad62149d0a513d1944f5432ec9793e15d0de5d83c84f8bb2244f441146254554ad07324c970bb0ca64a4a29223a50c4f5551550935ac9f52c3253f0951461124b91e1121431944fa7a5d8a4a5e28a17652d3d14b2f6aaa5a94824493176564b109fa3e464cb8428ee5cc47cad16228627c938b5aaa5d41bc2b97614a554a2aae2ea92a7a1250975acad2ae13e1bcbb4b423e4b8bb5fc2a25254b09392a9e8429764c51d29cbd))
(k 8 20 0x4f415a9d8999562fc59cb8864a8258c5daa6186ab869ca71975053d16b4b51f13d4dc1766297527229630d2d17e28c99a5248c29c5c8588948629568f8c311f4953d0b148c2acbf49c14e29caf49d3b16314349c9f14155ca79831655ad4516354c235230b1a3e9f98a0c698a324af4bc2da2b4c6a5e9982ed2f2825f8bd030cbd49c27cc50ab1730b1aca3151f5bd3b17e5143155305898a9193f4f415e15e5389d0ad17629d1f4bc2b4b18bb55c5ea5a8c91d))))))))
(br 145
(k 0 0 0x0)
(br 105
(k 0 0 0x0)
(br 114
(br 142
(br 108
(br 103
(k 5 11 0x9991326650860abe5e4c90a12641cd251560a11923e96a35c618438999422a45a8999864ad19)
(br 151
(k 5 10 0xc313129ea583ea529597d2da648a4abe13115126255986186488c11429293d05096a2e4d5)
(br 106
(k 6 17 0x28407d1365aa4a5c4a883a9720fa13d47c4f5270654ad410a097e21c31b02624be89faf24f4ae85aad2236ac9510972fd5f0bf1a75056b494a1087324b7)
(br 97
(k 9 19 0xa98174bf2829e85289f82e92e5f9721572d531151262648204c92626285f42ad354fccf93308dab24d45babe26a8f8558c114f0ab4fc318b72963368fa824cd6b13f2bec78b48ab141156af94f45c1d42e51f0751f446c890971411794fcb90b5224a69022529897e928a886299219248825c9289f8fa5f8a5166af817e48854aa2a5862992558524c293f52d711692d42245c8ab30452c9291b0fe2965fa62898448ab9726b86284898b0be98a408bf2ac224488b517ea28a89412e454c378bf03893a494591312242b89f8ca17e1bc54c5fa6251c5e57d13f2cc1ec6504f314042aa69fa624f4505251fcab09d18245c3055f2628f8204a0aba16e989510ab304b90c0a4a14e9e9352821925989eb0aa2aae262262156448c50ca2b6a08b954c05127459172314b4afa316388378ab3041530975f45c951314a085ca3e9f855ad23042ac5f8d6408a08a50c261459a8a9c822e2ad9d0d69f89f8fe67d731315fc674bf1ae2fe8f8cea924f492aae0b355c654a42cd452e5731560ca224c90a98b2166a2af252d3f32e1668983fafe28a0510b2294a29663045cafa54d4f09a8c907f1dc4e843a9e27e528a7aae4ccb362c6241b8de13f2240ea2a48130a4b82796611a4898a1730ee10e2a54f1fc3169f8de18203f2ad3f5fc6b14f35c274294948b893a182094c96142748117d1412a2538649662045103892e2d24fd4b09ea52379392a41162949716e1525a9728f86649f95b2528f89f9691acbf5ad19)
(k 9 20 0x558a117e1f4494b909f90e2944fd7329a56d4118a23e988af85f2d60590e228a294558972848762c29421ca11521b84788718a34823c8f90e5c8438438710612958b2b611e1ec4949714a4889611e25c23c23ca105f2e4a514167c2b68fa625fc17cbf71c5a417d316cc57c4b93513547c2e462ca54e4928b48f64c4734642fe0c529c4b8326be8a88da4298d18b0ac8f15b0fd3f13f17c5cc5f55b4951905053f494b397f2d6af8165192825f91b29a9396e1222945ad4b0c52dca9846d2b4c44fc870a15042855f13145c312a2843aa609faa2be96528a524548a2951152af89f97e17e318438fe314ab09f9662fd290c10c245c8714e1ec34816a28c872ac6f0429561bc914fcc797f098a2ea789888717c14e9f8fe1425faae2be12745c998b50b590e45ca994e0e2bf8598d29f87317e5b8548bf18a1ec598284bf04089d284af90e1a45295630a56d4509d1665ba728c8489311310329225ba5216e4084395b2fe294c48c52925354547cc9)))))
(br 100
(br 137
(br 140
(br 181
(k 8 16 0x15f18f23c52c45cab1572ac62afa2a29489cac254c4e54753ccf85096163c1425588b2fd770544545af21cd097733ea381845dc99342558a714254c45a9e2be23cd09532ee67cc78f65985084897e0ab8bf5457711624452ca129423cb32be4984ddc11730a291e5b45f859a6ea386d545285af0b357ca9855d3d2a258423c45ca15149b8c9a52ce8224a893316468464c632561224285f4a712b23c43aee54ca101554f13cb30a12a4ab0bf31e57d8b3040ae314bdb26294c59792fe6140ab8ca9b95f2cc0be9224e4652cd8512e3145295e2fcc3)
(k 9 19 0x428b32524ac9baf24c42aca917652d53266095985214308bb116d894b31227e5dc949320af2658115326660a8e26264c2a4458948b95444fc35b2626ec28c52140852053127a4a58105f15e5989f857b0230894981266a58988948be4fcc130ca789e993193302302a998b1724b53f28a2a25d9850a50bf10257ca9057aa233a2eaa8952565290528af2149d08533a10a259563025b44e9753165d842972988ba9af0675514a5312b22622c8c9b161565082853d2664a44a8bb5f4a29820a112660a968b8608266d09822fe266a7aee2fd470b3126c28c99791265dd5f0a79333044aca9aee0c6af8a8af229254c47966558634c12ea544a285fa6612e969352ee8b8a78c131e5fc2ccaf0de62c5f8ab84a49b95e5998b2fe2fd8530c2a4a582bd5314b156a396a2569982045f544b6975326af95915355c2fd4b28e326c78c78a3a6e116a5b0a266bf93530c31aa38af8a7142244142ce8be2545f86ed5f12e2ec930bf5b44782fafea893545d3158445c614b298f29ea384ea6a09314e52c8f05c8c7ac21772e4c48815f48f0be1a43b8852664c4538c1116bb8558de52c4fd5321d1704e8a545c6097e16654cb298622e13327e608a991a22c8f1172fc2fcc351c5849e97d2ca2ccaf55c53c4c5610609532628b86c51761c14f58517655510990992aea99632da17d45d474f4b288b88b87311717a50aa62a64e93713f20425cab1772c298af210e2ee55c4e93545ca70c10ee2cc9a94f4cc4c4a88811826194630222e585a151539))
(br 98
(k 8 22 0x51825d513024cad627a2e9311020971565155126a4dc19d3f0ab644989861861572acc29152564d4c5ad64c44fd456246257f15f0ab8af26e4d56927e57d492fea384b91526253c9f86756b54455d894ec2ac4e8b945c4c414e2a28baa65244c52d29e4fc99abe52c54d6933209f8ab5e5492d653c99a6e5154d15f05aa8e4ec61a928d93d2ce58cbd9722743028baa66c49b80aea6abe55987063ca2a9a4fc22c89326af9155cc4ed9d14d13329e4393f5fc22eab93330e53d8911e29a2ce594c497f2daa782154d2252d0a7a2a5349aad215325cce8a38c32cc524b695111e564bfa2a3622ccaf3123165142152d5356b028cc317c5589691e8da4213f11b4c489051942a785ad6d4dc4c54b18526240898a665140de61a420c34c44c4be90e266508b9a7628e4ec9fa421564ec90a9eb4a7224246ccf)
(br 84
(k 8 20 0x14704cd35284d29972ae6253909508b8bdaf2185291395ac19e5a84a9223e93315661c40ac20bd8920be8b8c34a45193330454c67942312604b09352f657d594f44f5510ab1821ec3082ac9506530c910379565086a84a9565a825c9112a498cf5242ce2b86b2a605ab0e3e8d514a1ac428971222745583d93f4cc4aa7615625428cbf057a523889701e91a1641ec9529c2fc4b93a6185385292a12a6192628e07327e5386f12e28d3b09124ca11692725ec8d93f33c51c624bcaae2746257755c8f9352b22756908113ada9a71514ec36e5cd6136a69cac93b4cc256a88c097917533a4cd612b227460c4e89151d5f4a45a45a56162c2ae634d289d67c17eb0abe2c2bf8aba7a0578a6a8af6a9812cab92a6742fa9a2a69f86253d4e41c41c8ab14262c54c2ac47ac226817c7d2052d45d31)
(k 9 20 0x34ae882d042aae5caa611f21c58cb91631bc3d84b8851762e4a593324c24cc35842a612b1f4b921c5f92d0bf1475acab88f13b53c9305330d491610b091eab93f0bf2aea9a7227212b45cab93954c2961585f2c65d4c4b4e2f2cc96905082845d8b9186ce92628c1f4b53620fa14c4d0b514617e5092a126b1a62b090213b584c095751433a2988a85dae64cc14c36eb494b254268d199530252d9d58418222e4aabea6a6232a2bea784aad6a48ce8bba92969454a426e0fa21c304a14ecc495709546c2d4538910c12849309d30c67a9225225a4a54d027517296ab85da362ae3b86e5212764b85dae62963983b8bf2155f09d1125d433d375b423ca689da52624bd91b19e95a621574b4a29792d24dcc499729e2a24dc67a929c91a029112429151692a22a2156b489f9370b35a48a88527231a4227631ea394f266bc9421755a47111a0bd8c6b591b07d0d55110a354328368c605fad2558c325a5ec5b06d0c4154411512d4a2852d8f2362fc5e4d51164882093d0e41264791f15e2fc6a8e24485ad512346d414f1ad6b2ac296daa762a25ad5f13b25c5ad891af46c57d4711512b0ab2fc9e8539aab492d5e4a15242fc29cc38a515e6a8a107d05592e2eca71474dd610af85a9aa1268da761aaa38e20bf46cc304490a1c49f9690bd9aa46ca718752c5a8c617557cbd8bd8b4b0e4ed5145c2fc8d4c535))))
(br 139
(br 144
(k 0 0 0x0)
(br 141
(k 7 19 0xb98fa5ec4f4b71124bcbc9834aca985cccf12216956caba6253c116678a70abaee47af64ec618ad97329e5ba821522a66793b29ecb85dca7af22252d049b662aebb92f4d419ea08a9a9e30c2f92f3144f5270a792f5ed2902fcb727653c93a8230c9aa962e69c95f)
(br 149
(k 9 26 0x9e859cb997719319d5a56d182a99b534e2fe9494f1735349aa62514be89e8b752c13d2a42662744489a9464a5692a627ab9aae02ad3b64d4f29a2e57923e5b52d30e5cc9993d5ec25a4a8b91420951c42dc5318204b93b5a4bf0de21d7315649815c710a52524b98110a5745f0b92d22dcc79890bf60c5d54761c11e49a6a0a71f4528ab12a2ec5a4932a55115129a2bc4b8892762a2a798a9897d28a172a59275845442e627a4996e49c9489e94a04b49cae945252254c129a14254ac214a0c25b91f1295a42e6204ae8a892e3888f8309732663696ea697204d2d2b095d4c42b25cc83146628a9849c60a7a2dc9aac22c298aea16d584cf5045ed6b09495254c27654c55a62a88a596e4d462a5e3423426748f8a128a608a2aa21735f499ab633c5e4bb94f2ea176b68baa520ab54d5d26a988a782e48f03991e2e48908e1645f8449532bd5b041026b5e4781144d0c2224a105097e2bca9b0a5b4a50d095109ed781bc8f254c1193145296c28a7aeece8bc850a8a18218294a9626aab9510c0a96a98a595b08f3053347c12220425c610c6ad98a0a995e3062242259d18329c5f126a89352ee504a78544bf94f54d5d2f65d457461cc0957126a99594b411ec191f0af12d334c45042bd3312723c3b99eb08a88b08e220421c5149a94a1464b8ab95153ca104ab4233a2bcab3045842953329e51453c6f1335dc2aec9a6a47858533146628ae9572a68fad61530af5854b04194f15ea5953574398a32623060a3584674b698354c54cab172988ada96a89354bd19)
(br 152
(k 8 20 0x59c1764549a9a71521764095d5a4c593f2725351f0e615105caa2b0a3e1cc8315661cb992d06c55347c47cc5ada4b4a39732a2478c52beb082a44e8b747caf8ab90ad6854a7e4a4252304a91512821512bcc5857a825494758411eb084382591e2dc5fb1617e618575574a45790a8c855847ac211e54b1225a2762dd731cc2e6ab9692a21290bf585190774fc5b9860afb066dd1921c39afe06f1472e6c58c199e2bc62d1f46454c8fad29c82e6c193b58462cab04b16e949d11395a575153153504558bf2fe4a4af97353533)
(k 9 21 0x26a2dcafa3eb496b2e654c62ac21523062e6bd9974ec1424e5331391856d23e454194b98972721dc4551f314266b0972a0862a5a1412e49a8c1141584bd95d53c584ab93b0a94ecbd897584a6a3e49c9f94528e53c2955f2d608f854a9a55d3318a664c097522aa0aa6276ada7a0710535331c4b6b325c8a12fa51462899ac2a895917b4a42f65ac9f945097604266c298a0970b753460a82b089f9614a44e48d081115314508b0a72182949521694f55114d18a4fc284295614e4535532a2b6a3e5cd4b173023d512255b16b0bb9530a162c6d1869f848a5e584850a2ac22d6142b0aa26655d1792e6938a92720591843885597f27e51c28c42ab6a88156b693d5442fea2821551584711611042248b5e42a2ae8bb91e1164e94547c10e2da478c2c582a4545793165f4458d611e4491f24e4882bc8f0af514a9893926122154ab284a508928a16b47c2bc8f28a61456d5758457c54aa632694863c8f2e62e69f8bf23ec58479454f4c10a2891116ad810e23d612aeadaa24e4c50a12662e497857454caf47c6188fa9e5cca533a07312630ca562c62c2251f1b45cc0c34bc94ac2674c49392d624d1f25c11f54ca79732944b85cd8b23e9991e18f264099295330a530d5b18b6741615ec9c96b33a53c266c2ada52a3e0ad942d094129e5446d0c2945294971ac2a655d7314256c2958b5dc2ae25e11e4186328e50499ac2ad9392a65acc502ba5aae6a989793d4a53f0af16b2c22ba1935851f28a16450b06a78d0aa64cc61850b0a2ae9e8b08a9b3a53c215295cc106b0933186ad84a92912e12927a4794a204398ab08f24461b1660a9615e1c427a5f4a511a608a133d19)))))
(br 138
(k 8 18 0x2c8a485449ea829d89d932508a3824c528a91c454d951565389d912276a7a624841532dca0a9e16e5fa360a893d2da58d4d15d29ac98a4b129d8a08a494d2dc2e45189d2c69d92d0a34dd6b14d13b16b2e49ba826185b40935ad492e4bea7654cc497f2aeb492f12f12f60c4f46aa76988a589d9492e4cc95b1aa4dd3947c5442929b854921137314990c52ac2ac544932425c8d52fa56494ad64c454425ebda622624dcc50ab28e062ad65c9535a4ab9290b746d492faa78a99a126215e4dd8109911b53d794b45254b09a96d4c46088d9312a6a78bda52292354a99295455d14b08727653cbf8c154c439732fea994d14d4ecd399952453c2d2439954c51b2fa091262534a8aa64ed2d13b4dc1824c53b2bc4c4628d51494dd2104aa9616654cb9a629484ed3125e4a4a529d2b)
(br 97
(k 0 0 0x0)
(br 165
(k 8 25 0x69d3d23e9d8b4a8e4b49a88d0b549c9f85b97216e3089f96954433d2b14f27a4dc355692562d26a8e6574a796b23e4ac55ac65ec5a9452ae0e616a8f92f0da94ec396b182a985a87d1512e49585a92f16c53c8f8b5244a295720c2d454c8f96719e5a44b8a9ad64fc2d52b244bd95728a304935246282ce4e8cf112a48b926e4ac608c52c28d857c3065aaa24f4d531653c4583b92f1833269f92b24c9b849a3e0d527422453aae314a88ae91f5ec5ec5331a22c4fc4fd3d2ba6341c4890d5274468a918a18cb554c02854160ca393d354ba92f19353c459375a4731510a653c3189d0baa82b488d26a314ae98d58c53cafa36989392522cc99919)
(br 143
(k 5 11 0x2a609f926c989eaa25859324ea99634ec97826a5296a53c9f9874c4ab92d)
(br 140
(k 6 12 0xa11451424c8c12622ba252b096a28a285952820608b329457a7268c9d0dc9315e1730dc673121441846087112a22c5094aae8bf1610935043884e4a5304509521162a4294399822bc9b8bf49d33)
(k 9 27 0x1795444a8fa59c54c48810d6906e54d51284d534253449cc197314658caeac2514609392524840b72e53f2a249c49c57d79127184a896d2841225a4a119e56ca7ac228d411792ce968c51691790ae8e6b494f54c1fc5495d2a2b18c9a8e1533129fa8216a07d5e53560c9785d85a8294c0aa6bc96528eaf9412b659ca7b0e3069685455f25a13f1816755f25abc8bcb2a25ac38c5a9e505730de22c94a6217e22424ca9867afe122448bf90ea48a4b162765dc5ec7d31a29c9d16659494abe262c38a09162644bcbb93b5a57304c49d5055b2ce2625a818d8d53c18d2d1721350a9284a788f342a49912b65645fc604604b70895745d93557c2fccf11a17e54a622629c826a5a49c94af22920992a54113b4e4438ae89c93b504b704129493ac205a62a3617e15308755d4133c93816ea08a92fc4589916a2a2579274ec2aea0ae6126b58989490bf2ec2852731656cb38a32e6af8292a8a7649cb486f53c46cb18bda8254c5995f2d65cc98a8e1314ed2f27e9e80a55755729a9892702695d4c459d2758417e5288f15f27a5e5610469ad57c6f18a9c84f4a94fc5341265a4a913b4e4aeac22d2d29274a41391f5ad0578732ee2693b2a457d2917d4fc5fcb98c493d5841f4bf16d29a2bcbb91a5283790e15657c2bebd96d2aeb98c527e2fc12a5497b0c252abaa0a6623623637646dcf1bc15f12e3f93d32e67b1a58442846ccf2c25aca9af605933d270a94bc2ba3196b2d251460853854d5d14eab94f2da4b53115313d236af9612da49ca2a8217e9084f5574a53b0b515e6288da6a9b8a09332ea1894ccaeaae2da5056113115e25cc52b249c15ea889aa822a42852717317e968578de2d6978a0a7e6a8b09815145245252d2da4f42dcb92b23157d06a94d504285274842ac5053b25e485370a69524fc9795726e94813309758ca908751d412ae4849b99e2fc2c6a091a19ea98c529e4bc9393546d2b))))))))
(br 96
(br 103
(k 9 18 0x32e24a4fc23d4d2ae9588ba360a346c5a8c316d4ec524c54dc55c8dabe1364fc478b507d26e5f822abe9984cd372721cc61a320974dc9c81752924a4f49c95603e8deaf97e09b8874cc954642a49c84d8af174c51190da2fc558450a21523e8690b2a08948a8aba5a89584ca3254c1f51b13f13299942be8a087d12a2d4a495f04c96a49c4d8a963c31e99a322fc4b0bea82141234bf0711528c82349094909b21c54a82464a1099133464b524c156378af97e11426e9c84dc8d4a47d1712641bd2108d24e5a84dd6d30c8b84c85f9372a4574bd95332e45d572720a927299abe2f627a28ca946c5a4548e25b409699895ad22641f4a95444a44aca91424e46309caa22a426899899ad29491aa0845d571272be54c545932821175453907763c9493f26e252ab855d8f26e54a662ae9e89f93d4bd192945944acc52425849e81f4ab4a48b89496a544c7a6e4cc23d491636244f57f2a65cc63d2b25218a5b5612ce5444a52513316d5446293f2a69ca82256142548575330a12ec548975844cd3f0ab2e693850a5e4dc18a8b8a8aa69c8abab68c89c93723624a46d4123254c0d2234529525745453924e26e8ca662a22be94829a424e5132fd47)
(br 97
(k 8 21 0x9294b22e8c86b1661c43e89296a948731722520af0979224b94552c52c8d05284b8b0a329484695ea59352d453a2e58d1f0a586b464b993d2ce2243e9562324d53714111947d6b0ae88fa66614bea325143e96729a4849e925055ac25449e97d5055b08f9295053b13b13b2e4938c2a3e6b88c93724e2bc9f93b27a27a27a22e15eab96927e51519262a5a3e0d711f2bc538b30de2d5191724dd331565255306ba6e8a89e8a0a4a8d857826e989212724956912904890a625310a28c8409195f44648d25c25c3fa36232248af8254b324a8c97215e2529e87f0b38b3a965794f1311fc890891641f5490579129281e9721722882144b03a8b22e88109a234528295570b91149ca622ea15c8902b2bd192ac0711364f54b4a422413c4993654492abe112b6898a9227a9a855d291fc0615747f0d6087136aba7e07f2ad4f0ab2bc0992e49f9664ba321591fd212d513)
(k 9 22 0x830a727612e4c92610e5a8468958a8aa647c9ba324f40ee9d93d20c8d849936378a304dd1306f11a4853b25e2ac8930a6444f5610b20892349b8fa5b41564dc9aa265a54909da2650844ca124a4ec9f92f2be47d3905593952c494b50e211a4fc50a2647c90a2e1610ab49411e8f8a2a4a31ca145c599372da52422e929292da4dca493d46c4f4d750454c6b89910e2cd2f28a126ae98729e5054b12b073146256498b326429a8e49451cb52c656c4bc439534cc5049995611e1522144b8b20b239828c4991e28ea991f18e508a7a5e13915d2be49c872e650849c8f2d41d44488d2ac10e47b7613919a5099d16c21c408851522351f4cc21c28463c8f019cc72843b86d05923c4290e4983a8508b22e64487714e2ac228e6169097b1657d531cc5b04490e16c10eb09392d651cb98ab2853352c20428a47a661428f84789e94239850ac227a948e28b855ca116a31623423c6695310e25c10e4c8e65087124c15c4796603f0a794e438b214e4957711251c14c598c72a62b9561561564fca12a6af8448238ea1343983691a1264f47104525c2ac2342a8e611e4fc5b0ae1ec1146d13d1c4a105a8388870b65089723c5f04395654d5f45d13464bd0a58c71728f91315624e35d370525212f52b11f45d15)))
(br 92
(br 106
(k 7 12 0xb58b704d8b75e49eabe27e2fd510a14bc938c382d4acabe6842d5471fc1fc528ab24a97852d472c60b524d3b06255f2d5131164d8419535a49591b5042ad5d15f22c2ad4f0488de2ac52cb54bc08b24c24cb56cc35d8f28e9d85d93f226929522962842d29f915504285ad03fa82122928971165f8a09530dc2d2a089a27e52c4fc6f4b4484a52dd31)
(br 97
(k 9 21 0x204204b72622664d95b15f54ca8a2e5f89897910e454be96b4b45aa3e1410548b75051f139544999272fcaf8b525a4dd3b2361451228b97e51c47d3f24e4bc8d8a69252d4a493152c9993b25a4dd290a791f5445f85592d2d2a59372c20ea0a392e1d45595d57c4fc548ab292454bd95118a4dd4b5a42c2ac8a88711525fa5a07709325d2d2944f452d5107f47c9b97b0810ab9251fd5d2962c2063224bf27a548a557c25c529361364f4c52d5310438a992e37857c244a92ac3883783e8b31fc97136968378a52e24c454c4babe0fd371370b08b4aa22452d25d1f0890ea11f25d4d03f9121521fc514c4544bd15129424ce58a53464d9152fd2944c49cd713f0930610a91562883f90aab84ea722d53133a0932fc5189895622ca509c8512c22953129e09d58417c712c2b49615743997e21c2a4b096a34a55a620b555ccb95b0be21c9fa3e08f97e62c33877294559732269c84391f4bd3345c29497055c5f4fc2441022453f1164b82ad574c5133146b849453c1c49713c2a6214584429562e83917a3fa2612ea3805d44d4f27e0e47f4dcad9270be4bc8f96658c13c224bf05f8932951f0a523e2f84892e12f5a44b8612826b876ca54c425cc50c50774c45a4bf44c44cb59832a663cab92726e0a29791f28e2dcb309c848a5ec592926e5048f9314fd4b46418a0c54b49f92e2fc4b44ec9f88128e5f429464c7f27ea889f93617a4fd3712d3149757d130e64e43151516e49d21)
(k 9 23 0x25cbf47c8d8aba4a29a0bf2dc2fcbca9a9593f097156928891664dd29292024c509a116a53d4b4bca5043a564e48faee28a31462c9f97323e25c4986380d64b8da388911423169fad2a596e18a514a5ab658c06688a21d6b23e4bd9d0962044d825ad62a462cab10e31c4589d2946296e14444a662821c4b34642649e91f4544ad212260b8a4a3780a9ac23f8912825e52d24c44c9b11f24a9792712d2dc47d1725c14f4b48b96925c4b4b30b75045289794126e959151ae5587108fa2e54c9d91b0ab4ac47ca526e4b40caa689744c8a9272fc32214f1669693f545132d22b252c599692845c51b0ab05252d53d514542dc52d2d14b4551f05294d27e46ca997e4b55f14b13b26c628b745d1f2e651c5596b24e11e8d96326654cada8222a9b8d74e412651c9d91717e27eafa2602c2ac8ca898354b54d2b65a426c62a2a50449cd748445c4988b8244970bf1c44e9264dd691771b45ac558c59269f85b92f58c31848897a7e2dc1510572c23889d2242dc6d2fc514a145c224ab4cc06d2dd170b752c45c9756c5a447cb989ca7e31631450a6614238a2e27eadaa623e25223c97156093156b09ae24a5084b98a4fd2b05753315d47c408ab0710de35a2e1024b824d3328445c8b0284731262742145849d08a2647145c31a96528928a12cc25c0e22448f07110e12d54c9328428421c971b425c89091314244284a52ad7709914722cb31392ae2a6b8a7e89a325e847d4b1394bc9d8478a527e57c9c8930b4a82b985f8438af29e9595f54c53c398228bf08329417ca105f0d455a6622c0e22f88604e8e6998a9a723346d25e8c854d4d25e47c9fa7632657424d2d25e8d84ad2d12b1b4979692ba4fc9c896a36484972dc0752dd2b2968a8a0a4a44d31)))
(br 144
(k 7 14 0x12712d09f93944c16b4d513455372f49788aa769ba2a9391b25e234899514ac08522a899562a257d4713d46c979aa13529c5288d16a9888998a1361364f48da823544dc6a96a2fccf0af8cf1668d899262454059355410d25a52b2665b917)
(br 106
(k 0 0 0x0)
(br 140
(br 84
(k 9 22 0x54c08329471142b4893020c4b62c4089d0b98e239867c5f08f1314fd8b244669270afa3e26247ca52bd332a632ac299873316266564a51222661f8999022669f9470b094a17d3109994ab9ab615e4bc1c43994a53c9384ccaf1ed2b0450d64b96e2cc9b91312905292619a28e544a5161505331292c22d49709793d2ae495294fc584a345c4bd370398bc8bf8a5a3e52a668b89754c2c2284488488528e228411247936b4a2e6149b93f4ac2ac55c5649c9472a655a7e4dc948b1ac227ec28245532525843892609f99d54cc5aa22da6744b985584a544c14614aa989a89e94a99a2e18c54cb70a523ea584cd612c628d8b26ead97a17124435d2934254498859ac22140bf27459ac21ae2ccab1294fc9389896128e2d448a6ea58812b654c25c14a2ac44969122ab951272be8418204bf47c5a8ab18a2b6bc8975842fc17eb09569881b55fc4aa624bccba6616e4c58b098b169f8970a527e8fa5212f16455d4b04493f0b0a96b4b1653cad97e2bc4b89998a26617e266ab92f16e5293112e4fd1f54d1707f0590558d60d652852922b48409374fd7908e0892acc50b48a24b84683b81755f1fcab0329229b84c8e212e1d8a785f15e2b83f93a598ab93709d5c42155917f052b62166ce93955cab042aa64dcce9020a511a20426b3a9480ded292960c4dd5d13d1568b94b272ba82284b93a14a558074a54a4156c28ba07525c5598f1341348105d1261d4955853144cc316116a0712ba2cd570fe14a5a8a8932a397526e49ca093f03884db464dca9a520c22ba584105570dc1bc71294584235390e22846b8a214a126bba7e17e47a661751c49fb7a0611424fc9ea666049ba5e1accf)
(br 137
(k 8 15 0x1471170d64082c9225c53f09708d1391224ba2e11e1ac935dc45cc508d2cc17c2ac4e96a1562cc62b0a0a28ab494810c22cc514912a211a28e604ab55d3f0579022445585594a0a24b8cd5a4c309d12515f514b895906695f5149caae438b517e6545394f15d2b28baa64dd3f13764c24c43843a7e2cc4e8a3a8a4dc97157047af227ab8aa62720c721d6d58417954cc71229f8b328a4dca509c81fa7e2495709149404707e63a7e23c6d0fe28c4e49d16607312252ac20926695650931)
(br 68
(k 8 20 0x5588b808752c7345c31aa65e82d54b2cc418a308b819c9718e4f4b9a961cd170c6438a3af22ac2968baa65e93116649963053d5345d5b0b492610210e2a24997a184294a127ea585445127e204c332217ac095b0c514b0a29531cca11366446197a0970b4a96508c311e5e85e936186628b9aee2bd61021d4b1cc4289d16a1066194a8b8102358af30c478b314229463ae21ae314509370814acab2642840e230cb50c32942965a939043a9629cc711604eb12b084998e5449f9362b66284c91a334a112f17e1bc5788f2ad1708f8bd18a2ac478b31424cae24c53304381ac3931c4789d15656c09a51c9381d5853318a2b2a9a2e5c491)
(k 9 24 0x2962ac10213931ca524c29627438a2ebb8530b98b989752c0975a4bbac24e55345c730a997326ea5a7e24a204979465e89e8b08712f4928a396a5985292f4c4504b5ac602887b14a95a2ead80669564bd6b0a531c4926e54cab96127209b4d438806d154731360743a871584a519a27a9c8d08714fd1707b494bd13f2cc98a6625e31c28a4b84b93954d6905daa69880c62ec5147367493aa664c0b56855306331c54d931392d69fa9652814a31c730913145a9252ae9585cd2b20ca2ab60b4aba1b4308f61cc63927091214579391610b290a4f421cbc9564fc5fd5128ace89103795e26cc5ad20e66394a06229417c734c4097a963dab64c42953f24e5aa665b85c53303aa4e14a5d843892141266528e22a24cc515840e218a2489b5745daae0d2ba85285295e9c99e30a49c184508b0aa2504cf10a0942ec4e8af0bd2d44b8850a119e2bca31068b8a7a5a0b08b25298122e494a88911425585cc4294a14aad8930a533c24cbd2dc25e6787315e24412e284bd45c510a099e2f45998a2ee334488af0bd2dc5d81ac8f97a11a5d8639424dd3f0498870b68b942104bd0e22ec318af1061ae0e235c9730c12e1c41223890615728ea99932a25a4a145c31d2d2dc30c5092a52825c30cb75846393756c5143696613a254284b326e3343295602f84392e2543d9260e21265094a10c25c9f89f8be4184b9568b95b045c9fa5e25c9bb1622e56d1f30c5996a0b08971564fcc313954d172ee2ccb498a33d4b0b718a2856309794a1ec294c32b62dcc28508b514e20c57817d9316a2be16ab9951574b586d19a9f86295616a0e224e5a96e5e416a4794221c3b86689129c0e65098e16a23e3995e10a20437883045142399561561c4578a730c2046188719a31c952951705095d2d4294458c21cc27539061142c289c8a214a578c533c1645a8a11225646292d16e2f4b34cc99))))
(k 8 18 0xa8a2e13d224234af9692829292e1c43348982d446a265441ac8122445c71534181495174fc1c48994a11a8a97a2549888b898a562cc8a94909f8732568ba4a4b4b715f04a96e8b93b2d654c9b92d1610b48b329ebd83eabe9e89cae214d27a3a8a511a4a9510b48b497e248b515f1c4534d09474dc42a628983589347c891661644a8b5ac224451c9d8a58812b2899561a357cb387d0954c446c51d4b45c5b97e296be8a78bf12f12a8b93b2365a84b8b38ca4c45987d2e658c9da8213a9ba4a2a24c49b97b4546b98602fe26cbf12559d310c21c55f0bc855ac2c48aea622c22d57b0bf694a8a8262d3325e24a4c4979570e25845a8bf4ac5349d92f27265c939532569b84dd3144ccf))))))))
(br 109
(br 140
(k 9 25 0x28657cad0992c21566849f88b98e5685094e1325ad2d04495a45a6a08f45c4091a26645cbe88ba7246d471394f44d49994756452cb089986f0a3037295171331c14bc992ac2864cc9a8be932508b68ad26a3498e1462da2cc3588914e132968d92ba09991756c5291a609a10a506b2646095a9a8a19022de19f50d172c24949e947565452bc51456c2344ca8a46c6c8a95b49798d0ba25e9e95d50425c0a550c8f8b32b492899153614a08c10a54f4aea8a948bd03488d92b2ad4f06f5944fc999251e426431656933454928ad0f220c409871165c4af94f26652c6d5644f49fa522ca9684285594f1bc298991165ea5e0ae11434a8a11b22a106a5824a5eab2b18791524e52f2ba51541169272304ad95d2662829f823e529292564bd4f12f224499330c1acaa2823ca788abb8af1293058f052ab24a453c52a8214aa284aca51454a4505395948709ca5e90a2e5c83160ca236aa8a525ca195b2f49aa5e2bc0b4aaa4b84091b2949aa5ea7852d1b50420cb197209a9251411324951514a4689a95a15ab088d8ca0a515a5e89a1065c8599554f52f56447c4cc1e499a723996b286a2817aa785eac627aa195d2f22cd1b1692b496856a8a1828f93302b4a5166b489709a614608f2948569290a512f4a4bd1434f44696d0ad9772869a8a194a15a57862a8224a94a8a23e21cb945cc312b2660de22e504564bd4cc295631592824ccb0a4a30d2f092ad258c0d2b19334fca0830ca0a96a789992527a60897a5628230d454a4504ac85e9414bc4cca528a53d1b3342725c91f121296564af92927a5ac9a9470a5116a197a11b5dc599420b497a9c93d0de48445535304d7)
(br 150
(k 8 19 0x54d1f16f1b24cd452562ac8a82f446ca553c9a88da824948a84d54511b28a33ca509728a628d90a92f48d05ba3653cab0b32e42942cc8d9212d2a29250b35045e942978a689b18646c5343894122a022956454992729593304091a0be5b8cf46ca511b12e1361864b8f22acc50ad11b1794849911a2829c8c524a4d4a104b932132204a51362acbd07325ca69570fe12e488ab22a8d89b27e4cc26d2b15e54828297a2a22a4385e94d4842ac832e53b0a7853caf2962f49718697855890a8651430d4d1668d91f4a44bc9994111b53c25c46cb09524a49986194a2e53b33447c56ca1057c6315ea188d9665c8a7a76172669ae23e2f22a41e45e42a47124aa08bd87f07f2a54d46c46c30c812e446d394ed31)
(br 85
(k 9 22 0x8b82f56307f2b699a5e22e2dc979590fe4a4570a922ecd846d3b1334bc8b8470b725e45c6308a9252a48b87f25e2bb125444ac989392424944c95f2524d845c959155349792127229c4c9252342522dd1b22a48492829a5e11a8b8a75544a425245c7d16e1fd1b2d6166959212722645392f5946a95304c48aada2669291a24aa888d92519e29c4da762663656d19a53c8d0b91d429481312136bd82e6979332e2528751025ecc487226626c9904da665e84d8cf11d1712b08b95e3344bd312346309da4a45d5f0694a41365e8a50b28b325ca98794a453c8b93123c6b952a5845ccd2a6182978b9132628a592f22e53caf95524a4853505c8b1a6205c94a2a51b4ac234a288d94a3995115145458d251631651cc9599a1721529895153c4cc56d152bd2f13614a12e5b86d11b23467846cb4b12354d295d27e9892516324a4d88da2a10614a5488d136bd82e65b94f11a1fd1b2c656cb3abe5449989e8549392de4ac625155cc2945494623699a5e9d82cca919e29410423c971661723f94546c2ccc19392e654c99813229d4f2565283e92e2cd1b2dc494678a526d2908aa764c44d88d0928f22e4cd314455350b70af25e152998a30de9d82948d1b49f89993631410a26ca794a11e3685198a2a4b90d925c29a5c8d914225626c234a3294aea8a27e4cc948a684794a8d897854a36c484689213692a6213b294a299e09da664a54d24a46ccd45d41)
(br 65
(k 8 24 0x6185b95f2a626ca1a524f446d3927e4ac468b723e9486914a264a6943272146908aea2a54c30d1b1aa16e2b44c9212342aa8d8618ad4a4972569d86a85294f0ee61812254a5250c9c91525c23647c4693153c7d14f22c29a548b322a47c98aba11a4c987256a584a5a329a9786684691b1025484093a364628d514a28c2e4990a916e4ba8214b25e408690c146cad8d54942953522e062a5ea288d27a2366b85291733a22e46c711824e45695d29647c909254c4504cd09112e3346294b1460be548891822b53b08111a25e4ac8d8b3294608598d707f2e4990b919a928ad242ac825e4942696e274638a5504d50b31522646b9172964949093b4d4a1)
(br 80
(k 8 19 0x2868fa76564a994727e4f4a59391430b34e51b14e4cc9591724a3543152f1250a5276172a58b347c172514b718a2a51b08f94a5781529797a314cd0af0a598e136a289593d2e42e4bd2945cd3f0a53343347b19e8b812ea795e2cc6a8bd24a9a82e51f35d4113501789b234baa824ac9e8cd84d99a14c9c889204304a508122e46c2dca51124d49c92e14a3125d5410a51175d4609712b28d93908d49490ae614f1894f4b693523e26c92a822255504ed255049e92b26aa58ad0ea2826aa622820cd5048b94f4bca9897a3612658c14d1b11b50c9c8a7a4a54ca58ad4c4236224ae89b27a2b4ab939286989254ec494979aa22e5153511725e1722bd3b1822cc4493119a2b51f13b4855f)
(k 9 28 0xa282251f57c9e93922a112305290b946c09f97a594a98c310e9d97208f112aa94b2f6609521eca989887b0fe33d4104d99a57a52544a18c515a2dc6a81fcb9264538a31bca384998b4bc26c5053345c28c5c8408911aa5b85289b50450494b3612124a4db0e0a52dd730cd1c4186668992da204518d516e172a08a71fc5cc5755f50c2b46f0538b926c56a9615f266504a69252362dca1a524545294b22e28c4c9520da628f22be1823289088fa864bc172afa523f8488ad14a5b8669430de3894b2a231451030c9d1aa21c45941146294538991e43795329654429e9c921262a191716c195350c308f91b0de4cd4d292664c589d89b5bc929453345685bc5351b15a98897917454909392ca5283348b93a5e89c8b3262a98d50711662045482da208a7a2e54ca909a2f4628910e21654d11b214205251aa4e46ca821824c8a2a6a4684bc5cc97ada25ec495118a3985e9261974bcba9472c24a49c92530c4bcb30979254ed5f03e8e62cc4c8c356c4a430cb18c51262cd2f272aa80f6b08912765d49c92b25e45ca915f29e5b48b9452b23552512f24a514959171544bc71058492986949311b24e49593654462a960b09522dc3088b24a294b98e6152598a592f28e56cc31b22644bd175045195328617a2b45b834aba22e928ae96635ca98bd93b25e57c9c93116e2345ec7130c25e6188d70c262305291ae24414a9891ad885b8448a7a4a4f4ae8910ca584a90d51c5550494b317a5487114a2b54b0b76345c4294c316635d412d21492dd450da102628a30fe2724ecb7a868d88da424d497))))))
(br 103
(br 148
(br 107
(k 2 1 0x51cd9)
(br 137
(k 8 15 0x5754d2924e4a894312b5855524a0430a554555155234938aaaee5a89918d09b14a618909564cc5f8b54dc54426d37151554b0ad2286166b083dac21f55f0d2604bf0e213354537133042aa630d373045440f613d5f1515a49597e26e584b9a4e455311252c2644a88a887f4dc968b52b2aa9521274cc1ed610a9ac25a8938a6a6654893a2e4e40fa3d8652a64554332450c5a4c92a22929383487d2c2564a8aaa54c2a52b3641ec304b51590fa6486914a26cd1)
(br 97
(k 8 16 0xa51952b2294a096a11a232938b525a316544655312829b824a2e25a2a29b84dc5a9025452704596a4b44914a9d89683d94d282a18b09314544c56954c25e3882fc329414dc8c92d50ca309d94a4dc8c838aa212a23226e294bf50c558afa4a5353113749d332a49085a8428b592e595370a992e8a8b52a29b93305a8fa16a54c692ce4fc2ad335053b13b25ec0899aee09fa825a89995624d310b08a52d4554ab2a657c4dd3349c262a18a094a5acc0a326085f8d7902264989193641434b41c91a58cd1)
(k 9 20 0x6912b0de4dca52ac4dc504a52665f8504a54b44cc8d133116649522b42a42596a1926dc5f93733a0fa26e3f84cc692562942097e2864ac9726c0fa99a4a2d4c1060a6e0a94ccab16eb994325614a9ba8220c1c49715a2d40590cd412e257c609924c810229541305210c12a24384b46094a6882953309907d2ee468999362665494330414aa089b20c50d210b525c25d2d04ea8608b5052f0732a45b8485414ac585790bd8fa999920398fa648654c92744d86494a6895e16a14150c50ca54dc8b827654a822342a4a69512ae5284a87d0ba24c5b89d11a1531412ac9d9521829b94a2b4bf03b9525aa6621c2ac26e4cd3b5044956915f2d4a195e0a52a40504a9574a1b46144c494a9982ad332bc2a53725e8c85494d0a929abd92f1a550c29463d1728e5046cd3315115e5485796e12e2948b4652b1331331374ec2f69995e548af96e2822bcb193312ea1850ca0aae574295334645ec0e2a089550d1508c94325e535410f62328a8e61664ec998b721cc91b2988bb9891434649b88b08d2641f52f13345c324d1099a321b23442d49992f465af0d159c2664d97e2d654d37052a765ac5245fa661334bc872a66489e25e25eac88c9371a44656b12f1f4b385752f2ce655610b5266a182bc9baa6464cd96b2861a23243ea5e15ecab8a0d2232469362ba4b49b9752f2534b594322ec08ca05688b9824da664b44ccb504ca663e8a1aa609b3053b13309750cc91b216a438f60c11fc648bf23216ca994345527))))
(br 139
(k 9 25 0x5e461af6624508712864e53b18a2863153117b02ba661332a4a197e1464b88d0e22853b1861062a462a624d82f6528a30a15149b12e234a18c5264136bd85152b266a88c528625caf5045a91324e2862865e460cb99451c4aa951132142d2a86256ad8a2ada142ac92d07354c9e8ab9432a497aca15950d270995c41b57d29414a4c98608355c57951272264a2a8228615263d5d3262649c85549e893a8a1ccab941294b68c30c164c54868ca9282624ae97518a2b4504c14c5651415c5334644e412b50c4c8ab04c94613d5cd3328654a7618c8c850d3b1cd410a104ca825853b5642b250c9988d4646094d1395542d47149c4ac4ad7705f0e6a18418a92363054105107368d331431529d8468a91452ae8c93b62c465270a9342a6a6213b55455d2d12b0a32ce56c4e5535142ae9d93914618c284c54b44ed335042829995226654d191892aa2569d9332e6a182e64585e28a25e8c90665c558972ce9384ac8312e1cc13a1ad431dc295331574ec1dca0a5a28ca98298b094a27209ac08a5075234968c524e228a29762868aace2e62863b93346411523440a862742745b09d0c6418b9a7613b20c39846a860b64594a2fa62578998a185492b2f227539143234cb97b5a4aa84e5592c254d6d13149c62a266482ce1b44e4c90834cc5f464946132468b55048994d4ec15e2d44d88d9925cc89a76ac96906494a5c4ca8a0b025dc5056d2d22269c82041cca513244c64a764fc4f4aba72aca5a152618a8a4e464d1)
(k 9 23 0x2c98a2942956524e4c430c5a8af2665f427559055d4146c9389385295d124ba8ad56422d3328414a046a42a188130c57957564b6933256504991ae8c94d0b52662d61649996e2cc5744e51b0599330eea0898a56464a913150c90854898882184908a15644c45a88cb46468a1a8a1612364cca2a82c68908285332a650d1922a4f5272944e4a18992924b496ae62f6d19392ae3965ed430d1a76ad9631664ad4112d2ba484b516d0832ee6343995f18aa08b30bb58ca99435144ed2708ca865244c490898a322e6464b1a822c893893a62b0849c4596a1069daeec3893a6657992978618a3a32524988908bca62958b495f2924c57128628a648a493926e9d84c55d1f4928af85253b4dc8c8c32641424acb597d4bc30d3b2c2186a495108a9212da524a894513251cc3465650b286195226eaf8618772568d85498a4644849da860be6ba5e26d4116529224e4e4c90c94eca8861945276a09314ccc12261194ac2cc2d52f49c4c95126244cd91aa05b8bb2364d84dab225612b28c99266294af152a09271aa16618652826628c9915b2943fa762823c8a926c564545392bc5446c97b49c4ecd54b429449caf2d42949b9390a893257c929652421a4549892e22d4a144c2842d4a31662dc4ac25a174834842764ea72272282969152424c95e23c2bc9c8a92aa5cc9693749cc9099464d1)))
(br 106
(k 8 22 0xb74943189323e23493a624d54b2b64aca993325a97829ca0a624acb682bc898ab01ec6d4ec4e85790e2dc274ab29d3102bd414f42249d11a13aa494214a4ca6a15114f52c93a5e22ca09931315ccb58a5aa656c9591b226524b945424e01f4c92ad5344c4c889a5a2d632537050aaa8da6a0aa854cc92ad1324a9ab0627a1872f2899562d492a6a2dc419425ccb59632b6af82625e45f92516a265134d44c4b751ca689a92527aa081592f4a12a62b5550aa9272925a4a153c4dd451ae4c52f0a096e5ca42093aca555211212aa9a8524af4940a12ca9097915e27e2c86b12b4551317324a938830a14ed2d1490a144cc595926655537344087505272964dcd9)
(br 139
(br 140
(br 100
(br 152
(k 9 22 0x9494108704912c609024b4b998613d214ba93a0c312c94956998618be057c4b4cd532522749105489657855a6a53c574c4846a9e4d52b2b62f64b4aa95127abb98928cc5846ae62565cd5b28260c2a295aa624d6f17525630c0af6252b54d4517731251462431ac48a5252c9a661894cc71176674b9029412d531515648519d2a4214bb0c4896312ce8d29e8565534b42a69e92928a2a4c305d53d4a4a293a13a176a291a2a6b8a260595545c8a51420aba529595b18604b2945c8af05d30d332e2ae84ac850c344d3503a89514a5c44e8388beae89330a5149ab5a0be1415d4ac9212156d0b68ae26aa08da1861332aa6185f2748986d6341469589308a6ecc599b2b64fca29512a62da30c54c114856242bc574cc6246253357c266684bc8c54fc6cae296ac21772e29988d13d54cb78aaa8a4b41565145c56f55c14608ac193d5c455d7910a51446aa6544b089d44c55ca99332ea958a9899ae2caa720b785bcc1a52a9abaa8935272978ab855c4485b86a29450b3a4e8c5061aae2bc5a861a8233aa895b061aae3657104a8528c3174979395c4174c18bf50454d955842e22e9720bcaa6abb16ae8508da1292ba2561a9392744a8c51750c5234a79512c25758d5145dc0575dd575d45b9472e213f5ccaf853ae2544ae93954c2ba428af912315591722b2085484acaa638655d792eac48549291572be284c113a2e4215892ea4cd4108915f55d350af95b5dd454f543)
(br 96
(k 8 17 0x5745755326a4693d0a89424cc8f87713317415d3d1890a8a5650d7d08d6346d02848d0dabe93d29415c4f4712f4272468bd5045049151411e9984cd5d17e2e86d04aca5aa650cbd0baa28515334f40e2aa8a0a7a48820ca12ba1422148712246815d2848d18c9e89e9562965744f53315caf49c2669489f8ac94b4a45f14254490a7a27a4fd450b997a368aab2a1572429e945256beaa62729a85549e9390a715448aa6c48a98aa8e62289495917d54c52c6158d5148d44c12f4f494a8612e4f51f040aa64a4558aba8aae81a8a288d12a4a5435f41548f8a50f411c17c574af50cb091f13458455945164c3)
(br 159
(k 9 23 0x5d45d2663444cc71132504b082e25f5531211a454d591554e5431551552f52f2520d12e247c0c55dcac9712a6a78d2485432b618150c51a5e9e82baa992150c174692c2a294101b4aa90a5855914a99897a5a25a4bc9c99d2aa47ca7ada28254c97a965c8ab8d285f4592964e8a1aa62feaea5e2869084ea6a286274345754a4089554575335f4a58675434a48d14b266b08a18b08b0a869a8c696148450c1a29a93a94862c8117154c6895b296544908b92ea2ad3d0a193a584ae84e94a5b45c8ab2969ca9e08d2ae5844f45d0894cd5927247d2d0ae89916e2240e49727455c710aba3e2e8871752ba4853d25a26a4856115d4cd4530c30c54c30ca72521864e8691060da14a5f8c6186d78b70932e5430ca5b4a0855430cb929e106ac95150c265292de54c5e8be9295ac2ee168430daa2827555584b692d244584a997911a30c1065c45296aaa95d27a544ac94115d27a94a9618925218c4694152c2d452c65d2d376b09a32eaa999309730ca78a9ab65fc52ca9ad64e48749c3029c8b92da0692ac5b55355c54da72b2286242a99395542e25e4b6a725652d01e94a544aa85c9025e5572ea365391a22444e5712be12eac85549cae268454d7331a51caf8618294854f45557555c2ad512b2908af9792aab68242c48d230caa8734cc55c1723453954d2d5f42aa1bca796d11a51d2125ab78ab86055757cbc890ada51cca8634675832f6a197f27a5e5592de18654d27266a2818a90ade326b69a728e52cc58bbabe56457d454d430c5e41982c9865dd5528a0ca5b53558513)
(br 82
(k 9 20 0x12b2fea09ad050951574b088d2ea2ae4bcc30bd55490ab213913a5045ea8a30c5049925e142ae8852c2be89783788511c3192904cc571bc61a8a47ca5a7a18633a1ac9496f2aa2aea9a7a23c4f5751615145f49091a2f51316b17104691ea99952528992f30296823d6135e5d427ac5ab25c462ca994544d6d15d0ac93d2e4a185c932e284c853c8530db114f186b087114f05ea82b09570a0ac29a8ab96128638a8a28a26ab68b69592749e8a5ababa8558a0a8a2864f55314515661857451561164488d1274af09794f2c2db97d01a859214b08a192a1c44b12f2da30c9949d5b052daf2e42e58b06d0b95749e935264bc95533a316ba8aa9352a2a1861ac220ca896f2ea4e54b0948c65844f4674b52fa2f4b950c39894894a962e4be96130c2e41729c92952c3689119c2bc398a1926b58be9610854a42e45e96d544b795d25a5185193556ca98ae8b94ac6ca9e2565449c8b68be92a2f4b095550423c4a9220b5899a72398ae342349512ea5849a94111e0af1cc8d0912aca10968bd27a509291c468a8a14e63c63c23d3d13d4bc96895264b784cabe29650c5f097a862d4514aca563659d08328a2449989714530cbf09795123ca182f82c951186be95337eaa896938b89351572669c89c8ab9222a655cac93528414f5cd392de5d5511a29e81cc559571bc2f85a8ab29c0de4b97226625c6197e11a1615ec9723d2d44d77)
(k 8 18 0x4697d27a4d415c4694b50c9788311f2525445452f12f5742e6a59b12e23452d2e450c4aca1a8ab08a19451451755554b2c2618a189584e93d50c438ab30620c498a194611661a8a36468a722aa08d1814f4910910ae57861a8aa18538bf4ac17aa191e9384784a54b53c5f9432562865bd2702ba5ab08388d92de70ccf8bf2969ca2611a50c204b90e24d4908c4ac21432e4b0ab21141810e2579211216254510a3485c9432c2a982e56b1535842354b53c2665156b28613a3492230654c53d2b2869783146328625a26826a5e2b2aa9860690ae09e478b98ee558479ab50c554631432fc53818ca1ad65849792225e2a6515430352fcc315f0c32a6b085f05953c5f52f21d272b2585533125d48f94b2425049e93525e5cc514a093d13d4bc9097229612d4bd812aa4f4a99451a26182e5451514bd4309789652c28a4f44b1724bc3154b30c558a19532da30c990578735acbd8b54ad2725d5b)))))
(br 97
(br 148
(k 9 25 0x51424aaaa9654c2a4518b096a6cca28d10bd5441024ca6aa18a58548b944ca282744bae217a2a58128a2e48108910ea88d907109ea864b49719a2742a57924468ad222628a132578bd11a2e2204ab93d1a25f49d0972f54f26a26a5788d1515d5690710852e4bf15aa18ac9435842ca2a2b4a86978614579325fc52d4f14f2a45faf217a24eb08490a7952b894112234449c852ea2b5550ab98b132359932fe29e13253af219c4cc8997e2aaba8a592e2f24d4a0ac2049d612742a47167425c5c97a4f4569451a213a13a4187917a2b49904e93254ca750d7729451416105f2058126415a274a52442fc5682b4a5265590ad5d4265252a22be0e24ba8a28a5c8d150c096ab2c5ac25d44f52f2e649453c5b8ac94e152564bf50c106a1a8a358bc99a28693a7e3162ae09925cb095d52c684895a41cca58872ee17eab95d4fcc1953014a2049d604468bd2a22b5432825746ca8a8f8a785eabe4cc17c16c5e8a78bd0be1a84725e4b81c42d4bd0d417d791dd4305297aae8a182aa3b89e10e9783c94e408bd2b42b21d4832bc50c8d050c97294d0852d5751450d3547c17abc99a608348af0a520461417e9a952a182fa262441a4d914306356526a5495d22640826629ca92044508124450c50c9d144574a515627e2a6ab9432e4ad1570418e25c84daea2d44089111f3641c44aac23a82c88505f2b453c2bd432a66084089d2fc6c91f2340b907115e1e8ad2beab8278af0972ae54af21524e8aca4e515430af0d90d9286bf95f2fc55d4524e898a195f29e17b50d3f2ee515534f42e44ea5e33531)
(br 94
(k 8 19 0xe22a61363890219c3284b93a08d27428c2a844ac24089729c3b85a89707b1121124b93a29425c21c3d859274448528409412424b9331cc10225d411942748d29c1cc1e431497204772640ee40862a8225cab07707725c4e8bf1122ac9104f0be12224e242ac8d650424c810e25295b1122443b89b116a184e88e5f8c50a1afa22ca0a3e08e3386507921c28c48822a862be53c9f9132ca5052112147c972e45e405f2962c92e077164b511a4bc8105f1335547302051357c9788e14f52d1f07512e2241644ba8a2b2a98a99452661451949729d43013d4b2a62c92f2660d43a8892acc1)
(br 154
(k 8 20 0x89844d5d17444d2d0b0a7e2095f2ae0a1a7e2093252cb4b02161264a504ba9e548be92214a6893a1210a53649d1cc0c114ac9a2652c27e55435a261134944bc911253054b06b56c9093362c0d24096124262956242584a58b092129e558d15b425c3457d3342b456ca912f2ae1522b56102a46b2ac912862c22665493a25a2ad2162ca08b09823455905689fa26408cd11a2864e95b07b1566ca621320ce8c50caa193233a2656120425d211615041c5310990e64cca19222ba294ad17d304264cd08117d3046ca7234545)
(k 9 19 0xbc84398a29604289d17c87146628a194e18a5849688d1dc102ae8b22ad3f08998a4bc2345149d1454849ea86296968cd1a24b832852c874fc5b8a715616a578d61522741563b8a702fa7ebc95a25e12220416ca7274c519a3d8669271435749092511a6082dd2f0a717c4c51f08303c95a4092d5141d4af0408be47c9791a2d44bc2354514550c970409520e22b47916a3056108fa9616d122485615cc1d8a31b23449d04e49717c12e2fac2146a986709c92e5784ba3e2b814316c9515a4092113a25e5153314313a898d15f42bc26496ac232e9c8ad03ba962bc4ba5e5580e296aa65f45588d13a164bf020c4f156a7898a6652ca8b3a49c90899ac22c29685b8a30e21e43995a04f274968ad4e4bf06b2622742fa5e28a4e45b96d0a34c51f0770be33816aa189e08c4b490a5e5b44f49696d47c972e41641e42bcc12b40ee25d2f132484574c1179132569562ae26c204339122649089127420cd11430bf4cc96899a6219c3b89092e26650d2f2962ae2153131e604bf2fe25c55d5f29e52c25d2f25a28690b165c8a59271a24b545060cbbb5e5c8c10559320a9262305a516415a5f9726044cd2159449d450b913296ac2ac94a286286a997d0ab1729389913126652cba86529e2ac979250bba9e314ad9590a7aae4bd311434944cc992a65ca7a27e31e9882694ab0899a8a11f5141ec21c4b98a2e46893f2645542869295527a4ba9e1b212e4ca4e05fafa4f49093950c50cbea4e1a55657923e2aea294a1561465d42dc25a665294512236531274139554688a5932165584bf97528a9897924a4eada15528625468afa304a28be89ca8a3051f052af2304ab09f93a514c51534c48d13333541))))
(br 94
(br 102
(k 5 9 0x44942099294a113a1c4c8ad22ee9f92628660828a47982504305434cc25eac846a521a573)
(br 137
(k 9 16 0xe2478790712a25c850cc729e9c84782d98e4c8a896a4d4a10a8aca3899107b0b50b51ec1bc2b98e508ab5841ec2848f2442d4294a10a11bc5c99f16126a2d62aca1a960de9ca9e27a50d5f25c2742b84b9722345847b052936234893222caa88a98912a24a4712fc25c4e82949114255d79112122c78710378a8946244a52fca95dc494275612a251426a9091a0e2498bb8ea225610972749c8275615642dac0890a725448d08d2aca11432c22864caa619b102b083d95654ca9157050a42a989695358450c8d11428a4e5350a2857c332bacda6a2de3d94226a146379561392aca912154c690c512213a4b95105b2e625c25c6f1222a63c8a51512b5210ab92754c4e8ab3366241b454c5515328e4d46295d1a4114a51552ae3da720f62da4e44e91a2ba5bd9b1812ae5757749462c4b55326624ebdac250afa2b21510a14857d1392a6aa94512150c92844b12348932e53f04babe12e286afaa604b82b88abba9e1ec4f1890beac227a515210a54e5531612ae1ecab09caa6bb855a6a9f825c5f2342842ac14e1d433194508892521c4870752445289295d0a21b44084f46d4d42969e8892640ea9ab1214a0ca4ca52296998f61422ee26cab09354c4089714a2b8ac82a95912c4993917d27e4e494a8a2048d23cc1)
(k 9 18 0x958af96550ca08a09654cc2a6d08a3a661334f4bbaca2f2b0850cb6aee9a8b2a824853909ea86684ad893282161594488b54cc9a8e212b2d64e4b082ba66484730361261b84b8b71362ac7b08a568b596d0a9941177594a124c6154312117d2b250a7a16152cbf94308f18e274a08814e533028eb5939284b095b15d4fc730935dc1e463a66569322a2164a314b23e2a60e295926584ad84788fa9657c9f839ad69985d8a3a72ab8999461535e4544beaaa59490a86608b094112228a508a291f14a4e4b692f5a421cc52c24b8ae54c9784ba824986d2e612231c5dca9a8a1b4a08e6a580ae25c8f4ad850a305f9530a325d2b53d5b0a12ba4bca085088a2823c8b492e274a295b242a185f42746925e485432da5053f1391655045956115d56ca1a6612250c2449f92531ca2848aa2204998514872662757d1335b4909122d209125c9304512652895ab615125ca315b29e5ac97aa62ba294a095703c94a438c788a2753301a58b0ab4bcaea6660c518999269f84b84b93a08a9f951112a18c08c092525a5b55b2ca2cac982a297a86b496f485592e40609774ad6b2c257c97aa66349093f0ac9820c121cb51594fc3984e8a88c11b4a50c16c42d58d17229e4fc2bea5aa64bc91177296a292124c2dea294b56c13647853c991290f62353f0c11b49314f15c0a1294930734852f03da7e4bca78a708c2ee4993f0cc24cbf0264a11cc294909723145496e0e60b92649708b0a124c5296e0da22cbf18a4884b824d7730a56c9091e1421224c8b92e612294a7e2521525b8694bc2b63697e21a8625e122bf8b90508b567412ca92b60f211650932528b597f2a62ac9317326c4882c94a1b8a709c8ce94a558861cc6f5870871560f897a9625e1f850abe0a157c53843ae62f9820a1294bf4cd27)))
(k 9 20 0xd12822ac1323346c8d1514a0866ada2b2c981cc9915256c688ad99aa78adb0a28624d3f25c1410e227450cbf4a4508be5b425a4f55913a1420c5a66ac956369292645a41a5451455042d6a2aca1b4b692113d56c4f425a4889d2424c8128d206b2646d564504cd25cb90711a22ba0dea19852a636468a8a3d84e9732a62a6958b524215d504a585a92662cad95314550c1324b8bf29664ca9ab29fa4e1452e42ac418106144694cc274c728a25cb90b928a9e8b50691276949992b13a488cd4a42524a8ad1792448d14319a2bd3509ab062c215e5693d039a6a63891172a18a1ae62c2998a7aa650815a34a52122469b29889584e95d2a64e45953d25ab494113327a5444f44f5595a45655d14f4fc2b4ab89d27e504ae89eab6aa92d2e49a8d682869faa611ab48d12c2ac8a18ad1b23459b50d3d6045f5392b62724acad9064cc1794ad69266d08d91a2b28b496b1a25fc54d5713f2343da522c2a0a8a25648428654c6911a1512a6b49212e54f15d4fc9693564c2c2274369ad1395f54515713a5153d25ac282a62ba9797f2ae584b9564344a0a8a035972275595a45648fb0a0a5b5eac97923e6749c8a9a8ab2ada25256c564a293d2caa192b0af932998ac82da999324a45a84b4992452f0c62ca6c8b08574a1594948911ec5cb0a30a296042a192b264a7a82938388d13341b4a28c220cb48e65649a8bb0832a45389d0cf88354c10a17c8f18e18e584730ab08a27438952b29290c1ac2a08b284294e1d454983252504814cc18e3985591e5843991f0692fc1148313ab292909d23e2bac1a829992f2e428abc817639aca184638309724d4ad2522741415855d2a455c5c94114e0863da7a3354313d0f616aa09610bf2749a95b19a0a91ec28445172958c606119a998508b4a6639815a508c24d49088d19aa189e94e2744192227e0ab21c2f89d55c1653936531294b7))))
(br 138
(k 9 23 0xbf50d3924215750ca682e5434e4909921435f57b1435ac4bd5b14154c98a9e0629215042a5311322849d153554a58c11690b7484989651512d254d3d2ce56cae8bf32417933264ad254cad95d18aa18c11694e45f452aaa1874e4a192f2f44f53150425ea0a965c82e54131d3b0a897231d2d09917e2a62fd292860a30b98975f41464e93d1514b45b88dad25c8b494a4d4a14e4488b69791535a45cc5dcb91562ad6f16eb4a722a28f9732fe50c97aa62862349d34e28627a48a36c48ae96f0a92f68d89c94a545550c492f4f4aea6a12a575294c4555273240a32e45654326a50855a520a32e46394f2962aa94aa23349397a0a54ec6253115626c668b924e60a561592fc668af2ee46ca184a4968912f428624d3916e56c938142c3a72254ad932a0850415c931225e9564bc29e949865c85ca620a116e13d17a5ca8630d414842429388d8ab4ec51852d5924e46ca189da8e618bf305250b699254c2e53924e4b4b896526a584909290b7504d1)
(br 104
(k 5 15 0x8f16a9687b14211a15e29e0d2578bb5a5432f24fcb395924a5955f0af2845a8c129a8995508d50521)
(br 149
(k 6 11 0x17253d290f61410dea18b52261529491e608bf25a4bc26ca199a0da4ec4d9272864ba8231425ca696d15249c28cc55dc9795b2e4bd)
(br 146
(k 9 24 0x2762824ca4219aa585052150c2a53105fa5206d2fc62939252274578a113212e29a2be5444c94325c5f9392da2faac9274844fd2912906d4b5315cc27e5f89688d93b18a2e9430ea25abe90206156cb492913a1d49960d412e427a27e9385ca62a08b536450c8d8578cd4a48d09105fa520da52c692c22442b25f9424bcb915126a608aa857cc1544a2844844982a596a12e96817d5e53f1324e4ac9422e4b492f2b646d210629361562d22b92129a5c8a59829d817e909515542425f97725e56c8dabe4b5270bd9433048d93913f28618a2862ac93a4252c972e446d4509728a2ac16e5c850a862345352748450c7b1521425e4939829da82143094abe5492656ccd2f42624bc5f44c5412fc5a9022642d42a22445b84892ea594326215952ca8931236296af96a0b74c4a1a8254829e5482a55f50d311432248994b02744922627e518b52a41464fca92262aaa694b12a5145a85b13a4b90213a2e49f8549434c427a5489d2242a4b71440ea194bc8890d21aca9244bf01525592e1563d8b552c449432652913509716a2f208d2247d21ca69794d4a284385b2f2af8a293559d4b09b5cc8f85554d50c98816a3e94307d2f2afa961552865ecb555c8fa2694816d3528e5dcb394328a4c41475544a5352b21d4b544cadaa20b926c21c6309b2f4468a315229e558949432bc2aca191f1523a8948590fa2a4a750452c0daa595e28d3930418a27849d4126a5a852ca795b11f4fc8129a224225350754c4bf0c50fa47c9936421c1023648715227646d7950412e5c93253446a5a04b9562dc25e5b89b24e9d85ea2650c0aa8ae3685f2f43985ea4e2dcbf2e40534813153b09950d4109b2f4b511b4d446c8d484c3)
(k 9 19 0x29430416e272514b597d2b6af8a7aaa5c8af2fd4302156d16a3041825fa7a4e49797223462a761724c85b95313527626a2825c85fa8a5ba864cc989421412e427e634a68bd2daa185bcc2943252a6a821723149cabe284584aaa6aa785285b5410af172a789db12a1870c9a9432c29d98b14354c949869e8b886ad4d27a2ed5f3065eca99a127e56ca0a8a27a9889d8aaa729999211a2952d025c9b18a6185e850cc3262a68262af986b297e0bf30cab18204f26c294bf272b488d04b8ab30c544938af85288b2d25f8a8a7e17a8f88730c4fc618b52ce558c52e42f48d0a697a96aaa16130c5593200daaa8f22245cac25d4ab9394fcb98ac8aba5a5549a8b92caaf94224e29a27eaa82e2aa86614e438af1222e22faaa25a55a9a2e6c384f53157c50c98939114c515530450c2deaa8a19316354d1555b4b9898ac2938aaad2a9935032826ab8a9e515552e60ae968a29593124b58531453454573047aa2c28b697e2a6208408b21343e85548f314122a6b1a1532aa44969275312fa10a29444842a622aa5f539132304a10594a48d02bcafa860ab97e428ab272448c65cc968634969022548d1552e44f49c829d3f50c57c14c10a2fabe4e8570972e457cab5345345351f26a29a5c8854b4c516705597e2945454f554b98aa98215f2fca6a622622faa695e9389e8b915526a5b48d5a4c332513))))))
(br 100
(br 151
(k 8 26 0x5c9510912f63165548d68c5c97317aac8a189d0bda865552717ab182e22695152d4f1512869685995757408550d2754c2fa3045ea9e95a3212a9da2a0a7a964aca0a2a534c29594dc5ad210fa584a484549d25a115083040afa8c93a4854f25a5796f2c22fa14f2751925a23257c4b452a524e5590fa5c850c6192d2da8ca6e2aa574454455292bd3b24e688344c48b52ba56ca089b9292be2f4558c153c4fc8a95b2be22aaa8b318a2ac9b9861729995324e8ca7a059859972ac85549115530c55459a82186608d1455192424dca293b46c186296504d88c1234a8852c61985362254c68ab94a8c9690c31192e6958b730abd8b4a762e55d454122a5a4e15714152c9d829d1953c52ca79868a95f46c3e93d29a9891f)
(br 148
(br 138
(k 8 15 0x26212a5c82a25e97215357531296a78544b92645242dd3129c30c4b449cab14b4eca389b850cb94b4c35242e422c4892a12a5389395617214a4a8af18261aaa18612a4ea628994114714154c2ac15c438fe11b51c525432a614f5244497a48a4e31a57855a6e0b954c3d88d4ac2e2a7853c570bead646a8e2a63d8a70a7132274ab153156ca8264915e51305d11a172574b708d51d310ce86a2bc0ca4e9512641654109d2142544e89a092988c151cb750c4c5832964fcb593722654c5049d25a4685994124e2625dd7b1568d947274968af2d64fc9baba61a3215e0b906b44d7323630c2862693b294ae93a49cc681bd134b4d1)
(br 141
(k 8 21 0xbd44c036898a52351901684d119234be8235192ee4aa2623e98817d1357ca7a321fc8f9492d24e95d0955344d47d30c5340af98689a5a2f46095d3268c87d02248d4845999352444d3154c0bf4c44b9771825e45989691e504aea322265487d0fe5584e96e4ec1fcd102a6a793346429e1bd1930c93a265a4989410fa574a691f2e40619572ea67cbfaee23c5f98f4642ee304988a746429e4c51923e5bcc354c30d3b44d3d051519059a32a98599525349e97b44c5c9412622dd2b)
(k 9 27 0xa55dc599471123054329e13505713a61a7a2545246191a2e428a52853c2cd574b4a388d0a550c2944893a6184f4a198660823cc78912944b8a5abe2fca782869694f05c9552a252d2d25c5988d5dc2949d30c684a78bd3055346451c51c12251ca7a969e860a8a29e9696516b2343040b45796661a3214b28e57cc997514f296619454643e9392d25353521c2bc2326196614ab484a912688bc93d15f2a6a797515317aa98854f4a898d2fa10a968a9aca2642246a4a8aa63045d0a70af25a5a8f6b589698614a4e9210335341cc7d2ad1304d48d13a4b425a5986b5aca994330c4789e97252cb0a7e11a0c32ee17a5985291a8985dd1351c44cc127e8c95316e25a1f430a8c9432943d88915f4fcd114b2baa2a6626a12d1822cd1346452ca997e12eb487f27e25a57444c3d95d6149f9a21134654f0c28c144c22d692b24e43fa8e13512d2ca8ca265a49f90e226b181ec6155344c5a5350a52a413a8c9865043f9565353704685788d2a26193544c5ca3e14d0c12325356b16b055aaaa697904497a5dcc154c11ac985ac8f5dc5554d51d130c994302689d2549e8279661f52107d2bd1308cafa1fcae94d304c309d2dc50d3f1a29384f468a865cc9b94127227a6084d4d127ab493f4ec1124e85584e8235195445497b55452d451454d42347d44cae93d2765348fa5609d12a1c45289155c5581862f8b22a60852fcc314e2ad3d0c3634ca8595434cd131130c312ab29352bab0830c592dd31)))
(k 8 16 0x6d0994b49e98926a132938a78a1a264b54904ca5a2749ea72256256256969720da3284193d24e4e8aba6e46d3b2825bc9f9474b4b194f24e2748a81bd2d16629e5385c95e8989ca820a195e9da7a2b2aaa422e649c4e4b3a6e55d7112d18715e5c89f92aaf827932274ac932c69a710a2fa5b58314f13727251d3f5c48f04757c1b4598caa2a3f82b2b68da4b46f0a793229e4896e2fa4f44fd8d2dab184e49aae20b7a8eb8a2a13956d5f1772744cc5c54f03b06956426ada4b44e97222ab195e1722bcae93525a1322724e8be172528811434dc1722e81f91a598af8a714f45452a36618a184553704294a4e89b9422441d44e972204af2ee1469f8294b924c0f6214244b92bc2e53f0ce17c469661534f4968932fa234408a193a2cca744d19)))
(br 97
(br 137
(k 4 7 0x26e35abe5992507f2744e53f2de4848d)
(br 104
(k 8 16 0x106349820b72342e8792cc4091504f264204274a5097a364682dc538af2948aa5222a3c83588d3042944fd2907750cb91431412944dcb291a0be2dca18538b72942dc4696614a2dd154a416e948ad93f234650a516611a9b85dc9f9062868aa529a84888d1724542351b26e3781d49b9954d44091b1822e47953c4d4a789f9552f22cc9983a88d5ac97a5226ab68948e629e9b829cb346ccd05999a1bc2cc979661653723446c599321662f82be8d9662758b11b2042ccb908d5f44dcbea7e13a3342b46681fcb32ae0fec98cd2357505757520d3f13f2864dcaa8de0d61a55dcc2818575122c99660cd234c10c12865546f6a42cc574a40ea274c19060a757c8d0b719a08129c378630ee468350af305290cd264a556519062c2ee4fca515725e59a5256c2cd1b46407f2149aa329b89b961172224795648a88da4e4ed2d)
(k 9 19 0x28213a2894a4d45755911a5b49e859849c97921294484556145043515906ab493d50c1c46516913746cad1592ae1850e25aa822c2b494552c4844c44854d2d69392f2724548d80932252106312122c4b94a8f96b047d212dea993b25e93894a362829e95927206f08b224598ad14625ca5045a428f87f2d60feac8654dd4315708b08b09d6144935297825c5116c9b92728a2d43395916308aa5eb085296b49c30a9396b2d2b8849db34842b49ea6228a4c5371451214bc485270a2be89094f56543037aee2cc2b44f43084f4832754102793a2f4568e225e9094a8da325c85c92107313b5154b272052a964d51f27255d2907302351f1514654b1244646527a97848494a7659c5992713b14a8fa6e24e2d69e91926e5c9a32f659c9aa8223e4d5530a7a32ac89baa25142e493a6226e9c82ce5c926564a28aaa6a1724657d4845649a93b26e4bc11a4d4b309ec688a8c65f45e93d12f17a4ec772ce94a860a50ae8eac299b4649389b0fe5bc2323784d92713c59a3e27266d3513715347d4311929e0894652f12a5bc90afa094aee3f85f0a99214654f5651b3041bc4dd1b14f49c2f89e8b691916d2a29ead6524a284ba6e11a4f4a485292a29c6f0b95f45053547cd9)))
(br 137
(k 0 0 0x0)
(br 91
(k 7 14 0x25a0de92811e52a322829493d1414eca689da4a578368c70979794fca791a8c8bc93f58c5cc6f0b34f49da5218e5044a51b4944099a25627a4a42cccd4649684fc2952f13f4a4959064e41664c8a528296921564a693b2e41b42352d12528527)
(br 146
(k 0 0 0x0)
(br 148
(k 8 20 0x1610b49724b8388b92cc4ad210934540934652f0b31192d54708f849a5e3795a6089795126a1154bc9b824d1f30543143182a391b018cb924e9788f8c124d2112b05388f951264a7aa649c27a53caea3eaf9261668d85445e8a30bd26471093274be8ad27a2c2448b529e4396b26249cb195310610ea58a58c724cb90a88dea1a5e14715a608a08ababa17a2c8b0912978f68c94a15545449c31c5c85293d54c5152b304a4a3e0b915a2649e9829b8528be93723e524af97290824c5186153cce88913a22c9e8afa8229d314ec172294454294991842745c8828c89ea6226c469511374d49d9212ac6c8d1)
(br 151
(k 8 22 0xc10630a14acb950c2e5370ad4d4938ab11f54418d3d2922569c84e93d15a22427a5c88d14e1342c8ad09928c46c89051b026090e0b308248452cb9614568b19772da2bad497d2a6484a8ade55814a8d9531825453d0da2b4468de0568c21723881b54b304a50a52c6c285a54b29ea99260ce93a504b688d294274b90a517256a560c71561164696d52c8a9372aea08a795d1668d83694e54cce94311b5f45a8a98c70da4e53d2942ee3045a91b1b4ce98d2865749e9320de126458b52b44e9428c83053924e0b32642a25986155127a608ab1542ba16aca941304a11121a461447cb4a7a296286c2aa22824e94a2ae0deb48c72e413a598b91422d6574732ae5441722acb352c52c52c7b50d77127050c6f2854f14e574a08c1455190a7a562868a8b494e25ad789d943256ad8448a12d5212f432a50c9d89c8a9a324dca689e96a6c44e5a330446541294a4853ca52241561c54f28249cb94c4d7)
(k 9 28 0x16922a284599562fc9f89115e3349383d9564dca88cd2b64f4999152864fc938bd25aac96529446a3247c90ad60a18a19692f45aa562fcd095b27a4dc56cab27e15698a4246c1822bc4e8ad1b22d45ac2b4468574ac2346328649c6153704994a3d91b2644585744684c4ab2b52b26e50c8f8de0b52ac8f841a6243836e14330ab793253ca4a561326152724c9b852d1f2ccbb97a6ba3245553047d192866babe14311a5449c8bd2962fc9b8ab54c8aa9a07f1530570c11b423c23c9314553ca19328c860a4e0da48515157126a48379211ec57a56142968a1a7a4e45b45981fc378b5464bd2f64b42a65ea428d8318b3256182a988d94a2a690a6e29e6c843a620992429593d25a49c2d4af11b4e49882b857a4e0a34ac9e93946c295372e4ab35d470608484559265c9771a21a2a391b1523652b03645595127a2e4d72c250d474dc2866ba721474ac9ca5a23e9889ba2a1560ab17a4f48f95f35c9394a1b42f45596612116630a8f9ae514bb9261ae2f4c2814a8d87b24250c959aea38af14549c26577304ad93f0a39ae2365e8992a68a8b6a623351950429450c132499431025288947c8d9390c10614204b513a4c4c494229c7b2cab083d92a0a51ecad0a524ca094948417a49c0ae389410aa26493a564987f2e426cab1a29d845447cad48421c0de53d6f11f24d5346451c9d8939430568c14ed3728246d212720de13a12b265532be4991b464a502ee528b322a2a698a5611e8da324ecab1b234535)))))))))))))
(k 0 0 0x0)))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi q1 q2 hs e1 e2 hr hb
  have h1 : 101 ≤ p := hlo
  have h2 : p ≤ 101 := hhi
  have hc : p = 101 := by omega
  rcases hc with rfl
  · exact one_case (q := 101) [(101, true), (136, false), (110, false), (127, false)] closed (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H3.result
