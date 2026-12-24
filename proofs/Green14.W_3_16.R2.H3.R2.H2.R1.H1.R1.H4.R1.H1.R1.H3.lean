import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H1.R1.H3`: cells 110 and 127 are blue and the
innermost unequal reflection pair is p in [87, 95]. The pairs inside p are folded.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H3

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
    ClosedState 88 238 (0x8000000000000000000000, 0x40000080004000000000000000000000000000) ∧
    ClosedState 89 238 (0x10000000000000000000000, 0x20000080004000000000000000000000000000) ∧
    ClosedState 90 238 (0x20000000000000000000000, 0x10000080004000000000000000000000000000) ∧
    ClosedState 91 238 (0x40000000000000000000000, 0x8000080004000000000000000000000000000) ∧
    ClosedState 92 238 (0x80000000000000000000000, 0x4000080004000000000000000000000000000) ∧
    ClosedState 93 238 (0x100000000000000000000000, 0x2000080004000000000000000000000000000) ∧
    ClosedState 94 238 (0x200000000000000000000000, 0x1000080004000000000000000000000000000) ∧
    ClosedState 95 238 (0x400000000000000000000000, 0x800080004000000000000000000000000000) ∧
    ClosedState 96 238 (0x800000000000000000000000, 0x400080004000000000000000000000000000) :=
  ⟨(br 115
(br 113
(k 7 26 0x1e4e128a54c9f8b32821c25a9470e14cc304708bf4dc0fe60933554a78518e12dc9a93127a2962962dcb5182384a394127a4d4988bf3a410e29a4a85747d3a4c127e28e9b89d30c15a2fc448a931c5b9da2e4678db17635c26c52cb734c304b1)
(br 109
(k 6 21 0x272599d61b49987d06d50c5b93d1d4408a10fa234549a62945d8e51624bc618ad18e2fc1495349e88d3aca193314d136638d33246b8ed)
(br 99
(k 8 19 0x2960b7344608c3294295592ce1a228c618d35048f0d127234c9b0a79d214f2342e98a2d43a8d31a23acb314715615922ca88832ce30e52c4591e2893f2dc106aa93d29a106a88b728422cc505ba7a4484cd5f1162ae534c32a22dc5f3a42ac6b0953ac2dcd12c4266314e908b18a3445a9821823a57f0c51264cc3a4a953c1a29ca6e3acbf0b70ad304699da136214a48c194723c26c5ba7210e518449492ce24c66a8216e688cf14d11a598c105b1162fa588cf3a41bc468b70d61c47589c875a82152998758b39362824cc5b9161ac418b34bc7519e5684997e648e1)
(br 89
(k 7 27 0x6795b19e1ec4d9a62844e9492d4768a927e2725c83b4d3172998a194b2ce2a49994927e978d51161a65d8bf0b535c748d104e4990a21743a87b29a23cd1394708c50e930c1025c8c51863a4508d51a66f8274a30bb3544e54b28e1a29f8c318a37ceb)
(k 9 29 0x17e538b92663a4334d31c21822fc618609920d5304648b94f4334618c122429c758cd5442e4608c90c930c931490ea204a993d0fe224c113a30c468a517e2e4558d54d46b8e10c337c52c354b934d332a41724e8c90c14d49f0c91d22ac758c30479866f8ad949186504cd2c426c588a70eb1824cc5c85744da8e4c9410da29c749aa09519a6088d2822644d8b12a622450916162079544c135c3049997e1591164ccd51726f8669860a3a8633450933254a98b934c22c5f9c2037c69a8e3ac8d2a212a4e8aa89992aae84e8e212a3ac99a7a26c12ac19723a4d51c235ca92ec26a4c48b0eb304368608792923acbb09b1aa153354eb2a45c8e90df30c648304bb3841ae4c4eb1c23a4648c31be4098a0c53ac2ec2b24a9aa0df3ac5a8c656c539721166185d9d234c37ce10b532405ed4126c3240b674ab6ae8a318a2d52f0d64d4cd1be16a13d4e4c934c18c4bcc92e4988c315622c588629d63848105a8cd3245c8bb1365442822646a8d34bce91162ac708c31b4cf0a18c51524dcc329617e998b11723346781029ca6a172499923ace5050ceb0c65f89a93109c9d65f8e128c28c9aaae1924d4a68951ae4289e8488286a389f1421453d0ab33428e27d3d2725645d20c2a4a509f4dd3515f049a869f8a31162846281f48b2acbf05093d2fc9913d35cc10c117e1823145c89b1d6a184dc22cbf3042e8952ac438e113117e3ac99162478565311d66a8264cd29211e35cd31371a63340d66991e182a1a72286728669625b9a203d95a4c4d31462dc608272b794b2be9893727a3344e8a904093d19a214529822a5510c14fc4c53312626ca494134419a9c97219a5d8999861a62b4d70c1354ed)))))
(br 117
(br 109
(k 8 24 0x5f8528c92b415250c3e8a7186569351622dc7498e14a4685c8d113e4e8528c11a21365899e0e90e9234608d91a2678ad13a4bd4f0e914a2e4468ad14e9f86893717625e5f85f962284988b714633c9d8c31663a4df0b708d146276b687516e11a11ab9a866081889529418c53cb914e2642e4a108628c528932144e827c3065b9472749e9721723088b28229c528931669f8459d21f450cc935c7682be9c8378a62ec4d9610ee294a728e748331562749ba6a4ec5c826d354bc0e25189355425e9a9a2132598bf12f1d24e4ad1823b4bd)
(br 97
(k 7 13 0x13f0cb27413a9f99e2b4a788d25e2dc0ad2dc3b9c24d44dc598a7344678d93142fc4ece31d26f89b88d19e63868821c835545552f2ce25e25e688c727a569a26643d88126e4bcad8d927a5d8598469262b4508d91764f82cca727a3645d9d26a8ed)
(br 95
(k 7 18 0x6f8e318e50c9b8d31821be658ed1923842f4384ad1da3d8438c91c2a984a8bd1ae284708de1c6365310831a6162718cb18e3046c8609ae2d664a5e071a626f8d71b25589f8644358754e4b087b14737c146a3ab60994e53714e5e93d13f324638ed34432ce9)
(br 104
(k 7 19 0x172b98b94d4a08bb2965e89f15a4dc648214e30aa1d44e82f4e32b4254811652824dc55a5e4d42f4c94f43041465e9be1492f49aa5e28e9b86f956325311315345283053526e294c50e309e9c65694928e254988ab28663850cbb02f9769a831ac626a31c932a6324a48a195526a284459512a69f8a5a764dc1552556328e5645d9432a61761a454906325310bb2ccd5062a721d49e8ac8e327c4e555176678ed)
(k 9 31 0x2dc872b497891106708aea6e2ac3e93129a6294717227453826e9c9a65e8b10c54d42dcbb27a0813145993727a2f4c918227a658e305d947172658991262949b92f16e15311618c549372722e4c914a2c44a94731451c2c49f38c5384dc4dcc9314ad09c89c8ee28cc52762e4539352f40ee5e966384988ab1d26f8514b912f0b18931463c96e11215a14158d472043b94a2a6648b131432c5ba7a27a32c17b2dc589392da2353d2e4a88c127c26e628b72ec153544a489da823053713e32ca193116e3249e91613227e2b44e88d13e5b88915f1f42dcd32762845d8a538c599ae3642549c85ccd7304505430a394114e5e9431062a4448a506f35c4ea6a1824f4e314214f09538c438972825ea7614720c3788b14f38c38c992824d45396213a51c9d82a4a19352c4951d2659310bb2e65fcb394708350c5389a8b714e6b89e8952f435cb12e41d428cd7176182588a517a9b8d90b117620ca78df38428eba86fab20bd37c831621161621629ba7251c304a71891be5e94612a26e2e4c116e6b98a6786989d192095192498498fa2847489d2cc2541f44aa6214e748ad2f42b64f54311a24c4f81f4e92829a94f15237c5382cd5d08750c26a74932166a081986590e538538cb15a468a789f2a46fa8e0e2559761492ec2eccb2764d44f4d72dc6c818846897af62b49a9a658cad8a884c4a91a64d57b18c2ec698a293154c34aca12a204c8851d312aa5445e94d2b652d35282748189923642345449f9d22ecb30631524c4648e90e92cc2cd3514711a2b45e9a6a7821c389a60d32a5512ca1354c4a89413a43a4b30a39a69b95b1553246c8ba629aa3b419621cb10d3324628cf12f12f35c648c519e748bd06b10e718e10509962cc4bcc51ae324588a70a724c55826535135314b3861d4f0ba524b2aa655cad94b27a27c60462a5e24c25e3f8994ec589d21925b9aa3b4c7)))))
(br 113
(k 9 28 0x53c10aaa95a1bca28d709905caa25e97e29430ced1a20cc981122524ad0ad35c9f9a22344e8c319e4e4549423a47098e3544b85389728255c1863447094a4bca6a6e17e23415a1f44c8c317e28ca11c29b88331c30c568e133c30c4d55909152c1f4590b394b5b4468ea2ecd50a11a22e42dcdb3b45e98202942353b4bcc71362e4235311524cc6a94236c2946a93527a4e46d85298ea08b10cb25c598b70a12ec5e85e97e0bd4bc6a89b1b617a4f863a6a6b81529989112a25ce913a2dc6589928e4dcc33941d2ae9452965349d82a45089c8fa528a908d4cd3129a728e927a6589996e07d394b91b62fc6b8bb0e52c4708ed19e3445e93f2ac12a2d227d3d2fe4d42e5471312eca29594cc5d94f26a4dca9a820a113299ac61312849b87d554d516613d5544f53702a9729885c93d10e5084fa665046199626e5285c9372c45b8ad25e3a42763a4378951666194f11a4dcbd0b92ae5749c9632761e42dcab34413b4c44ec6311a1125589895a254bd13e2dc508ae92f3442f4e51d26b89b8b5aaa09551c515372625c8a39371554bd631513b45d8cb1535242f4a515325e2e4ad1d25f8cf37c6c8394b288913a5b93926a2b45e8ed0b71863b45e9691d24dcdf1721675049b87293152c5042e4ad9674bcb4949186cd85bb521acbf854ce558c52d711d21e4608df3545f85b9c228a4cc9f93513a2344988b29e524093524e90a49d241874a9a186608b752c3a87495a1725f92f31c678db1b25a82dcbb16a4e42e456c5b976a382dcbb4d49d8a38b52ce28c9ca6e2622dcdf0a696e6889f27a10a1a24f53528a234519371962dcb109e96e5285c85c8fa14b4f44c92a234d717e13d294508991524ec998b531c1122d4b7384678989da364d3)
(br 111
(br 103
(k 8 18 0x32cd10d51664bc2ac4a9763145e8ad2e4345410c517a6185d9a636c6c826c126358d3204775c46293d15227c9b4bcad2c22666585a8f609b5a49f97326657c659a21965c85c9760afa6a26cb49491369b97315957c57c27a6a56c365492b4aa8b9a7a3452f0a553415a4d8d1112295411966d99209527a419332ce4bc26c598932ce2546d8872b42b54f15550c9f8569411d41669b93e07703b2a459481143564ad29a14a598cb1a21165c976708e9)
(br 106
(k 7 21 0x1720b98a897e3294f2b227c6c48d2e4aa9412ec63ca38bb17a5c9351422a53114e26c628b526e504b10b14ec4ec588a70e24d43d8931422ecc90bf09b8ee6284a9721724089897a2ac599a61312665095910618a648b31321325f8bb30c6c85c86b8b29562fcbb126262aa845ac6172ab95d2664fc2fd490aa97e53ca4a6a4ec5083c96a324d1)
(br 92
(k 7 20 0x4384683593e1965f93517a17e989da274538e5054ce52fc539c21c2588ac98a1c2598428e518a5d85f8a71324c4d316e5f9c29c92f13f1bc40870a624d46988327a51c20c4886b27e08e5e8bb2ac4f84f8e52c43b85e94e2d45b9a218a2f421cbb0628e526a2f53925e3585d8e610e1985d87e0b618a3593e1764184687d16a4fc4e8ed17a3d84e56526a2ecd10b108f3146899617a3149a9a627a3146896e648d9)
(br 89
(k 5 12 0x122628ed2762f46b8cb16a36c5086d85293e2b44992f1762fc5a8bd3846c8e9)
(br 152
(k 7 24 0x15629c54c5597509fa8e5f82f4d72ec2fd5f19629c18c51cd32c44f8b70ab0524951965596917558c42858942a38d716e1564bd5d15aa084e85baea4bc9e96a688e50b515a618698449ca768db0775aca193d2b24d45d92f14aa988109335ca289d0ad4dc9f86893332c3449f13d1a29d8254731a2588508bf36c5a8b7384748d9)
(br 82
(k 7 18 0x4dcbb2f4589a64bc9a8a92724cc6b876996394284659c21da5a85697e1ca6d8e91b20c52762ed372be21ca086b8bb27c9a830a3289d31427433e1f8973145da7a5a4cb09b89d1ae20cc54bc32ca494e2661969d8bb126b08bf0d70711426295a26a2b4167505335145144cc9b8931cc14e9b8ae9784ccaba824789d96927429a5a49baf25f9b63a4c9)
(br 159
(k 9 28 0xcb3445f8c516e3647486d84704713a35d6f0161262dc6886b20c1263b55316c13a628cb1bc314bf09a9b61bc5b80ceb389d162978ed1ae34465b0e2b6344830d12fd450e91b620c5bac20692a6628bf26a36d373242f4314c917e3b46c98634c2fc3126585854126e6d840a7210258832cc512f36d3d153344c916e1b67686497a364748659c234c891330504db1334d45f9924eca98d716e30c324bd16a3b465162364708e91a20cb36c5a8e117a30c748d118a398768db0bd35c658d918a3a432c769864089b8b117e2f4708e918a1da6189b96a478d30699a23b4748d92ac4bc628ab13d106688bd1ae3b46c8659c23a46993a3d84f415aa8a8ab7a6a2fc9d14513d4bd6913506b2b5410bf19613a5687617e2b897b1628229c65ac26d9372a61364dcc51351414ec658c523c3149c8a1204c90c90c532cc30c32f46b85b9da2ac698e11b23a46892e1c22f4658c51b23a425e4eca48c5514689351b226a9c9531d206d97e34545033a8a9a8e918aa084cc9e8ad36c4e4d11da35d610bf0bf36d370b105489f162998fa54c6c8c532c56c234568bf25e284b486f36c628b11a23a44dc1f46292e6593a648b71a630c6d)
(k 9 25 0x688bd0b11413449e8db196708b705d97a5049c89d27a2b4d70cb2d436ced1d20a29b62eca12a6274728c38691322924e9a20db4ec6594e3a45f8a295a35c204ed0bb1ca3b48f3246c8c50db1652c43445596e2a42746898a2ec9b8649ca2f46c8d30c92827682d4b132c7485e8b73841ca314a29624cc5d8db13b30c20c36d2f3249b8d31b22f41734ecc91862f46c8c53b4344659c23a47b56c35c2f4d319630c62832d531b6768e91b2344292998284db504978c52721925b8bd1a625e618d9156384748d1196ad84ec4bc3a88715515b5153b36c9c99230c6b8e11b23a4658d118ab492e02a84bc411d4a710a27a509b630c588a48bd2fc558d712a3b472832939314698e11b23a46886d85d8b117e36cd116a11e628ed1b22f4748378b10bd21c2049314e2fc6b8ed09d4bc3b56109993a3b49f1415147485556f2c25143a9b66482f4bb34c394314cb29235c5a8a915617e284db1da2f4698e11b29b9121a22ec6d8ed1a635c344344bf0d12f4508cb38413e65832847976162518cb3143b4a71ae1165f897899a6a0a74dc99a8a28a4289e912276478a28a7504514cb17e6d992364748c31b42a45d8b118612f28a5a4408a7514ab9492669b853a825844784797e648d3186192659b617e5e8584bb28e2ac6d8cb26e30ced1ae2d43246b93d39432cc51b20d32f4a08e526a3146b85e97e688e91ed4d))))))))
(br 118
(br 106
(k 7 23 0x1413042cc6699222c304b71261ca688648b326c28e1ec7f28ebd99a324b589dab626c458ab122544a594126a4c4998b53a42cc9897236418d52ca28b5284598d11724fc638d932c2a40f606b634c08b18862a653a761811ecb8a6666820c46895634539525080954cc9b89da6a534cd14e508ab1964c5692a256c408e91a231cc3)
(br 105
(k 8 19 0x990559462aca99372829c89ca624496a2844885a94a2a429a9c8b32f46c8c90a108d2ccc509898a2849b94d152334478c91b23d84f97f2ae4ec13e3083c8c917e5153b1b22445089caae3d84f53b24c56c4cca985aa76a68b60a3ac20f29b9351662fd3b14726e28c9f09f0ec2829d98713b554a39690ae0f64f95f266ad8258b352d4303254d1ec4889326c2245087b14a61859976568b08619122c2528448c353409f534b5186a9897262152638544c52a651c4c8a118631cab28a748284c513e1f427c890f23a44089d93218a27c74956364cb)
(k 9 32 0x4497e1472ac1b4bf4e44188d16a638b704dc9d2fc5a94b122658bb04494b32c9e93926a4c45b8972822ac5f8bb14a2a4e917a2846193b18a324708db09d94a2aca28a910a29a9c93d4dc289b61b6ab83b88709d9b69ba9608f0570b94dc429424e4db1944dc2766d8b911255c4d8854c49c93d1e49a8a710650408952c28ca594218c479561564d95f06326620d372aa5b8a18bb972514ac84dcbb2ac8d0a59562949b99616327a4c40d69ba766d93917654c4189b26a2cc6594125c20c13eb19124e4568b93841665d93519621c5095526262828cd131c5a82cce13a4514c93040f24c89f14a55c4288318629a708db1761522ee515370891632a4db28611ea49391462645d89b9a231c4cc6889d30cb70b711e2642dc89142648b314128e1122fd451452741944e953584274a108907b176528a992e2b69c85d9534fca69021121eca2b1609e902b0854c814e40a5204bf514208e1282be8a38bb2b61ec9d96127a4e4998a513f2764cc9d23c11a194234c512a408b8aaa53c2546105da925d44b8952846484488d504b315b139266264811c2639d20bf28c4d941142324688db2e42766d9432a618c628a714220c2ecd119226c534e11d21d2344998b90d620caa9395042725d85d9069a85b94614556c284bb1b62f4538c92ccc13342b435ca31a215a314bb0a930c3846196e1312845a9430ab264618c516e344cb192728d9)))
(br 108
(k 0 0 0x0)
(br 116
(br 93
(k 7 18 0x1823849a8ad1672fc6589d1aa17309a95a998a38ee1848128e514a1b1e51cb3a6a544988a6a66266b2af66a95f27a4ec354cf34c5b80ca3855508712e4f54512a17e5290215b54ca097708f51cb70b727c384658bf1dcb2851c64936678558a69650d20fa478771941a83286627c264450e12864284f94a1564a97a27a2f25fd2f3545999a1922fce5)
(br 105
(k 7 16 0x9a86b86a96254826c5389992a6a8890d52942b86531414e548b12049e89a8d727c224272979412843d84693629ccf13b2b6a89712c22b6509332625696b15632c70851c5555d254978aa98a58820cb114e1ec708cb2d41ec559aa638db)
(k 9 30 0xad26a1aa1325688314e22d69324998b58b10964ecbe96a1ec658ab27e05b16a4494f0ad4fc6a8388c929cae93f14230cac9612d4a38fe16e4e86a9472ac5486a96216a99853cb50b52c4cb0b528e4a823cb54bc62a9602d93a4ec4594932416e4ea7e296324508412a22ba324692da60432c32cb114e24d9b0de5ccb50c92ac998a90b5315550a936c2b450cd518a5f84ec3d92f11a51c5394f2d45b45a89335429cc91732c4d70b51b620c508ab17e31456abe38436c26611a6495f28438a766798e50426c1026799219e638679624f4558bd1b61b606f36c64aa20fe5694112a294504bd08326c28244a6a0de4d45048b2ba6784d4bd19226ca708912a08b2f4a719236c0c636c7f27cb51626b8bf1c2166644ad98a6089f8cd82d840a9a52cc513d26c5a96629a23c70943136a48a98e1272574a49312f45485ea660a319115b4c410c3f97927227257565524ab3145e889132384bf09c98208d15b4f4b698a1fc3d93b05b4373149b14118411a3096a514b302d94b5349504f55d2ccb693a2dc998a917a4986280f62345093a0e4308573165243f95299852966658a489915204b4cc5b9532042dd71143102448408a22d64cd3109989d9124684e8831565495f16e9f86489312a1844e9591aa3885998a2860b6449421431524e8b713e658e131c2a41ed4316e1321471dc1dd2f0772042f4571473244ba822a61dcb296e14950c5e85d1262dd3326c5999e6682a54b2aa51c99899282294a289714250c9d92f16e0c550411a5297e6582825ba8a264be9612a64f49d8a513131c314bf25e668b30cb0b325c5296a17e5e8989aa1623342852f16653c6589733c17e29cc516a264528b314f11a264a18a928e314cb18e2f4c30a6a6a2cc2648d0fa53c5a95f13532c18e468c69666184683d84699653a6229a628cf324e5)))
(br 112
(k 9 24 0x1530ad16e628a70595432c62ac3d8a3204cb12a2a413a978b717e998b10813445e8c30a6a5e58c5249cac227e1cc27e524a314927299899a8297a8a28a6189313713f51465a7609d9124e42c96d145594ae94630c49b321450de234508ab276574a3186c5865afa09b936978b7554db1330ac8ac8f24d95b053284558bb1862ca09cad9810ba106408bb2b42ca2ecad2662a4628a72946da5e0bb224a48c51322a4b733ccd27a2cc35c05d2b2298ae27e2ec890bf5253d2b22e49b8a293d4e49309535c292298a327cc505c98a5a9330bf2666693105198a54c9f85d93e2accb0d718a5b8548548cd33635c330628950ad27c6b866b798513350c50426c4f4ad25e9b85712e3143149f07935c730ad1411ae9e862962266668a62ca4cc5d95f2a627c3153d29a2dc5c926678c316309529625cbf16a1bc4f8c32cc30c598b72f4c10d7132504a193d26a4c45d8b51660692ecd118a2fc6685688912e2ccc30ad1720d12ecb110e27c3d850d5330c5a86198a28c5e8cd1661866da5e17212e618bd0bd36c6694d2625b9ca1763445e832d7717a4b85a8bd1442d45e8be1b63d8528bd22432c528bd5a44d45eab61a21764bc5b97a29c2ec4aa6a36d4d09e97a5989e8cd12e55c284b733cd3)
(k 9 24 0x14a2ac0c20e25d93b14235c2ed411365c8a916a6a8cd0b131c1766a97e2f42c4cf0a92cc26a564468a512a5044c952132598a717e61814322cc72e42fca10d54d4354a706a94e50d3117630c30cc50bb2cc6799202f8419621dc9999e29453a8219e9b828c9b99e2dc6aa9e3342dcb505d9aa50cac95128227c9a8cf27a4dc4d9ae1ae598418979666185b44f44e8930d69c98e33cb083e9662ec6a992688b683295a26e1122ccb52742ac9704496a4dc5685991a4c852c998c22d44b850cb52642b4894bc52c9989d3146684cd3113105d51c9d1ac46b16999562faa184bd4b1714dc6318b2644ccc509d15a1852d654c97aba2448d26a59852d2f14b245552a452c488970b520c618068b550c23d332dc2940fe9d9522d4cf0a198a2ac1a4b519e28c9b93314a2fc449532844ec4ec334569429b8cf35c17e2d4690ab1642623489b8b517e5045a55515d125490274358922ac5b8cf5244cc3583a9062aa2d5530c233c6952ca106f09d96eb193505594a5ad331411ae4ed5112f54ca935418e50867986354d1044a6a294a299d2aa31a275931a225c6285395f28e30c62a62262262a29632a24e4b0b0a1612aa34462ad228e1754d4aaa7628e618c54c56d06248911ab48972aa31468afa2663441dc9910e678619660870652be60c892764682d53154c6787b13152419e38acaa699265830d431332842ec9715626a1ae5c9331862f53902b4bb2665088f14e18e618a19722cd2f0559725b8508ab12f1662846199a659b6728d3))))))))),
(br 118
(br 112
(k 6 22 0x850af5449ca82608e529224c15a26c579825d8a12762626c89893a29c364ab16a0ee688db17a314394d71720f6618bf)
(br 108
(k 8 24 0x14215a57cad354368d10d25f85f89793e234609371f44dca516a15a584c91223344dc5a9612a65144e9414c4a586a84ecbb1aa304345312729b84ecd52fc4884d99a28a648568a12761ec4ed4b13b4dc7293a5b8a288111e538a31560ad2fca589726e2aca29311826380ca499aa4e44389f2c24d4988a70f617e568a31563a4b902ad312e427c952762a2528d528217e6385c97a2844d8b719a14e649be39c2da9786b099156a184ecad30417660a6228429497a9216a31ce934c12a4887914a5142fc25452a622be3c8b79565c81b531182534af8690fa294830b1a623a4569a62d4cb)
(br 96
(k 8 21 0x19238c6f829a578a515a3153736c4e45b8a193d2ec9a8578bb1bea084794629c628e333436ce91962aa4c426c538c94bc20c7d28a324528b50e225c4e464a622153b12232c8705e9794bcad03f88d14e3e89710a15a1f45392221c3882d9922ecab0538ad2243893e0bbaaa4c455aae2f29c84f9960ae5745546d12e32c3d8ab4ecc509736c55416c53a7a2ba514aa8692b64c4a0aae062152a793108511434aca749a6091145664228aaaba112408458ab2b41849f13d2eccb26a262638d519a324e7)
(k 9 27 0x12f35ce90de05f1ecc312e504a99430aa8a194f21c448d732c4594126230cb517e4dc998419ce2ac15e749aa2ec1aa272264cb2fc618ad1ae39cd131c14630c564d11729c8998d109717926cc908f2a6274c318e5b89e9aa38ccd0b508d2c231c559864a8ab142594a793526e4f49898115e2f416428e9f93d0872442453b2724684a94212a5585593e659721964d8988a10b625c9b8ab19a498658569310f66194613717e2d4cb08628c4989b2824ed5309796117261a66272a18628cd15e32c618ab36c7485c8cb08d244998a115929a4f43e95530c5b8618b52f49c89f25e2b4e31372ec204618d513a2e430c6aab22ec749926f818cc305096aa689895b16a998b28b5294658cd0cb1be5e89705d8c5196978748df0e916d19462a5eb484bc5eada3a54d0a592e1961f450c408bd2b4b68c51d29794d5dc0a532c628ca4d4890a497a4d55b06f97a314658bb4c5450970c517e2ecab8c30c34e4ad0a553425e529960b532c629120892d4ad87b2661dc3f92f1862fc4b9d219608e2f49995a0b532d490cb5542fcc312e3a48106512f32c4ecc516a53c1d8749862ed310448c32142764495b10ea293126a1961963a4892d42f4970cb2944c4a19532962ec4e4cb26a97822d772f62629d94307b1be52836996628ae9b86b8a49371963a4618c50c54f49a9122822ec970a10cb22451d3726a4ec2884315a1ec4ba9a12a04f98a2455329a518aa9d22f45093b1be16a65a625586592f16b126a98a9a6e1d29987498610e17a9796b26e294658f62acc714913307d28cab8a5196629c66989b85f8c72ae9887b106564a49332865044c4a30525432b4bb0979ae2e464939344e5))))
(br 114
(br 108
(k 6 27 0x22cb92662545692f354478b513e28ca78a71564d49b81722d4bf10621c5292f0f66a94250c598e30b935c988e117a14a748c90b5192678e7)
(k 9 32 0x4c45094525e5ac9695b2ce1fcb69566a8e719a3146b82d4d71ce37c668d518a9d8a906a8ad25e33c9a8bf2ec62ab217737d4b0d54cc0bb1326a8bf2ba2dc6397239c678bd2963354905e4d519e4bc6f8bd2ec6ba821be2ec6aa7217e35cb309b15635c06f2fc9b0c654ca188515a28c5d99e4bc5e8334cf314314639ce2ccc10558652e409a5c9122620b25c95a4ec2ecc1136254194a10b92bc5a8a71660c78352da55d31016493166a4875254c12762845c97e4c44b89b0e651c489351571225a45ca760f6b1898a965f93727e4cc6092f0a12d44e8ad35425426cd51491825f885142174544b915a2bc968bb2dc2cc5097a39c5a46a8bd26a2ecbe94111a4bc968b52aa284598ad16e6f84d99a12d0a6334ad8bf15a584b7314e1015e989be5349d93914e5249a88f2fc998b516e17e628bb18271837c4d93316e354a58bd2841be5da5a19e314910cf18e55826c478a72822dca117a4cc7195e27638c6299a16e1665e9c226217c5986f976294968c716e7389d8af0fe17a4d8b72664c4284c50b718a6685d9ce18a558e12e4db1d60bf3044b4284bf3545a8c50c533c304e70c12cc5c8172a196d2624d45398e38c7591614e6f99205f11e6482862bc43a5a2acaf992057992638e329e4dd3129c608991364cc5c86498a5045e8eb04c4af314b693b18238c9b9492fc31cb714117e324758a533c286638c91d62fcd50b72d4e912d0b728450c28c22c5649b2849992f1412953b11e2d4cf0a116a9b813a518cf14a4dd3914e5241a53532429c528a18d53244398e05696e4b5592e4234b30478a32e4e10b333416e5982cc5787f2dc67a8673896853436a862cc9f9b533e2b45354f04e9722cc9faaa709472762765085c92d2be6ccc90e12d4324952ec51c578cf0bb20c638a713e1aa31c931364d49b8b335cd1))
(br 116
(br 108
(k 7 19 0x9730c4e8b927e06d4dcd31aa2b415a698b91aa6386197a1062e4598c11a60b9196278c314631c49a9e27e9f89b14e25c4988117246815c8d14f4f4a487a16a4e8278c31262dc7d09da7a4dcb794916e24c6d0bcaf854446a9e51c4e93f23c50c4283893a2d46993e0b7294ab94729e2143e89f96a0a51665b93a2347f15114126ca28a894e30c4f97a6b8e7)
(br 117
(k 7 18 0x14e1965f8ad0a898e6b836cc72d46545f93d2f42fc9f89ba9e32c9c92d07d35c29d470cb4ed3729e294429570bf34c29cc10a525c32c9b94f2ce4e8d714351c63a6617e2a4a88548ca0ca4684692a17e18d450b2b2e0eab593f12a4d97a6782d4c732431cb30c92ca534598c73144f42da5798a54c5984cd4331c54811cc72925a86392d34cd5)
(br 105
(k 8 17 0x9e8a527ca09822e426caf29a26e5f94516e35c3142a52d35440813e9d97e25a4195b052ab65cc28a3ba9e4d842822ca54cc4d875234ab8752924b4ca899aca5152f03590a0975544694a1dcad29c4cc29c4da5a6a99e0a8952a49472d42dc6b8969aa4a82945aa6e314559a21aa6da9e5cca995b0ea4ecb38d715a13e5a94701fd470a74bcad16715a524d708b27636cb514f3145f8cb6041a4578933544a82bc41a861fca383f94953c524d713e32c67ad609328e36caf95d50c6296729e28e564b518a2358f1c2594315a50db2a6a68a695a5384f9962fc678d75544b46a8b51ae2fc2d46a88714f24c5f8d75242fca48b615a50897aca15a4bd3b0c516a578cb18cc7)
(k 9 24 0x6a8710d53244a86491a35c33c324978e20e24c82846b8e2538264979721f4558bf1ce5cc96ada114cd853af656c30853a86648979ae46a9e19235c9d94f27e3f84e86497b29633c9fa860cb22c8d0c91fc29c7d08d2656b1311ae2fca9024d3b12a1ac4586132433c739062cc6596e09d8e729a29d872ee64c4ed4f29657d532ae35cc30c908d18653c3f87d35c4e93f12f39d5d01564a95e65809553c8f0a6549892da20ce717130c25cb92b615e6a8bf1ae99820c2f8cb266738a72b650c6d8b91aa2fcc51c21962a432d672921490da3854d186458708c36f439c708db1ae9e8a88e11b639c7d07f234284738cb1ae4e832c9d29a1ce32c951431f422d3d15103421c658da1ce2c8a7a921ce20ca48b719251c358db0f632c3114d2a432c648e71ae0fa7e13a22c32ce71b638464aba2ba1ae3542e863116b59472922dcac8a4992192498c30e11ec1455755511a274cb1b657829d5314735c9d8649ce3846a8ac99636d2d2d4c70db1862cc548a513627c9b8c50af38c15f5149995e6189d15a314519c6524a987f13e4fc988c739c9e836cc52fc1ce7197a1c625a524e712a2f4618b338430c9d8a50c353c30d370a294e64857ca52fccf0a711a1fc9f8738468a8ada3097a2d4234c70bd30c598bf35cc1))))
(br 112
(br 109
(k 6 16 0x13a4fc4293b23c9993109b2bc12e558a99364cc974bc618af04dc9715638d2f1412763453928d2d19e1464ccb73345f8d3055a5e2665f92d16634c6889d37c5e8c5)
(br 104
(k 5 10 0xd308510e2faaa56c4a89d04290e5c8b537c5545d8e33342d4d5)
(k 9 31 0x4f15a968cf16e2fc469531d630c6b8d90718c32d44fcbb0a73346a8df12f2fc1b22ed2f33c738c616e2d45f8668c11472dc16e6984dc4ecb734ca113a1a6428c11b2568e30ad58c2dc364ad2ec5f99e37c2fcd50d90c3304d71b41365b8d70578979824d94d09b51c478d91c634c4bc35cc12ec2bc9695113a34cb1942678cf2ca668971224f45b8af27228c5a8df1a6354a706092d14e534cd14a28c478304cf2ec5b8d51be1826ba821ae2d49797e14e51c4b88f1822ec718bf1ae24c8913f25a51c978bf19e6184c889262304224bb1b219e6989796e30c6a8d71be2fcad0c139c0b59493349f93333d2f2722dc6a8a31be9d86985642ea6792d26447a5e2dccd186244519390cf36439cbb0d72d45f8d51be9a8ee0989be2745b8c633c618bf1aa1aa3ac6f8da5c851ccf0bf3042e4df06f94e34cad0d32dc292609ce2d46685f85f9a66a9161ce2fc6b8d31d60d32dc738eb2d42fc5b8b937c0cfa8e4ecbf2ca4f467a6a14934d4b2663044e8eb27e2e4d50d330c33c6b8b513639c538c336495015e5b8e334c738eb25a9a93f1762fc6b85d9b216e35c738bf3041374b4d30bf2d61a46b8ad25a2bcc11b23accf27c37c354d30c11aa5542c8608d516e9789f11e678668d34ec2dc968b51be9a8294cf2ec33c951ce1822626f97e0304a54dc4a88f0ca2ec9796e25a738cf1b2718d72a42765b81fc5b89aa7656cd32be2ac16e69a5e4cc499be5245c89d27e0d34bccf0cf3641063f89f11634c5f8df13a3ac9f9aa1be2dcc112f30c739660d92b451c598e315a24c42895304aa8e717e3340952fd310bf0ad2b29a97217e968a105ca6a5393f1762cc668d337c2924d4eb1be2e42cd311ce6a97a0d53ac2a8610da13f354a59161d63c84890a5749c8a315e0a78c328e9c9d655c388ad16e25d2d16a1c602c8b62543b9261269c8e32fc599591d639c6b84a8e316e33ca530430c3b8e3334c5)))
(br 117
(br 106
(k 8 18 0xa38d7136196a888b17a17a2ec4e93b1165981f45e9961525388f02ed6b192af851d6b4d41f54307d1164d8a92cc4f96639c4b8a925a37c578c711e9d83646494917a658a916a4b46388f4bc504d74f41526585494e196524668c91ce598a493f35c2ccc72242cc608df15e17a5387512234c22c968a932c4b4c915916613539d331325244cccb2ec2ec608c90a732c32d3b15614e32cbd5540de4cccb25a2be458c917a2ac4c8d34bc6b92a17a1164cca89962d454c6b8af4bc2cd2d0d731ca106589f1fc53850c7f2f43244bc4f933116658e726c13332d3f544264a198e34cad03501f17a6995312d5e435ca90d3053af23224a8bd102968c20829a8c90bd2ccc5)
(k 9 31 0x18e6b8669b625a31c6b9ce38c5f85e8568b335c7189699e0a34b49e94514a4cc9f89711e17a639b619e2cc5d8a9266214478c30a33244a8d719a73a860c527a2ccd71c62f4324d919e30c19e4c9b60a734c9d8a526a08b5456f22c9b06f29c4b58316f5e429d470c607526cbd1c66299e50c4f8b327a2b45d8d90cf35c5c8c30af3244dcdb0e31ae3146199a18635c4d4e32d4a34e412a6385045c8b523c2a4c51862f49a9ce1b6668d91a611e0930c6628c717651d3727a2143689f35c314e30e70bd34c6c8c91c61c66b9461a635c5a97e17a334648629a62fc6c8e30c509938cd70c919a35ce72b52f06197e15a12a194a287d15a29d5529233403c8fa3f89b15234c9f0698ce29ca394215527c27c792b45fa7a28a5c97a19a4784ccbd38c5552d14104f0ca5053f2ee29c1ec18cbf0ca31e23ca906551c19ca72d44d89a9451522d49983e88e0a6538409365e99e19e578d709f05d93e9f89e9522664088b25e4d4599ce0994bc9d8a8a7a29c9996d26a34c548b51ae639960a318e4b49a8298a132cbd27a30c2ec8f0c350c2f4a71362cc39c489391769b84889f15a4dc978bb38c29c7183b0be15a268568b24cca985ea5e1f4659371125f863822457a5a628bf32426c5f9b66f85e89f1c632438cbf1be27e6b82fc5e89d16a6583c89ca8229cd70658328b2438170ae27d3b05938ccf14f09503195e4d48135ca495516637c7198a13e27a0a72a49aa9214eaa9962b4618c525a3345e8df192738b394308f17e9b8b336cc1))
(br 115
(k 9 24 0xc512d13e688ab262068a8e65a6656ca78831332cc9d8c30c30c315a4cc579514bc2b5411a252430c688a115a09320c53d492cc5796e648659b66386397650c2b44ed2f1322ecbd1aa1329a89517656ca388130c458a313e564a4823c5e9864ecb898e1372ca324c312650c4f8d72b45241862943e8ad1466485d17a9a93f29c55850d492b25444593f26a54c9d89335426e568bb29a4d53104e8448de26a3f93d1324c49b899abe4a92f0bb4fc1675444f2be51c9b9432661845d93e2660c90c9525331941c8a889e1ae2756d1332642683a864a7a5384e986548c716a6581312a4cb5549a92d1aa58c6b98a0c929c2a8af12e4b41929a9520950e6a388f0af12d6445e4998458faa38ac8af17aaa88f20c649861525189f8af2ec324b718a719820c913620c55a924fc0a7112988d7304a92b214627c5ba8231c5e8a197617b17a6088911e2b4508c718a33cc30b7344286286a38a5ab65d44e8be2929989e86a84092610c5182f93e9995b0d552d3f01523298a59d330814d427ca31766085b82f9526384689b2b253c5195b2ba4d49f94313a6899638ccd09f84d9a24d4099504d128c26cbb0cf3245e8e3334b90c50c52b45c89113e54c558cd1aa4d49882e49516626c6188b2ec2aa628b326a6585d98e1860790d43b8c32cc538cb2a64ec9b8a51124f49a93125a2dc638bb36cdf)
(br 111
(br 106
(k 7 26 0x9e8ac85797e1165793d2ec2ed2d2544d49f0ee1bc4b8d30a21e49d85d9661a6a984b9b213b2ac5997a324b913605c99a5987512626c64941284aa815e9e99222c3d9612a22e45998a0cd2cc698c729c324a0859a7631452c29a49aa65f9b62962860f25c88910e2f4224931551f4bf29e4ec2bcb5142324d1)
(br 100
(k 8 24 0x9f1f45f84f9422044b45453918627e9ca9a5153d25a5ac8b2964ec658bf26626d370cb2944b42289f90208a294b893e13d12e9f8b9a9a2fca923c0224b754c811524f54156cc50cb29c13e08a4798a1864095a09f285351772d256c448a504bd4d2b607359cc3a76a293f1450b24b84b9020ae0772bc971264e82ec7712e58c4e87527ea994214a26a0aa8ea5049d05923ca98ad14a5092e19c9b096ace6585153f2a64d4bf1350aa0fa1369994d5144b4a50754bca71690bca5a514c294a4fc2854d11214e4d94105ed5f5a4a994d0509451eca09af2c69a9854bc9989f852a9a2b4bf4dc26c9b98a6d82fcdb0ad17e9a98e13a07b4d462a7e1442146d0af8f6398408b518a4483698e6889785198e164b8935087186534bb08b1a627a658812b662821571344b9)
(br 104
(k 8 18 0x2ac5f89d8d319a2fc6d054cd319a5347b2041363d8bf27426c8f026d4f54cb08a71962fc2d48f2241126693b15334c5f8be16e2fcb90b92825646693b0b917e36a861729e83b82fc771542fd6d09d8ee2762ac5532c5c83b88a17e1dc5083b9a64a82fc55936196668af1d42fe5f85f99634c5c82fcb911e12a26c5fcbf2ac5085f99634d770bf0bf32c668a11a6b390e25a282658bb2549a8ad29609f32ccd2ac4d417aa996d25454ccb2fc1761765f92a1e4b91a6a384085e84389f132668892ac2ac9511e5382e4d32141ccb70cb3165b432cbd14e5aa622860fa5f98e0968a74c4af96a2344f85a9562b42bd550a70872acb913134ce3)
(k 9 29 0xa1817c9b1521dc2dcb31e44a83f8b31392c2a192e10265986628c71562fc6995326a2ec9b93104b94a0bda6e52c399672cca38b2aa64c41372cc9c93156d3b2e6668594b330c26e204c51862dc6993f0d24d89d8c33024c45b8bb2ce50cab89d8c32cd3315e4b44dc54c58d57156ad8a132e62c9d9665cca28508c51992cc2cca94dccd2862bc638bb1869793529e2963145589d11a2849a92d2a64cca793f32c5ccbf14e6d85f8db2d423c6593726a53c538bf2625c84b8429722cc6593d12a29c508ad2864dcd913116e10a2aa21ccb2e22842aa4dc658bb2864886714a698428c325a2845d8438bb32d471371641764a8cb2fc4f8ad2e409730c528792444f8752722ec554599a62b497a7609130c5d94f0b94f49694325e4dd3316a7183142e5792b6698699664cc5745142f828a289222fa564ad574b297212ec282aa5cabab88a12ce28a2e4c518e2ccc302443a98a618d30c328449889031cb930cad25e29c9a8b34ec12a27e6193714e54cb92ac30c5693719a5844a9b214e2a65c9354c42e427e6184397217e3392a15528aa38aa4cc5741724890e2fcbd9331a6bb8a726e0ab4c42345f8792e4698a154c17e988ea0912246196a0b94fcc7069a7611255ace2769a86998a6582e45792d5d4c293b0cb4c426e5f81564590e2bc9c92a4ec52c65972aa88514212228e5f8a130c2b5650bf25a4e49896a718a38cb2ecbd))))
(k 8 30 0x9c8214a357c9b83295532c9f29e628659924b45789c9ae1ae1bcb888329a3689f06e16cd12be54c449432661925a87d2dc5f8cf34c5692f0b727e4b4272648d327636cb50d316a2dc5145285b2fcc50bf16e53832cbf1929786186188f292164c59670d64e49a96a57834c6492d2dc4293a17e3245392d13656832d5f11a25a4b89696a5b45f8d31866798225a5d816a6195929e4ec569825e816e9789a852c988b34bcb712e1d4ad04c56f0b18b69f8cb2dc7d0ad23414b4d49e94521c4ba9e5f89b1a651c9b8bd12a02785b4fc4793714b26e0fa9f8bf11e4e8bb1a25b9ae29c0d74fc2daaf8fa27c6896e564a394f2764c45688d142324978d32944d40fa3792f11e5345d8bf2dcb536408535c5792f2dcb938c668d5)))))))),
(br 117
(br 109
(k 7 22 0x2e626c3b92b1a257a729a8c10a39825f84fcbf2b54126a5149e93125a57ca393f10a23cab9330af3249585184886734c28cd12664c44ccad1764d4a692d18621447a72738608bd0c32b49685fa6a9b853474a564ec619be0bf304b71da12a234748a71da1f45289d35c14a619411a23b4cd)
(br 105
(k 6 16 0x1c2a3838cb71aa9b88f15e2fc27a578bf2f41c25893e1474acd70d139c12a4acb383390e26a5888d3546486a97a18e568a31450c92b49596728c4a88506f1a24b8ab2f425d5509721c9a8a71aa9c853982628ed)
(br 115
(k 7 25 0x54d4315531227c439622744f46315a959964e432cc70cb2d49d8588a918e4e4969be0589be2346495a62931027c6f9432c4a393d27256452a569a84496e1be4fca38c526a28cbb17e13b534629352722fcc30df2f46b84fd4717a5242f44da820669693d2a65349d8b492b1529a88914129e4cccb05497698831aa20d25b82698a324d50ad8d64b4428ab02625e92d11aad8c9134a488309ca5aab94d28c6288f12625a4e8a70c9354d1)
(br 97
(k 6 12 0x26a9d96e2949b8609a237c638e90c11be718e10e909d15a9e89e94e0c129c8705690e4f53313309eaaa3a53527c6c89a953276364cd3542dc2dccd2b22c4748749aa12d2c4749be628ed)
(br 104
(k 7 17 0xcd25a2bc262a58bb93127a2624f5392b44e90a578a718a33450d3504b5392bc990cd304bd11e27a4d4b504d53928c4f8cd29a23c6089a9d204e9d222537294648b52fc324c70648d61926388f0ad1923c84590e3a40c66495526aac82a44686623c4e899087124234a48bd25a275672ecd5)
(br 116
(k 7 25 0xb70a78629122b42bc614b43589328e334c90892642dc9d26e32c29e5046092b2753d1624d4528bb16a29c14723434aa2989410a7aa22252d12a04a93f4c469112b298a284a489893550c4984ca764f45884a8994ac162295652a29b8c919a12a1fc4d8a912628e4c9760d25a9aa2fc2d453c4e88922c4c8a71626b813a6596e2e6628b50b735c958d51624c4d9)
(k 9 33 0x2624a9490af32c528c92762fc27e3545f937182325472624f4458a735c4f42ecd52f4266658c931c35ccd0d536435ce30bf1aa708ed011254ca0a629a8a13545a8d915a37c6685889714e31c6f8d732c31c6694a3242bc6f9c218e7184d4a48a932c958c10d535c35537262176578d90cb2f46486a9c22d4668c71c6a38ed24c0a3ad69887925a1c29d9aa37c6c851c1f5352f4508ad025cbd1322844f5331822b53b54457851d5126a2852d04aa6a6684eaa609d2f4e10b137ccb17e1822926a93135c4cc589921ae718bd28a51c4493516217a2963f8bb2f4958faa786a94e13a9f8958d5334cb0bd26406a9491f53d19a4fca29964c54104f45d85ea6a2749593f1f425ccd132659314ec4d5330a597a5686a9821aa6c8a51921963549f8c13843552d15e1aa5a82d52b37c5f86a9311926b8e357c7693e04f4439474c43c8b14d4448a115a6a92d18e0d54c4cd17e364648608b51be2fce11c63b4ab02449d19a294650e2284a7947149126294538a1152364d515a27e14951c6c99a658df18e1ae608c904fc9d1326b97e1ae71827cd53847696e0e1053947384b091a24c4aa5a554b78b0aca1c25294d0e14d40b67096e4cc0956252d08f2dc579122ac040acab893708f1c4d5272574ad95529a4ac4484fcd52dd7926231c504bc8b285c5355cc8d14a668b28e129a2ac9880775054f14a26ab98e12a65b94d14e408af26e4ac2dd2d18ea48a08a312a534df0338ad354b101e5651aa6f94f11a1a4a093126a384bd070a5a29e2c21c4529914dc384b14e4a69352561a4638ab262ac85d9521aa64828cb70a596e408ab12615c648e117a5dc989b23b42dc7692b38cc5)))))))
(br 115
(br 107
(k 5 15 0x4497a2d42dcd11c6274a293f2724b45d8e91aa2c49d92b)
(br 111
(k 7 28 0x574caaba979432e259c58c67aa65e94926a29c9e9a619e5d9412664ac5484ac9d14e5446799636c33cc303a8ad0ce36cc32c41122749f9450510ea549962f4679ca176708708bd2fc638e90a910225a5889925e2fc5bc28299a8a11e2756136c09d36c48a82162548f21624483c94b1765c85c97a3a4c512b12b36c1e4b11122a4508254bb162384b90bd4ecd5)
(k 9 26 0xb896e4eca386103096ea68488810b75045047519e978a489514a2143088d0892dc679466489d01411d551184184b719e104c92c24c44895a0a315a649312a42b4b505f1521522244e96a65854d411860d64bcb72964fc998bb1c61922dc3e8674ac4bc958952a4989420a396e08f2dc8b0ce64861a5a4fc2345b8a94bc504a30b752c988bb19625e9996225e2da6489d2be25e58825c559624e498846853cc90c22bc954ac4bc6493915d214a10458c95644692d2b4c3046986548488578892346585f10e3245096a25611a308959222a455841902102988234872c42c4409594b4c505889e0aa4786f0c927e2f96e7485689114a1c6549472724c4659da3842fc7089f89f96228ccb19211e5b9a26382354d2924d433d2f0b929428d4312f2841b65c8a34ec13297a662724bca9035a9a5840e66d93d4e42252f044a5e2e46d17d0813b4a994611ea28ac93d33c5d97a32c33c6d8e317632cb50a71c62b4b70bd27217a23c6394611e659a206127297a9e5944e53d2aa5341461b55b27a4b5412766795709aade5c4ab95b514a894713b4cc5344c8ad26a12f32647a8a25a504a594550cb79da11e3b421c538994cd671390a3132a29672de5e859d3916716725a56a5e25e3394704e5672a25347523c5b98e2e42045c9a236cc914126a4bc53c5788f0b79b64492f0a597653a8e25ea882649a8b92ed3304ccaf2ed550db324568cf354d305a451a72688b70a316e5c92f18e2ec618618b7176708bd17e1334d42dd4128e2e4a28ab07330cdb04c8958b90f6688852a21853911e2c47094d32423425e4789793a1334bcab2a4244468a918e5685244c8a48c6e0808e22c992aa4eb4a54427447b1208e1c84791a12244823cab2a4b50c73442d4cf14519e4ccc932ce5)))
(br 113
(k 9 26 0x3446a8c70cf1aa4ac6d8554d51b6608d90768df3046a8c719e9d831caf19e488d14b4354628d14c427c6a8cf1be0ed4b4638d91a23546795e17633c9ba625080e52852f2663b4c71b21e4958c51aa2f4a502965e8df0d14dd3129e4ec629b2394ab0c514a2ec314c10c1354508db2622ac728564bb37c689720ea2bc4e8bd0d509513a4f8ab827479355592962a4554b10a13b412e488489425c85e8b70f225d2b1d26f81523c855c7d3055f1262ac1565c9be2f4579ca31cc305698a12e6c89e9764d42f52d14e182578cf38414b25a5e8af162979451464e412f524532d6a8896ae25549d9611422962964ec5584114b156cd92d54d312ba5e84896e2045d9be1765c87298e29e748d112d1766a81325045bcadabe9b8712dcb5947292224508932762ec638d1364d704a8e925e968931a226415e122a58b91c230ce915a4bcc70e91827286897a12a2e45e92b27228c978e937c5d8d90e93543846192f31431ccf1b65a8638b504c8959264ecc50c74dc314b109d2dc6d9822f42ce25e1ec55a6e35c5b97a62c5d92b16a6f83e85e95b1164ac5bc63a5e4ec55abe07116e978750fa4ec87058d6f1775acd39972ba53d2f18ea585b9be2766b8b536437c958d928e2dc638c116a7286f9da5f83846c8bf068a9e6b96e2d42d4c103aa8e25a554bb3541312c42546b55c5d87b1aa0914ed3716e1bc4f9be39408512ebf9461325f8c107f3544e4c7314354cf087146142608cf1562945792d3b4d3)
(br 111
(br 116
(k 0 0 0x0)
(br 92
(k 8 23 0x5595926e2944acb10d625e4e98619c448d913f4dcbd26a1869e8d314e31c5b827cd933c668618ac85e98641851a56186a184e461897122a89710d64c81e4c32c46684ca7a1969b86193e1b25b82f4832945a84f99e6282c49d8af4c413e44829c29c732965e4b784b55112c2ca625944ed3d2c462a561e4564d904ad3b4f4998cf1b26684c45599a2546787920cd508511a34c5792b276284658b12ec2445e93139431413ea29965446393119a196508c307b36436430c6b25a22c354b1091254ab0c312e1bc668ce394ed12b12b29c3648317a2ec4c4d519e394e1)
(br 112
(k 7 28 0x5dc12c4f09d17424c754b55513c2e89d12f2942bd7f13e58d3702e9374b53d14103ba5ebb8a727a998978f2254cf0cf5345553f16a1525b8a104dcad4b49893d1622ec5a8a14d495895a762766a83d8d52f42b4699b60ad26a4aca493d13e4e52f2824ecd907316e1260ce5e9562ec478479b6354bf13b04aa664f4518bb1b22629da6e27a28c9f8ee0a91dccf1b6099a625393757c4e46d85093e4b896896a7636c53c9559ccb)
(k 9 24 0x2042058f4bc890fe5645f89303912b2d65f92f122618a494527e4b4989424d42624885889734c6b89b8b1048a7626e6b8f614a244ab28435cc332c5b85889b09125483264a196325608f5044c9b6a28504db13a13a358bd5840a29022646b27a36c832a41ac6504992b06151436c772041845727a588154b1077244504a917ab09021942b24e4b108e4785d1323c8b097e618274db15252819415c890de2c4bd27a4acd315b1b6224b73142761226188d0fa2bc54ca532c6b89f25e2ac5f8a91b65a8628b533c31caf8c526e5896f11a29429255d4126e409592c254c0ee58c55cd30ce25c2c63ca6e959334ec4dd310b18974eca28a52625584093d1264c49caa62a6408932e25059929a26254ca0aea043266b1a8a07958c9c9562560ce9c8ab61d2f36c56c628912722a4988c31264ccb70ab4d430cbd17e35c09354c205411529794317a4cc9a99e6683144ad6534ca48a917627c498cf266132314679330c21c44098618650861a7612b214a493d2622841e4930fa4d49d8cd1866d9aa0ab16a33cc315a4dc528a12a650c9a92f1ae2dc30c529b614b32cbd1624ace502a49d050a666a8ab2b652c63986264a98bb0bd14a30c62996176a1852c2c53b07b295371422765e88d0de20415c3d88d26a4c55313e1620f65e86f13125a2855307b2044fa5e17a478509372acd314526e15c4dcc511e1866a89d1566d9da0a6986658619562dc6282445b97e30cbd26a4ec2fc52a5e26c6a82aca518b1565f8cd2767682ee4e84d850891584a093d4dc4f44f53717e2055f2dc3888912a50c4c84e9862f4d70cd33cd9))))
(br 118
(br 99
(k 6 11 0x6c8d517e1967286c92e33c4ccc317216e16d2d12d1eca59d226c5d8c33342e44fd492624dc659ae384262978c18e5272524aaa860b095a6ca8e4cc19697aa633cd3)
(br 105
(k 9 18 0x17aa297b31656ca983154527c26e4cd392a64c8cf11e4ec2c4479b62ac1553144c8a914220447946b582f5395342f43244e53716b15ea18972ae9b93e2964cd5319426e4f9531cc4cc9ba9a28247881058a6e0e64dc7b1022fc4786312e4ccab8aaa729d86b93929a4d4ab15733cad1611ca324146508972725e84790a15228c4c92d4f423c518e514a2a4589121320992f4728c95842f48f25413b11e3687f2f4a29431ca36427ca316132531058c652a266d4b2764dc2b8bb3142fc5e8c928211d450bf1921cc6705ea8e478d71ec0815a5450bd504478a79761b22042388928651c39a9617a6b8de05d8f617a9d94d1fc4b88f4dc55c508811361769b99e0671aea285b26e28a3988f02dac24dca5ab61624d8a312e4f84089103b0b626cb1142a995a9781ac55a6e12e52cc094109f26e9e95d272a98244c54b41226290e10e9d85885297a3944dcad0bd0912b4296b49855245dd3d5146284b8b0a6e988438c514a3986c91e9799613921c4b8324b105da6e3d8970ab1bc668428cb156106264a10a132419464a621424888927243a7605712220cb10b125c518cd54c0bd4e4a08c926e9e83e864b0a988989762661332aea28ae11cad4bc12e28545087214db032832a762ac8514e13b29c5b13e0beab8cb314c1)
(br 114
(k 5 17 0xa08af262a5a6e15a6b8b717a15a618b11523045f93319e3842fc9b860942384528b9364668c9)
(k 9 32 0x2c6448c3162244b72962841cc2dc2dd9b29619b51c7326c4099214e36cd52b602c95e29c32eaa9352ea53d332bc5f8b894e5082a4a70e2448db3542bcc9029e9a96114a574a29422242852d10e6a90a1aa478811222c49c9492829d8a5a862ec14110ead89728eb0856c810f655ca38b754c51c324815141429695728e9d89685852d205370812eca5833854d2d23c4ec56d2d1769b84082548112e2ca9ba5ab083389710e5785286712e2dc64a8a3282ec488834dc26c4b926294a384b91a2dc9d1610a11554ec3589dab213b5ed614b458537083514b893d2966a9d225a354b9334708cb0b28c29573a4564234e910262a5a25a9c86295a28a988b70af3245e84b90a30a63d3512d4ec50844858d2d29a4cc9a84b97a5b84393711a748588e912e2ee43a760691d24698a6685583298a6584d4cd2e405b8e6648af172989aa2761452ca9d94d4b45841bc5308d4f4234893345082452d4c4314509371aa5c83a8d50a2a62489566d98233c19621c9a8c119e55825ea28998a71cc514b4a8210e1cc539565b82acb710e9a8811aa51c2b4cf3242dc5e92f12e4ec5da6e09b9769d9552964f49889b9962f4a50b69492ec5549f15733c33d6b0cb51c4c49b90e1ec498a11564ece1037aee324509470b757c9d99a12f5545583e88733c276aa8aaad65b812c87192274b789f19e2ac2c69d96ec885bc6aaaa55c4e86a8cf1f59b06448b19e5c4a493155415aaa8aa9aa2753b1564e44c4b75f40a1554d516f2dc9b04d8509121ccd52865bc9c86f156156354b7146a085b8a4a5e33d7304b8810ae59c7d058a8a5b8ab0ab13916eb38970b74bc4c90e16e4d843822cad4f44f83510a142679aa06a9425c5550b728c568cf2755f09d334bf1a528a12e9b84389713e5593308712e9e9692824e4a48cd0ab09525d3114e4ec509352e4d90cd0bb28cd7))))
(br 116
(k 9 27 0x4dcc33544e8ad28a0a54d44e94525e539b2064a823789f8ab0ab4b4c50ab1265246a95525e21c295313645a8529a2668a98529592829b8a48534b50c34b5450c94c45583f864a5a1523253128230d3732c9792b1760329869b97d142584a989b192294d105796a3646889b1224e8469821614c4cd17272818a558a113614a5c9b22a42949d0d94fc9688d12a53ca389714119614d5bd4911211a4982dea693116c8f02d22293f2de57c4794a3286910227ea694136411e58cb698aa99450932e42349f8a0902294ae8d92a64e8c933430c16f2ac8d28a668d1394b708d0b111e4fcb925e2ac2ac5c9ca1b257858986057a5a53829c1a4714b48d2920a930ca494b4c4a2824c3f94b4ec8312e2acd50990a113224cb49552b220caf189244af8c31725a89589596a112579850ee28e2d54f09530c30c53c5a9354b42d4a7a9a12a1a48d15e978479472864c4438c319f14b256c493928653c4d54726230caf27e72829caf16a6a830c308618aa264b58b52242246b0c32c4ad12b2e4c9057a9a1eca994527616e59432c558811bc5c47b2a6a79590ea16e6492f16a16a6a99a384c70ad80da6252c1a44513f3029e8b2a720d6a98284a53440b615e54d5b1396443f98a2989b9675fc3f849a6e4b4518af2f26286712e1a29e93a0ba0fe408891371824e49328a13d25a6293aa08b733424cc71622ec6a86f09c98256c96897152162979c2091304db0693944c8c32fc39415e729454b45545944689d0b72c4235512e49684ecc9116184af31c5d8bf01bc1364a9454b4979021365ba821362dc9d8a10e2648d514a66865895895942638958a12bcc333c0b14bc988c90fe1aa11a5ca9e1422b49793512f3248b0910f65a8a7986639630a70ae9353445793f2564f8c928e2c46d98217f4dc4d44c95128626c6189f8c32dd3d0bfa6e5149e88118e2e45d06d25415c638ea0cb2954d1412b22e46093a186264b5364d7)
(br 112
(k 9 32 0x18a28c5d93e2ac3f88711e4bc174a70fa2e4ae897aaa6586594a09f151116439aa2ac4792b2b4a6931364515331522bc13e6c97a1b25a92d17e0b297e32d2f04d88d1320fe31a4b4af24c24c632ec3d8194bb27c588a382e83c926a59411322044bc5253d25c5d8a4851c5da92489414e4bf31414124cbf162364959331725349f9372622b49516509f4b4bd0812925a8578b530c2fc9e9aa6081dcbf1265b82825b9471922ee55ca395f131153302a498f12e15657d6b16e054d6f5249c8b54f49995751cbf24c5c81b49313e5d92f3040892fd3d2624bc7717a2bc508ad26a4b40ba13e498a097a608b715e0e63045a9452b42b49d30c4e42752f08f2e43d8a32c24dcd11b272815a7297a3145f8b736c27615a13a2aa2f95911e08b28e29c564792645689d2552b4bc13aa383393d254324a710e658bb89795aa781629591627a3c895a5e1fcd53645792d1766789d85b8bb2b4a389514729ca788d0538db4b4b505884bcad0c930425ccb4f45b93e0ad4bcaf1b65e85897e04d45728a204ad08e21c538c9027cb11422bcad10e52a5e15a4dcb733c16ea385ba5e1625687b1b217e679aa394d3)
(k 9 35 0x2d4990b50991562345719e10e5587f15e06b0c24891a0fe3c857891224ad031899294558cf0fe4e8970a71561fc52c9a92d2da53d371591321a4528b68a50ce2744a95616b296295712bc67a661334b41cc8d0cf11255922548558cf06511a0ca198c294b544459321229983f8f22964483f8cf2a4b530c5749b939152508b69330a1a5e1562bd332a4144ad10e33c2746796a26e50a62658a297631c0be93a294a08ad2a40c6a59434d4a988930ccd00890f64ea7e5149b8870f2618b52be1d49789914a659b22c226611e0e6a584e8a26689895250c4cca11b2488488d92c26184e93226cb70364c32dc508a32fc2fa53c3f98625c508b52864f49b85f52f2825344c93527a4dc479563644d89f19a608a0a5619a58832c9315a04b912132a884b93a659862c44f8d903897e5b97a1352624785354711a4c49690e11a5086097e12e194559470ee2fc930b52ec63826e6595228c468b533c2bca78bf0ea5c4af8c70cb2acc313e6481926198e5c8588bd13d3042f4cb15607d4e460972196678488ad27226c558a084e95aa58851b216a658be85cad630a1d52f0ad27c27ca1a6a29eac982619ae15927a060aba15f55c99ada2455912f1829e865a5a196182aca6a9b860865a9e1330fe545595741852d2aa328235410cb4d413a46971564af8a55f4196469370ea21ccd1ae1825c986172196969533249588f09c9320993245c94a50443865186334c70ad18e5881a4c92ec09961cc90f2192418a7a6e534a88872aa23429a6596a5044d8c31ae678264b911e3345094f2dcd109992f2822dccd14a0cd51452a5a2d69b89689999a29cae94714a196a09374c44c535136196304989ae0ae17a978a28ad9634bc5145ea6a25e305371ccc30b112d2645b89b2822f4619726d9ca34c628d5)))))))),
(br 118
(br 112
(k 6 11 0x971b29c8b30cd11e3646d27e6692d262264534d9214528628ab15e2fc6da861863652f025caf334e90a3046966748ab2622e4c1)
(br 108
(k 8 20 0x11e0870a13544bc284d52a6afa925642b4a189f504bf27232c0ea2ec49a5e2ccb593b14e54c4f8bf4c4234e917e2b45090e28c2fcd509b27c9d8a092b13e9c85694e4d4599722b4448873553b0d55043549f2a625e5c97e4c425ca314329c2b53518213e26cb31cc2e42e497a623a44989f14e4ec4dca12942943a4b92921cc4dca99550b2194538950e60e24d83a9729885c9661369c93b26a5585586093e24c4384dcaa8e210eb595328e1824f8934c42b44392a09f14121c5584d91a609d214221ca509a9372ac3b8a710e15a4ad2f28e4ec499126982745c84ec872845d97e304b08439921822e53127212f304d333c668e7)
(br 96
(k 8 23 0x1221a65582aa699563984ecd319637c8704092b12e2ac4c8ad32c4f8a327638c29cc925a73829cd310e28ccf0538d24e45194f2c64ec34c910f215534c9c90e4b4a898a36c16b0a718c4d55527c639a622c4b8a31564ec5e8b31b612e969d20853a44e4214e94f45987495a31c6492d1ca38c6f8d526c1a648839c67aaa6589b1461ce9584390627c555410cf4f4728db13d3a4a514126a27c5093d18a4e4658d51c637c6d95e2de50c9d96713920c4f89d9ce438a18d6112588a325e698c298e0e74f43b0d326a62865ab233c6492d0af19e6a84d9ca37c6da621ce0f26a8b313638c518e51b63a4b9)
(br 114
(k 7 16 0x2cc6f8c30c33246786f8d72b44c4c504989b2e44c8a1152504999aa04996326c4ed61112978bd0c6528a316609b966a5ab654c54cd70585372942f86915a1945e89350ca115e136142584568c55142544d8892ca4b437c794c44c4af1324886786730ccb)
(br 100
(k 6 11 0x186669aa0bb15e969d22b49789d89595a1c4d525626cc318a2e4748bb37c4f411e4a966514628cf0cf14519e978ab256569a601ac8f34c8512e2ed31)
(br 94
(k 7 21 0x1ac24d3b4e424c9b2822445089884aa5628ca194b089256244508a30e752c6b13e24d531022c4b0943073afa2844fa964ac548c726426c958a32142c613c958951624da76978ab34c718988cd26a4ec9795328624c998b30ab2564ec9788914a719be12215635c2849334c618cf32c748db)
(br 149
(k 8 24 0x8739c559450911626b8529aa26c4089915230c1ae749722ecc714631430ccd1b638c2842aa4399628e748a70a31320875dc2acd7126314cb4c423c32c5728e28e11e658479d235d5b0a98a532c35c8f4c41dc52842a6a32d3714e19618a4f4e499f34a60432d911b6988a92961861d2bb94b55c529560cb4c49794711e4dcadb2612d32c748d714e25a4f423c8714e528969564d425a65858ccb1cc518851b619714e39a5e4cca5a621869bb0a5148913938c25e4c8a89d22b43b85289325e6598e698b91c654c539574c4ba99130658c4d93d25e1864885c94a31c7484c4c32ec38c5c8589965f838c65aae2e53b1b6354628618e3334df)
(k 9 28 0x1be4f4df2964c49c9961be968c5292504b92862c4738cf0df354748e31165144e429e659d22c430d2d1c64c4c705155b2925ec5094111e598272a0ab62844d9720d63a4a08831362a450a962c4718c333456c7183a86b14522c4c4e329a26c2055b28c23ce92962b44b4cb34c3a4699631c632cbb1b61223145f8b104692234c4c8b132c34ce31ce3a46d8d71572ba2bc5f8b11d252ca893f116514d50df0529426a8a38d53a4a28810b31aa5c8db3343a46f97633d3b0579ae0509aa6195b136668e3056a8626cad8e313952c9d8532ae23ca689c9962b6749a614f2e49d9592922a4a08b126238c749be19a34cbb1b69b81426a89b3349c8812ae35c488b115a2640a39526a9864b4449391326f851939132534d30a325a7186b86f9863346386f9c65c8969571165a4638a5142514a489312e2bc26c6399a1aa9d8a31723146b9d21ae5d8db4cc0ad39ca18cb2622c4c717e2e46185d99e3146b8a31aa1ae7493b04c835c8132c2eca986d2721448f4c430c24c618a754c5848f14926a6653115211ec98126398c3152a985491e2a6ccb0a11ebb86ba9a44832c810a90a9604c991e07354c652942a627c528a7204478e710e5984e4cb05d9315846594b2042ec9991e53d7d0a5058d734f49ab4a296215931520c352cc9848b1a2a4a39121669c852976272988a09315353705d95a32c74865a62262a685d91e29644a8a13928c5d88f33c26212674aca6ac5699b2d6126b98a99ce32cc734c6d85c8c51ae3a4618db37d2f))))))))
(br 116
(br 102
(k 7 20 0x750364488ea3244b8c55249b04d8c50514b493234509661d668a520419b2688a90975243653f0892a6344bd0eb314b71ce13f13f504bd0a92dc969291b211e4b4c515e39c6899611e0f8312ae59c3187157c7393712e21c57c4b8a510e27c739361ce28a6aa8625a39c4305dc4f92e9694d14a5b85e9c25d8e30499962dc948e30b73246a83a85c926264448c91aa4a4184448915847191a16625a658e31aa548e131c3444bc96952314d3)
(br 94
(k 7 22 0x27a2666a81ccd74d44d5750275412e22acd91a2a28a309f4fc528af2a21b29c92d27613e29c1c48322c4ac7f0831cc27c9aa6e04926c6f15930c4b462c5118b5b40ad5925c09ab18378e220caf35c648ab1c636cc10d92ec364b7061a8a36432d3b0cb324578b7394135574cb26e25c348a52da594519391562bc6a9453ac186609c213d304e7)
(br 107
(k 8 22 0x13a29c27413e1fd3d29e324a730423427ceb2c4254d312d2922724a55125e292af84692f13a0da2342687d14e4bc25e9e93aa895f5742c42c4a891a1424e8a759c13a254648712c55b12a5244793d27e0e42594716221c4696b1963247f4ac25613d55c7f27e4f853a5e09f1d429e4fa564689799230d3512f292156a39a66385853d0b71729f94528227e9c89ea762724d54f047a7e4d4aba9239c1f4b78630c313218c5709fa7a5b85bb5613e2dc5894f0e2538608eb29a2743e8d606d26a5753d3525cc3894f112ad84cac227e30c7f06198246a6e26ea1852a8e18b27a609471961af23cb70b71a64e94508d2e52b060a7a574be89d036a7e3acb707f27ea182dc4da7e30d6d4a4d90d904dcc994b214aea7a27aa793e050b4239c529823f95f25e26ab789eaa64ac3043f92f13e948979a626e478d5156688db)
(br 115
(k 8 30 0x529a217c3594325e27c9f9291962ec266266588cb27ea798e26c152639662764cce30a730407f23ca793f29aa394912614cad852c8f17cae8978cb1fc23cb71422b55102354f5449f92f34a6246b08d1965482bcb10892ad5f31c292478b751424c348250ce284ac9292cc235390c7152999431362e4718d14ac25612a1511262dd2b2a622c9d91e5893f1c611e978b331c4bc59a524dc4acc12822645da5a25a70827c0d2948d617c4384896623c23cb113332cc714e256578d11c2264a098a0544891cc498ad31ca48cb0b12544d8b716638c628a71a228cc9)
(br 99
(k 9 24 0x1331bd52d5d31225a1b412a6149fada524958b6a6a4682358506d53c56a8629615a968c62dcc92be25e7585454d2ba644ca9692b25793f4ac9983492f0aa92f5b48d0822dc9a99219212b1d6418b71564ccaf244c295e2b4999612aa16e958579d6564b693d25ea584d4a5a5618150c6288329699a5a57d47147036816c6d544c913a4f4710fe2dc5495f5143e8628c90be27e51c8d13e4bcb903882aa1c5474ac4ad6720c29d2f0be05f0fe958832b64bc6b13d25a4bd4303ea8e5b4979495c4b105452b51c8f0a1a5ea684c8c112b2b6a8a6a32cd304c97224c274a11495149d85c9224b4579c62b62daa3864a765dc4bd572564cc5095f0b134cc31b604d471544b08a10c22c44995e5145449784ccaf25e9d84728aa595f08b06923429ca48935444d4af3ac2bc25a17caf13a4684699211aa884488e57c9104fd2d25e4ccaf0fa0af296a787d2d29a829ea8a96524a1929266302534ab9332a252cbd8b14b53b28a57c7f12b26a4b4d30eb2a44ec4d4a12a22bc969866a8e1)
(k 8 25 0x529b234407f15d4d068a56399a63acb706c865abe5bace0e32bc3f8ce0e32dc2b93d2ee4d43787f2cea78364718bb29e9a95f0c11fc364698cb4b436d3d51c25a60aae12d1b29785f0d119218665ade15ea38708db1a2bf86ca9e55c870d129a4a44e8a94ec4c9413649a8cb25a3845c8c91763ac1120a53449aa9a30d372be26aa789aa8e4b45d9a647830cd9176384ab8c126a2e4a38eb25c29a6c8e11c636c9f0b48a989f344d31d64bcab8978d34b4a70d91a69f81bcd30588d14f4ae92d1c22bcc111e1866c94d16e1b229ceb31415e9984b89b12232c5794f30c9f8b70c33649792b0c33045d8718cb3142ecd108f16f1869a89d2764ac554599370b34b4558c34a4718bb3245c8eb39413e22c294e50931b24b4d312d1b25497628a9494f1a23849d92b05c9b2598688a888f13e514b33ac4b4e31292bc23c9b94128e2a422cbb0d927c9a84fa522bc7198636cd5))))))
(br 114
(br 98
(k 7 18 0x2ac6316e20ccb146196998a90c14ac5d8739a2132304e107d1c26c8b91b61961e44c8a933c0be286418a192e4089b025cada9e27e25c46ab240996196988132a589732c6c8e1274264b90279964bcab17e2666798606f9765184e84ea6214f4b553177194cb10215332c618b113e558cf3242849d8d9136718eb)
(br 104
(k 7 21 0x504cf1964f4599350c916e9492d13626e2ba9992d19e21c958548be96f10e26ccb296949ce1512bca088725e26c959be2664ac948969aa2dc9b9412664b4648772bc2bc4f0c232c5499e25e196679510cb4a4a594a2443049b0b739d3b0a3992504439761ce5c81b4ad1be26c9e87b14a2bc4bcb31ce70860856a563542eccf1666b8eb)
(br 100
(k 7 16 0x9e9721ec498c337c558c115e4a4304b31d639c4a4cf1aa28623427646a622a43881f4932541dc14c548f667846a765946aabe25a9896112633c224aaaa243854c7d2ac544468468a7995544a1a52738354278c6a6251c8929e262b08654d415e1947113a2ac6348912a619960b9354e3)
(br 117
(k 0 0 0x0)
(br 101
(br 108
(k 5 19 0x4fc4e8bf30c234892be53c5589526e2b4a18990fa36c6a8aa99e2946b92f)
(k 9 26 0xa94fc739471562c627e2a4c30a94c45e8d54dc51ca119e2621a4ac94f2924a46784c5471ce33c2a4ab12a9f8c324c19e4c44d9351be488ca95253c6a95f20c30c9694726233c33caf1ce5982ca9b9772824d49689a95d0be2dc4ba7e6193228a0e72446a91a2dc0d24d4449221c4469294c433c58c3729e5484c94f11226e4b4548cf1294c42249d22c4fd6312d0ab15b68cb314f5555118b2dcc34bc0af33ca489b2a6a289ba6214b22c678564b2a9653c4e8972a65752f04bc1dca922d4b28a1993f0a484b93219e45a5e4b45f13f18d4b5931552ba1225e92d0975155130c19e1514bd2925a618a10fa26c2f54524c25e488c313226cb70a135c0be549370949524dd8b0da25252c9939d430af08d15e5b8519320ee2a44994a0912dc529562244d81e49892f52c969510a50f64484484fc9b2a24996315154d5d05b8988e226c46a96112234972442c60cf1a55552c1a53f06957415a274912244bd6b0f2a4860c44a62549aa12e4bc5e4a4a6e6b8448910a509b2c63284d93a16150d3715f354294a488754c51454879292aa94228cbd4ec2e614a5cc6b3461444d93b1ae4c8a18c3504988a0abe16119e4a4988d516eb98ab2fa57c578d70992b2968c21864c43d17328a4ec6b95f2624485b97e39c2642785cc470c2ac845a8a598a517e618ada6e53425261a6226c13c244c322430c2b2761865e8a104dac20f2a49aa33c25233c910a11e46184d856264b70cf1aa2349a8b71861ea960ad5245853129a143634a783d08b1f42eac4afa29a56a520fa5b829a6e33c6184487f15a0fe17c59a522dc5f88f0fa358b1a7626c4ec6197a2626a8d72a413157c534988b307f17d2914f21ce712a2bc1ec4a4910be6193b14235c679be998db0db0cf30c35c194c31361865e86191aae8a18911ae30c4dade13118639c5f8cf0fe2187387f29e2fc4cccf07f2f55d64c2f5350d71ce30c6d92e37cc1))
(k 9 30 0xbd0971fcc12622a4e30bf28c5692f30c5892b0c31291b27193111e29c9593b25e2845696e1721dc2fcc10c30b62e4a69822cd2927e4cc9594311e2645693524c2cd2d04d9820bf304692dc16e5695e2a4508bd1b24ece10b72ec04aaae618b195e2b45654905c89d13661a622dc4994f38c508b10b93841c44497a4ac5d93725e4ecdf060a624a45d8bd2827384a4584b32666193b1764ac5f85f9822846c8b11ce6785252f0990ee2f42f4a52622854309b1729d897a5628625a5c89f276172618af1422fc6f9c2132286519623640a54ec319352a628c95a824bc3889515a33c27ce10a5a6a4bcac9861b25c84d45c8ad30d29166609ae36c0792fc548990a11832dc9988309a5549f88f5240b2a482d97e4d85b84912e0ca5494e2769892f15a708ab15e4b46f8d70ab1c2514968d72e43045f8b950416e0b72849b2da5f95511e534a994710e2944496125e2b45c9b233c4c45f8d725e29c568470e2264468b726a5d82ad3b0df13e2ec5384d95e2843ea624d44c43e96e262529c636cd5))))))
(br 112
(k 9 27 0x4b9863ac5d9614a53d27655c5785e8d904f97a17a689a62ec75a5e0ad30d350e3126344538c32fc28c558518d31c64a8c30af3442fc758c31c6568538bb1b22ac618d11c69799a1473644389489e90e29ceb15a334a58b125e1665f8619a62e4718d135413e6086186198212a9e8a109592a4c9b21a6689ae12f25451c4a93f1025389d2521620ab1c4a72f44bc5e94214e568b907d4f415228ca99591729885191e0fe2ac2d88f4e449898936256a48ab9312b25dc3b95e2569e8d712b172354bf3443446b8af26a2849c92d28e2c451d312524f8544d114a5d85f9666f85195a9c92f4ac22c9797e7189526651c9f93127a274558d70d727c548b314e2e4948bd14937c688c939c1c6668a32721462ec718c325e39c539b203d95e2c49689b10227cd716625ca28664992fc1662b655c371ce51cbf52417e9c9c60b98fa1dc51a9214b56cae8850975841c8be292204711494f44a93916138c5c9854a4c1030ca314ea29d6628db06a9a639c1ae608d30699623ac6fa6a1ae1ae9a8d51fc9f06f93e4089a8ad8eb29c4ac6b9624a4950cd0ad3ac698d72a428a4d8d72ec2fc408b996115e30ceb314176668c11a65e87395d07d3145754d1574cc2e82f97e2b4968bd1aa12d1f4d325e3ac619c636cb7)
(br 117
(br 106
(k 8 21 0x12914e3344a4648a91b207d4d4608b12f5292822a4a494e9e821c9a8a92cc4b8df08b31c890cd13e61830d291564784f84f966252a993626a334b70c30348a94f4931b22246694b4ec978126548af197364b713a1529892b2b408128a5b84498e9797514e0d64ac31d2f08127615aa296e2862a44a4b751d3d13152c668b12842cc958a293508d2cc8713613622d2f08315a244a9093256538549551425b84885b95a6385489f8491f4bd32c2825992f1562764bca38811d4308448d627c4e8b71626b8a68c7063a625549a8ab52c6f89490e29cd1)
(br 98
(k 7 20 0xd929c24c813343a89b1861b24e4524b689255887122284448b94c49b9ae31c35c949be0d7292214498cd4dcb10c34ac1465b92f18e71829d3526e2c4959590ea11a0961d441a56106234a71312567194616e6685b85794620cd733c4d4499491c64dcd11311621be9493315a1826b89792923421cb339c5145786b88d2dc2dd4d1ce12628c548b737cc9)
(br 99
(k 8 20 0x38c738db2b49a8990cf17a39c6d8d71c630c599be172658b7042a5e13e1b6568e726c39c8d26a15a38d430ad5844c8a19962dc8b0d71ce0ad39c2acd14bc4c92b4bc4a9832b24f45889597e3246d87392917238c5f8db13c6b9be06491e2cca996139c718d7286bd85894317a658958224e71ae36d2f2c225e112958979924f4a485ea621c69a864a6e1ce948b937c38c6493229239c9d92f1ae2b45c9961887389d8e7142568468f6264b08cb0bd19e3252b22c2847386b8959ce47873b3a1ae39d6b0d11ec36d4313258451c5e92b1b64a44bce70b34ec5c9be2a639ccb0db1ae39c65aae338b7544324718648832a62fc5c9351b634471a5e15a3446d8e225e3446bad612630c7b0ad5844c9431962dcaf)
(k 9 26 0x2fc2c4a390e2a450d3f1865f92912e29c498cd26e27c528d94ac5c8d119217e718648a72524c4688e315616738c9e929126619be0608cb4fca397e08332c998c6196548711be4dc30428651c631432a2388a384a8bf116538972a44cd3532c9ba5653c468a78b138c3047187510223531060a6e6884dc8d27a1a4b38a3a8629c6592b0ea294b933c6d86682cc59ca192a12aa38cd04e8a70862588b08919d3d09e82d132548478c6122458a18ce588a199e95996196608bf0b10932a4a18610d6252598659122bc4f9921822720b254c4fa524c454cc9182519a236ce70ab129286738c90ea1924e8648a727c9a84eccb073a566089f2c428c659b236c4ac9a85c8a8aae282b698232ccf35c4d46684489933c4cce30a732c0cb2b629c50a7e5f8592722d61ec2b94109d8f6509ae1424f84a55b30c568c912f25260cb795729a719371ce6c80a4cb1862b46494f1be4dc6b8e32a46d96e14637c0a10e2679491434f5390a72a41d46f854945272678bf51c07120ccf2642852f32c5781d53d4a421d3113e2ac6085399a25e6c866966166648548df38c33c2fc1025f95510e2953919a33c4e49f2ae2729a84f982324a309126a524648ab17e6f9a20a513227ccf256244a39292624bc668c11be2a4649ce36cbd))))
(br 109
(k 0 0 0x0)
(br 115
(k 9 27 0xc519a35c5b81566f8c51ae2dd312c4518348cf0f2a49264c4979332c64e4b4961314ab1162343f93718e998a509329c5d9522c64fc4ccc719e294b109728c2ec6f912149152638b126237d530df09127e63a561333144a84089557c5d8b725654c9906698a0c5514b78ab2a64dca91334ac9c8cf13a2254332c15229aa98811322c4cb1532c64cc5592f37ca18a11464ed290089244518d74bd530bb2dc27cc719e5e81049318e2eca934c0678d64892f0c721ccb0d71be4c8679425985d8c538c09f314679be1be999450cf4b41be678cb2eca49391465044989b0cb33429c6797e0a52a45d8cf34c7197212b32ca893916624ca588b15e28c9f8852a62e45b93713a4a44782dc52ca504496e58aa660cb99330cd26e59c4cca9a7e658659661965f98e0bd0a727c4883889135cb714611e5945994d17a9c8cb34cd10504cd4b4718cb16622c578504cd4cc948718b10e32b44bca90e21261295249b2dcc709c90222c4f8952f225e599472ca4f4a88a926631c688bd34cc90358d709c916408a692613927c3f94b14a139144932fc5589c97a6892b093324628df0a8a56114b895d28e4e41be628ee1b45686298e18e3f84ba860fe50c4c92a35c688c932c23c5e89914621c4489513e2142f46b8cb344244a70d124c2654934c17e638912562b45b85e95f32431cc538cc1)
(br 108
(k 6 21 0x27c514d505696e9794d26a53c9d9311392aa3444a94f29a5e8c50628812922845393e1624bcb125e23caa949112a593115f56c6096e5f9c61312dc6995f26e294bb196334438b927a33c618d7)
(br 102
(k 8 26 0x32c2c44e4c3286bd953172126648bd9a25bc32c4c4d11862e4648861aa4ac5eccb2a62e4648a989b344b782f4d119624c598c3192218558cb1262cc61b2608618a618c90c32566585e8cb344186658639a22645c8c91cc186658559a250c5c8c95ed991e471832c5c8d1192bd9810c2172344659413442f4cb1262cc61aba324ed83447319624c618b30ab2e464a72344658c31662e46480e186324598d1172278730c31a254c598b9192c6af612b32c498c337a2cc64b2617232c648d1326d58f238c17217a658931923c8b318638c09ade2a8a326652c2c42f4cb172324718719a2028a62688c311233c32cb3172324718f20e6262688b9135324598c30ad9a22e433cc3192ae82acd11962cc61a9638c675d42ac9492b0c30c72c4cb13319e2c4a59430c530c2cc618c54aca90d52e401ec790ae28c5c99655a622f463953344648e358cdf27e4b4578d3)
(br 96
(k 7 19 0x31c6f8b70a116e33c9113b12c1363545e8cf4ec590b11d420c52ca109b4bc29cd12943145b8df19e4bd470d319e959be284a493b12a2726889799e19e106688965e8fa5b8b10b25544a8a119e4882f4d11462c4750cf4acaf14b16237c2dd2b1375142bc59c9518e16e588df58c3545b8cf1bea398625e5c833d3f2ce53c4992f1724dc1729b98e05b9263e8973141fd2d0b92bc6f97e0fa5684ecc717a11e25c5399e2b4c938c658d7)
(br 106
(k 7 25 0xbf4c4930d72ac508992565044d93d1350f22fcb91621a2648a48bf18e618e337c6583c86b34c5c94715624c43891136554a49be1be1c69a8489a24bd310d12fc6385c9861a2678792c634c658d713a2b4bb0e3043a62688b70392fc618ad0c32cc30cd717632c69a7e1a6a288b)
(k 9 28 0x9b4bc26cd10a12f4529450a48bd31cb725a17a579310c92e42b4bf0b730c344cf0c72662e4c51460958f60a3a92528aa8bf0be9535553b126489962d65797a052ccb4c4bd27a50c979332569485e8e327a15517e4487114228d312c44f81552255312a11258a62558bb18e0d65641221d4e34ec1dd310489c65995b29e26c568ac94105b15b04b58d4b2d626d2929e4c49da8612212e5e9390bd4eccb0408b112e15b25db30ad9672c632d594a4c50c54ec1bce32da53c989474cc4fc296b1ab65252f0a398a276b683ba6253c568cb25e958bf8bd1521292f42f9620ee7197e19625cab18e6186196e17a6784fa764c42cc94ab21571ad7530c978a31572ac9693927a29c30cba976256658c726e1966793511a294a78b297e5c80f66597a142619ae0a8aa64f4328a324c4e89f005792697855106a09611acad33c56ca70c52e43d8b095b18a13e3494109f4d46797618e314c304f946204b09ae12e4d86282989f8d2504cf2ca2245c95132c32cbd3242c42ec658bd224488d713e2b61692bc26d3b4ac498910479122dc10e578bf4ac2c49f0ca245310bf2f46baa62b62b64d93f0ca244c90bd0cb2244f93a2560af2c40ea4d99619620c5d85b90244857a6a0ce5e94b4c4488409ae5584e89f8af2762752b15656427d4927a13a1561690fe55ace2fccb058a662ec4187314e47861c2fd4732c5395e162408bd13517a488a392625a2bca793e98810655a622fc508af29e26c4793d13e6b8398ab0ab2bc6b8a92dc1221543e8472749f89fade0fa408a98ce2dc6b9923d81d4c91ae638af8ab2565c832c558a72bc50d311722eccf1350b74c466d2b05ba625bca192216ec89670af1cc2bd412be13f28d2d12d1f42bc1bd2d26a5043ea7625aac850d592e42dd4b13126ce3344df00f4990fa55c3688d3144282099e4d4968a715e31ca688f1a22e425a1ac47973344b29492ae254a19332561f4af8bf2dcd3)))))))))))),
(br 113
(br 111
(k 8 25 0x10a0f2172419ca2aa5d4a115b2d458852cb92fc4d94f0c35245589d1ca5f99d31e6045a92715e55c509494ac30ceb26e4bc2e4c712d13130c9494515e768e9018809a5687b1e453c9c92a2624dcb511a4897e4b4938af0ba97e2449488d2e4288a12f428e7599e2565d81242da4c4cda961cd6b31660c52d730f61122842852d262b183daf62ec3197a56c759ae04c439aaa2a87d09895a3295f2fcac96128226c6b9451552622346b8a55249e8a136414f52c52c6b12d2544d55f17e958e514b2622bc3d8e551c605372924f4d30b509e9420ce959591222d5270911272d45e8854c413127a9392f2bc4d8bd12b0fa1469896725e5a84aada13512a28d2708327a4bcaf2ac26a4388516a4684a8b55652d028420d2d21c3e89117104d244b549d4b0af25a4c4244ab2e45d4b895932a52cc193d156534d312d35cd1)
(br 105
(k 7 18 0x95214a188d07f08d14e1fd7910a2523895d2bd5708d51cb91c23640c22543982bd4914e53c854ac235292626885c97e49c4a4095385351b2938892625845344c52d14d1569b89aa52554d1068a6a26aa693153c4c5450a1095524bf2d4294c709c982678448bd8b195552d310949224a89493151c1335fc952ec4c4c90c92e4d505d8c92721ec55a4e1f4529372ba0c249c9c9370de5bcc10951925c8a38b91765ad2d27a738e5)
(br 93
(k 6 15 0x3646296ab49550c74f4748c53245589a8d5296394a290e1b29887295e0af394608d94b4364d70a689d12a53cc51da758628e54c4ab8629421bcb986a8b61aa3493a18a3b8af16a27e968ed30c24e639ce18a3ace1)
(br 117
(k 7 21 0xa297229e378a52526b829c9d2f22bc97a5a504998cf0999622e452a4e31c7089b92f24e234d90a53042864b4979ae2aa6c8c7192568c31a52629ca4e4a835a624cca29632aa3389f1222b49493725e2525f8e11b231c6496a3b4254519411ae4c49492f24e15452a92564a78871665349b8d92ca4c4b6a72272b186baaa1634e42ca8a13a534c915a3b4c5)
(br 114
(k 8 19 0x1aa4a45045a95e2da14b3545589598a30474a8236d271330d512225c548d95045a83146d8af2965246ca829392b25298831531052a8226257942aa8988bd8c2544ac97928a3a4aaa7a554a08b393f52c4fd7328e5aca19333545e92b2522666d8c71b29681f4d527a2649492d17a2826385098a5c8314d92fc27c5fd3335e5b4c784fac64c4525270a19492ae4284287d20c5a84c5431333a52d57c1b63a55f1822e46f1272fc0b65743589f24e4189d0de5ac6d8cb12e5784d89324e52c49d5b4fcc3)
(k 9 25 0x1ce13d0a12f52713739c5c95a0c31ac8314527c2f42f4579271ad5915727a3b4aa8671a22e49c89e24404daaa13c5e8833b4359ce2bc27a688e749c5ca5e0154d117a56a4e25c20c578a79372b4b928a4e46190e1412f4938ed1a2518050a9220cb50fa2749e94349c2a20832d43e8964f5270d656841986a597b14b2e4b58cb3a42a226cb502a936a084d88927e15752cad19e4bd3309b26e4fcc3026d3325e2a25e8c2282204b50de2ae618d619e6899236c7098e04b14a958768a289657829a95a4e354aa93f30c254e717229a2f4a48a0a5a4a4e104b16a3849b89b1ce25d3912b2822345281b630d2b1ce258d11c24dc97a5a4a49a8bd18a4e46aa8e14f2bc19e958c549c4d93512718a35436c6a8c52d43146a94a1b63446292e9c8629c226a618b90274a69864b52b2aa28c5c9ce2c82bcd50d51b65a8284a53b46886d83989b354688cf53c1a29b8a72521a233c6d8689aa9694149c12a2b224ea39632aa5155f12767c4c96a12d2d58f27e6186a97239c2962d87f12e13ca09591361c49492f1462524a9391667092212912a9693505d12d1426a95e3443b4e70e749c31c9f82be9ba8e5a95513f354c314d25a49d2b0a53145c4629720a525e969412522e4628d517a708769b641839c4988f12e4a92b2522c44b87107b315493849695511a274508af8e133c07a6290e2925286792212e4187317213a6d97e27253c5a9330862f4278d50870fa9a8738b52662146a8274b510a234a88712824cd491423985a8508d54d4610e70c69ce55c4b955122c084ba8a544a09da28221cc70c730cc93042526a8a113a2ac9a89ba8a1454d49c8d12d45e852a62145294c503294b5945a82b42b55d1323eaaa16a5147326a2962748724e2f4304c52fc7383d84ca56504a589b07f08355c3c88529a6893535cd9))))))
(br 117
(br 105
(k 6 10 0xb10d54d4a39ce2b46b94e4ccad27a4b44faa629235cb3056535355290979ce30c658e11d215a6a98e08f39c23c8d1666d814a4792d3a460a9e4e48d2aa2fccf)
(br 99
(k 8 20 0x4bc53ce918a384678748b90e9264528e106f354524c515a1663244d8c51766f8598cf1d2314658e119c4dcc35d436c598e10771723a423ccf1c29d8568db1c23a462b1e1d23546da9215a3a4cb0cf1aa32c931532762d4949310ad4bce70c5196384748db0b91d2314cf1cec39161923a4628e119628e5547484a8a99ce648224d518639c7495a09f354648751d24d5491b6188648e91c21966a8c514909339c658659d2314b50e1171354738da4581dc4d867262a189333c51c568e91b60c51866a9434bc39c6d8e119e938bf8b3a5e648861b62ce648569d232c628e1062ae2524599431266a8aaa88234e71d2314708d512f32c282738e918a32cad2bc23d2f0de6495d2c255c6a8c326a15a6584898a51c4c8a49d233c5c8db1c2968ed)
(br 118
(k 0 0 0x0)
(br 103
(k 9 19 0x8d1623385894a59c9a851d4329e1dc751b65549c95b1510ee5c9b650453d3524e4ccaa92d2722ed3702bd372864b4db26c1825c9552664fc938bb23c2ce28c29a8e53c9989b0a7a8e9b89985316725a4dca712614e3065cc33a9e51854d5929e2664a8ee9c89991e62814a4589a9522553b28a478a709d55c50a9e51c13d29e2856f08b4fc3c9571352a4524972e53709d4b4669d251d3128a5c4a693d26e4ec9a9330b94b42e4750932b26289b14f2ecaa9c21720875cc9385c9624f4b0a8e2d42669393d26a1729692a1b2385550b54e45d99609b13928c5798a294a08e91b233437808aab8e910ab29722c456c518d92d456c25a9b9460e61ec518da36c18a5192a19a4994e6b8a38631462760a75fd570a55b54306308529cb6a7e10a1c2a38b50e927a59d574cc27e9994208b162538cd3642d44e8be27e4cccb17335c2be51c9e98260422d731572d45195327619b1dc5388516a66a6e13209513a32d332865885494e15213b22ca9845a66aa86b9430dc32c9b8c623c1424a8549964dc311b306325429c8b0f62a84493a2e69f96a2662d4a507330461ccd49cbf)
(br 109
(k 7 20 0x18226a4f43093153c26a3793a9695d3324e42353510a4c84c828c99574952e4264564a30e6458ae94727e948264c1294a09ae09d2fc529620d706b9524a49c88d2844a8772929992d3a4568c31762ea39c9a95b0274852662669797e9f8bb95a51c4c88d14a50c9b9b228a1bcb989ea6e2b41bcd70ad30ccd)
(br 98
(k 9 23 0x4cc4284713a4cc9b15a2e422c5f5832252d3245984da6e2543b8a52523642e69499a53c15a64a620358d223c458912f24a52d1512624dca4933272504949262523b8af2ca364e90af9313a4518772de4fc978cd2aa26cb394f4d42921161025794b18353c5252f4e455d5b14f02d5d49114f01dc751fd3951c1c4bb4b42e854c5b53912630c599631769685d18294855ca8961554a38b29294e5450968b695e1c4a78a74e4594ada5e568b292917651c648c1274669c21452b4948910c32ec52cd91920791dc48821d670a14bc4a848a5252d330892cc5e4bb08530c6c84a86c9022cc98992968448bb4d4d502c696931184258c65cc9388d09b8b226e9c8b085788a988a72924d4930ada62224649490650b2524648894dca3028e3d88d2ca24563146146448a70a7172224b69261265655b4dc11a9c89d1aa9892a05ad732344d9264d4a78c989cae632531053aca299490c60c211a4982bd372629c8c90af126a4ac62625090214f0a492f5449cac61675949394f09327e49d6f5cc26ab1a8e9894b1312922624495956c4e4a4b062e477165364d7)
(k 9 27 0xd50794cc3794329a29ccb1c24dc748b91921332a251cb19452ba6a93d0aa93a244a6996948989821674f4c31be35c4a44a493850a66534cb262304648bf0c337c5c8e91ae0a704999629d3335432d2914a172668c116a4c432c669ce2fc17e99992196748df01c4a48e62e4648e92744c894893224538df35c284939330d53246b9291ce2e4608bf19a3a46f9624fa7e0de6694d2862852914a32c5689d2764dc5384eccd3a45f8c126230c0de25427c2594e0853345914251c45941262948c915a252a88e735455461a6613314e2c4d53846f86686ba4e0c10893349f28216256898a765541c4d73543343349d3a449c5693b2724c4968bf18635c539ce17e6f8748cd27a53cc94fc30c14e6a99635c6686a9c20c313316330c9d0ba6a8a91223249b8d7095334254648c33046f84a9c23a529524b30e11313546f8b91d235c2526684493126627a6189b3542fce10c10d532c7117237c49cd71d24f814c524aaa6651c499433549c8a50a7252668b91822d46f818cc11726b832ce11be5f8e9254162618c11c218629c4a41644f494aaa4e93e18721419a50449a4e3046193e4482746693ea88449490b214e4a962127554a593d28e999aa3a4b34d414e2864cd2913332ca09aa30c4b4e11be1c26484c8ad3a44dcd72ec2ae2ae276ada7e29cc309d4c410a2188b4e46594319a51c9785f9772a65acc189328e49c9c8b52b45293713d12f292116aa95a534a188f2762845989ea526a85953d0cb2d4e90cd26e3a4a494314a9a8e717227a284748b935cd9)))))))
(br 115
(br 107
(k 6 13 0x658bb0cba8e5cd2d2ec895449c943146384c11863a494898935093a526884f5351766080ee939a21a24fa9a698b3)
(br 93
(k 7 18 0x25c955a45297a3949c8db0e515731d2b09526e4ac639be30c2765e8df1623b4958e53042f49b09b0c1264cd034cc12562c5470af4a450d4f0d3504d51c20d3354618cd0d319a37cc11c2538264cd18e748394394554e92747693d28a1253f073614959370a7a964acc70d3354cb)
(br 148
(k 9 23 0x4a88d1394f4359a2095344a915a1126a846a5e09f14d53caf92f29cc90892d40b512725553224518a68d52f650c2a64a89713eb78fe4e4bd09e9a214d3454b12a51ca192f172498b394d1420af2e45090a5cc23d430b91662a4418a114e4a8b7850a725e8d527a6d9a65249593f0458578bd95153c53ca88a12aa2bcad2f2958c31060de30cb304e96a659d24dc13ea089b0a491e2548b187296234588932bc2bc254932d42b52b0af10a618748748da256276acaae16d1b44aca5ae29c874aa62ce5ed2d0a39d24ec3a4968b51ac49a9211615e95a9aa79922564ec4f88f1622d4a904d93e2ae2c52d1664e427cc9057a9a958a68a695e3a853495192369a21530a39669589b12656c9397b04aaf6a08b5324558649a64fca58cb4bc4bced1c26389f92b18634c9a8db37c2f21fcaf9222865496a286a799628c2a4b328229c2b44c4b54bc5893b25627e2ee9c9662545a87b2c649c6453f4f4554554a089516a9eaae0408f6a18085544a491aab9661661753d07d6257d0b328653d610b532c1bc4785fd2b2bc9389c836a4ea78bf8fe2962e53f0cb67d4d05fd3f50c4fd49143534598a4b6a67d2d344708c31be36c53cbd0df2fce5)
(br 158
(k 8 22 0x4aca48b34b46083352d4e407529a4dd4155c978a3a724acc712f24e54429cc128206092652c4b8a952457927166368854d4c91aa37c20c0ea498a11462d49f28e13e968938bd4e44d4e51275044b42a6a0972304cd0a6b0629aa98ada82324c7344354689b6296286ae8a1a4e394598cd05a527534d10d14d49792d14e32454ca49352e626e9c86393517ab384dca7554a18c9304d305399a1723549d0a94bc5a8c732c458b54aca196529e256a68b32724dc5394114a2e46885a9962fc698bd26a7481f4b112a29c528b51422a44d4c109592d2725596124e09329c49c8325a6088f18e688bf12b1526a8b31ca1d26f8db0a18549a23a49a99a1529c88b32c0be2cc35854c7f20cbd14e4d4658db286394d34c42fc5e8d519232ce1)
(br 118
(k 7 24 0x30c1f85c48b1452b0c6304a09352864ec4b96209331cd10c72a4305390419a29889f2aa6094f27e2c4548bf0d12f4599492824bc619461064d4ab93718e578272608832b224c958953452d0959965a8d51b63241369685498628c588c10a3344cd)
(br 163
(k 8 23 0x1aa25a608619be13e18229e618cb1566692b1be1aa095304668c92c63a4a9a6a26a45860a962acd329c0a5a8a4bc668fe25e9c9a64c49f9351aa4ac4d8e117e3a46497a14e2c44e92d2cc1cc9f8a915e49c9b92b2924d44ec9385788b254a58cd3042860731dc3695666a6214f2545e959139324669a6688598588c32e4304bf26237c668a894b27214d50cada4e62c53c24ea1a5ea994527e344cb0d1172959ca1411322cc5e93134c4b42f4992625649aa764fcab88b15a2c46893725e354a2897256166728df36c3441ca2d468a56584ada9a0c34ac528b32b239466a9e05124caf8970be1dc9f83e8d620c1ccc34ace916629a0c5b26a69534acd11b6588ada8204a94a689361653053718313b34cbd0e91a229e95866a5e4dccb15325e12f30ca78cd5c49b84da4e59c2d44d8d79164bc116c398695834d672f468992384c7)
(br 168
(k 8 27 0x13953cc90a499232c574324b506b53cafa5674864a6e1d2988ab8e92ba54c5797726e57c9f98608f59ca793f26e30c69a826189316a2c424d4114d28c0daa096657c3184ac1acc33249f95d1469d94b1564c4658649a697858982639350cb14d2a45f8ab2824e49d8c33942b6728c929c6f8658a51424ecdb1c235416205d2c52b0a34e46498e0bf2ac58cd514b17e3a98223449c4dd35102594ac8a72ce26aa78c934c2fe9589698e729a2171504a28448408fe4a835a7228c344b51922a49f89d12f14b4e4988ab31c958989824d413134d4d25e2f69c93f36c4e4549ca38434c0be698a31669d93517e4acdf1d25e8cd)
(br 88
(k 7 21 0x4c4cd1b60510359894ad4d31c4185c93b3343349914112d4ac9a9ca15e08b2ccc71ca3a9a208f1961660d64f9272965ed4f0fa20c8f0fe14d49caf06b2b64ed3f07d1064ec59abe9598e5045c9373a470838445a565046f93710a2749f8cd30c2825fc29e45a564dc23d2714917c4b46713e0575052f15e12f30c8d31c669353246a84acc31464d4c1)
(br 83
(k 7 17 0x6b1462ce1d4bf25e17a5592b1863245ca722ac658c30862744885e9823244a8a92926684d5391324c425e4d4a79522649c99630c709ca13725acf896b1e53cb295f25e5bcd30bd37c1869c9571464b42649a8d511a1f4989a637cdb)
(br 78
(k 6 26 0xc5a7e53c0bd4e4e512e28cb195728a6d85a9965545054b25e16aa49351527292b2762845c8a349c5f8af25a2a62cc9d8a931c6f83e99a34c32cc30b0986708d50c33041552d4709592724b49d98e334e9)
(br 73
(k 8 23 0x32c2a46199a196a18d312b12b234e926e3045c818226a728eada83948d069a6a4a8699d228c5fb1a09a3a5a11710e925623434d3117e1745ca9a1ca9a8b88b5172408089971d23a8c26886893518265c4092f0c7504c69831861d2658df19a448638688b51446695f08b18c3a99714b1a2c68c13246a8609c21824c4af865a961531ca2ad2753c3449a927156a1869a7e028ac2688ab4b43352b0d11c2a292f1390c14bc3346899625e96866a6212f32496a8219a272a095911a4098e35434cb95e424e11e688b932c40865a6a27e2cd731351d2262394d114d2e54f05a9a24d8668d11822cc44a8609692727caa939296688c10d64bc74a6e1a25f8609c23556f06396a256234511561d49a93949ca59591466886897e30c50ccd12b3a452ca692b2b47085f9821162bcc9172355650bf096a82648cd0c73a4618cb1aa3846fab60971862ac9c88f1722cc9692b18237c708d13942fc4d2b622499)
(br 68
(k 8 28 0x988732d225e354aaaba12a938b916a1829c8ae99a3a4708c915337c96af697a82524a78a99862b4559310ad34c5294b24e15a2845596a29266854cc93a4324c1196384c70a999634d3f070a5a12d59d390c75bc4e56512f49c31d5d0c928c9f9491be598304708cb2541aca30c73a4a486999a2cc9f0939962f4528d51c25483243a46b17a4bcc71722a4618c12924c4a08cb1c237c6a8cd4ac09b4b45a93f12d3345686496628453ca0a5e2945e8ab31c549310c930c9b92718237c5c8e11963555b0d309d9a651852939256282408ab9926384c9821326686697a12734ce934428c34451982192938699d24bc2823249b18666a6a1a62e46a8a926e0b334c549631163553914655c4b8af25e4ac688ad27e37cdb)
(br 63
(k 8 22 0x358c726a17a508e534c17a9d86b14c304730728952f4639350d33047b095156334830cd12a45834cc128c2aca913730c958c90c138454c2d52f26e52c708d51924ac669961c2324698cb26a7489b92709b9829a8a4a8626a958a49430d656c958c91aa11e4dc648d54e44ad414b44ac939531aa23c9b85186b3046389a94b34d310c710219a4c89395618e4f9966881dcb79a630cb909c85ea866985c9ca31c618cb1a2354db0c11462d4548bd0cb394bf)
(br 58
(k 8 21 0x34cbd0cb3944c8394bd18e34cdb15a1967489a92b27224ea58699d236c988bd3443a4df18612a4794b1d24dc979a62bc518bd1863047297229e26268868a561724d85c8e9182525430d12f432d4d1be30c4c99a19a19650ce51862f4698b915a3a5410c338437c6897e05789ca9ea094526e4ec59c2f6a0b0615759d712da978d108b1a229e74a56638978d11464e52719a3049a992256334729370cd4c4978bf0668993446984c8a924e294689ca658ad0d12f44d4b90e518e132698d115a6d84bcc7068a82264b193524e9c8689a6648638d33046f8c30c3384334339631a64d4519d2b2832ce51521962a4ab18228c2ccc70cb2e431cdb1d237c7085c8db30c4bc19a2f44c8911462a48b2c69c837a5a25e3349595e49c9a961172304c956c304d5)
(k 9 26 0x50c2a468b1a0bd50cdb0cd4ec18e688cd1324c455a563042fce11862f25c804a4c99633452d2f18e28c559312761426d92b1823845c8c359436c6892d1324ace525e3a4708bf1863248f08f34c518df19a56c6086093b1a23a46484e491142a08e131c4c4618db26a2fc5992b1a21664d4668d12f4344c71c23a4648c12043946183954d3445e8c71c2304748c91942f53717a6996927e52c9386d14625c549492724d4968af17e344608c91c237c6697225e36c958e9172384668709822f4638d1192635451aa308688a315a34c31c689ca1425a8cd1aa18e5e8e90cb1d2142204478ab1ca2564e4c717a688cd1aa2e58d0d332470817e2ad8d12a23cd11163546f8b91923846998217a394ad8bf1be32c708c91823341349682695e2e4478e53449906da4e2e44ec2343953b54c5c48f05131c49c7289598ea68335390af31c4e4d32ac394b90459ca2a66693268834cc71a25e8699d21a6648e101ca86324959823557909916a0613946686685a89a34cab344344bd0cb31c34ce91921a631c344cd16a1a25e8c91d2408619c210a1b6728970c20c26f8cd2e44e4689824dc6ab4224e36c958939a238464853cd11922f4979a61ca5c8619be1432b665898a56324cd0a330449c728cd11a2f434ca1182384748c931c6a9375946b)))))))))))))))
(br 111
(br 92
(k 7 20 0x162599292a6106628ab56c468a526a1ca5f94f0d11a6264364bf252284598c51ca33452a561b2344cf0a3294631947318cab4c4bf0821449c86110234c2fc296aaa620d633d352ca688a89661b2628a10ac98a235292f42625f8d327a2c49495b1663149d8a32569b8aa83b8bf2f49e84485108b264d10c713e618589a633c2c456cc3314c900c64497a458538f628e958959623945548312d1552bd591464e464929166708e9)
(br 99
(k 5 12 0x15a2cc6293536c768c528a30cd91424ec1562d49b344748378cf1d2648e1)
(br 103
(k 7 23 0x26c8119a4b4528a92664c4518ab4bc948bb1a6022c9926c44a5a136668a9099926648a3a521372bc4d52d0d24c426ea7a5213d4b547026c4ca5a0ee57aa6132998c90bb15e26c4e90234c54a5e5689992a7082b52d066a5e6d9661925a86da4e2527286497a1b66c82e24d8a32726498a06295e1dc5e8ad11a648a92aa10e5387d0c50939732352d2ae55442936192a7931156688e9)
(br 85
(k 8 29 0x3c824879214b30d229c498bd1322246c8a908b224548ad0d252c998750fe244399392f42f4a713a0a72b4d90fa13a6d89914a3347297e0d94ac6d9da284394bb12f19a2f4599ae12f35cd3012298896a4e2bc9a97a2f88d05797a5244684f2ce358831325045dc9381d4a4a8e1f4939652aa4484b4bd2821f53f2fc49d3d18b17e4f4245730cd56c49d4929c1ec17eaa9612721f45a8af14149c9e8d34fc1ec4497a127136a08cd2aab48468aa97e0bb21c49caf136968938832d54d0cd4d412a27a3aa8226459cbf0fa34c364cd0890a25a8538cd16a34cbd4c52b08917d0990c22248b2fe49c1396f4c42554d2ce13c9e9ae688e9)
(br 78
(k 8 21 0x7b04c9666288d0d712a508a51521865f89ea6e4c41e40c4bf1ae768598d92c43b4b50a149c30ce50b32f47d1422249f18a5053f18613f2049b2248926c508c312618a5045892b1b52f0bd1ec4f57701acc517c4d86d2b4539350891332b46297e18ab4825aa998a5049c8c30409124d8224c52b4539350f6ad84f88b09993624d5b1412fc3d85f9864d49703309130c296ad93610a4b8bf14e049aa625ca11622447d116136568d911276992b0a665492f28227c5353d11635c519311362b44a9531ca2cc9592938474811aaa9b23b46287d12218a9b87494a4ec708af1426d8d3)
(br 148
(k 8 31 0x52856c610fe22420459294205491e4419662920e659859936ba83c8853144b8af25a2fe18a6d94f30c4686d97e0f225c9f8db29e4dc528bf15e4ec989322b61866d92d2da4dc57942186294a904098a36cb505896636d270c5364538619ae18a5e8bb0d734c728394c318a0a930c6b8bd1122fc628992cc3346186698a6d8509b27682cd370e54bc00eaba429123952b095853966508e5294152428932fc112a48ca4cc28a5f97a29236d27176708e9)
(k 9 27 0x468d226a3e96d2b29694b0893342853113129a698938bd1654b41ed35324d104fc9698a1b69592756c7294f1926185e84f99270825cc514136c468a5152284668d317a4c46c9352cc24e4fd311664ec648e11b2314d71d218a2f49382b6af985324a79272562552d19a2922ed2f26a4c4524d314136c25aad8418d34fca683aa621350f6649360b7942a085188d276968b51a63252b344095a763b9b6598668bf1164ec588ad24e4ac3b4db03a9925546693b29a4f4998378324895cc33483173282a6a566885ccd129e09b2d52725e3b4af8e54c43b4bd0959a22f4649760cd2764e49a89912e4c45092d1da6d96634c628e63a55302c4b32562344e46d8a15042352730c6c92f08d3345e8a726a4c4708d709d97a6984fca695315b5049c98a27c266524c5544314ad1334bcb28a917a4d46c8a7324688e912d09f9da9792b17e5049c8b316212f3346c9b64c46986c98649c728bd18a3a4688e60d92fc4a85f95a3b4528970c514a5089fa7a49c968648c53349884acc5192618b30c335c728a483399a7082fc4a9c2204508d718a584599391b24c4bd1d234465514095ab627697ab63989d8d651cc18988ea6d9352663844992714e6692d17e3645d84097a1b2334c504cd3f26a4093d3241025d8d935c2b4668d713f3245f819a9d8632664b49a95a2845f9b62cc6c85e8bb1ae768ae06698a3645793525a4c4db1762726b8a909e84594953453541314bb9350f65a4c912b19235c6d9c21925f8ca3a537)))))))
(br 118
(br 107
(k 5 12 0x1291b6669510cd52c5d85e8c94fc1cc5d8e925e48836ccd4e4112669392742ecb506d99a5188b)
(br 97
(k 7 18 0xd512b04e8a929c168f22447092a0935345d87323c534af0791222a45354f0e69f8bf1ec1354ec42a9a38448854a7eb48584548a68e1254578f61571ec58a7e3445103849d1522d54d1464dc26e4a4648b55349995e1cc6391213b5040ea548e22244889b137136589331b65982c49d26a2d4112589611c24783da6e1c263a722524b41a54d14d4ac998d12942a411254ac236cd533425e708ac996344e5)
(br 102
(k 9 22 0x1613249993b0a9a5a28a94aae1264ed431324e451812a9684aa52354a28504a691251549324998a302cca917a29472a520acb4ac0a6a1c4c10949829ca7a0a0966644498792c218248899256525295545881923e89c9653053d0b11c4675612ec0da948bb3140c6514bb8479269696b2c21ec4194314644a925e4b6955272254e10d50a6a92449b22b63840850b294933244970974fc1ed4d09b294588c109d0a325ca912b2721695b4a28a51aa9493d2242f4a382d86e3843044ac18d2d25d630974a41064288960c4b44f0890d62a44b5631cc18caf01cd4754c5e8b1a9a198a984691216c5317614d2aa2959d11a0c660a6647856d2925a08609241a760914ecad92d1cc58420cbba7a14c5b039a7625a2d91a112b1826c9d06f23c4b4734cc060a5a9d9494f4588be88d2824492e598608b311e4a4c536c4d49684d47350427639a721391cc6503e93627a6da6e31cd10a49391665053729a17e3444493915e2cd450971124e88f1331126384485da6e2cc3297511e2bd3d0a79892ee27c910950912946294d4dc5d4314794f4254a29911921e4612aa0c2a485dd7527e325414a40e627a4d84d8d65a42a4911c215e5e9122769f84cc9b9c24b8548a3041a76488a393659825ce10b326c16648a76524710bd0e11664785145e912399295044fcbb4b4e9)
(br 112
(k 6 16 0x25e9692927258426c949122ed571e43ea5a3244b5411534bc948bd15e09f4b4959292253114625658c9c8969464a4c51651ca4c4b33046d8cb)
(br 100
(k 8 23 0x50a8a5a45a92e2ec26a508214870faa48538a29423892f57c998731564acb1957050aaaa89712c25684bd4922455cb093b5a45a4a18c3a5e9894b1571824bcb0931504182194182369222aaca8a1a6a508550732141d4598bf30a1947d15f2aaa285fc650ea54c9994b0b3b0a28569157654a096d26a515310ab9731cc10a282a283aaaa398508ba4d4b319e2ae4b95a949b227a16d4a4d92962d4d50364a10d52be54ca6a625843e98219c4b88b176968508d92bc748d1)
(k 9 27 0x12d0a09427285499e252998a08bc8658b22ac208b112f4f537112524504a116a6c8679d20b4959284948c53044e8a929228ca09b63440264974b456496a5e659492724d4589292567289d0a52d4394a92660cf394bb26e1650bb87736d2d2da5849e89491e26ca52962d4a09391ca2241cc9c99e1766284dd2d34459982141284688e927a4e45593509b89b8a19565349495a3a4bb1aa2246893d2942b4b510e5a4489552966ca760554c14a4d51ca1494ec9b81ac8314f2ecab146688d902664792e2acc129e1292762522669d8e628cc1136224568b126a32ca12826d95e12b31c284e5044906112958650b25f4b48671ca27c4b8a10fa3a4949b219616a6c8db18a344364c75545d833cbb0da4cc428b513a224598e91961762d44b9b231cb08d51a29b81e4db18e11a688e51b296818e4b8d11b622c4ea6e0b78cf28a6d8a3284c10d5050a966c8a08e932c678ae9b6558315650d152c498c71623a4bb067a9631c998c5162142609ca1b6394b515d1763445a8459aa2cc6586898e394748d94b49106d86d8a12a620c5910a4d4c10c152c5894112a2f4948b518a354748254749562d4c7196296728d92bc2645092b25e2cc948bd15632c4cc31c89166106349492526a8b10c74dc31c7296a0e2252284ab1350f25d84d30e2743296a554438c71822f4234a10974a4284ab4dcb49410a113a22cc38a31825a49e8b52240bd25c3c8bb13e2c53727626e469471f4689b225a748394c1176678db26d3102747d25615511a568891c42762564ec9485abb86f16d2142aa6a9590934bc999362aca109d07d354b103294208b1c4276b68ab2845b4b111c1c45893d2da0e5650569621c4998896645390e27e2aa9d95b06a96213697a924cc1953d5a425e388a11320e694a623442ac50c24cd521ccc858a7a34455d3114308e27e544d53322aaa28a28ee4c47d504d925a2940d52849893d364659ca4dcbf))))))
(br 116
(br 103
(k 8 24 0x508a891a4c9394ecae87f1525145189714a29e578d70bda9e648418b113635c528a922c998bf26e5044b432430a9694326e6548125205189b2549b85b204b2826d6525a5e828a52378569760af4a5555040ae4083a81e49b2c2514952aaa08504510ee50c20aca27e2743c8e210212aa08455c45046917e4c82d9290a297a9d94317e4dd33334688a713309726a1622a453d4123425cb94ac4cc2729a8974ac8f05486b4aca512d29c284588db2fc669a609da56a09290a12662a450c4d99a9685897e294e5)
(br 99
(k 9 18 0x19a057846ade5949a95f34c6c8e520c34c7725215616c5d86b3354309d8e50d6468b518628449c1bd29132284619661663b8b126a09349cd3286a7825a4a855420c3ba8e9693d09692a3e9620692d5350578a396ab583b9715542d53511e468b904d52716cad34c27e5c8af14f116314559314b4e525295815e3344e9571264b56b16b54c2bc9589349c991535c4a88912642548d0af1844eccd03b9461464c93a1ac4981dcad0951ac8b1832b624ca3aee2c54f04691213a498939624b42444d12a27e20c49c9595e34835a9e08d1a4ad2d42545a986648e10b10b12747089589f89f2549e9721064b469a4e095162364458ab2bc4883797246815561c1bd5d2962a61497736a6252b1554ecaf0a59060954b4a492221c25a57aaa0af4b454d4b16c2aa4392e34d272d41272bc9e96a1312bc93a5a11a5c8e1314728a184a8830ae988b50995240ca2627297127e1054f13f1dc9491a14f24e3284988214c3b8b296150c6913f159624cd92d4f453c9f334cb)
(br 114
(k 7 23 0x3354114a4d927286a78a696a30c24cb317229d291b256c3652b2724d4968bb17e2f46284b851455a7ea0866a962fc969550bf30c21d4f14906d3342fa9a07d2fca516629a0468815549b12252c2d52d49c25ccd1452cc9d84b98608d2d4a50a58d11864eca784b8be5aa52a18504ab27e03e92a66ac212aa29530cd2749d8a512d49c6c861846aa62741844cc532aca904eaa6584bf4c4cb)
(k 9 25 0x2953332c2188927251d3f15d09f99625c558fe59425c9d14a3844f44e9450cb57531272224bd13f2664a819699a7e27c9e893292968b32a629216d4f4a4a9e21cb195d282b2a6e51c9c93324e126534c193334e664a3865a7a196c5a62126aa8a4aa62a605b4c4659669684eade2e4c515315b2c23153d0659535d432c7927e9b852956136399a20de15517254c1375245f8c2ba9712ca5145148927ea09661123e84e9324cc5a808d535492fa2fc2356d2042cd372ca15e1dc9ea622c616626c7927e23c910a0a924c44c44f456c532cc4dc5124c29e4795eae827c9eab654c4f46928227a9b8af5d44f42cd8132c9c8a482cc8117ead8511961129ba5a6285d46c53b2c616a659394f4d14a42f44a89e85e8cb2aa4ba7e1a2265450656ac2642f4bc96a345990bd19628868a621964fca504b9312f41f4952aa2829e8351321145295e0af292264bd16a2822d4448992543b89d89b27c51d314b428a13625456949286614af50410cb51a25742bd3d2aa369766693504cccd27a2b54d1372563348928a28e25649c8912b4c52d12e0d12561a29e96a204a28b915a2c4a50588a7266529351b62b4bf098a4e51ca185ca566b9a62563142d4c313d2e44e8ad17a4ec11a2d4938629862e53509496a30c48a9a0cb49c698971224c4618b91b43e86295a27427c5c97a9b82f46196a1f44ea8a08103fab613e204b38655dd2911e51c5c94a2561b54d0a525650c9b8a192b09f1969b9450d16654d49c13e2953708f1615345294549c8927e2742d2458468e626a368b914a5e8528938fe27ca393f2ccd70534794c44397724e19c9f93b2c65b4ae9492aa24e4ecbb93109e91e29a2669893f1724d8bb56c56c535372cc4cc4c55d32d29334d9))))
(br 112
(br 96
(k 8 25 0x15f0cd12b14928225c5da665cc6489333c3944e8af4f43955900e25d92b4bc4a8c933c9eaa64d8504cf29219ea6895a7a19a968a509339547049936948b509b3545c82d52b0b5252a48a908516d098b22b486053d1622d623c955241f4524954a4933944ac890c919a2146a99e2ae5c92d2fc2ec679ae03b976a78b33161372ec9b1061464f89ba5651c9c85f24e10a2b64992d15b1c42b6c0b56b5ae64bd2d1a54f4254430811fcb28cf28e68cb18429bb54ca181b96b15b0f4b29472cc6aca39632d4a0a925f816a5f94328a58c9599352425ac285fa9229258d452f24f44b54756c418b94a42ecaf07f25a28cb98430c656ca18b935c7298a1122cc7292d2c24c4bd)
(br 114
(k 7 20 0xfe2ae0765c90a51457c931592bc2e52712f2d426227a5e47915128a5c8975cd4724c24d2b1512e45cd2709b58d493549c9332ca55cbf031a626684bcc34b40c32a69699a6d8152999b614136c3589312e524a29723349e8b30f25e8979761862c650cbc89792e2648109218650c0ec972744b4a196f2a62642752f17c25c6d1512e49c98a12f30d29)
(k 9 24 0x998bf04b89514e5f97a04b52f11256ab6136a4976093196ad8ad9126285f86594917a999524ac314c309b0d5099a564b543292b280774ccac936bd92b176978abaf22561dc8118c36936254498af1614cc55d2b594a0aa607917b0ee9695726c254935bc4bc96ab60b0a66136a49574bc266204a189726d2d51c2823b80f251d5326625c429369784b0da254254af20c14e9784e8af4ac968bb2243562d854ca28534bc16f20ca728696896ab6c9815e25d9313a4d92a4c416c278b2936218b09731aa99a761314d46654105494329c9ba5a25a25a9dab65e40ee20499a5ab780eea0a5aa383d93319226a4b4a1ab20d2324ab262155224a092d0d2418b292d2ed2f2b424c998b0aa62c2ba97e126326a498a6782725152d1524dc9892b13a5954126658c6189885749c92e33d2d14a2624ea7625a5789b84493a58c55c7912e14a0f62949c90a1345253119e2f52d0a325a0ab4cd2f2bc9b15b1454c45154d0a2658c536ccd0a10ea5843896d2aa2145682c4ad4b429a5aa6a12d4bc12e1625985690a15a2cc509492952d4dc6689b89ba7a214669491265e8db15c3344a4a50a12f44a8a91492564d4548da0a92f47b1b617a59854cbd1292b45d92e4782249595a28a214bd1662a412b17a2846b2b4a504dc9317aa68db1765a84499a17a4b49720427a13d4b499a8a25aaa9512b414f2b52f21414529e5556f2664f4ad50411e978cd12e9a86684bd2b1d4a78a2a82b08142958da2761e48111608528a4f48b29ca50ad4a42a4b317e2523254d33c0fa14951c59ae65385549515a588cf14725694829a4a8a529c5aaca32c524bd354d3)))
(br 107
(k 0 0 0x0)
(br 100
(k 0 0 0x0)
(br 155
(k 0 0 0x0)
(br 105
(k 0 0 0x0)
(br 114
(br 97
(k 9 24 0xb314931c378ac8b93149782655b2629a94f0399331a45254317253c5389b1b22bcdb0a70992cc2ceb1859d4353c2f89696729c15d2e641a5e27cb38aca7e106ab8cd2cc53cc14a450c20cb30de5c8c734454ca28b917118aab8912525846697e12226612262899952564aa93517e2d57127452ac23646882b44eac24384a8b98b311625c5294b2749909d0c5144688b09322485c49d0ec13a21c2b4990ad4b4264cd0de20d6117e234628e613129e1cc29e4ea4e2fc2d52f1353356118c10218d610b32645713515d584245551594b4651430b52965cce18acb3e5a52f14349c6d856805c730de969352da5744e857a962fd3313124e2fcd954c60c1224098a18a4c84896611a6c89c94a345450488d10a2a184685147915e4b54313311abc8b510652829ca5096a7e3d8d614552c27eae8a79169982e248a969789f89133426c389b29882a43991a0d65684699a2861d8570ad11a264aa8952745f4668b295a2b29695d29e9784884695236430a468fe1069f8cd0f2329661a22a61b697aaa5e4365311550b54b49f93528a3454314b334974a4cb)
(br 101
(k 9 25 0x50a8a1554ec9b1522442864e44b97a13317a5095529e2344a94aa08a784b88d4eca189989d91a4d89d96a9689992913b1422a459a5a1b2aa8870a509d8a716a4a4a5564912c614aa79492ac4ec5a9491b62b21562945a9292becb88f2929989da861591b69695316a50d4f0999450b554c524679512c2564ad2b69789b052a7660ca9a5a2ce554a4a9e58c2853525250d4b2bc0c22a55d2f223c5394f18a2044c84ecab11629ca594f08b354a9a5a2664b48d04dabe18c498db2864cc12f284a98992c62b54928633c31a96043a965089999e50c4dae6063284a515329624cab2d42945090607b1364a45e8932b2106a496a22c2549688b29e36c6c95229e5244595d2f2204ac85aa520b22d86d28a1a43c829956a5854cb50fa16a23ca92721e4a1052a5a614b99324b84fc558af10628a2f54b2da36ca113f4b40af4eca113653cb99772964b9330a9254598a528653462a8293815299852c93524a113f14aa98b0893a924a8d925a5f811a48853d2d56c25c812761bcdb29629c4a8c5286264cd0cd26625c9311a2b41c52d07520c4b49dae6534a92922cc2a5632724a4348790c9a661521264cd3b0f2968b324e58ca10a956ca99550ad92d5cc5092f2aa0cd20d4115b282b18b314525a9986aaa66d8488a0a665f853827e2796a0e4979332da5046914a63415313c5393324e6a8a531a1cc4909d09a23cbcb322f6308c702ac5917e4b4d5266292a78cd1552d4093654bc895266564b50de5043094f1a4910234b519ad087d09a2745f98d2a44cd390f24a54b12d50c6ca6208312654cb196a2aa5794f29250cd1)
(k 8 24 0x2625f8b10952924ec4ccb2899a7a6092d16a2642fcb115a678679762f4304bc8ab162564c50bb0810e626cb0a5624c478a71664d49382948315221c6a92712a29c59856d412b22cc6a95314e23c8d1434f4264af03f8ab95315756ca199e4fc4a8a74ed2b2924a52d2962765049689114a1843c94915252c2ec4da4e5a8cd3440c117a0c4208811f44d8712fc50418c609aa3ea9217c3983a8b519e498912662cc9a94229c568c51a25545588714a4c4d906c8bc8bc9aa4586f15627a988c119a5f89ca66264629292e426a4a453a5a2625080a13152b2522bc5ea829d89684d52d136a285389a896a82508569569d853aaa2cc4b5312945745749e9060d920c2acd55044ac4ec9790a2bc5e93210a2869d8de4b42826a851a722c44e83e85a56327250c5989d4f55925a5086a896a822cd310509362cd332e42829485e8948fa5c83c92b11a9984bd292b44bd6b29e1bc4ccc5334db)))
(k 0 0 0x0))))))))))))),
(br 118
(br 108
(k 9 22 0x6713907f2841ca609412ac4b96625e1d235456a524f49c88b0f225c55a6e04d99a94826ccd26a4684bab24e44dc9d95626ea2963046956988a12dc938b5026e4b9552ba369470a993e2dcb79472862ba6227e151564709711029ba5210ea093d0caaaa1550f64f92e58cc18988b31124fcc1a8e13ea08ad1229784a8e94ac0438b22b49728e18c3d87527e978b72824ac650e949c06d4fca3a625d4a884fd3152c9e8a2a720ea262528890da9b84dcaf85f28e2dd3f262958b395949c2869893f2cc294aa982558554a28ea4c49e92b27235456835225a561025747515a5596a658559352662524695f12e4bc4ad3109f1592ac2ad472764bd37129284df0ad25206596a3052f5542b49711a16a558a133c10e2dc5acab9434a425d7109354c32c9788732a4f82929f9264c465b0615a654baa7613b26a9895616d32ccf5544c4d116227209d8f22762845d2524fc930862864389f9431121b4b73545686b023a7250c6a94627e3548b1962ae32ca195619698a8216e0712dc9725e0ee2dc25c5b2764ac399426a81e4d50ac2dc5a8960b14bca08a10862dc8b0588b725c50c1f52b3545d08e16c1a9430963287706a92e10d2b116389260d52724b8b9a5e50c9f0df1ac1c41495fca1354aa86b26c354cf1a207533ca79412864accb0b726650c4e8750bb96e0930bebc8df12d3f11626c4f8d528c33c1461e45f282a19530b74acb486f8da394a7843a765585a8168b5332a0824d771442d411d4927a38827d77156408a19414d4688c713644abe5f8e7)
(br 114
(k 6 15 0x2bc648c70ad35c6f86f97e1922fc6f8d72ac304649661262dc892c654c9995b2961265293116631c224ad4bc266568ee12d4c4df0df2f4c3)
(br 111
(k 8 23 0x5e815a4aa7659c9993d2b20ba9223553b13e938958509422cc91306af93328e256b98318962b44fa5e12b2842589596aa684bc0912553129e9596516ac58b324e4ed4b17e6181a45a84897a27cc315e0256a392a4888730ca694928a4d4a112e4b45f95328ca18116508f62442561354ec318f65b89f18613a25d2f01ec9d284668b51625454d26c1ed3f0da224c909d9864e4569432564dc5fa5201ec938554ec949225942f8b530c30cad13e4dca98d52862ccab1d22920ab4b4618974ac9b85fa4e55c508af27613a2d4912662562ca2d45f9864dc6707f13a5e83495a1226a8b195927a4f8c738c09591a968a14ec4ac8714b2565589596a07b49cc3096a562d4518c312c12e2ad2b1862845993e15630cbf098a5651c6193b38ccb)
(br 102
(k 9 25 0x2766a89496e252a085b897014f17cb19025c52d27c3d8b714f2529d84f52930aa08a12cc1662dd2926e4d89ea6a26a739820b74e54909ca52498b0825d4112250c5249a895122b093b4b45344d448ac2948b11aa64825a4d941324b0849a525649c8a34ac28c272519120a318e9c9430da39828c468e74e428c999432dc7b135304d107b03792d5cc9f96129a68cc18e6ad96b2564ec05b1ec53146a9963096aaa1ae4493f2c2235332dc2245f0671b414628446a5a0a1146a293e4ec28caf18a608ae86f24c4b49495305e8de4b5390bd5342dc468b616e3d89d982284b309698226c1814cc7b09c8de534b3133304b7142478509aa6d83d88707b25c4e8770bd83dab6114142309aa3144aa525796b05784a9021aa508914a42bc9f04097e518e612e5b85055b16e5349f93b52c4a45187b1ac56c25cbf1462525b9260d610238294ac249c3889131c0bf56c2a8a30ea2547b09525c9b09c851ae228a4f58114550430843893102234a10a12441d49d4a4b3182748e3)
(k 9 24 0x9c86193f2961d4c9a5e5aca3a560a4a56498959492c45785aaaa958a8a921162bd4b28a65895a522569a93104c94b4ad430934bc2ca4994f2922bca393f57ce92824cc6792d1661962d44b9c624e5f826c99049a725180b24990e658b71862b4489a2384c70ac94b142578584e12761aa2444f9565341e55304396eafa5a1669784b4e11422acc51294d44b4e31d20b35bc9994b01e91a1ec948a28a527c518b314525229498848a764384386a2ee2aa468a52dc4ed650c687312f29e4c4a313e294a11714ec534af0f232a5a0a11fc4dc46a5a13728453c5948d4b56f09f07f234af12d306359566d89798e13e136979391b63a4cf09d8b61a4354af29e6884384386d8d127a27c6507190e3a89ba72a28468469b627c558cf5542aa558aa11e21ca50ab1dc384678e32564b9270e31564b4c518e2d4cb04394311e11e296519272ac1465653927a4f8971592964dc9592f0754f49932c2452d0ab4d4628d539cc1)))))
(br 116
(br 112
(k 2 1 0x5d8c5)
(br 98
(k 8 21 0x32c8d1b69a86d1372f44e8b316e2bc938c14d4a49391d638d5d282554a68c905b9b226a234eb13e16e728cb1b638d250949b24c4658e324e9e89389ea6a4c44f5592be5349488116238cc71aa15e0b9a9a5252518e468750478da3020a7956338af13627c2146f2041e49e8ea126469661262bd3918e9484f53f14f08f13f27caf2342346516a13f2bcab06561c4989d32c4c46393238ccd011452a623053d01b4af21c2346a8790ea5393d0a7294294eb1373053508d31c668e534c334e7)
(br 100
(k 8 18 0x1224c93f27457a4a28e56895ad25b8710af2d252c56a8615a5a450d4f2e6678d702c55118d15a53c545671c60b16152b5a48d2e69798e57c4d81dc5e94d57c988c71762820cf5052518e4c45da8638c2ec67a5224a19e31d290bd4c4b733412a468b724a3345d9d60b31c4959313941160c65ec29aa78aa4e94908b09d53c4caf229e5a8a789d2340af22d4f14f1bc22ca70632d4ad0acae65252531c6a8a68bd13a729410a796631c5d8e3335270578c488d2caa385aa7e4bc54c56c8d24e5e4116c3a5eb4856a9e638bb0fa2f535)
(br 94
(k 7 25 0x4b8b711e23435ca72a209f35c478a74f44d85b9612a29a931364519391b613124a4f4d913e35cab15e38c678cb09f12e28c5789d0e1a6a2665052b32e1655c4a2a7a0d60de11c3195ea789594f14e4cca904cd4128abc845ac60ee388a714a2749b33c559310a7364eb0cf12e32cae8a329a49c9a92528235ca11aa2fc72826c4b96e145504ad99e125274cb1250de558e309d19e7599a19e494e7)
(br 147
(k 8 25 0x5549f8af29a6596a5a4af86587d1431964e83792e25e32ca10b51ec1265a91aa58c795a21c408b7095a6a4bca69a62c44f98e19652838cc73046d89a8d31022c44e8b736434c0eb4952b2a62549d26a15a539290bdaf2142ae83aa562da4d45cca78c4a9611eb584e84ea6242a7a1164a8c48ae95e0fa4f86989f53d2b24c1f49594f14e14e98962638db0c6a5608d27c7589316e25c4795f1669e9430a093a1665053d1d61d6564a087b12e3e8a0a7e929b26b82526c96a151364bb2625349a94b025495a6a998752ba2922bcbb162364d33542ece502945d9266992b13e2cc948e31824f4e704f9960d30ea2dc3695225ca9a660d929a57498a7a514659534a44e84f88d2522522bd4931c24c3a8d31ce4a4bb0c71963ac1966393a4c8699aa38ccd)
(br 91
(k 8 23 0x4ec9d11a20caf89733d25156504718db17e4ac57a660af14f2b445949046a4a5749ba762a62fd5733c6d93128e254d325227a6c86982b52b53c4e9572964fcc71ca24a24c4949f09911a63863aa62749b84b8929ca15932cc74fc0cb2748d2a6564a08812764e4379372cc5045f99e06909b2049b9331414fca9a4a4c4be85d11a1d4aa9b21360a78c2a082b652c810eea4a4a5984953d3645742cc9332c394bf0929b29b8638209664e84d8b324a67a52668e701942cc45a7e0a12947d3645794f28e928eb1a64c4d7)
(br 105
(k 8 22 0x8f334738d54ccae9532a411e2a25249326628aa697931a5457b2824ccaf14d594d51ce29a204cd04d1525f825e499aa459764ac22d3d14d1ae2b412a6b48d27626424ca68c12765a8a6b022b52f31c02faaa4a86d31c5383b95a2fc529371aa588588d7087354739b21572fcdb1ca1412564cc24d2f2344bc3a8ad53417e1574bd2b12525e298aba6e26e6091a04bab64bc4bd331373048d215351572821354dc5395a5348104945d10246892a6e588588a11492564cc4f5574d45754d08559453c958a717314521c53a5e9d8978959164994a334738a0842a661735049ba5655ca994f354cf)
(br 84
(k 7 26 0xc706084eb124d4a08a736c36cc72fc1ec8d0ea2941dc9311627655c45a6e958a70a711e4ac65a6614113714e23d333acac93f25c4fca08a726c408469370a25644d80a675a9a4d52b28221408b3ac8d2b24e8812843052f15a0608de1f4a52fccf15608d32cb50554c724a3052f2824dce31b239414d24cc702f24d8ad166aa9455043a95933c558e30cb364cd1ce35c4acd5)
(k 9 30 0x928993ac5992f16a0a133cc10e7354728e319631c66815e75a562cc9b8931c636c4f8a715a4c4948bb1aa2d49784fc499ae6c8e509d8932d4a38d91b62c4678e531c256758e51b231c33ccb15618e13d33d4119617655865a9a38c6a99a09d364759ae388668c72fc2ece750c132678a104b9d62a69994a504568638cb2d4266528e3282388ab12b0294cf4aceb05299e60814a2aa7a6c82e89e8a5364b50959d6a68214c112b2d46c8e31c43ac7d0c72b4d70c72fc738d54d429e1d65049a8973acc0875a9e215514acbd85049f9334acaf33c7184aceb36c978b52624a42844ed352662d44b8ab1664c4948e31b6608cb0989ae0a79264c44c86b9d633d350b54bc9fa56554c714f18e6c86097e354738cd0a086b89708b2bc599d62b52b2622fc25eae93f02743392f1bc52c4e95e6ba9e2c45742c24988f53c7d2662fc4c98e2d435ce312b36c658d91aa39c31c7199a0af35ca70c74955f14918e50431d3d2624a429e6387d1325e4558e70c71b65e4538992fca0a5e2824e86ba6e182a8860a720bf3046b85f9b6998b524a12607532c32c93166638e333414f494b999e19e6396115a4f4988db196334eb0b519a354739b2b684e8c707198e999372a229c9a9290cd2d42552b27219631cd904999a4ac9d937266928678a393526636c65a564bc638d919a75a8646829e0834ac9989f8b63b95f08e29ceb12e4a45d8bf33c9794715a1454fc2445da4a1d402ba524cab62cc2654333c3045345d96626451d3f13d14708121c4bab611451cc297b5e45b5291472cc58c7517e67a8215d2de92a9e2864ec5fa6612a4e99a17e728508bb12e4cc6596a38c3acdb027d253345688d162294a293512e29cd9072abe364d502652f13e668e314e4d4659252522fc6a92b39c9b)))))))))
(br 114
(br 98
(k 7 16 0x1cea18892ca618a31763049929a0214c12ad411d61066196e2c427ea08334811b42c5311826d8408d91361ce6d8eb2f450c29a9c9be52c5592d0df30c738eb3241dd3124a534ab8a0a7657cb527c4c8b128c389650ab256554b710a2f4608c938c176979252722722b2978428974945e9860da50cdb0b98a630cb71d6304e1)
(br 100
(k 7 21 0x27e186be86332a624a389d0ea5c4ac9532764c4a68579371861cc9e94d16657c4b89f13b39c5da522f418e5444f88b4a45949fa5a5f4d127a5344a4e728e4c4a324e3ac344bb0e72fc55839d4730d3904ca7228e7391e27a50cd509d8bf4e4e1036a7e27c4584e49594656c6a86f27a2ec891c225c5294d10e30cdf)
(br 106
(k 9 24 0x3490651ce107927d3b2be544a694724cb48734945049b1424dc5a8929564f45792d1760b703e8a09429d88f17a92860826d4124cb595d0feaf84987d18c1f47307d20c27c1643e88f2dc8b09f09b11e5ad412d4d92621bca380914ac9288b2dcc18af14726d310fe49cab17715651c2d6175491cc4eca496113b0a2916398b515125c42ae613b54c47a6234a9392603f8e24986f9564c59313626226c12e4987f10a9d892abe2ac37b0658ce112713e5d97e2561b252c4f8a72622d49b8509c22bc2dcab4952f0b18a1a5649cbb0fe504a595313e4ec6083e89397e7084f9534c449c5d9566b89b92d13b15e5a8318b54bca98b713b2d6262af92f0b71f46b9672a6558a109889b24c54c2929885a92662c9d898a4aa595605aa765595b1be1bc4388b14e50c97a5a2766341f496a965844b44b53b2969e94224a54c296968a757c970928a98565531bc529514c4ab4dd2738c2829292b2964dc5d8ab2a209ea4aa096e26cdb)
(br 109
(k 8 23 0x5e84785d9622f423c5e95f1ce94a4a04797a3ac558c32769295210a504979c224a17a7389ca765342f492a66096986418b317a1bc2eca10c339c55a5e286286738ab18e9585049d9062ac50aa2384990a88c31fc39c538a15049988b29e4b4bd1864d9290790fe17a73a5e55c26d4d0a12a21ae9d8a08c339c30c9b0bb4a4630e725e2844194d2a4558508a19ce13f2f46c8554ec39d511061fc54929156928e128c1529784f8c32562ed291ce09139cbd09b24a9d8a69560ca30c529c25682cce70f220c384739862ac2cc9694f15e2f4cd0738a52f53b1b25b8ab8594932ae948b71421521fc61a5e0d72a45d8770fe2ac5ba76364c1)
(br 107
(k 7 18 0x49c4ace12b4384a313730c4ac49cc32622ec3787f11664c2f9772d26185da761c2958e31d65686193b28d4316a294991764ec2852b1432c45e8ab2724c4718eb0c314a15323caea56708988c349c16130c98a964ec9593915638430cbb1d638cad0c325a27c499632a638c7593b2520932ecae94525aa19469784f8a509f27aa1820c9f17b2a6a78ad2da2ae4c8ababa4bcc3256334c1)
(k 9 27 0x1594f4992aa418810f231c34453cb326e54c305431255cc999814a413d2ce528b320c5685996e1e463aca04dcb30f297939344929434b4c31564ec9892b16237c4c413352499ab225c850abab296899a8e6f8564df1dc292949321be4b44289750c51c49ca3a922b2ab9292829281be9f906494a18bf1d6106ab96e0812153714324cc303e81755f1be2be42aba618bf142608bb15931c31d3b0b72924dd2b09d2c23ac4f94b50c50ca78834dcc72a25342852d28a0e25d94916a4ac9892924e49455a5e7185b99a1422dc378bf2f410a2f42964e44592e5b931256304bf1062c49b8a116a2ac5995914a51c9d92f36427e1625997129a29a4b42654310213629a50d3f08f14d53c4f53f2ccb70ac8934e4409129489493949c12b2dc3fa9a2d2282282ad8650a65992d05792d5a4288652249905a96634821c8516e29c2cca30fe2bc669622052504ca56529a23ac618c11be2f45d8bf39c10a948564a39460be3ac59b7e05f28d9303fab628c4b5692623acb716505f4b45848912d2cc568eb2652f026c45a9a1365b9be28c4f8a49312ae534578b110227c891264e4ad8972fc26c534ab4cc05390a979124a4a082252f25c988b31d65349593349413f215490854b42b55928654ca089315e39ca69292565d9370b70ab2fc28c9485a93e0fa16e429255044ca922826182dd6501fcc3504479255744f94d0a595731eaf8b726616c156a795712a27c5a99f54c4a4c1a8e10a1463e8e25f8ad24c10a5d8ae986978ac94d1472d29c92f39cc101bea4ae62b45349795e5d8930b35040811b54d1269c82cca68b9a5e5d9274b4ad82b4bb1469f82f986146738a534406d4e4d12522949888314e24c558eb16e49473a762845e827cc1364e1))))))
(br 112
(br 117
(k 6 12 0x12f2f46c8c319218649430a58846a4a578a389295d25e36851962564a792f22d2d13a324b70b7304c50bd37c136b389a9124c425a9d827d594d4998892623c89b82252526e27496a76ba85c5674ac504bb1472c4cf)
(br 100
(k 5 15 0x2dcafa6a4ec5b95b4cc4d88b2742f44493f29c5d8429a2196679be2cc053a762147b37cb5)
(br 108
(k 8 29 0x1829b93e4d427c6b99626c5987f26611a9789311e5549593125221c558469761825a860a4e12e27cc302098a35ca715a15653cb395f0ab51cdf0439be1351622b42b52f37c4bcb3282558c513e5e812915d4bc9bada658b31062f44bcad13624c9d927282a28b39864acd51b639c4c450d352561aa9d8e70a384396356499849ace1425882b23c9492766356d2564f9aa1632561c4439aa5954313a55451ca19964d41aa4d44e9552c6a38a72b421cdf1ce0f612a4d4ad2b24ad3f4a428e2ba59458a6612a9f8a74a42b48529e1d4b88595311aa958bb86a93e1d4b4971524525550ac90aa28429762b29aa5e36ccf)
(k 9 24 0x5591227c4382c69ba522549d1470ce9d939051c2dc9892f54cbd12a574891464d4a197e026a4fa9628c9d03c93a5989517a65a6617a0672248b12a4cd2b0bd49c1534c4bd49449c5f9aa00964d52b2ac5b9165f85f9432a44ac549291369984c9460a92fc948b4a8e2b52710617a9288113e2cc9f94e17e051c5e90a1e93316e5f8af1164c43d51cbf26a1ec4d8b727249c9514a9584b1352565682f5314949f8b312927cb101bc8b26a49c9997e2cc7397613151ca497110628e9c8ad2ae2ec4f8a3a5628e2560bea392a0831948912f2563d84a87b55c2553f0bb2146a83d96a4384c4aa90e2b4a393f5dc2ca0da9690e56c9f93b2664bc5dace147534ad85da920da9c8c99614c4ac8d516509f17e28d4713a2ec418328810a24b4391390af4c496855ae62ec224831bd9949cd106aa521069a92506a85393e21c9fa525c4aa827d3710a51d2d24a19d591371ac2664195a08d0d25c547027d7751cb795b35a0b9acaa3ab20e7274524a511a595714b49884589994a49529027a5a28e9495a97854d3726225a55c2bc52a6e97815e40a5e4dd332ec26a25e57a4a4a99e6f837c4fcb992f15e95a5217e37c6b9522cc35c6f93a13e2bc658971aa494a49512525147398a1ae1262ee13e4b54f2c626c971ae1164b4368652bcc517e2a2314e70499494b4b694d27e2fd291412ae1943196637cbb08b24a1e4c193129213e63c5788b38a24d4112a2dc0c64b8ad26e2dc6b8c34bc22c6b8b751c13424c8928e4bc51d332fc50453cbf141266a3aa26784946a96e2fc2fc564358c697e4bc3192b4b4b48bb39c49cc338cc1))))
(br 117
(br 100
(k 7 23 0x2dc1a64b98a18e5e89925a23c2dc4b9962bc495492b24e4c529a5bc588632ca02b88f2bc5c4b72ae62aa24cc9e87b0ee31c4f8bb37c306978af1432f44cc59c9eaca4e44f8bb2ea31c5a9be6884e84a98a13a34c629c616e11e6292618a2b4b12866b8cd0bd04597a638cd1ae6d84e497a5a25a5885049e95e6d92517a314e7)
(br 94
(k 9 29 0x6526a5784885c5371669a9392b252ca8a866d8d32764c4a289b98a4f4718d919a5180f221450d552622ca329a234c6c9452765795a0598ab27a519351b23353915a4b8b589b24e4f8c70db26a678568d114e314272a08ad09c92234cac89d1434ec9928e4d4558a736c679ce059a72214cb93f26e578518ad1260689372bd350af4e4db1569694527a4c44b4d31b23342649f1c625c14a6998a33c63aae09b95e1ce296a195703454750d2d26268c419464ccdb0254b8875344aa8832bc999452b42bcab16715e1bc3389925a6982b49baf64d49593308e6382bc0d4d11a69694527a2ac851392624b46392b1064b82e2969352bc9f0a315e52c639c636426e698e326a62a5e27a11a04e88e518b357c554a792b01f56b52d3d14b2a2a293f1352a24fc5054b19d470930650a9166aa8aea8a2553d13a4b84bc972640f29e93f1366684cc59a6a9393e13525c95820ace49c25c9b33c12e4583893227cc732c564958629594e43149ca8e1a297857a6a122988519c629c638cb0d133c4d4ab13939cdf)
(br 109
(k 7 21 0x14d26e4b4a39592342ed2b1360b74dca39411365299e4fc978af13a2c42dcad14e16224aa08cf12f2dccd023452a5692a6a0b73049c89fa8626429e9d94b2863787d14e50451c11a9f92d5b42dd972965040cd3b31230ea1a4a2ca234598992861f45382ccb7494a99414dc2dd3126a57cd712539c2b4c7)
(br 115
(k 7 13 0x26a538a7304a19a24b45d8c5095294334cf16230c31449ccf37c4bcd32652b1d49394d25e13a9e84193e18d2b27a4bcb11331b42644e8ee2bea89624d44893924a51c2564986b09d2c5332cc12a2753314649ca909516267850cba96326633d472eccb)
(br 104
(k 4 8 0x6f8cd2ac11a9a86fa5a46ab2264cf26e29433cc3)
(k 9 25 0x32c6985c55b10a26ca79410ea05988f2865b9532743a8af2763649999631c31c9915634c6fa4a4ac494a502753d28e4ec348851744f46b0f224e1a42ce348a886951c2ba562dc1474ad2b13624a3d93349c37996196b28b71d426a928958fa4f80ee4d44513624e25c5312b1bc6f99653c9b8ba54c9514a05a92a658790ee1be4d93514e4dca793d0ae9964e4a18c32a64d52b5644d4ac91a2b24f46284f0d62d45dca553427232d5927aa080bd2716e25c4e932334cf0999734e42ba2664d47f4ac4ad271360ea6389396e234cb14a30c4acad1a616706351ccb0c323c32cb309f4f46389b14e50c9b9be334b1031c9ea4a3645d8af16a4accb1be02d98e4b4cb1be26c9b9629780c156ca49161a3524535350ad9262e6b2a6e1422785912d14a2842e89318c28c9792a5b893851a724d42352f2ac1831dd4b1464dc3192d1632b622c4bca30a325431b2e146a78508cd14f23c4d4458952f25bc5794708b53ca32ac3041dca327e24c25e5184112a4dd5b13b5bca54942bcb13144949f0595274949a9492764dcb313508d2760b2ad64b4a73364bc5949cb0613a9aa4e928b12a652498a7a0a52ca2b44ca4a2c4a19312ec0c553d2524e55ca189e824a22ac2564a48c2a822249e94324e4e84d07b334b711a2c4d918e0cb31c14157c7f2ec24a499b20a32c46c92527c2c45d9321391825287718e62a560628e612e2ac6310624c60ca997349c49c8922c1711ed4f02dd6553d5709a9822dc3ea7a4a86c8c11964f856d3528e1394d47b15314e23d2716330424ccb0a3996af86098a95825c528ab2e62dc5349c8cb24c2ac730cb20c4ac60aa6458a624a24c4192b2c62562563652530e28e4ad7312b53d350c131451c60aa63b99e6b85f42d4928bea5625d2714a29cc328e27c5d8ad15e4dc9782e257cdf27c5b99634c6284ec14a3152b24c4fa4a13e978b11562be5b9ae16e2645d89f31ce3))))))
(br 107
(k 6 31 0x5354b4f49892914f2343e8b4a8e5b9a631c9d93725e50cae89928a7189727e2742bcc91461a6628719763546693924e2d4608d9)
(br 115
(br 102
(k 8 21 0x58826427c56a824d99e2545e8a093517a5586790628299961058a562824f4a1893a8e274588a918a4d8832764cd4909528cac8a397609f4e46a98213629c224b71590a7139089494b3936a0ad21469a84b5394fc28cab1826893b534b892525a59c97867aa619e9e89529251c498bb14f4d4305330932a4538d134c0f62745584e92711c2863aa5e53c4e92649c958ab3161644795299827459d3325c3396f25653c4cc49ab61b45dcc13140751ec4c81e47b534932544d44e94951c4d44f4c134428631495a7e304bb04993e20468962658e3)
(br 111
(k 7 21 0x65494827d4751c4c88759c51c5912d4a5332ec5989b11208112b2c44ad452ccb595914a4f49698a4ec939251464e4678bf0ab04098a17a58a5617a4bca3a664ec678bb30c16658c9127251c5d8a48c527e2ed332a62aa53c9b8a3266c98a5ace176a883f89f93a4f45da56658a18cf27651c94897aa6106518870892542969c967146254b892525a554b327a5245d8a3a6a29cd3)
(k 9 26 0x14b14b06d4d4ae9572e29294917614f2be192b389c93556cd113d36d290e35042cd5306a94b5342546891a5254d1c62ec9c9294942a6948af12a11aa5ada50426a6aaba2ae1a2a6a7a1b696a8e1664e4534234b32ce574968a38da1a2af8598b25e450a4a9d89a95d026a9a1845da526a8a316e234db2721b52ba5da5a4949e8e3276a182bcbb2b64f471852c96a8e4e4aa9a29b86d95308d2da1766a8948db1bd4f1390de50d3d09a94935492a5a2a629a4b4d129247832cd11fc23c9c83454d214b692d2861a2518cb57c2545d9632aa2f8928c913250c51c59863cbb254408c9354af4cc2a494a5e1525681d850a764dca895b27a27627210211e9da5e4f45d8761aa27827a6eb398f1411aa3b8ad8c61aa599572a6678244b0a4a3245b8a494727a5484795527a9a832c9ca6a1c64a92f4a451c25a534a595554c2248d27a11a9aa52574b308f16626e14659a7a24451d4b192296325713442bcbb056aa6678db49c28e5a4a2a864bcbd8630d5169224a293d52c5a4bda7612259819c9b2762ac2ad4b07915229626c612b41364492f0952ac3592206b2dc4bcd51412b47527a1aa51aa61222deae84b93612952c9c892a76448a30f6b3851c64a4a4e4d114d0ad8a34ec39a4a166b78a913b28624a398a92de949330aeab64cc5dd7b03d06156c244ab0a128cb34e4db14533cbd34c9580a91fc6449f0534d4cb15e2ad3309530c0a52547f19624a388a90de30cbb0bb25e698699472a24f49f8ab2562eca705fb162b652d4908e4dc62ccb0ab14e32c2a24e53712d5c46589e1961d8968c654c8f12d1394d44b49c97e14665a8611e29a4f4518c093e538274a898b276278a92fc2545f87f15128d591a630265ace6889e8408bb25e23ccb25a6281bc3f857cb2aaa2e9a630c4e8284a698657451a7e2be9692f18a2bc5f8ad38cc1)))
(br 111
(br 98
(k 9 19 0x1b24b85e99649425c5e883252958658bd2844a44b83581dcb32c44c8cb19e2f4911451634acc093b2ee49ca1047065a8e50ca11431aa9c850a5610e2c43313d0f23544ac599624b8ce0bd162488948d51964ac588b319c6787a07725c5989e9aa4f8a2894a66051d4b564cb56c2454d15b24e4c8565292ca252a6859a4ea1856c990952cd6312f12e07958d294ac4ac59c60d6352c5452f2f48330c17c4d93717a26e57895b5e145355a10af64c4ac5296b2cc2725eaee32c6189e99e6985341664092d1429486909510e4f4cb2560a919c4fa760ac932c58ba618a326e494b517613915e32c5294d32e458610fa1ac9686930c518a556c30c1965291653463176186b784b8834cc30c5109b8244a318732d490692048b17644834cad82b86b32c8b1765bc998c31b42722e21c458a7a578968af0a2851883116528d25dd490a55344baa22a2268a118633253428aa68da11e21c4594a2665444ba7e65822c4492565c2294926e294bb27c204cf0892f4c9)
(br 106
(k 8 25 0xc8a86214b29321165793315229d2d0e610e2a4b5192688459a62664d8b3135058a6252c9a93d50c549830af0349064d52d0e61734b448ab249cd10a3859d2d564b6935344938a5ad64fc9b8bd4cc57cb31a65582c4999562e22fc579a2a9868a7630c30c438618ce25c2c8b51a64dca58619762d65589124e7189689b2ba5245593f16654c9b94b1924ac9387f0a39c649c9593719230cbb0b32c44493e1a2678d905593e2bc0793352b26649cb319e19e4382765999a5a88b1362669689992d2ec2ece30af0b32ac3b8bd0bd334679a61762acbf0d930d29)
(br 104
(k 9 18 0x5649a88916a0b72664d88313232c5aa620ee718cf05393b52c468ad898a864fcb11314acb28a3996534146349c62aa234719250a72621a4a586791a38d352d4ab098898a4a4d4ab0cd50cbd05ba564d451d4d24e27c32c4e885116718538cb5642b6ac95133c554679432924f49595b112534b509293e988bd0f620cb29354ac49ccb24a50c95a4e2d41795527624e9294338c264718658b51322548324a12a588a74c451c1322b92a2dc9892a38c2a85d49c3686c89523453844a4a1e8bd13117124eaa8b52ca5f438d352b203696227cb288d1fd2519e5689a858a565d956968aa83789896e3e94f12b50c22421c5b8794c41a5431222ec9519a27402a0a415e988b70f44e92a1e40f48d2965889594b4d45a85b8ab49418c0f6aa825a622dcd28ca59451d2526a5e97e08116e9881251b4a7112255311962fcb10f62342544b4b70b220ce30cb1621dd5b29a2ea17d11298a4a5a42454d2ca5e9a609a8fa59c6984089d96a2649aa5a2b53f0519122644e89f8f667429cb50890894ec5253f59c3ead20fa57c5382146988b1dc4d84d94e2dc7b56c09b14e9d89916e3d8630a22c8ab82055714e2a6cf8c72254317312552cbb97a042a76264af99517a2c4a31762444e8a70aa27a2d23292d1762564bc968978ca35aca5d46d0cb33cc9)
(k 9 29 0x2ee2e260cbb9474fc10a5f8954ac348812be2c451d2930ca99352762949b89589f8b10890ce25c3f8a52ad4b14b28451d3714d4b4a494327e4cca593728e4e4bb85553154cab051d4b21c519960970794c4952ca214c32fc4ac564c32cc12a514910ce224a792b4ec54c559a612b2ac1229b9969a97a12e4f818e59d2b28a51cb117e6682f4ab4945446c9772be2744c49f86ca56488410d94a45394706c956998d326e3345896e1a612a234d933c135055aaa53d2b4c49c8d319e284bd26626233cc313628627cb31551a62946789b25630d252761a6668bb4bc4ac0f61554ac5f956266554959865e8a509117e4489f32c928b719e2ec97a4e0874cc1541dc7d16a2949399e2244ccb113d2665552b09f54c6188b16e2662c53b00fa3d8ee19e16713b5dc9d4cc9f2a66592b116052aa24ec9f26625cb12b62dd3513b2f4408a700c24d8395c49699e4fc4e89127a22ca88bd1424ac58a5e31c5d9921220ab5554b1554b45192f12d25430d95087234ba8a524a4dc63852c5544aa8e4387b14a05890e4a93f24e4b4b28438ca958cb08712d15ea99561969b852aee06f2545589794ab58928a512a5b8c32fce3))))
(k 9 27 0x5049d8992849b89ba8a53c51afe05097ac385eb320a32853f13b29eba8ba94a54555083065a764cc9f2b252c9724e2ec5a8ad0b70a12f25545aa6e55c9382b53f4942143a94d0ad28c2b423a4e4d4508b74bc4bc184b72f4c931c2d42aa5b8cb10a22c4a89d26a5086592e2345392b176354a904e98e19611a5693f0ca4944a92225ca28b714649c958b52fc2f4af0a194f0a88b72f4ad26e30c53d252da4ec9398e36c658d52562ed2d092a6e12918a418911425b89d26a4bc568b514e2bc2cc538438439424a4910950bca5a5043e935284a58b68c359c8317636c5a9aa15a26e1372b4871224b8529422d46d98e04694a9b8cb0e2494554529b62dcbf30455865a5624499abe4ac5f2ae27a3f94729e5749b92e12616f29e57c6492e17cc50469aa4f49506a92b1924b94a0a51924b92b27651d375144a54d087126524a9a6a1491266aa4e15628e49a4a0b3a9ea396b0fe2ed2d08309509159c649aa5b813d24c3ba4a4b5270d52dca706a9565a86498e18e09a9b97e25a514929372764d40bb59c2ecb31361f4d513311a4a458a624ec9b8b751caa93d17e31c9595e699c6364668cf))))))))),
(br 117
(br 109
(k 8 23 0x4f8a7234b909184d53733c50cd72e44e848c9195e468a514e39c9992f2e5391524c8c90e21622fcdf1462dc2fc9193f2b44d49b8b72462a2638cf3a4246568e73641726786f95a68825a25432946594ac8a529c3444d438a66124b38fe1bcbb933504a58832640ca9a8d148c948a095a538968ee2529ba720ee6781dd3519e7489c828d2d12905f4d5390925393b19e4389d89c8a195aa093115227e9493539c1d24a8d14bc4bcc72f47683b49791a254ba8b12be274518b70b12b4cd)
(br 97
(k 7 24 0xb73849f93d26a50c4192b1722a4638d11da2466f8bd8e113e48c9b8a727a31c768568c53543b4b91b239c678918c518e718d611e628af2b26a8a9246284958b713e29c4b4e117238c768c71b239c7904c95a26e6284084193a1352665494e1a24793d16a2245689f25e14e629aa18a9582045b98a708e321c077384548a53146f8cf1da39c6a9461c238c568ed1ce588688ed1c66685284796a4bc508ad1a233ce9)
(br 150
(k 9 30 0x48c1aea385ca6a4fc9993b142678a71660872c4678992824fc538df16619e4fa56a385ca9e494cb16e4a40951726f8a713a4949fa5671892a6e39c12a39d2b1665686f97e06588d2464d4b14ac678b724a38c6b98e1ae978658528b133ce106592a2b4599d207d48c9c9350de1c4518992524bc538b315a3846f97a1d213e32cdf3246c89e9310992b44a84c89f1665444d4c73a4a486394912a94851c97899262468598e728e0be30a8625e4d95116e9985e874a6a4a427cb30e931ca70bf91a4fc978b693609532c5696e31d250bd37cd504d8650772544c49f26a3165184a86937c654264a5a7250ca72f4648c70870472625788113a2865e8579321562748f099192274b312929c21cad129192554ac96704323c408ad2624a9aa2ce4dc9f97e17a679a2087159204a589c84090e5689c9660fe519c22542b42a256c772d608c1984330607760c632dcb19331262ad2f1254ac3d85697a31c4793129a2f24cc58c1a22248d2cc34a960ee4a92915503b94b2beb1af2979aa1290815c4989aa6485184fc774940f23b8591125b83ba5e25e23d3718e4ac6a9ae36435c639ce15e15a5e89b12a2723b88f0bd4dc928449252ca564a68a52dc5983b9ae0c91a4a687b4ac324d50bd25e2dd2917210e739be628ed)
(br 87
(br 162
(k 7 18 0x4acd72622945689f1c6495230df324748e117a36437c928b112532c958d91d22f4cf129094a56a394f0b34fca19371414bc4a4bd1d225e98859a6a6a8ed0599aa3242352915610624c649312f4768949c21aa739351b2628d1)
(br 156
(k 7 26 0x628b70b737c749291664ac738e3162256658e10cb324324598e30c55549a97a12a5f8d914328e4fc9d93717a678a38bd19233cd102dc9b98a256528a71322c4599ae384738e319232c6caea9ba4a5b93525229c5994f2562f45c93d0992c4988e91ce384718709962fc2acd1065a564dc9299e3246caba2560b924a2052335c4c4d11d23846c8929921be3646497a26e2dc988a729e4a49584197a2cc648e11b2344c51546a8ed)
(br 168
(br 118
(k 0 0 0x0)
(br 174
(k 7 22 0xcb254749aa1966f89596639c718e11ae252504738569c212a6a9313145f84accb24a294748e133c4c46a9a22624f4bd19236432c568659623445f8e71ae166628e917a38c33ce11924e877314494b30b3344494ad2862e4958cb24612a678b71623a433ce117e2f4738e31ae324a90cb1d21326a8d117a3145f86a9ae32461)
(k 9 28 0x19612b2c4df1924bc528e70cb2fc748679c21925e8d91ae0df2f4678c911e688658d72b41920f45e9be4d46c8e701ea4a4d4989ae62813d15a92b7a29a4c8d92b21e8e91254c4949491a26a9a502c4cb13e958e724a3a437cc912312a1d4658a533c708d9064a4a5b45587d29a4c46c8e73143246297a37a364d709e97a33c649a22824949e8628cb4ac152929d54fc4954926a13552c7493d2cc2cc9f1a26a87086b98a2c45f8bd1d239c718d91923444bc959292ca6749a97d29a344d5694550679be192658a395532c9f89929a4d49ea565049b92925e5885897e3a433ce114a2b45e8d90df1924a4d11ce35c254689aa26a08135cb71293545e8c91b239c7098aba84c49294927a4a4958bf17a3a4738e30bd33c6f8c9196354354548cf345751b21840fa2a4228ad1326a8cf14e344708c909517e35c4acd51a233c354e713c2924dc958ee2cc4a8d51254d4988a93140a90714d4a4a4a0e4ac9291d26a8d71c648c708bf0c5324354d107d33c5b06f9a2314a196125e2a44c8e915a5e8658a4935354688bf0d71aa628e717a33c7f0918bf1ae3a46c86f99618a6484c8d92523a4a48b13542b46a9a2ea86b894935354918cb1923445f8e719e188748cf2f43546c8cb19e324254c51a22f424a6a8b71ce4bc6b8cf192314344bd67c3a4918629ae354718d117e18a648cb58c39c6a8c91a22fc6b8e3196ab84acd519232c688cf17aa589e3383c8991962c4748b31024c4918d71c63845f8d119e324344bd1843d63412f4a4a694927a4c453824ca91062cc2a4791b952494a4a264d515618a6f841895166264949ae1ae9186a9622fc5c8e90cb152648bd0df12f354648ad344718e10951c221c282659623445e8e933c9d)))
(br 159
(br 186
(k 6 18 0x26e6b8b91c62c4a193d1ce4ac5e8cf1d22fc648d912325e19e929963441f49a8a7a7a1d29484ecc55042f85994e2526896716e6a8ed)
(br 174
(k 6 15 0x12b2c4cb1ce38c25e589ae384628e917a364648d109926a2da658b325254852d476243089493225268d3549424a9a8e725e32c7d0b2a8e53864929314a18aa9a26a8ed)
(br 78
(k 9 27 0x12f0cf32c648bf0d53446286a9ce2189a84c99e3245f86a9a2314538e71e42e46289935c27c628d11921666586899e2f45b0cb13533c5f8c91ae17a628738c52cc354d118432c9784c99e2f45f8c918a1aa2ccd70d53442b1c624a314688bf1ce2e4748c91961963a45e8d133c718ce3842766a92314e39c6b8e317e384628c91a232d571da15a35c6a8c9129314708bd1c61963a46b8c917a0fa6a8a71c22624a4c51e4354d10b31a233c33d2b1d2314314c91c22f45b0cb17a162678bf1ae38c6486a9a2384494c518432c6a8d117e1966487497a3846286a9ce38c4ac6a9ae158748d518a2fc648d1196ab89a8d717e4f45c92315a4ac4f8a51622dc748e71961ae1325c99e3843a4bd1c6338ed69417e35c688e91923145e82a52517a314689aa1e83552517e35c628e70e933c708e317a1aa68886228c50de29c4c8ad2622fc588e925648c648cb19e3845e8e30d53447904f9aa33c688c90d5314708bd16c32c6292f2462fc648d11c22f4718658b733c2c46a9ae1584d4d51ae4ac918cf1d22f45f8c9196345570b12522fc748e71a2324958cb0d133c708e317a338ed60432c20c499431322a4598a728e6a8e91a22f4294c90e91aa324688cb55c708ed18ab489a8a11622dc5c8cb15a4dc5f8d124626a5e86a8c9314708494cb1d26786a8b339c7186a8b9162264599ae3b5b1)
(k 8 23 0x1b232c4f43e9592523a49889295a264d50d91963121f4a08992624a4d50a51bdb10d929c7089e99215a688748d914727a4a45394311a6a8e113d32468ad2362354c50d52f415a6b8e90a7135264d518a3845f8c90cf32c15a658c51ce35c718cf244354d10b91c21963a4cf1ce2fc628c91c635c354d12a424a6a8d717e1c2628629922525e8e30d5344796946c8c91ae355250d94d45e86aa8257c494648ad2dc33c568e717a4c8718d919232c494d519c33c6a8c9196ab8678d91963785e92329c2f4e10d534433c6b8d10b31a25cc5b9aa1aa648e16c435c6c8569aa2f46486a9a2385690d70cb33c6c8e91252824c4948a71326a86c97a17a708588e91b20a72a4568993545e8e15a42f4c90d5345bd0cc8c9494a08bd31411a6a8ad27a2fc5c8d11923a4738e31c215a658bd0cb1d267b4a2a8ed))))
(br 165
(k 6 25 0xaa9492cd350a0ac66293725650c979aa09f494b70774c494862a46344588bf1923a44d4978b725248c5f9960599aa9294317e4c49492339c5e8ed1c61da708cf)
(br 174
(k 6 12 0x49498ab239c6793721c48c5e86ca6a4947692a1aa948678d51da344648bd4f418a6f8c91ae32c6aa5e0959966f9621da3247093b1ce5f8e9)
(br 171
(br 204
(k 7 15 0x12a2f45f92919635c6a8b398a344648d51a23145d09f16e33c6b1231a24a8688c918a4385e8d51a2324628ed13c5887697e3a4a91251253246292f1ae32c6885897e3a49d0ac98a33c4a92f1ae32c688bf1d22a8494c51ae32c678d117e3a491)
(br 186
(k 8 21 0xad192354628bd1353445f8e91621da3246a8d117a314748b10c451d3d0d724c5d10e2549886b18320c4ac630e71a2a186492f48c494b30ed2fc718e9162548628d11ae246648b11962fc748918e117a354648d118a3b4311231aa324658d71a231476952278648cb1ae2f46a82dd253144d4d11d21923546b8cb18a3447495227a3546b8cb1a224a648b10b12fc748624e8928d11ae32c628bf09f1a2648e91544946492319e32c24a9198a12f4f43446292a24a4bd792b225e4946290e18a918959921aa98862a522a86b8cb19e34497848d253245b12519248c658cf18a278b117e3a491)
(br 177
(k 9 24 0xcb1ae354688c918a3a45f8ed12928e2cca98c519e2f4768d10bd1624c49593d24a4a476a6a38c2524bcada562cc678bd1da3443445fa6a38d9f0c51a235c648cb0c919635c6a9291da314491623a44acbf69427c678d528e344628e317a3b4252958c519e38c688bd1da188918cb1ae354648d118a3b4a96043446b92b25e314648cb1622fc7489192f1923545e8c51a238c76952c689e252494958c52462c46486292925eac84f4648d625e4f4948bd1663b45d0e31da4f5670ed1c23146a82e12b4f42f4c91044bc9eab22624f49a8ed25432c568e321c32cb16947485589b0cb14c2f4708d51a233c7390650c2b45c8c51a2318b14f4979352764c4959290d754c565231962c4a18658d518a3446363432c678d518a2f44f4d108350c33c6a8d719631b021a22b4931c62cc7489e2fc4ac67858a524d4768bd13d3442fcb31c63a43d24419232c6b8d517a3144d4d113d1a23546b92b16232c6489597ec08e90c91a22f46b8c512333c65a624943194726e2546594d2464ac948b10d14f43146ba5e2565fb563a4494919312564a43446ba5e2c44ac989294f44acbf1d2d284a92f29a25e9a94913521c948b10ad36a51d3d2622fc74b1a1352549e9291232c42b4688c521c31468a5e18a9289597e3a5812a44336e4e855)
(br 195
(k 8 21 0x9192a2c49e9310c94ac2624a53d0c51a2354950952c5a50951624f498862923495690d14bc3448717e3a4448b92543589e96638c9189e9922524c49292b0cf13e23c41ace48c2dc648d51aca92569e94d12a66c6589e8c6192255670b7192354738d6098648c521c4f4d51da4a86b16638c9189e9921294f44a92b2465484a53d12a4ac91826192314876344a4b10d14bc7489a97e0c44c4949252462c432d2b0c918a43864a5e25e5f8e31d2c089494927a27c628cf135594768bd13d344354b31c6b493a062a4a4a49e9312461623252b0ad18a4a498ab218a978bf1d22483253d18a33c2c5291da2f44f4d116638c74b1a48855)
(br 42
(k 0 0 0x0)
(br 228
(k 8 19 0x35c438d51923b462868a7a2c45f8e9123192354958c51a21923448717a2cc4f4b392a2c45f8e91245b48c9d9372924a49893525659c0483453d1744f491897992358568d118a38c8713124a48c9517e26a504949623a5a5041095a7a2e9670c50fa4c45c8d61a23147190e18a3549592a1a23245e9291aa3147686a8c51da4a8688c921c490a3a4a4c49d96518a3b44f52912b48c3452f16c51cbf1623a4344628d719e32c324658d51a2314490d119e314648cb27451cbf1623a5692a44d4419372524ec9894325618c51c978d726ea98648b148c718b3041092a7a2e86a8b91da2f4678d625ebb864ac21c63448713527a5649192a2c4a917e3a57b)
(k 9 22 0x1ae354628d113d32435d2f123192354958c512f3443246890e2f45989a93d2624946292adb8b117e3a44c4958d52522f46292f12532413e4393d1a24bc958bd1c62cc4f49892518a4ab6e0c54bc494c90ad18aac86a8c51723b4950d51963248712432cb117e3a49109527a21c688929921ae978b117e3a4250cf19635c6a8b9992252588bf1d24e8c64dc558e7252256a18bf2e61a2118330c91624bd230d117a4182e8871ae4985f96619e2fc628d51292f42f4c913d345d51c63a426a9192b12a3147693d2624a433c658c51aa27a64b6e19e354628d113d3243d25e2c45f8e916c4c4949252562c431464a4618a978bf1d24eb1a2e620c9593b12b192a98958c625249495a8610e4bd231662fc588e30c925e344628ed0d518a3b4950892c43446490e2525f89224a3147693d26227a94895a461ae978b11292fc718b63a4564a092f2e25e4b093d0d719e9286aa522fc748929232562c49e86ba5e196948bf1c63a44312513521c4a93d2524bc588bf1d22d86ba62c69520c4324658d71aa3145e89e9a238c7484a8872b24f46594d13d4a44953113148c35d2f09510e5649e94113d4a4989230d74bc4912b24a3247692917a314311623a4254bf16c344628d719e1ae978cb0d519e344648ed18a2489e9622525f82ac871672549186b8d14bc58868a7a2cc4bcbf1c64e8e92a569)))))))
(k 0 0 0x0))))))))
(br 78
(br 118
(k 0 0 0x0)
(br 159
(k 8 22 0x13514e6585f9d22dc7189a92f1564dc5e8872522b4c51c214f4f432ca716e5342dc27ce949431498865a6a4943a4b70b71315946295514a16e9a8438b714a314aa850a6224a53af63083a468a7a554438c524a14913e928e92dd990a727c9b8770cb2dc6287490e5549889492523c430a71a2494438e116e3147313524a2945b8c510e5544945ba6230aba0686597e13e0cb29d3d16e5542dd2517eab84c8c909f3a4588e11c63445eaea6686584f9662a49d93526e2f432d2317e314e70bd18a3444d4aa8a91d24f8b709aa764ac9e89329218a5e85e93e988688935342b44f8b70cb2a412a479660952ac5b94e27662a4a14e162598bd15224a29c9509f1f44c9ce6a8928668b527a50c9493513526e9196e4ac6a8991352ccd70b50cb2e49893726a16a5e8cd12339c5f891865a4a26648c6589b61c4947136617e49465a860cb2a45896e56c4a9d22ac2dcd71c2344cf)
(br 168
(k 7 20 0xa52826b891a6a2cc5c92b1c61be648e909f25e4a4959aa262629ae27c5c8e91be5049e9291c69d8494c51724ac588e92842569285f1be7387397a1927082f4748e129c39c2c4b317a6f92525e2dc26a4f8949660fc3485f1526a99609aa5e658a12762ac7397e3340e912a5c8b12929187494232c2b265a562d42b26597a33448ce10994c432c6f9ce2fc6b99e0bd4c46a8538aca6a9493d07717a4c4cf19a2fcd1)
(br 153
(k 8 24 0xb70b733c708e326e16e648d118a18a7389a97e13e2dc3a4cf1c238c648979a23147389797e1ba6a9a9ce2f4a189b24633c50ce917e4dc978499a22dc354c51c638432cc919c384688cb08f354978bf17a31473ade14f11e6a92f17a48c5b8cf1d22fc708c51c63246892e2562f4b38b12b23a49792517e3246a8c513b142689be050d5f32c949ce324688c50959969a92516e3a4718e106297a4c44bd29055a6a4bc4d88f494b384fa562766f89a89a97a2f8d13541be5c9251964ac688bf33d99073996162959370524e74ec4d94316e564a694125e4acd526229a32ce92522ae4acbf1c232439cc51c614224c979a2c386f80eaaf996314e7192192688b724a3a4718e1073a924acb38a4a4a0be689aa1d21d29292b19626e5f99eb18d7)
(br 165
(k 9 25 0x738d52b6324534c525226a4f8748d72cc3343346a9ce3147486299238425e9a8b32526bb3e1d239c2cc979aa324628629c224a4bcd70dc7186b835ccd314708e3192354354cb0cb39c38c9f17eb783a4bf34435c628d51a239c344bf0929aa4f8ce14f39c708e31d250c9892526e4bc9189599235c6a8a49293143a4509a26f89a93e59a4a59c9595b3545c9370b735c94897a4638c748e11373241252525b92b334708d531457c1d4cd18a738d10749a232c7397ecc83253d1994c4bd0739be2f43792926e4bc9888f14e4944a4b71c23a4494c913e2565f8e306fa4a07723d2335c23c4f8bd25e26a629aa26a4a45f9a2c385b92f0a12f46284792925e4ac4bd2335c29e2f86f39c4d4d117e0e30d256cb284d2464a42cc9309318a292688498c51a22ab7a1a2508629ce0aa658bd0c4d898d30214732c6a8c91293143a4509a22f426a658d11aa3146b952218910ce2464ac4bd5b28e3147189897a17a35d290bd1a22fc6b8d518a1ae92b7a1ae2fc6a92319232c5eb022469a8da6fac612f3540be1526f9ce4bc4bcd517a65865a4a2fc7486599238c334e11ae1490cd29e37cb71662a5251aa384494c917a6289785f9d22f46a9a2ba8cf)
(br 171
(k 5 14 0x14e494cd256739231d20d53352925e04996e668ab17a354c51c238c3147199232c2f4679a21925f8d7)
(br 177
(k 0 0 0x0)
(br 180
(k 6 16 0x38ca19372b64bc91a6a0733549f2a66a88125e48c6b866996324708e328e9581964f93b334498d71c239cb30e11d22d4cf0cf1c6384bd1523142f4d1)
(br 192
(k 0 0 0x0)
(br 186
(k 6 13 0x319c69595f2522ba4f8ae9662ba5e8958ae99e2cc5e9361253346b8bf19e38d350a7135574b71353845489d835d5d1c63854914239c5e98a0ee2f4d1)
(br 189
(br 231
(k 0 0 0x0)
(br 104
(k 2 2 0x1d2ae8bd)
(br 222
(k 9 22 0x8114f254979252522cc32c9f09f2643a43e84aa4a29c4c8fa2cc4d89a8de29c4cb3257c29c8d16e24a628e11e44d4bd14f07d27c5989509f4942cca71253145e8e169426ca789924a57c35465a6a2dc708c50f428613e9289911a29c5b8e118a3c89897a0689107114e494318990bd2345b89298a384102919290ee26a5e8a724a2cc978598e327c29c9292a25e48c67a562a8958bd2be2644686a8cb4d45b8e118a1e8504928678e22644d44d8598fa26453b4a57c2f48d25c5b89298a3840d0dc1c44684f8bd264539250cb26c4d44c88d14e49429c9b6945b8e118a218389250c61024c8a72be1ce26c928928e21aa538990f429c4c91a0fa1c41c499099234354a724a1964d8862dc4bcc51c20cb4d45049b09f2569286a92b29c4d49913557c1bc8d16e252628e1155b112516627c5e8a71320ad1f4478710a61363789914e0e21bc53abe3983991a244286958b325227c5e95f1291c6255350cb26c4316e15a6284d89509f494225351491c44944507d57c354a711a2dc4c4c51352641bcbd1544945989f17a29c4c8959351c64a45e8b31cc2648d1352dc494c51220d51f41f5352be23ca08498a62f43789911a29c38c5e8e22dc62886068a69353842545996d07211c9495f13e2f49a86308126438cad9292562f4598e6132468a192325e27cb694125249438c73a6a166af8bd09b29c4d4929320de468aa2dc494c513538448b26ae8df)
(k 8 25 0x929311311dca193725e2ba94892b924d439d2b27a524368332738b51729a8b11c635c648c517e4a8748d51c6384648bf27c32c6b8d517e39cb3152193334748d5192314bd0df33c48c928b30c54a49b9310b35249784a8e316655467a562f46fbaa0658bd1d2384718d51922fc664cf0c525e254d703e1ce3a4718e11962fc648cf18a3086d07a068a3392b7b5607d5042284da4a29c4c85e91a2dc708c51251235b4494aaad61962b5410e726e4bca78a726c4d55f16e384628c221c9a8472be68cbc99529e0de4683b8e726c354a704c91a388cb25e14c9b84f932235410fa1964d86a94e21859a4a26a1c4af8a791a1aa538568cb504196a08a726c2cd25664086cc96e31470ade1cc2cc958bd252262af82fc634d42f4678e23142529a96e385870341aa32d352865044d859a4a1ce538b718a384551bed298d07392b1d2314708e31aa3245f8ae9ae25667ade61db1))))
(br 231
(k 0 0 0x0)
(br 195
(k 6 17 0x739ce95923262669290bd3547483349f1ce598e31c22fc6b8c90958df27692931252564c51522ba494cf09daba2f4d1)
(br 204
(k 7 17 0x951662f44a46b8891662544f4b91c69a8678e317a2cd430b3282a08bd166a184d94e1aa2f4b691a5ac4a54f0bd26439c5e8a729a38ca78599aa17a65a6a16633c4f88d4956f0a992a5b8e10928b75244793b1ce628df0bf1be68867)
(br 198
(k 7 21 0x14f14e49418c4c8a711a53d3512b17a2522645388d29e9a87a0d517a505351251bc39ca70a72824689a9972645e45e8b350d930a317a2cc95abe14928cb708f16e62ade0378a72d653c4c8598bd1d2a184a4a325e32c6a8994d427cb70e73156f04ce1b622de688e11be0af93529e49433c299363194126a53c9289b87725e21c9b0f5bd0c21cca30a4ade5b8ae931314708d11be01c4b99306edb867)
(br 222
(br 201
(k 8 21 0x1232861f45389906f132224a79252529a8a1859a4a0fa25e37a6a0e24c87389b29c1309f0c654d5f6cc9294f32e624239430c626419e4d8598fa26448ca194e2d89a9892a626aa78b6a8219e49437a860cb4d4991544d44cabed285e9532564684f96e24a628311430fa4945e95f26a18c2049909b2564d44f8bd1663985c91a0cb4d49283e8b30dea183eabe29c33c9a8bd1c424a9a932172468aa2dc494c512b26a2f4598c52442545987393e166468b718a2f45b5744d4e10e93446f867)
(br 51
(k 0 0 0x0)
(br 225
(k 7 23 0x928a18e219e2cc5e9362645384a92b17a27c598e613657c9a86b8a61bc4c8a710c1663e8bd09b4941f53513229c550b32345b85698aa193517a27c2986f06f18c4c8a709a92a2f49589f0950cf26c5e89f0dc598e60e62f48d04f8e65b89298a244658fa0fa9a82928223c2986f13229c2848d0bd19e388b718a2181a0e34d4948a729212a958bd1663141ce4d8711431143789914e142468b71253144328c4d4e10a73455d1be6ac368a9)
(br 111
(k 0 0 0x0)
(br 104
(k 1 0 0xe9)
(br 112
(k 1 0 0x135)
(br 207
(k 8 16 0x2649295f0e726c53a4a37a6a57c57ca18fa2645387a0cf26c27c4a9434944c8a716c3a450d250fa264355352be166538aa24a26439c9b14e06349439c9b13229c3d14326a2a650d2513229c5b059871494378538e726c2cd5f1322a8262562cc8d0132dc2925b98a09b1434944c8a70cb2345b0952dc494c569409b4949a8598fa2644684f89b29c5b0952dc62b6e0c42564d44f8bd16613e468e61352545984693e2f44d42985e92550c1f55f08a2645385991ad88b626a5b89298a1d2286929350b326a3e89288a136538990a12345b8c51555d)
(k 9 20 0x2523462564da4a1663e8989250a62f4ac8718de9a95f0710c64c85987129c4bc3e895a4a0cf494379292b29a86babe26a4c8388e7136538262522cc8d0a72dc25ea48e729a628a193517a27c468b30e70e22cc1f49b14e142468862dc2dcc50bd26a0fa4d8a711a2dc6292213e2f459823d351664d8a18bd13e2cc7313d2622f47192957c2845c91a0e65b89298a2444d43e8991661ce4d85594e2dc494c50d518a2648d10c2542cd4326a26a4f8b717a3145b0344d439c9192f26c5389916e24a6286291a0cf1f4af9350de29c4c87191a2dc6288612a2cc4f95f17a1129a8a714917a388990a12345b85698a2a84a8b313e2dc4a4c517a2d81f44d88f0e214c3785594e26a4c822535234430432dc10cc50958b350c9a863132112468b7125314970951662344f8b718a2f45b03409f1663e96d2be1360d8290e2114378a711a11a4c8b713b3144328d6f5742dc9a8952562f4598c51892da57c1c8471660fa4d8a70a12344d4a181c93218c9587d13613692ade2dc4bcc510c4a45e84f8722cc2cc1d01e14e4944709924a1f453b2e6244956d07157c0dc1bd2517a2442187d14e4d8b712931450c5993513e4a45b8c517a2d8628e317a46936254c49b3095166a18bd2be0e42389f0c62642f48d1430711bc4c89894d27a1bc8d03894e2383895b252928738a726c430432dc2e49498a1252545986593e1664684f96e3145e8b6b781a155a5))))))))
(k 8 23 0x959365ac25433d2b11a2f459a861662f58912b26248c94859a4a24a46895a9eb68695891724a433d252765646954f4d4254b712529a6285049a859a865e44bc7d13229c2cd250b32345b4a09892d64944945994f50caf8c48a72da1669294f2d657c5b01dc539471cea094f0b34944328da516e24a62baae48e10a50de29c5045e8b32565e5430fa264a7895a4a16635cb593b2a648c719594d4254b70b724a6282989914e1c632c8d08d11c39c9b14314e53c235250a7a6a18c4c9250e42344712b5b429c9b03429e4d83894329c2287d08e0de318990cb23426453846a4a29e2cc5ea8606826ca70de2655f16c24a2d96e16e494c50a70e223433c4088d17a2cd431bc9a9952d6494bc98913619eb686591ac98b589f0c62655f0bd1661664946591a1ce29c439365189298a27a5b8c226a504389a332a5b44c94f07714e39c9b0a75e438ca9ad6262af86591a2dc628aad28e104c694d10625756f)))))))))))))))))
(br 159
(br 60
(br 118
(k 0 0 0x0)
(br 102
(k 9 23 0xbd92936665cc493d29e4d8aa93129ea1898abe14d264b70cb4d44d465a820e91ae5b85b8d51ce4f8b6a5619239d431532cd2508f3841969a859a4a26a5ac990e214eaf8438a726e35c738cf50c32d410d726e4f4538e719e38c9b065a4a35c538ad2dc32ce10342a6539893661f453d7b2da50c9a853ad62da5349a8e32524c86594d50456c35c6596e18c3888d28e25435d6d09b2cc39d350c94ac39cb293d50d250cf3842b0d726e4c4708e31666283789a93229c35464a4a1ae38c5c8cb2344d465a8219639c6b8cf26c35c678e92dc32ce10b7315570a719e4f4262539791551f4b5abe5b414e658d54d44d43e96d53c32ca091a14ea18a096e2824c49592926a38c5e93209b27c6b87111a5b42dccb1ce4d46a8b3494494e10c19532dcc5604262196a0a6a26caf8d5a8626a5b8979c225227d250a709792b17a5e4611fc5046f1791f432d3529e166a18948bd12957c9a93225292829c9f2dc23ce161c07d57d4132e50c9a92516e16e32c5e94e13638c2547f24a1c4a18b72564d45e93224a70b0216e62a8a27a196af96d0e34d457c6b8e726a5b49914f2b638c9e97950c15a32c990d7504b70cb16e53826ce90e92dc6b8e726a9289485ba6e39c7198a25e32ce15d40a75e49b0992d6af867a862dc9a8739311c6a78678bd1c64a5410e91aa39c9a92b4947085b98a9c8d1)
(br 162
(k 6 18 0x1231ce6585e9d23549792b12f196284918a517292873a52246538e12621aa628e30af8c53549a8bd0cb33c739b216e6485697e15a6b8d1)
(br 186
(k 6 12 0x13d384a72f4568e3192314314d50b307d354919ce18a24a1dc958b92b46a8a0a9a2ccd70e72fc2645f9a21321d25e8e11a2234cf)
(br 54
(k 6 19 0x5b4a495529a26cd50d532c568b719e1d25c8a71a215a5f8e30cf384354c90d91aa6b8978d50a49ae1ae6c86b9c63852517a6286a8ad1324a4ac93d17e48c5e89599633ce7)
(k 9 22 0x24a0b932c929ce38c748bf1a2384648a092529a2b4948d13545e82567392532c5e8959ae3a433c6592f1ce6c8e31a214a5f8c913d282234a68ad1322f4748d135470b623623545e98a17d15a6a93119e0b932c679ce1965e8a71c6384648d117e1aa6b832d2b129354689231c6384648a717e35d7b32c599372562c45c8e926238c67856a4629c708bd1a23245f8d75bc4946a98aa886a8bd0d539c6b8e90d53147189e9923845f8d10e917a1f4708d111a67b4a1722c45e8d116e494978bf1ae314718c912917a314b08c91d2564689aa18a708658bd1ce35c678679d22fc294738d71aa1d25e9b238c2f4c90e71aa6287389298a32c6484c87d15a6a84a8a533c468738d52f40d0cb2464bc5e8d718a2fc6483e93d15a2345e9aad885e89e9aa4c4a086a8ad4945386a9ae2fc294738d71aa5b45e8738a54d4d91c617e6489898a1585e9c219e68b320ad3545c8bd14e35c5f8c52da6a8d712a4c49a8bf1ce33c5e9b21ce2dc628d712548c5f8cf0d53a439cbd034314e30c53842dcc90bf344494658e725e35c2b4d515931448c494d517a384628a70d535c71af62fc6485f9a21aa344628bf1ae27c294cf1ce2f56f0ac2f46a8ad18a38c538629c217a688c9125510e71a22fc5b8d71c6494628c91c23553912f0cb39c494d717e17e748e312535439c6b873a4a2fc33ce91c61321022b525355cf0e719e32d570d53247085f9a213e33c5e8e91a22fc6b8928d13547185e992385b10bd3141d26786799635c928564cb39c5f8e312515a6a8e119217e688678d91ce4942b4d51c6384648d10ad2fc354d70ad1aa4945e8e71aeb784a84fa4a2f46b8c917e39c53af6248708d71aa2b4688cb55c2b45e98aa88958cb16235c7192518a324708d54e5d52a25549a8b125e264a68b724a658e71d21d2678b90d535c7086a8951c2628e31a22fc2fcc969455))))))
(br 51
(k 7 20 0x32c5693724a3a4718749a223c978c90cb2d432cb702344d96e9298a24a2f44eccb12f2b43b8255293144a4748929965449f043a526885593724a52cb195f0a610c144b329cd51231322945f83896a3a468850ccb0e2344bd11a3845b99e3b40e25a92a658d52662dc4d86593e4ec9b93109f494495350929aa598355352f433d2318a2fce705c8a14943d89587383a94a4ad252644ec9596a24a56892963262102568e311e628929aa3b4d7)
(br 42
(br 118
(k 0 0 0x0)
(br 103
(k 6 14 0x152334e90aba4a6b8369ce0b99234acc392a16a738b71d265a6a1c43d88d12a48c5c8d709932c5b9b2196708d10871ce1dcbd0e119a4ad31)
(br 107
(k 6 13 0x9792326e03ba6a5a89919a29473a4a18a4c49494316c5a8d9142194264954949e84c4c5252668919625b851c991ce27697a562cc2ccd5)
(br 102
(k 9 22 0x14739c32cbd16e2cc708e318a2562f42e53508f2cc3249f1c60b927c599291c61d25e8c55a438c32cbd1352549285ea5624a6284789f2cd5d1251c2166748c91c62626a85397e286494e75d4262bc94f135504ad8c51c618a9494e57c29ddb15f1f4e686ab2a14c57da30a76aca597b34a9e85b8e9192354524e7494534a38a0a6a29a4d4a7941594ad8c51c618a94853a7a1aa3a4738c91c292b7a29a4f42e5352564a4628e30e92f56973c3a4648e11aa2ca224a09ce31471a723f839d5b26a38c3a432ce74f43a5290b313539d250b73143243246a93e4a4628810d52cc7189497a13e56c9792327a50c9a92b25238c39cbd1c23159f0e716e1969a92b2523844a4c51c626a5eaaed28e34d4b693713650c9287711e39c5f87394e1aa29c478bf0bd39c2b0492dc7085b98a0cb13d4d47193e1925984397a1965b8e118aababa13e3549e9551664d4948e31351ce5e84aa4a24a62a723684c8e934432c7489f27a2dcaa9310b70b73a47089f4942cc225352866a85e92539c5f96a14e2dc6a894a6a0ad2dc628c91aa385250e95542f4688c51c63853113d39c4f4b28748e117292892aaa4d44949a9ce11a2cca19353540d062a4a29c5e9350bd354688928d51c64f84c8b939c2b17e26a4a43a453a7a594688c52aa05298a5b8d51c29289a9ce2fd5706a93e13e739351c626a5e8948e92cc4956d09f1965b8e118a15a68b4a14e14e9e8b70b74d427cd50b9132738bf12516e1aa9888713539c3a4658e34a44d49291e28e4d45e8d118a38c4d5290cb1d29e85089323da50c516e16e9a89a90e504314e70e31a23a52913b12647b3e12529c6a8b71254d43545b8934c424c5e90e17a27ce76644c45b93510e2922e4e70e91c6948498a123d8717e068385252aa4c4a08d50d51a29a8e717eababa14e2dc6589a8cb39c3a4538cb0e92dc51c5e9cee78599aa1aa57c9a8e116e3446284f9ceab8bf5a461)
(k 6 15 0x4bc6c84f97a0a929c978b948c5285e9a238c2fcc906ca4a6282a458a562e44ac9f26a7384f4cb38416273849487266a395f1ce598a394e9a8ad13d17a658588b515215256a5e296628949a23a4d5)))))
(br 33
(br 54
(k 8 21 0x14e1dc324b709296e6289884bccb1b22cd2514e314948b11d26a86a92318a738469350634a432d251363846289b94327a48c6484f9d215a6596e2523145e8e31c29892926a294a08d52ca314a69550cb1d2385250b71c23a471a62cc87483a4b718a35470a4a18a3555506aa4a988748bd4f58173c4d4719311aa292928748c91c63844949a8e31c2a58d5356dea7207b16e4f9ce6685b89903d88719a5b94a4bc568b11aa0c624a5b9231023545693125e4ac5996a07b1c64dcb72a6354c535c354d11da07732c32d2516e14a748d733c3446c8e314e25e6b8e71da324bf)
(br 72
(k 7 20 0x32d25125534d514a16648ce706aa4a6b8a698a196354bd0c51c6354708629a24f4354bd1ce1ce65aea1b2294bf2b4538e716648c6b86a98a2e4588928d519639cd91d22fc2526a9a238c648e157414e48cb709535c748e71a22fc628e31c25a8388c910235c958b313e39c39cbd0e71aa38c8d0d714e2fc479361ce32c4a8659d25b85b94f1ce4bcc50e934421ce1334768cf)
(br 84
(k 7 20 0x12332c74865a564c4cf15a324978989aa17a16a6aa5214b2cc48c679962e4748e31b2384354c949436450cd529c4ac6593126e2b4978e91925f8658438bf11a678438a7354708e31922f45b0d53447685398a1aa48c629ce0ab49432d2f26e39c5e9230e933c5f8c91c2344768e318a398d7)
(br 48
(br 95
(k 0 0 0x0)
(br 102
(br 231
(k 6 15 0x3464d4bc9950d51ce9289aabe50432c738e323427c438e719e4d8738cb26a35c3a4952dc29ce115b1c6628d11dacc8a69430b34944953529e504284658e719e4d8658e909f254b71c21d25e8c51a23b569)
(k 9 23 0x13e21c5b8c51aa17a53a6227cb699530a294aa93d26a4945b8d518ae48ed09f39c21cd70e933d690599aa14cbf9430e21263548f0d72644ed2f15a16e748a69962624949a8871c2314314b71da1426b85e9ce33d5d0948e74942ccd5047a929785b9d217a65a8ac384d8b71aa50c708d118a55476892a6a18a3a4870e933c1dcd707719e284708d51c6988a992317a73b4a0ab254aa9350e94c4718e118a1aa48c658c91d2385250c535c688ed09f17a7387499ecc84c94329e5044d894a4a17a7084d8e1276b68a78a4ada57ca08568cb24a53c9b0d529c23ce15ec494948771024c4b718a34476838c8d08d1f432c631321ce35c3894f08d29d4303893218d5f2821ce4d4928d719e4d8738cb1d2254b70cf38456c7198a34476b3228653c48d5f0d54d44a5250bd3841965384cabe53ca089b24a17a708a18a11c2b6b0e1ce32c3b8812dc628ed1a2a284d89496e50c9a8e31352f4628e11a23b42dcc495f26a50c50c9289526a9e8c51c233c5e8e31a23b5a506314a4d44c8a72821ce38c648cf26c4947191a1ae32c748952dc29ce1131314688ed66418c709470d54d43787091e26c9b8c50ad18a27cb70b71c624c6a8c91dc3a46890e3b4284d70bd39c67b0eae81a0b732c748d529a2b4769550cb1ce3b5250d51963a4978a3873ab69289e9351262f52915a554768498a4a4aa6b0e2924949a89aa764f4508e74c44d44c8978cb26c4d49ea4a53c2f4928cf14ea18a48bd5b44d4e116e344628ed5a450cb58a18e24a4a088d24a29ecb9b314f62450c9296b6dc5ad5f26a17a708958b32be1c64f8bd15338435535694254b71da26a29c738cf13e10e29c7391a25e4d8679c213e5b8ed61c628d15142f4719472521aa9a89294917ab68b71a23b450c4a8cf15f27c5e839d2525e2653516e34476b4a2621369494d24a1aa9a8871da24a6b8cf1ce1d24c4978ad2dd8718a24a32ce157449))
(k 7 21 0x1aa658ad14a2e42f4678a71ce6c8e31c232433cd1125314196928538d52f4528919ce4d4628e31c2324688658e933d450b91aa264629ae9a966929371ce4bc6b9230b7314718a515a2e4588e90b712f314314d71ce6c8e119213e688748438ea2345299eae86589e8ad25e2c4749aa2e4648e30bd3442c4cf1ce15a24a5b9ae3841c65b98a5a8ed)))
(k 8 23 0x16e2b4588e914e2fc254d51923846589f0bf344678ed17a0c535c588e909315a6a8c917e3842fccb0ad344234cf1da2f4313144c8a114a4bc5692b2463a45886a9a238c708c91962fc678ed17a1e84a8cf1a22f4768919ae1a233cbf1c63842dcc52d448c9293725e29c5685397e3b4528bd18a16e294d73640f64f88717e2f4628439aa35ce704f8e948c978bf09f35435cad0a72f4718679a2384354c91da099494738b71722f4574cf09f3445f8e31c235c648ed0c42cc2ccd519e27c5e86a9a238c7089e9923b43d0cf071354688ed17a32433c5b8a71ce6589597e38c7096a3144ac5e84a91a27c33c5ea6a252af84f96614e5b8e118a3b4688e333473)))))
(br 15
(br 72
(k 7 26 0x39c5a93e2945693725e9286a9522cc6287396e2e455827d5f1aa5885ba46196648e906530620ca993527a4a495943166256919ae2fc39c4946a8c917e16e7493e19659873a561ce629430949d23553d334708509c61aa21c6597a1aa524498bd344768cf)
(br 63
(br 102
(br 18
(k 7 21 0x27c929292b61dc9583e8a72cc3a448d6d2be50c35c73a6a1ce9586b8d54a5cf1c21d26785698a12b28e4a4678c5073a4a384a38ada564d46792918ae4ad25749f08a0ec2c94f0c6494468811662542cd430cb2dc4a53518a385994e439cbd135344768e3)
(br 36
(k 6 18 0x3787d14e4943189193657c33c950b72be3249f0659623252b15f14e5989286125e48c3e89914e4ac59a861ce35c67a6a14e708478b73142acd11da1965e8e3)
(br 231
(k 8 21 0x2da2dc9a9431291664d467a4a1ce2f4a729e3846289a89a9322dca1829d435e4af8658e91022f54109913e2542949b08923439d432562cd2509b96e628e160432c7494131224a5b844a6a24a27c5ead657c2f45b8d72644d54f1251aa538e118aba851c5e49529e29c9585396612a948e317a3156909f12a2f45994f05e9329a8658bd5044ac59a4a38423cc51c6cc8354a732e1025b45e93213229cb716d1f4264afad61ae29d430d71c69a8b6a9e19239c678e914e19e958b3494494e108f16e62aea0c8ed0e934416648ca393518a4a4958628e91ce4a87499e38c5e8d11dab494129aaf9b311a26c535430fa65cca96d29e4d423c3189b1722344a84aa6a19232c9a93e4ac59a4a19e32c718bd5ac23ce10b7314688ed6646104f92f29e49433c9512556c9584aa7a14e598c50c54a4718bd5a4768d137a60401)
(k 9 25 0xb68bd16649439d432be4d44d54f0e31665386589916e29c53435d355accb874ada14ea184f85696e4d4448cf2529282cd432f22dc225351355acaf8718b329dc929e2824945e8b326a5aca1871abe53c38c5994ec3ad21ae39c4c859abe2dca186a94e16e2ac9a9431ce102679470a70a74d49f2562cd25604628e116d04f96e9287d2864d4af8b317a24a354a715f16e2cc71a8211ea78c51c2ba8ed0e9344d58948b70a6ada5954116b4d4a184d84496e4d52513138429d4f1a23147684f8cf12b4a4c48bd12511e265350a72dc708c51da15a688e36942f42f5351661aa3a49f0b331428e9a8b313d0b756c9f1c23155d0e933c35c5ea523b42b4d11c6c38cf1ce4c49192f50cc494725223495873abe2cc32c7393e15a35c6596e1ae39d350e72f418ce10ab314768d11c6cc8c24e41dc38c7489f17a4ac9906a8e717a4c86f16ebc8af9430a620c718b329c4d4b68b719613274a8212a0c914a2b446865a6a5545cbaa26a4aaea0e725587356514255a52721ce958b349423c4dcb731433ce11da34419))))
(br 186
(k 6 15 0x12b32ccb2822b4e71aa2f453829cbd344928e318a3846484c4c517250c2e5251324ac6a9ae0b7494468978d731435ca712a4f44f83e9aa2f4678bf1ce6c8ed)
(k 9 26 0x14e17a658b906139c688bf14a314718d71c23242345299e08d33c528bf17a344354ad1ae1ae628e31c2324490cf1722fc32ce7137294538e312516e6b89292913220cd51c2324688978928ad354648d102b2566b83a49533c35c7392319e294718e1192344490e92fd6912525e3546886b99e2fc4ace7544354c517a1ae1ae678bf0a939c7192f17a344708c90b726a2f45495f132344d50ad315b10f47685e8e714a3146b8e11929293325256453853166344a18e91926a84a8b914a234cf494959231d235c5fa4a3545e93117e39cd90d9172678e31c2324354d118acc8264d71962fc7492f17a384628c91a2266494298b32863a4648d13559f0cb0ad354628e31c233c688c917ac086a8cb17a39c628e319e38464b0e1ae1b26a89f1623a4708cb2563246886894e12a2e4cf0d52f4324bf0a11727387a1aa2f432ce71ae3145c8e30bd18a35c739b2384648d10b911a294cf17e308494d517a33c688e118a38c648d72a435c4bcc5135354748cb2562f432ce717e1432e4cf1921aa688e107496e2f47389292b35c35cc50c538c708c91a21c2344cf17e3086a86aa4a2fc678d118a38c708c91ae54b6209448c2f45b99619e738e318a16e6b8e119234411a9283ea624a4235a314b5349e89293628e9a83e9d212a3a46b8c51a22e8ad0e72f4d51241ae628e1192344678cb06b8c54945f89f19e6c86787194a3145692f17e308bd1ce355391daae8658bd1ce33c7692b1c2314718c91a216e24a6a8bd19e2fc7685689798a4d45e8cf1da2fdbd0320419aa3152526a33c5e8bf1dac08e7364354d70d525e4c49b92317a39c6792b12335c708ed1c625e628c91a2d88250cf125354958d717e2f43546b8bf14e39c5e9b21b2718e11da314648d112545)))
(br 48
(br 95
(k 0 0 0x0)
(br 102
(br 36
(k 8 22 0xaf935256314708cf1da38c39c4397a3453d5049b29a6542f56b0b565c389890a750ca78b6a4a1aa9a8929c22562cc24d6d0e327c50d8917a1aa9a8479c2c384a96e314688ed0b319e57c29c7193e19ec48bd0d54d438ce10952dc628ed1a2a2b4a52c29c9a8d524a50c3547490e33c6b8e70d71d2204568952dc7684a85396633c57c9f17a129494978994d4254b71a23b5a514311a5049e9372564bcaa86aa623b4a686a8e91a29483249b494354738ed1a29ab0e16e628659c2ae838c9b32e50c4c93d2522beb594f0b34943553508f3845b8d118a3b428626c9932e1f44c4a715f6544f57929e2524ad2514917ab68479c22dc688c51dad5850d2b166142b68538e327c5e86aa6a196708b71a231476b4a13227a468710de29c2344cabe6544a4a6af2504a78948cf4942f56d16e384688c51dacf851c95252624af84396627c5e8a48bd5b45b8e118a3b4688e361d69)
(br 21
(k 8 25 0x13d3b54336656cd18a18d26244c5831235cc5855305e932498c1897932bc8b30d11ae9485697214224c890b710e748c91c625225e9a8949aa18a3a4648e1494678ed1ae13273b3e0ee1ce4f94317a1aa9a8538e92dc628e11da34471a8a73ce484bca695f25218cb288d5049a8468951892dc35d35166928538e753c33ce11a23147689492526a33c738738749964d4b71a2384628ed08735d9f05ea8217a4c86aa6a2b6a184a96e1665394f1c2314768d106593e1029e8b319e31476a4a38d875a42cc6785393e2f42cc478994d42047496e384628ed1a238da50b729a5544bd350a72866a8c50cb1923a470a4a2ca6b8ed09517a27ce70e933d99)
(k 9 20 0x35c7386591a1bca08390e21aa5386b8e729a4d49b13126a35cb71c2344628ed0cb18a35c738cf1d22e4708c94955d1310b94d43146a8c91c29285b9ce0e14c45e8e726a38c4d5291a2a28ed13735c3a4cf61c50c4c94f14357c3553524a17a7089496b26a2529294f28224a708a4adacf8354a728653c35d411294942f4e10772863849dadac389a865a4a5b89298a344768af8951ce33c26c9f1352525b85089b5b45e8e11a231476abad28a18710712da9294f2be264a08a70cb08939c6b8e323435ca68e70a51929293526c39c659351ae5b8679c215a628d11dacc850c5393512b4945e5971256245245eada2865ac2cd251254d4af94113714e35c73936e489a9c228653c50d253124d4a089e94129e5349298926c4d4e169439c658e92dc628d11dab484c5a326a5e4ca87387149450c92b2e0e2af94109e9ce35c7191a11a11a92b12262494978d719e4d87384f99635cb70cf3842dcc51a23b5990d519639cb50d75ac9b32e6245b47114d50ca786aa6a32a35c4a5792dc32d411c2314688ed1531971925b4b70d74d4254710cb23495867a862cc628e11da9289a859d4712a56d2526e26a978748d51c6948a095a1c66b8508e71c6988ed6944f424c65a4a5544d494a9a1422f53115f39c3a4cf1ae3b56967dcf)))
(k 9 23 0x708e718a35c718c91a2196494cf0bd1a24f4978cb16e38c708c519218a6b81a0e933c738cb1c6384648b71ae1aa628921a235c718c925e314708d54e419e928bd1aa1ce658c91353447086a98a1c239c6a8e31a23246b86a98aa88928ad25633c7385e99617a748e30ad354708c90d534462ad21e8494d525224a9a8d70d539c918978d52b24c4c50bd2c45c8e91c60b735c4bcc517a39cd91921aa688544b111a294cf1c2ae8738e90bd33c5c8e118a38c648d105e8e7364718e118a3246887399e738d524a48c5c8e118a38c648d15ec4c4928b71ce38c628e1192344294cf5743545b8c51c6324738d10cb1d267ac6de85b8c519227c738d10e917a39ccf6ac32c5e8cf172384628e3192345a50bd19e2e4708c51c632468b0e1961aa5e8d912f2dc628629c617a738c91a219612a7499e1582c4cb129354928ad0e92e433c739b22dc718e11923444c4c512417a6a8ad172384628e3192345b11aea28688959ae32c628e70cb33c354688c509535c3549a97a2464f8e70cb33d990cb19e2f4718e713535c648e118ab48678e31c235c6a8d10e72f5510469aa34432ccf16e1a29785b98a19e7389289296e4bc6a9aed889186b2b2254738cf1624bc748928d50ad18cd70d72dc718c90cf3447089798a2486b8c512a0ba718e91c233c658d11661965e89f0d739c6aa725a8ed)))
(k 9 26 0x32c5e87499e2fc5c8c90d5344708ed18a19648ce71c624a32c9b92311e2dc678b917e17a33c538bf364708e30d53442fc5b99214e2cc919ce3b423cc51246b8548549964d4918e91621526787497e38c708c519235c5e8ed1a212b1966a8bf12339c4e4929410fa29c9792b1662e46a9ae24a678bd1daba82ccd71a21c65b8bf19633c33ce70490892b42a5750624a469446a9a0d22e894a7a6a8bd1da1285b844899286418b325626c493545c8b11d214e2cccb0cb27c5f8e319e384648569a205d354628d119e384718c91ae548256659ce344628e31921626b8ba82289229c4c8d13542517a3b55d0918a5494254c519e2f4768bf12535c739b21aa324918cb0cb33c3549f14e2f43447197e3b4628659432724ec9b9332524c4928bd17e2dc628ad39c2b491808c319021363a96e14c418b31aa6b96a2d8cd09d92b17a39c2f4cb0a9354718e11923b54518a344189cf2720bd34432ce712b3549792517e35c718e11923b462aea09532c5f8e90e72f40c4e31c219e688c904a88915a92853132344d504699e354688d7694768c56f42b4694cf1ce0a7694d50cb3849c8e3192344768d73aa0f438c678e11a2294648d51daba8c50941964ecd516e2c4748e72462fc5e8d11da38c708708d133c648c55741aea48c91a224c9d8cf17a39c39c4a8ed17a33ccb12b2fc718e118a5a89594313e2f432c678bd4d429cb70bd2a6598e11da314688e333473))))
(br 102
(br 54
(k 9 22 0x2524d92929ab595f14e262a78afa6a1322d6a18c629a32d790cb50439c978d5234254748cf2dc4a44f95b25628e5993d49432c378b726a50c14c598e329c56c948811c62f4990749363e86b89e9ce35467a4a158534b731427c719890ee204a189e88d254598568e91964d84f8cb2dc554bd0e3315571c23447681624da7a262af9430d54d4b28b70e725e26d5b09f4ac3a4cf04d9d2948e10b7314718bd1a23b58106babe29ce083908e18c389253121aecb8718d51969a86786317917a4d48711a35c48ca750c4c49489f1294d4b712531429c254cb1aa53c9286aa6a1361aa9a88e10e35c9b8a750c35c568cb1d257c35d352dc9b13253c3e9890e24941c45e8e34d41c4738c61ae2647384711a1bc53a861323a4408a70e927c4a95f0954d4b76f5350de2cccb9413125b49287d16d1d24d8678bd1c6a18748cf2dd870bd1531c62f53506f1ce2fc678a750c3a46796ec08a1867a4a17a9a89a93250439d5f09b19e2fc7114e1122c43892511c2524f96e17235c7191acc89298a1587192b17a2cc33c658e926c27c6596e17a38cb292962435c7191a1c62cc2cd430b318c57c9f0cb1c69a8678e92dc5eb6e13d1c69a8678e350c33c7496e2f5810cb26a35c5f8e719e11ac48af93627a38cada861ce33c7496ec387198aab8479c234476aba19e262b697916b57c9a865a8219e3549aa4a13609557c9928653c33d250bd1aa9ab3e1d24c49192919e5b82647393657c238630952345b9351351aa39d4f0cf1d22dc46a8212a355255ec26c4f45308e18c5ac8d16e1bc3e9351352624a54f0ad1d257c5b88d50435467a4ad5854ca71321729a87124a2be3e8a992319ea186594719e5b84f55f1351ce4d8918e719ea18a393125233cb76f439c9a8990871ce2fc679361ce538658e919e5b86a91accaba26e628d11c23b539)
(k 9 25 0x12f2da57c3884aa5624a598ada864d42ccc51352f43a4d11c238c768718cb0e726c26d973121aa9a8438d726e29d430a39ce3a46b96e24a7089a9a216e628ed67c26c3a4b70b350c9a89a97a314708d11da38d5706aa6a25ecb8b313525218d5f0871ae4dc53a8619639c979231ae5b8929c21d2688ed0b73142b12f1961323185e9471a2918319232245257312f4a448c56aa61065c85b8cf1a22f4530ed24c4c4928872cc5944a8d53a4648e312924a704d98bd0c61c4c49970d54d44f4738bd16638c67a861ce35c748952dc4bcc5135344768539c2068da99b26250c39c5b96d18a3845c89516627d250fa19eb38648b71c29789a9aa1aa748cb0ad19658aaec383e852a4a4d44c49493229ca084d4e71ae38c8d0e319e29c32ce726e4d8aa8e71d24d46b96e1322b62aabc9253123889aabe13eb69410e71ae38c8d0bf14e27abb8af9ce4dc9b0e91ce32c6b87492a5bb9e1262645f89a95b1c62f4712da0c6af8b313e24a0d2738d71c64684f8659ce2fc9b8a726c39c6b8e90e9254b70ac23ce1092a8238c988ad314768749a239cad8cf1c6389c113507419e388ee6244d4391022f4b689f1661c61666a8cb2342b42d4e91963249b0e71964d4b70cf3842dcc51a23b55766425439cbd13e19638c5e91a1291dc478a71ce2f49b93614e5b8479c22cc4f4d11da3147304dc9b29e2625048d2861aa33c59a4a29c1ce4d94108a24a9a95f0cf50c35c9909b29d750a72dc708d11da314730562d43d))
(br 90
(k 8 18 0x2f4678e91c638468821cbd19e344490b31963a45c8e31c2928c51ae528ab19e32c748e31c23246889f0568a74945989293e344d51251ae628bd16c2a4679ce15219e658ad1ce5f8ed05ba4a2cc738cf1da3a4718cb0b725e12b254d719e3b4718928b317a6a85b8bd1da3a448cd71aa38d5173c708bf19217e354d112f0e32dcc518426a678d517a19e688ed0950b733c598bd0cf3447681a25e5f86b8539a233c65aae1ae628e31c2324196678d51a22f4718c91da3842dcc56042e4658d51da3444bcbf1d22f4628e31c23255106316639c658658b733c33cbf17a3b410ea592f3542dce91c619e2f4d10e7314648e15746d)
(br 118
(k 0 0 0x0)
(br 174
(k 9 23 0x538cb19e2b4738679723a45f89a8ad3444c4bd133314708e319235c3a46582dccb39c2dcd70bf38c2946c87115639c568e3314708c91a207d0be2548707d23c548531ae0a6314b70b327c4cca70ad264689aa2f45b0364d74945e8e919639c2246c8c513250c749aa3846486a9a212a678949314a46c8b91c6384979234d4928cf0d5294234919ae08d354b70b72b44d42acd731426c5b8c539c2b0e70e7494494568b32be3a4a19aa344658c90b133c708c555c2ac5b8e319e3a4568e1196324598d113e1965e8e71aa9c8bf18416e659291ce35c588e924624a6785697e3445e8e31c2324628e626a4942b4e725e256312929651b24a4749aa1962b4748b12dc364bf1c608d264478d535c11e6c8e30a70fc378bd1ce628c91c23685f8ad17a196738e31c24bc628c908f1326b832caf8531262ccd78b650cb99370872ac748c91ce6a8988bf14a2f4538b712319e7392f1251424f49b9431722cc959ae38c2b416d251ce4bc748d1354708c918acc85f86595a2dc5e8659ce0d9494a19ae38c7092f1921ae6289a89dae614cac87d0e92ac9b95f14e26a738d13559f059a4a39c918b11723a4688bf0b335c32c9299e38c708c5192c393d1ae4bc528ad4945c8b1256256739230b133c4bcbf1c238c628d11922f5810cb27a4d49292f16e39c718c514335c4bc948c52622e652c52d2f18a4dc73a4a344a18e9354648e11242dc738959962b45e8e925e11229cd51c60b735c6a92f314354949a232470aea15919e2fc569b23a4658afa563449785397a38c4bcc51ce384648d54e47f)
(k 9 24 0x748d51ce29c5f8c51c6324708d11ae1ce35c6a8c51c615a7085e9a22fc314c932c738d51a23a4568a716e38c708a51922fc6b85e98a06832ce719e2e4354d11c63846b8c51922fc2b1844a429c748e11929286a9ae2fc354e70d5314678bd16c354688658d53a4718e10e715a29c528929aa38c7081a2fc6b8c918a398738ad0991d24a4d51a2294344bd17e1aa6b8e31c2129354678e30d5344708bf14a398c90ad27a2f4528e71ae17a234cf13d14a39c494d719e2f45b17e158c55a42e4679312524d4528bf09935c748e31a23846489485693d13d4a5251a26a85498a2f581039cd51664bc718cb1723a5251c23246887488d33c32c678e91252526a8e31c232468b0219e196738d725e3846a8c91a2a886497e1622524ccd519e2e4718e11a23243a44bc949aa33c718e11a23258114a129354688d717e0cb2549299e19e73aa2e78978a89aa628738a71aa5e8fe1d22cc5392f262166928ad0cb1aa738bd1a224a39d291c6162708bf19219e4d49784a9aa294508e9162166568bf1c238c689291922f5810d50b74bcc50cf196354354ad12919e738d10cb2f4344bf1c6384354c5192a88658e719e494718c51c23246aa7215a14a2b52525e4ac5886c93224a6a9ae3685c8bf2da5349e92f13e23421cbd15a29c5b8539aa1aa628918bf39c6b83e8e712535c35c5b8b6a7226a6a89a9290b74959d31435c9a8e91a2a686aa7a1920ea6c8d12fc2349299e2f45b04a8bd4ac35d231d24bc568bf0b1354718e114a324628e619e254568e71c612b39c9493514e364cb16b2fc48ce925e1d25e8569a2384648538d125e6a80fa529ae354648e117a39cc51fd75))))))))))
(br 168
(br 118
(k 0 0 0x0)
(br 51
(k 9 28 0x282569aa54c55935494599b21b2468771373644a96e264478a995616e5a8d51666b8364c54a44f8b10b11b22b52317210e2dce11d20d713e979c609f494c904693d2be504d515a53c5a92511e29c918b732c3544f8c516635ce70b3132688528628d71c23e85c8d54f42c4628d51322945d0cb099354539231923848d0419aa2c45c88f1c6568658d50e727c27c5d31e2da3148f0cb1aa39c74a9e1ceaf92f0c51c23246a9351a2a68528d512a5b5ad1311722944ab3a0cb2546aa7a1c6354738d12b4310d51c23245c8a507d1aa6286a8e11a23244c8a51744ec658e72b4550e914d23cae84dc8f1744687d1ce1ce4f8718d51c239d4f0b70b717c7395a1d23544ad3b1c62852f2d4354748e31c228e6586a9ae27c2b4e70c91ae38d2f1b4c70e11ae39cbf1491372926b89927a2e47393126a2ac4f8b316238c658e710e639472d44d8a70ee20451c7393e65937132294598e32ce4bc928ad18a958e11d21626a89597e3241aaa49a26f865868a4628632cac94e2726282c8df31c4d4d90c738c1e414e48c9f276248970d238c978d918e9e84d49f3a4314e10df39cbd14715748c2d4cb1a237c27a658952b23644c8a52f42f4689d21626b86f93b39ccf)
(br 42
(k 8 18 0x1624a98e1a253c5289a92a678524639965686c8c90cb2d4638d12fc19e4bd230b72944bcb135c2726b931534ae8ad2dca792925616e718929c2324c50e11d22ca5249598a2726b8bf0b933c10e162285474ac649961925249d9a26f86f8cb2864ec99863962738cd1351521322a4b384d94b12e2ac4093513e97a4a35c4949498a3a44ec9a9661265cca189a9d2276a48548ee32cc7129344669aa18a324598628c728456945262196718e11b24d44d437ca5a72504949a21c248c4a89192b18e538ad2822cc988d91c63453d1ce09f32ccf0cb1a23246c9d2334bd)
(br 60
(k 9 29 0x9192b135354989291ae314718d117e3846487389a8b3354918e31ae1aa628e11923445f8928d51963145f8e71ae54b3e149354628e30cb2f433cd71922fc15224a599aa35c628e31c21ce5e8c917ecf86a9a2278748951ce324718d51ae32c68aae1ce15a2ccd524638439cc517e324718d71a24bb1a0684f8949aa12b35457ce713c748e31c22aa678678ad48c29ccf97a2fc294c90cf17e688919ae24a4bc718979aa2fc67832d2b15229ce71c23246889a8cb2f47f0b313e29c5b8bf19e39c6bade15a354c50cb0d539c9b88f2624bc5386a95a2e47492316e33c5e8b38cf3445f8e31c23246b89a8d529239c5e98ac687a1c62621d4539a209f254679962dc528ad1ae4945f8659ce384648c7141354364b695929a07735d312825549a92925631c494e11c6324738d5315750b70872be23c4f9293549e8e70d50c54bcd70d71ce6787397a3246884d4cb1b224a2ccd70d74c494858a461aa7392b1d22f4314e30e9172678e11923447f0e72fc18a6a8629c239c7185299e132494d717e3246892e2c2a68ad1b26294129e2e4589431c23a49e92b2523541b22944698a2964bcd52563a45c86b99612e7093d13e92871a461963a4cf0c52f4648d117e1aa314e75bc39c6b84f9aa38c708bd17e324658d155c638da196364928a082cc7f256929aa1b25e8439871ce628bf1c61b26b8e10cb1ce1d2679311c21965e8e30b71293545e8cf1ce6c8bf1aeb78c90d518a2f49a9310cb39c718e11ae1d24ac5e99e2fc970b71aa324928bd1c239c6b8cb0e917a4accf17eab8d118ea28cd)
(br 24
(k 9 26 0x4f9352ae50c599292f4234b129a2b457d3d32c5aa5614e7092f2620a932d2324a1c25b9370284b729e709550e22b44792b29a4c47398a06593e294b29372f4e91c63244bc5a97e098a6a5e9a202b4b14accb26e2945593117a38c628bf1a2324748e131c0e67392313525248c9c97a05c92a1f45a8bd4accb16e18e719251c21a25f8e90b898e4acc906119210e5e98a13e0cb254569ce24c9d9370cb48c628ab0c52dc978bf1c6384748a48e93445e8b61962f44acc916e4a47393718a18a9285ea621ce5f9466f8a495526e2549a8992864f4949251290e7494918bf36449448d352d44dc719232860a5315254bc598c735c27a504529591d25352f1634c4948b312f4d42f8b98b31261323f93725e50cc70a718e9583a5290994c49992f2562ac8f03e92a0a42293116a1844c93e2ce53c9589f149196a59370ad09f1f4988c51ae978568a09969e84a89f39d250b137c11e11e3b8b314eae967344d512b1a228e1726f8cb48c234e112b2fc55c9b9ae39c4f4688a914248c208a513939cbd14713632c3b9d2678cd)
(br 102
(k 0 0 0x0)
(br 111
(br 48
(k 8 16 0x2524ec9b92f17e35c648c51aa1962f46489298a33c6b8d5634254628cb1ae2fc6aaae26248cd103b9963244f8b326a35c6a8bf1672ee6882f4c512a27c9a8cf1aa2fc3245e9493442fcb37256f0c51ae14a678c91aa1926889a92926229c9597a1aa59b0e13e2f4254cf1922fc6b8d50bd18a4f46b8e91aa2fc2f4c96ac6ac6b8cf17e3246a8649292625e86aa6a6f5cf12b17a324628d717e355870bd18a33c9a8d717e3556f0bf192354d1754b186592b2a64d4628bf19e3546b85e8c919635c628d50e919232c5f8d51aec6aae26248cd10cb17a324504c51ae3545f86a9662464c4d158c4f)
(k 9 29 0x18e3a4708d10d13246a8c517a17a3a46b95ab49d509599633c27cc91c2354628bd07d1aa688e960448c95891972384588c914f344ae8b31aa2f56f0e317e324708cf1aa2f42545e8d53441ceb38950cb1ce588688e11aa3253d25e2564bcbf31c748d76ac32c6b8cf19235448cd117ae785e8e119635c6a8e918a324688658d52b2314344c90ad0cf2542ac4a90e638658c91aa58862a5e25e5f8e91aed58e658cc386b8e117233c568d51a2324748bd0e115a344648d518a2f41315d0e7314708ad192354688bd5d4254588b91922b46a8919a22f5d50d719633c748c914f344568d517ad58508b11c233c748c915a354688bd73c33c6b8c918a354688688c91aa4bc628e91ae1925fb5617a354918c918a0ee688e973c7330e58c48c5e8c919e2b46b89298a3542f4d10e71d26346b8bf19e3546485e9a21ce3445f8cf1ae2b4708d51923a587574a30f4314678bf1ae2ac9789592a27c48cd117a28e2044949525e4f45889797e19e2fd310b71ce2f44f8cf1ac5683445d09f1a22f48712a4bc5889797ecc84f8c519e25448cd117aae8e91ae0ba1ac344871560d6ad84388251c978b112f2fc2dc5e92a35c7498ed58648cb1ae3544f8cf1673445ea9612a3446a8cf16232c5645584108759cad8b11592549798e2e62b4359431929e8bf1d235d5704aa4a4c49aab25249a93b26e6249597328e24a4a8ad262c686a8c5192c09291254f421c344692b614c5597328e4c433c5e92a2b435892a7a278919620d621c4a8678e759cb88659620952c44c49a8e74f4438588952ac56571604c70c519635468b3218a978408690a721c21c410ba1aab889e8a62acad8558cf2549484f45d0d614e438ab2b619e4ab3218a6cc358110ba1a2349710a656c3453d0cf25494aba246588358358d51922553d0cb2c43145690e63862a5ed58e91ae2fc7330e58c2f4648c51ae27c6a8cf12317a54cd128cb5))
(br 99
(br 84
(k 7 17 0x3545087711e11e4989f0d74bc4dccf17a27a2cca692f32c1626a8e9142384354cb0e933c32cbd1aed586597e29ea38c514a2e8478c514aa688d0cb27c344718cb4bc5247d0771965686597a1d2678658bd1aa3a4438c91a23846b87499e3686597ec38659ce18a27a6a8c91c232c738d70b934557)
(br 54
(k 8 21 0xe31c235c1a4d50e933c5e89592525e658439ce19648c5e9291723a4648e318a25e688e10e933c3145e8d11564dc6a8e92be3843a4cf12423cd71ced585b8bd172314748e319235c688e10e933c4f4e732c3793d35a0debf89193e0dea6873b7e196d78a79370bc27d8f07e1aa28465a5e1965e86a8d723c3a4cf73c32c6a89f1ae1c628465a5e1ae324688de39c32cbd0e933c490b11aa4a4598b918a25e718e910e3249b8d11c235c3a4cf1ce15b0e17a344708d719635417c479670cb1a29799d0c94f4504689255fc4f49f1671ae39d6d09527aa786597ad58ac93d31e53c5886b8d527aaf868a5ebd8c799d12a31eb68ad29e4f438c68a5e2565355f17ac08cf0d53a453c9e97f12b1aaaf84f98f0de1785687e1ae3548f0cb4bc32cbd19e1aa74b0eab8bf)
(k 9 21 0xba23453c628de1c63555f09b91e48d8f0d518a978ad08f29a2b49796d06895a17c23c979255349eb020d723c23daf1411c2af96d0d725e3458f6941a29787e0bea7829cad25e1d2be84a91a534b6897a9e0be18a4789791a25e1fb9229a29aaf97f05691ece87091a5b49e897a9ec0aea14a3146f0d508f4bc628a50a725e568658d72be39ca3b7e08f4bdaf0ad0fc5ccaf85f1ce32c53afe12a4bd4f0c514a37b562d8688a527c32cbf0cb2f44947499e29a1ae9794f14a4386f01a4f42549f17f23c4f57d12f63c3a49ea9e2e83b8e75b453c4f92f18a2548d0931f451c3e86aabe13e39d3d29e19631471a5e29a4f49b88f0cb4bc2cca98e3246c786a97f5b41f54f03453c4f8508cb18a9783e8be26e35c988e10fa47892d58e79371ce51c3554f0e727c53c9e84991e1ce4f81a1963252f61c53446871a5e57c4bd4f12b0d74bca7a7aab86595a1965e8bf19e04da5e4787d0be4dc6b9471ce1372b450c5fd3713b4bc8f1375b47381a08f63c2b43e8ab1247385f0bc39c70a9e0e31ae32d2f0e753c3e95f1bc4bc4385d11a1ae3783f35e1c6c796d0b11ae4bc9591e26e4957f0e71c63a54f55c39c9f12f2fc5e8cf16cb5)))
(br 171
(k 7 17 0x39c494c51aa344658d72e4bd344708bf0b7314648e71960b6344d50cf17a344628d51ce32ca91aeba8568b717e2546b8e718a354d91351aa1aa688bf19626a6b84a89194a2f4cf0cf17e35c4a8e718a354d90c919607a6b8bf1a233c5e81916c0d0748e71aa344978e319232c6b8bf634610e117e2466b8c919639c6a85b8d531468a8a19e344568e914e354738cb1ae5a8918e91c2314718c90c92f4738d51963446d)
(br 183
(k 6 11 0x4946a8a92dccb09b926688bd0e927c718e717e0d11d291895a8e1d25286592a39ccf1920a33144a8b3b065cc719532862ccd7)
(br 195
(k 9 22 0x2b452a4a2fc5e8c51ce35c3846a8c51c61626b8c91a219e32c948e31ae324688928cb1253544c4c505d344648569ae1e99902619608e5e8929ce29c5b8e31c235c354c519206b1a1963446a8b71c63846b8c90ab314cb17a39c978d525624a629291c62466b8c91a2a299969435c718e119e324688bd5745f8c217a24a6a8d117e384648c514f1ce4dccf0bf1ae3549292b192314688678e11a23546b8c918aba8ba8d51c6324688c51aed299912f1c212a6a8e30cf344648919ae3158d064730bd19e344718e11923146b8648a11963446789317a308658cf17a38c708c918a19e6b8e619e7389797e5a832ccf17e29c738d512335ca30e90bd32c5b8d515a1c2928bf1ce3146b832ccf12535433cd11ce2fc718e1192314292919ae25e14e5e8e11a238c648d718a13e6a8923983d0cb1662e495937097a4a6a8e31c232468837877314738479ae19635cb38508e92769b8951ce6787397e3685686797a2dc648c514e35c6a8e728c0705e92b32c708e31a2324628d70e90cf32c9286794a4bc568a396e39c4bcd518a19e6b8921c61963a4cf15a344648d70493546105e8d51c6344648c51ae39b1a1c63546b86599e16e4382494e27c4ace70cb0cb33c4bcd51923147389a9aee78688d71c6384af92f19231417cd51ccb50d50c51aa324658d14bc5385b8be1bc4f86597a39c4949b9ae1963a47399e3686586796e29c6b8d51ce518978cb2fc37)
(k 8 16 0x29c928bf1ce35c6a8738bd1aa1aa688bf19235c730d53141a26a8bd14a39c538c517e6792f0ad32c5e8c91a2314738bf63419e928d518a39c568bf5d46b95217a38c708d71251c2678c90d53445f8c236428e6788f14e31433cd71491a26a86b9ce1a211e6a89f19229c628e71aebd85b8cb17a314738d719ea58bf2d424616e658c51ce3246884bc871d26ab5618a3542dccb17a39c39ccf1923457b17b2fe314679ae1964ac6a8c51c63845e8c91a2b184acd517a24a628e119234467a962fc6d))))))))))))
(br 177
(br 60
(k 8 21 0x24a314718c912a4d5254bc9e89492518a6a82dd3735c738c70d51c6324708cb1ce18e6baae1ce5f8cf1a21923445e8d51493141ce658d118a2f4344d536e1e8738629ae2fc648d11492826a8da081314708c91a22f4738cb1aaba8cf18ea58678679a24bc5b8ad13725e5f8e724a24a6b81298a0c433c688c513724a2b4919ae325750d70d7314688cf17e384648da355390958d5049a826294917a4c49a8e317e1aa2fcc918ea58e11a233cabb1a748bf1620bd4d4cb1c22dc978ad13539c718d124a3244aca49aa26a6286a92f17a2fc2e45299e3247185e9c234462b1a31c2fc6592f17a3545b92518a39c638da35d330e11b223c38c648e12dc6589292f0bd125315291d26a8e705e9d232ccf0ad2fc6b8d118ea28ed)
(br 51
(k 8 25 0x18a1b24f53125638c70838cc52dc1c65b8e913e928314b73242f4688ae94d314a49410c51454bd2504dabe65d3d3548725e5049893d26a27c558b713749450c989a248c5c8e31c22c4748c937c768629ce31c26455d2324a2ca494639434bc4bc5f13b2a650c9793737c769ae1aa2564f86f11e1ce324df24a2dc768d712b48c6386a8a126a2724a44d8e12864d53d15a3a46397a658688e92461ac478b91234ac768a39231ce4ac589962466b8e133c33c769371be39cbf)
(br 33
(br 162
(k 9 27 0x27c9a8cf24638c648ed18a10e708d10cb13e324768c51c21963a4cf1a213516c29cbd18a3b451ccf3640d13516a16c33cbd16e15a9289298a3b5750b139c48cd705e8c22dc6b87499e49423cc51da1c22dc628ed1aa1d25e8d11b43649b92f1aa2dc718c91a2314768d72a433ce71244bc5e8c918a29c688d50cf35ca30bd06133c768b69aa38c708c90e324a6285e8e112533c748d518a196718c91b42526a8b71ce384768e318a3246b9520c22566a8ed18a1aa738e112335c32c7499e12b33c6a8ed1923145e8e71b40d0a925e17a6a8e11c6314648d71daba8738c519235c6a9463444f0d92fc354959231d21aa979371ce4d4708ed1c635c32c74925262678ac8e13146486586597a3b421c9b99e3847187198a1da648919ae09f4945b9371ce4d4768e318a3846b89b99e3255d0ed1c63149a8d70e933c648c20f8bf0a90bd1b44bd252464dc354e70c23b4628659c6196708769922466b82a4e919649432c749351b4cf0cb0cf2f4748659c2314958d708d25e6a8c912432c538ed1c231448cd7192354a317e1b8d161c32c748979aa59ca992b1c23b44944bcd5314314e31922fc6b8d15bc27c32ccf16e4bc33cbd14e3141066a8c51ae19667af617a2dc6b8cf196278ed0d124a32c6a8c516e1a23152f12319e6b8678bd192494718cb1a225e628a70333557b07099e35c568a71aa32c6889e3b46107198a35c688d5196518679ce25e3246b8ed19e384658d11b4364bf0bf125354628c916e38c768e11ce344658d72a433c5e8949ae3145f8e125e324688cb16d570c52f49e8a72524ac648cb1c62cc768e11d22b4588d51ae2fc6130e09417a192628cf28c6b8bf1aa1543d1a21240a32f4c516639c708e31d23b49e93126a4946a8cf19635c5f8d11b448c6492f2562fc6b8d51a217a629526f8c7)
(br 156
(k 8 15 0x688d71c2324628d52dc5e8a718a3547396a2fc4f45f8e71aa25e6b8cf244768310e117a16e628c917e344678ed1aa368628bd0c52866b8e71a23b45f8cf1923556f00e26a6946589286d35c2f49892533c494c51aa1727386797e16e24a6b8cf19616e628d51ce2fcb51daaba462f4a192526e4bc648d71aa19217a308ed314678c789f19955c48db518a4f4d10c517a32c3445e99233c6b8bf0bd1da14e658a39a239c5f8cf1ae518d50c49a92b1a22ca4a4bd166314748aa3b4b49cf34a6f4492f4628d11d24dc9892926a49439cbf1da35c678d51b4df)
(br 165
(k 7 21 0xe34bc23cd70cb1bc32c5f14e27c738ed17e1c2354648cb17a3b432ce709f3445f89e13d3545e8c918a3b448ce717e10e2fcd112535d870bf1ce3446a86a98a3b435471935246384628c917e344768da25e314d70959aa1666b89f17a39c768bf2d4cb26a38c4f9672a64ec9b92318a324769310ed35c708d117ec68738d50d73147089f246324688ed17ebaade1da324b98e729a4f45e8538e70ee659351a24c46a8d717e6f8cf)
(k 9 27 0x9892b28e4a49a92f27648c314a11312f435ccb12b29a4a44f5491232544bd310cf1929284ad4917a43868a6ab39592924942f5792ca4a435d2f1da26e1ecc50cb256354928c94f5c313b12a12a24a9d926594508cb256276b392f17a1a23246b90ed28688d519235c768c50d51da2dc950d119235c87604491623a44dc5586a92625e1f98f246256b9891a7626250848c62a765cc4a49593112aa4868942e189892924a48c3446aa76256b9868942d58b29290c91a2a48689234ec9ab322525e8538d732c5516719e3546b8d11922c4748da24a1669b92f2564d49198f12b5cc48c62a7626a5e8a11471ae6586b8d519233c35ccb0c91aa33c6b86b996d586b8d126233c648d526acc89e8d119e35c6a8c96043112324a33c688c91aa35ca90c512332c689311923546796a246344678e91ae354648da519beae8314b715a11e6a8a71da10e6786a86aa5e3545528e53c4f8872d4538c50552f47684399e1aa24a2526a9523145389497a196678ed6941e98d07c4884a4d515a4945285ea6a10e678c51da0384f4bd1922526a86c96e276678718cf1c228c748c928e92859cb719238c709411aa4d4c51daae89292b19e6b86b8718d71623a4568d513163cb70d721ca78a701f27c7686599e16e35463cd71da1966789237cb78c2c385684f9aa1966789a85b98a2f44f8a799e1b81b94e3b44dcd76dc324b384f19e5bcaf94726e5f8c7071a5e18e5e89b9250b64c4d517e1253146389b8d13545f9be32c7689292318e6b86c89e9be32c7485b14667aae12332c628d719e2fce7))))
(k 9 27 0x62ccb14e4c4d51d22f45c8e31c21aa648978872aa628378cb13223cd71ce37c688658e910e4f4cf0d92fc24a32c6893716e314738950df35c4946599ecc8e91991ae97a4638c689351c232c738b11d235c678628cf1962dc6a8e70cb2c4748679ae5a837cc51ae32d2f0d51ae39c494cf0e92f432d2f15a5485b12eba86f97e08f35c9b94f13e2f432ccf1ce18e32d2f17ed28628658d51f423c8d14f2b44f862a5e4f4364bd0cb33c5fad26c55713d1ce31c2d5251aa18e6b8e317e384748c912b33c2845e9a2ae8948a389719e658bf26e2dc718e70cf091a56af96f25e6b8e119224a23cc51aa12a314688e92624a4928bf26a27c598cf1ae3542546489f1ae4d4678bf1aa1424ec21cbd3442fcb318417a6293d16638c5f8989a233c6a8e90c535c910cf1c63449892f1664f44f92524628ea9871a56196948678d517e35c2845e9a2d88344c919633c598d51aecf83b92525e534d08d1b6a59ca989193e1422f5791252cc95874a521d25886892b4f59909f17a354678e30bd344919295ec4f4678d517e35c2f4509a2ae86498a5a9be9c81be4a97232c5892f13d19e5e8ad16624a7486f9921925f8a716e1be738e30991962dca08df1666b832ccf16e2b42dd2517e39cd918e34626c39c43856a5e5e89e9252cc588e918e6a85e86128238c649311b2384638e711e10e6a98a345450aea4625e6a9671d254c6f92b123256678748cb2e4316659ce2cc32ce10e12fc4bcb3931314718c712b0933145e8c717e648d70d517e31c9a8cf345330cb0538d5286554cb2f4738b709e99639cdf26a2e44a4c91d22cc2dce31c22fc6b8c70284bd37c35ca525223c5994f14e31c958d51923847398a17e14737cbd1d2354d119ea58ed))))
(br 186
(br 60
(k 8 27 0x979431bc38d351430d72cc5b93549432d5f0b71ae39ca7067a865b49495f26a14e2dc7392a26a2dc7193e2f4990a796e534c514d24a2f4e15bc5bcd10e91ae39d2f2464ac738cf18e4d8a18e2286325a50cf65c31d892d617e2dc738c749435c54ccd0fa5ad6d14357c33d350cf1ce35c748bd0952525349a89aa4a1d2a085f8cb1c64f8bd334990e71ae31c6594e2a4494668e731448c5e92518e35c628cf17e39c658de24a32ce11a2ab848d251d2141314a192326e4c4948b135c718e11ce2560ee39ccd10e2dccb1551c6384bd0e12fc6389e8c70cb4d4d50c734467a9605198a48c1fd472526b93d1722c44f9352563242b4e30c93a4334e113d32c32c718c52f45f8cf0bf34413e2f4cd39c6aa721d20cb2645c8a79d2679290cf4ac9792517e35c718568cf1ce2f4d90d919e7085288d16e648708e316e3345694d1ce6285e8628fa53cd51a2a28ed)
(br 42
(br 118
(k 0 0 0x0)
(br 156
(k 6 18 0x1c22cc9a8b91622fc6492b0c938c688649d22566585b55d48ccb15a2cca1955262364628d11c64d4bd0b51962e446925256678558ae8cd16218aa688d2dc9589ba5e264598cb35c27c4f4cf166738d5)
(br 165
(k 7 23 0x1c69e9352924a49d8a28a72f4a193124a4dc7092f16e3242f47098e14f1be9592339c31ce912335c4f46387397a37cd50ad8e34ac1aa4389f2cc50cbd12b2be2cc354bd09527a9a89a895912b68738d71bc4a49aa4a1c62f5431fc5b8e13342f46a8e919268837c94889152928d10df39c6a8e1192628cf)
(br 162
(k 6 11 0xc50c53842fccb0bd12b314649be3a4738919ae9a8d71962fc4f5431c22f47492b33c17a1f52926a2246f8c51d26a8d1)
(br 171
(k 7 21 0x31c678e319232c32c4d4d51d23244d54f0c9494cb1d2354a78d91925ac9293526c39c6c8e219e31c6b8e750c32c749523e86a8d719639ca70e91b22b45e8e31ce32c6b9320b933c4ace709f354978bd1d238c6585b8d5324b50478b735c6486797e1d25e8e7196378738bd25632c5f84f9923a42f4d537c4bc6785e9be2a4e10e3192364668e71c2354c50e91aa33cd1)
(k 9 25 0x12b1c63142c45e9ce2fc6b8658e32e4524c919e3a4708568c514e6a8718b925617a738a717e35c928cf0df324748568a71d26a85e8e31ce354c51c2d586796724a39c3a55f29a1c29e9290d71ce59c67a6e2862f5350c551c3155306297a978708e319e3a4648d748c37c2f4cb27a4bcbc8979aa2fc928c91ae33d2b64c39c528a799238429cd518a19638c629432f438cad19e2fc2c46b892996324708cf1ce3f86f8d718a97871892a463a4648c51aa29c709222622f42f94124a24a9788f0a74f439c7d0e72b43146f12f1ce3549f17e11a679521922f4628e907d354538e125d7b0e71232f4628629ae2dc928659722fc678a48c527a2e4e31d2324708568a718a6ab0e25e0b33a46b8bf19e2b49b8e749416e3a4cd17aa08668e719e282748bf1c635c649321ce35c6a94e0d71962f44f8e316624aa787394e6692b0b73246f16a2624bce118ab48534948d71ce4c8738c911a928b6a9e1ce354a70d714e32c4a89f2dc35c678b317e38d350a717a1c6a086ba56af8a08949315b49a8b70c919638c738bd2642f4958b329c324264b72862344d4950b727c27cb34945b1250fe4a49798a12f4d4a08a09361669289d9491ce2f5430bd57c39ca716e24a6292e26e4945e9c211a1924a8b30e718c4f8738e91aab684d8e71c439cbd0a7196524748d712a27cb70d719e2cc5f8e34d4494e105ba4a6296ab782fd6f11a33c648d53442c52315a2cca19492824d4989372524946b9be2567386597a1ae9785a97e35435c738cf0bd3545b99a13137ce30bd3a464853d311aa33c524bd192688679c20d737c648d51ce2f44ad5912a16e669313155d))))))
(br 108
(k 8 20 0x64a4a24a6b8bd1aa33c5f8e709798a26e6b94d1aa33c5f8e770c4945e8629ae354678bf1cec986b94319e39c2b4a096e17a9a85b94e34423c5e95f31470b0e3b415a928d719e2fc738d517a3b4250a1a4a33c5f8e707d3544d4bd1da2482f4cf24a146628a515a3547384a92f16e26a628af9ae39c6a8ad06411a678b715a3146a8e70c417a67925125314568d51ce16e978923b43b4bf55c3143e8ad12f1963548d1352be4d8528a72dca185e8d72642b473a4a19e708224c50cf49433c73a8614e3156b0e753ca084c94f18a50c8d0e716e4d8918bd18a53d5f09919e9a8679c20cabe37a6a624a1862b7e1ce33c5316e26aca8452f22864c8948c55ac2b4c496d172a08678e74942f4a70cf384491da3454505692e18a5b93d2be18a6b8bd13e29e6792f1aa39c4bcbf1da17a4949e93715a4bc18a9296e33c6b8d51ce25e5f8ed70c25c5e93d29a4dc5692f16e33c6b8d51ce25e5f8ed64d39)
(k 9 30 0x5093e554a28958bd3544c8ab14a494589311d22e45693725e2dc5f8e71ae1ae2f4c51451967182b545384314c90d517e6886b92317a2e66a8cb14e3a47192513250c6486a9a2384c70bd12326a5c8e11a2678ed0b917a17331c919ce12a6a8e925e38c4acbf0ae9be628224c535c574958bd33c254469921667085689317a688344bd1624dc978b717e294569250d133c4acd718a196718e11923553903ea6a2864686493212a5387393615a6885696e494628e155c2dc738c70a493532cb11921ae718254cb2f47484d95f1be4bc629aa1d25f8948c50a7354ab89897a688648c538467a963b431037ce71664d4a198e4bc354c524a26e5b8b924638c16218e39d5d2824952b1aa2f4cb0b935c7685097e3842e45899e17e524449a23a4254c90bf1ce3a4628c91c61922f4cb1ae17a314d50cf1be3846a8d71963244f1da345450c70c5354658b70d748c748629a21aa344bd0c738c31c6a9921c62f4988e71323a44acb915a35c6a8d11926f8748d12fc3145f9c23b467a961e8286679291c64bc9289299231421ce11d20a72f4cb514cf83b4cb17a35c648cf57417aa29aa0d7314768e91ce48c5f8439c232c5e8c919e355390931292f4d10c91d224a6b8e30c93445f8cb1ce1ae918bd12b17a6a8cf52cb5))))
(br 60
(br 118
(k 0 0 0x0)
(br 204
(br 102
(k 9 24 0x14953c5e467a560de29cb30739962dd410e35ac2529a89aa8e256ada4a1aa5e85e9c22da1aa32d350cb29c2cc9aa4a0ab29c32d410b3495430cb1d224a598e726a33c9b0cf1964d4b713124a70aae1252ae5b98a25639c4c8cb50439d3150c196a08fa29acb84d8a51aa654b2b1212a2e48d14112f4c494abe1969a86b96e5b44ac9493116ea78535552926146aaf21ce256568b729c2cc2cd491ce4d43546b9532dc95a4a0b22045e9c209912a5e4388389311f42045e8b311e254550b9235432da286a78234cb29c33c4c8a71ce4d87392f1aa38d350d71d25b8738d50e21265988d26a1d2354a996e92892898a9a7081a12326e4ad2516d24a4c54f0d54d453c9b86595b26e4cad629a32d41098932196a09251ce33d4312326a2f45995357c1ce6594e262494e11232525bb2616e53c35d371664ac718e71c2628a694114e53c355250d51969a89193103f53c928e719ea184c8cb38429c568cb26a5b85b98aabade17a14ea199511a29e29c9b0bd5ac5b8678e32529a8658b715aa0895874aa64d5250d716e628629c29c8d1)
(k 9 23 0x26e3146b8e7196384678ab9aa1284946a93725e2fc73aae1aa3a4bd18a2a8d101ad29bd0da634314d54bc9b9291ae48c748bd26231c7186a8c73258d1c22fc0d04bca49aa31c708c90738fe62b1a1f45f8bd094688ea8ea8b3354648bf1c635c628e117a3444ac2cc069aa2f4708c917e1aa628d118e1ce24a2b4d51a235c62b6217a2566a86a9ae344628c764dbd15428e6a8c517a4c4948c917e344638629ae368cf52c12a524bd1ae1492b4a687d2524d45e98a384648bf14f282678679a22ca38c4a89f1664bc9e8e71d22f4658b91c24d4688cf17e3246d1aa9c816632c5e8b719231432c5653539c748c71a214a5f8748bd33c0d1aec69d51251291966a8b90a9246314638bd39c5f8e91b23446b82f4e91963444699e1283546486597a2fc718c70e933c31c678a72dc2b46a9a235c2dc6a98a12b4a14b19626a5e8cf0cb48c718c91a21b25f8659ce3146bbaa17a3543a52517e292738e309b3246b86a9a231c14a678d50d5344538bd1ce35d6f0d53141d2678949aa29c2f4e716e35c628c764c33c688e71ae3146aa72de867867a7a5544f52f2521aa9285e9ce2fc718c709517a648568d53446b86a98ad28aa0bd19e6593125238c648a71a231c3247198a2fc314659ce35c6d0bd38533))
(br 162
(k 6 23 0x388d52f54916e4dc738b92ce33495865a6a3a43352926219a648bf1ae38c708c70528bd19a748cb33c3542dce318e3242dc669c2628d1)
(br 153
(k 7 18 0x2f44accb1544f4d52521d21962a8e31c2325250a515a5f84d4d52522dc5f85299e368c56c419657d2b33659c4aca3a6a54c918c517e7386381e9293545f81e99e0d50f4e717a09419e528c515a31c4a43144b3544f46a9ce2f46d6042345e84accb4f4568b71aa196928c717e196354e70b29aa62b4aa49969a8b12a62e4918e91c64c4948c918a31c6886897e3843a45e99ec68d7)
(br 210
(k 6 15 0x31c9a8af9ae3147384c9aa1285b89f1963a46a8aa034314738d719e3686291e1ae39ca7a4a1963152f17e63557)
(br 165
(k 7 18 0xa793725e3546292919231c718e10f42fcd16f45e82512518a324494629aa2fc6886a8c51c22fc688c919c638da0d518e31432ce717e17e688638b335c39c6b8e125e3146a946129b10599aa3145e93125231c31cc90bd38c314e11a21a25f87a18a39c5e92917e31c2c4d71b44bc6a8e71c64dc9892918a3246389192b0be6b8629c23445f81ac686a86a9ce2f4948c917e3a4718e11b1314354d71a22a8cf)
(br 102
(br 104
(k 0 0 0x0)
(br 216
(k 8 18 0x1ae39c678a750c9a832d350bd0f62ac678e750c1f065a6a1ae2fc73a8615a5387a2be1ae1c5430fa1ce538658d5234490fe4bc5394d0c61c4aaabe2524685f8b314e9a873a9e49439c678a71aea1baa1d232ca793514e27c4a96e16e628658bd38426c9892f11a2822cc5e97950c948979295ac50d4f0e72a64ad251291434945389f29e4bc4a96e19639c5fa6a16e628a6925385b714f09eabe29c9287a14a554928e750c32d351c226a50c389250ad1d24d8989c2248a08990bd1664ac3aa86286bc832d355ac26ca724a17a70835465a6a49433c718bd136a18679c2158468958e350cc48738cf4d4708aa97a1e85394124a524959530a71ae33c73a8628226c46abe17a708aaea8c51291963147496e12923432d3513657c5b96b08114a2b43e83093e1d2379350cb102928929662f5410810bf18c27cb711a4d45e93216e6285f88f3842dca75ed57)
(k 9 16 0x26c4bc8d12550c4d4991351aeaf8a71252822641dc7393629c26a6591a188929c29294925e4a44f8a72622549a96e0de26a4c89293617a3e8a70cb2344d4979232625b8e107c5b49287392550c21c738d757c26e47a9e1d25b85e8b729c494e112416e9292f315814d4929891325b44a4b5abe29c4d43a44c93629c32c8d12457c35465a6a2929287394f14e495430c4494e115f24a1aa32d350cf26a39c6a92550c68ce11b44ecaf86a8cb4d456c678bd50c50ca793511a26a33c5f8d750427c648b349453af611e32ce114f1364d45544d93550432ca709549432ce10c58d12515a4d46596e1c239cc555c29e50cb588d09b26aa086594e166928659c21aa4d44c8749361324686594e286928929c208d2641f45e8b35042656b0cb29c50d251253842b09b0e2234264bc92550c5ad5f14e24a7087ac08b70b7315577540cf1ce3554309b5b432d350e719e2f47113524a1324d85e8fa29c1f14326a1c453c7d14e17a4ac9a96b29e1ce5389a94f0e729c6d1fc4ad251241ce6591a24a708748cb2a62b4a789914e27c4a9352dc4bcc5605bd)))
(k 5 13 0x25e628b71ce35ca518a39c6a8bd6042ac658c91c2478da33c5f8553aa63557))))))))
(k 9 26 0x15921c919372564bc5c8d51da314708738d51da5885897e11a648e90e719e3446a8ed18a38435c738ed2c43b4bf149324748621ce33c6a8d11da314708c90cb1ce35c4c8ed2c43b46497e3a4490cb24a2dc748c907d26a6a8c51c2344768aa13b1ce9e88f12627c508498a117a9786491226432c708e71ae4dc978d121c2f4738cf172264768c9254354738d72c4384bf1d25a89192924a26a4dc9189f286359472564c432c6485e9c635c9b9471a233c7390e1be35c6c8e719e344768d51921929492a1ae354738ed12333ca30919be38c6b8e719233c769621c234438cd91aa32476a5e37d4724a4dc568d929e2ac978919c639c708ed12f24a6a86aa5226a5e87099e34464a7a19637c7397e1aa74aba1c6384648cb07493e6a8a392f49431caf98a1963848f15f26e50c5b9ae3b448c6593b1d2678658e12fc73aae1d229c648bd17e18e718b71da3142cce70ed2463445e8c917e6f8928bf3842be918d51be6b84ad472462562cce71da25648c6a98e07f57c505592f4cb19ea584f49299659ca98b726a4c433ce919239c9493725e1926292b1da16e324658ed38c30a9492b26e37c918cf3844ac6497e2562b4bb8b32ce57cd70bd13b5cc5992b26e4bc928c535433c5892b18a39c718c90c93a43549195a18a2647397a3b47085e8cb0b33546b8b913233c718bf1da3242e4e91c21e86a8cb16235c5b89917238c5f8ed1923a4738cf1c23686b8358e232c768b71c6324678e718a384b531c68a8a13518a6a86396e324324d11422f4768bf1d21aa2f45f8ed364256524d518a738e105ea6a494af8af94f39c11a9d9aa2dc7088f17e6585c8e91963445f99e35d33)))))))))))
(br 115
(br 109
(k 7 28 0x558f63996e2cc6a8a72666986d0f22145c80fe17cd517a4a42dca134d230bd5444e84ca5a2942dca91465149b8ad1624ac6282824e98a284548a515a234928891626f8548892562c44a8e331c7685682a4ad0da14e518c72f448c950df3144a4b31722c4e5)
(br 99
(k 7 18 0x7685e9be1069494d05454d3b45e98616e4a54b1252529989da822ccb113316e2c4a91294e40a22fc9112b3b453cc51ca27e668629526581222f46b166a58a914259c284a327a3145f9c612d2c45a93f49c53c8713e4a49e9311522c4cb0a138c9d9672b629e9985497e748e1)
(br 114
(k 6 21 0x1250c1314234a927e2d56f2be5149289d13924a4c94f24e0599322a52727e2f86097e6589198626e24e50c992764ac918bd17e948628c32525c8a104dd4b286548c51862464c8e12564ec509be127264cf0e113b4a4b1)
(br 111
(k 7 24 0x5989910e284bd2660bd14b284a092a2949eaba2965689f2562d24a89114a2ac94a6230c568a1136494659532c42f53504ed3d1464ccaea6254c948cb2a448c28459a56162255352a24e4549332e4a486582cccf48ce11472ba33cb50959721722c4b319e2b44c8a115260c9e8e117a938659231c25f80de56529296438a11291422a53d17e628e9)
(br 105
(k 8 19 0x1394a52516e52c65aa65a8a515225a7184cce94dd230af8a91491662344f94b54c6796a938999274d4077166a58cb1d2939670468439325989515a2a4658e916733d230951664b4549294f4b914307952c6589527a7689e89e90a29454c9e9351641129e93e0d63e813e4f5351744f4ed1dc5684f84989f1063f8af87d15a9985393d2ba20ca51324a89e8ad5244cc7693d24e5bc5bc6f13e5498218213e2547688d1429a8ab1c666848ca926215e2a5332a229e9292905490e2622cea892d282246c88c1254305591d233c66a6a6a84dc9c83f86b8e660848c329321823f8761231cc488952dc35c1fca11825584881e55f1fcad048a82494989aaae93304dc4919c4f4284568212a21041cc6115617c671122452509195a3349e856912a18a909492a20c48828e35a960fe4a942334b70d712a4ecc154cbd)
(k 9 30 0x992543549182f9322f250c6289b4ac9f09909b12b27cb14c43b45889f284284891752f43545ea7238c2745aa8a9fa4a13a9e86aa6a2862a91a194aa86593f3022885a89293e3c84e8e2184494b114213e48d612d219649c9993b18d4ac27d2529a3b4235350c22c457c795241494fd2b0c22849aab226a13e3c89d2d2155412ea2bc96832c95829d3b2562b6919330f64893e1c45093d13b3b5392e4584a08a127212d26d3f29e4cc9287712504da7ea09312f4938e313f32ce9334708a90ed06307d14e4a84f93214313e12a95ad22563c9551fc1fc1fd2b26e4585452b1912c45fa4e1434cc4dc93ada13c9a81bc4fa665552b14e54825c6b1461329e83c93d27c57493962769961da96876a4a35417d28c3a8b115b2a45393332c32c9f0ada7e49d490a313e51454a9a48ca889fa760a492a6a8a92b69a827d332a2162769671594f432d711565352b04ac4d50ccd4c44e4d70aaa7e4f4668266be9969a8c88a21945087925a3545f8d7314133334b89612a2574b48a91aa9a97a0a29ae5a457ca729a59cbd24660cbc85ea665942f5472b618c3b9491524acc302c8bd20c5682f4c30c3534919352542c59125a286284b38f20b29285d1351ac9c8618af96f24e4b4c893527229d510c36145799f30643876a9628c5f8c538c14e619d20da1d24f44e8ab162459531474ac22c9294527220c9585ca7e1b4498c31bc2245f1ae2dc56422d2b172314af13f2563b83f8b715eaf85c8c527c5f82c48317232c6b8ad07d2fca91312f4e1304948b3))))))
(br 113
(br 97
(k 7 19 0x4399219248d251d26393507098e9689517a2bca38d501bc6a906284bd13f4d4538b724a608c51ae13a49c18a4ea4a16e968e917a304e51da0ab4ec5b89d8952d49e8833b4284b12be4c42d48f49c55d6b127162a384a5272b24f441a6650c14b284a389daaa24e9897213a254428989ca172ac84e96223d5715e918e902ad7f2da394710be52451c439062b26b81c923254bd04195212a4084a84b2ac5c8b5354df)
(br 109
(k 6 18 0x4ec8329a2cc2bd2f18e276918468c72e448d311235040974ec3b9da2e4a511e27c2349795e29c9893f4b4729422ac31cc914f1b25f8d7)
(br 100
(k 7 21 0x4f9ca2f42d49d91a51c918ab35449d3d0b72744f86ca5e2767686c97a1222d44e98e32d251252fc3649284e8a517a4ec9188731c5f8d50871792a2989ca4485a4608d93544788b0b72d44e4e517e2f47692a2aa34c6c93924e4f46386397a08d1525389f394a107288527a6a84fa5e2846587b2e41aa699390cb3946c98a14d2627287298e2745b94117a26ce9)
(br 145
(k 9 25 0x155294871422fc2349f2e45489784b9d293813e2fd4314a2349297226cb50b52dcc728e2c4708929820358a506b27ccb25e49c32ca11325c8ab0494a189d51cb10d64c4748ad18e0ee538ab24e264bf1522d4df052898aee0874ec968af1422da5fa8e2ee3b8ab14e6f8b52ce3045b9a6172162294bf28a5045a9271827286f89d82653b0fe0f44890e2945a92f31cbd01427295112226c9917a9788f0d34949c8b71c26b8468698ab1ac27c27634c9b0e54c46b0b31a657a4a0d6584a085a89286fada5642f8cb1ad312240e51822dc6b52c39531524182a2859a761ca4483893b09d2245eab23c8262728e29e84ec4b95f286728ab0e515637c9f0f616ab38b32e41b45a94b0f22449995a14e1be4f95529e318a290623cb38bd25218237d3b0b349caf1221be5c85c89f24e564488ca1ca3c82e4df1ec394b70b915537cab0a495e2aa5052d091594d308b0578c110aa79271721fc4d96615c2f88f0aface5b8479561ca4f92e4a857872a6216a5c89b1224cd2f0529ca2e4e90e535cd50938e52564949d93121c524b289f0e5494608395392625b98f0d332c394bd1aa4d8a186a9a610e284c72ce528b393d1560ba6a89f0cb31cb91ae384c5)
(k 9 28 0x1ca2e4ab89110a93824a6c89f276a097a24e116529be099394c50c513b3946f89d922282494488225491721ecb283ba4a989552526a86397a08914e529b25a8172628a53944d8911510d6638c11963649702e4e53546f95e24e172728b51be3043941329e8e528a2dc16e72a622765ea82628938e512f2d4608df52c17a638df24427e2825e98e18e728c11da37ca50df2bc558d9284274e924a5a88d1724f44389b2664ec6589f162196728bd1564c4958af05385793b2622f4528da24e55836ad215eab8370294952243ca8a72827ce50e53a4568690e65a80a52ad27394b91224a4d505b85ba4a2865c843ace6a86f0f63a4568a125e6084c49da4e494509be3652d0938b724a6283152517a14aa298229c9a9c20df19b4c49f92d04c56d29297887282568728979be5084cabe5e8d501dca10c66f8ad27a50ca093f2dc37c951624ac6c8e117214327e2144f495364568bd296274968e11724bc6fa4a08d3944ec1044bc874c49692537c588585352b26c8b91c2a980a9906988a112a494df0634ec4d8b72f4a293f2722c4708b92563946ca8e04b420c318914c4890672844a92537c12c8d16e504bd1625149c8e11724fc958e52ac24a6c8811424aca892f2824c46398a6b825215e5c94914529e58c53c57a6650c588c12769293d0de4ad4713b49ca990e3945a86a9be27c304ed0a196b35476956125131296a394315f49cd51272d45892b27a14a7086a9822846b8e51be5b84b87f06589b06c9964b9394f43c8ba2543048d095354728659da35cc534c3949385690e2d421cc10494aa8910438b1a6a19d5524ebb850d352c4d914637c638732964b4578d7172568a513a2d52f13e2867484c4d71822042649d90e13b1426085698e5285293e6281322c4df2e4658d318a2bced0d3384bf)))))
(br 111
(br 101
(k 8 20 0x4383d8a504ea625a84384e9371ed271624888d1a651c47a9a4b56913a48cb12924f4498508b524e2fcaca6231cd113e33c728b98958a6a76126a992358448d5500a52b4dc1f86b12b4d4a784ad5f29e50a7a1ca4489995117a4ecaf93d0bd224a6a9219e6899214d2764f8d116656c4ad2304f992438998cf1a2bb8c728e1352c5312e42460b23944d92b0aeda86d052c6b1264f86f07d15d9f15305954589324a38813140948f6234a118a254bd35c4ac69846a763945a8b13b424c13e999314d44589b99e2cc54d2305f8871d4d11532f4e1)
(br 87
(br 103
(k 7 22 0x16721c9486893d48c5dc5494a21c1dc57039a4acbaae07755c5f0a50ca26d670832dd2f1232ce35826c554ad4bc4f4a51729b9c236c4a9271ca3542542e4e12ac25e569a612a5e8264d104c9729794d11226c9b923282648e9)
(k 9 27 0x1a66293b16226a34cb919230c524938c915924e5f9a203f17e1ac409533247284bd391594b4a0864a4a10a708ab12a689290e134c34c7097a1a64ec9493d12a6b8e918a4482d852454ca088f4b49e992628e515a2e49b8b11564e44a4d51a62f4324c30c90f63b4db1d23855b0b919230c4b45f9a206b4f42c4a10a11ca29d3912f4b44b5271522725c8ab0a117e24c419a212f2fc469c21ca9486897a34c314d71d2448a489b89a94e6d93918649c699290b93545f8e50bf3445e86198a35c748f61c21a25f8689ca17e6a8bd1da35c628db1350491022a9412da2241429a8fa23c4289e98a276b09590ada5a1ad491414e45f8524c51ca2c4b09352e46a85093b2827699230c748daa6827cc90c52fc5692916e3b417326e11250c9d29cc90fa1cc4a82a93526e508811562b4948ed24a6d8bd1c235c7494a1254bc4f8bd18a3b46b8d51b63a4b309c862a721ec6b0ee5c88f02b9727284f8e52844dd411522f49a992254538b315a2ac2c46488327a2acd512b1661f46288915a28492a522dc5f822ca09450e5545251662b4999c224a03e88128475072aa62889c9352824c89d172648a711e27c5049595625e5e85c94f3540bf15aa192f4b4ae94d29e564a08959a312f555390ea0e23953d384d10a11924bc588e530d230b91c22a29789f1ca4ec0e27087d12a20c948b324a2b422c9a8e54acb15f4952ac5484b10217e3d9aa1dc3955318f2cc9289f2e52324e34c5e8a116e17a4944a927252354509ae04f5232ac9591e49c3b84096e26c6982ad2735c53891a9e27c5849592338448c1564e5530895249a87d0aaaa691a8e28e21d4f1c25f8498b98e612d255750950ee9788712d1a6588a72f42fc48c5fab253cd5344618ed1d236d31))
(br 94
(k 7 19 0x6998a4d4949711662845292726229c15a25e12f2a6a895a4c48916e2645f4b334c9d8a135c2549799e1122d26b92329e21c9a8508b79221a6b79530da559611aa6b869ace15635d2f01d9ae438a74c451869a720a99ae08e43a621b54c4b0a964e5273442b66289c96129a5652314a4d4539920ee2345a8d51424dc5992325e4a461962131087524d115a56c9292914a48c9a89a95324a648a7166708e9)
(br 150
(k 9 29 0x14705fa622ac368812e25c8438b1a464f4b10b527c5485ca765049386998a4a430d491294d4d524a36c13e45829244a9a06a89320413a408de448448da30c5a97156c514ada46246548355894f45298a4d42565c94e1525f8b48c28b493ab98508850538fa21d3514aa683bab626a478bf36cc9020541132644b29370a89922849ba9a194c516a48c988a526a2a4948b115a5b8919312a636c4d94115a4bc9499e13610e05a89d26c46ad236c59cab4aca1a82282ac85247d0e66484ac891625047b0b29672e2b4b0a06296716250c698ab224b99a132a5c4a3ad25957726a09932449d3510e2ac4792b26291812a4c4a3a4e12a588559272625ca560ab59c4d94329c6da9a19249ccf04c52b2e4a489888749cd50870d5162988a181b4d513a9888d16a5c82d53124649c2a8fa26c2ac2ca558d23544992351c6d8c92fcd12b6294b91862ac5894929e50c9b89b26a4bc538ad262494948b70b9354678db0545232c26485c9aa5045b92510e26c679a22cc4acbf394093aa657cd14c49b8c514a354d717d13b2629595326e50c9989f13b4bc4ad3914a3945992924a2d42845c98a29a5dc3023025c8428fa314aca9aa483154d68430d7109954449541324ed008751ca686f22d2b0225472a6b49652524cca90399273949c96148c9a8515232ccbf13e4f413651c5b8b39532b52f08312f0b65c85c91226624cad95a23c87058d53346ac93d48c0ee0eea789b4bcb315529e0d6175772fe51c4bd292c69b99e166508b28aa89390a4485514d3944bc5dcac8872564f4e52c649d231752569885b4418b948cab96724e5a89793d33cd102664d8ab0892944182d8832e451db305d2cccf4bc10eaca4649c7292b4942a6689ae708e9)
(br 157
(k 8 22 0x988938afa62a094b3441224c4589a24d52514a16a5c8929a64dc599290db3142e4629552964c42d4d135402c4ab2c64cc59a62394b918a6aa4614234c6a94925e4a4638db30c4a45c93124e11a2e45589b05ca5e49c3a9422a4568b530c599253b421c23c274a736c36c812a60db4ad3514ebe96527a114499392924949993e14e6a8a90b939417d1b469151034b32a09121124284494213e2284e54d2a2a4819c5329416e23c4548c5fc30c8f24cc50b931c4dc2948914129c26e358d33145c87b18e97810229256c8b224c50a217c22ca509f1165c87715231c9a9361733363d8d32be52c1ed6914b4d4929da2561390de4f52b224af8d32962be3152526a4ccd132428468892a626b8e9)
(br 164
(k 9 23 0xb515216a5c93725e34c25e6994a27c4a45293136c3446996e0a397e35c938448d74949e85f9354acd12724a4728db1a65586882fce54ac9a95b2524941f4a90d12d44e9c227d511b609d315410f654c56cb90a24d46a8b497e2b6a683d9da2be6886294126a5346a8d15c44d4e1324384344d714a2b45a8b318e4a4728c51da2e46d82444f49f3145284f8ed2e418aa68ae18a5b9350a9a9a2dc7b1a20a72944e89a8f66d8a68a5384c928429a12756ca11ec25e3d9923946a98633c1a6284ed18633c988db0d73547285153527a4944d8a51aa21c4489a9b608b2243689b27a0ca1f88f1862724098a33cc90a119e34c6b9c22861566b8db1c23243245f9aa689261aa129354b919e3942b4db0c314a1865c8e51ae508988db34429a7688915f2e4539410af94e11c30ced2961f8870b9354224d1324324324db1da4c4728d12fc3446486494a2cc4bc9299e17e2ccb5384770bf16a2a4509251ae2dc36ced1ca1ca354c31291a6314b9027a504a68e65088f0d21f44c88736c282a69da3542b64498a6482e46aad25345a4db0a119252cb726235c699a21471471125494d2a2958c91262044c4979ca4945b89f14a34c6b8989a27085c82952f494518951662ac6d8ad16a49c7299e428e9)
(br 171
(k 9 26 0x106c289b4e4c914a629351564dc728b11da2b4988a198633c5f85f9aa35c1923153928618e4d94129a554478ab26a4f450d251ae6884589d26e344728d719249ce10c910e244a287d262234db0648e13446a92918636c5f85a98a18a172648919a230c344e10c51aa26a688b117e3846d96a1b63146a8649a2294344e11862d84f8c31aa4a4988b11c22944acc91b62fc610cf192294959291b6354618ed0d54c43b4bf18a19e70862a889186a9a21a2649311862fc344e10751c22cc5c8a52624a46a8c312a3b4324bf1b617262aa21b61b6648c51a219e7087097eba8aa0619726489e9a24c47085999e4a430cd518a1c25f8294c936c8b0d127231c529351c2272678d52624a46d8c51da0c536cbf2745049492f1623146a8929a23845f8cf1b67286a9ae3b8e9052d2f2d261856cb925e2c42c6629869193d12527a30c538ad504514a7a52256988e526a31c708d70394893243252304e992928ab1230ae7094d1ae6884f4a2992244959312723b49a92924a6d8b31d2508918918bf354294db0c526e48c5f99208635531010cdb32448cc519e2c4948629863541da588ad4c4284468ab1aa2945f9311546b82fc9795318e4952319e324b95444bc26618923324aa9272960aa0c749497933545411ae688678d12a2708a149449cc726e4d4958a714a4c4568ab17e1510bf584529254ac4c5353845985c92733c6b848cab17e6a92918a18a324c313119276814a9792924a509b64586a8c30cf2e410e6d8c5246294344b917e6493115635c344679c2186284549291b6324ed2742e448cc31b6344648a8931132564a095b2864dc978c93846b9ca3a485)
(k 9 27 0x8f1b4912b60a6a5e9b95b18a244db16a394538ad089282264559712664d49394d34449d2514a4a413e698e51a2708938429c24dc1c25f4d13946992518e4a452a460a31626893725248c69a6212934cb3048d792c26493d156494989291a65c86294130c6b85447b07b5041ed2905c85f30d3114a494599da3a44c4588429c21a26b8a51a62cc618b912339449ced1b63a40c72e4a894148c5485152f2ee56cdb123112708919ca3a41ec505353b4c90c90ed4bc4488f1ca33c4d8a39862fc988d50e534c395230ed2b4598d715324e4d44c89293d324678d31ae708275230b14c451cbb93324e584449c20b68b53853d26a494a194f0f64c44d8e605f24e6444f8771127091e1c2558989aa26251c97a9a17f49c708d535c35cc734474926b9830cc51233546d8ed127344286b4868a463546d88f1da648394b90d51b66292f1da3246892534c324bf0d335c4acb695516e27c9284399e394689c2095a5e4d414e919a231cc90639a29389a94a2829392f27a688d312748c4e93714a29cb71272ac588b515a3949482dca53140f620c6d92f2ce628c70918a3314978db1622d456a5617cc31661b60b1214929862cc529da35c344448394c9252528979667094224e26c36cbf1861a64cc1ecc918a768e519e18a9186195a2cc48c5f8b719e948d70ab15f1562652313e5345b8a69b635cd106494a53421ca399e394599c21ae6a9263a565))))))))
(br 118
(br 99
(k 7 17 0xc316e4b45a9294ac6681ae468a316a2fc934bc4ca56334b90cd50c658a9050ca31965f8690e62446b82b4d730c669a21262fc334b91492dc9885c8cd171204548ad49c588ab1864bce91331d2678e10564468aa20c5289b12e384154bf5d4d9)
(br 97
(k 6 14 0x2b52f1273a4988c90a12d4d30749a69693f08f0958c95347b14d2dc23c3da721445199a0709462f8b724a4c4e51426989b9d21d29992d1564a44e8b927e35c2dccd1ca528698e9266394cf)
(br 152
(k 9 24 0x26e6592b0653145589791e136748b293b324d30e94cc32465a524945f86999e36c5c8e11a230ab188f3061dca18b336c4d870585295376342e46f28a2a6929b62be519594b40eea685716614e4b4d126a4bd4b0189b65541426d92f4dc538b31362e49701b4a112e6d92d3140f292a824a425e9b99e3a41a449caf324658429690a107f25c28477604249271792449b82845992e294538558e94dc2443f8de4cd3b1670eea28cb135314d301412dc9b2aea98429062ad2d09f2cc5c87495e1925649c8aca5a9292f25219e659c2608254d335c1c29b8c109729425c9b1621c2a089124e4ac4a4ab0254ab25e2cc589270d226c9a87d4dd250ac8f24d4a98990fa4bc26d4114a3845c8b12564a4a11552d42e49c85a9962c4428991565f82dca28b512a2764a44aa4ab489a98214513692a8212f2dc1f525182aa99219e24c524ca9672ca4d45a89b9d2c6874aaa1d24a8648992aa2d45287492a2a850850a6e1c4210cb1d23786584c9354bc588478a73a43a4951435256934cd912919e0b752ca99431825845f9962e44ecd7162324e5)
(br 103
(k 7 18 0x2822a4e51921422e436c36d431d24f42e4732669b85c8e926c36d270999531d22ad451464ec9392e282649822fc2fc49c5f9720bf2b25444a8b91f45a9425840c132499192305250c949c2c8b91f42fc5526a2144a8b55a4559b21d20f22045f8a949c3b8e504bca52843a47724e36cc10c136424e609922d43049b9271cc4bc52a526986c97716e55ca89450d94f42a2a689ea826089ea6e59cac92517e708d7)
(br 96
(k 9 26 0x19a28aa08aa9451334ac6487127c2aaa78e927a50d3b25e0da5b8ab1393642e4e10d92b426a2bccd31429caf13a3349389727a4dce909493e28aa097220c5285c91a1724a474899284978ab16e1594d4d109a93b334c51611661061f454a7a26c0d25997115220c2049b5142dc6294a23c314578792e43a4853846ca5a028ca994555c57a524b42a65084f8598c6a096525aac89909d13e4a5391a26693b24e2ac54c4d8a53642845b8d9324514335392a26284f8b9aa61bca68578c510a324b293914d13628d2d1525b8ad0938ee2bc42956302949c2928929ca0d91bc0f27093e4ec508e51a2658978514ad0a50d912e3e8a70e25049ba5e2762b4ab4f4295610ab0ba1ac998cd2beaa85849b956132979421961562e8cd3145545493507f3149f09aa4e272504a715f554508450974dce934c29a9682cd2d0de20c469550a992f4b4a15144cc2cc2bd2d2ae5949c93d514b192f4dc25aa28ab24412d23c4891a2b4558b71063141a4294791d224a25c5b85e0741d29695919411a349222b44b5292853b0d10f2664c492d03bb329c84edad4a4cd08508d16211423d394ec9494d022942c297115269855897a5a2bc508aeaae4f4b384cd2d15712d2caa286e2bc9ca6e1420a55352d11c4b5292e4db)
(br 89
(k 7 23 0xf623c58a5e25e27c4a4ad0b14dc9919a24c51809114296a6e066649470a1294cd0a108e5f8570ce29c9a92f3a44e9d22443a52d0c92841bca527e4cc4c8a904f92e9c8bf15a2c49d92f4940ca4a4579a6214ab94d11e132978a910228c928c9314162699960b134cd71c2126324e5019c6f12532415c4097e29c47837a6e978b90cd1a62e47b0e119a26c5a8a11a610228cbf27c194488570ce4dc5c9266c8584cd0824bc56866a7a34cdb)
(br 82
(k 8 29 0x4a453426ea195954c26c249261445782bd93136ac9429493d3a43889d28a669412562c4558b525a2a425a668a724e4f43e8a11b24a4e11ca4bc568b909289ba4e4a4419b209f364e102a29dac2504a28a7aaa97850a4e4a4e52566580ca3b894937284b099a2745a8a91622e49792b24e394bf18a25213750c266515431b2285292b40f21322452f4dc4b5293141b24bc4f5292b54d0bf0990993152f05095a2bc96a5215a408910ad53454ac227a122569452525848513e12e2bc3789f1374f46299607950c9395629253ca194b27659ca69472a626e998194a895d29ea993d49c559d26980632856918a2544e8711625645b949334db)
(br 75
(k 9 29 0x2a64dce92562ae2924dce94a4cd17149c4e53b26a2c44e4db0e93845684f9b24bc72849c9795a28a748e5192364d312f31449cd70d924e3946999616254c51961334949451722b45a8b716258c9c9d232c9b92b0e91929992f24e1221265c9b209b9262b49e9352c653c998d9252a99c22ac728d1081162244688ad36c494d71a69f85040a15249caa65642744d89514294894a820532544d96e142499d215e4dcaf93525a5c8aa8c94ac4dc2fd2d1462dc49d390e92e49a894a562823252527c5884d88f1462dc939c21262dca4a766686698a4bc728cb0a10992762d48109316e264c91c24dc5249492b26e49c9a89492a1ecb912b24a4e4651566c8d112d2766d84e49499a394d70d90568d74a44a89f4bc7492d03c895244c50ad1d2315271ca0d949c3f92b2c4284c934d77010235c4c8b14e438925129284930b738424a4a4b08b5324494e11992525d45a8b924c9e870a727485c84b53727a26e929d22c49f00a6968f65c5391625053b3347286698a14235c9c8e91324bc6287d15a6d8d1196364264588db25a4a44a47f1924ccd3534102254c90d912f27c9d8144ad2e424c632664dc6489d0f65f92d1563a44bce51ae29223c4b44989906524a5cca685dc9b95f494498ee26c812c21722893d09f244e90911262e44ca722c42843287d26a7082dd534a429e408b14eccd18a34449424529129284688e918a2b4979b605895a3a4489534bc6c8658e90ca2541bc8f49c1273a4b120455835d2f14236c5589f1969492d1ca27a648c534d69)
(k 9 36 0x4f8932ca554579d226e9e9331372c20c8a6e74a5214f3a5334b44a5490ee29cab94311a49c9581f4e9324a08a309909f28e948e94e4cd16e2a4589351ae05ba72669b62b4978c51960b73349c93536432ce50122525431b256a4e32c2c450851cad244a5833a6e5852f1291225494504bd5349c9498726e998e91ca1d2668334e928e4a45594512259c979271b2968c934c0a989f0579621490fc47a664085894f1534cd370e62acd31ae3da4e4b45a8b918a36c688e12564943446b8cb39407d49c7b2564949a9b209d05252d4dca2942264a992604092d2e655c2b89b28447836a6e0eeb094513a2d4e927c95896972172588479b212670825447959494db06d1c25b99a1263649e8db0e612d1915cc5dd8127a58424c4a8da7489c93224a6d8b7334558e518a32c70a5214116e9497525a4ec13a0f6254a1136669451622d4e91254f4978669254d4998e11a6394c95342a60af3843ba4a50cb38a328e1921923d8b928a3849d9330da4e4324a3a4a7481ed531a22bca28b927a15e9c94929a5049a92516208f494932569b850c7b29c4b4b713b161102504a29d29499a49c4a49b8b28be1022fc282498b733455a4a2d40ee2b4bf0da2c44687b2e4709b216a658384d139433411e668ae59c4ac3352d1562849d9252dc9782d25099a4ec5fa6619c539b624a50c9b8e52564bc939ae34d3f)))))))))
(br 116
(br 99
(k 8 26 0x1326a8cb06794261824c388a79961964e8488a713e348658e69394711e2749296712d50d272b629c5994f28e9d9332aa0b6438a7a464bc3e8db2d426a19ea19422a45389724e04ea465a891aaa659721869883886a986554918872ac4fc6a8be8fa0fa4e8e52fc2549289f8968be25e368378990b929c9293a25a53d3504c94f13a9386f214728539aa2a84b5732d414e9684a52d2e2a78b50920a62d44c88b2443284583b893a9e2252d5342553512d54422c538b51b42d42d54f2142864d52d354264538b93947108b01b44506f15c4992222c22cb12744c89f96a14f2d4690991ccb701ac2f88f2549aa5a394c33242646a89d05093acc89127611c6584ccbf13f32c6a8c950c2d6494550cb24a319330fa0c65aa5a18127e4c4c914326450cd51c42866aabe27e1a4a984489d8c923c2452926213e65a9e0c90d65849894d53c94ab608aa196e668e1)
(br 95
(k 6 23 0xa486893e55ccd2ca2643453f292494cd0c69b859a5e0991a26693619a9996d1521592742a43b8a12944984dc41282a199e57c9a89995a4b47086899626e6d8d50b10cd27c2949a9523446d9a609b33c538b6935354e5)
(br 103
(k 8 18 0x9b8579ca1ca648324c126ea092307708ea3a8254c4952f06627c204a097b2ccab89707715c438ac82f4971020663784996721c114a113e2ce3245709955d6d56c4bca980d0c904ea08648ea35a15ea0ab22b2e385954109b26417aa0a4a2089b8a09325753b081192a2826caf1715144e8951664fc3a8a11c54314108106f0bd3243c9975040bc5708e4d8ad26e1ac324948a5057204772dccd0ad8975b42b6669421e42bc4c9451aaa195126a14a318c91525c826c9730c19a61d5b0ae2b4728568919624949a8e51dc0b9152a092d2048f13313623c224852e62c4b28a512d24c24caf354d3)
(br 114
(k 7 24 0x5a42544aa9a948e24fc4a4b52be648b913612e524478652965a94f2e613a9f99257c4fd3749c1372d43ca4e5154113529a9c93d05789f61c9694f4c41b449c990f625c49a4a25216a196a68b349cd103452526c578a51725092f1611921cc9689d9365e8ab0a72622624a8a916a2945e8ad1365a4c3246186608d5)
(k 9 23 0x48cb712724629c9795b34c14749cd31663646da5a1b20ad24e36cd31b23252d2544e82e4d92940a748d372722cc9f8cb1c23245a88528e023cb72d4d918636c5c8c949c344528db13e112294a734c34c9d49413d30cd913e0974c42acdb4945792d1a2384344c1196324bd1029ea4e51cd908f4cc978a91662f46895d29252c9f92304cc5a9412d613e91a4e30cd90d92444ea524b49a93113516a26a4c44592712326aa495a26a49d2d05795a4b41024b48f48ca913512d48c5d12726a3e95d0b136cd31231b627ca48a917a3449f9292ac649aa27e5144dcbd12317a2829f965524b3827cbd166ae92f09f97a26e21ca494d1662f49f13f15c97a621326883a8b74fc4b95d12a284498b532c4fcb329a384648bd292968d52a64e4aa82b60ea324529665540f25993e25c10227cb31922645ba5a2749b5ec4dc292598c916e54c508af0a516a2dc9f12e4dada09b966a693127a0246baa829e94f03296a5552d0b5294294c92cca2a92275270093185412a659a4e2645b92a0a527c0daa48a50be08727d5b26c658a096625427c5b85ba9e4c57b1aa9f82f9372ee2cc4e8c1345290658de2ac509430a09022624c89b94a4a4790a08ee32c479371a63841b24d8529963249483b92a5b9474fc27e32c9f2ce21ca395e1964b84089f8a3a8a3f84f88e28a20463037840aa6528e20b92b64f88f2ca25c9b09314a9483b9271125949499259808154c3b936a0825aa98a992e48c1946d272a096e1fc26c3f942142559310a9a5a4fce1079028569504890691024b8e114a4c5270b68564b493612e5baa61b491a820c954c4face4c4224e12ba5249ea8a15322428244a7e4f5372f44c45e8cb0872ccd1494cd)))))
(br 114
(br 99
(k 6 12 0x9b1ae1ae588bf1252e4132919861aa284678c33444a4509a21c446a722526794d0c30993452317e132478989aa648e1)
(br 90
(k 7 20 0x54a5224c4f8ad13b4bc2644d92d30c5e8b724a2fc30cc50d70508b91864952328c948ad12d09f284c529a2465b84391e2f45f9c215a16e929290d733cd11b60712e4588d70db24c17e589061e41265c95250c4c8a489390e689aa186354c909d28e4392d26e4a4378449264ec679921523245f88929424c649aa14a5085296e16e92823cb726c1f425e4490e26cbd0bd0bd264d7127344cb)
(br 81
(k 8 20 0xcb0d10929312529d8a55044c4cb1aa4d89b9250cf4ac9a8bd18a3546584694a96862a462ac3146a8d12e424c26d4927e4bc21d2d10a284e10d10d12524c45e8cf32c53cc52463845c992147524499233849a89b1426093f14a4dc9d8678e1182648a718a32c6a97e2521621325c8c12624bc25e508b90358da5685149b8b94bc6312f28a2f89c931292438a28b924c5144fc9357ce148ca086097e29c679ae272272918a505c9ae123384ad1a24982e43e92325e4dc358c55949f06b8852e42e493093165112978378ee304e114f3243249f03d87e62aae0c11f44492908548c5393d1924d44689515a1234fc3b929182272649a236c384d752413e3144d88d15a708d113f3246d8a52629686d97a33cc3)
(br 162
(br 54
(k 7 23 0x26c56891a4a15a5589912f2844e85694a21ce12762924f8b116e2e4504bd029a4da4a29c95a6250c4c9aa36c2f45b98a1b635c5f99e18264821cc394719e5ccb089932414d314379922b45089914a4c46a92f0a1296498b753c29c438cf4dc26e4c88715e2246bad619e928528d517a54d4132c618d1)
(br 45
(k 6 28 0x4c9c2246619610c355ca89c24b4a692f2764ac3152515618a5b95a1ec24c8f0e14a45989286b95a5c8bd17e2c4678619921432845e855487132584379491424c45387b324679961726a85292f1724d4948c318a6d8d1)
(br 36
(k 7 18 0x2fc678679863142463b899141304d519217e0919823155710e2cc5389f13a3b9c20e14a43843052330c5b8a51c29193b0f22043d8919326b8cf03c9825f86b9621562fcd50b3324931c22b49887b24e6b8b127632435cc124a33c5b8db2842a6708cf1422c448c569ae35448c709252e46287097e324af12918624a708d51925e8524bd2621ae19e9b88d14e52ca795517a528c917e4946a8b718a658d1)
(k 9 27 0x354b914b2f4588db19e286618619c23146884c4cb3243846d8d70a133c6a84499634432cc919c36c618cb1c234452cc90b91b633c628c31c234464b325740695e0bd1cc618af17211a3486ba461b648cab1231c42e481112246588bf142384648d160435c658a117a2fc588919aa38468853ccb324679160cf28433c338b30e24c434a5a2245c9231561ae588678ad30c5f85b9c234432cc90b708f35c6d85099e24a6a89488932c68815ccb32430c478e11922dc6889488f32c6a8bd4e4af154314314db12f35c48cd51422f4678b1192344284648c513b2f44188f1aa344cb17e3086b85f9962e4958db0c3384688224cb0f6344989233249d0ad08d1562fc930d14ec2fc6b8ee2845e8679960bf3846b8cf09317a928a09aa2dc6889b9b6c38558a793229cc918a0cf2843445124a4a4239cd372644be95506923435c678c5504354830db57c354ab12917a314e109a93e6184f95f48c648bf184009693044a46d8d708933c938b927e3145094926a5845e94d25e23ce117e2764bcdb12f35c4bccf6043846d82c52329a6b8cf1e415a919aa1124dc264d717e6585c85097a36c224cf0b738415a708cf18a6186a9623085892517e2845c8c31b6196678e118ab48659612922aa629592625e46199212f3849d92924a36c1bcc30c32dc36ccf17a3244dc51c629922fc5b9963553906ba8625e318314632ac32c931661ae0f25590613626a6b89e14135c8d0c548c5f83c824ca491a2b52517a7086b8cf1b661853ccb32426c5245e9c257c538678e220c4c5350c62dc32cc50e117e32c3e8db19e2187087097e35c678cb17a2a8708bd17e1f4a48cb1b633c790d717a2e4679251b6314918bf0bd384610cb32433c5e9864b98234425))))
(br 54
(k 9 23 0x494d1284948cb0d51965b4659372a66794d1aa21cd10d1196609294ec315310bd1aa345230d51a2314b91560b926c9a88d1424ac9497e17226e24698941131534b284ca7a609752a24b4978d12724d4e10a7162252608949a21a245931054d392b44bc9c932304e135c284cb07935c9692929e5e92324a19649c4a4ad33c35cb12622fc6a8c517204c99e9d94f0d2524285252522bc4a4d72462e4d11592922dc948bf1a2708508b917e262708d70d14a42849892317e35c2e4a49c21a294b4a1354dc919250d135c5c8bf0bd09f494948b73841725093111a2ac5f89885f90a708689aed289b9292822ac988b917e292494e164d630cf2462346b8ab1c24c44a46797e2824a43e89b1a24c46b85e9c22a8558a12e42e49294f11a4c45f8d7125385631311493849d8b9156149384bf1cd4b0db1564c4918bf15917924c2149781f55324d492ca2f4e112914e384d75bcc1634147384c124e314a892326a4b4a18b099619668860a524e46a89932424a25a4aca392f2e4538c114a989290d736c508bd09b33c3046a92328622cc916e14219e57896871262648d732c25633cd72b24ec928588c9276a78b93442b6568a11721c455ca48a481492627c892822e4978bd15a608d12522dce118ab4836c5e9422ac918d716219e9486b94f34436cb912324a708bf09899623c4c8d532417a6585ba8233c628ab2564a45c8d11b648c5f8929c219e34498929325270bc9925045e92b1aa524539231724a43552517e36c29c4c9ae3142844685799e3246b9a215935c629c29686792f06b9b65e8c511248c9884c9aa12d354b925629a23c5c94324a7085f84c9ae588918a7a4a68868a5219664aa2bd8c3)
(br 171
(br 36
(k 9 24 0xb91b62826b8929a21ae948ab0d118a7084c4c514329e928d70e13324946297d2524dd2f0c52dc48cd130c354bf19232c32c6c4469ae256688ab1313843546597e30419634494a76196988b90b117248c689ae2ac4a4bf0d724a708c11250a52da4c45ad2935ca78b91562fc35ce11e58d0d10d51a2918db0db1a24c4d71252ac494e15442464fc989c21c25b9510bd163384988d750c60838523344c30b09595d4a88d12aa534948c3325db0cf28232c6d8a52461aa3449e97212b354bf0b92ac2343046d95350495846ad619e689ae1233045f95316e4bc6b8d138414e9899230d6f0918c317e186648918c31921965f8323846b86d8ab1ae2fc708c9186579522624dc5c8629862ac6b8688b918619633d311e45f8618b738432cc96f4608628a09ae3845f8cb0e1344648a793130c6786a8db196344384648c530c678608d12da4c4708609866bb7a1a24c43452517e32c6489898624a2dce119e1b8988709ae3545f8c91b632c6795ecc8678b70bf3546d8c30b7384648bd1962622fc6d8cf19631453cd11c218234462986325bd0d71861ae6894f17e16e708c912516e508bd1961b85e8d118a1065b8cf1aa2fc648cb2bd690db1ae33c658d11921322b4919310d12dcc3182ba8102579422342c4bf1722ac708609312da6b8a79860d73046a8bf16e33c658c5123344708b68bd30d6915529a648aaa586786ba821ae948508989412e4db18a32c5049d9a2262494628d116e708a79590a98ab2b44d8d10892745c83b98217ce126e35cc3192ae8689863156325656c449770e153c5993129a564528b1276324948bd17e33c6d81c2568319721f5230e130cd71aa32d39)
(k 8 21 0xe12464c94d2862cc3d86198a4ec988bf0e11a26b89799e12330c48cd113b33c5f8b31b62f5250b911223d25166544e1142534588a51560498c3384588d148cd70589a2948bd0579a26785c9b6568314e112b33c6d8ab2dc1a26b89b1321a226cb917e2acd5123324658918c124a6088f2564d4968448c1314e129e1825f8b12761620a689b09b2fca0a46989726a87097a1aa64813a30c5b92b56523276384649a20c334529143166344cf05094f17229ca513b4b4db196132282608b11721aa33cd10c11a22c46d86aabe26ebfa8615a0de609c21a2304c335c37))
(br 180
(br 36
(k 8 24 0x35c4ed6d1424c46194f15617a234a785c9422ac2f4c367c186344d70b928455ac630cac8f226c5c95f29e2349b93110648c9d8a1156294730689862e46b95219e32c6a97e17a32c678d518a1b65c8b10c33442bc6d9311725089497e2524c49b92513153c5c8ab2462fc61adea886b8a4986344628b73843844c4cb1723146899217e30c6493b17a17e658688db276354648bd0c917e65b921866b8979c20b936c618c5196344708c95744c45f8c91a235c708c35bd3f05e8d118248c6d9862ac0ab2bd253542642f4c11622e4688579c26b8498388c1354bf19e1aa64867898992658c552c1326b8919a21ae594689c22fc648c51aa19e4c45f9411aa2dc6b8bd32d39)
(br 156
(k 7 14 0x918689862fc4ecd71923542fa649963142b4678b71a21a24c8c91aa1aa33c5b996314250db1ae3246a86499616e708c51e4b11c233c648bf1ae2dc6d8ad18a354344948cf1aa658aa192162689231aa36c6b8c50d130c5f45b9c24e8bd)
(br 150
(k 9 22 0x648a11622645b8b90e24944d8c50a8ae668897a52286618a69c21c22dc56846a4a5346b8c519615332cc909924a6a8aa16236c1c4c91ae26c50cb9132494618c51a2384790bd18a35c678679a21ae6a8c914332dcf0c91b631433cd10db4ec4d8918cb4c4344d71c22b24c4c30ac344a18b718a4d432c679360ea6b8a198616e70b5617236c6489d9a235c618689c29f8568d512f2645f4cb1311c25b8751424943146b8cf1a2354648cb0c3264250c51ae33c688d519232c30c9915432c5c8c924a3144c8d1186384790e119e314688d519228665b9e17232c6489918a344708c30ac354658c5162186688659921a26b85b9c2d586d8cb0c93446289b1721726b8c31433857b0c91a22e46d8c51ae30c30ce14fd810b9196314688e1098a866185c8cb1a230c2dce15ec6486d8b91a230c708c94fd5d0e11724bc478c509534436c7b14332c32cc9132192344d50cf1a24ac32cd712548c4bcdb14330c4953b1c23985b8988c349435c7b0d118633c6ba5e32c6a86193217d32c6a992c08648d513233c6d8d118a286618678cb1b630c628689aec084c9c23c86b8b719e3144c8d51921a2658aa1962c4688588d135c494c30b738419e35c9d95a3146887b0c52646a8cb09412a659921aa2c4658c50b936c3146a99238436c5b92530c3d0b91961726d8688d53247086895930c550d119e3246a8cb0d11622b4d71c23cb9e25232c688469923145b89b1c230c1c45c8990cb23435cd10d13245b8c51363842b4929861b63249a89d9a22dc1923e94f14e9889b18a1326185b9c25784a16e16e30d250ba1c430cad28618a4c8cb0b93540fa65992c08928e129a2dc35d2f12526435c678c50b7344af1aa324324cb0f44bc568cb132324708c312f0e22b4a18cb13230d810c34946a8f21a22e4708d719632425e7098615a6a8aa158688c519e1a236d431ae172928c90c9354344cb19db7)
(k 6 15 0x30c678bd1aa4a4628b90c33445f85c8929a25086b8bd16e24a6a8cf18a1ae688bf0cf1b650a96125344b10d118a2dce119229e2849b95d1a22fccb0659922c46d8c51a235c708689862f53f))))
(br 147
(k 9 25 0x618db1a24a4648689961a233c6b8db1922866586b8db1a23245b89b9961922fc8f0cb33d750c31b633c3148f1963244c8ce1b6314478cf1a25344c8678d71b6344670db18631468aea32417a4c8c91a26587a0c650c919aa1a233c928db0e130c658c9215991310a15045592924630c30ce11924a4e12924ec528ab1422c45b8bd1ae33c6d8d10bd32c648a49aac68678d724a2dc658db1a232429cd55d42b4bf96b2864bc4c8b71aa32c648948d71a24bc678b7192354324cb6341b69788f15a4946a96527632d7517ad88384c324a186628b71b61a26a8c90a126e324cb6645f89219e19e588d72462e46d8929c20ad384c30d53244c46b8cf19636c918c90ad30c36c688e10d12dc9486791224a478991921a26581a1b635c628cf11e3246a8cb19c11233cd12624a46d86ba463244bcc30db1a23843848f16e2646586a99215a0fa658bf1729481a0813146b8db19e23c648d5196338569430d1354648b70c932c32c6a8bd265b10942b4928989aa5045b8cb0cb1aa4c8678db4a4344a18689aa2dc658659321aa648678db4a40d06893236c6788f192354658ce2a86d8b91a22fc648c31c24e85f8c319e3546d861a863246590a008618d1282172709290c519e478c90c932c3444bcc31aa4a49912516e3546d8d119232c4cb6216e224948b9186264648d519633862c0854ccb172142689291b648c7084c83da4a618c917e3c8688bd19e354989291622ac5f8b925624a7093b1b648c50cc90be9c25843d8a519e36c628c930c61)
(k 9 19 0x12f16e2cc58931172354688cf13132c354619ae17a354688cf19619e2e53b0d51a22c4d7544494e117e1aa648a48688d74bcb28bd2763852f0c35249d9611322f4a68c22dc184d50c31b6928979651264ec4c94d0db4945b8d517a3c8618db0d726230c36d252b4978619322dc6ab62172384948d1186325510c917a2fccb0949b613132c9d92310e35c611432e4588658d5324688e106130c2b42b56512f264a693b0db4945b8d517a32c796943146d8979ae2dc678d51a2324344cb6053f0db1721ae688929c216236c6289d9a22826b8929c2cc8659920e14bc929861961aa648a49a226c5c8539ae24a7082f92530c344949311722fc2e4d712538432cc91250ad4bcc30b90d130c468619c22fc2ccd70c33248500432c5c8d11c22466b8c912f30c3160432c5e8c51aa35ca48890d73445c9310cf2c43452914330c494e1192a88688d725236c678cb1921326a8f20d52e46d8b119e3142e46b9a21b6598688d5324494e106da5e33cc31852d)))))))))
(k 9 23 0x11a4b4b3294408c3256344af4bc4dc22cad2dc5f8689ae0b72bc4f8b10b28a54bc534a496e28a65a7a0cb54c318a39262dd250812a69997a25a12e25a5684b49595a9b8568c92ca5248f0af21c0fe5694915223cb74bc4bc2b5370ad2dc2b5610ad4cc5952b53ccf0bd24a26c27c5396613e4c8d115a5a9a64fc5181922342749b8ee9789795a15e2b41953d48c1dc3e8b715a588a38ad26e9280a91dcb110ac184dc7729207126c4c9492152f15e24c0771345049326c57a7a52813c372e46599e0428a2a4a3b99e59c4b8a393e1569397e0892d22e4cf0959165b8c335c24a4d8ad2f413d514bd24a2b4b30d70fe15a0428810ae578e24989b13228cbf0579ae1fc418a325e368102122a492622c204524948ae3f849aae5f85f946598ad8498409665044da92594278650da1fc49c3f9464f84b4d70fe318b7314c10c115327a48c9595729e29a4a4b112317232d2f2b425c9e96d15a1fcae98a0b933c25267a8627c9c8cb12f23d350be93e9b84f94a29c938b506089e4d49392b0be1fc2be9e84098a5fc204a2a920cb574b948cb788f0b91393149318633cd712f2f4d914928654c6c8608a51394946c88726a23c558b71dc95933020c27a5e4c8770a0a8651ca4858a5a1491923b9970774dc36a5e2a69296e1620fe4944b93218c3b94225a1b4494a10ee4480ec4b89690626d2f02ca5e514770b29314bd371530aca5a4c46ca6aab82849ba5ea38ab95904b553256ac86d2f2112988994bd2516526a4cc278578774ac9886303695e978ada5aa095a12e2663b81dc9b0f2a08979126082a87706d304bf33c32c6197a1966899a708d5)))))))),
(br 118
(br 108
(k 8 24 0x1662143e9453244f8a326e25c3052309b0852ccab0ab4ac4789187d19a49d3d029cc90aa9923e9454c4bb1452761e4b68bb24e12e6495a25e48c9517214f25c378ab0822244092925cb694f2b25145189f14e2621125b953256559361e44c49f8bf84d8a2a665b9572cc2a24d8c154c262a994e1820c25b90e64814e21d2320c254ab0f252860860931504af84a92e5a49b8a52ec3252712909f12a26c4fc4794ea09230e22525988113a2c4cd49423c5049a8a78e910e25c584b125e988cd48c0b925d231564dc33455a6a14a92a560974c5291926f820d251c20ab3053115a2e44b98e2d425c5c84bc94aaa6499e12a2820ca3241669784fa86a08a54a41843108349cb89510832445b4b12b424e1b5692829889e93718e5842552926426c9884d8fa2cc2946795a31cc134c262559230ab294d1)
(br 104
(k 6 14 0xb70b74dc96a6e264919394942648113927428cb9092946a18e91c666951125052d69494518e90fa294ab13b4b414f20caf48c4b49a9393344c49c84c8a58cd4e4a339cc1)
(br 145
(k 9 21 0x1c62b415a6b996638a318a3a4738db1c233c26c9f1b619e6589b5a45584d9524e4598a9a521367484b4b310a2d4929c20d60891ac9992e2629b94f0b13844dc9b24e578a718e24e718e730464825cc101069e96f2669498229225ce91620c129c9c8339d221c58a4a59a7259982244588a12d24d44c8a92922e4136598952b62a4a493d4a4959460a99469288f0b30b14ccc113926c26c3709c8b928c6088e1825782187f2b63384a49ca4aa39b62726b8519ce272638e33344a4618494c3266514a894325a708cd18a324e506397211214627c25a4f93925cb926212225c628a101b4af92ea79724ec93a960b913e5096265816f2454b26e25a52a624ec4dd27286494549560b08ab57c71871a662cd4b02e4a90a21fc1ac3f88751c4a41e4b916653c6752c52d9f18ec58a5843ac25a83c8c715a10e2e49389f28459a5e15a3944a8af9564cc63b220aa88752c252a58ce6b4a7a8e2969389792a64463906618af12933429c4f9923a4df)
(br 151
(br 105
(br 99
(k 5 8 0x1612a6146408569824aca184acc14c41125a93226235cb1)
(br 96
(k 7 15 0x2841335149a9425d8438a2976988938bb1311f4910ea10e2cd3d0529761f4448e710ecd8438bb20c12e26a282af8834dc73b1a1465492905766c5fd3d0a2afe635332b45989f15a328853362a44f45114d504b293509b2d41f5314e45145cc9713e59cab92716a27a7399207d21c21ca12ae4dd2b)
(br 148
(k 8 17 0xb31223246b88513e2944c42ec4f8b325a4c8a314717649c51c6b8bb0d723d532761329584c8f22f655cc94f49515232c2cc4e427c409329e8598ab9ae988cb276145614ada5633a39ca909f2561e44a8c2a62634a51ca448294a50829b97712e49c58423d311944db0a34aa38528bb5d4087614d297d2ae52a560ba996b09471d44ad450cf324a114f19e224505372f250c9585195314356c5986b851966122a9a9e13956c971474dc2ccad83da9e4486ba560c230ec297524ebb82ec42a9e50c2e6a1aea515695b4284a504ad415d41285510a2ae5a5910a32f649d851ca2d2a2a7a30a19e0683d26cad92b2d22ec4e57b14aba86ba9612a2955d0911922945507b19e5345284a912428ba8a9ad233cae95914aab8ba8852a472ac25685852b0958ae256329932945993119e324c5)
(k 9 21 0x508a08a13245d93110a13b0ad146b1865aae12e3252b5845049a94d5d4324b1b322c29c96925a1322b53307352c810c92b6c79850e75ecba95d2921853255105190e3252b1524e56102769eac64c4a3ac25249c95d2facc9690d7142968b494d16756d3323c2966584491e53435cbb50c4c4196988c3136398408862621cc6fb5e09313e658c3224614a4848a6214a448a923c2624b4a531e37ca7898ad24b84c88f2c617c6b8691422445888113653cb305d91e262c294f28625c5992b64c0ce4794f1ae67c958df12ead8b3a9a14267aa60a12cc5853b0ad10e679772d24c412e98aa630ea4832d5f1ae39d430bbafe4e4b193152c96850832a9657c9898a146534448a914a5a4a585099e9992b51452c968a598a5142942b4bb92e14a6286593b4c432d3d07f2cc4ed5b19eb18ba9452a64e4548585534b5a9056a7627c308cb0a51534c42f8b32ec4c53929a56c67b1a0df0cb58c7f13e21cbc92d35256c47a8627a0ae514bb96131458d934ac72854c8f51d3714d1774ec428a31524e407e4ecad176408b999208f0972eca3823d471ec7294211e9c8678a1a9a5a44cc249511365295a21414652d3118a2b49114932c2d2286a6a92314144508830a127c518a69761ec4ba620bb5246294a4c8604a38a3902a48b4a6a3029c840a9a2442646594d272989120de30c4993112e58aa650527))))
(k 8 27 0xf614b15a7393616c39c6f10649c5d9c62c46b9432624ac39c5692530c5c8cb31c4b81ce3789731ca325a1420c693b51499936a08e93245296909b4dc6d927272678a316a2cc2dc4da5a142948c70b51426584eca1073324e305d95a10a2d4e916e4c44c4cb3842aa4e4e3262739821523025342ec9d28a2e45053f324748e302749dafa5089593313e5c8c730cdf08908249c568d709b942a48c313b4949992b155304548b10a7176494599c22e46f8c70b9314e5))
(br 149
(k 9 26 0x58547093a8e1fce31470e326620d2718ec18a7946544b194b534afb3e2ae31d912520b96453b30c5297537c13e12a9d8a5a6228e61828461a960ce58a4e6f821ca593b37d3917631ccb0df31430cd70b739c728e91c236c1252a6504bca9a4fc519c224a14238440892952a682764792e9c9b608f4e4b1031d25534a093b16d4a4c305ba4aa183d9be2645c8e333424e9884f95a1b4448284a34a42b48f0ad26428cc702b43e91250437eb595335c2245156c628314a08b12b46b88f25c31c27d2909756ca094618a23c9da629c82b8a984dd532aca593b0a52a69e91231421ca113117527c629221564dc28c55850b0a4dca519d56d41050a6231c629626581454a4a152c628ad2ea28c4a894ab630c25cb119a6f9a615309fa4a5b8948388bb4b54d1c6668991ce35c335330cd49c24a6693a2a45a8e51a62b40e65b88713e25c9f9be4c4749921a61c237d3104f9a6384ad0df55428269870aa6334968cb4f413e4f4d31c237833541136324378a327231c728e31411774a4e14943423685896157caa8c724a2b4718df21c1253343e8ad2ec638e31c23d84940dc8f01f5a91129493525a4d99a29463931099a4a4b43c8a91334f451889384508df1c65b85289499a6d8559ce3a4c1)
(br 147
(k 9 27 0x52c9b95a494a48a4a824e49ea7630c588b93945193318a33453453541156394949924c432cc714b1620af1294cc7b196618989122645484ccc32765c94309f1264fcc937c0974b42045152d2bc9b8b916954c4e95928e5794d5c43889683c89d25ca1334538d705d99a5293527e4c4628c31967483352d12d5049a8ad27a3249892915630c729c2176738478b8a5227a13213298aa613215326459d3b204949411312448f4e412a294912ac4c53705d52954411e52442a82052d412acad88111e56569252b691216f2253d07b12928c4a49126e9c89d92e07b2664084f4a591250d4114125c4dc1e557284204a302853708528c7b11258852c9e9672e24d4c095d2241f4a196225c25c9a942b4a9a0f22544895d0992524dd3d1465295a29a28cc700dca10392da44a925ac15644a6214a62996698db0988c19ce07d2724c4ab0ea50cb3a7a26e9d9a62bc2bce909f15e708aa98e29c7286999637c6d98215134c5193116a31ca189d9393045c8638b530c928cb1b6678179254df56420c488671761c442a9617f1766f99d312534a9ace13b1766f97728eab82962c57937d2527a186639432722b4608cf192314e3)
(br 153
(k 8 31 0x4e52925a698b116e25a394b90a0a522144b8aa94f4e44c8e72d6584ab8d314250cdb0bb1b65685c9be04a5892a64b9875a45353f1535d4968a7a8e2b29b9b65944f85796229ab186da72669451be33c6b93b1ce525250ac8c08a7a6e96896a922caa293d0b75045149295e4e4cd09f9765a8b91ae33ce90d34c429e948598ad16328419aa9a766d894936132989411d22d46782c49da622844ed3d19e36cd30509b60af36d3109f34d3713915a738e50e731c6f982041ab221c5093b162608df38c51ca08a4a5a29a948c119e4c4728d70cf0cf304b29a60af5345a8cd2b632227cc139c33ce332424a5d8b727a28c9a8b515e0b53a43c8a324a9682dce924a254cd1b67084e427e4794227e38c598922722e9411391c47388518e668ad9be3a4c3)
(br 155
(k 8 28 0x284a50b32bd3b29e38425cad27226ca294119625a729350708a954417714a9d9b6b49450509b6969394945c872a5231c4ecd71263a4628152529823a4948d71724e4cf0529966f82b6acb225c45654d27650c1b6408a105d4a13a4a1976264488a9494a485346da4a25a7494938436c36d254e4384b113930428e27e2b25294d28a7085d9d21b65994318292949276a083d9721c29a89da52668156b69292b44989507d1129e812e32843afa2ec3caee143194a9b1a2c6528a128e6289d94b162142a98658b127ca69415242c44396312a4e4a3a6218a37c659311564ecad9434b4679a61824e4e715b30c31ce3)
(br 157
(k 8 22 0xcb4b45d94516a4c494925057d391922ec0ae2ce4ba7a53c5295a284d32aa2626592514e2dc282af95115734c9c99e4b42529685292d244214d312d2bc589b61422d4b293d14a4c4b38db0ee748568a724a5449c8e339cc11614fc969265346989d2a22c4599391724d4748e319630c559312526f85989b26a609752d637d290e256c1b69eaaa50c36c9a9423849c8aa92a27e5c8e9013a4894d36cb7192384a18225293045084485991e4fc4e870aae27a3b8a11761ec385470bb1422ccc13a42823d972968aa962524738c333419a6092518a32ce5)
(br 159
(k 7 26 0xcd153325533a4518a5504a49291c22ad251292dc749431435a49e9492b2668649565d866a6a14b29e92a722d42a6515531c220c4e95e748509662e45b9431260578b53a5410a08913345096e52cac961324559294b4988669ae39424a499be31c718929312522cce719634c24a2ae51c5baa6182ac82dd6958c4a52d0b72e4cd15e10a6b8ab1c239c9a9311a66d8748d31c632c9493918e678c3)
(br 161
(k 7 24 0x1532ecc697128e5552916727a564a58b74c44a4a0a722d49687089e9a66685596213d19a2b4b095130452d3139c5c82bd47272504e9129394314df1ae26a25a6f8c115627a698e11d21822ae5146095a2dd290d34c4c90d331c324cf0e512934c5c8e125a31ccb0b709f2ec0c94b5530e9514564c11675a4cd0b715e55859a721c2728c51ae37c638cf1ce32d2512925a6d8e3)
(br 163
(k 7 23 0x1411692255b16640aa62752d0a992550545334558d73a4589351720a505d94a9299a4d49e8e5196708929413246186f9a60b7166648df24a32c708c34a42e2969412c2264489351624a45c8c31969c833444a722a64b5250a99393354b26a2bcdb0d34c4678e3)
(br 165
(k 8 24 0x6d82254d28a5cca78952a22b426260a7a698e706fa6228440850956254748ad1ce36d4117252454c558e71723946b839cc13246f8e91c236d350df1d21d22bc438b72724f4c119609b5044c474aa6524659c236d2d09e83ea62284659550b5992729821a62726594930a56ca69553146f8d70224a79822e4a496e6689686099a504db1ce9486598e0598c92dcc110e2849c8e91b61d2564c12a60b71ccc91023a5411534e43042cc5496e9482dcc121c54c53d2936c2aa4e44e9821633049f09f54c588e14d4cd0db2ac3052d1ce35c628df18e32d25186192718cf)
(k 9 29 0xc93040739829e9494d4d31960648ab8cd1064b87714e5552d304b596704ba823346793d57ca69493a456c9a873a7a525391860588e55044f935159334b49820ab304a29925246f8d71ce4e4618cb19e9281926992d0c955c4f4cf2ce3a47398231c9c8df4c41571a655989272504a4883196b5835c65aae34c9c94927aaf89313d19256c559311be2846b8a91723846596e33c738c34a4334969b6064a8a5249eaae4e49892d38c08f2ee2cc24aa68b317528a2cd292b65b89493212d5245b9d2669921cd4d1d2504488a51462cc558b11724a4df1ce3944a4749ae384638cb19e0af94e05a95719a2dd853243a53d504b0a5a394638df19601f551192a08aca5a2824fa4a32c5685153d3a4e102a46f93e928b72aa5847086c43c9550fa668ab196504394e14f413e9e8e14b52918333c7398217f2c69e9a630c6d8698708b11460fa648cb1322ae32c4b8a757c5046999e59c3245d9d239c6d98231c6fa62151282609610a137c568c727a394948d70c14945886f97234c325311ce1a6494cf1c230c6da6a1ce494749290c74c46d84f47498231c728df4b44954113132c5c8d71869c8e354c0e938438415b505453a4cd0e1584384ab2b206d96e3045dce9334304a50c12bd5317231c728c51be35d2d0cf1b66986da6a0b94b42dcdf0892c229c558b33a49e815ce93046799232c738c31c60e9163504a28c11535644f569334176b7a724d4558c518e37c728cf050a5a6d8d71c639c658c34942dc56cdb0b3494568df05b9ca2945787b10e27caa92d1421122cc554a9a7a284cd18e37c5849e9a636cc119e1b6658e71c630d2914125a2824a4e11413a4aa8e724a30c6b8db18e32c718df4c54f))))))))))))))
(br 116
(br 108
(k 9 21 0x9285a8cd01263ca464f93f11e02652148c6889393b4c4832944689096a27614b4949f90651ccd4dc56c20ca193f4942d52b26cb7016e9396a9089b93b24e53c97a462e4a7048c20d251254c45c93f12523d372dc6686693653cab0b91772ac504cd1452425044dc274a697724e5b99a2425384dc225632765b8cd48d250ab16e4d82dc2dc9388f1169097229c97027521294484cd2d4b304f9aa4c45397548428a5ba6e1f416e29cb322c5a85ba664aca894f2464fc5592f4f43553915d2be2429389f27e53ca192b25e9a9d60b929c4c45c89b27e5b9b605998a4cca705d26a4f8998a7a6e52823d3725c25c53ca711eb6835537266a292b0ab27a9889ba7604485991e51c6294e14e518b514a3c92b136234af87f08f2be4b815ca70ba2344b92b27d2730c4ac4ad2728251c2b2608a52a21829ca6e2da275732964e44b94e264af94725613e41860a6e9e849c9b93e1fc4795f29e9a89b89aa56ad89a8a7a7a9f8b916951415f5a54514e53c4f55915f4dc4dca296b54454460a6a2569ca4650c27e3d8b28b31365a4a7849cb32d2b795b1814f42be4b89b62d4117b27ea887108f0b353c2053f2460529b9620f654cd1494d7)
(br 114
(k 8 25 0xa99612565bca28b92465249b825cab10a23418541112274505452cc2cca791e4dc08a4fc99b125f99a1413345f95e9293b14a49c758bb14130c31414462a8226c528448e2184468bf162284918b938c29cc90c33042cc534af15b2347189b16e3ac5fa420fa296538a115651ca18b526e0fa9593325e13691891a4e17e9694f0a12427185f972334759aa039a8a6483ea422fca093309b494a4851d2d29618b4953327e4ec38d433345dc28a5a93612ea994b145286525411669385dc909922fc5593329453454c4b8b529a5293328a15c29454d271ec4687f07d2fc5b4cd09299aa0a6e3ac2d44b84f0de0a9224bf30ccb)
(br 98
(k 7 20 0x57856caf53c4e52f10a1362b6a78de2c26a898aca1dc4c54708b131554a74b4689d62c25249c95e5942bd311a27598d0af55c131354eb1b63f93d24a39c4f8bf4fc4b533056cc92467593927a494478bf13e4fc999461d6938a9)
(br 117
(k 9 25 0x2cc3449092e13d14315f04e8fe59a8e5389b1520e226c5493f0fe5d89e93e909332566a84dca50a719ab59332ae1bcac92b25e2c4bf09eabe2be5d89f29e5449993f0d54bc918c14d42fccb09089a9213445349d27e5bc609791965989eaa227aa389e99a4cc58a4e242141484bb13d32c9a92726629c4ccbf2dc16529cbb13e26c57ca1966031282af89b26e4fd3d0a7264459271624cc958cb2463045fa5a09f96e4d44d9572ca25c4d52f2fc919b60d528603a286538830be59d4711614e9e84d92f27a2753f2564ec5b8bf4846095e0af2ec4b4b732425c4fc2dc05aa089514109d0ee46a7e4ccb689559c67c5f0990dd650fe27c58a4625a2b83e88e5dd4f24228216553cb708e4d49c857266344bb8a0a42a189726c0de1620774b5651b627c5954148c23896a7216548d3553c4b8831451334b5430a3aa2b3891a4253814320c970d62bc51a8e22c4d448d571351bca395f53c0eea385ca9ea0a561555044ad33242282919960294cc4ccb70fa5044b8a72be4acbf09904ba829592d2660aa8aa6549088b2865c8a0b0e09948cb712b12e1fca18b74cc5d8ee2e6b58534b2a6661c5b94205cc8b1765ba461ec4d47f0954ad4f04e9262c44aca316e2f82ca4d4a094348c7728a2829089ea664b4a70a50a54cc5b93514e5f8d14dccf)
(br 96
(k 8 20 0x4f4cd1924d4538e30508c31dc538791570f229caf28a25c52826d4f48c53c9f8a2a8e6482f64da825b4bf93d2e638ccd33c26662c7728a618cd33c9586b26226a648d11062ac598e31c29b8524e349c4ac418b336c29c4f422cd125697823453a4e25e49cb327409e5387353c24e4d53d4fc2b622c9d0d0aba5384b9b64d4a292b1fc08b20c54ca712353d3d27e4d8539862a213529cac92307f14e1e43294a234448ae88d27413a2355d26a36a7a4ac9f09e93529caf02892a4dc29c4e89f0969064da7a256ad81c9232a6a88c32c42bc5ec5296d15e2d828826caf4b49ca8a26a12e66d4562c2bc5bd7d55c2e6578fe36ccf35c4c44a92115a186186579c62745393d17d3449c81fca74d42bcc919a13729c16a538892b22bcb58688fe9e9390a7274588c335ce7)
(br 102
(br 113
(k 0 0 0x0)
(br 103
(k 8 22 0xa29232764b45f939121079524969335ac25a4cc6a92f2648105d8999364ed6b1bc16e2a45f959264c0af22e225a998fa11207155426c40ad2325710a218412e5b43b93609c93a4d92d08619d4315b2a4a10a19bb26c26da9485250bb13b20c1064496e4f4548a989286f27425e1bce72bc17c3730e15b18cbd8e712e2389f15b0bb51d3f15b2be6545715b07356ca49452669f9470c64f4a195325c56d5714717c4fa5a0ada7e0b89f8ada5a5ec4fd2311c1f5532dc9b0b7096aca09b2bcaf8831324e88931a60c4b4909251763d84da66a193b27a3b817626d4709b11d432765bc08ea389b56c1dd7709b0f216cb727a5989e8388b72ed371892fd41)
(br 93
(k 9 19 0x27e282968811c25754512d5bc558d526e5149fb1a6845792d1124f41e44b93a2ac6a9654c49c92f2ce344a98599564e4cc86116f5752d13a13a5e444a8a15951d3708f09e96523c449a73329689d5ec16613a3bb325ec1e49f5c41364eace2b62dc514b2a9259c7393361c59451d5926211e2cd4928a48d7514715612ab2889145274af1791791f4a18a1a7a3845053712f282594a3b4e26e5044e85e54756cd399927a5952d09526e55a7e0f22ccd11471ce04091e44840a6e5b8630738e24fc5a46113d2924089fa6616e4f52d26c25c318478ae27c388e726e5089b8478a192e2e252a8e9385294d27e5e44b54138468aa692856d451471a26f49713f0992de26e9f92e92833226c9d25c55a7a3542949183e1451324e96b2ba0b724e3244b93a928b50b71f44fce11aa4784b8b30b71dc2824491e1c456c09d25c13a4b866ada821149782dc2fab627e478ae1dc12e5b93151c9b1c29686a857c5991e28a4da5a25c7f13713b2dc9f98b0461cc112a18be11e2dc9b24e4f8e70448a29531945296e1c21024d87d25c4a8b30a28be13650c9d0ee1251bcb351c5044e89914d4953d09727a24a6491e13a28e4f4928a09664d8e1594558d52bd21)
(k 8 20 0x19615632c6a92325a08d32cb71ce99896aa64e43794713d29a1962ea28a2ad694f4b2ae219650891a72196a385f8388ac96639c5fae2a982dd2d504515314949d09885b8a18aa94a4c463c5f2742aa4e932384bf1454f4514af0bf185331ce51c5984b8af2ca2a62fc28a3d88d04f5bccb14316e3885f8ab2842fcaf2742dc611ce0191596841732cab89669c98514a24eb493a6053d4955d0079166b8a6e5b963136282a989d09b93a65a4a1250a50a52741fc572ce1d477079224caa6e27e2dc529560b610c51aa65f8a19ce68826eb3996a485b8bf04d8b8a8649496a824ecb31a22653d17e2944a9451aa02953d26e9289ba82598bf5949d02754315f0b71846886f2cc9b8b54f4214bf126448559ce0a5a4a4dc9193b14a49c9d36a694a28b532c26e1251bc30963276598991964e8e751d21))))
(k 0 0 0x0)))))))
(br 114
(br 98
(k 9 25 0xcb065a865146c886156518b913a25e0f6bd94f11652c658db0cb1461fc9b1566186c8569c232c958bf12512f09950c5f95328a618495432dc6d84bc9092b2e4a315a37c514a195309d494cb25c4b437cc923c494618cb2ad252b4c31461869093b17e264548b10bf4cc50c9b1562ec2accb11e1ce6d8d92563dab60519be244c927a26c54c5592d0f6504a189b32c19655a4a2fc504e7534155112a986532c4f8690ab17627c7d1c21c2928559b61422acb91432dc6f85d9ce1b25f85155b052da71c2a193929c26c7083855b28e53d6149415a52ca294e28d531560e125c2887909b56428c6b1565c899945122658bf30d3f1210379c25b890a7209913f28c479722345d89716f4ecdb1252ac1c2b78db0db23d2b0559723645d95e00de70a8292972968e70e128654c2bd451321561365c9464e4c30b924230cdf48c4e4658e131c48c09a9385f1234949b0cb30c2845197204d172a19251bc2826194f0e22c49d8a11e42829391a1966486197e718eb)
(br 100
(k 7 19 0x60823cc10915345553f2ee6589f1c24b463a9237c919120ab32cbf0598cb27648caa8e12247101be3da7e13b5bc9690e2cc608bb88d1771bea98bf24ccb13e48c37ce1284152aa849ca116a5b54927a71828cc70c70992522fd392f6388e12be49c438908909c26f8ab2e429c5f8b31d6304e7)
(br 101
(br 97
(k 9 17 0x4895d09152c28e9996b13f4bca907915631e5f8992941121560949223f8f654a66a98e31b62662b61cc66a669fb1268ca986f899a962a6938d625c1ac1ac96a7e25c991b638d7902946b24e3054b1b62385f454c7f5fc54c489692f65154b15936c6f93f1c6aa8a78cd24e2642082d8e21944dc8914e37c0ee488329262ac2b89d0b1a5e4484b94e37d4b15336c22494982598bb92f14a6b84b8bba4e24e2252f09e25e3789a82d4fc9c8cd13f07f0994fd2713f29649d2f2721663040f56909124e9f89f8971822a83e0e26684c8ad0ae52b7e0de25e4944e9322898909a5546d8a78ae4b837a661220772452f146122a78998fe29e2b82740515a4c8f20ee28c49ca71ae0fe4bc5249125c1f12912f544575331934d49b84891613a9296ad28bb84c8a309715425ca54bc25e4956326e54c939494fc3f89f94f14949c4c9221c6668d7037a4a26ca595516153cbf93f56571099a9e09e9789f94f25e3347f01fd632a4a2899aba5a8d762d43)
(k 8 25 0x9a9aa4a4a28df11e4cc598ab0ca5b413650a829385097ea489d9331421f43c92914e264cd14a3ac264509ae276135284122979532821cc59a924b46ba4e294284bf1d6b089f824c8915304e92219436c9b182499421426b873166938a51d6aa8554ab1551ae969451d6294ad1270630978ab18ca487335c998a3166508ad4dc35c2924a52f3263053750c2de3792d09ba825dc7f29e32e5ac969294cc5049694b11a25d3f08113a12623d4316e16e2864993636c244ab14f21c9b831e4baee52c136449512f22924bc4bc8924424c9912f50c54a7e25eadae60bca7636ca6a8250c5bc5cd6114b56c1f42249124cb50ab4dd6314708d23c4e84495650c9b9661971b71e4478db2d65dca694752c4dd8f16b57d3349c57c152a58548f6558449262dcbf02cc3c899a922a4ab0ab18c4bc5596f24ca109b12609e948fa25ea18bc89116650cb713312f4a4db3352504b5370f29d8bca865249288d17e3ace3))
(br 107
(k 8 18 0x1322b49c9822722d5230ad4a53709da824bca99232864a456a7a2e417630455a422863053905992316a90815abca42574bb2822f6559620a72b460a524f425e908911561fcb94ac604609b215a06faaa5844da6e12f5f4ac8a7a8ea18979729094927a1511721724895d2422849948c14e2ed4308d48d2b38c304235372b64ed3950c1952127a244cb857af69196d25a4c8484d51f4a095126a29cdb09f15a1ec15aa18fe0571b63f83f89b12453c2644f2964dd6709b1bc1043282693715c4c93e60848848d392653f14b1372424fd3924eaf8bf0a709d29e9b8328918e6a994b0b54a415617cad12122cb91853052f12f37cc3)
(br 106
(k 8 19 0x8b2dc9ea465049397253c9a89d85093b48c669b62426082b54511e4cc27a2e44493e26c1529294e4ac91a76123494ab25e524929532849195927a1f44d8ad1125a5351491724f541384484579760b92dcd91d60c658433aa38b0a762e6a28c494927a9392612e9189d9272ac52431ac61270ea4f4792c627a4888550449c5252348414952c939c25b4578498584afa425593b2da5c8c0a4a5885a92b2c62924852326c09f246a09272e44481025b8711624fd7909d091172224389362c56711e929b25f82ac50429e9e8a7285272aa96837ca112349caaa422341569ea760fa234af16a26662cce85d9274ec2345a8a92bc1f4b9494e3)
(br 109
(k 9 20 0x9f95a2bc9da865342b461a5e1212b52510a264608ee1371d63b94d10a3045b94353c3f81d69093f50c3f82b4558af1dc2cada132a8a427095a54ca38e7246504948fa2a49a8b74ac2949193515e3848f02a88d0e2568850eb28c5b85091e2f8284a793339ca084eca518e9b83b95e29a7089b9863ac6b0e714a2842bd4f1c23344dc7385f30c89048c6b0b721456a5628c9b8284558af18c132518fe2b47706f0a539c53c9b9292ac548e123cb90e71390e72e4a3050ca329e23c9589ca66909421461d673ac22422847b139242a688512113b0eb48461a4612326e23d214ac7389d9394a4ad1b25e4ba9492da4f49f97f2e64e49594348c39c2342355b17d4ac3a89d29a91a422429482f8eb26aa796e0ad30ca78b90b93347085594f2c22429ba7627e48d294949b09c93718e2e45293330c7393b2521374ec4ace7061ad24ec9689daee4fd2f13326e9aa4225a5b8eb055a9e3ac4b9252964dc708e753428d4129c3045592d2821824b84892f12e0fa2345b87111216e4ba4a2526099a12e9a86694225e2dc99894895a5e4789794613230ca094d24a4bd2315a738579c23acb3)
(k 9 29 0x194bf28253caa94925a2242ad232422844953d1721664845f8998e20598d626454a465042cd290911271e4918ac923282559471272fc2fd3f38c122164389665044093f28ead94f0488711725149488d2cc4b94750cdf0b917e5047d12124e4489393629c2fc19d2fcb94945987b36414eaf8df3049a8a8a5e2b4c308514b16a514559271275042455930c1c5234949785a9820fa5c8a315a53c469c62fc9d8919be2ec758a14dc494919212865543e93d15a28460a560264a50b709926ea189b2e4a113b56409b2645b88b2845293d48c578c338c5f89782646091a1bc5188f48d251762ac7592b31c66861895a422c4478a71821826689b0c34e45c86f97e4a4e701364f97f29e49c25d2f30c73837976608b726a23c1360b34a49f1852eeb795908527caf9362a4b700ee5dc9b4a49f30cc127e0a32ec6f10a2ac5b8b32fe4d85991e63c9fa464d49d8e725e2bd2525a12527a25e6198239c3d89b90a2bc2cc8f1d60fa1250e2a089f2be48c9b10a5ba4213d48c1c5290890ada4a5788729e1824f824a2ac7748d3f0c10ab24a44a5e15e158928ae6182465dabe15c48ca295e27d351234dc48c609664ec304e71d62dcad0248a34bc9294e37c49c9286f9492cc4b8eb2b64cc24a6fa464ec9e97e11e2fc4499a28421449c999372764bc569121469f828d2f2a639c5b96929a4ec9b92e08728c5f8ad15e23c969211ce2dd2314a2cc75972364e1)))))))
(br 112
(br 98
(k 6 17 0x6c92e1b20db3654328cab85194e3546587710e39c5b8af19b18314f485552fe4ac648e30a8a5a1764b46b17664c5309b4d471a5e25ab085194f12a4ec9195958ca38c92dc1594b52f2b4538d53ac928bf)
(br 115
(k 6 21 0x4bcaf5652114658c619c605b2c455a8e1624489f0af2ec2c47195a4f412a58a626093514e4a46a8599be2524cca88af122484938c32fc688c9)
(br 111
(br 108
(k 6 11 0x12f4c4214568a99590bc95a5c85694e1412b5614d444820cb31461065392b15a0ea644ad28ea09590598ea5887b5d45541594d1165d44dd470da97a629189f)
(br 148
(k 8 25 0x11251c18cb705bade112a3a5614750cb18d6131224568ea28e4bca71265f89892b24a2bc44a4a5d4ac96717627495898a9e2625895b54c2dd2f26a5253314f4fc52451d314ec29e99853d3351c519421121535e4a109d2e53714735428659cb597e4fc354b91422ec9a8a1af24c52715315a2ecb392b1252c42849b825e50b0a1ac4b8aea8e92892897aa6204b319644859a6a6982e4cb1629185249597220c4897516a1d44989f26a34c588bb0bf2b521)
(k 9 26 0x485431214ac93844a8256c4ac5f94b10e49d3106512325aa885689a12a2246112d09659c6493a25a49b0a12b2824a92d6942544853f282177484c29674ec4845053149c51d2f25aba8534652925041164f8ad0932bc51a421461929090ab2849cb92de2a24284f8ab2244b4979232965045d5312740f6276288f22964492619a28c4e885085524350cd25a28e24c9f2422fc6582e4b0a4e24ebb9572bc568ca091a8e246939721e45508f16754c4e8ad1d5551270ab48c1a83c8520f259c7b0722622c83a8d2324b50bf35424607a12a44a8e1b43c8911d60d610e55cb90792b4929694ad311250434ad511312a2259722ba58458492a4e3542ad532254722c08f51c2e4b48e61e4ab15e1dc4bade24610a5c8f6262112b495124c494a92fc2a25a4bf24e4856514627c5095b19a28e24a569a62d62560a24b52708b2fc69a8e2d69082c87924c0be5c8af0d52fd2334426e929232ccb109515a26a5c891a4a27c9f93727619a26a989612764dc2d23354926a29498a4e25a4dccb15a0972fd25055a864dcac92525e9184493e2464d4d50989969f8558eb12318c6a8a30e659c9392529620d2b51c32c66ab60f22e52119253836850a4628e49c438b12ca1023a9120ca248591371235843888f2aa224c914e0b754d250d134c4bcb31372422629a9962b6569761aa196334a98b14c44d52b1594b49789f93548c928156499455e45880972624994f54d792ce4acc49125f85495a14e26a4fd2324a17e989590bf49ca48cb2e4172969232aa4d4a492f25649c9d04c473079112558a68a9a465c9892fcac925292908448a12ec10c2e4485312f2aa9770ea2142aa90a7e242b283d96a17249c33877262918d534407b494811722740a11723d8a55845d81ed5b27e4ec9d25e9a93732533)))
(k 9 29 0x6992718236c13b09c9b9a636c1bc9192730465a7a0a19b29395f1965380a6b0e9e9a6938c11964f86c865a6ea2875a7e0b192b090a7a294bb282063d292febb95128ea6a4e4ccd31b63acb727e9a8484d902948919615cbb295294f49989ea4e0fab689ea922542ee65a6a698a31292d49882b4d3484918254cb27a7589a992136608a71c636cb74bc058d294dc4ec4ec8f534d324e4cc918c92dc49d2105946f38c919293049fa4a05d933246568698d15345a9551b65146ca4e16eab8698d117229c598e32465545a8db28a3645b94649449c0b74952729e2b49f9c612a9498216e4946da6a02542a52b4a499885224929352e21665842dc93a7a11a3286190a0852dc8f29206f2b45ba4a26c689762c4d31c60594ad28a4dca4a425d88916e2b69e8e3304aa8eb1b236d2f2bc16e4b49b0b712e13651a5e097304bb09b942588588494c34bc5593116e25a0a3aa64d8a3a4a30d2f16e6d829ab7a5e30ca29434ec9091e14d09b4bc504a98ab494db13a34c5d945242b2854c4bd252dc478932544949794e1a60378ab484bb096a425b93b29ca7ab612f1a655498a9a514928a74cc24c4dca71452744fc618751255254714728a4783e8a12eccb04785f4c328c69a8e2dc25e5d92518665830c34d2551c578b71d64d8a3aca9a86d9b23447199a05c8ea6c81e4d927c4585a91e494548ab19a4cc5b84bcb30b3097494b10972b42b48f0ad364d306ac5a57b4d4b195d0b99c31595ec4309658d3f3344fc5aa4a52c588b316e22c949331525386c9c613349c49c30432d3d13d284930939269892f4a42aa24e9ea5253416694a624e89395a16634cb11b2759aa0514a71aa2ad4715e66866a4e19a518911522d419a558b94cc9093d25205bac24a4931665146a9a61aa2b49392d24223cb11d638cbf))))
(br 117
(br 101
(br 103
(k 7 16 0x3f8950a74ccba8b50bf2a42d5434ac4cca0a4661c5b848ca0aa257c5392a484319b10fe152998328b55052b155246255430bb16a27c5f83ca664f49fa6a141544af9432aa4d58716ea3853ad611628e5cc48c48c51ad64f87d02a9064c8588832d4652662f2b893915b02e4b120cb8ad61643d87507529c27d3326c28e5a95f2ce161605330595e4bf0a3126146539330991264cc318a32d4a1a56938ad9331721dcdf)
(k 9 25 0x13a2c44bcac8b113a50851d2929c254509352eca88164a10ca2b4555472a256c9aac20aaa422aa978baa4e4ccd515f5e4a692d26a2fc7d04a4d51622ec5f8df2a2aa85d95ab68266c283508b2b629cad2aa6a93512914e2c495014249a526a9350afa8a34c9a9623e83552f27e334a68c71be2b4bb0d551ca8a9209092d27d5f1e56b4d4ae959121514a4953296252968c915d1924b56d152a38049a524855f58c24d83354bb894aa69f9331294ec32427c3f8972a6306b393357c548d32a24d456a5e31c2744a4a709113e4cc909421423252f15a2825d8c72dc5fa7a2929185d5791472cc6a8c71270a9a4e538ae9aa1762c4df0b12fd551491551321f4bc86a9663254758452463a5e48c54c2526aabe48ca393f0d54bc9a899ace0a48fa4f97916a0fa5e4a71924a8acaaa2fc63a7a053a8e5f94129e24c9793d12a29251c2645cc59554c70a713359cd50931aa3e8b32b4276938df0a7a8e2a6638d519537d550c74bc2aa6395a17e3546393b0c72be3554712f2ec244df584525230bb8fe2a44389b266544a38bd98e2fc31cd34f4133524df053a8eaa8a5a7a2fd6d2852b09d89f09f12724cc70ea959490ee18e998970d609f09f1666f8164bc98e9186392656c4b84fa669586fa923f8254b12745b895a7a5c812a4cc21cad27a5f89482b52f09794248c5c9324cc7f06f16a4cc7504d59c48c14245a5e2c54f1592ec4ed2731d2b0c729c2fcb750c06f4f45fa5e524a182a96717e53c142245550672e43888d1521d4a1a8e4f52b14e31ce3))
(br 113
(k 8 22 0xc91231924c490a5e29c5789198d4f571192919552922652f24229c9895a12f49d4317e17e9c89e9464ac4c49992b252484ab94f28e4dc9385f8fa254a29b212d2bcd11821372fca195b12a4eca793325e28eaa8b9292286918d112710a4a4909454c4df12f0bd894a723654509651c142a294f2925d8a48b22b4b725662853c305473222864e4419629585b8df4c44ac871394cc3041bea2841a921a4a68a28fa4c54715116221c49a7228e256314538de5cc4185a8a698a37d391472c4a349c1313153930e57cbf9710ea4ccb189f2aa4ad6701bcb70874e456ca99be939632aa27c20d2b5644ad3d1392fccf)
(br 104
(k 9 24 0x4c9274c41469c83249aa7209255c6b14e274989461d4a895e17c50c7f0a327c52d3f4a44d46da4e73898819226e9caca27d3116a5545293528c2be5c49f8265650ea9b93d4e46493539c39c9c8e249cbf05393514f50c50d3728c4e4bf33c0a728657c4e4592466787709ca625994634c1314b4a32bc4f90a27a16729d350a7534968b30b349c6786793660826e1dc50ca32aa21ca38834b49a89aa62314af18297850c9698b2f2484af2ba5344f87f10e5542bd31057a626295a12d3143149793f59c10a968d654452c62a721064bca3a86254aa85d95715e2864192f53c13e90939172539351470aa8ba8b9a6a50d4727e4cd2113f24c4094129c29c9aa464bc5344093528e4849ca4e98811d312aa5945a97e6f82ac59a4e04a95e11a2582d9222842ecb30722ac1562bd691422e8d25e4498348f204b092578469662ac568790795e44e8a207552451c569a96449897962414e258b315e24c994842422aa5c4ab21ca7850d2129c24d2f16b18d4d450ca493f4849789092d16b2ba55c50d355545ad63174af4a4d5)
(br 106
(k 9 23 0x15657ca193d07d05315257c27c834f54713d13e49820c10d272acaf8931522425daaa15549c4a893a7a334a3a621532ac1bc2ec498671063f93111a34d4702849fabe3f8cd2da4c41429e91a2be16b485552625242625394954c66a4e4f9661261bc2743581c4508965994116a22c9f1763344896e1620962aa5b8cd15e1be4849313208713e9484fa925892a13d2753101c52925a2d424c9951c959492ec2a64a4b2a622ec32810654d3d2d4a78991f40e2948668874a5814f4498592da584c48669320994846f941256988a9292a38524092599334a4710952c44c4991524f81663893327c12950c952ecb729d350b7095a8e538bb16650429c4d44aa660b31065d8a91420a79524186912b54c4d4b329c28420ca71522cca4962a3a4253409f886538b70a71bc9981c5334d42a49a96212a2cd434852939c27c2acb31b22560992cc9f1561765b92a25612a4f427cb34a45d8aa92b1762cd5f4c4162948a72ca56ce713d095966909424d84e8b31763649692b24e1271275649589d2cc5d8255272c429e3e99a94a7627a4a44da5e25649c968126a48994cd2128e07d1329093127a4b49597613249d3b1b229cad1330772ac5d8ada9e28ac8897af611c53c2dca2848a66aa84d9764ac9a855437aa64d496a8e9481552bc53ad65f41d455a8e4ac56aa654810ea392a2ac5487515a17c116a3a6e6980fe3c88151c254bb06712b4a4b10134388fe3c95a5985b8bb364c5)
(k 9 27 0x4683292e95aa22a25dcad4e450496933484c528e4c44a99226e9d89b28a1412b4af29e59caa87f28625c419334bc959214f49a81361369996e51c9ea4225c5883298a0499be969492625349b94509b16e9e95a14d31457a5627d230648324998649366d94f26297815e4ca465a44fa565242c8919524ecad02dc238588b2919b62469a9550ad1f435931276314b931c94899856d2f4b4a10504db2e4cd0711522dca094f2524fc9c94e14d1234d4b72524acd90294b736c6c8df26a59807f0734ccb74bc9a95d16555ca09b65844bd430f62644fd3914631ca393724e3346f92b2fc28a628ad16651ca69371450a34bca194d26e4b93513e2fc639a628e2dc2bc334a316629c2864aca79b64cc97a7215d4dcb74843352717e2b4628578959061dc4bca09270c64a4399362fcc70b32b2484c697f2aa2b421cbb16918325e4195331c5f94314e6f8669312664e4c10a08d62a415e4d8b5897a825692b1d44c9230f64cc9e85ba5228ca18c1272314c909b15a2ccd339c1272d4bf12a48449ca726a5ac9694f1364ac1b25f84ccbc97e9392d25617e50a721466d836d4f2564dca488b14e136a096b48c4dc136509b606caa65f852a4653cad92d2665382c254cd399b2be4ecb689528ec39951954dc5b49bae609d2a299aae0f29c8b393909927e2a5375e4bf0a726ca792349cb70534db1212ca504a892d53c9f8318a19371b61b6a794ea39332d626eab9552725b93b10639c9597214f4e453453c15e2c450aa214d564690832952b05b9422a2b59362a6a3a725198a02e49528213739ca70a1972504b0a4228c831591dc2b25c86b12a2a49f1769193304a8ee629be304cf)))))
(br 109
(k 8 34 0x13650cad1326498e18e998639522749f93910a04d9635bca582965789715228c5da8613c2f8a18de14611e16e488ea13c2864b8af23d471222548908d146c181b4971bc17292a6615e358bb14217cb300be5c91e27650a863f855c23d3951c6a86aade4d80bc972bf9531fc9b0a30a32de5c95e3555b48c2e42e42e43086b2dc1b4a10b71dc548a32b62ed232762969988353c26c5cabe14f48c508a327a4a49d84794f31e2bcaf96e4cc92a427385797310656cd118e3246292b17e33cd31823346c92d)
(br 115
(br 96
(k 8 23 0xcd4e43f8732a25389993528e3343349985acb3a7a56d310872a4b094e2765086a92b0fe2a4939372869c84941fc9951c2653d50c574939162b6c38ac9535ac539354e4d706ba725ac9b84e4d7494b48a92564c55114703ca7266a9228656976049533334ad94e4845695128c20c4c52b146638df0830950b123c4dd2f51c9d8d707f2ec2ed6728629c2a623d470974ac5899a041a5697ab637cc304e535139544a732407715a9b96527a5d85d8ad20c2548f08304d49f4dc6f8cd0d65d89b91e5089e9ae6989a8c5a9219a4d54314b19a538b88604514d49b87d4f428c9a8cd1aa5353913712a272538cd09bb1a1d44490608350d3d4c45a4d701cc8f4dcd33441fc5a811ecda420de23ca39555641d49589f89e3e85784e94e3024797f0fe2562ec4b08f1dc2ed5d59cc30a70752bc438c725613a21ca125e2b4479521529c8a892f32411e61a4a2ba32492a4e07d31c9296e28e57c2553f50ce3)
(br 99
(k 8 16 0x6f9421be28c9b9292ec9985d85d9be0aa5196223c2a4c317e056a96052ae248a4a93852d275cc56492ab65ac9d892a6624a2dcaa856c5052549c2dc552d6564ad1529793938c2840af504a48ea0d60b795e1c4911d52515eb39492aa2722886b14210605e978c2a820d6928c223caf19a448552dc129525512d49b03aa4a2823793302de1aaaa3a9161acad19e08b2b4a8822c5a8c2a82a8a5e25e22c50a72494e33245341d49992724a6487f1022242825095ab38ea2544788b16e6495d13b2a4ad8a0a661fc449534bcd3)
(k 9 23 0x27a4e45394316a132a099e4cc928793245889a8929390a32e49b3444f559013e588a748c9c9469889588f2ac4e44c92f16e494a3a4213224a9084ca722dcbb08f1324ec29cbb1394ac6789b30c7199a2426a8ad05b87b29616e2243da6261427d690a591e2bc3d861087224b32b606b19ca314716e4f4599ae928a78890ea1752243a977125294b08a7a9a4c4b70b71129c89c94693823ca30b311e4dcb748c11e1cc5ba4a246534a98519669c8918b511609ab1ab392a2ac9d9830ada46ba821d2356454d4b0b72862862dd75272938b19393441ae9a95324a9e89385596e979121662969793724690a520570872964849aa5216e4dc7313713e55a4e2525149ba7205992949450d451394dc5b9321ec3b83f95913552c5d56716e56a461492823a8919335944188715a26453c489252241f42824a9222cca19333025c4505611842ea999354c415e1224da8e28e59a4204a92290a522a4d52ec28ca782cc9d8a79672d62c29da725bc2520aa519455ecad3244488b4bc28d372ae29e9381671669781da765196f16a514c926255c27627ca1116938939722249bab605694625e9c8cd2429389c91e25e5caa619224e25e28aad942569490af204ab89791215a5ca461366a99e69815735435a46494908bf24e948cf1460b9262599214ec54867d4713a544ab05ca463349388918a2465892b015290929354b192713a959569982a5212464c49392527233c144b12ec19ead84c9662565c94f0ad8bb50c4a45c8c513a95895a5e1552c42752f24233cb348c5f98624619e4dcb394926a20c9293b56ca38918cf0a12ecb38a34a49795134cdf)))
(br 111
(br 145
(br 113
(k 9 20 0x4f8ee98a5e2ac06b4c4d11424a4b9131272589590b94840d61743c8909aa988b12443985c89524a4b4a590e1aaa2894a7613708322d4f07517229c9b83aa8a989961a24bc4a92110e50c9ba4e05ca424398e26221c9594324a28497898a965280f29bb3e08716e2d52b0e625648a8e09907e458ab50cb9818c4bc8716e1fd2b2962ac5284a92114e49d7914e249161fc2da908f25841ac7121c348958e64dd4301c56d1064dc5505a254912b409a28e2892a1b44ac658b211c0d42c8ca12a0772543f84b0aaaee328c762c1dd6b0910ca9585692752d43143294132274651acb90bca6e1222de5296e14b294711960e653865a8e175294b94c416ec08bb9372ac3d84fc51d452c52b09faeeb886ad6f4c5252fc2ae558215310b28956f4b08a3a824949d13b15d4c4a2819d4510a4383b92ac3851d3b54451c93a7ea58938bb13e1c4aa94709516449c8305592243851d312862fe3569296d12a478cb1272cc4fd551e45e49895224e20caa972ac899931276262a389da7e16a2ca488b90a108b254bb49d2112708752cb59512fcc3)
(br 104
(k 9 22 0x9c865595612422caa08a8a6a1424bc9693528251d5b1793162c250ae613528419ca72fa574c594d2de4854f0cf0da2ee2e4578ee2ae4886728e21d43022ca753d5519a28e15e0b926a9795552c3989d5f4832c253843b3e2c42e5210a7284698cd4c42caf2282a18a3a4249c1949a942146cf8ab8b7644a588712a4c4588cd2aaa989a86692729cab057d7f4c49a8aaa8e4fc2e42e55553c554590d626251c53a8649cb28b52fc139154282938bc96948469a9e09526abe94d17252cc2a862f212a9c8b92fd3127e55c8f06496919ea192d2665f49a89aac22c254c275695046c841a72296478106a595150c588ae97129d310a73342c4116b893a28e328af9472ac3b850cb986751c54d5f23c5385c96e5fa4a0cd4c4cb05193f2be69c17d8b0a32fc9797d0b917e988cd29c19cb09565bc534a094327e55c2bd4f0be1354c48311e1724b45594e14e668bf21c55c988bf54c1792bc5c8a74845545a4b50bc969132ca8b496a29c34cb9485310991462ac5c8a713a5fa8e27e146484ab19a25a484a693108924a62c851794d458451aaa1462c89694e364b905f13120c66aa628e5f96e958098ad2348b51691e493a42578588bf2e4d5)
(k 9 29 0x53820cd9186484bb8991621dc9589724e5994326e2840529522c545494508565250b3276364971392845452b2e49392115b12a2c24a5431722b20a2244b910e172908ac8512a4830ca08322ca58b127627627eac9664b82caa2a96508b18b2a529598616550ca385f26e6998a16616611606706928547484b1890a5628e968acab64d4b112115351d695144fa562763393324e33a9089d88b0fe5992d2c65882acaea6266a5231467972504498589222a45d816651c989625c851caf3144a95b17624c679a619a6c8629866a81554c4a096234c5189094e4fd472a2364999252fc0f2059ab249c7928a34c2048314514432a86618c726e2b66785e4c34aca78a72622e45f95a05c8a930c448b10de34c5098a0c198aa892928e554638a727e58d2b26e53c989960ea1463584983598328aa0844a4212154c28aa89465dd5b3141d428c6b29c0ca519422721acb092f13a5c87b04398a087314a997229ccb15b34c27447828d512de3586299618a208650ee53cb996119e594539762fcc9)))
(br 100
(k 8 19 0x5f8929533645c8a113e2ec9d801b14c21c52c5315d512942b4272369212765cd4d4cc3582e41755b0d6a893325c23c358bf2669f84dcad2e656c27c11ebb8810535344b27e56d4b0d715e28c6b1530655145048112e2d92610228a578bf13e1429b8a893a0cabc84e49094a1ac9b89da7e5191603e20c239532744f8af26e10e47847892ab6489120aa528508a5242329762ee6982fc913026c98a025aa09812b44b4a71a62ec478b916d5b14109f95a5b4c08518690e22056b0ad34d2f1722ec6b2c24843d99e0b922c4b4811a624c102248be172288b385789f14e22cb91ae2b6a98751ec1ec34c3d9272bc34c7313f2e42993a1020a116ead9162745d91213f50425a518892bcaf8b933cd112d1a22445088929a2940e257d4515f5c49d8af9423442e25149d14a61467972999530890bb13329ca154413a2ee5c912112528298a88ca5357319e29a9598a35ccb)
(br 113
(k 8 27 0x6892255861925504a3a624b43985592924253caf156504378a7ab24e42dd3f0d150d2515a282a389918110a55c4e94f27e5652d147484545311124a4d712d24250c8d1252fc262439492aa4ec0872fd25252489412424b4398af4bc2c254cd74dc2344dcab2e41865585597235c9292f4cc1452dcbf29e4ec5394725a4849b8871862e52b0999861869892d0d74a44a53b1774dc39827d212e49792b2843429296510a244091494579564843992612c2e9470d52846193717e5f43795949c25e0a38931062252d12a2457512760c4b52f097a4aa789794f0862549da82578938ab52cd1186564b506508b254a5)
(br 104
(k 9 25 0x28219a34d4f020c8b126538479a607b29cab56c08f2bd3b50c5f8968a10af13b0ab2d2a39390ab4bc4a9a62d2a785caaa49c5a85a8418b52bc468a129ea091211232ccd17e28e2d4244578b90b091255a4e2c2a785585c95518ab08584b95ac2e4b719f2baa997ea68c585252d272485270b953c2353b055a4ea085f9221392765585b8bf504af0872841ecb51a69fa5624a0ad1022846105fb4eaa8996844784c8a15e43642ad7913453c244a0a4a0bf21c489561322045514234c9d0a70a72ac5f8772c42bc488591b21b25f85fa72284750d32146582bc950ea95891296558b516e24e5d8930af53c043296a39562846682bd2d14d52c3354121c50466a4e418578ee1562e4458932fa3345794e34c1692aca58b71474ec29ca9abe908538ab2d6b392f1022a659d2735c09d22c48887126a396b0720965c85588b2dcbf0bf16a659120af1460b55bc2accd20c47a561dc658d3296176928a70559a65cc4495335c4ac6ba4204a972958559532c24ec929ae32d2d0a89ae106909260b918c4187709632c498a32fc7b096816749cb0a5a418a088319c1d8a74ac29c8f2ac1e58529e24c33496819a958934d49128421c20cb72ee69849cab0ab24c49c8f1a625a1561e52708f22449d6706954492aa66b89a8d332c1464584186e4b91b251a9e0964485196e24c28c244b72ac4b5391965f8be1270ba8b126a558b0a4e15690a561dc26a959a657849c5b92a4d49792529653c3b97228429eaa94b2820eeb38b51265f84a9962862fc6985a99666823c890891422b44faa624226840979184d71453109892b2ac4c4af0b90b916a98825a561265592726a5f849cab16a5d82389324e284418959472aca78969ae0912ac245491321d449a621320d26b94f2ed21354139242438cb49ca789695e504cf)
(k 9 30 0x9994e57c5c8c34ac1429593326e5894712924c25238afe498991622f88319613455d2b172618b72ee57c3288912a54ca394926e49cbf28613a4ec5393525a2762cca7a5256ca99431564844a8d326232ca38bb24e284d7007b53c504528ca9d82993e2dc5f8c335c559b22ec5893124204086930a54c6517e1ae619b22c444a5249c508d325651c5ca4a1a667894819a1e5330794b443a52484a5972131166668af2c25249394128e4852b011251cb14a4ab126254d31760cf2e46689330c132948bb35c36450cc312a28e4497e6a856c6999e2ac9d8bb1424ac6ba5e2b46449b85ca565042fc4dc969412bc598cf2a24ecd31474843653314212d0439722c8d32969585f2ee20c56d272b2514cb0d32ec32c6c85da4a6b84a4ac93b1b25e499a7e10635ca68ba4ac50c50c8b25629a5f93f51c5d84fc5f8be4989989732c23c3a89115a564be8932ce35c65aee08f14722c2d84b2ee4b88312632c15ea194756428eac8ad2563c8ac9472762b53f2c649d5b0508ad9021320caad85d20c0d64089609d08720d45276a385184b1064ba5624c106548b093a25ccb1335646989f97e27e6b8f61321064ad291aa5841544084b8a8ac62e8205591e4b91b22b24a49384ec972e4b104a82e94b2e48351425c6a8832522d82652f19424cbf2cc34ccf30cc5)))))
(k 9 27 0x19c9f84dc9f29410e22c9f12f53cac9722b49384d9432ec6b9420fa12f2425782b697ae29395a24a4ec6293e2e415aa195912f1964dc1d457a8a28a4d9590c2438a589e4ed55021d4349cbb0910aba6e43824a569512aaa78b94bc15a9e8b918a525270b725e65c62a4227e619062769c8a796e55cac88f1965255513f2ec56826d6f245a3174439214f4538b929255d272721964e49fa76045aaaa293b2729b8c32842b4d748c2b624e0a248429e5c85f244ad11e4ed4327232d2304bc9cade4fd2314652c65a6e5f8568a893926c33d270a0a4e9283889f93d24a568a12a45ec4cd3706f24aa59230ad24ea0837aa25b992112242918579432a249d2f0891ac264bf2d4c725618e091a5e6392523420cb512713725e49cb69614ec244b725650897893a4a688bf86384944394e2d55f31eac94b16212a2d45d84a4b34b4418c71625544ad672bc9f92130c4ec1255543592d0fa4184b5492345a95e1424952709195e948618bb1222852135452416e93a4a6482722c818d4f2b52d28a0b22c43b8a72d408716c9d0fa63421cc716e0468c2a289fa723984ea4e648c333cc102bea098307d584989925a4a59374bc5296e53c9d82562ec9794626e9096e28262c988c5325270b512247a4a27c46893a7a35419c494a58b52620a34944ac2456b1f45a8961254ac7314b56c2643b01e4912ba9789d16a56c1f4928a59432569889d16a9f8b60da5596e13d24a50c7d2e653ca70ad12b1f5271551272da9293928659c5554f19224a49d5f21cbf12531c4dc9092925655caa8bf94303e8e20c2a08a0b22282c083e94124413a3f89f484b70a51921bcb6a7610a498af8379612dc58ad60bb50d5306726e22c13e5ba7e4d8908b73152503faae2ccd135cd938c668d3))))))))),
(br 117
(br 105
(k 6 20 0x14709ca8e3f8b12563846d97a1392f53712f2569285ea6a1d258a5e4cc9a87d2524c4928e326e36c8f8264cb2f4528d11c2638569ae1370e14aca523e678ed)
(br 99
(k 7 27 0x1ec0e620c7f1625e8a726649c28e9993e1272c4874ac5a99628e2d499a7a4dc9881025689ba8623c9aa5e55c22c588718318832c49990e1625c85c8bd07197a1d42b4b150c264952669785e93e17a5a9960a52863d9712ae27d5f47c13e2d51f4942c4df0b335c5586b9d20b94bc2b51f36c0b154ca48ad14a4b5271292f45855906f2a4e705285495aa093329e11e739251be50cc912f344708ed)
(br 118
(k 0 0 0x0)
(br 146
(k 9 30 0xbc99e544951472dc9e88932ca6941023e49c7533c47c33d2727ccb0de2dc9d0b72b4978ab14a136047a665cc5d8990f658ca52ba4f4a9a6a53423e528992c654ca6a4215747d2f15a2dcdb18612b30ce31be1521772a4a951d3f27259d272c627ca994d0a950449c49ce313f2a254a564dc2ee95a6612b51c9f9451c65acb195329e4dc998a38bb27227c9996347c631552dccf14a09aa567198618694861a5e37c738db2d42ec2dcb905caa64b4519632ca524cf15a38cd709d1b619e4082b82296e19e28cd72945391f06b91f36d2928219e9a89a9c62b4738df30409b09d1143489f2949594133c5352f25213e2d4cb1862566b9d209f35c908659c609f32c978ab47c6f82a51f29447d332522ec7399201224c84f8e20ee27cb92dc438a12743e95335c2741962654d2ca54d3f27613a9a99e1410b72e45089f2a66b86b9322864fc9c92b29e4ec9b89f4d48502656526a679370cf2d495054c939c69093f2b4091091194b70fa54cd74a416760cd393b132174a695a9785692f2ac10e97a3e12f15b2dcad33a5b49499230c6d8e73640ea07522c548a54ec9585293e27ea099e4f433ce31764a44ed2119613b32cad23e49c2b4c91be1be978c316a7082052111f2cc51c8f93d256a192726a09932cb712a09b1561a4b70c660c4391f2a64bc4f9b216e51c8f854cb725e448bb3245381562dc951769a9412564bce11351321120a64c9c22846c91f12a27ccf12930ccd)
(br 94
(br 143
(k 9 25 0x4e49a8245431160a511615612c678fa9c84e44e54713549c6b13a489671390a55241fc9b9471646789d18c0fe29d3912718ca39675ac1ac56d4727ca3147051a6a4c49693d1315249ba722144e9666884e5433346c8e30e355c1ac6c868a8626e96896a8e62459d4107f12ab8896aaa484d109693222d512424e93e4dc5244c8ce25a3f85dd474e4d14d414a96a524ac3a9461cc998831c69789492f1c6364c913925a5682b238aa206b25a12a0eed88674d41a57d1625987f15122c9784fd3525a998d91551334d4bd8af274568a9264db1350971061064d8594550fa13a3a853a6a2945307b10627c39829c5526c274635c44d43d03d28c51cac89d14126c6933c2955d04dc539460f22e45513629e1eca095214650c670264a91e44189b1a2a899e2c49e87f27ea28af09b3343449aa620a3a429a93f272574999b626a28c136274cf0f24d54125e26a5787109d1fd2d16a7483193117224426a4893928c29c5ca86324528648938c918c3d8ab5ac37818cd121c2545c890a8628c6492b1c6978b12b239c949be38412f2e421c0b243a765889f097a6660ca193a12e7487494e9a8489422b450c2863f8568249624a916504286508b126a2d4ba93f2444d83f95228c51c5713e11651ce308b13e2d4518a91c6b383389510e4e84e84e90e2823d82a93e4b84384cc9f57ca74f44d4cd028ea1ad62d46325608b274a90a9484555450a94ec2e268d6b0b12d4959793269383c92712b2a53312712e1165887b0535049b33ccb)
(k 9 26 0x9989689aa7e26c4f8a926a4ec99a7a58a562567194509537ccb12b2764bc4cd3d26a9082666fa8e4f49a95329c2aa10e2f29694551ca193b25e2dccb2524f490a4e1c69b8b5a6212b274e91ce13f32ce11211524ec9585ba7a4d4db12914f1b6324a38a72621d5392664f40a34c5394b44b52f12d4840ad93e51d3105ca62909434bc9b92925a4e43aa6a1732662d497a62242bf9712c613a4d49092f2a21d5552722aa9694337c274e93444dc9e9b209d24e4fcae8a7242688d92564a4658c91c238ccd0a88a91364d465aee0b912a2d53f2dcaf8a712e2824cc5192d15250c9c9532a257c9aace0b295f4844cd4129a5649a9d29b84cd432be0cb4ccb716a4d5472ae1334b54f1b615251c27e3f89baa2152a28a5504458548cb116998aa8aaa82a18a3865a669a86594e26a5a80fe9b946a78a794126c29cdb4ac2dc14a4dca39462dd3927616a28ea18316399623a84c88b20c1549f14616a2e2a2a6665820ccb26632a5a8a510a53d2b04c8a3962b98b9a565943d94f2a628c9b95716e9a8db49c50c26e518994e46da620a326a51d2739ccf))
(br 102
(k 6 15 0x13227c9e93e5b8a512a2cc9a8949ae4ac264a099213a618e314e1362823e93514a2764c8b514e30ccf0cf2564d44ed1f29a38ce104a5312423a4ab26e30cd1)
(br 90
(br 112
(k 0 0 0x0)
(br 154
(k 7 22 0x1f44e94729a28e9e99649c9b847d3b28e10eaa8c32c4a69962964cc93a7a3645ca562649889f14a2dc74827cd938c27c5ad1f2a618c54854c6bb2a51c4395534627d2726250432a65a5630c5546195328a5445d93115549c4f96361c47c32d2b2be55c0f665a4e4fc5b8c114a58d330b753c9b99e37c1d440843a52688db)
(br 158
(k 5 17 0x4e4cb18ccf1474ac4d89f16e49c979312523643649488716239c5b9431666b8df081344618db)
(br 162
(k 5 20 0x998584cb4ed470b72ea9ca4e27c5d9312c64dca08e71663649792b25236c6b8d1)
(br 166
(k 6 16 0xe72563049985499e4ac58895a661dc4e9531b2939963a4618938b737c2e45896528e50c9d93113a364a48b31766b92f0a53443a529)
(br 170
(k 5 23 0x12b28e4ed431164ac5195349c3889b16e23e549964dc528e30cb3046c9331864bc9892911f37c688db)
(br 174
(k 6 10 0x28e658b733c6d8e725e6793325635c568e91b6a087192b1be4bc7383047399e8f8ad4e436c73a621b647d29)
(br 178
(k 3 3 0x1ae344618db)
(br 182
(k 5 8 0x718db1be39d4713239c948df1ae36d270e72922946d93125237d1f)
(br 86
(k 2 2 0x5d4618db)
(br 206
(k 8 20 0xac9270cf47c1684d26e4bc5449d14a0cf47c9392b25e0e23049d14a634c2a92174368618fa1ae47c738db0ba1b43ea6223e39c978d71b21b433cd11b61a22e87d5042ea6546555914a344a081a5044c8acb2a2c4cf0e32dcd686894a36c1d071aea364738d11b62942d0d0aea1023a9590e32dc6d8ba85a2943d0cf0d149c6d89a19e36c739770691022943a9b131a0442f94954ca097561436c738da179266504a799e3446d86c9ae55d7d0a199e5d4368e90a5344988e71b68f92f0fa17539)
(k 9 27 0x47c09a678589ce5fc618991b62946b89f49c2e849d4927495aea0b15249d8baa3e4cc959955449786d8e31d227433d2b25ebe82dc4c99e47c738db4c454c33ca50ea1536a436962162e6868ab20cb1d473a3e23e49ca78d15d49786c87394a47cba93b25e5643ab4a2ea2e42e42d175564344a50db1d49786d6b43d996ba93f2924ec4dd711829395b2625445d5590b11b4998564cf4ac5d4738db47c5d433cd723e1b4b08b9186344738db14a1e839d5305f4eca894907a0ea544baab21590b4b102d182158588da58dcd0238cb182678fa0d935c959591c656c99849d7547c5d4449791b23e9510dad692f65403487b57c9d8a549ccf2b254cb089f28e1ae5b86d1c64c47492f0544cb1c65249889f25e938fa3446dafa1753913b1a22dc6d8e91ce27432d2b2624bc4dc9c9312924ac3692f6145f57524ea08748db23e3452917d1ce53c9b899835ccf4ad410cb2fa5052706da4e6549b8e75249784c9414c44cc33d47065aa2505272964dc5447d0754c4979496144ac4ed491ce47c9b8a525e5f435c689491b247c738db0fa98868a82ba8658d71b6344978658991272dc8b08b2543281a57514a1723a86b43aa4e4c49991f2565045b9166c4a492f61439c978db1a24ac430ba86a2a256ca993726619e8f8d165c08852a922860be459513623440894914a1e833c68ae24c46bafa19e36c950ca4bc1165452723e4ac22c5f28252497b0ad5895b320b718c1969394f1322dd752a210c2c53726619e22c4389927636d2b14a4bc4d03199e0cb33cb126227ca08c325e39c7d0ba0d71b610d5128266433d2b15147c9892f1b436caf0cf1b660a721c635c6d8d14a58d))))))))))))
(br 86
(k 6 25 0x19612a959452922dc649964cd2723e2cc9c9211274ec9e92f0a9304988324a09452629793d14e4ac909b625e6f8e30e309f10e2ac5ba426b8c31d20b14b4538e3176708d9)
(br 112
(k 5 10 0x38c952822425281d4cf2144ac9f93b4b494867a6a47c97927)
(br 82
(k 7 18 0x51caa860a72594a08991922ec5892f1ae256908609b616239c5c9be139344608c928a4a51f1c613228c4e4609a213928ce71522c45b99e30c2c41729aa3e11f11f2c4cf5141f48fa722cc2a52108334426a26ccf2723444e87d304618db25e4a4e9)
(k 9 27 0x6d853449c8f8c31f49925e56415239c7d19e30c448994d428ca68a94a4d104cc13e204cb1f4b68df23e7392d27a4dd270cb33c5986d1c630c6d9621c630d2b1d20175350fa6883a89f1324cccb39c3452d1664ac948b71c635c678db3046c84d8a90b31f43091f0da37c6899213214628d39534d126a143344309664cd2925e484e713e1be548689721b6938979564ac5b8aa8d10db12d1d4e70d1224c91862566b8cb1d20753449f949256224539290d14d4658db304142688c133c28c6592f0f26c90a0286a3971304cb39c958e3071a5647c508a91562dcdf09c929304db1b216e14722c2397327629c99851d332dc22c53a561212f22dc8b2e43c843893a423f9961162c432c7d14e4b8484cb24e2dca91461b61c69589f1ae4c4c11272be5949a94f23e132ac95327636cd90cb39ccf07d0cb1b638c5da7a1123645da5a6489c8e71722249b8db0ab26a2ec4d52126e36c4f965264948c9344950c109937c348812422c427c2aa26aa3a4e24297890a7e47cb103283a98229cb88b708327ce71765488914213e5c9964ac11e8f9b630c3042253d2924c4958db1722acd71c61522e4116ac893a922643064ac9526625c4cd271321dc47c9f2e4172a194216214351caaa4e29ca9099a5660893986658e71a21ae4d4688959360ac3192128c3046b8b92dccf13f27a4cc50d2b2ae53c9d8d70cf4d49892926e47c4dc9496e39c979b212b136182998b726e2ca26c60a3e0fa056a094d2a4cf1661029084c9a24bc989291b674836d411a24849892932428e2baa1961146304ab8b70b918635d270c153c08a6094227e2dc9d94f1629993723e39ccf0b136c39c4a91f37c564678b90c139ca494d25230cd10d125e2ac5b88112a5544f92b3240852044f99e748d94b49d)))))))))))
(br 115
(br 107
(k 5 14 0x9913c5a8734851f1623141fc459a238425462976608264c149c57939)
(br 114
(k 8 26 0xc709a93b2e25349189314698921304b695d27a5acb295f3044c49993954c5596129a51c1b49e8ad29a9291f276504969353844ed291660ad2529189b12a2dc629860c348c559be12949c558a98949265a84e81ed272b5330ab2d2528a18b514329e9b8a685345112930d310514fc4c46941ec531514fd292fa5844e8be1511691d430b1652894b46999520a549c2547f0932b44cca915d2041cc538df2acc132c24a608bd25a534528df2765c8cf08118251c4d5492a2384266528c132c50d3d13919694840891252968c319e2d630d230e12ccc9)
(br 97
(k 6 20 0x11f15b3141668f9622465088f97236c749be2f48f96b37c37caf2ae3b467891ab65449c92125a32ca98e3276324999161211eca3)
(br 111
(k 7 21 0x36c2e2a39b64a44a9aaa9a4212a90a4653ca39252a6284bb25e49c8f94304a8a125e47d2124a49d3315a2a415a484bb14a354a089308b2c456c1410d529654308b1afe0eea584b2426d830936628588db32c18a5997a0a72a45e9c20cb1c248d352c62b45493925224e4e8bd14e5c8e9)
(br 96
(k 9 23 0x144538b103984e8398e24f943544a389927a58c4f95f2865d8b7246909aa1924087704c9592766a85516e24ca889e9331474854924e4a84f890a6a9f8a49520648a74d4950872641769091627c4e4588ae96d1332744cc9194e2b5471331920fa274a74f46cc53839a665d9522f22ba5da4e1625a99607d1fc53812a92af624e2a44d4ad22cc91324844e92d16a4fce309d099354c504e5334842425353327c2a422c0969163295228c35932918911262be4f94d12509913ea4a8e5d824d2d13e8f8ae8ae96d0af4953912753491857a5e04888f5b49295951cb48a3aae049ab2ad8b6a3e9c8c69255342b459c9311ea8a5a2da15abc92f2ce24a8f9692b25453f0ad9254e43e94d5840a54e44c8911b4be87509303b29422c2ec498ea1622eca5244519594b424458a9a255491272c6a183c8751322554511f484e302a65ad492c2ad94b312176ac93d4b4c53843a471832d3307d2c4a9116262938719272629286596a29216a204528e31fc2a9250e22a5510ac94d2b4174e9314544c91c26384949905b19613a5189327c1e84b11f27a2c84b462a922869290623e49c4e463a8e0b2ac85255924abf89c8ea28ebe8a486293d5348f9433121d4beac65289c84e52d18a4c9223a4156968a6a7252492aa215915918a5f48313b27ca51221d44e432c5193e59c45a9a0eab884e429c9f4f44f54d050a9a3a8c52645744e52d2e21f4814c41711448127609d93a4086927c0e49e9565346281269e8950f4328791420279724993a0fa4589103d1432722da662bc07f2e49d12a22c4883909310a3c8a116e17217c9f1d22e8ea12227458c8300dd63276b48651960d65193e1fc50c8fa721564e52d0498ba3a42a49d51c2a4af14252a6a08b12648d472b24c420d63354d1)
(k 9 25 0x1294dd8f3449892127e1d45294f2662a48f88d1c62f45d8ed1c20c92967186492728c598ed18a2d4428b128e26c558db0db19299a5e0e34bc1c6519922ac6d8bb1c2ab83b4a9038893a823a9332926489493b2669c86496229a5d8ab14d18a6d9310ad9c647c50853ce352c5786da4e24e9493b0ed28c4a5330db0e353cc90b32c4559314bcad0a11b60124a52524e96d27a9c823c49272a485193e6888d1da24e24e5197a0ed38cad1292c42f62448f1621222489d8e235e568568aa0831a23a8b111e428428bd91e2381712bc5e9363445693b0824cc7511611a499421515049993947cc91c292819cd112213e52d290a54e46d8e30d14cc344a915a24e978e132c0928fa1625a9330ea4a440a5e2b47f0b11331f45a89f1021bca90930fa2c45586f0e220c5b424c7b19615255a660a59629788112f102afa4a14f2c499a76468a89712fa5244cd4d27e2b2988bea5a03891aad8a58578f6409310812c455a52628e13a4c7))))))
(br 113
(br 101
(k 8 23 0xad15f0912aca38b73945892314f3047489081a1514df2f25744492214647cae9850fa5547527a49496a6231cbd1da14548c6395d4ec5395929e51ca292d1567294927a2969592f24a32429e1f4ad13b524c11620df2f4589da1ca7494a26e21c504e527a4ac9289893b2a4918991621be768729d236c6c95e25e0568bd4dc5754348d4f1555649d8bb28e0aa891544338a88ad22cc726a2a44a84c94a2bd1f18234c162a793726217617a958830fe1312c44a93d26e4889715210e528aa956919be099554a492d1be5649893b1234aced2e448c17a72a6e47cc3)
(br 103
(k 6 14 0x34c708929924696526a1943ea761a49696510e4e8568872b52512d4d412d4512523469a4e0c0916438a32545a8c50a915a524e13046b8c3)
(br 118
(k 6 18 0xbb2e410e5c9592b44a93d0a5494509312764ac34d2104f9464dc95a726984992e1465a88717649ca692f24a2dcc515e36c6482f4b29be0df4acb52764dc2d5230df16a9686f95e4841d4548f61be3886fa4a2dcc3)
(br 97
(k 8 25 0x47c1222e94711f48c9502e89547c548632d447c9d08f8ee258670548b18919555dcaf92215548c831dcb38ac898a46296a296321c09121c98a461646f57f1064fd4714b13f5649897119c51c13a6657b1ab2864893f1432ad230b558c92a4e2866ba4e594c79512525ecbf95b16551433ea285729a49d572ce28ec19412be5acb1a565e9be04ea3e6f96e384748c914a3140a94a49185a83889d2445488352c4b8950b31ec52cb937c25a3dab604a8af49cdf16c09147c0c62952716c2746b059a92afa962969182951f1525647b09156cb70df17a5583585e91f224538af14b15e51c9112e7482bca481c459a4e5e91f37c1526f82866fb169198f3261bebf9470df57c37d25156158a293d2424d49694724ab582e4549beab849cdf25a55c670df17a3d93722ce5)
(br 98
(k 8 19 0xba5083e9265249da722340fa575453049908917c146b697d1763046913b182589a60fa9294d13d04954527248cc12624f4638d321c64a4e056897855146a889d11f4fd3b09f0551412b4b89391029d8f609d4ec5ec38a3e57c919760a12ed2731c26e2aa59cac937106a492b5145545743bafa928498771424681a463a76284ad30415263a524c42722ae6087d1232569da8a098a569ca7a2fa349a65284e458440a4a12127c5091e24a5b9b21b25d85b8da4bc26e9c92f31c1469c9a66b824abe851493574574ad3045e95527a708e5)
(br 100
(k 7 18 0x14a15a36c14616c6f14f24e458db4bc504c10a5a4e9298e11f24a5695117a908b702d8a131c4587717a548568fa28eb584a8ad0a92f45b94e24a2565e91f10e25d2513a52cb7116254a888d04593f2b497a6a1252f42f49d15a2aca31826c89c8a52ec304e5)
(br 96
(k 8 20 0x5549c8bb17251c9594a2763d89328a4c83a8a52843e92b28e17225e9588f9069a96a1be4a89a8a52dc27618e5c94a2546ca5a2c408731ca507d1ec919472b47489694f36c16a3a451d2f5b4a287716e49ca49c224e2645c8af1391a61ecc707b1d4568638de48c418bb11f24d3b3065ac49d472944dcb7093a766c8df09b94a1c4a78b711a03695e5284ea769f8b3057952569b602085694a15c4fc245275244ca8e498488f62bc25d23385250294b931ce5)
(k 9 34 0x2ae5e4ab22d792ad3124a5742d649a5aa983d96e8f95f2822f612522d5351cbd37cad82ae9297aa180df0df22d1f24caf854c9892d24a6f9510df50cab0a3b6a274b72f46d95b4fc588e91761ca9d806acba916a99432d25751f16d4b45b5291290ab4c49694158cad9be4fcbd1462ed2f0e52e43952b28a4e4d700082559162641dc02cab0762cc1b84b24c2acaf0ab1ec3f97a2ed5347cad92f16e6f8b135c0bd16e2ec4c92550cd74ad212462d49389d82b4a505d90e29e2ec9293527c0fe5688d16a4d53b143155097a821844096f0fa2a86727e2349aa760b6294635351224389f2641ed2704ca5e498d72e51f055c5693b2924f54f24a564a287711f01351f26ea789da4a1dc235451424c89314f15a5649d92525a528a955414f55441921264df1ca35cb9052a8693a4613e2be11e0962b41ec9907b28ca5051a8649a7622c096568e514f2864997235c276b8a4e8f95b03994b12c2729d9251ec494af15f22c2de37ca195a938286a59412b6978df02822454f50c9293723e21c8b0f61ca9d9272b4b908f35d232f46d89f8544930b52bc438919221dc968a109f2a453cad4bc48cd73a4c705b89509584a9225884a9762565084687d15e4c9be122498e51529185c92529448cb527649c4f9a626e0978478672dc132b1a762765a4af953272ad90e163484bb256928e516a93832a10e04b2dcad2f62ec096569569289f0a985695627c9ca4a4a4979412f42754d27a2351f1551d4b2a620bd16e4aca9a3e9394527639491028d4316e90859826a3893a34c9f17d2f41fd532d61662c44f92627e09d091162b5863146ab84fc9d5dc9ba565ba4a13e28c494b11420b6234b74a450c5ba3e6b8db36424e4b44ac4ac19c9588914a5b887276a389f494d327e2b45e92f24647ce1))))))))
(br 109
(k 9 27 0x5ea4a698b91a231c978cb1922b46a89d2422ec6c830c690479865345484a54956d450589864888706126c2c47514508d4b4639530c54acac8aaa82484c926e1452144ad2935410a1a46a85486395a0e64b91e0551648704b9771cc5dc9f89bb52604690f65346a84b59d514a10551371cc14d81554c91222cd3501649d08d2824d4731540ea398655b4a118a2645399213f14525ca12b25e4b38470d62ccad0648ad0a14fc315451cc559291320e625cb1112348a90a718a14e4692909d2c40d24ea5a4d8a592249490a5e1714b45244ad3726608d25e4ea5a9a857c42a5e4b54112d5b425c4394d4b4958e64cc1ccbb28227a5a45d897aee4fc4ca6e508195450438e60e64d49d164b084bb1631c4712d12e0769593323c4a4a08b0aae5cc69c9ca92628979411653155924a11e57cb4937484484d52946884e89b82a87510a25a528b227a56c468398ee29ca107713a2489e89eae226ea08ae2aa2941425055762c654bc0a529c18c975e45047301a8a7873615792426f44853f4dc4cca293719461c9baaa9a8aa9a22cc1929092528e4cc9591e2ac9495e135274638d515623c9b87327a2449c92536413f36490a6a4a497a6228a4bc9592912a494559c26f8c1025e5489915a5789a972638d711a0af0f627c9c93728a4a4388ad53c548b13047089b14a3146a848ccf2564d498895a425149e92d24a4cc554c518e698bd3a41529994525a2ec908a50d51522b4494a51862bcdf1c22e4ed)
(br 118
(br 103
(k 7 26 0x9095710a26c4b9290ad2853b2e649d2f14612f0792529d8aaa4e5685097622c4da6628a0a3214ad2a41425698a69825e9d867272214d309d89b9124e43588b10a69a4e32cb52a650c28499943394918c913214524a5c49c9352664a4a8834a429d9732d24c454cab0ab49c358cb11648cd90102aa92f24c554cb1423242b55f36459893a622769087b11630c5289b1a64384a49189192924eaa935127246568bb2626c8a92825c8e1)
(br 148
(br 112
(k 2 1 0x324e5)
(br 108
(k 8 20 0x3c9324982588b2dc6a84c4b7157354408af8ae0b71aa9d8cb1463182ccb71aa37849aa609d25498916276599453243594b1964e52f09349c73059a4a2b4ab13e48c1232b46a8aa996939251554c41694eca29314bc6a9924384dd2716648c4ec91aaa25eb0925262348354a294212b3545b9394ec2842dc975b42640631d52724627cd527232c5baaa0fa1aa93a7a0a1177564b6951282534918410d2aa84b850a761a5c10c91592dc2856d1565989cace192a289f4942ee9187d1265044389f11a15148c9906592a5245ea5e17f48ca11533243249593326e5b84952f4ed3126c2ac9384faa628a27a9c8df1aa13132c9c90e91811a6596924e4fc871aa978918d524c554988592dc24d3b2e45349f86aa761411f4b709d48ccd)
(k 9 26 0x5089e8652552f2644e41423985d4a51752da2ba4a912b08959435152f0a1a564853d2aa1422ea4ed2f49c4ac2564f45d9272952f13b2bc25c9f264ad04f81cd2f15e3d95a5545188714a5480a1124ad2942845e92d2ae4c89593725c55531272629a62ac2a4c724630c5c8c909d8c52469c8998d305ca7a4952328c618c90c32842cc61055ca58c92ee5a45d94218491a4a24a4c8929024ec850a90c307d2b664859912308a08a22645c96e02cc891811cc4cc5c53b5ec4f98650923172264ad92b1066a82ccb7484cd05293b0a5272979a61a6638b932c2e4649ca0cd262918831364cc598930e513314b48d25172354c317648417a0a351ca548c7289318665895856a5e1375dcc534cdf09e8529550c23556112513d28e5bca149496b025e4b095d16129aaaa9e102555b107d0c6a9e5dc53581284b0b220a11aa9d8a215e2765082054f24a208429255e42845b5c44ec215755041120a50820742694d204792bac08d2887172b892d13aa28194194692944f89d11a5045092d26e908524ae9424e4cc8a48248ccae211a285812725781d4675842bc1dc339371ed8717717656c9d88716110e4ca7e40857945484554469211424e83a8b8a4aa0ada09914a24c4f92d284604968aa8c2a48512baac99a2b46293118632ce9)))
(br 144
(k 9 31 0xd90a399a4f4a32764e492821ca3850a462a49992f256529d2152618cb0a514d14a22c518a927221429cbb1869788715e48cad12f4c4588e519231415a2929d94734c5b85a82d4a50a5594968ada7624ca49431772b6a689f282668ad3a40caa496212f1d21d24b9a60a53a4b50e928c2b4a129a4c4588a39769584fc10c973a5230a349c658498978e62762ccaf96e27c4e48728648c4ec8115115150527364728668572561943354927a494988ad38416e728b114334c548cd31457ca492528e48c629311ca648d151404d04d1652953b13b2ecb598715b5049f99a748ad1624bc9992326249c578c51be30a13e2045dc549d25281ecad162a2897a6a14a2243687499ab4824c731321961967494a0713a46d2d428a27cad19a2482b4e926a2545892e10e598c51274c40ad29297a7652c09f284ad94a5dcb69454ac4ed3d1452d274874a6a11a37c15ab1a5e628aba624cc570294990872d52f12f262af86584989516a4d4ad2629d93d05a8bba8a979d24cc9387489f3344eca18df3146534c142748348d32a4918b130c055d3126d2f28a2dc9eb7269c56d5f04c4ab88912e4ca5e2dca1a762b44e4a1a4e334d91ca9b84689b28e5289f16625ca68d11432dc9a8a329e28a3452514348c9589529218b3a4a113b30ccd0cd324588ad16a02c92b2dc649362644389f1660a126c26d2557c568771465cc9193704ca462344f92f1469385b99a6c82b4d932c728d32740b395726c5694326e9d84ec9b57cb58b5a4e48cd90d932c3e8a31762bc528c318b3844c4df18a3a4364d12ac01d4af1764ad5f29298941344728669b2196938669d2384c7)
(br 146
(k 9 34 0x141324999391c2a98d112f2a601e48914e6489729a2045d93913e1b55316613291936136939b20d948c1361c440933246a4825652c730918e62cc9b325411765642d258c8112d27abb8a5881176a08b9ada14aac9d22829c83a450a924c874874874902a0826ce95c4ac93912b30ca918735e264505792721acb39550732a432ac229a2045d93f3655304c8e95a4d10b08e9096a9a2a45293f20429d412b24e55328e21c618b7384cd0649be204658d11412a61422042652326c26d273657d27e52cab9c21d252879385590e12a43a56b10216e958709762965985d8bd5a4b085d8b35242052311a1413a539142364938e51be10a988ad16228226c2822dd3113b4fc5488108125c27e1ccb72ccd90d92ec166a092b17666992314364cb1a2a2825a5d94b3a45b93528e4ac6285bac24e43654115326c589311be3949d84bc27d93364548b11be918a796d2464ec5d93102b9366c9a249c14255ccd30c1366c9969b84d8214c9146668648ad146918389ca4e44c8584c32c4598bb2762466893119627617a27664a62296c289dabe2929f898a9a2cc262428cb48c4389f24e334d9017ab4a9a20428440aa64e41465e9a2668344bb5145bd231624ec988cb3a49d01e4aa89e2a44584c4b713b282428e61165993f3249589f1ca192918a30fa2bc9c8bb18a30c1966c9a23a448ca29312b26f8729c2294ab03385a4991964d8af054d4b26d390d12c45ea624ac5695929e2a46c8e50d133433452c812622c4e924e384c70b1192064af2554324b315a15916e4d84d92622ca1083256224aa8c912a2b5414ec4f813b24ca125e2a64f93632d273646385894a33419a57986344d5)
(br 150
(k 9 23 0x18620ca496e26627a648c21265c8992462045085644699a49ca11069d8812b6324d50cd4e41269d94713e28cbb26232c0b330c9d064942a9865156292449370c33542d4a52721392562ad2316e4cc4acc32864bc524c91765c8918b92a42e49937c6285c92331c15e354668c54ec32cab146072919492664ac12a6a9922cc618a91231869c84a8584d5284668b327aa09ca0959962553b13e4cc0df52cc52c651c4095b28617a9593326249c61a6e163284aa94d2620ca9593b10256ca19335144dccd12f2a4639a6026c4f953664590b5166549231455242d413e5aa6e2142149d246354a10a11aac08a983d8d51472eea98a11492725152356c584598a994213a6aa760f648c5989726c8108110a6049d8b50c712e4ec990a151cbb09728a4ecbc93918e5944e84eab24dc6a8e209197aa281ed811025144b93f176a9965504cd196152619d236426e2e44aca31964bc6a86d14a535592924c426c2e46597621c24d2b15e2949989c85195e3398e1769d8c31b268805791225d533a4518b704fc97065224e95145299a32ce1)
(br 152
(k 8 24 0x5d94754ca192b29619630eb49554e424d2f26609c95e338bb28cd124e2f4c716a48c09516a2565c83c93ecc827c97b564ac5b53712b48c27d99274c3841a7e659b20d131cd504dd3b32c939332562e4919ca30c628558cb10628c4992726e4bc5c861b261962e44992f54c5d8b30ab0af2845c8b302846751c24c4a8794e455996394296618ea20d2309316215e9191250c1869185c92349c2e4bd2924aca994d1122ed331320b24ac4d9b23a4df0748bd4dc4bcc72de0e9146554c74ac28c74a6625ea282b8e93146c92734c708c9)
(br 154
(k 7 31 0x49946384c71863540d50ce4487b0e66a9372cc4ea76214a68a32966189b2866692f25648ca4941162544a28b91763949394219a28a49c4da466c8e90224ad92b12ed08b312f5043a57118e49d3712b6040df4dc74ba2a88408c72c4534638e962c31c748c51423289d8c35bc2b4a08a1514d305b8a88a68f62c52f27e28aa092337c668e51022ac708a09aa648d1)
(br 156
(k 7 18 0x918a792b1be658df1462ec99a8ab189f1262acb0933365592e448ce50569b21be5c93d49c9d89b92b24e698d502829192716e519724eccd12f2764cca79a215e3345c937276344919d204e83d9722a817aaa93a2e4950bd2a43a9be2249d89b9a6394748d11aa61858815c6faee53457a6e49ca9923156354408d1314334e1)
(k 9 27 0x14326e69a5e4eca68b1a4604e8d3166619be2c69193b4fc2466f86f8c3534a8a4e123274ae8812c24dd330a39a6638e506f986224a68993541aa54cc30b89aa2c2aa96d16e9d8a69532a404aa666a93728454c9b952ac89910248ccd12f1aa3949d9920cb0ab2a228c48cc34acac8ad37c51cc72861be9993b1922ec728cd2e462829e6598e4cc31d2f1334dc918c50933346a9d234427c5b85c95511249d2f05c893aaaa896348c508d119a4cc9d8aa89b534d90e53844ac4bc959722cc938c937c559532764dcc318a48c37cd518e1be32491899172668810c72c4334579772b22c4a892b1967485a93b0b312b296224af94327651d770a51669796929a30d3714d4cc30c2d4cb49c2aa5a54729a57c9b92731cd31a217248c939b2385490a598a0894bc549712c22aa5089f28e55ca68df4dc2b463a662046c8b924e2a62aa9795f16e51c6983652f12656c5b94714334d371371ca9d9960d34cce90a792718e51ccb2f22cca18a91421726f8e91ca31466a460a509b98a544509734bcab8852b651c6f9a62e4918e919a49d2b19238468a8a26e54c5c93b2de194a28c70c33546882963a56126e50ca29a61a62d4cb0ad17627cb18bd29a6c832d6126e3545d95d1b25153b1923852f1560e54ecb18a926650c6f86f992334186a68cb29628c979a61566c8e149c33433472ab636456c668659869b89b92e19637c74a7e1863354d0df2ac329530d90d94fc5d8a529a384648d12662a46697224e6a9454ac1812da508a511253ca29be2a4a48c7172394055996a794d17aaa8a129258c9d893a8a6c8d119a324748e148d410d50a98e6354558a4972264588959966f8e50df19650ca6814a62a56534599693365fcb1943266978728bf9372aa58cb128e2a5451615bc939a61aa334e9091a8a5b4ac92f12321cb189b1665349993b19a49cd91c23453d)))))))))
(br 116
(br 99
(k 8 21 0x6a9490d54b426629c16239a6a4c497a9611a999434ec629aa156a795e12d1874ecd515eaf826614312d4ad472c49d2bc25651d4f2d4cb0e51431433954f2664bc9daaa2be1265793b5142aa5a93121c9184e84ea8e1231c4e51521474ac8d2be4bcb90242b693b16a53ca49264683024fca79552356d2acac8664a493b057ab24fc6313e24aa988d50c90971264292968988cb10e50d3f0cb2749286b29a14d2748d1125484998a12613a5592116a15e628750c526418ab68755252905657950cbe8b5354cd03d8af12b22454ab214925621cb88a951c284ad09da5e6047d2c46b53512f162408132978a12c48d18a11a3023143141248729aa38552c4988610e20da508c1172204930ad18a17c9f1ca1321ec2d493354d314f2461260934ac918a7ada3e91a13b574918ad182a884687f29248c5892b2d40d64994f0fa23c518ad13e6984c4b909f2846085195a1fc55a6a6b8e1)
(br 114
(k 9 24 0x504368ab12e2cc2e42dd3313f1f49b26e2e2284309362dcd09451522044e9375041844e8a110234851c284b319948ca297a2829b94d122ac823e4b4c09635bcc689baf2a088923423455848834846922a491f2dd29494204102a593b05ca820b61d4559492665b9650f6bd8998156929265b82990a1dc5782ccb70eebf9372352925a988a51450bd94f2da5585589f88d25cb714a668b504eabe534aa93524a52c969294ec2940fa52a964b4a08a105f1611ec5299a29650d290a58cd295450a52d42942354b08d334a092d13a2845a95e9989d89d14226625c5091a5146694116a9b82242f94912e4d85e44e99a928a294a5e9964ac5040b14cc9b0de1f49ba7619a548ad11a1371f4a533c09b53c9ba7604faf64d94f2da669820a694a658bd11f26c14a65ada5dcb18ad1822e498a4219619e488a310a1312344ccae94a2628f8cf2c65482b96a2b4c3048ac22ca55c9894f2aca988f25a274a68b119a6284c45544d52d2bc488528bd2624d8a284d96a5c8c9a669084ccaf941484a191f58cb6959276334d5)
(br 105
(k 9 20 0xc26a89196a15a132535a12666a823cd5334354a516a2ca53525484294294b51c21335e4d54d4bb0d51b43b829454a4a2d44dca70cd2246b93e00dca52ed371ae12f0bb1674ccd527a908cd2044847724c35cb1024aa39524cc4953d1721dc408ad1474b4b11aa9585885886094a4f93113218248c29c9b93e9a89bac22a46692d1aa6282842da6a4f42de9d84fa465889b84ba56a885154129e99896830a6a2e829c5bd372052f02ae60a6e9a8b7935242524a7854aa29185caca18232842842a765889a8a7a5697811443a9e4dd251372664bc90a9a468ab858a920a2a6e589334ec27c60a6a0b148c4fa9a0761363049f27a13915aaca560769985d8c69782bea2962b2897885085594545351370fc214608811344cd4d2a4a5165022a7a5e499975204cd16f2e617626c958cd4b4525512ca6a99e08f2d415d26a5452509229ca516214a5345895d19427c574dcb088115d2aa2347096533427cd70c1314d1)
(br 96
(k 7 20 0xb34a4998a9091aca20436b4a26c50847c9d87d0b2b2a662cabe8514a91bc53ca72942ae11a5ca76a082aa9994a14a3e89b282235350a92661a4b899a678949a226a5740fe23e279a24e4a994a4fc9589d16613e3443789b33c589ae09d08f8b6689ae2cc96949256484b5016d5b04fac65f425a408a52d6555a5524cd262544b29592ba4d4c509694b2fe13d204af292628772ce25c5292b28a23e9093112f334e1)
(br 107
(k 0 0 0x0)
(br 102
(br 144
(k 9 20 0x12d5244c87d13a1662dcb509922451ca6adaa997a294a2a4a24a3e8a684c92358ca2b2a4ec17aa393b5e4514b30ad94d1964b4a9ada16eaa8b2a7650d411450b6acaa085284996e4c82b5652cd290530932ccb54f40c409f4b4d5282a1825e2b99712e4d93709b1292053f5b44fc4309b0d52641044c8571c43b93a14a26c6a8a18d526415c5987d1fc3b95e5d89f92d2ae708a09311652ac5849895304eaca528bba5214a9f86596e9e9a22a654815d4514513108a4987f2f44e85584b8a3912274ca88513b2d4bd5045047085c96a4c84c8a2a823b84989d1324f8a096e38498851d411b452943514265b5145654505852d64084b9410bd11232c5d96a9e8218af14312958c534af27a3f86b1761324eaba3542ca4f54d28a51c2da578a3b0e4fd410a929a205630a54c454ca29c21364fc5784c4531324e8a99125ea4a2de54c274a917a28a14151553141384891aa0409c244a9a16e11240a5251c17aa9838925292a6840a522ad631654c52d098a4a5745a83694a68a3e1712765e9290fe17a4a4b716b50c6a84d84d91f2ca3097b2521364c8928991fc494aaa86097264b7504cf)
(br 146
(k 9 22 0xa5142408228b72c6a096511f19619e4d93e17609b504cf0cf18c36a861c42869f8631fc2748f8cb2340d633d3f1962ec558710fe3b8b1867a7ea48228b28a115e469452f215cae8a099e0cb2644684513115e54ca5274204469125482a6548949769f8932debd85792d0a388e5bc1b8b715e498408a52241025149ba865d84d99e5982ad372de25e25c408559335c5692ca4e53f13308a2cca1262504564528b7132204a0aa62664fd471410a532c91a3e26628a918c24e8a091f224a485b85b9374cc594a1a8e1968f89b14328a0862ccb75249307b16b2845b99e5e8b189f93109f1731dca08579492056313129e0932057316a5255d272948a095b4b45c4ae8b895d4c4a98a95942d64fc559394a498ba204d95e94894aca52dc302bd6327e949651324b5b50bd8af4a42bd6b156d3813e15e409261dc16a235812aa575494a44a56525acc8578a4a526042bd3129425a499290ae926b2894a965042049690a9b98a1122925151f27e314e10b32ce17a308b885b9660a32f5312b22e2c78a5079165262baaba0f219cac8c559d3707911f5d44dcbd54c14244826c892f421c21c21c6527a6e5652aa0f44694a2cc9d099aa62b252ac60fe1224e88f8cb4c42946d0a52e6b18358671ec2a68f8a122409cb34a4d1)
(k 9 24 0x29250411f50481292b69650fa16d2926789fa465e89f07d4e452433c33d415b52d09b17a3d8bd2b65346a89918c47d5313e4fc264a0a460bd15654d4129a27c6aa5a2d42823ea72a185a8e20a0a5a409710ba945504bd0bd594505530918a52749693e2d447d392dc16a5e91a13614a21481017621c9b5b46a8a50448fa5ba7e10a5a93e1363fa5238453426c1aca306d16c2457127c0a08bebda7a25a2d9552663025246055d2aa2745ed2d53c15e49852956b1852cb18d656c52a6e4098a048b0258c093114914b430854c3f89d15e2289c8615042b6628a6408b6ae20eab08a10c5282284b5052c7f146629612765ec3086293f14d25a285495040dc308772dc8d4a42f5432cc13209b28a979651450a68f8b6a5aa08a533c9c94d14514a0e626ccf07313697939274629520b6a7e2ae2ae2f95d01e54924c1e4578892044fa9a4dc5249b8ee62832cb71664cc3fa8a94824c750a5274bd13f2a46a85da5a9884fccb0599472753b2d22ca9c93308507532d310a547c2725749d0aa4cc4e48fa7e64cb4a6e17d2825a4c295318a3a8a5166554ab1311e4d1)))
(k 0 0 0x0)))))))
(br 114
(br 112
(br 97
(k 7 14 0x938249022dca484485ba46ab856a722462469493928c0fa918ad17a49c8f8ab9272dc969721392b42bc5197a2529391f18a3347315628a40957126524b5a7e28aa38ab2822e494828a9f97a2546284096e2d42ac575452b40bd28d3f4a52313916a598a08ad49d25)
(br 144
(k 7 18 0x15aa28a289696e4097d2de2ac948b90b953414950c5ea464791f1492da5242e4955046d1120f43e88d2fa4c4568504b711f0d2a99571764e53d13d13d47c5f43245c9591762b24485b97d5ad4d1652a63ea92948a98534989765fd491495146955748cc10628ab0d2bc9392922e4ac94d2764d4bba4a37c5342553115628614c2e4a32729d8a28de156bb95f24e0a992b2aa4985793b1ec2e4ab1434c4ad1829189d8ad262554a492727cd7)
(br 148
(k 6 12 0x16702346916a92853525504c4a9247c2465054124c8d2bab98a6a3e37e0e68fac6928ad09f2e55f2a6594c1)
(br 91
(k 7 16 0x9330462ab22f4508a0a3e2b2c4827aa09822c5490608f29388f84098a9c8a0aee4ec0caac9312a25042ba0faac9770be3cae629a4f499a9213b18d630aea925442f5591510e5233541fc99963246246608a4aa22c4b90a39232eea493326a4ecaf9529292d)
(k 9 24 0x27a4b48fad62621aaa48234aea62508a4a8a1dc1aa5c87d1452ba988ae942498af17a28a0e29895a28a2626a8bd5b415656949162172a29311313545eaaa14d66c6aa6a292968349773362926a9352624b45ea7a1aa8f94118a9181660fa55982a0881093a8e5dc3793923c1825588f1664cc498f613d505491415649c86f4b324c55c1189b214282a48e6608524ab94d304599635f455d6f0be2bcbb8df48c24c12660956b0866a6a2e427e1721e452d3533ea39273264987b2660458b557549073073604a107555c116c084495a304284b1034a925a89e16f13cbd0bd15a2acb18c22ce24c9748cd504d425d490f26a8b910a2a46f8af48c5d88b2e624c998b347d2501c4df1924ac931315cc649392822e49e9261aaa484981ae47a62ab9412924283995e2f45352d0ad25a2bc6b09a95e5245e896272524c08a112e55c578ae156142498bd25a31898a3e27a4c48b18a9182625656d2ae504a4a4647cbb166a985c89182d4930b108b2aca2845a96ac9630b92b25152315d08b49ca58970690925aa9211624424c5355d1e425c630b95b5611591622922c4490b0916564890891621e4691ed2535402f4b11e424cb949498943354668c526648d4105044aa4a2d4d50b51c412e5aa3e4cc8f99328624a9192b354355271611c4a114a2a435cad18a32498a7a24a428558c54e40912661a45a82ad331e41a4448f6266919aa4e4548854943553106a97d494349392d22a4ad2ca62ca2a6a1022e4398c9262354a30ad272969534ec07911604bb1aa585ca7eb992660c1cd634ec16cb54944fd3535405cb4a276a694527a1129a92658c559aa51d272862cc0a58730890f248a4a172aea7e294b096927a4d43c96a6a8a910a24a5689293f0ce4d4a287b23e585bb4eca095f4cc08b4ec429aa5948f9354c451831a524b69391522e4ac9474949e8ab1454c541304968c52a63249f)))))
(br 106
(k 9 24 0x15a125524428691ae5653114a4ac071494aca622b44f8894d448c9893530424e484568892769a820c958594d4b99331352ed311552625e4c092d5245654514a35cb48565330ad4c426d792c4136295331e460a422244c4df2ba050a4e90a8215e2545687d19a22450a4a919560c48af23e56496857a9a142529be2d5230ab4945b827d2524c5345591f1424d826d23504a1837c2dca693d1512be0aa93ad637c6b8534df256989562f615e6f95f20c5aa460a62d49b03f8df24a5589b2c6a3827a524ab48cafa820df48ca094750c2fe24e5d9332629192b24a2464f54113326c9348450490982022cbb16e928af89b2aca192748c959514ecb90509490931c49695f2661f5350ab14eb58df32404e578cd24e22c49c49c4e956a986f2e604f26cb70ab2be5cc3c96b0278c70e62925a93622d3b0a4a969395324c24eaf8399330fe2f23082be13a938b2545590bd15a51d4924c2b45a8cd1a53b02f2274594ec92ab20f2b48a284eaaaa48929331a426226d691712be4fc9da922662b498845a4aaca965b8989491362bc6f09d89995f49d491315a40a11332b4938c20fa4e8b21e41643b18eac83ca4a0c2334692ac9101c43d93349c57d310de488388488714ec3188d52c4cc1c4bc92618c9b2242ac998933246799615f0ad1622843f8508c61c48f8604588c12be9d82bac08b11829d86317a514a6ab24d8acaa2918cf494d9)
(br 107
(k 5 11 0x6786783094a092a798222c5e8908b92ac5d95d2a24e4489462ac568bd48c2aca18b59b2618df)
(br 101
(k 9 25 0x2a4668574469521224e89999a9884897a30454c9881cc7d13a2444ec5e5534c493029a54a6299844a9e5582949315e04a89754c9329c24d3107b2ac6faaa648a2814e9693f1824c55324c998a9ad61520fa52822431ca516e2a448a7652454ca194b14b4cd272f4668af0930c127ea999208d2dc4e8cd4c51f09093124c99a8e2d229c4fd332aca10910a124c4cc296998f653c2525a92e29415f244aaaa6274a12dc578cd2b42a664949153266558ad0ab4c453d474dc276152a194f28a3340c2449264d8398a312612615b4cc7b49c1565099a112379220ad0a3a8615656a4e27e998998a696a9485097a08a24ea6952488bb9333340e4af9b25b8af49428c55927183156069504505774ec5dd6b13150cac82798207f2a52728a4d89b94125a1366083ea4e2d4a2849d43266508549925283e89393613326d3b1eccf04c54b2929b84dd431374a4aa84a49ba628fb062c2bb8a191f30a5b49fad608f8c698aa61312e29bab62521be1fd7149c62cab1312a62ac1472a6ac9991375b466b1649c1c42ca6225222c1b04a5534c44587e358a7854c9496d15ab888b274c7aba254c284aaea51c9b8ae9295953104ea62224ab09498527e5f57150c5c5251445b46153147c224a184e88b1acbd4cc3344c4ad12a16e3349694a0ad4fc4308125c29489093893a7e2528f95a3345114b26ead82745153f2b62a2a9a922045297a09bb069f94713754cab0a507b0d626a0a92946b12a5598308ec5855ae228aa183fa3e14323e274bd24e5148907314a2ac3f0cd4c42f413c3b94a5e45d4a2a6214a4c444a7e948948548a54c4c297d0ab5b49f8cd1124945e8a2999222620aebb89d27e6489484fc9b85f4c45c55b274274c90aa2d44a8bc84ea622e82b92e6c82c89524e364528ad33cc3)
(k 9 33 0x9693d30ca29572724cc4f9922d45992117213113a4b4b596929a6493922c4d8bb23ea18ad1622f45b9251be4ac5cc234bc89d30ca68b8824ca11124e53d0c62746194d0914a430d1f16a2b424c5194a27a9b93108b1925c83aa560f69285c4910e61229493902e98652c448935445092b0a8986908b32f41665e9566f85c96e1be58a460a533c2e4c329649c588bd15a2dc6f861825cdf2a21d4b911a494988a52924b42ae6f92509885fcdf604c331e5cca492d2a2549394a44086fa42534508b116e9192b26aa382625492724a2f4908b94a45d9350a94ac8fa821762942ee5393919e4d4549311166492315a9d86491f30450c6098e24a6680bfa52a28a08b187d1464dd294944a5311414e44cc62d390825e92748cb09862c4a693b19e6c80811e49b1b24e490a4a2f4578a9049cacafa0a92629a94b584a99021410df274c095224aa89212f458454953244a288d30c95830d390c48a354cdf32430ccf0494c126cb10b7334c5)))))
(br 99
(k 7 20 0x23e35449c26c668a0a6a57d3124a688628d12c4344224588bb14a28c4c92548cb91ae0669162e4ac8734bc27e499211723452310e3348f9164d42b86f25e5255310624624cab91f2925d89a8b62469589b1aa648e137c4f8d3)
(br 111
(br 97
(k 9 26 0x94851c35c35cbd265293544a8a929628e3f9211474ac4ccb109fa96484958b149c9781262844ac056a292b62c998831cc2ccc59652fa58cc8a561bc949772662c2116bb929196ae9621574ac871264782c48b1474ac5993f2ac6a8ad87112a12a2649712b2849d2f51f2429182c44e8ad0ee4bc28e22c514132a39220ee569620973169593a0972443faee5ea468f9211525c83f99a14522c2c55132431626c35d391221d53f25612a988a28ab8ea23e9594f1451dc4e49714d17a4ac5caaa2ee2ac670508b91442c8a917a25491058a4a2143a9312dd2312303e962285291232a44f49d04ea7ea48951232f45588f2cc648d536416625c6c9162a4288a10bd8d622cbd1363242c45980bab18932c495151164a48d91520ea0c42c4690b21240d64e8939622884e8ae3645497a10e04889a494bd123254a48ad9324794215264a8a0a11a42829194312e07748c30892b225dc939625f42c49303b12aac91e3645fca958424c11c9724e56424c958f6132048a864c926598499620c62744d87b1162c41ed2b2dc5fc2ae544a682455750563048ac65193d17149c13a56afe24ea3ab60d615c2bc692c25442454120c2c69295b2fe95a46948508c9354c5)
(br 106
(k 9 22 0x958a534c294bb1c24d447c5e92112b0af10e26e2598a38422d350e15542f5310ae5242e47b08b24cd351c1766993327a484a49312be364508e126a5989382c45ca6a4cd1f12b4a45d88b0e12cc2cc95a425584c8d926a49c648e11274a44cc50a421212c447c599c23246ca7a2561669e8b093d22c369215e42c251cac9c25e87082bd2b2556d15305d85912234c8b4ac47c4ac47cd30892d2559622b2a98959352665e92a12b2c4419530bd224b304a9565082cca11262565e9353843848f93d5742840995fca895e2562b25a4bb2545284a9a612a508b314e588a397a90a62022c488a74c4ab1354f42ad1f05592a4484a9c29587f02ae538d2988af2521fc48956459271063252113112d15e25a28e5795b27a4a86d19215e94a5625a29a9585787b07b4c49e9650962e63181a57715e9691604b46951c8b0b14c46d4845ec31a3e5d8578558b28a88bba6257976256508890de1fc8b08947d5d014ea39564cc3fa625642c44788d10a1e4432ac2dabaaba4b4b1a5218c41818cb134c4ad35033a624cc41927484bd15b019c8b15e244ab51cb18c912b2242ac7f1061292f47096347d531b25c8588970961a6578a51b2324c548c48c2ec5588b0911769392b5244b4ac8d7246b08e1049ae6044b1293893ad25e86ba5a20c0a1912958b54b4b904e9262f470845a5a565231512861432a6b9ab251c9693f0a3891a5acf95516a9595e19f4ac5d8832961224992d12b2754901ad5117649c4e88952458ca71725cc254da94b48d1f4c449c554969234cca188314712349c9595e0835ec2e53308b1761472fe29d69142244254539321762c4b92bd2316a988a199226250c939ae1223249694727e0b11592444aa4621ca4a6235c93484d1)
(br 112
(k 8 20 0x4cc9188f12323e9194724e15c9314529c24cab16e24aa08989210d61d4a9a5e5e854c54d252c219214a4a8970f648d1f24c2f48b17225e28a4a9231725385b84aa6690a6a14747d2b12112125448d334f41563f8aa8bd2624e4bd97126a4ad2325e29c5c95225e48c22d211564acbb0a9a8e4ac3a8a70ab2a43f8bb2924d42a5214a42f4b10558ca2145cc950bb12735c1d46b95b15949ca68cb23c1dc6bade4484857724e2ac2fa7e11e1264a8b10939564482f52124e17754d1f156288498d717c17d6109532d3116711e35c7b1530b51c424c9519649c32d6106717655a4626213115413221c651475b459c93a56429762ca9c84b0512d4648952e4d105d8de2dcb3)
(br 100
(k 9 31 0xa992524c32c5d8242458b6a72514a698a3282a4c52941266288325d370bd116234870bd1162fa12e6b8bd22ca794b13632d5324c24c5dabe0a691636553126d68314bd24acd87706f4ac5486303649354c314bd1524396511a2c49d1211cc4847b14b2560f62ca9f862a9a54c908b112e4589b2dc0d26294524a1ecb082a4c514a2aa368459121365b8ad2742489b89d15c39a820a997a4992515a9a85348b14a56c30a52447cbd09726c9a8a91b212ea08b10a24593a2b695821c8b2ec3d8570bd1cd2f04d89997a5286d031a3e458bb0a98cb2f4930ad21c3d93523c15e5391f0872ae14221c4ac21c294f4a917347c4dc9caa21420fa5484ca6e9097627a33a9b9261761262a2a292126e47c589166285552b2426581264bc22d3547d39256484658732f52303e8872ec2ec4394e056cbb485234d48f92f29205385ba6a4bd392928f97a5c847ca70cf973085286adaca5d42e5250ea3146b91211f17a57c3eaa24e49094107b2bc2a24bcb926a53ca989aa4e285732de0572e59f07d625230bd4fcd1)
(br 104
(br 85
(k 9 20 0x449764942e4488b092d13f54c6d0b92a62825345b9122c29f9354ac5a4aca4a0a34ac4fc8fa8e24d8b49c1f47b047c47c8d2ec3eab219c3a826aac9212e49148c56458c95a4666848454cac83ea9258c4892722454c7b47ca08a68894f4d703f11f26a0f2579322ee0be938ea1965383a90e49424a3383a95e32c5d9622561d45c85c8229622ee9a8578ea1625bc170915755507520c1d45753532c7d14915206750caaa8e3a84492707d19cb10658ea194871471471d52b2bc1d42f03383395f51c750f41d418c1d45d69c3648915532c9b1232b25842c432a578eaa38b714e0510f65890e13649d2b4e459c4c85716e50c9a84c8b71d483099850c8b08b2654712620c4b4870870d29a95e59c5397607e25649c4491f2649a8a192710e15e49c958874b4b116e5c8912540a24a8a11462445046c93221ccd0af0af0d9254751270390f233aaa0ea178339270f449c59c3588f21c830950ea6682f8ca8aa83d92abeb3a33aba89c99a4882be4188f55444822c892542545f525244589721720e41846685c9222bc4385797547c49ccb1e4256a8857a4e32d494d4bd0831261749394309105e8af136908a9a4e244952243a8cd35d31)
(k 9 22 0x24e4489692347c12644a4a04b22c3d8579252ec1ecb399617149454ccb2c24da620932bc2bd231362c293857a4a0792721648f899a8e4ac47c3392a4d9230509362f84d8d6246658d312609b49c48c25527126246438290761529295e15249469a3e05317ccb2ed312741544944952d1590a6a5a10e918cb4c547125242a792f08724610e3d8d347c4bc8f86e23e23e23e30ab8a6212aa6aee3b834c8926a4cca188f83192d51c9aa62b385cd5523e2149986f27a60c5b52326a26292a4e5d85d86f1555c49293512304b18c176a1a6229a998918b234c870d329d2b2e42563488b0ea12c4a8931320d2518b124e2a232a9284587724e98820d3125a494938498da22426a98a465244c5435841d4a8b1612553c2a667c6988b51c3ba62be8988d324e9581ac49a8e28c8f8770a365d6f2bc02b8875f4bb89326a9893f1251251b2265772869189885f4ac224498951a62651f24421c0c627220c9354c658a34c424c51a3e09ca62a9a4a9384886312b264418928baa4e1228f9262246995e4e8aa8518a709ca9e4d407f29d4f1544b05e0961e8438a720d2b08b106264be85f4ac4488719622d472ee1162656706e11c20c7708305545f4ac1ec8328ca74c448cad8918a7ab60a8946af85b26a28e47a6241a4a23e5549f9230a31321741e4874c415528c5708b48cb38374ac9104aca31122549288b4c443a4e5c8448a733449c4495b16a6b97a12b2141a420c990f62446981514ad71554a682c8418d0a56988928b8aaaa88a884a36485122518224831224a97a4f40a30b25e8d3122aa92547c53404c8695ac53d511ac9289b4ac9e906b2892841a9a4684ac29c17d5110e9888d1225e89b028ca709a5e93d1ec4c4994d42143694912214416448a3e495590592c4b7))
(k 7 26 0x918122358825c8cd0414c415a465243985702e452a8e4392720c54ca30988529722849386f0aea3a96037aee489394cc4c49983da9648cab14b04a972919271394ccb115508921c15ca519a4999634cbd1668f88fa5e2dc27a6b9b2032a6e15e122258a54a4194a31525e92110e26c6b8d917662805049156cb714221cd71364bcd90d754ca58a92422345293325648c588b91762ad25))))))
(br 105
(k 8 23 0x1334b42f48f09ca6a9495f2ae51449c9aa9e1292c293a8e0a3a5e5e85ea5617a688ada422b69aa7a0874a40ad27aaca8a584a595116e9795711ec293328e3052b05da8aa492126a928b182a53b29a0734bc5a97d4844bcbd07b24cc789391e15a4bcb713b60c1943993b11e5f4a4abe276a3a4a15a948978a285a90230d4912f2b44bd2928e9682252f4ac4f4d147c2c42bcd135c256478d12424d46099a0b12529a848a9214b4945745ea5225247d2f09292951c8fabe9589282c9491264a86595a1254a4bd0bd2cc2aa95a3e5b8c33544d44952b0c153c3552929a4ec2141572cd3b494458a094f1574ed2b09594f1164293b1665c4968be0a521c514970a529c9f0c11423356d09f16e3046a93d52425a438ad14925cbb4bccf)
(br 96
(k 9 19 0x95224ac84b5252fe9c8b7314378ab0b118a4f9331524c4a48b31260bb2ae5692508935c66844856a4a2c6468564b2885132469392ae2725055d51456c7d14924a668ad8a0b0a145524b195d2b2b597b14f59c565252ca9698a0bb08d2bc568a09266286296a292969571562dd3d4843146686b8730bb22414a1ccbb524524330b1254494a48860734bcabada3b8176929491dc4d8b912a2b52305d8e62661ccab2d628297a8e25635cb70b754c40aca0e65a4a2933242535430a1ac651435d8129e5cc9093114c2b42a6929764cc9592f08935d570a501dca289a22cbb172ab89515a9190a2d8b6ab9332de4f4a495f24227d4133e62c9885babe53c64d215944cc2d98351c13e484a7a82a985ba9a17648523192498c68b12ca35c67c6b8a394f2ae4bd6d0d74845f04bcbb2945b824c9f31491a92292149286b196528aa3a4a16e2b4ab89724635cb94b411c4b99667899945282334156aba4a49c5b8b51aa51d1f02440a4bb524ada5a2b4a19393145c91f12f12e2e45b97f5b44e57927e15a3144aa7a9094d25649529)
(k 9 25 0x5b9314846a85692a909612929a85e85ad3f354c30b71aa1aa5e96154c54c14e6a986aa827e30d212b5411494b404492a2ad531632dd2149429a2ac5e9391862dd211b41564ec5b8890e64a8ee28a5549291f0a74b4a0821cd516e14a12a3995649c54d2525a58413f30cd52ea4b492a3e23d350bd1dc36a8e0a995a4e54d1aa4d49892d4ac26a90855d2554c54cb725a51c810a292f2f4b08d513b47c4087f4cc0da5592f1124cc3d9520a3996559a224a12d20553314153052ab623c51a5a5f4b7a4247c4bcab12f18a578550f24093328e4ac68976019d492669aaa61a49d8c30a497610a2849d957053086968c32644cc790c319c25a9996e26629c4a93b25a56a5e2c66a82ac0995252f1269fa8e1e45b844a5aa084b4ad039a5a16e4d9790631e4648c34bc186a98ce0f2a08a0ac6b785584cc9b0ce14c14ca195625c14c5b0c6978730992ec3249309f90a24c338428f6282092508932424c8448c95d41dc54ca1a5e96a4a2c625a29d2f049932143265594955709da5a25a4992508619354c6707924a25c2189530e4d85383392a525752dc6aaca6799a06283d95a9083d8e64c4968b708128c16e8f95b2de4cca3a4a09524c8f2c2668d51725a929))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi q1 q2 hs e1 e2 hr hb
  have h1 : 87 ≤ p := hlo
  have h2 : p ≤ 95 := hhi
  have hc : p = 87 ∨ p = 88 ∨ p = 89 ∨ p = 90 ∨ p = 91 ∨ p = 92 ∨ p = 93 ∨ p = 94 ∨ p = 95 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 87) [(87, true), (150, false), (110, false), (127, false)] closed.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 88) [(88, true), (149, false), (110, false), (127, false)] closed.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 89) [(89, true), (148, false), (110, false), (127, false)] closed.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 90) [(90, true), (147, false), (110, false), (127, false)] closed.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 91) [(91, true), (146, false), (110, false), (127, false)] closed.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 92) [(92, true), (145, false), (110, false), (127, false)] closed.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 93) [(93, true), (144, false), (110, false), (127, false)] closed.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 94) [(94, true), (143, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 95) [(95, true), (142, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H3.result
