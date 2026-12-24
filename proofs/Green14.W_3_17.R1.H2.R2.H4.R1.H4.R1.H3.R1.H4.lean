import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H3.R1.H4`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H4

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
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
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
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
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closedS : ClosedP 3 [(129, false), (157, false), (169, false)] (rootT 3) :=
(pb 1
(vacF 129)
(pb 2
(brp 157
(vacF 157)
(brp 169
(vacF 169)
(up (br 160
(br 174
(br 108
(br 91
(br 162
(k 8 11 0x675e96ac79b5647c858ceaca635730c309d5cc68cd3b22d59733cc64468d6142c6544e5a162d6f1610d32de342595872fe5ccf31feb38d59d2d3b225b4c5ade1690f34e56761c4cc2643569fb3a0dd6ace93cd7f16509fb3ad598b2de33ac68d7afeb9b3607933a69c7931ad59e631a6ad730d5ac2b78564f333619d6657359c69c26e5cd9932abf818b2d5c969466434d7f2e666dd118b2cc5fc579994dd9d4cd770d2afe2fec68c6ac259c2cc33c2de578b798d5fcd371d8b0d1b1a69c5fdad5cc18b684cc9aa332ecaca2ca37ec586f1e44e8af1c934c695655fc70c9fb422ca3aeb99c361c34cc38e0b323dd8d6756b)
(br 184
(k 8 16 0xff27e5dc8517a6242f56118a5c99519d08533acc8ce8bb98b2bd8905cb326ad6116134c7d0579874dc6ac4dcbb95e4fc234d32e430c69cc398918b60cbbb7ab18b188595eca9d21611f42ccb91a51665bcb09a67585fcd38c1ade58c5fd7716f5ac628c196b584b93dc1ab7357f11f0f36ac75b16199735730694811ab6248d1bf2146ab221aab6a3a0792242e869b1213e6a834c7d1d433a354b302e9261732fe62d99183316b18fa2bc28d3f31ca110a31239a4289bb3a5485484f9425a8b0969314e1031ca109f9fe4dc10262b322eb3a3163066add933a6643b2664b934c3625c9ee4285bc5797228415e508fac484d8cb13f2cc5d8d3354f5)
(br 63
(k 8 17 0x2b2bf816d6ac122d5b3679afe9f94317305dae62e659a161a74fc1e42443cb7ed58d58d5b324e85195e799591ea244e6850b222bc1e53d2da79850ae6cdade336b3824cbb2165fd631ab1e61663464991317f0a15ccf32742de5b4f316f2dad181eacab62356ceae619d35eb99669f8598658eb176b99ca34618d675732da5fd6357c5fc47cf30f35cc3322bcb29e61e6b9879996070b86bf9662d8625bd0489662e6659ca1e6578e60e55ccbb1733dc18d71da70e167467474afe38ec4ac6b582d6cc83e8599223c8af3cc6dc598730f36ac284cb1d626e3d4bb5cc15e9b9461d30f2cc89bb56898b09a1173654bf9891611fe1fefd87f8f6ce8dd9612feb5ac6bb858d5f2161c319d58ccb176b593705fd3733657cb59262fe584793cc32c5ac3c8af3cc5ad635bc15e24c3c9e62d6b98d38cead628d633fd87)
(br 41
(k 9 16 0xd5b32bb866d7762c5dd8317f1773fd7305989d62cbf9613861bf1a61eae1afeccad621e33c858e1b063fd630bb8dfa16c59730bf9a6b58cc8b9b9ec18798b09bf07995e8fb0615960d7f70c0c760c2bcf3216c58708bb9eacc870ac2d5834cc766c0f2cd9feb3869838663b065ac18ec1afe063b86c1b7ecc8d5ac23866fc69869ad6c58c588598331d9b1bf3fd3f1770378ff275730e10cc8de43c9d5ac354f71432fe21e13a3557f5acd30d30c72dac1869afe62d3f10f087b86b588f16133c70d3f1feb1b4e2fe5dcd58634b59ab6649d1772bc1e6bf98b4fc2fe13a565cf5dc9f9a75cc30c678ff58d3702ec2cca734d6b1ee0d35ac599635bc498b59863561e41cc4b85ac6f2cc2cc8f5bc57857926798b582fade35634d3f42c05b1e4f312613e519633fc3543dc664579e65ad6f1c31ab6fd6160d8709f8ce96d38ed3871d8d66d6b0d5070d6d4fccd961059ac687b4ec1885983069a7e1a643da738eb5b160354c58fa3d51f26e2c6394ff13e23e4eb4eb986fcaf1fe2e6cc82bd6160d870d3ae618d5cd370b99aa0cf1e433caf4dc2bcb19873fd9d0e15845856d09f18e3cc6987962c43c8f93abb8e68c1813ad3b2a6343d4598ac8f5275837057316b4f47346659b2d66b4e6b7a2e6ca8fa37a8e8638813d42d6e39ab4f58b11d3ca6f4245950a10913444e4811667ab220c53ca48ac216621e564355e960c0916acf36fc58cc39bf3fc6c4b098942c6ac7aaeeb6ade16f06f69d8334a68ccd8314c71775849bb561a74fcb58409591895ad6f16b34a3d4d51733fc9bb821ee15e34e3756316b34c69d3f31c5642bd774dc3ccbb870ad632a58c43d6b60c9d1332e658cff67442c3842ccd31133d56b10b66c34cf3057a666ad7709733643d8362c3cc0f231cb3216b98e18b625c8788597734d1f5fdc9)
(k 9 15 0x34e57dab0f3356b99632d61772045dc8596b5842c2689722c2478498c335416cff2bc2e40fa4991a1611cc204ff26e4c857922172508d591e1e624c398bb18660c9f0b92de4dc7f946308d18930b0b0642cb59775ccb18d09833d42c61d6b7b063fc85b8ecc8bf96b16b34eb993d0dd17a2444dc9907292246b0a3062346e96b644166c8ac6b286995f13a17357c0f2afafe5dd99069b32332e1ad60fa9f8274e10bd06b27416687b06d3ac60f51c2af83dd592da3841f4f504e8fa59ad666c3842cd6b30cd5059b061c2745672c61c2b5ac22d62fe5dcb593a61c564708cf1e45ac858eb10b35679a7e9b86ad772e623e6ac5fd331864e8bb85b33657830dab176c386889b8de93acc9875ac28d3f0bb186b19fece8889990859635fc5fd5f1fee385fd8d1995bcc1ae619157cd39896ac1a6cd89318611e1e4f321660c6656b0810f22e6728a33fc610f31ee1e65bca1b7e2c6bb85d96f5ac314474e942c5bcb08c360caf1a108109b98b4e4b92222ee634d57041855acd5222cc85c8f51c2c8aca1370fa2344795e0af58c3d4d13fc3c8f70d327e0fa9b9650911ea654acafe2bc2bcb181f4af3d4ff0c8922654b685a9eac590237a639371f43448d1ee2b26e82cc548fa708f5099315991632e60b598e7a8639c226eacafe2ee578ca8d29bf5647a8e11952a4ff0f50c1ad6708c1ab2cc8798ca8c71f416b5fcb33843cc709221391f4408a7040b325fcb33d58b2743124e90b18358c5acbb93f2c6b682bc8f9e65b4344ff24470ac203994e26cf519608f1367a8c531c26cf70913841831f42d6af9c24e9662f4d56743d)))))
(br 127
(k 9 14 0x2e6d39772fe65c33a264bb0e92fc65ac627e5cca1b362c62e65db0e0c728c58ccb1a530c6ac23ecbad6b5a6647d9d2bc728674a358d7f19626cb195e24c2bcc30af16330ca311f2fd8716f0c35acb1857a86c885f81e66a95e62847986c2867433c659ea19730c658bf27432e61ac6f985dc8f0af4fc12a578c765cd51432ee61465c57857b36bf865cf3346c38658a358da50b095e33ab1ae2ea8ea2ee1ea5fc13a2ed8b3124987457f0af5b45fd770c70f52bd8b3cd4b09d05198e1a328c7495e79833ca31d62ec5fb16b7820cc717617133ac597e6ac1e44e8729760748c55fcbb9e62ecaf52c35a518bb5bd330a718e33c578bf0af2ed6b0b795ea1b7e15212a3149d1c32d6c397347cb78a58418c511ed59265784a8b51722a4cf1d61ea2742340ee579321972bc9f15261cf319930e6ac9332c13227cf52ec33d43061c632ec176d09ab24c674674bb5dd630af33a61c1bc27ccb9ba3ac9d0cbb3a61c1ab674af3756330d67)
(br 181
(k 9 19 0x7a8e50b39aa664d318d1731a660cc73841c2638ceb326582bd130af1960b6498af8ce99626d6328418b394ccb863321c2728f506f0ce70b322e6728fa3dc18e7a99d17231235457d9d1f56317351421491284b319916d2ca7287a8ce9733a4a12ec34a708639ea3a46942e4f51d42444a96669826d633320e117e6a8e903e98e7a8b934c34c354f52ec58ccb43c0c7675990b997611e24cd362c5cd450c70c734c6759909535462c5dd99514b30bb3865cc684d35856733c57c5f88f15e18d2ee3989d0cf07326ece857c9d2e663965664748b791f0bbafe5bd9917761caf1773460af674e90d1abe5fcc758ca1163161063b3261d370c758c2549d152cea1e2c2664c38674c7274386ce8e917f514c3966b39861962c25980dedf9671a659834cb32fc166df8c52bcc717a2ce19959c59cd32cc59cb50e526c31cb095e678b38af16731c7498616f2bc664514e52c6678bf19631c468931321862bc2fc578499662be6198531c186478c733ce12850b13f04ca7e598cf91e27e5786aabe1962bcb0a3e07313a4fcc716f32c5fcb788f30c32c7b99e2fe4fcb795e13213a618cf06192a61c1dcb33542bd8b47c2cc638af0b318eb78cf594a10b323e23e6784e98e2da62c30ee18e1b168f95e19e1aa5786aada27e638142c39aa10663867a6ede82ccaf18ea2b3a0b319e9b8598af61d650ce95e24c679650af31c2545e8b29721265a857936286538be69b7e30e19633c2bcd31862cc34c2da6f59d37e578cf70cd5070c6f2bc33cd3166c5834cdeb861c36759931c33e5c9a5166b0861d6516566415ec398b6854559cf3)
(br 136
(k 7 12 0x5c8d518e2c23947f15e5e8b50bb1461ca5982ccc71aa5792a2445c99e1675cc67859aee4f8639610ec9a52e45fc23467b226156f04eb4e61cc1ac2ea81f465ac22ee196b096d2bc53b0e0be2cc2bccf254b905c9d22da4fcaf96612a2cd8b31c0e94fcaf09d31c53adedf84e8d58cd8af5bc33d99316ef8665df2cc62c694e8ac2ce82c262c932e42ccbd0af11e698cb1613164fb0eb39e61610cf58c3749d09d66c6757759cc3)
(br 172
(k 8 12 0x1c22ecc709f32c674d316f1734dcc184ab0657cb30b999d5dd37664698cbae6bb8ccb06ceace5bc11e4aabe13e7593a32259cce866573199675770e957d6330c1ca9b86759b59c355972ccd38cea6eb9829c599a63955f1735bc32ab99890d0b2e10f675990638bd4dd895dd6316319d6640b358d9d0af16758c5d92a6a82e65d92ab7b06678c898503825098e59ce15fc5ccbf9d230a1c2b79376242bc15f274c76641972bd734dd9d42c35469dd518526e7557709bb3a6655f14b26e19d60d650c3332af94230615e1aa3a860d9915f2966a9421ee65d376744dd655fc12a2cd910e1afe508bfacab78b78b7942354354704355c92857f0f71a6275a706a8c71ee5086a8c527470caf675730c1b3a33a33633ac19aae18cdade0af6754559cf3)
(k 9 19 0x1731a559c664cd8cc8ccb3ad1816670b3ac58ccae634633a655730a15fcb68c5aced58c68b9b569babe0ea62c508cbace57c27ebf9892be2e261caf9420c74fd676ac3163a88e8b92846ad5f1ab2beb3ae67981c25cca15fc65c665ab59c4dc316709671ca63abe858bb9631ab07d66c1f47a99b14d670d1aee336b7b7e69c21e4ab0619e61c19e7ab3aaf84f82cc9f3545dcaf1a72ee6145cd8713f2ee2bd9d2842e4578b3067b16ce85c99d19e298bba8a15e2cd8759c2744dd8b2962bd9d13765cb0aee0af62d6d1ab5bc31cb6b2216f2eed58b3b3ac2852cb332e2bd876fcf3062c7ab3a5856716d0d330ab38c88d5ac26156f0af61dbf42c62c614c38758f57441fc4a97234e2ce6758b6546756d57c43cb38c5abe3aad3b0616727d0b0c2abe2beb6857c7561c2c2eab061aa69cc5ae630e2e615ec3ac20af19e2cd8b674166cea8ab38af8d3ae612ab38afa6e2cec5942799260f258c75874ace61862cd31d61a626c5b41f4ce9ea598b18af1630b3ac67a96615e5187b96322633a698b19660f52cd0f07a8af2cd6778d7733c2cc9f061ce92c659d7730c2c628c142254f51ca5999e33a6198760c664c396117369c32a50abe0a11a76ad6f1951bd69d731a71c130a18ec8ade585837545845859d2de1661ea2cd9d62c5bcb098b61ca2ace30e169254a598762c62434c4e85792ac594509331670c62cd31ab2cd8759c62cc49650951662f42bccf14e2ce63b56b7b7e79858ccf1a615f2de50850b7e28ab398e2de18e50867ace598bf1611422ceb78e930d0b1bda1))))))
(br 114
(br 185
(br 212
(k 8 14 0x6bdc91a12fcbfa6615e3bd9731a559870a13b48f8d082eca90bb10a4c8e96542fe5d8cfac21aa764cbb623ac2eccb956bb84e91f1d62ac0bb254850d547c5596618e2ac2e4bb03e976688688cf96530a639662fc9369cff13336267c1566389f9d67fb361fe62c8f8374ab18e1fe4fd8b1d29b86e84997e1762acc71a632c9d0b72fe47c10a688254852ca639fe59ad60ca9ba396c899916b63417a285a718b31ab5b42e498507f97618e2dc6a8bf31a18e599262ce3a4599a64aabe38a30ab58375b121467c67ca128a19b32a3e98e0d25e86549530a5aa7209128a6a8cf8214a131d395640fa16b1f4bb2842d6a295230a599d267869c2ddb14dc2a4ab09aa8a9c9610af1562662d56f09158447c67a8a6980f22eca15bcb08b0ace658284c59a130a5acec85fcb71565d9320b3142c58cf9766153931d0b)
(k 9 15 0x2de6584e5773621de31c5fb4e66c18ebbb06558c8865b32b586586c56b31d5f14335e32a704913420956c46346c591514e91a11453a4790c29c3564991915147d31ca1654e91221453a479159264b6b9232a514514d32a4634d69b12e466c2e5b116f39a565a11b113f31cec9a139261c9f8fa13ac29457042556165433cc18b90bb57d914e4176e085094323e1ed1f5c17f42843fc95764050a725db82764dd10b0eb60cb5977584384bb9bd1a733631ab5972515cd0bf96f0bb57c859422ee5996b23ec2b325b8658c70c72841f45c97618e6a8638b78c72850b0285591d28590e1de2d65f8b59770cb176176bb8306bfb3267d6b285c1286558ff0c18e132a9c8c28a1664ac8b09991f41c22e460cba9951f53905ac7d07d374a16645dc2beb58dd0f250ab2e082cc5d98e3545f8859a67487487b8c728acc8d347c60d432ddeb1390a16645649c833d7713a15633cb330ecc8fa2721322a5990ff61c655453744e431c950c73a431c6f49535acc8ac9990cf514152559fe6eb220dd172cc9395844e44e4b92b23862ec5656b17242d9961567))
(k 9 15 0x24c5083f8cf2ccb3abe2c628a33d670cf2cc76aee067ade5983f8a959d0b05b4cf16d24c69abe16e16e76aee1dac189b96f0d2352639871da8597a3525146a4b1b4201f4d528a664d3286d4ad618d6c428a5b8c69772acd318d50c51462da91b16446c53d0ab306c2b325c8bb985197352644c298d5ac6357f0d5236156d399960c6354310f2febaab20b35dcb397f30a14568431d6362ca185a98560d3959430e6985dd6f32c4cc9b1225b563166638b7b4e0c296d61cd3286cd8cc87698e2cd830c709d3065b84a8791d26a96124c31c6aad61222cc31a2fe615992de1a650c2fcb369d59043ccc9a6de96d2a56b2ac13a6384c855b12199265593440fa5d989095564d53fc20431ca11661764a8658ff2a44e4b515924460c0fac1854ad65995667a2228a16a679330318cf34da305c92a3321725d8c39a64985499e0c6e18b357c09562cb78af821da75fcbb96f68cbb2862ccff0c70991672de5b9a685869cb705db461aa6645c96132c679260cb17f31c6799f70c5f9872cc2ed435ac52c31c12a639663b4b70b533c31d0b60d1f))
(br 90
(br 116
(k 8 14 0x1762cc7988f8af30c16330c6755f11f5ad1b24c5b818a75ae61262bcc338416eb889a92a3b41e6126b58b7274655830b706f30c60c3092627c7d16326e0fa26e2bcc315f2d6b1b5226aca97ace87995f0b730c7696b16724c4c9fe2bc7f926264f30af8ff24cc32cc4fcb58b596e0933845c83eb2aaf88d8af5dd3715f1da1e6b585bd673fc254bd16b2842542bc7f9261f4b72742dc2bc1e45d99724c24c5d96e7fac6b9824c5cc29649b4e5ac9d3fc1c46956b2e661824d73186af8498ca986c1a3e12a1422640c24e8992559d0c892a5ca226385b8f32160b713a7985babe2ce85a3e26642d6b11f062dbf2bc85ace58c62d5f11b28ab59262c609515ea2a16b98274618936540c7275952dc30cb9444d3)
(br 156
(k 7 14 0x4596308b2363bc7a9960ff3d46299d17322232c2e4b1b5251410a4a84d1733149117330658cf533ced0b70af93f24c5e9e626a2ee2de479612f4ef04593233c51461d6f2dc2dc93066d6f444ab3d4d30b4b3a0c570418e5dd63286d49da6147f833a639fe2dcaf165284635c93069b96e8da26142e188d8c765c306498af744d896967460d610c70c696e3b57706d57c675a7216d48274b761573019758c2e9667f98e2dc57cd33d4e1)
(k 9 16 0x679223fc7685d13a0fa658a10b58699aace8ff0bd19e0ab35467b3a7b8316b59a63fcf50bd3ac2f45c8cb3b48907597a16d3ac1eeb69aa3859d0b38b734c7f9ea4c8798244ed19d34cbd2a43b4614b90798952a4d10953d46a833c559ea1de688d51d61967691288b123623d432c7a9da3626a8758ed1aa4880b795e558b73d42ca5b9226982d6254f5093314d30579a61ea3c9960d59666a8a118a639e616119d354d318e18a6586ab8a4d47f9de1872f47a8913ac1ea1fe5cd9d6141aa6356b594e126418e768b399617335432d611e43fc7147f98d16b615730409563fc134993d43d4ed6c40850ba264d33d4758d51633b4910bf9a233c3ccd51ea3b51f05fcc2b626356b13d355652e411b33c46cd32f40ff3ccd117a38446ced6ac32e5ac6985b996714711c52da4285e8e12643ac769bd0bd1da35670b0a1a699869cb58ff1dede8ed65d9d5cc1ab3b45ad1b0ed674cf1a63dd1f2a5a908f9733cc8595f0b29a60d32f4eb0c596f34c514891a27a96e33613a2144990b5cc7a96538467457cbb87bb065b9aa33a50cd89892aca2b3a2de5b9ea1561eace97a1ea6587aae628a3167aaca6985c9450ceb7a5cc3553f31c354911ea316a2961152ce8cbae632cd33cc35415e6a8999655143526a9612f59d069956659730bfa8a0ab22cdfb163125c8558d319e639ea77831d9d0a291b6746a9615cc1a6674f52145842cc6889233a6a86296e2145c8ce8b93d4af16f11b674186cea8a0fa6a8b9594e15ac0b2a7e799a21e65ccd511b04e98e4ccab0b5ae62e6b28c49ea599c217232ceb3fc316584d302258b13a699ea3543d4eb44569)))
(br 84
(br 143
(k 7 12 0x5ac5ac5198e2fc5d8498274c73fc5b8c2986748cb0b589318e514e914543ccf0f73442de57c42cc30c35dce934c664815bcc513a2e462cbd04a9d22e25c96e698cf05b93f1566996b16f0ab34c7fb2e6e8156cc9a6126a2869972689e61837442ac4d8932e68585c93a43c31c674d130ced)
(br 136
(k 6 8 0x77877972559a658cd33cd8916d5a417279b32688cc8b199933c2c64884a9725b4c73b434c769d66443f8ed19e614b907d6540faca8b934ce9)
(k 9 19 0x629a63bc7589e8932ce126c28599633fce10b72163cc678ff3741e632c226d09ba1e624ccf1fc34c49849b42c384f4e95c431c7b8b79d613731ce94d42268d830da93126384884d8c331ccf3b4bd19928a34c5ac7f9de3ac42c6786789996ebb95f2c65ac7f9ba10f5ac34c1f45dc9d6645ad6331c5dc5ad7f5148d8b59633fce10b589d34c67833c7484d8913b5630ed42c4e98e2d63dc75812667ac62749f98e9b82be5acb737433c619d218e30c759da8d97a05b8ff27463487b0a34c9d1125a56b0ea2142d66991a708ef07bad632e13334c7bad6558b59772c667863b0628a1a6559e63fcdd063a723dc7798a1833847b8ef3440cf59c87816c878bba8a4e96e6983167996b274b198e0cf31c24c878cf1c2b5a6e0cb8e15accf034ccf5ad773068d870cb326630c5ad633fce92bd9d0352514a1172678c51a27682ce2d6629da1425e99e10b126d48d4842a7e7981f59d6644fd690cb18a779a20b72144c83fd8b27c9c89cace32c509ba1cd02ddcd664950859c52d6cc9ba5a48530a0951ba615a926424c428b594232e32e614796a437469d9958cb48af050a26142cb9691992d2b593ace8858cbaee57c2bc4e91b60c57d3f18361539384c70285772be60cb599e0bb1422cccf05c8af284f30b199e2bc7f85dabe4985fd3707d2845789d27c3fc20c4f8933cc24d6b09f2ecb1ace0f22bcb184a963284284bd30c58c4a8b19ba24c1863e95e126142598bb2740fe3e97a5b98e7485d43fc5b8931832f53f09322616e5d8a1274c71863143cc7f88999b1e660cb73745dc664b7abe3fccb3ac2040de6e9563cc4985e96e26e33d6b067d6b33ce10872ea46c9b9a27b8428bd0a2a7e69c6855f0bb33c57d0b24c093314f317a40824d3f2be18e858cc94559c59ad610e2f4628dd04299e2cce14d424c6586749d10a708b917a1727b8eb0bfaee3167995f216342b5943374b716716742c5bcb714524ce934d73)))
(br 156
(br 110
(k 8 13 0x32c28cbd0cb17a42811646c9f9225e83fd630ff4fc9946c458b713e27e5585bac62c6619426385f8bd0f50af98e9b8bd2dc62860c9130ceb028c28d833d45dc445832ac60ccbaee4fc4fca12acafae6638509860ab31c28cff2be6593a03a49d31cb71831131632cec198e678f30993fc13a99963058cc728ccf063b0618eb99563cc274c30a118d772bc12231c9915f1d23cc9d09d30c67833cc716e584bd16f09aafe5bd7727e33cab34c33c2846798e13a4f8c30b19370638be27c9d2dc26e508c733c2444d4a12ad770b198e16e4e8c357cbb)
(k 9 18 0x7684a8254c73d47b8af33c3b42143b49d31ce90af8a1857ace79859d45177214cf0f31675dc2de798e69355dc752ac39a4d4ab0cc956428408a196f3bc9f9e630eaf8ba10f26a244cf0f331669caf9262ce4d4b995619e0cf68419ed09775bc852dc950639452dc9d3d4d304e8274b71832be1e4935ccc7033cf3156639de16316359460c930910913d59d02447917267ae6639da3ac172d08678b78cc8af684ab3d4ac840831a5c8c7684f359459c42cd3ae633c5cd5f24c33c18ece85c8c7594f306388126a799ea48833ab39e63d42bc5fc579ea5593a69821e3bcab34c758bb9da0b91767689d57c186758639da369966283ad6f2c22ce13a15e3429fae633aaf8b71867488d88b2be4fceb31c10228458c910cdade59cb19161222e6284e946cc70c733a578f733c62cb782d8c5b4a5c816e4a8379e6c584091108f4d425461cb92dd6f16f0cf11ec590b126061254b731c2de858cb8bb2debb9567a8bb9672e6b085b859d3f3cc24cd596f57ceb19b2ee43cef16f16f3168585baee2c209118ec5abe08f62d6f0c5ace579e63dc9d05c99e42c5bc13a5c89b62cf3214d32f430630a2444fcb28da498768b73d46598e27e1dab28cb3ac2dc6790b1652ee60c6d11a244af0858852be30a60cbbb7a1b442c5d6647906d1732151b16503c96eb9a7e0c35dcc184296eb198e05d1651b4c298e2e622d350c72dc9100f2bf8618cc99eb998eac8cca6a0678fa6396e5184d4cf0ab2fc1e4b73dc2ac3686288d0ccae630ac18daac8b72bca105b8cf09557cd30ed0c592a314c28a15946587f9ea63810f5dccf2be698cb1d61265cc7a98e428314254cf56433d350852dc7f95e5c816f3d43a4af34cb7021eceaee60caf30c65826ecbaee2eec595f2c660c67c5841565bb0a675830a132ed388982bcab65c4faee31a1269fabeb98858769561567f8c19372dc3fd853d4c7274e1))
(br 72
(br 117
(k 6 11 0xf31265bcb298926469d591121a4bd11116e2f4618af926594b903fcbf264284c517a2ec18c27cbd176619ba09931442862aca0c7236ac989284e1)
(br 105
(k 9 14 0xd10b3ad6618cf21615e15642829d991562cc67559265651652dc14e3456524c16eaf8b1ab233a85885ad62cd7318b11116eb38888b95bc3329a84c96e16e1564cb1216f2dd69089312678cd8b299e165336362b9b4255972bb8b785e98e18724cd508f96e5c8c486aad22e4cf57c6245bc2acb3b424c8cc8bd2dc2dd6942c16e3542ac214b70b73559922442c2ccab0d117a5b8558b718acc93216e16e332559a216e2bc2dcc735462827455912594bd5a430e17a558952245a459c24cb76645d1452d2b2972b59ea1353d4b29730af05d05ca226750f2f42d26899918b2865c9ea3e8c715e6742e44497a33eb98d89f35942f46b10e6aad62c607d2bc5bcbd11115e2f4d517217262ad66187a8558594ab12a5c9aa1362e4bd33cef0a70af1e42d630d690792dc2dc2157307d595593442bcdd04a99d2ca5845916f0388d22dc4e99d69d592f41cc1aab4aca6286a8dd1a231c628688b298a53824cd12ac59caf09317a5b93212647c5fc6845b96b664ba9693d46a4b497a44416c4e8c59872fe57cb59a73d4888e631a30e2546454566417f7654516b6c5a90352ddad66a9b15a5652e4f3)
(k 9 17 0xb28214cf5cced1aa0af5ac2bc594d5177177068aee998b1b06ce9c23b4c30950d50952ac5ac448b93d4af1751727699e87816e0f226c932ec60cbb8c1ad655ad20b36744fc850a71422bca11262bc5385093ab99aa05d0ab355693d42146a8a133c35459499314314b58a10ce942142b2ab25e87a8932e4f30498baaca19e428c49ea0a358c578f5674d1142132594c51650ac9e61e6b583e83e926285732ac2b25083cac62ac594af30cd50a1156142798559262ca2ca5099e5e9de136314444b90b6aea674d10174f533a1a4d1624ed09d15e09d47cb18bd15e1cc4fc45963594ba8a15641324e90b2c61cc7ab1213a13a4fc57ab24f84f85583493e7aad26e81f43b8856743741bab5b3a6156502acd55945ad610cc8b31e48d85ac498f24eb3ab48614578c2aca4c813a2ee7ab3a5946b5735a45ad851e5a90c19a72d66a859c3756b6642845dcc195e35e2eecb85996760c60d0b6657317346c2bccb98358d9d0d493734a58cd50d4842b82ccb3ab2ab20992bc2bc9335628589384c7)))
(br 78
(br 105
(k 8 16 0x12612a2bcb73a41d65e87a9aa448e10629e633a758e106e8e12645eb121c25645e9121763cc1f431caf2e618e8f96e2e6709d23087482551f624b904745c88fa8a5b9d2172798f519d1722e624ce90af2e6ac9c21e63a4c51e410a6e879ab2ac90a5146591f15e18e3e9ba16e156629ea4c87904296e4483c8bb91210f2245b9ea16b3d4991671022ce4c9e66a812a514b73d4b916b16e2142cccb15e19d32c2dcb31e42c2b98f52e42e4638b315e2ce2be5999616e7a93270b321ba1d2af82e59b31c3c8b995f3843d43a470b3a4981e4f51c2558c307919632e6e8d09593147483497a2e65c9e62c2374748ac9c22f50b089070966314cb1d21ee5e80f243cd518a558b70498ab31c5b8b33845e8b93d40e92dd7f18731a3853f5cc3d5115ad69)
(k 9 20 0x5ac5dcc19c23a423e5cc2dcf51866a8dd2ec2f41e4cb1420552643cb3a33a17e315730932ce1ecb59767f89996e60c27ca347c27c798b7061644af14209527c24c9b09f1a4bd3a44444f88f9731843c82dd735a4b90798af96b24c26c6595633a4f8f27a8614b903c972749da1591133a49f0a30b9902ac95615926644c51902284b71861962665587f94630c579326e81c15acc2ad2c48724cb332625ab0791ea578a10af16b11ec48790578922d630a658f2ac8c28490dd30a4c824865932b5824859932c180f2b589250b3216624ce902ad6b2ce5dc691d22b20932dc59933186b5828da32667f8f20cb2cc61abeb4b3a30a674214c283cb3a1fe352b58b762c5acc1ac2b48b098b2e433a3c862b9218a59cc5b324c8b58b48b4b3a3c81e5a919d66499354197675590f25085987f9262844f860ca31665b9d2b99c26384f8bf0b19765b84d8b59763cc24c51450ab22d244844a6623e284792dcd50b98f32acb58bb85cc9990258d6b2dc58c998ab11f3ccd532c5c8196cc93231a0b5b3aaca666a8b902dc791e66aad26283065197303c92a558b32dce13dc1e62dcbd0b927c199444b9961312b38b32d22be508509670ac9e6b78b985cb56312b7abe15f2cd692f4cb0b719d0b0b3ab48b90ceb324c99662860cb70af8f31733fd671426582dcbf29c5cc356b39964f8204b72ec1fe6598a1fe19644cb731c444c33742dc5dcb784991357ccb0ff0c69ab33ab9abe60cc709f15f32cc3384eb))
(k 9 16 0x4ab322d267447d61069a3e5cc1f5651c24c8578bb0ab674f51690cb1c43cc32cf72648d34476816e63831cf31eeb28bb1975ada93326346a56517f0bb97f69459ad2ce95e47c342675693d4950cb16630c1a93cd6531c3fcbb2642b2664c70b995e7b9426a831c5d8578b747c9506f44f95e2dc9567415e6a863986509d20c71a534cf30ccac2708352b292a1a93cc5fcbb9ee3e96d354768d89ea18e12a699d25c85ad9916e1736755907585d912cc8c71132d60ccad65b9a62bc42c7f9772d66588598e4c8638a13a4b49ba1e60b997f3cc7f96b6a4790bbb3a2242dc2bd6b1fe4cb321fe5ac31c699c23cd6934433cbb8b487a8f31e40de57822caf5cc509d20af3cc2bc749664c98e2ee5ac2bcf33dc1664483d4892dc2bce90ab0f533c5b8b31e42d67a8f3264d307aad62d64c8ff16b07d095674ff3a4bb3543a4638b99a619e1993d5a10ab5642e6708ec9ea1a66896ebb85ccef0b786645d2e6559a61a6679ea1a63d4e11d2b582dcd102e9ea2ee11e2dda747c5fd6534c34ccb19e1a632caf07a9a67587a96531c31631d655acf32e485))))))))
(br 162
(br 165
(k 9 16 0x2ecd33264cc1d55e5592da3266740af6cd9d32634d9759ccb0cb95e1dabc869d973626d57f19d3bcc6ae62ea5b43447696d5e4b49ea19d3bc6a8dd1da2f21deb98b36cc5e5595945e436469a261da2ac24c1da7889332c8b64c6742da1eab39266996562c1e23643b56528c7a8b31bf1ea10210676aca558728a31666584d59d2b21ba564ceaca3d4d31ab19d67c29432eceab23b5993620ab146e7834c715cf2ad7964cc6ae6bb8595730d95b41b2b69730935958b69ccf1792b20c727db30b318ed386986387496ace866c93342564d51772e662ccf1ba5785b5870ac9696757f0674d11dabfaf215e19d5e4ba99e356bface2b22b2bc8d0ace2ce344ed5dccb0bc8ed5dc2ee698c70ed2d4d3ada15a16ab6ae237eb49ea15e1de2bda109111a679591592b46e85e4cf3b56506a96117f675a12e20af2357905395eb6830e578598a7356bfb42316678de33a634c9817933d9f34c59b1634e27d871792d24e8b38d7b1635ec98b099d61caf09d2da16d23ad09716fc1a6b6b4ebf9262ee5cd59364f30d986ca66bc85e43cda91b2352d1ada34619679979585870b69960d15a5770cb1ab2ca3442b2e999608f3cc2bca333d775e5930d10930a73ccc99ab32c1268fad25b47a849946df9ab14e2ac37ece8b4865ada8f9ab68c2da5187a9569985e4d91ea5d4d58af3ccc70d48d924c33ab6a66284bb5fc0b533cf307a86caca2bcf331c24c798e51ba33cab19d2fe61c0f124d1f0830f124dab0b69265e4448498baaf26ac579e23565d41a25d4f15e48366d930cf5dccb176b38ce8d38b38364f55957766472c498594a3106678b49592e228433d652ac34eb29e63ac69cd5996c986e4d4ada0f56656561c6a58d0ed0ad67419619615632dbd2b468b261b23446786649d31c34474976ceaee635795ccff)
(br 179
(br 182
(k 9 14 0x5d4c315ec78f308999e3646747c87c85a9b25950b10b2dcd31a10ab0b734d335dc11f6c4ceb42594bb9e6c583e4bf9656fc3e4c897f68470cff1330d330c79aee2f21f289870d795fc30da963c3e4d08bbafe6cb560b75dcc785685a977322d899e0f11d61ba6c8bf9a6618c88568dd674cf70c1a90f57051f70cd587b9a216a386354cb1ba152568b297f3459d0d595223e3d4d6ad20dd5fcc8b521a6374f96c46b468aea798798879861da67833caf31c7585b82d4f533cd30c795e356679b289b3619e788ab1d60c73fcd922635633c8f9261262dcb28dd34c1fed585788b33cb28578498b734c6aa3e35661cd93cd9b061cf132c6c85496905aad2698788728f534c89af21ba7c86a9b2678788e51aa32c33cdd2ad8f0cf32e0d31e2e2864455b8a728799b21d63c59d5e433ccb8e0a3e342c7ad2bb82d4f90569a67886998e1e23e4cf1ba3525e4e519d0599f2394c7932294d942d9317532e32e6c8d2b161b21fecbb0e0b51525e4f10c598717edc868af26c86c8d13dc1876e43dd7917e6c9f21b215e7c8798872a4dd6742d4364365a17a43c4674d95e45e4bf8cbb0ed48df9a11791eecd811ecf9a6cb8df9b532ec3b727a86f46c99e30c2cc5b8ad1722d46c9a61bd694c386f4bc99ec995e3521a61e2baaf22a42bcd932c4cc33cd33dd8f072cf334c1e6374f90695cb3ccd961c226c3b7a1b2db8375871cad886f5a13626a5935956b)
(br 142
(k 7 12 0x66ce930c5fa165dcb58e964c7985ace132c6e83a45e59d30c30c4999621633c49b26179674b30af3740a96859d19333a13268af25ac344578d0b32ac81723e9d2355713ccd902a59d3646e97634a32cf316e63cb59aa2e663ccf0bb0cf16ec79ba0579e66589f36419d365771961b2b587099e599ee2e61c22a4cb0c98c99267f85e44e96e126548b53cc674c3364eb)
(br 118
(k 8 16 0x1963d4395b50c30ad33ca90cf18f5cc394cf1fe3ccd9977704394cbb222eccb4e46ac33d73172ec8e906e98e344704cf0e505cbbada996764c8b321860c9bfa66dab2d61ca2ec4e4ba8ad3c58f32c1e2658679e631c18eba9868f8ba9992727a866417ecca72e28678cb8bb5dc63d936f467ccc8e29cab58da8cc9ea0cf394b58b59a2deaeab9af20ccb1e1b92b4e532c8f8c886f59164c31e9cb32b9ab2068b7a6e5c50c99e22a4b9065b8a34ad58078996568cf1e454b26deaf20a96a5b10a90f132d750639521865a8bb3a410a10b47ca931c0ad5cc429962a4eb6657105698616a0f34e4b91392c4034b263c89120c34467972568568d130cc70bf0588508ad162c98baae67f97732c4e4ba8ad18e618dd3ac19642c6795a14218e659560b931c5accb0ab33c9339565)
(br 110
(k 9 16 0x1931772ca1973fd7509910a2e6ac8b2aeab5b322d22a45d442d651655ad996c45d5a1159199595950ff09fb722ea3fd9966c1f22a5755dc2ea2a599372b582759b1fe2eed9ad223e3fc6c565654152b49b96840bbb32c9ae6acb6a1fe10b3265a59507fb265a59b5cc23eb4b161ee3fd7f2d60b4b26326ccae6acb522ee1a27f86c9ab42c3fc66433cd315e2ec870d942d6506cb56d0ac20619422c42145d912cc8f91993641426c9b1684382139705731c163ce90851ca09d4d4638c78b13953964430c528a13e432eb99ab3421f2c79390f319b3fcbb9a12160af19e69b1ec88749a11f2da952ba81a6429f22e69cb5233e16f3529cb1e322d09951b3057b1e33c63d975cc5dd6b6641a63945790b5cc15eccb1e365935641976a58f0ad0eb1730b747c32ed4b1e69952d88d988f9736d5751b2b4b7a31e21663d873160ff2a4d98688a96846f4568df9a16c58f5a42e61ca3e4689b2b08688f92c2b485791f1422a4394cb0bb63da965436a48872a7233663c858c336454b2231e3a41b47299b4e415ec79f235615ac786991334219e2ed8f6d423e43869b1e42d912a40cb2a5b95ad757b46fd3f08147cb719e2fc0952dc6790a344ad09f8408e91c28f96e16e5f93a15613a7f85299e1eab58b4a166388f8c730c1ac1564892a12a4c8c704496e2d64a84c8e931c9d0c7344af0344b705796e4e8578344af244ab34c34ccf09d30cbb0bb1335ac6987a81bd6b63c2d6998409a64e96e0cbb1e32e72cbb2d634d7333c15e5b9e67b84e833c870af2dc16e798cf34219e685770cf0af65d8f5a4d32a431c2dc69aee196798c33ac1a22a4cb0d331c33c8597e0d333cbb0b09765284f86583ad653569f8b98eb1e67b8399a64c864d65284638b08c72943e41bc3e8dfab2584811992c2b593a2164fc3ac42c7334c63caf0e9274a92dc5cc2858f0d312e3fd9718e274c33659d)
(br 206
(br 70
(k 9 14 0x4e424c5bad25e46882d2689ee1762e619ec796b3dc1225a4f534d9905d9ee2cc699f26a8488d5047cb710a244d10791225686595212a3447c8a92ca1a2bc96a699e616933c33ca90cf1026a85ccb48cf0cf3dcb30f32ac698c31610d356419e3c8ab5e45644c95a2d433ca932cd13c42a432cb53ac30c2bccf0cbaee2ca5e454ad631e858568a933c2cc568950ab3455934c1f25a50b0499a65cccf0a930cb5067966156699ee19631e619d67085ba3e266bb9975a4b58688d9afe585695a4af17e6ad8b169216c3b420f35844e85b9ea5ad990d106596a19e24caf1bf2dd69186c787c8408d09f231e5489518f345696546ac5dd99644176858ff2d61962dc5d8c363c32c5b8579a62ec61aeeac85d8cb10b2fc284cf0eb17632c9f0579a62ec951a20b52545ccb589316a33cd13cc42cc35941771325accb14acc815e1a99615e3e88f1765481963ac4996e2fc204bb186cc8709525086986997e7c82e67988f9a65b84c8a914a6584b8a930c5f87f96b2ecd15e4d9)
(k 9 15 0x2725a44e4b72f2264f50d31ea1eab48b0869aee3ccf70f30b997e7b9f26a8eb0d29f20a55dd9909f2d5b32ccf309330cbb8684c363c2a45f9fe13323e65840840aee598bb8ff1865f96eb496b0da9970b5aee65cb3664664a10b71867c8bb97e1e64aab23323fc7985f9f21e617e5bad60a13e4c30eb1e654af26c8478b715e2ac1865acd92cc7585acb734c5a467c3d56b0af2d6bb9663325098e1fe63c4489ca6a332b5850952659c21261e63fcc714a16e24c15e7989f2d63fcc70c72eca90498b595e69863966708858932fc2c2f082bd335a4d505998e0b53ccd305fa662a4d5849af26b4b7364e91592d20b4b320b733d392f24d4d33d4798cf16663843ccf2a45f85acc72ec5a4d51350af2ccc3061a3e0b7186bc867ad224ca90bb8a92dc5e56b08933c6195e699d22b22d2638b51521a62a57934431c34cd512a32c34ca90991522d60e42eed7b4abc9a27887047f8f32043a5351ab2f2549d618619e5482746896b11f2445496e30c23d0b01a4913562a46f33cd30c30d11526996a26a2a4eb384ad))
(k 9 15 0xf93327a9a636a728e9074a162167088599617342cd90b99b23a4f32d6b087482dcd347c658b99c21615ccd90951862c26c8cb63c10e5d4d30931b232c639e63fcf55a40e910ae0b1e1c13a58b6c463c31d1f372765935c45dd59075b1e3a62d6daaee1c2186758799aa3442ee9c88597272aca1c22d6da8f55c59919b30e1b53d59932e362c7ad22ca1b55cd691c1332acb2a1b55c46d41a6c78c796b5ccd5b82748789a231e32a19e34c61a3e1a6c79d25487f99b4e4dcaea0cf5d434d390e5152564cc8bb8e54e57316f1752a5b90549713a49cb560b95c4f564473c594ff19931e1963942dcd3186d9878d8f6ad77032a7f98e32c69b660b116e30cd3072ae667b1e1fe3c4d15d432c6886999e0e50b76cccb1d63666985ccdc9ca3d478956bb8788e91c23946787298e85b2608132c69869952326678698f11955d4d13cc5ccd287657367c2a43fd731b978c395651ea63d9319f2ca1c2c78f56656b5e41c29c81a672b1e3d42d6e097223e2e6e08e08704af33d8f0daa3e382d5b7274aea0e10d29a68f9d2b88272b2842d71044acab59a6708e50e55d5991b319316e5cc24c3d4ff17533c5d5736d45cd9766c34c68810269b8267b1eb48085384891725c4bf939665916b4ad))))))
(br 172
(br 181
(k 9 14 0x2857563c1f2748a11b2c68704a1166b288d833d9326657831ce10bb0f930c799b2cc88d833cd913a374f926a0bb3747b8ef18eccb1a0c73746a8f15d59d0e513a474364e90364e11ba6e5990d51ba32c6c81667c9b211a6a8dd66432c428f11b231e6e9a2c6b3ab0870c658788f49b274b1a3521bae0ad21c27c8d17242fc9f8f5a36db8d4b8667c3640d970de732e619130b33cc166cb9c334d996746a41ba3658d674e0acabf83441a64689d3645686c9c2ce8ce83459d68ce083c59d64ccb03dce519d384af0de9c206f5752b4b0b1a728ed32c32c33a6595a7884691d0d1326ce9b2c783267295a364394ed5957918f0c79975d5c10729da16e1b2658c30e099e5d8bf98e6e8e2b5223a59b323521e25a46cb6a74819ec9b3e0d91ee33264ce195e998664c99bd1de6986e9ee3656563cbf8cc8ed8bb1a6bf9b715e7c9a936e6e47b86982845999e7bb32c78778ff5d433c85b3e1fec9b2ece86f58f33a37acb8ce8deb52cf86981667f857b1e569ca15a344f10a1365935e573)
(k 9 19 0xd33e41a6469a2ce8ce95a19d0bb3751f18d19d664af19932c36667d9d34a6cb2217932cc7843caf19b3659d64c2bc5d993066431d9338478828597374af674374c6865c57b2e23cf930c5f8998c32dc68ccf166199274f30b71e6c98cc976ce9b2175366618cc9e6b2a6e32e1b2bc81cada8deaf2ba8704e533e344c7b2a644ad0d9032a598e96d4cb9651c16441fe33c63d0b395796f4ad64c18f5e57532e64c14ebab6a6a4c89da1420e09661a7704cb942326dab7a734ad23e475990c318e32e6440c365d393ba714e6b320c365d750c78c7aeae0aca508c89693a430c30d7547cdd1650d967c1426c8b29bacc8364f95e43dc33cd90d90f9664c317619e3bcc765c23ecc9930d51a63c4ab04fb3e1d63e59930c3dc9b83649d1a61aa578459e2618708f72ad8f0e11d23ac6e8d11e20b717e4e86195e3445d9b27f8cc8af18e3c465cd342d336757307fb2e18d32e618f3031d9965d73326bbafe1b25940b66c84985b92e26cd314616e5585b95a1b334caf1668fa7e0de8dd63d9131a0f369d790d39e65dc5e4cf0dd42c69ce59961961b238432cad5e58f04fdbf6bd6564c0e53a59123a5fc1ca74b1a5e433c5d8b70bb146508d39612ea618b09910dd7045d5792bd8f05b8c717e30c644d369c34c7fafe8f8284bcb4e19e858c8aee39ac7996d18619650d7aca3642448f85f9b21e63649d69c32c6c8e54e5910af1750e5634cb1751da8f8d923abc861816e69a3e32c3a46a9b279afecd8ca89c97532632a34472b1ee08748e51a2bc8336e0a72c88d399b35223e72cd48c999b0d969dc165472c3a43fca170485b220e96541ca50b5217618674aea1868fb1e6e834cd14741cd382dcaea1c15d5b5352644ed5cd6f))
(br 178
(br 183
(k 7 9 0x1ad16ebf9931ad5ad690e09ad63d390d49392541a2d4bca27256b1a1930b73cda15ccc891f17562d8f0509b27f8af2ea5a58b18b6a46cad66e879b62cd98b0f334d8b1b166da11fe2e6c78d48d098f1b27cb26b686782dcc719e4e593062cb931cf313930ced)
(k 9 19 0x5a9b233c638674d595a356c696628c65cd99862ee2ee2fc69c31ced33dcf0e50dd0ce976374a1364ff5cc3ac7042ecdd1661ba3559d0569ca3457905085d9bace9b2b99ab1736cd8f0638768ce97563ccf1deb985dcc73cd8b06c9e60f3675730f32e67f861d730e11f257986bf83dcd1332173132708d50c5b325c85fdad1733546642e669b5a2d4e15a42d2598778f362cd11991a2bc95a3520b9b82cc8cc8ccb26bc95a728d9031cd10790915a4f51de06890a112cc9a67095a15a344b51b20d31762bc5f922284568d90f70d5176cc8142cc8f32bc618bb3645a92a0796645a8cc9221a65d8618c396e6c85b9ee68861c3ccd11b2b49930f31de31663cd315acc83659930e64ce16b48d6743541de5cb721b27286947d3644c86cb72584d896a33c5c8d11733940911b2d2866c5d635c1059b0e0fa65da56e40fa6cb4226234ace8f5166d89aa7c81a6d0872b627cb26362674c9b52193675795b435a638d11a93945cc728c76645cc344cc98e2d4196c99cabc9da1690d33e49515a09533c618b736434c61cc99b215e3659918e4c82b43e46795e698bf0bf15e6c87a90b31c1867c97648819e429a63942dcd90c69a6bf8358d901acd3326df9561a644ccf1e65785b833ab48cc9f2698d933d8f62c3dc638e519d063d9d5cd9917f30e619b2509bab5831a2b46eb661a63663dc34cb51d631d7f0d1374674d92dc2e65bb263421b2d9b0e3b4f30c70b7364ff0d91d634d8f0bf898ada698b6b262e618ecc9a92841ee6a8dd07996e2fc5d993364374bf98e0f92d414e6c8fa1b24684687c8fa664d50ab03e90a5b9ba0dd2dc2d48d156688cc95a69b3a18e34c6a8569c217272864d6d364b35ad3f))
(k 9 16 0x1ab18d47db3067d9d30e2bda30af64c2cc0ff674f3365ab5dc344bf8d90dd33a1a28fa7e11d5e5771ab33c3a45dd9d11d5e5a705ddab34e1b2bcb3a5b4674dd1a92e2c69fe0d967c3645db4e858678d919919e1993fd9d35e19ebc8374cf3a58d17930c1b2bc816a8eaf267867b3a2f261b6a1b28591f63d7305b5ab2ccbc8635d31935e4d29ad1c3374d5862d0b68cbc9a62cc42c3857964caf02d4bcb4657986c7879874885b166e8ff0dd0dd42c61b1e1a11f4468c5b1ed6869867b1e42c344f30b7316599935b4d9063d0b1772dcd316d30c3542ee5b9a63566c9e60bf69c5b8e59fe16ec78b6aee1a72dc658d51b279b268f87f872b521d2474b6b4e26a1723a4708d942c364ff6b43947c8d105d9a63451d034d8b42c618e96b41aa8f9a918b3656d1a91d230cdd63d735bc1a233237e344cc8748d16dcaf634bb81bf72caf634345a161c234428a513a3845aaf2ce86b416e274e163418634c7bbca44cc9966342c58dd2bc0f29c221e3e4e9332c68cb1ee578658dd6859d09d0d31a28e8708788e532d8d5e58f18f03458f674db88eb3e13a1c28eb32bc8d982dd8f5e4c9834472af2d48c79791ca7c8e48ceb323e46a59f19f5e4b313f33ec583e5c53f23626e9d2c6ae606d5935e43842f25a85a95e2fc2fcbb3e4332bc9a2ce9ad2343165cdad0c30d69667cb1e3425e4e50c5b1ecc8c3869b3e16e9f834c619f2c787c97e6b59d27419f32659b4217e69d8b0f96356d0e4b1a0c5b1e3eb420d9b1aceb323a4dd3656b)))))
(br 156
(br 175
(br 198
(k 9 16 0x5e87c8bd30c1b2bcb6605b9b22f4d362c18b34c6397a364f31750e93163743fc62c9316e4e9b21c2365790d18b307f9665fdb332d8f06bd61352c798b2f23ca5fcc585caf2d597a1b35fcd78758c71b2664254d99a661d8b595ad0674c716619d364d58a130c9d16a619b22dc758c760c5fcb346c274c78888768e132c384d917ad5af21d6274638678c746d7317317332c1525c8548c738431ccf5e5990e0b1606b6cc858c35fcb785b98f1a96743cd115e416629d8b09517a43ae6698618ce8a12c265b0ee18b98c182e46393e15224cb75cceb0d90d93145ccc73cc3ac6385e8a1364b316f22216f62cbd2ea59472453870926b99a69f81b2bcb560cb17a2cceb0499866c8c76cc16632d610c71963657970c18e658d28a130da308d99e31cc79111ab0509868d8c727e61cd960c045af27698e0cb22c638658bd0a130cb73ac19e459e20c746c9f9b2b994a0bd0ac97a639d218a65819d68c9331c594cf0bd30c14a658cf5cced05ea3617a9f9b21732dc20ccf1731b2619ba1b2564274e934cbb)
(k 9 14 0x1b22de365952f42745e4bd07cab22d25e979364788bc8cb3b434ce167433c3b4c70c73842f4d30f3365ad19533e694ce83b59f04e9ead683b5cd0d36b5ab1ab674d2af22f22c26999561c1ca3d46a418e679ea18e2e44e97332ced5e460c13a384c75e59d6641da658d69ca33a698dd6441ba675991955bd594d416e7a8628699d2ce8d59ca1671ea6587ab1e1d61d2698f1674ad33a30cc716a43c598f30cf30d9d1967885e4675612de659d61ab2363c59d03d59d24c5db66698b08eaaf2728638d31ca17231ceb18f5bdcd2f414218eb9ab21ad3aca505b9d634cf5060d592ec244c19d61832ec699ea19654b3a6e831ccb3220c71d2b98b998a1832f460d996755905a8799d6658728b51d6b98c30b39791d2b98bd31c3425e81e4cb664c52e40bb33cc70b997665831ccb3acf53b57505a4b5384314eb042b5a3ac638d689533212a709a6568408678bf1764a9b21d631ce5061cd923c316c39721b25a823cd327e63830c5848f364f90c598e5bcf507f0cb18ece85859d3165bcd33ac6cc1f434b5a382c39ca5e83ccb99833ac3ac46c9118e698d907584c98ed49ca6e81266796a43c2d4cb0b3996728498bc98330c5e4c59e60b10e12b462b32b99d62f22eace8ce9a50f55d57f1a562c26e708488b71022c4c50c19633d4ad062aea31658cc1b4a394b9664c73b565))
(br 172
(br 118
(k 7 10 0x6645cccfae66598eb9b3a4e8b796739432cb7b329a831c7299959cb1b4a2de2865e865afec680a75ccc733c332639ba33a374cea865cc5d8b198e6797a19e728b999d16f314cb5d463433c5cb065ccb392a332568b793f19d58cb397a6390f0b384898acc8ad17a7585685697f1a559cc739565)
(k 9 17 0x5bcc797f19b2c6b28cbb4a19b31eb28c7ade1a62c65cccf65c55aea1755dcb9b0a18f1f205599e14263ae672aea2e658c3956f65434621663ae63064cd776142e41d6b3875b0a72aca1b34cc1b25ddb360c2ca615771752cab796365c352b2a861b23129a84aaca36618e67aea61434cab5cc615672f5bd1431690bb50cd91990cf197365370bb0d4b32cba861d2c8aee1b21b234d3f5fc3a415ec182ccf93656117f3523ccbd1110c31d2c7b461b21b274b2e0d9284748ad222c8adec6865d851a6678c713a42d732fe332578d318ecb863857b2e32c9d04295ab2aee2ee31d630ab057942678c313a167614c715ac1850d776341a6122708eb23434c7595a015657aee638cb3849d3146344e84698d2bc34cad3c415a428639421352146149d12a3145289a8fa30a4684dd77634af3a40c698634c5f8bb25446c9b8ff2ee58585161177634f923459c186bb9731975a58518564c3e56316730a58da51776349d36426c59cf31861432eec686193328659c31e61ac6d28b19761af15ebb9e66c8b39961973c48d9610b396330c30d6163c46cb71e6698236c1a861e234cb18c72c230664c60caf2c69baee0c75d4b499f2c6b98d296318530678ace6797ace83e4645995dca19692fe11131c4a8c198f3e463cbd5bc5cccb8b087599d1769b97a2e6584f917f2e6674c7067ae616e33d8f1961f2698eb19d09d2c65098ecc860cc71563fc5cccf3957500559422bd915bdbd63c66433263b7ab985cccb98f5bd750cc9732ce4eb3a9a831d731fe63c382176c194219933ec19a1674274cc8cc9cabba6e0f360d3f030628573275992c23fd6761431a558c68c69a62ec910bb17a1b4eb1631932ea58c4fd8d1b4c70f9075a6e31cbd1e716f6359921427e7f93718e5a46356f2c66c858cc7132364e5594dd))
(br 176
(k 9 17 0x1e20913bc678f11d632cc50af3a42445a9c2167614d90bb9c25280f32bcd3043d832bce167463c1c2bb8f3674cb05c830d8f385851ad654d92743fc5bcd318333c18f1fe5a9c23ac286709a6b28788e118f34d730c199e27e7986f1865c8619c219e528ff25462c9fb0a0f3654528cf3e4d90b314a6582bcc30b79c26385bca1b1e698b7863d6f6141e663d6f3e4d91964eb1a1a15bcd59632fe6945ccbfaca5e42c6d9aea2ca2cad09355dc2dcbb99331604e92a2ada126ab7b0a30a1a6ba858cc336467830cd916530a694cf2542ea69956c7812a6785da1660d7310b1e669cc18c198f2dc34267867b1e52ade1753065d860ccf295436341ab2e5852de62c1b2b78b1b668586ccd960c594ca8d90b39e65c85bc6c9e648867b065b834cb90ef1d21726c92a1831bcb18c31a434cab63c2ce6c8c199e52b5a28658cb390b0b99832ce488b3b1e654d90ca9b2bb8b383eaee2c660c9131c16e2ce619b252863d6732c2366acbaae60a55d57709aaee684c78a5306b383bda158ccf674bd03e463b06c69910c7b1a395751832ee59d850c5aca63c5bcc1b5a1352459d18f18f5bc5b8ff635a907f87cb1e1b23e46394a18b24460ca52f58d0b7b1a60dad0c7b1a286c1b3a14a12260cc797a14a4eaea0c697a488e5595d118318d1865dc31d832bc13ac299d31a658122698eb63d65384dd)
(k 9 13 0x66c63d8318f69d730d09a6bb99e17563cc305e96e30c30c6cb1a3b417a698d91da679720af1da0b93b4bb33c6e8679671a70dd66577316698664cf1a67295606a4b5254c318f0c797a40872a2206eb064a96e6785c9e618d3846e9bd31a2f46eb1e31e5cda718d31665d7734c7295616a1762ac8799e394ed5bc0ab5dccf0ad3946e84a8e5364ff0cf16a34c3b41daceaee6382dcbd36419d33d773060d319ecbb1e3165ead219619d2dc619a63665cc7a8d686963c3a45dcc79a6ce95a0cb42c1ea2dd9d34c1e26999d30c2d43c59d05dcf1675690d0b3a6399e5e84dc294c75dc33d830bb30c30cff3742ec6b4b50d999633c66465aee1eac18bb8cf19d60cbd31c2e459cbc996729daba8bf96f3321da394674d960c5fdb30b7996c78674b518e1f26c85c8c73bc769860956846e99911160c69d9d0e51832d45cc6659d18b60c60d7931ced1690e692a0ef255a92f46e8729da6758f33c02dcad3166998e7a82f4b90bc95a639ca15a7085cccb85faf262cc73b50b0e10cf0368b55e4c598e7685a8c5862c933b4c73946e8284dd364ff59563))))
(br 120
(br 175
(br 101
(k 9 17 0x30e5a5851792b40c51e45c9d62d426247c930bc9863c9892d22e64495aba810a5caea0f55d424d8f1755ad692f434a628618693ac6142d9aa24a6c9661b25f93a1692ccd11990df93ab49752a446c5a5871691162049d0895d4b196a34a2f2b48564d11691a454aea5e8df8b4959152ba95ace8bc8c49a5614ac8568b966433e3ad591d55e5753b419530d872b218634d6918733a1636757105e8a96756919d5647d0354548b196a31e5ead2ce9950e51871995a59d615311611692c6bf99517f2d26740f2d5ac2c38d58d9b0e19eb1b1e0b91b2c396f2d213accb0a59a7a30a5bc6a4d1b0e3562d47296f6240bf6a4bcb0ed28ce86ad9d6a4c497958c67c59d7917943c2a5c90bd1ca34454b12ba847da331e61c46dc30bf34c08b68ccf58c3464990b44c14e2c6859bf5fcd15a56d1131135ace19a305cae221db31a61a334458d710ad0ad11a264d15659d0929721a32fe68adad583b52532ab98588d117a0d990f24c858cf63c3ca4f57f2f2d58c7ad609f6cc5c5255ccb90c7ac215ab99796542361e4ff26a04598621c472fe26aa59a231e1a6ce9735ac58c1fd6b44d6d1b30d13865ac24d63675592cc2263483f9522da6c8348f20b315222c792265c81fc8b5645e41a5a918f2e65c8baab2b598a1fe5ac5ac66c8b1a90d122dab3cc12e27cb309721db308b039b5243c1892eabc9724596b24da309717e26cd347d8d)
(k 9 19 0xc72b42b4ed5d433ad4ada09f1793ccd10b335469827c8d1da67b1a30a58c0d12b467b3a15a5a8ac9da3ac564c75d46a4724ceaeab68345a915a2d4cf1ca2fc758c318e354b3059b52c585c4b32e46645c98a1721852e5a914a748614b909299e3446394abcb1a49829cf3023cc73a4c31a20459a231cf31d62fc1aa43d8d0459a2ba85d48f31cc317429c166c7ad26784b87f0d588f22c0de459a243cc308b2fc75823c61b56186b197331c46cba8d585a9e6458c799d58c22d7333da707d1a21a24d5ab15909134434569167116ba9861a25f8eb08b14a19d3cd3f31c30c122c692618d186d59160fe3b41a2d597322c52861a1eba99e4f8c68a919d10b05917249b1a19d755751741a221624c8f175ab1755ccd32f427c6a8eb0b304889e96d2d4b358c1665eaea678674d397a33cd33d463460c5cc5ab1a0e5634c724c33c9b024c8b5cc3997e17335660ca58ceb325a417ab9aea678679aa34e1f45698e59822d8d045845972332488b56343b45a84597aba99e16a2ccd53cc6745e849ada04d8ba5eb1a1365b469c23c5eb3a4885c8bd09b2b58d2e6798b498d33cd347c0e961cb48538664b31992fc6193a6946c43d5692d59d0369a527c294b518f1262d5692f5850bd0b927c1e41e5ab04c8da2b26a93a58cc319d166678c70614d31795cc17eac8a5675d517c3ac274b30b333c7982fc9319e69b7e2d61e6698c298692b1a21e1e61a6678c68bf24c18e33d6343da713f31a61c9f07596343cb50d0ad213e30ad398f6342fda516b07f2c6678c32d52516918f362c39a559d6d16917e2e25b5ab05c8b317e4eb1a1aa31c548bf17230c31c33cb91862fd6766417a758ce98f16159cc361c2d23168799e2b25b4b898631d63061b1a1e630c730bf224d34f4d9))
(br 165
(br 127
(k 8 11 0x4f8c51aa34409316a6c8b398a798d12bc2da5e4931793645d51f179146579630bc9567a98e12626c1466356369c0d12bc472ac5b5612dac586caee5cc1b2b6b121b2c682359d1675b4c695e448b983d48fa862f2b995611679823d692e65dca304f59d28cc6ac65a99e16d1e461c5d47931ab985b57370c2f237aba9da1ab5c53d1bd1ea5d59d1c35b56709358c1755b4935e4ba99d6f4cc97564c13a6cb56b38d95b4c49712ea5e58706656731ae99a71676ad730bc8d924c22ccf58dad0b495a2c637ab385ddbd5e45a5755b45b45e57f2e658d8d344cb)
(k 9 16 0x578c69de1852eaac876ace266b68565852dab999606897a7785e85e9de2bcd30af31c1a29a8ac89f2ccbc8778cb9a229c999022da564ed32d9d1b30d14d4f51850b32e6b6878d932e62e6b1b1a1b22dab98b48b996631a52852ace58d9d07f32da1173042ae607d5cccb6847a9562ce2da3d5930c6adab9a6a1b204a95e46b3a50c599932c6ce97319d61464d752f4674cb1931962f2b9956ac85c449487b3ab6869cb36345b56316d08fada6bcb310f58c4f458d8d13d5a495684674b691f2ac674b98f54d4254ba810a59b3258c43d756741666c8ce9262ea8f8af63411ace8d4ae655ab2c185185e45eadac19671835cc5cccb0c197a32d633b45b4bb9852ea1a6b38c199d1a3306b68548d313d2da5d4ab59cb89260c6b3a5d455ada18d28d712945b45e822d6732ced11f1960cb2f2bbb3aacb366786845c8ed5b42cd7116d5e45c5750b698d6842e5755842746786cd692cc6fd792b20748ad5e45998e1d22a44489509f3145a99e09924c5b4810f2564d52bd9d1852c25c4b496d19d56437e6ad672d22eab687b9975657f0b11522d4cf16919e2eeac95e658b48c182e4b35a4b382ce59972b88c6af21672cd6d24c634275670c531a32c214b32f2b684684297a2746658d5a5a10c9b1aac9b20af306eb8354af21c614c38b0b3e624bc98d049ad2166b6b064f89a8ed33c352c1ab22d2614b698d2b2bb8ac9851595d467c3f8cf5b5a75ccf3))
(br 176
(br 182
(k 8 13 0x63ca198731647c5e85c59328639229442d8f1feb78d09ad17a5c56336416b47cb91ca31e264bd6a433ac796f5642e4344b58d09725e84c9ca0da0c7326da96652864d6b2f4d91cae482f59d16b47c1eeb58e563c2f54356450c2bd9d19d0cb5ac8f82d4d150cbd11f0e4b1ea1844b3ab882f49917272b12c685e98516b05eb92d685a8bd5c461d853644d5a96c414364d591873164940cf2e58f2ee87b72ba8df88f99d63cc1816a49b1e11a2d44f9b218642c7f9832bc674cb34437e5dcc79ee2d45dccb2f418b63d6f61569)
(k 9 14 0x26a6a434d9517e1a6628659862d26c87990b2d661c2f246ad21a29a85dd8526abab3a1a21d2364a50599a25c86a8cf6a469c7f8bc87fb26c7874d8f6b4ff5cc2bc6cb0623e32d595bc224b99b30d918f61de50c799ec18d08b9b1e0d15ccff0cf31ec1b525654315e364659a710f5c4c330614a8585a92a5c58f33a12a6c9a717133a6599eb182d58f1d316ab9867a3e1de3642d44499e528459960b318a6591f095365591ad33212258c2e5871a62d4d11cad4ad621613e658254b913e15e6a82c4b934c5accb3cc1633650f1161166589f30c42ce52758d085926294c78b3b0e1ab6946c58f5bc6943a4a55ac33c31e6756724cb5ad25646846aae65bc1a461b1e5dcc1ab2068b425dd9d5a463c366b398b306498c7ab2174b91591d252aea0d29d2564d8ade1d25d59d4d460cac870cc199e34c558c363c19e5284984f94a5cae60f72e434ed0b0656415660cc3b4e2d58f50c69c5c8a50c36a5a930da716a3bc7b8cb63c356d4b063065642e4ac85cb52294b8b1e67ac60ce9224c8e90499ee1eec986591f22c156c78cb23ed484587f196d38d48ba5c88f8d2b3a1a76d465b1e0ab63cce91f6155902f99e31c16a3dccf64c31ce52956b634bd05a8635711561663dc5a92a5c99e162698ac8953542d4e50698639ca1a633cb96a430eca98d1727485fc6756b63559067b1e0d2d4869972b497a18f6cc36ac785bd8f2e25dda964c6a4cab0e172d58c387f87f8c363d6f2ee1fe19e61ac6598678d4aceb58264bd674cb1632b22b27981b5995dc3e86f2cc5384695e0933dcbd0b92d421e10f25da72cc5c45c96a61861d6727c33ccb63c5c431c5c8b393ecc8b79636b4ff19d35a5c56b3653d))
(br 172
(br 185
(k 7 12 0x6dcc78ceb0a1a2ca85e8768c4adab79630ed0b7a62b6b260d10ff64d6d2c6ce99516b3260ff64d9d0cb3b4cfb0ade8768354c1b0a1833549a93a2b59d6646145b59313e0e53b4c28c2b3ad99b719d664c28618a763c8b0ed2da4d4674d130ac9b3e18e2d6c997a0ad34464cbd332b48659d60cf2f46d450cbd0bd2143b4913443b4a575575)
(br 108
(k 8 13 0x274177204d511acc89f97a19735459cb591a0c359cb597ab484f86789f33a6148d050cb199e46879afe11ac292a13e57aee6145bd7919d60c2ee67a865fc1747bad61865e430d9d58cbd63407f634d297a2d631eb3b0a16f264a18d99aa366b3b322d663c9502744ab0a664c1ace1930bf19e4ab3212ac28c35dcb587f869ccf255630f72c609f5dd690bba8658cb5b1a5eb3a9e837a6a98d0b5b2659da567437a694c6b3a31a33a5fd69214c49a26156d)
(k 9 17 0x4f835468b7a6185289f33c09931ce904ab1a07925431c8104aa1e31d836f420431c9527cd516914a27ccf09f16959cc51bd2d22640f26195a68b3a18d3545a4d13dc2c614614622da71eec687bad21362cc51aea678559de3ac65cbc93327e5fc65cbcade0e19a76356b50cb38b49c933cd30b5ade43c6a5630b58924585d54316b2c65bcb4b520873450f17434c19eb5916116b197504baea1166a85199e87b4e37a58d6730c186b38cf27c146778c731a64c458af18d3bd6b27e27ebf87bace69867c8b236c6ad660c34d7708b21eb18b594318314e3550f5d4b39861335dc30d6727c1a650c34d772ce27d9f1675fc5fd3f3cc1eeb5857821457b7a0d31a4f75ac386348850922ee5ac9150d8d10f0af10f5ad9310f60c754c990f50d750146d3a1eba96909b1a214622c428d392a348a5122c6ac60af6f47bace67b3a5e82ad932c65fcba8cb96d0c69fe42d7f17f5d41a2baaf2b785a5850ad09915a6153108b2cd8d0c55d4634baaf2b58664c28b4afe9e8ed2dab38c49632fe31a2622bcab1755e56b1750395315b4ab1895e56f0326b4a7a13e998b49335b4ab59c2da9985b5895bc5bd7518d58ced63c31411ac69a208b10a6797a102314664ad1692f42ad931a258d3308108d0558f2569a21024e8275851a26a84089d1166284e8d310f19e4597ab582b442ad230a5a49d0265976159919958d67674cb0ad1c32d6ce860cbb97ab68d10d318331c5b59f16d5a53f1a50cdace5b4c19796f4caade1da06995a2d62ce4e9aac2b3acc82b4b79167542b50f2da18e11628c63996768b78a1ad643cbd5d433679834d9b0d36cc678d15dc69da30d9aee33d8f30606997a15668aeea197f1a70b3116658e9055afe43cbc9a21222bc6390f3556b6351f)))
(br 133
(k 7 12 0x1bd5c45f8c71963161723a57133c3265c867ad2c686983458f2e2c68c699631a0bd16ac798d5c4cf6741a63a46c8cf63cb4b2a17322cc9b1216b326294e91a96257906198f34431cd90af1b25f8579a11bd1bd674d3b1e698b38bf32c34eb585c589146c78c494a67ada0e531c30c174bd34c3425e96b0bd63ccf16718e6c4b499635e5fc6798f63575)
(k 9 18 0x17a5b42f435443c9298d364674d124db360c364bb831a6cb0616760cbd675a105c97124c368499523540d6568438af24cd10d496734cb8837ab39a6b48b4aea3a42eab4989132688b496a5e89285c887ae22a53d0d52ce0af5c45c56762492ada6c8b88d517a34421cef15e65b1e2e632ced0699520ad6742256d3442446f56916a31cb78c78c791e2fc8b0c78af3450f2f461c8785dd312fccb05c59d0deb3abc98f43c5e45e56d494d95ac4f41935c45e99d2958d1c918d06257143d6d2942ead6861aceceb0631209b2a59d2e60d128ccb3b466459d690a33b41bd255991b137a16aceb1660c3a5bd2c45e8428ce97a32ca90b317a2a4d901bc856f4b904792630cb55c53d03926c86cb329e87497ab8b2a62424acb89e8a19726542e49283a4b914687b2e36a674a55c424c624a533ab9b1a0879462d433a62d97306b497a17a5cd8d5d45d41bd31a54b72392d4b3a3160deb16186e1b2e152c6b3a64d6910f1a22f42f4c68c68da1a23dca91ca32c696242f4659da35231ace87958d625715b58f18f21e1715b43159d23412a6756919d1692e57116a9e89e89eae231eb683e88d19321e2fd6d674634b53643dcd390f1b232631a5a5a921ec78b52f417a5c8af18f24a2e233ab4a7a5d4b33d46745b53118a2d243cc685fb3a34ee1af265ad66786785ab1e31e578428d595e0588961ed7316d27a4998e0c731a4982253d11a1721bcb52bccf016244ad231c5e463d692d4cf1aa7a9661b218d05796ab6ae616a16a449ea27a5b4d933ca30d50b533c6f424cad3445a4126c6ae22d263575057b52b6ae60af33c2d2579a2c782a45c463adab398d364c306292667418f5c5ab59c31a3642fcd59a249af20c71792fc9374c1262bd730c705a9da4990612643b2e2f21a431ced2e22ee5f845b0e17eb5ade27a33a468b98bf24c162bc8c528ccf32cff))))))
(br 114
(br 186
(br 175
(k 8 14 0x33c2c65cda72ca2d6658fe1221fc698c72ca3f8d11d60e6332b28bd31c2dcb29a65683a4bd1725a82b4528cc972bc82b4b9624cb0d59c95cc24cb507905bb325c9961965e8244cc9263662d4b734c9d6b41626382dcc76d46a91f2e65e4a507f2dccb0b939a1a45ac349596d4bd0cc9795cd850a131c5d9260b932cb71aa23e24cd30c716e5eb6663ca123e6446587f2ca19e32a2e4b70cf1a47cae614a2e47c9596ccad02e4b332c244d332ac3b1a1736546443aca53a42ceca8a5664654529f2142ac9ba3121f247c6ad7968c2f469c5e9661662a4cb18347c47cc79835e5c90b91f25e5875b40a15ccc2ab22a4356b198318d565790664b992616ab19961ab2e658ccb2fc0fa284cb2ec2c6659651795cc6951f31cb90bc91f68cc19735b4ed)
(k 9 16 0x1a61a6634b91851a732e658635851ba698c7ada10f1935bccb047b4e31eb79a6bc869a861de63d730b699369c69d8532e34eb998eac82da64d8f03f996598659a650d5916d58431a2cd590b950c375990dd15a7cacabb82846e8b790f2ee638ef564a596160c34c7ec34c294cb176d98659dab186eac25b430ade855ada0a132ced05db0ac68bfacaac82d5611d62663ad591b358c2fe2ca2ec59ade0e6594b6a7eac84fcbb1362cd6331d83034cc68c72e4bcaca10f5e4cb18f5b4b387b8c285bcc7b4ebc996594b9ab2b596e099849ac64583c85a9525b8b9ace5d8b3055ace2ceb982b4b317324c2eced2dab196105b96d0933b5735640fa5c85c8b5859ac65b8ac95656aca638b19650a11a2ac97e1592ca75850d592acdd1632ca634ac8acada6a9fe2862c6564b2b961f22456b16b5cc262b58b1ae6d3856b1a1e5af36226e8786bd6331c58d9508d97a7c8a91633122367c8b6ab24885ad93165177444ac89b9feb19433363fbbe18f634b98cb10f1961feb995a18d63d6d06931e5e869cad1792f45e4cb087b1e50d6d0ad1ba5b5735642ee63869d8d3fd4b16d585c90a58c68cb1832f2b2863ae6ac95a2e62e6245595b4286ac9ba5586bc704b994250d590508fa0f2065ac6568b194ae48d21631e56d06f4a11963c9655657903e8a52ec4d8910b552ca93b4cf09d11e2e4245611732acb28b98790d98ed2ceb98bd0ad0932f5652e4c71630b998f58dc91566785b4b90c4ace18e5bd790b3972cc8b7952b19960c72bc5fc2dc4e8a55bccb0cb33c32c53b1e0e09793b4c68dd31d655650b))
(br 198
(br 175
(k 9 17 0x60c10658c9b23e6884198e5e44443457958cb285b9b218e509fe5d847c22d731cd0b1630ed5ccbf0d9063942183284b75cceb0bb0bb0d1b12bc8c5acab18254568830c7294594a12ed7333c12ab98564bc9852da8891f04ab522dc50ae6594132508b7364bb04a8b696a2843b4b6ae62b4ff14a12a1893b4a114a3125a87497a2f256a362b26a99e0c185d23cb7172306539d61da2f23b4bd10f0fe2844a9b213a42cb68285cf60d1f1995943b45f8a711f2e4614a109d3a57331c9305ca3e16b645630d7b0ab98b585fc39e8898f69ccc926d18638d4ae6c483f9735840b92b48896124db311104990b31dab3665ad635e4cb13d1632e6b68c49b10c770c386639fe2f26445958b33c2c6bc98b11f31eb6b9238a625731a45fc34ebc96d09e98e2dd7f58c58dd30cb1110cb70da733eb58cf9a905696d22dc919f2845fcd796eb98fe2c60e1274e4ae6364950b705f9feb1b0e0930a51264a8b731c3325bb0e0639c25949533d830cb0cb13a2f4b903f9968d88f1aa14e47c5f82e48717e3f96e05849511f2e6c29264e98e08f98ec28568bf1a2bc9653fdb32cc3a6c296517f2da8f9630d91726a58b04791f18e274e108f2e4951873a4384385855e41622ec9d1a46cc35663cb92ca6542e56d61c47c4786ca7a2b4e1059b0e14e6ac8f09d47c910910b9594952dc25413a8896529c3a49321c384498b109318f5addf0bd1c221c4ab9213a2ca25cb961d0b05649515a2a448b2212a2b48f9c211f10e4a8912d42556533cd3)
(br 172
(k 9 15 0x6bc5982cdaf254b69aa34e5acc98c2a621d14c57f1835b42cc2e53135ec886cd6b3062ee5ad85664ad185183166d7ac20ff332568d48ad2da6a96150c66591262b59851a75b42cd7f0d558c5fd0b031d311665b8d51310cf2ccab5dc0f256af2166166b797f0ad58c5bcccad65856532c64c166bb96316328634c1fcb31435956b2dc31d830b593f3061d2bf96e498b78498b331c2dcd342c2cc3a4a50b32441c75ad3d28458ce391a2c2b28a186916629cbd33cd90ed05d8c72641fcb296e7f89bb662fe4987fb360c73b58304c976b5817a5083c95a3f82cc7f294392568508f22144dca51a431ced1226784cc5e5935bc32c678332c898528498a6616621cd30c8859b0ae9b261bd326dbaf20af34c67a86b58598b709133d832ad110af16f32c2ec578498529b2284284469372bc95069850976d385ad1b34e1669b95a0b34dd1108db92245891a42f45d9da678578d30b312a4c4bc83556b50dc936609333c659da5b87582ccd51b22c6499761760ad254b333c2eced3fc5bc2c2b7815e678d35bd7927ec997f16f60c0d36a4c4aee306b697950c17a2ecb28e134cb72c26a5651c257a86116352699833bc60c50c9332634ccf1c32862ca122888cf34c7f966312988679bd1c2bc8e99793dc34c988b332d6b2ad8f)
(k 9 16 0x2acad1ba0e0b325696d2e42642656d6a4374b68b696e6c8b78c70af2ec758558599372542942bc5bcd91264a8364955cc3e4ab63ccf16f16f2cc3ac234bb16d2ac264b68b72cc3a4dd5cc2ac59a867f863c5b88734c156c9965306166638c58b70e163cd35bc294cb0cf98e12a67869b1e32d7342c1b32f4d907b9b210f3643c99e1b25ccc718732ca50a1a7a3742f46e9d25e43c83c9f2d48428af23e1792fc16e4e8952ccd90d959416e4e9967084c88598f067b262dcb330e6c8f95b423e3649d09d32c7f861d8f4f431cbd05d0d917f5cc32d1f2741fc7b8c71a65e96e5c85cc791652224c8b98d11c2bc8244bd2e42642224cb525e45c85cacaa1956b5ac21ab222b082bcbb5943224c4c58d8b525b5651962fee3ad616f236c48879ab35e5fd995dc16d32c32c4a9875856b30626235eb09eec787497931668c2c26c90f1fc34a221f2b2b4e2223beb2b2e3be1f25e47f5dc1653656b254196bc9da2c22547686cacac186a8b691e1a646c6904696535458474a36624951dac799e17e2da5d867856976166b6a222da2c25d85d8c3af265db305dbaabbae60b92ec2cd6d09316d2cccf63c2e45b4bb166b29fe18e1af31663aca2e615e2dcd90b963d611962de356bfaf2356594c78c733d0b58c46c24c8d88d9dab69650b35842e64d4769655dcb09562e658c332bb870ac2bc8c48b1977326de85db4e2eeb98b51933656d0c719e2ed653fd4b)))
(br 216
(k 9 13 0xd49772acd31b20d31762ee599f2678ff031d832cac28d689e9a6352c182eccf9ad5cc3ad830bd2cd855bc6acb283b4bb21623e1a4d310b60c2dce1863ae660cb35bd6d09e8dd2da30a859a62da32c3329e9a660c9316f27a386b69662da1b359cc2b3216e7cacac3abe27e5fc678598c5926312364cf13132d5f0bb166286b99fe0b533c2f4ed30ec18b98d917259d0b0d319116f4f4cf1ba488c713d3543e4ad1da5c861cf95b4bf9832e46f49e97a374b68ed6a44f46bc284f96442e5436642f460ca185bb5e9e8d7943374b693236a32e0ff3845bb229e8a18a11326e96d3656558c2e405c956c9aca172c2b9a03e9265a85a96e16534c679f22c40e27c861cd91fce48ab2f461c594b761cf935210b1fe36869cd91f5c911f32c559320b3126196858ff61c50cab2e56d14316662caf81c26c92a6786c9fe1f22e4ab0b3156c186c9653062ca59cd363c2f4b2966af834d8f165384659561267f85c8e142cb6b0e0d95ac364ff04ab1e678c7a162ce65ac69e85b96d03e96d2dc578b39562ce2ca3e8af1672acd30b58fa6593217a0d92d65b8ab265430594993642acbd3e4654e937561)
(k 9 15 0x30a7f86157737e3fcc7b0a4fd6b18f59c322c7adeac83b447d4b0951dab786c9a961d8516f30a30ac3af2af9630d90e15ac8585c8d68ac956c297ab08bc8ab0b90b935418432e5e461564ad0565830ab5e4c71e4354d96f42ac7c9790eb17931c7917a365ad1430b92c6bc9a90ad0b59932b4c7564ed59457cb5863d853065bd590c98c9b1eacb1206996a2f58f0790b796e42c2cd871565c83c967264cb0c79ab58c61d6f0eb0b72ec59c933fc2ce498d996eaf863cb75ac5bc244b18fe01bcb35bd8f254cf365610bd091264764d9055ade35e5acb398b64c1c26cb0e31ea1ac21f21723c85c93218e19343c63adeac95ab2a7a05ad632be5a9aa29409333c5b89114b2c6529b2b0842c7f8da1ee2f2658bb1f43fcaf2640cf2d6ac90b1fec983fc85adeb095f16b2beb18fe31650c2e56522217718ec98c7b06ac863d934cc564b2a7e34e594444c599e0ff59577306a5956064d791e447c2accb2e4ad16f16f5e41e4ab122889da2222f4658b19650916a4b097216e2ad791791aa585c905acbd34cf91632be42c57cb5859a16b08ff365875b42cea58444714c2af26255f2c60c719ec28c2967099b0a50996ac9da2be5bcb5815a50831ca126488b0aac8c28b39b2b09ba0dd5ac196e29732c2afb5a15a3162e6c28b0ace2ce5bd59374b1b2a2d643cd9858d950cf564dd06e90f6b4ab01568795ad6b0e07918e177306cb8c730aac8b92b42b4c39d6365bd0b99670cb285590c72e431cbc8b958ced5943fcaf96f15f05d932354ff19e62464c33d6f2165fcaf96332c64cbb8c9855aee6a9832fe1965bd8963d590295770f763caf8758931632ecff0b78fe2b24a99e6c8b7855aee1b35dc61d0b59ccb5843b4c7858cb316764c33d432c2bb83b56f62c64d850cf60c364365bd61d654f599))))
(br 108
(br 180
(br 176
(k 8 12 0x6953d18518f0bd5dcf76745e412ac79ba38e2f2ce8c79ba4e85e59d35a5eb2a36657cc1b3234ac78bd0951836cdad4f4275852e4494234b70a197a7bb7eb1b0642c35a49abeb795f2e61eeb1b1e1122344e96a332344cb1feca830c9515f31e758d10c31d65e863c9f1a27f82549d1b32346889f97a61cf30d99e633cc78d996e7b972c6863c858629f227e63c9f1fec6830d8f060dd963d850c698e32c634c35ac61434c6190b392c7832d855ad9d16b2015acc79836358535a3e4b7274059c9333d8f1865ac9516e1667ca7a7083cc5b9ad7fc6587996a34461d8505eb3ac785b8e296a19d3065ab1e684f90b71e61a52dd773dd6d)
(br 175
(k 9 16 0x2758509d18e3fc2f43e45ea3618562c9d0c293a58cc71feca85e9855645e4b29c2ce8c281558513aca9ba1663a437ece90f0dd1a22f4b71f2ac860d1f3820699f26ab3a708e11fe274e13545659971c386ceb3e2363543826a9c2d98166dfb3a384910e118f16a749252e58510b0cf43c7c82cce12dc92b161252e4ceaf218f5e5956341bac6862d8d49431c664c586a96ec6b3a1ea18e46d9d09f3a492af20b724ac68c4b322de634d508d3322e269b4a0c5a4ad98c5b0e19661cd52758547425461832cd5316d981e6ac8e129c618df926ce8c79591596742cc274c70592dcf518b36631eb3972cc88984e9260e12dcb31fe31e3065bce130d8709d18b29c5d8d18b75bc31c5e8b516e7982dcb5ae21c25649533c2544e84a9ea316c7926698d198b0ff694cc8274f518e3fc70b3a31a6d4d29ad1722d4e958d3d0b318f46c32cd311131eb1834cf317a0cd9f2e196346c16eb19fe1f26ab3a1c51633fd7f1634446ed8f61d6d)
(br 165
(k 8 12 0x17349442b425c51b5dc56488b320f524cd0b1617256488b060bd2ee1c23d495674c1971354694c298d04fb66ce96d09f14e2cc33cc70c74fc3d53d31a6a86aada18d355592bc2b23d4c7275b5062a3a3d43d49d06293a29c2bcf50d99ea599aa1971af4f44f4bcb5a1665e58d6ccb966427c6987a99e1aa3d4af17109eb5ed997213e3668e8f52758b3cc27c31c3124e93e5c858ccb2a4314314cb19331c9f94e1965a847ccb05c9264cc539e65788d8b51520b559caf2c6678b39b32ecff)
(k 9 16 0x5cc3cc678ff0cc99e3fd6b65c6bc4441a6599aa678664b719e30c344af3fd770d5222b7843c9322233223c8db1e2fe1aa7c8bf0e143d6b09511b6740bd62c12acea7a5b4d519d35e928e915e2cc674935cd1b12517231a3166753d354b3b32c791113d19321ec688db1e17abc867492b1e43d8b5accf0b584eb1ec585ace119e63a1606198a2fc674bf9367c89e8c69c3675710de8f51c2da98e18d3545c8c693a1b35dcbfa7a31a1725fd3d63d9901a6ceafe61d6b19e2e2c18674cf2e2c7b1607b95ec781665b58f5cc5f99e6cc61d6b16d60d1b2dc24c17e5499e1c224c2ce5499e6587485b9525d833a59d3d2a46e9867fac60ce8ce95e79ace2fe30a70ad64fc6756304f97a2d6c29d21830f9306c696e18f59cb581bc4fb1e7c98615e4fcbf9e633a27a0dec692a6785e98d17f0c503c98a4e9f21d23dc6797a1022ee5e9e6ce85ad3d16b6358518d33a19e9e84e96716b58c3e57730c1225e93d3cc956d4d50bf8888d565cc2b1a0b5b0ad998d4743062ce7997263c0b763db327433c954f43e47b8bb84e8913e4c30af21e31a5b8bf5ac2c663c9533c5ac599773cc274858d99732c6bb832c9d1c2b598eceb3218642c354634c513d274494bd7245dc2cccf1773cc7f0cc9894f4798dd13d634955bc3dc8f9632e660cb78d9b1e2c660cb79860c30b71eec7b3a5cc5fc5bb0ab5866d772e64f858cbd058c91674d510a27a614b992a30a2f4e933d1b189062b3a2ee5fcb993e1b46349e8b5b3a4eb322d61935acb9b3a11ab3b0a1aa6643159d19d2741e6b59732cec29022da634d13fd59))))
(br 210
(br 177
(k 9 17 0x1c214a2e26b45c56b13a294e131c748c786f15f31cac8594ceb0633abb859c8f63c950ceb326b4285712c218ebcad61372f42ee354bd31e5782bd614f41252bd590af5849d1a12b217ab5871d59274bf11b1aa2fd6d3e405cac2c797759c294b3ae212a509d26182947d16634411a2f56531a1ee1eec3ada046aca5b44eb0e5f8c696d5c44f45e98ec1899b66332ce8f75fc584cb274d30d33dc3dd616758f0fe31e36eb68c7ac26b4cc8b6a1ec382c27b87f5fccc97e332179725ad31e61d6f0bd1c731e8e8e68ce95e43cc39c75b5715ac0f71029eb322f2234f91a21a22758d18d5c46645bcc7ae22f268a3a0bf936172698bf98f28cf71795947497abb84f4f91a21d3594bc8b5ade2f2b89a618d5e4cb13d19d3d45e4c493d2e23e87093a2e2748bd31c2f4b887cb3a6856d57cb713d23a05091a7c8b514a2366882859931c4f48107bb1a2bebc9830d563c63d6b0ac9f2b28b5ac25eb3a18d5bcce9890c6b3aaf88e8bd0bd332d3af219d34446cf913d20459c1467b8e9564bd222332b5aee3f8528c78c78afa3634eb097a31d9d15f1fd6d1a31af32668d770bd60c474c89cd05e9aace9611611c2c6b1e18d3a460cc7b3a17ab094a1aa19d354b38b963cd88e4ac2b685c815e6a8fcac2c7adab5ae219119133a748e163463cb3828cf96753d18d27a1ee1eeb78f911a16b2358d0f71f25eb1eb08c496b07cac23858f5c46bcc894331618363cacb3a44565254cf189068a3a384b903a96e2143688e94a2d6708708fa2f4c713a3e431a33ab69f2b08295611611865e9d28589e84a89d31c3a4594b699e4085c48f1460b96b4cb8a531c5b8bc96d33c9304987d11abc84c98a27a5b567081274518a132c33a5b4d105c51d204369d2254bb09530cff)
(br 165
(k 8 13 0xcb6ccc19d61961a67084f8b904eb0e598bd1a67592608e9c213acc91b1a60fa2e4e924cc7050d8d30abb868488aee2f2ceaca5841ee3fada16d5dd711990bd2e231a6149534c44d1b0d318b6accc966af8675592f22b2b296d2e2c199e17233ac286ac57d9d6156709131abc98530e5c8e88684952e57f5845846347ab0a475710bd0f51b327a5c926b283f8698b915e31664d6124d6d18d0c75b42f44e98d2e42e5654442cac18ce8ce9a76157715f5b5593cc27c28c4f8408c50d132ca761c3cccf09e972cc865a3615932c9d0c99462ce564b68b09672d424c67aca7983cc5096720468996578c29592e258415e79ace5942956d31c1ab57cb6b461875b5332ecff)
(br 175
(k 8 14 0xb69711ad2e2bc8bb8ceaf260c1ad6cd796ac564ceb0a073356618bf1ab31c952743225fcc29aa30a30ace8bd31c10a638c89aab883559d3465fc3858525412abf8708bd5e412aac8b91c2b58bcb56b08c88e118525412a709f2c59a60d996e598bd08d30a0c76cc3693a7083ad9d60c274950c708d0da508bd0a1254e906993617a274c309d384529f28d81e6d589323ebc98b6b4b898d18b222c289eaca1653cd6d2e46749eb3217164431a79b0a6747256d3542747c870b0a0b39867ca7a1f22ce758f32f416e126c59c26acb58a567462cd1adab083164984faf2d98b58c5b665b8c68bb3566181867cb1a0b76346349338430d1d74c5b461b068d8758bb1860812dc539e67fb0e31234613ad59e62ca23a5b4f319968c1e6b6b06c38b583fd792d68e9a311d61438eb597ab88929cd0b2b161a6d1b1a1596359109d0e9635850cf0d5b5e618bb0b334d3d2556f)
(k 9 16 0x1aa60c63c5bade1a6b58c69fe06997217a2e4f71c90b8b927bada1ee528bc8f73845b430ca50cf3845b8ff46d6b0f313d3261e6d5861a865b5770688f963416ec697a31a70872cf30af2ca17edc9f2b6863cf70709a67c87c9cb30d3d5ad8701725d9ab4f4c30c33fc64d0b18f2f479ace0b89ee1222e4e8b5a6546b5652f43e4254b5b125e4122294cf18642c172b59e65e861ce116e1f2618b59e64eb1a0f717ae48d38d31cb61cf31873e56d07c8a1aee6186b4b75ac1fc1a63e42ccf763c9533c5acf30951027fa7ab7ac231a2da0d1b665e86a8e59b3346b09f21a2c78d9b0ac689b8ff18e0b711b344f7072d918041246abd2724f911b372c2b1ace8c2830a708f946c5843e51b2f43d23e4cf0f92f4d311b1a63cc7f93ac692a6656b0c48e94f43fc3fc798f912a1fe3e4274f31af3dd856659d0af5b43cc5acf7061a6e7c86d56b6dc4dc4dcf963c644a189bb3aea846cf734439ed9b0ac6aee32e1ee17a599a30f930c698f32556104e8d30cf46c956442f5796345e5bd0284c7b2224acbba634610ac8b822cad78e94f41fc3459119965d1d0e086a9f22f5c95b56f0f318e4f460d6f0d51af3cccc879ade3fd9359d59))))
(br 198
(br 176
(br 124
(k 8 13 0xc7ade24caf833d8f58cbc844826c8d1544e96e10b24d5f0aa1e48588d2dc2656b16b58c33a4c96623e33a11e4c88d8258f5b427a618ce91206129cbd08f8892746d0f219e2dc850618bd2cc60d9d06196b2751f2546742f4698bf16e4d8af2340c25e83493a234c5564254354b305799e46834cb318f18358caf859ad611f224a730c9d0cc96b2246a8b510a314b73841875acb318f15e43c8f8158e38e62d419c4f4731e45dabe12a5c41e5875bc275730c895eb18af8790c558c9730ca5)
(k 9 15 0x2c9852d64a89d32a06e99e30c9529427c5c8b52d616a30ca52f45ac2548d11f09527a599c212a58d9504e852b424a8528da14a6ebaa14a2edad5acc7b7e5c8a517f685d57947356d05996e6fc85b2a3ae7e4655b32dac997a3065ac798c78f35b46e9a206bcb92f48911a5b47085b8c9b1e4dcb18c98b717aea863a1e32a58c5acf7804a505285297a35e46b9a1a335ec7b8afcae2c481762e8d51864a8d116e0be3f25b87b8b25e85e96314e5e90b1a21d63dc630d13fc5506d17a5c4c50bb1433443dd710b19ee1eec997afc94a31e2d452830cb51aa37e68cd394ab885b8b89bf3dc6d5932f56d0618ff63c0b31b4254c5274c5b5a1663264a8b55c4e172419e858ff18618660cc49c22163fd7f1933cc42c73d5f31e68c6fce7b0621ea58a5b26346166322dfb66674878df92a64d6b61452cbf84e8d357c2dd6f0f364c60c61ac60f32dc29cf730ab597a0cf16e5e8dd0f727e799a2ac829ccf17e32c6186fcb932a7984f96e286758c585adb38348349f1862d62de60ceb0b73cd590eb1123dd950b318e62ca50b30b327c858c316e1962cd853849d04fabe16ec185985b93a7998f4f42ec50c3fc5b89f6fd5914329465427cb762c629bacc8cc83dc7594a5e8538384ac8cead6df98f3164e8c587b97a64ca56143ac33cf715f1c21862be7093e4e8da1712dc6d5bf0da1d63cd931c20c327ca5068c9f09f3a55f3263cc57ce12de5ad8523579))
(br 175
(k 9 17 0x166174c293a264528cc8cc93a4284748514ab885c9b10fe13a4988e89b91a2d452ae25496e0d5b665ccc19666185b85e4c30a510a2344e850b065ba363125c93e21e18a62cbc8499734dc1264e9665b862d113125c97a16b23c354b30b3172858cb0d321663885b1631c659521aa2e46392a24a124b30b318ebc9262b20796b4930934fc5293e0b92846151b18e12a2ccd524a6183158507918e9e86a93d2cc474a92dc2166385096634c27cc485ad8534c614c71852a4b709f0992dccb04a942142c28b730c9d3842dcdd0d118609d26e5e4c32843ac3ad370bb142c78ce93a142bcae6196375633fc27c6988d9130a934ccf1c10a51861866a85c96a235710a52544744e95914a1669f8498254a530d87614a10c71a618e4f85c99e87830d7113a2e22e2619631a68e84fd1d1a65e434c9d6142f218e0f261ae22e81865491a18e4eb225c8b88b8ac6ca84fcbd564b73a433c34cb911127c2e44e98e06a97a698a709d13e63831ce92f25c8be17216624d8711d1e433ac293a13a3326749556423e675995ac0d5674b30b96153f2844fc27eb6bd22742844ab0a624bca4a0eb0c761439b6666430acc9131fc316d588e89d09923a6288d664791850c2b7ee89952b25b53f0c733a2f2c59a62da3a471c9d3162846acc5af2c382d4614c511a3c8d5a7e27eca89fada0b95e4d35c4b73cc2dc7986c4b59321a6275255bc244708598c293a17eb197930c564b58b7159214cf46c2e21e59d0a15644c9b1050ab27984299e9b82ec5382f46f19d5649b09b2cccf029cd32443987096626cb716b122564f303149d12202e93a70963255590e15c463c225715b4c3354f9)
(br 165
(k 7 11 0x2846a8c38c70cb07c95e599aa316bcada5ccb88dd82e4bd2cd650d0859ab2bb87bada2eeb997108dab2bc8ef8889596bc6659734eb199e6ed7730e30aac97f2e65c42bc9f9875b45b57913a0e924c284bb17733c284cb58cff)
(k 9 17 0xdd96e3767f85e966166b5819e4a8d13fd8f044c758e99460f933d930b30f930db30c994e65c679e6bba6e2da33a23431d6d2dc614ceaeec1868cf31661e65e8799a21aa7c8d197f0275a7216d1b224a8798c8aee63c254749fe3225b50b18f5e5930d51913a443c6256d222e4b06b786883cc6199766c33c5b8bd34c2dc7f9a2bb8cdaf2a18cc97919d23e36647c32c664e167487b0a4e8da84eb3a13a675910e918a1964c83859d2843a49b94a1b327436899355852cc16608db3250986332698c7b0a70867857986748f4824c9d664c98d33cc950cf0d32dc64c6a9e643cbd02e4b73dc2dcf334416e30c678284c30c32cc5d85b9a611a67a36ce8284b323e36662847cc319e4a85d8274a72dc5f8a105393a6183084e8f2234c50790cf34c664892cd9d354f95ad590c796b0c717e5c82bd7117e63c549d2508548c743c6741bc46c314d55dcaf03556d2bc3549d63c34e674b6b065dcbf3e4494d0868ab20c35dcd3862d83186529d21713a42a4b794243d6b17307491e5ccb6ade0a13dcb904a9ee6ab1e33216623c2842bc953558f18b60c14246ad6294e11590efad611aac8b9b1e8d82f4b31222342342355912650859ada6a9f2678ce94308d286b986aafe5b41d2625710d53e55907c9aac78acb32191274e10e15c59d30e2e2b6b060d15fcb297905cb06b8b6623a1ee2e2528bb2f43a4c71372e2548598e12e2cc8ce9132e23545d9f20f95c4d15dc3465e4625715bc878d3a7e19d6657f1a305e9aace96d63c6e863d1b0c51362843145091a6a833adaab263c9d3e418631e8e8a55c4639ad17a74ad65b863ce912506791a74833ce9254b68bd2e45acc719d2750b062ae217614ab89522541462a4bf0a331c659c20952da6186389528cdd3fd63))))
(k 9 16 0xff61c2649d3060ff14ab3a9630eb98c18bb1862956f1b35ac316caac21616cc5cc8f93aac87a959195754654ac90a18a62dad15910ab0842b7ab29ba0c1ac6acb7a3fcbf90b30626ebb94b183099a6eb584dd595dcdd0ff046aeed995959c56470ac209f91ac197957c6cc42d730d560c9f95f07ace1b06306dfab2b38ac9831fe0e15e55f52c26632e7f87c8f3355591ea3856b0c1ab2b093ac284284fc7d09f9d60b73ac798cf17630c9f15433c618bb1e64a8ac90a3448d5959d031eda86d4c3274e6bf2674a50ff1b31125c8c194a63de51772de6cc71c4e874cc31fec7b0eca86758f177186172afb0e18358c2dcc78b0abec3b6633a5bcc584f8c30bf255873fd6502ecff2be1724e8598c99feb2a965bd850950bbb261e64a8508cbb5ee4831e678f364cb35bc392c7859895392bb98358c31e6257717758db318315f58cc297f03ac8d4dc638799aa58c31ca513731e3e45990a1e64a89b8ff2c616e7984a8f930c9d5dd9d56431e1125cac23661aae88d98ff3d54b1b507a9952258b35e6755f0d399d57c3e47b98f584a504282a4f71eabb9832dc5dc33a7ab061612e46c41bcd533a7ab1e1ee5299e0fa6182dca114a7fac6b8a7a0850d396b6b5251b107b96e3fc688c514ace8d55c42f25b8ff31eca85bb12b18166d98ff6745c42ee638b89feceac633609d31c2745d9fed98b36156708518b4f408d2a5d514a35442b3a1952157906cc4e9323f847dd561c60d9d6155f0d9859b3ab98c2aee0f3674c9ad61aa33a3cd8559c3dd632de1675bd3d5651d))))
(br 180
(br 78
(br 112
(k 8 14 0x70463d996945cc8f99958418a5b88798f087b1eb09862f26744a8f9152ce812adfb3ab0ad633a859a61993aeb598e26205b8f2ce9661b42bece952658c78c796e5ac4fcbf865b1e0c73165bb0618f5ad0b58431cff5cc2a427c24d5f16b2ac52c24d5f3fcc70498b331cb70b73dc2de8586b49357cd31610b52d68d8ce95916b584c730d1f63407cabe5b8ab0a915642caf19d24cd316b30c16e3fcb59ea2a4c705bd671d262c2cd9d1521aa5bcf534c7bb1e15f2ee639969e85ac6b5612ce69870c8d96134c584c72cece94b07911b24c1e5590b75847f88d8ff63c24c7f99752c68d6f06655f1fece8e3ac2b59962b2b982ad0f1831560d211e5490f16b29d9d31c7b88585b8c31a324d5f34d1f02e4d316e04931cb30c732d5f3d585)
(k 9 15 0x585595bcf321e0792dd5f06919d1e4ff186628a90592c4161634c52e42beb09730f35bc6185daee2bec797a07f8f227c5598e32e1e43156b1962e619626c224ab2f45cc2f4895841765e8cb58c15e4a8cb1e4b73dc1262e6559ee1ee2041565dcf72459d3e432c0b2de98e0f27a86584887931d9d3ccd50bb1731e644447c5a8f32c42e62bcf31ad0fe37ace9fe498579730b547cb71632be2d415e5a9e65e8888c699d3cc0af3cccbb665dd7330657c2967fa3e4f98e0af8ff31d9d2fce90c597a1d662cb788916a579d231e10a5d9773d4316b196142cb70d99ea584444b98f709f96e7aad616ecd8cc82d4f562c1d2b5ac2c7926126093354354f90891961bc5a97a7a88f9d2af8c313f1ea558658acae640aee564af19d67c5fcac9734fdb50af0a944424cf52e6cc85e93f1955ccbb9bf0b9a7e61cbb8cb2bcbfac20c70b7664664933d488abe222193584b72b28f852caf2fe09e99d74c448b557cf52225cc31a2dd5f47d8b1111ea5cd6f3ccd31ad236236548564ff1eae08ac8204ceab2e0b320cb1f247c67599564888639eada8cc9c118f6758b0f95845ac57d1f0f90c747d5906ab525858f1610bb96e3fd635cc584cca2232d8d058cf52dc5f8ac8f52ec618c71969e88f85588fb3aac8ac8ac9eeb9857b1e0590d247c810ff2a4cb069abe31cf5614dd))
(k 9 18 0x6a8b91d662c5dc37ec5ad62d6b79a63668d82e270a367f8748639d638468c3a49516f33e14e2f2b78f566cd998e1d25f874b162d663c618932e4d30791d234cd50569c20e16758d074986186c185b9a68f8cb0b71263a4bd46d5f0930b293d63ccf0b719e1653e470c5f97a33ab8ad660c1de6785b4f91ee18667b86c795f3542dc17ab595f16e7a8d50cf3bc5ace90b75dcc70bb1733a4658f51c27f835e6792650c2f4639d21b32d6ce86793d186c78d68b897215a7caca70a36b18c581d23d49331c658d3222af86a8b98c717270c18e578ef2bec5b6618e889e618e354236cd8498f32be5c58b2eee299e12633c46c31cab38431cd50ab16d3ccd10f332c162748cb19e3547a97618e32ceb3fd4b0bc80f21249301e4d133cff186708cb0c33a4ceb52da9c2b9911196b58708f957c2e4f334c254708d11f2ca8c29d6c691a07cb3a5bd8f23e23ec1ada0ce92a2d6d69a63ac18d6749517270a3a0e16b45dc3d270b1e3a465b3a9e848824ab592230cef06a9221a626d8f0915b43e9ee06a455ad63ccbb92231aca830d8f156b69a60d13cc674d53dc8906990231ceb07d3e47497ab08708b98619de38431a70b32638ba93d63c33cb98b6b1ec582dc684cf5dcb581967b9bac789e8cb3851b077ae6384659fe0619d2638dd0f334c2f44f411a59b1a7087f9e60ff63cb19ba6588e88d8c598ece96d0c717638662c63da334d8d47d5f07f9de3ac58ce944446c3ccab09f17a638674ef19627c3a42acdd33c6842f59d196799020d30b6b6a6398b3cc3a475abe384930ad2da15618e79b16665110ce8bc96331c629d21e6688689963ac31cdd18d384ff52ca9))
(k 9 16 0x19e31259c6b4b8ac657c2b5650c723e2ce58cc5185284cb3b46246296119e30c3d4ab34c62431ac4ae26a88e8b287f98f3128e98d2446256d344b91b126a2da1848111d34436a19e77ac619e5acf51350d158d6d0f32de355670f51e6af852c8b17a32ced624890cf0ab0c269834cb923a06399e2acd33d419eb19613bc790798b08274cb57cb298a3c9d615f2ca0c71567a8c314a2e5ad15f0b70c759dad32c15f32d6d4d4366afb0a3c9dabc85ac5e8499635b4799aa2c216330c56855ada6a8cf3bc13a2c631eb096b24c42ae65945bc2dc9d3d418f26c63cab1262dc988559ea4489d02be4dada6a88f2de46c5acab244bd34cf90af9712b4674bd02b531172af8ed1711f42842dcaf8fa16e57d311635acb397a0bd3cc2e55f52cc70ceac613a13a49abe05ba3eaf95a6985287d17ab09d2030cbd0bb1868f8c68ed5cc654bcb3a7498e33e17a474ce98e2da1265e4c73b4cf0c4865af233acc98e688678c7374624e48638e95e46759917a3741725e9f2698508dd12630c6287985d98e5e85bcb718624c5e9a612614a3c85b8932ec46d1332cc19d60ed16a2f4cf1962e61a27f8689860c524c5182d93610b2beb98b391130c429a276850a223b4b5856b22678769fe0ed4445785a97a5b85e8ed2e2619d232cc7063d6b2be42c2bcc33a433a7499e2e25e8b789d3e4d317317a18e10b31d7331e5d8639a60f67f8cb3741ba0935cd8f2d634ccf3dd6304f9b337a1dacc85fcf35dc3cccf31c33c79b160ef1833b4cf0d38cf2e42ccbc98e79ada1a2374758798eb19633c5dace7f86382ec4998e3446e8cb3fcc1ac606798e768284b398e748799a618e6e831cf332c18ece9833ad5f52ca9))))))))
(br 162
(br 181
(br 97
(br 108
(k 9 19 0x1a31c3674c11651a5254d30bc94ecb834cb761c1c26743e5650f95cca70b993a126608b39a663afe07caf233a0fa5e4f934c598cc94253b1e1a61062850b12a0ba53820c29d1b19cc3829d1b30e5cc7306b0b759cd311409561c2dc9d1cc1ac59c7309d5e4d324c7884a824c9546c132598a719c1264a9a6236236bc8992a4e10933a4bf1a70731a546dd71a91692ee5e4f92ce6987c89518e46d9b0dc87c895605a513a2cc90b0e3321a92d4cdace4a8274a707d13ad29f212ab485b9a26981f2539a60d33e43e50b2ceccb8616734c59d994cc5841f24d9a6c3874c931691d313a65c933e51b0699873e43e47712a5db1e13a090ab6594b0b0e30e5dd371cc5d84a8b70b2932254f934c16a7c87c92a23ab2982b7842cb79c207369c932fc8f04c9732dc528a90d146c1ba1f4173584d13345094e33829c54b3246c7711b0a123c538bf0a75cc950a92ec12a6089d106639fe0b92540f24a94e14e28431e295c32cc698488d35cc6704d9a65486998e0b53e414e4a89b34c284c73041d23e48326e34cbb18f0672fc3a45e48f34c5a4b303792623d3746ccf1432f231c4a81bdc32e659899ace23c2860e6594a106f59c6383594308359cd13741acbf3fc4f4688b393d2a459c8d089334f10acb3a1825dcb5063cbb912e9ac213a13a09d1aa53967182e18de2f209eb1e6e4b316f675614dc2746a9420a75858704e8de5dcbf5ec55cce98d0d360434d6f1615a459cb7b0e30e68d3717e5cc7309e88f5846684a96a2844749e8dd264608564b0a7a334d5594f90668a73e40712746753d3e4b89421323546683ca378b9b1a2e6b093a4745a53d3e42d5711810bf17f70c6fd87674b9aba5982495213a57423c599f22c2b38c09424a9c21ba0731f452ae2159159664dd2541f41bc2de509bf2ce3992a2655d0a506f254a90a51672548905c495574b53a4af)
(br 101
(k 8 12 0x3445644c9aa5784ccaf0b522cef07795e4e8b787095e2f62bcef0ef4cc4198765cba9873bd5b2de1872f2ad9fe2b2224af22ccd02bccd19e708335793bca90ce5cc55883041a66439de1da53819c832e62accf0ab2bc3fcdd3042bc2bc669a219e598730af19e15e33d672a45cc67c874ccad96730e5f89988763c3bd6f0ad97e7f85656f2bc2842b2509060a167c5d58f5cccf22cf10af0af4cc2bc5e4d10732a413a548bc95a459c20ef2bc3848b35424cb793314e0a12b2458a933cf11673750f)
(br 87
(br 178
(k 8 14 0x695672259958433ab08991427c84a8ad14226465c358a73045dab209550c7cad26e85386999b56434c599f20d292a359991e41ac9114e14e608bb564dd0ad1433746897f1f21e6b9ad26a85697b17b50cbc8e08c697b092ac8509f26a8569760715a4ac8565e131a61c61d691a47c99a16919a348124cd15a448478d53e43345aaf2699de0795e42b466581264334f91b906e8cd6647cb4a5cc19a448f961d610d511a132122ce943374584cd0cd2b4b9ab233a0f9674bf859ae66a8b7859b2ea184497316656856af2b48b48388d5334569794c4e1)
(br 171
(k 7 12 0xb6b1e37ebc8bcace59cce869af20e95e5996fc59d8f75c1acb797e16d70ccb8708cb9a6bcafa0f94f46656d2ce795592e21f2b68b8afa60465cb396d5edbf070942604988ce9f208b574be9812e274adecd868d6f022d5965c74b1e1a15bc70ccf066ab23e58f67433c668d10e13e478834466b1e77af29b8b69670989c2cb824cbb9c21c27caf23c43e4b68cbace6ea1e21e0bb3bd790cf65d73)
(k 9 16 0x61c998b0b1a2eebc85d93359c3bc43ce11fecb8cb9692c232eac9315fc0ef5ed7911b2f22f2cc9c23a6264bca8606a9c28e93d0d31766e97b17b3044f4b53a40d36e4635b534d990e15e48d8634e11b93750f1b936a2f255ae6f385c46656179c74b4a2da0e15c5990c69c2bc8f2ac2e18789331d20f94cce113324c3a4bb61d67055bae2f2e186e8f11d2cd8568cd1e606b3bcd513d15a156bd9e228659cdd17b1aa34c6f4dd3a4470d31de167584749ba099374c11613448918d0d56f48a879d3322acc8254d51323a4569a6332668584cf46ce15658f0c106a9f21bad48678d30ad384484f10b995a68af21d23e465cdd1733859959c988598225ad3bc5fc4cc47866966bb9c2374ca8bb98768422c5b9d2b48c7885ae630ec68dfade0b49ba3a4bcb7e5bc730f90f9224224f30d13c42e661c8b1f274ba61f21de698ae9d233cb51770df89d61c892e611abc868587332c68df89d19a85874d87386b79c20d9aee9b88986e8e974c70b1e2cee18dc8db9c3685871e5346b7af6b08274a115a2946b1763c8c10c13cc3e412495116182799120f24cc68847912304664cd3bc234569e21121121166e982748c697f1e61ba748f11cc0793322f2e1a1e13a1221324e9ba234274ad34c5fc67a36f28cc99a70ab2ce84c81acb39ba6084181ac41982cd8bf0c12ba9b91b3a4304304ef3443042b4d13c426e12a2b4d33a43042ed670fa284584b39f22b212a5895d1323e4e937430e2a4e93c41ac2b4f11f2688e615d3a4254ae8749f26996a1d2332b0856ace46c2740b35657f0dd13a63d672f24c86fc6ea7a1422546eafe748c799930eb085490f2b5e538581)))
(br 80
(k 9 18 0x678679da3a46e85a8cd38433a33a1672b4d56f48b39acb9673524f43e59d1aa608332459fe6e86e93a1f222c26e778459da59c4dce933cbb19923633aba99a11646ce156422c77822c549e219b22cb39da6785d9d233270af20bb266635712b62b6ba856859c8b0609da2ce748f92eccf1991993b4cd10f18e70af20ef6645c5a95740cb98257478b3ade81e22ed9718edeb4a13a3c5950de8ceb3e608e15e42b44ccd505dab6668ed1d218243c5d9ba3841d25fcc131d990789aa21e6e8cb8bcb3e638cb8cbb3266aeaacae60a93b43c4b51f22ba2f2bd8b53bc2e631cc123661c2e65d8b988b3045e4bf97331da70e615d2ce67af62ea5a9d208b3fc15b664ff2e6638cf1372e65d839a1e6e82d50f18e19e8d9c2c08ce9732f21162a45cd591995e4cd1753c41165c867ab2182665791810cf5e4a93b466433a778c75647c9aa1bd1125ecc116a2ec6ecd28bc8b130233cdf96f4dc5ec47b366386785e59f31d7317e7485ccbb18219e6390f37422c3325e53716f66cb998e26215a46d792d4116ac9310cf332bc99a70aae30e16a8d99904a9160950d66097631c5a8e133c332574c13b415d304ef1312d4d515915d3b4cc8694bdab25d4c39993bccd006b3fcc119e45ab22ec2ea66460ab2638f937565)
(k 9 14 0xb983e8cd15ae08568c6b6ab396d0f90e0ab63e4e910f59c67d730c11d23445497b1c2ceb021a659ccea421d218131e9b9c316f31ecdb3a0bb674304e919d43c69b2e31e43c5f831cad33d67067b2eb9ab233631a65cd32e6988458cd1da0cd182768deae66882ca669de5f4d30f91160ad5c4c73a43342b4d3385790458d629c63822cdd334374539aa0de1fead8dd3046ecd31f2334a7176bf826e3348b3fc538bb63c3b42d4e123c2c25a4e11aa3e43fcdd5bc33430ead96f22c6fcc39a70ceb765fd6f16130ec79a619a2c434cad2ea2de11a5598f3049b869b0e5ccbb3bc34c1d269b1e0639d260874aea11e11e749a6b78cf8bc9765bc2ec5ccd35dc0bb70ccd1a6c79deab8ee0d3584ba834c5d8a934456b4e2a4e99a734c608569a21a2c39e210f33c5f9873b466c698bf05d9822ba69b4e33634cc717f17e3989b88595b23c77b4a5e44f58f2ba6996a7485742cc9e9724a854869a1e5681f25f83a53d2e4bc8ad34cb50254b934c9d3842ec2ecc10c122c6983a4d30f10d33a4732fc34c748608d331c5fafe1160b96641165c9a62ce549873847c8548d53c50f13318763422c1aace95b34c5d86898e3e869b3e65cc7b7a69c34cb51993857908b18e18eba98717931e2b4d33a4ef5cc336b382d59b176c785a9f21d21d25a8f12fc4dc16a9b91620c5f9730639d222c549a63e4cf0f9063916b982ed735f416a7c97d1b30e967d7334cef05a9de116768549793322f24e9c231e65c23ce134d0f55c16a2e4c70790d35fc22ccf1672fc8785a4b92c25e4b538423a5a9f21720ae23c568488b52e42445a4b51432e4d534c2d46998e0b134c2b4d12ecef59493)))))
(br 121
(br 178
(br 105
(k 8 15 0x3e661c0ad16ae98cd9d32f2c991e5ccc3862c8f5a58f0638255bf3e4930f963c6fc63c9518f3e47cd7f29caf0b39a7326c69810df95e0d91ac8596ec3824d4363cb482acb39eebf87b88715e1ee59cab18eb9a7e32637ece9a536ab486fd697043e5a11696e463da962c5a57f1a50af62d610bb98d31ed297d50d6f18f30e2ee69c5cd8f18b61dd3161262262b494316962cbcb7e33a5fc5a58b2c25656f3bc1f41f21bcb92bc4d86a89e8913e46e8d903e9b231c9516d0951f29e86d2866094e2d208929d992f212a59d592b43e4b48b72f25880fa5c88f16d29cf90f925429cb12d4122584b90c10872e4ab94e2f21267c9692d412a4298f2c431650d692b25856f22ccf)
(k 9 14 0xaf35422c57ad224c3f9a21a2658dd3041fcbe8af0d15a4cd0254bd95e22cd50af116669ee16f354264bc856ad26898e19e15e6649f9aa27e5fc3fc9fb26638458458cb1ba08b76ccf63c33c2ccff27ec99821663bc5790b27e15e5d4cf33463c4fc8b3dd730c599e3fcbf824d934fcd90334cf0f719a688d95e41aa6085b99a182264c707c96e31cd96742dc778c08d90df916bc99ec5824c574f707d3642b26095a6887b99e0ff22cd516f2fe638345592f23326c99a59a6e0ad19626c0fe9f956042b324599e66833cd11960dd2dc5cc9b99e19633cff18b5bc8b30424c65824ccf2d4538ab0264488b6122499a25b9ee050c99344bd868b26cea7e11e26cf72dc60805b2dc8f3e44a96a326539b212a33cc78ff22c59c55af61f2c99aa09b3542e4ab08b33cc108b32c11e4c42b47cad20fa2b559354cd0255591f45ed43374af0ac9162b2344ab0ab26456467ace1674fcbf9262dec587f97f09333d7916f23c29c674b3849af2678af1bf4fcb790663b362d216e3042dc598931eecc812655982b49a21821fe599aa0b3664b48f732c0932cc18259ad20ad484ae972172304f9354664cb2bc2345c9311313e415e7c8b95841a259877b16b499a0931f44c8cb0cb26c12a5796a1f253847815c5b24c2c23e9aa64c669662da59c5fcb69674841a2ccac22da316c096705791223d613e45ec604b08b6598bf9735a4b736587))
(br 171
(k 8 13 0xb997d34cc78354931963165e4b99a6e99de2b25e437a675bf1a6346cd98e2f265ade31617d21cd317b32617d2f237b862da1f224d792ce69b7e1d21315b5bf2cecd9731773bc5b4b38c098b33a5b4b3b36c795e15e16d4c4b3b365797516718ecc97916c2face81d2dfaf6bc87c8b159c2ba748748f967463c5c5bf18eb3b360f959c6fce197d5e4b520c31c0ed1ad933045e5750538893048b1751825aa6e31a31aba99919f33216a7caf2b984d8b987d26262ca707d053b36989120c1112538a90c12c48b0d91f25a85f4a70c70f92bc5496a26d7934ccf)
(br 185
(k 8 12 0x2ccc78af42cbb8579f21776643659d16621674ac21c32cc7498b30eb88e98f760442d691c32c25c49f870ccf67c7face0de8a734c668cb1eec7870d0b1da21634c4587b91acf869b3633e334f933c29c67829ccb19eed9c33fc24c538cf3bd7918116635a67d711d21a60c774cdba7e3dc67867b8608b33c33dc367c64cff59c3543dccf0d12fe3bc679a631c0d32d4930d329c8587c99e19e354f72bc3e42ccb508d16ad690b0af1aa7b9b21672cc2659d10b5e4cb5858d)
(br 192
(k 8 15 0x5fc2c59b07c95e15e5759b33c2bc15e588b3ade5e4b395e7c96a2ba2ce5795213633c539820b5336c69264e8175675b42bd7d02d50b5c421649b5a9e857aba5c89e979047a16b395a2ee17219e23c5c9f25dd673d4d30b38c12dc2ce6095e33cdd07c9a62f23dc7c8b10991a63051d24cd11872b21a2b08578cf59c61cb31690d11a6cdaf26582ccc70ff32c0f923cb510b2e46086994e19b4fcc7196498cd8b0b0e59c304f92bc30e5986094e0de5784fd371826383e4b51523042bcc734c990bb8fe2ce7c97b09d0b51968e9261a62f6df94e1795dc61d674cc34c2cc6e9f261d6f06e9a21a666cc39f27b8698d38b54fc5856f06fd5d1f4af42cb70cca1626ebb85a8a934c374f933cd9)
(br 122
(k 6 9 0x6a987684316d097f1e961d6933210b0d3216cdaf25f433c7c9793865f5a11993ceb8a162bc5e4cf34d9b0d315ec3b1e34219edf98f33e69af26642f2668c14c4354224cd0ad34c2e4b510b19a32ca90c1365716e567)
(br 108
(k 9 15 0x23acc8c9b36b8850da30d359c694b38345676d42f6a1b525fd9b5642bccc8c69a6bc86b49d10b3346856d1a71a35bce99db2f6f083e4d33dd6108f0f733c538b74dc35a3e5615a41772dc578cd1714f5590f90858cd665dd39a0af6953d063d3d2bccc98b6b5611cd5e462cbc88d1bac68b89990dab3262d61336b6b7207fb1eb88c796d2bcae9690749436a4684688f910b5c5b510b59c3742bcb31cd3e4b6b72b0b0e3361713a450d8d68cbf82dcd35bc34d3d3e43e58d37e31e8587b8d31d2d685998d4dc684374f90f9634334d50af42d87584634c783e5a562c16c378832cd6d0cd98750c474b35a5c70858dcb7e37e42d99046b5a1025a8d09a2b482bc2dc5a8d326c53b0e02db7ec39667c85bde11ee3043e469b726641fedf96f61da502dd8f19e7c9ad3329bac216f684635372c2352d28bd97f07bafecd82bd8b34d6918d1615bc242468599aa42da105bade6856961c2fe5ddbf31accaba18f4dc1ee9b9b96fc67cdf867a6eeb8469a60f970c59cd31994dda505489332c68b36bc8cf96f1bd3322ee69b1e0f963c59869afeb482de3e49d27e5b8cd0f91666087b99e3324fc3557f31d3709919631c5dc26cf9099484ae8d12dc34c419821ee2de2debb97916f5fcd329d9b5659d)
(k 8 16 0x2c2b3866cc1564b49ba1d232670d670b09d2565a51795a4cf14314361c1eee19591bc584ab07bb0e3362ad9338630e99ace6a8b386a9871f218d3e5670e95a4bc96a0bba86b087c9615c4ba8b09d25a42c2bbab2449a60b766c49820cc116a2b4cf0438ab167234c11f26e8224ef09d1526e8ab3345f42cd690aeac21a1575690df932cc85a9d2c38ab0f718259cf907317f3dd59023d691d2ae8f92620c11ee2389356455b366a8748ad16a63474ac25a9330fa6a8dd19a2b4791612442b43989d19a348a903e9aa2b46e8b52645fc11a5a8cd5848913308933c5aace69b3a0ab16161cb301aae195e2b299b1e15e3045488b054b36305b933d6707f8d315e1da67b363361772bc779a62de3bccd19b2ea76b72bc8b0861cccac24c4990688d52ac35422c9d16f31c5fccd1a2cd84c9e21666085fcb395e3bcd3564574a915d177345690d31a247434d0b0d15dd79674cb)))))))
(br 127
(k 9 18 0x17e2b60b3ab6ba8b3b321b267b362de31eccb8665822c788e533c21cb395e2fc5d4344af32c17ebc93114259cc72ac041942cf98e18ee98594c729c2842855b2fc5dcbc96715b0508af18ec9af2418c79f30636dcc9967594cf07a9670a7284c71ba34460842839483284cf08d90657b2e35a5945dcbc829c832dd77364588365672625e56502b5b95dc675591322c4a13942b45c4f50d90993d4acb3a4c4d51692f219e594a13bc2ca1ca334688c15dd790a1564ed00831f4cf2857715d3642944ca3a17931cb10c68e66a9d25d8ad8bb32e102484b88a91592ca39942156cb99a305931523266c8fe1e2364cf0cf70c39876976b39310ccaee37a2ec608e65d5790cb95e2ec3b4b285e59f1c369d5b0a133c132274c70cd1a23b4bb1b232657b2ecc85097919d2ce326bcb2e33c5daea41996b98668af11e4c41ba4e8359ea4c4c70e5072869564c72842843365797ebc8d68578ed1ea3a5770bbab25e42a4564e52dc5e4a53642fc34ebbae66382bce90579d26c8b49ea6a87a9625d81794dcc39b25d85786a9b25f85f98e4da6618215e31e0e2136bc95e1692bcf55ec1eacf91667a861322e6304c3ad21731426786645dd690bf564b095e177564a10a71991fc5788b32ccd0710ba264284bf1792ca4cc2742e8d5199265975ccc73845dc5a42fd593545dc61cd532c0d1564b4b7a5d4cf3c40dcac24486a865cd55cd591772a42ce6398726419e4486dd733266e559594af01a57d0dcaca2c5735e45dca91320674ad5cd77132137674c79aa0ad5cd65564a13940a13844cc5f9322c4c70992ec6084e98d32e0ceab24e83c9765784cd73284c79aa13722ccf3a4b3)
(br 133
(br 103
(k 9 14 0x2e48b0a114e70cc10ac9427283848b2bc5d8458e50bb5d42ed9936e332e1815a284e516a5d8284f10a116a728749824583c4728c122ca767c835cc2c2c78c794e074c1f79c8b32670c64c18e729766f4c69792847a9161c2214334f514eccb3eb9863dc31bc5742ba6cac215d36464c2dec9ac257b3a14e22c5d8c9ac23658f0c9916b985cce51b2b2a6e0f122cbf2cc16d2ba579b231c1421931f4b307d19363caf04495e53a6e2b215e13656b0219653814ebd95e41b365cce508330430415e285793947a96a8981ca5792a15e548c584ab7e5981c2b990a3025a4bc9ea0911522b46b0669aa598892bc336bb98d18d63c2e6c79c237472aca538b497914e1663a42ccf51c2b9854b0203594e3d5730852558f0608b92543d4a75941c2548a755c8b0f51520951526c96610a364b90852c43d4ab94e06b1664495e1661661666c8b72541aac794e2e5650479ca112594af1ea568fa0951020f2bc9713d423ca905f4951812ca539ea7c8bc8409ea2e4234f92bc3e4e50675692545485a49523cd92d4d3)
(k 9 17 0xc3a260508c6e1ae62e65995e10e2dc61cb35bc44c3aec998b05086cb3ac998b0b759d9b1669f808e49b7e57808b6fd3744c0b3565374cd6f2e66382de9b98e041ae67295e5d82bcd51da19a2bce10cb1b25cc37e4982a5bd332598c9a7e708dd09919332c999da6397e0d516a1d23e49355c17d4c4b49aa7a84984996a10e2f2bbaae70824c599aa384d916509d176498c103e9265a859d71165564b4961354b39812f25a4b509d2642d4ad05aace5485c8ad29c64cb33858f03e9b25945e4b49ea5b83858119d64c5741aaae82cd61384b4b3ac387095965c3325f593336326b699755c1f4ab86b0b4af2ef85a5df2cc5e4166708bc9f2378b770c2dc5945aada2d2ce97923c132225593a41f2abb160b30cd1ace10cb1f458864ca724c32cb706a8b770c6f18d34a64c70c70ce961c995858f2bc2d4708708de2ce1c2c58c3b02132605a724c7ccc99b90c58aeb3a70b0e578d385a9b210606d2d46c92670821ce91a70b53a49308705a90e2f2d3926708499b2b983845490629c43996cf9652fc5a42cd870b48f92c417229d6109359ce10d39b25bb0206f0fa1a71f4448b52dcd967462c57470b023026e4ccace2ce19b59d3d05aace2dd8d2dab89ea04c9b2b0b1e0cdb1664dbf044ac2c3858453912c78378990c3ac2c0829d6163ce118d2d4af02645a85b95ab398166c585a71d734e2dc6cd6761c5b42cd6163d654fc35432cb482d4b76055b1710df95e15e6a8b7070b427aad26040b5385693023025a4b75958b07095216e57af22ae5e4b102dd8b6047346348e95ebc9312640fad384c9c2112187264e12bc33a34ac5b8eb2821cb332d615bcd3))
(br 103
(br 105
(br 90
(k 8 12 0xb68d2ab665cd52ce2c25a58f05c9c23e450cef2141f24682b4e119a42af2b983845a4851de5c870af20da2142147d3e5650499722e22ee595793842626a87d1821c24786690a7caae0811667c83e41bc8d2f2598ad0b327a574569727095e07d20457425459d612f2469c205791a538953e45e463d613943847c95212a214479666c8bb840823d215dd791713642ac5e4810478ba20444ada2e26046d0851f4be9f206f31a3e57105cae210a6c4f91212b5792340ad385652e219a7c88d5a4f5)
(k 9 15 0x34e0749aa5785c956234234a90a92cc630acae6729673021ca1775745c423d5d66cf515710a1226c85c9ea7c8c7957159674b98abb1615e1f26cac21f232eb987895ea18df90f19a9891219d19d3d5690ce943364674b356465caeae62b231a98aae33a5ccc5b0233a3345885dca92b5790ce86ab1e578bc99f5cc4f4ae9b2b09c218f1eaaeb16b486098b1e43bc708cd1cabc87118c4088506d1824a8b13e41f2488b087cb165cc953643a65e59b3a663cc5b26bb8e9aae3366d4dcad23a6d2b16b79aa3046c8569c2394668f965c8f0e10cd3d4174b91930ba214d92cc17d2e64aad26043e58d19b55c2facb99b5bd310d919762c65d9b1695bc634b097963d43594a70872d22ce2d2c5b4a2cc385790b92da1822a45caba1526e82cd9f335730c119a3846e8548b90a7334b28dd12ab9b1e1bac081aa5c956172538c108d1f2549261732625e4478b929c2e47493611a3e4448b108f384a955c2da4c4d513d18d2e2668b891a604b909e9aa374668c0847b36aead21820d2254bb08f2ac23cb90d52ccf903c87b972468e1165305793d48b0b4b1e5cc548214932b4254f51732c42b41ba428ad2c22e2ae82b45c926adae61666c8f569c1ba335770ad6e4349792a43c4b955c5cc8d0cd3d425423c599526c8cb8b30ad55c2e2abb1e14e6c8575693d4d50cd0d92a455cb93e45d1712622d23946e863ca93a43a4ad2bc6945c42e4931664c457b2eb985f4b4b321aab89ea1526c8588d29b25cd61224173254f51f20893d426cf92445e42b4bc9261f22b2568892bce50488b73e4dd1612f210a2bd5903e5c111a2b4449ea3bd693341a47c9620f9214b91a51ea19d2c2578b09692cc584bb2545c9b2b2823c5748519a3d4ab0669ea24c4a9760852e4b70f52b46c8334f51b2598b13dc7d))
(br 137
(k 8 13 0xcd05999a1262ccc75a426cc10d515e30426c5a8469791f4509365784d9827c84099609e8cd4dcb49f2599b20d93e43e4cd09b31c549ba12631c2f6578b9166ae8ae952304e905b0a10a126c594cb64c594ac8c6975159594ccb1e31ec0826cd904db3a659810c69965658f0cd162235655e59b0b099d2f257850b020e0ab2332ce94211abcaca1666342cd593025e4d94dc5957d19f0cf91a335790a11612b25e493049bb6b2b1e0b66585e45e4a12ad935cce50498d22f211a608382b295a33660ab2728558b91ca6688d8e52d46045c5732a4ed)
(br 161
(k 8 13 0x3160cf956b985595e26c2b2508558ce2bc4db1ee18ce98f0cc8e51822bd650acb3619d8f0c13d4ab5ec1ca0a1664cd1825bc6346e967072979332cdacac785d4b92f25a4788cd0cd664f50cb97b59cb798f2bcab0332b2b1e65cab34e3722c41eeb0b1a162bcb3eb99161f22bc2fa5d5670b1304f518d2ce5dc1616658d2d25659f07bb3e0f767cd396219a7caf20deaf263d6706e9aaacb2eb985858f1ea34abc8564b097963d7307a9565bd695943d4778f566432eb4aea3b43b4c10a1395650e52bc3e45dc578c15a4d918f0811f26b458b3e1a24487296a0f95e5a71975957320c1ba12a3e8b51a27a822d7315e748d6834559594ed43cbb)
(br 89
(k 8 14 0x72aca3d45dcbf1610bbaf66c82bc639c23dc22c578d9395654dc32c7a8bf67c63ccb8364f907d5dd9d09e91b3326c872b1e16f3e410eefaee10e234d52bd610cf9961cac79651ea558668d90e51b2234b52fd931791c96341aa3e4bb1991995e5db17964d671790e15a46c864dad585651b7070b32538ad0cd1ee3c42c26d5993948d5644d458453b1a31a2345c4b4b2e585ad07890a32c3c4f52c42625759715d5646656135432ecc8e51eebb8e68708cd0fa7c81f23e9ca2141f4d95dc774f55e59f5cc1f41f5371730564e51f45a9aa15221450962302142254d910a2a4578f71f58f0a12d4b99f2e28334f911b0384d93359909e9b272ac2538bc8ce8708ce9cab09672bc2bc729960cfac2c687caf2b991a31e2ac379ea2e60ceb32cfb5a1cab78579810d53d5bf575c3)
(br 73
(k 8 13 0x3361426a80d93e48d08d6fd370ce91acd81827a8d38e16046907282bd9b59c8d63c3845781f581394f92ac26e6959d635592e2156b48ceac26a85e59b18b0c716a30475d975e45b4b08cdaf2c785a8c71b9395672ad650e50e51a446846867182558d50e50b51f50f32d930f51aa1aa1aadfa6e1573a50f022cd51429b86aafa0fa878d20f51ee9b86c97e5a43b50f234694be90f3e4bb0a911a262458cb9aa2b25945e593262d3831cd518d159695a518231cd50c12d27a83048d5e59f0c75942d4729f233a6343c4729ee6647291a3e59b35a167584d50f90af1eeb08c15958f2ac2b46885e4d11ac1cab08c71f463c634f92843e4e946c59c988cb8c6ace12a2b4e92626a8b386b4f567c7b167131634dc8c75946942e58f1ea5b4f92ed73)
(k 9 14 0x116608bb9653947b8332509795641424583595eb28789751753040b922ccd0e12a43b4c1664e1ace12a0b15e4ac9427282545c8fa1ca5e4459427bb1e11a5dc2c43b45a4f543c1dab385d63c7cb7a08b1ea65d0f058916c79121ea1ca22d8f07d3bc5e4285593b56508515e21c59c8b1771f2509ee5d8508878fa4c4b3859c5722c2bc528a10cd9422c428457152458578c1116538578a92ce55b1e658595750f92ca728cb9653043d49883b4855e4385670891c22c47c8bcaca5091616522caf0d13bc768c11a218f2846c9cabb88906caee5a83a44488e2b6d387a96ad685a87491616a509f20f90ac94272b1e0a1564ed03eb3a5e4ef594bb15917318ecc9750ed30463c3886eb3a5783c4af0ed6041e257b1e0ed2143bc788e563d735e431c31d992ea11e608af3d41da384cd1753c43c47095931c3bcc108d0490792b57917911634889394304f92859318f0d1664ba8c10af19b2ca508a51567285a85a94218f3945a8b90af1ca6c8fa0d12bc26c4684695e294e518214a2c43948d2d4332bb860aca76af2c98508508e52bc5a8234a13042942e4a15cc2d4788c12c48b32c83))))))
(br 91
(br 123
(k 8 14 0xa1933069af24cc0d659cd3364364384992cc31678cd3594bf0b3173364364930ab0729422cd730e54cccb0b285a565675731871812e655a66578d31330bc8399a29997332c36410a6c9320e6689660851ac5c89113ac59670e15e4931661a25e4598e66997ebf87a80fab094e34438653afe3d45c49518b286b29a60812f2ce9961bb34e698bf30e2c2e1966b785983446a9656dcb386c966b983e4dd1aa1c2374a1126558b484986c9f2c08c096f34e166bf9695942d26a847b36167604bfaca7a872d8d2feb99a69f82ec4582c2634d51a2578d924c65ae670c2c22b2d18b091ece8b08f3ad2c582b4e6bc6bc9670b09b203e9f2b08c6ace4786caf232dc30b2a7eb99a602c27c91e6cb865981b247ace0478c65588b12626caf4cd8f)
(br 99
(k 8 13 0x4e9c21fc358933265589986a95e44c44d9b0931814cc7a9654dd7f1771331332bd7f11e698658b319b5a4c58bfab25e5bb0d92ca3d59334c3646982ad592bc65a6606c91e23a2c4af34c65b46b782ce558df9062ccb7b26126d18358708d5364498b49ea1676ccc98b7afeb29a69f8db8b0b1a594ad866c5dace9fae6070afe69c931332bc176b99422ee2845e4509c23541a6bbb722622845dd795cc6e9963163745bce50bb3a4588ed6042e66755b0bfab6b49ea3323b4384c98ed5e40d33959d1ba5e476ab21c2375695950f)
(br 105
(br 122
(k 7 12 0xc685c58b4fcbb8634d55fc31a2ede7049ae26042ec24cf9089374f91adbf2bc336f38b8981336dfa7e1f26a4635995fc2bc5cd8f5e5671810f937e5dc1c36657d5fc0b51f42d53f3e58104ab0e1f2bf8bfa1eb4b3a19d5fd7956c6b40955a4d5574989812f2b78ad8d914e06c95edf84a8489a211e7c97621eadaee0adaee61d0f0adb0e9fb721221b32e6cc8ad4842b5816345fc63cc9ad2372c583e5316a4c0ade0ad5a422cc137565)
(k 9 16 0x15b1595fc1ac1b91ad6102ac46b3a3eab24495e15ec080e21aa3c8fa4a8c08d28af3023c9323356504fc5857f17f5bcb69711f4891a52745496f2744c9663e88309d1224789369c29cb50850b088f1e4354910a72d47d5942a44e9652f216a29cbf1872ca478e61772c23e84e9ba1612b2ce912579b213a4744757911d3e443cad8d38c6a7e498bc89363c674ad8b35fd7305a83e4f9112b09791acd16fc316c086eac2df8d65644757926410a5c87c94317759c589ba2b45645c9aa99833a7cac20d51f2ceab21a2bcade578988354bba6656d671666582453d10a2d44c87c94311e4e88e89d2a45843559d5740495fc9f88f274b3364674a19673022cd613e459c31624dbf0dd19a53ac256d991b22b637eb38ce9a563cbf8ce97f5bcb9ab215a988e084d1774f429c4499a27a58814e4292a6e8ad96f122143214a71a23345a95ab486686896a13256af2b29c201cc99374478950992b46b1cb38e5e443db318f50ca71432c2b78bb03e9f243c5e46353f1315fd7318163c584634d4829d312865c9594fc2c45b56131a8785c97eb29262f2126b98730ad0e6dc8568548ad1cd9d0b10993e58116a0dd2647c8b9594af0bb8b29771775e46a8fa4c50f0bca1ec78ac8b32625e56f0b91525f99631a33a264375656040af0e66e932ac8ae98d3326a8b295b0d4b1ec38539662e64eac21a958409d6755966d6f0cd93a5b579364e504e96a0deafe1ccd3ae6878568d393a3023e4b52fc5fc0891f46749904e9c2c08d6df8df8f92d41aa474588fa5d85a84e9f237e63d771629984c9810991622a44884c93a7087c96a0e62c2bb8b12256f2bc24c3941cc578b49791f4812745c4a90bbb264c8b5364e9))
(k 7 11 0x30e09d334768fe0549427095e19320cc38c39662665959d262565733362e6595875fce509d1b21315cc999ca5f8594e50ab1622b25dce54cc0e12bc729062cd6f63c4c4142579c22ee548d10a137448424c5cc99aee2ee64d655e46a9310b79335dc564d5173594a13950f))))
(br 101
(k 9 16 0xbe9ca38418c594730871ee59ae60e62cdc3072b2e8982c5812d21c2395ad4cc34c64c8319b056d9b64da72ca3f86382cd612f23f8989a6bb8599310608feac8688b35a466c699715e4875bc64c998ce9a6c7831e6999365c7b83746a9ad63c1a2394664bc9a559d8f5dd3317f1591592c2c78204a12d243b3a4c4226cd9c35e56f2bc043b36bc97764c9985e4732b616724c1fc39ab6c98ad859d5b64c832261821735e4ac9ca2ee54a66cf8605771c11311cc4c59d0a14cd7313344d7f2fc61c1795dc50a66578448c714e698bc952152c7829ca127434eb293119d31aac8b2ac20b2b2634d9b5e433abc9335dc1a6ac860a66284132b3b26bb8dbacabc8bc9d70a734cd3a422eeb0b7234e5dcbcb0202da265385397934c0ce20d674cd8f39459c98872b020ac9ca61d216740cea66bb9ca6057931e2bcf10af09995eb3834cc9aee595790c74c4262b294e7aa1e0ad1a62944eab216a3456911d2a413632ec997d5dc5dd730d347433269824dd31a633239597182c9acabc8bc85cade988418b9aca3545cced284ef)
(br 119
(k 8 13 0x664728c117908e9c2594c718f1e22bc22c5796a31cd524c3025e4ce98f24c474af17930e5a56534459458463d650f92e22baac9421b95a4b08609f21931f559674d51775e42d42f2728af2fc2844197931ce105e4b51522f22d26a98e3945d92619d2f23e95e68ae60b10af1825a565165176b98594bb3d4d10509732e42ca5a48b2d429c21c53886608ac849972579aaa182e4f907c8d624c3e84759d31e6895e1720855a4ac9791f410ac69970b95e58b07d2bc10a53a86b98812d46089e9221f42b460834460b32b091218756c66423d6107d6058b18f50cb90911822142426a8851627ca6215a3545c8c156465c74cc5b4a2fee38ceb663e650c37ee9b0edd816a5cd8774d8f1313165cd935a46ec15ab9b4e0ad705972fe0ad665bf3262e6c7af2b28d08e0af24c4182b28d1664b88ce87cacac08689790b9182b28665652b45957d5a4594c08bb87d3555d3d4d3)
(br 123
(k 7 11 0x1591f58f354af0af37417b1fcb98f527e669662b233e59c67ca10e15e42857f5cc1f24884a88537472b021424fd650bb88b3844c9665f8594f50f9684b898f59d9916760433ebbaf25a4f50665db31acd9695942eeb4965302b791e0de31e1bcb3ae614e1f43796759469c62c9316563c8f4fcd3)
(br 99
(k 8 14 0xcd9775e4182ac9695fc2b2508e51bc152c68ceab69f82857f0bf13209b24c999aa1c2354d11a60fa0e613a4cab2132bc9ca2d2564dd674af0af04c8b3899b1642b321525981325784c942bbab221e2ccbb8dfb16b484e88e942bc9c20f606d284b119b5e42845cd795dc326bb8930ad13250973564e50933b5811bb07d2cc12612657b7ecc84c84989b1a6878bf2febc8bcb2e69ccd97f44c698cdb2637ab9ab20a1167355590851a41934f46eab25e4993843544c485166b4856498849af2c99dab2859858a2616534c68af216534c688429c233a5fcc58609a60e2688e15a50f06a8e10d53042faae9ad2e269ad2b78708d52bc1828786896206e8e11bc852ea305772a4f5)
(k 9 16 0x2b614e3746f0e119d5cc2c472821cb3ae670a7e14e8788e9a731e1c27c91e498b38b30a707c96763c9323c29d7f0f90244ad29cb119a87853850c7c94e42ade2f218723d3f0c391e2e637b1e14e1625688743c29c568538de16a2fe53a1e0b543c24d8f23c584a1ade3b9ca2de4fcdd5942145753305f2d40712c4448fa2a41f2aca662ce584993742444489905758b11d674668d62c226438ace5e4e111d23cd10dd17934463c1a2b291e19aacaea1f2225610f92b22746752119d5e416adf8bb2de385810688bb1f4344bc8da2346e96f594990b092131e5c82e47d564d53941120e64c97219a689e2578b284d98d63c59c548ae8cca865c8dc99d56c172b3af22f2305650c5aee67d6921c63c5a4ad8bbaf22d2b298d21c62c5f4b32625e4355671f22f208636653ad2b28debf8c08604f90dd31ad4aca5c4382bb8bb8255771433748717c3547c98f060b822fed698f5946f5a4bcade37219a1325a8b91ba7c82f24c9723748d1695742642643e9793445a4dd19a1325caca0b9254d52bc3ce4ccbc8bb59c59459d335dc28649b4e3322427c8b29711716a5d3302664664dcbce49ace316b485aa6618d66d7963c5d4705670be9f22a4bc98d4c4cc95d31e31eb8822416a66d8f70437acab4b2e0b502b9f231a49bce18d3e4cca66176bc8604bea66665771710f95e59759d9f0e09f20cbb82bb8c5b1eb49713025e56f23cf5)))))))))))
(br 154
(br 187
(br 97
(k 9 16 0x33a2cce109d1de1de5a8d1574788b093916f3e4dd0bb14a0b5384b88b0932ae9d20ad3842b42cc9d09b9c2778c16747882dcad3a41d23ea663a4e99a319e6fc5d9971a35bd9d375591390df9a62f24e5332f627227223cad6ace10399ba1ba6ac3749d34cf90ad0bb3740cf5cc5e533674c7043b3a5e4c79a67489c8e93c56709d0e12a415e999793045cc30567099982ceab25b40993845495e2d4758c15745745e468d596756f0b315d59c1c2ceaf2b08758b517d3046ad6756ccb18d05e4cf3bc708304e91c2638f167434ab998101e4c718299b3a6e8ba9da13a3745d8cf17d139374c71d20e9374658cf304788305793b5670375395cc1dabcb02023cc7274e10e92d456431d39374608708608e15ccef6755d031d994e4385790304c73a413a639c23c4564dd6741e29cb56ad9422b6564675611710d3564b089f1670d35f4ae9527482b4d330468813a43c5d874982ce975564dd06e8cf159344c116a76a3e0e119e3451f13e0549a6748f12bc34a66c2b476b22ac8c8a721da748ea19168c66468d596bc3225fcc766c3c4bf2842e2d58748dd31c644c0baab98c084c8708c12759d31a5b4f91d31d36ac2624e48fb2223ecc85c99e2da7cb461ba1ba8f8cf6cc332d58ac99947c32ada8d331a10ed599eb9a1e19d4e43a5915f557)
(br 103
(k 8 15 0x2ce52c1822d4cb1790dd344af1ea558ca855af22ec2bc558559ca1596f472976ae85a8bc8559da608428a127263832650956728585790ab574af05ab568585c8d12721a2bc8bc9392d4394ed1825d906b98468ad161654152c697d59cb69593947c8f51ee3a5791592721ca2725a9c23d474aba598ab8bcb225f45853716d52c2ae5e46895e15e0a96649c9c23a55d1da09f3b45e4d10ef1d23d55d1f260ae633a2b266474aba182ad8579791d2b0854959159304748f955da328c4e45487aaf210a10abc8af2d44e42bd790631c25c8429ea6043d45387a8a71b4469822722bcb5574d3)
(k 9 17 0x6087a9a2518518749810a32feb989b4ccc71733ac18f5cc394bf30e9986ad331332d48317915d5ccb095b68ccb0bc899ab2658b39d6196b0b26173394394709961ca689662ce47cb089997916a15d1e4e912c266ae847ce959c630205a347c664cb15eac86597306347d5b19518d356bc8f711f56c35a1ea47a7266432cb98f55e47498157419d4cc7495e1d28fab2cd9a60b99322665694215e2ba1da1424e84e4955757309d03493a13a2e942ce8bc85485cc9d2661747928539574f531c604f73842ba509820999ea2ba57981167142ac98e1675642ce9995e5f9ba26615ebc81f4af3bc8f9a217959c2c2b78675791dacb8a764c2deac96128c15952d970728c116a77850afead8a75cc3221753946eb3ab386349d2b62ce56c2fd733947a821ce52da68af22f632eb98cb8509cabcaba2bab8863d9118f5ccba85cd8f64c0f26383c83e899294e50e53741e4d10a110e374c108d3c59d5640af564e11ba3b4a58bf99d575814cccb0ef1e20479ca3447c8c08c0ace6ea662ba33a31ec5ac2b795e1792b2c9859c7295e998ce9de3dc538344ef56ccb1790ce8bcb624e53317934567062d332ce9c8548349820ba5c8d15e45e4b38cda66c08bf8ef5cd5d077979332ce96756cf5066cd9ace584adaf22b6cc85e4ad5642b25e4e13dc564f11593751f34cab05691f0b3284758dd2fc2ba13e769822cc182bc9671667584e4ed2d4cb0ab0af5e42cc3b57932cd10ed1a230e2b2579ca5d8bc8ad8ce83059d574b3af232e0e5675795642ece91792cc59c748b32f2b0ae60bcace418d59662c2b7b262e65180a1275591665e4284e95cc1a2ae8284dd564564564b33847495e15d4e4f54ccc73fc3745cc0fe2b257a666586585ccc72bcb31732ece50c72fc08d39415e728e92b5790b3af2b68dd0bc91e2fc394af4cc3048f8dd15e1ba23e748c12dd5d0ab29c132728f92d423eb388fab655cb134d0b)))
(br 133
(k 9 14 0x4b89313e0795d4ad1322ce588ac8b927417b55cdcb36565672e64f96f0b92b255d8f3041366396a2ae352b38c09732eaac856cb52b211aca99e17233c655572b6584ac98e7883e830ca11590af05d28442ae2ae8be8b3942569827486658117e0c30c36051f16f2e6508bf56459c549961822ae5482b5592c23c8ac9326380a123e60ae66041866098159cb7860aeaac9766e81ba4c8b98dd08f986c8ab20e95657916ab78b08b988f17e9985f4b917d3a4674568a93d5790ad0ce839b1a15a2a57d47ce9181374c317907d17d2e211ebc95a748f92d5670ac99b59c33a0b769d1f3a45e4f55bd5d0cd99530e1952b57902a5a747cceafa748f11962f25f4f556c37412a748ca95a2e47c8469e23026e9861ba62c7a8608a93a55d0b88ca95d644e93025aaae698b9857aae1931675e4931668f8998575a715d4e42dd59172b98285792b22bcb35bc58455caf2ce1af4e44e57d0871955cc5bab269c5f57908315944d9b5bc2ac2bd6f2c259cabb1e6584396731e56cb98b085bab68f816eae9595bcaf0a72baab9a6052ace196be95b2b2bc8a7139065d9d23456af217355ca76545f45f4654af2a41131f4b9afa508bd9735655d33ce5)
(br 127
(k 9 16 0x1ab5f4c7af25b459d730b35bc0cb1eabeaf20c169d7356cb084e95a2ce458f114e658d11761da5f432d591670cb5cd8f0cb2f23740d232d592b4d130424cc98ac8a117356d331591d2a59b30b9af2b398e2f21d235ec7b265cd791794e5671935bc5e55b2c2588b0863ccb5e408b32cc156412631e65982584d1235d106bdb317e61c344639e6b3859d9d1712ce5658152c2842cc7995eb78344bb56dbf1871613942659916f2fa9c8b09d219530eb397d2ea5ccb6859d395bd8f6b45cc6546eac206f057afa2e2e19876fdab2e61732a45cc6acbd95e749796545f46542e6639795f4e90b9926758d1175302768639bad9ace2c25e4be831d615cd5b0c70c73025ccdd0f12ea688c09731735fc5bd9d3055902acc12c2346c3ade2c237a5fc5bd610935d4b89992f25f4b6982b98688dd1561a26cc55868b0e788e1ae62e65d8658833ad6763cc30eb1ba344326bc98e17932c32c5e51f1755ccc70768b98c99d6bc9962f235a2959331c9317317904e8c15e4ed0ed2d4cb1ba7980831e4ad5e404faf26591676822c2d44eaf21260ee4f982659d62ea31cdd30c3b43b432cba8af2b43b4c11cabc9a2b3828cb382d4af3a4c718615e604dd05aaf2688b38688a916abc9962e62bce503accb33a1ea68af22f2b981e665ace9c8b99d260aba0e116709d0f2b99ba638708dd1793accb0bc95a688ba9e20b9967274374a11e21ba6885cd331a2568619d26395e0a131c689ca13e6046185bced2ce658142c899d5bc5bc999975cc57567374156186b98f347c578b39961673b45692668982ac8284b39962ea1d6345731731d6618c997318665ab20d123e2847a98e14a3b460824c608f2182529d61826899613e11631c344c13b45cce930d7956d9b)
(br 121
(k 9 18 0x344678bfabab9868ac20c11ba344bc95d2341a2196b98659eabc85e4cb4e4578e966c1bacd8cb1870af1d247d8f584c30d31ba7c85c8af1a617932c5798e326688b706e8768ad34422c63cd134d1f18f1ba579861827cab2b783a59508f9962d4638cf159344d693e0af5f46e8cf3e40cf674af0af60433d730cf1793051f30c17918735a788c130e2bdc3156999962e661c3057934432ab999e4f84f8a915e23e23e9989995e6c4345790af11667982366758ac97115e16a2a456b2a23ebc85799e5ccd330c3443442bd950f51592bcbea663025858704396abc9a67cb1e1723746383057913e6885b89f18eb984597f0c724c7b9af09f63ccb04984696a5743a4c334c574619ba5780f2459821825e4d11ba30e0b563d791b12f2344b734d1f66c17f34c6f0d127c3d46999e0c15e41525e47496e0c35fcb901dcc33025b95a698dd0619a667a3e18e18e5a8468f91d2584b91821a66183c4c32f65e4ae85a9a6678678c11391a6619ba57b7eb383d409f5e4cb5fc57b3633c5e431c698cf6045e4af6fc5f41a6c0b7e1ab32c57b3637e67ace1716fc15e604c718134c09f6ad7f179674b3996cdaba1795fd5952c47c47d670cf2ce5bc3a467bc6c78568c09821dac78c78e918f22c63d670c10ad3a57d30c33c15e749865a8b387698f27cd17440b508b5bc8732c14e8f88734c1fcc70970c121cbe9861d21826e95e15ec78c791f0d0981304dd060ab26886898e4fb3615e2c2604b516d2e430cd11827c8b08578eb60466c29d7f2de13a1865395d0c32d4af34c30c5c4e931c2c26056f1955ecb68ae8c099130d7d0ed3322ce4f8e90af38615e304830af34c9b986b899e0d33e4d16fd57)
(k 9 20 0xbc9f2b982bd592f22f21bab09f22c56f068870af20ab64c2f2b9aea7693e0f12cc4f8d36fc1b15f5791a2588bc86e9a27cace09317128c11a518f95bcba87cadad18ca9a6ab8ce8dd0d10cb274b687c8e93743851f5bcbc93927c678bb09f0ed33ca90ad2bc2a4cb065a7219ebc98205daf2769a23e409d4cc6095e1f25d9ba1b12f2674b0856a72709a62e61722a4585390b893ebc96f32c479d60cb1a24c8b907699633a67a727881792b4768bcae66099e06a5711f4bcafa0af5e4b895a6982ea655ab584dd3a5671613360a1374769952c2b99bb2f209d68ccd86e8e11d63321e44e9a60758dd4cc9d3045bcf15cc0c16f56f4dcb08196b7982bcb3a0b0ae6e79bb0694deae6999950c15e59d59c6543a47685d9ba999371952decb89bb465841dab98b7996bcaea5fc37aba96f5ed59017d2e2c89d274cbb1a223cd30ccae274daf0b89816fc27c57bc6cd8cd9375ec32e5786e8e111e3b4578e95bc39a509bf15ebd8e68c8afa5b4b0b562facab8632e2eabf8be97f1d26bc665975c42721ba7cb622b2605bf1b92b2caace1753a4b39af585b30ba82843b4e95646fd9d6456f2fe31ac082b2609dab885fcba9ba275610b95b419d1d2b09ba5b4f968d5730d8f)))))
(br 172
(br 133
(br 118
(k 7 11 0x2ba61aae2ae2aebc9992e2c9ace3862ed7317b47ccb0850baa3e61916608ab97305e4b9996136146658bb55cc12722f2ba93e6686bc16ec9ace2e6bcade728b984983e9965959319323c23d7509f2de2e6d7aae04f99332cc116f5d5791b315b5d4664375751822b57347cc7)
(k 9 16 0x2e62e6c7847cd317d674c98cf8638bb47d7355c0dd6046059d59c2b465d7118159c34d7d1675ecbaaae11366c644d30d372ce19755bc5bc4a9992eaad83c48d13a07311a578d33642446c86993a1b247cbb18e6e84e8f12b465c32e578cb9a6e79751af664528bb3357317317336428cb9b1e39e35ebb95e04495eb98cb272584364578578ee22c63b3a0e92bc6c8304364d33a4274e16748f92ab78b09735ec6743a4ce97509334d811960a122c3a4d35cc5d45d56f0d35dd1f56da330c0f2668618af0ad2e4102ce93215e468b899e15a608698c9869aaeb899a7881e46999a70857857ac211a204991826c82b4c10c0972304d31b27485bcb31265cc15a2648f34c2346686995a5785785698d5bccb0cd19d2842846091a2b4cf3957901b21a672b2218670adece8bb8e78c69c168c704f337a44c34c34cc370d910e91cabcadece8698508304c33a423cd364470cc0b3aab87985b9a6b3b360ce875c8b28427d67166cb99e2ee66d790e933a65d9f0e932e8f8d49a31a9382cd822dcf6756f5cc1860ab92a61982748ab9733842deb99cabdaba02fa699c2394658eb98e3a4326665d72fdaf07090e1c24fb3e0bb1826c868c354d3394334659933847495ec7ae61b234c6646c9811421026597e09d3658f18131e332b98cb82b5995cdcf0f33321f27487c9c2332728d18d36fc3e4694d31cac7876452b360c366d97197336e585f85f94ad9b9ece872aea15631c6585297ec995ebb8ce89f0c7196364665812fc13a6c8cd1823263648f63d67057b261a33266bd9519316ecd97d5cc3746845cd95574d90f960432cc98749932bd8f059ae615e74865af2ba863cc30bf142b98508284c717e7089c89109d15a709a63cc2745b8e51762fc618c13a4af09537e374bb84a8af3cc5f8ae8bb93a304c71911bf5747c8c892a5dcd305998e2ece536415e5dce532d9d5bd33))
(br 121
(br 187
(k 9 15 0xd30ad16e5f466a3e19a33ac097d0d33e49bade1060ad604d30af1a64dcb991f28ccf0679ba3dc23d6f0ad0d30b628cb747c47cb78d31ee669a21934dcb72747c94e0c693a909326c829d1d0e9274b90c71d230c6795a09908f10a569a6688294f715e0f210a689a6668294519a218608732c21d1f10a6895a14e0d22944c85690a688f96743e57d0a50d93e49d305790608cf0c119ecc8cc8cc9826693e2de29c6798e17923e60ae203c8d22e68f9432ce60975344ed19b2fe674634bf97b7642f2ecb462f68f82546a8cd6748f91e2ca2cacc8ceaf2b98608bc94e2e659cce99e0d35cd1f0d399d304f7604182bc81f466af2ce88fafe59cd157459c73d432ea2f2c986384d99a3043e4dd0d33a59d030cc71a664ce9604326c08c0b22326c782bdaf59cbc8cc87c84eb325b820cb7296578d508f16e6985b8af33427c7f8af30460464ca731c2dc609a2ce9b22f215ed785799d326b38528604ab27c34cd163ccb0c88d134cbd8182558669a234a69b22d98ec84eb4e12ace8698c896e6883459d6d59b0d315ed7816cb71a65f469c3459d645a32ce36666c19a6999b3457947d33)
(br 205
(k 9 16 0xd32fece88f5bc55d430b799634c47434d6f2dd1f1910d350d8d674c084eb22272674af1965eca186456f0e933ac08a1ae214333d7555c67474afe19e14634d9d022caf5bce95cc254689572865fc34d7347cc31b52de33a5d44caca29455831c698d2568b3b1a0d915a294cf07d364b88f9242b78b7ace50caf02b49134c254af0ad1a245a3e0d347c5bcaf1b24e9861aa7b9ba3446984e95e3656f16f26ebfb3a09d5fcce86a8f11b23455747c2bccfa8653b2a0cd664664b386651f34259c9f067a8659d652de608479671d26382148b1e22ce658568e91826386599ab882f68f9825cda150cb39822645691614330575070cbda3ebf96725c518568b79825d4f11732ce639a27682f6b3aca1d259d7f1671911a2d797f55c3ce5957f31ace8704ceb5e73cbfae618e29c5b84a86a9722ce608bf99d3456517f1911820fa6e8a7674af060b3a658156688608d129c57b3a59c2bce95cc1c32bc8706892215e4a8a733d575bd5d0d923e352c78c88345913645d58105b9b21b2608748d96443e5811a2ce85b8af0b734d1f5bd330cd0b734a6c8ce98f23e5cccb0f905299623e5c89b334302bf97309d6755d2fa23e73c6045fcb7b9e688b2aba7685bccb0a59a26788f9cf5c4ad30433a204d10b79a21a2bf99634a674d90569a2679ee33a33a6949d172294294274d93a4608ad0ad334af08f8cf59c73cb399f50ca597f0689b22b413ac89a747c6584095e15e7cade698072568568b9214d1033a1c95a3b4d1304274f95d579)
(br 217
(k 8 14 0x2e25d447d7f08f8c36bd7b0d15cc16555d8f2f65fc3e4c68ad0b395a31c27c5599a2e66c8d3594d10b387c94ec797b0af5ccbf8ab86997d59d1f30d9517d1931f4d914a2745685696530521061a42668568334b91b28e8568b918236466986b88304cd13219a528ee8608f71a65699d5941823351f30c35ebaa3a6883024e9a613a6c8c117d334f95e42e655c17574d7932c9f17315730c788cd17331ccf04b8b397327cc10c33351f19919930464cb386bd795ec22d730c15fc5ccbcaea2ea304cd345653b430247c1aac78c7b260c163cf92bc302674c9b864face52d33)
(k 9 15 0x5fd4b0d1b5e5cc6bd7f326b796707c89d36434c47855a266a82bcd52b450d752865ccb397b33ce18d311e15e364e968c73c6f59d2eab9ade1c35cd1f30c334498ce8559bab28519861ee334ad0f135423cb9814eceae68f94316f1a6ab88fafed19a219a2e615ab898608b2ea668d9474335650c36f565304594cd1ee1866995a1a619abaa3a688344d31b2304be8cd3e57902ad432ce5e4c108f9732dc6586099e3ac9f0cf0d1594cd0cf0cf32c32d6f0baae68f986768568e19963442862de609b21a6334af3e43021f212a15e7cb3ab79792eadd98633a32c64d672866a97b4cd8f033264d3359cd181f2c9acebc85ec5ed793654303aca727c29caf056853a3a3e579137386618ed0569826899eab82b46186ca3a11d2b4d10d91a27caf2186768bc8d11865d51f5cd8f75c08fb22dd8bd8618f9196e1af23221a6254c31aa3e434c12a618b91aac8a3e18665b46b78304668688c12ad1f19e63c19e30c59b5e6ca862de2debc8cb2cac981ee16e8fb46d78594ed2f219616e34d1f68d6f26ebf8a197f52c0aeb2268868b2ab2819eaeaca7b86797505c8ad1b23e4cf6f4698b286893e7baf20d12cc1a2599ee30c3448b0d134d1f0c119a14616eb28609866885b8d134c6a88e8678b31a6688689f2354851791aa0c13455d36430c5756532d6f5cda7))))
(br 127
(br 97
(k 9 16 0x3826fc055b7e60b02bd8c8b961561822bdc363c29c4589d106386578dd63c8f84a9b20e963caf1a24b82bd812fc3445faead1857823e4e98e1c16748b65c3c46c8dd60419d3c4af34465c12e4ab0222c6884b8d15e4c11715d59b5bc28c6045d865c951a22ecd968c19e65da32bc66c2bccd97517ed1ade095604305791a765cba85782bce92559d1a2332bda66bb86bd653863226bc5fdc30bf78d810aea7218d2bc674dd057af28f83b9d6e1b36b385d5a7137136c08cf991332bb8bc84799930275b360bf2eec0af63321b29085dc689692de6c8bb6745dc364bba6e09533275b36c086c9d73368fb460ba942cc8d90bb86cb3ecc8d1674176345a72ee8fa660609bacc84a8255812fe5e49f36425c6c85fc973045da3e0b39b2cc812a6e9b26082fe609ba8f8ee11b3346087593a65b86ad8cd85948fb5e364304669560f12bc6c8999a2cdaee0ab5dc266bb9a2c7828d770cda6659caf65c334334374ccb1e1ba57b2e12e6c81ba5586e98f266365af336579a2bda861ba197574cd0953643bc6c8364d10b7574dd0ef0ef4cccd19d3c4af09d6043646383c8f12bc1d24a8638ce8d53649d65c2b4d10af2edbd023444abace8c78cbaf2d297d09d6045fc66cbf97d33a3c86312a12663cbf99d34413e6c84f94213e498952ee03070da7644ce8ad9cb5fc284598890c633a4985eda725597197197254374d166c47cb08cb9bac7b52608e69c515b18f4cc599821b21760decb9823549d0e92b647cdaafe0af3a4304d11d6a18574eb0758af18213ecb8c74ccc09ba1b2304ae9d20b74ccd1346ce8adac2cc815a24460b4ecb8ad93716626609369c65b2ee5b321aa908489a21a226e4889d242cd8688a11761a219a5d9221226086a93a3758f5d573)
(br 153
(k 8 14 0x5d97b05daf66c8bdad206eae65c45edbf65c6fd9f04985099a36413a639bab9b4e4f8375731b23445bdbf63c142364b70c999d364728609565f85f99a32e0a164c59872b3a5586e8e128c59b2eb98ce9b20b73a426ca12f22cc332508e12acbab0263855864cab19a2dcaf34427a2dcd902dc50b3a6c9ca2e64f8b99da0af394689565daee1261c25784c869284384bf0bf33431cc104e95d6042859717e6c8668c111f11f181274664a131cdd0c13c40e21424e97931ce104998e17e5cc1a4d12bcc79ca55827cc10cd1421815cc39577364b70931810d22ee4f9426385bcb99b22ea13e60b025f9d6cd81a263ae61261bc4bb2e0d15dc34eb981ed7317ebb98ece98f0af2ea2de5ec34e32ece926b985dd732bce52ecd5)
(k 9 16 0x1aab7872d6f0a165d730cd50c1cab9aca0ce946b797b1735fca1b3619e16e32cad0ad0ce8ad285653943bc50ce514b28c394b3334394668ad384364394ba99a19a5d46c99d284594bb89f3040ef1e4cd1ca5694e1e22426c8369c215a6746358108d364e508d304995e406c8c11c2ceade24c196498bb0dd47d4b06ca6ebbb460c111f374708bc9b251af6059b2e5946556f5fc65d9b1770668598bb59d7765c37acbaca14e19e14e638cb65cc0b36ce8cb82ed9d5bc28d1f060ade7484e8e519abc86685d9aa59b4eb9828c60866956678334cf2cd4357427cc088fb3609366c66d5b32cc797706084997e508508728ad24d650c10a160456cb3b325c4cb64c30407f32c519822fc59c93304538dd16e2fceb175063304cd27c3341960be334a13049f2ec1993749d2ea13a668ad0ab14624cc131c24c126679421425d9cab98608ab022ca133428c458930ae8e5594ab3042ac5195a67a86768ad9752fe03395631c5684c9e2658d91670bc956b79772bc0df99b5e48d6748e852c63aca768a595a49b2616531c182768ad19366c3c48d23a498ae9792bc3364998f46c0dd2bcd90cc93224cc70b397927c46c8d14e668ae8498990bb8e624c8d5e4c132c1f45e45b84995a728cd1793b42c272ace5dae60af09315e60956a18264ad11a15e7086a85cd6524ce52ccd1)))
(br 187
(br 97
(br 174
(k 7 12 0x15e0d9304578dfb3ac096f02ed3d6bc6057955da33024dd9d2fe59c605791813ac13e33cd915e39ec0b2e27276899850981674ab9d2cd8abaf60fa508d119a364bb32e714749ba1d23eb3239265d7d07d6040e96f59706c8a11d2cb91f664c0b9a35e43ccf9650e115e0c1284ef03e94274b2e47d9d0605cf69c182778e9674305bd5e573)
(k 9 17 0x1e2286182b39ba3343c47d2bc34d1f01e561374d913d1ba2dece8b79bf1dc34cf916f3341d29e97d0e11d2ce865ce91570e91a2ceadef28ce98f50ca51761d26a8f119a3446647c9ba3e95e5cc2ec63d970831a6678668d116f2b665cf90f93329e91e0c7a7a2bcf918137414e56cb79f2ce8fa332254e93642bc779962e65c4be85fd736644f5571575d45d45f4de9755bd8f15b060a42b79d96740d91993859d2743e8674e91c25685789b93e254679211f26e846ce91ba38419e74b325c44a99d4f581066a6e3ac6e81b44aa6e1065798f3a42bc3bd5b5ccbb28427433a4a9d21a63a57d1b23342ec69821c4e92a48455cbf9752fac0b326e8d147da306999a19718f2b4be8eb30427cd94842b42bcd33c42b4e10569827484e8ce9b20d29b24e8fa14a669f20ad6cc67cc798d1915cdbd08db1a5cccd5c42bc32cc11c219a2b4f10f9364d15e43043859909cb1e31ecc9b210f37469cc10dd3658119f21e1aa3643750f6645fae633213e6099609534e698c147c3844a97304e9c21d26eb3212a07d254e91a2a185cd8f0d31823346c8e965cf92bc196758e95d41c24e8c10c70af1b27084f85792a6e83658f17e75b320f132c2b4af1b26885d80d63e889374688c11d2578d31730d529c09a4794226c4dc378136cfa6e4f99b19b2bd3d04e93e2bcdd364669f2cea660a11ba0f2659820609d2509763342fa668c15d447c9d1670e694247d7515a3a428426c47c1cca1374678b99d24f85096732cc166419623e2ce6599727cc11570a15d4b999a182334bb5c46645c55731c2f260846c2dca30e660a3e175334cb344ed))
(br 103
(k 8 14 0x3346c91b0b91c2698669ca1ca5683e4cd15a608cd8734ecb4acb9791990304a365dc12f2d383a4609c528c66d5768c72c1cb2ed650a719abc866a6e558ed9761d211a334e534e59855982cbae615628c394a766d9d0bcb361af664594bc872cb365d9d33e69c29d9b5cc5e5a334d5d0b719d66c5e4b0856b3a598585bf0a5b7ece8568cb07c946cd8728af2ad7964c59459d9719d23ed183dc728519824691d0469ca3267795abcae60b716641864d4b2bc18ca305bb36d18cd91d31a39256af215e55a866882ec518ab3040a35d4cd08f94613624419c51ae255982142304bb0a35749f08531c17564ca334464c63d43394ed)
(k 9 14 0x2bc1024746b17647cd305997315e6380fec99325cccb0569ca11e47ca734c284ef07291a1ca3e49d15a2646758138432c778579e208d32c4c9ca08d674669820e10f1234d347cd15e46741823859d5e467567032c69b2e5e45f9c21792bc5e4bf39469c1aace8e50a1305973bd7309d19a3dc5cce52cd5d0c98f10cd2e6518c98bc87f5ccc107f0e67299610a32659ccb1795ccc72867686e84e4e105098e3446e8638f2264a11a22fce1674336729ee57814a345cf2fc0b91a26995e0e12bcc76bd73067437468b9e5797534d8f0ce9a229c709751ba3dc3747097e8f83024e98e4eb9e31eccb2634ce10d105f34cc99e211f304ed0872e62cc6e57917363ce50ccae62945cdb93324f98f0e12042fac79ca13e59b2e0ed664664dd6053911f5d4191326b784d8f98fe878274bc8b9b1ecb8a52bc344bf394204cc8bc98f394274284c719a1427295e0ee204d338411a6885f97931e729e2ce9969982e6598a1973204f715610615a11a72af2658634204dd3dca319d1a33746c86ca3a698ad96f0d347c5d8cb0d31ca3ddbf06343ad9d3652118d34cc695a64c2bd6f39432c4e98d38431a6c8e534579264326bc9a3070a3ea197329c5bc1795bd9b34c3dc8fae6ae8a1856d7332c594b998e344ed0e51d219b3a4384dc8cd9d2ce8384811d2c79a631e7b834cbf15e156c7ae617e35443ccd8ab31c66c5fae61aac79422e62fc336b78ceb1e2fca317619b5bc4f8c097e7586cd9d0e95bc3447495e699b21723443648116626c204ab0ce8e12046744a9d219920434a7492ad38429a269869aea8f85d51f31e2f2878bf18f5cc27c43dcb10f26cd995d07b18f6cc811a2ce8c98bf0e143c8f84095e2e6c78d12accb4ccb7)))
(br 103
(br 199
(k 9 16 0x7c8528ba942728ce9c214a748708f111d3a4b90e51a60ab27c7cafa1653947cb3a608b797b326b78ab5bd9d2ea5ec34d570d350cd516f17b354b99ca1164f85cce11ba32215ab99ca1ca66aca1662acbd9570ceb2eb99433e4474ce8ab87c95e66866982182568608c6ac22b4e50f15d57929c1f20bb69cba8ba99d22ca11961bd674af5bca18de975171634c899d1cf1af5d561074ac2c0869866aea24234d9d0509827cadeab8304e90e11d239e34ede982b88d197b1e2365211f2bc8ba85c5a30d18fa7c87cb665ec3464fb860f93649555c0d934da30952bc335755bc2ec69ace19a254244669f2b986695aca9860f71c23460d2c69ca5683525858d5ecb98cbb3a31a18666c55b3a2cd6f06c82ad6f3046bd576740f2ce95abc91a1462bc60a3a0af2ec28cd92ea2e659cf702ac692b42b565394dd3441763342943824f8e098666aea3681d25088930c3484582f6ab91669c22dcf2ea47cc35c464c0cab99751560a110abdae2a18c997159c5ed5727cc10c89b355cba9932f639a3345dae6cc8b282846930431ab295a14a2ca6084898d1765691a728734bc9e217324c50cbda3e2e6d19822ce55ca18c12ec59466cb29823c485344ed)
(k 9 16 0x468b7982ce9ca1ca668a50c6ae25f4b919d1727085291d3a419634d9d17533a508519731a633a478b9a3eab8518668f11cab783c472b3aaba6e34aa18788e11755ec728ba832ce56756f5e4a717d15733ab797b08b18234d730d515a18e15a4f4be982748f11b4bc86f4c6aae1a6a19750e95ecb98a1af2b885e48d48417555c608d9060adece8b78cd0e91426eae6d19f206e891254e9057aae5d4f104a9d2cc86c87d0d31b26e85799a7c8668951e290b2a61824ce518108f90eb981caeace8b991f2ae30210eb997567455c5bd9d59c15e518ab50cdd23a1756748f8b299d50c55d6763411a394528528f11c242832c499ca56b3a475793442fac88a1af667434c15e50986b78b7833a57b2e50843a86b9810e618d355cceace33abc8605a3033acb942458304a334573068ae63045ca867b85bc873021a321cceae62de9b85bd9d30219d285735e4e50af1361b2518578b92f2698608c09a64582bd6f0c72f215eb7ae618d23c2bc6c8579a63059755c5cd8130ce95742ba065284558a513623cc315d1a42e43c9971711b465d5d235433025f4ba8cbae61d21a57914308523eb9ae22e6ae84291f2bab3826d710c3146439a50c34dd5727cc10b98852ae47cc10a1aae2e2574ccae62e630d1f22c5c5753341865285c9820c124430ca51b455cb9aba6384888508519616724c61a3e604ab9822ae0d24289331cd11812ae26eb98898930a15cc8709328636a234b29825d579394ed))
(k 9 16 0x708758af27d9706e9423bc579761612941ba4fb2e6c85786f0af584d15ec39e664edb2e1a21ba5d9b50579ba1a550cb4b9ecbb2a0c11a633adeb3e19a34c3bcd15d57917568c1ba344a31768f8d38668e9734bc8b22bdcf0d31b23784f86f1f20f927d990a33bc3a4af372ce8769b519a332dcaea0758c12841f2ce9b2cc83e5bd19d4e433a7cb9e33a749432bc13e508af5d4dd0d30cd3b4ce8ccaea11674a3e99ae60bf9daed849869b2acb867db33b6161655732ec6551f0cd9c327c758bb1a623634ce195e47dbf0ddb3e584ce8a19c3635790d29bd09f37457ae6352be98d06f06f73c2bc36599374c6a860f95f5bb0374f95f41d2cc8579f2b998d6753359c1613646093e1c2578bd9e2584bab5e35ebf9671132ce34d970cbae25d5431430cba86bab761af06eb5e5db661a673d971676ede33860e970d7b6542fa6454302bdaf5edd33860d91a27c815a274b93bcd317119a758ce9753c42b4e10d33a5b35e465c182d7967664748e6aea1d2bc85d5791cd0de2ce6e982689da0ed33a334374f95d47547c9756040bb6bcd10ef19a9083649d19a7c868b22bc8176458608de34c3847495edf9751612ea2ea2bca73357168d57066d9d2bc33aab85c8af17674b465945942bd3934eb986887492a8f868ce5a6e5f45e59b06e9b90ed47c57bce3723a5cb5cd750e917d1a73759109559c3857911d1ba3e5610dd704382cb9672f266c585c3485e1169113644382518af4dc2ead19691a31a337eb4b3a5e4675916ec1b2ce8608f11c21ba7495e3bc5e51d1da1468fae61a31a31dae09a923cba8384950dd3e41c2579a2ce87c9d233a2bd79074b3a8fb36e782b4d31da3742b4e11aa0af304529d22f634ed19755c45ecb99661b215e1aa508749b2d196723e1ba354274d90c13a470b3a654950579a6346608139274a71bc609b27c8bc99d1ba32c2ea76a3e2bc22c579e2364d16f56f))))))
(br 142
(br 187
(k 9 16 0x384ab17907d5f4cf18b1765b85e485b4227c36434ceb1713a47096e3fda317d0fa5985c8d50b7364f30950fa1b27f87fb9a0e12dd79199302beae63223641f2ad8e91cd574574d96040c13e59d2ba6442dc6fcb2b0ecc86e87099631c1c25b8f934c6ab2ab08ad96f1ee2e6b395d2dc2cc6386956732cf30bf1e6574ff0b73e4d908f9a61e63fdd30f315d2dc574ff3643326cb2213731c31cbf1764f9d21021a6274284eb1663026585495a5b8638d30ad2dcab3857926432ab98709d62ec578d35cd79070ae6c08c397947c658cc875af22f2798d31991762f2678c1079af26983fd79365431731e6c3aca33aa58bc9730bc94617d5e4d32e66783e5792fa79aae1610d33cd6f5a4584b497305b981734b0b322e6bc87f9b2ae94e1a619e2ae699f238a32ace87155b61cae9b21f259463cb91d9364ae9675c430e6c95b2cec88295b90ab1e60cf63c5b9a67cac20c09e66980f25b9d62bc698f71710af23c528a93cc3ccf93340e2e289904d8810f32652108d8d315e678f33e59d3640e2302b0b6a17d16e2acf9674594cb96718f604ad385790bc99d2ce578be8e147c3accb1670f9674d92962f22f2ce9655cd692d416e7088f9e616e18e5588f9e632c6847998f079aca32c5796e6981567f95e32cef5e432c55c668518b308734caf0b732ce10408ff2bcef0cd16147c2ca5b9a6196609e6cc807d14acc8598c714abc93230260852ae2799b20b79a6578679b21672e26c8c0ab6584b73e4d1)
(br 178
(k 9 18 0xb98c111e0992ce33561384654c39de1d60d11e45a8ad385790489a61a6709720953bc668dd6a4675690b39823325e59d1a26c83356115e15e778c117619a6887788f05c9de23c9315e6984c8c136427c6c8af374f90b70ad0710b9214569261f211631d791a25b9c217219aca8181584c33e4b49c21f22ae50cb91993622d42859d15a70af21732ec709a20c0986344f92d26eb1e16e0f95e58f2ba344d933c19e5fdab2860d59b2c898b5bc286d7af62f635634567316c389fb2623e8f9375fc3459d18162c574d8ae62ba2e268ace1a2bc8bda86cd8b48669bf5e46fcc3b02be8bcb4e09fafe1b2b39872dc1a25fca196edf92630205b92631c79122688254d10c35a4ae9821621711e44798657447cd133430cbc95d048ac206f47c30e5fc8d24cc1344b9061d9d1ba609b2d08b98be8beacec399517d0f93357906c98231cd1061cf92f2698674b506f264d90cf05c982d486fcc130ecc85fc7c8de6983caf2182674d934493068afe2ea27e47d915cca18d7995090b2acd97309317f3dd8704c9b2bcace5bb663165e44849f8d92e40936a40de56b32334334a30932d462c24d4323e69869af25c85c9b2688668f92f219a19abc9a236465034d6f65466d790d161c8f63cf30b90813345a85e5572de0852e40852e5575e463c99384d302ccf32646083857930ece9b2186302182c79325a4dd42c5a42ba758ce87795acc99a0c332ab49ba0953046e8cd33a68879829c690ad1e47983c8ef344cd5e42e25a8c12ba30cbc8c38b50f35e4182d099930d9d06748d304d1364ff)
(br 184
(k 9 16 0xbc98d2f60e90af3858750c65869a3e0e93643a57f0d938419a70ac211e75875aeab380b7584e11aa57870a3e3656f04f8585991375d4ef3343bc3bd610f95e4d31790a19792ce5495a1e44a8cd6bc5c8dc96ab09c21462a465cb09a60ad34d793a42fe59ce92f26c86c857915167364e9355572d20b73e4654a194b1790955cd5d0ad36aab9c20a5182ab8735575f426e55d7d0e6b1ab9aba2babc9d21b5362734cab321b23a4688708d91eebcace057a6ebcaf60d3186b0ade5a4584cc8d18d19672e4585993843326686685aac22b4e10e134d791c10d35e416ad7ac25d4609f23643563642e4548d934c0bad1982619d2abb1e678c38e18d35bc1aac385c8b79a668a3e1a633424cd15cc6586a86a9b23a40ab47dbf0c7364d10c31d20b92bcd51960c132c2dcd9345870639d23457959c3642c257b0ea58c3ad20b919a1b3334a514e63d790cd1aa294294d93025a86fdd91732fe0d55f5c31bcc08b09670d95e58f0d91725298608734c2b463af214a6681a547d9924cc10b39821a65a8cd63c234529b268aae19b6acc0973033ca90c71a64a9d22d46fcd51bf3057d11f11f5bc6588fafa60423ebc97d5cda703051f2e469c234c136473557157255a1574f31572de0d30d30a92b57955cb4863ace17255c63ccd17931d613840e155cb92d26a8ae9673640a15f4c3024ca90c1584c32ba5ccd30152ab8fa619b274a1605a94e6c8b08d93442ce608d92a437eb3ad219abc8b99791672f2658b395d364eb1430bc99ab09de0bc8a91822c2c3ace2c2b996930c1732de679823542a42a57f3655d3a4ff)
(k 8 14 0x79b2a0f361c30ceb0f9375672960c355d730c395733a61ab61736a55d05496a30c47d5d0549866658f19967485ace708b38ce98e34ce903a51f574574e15bc5cc34c74a160e147ccf0ff1c265ab61d208f3ace10709863accd0cf32c1d2618618ad384d3015ade9a6748c719a32cf30cc99a19a332569a615a74a16abaf20e12a42655b029c60aae679f23365bcba97b1575ccc39d216a3661ba79b0eb38758e91c2aeb0230e19d5e4cb0d1b0e64d1f0dfb3a604186cdb861bf3cd8f19516a33abcb66b38aea9633633a63caf5bd69))))
(br 178
(br 127
(br 108
(k 8 14 0x18714b284d98f3063c79b0eceae604f91a66af219a305430ca827c7d20d7319d19358432cb9b5e2ce4f43eb2a498728cd2dabc866d872e6326bc94614e14667a8609b14e4f827c538f25c427c9361cf32d426c509d620c4b8bf26e176b99710b52ce2ce79860942c393e31c2c23cd8725461c4a981374c305b8bd8b516109730ece96e0c39791ac9f304f3234214b099a0c11612bc539862dc304579966e9a21ba1a719b5a59d04f8d11825a85f8a71a233a6091abc8ceafeb98d38608bca962f261d670d15bd9d1795ec182bcae63565ccb3afe79839597182344b396f1711a75e57350d5d)
(br 156
(k 8 14 0xcd0cf1c2b398703ba6e2b676816acd99a08b32ced59c17b335373bc19eb38b3b0e6e9860eb5ed6761cc13745a845937137284332c395d374cd1370bda6e6696f3bc19acd9791967683ac3857b2ced996617959cc392616f3741ba9b8cd1dabd946e9819624c608c70c719a55ace394ed19b0cd0b512676acebc8b3b0e1ca262336b39da61d6f64c2c22c2669795dcbd83ac609872c42accd0ab1d62bc27ccd37432cb559cf30bdaba2ee06d3b4c10bc95615d6bcb30458af2ad9b394cf0ed1ba618578a316629c619691af25c6bc768a72fa30cab03848b33c30ced1ca3cd9b33543)
(k 9 15 0x1930ecb261822da66b62768908cd6545cd5d0469963622dab899d15b2867799a3b46e8779aa618668c99d91aa6c4578bb5c41459d3443046a8dd14306361ccd07799a1826a8609ba618b98c31663cc5d82ec93156162579ca304d15843440e2d8846b3a2363bc2bcd12b4345753341a2569c21da334688688bb2b45d42ecad2c4e502848b3346186791a0c3284469d613e3bc5981fc4b8b394b24cb69e612e3bd9d2b4d10bd84999312e569a25743d4a13b417664c930d1326558284ab15a345431667298216215a02696633c8d674c119d11a5a824cc7136638ad1425582e6b399e598598ad2ec67450d6d0b32b4d139447c156a19ca3d429c234729a2b999a11a2ce56856ae65b4a58be96d19d2dacc850852dcd2b5713342da588cd394eb0a30c72d4162638ccaea1465ccad32c2e6638a117672846975027cf331c6195a2e65d9a23822e632c2e238942d899a0a1334568588b132c67b82368284cf15a326116b3996b8867aba2e672828c5cc9332c538ad31c2ac33c1a4cb2b4d1304ed0c719a5842359d384795e416a708568c73741862e6ae98e6a8598d517337450c6c57330c5cc0eb65d7b2e6a1aba19ebc9821ba3261e4ad15d1a13740896748d2f208d684dd3cc1932f6ce869234b989a799660bc99e3495a608ce8f315a5a8b9976688b785bdb11a9322a18a1aea2861de2fe79b7e31eb98599c2ce9a22861022866895e2f65cd3f2ea1735d43ac799730f33453f675951930dfb26c88c7ae656d8717f19b5cc66ccba862f659aba1821c21a238599674be8799435757933569)))
(br 133
(k 9 15 0xbe8ccb1e13238463c70972b3834ce15dc3856f0b72fa63d730d31c22fa669f23025a4dd1691f22846c82649118e364dd1392b40d930cb733463cc89733940d32dd392d23e40fa5b8cd3641aa4c8669b22e6708f92d2c796aca816e7289f8378930952dcaf0e12fcd30568a734c16e6c97d304668cb1aa7996a1c21b26cd991f259d8f16e0de47c2547c95e7a80f2604b73e4dd34c2dc578cd86eb42b791f1961a6d985bcd30d36cc89869ae6c79ca1ba0de63c1ba5ba7e2bcd3059859a7e5b86ab1e6c9e64c859c5f9b21bab78af18f0b75bcf30d31265f4669c261b0e033cad0ad16ac788f98f5b42e45aafa6982dcd30d316e5f434c8133ccd3d42e46c8ad2fa1723345695719d3658f3cc16a6682e26996a5689c8ad5f4e10d316e15a19634c5c96e0b76749947c11e15eab9a65cd8f0a7022c8d6746749c8fa2b4a10a71421021e4ad2d4cf3957918b13215e6c8679821c23346e9022debe86c8d51812f2728dd44c284be98630e2f2be8c59b27986085a9c23cc6c8e524c2722245bc609321826a879913334f50f30f35bc6753f3642646c9ba394b70cf1ca3744f8af23e5f45f56f5cd5d02e29f93e6683024b8cd47c5e4c79732ea4f84097e11f394b50ab8c9ace5cc9f3043949cade6582f628ccb27c1825d57909f4e4cd30c6645c45d4ab95b24c518c32e6664b90b7ae62fd390a317e30c0f28fae66bd7931ced)
(br 121
(br 118
(k 8 12 0xb980cf2b4d11e57902a8cf1e4b90bc9a26649f93219631c23e59d9922462cb38b39969c83283299e13123e6791a08b2ce8f93132cb926e214b73bd6747c59d8f32c47cc30688a31a422c22c8d2e4cf056885344c715d6057930427c618cd87f2fe27ccb3ac3bc5c4cf0cf4e419e604c15e415a2e4791966396a2ea13634458af20cf5c42e97206791a225710d10aea3e1fc678f2bc98208f2ce5bdc11e55743366bd6719b62c5bd3718b61dad4e4cd)
(br 91
(k 9 18 0x574b798722cb90488853e4ae9322c42724a8f90b8ade4496a0f55bca708b1712d44a95a09912a1166696a1ea58822ccd2e4eb04683a89323eae97205d5bca70b9334c10d315e11a3345aa3e6189f8cd05c99ab798e0d3334cb11f27e2ce4fcb993e19a9b86a49909f4e55d061c85264669f226e4a9ba16a2cebc8488cd1ba17260aba678b987c96a13629c2346e8a727c29cb504dc4fc9b374b69323343343e96a7c82647d2cd870b313e30e478af30c2d427c668909323e59d1435b57917b0bfa6e5994319d0c75fca1b362ce18eb793f286d085ccbfa7e4faba6c83c84885a4d318e33479182d48674cd182448684c89713345696d169574b91691ee304f908fb3635eb388f98f5cd7907d0cd15a575690cd1613645b4895c410a669612da7c8bb820d9b3226bd6711f5cd792d419a11ace8ad5a44c8b49721b2171364cd2ba2b5d90a1ad2302b69f2f68568911460f23e4b519d2c26c846982678bf88f063b5619a6c966182c586698b5cc575794dcd1)
(k 9 14 0xa75749e88d34c0995746192a6e98217916f0b7b7ec5aba366c39a65c82544895e0bf986699a730e59cd3574b90ae8cf15e5c9ee18730c5bcbd98b574c109931cd504a986167634304dd61c5b57914b30e1e3226c59a75bcbd84f8b359d5d36423429c5190a30c2e44f8a7364598618b90d90b32e48f91a1866e9822d21b23e98e6886c8d30d133c5e4c71431673449bb16296c98689375fc52da70d131a5758708d1bf5b4c38b6af20d159cc3abacd861c61c6c96a332bc82e4d31b233a5a8c13448d0b51aa9e81aac3b325a4305790d31372d25c86993213719e608679ee2d4ceaf26895ad992619a16a11e599b21ba4c84fc970b496a1666c91e27e59c9f0559ba4c8b689bb3a5cca761c1825688999a19d19a479b2bc83e4b51ba11e29cd95a45c8ad0ad3546b34d3d304304dd16a2ce6c9861323046c8b48f92d45bc34d6730c3e430d673742da7c9992d26ab0e2da18256af225c4f86194e28c5a8b32342acc38c3af2b686c8cc969304dd0d31715a447c538cf1ee23e5aaf2569a23785e4568b934c664b49aa27a286539793642b4bc96d056a6e59cf7146b38f908f664b48b6af250c2e4bcae6172ab9a62da674d93443542da5c8ad03e4b523c559a21a6608cb0e9b326aace33a6cb0e49b1e2ae59c6ad731695fc578cf1ab2e666d6f16f32c2e44c8b9b328f80f90f95b5812d4d30ef1d6608909991313322d4f93543169c9ba1676645a99a5a5870cd15a2d434c674cd3e40d32b479305790bc8dd2649c824c559a6264264dd07933cc11693542d4cd0cf0498b78ba609a62d26a8698d516f1aa60932334b95757d)))
(br 187
(br 91
(k 8 14 0x678e566ccb20c4e47c8d15bc6441da9cade558cd85599e19566d1f19d6647c9a232616a3459b5e4aebc635e58416ac38d13e4655b95bcad9a62de176d598607299905d9ca56b3a15abe81f25a9a666af219e56c34cd90b099a1a66e9f21a6335790d94dcd11da1b22fc699370c10e65391f0d32ec47d5b30db30ad91f30c37463d952ec365991ca264e51c256b3a1cabe85d8b514e66af217656d8707459d1af705390cd8dbb3a176d7baebc971574384824bc9322f25c8709122f22f2b09b206eaceb09793e4d10bb05c5796c49c84fb323c8618cf3044e4e50bb3b2689dab982de699f219e14e69a721764c8c78cd94e6c8708699b23ac64ce50d32ed790f90a3664bc8c78c999947cb79a61f21666c856af2679a20d35bc8f85a95e618618d11ca76a8635e15667867b363ac30e3056f2f2c986759319331ec58cd9790dd3265bc579a2a19a60d3336a197b30c16667b6619d6c4bc9b35cd69)
(br 103
(k 9 14 0x9c83bcd997330c5ab620a73945a8c11ab3bd790778509f2bc81935c5792d2c78be9f25a85f4ef30c5cc9caba2e9cd33a7658b29659c6185589b986344156aeaf22ba30ca30c329659ba6186a18a18cb99d6c4599796cc34c385992d215e7c89c8f916a5a46c8b49ad5cd950609121663dc609f21666c9693442366186cd5734ca1856ae62dad5af2c78b98366b398650cb9b620ef3d47083e9f20fa2b4e55e57d1bc31e5e4374f934c5e4c70f92f232ce51953642fa3943665983d5b334c5191e0d36746ace0afacb8d98d92ed790d79ca5cc7c8d5855cd36cc23ccdb262ad790d35a58f2d43326c8f91b331eb48ce81e4e52b5790d92ccd105f57919d5a42e4668b54e4d3574810518ef1a2608142369823442865d9ca15650c50cc10d118e618608509865d8608c728c2ec638a19ca1a26195a3caf218620413ea182ec3393e618bc9a2608a199a31cb90bcb260ab304408e550c6646385da36332608e55cc32cc34e4ed)
(k 9 13 0x1870b952cad8de179204995740ef5e54329cd30a764c16f64ccb2863225cc64cb519d5a414ec9af20b4b3ac9b0e69b1e2e62e6698728638538c7b3a698538b5384ad0e11a666af2d98b985a8cd026573664e515b2e652cd32861bf34d935e42dec9b0ebe81e424af20d3375690394ad5e46e8f92d2d9865864d791793e4d32d2c78d296934252cad9730ccb1e3bd430ad0d3375b31bcd104c46c5792726583bd9918263ae616f1de5c8b3a722e628d7964ca19da13e2f22f63ad392d2668254669de698b49aa07d3346a9f21b3604b49ba09f0cd23d8f05099a19a698b9197176609de1b32e6c786c97d5e4f9174e11ba3ac2e4c71421de6091f027c8d12a374bf2de6c81ac538f22241f4f90dd364af01a4ef34c5695ebcb5a9c96a34ce11a21d627a5096736436465cc09674e4b49ba1722bc2bcdd05d27215eb08d53645b4c116d2d4f963c18e7786ad571ba698698c71392d25a83695a708374a118275afa3783ad3913928c5d81769ca3607d4e4792f25d4cd04399619abc832c692e22726693e6082ce3b9731829c8b931c0cd1e44dcc15e4d13b4c3)))
(br 103
(k 9 17 0x2e67085a9ca3746c8d16543940e55ccab6743951308533a69af21735e42d4bc8728f7344ad27a1392b58d24c59cae95b08996a2e25a55d5cc326b89432d268823cd32f62b65199316750c89af22ba6b56f1a2b99133262debd83d57350cad83e4b50dd5742acd10d12f289acef4819abcaced996e0e567462c33ac59a65e4382cc869ad24e42ce69af2458ce8b7a725e5135740b7375931932ac31c6c8e52f28985b857956a19a22865ecab889ade53b423325a49c86eae6272a18608ad03e4b51f4668c11622b4e5031d674e4569c2bc8bc8cbae65bca75f42ba3e459c55d811675f4b992613915abeaf270859cf92e6574dd30c33266850c6bc8fae62e661ae21a4c117331c0b9b32608664c122c5184596ab89120cd18ed88e5030cc71463c95a0a35ecc98d3ab615650d6701e51f18eb883cb7237273c6391b14634ae660872aeabc86644286d2ac1962ac8514326cc110218251846c812ba5a8498ab1362d4e50ad0ad28c2b4691862e4c74e4ed0d7967584b786654355c2deb0b262dece96906e8b92e2cc8674368cd4e45f4b3b322726e85c9391bab99861862eace9970cd1ba345670c3286b78668689bab99f20d6b9e66d9d326b4b623522ae36436468ae6186b3b3219a3645cce50810b0902708569ca5aa720e510a604dd0911b29e85a8c3334f91ad1736746ead2ca85cc5cce5674176b991333a30ccd2fa00bb6c5e73357519d2facc82c5756f433a6a5d764c5d5cf5ccc8a862e62e67282e461993664ba99a070b6633211adebb6b999335e66d9d19b326b68d58e55f5670c59b32fa698be81bdd33bc59c77b66356384d31b2618d7b26abaf21820e50ad344c117617113e1422ae4d8da608d896a182668e50c13442ec30cc11ca568705cd5d4795e4186668bb04d91e2acb998231a5a84d8a319a2ec814e44e422c688458d147cc11712d444ca19732ecb93b58f)
(k 8 17 0x30e6c86cae63665cd6121e0b48ba4f86c96e668cc85092a27cdd0a116212a65cc09ba2d4364b91bc334335b30971b2a186c8b534c8f06e8cd5846a8ad0cd5e4584b50b52645e4d91792e422c3c8af09534c6c85b99a35a5aa7232235ab98b9ba6b49c21760bb4f5672da2dab785dae6c383c89f15e6e9793645a461cd90d915e5b99a12a26c36474caf374d30cd0b395e364dd3442f65cd6119531a5b5712d22c26e9aa0d518134cdd08f1372dccd1b22d4e13e411e13624c3348f5e4d31951af172bcb66050b9e24d730cd2ed370bca6e5cc68af617d3e4cc8bb0e117d34d792f6176b98499a2a18b982ed872d22eade7786c459cc11b55d5990b39821b11e4ba99a15a708ba847cad304518ba97668af2027ca71dc4d99a37427ccb4e4ed))))))
(k 9 17 0xb93b4cb05a9a633447cc30f11ea6586cccb3b5870a91e215a3e8ed1ab335950c717e22c1a638466916c78b98c7916ca832d8f61c3664cc9306cb2a27a364e92dc27a69b1e16e27d871af0f231ec696d5e4b50cc8cc8f21752e4f119b304cb0b931ced64c0fa748de8deb6669823cad384384cd0b4bc664cb98c792627ad98798e92dc3d4ba8d49796ac6ac3d5b334d7d2d42fc34cb51c232d870e12e613e5bcc784f9e665a66060b1e748e10e10d363c9302ddab0d36cce90ad3851f0e132c5f46785db1e2dd7330c15a0fe5cb5664c2e4ab2e66083c8c113e638b517665827cc7af22fc2f2658bf2843d450972668e93b5b117b0d30b786cace4686cae661b1a5b43842bcd93345dcb98cd29d610c09ab5dc3166c91f0d197d34c69cd93a4708d89ea1ea76ade076b3ed88cfb4e47d735743a44685495a16a6686c8f10748fa32ee69915f4654e69910e924c70465567322be95a2fa6696d30c326df82b5af63c11e748d90ad08f126d981af6cd670b564cad63cd36f40cf734734d363ccd0c9b7e1b2e198f5b4182748578a70cf126c98d78efb26c782bdbf06191ec78538ad33db334c152334e195a70afabc85ed9132e5cc3a59b57418261819abc8f22b4ba8c131c0cd27c638f22e464575047cb392e4f973304cb3b557))))))
(br 158
(br 175
(br 178
(k 9 16 0x5ed611616541676541867c9c2b08b91893fd870b08b334c17136661d6162cce94e1f21856c5890bdb5e67571171654b1986cc8365870c18ff6c4142658cf0d4b4ac19dac485b4c4b0ecc9ca18b0f90da2de5f4c596a7a9a60f531c34d6f0c1ade31da91726c86c85c8eb0b30b33ac7c8dd30424c31cb736458cff6c4c307c9a616f1dc11e699ea5a82d5b330675816a709aa3165c8ff365875a40f334c1025bcd33d4b505bade0f32d4bda7e1feb19b21d62c6638b79a67085a467411ec7b16b797d34cc182de699ea1962fa698ca98e70ac616a172b48d985bcd363cd918b31cf34941c21c25c8f506c9c23745a8989ca3d43d4729725b90b34c3842e4e52c665b0e0d897b3327289899d0bb126c599958cc705ed8b58ccc99e18e65867863996799da0b33643646d21e0d9374768c619918ceb0b78c6698488c10da638b38498599b27096a1961426e8664cb16a758499a61722d4759c23c836261cf9364758ed0eb30e2c25f4d316331ce123c2c6678eb1a6374bb30d3905e8609ea69859cb798b34cb906097227e3123044297279879b2a1827a9b20c73d4dd07d0c12e4e518b073c633c66396924d8b18b5dcc39a60d95c5630e130c394c58d50d5b1263b06eb8b18dd1690d49aa62cc118b2e4f30c58b924462cc1167316799a60d32e4eb05a49131ce118b05ca26c4999395a11830f233232a60d3f30e6c870ac616a1e66a8b907a8e12dc798c3079b3a644b55bcd3034cd50f34dc1a61bcb392a11e538b508f284c73d4c13246a4608d8b3218339423cc10c5ac63426099931c23c3cd8b2e5390c10cf18e488d498b2e461c9f8c12d460ce5624ed0910e12e4244eb13f1833acb196a0a72ced58ceb062cec38c30c358cd905a9663a2c18b9167624e53fd5d)
(br 171
(br 121
(k 8 12 0x6a93a788b481e4cb6aceb0658d59864e9b233c2fa294ae93a1616ac792d66383b41167695d3ac6c99633c13a6c8f130c1426fcbe8f22fa272459da63b322bab58e91422d43a4b5aba2d6574564a12fa3c86c94a6385c96b17d284ae9962b217b42c9706ea164f8b79d23561d622d9b18f5ac6b0a70a73553130c6c462d5d031ca16456b0b552c30c4d89f08331d7b05c9d262c5ad3115d2844e4a522ccf30430c32a0fad1b3a4c4a704d8ce94ee1aba33668c4981f2b7b3a538364f962c5a4d9afab583223c56b0f9364a711617a618354a7172ae85f4791695acb533cd3)
(k 9 15 0x1165acc717e27227cbb09f0ed4c43046250b28463cd5ac6658be9951c25ac6cc5fc50b4633ab18b58789993b53132c22628431d3132ca716b0bead6574e51b2262312639da5d86585d9ca3465ad130cb16b355632fc62c584538659821bf1e4528a131c43cbb68c584be9696cceb24c65436478a4a24a5d8ed18d18f5a4bead61632ec1d2624bb5ac9333c5a45a4b785a4a73e4c68728c122c624b51695f56b08516a31ab5b2a14e2d49c829c8f1727c8479c216278a4a12a3361bf6256b5bc5ac6498962c67460b32ae878874bb216a1e2928caafa4786a98b574394bb0df99f31c2d2708e562c7897d5ac930c29d22d257417d5a47cb163c56b1d260823d250b499131a615252fa30ab58b58c91c2aeb164a85f4a90a918b63463ad61965e8c5862d6930a5fcbeb86538b597d2b418eb48b48e11d24e57d2d59d42cd30d91d618e7087899e3b4364698b69821a65f4951265a869095364e10d98c135e6c9f22fa22cd99d63b48f16909f5645e85ac4e98e708ca9591c26c95926e6640faac9aa3626556117e6c9f20a51f4eb0709592ba9c9993b431c384b5182056ab2c29e21893b46997a1165f4eb070a4a6c86645acca93a6c8c13e48f6742743b4c10e13640eb5f478b3a9c876b320c73843645dac62c62ed9909d304664ed05db46758386c297d1a5674c10cf58c31d993c559284324564b69850c7284f11a63325a4d51f22d23545a56f3844e4cc9da988b488a8b7aba6145bd6915d2d2cc9161890b92fe60aba063b4a2feae982cc8305590f158d8528418245ac213934cf908b0b53044e44e4c134c304675392d2b18bf99d6657d3a4c3))
(br 122
(br 180
(k 9 14 0x44c23c8989308f126d9898a1669875b0636660cb30df98762c6c4ceae219e31cb78c39fed6862cb718b192698b7b1e3fd89064b0e33c674e105e877674c49af34d7d2d431c678a91760b72a4639a60b32dc36a5b8214b7714a93641ad58cc70c48d52dcd327460c126678b7067af6638cb3045d85483644e9c21aac892a1b22a45cae20c942c6a8c89f25f465982698658ce9a6c394e163384608799b22dc62cd489d0b32e432237ec4b6a3125c449b16639a60c758c69afa5aad617a3c4608788b533c274bb0d532c624be8b33e49d06a97d3e43e444ae2608355a10b73e4275892e25c84747c9892dca906749562431c254be99e2dd712d45f46a85c4a931c5c834a4ab1206f126c597d196d093a5e831c42c952d45bc851e2085b6a5f4b52a4c934c71427589189254624f9365250cc8c10c13557117f35a1c3354c596f674c90d2b165bc2ce60b323323326089d1130d32ed8b2dd890598cd879b12b7b3a12a3041c2355c1362b8b16b58364f316660cff0e3b3a32427e638639763cc324eb0b717a71c6489334d8b13f3fc625996855d)
(k 8 15 0xd30c3b1a1963ac3ac498758d92cc16e6acd93cc9d05acc73cc324eb09f2ec59ccb0c717627c5acd533c6c462ceb2dcc10bf87d58b5ac3556725426412ac59b22a59d19d12a0da2d4c95bc5ac59c5bb161aa6396f304d3575890d50c3b1a2ce0d327436491152304b71fe0da38627cc132418e609daaeb12cc8678c3867ac66c8d3034cc39b233ac48214b713e3e4c4952538c385bac61726996ac682e46a8362c398962cd929c364c1664384764c90b919218e6a9820639da60b121721d6648d566442cc486a98269838467ac62de699891825a8608d506090a538698fa2d4764c596f34ccc963674354c10d55fc224354c1624c906746aac65d9fe0b199e67cd8b521aa508608d89a65bad66cabab880c127e6c8c72dcf30c73ac2c67f8c72ec1a158cbb093304cf0f32c66584fc6856338458cd92cc6a4d0989216342cc96f34d39))
(br 108
(br 206
(k 9 16 0x6b42de58cc3b5ad48b1b2a13a245d12dc24c7984e986186b19fe059a7e9f8c11a65a89f8d329c1965aac62c661b6231e27eb586998614a3856363434c6a4699c211362d3f0d53042ee708d5186b1abab887982dc30464b46bd9630a5634ae986cc8244b716b0c358c355d511d6643855d5c59109fad60e52dc16f3956b16b3cc78ce996e1e61f4c905bc9d3ccd59fed486add11fe0d53ccc965434c2de6996e3fc6156b0b59aa3fd8704796e31a31d6b394e15758905acb1986b88b595d0c3494c38d6ac63485c4c316b2e2324d31ad58c136b59f23e8d18c306a9862fc354b30d532d8716b16a16e31c6a94e13a354c30d524cd30b7186b19c216361c5ed6b18917e3125b84e966709220fa0cf0b598e2046496e6986398730d6f1873fc29c608e90a716658ce135468c30d876651d5a41861ca332b896e3e4a504e8e52dc7c9c231e18330cc7ba20c79a6619c2d88498698e2b06d48d498616e1cac48c3385870d68c69f2698225891f2728624e50c33e4a50d283e9f2c49ad2e2d4ad616f18363cbba72272c3915655610f91632842c650b1a1c32841cc23cd33e4b193a1ca58cc498502ec5b9f22f4d313f2cc264e18d3394734daac6c68c698518d1422cce57242741aa2144e9a65386996e1a659861982186b1ad2b580c73cc3cda5176e7ade0930c3166b78c72756903cdc35a4d28c498f5bcd3061a7205d99e7cb4ab1a4a18f5bcb1b2a0639824fcf31c31ca898619d619e13a2dd6f34c31c4fceb1761e61e6638e170c30c30cb73fd8309fb860c35bcd30705831a66a9cab58798eb06193a44c275c3176e78498f34fc2dce18bb0953acdfb320932845b9ca08f1d25b9a6d182dc67aee60c2fc33c60cd3aee599c20d5254638e930d6357559)
(br 227
(k 8 14 0x1ad1256244955932a17b26d5d0d49362dd691a332a575710bf13e17e5b8679361a61a62d6498bb2fc2dc6984f9764d96a18934c3e4799361a65da4a22606612c3996e16e7cad616e318b89392d224a9f9266982dc73126c18d29393320d35ad693cca70990bb1e619e698b5ac64d8638eb17624c5743ac9d356665830b519e2dc709a65386982dcd35acb18932fc6b0498bb26c1264b86793669816eb09690c95c4254b8926699830585712dd1329c32a625611b15c4cc9e63eb1615d27e362c38d89af6641b133c4996b3556315d305711991a32d61d6c18b5986ae8f362458c494bb35e35e7986a9711716642549d1a51e631cc130c18261860a4a182b58304e5575c1564a10c497630658c152468d534c26ccf09327d5d0d30c3ac2499321831833ac931a65a82dcb53cc2b6cc863982332c28b8b0e13e61c564a1187332b88338d32a41e4284c131da909f30e34c31cc10c72a4b70a917e31d6330ce9)
(k 9 15 0x2841ca61c395830e958cff13e5d84989f2cc169494b8ac61712ccb50b5394cc99e0e1a4ab496f05ac5bade2d6c19669f8c13327987884796b58423d8b0930f3272c58b329c59c7497614eb785841f4bb61c538e9ade1f2608b587096ab896e3162e42de53b2a2d22dc7c85aac659d6b0950a73052533cd30e1b063a459d611a92dab7813669ae2584bd87f976e985c42a4f12c2698355872d230eb09765ee050b08c1acec393a0b8ac2c39821694958534616f305c170cc38d31d2366654d88c1b0eb38c386aace11e7c976e786c5af1872e2748c18b498d6c5676642feac828447b22615d31d21aa346d785db6235274ae2b19861ca6c463d8d3323a26a462d950e105c96d304b70b713f6a4b69e631635e62d7f24c3cc5b9fec48325891893fd9157416e3cdb1312362e08799890931fe3cc3cd8f16ed88499631a634679b1a5a8bf86258d362e98352d8b46e08635b16bc2da61c6358f6c56730c3ac7089f0a13cc284c30f33fc34c1e49f9e618634ce10d51d2b196eaeae232a62430ec197632a2fcd324c658b30cab664f8758c3b0632c394d32dc34c658b889f2dcb39e65a8ca8ca96e43c3ccf930e5383e4d996660c2dc4fc3c966166d79673cc634d69890d535a799269283e48f1a53a634a6085b9d36c42759530e5985c4d4b1a61ccaace33213e5b85b9662e261d673a4c3585ab)))
(br 94
(k 9 15 0x1d23756906099e37539030d693547696a1828a831623cf35a48a8b518b2de5f46ea726982c69c99616a618b48b18b4b0e658748b8ad2163654b5ab2619aa1b15a41316c4c30bd916b586496a4e56333c564b48c3272699e236219e608d30d4889272698cb61c53861d890698d561d611874e4b51893b4e515d09b23c3048a88aad26a8304ae9aa4e8448c113234cb515927e34c34cc127263824d69166182312c1aba1826586496961c5bcae89334c61c5a4c11a631cc33ac13a7581864799e6085acb1ad218231218260d594fcb1aba152304c331ce902a5636a46558912218212263ab21822b24fc565632fa63a7276858d7d31a584b198732c69a722a433c69ae218d16ab89390c330eb09d234a6485a86582cccf58c32cd35ac16ab8986b48274d2986196694ed0cb1a6b582d665ac634d8d564f10b78ff0d4aba6a8cb18331c0892455d34c74470da9635890e8ac62ee68cc3afa126c4858da930e598d34e42d42cd6b1830e90fab58916a43a44c8d1a723e4a558431c31c698cb634635630e19663ac24cc716f32c69aba29c624bb9633b5593959d034c8f6a468c1a6c3b1a16a3cc9d31c374910c32a43cc618d51226086a4933945dcb79a6ae8be85c9d61a672a2ac48728b79a61fe6e8c68304ed32c6b4608d33ac728619babea721ca38662c61c34ec5aba1ca5ab62166c6b1231ad4ada0c73a4698658c31a6548c48c90c70d5574e92d42a42d4f16341aa5b55d3048aae20d31ba9c8c696a0c73a42d4749aa32c30cd33c434d1506a92632cc382ed8734ce5585ab)
(k 9 16 0x11531a664d51820e12d49c8f10dd43cc30c32ec30c768bb0cc9e260860a720b322c618b5171332548bb0459e26085aa72b18769a32fa7299e1823324e4b8995322788758f3574574e5060b825c49c8b8989176ae9422ba1913c472872aba59ba631a2fa3b4c3a725b430d992ba30e6357159c1dacc99530e3943324e4f1036a720993c460b322d4ed5f4665892e2988c68b899930a789390b70b5916394cf0e52d40f143d99061b3230e72b1a3625ad69354608b58b710e698584c39ca7085a9e65981b4ca86097b3b45ecb4b0e5ac5a4b53c45b4e54c43324e4f11255a42d26ccf1386c38699cab3b1e0eb2ba2ba549921d6159274b198e13a5741664e98e18e0fa166ae8a7274d35a414ab18eb0ad34d393842cc548b49e65a8798564ae9d64e9822c221613242d611aa2dd871b131a1615ecb78c76256b1b33865bc355635642ee6256f05b98eac844870d59332508cc9326aaba728216b198e2d4ae9da34cb19875a49c88996a4d415a76969664665611355642d6c68b19594c42d6acad2c28cc8c115a3243245acc15a4c68b596ab8861d6116b564e5061b620c930d691691f413a2d57d2d6989952a4f1674cb))))))
(br 172
(br 181
(br 155
(k 9 15 0x1573bc7981b4c32e27487499d068cc31b5c119d1a733a59b0a06093a4fc09d284c316670b3a4a8b28e91ee5e85c58f0142579f261ba60f92c6618f767430ce96343e48d95e618b71763dc1863a45997edf8c782bd8f30c7c99e19e274f9674f9704af1652f42fc3e4a1254c30af2c62045e96e19e5d86f47bb1e65c33c594f30c130dc12cd6f0af2c67fb4a6c8768384a10912ae3bcaf0d52f46dd6517f0bf27edf8cf0e13bd81067581244e931c7b8186abaca2ae13f31c99b3a6a8675333bc55cdd16610b186c08509bf30213aceb1233abf9d260833a15e63b7a33ab19861827485b84e93f31c304c33cc30c7f97616565cdf9b716569cb33655d018e99b3619ee186cb22ce86f4d959442c9982cccf3645dcc717713f0d95bd8331eb2b4a0c195611667b7e36413f2dec198e2cab196e2ee33c6cb26166e1b0255c42c2eca11560c76046c9660cf3e433c578679b2bb86786794285899913166132244553226ab3ac69ca37a31e5986186199e3658d0d919ec083365dc5997a15e648c133c6182bc4684697ac6819ec995e639573542cc29c5999e0c7284c33659d13517a3942f4b8b0219e2cc22cc369c30da50cf186186604c70b3365bd3a4f1)
(br 180
(k 9 17 0xc919e1721666c93f3cc2ca698c11b25e84e8364956242759d3846e86c8ce93a304e90bd1c13bc7b93f3225fcf90bf55cc283a59d1ee5e93a15e2fe5b867cd333c66c9f91e13a5f8b89d210a19e699666c82244ab3a3d26147caca1deab9821ee304614af0d324a3e47bb7a063cf30d3384af2747b8678ae9e660b3a18e2cccb1bf061afe37829c3e4c334c30c6f63c63c34ca715e31e5999e6c83e59d30a37ec88de8675bd6158f0c79e660aaee19aa16e30c5f83e4c319606f2ccf30c33a43e4bf2bc8a87495e70cf30cd95e618bf06a8dd2bcab0f34fc3a46c8bf2ccc70ab2ec0ef30ccf0559de6a8559e637431c5b8cf1e6748b330423c599ee13a06192a6c84897a30cef0d93cc3645e9f216e32ce1274384ad0f923c6593a1b24a8ad10a64b3a1962f43e4674b896e6c96610a23c0b723d9d3646585688f2f4599820e167430cc14c427416e4e9712bce934d6f07996e2fc61817a3859d274b289899609d3a4d931c5d9fe2c631e24433a5993a7082dcbf03e96e709b215a26c2bc930c32cc30cbb0c333c30cbf07d186699d28d82bcd51b233c2b4609960c133c2546fd8f1bf55cd51bf32c254d97a415e2165c99e3241922545685991a579aa33a65ae21e62ac698678679ee4689899636a674bd829c3eb3a7b8cb3546343dd9d3521ee5eda55dcbd0cb1b21d4c285ecbd15e32c8b30cf1)
(br 210
(k 9 17 0xc7b1218f364f933cb30cf42c31c6e87c99e0af5bc8e87cb1e6c9e616f3044543a4c12bcc78579e21fe1821824a9635bc18233b1e37e2c2c784aade579b2618634ce95733c30cd916732c196788af1ca30469cd92e41b2618936fcc133e6749f9a731c3641e2c78c10b28af6fcc79b2bd8b3b1a27eceac20bb0e92bccf9868d82c6b08c4ade2167899e31c1366c86c91d31c659fe23a42c31cc11f27987882bcf131c8a8ce95d15d254574e93823e463c56d1b59cd90bd84a9b22f465ade2deab8b795e19ecf88d96363cc130dc320c19e3046fc60b6a1e6cf833d9f70c9f98e05798e3641727498261831cc333c89867420caf3647b83a4c7172609e6b78ce87987995e30cd91ca7f830c9309322667a3616733a658508b908d30420cbd33c32c679b21ca4fc578c131c22c578cb30cf166c634167374c16043846e9ee22a5d86e8ed181384c716518232d5d0c119630c5e9e20cf63c2dec49960b3b123db0215e33a3bc382ceade658599132864cd8f113605770cf3e41de2bd8316f44c59831d8332650d7b182b29ca5587485582b4ab236b39615ed6512231c7b0ad284c75945997a16f284cb2ae172c083d9d22de7c9ca0cb394c093a30231c2cebdaca55cc107b19e15a2f4c30cb42cf111b2de15e2de46c5c92a37a46c9d19d58cc30b314e30ccf0bb1867f9b25f816e659ca19eab8bd19d5945dd81074b02594c11bf19e6c85e82acbd19ebb8498af42c6145e986788cf8c705e8e567c68cbb98ec087c98136423442c42d8f3942ce6c9f2c6ac212a27411a4a9e25745e8bb96519e728619d28d8c89812ca1820b296e33ce51e6384ad19231a604bd068ca73e47286792a0950d65388f63cd902bcab234619e20812f4648c10cfb125dc30cc12755d6742f4674d90bd2ca558428254f93645e99e5983947884c9b21b260b3a56ce95bcd3)
(k 9 16 0x1ca0e5262b797b19d2cccb1330af5ed8f0d30dd1e2508b3060a6ace8598d32ca33a595c11b519d5850b395810c316613a1422cc6d0b32547284ab3ac0943364354488265b91a62cc58cc33e434cb1ae213a264e56745c4354e550cd919d0e5364cb0699b2ab859870ce56758105698e172678ab9aa0bf2843959d0e54c4cb0951666c9e2c685086aa62266c78509b21d319ee1aae1caa1850b028a8cf9571810d19b2b78c096569c382ab8d3b02e19422ca5986ca8630627ee18798c6a36bf8df9fe1fecf86c9c11bf70c3126c8364c778c16663b7edeade0d9354b2b4eceaba26631ecf86c8674d963d6f0658f319e30caf1713657b0ef1a60bd33c186b79ba508594bd1c10c16144a9426c8f119319317b44ca13942366782549d1ee6c8639c2095364d30f393a42ce50872161ca508ad0c72f46485e9b278b3a182063982de8d95c446cbd0639823659d08d982c28498d3394e96041e65e8ce94e1ee33c65b1e2862645bcb734c0e95bc7f8bf2bc3e431d672de698b3a366183fc5589d0cb6ec34d4322c32c2dc7fb3a33a50869a86538479a65bcb70d32bc778ff1962362ac3fca733d8f0ab2de46c7f932069b866aa167286986998632c234cf08b02357122caf18e254d51b2196326284b3bc222c33ac79ee12634d1b2f41326598f394f16341ca74874b0a08b0f14c58d302142639961a6604bd0285bd5ec32299ade0af70cb7874a3619678b1a1d25bd8163c30257853ade31e34c8d96f2dc1f446d8f0a734ccf05095e619b23262de18e5bcc13cc142236c795e61aae8a8618df8c155c6fc6c8cf0e131c34ce50f33059d1650e96046c861981266594c769c30c30d911a3322798d30c31e62ae72434cd931a15613a618d370dbb05798e1066c87495734c31cc33259d19d382b2ade1812742ce2665b9e630cd91ca7f855cc69a61a61da6089d30d1b5759b))))
(br 118
(k 9 17 0x15a23617ab182ae63da5079214ad664cb19e1a512a568cf1422c627e4f97ace86781d25c99d57433aae97a6392213e13e0c35bd9d32c5e81b46484299e4f85ecbb8bd99e4fb4aab8306649d616760cc716f5ec31d6317b50c5dc1915bd3733c3369ba16ab863830d6f04f90a63aae18e336336bb863b066797ace85585dd1b15650996ae98218617a1771bf675a559c2b4ce8bd284cb19d1922e4cf0639ba2163ccd29c32364f8b903f93e5585eade2fca132c28c6189b19b1168d89a97213e558c733c59c1e2508638d2678d609306913e5e8d7aca2ee66d5733c8f11b17211608b2e57b11b2f65e89f33c214c73a4c105945c89f33c17a37a3619e5598206189f3045591b33cbb0c103797a478694dd2bab38ae9a52c67498e3c4916042e410a5e818269430c6d2f4e9604ab98e1673ac26e6198217a34a64d6531cdd16317b05195a6386648518e60aca1723c42e49b9762ee63aae2de5f458cf103494658c1b4244c11166198e137244bb070ca32f6378788b68d97a6786956705dd1b05faeeb1ace2fa9897a0bb2625c8305671b5990e1b36ae9969c87f8c08ae8935943262b56530258cff31c2dec08b79811432dec7b1255c2ba6049103c93631c5d95a2ac2acc11b91362aca1594cf0b195733c284bd9572ec5b86795617a3027f8cf0bd2acc75dc2fc66ccf0cea6613321d6f17759cc79566585fc932ae2ca478cb42ce5)
(br 146
(k 9 15 0xd297a6791e0835dceb0b797a1992de6987f98e0b763cf735416f63cd319679858d770cf17719b5bc63c6cd572c66786ab062ac8f3bcc10cb05eaee608bb859d9d274c93ad6907b814259d1b3ac59c8513a6597a0f3274569a60bb9226786949514a2ca604614a51b4c70a532c2ee618cb11a2e45285c8bb98e4a9d619e2161b45dca531caf0ad34ce104faee04684dd572c65bcbd33c8f3bcc14e43046983ccb19225ecd50c198275831c913843ac5dcc18eb3042f4d30eb0c18c33acc132434c578cb9770af58cef0c13dcd50910912bce16746147083247798635470aee38685aae1a62c632c699823858157413e2f55b0cd902b78c1023c813dc266409d631c58cc18f718130426e758f76ccb30a32c6266758c08f72ccbd5dc336bb9f217259c3041e59d5bc59cccac212a1821e432e4a93a1b48f0cc93a5849f06d157274c094a17e5eaee053ad23789b26e2c635463cb18d509bb3a55c9d665770bb1630a711ecb9a71bd6f16335e35eb3ac27c82847c8fa2c21a55858f1a331e5858108f32ebb92a2c62c6c1aba7098612628c2b64d84dac61366997a27c2f4c8852aee598d28528da14ac2863d6f2c659c2c6618af146bb92a19d58d5d38428c5784ab4a34ab1857abac18ab8c9957332bb82545087d10a518b308f34c5dade182244b7ad2051a6e355771775bc65d8f58cf933c0c191e302675994dd9f06cc4ea6e47b5e266c78af1770f71a6678cf99b27c326bb8e1b06578266efb32c7ace18359c59d5d5fc60c34c67b360f20fae199763c67469b3a65c65d8f66c6758323c204cb05292a34a4797233663d671af31e0fecd8670813dc18f254c316e4e8c784ab065794233264c605af0deb06e1966b78508d283f81bcc3254a11af2cd6f0950d7b02d999b59d7b3ccd9)
(br 153
(br 127
(k 8 17 0x17a1d22d2244156bb9631e4e11392f422c2ee6e89c9d25795b1991d22f5391c2624ce9935dc2f4ccade4e8d787498638563604c70bb874986c08d53c40ab2bd6f30658c18e5785d9aabb9ca04b8bd354c315e2ed8f04dd9d33217ec98638c31932bd9704dd9d68cbb5dcb681d1675995dd7119b32e2ed8f1710c9869cc8976ccb3abbb060c49423a42546944a9af6645eb3abbb02336186d78bf0c719930c5f85e8c36745b93a32e07b66c675af3cc284c32bc16e579761762dce55bc2fc1d212a2fcd7b3abb97617128418e50b3a2dcc358cd9)
(br 133
(k 6 13 0xb18728c118e5081c2ceac617d63ce504e4d363c1a6ce9c2312294c73322dc6a8c1176ce9ca1a6c0aee5785f8698529ca18e5faee1cac78c7ac66581aa7885c9ca478c70d51c22da176bb8cb394af0f127d57)
(br 121
(k 8 13 0x35415cd366d572f60ce9a617a6c8c086997a61aee1862ee69ace47836426ece86cb0255cc30d92ae6a870d6718233a2ad7732d9f27c13eab8c49573362cec18c1b0215632455cd519931d770d55ec3246e8d55f5af2bc5dcb489b8f11aade84fa6e2dc25cd519213e5c9b21b265b320be9426a8bba6e1aa4dcd91de2ce659821967b850c2f4beaee4795734c63435459cd35f4354ab1672fa55dc3069a720cb13eb3a2a09b354c104789519b27cd5365992bd8f0c106749d31c6042845e986609d216e3acdd19d1ba18f2acc12bc28463c2ba50982578274bd3c455cd398e6a8478c70a309523c9d0c7063b3a4e94e1860de30cbb98e608c78674f96642759b1825b8675770d7aee70d8316e336664376cdb7ac795e6c8c786a9566583057d0bd1aace87cb2233ad1823c5eb3abb82bd5733a12a20423cf916e6c84799d2f59b34d6f)
(k 9 15 0x1ed3713a3dc31c14a638bf394af0af0f73758105f59f2dece9a61a61a6788c115e1430892f4d33945db1e1e2394d38788b784ca1e2bce564c21e5f42fcb7b4a14a5781fd0f2cce518215e6985bda518e34ce167418e70b0215e27c2bd7b10f13ec9b1e658878eb0cb01ecb31a67283c9961a674b3a19d32c4dc44d9d364bf0ab1a60ab1cace9964dcaf09d1ee34c6c8e10cc9a67486995ec0aee1aa13731c5d9b20e51a30a564db932c33ad38c19b968cbd09b8bf306ce832d9d64cd95dc68cdd8708c19d2ce9a76041c214275b0215e1ca759b21a5674d366d6f0e504fb361aa394ab3dc2ac3645a4d52fa479a63121563a6cdb3ab7937306c796e3121af1d26086ea72508b3887b2e336695393643746c8e11d258da71991422f421ed3ac6dc831274b0257843d8115e6582ba5098e1633e43e46959b0f958d6f09d31cd90b1ad22c6ae8c13541b2304a119618e5e9d614218e6082ccd517a6c9d20de9b2b89351a51691b24e49d1a65e8878bf32cf16741992847c8d7afa33a6056f66c5f427c364f9665b307c95eb1aae0d35bc9b8272478bd3057d0ce97a2bd6f34c659de15e16934c9d0bd304d50274af4e48a8c13742bc22a5793a708695771a533ac8847ad26946f5bc35e5a5773541aa5dd9d16719d5dc9519d5c4e117b26c6e86a8bd3a4d902ac23cc113e2c6c2942097156c29960ce94250c8b0a125d7103393a13e4583492e304bd3546f459c6750f58c675993642fa24d5717d2ce5e8d934cf163c0a11d2609922c670843d393740c131ce91ba13a454e12bc34e6e86ab3a5e81e2cc8bd354354af0c137470b1e31e25425473d8f27413ab395d0cc93abb85f9995bc0fa5989d09d5745dcf9177255bd6745bc0deb7b3a6645dd370b7b3a6395e0379775bc70d8f21e2ee5f8f96746753958c604748c709d3745dcf9304d960cc3))))
(br 174
(br 171
(k 7 14 0x6745098619e186ccb5ed18f316f0bfa6e17f284b3b320af0af34c872eeb79e61720d9284f31d2b783a4c34dcaf1816648d82f46a8d9254649a61a67281429b9e634c23cc086456f4dc8b304cf66c1d21c3384c71ca0af354d366d0b)
(k 9 16 0x7f87f9711af58c3a4c160c35ecd90b0c132e1d667c6fcd90749d667ca168d773065ec0c1645a71a70bf16e33ce95dc3a4ff216b180c146d836bcccacec08cb0799aa07588795e61aee14213abb9e69b867833ca1196e9b2e6187fb861ca1ca67a262d23dc9d0d3244bd07588b284c10a11826584a98e33ca70a113a618539a920417cbd16e6c9e6b7831c758d31827987f867865ade79b86b383cc31c5e8e99b26fcbb18e394798eb0c733ca10bb37ecfaee9b844c285911fecd86a8ff34e618d786a8458a12f42dc4a9b23059b3cc095365a50b75a5775bda30f350c1e63a4c70c93ac7287f86a9e66c8c09bd0d78e131c75a361ca33c6c8e10c31e66ab861d63fc365d169437e6cb32b3830dcf332bb8cc875acea183246f5c3182638e50c70b73ac31cbb07593a6183acc32cc28c648d7966678ea96716e70cf336419b3ccd92363ac66ce50c330417630c7591218660b4a34a6397ab7b061b22bc2bc354d917e1aa748ef21e61831cb312e2fc878c32dc2f431cd51ca364ff0d39af5bc2de70b0616626e5d84c97e32cff1cb35e396d28d7b06678608d79aa15e70870870b5e6c986bb860cd542d636741e618e509431326e85e9a61de3acb91921320b198e44cc707d60cbd9563aca117b2e42160f26784896e18e5f8c32845c92a9c9c20c33063cc6bd6331c698bb35466c5e81246a9c234c7986997a3ac91192ce8c197b1af30634ebd8bd9836945ed9b5dc60c7f9d61a71a5675832ee099694cc99b59c44c698b35bc644d38675831fed78c1b4ab1859da55ecc739469c1635dc69d7b65cca9854e432e644c2b4e5fcd51a5322c183cd9b2fe60cbdb1234a644bf9671bd382bb84fcff079a7e34a72ade08d6959960c644cc8d49d15dc7fac6ce9b22de0eb16f34d771892fe33abb875ace2cebd9e6cd8cda860b75dc61ac617231ccc8bd9aa10b166638d939430c679de3325bc1bcb73ad8330565))
(br 97
(br 202
(k 8 12 0x31ecc8235992f6ea8c1ade59cb8b5e2ae50cb3b36c68cc9bd0b89833a47cb1ab1860d8d2f61992556f0bd19d2c24ab024e87c8c092a132cc8e916f2c62dec7ac2d28748ab9bd171634d519915a648648cc9aa4e831eb8942274275853642746355b181196ab8c688db4eb78c08c7a36bd86358f58c236ad9632f6d297a7882b4679e20f113a5e9a61632f4e90f330a34a43c4e97a09d336b79f258cd90284c72743364e9b270a720ab2e255d9b3062de6f46991b3325ed8f0be97aa18c0ab63021af2f4749850e95c58f58d15)
(k 9 16 0x1573242fa5bc5d2f4658c095733a32ce11ba15e2ec5e85795731cd50d50bb93a5e82625396f3ccbbaae13a658354ef16f23c74b1e0d297a04998e5e8da0bd1371d45088b31c6d184ad3a426e274a137414211e74ade5fc4f9d60cf15e3a8e906997a3a57d3bd8130417d2de4e8b915a7783e55716f2f4c104e94231cdd181181284eb0459631b4a12ae2f4c715e0ea24c604dd3042ec5789334ce904e95718512ac098e18f2bcab96f34ce106e8e1284cb4e40649d2b78b0ac6c08699c3060adecf8b7b1a15e146778b89d2b196963c33cb79b337e0a15bc5daee2de35430a6a8dd1d2608bb63d5745433c634b4833ca36745c4c72bc22c8d851ac65a46984e8bb9633065bda50a12c6c6b3a5e83aca12626585c8c115a172304e919d1a60b18da3057d3a4bd0608af3a41d25e8c133ca16045dc18e29d772842858f0b194206597a5eca128c284af33d573c43e4664354f90ab96f1367c93ace8d48bb8cd8de8b793abb98367455c34d6f63cf92c6478b88b88ad93e1b45bcb197a17ac7b52748ab84e82553730a1a53a4ceb32c097b19b19e2fd575dc26e3a5812f6b88578d29823324e86646748db1acd8ce8e98aa13270b22099675a504cb3a3546946798234a6049d6bc955bc5c44a8255370956bc5faee1aa6758f58c2aebd86081ccc79aac68c8a72182d284e9c3176ceade33ab19f250867c5d8b487cac6679975dcb68b19695c467cc699960c2bd7b50cd9))
(k 6 9 0x384678d31813cd911fedeaaedd99d286cd833d57694d90e116f19d3fc6758336455cc790b5ec364ceb024e8ab86ab1e2ae2f6a19e68a819eabaf60cf4c56f033cdeb36272c1ade60460557674f1)))))))
(br 181
(br 171
(k 9 17 0x394724f15b43958d17d0c7236d2823da50d32bc694cf42c0af5f4639e60e95f4c34541f2df8e50c5b4ac796d3640e1704b3afac68508de8ce8af70c2bc1c2618619d2678679a68db7e0f7ba66fc50ba6d8b2e37ecda6e6945f86f4a170cc30ceb7e6980c91b2ce9976f59b0e934cf35bc1a66799f62c1e6cd867b86b3abac4870cc78c78be9d21d27895e0d93842bcbe9d2b7868c479c23a468caf31e9b8236df84aade6c8549e25f98631e1e2619962fa778bb83259d2bc3058f0f115e1b2b784597d3a467cbb98f3bcc334c15e648cb0579373a437e614e95bcc70af3364dcd90ef1e2316c7831ce919d5f56f34cf31932c617d24a59cc30619e2186638d2a36df8c7872906858694c79862fc5f483625c316506cb6656db913131617d5dd9d2ce6485486cb4ac48e91a5182644b934c3043057d08b1e6b798b1ca2fa2de478c897d3c42ba749722de67d8b34c33a3a4d346d9b0bd8bb2361e23a4af0bd9d24598664cb186188b1b279a6e67b0218e1f237ed183058f5bc3643a4af0af2fa3e5c317d3bc830f9022cef1d263b7a0f92bc22cef3043a447a36cd87886ca365f98618b1e24a86a8bd18b192c7862d8f3a45f4c79c23c48f0e916f31e4587787796f302cea4a14e3545bc9d1727c85bc77b82be9866986a8b78d90be98f2de779a6ce8e18d32bc34c3c4be96f0d56f4af1bd19215e4e98e7481bc3e58f34d8b3cc1c33cc4c4748f130caf1910c71e25f48330422cbf0bf3468d82fc4a8b524422c7c9723d463c9b0df96f19d63c9106a94e2bc3c4bd16a16a639ea358458648bd11616a4a9ea1723c47ab2616a7087aafa1223845c9f2478ce8c90d91922f4f50a91127881aace92a708538a91727c8fa0e08fade95d1c27486a87aade3227882556f1aa62c3d4c122d3134c386c7892b162fc2bce19f25f56333d69)
(br 161
(k 8 14 0x3126987f986ae834d5d64419eb1ae207c98933cd305c56f34d870f930d6117130e1aac886985bb0e5c5616e469c5d9871710ef27eb49a63361b23bc364e1352798ef1c216e384d93547fad21e634a70c635875bc34c62caf2ac61c1c2c68de9e6dd8779926a86c9fec4aba1a612a5c4ae9aa1de3c4648d50d30d36a46483e5a9355692f45742ccd33840d3695891f2728798b199e30c394468d50e55dc694f919f30cd30f9186c39b2b0b3a1875c402e5a55bcd36242ac312364d534d9b5742ac6e8d917619758c608ab33c2ee6786480cf6858b6fcd48b796e6aaba69ad27a830cc6ae20c33c4728c10c6844b6269b0e1b14542ac61b1a1e2d28c38d89627295e1a520c3e41c92dce56443e4e98b88f930d8734cd95858f02cd6f18934cae8d937a5ece501a6d4ac22e4e5161172608b785bd8934cd96940f53746fc9f8ef19d32eb79aa608d91771895bc65cb79b716f6fd8b1975f4d35a565)
(br 173
(k 9 22 0xf15c4679ea7041ea1864dcb8aba644a10c69425a5b936461c5a4db9a516961dc15946dcc386799f24c274be96f1923c4d30be8f11926984c84c9a67283c4649a67b97a1863fc3fcb796e6c8728d927e33c4cc6c86c9867f8d2995372b782669bb7e70c3fd872dec48384b2a4a3047289f96f09961c6959f6a40f76e476a4a304a9070a66336728d938667d8904e9b2304c9704a16040f526470cbd34c6784c90b0995dce50be952152639c20b79a623c7896a17d34c788b791e284c73244fc186122558cf3d4638e134c30ca10d332d5d0c31968ab862de37e30c61cb79a668dc36045fc34d6f0d56f4c38aeb4a1c22de698c76046943fd5d3953311b2de17a3d431d81142e1b3ec48d08574699ea1a63d4ef0f5354384695a91a5604e56247c9916340b7176b78ff57433c658d313724c2ecff6043e41927898705f9c29bb02619b21e205a9ea78830cf1365bd1371928a81766ca6e1a621660b865f5811c30cb19e548619921ee6c8cd8d934d5d5c40ff36470b4a5743fd8d0c7072aba678729de1de61833ed4b4a6997a1ca1ca34d891b21de64b020d963434c6b4d91c2c08c08619b2ae8624b5394bf1871a665ac22363dc60865832d333d431d130cb30cd50498f52d45b8bf0f52a42367a98e13a659c21610678875bc649612fa5e9de1862f4f11c21560244d51f23795633c5bc6396e4a82b86f19e1de33d7d26cf505f4f52d460aca10e0c72ac54ade659a6034d9f26ccf0cf32c6945b8649865f8619fe6cad2ce83658118170c7886c8789867f87fb362ca604618d91e22ca15630c30dc3604ff69463439430e6c9fe3be70cf1605b9099b0e26670da51b91c36058d5f467c365935c56718d1a95744756904ccbb31c678548f116a236182478cd9166388d85a9825e98634c2d467da53365f433d370bf1dec38789615fc9360426c24cbb0c331c60c6196e16f2dc604990b71bc499a62d2604cf364e9)
(br 174
(br 192
(k 9 17 0x33a62c509921c36b4e98c5acad48d38e18c36b434d6536434e6c8ff0364b29767fb0642c67cc30d3986186df8618af42c624ff70d870bd099189152c59ba2e46fc284639ba6485a82d4af30c2acf70c316646c68d7713a236df96327e639c20cf132598b93946246fccf1893cc1e6df9a75dc6245796318261cc336416a618e50b737e24c798dd986638ce9a33426087244559d3521c2c5b5a3523a62dda30c11b2dfb122ee6fda173442c798c310b1a737e61942e1861b0e74a6e24a28418e7988d98634ce90d398e26e6c91b06ca667fb3a1a6c5b4270c998d313232470cd911e37e5fc99867b86508d38e1b7ec58d092567c37adf85cbba2e2e18bdb42748e99dd2cad8b521b11721a34dce922c7f8f9b160f369d7b0648e92bc374c59821826c8384ab3dd330ab0c715e798c370c18e6191346c3a4324c723669b92266085b3e698798cf70c6f4cfa66c586fccf0cf1866c8c59ba0af30c799d29b8698679868db12cd8df8192c4b7ece8649893a45fc3746fce12ac66cb70e109317a2dc23cc934d0b0c49a6678d4acac58384c71860c3384d30c93a467a360cb274548599722f4648dd0618b52bce909d27e6c9873fd69)
(br 178
(k 7 12 0x34db704dd97336e984c850b36e08d2aced884dcc71ca3041869b99b5bd7b1b13220d362da50f34dcc38799fe6c8698674b53846e86f4b33ca3842acc70b75dcd306c9c26186fdbd3cd9d19d32e0f36759b6a56f0b33fc0c118e559e62fc5fcdf8f5254d9674365a905bcb56759b05cb36608dfb42de9a60d962460b4a1c244d8762d69)
(br 122
(k 9 13 0xe4831c578d366cd919b2e41a6859521a6364c103798e18b2542dcbb15e1e65085b9666c8c59726a846dd70c897f284d186c93362d370cfb165bc19ecf97f1335bd9134c1a6cf91367ccb8deade4786794259c62dc766c21cb7b166fcbf9a60ab31ca10704c7644b32cee184e8d319219e34c5ecd53045796f191354d319e31c34d1b24413a46cc71ee32c2745bd9b34ca9067b8613a3545b9a61e69b84e9fe6cb3a0e19a6304ab1260d35bcb70b33fd8762465cbf8558b316e27e2de5b8c4afe1562dcaf34d8b1910d52ee67c22dbd1ee34260b16678cb98b3fc36462cd518b12542c6a4d52ee69834d6f2dc8f0678ff0cf34d890d32dc37a7d5a1355c70bd1821a62bc4e8c11926a85ed6f2fe33e7257716f386c3b5a16a17f6b4c71ad1ad5dcd338430434c5585b9b26aae215232c5b8cf01bcbd2740ba4e96a698c90d330416e6084ccc109d2fe69912324322698bb16e489aa19e1e692834d6f2dc2dcff3658967569)
(k 9 17 0x26e30e618658f70c71aa61ae216333c5c4b49250c906096ed2893624df9a63fd8b0d30d3624b88ff1371a66789b9632d22e2c38de8c1624b0986748d48d506096a3865086195274870da90c31f4d91bd3867086c8e16443841b234dbd3a41a6e18d0af637e36469d7b2fedeb52cd861d9517632a638f70d299e7286949134c2d4728a908915269b5219234a324508394e12cd6f18e3fccb0ef1370cf1a63cdc333ed4850996608678d35bc4e8c70c73fce50e53bc6483e8638c96a4ca8729226a82fc634cf186152698de26ebb8bbb4616a13a54872932639c213a26e6a9d2578cd9870de9e69b81ee9b8d36f46f5c3046b7ad285b8c361c7d0e517b3cc9132a1910c3ade618c396edd86399218ed282bcc34dc0a14dcc398616e6993a3fce1365890e50b530e748d48e51aa6082fc638d32643a4b5384694694e90749aac397a187394609960f31de5e867869b521a56a4993942442f4c13a46582644495e70b1216a65431c5a9c2648d2861b0e30e352d292216e30ed497105b966c49c2654d95841eed486a4d53041a633c619521a90fa6a93a16e5a8469827481a6778fa3a4c90c72360ff31dc334609513a63a661aa584748b734ce10f71711225b8598913cc1a63545a85993a5b9c20fa186354e106a9c2d6862cb35c5a90f33fcd90d50d3352324ef0f33641f4e92f40bb956778559c21666782cce12dc79ade30e1c259ac23fccb5a59d))))
(k 7 11 0x2c62cc304638d53cc302558728b52dc18e72a16698216394394b134c2542fce53858124c16a748579a632a6ab3a1a634a729670c09ca5982fd810f331ce90c49325a442cc91f21e6748b49aace97a0831814dcf317e2ec2bcd68e535461d7111a5b8709f269864cd98c098f3cd8905c8e12dcd52cc61cff3640d36b4608d90799665eb020bf156c98d48c3ace674d339565)))))
(br 142
(k 9 17 0xff0b52d4d9aee1c2858659fe60c5f460986ad81c2678ff2d5630b50e15f5572a40f33d57d34c6184797a1e6608c71965a85b9ba4c852c55d7715b5f42ae2aebe84aac2478b31af59d952d416f34cb387f9d65a82f4b5585873242faad9d2c085f455d8109517ab08c78a95c4b505bab65844f98361c6042fa2845eb02ad8578b93126645eac25c4c345424aa59871630674ff58d771251fe1fe1fe5a88d93730d8356c63d5760456cca833c2f459a6ed98b731e3fd810c2b02286c78b71fed8aca0c332a61d650b39575dcb2b02cc8193605c133aadb222c631e1772dc604ff56c3fd4b0284ff58cc368c16a3fd5b0c7986b1b2a186c38b294eb89b219b085b3ad18354ff5f43fd830759fea58c1ac2312ab96a2fa336ab83e4d960c60c1f260aae2b66caca5bc60d6718718f6c563157584c30799a619e3acc1ab61822fa60d5b16a6a88d8c91e656cd90c919d56c56c759820f352cd95946ccc197731e2ee6cac631eb08778c79b242c31c3bccf5f43647c8ef1d6bb83558f30d5749569)
(br 154
(br 171
(k 8 12 0xd31c2304356b0a2a1dacc8b09990c9604f106399962433a43dc9312142ccb020e4b5e675811d2be8b79ab1a30879d6c4b3a3e46bd9917d3a5615dc304c48cc8b1312152346494b930d810c11990b9304f11ca1725aac215e0f2788c11d223cc1050b32788c70f12bcc30c114b60465b2616a16aca8b0aba69aee6786396d13330431c62cd357423c264f5078b3a578ae9ba1e2678659da395810654c33c472ac285838665c6fc6fcd332eb7abac48c4850adec8827428597575991155f40e9454c3074a2aca81a6c48e96fd5d15d665610c48cb0af1a66e93219e182698609da5c819e608af0c334dbf1956cc30d7d15d050b7eb788766c3c434cc363cc9604f3)
(k 9 14 0xcab06306336c5866ce1b167ab12167374748cf1e660d7b05ec7f987625676040af4dd9d1ea1a34dc9b99e3a4648d367459ccb18b35e4ddab6243466acff19266c3759930e1c244c394a10e51c2ce85098635659a6ec08c19a30e51a62bc70857992ce8d79376ac65ac2bb8bb85eae230634e22632dbf16e18e509e63fc24a5e86594261b121c20ef3245dc2659b34c33cc10913b419e5e9bd0ff744e5624654bd9863cd893362c231264b060c966d7117a748728916659d034d772a415616e69aee1a632c649e63fc244cf624f55bc1ca7f8678d30ff2fa72b3a1ca4540995dc648e9674c1abab0834d5d5c46e42bac48e1161054b12b78f11155f4575711776647d6746e4b8ace658698c118919e1c233c624cc9a6ce967574f556c3d44c4cb0c58b30993c42e4b5192798d38c5b12c18d898b0e5624ff6046747f87fae20f15c4cf56c33c312999256041dab88c086053330589067b02be9e60f161c395893fd670c9079b523244959966c1d20e95fcc597279863b060e931cff5c433ac59a70cf6644dc67855864b3accb023027faee0c70d32ad770e9192798639960cf1963249b867b4ebb8698c91373043746993a0c733c6997279b0219e196639fe1e60c13cd8b0c169cc18678c59a6305771fe7a8374658d33ccbb9836ad895754b))
(br 178
(br 174
(br 127
(k 8 12 0x6442cce11965a8489aa3742d258c911aa324306708852e460c4e4c0ace1e65a58b0e12cc2e4c306bd392cd632d4c7059da9091624b49ba3245c4b48b4a363e99222448846cc92e47096a7582d5630b506396ad8b060b33069c972166355990d28c760c60cb3624e505dcb52ec34a325bf0f51d65bb061b11a94e42dd836bc1c25a8254f52c6c1b3a312c594616e5dc312c5ade52c2ded594b1a962c4fcb70b760d9d3cc2ec2bc6259b3cd670bb96f6ac1e4b3b062cec396330c2ce29c6787596e28c61b0616e28d8b50cd9)
(k 9 16 0x1b2b794316f1990b8972b7b5e1a6558c5a6e0d90d92e4365955bc59d990b79b29bb36798758b38c397262c30423ccd9e6b79b23558303653960cc086bcc72e4e5059cd31bac58b49aa858cd98959cce99160cc393706956760cc3b32306c58664c48eb4fc33d4313f2cc5c4ccac630da716917b6250b08d8c726e5a5391132c6d499919d5c57775c1a4604ef06189f1a4eb16916f34e2646a85094e79863826cd53cc142639d6c184dd7f1aa85834cc733cf50508e131c618578950a71662f56f1890a127ee998e2de9b9813cc07d2dd710d55a461aee1e618960c6985787d2f67998e0fab799e6c82e5d91aa0fa354709b23040953cc9b9b242c27e354d960c9f9d6354858c319e0e2254f378460b121c216f60ca1b123125cb220b933c85977236236c182ac478b93cc6458319d5dd6f0f30ef1f4d55a431666d371893065cb025a99205a4c08c952d9b18b0c298134d9b286ab96319b316b3850d9b5eccf0e11726643048d8cc9725ec5c9ca18e708dd1d61c23acc34dc10b15663a26c5a721ea64844d8b5a5771770b721609cb5ebb98b30267ac650da718119b59c4dd772f61ba354244d362c648d78a5af63166055719b316b38c5a6e296d389baee609e6d08c89af30e362cc859dd96042866099d362336c0b521820e533d1311b50c0c93ac4896e182324c308d8c1324b50694b92dce505c97b30431c52d1b2447299ec1863863850a6e11a5c98279b121e658c50c674b385cb3262c87b0617231cf369446c5dc6758323c60d6708f0c759cf30679e6c588d98b50d9b03ace119e19e55b065dc33cf36bc32d874e4ed))
(k 9 17 0x2c25f4c79a632c384ed26433c3858f1ad5f47f823cc73b4b915b0790eb4fced14b61c34c186c39d607bb0e4a9c2b09920d350c192798be864aae77862c95011eab9a656ccf2f4b89ea2b675a4a286708c199d61d69076833cc78b3494d32e42dc698c31e60bd32c639da4c8bb90b0c3ace1565088f3b42d4a70ed30cc90d31ee3bc5b85f4c186846497d34d573d41576ccc191e7795b33c758cb8605a131e5f5570c1a86b7875875b022e5252b6619875a4c1057a863325f4a10c79a631ce117218e17f694d31d65e866c559c217a69847863cc292a70aae5a8698d2943186708ff2362fc619c232c6cc6bd8f34c1a6678c70c7384f50950c72f4f30e11fe34ceb2d59503fcb198e17d2d4d30c719b34cc338479834d573bc1c2619d60b51423059d2ce0da708b332c18e17d23cc10c118f2d4f555c18eab9c267a4a34a17730cc0b32186bd85f8619ba17667b062f6336b3b263322ec5a830c858f3664c706511e19ecc982ab82ae6798232c63ac611b33c2f47598616f2fa678b9156608678ab2ed433b41da618ad9ba2b669b0e9c855db307086cd373e4a18dea1eab96f143336b396363c3321a6b48c30e1605571e619963c605812d256cab926166408c7999584cf05c8c09665a54b2fe63cf36cc624b08a59e60fa2d4c33242b6cc86655b604b496e928b796319b6645844297118966cc93021892545855b6943368d8c18f36645fcc1ac2d98c09af0b79b3694ea9b11a5604cc8ab93f6bd6163d9516f18114e9f89fab6196b18ad96f2c6619fe0c099946c619772c25b81eac992619556cb0b0629633ac194e33a37a694c0ba6619633fcc7b0e6c8d48126639fe42c5eccf624604604b70eb049b026c9fe42d8717b0d298131d8332619ea1867aae2f6c3a7216226424ccf1421265c8bb17e09333cc101f57b33ccb08795624c5b8ff61c52cc394ecc82dc5d8658c755ced6c4e5))
(k 6 9 0x3257727e18e7a9826a8ed1a60c319e609d20b53841d25a9a630216a7486aaba1967698219e069b3ac0986332769e2ad89f8d399e0c16455d58c3c561)))))))
(br 165
(br 127
(br 142
(k 8 14 0xc18cb29c7980a7624c11b2312639e6688648c10609962ec3acb519ac382d4ba89098e334f30609e6658bb345610c11963cd590c70659261465386595e6c85c49309917d354b8ac62ee5f5730d52fac197615e1a26c99e19206f28cb989317667824cc189909958cbb0bb2bcd905db0608b47ca30be983275810991a760445ac6639d218319e29cd504994e1ea459a214eb2862c5792a31413a7497a152664ba8d518b624f52ca6386099633428660d432fe628d49d259c4795e2ca15e625ab1ab2746153f09d0c59265c8d1304c705f29c29c57857ace659b2798c08325812f430460d3f0c1a7e5d853b0e6c8604c532c2ec648cb0a760d733ad5d)
(br 144
(k 9 13 0x2f25f46ac6342ed7d60c61c18d32dab5e4f35841e2658eb1e6b68498604cb0930a933c304a70d114e354c76acf30d49893546a5632ec604eb5741260bd3aca329c5582bc5e9b23342acc93cc29c27cd932c3048b1b21de5a99e11628c538d93342c4608b90b92d43345e9b2798364bd0c998e5585599e7286c8c10c139428ccd32675af21732f2324ef0ef1e6c486846c579302799892c66c8609d6ae8b485d84f8ab0bb20d830ab5cc58c61d7332cef0bb36424c24c675791bf624bb3942f20ad24cb39961266783594e608498cf13e6c8bc87d08b182b684599a169214ad31cf3345650ab15e0e560c93189196d18274c133a6586cadae78cf0b29822bccd0ef1d6de8306deaca634d10ef58c2c65cc60cbd2ec498cf0cf16560c595732ace55e418229cd90cd3442ca5ccc13ac196306334af2c6ce9deae8605892ee3121a52ec5f4c99d6bbae61d61d65f5731773021823957331da70ef05097a758638c115e2ecd91aa1562bc2f4c29832f22ee5cd6d1a75f4bb3959d4cd59)
(k 9 16 0x1790c11331a3634b50e91c2bb9795a43956d0ba9791795a4cb05aaea5d85d4c705e8a15d4b69762eabeb062da196c383c44e97532c2ea7899ebc9e6af878878aea18e0f3354c14cc17731cab03559d2e6999767284e93f33230431c5e9ca76ab20cf1d63456d1791ab3b4c3ace604ac9792a4af5e5a92f2c0b560b53cc8b1590dd674bc93a13e19d3145c93a0e13d4bc89d2a59909d35a344c0b12638b98799521992f24e8c0b0e758758798eb5e4b532c0b993a7599633c6acd12ed5d01025c96a14e14ebc8b52a4cb0d117a1a22e4604ed05d93e5dce90b99d2c496a15f0bb3a5790bb3027684f8499da688d5981374a90dd1793b49d31d750999ba15631c3cc930ed2ecd119e1ba2f22b25dc793b45a8b3893344cb0264eb32c2da5e4cb1892f2b39da13e2e464d890ed5e462567344132624b3ada6e84f8b9a666fc19b64d9d37ebcab2c08558cc8e927c2f4799a237ec093e33c66cbb996bc8658674bfb7e4fab218105db7e688cb27c24d6762437e5dc32c32cbd34475af25646fcdd0bb1ba32cb3b123a469033c65adabc8888cb2cec48678cb5648d574c1181189152658c48cf2c45785cd750c096a09922c22d7513a769965c8768564d1b0261ccb2f41dab885aada56c3b4cf0cb564c10ed19e564c5032d6d2b25d432d733b40c532cb39753b58131c2ac49827d6d6041ea63ae2156ac8af1670b69751f58932cd13c42f434414224d792ba678ac96d2bac19332ac33caf15d2b26245758109b14e2f5790990731732da998a15e44ccc0834577142b9ab2558ce9833121626257309b172c08302348a15e4ab24cc708316a08d2d4930c1a2224c56c4cd6d0ad2bcb3b12352574126bcace5b5730935645ec5ab02688498b68bd302bc82eeb3af229c14ebbabab988885e5775cd3331cbb39535)))
(br 121
(br 154
(k 9 16 0x608688609724f8b38b56242e4344c76ec438b327c27cab1f20a962c2e5890b95f434c990c597d624c90d315e7c96ab69590ac93a0eb27c4e8f957c66d6d076abe60cb696abcb021574dc6046cd89099afe33ca919b5c58b19b5f45b5830768b55b5a70f92ce5e4c49592745f43b46897935a6387c9a6af8af8ac8acb4e2faaf9793062f22fec997d2ce57d9b27c19e55cb393ec485c89d3e4c15d40c96256d034cb95b4af84fafac3834d335c4ac82bce92da32c5b4cd9a62ce679590c71a6afaf28a8306c093e19255c9896766c2bc55cbf8af6fc66d5f0ed0cb34430eba9723a49f5c43b4ba8d109f2fe2bc67acec483a22cd71171664684e899b604a90599964c86ed810cf2cc19e42ae25c8d48af0f66485ccd12ae34c344bd09f32c578b98498af15765c2cd9309159dbf0c960ccf6256d0bf85c99e7685fc6246099e7693e2be1336749f345593c46744dcc5b5218b09d6a5812e47489b99d5641eec58cb5e418ec084e8c55e45a81bd444e931c32ceb1ee2bd9b1ec2e40cb5e59966cc18304a91d237ebc85cb52b891a1ba0dd342d48688d498e4c8678d11d65cb020c1152678b69a93457101a45c98e6a5713a46a42e48899d33c444d12e60c7345810eb18e65af226e33a5cda75649f08f02b96a32cef0872bc316688dd1964f827d870d35fc6082e474afecc87483498216a698459ab09316a698469825c87793a1a635631ce913a57b1617d62ccb9790d10c131d7f4ddbf03244f9d237437e639a218e67b16c1860d6d027cc713334d9f1113560c71a65a869952305811ea67b160c73046acc69a6bf827d7f32da76255d)
(br 142
(k 9 15 0x6fc334d105d4669a2d5abe18e15ec3b061966057d1b30a518724d5f09330ec18c0afa5a8af86c8ba8b98c3ace312c5a426897d6cc0b918e31249a42334d1685652b20b56245859918931cd90cf62cb095f14a26ed0b0219633d7d0c199a1613165f4b5595751615b4674cb9832ca32ed28c29370f71a61736bcaf6940fe6757f0bf9664f8af08f07f2ccce99ecc9b2ac85f46c97333a6a8cfb0a60d3f3145ddaf32e2fab3b66254334ab1771522b266b3acc8c1ac206cb064f84999e0cf24d650ce89534d5f0549a6beb16b4a4a3020c7605ab1610d9605830a90499326086fcaf8af85a91e7ab160b933d4302e5ab5c460499314d31a93325c455c31ca1182c48abad2332b99aa18e27cb98b995e18e315810af33c302498cf304e90b2ad266afa171171604cf2e60b299e5ed7130e1825c474b02095305896fc13e55d771a75cc810b69b260427c9f8cf5cd831672e21812ca624cf62c6643125c47b99ec5b362e66058324c1521a65c99e33427c1f4cf3a4286df8df9d257afad085dcab9d3386c289b97b2fa14e2bd5765c5dc4dd8534ec08b2b065b40e9605975fc69c4dc5fc67b4e2ad97067b4ed085397f1c32bc354cf60d735655d)
(br 146
(br 172
(k 8 13 0x678d51a734c34c5fd7d0c49a6ae8698ce98e2bc6745e8cb5a4d527469c5fcaf9a615a2fe69b320fa2be6993a0a734caf0bd3ad210bd97f173336cb93e33aaf9830cbae615ec19aa08f31c2ea63a223dccc865d9d2f2658cc87f6645581fc9d31d973063dc67ae61aa674af5dc32ecc8ba8f70d52bd77067aeec9877af6156c1aca6687b82bcd5674698bb8ce9ee668cf9850bbb3e65cafb4a185355690675a52f5812743dc57ada19e366c29651775b40c73346aaee33e4e8bb859b4ebfb3acc827c790f73544dcd38bf89f6649d17f34c1336bc5dd7f664af574d9)
(k 9 19 0xce93a0af31db518d18d27415e5c8668c931c2e4cf5759904e98e08f57411eae95e6cb1215e1b25c96960419275afa19a08f3355d19918b574d95e45a4758578cf3357506c9723342bcc75b468462cc198d5a431ab4b0a3163566396962463431c31d8b5758115d5f4bc8b4aea27e19e668f11691a74fcc75b417d604f11113340cd6958735a5b42cc53b1a1892da0f2d6966312638cf14ed59b2b0824cd5972684222325890d918e2d579342c58c49a13543557d18d3425f4316c6b6618d62c9518b1aa5f59d5a42da6c8d68cb1ad2f5ab07c93a5e46b5ab6056134d5f07585a9a6568d90af1b22e4bc82d4c9b161f21226c8b97343e5bd604ba85c8d55a4bd0f924262457d691b2c68638af0af17a698c585c90a0d3b024a8c0b0eae83164dda95759d2da172c69b21b21a617a6c972172364d10bd15e364d54843ac698e68c0abe33c57b16ae99d3325b4c69b218b172aead20cf2e431cd10af2f42da3e8c39726ca42498cd684604634d9179334335690b496a33415ec59b2ae82ac4dc9f334334d309133c4dc254cf365994440990f2639aa1726786cd970b50cb9261ab30e64c932d4af6fc2d4ce8448b9254cf07c96a5a42d2c5972af9a6be8be83c8bcb62ae8be98b5a4b08598598ab18ebc9610bd332b499a18e0aa19a62cef19e578599d62da2ce5c89f95f0932bc65ca71f43123e96d07d2d48f077334d348433c5088f13715e1a62bcc7574334bd1215b4d93242f411650897146cc8ab3b565))
(k 9 15 0xafb1a4f97702f5bd625850f15b42ae4f97f2be30a29c7baee1a6cfafa08b0bd3c5b966c5f56517317f0a15cd991736a40ab182c1aca5b42e57f32e2fe6581666a99eb9b4e2ae11165d7f19b5e465d7330619eb2afaae82ee6a9992bc32cef16d0cb3bcbc93e998669151870bcb3266b1a17f4ccbcaea37e0d34cd775a430432c67aee2e213e7699ab6829c4e97532c18ee98675d329c126638f132cd302f5753c4cf19a1aa1e26585389134c66b0e0b95b4788cc99a76abe0ba97a6098d19a182be8c49770d319e5e82f4cf27cf104f97963430abc98d0cb664f13b431abe8cf8cf3c433267867b1a33a1975dc60d9d664332888cb33ac699a76b9a17a23c658658f11aa19a7793e06ab06d78ccaee57a66aca622f20b30a506594abcb56366c0b1ab08d59791ab32c62d611a2b68678d316161c5aafa064b02685a71ab0d960434cc382f4930c716629cd96ac3055768414e1aa49b5664b1618262455c724d4b56c58c48d5b52bf9850659a6bcafaae829cbd0b6af234eae97212214e5c9aa1b234c19e5c87d31cd11732ce5b4ce8c3b160b915edf8b6abebc833caf8b962d5d15f2ccdf85993e57d872ce2c22bec3b1619e31d9d0ad0b92f42f55f5e5b324c5a415e23c6255f34c3bccb19ac38cf0cb04599e668498d58a757c7788f32e182679a6bcafa0bd34c70437e538b56f462d7d18b585870688face86247d5742c25a99a1613125aada64aca0991972f4d30d315e6c8ce8ad2da2cabe982336668538ce99a2b4cf0abada334ce98d3443343346e8ce8c735432cd927431c5dd571573545dc60ccbb4eb9865d7d1af69d653045fcd38cf34c5f45f5832bd5d0bd1561832f21ba355772f657b5e1b232c9f19b32e27c66d9d30232c2bd833bd3356521))))
(br 103
(br 175
(k 9 17 0x62c1dab291668c4946887296a30631ced1161992fa585831612d5a320cbb1790ed0ceb46788c66586a8e916a0e1302929790e15751b05a8ae93e594bb3b437e5d9653943041825d5ad08b1da3c8bc9a2788609b21aa584e508b0b50d521ce515d364354f50c73b4bb68c49469ced1af6141c23a472aba26276b1612562d7913124a34e0e923cbb18ec485d92535416a7a8e1475a358c9302d51d1cab085d5714d4ac82624d5ab1ec78aea6743c58d1615f4b29590b50c7395356cc3169895958c17618d3847b18d33a469656cc930690be9352d59d0639ca3c4a760d790d50c71aa60c23a6c8c76644591b18b58ce11811b2748e55743c43c4c08b28d9b02366c69b28d8b0aea1a73166c8c58c5af2708f158c2a47897560d252cc394769152ca584ae82ecb918119624cc14d5130932c211e20c49a621269a83362e9360b9384b50b524c8b07a96a2d25649a9613843d56529c2a42ec444a91660b36ac539793d46c8ba0b94d4891215944d4e50316478f1b025e4a731c2a4b91667084757d0c092a4d4e11ca5aaba1122d2316b69852f26c869cf1604624be97903125c98e498c59922426343e4b55f5651b50d9acac58cfafab49ea172364548cd0a918b29c59aba0beaca584bc96a2cc568604c2979574a923ce1494d3)
(br 187
(k 9 16 0x325650acb3abc9691791662b2b2ada909110c0ab28e855890aca4448e8be8e11b28a8f10c10c72ace5564b496517d1ca0a33bc728b30be9ea69aca90af25387296d02ccbd3c4ba8c4b1a1b1392788599b534e62d895b4675591b16044dcc5af268a6a069b3a64c5f469b66bc859d791795b4146788b31c234d71167605351354c4b50f10cb664604558608e5176b98608bc9ca2d5130e5083304cb4d431c6089aab21932e69a8c92f258cf128c0c69765c99a395112ca768bc88dae60749462ad7369c31c172cc98b19908f62cbcbc669844460d9d384748e52cc6587a87a9a61a6c09560f23045798131cd3b064dcbe94618e3123125c9815f41822b272b3a6acc0a6e2fa62cab05ca221eace8e59ab6042accb665130728d369c559371a75f433e445a719f2ae74b3233e6081cad4b3221e5483e992304304a16644f9a731c21ee7a6eceae69a8df9632e60c71ee30626cd90e11b2698c08364b35cce96846f1832e63dc5ccf50c4b1634e302d8ae6d48e92da64855c3a4cfb4eb9ab28e85f4ef0ef58d215743c41eeb48cd1e2558ac853b9e8d86c8f158c4d81b2fbae660cbb0d90f71352ca564e16743643847b1fc18e2d5811b21b2ac9692543345648e98d0c9ad20decc98131ab29b2d985c86c9c2c1806f254d92d2578bb0e13345a9aa0ac99a31cc09c232c31cf52ac31a579673c4b302d4ab3dc5782e63f9564dc13e559da6087699a182638156608cd5e4c196326c1724dd832ec32c565a726e31cd90c70af0e12ba9b84a98e6c8ab06c9b32e4559ee598b6973302324f120c59431c55983052956b997517d58cef0b288d96d564d90d9304be8609567c85e42e6156c295b665593340d92bd3716331c73cab1732b28d8ac857956c1aba708b28668c7564549da15e5d4f128d25)
(k 9 16 0xad9113160d49a66481261b251b3269c8db26179304708539b2048b32b48d9172888c48c48778f55a58b0bab16bc99269a4a0936cc1b362cbc926698c94841825e5933b5651794c40cb9a6b2af219a76855cb385a49084196a5e5972ced99a6242c9a4a077de334ca1acaae812a7aad21ea2d2b296a18b60468cd308b17115270a861822a4e95751d5f457492868c74aba1c22da61593494a30c28c2b3a9299712568cd30930f128c3e470a4aad8a18519a244d7b0a319a4c4789da146286bd8c08ed1b7674beb2644c69af2ac8bc864828cef1cabc8c08bead23242ec57a42126182518b32d4354cd0b9179334e13023dcbd2d20b36cd990cd674b698d3646045e4cd3b5250708558c14452512569c768bcafaaeaca0ccb7e15e72b1a1cab28638b99e2394ed078872a42384a72fa2fa76af20c28cbaf2b28c297975469c5957d5cd155745b41422ccae9b25a4f70d905593e1565999a7089b85d95628cef055893304519da92ab203025a9c2b0860ab26886c8605a107d324b09c25642bc7bafa0b3284c085cd5937e3247d0c15f4e90c10c15f4f55741c20c71b2cc8c167d5d29c0c9199565651af58cb695d364b08cc85ab023326255d181584e103dcb32e4364d55a52547430473d750a30b50af3c4304ba9da648f51bf24a24ac48e52cd6d05a95b394baaf20c9604384cc8b917d35e192d3999605ad19d2da1462cc7288889315e558f5172c58c08f5665895743c4c08b98639ca3c4c0b123e5594d583)))
(br 175
(br 73
(k 9 19 0x15d23a24a4c5a735e6cc4c48fb0e07a9aa1e26cb663667286c9c2598b298509298d11b6159f0708fec3966e987897926a61c4d478b368987081fced2e4384d90971215f4e50bb16a262729aa1a22ea989792d231a4c5590d1484929e21213c43c5791cab0b4616a2a45c8c493a2ca7285a9620c4a4a13ab49ea2d4d50b515216a5c9c209093532cb11722f4689e208d5842e45c4b93025a464b1615abe96a7091b0909ca4fcd50e50e1354d911b15d24a6a9ea0d20c64fcd50bea420da5e5252c432c8d3c4a70589ca1651212f255cb1394b91b2090b0e729253545744942f55d2e44e847488aba17a92931354f525c2425e468890aba1ea92b122348e8ae8ae9252a4569c223a1a35f4b089291d364e129c35ec48989ca3a456c4948d23a18d47446ac27096a2424c44c4b517d352ae85aace2d23c45aa4a6a85a4b518b484169574b914e2b4e10f536461ce55948f34c4c45b5250acaba33a0f2529962d456cb91ec4d4692ca2c5793941ca60cb1ada574d116d262564728d12ba6a8b286747889f5e55916d4948e95d36469c176604275a31f44593e2ea4d4ae96a74817d5751d064a4ab29a632c494475653645745a45a565494d53d44c43124c5795f434c4e9834d409e60d355742c6be85386a92a3022fec498558cd1aba92862cb884796362462da330618b704325a9604b3985574584d10c2b12312b29614951d3843024f9312ca332d196324a7698e13e62cce9650a761c2ea648cb2b261c34e5c97d4d45f4c5aba898316ae8b53645842245991e16a2faae96127c2cd653241e2584d929c2ba29d8b0c55f4b09c20aeb024f8bc96a37e5f4ed1113844856531d8304d58b0b16cc6cd655e414ec5aba698b086c96127c284c718d16a17f6642e463b165f55d0675992c2538cc8fe1316644c4c127d796fc584768be9352d55b0c91310c75a4b096a364364e10c727d8368ceb)
(k 6 10 0x7685981ecb33346cc9892526a7886086694e769962fa4d4639760635742cc6c82ccbd161365811215958316109932c595836cc71da305f511335791929885ea6a2f219a1e2bc87693a989960b932d5d44ceb))
(k 9 13 0x33a698cd0e56841aa778574813852512105d96a69a4233a729de43d7d070a4a16d16d34d211827799218e196c09da0e51aa344ef45430a2667699618e4cd730ea9e2bc8344ef0af34c6bc15ece98134d3317d575210ef0e517513e17365caf4cc539965945cd5d45427c5cc659da15e2dacc8609960f760cd53bc334578665731732362bccd31c23663b0270a4aac832e5957d34c2bcf71ba1815740f75cc2bcd3574c90c0ababe971169594e14741593840d14ccaf133284e531c32e24aacb261c22f268b06778cc85f59f2f44cc5eafe3bcd30c9a662665789993e0e565c2fa72872b32998f143c28c3f8f72b6779960f15fc4cce507295d5fc3325fce10bfa667295e0ed27cbcb3e638ae899afe6986883324e98e2fa69aba3c467cc105ab3a62457559394ef5cc0c132c1c2bc98e2b62fabc9a7332698638d35c55d1331a21a2b89e27a8b38659e20ed3c5b10e1494c383955918d4dcccaf20878af31ce50c713a17f35e6395e306729c213e2665798337433e6bd733bc664f719934d5d60535)))))
(br 159
(br 175
(br 121
(br 99
(k 8 14 0x18119d604c69b230a5ecbd474625115ac76ab23066ac933063025e85b5ab364604b89ea1892dd65474b98c8a22ae8c08b3ac20cd5945958d2e62caba9691655b45b5613442d2b296a908d68cd33a3b442d75076b026ad6d2ca9889098906c99a594364c493a3125eac231a0bd364688ed59434c6cb12c08b09895d459464ae21ab5956d069cd9172c086ad81684364b285b5ab675891853221b2d4ade302624634d5952b8aba0b1334354f53022f4322b78b7af62544f8b93645842f5b524c5bcbdacab4a4a312604b78d30b99a6b286cb1a1735bc2e6b7b2217336469b1a1a3365893062e674aba2de2e65bc479a61627496a15d5cc5cd651733a460d673b539)
(k 9 15 0xb085bcb12cab48624c12b28e812eb29fe2e4584b299a908b6849a4a788e904792508b5a44955d16a668564bd1316744c5733c430e57497304d509caba2725a9d615931a17a335652da9082c2c3aca9c89b96f1aaae8b68d0aca68824cd5aba0fe575594742de5e8d51692c23c85bcbd30612a63cd5165189574c925c2da5758327c6ac1aa5b459d613b6478b62ca5b4c192e498c09691ad356b096d1375947f494d91651da1374e55d09c9653b45bd6b0759baae8b685ea3a6882da909a20c53455d1da499821a25a8585ab06b60c1a2478c51712b5652e62f48b1652cd6f1e30ed1dc428c89612e25b5ab1ab2f4272d597b3d42ca9c8ad5cc7f09c9da139444b98bd22c5cc5cc4fa72ae9d6668b784faba02b12520c7f594c48c3ac2604485712da15d3fc478ae9425c4971ac23a4b926d582b89b0409612cc7f5ec2725a85947f1715bc2e63f89f19d26c594b34e55d0b5132499d630e30eae8c0a4a2ca9c8635875842de8e8495656341fc33ac4ade61d5d2842ba2bac0b2261461cc6ac230eb28594b95b42de9c89d09caba59537675bf0d116a30e66d5d5c45b364b709916e0d93a420c68c7307d2759d06b5cc66c975bc4d85b85b8b5a62366585672e4344f1125354931670cdba6336d3ad623a2c2c6b662ea634b4b460b7192c88ce911574b696111d222ac8669a34e56f1392c20f54949c91130a5b468d615bcb504c56b2e45695d16a8582dcb38b90d518f5bcb51a7332c2b366ed6523cd3))
(br 117
(k 8 15 0x5b416e594d30b7334a709f1625c45d5892d233a5a466aca0638f12f4c0b12b696a2da192c0872aca7685cc8d0d315ac6862cd92f42c2598599735946999a1831a6ba8ba92617ab081266997a1612542cc69ac2c597a56d8d0d32e61a6bab3a1a62e6b28d996666b2a5a88d8c70e62dc13e16e638539feb2b0618a31c31d832ea499da09333a316126ceace0b32dc27cf56458319104696ec59a631a1af7458305cb1a1a65b832260de733e4998ecd8b391b346374594c709366c9f5cd5d4e46744e4889da33a33ac1859d8324d5d0a719d5749f56459424c69ac214238262c499b2162698dd0b9ac2668584b2b6668c5b58361ca748461c3060c760cc9070b62b9aba306c3b020d596532460cd91a668d5d624126ae8b29a6b88714324ff16616e699a35756918d5651d)
(br 99
(k 9 16 0x15d2ca0665ad310e92424949cac6072a625949c9061cd830a51621ea4945955d354394d10b11aa7888e9d21654e40f52544caba929c2598728386b5b06599a31064d82d26a8378c12e26c8f1983594294d957583604675111635945acc19ea2d65757315c14230654aba3065ac9d0285653d4d906f3a4364d11ac5943d84947b189474e11815ac1ecb295d394748fe5987a87a8d61dc50873d8b60c11e26c594993947a8c19733747307b0748f6595731635ac1753a5310d11daac85a8df9da9cb06419763165ac6746a86aad6192574aca3a2c423a47835b16322ceb3637666d6506b5cd6f0d91ea336b297356cd32dc2727a965076a62594ae8b2a424e5630f50e11eaae86c8ac9392bace8aeb56595832cc4745acf50b597a9885ea72192b29a685813960cdd2ec4193e13a1a918d36561167262c4898aea1a2b28b699d5640b5655754e4e523a34e33a62cb99654e4604b891117ec59852ce5ccd31ab34e23ad7ac62e6d183028da3ac1827d732ca2e6b39834e4e15740d54941b234d251a216ab5b1a60d690b4a4a125474d905a97a9caca27213e9285c525272708929733446a89288e96e68466d6513959cd306c9826758357417a5a96b4c4f519d1311316fcb39595b49c9253c41895942ed83173634395814e4b896d1670c1acab9aba33aac9313b493)
(k 9 16 0x8e8c489caca7289c85ad733461654e58320c594ae9261322c6aea3a6c81892d5313942dc53ae6364d512106ccc18a730e5acb31a26aad20499b28eaba14e265312727a858d393b4336c6888ac21ea31a4eb1659461c4c57313166c6345a872922428ae8c3b1a316b086ccb3594b889287d07d4e59d3641aa584e50e1316c68dd44463464565635696741b26a9669286aa422ea595390635694946353962c355313d4a718d0b4a4a5cc1eac6a721256cd6546c29c6e86c8b2a424c4ae9ea6a8688dd07d365611613a4bb0cdaca2723328896559c46d811871aace89cae630eb08365613a55b02cd8d0c89312ba548aea727a8e916c3844755d2b231a2ea594409ea575391694c4594e51d2488c49691712ca574f52c23e42e6b287a99d3e5390b29ea33a7c96d4c44e45e9113947496a2ba674ca8634f91aa9296d1255845b4aeab227233acdaca08f3e4b28b2b02564ae971474d95bc18962d2119d2da988c49315942c230eceaca9c8b2aba023c8d152c68c695a9c83426c823525634b9125354614b9acaae8b98aeb025951d262708908b4a4a2e66053127278830e0a946c5c8bd4948d18d3548ead20b908ead28d9a71716649cb1a3426aaba35e314b386745ea4a4e46357346c494d5594989ea49867424d395a41a33d45a8bd4c5750bd5b4b086c8bd574c7864aca5643c431eb08b0aea634bd2ca047ada3e9b2908b28f51d25651d42cd3))))
(br 181
(br 152
(k 6 10 0xb49aa2ec699a70c69a6b797b3547787995633a33ac68c6aca698242b296f34cb705b9a65f823ec2b3216531d150cd04899a6987f9cac6b2211f31e6758519d16f335650639c233a594d36356956434c1a6c88bf2dd63)
(br 146
(k 8 13 0x19d0bf18746c638d511eb48c6987236b39a65b86a9691b22ce23cd32ec3122e6b49ee3c4604e116531cab034c34cc6ace7b8e12dc31a2e631ac09dec5815ec59a6788e12ac594d698d3cc24c698498e10f11ee6995631a0d5634635653641f23649d5a4364cd3ccc50624d92ca7b8354b499a634354b798e0cd5945956d191634d93cc1920fe6c99a70966b086c8364c5ad2634d30b99871762e231da1316c09656fc5959b5a4d32dc07fb1ab98c72ec5a4d3354f51633bc67c3dc3865997331c6046656534cb738431ab9830269b1a3365ccc70b318e5cdc3306708674c72ca5a4c098d0dbb16b99833bcab0599aa1652e66a98e15216e24c5c8b3152638639566885bc31d652e6ed86259d1665cdc319b2e670cb73645ccce98106ab3a6058d19918e5a56504a87d11ece8c55bcd33cd5d)
(br 144
(k 9 16 0xf71de2dc2eda719334c3dc5d86ccdf9933bc7a8354f52dcd30d331c3bccd0c7365990bb3fc0d90c0b7e7997ace8cd1951b219535a6c8ceb124e83cc8fad2364cd614352c49c535a6943cd95374694364c0ab61b256c7c90b61c181315ad5cc18e7282cdbf3cd1f5b42e67b8b315e3343bc6e97631c394264af0c88f75cc3dcbd0f92bcab34c1e45c8f90dd195354f72dc31c15e5b9a66c86c863b123bcff0cd0bd172264d30b915e31c31cb33542e47b8ab166334639a204d9325b8af0992ccd93cd8d0326b998e0b69f26259d19a19567567172699ca0d5176b986c96634cf717316d34cef0579aa2cc638b90d53241ee5982e4c12dc2e4cd18e6884d8b68cd2cc6385995e6c859c8d0d2ada3e84d97a2e4669a679acab085fd831e650c3c5d70c770c70d850b70cd1ee33a57b862ec3cc47dc331c594498f359415ab29ca2343cd1d344394cd18118e50c5bcf33740e1a3ec1ab6386b38e68b2b3ab08c7b0a6a956d28324ef1b21de1ca639561833fcb30b3069cb1aca729765b82cae0afe6141b2594b71651b259b3a79a6e0e519d64cab2fc664d3833ad38f104cb1ab08b0b02d297a161332c695e3642c233ab69676956534c19d0b29a724cc764cab0594e50459aa7b8dd2dc23cb28b294369c69c931992bcab34c19533a264d91925b8c10ab33410e6a8ff2de578b793711f2acd119d30a286c68ccaca6985957f1a7132c28b298d59c5fd6f31cf366d59)
(k 9 15 0xc71a617a2bac8b1218e1b23549316f31e57b361aa18e698b359463cc888d0d335414e6c8c71e6cd8cd8ad8c71b269aca5b8c48798ef5ec1e68f8bdb1e23e489aa2ce6388f8c2b1e1aa1a67086a9cadf86a8c71a6c4b1a28631c1a6728bd634634ddaceb282baa196723e605bf31e203634d9983326b286e8e52bac4b220f359c15eb39a61168f8cf822d91634bda86cd9561d2354063b4a26eba9a27985b9d20bd9564dd8118e6e85e98134c0f32acdd1aa2ca69ad260831a578bb3547782dce931c2dc15e7995631cdd0bd03a4c7614c8b02594d345431e7984dcf31fe31cdd0f33bc6343ccbd14e698116559e62bc1e6ba97a6899a18e0c6922674c694e3a59b2dc3dc9334c7f852834d992643fc638cc9260d15bc499060b7264d318d26c1a64c95ecd9e62fc2dc49818eceb32634f34dc6741a65b8f35fc2cd910b76156936424c59868cc196331d810d35944e9165a9a626c23c6a83798e598384c7169354a70d5182578698699aa5d9ea3a45cc2e66998138450c386c6ae6779560e95cc4d8c71561d2599fe1812d27a8b98c73a42cc31d8128618d5cc5a58162c29c62d7318b24c5ccc09691aa7a86c9990b35a5653843026c9d26985946358134c645630d55ccf72dc23e1aa6c86c97a1aa608c52bc2bccd06caca604b986446c9aa304688cd70cb309b81fd7370cc39b23022b2488d91d2608cd2dc0ab5947ab325bcb99a630218359474b225b4bf96731cf35751d))))
(br 172
(k 9 15 0x1e211f1d6675c32dd8310b4dc3ac12634d3942d9b10b63c444ce9371312f6cd99331e33a66d6f3fc334334f30f30f36343ccff3642ec34c5b4f142c2dc31d750c728cb68d33cc3546343656d1ba858b6827cb3334334c70cd2ac4c9221a46949f0b75946a97a79b2a2c231ab396d0b71762bda33fc5bc24cff06385797647c7309b8ab31cb307795666c93146c18b39a6dfa42444d10bf99d302d18bf869cdeafeb28578b71372f431c8e88a95622a314c127226eceaca0b7645115bd9b0c1156674156304ceace335991a133a6bccdade088b866383a4c71ba0a131cd928c444c099b3ac66b4e1aa28c6042ecc8aca2cacd98e32247dc30c73366c8ce8dd0e513e1ba8883ad9d66cc70c117f0c4b5e1e63ad9b5bd9d36430a5bdaf33633ad2aca9c96ec1833a27233ac28cbb12b39e6cd8c8b4630a34ab39911890af18ecd831cdd14ee88b30eb18ed2b3a1a5674c2aca19a3651d60c2cc6bcbb58cff01e6b2afecd89c831c3a4b74e59b5bc4e5630af15631c31d3960d0b57412630431cb73946745e965334614f109f3022ea5bc57468d9b09f6fd836742ac5d85759d31d890ce98e4985b85b9433ac64cb385383995d2dc20c9f14615d3849360cc70a317f24d0b0c10b9334f3595390e511a1d6b299b19d4dc1372dc4f99a3acf3444ed)
(br 178
(k 9 18 0xb79d631d9506a431d9b26e76ab6dfa72146689870b99d698828c498b4a36758d549434a6bcc730a58c31cce99546c62431c5cd1b705d10dd31235ee88e882cd7331dc10d7b2a33adeb0ab78768c70a31d62e6c29c2cc83356f18719d30e35ec48ccad2de9813ac6aa4aae8ca9391af0c961c3445bcc905bb0e9c97b6ac4e4bdb26df86358705e8cd2d447c654c497a2e6ce8c4b1a68a42d986c8d097a1b22f65ccb73342f466866b325d4c918d17331a669931af5ec1ad8718119a5ccc3aced9a4a1612d5430b9b320af364638d35bc0ab59d9b30e1896ad7f27261d9b4dc322c4855a86312494495691a94e468b36b796e19a1726c8c760c34c6c9870d10d319a1a668972b78669562e60cd2dd6f31d11088ade5fc2cd83063b065fcb769c624c88cd9695fcb38b4991332c18c1ae664aba04b860cc727c5186295666a72769e61395cc30e1a21562d4c3a3e0c496e68b3a908334b90cd08f1e52e4d9192354b30b799ae986c85599a4e42358d2ea62a4ab089c9da79b1e19d31c668a7035ec199b156ca99a2ce10631c6c8a16555b2d41b25db0e0c3ace9c89c81569caceb798766c624cda8618956cd78668639c156d391af675d131230eccace1af1669c8dead2c2827cd9189325911912cec0b061834e5630d9336b9aba1871c20b361ccd2d56106c8b361c31ce50d9b0e53824cab06c9e624c64cab0c71891de5dae6b0831cf32ccd14842da5d4eb0d982cdb35ec0bb27c53b66b99d6668d50c53bc5cc5198d0cd4e4e102c65cccd3b4bb0c93ac31a5a8cd15670ab618159c61cc49690648cd7459160c2ed5b0759e631d9b0c8b06b183359937a332cd9695cd5d4941aa5a8ed182989fe18a1da4dcccb2a61c908b78f313719b2ce60cc7364324699c20d36842dc60cd0b3663831d833b5395741ca36466b0e0d50a736669b0e37262417a334b719263cf3345215850b)
(k 8 16 0x3fc3342e6638d51d62e6384cd3fc60cc09733cd5d0598b90b93cccd585252620eb3fc61c2fe1a76456f2ddab2e60d950c3625dae60b717a605a758cff0b99972de5fcf366c3846842dca90b73a4709a616f6acf342c0de6c8578c1060b0e304af1a75c46f364668d1126342304669562d26acc098e798166b49ea6487983ad81324059b627aad26a8b999a3025cce90af0b993e2d413260b22d88518c8976d39b22da1a2c08c09b259d893fd835751d)))))
(br 161
(br 142
(br 172
(k 8 13 0x1b2634698ef0bb1e646d8f5d583634ff5d44857d58cbd9865c4bbaae5ed832fa5ec345af5d467458c33d7b694d975c2edc30f308daae19ebd986cd86c830c30cd95c4be836a5f5bd30d7563c386c79e65dcd368c34c5e834477aea0d35c468b1a31a5d4eb33417d334629de17617a6999e2c2688eb48433c618b911b634634694bd1a27f99d365790b71862ec5785db1a18d3446e816e689e62f661b3231a7799a1992bc2bcff17330cd91c358c3bc364584d3b1a6658f0bd67cd30cc95633e7f8688d51de1a26083351f15e61b3619967d7319934d755ac5cc2bd6b0ab9a634eb59de1823bc30cd960c2e667865cc3364779fe1fe5cceb16519a34c322cf9652ce08fb2e7f8cf18334e6aaf6608bd8d2ad61feb29b219eab85c45599a3323544e9b23ac664d30d369c644d39991990953fc62b2e33ebe983305733cd5d)
(br 176
(k 9 16 0x2d463caf30c30d6b2c661b1e5cd6b2ee594d31892d66e92a2d63cc8f81aa79b1a28caf11f06d2bcc30c316b34d656645ac31a34d873cc7584c9ba5e85c99918f68cca870af22f4cf0c305d9de16a2bccf60c2dc77aee1872bc31a578ab3bd6b0b59860f25b8cf374d14540709865787f87f8f3345652eecc8c696a0ce8c6acab582d644b3a594d166591030cc91f2ca8594c7b320a76657731a60d7919f0ff63d6b5cc171634abaf2be8b58c30ab08930c8fb3217a15ecc9e6c399a0579862e65586199a778578669866a87799e18718f2bcab8c6956778cf2ee69869861cb51823446792619a3046997a18731a4c8b9089172668d319e1126e95e79817ac396e30ceb4842ca668b517217360cb29921f23a4bd1710f95dc3e58319268834c3cccd1ba7c8778cd16a242664eb32474b2a05ab1e33a68855cb515ebb8668f960daf0ecb1ebeb460e90f91d2c19865dc6cc5e8d99a20d32e4af3cd8718f1d619e334758c796ac18668d161d795d43cc59c66b061d619233ebc866b32c18d59830e93065eb4e306be87f8c1b3eb5ae60599a2b58bd95e1aa5a8678c11867485c99a34e69a3e55d5d)
(k 8 14 0x69cbe9910354f53cda91732ae2d4678cd1fe35634ec397d1561b28f8384ab5cd83183356cd83bd8317566d655e43d42ac6a5733bc6cad61911b2d0855cc106a98267869d6f34d7d11f1aac380cb9a6beaae678ef66c2ca5a8609b23acff1cd0ff6441827f860942182b3b5e33e1e6d5b361263258760c16e354f30c130e6187f8b29e66c8c397618d3d4b78b7aca69ad6c48be8ab86cb063362f27aafa678628b51aa2de2e63d4cf3045cccd0d90f22bc17a6c9a61aa172d496d156608678ab9a63ac24cd92a439a3148b1a266b42798618b99e61565ccef5ac35a3456f0cf1e323e3a6d5aded383d56f060b4e8fad617333d9b2dc04ab12bd8b53cc7784a9d212e609631526189b14e136678cb84b8752e658cc316e5783c8cf28cd902f4c32e6778629b2668548d93acff5c55d)))
(br 156
(br 172
(k 8 15 0x336bd97706eaeac1812ecf8ff15ec1869b2ebe8798be8c1ac246ccf05599a2f46c9fe2f631e65d751615cc31a3ccc199abe986ca83342bcd35dc3c5672f60e52ac336608e51af0e566ccd3fcb9aea65463c558384d31d63bc3042bc9d374c30698bb95ec78ef0af374f3031e60b3219d304bd374668e53fd7d4cc334ba8bd88f23632e236c68bd84db9aba9e2734bab421976a57d09b654c686187f97d29d9d0b92accd0619826e8be8cf2ecbd02f51b2c66792a0b73346785f4cf2ece53b459433d9917346c30d7d0c30872fa46ccf0708dd33c77956cd833d9711e70c665831832ca2cabdb4e798ce85f466c6199a88b2e0eb182cb86eb3ab38c887598635e6959d60c37e6bc6959b5ec3743ad9d60d651910cb982bd861ace58cd93fd5d)
(br 190
(k 8 13 0x1860eb334728bb0bb11e69aae65c1735e5631ca16a55cd333c34c34ccf05e9a6618d7aaeb78668d69a6b4867ace1c21a66e8369d62c233acc8479f211e5e8508bd2accd0eb2ec10f3842f4c133c2b45e9a619e29c2accf3845e98631e5dcef075b322f4ab9e6668ab8cf1a63ace55e417a7582e4d319a7785e9ad0d33ac6acf35e46b40da362bcb5a1422c6499f2619c21566a4e52d43fc7283fd8d3842acdd0d315616f34c12a6999e5c9e660d5d03f8eb2dc0ce5e8eb11643cc30b917a1863ccc52d43345e9820ab30cbb01f4cd2dce50c513629c2d43fd7b3045cd1b21e18222c6695618d24c348c10812f4a30ab394156408b92eccf3b565)
(k 9 17 0x16f1736640f20953ac913745d8b50c1ae666c2d58f38463416e4683eb1e4a84a95a12a6e9a60dd31a4a8f93640ef3fcccb365cccd08f126584364479fe5e87086795a314634d90799b25e8558b733462cb08678ab5cd8f0cd99a7f834c728cd0b79a65baee31e2edad1762f6c782ed8f5bcab16f23c0cd3bc1f4e51c2c7ac23661c2c7a36678d78c7ac231a33463cbd2acf305e9b20d7966679ca03fb5ad787ab362accd3fcb50ad18d0952361f4b509331e469c22e666823495364334ff0cda361d67f9612f4c36540a116a678cd9fe72833ce52042d5ad0c30ab18669834cf50b538455c5a9ca6795a1e61ca364b90bb1a1172d2ac21ca7f97a0b997246ccf0b93cc19e519fe1fe6182f6708e533c116678d31cacd8f32ac19b156bb9feb499abc8698b7b4e0c137469cb99a65586bcb71af67419a708e52ad83033ca31a6c583cd8b18b2dc19e88b4e5c91b66c17966c66d8b69c6fccdace1ba1861b279b361c2394ab65c1bacd83059760d690b50ab1ba3acc10a316f2cc19ebd9562d4c199a19e2dc28c479632d4d96bcff57446c186558ff304374619d616e26c518459563366199a1865d8334b73945ec5cd6f0ab3fc1735ed5d2ae5c82d4ff2f42ac2d432e5a9261825eae68d85ecc12de8788d8c58ff236cd8bb88513628c8105591e146408634ab2e5af08f1725e99a16a16a4989b39417215a8dae61772e46085c9025590f2eccf3b565)))
(br 144
(br 172
(br 103
(k 8 15 0x29c2d67cb2a1a7634345af1571a614e72afa116cd91e1a60af18d2f56b22c244a712a2d6568af34c5d4be98231a6c8bb30c2f6d399b2faae8618b3176689aa1461b25982c6508ce2bc6997a05ed9b2f56b018ac69422fa336b597a618cdaf2c791638643ca70b30d95b4578b18bd95e5d4bd344f10d306190f634ba822cc366d6b041ad653834d8d2da182be86997566d79079aaeae863cabada35e20c878b09b2c695d336689720c48bcb367891634c3345ec33ac69165d56b0f12fa395792ba5085ecf12bcab)
(k 9 17 0x69c8f47cb9a665e43c487ad631e0d117d4cce55dcaf1a716b1ca324a10634995dc5dcd12bcef031a879751bf2bd6b3946bcbb8d38b68dd5dc34cd547cf71892ee7596e17963cb98bb9bf3dc344ef27c2e42e4bd0d50d55f45dc22cd533417d2e4b09a6498584584d50b5ac255b1e306b98698ce9565f4b9aee578be8be96d2c268cbcb1eab9de0be8baaee5acbb47c5086a97a2bcdd05c9d66c82ee6c95723c266c19de0a75dc60dbf2bc5cc5a4635992c633ebab3ab587785e9362ea6885095a0669dec696d2fa1de6f575099845b363658d2da5d42857d23c5d04786f4ccb5b4e0a13bd7b0d115a15629d7b2bd8f3c4c30b398319d19d5f5774cc5f55d2ee27cbd1665742cc22cf1344344ae9820399aa6098617b2bcc909b16630c68861b326683056b0733541426a95e15630d7d3741c35eccdada16b5dcd7b1a34eae9b22ae2fa11e634cb97d4cc634d12f2bb9a68f830c8708329c30c4392e0a71a2bb9a61ba1726c8619aa3322ccb09a24f821cd119a25c4f8bb9a65582ac5dd732cc7f04597a0bd3c47b9a20d55ac332999a318d2f472cd18bd5f57734c34c6359d1a7574d923d9f0d31572bc2d6698d119a60d733bc19906a93e608d30d52bd332f2be81b2cc85699d695335b4354355996543365ece195e15e69aae16b2f6374af1d626633625cc316e15e5599a14e6c8cc9a21262bc11e66d335dc69d6b34d8d0d50cb9aa68c3556b2f26085b9a21867884482bc5eb3a478579732d6559a63ad7563cf3))
(k 8 13 0x1a70508d33bc1dece9aa6185d8c798634ccf0b199f1863dc4eb52335871ca8f861d831cd5bd9500d2dc97ad48688e517a448449b2d48dd624364cd06499a6fc5a57917b60d7d1872d230eb7b2ace8c38df8cd61dc732a1891b2c3b52c786887999e30e6c8599ca30c7ba3e0b49220bd6a5876241a4b899ace83dd9f0e9b526558f5cd8d033c79af6186c38e547c3eac399f60c6a4364cc86cb225ccc31733525886a5876258d5b5610116559ea3746c99e05598b19ec4867973254b9132624d53d4578679b2698578830dd2ac2bd8706cac2057b0eb0b1237e70c36589156b7b3a66c1b2678e1843b1633caf05595e70d6f06f5872bc2bcab47cd50d55ccf30af19e0f5304336b99a62de5795677869cc119a61c34cbd0b7b3a578cd8d336461cef17d1875857330d5d))
(br 152
(k 9 15 0x69ada678b69862ee2e46aae218d0c317933d7d5dc0be9a65e8bb1971a72f50f15e61830d8d19d5d56f03356d30cbab1e1115b4cb8ceaea34ec685f5695dc33abaade2e25b58f33d6b58c324b4870ade17d2d46092a2ee698cd3bc7596f2f45f4f90c692a3045e9721d67f86a83e43e49133ce51862deb48192bb9a617632434c888e55dc3e58f5bc5d4b49aa5a8729feca83957b0c1066b1e31e79aea37ab4b161822f6729fe35a58d7d5e418d3bc3bd7b0d89a6b78bd9c28a8be96f0cd9e66a86697d31a77aea0b52ac65cd505e99e668e084096a708df9e617a1a65a82f56f3041e6c599a77ad217543c322b78b96c433d6319b5ec3725cb1a72ad61563345e45c98276aca1a60ce97563cb999e7280992bcc31a6c69c21a631e72b2a19919930472ada2f6b288a8d317a33c444cc8bd33472b1a5c82f4799774cd751771a330d693325e47699a19909d30db30ef2ac30c1d26195e1866992a2f51503bcf33343ccd317933c748ed3057d17d2c62aeba8cbaf62ec60c63c55cbd9868a8bd9caca8bb85f599060b06b497530c34c608af0cd06697d182ba9992bd8f3cd33087ac667c0e5655152cabd8878c7af667ccc9735d41decead2b59aa046b1a5d45e45995a3545e9ca0c35d45a45a417aba96d4ccc33545cc2f56933c5a5a50cf1755ad99165394c13fc3cc5dc7f85acd32acbd0e51755ac1696756b2f42f65e9da678b586f458c69b1ace86f5972eeba97b2f4c30618bbad6ce95e1da17b2f4c30bd3cd570ab0a331a2f65d466d8d5ac5d428d8d5e4cf1d615e33c5d4d53cc284ab9630deafa6657b066b7a58cccb1a1bd68c43d6b0bd5ed7530d8f3c559)
(k 9 16 0x1e4af17a998bb08f8af4cc7091e3bcd309985591e6996e31e09f6653308fb461a35f4bb5a42ed8d2f25e97d12a17a6bd770d19af5dc4bb3eab8c78bbaea0bd63c3a4955f597099afa12a3bd770a317a5dc77b460d33bc87b4e2eecbac61de10f2f47799912ac7af631e1ba5dccb99f5f42f5791611aa2ad952bab985b55718d5ec3bd7766cc31331af5742f45f4334788eb2f42f4dd7646348d92a66423675aba17a13e748b09de3642bc5e9ba5d82f48f08f2543a47593e266354be8f12bd9730d831630952fa16363428c6988b5d4bd63c5d41e25eb7a5b429ce51a51b367cc9afa3362ee5387897ac6af223617b63ca705ed8f29cab0bb17a61b2a2fa65cab97b2362ae59dc317d0a32ac6bd1b0b98fa5db06ae99e0eb1b25e97b33232e55c2bc69aee1d6c187588b63c5a4c184eaae5ed9530c0cd192be85f4af1a66a8c10d52adc10d325460c60d750da9c15f5770c7b2ebd84f8af59cbd0558af37430427caf35415ebb9a6365994cc069b1a7897a1757356119f3866357d5e419b6bc35e19e57b36cb870d9b67d7d1836643dce198311f65c65c699c35cda7574f30bd3362e6ae9651ca31a31ad28d2ac65a4785751753045d41de694694cd9c363cc8956c68b6845b1a5eccf394734d48d3b22ae9aa19e15615e6188797b19b634cf0ab34cbd0cf0af634e52da78819eb69ca58c1b24a85585b8cf95672b4ac6ac20609b269869aca1730a121e5d8af1362547d0af29c43ccd97322c2e4608c792a6999e33e0d95b46698d5dc335650cd98f2bcb98a71a62e6599aa798879730b3176d988b0b6a6643cae8d9304191574b913a17266d8d254c3060a3e116578459aa2ca6983245999e2e6594d33845b4c68c31a6788594d32e6165142bd9c31a6634334354cf16e8786995ec79ca0871b42d97b0c6b1e33c8b15e31e314bb173274574c13bcab6656b)))))
(br 156
(br 172
(br 118
(br 114
(k 7 12 0x9b8ff3ac678b18b197f60c1e5770bf5ccc72ae0bd15f24c33a859775cc60cd78931775cd6531c24c4683f9734cc638f12facea1617320c99aee658ad8539775cccf1f43368883ad9d266bb867b1e32ac08c1aca19eab91e2c62deb9a620b29266385c9762fc3fcab0bf2be658558cb33d67)
(br 94
(k 8 14 0x59c46c48b3a236b98ad851ae6ba9633c459c6751b04d90a19b2148b3a456c56ce90e909131452ae61223a59d5d4618a31362ee418b3aba488b91773a56318133a4e98e15a26c29c4d8568ff28c60cad91e15b23c31d3720c26cf1047986b399e608b38c098e5cc0af9164898e3fd750604c316e6383cc6188b6742dd671467f9820910c3224c12ac0c791660c911829b8ab2ec17728cc709118261ac66e85cd1b0b9b2e7888d98e2e6ba878ac62363fcbb0f32362be7f8b39e214a224ab3044942ce15625cc118e2ec596749d32c73432e4c5cd6f45bcc99632fab2811eb7b9a0fa59d7d24ad485f48f654ae85d82caad98f7048f5d4c6829423c895d42fa44a36112b181ac9888f2249d046d7726c13a4dc9b5d4b192210a13726c9117527425c4789d224c1674cd)
(br 74
(k 7 13 0x26e7589d30c5f9ba3322e44991b31422c8d99e10a55cf1157085384575111d20e92e493047972164488709d20dd215732ce3149308515f55d9d0c3126215810b395a2e4708c559459c5dc4eb3a575111e5990ff18957c294f31bf0d22be4991130c2e47f9730c53cd650bf17357d0b22c2aebe9651952ee57d110ad21442c8885cacaaeac60a73225ccae9260c533d6546cc7)
(br 154
(k 7 10 0x27c6e85cc5d9261262e64f982678af83e8c510a1d2214c1216275730628e911e608ce99157c8b18242d990e1274b3aae6384c85b95a2e478831c9d0c317b27c558c730567057cc719d3c47906d2ba6085c8f10ab30575314cb)
(br 174
(k 7 11 0x336b29a5165665672fe0b398e6e8d08d097265459599315730bb88db425bcc51670c55dd970c53a417b59cf30bbaceb9862ac6b2b5219a17233c66aae18266cb199618e55cdd05586198e6eae6c8822ceb0c50ab9ba32c9d0e109d374910e1214c71990c3196448bb196468ab1e4628cc88921426e46c559360b2538ab98a4884493a668bf8bfac65d4196c897f312b78d19635dc684b28999a15dc31d975cc5944444988531d833059d)
(k 9 18 0x18934a182c0aca11e3a46d4749822ee5943027749174424c65b6a62aea1964e818665afa65442d8d19d1ba10a60aca0cd444618bb0cd59433d5712617b1fc59ceb0cf55ccb18c32eb796316521629443d970cf2ed7316505daca6fd9d59c4959163c0f6594498f215624c6743b893594911652642c6668c121431a88aee32cb712657c678f329412e3e8608cd2441ba8894a61862862aae59418a3c88532d0b17721630c9d31c0ca274c718a1963cccd111196609de1675f4bd97703c8bb1821825289d24d7310a1832e6e08608dd18aceaca1cd137674cd122264334a519d304304639ba1821e66698a1ba4ea2219a2e633a6944ea4a13a2ee99afa6356718d4c42666098a6593e18f0cb3c4c50dd2ec11a67823ccf2ceb2859d6532cc10c50c332c5f8bb13723623c9b10b0c6538ab3343a4628859821d24e83849d03ca625283c90b31430c52982e58628c159414a2fce11ba4c98e1820b252856d652be55c8f05298af2824cbf0cf1ba6086098a132274628d298265ace19a31a65a6214a2fa609d24f8da079aca608758c3334334bb0cd0cd3ac24455ccd1371728889330c5cc4d8c51ba2e4749764f8758df99a2e65949997d3043e9310f131413e2e461b1e3367f8c0abe458274791725d99617718d57cb29860a71362b415abb91e618f34441ec26c7093a6584c44c4cb2e4568798799964e84d9224f84f84d8e127427cad2141ba4283c8c51826595613a304244c524cc711599))))))
(br 146
(br 112
(k 8 12 0x10a6786650f2bc758d30146678da7b8bb84f90a758d32b41862bc6d0c519e7b842c52aee5fc6bd732cede8cbb4acc98531c254d35f42ce5fc674bbade5ecb2b822fe1bd5957316560c2b67c5bd352bb860c7907f9962145910b1575dc559023065ccbb942173164a5675990b98b297356ca116635eb18b29bf336b382caccab618eb38b2b2655c3fd636745cc67cd4b3a55cb1aeec299a16304a9b2c4b3a2c668d851c35fc70caf855aeeb98365c360c5cc19e858cb2bc5ccb18658af42cc517d06caee9b822c57963284c730c30cb916519915e3dd732ac42cd365d5d)
(k 9 17 0x6398a21d730be97a2fa63cc559c5f45c8ceadeaf867cc08af06f5fcb18af98346cc30af98f2ee618a55bc2c6604b79865f811e2bc5198619eb1a6e0d36fc4284299e2ec36856cce93612a61b4a8d81bcbb89b30c5b96f27430d612f41372c2d28af8af98e0c32845eade2bc5bc5bca10c7142b38b7ae6de86053732ed2b3a4e8c197319d5dc5797b09d5bccd05e96f674d33cc57cc19731bd11e65d6f15e2de69aba2ba102050ade204f9274ae96e19a5286756f0dfade63c63da52dc34a5baee5e82f5811e6498c78f31664f82c20de4891e1f4bd07d2cc5083e8bd2e45285089b1772ca5999a679ee6c82de4798213a6282756f3cc2e626e4897a0244c358cbd31c2f4d30b1aee5d8c996317d17a32d7717733631e142cd986ab863ae66099e336336b79770a158c2de51851aee176b18cb3fc28c5dcff27c1757044d9422bd371fe31d970f22ee5d855cb18cb8af5dd370bbb2eb78174a131d9d18f18f336b796518f2ee2eec2aae31e5dd6323cc3032eb7942619771731975bcbd1732bc5bd7b3cccd3bc2cc998cc8cb5cc614ce95d3642cc334d911b2f446c6698ac18c78284cd0d33642cc334a12f56f066ace4f9e619b56c64d6704face16627c2dcf35942ce4f9420b3b2ecd8ceaee32eb297a669fe15a23617a60846d9d23456c6095a658508bd2e431e698bd3141725e85fa366c830537056ccb9429baea2ce56c674ad8774dd991671672de60d652ae3648f16f2b68d860cb35842f422ca131ccd30ceb))
(br 153
(br 127
(k 8 13 0x728c68e9604668728af0cc9bac0b3a1d26cb22b785f4cbadec795e3648f1b2c88c897626a6eb22365811810c0b2666d9d7040dd1b24cb22d7830caf18f6445d8d96a417a23c3946c976ce8c8b02d18274c717d3047485e9ca2fa7087358f15e668578c1365970e502859d17d63d97374284d90d90bd156729760e909d284dd09d365811c135e674cd615770dd3120dd31e61b223222cc32272976bb8bb83659d30d970598c35dc72daf32e60cc7863ce56258558c035982cc98618637466d7731c708758758c337470a220619d2c082de5d4dd7346186eaee0c131c95674bd19b34e0cd2ed773655b)
(br 133
(k 8 14 0x574c68abafa0e11ca15ebe9754dc5dcbab1e60cb1b3a05759d31ce117734c55ce51962ee6cade16f2e43a4c11e232c668ab96f057ade6985598f2c65ec34c284ab5bccb39437e33a2ecb75bcd9644157196d795e63c664ab8c79ca698699e21633c467caea6e26e669b233274b0a2fa17d17d2acaf0b710eb79ca0708de1c3674b75bc38415e5297e2bc5dc9d38460afa0fe2acad19ad798e0bf3843858f19d1663856f34c34c5f9e213e0e15bd5d3642de6995d3a573)
(k 9 14 0xe5050ae6cdade19d3850f17e2de0a15bd733ac3ac5ccf963c57477c33a5fb7e43d7d02ce72b1ebe91e0508d29c23759943cc703a57331da707b074a1e6398f4dc66c4dca166cc1859983336638cb1a6ce8cd8c6ab6d483e58d1ca302675356456f06595e31c15ebe9a617e574cb2fa2fcaf0be996668c0857aded7b324e857a6ece8d789d5ccc706649d2bcb79a6708b79e21a631e5bccb05e9a618f65c63d8532d7d067d5d15d614be8ccb5e5f8665a530a35ebe95eb985f4cd1971375bcc71763322bc0d26397a5f826caf34c0a5184bf046b32294af2de65b3a72956bb8b78792845788793a708ae8bd304788709d613a3ac7899a0ab1b931c9b95e2e64dd0f09b93ecf8e08e90e0a6ece8675bf59c575915bcdd1672c633a31d6f3642ea59cbd1993ac748e15bcbab3a26e6682ad6f0ab5d49b9ba16370c33a4fad25ccd39371bac2859d6919726eceb9a306b49c3336b79752f6c6831ab39a633426c989de019caf59c9d374274669c2beb1e15e15e9b96f0be850a6e5bcaf27434c15ebe85f4af6749d0991372742bc9b92a2fa2ba9b942638ae97d334e10bf13e18a2226691e75865c604579636153719b5bcd906c91e1823653706c8af5bc23cbd31ce90cd18f2de698b19b278aee6185584e8bd1babe834d9931c37411ec29b232c604ab67c35e5d5970baa6ece98d1376158f0bd0eb374668758cd63c5dcd90d31b22fabb8cd066942365a7066b3ac7b22b78cd82bdaf5f4b786456f63c332c69855dd571af19f4dc374285911b235e57adec1866850ade63c304d95ec31c366be9a61af15619163cd35f434c5f58f664af00f2659e2c786e86099abe8ab27c63c608ab35e34d6f59cf3)))
(br 174
(br 185
(k 8 15 0x1e6af8e782ed8357cc31c167cdb8f1b5e60c38260d9f35e5db320cf60d1b2fabb84dccf236146c18ab0cd3cc698d793744d9b0639ca3641cacf8e966470d832fa858729831a170c57cc1976d38bf8db8d7b32bb8d7b0618e33c89b361861e5a75941b235270470d9d38433e508c1b3a72860ccf3a50b0f79e60a71ca31d1333c22c69a16cd8cd8cd99e3cda71a13522bed199f0d49cf33d9b0bb69cc35bc39eb28678638c315634e37a438cf3cd6f0284f30c71825199e10f33c9f0779cf33c4f95611643c33ca31d661a6ecd87590f0ef1a10af06c9c24eb3a09f67c2bd0f664c30cd35215e8799e9b867c31cef4dcab1bd2c66642edcf69c6a57d5dc19ecc9c360c13e9b82ec45a6e6782bce95f439472caf18e3520a173d9b33d6f42d97)
(k 9 15 0x8593719157cb18ca83a45998212ab1b22615830f319e37abb8b7b825fd372f6cb8cab061a965d631830f99634dd776146bc6bc665a560c15670422cc13cc898798cf34c19e365a919937a704dd0dd304c30ccb76c2b36b3aca3061af2eec28d7b2eb18618cd9bf57d911830c30e50ab374a16456f1830e1b82cd8795912facb98d19167cd28cd8b2b821bac1b321fe2c6cb8beb063766959b0c16658559d110bdb223cc859770e1b0a1c3615c93220f35bcbeb2e2ce1e6c2830d6f6443a479b860af13e7985f53716f34ccf65cc166d570c497557c1c2858c8abe0d9645a75bc30ad0aee3a22cc2bc728c10cf16e23470d0b364668386639b261b221d6332dd86c879d99695bf0d918605e92a7f999695c31f31c3176b78384c746daf59c394176c48c33fc3ad991992fee18498c31d68dabec183fc46dc3061a361fe0e946cc370d8359cab83ad8318d3cc394698c164460c31c31ce198239430c408cf3359123c3cc21cc32168987f8c31a60e542d135fc2749090b65d6f05e8d92be55cf317505193abb8275772ea35218666ade7997f65c2ea55c8f2eed18394274f35bdc30cf11b5dc578e516f5d45dd7f44d3766c5dc72d3716f70cd386bd8334e5b82de15e78d974dd77386618b28d38d39ba618595a5186c183659704c976d7aee7f90b17705db22b786c9c360d5f58d9d))
(br 97
(k 9 15 0x18a18a4c4ad0bd1de1d665dcd1371deb999a2620692b65e98a698604bd3a45bc9b95b0ad17a56c31d6f34c1125e85e99a7581425e98e1f4e9674284285c119f67431c9b813ae6942cc8da1422bd211613e43ac3a4c70a13fcb097a6e82fd9934e66c58dc304aba656c60cb18789bf364bd56dbd13737a74ccd05da6e60cad9ba62831ecb8cc8d956cb99576f431c7f9ba748cb8e19b555cdea621fe0d293767d5b5dcc785dd5b2aedf823c5fab626edf97f42c26ecfb06ceb0a1a61a6de85084eac26e8d28b091e15734c9d0eb3fc2f4f16753502ed9f60c60c2e6638da749630ccb3e6d4dfabe09518239a5e9d218af28748d31c2988ba8c51c233e4e84dd993aa2eacf969334e1b3ab7afa17a3845bc5788d13a6c8ba98307095ab799a2ea06cb22e9ade55c12a199674c899a3756f4dc2ec38599066b3abaabe508c18cdade1e22fec78d957c5bc57d61332ab8508bb15e16f55c08ace94266827457ade6ca6e6286456f4c419d0c72556f2bc63c69869abeab8254c72842bc34c5791a236c29b211b5bcaf95b1165d4bd3a58d069b1a0c73a46995a33a0ad9976348d314569e21e63c49d056b1a053b0ace85bca143c614d3274e103fd8d2361e25858519d4848d1692c62c256d8d274d90ab8f912a7087898a3a57d0b08af2de2b618eafa3658c879b216121e6c86756134c9118511b0e92bc32e67aea3495b185364b1858cafb6656cd31732ac236cf9691d55bcb1887aeace9e219d63c2c27c99d364778b79e632c9d2f4734176e6ae6644c285f56330a2b657d9f069afa595571215bc244509651123e5756746d423c7d15a61458cc1863d975ccafb3a598b98b9846c9f1dead8b08bb55d850a11852b647b3215e364f914a6281769bae62fe65cc197b13755c2ed995943e428444b32ba8ab975275c133595)
(k 7 12 0x10b38463c7299e34632e21c9bae61b2898ce9a667b360ceb265ccab63c3642bcb28788e128ccf0953ac38433ce52ac594ff60c2f419e5eb36364f35bc274668e51a60c2b36c99731612e6d999e10b34d8f06c93a1b25e9e6ab85d4216658c7394708d909d34d9d0d30d342d7d031ae61f2598d333431e605b30d968c3857f6355f))))))
(br 173
(br 154
(k 9 14 0x15f68430ed08c3899b4ae8aee1fe33c69869abed5831d9b3062de85b722ee57c1e2af98a2be30e372769feb3857cbbade66433657c6914a655d1674cb0ab19e1de698ce9d61866ea221ca2163a2af98e0cb3b418e769d25c830cbd0c53b4f11a7085b3acd8af8d318e61842da733d6f5cc1d6d59730bd394678af87799f17b57d731cf1a67a98e1ca6343bcd319e31a2e6bb9561a61827a8678e1445ad0c693333ebbb3a0c699ecd9c30e930d5f1de1a93b59f5cc2dcc190b0ed33c5cc6789357cf531d9906342f59534c768e542c31a698cf0e91c2619ad57c6546adad1da18634cc395f0e8baacdb3a2263aa699e3635775bc3945e860827cc312630470b5665818e709962f43acc10cf1c272b3a18e32c5d9ea7faf205cd795dc2e6bcabe5e87287093a2e62f23855f32c1c24eb0e074af2af869b0e5e85a86ad9f5cc1964e8cf97aaf865b0ecab3a19617a32cc3375610618b999e1bd33267d9d0cf3d4c7173585830ab19634c0d33d4ab1331332ac3d421cb734d6f0c7356444abb32cd8cf0608ab9a631d9b2c26185e85eb3a1a6d38ce9960d355d991990ab31cf56940ab31cbb1a6176678558c30e95fc5fcc71de1421c277850986cf81a6e798e0a130c55b3e67b321ca2f2708618b73a462ac2b9aee2ae2deb985099e0cf5cccb0bc97a394629a61967685cce515734ce942c3745e4c730617a4986e86ea2234a639861ba33cf503acb530ccb3fd5d)
(br 175
(k 9 15 0x1a51d55cced30209d0cd196768f11d1385790bd0b79eab48f134d9d0365831811e236470986bc8d36b41261c214a658d930c24cd331430c6999d61c5cc61cbd3a40773d4708e92dc858d385db661ea222cc99d30e196d5b464984988d99e236708cd66478996356126295b327d990cf916cd9d63866ccd30529d23ac769892ed730e2b3234c34cb98cd0790bd3b47899619670b5617a17a664a519a3859d0930bd34c5289d18e384d930d791951ad0c308b3adab035a36b6661a3613a1d65e9a6bcb021861b2306ca97946c30d871951ad61c5fdb334c1a6274d90c53d488b46b4b1a19b3ac31c748f133c2c2728c50b99ca638f119e18e7492616217a6784e8ad17a49849a166985d8cd0e524c678759961ca33c75868cc719649b6618e2ec668cf10b1d662478996b982dc58b8a1ca8883a4b10c56547cb666996a1b316e69a4a020cf531c31c9360c42c758bb5cc24cb999e3321c15e57318a2e6d9996768789810639da2b4e90c09ba334a104988b3c4608c70c73565cc655813a43accd075926698604c7374bd1b33463045a8cd06d16a3322e4eb3b42b44844f8f27899661aea37e23619a5d472b2ae081d6ce8ce976df85b8cf18e27ccab82cc83a2e0961654b507699e385250d6af65d43b46b4e16942b45ed9d3943947047085c99e768cd6657930e1c1314635250d39da5d82c2d99766ad950bb1a77046cd7b0bb33ad5af219d1c13b579665730c396e33a2f4ca85b8c7334eb0d68b72d4634d909f3343ad9918e708695d33746041c28d84a97232cb533217a17a27ccb3ac2f46e97633213e658bd19926ccd17b167604bc8c109b1ba2e575093664c73b4c319531a61c24cb98375c118759cbc9a72e65b867579173655b346c61c2f4d6af2b0867466b6630d9934d65)
(k 9 15 0x9b89b98619acc861ade1b2332758bd1de1a661d6f0ed4dd8d0e51d61de619fe1a61da6784e98634e1d661972266654734c89dacc818a6698630630ccf4dc30c3a2cd9d67faea08f0a161cc31792dc69c5cccf0a12ce6197221e1792dd9b0d317333c3acc308796ec3972cc8658cd9867faba058da705586c9865fb0ee7813e6c986332638e56fcb70c716330c8d8bcac2bf83b463b323825e4dfb4e5a4665370ed0d95e57305db320ed6646098e5850f15d19331c31ced07698ebc87695715d0c69da92ace35abcb323e6306518519869bb366782367097321e519da638e51963bc10f575a134c5cc17a699de3744dccd3bc1bcbd11e1964f9da1da364bf09b89f69c17277b32889862e634c34c518508bd30cb98de10618626d63083186b98cc8ab2365cca33b42ac1065cced2ec06931c659da618409a6d98b98518ed0d930d37444cf1791ca15639476b320e15e462ac24dc384445951733362e69b9995741366c8cd9469281225e8c72ec518e53b4cf1830e12ac0a33b59931c69866ac2878b099b5fcb75dc1ca4592508519a364156409a615672b421b21a67296e18e19a708d31a726e61cd92fc58469c7298ebfa1633a59c69d790d961c5e4498d6b4ecd8695d70b519a0dd574c9873694499da284c72ac106d299b17924c66cb70285bf16cbc97e75831ced0ed1a52d4e50b5364bb0dd1ca04f9ea5d9b2c3b0634e2d21da678bc8b53945e45098e16a6c97605b9b25db0e30e65ac611613e35658c8f33430e6697631c2b45083c84193723d9b12e2fc1dc418bf32ceb0c119a08b66cc399634a639da1a530461d6716731c27cc399a2f6509ba182374c38a1364c33fd65)))
(br 154
(k 8 17 0x6755f2ee5e833cb50bb99d33cbd19d3cc6750b6543a4654528bd674c30798e1986ca8e12742ee709ba1e257c758679a6cc9612fe61434ce933a08f3855f16f66c34ce18f1172c789d30c1e261a1619e0cf34cb52160af2d423cd330c0a3294cf0bd34ccc9e21de0a130ce127436667832d731a6859caca83ac15e5e8b53c46389d654f30b39a637470866d7f32233ab9aee11e2e611e698bb0a532ce542c32c59cd33cd335f424a678c517365c10b39591674366698699e6b38af90b62c5f4b78d19bab08ed60406986990eb7b362f665ccdafa7986accd96130c2fa31b160d32e42ecc71a513a584be986b9aee0b9634d59910bb06191ec8ade19130d7d0d598634d7f17d2e627c498f362d5f0be8f516f62cbf9a632a748b98b999634ce542d5d)
(br 175
(k 9 15 0xce8d09793d430cce9e21a6708384c30c333c659da1e22c47c8c332a0499a6c5b461c23745e8f906197a1b27c8f327411e4a84789d0c32f49336663cd358426e54823ccd22c618d18f33560ed68cd597a3466adc12742f48885eb1e69af218a12a176d98e933a6187588883ad77295730e2b46618669e634c19619a6194a1d25d85d9a6d9af22160cf24de319530c798798c30c317663b6676b32c68478c88859b32ee6657933c16a679251771ca6248587297abcb161b378ce58d9b5649833d791d6499cabcb562f2126d59a60c7394ed1ab5ec3b5cb1d919ed99ab3c65890b182d7858b86bc8c49770cb42ced665731ab1251773b4cf0d30cf1d25d8d79b3376bb9895e419534cb517624a678c70ccb5e70d790931c212e21ccb19a76a16b185e4664665793b4cb0cd33c5ccce870d735e4c70c70a532c66827ced33cc11c31990a72eed9af22f2d59a6798b99632fe2fecc86ccd307093a3c447b5638e6d4dd84e88f6ad631b16659d1ab1ab5fc7a5731cd6643e5913a46cc5cd9d0e170c675bb0e113a1c2304cd28417a32c304cc99a768d58c13ac6cc799a6385d531ebc986be8585ab0ceac20ed675990cd1993b46c8ce97d385790605373057f6cc5dcbf8d099562cce8d5af2316be8bc8bc98e302b085e9255f418ebf986d99a6061afe7699d0c34dc2f6bc97f31c1c26ed791793b59902ec933b449418ced0c724ccf17d34d8b58c332d99ab0c762c182768cd1812f5793cd650c119116f5e4ed0d18cb3b5992fa1793321c2c5b465f49319b31617d3850b04a8d08a75bcb2b16342bb8c5afa0e1182c5af26784996f17f5f4c334c32c4f8bf1d631c33cd3063a1634dc30e1b422f276867d795f4c30664cf5dc3b4678c742c3b42e4e930cbb5cc4dcc58cc98b2e431c13e639826645e46858b2fa69b8608b33c3a45c98e1995e4ce98b3340c35e57333a5dc3358b34c793cd5d)
(k 9 15 0x2bc668b798e30a2fabc98b1de302b79a61a61422ba6698e0cd61430a709b31821d631ccd0bb3b5795f42fabcade6181daccaf20d31dabcb162e6182bc82857331cb7869b16ae8172d7ae664419a3045d97216263834db323c34ce55e42ec574d362d7d33c6744dcaf18f3045bcbe98f034d7d63cb96ac31ebeac614e23c5c977069aee2ee2ee66b3a59d7d6cc31e13763d996ccb19da1725bc74ccea6e2de63b3631e195060972c7bc6c589b9ab30c2e45f5772f22ee76ac62c25e428c6988f63c16129cd324d930bc89bb1e618b39770639cd5e58b08f5f4d36cc4dc31c62d11332ae98269861b3a5f44dced17d16734c9b85f449a4a29d8b6cc614beb26cd99e18f1860793346c99e9b8af1a62ba2f2d98d999e15e6c8d999a07059766d5d19a6085e4ae98226e25ccd3b4b90bdb4218b1af59cbd19ad985e5b35f4bb8889672facd866d811992f23c8cdace0a333cc13b4c73cc33417a6986398f32658c5e42058b6cccf3d430449869b1e5f4f304095e3662f2be95d31c58ccf0af18e334c3047b1a12a568cd2ba15a5757d34ce1063af233c23c264b917929cd30d3574e504f99a2d4608e517632ced42d65)))))
(br 155
(br 172
(br 144
(br 206
(br 121
(k 8 14 0x1d631cd9b2e14ed1999364364c11aa33463a662ea67832429d5d3fc0cd2855d3bc32eaeb3e1ba1fe6cb02b98cb863a6665433d7964c3047b8bbb321aabab060d55d4c0834e59b2e3dd5d5fc364142e08ae98219e1826a8dd5d463cbbb3218239ba61993645e8cc99a186609120c166cc1aca0ad33c599eeb786181e4cb9aa6386189d364274cc99a03555d284cf19b18e99979305570ba9e218e19e459993346085982859715a45822c558cf28459982116788b786097533c3057f31c7b9aa19a0b75bcc1374142ae839ade37a2846387f9864e82ee3e8dd2dc224b29360732dca711d31c3fcb7986cc85fc9d182598f73656b)
(k 9 16 0x30631eba85d4f118e2ea5bcae98258c2deb28dea66ab9992dec78c78bb13e5799a7782f2ab98d63cb796318d3c4d90224b286f5bdcf37a2e6cc9d631e58c15e44ade6e9862662de3a60d923d8f17e999791bd2eaae9653ac1ccb28ef2ac4f82ecb29de2bc31a58c2855d3bd971f22ba5d4568b18b1aba6699218f254878ccade2fc11e5e98d07d11e65cb798d274f93642bc998b28f958c5d9aa0af634cc981179179635630af5d4f109f21e2fc579ba61aee1aa3321b2c68284d958cba9861822ca4585099a2ee1632eecb99a57831a5093e5d8cb8cd324ef17519a3360a1324c35cc2ea574c90c91255d4bd5dc0c3635a3266182ae9932fe266182aeae66c9d617329c5cc354af1b2999ca7f8b781eeb79162b655c53b2660cb1af2058c8b2f4f115b2ae3065dd63334284bb0a130427caf07911a6c8dd30c354b18c50a30a316f2c661942668609f217a7ba4a0c7346ab97738658d5d33c3345bc22cff0b2916679ca08b33cf108b3dc1de2344599e3546e8b78c696318d36458d6516531a669fe33ce52ec64c5cc77833cf764cd519a2e62cc678ad056b1a6682e6568e64cc5bc67966639ca31e1cc63d33374ab0671652bc3981f4c693a3359916f58c1aa45863c8b3345d46f443d7522cbd04899e3345698e18e6c84595e1ccf108b0a12ec62855c6348b2c6638284c709343d7504e9165944684595626cc11831bd2c6635652bcd50ad1122ca4d85793a2ba18e266ab8ab916de96f31a0facc963284cd3bc3342544e89b364dd30d6b))
(br 188
(k 8 14 0x18d01a56f58d732ae594a10ae9652842c6b293660986182274f3334ef05095730c2cc2eab29567298e1823342fa55cc798214631e55cc3334a10cd181634f10ae9823c4f70c114a2e4568bd3cc29cb29ca67834e66860aba5d57330219ab29d60bb15d5cc788c124c5ac78aae31a5e82b49359413e2b4528993bcaf1ee0a515aba8ba95d304304bd0ae982668f73cc37ab29ca6887b814e7b90a1f2b0863d6130c27ce29321422bc7bb12c6866a4a0e569c668f709299a625bd0c093a58c7ba3ac28604bd1bd34269d6319ab28609730b9b7a758f7574d9)
(k 9 17 0xb5b1a57464c5ad6115d0d95ad7f19365d810f71822d6d99635943246a8bd0b1b2a668c197519ad1865d813466255d0af0c316b0dd6258f6345ad7518d6541bab9abad48b58c695d65c1952d6b0b1a575811250d91d6312ba97a1d66691d0d0b026555d5cc5ac1caba95d2deb987c8eb65d652cdd30cbade1ca334688ba8e5355731b237a5cc65d1d2fac0807d5d492b7a5e89293a6483552530432e6a98e33c1aa999ca0fa66afa2ae0d513355cbbb7a27cb299ac283bc6cad68e83cd6b02ad731e6b5aea30a5f4ba9861821775bc4f8cbb1eba99530a999ba508304558cd1735dc68ccf3bc6c8dd0b99815dceb0cf8669de2d667b2e1eeb78d29a70c2982cdaca798cb836422cd530a79ae63acb357418f4cd9b1a15acc99653060beb92c096531e2ee2fac7ade19b33c5f58f55c55cba8bbafa5743345ad83594c165c394ab1810c95f4668bd0c35955b23dc10c708b2ec2ea618b8b1a15a634d13c430415ec69e267833c284c33bc1867795e668584c33642c21975ac9d161594c29b233c669f215d33cf70ab26631a58466986654ba95d374594574614b9a6604a9b24e97517a61aee31a186574d90c6975274bd2ca7f8ba9952baaf85cd5f31e594933acc50d1b1a65c65c68c654cbac6c18574c337e15e365252c268d7718357d8107997765c332bbac631a65d8359468cafb1e1b30ba99e4cd8f0cf3cd9755c15d3461c5365335dd8118157c30c5d53363c32eb198359430cb2aaec28ae8ff1831ee798518559e61fe5d8c09652ccd15fdaf)))
(br 142
(br 108
(k 9 16 0x2aeb582cc62ad618258c65d574956516f0c70c730c2dc61966b58429320b5986b794e1862d61865adbf5bc5d8b5aae92b3a09d714265791b332632e79863b5e2cc39e79c5793abca4a0a56f45e87c88519931c5ead63da6f47048530a132295994942f442af2ce8f69890eb0b31867c87c942332798cc98a92aca1ba3ccd16043147995f1aa3a57130656cbf8578f918eb787cac6345a31a32ae0a1674f90f90f96758f1631ee2ee56c57da3326e2b0a0a117a2959d5c4624d15e46741cc4eb123a43e43a58f2bc5c4c70bd3fc30c70d993cc7bad6c685984299d1a730a4c879aae33ac98b19850bd185274529f2c48172b896317a619d2bc86747b90a15e2f47b9322aec48ad9730bd1f22bcccade6246746058d32e5e5572c66185e58918268b4613a33a57cc7b3214e31e4787c8ff1cc0de10d8f1ba5788d870c6f2bcb18578e6b798615e1e6b7879abe5987497637e1bab78619fe5f86199116f182644f32ca638c79eeb58e78b996b68cbb8eb0c889f274bc99d3cc33cf70a31d61a33e4c30664b71fc3159d3cc2cc2f45999e7bade0cb8ccade5e4c317e2f24f8a33e5570a315f30c598bf1eeb1a4ad28638932e609968cbb0c708d2e6609862e65982dc7f1972be5acab93a5ccb88c28c50b9b0ab285989f65cc13cc0c15cc9d3ac3ccb59ee1d23fc2dcc358d5d)
(k 8 14 0x12209334455cb59632ee778b58b58cb922ab9d2638f70c099212ab99d60bd166928dd0613a405298e1bcad037b3a4a9d22b44a8c73a44e942618254a115727c5e8af375a36040c098674aae0bd1a530c30d753a46e98eb58694599e6688664c50d0ae60c313eabb2e1bf734c8b027480a165d8555cd51ee15f1735dcc93ad5d3040af142619ba0c75acbc8ab8bd0b59792e2ba9426195d3cc24a574cf07faba27cbb0b7867aae4596b3cc5d4244bd0bab1eab8ce851ae2508b8aba33a31ed18cdaae6ccc185eab60892bc508c19d32f25dad6136b1b1a619de16e30c22c17f63da32e6618478b29fe16f63cf32ee92aea0c51426742857930d8d079aae1e65dd73574eb05797930c08f5d4c697a798dd344cd))
(br 146
(br 174
(k 8 14 0x5dc2ac2f2428af2fc27c509861775ccb33342142e65acab08f30c30c9f284594b9b365acb28b5aae2eeb9b32312142bbac60c32846286d2bc9131c0bb95e858cf28c5ac1349519d0c71464a84aaee06d2546295ecc9862ee5acbf8af2cc5acbb8a30cb92a396ce95f07369cc358cd90af0af354688688c72f462866ccf05eb3ebb8678bb266b59821820a12ee6198e4e828cabb4658cb584ccb78638795dc69d6367431c65d6b55cc30cd946346146bb8c730d73334ef06c96b33cf70cd9a32ca0de982664c35cc3642444e8c130d815dceb0275770eb594b599a33e28c75ae60d15d45e427d9717a3365fcbb845ad6b299a0c55cc2f4d513e4e84eb02638668cf3dc604ce85dd6f3126145dd7909f6046055f05bdbd346ceafe4e80c56f56f2756b16f0cf99734e5fc9f2de4eae619e2ccf7364f3)
(k 9 16 0xbb05598ade86cd570bb0c3306594a32f428cad33cef0c31652cc1a2618b98dfb3a63ade31e5ac30d0b55c31c59455d6f07731cc30bb98eb19da1667b84f8c19462ee60c65d571832ee63c60caf5bcc33bc186b29d616528463c28565674345113cccd0ef0a31d6568bb827c28d6533cef1ee5e8bb8284ab9862aecd9770b1aaeb284f96531ccf3b42f42ac5cd0b18f2ae618478c7594ed3444446297308f2f459460ccd94616528d771653cc55c30a5c43c8c7674a10b88ce2ee4e8b29825e8c181f57727cb295e619de3dc5cc6f45ccff16ecd8b79e6142bb8798ccae6b29d63061d626655b3613e79860c31cf304d8c717ecea665e81ec4f98e88aee18e858639770f35cc2ed630bb60d65026c7755c27c1364f8f28884889d1850895c48b0c292230a9993e1b4a11a234a1a4244890488ab26cc109b2ee4e8508f317e5dc492f414e4887714a27c5e98e619da66aea30613ec08df8a10bf073285995dc5bc5086282e942c08cc8cc98aab86657758c6f18126c664254ccade35416b2dc61ade0e60ba61893604a13cc7b8cc8c09e60bf25412ab7b32619d607cade2ee204c7b3231cb716f0c6114a10fa0c607d18c7314411e2bc731e418c893e46398633203e8a2619f24f8f7061aee2de799d6d281d6618f30b33dd6f0b993eab8bb8cb96b6747bac634a13e1064e8851a73ad9d2ca3cc3cc10ad28b333cf707d04e8d2618bb9d63cc5bcb5826c7d33cf76f5812f4204284b1b0a216166284c30bbac65b88593ecc8f71d60a11660b7665a55bcf3334d9))
(k 9 14 0x5ac374eb0759810eb5ccc91731d66e93a2ea33a32ebaae6336bf97702e6bbb3a708dd2741c2275975acc717718e0a366c68c43d9b16f5acc3384af1ee0ad0e95ad9d1cd2f443c15a749866e8d10e6ae62e627cc5067942c284890f0bd31c75b3a30a27c618b98cbad6336d1b3aab9da1423441865e9d23ac69c4289d1422f4ce8878c727ced5e437475875af25ac68b022be60467c3759d1d6bb8e1ad633a32265d6b15f68c0c35ad9733c31c65cc31a333c66c9f3cd5717918e2f4c318a748ce9da2de65c5d9de1861d28597733c68433a50b2e6e8619972ee75ae6ae98215a30419eae8ad1bac08639762ba59a26ae96622c21e679821665b8bf1760c18e68598ece8604dd10f0c18b342cc70c72babbb3a0ad132638264c719b5759d0ad3458d2bc64c1935dccf44c5997a04598e8582babb8bc839aba8598e558eb0bbaba2f20b731c67aba5ad9d2cd7305dae6ab9ca15733c28c459862740af33cc305798a3a433ce55ad8d1a20608ad916679863263145d4c99662e6459a20cf22c19365d8d2cc31a619261753025bc8b31c66cf35acbd1af1d618e30c50aae5cc22c508c131413e30c30ca133d9d3b4f1))))
(k 9 17 0x2e57919a79879893146689250dfadeb590b0668538d60c12e466af21b35e433a45ad6509e64945ac332b58d94956333c5e43428e96b11d63cc69b2664ba85acef0bd3643ad753041de6486cd8f2d6cc8bc9b266831e5ad1d0f32f4669b21161e67c9aa179366c78f30d519e1aa5a8bb0b13225e4cd18f2bd6b3bd2130c2e22ca2ca669861d6bea4a24a1c2484484364f93326299d1d261abe1653650b0d5aca5f4f30eb0be8b5199334e11a33bc14ed995f3ac31eb88be9825d4e930c186c78708e92bc5d8ba9821463bcb533c0c5334314d131c3a4c105eb565d4b53cc3cc1a2bc99a85a3ab0817d66cf333c332b8a161de0609e667a42033a64b92778db9976f4ef19d655891b237521332070b4692b023a4c35ac32430d791b20a10d5093344c71ab0c1116c599e1b260466af2798dd4848aabe2e60bcb4649abe2fa8596b0cd8afb465cc930bcabe66cc92fa1c20e17058930218acc8639b20af65ce95acc317104599e302316d098e498274678498cf304e91aa2f266afa0c75bc31cef5acf34755d01823b42bc6f45c98274b12302cc986b58b9abe2f65fc33a609da6050b1893323ac32e60467b1232eb58c0afa19d30c6049f66432e34467b125f465d6b644c13cc66c374c30b999e19e2e4f30b930c336798d1b1e5acc96042d663c56cd19d2618d1865cc35accf077ad6b983a4c10e69162d463ca333c7584f96b31cf3625750eb0f91d25d4cc86e8d1b3a6cd8f30c30c2bc5a97533a3c47287499d2fa60b1e678748ce9e22e6728c742c3042f4f117d60462460aba79ac219e19e3b4f1030d5d1c25498e0f3344344a900a95acc36f55d3a48b03a47085e9e2618bb63c3c417d6f4c33a56b0e942caf07685eced3c463ceb1b12d668ce930c1d6cd96b3cd7515f0ad17a574674f105d972142619da6785e8ed18a6885f417667aba5c828c4599e2d4a53a4c15c535))
(br 121
(k 9 15 0xc35845e8549963245c8ae8b933caf06f14e043ade2f99609d30c5f4b09964f9d60b95f4b786756f5843e41f4568bd17d16f5acb52e4b08c08be9991915bd6b17d33a6453303e4b56045bd6b6549d5d43126449d1a25ac2742658962c1922649d5f437ec89990c8986be8644b52fab898b2e4274bf99f1892fa312bf9816fd61574d30b39922645c4b917d6246756106883e95a6485c47d18a3b4b905088b12e6189f3a46cc59d9b2be2ceb58a10c09a62deb58cf1d2be952ba816a7484a972d28ba992275150991423325c8584cc8fa62cb39921a24f8af96b336664b38a15642e415e5a9921724f9d20d12a4674cd97d1bf6bc7d0cb1a22d65cace28413227cb53a589574c70c09a65ac34cc4aba12a3ac33ac0843ad6698af996b78375a3181274688c08b69816fd5d5841866e830c7cb02698aeac2be82ce565bd064b325659d2c217362459cc95b437e57cd319ebeb0204e959694c30ed186284c909d27c3b4b58ac9a285aea18913e33ca90912da4c8b39920d631450ab20c95ace9574c706298b18b19e665855d412eba8b51bf27c85b023027c9991756d13a1332757d1bf18666c3364f8c33b41866993a0952758957416ab68b6ad634423e59d753b4ad0b89a5342ae86585ad5d33c59cd11dac48ccac22bab691a5c9820608362b393eba9a26185f430cbd3a40c33b5752da1da609a20ed1675d4c69a24f98e10e14e4f8ba9bf10e63c2fe23e5c92e5ccc793e768cd85393e5ac13cc357c2ea5c8a711a2f4312ba8fa2eab69a2658be8b5186578768c686189f16a5e95e322b68c68ac9da15eb6b321733b42f4c306959d1dab891a0d120cafada608608cab561865ad995f40c359cb996b2f4b68b99da186af8c09955f57533c27459cacada13a1815f56b31a1a2b6a1607d5f42a49d62432cbd068b1a31a3456d23417d2247d0af1a24689d19e2f4c334cf1)
(br 133
(k 8 14 0x2c2728b58a73c5730be95a11eae830459d75344344af07d17d2845e97333cf10ba87883791e609a27684e9ba6185c85f49d1727299d2755931a419752da106be8c9b3613e332518c30b393e9992e7881ca438fe2de344af0f127c32a7896f33d730d11ca19539573584cb0c317331a688ae9ba0c162462432ab98b3b12b785cd8962d751895745d45cd5d66422c5bd7509708b5ccc1332b88618cd93e24cba8ccaba09f304f10998c366ce19af09f196b993aac9da33237e5c9590de2e61263782957356533394c70b68c917a5f40519822a44eb12b7864afa6655d3d42fa0cf22cb397d5748f17d2e4305613a46445ac356c4b16665b30b6b12ce9590b91a2b085848f1726655b39415261858b1a0c96749d03eb2a4cc5bc678af13ab5afa036b22538b91a232d6d08f11f32cbd3c4d3)
(br 103
(k 9 17 0x2d42e42ea5844191e346748b79da619821c21de5c8dd05790674a2a3940e930cc10618e15bcb08c69725a85a9ca698c98ac8d1b120c12ead193e2c4a3058a4a69828daf1af5ec106608b88830bd564b695e665c305c4b90a162474cd9ab24f8bd1712a50f0a915e2f4d330cf11730af193304ba97a332b98689735b464d8d0c12ea768c9afa78835e18cc168c8f060ae61ecc728c2de4787285bd812d478b2a11e1732e4be8c66055d34c2eab08c10b534cd988a8e53320ae5c8b0b1631d732ec3a423c23cd35bc3e474ac211ebe82a4664ed43c20c7690f2ec6383855d34cb90e92b2346585af322182b99990b9b1a2f4af2da312be8d33c4c35dc1ca2d45c9061723e4639263125f4635910a71722b6568c496a0c91e2c49522b8ae8c89e2468384c71913c4b116f2fa7c9a60728af33278b260a71522bc589e2b9996182182698be9753321d221e7697d3043045bd5d17a6997217e182e185e9a618221eccaf67885bcd30d31a520dc3175332b998e61ad60769764f8609771ca1d23b4728729f25dae60c757418e74a2a2c25f4574574ed2e45747698e3e4c116a03688d3045a93e332332508932a417b564c12f41c4c73c4c3072ad61253c48d0c5ababb82b4e91522f46e9862ba70830cb92d4304f934d5f)
(br 97
(k 9 16 0x99b02608638284c098e608604549920cb305a5092ae64eabacc83a5151a313a878c15c515182c88ad98e674d1aea5749d1591f2b6b3608716d3259106059d31ac893a574d30ddaea2745d4346acb3a1926eb02376c69856bc564645751895742ea565a36744cd856956f0609894cc665b32e60dd5d591302be8c08c09d638474835e674b993a758604d32d42d46649d3845f4e957413ac49591d25f51504e9a6192748dd23e60ac20649592759d2da3b45e8a10768f20ed13ace98d604cb09999234d7d08d17a324e917515e08d644578bd23c629a27882f5ab13a33a8a8385150ed19b324c1043ccb1baba8ceac24e8b684798211e16a33a4e9de37474aea69ade13a0699d6b6b0232223c304ce9de374654e95d4b0afa2c25f45d8a91a616f1a6b88b88ed5d4b096a26604e91e699d63b4749825c8878d30564cb2f4196ac9612759d1671a65658d09319634d6d025c6089d2ea6593e768ce8b8876aea2ce5e8b39824b8c4959244304ba9521a35d4a318d17a5b4d30bd2bcd10325716acba989191664654e918134d7d3c58f0698748749813257d15d384b517d4541d211a2b45eade699820c78c899d18abe9de698879da3327093a0ed1d25a8bb2ea1913bc57470ade054ababe9d2698384d30e12a5990d32623b4749825c836aacb4a2ba698be8e95d4182dd8e1664304ae9751c42e68a8c10b5182ae85bd5d34c0933055d66416a5bcef5d4c90ccaba5f42ee67c8f15e5bcd315d3747693a6385d4e93322bc2f6ba9a22da15e4689d17a699e2b58ac85d8d33a4758ae9c21913a57d0ed1915643ac70aba322be93a3566045b41a6c8aba1913b4324e95d56f0ba95219660b325c8ba8479d609323cd317508fb025bd5937430475b322ba142ac9c21821bb192cc8b9afaae9753a4c70eb22a1d66085e97d3a56104f9925645e8c70d366427c1525389f3ac27dab32c634b69593440fabe8a117a634e93c55f)
(k 6 11 0x528bb6aceb0b10c71a32eceb0f16646489d16a588e51d22ba709a6498cc831ad1b7e1da6acb59736643c4638d366c9332d5f))))))))))))))))
(up (k 0 0 0x0))))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1.H4 := by
  intro c hl hr h0 e129 e157 e169 hne hav
  exact useT (by decide) closedS (by simp [e129, e157, e169]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
