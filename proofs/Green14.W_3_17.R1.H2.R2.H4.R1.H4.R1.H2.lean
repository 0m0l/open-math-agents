import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H2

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
theorem closedS : ClosedP 4 [] (rootT 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(up (br 155
(br 115
(br 106
(k 8 15 0x2b58d13f5e46356916f1a61a656c9b09357c26d570bd5a54d16e5ec62d6916f34d4d2a655c5ec4fabe18d2cd6119f32a5a4c4aaa091936136bda9a29aaf8b72c5831532ae0b117aa99575a4b08c4aaac8860c4d8b35ec479795bc60d695342d235abe33a29a47ab608f3229a8b094d5ed5703f89b56caf957041b3ebd84d55b19f2be9d9732f6358b3574274136ae96f1942f667d5d08d5dcbf89a8368d65756f15d5a49115f2f6ab8558b893657c5bcb760d552fc53467d9d17333eb7866cadadede8234234bd67da505eb3e33a26d5764c26c0f24eaaec09330469970bd57d9d0ce97ad2869b7a2be17a69a9ab48c98aba7666c66cb791e0af26c5b8b79760bd26d9762c5a4b31a55e55d564564122a696e17a53465d535a43165a43245b95ea68b4abe1762cd615ed2f)
(k 9 17 0x1a216925ea9847abe1315c4b4aae0c6aae59ac22f611e688c31822fa5faaa4685893513510a648fa13506d16f4d4d33053d02046357b2facc97eaa94d03f9333bd590ef0ef2f65faba2b215767d5d57c2be9f9550eb5645357b19116f2e6acaae13e5655d4d4c90acaba29c29c3acbf4d415d5643257b2342ba5f857cada7a5646b1629a9be6085f86348d16232457d7d0b3584aeaf606445f59f2357b2fcacaaa13b15e5ed5515528cc58c5956779a24e83249e9556345a41a6624abad22aaaf8345d512f30664ac2c691a2aa2b22b2b797b31a6493d067c97af62de9a95f0c5ab2ab992192192bd9572c54d1832c22aeac93d3042ae28cbd992ae93a4a857c46846af61de57d5d056cc5a7aab846aba9a9820c7aba9e9572b626a5f4126c5a7a15f62c5f3043045d48f2622cc9534c1be4ecbdad22be9f85d4c5a6a12a4ed6918b5f55718b1575ec5faba2baad862d7b0bdade31aaba6a2f6aea9a6482a6c597b5a45a55f2b62ccae85ed2f0b71a659a9a6895a1732f656d4d2a615f18f2bcadad215eb7b0607f0b55f4b155c2d2a98a995b2f6abaea31e55c63d6f05f1860ae9422f8b962c16a5758b26d5f18b54c2dd8313508716a2f64d8af63d5b4f413656d9d2f22cc19f5a55b0adad2b795719f1fca10cbade1912ac5989b0ab2242848f5a43066449b55c0a10d6d2ad22349162d591751570af5d44daf62a628caf90e146c18b49831530afaae9aaea2d2a692a17b5352f0bd95726cad81acbca9a2f2ae93a0cfa9abd80d6bd90a275353ac29abd95e5f8698c599b27656c26d571fc2ba5bd353ac4d4a32662be4d5750bb1a610a34c9b146b4ab2648979590ab2f61695ed3b17b3225d5570afab255cb7971157069916b4a9a57454d7562c2355b23c0a3534abaf634cb3344bd))
(br 106
(br 172
(k 8 13 0x1225746997e2cc34c34d6f26c324574d2aba5bcbf8f23249d1a662858cc716367c575810aea7633a4ecaeabe2bec5aae3222acafade6f8558b1095314156af84f95d314df5a431c67d9d2661361be9daae044b3a5e82c57111e6694d5a42d237c4b82355f23cab9860469566683f97a698b495e0fe5bb167a86385fb3e5fc67d8316f62c37cc58c709db3a5faae2ba2ba58c17ace95d55c638326558bb62d6926c33e5e53b2aa5fabe0bd1622ad8b34cf70d285a55f5759d15f2ae2d25ba9a15727c698ab334e3)
(br 166
(k 9 15 0xb086b43dd853c56f0f157460c2f4b15a42fcc58e32dc57462d570136cf99a1e65f8c59ee316c1a461ea5bade698b78b7869a460c4a4663d6f60c5bd5b26c1627184db165bb4a03cd232fc6342ed9f60c674bc9ab15560c559ee5dc3cc0de26cc33dd8b5bc56cb997705d8c362cbc9eeaea6a1e22245ccc199b3167b830cf737c34637c7bb1633ec7ad22e660c48d5b0f762d81027d8367c604cf9362d237d8b4fc38ccf8b99ee19acd830c5a4bb3dc6fb162e65faba0d362cc187b8618d362c9b55d5f02ae4d93e2346982c96e6681124d8cf91e2d24a869b1e2c25a4c9334f519d33e57c5b83598611eb48af9e25dcbf05f85a4bf30cf105f9e257b060ab2fc2de61b3e17708930cbf60c589be306192192294ab3342c4b738c1a613e2bcbb0d31692fcb786756967c2fd7f26c1acc319f55413e61b1691863d692dece84d91e09b5a5792aa62d233362aac19561360c348c52b3e1365a5b30234c327c27cb4936c5abe7b860cf10d169464868ad214a26cf74bd7b)
(k 9 14 0x166c68bf1be9d846b1a5ed9d059b1a08d3dd9d30d571835e42f467d7956ca98ce8694cd06998f3345eb3a0bd6f58356c63cb88c78648c55c53b32aab83162acc1a7e2e29dabec686341564ab222dccd18d60c2bec6a5e6145eaa6b483dcbd0f70f54bcbcb1a0d363c34cc90bd0f24d8b73345ecb318ab085ecf1033a9d8ba4782459d5ec1229d8c331434cce84898a79834c4ed573c57967c0934ed5f2b65ecbb9be18e17e3fa7630ca987b2ae4d8ab91a16e6981fc9b13a6f8699e609d8cfabe4f9922f6559c6668ab97b18b18b55c176172ab97f62c9b2c6136bdabe04fb1217e3125c48d4d57b17155c6a5230f1604b4b3a614c584e8ad172bcabe0b4b3a33ebc83f9691bec5abe17eab9262be17ebdb1e9d9eeae85bc7893a31a58cb49c618d2ec5a8322c79e21896757b19d1e6c193a13b5ec2dcde8892f63364fb3e13e274f357434a5a45ec368d1634ae91a1574d4ae93a6f97e09d8ab38c5f8599860794ec54ce31860de14a4f9be4daf61c60e35748d1ad12a574574df0a55c49b57c2ac16a4d99225426d2334c2744a83d84ab064d96e668068b129182fcab63c48cc35ec8d0a530617b60caea46027d9f48d7b63c5758926c24663cc1857b16b785ed8931e5c55d4d409b30d571575c45bcc684fabacf89195d0b56b5630d3046936618bb62d5f3dd55)))
(br 121
(k 9 14 0x26c5dab262d6f09d98356425450b16b48b4977173306b7863d6f3065dd8b53472cd58cdb1e16ec58c1aeeaa8266316c196e4daa607b07b2ec4d9920f25b8174a127c166648bb16e46aba14d09e97d6fd5b312b48564c5064ab666aba2b207f26c2b4ab32418b23cab08f26cadb1ea98d3860d550cd5659f35eb18ac843808d2fd4d60c9b6ac6ecf78b70cd2aa575bf2ec15a2dc1fcb1192a6963063dad186668b5554acb1616230c31e6697527adfab6b79a618d18d5545557d155275971534d4ac94d0c50652fc5645fa6aae9d62d21692dc5599a5644e8a6afa57467ccd25e3dd8b2c258c16eb1ab23221915a58b2b232e25ec5ae21debaaa6316ad91e3123bc6985a8bb96f17ec691a534ae8918812544489d9525b85a4c596e2b65f8519232ec8d0c313b2dca517f2ee1a6b7956668bb8ef2c65bcae93aaa8c585fd5515558c11ab7a9a575892cc146568c58558b791a4ccb191a5b8b194a16e2956f2665a48d07f2ad8b554186aa97556c48c60cb75842d24a8aa94a2c5593342ee06d2345dc9d2fd552d225e30c528b15657d08d0bba765cdad05d0a3234cd06490a3424aaea09d324d297d5655d314d1)
(br 100
(br 117
(k 7 13 0xcb96eb196f5645557502dcbd564bdad2584ad82ad590a312a2fcb72f6ae8cf96f2d22f65fa9abb811aab95b2fc30c166ce9632355907797b234bb8bb97ab485dc6197eaea760d392aae85ec2f46855d3bc955d42d25d4ef27e4386f93f0df5eca30df13a146146d69752f59154c33233ab7b161bd2f5532c22f6b182541ec9d0bc86cc9b215692f57b5352f)
(k 9 15 0x1690b495a6984ea9a2be30ca999a18a15a11a54ccd34d5d02de3354d2b2468af9570ac8cd5356f30c2ea3faa6699ea2d214d2beb497b30c2c4575592eaa9830c4bc2844e9863d85b8c354d7b09f85baaa186acb0618e5a55f0b72f62f66185b98ea993613657c5357713e1835352f08111a2aa27c3592a14d5ec9b30cbb0cfaee09f2ec376aeaee54d690cdababda76668bd85985993e0f613a19c9b01ad7b60c9993e6199aab85f4ae8ae92a2fa5749d3142345ecac8bdb224eaaa689de066aaa5857b2ba08d5ec146bd8f62aa58c535692b256caa8c53164d95b0cd27cbdaae19709b4d5571575eca360cc305a45a4ab93e30d8b04fb365a58326c62c335692ac2d2c18c196233e5dc9f0c199a0b4936c197e61af62ea24c61ab6af85188d1712d2568d68bda9a0fa28d8d60c26aaeaea13aac82a4ab10628c5385593e0c593ecb84faf613e60d5f17b1bc6193634e3bc468bd95234c2855f1eccd54c57c6345f4aeab219115f5f4ae91a5f84d99aab8afac607b1fc618a70a7306ab84fababd85685698a574bd9460a35743bc5ecaf93666860cef19157c6757b2fa6345645ec5399aae91a1536ccaf97b2b5694ecdf0146a995f2358d2fa11aac855d8353457ca9aea19109f60d310c68852c428c28d7b60d79028d5d5e498aea09f55cb32b45ec4f895028d532be58460d55634be91a15aba85f47d2c4b507784c45a59526d7b09b21c19527c26c7f5ec4fca92ad530870bd9564d8bb95317b60c5ed9b2b64fabe1771831535e55727c2eeb48b4b1aaf96304faf213e63cef57427c1ed570c6b22a995d5ec1fc57c5ec2957127c54d6115f21d572a53b334e3))
(br 91
(k 6 16 0x2b211aae95529a2b411aa68ad2ba7898605dcbd976469832660bb8b646ade0af2354d5a4b88b4aaa1ad1a2a68c1aaab79630810a323463aba54cf130c186a69593d4cd0ad0ad5ec54c5a54d0cd564f534c758e3)
(br 88
(k 8 15 0x56ca984e8d623c5095a2942845c4b493666abe13606717e4d94a2d24682749b11abeaf61562cc5f95230617e2845f4ac971235574d45f42725f46d06d335590cd54c1c16746d17d2f6b88b88baafa9aaae629be2f62de31c99868ad2ac94d0df54c2cc2748f17e2f66283693528468aae052a9ab786393356408b23559097af65654d5a408b5645d57b57c5653b0afab2b8aae2f6294ac8535572d22eaac942a999a7782a6ac86fd5909b55c5a55362c55d7b3bc3c4af09315b2a60daac98a1120ce4d99a6f9a6618e3)
(k 9 16 0x25e13a1464b88d15311a9798a25e5485dd550468da2b25e8bd93a11aae98a29a234a92fc2cc5495f05bcaf99a4bc8d23caa8ae85299a629e2688558ac92f14647827495146628338c511e5742945ccbb9461560de51b16ac91a15914a4685289508d2758b5542bc528a90c5274554a32fc276302af8bd93b15f1ec51b06ab85ecaa93d2e2afade2d22de22c23c37b16ab85788f0a52aa4687b9571bc55cb49532aa5085a5772a657c6b06726d7b6ccbc96f2ea54c5195d26650840862c816545f8bd5a42a6b4854c675995a451b1608b62cbbaba2de998c18b7b16ab91aac99a0a994a408358a994a176ac9423445598e778294792ba09f1691b55915906b146146c18dabe9422b60da285592742d25bd9d04e8f2be862c6b574564be8bead20da27d5709f574a32341835f45f57b1b455c136abb06332b193a08d1b4beab613b234ad97b574bf09d18a1ee2fc8d13d294b905755709daae57cb495d2fcc50c5234ad0a126a1421352853d2744d4ac89a95a468498ab835abe468378970bd8de4684d9264e8ab8ab136529ee608b794d04da9ab49572a603daae508c515216f2244e936528529560aab1658c60caa8295555bd7b2a60f726c35aaed991a157306468ab93a19b1574eca994216f60c5a4abb16469de13a35a0b2cc95d2845298aac99a6f9862b20f6df8baaa60adb7e21d6f15912a034b16b78a6ab61e2bd99a4782bd6f60c376b78b7b165ecef0ab89362cbdaa630669c1ac1ad9d1e2ad97e0c505f98a4686295a18a5cb061422ac28553334df0b50a10f748c1be7ba6a0ae19c4a97e0bf27a54d3523d7b1a913527a5a59f56c2eaad9261762f5590930bd0c517a778629beac85089b16948ccd05e85c91a3341acad19cf71592542549762d5f30cd3)))))))
(br 145
(br 115
(k 9 17 0x36c16d2f54d2aab385e85bc9b1b669aae0bf1aabd8bd0af17e1422fc0bf2343b97f26cd51b12b54d67c5fc534518bc92233ee197b2fd5d2ea17b15913658ade2fe6d85e8ad89b5bd7554c2fe649590bd1aa15a4d8c364428c7f35c61afe67c34d6f015ca3324bf17f17f2fcd526d9b05bd9f1666a9160c930c66c8f04397a3242f4bf9ae2b5751712ea13ace97d2c55b0b10d51863225f4b115b0b9b2a5fcbf3049d09d2e42da5f8cfab60a309b2846b8fe1865fafe5e9b6aba6a1aa2e456cd71552b622c5d97e33e62c19963d550ccb7e68c2bdbb386b3ab6192354bb028c5f13a5f9a20af2fcd55545545fab62aab485fac213a355595ec55c62c5dade35ac38c1868ab22fc61af60bf345895348d18f0bf15917b2fcc95bc30c45aa617b67c5656f2eaad85f8cf9590bf3545aadeaa83246b975186adaae9a8a68a691629a5d9532dd33065cd7186ad81352ba4693aad856ca9a6a6d9822b6564a99850c2ab65a9621350db5749d2e434c34d672ae5685b8ab8b6ace08f2b260c16a28d9959d6d56c0c355c478cface5fc6b05197eadaf6469a217b07f36d532ba1b6166bd8d359c0fe6d88d026d7f36d350c317ebd8d355c19f35c23c5fd9d142ac95d1a55d467d794d41fc4d8a30bf19f35cb391a11a26cb50c791a67ada19e2bcd356cbd4e435434417e67cd11924e82fc8d3541365eab217d13623c619792fc5946349b0a76757f55c33e55cbf0df93a17e64ace1b655c9b5757b15b02ecadb3eaeaee2aabf8bd97f56417f2fcc906497ec885f9912fa3225199e17a274db09d565574d413a5f85a89d55423d871695dc60c28c5faee59d5d0235555a57f2dd3b)
(br 120
(k 9 16 0x59c668254c92ce6986b45b58d2ca668b684099a51829d6d574cf16d0d75d4183324ba8ba8c7962b697f1832eaad9ae0b32d4588b6ab616d5ac5285187d2d662aea05d28c4399132ccf07baba1366a409b2d4d709b30cf73222cd6d355574d404db3e54c55d7f35c35a668b119f19f35c3dc9b16632d573556d16f5a459ccfab699862d5f2ec5bafe6149b2f235c569aa34455ca305fc9b0ad5b4698da2c655cb497b20418633e5b91e6895f2ba6686682bcd33242b466857af66186696d33d6717f09d67c9a85791a3126698f2be1ae2cc63ccf97f0cb55d350b799f3029ab0a196af85bd352dc55cb78772a65a44d57f26cd51a615767ccf2c54d17b1961671862c59d2ea04096a16a4e8d10628c491a63d6733ca30469462745698619e34c275352c56d56c14663c28caf16730cc517533c569575745741352d4cf5d5534e413e57cc30674beace6186199aad859cbb15609759c57c8f30c1eeaf96e18a578c58af8b7312b39831672542ce618af97616767caf96e15f2b5793dcd55740a318abe8be8be98a588cbb1aab8ab99a028cb2afa62aaeb38162be95b315690cd2b6b18ababe2ce142091625673155d33d3b)
(br 122
(k 9 16 0xdb16719e698c699a1b6c7ad202dcaf33e69af6a68704c29531652fa5eaceb785a8b499a0c92cec69a62d26d85ecd32fa1a616f2f666cc9162e0b1a1a6c08c68588a933589535630634a69526d8594a699a10e648669b629a678a997a69aae17e17e54830ccd15b09516611a618469762fe136c797ebd83c866ad23241662fc578bd3348d5b54d3542dac396b2ae1891755b57f54cd74cc57c17e3dcc1abe644d50bc9aaad869ab233e56c2de2da5bd9f2fc2d65bcaf60c7b9aa162a98579772deaca6609b10e5eada56cd31911ee34cc30468b95b4ad811ab68d61365ec8f354bf0b30bf34ccb0ac9a6648644ad9a6678549911220ac9915b49b66c658b697d56c1626456d2fa4e9ae2fa0fa548be85fd7d2a4bd17218d1f45e9921911911ae58ada4e85f573284db55d350ce91a0c317b55c5b4b916d2d48d0c1ab65842d56516558caf85aaea2f6ac85a85aaeaa997a2da56c56d672be12aa995a69816728cc32345b80d156c8d15b11a40ada5a85b815b5b4c32b2469a24e856c8d2a458c9995f0baabe2a42853534a2c2468d58ac91ab6ab632211aadaae2b22bebaaa65e9ae0a9172b6828c5fca134aad97b16d2f6b383f97b57c17b284a354c284b6aae5e9b69c85e455cbdaca0cd56d691ad15f2f666817a3355f5a4abb3a2755935459cbd82dd5958c56d6917d2d21655a4b199a2f619ab497a6355f18d26a1654d57d04dafe31a5f97d31ebd8bc97d57d5736d3b)
(br 121
(k 9 15 0x63ccf8b399261c3357f58c58d731635ac30e17f334db58c6aaf65a4b7a9a3062fe0d52fd6f0d50bf1a6b7a9acf9871591b60bf554ac9aabd97556c32423464ace2ce6682dd9f0692fcb7859c5b91e366176cf97e36667cc5afe156c791a6883dd7f30617e31ecfade19d31a46ace33e2d413acc9123dcc18578b559d6d1ad12a669aa16f17b2fc5fc11a47ade548316bd91a5b9a22d6344c918705fcbf4d56b0cd1352da5f8254af60d6f0ad95e26c26d8b05d9362fd9f5ecd553416e59c6297767c33e6a8c55bd594cc2b22eeae82f6aa97e68ac60c52fc678b10bf0bf0a133c34c6791a2bcc50bf1b6234344cf2942da316468b68b691a679a25aaaab382a4588664bf18319959cb52356d0bf57433eaa8468d127418f624a11832342356708d5dd5d02e97e1a22fc8d05496a58ada62ab69c8ae9691921624e82442fe59cb55542cc554bf5ec8d0bb82ce5dca56348d0c4b1a5ec9d554b89612a433eaa82fcb55f45549d2b219e11a5f97b574c534431e478aa85198a2a458cb72fc574b289f0c55a4db3343325f8bcab618ab38b3ac20bfaaa4d8c558c3340955eccd5556909d56461c2fc2fd6718f26d8905fab69a8578b397615e5982ed672fc62d8f5ed5d3553b)
(k 9 17 0x99ad657c2be4693618b57cab8b5a9a13ec5abe0c15b5571760e491aabad69a97a2e409b0b6ad661a6aab96a1361572d69a97a136a69622d66acbd825cc31561225bb162ba2babdaaa2aa11a0cc98246ad65fcd706b8bd8d622c8d17b5fc136488b506b1364eaaa5faae1ae06b5ecc797e1ad6b2f618f5ccab1aeaa8aa96e26c1ae19926cc30bf19917e2d4d75ad6d55d3308d04f15f27c9b1550c12d20fe4baba5b85b9562d258caa89f0ad17926caaabe5d85c89b2bc274af97b05ed6959cb082b5695e55d035abeab85a4b189aaae106bdb1a09ab1aab830c4db3abd96327426c468469123124eabaaa97e9d9aa17a26c16d26cb5aae29a136aba666a98e0608b115257d352f411aae8aead226aaa83585a9ae2b45749a88d4ed57157534d533c05f97b5348d1552dc55457caa8fe0af97e3faba061989255550bf1676255d2353b0b4abe1572be9daaa5349b354cd022cbf08d2dc18f5a55d1772b25a4ae85a56716962d5f08f0832fd7b2353b3542ed3918f2f6a69a20d502356b2f423caa9aaab8ab98b18b5556f4d462d3934c31e59cb486aabea68588284a504f98230c9d0c12c413a5097a9aaae2be058abe6093a182b183049d55c09b5b5572e659c55c55cc357cbd4e40fe0a16bd8d57c172af96359cbd8b398f0bd57d690aa98d14212e5e8668bd5a55f09f055b162855f055abe1fc4fb5ebd8bd85c8bd57d8f15f14216ebdaceae82745098215257ccd15f30c1064d9aa2f5574ecdb)))))
(br 115
(br 153
(br 91
(k 8 14 0x3046493a192276be9910ef5a4b997a0b513a0caa5ec5ada9f86453b1922e635ab3a7e35cbd5841aa5ecb684ecad2f668acea285a88d15a1a225ec596a5ecdd8ad5b44bcc79bb6356913a09d1d6648b68ad345910eb12f22c63ca30a31062ad870a31aec897aa985684e97a068b164a82dec5b0654cbd9772f5691771ae17a758a9b16316558354ab5ed870d512a176588ad17e1d6354bd04eaf6618599a2b9a9a1922342bca313b2fc14e18f63495324324bf2742fcc78c789d59c5cd6f35555)
(k 9 19 0x1464089f16207d1aea986b8812745f99216a5c8518b90ab1265f9591912fa5884e8588815f42faaa8978ab54c5d2d4534a985faaa0a3174b509d1d413a5790a649a22ee56c9f8cdaae1a21a2bea9a0bda5ea69921aea997a3162ac5185199228a534af0a99925c8bb17d1925e8bf2b40bb4bc588bf5a4b995904eab2aa9aa2722c417e2acbf24d91049b22d08c19915f45bcc8ab210e204694cc9915648918f17731eada726885157d2e42b22b2bea722b66b89f17d0d1565912f42cc618b91762fc5e8c12b4644568565993224e992316075b1e5faaa59c3669fac22cea28c9051897956688d7192a98554c91bb312be8b1061ace5fab65a82ccab1590ab2fc4b8b31552ec891592ee60c564c90bf63c9f15b17615b63caa8bb59cc18b09534bcb53540b12cebe98f15315363c13aa6afa9784bc479462aa534694e0afa4e847966ac82b2558be986aa8275554ec13abea8a2eead84ea9a5f9a21450bf5346f1952da16d2cda51a52e6d6ab20a693aacaaa6a856d611535a4275591691822542763997eaa82f4bb1460b2578c3534c95ec8d0be9622ae5685f856c9d2ea1872355930430e5f55b2c45c8ad8baaae644a68b7aa65e9ae17d56cbc82fceb19b2ea5e55b5b45b451856aeaa9856cb696f2fa5cc2f64eaf2cfa9a02383593ecf97eaa82de5ccbf14d5e411cd727428c538f217a5085789f1f42da4e90a29a2f48d09d255593245bc0f259b0e15eb98c38c3a9a5ccab8b92a6588ad8a698d5545c85ed595cc5b4b98c79892e25ecb9aaa1875b4b997714d5ed59234bf3553517513b15e29a554c58ac8abaaa2fab0a7630a2fa2fc4aaaa12aa69535ec9d0ac97629a578a990e5e9920439920b1234a99862e64ecbd8554c697d4ec45ace5f93a316186bd8b395a5183d8aaa762d25695e2a62b22b2be9694ec29a578f61591ad8b18b28cbd344ef))
(br 151
(k 9 15 0x316c297b09b063c9b1dede96d0b71362da519925e829c4d9923558d0ab2be1834ecb713630abd96d2b5530489aa1670de992bd9a50c917b6955f4ecb997a54d5902dceb54cacade0d50d285db1667cc95ec9516219256828cc78b6aa657d8b0ad0ad62d673445b462cc4ace5ccbb0c92bc6959f1363ac36cc35ec59cbdb061362855f18f0a13ad532f41a5274d68c584aaf65b456b0a648ac81fcbb08534a758758579363162bcbb5ec2e6bd93a6497a2be16e4d85ccaf0b4936c5af634a2bcb48c90bd2756d3541864e85f4af11a2b467cbd93ab68de84eaf6c4830c9d57c2bc2ad8b2dcd15bd4d054cc93bc2a631ab98c496a0d51a21665eb16c8ac22765cca9ad259c625652dc2e6a98a99b63061761a20b73458f5bc2ecc95858b5b43245a4bb0bb2f416962da51a53246896e1730d15a4bd6241925a5830d51832de694d11693258b0599aa345735b54d02e450992183324509360b5325730950b909517ab485e9911fc5a426d6d2d4c962cbb13b0d52e65d826dd30b53242d46a976c586486496a5e8509825b85a4c92e65f822c34a5b4b52ad8b3441aac682dc5c8d127426cbd1fcb49b6afa7e142051ace2b2af8bf9915b45ec2059d5f49d047aa62fabd8bd8c5adab382bd7b3225b8c5849b222dd5f2b417e4e8b317d167274af85599b1d6b6b2212228c674a6857d9d5f49d5ec8d17d0c89a15b4be91a18b24d5f042b165b96a688a6959056aa62b265d7319762c2b4b98bb5ecb71592a615962d6f26c62c2ad530b53162a6bdb2229ab9ada2e2316c28614915646d8c5856af6176b996e0b562c644db5b55f35545)
(br 159
(br 175
(k 9 16 0xb730a1ae26cae8ab0c95358b05ead2ad85b468b1616a6456d09b31ab4b160c91ad9d60c3224d4d51833244d4bd5e45085a83e9aa2f5ad04e98317a3065a93608160cbb35c2765b8d109716e6481f4b517126a6a82443556d4d5791422d2608bd2ec2b6c199b07f62c2b64e92616a26a5e9766bb3e5889d8cfab604993b67cb99aa1aac8856d8f1262dd830bb13b32256cc193a64af215b324b99832844742724e8b55b45e8d595b1762d58335cbf0b682b4df24c5b9822f42da62cc896930a5a85b4c893a284b48408a10f626a5d8b71365a97a2e42ec5a55b304d74f42f42d49d98b324324930d5a765b82b65cc7f31634e5b45e991142b48438952d4c909516e6b97631635c35c35a5a96d324bb0649765fb66b3835cbb0d297a2ac5d8b703f9a21a2d29621e45b45ccd164424c5e9722ae508c6850aae608b39732f22dac88bcaae1bf1fd8d1913064d9924e81f4a68892ec1f4990bb2c40f24a8c916e2c497056c7d1fcb917a0971562dc7d17a608d584f99135c645530bd26c9d354db)
(k 9 15 0x3558331ec585eafeb48b482f58362c1aab4a76ae8b486d939575731791911b6c593b58413a5883558331e5e4d5142ad97e2e42ccad1612d42cc6b97a1691311425197a2e42f4c893a6d80f4508a30912a66b8284db27429ab49a25e8ad0a99ae5a89d8bf0244955345a55d60c6d8244b4a9a589aa5bb1202749b55c2ed670ad15d2c24eb1a0af2b459c5f97ab49920b162c2764e89d95e28d6706b2acd13bc17f27a1aa2f4db18b6058757435454c1ae5eab62b69eb0eb28abae227a31656d875bc1572f4db15d1b66a85a8ad95a36d9f5cc5c4a9864aca16554cb897ac8a6a0c79aee59650d631e6b9624d8518c905197aa68bc8d71793255b60c57463c5eab69e9670a32cec99b315d04d8d72755b09b64cdb14d62c5846cd5709b1ae0a3324b50db354568c58db06b2c4d10a30db2c4bd54d9118f32217a9e9670bd36c0ad55d8f6cc13e5e8d11a138a2b4c909b354354354bd18b344344c953462c4d85e8d1534db60c09b34a648db60c59c34e4d9b760da10ad65424c3053d1792fc6d8714f39360df26da760d8f56c60c2d4c88bd62c3442ac3249b60c5e9621833225e9b6a9ad21b367cc881a2518c78c954d9162c09d1f4d517a6d86d98d19d316a686daba56d835cd6d))
(br 171
(k 8 14 0x2cc5fb422fe1865f99256474c59daf5f4684ac82fca7306be8d537c17a51864840aaa15536d7f1593549d0c92d414e2b4c937c9b060867c7f274db0574d1af2cf97e09d1925f8b10c92d4324ad09d2f5910db2fa9e85e85e55d274beab2af81bc5f55913d17e254ad3042f4c90ac94e1dd564c906b08d306aa8358aa8a126cc92fc9d3bc04f99eb2a7a2c44f57d0a136cac93a0e2274b112a1662d48d3042d4469721770bf6349d2ba1b66457d3245749e85893d5f4c895a2ba644bb861cc916ab2864ae232e3255f17f0c962cadafa27a0b54f57d08361c2c450b2233e62c30d912fe244c39466797a2e22fc57cdb3221b6ae85fc9d1822cc5aaaa33a62d5935535)
(k 9 15 0xd55c57f0b717ac481aa8eaaa06da3aaaafe17d56567095584a9af60c9564a981825ed591765e8ad59cef0c905eafa635671b610e30a60836cbd30ad28df4f42dc6db2212219234610ac297b694bd0bd8c16957d5655f0ad8c609d36c6f8c926c5f4ac91a37c8d2fa32432446ab236c36c6884d9aa3066497e2f2324355550af62c13e6d93d6bd355ec36c5f83e864b6acf827d7b60cb71c317d67c60daf2aa2fa5641becfb420af6bc5559f2dd7b0b72fa36d890bd0b497b2f45ecad17b274c90af1592fa4e9a277ace0cf9927785784ab865b95b0cb96e0cfad2778b7324274469ad5f434ebc8aab5a9a97e0df6843366482b4af5a4ef0bd05795a3043249d3bd7d09514632e5f96eb3aee0df2b42b4d1069d672b4c919f0b91821692f23e9766d84896930a5e5591590bb325673541c55ec2b2608c96fc6b0bf1b617e6a86d97d3447f02dd676ac910c91225641fcdb09f67d970c127a1aa1675ecc916c564912ec9d19f1422f2be97b0b3af2b485ed5917b36da50c58db2ec5ed6732432e176c5b3e0d0b165e57b5649e8beace11a4893a5eabeae82ba568284db15a565350a12dc2ce569590ad5f48d3042dcb90c10af99ebe96a0db17b564574b38afab2be93a19d5645b8644ac98316aaa859acebe91a2b4d10b70bdb0eac8b3afa16a564c38afb222fe59d7d33c19f5e457d7f2ce5085b85184e9424db0e2ce57d7d36cbd4e415f0b16442c57d2745b85642cc56cafb3abe93a4682fa77ace2ceaf8b72b4d104099e2aa166bd8be96757cd12d43165ed5d04aace09d5655f0912c41fcbf2dc664db35545)))))
(br 105
(k 9 20 0xb493928a3c45a4c30f10e333ca2ad606faf6ac8db04aace5f4c8959234f505f91a5a82fa368bf24cc504998a1261727aace6a86f956046ace2c58b2dc2b22c45495d314cf0c595d0a95b4c516d3d4db51428a1426d98a2d416e719aa335550950b73d45646d9673554d57c17d1e29e99e36c19eaf8db51456c2fd8309eade27a5f89e99e7885f9b657cc355c18f262b498737c10e5e8c38c9554ef2e61be0d537d451453d55f16f055ade669390cd33c2b54d0cf4f4f10df1065ccdb54c36cc185885a4c9186668b48cd2ce7a8ae97304499a2c4284bd12ab49b61673241925599a78aa605bb225641362fc4ab2259c2fcf50cd8b758c2ac2e49362cf707b91aacabe6a8ac832e4d9aa5cc2b58b05f8c59ee499750936442b45a8de1ee2fcb70c89aaac9eaaf8df30c19b58c2fa58ab66f858d9b2b65f86a8c797d2c4f133c2b633655cbd8508a959d7d15d2daa998a57c2d25c94d04d8a92e55f2fa7a8af92a6da8a0ba2b25f4c791a2c455830cb68ab3d55f0b52dc2fa629b60a957cbe8cf2b436c1a55ecba9eaaf8be95f55cbd4e51f)
(br 120
(br 103
(k 9 17 0x66b1ab482dc65ac654c2a4c2ad69e86957315219a695631ab3360cd122b7b1630ac0abe3165e417657cc599a2dd675a54d0b98a554c5acc5ace17d27a354a696ed28634beae6054ae6c693d0b55f56b65c294614b89aa29a688a917130a35ab398b2d462c3687d05a9a2468b58b1b1652afaaf808d694b383e84591ab1b5e2e253afa62a8a0508a91ad5f0b13bc9a814a30e9aaca57d570ef0b157d690d7abe2aec8a8a4686a855cafad23362aeb48abb0e57d65234aa8b29672f29c859d692f2a2b3a2c62be3146b42d57118aaf966b387b1466891a0a50f646952a295b0548c6a6a58854ace3142c454830d3528c8d55c4e46283d8629a218a58a8a0ef30404f97ecf89a9865198a18a0de5886297e54aae2be554ad8b8aae2aa548c59552b69a8a2862aaeb396a36afa02fc478b33bc11eb898aabaca0a511e2f2508b33bc332ab98aaa8468469422d62e2c799931430c3224f9661025c4b1081142aa850aa6778215552be5bad266811ac89662c460a6ab28c397d57c664a9035e40abe5a8a95140b557d7d58c059aca61d3555d811870204cd162afb822dcccad29e84886b4912fc0f655ca116b2342340f6c796b28427d973bc0fe448b585f8229563f85d284284c50b295762cb391aaf8478892dccd05589f15b4d4628b72fc234f719a6aaba9d83356d1696340c8ada588458c5956b9abe0c5336be8b98e5afaaf86a8659b3191196be962b6ac615205d2a45ccc55b446aa618a5f4afab6a28a282fd453155d0cd02957d2a5451772a66295f55c5cc57c2c56d58cae8c5aae11a57d5b4e51f0c69622ae5f8b28b8aaa58caf99a2be32e57cab99aae8b68538c5051aba5099a2c4baaa61463145745755f0c556cbf162295390cd96b19b199594b596a31e5acef0cbb1e54aae31ead8336b68b735c50aa69e817eab96d334af8a55351b)
(br 121
(k 9 16 0x59c30d5b17e1632755534416663c2dd63554cd05b98f17e688668b397e62aba2d22d2aa8578cd062b0e2b69a97b2fc3145997b63c192bdaceae8c786297ea29aa0953245a45758917960c23cb6ab62da166b98fe1672cc8d169091049b3e5f9675742fcb999130659d6d3145b41225faba9a9aa04db0e306cda9a3363146584e9d618a5b45bad6ae86259b18a2d45b866ad2b184a86a93566c9d2fc548b51624f4668668b516231eb4adaad9ae0b99835345a55d624575970b502ecf75348d1892d6b38b98b391a6a866acab68b396d04e97eae82ac8d334c53453f0b715d1620975b4d702d56d35d3d09b19616a1fcb71692accd4fd530cd035d871aa324bf19ab680d15f56d08d1aabda8a16d5153f59c0c32d42fe6193a6b8b38bf3245b41ec6193a688648a50528d230cb73341ec66b1e05fcc55acd719a63c9f17b0bf5bc1995ad8d4d459cc504d8e22245584493e3126649d5b4d555418735ca306498f5b4b106b8cb1566247f0c31ae4d85298a2d2156b696e6685b96f59d530c30cf9852c45dcb7b066b8bd96d34411ab68b70a316e2acd1334334a508f2b40bf15a7b8cd162b683698526c2d65f96f4d4d55353304ecbd8cb6bcc50c30ad19a6286a9362f654866b12a982ec538a29364f57b0538bf5146698ab18528ad19a09b3542de5a49b3245485396716718b2a48f3457b5352f)
(br 106
(br 157
(k 8 12 0x1712d263d69574aa96e4d43445695d2aac58a52d64d42b42b5672aa5b976af85b93e2be2bebc85d95f5549b05baba2baaf9552ac1795a45a56757426d552bc09f55d652d256ca28448a512a57c2946249526c0da4d4691672f6126abb3a4eaaa169514b895a19f136c7b56c486ac8918ab88458c91890c249af22ae1844d49f56c6256715f0bd92a3124889d55461caface5b84d8ad17957c59cb705e55f18a2e926b4aba5f82b55f2ba15d314644af91ab586684695f594a294a2be0ab99aaf9360f26283c97e6489785148d25c5f8b4aba0ad1693345f967574316eb9c55c55f2dc57c55cbf4d4c3)
(k 9 17 0x574b72b60b709304fada5bb160bb2dd731712babd9ee3562359116d59d5f16716ea9a8a53461cd295d2c616d16d12e2e8950f762d5d0953356916a1ee6443dc8d05fada1ee60d5d16d64455a6a13e13e5a4bf3145cc16d5cd9f57462ca69635a45a8235a5514b75ac56cb4816ab59ae46c3221167b9261693dc9b62cb7060c7b18316962c9b0b516e459ae4f86887709d1626b8c193607b2b56719a2c45a9ae0f762c9b2dc5cc4d90e12a4f97609aab64f88d8ae9695ac5b4b4ab6498498d72c621cbb0950bcb06ae8c526cbf1b31a321c4d98b2ac1fc558b19163062ac770ab0ee4d8ab8910ab5a463163156378cf8f70b760c26ccd1ec0915e4b716b59c871691ae2fc1fccd0cd62c9f32d5f0a6809b63d9135c5586b96eb6962196136316af93e2d20fe6596e2accd54d3f0c5a9a0bf5558328a1ee07baaeb686659f312aa8cfa9a9a87b8bb2342aac198a4f8558d688d1894d54d5dc51459d6d09b04d97e5cd35534b482d2b783c8c55acbf09d59c66aaa618b582cd732de3025e56b2d2a6853466ad609116ab685c4893344ab0605fb32b58b992a33225583275552dc27e5bcd71961ae2346245bcc326c61cb733432c5bcc359d534cc196af81b58d0b734a17b6855f6145fcb998b16ec08cf96f2f6bca9a066abe9f98d17b1a2a6ad20c6abe569690d695a126c68710a50392b4b70b89760ad5c44798646856979315af16933a644bc85355f614915152f))
(br 100
(k 9 15 0x2de35c30ca9aae18a5b51f18d1851a509d342688c2abe5e56f5341362b4214d1535694bc9a817eb698613e2de2de334bf30c2fc254cd5ad5509f186b485e59f2d25ecbf5dc684bc8cf99ab586b4cdb421debc868ad21a2bdb06a68c59694bcb3818719a4fadab5ab606b93e5183586456f0fe27cd72c416eb68ef59c26c29c619713bc17738c6b93e13a2b4c35b42f6c38952dc26cab33429ac5a5ea9a662d215f59d8d2fa55463455c645652d2468b895f2b4e30950a359d5d1552fc5a415727c9d155644bf17f2aa13ece8abafa08d3155d0bc830c6b5549d2fd8325e758a995f10e19f5a431eaa95f2aebd8cfaba4f8c68c78c7ad259d5d15d5942ceae96557c0a52cc5f8af93eb2813ec79662fc56ad215a2cc4eabaab899895095136b489d14a09f2fc27cb3186ab84aabaaa9de66a760b72da09b07b2d26b93e2da5babe2da2dc5944fabe5f858a76cf85a48d15a2a64eb222da2daa99570bc9652d55f0ad5a427c2ae5a5792c54d04a9d60952b5695758315d27616516e6babeb385a54d2f25c4535654bc1875ac2b43163fb3e2ca5aabe33e5b4cbad24f84d83fabe5585ac3164d87f57c9f35c166594578bf4ecaf8b4a5e778205791691691aea9a66316af87f15f2d4b73353f)
(k 9 17 0x59c2ce4097157caa84683dd692ca408b484fad660c26d711bd5704f8de2ae4e83c8afad665c8d1692dd5d036aca2f2aa94a16d06f5a45c426d6d66d53050b2a6b4b8aaa2de040ad2ab96f54c5a42b46d5ac6b573535330539332e6a98b482ec36ad22fcb98a55ed4d4bc294ad86155f2ce644b488d06d14a167316458549763164b8a714646afa9781ad2f54c17b5955709d2f6be8569575a45a4167634b491ac8828c8d15215e568a56bd675f5450b3b3613abeaba2fa2fa5fab60b733411e6698a177294b597d275550a296523459d8d0f72ce1632946d0872b57d0c595aae8675550bf5749d09d15a294cd57d3b0be8d08b9b1213ad297d5bc5f4c5ac615a2dc15666967235694bd4d051851ae6778870b99deb382b4b58a53bc5b99a23c2cebe9710ad0ad5356914d54d2f1570a506d3142949d5545f55b0a516ea697e999a225e2d40da628a692f29428c9793a29a4cc9d91a689d627a27aab8b5835eb58bf09b66d6d55c5f55b09d2de2ce18a2d4bf5ad550b105f9624e88d5353304cc6f5fc16226c628deb7aa657cd7)))))
(br 170
(br 153
(k 9 18 0x17d274668c54ec1ac66ad604e8d22de4099a659de08d5acb505fca509d314bf3ac2e2b689b112011ab893535c9f5ac9d826d7f1874ec32c4db1e5b8bd8931862ce63cb709b16e32d8304589315e254c305ec8d1ac9f5acbf3dcd5063caf17b2fe6682745baf619d3129db0e5fc1965cd8f0af5fc5fc658b6ae65fad67b9aa2fe7595614d2945648d1590b710e6184e93e0b723461830c5b91a32e19f5ad3517f5b49f274bf0b7ab2a98c18618b72344e8c693e306a692a7582acd68fe16b2a426c9daf64f99a0eb2342fc9d3440bf93a3356b27c1d6bfaa66b83f85b4cd27cd5042ada2ea2ce1865fb1a2a6a694a18604f9d626c8d0b9ad6196c19865f8cc9531a2ac93a32a1532741cc4e98627d8d35a4a831660c9b2dc4f84f8af10e54d6b1830f659c5ad7b2a6618cd9532f631a2a5672e29d99a779920418d22941ac658bf936618358b79362ecb591a2fe4f99a2e22d61ac1ac8d3144d8664c52daad9ae1832342f6469121764c96d0388b796d2f6468cf9835fd3512a4e9aa1593145bcbf196334ab0cd16d10e5ec5bade2decb98708f63c2045f4664beb325ec5ec3f2049d2346a8b79562de2de5f48d21c13ab392617f274bd9712de0c48d646ace2de4394a2d64ec334cb2dc05f28c2a4eb23421c558a33346a80d64791a2ac4984690e4eb1e5f813b59cad97e528234bf31e4e92e6880da46afa31a6a86b4d5102b686a88116b16e4698f14a6683f80d6204bf23455ad624c071234bf5f41ec4694a17d2348705f91a5b8234498a510e5f8b763c2346b4855bcd12d409b5bc8707f2fe4a84e85b4274a96448d12a5f8468ac93a2fe3f82148d08d2fa5b49d2fcd104d5910b797e61953274274950af11a5a9ae0c393616f26c509861762bc7b3bc2fc5d89b1ae5b48d3341fc5a8af0c693a0ba2356d2fc5c426c95334d5324f3)
(br 143
(k 6 11 0x6d9aa1b615b30cdf19e57cbd9ee2bec78db354bf15f16e09d2fcaf9b668824c5b8c33dc6796a04e8a505499a136b68b698a32a4e992a99be98864a9a0c308d37c5598a0eb30c5b856caf97e6d9a22d539)
(br 157
(br 100
(k 9 17 0x4a8ac9be1363bc294bb94e668c184f8a506f29ccd17f28ce30b711a1866f84f93a354bf0c51561fc718a736c12a2fcbe9d623a37d7b05f45fb227582fcdf5ec9d0952d417e36d9717730659c31e4e9b6bdb1a07f38c5f8df33435e71abeb183626758726c13e2fc851532ee59495142778778355a518f16e66861ace17e1463aa66b2259d7b6748d0851d625467c234df0c33ad7b16e16725425467cc1b1e59ccd3bd1d0ef6356909f15b06193a4d5972f60a92f64e91a5f856c9d12e6281f4c511a2a45ec8509b634186bd93a05f91ac68bb991275350df93a2fd5f37c5c460c3f827ca929d7b33423463416a5191a9a97b09f57c07d33ca913603eb0e5488327c27d5f334e302743cb36c1830c4d89313e4e84988e99e4286188d8732358d2fc2fc1bc1bd8f29c29c5999e31e274c18bf17b20c9f18330c13a33e4193ecb99a77aae04e93e758df1aa16e37c55c9f5dcdf32e63ca30631d60e64689f2fcc51aa38c55c4e87592a77b0613a15361ccb95713e629b60c1aee30665d573bccd0ce9de17d08d30cef6656715709f5e55f15f15f18f33474cbf67c37c4744699a11a2ee618eb2fc6a85f89b36c5dcc782fc7932e669de11a2d24a9c6c19675ed5d)
(k 9 14 0x57c9d30cd114533c2f63449d14a6d8574679c609b11aae9be6686f852811abdad27199a09b37c2dd7f2be6d863cae96e26c69426c26cb763cc3af628aaf9ee6a8bd9831d62d25ecae98736cc509b0bd9a25b86b4d12e2af93509b05bb0e2ce28c66b1e0febf9a204694614a549a229c628cd33cf3054814a6b4a958ccd33c6084d88d16e0a5224cd26a6a9c617f344eb2d42ba294df05749b2be6d99a19a678b518a5086d853a8a548a95f459aae5a4ae891060cab8dabe8cc95254b32b184aad255d1d0bb1693ad5d36cc504e8930be95b1e5351570f24989123413a3c84e92252986629be2d41e455cb18234a53bc58d59040ad25b9860a916620d57059aae4095d33c5ac0f24a83c91a285693cccd1972342357b10e758df1972be5ec6344eb1218a2c62cd7b2be6194a1be5584686648d2fe4e9de10a2947b99e05b3348e96e13a17763cc382d5675f48d0c7b1216a5b82d5993156304093a30c1fca52c6bd813a77ace5ac2ccc7af618a5ed7f09d1915ed775140b728ccd5a42f64a84a98a33a664c493aae9e6688469891993149a824c8d1992742b6c797157cc48ac86194abd8598bf97b2753537c58cbd83043893a14a3c88937cdb1832d608d37c5c4bcaf69a8de88913e5ed8f16e31e37cdb5745c4b1846aae2d611ac7aba03f93a55d5d04e95d55c60cb58abaeec691a9a8688cc9060feae8bb883514625692dc1fc5753516e06b186c699d09a906ae91abd81ac60d5d30ebd84d49f55c55d5f26cf7354bf))
(k 6 11 0x6b4ae84ab1a64831a66854b22649be2be2ee5598a6785ecc537c2be5585f94a6a8b5514153324ef5342acaf9b600da46abe618a99566f8b54e40a333cb51b6354e3))))
(br 175
(br 100
(k 9 17 0xbb09b09f17f26cbb31666a5e55c1b62a436cbd98eb196f2ae5a4f51c637d4d05e9766345a85a59d0a96340c36742fd8d5a4d5171594cd05e4c58d155c628bf142c8856833d8b55d9f09b00fee293ecf8cfaaec584d97e33ec2aba2d23166455715d5ec5f55b5640c6926574ad12eb497b59cdf05d85895937c1765e85d92a66ad205daf634eb4ace0bd5a55917b02d93ecf8cfaf217b675673355d0c31792fc142668bf33d573bc1f46089714a157594b49622ae1572ba4d8ab96507f1761c5684ad5749f67ccd1690ce84faca6697d55d9117d0d55742d25897d55d5938d3b16703d8644b73064d83d976668cb15625d692ae2ae16962cbc84dada13e6b846b225a85ac9d8342b6b165a9572d22d25a58b2b65e47f13b18b26d5716b1ec1ec2a56b5b59f27c0a92d49f2d25599a1652542ec58ad20d72f2b68b6ad25a85a862c9f26c27d69335830bb14a27c1fcab96925c534a90bc98b26c2a4558a51fc2ad69334db38c5b4a68bd34a1b66685db6217e36c5d8b2b065b41966b83e9b63f86b99ac684d83f93e13e644a916560d570d719f27c254db17e0d559c6684b8a136cbb5a42b662c26d8327c32c15c9b2dcb53d429436c7d11a2b42b4468cd1420cd0d29622b54d62cc898d0ad61432227c62b8ab684dac6c184b8588ad24d675a45b42b4cd19136c1b162d4d31a5946855d60d5737d3f)
(br 80
(k 7 15 0x1eaa293f05f545276368a917f4d44eca29b64fcc537c17610a5885893527412a5889d26aab8a912f13f27a55c9d047af65497a6d9ea1694ec5fd5729a6680cd5a462a766184ec9b27e5e9de1733bc1793bcbf9671ac55c55cf768cada7613b334489ea678ad93f35cbf)
(k 9 17 0x1655f412cbf93a27a1352fa5893a608b297206b2b69d8a930c0da574c315d15236d4509d0b495724cad9869d93f3145e4b385edbf56459c24c5a5852fe9d8c8adaa28a296d56c3224986dafeab86d93b11e14ab383096924c15ab498a27656c24c8b09326c5591a9f8186b397946d4d1571834fcada6a6a8bc967049b3e59c122a295918918f5a55d05a49112e26c1e455c9124c4e88ebc85757911a28ab38bcad235a7630a58c2dd7347cd53dc0bb09326cd54fc1aa9f8c35ac274df35c11ea2854836945274aba7635c234cd1a233c3342f6634abaf219155c8f2ce9d8c885fc5c8da0dab68951e434464468ada31a5b57112a468618c28d64ed695149a849827d9f0931369d856c9359c470ad17626cb591e09760c25d5b2d66ba7e6a84d49d12a9e96d13d5d5671522c58d10a5142f5a514d27a5d89e8d2ada6349d19435430aa28aba6a4e86a9455347905b4d513f4d49d09d3445485493b16d4fd3d06527a2724d49f8bda7a4e8c72f5910bd8588979a2a2854a7a2f6ab93527458cba83faf60c3275572f57d0b10354bb5349517ab49b67a859c59c3597a668c50e197f3560ad5142b55d2d2b3979045b3e62827c5491633a5e4bf8d6aba764bccf0548ad18a22c0f2ae9570d6668488a917d274ab9a20d62bad585a4d598a499be9d98677863406d63d6d0c58c5ada8fae22da47d850635676153b5149a9aa07d1351961364f865956bc84997e18b18b26c591691f4b718b35c24c17a2f8b4a765bace6aa7e0f74fc6bd3d0b134418b4ed450cd54c9a83781f4b716927c1363d99a16e49b3e156136bc8b196216e6bb220fa35c66b061792acc589316e31626a3e93e35cf74fcd5023cd151406b126c5866af2cf8448b164455d3d4eccf38c2b617d30c62cb75151f3d4b5)))
(br 100
(br 185
(k 8 14 0x6acdb0d10d5234f35ec58c659e6cf9872f65a56d012a62cbb3357b3bd2f2b655c18662cef0c30b7186d28c5ada75862cef186bd8e34cc1aa36c77a5ea985b4eb061b3e2f2c1a9a56c13a234eb1c6aca6a05ea6a53466862ca31912a56d36c5b8c567c688cd1616441526886aadac686296d5a42ca6296728c2da334644bb1fc518a90b68fe629b61a25a9e609ab06c58a996d07f14a29c5194d4d4db05684a96ac18b12dce309a8c554c5b82ca468b2b5a5b4f32fc5745756516d53429a46865d5d594b714d2ac14d654255a931665cb696ea9b062ca099594c50a3644438b696526a2ca6295616d5945497e6d9d6165322306a99562ce644594254eb60c594588cd54cb70594cd5a4f30b4b163352f3bd3f)
(br 157
(k 8 15 0x2ba12a1fc558ac95e2b6d2867d5b25c33ead977574eb0ce90a2b4be8cf88e97d60cc88c8ab2d29be2a615d3ac71959694b7062ccd1875e583187316668c5ab2146b3aba6f82fcc7aba79831e669366d85e55d3ac18726cdf1832b24f97f38c67cc796758463cac86158337cc8875a5ea9af6336bc986c199b2fa17637c1fccd69d672d6306c786756733ebd85698f18308567cbf0af62c08d2fcaf19f15e19a6f97b2844aacebb8c7866d5d0af2f5670bd5fc12f2844aace62ccd5645745fd7b59425e5e8cd19f2ee12625c4aaceaeac231e5640ab63cdf12ec183358f64430462ccd4bc37cbdaee0cd30d6754c13e1426783e88d0f212a5f94e336336c796109511a5f9660a72543c88117e6182cdaf3ba2fcc7ababc850b2a5fc2cd67195142c895a668eb01f4ad27c5084287f2c45384997e6f82c4df17e38c9755cef)
(k 9 15 0x63c5ed853222b5bd0ef334382cb9850ef2558d2ba18a09b614798ef0c29d65ea5e11ac89955b434415965ceb2f46f4ba8ad3bc15a77b1a15a2de11a979e610a1f46289791a758569c618a7782f2979833221deba9d65eada0e35b45b84d85e49b3165b84689530cef3353316f06b97ab68c7862cb754c4f8c30b6aa6c19593bc1862de5fcc798b3bccd1a22b271af62da3362cec5862ccd54cef06759f2ee30c8113662ccd3bc6a8509b63ad7b15334a33a5b413642af22342fe62c756957b0c5ace0cd59d7b0cd54cef16d36cbd4bd4d05198365c0bd584b19974bca98a994d60ceb0b12ca19aa99e615d29ac19c608534a5e8adb3a03f97a758bb12e6d8798d29b6ae8ae8ae9b66f98a1d619a12e6a8bd085314db0b511a33430eadb7e0bf56cb13cc316d58e1b4265cd79a70c198b28dbb0429462f45684b91ac8860d851a2644b11af316316559790bd6445e583335531530b1a9a60c6bc55aa6758b18c5aa66da5eb68b281d62ec55afe176335835352f06096216e30455a5e33662ccd54c3062eccd2a6798c58af0bf0854bceb18210e2fc5d8af3356b3bd3f)))
(k 9 14 0x3bc6d8234d11b6bd85b8bea5e5b5630eb5ac8d85f56d03ad8f47cc556c1673558f0354d118ace91a0c33443ccc55f456a661ea1b62ce77a5e9e8618db55c0cd9de1a230c5baf6668b38db0c35ecbd1aa978c4a3e09798627c5b99a35c2f6798b73445e85b5592d609b16d5ecb991ac78b73553353418a19a77ad61633dc5e44d8c560cd50ef4bc69c10a5e8f51aa4d8508b10851427598a0b918210a629d65b9b61a20cd3443545c8b526d890cd3bc3125a86b9622b4344cb0931850911b4ae93631e2ac60d5b176469aa36c3442344f9022dccd5b43448e8b289f0d72355d0d115b63cc1ada1561e42acd13341265d85d89b244d50bb36cc53cd3f06695d3545e8b386aabac48609d6056d8923cbc9aa4d8ae8ce8bc96717963d5d35430ceb06691a2b26a8b137c304db5ec1bc14e244d119a7985744a84297a7582e9766d8468ad0ad11a2bd5d354126618348de15b1bc5dc574d524c8d17d2c431250829cabafa589b66f98a2ba564688ad16204747911aae99a5b86f8578ac8b115a2844684995722cdf314468f2284448951c120415aabad62dc5ecbfab2669862c228455cbd8af1226197a1762f4314ab9820a159c20430ca10a12b557334cf3bd3b))))))))))
(up (k 0 0 0x0))))
(pb 2
(up (k 0 0 0x0))
(pb 3
(up (br 120
(br 103
(br 102
(k 7 12 0xaf9754e42050f3bca331ac787aad2272b993b54c204ce8779de4ecaf8d36756913b1a64e58d18f5d55728e1025a42055f3029e859d6f1990c314633259a8e2e23829c902ab8cc84d9020c555d4756c0a3664c8aaea9856c7ab32204c08cc8c89921b36648155d3d5b42bc2bc57d2319211a57c8155c57c0b328c50b361a6afaae2bd4715f4ed5d)
(k 9 16 0x2ea9a818d0a11b4b11869aaae51d7d033a51851966abae2272272c6afa4685f4b99dea2859cabafa11aaf8d6825eb192615261865830ca9285975f457c8d4f45f4644b38bb96716216661afa2fac08c6aeaab863d7530219128c28d7d05f8875f4ba986081186ba966aba7a9a8a395b09328eb99810a32345788713d29c5f9262c624c3dc4987f21c2ce4f48d2bcb309e96615e46986ab85f53d28a0b654c438c94d42ae9e9665e4cb5b4b51811574d407157dad010e689462e259aae0b3164af23443cb7865aae146c58645572cd355b42aeb894a42851aae77863abe2445c4bea6a2645084d4a316f192558322588cd966b68abb025a53d214368d105193615728c4489b514811165882c45c440aae5194e2d251c2054519109114658aae59851455d352c4991422ae59c28a599462ae618ab1672ecd123431ab897d2ea528618bb0a39570592bc56cbb14528c8d051aae1029e859a8e3fada5a9ea059d8d28ab8979234191674c58bf1661825c56755cad8458b31a611a57a8e58c1b47b83448d59c1b4bf058b16b9a8ab68ab8c78d15b4a98afa76b485986589d9367b84997e17e26c5d574d50a913517d5147d13b0b5142ab8da2ae2e2a291a0a31a42a4ae8ad95315d51c4d4aeaae518ba33228a2c57d17d152518a985dd6d55d351575747d5d42446748d08d5142ba598fa1be55c878a295758c284d35f4246579575b41163cc2daab9663e84f8a106193b5f48b1b44e4142369455f4b691a5889d93928e514514a98bea7251d6d0be8d20d23eaba2ba4ec575632ae2848d17d13b5745753517d6257328d671393024ec142a38b9a8a4ed7d05d0a95745753915d27d570930b555c1a458a72b697e16914558d7d4bcc5))
(br 121
(k 8 11 0x314a995d0ada7a5b428c2fc5193a2555d0b9adaa99922ba13a4f93e4eaba5f8a993f2ba598314bf0bf18aa298e2ba9fae6498316b68adb3ab990a13a2b421cb332cd1062a7632ccd099aa62ba26d4515d27eb9827d5d0c54fc17e62ad29d85989b15d3140b59eeaeaf656d3b17b1692e233eae98a0c559cadada9f85b54517b575472bcd5066a8e14251cc51623344399616b5159d1476056f0b3a8a302a397e1961675155b167142a98a9a7a142a3b1e046acea295d0b14f4575472bcd3)
(br 127
(k 7 14 0x28c9d9472be13b2fc598ad859aba57815aad95e51433a5f55b30ec18c4ace2ce3257b574b19454ecbb3441455ccd130c2ba49856caf334c704bc9d0b390e568cd344cb12f16a2da57446895344514a515d3144f4ad827d5d4ec57547324eb0ad9632c4a395d0c94f45189e8871463241969e8a330c19657c9b2c4ad0a315b2b45890a1822f6648a10ad2bc8d058ab62f658d4529413eb385896630c514b182bd5d51ca3314df)
(br 97
(k 9 15 0x24cad059cad9426f86f95a1464eaba1420cf9a6ad9472b45aa7a0af51ccd0cd02356b5143353d2bd9d050b0257cba8afac60cd57d690b6ace2ea6693d2c69c8b185697519a9c933059b8e2da9eade0b16346696d5a553020468b4224d532ee1a6b5a8a17b5b416a392b3adab785f5674cc2d5750b127a1a65686f8d15f54551cf5050aba2a634c294cd4e45bd470548a39a628ebd96d2b45a8b38d125e4685794a2ce2fcd51ad1630d159d7d1755b45f55d315455cc2a618ab195f15356c5cd5d0aeabe9c95a2661a254d392746689a854935284b395f4f4cb0af0b495e1dc324ef13e5d99a4f4354bf5740c52bd5d28c176bd825e2fa5f9462d24b9a2628ae93d176afac603259f5a55b28a27a17e192afb3e2fa6246755f59c33ea3b06ae8be9472be17e0d52fc60d9d59c2b464a7aaeaf62f62bac495f192b19be2e25a429464ac61835f49eab633a28c6289a851c69314bf574eb4ec3445a84d94a1ac479a22a45f4a519237c8d16d0d15145295a28a17d314b69971a6ae83a8ad28d750c516a35456c2a440a8a31a5b5712b41be568d55743bcaf96d15b4d42a5910d24e83484095aba97e1be2744d57d31a5b42fa3696d15f19d5b5351a616a1a656ae2c88b8aea588b68b698a18d3222fd6d4d45ad5d0c515a2344e8628beaf6246b684095d15b2e24684e94a9a94613a5ecb597e6885bd6d17b1355f53b37c574468ad0af5ac5f9a6b38ca857c57d235a41cc3bcc70d134c57ad60891a4654ae91a0ee6488114ab8a6e0d656d3b15d4e448c5ad335b457c33657d8b32233262ada5e45b45e5915c43bc69aeaa399a06593a13a469922f6192a98c09534d42da4e8ad51c56cbd8508d597f2ccc5a8ebe864823c9d2c423cad0b12855f37c08f1dc59ca395e284ad05095a469a62ee2ea40840abe5aca399a26a234b54f557)
(k 8 13 0x5688d5a44ed7d043ace28e5fada5d42bc4e81524face6588d57416628d6d0cb049966b6a7a18f5b46593e08d13eaba7a574b313d2da574af51c5a4314274bf57417e2cd572c617b6745faba9ea762ea5a4a9a5e7582e65daba6681464f84e8c532d5304faba18717b59d5d0bea6aab94658c5749eaa69d827ca309f1d62dac8aae2ad4737c26a9185195d059ada66a8e28e9e86295d0a32b431456ace15a2cd3d0b31732accd54c1265689519a589a62be25e334afb3a13a335572a61a615f24669aae2be9db1a1a60d35bd472be56c32c34d4755c2b657c9f0cb17e3dc9328e9fada15e1362fc6fa761362be5ed3b32c4ec34d5f55c2d61369195f2ec598919a69b9530b31a6a3aba19f6341475bd672be56c59c698c684b86f89d2c5912cc24cbf55d6d13b09315e7b9831960b34ed67575350ad2da4bca982bd6d196628b587b936ae82acf72342bc499530af2acd3514d5)))))
(br 105
(br 163
(br 185
(k 8 13 0x7e8ba8ba9fa33462d9158436cc8861aeabe8568be97a2ea8e86199a0f51ee66b2aac836c3acc5b360c93bc7ba3a235590cd3025e4605710cd1eaba986199564b89aace8192669c9674c080db2fdbf674b30c52bec5ada334798eb1ee0cd62d91584be961324678f30bd1616b4cc986336332d0995396ab9535d42e47bb3a2d4674a715a2fc6b18b2cc16aba98ab683f5812c2b38ab8ce98b5b43cda504691d694b69d634abdab2b78ac8ca8b690e30ce11753ac3843845ed596fc2b2334e16bc2b2709aa186564eb2bc564234588b69aa57b1e12a08d2bc5098624c588b7030d813ac6756d2f42ce619aa5f82deac8cd18a6182a4c319a2f4a115919a3244396277a661621266a8ef19e15e4b82b5c917933ac88beace5486451d068b22be85097b6b47e8c5adab78ac91d69545)
(br 145
(k 8 12 0x16d33e0bd5b5670579c3675590c0ab2584f71e65659b59c7158b0796756d0c3604674acafa1bd59c2f5595e4b89ea30219ab097b1615f4b882f59d5e436c4d97d2f4539ea322186e499b67c61ade0db30d8123c644c78c8b661aabd8605b366cb318a19f68c2c5815e56d55c66c618589e60a91532f56d3d5750fd2f62ce5e4c9861af6ce97d3027097a33a2f27080d2668709fa2f4bc9425f58167c5e466d7d1aa1925f426cb3179284e155c5ec5f411ac997b564e108d17d19d234c49c23559f2bd5d)
(k 9 16 0x19f10e694ac8a912a17a3f4db1be036d8167c5aada7a87087e862d6d159674bc9c25e877867cac97a70b0233a5649e8d6aea7aade27a1ea695592ea6057b037d9f28412a509c25ec3f412a61af60c4b4ace8c93027097aae8e096f1596442f57927a342392392c5b2231462d9d2f20cd644588e11b6c08478f52d56d06d8e10c09426f86756b2da64b16316bc8ceaf6ae83bcb11b61be8e8cb8890cd17a66d9116a322bd986baaae0ad152708c1075a364ccc516a3020d26046d1812a4ae9c2324ad14523426aba837ae08da6655918b2ceae98a2ce152ad96a5087086197b23a1de5898a18a468589fa1665a95e04386138459cfd6042bd9313d08759c3847e96730c5ed5919d3ad6f16f5d41de2b2b79861596045656f3853318b18b30cb398133eae97a0ef24c21d9b0629be67824cad0cf2a41cc21c499525a9c22ba2ba10e31ecf8d2cd97a019ec797a322598d2cd88e98a6d8c989704d4c51a44397115e6f86295216a688548af2f4b10df19f2c45c8bf2ea2f21de648458548d26f95a0df67c399592f66282a4e12d43ac70854af210eb78cfaba5e986ab8b784f5a517b564a28a2ace468ba8ba99e2b46916f16a16a9e95716715a345450bd36cba825cbd11a2b4234d1564c33d57d05c4beb16ac864d8b2d6624bc9ab0eb1422b23dd1d18615f28430d7d67d8157462447467cc3604ce8668b12a6585335d41deae82842bc5e99f6755d30c2f55f16ebd8558f31d618616e668e10c33545ecab2d61d62b270b1e578d29612d631657ca160410e30cef3560c59deae9591595f59d15d27a31eb0864c8709530c55ab27083259d2c2564eb2f456418b6455930cf55bd37)))
(br 158
(k 9 15 0x334cf15718f3340c9142b2aae5e8ab96731ead85e96558cdb0db0b33161beb3aca1262de618cf17536d5716f1de5eaa60304cf16e2acb0ade56d8f605c35646255d31a1895bd7515d64cbd9630b78cf1810cd33cf50a93bcc31752c5575ac574b18c798b17a3167aaeaa9a6e2ca24c15d5949b1822c42c4cd1652c6624c797a6d8574ab5ac2caa99632d65bb0e10a5bc10aab9ea56c61c366d798b55cdb0f559c0ea608cf07799a1667a91a165214624db2f437c7796216536c2146d9de648ac95b18936cab0db2dd8f1b32f61653256f1672de5158f19b08d63cb298956cf306698611a254c90bd15a2bc2f4ab23c2ba669e619e3cd8f0ab1e67b86685d8449650a108930c8d334bd08d32417a618c9254f509b1422c43bd870ef65c3bc5e8cd312c79b6b5ad20f55bc152708f51b609b5d46797aab85f8cf56c30423a234a93847a87095b0932a4b51b61de384ba846b4a2d4bd16f2ac514b763c1eaa285a96731ead9e61c20cf2dead95a02b4a92de619c236d5715723455c548b53d40c32d4baaae2ecbd5ad7d0b11922ca2a4db0c31565685942ba50992334db3f45e8b795d0b509323c24c950932b5570a918b08d67cc49521522453923c2355d26c2ba4795a5e85eace05ac8b62da13121522b46ccb55f463d8516f31e19d62cbeaae5ed591892bab29420ad0b72f455942659c219f1576cc61c9b2f411a5e92a2ca5ecc90c30bd2c4b299a18215a2a4c908702e99267c9b17530e5a443b66366bd8489865e855cbd9876cd6523cef0b3aea050ade16ab697a5f45f4b497b3248d0b916a3246746756f30e2d25097a352bd967316b285d4bd12a2d454b122ea2342ea4a9721b41b49904792a324cd0668da5e85d46b2a42b2b797b0951922f5691a55f42a45eaea50862cb49752545096a16a5a43259f59cc33d55f)
(br 162
(k 9 12 0x4396aa98438ab1532dd8f1aa0c50df35557056942708af33c0c892659c5755954c57477ad6ab9860c2b1e508c11572ba272b698a354db08d05095b564384314db58c629be2bc1627e9b63cd6763c3cc8e9961c20a12a40da2ce549c25682a45d1de6299e18f2846085498f1424e4e09992ba11e284df6f59b314db55c30c2e2678b39e6469eabe87987986798a62962474db2843ccd563c1533545b99609764cdb6ac1e636c6198a3443ccd56742deb58d51bf19d5ac3544bb1e7995e172c7ada5f42e48d0c791a4a8a108d1866882e96a19e1ee6a8952b4f55a41fa69c6aa1e0fd59cbf06a8f518aac82a4a115a3d462afa678234f50fd0b198a589b615a36c2b48d3841c25484295b36d1d07aade6ab1e15d38415a70ab218633d670d2aba7b8589de0c13f4474264c33147a8d536d6b0d2ab22da36c5f45bd1d5658f18f61c4e4634aeb9e2fabdace79831ec891d2a430a7ea721575655d15932259d6f54d73)
(br 156
(k 9 15 0x1bf13658caf848c57cdb2f42f55d15aba82f67aabe16561cdb3341b65e457d656ed8f0b285b58f33a70a46366af83d58917b57c6f98630e798c795f36c18643b36b3833c284ab33460859cdb0cf57cbd1b918f24610f33ccd15d1b92f57328459c67afab286795a1c25cc28c952ca1c2b99422465799a19a7a8254cd31457c48c604bd99157c7719e2f666ca32f4c30cd085344628950a10a336c7097a5885ccbd9c23d457cbe99e17a2de7aa462f62e6146e18bd21e678b763c8d56417a0b55f45eaca0ad5f411abe9522f408d2f4aeab2b9b360ad4d45e96215d17aac8bf1910bd564cd57ccf05e4bd5945b4ac8b29592f4bc91a1420552c57d18f1bf5f4cd959234e148c254508ae9523043f4b10a9162668ac85b4651732859b09b2ba33cc787e9632c57d2f46e45e4919422c662d870ae83d15d284bd0b114263cfd5f45e433d8b142afaca6d86cd7d019e70afab3b3664417a575732fa0cd604bd97d48d5918d10f60459d9131617abe97336c1ea668708c519a12e5e9b6095302ce8c5aba5f55957cc355c66421e6daf217a5cd5d0bd5d45e448d650db5d4cd07095aac8b78c39892c2b38aeae619a59c59c8d5e5e10ae8aeab2b98b995d2cab78b98aeab2c28568c798933250aeae6862d670d9ace1d617a8798d62d750c398f31abaae615a1752c65097ac28b98c297a19a1de5eaeaacb721863cc594e10f51ad0895d4cd30a5e8b10bd1b330c312d68b098962cc29c258c79ace5a80ef37ac58c59d65e98d5d41de2f4afaea668b98bd5640db284cd0b52a4568b106b4db58c5d5bd2f57964553)
(br 155
(k 9 15 0x58c33418f6ec6458d334f52e62f5690c3ae6ae8798668c798b2f433d733bc6f8334bd3d5750c90b499e668628b499a5bcf316f3841629996f30d6b05a4c367d5f13354c26d692ba2356b0b499ec79633dc2eaa99d616b2bece8b595f574e12f409996f30d6b19e2de67d23674ad95e1860955bcad9e623a2c4c10b33843cc04a9e6348e1284c306f8ef1e63696266833cef09995f16b5bcef30c5acf70b1077284519c25eb0219e2d2266618c996f33c5bc498b798eaf9de18618e186cfabe708c5aa62a6758ae8b4b2619a69c3558f67c2856f3cd7302bc891366684a8ce9125e97d0891aa0b497ace97d2342f4c909511a0a315e2dd9d2242ac468f266857dad2fa2f4ad1ac33eaf89185a456b3e5d55f30c5a430d335ac11a668c91ad2f5630254cd17ab48b7a6658cd516905e99eb1aa6478694bd04b97a618ad16f0c5ad25ccc097530c2beb1b5a66866aa6509eaac8588d50ef19115d21cc91aa10e70aa609b63cac877862b1e17a7b8e14746cc31e669363846f96216963c9a8de83358f2e6ceab2574d50ad19a31a2d26697d2343bc549625756b0cd1693d46f462d5d56413677aea11219ac89be2ba70aa66782ba70ab267c1592bccfade2b2668970f7574d50ac9c25d5530be979384b148c4cc19ab58ae19a112b599e2fa574548648ac91266865ca11263997b57c56417aac9816745657d2c20c5ab2604a12faae9c23ac5646545656b1596040c96748f5c4cd2fa5d4f50cf04595a26a334ae942142648a957cdf30d57)
(k 9 15 0x2cd6d0c359c63c644ccae6acade31aaf8b297961c1932bac3a1e59cc78758cf0a130c59c439e63221867597ab787e8cb186594df5d41c215a6f99e2de1c267ad618a146c88ba96256433d8b0b7986b3aa637230e648619421ee33d8b0a116b1de30cbd2da3559136c1c230c21cf55ac2247083f4c319ec88b11aa6d8c696f0dbb16b68c59a92eaaeaa6b985699f16d565912de5645b59531ab38cd8b6962c08c08c95742ce142cf8a73f4b684397e33cdb0b10b111a594bd16f31e6a9ee1656446755919315e33c548ce95919159d6f5b41652f4a1604f548c32459cb39ea37ccf0bd5ac648e15945747a85eb3ecd8679620a1172b28c09930970cf92e348c599f5742fca966cbd19f1361beb296b2466286f86f98a589b61ea1fa2f4db07aad66acb78ae82b9525bd9b16b5cc870c5967574b79920ea314df30d7d0c69b6302ac97503f4a115a6f8619712b2b78e0b02c882fc6d91e3027a82359d37c62ada19e324708f50d0aba5f4b69653026db16afaae15216d0f55656f21e1c2322b48ca99a1915bcb4ab25d4192196798bd1d63bd690e10f35a5915b58f54d33))))))
(br 145
(br 112
(br 156
(k 9 17 0x17e17d59d9f2f60af3dd870bb8d2af6578c4a1e2ee6248f17b314b395e19659c2f4db43d6d0ae9675dcc498e312c0819e3125dca32850f16a3c22d4af1952ee2d4c702350f2fc6db4abcab61950a12fa1ab382cfaeeae98f28c5ccc098eb1832c6782f56d31d5b57c694ad8b3afa2d56113706190e2bd0f2c617d166694af16334a5faf61632c42c6cf9862c6bb85cd63234c985799f2febd94604697a4884895a2e6166b397f0bd2c4bb94616232a5097711a669ee0af2542ee66862aba19a4a94206d5f4a50a116330cd297a63ab20ac96743cb7ae621ec785196f32d53066cc35b415d68461cbbb32342bc99519d605f5284332654ce91a60467417ace91abc8674a10ac91acd8599595dd5d061ada19b5b5812d5e1059c62b3618abb8b35b430c5fd772dace850b2a2da59d816e415a518b30af16a66c674d991a6785898e3362ba2c4a332c31cae95905f946cfaee2e6152cd8628bd28cdb04685897a5784685eb66548508ce91a518548a32b40cf59db32d4c35f557)
(k 9 15 0x15943cc3863ade0c715e33e18633e64caf09b2f4c75bc2fe186cf9462e62842fcbd31d6356537030dbd11a18e30c578638af3345cca36755919b14618e588ac986be85984d98e2bc33c5648d28c2bc5197d30d5d0b3b02199302619a95f43dd771993242b4ad2a59b59c598b10b335415ebe98a18a664c899218659cb55b40c91421e8852f4518ad0bb895284ceabaaca6a18e18eae8664ca99156433c548c71676445aada9aaa6ab81860ad215ad28c1912c46194666ab217e2cedf8d52ee14e618284af0a30a36ac5e57b17b59cbf19e7b830d9f0c194617d28c28d8967cbf2be0a367ccf58d5d0acb3a2b2be98d066ab25f5810688bd5f42ce54866b1a61ac22ce284c6861b02142bb8684a12bebc8518af2eebe8bc97b2ee64abaaba760bd58469463cb3ada5f4ce95e0d295ecfab233a3f4c183125dd9d30d9f056b3e1fa1fa4695e15a518cf8469465e833ccd1662dc624604fd2fc2fcbd284f757433a1567bada05f85997ad297d17f284f71862ee2fa6046859d30c6942fc62afac48469aa57ababd86cc6499a5f411a578b7859ae6668b99460bd30d770ad1af33a66b2a2fe2fc57afaac833423c26cbb9665f84d99e7b85995e17e19a2a4cf28c18a0d25999a2a45e459b02618324cd1792a4db5b42f22b65fd812842f6598cf18636d7d1a117f2f6519773255d55d47))
(k 9 16 0xac8aeb1215d26d7b15d5b5472bc19656d3931c19e2fcb98932caae8ae867c0ad2ec8d03c91a55af6057af6cf93619e5a4b757416eaeac69d9aa2ba16f6742355d4d55715d19d17b5740cd33d6d55c9b15d2dc2f6ae96d2ae68a8e7b80cb57cb692e2b255cf713516d137564adade2b22daaba8e5a4af19d1594ecbb354f50b38c32f46085f8c167c67c65d753245d5953f49704d9422a4599ee2ba17d3dd6d27415d12d9f0bf1cc2746493663887866cf567c2cac999b2fe4d847986518cf861ca131e3025e850b3e6950f051b2617acfa6a31c5b8c559d591670519fabf98f58c2747a8ae850aca5e83d463ccd6442757d5b4628cd866aca65463d910c712e17a6aca90bd2c57d3f5570fd1ab55c55c658b29428796315b31d5f4e415b5fc6258f19e5186256308f2be2fe2baafb0e7e97615215f30c4f9653f44d4b29791355f4a355c4d433c6259f5741fa588304fd27c5f4a955c27d8f3dd3b0ae89755c63817a19a508bc98a879fa2b663a7258d5307e8cd28412ecf97a1663f40f2b69362842a45f45f4b6b8219b5b59d19733e5f5793f46ac575d11aaaf92eab8574284bd3dca351cdb))
(br 135
(br 112
(br 159
(k 7 11 0x51ae62e628d6118f2c65cd6d1930cd5cd6505849f2c66586596e16e498b2956b582e6604b75745585b45589f126ad96332d8315d55c9332c2fd731612945b42855d2f4a916509332c24cbd0935cc514ae9426384d8c79651e4648ab15d284cd15d17359458464d654bc314b18a116116d56d7363ca3051ae639ac082ba5096528c3acbf13eadb066d84984bc73126658c19562e62ba24d6336d5f)
(k 9 18 0x1862de17ab6965165062b322b2bc9422f45945e992ae867828cc3051adac58a164454c33ca9986b386a85095a14630cbd56430c6286f94a2ba079314508c9186cd946146142ae97a2ba549b6aba6a17954c2ba605930bb98131d330bd0ceade2e6b18b9aba0e6ab858c672f4cd0ae99a55caf0cd37cc30244c32a65e9d6061aeec08668c097ab18bb8c599b0955dd730bd6755d0a999e674c78a9986ab946ac8498af2ae315614dc126cf8cdace2fe0a367c6957f60c6cd671b934a2ca50b1e6d860cab5dc5cc27c55b06af87d5f457885122694518be8a32b45889505f5676f4ce94a15634a22c5789330c2ba5699e4686b4658c31832e630d852b428c7585595f31c2ce519b618e28cc32f4674664d2ae6ae9420b292a3c8678c32342e6cc95d061b0265c30d7f6b460c26e55aee3365dcc30ab5bc6055f0db5cd9d15b2deca94266ab21b60cf5f4a3032ec59462ce564c333c24cbe8ae9732da5f4a317d30cdb66c1bb564c35dc36c19a61ab2afaae0c51e460cb38aeab2468ae9652f2614bd0b7b2a18b5cd5d312614c685646cd9921c314664cd2b26f98f0df31ec4aca37a574d686d967785792846b463cbc9831b359d650a1126c696aa9a7211a15d30c97ace32611aaead619ead8b596708d0679462ac5b95a314a163c644644ad16218627c33c58d2f14656ace2ee19559cb18b39772f25bd592b42a56b2ba508d50ad0ad284a515d314cb030c9314618665ace16f2ba6197d56430d9105a85f58f2a6518ae942b38146569425f5590a1644cf0629622a44a87e94a6daae2ba3621ad24c6db32629910db15d2dc16d63ca333c578c362c1b3614d6b322a6c894215e146332ae88d28411a52b3aac85f4ae8a930c564a312f32c21cdb0be98d33c5f4db63d6706657d2b4468618618b717e548c71b67e856953574574d517d315795cd45))
(br 106
(k 5 8 0x7d58cb73dcab9531732f2574cb2dc6fa8a0c337d350b1a8a4d416d4d55737cdb)
(br 109
(br 162
(k 7 10 0x13aab9533bc1b56d0a51425489515715709728425ccb64c548bb3f4c10b98cb274d11632b6332b48a993a1525741cd6716730c5a463d7d58ccb15d1792e2588b59862ba2855315d193186be93eab995665753f4b89ad1ad5b4ae8caad219730c6b4cb8d21862a44e9964bd7d5ccc5)
(k 9 15 0x3bc618970bd1933f5650975cc3f4df064b0e18ab28c58bc9925eaba13a2ea19d2e6ac95324c26dab1bd322cbada4e9920b998b5f4a50c95b4c104e9924a81e55315357412628d9b5f465864d7d2ba4f8be9675942fab693a628c59811910a992eba86189b5c4c93f45ac2ba5189709364c21d730972ba59b3615225c6a55d54c2a465c9730cbd55c24c4e85b5892f430658d693f462c32c675735b45a56357c31eb4866b36ab8608cd96628c3267e8b498aad85e8b699ab1858ccd2d26055f594304528c905189f173146b29927e81e464ada09f324fd2d26282dc978692ca2f265ae62ae32cb29660b74bd63335610b31462e657c19267d9d60c7b0cb16b55c9f05998118328cb18b918a50b120c52846a4c95955d4fc0bd2daacace067ca14fd835744fd731ab30617a5ccc1ab2af8c185e9fa15f3340bd62579162594fd284165284bd2da75ab6162142b297d051acab6864c9b1d617d26c5098b1651425f4c528c6ccc58b6b86598c5ae62e624c518b9b5661b3606b30d5f55c31a2be3bd8f2e618a199284ef594cd0c5142ae8328a1175322142499de5e83c85eb222f22f26682f266b6619ac58b1594a10b2942574c53f5534e40a99672bebaa6a1362baaf865a6a4e8b096d2fa2846595210a2a6ba8ce93a7785f8a993658c59857da92d2ae83e963166658af98f0a52d22a6c8aca574a10b695224c54cad92e2c630cb493aab9fa1573bc953245f46155f1754d432cb184daae0dab49fa1811b46155f052aea564c0a6a2a4a11352142ca5096925432c664548cb5f4b19691352849d3042ea604fd2be059b22a98778a92c41fa59b361533f4a12be14261aae16363caf8b3963142c19960c91022259916919257c9504a992ae830e64854c816e46656930214ac89fa50aca668b38aeac6152ab8c18284b7152b18624a156c624bf95d15d61d530a989726c54aae758b488f04d91eab8498bb57cef2f53d))
(k 9 16 0x64ab217ab7a6a17a9c80a1275570cb574c94f45bcc50c5514575830ad8bda7e17933aad9595b4c91591866885b4b099262a5e17a3064682cc574bd5b416f4f45e95d1572da574574bd5d4b34d4c954c26a04ba6a5eaea5b42f45955d4f43065e8c78bd4dc5bd5356433ac19654fcc92dc60c28c2ba9aaca13513e51aaea98af8548cd2b457cc515f1590fd54c3355f15f4d462aca26a5649e857d6f54d572844f413e9e9792ce3155f28a6598611a196568588618870c32c4a51572ca4698215a1572b5533242ce23463ca128c5a455ca2afa234b13142daab8a98b6a7ac78102619424f55f0284c357c9eaca6699e6f8f71592be0eb59412a574eb2f42deb2956a98a9ae633a57c18d734fc565331531775749f92655c2be54c4f462aae6f89e89a93d55c24d533242ee578348af55cd10518ab8478a3565392de2ecd12f4177654b78af0a55dd811692de5d5730b497628cbd564b08b5851ae654d5d4dcab8ab82348f18b644322bb98b2e65d4a116f2beceab22dd391590af97723d571960ca204bd4f4cd30cef))))
(br 155
(br 117
(k 9 15 0xad82fcc514611a314b32f431453846926093314a3093276599e618a25421c2548f23411ac58378af314a30974bc1392f45a53b3144ecb32ae5f9862c21fa54cb1854cbd574ad8c7aaeba88517a5ed612d20bd51d5d2f65cd5d169584ad9634ec30d572fc0fd5a4b797b2eaad8b197554d2f16f2c65a433ebb97b0bbaf6578674b49a15dcbd5741a15ed3b5845fd530bf13b2f6598c30b5186beaae9e825d6317331eb78b4861ade2665a5930c355c2545d8af17aba85e93b2ae16eb9aba778de89d1692ae5bcbd04ab2eae858cb796e2ec518ba197366b989daae3998a2ee54c15e61ade2a6aba6aac9921862b2186ae85b8ba9265fd530a926a798b197b4bcc931c5643155328e18a7f85f827677957324324a927413aab96f2d25746091a2b651c58c65d575644ec574aca8e578be86b17e0ad8d6a3aba508ae9632ae564a305795757575314234f530cdf0b095728cae86193f16f51cb18674c0a8e0ce8b3234bd08d03691a5188506b48d694913140925e9429daba16630d572fc5bd2f02fc598a993b284684c92f55d17d58c2cd611530b55f55702fcfd2842fc5dd632ae528b195b2ba5e818631ca117aad9612ae5ab029e8a989d97725e5f8c918a0852fc598c9139314b79a50c55f48d1a52fa10a648b999d2355d0bea72112c08978b7186b782546959d2355d0bf0ca0b26290a17308d6755d2c655c5dc97ade64815b1b4a31229c8124bb9462455d284bd564e1)
(br 112
(br 174
(k 8 13 0x1aa0af254cd10a0af25409a4898a214bf0ccb56316b985dcaf1a13dc51b3a1660ab565730f7146166684df062b42bda760f72f4578ff2d6146acb3ad291a18e11a628469465ccab97b6745dd872bc63981314bf08d2a43526b4acb3a5e4255813347915909d94631c4485995a2a4bf00da5697e518c715e6285ccbf0d13dc2fc7b97a55c187314b9b3e55ca32357d051caf0ad37cc313f3cc15e37d3b2fe675ad0678c32b40c35dcc098e5ea7a1663cc67851c9d97e518af18e13b28c6397a7b8156c98a98c32f4c72c655c7b8569be2e6276ab97f17354cb197728d591790a32ae2f2b9866d6f2f25dd9d56430c518b189f15618ebb8c3565811c52b2664d2ad6669420be946186b186faf69d84ed932bc28c37c61af6ce82559d1426385185199a0a358cb7ab2b9830cbd97d4ec6855f2d62f2a981462bd5933cb355cc9)
(k 9 14 0x1860518604df60c28c619833355b2de58c6b55f4e45f5575e42f6142b196b604a9863abe1be31c2ccbd15eb789d97d05fad65f458c15256b02679661522d6c08b58704bdad6c095e2fa66ca330d574f43cc55cc313f16f27e578618f72f49d854d912fa19ec7aae5981bec1afa3347545eb4a27ed698a0cd30a648bd0cd1fad28abafa17ad6af2b086f86946b5770bfb5a5f53b28c28c599beb18bb85f53906194258ccd5ccc703cc5dcab64caf98e2fa2f460c2f52f1835dca358c17e798ad986cfb0230617a19d17ae18b32bc910c33346f8668979732ee578284be94a2542ee7999a0ab12a50986c086197a63ade27a5f42fcad0bc9be488c30b331c33a1023f99e21c5ac9f0a106d0e66f9866685acc32bc1fc67afe5cd5337e5f45cd9b31e254ce946ab85682fcb30d52fa12a56986578628c99a52346b4be885302569461de30c28cf70558be91a9c8612bc28c7b90a5e85acbd06197ab78ce851b02bb98e35a2dec78c7b4a0af64cb58c9aee35a11a18650b82b7b3a09533a61aae14632a34a5e8618b79e6d69421422eed6828ca12f4ab604cd4cd59))
(br 119
(k 9 16 0x2b261830ca131c32454cab12626c09331cb9ab25db260ab5ccf70a39770bd54d9328c08d31654cbd0c131e17a30553284a305f59b31e5198a3255709dae660c4fd5f063b2619eb7ab207f8bd5ad594cc0bd5cd592ba55c08d5653351c2e6cd99333c102234cf54ca3051cbf4cc54c56452942638b5a7e79860d590b8a8eae857caead25d8ae8564f55bc382255592d2574a131c51ca309f234258a510219e12a258812848b15f116bd87156f1cc578a9946ab8ab97114758432ab4aa62de5d42eab58a399b11ab78b7b06ce85d5ad03d9422fd9d5cc35a508e0ad65cd8119d09f65428d9b55d594ccc33343345195301e6b79693d44cd8f564a991e19a27647aba0cf18647aae2fa5ec2544e8bd176b48266be9695ccbf0bb1464b83f86195e2b25d99219228d5709f8bb5cc9d828cc355c8d314d11832763020cd51c51d3d0cd5c4b0af660c1763d467ca157d690b11421eac18bd8f551d6f0468509622f66482c415ccd2859717eafaae6186054728c2e2518ab54cdf)
(k 9 14 0x5a42dd5904298a62c3153f5cc62d3b05b8af18eb48bb0694bb33a2bd6916f34a5a4c98b4b3a639332aeac8b095926a7b84ecab2e611a4d4935743145bc7ba6a799aa066abe5a418eb196f2d2ac9861aaa385a4c354c5a458c55abe6782ba33462ababdb3a1aa564b305ecb35742aca364d471692c2565b30ceab6584a3b06578334a118a09b28427a334a115f5a4c1066abe51cf509c8a32c6574a115d5ecb498a61814650ab65bcb1850863ac6af99ec085f4c5061abe9e82ed5f5642e261862b1218554cfd04098658d5f5a458d7b0234b333c6a8c98b32ac334558314cf27ca303cabe5ec33ebd97e08d51ccd15958cc30a32fa57c7e89eaf664aba9d89a8a30ada762cc9f08d062aa62769a94657ccf046b2e15b66cbaa6a2e24d42c465ccd315530c918a1363142348f135284b10b14f4136ac86791a11a314eab3a5d4c6942528c933419abf8cd97f2345fccdb7e0c966d6f1ac1cc68d6f2fd5f0c8abe2decd95b5ecc355cdf))))
(br 175
(br 100
(k 9 17 0x2a5ab2d2398574bf0bf1fc53ac630655c5f4cb2ca2a6c8aaed58d49732a6ba8abad208f30c9fb3e09355d8725c5946acb2ae630cb195346c29c27ab1942638b48ae9634ecbb04a99a13d58c4f4bb0cd13d694335691692ed3f03987f33458c6192eab9b613d55c644c3ac619aa98d50cd0d7b0a5e4b99b69f98e7a8618a92ba0fe1522fc294cb1cd3f16a1654f457430d3d55c5ccb1a7e639c20b7ad25d830c2cacea7a5d9475ec16532ea98a736c1b63992646c61aae18320c36c558c1996398356c196936c5bccb25c13d2ca4b9fa5a4930c18c1acab49732ed3f0b79862dea98588aea6aab83d8931732ad3f31cef1630db27a27e58c4f5691635ed830a115d5a4c316f2c65a5535946449e8be9751914d42753d2845b4316ae8c34f55313d58d571692ba2ce619532c61421756453555c1cc36d634fccb13f06ad7d0ac9826757b2f25c4c3196ab8674675a15ec1866757b5e40a162cc35f42ed8717b6155d11d1aa5941425d85d8ad5c4558c112e1822ec9d0b8b56ad986b48b28b2ac62f2ae8b29855a5534ecdf)
(k 9 14 0x3144ecae96d1652949e8c493ab181cd8313f2ae608ab8c133eb98b28b99572ca62ac60c51ccb19692c44e4428439636ac832a40936ad9f25cb497a7e9b60a51471474eca933428e2b251c8d14a669420b11572fa548d22de2aea389aab62a4a131446c15b4e49d98a6f8a389c825c9d2f4fd0c52a55736cc317917a17636c67ae627e15736c318cf5cca10bd24c13a6684e4810bcaae285470a1294df30c0bb24cb49b60734fd830bf94221c2ae67cb48d213ab7893066aae33cb794245986629de2ba55c9a9830c313b36d6313b2bab29aa0a10cf334478c50a9254c308318655c1069c8658a397a5945755730ccd46c1960db5cc469520db2a5631cd3f0c09420e66582947e93d36d6315b0b10812b4548d232c3355d19a302a38da2fe5693d1fa27633aa391a0c0b3aa38c8adeab942619be039a7eb985cc612fe285390a14f427a6d8c084aaba30e9c850a7a49ac6639c206689508f4f4c317317915327a55ca130c4989eac663833d530c74fc594c316d51d1b384b5))
(br 180
(br 100
(k 9 15 0xb786a8c7862ade75ada0c33bccd0af16f2ec18b55cb19fa236779b612636c5196333c594b797b3cc33a33ab2a5e66c56d5915b60c2fd770ceab2336bb9831995956f0ceaee5955d0ef0b6ade61aae758574adb06306d998f37d3d0322b999a2c6c79b637c18a334f30c50972e62e625db708f0bd284cd3f4db0d29e631e5944f9b61fa2ec2ecc51836952f2de758c19bead84bcb78fd062ada798cd1bec796b5841deb58f316d0db1963bcb686db16b99bd60cb2aba9f87593f18309d36c2ecd10db5740c3274db19d5c4274d117333a4a8428ceae62b64b97a2b65cccfaba758214ae9d67998a2b22b25d8beb2617f11a3455915927cdf1aa067ca337d8718359c27cd55747a8574ac9d679af613e56c314568c59670c18f6234b2ab64094630eb18ad97f3062b6ab89f30c614c7855b06146c3aa631e4bc1cc204a32e618756c9718360cc59872e68e9655753f13f31e27d570c28a9ae2588be8618b156c61553187574a109b142558a737c2ba5958725e5d9b630e166bf8598a10c5061ab6e094634a61cbbabac1850825cdb2ba5189f67c1532144e8a136d9105797f2044f9850bb942ae8bf9669e825c618bd56c5c84b98a2cd2f3acfd05cd2f2ec17e66aba31e126ae97f18f5cceb0c199b574336aeae6306b2a7e1d60832bd930c333424c9755c37e9f89f15730cdf19315737d533bd3b)
(k 8 17 0x609d60db3acbd0ef33c60cdf0599be3cccd05e4bd09d2f4fd2ceb98399420fd2f4930c115d2f4b3049b062f43064bc735cc575653145acc198f58cdb04d9ee2dcd5021431ca136cc50b998a574d10b798a2daae9aa0d52bc6584998ab09e69f8618cf16d0c14f47786298f27a2ba5e9fa6daae15b3cd3315d06aab23ac2d66a8eb1beaeaf605dda52ce6a81ccd5334f71b62b2574eb2dc18317b564c337c1be6951d0c48dabe8bd36c1862ccdf050b126daba1813ac5ed5d1462bc669e66280bb982bcb065ec60c28462b3e5ed735745fd590df08133424da355cef4ec0d23f44a84a85d8beaba3485d95d174c50c52c45c9b618a6781e64698a085234628629de36c9d34458cc785fd3b30cdf19d15d4ec16b5759d26c63d6d04a95d2bc4ecdf13b36cc509316732cb735545))
(k 8 13 0xef61c6b4b687eb2ab783bc3acbf36c1faba95d2daa987099e17e56428ccf5dd574d41d6c996d0384ab2bc2d4f30999673f4e12bc3d4b530c306b087256d04a8c1235a5564eb5bc12a9991d17a3f5612b623aac8b7ada75aea2662ac6a8579c23cc30ca317d35a75af60bf171334ef1c2578a312e618598a315e1de2de598b795eac8b784e9796445bd752fceb05f9d63224b9b6aba8e1593843fc7eaba2ec33e1fe2fd87574c88b1ab2758146708d51de57870ac63ad7b4ec67431cfd30633433a17e758cc99d1966dab619136d571572cc36d8b5b43f5791ad0d560c36c518d69d63cdd3060d1d36c23ac19d6354cb08d2d666c5e428da160ce1018ad4b2e3f5ad5955d0b6b2234a5759b0e10b31472fceb6b438567070b4a0853144a8cd0a328e5eb5a6d8b68f31b62da146d69c29785a9aa0cd366d686d9fa5b5655853f)))))))))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1.H2 := by
  intro c hl hr h0 hne hav
  exact useT (by decide) closedS (by simp) hl (hl.trans hr.symm) h0 hne (not_goal hav)
