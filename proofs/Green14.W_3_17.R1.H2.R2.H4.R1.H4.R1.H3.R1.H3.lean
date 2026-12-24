import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H3.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3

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
theorem closedS : ClosedP 3 [(129, false), (157, false), (169, true)] (rootT 3) :=
(pb 1
(vacF 129)
(pb 2
(brp 157
(vacF 157)
(brp 169
(up (br 156
(br 103
(br 118
(k 9 17 0xbc83cc5199a0f263916152b18ae84795d28cc11ca3361bcbe98d2d51b21e18f634a30b50690fa244c507916a5c98e16a7284585585598e3c818ecc9166ad970b519715f29cc746c31ccc94a0c532e29cc7087b4e6bd7931e5183c8ba98e39e6bcc7878b2e4585c83694a0da5aa36c6ae628a2d45e50f0b297966cbe8bc9975ccb388dabe316b198e2f22ace56041825484596a0f27884598e32eb1831d790c75cc60863ac651858cc76055724c29c33452853982798538c10c73cd8113619955c69c2d4668ad5e45e51b0b563d730bcaaeb19460c715a2a422cb51ca18e608408baab266ae65581365599a14e638798639566082f89111b384b55948506ad7d3c46342a4458a731d7509b2ea0b64788333426c448833042a45f4f106bcc7204b98bcb3a3165ccbcb0219a3162050f2e6c7aea3165e4beac609b2944884195a6094631a2d4548294f15d45d45186733423c1c48b31c0ce418ce9221364588908f14620cad3042aeaf8bf26e26ecb8beaceb19860be97531ad798f1bcad85d49317563cc6ae6146c0a365e84f89b17518216a458106c98f22e64597529c22ca531c2045d49f09b09b22c478832e45a99a0c522c0fec488b304294ba810cad31a574ba8b51752947915d304c702babc96509b5d4790ce4088b334ab0478d20892ac5e5c36245e4558b7b5e2de594ae8f228a336ae9821652bad799158c1a43fec59222ba6bc790bd205750c11af22d7331c18a2de4598b0795e42445e8a55d4624c131d0f079102304b51992c6102bc8d785a8ab204c8aea32eb999a519ea18a05e9751f4a309b2e42e44096a7885389b14527c518c51570c52d4a291613e1fcab30426c428c109b2f4528b5394cb)
(br 174
(k 9 17 0x34c5e9de05c9decbae633657cb99750b560ce50458c706198e508b90d343d731ab1a66c9d20d798ebc9ab1af1c2c695f1af65c1723f834ae62044a8b99825e8608cd07d3946e8cc9a90d7a26d89c20d265cc48c49825e94232e1a6f285098b0c13bcc70ef624c68c69ee312798629ba1a632e3366bc9309362cc71ba70aca1861731bade91605a9c24a8bca8a12a5e9a607908b334a11a6cc86bccd9de3a4c10b518272aae03e90272996be866c72ade34e1636bce1b3a1cac8b062de65866d855946bc699c32de386b184588b6bccd1af58c7b845b36142608e51bb12166cd3594394cb19d0b33dc7296318534c5bd913659706ed65614c8837acd9c31a6be8beb1a1c233acc8ce89534c6c8e50d7afa1d25c982c2b2e142336cb8b95bcbbaae0b36bc79d950ceb5ec18ec983386d3867583087386d783cb4e6456f1c314618a638639161467b8d908b156608284c7156728764b334d975cd590cd1662d46085a8c70639367287988b1466097a0b33842d431cbd3949304898e2a424c728bd2d417a374a33342b2744bd3059d19614e58c2cab1946394d90b51821b24d85a8c49373043046e97a518b33d4ff1ab072af2305af17957c25460afa0459753a414232e45885664e131c384b510f3743843849334c19932250ab26082acc718233a5a9ca11332e638e52f57303e9452e6728a30ce87d394b51ee658d581a6d5b5ebb847ade322cb8c69970b96ad7355c2e6306e18559163759905e5771af5bcb997269823cd32f408b284c70d32f4a31ee316644c19991af624c13d535)
(br 146
(k 9 15 0x24d8d15a0468de24d8d2e46085999a7a82ea4d8d2254254b926a16a1662ce3560deb2b164797963c9a9ea564be97a17a3d417a2c4a358c17a30d7502848f5d4409460bd30d63334334ba95235a15433451ac65a8244bd0be9524d4ac9222145497a0d256856454b1e6691e18d2fa5a8ad18a559a605e5c328c1a57d0bd34c8f17d4d41a632e5191e32d590b289b9652f47a94632cff17d2b255982778558284595930b986d24c1b4a16351b2c65a8408c28d9af2ab8879571852e610f6659d564c694210a10a30a63ca12b2408674a331a7faca668334c985097d55c8b17d6340a5334a12fa2ee8db322fa594ceac66382aec6b1e08f31a469261662a4ad2b22b2668498ad5f4d33840cb96abc85aad21723561796ad9722c1165c8b316269824ccb1428db1a304332b086658d5e4d694a468348116589962e4ab8cc9423e83055714252afa0bc9fe1664087faea7a840aae2ae52832e32ed9902bc8664ba902366c294a5099a7883e95909b0ab89b5659d23c798c98ac8a91b3205633341b33356329414a31e29563335ad0a5634d9)
(br 160
(k 8 11 0x2445190f2d217e5a4d90294d91ab3d5852d463cac8708549b2bca8a1a626a70b3a5a8e91452049a8c292a699ea1ea638638bc8cb1595cd45394ad13509511b294ac9b21261ee508254b93658f0a12b41162c45a9e2364cb63414531ab990a14650865d591ea08b3d4a531c394549962b233a18e4ab0a514d937465c166b49752c6ce846cf11163dc2ccd319d3658d1930f71ca356ba8fe3565bc951590fe3dc4ab1a9a815a37b1a0de2959518d18d584634ea9bd6149516104092ab497914a5646ca362b2698f7634b1b3a0f110239443ca51a57563cbd)
(br 188
(br 69
(k 8 12 0x708a56ac385632d4294c10e13dc294e90658d894255d853942942d4548f31caab8708f71e218e729421ca162204f132c7d5f43c42ace51352a46289884da8a608b088538458c989992ae528cb8791e63a431e588ca94a744c49e219963c7f9c2c68c6834cb91692d4f50e5595ad2341026987498e1613a4be9823dc1363788126a3fcf306ac7f1313059717d32e5d48119d1ea2b63eb5a7883fc7f8aa40b0a14234865cff26c1a47d19d2e69a87f8690d89576149b0fa3057d39431c308a31522d47b87497d304624409ca5297a0a21ca34850afa31e17d65ca13841caab842aca1c263ce165cbe82ac8f1852facb9ca3cca104d9e21367297a16534cd98d7b5a7a9021e23665f4e11e61a43947090a2f4a50a1162394708d98e52f428d653fccd)
(k 9 18 0xf21a624c34cbd2a4162518bd3c41752f47d0792845285e95a638778a508311e2345285d589284bd17d1422f4514514a13bcad30423c5f4332c7945384594ff2841067f97a294cd05489f14646875142294368ce8fa2be58ccd36416221463416ce52a43c4a32341d4102698b98559de609ea1264d4e108519324ce50204f534c34ca91828795a1453941427298e1266982a4d30ad394e10cb142294f1036926284c15f418e728a304998e18e294f118f3364dcb994643cc12f428c394bd0a159434c1571e4a13847288517a2e8508598ab3845e94a1a67a99a07d08d2859d0e52f4669b2538ce8e52ea33a5e9ad040840b0a5e92617a29469b1a2e655c7a8a50bab12615cd05e9021e4f534c204d90813c4204e516362415a72840b0a708c28e519a2f4a567458cb29ab0cb5d42b45e9891c2498c094ad683c5750e134c5cd1b635b30c699a10212678aea30a1ea1eace9022a4204549c21ea334ef0812f4d30478c4926294bd15a608c29ad1e21c227d8d46c32c5849319d2f4e563c32c304708d91521ca3d42fcd9196408a10a91ca3eb3a63414563cce840aca1eca10a33d4cd0a30fe0a53c5750a119624cc11ca5e9fe1825cc0cb14a40b3a6b4e503e97a698699e631a70a6a15728a2942042049332c1f4c48a5162509ca0a328417a529ca608304a30b3126294e5196b183bcbd34c34cf30408c12f46746091b0a539429481284f115711b634614b18499733946351b2840dab08a1594e15f4b5))
(k 9 15 0xb99672f46e59d1ba2cec686c8b497334c77aca1baa28778e914223622c2a4d316a5e81e4a13c57d0c29690699c2b291a2ca568c0a8a07d0da708f15f45944a99d31a1e2be97a4985bc5bd673062ced5afa58535022cbd31c58cdd0b0afa2fac285eb3a788be85f8832f4cd051ac6634d93fc0a131c1363bcd32f4910508c73845e8498bd34ca917d08b1311664887d0b1b2e5097a3140a1244518349165e94a7882a45091a29461423cf921e634bd36423c2b447ab20a92243e89b1665e844cc296319cba856cc2b2e459422b26c86c8459425299a1c258c698699de116508cb18107b30244ca1049ac2659ca0c89262847d0a121cb315626a659ca0a338449a360f50ba9ea40b1e4d4be87a9266995a0658f51b2c2b3a0935a58d19d5141ea3bc31e499c2394394ff09f1ca6cb3a0956b58d5948d0ad047902c78ff197070afa3c5632ea5086cc34d6520422cff3d4175285b329416161563364cd048aca604ba83bc7aad25ccc085959d5d5b3040b3abe811ed987c88163c9a9a65f43d48b0599e28d92a1e21613c4b18ce0ff14a5989308732ce50b36accb9e228c658f91ea3cc8b0e5059b2e788394b32951b1fc5943d45a4ef6745d4a10b0b3a72ab65e96a1a608b294f10d33840f61165096a31c659ca0408a9384429a61a67785a8cb18e214e52b40a9384d31dec682a4588708409ea5a84798a6985bc8b3c46751b0ab8a916a2caa2b3a7286591b0b7887aca5659d34cd92343946748b14643c22cc7063045ad25f59714a2ea31c204ac97d22c693c43c4951b25e81a4cb9de394708b28cbb065d4b78b79975cd591852ea528ba91b0a11ea458b28d91ea519fe1571a422cba8459c2394a15f4cd29d95))))))
(br 105
(br 119
(br 97
(k 8 13 0x568c119a2a4669816e4bc9771e4c7981614a718f0de5181bc7926c2ba2b4c51822fa5c8628ad17226c9d19a4784d819ca363c0b96158f14647b2e2b215a11e66b1e0a31ab6ed8f2ee0e1b3ac786ed8f5f56f1852f25ccb7977335571dc18a568ce85cd7d1ad5e47d03298a2e55d19719d2f2b993a13a5f5811e41f42d4e90cd9973023c85a93a6287495a4792607d5e465c1ac631bc3344e8b0b3a50cbc91e13118c31eb48cb8cbb1e9995b2de4786748f13a315815642743057917730e2f2b795b23d351ab2ae2f211e9994363c2f24cc6b61c2745e42758523cc0ade10e2244c47d18a05710e28d3118a47847af2cbafa15a1c42e44c8b523c932f42341126fd9d2f25e89d08913a14e56823dab1852f2b797a15a2f217ac291e62a1e1521123025497a27422423cad179274c15f511)
(br 121
(k 8 13 0x1ea3525f4c157430a518a7185304574b5274274c683047504796a2757d12aae9720beade314445bf5742d4cb96f0b529c16a3e8873149d2ac1567a96528a2547482558d2ca574b916a2ac51af258432ec68955a42d5652ba628b79972666091a07d444b106581f4b163caca662d4cd061c6f23cbe8970beb0e11ec58be8c5aea5e58f4cc5dc4cd690a3594bc855b0220c17731ec28d6b1635840af22fa2b936df8c295d2b2594bb855af2169564b291e10226c668c38fabe85a4be88f4cd8f65c63c5585e48331c19c4b85caf2518445772b224a2f29998763c8f5bcbd)
(br 67
(k 9 17 0x2ca444b11450f128c314a71721022c4b5152be95d0c68b1182538c6a4a24abe8b798d22217d1dc408fa5a87285a95216a2a4c508d3055d2ac24a558b117d03e99658a6618253832cab049196588559ea1628896a4e86585a9026682d57d1110551f416a6593a5895d26466c498c298b4cc634d798b58d3318d5a4b2866d752d24cd7963c574b19651412c2bab4e2f2bb8bc96956c4940b962d8f4ccbb824ca309931e4e91e318ce85aaf22556f0c682d5795f45e535098a225f447b0ab78b7ae626a28256d852c22c65e55d2e6d38be86f57930ab78b7ae6356b096363dc305599d5bcd595b1770ab5bc2558f12c0f75dd7d0a09ee35ec68c29754cc6fd6963cad8de2f25f4614be96a408d78bc82db7e5584e92a56c936b463c11ed585a5796fcad96a31e2d2c59bf2fa9989989aaf25f56f60437e12ac798d5a4be8c7ade2fa23c274c54944947d1252fa4c8be93324abc8ce97916f6154108912a1262248f13a204be96a1855642557d08f4455d65cbd)
(k 9 17 0x3c5791332e45185c94e2a41733e42459d1e43d48f35a5a8c796317908f2d4748e55f430e3c4b116a628b91f45f44889b0b51f408109b1e448b3a5f4b51522fc589f20f228c548bf1629285f4b131a4c93a57428c428b913a2443e95a08f27423ca908110a2663b9721025a84e8b291e4d89990f1f418cc0922122262bc8d797d58c604f516563c2d418cc09d62f22d45f1750beaf2998c697d264b919735a604916cc1728798d02a4f55d5330812d44c49b06330248b0e1e8574c506f302136ce87d61c69cc389d23c6b4479811816fd7956c2e4cb87d08513a3198116a0b92745a91e4a97a2b629c605bf2ee5bc6cd972b218131a5bc31a37b2e5ab1e2ca2e6c693205aadec780b6b496a5bd975f42d4568bd37e5947717717c5dca70a71bc2b45e8fa7a97d05ccc09111bcb5274314584b796a14ea1b1e2225845f4c6aca4cb0e2de32e5d4bd18567432c5dd9d18504897ab497544431573635410c7b266646b587165073d9d5a58f0bd565972ea0fabe8b985a4b52e6594f563411ec2ade9285a84795a0c52742044c84c8a74d4ad0bb91a2042358d13a5a9ea08f2d4214309721529297a17a12698898b2e126478ad84689d6fc6b26c204d6862b3a152204bd0bd0812d24c454b3a5a8fa07d2d431eb799616a888608e55941f5735f5790ad96f4d42f55917d59456cb79970bd1f45c85caf288856dd11112fabcae609b5e430a2d58715b69d110d3a6a2d56f07565cf5574ab))))
(br 135
(k 9 15 0x2045689518f18e8885391e13518eb7899aee2eeec8bb83598e1bcc0b1656c18a8889b6fcc78df8c5840af21366356563c302df98f5bca73d41024d4f53e41ea2f2574c697d31c790539c23a47ab5a15ac08c097e1c25a952604ad5e4628bd0e163c6c83e9f22f2748468ad0fa0f262861d75187594ae979099b3ab38b3abe478bc967173574c73d43905a8b118a3e47917e2f2c08d595f17a47aae498b9854a2211e6c8bd08b15208f384931ba31e24cd917aec8365870d9584365910c5614242ceb021b22f57917931dbf0604bc95218c3649529c70c375812223645eade14e1e4930459c21b27c8bd23d5730c2f47082e4e10812f44d0549c22c4668bd18c1522742a422d112e4409c22cc628f20a90c6972ab82d55729ce10e15945e91e0fa385810b798d55c479653022fcf9024cb51522e4588fa0b532aab93a1722d55d3a416aae87091a2de62ccd85a8fa135314444b5234ab0ab0931565a8a91c22e423cd69824e8889330c6a665bd8f14e66815f6ac8f24c126bcb7e16730a26abc91e63d6f16f674c79ab126bc847aea316ae8c7ad29984d87d18a59d5b2f41f4bc84787d2d5813d42c45e82f4c313a4c8a737487)
(br 175
(k 9 16 0xf52544b8ae95230e3146584a96a538c10c718b0c098a4c46f2fa53829d8b23c30e2548f2de5a93226d7931630ec08b2ace25426d7d18e09b1bc97063af2b797a1522f4b288109b14ebe96208f0a71dc634d96ac1796ec5f4bf1bb18f5e48f55d6f09d0bf0eebeb7e09a97edf87991e5bcbd30cad8ab8bd18d0bf1792fa4797a11e4c8ba19d2345697d132378c386757930ebe8beaea1c2ae9028582ce56b5a15ace8b28d69624695d0ad16abe82f8bf11e17923cf52f43a43c8d191e605571870be1796b466c74b025fb7e1d23845e82f58d23c30eb2b3a3b2ae84e8bd1c20a73567091ebe8ae8bcb1a30eb287098d0eb2f57d6b430e6b56531ac0b16498b297d0d9874ab6c683a4be8c64e8be8f20b5444cd01f4f132dad1ba5884d4cb15731a5c8b30932b617cb50408f25384d4be89a5f9c20b90be8b0aca5a92a16a5f85f8952a45984a94e222ad9c24781bc3e48f55c27422c7d24cc3195074b1a1ea1ea7c8e52d49d09b3758102f2d58c7afae18d62ce4786cc8f0f12545d4c124c08f3957d42c1ca33a7a8eb16a305795bc18d70d7911ead8ba98d18d3126757d17d204126ba849b1ad985e4c58c6aced596f63dad0c31ad0993d426ceb5e5812f487)
(br 95
(k 8 16 0x385a70d3b16c095718b0c6d785e8e116717d2f23858b6b41f24e9210e15e4244bd605bf0bd1c20f926c70b5e478478615635646ac5dd9d5f4bd19617a888ab9113853318b185316b38888ab8c6bb86b4bd0ab97a3196504d4446b1791792f499b02df8bbab6131316204e129c8113a3789955c428cb2e629c8884c82f49d1842f4b51345f4b29110b53848f05c97a17a889656b43ac4e8f91c2375815bc2742743e5816fc204ad84a9e25e9264381ab22c4c97a78822c7c926748302dfab2204439c2858dd9a32e666cd58275811815f447ade26a30a59c0d6beaee0f15f58717d5e5bf181047b0a10eb3878af2be9355bcbd1770bd6fcd90568b5384548bd4442544598108f1bf3c4bd24cc3)
(br 183
(k 9 14 0x5594e0f52b215a88956d38bc8999e629d8f04682e845a22204ab0ab18ca70b28c0ab2444ab0ab2c42acbd0b117a59cf331dbf0ab16a10237e459961025e8c79bf1ba2fa5ca220bd6ecf19cb0c7b7645b2e0b92f43747a9561565a8a08558bd4cc4d4b532dc317905d70c0bae1959222cb94e0c297229c74a6613527579088872afa4e8bd2d58121c5dc17a9a9112ac2b8ac8bd42c2f45e51130c2f465cc302b4eb1851b24a8669f215a749862165eb1e0f930c35661afabbaae15921414e7084296a30d570305352644d4e103ea6a558813d40a93d4ab0b938472a220ab4441f5351573944a8f72f48723c31c0b92347929c5883197a17235ab28634e1ace6ecf50c514e889560dd2223c98614e1bb63cbe95618e2acbd0a72c429cc36040d9222ae829d1111e469e61ea23cbc9812b25943743755d1ca889561b218e8898626a23c23d792f5f308f08d05a91a5f4a73cc2a423cc508d2e46ea4a3e4be8dd0f96eca708f2d411e7495a16a5f49d30c2fa274c30c32b46e96211625c4797aab83a58d2ba374314304a70a72e43e44a8a90ee6181a57d2c46eaae31a5743957d1bab282e58f19d0794d49905a93a558dd3d42d46083cc9d314758dd1ca8885f4c79561312cc6eb3a56c2745a92a1ba18f254b32b6318b48928f96bcbe8f723cbd21c6f)
(k 9 15 0x2d2cb8d696724a165674b5384b39693ce1ea5a533197384ad04595a7b956015d333d5751115a4cd13318124d7d0e789333acbad2126ba8bcb027a8559ca1332acf72f40f52f5752ca6043d45959d5a42f57d42c27416532acbad2604bd1752d25945a5973342e43025e9563357d3cc2746745e58d0ab1c231a49ad213aba9ea5f426629cab3342ac6684cccd2cc0ab335332a42d4669ca88829c6087996abc84697d19a9287c986b285a8c68928b55a59718d2d25049304996a728c29cd0ba9673d5b3169255331413dcbd21c16922c22c8107ab2eb28458e13dc20511133394ab13a1ea2ac2ce62cad384930eb1c21b24e98631a14ebc8b0969161634b51694946bc615250b55e4c3aca0d9254c32343cc6c4998d91ca4d85a93321c4cc928870bea667997206e4d6b2ec2ad230a1416ad8b1b36743045a89d08124d795d42d42a5796342d43057930eb29ea09b32e4ccf330cbd76412a5a86087d0a716a7092613a24c990cb8c2a667a8ce9ca5e83944585a9ea5e89917d3850b0b52ce22c634be9d215a5f45f49d3843144e9f21c2668bd30d57))))))
(br 101
(br 119
(k 9 18 0x5a83484cb025e8639da16a26c5499a19a4eb3a0b91332f4e51821ca76876afa13e668758ff172334798ab2d44d0bd0c716a7687689f16a668769567a82c4cd05899a5e8a904099a5a86189f156608669369284e8f70c11ca3d431ce10c716a394ed1e419b3fcdf9ab5bc674d5aee3366bcf531e61c31ce16b41ca768b782ad876fcc7b36352b9b022383845f9bd5f427d911a35cc50430466a4a15a093394bd26424ca28b919a5ab920b5335870e103f89330e5e9ca27466c16abc95d2fae19730ff13ec399aca825d970a310e10e3187b1e63f89289916a49858c3c9262f25bc1e4cbac6438b197507924d8f4cdaf0eb0ff2b266865ccd1d610e518b565420cc130c18418e7293230cab28424c3ddc30b295d704c386185a8c3274c3b3a30ed7b2e356c08b99622f4c709328c548b51732ea17a4b9d62fa3f8ed10225dc30d98f21464eb360ed0673fc40906d783f8cb902b999a26624d8707897324c0fe4397a728b98e56040b79da5ccc72742f4b99ca28cab0bd15630e499eebc82f25756f3025d59b2ee0e524c559771fe19a4fb0e1c361cbb98115d30e13a3d59d65d7356c7d04e8cd16a03c99ab4a66c2863cc396561461c4cdaf58cbb860991156b7afa17a33a1e62ac5eafa182395111873fc304729dae1819abeb320813358531a394790729da6358106693a304b29632eed6af2988798518b98b63cd9718624c33413a1652058733460b2e4f83b4c113a2d5810b099a18f6049309f21c9709d0b9304ab05f4932c45cced1e609a9995f4ae90e3b4a309330c4b81263998e28cab1e4c5)
(br 127
(k 9 18 0x22c2a42cc45963614c38fe28d250a32a45291622d5f07f21cb30fe45845b1a28ca10a30fe3e8bf5e4e1061d790a928ce11872cca71ea1527999a2ba1424c88d8615253345dca08f230ab18c293a1850a76749d0a10591424584594e668408fabc865cb3574e117a1411722a4538af94a708bd3d47998e3047881fc4387714e08b16f305971671675e4770bc9261264385e46092645b5e238285976559b1792ce23633a5148b06321c6fc45ab614a60ade5f868c68dc329c0b6eb868cae8b517a4990e126338bf05e8b321c7f6ac2fc5e4a11af1ab2ea305a321d6f1a31a3049b5645af230d5b57ceb1750a30930fe29c6ecc757c1626386d1e228c1411b4592d4830a510624c4db5e35e5f8cb9af1af1950596bcbf5bcc78cbaca32a2dece98d2ca5759b3020bf6bd876fc35e638bf30e15f17e75811a459ea6744096a2be35eb299d31c5976579030d6f1dc0f2638b50772745bc594b7b5e459062fc1dc9f013a41b5e4584193227c7f045860abe3b8664bab3664cc71bf18ed78b188b2fc1fd8724d670cc8bd5e45e4332b3b7e5bc304305ab2f57d03c8c15e464cc716a61d654c4ed18918130a594a101659d31a4681d4c157420c27c4717e4e828d5d1f4146ce84eb1a50af231a0ee27cc306159d2754159c0b093edf8df97ebc84face30a508d994e16127d6561cd9)
(br 95
(k 9 14 0x1d617a5f4e515d19a708ab9da1ca14e6689d11119555ced6643b5650ab14516531cab9da18e758669c21c2c0b9a2223b42f4e51b2222668549c21c218e768439ca52b3a09990e2ace519a3dc5dceb0a511a70b0a0a33b4708294ed1c2558df9261773ac768d930c1ca528788d930d5f0e11e22be55ceb1b24f85285e8a5394394c10e53848711c21c2642c45c85e916394e121dad1872de1d670dbf18c18e0733947090e9994ad78708729263dc1ca4994ab08d596127c08719d5ddaf30e998609255bc18e708a09ca0b676b7e558c359c11653af24597a1eca5334eb13a1d65483849f1566384396a26621cc116f09f2044cd593c47b99329c56c8b08b2f2898b526624c2d4bcb0208729cab0cd1812260368aabc926459c20934cc30a5594e2d4a539430cd928431c5642d4a294a11a2b461cbd24c1775bca72ace50c75f424cf71e216f614c695904090e2f57d13e75859442c64c1fd876fd792de318be99d32a634a50ab0b9395813b531)
(br 175
(k 9 15 0x394d594ad19d64384398261c2ce5a9da346639260b5182758c12d475b3a528dd0eb384870768dd25cc318eb78528c70c73b417d2d4e521d0b08722210e408589da1164943745e4cd21cceb866ac4c5a35f4a5087604142c39a317d1c23b5ab42c3946c8c60d92cc5498618774c3b452b5666c295a324ca71a30c31260e7852baebc926d592e045b561022d5a33ac2d4e521c3b58756c38631eb790e42c3ac930bb90e24dbf0b190e0c0b1e294875bc8b10b0528ed63c9325c142142d9ae658477cdd9c30e1b2a3acd498163cd9af23665953129c25c3950b61c5f093132356dd875876b5631ad785e4c6b565f5bf0ed1c2c3ace1da318708728eb24c7b017abc96a2c4ed3cc654624be8c66046aca08a08932f453818c81264eb1ba1161722b4be9813942cccd384871fc3ac11675b562e663ccd15d3563b4c11b214a365871bf1bf22c60875ab631a56c60b861c36346c95b61c29c61dbf0e1b0eada3618d3b456cb39d61d6608a08ed3c43ad8115d365ab7b456c386c3a3631a365ab1ab2b624ceb0eb21c9b09d08b3345cd5d30e1b117d70d9930e5d4664d5aae768f105e5751da3c95b14a758d92049f)
(k 9 15 0x974ccc10518972748d8b2b0e6c8c68c293a1162f2cd8b296161c22c22ca75cc29c999566685e44099a59ca93843564b91b1675d425c8db3a2ea65d7305a48b65cd58cb85b29c99a8a304eb0a70c165c204d90794cc1e4933c41755e41b573133102b395733424c5f4c89871795d44cd67334970812742e6ac8ec8b38c51b57d06d5e45e55718d5d4f10f11312044c4cd28c12e19d3308b1b4758a32ae609da4f8674e514e1333d6558a713321c156998798299564b8608e510e53b8614237a37ae190e2ad7363c3a61dcef9950e514c8702d90e53814c728a325c43956cd825cab61c64c28c116639e6cd8c88758e55e422cc10e556c394ab072956c984cce516a28c8321c2ad876fc3266fcab0c99bb2aca70a321c41aee1e6326376d6981226558c3831ce11bf1bf4cce5063b7e2ce729da5586edbf142798ae0bd28c5984596217d66ca111c0c65e8b617a2cc668c525ceb1413745582824cdb90b514e9a8dd2ac68c598ab25c1665e8ab5cce521c28c2d81469991b6bc28c1da565af46dbb30e64cab1ad0cb9eb6ecab20d771fd6f)))))
(br 99
(br 114
(k 8 13 0xb5266d78285a7574768295731136bc5c8de15d44c528bc8ed605bf2ea7697d0b92f46c83857d1da574790bcb4e2f48f028575674be94a2fa3b432a768bd5e58157c1f4604bd0bd574ef15b306ae9611795f4126c5acadf837ae659c60499973181285770ba95d44422d730ed60c2f4675794ccb2b5e0720722751108b072c081f43959432e1c89a83969d7309d17d07d4d42cca5284df8fe179444274a13856f09d0d39362b57910a1025e8409732ca3e83c98132e4984d864d973023e942779561661da11637ae625c2cc1fcb29812e65095614217a4d862ca7136284c09262cc22c5f4ce9262cca557c2cc59462c93302316ababe47a1617936460cb38cdb2eb285eb020a715a8889914a179594931792ca50824ced6042665bccb91618110c9b0a507d14aba8af99b60465d5d24cbd3ac142bc8c98c295a5d4668564995f4aea220ad2c5652ccff)
(br 116
(k 8 13 0xca90a1e64e8c31751f426c9d634b4843d5b306ba963163182575971635bd5915917d304b1a6231a19b26e61ab23065bd7d09d6e4c1564bc9636145bc7faea16f3057d2f432ebe873462962ba9593b43fc5f87f97a43c64421ed3aea7685e8ed31aaf8df95f32ebe926c08e795f06049f57cf30ccb866184f87697e0f27797d3855d66474575179604574c0b1aaf9263023bc878498c3302afab60eb9e628c499decb85e8284419825d44598617a4eadeb987989f18517a574c10b49812be61a360c3575633641de173336b798258cc30c331a5f55f0bc982274f317927d57)
(br 112
(br 141
(k 6 9 0x16ca16bd7920c65cb315b2fc284ab0832e46bcb317d2845f9fe4988f0cdace5ccbb93e2ca0ed3d58d060c50af249aba5f45f4b309330d5f)
(k 9 19 0xed31a0953b56f1ba21e2de50aba0f63f88f0a31667f85c8a10fa4f82cab798531a604bc855afa294a117e14a59855855942126284bf14a2ba4f98a10f1dc2fc93142588da04a962768dd2ba2048502fa50956b785097e142294ff3341ea29c509560992ac5e47b1fc334604a11265f88f0c0942162284cd14a3d4ff06d1973fc6693e1116ec294284ab3d43157943c6045748115d42d5f0498ab2be27d793022f242d6f21411130ccd05093730cdd1110cd2e692aca16522266af22162be618bc8ff2162ee5582f22e99a539422f28886287d24d7d0c6ae631ace9112ae16f0855e4a71722e65e4a35942ca3d4abaf2a288593756462cb995f28ac088588588124c9b82e5794457d3b430c214314ab59418ab28beb0a498c29571852f2be94209a9563fd772de1da3157930a7a85f5851661423357944424c6185f0931fc30d0f13e186afae6ae8f2cc82acb7af22be13eb9b021693d4b99570559dec08674ab1feb7b0a2e61736757919b2e6c0a8a1775bc2acef1af3fc3d55f1731fe57ca70ab169444284c31135cd0f6341661da558933d45dcc5a221865e5570ef13eb98af9970ab5bc33a88ad25cc8b08b6155d05bcab5cc4d45295d5e4b3a2242cab869c77956b98459861732f2879263fdd3062af218aae8af8ff2cc5bcac8ceaf2509023365cca2b02077ae62e650885aae40afa1865dc5cd0f13e57ccaa6e0ababa498ab8c3284674675792ba7a8ceb02c2b322fa1735f5951a932e306ce98b5742225587f9662fa3fca15e41423bcab0529112ac4788b43c8585cd0f24c7fba61fe2e6574b795729c674c097317330255af21ea2cc508931565cd410ef2e61b287986c282ad772f211143d7d15d27d376f49d05e5a7216d796f1a707695d24cbea16af85dd7d16557424c2d83344e8ed5e48328c4955f3fc24cb78ef30d63))
(k 9 18 0x30a12607f0de8f637ade57c12ac29fe7993a186b1813eac8c59fe7981fe4e89f3cdbd2c6ae91b12519707f962798af8ff2948b08f2be6182d8bf0c357c9f061abe2ca7fa3617a2943cc5e8a557c6b4b284594a14a5e9fe0a157cc35d42fcae8be8c593a46cb183a2c5b3aba97a1796645e49d09d37abe84e8bc8bc956ccaba35e4d8bf674af847ade59c2fc4fb1614a62aea58d1119d09f664664cbb16644478e884f91e0f62ac408af93ed6aea1722a43c8d795f26c47af27a8b996f03c9ad674b38618588b96b46b4795e4306d7b16ba86355f11e5cd1b03c98a2e458b322de3fc3fc4f8f246d9718b16230d635942fc2944f8bf22c30c8f0a711e26c6189f1e4b1aae7685296313e30c8d9b26684dc4d8a157c59cb9a1e1da0c531659dbf22c316518619da8782eac695b18b26ceb57c9f0991421521da444713ac0721f454b3a27c0d6d7b163164c85e9425184e85d47113a302af94213e1dc5044589d285670509671dd6308893a4d9867f86041c43d46f0fe45861865ca1574c10575351da7a8a115d4449d5bc1824d97e559ba05e91e798790bd0f31ec9d17515727420d7330c2f46189b58cef))))
(br 97
(br 108
(k 9 18 0x1222183a8dfaca17e7c8a298d1ba508cd28c63432a7f89314a468e60308deb665e87f99ac28da86a58f2eec28c29426b49083097a142d985099ac68674ff0b34455d0d88e163c1e64f8cd4442ce5e9fe17a334f95946707495f2ba4786e88f5bc17a12e6eb0a1d261ccbaba7f8b78d59fe11a4995d2fd6315b03792e57c32e4ab1e27c7f88884a99763c7f88617931e53b66e18ab8cbb0a35ab795d4cc55c55d6f2e62be5cc931cc31e498ff22233a284888e10e163c3849325465cd68c2a666542858d6cd870ff19704bb2ec7863db3063c6f5bc7f92e15b8619d5bc3e424d8f1fecbb0a37ecaad21f2a285bd9d55c2de798e15743e4c7b02998142c39262eeab8c38e12aeb78708935cc7317304dc8f2542844713ec78ff0ac9f25f946de861ca096f614c48c79ad5846b5810c390f5e45f852abe1c2c087c87c94a12a3858f5845e4ff63463c7fa8a1973fc70911575ab18511e1fe5f95d58c9d18f2be302cd84e83e46346d0a12549d63c1f24eabe1f266861d8f2de57c5197a4782955f09d2f27f94e18112a7f8b32f2302ac97e0c3b0a5dcc69fe57c1c2c184e926c7859d872be5285e89d6049f46c25412a7c82c24ab0a4696567411e43d9d10f5e429423d592f29297a11e57c614ff5743a427d6714237ab284aa8a2862855d374c1)
(br 110
(k 8 13 0x7327c57c4f8b789f2f4e90d593ea189983593322c2f55f0ab5bd671c332e2acc089f1a957ca10244a128a22c971431751225096511159c9f0a30bea665a48b2f43a43a48b0972be2665d537284b38ee7f84d83b83b9427f814688965142c784b93708b284ff27c55cbf33413e60a1e0c7916888528b29fe3b81e50f2be0de0d68791631e31e605373fca10952fc63cc282ce43b0a33a6158f4446ace90e91dc57c7f9424f85bcc0b622b43b57d32e458da076afa4baea28c1dc28c4593e6088d98f10e4dc912f4eb)
(k 9 16 0x6ac670c128cb184185e4673fcac8ce81cb5a65d7d18f21e20c8f2f420cab8ee1972f25eae60bd28cb18d598714647aca034af25d4b2834851b72be8ba14665cff0a3564a11852b211e2a4cbafa30a5285bc63d37594b98ee0998f2ba847a6e5cdb9386be8af9653fc09f5cc9bafa2ca25cff65c61412ec7aea5e4a504f89765c26ecb91e2955909708f3fc529625081fe4b88719727c5296611265c5294e0c614ecb9de112116318a52fcbd0c78ae1792850f0ff08f0f28794e21eb98ba88b2fd113ac2a44dca717e14e11eab84f95726cb98ef1dc23c758a183eaf223d0f10f28cab84795f21e4d89b90f14677858c892fcbd0c505494e27d0f02443c93ec79360b12f46285f58f26c8f17e889da01b48f63ca10c788323c930932fc56422ced1461462741dc8b55c2bebc865c274a33bc4f85159930a45afa1de27c5fab2508c785189d27c27c2ac5f855b1e479168899a1422fa888bf2365482e40f24f8c097923d8709f10e4584a93a4985688f1870f20b921c8b03692647824d3527c274952d51118d09a95ac38bc93a26aae8595112b2669421130bc94e3c83c90e498635810f215628d8f2845ccab93a07921c574910872ac2ac9d44413a8881ad3517e5089313e459528785bc564a12225f8b996f43c10e87b1e2de17929c29cb9088af222c8f18f2850f0791deb984f85091e11633abe17d23cc097ed589b85dd0f31e26e6694213eb98334a11225f95f0889792fc5e50f043a1ec795f22c5e427d730b917910e498669428783b4369262fa50a6e142af8f2cc86055f049abe508bc97e8d9d67081de08f5f55f28423c7713e09f11e6055f31e2fa9b926181284bf3ace9)))
(br 95
(k 9 16 0x62c3165e85ea423a4eb13a04f946608c58d4959133244bd14a17ac0876aca759fe0a913e1116acb7a820c55743151b264eb0c08a53aca721c4d462ca52acdd022cb2942564768758ed2b61d6998a74444cd5727c2d4538518a73ac599fe20430a3898733abeb5a0a33fc4f87b3b43167691e44cbd01eceb29c5a8ed2945ccab3345f44c87b92612653824cad2d47685e55d2b242c2645a8632262fac09352842144f84f9ee528ed0e79ee49ae619a24aac8a716a3024285f4f724c2840f6498852d461ca318d10a758538a1334ff0a31793aced59461c6684a8538998674a75745a90e7287693e75893156093394b318b08d13e2de3daf244c08f334ff28c498ab0569793ac3ad5d17d3345a90e0ff3ac3fccd2cc8b4442f22de1ca9990e08990e605d109f5e48b3ac51aae70832655cae87b91eac9813623849f1ad3024981ccb514e27c2749318d0f613eb28284e111e4a9462ba12a5a9651d629c418932f4316284a326456c0c623cbd132d88930992849b3fcd9)
(k 9 15 0x6043f8c782855d3dca31111ee6049d1ca1c20790768f202e8f28791649843c2555f15f23c932d4c519704f9da1bced1fec595d1ac21ec5b1663cb7b2e60462c4294a5e863d730a52f487a860ba9827f9422be294c53742345bc1cacd9373fcaf92521e5e86e83797a27cc1037b1e57c4998a6c85e85e85e896be85eab217a88823c4b2c45bc8795f29432eb982199722607911e218bca26cdb1e14a0d6218be98f44d0f0888f2af93e31e0a6cb8cb94633614a65cbd16c5e425d6f2d2e1850858aca14a65cbd4dc5944448b1522f55f3fccd3aca702364787f24cc50888bd26e045b2e304bd1792c56510f0928fe5288f05e92e18b4dccbaca7f8b985ea1eb790e0871832de4b9fe24a22c7f3cc197306b9b1e14e8793e10e14a3f8529fe57447b564587f8872d45749f17d08f332529110a117a294ff29d5f3accd09f18d57c728c10b2abe27417a2949d5bc1651b4bd13a65d8f09d304f33642f46c8728e11ea2f46c85e92613a334584ce8bd19a1412558d187594d927d8f3dcb3)))))))
(br 152
(br 182
(br 114
(k 8 15 0x17a758214624428d25e8349aa514d306a8a70d5624891135e4ac8b902047f182ac834af22e4bd32c6fc7b9330c72e62b269843a22b783b453b7e4cc386d39c3504768e1b26c89731935dc44469b36b799604bb26658d563c444d88e1ade196cc8bcb020b7996768bc94e3025ab2663cef2ac34ebc8c0b922f2cc82f4bf0bf2b42fcd505c97e322ac98e302193634ab9812fccb6fc34c6a85c8f92fc29657dc932d1f19730217934c658bcb36c99de15f32a2accb1dec792628a1112ca3c9591652e45e98e7f82e6b583356b22c2f4b3b12182624ed2245ac2ae45b122cea095215a21c10e598ab22c1662b51f1a716a5e965182df8b5aae0f11b1205bf0a959ccb0ed3357919924233a59465b1a14a2b5575642a4558b114e0fe2965595a0fa2ae604a595a47cb503fb92674bd3e4cf)
(br 117
(k 8 13 0x15f2e6c09210999662664f835659abe498c0911126618998ed2fcc10bf3dc4cc2fd6f3561927bb565bcb98ceabe1fe21d8f1bf69c3fd931e433664c5face57c5158f6b463c5a55f1991793056f44c17a2f26649918a2e48b0e49796ac5e4ed0b918acc8f22be63c34643ade2bebc8bc97e4ccc118f10e7bb02658af8538b50cbaae998665794449f0c12f43dc27cc13242be63c9f16a196588bc97a2666490e17919963c9f19231aac9da18f25c22cbf2be6199a0598c36fc6f1ad1791792d58157c57c59c9323c33437ebc85eb2649860493324444605a72de13228ab78b798210a2f488b2edf90e7783c4b897a1712f4c32fcd3)
(br 118
(k 7 10 0x5141455e58122cb1856b3219b32c6458f19337ab88649710cf1724d4cb2d58914532c991925aa6a6b579604179514cb664c11891822146285c96a2b25e8cc8990cc9021825eaf211610a60ab218e2f4c68b5624cb05648516a60963324f117109f10a224224c12fc8132c638449862ad9d6640c31e460a22558911125c4608bd6755919918d03c93e638bf444b9163324cd)
(k 9 20 0x3265a49f0b316b2664582e4538bd30c5acb33047b87f8c131cf31453e433c0c3484b497a2f217a2b22f4c119a61aae242304c694508b214a71692ae0855e58157cb92ae57c458990970ee568a914630c70cab19326c06f2e41bc9b25d970a90cb9864d8cb916678648b49936b4a70ce8c5956b486698b634c9866a8a4784d4c104d95264b028f9e6698d596f0c4b5a8f863aae116116625ad32c1bd1a56908f932564c16142ac17ece8ab2244cc31d9d2644cc61982cc816ab4982182ac97a0cb21c6486595610e5385e8de17a61832dab2ae3225e58157c2f429c4cc6756b2f48705f4bd1a4c315f0992f4932fc3245685649714e1bf62ccb9562ce17acb926316604be97731264a6621626a558cb926a08be8cb99b34e5584c89b14e64af28f9a617211f1963e88d2a4362be98a0c72e4851aa17d30cc10d31635f4bd01f57d3dc324bd19d58cb518128232c32cab9860fe5e8b506598660ace3325a4515ab0856343625c9890b52a4628c11635ad1f16b1823545a99615237a2d6658d22d418d624b4952ce8c12f43465ad892f2c09162d62d6324ac8ce92118216a409995e51f0c12f4cd33cf1054afa2d42ac3e4a33dc58cc702d57d2d66598217d2d26097a09b1566089716a17a6382d4cb3dc30d633542d2438788c10931925aaf219b5e4a7169654b58455971e232e6086aa8a17a5a8ef96f0cb5a4a2aeebe8bb96931a16a2ac49b260bd634a2ad61862642d5796040609965a90e10e538c0986302324ab5bc19329d1112667418a88b022d2604bd65dbf066c5eb3a2f25acab28ac09f26982eeab9a663c332ab98f16932485169061ad260854885634bd0b7afa13e2d58f0c12944cd6b08330ccb334ef))))
(br 178
(br 118
(k 7 13 0x2e458cc932664864b1665cc89850da85a86d5f4c96a45c833d8517abc982c086155933462413647ccb172d8858c933026385e56330267831db12ac3b2d78e88b96446bda90c70ad33c65b12c69ca0da1820c095a658468b1304e55e545)
(br 181
(k 8 13 0xb19de2c661c4798658c22ccf1632fc30c5fb0e708679e630e7799a2c62c6156669c23cc7798e1693cc3cccd0678a71567984598631cbd0bd3bcc1033419ab49c2352c6b8216a3045a4cd61415621d692f431aa29f2b788519a4db6edf9eab498118155c3d58d0c69813d46359b5bc484674cd28a7c86345c8bc95a5a455c7c94e325bf3cccf0cf064ad2635bf18d0c3afa1825e8ddb1ab48be8f951408726cb508529ccd65c63410e5a8c15f41865a85a90e0872d4ab169304bd19ab79de698f92ae63cb19930acb1ab795a0b96c4cd0ad19a63455a4260408b33cc985a88b634ab0a70acb1a678ab9de0876456f34c55cc096f31a2de5585bcbf34ccb66c3fd7304997e156778ff61ce5)
(k 9 15 0x5e8d516634cc15a4354c70be9a6648639c2192192614e1334484a29f20da2f4a2860a2a182638be99a7784556f0c8afac0860ad2182a2862b1a31a2426997a2d2669d618e1a6908910c90d32f4eb6542b46a86a8bd4841ee6a8bd1928a8ce8acb123e45647c95a72817a7798219a758be9a66194e0639de4c9690d31d66358904a9d6648e091f30a634e10d33e42b41a6b497a64c5a58930263419e729fe1ee3958f07b95a17a699f20c9ae2b48c08c091e5e81bd693dcc9654b50ef1fe1fec688a8b519a3057d34e0ad17a759b905a8bd3ad810ad17a6082f4619d65f43ad9d0c13cc69a4218627ccd324384de8bd19a5f43bc334d30cd1ee3242f4c1354324669c2ce8c78c9163146778779a60c1674668ce992758ce9c26186697d05e9d617a334c90ef34d9d0ef2fa6a86159d384b50e12de192334ef0e13fc6b58f0d517d34c708cb99a33a3fc6497a5ab26b48708c09b117a634d3061a422fad898d33463ce53e417d5a417a649d6604c10bea427b8ce97d242698759730d365ccea2a1c24858d11119163c7f9ca1af5f4729733221d630c2acef0ef0ef5f4d365c2fab4b3a0d365d8d2d58961c5f4a28908c28f9242be96a0659d6a297d30414267855982728565211ea30a062996c3a4275864a2a1ad3ad81075982a28514f533c514e11872ae30e32c638cf2aede833c795146c5ad1ad604e52b42d266cc118e1821691820fe8a996c38648ff604eb0c11921e63e4ac8af9d6908c3877ad232e75a2a1ea3bd8134c102ce8c12be336c086c5af58c12669b0e7297a2422ae15756461a42324c10c15142b464ad22ae0bd15a408c95a4a287ca42ce87c8c78c78b51e4be8429f24085e9ad325b1187075b0a17e34dad1853856905c8e1615b11b13951133579)))
(br 162
(br 190
(k 8 15 0x1970bcb3a356d8b5e31ac78334c31d633a2ced899e19a6086196f3541d6c78ff17e0ed664cf2de0b533cf70d519d384768b78ff6c5ab5cca10b397e33a3a4304ad1da67865ce931d8116f06e4ad352d598d2d65bd670d7856b1ad896f5cc35ed596f67463c6f56f16f6ac2d4b79af3ac9a95a19a708ed22613e34c678ed1de3eb622deb582b4eb0d3199274e11de0a92b4f10508ef2a4cd6757932c1692b4cc9c215a3565a85a4569c25bcd30559a6152102b49c266b3a3326a8ed06396a30ce905a4bc95a698b50799026685a809934d791865486996a569c21ee2e6cc9aa0c730c2de1c4c334ce90f116a334ed6c51f1691523e42d46086083e96a2de569a615a638cf0a9335790cb0d51af2de698c119acea660ef3346a86756f16f2d4d317932d871da18e156664ef0cc9161992b4d333c1a6cbb0e17934d6f5acf5)
(br 180
(k 7 13 0x31e305930c73a43056b0498de9fe5ad730e11aac78698e147c3546985acd333cf51910a95e4cb2b46546a85f8c32ac6a8590f2638b78e134c31ca90d50e134ce92741962de6989d1aaf49c12d41ea698e919e1960cf5acd31ee708b98f5354ad093197274568758ad6e4c16745ac2d64085696b63dad065ad62d6cc85ac816b40cb61c813323bc204e163c32ca9674cd)
(k 9 19 0x1723722658d0665671a95cc9919e394ed16b31a35a34c9d0b1332769d21992647284c9d216b3a4ad6743bc5ad6f18633cf90372c99fe0f2c79d61967281a4509ca3dc7a99e054ae6ab9a70dc9cad89c20cb2e672ad60c11322a4326558c1394394a132c2d4304f10cb0d23e95229422ca1182728729f2678408790558930ba549ca1265acc134c3327585f9ca30c126204a934ce1060ad63e47282de559ca099304f532c0458a15cca932c18e65956199264509661326189a96b34ce12742ac2049a861ade17e294e532c1355bcab186698728729961963ac6995230ce10709521bf17ce50a9284cf2b59d0559ca2c408b674e51e219d3947c96a6787c97219d394bf18626a15272855cf92e455cb134c34c3e4e527405496a72b3a0e8952ceb321520a931c24cd3186ce93a1f2d89c21fe2d66649a9a61a62d44d4a93842a4cf03489332c1fc5f9561522ac589a614229cb38b533c33c5598e7295ac68568a507284798714a549c21c2dc8549f2ce8528b91522c4294f971435622cab859832c5d2a45a86795ac784294ace9021ca19669ad66681733fc27c5c8ad63cb79d62d4cb0265352144e8d58f20b121456b326382b59933c26a588c996b3623487a93233cc105599e31c6c424cc108f8d25686099e659ca362304cd3b5790b587f96b664e116b2e455c17eb59c232c34c6585aad67a8664e117218e2d6699d256b1a16a6a8cc869af2608304b597235417324c8f95a74b5a0f52e6b58c3b1a0791827794a66810a588bc95a3c86596a3566686d444b3260832c734da8de94275579304b906098e2d4e93b571)))
(br 180
(br 190
(k 9 14 0x6e463b7eb399d18919d33c3bcd3326cb867b2e699de3ac7496a27c65c9996b18127c3bc698e91d65a9820c31de608eb0ef1d23acb51b105596a27d9d33469b0e16a334698d506099e18933d8f2d67886c5813adbd2f419934d6f0a909d2acef19e304599aa18e7084f9d618e5586a8b797a1de648ab1c269a6616f31c30a639c20f72ac6f4871c26982ad6b33c8b1922f4f10e12a4674c119319d324cd0cb96f6f56b16f0f11523059762434c70831c7b8d26a86ab124e94e0569823dc5e56333c2de3dcc93ac32e5585597a0ba4982246490e3bcc9087624b8956b795f04a9921e42ac8907d15a4999e698699711527096a7a80e631c224b530cef1873a40bd3042a49d09d6f4c93ac1bd21cf51713a410eb7821d6f6fc10e24cb565c274a73bc274bf0932deaf9a60df9d62fc6193e1d60873d4d32d427cf33343242e2618bf2d41864a8ab0ab1b4c70eb09d31c5f9521bd30e4f8ab0a930ccd0c39262fc618ab34ce14442ac17e5a8ce99a5985598914e2c6ce98e0a731c669860c5bbe33662cab4cc36262cab5e4254624e130cb88362559c25c4b50ad0859c25a85599a32a5e4c917a0e12745a986ce9a60ab33a458b5b3218e156669c21c22b4c48bc87096ace9a667831cb501bc951935c4b534ce947c266c995f055a66c78da99d61c346898de9331866546758770d6f1a316f61c2dec3b8eb58608ef05395a1e435ed9b86c98798e10ab47c366c9b721d63bc788f763db10ee93a0f25a8ad0793342043c8c92a4274569c2ce85f8d98c1664b78bb9a6b5af208f89f63d3316a38631edd9b31b366d790ad17aca8b79b535e6c58759ccb)
(br 198
(k 9 16 0x9f0c358c2de17e17e7f94e09d5bc3fd6709d33ac7b7a18acc8f718f1fe16a2f59d61ccb3ac30c2d431e5ab0e15a549d617e7b8c70b99860834cca087f94e1066185e5112ac5cc47cab1feb598e0f28898933a29c5598e2d6548674eb614cb04992a614b51ee4e9c20e10933dc2825c87498a2d4f123416b05d6f41749f22cf11891de5a97a678ab8abb7e2f25059319762417916a33c8b6bc66cd79bf19eb398771433c5e8cb2ae3b619ed19bb32632cd4ade19619670855ce10933a4bf06f3d41e25e85a9c216a7a99e02a5bd2f59d1ea196c09dedfad61d219155c65972185274e111f3146f4cb8b7ad65eab216a3846287a8e91c25682b4439c20ca2b4c30f52aca91871876b4384ab16b2a49d08f9ea13a2245ab7a32cbd444d302f417acba66ceab22b261dc50679ea14e2a42a59d3bc172e29e21e25a84e8ad15270ad60bd3ac29c549c223e7987098727c0f2708a90468f22a49f0eb34c47cf330c1d66985c479384b5444cd)
(k 9 15 0x3122f4b598f09d0e922c698f72b434c0ab12633cb534c5396332434c789aa0eb13e88853888952708c79963bccd18f19a18616a788cb58c324eb0f1065c8915224cb53bcd32f43246a8cd3dc2eeb598731e1c2bc85e8cb0d31aa3a431ce16cc2de69ad6ca81c2ca8d529c6b4c33243544cc254a709530ce10e1774774bd1528882d4c93461aa32c49874a229985bcc931ec3869ad6c493ace83055919363cbc8759791c288832cef0e147c3058f5ac0eb61c2b4659a614e7ba2a30422c61870ad617e3bd8711131e47d931b909f4448f8bd6c4cd0cab921fee78c791f1876fc385975ac6044cccb1833027a91f282c993ad6822d6b18e22cd53c43d42deb59e2698458c49a60e2d89112a40ab3bcd31aa3127896a19762461c69b62758618b50c30cf22c5a9a616a6a8d89d66086c4d53122e434c708b59aa4e831ec493a6c4c16b42a47a86986995218932c9d16a758cf0f53543ac3aca906796b2a44e9a6708b78b791f34c6a9e2568608619975643acbc9bb069b767a8bc9873851116f23e196c786585497a7791107916a1de549ea3722228f9c2b583cd112d66b4222384796e5b1335bd0eb11534c6f4548953c41d64096a2442542e22c96a2a4c10d30b53042a4f119e3543546386398234ce90a9384ad0bd0678d31d61227b8b237e1a6708e799e102658f25a83acc115a2f4304d51c219e30447ce11e43541a4c116a78b7a0eb0f25ac899963a432c619c22f232a7156f19365c1e4cb8708b55ac88b7e699524682b4538b53842f230463d331955bceb32c2667799723e57c68d6f16b2b21965e88f9c2df9a60ff31e14e504f565c0d23a4bd0c363c27c7f98f3d42fc4f9969983dd8f1953fd6f3549d09f1866fccb8dc8e12e21963d477ad613e384618a74442ac598ad14eac8f20599e62667a8a716a2e8bc888b0e4f83ac79902658409593dc590cb1711deb598f0e118f3ad112a4cd67585)))
(br 172
(br 144
(k 6 12 0x16f37a23e31e6745acce9a658ccf2f413ece99a788eb0698ab2f4e50cd8f71a6336728698eb1ca295af5e4cb6346f57305bd9d326624f10ceb3258c675931961967b9aa3125cc5bd9d3ad7d)
(k 9 16 0x196c787699719d64470d892d61dabe8be8e299d3125e8ad6556f19d52c0c7266d7899b1ec2ac63461da64ccd2664d42b4e50c10ed5bc0cd304ed266be832d6f3959d06743557d4cd1f2e632665cdfaae32e66832d9d0c337e23e678ef18e66ad604c9891b44e9961736745dccb9bf55ccd3b444432d9d2e617e33d57395850c782fce5274ed2facab322c65c4ce82ac9d1a60d35c47904f9d6222709161de38434c7930d7909d2e21e6698f71970c33e4e10a532e77a660f930a33acc9c219666cef5ac6642fd8518e116558bd0c318f2ac5e84e99927d113b4724488449a6142498ad31c2b4779562cc59c4cca08559dac88184a15e4bf0ab34d1105c8ad17a69aae0892f4508ad33c2ac598bd19ac785e4c899d2ac2f4444c499d2ac7f0b7b3a59cb5926df8b196b69c675771af28222c1332ac615bc5390e5f8bc8b589994ace8558b9614ef0870ab3bd8f05b33ccb39417abc9671c561422d631bd31c77ad665cd316332c65cb1ade5e84ccd30a132c11a65af27282ace50e92f4ad05eade322b599ace8c48c299618527428ccf09f1964597a1de196679ca31417ace99ac785684d8b934c34cb58c72f4628699d20b914a2f48b076972cc85c9a6678e2861479674cd47c19a618d30394ed644cf0c79135e4b78cf069b2233d6b32c2cecc93eab9e2c68b58b1855c55d676f46f5634cc19332c619336f4b1ad6c2815738a625af19752dbd04598f6bd936157905ad33615990e50eb1caab8392abb7a34e6f56f2f463d9965430a0d35ad971975c433d6766c1decb9bf23e1ca2de445b905e9a68f8658669eec7b36bc8ca8bb855ace63c58d854cc18e2ac679ca1ca758e1056b665c447cab1326986188b1ca66af2d7b1a0c3266dd96331a18211165d992de6342f57962465c63c34cc15e5935f515))
(br 160
(k 8 12 0xd68568a90bd0bd7558904990a2b4ab31c2b45ccab34c0d28f97317a6781e51106916b6fc2a4a119e5699613a284284ad0ad2e434c2f4cf19654b127285ac5aca92f59d634b883ddb1065b1ac38d48ed52cc39776c5ab0b597a3b56f16b2dec98c3997173635d50c397a5e42a4ad0a96242f4b91aade82759d16b0cb126758d531a568ed6641892f25696f6f4196d89da17218732db10ed37ab797a0a118e5691f0ad32c2a5116640c747d6b03caf28886a56b03ca222d656af26587f9ad0ff5acd798f5cd8d39585)
(k 9 14 0x1b5ad0ef1464e9a635a33c2143249d674ed0c315f2f41a63259d3264e826cc93b4eb0c515a1d61922f42de3e4d33bc9d67418d6ac75932304588cf09d1de649da5ab0218e2de2742847857d2d4674be98e1461f5b13840c32746785e85eb3a69ade77857db10d39b16b46c57d61c61d9d3260cb67461ade06199d2b4c915f2f5813ac1323cc7b9a61527082f44c996384eb635151811b11dae69950eb0b59a72e6c098e111605991a7362c3b5a0ad664c082ac5e99631db107cade604102658c71a63c96a0b53842b4a91821525e9d6ce8294c70b798e5584e9660c7674b50ed2e4196214b92f42742e4ed2fc2d42e4870ef2ac444c09621165e9a60fe2f4674b51da67867833c79172658659d612633cd30ab19e6395ac69ca14328c3b428d7964c27c618893ac5bd6b0b91da6a45e85e9d21dabe87557d6742a4ef1d65e8e91671971d2c9afa0bd3a434cf9192ce86797d192674ed0be9a6ca96ac083d4d31723e434ce92c63dc1eab583bdc91ab0ef5aca97145e59d33215a33a32cef294196156ceaf22e4ed030d6f1e4384a9444cd6340c397a7f99633c6687aad61a65ac34cb5b8a19632e698cd64c302699991993359d0f93326aafa9082a43856b0204cd3bc1025e9d6385796f41a6de8ef1aa0b59e6698f708b3a4ad65419ade981332654335331812e6b58294ef05a99275888840999284e15e422458c11e7796b34ca91923541a6549d65eb3a0a90b39112a5893843acad05496a1265ac619a631ce905e4a916b3ccd31d65e8548b59115e4cd63461c5ac1c25ab2664875593222152ce8754ef30464d8d5e42a47559d1113346a8c1664604ce96b3a57d45571)))))))
(br 154
(br 192
(br 188
(br 174
(k 8 14 0x3363aa5cc36277b36cb87784f875b06878ff61c30e559cf0cd9c379c072b8af38d373d7330ed48d4a3e0a3384728eb17334c34d8743da719d316050996608ce9c239479ceb1a6cd8659f30cb70c394609d634da70728e1285ab30eaf8e1869b361c2c38c39ee30e19d61d5f3ac17ace98719e72826ed58e56c40873955f69cb0bce0315a757ce194b26ef38f50e5674c105fb360e7b36d3b161c23c6758d3039499795b157c66cd8b2e29666c6ac60c9d332afb3a19d66443c74d9d325870182ce992c3ac2fa81cac58ed69c69d5f33a386cb8cb95f3d433a69d5f315d96fc3f2e29d1674d19a90eb69dd335618e21ecc85ab0e3047cce51b73acd5ae635268cd5887b0e698384b50e131c608d59ca3ad370f9ba66ac34cd5b76af86a5ab02cdf567467427ceb60cd5b7e1d1785bb52d77)
(br 182
(k 8 12 0x3259d3ac6acc899b6fc3a25a91570d9d0c11a66adc50cf1df6ad0f1cf1a6cd87b90f1a6e199219b3059969c62c73da30e0b566a47cbbebabea3367286086096a22a30469caf8bd2d463c6c5bf1c359ccb3ac66c5d4d3b726445aced1ee688e8832cc1324778f733c2f487304304c30609567a8f71f216a37eb782d47caeac79de08b3d4cf34c32231a5a85595f69cc717a08f3e4126d398f2ac5e85590e6983e49317a678df843a262de558cf32ce579c60c3ac878e510f33c665c308f93632423e6496a33cd369c37ee0832cef17e3dc1fe659d60f53e45598f34ddf0b56ed9b19752d93)
(br 198
(k 8 13 0x1a2a28264b53841c2a29525685cce11d90ad2d42ad110e10b521c77b3a69857dbf1bf2cece9933ac9d1b934e714d899d09922219633c59ceb2b4514d30ed61459c52c7656757d9d2d5ab0c50a90d3274e10b5344674bd3dc3ac3442645c97a698e107595a384f7454156384698cb274768a10fa93a2b26c4bd0658d22e47683893ae285eb3a0ab0f24ea22da8698bf18f2be658ab1bb19d73c66cb795f6fc5f0c793719e19ea5ab2645930ab0bf24c67a1e1fe638bf764126709a632c2a4cf0a595f32cca8bf156438cab7eb38438ab17e156638cf28433cf92b4e5)
(br 206
(k 9 15 0x16a1927587598222a688324851d12a45a85a85a91e4c9a61d13ac09334c678c21de1de6883c9d632575304116708639de0f2324c10e13dc19227c79132384eb0c934cb50870cf18e7787a8b51de6986082cc87324ac8a93ac7090a0c31ee648990cb3bc6643c8349820d25e8798f7324d319b2e668a2a19e1ea30c679a60c13bc698f71326881a6b99523dc764b5385452b426433c68ace2645088b32c744709451f2d883c9a60ab33d0f2b4264b50499962f4eb0294ab0d11a45e843cab1fe4c95a639ca0792b20ea648eb5d44c8154990cf09b0991dc26467916658f20f2708a12d40c921eda84cb32608609d642833cc10b510a384c71753aca91d10cf43c5a8659d615a1a46089931ce53b428a728264314ef0793fcaf8c10c12fc5499675847cc10ab07d15a4c9ca0e518a3c86447f264264a9061932779d663816a65832cb5186778bf0c71de4d9d664857c265bf3cc7a8e516f10e5e8f90eb10e6485bcab0b5264304c30992f47c81f4b5324ef34c2d4314eb03c9853accb0ab0b3ae628c790b30fa11e778a7173314519320ff2be349422a4c70b51d631cc90c30cb21cd33849d)
(k 8 15 0x2a40d2428d39b5326e285cb0a608514cb61c18e34e47cc98a1304cb27431c21e196e195a15acdb2a3b2da9ca10a36a34852db53044c9876c417256862836652cc12b4690ad2a5d11a75640c998e3acc132d855d41d61963cd751deea83acb9077982648e12d40559a288861dbf32cb51e45889f12632461822cf534cc102496a6fc0932d4d343cef1c23683ac678679e63bcc11a2384851bf0c11e7344ef1ee16a3144c8b93ad150eb18e2d41fe638b91564586c5910872ad670871261a6708cf43ce51610e798e19b31d153843665a8628b52acd30a5063ac2708ab0638fa18e569327287d4bb9de3520ef30e5ab4e1deb085aace7581671d64f8ef444b5384c914b1bf0c537e658b0ace758f50df8c334cef16b16b2b4c93049d09d1995ac33661dd56c42746ac60972336745b130e5a82c456b62196609ca0b519e5c89d0d2196588608c5325753b5ad)))))
(br 172
(k 8 15 0x16b5ccb39850608c934c304eb0c94cdbf47cb78c934c9d0c71ee15a699c20b33dc42c438b3304d101666895aca8b7ad67285ac689ca3c47d0e50df9e2689a32d63369997ace8b59670f71e209967459c79d6b2b4e56443c45acb39a6c2b1a16b052c9d2ce608cdbda99b0a19159c6451f6d4ba8b39450d3bce8ab2a31230aba868982de84e8eb061b462ce9996b30433c4ccdf9822de4e9a626e7b84e8d16f4ba832cd116f5ace5674dd06fd9b08fb36bab0a1bd13a614f11a72deba833d6b30573028427c284c9374c16f4c686f46fcb5992132cc982ceb222e615a132ceb22729da2e610f33a3ad8326ed38ceb363064dcdfb4633633a635a7306c881ee19275b3af59bf65d5d)
(br 174
(k 9 16 0x30e28465d7d05840fa4eb3a639c23b44541ea769820d6b3a8a9c2628df8e12fa43cd301759d304e51970a71fe2be34d1f6fc2664597e2be5088fafa18e30d0f3759909122a19d38431cdd664c3857cc50ab3bcaf98b31ce10cb1d66e93a16632c5f9ee18a3ac2cc2cc950c318e5099d18a7096a3166343d50f17e3bc8f9a616a2f4698598a123e1f4c70ab374e56a49916d32e0cf3941168f8cf18a394d30cf3b443c6fcb69323b2c89ba0dd37ace911385990d11a62da674e5050b2e47c2f48f8d26e8688629d63d4768e51ab17747ccb9ba4c8d8865dbd34ece9c2d4952063b162cce108f93ab084c9a623e6b4e50b0b16e28b6aea10e2cc3b4f512a274c116119b62cb6b120c11a67a8c52c212ac88459896add905b46298231ced09518a3bc2acf534c166659d61da2ac659ca1bf584e16643b4758d31ab5d4b08c49ca1a609534cef1da196758b51ca4c8d59c2d49721ab2d4644f70a13046997d0b50478f2274c70c704396a619d616a4ccd30ea97d23c23d9d3043dc639427787b8eb1825f8618cc98e6c46c4eb0e28eb6a462d7d0c7285ab57c16aba85ab0e3ac69a1e09d07730428cf72843dd6d0c1322322c39972cc43c6985a9ee274c50c515f34c3149d30e30431c2d4f7182126758d309f1527a85984a98216669a2218a4eb92c58c198b10f61d616fc1913044e9ba17331c4e85b49b186609da3165cc7a9bf34c644f747cc9)
(br 182
(k 9 15 0x2220c569cc12ae58432252c59972e48e0967099675a911f11f316e499d3b431c768c10de8c13b4b50b53dc699921ea24cf9099192cc86f4c91a959c5a9de3ac788ce91f3059b0c960c66d970c93746244c87785e9e2648c49821b92a464989374d10c59a757cc4865da91753259b11f192c89da1823446e8e53e5b10429920d3324c496a42c37e336c790f34c644be94b33c5fb163722f431e5bcd317a5a8bf0c10b5394cf06099e768758304f3b1e699864785c88b33a788a58792d5ab0a91c9324d4aea152324d30b53dc5d45c9820d1304f919d1753b59931416a1926080f64596a7899e1922a47b9ba196728619a68fb460609e23d47b87598f32c356b38cdade332c79a63b418f5d5b90c1664dd2a4196d598f0cb0dd6ac7bb7235252cd30d118232d890629963b45148a9bacc93231e152312789450c330421cab34c63ced0d496a2cec4860878acedc878966689721b959c0eb09f375b959c2f4778ed23c3acb306eb728f8c791f0ab62c9b3041963685e87d6f4714f69b9214f10eb4541a6798ef04f98263ceb0d32ac7696a64a6634611f1caf3b726246fcf91b537e6486fcc11e237e72b3218d644e185fb7eb38878b9b6a322c688587699618e6e8b999338667a3ed38998679911913ce6fcd343c30cc88b399134c7bb861de30c664df9a66359b63d6b)
(k 9 17 0xe56545ccd196a23eb5861d993121a63bc1de60cb53acc90e13e59d04e8d31ee304c92f41867084c9ee1163dc4e9e21b12ce8a9a62d660832c30c78992758e161c0bd3dd830519c2c385c9a61c28f8c599d17a192316d18e4b0ed483e97262434c7091f3e5ab2d41f4c485adb52e4304699f272afa17a3041a959c9945430472b066e80d198abe87295a5a87588f98734cc30ad34430ac38c398a768c2856a3eb5863ceb0c5afa698659913b5332e46e46c5851da3445585d14a356295bd1b1614f68b79ab5f5b93126e87587597a35623ede8fa614362d59ba2fa99831cdd18a76b521d67459d2a41d6c386a58767413eb9b462be71cd398716616a62ac231e68d8b19110f67463da310f2fa59cd18b398675833ac8b2a76830ceb17d10f314704ad10f674b561c2842f4704b5314352584b517d3c47d0eb2b429c619ba15f6a4675913b5b16ac372d59a90ed1ba2fac7b1618f5f5914cc30e3b4c885099168dc118f1916e5670dd9bd2fae4b3ab799217d33c24c55c99b3a69824469b3a72834ce5374f95d4674b5843cc7ad618f32c3b46e9a221e698df97eb3b521ba664c6b220b5b1adc861cdcace634316b5afa5cc7b5756a4061ace62d7d2b45f49d08f9674ccdd1dac882d6b99c2132664708cf3759d2a43841f43bc2fd670bf62c9d34c6886099e16230cdd05ccd36758d3e43b211f7657d2ea4e8c69672b4714608ba95ad68765732ce5d4ed2e545)))))
(br 176
(k 9 14 0xbe8649ab2f58718b5b43a45e4264cb61ce50675ab1825a8ca98f30c356c49a22fa32a122d497a1a624c24ccb0cb1ba4f832c4e86597ae498675870861afa2fa698dd43c5e432c70afa0eb32c314ef0b534cbd189375d561c30c0d599663c996a474b0ed8a2a030d0f384658c9274608c79ba1a632ce52ae0c91ca788c15b5991731c962c62cc1111196598b9ab61d61c963d8b60c39469a3e3523522d434c758b52e47285a9d23eafa0b5324192878f90c91836e595282192d8adace86a57d2f232a16ace9250c15e4c90658b5674e508f34c6a4a0864b2a1921e460af217272b5a4e8324eb0609d6bc85c9ca1ca748748d30cf1a67291e6bcd1ab26a4648b916a192bebb2196304638cf0cf395130c10654f1324d496a6c4d12f432c8a8ac98256cdd5d45e470c70dbf61c6256b31635ecaaee5e46bd890ef61c44ce1afad58bb8d5b5e1fe16b314ef61ccb1990e956c61cbe8ce9992fa166d7aeed582e5992fa35ec58e89990d39c2ceb0ebca221873fc324ef0bb9b730ed49d205c96a1d26399e1d67f8ca853b162fa749ded5860870b323a2ce83ac69cd361c1d2e79af62c3a45c84e9c21d664b3217a674e56a5795cc19562c3a57d177625ab55c1a2b9867aee1ca69813a79979192698d162c39434cbc98e304e91ee8f8df8c59911c3674ca887b32b983fc77ae661cd7b561ca5b413a638eb2e431c664b31af2ac674bb99930ce14443a4608f70cf3951f60d5d)
(br 172
(br 171
(k 8 13 0x13e638e119d34c197655732743ac3ac9d0b793a69b220ca98e12269ae613a34d8d09d04e8ad5bcc69a6c88b98c8aeecca8a28a1a64eaea13a5d45d4c296716765ceb4542d6c28bb8cb9dae68d11bf39eceadea293a3745bced22a5b4c49856f4624cd8bb88fb4663c47d9b615751770c799d4ccb7aeacc8ce866cdf9af5bd9116b2de5cd97574c10c133a6342d6c68ceb2269847d6d0c519230d9d06099e326284cb3b5990ed33a5b43b5855d4f102f4ce8c121d6f14e04797ace9a60a55bcc706bd8959cb9832c875b431a49b225f8538a10b59a63b4ad167195284cb33ce5)
(br 143
(k 8 12 0x69ae617734d8d0e918934c7ba2a6996b34d915accf0cdace6886993a1a67b83158d0c95b59928a788b996d2d66084e8a28d13dc322a29a60ceb223b4bca8a608b5b3222a17e32c688bd3dd8d0b30c131c674b68304ed644cb1a678ade1991e42e67693a2f25bc32d6b3b418eb59bac88768b599d3757330419e608bc99d17922cc3064597304a33a4644b997734c644f75741e45c8d113a3740d130cdd0cf1856bccd8cdad62f243cd13b4c10c73a47b8a08c6ad632c2e4628b597a182638a13b417a31d73344f1063cc376466c8f0bc9e63c4d134d75)
(br 185
(k 8 14 0x1411da2d6a28d786099d51433aa298e3ad970bc811a27579305cf67434ccb9e20ed3c4c767422d890f12741dace850b1260b7a0a13b59922a1b5624b683b468b7a6659d19d5e4e55bc0cf73da70c118e3941d26390f1a63ac7297a0bd13a27c63ccb1c969cc11af31e69ce5675790ea9a931c0a528dd53c4754c10ff17e27c3bda73ac0c13b468b9a0c36bd950eb19d3957943d8303445e5b9675d30ed1423aa1da50b3ad38508509dade82f2e49ca3c468cc108791644da70f1344bd0ca8deb1ea28d38e6b36638529d61d6cc996b7aea0e5664758ce8eb0878e56f4665a70ceb4eba98e1af70ccc8eb3058319d1c965d951976443046399932e3925d47259d6546f4d38de982c8ade1af1a26a59b19d65c305915e55d)
(k 9 14 0x43ca299e04fb0aba9ba1855d5bd3326091516f1da116c6876aea7881915bd9d2ea28abc8ceb1a679ca067b12275bd1ee34c5b56f1822ce31ab697918d5bce5034d791cac68635795bd151791ca3c43a43aa43dcd5e4c10c15b5751869990f19e34c2cc699ca182758bc83944f8d790f69d7930474c9131c1826993a13233c33c910992f269b1a1c94ccad9830d113a19e7b8e50b58d16f47b9a6c683a2d7ba22cc64982324cbb1edcb7a1ca34da71eeb78284a51d90cf1a6b5b1a3445dd5b16b5bd753c430665c33c748eb5e4c117934c274f70cf1a626e5e4c73941a6bb860b2e48abace97a0c69751795bc7916b0c55b5994542f2ba82b419e3cb92bc9676345bd993942ce64d6b2ea2dab79e22ea3225b56f2f2608b78c9a2a2661d63b5795d46ccd78ab04b9de33ce51af2746bcf16340e49e12b58d182bc9915146459963c14a2b4791ba16f0d79d634d792755d05e90e2b665cab0a50ab634baaf23322ac2ac5299b7256f0ef332c78645992fc63445845a96679ca2661d631c2f2cdade2de63d335d40c76456f19b5e4bb9975743aa568eaaba1864e87f9660ad5e4b78ef28404595ac9af2b3a8a608b58c8aee18a458bd08d3444cada5ac5aca11af59d8d0c8ad60fab6b322d6ba8688c90d1644322285bd70c645af5bcf1674cb))))
(br 188
(br 162
(br 122
(k 7 10 0xad1622a4708f70ad09931a42bb21c22acad2e4264d134c34e6983c95a678ec8664cf1165685c84295a6987084f95a4e98e3262de758769de5ac3b4cf0ad2da0ad2ba47b4e332b59a615227c55899344c102ac2acad16b274c134c2142d655982638214c115a67834c8d3459d)
(k 9 19 0x9d1526186bce517d3042ccf70c12ac3b4608609ca6750f33c2b433d751751ca5f8ae97531c2b43b57534469cd30ad30434e8785d4cf1863ce69b1eb58568eb0ad394638c11a61822fc33cad3a46885a88d13a344569dece8352ae8768ad665a70ed1a2ba8679820eb30433c1f4c73a4304304ef344332569c2ce90a0931ca5bc674ff19d3325ace10ab3bcc718216a0609d25bd9d2ea1d27798e6183c82cc559ca5483a4c71cacc87c9820a92b57533ca15cc664ae8c38b5b326098d0d4b9a1da31a7295a33260aea5f43bc1de55877ada33ce51b13843bc759da1915b4774e6942608608e519964d7d63c294d89752e6ea8574d11c23a2608458549b159c5095a13e0ad14eec9fe3bc24c1264d9822d4a10e533ced16f19e2ee63cef5b46c470444db13057d6ac1e65687f98f19eb685696d3bc64c63db12da15a2647798f0ef2942b4508a533d8d3942a4be81522658d2b5b1385b909d14a13a2b413e3a8930692b44e982758b5046ae6798f719e17e6982fa284c11e4ef0ab05694a3c8529d92a41742ac8d3042b4e11770c11fc9939435e5bcc71c234e608f702956f21cc78bf394146c99de68b3a6585a8e51731622e62cca50618ab274e131c67429c1af29479172264870c994a65cd79267299619d32cc105385995a1f44388f1c2599522ea2b4a11620795d4a539432cc1172678674568528cf32ce534426c468991260499525682b5b15f4067952c69b133256b3a708c134c1a6568e518232c2b4d13dc30467430c469a2698468d333cf306bccb3040f25a8a933c1264b8cf14e2fce509d1322e4548429a215a6c434ee699b31aba8f21a726cc131ced1a72ea2fc728c117315d3047299e19716a1e4c70cc95a574c10c75d4c30b51991f430c498cf0ecb62be831c4798633c2a4e1674ad1a7574d33a51f))
(br 138
(k 9 14 0x648c128c2e4bd07d31c3982051123e2f43e96a0bd47c6399630e0cb2d4cf0c994a0ad32c42ada172679821875cc569a21724c8315a95cda70930c50fa8896a195352d38559725e85a821cb92f41f41f44c8d156cab0bd1a261c9332cd33bc1465e85e82648707d17a559a67786599e7b84cc4e8b9294870ef2ac31a1725b56f2ac7f32c2f45297e31a32a1963e96d2a42a4a533c2224ccc690e1564797a0bd2e45f926d38778bd32c679a615f2943bc5bda7674bd2221de1de5bd11264655732ac34e5e8c12e46798e728304c902e48f85c926618adb2a5a8b98c969cd30a333c0b530c5f47d0b95751f0ae9721f46a4c31753524f9955ccc73a424c728498b534c1a630cb94443862d4d32f418a13e8893a2e630c1e59d32a5682fcf72fa13e998b52f4274315a91a92f55d1995b4c919509916a2f4619de1922de5e8fe0c963c9f09f1865f996758b7865bc21922e6a5b921963245983c9860fa5489966432c6194236232c32c2eeb5a66cc8b5b2633218f2ac2add16c475419651bc26c59d5bc6c466511111675875f45bc4e8214648b91324eb320cca224e9b161dad1cd1a707d6c46c4ccb9a888bb8324598a1274744c396a88b3a34e34e445d136236235ece9875dc67996ae8674629960b5675110a510a30a5a88898a2a46d634e1)
(br 114
(k 9 19 0x2f57d33ad4865b2615a61ce1069cbd1914441328581024c90e5e8cf32c7cada1db67433c559da142be9c2b7847ca91952da38443cab34c23e6997230413a2b4b6a22156428b691124c15ace9420e1352ce9a72fab998e19d2848f99e1262ac1b1265ad09d0992b59d384274284ad294216528ab5f42a5950b7a16b68cf32d9907d0559720ad59ca532a6a5ad17a1720ed1425c85297ae885e8ed14aca85eb52e681da2f4691f2d485482f4c7196348f965419615ae8a663ac744ca98e52b3a0d36ac64d9d0ab17a88879cd5b4e64c44cbd32c34c5a8999963ad8f5b5750e10b91d17d42a4cf32c7d45ca3e1725b4744beb525e86744cb52385730ab17aec8508d38658d897a445bf5b4c15742ac0ef2ac7f94219d3fcaf92619d0a714223cc9b3a3c9c24e85595a6a42de55ada888d390b1562d4bd0a51af26c26c5284e9c2598529a71c249a3e63888814a888284615cc6917263815256ae670870a3e5f85ac5b5112c41de2fcafae65b4930bf11121ce10d48d215a709732ac1b51f0b50d209321c5a9322e4bd34c0ad26c33a5990e8f8569c20b347ca50ad0b5654d48569c2b9834ca914a5b4bd33c264264bd04597ae884395a14219d2ac9d19d2646cc1b4ab2b43a2ec8568da439c20bd1561ab520ad31e248a96543bc36ada13233a2b47932a0ab1e4dfada2a4a50a50e12a4cf32d8d)
(k 9 17 0x16d17a1d23165e8cb34c34c2f4c90c697a14ab699d32ceb0679731735ac33c744d4ae66886ada713e5e98e7686885e9d67b86e4eb0ef17431c778e905298e7597a0cf3a4136658bd3ac0f2658999e60c7b72659d6b695a14631c658eb0cb11f2b56d2e462443c2f465b5667443d8f5b418e18e8f84f9963499d10f2845eba2769823160bd32c6086cce89a9674c93ac778284c13b49d0a90c5a3e5c87d0b90c511167417ccb32435a21c222779865c8d6b520face865b2a6993a06ac7d33a294ef3241f4529d65e8688778c134c75852b5663c2f8608a53fc5f9d634c7b8c796f19d64cef32c8fada0ca97a6385c87d34ce9032c8fbaa18e2683c8c1284b90cb6540b931ccb192196324c15b4ed2d57515b1756a46a4b68d48e95d4f30c71111116ac658f277832e65ada0796acb93b422c226ba996758444791d67083bc65cc93ac69ce161c1e41e4e11875f43ac810e12ac19e3e877888b0e3c8ab11f184b934c1f4b68cb33a3848f9ee1a63d417a408d33ac31ced1d236270865ccb2e63a4352754e8a4a6c4e10e947c3dc638d33d46d076b161ea3b5d1764a90f311f1733bc0b53bda92ee659921de5e8f71a72ea67431469cc48b9aea6588503e996ce8664b9444c90cb98a2e4bd3ac768674c49d61521325c9a67a828862cc70c934c196d387a98e675c90d38f531c6999d665113849d0659da0b53b4678d30bd31dbf1ee1bf674888df97a7786286296d23e798cf1d53b4b91d222217a34666ccb9ab32d6d05c86291a65ba27585dcc70c7177136999a60a36fcd1032d892f44f82f49b324eb0174b913e324c733cf53055d))))
(br 160
(k 9 16 0x1bd05c9b133c33d891b1312658d59a6a585a8b91892cedc8dcb62b78688cf1c933a19d6f5b922c47d890cb3127b86a4ab23e72452c54b3a1661deceb1269b1a0a96a46f41325eb1a2e4d31bd6242e6674d366416ad88b685e91f18ad4b1a11a59c4c97237ac485cb326585e9d2c281f454b1211f0cb2a47caded88888638529962e51f1f2c69ca2da3b46883e8ad0a1624612da24465b9a19655b7276424591394b916d11f2d4598b91732fd6d3946e9f218e3b45e8698cf394e907c95a375990e51f24e80fa768b518d3448917a10f62cb38b318b47c09f62cb397a61410e8f88798a62cb3adadc8625ab7643b4c6b325c8c69d278859cc887597a928316c68cb32ac895a0d8b7a8f8a1374294635d11ba0bd34c75831ca5374768f96f5850614871425e8c295a2e630a8f8a1374664ed0ad0cb37418e6ea3ec886387686397a678559ba1567286e9d6156698698eb63d8b7341a26f46e86e94adc8dcb2a3e42959967416f31e1a2b39e219e63cd318b0bd59ce51d631e47cdd6e44448f88fb1e59d891f2b6952ba8664cf06eb2233a644639d26651f0b90dd664cb0dc85f8d33a43959947d8b1b90f90e947dc911f6443723e4dd35ab788fb321992b450b1ab9869cb98678cb072b1a6ac99172c7b52067916548d31ab31a31eba9721526e84c89319615a5c9cadc8728f53e56d51423e634c38cb8cb0f70559ee34ccb674674f518d32e152cea3ebb8d383adab0eb2a59d06e9523959716b635736a41c26985f8619c231c728709961ca374a12643d43ac708e521434d112ea5c8244993142143ac65b3a2e6508638d31ca8f9112a5990cb0bd34c3b44c96a3442d4b90f51a21ea5c8cf1ba17a2e4c70dd3ac910ab1a91424c9ca1ca2da5e83dccf0dd34c68b3a33a5b4cb0699ba39434c72b168f952c481e4ba98e0b98f25bcc72ea5a88f98b2e669831cbd14533ce53a55d)
(br 196
(br 174
(k 9 16 0x31a1de33dab05f5bd65d570d59823dc7583057731cf51ab0c109d16a3946bcc16f4395a965c61d75077b2e47d6b30611f17209d182558609927abea3923d4d68c96bc74cd5821cb91ead7834c8f0b5345a71920b93d4cf74447c55daf0c93d5950c111f1661825099223e3d450972ab8d30f5374758698eb21c658ff2a42ace50b92d43d46599edeadec88659110a10244d316a778eb4443046e996e08779ea3521960c92f4658608c73d59b0e528432c7ab22b78c38c38cb3ac69aeece86085ca22748e1855b4e60cbea3ead83746bd110bf1de1a2d5aae1ba392e6a3eba9971ab1cd69d831972663ac6990f1d76ac52c6990f3d4285af0c71a6888d5aae1568faee08997ad58729ab4442e4c1054b567a86b5af3568f86f4c70f530467b2ebeb1606997a488488659ca4c84395721e5485e85ea9655cb507795721e699922aec88c105e8699723449116f3040c12246497a2e46596ae08cb869a4a64487b161964442a4879ea598608dd1a93943950f47d6d)
(k 9 15 0x2ceb7843a3e10e19e85aae0569a631c7cb3a33a5985999618f66ca5acec68ce91123e23e658ca9332cd9939462c658689972ceab8698ab9ca5bd1f11f11f3946583eb3a2ee62cc7872ade19e395972cd991930ef65cc785e9732ce24a4cd9d23eb7859887b4e59cc18ce8ef65d4b6f41eece8b39ca1ee658678e547c2f4b38ce9a247cd316732e63c6ad732cd8d3c41ba33a688b39ca888a58ce8c6b1eb3996326c5821d6f31a8f833d8f1ba32472aae1930cb5bd7d2965ccb345434e61cd78d16ac27476b061da34459ce50b53a58d0c717d087ae676878b1a678166c68ed156b99ca18e21e619ba5086f474dcd62cc69852de1bd494768deb0a1da30a898d16a42846a4e956dab0a5b5659d6d1830d3634879865b5952d430d8724a5287687496a18e72a2621eb58166879e234c609a2b997a1d60fe6bc32ab99912dab78274f11d64f8689fe598b593316b6343951314a5086e58d0cf56c66c644b6b72b78d78eb1a96357359ccb0c10b32f44e87d3acc90ef16a1d6609963cc16a5b47d0c927462c779ab2b65e85a823c7d6b4eb34c2f4e9059cc3304b58d137456cc886e8658fad48d58c8aceb69ca888d18e0ada1861a35b48f16d345ab1ab366ca8c696d3b417d6bc728ed2fc32c3447498634d8f1850c2b5e68d8f2da1823b58b3bd331ab2ce5ccc78b6b361bd3626add338e6bd915bd570e91ee0dd34c2b4d12a41da5aca90ed2d67498e1ba4e822c1f4a733c2da5c83e8b997a679da1cd3b4d11a67883a4bd1da2b45ac489ba1da3756d30431c5986555b32c6a4d317d17d73476b2216632c698ed5b4e547d75))
(k 8 12 0x54b1a30e34c1822e61822745aafade9922e5d90c10b512a5c869c699721727093a172748e57255d0a917219224a6a49d3ac574d109d3bc728e91baba831e2a45c8c934c30cef0c33ad15061b3a14a6086283e9921e65ac9d34c304ef1d21926eaea35219618e32c63cab2656d39462cbf19616669ada1a67a87a8eb2a42ac599ca2ee62c644ce93a62c4e98e1666984e9860b3254bf2a4e109d0c72a45acad848956698709d61a6274c12e4316638bf0b91c2599d221e2cc3d40da7aa1e3cca90a90e1274c709d0b31f4429d60f537423ceb304c957599)))))))
(br 160
(br 162
(br 101
(k 9 17 0x3656f16f64d5930e39223e28434c5c8a964d995d423e5c8b51752a46cae20ff0f53bc394d488b6bd970ff1711a9655af2ead5833accb2ec78caade2de0f165cc396f3fc5bcd4b1e0fe19eb79165981cacbba66bdcd664d48acb2a31ec8839559362b78b79995d41c22b26c8ef65d9d05d5c1664d78ba972364ce9a9634a15cc2eec9854b1e19e2e67f84fb1e59845969063cd9725930d51da395a947d6d05bce533233261dd969cb58b999730e2b20cf6acc69da31ac799969c634b7ad6356634568cc9da50c020a91c2508ec9a2ce863ccbada67467411ace90a0da4c9a20f20d11e4853b4264e56a42d661ce53322a435e688a106899931ced15214272c02ba83659d14a7641ca76aeaea87a85b4790e11ca5b46d0e11ca549992d21ab23e6e5bd764ad054b1a4c81a2de9cd0d31a2b69e22da6c8569ab1b263ceb063cab19e5696d39415ade9ea0c76645a8e5079724789dae28548799a23ac2b4558cf2da728f50e50f223e63cd118f664ed5d40ad11a788f5344364e10b59c23c4a9675935e41ad63cad2e23b46d43fd872e26440344ff3c5c51bd6d4ca95abc837a789995e4ed06bdbd0f13b5793526558f16f2f2acb261ab64c5e59b193644c7ada32663c3fd995ac5a43266bcc7aee999871931591fe63d6930e5b5970294509b22b5991e21c23c4a91590d330e788f7345790789a25b45e4a91cf2eeccb56ce8758cc8ee9da31eb69720dd664729521a26d47fad21a60cf2b4e51c11a22a463d6d3c4326789993b5795d567)
(br 122
(k 8 12 0x5c8ae878956688ba95d16615d3bcb7ad633a5e43556d0b95d58f08f8b891e5b4b92b45d41c424cb593231e1793e4935d56d05ad692ac4c8bc96924cad0995742f230e7799724c65c43d795ac8f8ad47dbf1c365d690d99f2bc9931691f2bab1ece96a6980f2ba99d5e419d16ac795633a519ee2f27887b8b916b2ccd906a8b495a5e56b0b312ac782044a95a5c8b58930bc8f22e4ad095674ae96a6999e15a0913445a8b11ba2b45742c45935a4ead231610f62d6b2ea64c6b4cc95a0cf2b42b4ed33210a6899d5e47916d09f274d90930ba3b433cad2e4c7)
(br 108
(k 8 13 0x634ca863d8d5b431c4f8eb1a62fc5746e86eb6a2ce64d6d0f7644cf0d33227fada2856f09d27cc709b2d45e4c318b1425f932e2859d692e236abcbb218e2fc812d26545483e8a55c51d31a3226e850aba748c695d0b319163d6d3540bc93a7f87f94a13a2949f31c1972f2634c9926c79a60a55e412a708c79791f45296a6785083fca119e3e57923e01f4a9664a116d3e58f30c2ba1f4cf0acaf21aab9a3e1a60fa61823cc313e4e8cf63c52d6d2cc564b48c3868b16b38664a10a123c61d131a2bc8345591d91a27faee1feb68c69670a15e430d7732661d6b2fd9d)
(br 143
(k 9 13 0x294f72cc64cf30f328c55816a7b8e52fce10a337416a2745597e6a82a4344ed43cc30e90e51d216d394ad33a5d4a90ed28c2ea728e116d3b42a44995a568795d4e51e611b1ca56872aea76af21da5c849ad25a85e4769161b122c6aada0c69ab234a96747285b47d5d4f133c32a2f2ce98d362b985098d0cf62cc8aea294a33442d4cf1c2bc8859796445e56964c0e9645751915c43b43b57305fb2652af23265e452ada2162741cabc84e9d2bab16d38cd8ba9fe2f23221a2bcab2d385e4ff64d6f05e57316d6ad9d0ed66cd9af21d2ce9990e91a2c8aea0bf42c42c9364c29485b16b38688e11ba2de1bab493a1861865e5a719d2cdab0e10853b5991ca31a38a5b4ceaf21d23b5712d28d83946e8ed5ccb3872ade1cab69696c45e420c2cc498a36bd712de5a59365cc70ab0d8b16045b1a665c565c75d7516764c2f2c58bcae21a2ba8bc9b31a2b9b4e4983dcab1c2162384931792dadf8385692da5d4cf0e50cc95a678569563a46e8b488f3858b0b51c26187296d3558f0bb98f5a4644b385cce16759931a322b78c6af217934575564d3)
(k 9 17 0x21e618eb384728dd00932b4a95e4b399139415a7299d2d4cc8bc9ee0bcb9a59cc89ca3dd7533c1796ac3a43a4711c55e5970e92f22b5a70b9152688a51726387896615d2cce515a1da2b4b56bccf1ab3161ca31663b5e23a3327699d5e46a4638e51f22e235587634bf0c69d262c34ee7af21a9394758c76bc75cd3b0e778ca98717559c31ad79872cc35e67854b3a2ce68af236216a0ea63a3618e518c365cff0518ce9971d22b4c69a6778688749522e4234ba96a2ce5699e23a1cf5a59d31a32eb69aac7814a7b8b7979394bf1ba0dd2443e4b51521752ac5986f5792b4e533c758ae833d5d1ca3bd972de0ff274b5b1a1ca16b634e92b45d466559374c7022c3c95a5746e98e2741c2638ed2a4c32840a13847c99e3a45983fcb317e19d18b5b48b31a1daba99e7881125a8509726784e97e31e599ee1667582b5590b48e7acecb874b1a31a2b57963c65c3a58f0b119e2ad793bc33c6b50b2fc5d474863ccf2cc5d5795bcd309f0cb99e6344e89f79c13ad3868aeab78c696f19131a664ff0ff1d2cb9660e15bc22cdd1a68582a4d117e6347796f0ed27413e459672b42b59d5e4c721573)))))
(br 174
(br 136
(k 8 14 0x19d0b5152c8869b0a1a62e5970674c896131c9d0b30b317ecc84f8f22d6674b093a6c83fcb317e32c2fcab394564bd172156549a60b962cb598e5bc54b224e80f55a4ab34cb50cb39460cb79d62fb7e0dd274698e516a2a45c8354bf16a2e4598c293e09d16a798b309d3ad9d3642e45484f8d5365891d4122264dd09d05cade7a9a60d33d4b50b93a421c559522be3126156f316332c39d61872cc658bd156729160548b52acd306fd8b33a3166fcb790e6997a1a65f86757730e5985585c9ea3b42acbd13e6386c9d616f3bc6a84e9b23b4c343c2e43b4cb0c71ea6a8639ba16630a65865ccb2ac56591394a1)
(k 9 16 0xb53a44e98e1523a4d30b51521aa5c9ee196758af867b561522e51f3942fc678b899d30a508b896d32edf90f364384b7870c69b7e678c6a1e1a93bc69b7e2d25a8f7634cf0cf3643a50f674b797a0d318e778cf0cf5bccb0c70d934c19965cd319731cef0559a734d0f19133261431da95bcf51975cc396c297731615631c3e6678c35cd9704e9b217e7b90f0e931c2e6678bf19672b4e8fad62c613abb848b060ef245972d237e5dcd39af0df8bb942ce99e33a5acbb96d0ceb06c2a1e1a7644c4ade6c8cb86cb3a5dc675af1915bccb1831b232e64434eca8e96a4baade33a5f8cb8e52de7782858333a1ca365976bd730b30508509866c8cf3cc186332599b26a87b9ba2da322b786cae609d3cc61495156bb9a60b934ce904f93a63a3eac8384eb0352d696ac699724c2e4314b316a6584c83c95232e6ac9d01e5a96ac6e8126cba36352d59752cc1e4b58ceb2e4e8baadeb998e0cb8638cf214b31d6d49ca16a16b37428d970e5344274729aa0a3274e931d1f0c588b18b275692ea0e1275893d40f53a2ce9612dec38e51910bf316ce93a18e2fc5bcb58ccb163384e9776ac62cc68f23943ac314cb61dbf0ce946b19b27f81744f92208f0e911ed48b1ad6639522b275833a142c49226796a3945641cad48eb2a42a4c585498a638d89720d5b523524e98e74ae619902445c952d496a678624911d12a42450b04d9d24e84e9726385c8bf3951f1891d609113a5c98e7a85c8c491f394758b532ced))
(br 186
(br 114
(k 8 16 0x18518d244878b533c1162ad8d1d614a6386785c98eb38f90ab05594a6381565698e15a67966508d68eb0cf15f34d8d0b90fa6385f8b91a27696d24d730ed2da374688d510f1de354142ac97e2a4ab0a916a0ab5b46e96269a221a72b4588f252856942bc8e931c5e467859ada5a8d98c59da5c8dd0cf05698e5981f4c7166499a218e6a8f709318e1fc2b4b31da5f824c4885499e6446934d1f0a11d635a5ac0ba3490b07d24c5bc87956de85496a1a75e55934c2f25584d8ab1a47486258b2e4c70a717e2ccf718f2b216626c6f0b32947b87f09b3b4cf2f419e1a231a5095616d184a516d1425e83e83b47d15a5296d1e5790a131a2da5981e4a517a2de3b4c694231ac78cf5e5590a531a35a294b597a2de17a99850b1a558499af1420fe559da18f2ad6d2e42acb68bd0bd24c634cf2a4cb)
(br 120
(k 9 15 0xd135605a9aa618778bf34cad0d12da3e86986a9864e831ad996b2c4558e916d3545a4c696d3446790a06ac7d0b39a2bcb7a0fa2a45bd6733a5e595179564ad0bcb3a64cb38458bc9fe1feb3b561feb78c69790a96758f5b428c29c0f27fb5610e499591ad5bceb1693549d32c13ad596f0a513a34c67af207932c5c8c518e34cad3d462c428ac98a16d5e407d755792e41f599185564cb19908537ac68cb344ed0b31961d26386c4ab0ad35ab483c98e634d30bc8b96b4cf06985598e2ce658a52b4d10498a331c674ab0bf091344564c51722d4cf0b91895b4ac99676a3e1da33a31ebc8e96b432d130e92945e46bc12643b1ed68a51da14a3555905e5b931e5c85f98f5a431ec69792deac9a219e19ec796f5ad930a90d134eb58d319654b1a0a72863558d564d58ac9895bc50c33cc5952bc8678d5ae227cc597209f33c639d245833cd996b5a419ebc8778cf1aaceab20ef344b90294a333c639d2878d998f1d20d11a633c875e4b78ed59cbd)
(k 9 19 0x35e5599d1ee23e7483dccb3742f210e5e8c7a66659d623e23ebb90f09333aaf86758d2f2c78ce9ee1bd24c858c79eec387b95669818628c8f85295676823ced3cccf16724c518ab5e45e57333a2147783b4a54443b42cd113cc3cccb3442da778b788886adbd34e7791e5e87983e9566883bc6cc3bd6b23cbd3e4d30c68c29da5c88f8d3474ca8a53a41a647c65ad618e688a5374049b1e5e9a634405c97a699de14221cdd5ac374a53dc2227483fc1deb69265298a11111363ccb2f4698659ba7595219d63c528c71fe2c6b581c130a638f2bc85cc5b58f0c73d58906b47912414ad6b922f42e4a95e4cf3b42ac658428b49ea32cf31ee6885e96d18e3cc33c47cab169172659ee6a80be3fc77af23c9891692de3bc890c32e444ca93ac1de2f4930bd21c3d4cf1860f26a823cef1aa17a61b0e79c0f92d22448f1a22da3c9ea1432f2f38c69ee1a2b79de5588f8cb0ef0bc9dec39265c41e42d2558d124c7c9eae2824c559de19e43cb797a1560ef61c5597ac785e4ef5cc17a99867af25bc5a4ab3d56b04093a1892ac5497a888224bd08704797a4995f13310f5e4ab3d421c559ee0f524c1ea6749305497abcb4e5dc1ee498a763c1262a4bd21c559de2f28fb666982b4d30b91da638bd1ad17a3e8a53a4b5)))
(br 180
(br 182
(k 8 16 0x856b4584b915a156674d50244d52ac56b0a33a1bd34cb18f763c624ceb5a08533c59d891aa31a6f4c98e499d6255965cbd18f1bd2ac3dcde8b93d46f47b97a32668ca599632ece9a22e61e237a4797a2e46f4f102f45d12677956698d11d6042956699ba0d13c4314ef32d8f031aa5996688dd1d67f81965e83bcab344d3444a918d2f22cc3fcc7ac62c62c6c6b921966985c8a91f27245eb7a2ee58c58d9737a6fc7f1610bd6246a9ee10a32e8d9631ee32e6fcc598f6f41fec58468bd1eedf8d56359d36434caf91335a3441972acf50ab3c4156699ad3bc35433c33cf91861f26a8bd6743dc1decb8f934cab1840cf1aa8d86a4ef34cab0f764c62c8fac2f3b1e0f11d663ccb08b33a2a4688eb19d3551b0d13d46e465d9d31eb182c6678bf64cd93fcb5)
(br 198
(k 9 15 0x18e1a661cef0ef3dc6781d254a3a1de5ac65cf7244930cf0d50d53bc748dd614614474deb3a698678ef1a6087172698cf3dd611d6c78cb8674f713ac2ab20c71a63dcbf19e5ac3aec39af3bcb78779bd3bc748e133a698558d31267b8698f117a35219d2d5bd19d352789266784f9d6c7865c46ccf24cff5cc344348b0a3a0eb61465cb5a4a5c8568a938411644cf116a1e43fca90cf1a93bc70ad615a27559314314344274e1674384ad0eb4943767f8d9b26326ac8b7ad61d63dc698d51c2c7b0a1a9366c796b15f13e3fd875841d6c796f09293a7fae65999610f19d2d41725a95a11643c43cc71964e82b4c299d63cd33840ab5acc78bf384156c79a632cf70c705e98e4e8564e134ce90c789d3dc274c73743cc2f4f71562c2658c71bf0b924cac9a638a10ace84585c96a12a564b597a17a48a366646999e78a3e1d21d20ef1a4d32a42746e9d61225aa221c263c172bcaee0d56151d0b91c2ed8c29af36a30acbab20ff5e56317965458c65cd362c1eece83dd8f654de830cd52c217e499c218f355593e4112678eb0bf19e7087593e185274bc9631951c2b098687831e4f97237a24ccb9866543ad1d494d9)
(br 142
(k 7 12 0x1d25e43327584e9970a95e4d30952d58f0cb98e7f87f892b1e6c83d4dcaf232eb98495793266cb66ca8548549a60a959cd909f32c5e8cf58ccc9662ce619b216a1566a9ee1ea6381c22f58b1aac783c8a93bcd365c2a43859905a9525e827c813321025e9b2bcb3a0e10d347c5acc797ade8204a91d24941ea489bd354d90f30d338424ce90d33543547498e1c25cc7a9d61871976cd2509f3a4d927585)
(k 9 18 0xd31aa4e85e95234463cd90f31ea05ccef0d563cb513a6984e98e16a16a688c50549964e9e231e1864e9b2cb86c8cc8f90d92f49d18f2d62041e66c86c9e217a24ceb2742f48d2a5796743542d41565a9a67a8698b538416b5cce123e444a91591727883ac698d51892758f1b33643dc699b318f3648f0ab366055b1e4e8b51726a82e5b33659719731e32ed9ab21b28886a8cb9a6364b78478b361d6b2f411a33c488eb1672e47496a19e3648886d0d91ea5a8584b51b24897a19631e8f9730cbb12156569ea06fccb63cb9b6675863ccb0cb1ee34cf523e708ca8c7b666c86ccd93a49d6b41225e81a412a538bd36418acb92246baa195364754bd1c2548788409520d91025e8365970e15e4a9235bd06c94e1aa1a61fe698f76cc8fbba30ee9b2a32adf88f9221bf34c6587c9b27a88f9c24686a8699ea6f41021b26a91a1b27fb2a23e70b2e5a8654d90498b3364698c76fc2fccb0698bf6fc618c71af37e658e947c4cc3dc75b1ee983fcd90599b27a8c7873c8f3d4d31d2cb83d4c70558a731c07b31dbf2cc61a3e1fe14e8f9967087f863cbd34c34cc506cc7c9267a83b2df9263fd9536418eca9d221e57ccb88056163cb58549fe23e749c2bc93a37a32a3d4dea6631e1a68f8e12741ea5a8748f51bf3846fdbd27579032cb529c274789eacb95ace8b58f68d363c28c698cb18642c32c4fb1e3d4d906192a0ff59c21c7fa3e31e65d9d2a5bd0ff0349591feb39961963842ac6198e17e7ba3e3649d37585))))
(br 120
(br 198
(br 143
(k 8 14 0x173675790f75845696616624c7994e1ee518ab3443dc6fc5f93e3ccd90a50bd14a27c8b0b69261162cca517a728ab31c18e598b597e6a8b9855af2172156c7ac208b295710c2b1e16a7f8e55b46ecb6ad604a96b22ca50b924cbd04a8bbb324688d97aac8c295933233abc8b8b122e4ed33c5842b579079116b68a90d52742244c8690d50f72c22b4d1564871592c223639445ada2b25ac70d9b35664d7926c39471455af22da2f2c4ae217963c63d6b584b932c654b6848b6613624c678b963c1725dc4db2e172bc96f564d3)
(k 9 17 0xcf18f35e5c9bd0deb2e18e52baa0c5584bcb2a3726256d1891892cc2cd99063b32c58599721726285c85a99ebca4a0a31fecb8c2b0e2f23a4a19bd16b33a3a58563c1b44498557c21c778d530ad7b52161382675990a53a42946f4b95e43445c9796a46e46a58f5b4851791d21892f2b88c2979584afb66312768b583dd7730a32eb68d317e37a67b7e43d6b0ef58d5904c90e354b8b1204393268af21bf21e3bd6b2a4236ac9d2ce80e957db322c5e4ed15f1dad496b5cc12e1164398610e7b8548e90b32363ddbf0ed28c1843485a92a28c8733c2ded38bc9ee33a679a61bd286698e918a0ab30e518d3344ef06993212a1a6124de95612a2ad85564d563cbd06156109f07f2346796b1da929721937146258f1b917131e54a4ab68c98c4b1eac8348929a90a95e56d05d0791529297209f64c63c8b564c503cab216d18a3c89917137e63ca95e59d16d19e19e3f80f2b6b1e4f85486916315f6acb9ada61c27422c4391a5c9fe1873fc5cccf5ac6bc674628b917a6796f09f0d78d22e45599ec7ab2599961fe0bd564b69362c25c8312bc87fac2fe8bc9613145c47f96f0b894ad5b0a1feb68294cf35e0d12344e8953fd9d067b3a19ec28b093e3826756d63d93067ad60da1864e94a1bf1aa4eb1e9285e8274b327c63c25cc78ce11a3c8b697927c2c22999d1593549d30c30c4997e2c62f4c7058c6708d1e4c307926ccf43cd9))
(k 8 16 0xad66410a5683e8d3172deaf2365ad0cc8cc9b2bcb3a1ca06993a0d5274d90b3ab25accb675990cb0ed665ab0bd1a90ad354679263fc60d5909d65c52b32ce8658cf3b54b0d9032c65cd9275991972d463ccc9797559d0cb3b5870cb0e91ca734b597a33276ade0cb394698ce9b21990cb5649d0d92f4d50b9199564ad0cf0cf2f46a88f9a60d26585e87f95a5c85eab2a586985c8d35e432ce51253643d4d561c1725685c9da1da1da5c97a3656f6f58508f98e31e1728f9962b26a8d90c4b561dac183b5a75e41967fb2e06cb92c4b1e0ff70c63d0f6756306e4bc9566246cb1e1c9624ff06c9a219e5e8ad56438ad49592f2624ed0ab3556f031d0f1970a91ca52b26e288f9c911f196bc9da2f2674ff0bd5654b0ff06aa3e3926cb2618958ced1bf35630a47c7f9830cf65c930cb3b54b0d91893b56f6c56d))
(br 114
(k 9 18 0x1ba2f46585e85f9ba6accb9ad61c5ac2acdd10b6f431255b5ab781425cb12768b7854a22156444dd23e14a6c8564ab0a5172564ad32c5e4156658cf18eb9848a3e196889dacc85e8cb0ff222b1858cb9196768ab1111893b56f5b4332b38c7ade2e60bd6f4d6b62c396d6546240a113a34b7a794284e10ed2e4650a517209d152de8fa9722958903499e74852a22e68c99951721a22c447c21cbd2a45c8d96241932946917a365110a53a5b50d318e32c14222ccb18e3e4a50cb3120a133c6597305494243d891a46fcc98f93125281e4308d2665116f41a633d1f08b32c509c21f20c2664a50f95cd952b438abc8d3b1e14a0d3b72598e9055996bcb1e1fe8f8bc9da0872ad111111dad4ade1af0f96c43fda970c6c5ad5cc2f2664d496632c31c6c8d99962f2559876e414acc9791996f4d4a2230eb98254794ab34c3b45599e15665b1eb5b0a0bd3741a95ad430284ab5ad850cf0d32f456af2c786785598535e50856af20678a11dec4af2c79961792ac2ac30a558ad5e4c702acad31cb3055af2698438ab18516b0795e4ab2845999688ab20cf1fc3645f85a8bf47c950c719e5e87586149334c5cc7f97ec3863cbd1af5ccab06c8e1614598bd16b47ccb1723645e8d52cc538d307f23e658bf0cb61c63cab0c71562f22accb194156c78d90b58fe8fb0a1732fcc7849a3e4a93a3163645e85e8a53a4659bab0816aa18c4af2c78a50c59792ac638698ab2cd1118b5cc0c76fd790df8da354b30888d2c59b219133c2e4d30bd31c2d4638a618e3fa3e1a223e5e42ad112e6639da2f216b47c528dc98f5e5c91da0795e4dc9730871de33d8f2accb5b58d)
(br 198
(k 9 19 0x4f98e0b9564cf0b30c7972499ee1362e4f30c717e23e374cb3fc17e548b097213e599c233a172b08ce9951a26457717aac85e9615adbf2de04991a68824c52952298bd5e431c5e85c8fb9af6fd611b337ab584aadec28b085e9616d41522f468b6a13e1ee528e13143ac9b5e4564950dead60a51c2d9af2c28da30a5bcb58b79852d64a9aa0f747c1116fd796ac1eee4b1e0f76fd9d1aab68b682fcd35acb19af62c35e4987985c99e4682fc67ad63acbd03ddc533ca50f70cb19e5293e12632e4f8a53fd7164c66425571095374e08de8dd17704a9feb5b321fe5ad71031dd111ab894ace811a749897942340ba2351d2a59d13a1322a4c55e423e1fd5914a2542f27f87f93a63c5dd591bf19e63d6b09516631ca56743844cb621fe63cac86749d30e2556b095234d507914a17ec382fd872e42555913a74b0a5085b58f0b9b1e5b49f2de2227984f95f2d611e6144fb1e70a4a17a0b593a09f2758f0bf58cc338412658ce133c13a152274933841527099e6980a72344e9724f8d309d14a598598bc98727c6997a0538dabc8a90a55c431e24cb793a5983d97a619d68782444d9a62cc23e798bf05e8b5166b68b68d2384cf5ac61427470af237a11e70ad65c41b4b18b19aa152b8ada618274c304e8d21bf5ace11225f8bc8bd33c33ab5859b2eb6823cd304e91e5b4c306d17a67b1e49830c6158f2da6a812a6185e966c7ac21a61ba17e197174a1274c30618e1274b30a133c26c6a97aceab20b690f23ece8b691e24a4e8bc8a126432236971584c3294f9)
(k 7 15 0x43c5f8235bd04286294a92b5a6fcc98294853aab89594741c531e8eaf2ca8564709863145f8ff1423e48794e34c5484984f922294709662ce3544f8f31c2638bb96b30e384c31592fc9d052996132638cf09913e5f83e49d142619ba059959354708810a13745489994a17e052af2b398646b3ade85bc7f16f32ec38c3b7a0920fe17ec3a4a3549d1d532659d9d47585))))))))
(br 162
(br 188
(br 206
(br 112
(k 8 16 0x33cf9474b51421a6126549991a2134990c702691532c2cc23e59bb223c5398e4c8479864e8548a70a334423c689a61952a44c9961a65985096b2b22d64c8930d93fcbf16b30c8d1692d63e4cd0d11f26645585993a1524694a05993a2d4e5053996528a717e2cc214cf2d44c8a51861664e9f21320cd2943e4208599024eba20f92757d6641b22d46046c93a7c8335d1664a12ba05f9f261c72b726046059505999a19acab2216719a1a996372508b49915f411ade98d0cf70cc08508ab050b32618284cf11e598cb63c2cc659fe3aa19accafa06a0c72cc6588252ba2548ba1521664e8b5186574e9063c698ba1d619e63cd30d332c93075067926348cc9691757d0ec9bd236f4ad65482fca919e10b19933ca934c2a4cd204126658204d31420a596a6792614e6595229432c993941d419524ca919a34c690d32144c959344ad)
(br 104
(k 8 20 0x1f25ab36b28598b59e61b2564cf15219e2ccf90e996b2cc9917e2d65586c9860b330c5f8c319633d1f0695946c9fe5ac49867a2622627c59ab22ee47c799561667c982468608990991af2eee89fe5940c13948d5655d0ac86c8693048d1323e4a50ab1520ef1a46c94a13e15227cc114a7f8559f214a09f2142aca53055904f91a18e528ab204cd00fa499a631c668cb3bc4c86387f91a2d4668a53cd1d0698c783f9fe6086999a3481a4e89fe2e6b58811e40cb2ac2ac598cb33c69394394699320c12355904d0f212654854ba2132ca84f9020c32344cab27881c8870cf654f70cb12619e32c698c315615234c931a41e5593bcad)
(br 114
(k 8 14 0xb33b230423e5ccb31364c88f95a15a5098e1426c8c10932fc2ee4381e48734e14e85a3e0fa1025a9de10e5f996528498d9182334f906082850f264c709b1de6984385ad6f69c3a6ffaee18e21c61d770c39931f4ef7bc5ddcf0871ded78778bb8ef21d8f0295af4ccbf32cab15d1422942841965486094a196304a122c538548d91f25a91a14e284cd07912632c0f24396a294ad06394a2cc5a8528468811366595214e6c8a10a5152284ad0e69737a465c23cad0d23623c8d96e4acb7a1522d4f91f4cf)
(k 9 15 0x11a664ae9821827c82a48512609948411a5595211a2a44e87d3e4f507d04791a2de47c779567a83e4569ea67852c569ea7990215a2acad3d4ae855ad67a8c32742ccf70619527783d424c9b274f903e49b1867791a609a61a624224c099234186265592752132c14e7f86989924c5295206191aac893574c13ac022c6991a568a132d2109311a1a613e07915cff18624cad32ca902cc8d1825499e788cc85a9f217e1a61325698619e60830c39126204274498619a64c98e54824cc707d30c2a4cf2b2ae9d20c129c0ba3488121c0f23055918f20432c27cc10c3152304a13fceb0c133c2ac408c793e7b84e8ab0f215a08f664d32040e434c812d6549e63c43042841e4cb0508d20f2658ba326b5952079145990a9204ef05aaae59414e0812ac8f0b533cd33d4f9040b320c3196779523e4a53345ac2fcff09b024cb533c2b2a593e5986989913a304c7067936166638c38339364f8ae9d2618678ff09913a234c32fc16a2146087d0cc174cd0bf19b33cf929c52b7e18e2ba3e4c10ae9d23e4c319319331c7c84299a53830c6786093e90846aba19e408a50cf31e549962e652cc38c397363cb314c34c3a44d98e23e33ccb0e915237e4d98614a081126295bf52c6694e2d6204498cf2fc13a6185499e126539f2ab8cc89d0991862048d0812b218232cff19e08d18e4c95930d2115911aae81f4cf04793a619f204fb32408274c33e4a9284d9))))
(br 116
(k 9 15 0x24c8f61cef0ae9263b49f05f48b46d1f2d42d42aebea360b55ccc08be94a7597e12630cb338413e13a474ff0ef13e15a32e6c4b5afa7fae6508878769de3fc2ce7695d6041f4878be9fe44daf0b99ab3bc1f4ff65c930589de35665cb79863025acbf1bf27d5704593e13e69c27c7b3b413e5493220ced2fa5741e4a31a723c2fa70b2e1463e926197264499360791ab69c26cc116746c2a57507d03cafa56ae62382d51b0be8ed2d48b15d13e2b5713b46ad7d1e41fe3c8ed23654827ced15a609060b56bc3b56725cc347cc70639591caae82844f98e2fa548b11f4394a508b022c855647f97d574c104f847d9b1065ccc730c7295a10a20c498c891e09b2e426cad31c0c31941d4b910a062529824585bc569825180b64d89331c214c106195a1f4a12a4ed33c0ef17ee68cf4745695d0c790e69c2e465cad0b51f4ef0a933c5acbf11d0e50cf2a4ad2966642b2cbb9a5758124c2a422d730b116f16a2fc9905ddab5bcc319133c63cdf99735e32e23dab19737e6bc274e1664935f41624387096a17e0f9274b515a4985485f9992b4728f926467856986c68275910932d55d55c5646789d0e118649831e56858b32458459522b263cc34742a430559186ae870856986162c885744d1691e61bc4995a1f4b55f51f34c0ac8fa678ff57419e3e93e2943fc3ebba2741f42cc990ae9711f4c3474d9)
(br 186
(k 9 16 0x1570a51562d62c4d33947a8294e51626585a81b46bd2103cb82409d665860881058b7a9099934c069294713946f41a464dbd744745650439caca843d8f31aac9a20eb27c344b598d30c10e26ce51e6679525680a96acdd9a36458f0a50e2c02c7b4e1a61fe658e2a3e16b69d811b70e56ec79ce8b6ac7b361e216a19655855962294e519131e196729822ce394c596b31e5481527a9a6394f96e56d0cb07cb1e69816b2d4930594b524cd115a699de3ad1d0759fe2da5487fb323945b48111f1652ae47ddd1521a47c88133c0ba6995630d8f0b29d6394ff23c2047c8e556420467a2613e47434c65869956c78cc9e613e5ccc78589ea654b29fe1820ad182659562ae3bc9f564d10d88594cf16534c61b36c78c78e51520d33d4f96e4ab81427b8f3196042bce679a630d8f1fe34e77ae6b58678548f332c196548ef1d166414edc96d142728f2296152395b90c36ac196728d147c1d6348c68f21de54ae6638204728f26646895a5299a063c793ac1a4c105f8d2216408ab394395d50b1102cc99613e14a2d65899614a5f84095611f2cae099930ccd0c11cd31a3c8811d10813a235e58926594559ca1a72c4b29d16643d4b5952152ca98e33219a31c66c18e2fc56ba2b98568c76bca59522261cad79823482b4e51732ae63c5cddd2a4395650ad654cc902678368569ca152668d7982102428c086f4e696d2a4568d21527aba20e56f46bc548e519ae2962182214c08d7a3e09330d8f0a93d4182348b132ddd05c88795ad78ab162326deaca0a931c3945495aca9a2182172294e53361a215631ce51f4705cd0d1193704ad564ed)
(br 236
(br 86
(k 9 16 0x7447096b087ad6dc8dcb2a326372b5bd20f70f1294d10ef1a26983dca533c33c32c638cf294e50ef0e543d6b71416a708e50e533c60434995344ff047cf7344344d30cb394394e15641963fc499d63fcb59d5045b72c99962848f9e203c8812acd33d43d44081b4c11527799e14a10e1525399e564349ca1ca1025386587f97e29c3fccf0bf1a65a8dcad65485486990f5acc32b204090a1742a51f6ccb59592e4e10b9035667ace658d39970e5654c3aca326384728d7aceab867a1e348ca9570ef5cc2a4e11591de385652143840d26794a0d27f95947cd16f434c34cb58b5069926549c20619a6688a13bc24ceb4743d46648f8ef2ac3c4c302fdaf3ac284ef32c3fc126619a61a67a9520f208a1b4c10ef2a4cf0a515605490e5a99e594e50991021863ac23e499a61fe34ccb0d333ca905f8c31a6548409712e4b50bf1722d423cd30b533ce53857d01721423cae26088133c47c46c618284c128c8799e1c23ac6197e5481d63c9023c46083ac790813c460ae265864c5f442b62274cc8f120447c3c8852a4c7033c930cf47c47ccb30442867a1e14630ca903898219630c79152214c734424c778970549c2126528830cb26ccf14e3ac1263497e10b264c70a10ef32cab394ed)
(k 9 16 0x4286c8ff2641993849d1990ff6acab91a199356f49592158d0d95742ae5c8b55f42d4429da0d33447891a11a7285097d1965a89d14a388b90f10b5b32708798f1344344ed2641a2788698b51a27c8ed0b9384851e92ba171132394ed6c42d57d3721e91ca768aeafac8835e69ccf2d65f5e9664c17343445487557318b55c345813042d45483845f8d30f71a62a4d12148d0d13658d0d90d316b364708e23049d0d11b28eb6a0d90f9274710678f93642844e8b595215219e8e94e7082a45f91a6890a09d1c42857d3940a13947110a7686642fd1d09d5f4e10f334478831cb91967284e8274bf474ae9b214a2ac5c84e97e769320558d13b4be8284ab3946c97e1d634d0f0164773b4508e51b27f81721e4a10659ca348853b46c81a4ed1975655d33cc11941a633c6bcd10d33e44c86790f5ac32cff634152638cf3b413e31ced0768da498214322349425c4ed33c264ae93a60847c47cb534c21e698cf0cf2e2196cc8a93b4c15f4f5))
(br 226
(br 86
(k 9 17 0x47cab8368c696d3947699630c47c30cbf11f3941b4f534c394d10788f334c204678c117331c26ced0cf1026990a1d630c304cf1713b4a11af08733cd11c10cf204909ea0fe27c5cd7110e2394b3fc6983e8c30b55c4ef1bd0b391a704f12da3348119e06394ae08cc86ad93332de8c15c4ed07f19e27c7f8c99de689960992cc678ab0bb90e1fc6781c94219a284ef32c32c1066599eab9ca3c86789097d0c333c15633ca70ef30c3cc7aa42699821d655c658f71ea0cb1e4609de09f3ac1e4609de36875a421714cc813340f2698b596d30459cf709f2ae11ec7869a3e668334cb2e619aab9de68819ef085cccf6c4c08fa2e617333c779262ac699a216634c990438cf3441de5589319e6047d11f264cb39446c196d78c330431c688c10cb33c5f9ca0cf1a23c8659ca274813b4690344a516b3343bc1de349a28e869860ae22057d0cf196182b89dae08484f108134c3c4d10d31a242834d211a25a8116a588f9a24847a5996f4c12347280ef304cf19ab89210c105a99ea59a612610e24cab077996529ca08f55c66ccb3456d2e432c27c63d9719a13e0a75c4c3132284ff0c124ceb0990ef23e618789266984288f0d318232cef33c23e678a112634c659ca08d8d210a798a111b24c234499860f22849b33ced03bc6f1a4498728c31e61c824c3cc4999e349da1da24c99344a9)
(br 66
(k 8 15 0x931b213e1726c8548458a93c4cf17e126548b5b325c87c9b21713d424cb59f25a9a65758d07a8ef0d90b93c4cf16b3cc3c46c94a2e63d46c9f25748d3443647d0f91822c42b2609d613e5747c9b24e8294798ae8a91f47c9b23ac64c0ef5ccb93e40d91f4499f25a9a68e8c781e28f8ef0a932ec79561265ac409626982e27a9a60b88fa549e2678798d32260f144d9b3440cb166c793e19b59cc994b29431e6e59b3221a64094b33c33cc8ae26cada23a22c654c6993564898ac8ac99ecb85a4cc96d20465d210d31de3dcf963c27c589593441a63bcb111b3322e6698f733c1a67a956b587c87587c9deda865ada0f75b4d9294cd00a7344691712a4c133c1366797e0f23043049b1af1571af5ccf31af28cd131c1e41e4c717e2ac3043c99e6684589f063d991e4810995743bc67ae20f22c4d1171132132608b218218229c4b8a33447583049f3346932ced)
(br 56
(k 8 12 0xa519e19e5a86797d0cf3b4c10c116a6986c5731ee3942d5573345cc5884989f55cd10eb0ff334574ef1a219a788688c13b4294e532c2ba4e834c75afa66830cd94742c4793347287299e349713044c9da30e304de95d23a688728cd0ae9963b44798218e3042a47299a3c417e6584c8da5c4ed28463c1f223ae6604d17346504e8f909d394364d10b523e19e6c83f8bf1de14a8f99666b1a2420a5334a91a23e51d1710b160419a68860952196728d276b6a0a93442a45aaba1a23e46a55d37a6c872872996be855c284d8ae6e691f1b21862ac589961421de2accb5f4cd0c09ca33424cd10d119a394cb3b47d0cb9fe302193605a724c6046059b6ac66c364930d933c69b1e09b33c6c832e5399e638d31a22fd570b30609523c4cf0e534c668cb9b28f80cf5ddab64c47d8d32e5f46ac6056f0d347c705b966c0ab64d9b0eb1dabeb1e18f44ce532d6d)
(k 9 17 0x13a0348793accb19ebe8679ca11614a6591627c690a11de618508f2344cd028b3214a6883c962142b89da2420e62ac599a23943b4b90cf196352ae8f2468778cd3e41721a4394a10f2668a50eb0b13957d0eb2745c4574688d21ca508b13b43221fe658688f11ca8f830ceb284cd0eb15d32c9d030cd319eab8659ca196394a15f42843c8c88e51a42c5813b5cd1b232821632c499ca2a4678329130a56bc469a2348c59991b16442cc769961ca15668a3e6688f8ed275b507c9a60ba1a65596b1fe2c45accf334de81b4cb0cb5c413e3a827cc72a4d103c9a20eab899e769ea3161ca1eaf195731e6e4316d399760432e469b2c8864cd598b1b965d570de9b955d8f1eabe8c998131e644d1ad23be64433c6887c9a67a873dab2de10ec799624219e548e532e8f82e88f91a326529671f26c8548c09ca1ea7c8d96e59b08f867b72cb87a83b46933c55c931573566587f9b247d9305c96a32ccbb3632ec0a96b698207d5b417e499da23e798f51ee18e0fa788f701947a8da0b2cc84f91f3445098206d3049d03c88b182368c0987344f106d2d4ed0bf0ed27c1022849f63c2d452cc13fceb32c1662ce0b565d1f34e43cd79261261263eae611632249aae284c70ae85095621d6f113156b683287d2da8f9967285a8509865742847d07cb361bf66d930df91f66cc7b521f22a472b722fcc8ada31a3e49d1e50a91a23e8f9474d90bf1b23d43d423b1e1ca13a06d24d6d182316be9ea0b53d472aae12655cd923c3dc5b4f50d13ccbe8e547c3d416a7a95617230408723cf52d4930933ad0f34c99))))
(br 216
(br 86
(k 9 15 0x394ed0688e13b5fd06893219a394690349ca54850b32c68cd8ff5b41c27283b4e50ab0ab5cc3ae59d8f6bcd11a465dd56f45ac3265acf134c67a421567285c8a918670b7a0cb9263fdbd7540a93c4ff1c25ac7f43fcc796b7d45adbd3958d043d6b3956d6e46f51d0c6a3e3bcf29d51872ae5cdbd05a8c10f2678609a20f21bd6bd933aa659da0cb19a384690790ed47ca13aa0f30a93c4cb19e385b91d75ccff1735ad710344204e11af3958f08131ecc8a598735ec98708409de63cd7b2ede8c3863ccb982de8e11ca7f834ce69c20d365cc99de15672ad61de1a6664669c23ac38434cef3451d02e2638f21935c4b50693046bce56f4ed0df9da69ccd87699b64c1cacdad6b6aca11f3c4704cd0f10ef3fc3c48132c678408cf3b45cc7783567f9d6102664ed32c3042a4ed33c55cd370c2a4de9c223e28465832c21dbd47cab870942e19ca0d7b36b39930a10a133c698e50a13858f0e10e134c638cf1ee3cc1ca678c73b51f0cd1a6152708ed0cf3955723c37a392c9aae32cdc9655ad7d)
(k 9 15 0x679da234394b10ab1463b432c768e11ee508509021965a4b133465ccb1b4759da5885f4c73b46d0de9da689c2069926589ca1ca08b2c4619da384a10ae9c219e30ced0b888d3b4589962ca6896a7f87b0a721c678588a130c23e76956196468dc9652e2fa868ad2668f21ca1de55ccd1427c88f86791f2fa7688f8679da7281f4e519a508689261a20ef3fc7999a394cb2a45742d4791871da7885a8b7956087926768ab0a13fcc716d2cce502696a32c394134ed31ce10be9e22fa594e51c22ca134b534c09a18eb29da474b69a24c86991d031a5c9de7c87c96d33d6b07c9260b59523e5e51972d6e6a3a574e1070a3a0b28539c239a5a9f28e9a6c78d99653443ac5a8990eb18e708264c73442a45a99e768594d98f97745cc65879b323841deb99eeb58ed334850499a62e2194cb0a10349feda827ca118f17369c5ccf716f1de65ad609f47c658a13fdcd33419613e688d22a432c990b91bd6d433c5482699607509f1945cc8d284b9735710692e239468aca2e20da659991523942e23c85cce51a45499ebe9da2e219a39427ced17732d7d0ed264498e68993fd5d0b298166c226d587298b19aab833d935957d0e511a334659fe0697445c4cb3021571a57d1bd594ed5b4c1))
(br 96
(br 266
(k 9 15 0x17732e2cac79592fa2da5f5b906445bdb92946e559332e68acaca322ae843db331e17365d596f433c3eae89b9644372c894ab68c898f0cd997734b8b56322ae863d592e2de8b88b8ae663d871711bb734eeb323321a2daaca76b4e31e3c87a91e31ecb95908f24cd3077156768878be95934ceb11f16563c2ac769ea688559ca2fa66465d911cf3666ad733362ce1ab34de31e35bd8f05b5ab6446455d332d399e19b5b466ca513a6ca8617d0ed1af5f4b9b565dc5c5a31cd2fa1592b43b4cf3722eebeb7ad9b22077afab997717d29404fa96e8aee5f40a533d715cced6641af594ed1995c437edeab20cf332d786cccf3bc1de69b7abe8668d7872b7a5696d6e5970699d614e798ef0ef0ef06b14e479a6332768d1126364c309f32c39a6f4549a61a62ce76b5e6e43bc458a91f234d7d068c028799ec7aae1d76e42958f0659976e4ff06e4cb3fc1a4a507594ab88349b963c32c395575642942947f99e24cd16f4294b29971b5565dd02944c8936bceb0b78ef32cd30cb33cb2824ceb0871266985699e7aafa37a0cb664deafa0ddb52cd97d63c48468833cd11ca348be9652c44c8de9bf5c4ff5b42ac2643bcacb82658cc98e1bd1e4cbae22ae2ac2acc799632eb29ca0ab6f4d10b297120c63dc319143c59c775af2b2cd8cc9bd5f432c0d2e8b7a564be8345b55954b18f2accf3b593)
(k 8 12 0x1d12d62d6dc819e79b4e55d590cf0b15acacbba28609f6e467b265acff0cf394779de33c7295a508664ef1cab287782b4e5079b5e758ef64ccb0f31ca152c899955c33c33ccd05497113a5589919e699eabe8be8f50d5afaab83bd7d6ecd3aba02a571734f52ca336336d58d3b0e69cb2ba25ac32d5964c61cc9b16da8ab96b1ab64d7d0549711ca345cd1d57f464d7d1fd6d5911dd1dd3d4569b5664ed0e8b32332dd8be9d117d6ec65cdd8d5b26e6b223a23ba5ad991d163da7065b1e0e09dd6659b326b28d5afad485ad990b2b36c9b6a18f1feb79696e56d))
(k 8 14 0x33217d5a4c68c7b320a95f4c78ff65ce11a218e768e50478dcb1a3446456d63c498734cd0e16343dcd11caac833c790792d4284b29ca19e549dad38cb847c8f17d3d4d30759862ca30cd30a9384cd11f39432e698698f20e134ca91ca31e3d56f17d664cf01a5955cc66565344384678d35a5431b50cf6642847a8bf11b33c6cc8f98f34c3847a996e1833c793b40cf47c14e43853a3e65b86728668a1036926709a631c16a7099e8f863c498858935f4d318e7a8ed036b72284665653948f0cb1de1d6394c70e533c24c3d57d2b2698b487557d31a548e5332708638cb3b5970ff1cd5947346bd8d63c6d48e8d3b9a6346bd9547cd164c6646558f0c68a934c3d4e11ca0e564c7b996dc8b485a5c1665651b331a69c664d3b8631adb9695cd6b))))))))
(br 180
(br 181
(k 7 15 0x7ab0e3d587326559de43c32cff19ece86c9d250c33a3a4ef0749de2cd9709343d730675df34cb986fcf503d5bf34d973bc1268597e1ea87b1617e1b962c34d973d4658cbae6bb8749430c0b46302cd9930598d33d465b0ece87a8d31961fec3b2eb786dce994e19e568ab32e33a65cd48ff2cc748374ce8332668c1595db33c37adf9971a91bf1bf33d9d594d362d8f)
(br 199
(k 9 15 0x1875d40d6966b2b821bd344595ad3528fb6218615a688d8b521ad6c4ca8715b13525a8c35bc30c498e19b332cc98deb3217d1bad8b521a632c2b4d15d53359c1b32e6d69651952cad4b62cb82fa9986a8dd37ad48d49a2d8b1632a08fb62b798730c6b4c38c36fc1dd354d316f152658d984389f70d970d530c2cc4f8c36fd330c319637e8f861ade2de678cab2e688e49bd0cbb72e78dcb8635a39eb78e1861b9e75d971ad1d71f23ba70aca35ab79a21952b4bbb92d888fb464021d773cfd9db3a6b2b0eb98608b30d323e594b50d196a678cab2e2661a6df8f91c21cf3ca1a6ebb7eb29a2c5b3a38a3ca16f3ced685dcb9b5acb8f2aca568ca98b1d232a8f965374354668b90b130c608b5475b10d135a159344df9c30df9c261dad4cc1b24798230c6c8539aa1866792a1528984ab5a15a68ade3d2e48664d11db09f1fedf870ba6c38618c116a30edfb62b2b3a3921bab2aeac88e2847d9368c704cc834c65c021021823646ab72cc8d16740cb355ad1a2665754cd6d)
(k 9 14 0x33c42c59b3a0d11b2da9975cc6fc16ad78d96542cd8759433c599af1de6581ad4cccaaeac99812e636a1a23c474a3e1a2674c0b7ec58da9bf0d92741a2779ea1a685b0e0b362c302d68999a66b5873d46f47a99721c61ccb9661eace95a1336741de5ab5a1de6193a32e42c19eca9668eb66498594cb926197081166b7b3a6bc10eb78cf59ccb0c72ce61cd7869b3a62cd7a6632e2ad5b2ca65d9d61cef19306996a3859d5bc16f3054357465c3055d326674ba99e7a8df98b05d5332ac2d4cf3d45bc34cab13e658c74ccae8c33742b665da30ad0f713ace8d89a69999519d2d4e10ab32a2d4f10cf0d330c574c73a51f5f437ec887cb2e0d92fac99813222cc6585fb26b38e1b2265cc0b3a99823ec88cb4cda319932e2eec89810dfaee12ab78beb2ed186e8ad095674674d919aca986037acdade6fd91302ce816637a4eb2ace991376cb8cbaeeae86f56f0b30c1166ceae62cac98598cb2e6059b32cea3ebb8304dd15ac08caaea68ab211b1975957d1af2ce658c9b2a32aba8b3b0219a14e2d42c470a3e638c303eb3a47ccb102ce977714e16745ab221876b59732a30ec99b20b564cceb024e8b28cf0cf2d42ba679822ca5f88f9a216a19a6885c4d1304cb21c64c594ce8c88d166c305935bc305810cb0bf47d770d91460c320ccb65dbb0d698132e998cf07998e688cb0d6b3aae8b3b0e7a8266beb2e1976b40f55bdaf302df9b36446cccc8ddb2ebb8c0991071dad366d8b2eb986fc999061aa4b8b297ec986699132e59c5bccbae6ca81e666aca3d41aacb8a732d872ccff)))
(br 172
(br 185
(k 8 14 0x19d0c71e634d1f0c097533250873c73d6f56c2558f67437ace9810d91c2cc8538e134c28c6e8d35d51f1750d321cc797d33a7498616732c1566695a15a6386697e2ea5bc334ad2cc4e999374708375210dd1c24e98e2ea788ce9b233210f704d4aea66846863ca33746686895a274d330c36a33acb8cd73c2cabab1e0dd5d463d1f1c91e23659d0c7b3a59ade53b2a3b26042b48d9811caf68b798131e6099918136a704728ca98f665750d11a7604345750daaeac78cbae20c163d9917515a7299e18f33c2e2c099931c28c6397e749da1651b73821826dc74b6a7345959d63c5dcdbab608b63d976641e73b6e083b6ce982deaca10f31eb2b2aba9815ac34c7b8ca9b23b42fa19a1cad4b9e6786f59d0d5087304619423a4ef0759661862cd9d3fc2ac2acc109d116618f71a62cd1f65c6f4382e7b2e37ad79b75946bc3dacb8d10b31d2e086c9c17159519b1d569d910d10e11ca3446cb2a6bd9d5bd5d)
(k 9 16 0x47cb7b2a33a0cb6756f0ceade8fb1a0f71cd6ec674e106e8e5284cb0e79bf6741426eb9a3b5c15bd8166c70432cd1b3a2de665970b79963b5935f4604332d98ed32e1c10c3674bf1a6d1afabb866cd7aae674c9835ec691f66c4cc6c8cca3e0cd664574c9982abb2eb898f0d7997304ce9935945741da5755766cd18ae9bf69cc799d326c08ad863447d81344675930d355dbf0c6b3264cc098f06c8df9a2cc8dfb26cea6634e1d2dd9933b57706598231c5f8728ae9826786f421daf11f1d2dd982618cd8a70cf68c6bcd19bb30c30cd134d5d1826046c8cb0cb09d10e6184e9a68f869b1e0ab19e6996630263cb28d939434431a689667bb4e0d94cc3a4ed64c08f302698999bd304951337041b2999ca09d1bf09d66cd9182deaba1bd6ec5588f88519633487060b7a2ad8f08515723cad1930de982e69652ccd16756f6441daba8ba819eab8ab9a63657133ac68caacacd833c61aaebe868d9d0ed6d4b2b1e23e3dcc98aeb3232660824cd308f8c1574c999ebe834d5d5941a666d570d90d323ec6ae261b2e1863446bd971970ed635915dc674cb8678ceb8634d8f5ad4309d18146ccc8558c095a698475910d32dece8ceb0232e2ca55daf6346bcb798165432aab8698deb2ab7b36688665bb0b88e5332c8aae31e6546456564c5f5813b463c2fa0c79a2ccb220cb2fdaf5dcc98c88dfb5eb7b3a3325f4dcb0299834c87856b1e36419690b3a1df37ecd83959d63cd4b72c69815ad67))
(br 184
(br 116
(k 8 14 0xbf2e62ce5acc08b32d6304931feb999114a618698d961d1d03e9a62e617e8f88d879c9334d6b2d418e3eb2a19155c645ab0b5aaecb8c68d8b5639a385995cc18e34d672de65d1f30c2fc69b0ebe831cb508f96b126618d50a11c25a86197e4385cc999a61aa5aa162e61421aa4996a12608b24d7330cb32b447c0fa638b50d9027c9331c5aae66185ccc708b33cc179c2fa67a160c335e43c7fae6364b311f1af55c6c9a76455d028c4998e5484996a2e428cbf17330c19ee69b52163025ccc3304ed)
(br 124
(k 6 9 0x1de284b533c3d4d35f42d45297e1de142be8d930c5f56d08e97d3843dcd51822ce3e8f55f430c5aa3a19768d6d1a26988e867ada6c9261c2cdb36ab97332e5f4cf10b1576fcbf09319e2acef0f55bd6b)
(k 9 16 0x3bd6b5b4ba99a3b434cd89c210a1ea669a23221eab68f703bd6b5b44a8ad1663d4d33545f4b58b59ea6d45ad6d0659d63bc7a9fe02a99e334659ea2ceb69b53b4c118b23e3167a8708d31971ea608569a215a304cd5cc1e6608439de3847a8498ff3459102d61f4c7344669ea1ea5690b3b45ac2d6798eb16b3845acf52b42b42b4cd0eb2142b4f52eac68778d116b3851d0c59ea59c8f9dada85688f9822d67aada1a6344be8b38d5ada6583fcc107d3bc78ae60ff14259ccb1de6685cd810a12e6678daba242ced0be9e210a061ace65de735e679da8f8574cb076a36638ba99a126214ba9a61a2334344ed304f56a45acba8c115719666861c9999615a5b4c11570a116659ccb30ceb0cd3d45b4568b68930c3126be9821de6685b4be8cd2acf534c23a42861c2fcff2d42d466ad62d610ebe986569c2dc9520d35f45f8609aa33468cd518261ce6ade61d75362be88e8c3b7a32ebe8ebb1a11f5cdb16cc384a52d44841915bda332ebe8b317d61cc316d19a1aa59a661bf6343d50f0f11c25f87a9973bcb7ad60bb98b6ad730ed47c30ec5b4614a1ea76b5e1de62cd797d0f53b5970b59e61ea778eb077ad66687a87a9827684285495a70b6a0f561c152568cd344be9330c1574304858ba9c5216669dac884ccd50ef5ac3d4ed5b59908eaea1c21c285849869ad67a8789a2568568f50f516b5d45d33462c575733221425a8b98b51eab68699211212d4f70b5933204cd3541ea0cd3d58b5d419e2a4f52b4ed72447464c61d5d0eb1f45748d0f76cc9319930e1ea608b99672de61cc0b621cd5bcc38f55d57d0c9b2e5bd6b0668c719e32d75019e5a9127a8d98ea234c13b5a92e40d32555d0fa36a4698d08d5b40c71962fcff052d6d081335a332a1eeae99ee2867ad636a5b4a521424c32e7fada12a468c394a2deb58b585adbf32e6656d1feae9823260fa8e98d2ba1feb68c998731a5bd6b354d9)))
(br 192
(br 124
(k 7 13 0x655732fdb318737e38a678b99de2951d16714a17e4eb1a316c78dd1bf0dcb46c7ada077b3a30d5b31631e6e8c68dd43c17edf96d31e31e31a67b16cd887ae6b581f4e51d21672d4c59970c15941dec59ab62ccb95b3a4b681f4e959c9301e4932d44c8c167419e3e84993a08f2d49915209d264c13d4d30cf17e30cdd024d0f1675bc2d4bf34c5accf02756734cc33857d)
(br 116
(k 8 16 0x5f44a9863b425456b5a39461d5d2fa3b4b90d92746e84cc9d1733221feceaba6086e94a2b472bd23480fa6183e83e9a65aafa0a51f51d0d302fa4398234cc333c728618d32d4ad05098627c2b4528a933cdd6e42fc6384997369c31c69a662fa56c21c31cb35ccc313e0698c131c72afa12623e698c117e4e96a0f31466385ccc730ced01a66646d15261afa2fa34c9d091474182618619a66e8274c73b5912c43ac3fc499b20dd2ba6c86cae61b24b8bf30c11ebe96b16b0b563c8704787147cb58c8b1e61863c8f06d43c274bf24cd300e261a3ebe88f90f24c274799da0f9ae6cb8d4ace166ce8b396f2e6c89fe6393216a30c30c7f89313a63ceb0bf16a59813a7f88b2ba5f4eb09328c57446ced27c618b331c30c598a933c33c6186788763c5cd6b17d2ce27433c5689d5ac59cbeb1e5749334ce1)
(br 108
(k 8 13 0x3fc4f9ba574474ae8d48b2ada1935b4ff265ed05b4c5b361badc8dcb0ef6ad623a0c35ac59cb593218e264a5374316b5abaec85cc34567322ca849a661fe23a49b0e17333d6b11d2da374a50c118759cc30cf1fe3163a8a157459cb5b525cc2fd8b3742ce5bded644d68cab1a1feae8ae96b16b64c63da919159d6d265c50e10caae66789999530e142b794a067b4ecd96f30eb58645bf19b30c66430c9d1ca61d211ea30e2eec98b79876fc65567744264a10c71962fce13fd9d)
(k 9 18 0xc11422cc59ced0ed57447c574b518f12a12abe89d2ba609a611f1d6574c11a609d1b4bf09f1fe2fa5ad5d30c3762746d31c30c7f8bf18e4a9ba14232c538ab1661566e88f9a6728b587a9da2da5cc3d4659da1fe6e98f18f61c375917148e839493072b36768c5ad6b29a21dd374ae9cd0ed32a1862fd6b11f16b38447ce55f459c3956b3fdd90bbab61ea2ce47cb99da30edf8da5ac304ff2848fab623eae9ba2ce68b822e659c7351f65c5ad8b0aeb2e31ec586fd871bf6b48e8e19e75f5676a431e768769ca34c688dd645c52da14a23ebe83757d43c344d1b661c2b58688638c31d62ee5189d37431c5f9c218e729feceb320b39ba474be96d1331a75ac344ed32aba9620b59ba1ba68b8a4745683fc8f996be85cd1f1c562dcd0b398e7687695d644b68638f31a61ba758659cace9321fe33ae695d0ed6548e82b4cf5f42ce6555b36ab59c21a23bc758f116d3b4304e511f11f33c59ccb374304788b687d23a688eb18e3b47285f8d318e1564751f3743946eafa30c1ba7f96f17d47cc79964c86083056d03e9da3bcd11b44e875a3a0da19660afa1fe6e962d4861d7d1755b47a85998215a05d5b4be9820995b4be8ad3d4d30528509fe47ccb0b39fe6387f97e11f2acd337414a3e8dd16b304cf05399e1f4196b59ba0935ad6d39447447cdd0ff2d6474c686e8f55f5d9024cd32d4c3834d7d1666356b0932d66195a16b31a568dd6c4e16e4a90e513a3b4b68ad0ad17d1daba9622ba1cabe8688c70c7394ed2da4c815abe9da708c58beb6206891f5b4ad7145b45b4322cc9977657d16d23e2da3458b714990769cabab920ed5d42ba5f4b687a9da608ae8ed6c5e90952ba2da6883e9ca07d2da7287a9a276932d4818eba9ca6c43c4cc8c78fa13272ada2fa152c696d07795630c678e11ca478728fa2fa1c2618e547cad6e4b9))))
(k 8 14 0x408d50cbafa0d8afa5c854aea619950dd1b32e5876e41b95f4ae8d12e4990618c168c3fc14e30d9d34ec398f59437ec396f574d906aae65d43546e8d322432c991f2be82fcba996758d930c32d870dd3a26885cd8d33a0f57043fd9d32e069912ceb7ebead60eb1f20e52c463c993443ac7cafad8830d0f09f2ce64cc8b1e0e56757d19306a94e1e661b3a7fb0e19aca837ece98b34c6387b8e52fc674cd99e1b27f861dc1316382b9b1eb5aca18f3cc758ce9b208931e679a20d31cab287fae60996fc674e55f46e8d95ad6d6644743d4758ca9aa3949d1a22d62d6549ba2de5cc6e4548f90ba9a67a96a1e2152ce8d51e63e447cdd30c61ccb87aade5cd6b5f465465c5cdb15f432ab9b0e2fa2e46cade05f9b2c383557d3d43fd735ad5d1970ff2fa5a8e2b1e19b3fcc79a231aae8be8c7b2eb58c686c51f5f5bf5b5a9))))))
(br 146
(br 153
(br 172
(k 9 13 0x6bcc8b1ece91e43c5b49f0c32da5f847817723c9d674c30a318e0cd30c6397a2f46089d6f430d9134c314cb3bc30a6685e8cd3226986a85e9a61a6314cb19d3649d3cc364364bd0ad324304698c9166668658c299a0de2fc9530c63c9f3645f4c90c2827cc7b7eceb8665cbd274eb5a406f2759d19918f32c09d30c52c32d6927dcf0bd0cd64dbd0619b2ccb3a758759a60c93ac31e4e99a06193acc9b234cf34846bcc7860876b3a688c78284c31af32c30d8f3bc5e97ab8861942ce8d39af1af34eceb0a186ab8614c363c6bccb3b4cd1af2de112778799961e630a5eb4e6982fdaf17a326658d7ade2ded386bd9b0e79af66d9d3662eed196f55c0a74dccd18534669b1e75aea1861226386bc4998eab83049d18e65833ab199a7087099b0e15bc2f255cef65cd30638d30699ded389f2f433ab79af32cf30bc9915bc4f85ad9d2fcd90d316f386658608ba8305af5e465d9133511069ade6c8b799b09f65d573ad5d)
(br 180
(k 9 19 0x16730c9d63c8f67408b0ab1bd6f11e24c62cff13e324c70c799129c61c498648ab13a2b4c119a12a5e860992de84986346d04762cab0ab234136be96d324b504d956c8b1e47834462c89322c79670724b50cd0b52f5bd0d1bce78d971bd6343259163c8f21c1922ac6f37e18d2ad8f0850b563416a47b4616a6490eb79a60b691e16f31e479aa6984998e27cd93d413a5e8ba8b789f3d45e98e2de27ccb06749d5bc33a4eb1e61cd906c86699230c254bd0d799a5585590ede87a8c91aa23465cc30952f465c872d42b46699d6442f44e8cd37e21c59c8911138e63cb51bf10e63d9d16b1bf444c78d964463ccb5bcd33cc17e68843ade0b3156638659a27a861c31a6893e65b1e16b0b590e7aade6984986485897e6985f98617e4faae10f19727c27cbf27463d6d364f10a30798bd31c4d99a0b53242d48d1bd1ea1eac883e8ce89d2fa0951f4c93d44896a4985a90e31e2de43831e439121124e84396a24dbd2f4d30608cd17916a69b1e09516a69b2e332304638b68ce869179305bd19d644d30d32d6324cd55cc30a909310e32413ab58b590266af2081334b698a659de0a73fc65859c4b996c782cd111965f8c70b331e0b363c9d3641965a8ad18f34c6384f9723146c9e619b55c1912746f06908f364d363c0d96642fc951524e8ad19a888cb30c3bc31e4f99611e6c9260b334c4f8ca9bd18216632d870c334dc317d13e3fc304d7b1e0933bc439a6315972f42ea5e83c85c4b534c1ea54aea1822d41525a9ea568ba8c12f432aab8bd0a94449d5f42f4cd0ccaf2644c584eb2e2f2644c59a6ae82d4e285eb72609751a6182c783048f2fd6d324eb)
(k 8 12 0x16f306275d10f55f4324878bf13e6c8384c59570c898b65dab725711910ef1c2ab8698689ea35421e548549a6708c116f17e6c8274c90c12a43245bc9d2e42a4e116f364eb4459919d16f3d5a90ceac6638c3196708b79e60c931cef05ab165c466d6f33a1ea2de88b4e0c2a22b7877b16d79a60d30d35bcbd0b53843fc6456f35e2d4c93ac11e6490f17e27cb59b2c486085bcc90c92de55821d6f5f4d31fe32c172878c3055a1e24cc706cb5a5f89f1fe7082e26997d196b78ff3cc13abb8d39971970996b5af1a770c34e88b36b789f0644cd05f93a64a227f9d61a61a65e8be9c217d24ccb0759ea13a6987a98213a6585f59755cc93bd79)))
(br 165
(br 119
(k 8 13 0xeb60c35a668c119b196d799a60d5930ebc86bd8b32660cc3ac22cac4aea2b2584324594b998356460d751595b45957933599066af22caba96d634356c482acd30b5385790558cf5e4c10b50ab0995e4d318931c31d9904faf260a222ee65cc397d0eb60cd482d4cb9a61975b4a962426c538cf09d1a665865cd32ac3d4698eb07f32cc15e4c9067b4630acd9bf0eb1bd31c69833d573043ac5f557665970c160d59574634bc859411e69aae649592fa6786794e0cf59462d796fc3343458d0c133d770d78d12ac67b061d62ca6989d2f42f2b29733342d460aba37ac482ac8509f3345a9895b4c917918e196758ce82d44dbae6fd8b1995e4d30c107d11e6998a8886084e8c29825e830a5e91e668b698aac8bc98b0d51a62ae678cb3046284e8b56757d65d69)
(k 9 17 0x624b48f12cc768316ae97924ce10d598e2c25a4bc99a1ab23c61c7f09d31cd906c87f2ccc193e798116c599b3cc49861cd918e598e129c62436565013a79893574d915d385790bcb46356c4878b0e385610cd94e0d13c4935a4cb17d0beb56624b486494e7a8be9c23566346356918d2423366356905a9692f5793d463411e54af2709261ab61cbe8c58c3a22538c93ccd357c59460c62de90f5069926c59733d5650c69e21562e6614d33d5976cc3041f247b1ae2ad21ea32e17ace9652ea6482d42d4f31c264aba33a2423656531ad98a56241b27c8f105a85a9b2304f50a31b2798b69e26482a45a8598a3196b18599a6ae9c2064b3a634f518d3c418236434cb519a7aaca1b270b662957905e51b2d433acb8ccaae3d4f102556905e91216a5ca427a8e11523c4d305745ab2e1566aad215abc8f13057d15d0e1364324be9e63045b4c68b6849b1ab997d18d55c6a4b699678ac205caea609da0b299d244284cd1b27985cc2ca50b0a6697d1630559422cccd1a62c66caba708b69820b2997664cd3b55933c24c59c1ea384b2b32305bf14e55855834569156788558ccab270860866ab27699e093364669d60d3ae6356b399324c53849833460aee18260da727c27c5ccc992660cc93ac32431a6c98e5a4f10b29b25a45f45f5693c4cf2cd0f))
(k 9 16 0xb34846bd991ab36e63cc39111576bd8d0649de166788d59af3ad750334cf6b40b5b524e9872c659b1a6c8668bd04fb1a6c866b2a5f42745caea62835aba96a3c4608778f31573accd0668a513ec69ad364474e15e45c43340f3335873ad2118230e334c696336458cc698633c324c71ea31a7983fca317e324ef33490830c30cc3912668c70cd314334b9079324609d60a30933ac79861cf327d8f0cd2fc58ccf3659907796a0448b96646646c5ad0f2bc9da1927799a17917e2f2678c73b4c105e9da0931fe598c397e648618c9312c79d6baaca33a0ef28c31c768ef30c75aae17a55c2cceb05599e63828ccf17a7785f8c309f31c2ac6399e3cc0a128ccf0a360cef33443c334c73457516b2e60cd33d633642c6618eb15b126ba8f3485590c71b20c316617e5484f97731c30ccd6640cd2cc564b59b2678b29ab2fc18eb2986b19873842b2688af87a9a2638d589f3642b2639ab2ea679e61461566085e4c11266183fcac9466786bc932ee6fcbc9ab0c31262ad970a915958c051aca50ab2608c933cc7030d993fc2f5790b29462aecbab218e30cc9334ef0c918629c778618ef1872b66491e2fa324bf0c918b1c231664aca35a38464ae67f84b88f14e31d973ad5d)))
(br 144
(br 161
(k 9 14 0xf108f13e6c831a68a3e31a6c88f8d963cf31ee2fa326bb8ca99219129c3cc365ab1871562f4e523d8f02ac3658729ce543cd30c30c927c5e847830c30d8d3649f63ceb18d0f117d2d6c6a3e1a617a345af2ceba8182ba97ac782d4f11823945185a9a6ab814ad7b1a5b4d933c33c34e8f8b9986336678c39ee32e43cd35ac16a35e65cd31821a66686999e798d497a2ac624cf2f2698678d3304669ea17330ceb0cf186304dd5f43ac0c147c3f88f91e598ab3cc1427598609b12e3dd1f34c34cba8c11ee67992ae853865cbd0c79266c91e0b923c3ccd10f329c654ae9568f81aa11668b7a34cd3a3e5986893e1e60c112e6e8538cb936c789b34e5dc8f34c6ca3e1ba6346ca1e31e4f9861b215d2e45389334cf702f59563c04b942c791e61829d8f2ba4f9d61935f463d9b072afa6540e56557d63ca70ba97a0b9112ab9a60d31564599a116608d910f1a62ac6e94661863c8b38618f2f4d31975a466d755ac2f46085b45b4a33c5990f1146ba8f71ca2acd10c11a63655d33d59)
(br 153
(k 9 19 0x1896f46bd670b387594222468b7a2de729630913dc69b3a5e86756f32c1eecd834d9d59d1f0b59860ad674674ab1a66bd6763c3ccb18f71af34e3dcd30cd3ac63c509ca0870f347daf0e55bc4f98f32d796345bcc799708f8f73542f4e518f11f65ccb62413a34d8916732c6eb021aa2c65e84e9ba3342f4e50c796f27413accb2e334729961a63758167433ab383cc9f19613e6e830d1f34c72b2e0cb3957955d7d075ade2dece88fb4e33a55d370d563cd78658ce8cb2f4326568bd1ee68869d9b34d795d455cce8abb1e1ca332ceade19d17e6595764c3443459d065d1f34c34cc10d1674f30bd31e136609ba0896742fccb3ad6911f52c2de63d9d18f6f432e69a3e3326c83cdbd13eabb36b683046a8dd060b226cade3dc2ead78c93ac3dc31cdd17d0ab3d4d30cb0b4b2e62cd3062d7732e69afa0cd1ee648304c934c182d39975ad913cd1f05e8cb3ac302759923745e4648932d66c97e181324334f31ab1826243059d19d182758ce8c12fcd90c735435459851989364f53fd5d)
(br 165
(k 9 14 0x68c1972eedf9835b59d19733a19632eceb26068b5e679892ee37e47cc0b2e2c610a284cf1e63ac33c558cb39447cd36758d07f9ca1ca6788f9a61d6394cb5f5790c5afa19653865b3a19661cbe96a0ab1961ca678d31d6be8afb5a17a18a658658a736427ccd11f11f32cd305c99634c32cd91ca67b1abc8c4ac6ac9e22b2668798cf364698564cb3958d1ba1593cd1d079b1634c658af96634eceada68ac20c49d64989f0f332433a2c2658e529cff05c8cd675995b465dbd5f465c33d9d5647f8c095672819e5397d13208133cb534c15a304d3334f50d305e99ebe8ff3cc0c097ac399729c624d8abe18232c6693e75af206099e27c5383f89f14e6583fb0e7986c8d324c32c559ca3020b333ce5564649a2b2832c0ab624d30c133c6aafa7a87f8334a719257d87029d9d31269ccbb0e4f82657906f60c5399730424c539a67580a72fad5b16356bcabe1712e43345c8ce982ac8d58d320414e69992678594de84188b18b29dab31c1b222dab0d594e28c62c8b304cf19b32c2f2674cb61cff3cd5d)
(br 172
(k 8 13 0x32ec097519d64cb98728eb63c3063ad7518f18158cbab1a142be833cd51ba3c458ccd654c30d791e31a364c519519737e24d8d2ccd10ce85950f31cab0b295619a2ca26cbd044b1a594a7674cf06298f18f22cf11ba31ee1b3258cd910f31d9d6342c66c8cd594c31812ea3520e537e6784c9b2ceb1a59ad637a19e3ad8f067b1e7b8264bd3943147b8de8f7674729b22ca19e17a788e5675630b29b23955705e8cf3c4714d90f71e2ce85e99d3ac634559cac08538d78cf3942f4729a23ad755e435e33a27ccd0cd2ea33a6099e79818279b2e5e4d9051b2e7b8c086c853989305973ad5d)
(k 9 16 0x488b599e3d4179304d10d118b2ea6097933c638c68d116b5e4cd3cc5e45e4a31792cc2cc79b0e1871cc63ca113e2fc2f4ff0ff3358719d634a30bd60433d6330c31c1ccb198626c33cb35acd90a70a73342fabc83359d31a6c850b12604ba986093302126ba986649d606fd7931cab0488cd19d2f27f9662d629c9b33c61ceb3941b26781426797214e6482ccc11926882a4d5b526746499a3121fe4e98d30e18e2cdab36430468af279831254afa324dd0d90a13cc33cab0d92ccf717d17d57c166af8c33242f4132d59925f8ce98914e08f2fc3125e9652ccc905397a594cd3fceb5741b2798eb0b2b062ba6c9860c39816acbd0bd5746acd90d11ab364c3861dab2f58d1a70d96accc98d59431a654c19872f457c3c4728eb19a7f90f5cc6ac366c096b14ac69b219a6cc61cff0cf5ad6574c3ac6c86c99e60c1ab3fd87595af2cc0b52f4cf0c729c33ca30c117a75824ccf2ac30431a7c9b213e2f41f4a73c47586c89f19e6e98630e5745a83acff19224cc30c31ba3656b2fc21e648ae9b219224cbf0d51ca7f8324bd1b264ccf0679936fc594ff5acb36742e40992f4f119a17a7b9a21890bf3e44f8f31eec69652ba6c8558558bd33ce50c997a2fc528e518231c294cd3ad790ae8c33ac668d11aa17a6e87b8c70933ac674ae8c3b1a2743fd6330cd931561)))))
(br 142
(br 155
(k 9 14 0x18a7485a8c7384344284d9714316be8275e90af9d6beb82362316be87798b715a90c70c3304e904eafac89921c23656b0c90c3364759fe30236418e708519ee1866c4eb0eb3a4284714ef19a3a5753243ac669fe192ab862d575f5790eb19a18d6c57d0ef1feb58abaf20d89fecc8f71826cae217e33c618b50cf326639996648f2d6344cd18d2d433266aea16ac0aca31e30e5ad6530417e7b822ccf3346083fcbf3ac33c354ef2ac1fe759662ca6390a18e1813a4758664c318e70a2a1aa7b8af87c8c93bc5acae8628d4b3a5e47cb02708779a2354b50604c73a41467499e344759824986485ca2a2ea2e43fc52b1a3e46499a1ba3ac74b023023a4ba9820f72e4bc8ca99218e74aba5eac20d514e0c2b3a508675632f4c363468831c5ace91d6c08d1304674688594bf18163d6b18533abc8598cc8ceac66181fecead65387b8e931e1eeceaf23458d3643063342957930c5e4d118f5ad750634d9614302c6b2217333469cd93365d57906099e31c778f71a73ad9757559)
(k 9 15 0x3046a8e10b52fa1c22fa7a952698699d23ac6645cd7d2d6668618b31a66c8648b7afa1d95f4deb2e38a352648cbafab9877867b2ecd85ccef61d791790bc9c2c696a31a758d3454455930618eb0ef34d1561c10a0c31a670a3e61ccd664454c10cd0cd1a234d950688b96c41ded89925a8ab8d7b1e34da30d30d99d666af217a1263565e9dec3aea1d234e60cd59b75ccbe8c18bd17d55c664c198d5cdaf05e8c93bd87575610608d12d65e5750eb1a32f2ab9933346c87984b8ab30c7785e91f14e2f2678e90d13bcd31793ac1865e8664f3344d963432e30cc10cbaae63419ecc8c1364f30cf0e91b2cb9a62ae778ab9733ad5d5643e4335991fe1266487585e8498bd33cd3196d18ba8539d66641fe75b02196c6b0e19d3026cab21813a4758c599b346664d48c0b2e23ec29615f4362c588f8be8d395f6a58b6041d6d4ada23e33d6132465cd78c29731733543dcd917308b304e933d590608c598e798cb0c73a4604eb0cb584ff5754b))
(k 9 17 0x2aed199b31a0e555d930cf0cf1caab8aba3ecb83146c8bd0ab39465cd3634634305975f46356d26421e2da196be96533d9330a66c5dd8d16506099eab98d65ca70c523e19b55c65cd78cd9a733260aca1d28fb0a34635e0a318e608d933c8fb2e32ed499b5e40cf1c36658369c6a5975cd5d08796617a698c699e31e66d75075b2a5dc2f266ce6aea2f22f2be8728d366d8d63c5cc336c6b1ecb94e045b36bc8d368c5d443c594be8bcaeaab97a65cb48c78bd0bd65d8d18d32acc9860d3b1a8786986184a8bd34d8d66c0c366c66cd3635990679a6e1833d975a56b0392caae6d39a330631260cbc86a4cf11f65573069a3ebeb2e2e61bd5f433d7365cba8518eb60daf575430cc8c49a6da81a64a999156c6b5e1896bc78434dc137acb8c7b52382ccafa19a384699631820c16d4e5087b4e1a6658558ab98e056956d79967286d4e515a668b19cf5c58d1c11930798ef6bd8f6f41d65eb1aba86699b0498c377c0c36f4bd0ad635b30e52adaf2faca85f5a318331a65daf3520e947da73366055d5e4664b48b4b1a11f634c08d3aea2ea34ec6af2cd864cbbb823823bd972ce222bc91f5f55b0d51e61aa778eb1ca1866e8d908f10e3bc13a619d610e5dcf315615635e798eb0c33bdbd087354668d91ba6182ea60986798b30d32ac5d4eb63c5d1af0ef3cc394ab1cc2cc1d2b59a60ab5d4c9b1e186778698c31e68f82ba60b36c0b4e065daf296628cb98f296509de08717a78a3e3025f9960bf32c334ef0609de19647cab9e26a85d58f1d66e8cc9b24fb0a0dd3cc778335113ac304d90f30b89e68885996b364d30a50c72ace50598c747c182cb98f27cc98698ab5bc5f8c98bcb1e77863d79394cb5b533))))))))))
(vacT 169)))
(up (k 0 0 0x0))))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1.H3 := by
  intro c hl hr h0 e129 e157 e169 hne hav
  exact useT (by decide) closedS (by simp [e129, e157, e169]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
