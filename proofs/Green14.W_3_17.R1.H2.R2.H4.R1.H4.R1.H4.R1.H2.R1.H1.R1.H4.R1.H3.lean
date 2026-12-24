import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3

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
theorem closedS : ClosedP 4 [(129, true), (131, false), (154, false), (122, false), (142, false), (134, false), (158, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(vacF 122)
(brp 142
(vacF 142)
(brp 134
(vacF 134)
(brp 158
(up (br 118
(br 121
(br 155
(k 7 11 0x5a4c185dae61a6c58354bb2d2baaae063a46ba89daae16ec5ace0c73345a8bb27c5d4c71b12d4b4ade1de27cc12feaa9590cd1a63ac20cd19670a70a718eb7b360a75bd8b09f5fd2316f3162cec2a7617519ace8538b762cb384f942b9aba0cd94eba85bafe4fd63)
(br 119
(k 8 15 0xaa8c12ac2ce485731455f41d259d732ea60857aaa090922304d51750d52ea9095a12268ad20aa9824f84c4b493e5d99a698be9892d62de1826658f5a40b94e4c2ad6d2860aea1a61462ce57b3212aba99a1565ec172304d29223348f67498ad614e68d6f0af06a95eb5afe0b92feb5aaa31eb9860863cc12e428ccd1ad33608f2bcd515530ac4ad23121a6c2975505675742fe9d8568ae95e65832d692ac6ac3a4cb5d45d4ae89895d2bd7b06a95e15d5ec2bc43ad26086597b5d55551c2ceba82bd5d1675d4cd52523)
(k 9 16 0x27c246bf8aaade4bcd103e8af16e284f10a3116438459722bd55035b26574a12d416a459472ba1824e55518f5ad2333c61831d2315e7084c42422e24856b67cc127c19327cc15bc2445a99e6985d8c705a4bb2aa68a461a23c4c107b2d411b3c4d130c0af31e3d8ab1a2919c215d08d1932d45742d5556241225a87e97566c5ca822bab59165ec5ad3b48ccf022cc117633c870448cf2d42d4912345bce10cf5045a4678c11695bcc306188746c514bb2bcd359ca70ab93e13eb793f0b908928a574b515d175614c10c119a98aaa0a3b1e578b596767c65d3f17315d28ac5ade1a614a6097516b1bf2de4bd8b21c23c698af1752ae34cb563d555a43ac5f423c55ca166ccf17f17555d693c4a08c7973312614852ea11e6a8336c791e5a8b98a711e5085a8af09f14ec5afeb58c486798f13f624b506158b6256918516a5d54159c3966ed7f0c49992ea504a1262b995d51c0e96b5970e93542eab79730cf2de5cda55742dec58d518b32ebaa8216f0b533d4159c6957f58c33c9f97f0a705796a678c759d4906894a14aba85ccc5b1e5acb3a7205c93e31cc15746242ea2bd852e2528478cf15e5c96a2ea14a638ba93e3165cc5bd672bc5d457ac666aaa9199616333c98858cba99e354cd9e22b258d731630e588f4859f19e19b23c4eccd95ed793f2de066ac65a8c08cf354ba9e2b48ba8ba8c12fe2d56916915e69aaa50543)))
(br 99
(br 141
(k 9 15 0x7166ccf28e0658e2a3afe58cb383d871ac60f6ab95e33c5ed9b2fea38bf8cf35455ca393e30c336ab8a3afe19f5ecbfa862fead8c4ae68b8c98cdad25f593342614c48cdb2ab985e8b3b0aba8b497d32ab1a5e5a820c15619a6796ab994e272694439deb5863cad93e18f50cb599e03c95a1b435e33d5b2d54515b5d57d1730619df35ea39bf56ccd89f2d4c18cdb1e30c6aaae1deb58c1aceb4827c57ab65cc0a733d7366cb385788f09129d6b04dab661aaa698aa8b48c2b3e27c55427cc7ad2bda8e31eb38624b498916a3da8e2ea28e5b98645c8f1172bc1691ec8f1860bedf9a70d2b3ec193ead82946083dad22dd8f0d52ac61ac6056c872c6578ab6fc4f810e5a8c15c45e8ba9a62aa68843ad2cf8c485a93ec78609632d2302574b4b1e6aad67d87480a914acbac60f647b1e27cfb16b0cd8579aab3ad22ce09163cfb2d55d0ef05ab126656702e466b122bd6757433eb3ad232e35e67d675d40ef625d710e5ac4f85599e67d7328e2fab1aaa04a906d78478f630c26cd519e27c1962722f8f20be5a8cd1a527212ac08c49d15d42d4bd85aa726049f23c35417dbf2ceb486199ecf82cec484b9952f6dfaaa35415e6a8f2312b48c4afa77ab69181a53345aaeabd86942946aae27e814a71b5e28612a19a479c62865296a19733cab246052a46c79f6baac60c799b38c53aea1a316a718fd25c0b55d4cf5cc69aae35e65c1c6ba87db2e1f6d1ac61633ed6b07daeab9808f6bd6338cb996a16a58c2d4a399ea18d18d1b1e1d5342d196a34d575a419ecd8cd97b51c2ea2bd4760c0d5244fb5ac6bcc7ae60ba9c6d78c7ae665d6357541)
(br 105
(k 9 18 0x655492d55b34ac081ce3065b96aadaba1aa30424248d63047983336c0ab65bcaf96a155244614be95a1860f6a396aa2b2603d8f2ad8892462b65f4aa9820c32464d86a58307b48caf85b84d88f21c26cc351c51cb89232bacaab65a813eadabe17a16a749550af59d2332c1f65691e2e615aad93632c791120f24a825c918f219626c9912a224f110a1965a432a184af13e5682bdaf2de4d8cb1ec21c4d912ad8cf2d410a4d8b51122fcc135470aea1d21732d2a38a38a3986be8618cf91e27d8356c3051704fa2e2e6af996ab8af81696bd472ce11216e60abec1857d830c359d933ec1827485a5470b757cfb5cc60cb185bae655858d232ce18f5a57332c32233665c65aea2e6c9a8e08f27c3546942bd4512117abab362547b18633c7385a82d59b34647a46c085d45d48512a695691751f62eab396a1232455562462415aa28d2ada5cc5b58964c5cc498c99865b8c98b6b3665abe1cf2bc1c6e7a1e2ce6bc2ea51cb51e26945b59117534aaf8c373c8f14716d30c0d643a1ec99570db9af2be4783d8d513e21c1ecaf1867d96ec1ab69c8a395b05ab02b48cf0cf31e8b85d4aa963304b38beab628e45d690ab15a67b36a181f253b3e63caf85544f996cb8af8c796f2bc2bd9709f29c5a4873ec19eb4a8610e5f810e2aa48b2e658ae83db462ba659de07b3bc27c27caf32c5fab69185a4c104795a07930cc12d2ba85f855023d5f3ecb39865a807b2b4608f22648f3540b3986ba9a560448d9525419e5a8af95a18654a8a2be59c5e96312a6546955d0ad96ab696914708f56c33d6760415a448b50d53e467a8a578d298517d5140f6cf8c79672bc30d5f0a727c6796a17360478969354914856b)
(br 96
(br 90
(k 9 14 0xb19812d6ac874ab62d2af852aea2eaaa8d28b5a622b650cb91690e9695590b9554ba8988c0972c28c29812946d17502aaea30ce917f1815acb18389fa30a555692860ea2e456d8114aba862b88478b597f2eaaa8658b5989694d7b5247a4630c5bad613e2bd5b16b5bc30d631a55d4fb16d12221c26c26cac9c6c796357c245370cb59d5d026c7110623c26c478f60ba3ac38a5e1ace31122b20ac8e24d8449f648d810fb2e656d5d02b8a71c5753a45540aa9191e2d297897abe6597a2462b632c43832c873a457cfb08759c55089074b02574715641c47d9672949b8cd9231ce35461ac6a4823c32d671c44c8478fb2143c8748ae96b3ecb387496b614b49222b62b6af8cb0cb1224784f89109157c619f615e1f648ad61222d648c7b2be30d670b387b32ca55b46247396950c2b64d8fb07d95f30c26eae8f63123063d844b1251da95d55b3a456d6728615a24653ad608757c2642b6478f6919961122456915521)
(k 9 16 0xada1e1f66a85d4d52b29b86aabe1f617e4f85d4fb32ca502e59d15d1a5752b2604246ba94756cb79570ae9f6b5834abe908ab95f13eb68d496d0d48d24c4d0abac295921415f3eca1a4248ca5694152919572b6a4841163286c08735811f46045485494930230c797943ec9b87389f484b1b522e57503ea422f457d856942728788b97e25c55923025d750f2918c49566594abe85f8564b19f6b583ed6b1d432cbf83e86156cab9670e7312a18919672e41f48508f18f59c658a395f3eca18855b5750b197b43c2d6b1a462c6dd8a39572869093715903495e1b4fd07dac6af855ad6c28ada1e2686d2fc8f0f22ac5ec4b8bf1563585ba72ad8688fd51caf868ad658cfb26222ea1b4ab995b12e47a4611e5fa8e6f4b6865a427d8ce8fb57c2d647aae4dc23c1ec7c8c33ed6315f19648d67286ba94a1461f6112518738fb1ac2943e9566887d95f0ad9a21a27daea1ce5796b23c2ea64d2326c0d29093710e26cbf355690c087d0a39f6429432ce2a4688b39435c448c42a92ba826c856141f43448f1366a9e2043ab69c92f16b0d7ae6575390872b2b4a2e07b2e575030cc4abab585c8aeb12172b18d2b2a9c97548c4bc2b2349a213e36838c674d11b4548bd3329c85584fa1e196918614692fd752942d27d90f1e25d427c654745752d2b5821d6b62474a462a826d5d0a5344574bf35555))
(br 87
(k 9 19 0x7b20c1eca715f26c5ec35417c479fa2faa1ab6738b78832be6582e665d5532cab065abe2aa57d6b0b51fa3541a4cb56cbf0262ddade5a47cad621c16a7e81ec5d4892d4e90df90e65ab615b22421cf90cb2955f1691695745ad55286c79f61de2fc2c6b495f26c59c64c74abe58cfb1552ce1a551cc787dabe59d690e70f6294748d51694bd631672be58c748d53e414e2aa3dae62c6b399e4dd7b03ca8a33410e1b58917508f21c64c66cc491ea38d789b39c7b0448f65b81ec9b26e4f96a2be1ed5501d23d96aa380cdb5e4790e3da2e0b51ecb719e15228c478b90ba91e5a844afe739fa047b067383584191e1e47487496aa384797508f0935fda557d390931de0f266c6bc3a59b51c2d5170e73bc7b26e2fcd556d0f0cb0fb2d451cb186596b2945acb18f62d617f51c52b36a1ad209ca8e479aa3c8831f64dc32cf10fb2945f86bc48856b06066d0f6bc8f19650d470fb5ac7b2d428e878a526e1227d93e0f60f67d9860f63c43c824411e3da8e748af9965a832d691a43ec9f0b530c8956c0ad2142b4264bf354528f27c8b599e9081e55b03d8f2778ad97e1e22d423c9b8f25549b0c795f09929d6707d56c59c8f1213ec1327d84796d56cb50cd554cb077ab659c5f8db8b7ae21e22d585069c8f56c2d4fb574b187dabe2beb98668ad96aaa85395b59ccb5ac0795ec55a8e5bc5bcfb15d5cc4c42d4658a53ed632be32657c5ec7daba9b83d8ab196065aea5a96b0951752d541575671671360e726c8f1861366a8fb0988fb11e3c86f1063d84283c94a354cb09b0cdb121363363db5e1af39ec4b0647819a47936d396b0a532cb556cfd15b0a31aa4d8d78b497b51c51c60cb531eae860d5b58c5ed5f23c558adad611e65856c8512a294b18b52be7d8518adad62ac2d4ad8f614e56ccb59c23c6a8df8a71ec518538b532c5eccd96b56d554e523)
(br 177
(k 9 17 0x214ad0ab1853eca516930a39c950678f25f478b2a30a0fb286739bd5a41f6569f21ce6787d94a0f93ec5296f19e61aea02ed5f4dc970afa6e558e707b15b1965b8659562fcf13543545a56b16f51c3a55f15f30c57ccf0b68fb5a4679ce5a85f8990bf3765686595565c33416ab79f615565d4105bc5f9f64d8ad85a9f6478cb0b5554d518f1bf065d411aa3fb1e2de4784797e65aceba860430d5f2d45f43ec59ccb1671f64783d92117a196c2ade5a86a8b557c5f45a97eba85a82924d96a17326c6597eba8c98cb29ccd0fb5ace90fb1a91aa4dc5ed970c36bce7ae260d5b14159c3ed8f23c2825a8b394a354cb0294d53ecb38664b3aea614b8ade33cafb266ec2b64785c4aeaea0248f64796a254548479aa294659f60d556c6595f14a1f65cd412fda70cb9962fd6b3f411e65865ae61995d4bf05ab4aae8b98c79bf5f4b5aaa2ce67864d6d1934dcb98cb57d3948c17556c8f0871122d44c8a512a7d8bf06aa4233448c302355471cead96a1aa2f426cad99a1363061b137e654cb8f6a38b88870872e4e756cb55d4e9071b2626e15a294e314e18639c2b671a8e47856d471adaf141021d7551c21c479ce08f56d232d4e92ce3765fc3e9560528ad56c354baad2a38b71867d9fa02d4a538c9b1555fc505674bd0f)
(br 60
(br 213
(k 8 19 0x789210ad13e1555752314524252b365042d42825aa462465282e452a464f827cad4857508f12132c7789097e302574aaa463eca51e22dc5a9711234843ed6b12157c9b84dc7d96aae81eccc971294294b519aaa8c7aceba8af8c19556ecc7816e78ab6908aface4dd7f35431eae87d8918fb575470718cb06594a7db2616d3ed2357c2d45b4a5047b366bc6910f047a1e8b819a479715d5231ec6ec3d9a72fe2dce712330d5b05589f2be658354fb3bc2da7d97e5056b05aaba988558c359cfd0a2abe185048d6b56cbe95f5d5212ba12156c44931514ad02fc8927ccd1211aa5549903da8a5c8418bb1f632c1ce30c93246368b58be94719b2fa6547445cae2ba813687a8ec9820c8f09f3ed6b56c7b04dc93087a8e57c9b122ad9122ba9896a748529310bb59c326b99675645d4528eb57cb5a5e0cd9f62fe73ab655543)
(k 9 16 0x3d89f25e39ca4a8a2542daaf99515f1f6a294a0a5292514fd61410ab693913929459c59c57d5b4e5452aa2721faad9672aa4dd7f1672aa978514e755ca90851311492beada8a74810f2949b9235ec75848d6726e5595b3f42fc919962f65ccaaa5e2b62fc555233a4cd02ecbf5cc334cb18527230a5a5833ec32d9315518f57d7b12f2beb38568ef02dd913f49c9f65a457cbf0ad12a7385b8ad3c428a38aaaad8614ae96d3f4574aaa72919aa18f57c2e2b495b0b595b515850d519a5faaa09b55c26d5f05691e3a55b15b50ce706a9f207cabe6a85aaaa5282d56d032d5f63ca55a42de2da5f94a2be43ab67d866c2e2c9abacca72478e95b59b51cb519a2b49c8b53eca50e92e58356c322adaf655425ebdace2ba5cc4bd550fb57cb3b1e2f63ec27c5f4c18f60e96659b56c3f460d5b6145f413e7483d91ecda921836bcb9aba554b3b76878cb8cbade5cc32c2d55d2e22f6aaace16a7484f99612a478be15a23ce92d4528d543c7c867d6b59c5c4a491e26cb50b532c4a8a53355b19d28e19a16ac28e93323e55b16b5542fc618f957da506bc8f2fa11e5f49b196ad82d4d523c2b44da925a9d2ad8cb1f61963ed5d19b55547047955574678ae9deb5b761f60d53ecb9aba32c1aa5aace06c59b7456705a8cd7456b5542ce65abec7a4608f1391aaaa8c78c7ade31e6a97357416ab8ab62aac9a4617156d8306191eafa6e2b619b38c2dce721410aad8851ec8719e12332c3ec5519e4f8f915b30cad0a70a326c5686147b13e246618f93a42a4891d410a4d80f6ad8cf514ad1231f49903d8e72a457c679864a828a47847996ad828e74a1e48c9b2d227c5a4e70fb047a4614756caf912749861866796a0fb13e6594a1761364a84c97e0ada465ac5510f26e48ce916b1acb48b592359c48c7d2b412326e2464dab632c7b19e5a89185f835996b394a50cd548575))
(k 9 19 0x9b39c4a8a50c89a24c82e4750ab294bd1553a421e97857c919062fc449d204f8ea918a532c32cab0bf354cd04486d102664a515a2543ec2b45cad230a18559d692e2528d50f4095334891232b45c4a494aa09fa0344a537a30ad206a8bf184a50528c2354ad0f5210fb1ce48c0fa738a52d23225a4fb0fb1d456cbeace07539d4312f16e265550f4a095212a2b625c44856c971d4918952b41f44c89b09b0fa4a8569126a81c4750d22641a4c092a5e816e448c22045e99a0ea254a18b715a4bca93c46647d95f0b9873b02478d52ce21d7145cc1947604e943c54ab6152af96a21e3ec56c7d9432d57d1995040925a9c933219e54aaa0bb5cc5cd7b2d63ec6586ab7610ad2ad215a3ecad8cf3c432c2be5e9e2196554224fb0449f6196b391e5a8a90f131227c6a8a926432cb38a928c2e2524f115259cad0cc8f116a5c55b2be31eb383023ec8f2d463ca0aceae9fa087a925c4b596a1492d5670cc99aaa95f3a5230554afa4674818f2d55d48caf9693f42ba91969355370ad026cd5054ab67d9436443d15d2be0f6b384d82248710f0b721e23d8930643b5e18913687a8e748f609921cd513ead81364b9d222416f56c5b55f3a52330c2ce56c9199652838d5b2866796a2b60cf2d4fd05e93e659430ad95a6a9e2052ab65adbd0cb2be7d857c91adab38b68e750d6948455)))))))
(br 209
(br 77
(br 101
(k 7 13 0x5a55b2fc2355f45ca38c983c8d345c34d470fd1226093e1e22fc4ba5e25e0eb57c1d697ade50c2854727c11eaf8ba95f4bc21c55cb495f56cbf15f34c14a5f85f9824fa2ecd8182b98b54bc698478d345c7b14905aab60b52944b97e3055f15f262304b1a5e61821c618e92aacb9de2ea2fd9f1751752425fabe1222d2af93ead8cf95f0d3ab65fae663cbf82d47eab65fc484afaea5756f16931e2d2bf84c9de13eaf96f51d23)
(br 106
(k 8 15 0xfb13e5b85a98639c3c88f2d4508c334c39c684c30b534c30d751372c65f9121572fc5bcc196e7898b0c316eaf8394bf1a639c5bc7b0e73bc1ec5f93e57d5b16339d7f17f23c979371de2fc28a9096957c57d9315f15f2fc57d1756c97071871a8222cb51fa394b49f62429b96e0c304847957d832dc3f9760af96e5d8af8af9f64dcc327c7785a80b23c96a214909422b67289084484a8f2b499a2be9d97e528b489f1860a328a244fb2dc2dd37028d452422ea668f2394bf0c334cf902855f1e22de31eaf8af9161dcfb15f2fe5bc37a6e5b8478af9f65d851caa95f2dc9b8789370b557c1c4fb30c9f14716f45c55d5f34c7782ae5a4b9ab68b8ac9634bc13e5aabe25e4993b2fcc102d58932aad96f2e65fc5fd3730c9f13b39c0b52de5a49f56cd315d1751a6ad85caaa77826e4f91e25cbf8c357c4dc5d42da7eb4ead97315b5bc5757f1371215fd5f2fd23)
(k 9 15 0x2aa978b51574bca3b368793b29c43c9705a55745ca393b23c0f61bcb51554bc2aa55d2f3c49b96e3bc1f216a9796eaf825c684baa467e88788795f55c55d7530448c5bcfb46c2b655415b2fc8f57d234e4c30ba8b518f336aa98262c98851cc156c246c987b2be15aab82d5691f23162eaada46478328b49572141ecab89194718617a4f91e5a9829c81ed2115b03dab69196a2b6ab83d95513e5d464c24c9191e30c27c7b2d4c13a42b6618b69692ea5bc2f4ef48c30c1ec5a55b16948c30eaa9824fa8e8d83045a99b072ade3d93e2de7391750cd301b4c31de918b488bab6ab9431991f29781124797e4c41752dd5f0bf5b4ac9634bc0b548ca39a68d94321426e48c2844faea25e7885ead24282d24789f09f2850f03291e2be4bca12fc9194a1a521e1867898955c58d7d286728bf45cbf28e4f98f09f57c9d85f82fd5727d9b10f28e57cc304fa1e2fd2f09148d553041d64bca712f43c4f8ef0ada464bcbf09191a276a09172ec3bc51d2317e17ead98608f30656cbf2dcfd0909751825f8e30b5554a084ecbf0bf09f66c5bab625e2b6cd89338d0f15709f51c5d84fabe2fc6183d9312d4d305f5a556c34c6195f31e5257519b2f6316ba8bf555233a4cd0e716e1fc2dc8f0e708914a18639d5b2dd570234a50a55a557246568b488b91a11a2fcc494a30c5d5431ca11a50c5ecc3554c108d04689357cc196e08d5a5170afa2e1f65b8bf3e464cad8b4a8e5542b647b06618af9632b62e456d951ca554e715f16d16d23d5b0bf12a23c72aba17f57d5548d390cc98239cc48305a51456155f055ccd182d2aea30a3ac60ab217e3c4c2ac62ea2725284493930475aaa9785b8a392f3067d8d30d348c2de7d8244fb23cc346cd1)))
(br 66
(br 102
(k 8 13 0x19616934c48ccb27c34c8794e0f626232c9f3c427c14927d2332c27c4387b1210e4a709121e1b4d328419413e6590617527c67855d7529cf10cb34cbd01dc9f11e698528b591b34ca71d614222c3faea50c8d89544c8b14638c504af8f22366991e20c1bc2847b07b0f12856f0871e44894e6789192f091a2e479965a853855c9f45c6785393b19e8788796a14333cb5a824dc22632c9f19eaf850852467d5b2be4f9964dc17f32d5d29d232ec1222e67884598b05b46cd321e538539062822ce2824bd315cc4195f32c29c47a6e5b8ad8b493e0af982ab8af9fa678758cb2dc3acafb060ba94a658cf16919660865a7e31255c6257556d170c597f3545fce94ec3a48b8b75cc56d5f2d22d8b4a422d211a3544f98957c7890e34aa0867ac6b58b684fd5f312d29590eb21cb1a5e34a5d44f81e45084f93f23d5d09f34aaf9fa1215acc109f0a1484499aa2d22ea43821c9f654cb48cbf)
(br 101
(k 9 19 0x1424f8ef09f08751c1224fad62dd690870ac88745c13ec5ad6b497e0a12dc09e528b385291e1822444392e8b850845b1659cba99e5a866c9727e3365292f15b5ac1c65299e11e284b72fc63c50817e3297a29450b4a4fabe0c11a551cc88a3ad21ca182baabe4f8c4ad262cba8a4ae69f8b489f96927d6b15963cb384f9a53225a56f1932d613e64d6914247827cc114aaf856c870a12ceb597e8b8b596f1a15cca497509f10eaf9674bc2eaaf9631735bc5cd4725e2be5d457d85312dc8688ba9cac883949f3122be97b4a0bf2f44fad22de27c7b0529ca17a90ad65b9f61425ac17a9887598257c2deafb1e4f8448c109f25c25c9884893e5b855c9f2fe4fc7b51c51430a4c46093e30a5bab21d6baa5e13212f2f4a3145262244b505a91a2b29787b2d65383e94217a66c9f33cf102d4a515f25cb485ea625b83f8f62ba51caf93e2ba14a4c44896a1e27283daea67a8231e21c27c27c62cad1324384f86094e2645a922b585cc872842d22d56f2fea385d5411412456717516a16a5295d5242ea7796f05dad25bcba8a133c21cbf15d0c15a47897527d5b0a1067b121fa4f8d52946946a8fa1671426785e93e4886a45f85aace2da294a16248757d23)
(br 106
(k 8 12 0xc12844b85a448a8a169244479824f9a61162d416a3d88f1de4f88784796a5299e1c65188993708b23c28c499f22443d92a1a22947712a28c910fa2948909709f1ec5288711b28ca107d12634c8f3ec39c1d8fa7d87d8ee164478b507c9211dc5a41a639a8a0f6528b2508ac9912d24a9c65b839c254b704b92a8787c93e7d8e91172be12e878e712a7184a94114128c4f8b523cbb04f98233c4ec3ec3589724c0f2394e31261ca4b8b628c27c7d9670d613e74976528458c599e19e55cbb1574ecb58515912d22d55b0974fc5b4c10e31265ac59cb59764eca521cbf)
(k 9 15 0x4887d12f28425e788978b73ec4bd3b29c25e3c48722c4ec20caf96e4783c45a96e4989d8b71164b855d172be4ec5a4439ce5d8514a90b713e5a85b97a11e27cc109c93e28a1232a5392ec24cad0a72d44c44b88904493e25c951691427c89f89f1ecb71a51a52d427d6930491046d3f0aeace9194e2541694e4bb1451768d9522722d427c8f2f427e23ca916a5b83d87c96e50848c911a54e4285751573c45d5690a109f29cb53048734c3ac2dca51a609f4e455cc12b2152a281a4979593044b8a538c7290e5f8698909a515b5a52311317eaf8f119b33a0a51ac5097e17e3c4a0ace17e478608e71e257c29466cc4aea2d56919b2be6257338c77aae0a72dc5044842463590e58ca92fcc4b7264443ca2ad21c6af85d84f94a5f83e9ce15d395412b421cb387188f294ac9311225a9fa1220a15d4569ce0b55d5410a73c54307e9a543ca286950f5d459c152baac6a08718b597eaf838cb3aea78a5e15d28a508ab856aba0a510e538912d42a4a15042d4568ef05296a47821c4896a538514913165d428a548c116a439a6b4855c1eccd97550c5acce943564a70b884aad25ecba97a3045a9c6788624a114e3bd2346ccf021cd0aba58c625216542ba8795f5145b416e73857d3923457d2f664d8839cc108d4e5590a3625a509c8528eb5b48d1ca5d5b91210a54e42a4a18b5ab6152afaea3324e55911b1752b29788d13925eaf8d3515911670a517ece94306094a2722ed453e42ce46b5a21e33c3047d97648c2949c97e10e69b362da14716d57ca56d42958504b98246da56241f6b683acc5adaab9432b273ad219e25e12e898449225b8a3097a362dcbd0e72b4234918b71594bca71450c2a5e348731ce5f9e20b5b0a489692ea1ca5d47d1751e25a56d07d9522fca5504d1))))
(br 55
(br 141
(k 8 13 0x6aad256c56ca38a395b23cfb30c9f1131751dc77254d511e186728c16cd6760c478c30c14bc23cb496763cd13ecb7098ac659c304f112e504e52466184b923344a70b502c697a626687892f16a6094e27e51c9d8b525c2e658d2f1731dc2aa97ace3125049791e4fcb738c7783347b18938c4a86a8a71865085a8a38cdac62ea53a2618b2b4508508a72d4e35040cd1ed630f62d451b3630ca72b6788729692ae0b56855d1af0a10a52d58f5d45d451455d5d2d25bc1af334a2b36ba96aaa85ed9b19b50c3d85b8b5504ad8c33c48f02ea509866255b48c48cef33c1f659d6f19b0a1b36538b791e678b4b3e11e9f8a72de5b88b86aad2515670b72d2abb062ce11ead98618211333d6f27e33e5bc43ad20b696ad294361c50d5708f0cf91e3349f08f33c61ab6a3829caeace13e15a27cef56d23028e5bad250c8f2ae59c33cef63cd3)
(br 106
(k 9 14 0x5bc9f0cd2fd3709197e33d670cf23ca515a2fcef0a30a333ce316950c33c28c679c62be4bc57ccf2465f87384397e5685f96ec58af9236ac8b1230c323c2fc57ccf24c48c5f93e25c25c254cf28c11e6785b8c139c618619de3daf61c61225a41eca508b25c3444a8a12ce518459825b82dea18c1244d301e4a32be529630f914a4fc872fc2bec29692ea30427d232c6619f61828b9572465f890a465f8ad16a4585a89197e498970bf27c24221d1708739ca305a822cb52848f1de1465d4ab97e16a5699e11e38c7d89b8fb60cd38518bf45c21c90abe08f34c9b9171ecb705b9a64dc91847abe0f116f48c8f33c6ec9f066b4e07e9422b45a91e458b714655cbf30d5b09192222e33c9189f26438cb506902c932438c184997f57c4f8cf2465297e22e39c7489f1f414aaf8c308b2fe50c17e7caae72845021c7c9215d4791431c44dc1e469a42af8ee15f2dc9185b8ee4895a0fa2420aa4fc9128c244244af9753ec9b9412b422e488cf26426523344bb)
(k 9 17 0x689130c79762e67594e1165f93b0618d323c5fab615f30c29ccf17619e5f8d30bf10f33c30cd356c176ba8a91a63c430c6796ab4869a6256834d0f05d4c343caa8d329c5a45d4a52aa14aaf97e0b4a761cac198639c5fa6e1ce1692ea87986779822aa51c2b55f0af8ac95f17e2d5171ce7198238429c1f655491a2e5d81227c9f62b6468a2b065b8295172465f8519ce1475cc2fcb4abe3c457d2315f5d42dcba8ef17ead986688d9838cbb2b6af87db061f62fcb39862aa59c2243d8909827d891aaa5b4c498105a986baab62b6b191e0bf48c2b6c196ec5b9e08f176918c36ec60c538af97e3bd5734d390ba8e726e43c2dd5f139554294b5304618ba85f855c93122ad8a72d44c82ea909572be61861922569a604855f2aeda94a2fa2f65758918955da515b2ba55d9504f92315f5ed990c155d550af97ea28d2823d5b57c29c29cef17e9182fe4f8a716a918b74dc48d8f5d4cd3a414a4a89195a2d42dc738c30c329c29c9f3045d86197e38448c182919410b72765691e2f65cca70b538c30cce8a52fc2d457cbf02edbb23d231753c4394528a916aa0ace67829cc30a132a5f85d97b32a2b6918b4a6e2da5a4ac9672ae246ad9632fc2c6ab9590c35fcc48afadad294a1692ae458c48c334ac38618bf58c27d3f2d443d450cf0cf5046186785398613e2fed297e91aea669fa13f1d66681833ec8b2f64ec3eca33447196e047abe7d9670fb44cb1872a6261859c538b738c13e30d5f2b22de5d5553ec779820e516a528c119a4fc146669d65fa5e175053aaa14ec496a67866d755041825d47296e2ecfb0518a9155304568b533c5b8bb39c2b47387d95b51c27d1734d43)))
(br 44
(br 106
(k 8 17 0x4f8334489a60a5116ad8b902e4488f60fe499428985c87f16722c29461c9123ce333cb50508509f647848448513284cf17219e10f1a6479425a8459de08d9a62d478a263bc23c23d3756c3e4529f64f9861162541a622ccd22422912438618ce1fc4599a1a421c34a4211211227eb58cd2ea69a8a28a33422c6688733cf1284334b90a298633424cb92d42d4699320e61dc0c26189f10e16ccd0276469265a8f25297e18603c95b236112b390ea29210c32d4a104784984996a678f927e1fa11eae8b5224a1244244624d30f1654395590d30f66692a1a63e41422547b3ec1e4bf07d87b4dc8927c3ec1d2478a107b224b50b522c2fc4788b334a52dc0f24a83d97212a4885a989069172244a287d2b2c8833c915549905f8552e41fa1fa678f92e48d0b92644dca18918d31f6479221f43f40b65f99a4a93e0b743c6781c457c7724c0b6ab8388f2438670cd27cbf294bb)
(br 105
(k 8 13 0x4391a548a2891264264bd0478a22243d96a0ba97a4c81cc992d54316b31e19a4f829cb533c9f8b98bf1310538bf2258b22c3e43e49f26233cbb0489425ac7b0b3ad617543d8356d57030d5b09f2448915b25c7c93f4e4b70c313e29c2dc16e5388f2d43325d4a293e4499a08f2d42d49f2444c9d204728411c7792a489572d22d2a386d285572d25487333c2b64fa464784f92e0509c22b66693e1229188706694208f2849133cbb0508f61221cc1ec1ec7315d244cf246478830a111e48c772d419a4f92306693e48c2443999e5a94e09514e4f8398912ba2eacf84f8cf2e6ab848ad2c485ad310915a463cb599ea096e2b6142b78898fb27c27ca39572ce538cf96928e56ccf30d1b)
(k 9 14 0xa52720a52fc9c89cb125a9ca14e25ca5394394a90fb0a52fcb51427e84dc5f87e9f6729392dc16e142479f65d429c14a5385391e7d9ca8d856c9f14e749860c1a6e1766250f29c5d4306ba9165f9430b717530c4fc23ceb2fc2ea5a8f697808f2d4a738c29cc316e8d89189f1236252327c979062464597e14e7184f9170f617e9197617e5b82ce9194e246778528afa465f9867e81492ea539869185ba1e04188f5ec20c892949f89f09f0358ce1e45d94a14aaaa465f822c9f0aa8f6538b717617e6196a7499a0a514e2f4294bf04697e5485f93211e3e428a4791a5da7208f0871325497e978918c346c15417ead8ea0fa72825d450a90a925c7522415225c751755156927e3e42fc2a5752d2152a28b48e525c21e2fca94e42fd211451ca488cd294b73445044c8f1043ca72862e671857d8911a504bf2dd5718517b58c2fc2fa479752d443cb739414e878bf37a5d4614be83daea17e4c96a54858cb521e668539e29785085096a3bc5381325a848b123355d01eca7091264b53941c62e41eccd99a5aaeaaa856d232eab487781c4a512a5484b8a7394142ba8b717516e7183da862ba5d462433652aea718baa86478c487b2ea5396aa085646557519b1c57313223cad84a858ca92f4508ab9692f65d4a704c9225a9c678a362ea3125d45d56915265448ce1057d5d312919690b73c4cd25459c3bca38bf2ce9182ce9097eaf891a820d659c2a45d97e38d0f29457c3c4a70468832821eca759c59cb5823cc356c22c758730730f22dca50830d666b165f88795f0a55a43d8e717514aa09c650cb53f4cf)))
(br 22
(br 106
(k 9 17 0x779720fd28ce71a621e122698b90b488b2ea5c94229443ca333c10e568394fb1e234c2ba5ca464f99610f1a657c7895a21e5c87d8ba9232423c87d91e52834c791462e448ca533c14a28cfb1230a3071254489f62469b8cd1e4224d30fb1227893e13722c4389089f33c2463c84f9121ec4dc7710e2266799a13e26e3b84f90e13e4790f34c33ca3284c3022c3d84594a3c87e9461ca614c89553947e94a28a574f92d2489f60c32b44484499a1c61dc3ec9513f32c1cc9c8cb11227c8f244d30e539c2863b84a9f615a244cb3c40ee46c9f9460f91e41dc13ec595f2455d1e219e909a65096e0ea13e5083c88b25422c4f91212a1ac1fca10cb224a514519a5182eab48f211666a42056d570c35aca1132a2849895132908448b5942669a62ba284284a511228cfd0a2ad210e2544f889132678254893349f9e21f21724f8930c318121c5c8478d25684383c86b1fc50471294e52fc2e427ca517513e51826e3d8279f618613c6b0fd1cc9f0e715d27c44c9b98633c1a44f88712157cbf22ca105291e067916509861a633c9316e0e723c778459423eca30b5890abe508a52fc3bc23c8718b1f69b89b97e4f80bf484a122c2849f04fab658d715d56905098633c284b71730d65f8a33c4c112126e19e0cd2449f32c08b48c2444f8489327c8c123c1fc488c103293e528952dcfb06692a0cb27c4a92211e4c9a60911865689f12a27657c5b89f294918cf09f3050f09912a26e38cb939c08b1ca4395a24c334950b927c27c4a93210e1fc3287907928a504aa8e2254a52fcbb)
(br 170
(k 9 14 0x1a20bf28c27cbb2945d45d5430b717e17ebaa5e18619ebaa3628a0bf33cbaa5e46d992a419e15269a361751c2186a29525bad20a10bd33232d571460a734c2844182849f34cbd46c34c5e9323a4915741ce2fcd10d12dc29c5f9522ec2fcbd12321e2fc7398619912252827cbb48ccb0548c32d2449230919225e9a69c88d8bd18628a159694ba97a6786184a96e32a5f9a21a52f4cb3c42e456cb59731312f6cc84c452b32ab88d8b712a2645cabac4833c5d514918e12a41762dc5f8e25287385b97e5c82a4cf26423c264a70d31e24f92229c3eca532c5c85b97e5eb620a93842dc16e3c9960f26186597e1064c94a2461965f972ba830c1fccb08f2fd234e4e5091a364bc6589888925e5b84bc5488d9371a644b3211246d5d0cb23650855cad9a625e5f9231242fca1ad2c482fc2fcc32dc918528eb0eb14229d2332c58ccd91717b48d1b0a117e32d2f5d4362b884486184497e408329890a5154bd66456d5d3a4cd)
(br 114
(k 9 19 0x2dc4fab658cfb0fb2fc739370c5aae878294fb2e2684ccabe31652b9a2c6c2b622469cb0257ca4856cabb02d087e98166448cc195f0e11960872b4cf0cb29432ccd172c7aea1b530a524af95a2f45c8c0b32328295855642e5896e429416e27c5f9f66093918b2ae46c2e4fd272ae839c5fb3656c2b67d8d35ac62c4c57355c091304fb5658107dad65cc48c47813e91b16608fb5758915b0f931256c73b1658c43c73aae0bf23d5f07d1832be529f61f6a1aead285cc43cc7ac6c09710c78679ceabaea5ac2d6c09a530a2d6ba8bab12ad823c7daea1f6a2abe14a4e5596442f6ad85ec5c8a5694cf8565a53aca297e47abe4dc58d0f0ada364e4d30d30bdab619e2fd5f48c87ace316604ac9ce0912dc49847858c8f30458cad12a6186097609f48c7584f89789f16c2894a08f13e4884894e6099615a6989c85299614a6097e7d87c87dab63ac33ce750d7d0c32c61a66785387d986978574ba95a23669aae50c29430c9195a19e5d9fa2ce2eaab8679fa5f813eb596f2ce91996a080cb21c618933046694e25420421cc103889886b244cb17e4f97a1225b8538b708713e60932182182538c30fb2dc5f9432a430cad98527e48c48c1ecfb27c615312b4f1)
(k 9 18 0xd2a1e2c6738cd8508da2b2605a53c409127d1b5a4c10e948446c1e28d92f6f4a907d8909a66085a4c11868daba058ca93ecc30ad9ce4bc45c4bc932fc4bcb714e60861827cfd1825f89185f93e5c85f9460a748ca90a92dc17129c893c4cd0b70ad96910f224ad30c484484b4890942b68ab90f604c11c211b14e4488d952669a60793ec6981ecad0a493e609e250413e6089917218256a461d63f45184f9e250996ba8181694c10c1242be855cd32fa54834ca90a9224cd0a495a292608619527880d321ca913e608879861fa13e7899650aeaca8ea2ba0b91e414339c9199e2fc30ce10e134ca90b193e5a4c8941142ab91e2828d94318f28ccd0c302dcc3604ca9a6908d48a908734c25e5b99a78aea14118b34d5d11b5d446cf161446c5181e4cd2dc334f104f8bf23c518478789465e87883c531286668a12dc624d1124484688678d13c4710d30511e268a720cf1a2788b9265a5254175504cd056c1223c8a157ccb27c2b6659de29c3bc23d5b090aea3f4cb33d230b7045c8f16e609c62ec13e5d815c3293e3bc6948f304345390b7484cb0a309f304689867d855ca72b659c11e284419821427e8e933428e1a54e52f19e609c60d29bd5a5393450f1570cb4e414661a42047952679fa2ec3e40968b8afa5e344678da1961965093e6089f9751751991e4909d2112284368ac8a0ae2524791527e827c8f065196438830834bcc1334bf29461430d212ea4fcd29690569762fc1ec336528ad27c97996146384689861a2549f6099186688ad19a7882b4cf04f99a5d85d4ad0e9334bf0cf15a618459393450f0bb0369c21d2284cd13216e4893e19a7c82dc9f0bf4e4568508bf09f2b59b2a459c9c878867aea57cad09f19e8d8668ad3a4c334d45))))
(br 105
(k 9 15 0x33667867ad639c32cb716b19e5bc7b11b27c4e44fa8a3024a8b697a548bf02a9521d49fa364e47ca8a1452a4e52dc50c2fc264bb0f92dd393445084f91b1522842645549f15229c553042fc27c991592542dca1354870ba96918b0a71b490ad660833ca291e2ea56ca293e2dd1b087aaa112a29d208d29c63cba8baa8a4f99612a12a2d25088785b2240bf19c89142a293e6a99a2ea0c14e55f04fb0666c608b3a72272af8569aa5d8af8bf0bf13e6a8778bf55d5b0ad8a1484e90548da514ab85f8569de2ae67847abe19ecd84795f59d2106a8b64fad619f28453839460b3e5a467d4523c5bccf46cc3023c538b7335690952aa1b4a90ba93e33c33ce555c33c5b87493e152568c3514e115d19610f284c10aea365b8694c13a427250c4f96e2b45751b25415a4a8cd2baca8918c11d257c46c658d886789f55cc10cb2365e827d6b2be5baba19e27cf1060ab2624ab8c4a86336304c7ad60c127ccb5a427c77860a1e9caaa1d214229ccd13f16e30cd10b7046902678c32b446c57cad19113e4c84fa7254a8a09f2dc19e478555890cf504b70b7282568a713e30d1b09f32ce5093044c9f11e33ca130c07b2849f30412a1dc9f2ec2b411eae93925423c3b9ca11e11ec793727cb735491)
(br 101
(k 9 15 0x2ea574b493e668b992218b58c63ca3aba5a463c97aea4b84f9060cd182978284cf13234a4fad60891727285dad22ae242b49822d266a2e2926197e2c62ea6683f4b90751ca609210b493e668908cf16e27ca50cd30c33c61ac65fabe16e14a478394b74bc30c9717e16b25e6194e28e2dc7b03e8a123c12f3048f2941ec4bcc129c25e528972dc19b294972fd173ec25c19ac7b0a554ab8b997f51c5cd6b2be5e85fca130c16cc795a1d65f93e1222e69782452f25c5fc2b52f30c22d6b0e509144d8f08b12225d5f18f334b7058d2f30c4c44b92f1824fd470ae28e2ae9783956f2fe19ac78fe4fc7b0ad16b1312aa97ae62fc9f29c3445083e8a11322aa154912f46099e78825c5f95a29c4e4728fd2942ba668cf5744f8c119aaa8eb15d3f42aab5967394604759391fa52ba22fe1675accf1de2ce5fca71691555ac9f93e0911decfab6dd8a395f2aa5d472abe3042beb48912f431657ce50795d55d17556c39457ccd0cd2f43ac48982aa93e13e4c8aa94729c1d6b58b7ad22dead8cf9691893ac624fd57ca5694272aa84e5552447e8a38a398219a9f9755a41a53f4b90419722ec568aa932488609421695fc7799a29d5d0d50cf62462c9f57d8f0ad0d528451c62d6f1891aaaf82855b5d45d54917559ca548523)
(br 103
(k 8 16 0x1d69785d89746c3556b066a3643c2ae2aecd854942cda828d8458eb43c5d478ad62d691ae662ca70a906a99a12a549422f67391e07b23c758bb155175334738a7504284831e2a185ed0f0fd48c9794359c0fd2ea4b815a4bac612eab8baaaa54a360bd95712a554a919b0f64bca707b10e1ccb746cf10cd9823acbda1e2f6739c613b1aa18214e27c41abab58aaa369185c8ad39cef08b85285d9aa2b59b1d657d5708b15f34e2aec58d60908a562d5f14159c62d5715f58c8f3f40a166c8b18b3ad2f0abb161262ec1aa4a91650848d5d0c157cab91e1825d4abaaa15f4843f52359c55d635acbf)
(k 9 16 0x15715521c1f63d8a551c43d1727660848cc13ac0ee25423c7b07295a12214a7e92a459aa244459ca294979065485298227611ec18c1a5e4b85acb3a5e499a2344971412a425cd54ec7f05494a3552f041a5e6089ba7e57ce311339c7596e0e31e24dc5b90f246538ef3342dc9f0b714e0af8d145c3447c96e16e21cd53ec2dd410cd1aa9191e14a1234e45b8c13442be5b85b91724657c8f35466a1e1aa7389f0e72d67797622e089142baa462d62eca50870a916927d6b22e24cc115f08704a93eba84795b295230bb45cfd0930935ac3a48b2dc22d2f0304874bc738c597b0c156d1738c22c5ac918aaa2e39cc105b86094a45c8d1ce9c8548c119a10e458eb4bcd10fb15f0af92e4fcad9e24582b4873942421164394227cc108709513e4c9761233ec0f27189339424cc111713e48cbb29408d1ac23477091a1e3c9762be5ac919165c81231e49356c2d6468a52ec27c2852322ccd354bf1232260c13c4b98b3a461673f50f29c23c48ca74dc2723050f00e26096e5d4fb4bc182244fb26e1574dcb3a1e4789c9231453c446c9729cd103a5230a543ccd15a2a429412f2948d344c10439824bc7daea7783f4a548ce90e95d4b591e2dc9799a19a788970b72a4bf0a90ba9825684baaa7389b8fb17525c3bd233842768790f25c738f12be27cc117e1de29c7d8ad5ac2fcb70ad1ce17b29d0f16b2b259caf9f61d65fa5e13727c2b4ef17e9c89195b04faba43c59cbf3bc2545f8a910f2b4fb097182539fa14e27c3c49724614a2b45ac615472c659ca73ed1b39423c3d8890f910f10f3c45f9161ca488879765685c8449f61f65f92e1f623c23c7da1e10f26e4792e05047f2c67d9ca2d66695b2fc08f43c572ea484ef2941de3c877a1e0c12ecbd95b4dc22cad97e25c116569e24f84b84b93e05f95f25d5b3f427c9112126e2fc2fd5b33443c56c9f304a1354c3)))))))))
(br 220
(br 77
(br 106
(k 8 16 0x1ca664a492114512114a14a5145cd215d55f15f56414a90890857ca55d4b51fab1b0a15f51434c5f99a316af9831595cc9db1e276dd9376146643345a8bf2242d46694a2c8788236c792e489a205919a555991592be3c585091345631570f605096a3355f294a1a42b48c482d4e70bf17f2dcf126e185704d6ad2c195f27617e24c9d85d55f30c3bc4f89d97e2be61b361861e25b89f60d211451751b139cc096a5a417557cb55542feaf8668e5624bf45d5b05fab65cc56d6d2ea2d233417e97939514908908cd5d55f0afa42b19f20bf5d42da62d390b49212fd7f0bb17f2fc242b9996baabe2ea1222ea5a8cd58c3345aade2c6b4aaa1b11835d5632daa48b49951392d230abf85a8a3242ba8ba97f11e5db06242244728cd0cc921334a11ad30a524b56242d29b8b49754855f56d23)
(k 9 16 0xadb322de17eb18ccaae7e82dd6302b52327d5b46c57cada722ea30a97a2e2c615cb70e9234558ad98625e394c496927207b614978c35d5552d43f4c28c2ad23954116a978ab34e45c5bc6155f66c5cca4aae2fe242af8c356c55c978b4abec58484b4abeb197e25e2625684b858d854bcbd0ad17a57d8f3c432eb18579755fc0b52bd475cc0e9316538bf58d6f2922ea2d2b185d5631755bce5554312b998b57c27c5789c97557c39478afa1e25086196a14215e5a8ba9cac4ab69199612f3c42942b25a48db0a2dcf12141d42fca509717e39c855d45d455ca5286908d28246ca9a52156d16d2c656cafaea0a3295590548af5cc245630da294b4975555391752c655c2dc2ae529963129caaa16346d85139564e53444dc0f2479311125f8b485f8509493ad751312d52f12f2c63163325a58957c2fcc584f942ba8b19561632b6cc94948ccb14115b48d1b077a462b60bf56d2352456dd51f208797556cbf061aea57c2442fd0f56cb1a46cc88795f332a282fc5a8ada4658d7d484e91c10b551ca2821eda92116a63d6955c514549630b1a1e3c5575b426ecc94532aac875a921630b1850ae6a394a5145a55766458d495d4fd3345a4ab8a396928625c91aea22e55d3104fa862b69185557516950c2bd5b51c173284adaea2464fabe658918214a91752f45a58f05d52156cb523c31eb481ac61a8e48c23d8356cab8adabe56a720c98adaaecc99a6049c843cab99aba8ad8ad51432c51464cbab0a0f6514c4a9209f15e3d95f4855b2625a9d22e65bc60c48d6f51c2d22bd470b785ab3e4f8c30a916a5d42d4af6252356c302c193b12e48d8f0ef18f27d5746cd3))
(br 55
(br 106
(k 9 16 0x1dcc30a515a77855c5a52f146b997e292564aa95f08f58ce30b550c2aa5642425f8e357d7f2ce2be28d9b0b398338c5fd630c315e9b85ccc1ace77b7624245d432ac4fc2ce306af92328658c9123c59cab871abe58c2ae9b95f5cc5a45aa261ce505432b41672947119b44d5f2e65645fd5518355c2d56312359c792fc2724288d344bb15f0baabecd96716f2ea48c56434d5f5a5832862de2d29c93f1a660457c7eaea2d23e54509115f2b4e55cc16e43ce52723f4a1ac67d858cab95a1122b45d87d9862bcd10fb0b738c679428d86785d9492aa28a5a42d29c96eaf9633ec16e4482aca12be6785b8cf345130b74dc04ba8ac28f959c5156d18f2aab485aa864fc28646ccf25e60d631452d22feb1abe718af96315f2c65a8528cd5545188b95f19eab8668bfac6b48c293f5142beb48afa4631252a425fb16066887a428b86696918b2ea908af12130a30ea496a91b122725fc24462c665752d2524cd16a2d217e2ec2fcaf48c2fd17050aea142a498690b12cd82feb1b0a30233443cb9a8a38a515690c316e2fcf1664614508614a13c4668b55d455c5a8b9a8aa48578a30855a43c475569244d10b704896e698579863bd2160c4844dc5a9214e45a57f0ad0ad2dc528a126e0bb4845ab4e5fd7557d5b)
(br 104
(k 7 11 0x8f22c25cbb2761e2394ad0e70eb19c4594615214a908e550c2a4728728f12b42ea54aaa0f125c9f8c593b1f62ed6917e1467590a978a089199a5545d4ac9632ae728b19572b27880ea2e9520b1ada5795914a42ad28d82bc28ada1a531ed291b56ca195ec4ad22da2fc8d0bf564a51ca05b5695cca1a8e59c5a5631671f214a618e756d750b98b3b125fcc79465d4312c5830c910da3957f18f5d48f0acad256cb755539)
(k 9 15 0x7c9ca14e1ca56a722dc5a472a5e2be58c5f9671c27e858cfb2ce23c2c65396739460c91ab68d859d4516a7498617329c2b4bf1de1ca5a4ba8514af0ba95a14223cb528ce71755042d4f150c2945a8b70c59732b65197e3bc3165194e05a8a52fd8b0e750c48c528b556c8f1632e6156c59430a38f95d45155f32aad95a9c89d9670e358c3bc5fae61ce505433f451456ca28a196a17a1632da5a5412d4e323c142a0a2617a778ba85a54162cb99572b63bcad061d9b2e6b485aaaa62cab8c38a1b5e44c336a0ae662d6329d1b33c1125b829c5f8c48c4ab62b6ba9d24794313913129c448ad9d25b85b8e955cb50ef0830e923c5a428ec291a5045cc9f29cb546c29cad8214a297e31653a7213b23c438186a2ace19eab94e8d84ec8f13b19e538b750ca90485752d44854513b0b51e20b3986baa42ad98b1755a432ac5a62ab88f66c5d5872ce28ab985d55b57c2ce5aac62b6ab8ba9455a456caf95762d390b6a6235e55d6914514516a46853986b385492318651d5b46c4fc4c5632b627658d6917528a90a86569a619905a4b72255516a28472aae0b529c4485a84494e8d8cc94214251aea1422fc1c15a5892d52f09f8ab9d6224a11d6b493b2fc2844c4bf2ec578a71de1312fc07929c32a621dc4787d08b225572dc1a6ac8abaea5151b2142aa2fd5721e1862fd2302fc5dace57d230a32ae43c35ea49952d55b15f0bf56c62ca73e57502dd5b43d4515b0adb12b79570d3515213a417f2fc778b19c60e317eb1ae6b686649bb4a655590bf889664b18c197f6d4b38d296a19960d455a411e3a4204a12ce5285f8eb2242a450baa525753f4cd)))
(br 33
(br 106
(k 9 17 0x16d2de5acb995e0af2856904f95f30cba96b2fc614c321c614bb05f93e17e6594a1a6568ad8afb16292b992e1852ec7cb1e3c87d8568adaae8789f097a1e5782e656d1b17355d9918f3e4c28c78afb0a13e65ad6699222be10f1e40bf2be3c9767c94a15e688a282b4f9302ea81f656d5f15f5156d2b2555990ad95e2acd1245390b497e10f5d421eb68448b75d55b0b7ab65ccbfab210f38c43cbf58c56c6d5632aa22457c6ed5b5d5696642b657cb6860d5b5d5995146c4baa926681a40fe43c791f456d810ab95b5d4c296b514ad10a0895541c54103ed5f2b42accb07d8fe282b597e3c84baae2b65545d55f2b219e2fd5707d11e3ed8143ca50b1aaa51467c3c94518f2be87aea35ec084b95b55cb90224b9aaac285cd851555ad45145173112aab322aac48b196b10f55d8116b564913942bc7d81acbf0a511e5c848ccb1f66145c9221724488a0ca5082fca51421421632fd852b2578b21815bc2be3c81e55f2e57515f5ac17e52aae564e50fb524fd08f0fb2ac2865ac2455f2fe559961132b650c912bc3ec2dc5a4c356c564af9961964dcad945614a494229225c13e4499a5f8ad8ba98543caf85ad8551465557044aea344c09455a455d492b4f10b5abe2e62feb18295855bd4903c54358c48c284c2ae63065acf156d810ad9450d2508fd0aa2b60e2569e21a625c1f248c8b1a625cad1e419630c5dab63e82bd452140b99af57c30d5b284af17612e2fc792957502eca555c2b41a4a10214a12bca556c488c2b022d6668294bf15a19634e578cd2855f5a521)
(br 170
(k 8 12 0x698bf1122fca92dc65a8a6241992366795238830ca5172748528b90a518f4bc172b194546ca95d42a41868d8ab8cda8a6594a17a2a43445fa5e1451752f4d31a22e51b12317e2ac31255922102332489752f4cb1740bf2f4a711b0732dca90919961964b86596e2ae5f94a389ca19e30c5f833c5d2dc11e578c30b5986558479521225b9a205fa8a5491a10f1544b86d0919c2729751525e838d9b0729962fc2eab595f30d6718917530c67865abe31257d9b66466c2d2658b76258f2953912f04f96f2c6658658344cb5a58f14546d75048c9121e14ac4b321a5665453a4cd)
(br 162
(k 8 14 0x1fa46cc316e3a45d8619962be2beab872ad65f94a16e2bc5d4749a6294e107d87888a57ccb08512221e4099e1e224433c7b186488f111420415e3d922c79a62ae31eba8abade186b38beabe1f62fc78ad6728af867aae56d490beab619634c67aea05299633d6b2eac2a425682b4c30e70bf142af8f133c2721422fc75139214b716b15730cad0b713e33c61a36699520bf3f4ba8ad1d22ce2b4ba8b39868797219b31e6584f84fcccad231ebaa5e2da5d56b21434c5f9d22e68d838cb3a1e1a562cbf3f4cd)
(k 9 16 0x284d30a132c3f4658fa604f103c83c8aa69a42568789a20bf1962f41e4e927c5599a2e5750eaa3615a3442da688b90c3384b717e16e15aab863d692ae8d9a60bf3f4cd5d4a90910f12f43a4cd0e12845cb4a37a1491fa568618d32a42a4d10fd11266aeaca8ea0cc99a3f4235395b43c44887e99aac82c655d395b4ad09cada5486891b0af17a284344979962a45a49795a1a62e6678489968d9e20bf2a4659fa4858516917a3ac2b521073ada2b4d1016e3497a27ccb02cada1f43899e16e4bc739a2788738b696e246286738ab1e26782d9a60f219e788789a62425fb2a54855c6795252432c7d2842bc508af93e13e332509d246c2d24f8a4881284cb07cab62b65258b2ce5b82822045ead2659491f25599aba90a0bf2141525f8b687cad2234d10fb0af93e3ad2332c2ce5795f30d390b49a23ac5f82dd4108da82688c317e548cb5d434459cc30bf1865b856cfb1392ea918b4abe658a18ba82a95e658349a2568624619f613e919d29081867d8cc8b185a5932c6a3b0a918ab8ba98957d2102c6c2a42afa92504cb1410ef167316b1a460cb62cb982fd2159d5f0bf43ccf3f41de29d231892469090f16b12156cbf15f1172fc5a42f57515f11e75a461893a52132c2fc57ca09965b91b0b9850aeacc8cc8b39a55042fed2975196b4ac60c5b325f8e30c4a4662cb1996af84dc2beccae6d2ab234a90858d75524fd334a50ab830ca515238855db12b467cab848cbd3846246194a1231fcad4e57d1633125f549071b621f6659431433f417eb98c5a1e19678aae0f155d6b15721eb3843d7d15a15732c2a46ecad34c46cc36c49cab6c086659d0c31727e9810850619f67ead614a3453956431e4dd5f11b56c57cc7ace0c5a82524a18fe292b3865abe56db116b3ac58d0f091838c568a71e4cf0a730c5f867952b18b92d60a52fc59ccb15a2e55f3f45049b8e718b1d656d0f0bd0cf384d315b3c5575d4e5))))
(br 66
(br 180
(k 9 17 0x4f8a70909fa4bc4bd451576242ce97aea5f8a394525e778a28514a946c14e28a508891225496e0a088d13e8d85496e53861589284b5027cb518f514af12230a9895a334d302dd1b2a42a53919a08f244578cd2d45d423c569a65e82d52f2ea3f45b9392fce3034859d852446682ac4f8ab62c9f3356d28aba8a2b0a50866d1728e48c515852944507594e2bc448b3844a6252828aba852b12439420b6a8e4385085094a3c9590a50a51ec8911425e21c45244b516d0d29755b4b5056ada4886b59331e12f2b58b5142be63cb5a8a5084f94131228acc94a0b5194ba857d131563aaa39421472bd63334810890668ca4c44484494a17e224612d42ea46c693c461446cb5244246538bf58cbd055d992ea52963484cb13f15f2aecc9631874840f12f4ccada16763ca198b2c6294a907c952de89799aba82245b92f335a50d2b1627232c8db1e316baa8a08751459c9791b2a49895908da8a236549222421527e91b2941de488489965eb0a28661c236d7b0a1852dac49420fd362c29894c45b49c9b116d624deb1630a4c5d51210c7a625b4810e30ca4881145e9962fc89142d28c292f15b62567097b0a64cc791b5142a45e8a524261459d450bd335752d4cf1590acb4a11b19ad2b3a0b7695bd2946956d3aa37a6144bcd2adae2846c3e4c4a72529590cb335b512f19619a52866b7a2b417e5295225e61cdf98f0ad1527398918531ea0adaba9a20b196a5081a65a8cb156438bf5142da50ab21a429489021cb19425a889244246244244ab32c33433c244af173514cb0a528a5f819e32c9114ab6863d752d646d4516d565852841222d4cb14a2fc891141223ecb714a14a5f833ca11de2fccd0bf2ec16a0e32d491284564b697e1422fd456145905b9461225d8488659e22fcaf34438ca28cd0b7284f9091067b0e5082bcd10af9962fca10a1614a5484d5)
(br 186
(k 9 16 0x67471cb69a93ec6657319d06a94a7d9af1853266bd1363c6c4d28bf196bf9370294bf28444c3a57f0e95cccb1a233d2157c50432c3c4cf1ce0cb17e529aa90835414290abe504a52d42ac5a99a19a18b334b514232a5b4a9195485d518505b9f66aa1eb1819a5fb1650c7797305e9a6284f912114363c33d9968417e1f4cf25c504879371af2fca50b51832dccc8cb3ad5702f4909f624291996157664d30cb2fc6785d834ce92d4c196b514669422f4334bf0f128e654cf0a492151cca996e88d88a91ca0e90cfa466596a2a5490b51429083accd6658901de2b996918a134c8f1c6668779962fc8707b24c33415e3d9968b8c58658f650ccf0bf0bb17e568568bf3443a4cd17a17e548d213934ca183bc1e4ca97e669d21233342b5211e22f4cb27d9b0cf0bd34c509f227234cc28e517a19e5489c9a228a5a9ce13e0f217ea29390bf246cc94a145664a10a316e78833ca11761425fa420e92945083ec770a11d252b0a16e625492d4d556c5b433ca90a92fc514cb1a212f2826589190f33cad16d2825e8698978509aaa28a299e5a848c3d9960e532cab16e1e2678679522f47d05ab6225e879210d4a426255b02f521142d48b557c5cc25ec29212d41ec9795a18f34ca9514af05f857cbf48c0bb0eec29492fcb53545ac2d46255b48c2d42ed2157c67d4132c2b691890abe16aa099e52833216ad8a46c498f2d657c978b70791123c45099e1aa07f48ccb2ac29cf933567)
(k 9 15 0x272468cd2922c62fe3aac3ace1fa3956f344528e515b354a2ae6cc9a919519561cbfb5a0c3ace0689aacaae6ccb4204c4fd1933a5730eb61c3f56f2b6ccb4a32a36acc80bf6fd6f1cacc8489e2d28344a51ca2f5396743ac57cb1b6212f57c46d672de58c5656b3c4294564f169457c294294cf56458cd53f41aab1852ade19b2955f4843540cb5cd2f1d2af864ce956c0b535465a5e3265cd1b59c336658d50d35cc354f109f8e932c69abeb5a8ac287046b595173754354dab322c666432cfd6155906d5395655f1470d54bcab8c2abe5bd456441950cd295991bd1fad886795b18557caba4215272a92c486a857cd525e0a148caf9d2668ca95f1953c557046d8538a78b7a1d2d289189196a1f648c624b561457cad0b3838c65902165a52d4cc99e2be332ab9632a46942be91b32668142c497f2b20bf5fd632aecc8afa926a9fa18966421c548d114a564ab96365414a2dcd117ad28ca8cf98733c11b67ccf2c6ea89199624656c2f4a5694b50469a20af344a50911a22c9aa9c830a698bf0cb262408c2a921ce43c55d5f33cad12f27255c7496a35631e30a69d5f66434ec28b22e660d4935446c9794915f664cd1a530ab584388927e18b43c43d8f1e2226af9732d66784e4d32fca95156d)))
(br 126
(k 8 13 0x5bd9914accae6d29956d45d8bf0c597ea28b55a421e778438a52fd6d1570b557c57d4962459c38c5f8eb176cc9495d43acb73341ce5c8579c627c3ec498918a11124597e043972529766a8739230ef246538524ef5fc43c91ace0d52840f22a4e529cfb0fb0fb48c59d6b1d65f986058d2321eb994e14a282c988f0f616d9b2d49d891ad621e5cace152316c28a090f2d2ba88dae657c43c62c9d96ab39c624677859d630b50e52a45c8b194ac58c58a92e659cba85cd5f6156b2fccf)
(br 116
(k 7 10 0xbb0c2a8a4885d4a5484d51722f40e713ec2856c9313eba81ec91484d30498af17e3c8892957527214a909aa2ea48430a478c297d4855b1212fcc32d40f64f8578bf22448ca70aa97a13e0ea53912ba8918bf0bf1c68794a2922944496a0ad93e878a717ea28be82d57d1892fca5484cd)
(br 141
(k 8 12 0x2ae1a6b486d14a385751865a85e8a50a72d4e50bd16a78861a8a2ae3c41c26996a2aa362c29890b95d4e50d30c49222e4b55a411e5aa8a2e8554b49452a4514910acaaa5e86894a11e13f1e46985d29cb54e44894e284394b70b516a5294e284cf0729225b4529521e23625a838cb54e4295752f429cb38fb11e618aa8618a9294d109f15230d451c45545a866d5715763c33d635d463d453342842845d9220d3514af0ab1727285099a15b19e614a13c433c33ce30f10af514a12d4d5)
(k 9 16 0xbd58d750bf3342c6ba96a0395132d4cf06796a284bf1a219e548e20ba96a678439631525f8ba0e32f4678e51c20a92fc33cc32940da624b5aaa0af295692da091295950528c31b478aea2ea548e534427c97869b1231239ce30cf2fc56cc32d53917509f07b33c48491284b49231f21f68784fa421f219a4f90e2422d68999e5098616330c9089081942d9126693e19a468b59571e21125a9210c313e27e438c4a42669425f84f9760cd27c2842fc30d635a45d4c593e51439c5f9ca5a97215733411326e484a109f2fccd30c07123c22ce333c13b2d6b19261f63948f2fcb503884987107155cb689f090ad655c8d1e4bf1c65d94a0b9122729992d20f2ba8ba8ba9ca244a185f8bb5ad45079145245210bf3c426e508e312117f2464797e2bec4848cbf1694856b334122ac858d132ce23ca19725a9560d89ca48848ad2175394b9066ad250858cb4afe3c42b6508f15d41a238c914e50f0cf08d14a5f8e30c2aea1ec56c71ad25096a1863bc1f297975286438614875ac172b98a163d450488b5034aea50ab62eaaf8baa920a15d545484af3542fca50ea5a475aea31e25eb196a3c40f155c5a55516a53859d7525e5f99a0a5624e518f514175294a90733945f45040f270a5e30d751491cac496a13e788e21851851e450aea1a619e384b52d2548f11850a96642458905a9522e57539429c5d4a117ea28ba14a172564ba82fd0f122528b53941e4394b91420d3284910bf13f284b55142d41e4af0d316a48ad213e2e4cd02d4892841ec44ab633cf13541aa51491046945154729520e5554bd06a9f60a93450f2942a4bf0c494e14a5f96a9c82b6a28ad96a698624b533c52829569344668c285285296aba82fca55a4d5484b7))))))))
(br 231
(br 55
(br 97
(k 9 13 0x7e9212c616a5543a5456b4b18fb2aeb98ef1574dc48cb1afe24613e246bf9363ec9b8919dead8aead8775ccb1b5e518fb2e65f8b1afe0fb282c192359c3542b51b44c3067d96316346c58d9b29c4e5372bc2daab89d89c9f646c91ace1fa14e46c47ace2fc9b89c8fd30abfac6322306d285a9455f44ed550e92fe12a7e8479af2d49ca464dd5b68426eb78354fb2e21f6c293758cab88d8978c127248cfb59c2b47e8c19aa5fc1222d5852aa1366aa362da9cab6788cd85f92160caf11e918b696f3adc71636bcfb2ce32211ec189c8748d5485890bf2e2614fd56c2fa748bea729b85f95b2c64dd7f12f33656caba26af8af857cf9396af99b6142bec2aba33c484eb5cc4dc484fb58c3ecb1858d475cc5fd5f0d54dd2315f0fb48d671130ab9de608c29630a557cfb1d6c186743c5af60cb897d0fb69c3a4336d798313e478d796eaf823cd31e2a393623c5087e9822b44847e9d234e08f4855f3126a84796a1aa0673f4cd08f2e25a97e1de12a6a8bf28d2319930634e66c5a8788fb60c2d55f3551356d75)
(br 106
(k 9 16 0x9b16746c26caf9632ec46c38d8b1765688d89b3164dcaf0af1472be4d9371765a8e53ec8d85ab1627c554b39462bc16a4d9763bc1672ecc096a2bea28afa425f94a16d2aec196715d05a9c62fd6762c34438ca11f61f64d8bf58c485430912ba7d90f26e57caa92128438c4dc9b18b1365f96a3c5851631471ce2fd7326e22e51d5509097e3ed5f6bcc102ba4897628a518c13ec2ec254b734c4dcaf0c58bb0a519a908575b333630ab9a8aaf97e7c857c738b716a2da514bf62cb99374fc2e617e1572fc8f62c66d4322c62c58d132865d8c59630a0ac6898ef46ccf0c491343c5d5551e21fa4e4ba826cd317519a514bf4855f09093e1873c4644fb17557c23c57cfb2fe8796ec182bce6a1e0b73ed9108f2d428cbf0bab36aa8665892425d55f45c1a60f64f96a2bc778aa850857c8f22cb50a31a6568af33c1a63c5831af2be644fb0f155443c5cccf9f61f6d78b9aaa3d96ea3ab60b5074ada604ba93e25c146608488cf2d457c57c913065d91ead84f8e73ec2bd370ad17528cef02da5aab64d8baa6e11e2ce604c898532a7e8c58c5b06bfac63162be4d8624cd175294c0ab6908a32fd23)
(br 104
(k 8 16 0x5b8cf0b70b76255b1d60f91cec888d0cf3c4aa94150c57455d590e75d4294a191a2ea78831244aaeaa98217312315eadaaa2aa5b8515833125555b2dc538a297e33c304eb10f0bfa1eaa96716e5d91a11a5b4c4842b227c85789b1d673a720bf55c38c304ba9f6145316b697eaf8898a717e50d6f0c10b7176af8a2ab2b9862d752e6aa85f89c976b386150f58d2f0ae82dce51475749c8d08aeb1291aaa2aac892216767cf12822822b669aae0aeaaa91866a8215b33cf128c25e2bcfb5151b)
(br 105
(k 8 13 0x9d98314e0c5ae6989672b45f423d9b05a95ac4ab61362e656cb509b554c12424f96a2a4578ad51c29c5699e15a59d170b515a9d82b453afa5544f982a1856cc08c29a5574b50b5334335550c595b33411e6bd5b2e62b6b396aba8ae8b395b2d5bb31eba94504faea9095a2ce07c9824c4bf62c4ec624c1a8ead8608a3ab6b9aae19a27e5a85a9752aa60a86748538bf05b4a93e42a462ca712a4690e15e5e81ed5b2b42ec17e43ab65a823d2338407b2d48f0c129c176538b52a45e8b18b528a568568b5254910f90c157c30eaf82f5470f627d9b306ad856d5f15b51cb1a464da721762cec08aa9820cf5cc5ccc12b6312b398f55c2ce789393022ae17aac9ca282ae8ad89dace574b9aaa48862d6f2e25ccac8c3a7255c62c89891ab60a72dd73574b51551672b6be82bcc799e27d735151b)
(k 9 14 0x5d5552ba58c524fd242b18d2aba34aadb7a30257450d7115d5b44dc78ab626e62cb994711756d7569c26eae95b2c6398b395b2c6242aea721220b3a5e438af43d5f0294a71ec18b63d5545c2353b13b39c63cb381acaf16e2fd634bc2dc58d2f57cb512f0aa982518ad93f2d457c9d8ba9554bc4bd312bc50c9789f1827587189d95e2864f84f90f23c4bca72ec2ecef13b12362d5f17518957d5b17560c57cad8b395b555170b6afe5f491a76748c18b98bfac659c2e6c4abe11aada467e8b38af98b5b434ac5aea10ab79732c69797e2b63065389da6e0e956cc58afa2e4bc26c7595b60c9d97e17e17e978c595b5d47496a5b99a12329c7789f15e2dce115b0af0a3176738aa8e71325a94150c2865d93b2b6568738f118f15556cb38af9732fc538ef55cc10e32ce16743c3367891e15a5d4ef09191a5fab617e29d730ba9e239d433f458c57c3ac234a52fc53b162aaa187899b2be23c7785d55f0b5624bf56c29d734e40c5afa5c5b11fab18c586159b58c2d56f55450461d553162c611e2d4a119b2c653a86302ad9e21893bcb198b48c30a1852d5551412859b0ef48d7346ccf)))))
(br 66
(br 160
(k 7 13 0x2ed235d56706696d5d465abe5bc354196754fd5c414ad8862db119e87887b22685750f12ead2ac60335993ac19a899f2baaae30a30a4885b99a196196668438a713e489960a332cef17eb5862cb53f427c4dcaf0913bc2e65799631634e6256d2fcd548c61415a2f4cb17e0af32cb50fd2d666a4639c2ae698cb2dd310ef0cd2fc2d4cb1af5cc58c6c4c2ad65d5130b998b32c77846d8b44c9133d5d)
(br 120
(k 9 13 0x14719b5ac5cd670678fd19664d452fe5ad5f17f58caf98f59ca48b3b3218557d9129263d8b31ea28af99ad88abb32ee8af8abac650c0aa6a99b56c4bd6707dbc6b5b4256d9b1633ec1aaadb06336ab98f2ce31628ac29432ceb5ba21af55c3b2aba922aeb7890ad625eb3b2aba8658af850d7566c4699a09f5d4738fa19e1fa658a316a19a5b8bf354362b196b6541aaafa8ab889c8304d0aea34834caf19b33c7b02c96e16a678c193b2be5f8af3546b42dc678bf35434c6a93ec3861d5f2ae738c78d2a8e28e60d910bfb0a17e67b36316738678d54ec28e6596748c2eaad8bf93962c2bc32c6993e7d87d98b2fcb3abedf89d8aba8e4e4ba9492ceca82265b9a624651c5e8af92323c27cb732c2dc4f94e2e650c57ccd9966783349f19144cbf5ad6d0ce92235461c43d7110f395bd1996d42fc6f4d116a21e60b2a16d354da99517a1965a99d4e446cc38244d56645cd2f0659aa7e8c3ad6c28c286b5852e26d5731856454511b3063b6674ccae62de332b9b2a2e625e9899d286c3860ada2e658c97b0a0d13ed6b69559)
(br 210
(k 9 16 0x32a39c9b9430ecb32b98db8ccae6c19f634cd38335b760cc48c48eb6655b0cf1f2c7839c9baae63d6f0699236dcc7ad621eb1872d2117f7946a5991b131e664cd57d750a39835d4514699235ac196978e90f925e38ec4945122f29a957c43d636144e4cd8c8ac62b62b6dbb520af51d990d12426657519b0409fab19456841212d45e9ce31687aae31e5fcc281e4a509794af4a7234e7149c92f6443829cb5a0a530a24260b366fd990fd0e34bc3ecc59961a625e659d20bf484ba982d0abeb689c8e50e90cf68416e55cd30cf0f611a579961d227e48ccb16f33d8924456c6785acfb2be65a8a12332d312d44c432c142b59f62d66993709b14e919222463162d67d8458625856a55f142658e70fb0a139ce3484c10e70bb0c5a725b8c1234d10b796b48c2d45fafe2465ac56c5f9fa46cd89a15accb48d9b1f2c58675230bf21e2d58b142c4887aea1f216b3bd2361c3e4b589199966d7326e3361a162cd797f6247cabe66aba2d625e898578c28cf8eb3042dcd15ac3f56309895eb78b593925eaf9f62c62c68989cab68788994339c9b84e4d31963362d6af93e2dcd68305854bc2d666ca19a657ccf097b0a4c4e75cd59)
(k 9 18 0x6c4a28246b88b8a62da8b8a8aae8b8ab22e23cad09c137a75435eb8987382564574d7b42da861db528ad4ada36a242a495d624484e88b88ae881091b6230b1266848c3ca9095d66d6d68424666b522925c5451a12e2152d8891848d492e2adb1252aea32a3a26645acc3b42332a285bc9193f62c6bd7f0ab8cf19a2dcf9182d892162d7317f12362cb9ac62d6d0b2aae86a9a90b99aa57c90b323323329c8aeab22ba48da16546b462d99342a2ada1570fb5acb9b2ac4857da11451932de60c5b5732feafb3228aca86856b1a160c57d732fe15766455cb6b162d661da10912e6ce8d4afe6a868462d235acb98919375fd955745b46844dc6bcaf6555d6245b42e6a296d2becc8b6b526840cb22521624312a48c4832d5f19ecca42684a50cf1995b4a915f0c4a92879373357528424235aa28da9876a46849c9596556d1831a1514316d0b6a1392ae24619ec3ad6c5839c67b62b985ac9ba4626ed084fa625789b857a46bfb2aae857426eae8b6a42c5b2ac48da8d4b2a17ad08d48b1b2a26e48d8912326ea49a133452545060db5524d08a4b1252aea5abc21431fab88664d52e21bd332b6b0aad8c28b9b06a28738caa8e0a12e29189097145c3ec678cb16a19a918d351d5b04855b3eca18a10d52d469ad6ba81d673873b1eb68a387cb1eba8b6b32ab8e2833248c759f66bd6d31eba87eae20baa42b68b69fac286656d2ea668d69210d371433c7d8cb5d45d5711750fb4bd8531ea2abe1aa1a633c284659431f63325f9aa33268a8a1993542fca53943445d8d319e16a658bf4e4664cd56591))))
(br 44
(br 106
(k 9 15 0x46848cef13e3c8af8684ad8f2a292115b2be43c26d2326e6682b64493e33cf12841e40d2789210d09f24fd452845296b1e55b21c9184485ac871e49f0872544842aead92109f48ca122c2244f8870b652819ca5047ab619c890fd48c9b334bf07919e27c1fa3949c94522cbf2e40892b6a294208912127cbf0bf26ccd10f0ae92a30a6640ca448ad93eae921284d32442aa2b2c892a17e529ca04889556c7b066ab6244c291233cf12dc12a5f93917543c4882dc4f92226413e2dc9121e46aba14a14a87895087aba468ae9221369199a19e10f1f6c894a17e919413f42ba468ba85f94ac8a425d89c8a10a11f2295451732fc9b89b9b13aa395230a1246248679e22b626e3bc5b4bf0b6a82aea467e84a83d92227c528a10ae8c1a722e6baab6614322ad9f233c871132fe59c77b1e22662c2fd5b08b38d6326e8783e4a10910f928457ccf6442fc4dca12940bf2857548c624342aeb2a644575451456148d07b24678a425785c54722e13730caf1af322224574614d08af514a11365b85b9172fc51cac8fb27c0e615b24c4688b9363c97e0890f24d87e9452ea508bf2dc56c9b8509c615b1acbf2bc292284fb17e2be56d2127ca507196e1f64f8bf11e9f84d8624d315e15b2bcc323c172579ce2da614ba9a10bb3ec9f044aba2ba282c2972272528ba8d08a4aeab19395b4bf48c242244a115d068491574a144c23c284a515d2442e25d4930f62be45972718448b18a52423c8710b192611223ca51ccbf33cb5)
(br 141
(k 8 13 0xb715e48c970e55042ec8d0b73c43c4918b733411e5a85b89c8fd2bc2bd6713e7d8614e516a7883ecfd13e29d2330c2ae728fd05557138c13230ec4aba8982827197228573141155624b98fd2725396a1d15ac655b316b5042d59b5cc58d8b29cad855d7d0d8b0ab197138cf10ef04897d33e478c496aada46678668555a109509957472b3216f17aaa83a5553340e25e941575b10a917a9c92228e5ac16e668c19862f53116f2ba5acb6853ae667aae2de4e49f89c99e13f2dc38c624a733c34236844c71139312478e962c9f0912655d056ce9694c785755b4e4b795e5a82bcc315b27e126538ad8ad8f65796a13e30cb7514d3)
(k 9 15 0x918689f233c484cc85eace618b385a8f15b434461afe0d327caab1614a2f45c8b50d327d757441c26185e84f9232d49f9a63aa674ba8bd3446543c5751ca2eaaa8a51431c65a99ecd85a8afafa2fa57d672da0cf2d4b585aa8e57cbe9675d42445a86d1952243446794a2f5556242d42ece70ac9ca12290854a8a6985483e4d11ce5783d8b92d41ca689761522d4a28a52fc554ac8ac96a0cf2d49109f1f2a285a97a69a7219e2aa548719632bc19e5497e1ca19e9c9762265aa5e4c8af96316d2c67d8c89871f2af9835d45d5892fead8312ad9f6674aaae62b61a63e4678bf57d8b0f11891865aace5d472b165cd3119e5d8538d33e4334bf0bf33d8b22c4d8b997518337ebe8aa9831ca34d890619e234c142c1a1ea3ab62ea0c1a1e4dc5f99acc9d62b69daae047a266983e51357c57c53ae60e5574b38668c32e6a28b52423acbf1f6b588799a19e5a8f128a58d1314e0b522ccf1752d67597e08b2fcd105b067aae58d0f29c4db162be2fce30d105b53929470abe5bcba8af9867d82fd551f6b3a5e5b82d41a556c7196aaf8a29750a548c4849196a5f8ab9231232ba5aaaa0af16e2465f94a29d37045c4fab62c69197e1763d82d55b38d0f33417e2dc57829c755d42bd4522456c9f8b993f2fc1671ec8f13e57830d5b057ab627c7b09f48c9b12329c29c4d95b24cb515d2425149904f8ada42624b528a489a674823523043ab648d0f1d62464f8b7066a4614e14e918e55cc7d84d8ba9ca1422be5a8fb1e247ab61753ed850f159cc30af99a15b57d171850b957458c11a5a89f5741d4348a515f27d75335231ce5f85388725e71833429c614a12bc5da467082e4579c62467785752321e504a703accd0cd22c2e4bb1524a97e2b62b62ceaf97e2b62fc2fcb3abe9185fa8252848c3d8b3845b16b994e1732c645824c45b16b58b5ace11aad97e30a5d4b89c650cb533cfd)))
(br 101
(k 8 14 0xaf2d57312e0f61824f9a630c282a396e1cb336ba89c99f3265d55b0bf0c2aea5085a8bf3a5731211d617e56c9f5fc44c5d55b2fe6186ab16af85f878ade336af99728662c3c417a614f14c42d45f982b9a5e17512e2fead8ab9a617555cbf0d35bd5517517d30ac58bf97556d5f45c0b51bb33a362aaaba57d475fc6258b0aa9855d45d4af8a717eb794918b575730b51fa1bb28429d31090adec595e65cbf8c58bab2e1755ccc5b4e5fcbf58c5d4909ca7eb0a294fd694aa8509215d467c5b0810ba484a36245fcba82eb125a89c97557c2fe218a35f41fa7795f12e1fa1429095e2fe5a89f51c69c3945a8aeaaac485bd896146057d17f57c9156d23)
(br 106
(k 8 16 0xfb2dc908cd9832de1451752d478b0664c4bd8b18b4855f0a509094aafae616a3f417e52a42b1b0a2aa16a3ed4728616a2eaaaae61f660c9daba1995555715d27255c2d58f57c3ec1265a97eb18aba6e17334c5f82946697eafa426083125fa2e186a385a9452723222d57557c27c4ecaf97e7889d89f28e1394855f34c9bab60a15743ec25e5d4bf8f25f8a151451862c5f99157c9ba427c86045ab065bc51b1616a7d85d56f4dc58d7f57458d730bf15d5fcb9a921af3765fcef51c51c28d6f0b558c5d57355427c48458d7f2fd5f050975624af8b50c19fa0fd60d631892fe57d2118928cbf0579812445f8b534c6447e85b2aa322908c895528cef56d23)
(k 9 15 0x7d843a1e12e9c94a1f62ae878f139410ec488ba722340875cd392ea97aaa11a11a5b8615552c69783ec9b96e29c7b12f57cb507da8e60cbf82d448cf127d5b2c62b217eb18b8ab65ccfd17d2e65753915b0479fab1aea2e617ead93155c2d4ababe6185187890f063d5743c30d23554394bf0f10791e272aea21e1572b68793e48ca53041e44dc2250f304304bf16a5b82846088b94756d0f1755049b8b6830d5b5d412aba85088f2d55d48cfd0b508f15b22e8792f0af57c2954138c56d2314717548cef0c1abe08713e2dd0f2bead8312afab6908afae625eb1858d5f08f34a58d7548cbf3a4cd09f15b03369095ead8f92654302a8c5973574918ae86527c13eabaeaaa8a488790e29c5f856d5727cb53042ba2e64c55751cab89f0f6ad8b995f18556d9312150cb50ae9233355503a99a14756cb501dcb51544f982ba81944899a28428e57d5b2d5453a42540f1254ba932554bd062c27d5b23d23051d0f56c48caf31e3d96a07b24630d5b2be5683285f45cc9f2da57d2109f2f4b530539060a8e0b516f24457a4651d5b1a12da5cd5746cd304796e186394c109d99b18660aaa3ac2bd431750eb3c45d4b7aaa58c294c14bc30c575230e53ec28cab92e24630c979e21f6a2a3616d16d515911912c656d7516d3c4182182af86d29416eb6a8a468ad88d1f211a91aba0b9aae56d891730c356cb1abe2beba85fd2363d554e4d1))))))
(br 77
(br 242
(br 173
(k 9 17 0x9b95f0b52723f52312e0c2aeac48c31e217f45c5b89f18657d551a71e76059708d5bcef15567c2345f4ef0f630d7f12118b2fe4685a9215bcaf15511a5f414a909423c49f18b33eafa466587e8ba8baabe0c127c7ea462be619965f87e89c91e2dce704696e16e7888b8a399b1ec46a1e4dc4e55f1ce7183f45191716e4ed0f046a2e5542feaa93e2aa5b8c32fc4ecf106198216f664bd9d20a32fc2d4cb5d4624778ca97e2ea619fa9187ea6e1991a5554a29753a460abe6682baab98219b50cad17d16a554e90af01ed8164c2aebab368783d864c7b3125a8cb93e21e6fd9b5f54711b30c16a568baa7216aa19ce236c185bd89087b2e6fcb799f5d467c4f96f46d2304b9d213e65abe6989d8e707386696e5d5990d6b32a28a2b42175624ca9711890c2b12bab76685b1272aa8438c49930bf5fd211754e55f199185376665750a4aea35e67dbb6046256f1555ec15e7387e97eb18bf9890d48a16257517f57d2148c30a485754dcd5)
(k 9 18 0x1bb5ec5ed9731e21ec9a8e276bf8878529f63ac98ade4dc3bc48cfd0698c31a27d8778cb48c34a32c8f1752857f51c3349c9750624fd48d7f4dd5d078b4a5fc34d7d50c145362cd98f13b2eab8891aba31ea1afe1851829d91731e2ba919750cbaea1233a57f1932ea6a87d97f46ca1a8e2ea4e5375ec46c64c3559b34abf8c9aea1d63323ad9330a978c7b1612f305435bd550f12824dc282c18aaa76d784dd3b5fc3e416e5796f3045bcd53ec3ec9d9760cda62789414bc16a3c52f32c484d305a9f629c9797f30c3e4e70baa5e4847e9391555fc305a72fc19aba8608c33f430d7f0c5955304618bf4bd0f09cb4e2827e8504c5ade316c799617e0fd2fcd51a27d8654e93065742fd555fc5bc7e97f2729ba46b185b89b98632c3957d163554061b5ebe9a635e25eb198f10e719170bf2345b89f62c9d8d79868785fd6319b31e276b18baaba17e4ed7b186d7aaa1a14ed371371e212f38c30cef13b34d0f16f555933045eccd85d4e319631665cbf4bc2fd831ce7586255517e34c739414c5570b70c15eccd89086096e69c4e46649ca4665890b2606a9825faae18232d2f0ab9396844bdaf3263acc29c6c58608d50d79830d562d392dc272608d569c2ea5edaf04e4d16958b4bc182698d1186355933ec484b18c2847b36c795719d1a761435e6099d55d7b1a10eb30abab0630618566d751755ec615634bc23c0e34bcb76bc242479af0b73ecd508f2ea65b2689834d9d09f62c48c9c8bab26614d50eb0ceaf6554c1316aba6e07126e1375ec8798258c9198626e344eb07c9213a4978e518225e55410a60aae68858cb51453e419a7ca422f6665231452c6c29aa5f8c48e71d21a29c83c53916a5d52f0a51d66686c58f18f3049b9aa58ce30b519b1862ac5292161425e5a921304694909d648ccb5fd5f))
(br 264
(br 101
(k 8 16 0xbd95615e2862faad93e28656c7b34c67cb196f1693266158f5043bd7351c5d42aacd97309f5ed1315508f2aabab2637ead93915b326748ab99362d5f19b2de57c2fcafaf665c0bd4c4f116a3a4af2fa57cca8aab1e5d4a49422aad0898982b9943316060975555732be2eab198b6152f15718b25e12f5cda11575d45cd855546155f05fa5e15f62c66d8f2e6ab8ab95f5d44bcc5a86b485795f1752fd5b45c5bc5d45ccaf16f2fc1fc5ccaf63d6318b57c51c2e2bab3e33e352baade5f45d55f56d23)
(br 106
(k 8 16 0x15526e16a2de5b9f638c7789b8ac8bdaaaa38c5ade2aab18bd8baa5e64d5f6142ea898899422b2574ba8baabe7d8af95762c5c462d751756153715f2b255cf109f1e2a185ed851b1163685750a3286b8aaa608af863c90abeba8baaba7c8485570abb1658c5ed5f38ccb86bd7557d9b2f60b7335630b715e33669b2628e1a6b7a3655d130c7ade18f5d5470bab1eaf9633ec484ef13b1555ec615633169b8dd9212c624258caf50d690c31172fc6bc2bcaa8ef51c9d9a61862fcf10575570c1aeadd96a2ae728f11fa4e42bd4339c2dcc98baa72af81ded79864ec5d55f4dd5b19b31e1f6a395b05d4ef51c15e23c61aea2ea5a4ef56cb1b760ef5d451d8f2de5185a461ab658cb78af1de8d87d8aa9dec983ed9357d23)
(k 9 15 0x35e22e468a395e3bc2b658caab265d48b95743c7c95f15702d581564665575cc2d57513934aaf86f50f58d2f13115b12364cfd1632b655cc116e04fb067d891ab68d8ae95f15f5553930c12e394b70e762c5bc6b4e70892bc3e58f50c14a4685ecc3554c10850a55a410ab495f2b6738af986c8aea2da5d4f10e731eaa86448514a332a29592d2182aa91a9c8a08ab0b791a5b877a461f661a3611a1f22ea75a7228a488a09521955542fd7530457c0faba982564304eb3c4514ba8ad0a315a214a90ba97b2c6c89b135a9cad2979a20bf694c79630790bf0f24496e3162dca32362da5f48d8af8afae65f427c77a36aa8cc8af9552952f0af94a2be30c5084f9e22fd575d4c118f09f305430bf1e257c4dc504bf2dc316b48d2ac617ec59af5a55f32a5642fc524a11572c6c5aea97877a3625ea190a1de4dc66d5b15710f5147d15b0c355c5f92f28419b4dc30d730c356daf5d4574ac99b31e5c5310879c62822ae9797e2e2adb16282a19fa3364bc50c23c61ab65a871a8221e505730e357c918ad9233bc336ad8baac657c554b6a5e5f9d2668b1866c9195f5d4a28ad8b517557d2102d44fa1eadb02c98b786053b18648cc1ab6dd8ba8aa8aa8b50f6cd8cd98332622ec593e6089d9a116f30251c51cc166c3325242d4c16bcc5afa60d5b1174c5571bb12356c62c9198315f63caa9472c628e35ecd95f56d9318b0c12aacd98f2b6aba72090a8e2b69d95e13ecf8ac9572d28b96f06093ec7a860ad96a578ef02bc7b48c9d80f6c795ea3b5a16919f45cc7a8616f0d8b5acfa4618760ca3b7ead95727c2d2a392350427c67ca398356cc346cd3)))
(br 101
(k 8 14 0xb9a8232667c9f1de5bd9b19f2de3d9a6069ab62f65f85fae62f666d1327d5f0971131bf56cd585a847a26c998b57cb719319b242af97b0a3aaa4c5733162dea195613e2825cc5d55511357d4763c55c4c56f0cd91e62c5bc9f5542eab498557c2ae5d55f2e65f8af8ba97eada2e30c14e5045bccb8a73c57317b32e5f95f05aaaa2d2182aa84389f57c5a4afaea89b3650c5f42d55f62d2f1931a7316af8cb8c582fc8712127d895bc624cb98b6fc236b885a5a109f62ca4b12cf865d1b5f46255f090b3e2fc2aa3bade57d7556d23)
(br 106
(k 8 17 0x38c5549b9863bc57c9082ec4ba8aaa8ac851d75554555631554dc394ba89757cb51552ba395411e2c28b995d3ec9f1e2ab97b0a52d4acaaa3bc5f85a85faae2867890e1f622e16a5b89f55478b1e17563c2fd5757c1755ed5f4dc2be7d8af1572fd630ba95d4dcb18ab97557ca1a42608b9851c5ccfb63c66d57286ba8ab8bf28678866d132763bcdd9432bc2aec7b160cd9c63ed8f18f62d5f12f2be16a738af17eb186155f4dc3c4b18a1b160d351caf15728eba852abe90ad22e61221424e4baa8a4855f0a158c9b8aea8228e272af81827db1e4857512f58ca1ad27c845c58da72fc34c5a4df9ce2fc9b95e26e3c43c418646d8334c9f047aea738d397ecf82dd2157c15e6993717e778c484857557c2fd3b22eb7ab615d4dcb783bd7b3165cd550c31de2d257a8e0b526e5785d48d96a698698675692bcef11b1de6184dda72fc18624251b1246cd3adead823d6f08f2fd631751372c6d399357d23)
(br 105
(k 8 14 0x2c656c58c992bcb798f016a3d8c356cad0ad4c55716f11713e2daaf87b11721461aae03db1eab8c319b2864faaa22e2be30c8b87b55d7530417530e47b36ad98b30663cb1b760b491ea39230c593e28a90abe63d931832be63c62d5b55c0f65798f50d390c595b2724782b6668ad96a31eb195f23d75175067d2356cc198f2dedd8f613e2bc32e3d93b2be5a9230ef30d930cd17e30c2925a9753044b8b9a62ab857a867485642bd690ef5bd832ae0a3ad2b7a865cc3c433e4fa8e15a2de1ca142c097567c9f1832bd2356d1b)
(k 9 16 0x1f63c4aa8aa8c19f666c778f631656c10ecd816ac9ab62ea5257319b58c7b51d0f0528fb51c43cb52aa4ec43d1723423c4698957c58c9b95f3e457c0855a4fb614ba857d391495d4b1a1e0f15ccc29692eaaa82aa5b8a72f4126538da2c6af85ba925aa5e15b2c67e88798214767c43cfd23c56c2768798255498aae2ae5b83ec8f091ab64fa366185f9410af9833ac30d5b5d463c62d570cc875aeaab90a5641c61d65f90aaf875aaa1f22ea42ac697842a861de246baa360c313e5742d2c79994bd5508f2621ad8b2624f84dc9f284665550bf1429794a13e3c43c4c31172be5f9ca15618691a3616e1424f8c30bf2aa978718bf215750f150cc119b0ad97eb483368b97eb98c98cc97555c694a29755a4b1871b1615e2fc5b99b56d0f1751752c652a824dc2baa38618b88c32fd5b0c358d233f42b63d887aaa21e9795f28230c56d231762dc2b6919413bc246c495925e332ab8908b52b6af9450afaae4bd551171a52c69195f5d4bf3a4cd16904798956cb709716e1ca5fb160a55a416e87823ca52fc8d1e230cc10adb325ecb48c4917186608778e763d551550b75bc56c6095ea18ba817ebd98f294a29755a41522ea42ad273863ce72be564f10c331e57d5519919957cc495908b5a4245550c314a14a5b8bf0cc94aaf85b90a608afac646a721411e257d750c10c11994e48d1995d4a0ada19937ad2ae663cbd99d1f631ec59435d410acc9755156917330e5ed5915f0c133630d731935bd551a52b20bd98b6955f28eb49556142d2c5ac69785b8b78b798351cb19f616e788488ef2ac15e77a461f656cc346cd1))))))
(br 66
(br 242
(br 160
(k 7 11 0x16f2d65b41373355f2daba8ba8cb2f660cc4867a5e57d67078b4a5c4d89990548a532c2fccd6c41aa5faf617e87a462fca18cb6c4d2862cb3af6cc8a1b4267aeab18196332669d60a73326699ebaaae0af3945e85ad8548c57d6b614bd32c29c7785e996679221965086142452332c2bd310c4b164c432c912ce6796a1221228d9a20c4a46c58508890cb1427588d99eba8e53355d)
(br 120
(k 8 12 0x2861675158511b58cab9492be2e2ca89b8ab9ce35255c63d6766c354695a957c978514afb422e2342af99a306a4866c55073ab6c182a865afeaf9a56a5bf17a658c115257c55c66d5b15b57d450918d7abe56ddd3341826845e8d1335a56c435eab99b0c5aaed286a84dceb55d490e70cb66c548cd9aaad891acecaaea15f704354d6b322ea1753555f6845d41faccac6286b88afb4255d9b1c130a1af55c9d84857557da12e2df817a6087d9435d5a1332d28cd8cc840a72ad8adb4a524684cdaaecaada1f6306b18c7ada1f6b78e31a66084f8c2a8e65825caf1826898532c7583d89f3046994e1675eccf1312fd9b1131f659cbfabe34aca8bf9394dd59)
(k 9 16 0x2da5142b6baa922ea624c7aba31eac8558e758c2daab8625575d4ae8c497556c5c4aeac616f624b88b3aea292b18908625215d4b1ab656419aba8d8b7a3ad5d66d0f062d9518b5c466c66afe112305895743346f45286bdb133454ab6ba8196ad97f18959d752baa4a46035523335752ba565370ab86a9956656d06aadaa2843c46c65a46123484c1654332c5949344afaba1990c157595624574ba8aeada0baa2e65ab65644ec73ac62ae564b18caaba2bac4814ac4aae35ead9635d50f18b2ea684b68c5b122baa485fd5d31214a3357556d231a1090adaba8bab12af8c495d195565372d426e246b695f6645b4665a15242be7e8caa4209b98252855caf94a9089b99abab1215f6854503ed890d4ad6919376546249b86f589332b6aeaae8a2ab250bc22d61831833426c50f55c6c5472d62d6121305473063e5b119ae8866b2a32a60ccdb3214a6543e45099ad0ab6ba8b58d33323423e4cc8d0a5e12f664d899a6a57557c56c7d85a8bd15730539097b163d262cbfb32af81f690aea21eb19450cd16b3045fcfd0df93e5d4cb0e319697abe3162fe5ec3bd8f43d576856d17b2de2aec78a3afe32aba84781a6c5ba27d87db2ab58c2abe2be316336af8e726ebf96f17f60c2feafaae2aebab322d62f6316c1a72272afb821310cb1d255cc112316b3e4cd6545fcb5b0a12316a66aea345b157456cc285a9390b5aba608e5163163614b582946091a4bc0f24f8a53945eaf6659f639c3050f08d286688c1a6eac832d21060865a425296a66414287aae062c8f48c3ac489f6608990cd2f43342d67d98246844862ccf05b9f6658b59a64896a19e32c3ecc12855d05fce317f0b72d4cb1a2488658b5334ba85a8cd16e32cba94216b71c71d5b2955f625a5)))
(br 160
(k 8 16 0x1267795e25e7393e574728c2a46246ba8d1142294cb09114a0f1344cb1ca5b8978449562ce9185594e2dcb505a8f132c2be6587d8cb575850cb1693423456d5d47297a14a2ae6597e05a56b614910b6ad27888d94339415257aea12248c2bac29a54c4b534c1a557d2f0cb2bab3816a579962ce729755ac2a45a8da94a694fd0ef2268d8cb9670bf62cbaaae17b2aed298f2cea18b398b17544c5a4b68d8aeaa187e9132fd6333c1f4362c28b59852ce55cb1b420af30aaeb32185575892d211b18519eb58e2b12aeada4885d8729965280f27294a5f832c9116d18f32caf08911e284614bf0afb0ab494a5a9aa33a171665c506595614233caf16e2d55d1c511b196ae9ca3426256d065aba19eb39991131575cc33d6b28659dbb1430af94a6585399ec78afa6e05baced09b158d75048cef16b2ae89937574b1862cabb3234c176c599758ca1ad231632c749af286674196d0ada66575694cd)
(br 120
(k 9 16 0x15f07b15f27c32c678bf354c2846d5b11b2d6b1b2a2d6a2ae230aa482e6af9962be196668bf05fb32678d356c2fc758cb342ab8c58cd0cf33cd88d4b425e8bf15730433ca966c6907dae61962d67d9431c634c55c5259d28667b363d848caf0af57c57c7d96e0cd57cbf15734c32c508bf33cd51630d7aae6a5d12922ae3ad9915f6852f0d51a115b316caaae2aeb79631af33aaf94339d7507e9435c468434450d71332eeaea1752fc484cb3542ea55db533aea82fc659aa090abe6ab16e28ccb4a2d65d49f86996763d450cb86a9f650d470349822d42b45a8b635460d3756c2e2ba9a530ab185d55b17151ccd6f42d4a29851aa488a389794535a7158331e0cb18234d47615315a4065a8e609c61a23341c6ba97a05b29c47952678af97e16e2b619b29d73286678919a628e48c679963d85f9130bf56c236508b595f2fccf1f628a55cd30a3ab655c56d6b185171382b5abe6593e0b511b614c109196b2be654cb1c6344ad23457c332ba9a756c38d572262725f8c3a8673851cafb0a5c45c444c5b822996cc9422ae5acbf17552428c10e6595e689aab685cdb528a1ad0cf684cbad261d43143694ca897b0a15e3042bcd312f2be5ac664caade658b597e7d87a4368b497ac28e5060b0a5a9954c433c5f86791b2bc354ab19930a33d2f196b3863c68ad2272728b58b592f46d85033d6f2d25ad8f306182c2b4a1ca6142fd2f1ce355870cdad64e59567559)
(br 180
(br 106
(k 8 15 0x242ab94a36a50ccd0e719e2ed59189306b68c18b3850b1264cb996b6ec50d2126ee28c1877b76142c7a8a2ae0ad97ee28e28e3196ae99a137714448a11a2de8ae96b306aeb764845753728658db518f1c56256d16d14ac286886594263cdda8ac5830a484b50cf17e344c1176528689855b415633ca11962fccd0e31962845fa8aba83ecbf0c7963304614b538c5d87195b0439c6c58cc9c13aa56cba99d2fc25e5face6689089093f2ea529963aa614b3ab23320d332d8f51463cea9c536a61436a7dac6b6abe0b5121304489c6071ada3bc4785d922878aca6e688244d324648468996242242358da86b58c48c4bc6894a2c97e0cd17e3c92a1960cd67438c48ccb6ec45051cd332c11c659c623c1a6cc99d31265d1317e43832ca5286908898cc9a130a5d4e306b2fd631852ea57537284af)
(k 9 17 0xc498b242af858d0f12f2fc5c4cb26e28e9098217e284bd85f912242658aba6e196189196c596757d233342ae5f92f12314243891b7631250d2133c21e578cf11a1f65b8cb15f48c9b84686096355c1acb1a5e5f9a22862c64c4ac97e19e4bce30c4a627382f5891bb62c909963162726256d183564d31570af27e13e6258b2c67e94325e6696ada85f89f25e312718cc99e1893ec9b8bf34466c66c739a163c50c28ec7b32c49bb3aa37615f4858919b2be685636d40e755caf8cb485c55b410e4dcb198213e5b8b1a5e2d609f34d8f32ccd16b2e263c25e548df98f25e66baa2ce58cf96f57504c4812d44485b9222843e4a5175674b983e4a562c1ec9092f2bab69c60bd38c4f8bf5641b5310e339cc10244832d44a84897a3bc2da564b5159304a70b52b24c4bf09896a5088789194e3bc1643048f2fc448909425299e1ad64c57d7b0ae9472be7db1e17a5cd890afa423125a92f16d2f58b32c71425e7d862d8909712f3ecb77e432c4dcb72342345b97e5285298f3120690bf55ca194a60b7a11a39c4e4cea5eac9a217e28416ecc96355c5ec29c4c4bf1decd844b1213e509fa09f55d750c5abe62462ce0ad6176ba996316a18538e3057d8b18944c8f2625f8af996176262624b997e50a5e66b4a3121f6a3866d6d57c62433c688696f410e698cb4c466c65ab2b589882bc7b2d42942d48905fada5499e7e8658d118934c63cad8aeb121a6a38cdab258caf16d3126fd7546c2d67a5a51a55b42e62e62f4e33042d45e996345590fb17332d470d111333d634bd850578e73445acb516e28e4bccb19a12f3446998b050de7196c5b4225e342c5b2e64c4bd850afa5e2bec599366414269a362d6ba90e0b50b534cfb26250c2d469b160fb3444bccb1992fca514209797e9f999335a50d695a3442bc4e4cf39c6688d9a60a134ccb63d45))
(br 210
(k 9 17 0x25e6596a1f6688a19390332c3a72a38c9873a72c18d499966c6a56b56cab8d38c5827ca516ae0a726a55f15710f514242e296b2aeaf84bccd58da15b443c72c2f6b9b4263c35ecab32ab8e88cd32a2d46143ed47306655a90b72d648da10cab52684e71231f660d9956c1f2714a505a9af5b5a119a2f666450b52afaea0cb15f08da7e69a8a142678aba621962ae698538579963a48d0d31d24f9225a8244b52f429c3bc62caf88d32c57ce323c0af5ad211224f88d32c719f60e72bc5389f07d93e659d216b244a126260823ce702dd39182d8999234d10a112362c879371a113148c5ac32d2362c23c748a15d42bc74a1e4dcafb360e943cba92326edf853869aae3a4f93355d11304e4b513927c5e848982698c28c7ad6658d13ec56cc197b15f44cbf0bb09f6b4978978d36845ac978d11a65788d8c1272678b597e1934bd5f5cc3f43ed3915b3a40fb5b5393045cd9d43c9b89c823cb533c2ba7198233a1ca6097e28a508579a273ab238e6a43345a832ca56155b12116aab82bc5eab60b7344718b78b799a57ccb62cce80a71de2dc57b52b59827d862c2bc32d6b3ec912d4304668b53a457c32c4dcc1244a157589)
(k 9 16 0x16d05ad7330661c5cccd262ae8aea920b9ad61235ada1236ae85ad5d4e4a48aeaaeb689c973564525896d46c42c62e6d89fa1376f5570fb2466251b0b999b34c918cf19b32d6b5746a4c48e0ada12aac8b695958d39292ca8cd83a5b1624112d89aa4bc48435eae8daa42d09495b4246668cf0a199a4f8d51ced48b192115232a1963558925ea494aba8b5869b0632ab99710e75d419eb38b697555c34cbaab687a8a15f4e4ac86685d9a232c4e432d5d5b4a4989199564d509c8624ab9a22a4872c6b68a19894842d620c43c73b16cd87d90f0fb485870b7b3a34ec58fb35e918484cb1a220c2deab89fad6c5ae6aeb2a0b5b42ae874490ae6ca86a9395b5450d0855d89654664d55b4242608d518919e26e5b9822bc38ccf13f32cd5244988d398923632ab599aae833ccc9953555910f1a157c1a757d992b2b9a8a35216352458ca907198233d215b42e6cc9a12bea2857d9931216d30549048d8932c32cd5484a503ad5d48c56d0f17b58caf8afa6e66aea50877454aea2f662c9c8ca9391395cda11a10af5cd1b1732beab87d89195f1f6da8658b79f65cd955ac654ee9a15d55d1a90ababa2f62ba7eb422be9cb6a0a94e59519528655c66d6b48466cd0a8a3061d566ccab5233657da15d56d0c590e5b49b8c596d4847443a4ae9372be668ab94a15e295215d5892d5e1))))))
(br 106
(k 8 15 0x1592ae58c22ca128c2ec8f2ae22ebfab630a56cef05fac65bcb38285a7286ad9f618530c30c50caf56c698cf17e78b365b58b2ea58c63cb1afe5ec1575158b0cf19a0b562ca5484bf0bd97eb387197f17569c4849c852aea5fab616315762c509f234e678baab68982dc61b4e58c6152f3ed5f18108dab61a156da7312b697f0568478d799e50ab63bc15b2d5632fd7515b5bc2ea478bf02d4a16254959c69c5fc316b1ada5f8529f6afa4617f2e2af833460cbd94aaf85ed832beb1aea090b4eba8b756c16eba8c355c4e5594dc5d4246cc9490b52843f56d1755c5632de2c631291ace55d4102284f85f91248ccd6643bc5f8bfb4217e919ca31263d71052aea6883946c4b52944882fd5b0bf2254561403e92363d753945ec91866ab6132bab322fe624395752fc5d4d11a10cd664a2ae23621321e57515b515857c46840b5684a519b31eb8aea17b246342ad99a1c6488c10cf5159928555)
(br 104
(k 7 12 0x6092326e484ae9450aca720bf4bd5f13958c8d97502dd1343c738bf26eab94369430a15aba94a0eb5d4a92ba24428c8d8b7335410758c119eba9710c10cf265591592ce1225652f2ea2cea2b0a7882f6488a51128d9855bcab82fccd224ae975061a3655d7b272608ab91b2866789c9751395eceb11b3765fc57cb382956746d8948d55)
(k 9 18 0x2f652ab6574ba96717558cfb1e213956cbd897ac659d0f1754dc4e4b197525e25ed389c96eaf859d0f1672c6978b1abe39c39d372d41592bed2af614aba89c90e286c78af98f5744bd63554c138c58caf8bd8f12fa5545ec6bd6f2ce58cfb2fe538539394dc262b795f2ae898ba97f2ae59cef12f16e55c57cfd2fc236ad9671855042ce7dafa5549b95f0ad26e3bc272ae8baace53a467098612f2ea89861a6e1232d49b9d221e2cea09550fd48c7598b2860eb55d3729c182878ada46778bf93b0c10aa91e5fc7790f1ed9b15b21e21ea3b12312af941087ada554afa5e718395890eb5d4554c1057d7b2de574bab4e045a42af9551554dd7f15b15f62d573a42f6c482eabfabe56d2315d504fd1552de5b4b38d2abe58d2f2fccd16f2c660c57c3e53962c66c246bab3e4fc56d6f09198359cb1a72dd83347cb161f21f227660ace538609de1768984eca391e60c23d7d1833bc5fab6ab863d5719b1af5f55b0af27eb188bace5bd430ab8abace729750abace18b55d6f5545f4c78990c32b5450c1a623049185bd2356cb546cd315b15b66c5d5551891555ec2f6aaafab3823c71af6af8b3ac62aa56caf8bf62c66c9d822ebe95f2fd8b15519b2aa5fab63bd570bf1e23125ec5fa8224617569caf97ead887887ace504af97b38c5045ecbaab6779fa07295a73829c31253aeaaa8ad2d404896a4785594e0b558cab95b2b57d34c29cba9e25054305aa862ae16ab195b5f41c644d9b050ca716327671b5ebd866d8962c29d6f19b3bd5518917b3bd230c7ac619b58d8b1631635d5130baaae16a29d631752b5431573bd4146ccf))))))))))
(br 106
(br 181
(br 120
(br 144
(k 9 14 0x58ccb3023bc0a132d5517f1dea1b7a14215e16e57cd323c1852aaaf91e6184f85d49f15eb98d317509f6155f32c0ad5ccc31732c41f4af0b1186699dead82aa77b0e28eb98c597327c5d451c2fcc330c4c8ab8fa7785f8ef5fd551570c3b2a335555cda10c6aaa5d4b38669711a95d5a157c2cace9713021de34c44cbf2e628a2ced4abebaab60c356c5fcb3a8a64428430c34d4513427c9516a1bd1a49d5546e456cc597f6a4b397357d850a137a2c45d47d302b496619a14261cc30619a633a4897e14730cb308f0458d63962d47e8d0b3e4883599a5fb160c696657c6b07e9651acbf08d0b32642d4910bf3442cca115533647986b38aa94511e1552ea4796a1664c82646b25423cd150c59cba8a395e116244a38af66c1223597e1422fcad85f99b0916356730c264214b51865599608d28c344ab12a2cc156cd987122122aa93208b286cd9872c4ef33c59c2ea568c71622ce604af0cbaea644c08ba87bd6f2fec0b0a6581cb155a95d4595811bd5a42cec087b4916a58523d5b15b2cd23)
(br 104
(k 8 14 0xef30c6385a89d2fc28ab496e2ac11661813a3f986578578b3abe4386191e11a1860fe4993a28a28c9935c2ac438ad13263857c61d5b5b421c4c8c316d6d0e23f8b3af655c9d0932d55928a5f96615e1e607d2746f2ea518b68d710a3ccb518319b5b45d573156638c98bab42ab8c18d0ab2b498217e0fa5a89911b21612a15542c9110a5f86590e236c794612a18d264489965785187103e94631c990931324488d8af21461c46ca3234b318d0b55b448956678ca9591592d41ae4e8ca9752d42d5bd5b46c4910ab1b92bc4886b96eb48659832daa2a7e2b62b6b281662d56d18e1f64884e89135d8d57c3bc658d1b1a08f2dc58cc73ec31c5796615e28c599ae0bdb0ede9931bd67c5edc90ef15e15e598cb99ec68de8c131d6756523)
(br 184
(k 9 15 0x19657c5cc5bd971de438a28afb826742d55563c2aac78c18d351431edeac62c6c09120c32fd0b16d18e1425b4c313e2dc32a2d4cfb02232ba86b9fa4e8578b497e2ea63a16ad86188996e2bc5cc57c8b13a58c57c5a96d21cbf03597e4785f9de16216a3f49d2c66b858ca12162fcc73045cc7796728623c394cb15b0cd16d21cbf0e523c658588a135dd11a315562c28465ae659ca1b1e1aeb18618519962e62c66595b28432d670d30c32fc8f42ccf0a295b2ce659732862b650c8f1de1fa6c442cc899b6f42d4b9b023026f466ad217ea29621ae0cd3f4b397e0c590e5f83d83d93e6b8af96e1626596a5cdcf1e69f83e96711b6355918d644a08b632e50563173322ad85faea335b11752d4c38c72f6aa83bc638d71f466ad232e32e8995b18f5cc4fd670c793f5ccd717316930eac83e95632aa38b497b18eaa9dec985a4d31f62d256ca3a3219aaa9410cd16a1de51b0e478559730c097369c3bd972ce2aabfb460c097ed195b5bc16a6055916d16aad9550b516dcf07787db2e61d592cec68c730c2fc51c778c35547d9c318f17eb9a8a33a3467d8b494511e15a5fb1635c5bc478b7b1656d1316930ebf86586196a18e56ace1a16357357cb3)
(br 114
(k 9 16 0xd4aeabd959113614594910554cdb42a29910af16e264568d88bd1b12fc594ad244e1b0a1232bc684b308b16e30eb38dec08d098155c30c23cb707d1ae598c099e112244bf02458b35c2cd6728644c244bf1bcb573c15b67d751bd2d4ab8ba8448712d42ce9f95aa28488abb1ec88a28bab1e1594fdb51b559cdeb020b54fc568895940ddb0248b62113122568ab166a28a28a29225ab0adc8a285ed590d315a2645aa8a19e2fc5b922c28de95564466c2d455d736d455cdab9a342342166adb9aa285a97b336de85ecbd0bd2443a4b509134d856046f42b4255192e6568992cc30da151457ca2b521a62b63fb0230251489b3e352684a2af619e514b50ef11e2fc604d486196e598d09821676845a8b733d575d5a31a932217b2cd5928a22623c244ef1852fc24c599ae1227d813a3d9ae5ab020d22f6669455d4b1057c7d04991266b420618ef555a137230a2b55f10b5cd4506687d554a09456f455d811972ce23c5b8d71452ae77b2604e8fa0fa4a8851a45882bc6b8cb93e8c932ac8334564ab9de62cb311e1221852458b1855ccbf045932659430af17e32c4aace12259cd733c6a4b19810b304c8fa254489f616625465ace35d5948d8d)
(br 94
(k 8 13 0x4e86a4b3bea1c13dc7d57da11930cb1b559c48b4659cfb48d59634ce8ce868cbdb3a50c674e0943714cd07155968d8d5a43d2b4839ab4b1a304daab231e59c1a4cd0cb5a431e067a3630cb368d8d565a15545a45a5b1594704da85cc919696d4b513a635810cb0c39551732ceafb425983ed5f2ce918d19b156c6c4668d09b12d53f0b116a2da518d0aae142639825a57503eccdaea2a819eaa9225d5d101f6afaea6c459d8d6a4690fb2e614712244c5505f9225a83bc5fb864eab663581027e5ab0261cbaab62263ec598b3aeaaf8c6a82b6813a2458170c58cc70b30fb16ae4af60af2aa61cc30c357c6784c8b33bc5fc77859ace1de7da46c68478e490e08f154912aa6756956585)
(br 194
(br 160
(k 3 4 0x2ea67b625a4de9a9)
(br 74
(k 7 10 0x3497e33c8985b95f2cc870bf1de16689a8a2b21fc2b2c69463f42cd452bc17e678b70bf5142fcfd2443f433d8d1451faa38f335c5145f863ace1822be598a39a659a8a5788f08505f966a2a261662b2b39553bc634a29ae4c84f86993f2fc55834c8915f48cb70d73042fc5b8872cc182c18d331cfb)
(k 9 17 0x6f0b517e488b118e514c68bd848d812d4ba9b10c31c95cd453a42c6514b4abe28a59834c6593e2365788d9ae33d5b62c246244b104f962698244a130c196489561865a82755b09f4fcbf0bf0af93a0fe5f9860a115aa28fd21cb30afaea2de57d630b334cc73ec186508c70a133c21434c744a1514b30ca942448429222741167c474a8a244b555416a13a619ae2e62b4cb0cf15e19e589de122302448cf16219e4297b173634bf0b532a392604fd0b99556554531a17e33cab0af302bd9661a631a34d232ea63ace0b33f42fc598a39fa154a11813042fcc69621621a6c0ad214210a678b99662242cc6591aa281c4438cf16d31cb322619e2e62daa395e15e639962da1c92aaac94521cbf0a116d28aca9130f316231d4735c63451da9123604e92d42c45a84f8a131c558bf05f96a2c46390e0612d42fd132ccfb03d93a07f1e4b318d1fa17e18359cb31d25a8e22b618d2755f1832daa29122ce1fa598d716a4686b8b98fd1595a46395f2ccc104507eabeb69950ca9fa5ecb48aa16aac88584f91233d451231121265998e509861880b498650ab647830cb51462c411366cb39232d4618b723c654a295f2c62364882d96351ca113f0c69229193a6b8274b718e16310e63c4eb264785a4919222be6186193e08d8f65b8c335c2dc619a61fa639427d8b690b10e2442dc6193a09155435d5910b1a6ad848ada16a34cb689159ccf02bc48ab68da7e5f861ab25d445986c696319151ca2bd628a142b6abe1813866456d64c1865f851cd728435c5649f64c9d09d09d3ec5bcaf9865b85b8a113aaa830d1915948caf867ae6b38aa9910aa97e61987069a8aaf86185088d2d457c27d4518613e2d5592642da34d593024eb9215e2b2619815ec16a30c2fc9d564a295632e30ebf8d751dbf0af86ad675b4c30c31322d463ae68584c8b51812d25ec55159215652cc59)))
(k 7 12 0x6683bd8d515a1145564b2868d8d18767434c608f7112668c78f7515691451a356d810b2ab611e1671663e8af3bc31cfb1aeaca461456044ea7260434d453424fc9189fab6ca86694559419eca877859ae6d08c9b02c682bc7b93f514a083dd451f4c683047d1ee61cb1941187634cd5a5c1)))))))
(br 125
(br 124
(k 9 16 0x2da584a36f4698c712218e28218f4fca30a134c1e46998e48aba21458457cc70c317e30cd717e68c9104898563ce698e57d5d161141312685cd0bb5058b5745b5e50ae8994e59567c342aeaf64e8b0835c5b9225042c64fc6992250aba0d0bc216f2dc6395f18b2be6b9421c55b4709a95055d2c24eb1a18f67c1d25b456b3e5d85698e0d21ae30c5f8d49a35741fcd71e4528a132263b3e322c68d18c75ec9d10aba8574910c7a7e5d4a308f05b942489a631c42ad22e635c6188c827d5f35c5582de378c1abe6b9864e86b99b2325d83a4b6861abe2b6b98b6a324e88c95f2e65d97e0bb070abe5993e1c26e4b996e2fcd309d1852ea2859b2e6638dd8b3122b4a8a0515a31dc428a0b1a5b83c80f25b8fe6195a07f2542949f2ec2945b83f88514a197504b093ec697b0afa32a296617a18d21412aa08fe28a2b4bd8f25b8bb23c282528634a28a29611e49d2dc5e9ae1415749117b1191752e25749d5142caa094a141574912fce501cca131c2bac79460c70c72be50aba488378c75a4c1)
(br 159
(k 8 13 0x162a39a65a8c127c498589462ac17aae9962cc4e93e28d691962b4d31561c2598c39de2ba5a4c384f8b31a6244872fc48c61cc793e2fcd7015c911ee69856cae9225f8518b105896a4f9ae50bd60ef10e1ca4f84fab63dccb11718f15b2749f09f32c3049335c3bcad966048ab651449848ade4f9a6c983a45f0749ca16a21cd31dc7b82ac51ca313a598b49821462cccb1a61560fe28cb31a6439de05a8b24f82447293e589aedf85582fc36ed59563f9de56c3bc930439d25d8918bb35c2be5f84e8b52ac2d4bb3dd67)
(br 145
(k 9 16 0x2d2166608a33bc5d9fa5d4428910ca8ca9c2aa98d3024e8c59811322c6af89d05993e2dc3dc2a91e2fc4e8c710aba85d4ef2d26097a0afad20479c2bab622be0f6554e11225658d159604b504eab631e31eb38b70956fd55059d552c64e97e9c8095274c31227795f3f58504e97e155274638853bc3224eabe2be5a857cb50b53dcb1ad20bf2442455f13a2b21eeaf96ac6848842ad22d4c134418b2dcba86b8bb63c2ea5b96a47816ad196e16e2cd8b5bc13a6b8bb0cf850b1a4e96916313a5a96eaf868cd497635c2ec618c69ae4f84e85f16730c27cd71a32ed5f0c093a0a32ea62c9d73caf97e13a71cc5ade05196a2ec584c135c55b1e7b8c784e8ab16663d670ab13e274c7982282d482ac48a76274d4b9a18e274609a95d4ef5742f62bad08aa95b62cb70d70e6aba5bb520658b70e92dca55d555302196acb462b2bd8aa8d4aeaae93e15d32c32c5d91e1261625549f1766bb1e30255433aaa965302e685982449f16e65b1616a3f423cb70dcaaac6aeab785ec4e85047f1f423ca52cc5ec568bd14a4f8910554911265e9ae07f0de528ad1bb13a4f84e87f2ccc30aab1e27413a244cb1fc1fcb32acef0b70950ab245670635552ba58c499222de604b194ac582cc690b7294b1aea5f8c68156e88e114ac6864d736e5550b50e10c32ba64c91555a1048832c74b461d2b39c70ab3858d554d4b1264457404897aaaba258db161461c6157b0478952dc61861966c68c2ac617aaeab20d235235c68c8f38463cc894a2ce1d22d4c8983294d4ba258d7557ce5)
(br 173
(k 8 14 0x35c274b717518105bae6ba9ca2ea5e8baae22eaae93e181181395871fa1870915558b5743a5750aab0a60c30d9b3025cd45021ce55d59f0728cfa8a4f8294489ca5b8ba87296661b7e5f82ed8b3268b8c323c638bf09106a55d28a4e8c109d166514e562c9f0599ca514645811555742cd692dc07f18623d81166728fd0e5514990d70b50a528a728c11452ccc393e0e57145e8e945c17e4e8b316e31cd1986baade17117a0d316ac2a8a31d751823f46445d4fd1a9342a285d4a290ed887e8b518513ea2966729390d35a55f06186195a2f49d09d2fc1911ec7f1852e62e6c08fd274b312217e17a488b334c2fc2ea2749c93e598c3986518c71550a3464c10c15a4ef)
(k 9 18 0x1461222dd391455c45b416e74ae25a85192a16e1fc2149f16207f57caa85b89f16c57caa93a0feb198616e16e5896a728c703a5c957c274793625541e4b396f1416343a4275415ec6346e4e92d4554d8941244e53020b521c12297859cdf97e74aaa0b55545b8c763ca3a721ca51cac8ef3f4394b986c55f464316aa8b7b720f72455f7c4274e907babe4656d514644af96d18e2fc74ac6c285645296a4e40c6aaa4a8bd274554634698bb57d5d15f11e5a9c207968cb3830da91453523b99727c2dd2f1452ba2dc8f39414a72872ab25141bf395a332e0e51fd6730c59d731870e557d5d2fc2826c45558d3947e859c4aa32a28cbaba778698b88b89de1de69a8a1de7e80ce7793a214af8ef1e48c9552823f84285548c9de3f90e1195148f01e56f1dc57d672dce514528c2e23949f2d42d47798ec98554d309c96f2dca310a28a5742aa5d4e128a4f93a32260cfd0aaace31e65c9f0c3b162dd6f3942ba4e85b9ca5148f0851a928a5ec9d18d0b1070a32c688ca8a4f88caf6728fd57c2ba31aaa9592f614aaf9ca28c7e8c18aa9d2a297e10e23c30c384af93e13e3f88f1642aa4f917214b50c32be638574295411d23f8991870a2aaa574a38fd5d4a31a631c6845155528e5749d3bd852cc09527c584d717e7e8685612d42c25545ab42488aa8378ae96117a4e9461a1394911812ba5a9ee14624457cfd16a31d850214b993e0ab5755568428ec097546430cb315564cef30451434c584b512a2b4790508955145a8bd2242d458c2d58f6141ec2f97a488244b70915141222c96a2eca51a30b72de13ec795f0a5122378bf1c463d630bd584c10ae89134c5d8b504898f2deae8fd62c2ec5aaea1a61852445ab1e58c2f4bb57c2542d4d1176528254d309f2d45d9667084289108530431c2ac1f4b3304488ae326305753bd69)))))
(br 145
(br 119
(k 9 17 0x34461c2cc2ccfd18e3943944eb46c085e98519d3f5751651bd2ca6158119d1d2ba8e09756452156c2da1216e5811b91fa4857556d67034c675a115e5d5210af11e18659b0a1fa3344ec66b7ae0ab635d691690cd635411390993941e461491182c0806b59cd199d46446b1a0d76453927468c394ce8465676149d3f4b4859c55a7211a07f15e559ca0d33949d0c33358d19131c264156d09862bc61cc698130ace9fa1d2bd83059d19a35d696ec61c59c635c92de1833f581464614614fd234638c39195ec382614fd17b335692cd590da83423ea42578df99d2cc245cd04e9663625798d35c8d0b30b30d199a11b68c9163d9d0cd0d59872441f4478a33359d0af03cb4e66866b1e59b761872e6489ae0e4aea3f4cf08b09928c598ba956df8c78bd9ee57857b0617b1e4728558af24428c579fad0acea08b99a319a1a26ec6f4599bf1a70ab3ddbb2bc2bd8f0c0b7630e668deb1ed0b3a03c95edd8669666bad2ae8122c6a720e12f468b1a1bf635850d10992f59f0c315ebda724e8c498209f156c696f0ab5ec16717a558d3634bd93a0911a64e95e7296906fcaf2decd9ab0c4b42cf9a30af5fc1ac678c4ab65ccd18dfafe4c8d184cb3e34637e4c8af624356b98c49c331ab386259f6fda12755d0b38cf97b274e517b33eae84e97aba819ec696f68c37eb3af615d6c49c8d5b1a5bcb4afe17b3942f4728991a6c68b39754e4b4b2e598c68bd0698ab0558b65985595ec682ad8d5ec274c697b5d4e51753045d4c685cb0a3942acd11751325ea7237e6343dc684638ab6fd670559eeb9834cb318e2e41a6d097ad18d89ab18d68d8957434237a57aba2442446097a3456963c30c488c716715632c2643487b09131ad09861223e8a5274244b909d33459cc7973197342bf96909d1a12e4684cd0ab1f59d3041566349119a698342234a319abf8c78cd8c6b4237aceb7eb38c7ae657859c4e94a2e57548555)
(br 107
(br 114
(k 7 12 0x4e91227c2742558d0a50792741f2529122544c8de03d8f28b89915d504b11fc1623c8b295d2aa1852baaa9891bdb1079604c6922044b1a5281f44494a14a2741ec753262c91e15e0af1ec592441225e8c6b024c89f1671ac9d06b23c4f8990c6aba2bac6989554b2ace18f59d85244224bf89f1325983858d1122644f85b922b982eb16378478770ae8aeab60d656d6732e4785289f1322441349d1dc7b2c4b5)
(k 9 16 0x5e8a095f3e4588a10f924424456c684ad85e9322bcc5b0a585812d42f4c10468489425e8122384bd5549d0aa82858d384bd18b3ccb50624ca9424e92a1a1326b395b36231c15edcb1a6446c463d9313a37e5fcc7b1aaab0a1852742755f161634f94e41d15cd5f0cf95f3e46087096ab385ccbd4fc1552d44e94230457cf963c3e49502947098d55456cb9abe5a85a95f2742d43855f2b663b0aba82844a96116a3440af554af9752d4e163c798c795f3e43e4c585e96a5cd3f0b185eb765a858cb563408f5d41dcaf2d44895f38458cf31f2c2ad20cf9b159cb50469552745a96763459cc68a119ab985a82844e926c6b160af3344e86ed8f11227cc589d1325aac204eca11a117aaab1a2c49d15e5a4155584284b1274a30af0af15563c9d16757cc7185024ca12f45d89f9462aa13aaf96ed0816e67946c58638790de0f2aa88d2bc910c695e0ee57c48b0a65423cb98c6abe0a311ec784eabeb384e85c91a2f44895ed08da9851836558b07d13a285752d4e104c9822aa4e84c96a16632caf0cf6743f9b13ce37eb48cf1b12d27b98363c2d41acc1181274362f096911ec185a9eebf83dc4e96a2c4608cb122cfb160af6fc63c9318f15ec184899f15563ccf59c0d616d9f09d34e518af16733c5a45784f9ee33d8f0bf9cf60c5fdab2cd733cc15e2fc6845f98d275410795a42cc578669462d26085cd3f2feca8c6b0a4680b65192212263830c9118928c59c6255b31c2cec4b1a4e8c6ad22d219f56cc7304a13e55d))
(br 89
(k 8 15 0x3c813a3cac20fd5fc61c3f57f59cc32bc2be618b797f3345196e1692dcd3035837ab62ce2babf8bd30c17a61ac25796a1670baaaaae97363c16a2ed672c60b559d831a62d2adabe5bcc70508953342ce4aa8212a12aa09fa1672bcb509534ccf2b6504ae98168c4284596214159c6f0cf0b716732e504cf2ac69b1a0932fe132274772bc33c8f13e5a8604224cd1fc60466b1a2825285a95e5f8ac95d0f62b21ed1916a2ba59d413067e8352df97e132504cf0bf5fc33d975ece50d31552741864f85297e5a82f58d2f6ba82fe5faf62827c99a0c32f63c85d4bd9811e4c696e1862f6a097e2b22e4c096a7284e8c3272334c71a92e60a15d55b15f5842fc274baae611661aaa909d22de13e2b257874aaa1552bc2bc4fb065b55d5fc0c5aba554b493ebfb462fecb8cb8c185b55d27cb49815fc5753f19eb98575831832825d88f18e0b6386b6857975504cf59cf3)
(br 95
(k 9 15 0x216ba9631632eac2a7210a3e43e4a093a1f22aa85aea58ccd058cb561413229585275811952f62f6b08b0ac6066b162ce6184eae6aa861ac6c684eb020d239a5c88b94abaa422aa06158b5055d2ca1a127c57aaa488122b397b2ea1965baaa528e695b6042f6232c6ab21731732bd8d2de5ed5505aace18d0932b6c4922aa849879091334acb3aae8b995b15ec085e8e92825ec504c096a3f57518d04898919aae98d554335750ae96ac0b164e85557f05a8e3b626a4735815758b58ce51592ea0b5294e5057ab2575812d216a608609690af2be7292233e5ec5a89968c674d1abe2bd8d1c360415ec08ac8af634aa857aba3462da9c95d57d7f0c0b3eba8d1b2e1592aacf8cfaba2aa6546696d302c68ae98d0a5555755cc33e9c96118931a5bd552ea60463466abac593a2aa18d5d4c285d59f31a30d5559c63457d7532a605731bf31a5cc5cd5f2d25d4c096162c172d1857afe17ab98578d362d5d4840d62ad8b58cf7)
(k 9 15 0x1222d46785a8cf3943345a8679695744e862c4a96e2bc910d195d244e52426982bc33e5eaea5098e0c0b3e13ab798e19a31c4e9871ca5d49f0e52422aa6396e18e18e5a9762de30a57cb5175484484c085a9cacf9a67485e8cd5a4d32be4891e2ac11e1e4b722c518274b71dc15627450aba3f82ba59c8f5d4af8af96f2ac5bcaf8ba91e5098e1462c64899e2ba2d40911e5a304eab65758b08f21464c68c334851fd5527c1323165549127cb3b1a15a07d62c555972ac4788b07f10a1e445ace07f59cb533c0ab1f41955524422c4894a07d4fc0fa3c8b51fc9d0aa8f24f84884f8f22ac5a91e5b9ca16a1753349f17531c23c13e31d554e58502447927ce50a31750a517230d5509d5849f04f8c730aad8afac219a67d5523d211810c0ab60775cd5f484c5890872976b3822c8d1422d57f12113a242488c716a6358509d2f4b73a42baad98b2ce1730b762d5d504618b183c8c6942ae91613a688b189d06b2446983596a7295e0d106b4842feb7aba1325d91e2ac3f87e8ce97f17f5545bd8b5745545758b0e95cd2127c24422cba91e1165d99e1555ccb39210bf8ea31633a2857f0ee3e95518b23c63d67574af3cccb)))))
(br 140
(br 114
(k 9 15 0x30a3460af06bab2d09932d5b51a11a12e6daaae31e2b6b3aca0b30a39663796ac2b021856057b0cb1662fc778cf57cc987caf66849f95b67c30a4fc6f2d41f45a9826046a4302d1989322ad8224e11550d3784af99b2e63c8cd973604346b98bf305a155c286378a19a968cdc8ce9b979416e2ae4f8b397ed19722ae2ae5fb027eaea19328e17aadb021a160589163042b165ccbf85ecb368cb3abe1667155b5c417335d5f18f0b556d670d31a957c6a4adace5986ed5b0ce95b3e4b30d719b2e6b38c7b3ad0aae1ae62d635d40b32e41e4a561430d631a104489f1c2d08a562557085346c98378dc94a5a817ec290a326d1af6aab620bf5d4b298130a22e6982d42d5b91a61c7684bf5d45cc34d5b1cd33ad085fa7ec082bdb10d3684c09b9614590b317535265857cb333c32c19e59ae65b8b50cb27e27e59822cb333cd30d33bc166ba9a918368433c5d55b60418669b0a5fb460dcb066b8bf0b3aea5ec306af844b725cd852ca1a6c09661675d42de69b0a30ac5869b02678c28b3aea2cec0a7e352684c29f237a8a2ce61cb98699de09d1327796f11e10a4f9561a61a677973063d553bcab68468cb9861973614c59671850b559cd757c15630c9d145224c084e889302d097e2be2ce63cb795f2ad9302bc6f1566045f92a0e25a8ad022cb312a2d434cab6842ad9322451435d591592aec0932678b386c5675146746b866a8664c5b85aaceac85fac62b20b55cd676053f0cf01bccf2cc47abe13a6b84495f1725f862cbf1aeb1834c5f8d75d5573e58d)
(k 9 14 0x4eabe2c6ba8645752c6ab8c1870ccd8d3abed0ada2e6ba96551431a66ad20af684ca9420de1a6d1869962c28d0966698c306f2bc950d0b1ae08af60c69b42c2866cd15d4c093aa28142dab420a135d691570b316e0fa6786f35cd10a10d35058b34ccf17ac098d2bcb318b0a395eb48c196957cd709d6e4b33021a613a599425044e9731ecc19aebab0a5a8468ad169057ad25997a2aa18b34ccf15e34d8d5a4950d09666347ca8a0d215e1122ae4a99e12a274d32cd750afad26599a70862d693047e85a46f10a2aa55d751931590b9555a1059aaa0de1666197ab48c6ae25d4cd1551751755ecc113f6349d0c096970430ce08c0ace2b259c684578992cd9d0608de6bb0a3025a4b38604b356d713f4704578aab420ab07930da10b3986ba8af614214d1514ef06896a3f42ace0833cb52eab8b260b51815c4d0ae604a9ded08b52acb30bb1592bc5d5451832d41ae5a9a208f33cd35a41deb48b98b48de2acd13040b35d4b516d0ef6c469a8a16ac082bd632ea1de69ad23021ae2cd693058506baea13e33c578cd97335d453e4f3))
(br 160
(k 8 11 0x2aa489ca0679ca5758b614b48528cd064d9733c3a58f5ccb30c2ae617365cc799e2e6b485f8c7ae6598e48c7b4261458d930f30f32d56962cd7034da32e6678335a114a34cc28bd95d2acb30915a4ef04e8bf57433ccd0594cf059aaa2beb4b0a5a8ba869ad23e4cd0f91693345a96ae299ab499e27d8b0b509d18b2d58f6142d2698cd1692d55f574e10d70bf63433c0a12f4cf6342fcf90d08af5ecc68f9574cd018555326ba85b57512263cd70cd554b2aba3445d58533cb50508ab6ec0a1674e099ac78c296a57d693dd13)
(br 105
(br 170
(k 8 14 0x4fb3e5bc5bc30c5a96f1727ba2611e30a574e105a91e27c8932c2ac579de2fc196578bf0af11e224244bf3a4224e10af17a77ab609927c5c851c8f0aeabe4f85a49f18e2dd6f38428a5a447a1627ca396a708991671bcaf09d2d45748d145264af15d31c4785a98d28a4f84c8cd17232e59caf484e90ae8e52e6a28ad9211ca5a4cd2fc2424c8668de7796610a3bc2d477ac209d17e23c558b33bc6f18e15650c4f9e660830ca1050a26478169285131e425411aae8cd167514792cc11eae8b908b2ba1c4509672ccb516911e489c209162c62d212fc25427c8904499a59c4582ac7915e5a96626427c5b922728f30b91212ac264b33bccf)
(k 9 15 0x32c12a5d51315b2ea16a578bab4665cb30b702841bccd574cf13e89b1608d1225786697a65833d1750ce1048a2662ca18b90508f2599f213e2ea478cb31605c8cd122cf8c118b2d48f0ad11e31e5099e37662d6f44c126908cd2265d4bf3dc2cca1850cab166d0861aea2bcef02d4e128415e2d4b32fc16e5999616e10e2bc5a45996e6588f15d1d219a3a53f1ca2725146d55d3227c85a8e51eec282e5215a4bf62c1853857528a33ab48ba8b31752d5210c72422cc4e4bf3225a4f908f3955b0ae87c9162e435b1607b27c22d8b05bb165f942342614b48598d0aba2bab499a30a30aae96a708478cf0c88b53164f8bf09933cb314556ce544d5f0a10d0942678608cf57c1acaf1ee27c578f92842842858d57dc10cf19f31e50850abece84f95b27e6585783789f38428e70a7e2ba22c62cb504c88b65ce533c2d42d4728eeaf831d5f0cd28a28a7299e7c9661450509932bc1bcb716d10e4fabe59865ab61471dc51ccb4fce901427099e59857c67b4264c7c95e4fd670634b4891242ce9ee1f210e6786696615d27c5753f09f0a28de668cf57c13a4596e7bb1616a16e7bace16d15e2e4574910a1514f90cd2be0cd57c872cc61c5d43e58d57d850b51812ba488cd28a9f9d25f89f8cf50c56c322c988b2cc3a4e099a50c6e5673bd73))
(br 170
(br 95
(k 8 13 0x5986f0cd33c484650872bc7285755b14a36245d8519e242182ae82acc10cd2ce67b422bcef2443942ccb3865ccd09f2e6d196e679bf052a2eb39cad085d4166d09891751176245bb62c59ca6455b2d2ab81722455b39439413e72899244cf2f42445a831a5a94a06194a90b8a22e18645caf173173514c69b157c910df95f24489614304488b3891484cf0af0a5122909635a41221c4b192133cbd3dc59c35890932624778b3ae60b54849c9751ca2bcc309f19a2d433490aea37a16a31657c8918b27ccd574484aea72079334e508519527416a9094a16e5c5451674e4294e5139565852cc2f42dd450334b32ea2bdb11bd346d08c75741224e8a5166728d098532a9c8668a50862452156ce9)
(k 9 16 0x244cf042b262e419a19a47942678b09827ba263942445845e8a50b38c3295853dc0e5244f733c33ce132c31aae89d1ca31cb304f9661662de194a532cf30d11ca10e6084397214a4e8274b99a22e49105789d1ec3dcdf8578f707b2756717364ca5051ace22ccf06885c966b383d8fa50cb9982342182b48d08cb29430eb399e48a422d25e9de31a1735d46246195e2ea6c55f1ec2849103e8de5842cc5d557122678b90d70684d757cab96612255ccf2d250aba19e23c6b867922688488a1027c611426b9665e8b28166c6996166224a51bc4c8c695e0de4896135ddb19e19631a598b38b39ae37aae13a30a635590d71f41f491091326478b09965e9ca19615d5a422c47b0a6b8ae9730cf2e665aae2e6599e60af0cb4858531a30a6082ceaf8cf32c2ba5095f44c32c8f0c28de57cd71ec32a908c79215a47282e6a299663415e379aec2922342122305130891825a4d716932cbd3dc02e8de72879ae26b831a97ae631aaf9960c79ab35c578c792f5cc63587175625851a3326af82f58d18d3942bd2116718f5cd7518f0cd57d5d0d72c21cac692161da12cc2bc378ba8d0aba2f4b89ae15e15eaf9962361124e8af17f2de5985798957c57d7531d5b3a4b5))
(k 9 16 0xb31aeb49450adad25e85ccd70bd59d750ba8c59676d4b31b55a435d3f57444c3828995b2e6598a296915d2d2bf8baae62d2899ae62c724ba9451756c56761433c13a5986146f1e4b08b98892c4d70b323c2c20f6589ae2cd5b0b319e18f64c1663d85998627d852b60f6679ae89823c598d72cec699672862c64c9f8cf59cbf8d732c30a6b835ccf62c608c58d75a5133dc1ca5b5450d70c732d7517117135c5d55b0dcb624858529435c0be5b8ad96716e479960f64f8ad96728e35caf1769f818651cb098d5ccc58c2afe59caf13e1ca2e6b897f2b628ac28c481bd0b5cc61ace18b2e6d0aba584d715d31c574ba9850af59c30aad97f19a59cc7484b33a42e62ccb19ae0c142c2e5212c6c58ad9451bf2427b96306f2ccaf0f75d42ccef04a96e33c4f86255b2e68582d2aea165d8b98678b713eae966272618c898314a30467a262c25c4ae98562c5155b23c3524796a14a274b18b535c30cbd95d1852d455d910b556cb33942cc56ce559c484684b4a2631a31a514f91730a13e55d1b55c4b694567caea7e61417a5a95d28a335690c130a18d484ae9453e4485691ad8b169145244122575e762c5a4bd67424c27c8b2d258cd70a50dc9567c8196cdb0a9085085094a484304b56849face7b8b385b89f62c5cc3dd8b2ce458b39760de1ca2e6ae9753465148b1867c8b98ae9962ec7cb0a2ea514c28e51751ca5a94a19a2749c8bd94516d4e4790cd272468d48ae9751cad0885a7e5a96628a14518edc8b55d55b02bcc36e45a84c8a297530a2e65b91630cf90624a116abaab631656c61d7531237227d850a2b0a5a8528cd684b3484e957cbf))))))))
(br 172
(br 125
(br 175
(k 8 18 0x2cc55430c2dc916343465aac2059cc363523166788c10c716ea296964c67cc88d18b99a3645990395a335691b1a2e6c78cc98d2bac18ae98f61c12a32ca5191254589ca2e65a8c12dc43cb304a8c12dcc309912a63868ccb1664f86189f35d9316930a304528c898d2d25c4c28c79823d8304714c29cd294b7664614b99220b52cc588a55b5a718d584fd15d2e65ec0ad966f18cb34ebd98f091b8ac18da95b3465cd936640e548d7b0c997b48d73644322c19875a46645758731eb682cd6d3065a4bd9936353914531a4e47e8c696a2f616f394c32e65993f0b9966608bd9675a52f)
(br 120
(k 8 15 0xd38c7a365cc43d632de33e27269d470d74ec5bcc356c63cb995b10f58d850264c360cc98d38b7b269d9470c39732f630eb4a8e30d390c346cb315b2d22cc56cb197e5b8a385bb4e878a393ec18ab0b327250c2444d96ec7851cfd16746c43d9330c50c50d934ec336b397b2d22d210e5a48513630a58ae69792e171684c28a398f46c3067e96f6742dc26d3b13ec9847a8614743c6145bb1e9c85b8cc8e29781557116a09b2d4bd06b8c75c45e8fa2c451c9792a215693042366b8cb1872fc598b394731e58cab4fc27c5bc4d96e31c07b69c558cf96e2c66392a09518e2dcb1b4e2ce4fcb1b26cc8254ef27ec29fa15617b6ec5a55b2e64f8634b70ec92226dd15bcb1856cbd9de2f64f9660d759c27d6f4fd1b19f2ce162304c397316767dbb19f18759d370cb4fcb18ad8bda8e59c9f8b713f27cb34e523)
(br 164
(k 6 12 0x16a16ac08c298d3027e8c9b3a0b996e48cc3ab6304b33945aa4630ccdace246b1816eddb0ea38c69475bd1b016ab39a730e91b02b08b79931993023943f58d1812d5871875ec1822cd931873722cd855cd2f)
(k 9 17 0xfd30668ccb961272514b19870b9b1e2e6c3877b0630e60cc7a1e2e663d2f5a418d3065aa3656c46ccc9fab78b787385bd993bcfd068d1b5bd5d48c346b79432b63469187eac69f816e5f8394b743c10eb39de27d8311b1faf298f0b768c63ad216a2dd5b0c389f63c8788c9de60860a7e1ca46c428b52ccb0a8e0bdb4666d472861462d45f8b31822dc5dace0e56e4b08598c168d734bc1ec31cb09822cce719f1631bb26ecfa720488f2305393bc58c2ac5dace9f82fd672e661c9fb3a1632fc7785da7e8d89fb261fab0a4628e61c558b19ce1ce1fa244728b51fd8f14312358cad8b4b062325a57b23c0c1ad2c78b0b0e5ed472464f825c2f63e88d26c2349f3040793f4b30fd30c2cc6098e4a8bd0559822f461922186529de18e2dc60cb98c14e4c9858cfd30c3956143c2dc2ec970911fa394a51732f6658b99872f65a4c111b30e2d2b996a2e661cb3966978ae0b392aa2859d8d17b514910a517b51451491139634850c88910f217a8c8fa344e50eab02664729820950795c5cd1852e65b46083c8c160d191851222f65cc95644fd046c910913f4608852355d105a1059a5e5845ec2a858d232868c864c9796a1ad2d573161232c3b021812ec588c090f2cc164b564450c2cd2f3261666359119343d99394286ad92f0b3a5ec289d861a5ec993f5141cac08e68951e49185d8a314a2ac618bf1942465d8598bb1222d4c28b2468c69812de246c99632f6392614c0ae60bb195870d3b02246ce8c3b266158346430ac6875472a4664cc2b0237a48c48ca530accb227e8734fd30219923460c4a9814644bca12aa1fa5a9664dc236664fd12364ca196158cc109fa5e34230c63d855cc342b9859af661547087a8ec18599ce2e616667c5cd9956c2aa2ccef5ecb18c6ace18558d3f0952fd234e499))))
(br 174
(k 9 17 0xcd96f48cb988793f0615c9274c08911829187258557d7f0d084fcd717ecd8ce99b5fc2fee18c768c31d7348c244c6b0e8d8b98cf55c704ca8b1859d855cc48d8d1a312359d831a3167614b9b0ed0a72074abe39c32e5997343c5cc55d5f15f4dc55c55d7343ca168461d3f1670b99832f6634ef6ecd19a71b51cf654c6afe1832f69c8e29955cc738b99393dc5bcb39e62e6d38a48655bd2bd7f2852378468cb98605236f466c790182bfa4650a7e2ae57cb189c91b1420ef30467aae14279ae6d084dd3f0c148c6515f30e5cc4dd3f1731992cabf8fd48c2e65fca31fa55cc117331a19a3057f28a2fe61d391fa2e6ab9661374fce9235cd17306d46b8d6acec68b6b5236ac08cdaca33660c7c5491f12659548c1a32c6e4b0e5cc392a4b36346afb0abf819b2bd670ca96260ccaace58cc69ae32c394bf16d17a59afe342b9a468d8c3833d732ce5eda10b3b42af8376b3b06654bd8c3ae62cabf89b8d7635230ca95e33ee083cd7330626e5ccc3ac6d0b0a9c84dcaf85cd5f5eda155cb51a713960c60d670c6b8a3cd9d18130e63cc197346c60c60d0b3361a62d51b55c38ab39bb5ec60c35d7f33a2ae1832cd231ce2fe9bb4633a55c5fcf35cc60c60d1b0dda36b39a708dacece8638f35cc3bc89887ae61de8daae2ce46d7b684570718f71aebf86657f1eeb38bf8b3b467e8d1b4e67460d5757c65c9b97316730665c6b4d0af65cd3918710b5cc61d9b67465c6ed673cc5ec614bd8b3306b38ddae663d1b0f31ae10b60cb32f610b35d9b1831836ecbdace6757f2bd69)
(br 104
(br 195
(k 9 15 0xc1a32c68aaa1e2d455491999244e50d0ace17a216c2830d671de2c66b8b32da91afe15568470c8db0a0b3274a30b3a36ea85551b1675fd7b0b3b422fec2b1a19e34232ec290b0b7166ad8c15fd0f664634634cf50c1f460cc68b32342cc8503798256c1bcb32745b4bf9432d41ae186598ab182bf8cf2b687b7a788714c19822f446cbf92f38c6796a16a7385a9373dc570bf96aaf81a12f57f1625a85aa86634af025cb711b2da598c69464685b8af3064a811abf9435b4b509b09dafec68aa96a16aa197a7882f4b696a43c4bcbf9ce03597a42d7f19e0b3216bf84da365f9e24284d8c69555fc68cc692f59c21678b3a17e17e59c63cd73c416ad08bf0973c55546c3c543245691ad33221ec288799f64450d7b0a1b22c686b89b9c639c5ecd695e15ec695f2d430a5a8850d696a1ce4295e16a2bd910af6342cd5f5a42da235b906e46b615670519662b687b7a06b2d42745187d16d2d456c916e4d70b32f64d8e298568c33c2ccbf21448cbd95f63433d433c4614b28b51c137a4284e9c13325e84d885b46b498d55539)
(br 209
(k 8 12 0x12255cb53222ce60c5a9432ae8c8cd9912e613b554bf0b915f1841cac98cf55cc1a32a287385ed5548d99060d1b0b35fc635572d41e64299e8db1e5fc5fd6317f4fc50cbf9ee5ab4257d6905a8678bf9eed0871abe3bc57c7b8f30c73bc970afafe2f6a18afaae738bf5a4c10b48c139c4b8b38aa92211e639690971eeafa46091abeaa97e2be3cc718ad95f39cb54e42f4cea8659c5e8858b52fccf11b1224b96a23651ad22aa50c47859cbf11e6796e236ad859ccf16e9f85e81acc31961965b8c759d230b799328c59ca1af62da5a95704d8a31a5693042365e8b48518971265e90a0fa0c24983890e214b50b712e1826188d99e46855ccf1462ae5f86098e4c8af90b2762ce9c8b99ce55c9d2ccf1)
(k 9 16 0x6451b2c6bf8f73261ee8d95e50c46cbf8912dad08d0aae57c43c6149d0b788daf672aaacc8b39571672d446d690b485aaaa528464e51222d24ecb525c232664e50d71965a4b548c46c2ae5a9ca23439c8513a59afe23215e33d691cea1b1a0bd9577251908d644274ccaaa2ae5a8236c28cd97b5fcb7aaa2feaf92221e39ccc88d99960c2fc915a545017ece8d72864d846cef31c50c7190ab4887863ad2aa9822d235c978b492f59cce84dc2cd9755c55d9d2aac98b48cc99d0d760d5b2aa2cc898cc865b363365ec4bb1a30a598b499b63c2fc6bb06b3a360fa15b5546b0cb59c56cd70c2a1e5bcab8deaf60de23464499514186b18b1b422be25d9310b46d8d2cc63c348712c62c62365e8b52cc634950d0ac60aacc8f72442364b8beb485557b063aaacc9693042ce778b399626c36a51ce716e15e619662c666426c30d3b634d748d7f0e70bd1975ec5a4c6afe5b49717b33d433c42c68d8b48bfabe858c88c8b063225a4578cc9832da78b0aad85f8c185f8cb66c615972fe1e260d8d0ef5ed2359c32278a8610b246cc8cc8cface64c5a563614c78b4b2212357d8d1c12d210acc8919362b6c898d17f19964d5f5ed554e42aaa288798d2aa4e85554524455c4896a1555159910f2462e61ce598644d7264a191a1ce48c48c6b1834dc429730879c62da7395e5a856d7b18f58c64cbd95b5fc26457ae6aaa721231851935ed9b59c4e55b0395ccbf858d7f2e659c5557b05fc851671662a9322544eb8a2785bd7f17f4e4b9858cb7b7a166a28b9a726b8c991b28a66567059a8a4fd9d60c5fc5fd9917f16748d836340b53326b8b3b1a6752317318f5bcb197b12f59ccf17f2ce5ec11ac6ac64b9222ce342c68644b34e56d19326e644b98b999e305573c595)))
(br 97
(br 209
(k 9 17 0x17a3cc9b8f75a45fc9ba462467787791b56c65ca398715558cab9730b3196b385a4798e54640e559cb348d7f0b50e555cc69692169b8e797b3065ccb19572fc2cc12a66ad233ab3b3a7e8f2182bf8728cd8deaba3209d48c6091a2e6aa8b49572ce698b397e27255cb4a6e778b99634bda10698e91deaa8bf26e0635553bd3915531a728735812d43bcfd48c26e2ae554e51664f855ce533c5f872830ebd9667e9de8c93217a30e749710bf0b33a59919948da12d448d1912361cb18c2af6bf825c5ab1a12e1d25a9220b52cec6af6c98c9aae728c1064d5739464c4647bb0abf8e11d2a28b38275672fc2323c88d17e1c25a9667e831a599c256c2d4e91ad395390f72ae3f56957c5b4d095b17f6146087497e15757cd305a9ca9b831ab39732f65fccd0b5187182bf89d604122604b539523057d45674c68e10cf33e5fd8117f3cd195242d22162197e2c64bc2855f2ce658b491e2c65a45fd5f26e4d85b9371963bc7b09c847b264b99d09746d5b19d0b9aaa0a15cd9d32c33a55cbf59c7785a8979424799e13e1554bcafa262b60cd2849f4dc3368995b23c23d671de6082725a8fd2ae5f89f2e613b2fddf0bf2aedf84b84fb0e30e1422f5692fc4ed372e6bf8c3872aae7796f0ceab659cc985a463a165ed7f0bd999396d096955c9cabe598ad877828442c8f4dd7f6746746755f32c32c31cef0a14dce902f4a14dc778cb59c1cf4ec4e8b61fc5a97b01649911a0caafe2c93acc813ad3ab65fd853f42d22d29dafe59c67a3613a2f6bf8bd93e31a31d5f4e4b348cf1)
(br 202
(k 9 17 0x3f42c8952e256c48c1d2919422e6aa9812859f2c69c8bf8b1a725a8fd173664a2b0a1fa514c099925464caa8d330623656c7eb0e43c3f4a2b0a30e554ad92a3021de2fcfd5cd6709524631ac399119143d7b05ab0219acc9451193f57168428a4ecb32b60b2919fa1669c8b8ac2778599731a67987b859d233bc9103c93a2464a860d852d448cef196708b884e9811ee515851193cca1137122748254ef08d1e6599825782d44e8c1554304a2a3213a634ef1230b32b6302b3963464fd0d32467b85a9d24c867859c9d13256cb30d719e1422755b0a10552645549d2cdbd0c18b19422fec39660dfac6bf97b2da9195505910b2fe59ae61322aa4889c942adb423042724bca10592747e8cc8599fa332b3ada0b31bc3289b145284246508cf0cf0b528abf90f10f42cb309f25e1ec9b1648d614034b0a5995b2464e8c16b407d27456ca125c35c4bc9b3042cedf8adade2f61d2c0afe13b2e6bf8e92845ecadb4e674b31730b358c5cc32d9359c4bca12b667ae27881995fc59ccc8a13a5233341829b8b083847496a182e6afe16a4ea462fe8cb021423345a89d0bfa46c68c09827885fcf317334c56cf151549)
(k 9 16 0x19e899830c2afe59d630d748cb983bc6b8953f46141d25e96a30a7ea723423a45fcf1604146788fd1deccab621675446c5cd0b3f4879661326847e86b88d96637a1fae49d5166ad9e218567cceace17f6f57117110f0a11ae43c678b33c47eb0ac08668e514643c48c42ca30cf43cf10bf14a7e810b274f13f4728cd2cd991642da5e8b48fd674d095f1e26b8cd9de19e898334e90a33c55b07913b2168795b2cc0d7244508509665fcf11fab4b320e51e24e5230e533c2d4b30e53f42f5696b4246cca92059a1e78828cf10b31de8793a08d17a78ad22fe2feb49390b30b2166508b69ae788c09393a4b50af912164604913945b45f8858b95cc4ecb197335c779fac2b7210b1495ec58c8597e2aa2fd3b13b13b13b61448d0b58cd75fc57c9186fd635fc5f9236ecbd95f17b4bc4ed0b0bd9e24e5ab30659870878a5e4e4cf59c2f6918919832ccef1690ddafe918b34dc57d136343344884dcc13dc2be4e8b54e4c6812e6159932255491155232c68614615815fc48d8d2ca5a9ca26eb4848d7f17e7e8615233425ec2f663519524ef0990e23f4bd85f84888f56cbf95f25e4b83885a89728448ad21fa1f435caa96a28c4bd7b30427c0e92dd5b2762b63789b93e5ed7f1995bc2feadabe16677a46789361ca3225557b17b2f46357118152561)))
(br 90
(br 209
(k 9 16 0x18f55446c46cf117f50c5ecbfb42272afb5ab485f8d09ee39c9c8f28795a15a4f15b43c4d0850d190e728ed09236b58117f1ad2319e4fc2ce918bfabe4b96916919e2d28c92346ce330e66c684f10b32ceb493716957c4dc748b348dd515f1632365a4f16d446c33d9315f48c246af96768555634bd15f0bf9e2b696317a2fe58dcb15f51c5ecb185fad28d8c38e723248c3c4c997f5a43267188c9230913c57f1cf326ad9423261b95a45a4b328abf92f57dd316917f3c45155f23634c39c5f8d34e41c29c8635a13a2724f111b5a4bd55458cbd878973342342b1a721e2a298d18717f5cd8114557ce961430ec086b57f236b483a469aaaa2816742d7f32663d6919334e5fc97b022d27e8aaa8ad085fc50d196042ccfd0d3514990bf9932cc32c5f8509664b8a1ab61666785f85f96633d1b0b694218e2fcb3304f11691fa5155f5c42dc4f8b095714a2ce4899e4bc33c684634cf0b74e5551ce4dc2ce32d8d065afec0a462b8738b9a46136635192aa4c832cb71ce182244bf19e0e626c3e966788342bfa8a6d4ea84b8b399e48c48ce91e115725cb36349cabe728678e90598e96b459c48ce96557f18569c97827e91baa734daac255c6b4725853f461432d3f0bf91357c8c8aba6e59813e59afe9189183c55f17f48cb37942fe9b819ed0b928c86597f48c2769b92360478ace2be61c57cb3a4616148cc9a6e74b1a19330ab98c9abe2ce342ab97f1663cd1951549)
(k 9 15 0x13909b5a4b3b5a5e9bd3221ad4e5c12921c95c439ede9431bd0893a4b117f2864db0258459c48d7f2c250d8d1810b0b06de858991136d6aca72873dc91696e4b6b72326e488d9a66a4b30c9ab62dabfb7a2be2362cd636343f44bcb33021b92cc38c479369c86e5392d250b8213a4dc1e28d88dad2336dcad2276deafe0e71e2ada726356d0c69695fc46c91a725e9ae1a14e410b64d8134221edcae627e35c39c6b98156c599e217b56cc0b7a0f158d8d3a41c6bf83c4d0afe73d9f376216c989cae64bc4fc5f842cf14bd1b59d8509f8cf2262cd2f0f150cb0835ca18678c78b335c5fa361d2979e2de838c4bcbf59c5ccb683c56d59cb316d1126b86b8b397e26c479221ce244b6a867e81d2dc87496226d931bb2e63a52f1672e6a196160435a5e8b3a5e2e635aad8b9b421e2a185face8dad2ea8b880bf3c5fb5a5ad3220f126c7c4235c93221322bdc13429cb0a0bf1d25c4f16f42362cc5a4cf2f412f66dc919f12e19e8db5a685856355532634cc1891059604604e9181246555b71f939224474874b024c85fd8168464cfc8c1091091165c90b3922c09fa2da246246ad891ac6dc8d0ae60d3814ec8479637545b4d76441d2bd874ac65cd554e435c1543093a2847642cc9d1647e8c18910d73a48d1b915b2cee4ada78b0a0c9aaa43c69a8a0d3285c9073b92322724793f45ccc10bfa1e2b664ccd885b0e4dce9069b2650cbfa32c08599d514211a748c6ada78ae20bf9222ce7896148c33e74848cb99221e548ce90919d2e6afe1ad392bfb4e4bc2fee69872b6246b9ac226e66d5760464c33c64d3f1667887997f4654552595))
(k 8 12 0x9131a332878bd98d18d43d5512319e184a1a32728a19237544a8bd28c50826cbd464728b097f0e564c48a1ec082cc4a94618528c28d2314314659b1a17a2fc23ccf2443262bead8cca46246c6afe33c2fd2f43cf11430d715538c5f8c289197acf8b3b1a488aa8f10852f417ab3b1a254a308597e3bc30ac89ce13a30ac69e2bd86f44e98d6644a856d552f50f0c2aaa3c4e54e4394c087292219e2fc7392330acc867821d6711e5f89b04509b1644a8b886f1563e9661822ccd73c412a60873885664de9cd68c2144a9e2598599361ce394b108d96659c46cd72fc791233321763c460baa0bf1760853c4e6966cc8b237ab8864442cd766448b0a5248d065059ae2788c28657240b35ecaf9237158d1d560c65581464fd))))))
(br 145
(br 174
(br 170
(br 175
(k 7 11 0x3dd67624356d09891eeba9721a33165c8c58c2ba2624df8932fc26d9909b35c30ae885fb326586584997ec492272afe31221e5ece510f31a37e09f225d118f3dce2b6231668c634f76257f33467435d8d31616a635891b132c2cc65b463466accf8c4b1a6c53918b2e6d0868db13121ae32cc75d4e1)
(k 9 17 0x6657f2bc5ecad8bdace0f359caf0af5bc59c584b395eb98146bd9bb2bd7f6542e635e5bcf32bc9c85a4d895ebf83a2ccafee6b362de0cf3cd672fe3625a59b62c172a08e15d41e631cb08b0aceb99470cfa8ebab4209d3164ddaf28e0ef15e15e6b8579661724ca8e62d7f07099f0e51c266aea06f15e70870b1633e77afe19f5d4bf862ce56bd7b56c1e69b8b312633668dd71a16fc34ccf2442146398210a31624c910b968ce51f61467985a9eee88274ef17b1e6578579eeca85d59b2f61cac583cca315e2cdb109b9ee35c728ef166498c7334274d8867d4112219e69b160ef68cc58cd8e7b16cfb421e6634bf8b098d5ec2445a5611e6c595e70acec481d168da119b2bc11ee78cb62d670cb1b1615632f63166ec342376d8aced18b398e0f70e142c7dace051a6e3bc7db62b78ccae651dcf0b39de33e6c4e132d751691752e662c790c72724e863a6e1a62bcf717b26c62c3dd7335c2f69b97339c39c5d81e4e12cc59cd73ec2ce7d93b16f6acef0b18cd38434c34d8b1a158cbaace65ac218d2bc58c9b9ce16326ed88b385ea8e1363359932c635893943321762d50b3160669cad8936625cf0e158439470b1a6b89b8b19367b833651a8e17ad59debf85a46647d175685bd0c10a35845a860860ac23566c4d726416a16626cc16c4af0518c15fd990b1ae6d0b2a1756c4ce85ab121bd2bd691210f659da116334cb905ab622ce0a159cb52e6d08ce8b99756841429cb124e85785796ab49c21a37446258b1995bcbd87b9a15cc6657f0c5ace5ec674bfad20a331ab3b121eeb995e34216ad88d8b1231c2cd7b5d4cd3cd8f))
(br 160
(k 9 15 0x5785b4bab363562cc6ed9b60d4719d16615e634c495e394b331ed78e0b76bd9de0c19753bc306bab3ea382da5e8bd96611e6bcc751d8f1852c268d6f3ec2c26256f0b73ec6bb165cc2c2b78c79a735c23cc78d89aeba846ce52ea17269ce72fc0bb6bcaf0bab323b232d950b36c56f07bb1e6b85d8b29992cc3cda133663c2cda70d732ccf0ba9a733624446c5b99ad78b918b5bcbf5cc62c31cb0b1e18f31d750b70a131cfd0fd1225d4bf3ed631950bb69c69d9b0bb09b2dccd857b121fa0f76bcaf0ef5d5a702ddaf5d4ceb3ebd83dcbdaea0f75ec5ed75584c4b1e31e5cd8b0bb0ef1613dd7b61c35eb08cdaeab18ca8d19af0fb6c4c299f1d363d7519530a6a5891a366c274ba8624fd2dd8b5bd37057b0618f2bd890ab61c7282ccaf3845cccd877b061662ac6eccb0d715e9db120cf2cd7b08f1ae11eb782756f19e57b16798675a130e62c6ccdeb1237e3859506787f13a2eda11e423c5685696a37662ccd96ade8fa1c2ca823dbb16e2d463d892e4384fd0568f207923cb118b3125c8638b1224cd6c42d45ec9d05a98f384fd195342b683e2ca856b3a6847914266b9232a1d967cc599a3b21de669faccaea376684da9a91756741ded0b0e19a684dab0633a6858b0f0b063c2ba8f0b1637662c2c66b8bf1de2cd836c439e518bab7632d8f30eca8489a319a654d09a918b63d8958567)
(br 180
(k 9 17 0x1c2126608b116a6b82d48f34c19a34d8f32c2de5b98f3ec66428c5ba7e2fe2fec098234ce706991e7987d9370bd35cf7063cb09f61bf5eda351cb98b9a6e1de63cce9b5063dbb38e68d890ef60c142704bdb12cf8c7adae2ace0c4b0e66cb98deaf633ec1b8aad8b09890b708f34c2cccf0489466b9c213f3325198d18331eb08b51a67386ba3618f34ee285cb122ce9c826cb546cf71670c4ade9b9e6c585616168c69dc71a770463d9d1a316734ec1b6a19f16d38e508fb0c767dbb1c768d672f6c48d1b0e5cc59ce399f60c6f459d6d2e618d59cb0b8e37a0a159d6d68c71d9d63dc5063cc116a6b85a8b73ec28c5b851afe0fd312b696a16d5fcc105b860946e2ac2738709370e123cd31962ce5fc32d6f16f4dcf307db1e26c34d373dd8b18718768c63c779375bcc58cf8162c4b8a6858734e33ec1ab634e38a6358f5cc60c284b68b90d7244608c487b942316c78ccb0666b8abf835d7f18962c3359d595cd15c2cc61c3bc4ecc4983705a709c94269d9b56c18e70856d872f677b3a33a56c59afe046d5b69c9fb062c2c388595b5fc27ebfb1e6b871d8f18f6ccd386b99d66cb2ae637a61cd38c19c24ec3853f189336b78b08599cec78ad8b317e5fcf91e63dd8b1872fe62c6b4bf86ed6131aceb1e6846349d98969d371bb0f30f367462ccea3633a6b5bb0e12766f466cd0ada0933cd8b0f30cd584f77141e6d88e4b36c2b1e16616618e7c9ae2366c463dbb18f5fcef0bd96679b060cb316142599e637a5b4ef0ad3dc2e466895122708de8c79c2376b6b0ac4ace578366599371ae1a61c52bc69996c59c21c21363858b5fc68c2d4fd3ec31abf8708c5afed196d3dd5f)
(br 230
(k 9 15 0x31a1f6c7b523a246cc1b0217f77599048b4e3327e870a72d08c1973342ce98915f2b618d684ccae618921e3f4c6adac387e8b99e6c187991b15b6256f0ce9890c49224e8c4a427c856c932926a4c131a0cd3cc7b8d49f2ccafee280f9664c093a63816d990c0b124e419a155d16649d67c39d0f0798f760456d8915b3e5210adb122b64859f15f31cc119d3520e13ec3055b62416d26c3e9cecc9faba860da107dac2d08a12be60d730b9b1e31a60caf9f6b68685832dac58c68c5b5231650afeda8708b96242c226e6bc7d9a1316c7b6a6258118d0f303445cb62708cd5cda13020d18f36047085c8e16b5831730e16b47d8d6b16c78b195b07db1eb9b42b0baa2921f63bac79b315b3a23ed83604306c098f1d52e41f42246b98b3dccd0750e270b626a473cd19370a13022e4284e10e13955b1a91a95b4709f6c4aea05c8fad882e4f333435ec7975336d48cd8c7ac6166162ba8d797f39d5b1f63cd8102c43049b5d48d83e9e62443cd396a42b62c6d78f35d58162c2b65fd8104ed8b26c799721e64881d4f333589594b519d16161c1226a460ac22e6ce9b163c090bd2b0b3ac187096d3062c6d4b1a336085b3a30e172cebea316d6ac21e63bd1b60c2c616a448d6b1630561362c7b022b60b96c470ae6172c08d798f2bece8c58d79a758c3bc60b06b0b4215f5b460d6316d2c2c38b6b1a306c586c5a131a664684ccb06b98224b50b0b067eb0235219a305990cd0e11eeafb1a31e305815fdb53123623523523167b936bf8489a90ceafeb797330662cf30488d8982bf98b60426c3367bafe0d15bcc19e6051b9e77ab63ed895948d)
(br 240
(k 9 17 0x1a360c6058d17f306cc8c09392fecd8c58bfa8f0289cb4262435c584624b0ace4e85fa4232c8596318940a5985989f96362c31a8d8f318b5856704db3662c2cd832c6bf8bfae6579a165466cc598d3420ef674b381de79aced08598bf62d830c108b2e4a4859b162e659cc5b42da8778b38ef3042c8911a116668b2a1fa2443164db2a7d90a0f75fc1fac69c26255f0bfb3a62409b5fce70b33bcaf2be1ee1cebf87bb12c5860daf0b32c6bf85782bd9d35ebd99b59c655730598d759cd7b1679aca048b2ab08c19952fec08c1b4235e0fac1aea1c2c485842bd835856d6b451da906048960d8d0c1a723068db426242443c8245d5112c58d3b42ca81c2c1b626a4225951836842e444b12ba88a1a9624bf81cf2cc5ca725d5a131a624e157c59c2cec19892cc166b393762c62c23cc59892e415e9b8fa7382241f47926cfb0c4a6e15f312c59360fa7d9ee428ba85d5a10deb42da88db5ac187eb0228e362c1afe09d5d4448916241228d8daafec69ca17f1755cc1f6bab5eca8d486c4bfb7a6557517f5242bd8166c336336654f359c37ad49955fd890bf8fd2725bc58cb7aead48bab0205eddd6bda932a6f58917f0b95d4f717306bac6d78d7a6e312b79e6c5aca5a82fe26eb78bfa7e16f19e799a3332b3b12e29a71472fe09d384b6b12a485ec6f56709b9e62dc65adec4b2a18962c0bd9e631dbd1953e58959cb9839ec5862cc6b6626ed5b8ac4879865a8ecdafe578d7835d9b5fc1a348487867af6b396f62575068dc335e61c6fc7b90b66dc50cf17e3ec9baf61f6a39736840579e6b384f8c49cebf96611b3169f8c58c5b32bf81ed1b0e15fc4d88d9e62fe7c95e2e65fd7535c0fd62ce72e659c6657f2fc6bc6bd751895bcfb60c5d4bf830e1f6bdb8ad08bdaea1fac6862da12eac49c20c4aea6757b199634f757ca1)
(br 90
(br 260
(k 9 15 0x4d8fd60446c60547059d3963435ec598d1c2b0b062ce2c25b459d812bc32c3cd8162d8f75460da1044b1a2725fcc695e5240d795ebfb1ec085ccc1b6216d63c6bd73306d3b42da8cd8c11122c209b6bd811fa4e4550fd3624e41e4c0ac21d9362b0a921fa5fc579a12147d0c0ac2342b98b0b061ae2c2c1afe18156c585672e615e6b8a131ce116118f59c376b0ae631a62d7f3dc1636bd7f05fc9b62c9d9816bd6335c66c66d7f59c59d3718f1b14e463d6134e5fd733cd951af1832da336bf8adaf6ca8cd86c4e11833367982b4912659559c1eeca8b39e6c5b1235e0479a1605af32aad8ca84d8909ae32d9b5fc0659e6cdace61c59d8b0e756d890d7b166ec23c69cbf18743ccfab635eb985c9ca362bf826cd73cd83023daf3ecb998b2fe35e5cc6bd7f26e176b39e61367289b9731371b15fc9b0d759c1f44d9f67bb1eba85c8f718135262c6a57f0bfb026a42241125b8f23e8d79727385d58b1af5fcb99ee4d8d88d7866daf5fd811c10b935edeb121815fcc49ee0378e758d8b2b659da973c2ea3e98e19635c59d9b09f8b3aea59b5e19b5d4c4a6e3624fc9b86bcaf59c658c199b35e6bafe18f6c5733cd65)
(k 8 13 0xa48a49ae32c654584bfb0e0af5fd8156c684585813ec1d115b2fec0b2ad78604c3ab6d08d8835cd7ba27245fdb156c6ecfb66d7502dd3762c62c2dc668d71429fafe1495fc35d9b346a386b90f3845c8910555b4a10a13347d8e556c68cd983cda33766cc56daf75c75d8b05c85099af88509c23ec6c54966d67624624c58b39b1316312c6ade32a635610af189336c5ada1a35842c2b1b4ec0a7605789f1f42bcbf9427382bce10adb5e738b39e615e1ad0b6d797339d7f2cc3948d9bd3623aaea17272b626257f0598bb136d7ac207b2c45257f15e28ce117f16362cf335c13eb79f61663947d8488b9292d697e0b79cec5ac643c2c4e10e761c1fabab3ead8b78a4b5eb3856d9f0e15bcfb0a11af39d7f0ba8a4afe5b858a1e162b38bfb1a728b39e647b061893dc1eed8afe1732fe62d391a7614615891b10a1685753855f))
(k 8 13 0x16d60c316c197365467456d75027432d7f1f6baa8ecd9a71a723619d744deaea2ce79b06c095f0c68c6b068d8ca873cd18f3245d1302bf890aeaa486382ccb1b067381c2b3b065cd3918346c66c60c9b066ab635e67d832ce63873a1e18339cfd10f68d7507db0a1f6c1870b1663431cfd57c5cc2bd673cda114712111b35c658609bd392122305c54fd7f0d71f6c3861ce70e1162bf98156c6acc5870ab613a2dc5799b4dc7d860932b7856cd98c6b3a31a3cc65b36579a318d52467ce1b160e12759b306316e198719b67c910753f4668e1b0ad0ace3a633667cc1890b0edd8b39c968c3f58b0552b616731c6f521274484c10c7334304578cd2ce7e90f6bd7507e9393843f58b18d3dc6ad7f57d89)))))))
(br 160
(k 9 16 0x33e5ec32a65d7517b60db10cd33a62d993261b15d58706c45e96a362c7ae63f4bd87e83bcbda6e66b1ab08a38c7aeab687c98b1fa5d4a3ade17a0b3594b7b322e67283369b83953763d7b0e518e3625a97b5cc274cd9995bd755543942f666b321851ee3627096a17acc8c78c9bc2624335992943c8850792e42f4990b92d5b10c79968785baf67280ef5ec893342d4a50791995ec5a86dcb572417b224cd6c45b4f16542d45ec6c4cc8ef224cd62432c6b8c76fc32cbf1fc6bccf9262ec32c32dbb33d9b5257502f4cb04ab426cd7b10f62c6c58f335611fab385ec2f659866b3a2eacd9de1755cc2eab9966658c1865ae66b8ba8b69223327e9f6a3819a7b97563c2bd6f4dc316c787caea38e62cdeb42b3ad21913428d8aa835cf30cf1732deaa8c597e72a36cc8bd9b1048a36cc8b28d8a36ca9e20e52f65b51b0d8b5e33c33ccbb26a488db1e0fb5b464c2fd7b62da76340b31ae67878b1e2fd1b5a46840915247c99a63d8d58432a3ecc98b29962fcd3b32254b69613f462c87862cb697edf8d39831b166c0cf2cd731f6d09916bc35c6383edaf3c4d8a36394b52d231c4a9ae15e7cae6067a366b8708e532c394fb0fb0fb3941ca4b94732c8f65c46c2bccb07e9ca47b16c78cb8fb0bf5ec1868782f4cb5bcdf86599ecd87d8b48e532d8f07085f90f0b35ecf9334788fd6556703f43f4bdb766346ed0f0428f22c4b7394264f72943f26347e94a4e830c3fa3cae65984490f35c658d78cb2ce1471acd72c42e67287b9125f8b38d7284cd07e9962fc1962fd6f0cb63c5bcc7bb2b9819eb9b5edd87b83f4b3196788f31af31d676559909b86b19526cc581acb535daf1bf2f6b38d38cb8bb35c2d4cb1952f6b399e0f2224b68b50e519730ca52fd495d563)
(br 125
(br 175
(k 9 15 0x294394c78b30f158d85052aaa2aa295891e2cc96d04896a2f6346b3852b26aa85b4b716d30c639e2c69611930b717a35c599c25b5690c70f95a430a1365e98e0c3284588c11692f45ccb39a331e6384e8639aec2ada788384b716627c5f85b89f32608b08f2ec68c933858d1931962dca516c0bb264588d195ad48598c222c4988f0fa5b83c93a2b4e10388708c25b8cc87487b6c47907496e30c5f93a528fe7282dc2dcd19676c4a51871f41ae70b4216226da909d0a113a708c49a1744384550556a58506849f1871545bb520b7284598479ae7097a186684d48615d118530cd097a2956d2d5750c9b526243953731eba89d062555395b12942ea3a4a5554e513a2ed7b1893525a85d4a56346a4ba8a531c18d5ccbdb32584910488b1b26f2ad208f2ec6082ea3fb324e80fe2449d3e4244d11993c58d18f35ab481f25093a304664d1aea64c6656331c6b4b55b434433e6345aacec497b17b0d12d56109d0bdaaa728b55d42442dcb512ab49c29c830cc993e1ca13a1f4488a527ccb16d1c20f22cc58827cb32942cc58aca7296e13e1222d2708385751f4b71764a85087d31c31a528912fcfd)
(k 9 16 0x31e31a2d42d463c915a4d10c10b5604b497a1891933bd7b17563c6c46258d0b9b1e31ec48c496567d3918f5a41eec7aea31263c2ccc117b1a131ec69ca14aba848824589634bd97532a139634bab1e4e9deb3823cc9b1eb187298f1995d45d59b32ab7aaa02953f2d435e5aaf6ba86b87898d18360430260b12778182c49de2ed75052891302728634912d4bf59c3c4c09755b416a5957527eb1858c2ce5ab121632fc39a77982c1b021832d5755854903e5874e44fcc398f2d4b78fd04fcbd2d43858f1f264575050b7a214254fd16a11e32c9f87b93e1827786b4b55bc57032d1b63c63da70b6a72599e23062f65cd8f5d471c2cd871733bccf82d4e71a10a33c42c460aea6b8ab19631d8f030da127c39d8f0bab7e3f4c49debd83aac387cb7ac797560dbb5a42dc3f463b4e18e615752c219639c6bb1e0c716d73d390bd292b083c4e69912d2c7aea4781bd2d49b1ec2d4b31962ad3f58c5ecb78cf8b9b1e5bd755554700f95a43c5654dd390254b75a4fd1490e51a9615373aa3e575051c7b0cc96ec18bd1f2ba831cf94e44e466575312b68bab024e860c9b87d274274d718617a395372dc68431c6b8f9275cf09d32d7504e9ae2b44a83b85f1ae05360d372dc1ecb7306245370ba9f24e91e078ada5d49d73c2ea6249d32d390568cb12a4e8c09757442445d49d35d1b27d9f0608e51fa5a435c748bd5d4690608b535d6d0e50a316a7494a1fa0fd27599161312c09692c64897e1813f4624e518126e608d38ceb02cc867d890c1322c089baf69c861b0e30e30569063a6e1821469b986ba81e44b8a53f421460cfd28c65430d752ca60cf10fd30234ebd9ca1fa31c518478c3146ba83ead2609662da2f69c8bd8fd19131d752c22c29d8c08518529fa31d752c2c18b6861aea2cec08b3b0e2325557b6249d3bc584604cc8c10b53942da27585167394284295b96657518b5a5895bd5b))
(br 104
(br 176
(k 7 12 0x5516a3840ef754c16f42fede8ef2158303896a5e8ea8c6870aaa5a92213b1e6304b30b562d6d5a40e160cb698b6b416aaf83dd5f5a4aa85ab06c685b4488b693ac787babe16d2758364451d9331a6bc5aae61222d5633062c6ad98b163555954e40af3bdbd1222aa39c0af2f4e75a45a9722e62c65bd830af2aa77b2a17b304655630b90b56556f17f2dec19e631a6f462d910b9122316caaaa3121362c65bc91654b53dd21)
(k 9 18 0x1ae32d690b18b5485491932d22144e8c9852ade5a5991696345aaaa13f594f105a8aab1a15e78ace1992aabdab65bc17e554e5332060d8d654af3c5631632b66356d0b512228e56da11672b65782d5892b6c5865c6ba8e78ad28d8292c485a891614c88b18b18b196a156c9b5e0c4bca48af6aa8362c48c1ac630624471d8957cb505fb626845ccd0861abed78df9af1af57d895558d06f2fc618b71b93125589724443dbd0ab04ed5f2fc624ab24432caf8b995b6250f2948c991664e51892be654b29850912ca30e5bd8932a5a9910d70b517a7398d05f91615e2be5f8b726cf70b3af656cef55521010aadb0a644ca9226f458caf835c6fd671cf0af58d832e6ca8619a357d8d042b6265565524f10279821821827b95b62c6f4c6839d47214af057a8e0712bcbd2d41e65a84d8852bc2bd8d0c69ee56d8b24418517a7b96a21460abe0f728e68c913c5690654cca9221e1a332c6b8ccb0ec6abe788c69492d40d096a59a8e15f61cd19e2b4adabf82cc6bad21ae16635c32cf15b5731891bd0de95e738f160c6258b08f0e77345a85ecb52d25785a4af3bc1aec28c2b061ab332ea8cc90aca9e2b6839cca96a332332ca8b6b726c4614913c462d695955b0e50f16643dcc88ad8ad9ae18e5983599678ada0b5384244c89e230ec682fc4db167bad2af8244ccab663c68d7319f2d213a13a3dc911ca2158918f0f71ca52b3213238464cbd95e62c1c2c4b36c6ace2d225ccc97358c5ec4b8c9ae62f6adb2a1de39c7b85c91a1ce5a8429996f472aca05a922708dc8f7070afed78b98e12f58d32217e26d990b53955f55539))
(br 139
(k 9 17 0x18b0e132c635490c196613635c65ae6b288d8ba9ae5ec2cc578b711e11e55b1623662c1765796633c2fedd98b23d4917b1ca31a18b274e5624275750d198b0e966d8931aa486258b5843a5832fc61463d99068ce56246259b316c6879ad25bc23c335895d44845aa9229239565175292b0996b3859826d391fa5b85b4b713926d8d07bb32bf80cd3dcd5b1abf8d62feb4b160f726c3dcb75ec04e9215ccb704e96ec59ee23cab01d8e5166bf9765f82dc274e918d30ebf8e562c04e8b36ac4d9f23957f2ecd70c68fd2d20baafe5b59309d2dac582fe90b1a173485756ace91ac728d185a967394bb0bd1210775d4e90d9aea72ade65abe2fe2d28d82842f4e11661e6aa85e843c9d13f2d4770cd1614849f18e7485d5553957305e96a2422eab7aaa33216a4857557c3cd691553957f32c0cb5d44d89089d5857f1695b427cd5abe0baac231c3cd99302394cb2d266d7335d4716531232a17abf9892d418ea48bd0b697a614b55d430a2f57f0614b318523cb51852742d4bd5d4e106085e8cd384b35a46ecbf8598bf15e5fd8309915e1424e859b0a2ea4a8b9624614b49751752d2598b4996709fa187484cc8478194a509b18e28ca102cc891e4665912d2669ae19a5f86a5212d2608284d7275753e40c72b44e807f12e26cc76a4690fa508a55d42bebaaaa2da0c198e3c94917a0f2cc843c5e8bf18628d9929250aea1756255533460c285896042f651c51ccdb0a306a485fb2a30a17ad89a957d751ad0bd5d561070aea525891612de3361aec183eb42185306d4abeba8ba96f1bd605891752c262457cc361d212d4e901225ab12675810d0b7a1fac0aea1995ec16a3a589605e71a9342644c38d798737ac48c3aca2eacc839c9b5ec3223125a9ae32c17f6bd6526c2bd83605bb3955b)
(br 97
(br 209
(k 9 17 0x2fe56cb48c0ac211e5d4598cb04eb1a31a7285ab0213aba97e33c32ac098716e3947489f23c394cf05a9d25f8cf8c724277aea1753028caf6ad8c097517556d6d077aeab4816aa4b025a5616245ec2d2bf826599099395670e55ec33e33edc852b32b384eab6ba8b39755cd895540f10f15d4748e523c4f84848b03e8f923c591ca13a3949508f27c22d670ee5bab62ea16a908cc92133416e909ee2f64e8c498d17b274ba9ca5f82dc5a9d22da664c29693c4484484f15d42425b8bf27416a10b5fc4eb1aaa8478b387742d751555bce50f10e563423c1f5552749f32c4e4728cc8fe43c42d7b0bf2d4e52d2bf85a843cc697b16ad49caba80f2d483d9c2ba9613f45d45e96933216e3d9f206655b6a575175332bf856d756145ed693c42ea17e27d8d30e2cebd99a0bfaaa5d47f3943c4970cd13e5a8c73a42cec68ba98731a78831ad590b3c57f0adb0a7e8f95b4b30bdb122c2c99850bb2161af5fcd393b1767bb1a31ab789c87bafeb48334284e1644dc97b3121662b6b38788cf97b31a2d4e524274b52baa6eaf86642aabdabe58411b16e599e2b4afe2c2196aa96913909f5fd7b16f2be4dae60c484ea726ec8f08f32d9f09c9e22be7493e11e32ccf56c272b68c0b1233a2fe2fe78966b496f16f5542d2d089089d265613bd47)
(br 216
(k 9 17 0x19313b634bf8c493b0af4dd7b0c2acab189c9895cc2c60de9b9ca3bd6f19919b366b98794e55ed751810c299b604b4afe048ad2cc87498516aba874b5a2ce55467cbd9992ceba9ca16a90833575182394f962409f1e49917e2bc665750b32725d48f2ce2426bb3e1ae6782f5756bc6b4c28bd13ebf9e20d3484608fd1e2242668698bf3943946697a7785fc7915e2fcf95955b0c39ad5945557b2ceb083345aaea6044657b2fe199236c68c6863519334112668916e414a728e92d58918eb382fd8d0c6b5e3a57f30ab18c0ac22f62c2c382cccd1631636e4e55fc19d394790cd0c72b4f117b2b65a8bfac659d755954902cd7b5a45ec3bc6b84d966b4afe2aab78aa8bab9e195554c75cc26c65ac61e22d4615553126040e12d46696615a2ccef0f13a433eb49ae13e14a7784795a39e25cb30c135d751bc0e52dd7f17f2d24f82d49f1f2ba8c09751755a4484a33bc9b0ad0d791e7485d49f35c5986685eaea7798ead8182baa923025bcbaa42b0a8e066aaab189d85d8664c69ca9dac66b84d85d4b52fd0b0c69ca2c6555990c9a16c28b1a926581eb6fc614d6ba69dac609f0879caaab3258416ac6a92d59660b32fc358788bf1d23dd8d0b35841cae896326d7b1ab0b709114a25c3959342cd7085b1a5857b17b0d742c9b074a1631abd8b796e5f878831aa4985074922e8885972dc9ca31a2ea7499a19a216728f126c5d561185384cb5cc1991850793e52167c7457f5d467d691910e56156f03e9e226c3c4b30b53a45f8e55ec2c2d48485a926c3566bb3ec3ab62e663458427d935ecc498510b1490e56153b06bc9b3dc2bd0b5ed7f0748f1484615d50b995b2f6c29cabaa6e0cfad233e6bd7556cc68e1b0e1eb5fc37e31ae1afe598b75ecd99730d764c634cb59d5f)
(k 9 13 0x6b8669de2ea2761decdb1aa484dac61fa302614f11fa2bd6d2d212166c69dcf18518173da15d54707c97b1815257504daea72b12ad8d08a4b12b083357506449b1812ea624b53943024784f97f26c26cb33c4f115e2cc9c8c0aea2725d49b0b35fcef0911691e4518b499a1e29087885fcf16bcb56e55b0ef292b0aca0e90fd0e94848f2c213658459d6d2cd5b0b6ab664c59d752c26b85997b16756c2ce6b89b42c26c5997b58d7f57c59c61cbd84ab023023c47eb320c13e57556c4844e42fe9c9e25d42ce2ccf16644e4f956d651392ea69caa87e98d5fd6315b1f2485610d717b0ef26c6046057b31d5b17b5541813bcaf584027cc73c55b0c72b6b9b32baa8e0ef1d2b3b32594b19613340f75fc5fcad9633a4b50bf96a4eb020c12d41d25ab02142304cd0e896a3bc7905ab9a1e4dc93aba851d612f60e92845aace1eeb1a422365fcc082759f2fe59cbd844b72ba867cbdaca5ccbf8bdac64d827d7531c37658d7f634f152595)))
(br 90
(br 209
(k 8 15 0x6557f02cd8f2ed3f0c0afe9d85fb1632c18ec491e2ccbf8cf1610e55fc5297e0f6ba8528e532d4959cb485a44fafe2e65fccb51c0c732c678ba8cb316478b996617231a528cd1c2c499559c2cec69694ec5a5471950cb63d6f55490ac2394b48479725b4484cd0e629431ab385ed0b316478c5b4e598638568b911e5d8638b734c08f2ecc72cc23c23c9114a1165b97e9b814a4e8e89ee3941ca4896919a4582e4529d25b4294e52ec3997e2cd7f1370c69ca5ec3165f9eebf936149634b085fca49e2b68bfb0a5a41f452852b0a2da16e6697aba84d975394cb57c2ea1a6708ba9ca4784fa3632c2fc16473d851753948f0908e523c508bf2dc8d8748bd1ca658c20c7176478b6847b0646cb306391e4d8244e52fc394cb3f42b4658c72d203a58931c6246e58332aba8c49ce47b3e2725d43955f1664f96f1ed5b)
(k 9 17 0x2fe518b72be27c2fe2fed79ce578708ba9a6394624525751bb59466cd3965614e723c5d4c2823d855fce91611ce2ca51d7f2be0a316523ccf1d20cf2bce106848f5d4d382f5655fcc496139d5b2cc18933cbfa9257c2dc5784799ead8f759c1d25b870ac227c584b29ee9b858c1ad5f2ca5d88d9890a31c21bd751755fc2ecc48af2c43943c4a35955b0bf83a94646c56c9f2be2c85955b2be379660bd57cb295b5841ad2bc6bc8f56c51d3f18b57c2b6302d68b6a923dd6515b2c22c290a8e2b60d69d98b57d7f26cd705cd810d89e20f159539074afec0ab62c656d556140579e6b38adafe1d2b1b022e660ccb9ae56c6dcd6afe13b4dc4eca3afe1ae2fd730bf9ceadb5e1d139abf9d21af4ed67605610b1b0259dc9057ace58c5fc59c59d7313f2feb09e6c08488bf961604f71891872b658c7d561604e96c465c5cdaf26e2643c966182b684d8b31f4e70609b158cadb1619e11b6bcb359c05797f1555b2da739421812243e83a86598b13cf30795b4d70cf86bcdc91ebfab658c1e56d2ce748b28d898158c2da60ace7b8ea9c9385751932b60c6b06724c0ac6bf8b1ae62c61822b64489f155750489752bd671675b4334d88224d72ce48aca78a922e62e6b28d7823cd786bb06e59735fc678cb17f2fd630b7966196b18bd8d716f15e584cb5cd470b7afe12e64c64d732c20d73a57f58c2fc7484c93926d7b5545fc326798e9554c487d5895d44ecc58cb5856748595))
(k 7 13 0x31a62416690b2a302285750d751c322525a937ac18c1b361192e4d4b421212f6de872b52c484db2aba866d752760fd75411ee79cd5d5833121822ed956055b0588ca891332122c091e7891918119523d91292b281e267ab65fc136ba9aeaf831ec883eac88af60cb29896f4caa422923e43bd2130561))))))))
(br 163
(br 125
(br 180
(k 9 19 0xc085aa8a3f41ee0ef26cc1166bd98f18f58c3047e8b560de503e9822243c8fd15d2456104796e39c7790a19b23c9f90f0e127c30c30cc13bda302acef3046998e0c7145215730ef60cbd8c197b30421418e5296d3058f09518e3046c5850c1b0ac78c1ae27e89f8bd983173306c2b1e2f6b88724d08e163cbd2d45b4cb82d52f1dec18d89bd376c78a28d39bb5b57303e982bd9660fe16a4790f58d750913120b7b468d983272ae85bcc1b461a346d8f18f69ccb92f2d45ccc1a8a1622d4b198f19725c63cc73f42944a96e58cc79a3166584c116d18232c304b7214214609a60c12ac63c8796e48851a8a1827e834c608b33bcc719727e4bc6396adb83855d15d0d218f27eae8fa294c10c7981574911831832444bd7b51446c9f96125e5a8cb86098e794b09fa15621c4b8b71ce1827790ad087793f04b9fa2da294c163c3bcc798e33660c9793f2d451463cb51825984790f58d7515c34e0d769d6d304698c89a72c25a8c71632b63047e87eb3a62464418263d8368cad9634e42f4304d11f2b096e1223dccb57c5ecdd8ddb0612eb18cc96625e2da8db1e362c082d45ba8a1822f42dc50cbd21d6d0b50952dc46cbd244850d718535a6c5811710cb604598fa332604911ad332b69621860cb1a64f8879869c8255392dc3bd4304896e16e3f93f06592238eb698127d1b68c58c2bec19bb2c65ccbd83496d63d751751a62da60a720c15bd4331cf1)
(br 173
(k 9 16 0x10a46c34c618854e430cfd04b96e0f2528c09612b4589ca1621625b9612d428a6985d477a8a3f47931c2bac185cd6160457d7b0b50d6b06c88c18644c0b6ecdada332af8181734cab329c8cca8ab990ef39391e2b699b5b4c3b0a1875b5890b8b3ec18cf97127216ac4b021deb98c3ac213e16eaa8ef0ef30d7b139196272638c48f12dcce8c3ac2878d387eb124e44e56157da928a33eaa97b1fa2aa57cc70b715532d0f0c0a8a2947096a33657c7093f21e5086b8c33c432a5b85b86998e30ca10d7ac2196588528c331cb510f3c432ed09bd556130e11855b430ab68f62e25ecc3332c8aea4e84e4665455b466d5d0fd2bab8830c638f1664608c8a3615f1de618af96e1965886198e4eaf65845cc508585af2d450d1905aa7250d9b09c8c75145ab2230478b0218634c30ccd94622e272e68fd31c30c5b8b119615f2dc588af9865093a0c766c61471a1e1a26155f2d4514b082547c8f2638b69852d59118209f30c31cd73c40f167c67c9d3565ecb70c714a5a8c1555757442ea879a71cf60c2dd7b30e13ecb861d7535616d61da3187322bd83d8a565c9f91e18318e10e2ba61c5d45d4b573c78b06478ba8f12dd0f6bc5d4306ba9872f64782957532c5ccc393928c5559d34e1824e5892c27785b4c1aea16d43d870c1aeaa28baaf6af966056ac21911ecb30b9aea644b703c5753223d98e33665a1e30d63)
(k 9 17 0x2721fa46c23d436043f5491435c56310f31e2daafaea31257c60cb18c71fabaaba15f2865a8b7ae616a3950f5841cab08baabe28a5d45d56105848d1422d50f0e55042ead7abeaeb061a357d7b11b2c20e51e214a5aa1e5ccc8aea57d6315f15d5d4575711755545c4ba995302b98afada0c0a3247863863aea87ac61832be244b196d2d561305a114111b0196cd9e2879915d563030cf166cc898f43d750bab5e66cb199160d6d1635ec5d4b1b0e0c3a36b19411756456f2e616a1962244e8c71422d463cb19827e8d785050f28a3f46841ecb6b22214b518e528f105a93a58c2ccf10f15b4c15d55f016ad88c70b744ca51bb0e127459af6ba83c4baae6978978bdade8daaac286442e65b97b322af8c118eba860ac20c7ac2ba863ae630e6442755f5b4b1a72031d831832dcbd942baa8a0a316d2de618c766c584504d799f23c33e4faea1462ea504c71412dd6f18957c624b097543d830baa1eb18c497514131d7b574f919b05185196ab08b30a293e1955d4c0ac265ae658d3f)))
(br 160
(k 9 17 0x2be5745d4729c62366b82c630ab98aa9635c4e56c46547e8e50f71c6aa98566457c32d0f1975ec35cfd18e3265ec3625aae61133365a97b57c35c9d6157529439407d38c799a219a2f6b697a142cc88d97b2e672aea1966ac63d1b0d19debdaba15f2367288797b236aeb0a07d19a2f6b6aea788bd857c5598e0daac657dd51965a90f2f6ba82d5bd2c655c32d0f3942deaa973089a1eba9852f678b265985d5630589c634277861cb9b3243caf966bd8b797b0684a166469aeacd8718b32ac0fac79711431c6bd8b697a32666c72595524684d8b0a5a850d752f65cc6642aea197b5d4b9aaa2e6af865ac23320b135d751965ed633942ac44d9b071b3617530ed7ac62de16ab19ae05aac66bb2e8d8728e31debdaba17515e2c48b1752541f4ab1435ec58cbd97332c2daa191e3bc2de8d9732c632cd73f42e2a196d05c59732c63cb898735d632e632e50c50c555972cc478ef5ecf133c19a4d97b0baa861a35ec489c635ce53e45cca18ef09798531e5cc6f10a31eb0b7619966d6344c7785a9631e2599432ac3dc0b544cf728635c77b364d8c994318f2e219accae618f332baac62eac2996058966cb85798f16d2ccef18f5cca1af605796a3c51319719758c1bcc399b12ec79ae19e17b2d4d19ee1e2b78e150c3f430a30a685af1bc5896a68ce346d69)
(br 174
(k 9 14 0xbf8e3026c6796acda2633a56c236cd98319d56da10e319756c7796623632c61d5b3365786593b2f6afad227666cb795b070b36335751750624cb1c6c29695ec61cb797b0d8b0a15eb4afe8d871a7615e336d89d16257f0af5a42e466ae22d2d08625b119719ad0aeaad96a18e38c7091b2f618231c242b4af6bf93b2ad5515b06098ebf97b0ad91e48451844cab6ec6253b0ef5ec2cd7f61c65cd19132fe182aa93f063afe674c4867d555d55b66c2f6bfabe15e1a34ec15edeb3615e38d7b4845ec136cda26c7817abfaf615ead8cea7659ad2738b48ab2f61a35eccb0ab9ca3065ece32cc2d2c18bab3632d1300b32bd3b30edd8cb336b485a4b35ec2cd853bc0de748cf0e95845d4b08b0ac6718cb08f1616bcb308f047aeacd98e16a32e655612d4654b15d432a07b31d971625a95e30207498e5ab42142284b199f23cc70a12c57566c2bc11e5796a11e2857561df50ab9895b46057115711e698b308b16a5784796e2256160c67416231d9b16136239e2dd811b12d5830c7162c4b5eba89c82c5af5d4624d0ac22c2ceb0ee68c28638b095ede8d09661422bc599a61612cd875a42f6c48685971970c767d895d419d6f57561d5556d0f)
(br 104
(k 9 14 0x4584b8aa9664d8c2a760b35155b121091236166ba8bd8a53047286089096632c244ef275552ac0b3484484c139c8d145028c2bc6b08526c55a425c860ada514e75a439c778529c60e356c970e532c584ab0a2b3a4681614847297503e9ce5b45593ac88a25987188f1661c65584b8a285198273ab61566582ea559822ea518af3bd6917b0cb5cc5ecbaab6aaa1e0a50bdaae1f5995542fed8ae22fe19d1aeafb0a13a10ad0aae0cb15f5ed99342aaa8a2ae6085c8a50599821826385fd452bc855a5190579c635e56c8f012ce356cb3061caf5b460cab9ca50cb195666c0ea59ab6ba83e9a11a12e4c2a4217556d4538c5988f28666cbd8baab64ed6939c5b431c63cbf93f19e718a196d17a5785991b2c679ad228a72a3213b35c35c1f55b2dc598d18a28d7aeaad91e1c64ec4d8b32f6ab8ad8ad8b722c56c38cb31ee1ab60cd726c38c614e74ec5d459956bf859996af86454511b5bc485570af2aeb481bcd71c231e2c29097338c9115f15e28a0af484e3244655572141e6598cd9c60e1684c4a8646c66cc7aae5ec55d5b5d40af3842bc709ee5d5692f5552d417f50c6b846cd761456c2d569342aa99124460c35edfb3261cc89850c3b0a182224c289d6655b08513ad08a18b330e0cb35a30cb313923c6b4d099b50da35a461c6bd990adb7ec89a15d56d0b3089ad2554ab1a35ec346aa9960b368455cb6b220b35fc2bc5685a966bab622aed1ab6a2846c6bd752fe598d193a17511ead8638b744c2da5999616a5d4d758c684236d7ada2eaadaae326326bd8558ab996b985ed5756d55654f1)
(br 139
(k 9 15 0xbab0ab993f2d2658ab1212e6624c896d0d719332d8506ba26b4b361d22ea5a4e35ec2e6d596628a5a4b086bc5e9c63946c4d48d4a4274aea2d251418ed486a585744d0aeac9ab617b38c5982febd9c61c62eab999e428478b48bd982bf8718c13949b0b4ae6b08c7033d9b44c66c65afe2ea5cce30e32e6bd9ee2e65bcbd9e61c62e21665c5a15d4c78bd5d4b997133c2ea624e51a11cab8ab619f6845d45d55b0e8aeab9b62c28ca8cf17b6146455b17368456c1733cda11b13427499129575484654c281cacdb62ba85d57f684b8a8a1e61ee66cd0a421e6c78b31753843429097515b2cce30479c6384bd5a4b55542d24d832c638af5a42b6bf8cb514e116927e61c2be16ac78b35a4bd98216d55c23d7b0bfb1eb499a0ab16e25d7f0ab5ec614b5514e31fa19e56cb786babe1816bc5ed5f5c41855157f2de5c4bd9891733125ed57554e50bdad279a3209f26c14326d9b44cb985a4ab99e16957c9716946ce3071a3659827d6915f15e598af8b9ad265d3f32cd304859b30a57d75142604aa8608479162422ea4599e2b64b97b156718cb8394cf0c7615732d2121173604e91212740cd5545c4c296a74aea1555d468d7b2e2604605613955b32c2be604b5175554c38bab060908ee334cb83cb026586596ab9828a5d42ea4796a518970870b53224799a0b51ecc156ce32cd0f)
(br 97
(k 9 14 0xe90614e92d40d35d55b44c33689956af8b197517117f6155f0baab6cd85d54517b5c4615815ccf10598f318e78ad21665ec664bdabe5cc5ecb9aae1de26c46cb317b3cc6845fdad15e60cbfb7a2e6a2b32615bb5a457d6346466c60cef1715845a57b0ef2f6584b317b5cc5c4cb43c614515732de078aeaad8c2b5a2b630aceb32e88bf9851995d4685731756245cc3cc788bd5a5ad6ec136658ad9debd812ec29935cc5cd9b1971debd83bd750993c43a45e96aada421bb5bc3bd7b0cd1e2bf8b485eaea19abdab61ca2f666856d99515731932de35abf8bd0bd5cc5fc5eaf65a966aa866c9daaa1aeb18c28b51853c45b43c5850f1604ba8de0b51a6ba9554855b0d32e2b082ccb993e2b6748f7090aaa2fe8c9ae169464ef26d870aa83a4973c48f0729364f8cf1df0f16bc13eaaafe09f465731191393c4bfabe2aa879662b65fc8c8bf97b5542b658ccf2d209f5a57f66c1d23955b57c1fcaf8bf93e1ca67ae62aa3265a5730ceae62e6aa9ca16e23c12e23cb33956343ccb0f10b8973394708f15540b33c51b18717332dbb5a45fc19678ad2cd8b499b57d131812e22ae1576bd6d46415c7888c966b48ab8c48b9b325c4b4a32aa8ab9691732d25555b34c5b422478847b42b485ecb696955c5a53b2cc32d612aa879ded18ad85fd712e630e2e6b7a422422bd7b0ab18224250b32aa832d631af2c6cd85fccd8de68c5c4cdb5ead8598d5865af6b882cd715fcadaaa2aac38ab850aaa56d733c42d4788cd17b1faad8ad8aa8b33c5712da196b1a3217308f58ccb2261932ae598c117b554ef43d95)
(br 90
(k 9 16 0x19b58c58d912de1636456d0c099358d730c9ade5ed556141c60b99e6c0864d733c563464c8864d5b1af23c6bcb99c62c21d2ad996878a2aaab88d786b9733c43c4bfa32a48ba97b1915842ccb08ba97b3057306098505099e1f42cc99644e70b996633cf10e90cb1c6ba8d7ac287ac62de326bd8d88c11b1614d0ae62deb0aaa908578af9ae2865a46b95f3dc57c9f857ab62da6056939c14a56d752da171294b6857a76b495f38c2ea5cce31852d229248589352ad8d68b4a421af6f4b4ae2a18a182bce31ae8c838d755542cce72be4dbf619e1a1604c49490f4b36302d0b0aad8598c499e56d3b0b6ab68d833cbf91b66c336c2b0a6a4755a15d4d71d2484c1b0230a685493120e32446156d6b55b1bc2869d8bf9662aa8d8c28c49a15d55b21435c24c5b9c613e6995f0af1ae242aa8d356c73936e78ad889847ab62d26b94209739c9b1d22d2719621ce1661661556cce3059aaacab7631e342d5a865586554956d6161c5fc3cc57c0fa37afe738cf5ec6bd3b0c746c0e134c1ec69abe5548f04798e1e28796616611e166ab8fa7385988d9e211e728fd33d5b09b11b55433c728e72cc26cb4b368984c8ada325545bcbfad230246433d691212e2aab4235a0c719eb48b496619eb195b6046059119155431c33cb35c4b69e2a183424795f5a446d3f15f1421a64788b1460b4abe5b9361212dd553042aa5244795f2dc7b94a16e4b84ece72cc14624c4b88b284164b90fa236598b491e679c618e34c3c48c99b25c4bc9fae60fe31c4b88f57c5cc5cd551a60f60f64793f57cb70a112e46466d5516157cb999e19e3950f32da3)
(k 7 12 0xd098332a5ec19550d211fa61413b50ce71853c47e8ada1ec0ac61a95fd5f0719912f63429099b306c09a932a788c090f34c73ab6ba8488ab3222427385584855b6450f5842cc608305b11225c8778ba9729084e8bd89b2c290b2a1661932b6879ca4842b6d09712f6ba9616f555))))))))
(br 91
(br 199
(br 125
(k 8 15 0x1f22723047885cd755845849c9f2a1969175175282b096959c584788fd2d250cb991b58c0d73e4c381a160cb35042cdcd6bd632e65bcb493b068c9cb16b49412eab3aba28658cb3871d7309cb1631697ace4ecb1b0a12f1ee37ab7b1625eb997b2c6b49935545cc5b470aba0e10e510f16a3c99929478aea3325c4166ba8e1162244e53f42953964c173394610b51e421ea0b06528f12daba95d0b1b6214a60cb6aea574fd61407296a5296d0d743cbdaea0e51f44896d12a7e95d2726087096d05a9c23dd890344c15b43dca50f71a6254e167c4e45a95a5756902acbb1d536a595834e42858d0c197b16c58cbd8fe43c489ca16d5d55d04f9824e5693e55f)
(br 160
(k 8 15 0x2ea3f45d4b9965173554b39ca2ea4a8d10658729c6b99671673dd99071ae6362af96711b5741720e51e4a5554afaea3c58503c9c231219a0fa738e36855d10f2c687973236d0887b262e657c58d1b6344ec8daae21ebd9ca12a162718e10e10792ca528b1394fd0cd030b265691b3c4b30488b194a5b446c972d43f5650fd2ea3129d95f674b2aba1225e838cbd2d42d4d130a70862cb539c2c61c6b9b5e59c6588f3dc1226b9670892ccb69e2b487098b2ca44c658a19575742c51b1632bec68478a15d45d4ae8f27196a0b32d24a99a05a8f22c4489c67e815d18c5747b38438d3b2d4d707d2ca5ec6583c8659222f8558595af1af5ec792cc32c32cab59c14a3c8950cb244d70b10f22442ad7b23ce50cb2ce7b866822c9d9126b88f068922659e267835c44c598d72755d0d304a9ae5d8ad0bb5ccbd89b03096626cab3342cc62ce3067d0f62cae9ae122b9835cbb156a1871af60e35ec9b394f9)
(br 139
(k 8 13 0x2261ee2ec4db162d2b383856919318b5a4a508f4fc14ab49827185a43fb1638c60c5d56918b4fcbb35c3943dd671c6182182728cf1962fe362b39ee2cd730609c633d430858bf996b98b48f732d731732ea71ace0ba9c6d7aae0a5316c2abe2d2bd85d4634e533d432d5550b9855abe31657d6738c5bc25d5f27e658b38b399e0cb57cb38be59831a71ae6a19a619611672c659572e6c5865afe18b35cb343c2ec558ab9552866585d9361ae62ca19f20baa865d8594abb5e286699732bec59c22aa2ca5a9690baaaab38728ba96aaf860c62d6716750c9751412a32c57c9b62d5738d19)
(k 9 15 0x38caa96306ba8a59c51555286b88aa8aa94a3041c6aa99e9082da584c127e33d432ca59c1823844883947d294e306f2c26b8749122841c65289119a4daaa2ceafb0e0a542c18239c72a6e4d839c9b44c3a40f67babe12e57c3d8afa7e122679e212258457c9b394cb01f47097a26d5504d97aab833cb4aae0f62766789b5545907293f1825a49b17aaf9c6d1838c8d05287d12248460aaa5587287183e9ca385550cb3163e9c6554b38d71ca3855f2d42ae60850c8f13f07d25c2eaaf957294276578b3a36a29c616926cc12d425c595450976342cc4b826c6f30465aae14a5142b58d2ac384184a5087165185450c155cb5395190728b317628c5a9ae17f25ccb43c0fa5a9730e325c272429692cc5145aa7e0d21f42da718b311e5590b304e704491b35c1826b89b9124d8afa2612e31647867ace65826da330e4fd4305191a46c4b84395a599e2688b18d79a119eb9816ac59c60305c555d8b39c38c7395eb48b4a1e10b304b986f50b2f6b4838d694ed370718d89d50e11eee2b165ec9dad2af834c9fae618b44c5aabe19e1ae7c8cb43c60c0609cee2aaec596f0d18cc962c5abe5cc38d3b5a462c5d89f9690cd2d2b98b9b46859ab2769bb9a1c63944e85cd0b6842ea4e5851e44dc2bec299630a7192e2165ec9dad21c6163316ca8b939c9d9822ce23c0de488ba8fa719130b535c44cf70b5384cf5555d))))
(br 208
(br 175
(br 173
(k 8 13 0x28a4844845559917a176c185a9c218eb6aea2423947887e99307b312ba9cd13738cb568c5c47b2d4789392d23f47444eb3217b0955d5d126e1f85a8ba8e1394788b69fa4e5733ec19f5d49d166485870bf2e634664cc8887afe362c497b189322d1aea2eabf9692f62e6625932d47b0e8989346ba85d57f664c385aaf65a43a45aa42e58b49450b54843a2709895d58345c1e22d57505b6643349c8fd16a3948707e9c21451e4e51e24e49d09d1823947e8689e25982d4e14dc0fa2d4e92726247e8f9484c3)
(br 125
(k 7 16 0xc198b2f612a699370fd2eab182143cb0a3f42d43f4c98bb0fed897b1935045aaea3c8c29227285ecc35144dcb1ad22ea5a53929413a3e8584712d24881c5752942756d1930c31a35cd752ba4e56326e608508232ba83c9c2d883ca822c23e8913941c2baaba5a4a28c49612ea5a5393e4514428fd18903f94a38573394788384ae8fe1f40faba93907d575831266249d1392ba31c43c3f9ca6183e96d304b3)
(k 9 15 0xc491705aa2e22ebf9c6c193734622e344ae9a30f716338cb544c4dc26da303eaea484d1183575730aea2622633268d752e2c996711719334422e12e294b572c61b46bf81423a4b51211f5a30e517f2ea7b9930e34fc59a2e121294599862422ccd10d18c75d455d8d5757332c0d125c61afe6443844396311716a38d7f17f2cc2422d4ae9366b9370b52c25b4aeacec18bf9370c38c35fc9b64c1ae3dc2ce7b95612226ce345c618908b50e326cd10d11865d87c8b35045d4c6abab98634504b3312b98a08f73462c6718a0acec98b18f7166bf996d58508448913c40e370417a8985e9c6d7b463a4b396a2d21ce908b496a3462cd910b33c4d117f09b44d870a11d267433cb52ce5a55d07b8a12fcc8871967185294b496a8b8719671ee2ceba81ca4b9c61cab98b996732c710bf2ce4e84889d44c9b8aeac62cd415ec176378cb13627255c4dd6922c6c443d6110a3dcd1ad26098d1552da68cf1055afe1e259a8a182ae9a217f634b48bfa8a18912e5f8bb04bb666589b26ed184289b574b504e4b4b6a3324b95d58c59b0e18d3943c4555576646345aad2166254fd1571696cc7eabaa082ec710bb21c4e84e83e4e509d35c8b03c93a2ba4e45a9d213a6b9361766984b89b04fc60ba24d96a71b061831ee4e84e49d26c1ae26d8316c65823ccb08f0b51c4e311916a16cd72edcb1831833a460ce119638cb30529c604392e6581c43192e718d72ec4e85a88f19113a3dcbf0f732c8b0748e122cb36cc6649f8608e21221c6728bb21c4e86585aafe0b65f9ee2ccab45d8b)))
(br 193
(k 9 16 0xd797e8da925fcb497318711b11b525af05aae65a478a5e0b4a8a8c9375fca0ace2ea16950567016672af659d414dc0c35ed4158d611410b0b0e1853ecb082cd6162d0f58cb485fae6ae86b8b491e3165a462ca0b9e5ecbf14108d97eb48e74bc9b8599370d71d25d89b8bf1ae2ed8b0e52262fd7b43c4dc2929b8baa1e858b3ad21a2644332d1ad245d8b5fd571871e23225d4c3a3215d1d21e26b88d9752c27dae60bf42d690c59856c4caa6e312372b49750fb5858767c5786c5892725745d5872c273c2d4c3aba7e8aeaf62e63f48cb622e66453911b514b487e9393c43f4b8861af62f6688b517b45caeaea5f830cf107893a5a8c48bd9869b8ae9ce57b5e2e62ea514b4b5e2c65a4c89732fc5a4ca84f99530c655733c41823c45a9452d2689cebf83d95d0e71ca598970913ec5743a5170f1344458b19f64485a48b08709524439e4892e1426b8a53ec14a2248b12e2ccd10509d23ed1710c35eae9870b318e8b8ae89c95d67c67c4bb267d93a1ce3ec08f1ecb53a4bb43d5b05d5a32e65a42eab4878a8a2fe5a9a22ea654c096961c4651756c524232a29a228a2b638ca296ad18a4b0eb385a4d158c1c62cc4e56934c61ce75753f)
(k 9 16 0x15d0b9a8225caeac64fc2e2b1a862f6ab8bd8a0ac61715fd4327e0d72ed576cc3ec5a99f16916ac495d56c2bae799f554eb8aa96921eabb162d2bd81fd5715733ca487e8e5585730b4ac29f85a56117516aaa84e8b54647da860ae975554c397e1ca18e50a1e175554555730e90cd72d0f2d45d59117509513a72a3219a4856956c236d18b3b16236c38adb260c356d7f2f62b6b98ad86ccd35cd3f0ab1a61a6b99191f6a1ae232609d19ebdac250c2c2b3ad20bf19e67d675cc46cc597b1762ea5745ec5f973394e355d4145c19f64d671552ba5858b1675fc59d3f2e618630eaeac633e3462da6885a97b33e619176bc67cb9afe17e2d2788e705ab5e878c5aaa1915d5370c35fdbf13735e2425b5910cd5a5a756c1ca4895d0cb33438c15d2445748538d171ceb487296930c5a45a4e73441a2ad9552aec885ecb39692aaae8aa87cad28b9422da2e6ba95d15d5a459c55d73524122b387294aaa8b49371730b2748294e3554614b69ce181164e556cb56250b1690c5a3617216a66ae60b55cc7db2650d5517531ab0963167066a92b99630e755c64c61c33599059b32c6ae63445cd610f12e6b88b9a8612a3455704a98610a68ac6aab2a2ae2ae2aa30a72b1a19955459aea524b68baac2b9830c951a23325d4bd9ca3e5630c29ca3565ed751fab38376ccaae58cb98b9af659d695052f)))
(br 217
(br 175
(k 9 19 0x4dc12a2945b0a0ae65749d35c244f9634cc8fd28a1f2ae89718225ec28b0a7e26eb497e2826646c4e51822aeae93928a3f435cbfa1e19a78870ad25989b8739411861427ba2638d7b17b1175cc1222d8bd8e221ce317b4dc898bd8689ab5fcb30f92d217f574fd17f64c4dd391131665a56162cab04e85aa42b985cc9d2bac596309127e294464a08b52d2182574a296962cb997b1c41193e46098562c871a358ce307d04385f55cb097f62c1c2c591e0f9274d70b51c6bda265d825e5ed8519362d6f0a0b262ac508fe0b504289139517186316458479a22cc68cbfac6c292e28a5d45557b0e5116d187b98618b3954117f2ce0c622d8b64c38c7b8b3b26689630e9484394c99665282f445b461f464cb39a2678c58c5b323dc2ed67242242bd8789661aeb1ad265830a5a8b30b538c2d56968c5fcc9b0e1662fe5f8d717f38cd11575753b1751755ec5945698d02c93a618aa9820b32c45158d5c42ceba965292162634608fd5c4a518d585930a528a14107f3845a852a8ab98448a29c22d5830b30a52757b0e5166b1aea1c23943dc2f65d4d8a82306332b9b22728a293a31a10ed896a52a5e13a03d8f2728bb0a12d4a505d94a7087298733258c911127e85ec52aea0d2244529fa60b0a2c20e334c62cf721c608788e12cc3167b8b318252937070b0a645635a43945ec3845d89d514594a29910a55ec2b44a9c2728438a52157509d07099160c5d5732f672a5e1695d4c11691a9372ba84289d634b28d4b229c84e83f9ca305613e4fb)
(br 193
(k 8 13 0x1652ba2bab389b97358416f3ed652ce1af1195fd630bdade5fc97acea48525372ceab859ac2c986c4bd9211af17f4dd63524465451892825cd5d6151326e25e7185995d5fc6b8b79f659c39c69869aae13739d5768cc12362ce55d9962c16662d57121584b1aea15d38cb391315d35caf0c328a0b3514d10c599aa085d5453ecf15a42ceb49491692ce4dd612c61615cc8794157443c69823ca297e0bf22d6f25e0912fc6ba1ec585cd0f1a68589baf6ab9f22d258c071166b99c63165f85798b10b2cd69574465670b4aba58cd70d14dd3f)
(k 9 14 0x5d5410f95cd572de1f65056714158418b6145ccb7a8a6343042ce6899e78a5eaa86156358ca19676157f604bd8bf9672f6aa833d8155c55d6f09ba42b0a7630e5044ed851f24fd5d0c58f9326ab9631612ba2bab798518b5a53b69c35e1fac5a2e30234d0b1811812d43ecfd0af316b4859a8228690ac21615ec8b90a39c5a85a9c2335691692ceb9873885acebaaaa1ce59c55442d372d2c58b4ade3164dd3f0718b35ec6bcb7b162d2b3a76ae8b38ae97642d7510b524719930e3554c11672aa2ea2ea8cb5e64432d0f175292b999e3163021a25c9ce2164857508bb1670ad22ba45c618ba843d0b17eb99162325d887af67caaec48b487da866149f85a4c998759c555730c5ad2ae82d2aeb169f82fd733225a56342c1694fcb0ae65ec3a57f0a2b1650462d692865cd671675bd171630bf62c2d2aeade58458cb7a86286585670b51875a4b0afe2c643cfb4ed711852aa149614c98b7ad27d8970b4b165f82fd8b22623ca18fb3c432cc58504cb3945ccfb43c4dc172aaac662c2ec61cae9415ec7d860b16d782acd12822ae5bcb9aba31658cfb5a49f9ce1552d42cc65a1e6783c57f26e26e554614e71ee35e64cf16545fc10aaa96ac385ecc2ad264d410e32ce0d743d8b57416229252961166b79f69d8bd9632ae59cb98b190f0d11ce3c555068af69b82ccf10d72d5736545cc555671574dcc3071b9e4dc6b9611552cd870c5b9a5a55d42d65)))
(br 226
(br 160
(k 8 14 0x1653943945ec66aea2f6624b0aba3f5670f917b59cb78d7ae63c6c599355c19a2ad8b5a5170d78f95d5572865ecb9b2a0a1973395715843f5671af0ccb7ac583ec599ca1caba8599fa3c59330ab28bd8ddb16b4a5e01fca51227d82ce3ec59a5e7285289d5d478af6c28668b35a41e2385690ab3323c4ae9696158b1373161fa2f66344d8b78f72f6cf84b8ab62ce52945ec3f4cb33c3f427cf109f394b318b1664dd6964d5f0b330e55c3f56d2f615f2cca4ade1fa1c6ae8b79652f614ab89ca1cac98429e2678c68c4abac28166709fa214668f15a53b)
(br 174
(k 8 13 0x4dcd69b160cc5835d5b6743e5995cc60d8715b4ec2b6878c5a6e27ec3ae22fe1824fd8b57c56cd78bf885ab64ec879ce13b61cd3887b067d8615393a2145745992e26557318b0bd9ee38c7d98233c156c59734fd5f085b1257d3728430e9d8698e09ce3ed8311b2fe276c48c48bd9ce85855ce739cdf97f35e4d8b15943ce9f8deb3237ad89a306f4e742d9f60c1f6594b32165c49b887a76d3b160c5b7e5fd0b0859cec18624c1b5e376c5a7612e28487b4e57869cb326e30ebd9a31ee2267093b0e71f616670b06afad20e756c2e2c5a7618b59cab8718489d239d5b17b2ae59c57a76c48708614b919a608cf57d55)
(br 125
(k 8 16 0xc3861cfd306306a28599375a58b14552435ec48d7aca69cd7b72cf8f239a879392fc4f90f2847e9452fc878e1464b4b06baab633ea18a28c397b306ad9552d2b382ea1425a58956caaa2e524789a75bc33ead811ecf8bf56cb9b0650cb79ce0caa92b38caac217162ca18b8ae632ab3aaa169514b0b060a50792ccaa8f164c50c52ad2167554c15952f1712da554b29692ce9d8c99371751fa0f26441c23487d5d42b545394b493956c27413aba83c88564d451fa175464c88479191442e2664c4a320f26a470b22ad88cb0a7296918e0ad5143456d3c4b30fd06657115b372ba83db223c82e63d9835d51939413a395934e41ee48ad2528cc8ba97b7445cc14224c7d1362a83e986598aa8879e24e9373055f)
(k 9 15 0x5249d8b3859d453c4465492b6b88ab8ba8bf0bf4655b0d317e2b68ca922eab48ab9e2c185f8728f72944ec6157b2cc1fa514e50614855b0b30f1485690e53055f0c12bca499156d7510b555370bf1a6b98598c112eaf817b5d5573946155f43c17560d5b02b6ba972c28ad94aaf8ba9828c819a8c8d33847bad22e21c4c296918278b6227657c899372e617b57d6715f5843068c8ba9a657c60caf97e1d257ab6c38aa89da6e43c2eaada322aa55cf165415b43cad1572944a98310f1394dc8509514a9087090f0484a32cc2149707d0ab2e4c104b97360d4539c2445d4429825fad228a30e9089109d9ce608908c110aafaaa2be27e738738d38c1aca57d753042eac19670166baab6c1aae19f5d4a298d1892eaababe2b6b88ba999594e54640855a4913062ca2cab4a8a306b68b6ae202d254568baaae10aaab2a10a30427e5688551425c67922af9e2688608b8aea2e659cf72be15b59cab97b0adae2aa885b062aab98c495b0599c63dd691555ccabb1652431614ac89ca274196b98668fd28ac5a7ec39750cd5ec909451faad8749661ee6087bad2af97e18d0b09229fae614260caaaae15731a2dec1ae6b38aab0e2aa2e6abb220e32cc17ec5a7e3055f1652e616521c38cb796631285b165c4166c5abe15f38d835a4d30c5aae57c624b98c59ca0791426baea13a35d5f56c6145d55b1392843125d55b554e943c5a4ba8f909509b12e57ce30bfaca7c8cd0a492e57c855141462cab49c6608624e12747e8b29430dd89d5d55b1991835d45d58955c176c182757556c4fcad98562c5d4c157ce546517))))
(br 244
(br 193
(k 9 16 0x55c1ae5cc68a1e18273868a32181272878cf93e7dab615b4653f1995044fcad89f8b4a321cec885a4d743cd10d10b54fd7305cd0f236adb0e0d1aaeb48b4aba4fc67423c6756167c3849f27e3326546655d5fd5b734664b496730aa08878c3ab65bcfb15c34e6c55b16955cb08d8b2a1ce4fce346cb0ad24e4b50e31ce584c11652c2729a21692fc2ceb49a613f5a5af16964456c5a5574641c6b49615cd170b4ace3e425c6056133e1b967d390a297e8dab67d810a7288dad2c683f569664c2a8212e2cc7c87c859a7eb98e715b2e635eb79f61af2cc55cbfa1627e635a70deb32ddad216555cb49af30aa0abac582d4e30c39825a49f9ce43c0f9574d71951a716161cd7aba2161c48b0c112e689ce11b2d4d356c43c186d7b0e4fd370b392e2c22ceae9992d27c8a530aa095e0e51e4608fd0adae6c085849fae655cd318739c2d4c69814dc5c4294c29fa6546154531a8c8c6872b0aa08ada42a48604c2a921f637ab4a8a0cd30d570c31bd34409f17e61aae1f68db021994e45c5bd2d219555d811955fc550d8aca30ab99912f66045fd695155b06555b2d4345454fcf1)
(k 9 16 0xb09490fb59c3c557067b320ab30ac58f16bd550a49816bcb6985185554584a285ab022fe78ab621e30aaa9875753b030d995543947e985504614fb0c59c6b485158b19644cb38b79f650cf118b13761cc297f18130e5fcdcab68c9872aa30eb485aaba504e318b33daf1375a4a18b4afe32aad9e23167b8b792f2c27da761663025ecc38c39695fc376c3ab617f2bd854ec0b361ca08fb2ba9db162f662dbf39c30e3ed5b1415ec72d7372cc289b1e4f92b618217ead90e5cd2f2c25fc5fd432ad576bdd135221ec08a0aba514710a29c6598719e75a58b0a19ca2867b95e2b6a4a2e1632e63c86097e36255ccc8d31572c65ec214b083cb72ad97343c5ecc59874dce50d109c94a5a8d30b52ba345690d130e0faaea6e71833e644b930e688a48d106b96a60b2a31661cbfaba7382c867d5b2ce5cc6557f30c2aacc957344604aab0e78a16b287c8ab9635a45ed5d30a2da614ab887ac21872f6614b1ad2a08c3ab69db4e27e286b48b4ab62d2ae8b48cf0d1ad2186adafe3a4186bf887ab63ecfd0bdb5e5bcd18b4ace19e5bd4346c1ca5755b24221e60ac29d8a18b3bc62c25fcab1614fc2aa7496956c4fc5cd5b6dc35e7b9672b627e7495e2b6a4a2e10f2d2ad9670d7ab62bab497326e59c30eaea7e26ea484e8ca8fa2e466aaabf856cf1167554b9a362e6644c39555850b0a2aaa58c2e6a08ccaaa142788578f159c3c56333c2fc3c4a2b0a4486655530a52438d6710f58ca50a09ca2c6c29660b3a92d79821e29f8b997b1661c6c590b1b158d694bd71))
(br 175
(br 157
(k 5 9 0xbd966574d72ce1ae2cd5b16f199614b89f6282719fa326978bd98b55c48561)
(br 85
(k 7 10 0x19f3261c6c18b98e36acbd98734461cb0b161c2ae87b96722631a0e2bd9c62726bc3f5851615a459b1619611e21c2d9c62cd9345c2c26149105695d6a4709662c618258daf0ca35e19593193244614c9b065281a5a928a294488e13e4fb)
(br 97
(k 7 11 0x5bcd71672261ae3047cae65d82cc2ea7bb0ab99960244f92fc9b09b1ee898d199332cb38b35ec2442c2c184dac6d483f8c98e20f761423d932749b9632942f63f850a8a0e15d460cbda8a4e8ae92208f10ec1a72304f90fd1ca31c608d7ac6599f61fa60c68ce11213c5835d42f62d5832c27286090e4dd752725a4651a9242c38729872c2488d30c2a426e521142334788b55d49c8baa8a0dca42ba99d175615873a55b)
(k 9 16 0x23c56c5c8692fc242ad8ae93a58cd70d72b66acb322c2e656d17121344ae84eb1615b5bc6895d2cccb0d185f3166584e96335c16ab19c64dcbb15b1390459ca514ba95d1767c83e9821d25293a0fd384529664dcfb0b497545c08f394bf16135c16aad9d238c16a504e317ebd8abb164d8c69450fd614bf2d26bd8b0bf11e2cd5b0bf3169b9670b53162b62759f10f2821125a8f115430ac5ae6316d586258b16aae9ae458c58504e30e368c8f0e344c23247ace14a4649081e4f943cd705296a2d2a0a6e5d8d498509b09122d930d899d312c28e589f64ca50624bdb5e59d931930e529470b0a1c2ae9660d1b52ba8bab3e1895d5931a961c9c8ba8bab0aa2ab6199232ba8b08bdaea14a35d0f09d514489ca0a55d4c1189574664b298931a2ea509914e4f93ed831f25bc6884db265a46bcc9878ad2a09870e95758b19317e4dc2ece30e326d7b18b1e75ecfb05ab1215a1896bd750c4aea74a2e048b12bd9f60bab52c4b0ead8b38c48edb2658dab0f909b64c32ccf176614b4b1617644c5f93714119e5a4cb5ec326d488b97534ec283a517674c48c498b33ac3ab618b18b305af07eba2514674c4b16c28d398b30ead87cac67dbf62f62f67d8d79c75cc44c615735742e46155d58c58d9307cb1a5bc1427c9695758b089ac6c3b9608f1ae1aed786898756c2e4668c5a8a3a4bf22c23c6b8f115b3167493618b1ae4d9c61121d24d89b89705f21ce32ec584a28f3a7228ae58a28c117b5d4aeb5e0a53f4bab0a33aad9f6c18c60bd9a22d49b1372265d8d489d2422ea514d109b116d1ab61450b35d55b0b364c1f4489827d8b484d85a916505a30e161cae8fb62c93))))
(br 193
(k 9 16 0x584ab8a48a0aae5749d8ab98b5a48f0618b49a61167391e18723d1904f9ce6b84645f11923cfb1750c35ecd1aea3ecca9cd0c13c48f4dd5b67c302ad9612ce58ca08d7aba2b6ab8b183e4e7b165ed570e707e97b61cfb19f5a49b86e5852e21cf69da34655b5d439e464b9ab61f63a57330ead9372aecf8ae9651a758cbdb5e2f62b6ab9453e5490b39575a416a4586892e1ae12e489f61222ca614891a21124f844ae261ab60d2334c10669fa55c335692ccf12fc1aead9670c88e756ca096715b1ae26d730c11f232a3455b2829bb5e5789b8b1b0a326b395706b9c23c5691932ce58cb09572d2574b311926e5cc789690bf55cc10abb162ec7d9f2b78b185d4fb64cc29650f15a4a285d4c2ac6ae83469b91e2d25faae0d12ba5984b833e49b269b82b5372cce39f61422cc3c4ba9f61890cd45d751e27497e14a2c8bd2ba395a332a0962ed870b515e3c48b08b1766885da2e0ae33a6258b0e514aba8f13ec8f08b08b08b5d44858762405773cba9161bd9f09d1cc274930b09f2ae86755d2ccd756d0f1732d2236ae8aeb4611917c1d22d848b3a514bf0345754642d4f123c3f4b30f135d5b0d30d73c4292718d71fa8cace16a1a32d55b4dd3f)
(br 157
(k 7 14 0x61458d691913162aa575871672c60b25255b15b574584adb26c08c99675ec554ad95d6159513719f56d8532a30ac996f18559c6557b3165a856cb52cec385a57b316614c39a235e614c397b17b5a4c9a8218b5a4a091b2aeae8cf90f0a55bcfb59459c3a458cfb64c9787185a58b2fc5bc62cbf35d1b0d19faad8b798b2ce61cd78a099e68d430cf18b56c43d9358571)
(k 9 20 0x2de1875557314310f62cd1973186b18ba98d58438c7d8f159c2ae4e9730659e238d670c9ade5ccb3aaa2de584b39660f12fc25468aaa0f162d0f58d9503ec5fadec59431af5cc21e688ca83c472b32c5991326a085a94161c61ac616a3c4554fb59d6515d2c214158438d675cc584aeade2de2bd5502ecf9504c990f55cad87d94327e21e6bcc9aae5bc3ec61d552d21ae87ab61f643d7b1730c0ac2878fd18155cbdab655443d5d0d7966b4b1630e5ec43c6a4fb5bcb99430ada32ab9691af2ae35eadaaaba87d8aba32a4b962ae0d76bc7d8af2dead8b788cab6a49860e3292b38c5867aaaa1956c485a5571575ecb996f0464b4b96ab85a5af1f62fd5b1732d25ecb7986c4b4e0c396f2ae598665551571a643c34d6f2cd8b1191c63ec598d36ec5ecb9a42e585cd6f2864fc4fc62cbf0d743d5b0c390f1f6ad96f15b1f6b39431870bf16c35d0f15b35e7d8d362c61c62cbf21ebdbc6318ad9872de55c2bcb0ace618c593f1932aab38b3af609f96938c67ae659d432ad6502ecd58fb59ca18a1af60e92fc6bd0f0e93ed5b038c7db16b397b1690e943caaab635e4fd43149316b9bf6318b38554e956cc31671672e6c597b05999e4fd432ad7145c182898b31f61763ec5a45d9122864b8b49666143ec5a95d09bb3e2fd652e2ad8ada7ed38a19732ace7062ce326e2ae5557b0c8af661c16a718e75a45ed551911ce4dc2fc3a48f1ae39c3a5372d421ed1aaa30a3e5695d55b62438d6305f9e219556caa8b49552fcabb12b9826e5089b96a61c33d5562438d691553c5671693225545ed372ce16a58d730bd92278859d211731af3c54908d0e72d4aa8ba8baaae2eab39e268b2a19f2ae9b96305ecf12fc3c45f9371aecfab617eb39860d7a1ead9551555ccb3a2e3163e4b98e719f316b4aba1a75743c5670bf5cc1262450f0bd0f1244bf0bf34c3c56756d875950b)))))))))
(br 73
(br 199
(k 9 18 0x33d7b554b896750cb1847967226af8326a2b0a0e3464aa96726eb88718c28aa93764ca113690839d432264dcb3859cc991358c644d0971312a1aaa16655432671aceafb0e35eab96733d552be19e738971367186791e2aa59c42cc593b5a4b08c593b55c9fa6e19e39d430e72be31667a2617f39c9b89713611357cb390f2ec06b5fd5f2ce85855ccf4ecb368cb51570e325c50cab862d573065ecb19455a4e7157073aae50d9114361c0cf55ce32ce515692d42726099102b4af182738975a439c55ce30b31c63dd7f2ce2ae8996aaf82ccc70af1c62ce5996a3042d4cf1de0b533c8d0ef1c64b862c8b2861822ae4284b96a719ceaa8b19652be3046382ec679caab88513a31a5a8305430c11c21af38cb52daaf857cc10c139c5a838cb533d575d46643bda33220d7b0ab395517557db15141c65a8d1aae2ae1672d57557c2da3ccb521415e46cb5515694642d418e778d725c22c22d5f10b59cc993b236598b38bfabe16d31d572862766b9822be9f850cb31de46ccf3c4d105ec6558b6853719e1c62cd0f27e2be4dc58c55c599a757da1087ac657ccf13b3e457d3f7342be12e7997f6144843355f2f655c35cf3276608ab8ab96366cbd93b33d550cc87398234d570cf59c39d8310b5ec62c34d574ec69c68ce3073982665572fe3167babe2ce8dad2ae85d8afa7627635e7196758c1936bce31debd857cd130a05ece357d751de668c68d0aae286c98a1867aae57c33d675d4e517518b17138d5f2da19eb29fa8c82ea678ba96912f2ae529c63dc7c99a2ea2d23dc578a199e689852d433caf9cf0bd9ceababa1662f6ab87b30a78a2615738c06b3dc6bce331667ac617516965d573bc1751e264d6333cb2a868da8218302f976342614b49ce35c8f16906bad25758b69c27d9357c18273a864ecfb)
(br 226
(br 160
(k 7 13 0xb8abe664cd1672be728ae95f14a59d850789de2ea4ecbd99357c1bd1c69daf6c58bda860d79c6bd8bd8d162c62c8755c5c4342bd9ca5747898b59ccf0b099a2f662cc68b398b3955717b2ceae9f212f62c8d8685572862ae798679af21e17ed3a760f9342aba5ebd897b2610f4ed8712f59c342ae9991c26686156735e728c99a13f57b35631a64d3b072af655c3f58d2bac58c99e2af96619355c4dd5f0fd26e26e66af659d69)
(br 125
(k 7 14 0x3f47289d56cbf0a33bc879370e321e26e274c104e97a3047b86b93e3d856da721e2fcb338c8c9551853c434c7b1894fcb487294a1852b687859ad26091e13e2ac4dc4e9ae34c2b64789f2cd9357c1fa0553f46158d57cb49661fa5a4c10afb4e28d7b15f4fca19ce0b30b3182af9fa584a1a7617513a6081422a969186af9664fca18b484ba7e3e4528a30a530c4e8bb1822d243cb359d2f)
(br 174
(k 8 13 0x1652e227eaf8afb42c589d95f61c2b673b060adaaec195f15b1f2c397f43c56cab9af1ce31cc118b6146793f57c066ab667b365ec39d8317b57c9da1e2165c462cbfabe15f6857b0cdb12ad83055f2f69da6e50855ce72762f63855f15b3169b8316cdab627656da70deb426255719b342b3855ce75fc3dd5f48455c4dc6855b67cbf82fead95739c5fb1617e5fd3f17f0bf27ec58bfaf6578cd98b59c0c139d8b57d0b5a462c13a739711672d285af60e355d9b087859afe85ab617f62c66d852f6af85c4991672bc3cc4caf635ec595f4ed55)
(k 9 15 0x34e64cbf8d4b0a4fc3265fd5f3063165fd7b26e4ed7112150c0bdb0673aea2ea2848c99157d5b0a115f465671210c1242ba89cb2a1de39caf93a6f5550bfabe6f478890aaab285fd9b155155594b4b262ce2cea496960c3c442c9daaa5857b17b3121696253b1672925d426c77af65fd9b35cb38b326e31a5d5191e25a58355c4ec60cb885faea8c8aa88caeacd99110b5a45a4305754dd5b0f117e17e42d7f0bfb2660c4641f4f15ecb3136326614b48c10c29e2304cdaea9b8ba9551193842fce556c60c4642cc609e216687af656d1357c1493c45ed5559cb08bd859a6e2ceaa8599e244d571371452ea8cab6ca89d89d8cdad2bf8b4b0617f4ec3c48c95559cb089bad2bd860cb4b364bc5b44ca76ab867855c66d75464ef1491835d4bf1752429b80b33bd83336baad2ad8788b497e0d0966bd859ad210b5ed9359c136728d30e92fd5b0d30b31a93c5750c73045d4e91a73267ba6e0bf394304f1078aeacd8b497b3dd1357da316917b0b310b2fd7f11335d5f10b3365d5371a31a364c7c8af92e33c42c8d97b2cd6717b5843843e575137484334909d224277825d211c2af82455f3941de8c8a13f55b61cc315f15f25c3bcbf05f9221ee428528bf2742fcc112113b2be4e92eaa85c862d0b30450d2128a2aeaa84b8c12aa2755b39c1f425c6792219357ca195702cd6957d875b419357c9d93233c9f96951455c10a27567555953c4092e88b298315757cb30af84b8faba9822ae1de3cd451ce1573955f2d21ce31cc121455c60870abe1de57c5d4bf514c393a0fa19e10a2b4b3514274af9575b45eca2955654f1464d1))))
(br 217
(br 125
(k 6 14 0xbd93a584b88b331625e2cd7b6842f659821e528b35d5cf17b69d8512f5a435d9357c9d93f28602ccb4a8a87897b263bc2d29786bb26afb0650d67)
(br 160
(k 7 14 0x11b5743cc97ace27658c6152f0ba9ca64c4dcfd57ca511b0f364c5ed2f1750e364d5f18331655cb19612ce61af61375ec69d6303eaf62ed5739ca18ba9e64bc2c697a36d096611b2ccbd96705da26af98b13b4dd690bf0594b4aae9da1e4bcf9)
(k 9 17 0x6053b46458ce75245854316325e16627497867b1aca8e70f10b33953b0a31ca27687885a42deaaa2aa2fec28bda26242c58c2b524fc62d9357c59c6b8ef18721635835a6e16742c5fcc386c5834dd7b2cc2f6bf8bda6eaf8cd89b8729610cf6355f5ed1306b11b2f659821eaba169b91365457c778cf25e2f6cd8bb0b197e85b466182945eccf10b5a4bf09b95f0d08deb3af65982cd5f2ae166c1a26336ab9432ce58cc198b2fc898e319e2d259abe458c1833d5762c9f963286316b39761ee2be5a4bf1e617e7387390f2cc978ba92f15f55c57d672c667af617b2c6aaa1619e2c2ea8bf9712c6c28ea8af9eeb4830a5297e4ea76d180e364d0f59c0b359d1917f4dd491932f628a242c9aceaa961071a3243c9b83c58555439d4358c21e2fd2112110f2cccf55d9516313b4dc39c5fd3b09dafe718c9a6eaa93f15519333c1c6aaa5eb38bf8909132fc44cb31c62ea48567121326c5abe0b4a26afac219e0cf5553b1cea1b0e5a89d9632d24fc16668d7f18d62cc9abe242514aface346057aaa57d390b52aa57d7507d32a78859caf966a28c10e4b4b5e155232b397117b286b28d786555559cd194358c29490abe2ce57caaa8a5a59903595e1c6558554a2ad25f8c29652d2788b19612aa9b85ed2f07b8e52fc71afeaf9220f70f72d471abe1563844b8d717e07d2d4cf1deaa833c913c4bd0ef16a2fc624b282d4cf5d51919317e2f667abe18233c38d7b216738d0867b26788609190709167389097e15f68c5f96a3c56955cd1066cbda2638cb38abb1630abfabe09fa16bf8b3a7658c6857b17f57d3719b0f95ecc185ed574ec55c9d99e34659c69d8557d0f1a117b61446c38cc14ec362c28c5b42af8cd93b3161bd5ed572c659ccf5542ccc193b17b57c57d8b0af2ce60cbf8cdaae62c3dd5f4845fc67cbfaf659d0b5a55d)))
(br 208
(br 175
(k 9 21 0x1190ab23225ce50738e51ee5c8718f72944885fd7538455cc998b1935fd8d2d41ce2c6718f72d442ad20e75d5210913c45fcad84b9661e23dd215141ae17e85afe0b1afebd9661664d8bd8c9a16182cda6e2ea19a708598599e2bf9930b53a42cce556c334c18334f11cabd99b44cc3072a3218b4847296728a5f839490966738514b33c42c65d99b0e8af685885b26176c58bd97f32662cf71c258cc70e32fc1ce38d755ec698cf0bf3dc5b5ab0c103c9c652855cbf2cc67b1656c6b18d18d1636ad7f2721eeb496116319b2c6485cf0bf2b685885b4eba8c199b0bf19ec5aae08598e33cb317f13e3dd3764dcb06b12f2fe5985990b38c1ac12229b4e1cc979572fc9717b3922f6d88166719a221669d851caba8baa7248471cc5ad212155cb4afec496a21607898e1cabda16598c983a5930e8966bfaf6b3819c4f9660fd3c48f03c575332395a72fd5b0f12d25ecb1885aea2ea748f74dc0f67b81f4f717f66c7293622c3dcbb44cc368c42c2b6c285fd21216e3bf22d25fcaa85257f3343351358c2d4908e51fa1ee6681c65a92216a7494ac58b08b0b1a61417aad82f55b2d41ae85b2660c1d261af60fa90aead48d38bf96a23c0b25ab2670b0e2ea66cc18384bb44cab85a4708b555c9cb161ce36a729755ec26ebd8b688d0ab97e38cb50bf28438d6962da75740d1ba2bd9c64dc4bd670b326eb1838cae8915ec3dccd1e219ecda2617b59c346bd9c64dd930c699a3945b4fd2bac5869d8b26e2cd695042ec5284dd7b2da608adb4662c61cc59a30b528a3167e860a1e47b9e18330456c35d8330c7b089182294294c34bc39427c878adb4e618bda5e574b305298634c30cb364cfb)
(k 9 15 0x23da356caeaea64c3444858750c346ad9872fe286aa8a1ac61632f6baaba2c64fc12eb1a8656da739c57439e5f97f21ead9630e70e756d3f33ead96727e1b12baad91e33ec9871a362aabfb3626e1754dd5b15b5a5a742c286b19670cd96d59c59c9bafe6895d3cc2ae8c8bd98717b584b6868aae5a4ae9ce2ea5b4b697568cc3ab62ae59d5d0d15a45d4b395d554aeaead8999302ad97b1575b4b49ce2d226e5a95d3cd9b15d13710f56c2ea9baba5a8ad8adaea16ab396161c35e59cabaea5fd550adaeac88ad8d115561c16a709865756942d890172ba96d2ba5a4e75ec585430e721eb1832e50c38cb1aaeba96d2d21af286b1af617b55ca1ace67b36a0858d370fb17b1f6b08cdafe0de2bd1b59c2fe5d8899a31668784d90f13768c77b3646d570f1166729223e49d1d206f2ccf12fc234789fac993a31c51957464ef0219e257878995232bfab61371aebf89b9413bc579e62261e22d2cfab61667784a8ef4dc4dd0f15b2324dcb4afe2ba7993e2c2316574b48b4b36182bdaae22621ed78bf1955fd6305993a0af13a47b5e13acf85a95743c6557f56ce70b49a25753f60c3ec336c1a1e2ce9f96d0b35a4a196316921e65557038d0b64c6558b0fb66c61d6318b0b35c4cdafe50cabaaa1132ae166bd9435d45ed612da0ab58c5d478af6b38b19671635ed695052f))
(k 9 16 0x57c156729215543f4a1183465492e25ed71554b495b27213f2d285b1260c4e432647939624b8abe18e2fc9d15716528a59d552425c44ec58cf346456cab8e943d9509116312271871846ce324567071abec186155510f0e357d5b3a433d4361cb513b30655c55cef026ce556cb501bcef4656913b16760c275570af1715d5551632aeb497e2aa55c4ecef43c2fc35cad9133947babe17555c7b8e90f757d3730c55c23c5f85fa5e16aababe0cf1de244ab2ae16a15e71abe23438c970ef2fd5513917e17eab8799562ae5aa6e2ae1e62aeaf8afb06ba831cc166457cb2983175275450799572d43ccc15a51934428a284c099326e5d456c77a92c185c4cda5eb393b17534e0c123cfd27208f43c4f8d764c97abe7d88799318725e2e261cb518757c68aea2c657c58cc399ac687c85aaea4e8b28ba99325e43d632be25eb3858ccf50c326cc89d55ce50b2b0e2ea286b297b64cab862d9357cfd1870b558c38cd15a541)))))
(br 82
(br 199
(br 175
(k 8 15 0x326b396a0e533c394b30e526c558558b532c16a658378970af2ad7f18b55ce31ee61cd10b502da8593b38cb533c6382cc4799e6883447299e27ccb68c27c43c7c97613e6b8ab18e7d87c9652aa5a431c614cb1667e86c57334659c5ec68d83183216d7bc63961aec1b9eba85a4cb2ec659cb2ed0f16672976c196a2d2c586589b5ccd71561732ac6592e03c97335cf931c32cf75fc2d2658c755c16d346b790b32c21e859663dc1966b98e2ac08f5fcab16716712e5a996718658c73ed9345c1ca61468461460da307f5cce5064d856e4395a12d5f95d415633c1cac690f2f6c98668c73e5757241f268432d855d46142e6d08cb19e6157531255ce56c4166d0868d7564c64c64ce35c44a9fa2ca35eab819e89b5e3266bd730f90fd64cfb2cebab3233235e1c6668cd9ae2da16ad18d132cb38fb5d438cfd5a541)
(k 9 18 0x8c825c5edaf45c395410c09414659b32222e0d1665415cc604a08a09ca5a81822d57b18eba8fd272604fb50c16a3262d4d70b51b964c2d57338c38d691dea28fb0344b5181654f30ba96a5b4cf0ad33e8b845d9918119ea1aca8c8cc8cd99ea0ace1e61932bc4b8c71ee2362367283447b96a19343c5ecb50792ace55d432c5c41ca599568d9fa678b69934ec1c659c7ba5e0d11c23dd750e33f4cf5a5411f6b18ba85d42ea5aad27987281c6bab622ea595692d4cf34431c71822ce333c598cb08f1c6cda2e09732c12a3951738c6b822cb38719ae67867996688ef43c344345692ea9b85ec38c688b38d711e72aea678f90c71991f25d4cd11b1175d4b55a433ab2b26a0aae0795041ca5154366416f644c69ca0c11cad8aea665571574845d53906f22e2bc3ccab1992ae5d4e306ba2e5d87998e17b664c693b2ce18d28aa1ae6286b18bdaae1166b8c4966286559ca3dc58c6354338c23c50ce325c50c505995cc344ef5d4182689e667b5e1a20d155cd197f1af0cf21ed185a92e19ea08fb58d7505047daeada8ef33e332c4ace30e515710cf8d8ac661ce51872ea2fe72b323322ce72a721e69088b8b50d899e4bce52724858d1392ea634909eeb9b4237a3dc1ee90aea61c2bc58d571ee1e655d211572143cc7b9821ee16a7192268867d6712f1ee5fc799755ccbd871aae8b897859d2f3049d9f6b48196cf8ba867b3e624654f359d8b2fe1820e3272979ca48461d69097b0e68ca08fd9c56c5750cf25e2ce799ee25e25e68a8ab98b38bfad29d83a435e97b62362798485955fc1d2d0aea5a8bf84ecd725c25ce32e6244d11f6b1b0a2e630e578a2ae25d432a798cf1ee908d19ca19631232a909713cc5c4e330e3bc7293223213a5582accb11966cbd99e0fe1c62bccf12219eab96a4bc5fcb89694ec2acc497308f06b244ab96a06b2d49b95e859a21ca2c69d9750b518d2e67299ea08fb64d55))
(br 217
(br 171
(k 8 16 0x2eaaf9ca678c989b9e6ca867a9244c658b31de8788792e16543d551831de33d191932ce3a4a48f32d45cc728ef21e60da3085a6e1f287b2a1a15ccd199b0d19ca3e57b57c15f1ad7b16932cbf30c1bc719731ae25caf8798c309733c182679692d51908596611661a6e0d7394342728b50e530cb30c10cf2d44b9c616a394cb1de878196b399e57c3953b2d23e4bf3443bc2e6d0a5e1f207298659a5eba82fce50c59c630d9957c9d8778bf0ef4bc61ad2a08ba8342c19c68785d85d97e32d5f0c6ae662c2cc71abeaa847862ce357c5fad231a0e513a5faea64c38d6950517)
(br 170
(k 8 15 0x12f2be19eba96ac28a0865abe8b835cb50cb244d10cf0b36642accb18d35c186af91716a5f832c6ba1e1ae5a86595612f57cc493b2fc910d09933464e4c31ec0b38cb45d756149d8634cb16697865b26a09ca1732de9782e630ce561460939326af93b3ec2eac2842c6f2d4c68688e62145d4652d45cd176bc5d5710651af4e55f0af0993945147907933458cc166442c7b0af9f61ca06f31ac2a5e57cb507299957d1702ac6b2be23cb50b52be579a248830a8b868a5eba845d751874bcc99caa09c61692ea9796730e2acb797b17b121344cf186778728ccabe5c43ec634b5065abe0b9b62afa5e4ec5d4d8ae2624e5272c28af8ba8bf8c357d854843949d95f1862bebd87db325c490b2674835cb50d71de1a32d4cf5cc2cc6182d5632ce6b8de11630c970b52ac59d17139242304d116f4dcf3)
(k 9 16 0x3626046059d02d537232c09216541fa8cae21af3265ed195d43ec615730fb4ec6648bb7230cb486e50f1de7d879a32c28c9887b3ac0b065c54508baeaa088ca86b3828a8c90f4ec524979f60f9654664664c0a8a8c8c193b3ed671852429b87da7e50c2869d8c2a5ea0aca1a21ae0d1464af17f2fc1aec9a823ec2bd6921e9d82925f8b30baa1e7db066190b0bf21e978cf58c5c4196c5b1a1f6618c38f718558c59433569169169594b56c434227459a2e39e61a8a1ee3a5211d10b55a4909496357f0b297107db4ec28c58d726e1567d867966c99ca09130672afe2821f6d082ac8f61ce33f4344282489b1634244a0b426443eca0b3216a16a6c467da1514514e48a2b326c5910bf0c6af6658b3505851132ce282599635a52f0c69215a46e5993229c8b98658bf3ecc18658479f61f65f8d71d24e8c886185f8cb45c68ae61736bc7496a30a38c32d7350438d930d72f617e7db0622e1ca7d8c12822d46887093a89ba21af38c5ccd71d21ee35c5f9f6b1845cbb1732ced5860c8f17e5ccfb0c30ab2fc67af65985fcbf2261766b88b8f732d215d55f)))
(br 235
(br 160
(k 9 16 0xab86d5a158c614674cd57c2e23dc1427baaa10f38d65071b8a595691693bc7c99a1de42b322c664c0bf45c97ae65bd490f9326b88c98b89f2af85a85c4b558c19666abeb4b1a1192243bc791632fc1c62847f18ec984ab420c3464f90f917619658d7112a878724e90af96333ce319b17b57c6c5676142f6afb421d232671a920e34bcaf917344b51733063ec55464d5f2ae8b870a5e30c9d0d12e2334afad2ba8524c6ae257cab8b388557ca4957634deb2619b635551552aed086355564459d8919323655d6516f31a09db1a2cd2f57c4bd676145cc4ed7b1f2196b38b295564c17619e37aae2ca55c794642c6618b33ec4bca49672be276ab8b195f6847c97e2ae2c62ce32d575950f1730bda36b296718b276afb0acc8af8c315f25c2e60cb57d7b45cbf17b33c45c173635554bc6c5652c607daf661abe3f897865abe19ea19490cf58c6bd6508bb62b396a06bdbb1e42645ec79684cf05d97e7caae18b55c1c632d2f58c336b198634659d5f15f60d0f5d4e518d03c9caba87298701e45f9ca3325989555c395635d4684685632ce276b2a921af58cb3ae20ccaead0abe678b19e90e32beb882766792f2be71b32b48635490cf0cb30c08b58caf986292c69ae26c21e2d4cf057c7935cb388f30cb33942ce679830cf57ce364cfd)
(br 125
(k 8 13 0x298bf1de32647ab65bc525632ce09d5d58b3465ccfd27264c1227e9391ee3a4c307e9392ea47b061d22448757c59cb18478bf1ee31d5f23650cab0a182d53f5cc2fd67594b78b3aaa1ca5147e83285a9d2baab617e18735e1668791e17e8d887b26ad96f60c17b2e660dd10b52cc4eaea4e42ac2cc8f10e05b30c9f64d5f45c5bc30c2758509d64462cb9aaa2e6ba8c5966af85989d2be13a7789759c16a4e8b30e9326aaae20e205a9622d8ca2cd654bc1492b657cc33f53b)
(br 90
(k 9 18 0x9c857ad2aa85d49cb0aad9211751e64dd491851eeaf88b8688e11ee47847a760e323c1a247a72af8598b36145f89b38ca4857d8d3947ba5e276216c496946c31d431551372aa5a5893cc5a44ed5512f5244bc71abe10b3945ec1568babe58ce316730c7b91e2c62ce2766baaa4dcf30cf50c4f079aea326af8caa7228690838d432beb8949195af14504585789b30ce50ab38d9315f18e10f42c3444e4baa16af8ba95b45ce3042c559c6af9ca47830d1946c58cf360c3125a55516932aa28ca9b128ab28719691172764bd550b198738d5f12f3dc79b0a4841854bcc4abe322624595b15545958139457c1c6afb1a2beb2a9248827d3708b8b99752be2cccf0fe19e4b9c62fc5d4f33443cc718c6abea48d88d8b12644d09490cd9a12cad8ace1915d443d8131a2ead095f45c57cba8adb0610f30c57ccf625a33955719308f5d4ca98928a5c4b79632ae3262e2c6831adcb26c29390b8b62c4868d0b18636230a64da145c6bcc9a422b6b8aeaaf856d954dc5c4c4857cb89cac98af8e568463457db12ea4e58511717557c57d8514365521554e9)
(k 9 15 0x644af85d55f2842ea634e30e9122728ef554302394cf46458c175334e91ee3955f15f59c1caafaae2e6668e559442d890f317eb885fa7619a394558f757c2fc970e91ee50aaa0bd8caa42579d232a57d391e611a2fd5715b2ae58c4e55f2d21ee5085faead1a6e03c86f17ecd84f859d572fd833945ccad8a28b3aae3c8e518e3055b1452b64eb062ae5ed3b3bc2ae7e963157274a29e61451933f432c5faae61ce557d190b29551671a15ed5716758c2cd5f15f61c276ab8b3abed19ca16f13b116c1aae554ef43cc30619821ca3dc5a4f92fc5549707981acf359c8587289d4bc39460a76aa8245554dc38c6344d9caaf956272304554555552cac28aaae2979890afaaa55d75394468af92f2aeb48ba9f22ae77a1e1831435a4af8b49e61865d45d4f355cc119921e17e33c9daae2be559ca04b8e22ae57c9d2cacc8558af991274798c227642a8a8c9a20e356cb38748e31672e60e95d59d32c9c85cce318b2f674a5eaf860d652ea5a55716713915b5d55f17b1752b6b8861abe728baaae1325c456d7515b57c598baa16718b9865ace1853955f2862e250cf30bdace2be1ee6352f5cc67cbda8671956aa819332c5d8b362d5f0559ca32d670e556c19332d5f0cb56ce90594e532d570c2b1608f2ad9315f195193272afb1666c57d7b59cc1832c9756c25c458c109717e72aae71a1e2b618eab8c18c12ea13e2ae60c970de1a155cbf3943cc659fa388ab8ba97e17e23ca19c63cc870cd0cd55cb30ba95757c17eab8abb32615831676049d46517))))
(br 208
(br 175
(br 125
(k 7 13 0xe532cfd0619fad38598bb1fc7e90f30c638b50b307f30c638f63323945a8bf0ab38c6391e09d394394850b6a2e5d84296a31ccb08f0c71ec4dc9f305751550c1b9eba8cb4e426c4f826cd72d42accb1732cc16a72816c3f9ca4f8e89370fd274d707f3dcc318ec986583dc3dc8532cb513e1f210e878f72ec16a718718fe2e65d87c93a1acbf10f17e1ca4f8509ee6182d5832cd2f)
(k 9 19 0x508bf156464292598978635495b4ba99e1851bc2c97e859c630a748f738261c1c6d1ae23463dd210e90b217e16638ccf196d182ae678658e342da363468c9b394b5032d0f13e15b13e59a3213623c973943953712115b3940fe74ace1ca7c97e0f20af0b51e5213a4608ba8b53347e8c28a49892ea59cb51cd5c4624c68b995b5d421687afe21ec29672e2aa8ab9831375d45556307932c5d55b167346bda3272b6233a28463573326326b18d1af67b823d5b15b71c5fd6361cc30659ee3165cce30bd97333a2f6749961969c89c8c3a42242ba8c71fa186186c18975145cd8d2f61c63dd695fc2e63a555142644b497b4bc1827197b1caab97e15b23c5a4ba8e53224e4659ae04846b2ce5799607932cb33a425c35cbb0e532c4e4b338d0f07cb320e366472ba255c305691fa13a1c259aea8c8b898502cdab5157f3621d23dc244e31855fd8d2d24e45b4a297164c0b31ec35d832da718c29ee17b5c4e95d42fe2fe659ee1833265ece95d52112f2aa25eb88718d71962fe32ce95d46c44897f634c99ca1caab96a8b87b8d885fb3272872863956488858a29565a85a9824841b538c7b96a214a2ad20bf3dc2ac6188f0b569daf0e160c3042adaf04796ac19c61ee14539460a32182b4b320712d438cc11eeb6aea15e394558489b12da16633c638b3ada60d752d426c0d65a8af214638f75a45fa5e04b9ca8c859a1e2fc31c8b96a1827c85ed632d239426cc138d57344664664790e30f2508c69220f75d43a46c4e3614b5155097af6c28c18ab97b16ab98b1b464dcb3aea1735d4b197b316c69ca2920d75d459989394fd1991a25ec7b8f95a541))
(k 9 15 0xb98c383cd9919968c3344a9c1635730c5a8a3056755438caa97355c0b52d2d1ab604796ad1aae07296ad1aaa21e16ab485aaaa484d112161c30a4dc6c49baae5a843da3644394688634e52d5550749555d4b98aaacec3838cd12aeb4a1616a2ce3623455705aaaeb4a322d259caaa6e79b121634643365a82bcb559cb9aaa072ae6aa9634bc59c5cd2f2c66182d4a1aaa5b45b5672b658ccf0a2b36aa96959cc985fd4562cbd897ae624216ac3866d695cc8c8fb50c4654909d15546c5b5730e530c908908b9a1e74ab68bae216745c0728cd33d9b5ccbd8bd8bd9730bd9cacd99ebaaae2da0fa66472aea1ca7eac60cd1fa3956318531a64ccc83957361c5d5630ba9cab3aaa32e2ea66472ae62eab18b9ace0bf5d45d5991fa3bd7b55d2f066b321c6688b3a5e45d695041869b9872823ec878c487d879a322328bb0232acc92106557f4dd8d0379862fe8b85f9f622e4e497a1ea294159c0f89c76c43bda308b9a2b6845db11863edc5515675a45fc7781695fc9f19b3bcc34645f8618d1af642c5da1e33e3bc879916545d459cbaa6e644604baa325cc345692d433eb485d8b317e87a2e0ce9f2ba82d4e35a54155c06f43cd718e16a5f8d391b0bf232e7864cfb0e52fd9f15e5fc13a22cc985999a8c84e97e7798618638c38cb497e1ca3021465f9d238d0f11b17573c5cd0f3ed1756d83))
(br 125
(k 8 14 0x4e93e2fc77ab65bc56d650b2a92b3822c878ab394b48c10c293e7e93905593a304598c764c08793ac295b39405b13a6b9ca27d931ee61abe2f63229f8a28275455d4608b89faad8adade18343ca48a28c6a9260cbf59c13a7e8344e51b927c65865b263dd99275751823266453957caa89c9830852cc7e8c15a5170b2a8a30a304b4aaa0a159d491912e613e2ad9309d1ca598504e513a5d5850f75a42747e9693055f4bc2ce7e96f2d21493f4c131a57d3b)
(k 9 17 0x644b28a115f4644e55507930a59cc29711e5370baa6ec885d4bf2beb48a28afa420792fcb899aaa8c8b325ed5718557cb3877ad25550f15f1835143262f6c2abe56cb39ca3341c4c14645a4aaa721754dc5d4c2abe5c456d690af9ee24274aaa2b6b6b0e2921393dc72abe09d554a487babe5a4bf09f0bf0b357c5d5570bf59ce50b8aea77a322ce306395572be87b4661826ead81f2ba96d43d570af0cd332a289118228a4e939242aa88ca9261b2a1c62ca5c54509797f1e438cad8e5644614baace2f64e4718f72844e4ba8f72feb4abe0cd17532d5f15f5b457d652ce2eaadae62d2ab8c58b9871aceb894316f66c3dcb38428cd38d650b9ae22b67499b0f7594bf074aea1c66095b57d551711672ae56d650c29966455f0b89652eaad9573e42cc6655b2da2b6b88af971554e905a5452eab38668c89ca176598b49821873958557c5d45d4e555c5d45d4b2b325c4b4ab671a1e1b10e56655b2aa55c664664791450a18f2cc9ca1930bf3947913230a309fa18b55ca4982b285d47099a2fe5d5451fa2e261c6649d3955f16516657c2cd835a51945c2d2798778af8ccaae72856c6089710b10b3055f38c30cef5a50f090abe5a4ab0ef0ef1ca1eeaf8a25f84e8274429ee5f87b84e9566084e8afa8a488304e313a878308710fa4baaa10f36222eabaea16510a3089d51455caa88baca57c316ab8b297b156c98b3b0a1862fd5b395990f35a45a4316b4aae3065ec66565156ba85d4e557cc1464d1199038c791d2b8857d99255931f2047b3230ac68b3087b0ac998957c5ccd78afaceba85584bca1b3e57d7512243c61458af6b285ed650d11af6ec6ecf95d5573940bdabeba8baaae72832662d5f2ae728f76649d14913b1732caddaae57c07935cc310f2cc1e4cb1652ac594a49c22ae3165b455abe71b267e82559919957cb88f905d4cc92aab95f0e35c4fd5a541))))))
(br 199
(br 55
(br 159
(k 6 9 0x2c6057ae639daf2cc15d2d273966bf85157f2bac19635a445c73ae618b23d5f2327181c6b095d5ccaf9633ec60d37)
(br 124
(k 8 15 0x15f0b31570c5abe8b9ae8788b8d35a455d370b2a8634418d35c688c75fcababe4eabe5985992e2be4d8a10f3176688bd98e2bc50c345672acb9a8a8c8a1b0e0449766b96710b15762cb496617342c62d6917f2ac62cf34dc5cc2cd69136698858c719e15e6f5372855d04783db4eaf8b2a864bcfb0910c5aae69d5f15633c2c2ae8599732ce35d750d350c9784895666835cbd15a14323c4d8d72ec59870859ac255c5d543156678a1922728708915a541)
(br 180
(k 8 14 0x16f0e318b39c72ccf58c1ee6ba3625eb3842d7310b5ec42c8d8699e6b3aba07da5e3cdbd33e6242f4e10f31c2aeace0e116a3dd673358b0334b31ae7985a85a99a97ae60c139d7b085afe2164bc2ccf33447dac6aa8b39131754dc3c4d70c7073b06598574f335c35c34cba966858ea1371668599b0d70b50cf22c609ce34d8b0d13c48f11b3bd570d110b2e60f325c678708f316a1566895d2cd8b236b3a8a26e2161c6305170e368caeafe3dc3dc2ecd70d7af671b4e3ed5f)
(br 194
(k 7 13 0x1731732cc77a5e5fd550c5a325cc788b98609c63858b28a598a28e112268aaa11b5bcc0b2a1c2c38979f625ea0ace18b18b216d8838575505675740d72e67384899e216bf85a86baba7992f5547dac62e62babf9631730c1aea5757f17f58d0b0aeae644cbfb3613e7d87db4e62d5f)
(k 9 15 0x50c5757339c7d937038cb518eb2a321763169baae2ae788908b1aba16a0f626c55a4231c7d058d95484638d22426685daae25e2864bcab245551a30bd9c68b871aba3dc7d9a757c5ccb19672c21731f6b1b9a1cd4dd570b89732fe5b5cd1f6af838d5f2ae1f6ae9421a257ca19e2302176ab8b6abe8c82ac7d2ba2fe61c48539163574abb2a332574979222ba2ec718f73355514121e5fd7b2ba2f6d581ed6338c1ecbb39c3bc7195625e2eaa08d895725eb09451575758305d5552bab98dc9192aa156a0ace31646c5fd8355d170a1aaa0bb59cb1a325cc5555d26e7983d85fd612ea574abb062ad5f09bb0615559cae8b3a6ec589baf62aa2aab3ae611e31a5d4bd8bd9a2bf85758b55d5f42cb36848c8ef232c591e2c659aae1c6b1a3666cc5a822c6aa88db0e0d6226b18b35ec1ee8dae61752ba635bb10b58d672ae63462d7b1672bc555870e51ce38d7545c28a508ad0ab61c598465752aa4796a16a788788ab967464175304e3554d118d0abaea58dc91650fd5d472b323c54150c2ecbd95717b2aea095d57c68cc5823623da338c5986b9552822cd8b1752368985d51b5cd6315715515766c55d19282c582aaf9b765057359c3225d8b1ae632261cf11674645d468d631392eab9aaa0ef332668fd1e2a0a863162262e6bd98b69cababed0811e285752da6b8b334617523cd78b30d3aea3cc2d51b2aec58ba9a744d630b191b35d6f15711937632a798ca90f232ab94162d670ef16662c89af60f1344594345574641c668aaa2c64641c668aaaca81ce47aae554bda2e1710e55d4790e56643f4729632ac78a822aa1165559b1412aa5596761d436f4cf)))))
(br 160
(k 7 13 0xe30fa6881725aa2e1721e45b49d39c55aba0e32844a9fa172728af9e22aeb1a5e788f72447e8c68f29d51aeb68739665a86887e8ba9e23eb7a2be173634b50953f42f468aea7085a859cb53dcb95a42ea754f11c21175d44e8fd13b3c416d57cf127cb304ba1e27ce564c316b787095d0ba92e72ace2ba63464cc18c192eba89157c306afad2c282cc4f8ad1767285983851757457491274f9)
(br 125
(k 7 15 0x13e5a4911c21961964f88f0f935d6d0342b98d0ad22d25cd8b5743d9ae32c7191eb68bd35d4317364c5cd8b2d2b0a7e0b52863face1825a55508f0c191e306599c227e384cb0e164c4e423d3f1f25a56d57d1707b0aeac647858c7b34e34eb483d982af82d47b4fc27eb09460c6ae65bcb1a7ea19ce2d25cc4fc4b8c150cb385ccb305dace4b84b84893e60aaa978ae95519357d3b)
(br 139
(k 9 13 0x19350c7c9692de286b984d95d2c29f88c86bd0f16d465571575545fd6905da86464b4a7e065ac29fae6db8384caae631abf8aa8b39835a4bda8a0c1555430c12d24fca197b58459c6549fae6ae8aa8b3b366448c8b39135a55768460c1aeaeae62bab788c97359c16633d7328a5bcbdaaa04baf6d797f16644cb3aae30e55c3045147099eaa8b09555cc332588ad09d1fa598b896a19e60a3219e69a86ba85cccf0a1a7e4b81a65984bb0a5a87b8e559c7192e13a5995612e6085e8d30e32accf5545942cc23ccf55cb785d5432d2b982e65a8fd5845fd694fce70b297b302a182cc7191e12e67aae0b133c6bace0cf50cb39568c859859d5733c166ab92e1c6558c28244e533c599962e6156b390e1166ba1ec58b386b89f9c631c38cc5966478182559c621631cb305a9666bb260bb38c4d860ce32cd570c590f2cc7b84b8ba8c6a8a598c138c136b698e3162d46381ed0f2ec4789b35d7f08f17527e4b8bf96764c384b30d31673dd6932d5f)
(br 104
(k 8 13 0x14626e4e86b8cf3042be3f84d98e23c4393f08f11628c4883e88d10e11e48abe6796a2161c62d4cf0cf2cc2d48743c04796d2d4e30554e359caf943244cf0b33cc12a6787f10f244479ca0fa2348c83ead2224554cf3bcab023cb533c08f2d4cf2ac1de35ca199e518aa83eabe21c478755d4b51854e411e5a89b10a0ea4e9ca0490fa5aad2598b483f96a9f851830eb091a2d24495615628c8b304e705a43e88739c1167391a59859864d5728cc1059aaa09b554c12be558afa7e0d221c2cc57caa9572da5a8fa32a4a8a188d9562d49133cf1)
(k 9 16 0x1f25d8cf17a2c426cc105cc8d39c2353708d43cb30b30f943c26c599a632c244cf0b32ac58848982508c58699ee31644ce710f1ce6b8508bd09b3045889115c35c7babe0fd39ce15a42ecb48cf0e50a2a725087093a5984897a12260aaa18d2c26785998e5a43bcc11e60b32ac604b291a0f330555142216b4a6e2be1c667857c8b15f305690792aa1826fd696845a417cc113e1826794226e5fd3f39c1e4aa8e31ca15f39d690c73e50f1f417351571068555484c11a114562cb1b0a15559c245631751554854312158438c65aae67835cf11ce1725990a5a4d710e27c47b1a25e4b8ba838c8550ccf0e119e6556113b2164bc9b555871614fc2e6b3848aaa1551645cc792cc608b0a7e0b314623c13e5c99e25e4b8479221664daaac3867aaed885ec8f32659d5f15f18b4dcb18af83d8479e663823c7b39c4fad20f30874bc1c285abe638af85d50b39c5691e10e2be73a1e1764ec8d93e5984fa7e03dc9b34c9f18e2aa1e6b88bd1ca598e330421c62c2f5672445985995a0bd21c3c4798af8bd1f4b308b244709420b39425997219b3c48c8b350c1e2a18af99b30e5a56723c50cb098b07b57d131552c207d5556716d2c25d55f08cace23d5738ccf68c10b4dc42d0f0b996d2cca2abed09851671af2ce15738c72b165d50f1a12ce5d58715735eaf99e085abe5d5b11672e658c55c5d56325da10b38d74e4b89610916242e4284e15d4cf04297226cca857ce3244c15545cc9b95f4fc30646d572e62aa3dc738ae19eb386089f27e33c55c4fd7f39c3ccb09eec58738f757d69574b5))))))
(br 175
(k 9 17 0x2d4b335c38c85ace1667d82ed7544c664cf870838c7496a8b8c30c73ed7556c44c5d467b4660d6318330e183584fd18716d634316b68c59c2aeb1202cd1760d6730e9c8cd845c599216bc8987db46c18c19a342c0e32d470b461c27d8c18e10e13125a83c921645170a28e16c42d5a330c71c90b0eadaea47868cc3ab61763d9630a08ad91e598d787b38c2ecbf5ec5742d56162c11e26c7db160912fc319761661f62cc3189b91e5daf616a0c67dab61ae56c7b27c3dc5d84e42ed752c6e5ae61f6d587d8bf03d9ee2ed130f74dd7b0615a3332789871753845d4e956cc369c16966c59a1e284224bf42c3a4bb085b46bd8858b356c58c2fd0b61cc314510b394718304c31452ccf1169384d10335d115b514c5b621ab30cbd98b68c9f0514bf3443041e2488cd1c2d898730c344e32ac3042fda32d219a2ea709661c655885b0e0f64f86ac859662e2b48245b156c2cce105e8d6608e930cb509718231c0791c2334609c6479132ec05535662cb512e334e309718e62ce12cc274274c70b3304264bb09d46431a2e6ba8baab63d9690e3304b535c27442c8b17619a718ad8b33a4122718cd304274e52fd175fc182c1861af6019abd99b27cbf3e46b8c12ec1ac5cc1d25db06e59660bd966b999e2f62da3849b8a11360c12d4d75cc31c664d75fd0b0b302cce51d2c197e42c1c26bcb309f1d25f9763322162cd5d35c166504ae9ae2fccf62d570182b9b062ac3a50b1691f23597e1a223c4d85d86b2fcfb07c9762fc23c5085a93616a5f982187304af38c638b48bf1f61f6609860c71cb38d830c69753325b50b5cc5cc45c5782bc6b2e6879c6c585a8bf5ec2e68585a9c23a4c31831825ccfb2cd2f)
(br 160
(k 8 13 0x66a861bb316c18bb55c0912ac8959c9b8448b519ab18b48ba897ad2b394309155c43d6325cbb37ebd8bf39cc18668e73bc5ed0f0ab9e61dec193e1de5586bd830f359c60d5730c55c62d6745c634524fd08d868af659cb519aba84a8a11a21c65b4b55a41f4669ca979662ea0bb5d5572c62c255c79aba25eb49f219f5d4c39550669955cc35c2e64897ecd8b99431debdaae18b0e35eca18ab66c66cc597b45d670559670d717e35e50a361c64785faae1aea1b3617346da758ccf)
(br 184
(k 8 12 0xfd27e2f65a85aa9214560c5fd8b2d28b8c32168d8b987d98b5a52f286585671a31871991f58b32a316668bf91b336a289097511730eb488ba8aa18ca897ad2b9aaa11b1af5a47d93731661d3f57443c5a8b98d71f6585a72ea2ba8d87d8bb0b533c654f350c97ac62861fa575a72fe0974fc73cd3aba46c2d2c18b9b36bfa2e1553a49085a5a728613abf9ce4f83459b19b5748b99e0fd0a33bcd78302d7a32645cf60c67d1b2fe618e782d4a307895573cc891e14661aea39eb08cd9912aa5a4cf9735fc554b985f8f15a51b42d5b)
(br 193
(k 9 18 0x5750f1de5fc97ace25e46cbf85fda316a1864b825d673442fd1755c43c3bd6757435c186558a116a2bc2d4e359c7d9372c63dad223225ec38bfac616ab08b9877ad2ae817b3bcc3604b091732a0ef17e2859b2e61766baea1a21de619175a43bd5d55cc11b103ecef15d43dbb11930ee7870887a8a9c8b4ac22327989bafeb38c395d186b18879494bc5fcb992f21e2d21ce5f873a1e1ce9795d62c2d243cae9ce30c7792f6ec59c39d7f10f186b993725e85830c85a6ebdaae598a29872d21de17eb985f9872d273aba58d3f1872ea55c2fcab8b509d28c5db3e2bc2c6346bab4ed785f84e84e8ab999224bf3c4274bdb4e73c4655730e5a42424e9e25984e9467789b8bf2bcc307db3e574c387084e9f619967cf1089182779864f8baa7e2ae878654a29a22d2464c35fc35c38cb4afe18938d191f61d25a4bf1752d22fe879a730e34e5fdaf02ed756bc5a57f1a72fd3f39d170cd08f304638738bf1bb15d55c4798743c5cd7f2cc39e5f94626e2fc2fe598a13c4c317f06b8f621945186578d6921089574b510f15e31c6ec57957139332bf9ce34c5f839cb51a27885f97f30c9d42d5b)
(k 9 18 0x55cb98baac230e316bf94309c83e8cd664b31393057355455443c789a217e61ac60ef0992fc5aaae07196ad18c31751861c65ab62ad868ce7ab6c382855b2ae19aaaaba2aa1b35ecc58bd9a2ab8b48ccaeaad82aac5aae366bdaba19f0cfaea664a356cc397b2fe4fca1826cb69a25755766ce70b51371b1465672ea11955d6d0c317f2425aad25845d466aaa574f30cf33617ebd97f15d2aeaa97f2f65a5b30ebb16dd8ab98b66c5ecfb0cd1f65a51b59c43c33d575cc2d2b98bfb169f8c696917f55c55d752da336b385ec59ad2b0a860c095d0aaaba1812fda35d5af2ce61c73d3f1815fd9b11969c2f635eab90f0cd37ad88878b5305750b5166464fd1190cd555992420b55d58172c2fee5887a42b4ab68b8ae8cd8574b54dc62d5510f5cc5ecc59555a5671694fc1ce6b859d8b66c575372fe26ebd8bf90f5cd571750e13ca334b68912fe322c296a16a30cc095d30e5082ba479822bc5f8c316ab48488b50af0b55fce15555b42d89)))))))))))))
(br 114
(br 103
(br 176
(br 135
(k 8 13 0x574b797b2cd7b59cb9b426049116f0b360547059973244604d72dc326a398f0996047d15b0b9932d2ab2d68588a957cb995b31663cad0d28fa6083161f4a75cc5f96e31633a63c7d1410f2599960ca2be30e57d5b2765b8c135c5ec65acee28282bd922a0b4ac59732dc2ddb1173316c7862cc995b2dcc7aea16ec38c988bab6c08b988bab6acaca3022c66b86bab62765f8604990b98e36045f9520b3604b54bc316a099a3621c61c6b19731732c6c593b6bc605932b6568ad86b9676041f466b6235235ec096768c33456d812c62f6b38d2ab2c398235216a117174c160456d5932d7d)
(k 9 17 0x59c5996e143264604ad1b43228596511705b99362d6b46c1ecb5a86488d896b0b2b62265871732ce286c396b67c216c3827cad45cb5b1abe82fcb9830d7d59d172baab8b296b0b32f42b2a1b5a30c62c0e28b98f276a195b0911c2d79675f4b50c7ae616ab797b2ba4895902dd6f2f65ccb5385ad0ac96a33416e5a8a93857d022ebd922d69590a95f42d4e119a558b588b95936663c34d6b6945ecde8b519a1562d4e16c56503428b96a17b3465a9061a6b59871a10e33046585a96eae92233445c12269b4661d590b50fa244972f417a5a89d96b1592fa62cb58c597a979652442d65e99a5faaa31e2d41968986bb2656cb398625e34ac590b326c385a85a97b68432d9321634da3032cbe97a0cb2f5a92d4e28ab1a6b5abe0afaf656cc3050cb534c8585a8adab25eb0e16a688709a93025cd5d01a963d7b15656a86070afa56ab62861faad9ae31656cbf45ce700bd0aa24b525a9020b31f41f4a73843627092a344049b26708f91c44095a17d1fa23c2b449384de96205e8aad49b12642c437a4c8fa14e2fa2fa2dd652d4e11e43e45ac9935a17531e6b5930ad5f46c4c682b57d5d5af0b73e4595bd384a9070aca0792acb10bf2041e4b295a0f22fc2dcab2a4cd02dc2d4b597a19a62ca1afac6825cbd1a9594286708d7316beb6216e32c31ebda865f5a564c51c5a81ecb521615a1d5264b546d8f11b09918d46cb50972b57d0fd2fa2f442c5aaca5b82b44bda55f4dc8574c6b1e5ccb7b5a16763cbeb1257c63d6517351c754b296e558e288d93b5f4bf6bc2ce5acb195210a4c8b52fa3342cc2d6c58b5ae63162cd7b46c0411ac970712fccb2f5a124541))
(br 88
(br 161
(k 7 12 0xbb15626468845c5b859491264d35cc39cb518d0489a64c84cad61a65aafa156332b997b17b0b558c5a8d758d8f5c42ad471650912657d17b0b55f5571af0970a52d58f1af1732acbdaca51c11e6346bb1e33411638c9710652aaeba96b0cdb1e2ad6750466c4c8b2957165245411592d4f1)
(br 179
(k 7 11 0x48c5f8f11171863c425ce12caa085954143c5ad7d2b5570b51891752caa08f12faab96e08594e4b8504e32d45f8539593c414e7884c83594a5a8cd8ad5050f043ca71e519a295415ec5a8bdb0abea5e2b25ac48d652ea186af8538a508363c64cabab22fc5ad230bf57cb517b326574c796b0e105db5e5287098f1232be52b622caccaea2620d2528faa466f5891bd14ab8a827e85a8698d796a16a558b59e22b2be97b48d39)
(br 107
(k 7 10 0x2f423c2d46249120cbea462c65f8f12d4a38b548d5b05a932b985aabe2bebe82f5235ac56cf14e4316594b9a825ac2d44caba1ce9caae11e09130c245873c45ac56c624bb48cb5059a46b985cd2325c3c42e6c4857589244b50f107b2d44caea047ac6ba89925d41058cbe8fe478b72fd1b)
(k 9 18 0x1a23f523052a362acab858cafb5e1752f657d412ae5296a1476bcaf9573c4ad9c61a522ead8adac62b62f655cada36d1891b2e1e255d6b2fc48c3c455ad61af55d4117d08b39d5b3bc17b2d4738afac6979392d68987392315f56caf96525e16e5f447aae1fab5b4a25e08b48cfd2d6b18478ae9fa2ba3049125e55c5944796e7586885e9162d6c084786f05922c9121c21d4505a8832dc7e89d8d62fa4794a5f83024a96e1067e8c09322fa31eae9650a535eab8d62822fa4588d96a14a56d172fc5f431e8d85aa5e175294c78d7afa2fd570a557d4114130e7891e7182952f08f132be8608d35ac8da2616f1415cd2f0b711b5f4c7ac60fd16e1ad0f1652eaa08d9ae631e23d7d55c63c8785ba82ae8be8a287cabab98aea82b594ec586195f0a3b024c83f587564214d1159302b588d8fd272ae816ec3a1e48c61cc311b1fa2455d2d6b28878bf29446c7e8478a71fac38ac8c3302156236919224c85644bca56649c9a2246b5b220c09395acd316b1229190f5f423661831e45ad69c82955b045abeb59fa21eab84588f1bc55c1a6b59224c86987e922c382c65652f2ae8796b29c5cc9190f57479091ac62ca58d2f1735ac132b1810a23d632945ac912fc574d316b2e65594746c1a67182958b2d65f97355d4105b89955c63462d6b0b1aea51cb295750461a367896617355cac95b0c4ab651cac95730c2e65b98f17b594a38bdab2236ada2e0fd0b53055923656d8705cd596945a8acaae15b43c9196e2ea31656d2346d5d18d0b746c2b65995d48c29cb55ac2ea1735d463ce346c2ea52a5eb18b1aca0a93325945d57b2945ed8f55c55d4703caba2ba4888d9de5cd6b50531))))
(br 198
(br 161
(k 7 12 0xcdafa1195ec61cf12fa31e66d67564a08624d7aeac795946427cc4afa336332be8be99b5ec25c5a8d363d410baa8278845d7d1a22d4e755c1a666d595ac0b35f5750504a55d42f632d755f58f17d366b78be8c9b1e66d731bd5ad5512f1e20a50a55d41acb563c2ea2b5af0a51c25aafaa08d998f2b2047b1ea092f29450456afa5acab1a639d63)
(br 141
(k 9 16 0x1131a3171282c5aba059a825645058b4ed7b2e61890c49566cc64d9b295732b24ec5cd7d1895ed5502324f869c91504bf0d72d58b119069d4162cbf68c3344cae62fa2d434616ac59730992ad412941ae5a8b31a62fc2f6989e226465c13ec59163888516e5f8599de17e6b9225eaaa0ad34c334bf15d2ac5a97d44c44c215551e22aa4cab2b58b9997053a5e30cbf1732265586c55516b13b1325e923244be9732d435c32c48b160d097d24431e4894ad79c614a5585e870afa21617563cab33616635d23295731970cb5cc2d435e5295a7182f49935c971490910b59a1244be82fac5922524a51c5b11fa14a2f5752fd4102aa599225e829cbd05997a489323341f4488992b25a829cbd21416aa098f19a5f5753c5630a7053b362eac7b5e17535e1c62dd7b2fa35e5ccbe922a092e35e262b98aa9732b22e8488c4899554a5071b5e5cd7d2d45645ed551555ac294b7852aea5ad410d8b5ebe82945053166cb5ae61632fa14ab996b1732d65f5a15045ac2d6b9b425f41b589554912fc244668b535e2ea2eaa085fad65e8cd85eb42b985a8cd1af2e64cafa788ba88516b2e6262a095a2d427c779731c61325997a0e15cd7d34d57)
(br 126
(k 7 14 0x1172f6ba973504b58644a9265570b99c2ae870abe564504575230349492b4aca3248b8a2d423262469c132b3b025aaba13232e4bc46491b2648ab2d68c88ac9572d41226bcb557c43cbf05aab2918332c5aea16a0912d4e30cb2ac1225a9ae1525fac635e5ecb198f2e2326a4ae60b8b16b1ad60b56bc5ccb31ae2fd5f504a5)
(br 151
(k 8 15 0xb3abe2f62f6be88797d5cccb08794a5f4990a914e173264598204a52fa65a1e39c2ce658ad2fc312aa8cb6844982448f2945babe0cb295571892622dc55cd7b42b3814aa4b5e189244a2abe28aaa9635f4ac96ad1831266d672de58d5506a49938c89abe5f4764e28b3b3aacb0e3162e62fab38e755c62c5f4624cb336b9aaa2f6aca2e16709932c8996a2e611e898658989932f5670b3afa3622a4bd29c10a5e817a3885b90a8b9222a4bf554554ab0bd17d16a2f4cb3c56b02fc32d9b17b5f58b55c1b15c58b05598b295751930ad6bd7d58c3162dcbe996b7868d630bf0cb7158b57c16a2f4b70658ef166558e30e316e5a8aa97e528aaafab98b98b55ad41)
(k 9 15 0x2fa2d6c88e717e0b98bf45c66d675f50f05db1222ebe93b31e1de62c1667099359d6b46423c385af070b5e598122be93162c7192663c62d6b04b92252a820a09176bc5fafa59c7196a0b1a16d78a08ba8bf69c1913e4bf5acaf8b590b22ebeb160c4a82858c5829d1742d7d06998b10b2d4a716635d6b0e31aeafae63166bc625730c78c9b125ed0b17b0bd2d56b5542f6b5afab396e2ce2beb788b843ca566c50448b4212216a52abeb986c4a0ae6b185cc6cd556242945fa8263c68cc5abebd82826bae6554cb88bace22ec5afa2fa2942958916717a16a2a57d1552be91825c54aaa2d4a530c1e2c785a82d50b554a5344554be97b19f5ccb78c48b9afaaba2e0c7a6258c2a5232f4be84b89187125d0f17e2d4558850ab16a2fca958c21e2fd5731ebd94a14aafa82ba8141244a50488d21328589f2f45f4575412b4504ad14a1ac2e922132578aa952141294852ad2303125992227cbd1562aa548504b315f2acad46424458ca90a0a62568548b729429461ace5f85686248915f244bd081189116548911745d42e94a0890ba5e85e8ca4c96a0991815f47d0cd90b2a45f491174174b515f2ce316b19552b24c4bd0d49592625e8a9214f15accb)))))
(br 209
(br 161
(k 8 13 0xc897516f33637852b121635c4b38aa971312264b5052b1e2c6be97a294be99b2ce0bd63d6325cb5aeaa08489173360ad122bead61221662b57d2d455cb196b504d30c498955cad95a1671c59b0ad95ab59062ea59c1ed6f2d6312ab95929c1322942949f20c5d49732c55cac96b056b7ab38b899b2d6538b58b5b3665b1e0bdae2aa88d9895d46049dab65644ec56ace2de5ecba8c4b02b59668c81bd4117531e604b896b065922be9521a25b8a094e13217a5f47d2d4f103855b2ae5685ec991a23f45a9663ace7)
(br 126
(k 9 15 0x29c7d1631912ce4c95f1195aca92ae56d812c6614b895d07d2aeba897ace1915655f2d43025d519175302c88baa8223223239d751a13326747916b2ae57d91282548a28ad2fc102988e112260462438575164b5115dd282c79de12eb389194123cad0a915a30c9f43c0ba5492e6588c871a8211e514a92640bdace54a3243ca7091919282548549c25982a4692fc644950ce85adf56255d152644ac9852442b2265190b5b125d5a5305c515b15f2b659caea1e0a932c598ad48c3045497e2b651c30d5f2b21322ccb395f0b72cec5aba8c81a5232f610226571504122b38d3ab22ceaf96ad68598858c32be17556d6b0b31063bd590c359c2444796a918bf0c311756c625572be59c57c57d672b655cb543c59cc58b585acb356cac85f8b359c30e59abe6185998b27d191630deac6da8342cd98f55c32c63cb517eb185fad62ce10b38daf57d750a495f5d5990c596b5d45d5636441e55d47954959c2cc5d5a555d89504a5)
(br 141
(k 9 15 0x23ce3294b897d58c5d5570e3574d78b30a55ed572e25ccb78ab81a55d2cd6b066d75294b58335755f5632fc5ec5f42b4bd91e5297d38c294a718b2fd631af1af63c5d57b0bd57557014aba9c698ae64b82dd4131e2f6be8be96a2faad8245af196186ada8e2b65cd6b09882cd6b0e363c7d1863357555c3441f4c11732645aab2788618baaba1de29c89ad631e28eae95b6bc56cbdb0e5cc792ae2b25a86f2760deb58342ab8b75acbf2cc5742ae5fad6312adb168c8166b5828248b165f8b55745ad7318b5bca38be88502d47115a264b317d32c2f65997e6182cc6bc8f5f4b8a160910d12ccbf16ac4ab60cb1de2fd9f0c35ec5aab29185bd4709116a0b72445aabab584890b0915ac5f4b508f30d5b0a0aea366b998f0cd16e342a09735ad5734c1a233a644c28d896b2e6c49221754c4a288507f1bd55c1a6b5a8a2445d2a5dd05056f2e658c6c5713125485489931248857491305ad02b6698bf514a91993057d1750e214e4085f89f22411e369822f648cb58788fe2f6669522b24c85cd8904f97e23c34cb35acbe8d09593123123044cafacc8598bf574912f43a211ec48479325d4989592f45145e83e8ba244be8c115d262c48479323796a2ea2ea5f56319b5cc2cc1c46094e2ea1af5d4d8afa10b25d890e366c38d8723cb504fb3a14e5a813277a8229c618de2f65d49746416a598bd9de12265a4627645c22eb99632de5ac1cc4796a19653a5e17d45c5a93e08f19611e59aea3324ec2ccb71c45d4855041635f47130cbf29555)
(br 151
(k 8 14 0xbd14a2e65d4528c48719672948f18908f5d4bd0ac8b32f499554be838cba96723c2b24c966af858c685752fab38c5ac655ccb1dea0859ccb2261962d4a7554971590c4aae5bcbaad616aaf85d4c396f554b1afa2ea5ed412fc5ecb98b3ad65645cc2a44b8a759c25cb996e122be996173099244b709129c1f4b538cf10ad0b52cc778bf39c2e616666d8b5d45cd81053a625f44ecb317d62d631475c428e5f5635bc5f4e3abe2c62be366abb165bc2dd731731572beba8a3ade2beb18a2afa65aaa3362eaaf885ae21a1294cb3021552945ab121a1504afaf60c32cc53814e4c88b282529962d57d59d0f)
(k 9 15 0xbd08b1068c8f13bc2aa5ecb3a32538b38ae93e3e4bf16a02958943c30cc48b548c0a52f55563c0bd63cbda623842168799f2f652a820c321e11652a462d4bdafab38aa8a0825d0b294be8c30beacecda1e2d459c43d0b5ed630a52322d4aa878ae221e2d52317b5f55b10b0b398621ea08a097e23c5a94a1322d5a904b95270abe09148c62c244b304c88b244bd08592210b244bd1d69190612213213e3e84f98659cc2b62b389933ac092213e57d7b2f42f459d452a41f45e94e788be8528a923cb38aa96709f22c245172f42946194e5f856883085152758af95d056aba919223c420cafaf615a2aa574912c65ecbf5045aad6658c7aea5ad752cc5d58b0b598f5d59d0bab12cca322ea5a85ecc796b5d4da8bd96b6f54115f19d5ac5ecb5a82048af659d192d6c48ba98963c5aaba17656c66cafaf65ad9118914a2b6b5887a8e63d81093276294b58c48b5ace2b845cbf05f922605190bd504690e316629c5a8504e31665e8f616f2d65cd5d2f6644174334bd5d4f92dc0afaba5d459d81464788ba1062f65390f12e39c7897a0ba5f8b50c318943c4f83497e2d4a530416e624bf18b2d630c5d42442fca5624342b5b362e65bd47041ad6c7aaa1861de5cd892cd190b3848ad6c49912ba31e5ed755042fd5f1471732cec495f053b12c781e43e94e31e6256766d0f32d57)))))
(br 220
(br 66
(k 8 12 0x594ac91b02e9521652fca51a50aaa5e2caabb6261c91344b315a19654891157122788ab1a61525f82a4d31e2538294bf0b29e2489a2b58878b798756448d6b12321eb385ccc595b43c73832e65967565235941752fc7f12f43c46c9105f922122548cd0bf31e52aaeaaa2e0cc8b7b4a3f58b2d6b2832674565262335995cc37a2aad8ace14ab996b6245bcb2b220bd5bca391b2d6c283482aeb38d2548cd0cd2f45cc55d1b2ce21e2e6a38ab32ca506d0fe3ad435d541)
(br 55
(k 9 12 0xb534c4ec5058b2d66b8b396616b62cbf04894e20c2ccd11ae2fd7313b17d5accda825ac988b5966b98b98595412d659b1611762cb19731175acbf1733bcad0d711e16a244a71661226880ba6891e1d6538b32a40d2c48b5a825285d5671575043168b8c5a824ed651675acb195aa181745396a2ca42ca517a2162ac918fa28a55c5ad5f2b45942f55516b58cab95f15711705d5acb559c8f4e41c25a8488891a21021e44896a14e16a47a86554ab96b624a50d430eb1852ae6316b5a722d61e44896a45c62d6b5942d47b05ccd155cb28c5ad6c48ba0d222e344538ba1192cc478a71af3162d65d5411415ccbf29428abe8a5091226b296a0e32942fcb516629cbd1c45ccb1858cabaea6154118b30a5f4baad656a36173614b386196b6042043caea14159cb58b59de28ab99435942046043ea320fa3c83e9655041ac1ad6719450cb98c4ace2ca8b8ba548114385650ba16eb5ae619b594c49571650bab5ace0e7604175752caa196a1235ac2be618b2ad62d6cd891a162d655d8916b312a0ace0a742cb58b5b1214e2fc42d0f30c11638d755057316b19150543294fd)
(br 44
(k 9 13 0x384c097d0d12445542a575334504b597a1022be5acbd15f2d62e8d8ace1c2ba96a2d629c68844d6b2be17aad8ac8e159cb50b3ad616a538eb295390b59524e43165f4b5ace4e4b514aab8294759562ce4e4b550c29c174b50a73442d4e305d1522f45a97e1932d5670bd175594c4885a165a94a16aad9c60a562cbf45c2d44885053b216529a2ab82d45a94eabace15759cb30d2a2e4c58b55cbf0a716755c5fae61a6adad60710f25a82e8bd2442d4b29a21631662e95204fc9120c1c4b56241c541295430c59672ae8b96b062c7d2d4a705d34448c2e8b517a548554b50a7624a54e4b71176047086197a204448d11fc528ce8b2b1217e30eb28aa97a5f4554a4b122aa22c538d1175b10d88bd2a42fca56049118930a2e8e10b2931614bd16506d08f1c5852942cd7d6c45f452a721412942e9650712f5752d42fc688cd05d2d42fc244b50d730c5397a16a2ca30c5d4c4a825f8aa94125ca555d1b0918fa0ba605192820f21745f8ca0e207d2a45d1120e15d47905ad812ca2e9221c2564ba9025a8b994708794e14eb98bf45c5cc2d567167524a19472c6c3861abe0acb264185b2462ce5f859abeb582458b05487964c6bcb9b1e8599b2465acc79c962d7516712318b6f5656646642c657d8f5d4b5b222de5d4b596762541294fd)
(k 9 17 0xb295f07d2c622ccb1e447825c791c420425ccb11eb38b7832abe0caab865ac62462467eace15732c5f871294a90710bf2940e2528b9abe7e8b1a364884799a1021812faab8548715d4cb0aaac655d1b2f459c30a1b4910fa31e624a55541744648794aba8312b398529478aca688246b38c9abe5f4b18af9571572beb3ae66195a14a0d29991bd2b58b5bd650cc95ac8814ac5852ae6ab832d571fab3b126142ca38459c228ca5480cb59d232a47d11b3345e8b995715758c43c63d5762c1c463d5759c31658d4918b63c336c592304bb2666c9196307963d0b59c524598b18b363c38491aceb99fa173156c7a8652aeaa086895716f1555cc122b98bf0e71f5570beb425d42ad8b1432ae3127eb1e12e1fa55a16b395213e12ec4825ca720455c71157032aaec09525e862ca18a0ae65f5572b21af28664d5759432c8dade0879415d4cb0879961965faae282a1ace2ca316b79672e60d61f50f16f2cea085048335c4645954129c5f9fa52a2e1e222c478458ba658b30fd0ba538116438ba5f81666984397ea2834c5d604710f11672fcbd03ad231e2658559fa3e9520789161c2478658fa1e25395240823c389661571c4f11a616e32c831850685675f4c2a8a1850ba7886518b2fd812a4614fd244152ba91b3342fc694913445041065b8174389226583e8b32ce7ea3208b10608b20c910a09fab3996918b38d11550d230ca08e23342cea096e5f94a28e282b18c28cfaeaaf8b39fa1814654505f8d359d572b56b))))
(br 231
(br 55
(k 9 14 0xaaae60c5b1e8c8f10a717a5a973464af9231e216a85ace6b89188cae63c4ef0912fc3bcb58ae97d2d6b98294d10f12fa478b562c0d22958b2e65f885834ca715f23d8b0a72d62d6b9ace0d31164ed8b2fc4ec858c58c8ae6b59665b85a97d282574b58b591921e312b98b59af5f5670ae9170c89f2b5b165f89d9de56aae1232ae5758b0bf57c3ac85ae60b52ec1c6d7a1617d2ca55cb562d631230b38b315aa29a602f48f1162e9ae19f595672d459c7c9732fc555135ad390919de0c3b768c8c4a820bf50461d195ad670b59decd859daf58c35c174bb0e33ac61c35d4142c3aca70d71312dc2d4b319f59d6b08b2fd733f466c6144ed872ae5bdaf0505632ca5a96f1650cd8d75756b0aa9416c5632445554505acbf66ca09890dead6b28d78d996b2fd6f1a15f55762c116b58fd5aca295d5941a6b58f62aec490b1c95043bc58ce308b2fc42ca72445f466c5f563505af5cc30eb185958b5ad1346c15a8b98716b3363365ad650cc8ad594d130e8c86bd9b16b5955519b0b3a2e08f34d6b594b50b29a25acf10d122e738b398b0ad63c63c63d8b5bc37aaab0e2fa63d630fd0cdb1e5d98b2d63ad7550543)
(k 9 16 0xbf17aab87894e2ae52850cbe9652aa56caf96738417ac297d30eac8c58bd15742c5394a5a8788489a62b25a84b8b550455ce705988f2b22fa3d86bd23604b50e755c564d30b53c5390e70e314e2cd0f0a914e7885ccb396650c8996a9793216342c758294b562c344598bf56c2d487859cb19732be5a9c62cc5fa5e0b535cb38758d75cc598bf5ac1736bd0b376322b18c79735ac2ceb58a70691f242d5d0e308b2fd170d112a23c5cc8794e14a2f4bf5058b08585fa2ec596f0bf5ac5ad731175f55b55cb7038652b021492ca5558908b14e3445d1550b32f425c58caa97e5297d1c5b116517aae9220b716f1656c46c4c2b02788778c0966918548605872ba598a734c91264574294244529411c42f4b9b120718d65e9322722bac48bac285653930a22650c48d5b0915cdb115926565070a726c44e5595f4b50f10be8e2264c492e0b65a8a096b5cc16e2d4a70b52ccd305bade3162bac495b5ac56c2947111e2d57d19b5ccbf55d1b18f2be624b58dea821814646bd415940991758105d624604e4aea614362384910fa1c2de8694915640e61c45d60435c174b3265652d4594458a70b750418659a462ca50463d672461aeaf92e1660ae918624b357c478af9c629c122b2a825a85983c89735c2d4e343c16555cb195f2ce5ad4122e29c59cc32fca53f43bc5f9731a622e5aca51322f44899605eb165cc9f14a5f85296b3bc59a461ce57c45cad88d9a25ad236442ea55d5d1576450f0a51820a52e65f8e755c34cb5869b62246ae861cae88a5ac564d12fc910d114e75859d571b15d45d4c4aba87aaa0a71b45ad5715930a362b5922122c39e22d62d60bd4c448daf0a93ac15a3499a17a488758bb294bf62c334528bf5cc2d65684b94ea18a19572d6778548eb079294193625672de5acb98b1a462d65f92217562cab8488b19752956743c48c7890f51ccb50485))
(br 242
(k 9 16 0x2ea336352a09b12ba8da762aa71af62ba2955d63cbe8cca82baaaec593f15d2aea3871abe18955d6f18b0b51752fc2faa08d88c79a75058b38d1b1fa282abac63362ba919410c115513957cabb122be5f891a165042fca710b1f259b16b58b196b44c66cbe95f0bd55462c35e85b1e2829d8216a09192aac49595ec2162b57b17562c2b4879551755058966c30466d19282b58bd85ecad45c6856b5f5571572463365ad1916b57c376c482955766c58d8f052aeab5a827e8918b5aaa2d6cd95f4e56706245ed7d59caca323c45f56b02f6ba96b66c7b554344e70aa8b1afacc82c6baafacd85c5632de5ac2657563c0bab5ebdaaac48b7863d7b5d45ed572d6336b1b160c7b365ad7559d4150c2d643cbd0b597aaf8ae9856b4246b590f2946c4295990baa1e5385faae0896c4859222ae46c9c817aab922c4aba31656c5d41b1245a12eac5aae2eab88cd98b5bc2fc294624bd5d42ad1b1674e4a1af68b877827d5712f152244bd2fc294ab05b92269ad6aa848848ab2788978bd9632ae8d852aea3f4624c29225ac21e3f5632ae14a21eaaaf61635d43f55f0a52eaabb1617e2ad6b32c276b78ab8abaaabd83f59717ab59de2f617b32d8919b08785497a52996ba8b79632f605594ac58528cc97abdaea978bd95d2aeb58265893f56706c58f17a2cec4aea5ac1b12957b5c54350485)
(k 9 16 0x182ae98b19aae973625c5073b8a43cd11231a20b3344a1ab2d6855d5d2f4246e28bd5ac7445ac5eb524c41442f4c133468aea098ab29188ba1e528ba8bd96f564b882bebdaea6145ed715ac5bc50d5961cf1052a2e19a29455cf15acae8f20cd0919823357b17aae8aeade17ab58f11571572a43046a47897a22e5aca51a2d2aea0b357469587565e117130e2e28b83448b9820eb664349312a437e689b130e4cb5a3325d4244cb2ae1755c4bf0aba1e16f4bcbf34425e8b90b29c15643d2f216c394a2722f68d9575742943165faae34d6b09713e10f61c9918729c1e25986694e1969185397eb5825ccb097a1e718b597e8b97aaa8d289515d2e2102cc857469614ad1992ba0fade932262548ae855d5d714cd08dae257446d8915d5ac6645ecbf31215d4c4cb55c555432f41676f4a907d2b41f4bd0e28f2204a18bd33575185048cc2b12b3b3230ad28ab95f2c62d6d28b3b7a2d6c28cc97312f615b15546d42c6b39556f4c2ae205b956b98ab8abae65f8879663165acaf8bdace2aeb999650d7529541))))))))
(br 97
(br 176
(br 124
(k 7 12 0xfa4dc6d0568b339c69aae2fa3065acfb1ce6b95b1663ec3ed672d6af86b9375fd390b913728257c2e57d25c1f4be9f67484d8b304faae23cd3047af67d8e72dc3a45b97e0a3b4a6088586a5a52ea60856972be819d166bea6ebd8beae60e66b857c7d3ec13734abd9ab326d489b99a5cd652dd0f)
(k 9 16 0x1224e59117b274fb1ce3c869479163645ad18d55435a488a95042ae3c81e4e12a439c559723357d11b06d2fa4c96a2fa2f66bc1d25a8911fac39f64dc2f6baabe32ea08ea2ae272264b51550aa97e8d922504bd15f0baae6a38c69872c61ad264564b50d4932beaf62ea58c32ebeaf665a5e1227e85c8990169723c8334752a4b743c32c51cb58362d6a8e5acaf96aaa82ad7d16a9b8afa822be7d857d7d17d2ae2ca9d84dd7b60c5fd5f2dc0f26b4589fa2643ecb75641816b4b88c0b46658b751d0f64c06d0892f4b32c6488598d70b31aed09af2ce32661cbf922d085eda5564b2aaa5f459c59851da1132aaae65a82f4b5193554d0b3e685734bc5ad47189326b793b17317d16f5cd931592d65f5a30b70b75edaf57da55747961cc097d0a217d4bcafaf63f42b24f96a598c9ac67d81bc5f4b725c122379562d5370b907560cd78bd2763f4ab9ce1730d696a7da8e5945cc5ed811b155cb187da8ebe82fabd9832e6555651472d4b708bab234aa38acaca10b1b14ec58cfb69c605651965ed7d0c09b15f4172be96a34a34ac3ab20b332c55a8e3ab2605a0dabe82e5b109daaee6828b4a17234aac96a3ab428798215735ebe84883a459af65fabe11e0f67e8c12fa1de2fc5988f55c5b9ce15e33eac84bafa19f25cb74dc2be5ac498da57c9327424cc12d60da5eb52198594af9a524c61d471872f66e5592d63a8e296564415957d7b2c617b6bd815f49d8d28c496b5bc3055f17e28e5ad9f2dcfb17d16f2fe6bc598b739c69c5b9472762de2dec38b8b3e2e6d68ea147342d6b5e1661668d8bf08f17e748cb2f4b282bdaf5f4fb26e0e16c46a470aea3421af5ed7d2ca3425f4645596b5a51a52ea59abe5aab611e182558598fb0a71666087d87d8274792ccb12dc65a1e2f4eb))
(br 88
(br 116
(k 9 16 0x13914a24457c07523d5f48c9706d34c15b5d4b19492b27d95f1472b62b65fb026346d2be31aa486047f12ebaa461c52b2ad9632d634c2fc7d95b57c0bf1b5892d61b15d55f099565236942bc5f85f91e2464b8245232dd3719426c5b8529592bc294b98ba94948c5249112357cbf058d230b757c9b12e26457c9135c35c5fa6e1934dc5649bab62be51c57cb7063326529f60911712d616e4c5895d55b05c44d29448abe0ea244afab231a33e5fd815252323cb50579a63ec5f84796a03f8b55bc5ec264913bc5d4bf56c6041b45fbc6ac856c69cbf6054948c199244245e11821720ca48b629189b8bf0bf5fc2fcbfb525ccb3a72afafa15e16c1b4bf15f25c5a8528baac62ea5c4c2acede83ab52a083d85c56b224224369573042f655cc164c56d8502a96a15e2245fab66149707f1852441b57d0990da5e9661810aa5685d47f0d2ab61bc26d5f2d6bf9ae3020ea15b2d6c08aa2ce4896a122c685f4915ec2dc7f23c352ad81fd5b6041b41fd7b31aac8ac97d244564614915acef48cf1)
(br 141
(k 8 13 0x5ac8f0b715a5fab614e16a6b9827885fa822d626223c2c6ac82d55d51c5756b35d7f0489322cc5f5af2625bc1b4b59890795d4fd17a244b30915245d4d72fc35c5a8274d73c4bf8a3afa078b3eb897d6bc264be8f116ab78438ba96e5f91ead85f45c4beb5e1e25996e0b55d46c4acafa2fa2d5492fc45c7886f17e0cbab65a8adb3e479aeb3a462ce0d296e274438b8ad6ad8ac85d5d556d4725e478529310fd12247851cac96745c7f1311633045ad5b08f264d709126215d2441fd6748c1fccfab60915257b06f0f20f24c9fa07b23c3f96a5bade1591b417d58d6f2d659d750b88e20692625b89898117a9187ead6295750c0aeabe85b9e2ad8b382958356d492fcfb)
(k 9 17 0x26e2821e57b2ca878f117e5987cace2166b8ba97b4c43c55b08f0ba9f2c885d59126ead8b990f59ca082f622656dc16c48f2cebe85f8baa1e9885985b8ef2b6be9651127895a0b723c73828e32b4a564b28b3afa878af84895d35cb515f2fa64cad8bdaca564f130417e56835c778f148c2bc30a5f5a5302488eb3ec3bcab0b190b35cb53056b0ac9472465ac48c5f96e5f57f0b757c2fabd9de1de57c136af95723c1e257cc391e1ed5b15b1931e2ac94707f48c56c9196a5f4990bb17f42c1e23f8b517ead96e0b548cb995f5741e2c295f5acd70af1591812ca2f6ac9de4c8644d4932af8cb99f0ba96b326cfab615b306cf96a16a2f6adabe2ba57ceb23c28ebe95a15902fd892caba8f156d9f15e09d2f62cc5943857d3e47f1d65645287095914a5aabe5b9f62e63620995ec5ed5f17b6c57d0be8aa78a461232fc6b96ab3a7218544c2b2899823ac5f85f83c81e55f2b2bf84c87b15942d7343ca096610f29421e539822fc25c2b23c8bdafa878bf2cd671932e60d4b0a64c93038a1e3045694a2de0a51d6bd91e2ccb71a91a92cd7d57c57d671935aca3847859932305593ec604389890b530421ebd9731f65ad754c52f15b17343c5f84e46d1592be529f60e0a46ad90f04cab257c5acbf15943c1223a959574b30c0ab62e6ac95d4c41ce5982657343c5ac879de15b23c9897e09911e25559091132ad9f6c88a205ba1e1232eaad89923c9b03aa622ea57ca50530fb2ceaf9225f96a05c5752be91ab61712ea5942ca134d796eaf95d48c2fe60d752e22feb295943cb30baab65645d55d4c45d443cae98551c2cc568bf56cac8304ad9932b2478a50d490f2b664c8f2cd5f3ec2ccaf8d8b0a362ba8295752d5671e42e25ccae8c4ace2e6b2a4616621e5d457859abe7db260b7326b19472ae2bab582bd5d5cc332ba97159d31504fd)))
(br 77
(br 156
(k 8 15 0x17332e919370d3a462dc2dd8356cab95b1ae738ae95b48c35cf10aea46598ac97d3a47c95b39c5a8ab26e16a56c7e835af69191e2b25f42648b11e2dd55091a8e2eaae86bac6554ab8de2b22b69185f5b116a5ed632ae5fafe0c3b065542ea5a8bfaf691ab62b6b985657f4dc2fc78aae4f82ba918ba9f6a396505bab2b98beaaa182ab89b85b9652f63e43f8cc8b51d23c49f1752fd2319d08f22c7c8b739c2fc7399316eaaab6cf8bd8bd97d079575470ba8ea0eaac8aab125955b3bc5f417a5a9573045ccbf9f22fe4dc6bb261f2bd85aab633e16a32cb998919119f6a57568c2ea9b89b85657d3eda364c56c68cb561c2d4adafe38e2fcd1868cbf56d7b48d5f)
(br 141
(k 8 15 0x17165daf1851a165d830be85a9e2c18918beb021fa58dbf48d7517d60d9756c1750913c58356d8705b81d278b5eadb06029b7e35ebaab61a356d9748d7b17d22eab93b2fc11ebd86bd190b51a6aa861cba96e06bb0eb28bab124f8b297e5c427c6682d96ebda46ad93b15b17eabb3e060ac651cd70182528de5a88b93b25d5505d547132aa93b2ac56c5c4b19592faaa97e2ae5642fac1ab613e0e25fa7678867c3a49f0672fd5b0bf33e27cb19162c666827d871b158d7d34664c0e92fc7519abd85547f16527c58c4997e9d827d7b2ea13e5ed5d08f0dd8f267c9f12eada8e91afe0de1822aa599561562b6c396a50458c16e5d4790b52f60f2cf93e2e25f4f156ccba4607e87156c56c2d571282575752f617d5d5a348cc197e09f56cd30bf3060b560cb71631632eac28735a348d473ed6f)
(br 126
(k 8 12 0x1230bdaae246b1aea17548c2dce756c21e5c89513ad08ac8790e72cc594599f6182558b28b32d41668c8b756c1ce2d55b2b21de2dd5b5fcbd96f2e6b282cc7dacab1a464c8bf2b55d17f58caca46594574b1854a621cead8adaca3d85952312356c6d0bf2b62a4b292e21e2463c98234823cb50f2ad93e264c88b5564b1a462465f81e56317f0b54ecb79735646145aa8e55d0f0c29594ec58d4713b59425c274b717e2cd5b1732b65ed574642e22fc5c5a358cbd9730b8a4651ca4ade3265d4b2aaea094a06f2cc58c5d55b48c988ac88cab62b65bc4b89904ba62baa460de24c23cbfa465996a2ea1ae29cbf88f17eb18b19411712ae524b55bc0f2525935946842651916aac823cb52322fd5b29475)
(k 9 19 0x2465f418287ac65bc48d4712318256d5f091ab62b648d5f67448c2d55b28e0f2b191e2fa25c5f52307108f09e4b8ab17e1e4a503dd632941f466afa60aaa24625c788bf0b521ea388797f58d310b3047ab62745a825cad8fa0bf2948f32c5985a8a08f116a2fccb4c4710ad96a0f22d4b72642cc21e98a8e2ca5b8738f11652dd5b1170992821a4b30dabe843c598f25295a2ca2ca878f116a1af46435c4f88b16e5a8878b51e40ae3784c45743c44c09e878b726e3091e4b94a14a2c6bd85a95545d7d0be91718968d0f17b346788d20652be25c1ac8f2d451c528a38ca0875cd1716a0d2b02a3b46878ac85aafa788ae86853768cb98de5e982ab8b98d185b9a75cc2d4528cfae691abe0cb8d2ade57d2317d2be5ab6214748caf8f167c2d4d3052a2e5f94556c5cc0ef5f52305b9a16955f56c2aa77a8ebd8b78d398d2fc342af85b97e5a823c5b97ebdac60bf19f05ab025a97b37e67d752fcc38d29755bc5eccf92e918ba9a11756ecd356c33eaa8b52dea38a395b5742464b84897e2d4122294b50b52dc34a5c81d4cd2445a852b325f8c39a6ad84885a94a7dabec487d81fc4789f3ed5f0ac9af07f35d5f5cc51cbd96f5540feb99a305a9f6b7ac63bc17d27cf156d9305e96a30656c17a5aaf614a85abe1bb5d4b78baaf61812d55906fcbf5ec42d8717b17b55485b1aaf812ee1b0e2e2292684dcb0216a57cb8aea2eaaa97d0beb0a6b5a56c4312d283a96abdab61752aaaf95917e362beac6918bd8ba85aafa5c4bdab65141d5490bd5542be61cb517aac8ac95f58cf15fc2faaa8684b557c4c5411a617d56cbf55ce9))))
(br 198
(br 82
(k 9 14 0xf913711e15764ccb25c558132ac9630e957d933ec3acbf0bfa361d21d25f8ad57caca4613b306b189784884ca46748593a4918bfa1e2fcfd0b7b469bab21d221ed087e93243cfd1962467492f074a465fa920cb43c74a8ab38598d719613e7489b86d2925faae0b259db11c444859d49244166748bf4bc42c1dcf732c35c1222697e32cb70cb09e3a4990cb0af13e59cb307d35c5f9faaf96a11b1833f5630fb12a7d8d717e7e85fcfd43c2d69197d3a4245375643f4dc97d11b0fb64c3a465a46a4887a8ab385f4c089db468785d50f132244b555c20432c17e279fa326ab8c225e3f4abb321962dc23c990cb1f61f659cbf3f45f4ad2442d432c23c5996a4884897e4dc08f2d4913ec48d993a55f1446245ccaf830881081112c485a8bf2a57532c2ce5fc246cf92f2aebab128d85482d4a905f952308690a92057505ab424896e23625e87864ca712f2ccab07d8a216c4b9960970911accb48c1963596a4c85f84b8c495f43c42d5716a5ac57c59d6b2fccb0d0ae60cb4c5890b564c59d3b2d65f52f0b50ba859ad66856706d4ec2cd7d2fc25eb397b2c616eb78d09935f4fb46c7100fe25cbea4638859cbe8e25f8810972659916a0a216b6848b97e4dc3acaf82d85b97e7d89948c2465f8de32659c57d892fa4b8ac8d196b684b5244e955425e3bc5f8e20b55d438996b58b59325ec65c64d2f5cc74aaa1de15a9b84bc9717b2fd7355c0fb46daf0ab1d22fc5a9755bc1832dc56aae878524fb1972fcd19733f497ac60c99963a4770951d2478b317e2e66b93757d41)
(br 94
(k 8 15 0x2ea2cc505310b32cebe8be8505632de9184b8f12b25f55705fcb3a46ba8ba8bf3ac3858557c1664c57515548c19abaabe0b6598a713e48cf10afa465f8b51c422cb395ab59960478d61fc6a5750910b60d69190f2cc48cb51122464b857d6b02d87f16ab5a46c29964c85a85556b6143c4a0823d6b555312b23ad2f0b182fd6768455d7d06f078afe1a12fd671673ec710b3b0e2de7d83497e47ad6564b30b5aaa08f196aa9415d42d659865d552ce5f8a71c5310389660aaafe3882745a8e2b397e0bf58ccb48c574ab95a2ce13e598aa9633ec22e4787d93e919328d86b8b319716a12eb9a8217b59c5556b2e657cbf0974dc55416a4cab258caf9f62ae166af8c2ab230616ab58ac93e989e212e09f0bd8fa5a8479e2d484f99aaf84c8328f127c2245ec992d55904097e2b2264971592d55548ce9)
(k 9 14 0x3f4b90911312e4651231fa548246afb22568126c896648c9915d06bad62d659abe1963e42cc9955c2cc2465face8d8af9a1091564564eb15948cfd4645d4236ac957264569313c416e478fb1fa3a4684738bf5045b87ea3213278abe0f1152ab8de15f3c455d191f6b5843d411854655d2cc2745687056b1a43f4ba8e957c4c94948c52426491854a92614f1048cbf46c7ea32b3821ea08f15d460cb5aba59d310b41b43e8789412b45a85cd550378932cc2cc9957c13259ac69784c5730b357c57ce92bac48b18c489955448d5d46c5044645689916a0992d581574fd11b15f1672be3ac1ce4e88c8fa599721021664c96a7e8b39d2acb5a2ea5ac32d5f3422f613a658548b91411c52f07899a8d8e915a348b19552be55c4bcac95f2aec996b12f46c991552c61a359cad1632645fcb78708b399a65aea09157c42d670548b513265aaab585685f8ad0af95a4099a74a4614e4dcbf8b58599551f6af99616623c65a5e19a2d4e93ac2e45243a5990e95ec5ac74ace265570d88e957c55d752d617b55d670bfaae59c7dac6524ad3e57d)))
(br 209
(br 44
(k 9 16 0x29c1fcb317b0ef1f629c7f2641324a8a526e2cd5f05c95971416a918f95f45297e19f1de5fd6b0bd5745fcaea8e0b97145e8a556cb18dc891aaa66c7897d59cbe9752f65fcb38b317e9188b90b64c6255b57c8f0878bf29cb38aaab60ea2953715b23c6245ed75132598478bf2be9caae26217e758879661f60bd0975f50f1ce0e65a9664c829cb712e16e2ce4b81cc4b932539f614e5f94a1320a53eca71ec0d6ab87d85f58317b5bcb357c17e35ace58c2fcbead621e2944b95f42c306b79572b25aceb23d2f048ccd2cc3bc3c8bf2e426e2fcb90bd264970c4923132123604c48c4aea4b8ea11e2fcbd08b91e2465f8b35f4b50b705b8ada6e59cb523c2b65fcafa6e3ec970793bc2febd9810eb5d49c83a96e09157cab8baab68b97e528778fb2aa4dc12e5c855c972954117e3c4a73a40fe7d85a891afa3c45b86f2cc3c41bc1fcfb1a6b794e0989e2538598acade0b72cc53ad6342b39f697812e598a52dcbf9130b70b72d45e8a53ec2627889728214a7d94e4785b88f13b25c1592fac192e1b423c34eba96e52ab62f660459d5d2b2312ad8cf9675d41fc9dafe17517a3f85a8a51b56b07117d282baade9184884e8951bcac848a460e25289191e1671d4b72b65997e8d85c857cb911429c5f8538bf114a916a10f2e439c8f14e2cc1acb52641236e44c5415d4c482fd753025a8950de9312822d5752744c8ea32656c2ce87823d5b48c5f85fa32c0856d4961448c48d9156404e8f25b8b52cc564c49f630a5fabe1235ac7d8ad84aad65f85f90f2e659cabb1205aab64783a9672fc274fb57c57cb193150575294fd)
(br 33
(br 82
(k 9 16 0x15523c8c88988cace21eb994e2ea2aa879de1dea085690f4dc23d5f24617f14e1662e6baaae196b3a1e2ae2ea91887b22246be891ae67782fe5b8a72ae878919deaa8b390f57c2ce1fa77a1ea0827c5b9d23bc4ed0f4dc17555cac877ace3583787f0ef29c8789f1f4674609755541de7e8baa1e598608ad9fa16665abe8c8f22ae21e5388591e074abe47ab621e57d1308f2ce08f48d9f1235fc2eab38afaae87843c7d0ee4f8879312ce5552f32c970a70e90a72647f07f57c2fa5391e1fa2ceba9de08124423cb78fe13a9796e0e925e3f83f8570ee7782de2b8b315a3f96e28e0fe2752f1de538f225e1834bc8f16316e7e87e92f0952dc7943c2dcb585647f08113a29c3f96e978658fd43c5b053ade2925d4b70b7aaa59d2f0f709196e3b89b95a13a478b357c59cef15f0a74bc29cb743c6f0aaa5e56cb38baa1e58c973ec55cac8b597b236b3897ac607da1e7e814c910e2748554288e23f48f15b2b427447a723696b3a4cd16e43cbf97b0cb2d6b98b5ace4dd550e906593a5049bb4211e75aae1963f4478beb4a19b6951716e2325993756c4bd635d423c23c7107125e5b8ad0f955c1665b859ace061244b391e7e87d95b11e9c8498694910e24789717274abe16e1f608f56d2346c57ccb0ad2be5f52f0b72ce56cfd0af95b48ce9524bf)
(br 94
(k 8 14 0xba99a244c997d5bc51c4885d4bf5ad5d1af2cc9884ca4664d5559c15a5f88f12e1fd630e713e126244b597e0f13a43049127277ab62b648c5f85f95a44c2b48f0f12cc2fc97922af84c89717e1f219691873ab63f86584891eaf8af8ad85fabe24613aafaea32941060aeaaa823d234e46d67c48cba891abe39c4b8738479f62fa5f8898fb0bf23d5f1941bc738bf96b0da246ba97eaa825c5f9d212e8d898a5ea086851b46432c2444f9663bc2b46f0e709127c8f01f49f32c971630cd51c4c47dad6538388af9552b2c295b2fcf15ec57c2b65f8d3554a08ae8ae9825642cc684c1132c0a3234219b35e4eda1604aa8b58afab2c98d09315d46055b3c5570afa4639ceb0eb15f10258cab9470b3abe919960c115f2b4930ad20432c7da8e17d64c994bd0f)
(br 58
(k 8 16 0xe94dc4a8af8858ef26e9191e0f243c8c8f132c514ac848c9d159112748194890f21d24891e6688d8fd254bf06087712f06f244c10b61fc7721e4a83793a7d86081e46092a7d84c9a24786680ca9189703b3ec8f05bcfd48d670fb0e23c487a624e89932c25c17527523334bf2dc6248c855c4f8ef46427c9792e39c6893a11b23243d751d266857cc497d0abb9a3ca1e0f211e879f610f24cbe9ce1fa55c878878c19fa55d5f464c115f12e2321ce7e90f1e4a093259848d1b01e52315734c8f1669c87388c93e17516e6255743cc108595f2b2918d33a434c739325c87d9232924dc3ec59abe2643ec32c5f8c495f3edb9194312a48599322c655d7530aa0860827c5fab62d60ef2cd8355c2fd635d430648cbf2fea484f9320bf3f45d4cb30aafa3225e07f2dc4c49f32c32cef0972fcf11390b315b2462ccbf46c2ce918b3091ace1f49732c48c7d8b326456cc15f4a9)
(br 190
(k 8 13 0x2cce909b8cb1f4b90b3a724e85991b2542727d8bf3342458127227213e2fd75514cb1750b317ec085fa8a8d9522923f83fabe3024e46d18124487a4617509157cfb1ce43cb32b41ce5684893e1667584fa1e6088d8cb0b92f6ad8d8abe56856a7233e244cb21e918479391524b823c7dabe75902059c8f48d9f09d0b923d5f03ed750fb57c9d17525ccb057d234e4ad95a2462cecf89f46ce107dabe0ccaf65d4ad0bf2e417eaf96f244b19453a427442c5f82dc953ec59abe58d393e41e239ccf86993e36867d1b0e927c6c57f0e957c9109715f2cc3c48f51426e0f2658fb48c7384e97f25c4e4f91fc1824ba5e1661963057543c99)
(k 9 16 0x2cc488a7091a7246c25c7390f17e7e8878739af6448c84baaa34c43c65264132699d25c848c348918fb1e24099608caceba8bf2be7e83e8a71664c9522ba11b57440b12196ba99a31228e2ba91859ad68c88cabe2b65aca395f644262ba9e25683f49d0c89fa4e4b90fd15a2368c8f15c45c48c9a504e59d1f6acb2243c990d884eb4aa4b121723423c8910e933457c674f92b421e8c932ae82043bd8356c60c3c53155c132d09af3260e92055b57c13ecf9372de119625670fb0cd3a4274cb57d2315f0fb16757d1915b34c3bc274bf48c788b99234c56b5d41a1575891496141663789316e3ac918f24e84983c96e27cb906116648cad07906f1f442c652a5750c4aae574464afab613a3687d8afa1e7590230a1665ecc285badea48262c1aae2aeb78b3ad624630432d6704f9822b45b96615a2cce957c3ec48cbf0b339d5b5d456c56c59aea1676252314113ad0846d4161421eba9a14c4694c15744c41e4b90ad24c28a5995b2ce4c4a90f13042825985695b6445d45d4fd4647893ab88d2043c792cc1e48798248c43c91a822ea625a55242cc48c5c8fe1664f8d24c85ae28ad9712c62ce282b89470918bf3f4748c1564b18409895546d1672722aa59d45155322b1850583312ae846d19605a11670479722cc658bf5ecc184785f93a254614a91667e8b89852b42cd2f06993e25ce90879551a4c157c302548c115a78816644d5f0b35fc4bd6715f56cb19262c659d810c115a05b0f25690f2cc16c3c8971f24e87c87d9823296e17f554b78898b357cb99630d2abead865a1ea38aa8bd8fd57c464d2b3e3263f56f0c14bd59265ad)))))
(br 22
(br 82
(k 9 14 0x2aa59c5987e9de2aa2cc3ac9d97b55c5ed6743c918306ba98155c74a6e2aa59c59859abe18155cef0afad646c9f09f5d41fcbd96e3f4b30244772ceaf99691859d23196a0813e3b84f966748a71de9b855cef07d2ce554a708b13e0e24c4a72ce658978b89493f416e388859faba89915a59a1e3c859da128a2ae4e4312748daaa83696b58c4e4748fd56c32c15b204612dc358ab8b59fa2ae8d95b2cc48cad8cb0bd5ad670711024784087f3a575009148ca0a36282978e25984886b2b45f458d4123c48ce95245f423c65ace07732c47aaa3ca44cb30478fe0fe489d2af97e0ef17ead846d5b28ab881832fd5b46c97a9205f8fe27c5f4ef56d750beab651ca4ade09f0793bc4789c9812ea122d297ead9475ac1fc5f90f58c23c608758c15d430ab785f92613aba85688f1fc1dcf74bc2c6ba9d213e23c1c44797e7e8899d10cb275451a5067db97957d4e55f05f8795d42d6624cb1a146c196dc8bd5d4710478fe04d6c4a29227489909f17e23d39554fb)
(br 94
(k 8 13 0xe712f5ec478bf12f43d6307d822c2cc7f3c4cb27c1b4e915a24c48ccb2d6ba97e19616f70ccfad67782f6328bf5f48f56c0eb2f6659995c41e2665713a423c664b39963327482fccb6957d0bf4e41d2918cb1231ec7c8c10fb3ac2744c966baabe1f639c236a097e2468791957429c48c8f0994bc11e4f8ba94e2465f891a721664ca360264f15ac879472cc43d231d62465f9963a555049878ad6ba82ccf11755545d4bf68434c7385997e464555a56241664c475aaa1f2a0919182ae82cd191af6945d4f160557)
(br 190
(k 7 13 0xba897b6243cb368467cbd90f48c514f959c19687ac625e1220f23ec5fa5e598e0823c9d0baa46568c13ec0fe91ace65864cfb0ed95acf97b3ec658bf48c75a723121231fc624912b4244c10bf2e4a29d2af8362348eb5d45d5891323a49c832d753624e47489948d551753023022bea28918bd9f6ba8bd9452d6788d88eb2fccb18909130427cb91320ef17e4882fdb13023f9452b4e90ad0912cc48daf0d30b32fc2fc7d8f15ed6f46d5b)
(k 9 16 0x14732c122c48e9334688342b895f2043a5472e41f2575472b41b415a8c8f12cc34d311d6b58604ef0f11f639c6850f2cc7c932040aea5688d8fd196548aa95d15a48859d812ba55487932918a084655d6245ada509192f2644c56b15d3045ad892723a5850a495b6f4b1860aba37a7e878a8ab88d48e49d64c43d8fa758c19668c88d96350478b42342608b98abb065bc3ec59abe59cb1b660fd33ead87d84f9d221e59abe2cea4a4616311928259867d231f2b39523a41a6749720fb50478a623056b5d439c15b5ac7948c9b81e4c143c29c196b1877ab65ac55cbf2cc5d45d52359d19060ace152988e93c5811230a957c3a4b913729c478b312a2363a4b95d47e8990fb15f43cc11e430a152ba8f62ae609e219617532d2305caea758f918930a5d4c10c48c1132ab83c90f32c2ea5fa361712a44c9fa59a33068ea0b3a725ed892363a46249928a0fd5147495b07eabeb788d8e9272aa887ac6c282bebd8aface2aad0b12ae8a29891fa2e41a4ad1412aa3c4e907d9372b63c4b726443c43cf13057105b89f1893bc5fab62b6b996f15b58c2655d605ad05adb1614196b38d89a5282bd84655f1e2c28a3adea48c4b221934641664dc2cd411e2d0859b5e2e634c2b4f14c45ecb5982ab8385890eb55d49077b061665f85b9ce2f66a5231af66c3f4cf8d31674645ccfb5ad5b0cb0479fa32d230bf3ac32cc10c10c12b423c4a875952709f60f239ce10d24e89188c851384ad1452a45c855da930416e3489f264b30691321665c87898274abeba835291aea19f332c89370599fa8cab651ca285d55b5ac07f5d487966166a282b45c9669785d4b93227e8a08f13a40fa78982afae223635e35e3c9667042543c9f64c40f2599311d226424473982e683f45bd1b2cc3d88d8b796732d230c2ad698a821661963f4eb0c1aea265bd0cb17f312568991fa9185ac8d9663f5850ef2be2643ec9f30519575c5))))
(k 9 16 0xc11022b42cc1234e49d11b2445a91e14e11929ca916a7e8e91911e207daeaaf95d2929187493122413957ca4a463c4b32b4450574baaae568b71754e4609f208d9523a4608ad11b384b315f28e2cebd8c495a2d55f3a4554af9595fc1d25ed5f5d45fc1ee5face5bd1b09115f5ecc0ad69185689c9c236260b0a1522fe23d2f1d2166609d60b385f9f6af9454e43040feaf95a5ace93e57d13109d2f659875847a6203c90b2748f0712d4b34bc12a2fd2305f93a15259cb72cc3ed3107d9662d659d2323d1b01e4ab96648c9d1752be5482ae598e22dcb54e41ce2823c9663ec14e3bceb2622fc1311c2a0aea175515192cca90eb2464887582987d17f2ba604712cc9896a7e825c4784fa6e5a8a70c48b527c539227484889f1520fa2545489f3ec1195749f2ae23cef0fb0975f43f4759574645244ed5743c43cf129c39cbe83ea1e2ae57c87a3221e2b27e88caae24635ee68da3c96609713727cb32d4c11d42d6ba87785eca3aae598a73045d4388599822b52f0ad11e1235acb34e413e5985398214e568488ad2fc2fc224a723d1b13116625c0da4793e1662fcb50f12b4e92f42e62fab7aaa28a17eab9815ac305630c1aae2e65156b2c62361d63668d8c2ad65f52f16b4e442ce91822ce5f46cccfb1217e5bd6b48d555d43ec564166305811835d55746459d4115716e30e2ceba85faae8d85fd573a44dcc10bf4e55513707ea365f92f58c55414e97ac62765ed5743da10fd1d237612317e74afe23248d1b1414bd670fd25eb98b3ade236276bfac614746487aaea485683f5232ce5b90f0e91663b89b91e09c92a274b725e23c25e47a1e2ce6bc3b9ee7d847a262d64bc9c8b39fa0933f4b30810e6274b70fb23cbf57ca5))))
(br 220
(br 33
(br 181
(k 7 14 0x17515b16e272afb3e2462fed8b020a5564fd1a10979ef64ccf8cfb363e57519360c64cd0b02a287786858133e5d4cd97eabaaa294225752be3c457c791a20793a4b90b31f60ca658a507514a5b9522ea0f2af8f12b42aab1871d6f57c56d8124415b69cbf25e5bc6c452abea28b787d9732b6ba9d60a513a7d9190bf94a59d5f3f585)
(k 9 17 0x59cb9b26b29911672dec481d6c1a922e610b67caf92f1233f56764c1d655c35cfd5cc64d670b394a3eb32ba8af90f6145142b6afaca0b2b3a3a55f5cc5f47eade5fcc482b62cc7c952a28bd48cd796508956c166adb4221eb18f933435eb98f90f2afed08a3865abe9181e52312ead94aba857d630d09391d2af94a2beb78bf9cd17a5142243a4a510266aea59433452afaaa8604aaae615b5ccc1aea28e60cbeac62b6b78aa8f15943f45ccb317e7e88f2945e85995a17a978b98b999656ce957d850c09852fa5fd631652fa1d2b7897ae6aa82f4f118304f9e2bf96f46c594c0a72ad8be85991364c60cc9b0a4dcad85cafeafb5a2ca43c6153b31235656cd9afa165302ad98917f5f44e4ba870afa326c4aaa918b2975312cd85f51b1fa1fa87b060b35f43345ea1e978b99ab336312ad97f3062eac28c198930ac9abeb381f4a91653345d43349115b2462eab28b29fa2ce2cd8930a548ea2b648c7c8b2b0a568c98b7963232c28e91652de8d95703a52330a3c9830abb0656d195d42ae8c967624a5525b10b28b2b26b78b7ab217525eaa9595cc236b78554e92fa4886149d15230a2bc60cbf294fd0c994a61465a1eb18a384e8a515a9c858daf17567c2fd6f46c2b43065f89716e528af3a55b0c1952152be8b7b122f4ba8cc87c95b246b29752b416e5f8c499332c23c5f9d22e69c94929417a3a5751450a53a5931934bc21eb996330664cfd6155f15f1233f42b45f8973a45bc4e4baabe2467e8c4a7660cb71232b666ccb0bf19b67c2fad8b068d859a5eb39f60baae6aa86857356444c10f4c4cb5cd57052b061721967e8e91931966b86597e55d73193336898ba8fd32643c32d575fd5f1811452bc30aa2b421fa272d08af0af3a5591a10bf32d5718532633691aea28a0cb3ed9310b2e6baabeb385f85f9960712ea5fa3616f48caf85e9f655ce956d17))
(br 55
(k 9 16 0x2c65fc5957317313958c3a56f55461d591891733127e9391875fd5f15f15f66cc38af898b3ac1843cab8af9753f59158c794ba9472de0eb2be336b78beac6d8aaa2c660cbeaae5657f0eb28a15f15f3eca517a7482624f8e96c5571314bc29416652a464c42b2504a5684fd15715757cad5cd99078b36074b62ba9412d61d23f5590c3ad65d55f48c554664ba8b5aaa37ebe98148c52a72afaea554c094109d3345d4c09520ea604b50a916abe84487496a4e4a094a2723a4bd2cda118919f4e45f5573e56707eaca2ca3f587163336ba8b297560c5bc1753a52359c3ad576243ac8d95711b15961ce95f5491632ce28e16aaaafe2aa5acb387d875aea5155f17a2d62b257d7f0a559cb53a43a45155f2b4564b285ccfb57c60d671674ec44c59ad621eb1a5e1752ca1222945fcad58c554295495bdb10baaaab38bf85f8ad58c2fe59ade2b2b396a2d6a2a361ad27448caf95a2d61f62fd5f15f5bc43c8c8489f61f65fac60bf14e2b4b706b43d732ce52857cb31ae59cb53f585)
(k 9 15 0x7d983049966af82cd0b59c2cd6318517eb58c287d8bf0bf57ca50a50bf13a3f95728ab38be97f32614a2cd6716756cb54e429c2d65fafe21e216b996616a7d9670b29491650bf2d5675d417e5285296a38aae1520752a4b31a20752fcb50af17e52a725b86c48f08f1b45f85a8c496629c7f17e548a289195b335990bd0bfab617ab18ea17a5ab0a1ae29c274978bd2cc2ccbf0b90b32f48f0bf2d56705a91e514a55d45542d56317f11ead85989d15211e5a8a294ab3a720a916a0fe5e966262538a50919521025a85b9a12ea2ea5249d0e0ace3694a2ae3c448d75052ace3697a5f8e28d84081f4b51d4668891810972cc57828e9895925c2243e9265a8408a39125397a1721e229ccd2442aa4782dcb308f1ae11e5b96a9180ea9191e4b85a8975042b647a6e16a25c579f606b23c49845ca72be2ae4992e06b3dc398a489348c5a8a71124897e529d20afa460ea0ea3c966614a9102244102b281664bace3a96a2d6246615c52742ae564b286b8bf1f6afb3216557cba8afa462465face12e326b282bcb32d45fa920538d71e45d4af9f68785b9672fd85294fd)))
(br 231
(br 44
(k 9 16 0x2b2226af9572ca1893f4c08be9d255d5b15b17d5145d4eb17d17d1d45b96a3ad5f2d45acbf17d3eca094a2fa4881d4498892d4bd3a429c5f85b9f697830217e5a9e2b587dac633e16b3c4bf56c6c56f46c5cc5d55f078857a7225ec0ab209c9665794a0b34bcb909cab23a44e4b90e96048f2d45ac2bd5b2de2d6978d78e957d450b323623c294e92449908c95f59448c2d6c8aea0fb6455f16a1325d4afa32529fac28c183ed592beb996f02455528a529d228e0bf3ad5f4e42fa514e91d6ad8b794515b5951b0fb2323125f87dab22fe5ccac98557c5cc2955b0ad94aaf8a0932b29fa17f3ac66d311171de2ea5fab615b6c498ae6abb3208f2d45b85a88c937119306bf9732dd570cd1572f4e905e97e2647357f46c1de2fc2d4b348c2e53130a7eaba12e172488246aab626045f4aab3e528c09930a51812f58515f5d4604d0afa181295892d4a2817e8bab65cc685830bfa167493b0b75ad570fb0b33a52f15f0a524478878a5e5143ed0f08b91e2bc2cd2f12f2dcb512f1236056b0ad92e43c22ead96aab9321f632e11e5f4788e496acfa469c8246be97e2aa5f4b51f61235fc3ed2f0529223125a85aafa01c4912f5b117d2d46d2fda117d0b55645f5811b1272b29e21f612e3c45f4b523c9946c33a61519165312302624b52bca088c856cb562464d415d4674295893326155f3f567)
(k 9 12 0x3f411b4ed7f5941d2aa9595cc3f44bd730d8aaabfac61455cc61d7f1893a433e7da72af8aa84bd735d47599b5547eade2e6b285958319b5d43967599b14142d7355d7d2ea5fc6acc19664dc899d26bc599230d7966758759af1f27dae6afb32564aa8a2ad630e5d55f5fc6bcfb14515f3f4c0ae61fa2eac8ac62e69bae22ea4c460caf96b5fc61c66c1acc12447ead6bfa462ae5acba9f22621af2d457c9121e91857d7f3e5731872d660cc0b42ae85fd5d2de10f574b7b0630e44c554d087485eaaa78afe38e7dad61391d2ac8b58879823a555057ad6aeae6788bf2fa2d62fd552e62fe599370913ec4bd0f58c10f2b4fb0b33042545687d91e173294d716b2ccfd0b59662fc7d9d2afb0a16342c9d857ad60fb5d49d91b1875ad2313b16b48cf116b16b16b5cd2330aaf8674f118557d83183060b0630659a1630661d1b1571873068d9391873f56317f23616a9786fcb3306305570b32467ea7630a2fa5759f17f2723f54519f5d4ab98717d6056b68567))
(k 9 19 0x5757b51c33e91ad617b5d4d7aae16e1dc5b93a1ddbb1232fc2d44e89194a2aa5f8a61822fc6b0bf182448aa8af8aaad6919d20d62fcd11232b443c918879232c6dd86b091ba65f8aaad64785f90f29c246ae8d0ad67780fd574b5a4643da506255d0e957d2315f5ac738aba1e5a8389e21571d24e4cc94a2c6332bd93b17b6246856b2f5551455f4b35fc57c166c097d15f306ba939059aea14ac19812b25f45ed5d30557157166568bd95717f2faaf96f0b360ce94dc34a26e46d5d5ec33aae9855bc4dc8d96f5541fabd97530618918535e7eaf6d38d3a724bd5f0bd06089d5740ef4655d6ecbeb3a1756ed855ac2941223f56f46c3f5a727215f6156b58cfb17b07c96eab82d67caae57cad0af9a12cc14e43da129498a5e0529a12d6c28684bd2cd550d097e2cd190aa94a2aa599f65f45ec2fd9f1756fc5d4ae96b1bf2fd7f19b5bd2346c15f2ccb506bcb32d523056b12a088c95f175504a53f455c43c489f616a294625570a557caab6235aae85295f5ac5f4f9119122122aa8f121e2d65a97a60ace2ae3068d857c57c2d5b15ec8f4bc16a6ec8f1392bebfad62fa2f66155f2b513))))))))
(br 112
(br 101
(br 176
(k 7 12 0x3da2e9f88babe27ec995ac895b0bd6951709d25e625470d293e4bcc89655ac2b56b1022dc3d93a0478f23d8b72a45eabe7d856cfb1d6be827e979f65f4b58b5abe558758d097a2be698b196b2ac5ad9355416e5f4b594764d41)
(br 33
(k 9 13 0x155244ab9a22d62d691916055ad68c94e2ca362c298918f0c59fac983f52359c6ad851853ad7516755d4115f0b798f5acb70c496ea38af8fd16709156cb5827abec499b16b0af58d4148c2ac5ccb74bcfb05543897d5bdb13122b6594c4b022d659cc88b5aaa1f6be84b8a557c19a2956b465450b79f6246b38548b3a46af8b2a827e84b869a6256d5745c156bd9752faab9632d61933164babea0828227e53956b58c5897156afa321415ac2dcb3a5e0b627e4e8b392e24450459d2f29459ca945c59caf96b2acfb11713e2b29f84fb1e2d6af85993f42cd31172be2ce45d891a21faae865d755041067782fa7db8a59c1067e94a578b78aea8259cb70afb1255ad691b1a16b0afaea8b93e29c1e42ea3c93e5b85254725e13f45cc7a32147614ad96757c2bec2a164b8b792f12f1ecaf857d8f0970be91e5e93a11e528ac96729c2824784c56f4bcb745cfb1410a093ea38b59572ce13eb7a2e09f45c7b09f57c27d0b34c2942b89f95f1ec2be9c856d9f07f59c9fb120b5b3e47967504b708f0ae25cef48da3)
(k 9 13 0x2e622e294830b357c9f0b329c3bc458419221fc624b748c1521fc48a464bc15c3da2e31e16615d5f0af827b124796f18915a2a47f1ec554988b31d69796e0b310216b1e4b70b351c9d0b7975554ad83c87b282af94a035906bd8912f414aaf95a4f9f615b07b5146249127c42c9191e166539a62ce5642aa5bad60b35ad412e65ad552ce528b596f1ecfb1a64fd170224a75acab02bd2f10e0eb5bcb73ec6989707f2ad5f02ae5298550497156858564ae9fa2aa5f567058ca914aaaaea10b5d55f17d1221525e8af057aba57cad0a08fe5585046b2942b45297642d6b48c13e59835c7b0b72cc57c5993e0711024fa626985b8af05b92247845cfd2ea06b1ec35d0b5ac11eb58b597a2c652a8241a461590a557c17a598a50eb5f56b27c2c6a0a460a944c1fc4783595e15eb7a460a529c1224e8a52bc554a945c0ae5e8af09f2b45484f8feaf8f615d1555ac13d5f6242449f2dc2e6aa8dfabe6a4152295552be5b9674bcfb0b58d)))
(br 105
(k 8 12 0x17d13e42ca396656c1ae3785e95e919612d468c5f58b2ce2caad8fb15b5ad5f17d5145f4c79470beab61ce51ca0a62ab829d3f2b60baae698858ab6ab8af5ac4fc5f55b58424613e598738be93e0de578f65a84b8b3515392b412aaf862d232d45995b0b31a356c302b5a8a2625a8ac9892ca9fa862b22cc98b1a0a72ec598b9a6228ead93b02f4d73e4988b35ad570b99ae0a755cf9584b71432e60bd48c4fc7b35c56c2d45f45f55b2b4fb0b517316b56c7b35c2b6b59472cc9f08f0fb1ae113316b593b2cc5ad3118956c9f5bc24663cadb122d6b29410fb1ae306ad93e0d8aba988b5aae2442d55b5bc0d1091505b107dad6c6ade59813ec1ae611ead9672862cd3f2dd1b)
(k 9 18 0x24589574b1a82598bb0b594114123c20c5ccae8de5b9661412ae778b59172ec20cb72b457a322ba11b2ba478ae9612dc569665583065acb705ad752dd43464a7059857b062ed3914e1554e4ab0ab58439d572860b33ec5a92314304996a55cb3156738348ad95739d19185504ad058ab6083091504fb15656ca527e1892d52304b9ce5996e246166a0823c930970912cc2d4b10c6aba585410ac94a2cd2f2dcfb0a096625c5049794a558a0823d232c4ef09315648c5b9572ed1b3445ac57c2f458a4617a738fe15224639c8110b2942b6918e705957c7b0b3a463783793e12e57c3ed3f03c93a0bb59cbe8ba918a52c4b51552bea28738b555c2de362c49753ec738a28de2c42ba4e8528c097d31291b6213a9189514a27c1fc7b3ec73b3e067cfb2ba918fe58a721754c4ad93f1752c4162918624254b148c7b16516252817452962ada725a839d3f262c684885d9f22941f2afad6ab867cb7b166345a86c44e9f6adac25b89d8166b796a18f2865a93e25d4102f56127c528b59627d85c84896612e17f2cc7f0b392e9f96a16a1fc4fc972ed2301bc56d6127c45cbe96213ea39f614a27d4118f17616a3d85d8625672d46f19f1222ea5f4b501ed752d5672c459c59cb515d2d65d4b16352323c13a30a528de14a3165cd412d427658c5cd6b5048316f0b1a825940f6ad9625284e8ad94a4f8b1820d8f5ac2babaade989f616a2b659d9f48cb746c56c5fc9fa2e15e16f2048f12e0591eca507b27c624988932b616a2ca528f65b8529767d85284f8a512e5a8c29760ae8f6174b52cd5f02946f2d5370c7811eba8bab1a2c965294b50b74c5413f4d7)))
(br 133
(br 107
(br 90
(k 9 15 0xd6932181264bd1022ea08f46c63ce9554a495908f15563d571b12fe4dc5ac3fa461d2878fd08f2656703625c8da1f4e957ca50af815d0f3a41d2878f60573a4af294b190f294295370a548c2955f08b94aad91e12208907b1dcaf0b1967504b595f23ca526423c204fd39c4dc30a45a1e091302288a548c2542552314a3d8b595d3acb71644f8b98bfa723426bd5705d35e2ae2aeb996b3ac5fc62c564aaafeb582456b59d232dc0f212323c5d1328d8b395f0eb5ccbf8afb5e2d6c29fa0ba9575547915757c2fe57cc08f2b58c0912246489d22aa2d6b98c7ac657caba722be1f423c4d304a51bc1fa2e89c9322461d2758738cfa1e0f25fc575573ac56d231370912b2879822e848957264b709915711212356cae9632be748608d63e83047d1742b62e957244bd187175132aa8ac95763c23cc98b1aaa326aba8208f4e4658c29d2af8bf8af97556d171412c657cbfa92529362be3025f491189048aba758c116b56c3049955c132c08971120bfa4657d6b1812fec395d56460857d6b51457c1742691e1b40eeb593a224a5075aba2ba2fec396b26e48d8115b2d6be92274818d5fd630915745749f17f5652346c294a28b59912fa2c661cb5b0aac95718556c5655d4e4b1)
(k 9 16 0x6958f2b2588bd2aaae8a515727c03e8c25e8ab81ecab8c25e8a52e4e918f46c61457cb394a65874962a08122578ab93223c60c9f0dec58cfafa07964d6b1412bab39630cf93e55d732dcf909904894e504504c9aae28a55c9927cb306895e05b9612649f67d5b01949f2825f4b10b328a9c84c996af9a60be962c3856c539620b156d17099574181574652fa5e845c5d117224a505c9262c659cbd05d29458a82748538c10499728b9413f455cb39630baab609b56ca545c50499185574cb0a08fd0a55d56315d060b1e69c8b95d5ccc1ac21b361cb195d5fc5953b08b0b2936584ae9322fe0c114abfaea64c1cd8715d585171a2ad82cd91155574b285d58b059b16c1993505572dd0f03f86f67c758910bd16e0a563d556341622459115f12243d870c3ab2d295515f2aac69320b10913044cb4a19aaaaba2364e4d108f1326340b743cd8b162eacb96732c13e23c65ccb63c5b99f5ac29459d5509f5cc43c6c5750cbb1ec6ac674a829183065cceb2baab8d10b122e16e68a7203fab6514345574e415b43cb3584991411172e4fd0b995b2c657da515d55c2b68b8d2abab097d304e7))
(br 105
(k 8 14 0x13e16a2b22d656d452bc1325a97213eaba7206c5412464c9721265783d99343c9f90e326578c994e21e29d570a75acb114114e0be99a599f22b22445a8cd4dc16658ab64f9d20aca7e538ad93e8d8ae93f0419d229d730f116ab38b193f38c2d4ae8d113f38d5b18f04dd6768caea7e58c1225a8d156c18f2e4f955c12367d5b5ac8f1930915cc1222cab3b1e56c5956b23c29c2b458573028ae6aea6e2c230eae8aeaaeada1e2ba5aca28c8b1a9f9665b85d4b0887ace4fc62d5f2e6558be973155166b59572b64f8ad85d55b2ce918c79932b65ac5f5672cc48d3f2dccb)
(br 101
(k 9 16 0x29c57820c8f15eaa8478c9ace15e4389b57c08f57c9f93659c16aaf9670af074b162eab388f57cb1b26a092e2822d52304793629c56464cc5aae17d55d7315759459d5509b04daae23d7d15e3362aebe92e12eacab61756142aac293e13ead8c295e30a12ead91e0b52fa7482791e59d9357d1702d5752c62441365aaae4784d94e688555930e9614ba89185549764c2158559c5d56506256764c64c4bb16ab8cb80aed1aeac996758d4143c14a8b94117318f27ec589fafe07d5ccbfabe4d864c1fa52a824bace16717b555170598184a75d50f17523ca5246b38c28b3aeaaf85ccb394ab1a82428aa941052abe5985388bb26b3828257c971741a22a55515f504a561458cbf9732be91891a7ec685755528257c9fac255827c56d55047ab6328aaaba8784f9172ac24455c0f62444757caa8fa7882ae15f68c55c9b56d7d45c7882e42fac4ab68b852932aa92e2be17557c2449f097614316ab9632ce23d0f2942f6342c5aae31eb99670835ac558a52cc25c62c47aea2bab596748d4108112e09123c5d52306047d25c5d04e85543c184972942247f26c23c872d4294ae82d4a50a525d551e20b52944ba825397a2e627e68831e4baaa2aa4d96a05158b63c4bd735542956327e5581d252ae610ab3858cb397325d930418979853264bace2ce12e97ae659a8230a08f62c4bac62e6bf8be868ae61175cc59b26166bfaae052afa6245d452afe25d170a534423c3b97f2d55b43c11ead967199122688b3a8219f56c6957f19f5ccb38bf96aae823c2fa2448f59d9f099091091264791fa6357f08f2d56b48cb7)
(k 8 16 0x554b094102557b2ca5baba878ab95b2464f8504b30b729cab0b314a14a2b44fcb129c0beaae564b2a1e3c4a709b959524ab95d03694a1cd672c45e94e5a856d0f2be16aae82c4b52b25ecf12bcc116511712e15961ca70af2d431ebf95f5742be8b91e6095609b2d461c5845a9674fc1d49faba17b1f4af4dcb738c4dcbb1ce0b31322b41bc5a961304ab1871614dc5047886f2cc2d4789825b85585894e758598c117b18357cb185996e166b981f4b70b723c564b356d390eb05996e24cc1136166adaae7385982aa5391e2bc2caaa9372dc608644579650a71825a8ba8b52cd2f1572b50f38c4e457c979632ce2b48f18246c25eaa9412dcab294d1))))
(br 139
(br 115
(k 6 8 0x17e9fa5e2b2608498ab2b2a19570a195ead8afb06afae64fd7350c5f44eab64c85a8458bb63cc109b0b0b1e608ac89b56cfd35c35c1614fcad50cd3)
(br 91
(br 78
(k 9 16 0xbd15f5f58b3e41fd2316b23611b48c98b16498b98afb165583a4ab88b27d5b2fca1898857cfb167574b89752c2c187cad61393e491abe4fd8b13113e2727c93f5ccbf0f927ea19a6167286698ab1f617e2f5311734fc10a5f94a5385d4ad95d2fca08b12864d88c92316143c23cb399d2fe4e4b0abe2722e6a18b08ea5785c857d4709155457d6f0bb59d231231550b925c43cfb1ec57cb556c48caf8a196a9f85e9a516a98b1214a1445cc3ed5f0a39fa91891a1e3c89f93134c56cbf07717d19433443cb910f294790b925c2bead97e2184080a4bf2463ec7916c5d50f294348af0a51f48513f5849f0b995f2ce0fd2eaafb2655ca50bdaaa2ea5bcb9aae08f17eabace988b7a46a088d82aac692243c5aae62823165bc5587917f2fc5aaaa1595cc312c5ade87a622c24b82d58b4fd2f32c2d4748b90f21022be488308af9225a8879722463ec56d0f1a5891732b21bcae891ad62d632c7dabe24657450d552e62d632d5f131286294fb63457d612b64f862d5f13159c9196150456cb795d15b2723f8ae9221395f54531a172b09f211b34c5f8af9613ec584a087dabec694503dac28783983b95f1ec5d83d95f26cb52c4d7)
(br 67
(k 8 12 0x15b2fc2aa559192443164b8b50b0ae62fd2f2c2c59562ce5d82acbf5ac1554bcb28cfa82529233ec17eb28b156cd102ce8da46246b595b15f09309355c55b165cd652fc2fc9b334254b58c593f1f253862ca715eb389348d6b27e306ab8a762c1f225cb5b16b98989f6097246c597312359c9fa365f8b98514489f21f25587b57ce334c2b6918adb262c2b98244fb17e2ac988568af8ad95e488f617e176b392ec48b387eab655c62c9b0915ccb0aca2ce19f5ccb38abb169899318b2ce64ca516f48d410b996716b57d8d0fb17e2ad3105d96a9f8974bccb)
(br 56
(k 8 15 0x48857cfb16b20c3ed6516b6144d94a16a9f8a2ab614a9184b92303ca622fc9f8c6a460ba1944189897e488ad9312464b9521311ec9f83d92e48cad0ad92243c1ec1749120c2449197e5e84788516cc984192256cfb09148c20d0f1410a75542146949157c34ab2ab65f82f65ccb38f648d4109b5949792e13e2ae4287d90f4bc614c9885504792941933ec7b27e0bfa1e2e6af8ada463d936294b532c2ca1652fad48aa0fac09310af9622b65947b294b504d91938c918b097d3027d85955b2ba5f9552442fc2d45fabeab90f3043eca184f865a460fb174718751ec50cf92441224f9651f22c545024c5d2445389f17c46cb583d996122b39431ccd3)
(br 45
(k 9 17 0x6149117b1dd732ce60cfb2d62ad2f07db265ad6513932658858ab65288c96508f2fd3f13948c5841ec4fd650a74bca90a72144d85d8a713656840848ca912e3e97a1764fc5049726459c59d312be25e2fcaf9c610f4c44fa8e12e1ed5b18b2e69f8ad874afe5acb3a460ad4c4a724417c8788f0810790c23a55b17623c9f0ad8989eeb284d8862ecc68d22ce1c62e63a58557c63d4319308f59cb9aaea08af8e314e2be43caa8c2973504850851c618f5ccb3b0a57c5acaf9ee2ed8d27e9794a658588b29f218b3e49f13f1ec162d2a6248cd30a705cc32d675044d9560b2b16bd8a0ace2ae31697ae6136c196b2fc19f29ca193e2fcd34c40a734d4309795762c55cae9732beb597e26cf90cb48c312878af84f83f94a5f8b16955b33413e5a89515f2c45942ce5ac3caea588bd1522ca5aa6214727c2a53f131254498be0b13ec878c19732fe5a8254d32be9f8f616a2fc1623da1ead817a4f92213e5a85a92a2ea5488795d0ad906ac94709134aaf962918b289c89cace56cb598d2c2548b092a1451941e45d12a28648962152244bd3e411eb595f2b613e13e1bc5d07dae65acc998b28a0de5aa7227e56cb995f15f27cfd06926d651472bea08a193913e7c8b296707da8651d752be16a9c8749b156cb1294d7)
(k 9 14 0xac95f61459458ab62ca9183ecaf8b538c1a452849883244bf09f1d4489f61225e90f5842be489620f61a41a4bd1f22be5893660826cad84dabe048982af9165f8ada461368799a06f24413ecf83c991244fb0c5abe15f5ac9148c1627db1a0fe116b597307f56cbf056c793ec5f9fa14a0de26c9f0a51222543c8f607526c0ca578f62ec1ed5f2c4b50b284d9892d55b15f2deb0a1e6b82d47508110f2e45a87d83d92e48ab61222e5310b58e92441d4b548c1fa5c89f157504214a08a09fa488428b28b5b0a48a5e04f57c5f87e93e4bc79294cb0b905792a20c458970fb244b10ab962244850912f448c7534c4fca28282b99961a6af92e17b1ec5845049b32c688b28a51431ec2ec3d83d94aaf9ae14e6996a0cb6142bac4a7e0f626cc11432ae7ca3213132cbf8c59ae878a09592ca1734bcae8aca8e2caaf847ad6c283f4878f22ca09e18cb1018c8f2c47b060c7b57c9b2d42865ac7b464189584b55f4c105ed6550ca385aaba988608d33e4fb1731430529a235daf0a09aec38554b2a622944dae60c126c304d718532d5f2d43e45d83e49b3043e56b0bb25c282529968c82e6539961964d829ccb62d0f09794a0a523c2624792214a1eca712e658f904891e11e3e8af9362be574b0b5e16a3456712f29cc116516221e2449c8528b12d40ea1f561594c116b286988b09393e4d73ec12a2e4538913e4d30bd8f)))))
(br 124
(k 8 14 0xaf9616948c97d2be2ace31b42ac910a755c879820bb57c624d291ead84d97d5ecb99672d618d27c2f452936af9d21222ead28beab6594ae9612d66082b45d82eabd98b2d656cad24c24ce9087304cd55cbf0c48bd3ec5141fca28bd264514bf4e42c45bc29d5d1624884654326c26d6115b43cc115b0830adad65f80fe4797e4dabe2b6136be8adac23165fc3d883116afa1e316a09d26b8488bea8a2e42864d8ab97e2ae4f8be95e161694489627482c5454e4d3)
(br 88
(k 8 16 0x1674e48f23655cbf28213f29c286bd91e2b25f82ac29557136608bf2b6878608d28872fcad8694bf2955f2827185684d8ab43ccd057b1e16a31e609934e40f63164d96a56ce907f1222d45d8a713e0c65ac8f4fc2d53114a13a14a2743fb4a63c7b46c1ec1fc9916b2b22ce5296a9c826c5ac4f922d284d83aa8e1741eca52d4c13ec3a498a8204f8f624da517616523cb59671a914a136ac96a9c81fc3c8ae9592d539264132bf82d57f57427c5dad62bab98aea8e15d2ed6707f13e2fd5b46c59c56cacb4a5042b2b59670bfb025d55b2d4e948c64cc595b0c293609b6941ecac96a1591949356ce943cd70e90c4a8221ec19732caab94328e2ae2e68dab23223025d5735ac1656a4c9ad630e634c099356462cc9ade18b5bc6a4c9ad6488c7863cb928e5ac5ad815845ad5d5cc3ecc587d98b5ad5f4fc1592d6d28b51b916aaf9413a456b0a2b262caf857ace1d246cbf48cd3)
(br 105
(k 6 11 0x2441acbf55cb78b9a8e13e59cb7a362aa1962d49f5ac2bd434c425cad03897e316b584c9ae32e59cb794716757ccb48c1ae1ae5a8bf1615cd1b1872e6565431192b40ca51c9f32d3f)
(br 107
(k 8 13 0x13e26c7f0c12443a43d89f0e957d8d19b13e2e9127484d996988a1936c78d7ac2608acab62c2136584cb2722b26241f49f07b294e957c1bc1323049b27c27c3f8279362aa1364f9d231a2364d8d63da465a83a44c4cb13150c9196aa08564d2a7e16a60c9b1896348f08f1bc27e4d88f1ec2de1ec9109113a4c93e8d89f84e83d9322244f8a0952c684f922658be8c7aaa14e2861749b13e5a9827d8264af8f613e918c798227ea1a3215f2de4d89d14e18926cac95d1895541363d84eb1224d5b167504e943c0fe8d85aab65ac5ccb5845abe2be2d49f09f56c59d413a4bf)
(k 9 16 0x56c9f06526c59d411592aa13e47965065214a0a360baaaa4593f1312ad2f2fc29cc10bf1561a55645ad8f2ad6b4c459d2355448c4b8f757c2ce9195f5f456c5f4529f613e13e5f9315544c4ab5ec5ac64cb5af68c84b8b39474c459cafb2648d4116c246418ab15b2464f8970bdab65f827c5f48f12e7d84f84fabe23cb095611e418c496b2be5fc4c52f2c25faaa04183db12b596523c31a4790e2fc2b62d855a862fc62c9727d1917b28e5bcae95f2c2a0922025c8f3043165fab68c829cbf0c49652d65f85f8870bf23c5f4972decdab6aa85ccc5898ace2ced092e14e5fa82ab81ecb2b260afb1247ab62b616f694ba9813ecb9a7e2448c99b2be47866c8f08f504aca621229184795f2942e62beb0a7e4c49190e25d8d01ec4f0ab17d5f19721c5bca71310ab0aeb28bd9432b63d856c7b48c4c54123c9b09b2b6584bf2d414e18f5556f09f2deaba620a559d8518557c2ce57d850aba820a755d554c57b18b15959c5bd5f64c5bc5641747b12f294a75cc2beb7857d6f5d5230cb9735d4aba8e18920caa86249b18927c6517f2d46949718917d66cb286649d25d5705f59b55cbf0a512e08f15c25c7b26c5f9650a50ca2fa555bb13a4faeaada1e6586580ae4c871614b514e1672be554cb2ac4bcbf0b3b0a156156c2aea2be5fa82055855aaa2ce2cec5a1e6591e16a538b385058b306282b997b55cbf4c457d3f043c2fecd9612be5a91e658594cb2fd5b06f0538de2bebd8913ec0ca38859cabaf6594a743c1f41c5610de3dc43c0f64dabe0e6294a723cb510e12243cab304e3)))))))
(br 124
(k 9 14 0x16eaba3221e16e464918ab57429c59c5d5431062be3dcb32dc2dcad246b585d4b72c22d6a18b390f3a456a8225e0b755c978ad9713a4166b5982458b58791d22b4694b705ead68caba2d62d65b8919572be5ace91672ea97854ac2a097e668c18d895b2ba5c8af95209b28e8c851d632ca5b85954139d4317d0a52d6b598f62d755042d64593243c2322e827c912f426458acaae96eab857c9da1e07960c0f249a76ae86345fac6306b196e2c29d9672ae16eafa1ea082655f2b6b59d20b72c40fe5b94a0bd265871a9162ae82643785296291ad69c8264b114712357cab8b117eb58a18295392c4ba875ad6244fb0c4a325956b2fe126ab9223ac1e4b15741e42be7dafa5748c90f26c0fa7d85947d96e87873aba2beb5ac2609ae1722d62ca5b92216b265450ad8ad9725bac218f5ac2fc35d6b2e64f8c186bad6b28bb0b9b0617eb5ab62fa5d54355c1d44f97d1222245f45f52306110f24d412d60f622cb72e464cab8b709f5f49196b2c4e91454e4d3)
(br 145
(k 9 16 0x30e58c306ac9552d419f2dcfb09b2d55b0d496a1621722c4eb1590fa5a96e16a4caba2c62e422c5aab23062d4b734416ead9a69c84186f11e2825582e6a09664f8bb16e09f2444582a575504bf0bf017e4e8811bc2fcbe8c2aa85facea08598185412fc9f3a4132b595d09f0f61ce2b6b296b23c264b10991552043d96e5a8132329555ac18427d6b05516b564b12d431659c2ce63c4caeab98c6b26aa84d9750b55ad63504e915d0b12641064c84f9f6cf8b18baae6a088c8b2a8209f18b26c58b62ae8336c297f57555244264b384c9f61321224faba1f609927d6b554132ae97319717eb1a82c6847823d4108f1ec5913e2822b62444c93e0c2224488f64d82fe2655d1ec244b19735042e662d6b27ca38de139564264912c4b546cd705d56b18b5bc56433eb2ab62cab3823d5b166b58b7a824c8b3862d550b113e4c8c5a8248aba8d8244bf1ae07b26c8d8b326459cad82aa722b22b29c932152ba91e10e11e6b9392dcb534c3bc5984c96b0fb55427d5d07b2d611e4f96a15d1942b6478478e620cb52c424443c990b2a365fc575392ea5a89f9633ec9b35cc113913e13eba851caab362722aaba93e3282449f46420d9716c3288610e7883c5592ba554910aa9d64293e10e0fe2ac9f15909f2b2cd9e23e81720fa7893e3f8302c593e34c419224cad60bf0fa2156b078ad64caca0bb27c2b61e2b797d27cc685f43c5592aa5749f5ac912ca14aba80caaf84faaaba9650488bb27c43ad6759f61d25d45d4614c798b594d19365a85740b768c156cf90a3f90f59d750c58bf31e8d88d8c5adec686347f18b2e65f85f96a33231e2dd8b1972fc65dbb43c215675d5630214d18fe2d57507799f55415619a47aaac7b1a197132aa9652ea2eac2868d551a95c4c296562d6f04f838b1a0bf20c8524413ec595a5d42de4887f2655d5ad4132cbd)
(k 8 14 0x1662622baadaae16a56caba7216aa182b4ab0ab10f23cb901ad134bc5fc51d4356c9f95e10f264564ab0af24cc10c12ac5688f18311e37b1e0b930456a8e156ac843cc1272aa8ab27660ca0a5e13b0d64bda12b6ab93213223c569622be5849c85aa5e16abf85c94550c932cc21e0ead096661413b2cd5711e878b515e17458b7a136a295956c56d3f2dcd102ac34982ac97e2e6332c196f126c59733ac9883a8c134424c5a8b13ac988c10c15ccb72b613b2b62d4b32655d1411412ccad87585aab6ae8aa8878b561c3acfb2ba60ac209f9f64c8d116a1a231e5a982505430eb1611632aebe98216a33eb084988f17f564b156d3909f0932e41525b9f62d42d4549021821822d55d1361822cc5d89b61c2be2a45a966c69321d64c5413f4d7))))))))
(br 126
(br 112
(br 145
(br 82
(k 7 9 0x38adc98132a5d4a90216d2ad22c6604a932dc10548b1a82658d7891175504b30b192a5399e1e4b3ad65495f1725a8b4a82282658a09752842ea4a94e63815e11e589f608f2c456d9b45ccb1371665a83ed691672fe4fd5929c14eb986585aae6ac8598b396aaf83285a9812455b33d85)
(k 9 16 0x28e57c7542163ed5f19156dc50ba07b1622de63d4132c32ca096e22e2ce196b78af504c70a096632c539863a9521960cb57c5482298656b0a0cb15e3c82bcc3604624d480f265a82d89812c41e46a460d81282624a131c2cc53823cb11e4cd0a099630cad5757508f08d11e598504b32dc584a70a132a694c28af8b389e1fc9d83c916bf96e159276bf8ba89dafeaf8a0ace4781e57f15f6bc4883c891584a095e598ad97b0d297523c5d4b75bc2a42748f57c23c10c35b5e16f6556715f2ce2d22456f35e5058d1692826bc48962579f61a530ad08b18b9a8eba8bf8ac81fac67d95e5398616723cb90ba8b7b2a50832a1ed6f0a16bd5b16b2b62855f1950c35a5672cc1e45d4ca9429b858cb38d59635bcb35045bc63d672c62bca731c19415eb58c4a7e326b18b1969282b38b19612ba152724b4aceba94e167186278858ab29c146538a92341e4589222ea30e152b1b2aa09666792a2c25745b8564a723c312b396616711a5055d2bc1fc58d6f17518f58ca70b32bc5bc5bd7507b23642c8f11b14e5795f59c58431263d5d2beba86b5612740ba976caadeb182cc538f62acaf4dc6b42cd6f1811835d467cafb0a6548f09d19523c4a8a12bd5b31c32a32e2b6caade166bf8ae0ea2c256c8f0c72cd5f0ad91b2d6b78af8342625af5755b23c2f658cad91e57cfb5d42c2255af1af2b65bcaf8ee32a5082c55b0a15bd6716b0910a6bf8b39731735bc59c655af56c7b2cc284ca86bd6f0d79625855b3ec5857f066ab62b69d8ad97f57c56d672cc8f2bcc31af16b326195504b729c146988b314c5ac5f0a0ac651c29d6b1acaf8c9853ad6418618c49852445d4c496b504584a316115d6145a5412d60baba8358c9a162bac48c490b5ac1e41e56310255b2a53ace06532a4786048f2455b33cb5))
(br 155
(k 7 10 0x1592ba9f89f93e14eba8bf8a716a294af14115f185524b534257c57d8f2d471464d8f505750b531e1e55d0a715d2d4a095e63831e598a50b529c29ca093a639762b261c614ab95b30e5a8c3852aeaa0862cc2857ad25a95b574d7)
(br 125
(k 9 14 0x2ca5295b45c498adabe1592d657c7b1ce09f1469f84f8a32944b89f8b2b1e56c56ce72761652b6578c2aeab5857abe3d8b20f631e594738b9a8e57cb5a7e5a5612d457c32ab98afad2d095b0c3823cb32bcb556423c11e59864d872ea6155b57c57d7b24c56d4715d1662b658ca391e59c2d6988b7ab66b85652f25c6bc60d5b0b30b3564adade1595a5672bd1b30c2d43122d47b2caad82b4af13a0f22be5496615e23cb392e6181e45193e504a51695044f95224463495051ca563ca30a32c6508c483d85293e2c96515b584b516707b56cb08a327451c4c459ad62622cd6316959c59c970625af2bc1ed6f166ad9868d82d2a094a5942946509d15a6186196a5d96e0ea06b2bca51852d657c2e6afaea4e822c8f13e0a523c5385294927c57cb727423caf85d93e50b460488b3a92af94ac68dc969165204ae95a58413a1ec4894a2be5d4752c42d62941412757557c5ad450b30a75ad6545c6042957530aa382c56514a11eafb1e1732be6e4a0aea2eab48468baa82604c489f29463d65147614652a4cb)
(br 115
(k 7 11 0x2c62c438cab8adabe2fe2b2ad81d4b357c8f2d42b462c6bd5f0598de5655b1af07b38d732d4cf0b195b2d42d55f35c16abf8cf61c2c66397309335d4105fcaf85085098e4991e172acab615a2864799e2be5cc1164788f5fcb795f31d5b31613a5d842d7315956ccf2cc2fe598b998b4fca181bda12b22d55b35d17)
(k 9 19 0x2b24ec6156b1a12b25acb18d7af6638eb0a12ec31ccd0d1823d756bccf0c19661a15d5af31ce3042cc719e30cb59660c318e574b33a438d8b5cc117624c3a92564b48c3b0a30aba85bacaad8ba8c4aba5acc383463d91e638af0cf2ea614b296b2cc5d4bb16e2ea2d61876b5592ccc359c23c5acb316b0b0b265a4baab63d827c3d96b614a515d15d63cba82eb0a30aac8ae9852d2b585d414d87614a494a8585286147b16e3caca6b82bc63ad24c4ca8b18694955a4c898932a5283c8988eb0619634c4758ea548c7ad2295750eb0a394e2c629d8f0da9752cd6b33c6184e85d44eb1e294b594e20c5098e0b2a92528a497331c5784eccf2c65b833cb29693aa2dc41952baac62d2ae85a57519e20d5710b19e2dd7363c19ed7a8e31e31e63abe71831e63a620b1aea64cb09892cac78dead66786382a5753126794a2eab4ace0a531c2bc4181c5d55d4cf50c12a2c65b88da8e67867ad609f63c678ba952b482be4a9932d2c7865d5d5ac7b0c68af57459d754c4244c98106caaca6340f2c79675d4635492a4a535cb51470d798f18f095654cf5d4c18658cf28eb9aae0cb63c5ec63d7533c61c75a8eb085cd7557c18ec98cf16eb38a397516e1a32e662dc563c1ae4ab4ab48b485ed4324c5ccb3863ca932cb759436ab9833d495d4525671912920d72a5c159415f32c59cd72a44a8c75a4a525d410c9ace38cbf86191e0ba15a2dd650cf1670c7aea152ca99e598679c630c950ca96563c5394716e19ea18c79c60deb396a0b29631c65496733c57ccb0b3286638b38baaca32657d8d524a5504ab)))))
(br 102
(br 121
(k 7 11 0x169254a1694b29750b497f0b7156b28c593e5d55d4dc2ba6b8c597308aa396b25447ac62448d2d209f19e40846ad65986b9d6a096a08d33c5d4b69710b356595067ae659c336b89aeb58b59c518d2d2d28b8965654204b8820495664a4aeaa086597f2ce619e208b2cea08a08c58469962855d3ac14a255590caac25954103c8ea2ce588609822e4244b335eb291a05992a2b44f8f2ca834a5882c5411e4755d55d3bc26c658b32d523)
(br 133
(k 9 14 0x5145d4751171962345b4a124615929cbf2825284fd5d14a5c4b50a50b697548d5f0a55042e29195f2d4c30b29952ac2f6559690c15955d13115f1629f8b32d410232a2e653ab22ea69c5a5650912d55d43c15d234b296a61d5f33c57c594594ccab257d871592ca4dc5ab2a528598b286933c1d4b105aa622cc31e5a8e288d254cf2042c493053322316196b3b325b4ca9570d197558d690d7166b2862c595696641aecc9675d55f2954138c5aca0809533c455043a83a98617eb5aea0ea23433d711572be5c5752d419eb8833d732b661a8a05999e30c53b0e0812ccb8a822ceb5aca0c355c215590b12463049f9455c45c55b05a858858ace2ce2ce2c91a53ae22245c4468f216485122224b317e679210cf067aceac92aca9e209f2cc1ae6797e16b5845fcbd8c3ae62e6b5ab203a965175254f16555729c17f62cbf0bf17b2ad370bf156af82dd3717e2ca608b15a448c58942ae826eac95729ca509f0aead656c254528ab57cbf0918bf5cca730c5cc5d56b0ccacaab85896557c14235cabb32166b294aa08bd9710a955c2fd5b0951752ca548c5ae2af8b88b8aea594ac85fab6458162b597f2bec383a8b15d55d1372b65ac5756917f56456d6509f57d3f2d4eb)
(br 103
(k 9 16 0x2fdaf4642be2dc538b50b5aba16aafa46294a097ec5832ac596b48c52898a8e2fd730a7282a18529690a52c6af8ba887aca10214e5a4ac891234564afaca5a828d0f08d31216a58a3252b0e1672ac59d1904907b12a3c8b1232244908a92d59506550f232bd8bd98920458840823cb12e6ca82d88f15757cb491a5a856d0f2e6162b4acaae8bd88d0a4ada528b38956541221e48d18763d61171152b18d0aba10628657a8e0deb3b2a169194a52d416a0d096a4ab2a40855947195204a918f2c42a414c14d7b1e411e5a90252aea1432e659c55b1e29565504e30a521e3365f8a385854120421e57c815941ec478de14120423ca9294b50af94a5742956b15d234909d66b8295410a715d08dadec38ae8a55ec575731872baad846852966b5b4a0a71875048d1412d6418c79872f6aeaca19120c59d4116114a5747905bcb391e4a859aca1664291aca8bd99d2c20b894a61ab6594aeaea9184796715d23463c575952d6332574b1514ba86b8b31572b25c4a494e2e22e2ba859a9223cc30549492d6baa8252a327780c72cc558a48d2a0aea644c692a2c44516b514059205752d430e598bf08908910a408448e31230ef2148f2c54114112316e588524891621158729c11e0b26b8c3966408892d45ec2d4b11674856b5942be346b1ae22e2a4859ca704096e2ce2c58f5040f6598a730cb5aca0b312229c5915916a1de0f259865504b5aca428a482c80d253ab2c39412d6d292a5148d05a86b912408448ab8ab95b1572b65a9024aaea12aa285985a9670b38d25392a10accab20b2214448a08c31bd2d42d4892056524210a62c6b96708508559d5904096aad82caca51571654f1)
(k 9 17 0x32c0ca6589b2b652a1e2340fe5295b2fc16457d5b17148c57d3f2d448cb584856b0baa46a389097eb9815d5d52327c478bf17357ccb0bf0a11cf2fcaf91ead82fc16e5f8af91e8cab65fc57d732cc3042825f826c813c4751232841941755ccb3942a08598cb16d5cd9917559d5f17556c2fd5915f282b8a46529451870485a556d5f2822b63ad7302c6294795d57148c524908918b20f2528524a52442bc4791a5996a748ba8ad8549d63c827c6f2ce528379822e62b6294549571bc2953b0c38deb59662e62545291a2d65d43a9453c41e42bc23ca52eab4843947304b38c18c194a9882545fd6514a9d89dade59cb98c896703c94a9daf659a1e15b07514a59b060338ea294b35acbf0ac9690c11611a157479255a515d2e62f6b395b2d6585a125478b2a1672b6c3856c8108b244f1182b28528ca8bd92aac9610b08f2ae8254b0b2ab38ae831c956555b0b095b20454aca578a395b056cf10f240895023cad0952cc795747503aace0ea5995219956c1bd712957548cef30c2425ac598bf97e759561311960baa1e3a823d5d08f56cb38b58b8ab64382d6ad9e208723c8d595231731d643d4516711e529de2844645d4878a08baa8a2945d50f1e4468ca9452d6789de5998638cb1))))
(br 116
(br 115
(k 8 13 0x8d09f0fa27416eca9574c4ad8de51c302caab24c85646f57cc2b0ac2b2aac8b2584a484596ead8acb0a30e5cd3127eae91a0a4ab6d08ada624fc752d40b72d55b27e614a10b8985284ae891a820b1a46ba82851756c7528a2be574524175851a116f265952741327dab224c91966246c293117f56d630988ea48c1d55b131172228ad82a82a9491d49b1724caea0caab259851cac95d2642659556caf2d4c706b8fb1d435cb082bca4ac21491bc1bc584af38d5d2342e20faa4ac23a85747d2c42c4bd8a48b156c0faca985174c72d4c10ad82cc792b455c485472be608ea1750973ec2de7d95f304750b7a464d891891ab6564b307535cb504c96a28446b0a514c3)
(br 97
(k 8 14 0x13225c584c108d6142d4bf14216d2ea167484a48de30ac69712d4a50972b65cc2cc4bb0e304af96b15b284f113103c96a52a821725145c5752be504b117e25c488609423a88d15b17f18231a4b825c752fc58abe18228c23c23c971932bc430b3ab215eaf963634102468a12c4fb05f8622ea26c79504a50598fe2bc5d4584afa923a8478af0c15acaf8b704588a9196215e2e2478189496342ea919365296a6580fb15f27ca10484ad56c58cb119528e27cb796328433250abe91aea1e22b5411d425c598f115932ab9941059c556552304f8acade7d825cc1166b98ac8b78908b8adebaab6918b3a823a8242ba9590adaea2eab89823aabe15b2de7d8adabe284b12d4c7)
(k 9 16 0x2b63ec9184eabe3d845875234a08878bf282102ba8565a561421e5ccafab628e57d3f1812ea918ad8b990f0c6a382a96e17423c11ea390e26d23614b52c410a284b127c326ab9591670c9a8256573524504578b528eaf95b0a395f08795e34aafab230250b0a21e17330a69559234614a16642d4285732be23464dcd5c45c5412c4a503d88d08d56cb502755b2d50f282141196af96b2b6529ae2b6089664a08ca90a5882282ba608faca83044e96e2e815b57595195614229624382c40fa58a1ead9260ba4f8ad8b10b1304162b89495d44986093e3a85c959264b531c2945242baaf83a87d5c4b12d45b811aaca1e0915ac2bcafab25a830aac857ad65a8a73c41225f89f14e918989235041e2a290208d30a2b28b95b2c6292a0a1e14e918c6b3215eba8bab0a504524a092e30a30a509672fd170faaf8ac857abe5056b0ac8c4a92878635490b15d55f0c98f2a085b55f484b529448c5a85aa1e16aa08ad9230795045a94a5b99618d2d416ac68614b55d5171895ac2da614a4959294294baab611a2e4608a29425395d0caab2524614c3abe185164a495d2dcb508b94a498508b52650f0b72b215929595089182aea6e2ba2922c6c694a6541d458ca55d54135d0b)))
(br 96
(br 113
(k 9 15 0x8d0ea578ad93f2be5847d594284578ad1621f57516318e2c42c5592d24a8ba84a97558c1943eaca16330a4a9752f60552c4acacac393212a0ad98e2c4ac8b185d6546bd612545d45d58f1956947569c1d42bc950d79a15d47d5ec2dc63c5b8de31cacacaae89d8bfaba22cad832a2a8908fa4681f5211163aac20ded1824c7d31c16d5a52112a08f2da3188b12a579621870bab09725a88785ec9546423c564b9ab255d8f08f31632ab3b4621e68d6310f2beb092a17568c14ad18c758d710a55249096a2c656c295651192ca254254992c4264464a568c57cad93b2c668c254b116d2d29096a058b2a162b28624950b94844895f234b55858709516a18f1892c46396a35e62cb392a33656cc7aca8c8b285a85ab024c4ac91ab48c785ab165ed5f574cf0ac8ea2b24a8a5175185564564a51595945655f2c2c3814a37b9e14a58839c9317163c524b709b863abea494a1316155968c5640b164d59254ab921654b50ab1622b64ecb197b18f5cc5cd6506f07d2c4b515916a2c55f39c2f62acbf8de16a498b10bf98f5ec31cb52ca5b85aab29b82b25ab4a15f2d5850c7595695750b)
(br 107
(k 9 15 0x1473bc14a9da1e5acf11195d44a88c94a2925a858d592ae878de0ea2d55f0990f12be3a8a52d66382550f584c305a85b91e57d370ae9692dcbf42c21e4a88c8bf1e2b28758952d457d611191de5299e0ba1321575fcb994335e46aca195186b182e8b991aae92a10b5d4ab8ba9735742765b8eb286b28ea2c64dc564aeafe2baab9432d42d20b715450d8f2356515d26e2922e8a495d5fca196a17558c5d55b1215a42a4ad8ada92b283ed632ae5fc9d95b5747579456c11acaaba27656cca9860b69951e4752d2ba8235a55942544f8b718f0fb27622cad96e3a8ad93b2922923d95707d172b895d234b5584e702bd6322c758342aeaae858254b509516aae816a3aaba5641d565264498ca8b095d2d4b282d4ae9596547527c5748d4dc2d45947518645c2ca3aa6eb48cd8b5aca2b2ca85aae6788234a4959614234d6aba16745c0ba5a85a91aae8c296915d2d56b5942ea2655d0c7aba468ca2d622ea48b78c798916f595af13e5a55d1d5190b59494644dcb5294f3)
(k 9 16 0x1d427ca70a72945a8b28750a12945ac51d233bc48c770a11233bc870d1abe478b994e6184f82ba2b6618b50a3b2a7d92a16ab283ec952dcb104992a12a12a7db0a714ba8908ac87b05fa16ae858c573ec956541f65aaca4c87785cd0f0b511935a4a95f5740b543d5b2be5cd172cc6542cc1f55f2d4a111750c1125b87d07d284fb17415d65450b4a16630c575cd22e90a624a869292734fb15d57cb19f63acad8ad8a385c4c356cfb48ca15d45b5651e21663ec3e9170c795d4c4951812bab2ad232a2ba9b8bd98f07d56c26eaea4659890a8613e25c3e88912331e17148d5b28e1ac8f3ec1862b643a46568918ada625f96a3a9ce294c70c585aabe32eb5a46232ad8254528b5a322aca70b285d14a5396ab981612d52362c1625aab61312d5730b55ac574458b996b4c49514a5f8ca96550c48c0b12544c88b23c11e5f9572d55b08b5cc5942d48f50ce70b591929cc596716b1cea19e62ca1712c41f4a72d40e6588589676549517e7882e861d8f16716719523078ace1556b06946548c1b463c654647d59465460459ca398f65459c8d2d68c8b397e2d610e4c9e20c332a4696b043b2a4ca462323c4b49851749518708b56c34a4a971564b384ec8f2ce152ce854aca30ea4a3214e4b8639562fca53bccf)))
(br 92
(k 9 15 0x59d8545c62c30a5791aae8c9852b0ab5a323422ba28e5658515d2045ac5ad5d33c5c4678b893e52a325a81025a858d715ac0ba15e31e4b91a8daba8cad215727687811a5982756b26e52897464f316b15d46448c45b0e18e2d65752311918e22d751e42ceae89d88b17559d2325c166b59472462e6ae9872ac59c56d2308b5acbf33cef13716f5ac5ad0b0bf2ba5b822c61ad62fc1662849f17eaf8af88527e5d55d0c32d4cb15d16a6382156b18614a538af9872e65acb51471755ec4c56b02c55d57cbf09fb165d4cb029d4761c2d6c5a7e27eaeae691822c3e94368c5642d4adb4a50d870b89ae50d6b16b1b1302ba8b70b5b76c3aba8c99e758778598589612555b11750c5a8ad84289788f2863eb0e2b65a8c385ecc395ea1a2e2f8c39732f65bc2eab9abe2baab96343c2c65a85ab0e16aa1a7613a13a57cb995b30c578356af96655d9d43c8f16a4e85f15e598a156c564c7a868b821e2298626457c5d5d456c21e284b568d631752d235626cad9751e4174a10ad95e0f235e2eaea5a8174b515b0810ba5ab5e4c450ac6ae8a181f4604990b315e5aaba2f8b7594c70c692a59442c316af97656d1715b1753164ecad92e05ba765792a12a594a3163145234ba9652ed5d16316330e9d95b30c6b40af2b2ae97511481159132b289d8b095943c8d15d2ea594ac8ba03f9021ecbb63c61d472d4d739c56c25d5f17e2be2645bb0e095634b28ba8c70c75141426393216931d655745645d4ad93127e2bac28ba18e18e2e9021431ec5998727ed68c3aca0f64696a738468c793b5845d55b0931025d55f0b1a62a38afab211a57c58d2f2945a48c8b6abe5656704a93230a42825ca7294244564a759442c57c595594bc8d94311b584b561c39c2bc2bc9530e5d50f08b17512a59459cb125c2c44a95e2365d44c98e8c8d68738d0b5a30aaf8ba2be2be40aca1651ec8d9320b9ac63d9a723655c8d2d55d33ce3)
(br 90
(k 9 17 0x5b84795f27e588102598871364c42c64d8285754dc2822e8408bd95b58d952cc552860ada462cc2055965461531286286a095e7398e03d8b32056315e1364c863c7b1d6588758af2dc23c558b115e1569f9962fce302c9022b6378b4a8e32aac83f86589d91b264b30a351cb5843cb30815a4af8f6236274ac87b166ad8c2a626182745198630a9896e14129232aab9652d617346cc296b564b31d62b2b493f3ccd70615315d4615ad0d496635c2a456d85245651655640b324455caca622c8850718891572b21bcb306b23c591543022a8baaae564956542b634a56c3aad3a8e2b6b59672aeb682cd5b2e65c46b897ace2ce4aab2ca8b486bab25c40fa35d5906bab2ad897aceca8448711431f5412bc3cd3f14339ec386b87d32a8d8855b5ad0d19633163aab99472d612155d6d15759c7555b6557515b2860aab385785516432a2cab2048c8f1adb90a71bc9110a15e154c7594810ca90a2ce40832c870a923614e579121342bc224b3b2a2c8855b459c9518708932c65495040aca1020deb3b2a538aa0e358c8d8c296d2b26042b2155630cb2bc9fb2ab38595952da6058b0b2b5aa19223021442a440865957173564a394e28e25eac8baaae71847ab6ca8fa5884c44896d58c5a51b1631636d42cd1b5ac64448a7e30216d15565122c385ad311bd1f4b6aea11e35c1ae3d842ada302488b6acaad83723e966164b884892aac8705630ba92a2b2b9a362c690aaeca8ba0e21ae27e35c591852922044281fc5d0f661430c4f02da362ce9f8d62c9660b391646c6b04d2cc2f9961021640d44929c04f1643594329c658c29652b2598e2488c082cc1acd716451daf14ec282ccb292165481032a2c9664c8a70592c5710a3b0a30256cb3b2a36ab48caab24a8aa1520a96558130a0911644aab2988634c3952147605ad0b1b7a2c6c0ae22ae1676b55916731656cc69815c59505935ad28c69595247d234cf)
(k 8 14 0xad8ea2f6a08b195708156d9539cc7196166504504eb286142ad83e8ac9e648ca385babe6581572c656d9531d0b38c5c4548b58a7234204a38c317111ab588a167055a8eb194e1752cc5154330a59c5d4c2b8ab585d4b5aae28ab38c0ab62d629d596545a5412540912646196632c30d4511e27e2bc2ccc59430d6185244c59435bc90aca538ca9711f4132c286a5751676156b08b1572b259ca7654655412545502cc95564b2855d95037b165ccb396eca92359458c655712d2a382e6b3b2aac94e30e1f432c5f8a762c14eb898d2da32ac296559ca1ad60a708f2dca3ae25a41572d6c59963bc5f86649132e5ccb328659d655048533cb1)))))))
(br 102
(br 116
(br 162
(k 7 13 0xba8e116e1865287c95b04f9f2294f92fe56cc35ac30cb52fc2fd5d02fd5b1d66194234a2d64c430d5b42c5c4b51c218650aaa027c7556c4498615d27ce116e17d4c45f44fab616615eadae657c9fa1609f31eca8b8ad6186af827cc30b893eb5afa7c9a60c995f0451d62cc3aad6458d330c17129c5a96e0eb15f10259ae656cba85f8b32b6b3986859e217f24c2ba4f94e21632ca51572ba2ba7c96e2d50f)
(br 170
(br 94
(k 9 16 0x1c9574d285d4b50574892d5890b72d666c5ed7d2fdb12b23122b244b320892d41a44497e33250b42282336ad94a31656cbd8c485918915e3096a5745ed9909f25e31a2b659d756245ed6b2fc18f59cb595d2fa3162fc57b323091a98a2e16a16a5082248b14e2d415e5aabe1e22362bcb530e196b5b26598225672f6112184b50b52ea5f4ccac619678878ad615d1975ed6b112ba95d31a053b1ac4af62f6518b559c5f4ccac65fa6230e1e22ea224bf5ac5ad5d05f89f29d7b045b0e5a9d62fe061142be96a2f616e1262f65b97e2d5890624bf5d42345fb32bea2e17eb5ab68581843124786108f31c2cc9b95e4482bc89484b50ae8b52b6368b31d60654c4624611d614a184b5ab606516c3f8eb6645ad21224242528d20ca294812fc2b6224758c2484a10759422624086597b16a599e2618ad97b0ba90a1eccb0f130cc11612e22e2bd8beac609b17b5fc63abe05faf6bfa2ecc823c9f0d8961194bf0bf14a28426c6583297eaf986049041a3658c6131e4856b3320da215b129c0f757c8d1862fa8d8ac8cd97b2fd6b45c1de32c5ad9b342d19612fa5ccc78b5af631eb1a82c680b59635ec5ad1b6c4b091228459cb18551858d2d4684b888582d4d297e61b620cfb46186b38bdb1ed89a12e2b583d8af83934a4f85ec65abe61a2e1c26843845ab620ef7245517b695415d523)
(k 9 19 0x22465840827d992423a97e09f1d4d30751675042058948c18962d9916b18b664c4a460c499648d9917ead8cc9231b156d7105fab6ae91a2425a8484b89962d4a089084fb32918ad92f2e2484bf2941123a816e448ea11a918f2244244448afa460d648c9b889234a508914a2842bc8d08d14a654d0a46408408cc91aea8af85f9663c41d426ca5065af659aea0b51d44690e2be362baa6eb88ca84f95f3422cc5791a32a234a116aae822427cf11823a8b594a1220ea56c8934c08f64d7128429413ec9abe2fab08d899d2beb88698c6a46d08b595e4685c48d0af2942357d2d52130c5742259518d171224484cb2f632a574bdb32468ca84488d66490856c8d1d6ae8ca0891732b68bb32187664baae231e5ad211d42342faada425a84497b0bf2d6908b196b0bd8e31d62cb3253835d932fa5a8c68da16e2fc9090252844848c9f32c22424446d312423ad872ea3a93e2d431a3695f16a4684088d284bf0bf2462e25d45c4ae8b75fc6655f56c9b04897e2341d4b52cc2dc57d372421024846655f2ea5f94a12f1540ec8d175294a70890bf2622cc8d16a294af30d0b0c48b391a918788c68b89e24088d504362ba86982e45b91a37e59a4690ad61210ea448699372343c4988a1204c30c304fb165d517117284a50d894a0af23458c5794a15ebea425a8304988eb234304305a1284684b5574f31751a118908d684b5574e1))
(br 186
(br 82
(k 8 13 0x68ccc856d994dcc32d62b61f2bd8f719932cb8a2e5f82b644abe2beb896a0658bf45c2ddb12cc4d87583c8fe26cbf0eb32cc30a105e912d88792d55f17107ca2e1673e4c30892d43125aae2d8828cc366434a8b8c35ed5b1b116a0b756d170bf19616a2856730cb1a9291861861a4615f2fca485ed231d65088b8f2e48918b38b1a46448810c352430c796c4112188810f22c62fcb3a467c8b195f2ceb8a8216e51c51d49035cf958cb89490e3196a3885ace57d410ab97e07c9365f8b30a327c2244f96ead85ed0b2b671855cbd2b657c2163c9025c41e54932d1705790b2243c9492d50f)
(br 58
(k 8 16 0x2ae58541204cc8a08c490b6642d46086255b27c48d415246257145c3c41a6ad8b30c4ab64f8bf2b630afe5a8be823cb5625672c691a9232a51c89182292246cc902141224c48c10792d57130c34c7885993f13f2d45f49193e1d6618c152434d993cc0612d4a08568b50b562523524e10d2a462468b84498606548c624bf0c48ca2be5fa2e1d661afa34217e988eb0bf3926c52313117e2c6918c2a08518af93e0c4a82988195f548c4fc6d0a32cc610598c224885861857cf7694504afb12d89125a88584d8a730c5a8d293e262a09e25e8b58694618d719422e5f8c70eb29c224569863ca4616b2beab9a628e13e17ad2a2e8788598b2d630c2f656ae650c0b335c5fa162beb5ace13a2b4699c216b16d48d731a535ca193e10f59c5ccb396b2fcbd504f9)
(k 9 15 0x32a504be8568c1524b708914211e2924fa461d65f98617e27c42cb70eb43d5d0d305ba8227d230878bf2dd170be96e2250b0369a6524dc9892b42fca348c10e1b45f8a348ca10894c4759864085b96b17d57c16e6b858d6b0bd93a8b97e9184f85ccad93e24c4d8449465f9862ae6982fc2fcb745c2dd410d2ab64fa1e7c827450a460ad9862854934c7c9c21861315045ad5f04eaae27eafa2e5f8a08c34dc504a104eabe17e17e4d98617e5aca115b61c2fd1705fac231ab1a829181bca38b1a46a082844e8a332c57c2b63d9964d8659c61a52faad89b2ae5fa2e8797a1411e42be4f8af8adb62584dc898a823097110b1b915f624858c23421854104da4661887823c930f6918598eb2465854115d2be30c43d5b15b21ea3b1204926d0b6c4890759230b883d8922c6a0a4636b921867888915b1a91636e523184a12f456c91b2a3921a1284bd2e2be96a0a73c43c54116a0b350415e5aabe10e1315046f2fd170b528e16a858f905face2f63c4d8ac65ac58d475052315b1a543c2bec482fc4496a3c453a163e4bd0a4a467989b8ef1311631b959d232f4758a190f3e54124c5ac2055710f131504694a0a4628e28e56d232d40bf56d6b3c4bd07919510f34da5143504f927c85)))
(k 9 15 0x4ec8b84faba879231632ba2ba4fa821824dc565231235042cea09e27989b84989193e15729cd33e50b18712131a18231a9fa2e4dd5f0cc8b1b1aa496b05f8c3b326c4909863326351757c6355948c5f4ab846b1a2bec3a1e2ae17b196196b6b325650b0ab8a496e55ccb2cebe8ad9935659945c55cac96363459c30ca12b20c3624b1947117149149284c356437261ab6cc82ce61a925ad2148c31aa48c9ab248448cab9632e256c2bd5930d376541b158cf911b0c358d49193186b8a8215745c56d2326e19919945d0f06ba4632d5b13730cb58ccac6be8bf8918cc9b15f413e5acab97e2fe918cb5b51718917f5f45acbf95b5b4292bf8ccab631a65a461215f4c6a6e61abe050b1eb695f0b7186246408a1525411170831172fc64caba6e05942c5cc4d95b45d0f66559694a510b1e621e57cbd0af97a618af9c22ba16627e46827c2c91a91a92047abe6c45906d2844894a15964c2bd0f27e2169b8bd827c6108b1eebfabe9182be61a46b097ac68be891b1a5c448c58c1b4a1634bd3c430eaf8beac617a2ba858af99330cb3085abe5ecb096348d21167166123244a5048cb314ab39c214a3856317326e1c2598459d6ae830caeb62b8823661ab60b3a464683d89191a6184696ea49e21860f34dca50c496d524b0a4690b2a1c21bc7596327e56ca10a1564b08b09125e82cce10489e61c62cce123448c2cc8d30d491730a127e0af42c892f456d951a10af893124e10a22e45b85e91213134c9f92246aba10f2840da2f55f6c42be58cc4a464894a1860ea1125b8c38af2f55b0a496161c56cb09a69186255f0c32bec38af29521694b5))))
(br 96
(br 186
(k 9 17 0x7c88b97e0ca2542f4e30e31d4d31de1a545ccf2162f4e30b15ac6186b8bf34462cb59ee1862c25e9deb485acc30d142c061214bd0bd2c5693c433c63c619233bc45ce30afad285af610b10b5a4d32464dcf30b10b1216718f90d13cc2f4ef16b0b145c2dc950a70e345cbd091879a2e6b9f22163e4799653456907ca322fc38cd30bd3c47783a8f12aa4dc509e6ab89226e07527cd31863442d210b5942fa2550b27cd318f2c68c8ae96948cd73e45ac1364dcd33ccf707514a1a61a68597a119294cf11911945cb138c574618618bd2f6b59193bc6d0b10a138c45cab0859c65f89b9e62922923483297a1d4f1058ad60554bd5742f4a748c8326e246246619e22fcef28c32a678bd0ab216032aca5ec4bca108532cbd1475c410e52a922ca5ec9545ce318608317a2c2559c60d21d4c3344344b09f2065a465f45284d96151cc33bd0f10b0bf2467c89197a0ef1665e90b1f40428deb59f20cb1ae08f2c23497e91879a6e1f28cb4a19e5083369197aaaaba28e1f2654aea4615548d6b087a8e21cb582aab590e9199e10f55cb5a16538858b490b2941d4ab1e668827d5f10f0a3a1e48ca70a73c4558770d197a294a15cc48caf857c8f14e879962ae2c209d51d5743c2aab5a467781bd551661962ccf1142ad81bd0b24657d3730ceb)
(br 170
(k 9 16 0x9f32c6bad60b4906b58bd8d89695ac6f3bc3bcb28574b2ad675ac245c0cdae697ad208f26d572ba11e2ad7b38c7897a0a71662f46f05526c09f56cbda8e2ba1a690834237a461a690b463c56b0d093e594bd9362d6079574b4a46b092f3bc51caf8ae9230b32ba37837a42b592f1210b595f1969091a342aeac2759860d30f12f4484eb5ac3c5430ef4bc5ece305fad62465acef0ef17a2355d1ee14a2f45ec55a2e574e319508b2f4f12143c47786182469098677a465ec5387597e35c7b8f166d6b090ad630e77aca1ae1635ece30873bd1b0a71c616b3ad5d1ee2d6146ae9dec48b587196545d431bc0ef11ab58469869086b8ef077b1246aba1a65e832a3494e71ac26781d42ac778d34856b0285215aca504a9a68b8378a50752ac978ef344312508ab07786b93e9184f9a63aaba18f0d121c59a2e24617677937156157146688d745c4dc95186cc89196f13e32c5fcb786584fa463a9ae0a313e919de33c0fa28e6b8ea578c497f2d613735c698da5ecf7186ae85946f0d3176778779a157422c9f19e45c2acc316b2bd21234f3)
(br 178
(k 9 16 0x16e0b3b0e619de38c8d0778e343cafaae1af2ce618b08a76c48bafa0b72c6919372fa09f4dcc33cc1e669ad60e343c3bc69a3655ca1827e68a4622ebe9e6246068aae878aba6e1e691b2a1af654c310f236c38978beaae50c7b8919e68bb4acc88d96b0b597a33c519de90bc23bcb3244519ae3a9e62f67b8778d73ac8d0254f3244790b99673cc62c3bd5b2ce34ab9ad655cd31232ac3acb98f92fc1233162fece8d897163cab891b1246b9a06bafe58c1aebfb16316b99e617f3cc91b12d2a6e1ae38d5f5742baab91717311762c22e71871b162fd571573bdfb0758909de58ad60bf3ac17e7cab615d48cef1562b63bcd30d12ba3bc3e4bf1832ba7588b9c6ab887a5ef28ae82cc778489aeaea460b593e6b8ef34c1669b956798b5a86b48558b585ed1b0955accf29c12a53b2a0b73cc55cb597a6882cc4489b06b3448d16b32a588abace13723c5683bc6d2e243cab8bd59c15aab8f33445ed311d46bcb38b3ad64c46530cf1)
(k 9 16 0x15945c1635ac8594e15728671a2e3cd6909b9d661879a421235b4b89593c22be42cb18f32aeb4855d99464909a217d3acd18f110f55ca494e2cc9b8be8ae8de7798624617f1de91aba246be8aea6e3c4f3027cd33cd610ae9d62c217b5acb08de1c68b99e26e2cc778f70ef584c31490c35a430d610d71a6ae8b59e20f7575373cc8d068c751c5585691691572c26891a0c32d657d9d5f4a49f211a06534c3ad230ef4655d1172d6be8978778e368d690618ca1122462491ab087186f28429cb4824ab27897a09b8d623c26e1b143c8f55c989de6185f8919de35d6b06856938d17087aae5a4b58234ef1c61a48f091ad66b94334448cb49e6528464b48f12f42885ad6929408f2864188d17e529a242b4a0853ac6985fcbda1663c28c7783e96b11e11a4a9d69181ae7992269b4a1863cc429422d63ad19042d735642355d0f30eb575230ef1d628634a799230a19e6ab8eb5cc244aba6e4284da1e2868c87c83bd5730c34cf35f430c11e35e77967142ab8689ae2ae71a1e2868c8798eb48ca56642dc6185f5573e43463cd230890c348c4fac25245ac3acc35f48d07793755c292919e650ca50ae9d638ca10f304f94e55d0f011ed2aba758ae9a53bd23215210b70ab9e65649512f16230d490b59d66c5713c595))))
(br 86
(br 119
(k 7 12 0x478d324650c59446491aeaa086551911b504baaba2322d6a288cb2a594a08fa2ca5d478aea8cab64bc8f19e48c1bca516917556c678ada461e248d6b25eb3848c5fa922bc55c918574cb43d750b5aae378205453c4b330c5a40b387952575504345651655ac1e41e41e469654b4aba919e62925745d49514a14a106a28a48d10b10951bd5d5d5191574dce1)
(br 113
(k 8 14 0x34c55cba8575752ca9895b43c284879a65745488aa09022f6589451412365a816aaba1e12a17555d8f11b51d416545041e4634d30d2ab81521a5755051b0b50f64ed2f1752c57d06909096a2aeaeb662862828db1e33261c46d175f56533c17d594b1a5e1690cf5954317d31e97a2e5585240f2cc8aa8782eaab8a743c2aebd8ab236a099e528574cf0a095733c2c53163c5145d434d57157594ad95f095584cf5f45d455d4114e175504bf142344a5052a5e55c930b1867abe28257ca54bcb095685816a4088333c4c42a45a8a4b2a67867aba15d33d6514aa0853854a820cf1bca090b2d57d0d31612d55f0b2a8219e69ad24dce1)
(k 9 19 0xa18b316a0a09062825a96627e65a4614a13a5584584787514a558b52dd3718f11203aa8216eb291e2bd23090a864dc2ba9ba464f85794311e98891858ae613e9ba7e2fa679a605a82863695f2d457c9533c57d231f2be9c563455c58d49163157166a496a0c4a46504b55845282bc79a46624a496108d96148d41033db125519142aeb2a0cea626985051b1e65aaca0ab9431bc2acb11e6b281a6ab8f32c2408a95f4978ee88a0deb296a575b50634798beac25ab6a4a88c8b2956284a55a4081254d3028c2d92a34a322464c47c91919428234c1bd191d429c0de8c9f23923e5410da3289228419142c4fbaa25ea4856cd159415f33cad8afa46079bea22aba124574988af95d33d65205b1149284b50598de19116b46557057b224646d34c27c4c45985953127cadae65a82cc51d3134d7d0b3a624fc8c8a52ac4fcadabe4dc594a4a821963ccea8798cb0af5054948c6104a86d15715b5f4368ca31a509a61a616550caf8b31bc2ca69ac22c29196a2469b82ccd31431a62d4cf246246284cb504a90d30cd96a1628b92f05ed3757cc31c534450d657540b3b6262c650f09b15f4751dd11464451cc795f6c5c57542d42d4a92842323a9a2fe8186aba3248cf95a5750b30678b2966d89491732cac882925aafaad8adabe5a4d303459115b6c575019e34b624a84aab632aa4afa2b6ae8688b5a86b4a32a29c209f50416548c753443cc344811572b64c4b742c1120d155d5b2464c459aca246ca844855c6516a40aea2da09f56c689311d54530c27c378a72c4f1)))
(br 66
(br 121
(k 8 16 0x59c1f57316532c66d433c42aa6585acbf93eae8b348c5cca18eb1965a81236bcb594733c9796f05d523655672cca18cb5045ccb59315c52327c5ac3b95614327d3f16a13e4c49f96e11720450cb52ba514af32c41822ccb0cb2d48f057857a868b88f16f1692bd4114327c5a9360b732c48c235690ee20caf19e23d6734c3165b847a8216e5a816e4789f50423c4f8b72d4d34dc0bf91a62cb348c2d42d49b85aa4620c15d2d4c688748c9b87f234b33dc08d48c4191e6589b85aa463c4c7049a7e08d4dc8f34c27e13f4dca52d426e5a8518d896ab7828cb32d29f8598de08d8be598cb26e4fc8348c4fc2829191e14311e34912061216ca823573594a09667884794334cb734434c4c5411410baacea48624b10b90cf9b15d4b16942c45c91a5a55d0af1020f25c8408a095e2425c91a2955548cef)
(br 119
(k 7 10 0x50c1226645ecba8f2598ab86f0b91232c4a734ccc8790dea083c91629c554a52fc5942aab597b35e5cd4155cb308b2fc24cb592329cf146c3442e6a3a822aa1a25058d2ea2e2684634bab322455d46c32cb285ac65b1aaa9695842ea665551e22ae5ad751bc2ae7894e0bf5d55d46ccf0f14bcbd)
(k 9 19 0xa73448d89785a49f8caab65f96e16e13f2dcb332c5a4688b594e1222aac695b46c16629cad93eab9a68581a65cd0b29c478bf0aba822e2b585ad9b5d42ca12329d7550458d871632ae16e2929194eca82d4a0b365f8ab98d2eab5ae61715ad5b46c5ac5b84187b0b296e4585b9592ad7328e24c2d4b58498ab2822045a8b196b22d8b0b704496e458459022ad732fd2f1752aa25e282cd94e5ac2f4b50b52342cd6550ccf0599a229c2042052f1225a81594c58729cab0688b496a979620af3440a1204b5029d692d4d14bca506885796a5295d0579a24085f8a72f45599619517334c61cb29e28d8a38930ab2952f0f11592aac68b1852aaa595b11895a5874bc2e2789891676c59505c4a532a51d2f5d42aa8dac205d5953c4684ac9895cd1b55c485432d45ec5a8b99a6ae99e1564fc5d41425294718e878878ab058a1e9891e2fc2944788597e9f99608f06d1665f97a16a52a361892442e6539a61265f8a333c316ba9571755cc0bd55d7519e08b33cbf0bf16a528ab5a42eab9866573316528b88c6ace5d459452ae6678b38ccae65a463d752f5550c198b30eb485285e96a59832d8b4fd5f4bd1738c4fc7889f9962dc2eaa096b16b2fca199e7b8f90ca89d43c42cf1060d0f2be89a8214e5749d95f4dc4643c9161165a8bf09da1e48c5d5371555ac14eaa97e17e14e9196911a312aaaba15f4dc554a48b5b162f4a70892fc4dc8f15f0c2594b35041e4b558431c62ccf05fd55040a82102554d162d0b2fc0d10a55058b15f5acbf0d113f2d57f2cc2ae5a54109f57c2843e99e2d5134bc464504cf50c62caf851d755fc2beaa98b27e2aaba84e9754c56b32ceb)))
(br 176
(br 186
(k 8 15 0xc7838c2d4eb0eb15651a821d62d5550679c63e50f0cf0a33ac7797e978af862cb51550ad8f2778cbace61a4642c51c2f42bc778b1216548a083aaaaae8c348c5055f029d23194ab384cb00926547d504b290228e5896a1626999e1472d42fa63cb518f64c65a8228232c5046598e919c214733c2f44fa4619e48ce13dc2ba5052325e77a3607915d1a230cb29a605ea4659a820cf12aa095625e505690918b299e5396a7085045a4ab254328b48aba1615b5950f085a82254bf09532a28ea085eaba919ae7c8654b29525040f2538a08ca878274a71725585cc40a825f8c184fa8e4a817e478879664a83e8ca2faaa9860ca2555d12f18638429c5f4d72c45c5650408aa5a44dca92f4b53acb704aa825542e633d412d43e43bccf16a698588f91af0aeade598cb16335c5bd6719e2ce77a823a2067ac66b93719559d411b1594b548cf3)
(br 178
(k 4 5 0x2be2dc5ecaf16eab8af3cc654d316b2be56d87)
(k 9 16 0x9b870afa152784bea46c683acb743c2cc2465499e0ef1673cd230f36855d1e13e54110f0e15f463c6855d504c8b621e6312918c896e3e52101e4e134c35c638678bd3bd2330c8d2ccc58c5aba21648c7d11e2ccd328207d504ab38434c5582fc3c9865aceb3e41e434d730489a6899ee30e5ac2421e4a73e468885aba504d72dc5042dc282344b748cd70909f246cb4b3a1c23ac71b165182d6699f2a18a08718bf5a487a5e06f116918459a611a0d72dd231372acd1059a6e6185bd232d25ed413cda509791b38c11a919690679a6be9e61c65a4bd1691692f461d5d3ac17a5a4979661895f56716b50c7455d3841628d89b863d37574a09e61626582828d9c21164fc3c96e26e18f7445246bb1291891ad61632926b94326ea09e605058f46ccf25e7191a28211b2cce10a71ee5b83d8a089791e2825199e718c393f3ac48ccb2f433c91848c917543cc588e15247587b9635a43cd215f5a5018d63d1b50446d2f38c27e679d60679aea08d79670b392a6789f091625233cc236a489194115b14e5b88d94624679aba282549c21e648d21654b50e10ca9c66251b06bce31de678659c2d0832a5a99e7985e8c586c58f1b15fccb0b7624e11952fe63cc49de0b9b16d796f2f62f6c484698963c6546248d5fcf348c5fcc58468e12745ad871872f4eb028ca933cb9b42564c496b3ac7784bc65952708bf96b31263cf3061c61c8d3aca90813cc2a4e15f45ac4bc658b73ac42da10890b516e4885b9526797a11a33c758e10de9d92a46c43cccf1d6ae8d2ca8274be82a4eb654b71de1667086b8eb1de5e857cc30eb2be5e8c48652be709960aeb2aa08c48779a2469e691b1a16e42c15f2dceb30c5ac858558d330c5a9e69081a6708f72dc43d2f0b93cc42c3cd89123216708918b51e6618ea0b70e11e6c7a160e11e6c7a5e15d1e6699876248d16b3124bcbd5a555)))
(br 186
(br 36
(br 121
(k 8 14 0x1412744a8274d15540ea1127082dc75205410af1c2aea825993a2dcf9292274af09d26c55435d5d27c790750a0a923321a935d17574792c41e48b8308790793bd41254254ab48c0ea1ae2cd49091a924a971504254d13c455c1d4891691762dc5592a34448c689625ac246b384d9122545a49f84d93ea184d89f09513a224b735d1734c5f49183ac52523114664384655f54132a22e4a84e9555ac2c47582cc4093735c951231d6aaaba508788c79477543acb49423aa254624a148c173224b10b3162a089f86b9732ce7885cccf1d6a090206789f34a6b8cb205236545fcaa850ac61a128459ace12a55c35d412cc65902102504a10812c5d50cf0cf55d495f42cc65aca14122435c684b30d73ad5d0919ae2cd4905992623cb4869a7e688ea17f04a98eb7a464fc5749fb1e06f42cb706ba462cc9f4dcb5)
(k 9 16 0x3448c88cab619e5a8b58689ae1ae8c95f282112878bf3e407c94e3c8a091214e58a1e0e1275191370f22ba8596a7582f50b1a2788708a082ad8f2dccf0bd1192e22f4cf0ab0b7464f95ac1664643445996a284e10b513119ea09c68ba8604789f19e899435046885196a1025941bc34e8b94231e204bb136479472d4bd04797a55823d0f07b2d4b138c62c5550b3c477817aaa85d8eb0bb2d63ad411132fe59d5f23cb50a491e554ab3842ac23c559c243c504bf1670a733cf12dd2f07b0a70a7284504ae9de0812b671a2e14e7883dc918f61d6438892d4bd0758b52f4b716916b16e8c8830688bd5ac2dc27c5e84f9624485890e1122848145cd30b11635040c759d41524524a70a093a1e4538a157445cae9412f52305e8ca559c215617aa083c48934413e7084497a1a23c4b134c6b83d9c6859960a112a595410d205996aaa807d2d48118f2841bd4733d412f42d46996205987b2f50b10b2c40ea688bd2dc28c5e86f0bd02d9020de51b465a85a8892c410225557292c699e788478598379ae2fccf07b19e919ee2ca1f41bca72ba0de48c5f97a778658b31a21a6a0833d412ba5085aca10cf504146a096631e59c31c50c7199e2ba98a824796a15d33c28259ad68c85a85748596a2c4a09662ba504ef0c732d233851b))
(br 16
(br 121
(k 8 13 0x254509a6282558a096a1627896926e16aa085a9265985c93616a2e4ab0b4b12504679422d64f85a9629189f8699562aa5a8cc84d9a6b4835cb52ce2ad410d73c42d2c7a6e1692cc2bac4a6e16a3c8f25b83c9722d4624b15743e56b35c2ba589413bd231d42dc4f8b116a5ac5acaa9d612316a4789f2d213623cf934c2d248c27cab254a48a138412aa08d318677afa19e284a08b39562822ccb5033cb535c2d4b33c41f4bf8a08f159c2d4a11732ce58c6956b35c504ef48c1ab33662d231d6ae8aeac655d376542cca196719e6bc12a5b8b51692c4d30b38952cca19692ac63d370b396a1415240fa588d796a2e55d35c574ef48c504b58b53c565)
(k 9 18 0x33c0ea59ab612a0d12ba8794135cf90cf2d45acbf044b0662c29c224bb1667082cce10cf62cb3ad631685842cc18c30e15acf956cd30ae8c31722245a4b113a2d50f05cccab32879410c34dca48f230618cbf18315f1d4b5a3275842c950cf186588bd16a344f10cd98f08c8b51e2c796e678518548ad97a7082dd193e56b028c9514216533c638b32d4e11560bb29c6b82d9666985e8504bd0bdb1e6796a2ac589c68ba861c633c6182cce10b59c22c4cf102598c719e5a4bd1863dcb515516a3847b9562822d4709d619e19e7597e0bd986598589c6878ef0a09c61d61c66796a0aba1671a1e2827c833c859c630c55cf92fc5541d6a09692d4e11de51830c859467882ccc30539e21e2b299e3442fc898f11a25a826d413e47b829cb5384b74bc48c33c2ce5a9192cc919c21552825e8a38bd83c96a2a54118f4646999e2c4e30594b503e9665e83494e2d65899e30cf10699023845e834c6d1c21552f4c748cef01525a94138c554539de1667897a2ac2a45e8699190549021643c96a0bf16a408a097a282c79427180de5acef464b10b53dc2fc2845b0ca82c97a594812d42e22f4b296a5acb13c4cf0cf30c31e678508b30d18f20de5496b33d4108c96655830879152698c68c70a0966282639de06197aad96a919c24787080ea699660a733cf155ca28464b331c16cbf16a1c27b8d72dc1e21733c4919661625399e23248cc704099e5f82c59535c1552f5230589e2679de1662fcad8e10bf42c9f8a382a4a15048c85e9e21025f99e2c4e328d1b))
(br 121
(k 8 15 0x1413322541865082cc50a46348cc962ae89189d141156a08a11a63c9371232d6789692c4156ae9690a134c48d371e2166a092a0c21e4b51141412463c8f12d22d2b5962254524b50a08b52542ce4aa92284e15f41412cc2552318448c5a8f22241e4a10ab0890951e5231234dc2244a8b33c46906b9a6166919f219e2e26654105a9ae789372c595058ad214109f5ec7916b2ba5a4b11460b15744a96e9185752316e9b827d49186254689e21a232cab1d42cea482ce688cb2ac5086b8d12d419655b32aa8a48d14dca5)
(k 9 18 0x1d4791a22d422435c35d6b1a28c8b597e7c84e8a90bd2245883d8bb0d156ce134c2cc306598aead68c8274891951e4a70b30c19ae87a8207942d371690bd2a429c792d411630c4eb0613ab597e7586194913a2164a8bd1a27887085e8b138c1c6678e10718cf1bd1746438c2a4e128433c719563c42c429cb3868a320f65a8ab14131c589c228e758f12dd430e10f72ac57c5e9762c445cab38c2ccc315f18b38ccf0294e1554f72d42c50f17e21e2825f8d116a30ceb0e3051cb114a7196a0552d2344509c61667ca1e14a3ac618bd1f25f8558294b5156a09c2518ef0c30cf16742ca33c42246781e50f3ac2244c46196b3acbf0f12d47b8538ab384b74bc1715acaf8c5aba75862ceb2c659d410448a91f4ef03a9120b35ac2c54714a16628c5e821c652c42e23c94a13a2fca948cef0ef3dc51cb984f8bf5ac554b58b9aba9185bd552fe2cd5f16b56ceb30c18f2a4508294af91e5882c4a521ce345c112688e31ae10e52a1607798645c554a494e22e63a462922de3bc5548f0ef52523054a462943c9692854109f14e504a49a60652824f81f52320c5a46e5412842c4b48c72acbd0479a6464d10ad8f216219531c7948c2c4d31562855d384cb0528de17a91850963067942142638639568983e9932cc4c4cb0b596633c28a5996e2b64fccb0b71861426791e69861863d5d33c2dcaead68c816ac48b1282478c71460cf23c6394232d233843120c794aaba8234d170b12aa14a70a5e17e2ae1521e45ccab8f628ca117ea08709a60a11645882f47b1625482c47b1e4b533c14a3d8cf14614a5f8d342ce30c795d0b15ac6999e2f45f82aa5497a2b65882c55d28270a467786185e87933c48c2245e99e2d88584a8bd33c619460ab99eca8aba825ac619621421711f4b1149224b53c51b))))
(br 196
(br 26
(k 9 15 0x38483316ae9493320912d2699c2ab8f71d65b88d89b870a3648d5d28c5a5430bf4bc5041dea0811a91ade9baba28e316aead27986956b087aae16e2fe65abe0bf32cef1e66182aca1887a5e1c25b8f35a42b65bcafb4aa49a233217a3447bad22aea4a8252855da50ef16e1a2284f357433ca494346411b48d5d5046648d84eada5042464654914950490ace5acad94aca86585b838d8d32d5f11b55c46caba922ae524f30f32d29081e6b39215259502c4e346c524cb0a0962798a48f338433c2cce116e32c1c2919e6c5aba0f712f1962dcd15a46bcaba9248414a37a90ad2524f30eb0d355c1a15ecbd1c2166918d198b3dd1b0469ae1235bd37048a465a4c5afe79abad296a05193159d1b2f42168d94a236bd8cb38c33cef097abe3565ec30ccb5aceb08599616e7b8c31a223648c619de28250c65865a5e75b323843dc665430c31ee3852f0f72dc1c63bc709966985a82dce150d875a42822848bb32332b48235a10b514ab482cc234b762c62cab664d13cc2d659cd30b70ef15f38457ceb5ac1d4c732c34c384a113a2d4684684a10cc8d328569234f30e30b5b16678bf9e63bd1b57555)
(k 8 14 0x16b0e345c46d5d0bd1c6a08ae869a2e7982dd2317e34c50cab3444bc385571e615f4fc50d870cb3dc284f35a43cc70a9233c598d09c632c1a2bf9373cc7587086b9373cd3f5745257d038ccb15d3cd3f5a5a52d433c27eae96a09533ceb0cf3dc7c828248d1b574e1015e918cf6c4a089baaea4850450a46137246ec96aae9e6ca8ab85383a995694beb322d445c2fd2f069aae5b88ba86b48688b5246286b49373cc48cab827e4887797f2ce68a467991b5756507596e11b25e146b488dab632ce312f3ac7797a14325e123634cb2a40d31428bad20b75a4b52f412f1963aad268811a57996ae9c22fa12a0aa2e659c8d2848bb32095142698b55a411a708ab16a0b4902166469ae508509d6ae8254ab0752d434c448b5594d13cd55))
(k 8 13 0x46a1615e51411ea29a6634e109d1a65e87087959459445ccb08594e32c3e4b29a21968b85f44a8eb2dc77845c2dd19514e1275cf08796e2826785f5453e59955c2aa718c688b99b5a4e10e150412a504b733c0b75f54501bd7d514d33e43c56550c5949f8594e31d627e65a161123acb70c72e6ac9691c63bc31d65254ca88ba8a678f90ab3852f0599c6664c68ef0bd9c6d28c38e359448caa9e205fb2a5f456c635593c4575652540de8ca8a6784d98d2ac2ca11a19eb28bd29c254d13c4b7068a8a48ca095d3851b))))))))
(br 94
(br 170
(br 112
(k 9 17 0x1d263413a98985624610e9684b0818e528b314697812491b1a5b831c713a5b10d084c58f2be2628bb120d72d4e7131246a09612dc18e988a51d6978639b51311d6e69b91b51d60c731a918eb30adca821a62e8ab1a61d5310ab2941743f84498e918eb0699232162ac4b8bac2b6236218642c7d68428291ac201aa8252946659520b78de2c25796a0aa18e0f71c4abb1217f39d612d445c624b55d4b70c78bab1222cb08f72c616123c5b8c72bcb54bc63430c42d6b059d2f63d175d4cb02d5172ae584b707b96a58d2f19648ad215b2d26982ccb492248d6115f0ab11eb589f11631218d68468459d8d2b63ad8908331d6b2743424eac23426c5630adbc26857532c58462da13a418e235b118955c3a5751691d63a5612d55d1732c62e6858bd869ad631a55c48857d732c6ae8b19860afb1242cd35ada10c315f1865ac8f1465a88b88591e2ddaf2cc42cc38d19870d35ac61966c98698f70b55d4b18698a18d72d56b1172d611e5acb52cc2c628d0b17515e5a8699962dc975a43428595f2d60b718eb595f2d55b0312c691e2dc45c27c85b1a6b84798e5a8b5956528ba9d634215e15e34cb1b1e18b6855f57411e57847abe618ad95f2d62c634ccb1462dda51520cb57c7b8b58af8a923cd30bf87b8a959c8f14657b1a0ef18f42d6b186ba8658bf8ef31e57da30d129c62c67d671675d4bd97345c57c5d4b9b42ae866c61b1a1cd67d7518d5f4372cd9bf382c28538ef11767c29c8d0ba94e858cf9862ea518cd8c331da15ac9d0ad9ce17531eb395b19b5ac13a6b8c7aea62d7f0d318642d5f15b15b42cb599b1865791e1a15d40711ecc7274e90c328cb548d39)
(br 152
(k 9 17 0xb32c6979ce34c65831e48ca39126b8590e22e2362c48c494732c5acc49121886385f4c72fc51c2dca3b1263c9b15e0b398f775b1185624d705fafa2bc2bd8930c613a445c978978c225e10b6251b204284cb1893a462413656ca391ed8932718a392f18f1ce3364bd7d45c0e2be98610e15b2ce4385a96658d7d07499635c7789195739d8f6c462c4bc51ccb19955d730718cb45d5b08b9c63bd67071a2ebdb121de16a186918ef31c2ac5a9d6b58ad8758a3af6618da9892d4c387485a9d634d6b5c4c112f1960a117e65ad625e61c65a1651c2ced18beac69796a31e58c59d0b0cf6c4b518f32d2f28ea084bca117b2ac2b64bd0b04db626858f2d45ecbf45ce3063a36246658c135c13e5bc9799638cfb0c796e31e58d2f39c18228265a4677952ba88b8ab9a65ac61846ce32ea34ccb0cb35c4bcfb17508746cef0538919967585996335c0cb21c594b345c7d9c660828e65aea4bc0914bd1b2ae0af20575214758b18eb3042ae719ae5a8608c59634bce75a43a41ce608ab99618258c42d993a58f11b0738e92d5756843a460ae20851823bccb0c134c32c1bcc10c696a749ae1821426586096e75ad6ae826cad8b1a822e616eb1a165acc718616931ab58a3aae698565a312f0a71d2c797f42ca3842ad665808528ea0aea6586599b173336196d1ac617d42d870c68b55f58b4bc2fc6345a88532d6b091282097b46d88b1b425a81462d5a32f6beaea2b2504ba90a2e62c65ed7d6345cc6355717d08b5cc61ce30b532d6366c634635750b9b465a97b5ad1b33cf1)
(br 172
(k 8 15 0x14323618e58c45cc3a8618ebf8bf868ccf30e5fce31873bd1b0778c76945a85a9d62156b30569097b0e18264c68451d852b68d98628625e61873982b4861463b4ab58264c31d2c688d8388c1132c38978da346b58a19871a330e8d8c2848b1e31c68d7b5ada511b185304b496a11b2864cb1a0cd92f68c5945cd2f61c50d8d46cb590a679e20afaf666c67ce756c5eccdad22f6c998f0918e761421e4eb32bf8b3891af6c68c7819e788e91c6b99634bcaf8b495b39d87018674ace5cc1debdab69198f1674bc0c332ce91a2afb461de3865ec788b56143bd690b398665ccf99b1bf68cd5a4664cef0618c748ce90c33c58d1d632632ec69871bf25ec298f6956b15f2ce15f39d732f63dc31aa198707b2e6b38b4af657ce30d09853a56b45d39)
(br 92
(k 8 15 0x42842a161c6c78e70e31d6538778eb5ac6185385f8a73ac1d66b8679c60cb48cef50428ce70cb23661aea548918eb11b18932c610e3067a3614746ce326446c71ac23ac910cb063ccb3bcd311b33c7b8eb1ce428624613a55d025d1734248d1732c31c45c9d35c619d233c688d318714a167116698bf33c34c19ec4ad261434cb30a9294afa2e718ba8baaba17e2845585fb56b59d60b2ace30a0ea64da55ac5ad7516b5f5233bc57c31c4d8ab63c5a43128596e2045ecc7a466885b8d161c55c5a5432be8b8be98673a72063d69584684678c7ad29c8b48cf50ce70b71390bf2dccf0b328ce303d9c66589c96b286057d23584429161a230d7532ceb048ccb2b68b875aba11611a4ead630c6945d4b896b154c73a521)
(br 232
(k 9 14 0xcf0cb5ac46c31ed0857885182d8ad691aba0c79975ac5ad7f0b59a2bda469c82fe919960d14e424665abacc86596a196196ae93a2d630c57c33c61ad66255d304eb060a4625e5aceb048c6588f16eb591b574d73ec1869c860861847a469c9ae7b84e4b9b125fc4e459d890c11575ec6251b574c688b8c12babf9262825942721af574cf15d16a60acec48758c12babf8cc8aeb1257d7b2dc2f6608d0aba0bdaaeae8635572d4cf63c4ec60b0a7181a216a6586356b30da12cc19661ab63ac5cc4e58f18d332bd85b91b6140b7196d8b0a674236c29322149c88d963272d0ad6679e218d06535c3a4f719e344308d895b42c610cf0c24c8e9142718eb0cf0b59d210e718cc92f342c7a2e15f27c618428c75ad233041de3a4d70c13ac9d5d468c8b8345a33ac618758c317b1d65a91733c6c48b9ae15635c919ee1b157c46cba96a748634634b53a455ad69c82dd6b2861a29c8a193935c32c089664cb5fc35d8f0cb634634c317b31ab58cc8c35c4e9484a5)
(br 82
(k 9 17 0x12317eba8062304b531a28e62427cc143c42aea09942c154c30852d52115f17d45c57cc317531a5ed6b4e4e905aad6274b48cb0a93bc06196a7bad22462d67baea60845c2d487982264408ad9852257513a13a18f6c4b52e2909d22be1d2b5a726b85048f1753bcd107494348468c22cd10d75ad391cd10a6086b8694d1a726096a2d64e856cc30c32d448c85885a5e1d22466585a97e4bcc368c5ec919f618619730d230b542c30cbf5ac2d42a4cb505753ac08106793262440b6218f5048b9525a835ec4a365a8b197b196a08ab2a468a1609911720c2d5412a4508aa17e45c30a8589910b56cb51842fc4bc6c50b2d48509798f45cc15d445c214c1021467a36c48c12d445c66c8592f10b63cb50cda2e60aeab48878afa1615f2d5a3060abe8ba72718304cf08b89d042aea61425eb589cabe504c4b1a5a85a885484246e68c496a609d265848d750a14e416ab598215f30ccb13918511216a9c82d5a148430cc15d41125ab1a748609751967d82a5750b5aea609de6b88d93906192f5a4ba9de6885a842a4216a16b2d4c14e42d65a48b6344e817eb5986186a382d4cf4bc5c4b5a462ae5acafa16ba9d6067932344308979172a42f6a0859d892d42d55f0b5196c7a160b531e97982ba84bd172ea10a3eca90978c49a2428c12d5690baa16167346978c3abec48695175953938df9)
(k 8 15 0xcb272618b4ad61865042cec68b38cb286a09e20b346c46ccb6c49c9e2304b52ba67830a2165985a98d10a67b622d250da13c430cc134416931a8d8abb627896127250cb59a606156b5a4d73ec4842dc2fe9186193a65b561866c4c4832cc34e432d5d0551f65b86790acc835d6b1f619e6886255d2d25a827ccb30cc13ac5ac2ba1a6b58aa214cf0c10b28d298d30d6b4e44e48d8c7ac2aea46778a18d094718b63c2aec7aba11a316b2a4210a20c5095d21cc10c48c1185574d084798f16e5956962cad9662862baad96715f161117665b314746d7b0c108bad2c485f5674bc4e55f0d7b6657d5d17b63c2d28baca5058b0d10b563ca095d58ccf05a9390d30d359ccf1d6c595f19915e46d7f11b5ecad833cb518f5a56305ecabad2c495f31e56d5d42ce3)))))))
(br 178
(br 120
(k 8 13 0x58cab842b0e2b22ae50d4139c26c5698616248c7199616f2d2b58b4aae5d4244a091661c1812451b1b12625646a5815ac4c491a824c8fb0bf0bf11e9c8b38609de2fd6b047aceab9866985d43897e32c598ac823cdc8b3ab25aa7212230d1b61c59cc08aca364c41661625f986d89322ce61ca7065b1618562d5b0916746a5b130217e32cc32eaadace0bab02ada6233a302b3ab250d6b06a4b48aa2159d048b3acc8196cb9af2e6488b9a6259c4c5436c42f663db15d54133c272d28f8ad233a56cb38b3a5e5acab9436c415a24650485794a1b3210a1990b719959c47ab69198f4e4a18214dcb4ab5ada33a286675a515728656d99010accace675396146946949b0619361364a8756644298219d32c6753928630569564d1)
(br 144
(k 7 12 0x57c1d635d6f1b51cb695873040d75bcfb048cafb4ab6b0e5b83ecb76041ae3046595d1943ed690719965aaea0ca1ce16d3e51735c651d6af85c85c8caae82da759a234c8d0b69ce5aa721661967dad617d069aba2fa5a51743c9b84991716e5f9c6172604b68a318273816ead82ce23cd3244cf1667186d4d29225b4c12d557)
(br 156
(k 9 16 0x1c66e462c758e15741a25289b1c236814a688b920c564e712e0e31de3dcd324630e879222a82e48bbca1a2528919de3ac738a199d564850e3091189302378ba94a19d24485794c1035ce70bb146718e145c35c62d5f0919ae38c70acec388b838d172943028b9ce6096b5f442c11e6babe21e2bad9937062ca5187624d4baeaf85286093f57c316afb0e4dcb70b69671c26a55f30abe8978b499345d5938c08f2444a8f627e23c23c9f2be5983d95b2dc16e16eaf8bf45c5f45ba1615716650c478cdace2baaf9222bccf38cd30b70cf2d6608919ab0c116eafaba2ba56ca196b5d448caf8409ae9f9d61c60aeac6718b68e356c8f0ad92315934c8f26c5f8ab97b0b6b06af9231591c2b985dac630ead9661360fa2044491e136136ac9326b8b497350ce72d42be9b8ae8ae8cf1233448b1234fc574c12d67581826652321e2a85ac4593f3ac27eaf91e2645b96a6b8196615172d62a95d07116123cb534c48c5a4d33dc43c30c1b420d59344564d4aba1a65782b2d2b0e1822455d1a92149915d2ceb5a467781a22a98222e146304d11b45642cc990ceab28b90a16e6a4ac85eda91c2d7aba226584709230d11c22fc23c9b6bc57c578fa5a81364796107d2dcb50b12c2609ae2d22d23057d16ea19ce468b582642ce8795f1592ad173040c15f517117564b50c12b2ae9c61ce70816a878c795f2ae5655d2d630c8f061a1eb38384b52d2a19a605f96e31eb4aea32c4c85a57516115961c8bb4a608b495757434ad291713e60856487932aeafe55ca188b95d10f264670618e721e4c860a2e3d96b0f70bf5a51b0bf12e17eb48aea6e2b67384da1e478da09b42c23ce10c11bc5881365bab62b256c99182738739235842ba5b8c13acb535c65)
(br 174
(k 8 13 0x19e779a62d2504e316b0af9c2698ad9c62d6759960c58f915f38cd318b3ad572dc2644eccf11938c33c71a8231619e0de7791a464a09a61621ae5ac61a322ac6248d0c5ad2a09c28d85b95b062cb71f431e32db14c46bc65b02385750d30eb32d6b06bb121aeba8488bf22e4ec5b8ad98b2d25ccc399e7182d69f9c27d8709ee8d96a1c634c738bd8678e762cc59c639cc19812dcaca321691f6464e31871ae1a66798f3bd1b15707ba36718eb2d42be73862ce718f604aca321c68dafe2460ef48c57cb7195750fb01bc31ecfb528c9f22d4638fb35c3e4f7061985464674d48bd8d4b3a8c9a518e9186393b5a4ef5acc1)
(br 96
(k 9 14 0x879ae3ac45ce3043ce320c558da11739c8786b9f62a856c735617546d1ee43c7d8ab9a624677856c73a2e3ece31b10c3584eb694651b10aa22e6c44dd611613ec2646d5171a9584e68aaea82b68baae50c56d870d35ac56cb59f60e345c22eadb0e1ae3ad230eb5ad616948d1672fe1c6ad86988bb9aa1877ad618938c73aae8c826cd8aae50c55cd31ae5ac38cfb1431ae7b834ce30eb48d6113f059a46ad92f06bd5b5f5432ae7396a06d1d655cd7187037a1e2ac73a2e7185858715b5f50f1ce1ce678d306d35d170beaae6180cb48c52b4a7d9873ac48c69ad63285982e96135c1ae4a8b31a23e8529891432ce56db11b13023e8ad9b50478e2d8a6222e16745d7d6a4b09c60de2945ed610e31ae6c47d3dc352af8afa465aceb2d5750b58d13ac738316428c7aae8b8b50fb04c557286c597345df915b286c0845c85564e317528655c2e68d94311b61c8bab21d634aacad66043acb52c438c6b838c6baea8b8bf98618f38cb50c5a865fc62d5734463c7582a9deb583bcc302ccc78f72d4ba9c68b85a9590550b55d4a53449b1d516a2b27d85aad65d4b10e70fb3ac0a47d9c6119344a70fb2d462cad871848b16ab9430e3565172d642bca14a57c5a8718b50ac9ce34d431ae8b96b31d69)
(k 9 17 0x1f23acb085199f1d6dc85f5b56042946051766448c988cc855cd3156be85b9ce2b691b761f6b1b6218f6c4286c7b026e49f9717345c42867c8f2b5e48db10b394adc850ceb0d733c7785f9c6cc832e63c34d9b50c39a1aecbb1eb1b6298a8215a384384388678d32b4650c71c61c2658659ae31e698678d71c638431e7096227e2b5b91946e448c639b9504b95d40f732c5b88d97e6b8619de02fd8b504c7a2e22e7d9c618e7086d2942b4ce8c481bce12b4162698e23285691a3da2ae1a66ed436746e4ce9311c2baa822a839d4114e14338d170eb1c6488678e32943bc55ca19ce38d3121569143071ac655ca1b620c73ca166708719a635db146c2622624298b38c7599605b86b8b346c6f18e7087188d94a2867b86993f0832be3784906f14a2cc7118e70bca2d61ce5ad432ae98b122ae06b8d31ce8ba861f656ccb05f9c6385576242646992f1690e756cb719616734c708e755db116b1f627e3ad2f24612339c4fce31d627e7096e32d616042b6c3ae656cb38c39412a443d811b5204a50a93025c47d17d6a461c63c45d4319b56c2a5676c443d811676d443da94c4236678b4996302699ee15b2be0e262d691ee529a215b35ca186b96e286638c31962d24c4d33ec5a454891ae216132d3f3ac6042a9571814bc4bd31131302a19ce1ae1067d8b586196b3eca091e1c62c2598e20a515f2048f0b391eb5a5e22627edc8688d71bc2a56109531cb703ed6b2c26898f28ce15d4b5))))))
(br 186
(br 90
(br 152
(k 9 18 0x63c1f6708d319b32c304d75ac5ace90709471cecd823cfb1961c2aea4617b1f6a3ae65f43ec73a861a30c699e788e70713a5a1068da12a478b6a19e38c2dce10d3993336718708858c799e71b1a8d831c7118d184e90e31d2d08718389d265b920e146c316c796e50c718a533c618d312f14e708e768c68ccb1d234639c748c79c21d2cbbaa1c232c384e9575b1505630e30679c6346708479ae8d87190a1c650cb728e30417e33c698d758c75996b4863d5d2861c908518ed8a8231e5ad5d3a433c659e207498f19685a82346cd95d38d6718734e246b8891b3610f5c4b39a30cb1c633d7b5f43ad6b06138409918e30ce90c732c69b02346302859c62a42a4e10cb0cb30cf104d84c98e7488510f68ce76842f67d86858110b22e65a1e2a428e8797b72450cb89cec488d8c1196b483a52318b10f13e39da35f4384ee943196cd8384e918346c5fccb6841d2cd8e718632d4717d15d1bc34c8515d2fa638be99b59c385a35ac11b384d31d643c30e51d0f1a35f4e91a339d896c55b0c49c21867886857316e51cc79ce3520e31d2305a3362c48b999b6845ed470539c635d8f43c624a396b31eb4833c6bca92ce1e2cb87f4a9785a10cbb42744c7b6a074b42cd9671a711b63cbd96b1a11a138d9b68c63474b2e0b72d6fe9b362c66c63c32db32d6d1874b2edab921d21d219e718389c2458708619d2346346c79c68d8708c19ce69b6210f1c66bc67b465ec6bd8f0c759d8950557)
(br 112
(k 9 16 0xb485986394aaf94713728e2ba9f96b2d2346599c62ba6b845ce310b35daf0b36a55f17b2d235291ab61235745ad5f59d3913912f5a439c61a4656d612ae50c2d23ec6342c96135c7b08f1f64b857c7b0fb09744c9f1cead83098913e0b29785098e5284e9d61ae1aeb0a465b8be86d07b4fc23c50c5acd71ed690ae8c48c356c5907b2c451d6907b18627e97ac27d84bc8f12e2bc4f85ac7b11e51cd32cc0579667194308f0f66bad2097575855041863ec8f08f15e5981ac7f18f17f58cad96723c23d3f08311e13a588952bc5b9ae91a362862461868d94356c3ec9caba1ce30c9baae18f39c97873a8e19363d4118648d6128c48c51c9f853a4625cb11572bec680752843886d56c8f04795b284d70478de5998613a15f56c9f9231bc610b397d12e2cc9191e1a10da4784f8fa08da8e9192e07b13eaf857c91b62a094a6b8b20be9ce57d5b1632b657d231d66381d4590830419627443ad411646d584e9)
(br 82
(k 8 16 0xc78cb169196a38c1286196af82255f044abe56c6f10b16445c11e619412249b08b9362be30c89282a384d81141fc2926c378596c426d4709b72448c8594718622e4db024c81f55f11215b09942d172460ea5ec91986186a0936087a16bd90a12326c61a8e65822e42ccb0859961ec4f8b757c9b0d730c42982748d11a32820c719ed78bf26e0f66b8d18a0ae6d9835d0b5fd5f1472beb48bfab675874459abe604a19670ad92f43c32c97abe678684e8abe182ab95b1672b655d0f19b5a47b046d8b0bf46c5b8cb68d631635cc2a54333cb68b6a8e0c5aae18f55cb1943196678e2b48ab8e90e932d5f0c759d410685a32faad8d0ada2aeb98abace31eb185bad22ae9b831e5edaf62c17eb488d8b70cf2a44cb5e35c74ac659d41067a5e2646087f16619e32c60ace2ce1a323cb39826384c95e2fc6b8578c13a55f42ce3)
(br 62
(k 8 16 0x908e948cb71aec18cf0e32fa858196beb4661874a8e1473a56b1a31e50e96bdb10c373442dc95c42e2685a339d5b18325e63c68cc358417130ce91c6b38b386bce73428b863ce768cb5aae061996758449ce16b56ce907db62609a157448cab8e4842cbeabebdb465bc32d3f15f5aca18af8d0a7e2fad18858678a19ce30d7d306bd96b56c3a46945f5232be73ac217d246684e719628e28e31daf14715f5852315f071305a103d98e5846597b0c351d5b3a42ae608c1ab651ce34847b55d0e715b0d18f6919671962f685831c710eb4dcc33a42467490b0e9286739ae1633c4cf19b1432b6738bea1671ae2d486a55b0fb1ced085ada516b42d5f193074b42afa821ce19e3a465abe5ecb0a462d258416e28242ccb57c35d6b17350da11a319b68462d6955d8f065c748c1306f0b4234263c56c13ec7b42d2b9234238c738e960466da957468439c684e957c57c9196963c6856b4856d)
(k 9 18 0x22eb48cd873ad2ad856d175ccc18879835741d2b19435043a450438c4290265abe0bd99e788d31f615f35c678fb3ac57ce95ac2bc14339da12d23dc2ccb49c66887199615e26cd30af1ce6783ed1b06f3a46589f96e0de608abad211e39c8135d8f0af15d1ee6b8e715b13e748739a62be65a460d70b326c589c619e78832d233ac30ac4865b422466b9d21a615e718d10d126c2dc4d9ae50c7d8e916273a8e19643c5cc32d3f0e951d5d0e750c5756b16b59c286718cb1a328673843da137221645c61b5e08f60d232d61a143c30d21312a39c93a55b0f10e71d2d08685172ba5acc115d0b768c3c56b56d571f51231b45f4c158430c584c115f12351ca3a1e136919370918f6af98e42c26c659371f614731c23c63abe91986085abe56d2310b2dcb5891a8e6b9d20919865acc73c46985ecb594715b61cf10c11e29190f0f157ccf048ce90b5a16609ae2be658c30589ae1965094333ceb056d7d45c1f643d172bec488b97d2c456cc195f15f5f50b0d715d21e3ec7b162a39c60fb2640f66b81d439132599821612b62feaf8a32cc2b657c8f38c4d8b195b35d3905bb46342aeaae27e68431ca3ab648c1bc9194735ce9033d7b5f4b894750ce76a41d62be858af98615f23c749ced18b495f1213a5171af2be5cd5d11b1a33a5831612863a5410cf1d61821822dceb35c35cbd9d2b5865842c684e7344659661e239d3f0e308739d6909b30411e7399e23642c788d30b70b323c609ce1827495e07b46c1bce91960f65b8739821ce409aec7835c3d8cf06796946d4125e2c4e30b13c40d123ca19362b66b8fb39c146688d70a133ceb0e71c9302305892de7483ec599ce32c758c29ae2f674986a38478eb0eb16e6b823c4d8b34e4518b739c0f6758c332c56caf86b0afb4659cc3058996136738c3282b79210b5962284d73a5235b455)))))
(br 120
(k 9 14 0xfb51cb58678fb1235ac0aa748b59826187596f2ceb597d28e618991f665ab61a12b6c19471a7196b5aaec083ad4351c8b33c6989198eb58990cb3ec2b651c6506519e3498615b13e7d8858659d631667ad61d232c31cc130c7d113196618919f6af81d67d9af57d7d1871f6a38a1ad619e32c57cc1867ad64c8fb1472fa2fa65874ad661ab617b5ac56da355da515f74cb3831d5f3a4b185ed232be5f55b68c33c61833da343c6395726455ca70eb24633a336a1890ace678cf9a62ce32c48ce928663ad61d606198ead95f1d6919f62ab520afa46618b38cf286b58a38659867d82d2c596728667a821693421ce34855d8f42cd10cf19634ce88658c299edc8859a2b5851cc715f3acfb1b50e91a259da130a2be18f5a46390f58cb3b72a090ab685acc331e69af6638ab99e152214cb2da19e31eab8b1996b4afa69c32d8f12f196639a10b755d731b12ae664614cb5bc1a6b18cf5ad410cf50c21632c91a8230cb5ace08532c31c33d7b58c58cc314155cb5a8e0e9196194c31f60cb42c68ccf0c730d6b56d31)
(br 160
(k 8 16 0x3ada55b4988e133a1d6c4bc21f24c4255a53426243ad6d724cc8918919ce3e42dc519d6063a8673857ca38cb5a4e30cb35c75ada0c7a3612e284b718f32c584ad0a115a37ad214220c569f216e32c2bd6348c57d853841c62d231ce112f39d630cb1de12f63c5f9c635c73aae98816d50cc70ef286678b939c33ceb0fb1a66590a16e32c31a5ec5f99e718ef12339c1964e9d61de2ae7186b9d62ae7388d8b1a861ceab99e988758e309310a6797208f2466151b1672d248cc296e18d58cb0858da32ce3626e5732c662dcd63c58d231b958569057db55a5931233ac57d8532c63455cb4b6a12e48cc2b62569c23280479f6af9570c758c615673847b9962fc678ef07581ac8f16c57cb192e086419960b658d1b1322161de8d89916eab9ae11e2ae5f8264bf0ab32c67ac616332c8315f3ece3294a9)
(br 50
(br 96
(k 9 15 0xd72b615f2b66ba2e3ec3ec56d1738c21e8b86a51757c9186b9f64d8b995f26e26c35c75a46ae8af87395f08734cb71cd5c4624ab98163c57d2368c3ec14a63ce345c14a6b8d30cf3acc318f14730c3327da46b6ad22465a4678362b4a466b8d35ac744c0856c1ae8babe8786b98619622e719f6528ad869a2e16145cd7057da939c69863ce75b55d0af9ae7d96e6acb986b9d634c6587d9d2af86b832d5f5b55d15d58c35d5b0b19ae5758348c2b67d82f6adb0e21ec08bd90f3ec9914308f39c528ab8a535c4fc7758f30ac0b620e34847d0adb1248d5d07d17b5756d51c35c35c574eb1de918ab8ef34d6b69445cd1865865a2e30ce90659f67587192333c48c7d875ad66b8af8e72b6116246659d21c6678909ae2d675848cd7abe0d757d670cb21e30c38d2156c186ad9d62a835c73a426c433d7b0fb3ac69ac21861ce8baae14719e35d0f1a32c273830ca314226ceb0e71ae91848491b6e15b38c77af666450cafb46d28fad485190f1230659d23ed0f56c32d571a33ad8116915b69c9197b4c57d)
(k 9 14 0x1a9117284e92366b8a393f0fb56c758c0a466598645c5f9c2634719f61f6758ab8c339c0da1f2ab9a62aec7a2e2dce707cac256cb19f6dc86583855f07f56c3ad610cb28db948c585370ef1c62c2cfb02186ab9ae2d65c8ada622361fc6585855f634bd88baae708ab8d1ac275afa0f92fcb735c1c65f99e1ae658719a616148cef0bf1f64dceb0cb1575ac196a387c92f584fb1232d623661b760c348c7dac61a685937385692a42a45a4cf0a934c8509f17e43c584afa2e22e29ce11671d2618ef15d3ac2fce307488f30ce719f0a95a457461a6e2beaf95b22ecf88bad219f56d6b1a9575230c4aba57cc69ce2d67588b95d3122b60f96255d2750f35c45c918708c788534a8bad216745d0f09d08f1422a8b957457cb398d2d2619a69c822e0a545cbf3a4294fb2d216127ca38eb15f575231a66589194339c2864e4659a664c5b5691d67185aceb28639ccf1812b612323c3e47596e1f2694e957448ccb0aea4643ca716708f2ec5b8a928638c65856c9d15f2fc155233a43e4d31ce8b8658990e750cfb35d21))
(k 9 17 0x3a4738eb0d70eb056d171866b845d0b38d0f1a317b1ae378cb18e7d809b32d0f2ae748ef25c38caf956608919c2528172749ae39c71a421c618e528d7015e879c6528e73440b6ab630aa38b3abee28758698a19ce3ad6d6e405938ca50e72e58934457c558d31ce8b877ad64282aca50e7344e107ca1e48c3e4c48853ec0830cd91e8b96743ce304bd1738cfb1233bc31c48c8592e6b85221e16650ce71f615b48cef0ef1866988b8fb14a0aba2ed38cb0a4e34c461c11e35d0f14339cd10a53ed6d3041f2528c49a131e7187197219e50c5b83ec8532c609d616e50c50c5b9723ece70b90da34428cb68c207dada688cb1171f67190a14a422a56912f18e568d745c45ccb0c729c35c31ce71963e832c979c225e738eb30c1ec35c698e72dc39c7094624665b9a14e3ec35c5b83ad2332c73aba0f6574c32742364bc339cd0c328ca91235746d07d8c3196548568a339c748c222e1d230c2755d1f2638eb1c60cb0c308f1bc53b3e4e87c89b8da15f2ba4ea466389b9527087096921e69a7212e1368b8b72ba1125a428c146309d27c8d71d6638548eb146718478b734d210eb08738c21c3ac1845535c6f06b890986378fa0de1561d265a2e29c06b39d5b1d635cc315b09718430c7d2be574fb056ce948c48ceb1a6b598e6082dc39ca31543e8b9073bea3ad812d21ce3ac35c48c638fb39c7587387398e30d810619ce35c758de2a8758979c61ce638fa061132738d74c4c105c98e16e2ae738f727246cd70d73ac9d11b0a331a31d390627092a1692ae4d8659573a4678c70918c72721827b9ae36818e0f64bd0f06d0721a4c78278e2b49828b9c609f18e7d88b14e4e4304659867588b9c20e22640eb30ccb19e13658c3793735c4c84bd1738cc115424643c9b8879c6608c20fb30c8b856caf99675832ceb182678918d706babe2fcc33a521294a1)))))
(br 194
(br 156
(k 9 16 0x2da05bada31670ad23c4d118618b16ab48b48b4b022d25aa462da244f15ac1c62d66993721ec59a1624246245b113f2ce58ca1048ce12d5c109b96ac4891ad63422c6c789b8c19ce5b8d88d8b06194d0835c478b73846bcc79ce5aa463820c79c2c59c11ae38262cb548d6b137625a50d32362da9f816ec5b3e66c46c5b98b245890b73065c87396d63c2e477ad62d61c760c66d8f0b35acaf1831a60d35acb5312162c7b1670ad2ae8236beb621ced18d8b0658daf1872cccb8719b71e22cda316d1872bd7f1b716d3c4cb0af35d691870e71c63bc65868869a2e61c8315e35c78ad2b986742bcb31aeb48991e22e639cb48f130c5b4312b69ce3ac61c599c60af5a4e10d8b0e5a4d71873a4b556c0b55b4f12e61e2b4ad615e39c1c235cad8519693bcaf1322f6d0a4630615eb497b43d5d51c60cad8878918cab3861942061ace3ad2318739cb50b558c43ccd85799b2d57306fc650619c23acb548d6b0a3b0e60c2f6c3ab6246b185aa6e0a11ee25e619ce66d730dfa46b5b4a24659c5084f9ae22e1c642b5a0b3214609620e343d2f068ace2cedbb361c2618978b1030c6b13e5781ed8f0b74fcd33847596a11e2b66742c44b966428d714273ad20cf97b59d171631b9162b3b0ebe87382644bcb515b59ccf1a6c38698d28b53a433d8730c25e63cd681ad23186dface68c599a22f61de66c618cf59d6b3c559)
(k 9 16 0x20cc68850b113a31c4281a64890a7789f9d6ae8214eb2d42c6588c70d29a3674638ea2b421c758cf28242c853c419d5a4cf2ba15d4645082c67bbcab48c735c5a8378c71de69830cd30a394e32cbd99e78835d5f3025a4789d660843c16343cb9838cc13ecceb4aacb020c599930e718f71ce16a2dce157c1a22d4eb0b682165aa2e52abe16e2ccfb38c57ce73041d63bc71982ac861ce31c2b1ad20fb6a430c7dab234433c48a820cf57cacace5ac3445a4e316332c285590d13ecb5a8e78a5e0b9b4a2d68cb0214738c58cd70b53842d47081a6598a09c65a8e22b438cc110a5785a8dfac6c5ad216d6244c8c131a1824e82848c850b02ce9410af0d8a82c59411bc4f9a106f2bc75244316a08578c31a231c712d4504ad06b8de2f64e8c709109146434d6916931c9505ad8b46420cc58c75a47d96ac49c216734c8c8c79f618945c9d8c48fb51c8d11717333d9b0a38a399e5aa8216a5050b38c09d8755ad4106895e2651924446446523274ef5741862455b05f986ac84884896e66ca08a095e2b6858ac9866882bd5b38c10a71868cd89c6b196b09116a30d5b0988ce9a229c851732b65a8b9ad6ac99e78a360a70fb2d6658b198e78865861ab658c5ed59078ad60f15ad59605a531a0f16049d065ad6304a090a282ae82463362e97b0c3afea399356c2e68b8979f6372c396b565812be0fb2be6094103056b684a08af9a1282c4ada16b6c4d0a62604ac85acb3a825cc7d8b3859afe5ad5f3855d0e717b32ca385f9860b5a464bd6331cf12d4e9))
(br 90
(br 210
(br 112
(k 8 13 0x56c6241ec7389f12335da15840fb56c492c22b631eb0b422d61f6c48164b317f35c2bc7148c38c5ccb59f61ad584d74fc1664fcfb0598e291b42d8a360b7246b0835cb71a6abb021a127eae8c1981685892465ad5b13f57c342b595713f57cb1b1a35e55cb5afa0b9ad655d815640da58816236a46c0ac27485044f8e71ad3ed611610d74fd8903ec8f16e9f9634bc3ec38c4bcfb34430c689662e6166ad8294c715e4bce3063caf5845b89f3ec711a355c7d8ab9667197f2e60fb71d5b0719a22c2598b762c3ecad98b285890638b11425858909218e584204490972c48f16e6ba36b48ad9612ba1d630ead93f39c58d691370e72cc5383d84191e0b2c595b2fa478b091e56c7b124564e91ac5b9ae0832b64798b68d230c71373a411e6196618e71838d7f0918d6c589f96256c2e6c6858afa584509d26b8254d72b65babe0f613e2bcb30d7ad24fc5acbe9692cc68c42d8b2b69191e0d71ecb734d39)
(br 172
(k 8 12 0x8d9392cc6b4d1a3658cc3af6a199e2365ac1e260a86302b09ee34c2364c84ca86132978a18be97b16267ad28d8d1a5e6085897315b2e666ccf19334697a723023026784fd813056138c1ae4fd3916b15d2d66b98255c4fc2ccc1584979433ac23658c5accb48c46d5b1932b648c5ccad88da4663af635c0f15ecc09f64dcb989c8b5b02ad8d730c56caf8c318115f302588af98291ac2748264d713f2d2a183ac38d612cc31ca11f62d2346585812e6a182244fc7d584d7304112305613a43ad2f16932e5cd5d17361d5f27e4bc71b4659861cb356c56cb493f28456ce91ab1d630ead9ae2e661d434e4e7)
(br 182
(k 8 13 0x4ec71aba8d837a8606f575570f15ac1d6678d314339c71b461433c46b8859c61427398e15f38c5a4c0a8e48c60471afa1d6b596218b2866785fc7da46658224609ee16b224cb16e6b8d3244a08b163ca394133c63d3b2be3045a52f38c2462c569121051a7eb49022d2d089092f2241a238c38c25cd11d439112609ceb083ad6915d2010a50e56938c34248873ad2304304eb5847890a2462b650c6bd5f2ae5ac5ad5d6a430c5ad5d16b10a574c10ababa90b422d62d6abb02302224908b5923305613a45ac5ad5b2862b618eaf8b088d8c131d2318674863cb5a16216b49a22420fa4f9ae34c35c48ca3891ad60d757d5d30415d5ad230d751c2fc6babe9f9d60d19175f452abe0b145ccd9a330e2954738c60c50d7d1635a49f89fa463966bc9196951c18661d4718348d5b0b731e51d5f39d39)
(k 9 18 0xcf090abac48e91430f156caf878ad655c2fe366bd874ad61f6a3abac49821af57c57c73aba1d6b5a7218f2be5ad391d2c68908cb0e74e41c69c9621f54e4908e22ba4c8e90fb0b739c35d2317f51c24674ad62f663c3a5892d6af839ce31d6be982b0838cb48e70e70d748d3f5841dd584993124e468cc10fb5a4b5a8e1822d658da11635a5571a30e750c68ca19c63a445d572fe30e3ed892c20c72c2748d75ad5b6043a46083a57f57c30475aae2ae50c8d8909d2ad868c38daf57ca196b2ae9c81ce60838c73ac697875ad62c69ca8e22ebe92314351cc109c9c6518449431825b89c9961864ed7f0eb5ad5b1432e65bc18631d5b0c348d6b3a42d619e16e738eb68cc11634e43426bcc11d674aaec088d9390eb5ac74aba2d61ae2f6af98617b63ce70e75f45ad4118f18b0b1182be8b739c63d232761d639d470c35ad815847d0c09693042723dd6b0bf4bcab865ac23023dd4333c28625eb18f7182b4961344698c085fd475a45fc45c42d39604beab62d22fe6cc1828b9a95f53957c34c0b734cd1ae6c08d1ad219eb1aae28e60c5a55715f28e2d2abb122d2bfaba0b72343d84787b304316b4abe0f6588b493b2be6785a55f4bca0ac27182ba584b761c5749d15d2d62fe5ad5f1a3302be8918cf2beb08afad26085cd5d0d75acc085ad8b1aeb0a7e759220e34e42360d1abe9c95742c316af93f10a63d2f2827185fd3f3ad69017e8d8ab9472bed18f2a7e718d71eeb4b12071484e91630851694e55f6341c6a3842ce30c33a4bf9432d6ad8304e31a33ad57604a5))))
(br 174
(k 8 15 0x39d8f3061cea3833ce30d748c9f95e304e72dc304eb1c231e1635b470b065eda11670cf0e738cc128c3047593117f4fce9048d8f584a395f32c2c260827c679821829f86093f2be659d62827084c5413424fc1626587096630475abe74ad630263467867b164c46582f66790b38c57ceb1691595b4d09ce60aae2825cc584d08599d20b1936919825a427cfb35c698b493f18f6841b49887d82487148da12d2d88e93841ec51cc190b4fc504b4b422d242d3110b28e60863d7316161cbd8488c162ccf38d1b)
(k 9 17 0xe948c25e39d871895cc4bd6350c27e48d615acb3835e7d860a463ac48ccb5841ceb1a5e0c7a46b09d21613a4a192f091ac26087db12b6874ad6a3844868ce31ce6086796132c3052f1933422ce584585a31a35fd233a417f3a435cc148c4bd735ad590d19733043426093139c708d19d60cf2dc42cc11ce698608305a343c9b9d2abb020b135c678d10e134c4fceb14339c12f51c27e17e8d8f7685e52442824bce3294166ab92f2861a646cc711b2c4e10bfa8e55d311c46c4306d8aae25e7389f9d642862ccf21658c2fe59cc5abe978bd8b33168b9c635d43058a2e57c858e755cb585994312f39cfb1432d616635c9b3dc5644bd0b3acc102daaf9af46caf99e0b733cd338c738e155c6cc2ceabafa97870ad618234d4305985fcb346ce31ce3ac4fc8d828cb368ce11431d63ec8712f2fe6dcd188da7edda8ec483662cd1738cb58eb0eb0b7286738a38b32be60cb193b38d6d16713761cb18c4a7e2464fcb59ae16b4fc1c49f9660f6cf97f46c5ac5ba5e1c633e4fcfb26e50c599467083ec919824bc51ccb0830fb2bcb72d6c0ac2b4825e038a8667a36988cb143605632be5c4ab824633cb889176498b1a42831eb68b6a625c4cb2b26042d69198e7485ecc1a36346a18a395760433c55ca38e2988a0846d71564d88c6a6242ad21315f41474bd632d659c51cc796b55d81059d2368cb98d1ad25ad590b59471f4c085ada311b5a559286b88605575b4c13c435216e3a581584624c98d19875b430e748b497b30561064d633a4cb57c2da609610cf6041ce60ad216e1225b4c134d570c38f133c74868460ada166c08b687d5a4e750d21)))
(br 74
(k 9 16 0x3028c9822a835c58418b46589282708eb2440e2708919de8daba0639ce2366188d87197b50c6ba2e1ae34d6b08934559045ce356c698fb38c5cd2f56445c5ed5905ece745d5b50cfb18e46cbf92f186b18564ad9de3ad6b04cb4621e0de31ce70e734d172d6abb0207b9a63bc7586b84c9de918c38c58bb2b648d1739d815845ac62462d895ecc78bdabeab8c4838d8f5ed6105b94724673afe24635c48ceb5ada91730eb5acbd838d6946d59574c10d7071a2e698b09a21a245caf0d730c1a270ac61867b86386b8de1c234c8b0b71f4619420550eb194d71a62d27b8194b497d48cef15f2d215f4dca11593025a50f38cc102fd6b15f30c8787ca2e574d70f90f9384a11a24e838c650d30caac90a9c8698b484c9a6a18b595d2d21a655cad96b6053907588d09916e738aab0850c652141ae574a181af39d175f5570e306f0e745c65584b5b522d2529829084c850d6311b56d7d1f60cf58d4105cd81286122ad99eb587188d99d18d1d6a199e0cf6756b1f6ac8ce95928625ec58d31f650569065c75b1a3ec39d9d564d13c5a5)
(k 8 15 0xc4a821c4658ac82d650c714649b8d1ac62d62864d871b46418971632be50ad26081751b0e91c64dc55d7d0878fb38c3ecc70a135d690b49592be4d871b46328604e3464c1061ca13a4a1a423680c145c7d9c611738ca099e08c9c625c7d982688ef5a485050abe2be55ca9282c6821e3bcb58fb1d61f65ece356c4643287494366c35cb59864bd590c30ad9c61c6d1a1e4dd5716b1233bc30ccf19610f3bc25e7792e2ac186779f6688244d73dc43c20d231f67583785ccaba1e8b88b95604f43ca103dd5f4bc625433ec43c9b8fb68ce35a4c15fcc58c32b22b2b9830d5f5b4a181c687a2eab861ac617eb587583dc609c68b8c30f90853ac4dce33444dc35c688ab1b4e15a43a44c8c383a4639a31b4c143c9b88789910f22e264c11545ac912841863dc12eb69693e4d716b3ac3048b9c616b1b4e11953916b1d20c127250ada061c6d15e74ab6c087b89c96b3ad69485a5)))))))
(br 116
(br 112
(br 97
(k 8 14 0x2cebe87d8578b3564ad8b38ad95eaa91abd9472d658cad87d95e36a7257d85059835d7f48c7db0ac082fe22d5908b0beb4aad9632c2c09451b416156c8f0b0ab611aac96657864ca2afa584c2abed68ca861c23cfb56c23cb3861c8f13b35d6148d810584fb08f48cb1b02598919631663ed8d52451c28ead95f1232b66b8ad15f2cc750be8479f6ad8eb18117d5fd230d99815f456966a4aea3025aca39a10c2a9216b28e24cb32bc2ce5793b23cd08c28eb57c8d11b1d62aaadb5a08f1ec2b63e92e3ac0af59c590af342488b38f2284b36555d)
(k 9 15 0xd69a51b491851d3f0cface918caab655d496042d65553913f15eb184fd3959c5ac28e9fa7227e6049f56caf84e48d6358503ed6b2aa57d8506d262be8ad8b9ab22b242c5bace57dad057da364cab9955254515b16b11414e27d3f0b713ead84f9663a848d9f655751572ea5ac17346cabab251c11a5789f5acb08b985acaf11eb38de5983d8b9a361f6b58a708d23c5ba7e16639c5b88f1472bd5b5740d293a11e8d9634e416f56cb19672d691b02369750604baa46ad82cd812b629d7317517f2b65d56b554b1848d6b59c56d5f6145d4ad87188f6042cec0a46a4856cb5aaa31e5ad4126e57c57dad574c70be8b5b022d6624c689cafa585a515f5146d16761c6fd6b1675f439d7356458c56d8715b5cc2b64fd235ad8115b1672b639cb5ae6a294119f28a27258cf313931cc6aaa57d8515f2b65542956b0a561ca08c386e55b216af86c55f5ac6d5d418450456d7d15b61c7504f8c2ca8a50be9ce2fe61439d5b14aca9871750ca93a5d57f15b0b39764ed7f61c2ed3f48d811735154913f12e4c439c36ab65ac7990b1ce236d0a362d9ad1e42c8de598379592b651c970f34fc4fcc2abe468b98469572be24a162e68d93b2cc234af92e2e646d3f16b28ead93e2d6554af84dc6b5732cc5acbaabed08b18342aab2ab5a622d657d3f1730c75555b1ec1ecb7574d7))
(br 115
(br 107
(k 9 16 0x510c10890c11f4a3ab64c5950b099528e1dc8913a22825c9d0fabe83789f97d1dc2c6aca4651c6d0c0a465842ea919310b8a62c0afa3025f478ab2302181565856b45754501858127448c22c56c4d23c5515b51498b2a4c8ac8be8ad95917f043d235845565417f65458ac66947d60549024656d7f654a1b02b882c691a924fcb8b1a0ac93b604655630acab678afec28af8c2a162b20f62dcbf9a76155b4e45fcca84c557139565a106f63c1642247d0be304c293f10b4c4b728eae91a1950ad96ebab2ab18caac2918caa8e5f58104b87b5d49f8459823ea9207d525ad0ad95b1543e9362c5752865842c22b658aea6082ea3eb02d8ae215f5d46055b6142aea497514930a5c4116b8aea2a9313c416d1bc60b422bec2860d632aa2c6a3a469082dcbeab6a28ea30a5046158116330ac384b93f2b64c55d185292172605215f42726c585242172aeaaa302a2826d2313e25c2fe554b984c84ca42b0a460ee608c295d2cc5507946f56131237aaba926158127207d6845babaad82c55b51456d316545d)
(k 9 14 0x4287d24c2cc2141bd21121584af1611f48d0930fa3a8ae83e83e8da23c4595e588c095d0ada8e11e91aea28e48c790b91312bc60457ab658c604795f428e274b90af565ad0bb09d56c0fe2a93611e2b6599312bd950fb14716e11ebeab611e9196205c9664e84e8aca6e918ca9451852bad5ab602a89b24cb315d56c4e52358c24c5c8aeab62be439822e83e847a462cc286126bd8c092158cb31634c4919360f612c4e44c57526c5247d17511e2ead0843afa8b83d8870a48fa2249316613a1e2b1891aea4db2aad85856307d0608faa49851714c5750c10c11f53928a7d8ea6393911e32abaa4611eac8b09755f45b8aeaae0164b72deca95d23caf0aeb5e13f4e46055b1735d4306adac23d8378beab627d572cc24c57c4795b27e4d8b702349b17c68c8f55c58c51cb327e56caf38c1265c85556f48c9f95b13f2bc655594dc4fd4334c126ad8478fb3044b8ad9660b8aeaad8b1867c5bd715d49cab6478b8ac22fcbfa4616656c6242b62b6b798e11ea484dac6ba96148c99048cfb23c5f9372c42b69b89b234c3))
(br 121
(k 9 17 0x48c4989193e2aa4bc25eaa93248ca085792f5ccb315550c4bc9f99b0b35f45142342e59348411e908af2946544bc8594a14aa38b731204e8892bca512115e4e4b92358508d1852655d5542cd4116b08d58c2c6cb8b12ce0fe5389096eb78c78aaade2ce5257f09d51c35aca94158c8f0ba97f23c438a496e9fa466585052316227c75a6e2fe1632f65fd550af66ca09960c295e15e97996b993730c294cf98f2de5756b2fe5bc2956770c64c5153b2c6d782bcb7966a08aa95710b59ca18ca94158c970eb0b894a14a9082eaba514485952b2aab36132514514c318527c264b91395642e48d0c6a2e5ac485953125c4a50af2dea0ae60da28ab885c8caa8a909415f455caa9491951955cd590b3484f102e982167524aa860ab25750b04fa4211ea494a2ae5cceb4dc9f8b38099655612b2c0858aeabf8bfad61755558f15931e1815ad7f2764f858846b1eb185cd611615ad3f48cd708d2fa5d45bc0875644889b29d732865545653727c15e5745bae65ad3f02aacfad658c67d671755bc8f1672d69f8b595926e5bc9f48cd3)
(br 133
(br 105
(k 8 12 0x4c89f04193ead87759cad89f1232b69087715b524911bc1ecb392258cad87348c2241ec5d0a22353127e2c89f8289320ee3784f21c11a9893f2bc21e4382486093a236368b589f8b2182a49225f8438a488730491891a7e5384fc658832dc4fca71cc29c56cb706095b20c4897e6b8af898ae61229b848ab62464c4ad9ae1ae56c9b8e64f8b58b5a7e0b7654b5ab6579620d713756c4f91e0da4c4ba8448b9a62b58c696b2b232eb18ba93156d232fc2fcb99372bc5ac578c10d191e5ad2357cc3)
(k 9 17 0x142302a48aa8174316c42aa9c9451e45d5490ad95e32a57d63484850aab0a52423d5b27e29229c52477242b184788b89193f326d18ee2fd5f26c43c5784e985282528b895d4c456cc2abe0bf15eafa7e1672c6504a52be14a3c53f1dc0c65f88709f90e53a465885ad7f0792ba2ba5fd634c42babf95e087b2648d492949f96e1492b62c64db0209b525750604a55245f55b1850c0b2aa486554930a45ab25895d15905faea5295d57c5b82bc08f43d952baac8538ba48c136908c09752bea494a31996608be8918a52fc4b8b70991972be5897f2b65798607b04d0fa3c8c115e20c1944488322c2babf8bfaae246b38ee37827c4e9d62344c83c87b144448575414c4292b195b08d1544ea462c867cc98b1a46242c3ab6bab2a4f96331e504a2ae615b64d5915b57430eadaaa091b0232aba98756caa8aaababf860a762ba5255726c2ae56d7306f59c26d6315b45c2ae2fa4d8f20de504c49323122caea2ce55cbaa8a28a2fa6046d70457ca28b995f2c65d5496345ac6555b03cabe524a09b12feaf8b3ad65040c55529237aea2b615f554a495b5d49b16718f0d895eafad6a28ad8c3ab25ad81167031554b18baabec6b0a19324630a48c6f59cb6855d0f58c6055b1955540776857557c57c3789b61d2129426430457d5915f0da484a494a17e5b85f8604c39755fd5b18757d2326c5ac9b825c7508f234292bf93e9185b47511aaf8504afb0a2be90847a92528b217559cab8baab633e59d6b1712ba5542cc60a92bf84796b57c59c9098509ba92bf8b5abe528de618b38b9ab20c3b02ac95d2eab18ae8c155c1955fc9cab22dcc395d2eaad8ad95917509f16ec9a922b256d5d4dcb58ba85930a2b6368b395b2eaa4afa30a16b4c55d50456c56d7518716b605590d8aea6054948c4e4a29752e2524ae8295b16155f2c4d7))
(br 97
(br 105
(k 7 12 0x2ba55cb18abae611b2fd6704996b0de15527d471b423c5acbf2241553364dd9f23c7b0c3a8e5ac2fc5845b94723c8d1625784485b83a84696e478d71ec5d4af57d5b0d726e0b595b1d59f23c2356f0ad8baac23a89b57c589820d727c9b8b58625813365ac7b67d5b0cd89956d6f19f16b56d6723c1814ec8dace2ceb78c097556cbf13918756cc681ed5b16b59d7557d23)
(k 9 20 0x2c457b2611e264b712359c1811e4b191b2cc1b44d91b2c62cc2cc3695e2c55b03885923c0ae59830a364c9f615e9bafa1662421e4fb08f2c42ea91a6e2b456c9b8faca81f64491e0ad0da7d85791257c5549b2622422b2c08beab62beb3a463022de918aface5993207b48d371142cc908b5a8a05c5473ed6f16b59c66d231235bcbe95522e4785ac67d2328e479f62cd5b01ed6f48d3713e5fc48c598ad8ad9851ec26c9716690abeba85980fec9a467d83c59302259548cbeaea5ad6f2fe4bd630b18b1a8e14948caa95f15f1af2fabaa421b55b2ce47856c484c289eaf86f2fe4bcb31492429b98213909b5555b0cf89cab6479f62fe59a363a8919490a4abe15e5994a132b182dc7507551c2441d47748c56c1dd231f40ae3b851cafa4656c8f17e5285f88f2349b0478af3ecb98bf0a5182af815cb70bfa922de478ee1165fa46588a48b78b1a929195d091932908292bfa46ad8ba846a42242a4abeb099617f564ad8adad630e1bd4714716f2eac985fcb35ac9d89d8b30b35ad67078b0a5c4336c2aea5755b2c6aa82cc9daaa2e2b585acb359c514695873022e2baab60da3c5635f451c599632cea08555472b6b98305a518556c32cb357c9b82d64f858d8519530ea48a4b1a5c57f3c4524b39930bf58456d6b15b2c20f2565851952b6694695615241e4a4ace30a13b136a4b2a5ad635fd8118d57c2fad68ad9872c6c295f4e45fcb386c59f56cb58b5ac6166166bf8ada6e58d710b68ea36252abe0a52fc51cbeafea4aea918be8ad97d16448cbe936246b0863b2a13648c5f457d4707b48c5b861cb083eaeaafa2ead8308af8f62bec3a763a8b98bb15f1762c837a760af91e8b86f56c22ead97326ca5484d7))
(k 9 19 0x5fd0f2de5cd491164fc484c6abe2ea2465d5491d42464d96f14e24656c4d9164689fa5e07516748d7550432aad95f12128227d7505d47513e7d82eaa48ea6583a8ca875524af89f56c9d15e1365049931c116469412fc0f64783a89f3ec2b68792f2be27c9b3043049f860a5e15d2443e92f57c15f304772342624da827181d49d077234a08c70acb020c123432c7b5242461648d13e9082e87b0c12345cd3f574910fb196579a616f32cb58274c12624584e85b1645bc8795516b48c1964e89b57c7b10f11a5d41ed5d02eb1290ab6185164ae89b0c109b48d8b048aba48c2443ea4213aafab64f8c5a826b83e89895b46c23c5d47d1546047307d8fa14923c4388314e3d8918e660820cc115d46c9107b2e6504a185b9f6182af95e2361674bc4bd590a74fc26c48a1e0fa2455f3042b26097e718ae9812b627ec68654c127221ec0821ead93f66cafabaa38c083ed5b2825ccaf93f57405543cb995f56d492dc43c5ccc115b2624fd5d1742b630a4e8a49822c25653f6049c85241f44eae23aaea9199630232a2ae48aba1852ba4889f0ae922af98208b1bc574a496e27c2dcac90e0de21c5b8aa9f813ccb1592be5f85ad85245230989232fc878538fb2864f8a38aead62e65b87dab29f8e61594c49f95f2464d8a38b72b2196af8aea62579a627e64cc589f8aead62d6a39592beb98aea62182878ac95f2eaad9410b096b17f34aad96760418b584af9676b53915f0ea5257548cd72c42be0b24f8ad9362b627c7b35c524cb0cb2929781e4cb5040e265851d5b2bec28d2a922b29c8246ac86bab6b886594708f1aeadb0a21e21e48ccb52459cad8229f65784d95b1731a52e6a49965b8458d738c26c56c56d4932cab97ec0835c6d038ab2a48a4aea15b1b157d755c4c12c4a5))))))
(br 120
(br 103
(br 46
(k 9 14 0x46cb58c0aca65448432ca91a25257518750c56c5ccb595f2b66b82c97e0fa428a18ad9ae90a722ce68cc398b18b2ce32ab19e62aa5f4b2a861636c45cd652d28d96d0b4ada0aa95b6548112a3451b1551955b5631b9159654aa8d8969595874e4910a11951f456cba8fa46d9711b5ccb315928aa182a47d4c42d657d75098a36b99ae1955d4b4859d955246baea634b4835d754fc7ba8a2ceac8ca86baea1f5311942fc438d715b28e57ca4aea2caa18908d70fa9cada27e13f65431a4596561d3918d3dc5f4655652d65a51b062d455a4be856d7d6545ec989692fab2b6248bb625e5b44e4635b124450c31eaa9756f45d56d097aaa5d4a1a62262b2b0e0b9aaa57c2445fac69785f52f2b6ba8baa8617d554baa36d18b98baace16722c216b99632fd2f01f5634bcc10d8ac60fabaa3628e30ead9734e5956bc5944e5950d8b2a604368c0a92608095655d51431ae908aa2be60aea0871a36845247d5d4b48c11692ea6546bd7d2ca1f5b146d57)
(br 70
(k 8 15 0xb38a3865ac656c132ac848ab6eca3608f2652f06b89896628a63460ace4cad62362920de68982ab8d284a8d130490a86048b0a30aac9320e33046f1c40798aca36489452cc2445acf32aeb38aca864c5d921461451d2f0a930a8d9432ae1ae0592648d96630a1ee4299629c4fcd10c69655256b2ceb5ad68d96656c718318f332d8507bace2ccd128638922059c712bd6b0af4bc2bd4306b9675ad3f16b3dcaba8a3041a2388590b3b1a2ae60a923eb621021f4ab86591e29c5ac6884fc9115e1f4a294eb386155b30e30e5ec5956b59c46daf18727e6545958516559d7316516b5b45959528ac596616d0916155b13f12a1e66882dc916157315b58c55caf96b62c56cb596559cd70b5ada51461d5950d39)
(k 9 16 0x55c3e96b2b206d5f42fa8d8fa0d28fa5657d4bc2b225ec08faca8caaae3025941f5955acc10be982595430caa920b74bc59c614915ac28eca8fa55ca190ad88242448a90a91942685492aa28be9651211aeca86516532a29c890ca952658a11545aca38718658e32a42cafa3eaea0855b46542c86d56461461c59595254508538da2a82c89f96330ec282aa42134910fa9c89f8af055d6b262ba8b5941614c09ad114ac8236aa88d9556b4c6981114910c307115ea29590951869882c8b5898a822a9ae0552545f93121c2a43cc8d93961490922be8f68c284992330cc09456c42cc196c29212441b1614912fc152489aeb581653130256437b0eb2821c15b46c909162429c92255cbf05915e2a4908418e60ca4a9c61521142153105f0ca1c49108b122909961e614122c58c73037a363d92a0f61431bc8b4841bca91850e620c6147b03db0a22845a422c9ae1e82ca6049c96638c594be9ae2a85acf727ea28da4c84c93911b5b45b42657d099594550a19ee4fd450509655145f58d0a2b5a2643cc2151b25e2c6abb2a5f5d9098aaa514b28e232a5f46594319527ea28b299546c5f4619452bc2bc4c8a9245b118f242644b886595b684d8afa2d6b284398f654a18d75142e21c57d055655a907b1c6372ca8ca95eb68b391b28632c46c65bba0c7b626a5d55945b454b2a98aea2fa5645656515535a0aab29222eaa28c396b5b45acb185958f5cc2aa55c5562c154b1ab65b5954e43d1391872da28ad8b5a1a952498aea2da56cb18978599572da0f646d6312f59d4914911b63d715d5951f481)))
(br 115
(k 8 16 0x7d0b10fad78d790a25ec196d037a5e2c4255576540fa518b768c03eb2a9c85a53908156cad2bc38d2f15b55c4dad23ac508918eb4dc5a4e3058c810858aa4c9e65985f5570552dd5b07d5541d697a62ba8598aca721592c689a5e1952b6a48b312aab98215b1d60f61d42e936d18af50cc70c7075aae60875a5e5f8598c184086f05f6fc5b53b2cd7f05baea2b423465475305570c296944cac8bf4bc2cc2bc55d8f0b31d6a3ada2ca2bcbaa8a1562daaf8caaae2daad9691f4234408af88f68cc3ab228a56455d95555390b2a8a28e5956d2b2a19a213a56c0eb655490de608bf8608b1aeaca8b1a820fad88baaae79830e378d69361462dc4cb0a0816546144eb0e58ab62ea3049f9d69c85b58750cd7)
(k 9 15 0x32c5b821c559022356d0654892dc759222ce2cd593441bc2e84bc65afa04a8fabe9822ceac962091344659021561626091a25e15e29c304c72ae2fc9c962498304af17e31c990d10cb1ec2046392e1a2254c10989824fceb2dce302fc5baea5884d848d4716d57cb11752e26157556c5d56317f27660d6718328eb7a3623616656c2464c996b882b6564592645d4b16156b09909d484a4aae2ae23455c6f06d5ac0dab78a4aae5fc17d1f54930aba847ad6589826b840822c8f16e2ca654b38b22462caad9321121656145923457cc196b63416457c9926c28e3685fd5b2bed68b189d1642d6c2ace0d640823d8328e57c4ea42589ae9c8b58752726398608f29c9793f0991660faba8c1058b822b22c571159162c28c298630a468e089c922b28cd96548d6b02ea921f43ad5728a29255c255752b22923e9820c1aceeaab24c96b1495d45255776455c8d13e182588811f407b2c47d1822e89902cb0a174916c451cab862d8f58c5653f4e5950ca8a48faba8910912654135c216539412ca2ca1826389794e498304c70a728a26c3e846ca711e4895635c7505d0b19695bd4118242c2ceb29431ae9f96e2722de5c47d0c11474e56d123149614b687b8b3a36b493f2443045a491362b285aca71852d27b93f5148d344f3)))
(br 112
(br 156
(br 105
(k 9 15 0x42c1bc51c7390b23c0de8594746d8f1a33262b55f0575690b1b5ec295e10b2bc6849f44c9b9615acd72e659cba83595d2bd6907dae6166aa82ccaf59c15eb4ac6c2b1e0c9966d19732ceaf8f60b76bc34647abead85b8ae937193316d185aca38b5abe6bb1e11b63c2aac58c1abec48c3336b391e2eaad89b847ab60c1a36b383dab66b859d5b2cc156b395b0d71662dd5f62caf48c04691eb394e11e2ecd716110b59cb091a27c8f0fb2ce35d6b16b50c27c38c7d95e35d1b04fa6e798b98b99ae59ca195b06b962c596e2885d8b58b5a86568468b713e2b51b16b18948c8f03589f35ca19e62f82ec8595f28e4785790b10b23d6b05790e2b427c8f46cb31672ba2ce57857ac656c50cadad61e62bc4f8b75cc634c49652e6af857c919a108163c48cc79a1255d531a615751ed3f1552ba2c6be8b2b0e07b2ca899435ac2d68991a161235670c78f62ce468e70e342c5d15d2ce57c62c204bb2b62cab5ac20c5a2612a38d5b23c23cb30b5902a18b5ace11e59ca91bcad18b28628e5ac5ad7d10b0cbb16b5ae6598a396b16956c8f46c0f64a8ad11e2ca53830a2c8f6508254a116b29cb12dccf)
(br 103
(k 7 13 0x51ae65ec2bad7ac60c3b5ebd96350c6bd5b30a5ed952ba5ac31a26848acac38a31b91432cec7859cbda2ebe96b0a528d751892ca2d658d2f2dc2dcaf55411e48841859cc5922478a335c03e96245ace0b111ab394728c2c446ae616259cb715a53832a4a8af18546c5b922ada461c62dcb995b16b1ecb39af57c55557)
(br 107
(k 9 14 0x7f2ec30c4eabe20c5782a4b113e528b29162c62babf87914a12a4ea465a55f13e102574af1ec5d45282ba6b47b16230d7f48c6b55f56c2cab595b0c48ba2c4bb4fc63c4f93f06858556459caf2c24fc2b6578ca9755fd5d05bb1e1615acc193e15d2c448cb58d663c285832bcfb1ed1b0c7ad62c69b8e72c62c4fb1636bc5558726e528738b1a164b87d835e7d96ec18c19ce1cea38aa850a6e85ab638217f42cb1ad256d5f05acb0a2e7d88b96b5a4afa7e02bb122c65ad0b20c42c15cc191a2dcbb1ce02b9525d8c79ad20c56c4194761416428435574b12eacf96b2c660d5b1835746156b5fc58d8f0b13129f86256b1ad18f6255d59c20c584fb2b6af8f62ce15f1ec6d03691b2baf8afe07b1424a83d8da4e9869191e0aba16c78ab93e31657863d5d28e8d8c2846a46b5860ccba462d6b99374fcf30c7aea2d648d3f16b27e27e6243d8164792c52329c5d49f93e24623464cb98a712356c7b2bc61c2d691891b1659473a7e2d64fcadaea15d48c9b9472b6578c797f5843ec5851b27e4fb0655ca3)
(k 9 15 0x2dc4f8aa95b44c5a44b813ca11232b55f04a95f60c5093e7d85d45f46d28456cbaaaa38228468d3757c5d461cba8f246cb184a93a0b2369f62be4dd6723c1ce59c8f08b91e1ed5f057d8323c798af95a55c9f0ad08b0fb64ca391e59d2f2cc48c31a568c28b9abe03592a2b5bf59d2304ab064b9f63062ba1b4a115aad855427afe18956d5f0d62be164254aeac23cc910afafec19665784dca19675d42ba5089d2dc25448c6d17f2ce312adabe18568c4e995091ab6ae83689d2ba3d89b96b2ba13aadb06ba91e2e656d1b1672fe0e742c39d8f246478aaa5e11eafac62463065ac23cafa1635e8d96630a26e4788d8478d65094a1af2be478b756caf31c15e3262bc9d5544dc14a9b93a47816b5d58f23d2329c42c58cf325e5988f39c5d82ce4e91e6384789195b08f0ad91eb09432b4e71625789f8e714a62448cb12dc23c798b397618d274c713f2dc2aa8595e6146145795f2d211eaab1248885a7ebf91e7392f1e62ac57cbb0599ce2ea4794611e46cc708b0e723c25c45abe2945a52f0e326e9f96e11e1ce42cb31670a52cce31950970da294b115f634655613ecaf60c27557163123274372aaaea4fc31caf29c15a598a7116063cb339cad17629d3f0e730e1ce9f9460e72b4638a32bc1163e857c4d2949f96e2aa4dcf3594d1))))
(br 186
(br 121
(k 8 13 0x1553ac52829464c9742cb58b38eb03a8a55a475aaab985cd6f48cc70c5ade63cd30b396557461491ade2e65785cd554bc31e859191675a45bcb3a8239cd10e710b342102739a2bf8be8b997d204a396b2fe619660a763c5b8598b9a16284aa847ace6387b29c68b1e6a4be966284aa863c8f59cbb18f62c4fc18b5bd2331e42c9f91e27cd317d30d3702eb1e51c17430ac78de2360ba8590251cb316731e2ca68ad2117554a494a2c662c62d5d0aea36b3a460c49835ccb39652d28da7e2aa13e5993f246b59ae1691d64a8d085992f5a4529a24fd43)
(br 141
(k 9 16 0x34463c63c2e8a555c35d6b15d594cf1731c627c6bcc760c12ec196b30c18f24cb316e2d22d27194a16319351cb5966226575311af262b195d13155d8f28e71855ca3b1ea198e2d66182c6989522c2344594955a4a485baba6b8ea8529a217d17d6bc5ad8b1b45247d2cc1f5632ca32aabb1e2925282c636baa5257d19318f50d4738cca8a51562dcbe99b58c62caead62c663caea8e8983d86bd5d1f41f54935ccf0c191318e5ad471b1575855041ec2c4478ba2945744fad613ea382c9611492ba588c793e5b8575312d233e5bd5b07b2ccc30b10b12dcd13ec23ca08bf8bf8f60b3654625af2faad85796f08f15ed79f6618ad96715d2923d8b182eab62b6a4b722ba2baea895292588b1b1a2fa3165cd41186b09ae2c60f66b8aeace15e67c67c7b56cc748c51cdc8870c727c4a8a116213e56859cada9263c5842cc50ccf55c2cd477557d07b03d93a24caf0c304e9ae918c7a16478274b12dc4f83595a3a82c4b715715d624a399b15742c8f1892fab783d90b16215a3aa47afa24c5f4a133c5d0a9059aae152b0baa162ae8918b319e4fc54a9211e12a578cf04799e5489f2b5950ad16f27e4a85689333c254388ad1664f8c189fa1627eb58b096763c8f594d3)
(k 9 18 0x408d7ac217d584a939ca08b29470e758451c33c6f2a4d315b2c216163cb5aca06f33d41344186b485a57d33c13e1ec1664fab616b27cb3a626984f93130c2ec59d6b1412e68583d90b29c57423cd356c2ed4333c6f17d0bb2b667863db95a56155c2621ae4c5831415ecbb0aea2e1aec18654e752439cd156c25c6553162c5cc588bb0795ec2ca4794756c6b99e22633c7189514e758549490ba5a4a489530c33c6195227c3ecd19ce152152a4a82be85686784aa7eea86b98d0cf2b5496542ce6793f07d952adaca34260ccaaba27e282679a2b0869869ab62b66b86855d5cc34cb9ace3456b11712e5ac504cf0e74fc1166793f63c19e58c5953f2a4282594cf27ec7bfa28227eb28464a099ec79471ceeaa865b829ccf18f50414e0daa099eea8aa94116b594d118f1a227c19eb99372dc1ecb298b216538b311e6782864797333c9b97626e1a2479ce378758598e32ce2fa6554333d8d09b8b26b856cad19e6187585394333c9b8c31ae58aae31e19363ccf0aab1e3ec5d95b45c3ac7d95b1cea38504cf48c55cc312360d6128c594ca82e8afb0a524a515515f30a47ad62c2568c2a8e16344cb705d0ab1bc6782ce37b2a0deb2881054969504a528c38cad0ab1f65b816e23c7d38cb39431f65889f96919e3ad613442dc6156b0505652dc2cd5714e688a4b2a294bb02958f163504a3b5e12eb396b052a823ad9b058d0b2f6d78aa9432fe2959b1a159d691ce2ce1a142cc19c6af85584e96b3acb71551ce66c1c6afb4250c5b96b1ecc709516b2cc42cb58fb23c166ea9490756151330d2f)))
(br 176
(k 9 17 0x2deb987bace292bf8af2cc58c7b8b198e2bc6994e918539d64fc5acd70d6b4a15e2fe655231d628267829d7326e35d3f6c40d71d4af1ae254bfb2a918eb057963654cf1370ea6b53f0b12822e9220ad9c62693f1e4b715b19e14e186b798f15e35c29ccf48c29d3f28c56c61d3f05fc7db4ac79a130635aca83d99562523048cd7b4ac78c79a1654b5ae616e63cb586ba46a0a360d30b715e4885252330c24491848a8267b2a5687d8b58970d76949f8eb05d33cb70e74bc798b7862c8f34c63cb79662d662cd705899e62c5242a45d12232a4a8ca93a6b8fb2dc0cf2dca730651a4632656c65461a465689b8be9872544dcc38d327e54acac0859cd11f61a327e689811a75748d0c3a7e2cec48aeb02ee8c48c19230b757db96b46e48d8d1bd223658dad5f45eca393b0a1afa51c6b54133c51d2f1a14fcc18bd9830ad30ebeabeea862dd50689662ba6b8aeb16798799412be276c7b5a31e68448dad08d18f6b5b9058b1e25e7d98b28eeaa360e3b1e68cc58adb5a8dafa17d2545398b1f60fa254d70dc8ea6896ed2816e9db420f639c34cb18af3cc97b1e25eb586b5b91a661d8955569)
(br 196
(k 9 14 0x26e3ac34ccf1af654bf966167614d716737a615190d796b2dec2a8227e316b79853ecc59c6284468b2362389661425bcd70713ece31ae35ea092307b3ec508920f60f6919575fda509f9f6b2a362ca29cab84655b0a959417d33cd313aab95d2dc5cd2f6041a6ab856c33d5d55c56d4331a3795a19555c3ad65091acea48a0862c972826b86bc5acd75fc34a6549d9aec5831c6994e13b614c79aeb3a4630a5fc6baaa0eb0d36158b27e18b34a6156f16763c9f89f8d71eebfa469baba0ca97d59d492d6574aab1a79833c379a631a254255651556b4548d150c5acab98e06f55429d6519b55ca30705650af98f34d5730a3795a37230c2a4c28a38b711e6896218635aaab1a31d2f1570d319e0e2d799e718712ccc588f344574c294259c316c2862d8531ef2824b4a6b8de34a34a478d68951a25747115b28ec28a19672dc55c50585174c70e32fe2cc226ab95b16e50cc7372b2851cd29a210b55dc10e31aeb29ad07185b9f6b28a1574b146c2cc614b9a8e4dc6942bd8535cb38d6a860d35acabaca0d70d129cf708d34d5515518113b59cb316b0b75fc4ed6735c2de91a6e1ee08f4dcd30598ea594d762d5d3cd69)
(k 9 16 0x31ca2863b1a604316ca858ad2634978574b125ea285892f60422c97afe07b34cb192f5acb715728c6042c4a293f302518589ad28a2d2be82c495604b750c0b348c5894113120d95068dd55a4cab426442557d0b3b42c68234d090b575850b30c723c6545ad850b15a45acb34644bcfb04a96e20d73055c8f2ce69afaa2a361a21734fc316c7aaaea84ab0265436ac0afa634555850b3b0a30aaa93f11b31c11e9f9a6a2829cd11ae2fe34262cd71fc65446cc5b0ab7831eb49ae2ceb58b486d5fc8f0615a135d3f574f30be8bead2a28b4aaa146b28b1829ccf34d57053aaa59423cdc8b70b714a594b118617f2aa59d6331d691556343ed814bc1f6b2862da568469448daf2e628e38d41141595850c5b0a30a31c4d0e316659c33d8b059ae6166be9432ce63baa16631db90b30af166698fb59473423caf17d62c38d652c5690bfaba2d2b39730d334462c51c30d6b464b99661af2ccb388f5f4634ae9f62fa3ed655151b0af06b5a130ab18ab986186a2815ebe986aa8c29f53426b55d0c7106b28b191b2ecb31a61671664dd5d09b91e11a4bc7396650d69046abac6863d6914aaa8b4aca689e638835aae8a0ad28d85a5575f433d2f1455ac2faa495d6545cca188db220af2928dafa18f2bc4fb625058b06c58b5f5430d117d50c61b4e1a35f466d85186b5868afeb48af945186978a2856cd318b5a57d55c2cebe8a4aae57c50cafad2c6856cd32d219546411e6bc44c9133d410d78c6b1667ad2292618c58b494933c56c5993e2bcd346d5d1bc19533d570ad93f16515e67a8604aab6698c594933d571bd8102464fd735741ee4197f17f30cc5ad259857523166166b4ace0d327eb49814dc2cd433ccad)))))
(br 96
(br 115
(br 88
(k 8 14 0xbe9595b498875aae5f811e5b857d5d12a63863827ab6498ab07719e458369463e8090b0e5756d18c1c44f04b1591c48b23c2da574908c62ba458a18da3e83e8ca2d2584a192a579c613e4842dc58ca398f2bed495957423c23c7723c3b8ee5646b1d6c1860d490a31dc4e8fa0771549f13b1833ac9513b34c112518ae87da422c6a491e25c4e89f5b5610319122b21f4953cc34c90890adaa183683e91e2169089f12a2b642ca398f1495655d55cd7)
(br 70
(k 8 18 0x23c524d71a2ab86ba72272554ab8d75642b64845550c57456d434c416635d5712150c34490a72292574491f407956c9d88935c35c7592a34a9c86845786bd812ba12612c79254e32921ad2c6c089d8fb58d9534aa498f0e316e4ed5d18113b5744ecaea92599ae166b885b5492ca688d28ca9c6554b2a423e81a336eca96556c9db0207d8eb654afa72688d48d496d69462cad8fb276caaba5c406bcd70e3734deb020f6275a5654b2ab61ae5753b0ca9816bc5756d0b78e3605833ed490359a23162bce31af3ed211542cc558eb048d7b1d62acd10f206b276ae86206b60435c7b2ba15d48d3b255a5068ad25755509559475571048da52cabd861d4717d174ab27690972b081f417cb92cc5a4b993f0b32e6a396f10b58c27d5735c485433cc21cae85589309c9a64782ad732b255d5502786224c3a83909a598499692b2a19720af38cb895d4c485)
(br 58
(k 9 16 0x2b609331cb30a1926216598908e6718fb16135c1612bc6b9c62ea684bf0d722410b2bc4f89a59aba10e568498a31862cc4845b46959516d594d158406109d12422c89584b735c1260fb24cd11165bb461a22ccf30ad12623c0af5749315610b24c24d5d1ac2dc9704f23c4907121c5083183788e2dc8931c7d0b31c604e9712dc7d35c3ec1359515aae8718d74841f48592630c3e8712cc132269ae1c632aab942292568de1211f469b460cab02166b8859abaad9233064785d4991ec4f96d16e7d85d45d4a115f2cd492d24842b4508a39665955d55c5ec2ea75a2638d2f06d50cc705b92e13948c1ccb723cd109f0d11d64ecb30508892642849f35c2426ba86798aa2462ba1ec931570931aca1ab62ba48ceb15f2ae858a18ae9ae2f60a30e4ab1a54ed2104495b24c9d84488f2acd158428e368499a257451cd713f4dc35d433cc0be598af02f9660f6ae86b2863dc309262425088591e08f51cab214b9031d73554b18b8a8657416e6386d55d31)
(k 8 12 0x12a61427d3909f0fa5b4caa4232a615811611616554905b90a16e4b8bf8f31461e64b9561722149f0d7274270b0a92564292b6aba30ac09395fcf32cc6b8c4aaa21c42ad2484c0a861690e46058b15d624b6ac25c9592da4285855d654c08b09955241c4b69430d7524c5aca2baaa8fad68214ab13e4ec2ac38cb716133c7d0ab21cf70c2ad22ba3e85d4c48ab214bd97f3165f5a1312ab8b4a5e0d1346ba921584b906d5614846242cc6bb5a9c8ababa31e614d0aeab6abe35c7b2163ec6bd5d1654e43ec9187d89d2e2be8b28f318e36b021740f66b87d98e18e598ab91e1c60f635c951f60c31342e966b08254e31660d62543d9ae37b2a06b214302d295551cb284a8b09654845955d24c276b2a460654841ec951752422e8638dabe9721ae1a535c951e64bca18d69830e0b2a5955d4e4137186cab42abab21a925412331c56d7d1b58117d32ab895d4c499))))
(br 121
(k 9 18 0x7b2840872162e8aaaeab98a529c15d5accb62c6b54333c599370ab0b48de16e3aaca29432ca199e16e1bc5a4cf234595751670678a759ccb13f2cd2306f19e16e172c4aae29c5286796905b936d782a82e972294a759410e294a74bd550ab16e0b327e3a8a542c1f47b91a9b9a215d234ac8b996e2942641eca517f30c5bc3e91a37828e59963234234ac8ae9216547b1212942c690aca578ab85f58b58c57573242083484a533c2d62425294e242ab8ae9570c5aae90b2a5649f0a399e2ba0d662ccf15e2c4731660732349b0f6d799758c29c5acaeb7e236c1858d5d33ccface19e2ba5884b91a2ce3d82647b0af2346f63c58c5248d1ab2ce11a595635745b89094a0e6b58524ae89d2c64689095d264528de0a712aae962bf863c2fe3a83dc6b106c7abab593e09d2bab98b99662e62e6aeb1e15d63c4e8b360cb196716707bababfad69fa4618151c59ca38c08b1b0a5d56b1b411a33c52ad26885bcb30c095e5bd63524654d68599630f62e8c494714708dacec796b3dc6149d2341eeb593e19e6183785c95e16635e1ecaf2642c663c8d59422cb718631e32e246c584eafe6556b27c7518f09b16eb189f13a58aba8c82b87b09916e0f62dd6f10b294524ae96f30c6f02455d2c218f575595cc62c4eca717f31e85aae32a3162dcac8caa76aeade4f815cc99362dc4fa7e9b9ae137554244aa89b10b136244aaa6e4f8564a716e23437ace11a6585b8c298118162c30d751bc31637ad217d31656464d8f55c5656f2762ba1b42748590628442c955ac9f35c1695bc5cd831592e6cd9632d66b96726e9f82aed096b2b263c9f1734fd430b908b0d60c9a1627c8718b1212bab39222e82e96550ca733cd3)
(br 117
(k 8 15 0x139564ba9490bf15914a63abe35c11e17535d0f525571751696156b04f8ab9366b855d5916e2be244caad638cb15741a529424d8957c23d5b2b211e2fc55a5e1ae2ea6396955c35d6b3455925e5aca39230a3b5a368d6abe6141f49197552448caf9571655ad5d175302344b294929448ccd96b1731312e6b58afaae5f848d8b2d6162b996132c2fc508cb56d690e6294af88f17331c55561161234316b495f147574b144c5946b5552e65c54321c0e32144783e88f2c4a50b0b1650c244acaaad68588b88d15a438c852c22d69c85556b2ae5855d23468cc3969052a92baafa388316b5aba2b2b9823d6956c0bf4bd8b2d605d5ac589aeaf85d5491af2e6afaae8599e2922b6678c726e2ccc3)
(k 9 18 0xa199e15f1ec618990c327d6115f0b492209b60458575174fb0ae8952bec78ba8488ea389211492be288f61223445d45d4aeb1e2e8b39574856503e92a169254aeac22d2428a484bcfb1c455d5f26c1f52123457c0aa3a86311a20c2dc9535c35c9895f0632621943891e4d8485611ad5a41b5811475d423d5d08796963d7117557c7d10f1f6b0a4261416763c95604485490fb08f51cb9aba045b1ed9ad236663d5f24463c584c286b92ad2855d495740e2f38835a45a55f564b115f03ed5f3443ed494bc2ea5a4d118eb2836838a922ca56cab95f5d4b4857d8f5c4b1294106254b10b09652c521166294990689220a513c469361bc2348507d2c412258a422ccab0c71ad2beb08851651612ac46c2dcab11635c3e8de57c570b0b020d76048d8c0a862c69cb5a2722c28786550f4848c95564c1f5752be3d8b1848a420ae0de3d92a0951ecb291b31c0aa3d9651b4991613025d41c55f05c92a4ca5e1a257c1acc70850856241acc715c2aa5cc8517518eafa5e52818c45857a3650c9086d5a45a4ac97355cae862c254d743c3684aad221e5a42a9551652e5210b1aaa5cd5d2beb0851c51d6946c15e8d8a51c446cb4ac61a2255430914846f23450c5cd4713b28eab8a38a3a3211ab4bce12a2922bc7116958c5ccababaac8464ab97308d5a5e763c18924450cab95b32623c554841b443c95604ba8d1ad2be8459192d25289d9e757cb133c0fa2b25c90a2ba2149109c92f2fe2e9360952ae31d370c75a4b70951561564d91a09710a2e84a8c7264272ac97d57c4e4af8de678ba855d752b24dcb49a22ea31c1bc578c709b35c5d48f3455f0b6abe3122da5f55f2ca9c86155f5d411e2be639a2ab8da1575d45f4b9ace4dcafa92528b3804ba42d7afa8793755c5f55b2d22d2ae8ab97d122af855d6718512ab495d0954e55915915717d59d4926e5a45255f294b142ce3))))
(br 121
(br 186
(k 8 12 0x39cb4b1e624b5821c5f2e42e4c7ace5141ce3e873a7e1ce678eb654584644595195143e86785148935c33c7d12e64c75b2a5881ce59ada28239c9f8fa32626e9f9672e42e42e4739412cd6916d2d60fa155953ac2e48c99519539ccf0eb3264fcde8b918f16e2aaca2e82dcf728a34265410eb4a8a1f4971411569797226c2aa978aaa165947d18f25e42c871451456143e96939cb31432ce51435d7326e9f84796f27e758ea2ae2ae236538625670a70a759c6bcc9ae6c78c7aae85aaa0b98b19734bca710b312abaaa25eb38b15a4216bfa6e2d255cb3937594a5)
(br 156
(k 7 13 0x2dab189fb06246b588d99e22c7f14622d3f35c4bc67aaa31eb2b1e73a7e33cc9873b6e59ae612f58ccb0c1a7e9b85cd3f50c16b2358d0cf31ed69852ca0dac4ace052a5e8d88d8b98cbada6bc615674fd2313f4dc2ce9f9a641833633d6b0cf65419e294b4ac6c7822d9514ab2aaa2361aeb182caaeac667a4634d8b)
(k 9 19 0x10e27e50cb90311a52045acac90e26c6d165294504a19221a6166ab8ab94a50c830830b95b4504b288d244c595a14e24c678469a61ee568a3a7e0d751c6985fc8d2ca7b835d474fc910b3aaede85fd551ae59c68cb3aae2aede850caa8e22aa539ee4fca514730ab6b1205b8b31c4f727e1ee19b6e45d29cc181751b55c62c85046b421ee58da530a4881c555286b28c798931608b1747b87128633642c9796558ca730611646d576f41632cca1a8e36aab84691b1a60b9b1eb18d32155505cc5d554a1aca5cb6225e50450cc59932cec485fd4716360cc49a131eb68d09836f433c35d1b0d6adea084ec5556723c67b12276738aaa5e3129f972b082b8b92b211b2e42d2d6922468439ee2ca6382e94735c14e1ee4db1620cb708117f3122c2ca8aa56459439d7f1d63e853829c46a46b38469ae488de0a72ac1f44891a5fc2d246d8f1224b8fe08dad24dd8f2fe0b7172245894dcd1ade63cd7858d8b35c2dc368b1aca5257f141312312b28c58a496ebf85c96563c1f4b159d230559167584591b1260fa0625c91a2fe4ece72cc8f0b914e2c66585395731216923458ac26b8c48ab9892c2459652c6b38235610b30810ba6ba364899e2ce5fc39c6b85acd759c65a4631216ebf8912ce9b835d9b2ca39d734fd5d1692ca39c68459cd6ad26145887b90a2d2698468166d791a34c85554739656c427e33c5991a19e34d651ce56a8a1235946855d15a2cac88216529656142cab98aa8fa33c594aa87d215951230cf2e4a28539651550595945d2948b17f0cf1652cc8d15d2ca738b28aa8aaaca5294e7b8b59a6d8819e2b4b914aecad20fa0d32e4c18b12dad69950c5a4632a598cf39c2aa678bd99548d655842340ae4796f48c678489950b7a4623c598aea6e122b491a2c448ccf1544dca562521)))
(br 115
(k 9 14 0xd7aea10e6785cad22ea17563ce32761c64ed5718f5042bc5153f2b65a4ad50c5b44fc919475d4a28adabe1452b64995e59afe2467d85d435c8b51c4e82cd472bc6788b5b44e8564811870fb2c56d2bc6557556c60cada7e518718a398f2b5430ad55c38c43d5b16d57c57c71ac615f2040baaf96215b1f4a28ea4589195b2be4e8918ada1e57cd30c1abe51c2e4b499519eb19431af56d7518728e654c496917f1f622d230ada46246c78a1a8e3a856c9707d2b2919625791e9c85d45496627e498599161665641c6ba9262349b0b92da514af01f45d2cc8f1b10c5aae30a2ae758ba5957527e518a28a2a7e5687d8cf17b2cc5d4eb1734fd390750750b36fcb9044dd563d6d0ab0b326c578b938c30eb6ab228e564b19164ed694bc5d42161f47508587d1d4af5b4372c58855941544d91a272ac8549390c1a7232aab8fa272584b28caaeab6832a57a72acab618510f11ead9361751d45858b09b17f22d5b1f41369c844d6162caa88f15b3ec485432bc9708f2fe08b56c6b856cb126c56cfb2bc34c139654552b217e5fcf726c1d426c35ead91e2de7dada564af16d30643c43c8b08b0b126c7d95e34a654b2ade3eac291835c9b4fcb7)
(k 9 15 0x5048b1651432c2a094625e316b595b2861464bc116528a19622d6b2996ba897b0e0cb22d3f021e4794a11eb593f5d40a7294558cb99e4791617518e1625fafe97a167582724794a34cad8294ad91e8d8478930d72944e45292e19653a7e18b08d1f44d8588b4a8252b1e1eebf84e51b1692aa2da7daea9787b84bc7daea25e7b94a34d5f0b0abe46d5b0d312f0fa09797656d8313962c8f13935d5f4fcb7014a5babec59431a65585757b2e656c5a54308d55c32c58aea17217555ca506555d46c65922c485389caca5d4595570c3ae618929569052ae6baa5e10a2bac48458b4a36236489635848d5542ce2e656d3917555ca31612b607129440aea162578aa8baaceb199615e56a1e1694bc2bd3916d25eba8baaaeaf8b084689146c11ab085cd1b2956902d24188f1c4a512a19646c588fa2d20b252902655751692b54133c0912be2c414e57c852952f0a532c5bb6215e3169f8ae95546d8915d2b42c458c5a56718e2ccb394aaf95f14614e4294a3ad5515f2c52f08125e0a095523c518854bca533c17456c175552be11e59d41294cb016454a8252852aaa5baea08d90a6240b32142c6d791e978ad99628d752942eab49372dc22c5a51b081047af6214a48c4ace63ca505d65420cb996eba99eab833c33cb92045545d4578aa99558c68d3f23c6251b15f32c5194a15757cb1033cadb2aaa93f2dc30e11e4591b2c62be9f94a166558479622e657ccf5653942ce3))))))))))))))
(vacT 158))))))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro c hl hr h0 e129 e131 e154 e122 e142 e134 e158 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e154, e122, e142, e134, e158]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
