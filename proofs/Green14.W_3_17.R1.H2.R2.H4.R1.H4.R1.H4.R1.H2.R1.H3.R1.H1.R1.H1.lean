import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1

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
theorem closedS : ClosedP 4 [(129, false), (130, true), (131, false), (156, true), (154, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(vacF 131)
(brp 156
(brp 154
(up (br 173
(br 176
(br 174
(k 8 14 0x748e15dc6e9752d62d6bf8b58bb9a16ad873062ea5fcc3871c65b0e2f4e9059b8e62b2a1a937ec381a63fd877dc62ba26844c8628b5384bf0e13bd771bf65439d7b1bf60d9d2eda754c638c32de2dc69867d531135dc67d8333c3047287299e85818e7496b67ce7039cc5664d29955fc2c6628bbb3a18aca8d48264628cb66577177685793bd730bd0d354c658ca9872ee5586585dcd36553b1730cb196385992fcc1a7624c23c5dcbca7660cb718308f6cc196bcaa6679d60d29b22f4d5aee0cc9a633251aee17ec1a767b85a8c10c12f29d84797a0992ac6785591e31c5b84c9966c9fe34261c1ca3041bcb318e19e69b321bf6657f0cb61c1a6c38b32d57709d0459965e85898a0c71f44595634a1b2b196e2ea314b50bd18a2d4b3654e76bc54cc1839ce52cc60c515a132ace839cb31836bcdd033c9511a1a6216ba8fa18e369621d5655a11ba304254b93a591)
(br 110
(k 6 10 0xeb2ae1fe6c8af8bf32c69b4644c13a61d77075aee3462dd7b57cbf9ce0d9196c384f8bf3ac2f46c9fe4c82ec6955f17e7387399e34a7bad60cb1b274864ccb1753a4bf98730a738ba98534a86861ce73154f)
(br 134
(k 8 15 0x27ce91730c1364060ad678ae655c32a7897a31c30cd942ccf0619b228a28a7889118e55c694a79b2859a6196196638c39b27f86784f8cf1a52dcd93dc33c2ee65aea30427c27c6785dc875bd9534c32cb98a315f2dc32c8f30c30457cb99a632a5cc655532ee1992955f32c62834d9514a5e8304993657915f53ceb0c517a17f33e365a514533e31d995ac22c5fcd318a365870b31d22cd7f18757cd31e218e5d823cd32f432aaf9b21752d64799e0b13a4654bf9e26587c8c28875644898a5a817a4d8ad33c5b8ab8b71572f411226d752d45d4ad34c61434cc3b2a6286996332663a9e18a2f45282c48b2c65a8ba96330e4886593a2ec13a5685aafe2dcd30b50912b45289d17a6384786996e58cd930ce7)
(k 9 16 0xc98dcb0e30e186598739875e4c9b4a1d6342738cf10b0b539cd08d923c32618e4c9d604c9d63643947d755a15e46285accf09139c2d4619d607d264e51b25985dcb518a2cc7546c8394ba9625aaf2ecb2a0d90c539d872f2c28758409ca17a31c39cad3a4274c503accf1961967394a6083bc196639ce4e9c21821d62f4d30d31772be659ca17e3fc3dc7f97a274d909d3840eb34c728c109d385793bc9907d1775141d6af874ba2528a98e70d357ce11de0f95cc2ed770bd3e4bb9533945d55f54cb9b567586582eaa9abe5e8af9b27f84f8779f254cbb95f34c8986bcc8b5636e5cd631b714abc9850bb8f9754db9931590d37447cb56ba9ceca83846c9d61b25d8564ef32c2fc54ccb3fc57cd3195366b18c9aa66586595f1822fc931761d6304c51af2be6984e9c273b461c21de6987c8b72a60ef3146bcd369c34d5f39c364ff03c8c139c77996c396a1d21ca1d63bccb1325a8658e714a788678a29593946584c9de6085a98a2be69439d872c66c8394699d62be49834d9555c3ac708ef32c17757da319f1751a6afb2a2bec38bbb7e7395a2be2be9d9a537e0e722d871873bc5eccf9876a4bd0899a62f61b25f84795767ce71771ce1823157317761cef274c367432a7386159532c5ed5f15f30c294608d95e419d394cb1793bc70857d6b35e356bc85d59515f5e59d39c276bc9af33a57cd92743845981ca44b2a1912ee6146ad756543e4cf97b57cb50caaea2be74a9e1d2b59ce05cbaa3aa2fe5c98215f1c25ab5673af20e713e6983bcd35ac1962d4e11821d669af21ca34c112699de3ac67d5f30d3b2b5ad))))
(br 172
(br 118
(k 9 17 0xc984f95f17723ccb065aee5bb5619e57ca996f16e2ce2a657d751995bccb67418eaf86593e1765f82dd772a667ae616f16f30cb70b75cd3b0bb96f19b54d9d0cf09d54cb5ae619d54c54d730c6b526fd770e918ab599628a3945d8b794534cc6a767780ce23cc316e17a5db560679d631c7282ed7f11e6097ace837ec89953125dcbaaa61822ce7589d30cbd8788b507931c674c164c2ce6bcb558ccb3fc2de4ec5bcb997e6987289f14514660834c9f1972d637247ade63831c8f2fccb42c1af6f478da52febb96b0ad1cd43462ae60e96957b0cf85697f6642dcc15dcb58639bd09d435730b721a18274af6c885ec5cdbd6bc2f50d624332698bfad60ad4343acc519118a638b510d27458ce95cc18a2be65a1a11674af6ca8dd9af19366cde9a109d3563046550b21a1d6a99a764c0ab314c122c2ac569a6d78435952feaf856b4ae0822c8f08f2f46646ac8b2b4624b9189305cd0735a51d2375c10c71a62750d10d3326296e17a0e6972d78fa16a244c51ba18e74b52ba831cad0ad0bd172274cb09d30c5d8c999131d0d1993a42d457cc895a5acbf9a608b6646e4790b50691e46a4915d41e4489a662b1a0745931b3665af0a9b26cf9a7193266cb860afeba831c31d7f17f34e5ab5eb19910d1b5e57d8d3120cf15f3ad0d2a60c12d4f10ccb225fcc998eb986ddcd0d3bb64cdd518d352a984ccc118a275990b1afe6bcb734602743c98e5684e8b7305996fd77674e7)
(k 9 18 0x30a33e64c5dcd3ac65d41cac8adece81fe659d636427caf9a686857dab16f34d8d15f07597a5d4634b79a658dcd15a1730cf32ceb0ff1a67485cdab0f90f9704cd99367cbf95f1a6ecaea2feb19ce30a704d943467c0e542df35bc0cb42c735d45bdab2c6ce8bf96f0cf33ad58ce9a6c8b2a11e21aaf87890d17717757c8f10d2dce70cb2e66745eade2a63c42b4eb0eb32cbf0baabe5bcd30cb1b2858b79bd0dfaee5bd9d31a7786c90d0d96743946c96e17a2c66c91e18213e2b4eb07b1d6304b52c62746c9967f82f465d9b5d4c187faf632eb983bc6cd633321ca8587c9a6b98ff322bf86589d8bf8b742d7309d0cb1a685b36b7835673af660c1d6868659feba8758e7664b7869afeafb2a61869864d533ac16675843b5e17e6bd7732c35ece8b79967785dcb7996af8638dd3fc6241fe58c32e7bb3ebb8c4adece97b177614d90b70cf93e2dc32cbf5dd7305e8d29853746946bd6305fb7e6bc3c4618d798eafb3267d9d0d78d317615f34cc769c57ccb0ff2dd8d5dc31c6398d15a366ceb26d79971af5dc0bd69cef047b9ad7869cef0c33fd9d66c64cd3b3e0c7734ceabe1931a72dcff35e57cdd5d40ccb36d797e69c1a6d39de1991e2ceabeb98374599fe1baaf8afb1a0b331c558bf196d7af673a663121566c8b31de30c2f4c70ef34a634cb0ef2765cc3bcbd34c364b999e34a33c34a67ae689836472b720ad33c5f99f5cd0b0d28ca9a567cbd03045d986bf874b3e0ad31ccf37411634ce918ac68ba98d57c64431ccd8c6b22bf9bf18d2eaaf8ba8b315a1b23266391ecfa1a73ad60c69915bd5318d5ac858ba85eabe2ea57ccf6ac17f34d0d31a3dc1af6256f31ade98516b694d90d2ad61ee34c3dc69afe37ac2b1a21a21ac9869abe186788352c9b5e2be69b4e3041a93c55f34ed5864d0d6e473478b4aba8af861a1a1ab63431d0d6cd7b39d4f))
(br 174
(br 127
(k 9 13 0x6e86086e9ce5984797616e5fcc30a29822d4cb1631ce0da6187a87a9325d858c992a61ba619966c83744ccd92ac0e15e5333065b87a839cb71d6ce98e2a61cd35a61d535e4cb08f17f11e4e8e917f196675670bf9ce31c6fcd95e4c366c1ec5e8728eb0b3374bf1b21b2374b71830f72cccf0e70bf9ce3d85996e638728c117f11e738cf0378992fc739b2166264c70872dcab17916610e7589918e1d65a8c4916598c4af6d986ad790eb5dcc38d4aeaa985e97b1b22d56332daf1670c317a758cd96a658c1060996312599ba1a93a4b919e30d792ce1ba5b9b2d5817abbb522cd95342166c4b5e16a7482cd7770416e17265b563057939c1661a1254d95e53b0678dd2dc31ccb0cb16e6c8bb97f0cb166bc9827a8bc97b0990e76fc70d9b5fc625a709d16a08f744bd0b516665832c5bba2618c11973324caee3c628a3d470932c185b9a95d59d69430c2dc30c27595444e51a71ce5fc5b8889866085fc749ce17f39cc196e638305113066785ecc130e1d6618d08d99ba654b30418ca932b798716f5d55332d91)
(br 204
(k 9 14 0x1ea5b89f02d6d48b75ccc717734c7299e1452fc2e4314ab67c2accf047b5e28adf9a618a182678c38b96fcbb02e4912ae514d30c13157f0b916b2e6a29570b9a8a6785f8b318217930c8f67c514abafe7282d655d7367c17ebbb7eb98bb1a758c698b9b8664470d9b5fc116749570bf32c6a45091e2265bb5e639ce033cc118a7a84c8ed6343b55734c1661827698e2c40cf3d4c13145fcd339c0c5634ab94534ce919528a72a160ab3d4ab9730c539c194a28c508713e33c559ea65870926146678cb54c314608a1196558508ab1731965c8559827382543e8e90cf31573173284b10ceae60c1674e730cc70cf070a8a2642e65e4e74cccb04e8a1162b998e30c0fa5081963e942558709321c24eb3a7281f4b91533a43a45dc9d98a4b86385898a2ae5ccb933c244b593b09d55c5cc39d5731c2f273a662eea2982699de018ed39de17edf863b3ebcb366246bc34d3b1bf13b27c5bb36b785c81de5d9971ce35267b4ea986a4c565439d9b5cc1a69d85cb7e33e695a90bf179382cd96e18e3bd731bf0bf39c32c519a933c0c6f199b2dc32c708e70d31c25ba76d7aee37ec19d60608b75dc678678e754dab0e728a2fe70b3a0a918a06d28cab16e30e5d9c2394658d318713260a760c10bb3846e95639c30428ccd98a1826e93e32c31ab796e35e304cf3d4f7)
(br 169
(k 9 14 0xc10bd3ac304f50eb2fc658518eb31c21c23ccf34c67ccb8d5b2a1a6c68ca98d069a76c4ade312ba9de0cf5dc18d34d7723c36e6ad7731a658cfaea738d787b98970439589182778c49d61967bb3a077b5e67da95d4c186c8d38439bf32ceb04f843b4e759a644c1d6356a791e1d5356a799673832ceb0cb0c33ace505c9d6698c50bd1ea34e7398e1ea609debc96b66c33e4f834d952fc314ce99e3bc73c5bcd79a6c683a4658eb6557519518d0bbb1a77b9e0cb65473d8d6bc69ccd8e52eacfb523561a6e798333669d795cc2ec2fc314d49de23cd30c533a5e423c674c4982e69ce29e18d264ba86098a7785fa166586285e8cf9ba36470b82356598b7975352ce8698e70c53846caf27bb0e1af39c34c6389d9bf18ed3af234e444ceb3e65c6dcba9961bf1de698bc996c3863b061965d4608e5074a763d4659a61d634c304b50cb3a4729de1ba32e2c4cb3dc32c32d9d34e6fc5098e19635ece99eb781ca638519a61ab2c4cf69c5bc779b332d730ef2223526787799f39c2ccf55ad91)
(k 9 16 0x4cc314b317f58cd90d92ec3426298217f2f23142d4b31bc5e45d462afe479a67384f8b99ce5f87583ad7734cb9873b22678628cf0cf0931562ea31499b36738abad60eb5e4c4a76699de051aee34cef16e077aeeb999e16b19f2cc34daf6cc34c34ccdafe5adc30b59de998654d0b5e11e2dcbf98937eceac60b1b5222ce919b5e43059116eb99ce0b32e6728386bf91e738d30d327c1a63e8609ea6782c6609ce364bf42cc71ee06bdd534cb99562ae0a166d7730c394394cb0c4991244c68b534c182c89769d866c1a6cd8c323cb7066cb727cc698932ae19a60d388f70cd3196c883766991e65cc31955cd3b3ac34cb5a2606556328c6acb311334daf322678c48c4b0e1b268c1d6365af31a69aee1d6c88d1b361d528ccf191346b59ee18a0c7654cb06c9962f231427cb316e698cf3d4644ca9d219e099342658c899eca8658b32e6639ca85ade0d7ae6ca97f0c38e763467d730f75fd6b0d797b30ee69676842de33ceb033daf5dcb797f1af60cf706c8e568467a16342778d799b05998d6bcc3b42336bf9cece8858e707d10b1ce3bd9d5ccb58b987d0b7b36ce87359d61cd69a51a5336346c3b42bb8cd9955fc1d6384990d09c24e8b91ab177674b5635c107489d9a62fe72b2a08f34cb98e71ab1a6bfb360f7375831731ce1825cccb0e91ea5ccd342c39cce9830b1306b999ec88699870c70f52e6678f760c6743a2ceb0e1af60da10eb5cc2ec304eb0d91c27bb4abb8634635af1a767cce9a15dcbf9ce1ea1861a65b89d91e758c71c332c34d130d31b232cf706097e37678c36469cd318632dab53c69c61b3e39a34d7f39d9b5e545))))
(br 162
(br 188
(k 9 16 0xb5342638e5133364619ce0c339c659c234c34c264c11c27b8708c31a11a6609de0d39ce083304729861ce182698cf145e919538433c27639ce9186698748d319e0cf9ce1a6cda66349821ee1a6549c2e8872932568784265e92b434ce90cb6847d0759a63dc7a81fe659d633c3acd30c9aa619f4cdd1342738ef3041fe39cc114a182216658c3684284659327291a0cb0e734ce107395a678679b219e3bc7083843bce72b4d309d365730459d63dc264d94ec5dc3ac73b3630e66ce16743ac31ce104687795a5c9a615a6784e9b20b7364993d58d09b0c105d9b24f8b70c130c63827d53276698bb8cb1b2679d61862d4e705a9961952ee2decd99614a33d9d054daf33d733ac73833aba9ce1ce6bd7331c6bc6589302a4b116aba9ce4ecd305a98261cd93a50d1531fe1a60e6b52a99773bd730a999e19b32aa997732c0cf6adaf24ceb0ef1761721d6588c132dd505c99e1fe33c32cef3041de2ed730ef5acc70cf1de42cd33d410e1af664eb0b7394162758ad1766597e18732cff0e50b134cef4ec32c6ac35ed599ec9832daf5cc5d4bf02a5d564c2eacf8bab5eb98b993a6385ccc730e61823cc31a132cb98e695a7281eae884b8d22ea4095a27415ae68eaaea548658ad2c4d09a606d734419d5083162cc856aea0d2d28698c3684c139ced)
(k 8 16 0xd319533c19e2fcb585bb5e698c30ed31d0b0ed2d67782ed3321c2fcc35bc6794f3acc3aa60e54cc66cd78cf3ad7705686bceb2c45d89d153304ed0e90a9b26768f12d42fc788c130cff06bcdcb2661d532ee7782d5950b9ade768b7b0e16e1d25fb5e16a67856a9e8585f8cf1de3dd6b32c0ad3dccb0cb31c5ac5999e1fe33cdd2847346446459f0734b16bd9354cb9831cbb8cb6bccb81ba599fe3bc69b4e182cfa661cd54c2b435ebbb3a9996a2665dcc318d1a70c70ed32c568dd18210e69b5ec9a9e0ef34c5d8bf1b932c3726599d1a6c9830c658d370577342c38326d798e0c7196d799f2fe2fced1a633e2fc21a76b9a5a8e6b0e33e4cc5fd8730d9b03a47d3b41865dc204288b72ee76b82644ad0b115a0cb18634cad13a2c4ed07cb725aa1a1a630c15ac896a11e3949d675950d4ae661c6ec3a5a96e41c55cc5ccc167dc15ace7))
(br 188
(br 118
(k 9 18 0xa98cf28cd319f2ec1966796a2a603eaa6384ab5cc1725e99e06795a3c85593a7a8c331c2e4cf8b51531866398209d0d21af5cc4e8fa322498c98bb1f57531a665530ad3d40a93d5a72eeb18478ad30cc70ba8635731e47298e17331c9d2e40ea9523e973054b3a3498e18e7a9a61892e4b509d0d299931cf506198ebd8b5304e7058ce72e663856839cc72e4c10b98f23943682e56f25c1e4ba9462d431c4f982658638639ea304d342c0da61815a618b70ad64cb19ce3d4c70e51ea6783d46d0f233a4e9961961361b4f5304ff1830a989331c57ccb18d33c791a916e2fcbb1730ff1860b53fd9b09f2de3fd5f0b517632a4faa665825d5312630cb98bd33dab1a90e1b525e8ba8698e52f595079040b2a5a870ca9b664c999182658659c2ce85c8af96e11e2dc2fd955bc1622b4609967fa760b123c6286099908f35a728408548ea1e42dcc55d41e58d2e42a4588d297206d2c4548b96647d0b11520852c4434c98bf15369c6fcc998e568548ea98e3148f1a4214d0b32ca9ce0ad13ea98c10609965c8428a317a2e46099e0ad1e45b8a90694792b45b8a934c6b4665a5304c73d4eb)
(br 134
(k 8 12 0xc142c6c8619ab2e66782d5630cb172609fe2e66385cc3e83e83498a1161f4bd6545298e0a231431c7d0c52e45296a0932e416e5c99334cc38d28d29722d563364e7045ba231a365953dc08f116304930f27f84593e6583c832d7315f444c117a3aa674c533c5ccc729475573305ad39c67b56298116d5abec684298d6644442d4e72e6ba82f667cb56b5bf1732ec2e6658cc8d34ec5e8699b22ea73b4a5c8628629a615a23ce702ed8d2f42ed7532c08b39c691e41965e867b565a86599905a996d593b0cb33a13e9d9a6748d9654eb)
(br 198
(k 8 17 0x2a6738f50c32a67f86ac619ce4e8b98d794f0c519e53cb92fe73839c933642f46286299e19e5cc9d97277857ca79ce18a4f8ef0ad33cf534c6ac2de116af93a698cf1de3fce115f065b36cc93b0f50f52b45e9a62ee6644ec4ed991cecd8ccabe3564ec6c86793b16e69b4e2be32c6186199e39c34d3b2b45e97211e09f22ccb17a09f22cb395a08119e709d11ea56bb218a3d4ef0ad2e42b4bd34c32c2e4ad0e731467aea15a15a628459c2ccaa617a15a1e4ba8ba96a15acc996364ff3ac2a6708bd0f508b384e713b1ea15a5e9a609db364e8a99d613b65454cf534c54ce731417a4599e364f70314a50d79d25bd735d43bc1ce52aeace8748e7077ae670b321161963bc7393a7a8348654eb1ce19e779a95cc5dd9d0e738433c6748113a2f4f534cc7)
(k 9 15 0x1895ccc70eb6ad5315f33639cc49fe1321a5a5060b4a34cf50eb1ee1d93ac73aea5bc33cff16f2a6728d90bb8f57545bcba9631deb98e531d950d4aea0d5b4e72b4a5c8d39ab3362eacaba20d32d4558559821d52947a9b20e73041a6758679825a8499b2a986c8a90d92d44ccc13fc1e12059535272834c728f7216408728e1664266728728cf394e1664665d52ea0e7204b554c1ca2d4679c230c658c13fc0659327294a3d4c70e71521d6608b50d338414a2a623c7f9ce608e916aeaba25683947a9a96bcdf8caaea1eac38c98bd9a52ead38f531c19e3bcdf877aea61d5374433c85833c810a531c5d9d63367b8559d119e30c5d9de3d56f0c71b21b27b9870b53046a43c2529a9204e534a3521dee8aea7f97a2de02fda757ccf98e2ea664c9aa618ebf9ce1861ea6c82dc619ca18e608619b2738598d90d932ce13fc2ec314e71ca32c698d29b27b8384c717a1c2618c50e518a2666992e266609de4eb3a1ca0cb744c133205b8cf294e50d3664e519931c609ce0d30c72ea608b539dd10c70b53042d5111d5394b90b90a50d32e4e54ec29414a72a161ca5c8a332c13e4285c9ce32c2e4cf3d416f44467d3b33a7287290a28c1169d9ee1ab394b50eb34ce12b4754d90ef0e08889de618c7196728264cb1866c8b79ab13b3bcd30cb04c9ea294d90d9384f7061b3e16a305531b20de364ff06bc6f674c70d90d92e42ece119d2ea58cc769ce7275ad))))
(br 115
(br 212
(k 8 11 0xb56bc598c2b1a39ad38fa18ea9847922e687d2d43a4c6ad61637343a4c730cbd03e84587d53c6197a069abe61cd788892ec693a62818eca8bb8d5b2a5a93a1865e9876742dc2ad9903c99631c74aa618631cff37409d0eb2c45e9963e8588638f218e5c8b50eb2dcc50588fa0b5735b90d31533accc8bb9e2628658c50c533254ceb15334dab0a93563a2bb82d4911526e5cd17f61d9d23c1f4698638bb8639a6548bd16ace9d218e16e5489d374ed)
(k 9 16 0x19f0ed3661dad3bb6c898529e1994356b1990b13b45eb9a1ba30c704ce98d1baa98645331a7674c70e098a3b46b4e68fa19169c748d3b825682c67698e2d4628a793a2ec342a79a686972fc80ed5cc71cdc9fe638ad3a45ab9a22c5097a3b43149d54c0a1315df3c5c10c697739a56b3217a3c42e66e553704ccbb215a7359104ccbf98ed38dc8628ad3e55367415a274ed0ad1da2f43b45e8ad3acd30f10e908f3e4d30d32ec32cbd2d408934cb50cb3acc30a10e91f45483e8618b5284bd0eb2b4cf0b11d21da548349891625689d17a13a2f5a104ebb2684a131c684e08f917f764c54359518d1860fa31ced1935ac35e625cd133173173624c7704ceb4e0ed13333a3e98e1d6156999ba61c30e5b863942619fe0fa0c761418e508b3172e68e088f1f4bd0bd3142759d029e638fa658c1374382478c533a76aa629e0cf67cf11a616e1c11f44e8c51622e4655913b467d6b1a507d34edc96b53cc70658b91a564c5b9da12665da329e75a1ade8ec8699f21a644831ce92b40d22450d3142d49d08939a67457cc32f418219131ce935e5686e459b9a5e82f5cd3141953a4af98e1f24e8cc95331435ea98ff2f59d05f8c11867f8609562ec2be348a531cdd4cc31432c479930c13fc5c8f121ae6861afec385e8c50ca98d043b5ec9aa60ad34c3a4c70bd315a77046e85fcd307497a2d4244ad05f2e464cb725c734b1434634634e96454f069b561220f21e2448810e90c723c912d45489d0913059d08b1a618e0d2244d323c0d2638a98bb98e30c67922ce8478c9b3a22c3a4b9304ad17f0c73a4dd04798e326758459860b925ccf0791e22742e4b51933accb1761a753c2b57f196698698699225ba1a1951a4674911992e42b45c891704c53b5d1))
(k 9 14 0x3ac76ba2266d087f8d7b4266d950698cb9d6768ca986d4869b0e1d631c61c1de76922e88a530434c11e699de075aa6a78759da30ccf033c8f1875fcc30c32cc294dd3fc5bb566bcd18bd1f4ef0eb53c7b877b0ea98bf876b5e3221af3b5cd66c66cd7b4661cff0768c76f47343b5d9322ca8a9b521ca52a1618e3dc42cbf19e3bd6b0b7a16e89a93463323ad331af1915bd955dc6545bc769336bc65442daf68d530de9a93b4e89de216b78f71d63fd9566c186ca8a984cb9a366999d61953ada357c5fc778ff61d9d0a99af3ac21c24daf19e30e4f8c33bc2d4c68c6b0e1da61daf3fc1af654c3aa616a634609870f1654ff66c3b427c27cb397210eca87687886eaa64fb5221a68cb73ac65454ceb33c27cca9a6afb5665830ccf0744ed1a761c28c274bb655530c48c51f230dc11d2b59de066c9f32c654528bb2dc61abe14610e6586598617e76aa615a186658e89da679d60bf9d22fcd30c73b430ce5076ade27c5f9961e21d23c56b33d0b5cc0c33745d8cb19e7f8d31bd3520b71725e857c9f16e3fcdd4cc60d4f0678c32f432cff654eb0e50e50c3aa6698cf2d65e8c53bd11)))))))
(br 171
(br 174
(br 110
(k 8 13 0x5f45bc7a9af6446ad8b07593e39d970eb1a6b08758c59a62d6799b119f5f466cc8879af621ebb8bb1915f45f4799ced084fa2e29c5d8af34c7d82bd7b2fa798cf1af29e15ebf9ced587d8c897d16f54ceb0508a932ce719ecba8a1ce0d09764cce70bb5dd7303049f3ad5314614261824437ebf97d1e45bd6b45cd30c332e7d98e3365dc6757f3125f4674d59971912fa99831ca118a619ce197304624d31ce2ce304c58c51a64f86995e1a6be9e62ee0b770cb5ade09f2d6b799630c177684cb2eccb85d9ce878998f30b730c31ca33ec9d)
(k 9 13 0x3b434cef13332d1705fccb2fad599739c5ec65d6f2fa3125cce73cc3a4be86453b0c31d2be9de6396f17b65c30ccdae61a666d8b06cb2ec4869afa79864469ade62c5bd730e95f50b17b2c22c233e515af1d2be9ced083942a672b3a1d2b09961ab514e933a664beae610b1de5e97f42c878ef6758b0ce9ca35e738859d2b09a609d39c728858b09ce2167a9a66c82fa2fac599d45c859a610b39434cef5846ac314d7ac27392e2de3b462c5cc1e4d36ac684c31af5bc684b0afa7781ea69afe5cd0b0d30e91425f4315a15cc6acbfb3a17d6856139cc15dc2a618a18eceb2a18abeae6085ae63e90b394738ed2a4588b796b11e6085ad972e662c3b47aade5cb222c22de57d8b069874a16c58698e918b314f35f40d33cd911915f5670588c745c6198234c30cc732e7982e5c133a738ce84d98e29d0b5cda1153087aa6b797b05857d39d730b797d54ca30b998b54cbe8cb96762431c5857d322634c4863af6739e6d78d31de316b9b4262462d7d063ae6cc8305a51461cf63463599356b9b8205c9b335669bb2356a985f5a11c11eac6ae6d78d98a2ae654d9d0d7b6635ea98c3077b56b9ac2bb99e197176b9830dab1ce2a62a6678a991e2fa5cce76bc57cb98cb173314315992faec8c88b78b96241eaa98549ceb98708a90693157d6f48b047b165b8e91ce316d199d43cbe8b72c24cc8f5dcb381f4ce99eb98c893334654d6f34c172c8854c638b96cc2a44ca8a3e8bd8c8ade5f5e51732fa5bd6108f0b1172624690a9b222e6cc8d0afaa2b9a16a1532a41525dade1965a90213629c5b98e14e57c7793215f2ee5b96723d9d39432262d531975f4b08bb0bb18a398be84ab4a34acb833d973d4b90c539c18a1ceb9867acecb98e15f1af54c9db220b762d7706792a3157d19b59c8f304eb))
(br 162
(k 9 15 0xed2f60fb675930e6b32cb8b79ab10b356c98568ed0d596a8699e15e6746ac6cb9a7cb2ab988b8d59f61cd5dccd9bf664665b50fb35ed0865ce76557f10d1a73ecd1875b2a37e1868bace21a342e6af61ba675770685bd3b46f4769860d33b43b4dd73434c728698cf3b46ea2e35e6f5955bd91019ed7adea78d783adab3ed73017333d9742db962c1f66e9a6de8eb19e64c3ed97034d4f10b2ee3acc33a43ac3c472a1645daf0dd0dd294f35bd9108bb163ec1e6df91759da11a13662de6ad930d5b625dc375a113a61834c72ade6ac70c6989d685951733ed9d5f46f46f5911916ac39d7f1ab0ad13ac8afa2fa2d6678c8aee3e4d30c8aee322be96b07db9ab9b32c68b98ce99e0fb1d639d0d0fb1ce6e99d0cf5cd9719b072aeece8ceb5e3b4316768c59d686ade1da1861e66bced59c186cdb3ad086756f342be85f8c32ee32c638cf1d62b25dc758cf1a135e33a7cace6983adcf6458d6040e52d42767c9a6b78b79b211e6083056f1f24e81f233d7332662d9517335ebbb5614a30c4e84e982d08df834d1717f3eda10bdb42799a710f29e0c334c65a2ec78798d09865cce71912e635e8b8739d2bb9ba0e95dc7d8ca98f0cf42c68c655ab5dc356b997b2ee34ce70d58d31ce32ab9aee61b3a568d19ab0a7b56c788baee1d63c45dce916f3659543561)
(br 172
(br 198
(k 7 10 0x322bb8645772bc6d4d3953614758b599e19e0b91d23b5915dc0c53c56b2f6c2b3233a2ce314eb6d59b1e961430acdb9a18ecbade2dec097f1535ddaf04e972c8b7a0f32a6b386d4c31913ccc2af635ebbb5615f2d50d13a3666bd775fc6044495a21a5a8859d2bb868d9d3e5911332a61f2b5b0a1533563b2cd9d616b434a99f2b390d3b4ad16ac88c514f6bc2b59d095614356c8878b4a6bd6733cd3)
(br 118
(k 8 13 0x1895cc2ded0afee69810e50a984cdaf23c2e4639d2329824342ce609bac88356d79a132e19937ab99d6e68758605af2d44eb22ca8b999909d0dd66460b221a7645970c8af6266bb874ae65c8c89e259da51af17259c664c098a1932b591193042daf23c6f4c55fc1e61e66197623cb59a6b383684f90a2b4e96440bb43c29cf359d891a11b30c359c62b7ac09822de5cc395670d7b221f6b98c4ace56866c638c7aa6b39822ce1bd60573314eb05d93a3046944e98e0c16944e8b3aa612286b026eb6a0bb0c713e73a661821765a89d0b532a68c8f5bc5bc31cb7a66c08878fb0c8aa67586195360433cf359c3424e85bceb2ceaf8e918a59cc119b64c2dcc9aee1ca5bc64d9733cc704d99e1a63565a9d63146f44e9ba86832c5199e1360f253982314f15cc1e2d5842c6296f31c315990e73c4c110d19731cdd5fd9d)
(br 134
(k 7 12 0x2d66382e6579e2678679b2858639f637a758b98e499d0eb1931f23ad9d6556f34c33c33c579b21ce5d87c8b719522e7488f3e46791729e738dd34c32a2946796a0e734d1732c30a34ca796a2e6ca9d62e634c6c9f6d583accf05a9733c50b10b31c58c31c5dad653ce70b51ce43c759a30cf5accb0e73ed97)
(k 9 14 0xb7b126545bc7d09d3145accaaa62a618ae48d3982c280c72a6b9b2a1736bd8933c3143cc6992ac2831c7888f62439c63833ca11c3694f10b71d2b0b0a608608c53adcd2f40e75dc2d5850c33eccab560cf34c11e699d60d323cc10bb986266859cab784286796a13232299863cb5332629d60854cc3bc758e72d4c119526672aa61ce19e74834ce93ac10a13e5a8ef0c33a5333043acbb858d33216528cf17730ce531c5dc3bc744f32ee0ef4cce731c5bc8f17318f5bc685771776ad610b9b2a32ab793354c6ac67828465982738cb8e739445c59d3334c3046984ccc13bc67ac67897a19e1ca778cf3bc408c3216698ca861b46758d5823ce71de618698ef1ce3951716f1ca1f242d7310b605955846ac5bd950eb17e3bc73a661915dc2ce16a62ba263ceb30d530b7a2e67a16196778629330931365a9ce18275845cc118a2661824797a29cd30c299e34260873aee21e5285e8a516a65ceb30cf117334234ac29f6468798c318116f3bcd30f11de0cb2947c9ca3840b56456f3cd330f12a63420ef6ad772fe61863b2232c6399634daf17ebb86bd772bec08304c75cd3339c332af863ae61732ee5bccb1a6c98638f16145cc618d0ac23c4779828b8b18638f132643c54cf95ccbf83bc364f33e43bcdf90b1ed30da15bd952759d0c31e62664f87397e33c878ce8de99d43c15e4e96b19d3646f4c13cc644eb5bc19613e69a2e1d214f6ada50878fa4e839d9d314644d2ace618619f6b083c96b14f04eae6615330a79972845b98673857cb79674cceb0991ce66c30d6b19d19b0c35eda557cfb31cdd))))
(br 190
(br 96
(k 8 13 0x58c67818b684cf1961ce684d358d0b32e09d0f11c331c30c9d0dd66d9719b34d673cc64c85869b36b783cc5c8e765cc0824c629ce43c274ef0e930c39cf30f3216605b56f421ecb9b50679d23bc698f36456f5ac2f4314e713a1de6985c9e20da7285e9bd172748c09ba13a23ccf294e91e23950b0479ce3a4729a12e4394d0b7a08f39d816d43a43c4cf0c33bc58c23cc32e6274e709134c1a6678ef1ce1964e972d5830ccb0bd3a43c46199e2d63c4d30c31812f44e9deb7a2e063cc315327cef34c6590b1e235e26cc28c5ad6698a118a4e8cb3cc31c67431cad29430cef1727286bc870d313e1a6674c363c27cc59af11e10e5faee19b63cb7069ace2ce4f9e633267c434d7b22af9d611e3ca2e42745ddbd23d85016a6f4c7172275af5cc18e23ca50a513accb0a628568c713a18a23c23cad29467c624b56059d39d33)
(br 217
(k 8 14 0x33a35e5299633a699ca12e2d6699d238415a18e7488f1ab32d172d619616acea667381a65db426ac3a4c33bc266394708e929431c2fe638f132c24c5fccb0c72bce542c6fc25d0b34c79b260af3a453ce70e532c19739cc70e73c4c30af32cf119d30c3c4d30d791e0af6bccb39422c20c6bcd345c6186996353ce942c17278a1e18b23c1f4f118e16331c789861a11f430c8f1ab2b4d33bc31c294508b517a788b585e9a65c9e667830ce104a9620e7434b514e2746281f4b50b08fa629e616b2746543bd3331a5a8e123cd310d0d08fa4799e19e08f30ce7394f902ecc31ca0e930c9998e73853831c4e9c28b8cf34c274f3374664634c537a1a55cc569a618e62c34c8f39438ed587499d5cc3a5911bd65cb39860cf9b1674c599132eca96a09f5dc3946f5af21ac7847ace1e63bd8b4cceb)
(br 228
(k 9 14 0x5785ccc539c18a65c479ce618578e732c19d30ce11967783a4cf17718558c2ee29e3c98a33258cb9294644b199e738658cf384c7163057a1e16a14657a1630c2bc539ab3cccf0a508f33c638bb874b0a618638cf3cce70678fa19e434628bd6546549d32cf10bb14616e30c58c274e139c0cb29e529ce1864eb7a639ba0dd644695731f62662e64ccb51612e661821ab98bbb3a99b3218b4cc6194f6f4791ab19554cc987dae62be2beb9a6631e5cdbd22ceb08f1de356c585885896a748f104eb2262c7782f5a50bb9de5c96f03493acab0a4b853ce9244ad0618f1254bd04a97a2b59505e85e91e7796a195694694b916a3e99e15a0ad39cbd18d31431699899b4a53cb90910e72f43e84a9725a9d617a0fa1a44e98ade81f49511e1622b45a9d6274e1029d9d27414e99886ba215e39cc891e5ccc59cd1f42bc9d65421a1f427486b2a268e1899922ce92a384b50ce8fa629f234a2747996b063b4a2d64e9c213a5adbd374d3)
(br 239
(k 8 12 0xc70f31c2528d787d8e7294e50c706453331c619ce1ce878f33742fc394c33e41d26583ece731d0b1d2216728e1069b1a7383a56f3bd770878e532c45c3a4c313e6984e8c73ecdd05f9ca1ca5d86e89d34cf916f17330c59cb998b4cc59c30c62cd36547d8699914cdab0c713632e4b887099986479ca758d21993ac4e86e8eb31c31a748348c33ac275a10c09d65e87491215221a5a87993a7c8de85b93a2f45bcd29a1604dd34c3ac584d3384950658729ce34c70a662c654dbf1330c739ccb3950b10b3ec31cf329469b26356173266bb9ca34da11bf2660e77545a8e1189695ab13b0d354cb9873a6611e619ca2e6cc9d61d60b53144e9ce17e07d13323cc339c859ca09d314708b79ab13339cb534cf90e52c6312d288b8528e73ec9d0579f62de8b86387393a99b021ce266758fb09d34ce13759d)
(k 9 15 0xb19ab3c4cf06198e6e8e11330a718e2fc6accf22ceb1331cd36a312d29bd6acc086acf937a6d43c49d64469423cbd0f313ae88788f3654274e137a605a10eb3226843adbd074a1a7cb1a698d58758fb66442c5dd331d5684d31991f66ac3ece50694eb3746187598e1d6658d099f39d331330619ca32c67b56b194a1175bccb8758d289d3740b529cd31ba7ca660b393a69845d733945dd63685810ef13339c34c5e9ab3ac34c2666993a7c88b99e1e2342638eb19e5285b86ac998eb2945dc692f413323c7d85dc7931ca52b4e574433c33c12e2c89534cf10758c56ac638f12c60fa3425e8ad34dd518b1b13a232d610cf6446043d2b08d7b22d58f9ade69993584cf8d33224cc70cd5ade65de101dedd9a6d5ac65a87c8c70d092e191342f09f22de6858134c18a699e24e81af645333ac42d930d310b5bcf910b1e1645a11d72de1ce14ea98eb96f42ccf18607d204568af91e69839cf9275ab030de118b6c5ab1ab6fc6bd6f03eb9ad0aee72b2a3561ca5bcd5a2e2de684744d89a16ad950b9a1e314638bb08799631d950ef30c9d1ab13a7d845cca9b16ac1f4274dd684d30d31f20e675834c9d6ac34c62ceb5dd333859d)))))
(k 8 15 0x6097b2fe34abb869ade19534ad58c161434a4883a4956540cf1d634c95694b9182d08b987d864d7765439c24c428fa2e6619952f42945eac614a608f11de36472a2e38436431ca53ec5cd95275a10c79a145c34c70d3b65434c57da35dc17757c2750f68c57cd0b865ccc30cab865cd0b0c796a30c5e8604d3274f35bc0bb39d77057da15ec5cd7730a6181a6d78d198629d773220b721ef68698f99e275cc8baa3f24eae6362785856540f96555f2f6614fb6ad9d0eb1170ca98f604eb34c64cb9a160a7b2a8582ee479a67586c9f608918f53cd30fb29e629ce1ce173654655773accb0d28bb865ae65ab2a67b56868728bb3020589a65dd171ce3ace1070870b3a1c2d28e631c0d33859d2ce4e8bbb0261829cd30e518e529813ecdd)))))
(br 172
(br 110
(br 78
(k 9 16 0xbb8b707d27c6185bd6b19617f0cb5bcb998e2d6a28ce86596b5ccc2a668b84ccb71465ac1f4cb43c43cd585fc8bb3a6456f4ec16b2bcb719618651835913264d934c2d62bd6f0c52ce9984f9820c527c5bcd332c2a6539423022e657ca096613e282b0b0a6742cda50b7284d93cc2de5d85ad450f34cca799616b5bccfa7614a2ac4f82453b264bf0c79454cc60cbb1465788b94132d972d66047986bcaf26435e5796e0b729c4cb362824f85b96129e5ada514a6c9ee1af58c32d910bf11732c6385098619679845ccb2cd670619b232d7f07bb3a21ed58af0cb0c750461942ec8bf870d7f31c790868a11852bcc304f8c33643dd452f60b32acc115d43ccb0c19330cb54c69563674c765c196b39af1630c359c59c9970caf86199168c31c508509b299831ccb3b5813fc06196eb18fe3dc58c514c31825d94f0c128a2ba878b194f31c7b9963cc2b41426095616b304b30ad16b2ccc30599821ecbb0bd8fe2d63fc4fa8a1868794f32c332a99e6cb8ce8728d9504609171732feae8609da53dab0638bb1812f6614c318531e65cab284504d798a1966142acb7185304b305b8cb5dd9d17b2eaa78508509821762dc27cc117e16e57a8a1661665683498228457cb731d734cce7)
(br 108
(k 8 16 0x19307dac259ccbaf634a18eae9935cc574de8f6b6a695831455fda10694a11a535e4cbda774295bd0d1b4ab0822b6ac0872836ab3a8216f5cdcd0c73edbd0a994259d5d1b569416f2c6e68956f44ca1ac48c0953177306b18d795f1fed5b0266c45c624cf0cb3fc79b2e33ec7993034ac0a8a4c8d59a11fea095d5dc1823dd451ca282de8578b3376d59630799fe1fe4cb4a28aaeb06b3860cc9b5e68c99814279b36aeade22e28a5784a8991221ce6096618e2bc3ed452843ece50a2850966c1aba22e3ec5095d58c60cb08738fb515a50cf1332dc4cce714e2ba619a32822bab18fb2ed730fb2ba2de1c5d11a118e5bcb3063966af98f07db7a3fc2dee8abab1afece81c459869a82a983057b18154ded07db5e605610af099071166264c11b46998e1a63fc254528ff6d41fed5ac2d287b8bd95e6f44ca1a1fe07fb9ada86acfb585a558d85)
(br 114
(k 8 13 0x694cc989099161695810ad0d2b72604c16d41fe665a5284fb1d22e6e08a51123045e8bf9422e6d4aea302694da87f8ab1122b460861932c8864cbf98e31e5ad451febabba18e16e1ce6383a9561452dccf2840d2a28ab1d60a519e39d45063c7f4ccab28439cc732c32c31ce92f460b7a1321fe1f4468639325e819eb99565bc33d450cb9ce2641d4b731ca103491a1ce34a5587398e508d2932c8aba1915bcbf9770658bd1f4c70c70c734c990ab186cf83ac8907f97a31c2dea29962bc991451ce2fe7f83f95631cc107ba8a39c2fe7398e50aba0b7186a285e85b98675b4605b98e508618c72b428431caf264fb0af0508996447faee5d432c508ff5bc2ac31e559ce5bc5dc738a131d734cd9d)
(br 72
(k 9 13 0xa32cc3dc5597617322c5683a5735d41f661ac6638f30559e60a730cff18e6087f8674ff58c2ac6945fd5d3fc2843598e60831da52ba698d29613dc304638ab1616944ccff21ac2aa630c7b8d310f0c53acc70a99ee55830ceb4341a6559e62c25fcff5d4bd05e89f3ac1e6609861825f8644ceade29cc0853b4a16b6455d34c3ac4f90f2ec5bcb59ee9d83322cceb0ff5d4a295a061942b184ccb317758cad0b196b65c5ac74843cad615335d4c71632d617e999ee1567982ec9f0b32c213e2cd451cc142618b33fc284998b32ac3a44f8a118a2ccc70b33421560ab705770c7684a1574c139c34c694c09852c621ebf887ace7f8574ff5bc18643cff5848688986196b3ec33c43c7db2e1f6529136740d369459cff2658113314f2eec99631975fc694665335ac3055d39cc71af31e3266943ccc9b02575670e75d43cd7b1330f728c39d935dc1d261afe18633a638d31eeb785cc65dcd664dc82e650b32d48d2b025d56b514af)
(br 54
(k 8 12 0x738bd073a8a39827d6716614e2bca12ac32cae8618cb3a45749996615f30c999421862cce73fc13e658658ff30c5e85987f9864c86586596639cc10c319633ca343c28c7385090d32c39c284ab3047d97610d264992653311a598c50449161664c97a1965d86047f93e3145983fd672c22ccbd3046ac5e84f8a707330cc10c12653b0c115a739d60bb2b413e9d8e730428a5785596618228cbb0a328a6794215e1569d93217e2de798509ce28a678998c1146559962a609954cb1b0a17f7356f2c22c2d297a7b8604990618ccb4a2cce7132508598ad17319627ca105d4ad284e71e428454c1fca126422e65ae60cb2cc65cad18a73832c55942264bd22c5cc2ee569ce32c5e87f932b18c087fafe64c3ed6b17328c2c67f89f32c28415a21d975acbf87b18a2f4e72bc26408e4c8ab32c5e8a10ad07f15630cae86b284e7304c7)
(k 9 14 0xf70c7a8a73829459a1e658ad0508e72ec0fe7b9964b829e6787f9964ecf728c59c3fced1322948b21a65854ccb2cc2cc2dc6593e254af9760a7aea658e7314eb16b3064cccd87f13328c5145685199e4345fcb39fe1fe6584ccff2ba59a1e57815e2cd452a64c8a30b313e2bcad1452a61a51664c90d27ccb34c57c60d671835bc3ed7f07d8d3264614ce8de8bd95f27cfb28581057cc33ec66cbb87d98657ae61da16e2c67f8d293e166a993231445ca50ff284cb0870cb95a5086593e34217453cad2dc62815c5d9961f65b99d18533a9994a7398e1d643c2b44c8d2c89815142664f82b453ace2654532c3ccaf1ce2ba5e85ac694990a318f4cca13cc142a28af0af4ccf70a2b2e1862bd3339cab0f31ce4cc5844ecf328c57ca79d613e3cc53cf71cea985f8d08d097e2ce4fa76196bf84fae61e62ccaf17f2842cc2bc7939d451cc16e32ceb1330f27386bcdf95f2fe3141147f39ca1132638618c99af2fe5dcb317757c2cd6307386b16e28a5098615f30c9904b95f284a768c33ac7864cb32bc2bd8517a0b35dcbd81aca1614449ce9985e8739973a4ed0e717f3a439c9d966ae8798af96622e558598f31bc65cdf9162ba538659bf15d694509861e6196618ab3b5673fcc1))))))
(br 198
(k 9 20 0x658dd82f4c5675a90d334e6bd5334a6accd9ce1536accb4cd771b9346505930314698f11d20d36bc65a66196505cd346baaa6c78d29af6049d819ebaaa6c189daf632e0ab3dc33cc569c598e39d21a636a37a3367b90f54c2a6dcb4ee9b1e3ec21edca1a1b943d995ac1a632c5c8244ad33ced17b2ee276b59e215e2be5ac4ed6f34c2d6e79962f6d596a0d315ebb98317757c332578af8ed34c65ad606995aceade74b220d39535d4e71a63643ec23c508d91f6638bd9851b21ce7b98a1b218e5bdaf32c7487b89d384a510d0fb2be5ecd91c20e75d42f66ca1a628645815bcf90c78568c715f314e715332d753061ab2f66150d60432c6cade758e6855b0a18f3dcb79752be6299102f4f118eba8d32de6045bcf70eb1e2d5b5e1bd15eb5831cbd1daba96f3a40739d6d7aea1da5ecafb5617563cc996b34c7ba1a67a9e18f53c5acaf8cb0c3314614d91d20cb2747d8f7384a5074ad6332a08c8b426bc2ecc18435b36ad5f13b1b5505932cc0d30bb16621a619ced998357c6759135ebb828a5a862a1a16a4e839d0d3a4d31af2be6c85bdaf2be709f2bf870d5f07d96b1da64db566c6fc64db56942e4cdb221c21f6cd89d05e9a6274ed1e90f31d634d4f1f6172274ed6bc3a5916f40e132d0f0c99b2326578ed16b33cf30af3ec758759a50c799d695932be2a65ddaf34c326698798f12bc3b49d645cf0a998615f1331eca99d62bccb0eb2ec15317a7695d14f2ba659d62bccf0cf0cf3fc758f30f33ecd90cf1960f2758f33c445c33c7da1a6d4435c310d6741e2bb8cf3b41d6478f333a3b5530eb16633c67577514d36ac196196629d622e2cc17745d93694cd8694ab5acae8fb36433a2acd90eb2f4d30f90ad13acd8ce8ff6941455ddaf2cce13dd67)
(br 118
(k 9 16 0x4cc16a4b8ad30c58cc50c8a662d4629a673859ce516731c25cb79a65e81ca5cb2259c64439c13e569a69997b14615a2dece96a449961a53425e82e66298e1813322e4d098a644ab0ad30c2e65fcc70b98c52a658d332ac5d8bb986ce9ce17f31c39c8f056986b39ca0b791ec884781a4a992662b021122fe478c99772fe568bf98a738d58c52de684684d7b6a1224cc2b46298e2665bcb50c526c31ce96757310f1892ee8b84389327c24cc759c26c5684789b674bd34c6045bd912fe3325bcbb83bc85ade31ebbb2231e6bcd5b120afb5edab0232863933674386ce8ae863b3a798ad0ff18e1333cc9f6d45147fa2eb381b48911a13e42b6a11ae6b326946d44f85189f10e42c6194627dbd1a157465644ba8a98e19fe0e263b3a748858788cd8cbb5e37ac0977342b784cb32438ba8692e4c532cc10659e62f62eacb8bab1e2f664d892d6738326738f36bd810569ce2e411e65982182c0b222dece81767f8f32dece88b8619fe17a79b021822d42d4bd9e665ace0c71d2778ad1822de4282b42b4d32145c856863b3a60a1e0f114131cc50c52d4609e632e54cd0860858d9d28c629e20bb20c778c114e14e78ade1a6868789725e81822f4f116a7999618e304568bd88b32c5ad930b9196d09ceb999e266063b3a998c09a565d770d7abec182d44399667415a69a1ab787daf60b71e6af98f2a606590eaf86399e30665d530bb0c721d6f05385399639cf163c332c79726285c98f18e0c72dd5f3ec19316e3c99e0cbaeab79ab32c19ee89163565bcd34357319517b604c88bdb1e6242f583153063dd96acc1a1a21acb865ce76a463ccbb9aba85eadea78c98698932dc79829c868b90f35147f95324d810c31a62de60cb74ec132728ce98215a6997a18957467466cd7b12b798f0ad6946cd931895ec6fc6fdb331e28a3fda5604cb59ceb)
(br 134
(k 9 15 0x28c5e85e8b50af1732f45cc579632d4a333c2f42165bcb50b55ac43cb597a2e4cf32c23cb78cf18e2b45c863c54ca799e4998a29e0ad6acb79a65e878863cb99a36ac63d6f2d432e2e5751672be45986659d60c764cc28b59e222e15f45c30d632f47d82acbd53c2045c8a111727415f3ecb7244366ba9933025ed4f315a116a16333c33cb91632d5852fe2eaa786194f2feaf98a15f58cbd08f17529e5e87d8ba98653c4e8c28c2b2a6045fc3ad5f674b5314ad05a9852ee5ccbf98a53cb70a51d635e35eb1875abeca91732dab16316b2c66382d6ba97a568a996329e2f6cd875ae66288b8b50b558c43d6b32d9739c2cc214b59722e48b2cc5e85c8bd30cf10c72bc5199e0bd2d6789962d65d8ca94f3ac0fe73865d753ac57839cb31d66396a09b0af1ce47b563ac32a4f96632a11e5bd9d30a448bf84884496a3ac67b5618644cb58bb5bcad0b78308892bcb5254614598cf1d62d4a2972699d205a96e1bf2dc2cc47b56619ce21e658ff06592e2e6678b995f65435eb795f2cc7c8b9859abe7385ece753c64c57c8f1467d95e12a32c19eb791e1736ac19e898d191e5ad6f14c6742bed596f7ccd0b022de59c57d7705396e7c8c798133dbf16f2ecd3032d8119b64d672fe13ab79772d62ccf708b9bd1f6b9845c67ae61f27db3a2e632e678f96546a4c08fb132d78da9ab0f0b2a11e7d8996bd8558cd9)
(br 174
(k 9 15 0x7286598a6a460cc4ace7342de18ecbae6386c485bcd918e3858367439c5cb22b3996c88c4afe5ccba9a5332322744644c197f6259d19d1ee33ac48ef3224683cd9154c312bf8bdb227381fe66d9d59c1e633a7f9b2c183cd835cc2deb9af608d142728638b79723fce91cec8b4260833ab78c5654c4821eb9ad615eb7b220e11cab98d90baae6304578b997ace8c560c34e2dec1ae62dece97b0e0ade6759717b072b4eb9b2233a6246757359da10e72ce19968454d6f32e2a6c1ae65ec59cceb122de2a66597b1cec8b5e6780d960d671ce0cb1feb39a565d9d0bfb5265c18619e5e9ca38465c5fcbb364778cb1a639d9d6ac18ec18142738d34cc87b3219939c674d319e19677b560999ca2667086398accb520c539cce8284c13bc6790f0cb0c739c778cf0729dea9b52cb8515970c10e1675996940e721ecc8ef2e4664c7685735dc60c5bd910b92de5e9971ce065982b79834ec1fec48c4b22b38304cb06cb061fe5e9970c117a3fd8959cba8a2aeece8598c530634264421e59b3212ad29721de4cc39460b2e21ec1a8a04fb2ed38628b76642f46099968459c5b9a760cc70a998344c21d970a9b2e598728c12ed6f5cceb)
(br 206
(br 70
(k 9 14 0x2ee1bf2bc73899b423d8bb8438f6758b391e1661d22ccc12ee5b868d775fc5dc6647889993a2d585027d333042d42bcc13c44cc9d5cc2d57f314302af8789ab5cc3945785796ab783c4b558c1eeb39630a309317a75ae62bd410728f1644b1864d6f5cc514788c51d2b3a2e6782166787fac65a85aa1e22e2d4789333047b86086094533cef1630c168c8b8c89730a2aee332c79533046643bcf158cafa66738655912fe604b38caae65dc5dca994510b5bccb96a0af5dc0ef5cd9963ca98b9abe59c326b985296e3bd6f4cce5099b1e54c32251478a66bb827d3359c6055f07296a2a6998d59bd1ca61861b32b79d6658685850304f11af515330f134ed08d0b26b986053359c58c5143959908f3c5335dc58c3c5a15fc5dc604c2ace21e2a677ae616a0c0ac25a9733bd63173302af878afed58678b51f23c47487488b90a1332accb30430427ccb1d6628678f91e23147495e326684d193322e5eade698d59810a9a66bb8739450a1604c9839d456947dae65fc1f6c097f57c6bcb98cf32e6946ad77141266226d5827450a82d08a98ff22ecbb261fe3ad9f07ba2e0ff6bcafb7ec08579451fe7dace15e0ff4cce519e5dc745931a68b8f717c294678f765c2cedf9d60a1394bb0deb2e5dcc35bc2de17e99a163dc4cce713319616a5d9fe2e62d5950bf0e719eb98284cf294afa2e1ee4c8a98679fe3c432cbf9ee16e7ca820e542c7396f07397a788615a53fcc30b0b0a3e4fb58cd9)
(br 78
(k 9 21 0x4985a8b3a66628599e21e25e87995f2e61813cda322e6082accb11717758416e295773066251769460c65c52aeea099b59c5057f1175bca99ee16661858cb3b0a7f8226578a728c7b8b78f723c5f8699331865b9f22c235e1fea08a159c5cd6f0a157cf33646541362cc31e10eb794a5fccb42c69b2608f34cf90cb1fe18e5cc6585fb5e57d17032caf1762de5b8c308f34d0b0c89962fcf71fe99aee72816a2de478629467c89998218645d7734cef1a11bf57cbf8b1b0a5dc33e628cb95f2c6638ad0bbac66ca822822be346b98505535dc5dc70d8558c3c57f6acb5060ae62c6bf85fc60b42af86855f32ebba2e31e326166658658c99e269c18422b3234e63982b98a09991996bc332c985f96e28a658659e221ed3ae61e2614614b715ad2831c699ca32c2ccf10c7305915dc18eb985ccc7332c0abe33270cc78d395f0c163d7358d3339c1771f4cb18a177314e715f18330a57c64d7f50434c7b8af94139d7715f30c39c5cd536540cc96e73ae664d332cc08f2e65fd0f30c23cd913314618a599ee1865d823ca734c4ccef3e4e1)
(k 9 15 0x10a58454c792de58c57858ccf11718e2d42fd732c65dcab1733260d65a8489752eec298e2ee2eec291e999ce11e1a62be5ccb398e999d66080f2af8cf5d41966796a2ea2d4ef0cf0c33acd3060ae65fc0eb23dab0911822ac2eec298e99aea0b9b56a9820585584b539cc507599e0e75d439c6795e2662662cce7304c70d59535d428a73aee3564cd731ab326b397f0cf1865dd6f34ce9075b3258c23caf28a1761167590a0851f25f859cbf3acbb8b317633cf715331e57cb784899e266599a60b330c6acb78cf34c33d630d32bcb538457c30cf932634c3acc70b9aa658c2e6c9ade1ab5cca996f2fed79910b79f2afb2a19e10b5cc33c63adec98c88d31836bcb995f5dd170eb0b79d6698a29961d65dca98ff0eb514b79861860d247982d18b38196df9a736e34ed287fb26c8aee5d41bf35e64c7cbaa665915bc51439c63cab32cd396f18f177514b7b2611764cbb8739961ced38b731d734cce50a31b21b2c28b996f276758b18ff2fe54caf8b1ade2a65bcd30e560cb50b0aa60cf3c4728c796a1ab67c6856f30d7316f5fc3acd0875986af835ed59ce19e3fcc358d950e519e0e758cd914634c27c59cc32be2bebb9fe16719758cf12ac5cda70d90cf60d610d0abe638d085ccc119ec48748d31ca33cc317364cbbade8b8c987385b9d664cc719b31231e619935bc1af54c54d9b34ebab0a1fe1dea9873ae618539cc158c43c7f9532de34a58c305933c5770f119634c3cc5bcd32ac5bcc710f54d674cc176ba96706caee19ec1ac61832eeba9931931615dd6331c64c32c578798cf1967b8d359c19e70da937e196b38d2b26b18b190f1636accbaea78833dab1835d45d4cb867b56c98e18e7196364f70c9b56698738ef58d53504bd)))
(k 8 13 0x79b2e1825096b0a1604ca8b3a82e0831ce516f32c698b9b521a932c3c4d32cc2e4d48c0ace678fa16f13aca85c8d96041b5a93145cc758d31b24a83ccd31d62d65ccc70e930434eb986cc609d2b59771973066fcd5ace37eb19e20f159c266e1ac65dcca9fe3265d431e47997356d98c09636546081e2609423146154d851af19716f0eb2cd73034ed0ba6b9b4ac48b18eb0eb5ec141684b35bc5ec5bcd08d584aade58cf15cccf65418e7484898a14f624b79970ad34c759825dc5bca78b7ae62decb8c133d750b9b421a75ecb537a6942e699870d33695631a72fe5dca982d5af58d970b91a765c2e6999b974c54ccdb92ba8b09531535cc3c414243c7f54d750679e216e6cac62c65dc5d4b1aa616615332ca13c41ced794f584c16ad85734bd)))))))
(br 167
(br 110
(k 9 18 0xc72a6d898934a04eb56c2b5218b61479b42b395f0c9b0ab5861db137a6e4615cd0dc8deb12a0b6a6b413ac2b42b782a6c2ace5ac6156f6443068680c32a66583e5b53cd8f079b6ac1bdab383cd877743cc27d836946956b6041e661d6707bac60a32bc5eb062c66785e9e6c08678f34441ee5b85584e8a2956609e63ac698c39960c360d6363c18e609ce0f367ccb83d8f360432c73ac62c63cd8354c58c34ec0860b3e61c4343ec9d63d3319e302c1abe2f664c5ec878a2982739831450f7304d1b02b58518f32d619e508604a30a994622e54daf1f46bca1065d53644cd98559c54ce932c1f4c28e52f43cc758e54456f5f439c28431eb38cb19eb7865ace6ad536f41ce508c79ab59d450d5aa663c514e73a4514fb075a22c5b2237a0c332232d536ac37a868c765c68cd5ade1420b13a45099639d45734162768be8d5bba65d916041565ac61cc8aa6c08638d321e1ce7589d15318e274a5153605bd6142c665d7d18157cd3843ce75aca98a98a99ce2226055f4cc4446384c8c72bc54c5597ac1833c39c75996a98868eb57c54d8315362c30cc1a8ad5b52ba862d6f1536bcba837acba22be9ab1530798cf6f51119b30662c678a13d43a4e70cf16f30633cf50f565c266bd9ce33660ca9b56d7b220bf9ce444c1b223d5d9033660d671423a5915bc61cc898351464488afa1e619ec8911356c59d9684196a9854d9717d4ccd59ce3426cb52ae8678c79a62deb587b8c30f733c3ed6b28c314132c098234cf30a99d630c578a3053b02608b798e34c282559533dc306c09e65e83e8a9b565bc45c64d8f1536acb7ace2de7499604f8f322648b420f359c7da8a18b6b4a294a35a3e4182d6b726143ec9960416714ae8b1e5141f6afb565ada53641f6342629ee28a2accf39d61)
(br 117
(k 9 18 0xcb60418aa98c10bd60488afa3021a6c698519130a679ea0be9af64c13e33c1ce67b5ec9b5619e1da2b4869ce3565e98b63421a314e730a35e6999118d5f425c19323ccf39c2f4d30e90cf6bccb7358f0d59af346658bd5bd530e507697a444cf60d750768bd0cdb1ac097d3cc444c08c9b566bd53039a5697a32a738196678e7306d5b5e444c08d782f59334e1ced7b9ac78c6b22a9aeabc8254c31962dc5159333616e18ea28ed0b72fa608bc8605935142dd7d33d8318531a604be864cc997adc98131a64575312336beba23027a8d599b35e604c9af20cf25c32cd363d530a70f716c0b93043049533c66ccb20c54cc58c9953316c78a997a31acd97d34cf359c2223647a82e4a2af21896bcf52fa0f53059133d8305c9820c4906609ea312698608f509f34d9b3cc0d79eac8ade62cc18d5aea35e35e888659af6ad7954c66ccb86acd7aa6356cdaf273aba1a619e608306d79a53050d2fa1862f2a995d10d02dd0d6bcc11cac19b234a306d5816e69b562fa7297563c608d297d29433cd297d604bd0bc8bcb1e5e95d2fa65835686b265f464c6ada75e41a55d50d0bd5e45e4c10c15f58f39d6105b8868d3aa6678a9986bc8634b3aa6658bd981306b0865aba3166ac3847a859d5363c4347a84a972d5bb231ebe869d790a9b56c5aba2fa17a3b461054da73b4c68d91ea16e5e97d2558134c5e42e4d0aba30267cd1afa186bd876b06728c0860d810bd6857d0d0b6a0c36acbeac2d28d3862dc134ec082dc67da724c34e498b73650d19f17221ac09da0cd9a16050d2f44457d5e460c11a62cb918ebc97d574c1067b5e69ccf8cf8a98e76344cca9854dcd32d8f6ac6acc7b765ec39c6ada51331956ad8f68c684704868ed07c99e34da76ad8103d97a445835d55f)
(br 124
(k 8 12 0x1b52d61a6b3b0264462d850c09a639d752741a64e85a8bf16e30cd90e51e66c8e11a657c9d6046bc569ceb0b5a0f560436aa28b793a6c830a698ad39d7563432eba8f70d5aea0c5302ba9261612be7395e698af13230e6184b96eca8c3a8a634c485f88589f2be698b08b739c23cc3604d90739a62c26c95f33d0d0629ee31e304cf0579861812bc65c2b581284cf39413332ec0855a1e3dcc50568c143c9998615a678679ca738799b53426344cc7988f16a514c998d01f4b53cc1e64e90b23d812bc26613ac698a2665a8b71d2304e734d7d)
(br 103
(br 201
(k 8 12 0xc79462b4b595e0b9434d90ed2f42d62a6bcb222d654cbf179181395c30645793d4c09a62d628c3c47299634c5e58f302be9de1a65595656850afac78f518d2f45f4c69961421e2658e10f11a66e4bd0c16047a94617a16b26d0d364f7058989394698d9060cd925c2345e4ba97d63cd33a45142d669b1a7aa260c78bd3c42f4d906397a608639da4183b5791612f4ba8b09916046057d34cf30d3aa6504c086383b5af0ed64418e34c609dabcaa60d354d0d5d458d7d0c89975d46357d1811813b48697d31ebcad616a0c7434ad086b42be8bd584e7)
(k 9 15 0xd36ad8b07bb0631a798d359cb78d2ac20ed314435a5372ba8bdaf260c3d469b16ae96115d5d4b398d6445e4ba9ad15d0b90b9575790bc9ce7683657930286b4ab18d98bd8e144c305631ee34c5ecc59e618258ce7181216c1afa18e5d46c8af1b31753cce72c62fa604d357c3dc1752c27398263463469ce71ea698d29ee5684a8d38b1b16172b0b4a5e8bd860a2263c5acb19cebe811ad48a5302d2a1ac282dec483cd6f62cc1aba0ed1f433e31dcd2f431d0d18aba82ead297ac2863b020c6ace58d8f2221ca3dc79b0215e6982f58d0c70c5305972ba63cb19cebeb7a31a65c1ab305792ea65865b1e65d750ab5e4c0860b0a196beac62ea604376ba8dd91e11eb1b1e69816211a5bb16698cb45c15e658584f10c10ad0b532ce558c21ab19b2418d586ad6f2ea2eab191e2c625ccb0be91e17a72916a98b085e8d916ab18d5ade15e3947a96e69a160cb17519631e5d4bd3c4584d930205e9a6bc9ea859462de2fa70858cd339c15e699d20af59c2f56316f2a6ae9b215d0c758ce71b20c2342ae9d260834c55b762c65bda715308b92eb78ab32ce544c28cd98b3847b66c785d4be8cb63d630ddac622c364b70ae90d364574f50f53c458d8f28d833dc59cde8b39ee0af3c45a8d31822be73afa16f5f454cb7af25841e23faea0f15f4c12f42f6738739821ee6c8304d93d469aba1e21ea63826cbd34ced3cdaf))
(k 9 18 0x8597a6598f0c70638c30f732d535d4356788c71eeb09ce15a1722458f09996f3bc85832c48aa67b97a02e5a5584910ad5d464d8d18e738628ef60442cf534c34a698c79613ec7b864d6339c3ec7a8b09ce4e8cd8a99835bd8d061ac634c5850b1ee5e9b20c50d917e709ee1b26385d42a6c69b27b8b09c23a4cb0b08c08f75e4d93cc31cbc8bc98a07d8c56d47b9c10f72eabc9916345f4a2b2eb58bcac60c75f46fcbd3564356139c18d3dc5a8878c69ee2a6ba9613143144e864d7d2c2578a9aea1eab198e738be85f9ee13a639c21795bc5e5610c39e63dd671f662c638b397a1b95acbc8c3acec69b2c294a0d30d33cd670cb18734c60da513332e738b5b22ba83a473b5a6946950d58463c1d539c54dab3b43b58f7343dd0d5e418a17263d7939c5e4749e61813bc739ca2de69afa07a8b796f5e5670f357cb09b23bc584e76b49d39a16f1967a94515f39c1e6b395f18ac09753b40c0abe499a63647ba1a0c51b958cb09ce09139ce95f432c738d9046972e686c8e925439c39cd931436473a8a0cb1562dc859b23bc42cd31a739cf5575a10574b71ca7b85e84e8bd2ba3b4c73cc1455757917a06d099ac6daafa2fabc8beaba10b2ba45ac26289999716117d57c65cbe97b574f331ce70bc9750e95f45f56142c3b4559e654c116da8568ed2faba8a9af215a2f5611892fa3147aaba738be85a8bd9754cce717d6055f32c5d4ae83cd5f6041e64e9892ba6c8498d91eec78568bcaba2c2c09ce15a274dc899b1e0ad39d815f4604488479365e8c48ae8aeba613ad6af2604f534daf046996054cd3af24eb5a1a16b5610bd6f46e4488b91636f57d39c3022ea5c9bd2fa73813339c9d2e4c08ad32c0d2de97a0d3a6628c63b5a7a9a618f04a9e63dd811ce4e84eac22f4d9614c1)))))
(br 162
(br 169
(br 188
(k 9 16 0x1cf067a1ed3869ccf0cf43db75cc5cc2e6ceb5636ec6ace5d41ce394b30d314a6582fc33639d8f5d463cb79a6e48698cb654eb09d21a6c87a8cdb0218d59cb7b3a638332698e716f32ced0748f30cb29455ba221a4c8e7674c10f50e74346458d0f53562eac7b9a282ce99e36234c508b78b79ca2de6099639d7d64c34c5f8d910b1b239c7a98e073b3a7485bd3b1261de7a84197539cd31ca11a574869b203d91663c3fc77b6634834afa26622c3fced2c43fc9932cc115d1ca0f35cc7398e08f24c264f508f39cb79a60fe2ea2ea738c13fc2c4ef1332fc674769955bccb0bf364eb06757508b63ceb18219619628ced1ca34c32cce9823aceb22ce90a334c28c569da1626087588b32c850548b9214609e6b985d4eb1752d45ccc71ca076b26ba97334c3b4ae982738304c71ca50822d5d1da07918e7699d2b4508569827a862cd3364cf6bc3a4739870e71c532cc39953b4ae8c8b1a38a744264ca832ce51331ce60ba2c8b3a3326346ad9d5041a72fceb18f39c1d6394608d373c285a733c1cf69ccf0ceb4e60860b4677873cb399e392654cb6ac34c3b4c10ad39c33cd39c287ae607a9a6678e50870f533ceb0d30d34ecbf0f530433c7f9b20d31467a83bca35ccc70c10cf376479ce1332fc5bcff1ce35633ab79de14667996d78758c10d33946383dd3b18634cb99c211e5ace70e70e75cccf0e10dbae619e859ca1ca4e9870971d6698f70a51cad58cc99d304cb5f577)
(k 9 17 0x3750f1812fc3d4ef19e63cae87047a99d6344edb11870f56bd995dc1876ad815d41ba346bb9960c9b3a186749961a326665b5ebe819e659ca186748dd2843b46e99d3d418e31e67942072995346d5852a66d78999af5dc5042fc69b461ba64d9b33a10e758dd19e529136bc6ac5d99d1ba44dcd5bc37ab79ab31a64d8732c1af74ccb1a731a26665aee1da0b36bc608dd4cd930c699664d8704cd7d6bc868de9da1dac9833d9337434c6e9af61dab39d7507593b1ba28432daf0dd35ece86784c9a73746b4cb3d56f575910bb8c10973accb1ba33c35e6586caee1bb6443a4265af32d7d57463d6b65c06bd8f704cb5d4d884cd410a1196d8987674266d59750d7afac38c3b26d480cea82d582ed415bc4cced5d43c5b11b361ccb6441da17d4cceb32c708d919ec6818f4cccb1e6266c99bf6444ccc6afa1ee6356b1931963cd87605670f30ceb22658d798b33a6ad951a931a33eccad61d64341f24cb2a31a6ad771da1de5dd870e7b1ab5b021e618367c5bda73560a36f59733c37ac886eb823327444cb3a608cb869cb333ab79d61b7356c697d0749de33c7050f664356778cf21eceaee32e1a63ac67b1a6542cd7d33a0b131a678dd356d4b5eae86bd9531a31e768c10869a633cf90ad0a099ed58d5b4635e63ced3ac32a67832dbd35669c6f5950cb68cce9d633a705af5bc16f27c5f8cf32c32ce737435e5047699e3cd835d573))
(br 174
(br 187
(k 9 16 0x7aa66634c186bcd30d378c16e99869b82d58704ec9a63bd3b62c364684f5276d18d093b0e7316e09ab65c21621650843d9f2ccc59ab07ab1a6accb8cf6bd9934a1cf67ce719e1ea708eb0a1394608dd6645fdab1ab0cf18219e878eb1baccb2e142cab82b98c58c69976bc6859b0eb5cc5cda559c316d096702cccab06d78ca8d7b1669a761676accb1ce5cd6105b8ff2163acd91c233678cd318333c2ec858cb1af30e5983fc65ceb66cc39862ce32c778bf96e216579a635e6786586996e33cf56ac2cc28c60ceb364658394eb30c23cec8bb34d3b06088f34e3565b8cb4cc699ce0c10bf67ce721e3ac32cef19eb9af22f27f9b231c364d78f7304748e10bf1fe43cdd0b73ac2bcbf90f16e6982dcd330617e31c6b4d30f71a66086c9d61d261b3632ed7ade1762cc69869a1e1561b25f8c11a633c34cbb3dc43c364ff30c2dc698c13ad670bf1821ba7587598634a61cc5860b3669a761764ec5fcd7a66266cb89986ad7f19e43ccd9af6cd6732c336998c1166266699ce0bf304cf97f2160e73a26ea1e3ac678ef5cd9d)
(k 9 14 0xf71e61e62ce5ccd30d35e4744798bc9a6ceb36162be8be9ce1ca2762766c8ce9c23d479ade16f36472b060b78af13e798c19ee6c89d9a60c3674e559c0d966d7919d03d5ed34d3b62c4ecd91ce62cf5065a76ceaf65f42c25e4d960c32c69866c6bcf31fece9b209f30666cd91a67aace60b420c8afa2f2d0b5660c644c18c1b42ce8c19ea5ac21660d9932a6446559d35eb9815ed7b3a0d96741b2a09ead08bcae61e6be96b59ccf0b9866d7365d3b1af34e16eb9af2058b5eb9afa62c04a97e708d94ecce8f560c31a5cd831ea16e9d85b8c366c36630cff32c60c7f867b5e5ccf359c3643642f22f2e6996d5b36336b98584d960c166c8973060b225ccbcb36173734bcafa322c18b39790e1674c1b429d869813e6084a8c134d9b3cc67867b067aade758744d78cd8cdba2c88d899160c509af19b6759119160c66c2fc3e9a6e1a76c58cdb2ed0835e6583ad3b3a5915f56f13b065d3b684d98d7afa19d6bd9b6457b0c88f319d7056f32e3823363869d8599132dc4ecce9e6c38ce99b19d1ea7993b644186cd875a7615e364f35eda116f32e3c63c665833ccb744d88c88cf685ab5f41eac883d5916841ea5b83d4b719ea0b3ac1ace2766cc39ccb8b79e6cd87545fdbd644be9a519d584ccb06b985fc1417057319ecbb326c40e2b2eb9b32d48d8865d736a57d5acdd))
(br 179
(br 190
(k 8 14 0x1e20cf1f4e905accf1f46ace932c2c4748578e90a7274f934c18668430cf91f4e50990994ec6ad131ee3fc7db021a660d3b2dc3dc678c7284b9830caf3cc162e88c3336336d09966e81cabf9962fe7d8bb8d30c32ee6e85b9d63cd330f331e5fdbf0cb0cb3a4356599ba16672832ceb0c316e3ccdd0c333d8f6c591029caf1823c4d307f89d9d66184e8ad34c5dc759967283627c9861f27d9d20d36842e67595a7083e45698667872c9d9b337ed09770f70fb18661d3b13317f30c2dcd32bc8904ccb79ab34c6095e798998d898661ccb0cf0c313e5dccb1974eddb1335ccdd674196d08e50e50e134c33c699ee3a5771af34233c7498219d2e6db9a13ad79)
(br 192
(k 8 14 0x7d8dab0e36ad29baf68d290d77430c798d36b43ac618c13b470d9d07d9b23b58d0f902c51732cd2899b866196e32c6fcf31b5685877b4326c39331a930c6d46ada9695dd37445cd3374758cf09f3cc684c30b164ced032c7a98233c3d49d1932b5f506ad8764cd7b82d68685ab1a96e434c6c8679623e5af6358f0b30eb4cc366694eb30c5e499832cbcb666fd9119d6acd3075b566458d055a661ee356df82adb34cc679a6d78618d78cf35675ae6bb86e8fb061dad684d79771bc32622e30e7f8d29f65b9ba36a374e10dd33df50c30c333c7d8eb3b40c13b4cf1ba798618bc96e16e678fb0cf3cd730eb02b45c9dad599e17e7b83564e9f63dcd963583060cc30af19edf9ba63461dad1870f74340fb364af09d0d916a435a534c7bb1a16e3ccdd3e4694d698d5dd6b)
(k 9 16 0x1a91e633c34234c684cf5043941e6579a61e65ccdd66d9d0c3057b0e504d319e089a825cccf0cf30c374f30a099e30ceb0ad31a3b415a57b3a18b264dd34dc10c311734c304f71d60b7504cf1e6c8b1e03b4ad16f356c3b5a31ecbb8231e5dccdb1a37a21abb821adeb1e7698d6442243c50d68404ea825dda132ee0861c2842ecb114a3426aca9505bd644dd069a2e5ada901a672a2ecd872aee1e6998274dd3423c541674cb0d9a821a56cc685ab5dc678599fe1b27b8d59a664c30ceb5dc64c608659d6cd8c799eed8698266e8aee182cdbb6568758f31751d164d8f1af60c6ad775cc3cc2c5af0e111734c356699ee3a5772d614acd86c834d772b42b4d7b1e75b1a1ee2ee33ce909d861b1e0d3186d5aee658c18cf1ab5dd730bb9a60b72e6ce9a5304d09b275a1a1fe63c3367598634c6acf30659821d669875aee9d866ceb19b2d6c9875aeeb98798eb0c133cf53b5791ab1a14ec30c708505ab32c684d363c504df84ab4a6c82ec798c31f63acd90e515e6784c8bb96a6988b97930461c7888b982342729962825e4b99bf01d6b9ba2bcb1e1c23945dd7360cad0c30b31f66c8bb9a618e3423e4d3196708684c318231c364cb3cc9d67419e30ceb0d29a13ac6196b1f61f2c39b21822f263cd92d6698c18d79a55e4c396b3a50d1410d31b232c5db0e34a33aba98619633a61aee3720c3694c8a760c9bba5788b98732d8f0f31821a61827991217665b3a1a545c24444a8231e3fc79b0e6cb425ac4ecc88a09b215e33c608d92e6386c58bb6758337561)))
(k 9 16 0x5cccb5e4c13ac738bc87396a748ca860b42182c18d78c30b535e69aee2f22bd733641f669439c2fed29f21a63dd772e6869b20b332ce51a135e708869824e8b98699795dc0b36bce160cad03e58f5cc5e465832d79304618569c2bb85dcc16841772b4e1182c1b3a193316d08698c30d33ed7f075986c19ba0e963c15ac8a7632c68c45d3b0ad22ec0b5e3166c815e778b99d67c823caf03c94a5dccb0cb264e51171d6196728cf30434c6fd83055b1e6fc3a4c7a1631e9d867b06c98c395e579a626461cc3394224cb0cb3042bc659c2bb95a18717cd9052a1631c618578c134c30cef1a135e6c83ccd909d96a30cd33e43e434cb33849d67464cc89a709db42282c797762c1b2d08dcaea605af061b227480f364d8f61c21e61aee32264c30cbbb422eed7a2ece9ba16a2766085799e16a33c2f2759826585dcc3196294276698ff0b132cb53a460c64d8f1b14ec2ee619966e8c38898bb09f45c538c36843e5811176b41a6275cb1a131d953650d5bc5dcd287d9871e23dc658e90c9af2698698d939d0d1871a960c3edb53756b))))
(br 160
(br 174
(br 117
(k 7 12 0x2cc2cdcb1af4442e4f508885c9ce6755f5d42de598f55ec5bd830e50e50a311e6989996ebb9831ab5d419e888f30d33643ccf50629da2f46c96eb7b1635e5d4c1865adeb08664c898b1d43bc5d5d569c57cd39160d332c729af1da659b333acc8f313369da90ec8ed18eaf96e176b7ae61892f65cc3958b684744bd87f87f9e6c587f977585ab0de8e562d83079b222e6cd9835bd67)
(k 9 17 0xf557cd318b16f58430e7997239a1f6ce9222e62beb3827caf39ab79ea6c85847fac6063b4eb9abe738b98738ff186142638fa7281225e8c696f1ea778f70b097a2e4e708f0b73d4658e73b42c25a8a92de749a60478bb3d4ff0e933a6985c96139c584f736417f2de698f71fe7a87a87a9ee2bc7f8699967086acd33a43dce50d08cfa66b98a987fafed58cc82c6bf98e43da765c3565dac2739660ff1963bcf50f52ce69866597266634e70738cb394584d90b70d9584d332e0b734d8b0f759dab0639ea34c584698cb3dc748698cb3bc6ac16ed5ac273b3a4baee0a117a17a5c9ea4445dc3fc479b2d592ae68629ab3b43148887a9b25582a47d1423a4768769eac886ad7b0f55dda90a9aee58d9d19d0ca86cb3abbb5662c6757b2d61b21b2caade1b21b2ceb06b085b98317a364659110e11ca16e23cd31eed582f4c71b234cf307fb121566a42f59d62cc89eab380f52dda11e6488b79462eec68384ab1ea04d2ced09726c8342d49567283bc6a47b3a42ee69cef15344ca305e9ea37a3e8afb52798cc99118d6a56b0ceb06685671832ee2262f5a135e3b4b731d7333c3ec698ff073942266699560cb34c32ce72a45fca30739ca1a65bcab1fe5783cc5b9111ea698998b79e63fccb0a139c9d0999a654c7385b8e72acbb13317a2d65fce71532c23fcb799667c58ca30a10b72742f4993d4f70ceb160ff67567163061ac67f8ceac2156598618c59e628c9d244254658bb16e19e3cc62cb72ccf53643a42745499613a4c8cb8bd02ecb73ec89ae613a658bf8e91732c632ca916e738fa0fb5cc7f911132488658cb9ce7085e85187f95621c4f8b72747385b8a3284f531cdd))
(br 176
(k 9 16 0x2e6ec8bd8b1aeed296f0748eb1b2ea8e50afb56d2af212a1665584a8244caaee5ecc7ac6d2b426140d2162ecb2a356d29855d4122738e90bb9c2d2834caf07c889654709ce5a83ac7932c2d43ac784c73a4851930eb1a6d48cf0758fa5a8738e9294294ea88534a6c810a37e6cac6bb97b30e3aa7457568433c758c39b23dd832be738f31d632c1d6af9a60ad24432cb510a678738af9962ce39ccf14a788788d29e61a6694e70cf3dc8f0cf3bdab2f43c4568d58af0f133cb50d31633bc2ce699d65e8c504496a356788b1b2a1d2529960a527c6983fca561c2eeca86794a14a7cac66c91a0598349f218e5298a18a7885285fac631cbd39c67cd085dc245a12cc7c857da5295d1364364638cf95f35e598ccb0a1b221e699f2166659c24eb3a1e20af2d4e90c719616a384d30af90a75817b6bd0b32ce51791792be5fc64d636ace72b42bc3e5633641ca6586581a4b919533af09b2c28658c7384674c28614cb193364f1065b1e39ce51ab384254ce9a9684b30b79d11c26c8e505fd5f6ace73e49d6b414a34c7bb1e226638bdb560f3091295752f42bc2a85eaea2759d0589ca244e70638e51671dd6846d6a42743adab33a7087294a658c587987993ad08af8ff1932f633af6b422745fcc5b5a52985364dd)
(br 169
(k 9 15 0x1ce1b233c43c67acece82d4e73b46ac5bcd30d93dd8d0738e533c3b4d698d163674c719d16333cd96bc394698638cc8cb1da4e8d90cb61c43c2b4e734c34c738cf6ac39c6c8e13dd8d133193332878708a563428cc69ee13a64c7544289d58c274ccb1a6383dc274ff1ceb1870b0e634d9675771770ad35a6742b4394b919d2a4634c53b59907ab5ab7839ced0c52f4ca98d64ceb0deb6a30edf8c3b1e65c4446e4e71b93bc2accf033cf71c134da91d36f58f6344459907a8d31964e9663a5ad19f6341b23c5876f4274de87b89d18e3cca11d20e113af698a6eade1a9635790f50c98d59b24e84eb3e062c8f364364cb275876b43c46c8e116a1a6d8b3a07a9b24e8d58a50ab0cb61cf5312356d89ba0f361cd5b520dd67cd5b3af687a8cb0cb18b3849d0cb1d65e8999ba1ba3d427431cf53646acb93cdbd59c356356ceb3e079b06cf9ab6f41ded5b0e19e2ee6bc67b9e39ec78758e71e6cf8678f93bd8d0dd31ab7ae6c280e76e5852f4749ad056b220d32ec509ce4e8ad6343143e86595a615cd06bd732f2615893825e87386bd7930a65b5a5c99d0316d5bb25e835eb9b1a2745cc6995ae08ec8d5ae6ce863d9313a0cf6bc31e6bdd9734bd0c99d618e43daf675790639d2c8b2a35a18331dc13226e8b98678c6ae6e085cced6bc6342f58b674356c59ba19d32614a32dad7056707395a0749ce56839ccf674ed052b566eb2231a674674a506917a314ce8c68d7b3a528658c53b4eb0bd19d294cf5e5d10cb0b99672f47d0bd3b43b41f476b16e6862ceb08933c50967152ce8b998b33a1622a4eb17328c284ce98e6e818e5087fb5622232c63ade6e84e8e52c42c4549da0cf1f4b964419d23c3ccd30691d6658cf2f418e5489d3740ab624bd2e5856f575)
(k 8 14 0x3741af5cc5cdb3346c68b9b9aca9910c6b821da664d396f644b91a717a2742f4f167431a5e9671ba31a684684dd5fc13a3a4c717a19e2944e9e23423fcdd67431a568639bac8ba218a3847a8ce91a35610acc97505d4ed1e45a972568bd0c686795a2f43d4ed16e768bf0cb2b439cbd0549e660ccf2e4eb0769e631a1963d4ed0d49dace8ce97a7598ed78665cd0ff1993565cce71c10ed18acc9d6176172739a6c683658731a1a6d382e67a8a5306384c76659d5dc1a663cce93a3165bcbd19d0cb3527585c99e17a2e4f53b5a15e4196bb8cc9bd3742dc7f99362c6ac5ed9733c32e3be5dda731c35634cdd0c73b5990cf1a6c5864cbd3c59d03d5ad0af9ea6c9932cc5bd770f53b439c34cf52e61a71da638e6ade5e856b5a6785dcd30d29b22a414a6c93a2d4ff02f4cf3d40ed664ea9ce332778768738ed274ff5dc684cc98318333c274769fec998eceaf2b1985))))
(br 169
(br 174
(br 187
(k 8 15 0x6099e34daf05f8698a331daf4449d82ec75abe3bc6bcd36ac362635111af0d36a5ab5f41cf7058d1ab6a5870e71997443bc758e74ec2e5ab075a761d634dab1ab33da90b31d17543ad3b0fa966d59c21fe43c34ccf1b21fe33cc10e719e759ea070a765183aa479ce444635ab182dd9d634c39cc50e72e42d4e91ca38460996be82224ecd5b4e7583851117a19e7a9fe1110ff6ac3acf5664cb0d58479d62ec67b32304e757c21e3dc73a760cb635ab182c3af21b21a6878679ce34e758cb1821b230439ceb0cc89d7d4e10e133cd48315991c2e8b5e39243c6cb0e0d58d49fe5d8d357c778c38eb19e3bd0f62d9d19933a33e1d6d785f48f39c5f4cb6ac3ac7fb061b26ad875843bc304cf0ceaf235617675b3217633d830ef1d618267b2ed38142638eb182678679a651873c87b82382cb8778c699ed4ad61de6ac304d5b2e6bc3bc9f17e1ca304cf32d73)
(k 9 14 0x1827aadec899d32e3320d9705951a95f465d9135633ac1ae60f30f3266266479a61de2cc9997939dd10f32e61cec8b7a18e1de0a33bd6f34c5e4e73d41823d8e131cef5cc28434cbd3d43d4c128c2d4d90c139c5e46c8e11e46c8d318222cf50d36ac2c6bc9ce478508d30b539c28cf50b91ea608609b23525f5893cccf037a608609eab7b221820f526660b66644ccade16acd987744365a95e419e778e75cc5f433a60b22182bc92e1ce3fcb332daf0d5833cf55bd913060a33fc67b2e2eace8c1ac21ce43d73067cd4b2ebe865d7d0a30b33cc3cc679ea0cf2cc33ca132d6f088adeb5b220c13cc3ccd918e0cf65ce716f43d736f433a21e2f46c8f533ca30638f51b2519fe1fe658999ce0ff1ea608cf1a679b5e6e86747483d4ce91e35674ade19667c5bda71bd65cb3644585830f30b332cb0afa2fa322765111ea34ebab16029ccb6ad5f07ab065f45d472b2acf8cf88b1a6c685d9c15bc3b2cc9a965c704d59830c5382cb8d398309f65cb316f306316cbb3adeae60a73145e8af95234610acc8c895f69cc18d5b162fa5cd972e5791c1072ae6d48d5ba258412ac1873ae65bc5cd970f362cb318d3561e619eb9b2e33a6ad7513b1995cc304cb0cb6756f21c19eb78cc86796f34d8d312182c18cbb167a9cd17a1f462869847b564a8778fe3b4b90cf1ce65c76b56658cba76226196739975cc34cd90d91892f59d6a439c5f84a9a61a72fc5a8d323c34ca30699462cc54b3a70833c6291a608658e70a333c1da548bd19e28cd33d5796bceb))
(br 176
(k 9 15 0x1e60c55f56b0346afb2aba9990c10eb3943acd332a1a632c73b32034ef9b9ec0b3ab9aee64c6746545e8da870b629d8e18df94a19670b3a21673b26be864d7d0f714a16a395770b3364604c1675870f0b266c429418aceb02385872eac2832c7398e33231433aba99932c2f4c73ac42c38485932698528e719d264c10b90bd214294c133c31c384798fe16629431c5c9820bd64cce9d649856873ac62f4304658e764ccf2d44343844cb3a6cb5ebc872817a6099e264eb0cf0e53ace11933643dc2ccd91e62ed870e505e9732fabc9d61465f4b99c237457cb99b217d6559305fb26c394e0e533c58cc39b20c79793058119d346655753ac364c39e65a8878d188f33a758ff30e19f3aca306c9fedd8cf89d1b261cf330d830e50e743c2c45c8af8ceb5e6587386d3146bccf0b9302609d61ba1d661443d8709f1de5e9a61a60dd34c6093e6c83945ccd79d63f83ad7918a304ef0b3364cb03ad5f1de5f5770cb30ac39764c864c47a1e3058134c3accf1ba5cc374bd0af9793ac57cd31775cccb03e5811e6af9b20e132c32cd90d31b279b0e5387585d8bb9a64784f8699d639d930d93cc3fcaf8ef07f6bcce9962ea2ead78294e88e1674beaee6145f45f59d64d7908f18a33c5e8d939c6c91e72cd3047aee67873b266140f339cd36bd9d1932e61debb8bbabe6584344e9b215a2cc5d9ce1ce6286797a1de27c2b4a70d38bd2548f34c0fed7996ef8c59730ad1f25ccbebce72cc29936cd950ef07791e326739a61ce3bc7f9961ce364699e6c396a19e29c364ff1de13a1b286844b3a2f48f30a0ad0d31ca47847982738738c10ef2d4699852f4362ce9b2dd833cb518210e2be5d4beb1e2e6bb8bcace758d932c3bd8703759f3043049d18534c34c658e719d3e4b516731e57ceb187364f330dab)
(br 186
(br 188
(k 8 12 0xb9302c898704b9ce30e2f42b44e87797a4b9a617a6a4c099ec2832c678e764ca50b919b604c38c0a1e0c521a444b910d10d6444358760463cc09b70a56cd9d64cc10c735217a43c34ced0e71d1674c733c6545e8b90bd3a47996607d33ce50e721a3b4c10ce8ce8bd304e719d0bd0cb2b4c7394a56bc2e46555f0ed0ad5cccd84785e9e634614ed5996af91607398ae78bd43c35ad598f1916cc18a65b3633a63d8159c59ccd8cdb1ec283bdb31736a4c0b4e34e17a31e65832d8f3159b0d398ac0823d8f32273b260691e4c51522d45ca1a32a0cb39cc7087a26498d98cf33a5297a1720d239c6786748b295952b44345e9821ce1ce352658da03c996cabb262ced6bceb)
(k 9 16 0x2ee19163d8115f6a4cb1760cb2be67d9121e33eb99863026745dc7995f30cd30f93226a46445ccd30ad0f92d4b999e869af1af0f31966bcd3ae6ce8d785a9a619e87b16ca86bc63ceb1ba1af63ccb1af64d9119359c32c34e32dd13ac33c879bab99da1930c13bc08f2d4674c164ce71ba8786e9e632d871850c334c6a4de99630a32c39c798bb0ad3bcd3027cb515a699d2c3817730ee798f614e706997e7487c9de0deb3eb98b9b1e67ad60c89ce758314eb32c196c89af2e62e6e699e0eb10f35264dcd0d9ae6679877459d3b461c1e616a51b5e1a67c833dcf0ed3cceb15f1da63c1da7599e61ccb5cd9563418163cd3056b5e35e2b4c519d2f4e71a93a43a6c79af0a16a4dd0bd15a0c79825e8dd6f5cd0c0b1e3521ba52b5edc8634d31ba1726e5bd0e9b66c083a5b36a5870c71110509822fd811766e87586ea226987699d31ac995f0e935e2eeceb4e638d799d1d212e304c28eb2b42b4b334c304305932d6186798e9374e718518f57cc987387b8e763d771bd2bec38376478a108757ce76bc182c78c79d64f839c75b5e5f8274c13bccb6441e617a3049f3746bc7999635e638658c79e66986ea1e17a32c698bf3dd6709f0bf3fc27cf306097a7782f4d31de2fced1d20dd4446bcbd3ac34ce50c0b4e5dcd798ec5a6626637ac386f4a56e46e5810608bb3747288699d10f2d6c799e052b5e72d951c72e47342b476b2ae886196b19d4ccca8ed19d31dbd1bd1da5f47459d604cb0d3065a1a374eb17d1ba6bce54459110f034dad3cc75879b5e1e63ad9d4cc30e659dab386550d1ba3460a56bd8d0c36f46eb826143acd78ca9af68d9d07c85e9d632d95065b2a61b9a1813ac21e678eb2eced0ef1e632d875cd6f0dd0604c707b3ac2f4f71e66e8e54cc3cc5fae62e61561af5cd9d1da67b2a61d83))
(br 188
(br 117
(k 9 14 0x33664cbe8cd8698bf64cc51ab0cf73c13321c21ddb6747698d64c33ac997ed7869b021961af21434e569cace8ea840a761827a87a8e1674ed2fa34e31416a62b3a34e5dd956041672d59d1ad1771bf6bd9d2facc847b4ed58ec9e332a05e99eb398a6bc59c6bc8b32c31418ad78fe0792b5c912a1ea3859d0b90c71327a8ce9c276b321ab5dc6bccb1991ab1ab62c6776473d9b34e3be59dab3461b23d49576473d8b23c1527683148d172538950951365e9e669b1aaf8e790d183069b4ef98e5674654d78d9afa0ca9dad79a77346045dcd7baa2be728c567599072b02332ceb6e05aabece8eab321dae697d6ac32c32c8b03c996678d785c99e7986387694eaf8af93e2fc7799532c2b4518628ad1da659c21460f6e78cb10a30a6bc8b33d990c081e55f3cca70871466786bc679e6d59a6c6ae6386394c717a32c364bf72413221dc934c7049985eafa734675c365417d3dd8d0da3565a98a32a314cf0d6869b56ca8cab321ad654e502f57d39a0a54cd9d394254b51bf3b5d16bc6bc6bd8d0cb6acbe8be9af196356478beb26698be9ee0cb6b423c2f4cb326ce86accb326be9cabb82b4728b56742b5ad0cb5f46b42d57d2e46b4f5191604c117730219d182d78315ab5f4b56156f)
(br 201
(k 8 15 0x32a0a5364739a63645296a0d9294c107799634ce50d30c12144cc859ca1823a4738e12d4ad0e51ee3fce51ce364a510f1b2598e88f5304bd028ce131c698639de1a6878879b239c9d08105296ae88e133d9d032cb90c73d4739821ce1467a99121e678c382f4c733c604c10d799e304b50c143d9d3b417e748cf10f34c7b8e743435e6987a9ab64418e52869b5ee78cd8e13dd8d0c70e91de1e6609a6085ade2fccb1de34ce50d30bd3a2c78cb0a5394cf06596633ce106394a2cc0fa5e99e3a26098d39d7d)
(k 9 15 0x518518f20ad28c5e8b931c43c5e8e72a42a4e50d331a1ca0e123cd36ac1a6d58d919539d632d43561c2b7870b1a5a8b98479ce638cca1e4583bc728ed6b439c9d21a13a19e624b51cabe8698c396339c5e8cf04d9a6146658cf3b4f53041ce2d4cb19d1467f8f31ca16f394cf0b19ce33cc698e0a1674c69b252861c61ca56342946c8c73a42e4c098d0b5294609ce2ce21e3645a8c79ce3dcb30b92fa609a602a4b3634ad38432c23c62cc104ccf5304c09de6987a98d0f536432ca53dc3045bc65d8707b634d93cc3dc6bcb31a643ce11ab0a50bf21e598c1314b18b19874cce72745cccc8f71736ac3646ad8d30238439d632d458d7d33d850c71961562f43950b34c43cd90d33a4332c68c699628cc730e2fcff38461cbe9ee0bb57cb18d5a663566182bed39af11e99b325ace70cb142728a36c4698ce8429ea5cc3b58131c1da428cc946878729810479ca32dab03e97a17d23ce734cb503848f196af870b5e6c821e76b321da3bc5e8e71ea698f7634cf0d30c71a618e4786399673823ce733c31c658519a677839cd33a42be478c69d26c8738d93dc0f66383e99e1ce6185a82ed5f39c16a5e8993bc7b90b32c674d9394970658a3274674c68b1afa2fa4e9ce13330c17e9999633a32ccf0e70e75f432d9d31ce518d30e7b85e8d693a1eec68ceb0e6c94a05bc9d3d439473899605af1ea266c08d9ae658c59cd7b563023fd5f744255870e521e222745d56659d19d734754394364a50ed3d56f19121ecc8e9839d0f79c6edd536ec08b193321ec387a8dd84e8b3176d39ce32d5f6b44441cace84cce55bcc39997457d30577)))
(k 9 16 0x65b5e13a6c5853261d63cc3266c42f44eb2ac2ade0dd3cd670d33163ccce8b799d32d7329c3223e4604ceade698744eb1a615f32cc11ced58b7ac616f674e50f918a33a5f9c21ca33a0cb39432daf644c2ade1af64419661432ccf6456f1815cdab0c5a1630a7f8ef1ceb1b2a0e116f6c58561cb50b333a639fe17a7b8f31de088b266e9d638428c4785e9e6698304ef1ba3223cc778c89973ac322dcb5e1e6332394eb1853bc70b3ab78438f357ccb18f62c3dc294cb0b909f32c639e60fe57c4786993e2fceb59c18d6bccb19f30467d9d1af30e63d8539d3309d2c619e19ec28d31de1c2ce873abe356b18d88c899d5bcc69975ddbb067a1e2de7589d5cc5dc3bc4cce7614728999853042bec89773ac634b7ae6658758878f108b3ac698dd9cad898759c6343759f0d333c34d870609ba33c674d30eb32d6f19533ab98f3abe799861ce59c33c266c89ce1bd33c7b87b9cec6b3e18e0deb3e216ccae61825e867dbd332634609ce67b2e0cb33c7bb7e0d33e465ccf133304ef0678b99ce62888b1659d0f0e506e993067b2a29470b0adc9960f3375115bd6b)))))
(k 9 15 0xcb05d8d339cc510f13e39cf50a33a42c27d827d6f34ca732e2bc2e49d2c2172b79e617369ce70c593a5bc658859a67a9b211e2de698ff19739ce10e70d93ec7f9ca0a32e41e65c9b2172364d30b932e5cce7070cef34c7392214634c2ccd93d42e6778ce98a13e1a65199f2f639cf50628a73cc3fc1e6b784e9fe4f9ea6c8cf8ff0d95bc73b7a1ca1a6488234618a73ccd90798a7364698e73d430c698ff28cb9684c108f1462dc584e70e530c5cc6647499d584cb074ac26747a96e28c3e87691e3a477b162c2b39a60ab1ce6c8394b799758ccc8d1ac26583d4a331a16f584d92ce146c59a64b8cb86bd6f34c17e69a1639417242c5d9a62de584d943cb30739221ca364659721221de5c9a61ce3bc698d93d4c15dc2e61ee3057d684685910c59c2b785db060d7b063642c2c1b3e7b8579ce5588799f3226ac2fc2dc579e63dc5db1660c5f45786a4cb43d9718b34260ccbb4e1c32f6d08879ab5f4c898358413e488b09b22bc12a45dc334c33a584c89a6878cf9eeb793a0b7166166cbace58c2c6182798cb946d0af609117a32c6c9e658d6f0c10632fd833fcdd0c51c209916e728cb18a5c8bb9a62f260839424cd3093644b969c2f2af8c105daee0cb5dcc497d65c5cd5f15f1ca5dc698c118abc9721c2c1b322fa18232d7903367b996304f359c6443857960cff19d0e9644624d0af23041ab34cb319159c196c88b7166d782c4e134c728ef2e45a85c982bc8698e1675ad2e63860cb3dc609e6336b9b2e2e660cbb1c30f73cc2d43364c8c5099645d30b91d25e46f59d35ee18cd8c53426bd6734cc191eb7834cd7aee1a35dd7d0385791662ddaf60c35e2e4c117d35e72af6322322ca8e1b06b78cc872862b4e3a26097639d73584eb)))))))))
(vacT 154))
(vacT 156)))
(vacT 130)))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro c hl hr h0 e129 e130 e131 e156 e154 hne hav
  exact useF (by decide) closedS (by simp [e129, e130, e131, e156, e154]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
