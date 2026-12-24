import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2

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
theorem cubeAll :
    ClosedP 4 [(129, true), (130, false), (131, true), (162, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, true)] (rootF 4) :=
  ⟨(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(up (br 160
(br 126
(br 179
(br 112
(br 84
(k 8 19 0x1b64ec2bc1bce711a04a95e09d2c6ba94d2f29795f1be218be99d0755d4bc8b217d5ac7683d96ebb8b48e09e533abe979322379420ea25451c8d35c25c5b8ab0951bc2ad6b2ccc30ab0ab2546b82953b2cc2cc8d06f2b41bce733c0ca4585b90613a4b86f15619e30c55c30d8b25c5dc4b93a1531d46b5692842846790a36a6748d1772a651c66d3f0de284ab1e4234b117722e54c0a56642b5755e435d8f51c9f94665861858cdb4bc14230d2f2acc7)
(br 174
(k 6 12 0xb49b5177674674beb92382234da85b90a2eeceb3231c4fc22467b3258c2766795e3465986796e17d1bcc30db28e698a393b08d142618b31562dc51cd308732d772b428eca84a8b31562845bb3a5b4d5)
(br 74
(k 8 14 0x11633c33cb313b19e2acaf1b609d156b78cf13909d1e4af19f25c58d0f30c2d616b6759908b1b136cb5b822e61bcab51cab9a631c6c4be9ad1916554d0d6b6a6442dc558c70a694228c6449d0d6b1e534b70cf2cc6b4af18e3cb9218634c356a39330b754cab0ab6ec2a6638c31626d86db5ad88619470b316e25e638619a621e67ad60c316e45b160a514730ca11622b4db0cf1a631c9f9332a60f261956ccaea0ada8e2accf057a7615e1772bcab51c6d9861862bc30c4ba762ac2bc851165b85dcc316e5186d8b7ae616230d5319d56c63d171733169f9a60b9a5e6d95b31d69)
(k 8 13 0x6a8378850cb51d9d069b3a4696233a2cc9d032c970cb08931cab674a508912236c55833cdb2d651cd30bc90e0359124b9b66595a0a314abb9730ce94209798e25d9d295750294af09730c65061922294d505096e294850a3b7a294b15e4590a50b105895e6189d9662948d5f59904b89f8cea8e6984b8a39a636d6d17d2b4b105bc6f2c43d45e5933165dcc897d2842bc28c6f17d27469843aee1a6274b12b4c30ad0ad2bc2b4a516b2765999e12f0b1a5e6d94263825eba969284568ed050a76be83164b8c336cbe9a606f4ecb30559b63b4be99e25e274c76b46d))))
(br 84
(k 7 14 0x5acb3147276718679762fcb113b1c62fcb716d32c6b82bccf39c2cc51ccb15a35cc306d85dd5327e5594a11a36c1b66f9422ee4bc9997e618e30568bf37caf0c32cc2845f96e13b38cbb0890b995e718738978792bc4695a1e228c2352f2cc5dc9797e6782c64bd6d2944bcc331ced)
(br 106
(br 74
(k 7 9 0x38a2eed08ccb5234631eb98225e934ebbb3a18f332f28d099918b69d9d5d471464c2258f6747142ad9d62c225755a45cc2dc579695dc112ceaeaca830c66430cdb54d75058aeac597705fb3657c2ec664af12230d2f5cd91)
(k 8 17 0x1e5651f40f2b29913d42643e82ec7d07d0b12dc5295eb28bb8bb94a5ccc781964e8b154c24450b560f22a6508a997e52af212246b3a0bb98f2bc61b3a15e284b15a4186508b487d2bc448a505894a2841be528a12259d036d536749d5d437a5a5791c51bd5e4225752845acd3169234f50feaf20578b1135797947a835cdb2ea764528a3912ce9950a395eb488acc84c8578c728473c285a316b27eb98b59a118f342508b7065942a386985f8cb2bc915dd9d57433a5e4c594a64cc8831e3c9660f25f93a224ae8d086595e48ada0428976f4790598bf3d436d650db644991911653c56d04cb7a654c891a35215625dbd1b11bd33237a78b521567a8ca8738ab665791f4c885284eda93c44bada588638f528571))
(br 88
(k 8 15 0x4589714a254c316e2ec5f89f825cc31562bd4734c14730c4a9a614a12223c5b4be9632ea529020b598b276da94a166276528fab885292a17d254af33c4bcc702142357151ccf32cf1058d2f30c1be61a761f4db04cca390213a5dca38a3ab6be8b88275336656b30c06fafa5ad3b28e55895097ae225425455a8e31e5f4b1a767899e2d66388b8f1040a2e102a3956658b995f18e2762b44a8cb18e2ecab0a11e430c558de2b6095274b8a5e3565a53f2fc30ca395b0bf25e30d8b0c34ec9736cf5)
(k 8 16 0x1a60df1d4518bb18e0df25ca503c94a4c89530c139214a50b894a5f8c70c7176294c336c39c28e23c5d86b34c116529d2619e20bb36c2442fcbb8cf18616d1e4af12227e58c57865aee34836c912155d2e215e5ac9d8ab08719e1862bca337c276679660678de5185590a6d858c67a725d85185bcaf9e2438558a31b69f86195e6590214a4bcc72b41e464437c811770518f25d451c57ad24099618636c57c63d472ee65aba56942010ab69b60855b4cb18e03530d7d204ad274ed)))))
(br 152
(k 8 15 0x37c17eb196f02549d2fd3f28e6d8cf08518625417e2e2618f252817e3c94a4e9d23c42fa5f9da02852f28e6d96239c1b65f8c717532255c5bd532ba618654408528f2e4ae2748a399e1930db316d09775744bcaeafa1ad36c36d5d5a40c35757317762c25e3cad2cc97915364428425c26ca136c749915c4ed2b42e61b60b233cba962ab8508a396231631c61a5e5d56306cd915e553664186b69692fa2a630dad157052ac69798e368b9818e7759958c6646659555c6adad5d40c32b434cb151ca986995362d691635f49505085ba7e6daba7084fc51cb79630cf55c9faea196196a395318e28e6196219e54c5b458d790cf5cc5cd7551c13a2b4cb0de2c53f36c2da5a5732d60cf5ac598b596e36c284c758d2f384a9)
(br 173
(br 116
(k 7 13 0xe709f94712a2a66d9a60db1b4bf18e588639da1b618e5696e06392a2b44e96e0b6895704255ad34cb13841b423c8117d2543e8bf17919d574a10952645b4be85f99f2de21c1a44c9beae8be8cf96f5748115f28ed686992a569861422ec31e54cdb2fc51c8d95330ca5)
(br 109
(k 8 14 0xc5ada5bc665691995cc64464ccd8c32e627ec88e398b63d990910e699d6645ba8ecfaf20895a4b992a0912dc2dcc70952fc5daba2a65a45a4950be9992d2508b497d2544fc284952fc4fccfaf2589ea18b2f224462c812b42b49d0ad18f316b4865afa644bc942142528c589718b13f5e4bf085284a93b416333231cdf5f4274cf98f25c55cc78cd85b92ecfaf25cc58d6f1ad33a28435ad5b222d2ccabe15a2c42f25b8b12853f0b70a906f2b4588be94a658bc98e878284b718e30c5f42859d0a12544fd8b0ad5e4b134ce1)
(k 8 16 0xa923cbc8a11ad0a566456818e284351e4428ad2364fca9063afa33c61850aee4a9c22ca09f91b28e37d6963cbbb3a3aa1ce5ddc10e0b1ec5ada27e19ec786a8c319ea3af265462cb286f8ce9cebc8c58354529362b579142708509793d5990bb96e2542a42a4b712a7086a8950ad0ccaa62dc354e726d790c719e478705792858f08db1e19e9dafa1022fa508953d5910b6b1e316b79732fa32250b5a588186ae8b697d322549793b433cb10c7af2058b1eb6b821771695ac2dd7966461b3e18b31eb492a1865ad5d354bf)))
(br 188
(k 7 13 0x3a4788978f12c563099b1e4bc1629f92f67c4cd772de51c5aca381b4529d23846a8b14bd6370430c5f9713225d553026c578a51e426c595751b63e8850b127433acf942cca3206455312f5acba85f95358c8d93f0cf1b6a39da2c40eab56c88c7aeaa98b59534fc1b6a9a8e4bc25e54d0f58ce15b4a9)
(br 140
(k 4 7 0x1420578a5675992c427e5959936d73)
(br 84
(k 7 11 0x67cb10a527e54d750970ab1464bc2be9792e598186c597d36c57c9f8c5aa65582a66db1631c971ac58c25cc723c12e38254ca536c2eaa994728cd73842fc2dec8aa612f33c4fcbf1465986789997e16931c39ccf0cf2fd2f6bc17e6d8d5abe11b57cc315f33c4fc2fd2f58c26c6acbf17533d5362ced)
(k 8 13 0x2c97e25e2bd7106d25c790c30bb0a98f2b88c336ce90b19d25d4f10d09b61b61b6c5b924886b8bf13f2a60f26d9aa4e82ac6a8978b30a99366193a3695d38408f6b45f4c316634ce10519be2ea678cb0bb15639c31c5d91e6d839d632ea598f120407936ced5c44fc204beac6186205530be9863846d84bcc709b186698619b640b5a0f20c8986afb92b89d233a1363858b0ed06386a18e42b5a7486197eae95a0f109b0c7384b31c93a58f0e095619e7884fca99a631c6d9d240851c97b82be8c999f078b3ed78a98f13a5711b5057a5e5bc9993f0e70bf4bd6313f1ab3a5532e2e0b160d529a204b8b924e59102cce10e15ccb1a360599cec78b718b36c54cc797e9f85bcc34cc36c61a7606d8cf58d7d0e963d476b4b1)))))))
(br 142
(br 118
(br 175
(k 7 15 0x197044996354688a913a33d9931eaa8aab2223e5ad85015a23eaaae65dd936641932b5ad36ab88c9b2238664c67c30c65b26e78dc89db4eccb0a1a3664b88c75ac23e5ac9f90ebaace2b6614554c2b5a1712d239ec2b4eb386ad1f64464447cb5b0a555752fc152b8830ad384eb26ccace11b6158b0c9aaa152196b3b0a0aac8aea322ad8cf8b386aaaacc95d2e20a96d5751676442858d5cd13)
(k 8 15 0x58d790b59aa6445e5130d52fd5b0a38bf355550508db2b45784e8912e622628e4e9ce0db51ca995615b2cec28ad2aa5f86d9752ce4b9aa226688c702c9420d52fc638f221c8996a0cf554147156ba8ad93b2b4cf1be31d671531564fc59d3b2fc30a5e4b397533c5f8ab9be898a986d5672f2615750ab88faea5f8831ce18e4b95a2aa23e56b626d952cb8a38579552fc28e5acc5952ba86885f8790af51c34451cb59969f95a0bf0a395b69c792bcd50cb16b51d751572d61ab63c5e5992d215abeb8a1a2ba8b5a8e54ace77813a4284b95a15a509b606796acc97d0ae9420d1244970972a430cb52b42b4c88508274af1992b4cb6146390ab38285532ae0d1152a3aaa3666d42745a85a8db47d5515ab986d98b10a01c4cb275851a25581e5852846644295a13f07551c42b0a55436cad2a433c4fdad2d5675d4e1))
(br 112
(br 179
(br 157
(k 6 11 0x2d216abc99171424c13ac296e30ab59aa19b2a42a58535a30a215992ba332c8861ad2568b48c78df17904ab32c295e6a82f26f9163325485195e56b3a33a3c20a1704678ccb3a5495a2d57d)
(br 159
(k 7 11 0x17930a56ab628e5585b95f62c0af6155b0b72ac69c7155f62cd506ab321b533268af2152332704d56156b18b15f56c5d4bc9855acd7012256b362ad47087156af8cc855b0a156bcad66585d4a108732c66c2b4d125c356a39b32d65b8658b90b915a275731751725ad8b2acdb)
(br 139
(k 7 13 0x62c23e508b325c6155f30c1bc2d58b33c51c1bd8b3548b1791792dc15abcb1e574d69693220972dc3544eb26c282745495abe8458c98bbb5657b3aad8614af1460b725c9d0af0a3284911526585496318b2c64a825cad274db)
(k 8 15 0x30cb70be8b72d4cf22c5f42d430c9d2dc578458cd95e67866caf98663ab61420b725c9d32c13a1532a462c9d2e6ba86390a13a569426d816ed98a68b993a2b4db54cab04b95a274548214871462de5cc67ccbac638a19615f2d4c32b42c4d564c2545a8ad1d5284c2aea458142b49ab3264585d48b35654b3acd8614c89936ac5d4cc9956ec5d59b0c32de76c274cb0cf15ec986d4ec8d9b22ba8bab0ad58778ca95eddae612214224436b0a2b42b4d11521664ab3a558c998f32a64413a25cad1aa356ce8e799f33a34ed595ec28ce96339e6ad7d56c1850872ad752a44b830c4b9525685685089758c8504a95530aba84b95a2ac9d36c332bc9b50688a95e59d06fce095ed586fb26c282a4ad5f43921ab275992ad751751796d4714428d5664b55ad47))))
(br 173
(k 7 11 0xc793b6c4bcb0a5aca38d89792d6ce8614568da12e1226992a2a45aad229a0b916e31c9512e4289f86149d0c319e549421852d29f92e568a68a692a162185254b92140de2f25ba7e38213abe9792d28f95a699b60951864e8b90cf17d254ad0bb95a274d11b12d46b44a8d101b4791226a88515a31ea6b0a5886884294d25425c5095a13a1724282453f2b4d336d91)
(br 143
(k 8 13 0x19f55caf9752de16e0619a66daae63c3dc2dd7557c1ae1ab57cab0b53ad7515536c2a4baad2a3ae62f25bc196d58c98cb51c13661b360c364c9305559926c27456996c7830c6fb0a2acb98cb6cc2e62ac4b96e15a6cd8f62c35c1aec7b1633663c2a4618c596e31d8526c6cc5b9564aaea1732dcf7070569332698c29692e64885ccc58baaf2699522ea2e62e6a38bab1e65d85061b0ab78a68ad2ea1525b8c29752857927461432663d8510662c614a1156ba8cbad21752a429c5b9a616e6183c8c29525a4a15cc9536d53)
(k 7 13 0xaf98f2a65b86b8c7b16ba85d58d5ac6d94733a33a2d44889d15a7041632a6c892268af21750c5b1e66c2ddb30b7196afae636c1ae7b8ccaeab5a7e12a3554761467d3b06d8618db6ec2fa614f71855dccfad6a38c58cb9850951b931e5486a90a3324e86d5991a25aae6a3aea18b0558c32a46a86896a31e4ea8eba85a96b16f30cf709d2ea6daa60354b75dcc79792fa7b8db4ed55))))
(br 104
(k 8 16 0xd397546432cd30c8aea2fa5d4c682b5756440c555464468d372457c5f42657915559dc50c295537caf88c9ce6a88c95f2b447c4fc32d570eb54d1932e1ceaf9555d5991790b11241475d4b39de3ac1863cd532747133a2f2294991790eb1de52a9a052b0aa691a14d2ee5f4ce8a9aea5acf30db276738a6877afa5d42a647d753cda706b1e64492a0ba9e6438a3034897146b39de39c2d6ba819e9dace778e644c1ccdb0f332cad2a41ce4c8d51de2dc3547511a1aa528ad85359114a2b656a3215a7794617e47c6446aaaa4a839cb70a6b22675191991ceaf8c286ab3a33a6646855d2b4c89de0ce8738f3644ad14a8c8b70518a50d2568d53bd7959c464b595f1be167645730df5e41bc55d8d39d1306f95a32c32c6913a2946a9b64881550da9552959957c0fa58a322aa54aea0bf5545b8aaa326a8622b4b5)
(br 119
(k 8 13 0x27e2bcaa9912e616b2e64ed853dc3d2b485589515acc95d0ab1e60c32ee7ba8e2bc3cd3f615671550c28af56c285552fc5ac5ad470a154c2853b3dc2945c80954ec972dc2e4489567b8c715b1725cc5cd470911c92856b2bd6721433ec29670b886653b28ec289d92a12e2ac65aa662d671475cc2bd5b214b10cc8b593b614c7867d3b2fd551736441854fcbf322ad8a998b2e6ba8558c2a7625c5dcd385fad62acb9855a8e30a644b4ab6578c759c79)
(br 140
(k 7 11 0xcb98d03c9735d5911676542e6c898d2f2e08224ceae615a12a79456ace14ace8ab871aa6aaaea0528ad67479155215796642546448983cc8f1324287985acf3214b16c451cb59531672a642b322b63622a6ba99138c28e4ed672be13eb59536642e4db15b19f4ecf31e585)
(k 8 15 0xae89715b27626c4b8f227651cab08f8972e6a9861aaa0c354d672c62ee19934ec2ace9d82fc55ace5cd6b3dc554276aa95d3dcb51ab16756c26cdb1772e29d9ce079574b596f073b0a2d2bca8e58c2fc0af44ce76155b69437c37c31a5aae6898664b508b0ccb0a4e93f37d671672d61552d4e35d44fc356adb1e3162ce9d96e2b6a39ce059d99574ba9715cc5d4b8b222ea2eab9b3a13b13b2dd67065ae6a38b3ad6c28614cb05b956b9a3e3323220976c5851e46149d16a14a2765f89d96b2dc4db1e1b16146659d1a56449118f30a6745c591285553dd5f0abad658c574a99710bbaba5c4a10f7142388b59322ba6649155436c8d8aba264fd8b0a3851dc15ac5d45faa6aab0a15744c30a63d131551427b8509b6645475cc2f27187195f2d630a5ccbc96b63d131e6172284db56c0489967b8b88d9ade6d86faea2eac5aa62eaa38dd98b55caf8bbab61ee36d7347cd3))))))
(br 122
(br 182
(br 90
(k 8 15 0x19e34c09f922768bf18ec28c29be34c7088a191594d68da5c43b433c811362c4164b71a61da1e24084eafa2c4711a10da5a43b4698b71c2d682ddc916234c78ae23e45d059c7f19e408df08134c3c5711c256b8a0d09691e4ed0769023923088909b1c22ce4fcd31e462d693e468833c7c8f2036b1ef0ad20da3e41aea39673161da1ae708d3069bf27cb1e3c8f16e46acc7993316316b18c58d11b320553725ad5d417e57cbab165cc999772c615630c8f8cf16e57d67113063ccf30ad597e1ad31e614cf1c22756718f17eb1a7635a3e464cd699e3ac58cd118b0ab63ce14bc2bc6446198519133c68b5610e69865ac60cb63cbc9674bc30c67a2637264432eb1b5a6157551d39)
(br 92
(k 8 13 0xcf0ba36ca386d90a57c0d55d58514717328e6d8dab48438b125e30a7b8a324433c1fc0ba3f8da6d8e118506d2bcd51e451c4e4ba83c9aa2ea7bac60b35d4c591f0912c47babe1865f432c6ab1e58c51d9b0c79aa10a1669c9a237d3b1331de2ea7689991f3cc4ecdf12f2be47c6f9860af244214b10f26ab16b38688d51391be3841e6d39aa16268ace10a2b4a356c970db05d0b391f2346145d2e66a8678db0d511ac28b72b49102eb0a30ab59171862720b26a9da33c0c726c6d1aa2b4db1e437c9c8ba8619734e4db08d3445693a046926688b116e3822049f97308a6d84699e2e21de2764d83c85d24d8f05d5ac6d8b7354852fc3542fcf30795ac35426c4e84095ace9b60d51e57506a9393dc64456d9f6743e4bcaea2b62d21e4850c8b3e6ad9d2ea122b58bb9634e56751c28e36864cba82ead23689d272244db0ad12217e9c8ce8910ad4e4db2ea4097147cd3)
(br 88
(k 7 14 0x6b8d50bf0e10db5a4d130a4286e409763da72ea51d693542ce355690c717e408e2ae2428ba08113435c428ba3546e4c894d61491085117174f11ad32231ec28c2ad60679023cafa3441ae33c35c534cf1e48116934419e37c812459d2341be4083553f0db204912e23c436c792b418633a17eba9b60f097ea99be2ea6b902704352704312eac286a8e117533a249a22349d)
(br 104
(k 8 16 0x2dc5185b8898bf724519ad5a42141e6428d32cc25cb715613b3dca34e42cc3a87087095636d390e11c41472ad39139214ed0591c228e16716667455b1e62dc918f6a43b479b229c91a0ea1b458c3cc6db565a49707515e558a99a63521e6d08518b3356c889795646a9a0752ac19e3695e6a922045d672dc5191a2ac234cf05591a6a9e21a62ce558db13f2fc0db674389750974e4bf1c234c0d521c6da8e55b561b62ee57cab0db38415ea38ab34c771131b61da244f08812fc618ba9a6a98272409565181ee598a317625e6185dced2fd390b192f12e17e558c30359732fc91724d52349d)
(k 8 16 0x63854cab28c36c6783c98e42831cdf0bf09b21ccb27433c910cf2348116961451cf118b026c6d1f26193a31c3e45684eb0a558b384e89136c30a1b67c93a30abaa8e15a9f9a6708d486e4793c41e46108992f2ea3c93a3da34e2e8cfbba2264bc5bd6736e25ed2b72167685e9167326e886bc8f3261ab69c32d9359c6bb222ced49223d20795d5b9044cbf0d73dc6e56769c915a40d3136378698cf51c6d8b58a39a636cc31e4644c2854c9d9470a9b160a6c79476746d0569c91b4b3ad60db1b5931e49d70419633e5f84e86d36c34d1309b17e2ce4b8ba11a33d2f24427e31e8985face4bc710971841b6c78ab0ab62c59c9716333e5f85f8a9b1635d73245c9070aa6ba867cbf1932c6e084ecbf166d5859cba97ea982e64e97e15e4b8a9956488f20b709d2ac4b922449f25c4d5)))))
(br 175
(br 118
(k 8 14 0x2d26655b0ad05599147c9d16a332644a15d44bc56d990c8ade6651f18b4fc13a3ad1f16abab0a05d599354326ba8feb323858506ad2f664d127430a6a9220791226a94212f30acc865971067ae654dad5d40cb274810711963c97e5aaaa0c287c9851b530ad9b26dc9710b530ad082d59730ad89915d41936149d02ad736e4d89915d4b8b9e1965a436cc99765c46c57514219f614ba97e0873162dccb2d53f0e282fd7130a9f9392d42acd50d528407934e6ab0a6b4c893a2e2614ad0b511f2ac5d8ad1dd2757566567)
(br 166
(k 6 10 0x18b0d59b16446ad9d31e0d8a3e6458f142ba83628faeac2ae60d585b8ce9b69fad2c583dad58d58ad6c573644645750f133e6c462c6da7ec2ace32234d5b)
(k 8 17 0x1625542dcaa9c2ba870b2213f3166456717316a3c5710b50e154c6c4765995cd7516956cad0d89b628e34e618a38c36c4254b71c21c2244db34c76436c62d6f0b728e27ec98db59db127423e3c44eaa61e2275735d585044c34e4aaceb4b1631eb98cc8915542441a6c58df2b6b49720d3244b48cc8b3b9e1a6cf8d896933e7b8b3a7e6ab0a2d22445a45a43327b96e3325f991244d52841425984b8d32e4559c21732dcaa83c4f708566585062c852eeb38d6ab6b49a218b5a45a55b1673324fd850b2b32b996227e34c67c3c432db134d8509f9d95cc0f26ab0acc8cf89f913664d691f069b161c13553f1c327ec2aceb495a0d36b5750b91622ce7085acd5ace2cea99aa0db2d647c59d970db56d992ea1732ce1865891a2b45c834d5b38459c59d4723ee0b62c28ccb221ad36c68450811ab9b0a1672e6ccb825d4591c1322368469a26a85b8d1385552759d)))
(br 119
(k 8 18 0xa688506791a0f2a69621723446a857b4e196be93f31e5dc2b428c688cf62c4cc3b58b18ecc8be84b9da17e25d330b70d52fc354ab0bf156678be833cbf12e2aca332d8b6ad2f03c43446a95e558d597d15a69ae6a38244cb1ab2ac768204a39961966995aa981aa344d5b0a5c48d0e1185332122469aa5094d06597e244354658f2040b7a5fb325681332b59d29a6a8cf3c43562bd472ac33c708689e2be830ad5a8e69ad62d60f763cd9ad20bf2444b867976c28664b89853545d95a15a2e42b4bb3b433c33cf15f53b59c042b3a469a20f22ee1ee25ebb848acec296f0ceb0ab9971234d555425c67c116cfa7630a35476a7e5f8509772fa28e5e57317d1e64b8d364428c2dc9706a8f20df4ec8b0f32d69f83cafa5f85f93f28e5782b4354af51cd359d5b)
(br 112
(br 90
(k 7 13 0x2e6c2a8e30a9dace332614142cc9ad30ab38cc9671476157516909db0a4bc7102a6c2ace3c8c283691e38836b5aba9860b7554b398e7682cec28147147276c2b624a8d159d7d1c44bc9d9552f29c8cc8d137a16b2a661b0a167615ad5d49d12f0be92a2b657ace3165ad75059d7d0beace5c92a61854dad34cad)
(br 85
(k 8 14 0x15518f0c7ae631ebc9771855bc5dc6cc31d7363d7547d5309d0c7a9a6b56f18b5952f17509d4bd6b16b2fa9d8b59730ba985675530ed1a2aa84eafaa38615b30ed5dc6198b0d995a3b5750950bb8b49b16159d32246815ec2aea768688deb0a6440da2d6c29aa0a11a2c291ace93a0d12744aafaa38c785dc5f5470cb63caf6ac1bebb8344df63c2bc6fafac585f47046888d2bd990af5d42bd795ad330db16e31c51c5b96b2bc2d6689ad14730c9d15a978c29bd13a06d37c3449d186ce85189d3b42757d4ed67)
(br 105
(k 7 12 0xdb05baea1422e64e9b6a982dcdb18b5f5670c31b61b65bab606c4578e2b38b3aea4e859c3b867d6b6acad8b396b17d30aad9721be30d532741722b6578b5966b38b3afa2fac891acea8e09130a8f82d2a995b47c274a385a54724567254ad14d09517321454c9d2dc1ad244952b53f)
(k 8 16 0x63cb18c78b70b725e6dace31ead8c28a38598b1172c7ace15b51c65ae646862d6932212221579085172c29753b410a2ce9799636cad00b25898632c8d5f458c356b1aea5e451c2e6978db1ab5d4d1554614bc97d56c63c2cc4a9862bc6b830ace89dafa5885d4b130c579a21a26d86d98e13b30cad8c71b65b810e579a22dccb1751a231c65972b393a18606f2c419ea395e42851caf2440db59d310cc8a392f725672a6ce955322332bc85dd3b0ceaceb98638b7986a9897ad633aadb0a4e8644791852ea9c86157924459d695341670daba95e28c1e4db1662dc1b42ce369995d4c33b42bc368a31aa1226d89c986568cc8490b3899b326457529a3c9695f4a1))))
(br 105
(br 166
(k 6 11 0x1a2ab8b489154c16e3e4644f33453f14206d8b71855ad3f59ca995b036cc79790796146d2645081b6c898f5cc2b6d8b0a30aba92a1536149147cd5)
(k 8 16 0x51c63d730356d8ae6a385aab654d850a9aaa2a668aea30a0d89b6c28f3186645672e41b459c8513f3cc618b2867ccf1863ccb58c2aee64567051c6793f59d855cc0c2b5632d4759c44c3e467b2eadad25c8b58a393f316b48b49555dc27e47cc7ae61be4fd6b14756c28eb3aa6c29aa1aa1aa113354326382d5b62b3a8e0d569451dab56c1aa4fd9954d850ad9aa199355535e40f91e4154893557515b1b908d6c49cace5e4ba9724eb3a18631656d1f03dcc31b65d49d0af25413ab385d11319b2d665d670f31f24e9322aaba96a0f25ca8ebe836d8b0665852d2ce9ad2ea17130a6a9ad36d532b60379aa30c678811856b4186c28b98b995b354b5b3a5d4952e2b38b396918535acb97136d471651b33cc51cb585db6628e6dace17e2b64a8d98db09551d673541aa4a84888110a6d96e9f82d21b63566ab0ab397151c59d5b44c0cc9e633d571b68f8e0867a262d22d4951b63c5475f4ad))
(k 8 15 0x17515b0c28f11672ca554ad95e30a4b9aa1e258823e459e23dcd16748d0b917909728e554adb0a0c2ba9aa172d6825c5d4a12c57d0b1167061aa65897e2e62fa5f96a6b93a0b49f26b44fd8518e12e6a9220c75d4b891230a2b6614cb18e36c9d02fcc32e610a4b8913546d9421b136c48972059cab2bc91344ed0b1078afa5ac25c899912fa10a5f4bf56c8d16f2c65acbc89895b1b6be93a0cb2d425e65aaa142ad89c9a22f25a4b18a389d112aa9aa76b4a13a33c638cb09136cad))))))
(br 106
(br 182
(br 120
(br 184
(k 6 12 0x795946888516a08d1365a8b295a4483a4598bf06d5943e8ad19326c791a22c63a4c689f97e3dc6f4eaace4494a3261744ed6502bcef1f434c6d214b1)
(k 8 16 0x5dc1e474ad651c57c5694744c2d49b035237b1e2a645849b264d9472c43dc30ce90619d2c585697e64c2fccd87bb1e634c98e20ad62c1e47b96363c1e59359c3dc610ad07d1363c9625282a6ba8b58da3888d0e90de8f2cf870474ab657ca9a260e2036b7ae08d3b723cace372ba94a0b38d7136468295671b5b924438251d132ce5a426db906d134b10528916e42cedc8da56b0a0c79363681b5a906d6e49116735235c8d1b90748d595b69d8509b64c6d2ea52baa18559c684f896a2b46a42a6c795f2ce2bda116b169174bf0a99c56a4e08c7ba2684ad6755d0a50c2a7e27e0ab22c9116a294871471794ecaf179352b1ace17e1531fcb515aba8294b509116a30d3b176234244b713b2bcf7062caf2f2b388d28e15e2b446b1e0b751d630b70b53dd5f0528b554d7544cd1))
(br 72
(br 124
(k 8 15 0x7b47913a0bf2d2e28d7bda2e82dc26cb5174d58ed795a102e9aeea9d112f0c996b5546bb1a37635e4789b15335c35d8d63c5a4a98a991a2a6c6b1675425ec598d08f3167558f695c902eb1ebc9650d76a431e978b38af85784d96ab1a5e5acadb3e2ce1791ae59da758c58cb394d62c5355325c62cc298d22e14a5ad3b30c5e454cb19ee36c67caf856d7916e2358f2fc44daf2aa8d8c687d1535546bae6dc8d298b08db1ed085cd2f0b94fc44d53057d1b175a1634226a993f25e59ccf9475e40b754c68c9f95357d8d13f22636c4fca997e19e97b1611b3dc5cd2f28ebb846c7b8cf0af2fc8d1c234c276af9360d331c26c3e96e31a5faa6c7b9207b9563e8e487d1a6c784d87d36c2bc69a8e15e1567b96e0c797e2ec5c92625e5b81f4af51c8d09b05c93632c638b725c27c2e49b2fc5d5a59d)
(br 104
(k 8 14 0xd593f2a6076bc21b656b7af289fb4a17e3c2ceb1a1c71672263d2ceb16614f2882d08c68bcace18d63d9d6a416731e51ccf35617ea98b91b446c579da3aa37aa993a0b216a2752f0df44c0b259cb50972e4f70378b22a64ec1651b24c5b8412fc8d6447a4d08ad5a418f54c9d0ab2343164698f6942744686d6342347b85b92e1262363dc8d2d425cbb0c59673b46346d2bc851ed11b54cd585a8af0da42b221862fc5582fc593560f65585f8558f6a993a11a3dcbb07d2dc1b4ad0678da17318ec7ad25dcaf67458cd59730f7059234322b3b5633ab4b1e2ce3dd77755c9)
(k 8 15 0x1532ce08f2ce5c90a6ac57c5bc755ab326685671a11936f464c26da775456ca997e8f88d82c91a0b24e9aec88468cf744d483dd8d0c8846cd76ed8d11b76c2b6d3baa11b35dc31a76f5530adb4e2a635cc5b1a5c83dda72ce1e56bd6b0f72cea6b5637644c97b4adc8ea856ccd8d7a8edeb4e1bb0eab1e66cdbaced392f6e4c9ad235217613a5b85c9a6dd8b598d33ae484e9962d615368442b163922158d16964c26c5684d9a331a718df6751308fb4e1ce16e266c7b3e6859d09fb3eb58ce96b36cbf1a71331a731eb48c79e95dc5ac62d7734e0d35a44eccf63dc96745ac6749996b2c6c78714785bd392ce9ab13f6ec715a762c715936846f58559d5d)))
(br 60
(br 124
(br 180
(k 5 9 0xb38578c324cbf1470af2fc8f0ab32c25ec59362ce59862da11736e47d)
(k 8 13 0x31cddb1e62c44d93059a8e57c7042cdab15326d8f1c164c2dc2fc5986a30a3b84d8d70c5b72684bf54dbb2741ae4e8c78a39365dcf72347042ccd091a2752f0d793a06baa64e817e4e8ab16ea9b1edcaea1c164c2cd8515f1962cd8b18f15323cf70f72fc62cc98c5ac65cd2f08f2aaba834c61b7225e6a47d3a4b50af2ea16b28ed29752e65a84d85db5615e1260b25db3a4682ec9b2e659c971ab31c1364baa61ee4bc598d59d27042bc529a9372b38269b95d4b563c5dc638559361965d857c9b25c186b39a92e6694b564c2761965db5634a4695315325c54c4ec67d2f0fad28ad92f2a6d096a0b211a3e8469ab2ed9d62c09b54d7506b9472a6cbaee1b61535d4235a5163684bb97e0e7b3ae09ae1b958c9b62c62cb38d28b71a526cd49d20b735c29436cd70a53dcbf0b717e1bc31c7d26c6e4b554c4ecb30bf1ee35c4d91a0cf97ece8ce96626c675d57058f275c9))
(br 174
(k 8 14 0xd3b1639239e89b1e1a72d6c79ee382214e90768e363c31ea98579775accd9ee2eeb38718b5a26c5b4207d215a90850d2ad68999f1d259d850cb8d4b1e8996764c694694cfad641a6859d1a50d3b3a2be54dc509d99d3a56b1b6e485f8af19d2a673b42c587089b0d3906b42e4b561a144c6a5bd0d096eceaa6c787491364c34e66c51d131b6e08705a73dd852741c1614c784db52dd8850579de3dda108f9a631e1c24686d2bc6d8369d21cf2cec79eece89f94767cb90899ce18f3bc73ace2ee63ce90d336cad)
(br 184
(k 7 11 0x44dab11325ec98b599318b58dbd1ab6142c657d130dd8da7b8cb8b1b1e31e31eb5963234c9a5ed2834a528b9b3e356b38de85289d92f2d5a558d8f0e71d21d23682c67496a5dc29414a74b5633c46abed2b2662c1a6368369363b426c1765b8ef1643a4718da5283dc1a8da0b31b44d2c463cc59a51ed6acdd87bac61c6c991a28e36cad645c9)
(br 224
(k 8 16 0xa3b4e34e73859cb53b438434cb309b3260d4b484d9c25a85f8c7166528ad95f1cf51c3dc54cad9473a5bb27413644c9d11325e2ceb496a76826ce30d715323cf70b54bc69cc9ad24686219b0b995b69d4707bb5664d6b1bd1ee6db0a2be5dd9d0dd96b1b64bdb91b364cb299f5e444c4fdc51b34bc274c2ace2ce54c7245fb663bca51a51a572434d9f0af3bd6b058976162b28d336d8b0dc9776ac7559f0eab72595a90cfa9a1bf67d6b69418b59499b3ece87182fc5d8af172dd9d21366ecdb163147276dd9ee2de2deb187191a97bf20ef6ac6ada91a95bcce96359c05aa5e738979c636c2c65a9ee4d8698b318e2d4e102c9621363e95e0d316a738ef2b44bcb38ce8ceace4bd471b65cad23aa07795e1f45983e93658867c9b2b46f593674674718ef1ee5285f83793a17e468458d399d62c8f8b32c4156588fad2873e0d2d5c963c326d9867d9d5dcd384d82fd9f1362b59d63c63dd56446d)
(k 7 12 0xa9aea3dcdbbca6a4e69bd074b765d4376a99752d613634e748f711a3b54d6adb90e90e927497854cd58ba275a11a9294e88528ba9ab17423c5989b2a62a67493adc87785d2e44503a5bb25ec796b34e0d5b1eba87b9b64bdb93a23686e58f19b0d58d5acedcb1eba9931671af0ad59db91e91136e58f19b51da718b69569)))))
(br 90
(br 180
(k 7 13 0x25ec788db160b91755d1a22ee0e21c563c4bd8b2c668b92d285c92f07089b1a65c9f234579037a5cb722f2f68dcbca2f2e29c93e44cca999b1b93e5a15d4172d38dd99b4bc62c28e25ecdbd2dd8f88cdc0212f2e5e969dbd34a34e4bc69d671532be63d756e58516725e1a24bc3e567724724e2aeac9826d8f31664c31e26c5d1c151d851a228e1c63dcd11f4b1)
(k 8 18 0x51c25c6f1c20fa5b88518d2345287b8d59d2097156a98a50ee234d102fc9d34414ac996b3162d6c68dae0829553136b88e20c6b821ae7b9c20bf0ee498ab0498ee2fca50a51eea983ddab14a54c9d02fcc69ee528e10f735c8d3440c9b82369711c43e85ad8d1a5574b890a748b210a0a52fc08b165c126c6d0750771b43e83687d54cd12c41d2e09a915368457410a7496703a44bc7b936368b2e09c25c47c82bc16e49a264bc7b8fa2b44646d1532322bc9d07bb1a644e104995e429a2e48d284d8ddabac69752242246ec9b1a20d30b39a2708c997126c6d724b118d352b289205c98d1741c2bc8b195f0853845bb1a74b8230a5740feba9f20af226595a90b715f17554d856e430c97864d6b1854bc615471fc2743e5b92ca5bb8274bf20b5ac6708578b5ac646ce92ea15ed4842b22e482e4f75c461))
(br 78
(br 48
(k 7 12 0x3841d25d5b905b9d2e48e13e444c5b81c46f30c0716e5753525e42ea38b1a5f87483a470b1a1c2ceb92aeaa6031635d8d2fcce8b3724f93224687c870b920b33845744b96e1c255831aae9ae5f9d21d22b591704037a265b9d24bc0e22dd535d585)
(k 8 15 0xc695d0d7055b1a748b318b2a663c236a9b1a23662d752fc2eac58558bf12e748d3ace0bf3a4b39eed59f21861ae4643b48d2fc5784692f2cc0d70379aea98fe5f86b9ce0fe0c71fd532ac1ee6181b4a518635cbf2341563f95e2c870465cc78d731a468ba8ba9aea997e3560d72fd5305997e468739568992f1c4d10d582ace9634f91ab5d4e082bcf72ea4bcd13841a62c8a385fac64d87d0ab08d8fe1ac3197e25c36c6454739c6ac2ad53384d12c433ad08c78b10b131ece80ad2c59d31a369c2e08ba8f71c268845c3858f34431e689917541eed08d29c27c8c88e104f8e13a41ee708ce97e6881c29f870a762d6a38a39363696225b821f21c2e0856c9d8ad2c4684d16440dab58f90f76858d1dc32c1a2618498c696b1c4d709326cbf15a0e91ee3896e06d38451c9b1ae58aa6e4809f2fc6b91318d3dcf91c47048923449))
(k 7 10 0x689130d12bc6d2c5e114a17e0f75c4ab05d2e24b8ba85d6141b42eaba5c81a2093166688923686987d15eb89620d1704588610d11642fc30ae252b920c79c2448b306d8ba27e36cb3aba4bcba97218f01ace125c6d0fa5888d3440bf166368af2c41b95d45f8ba4bc1362e9b62c4b961569))))))
(br 170
(br 118
(k 8 18 0x32c1364485e44bd9930c790c35d48d8ba98d58c634ba87929426c872d42840b1996b3b82234792bc224f1173173734ba8b5b1a18625c8d8e0a8ec28890cc8b5b9250aba4e85ad992ce57431a9791b614274db2445bcc298d6441335ac9d95b1ab5dc8d9476145bcbbaba2ee5bcb5b1e2d6b8b4a1750bf614332b9b7217328428599634142c69852ea0f2c88658234cb2ea508c6b22cc9864e86357315362c2fc598cb0f918d574a121c574275851851b15d4e08e23622dc694a15c43225742dd8d2841c4796643324491a6196a31e1a12855d04bccb62c2d45d8c311ab9b3264468859cb9b322268db0a4887c86588999f46cc8b0a1e2688362c28e21e268aea3220f28d9755c45d42343798d2445d59113a1fd6e4614b399125e5d46f1e44bcc7664a51752e2274d88b895d224236c285aae258c63d751e42a6ba83cae2cc8c29e22de48936af868432c2cee08a3ae6578979751364b94a1732bc911e4ef)
(br 174
(br 80
(k 8 15 0x684c287bb325b86997e23e598ba1772dcaf19d326342c78c786dae6cc870b0a6386998d07926c7081a6899662dc5f88d66407d2ddc90f25790a0bf37c3dc4695e2482dcc71de05bad651cc79de578c215e31c1de2e97e2ee5cc2358d7242bec6a2616e34cd29b64886356b18f2e61a63856b04d8ba5b9ee16e34cbf0c78e0ad6cc9950d3685671d25a86986997e44c68454cb196e51c2dc1865ccb765c30cd35ac2d6ccb1e7b85ccb716f26cdb05f96a738c69d21672e6cc8e93849d)
(k 8 15 0x59b426540ccb0a708f233631ecc85ad85684c68e25a8c68b5051c712e25a9361de578da1662dc342af96a3e834cb516e448e48598664d8b0a1ded095e1a609b3dda50b79361a6578af9aec28c2967384b51e48d199195614c69a134a1a544c5dd67234911770e963c59c79ad61121ee5dc796841d244b2a0f716b59d853849d0c432e704b999b59c0d8b165cdcf59cd2b1e11323eb986db1a63c5cd8b57c0af2dc1e4ef1a627651c5b9c2b382a6c78b98952dc7908d0ab34251c9d2242dcf13dc06f3849d28e724e95dc15ebb84687493ad28d298e22617751caf34c1ee3c8b392277812289b1aaf8698910e0ace4e8e93856b67426454c5acc7a264487496722618551ca99363c85f92205acb18f2344af16326cf71ce5b85b8910b19ee3a45c4db26d9719f0df0df2d45d8b744c32c4d9b617e27658c9b3dc31a4d9d2af81ee5792a16e2fc913bc3a45781a24e9c12bc5aace13a3dcb738485))
(br 198
(k 8 15 0x19509795e2be89b1e31e15e89b6611357cc784a87849116acc8d9b920e11dec7b829787baa652ae60af176c7870b0a12254c276dd8b9b62c28448da7b85b9a22541ac4ecc32e61227797ebb82d4e11de1be2144bc912fc2bc1f232c32cbf65c57d851a24886995f32e39257d732d4f70c292289ad605a9c29785ad2f3dd6f0ebb1e54c0d59c2978af8b59c274b727441732dc46c46dd757ce91ab2a625c6186cdab23e54d73385b107baee5acb9850953322af836d5334c254e12458504497e63cc28a105b8db6c45092a385c10a9b92322489191c2688b186ad5f15f15f385535d463ccb8ab9a61eeaf8c784a98667c979c2b5815344cf757c99857cb74bd736649d1730c7ad654c5cd773dc3dd6f0bc97344c44c954645ac664b5a5e0b706b96acbad62e64e9633dc10ab983b93a6d8898f754c67cb9b1eaf83c454c6656b0b5a762bd8f244f73bc2be464a116a13a214d15d47d)
(k 8 15 0x1671be6ec97b723cc17421cc78b31e42362ec698856e459cf35ac32c37830db91deb595f16b35c916143446c4d58d88f367d85043abe1d159c7b8dca5eb58cb82bdbb51c3dd1f0bb4bd8f6641e44bcaf2cd7318f3221222b64ecaf079166d5ace0e316657a5e0bf0af2547911228435669585244689eebb870573015e469eec78b59ab18f4bc32db333e3dce111912f2341c2c7ae62e6a987097357d8b6642a6c8863ca395f16e38591705770dc8a99bf1b95accb8afb5670b32ba8d58a98950410b3254e1070ad65cc5d55302cd67384d0b561c2e08db16b2ce5ccaf9ee3c8de8792642e64eca9859a8e709d2d88e080e16e4c359d5315f5cc6ac745971734bc3cd475ad996149d))))
(br 173
(br 174
(k 8 14 0xed2d631eb7868c36cc75cc63d6f65c5accb99f1d232e898e788559d85163163386b385a8790af1364e9a519558ce95dc67cb58c5ace5a462d6f0ca9d244c47cdb5cc0c359da10e92dc13ab3a8e1862e4db14744d8516b16e36c36c898e961447d6f2eed28ce98b0db67c62d1317730a2bc61ace16e2bc6c4b916f30ce965cd306c5d75dce7818f51dcf6c41a76c4c78f2de8c7ba2665850b5b3a0d369c51d6b336c2832c57a8ebb8b5977147614b77042d666c1365b859d47061274b51722b5b11b16958516f3926c5950638ad6c42ee5b8308c76c49d674e938463c68c79b165dc63c68d6b1e65bc0e72d651caf214342579e631d850af1a670d7759c2545cc2b45097334abbb3a16e2b4704a16142bcb93a4ef)
(br 166
(k 7 13 0x1a911b62c31eceaee0916940af5dc528db6745cc19d5ddc934a3c8c785b9a50c230d772749570468b220594ad7048c8e11b47caf209508d9732549d1e2e08d1654384d28b3ade18617726c8983c9868c8c8967385ab04d8e11861866d82dce12451f2266985f99f46d85)
(br 118
(k 7 15 0x63c1b6e6b16316316b59770db284284c5b2e47c67c6189718e51d670af0592d44b8c734a74830d671b644c1fd69c244704871865aace23ec8b323a433e2e5671d29f91b57c336bb8afad24d80c2579d264414242891069d8f2bc9718eb39dec289d9472ee0af2ce2fc79079664774913bd79)
(k 8 16 0x6e4244e119f3bd851c15a4c8831ecfb82464c8af22ca3c4d108d1a63c42bc46d6b31e0791e25696e1671be569a6bb83e4b71132ce6f9a505b8d32b41a65f8b767c67cb10d11c566469acec78699b6b48bb8664b747c5ad3f22636cb48cc8d10af34cb48ef1c20f144c8d63c4eae61e23a41be488f1044d8f1e5c134c28e2d2c78df0552456719f3a4ef0cb33e17221c6e4911beb486fb3227e78abe33e32c39c67d7719f09139d5f0bf15a7496e26c67c1dcaf07930c51d1334c34cd58cfaeed293a1472741845686d3a428ecc873c665bd54cca858879332e08e0b564e96959ce109db1e15e1de3845f9220af3845f9be16e2445f9a616e2fc9d0e11722b45b8708e334c5f8369de3c8f159c34e385672541732dcf114734d1323585067cef244698c29e21ab6941cf385ab6649d5e59d))))
(br 179
(br 166
(k 7 14 0xc885d59b33ec289fb1630ab58618d099162dab0654cd9b6684b598661462cb595e186af9a62ea18b6743e57934c15a1864a8ceabee08d16441228f93f2261753c4d8abec2b6619662cb5855aa677829457b3a2b47c84e9a213a64495061aa61ce2d6588db4fd8504a9e66142d69f9de36c1aec29f23ca321c165463c47cb4b16ce8cd99d5e462c62c3564a956e08559a232d9119d5ac12f6cdb105bb62a982a6e9b6662dab3361ab6c56b614e1)
(br 118
(k 8 16 0x15e1227c8789a21b162cc9861ad62d6db8bb857ad6a384bb4ec284ed850d130a5ddbd6446448f88530ab882bc852eeb4833d850214af6146ac9d77456aea16b614bbaba2a615eb58db31c574d48528b90910c595373db127415a3626e4a51e46e4509a715a32c910910b528e234275a71e4c3665850ad1b14fcccae214a13a618b95d4c8abe0b49752f23e8ad3225783cc558d58a38a117ed3ad61220f26ada73229d81e54732caf6142d61566594a0f2488af31cef)
(br 174
(k 8 13 0x714142b59c5274274db15f3161475dcef1f40f2bb8c5b8a594ad0cdae628e62c9daeeca851d6b09d2c62b58b68447c5cc594ad34c63cb984cd8b5acef17357da915f1a7336cb836dc10df085384cb95f7ec57dcf024d333bcf31a747d8b0fdb16316af9cf63c39e62c43d6b1476ad3318f4ec67cd30af1be51cef18b196196a38d08eba66b599b04e8af784cda76cb85babebbb3a37664cb58b585ddc151c63d3b38451c51d6b34c73cb593f2e61727058b23e177664d8a76af82bdab0af4fc1e6578b59869989fae60f34cd8b17731e3cd3b3bd85)
(br 78
(k 8 17 0x48b0a3441a20b31227c99f385e11ab0cb98f704a39a10b59476cc1d71fd5cce151d77342d5b62c28b58688b30f23e4e10e12dc4ecb587c8e10bf5ad530f96ad19034c8ca8eb5832d475cc38461a7662c6fcb5843d6b65c5ac6597351c162a393b57dc11bf0c365c3aeb5a8e4681c2b9a8e34e34c70b6638623270ddd32e7056b6ac384254c311f1b6699970d318632d4716e57d5361599051d8534c35635632d53614c59c2ca88c8689c2c8832d530f9044986cc86595e154d30c791651c30c6b8e494234ca9ad60c351c6653304a986a998f1b362c51ccb92f2beb59561335ac3626aca9b0a225471851a225ca532ce1035c7b9a73e46598577406f2ac950ab3e4e10449f23dc62c659c2cc96e3365ac5ad333166ac2b4618bf0d717e7c8c585fad62acd154d195d59d)
(br 206
(k 8 14 0x3226881e478b1663c166d5aeee0815e2cc6fa764bd6b31e0af4bc9fae6cc8cb8a399b63cd98778d30f91a2428788d310a5b8598a115e378778d368c2ccf362c63c2acdf1762664eca389d9de5786f94734d775a46c4664e10f707bb32af85c85d34c2acaf9be15e778579c24880b21bc5d24451cf35a42ac186558cb17e2dc4fcb334c63c5992e1ee51c34c7085c9c64388c8d32cc254ef2bc3dc6855f2ec790c793f57c30cd30793bcf161418b595c10b294a2bd8f1690c315ee09660de3bc7991a2a665c77861869abe14734d851853bdc1232368708899a60af18e0ba698aa2345b8665a727eaf8579c2c28665651853846ec51c579c2b492a11a1c65b8579de06b0da579c2689221ab7046ac9f9692f25d44ecaf3bc14a2bcef6141162489109115e4a96e22630cd33c4ad)
(k 6 15 0x44cd33c427662c1c41131c4791e22458534db3044d471b669b2e316e082d2dcb0a709191b4cc86a4910913bc709190da2d4d1))))))
(br 143
(k 8 14 0x5bc38462cd355c2dc9f947614644ba98b036ced1753a51b64d5f0ad0ed66462cdb2de1c2688344e1232ba8635970e92b57117115d2be5c4db030cd35bcaf9d22be16e0db34c5bb76b78afaba7b846c65865986af86f83c8e957c789362be5b82ac49832db1294618658c318b254b7274186d9a8e16a569c21a2362a68f346575615531713220c354d5d25e51c36d6506d98651cd303457554c3622aec892a2a6cea9a29ab2999048b3a568e099906394a4a82ac68a9a5bb1a3160ab31c43855aee35c6198b54d8538406baa62b57518f0c8aa65ba9a708db464534634c295d0c6b92b89913a42ed2f0d995630c35ce95d40bb534c68a68a12aca50bb1ab18f2e4ab1865b9ee17235c2949d14d1ee619b60f7294ba9e217e13a6d8ba89d30ced57d73)
(k 8 16 0x595970cb9daa3869d471a6b18c794d55c63c31e2f2a9b3a0af4bcb58d32a655d8d09996eaeb2e3321536c4ccaea1cf346ccaba29ac886b9b128e3a5850d192a1ae2855d0ad6642147b87b85d8d3214950b73fa5a85095a1a678b821c10f754c9d7345c4e0b2217610ad88f11a90f1704d89b962c6bb0ac685588d16e31e664c28559767b86d8b70ad51c33ca3b1e698698b71962ec51c610b754c1ae7b8a12349d0b72ea34cf16755f5cc5d44687058515f0d130a589911531ce89b3a4e836863cd1674ad0aba26226c283729fb0a63cca9c95d434457d8512ac889f9b6a68276322332baaa61132eaa9ae62265d56b2759d05ba7e13b68cc983099924d572e62c6b7844cb508997555c9d5ad8d0d109d1841535d5851e54d5e519))))))
(br 112
(br 109
(k 8 16 0x9d091194c31990cf1464889d2b41be368438318690de6795a0861475cc850ba274b72a418559ca90a91e4b90a10a114e26c3284e8da244c300d4c3274529521522be4bcb394a638614ae8a12744880865489d59cd12b49702a4853442a42ea5093a26cc31390793624e49d09d0ba548275672daba9721a25742ce4182a8de284a90cf214ad17510a152b18574c29724e81e49b294c743c14217408747d672a62a65088a4e8a98a1244136a998e122688b906d00dcb6a5caeab39791b45086a54830a8f9225685cc2a57554c6155f0a99392a56d0548b2b58ba8cb5541525c8ba86d0f22443449d47c9dace09b112c79972ce57cc729459c5b46144fd672842a6c294a2da30a8f93a6588f96e23e59cc7214ab)
(br 151
(k 8 14 0x4d842859ca330cd114a186548b582a58b5b47195a0a913a61972152344b716b16362c59d790a9554cf15516d5acb398e1660672a4ad0c590a1ec5d56b276578c281d4792bc1b4a31852742743a94d09d2b4a930c1e4549721696144289d0b38850f25d4af08d27451b326594216d57c30c9dace14730d6305b85498645ae62c62c67598e15558c51d6d18b18b69c6ccc5b1e1756acc5ac631665d9b59c59cc2abe0c72944888515a30a1464894218b2bcd118b1a23326ad851672aa30a5c90e2849d5cccb25c1675d46d5791b462cb18bca762ceb5850aaa2aa6385ad8d2e62c850986cc8ba8b69860c35b40f667ace568c72aa5489d95f0afb1667831667916b98b398d175382634cf5ac59cc7614b5)
(br 116
(k 7 14 0x6143a82ea4ec57d1b1d43c8ad942142a9b0a16b614a995f15f2cc4c45f55b26c2a68f9672846d08d83cb62c296d574b515a2ba15d6d46b56d2d40ba91b47d5f2d41e4275b154d8531c1852d46d15d0b5614558f225c1e44e83692e079614b531cb9)
(br 81
(k 7 12 0x2ea1a21a23aabcaeaa98b7a622a65d57316f0a915abc830ca962c33ca68c290a508d156c5d4142618c72a42724e9a2aa8619530cf62c2bc568cd89730c5bab628e1422b4c32ac33c2a46795a2cd3b0ab2e430ca3851c6f10ac299621e2acc7031c9d054b0a368912ac4284291a0ce4fc9734567)
(k 8 16 0x142a3811485185294ab17212e18b18cab27438c1ecb90a532c3bcab31c2bc13b2aca915e5c85753b1725a8bc838a761852d457aea15ea694267830aa683893b714a10a132c5d411e9cac65c98609716a59832d5f47cc585ad3f2aebc8af96d1ad0ad664c30ab0ab57c62d6d3441a29f88fa8ec2ae614730a4e85095233c28e6796a0ccb564e9a2aa82cca919b2d6578458b59665a82ea50b36126c58ad47c12250819e459392cc4797515a5a85093a024ab6568b315b28422d8b0a15ac234ab2a4c30a908b1392ac2a4ad30cb90c318b2b64b8cd8a397756cb595e0af1b4234912ac11a6180d4c32ac9d3440ca164af0a395e29ab493f2442149d14d1e416451ca51720ca688429be0c23449d2ac08fb3621469d5b2bc2149d51c1a24e9e611f2755f25ccb59c87)))))
(br 119
(k 8 17 0x2f23225f5672ea025d672f29c996272638c78d6ada644b998b167614615795d426646cad926748f25c8a990a18e21c5192f0ba488749420cf0bb2fc639021421263325097e42830cc73a410a37c2fcc7204aeada25e4882ac1023c92f2eccf08537c0811472aca31e42ba508972445dc5f8972bccb12f31d672b45b418eb3b321ce1ce518bf2bc0af59cb910a3689c88507390a2d2bb8bc86595a15e4286658f2f29c946b38c5a5e489a217e2b49c8c8a9a2a60d12fd3f28eba8ba96b18b4fd2f0b59530d14cd751b12725d4b597e3165ccb5a5eaa8295990df22c5793f0cc8bba8e46d9128c2fd9f56c14d62c14a4282fd992b42fc55a729d8c5aea2b65ac61a8e6782fcc31162e4ba89da7e0bf2acaf37c2dc25cb917628c39cba88d30c146458a6a7e5585589c88b2e4bf177172579a215656cc759ca9)
(br 175
(br 179
(k 8 15 0xc5869cdc9ad0cb6a593614186b6b2204ba8eb9833c618e32ee372d9b2619e2ec44c3f996e1b362e62e451c8718f32e68c5cdcf32689828e6f95234665ccd93a619b630a1936e5475ad7518f0e0b0a4e93b67c55468985032cb524410e679421a24ea261663444e4912a42dc16a658db19e379a303f8b732c6790a322244c2a765685c4d107935a0cb5cc47d8b714b527213a13a6faea045aba204b51762e6614d6975274639b918b32230afe9525698613a19e18ee28f24e45694acc82d4688db5b4c8977054ada5c45b432cb51162722b4a921c2daae93a64413a43aea2765997213b32662dc53221522765dd716d4535751a70d12e2d49a109dbaac89755b42e6aa9b515acc94a1712ee1b179cae96d62c7118b2d223eb688fae2176bb90e16e2a45c4b6966c889c8aaae6332bb93a16b2cd7518b534c36ac1751126d8d108732cb90cfada15a53474b0a1965b5752953f)
(br 170
(k 8 14 0x6189c8c281c4cf67d3b0b6a72c88618bf1d626c17130c664a51c428ec796e26ccb5d45cc35ab998d6646ac6784db5aba85cd756152f0b98c6b322e6c283798d33c710cb18535a31acc99ebaa260c28e2284c305c51b2a6639362fce92d42743922e6cc93aba85d4c79992944ea723164e4913442b6362678d89ab3325f82e6cc98533d2f1c430a618a99b609b1c66d98e0c694ae99a214a2267199e0872d45289b19730d990c9ae266454ce36457509d97e2ee5cd2f1752e654cdb4e4a9)
(br 173
(k 7 13 0x19f0df34ac5ad25ccbb8c58c78c5830dab47c47c12ed5b16d397e15ac9b5a38262c15223e5fa72535ab236c8846d8b44c34ae09ad3a56d113664332362664db33ee7823d9944c6b433e549b69f82e5cf3a423c31ce946d85)
(br 143
(k 7 10 0xdb62c36d9118b32233c4e4c99b618e2d4e96ac16a30ce946c2d4ea86d952ba874866d7536cc58c5b3219636c30ce946d8502ea6190e6885c8ab1d65f830c8b3162accf0639562b42dc9d14217e2dc30ca11852b4a936d73)
(k 8 16 0x11b634634a6b2209746d850ad0ad2159908509d63432d750cf316cc8fa2e217e32c11b2d4ad15267b3253432c67aea382163704c6a9ac89420db2ece9028ec7a726d89d91b6444fd2f04e9632b4a6a262c64fc2fc2a4b95d458ce0868a7e97864ccba3616abaa2659858c9fb5a67c28e6accb18f33c5faea1d631c5f8c332e18e5d85d99618e718b58c6ac667a5e28e0bb2b44e8679521961c52cccf2d51b14d14d3442d4cf14d2ed6302d4cf614c79535d5136bc2366885999e16e6d8c98cb0b48b49b92d4c6a362d2b1a26236725912b467d4d1cf27e39e4fdc513f534bf065a7e1694fdc50d695ab1a5e31e12ed68694c9864dab6b53b36c58d2f4e58b0224b5176294c309793b13b37c9d16a5f82d46ad5315309f6ac56a364d98e12f31c1363a8792d437230991274b93a56d)))))
(br 182
(br 84
(br 156
(k 7 13 0x69dad0bf58cb9868aee2b65cc5e56351c15b2c69d97e31c2765f99e1475ccb1aea2e658d2f05f8cf8bf47d5b06ac739a556cb951c47d7336d8f0b9036ca397756cb9276de84cca39a22ec36cbf13b28e67b56316ba85f42fd8f4ec2e54758c6f432297ac635a1bec8b161b6d58a39335d4c30e733618637c43ccf21c38c5c8f231c10a68858d3b37cbf2bd67)
(br 166
(k 7 12 0x39c59cc319118b30d5337c67c5387395a2de10ab4859d8b54c15b47d9119159dab2fc1ab644184a991f294bf2dc2e6979670854fcbb36c28c11f6455336c1b659d532fc2c66da5e6388985e4a528c25ecd8c2b3e10a51b822eab48890b9a5ec88c59132ce17ec8aa668821e2ac5faa6898568bf59c30cada3e17e0ad2fd9b4bccf)
(br 226
(k 8 14 0x15328e25e28cc70df18b54cbf17931617eb38a536c54c5a8a533c11462c752f2274d1047d5326651cb9967755910a32ea47c46c878e733c1e46f97e31656c2e4448bab22b391f36c688d59bd27e2ce7383c8e71d454c679691141a25b8c725c3222297e12e2fc8986a348c593f13b63c18697ade5ccb58cf96719f6455b6e4ad02eac5868a7eb396f2e627ead9461c61c6b38bf18ed5815a6f986146638d58bc9a15d4c697ea983e8b50550792d513175294cf1c45cc15a3451310f19e6d8c754c36c5a86d9cead85ad9f06448115ad9aa62a6b98af2fc2265b8bb1be31c5d4cf17e166344644db19e528688c718f2fcaf59c85)
(k 8 15 0x9f8c2ab646c1a22ce67b4e30a30ab3ad6d5897ade1a76b419ed3b72b182e8a993ec984fdb930ac68ad91b13b1cf4bd6301ab4ed598d1532ce35ab1b26c88598235c117233c87097b5e5d889ae235ea991f18f1a758c58d3f2de18d54d6b62c36c63cbf1856e4c8ab63160e762cad8bb1634eda737633663ccfad623ec9862cc9a5ec8acede86d85ab2610e58c30c9d97e44c2ec8d99e31da75a463c6142e6b4b1ea393f2d631e1a268c5a5ad1ad33d2f0bf1a13453f58c47c44c568b933c7185598e0cf44cd10cdaf26448f9b619b47cbf0eb11f36c67867a2622647cb996f2ee5fb7e19e30c63cd12d25e4c8b16a98a98df19e112644d10b512e718568e71476444b85ad3f28e5584bca399e5a97219e2ac2dcdb176898738ab1760ab37cbf16b31caf04395623ecd8439b62ec23e6fb161be2fc62ccf2d4c359d75))))
(br 104
(k 8 15 0x6d89717e09db16d597509253436c51c978a385fa76b395e9c82ea758a52fc63aa62e49d02490a15eb495a27e0ad2bd672262a651d750a51463e88913b27e27eba90a7885e54705ad8521c44d9b08764cbb8535a162c4ecd5b22b382bccf0af39c4ba5e29a6d9221462fc295130a55d444809753579322329390c8a9a29aa9867a721665194a25e3a82a84d2b4910a30ad44c25c7894a1ce25c32c870cf1ce898a32bc5f90a5b878821cf113a6442752f17e9c8b38758a54bc568bf2148d)
(br 90
(k 8 17 0x1691531c46e46e5691e58510218e204448b90c316716764cc798b724e88892dc18414ac798b1e4448b3972dc83c93616e26c1e5b918b15e40ad27c85ac33d470a554c0f2718449965b81e55328e4d9f219e0cb59c1e4bf6ac5749d25e2ce2fd3f2ea38b8a0ba9be5f8b38574b75ac2dc8996754c9784382dc796157532c2042057533c8517731e28e2ea58d2f2b67c85793b046b72408c3172b38b3aba02bd8f2fd5b18f0468b72bc5c8c36acbaace12f66cbe867b1e5d44bc5797e16610e10eb399630d4758dad4e4356dc9690c59933223f90208f16662c910921c44082bd8f1672c6c5a72d6830c67b5658c9f8af17228c5acbf5c426c1e58b35261431eb38c597ed6848864ccf196898792155d1855d4ad049821e42aa62a64f9361ab54cb39561562a64d96e2d626ca99860f25c98e059112372308638612149b37ce9)
(k 8 16 0x1766d86f90a2ea59c44cab0872fc5d48d87395e678488cb37c33c32c9f97e39cbb18e19135a658cf23425e2acc70c736c3c4cb1764d8578dd9631e4789c91935ccd486bc8f89b1d2de82bc4d8f224442b5ac78b48429bb1e42bc36c9b63da10856355d0d58d48d5b72372b4c02489751d23826a4748f2c282a61b6b19671e42486132c678136e290242ae25684ec272d59b60b736d532fc1b66186f97e0791124380fed590e5f810e34aba4b99656826c5d95a4bca998e4e8136408ae97131c36c5b864cdb26c619d214a2c626dad169615751e42742fc4d8c289798e3c9913a41f2dcaea308ad9472c616336cae8cf63c5757717714619e579ad1a9575670c7ab65ccbb8b1ace574c70c5b5a4ea72097b72c295d04ed6711f56dd51a957539244b9))))
(br 203
(br 84
(br 186
(k 7 11 0x5e57336a614b181b6c7af228e8faae08fb56618c70612fc336439472362ac47cbf33c51c31d3323651830c5fa3e31c4d9b6aa8738b484395610e1565f97214a519133445ccc585cd2f17351d6b1772accf1a30ab5dc8f986156638614b91b535a448c29632265e5bd11311358d9136d67)
(k 8 16 0x5f84294230a6b4beb16644bc8b4ae62a68f8c58db0de9a233c8516b31c3168fafab385ac14a5face44cdf0bf2ce54c898c691f28cd116731c2fc899671791e4cf0638b3bcabc8665672a6da90a0664895c44edbd1a318ebeace27e46c46c9f9b6322be9795ccad95ae28b9816a69d7759c6db6a7346d40db215ad36a568adb9ab48ad85fade5ac62c2fd1f54c35a6f8cf0c313f6b4b50cf94715a47ccf11f30c638db6f5676145ccb1b1a0db0bf56c2b53b59d910df05599e19e22cc315326cbf18eaab622f25ccad8b195b6445a466415a9db7abc8a393b5f42aabe8d6ad25e4c359c116b985dcbca7630cc5ace1736ad694bd39))
(k 8 16 0x1851466d81ec0854c4a722ccf0aa9362ce428a9a3e1422c654d671335544f15b17944caa8b7858d472bc8f93f13f1865face28e199555730971555cc61ace978b26582bccb31c5aca98c317e7496a07495d1b1614db0b19b6ba93a0b29c82a64b8f2639721961865a85f81546910a6d8bbace2ce2b659c8f996618cf0e931d5d2b42bc5a5131671672945794602bd6728c97a7210639cc288d21415e3495a4884285557514618f555392a65288d1770cb214ad3c4d1))
(k 6 9 0x3222ee1d2b1b162c6bc8b79631774e458ce955451c2c6658d59d2aaad61a75e447c9f99f2fc214618a399e8983448536c2e42e46393a2d4e90c70c31a2519bb068b2239e46d8567c664bf5dd5b))))))))))
(br 115
(br 118
(br 98
(br 159
(k 7 14 0x17e16d2bd0f16912f2da56c2ed670bb3a46d9222d22d253462d755b45b57916950cad9d60e6b985cd672ea5642f2564a68f21a729ab699914e5f85b58b16d63d2f5a4af1712fe614ba9792ce15e3c456ceb66c2da62cad9d6afbca428b996718b1b6488558db2e41ab57d8b3022dabc97f4ec50c116214db2eab9869c4997557c469735b42da5f96a75b9e21e1755b55f02d5753ac6dae60db1e41e4e92e466c3a5732bd35)
(br 177
(br 187
(k 6 12 0x9d95e30c50c9307b0fe5d815b17cb51751fc9b09b29c26c9d849ab64880f25b89c9024d856da72444995e15e4ec3f95f2ece915b2862b674ab21860b5152aa9362ec758ab93b56cbf)
(br 220
(br 84
(k 7 14 0xc316d1391ecaf1572ce31e67cb79a756c70455d6d2cea386f96f2bea18a18975ccdb0a39b61b6a1aea1762e61862bd6709cae65f4baaaa35e5ed791af6147b18f0c7adea19852f6538c2979173554910790e69793f4a3ad253428eb4aea07a888b999eb6a5e0f63ac1ec8893614229c116538b695726c7509b19151c4bc972e63d9b62cc104214472bc5ccad99e2f212eba82bd8b2b49344c29c27240ada19eab8c31394ecbf)
(br 124
(k 5 7 0x2bc14257857ad2428102979365cc30ad895e3c8b49790c305d26c5caea15b26d390793a4b5)
(br 54
(k 7 15 0xad95563cbd8c895559c6c569016a2bce92ce3c83c9fa3c57d0fd2223a5590b9b9a6d4d8ad2d68b3878a6235eb98b38db51cadb0a16a0bb50c9b1d62b618f205432bc26cb95d4174565850e95f57906dace30a644aa85c89c96a2bd674bcad8bc9674edc1)
(k 8 13 0x1160b714e45a263a444c44c7926d4716f16615e2d4748f11422448b2f62da75a5e4ec2ec4889795e1222843c9fa12e3f42b47e84e4791ecaf1bc1b6888790db0f2176bea720bb1e4e905d5d436c244e90f27e9362865ccbc83c89115eb39131392fc15ea189b5d4f118b15b5d45a5731996441365989d94e3ac63c9d9762bd6d32a1e21d29d9475e48517b1761742bc4585b4af56c1c4ba9d68989d97e2fa5e4d88bea7235a15e42aea3c96a408c797b2aa59cb483cafa28e362b4ae62760f20796c4971221163225ecbb5cc2e6d896a2e659cf14bc0f12dc8515e2e43627496a2b64448d14d285476147345a55513913963ccc8c7ace2d2245110578f274ada1671fa15e748f2be97920459))))
(br 231
(br 77
(k 7 15 0x2a62aebd88982eaf235a44d911ad564ba822cf12fc2fcb51530994bc889522b274aaa1af1d216a5eca74bca3b0a11354c9dafe0aba2667c63cc297b4bc1fa3547936c615756843e4694816a41d2aa99b28e5f5791c10b928ec2840b5a1752e4a96443f4888e95c56d0538beb165b4bc8c898b5bd2f2ae2f22fac297151d3105b58f17d5ecba9023e42fa6458f0b95d4a90e95c4244284a936d43)
(k 8 15 0x2ce5fc9782ae8989d94759c29d2f1ec4ecb35ec2bcbf31625e2ce9d89d97e44cb98a991316f4bd8b22c35e50cb698b4bcac854854b6215235a40aea899d61672da55ca1afa0ad24cb7b22152538548a72442444bc975ccdb022e53a263a444c911ab4bd8b12f30c3165cc62dab4bcaf0bda8e31ea182857b4bc7b0aa849ada9784c94d44c5ccbf3ac59c6ad2f0af2fc74a7611625c25c5f8a703d8f224d6d2a429c9136c59054d130fd4bc98b16316316b69472bc25e578285911912bc3a42bd2f0a719e89ae6bd8f6073122c89b62da322bc8748bcb2257a7619150c645311130a736d731535b4644142c88af50d953ac85))
(br 242
(br 55
(k 8 15 0x6a58f18f59c6152f1755bc6bc50d6f0ac85aa2636da763c1b36a58f55c59d750284fd0c32a4db13b2fc695135fc2d4ba8509fa4e45fca94bd7d09114214d22cba9b11e469c9c87e957272be9b11b15e4382beafe31e5f4b3aea4087e83c902142204f11392d42a6ea8bfb0a234911640f2a19755c42441164888110a2b4f13442da8996716d4bc0ad44d8f56c33d430b3afe9d952c885b59b30a63c5b59117562c55c44da5322bf82ae89b1ead8ad8db59d0f)
(k 8 19 0xd09712b219e4bd791715d44bd851671761221ad5ed1376c44c578a992f276edada3b65d5430df089922edab631e15b122b697169c34463d8534ea68adb2629abfbd22b65bc2bd671535fcbab6233e51c44d530f15c44ed7f2b2bcb220b6b22695131221d656c9d95e87850ceb03ad9134eb68a19b65fd1357c644d399b17f5ecbe8dd97f37a5f42fa6d9131d2534ba8f25ec2febea7223455c7e8748fd1e4488a917d4e4a68428c28f2ba88d6445d4214e92d463cc88e685b90f6455312f57c2bebfa761394bd7d69c4ec355133c56d054b1e15963caf0d899f0b6b1ed3b226f8cc9915fc5b56f19b05a9d29d85b5131b6c7a1e15d45c9d97ead864c4bd852fe535912f234eb882052f5f53105918f2fa1762bc792e2234234f120457cf90db2224bca950c9b))
(br 253
(k 8 16 0x56c31e69d7b33625c498b30bf16e29c8b0a91426da2616656c2dcdb2441d248a7602fa5e489760bab1e6f853853b22b790f16d4bcaf9d607b286b3814d5b47b56c5b431ead8f6a38b79d6898a38a3902748bf0c7ad2286ba8b9b0a2b25a5791795b52f1912f66142dab3ad29d95e33e336cb9532ae5ec71c34acd85db16978ba8bf12f62d5f1c75bc7045d5c767c0c7ad257d8b18b5f46b5914bda70c8aae3562e4b4aea69d97087a8e28eb78cd9a733e97b76b683f8bf2de2dec7997276322614cd8c7b16362cf96f4bc664c7aaeaa8a986451333ea3863d475bc1a76b57d1535bc3c58517d16d62cc2b1e97a6207f5ecb78be95917b17d2a4b7b2236aba8578a95b58f06d8beafa8617543cab9a719733e69cdf05b4d395e37d13057972748614b49be6db1e33e5f96f56c9b)
(k 8 12 0xcf95b1574eca98ba96917d4c46bd8505d5e41755507e9021765485497e2456d4bc1b45fab23222da56d690e08625a4a10a72de2aead9e21752d2408f12b6368b795b30a48854ca70c7b96adaf62f232ebd98503d142a196d14d17e51d5b2a5130ad0b96445bca71fa1220f6538da116244a11d6037d6929c811222b650c48942428488429424b8b68cc96d15f50cbcad22f62ae2e8ca9754e5550b4885055910569222f2ab87b284a936c2f2b68428c29220a254c8108512236b221915b55f159554e9))))))
(br 186
(br 77
(k 7 12 0x2fe5ed4718b55caf828e548f20f22a4b52d23c45ecc786458f336b685b56f5fd1354c12f3c4a99020ba5a82f2c997b51c5bcc78899b151c5e52f54c445572a55519926a16c1022159937c37c54d7917951d6d0614790a954d6d5341e4aa85c96a7482a5991474d55756c1e29a85d8df31e154788af2044d4c785d9023c85a8c78f27c85a8df1022cd71040aaa2be644b48c8ae25551303d0f25a4db2a543)
(br 87
(k 7 13 0x664a685582f2358b359d7b17b55415689b361562265b4eb0850855e57b26ab9811e619d25b55b51c53433cad955172336b4a265dc5dcc7ab213e2ee499d2a186644285dd695b45b4a92fc2d2409351692da644850a12aa5489a972898409553a416d18b59d6963c794cc53450caa94e16a1e45e4a695228e534855b52f)
(br 137
(k 8 14 0x4ccbd9432ae2bead9522ae66c5ecc7ae61267595b2d45ec57cc7902102d69853c420429c2d2538931563c8a12a42a454cad9160e607b1f4a92acf117b2d429c1e44b9021025f85396a096598538b324c204a10792e25b8af8b7aa650cb99567590a1571732a66d9522d451cab96f2fe2a655d733ac29c6f82149f15a4587888125c644b49552a42b45ccc88cf2d2548f20eb18b22d532d41526d8538933ac4f875916c7ada0e62ce5c59113e2d5431550619527885494215212e7885092f3ac8504b9862a47596a152284538f2bd8de19108b5cc22d8119b56c22c59abe5a85a8a92e65082d4cdaa617f31ea98a39535359117f2f663d5f0a99a717f6448b0c8aa653ae62fe57c971e535)
(k 7 15 0x15950cad82a45d8f29a85cc1ecb6af69784cc4bd8b09992f62d6d22c29a549b611e16d4bc975ec17f1e54756c6f1470388812d4548f15b53530c42849849986bb82e5691525544bcf10b912f172548f23e854d6d13356cab825c539b6285470214a718f284db50c1ec54c5998b5b4285434bceb))))
(br 87
(br 151
(k 7 12 0x3a5671675b4136b4af62ce22d7307489db9e1765ec6453b3365cc9159c5fc16a458c88f61223582348115237ace5cd6d2cc6e473c548b9922598b7936aa81b4214d12cd5916917b5cc5ec748bd8f6b38b996750c122322b49a217b5a4a95b54d)
(k 8 15 0xb6a9a9984e53b5544ed5928e0c792235a860bd9222c84296d1422a4a697ead8be9bb19b14d5ec790d38851e40dee78852ee9c8df1669d8b68df1665f85f83625db162ad8f0b697e59a660811ac0cf1e54d5b55b01ec5db1e1525c5791e54359c332c897d29a1595ec5b4b4a9a0852ad6714d56d430c79a75cc64d6d16d534a18b78b695507b1ad8f5ec166bd8ab59c24c664bd8f65355b4cc2144582045a4a92142a45b485534535352ac07b2cc5bd4d66c9b2b6a38ac8b4a8e5ecad842842966b3839ec897d5fcad859ad256a76898575470c08c8922a1ab20c7902a1aaa1555eca18ab116b78a180c642a8e558bb116b384882ad732d407b2ccc7b22166b9ace1225cd590ad0f2a6848aaa998ac96d0b307922c23d7d59c205554ec32a5fc912fa06d5e4be9a5204245550bf922122dc8aeb4a5f54d56ce9))
(br 69
(br 222
(k 8 14 0x2de62c9993b0c584db1eb48c88cbad2322979595e5530a9ae20d9aa6898d99974ec2fa54d1362cacaf2ab8316a6ade2fea38684c99974ecc582e28991a33d9106453b2fd9b55c6444d8c894d44c44d6909114d18b66c792d26d8c5a5ea9ada0ab1692a51307907917d1bca914d284b48c585b58b276379e20e217d1c46f2d44ec4ed853662ae5b58b32666db930c0bca7662dcf644cd9690c8a7629a5b58b18b66db92456716906957f28e55cc30a398648869ca6ada142215a544de50c30852dc3325096d1525f9d61852f2488cbb321912fa5a59936c1975f4db55c204488a92d2222535135b466cab8aea9a5f8489995645f4bc96f2fe2d4e926c5e4d283ada5614322cd93918f69ca6ada16d3c45f4b4b4e565976e40df5bc44d8f30a5fd914d55b)
(br 204
(k 8 14 0x998c5aae1552dabf8cf8afadad3837aae9d8428aa9222723c875ae6ac80b54ec792441b12d42d93906f5e4791392665f986b38a981d6a9a8ec78a99735fc21ea9ace2a6af84d82a437d9f2b24d8c351d5b15b2a6ab8ada2e2722ae34eaf97f37c5fd55056986b38428910f2bca766d82149b04c9365a81e49b04c9361c4b554c4ec5a922122999d22a6284b484298b0910d392253aa612229d3b09113ead9be0ad222509552a42d2428428ad2a47913b15b51c43d6711157c51c56d5f31eb4839eb99676c463da718f57d530a98b6a76e788509926c2be5cc714d451cb35fc54c5b55f15b5f454d7332a445572d513)
(k 8 14 0x28ea99363168e8e999134e2d5131af0f65b4eb1731af12219b5cc5bc9b4bc44ce91915b55311311354d6716d16d26aa9ab62a61a767cbf89719173d6716756d3b5e455435e2e63d84f30d670329865f8979d62722fd6d1731810b5615672442d4489d20d3b0ab99712da2e6b385a8788b556d7d1b11222da788a9555131c42729d859d3b44c27657cb53a4b31472e65a456d6f16f54c3a55f0c315257d6716726622e44da703c90a10a18644c792ce5481e4851529a8549a22ce3441bca9245915b54d)))
(br 204
(k 8 13 0x2b4322b49552a4554429321692a4910df186166489d2122ac84d8852fc26c9d848ab6122af8b49d60c8b625fd69099554a944c24457ceb2261d63a42e654a261d62e62cab20a912e618bb59c7115f19715964ccfab62b657d530bf5dc2262fc67adaab854d574c411a6189159c5b0a395f097176ad88789754c9b1592fe2daa987ead275826cb517648b1e1360bf9b6ad97315b44c2ad671775a5471911672b6be9694ec2b65ec9d8de276be8b399e5cd571670b898f2eedeb2237634e89967322cd8619131d6b9843db15a5535e479)
(k 8 14 0x644be84982f9561ac5d8758f62a612ead936ed817e4d8eb24c4785d8d61eda704d952244f106152f1af44c4bd730c89b6b68e954c2dc55a862262d2644bea765cc4ed530bb50c4ed7759c2a6bd874a8627257454ada1a75b57716f2263a53556d790c8ab617d56cbbaf215b63d6914357da51130479865a80b2979865d85f9d60b21b4911132a4710ad9861262265581b6a3ada54ca19361363d95209b4bcbb0b6b0a1b6548bf0a94d43d9d61e22ec9a836cb715a2ed852454d)))))))
(br 106
(br 92
(k 8 15 0x1912d20da0438f6578624681ecaf12e508164bb8970ba92e24d3516d062d5f2ae56d6d4d44d5432ee4f9761432ec2864ecbb5b49b0452ba1b45c45ed592da5745a49b1470e91695b49b614590ac8b2dc808d614568f6b38c89733a42b5430c888d10e2c89f5b57715b4d4af1e426c4b87916d4fc11a15f5b5354fc5b456a8627eb38aeac65d89a8bdae617b5cc59c74ab6c285cd8502c8b99fac2acec88b987487964497ada2da12f614acb72b48ad96d26caf2440e927d6d0bc8f22bcb18b21675dc63cb191325e2e29e8bf1648d0bda7a54c57d5b0164af1e45f92f12f5d4b1ada4d8b983b95aa183a55b1732b65785e4e94fc2be13eab95b1e5754d4b5)
(br 87
(br 170
(k 6 13 0x30a111164d105f9de2dc6109d0ef2862dc5909d1d417e778b7184a105ec9d2847d0309d2368a189d26426c284bf2341424f874af613a1364f823ce95ecb7191344910bf14212e4d835a865b4b5)
(br 200
(k 8 14 0x5ed3d2b23322f656866c3d942332bca8e24426c1ecb73a55b05347951c68889922b680795ecad9de0591ec5588b2dc1e48d51d6700f6ad96e16e4da8e03c936a3adab18ad9590d1122b68b69d21a2b38688ada6a568b8a7aa18a382853d0595b5632860992cc4d8d61fa16a234c58915b48b0b38b25da5e0274ef0ef235850a13f43bcad0c6afebdace2ee5a54317b4f4332bc8c29b959c1ec74aeead8a3813a68a8611ad3aceb68362d4ace0f23a42dd8556c6bd3d12f34eb68bf58d3b)
(k 8 15 0x11a35e35eb3af627c2b56d1220612b61e4cc94219e3f42cc9d17b1562cc50ccf284564cc8cf1a2488fa34a16e5082fc97942244fd0284f151cdcaf615927e50a6ac28b885085097ec28b39591f48d08b0a15ec5dcf117b234332ada6a2b64f95a1d23c45fc5fcbd95a33c790b317e46adab989d9470fd1770a127cb709f5b55b16d05fd3d4ec7358c2dcb691316d4bd731a70a13f4284ef59d0f05dc792b4226e689796712f3456d068adac28b684388e5692218109b6b53d2e20b72f65753d15b26c5684f4fd734bcb322ce2ce51c9db5e26c4886542dd592144db32c28b38a1ab22fd77285690b305cc7b2841648f2dc0b22fc795b4574ba8e90568f2b6a6a2e6a18126b697e2cc568164b728569027a3594227a0b2b69431e56926cb5)))
(br 77
(k 8 15 0xde25e4b88b1322141431bc310e960497825d3d2147e9423c44bcb188b1790f15b4a195524425c555470974bc155645475bc67c4bc972feaf93a5b82842aecc84ed992ba74aaa5b49d0711b47887890a09dada16d4ed912746148d1e42be45879264bf0bf13d0871fc0f24696d2fd3b13e2c6276b685bade15a3224e8aa922af8b68afa92bda5e15a55d432ec27458ca10aa9d221c978274b31165092e2643a49114717517e0b25babe3c8a98915a41d26844eab613a55d7b0e917b44c978bd8f22fd531992ae2fe54cb18a3aea748aa8e92442b44e8f22ae21c97b42af82d23f8df2ae56a861e21e267c8717e09d95617c378b20b267cbf14317555c9f0af92f1fc56d9f2de3b851c97b3e2b4ae9b95a4791132456d66c15f13e5a4792b44c8a9856d852860f254c30a74afeb6abe388ad8228f25a42b6af916274a1604b5)
(k 8 15 0x33cb509f9c616d634bb9430e94d4ad2ec25e3a56d15d5540f25083cace1422c8509d222c38877097b1a47b0a34434436d352b4b70bf0a18fd2cc3c8ab1572fc990bf1664e83bcbf3442d407157c7790e3c95a16e13b1cc21c7b1165a8850db1561f4568b317e4e942019159c9d25ec29422b42ba50aaa5b89796a2aa2b4a197648a3a05585095550c1843491a4d49d0f126a276af9165986f83f855d5f2345cc1e5912aa2356d13b1429a93a5f85cc568c89d203b8d23d85f09aae63e9420e62840f6508b30fabdaaa4e96e0ae9422f64d4ad2dc2749f09d2ac910af845aa6c584c8598bf2753b15616e2ac22ca108b156569222864ec9a89d8ab57c872d513))))
(br 104
(br 187
(k 7 12 0x2c614356c5595e07797b30c4393a13a578855645f42b65481eca90af2754321d7506448509c8aa19150cef244af0af055a8e2cead9433bc30c711911fc644b391a4e85f418677aaa2aaa193a087154a91912d242aea5184cc9d86d11a5485790a2663225d56d0b3abe4e4215914ec4ed55274bf)
(br 198
(k 8 14 0x16723459c618b393b3bc2cc2e4a31562ce2cec895e15e56a8627657c5d543554172735112725548d0c8a222be9cada4e859c2f6a4aea15a46afa0873acb381f4c336d5522613a06a4697d2fc2fc11688a2628c1b446975555912a4186116898a31f422c8d15e0b71949915a788234690518af1a4651b1272aa92222615f44ca1b4a15f44c44d6316d2fc2a5751432bcf11572f215e2a5670af50c1645786911a2a56d16d05fada469433ac4ec9164485)
(br 231
(br 55
(k 7 12 0xaa8534be95562cef0f10a9316be99104695217d11a618bf2745d4f159c2ea518bf554644be9552bd7b0b713b2bc2447895a0f12b48d0b193b316be973139554444518ef6444693a08d66cd285bd2f2ce4eca3afa5cc3acab9470ad4ed911912eaaa952b681460f65695518f1ad7b0a318f1ed730eb5bc3565ed912e6b395e0f121444c578eb2742748d17315a4eca92cd43)
(k 8 13 0x14d194aa8358ef1b4af09c91a2265b82cc8b1132dc9909916e579e2139234898618af11a2da11ab3b222be5bcb9967554871b62aa2aa3a96d2fca914308d1ac4385f88d0ab50c2fca926417eaa8664665914449cada156a18ce2262fc468ab08d0bf2b2aa9863893a1a15b417eaf8a90cc88d5b4a185f952758b70b9ada50caf694234b68b70b324444ca714616d51c3ad732a45688996d2fc5b45d5432ce579e20b991a5f8a92860a916d234b30692b45b4bc97e898b18b6a7648858d6d2862da5ec3d83296d0a922d3b59caf64485))
(br 242
(k 8 14 0x7782ae51986bd8438ef2aa5f82493b0d61ecaf0bdaaa645430712349d0b1a8613a5789d96e4c87789c9430a35ecf114313a5b5912b411a518c895a07b50caf0329b6116c596e4885b42fcbaaf6cd8b78a1ac60af18697af62ce5e53b17555d7d0b689908b2b48d6445bc235912725ed552a42c65b42264e8a92862dd5f6945b45b5672f656466cafb0a33650c5b8a95e42a5753c45e4548911d61de2a4af04ec812fc778b715215a788c792222246ada18f13abd9631b65d42bd3b13b3ad4364485)
(k 7 13 0xb996709d8eb6443ac8d5b4bf011a7597eb694e1791d65f95227e31657c59d3b1911e22357b44c12657c57c8d5b4645433acb315f3222f262c64469cc8ada458d3af62c6af8316b495f2a57544cb715b18b2f2b69432b213b1de4e82395a1de2dc27448ada32b2216d2f2564ba8b99912b54316e08733ca93c41163acad93b28e54854af609359cef12f2dc1755356d50c5ecc58b3a7656c1ed431431acad5a4af)))))
(br 103
(br 90
(k 8 15 0x1549d8c595b10a3c88b1492f256cb3859d2f13d55ca98618b94e56307322630d7509d96657af60710b3aee5ca721021fc3885cc379025dc79079122234ad95e568408b95d46ac9c96317210e59c4789d95b58cad11310e1771e4b95d4a90ba88744c44c9108111a5790ab6858c58d6d4bc30c9dace2ce5b5752262760bf139664710712844e48f22c55d750c2a925ccc595511eb184e48b2c608b1c4ad8795d56d6e44ed770b1a2642abe18f10eb384390a05593b59c8113d13b2dab3ae2102ad8b3a925785982bc2b53b59c5ed2f31e3d83dab62ce0be56859c870f659976b18388870ab44c36a5b5ad2e2634b915ebaa862262ea2a657cb68c296d2b454d7517556d131e44ecbf0bf22c56ca193b2bd35)
(br 92
(k 6 10 0xb18b19672ec58d3b17b2765783365d8c7af6a1aea15e2ce11e1795d47d28417eb191a5489d8d891158c9163456c2bd3b1431672bc2b63d9523c82ec875d42c65d97ebb84e5591430c79763c95b5d535)
(k 8 14 0xf20f261826a468f24397610e2ec850790814bc58d1324419c52409f5ccc8a2630d3508731e408f20655b4b486330a5740654d5912d2339225182fa4d4bc96d51d5b17d0a108d142b38b4a7aa39135ec27a5d8b19690bb902b3af60f20c79023c840922c896956d4318d040af642a5e042842a7a0b33f49a96d2865192f11c9c9029d95e2aa17625e59ac61664589d821c7b276042a5e458ab38c7d13b08b4bcb308513b21ca109790e4ec24d5b03b2b63d95a5785d45d442ae6508a713d25e0ba21d750aa1321748d0a1214b31430beac69e97525e28c23c792b410aab97e8e82dac89390b314214ec5a5e56c8704e456d914ec872b40d451d7503cace2a89a94229ca301e4ad4ec4597e6185b5470c354c56c0ad5b55b5d4b18b6186bd8284a182b5635a4aa8b494d12f285675eca384293502994257ab63d857c3cb322bc1e456caf2b53b44ca9)))
(br 109
(br 92
(k 8 13 0x5b459cc296e4e8ad9671112eab68ba96d5e4a915f1222b45bcaf8b4a7e5485393aa182c65b4a9967274b705d5671755cca12da548b3848952af828c3e8b1b6a36850952a1b1a0b6a7e488122c296e5b4a193a3825b44883f9763c81e45cca1afa1421e5710b693ac8a2213a0792756d4e4a91642b61549117911e2d2a18a12a41529c9d61431115b412f50c47ac6569521535b4a3847ab6518f21d228e222c597917d0451e4e95b455c6f96d0bdafa4784e56d43c5b55f56c2b54327456c274e92da25ec58bd9850a95b5790a30c8b6a2d25695f1915b4a913aa1aea4d85685bd5b2a657c3a43a4694cd93eb9a7e3c8b6a722b62b6c589caf20ad57d431424e8c28a909d2862859105696d30a735732be15b51caf957644795d535)
(k 8 17 0x554bd87a16f50c7929c29c8309b09b5542aa1363c8ea09b5549d1642f26e4baad206726c7917514eaa8fa6182c6428b98fa5541d45bc7d30ca710623cb709d0fa12f1ec3c84bca38f64e815d0f05737c2f9350472f63783d9350de398fa0f216e1ed630aa8fd1ec9d0c293aa68ea61840891214a10aaaae18b4bc116a994e142ab8b6a7eb989d97367c214479672aa085136ab8a7284810b795b55c0b24e89d90e2056d08129cc32fc15b14254a261432be6348710a4d43f44282feafa769a850952489760afa6a474bb2dc4d81bc4d9163225184d9911e44882a655c1bd673f46344d991102af840ada2393a0b6ab657c9785e49b51c472a43220d5ace58cbf9735f4812ba7e8c6abe2b627656d6d26c1671e4472a5390790478bc82791e4e8f22a456c9109d0792eaad942c8a6a07e8219364d4a1274204bb067032b224e92210213a378bc89d26c535351e429c2849b2a57b30cad))
(k 8 18 0x13d1754cc32257ca12ea5ed130458ea284a313b2cc16922d5b0e91469c8308a36441694e4812bc64456d352c611ab696915b57c9108719126a5193a05b499ace9d90e44ca90898ce122234af2ea2be226c893a14654af65689d8bd96d4cc58d4709b1132755b0fd0872a456d3509b1465b44393aba9722b62da2b6af8bd96d51c9b074aa6142ad889abe9a826d131465485685691a5782b455cb695f1c51315f59c2b69a96d2beba93a27a16d51c9b10eb196a1160a1644bd90a15e3084c8af9021fa4d4a12741fc1775a451a662b64695f2c608126c26c99986a98b39772fe9d8b4a7eb68458c313656c56d3b27eab82055529ca907595b15b4ecaf0b1ada5484d95b5d410628c4dab613630d6d2742ceafa7e5c8ba84dac622e22e4d8af56c2ba30c4093a13624d6354c5b4ba861af69985793507f2b6af84e4815b456d634ec4ec57d5b4fcb52fcdf))))))
(br 126
(br 106
(br 111
(k 7 15 0x5789d18b18b26cbd93b4f4b305926a0d627e232a3af227e51ca102c9425a436a864d8b695e2443e88f09718b2f63593b2ccb10458c888c8da4d84d92e2daa3869826c49ab6a38498a9936cc81f436936b6ad20db644912c4c519f2ba4ccbf1591690fa5e4b392e57425d7503692e0975a5590b6936a38c88a14d4b11852ba15b25c5a55d56427c4d8a151d3d15d2fcb9)
(br 139
(k 7 12 0x95166e585a4b11766d836cb3ad2ae85985fcb136c9715333615ebd84d9b6d9825c699722c425c9b0b117e26c4bb3e1662fc4daba16725cae9562665ecad89eaba3784d89736d8f06d95f15f5d54315f0a11622e59156d35)
(k 8 14 0x2dc6282bc55ace36c2845a49b15b2bcb151c1b64883c98a10e598779732fc2cc58cc595e17e48828e36d5b2a6698911a718b63ca9ada4d9629f858c665732c44e8b894232234ab6922122285494bc59c17b56c2e5672c5471850a19663c8c29e2ac8bf0f14bc6d836c22b321e2664b3ae2c894926408b2cc578b90a397b5a485059a7e4da7a19b136488af2fc1424d9b634e0db62d5f0e11635ed4717b5dd670af1672dc4f4376b4ace4289e9365dc9a85d9b69daba1ae25e0ab62d671761592bd5b43c2fc2ee46ab2d282e5592b60b12e45dace172b68e28e299913b6bcbdace0f6ad85cada57a320b696e15b5d4b90b92c4970b69664e82ac4592a2e49105fb366b866d590911c255855ada3323855b0910965b435af6059ab23c8f65786544695e08d2bc911725d4bb5cd33)))
(br 112
(br 105
(k 8 14 0x1362de5dcab50c31e9fac632aab9471470b30850b190aa38752c40da5895abc9160a19024e8c597b2b659cad13f28e1472bebd8d615a2cca3859a8655856ab614321e11ab488a2a62b6be8ea4d9622b61362345588150c2ceb4a7e13d26cada8e5c9be0b7b362dd3f0b751c27a4684294e5caba1ab32e67caf8be8d8abe5897756c5581ac50ace4f4bc82bc6b56d7b17b047b3ead90f26c59c254b39560951ad5b5cc26c28eb39565ecc59732b6a998609b66c30c4d84d966c584f4ad14ebd854d911425f4286bd8f65c857c24d6d62ca184d9692bebd9672c517)
(br 103
(k 7 12 0x2aaea1865e49d8b393b5745a4bea2e5784382a9466f84a8a31174bc8515308b85793b1bd9159c5e52f2441565382446d1754d4ad0b690a458952c414e2b68b95e5c81669d8b3ab66184a9161722cc569be25e14e45af21671ec2cc8b45ca9)
(br 97
(br 78
(k 8 17 0xb113364497862d7708f10e28c4cc2057708f51c6b12abe8bbabe2ee4ec2765d5774cc5bb2211606b51c4b0af966ac85096e5883569d8bda66c886f85689516612a35af6be99b1bd6701bcbe8d65bca3acebf84cc2a52f6445657d5e416e5881ad2f28e379772dab984cd750a35cc9795911a57c0b35644a8b38d714251a66bea922c657c57d3b06b51d3d08d199284332ce94917717737caface3025e4cc962136acafa0955649eb4a1b12f2a39595cc2ee2de9aa6616f21c518b12b46b84397226c2449992a26a37c8f6455b)
(k 8 14 0xcc89b56455d7d2c44f4a70a3058b2ab38caa7a574a11632e41ac4988b0af92654849854854ace3cb321461bc25e3795206f2a57708b26d750a3a5e2de136978de1524589158c0deb396319556c4ecbb86f26aae8a91265783a43888f22c5cc3a55b2bc14e57ad20a6548c89225892a0b15f432853854962b48548498972cc25e194a91464d88f1e409a3c86514e408548a723448859cae9165a40de4bca958c292dc81bca95f46b5695d42a4af25456c5a4ae89994717956c9dace5782a57907b14eb497d58c604ad854a9226abc8a39535a57528475056d7d0555a57508f04dab624c28d4737c1beada6a052124b122c51c23c4aaf60b6afabb94756c06f5a4bb97d1ac2fa51c6b56d3b0be99110eada6a5780d657ab62b6b19792da057aee4081ad911bca3ace2b6af851caf5cc9109508759c1164aa7a116978a32a4ad))
(k 4 7 0x4582753b11699824c9d2ee1ec5b53b2e44ecb3))))
(br 116
(br 98
(k 8 16 0x13b37c5382c63683b9be6ad6d16f0b897d1dd7950c2f21bebeadabf8589791b12f2bfab61e21265e59154c9b1ab2b6564a9a66048936c884e95b5f458c4d9e2ca84cc510d20d2be8b38a68b13222053313365432a408588815f4df12c5f4ca859d715e57f2bc1774ec4ec66d472bc66c9b3c42ca5fc81173276cab4a17b1bc4d856caf4ec4cafaae84881634e48137c29c9d5f437c27240afa5e4998ca2ca5f4990a70204650a22649b0811ecdf266c88b895d2663c9722ce2eebe97f163057ade22c204bb59d2f06fa76af95715d17f2eecaab612e1be9daa629a59cb98c8b660af5dcb3ab29985ecaf13915e3726557b132b995f17b1631cc254af08115b34cbc8f215e6f8bd95b25d7d51cc3)
(k 8 14 0x91058d5f4ec97826ac89772bead93304095ea39be61857cbe8bcae66189f8bb1864d86f8cd97351c9f95e6989f8db2fc0af37c2a656c0aa1b4ad2da56d9137c9b05f4229352b49b5e4d307d0644db15b146be8cca6a56a76048ac69d8ea27a3c42b4b195b5f425c56ae6a38b395b254999861794fc59d332fcb104084ec7b1764caba2e20912145094702e9424e84eafa6f85f5432ca55ca394e0a129c4c97d574d30bb05d2743229a89356d3302853f2fa6f97e17557c34c3c95a1a656c9530cb9))
(br 120
(br 98
(k 8 14 0x28e31e99861a2e34eae8ba96305fac6ad82bd6304aac65bace262116b98b4ab6116b3b1eca84989f96e30a97854aea28e2dd670e6b0a654654852baaca9a06f25406b50cada2e32a574a72bc25e2a48b30c32a4a8c32ba4dafa27e45c2b6578950d8afa618b897d4cc59412ab186995ebeaba22ecaace1862ce2faa195b12a8b85fd8b2e6ae89fa66ac865567266594654bea2e29d2f2041bc539791632b65e5171534cc1420de4ec8f12e61858cad17e2a45791625434cab59c51c5f89516728656d172f2ba8488a984b88b2c6b38910ab5ccc315e2a650c9b1652c653a5e3a88b8a92660a92fc4a9162b2574eb0fa25e56cbf96d2f25749b17451c4ec4bc9dace19559cc2a8e5b4362a6ab661851cb391614ec797d0a71672a6618da10a65422c165952442b6a3afac285b4c3116b8af22da1026198f15b2bc2f66195b15326d5945c29a4882f2b3ada19559ca69792448b0a71915b53f4ccb1)
(k 6 15 0x51c8b89e9362441ac1bd6730cd317e14e066cc78af26d432ce8b84daf26993304da2e4ccbb17e1664d44683e94e28e698a38ea0de57cad30cb10618a72c4a9))
(br 92
(br 111
(k 7 16 0x56cbe89d95b59c50d3513b15b18b50cd309d30d5904b8ab9531fc489361cc5b4a19674ec26c4fd3b2cc2455b02584da8e4d49d09109d56d6330c2bcab050aee5bc62d5727e54ca38ac9672be51c26c50aa655826d4328ebd851c9a942ad9a65882c82ca8e08d2f6a390a1322744ec8d21c51c5648d0aa28e429621a65745485490a2ea7a06d17d1649a93a5182bd5b1594ccba84d933274284ac9354fcbf)
(br 105
(k 7 12 0x67cb1322156b38bc824c9b0b15e46545e49fab255a861955ed4729c14726c42a7a59d5d17307b56c5ccab1362ee51cc59732be59caba1e6184d45dcbe96912e15ebd855abeaca86176b6850c7f02acaf50caf9762c612abd8f6b389f94318b57c59cafaf62de26d534f517)
(k 8 17 0xba10256d17186574bc84fd590cfa7e5f4564af5e414e57ac658845c465955642bd8109b574b48acafa4a83162bc7945c1e5330af05796329d952662e2bc8489865889964415e0c356cb71ec4ecb31760795dc2bc8527e558558c32c44cace06958c274b18ba2b2176215674cc58c10a5d840956102174b6936c885d8a1936bea2e13a352b198610a27499014eb2b225a53f2c622e2765395e58a5e2fa2e656cb293330c3e827454986ca82e9650a9654a70a95e5753141ec61859ca919522e09545cbb214176b3aee16945cb158c1b459c59d432f22cc56d6325e8b89789ea765389e967574af0a914730c5daea678bf0bb1592ce9991706191716d4cc8113322e2e81ecaf2642ba30d3b1d622e3d8579764688b8ad84689959d3313b30c9d1640f6275ab0bb58c59c99b5e2b2ab8205335d41f445c9d2eab6aee2862de5dcbc97d0fa3228b8bcaea30d5b4d4d7)))
(br 88
(br 87
(k 7 11 0xb282dd9959c2dabc8b9a8e4fc5b53b5fc34d591631a65fd5b16328e2de28eb19672b64ecdf15b0ab34c4892f0beaf2b698607156c655590bcace644b9ada2442e630abeada2554d4cc4b12f15628e58c8b0c3116ad8b6a766787596d2f64bcad93b1472865ec9d94e2f618529d2f045a8eb395b2862da31e53a7ebc8284812de4fc50d632ce56c5f4b195b51c5b53b37d69)
(br 117
(k 7 9 0x2ea5654716d2fa978a68b9aca29d3f5e422c6644f16327615227eb4a86538b9853a7e5f5576542c6bf84789756c58c5389750c5b456d7d2b2a38a99470b6a8eb4845952ba85389b1b117958cad9162b6284934fcdf16d2321915b46157d5345f425d8f56c63cca95356533)
(br 97
(k 8 14 0x4d17f2a61c4590b8ada55c550da1475fc594b3a1e28eafb326ac57d5b16529a5b4ad9795d41b6bc9912fa6546542aedd895272beb321b64eca719117d4cc2662c6a3afabcada5482644eca994722d990931673325f45f57122d570ad91664422cbe86ed632eaa3ad2b68205990a3ad2b692e6f82fe8c96d26c3c93b07956c56cb99591651e4b1b320de5ccac96507a1e48b24459c59c2da4dac65cc59d7b17b33e33cafab609729ab3a72a38b395f45cd3)
(k 8 14 0x1ac1cc29d3b36c1a66f89656c1be9d91612e4c45a54309f94e0a39322c86d1fc2d23697b1321d46f0b194e2c655ca993f4c42c653a8e5489f8a92440f43a85d25d7909f8cbaa651c4fc36ca958c4fc63c1b59f51c54ab6bc9161772b22dea998f50c5dc5dcc7a86ad8a9aae0cfab65b4d319f19f5a48b0b697b56d750ca96956c5c5791396145a56d58ca9a8e08b5fcb1867cbb9592fa205992aead85fd69322b6a760ab8915fc34d691591ddbb0a71692f2615191a424cb4aa62f2b6a7e6f86f9192da2da50cad9591dc4655345c9b))))
(br 187
(k 7 12 0x488c30c3274264bb09993a5b81ec61861a2ead93b0814cc5746553322e4a95e0f20f26184e8952bcab0bda8e0ab5ed670ab2cea988bab60be902678b48cf12656cdf2f2a18ad857a864a86f89f14e24457a66ac8186d893a4cc46451cc3057ace54cada661ae2ce618a993656d17254464b48a195b1e5595d462c4c4b685dace998caae658c30c37c5796d12255c9356c56c7589b54cbf)
(br 220
(br 64
(k 7 11 0x7589b50c5bc6196d0a3ada54c2de63c9b50cdf0c35cc50d1736c5a42facaac614eba96517d26633ca99691695d56d4bc0beb1eca8c897d1995d5170af2d26fa86ac833cb295e244316644a9b62166b298622e3e82745a4be91613aba98663d950af2fa13aca96d1bb5d42eaca9661952bd8f4cc2446549d0508a930cdb37d67)
(k 8 12 0xa3922b38b39be2c6302a1a2e0f2bc84b875a665e42d2d69990df32a25ebcb0a16eb39420b21ae3ac790fa38875873254266b997914335c54ca39362fa2d24d8bc9ae1b63eada2f235d672a45d0bc859cc31534cca11b41315a47925436c4a96532a5e49102da3caf29781bcc359c2da59c6f2fc12f6ac22d632eabc85b56937c50c22d672eaca9b6548ea1752fa2e6c097912a3684a84e8954cc5b5172f23c8c089532a488a19672f25b45916f2be59c2fa36ad24e432a6d82bd734bc0deb392a2f265559244534998bea2e362b38245675e4796145cc5f8b68be8b6ad2bc9734bc5cc654b997950cb6826d6d5a4db04599e116618ab0952bd672a469))
(br 231
(br 77
(k 7 12 0xae963040b4ab68655632a6978c28a38bf5b45ec0795c57918b45ccaac69793b5f42622da97ac64ecabb221532b29f97b13f58c2c66d8acaa6a39570bf2a618b5645658f2a65753f15d03caf6aca8e0db37d3b5fd1919515763c0ee538ca9beb78b192a17d2da5951717b29d2f0245912facaab254d43)
(br 55
(k 7 12 0xac89997e4bc16eb386784cc8132a9795e0d9ace2faac8caa5e408d625e1734bc5cd4759c4642bc6549d5f44cd911acc35ec25eb197b2a628ebf8c8ada25ea1830c9992ab98c793f2fe19529c57a86ac9d62c60c35cd670a715d1955e5734fc5cd5712f5ec16317d274a70a724458ca9655430d596f7348caa66d81ad4cd911196542bc2bd5d5f5671955fd3b)
(k 8 13 0x1955ccaf8bc8df17932a4cc564993ac1e4d897932a5784c8a19b64ec916442dc1452f10202f9916554336c205591712625bcbf973265a509d8ab0810f62dcaf59c19559451d5d474759b62e6614bc859c81595910bf9224ec264eb0912bc3ac578f2aca320a764451d7907594eb795f2ca54c1022dc790b72445ccb314727657ab226655ca997e31e2e62c632a0f6c79d6539b615ebe81025787594eca953565430978f22e65f830d7925e2fd7d06d902c8ada1532644ccaf12f2666189996e1662dc1ecaf5ec5f42543c9861165b8bf9952bd3b0459be1861ec45861ae6548bf0c32dcdb59c59)))
(br 242
(br 55
(k 8 14 0x1630b6ac66d84d9a556cba8aeace30a0d0a9a2b6c7952bc8174a90db284df15b1675ed5d5a45d42a66d89f97e14d2a5755e45bc604b79b634eac86d8bf5ec6157556c684cc8d7b0a63c2bcbc8b197b5745ecc366d674644bc332508b217e22e6d8bc9634bca917f2864a86d8ada2e4082bc989792ce614cc8f22c62b6d59991b650aba13b5fc9782a4d759c67932be845c8101bea9b1e55c5d05d58c2a56f0b19572b6be9020ba45d7f7345bcbab620ad84b936548babc8ad854cdb25e54835ca959c5fcbd97d2042a49526591)
(k 8 17 0x1226d8b383ad6936c29d2f322565791790af645171914cc1a42e8fa0911d6c8854af212223275b0a4c8578ad96d179244db1470af5a46d8d3b1eb38578bca32acaba2a651c05d30a28450c9936c5915b0db53421e6d969099645532fa548142a697d2c654a5e2faacaf22042fe408244650a2102538409320272e0ab6a3b9a5e455d3b27e5089f8b4a760508bac8aa6549b62fcdf15712f50c1865fab60eeac840afe19916456c3b9522ae50c12e2a4db56c815f4644acaa68b856cbf95345c9518f2fa16956c34c8c8c7ad2a996315b5f437d3b1a72d25953f36c4fd595749b))
(br 253
(k 8 14 0xb2ade1594fca994325ebc82ad435a42ba5b8bf56c5e56d1672da9d85bcb19793acb4a622e651c5f85b8bf56c5e4adab24bc37c645950a95e5430ae979332132c2995464784aeae611637d69179645674745b4b99790790b2902c8ace16714ebc8df13b28eaead22ce06f20448aba4a8bf0cf23206b2059501ad95205910ae902b4ab25782fa6442b4d30be97b2059956c2de538c7aaea19b623228620434afaac8bf1472625b42faa39590a15d45fab64ec37cb789550c2868b8b6af2978962ca2622ea32297a862dec2845d2f5b563147286bd8b795956c7715b12f5e45ecad861ade2c698845ada1952a5796445d451caeb1e5bcac8bf4655309f95334c51c51ca99a6988978f616e0df116568a134c61837d8f1ed5b0bcac6538b7a8606d9472fa54af22056d5a49b)
(k 8 17 0x930ba51ca90c31652a65a5430548ba594a99695e422e2045d5b52f0a7029d3b5fca98c998b50c17f2048b95ead8d62d20b1ababfa3256c9556458c5756d0614ba9be509792caad8ba84c8a903f8977047049d2059919534c988adaf222e2c64eca95b41422659550d7d15b2a60ca15356ca9264264a184cab650819450ab61bea98654df50c54d6d20456c488489325b45164419f1dc9fab65bca98509531222ea54af20914fc245632ea2c62ba1522eab60baa9b322c64fca75fd190d30d337ccc85b40ba9f8f613f5b47537c1a4c309f8750de4ed6329ca906f8d8ac698815a6993f37d5b2862bab6902b49b61915fcb483225f55b15b58cb6afe8b8ad8488b18beab6bfa2eab84c4a10b7a624c9192d2a984c5634bcbf))))))))))))
(br 98
(br 174
(br 159
(k 8 14 0x2d23160ad2455b464988799355cc354ce8d3ad25ccbfada34e4ec57da108cab62c6b6855ae6c7829a2759b5fcb9a6acf8c78a38c2993316af93505aaa657cd5b1eb695b06a53534aadb3605cb1eb18af05c95e9aae6748d29690eb0b91696955b1195fc2e56d21418b4659b2b69a873de90a14d44d5655cc34c1aa535a55a4af8cc8a9af26146ec63ceb5fc56cbc9228c85fd695b456caf93a4d9b619d5fc66cbc99d62d5915b2c662c6d93b0cda8e2be66d591af65457da11641c2564c59a732a8c851d196bcaf89d8d399b2b2c5ad25cc850578b54ec789733cd67)
(br 153
(br 204
(k 7 12 0x57b1e2fabb85f57767c11ac797309da72be81e6adafa5cda715b3563568c98b2e6bb8d68dd8ceb16c797d5a431ed382bc4e92ad8b2ab38b996706f63c5ccb3b2a0b9b5a654855a51318f28e2aa2b6d2b2a31630d5309d0d532ad28b98b3b265aaee7486ed7d1a75cd59)
(k 8 14 0x16f1e61e6ad837af65cd8f1672f6a38b38f35f41d24e5672e6ac814d63d735ecad8ceada9a8d79a72726c45ecbf0b932a749595dc3a42ee9c9671355ccbeb8231e0f2be8c797d055b1eb98b9b2a8982ad8f2fa5f8e96a42e65f8c5a2659db10d49ad784d29190b9a9a2ce9cafaac8748bb82ad135ccac91a1732357b04e57d2ee2faa3af64ec5f58b59c5ccaa9b10a718b6c45ccaa9d24287496a2aa9c85f8aa9d256491654226b985e4ab1731ed671d25c95ee78b79972ee0af5bcadb3e1e22d4655553a46544e8af31e155654e959c56c5dc2ccbcafa6bc62d8f0598adb1e57ad2b38c599b3a47905599b16d08b5a55b0c5ad2b3b1e336a38b79672b6be8beaf616f5b53544c08527257ad21bb4e4a6afa66d596f44d4a38a38d7857af2be8bb83d8d8b5ebe93ab38ad82faad95e2cc55acec78b38adb1e16663d4717d2e69aa260eb2b62bd8f09cafab39730b50d717d30c9d1d62bd772fdab))
(br 157
(k 8 15 0x2ae386302d586746f95ebd8bbb3233e3565e5a72aebe815e59af62f6bbb3606ad9d2757b2faaface21e59c1d25dd675f5970abb2e1692fa5995717d6ec33cdf59d8b02ccaf0bd9974e57d17d37c69cb52beb3b0a19357cab8af9a72ae5f8b4b761e20af51c15e37d9d6856959c35aa39351353c4d29d2197316af8b38d5abeb49b6b685e413e7493abe8749be58c1d2beb4a2f25dccd8cbafa8786d86ad6d59d6956c32ed08a384cae27487492a33e5ec5e4b8aae898a3861539685670cc93a2e2788b39131ab3a53905f8951d25a932be81a44093a24464cc59970a9b2e4e97b35658c8536d55)
(br 163
(br 173
(k 8 14 0x3ac274b90be93a08513a6f84ea1e332bfb824d8d709b1ae488bea6a1792f6cf89d26a5fc4282dc61a322bc1c2d8afa5a5671692fa5a8f20579a6bd89f0992d4950aab1e31eb48cdaf22d2336bc9810b55f4bf89f09d1a62d4af0ce96963d6d26c67c16ac097966c2d57d1a55fc2d58f0b1b3631ebe8c7b562fa66d7f1bc336bc8bca3235ab490af28c78beafe5b4bca6a8984d837a3cb520b53823c81a4e11de4eb620b54d4cb9c1664356535c16057d0af186788d8999554e9)
(k 8 17 0x6c56f05c96f26ac9af25b41d65a8b6b3633610a16acd83e9934d42d49b1fc10acd86d88b4d49f09b1663793a2723a4758b684e5bf16a344619352ac7585aadecd95ebf8aa8be9a53866a419d8f116bfb561bb4646ed6d0cd8cda2636d195fc32e5fc9b09b1a6908cc863d99274d5a261560b52749b3a55554c5f427289b365b56302722d5131660fa22caf214bbb3631e2262bc2bc8b2147997764d670336bc99530aa6ab223208d2bc6f89d156be82bcbbad2186af97d1ac15ebb82bc7b1d2619632cd6702bd675a56d171074ae2579695557b))
(br 139
(k 7 13 0xf21556646515531e488cdada26a19916a13a6fafebe85f8df15e5b58f16d5bd131992aa2aad082fe56b326c57d59c2f64882657d274b69b609b62c464aa97d17d59d7b0c317d44d5b17d2b6554db18b326ac832a898bc96532a0f2be9a162dbd15964c8b12122659cdd8c59b62f25b4b3af60b52cac596766cd302d57f44cc986db165659955c57c5fd191772de15f62d2155553)
(k 8 15 0x136554db37615563ca779c3a49519e16d2e66dade2de63cbb8c7b32ad86756d48416ab78214a10f22d59901d6d8bce56d8f0afb9ec596f0664c7b9e26aadbce5bd7f0bf9792d2deb2e16d5a4aa97335ed591632e362c7875ade5fc6acb797f0f165c9b15518f362af96ab1856ccb8acade2b627c1324faf25ccb78a72f6c7a32332af8d88adafe57c6c56f5549d44c36c62c6d8df9a15ec37a2aae792614efd85cb2e5bc2fe3d8d313e29d7b0a764d8f1a510aad85f48cab619956d550db57c5f469af64d863daf2be5cd5344d57))))))
(br 153
(br 166
(br 173
(k 7 12 0xe9695bf3563565f8d5a1e06b18624c3d95ecfaee17d5b56f08793a25c5f8eb09d1731ab644911a51e45f422646ae63823c2468f08a9445915b4af63c0d1694d4ada5e42f657857b3e09ab9a3456d2f21c216e57af6c7b2209a8f2c7afade816ebb8cfa6ac897d1a75bd75)
(k 8 17 0x34a5f4695853222debd8d283ada71c2b78caaf6579ab27e2f6ba80f6bd95eb4ae61c15bca98b7af65a57913f18f1132f6be8bead2b797717d31eba82bd7731e36a0785951a2c795ec89755ed5950c5ccc283ad471475ed9119d5bccf98b0b7af64d42de35a97ae63ac458b9af6a3b3632217e578489d21d2d585cd9167c5a487aeabb86bc57a8e1915ccb10bda26226cdade17b5bcbf03c95e2a44ea5e33e1862e6cf97ebbafa1c208d5cc22c5588d6443563c9d25a4af0b995e23ceb09708d0690966b4c28f22f63c2c58d15a4af1692441e44897615e54c9d1529784c4eb27e5cc2fabb97b2e65a4af2fc10ac8830ac8b563c9730e15a46883c952ba84442ad730691224693a191234af2ea2de15eb9ad26ad1363d6d))
(br 182
(br 169
(k 7 10 0x6a8c89620ab4fc4582d4aab26cc8c98ab274e90dcb7a31e23437cbc962c884e9d2ce84fd9d0b726a444c319d13a6b863d8b3acbf06b0e62ce1c2c7b162d2645771911de1bec598635c38e6bcc597731ec89d6ba82742dce122c13ac595618b6f4c318f3ac31e2758b0ab2a462ceb5d52f)
(k 8 15 0xd698f6745cd2f18f25e25ebdb7635a35abd9775d46ecbaa2617751cb8825c57b166acd7b1e2864442f6cf86cd976acc789d97b176cca7239e2f2bbb3abe86ac5ecc5a22d68445430d596637d391ab2eece81ded5a76bcafa28664d711ad316c78c589d97b51c316bbb660bf15e6fafa22264d710a1b56c791ac885787859d3325d58b059af663cdda8e15e179675ab1bb63c15eceb160f22d5995f463c31ed595e64cbaaeeb4ace02448d1aab78469691ad665731d2372ba82358b59c3a464d672ead5b1e0ba9566ac75b1e356bda8e1912f6664b9a72be86ace95c55516f027457b229a82bd914457717732613a6659d09d4457d0af16e67c126578d622c2dc11a3d95e0b7674c991619f234b489cb5649a2608f44c4449a95e15e5c857976748164b70af19367cdd92615e64c8b0af2ed6709308b2bc2bd9d0812e67597ec78645775d55b))
(br 190
(br 204
(k 7 13 0x274c281ecaf0af1130792bc7b2743bc2bdbf2cc2bc2cc6193a6f843cb515e15e4e9561420ee235393b213acea7618608d5ecaf2ed670578bf45c5646fd7517517e6faee09d1bebbb4e0f32ee6edbf21e19730cdf59c2fcf79771f23ac1f24ea26c7ab62ea31e564ad8dc9b11e6675671bf1e64c97527454aaa1622b233ab391a1741025795a5d42b6888b3aea5a8588ad2a569)
(k 8 16 0x25e1913026a47993abd98f1be1be1e6579b333e1e65db760af2cc4e4dd93a37d3b59c1734e4af1111854e49d0d6ae6baab215e2744e5ab16f2ced88d5aeaaa82fd730ba8d993a5593b176b386897509d1b43cab21ab2224e8b3aeaad8bd94306197737abd93b176b389c9b1554ad806f274ef0c34bcc7aced583796932e5dca197318f564aa8bbab6ba8f6ed833e73d3b13930235257af60d9b3a67cc88bb976bd8ab5d42cc2857917707b2ac9d0598c895e9c85789d6753b0af63dab59c2ce6c5ab15208b5bc4e4d8ace2ce978bf73c0f96e5ab5d45ec6ecbd9ab59cf3555af16f06c5736549d15e2722d48d17b5d41734e4af05c8f2ba82eaf0911124615391736049d5645e45dd435a4a7))
(br 206
(k 8 14 0x1530c5aa619151dad05797e5d57708b1524fc122b495eca857b1eb386f830c57a6abc98f1795cc6656956c63ccb9471735bc302b9a325dc31eb999950c2f60f6bb98f2b2245190dcb5a354122b9b2a508bb8bdb2a62d9159c18b59c29d75464316b3b22a98ba81c1565995dd7317b0bb8f6ca8bc977332332baa6ac88dc9d2ad8ac8bd8acae65bc2042eaead68a98b98ba97b54d993543c25cc5bdc12046c44892a2a46c5852f6caaaa4e82fc5a4cf913614c8ab61472bc4ec579be116176614ad95ec789c9af14766446491275670c58ab1d6b99bd09d2ce56d6f05395ebb8c2ad209159d3f01e44e97356d7715b5a416663c6fad2274c8aceccab21660bf2723684092f17e244852bc6149c84896f6446149cab24e84e8951670df54c5cd8f2fd995548d)
(k 8 16 0x17954c2ea8c8579f52eeb481be428f116ab4b2a13a54cbb98f11ac88cc82bd996457159c5e45dc88b2266c32acc99b5a45a58f56c5ccbd8152c0b1e5dc15ec7ad226abaab61c216f56cba986a986042d8c0966356b88df6443ccbb9754642cca398f5cc664665bb1be15ec7844c8505d2a416663caf1e47b0b11730de5787927e48ad2b385bc5dcc297e3220af63d853a4069dcd44599464b9aeaad8dc8c082bd8f56c69d3b3160debd977644354c29b133230ac8a3217b51c51d8131eb9851d7337230a6a5195d567056c73c3459925ebd96f64463ce79775cc5cd8144439eca848b22ec8e919939a1e48c98517356d7556412ad8854c6f58f19151db10ca922acade31ecc8cc8b9b62645671b908d0d20de488991ab5cdb11672e654b0a31e199565935ec0816c5471b10e163d53063d53665595d555275ad)))))
(br 139
(br 190
(br 151
(k 7 11 0x5585349b66caf8d58d58af59d8b05b41acad2bc2bc9716f035b9ee98bb1e661acebd82bdab0af1592742bd6d5ec2bd750a6af62749b50c2ce1a72bcb79363d86189b22c1ec4d86e4c8b561ec26d432a4db0b3b4e5ec1e2a1b5615526c26d312ce30ddb2ec66c6d8c897930a4d898b160db62cc7a86352bd84dafe5384d87c8d15345a8a68a69365481b6d0952888678b39765e5395b563)
(br 161
(k 7 13 0x788f09992740cf58c4b8ab17635e57ace3c22ae25d67274951991631725dc2ecd71cf1994e433c4695a534af17717698ace3c82749509d1e406b254cf06f09333c4aace2b2ca95e1761a64a9ae1ab25457c7726d7504b89f06656332e3d95ead808111ac78e5b2e5789f1ed7b1650df56c2bc6f82bd6d56d8f15b55caf9362be55a2615213a2a434cb957c27426ca937cdb)
(k 8 14 0x12e13a13615f6c4c32d5130c35646c45fd633562be2266faea3d8d88ad1751be619812fc2c6548d58d5a26322b191169c2759d01e4ad44c5ec5ecc32c65f8549b6a6889b26b68458bf3620811f57506d95a5485a9761524b82b44696a578d888d1b12642ec57b3a5d47905693e2ec5f89b01e4ad59c889132bc44c2bcbf0bf37c64d5f0bf5fcc302fe409426fd1317eba8baab207b28415a4d90235c6189936c9d664664b1866cc59162745ec2ec67b1656d6717b3160bf12a8c93556d750b7af62ed590bf15b37c2748f36cc309d18b2b6ba8ad8ba96a3c9c213a56c2ecad8499b6b39592e430c58c8b18b67c62c9d09531656c254ccafeba959053b1633662cc799956c62d7f0a72b6b19b64d8e78b514e1cb1a630dcf5ec31637ebd93a6d8538538c31a6bd8f1061af65b4b504e8a715a409b6dc82fc6193a2d55b1af3a62aab79632f25fc37a6658f56c9b44d57)))
(br 170
(k 8 14 0x31e5645ed3905bcaf2045bd591c2428bb9532b61532b6ca9595bc6146aaea15b38466d3959c59d7b1991210a161563061b0a67d670db31eb782e8b513e3857506f5ec5d4cf888986bb824490bb26144c8b7b3a664baab2d693a1774e449870850cbd9ab175391991132869c8912358f0cdaf22a63a8c7b5aba82b62c6bf8cf2a6ba8e1175a10ab0ee5fcdb048b721bf13e54b4211ac897144417e2ac4b9a2332488db3556d0af97734263d63097ade5dc55d6702ed2f6c5632bec58c78ca8cf5dd430c799d55d7b18f0912fd5b17b2f25bcbf97136c33aa195b5651d)
(br 200
(br 142
(k 6 12 0xd597b17b2bcaf82bd6717b2ed6327e15e2cebb8d0af61b659571179050b4259c6dae25dc534b8b1eb18b88b8b1eaf85347914d2455950c564244408b576d5b)
(br 166
(k 8 12 0x12a2ea3c88888d2bd5b05895f6ac15eac96d5ec19ec7aeaa18bb97522656d5718b4fc58c1751e448abe58d43026c791325d8af56c1b433cd59531e426a3c91ab6b5226258c564242baac618f5d55f1632eabba8626a18f58c4d57576c1865ed7555c57ab6508b697f19b17f1a15b4bcb16ab85e4b6b169f8c59ab2c6af876c9aafe122af8c79635b418654aaead88895b0a9222b6aa64583c5430ab66c57c699572dac58c79432ec35657888986ad8444af186bd834d7b2c62f6adab235656c5d8d5854ab6618d736d67)
(br 182
(k 8 16 0xaf0924e42be58cb8902444ad1111574e58f0f490248468b3a4682354332615a444baab619e4442c4244bf235574d408133cd593507936c8895a10aceaca0d226a488689110ada269a91a6a816727eceb1e46850dab33ab286756536c1723c8c78ad8cf2b46f3666a82bd3915288819ec58b955ca1866d7533a1b77857956d351b427c4685585c9260be55c9f9532c64d9a612f27e4d86fc9b55ca986dac644cad8b925c17e4bc9b12f64cbb1bf09f8be5c91309b35ca9067aea4e4b504695625c1e4b19762a45a8e10a935d6709315b27c54c2356326c348e122c5d)
(k 7 13 0x2b2ad85bd9b3165ecadace2ea2f2ad87086d93644d572be0a92bc6a8caaf2b382b6d8a6a3442ececb323c56503c9aa5c40796647883c96ab891a081122ab822d532a450c5097958c5e55b0579523c448ace6146ccbd9435c5956f456c2a6a18db5c4186b88ad95eb38cc854a62352a19852b6b1863c9a8f231e578e11321b6688369e231e36c59d6f245656b4ad))))
(br 140
(k 8 14 0x15914d2b2bc8898cf2b20bcba659467b1616f44c5faf62ea5d86758b2f6acafe2b266c66d6514d2b2bd83f976b3aae1815fc12eb3b0a13a156b3aea136336b384ea26bc862c9d56553056a260f163da93025dc58d790ab1b65ec2744bb02b388e8bca9a36aceab210227cb28b395e18f29c4f86795932a57af61766b84f9651ab5eca993609d26ce15d5431991a15d45d5790c08c09225641ed7516717eccb5a4e863c9109156463d57474356bc8b29851772be5fd7576c6a4d08d0af2ab8af5355b)
(k 8 14 0x7d09f174d98a694314d59cab95b63c56d3508d0812ced08b296311356c56d670b19365d55763c56c67d574d56d13f2865bcab9670af56c59ca98a19575b5b305d102d095a19964cba8ba89d1b663cac91d59c31eada9a35607093a3c8a111aadb3a3165ec4e91d175332ad94d6140ac9852759956c6ac33accab6ba9632aebf85bd5309b58c594df9972de2ec708bf96ac58ba98b13f2fdab1ab16244c5fab629a3263c93936d6d06cd975d433abab2663c1c2acb1635231e2cac5a9a05d2749c8e11e2ce8d5a3ac086d91d0c7a3a5aae21936fc62c5c9761365d4b3b562eaad8888b936d6d50d5f)))))
(br 188
(br 166
(br 159
(k 6 10 0x1d662c2ed7f63cb696716718f5b5ab0b117336cac8c5ade59d9b1692e666c5cd8f2cea182a4db162316708dd98b2fe2eacd9ab2de4d8b995717529c6456d3ad53)
(k 8 15 0x58b7a13a6d8c88e92ced58c796f0b9ade4e86786d8c30c34d56f13163dab44c6843ac5cd131f2c78c28d159c5ccb39522323c42269ab22bfaea26a30cbb8d734c1b634e899755bc34c2de9a9a92faca8ba89d3e42b6578a933c44c74b56c7835ca915eb38be89312e0932bc549625645bcdb345430db062cbab22a995b18f1f2bd9732fa89aae1730e15bc22c344b99a65d56766c5fc73d7318526abab7632234c748db0d130aac81a661b4266c34c57b3eb38345692e6baaf60a9644cd85eca96f463c5b49aaea458b68b6b3e0c33a57b2bc1914d59f061b3eb384889b63c578cfaf669ab6a38b386eccdb1e59c336a9ade36ec5ada39eb98db96f1752dec7868b56a182a44eb722ce15ee085789113a68b2215215e689e20a90a9345750a70f91a2a38b72bd695ed2f))
(br 142
(br 151
(k 7 13 0x27e2b45ec6c563163554b481e6b99a22f663cc88b9aaa9092303864422d69167595ab32662c51d8f2f62ce31e5ecb393ab98c88c88d9afa64c6cd9b59cbdac617359d3f76c5ecb98c88b39ab5cc9d1712f6176b3ac64fdaf)
(k 8 14 0x1b6b28adb1e232ac832666521322b98ce8ab59c1a2ac8332c9aaa675215ec30a3455956c674b98aa9672142155b19315a36242ac66da8e1954849f9670bdaaa5ccdb55c55c664abaaa2feb186853f56c0a9675e910233acc8beae22fa23265cd9aae1a12049116e5face15a0ad1e4674a96644e859cadb4e4885699d29c1aaaa97b2ceab9b69d833c9904eb221dc37d670911525c9b6362326bb9970d313a5cd57057aaab7857ace58d210d10cf4855950c2b25958f06db26332c58c7af6ab9731431575ed672c60d355c688a956c1695fd990b7102578cc9711e46ccd0aae1a24e84eafa9d80ba548b7936ce86989b13a4c84d8911a26a8c78e78ccafecd96f2c6378b385396f614c78cab3232a5fc5a4af2de458ca98f2d48551d13))
(br 182
(br 86
(k 7 16 0x2bc5a53f63c2d23a8d551c1863c9b613b59d7d0751390ad98622c7915b27650d995f4488b50bebaa788978b19ab6444eca1b3613b59d7d0fab22ccaca0c31e41e57d0af1364289117d3c45aad24085a8b1048b22b2897afa36cd10c88f20c35942c640afa78ae20c317e17430c9d98b4bc26cb485d36c4bc6d8d2be85a86d99f5f41e52f17e5a4752a454c56c56d4328e1c22ea2de4593637c5a85bd7530d536441b6a19475f535)
(br 78
(k 6 11 0x1e4cc9022c637ab3a726743326f8beaaa2d43c2beb82116d58ba0da147644aa9a26a83a49cafa5c85a8d51751aaaaaa60a98cdbaaba8618516746ab2210f33aa9b725f535)
(br 46
(k 8 14 0x66c54c2d2a9aea2d29d8f213650c36d4714744cd309b2fa28e5f4a958c2cac8854ad29f83c8ba9722ca5f5630c8a769f9761a61362e4e90f917d2d29cac61361368995b077555322c7a863662a6c7a5e2b62d2cca8e18b54d355d426cc89694fcb51990da2d42d24292119c2d49aaea16366454ca3aea54844c8105a9365885a8852e454ca39132a4d30c789b5a53f37c19754cc595728e0b5152cc8bfb569d8e61994ecb78ccac619b51d5b2ae31e9785a8ab8e91e46445aaea3c43c4d554c64432287aa61aab4a7e4d826aba8e92d45545551326a272be952152484f11f413f5d49c93513b5f4a91351365d851c9aaea5a9ae03c9d25d4b503e5692d4be9623324d4853848b)
(k 8 15 0xa91620b116326cf109b18629c348e116a3c9d23562c65dc2bc384898af22cb159d390b505a9d23c8488b518f4e5552d235235658c699d2be82a57d27ece8ea3566746759b022cb159d7d1536456516918f6e57507916a272be8ce93f2ea2eaa9b229a87882bc2bc9b22c1ccf12c45c8aa8f134419122d35244d50588b88f21b43c4d13549a86aaca26a9c8b399d1390b13c43ca2636c4e52f5f42424d47c8459625a8348f23c4e90a99351d44d4d55d47d))))
(br 190
(br 78
(k 7 11 0x6559918b63c59c36d8f06face102c7840ade8995919918f3e4e950c332226b195964c5bc44d632cecd859c64d592ac6649a98f36c264eb5cc64cbf99d1912ced88d8877b32749a556d471631bd0f6b387096755c1866d8bf2b455cb39322b256cab9996740f240840b3274a761855cc44c73c578b3b0ab998f18f50dab1675bcac8b9830db3176b39a558d2f)
(k 8 14 0x9a8a38459b658c67c790b11390ba2647959c0f6b3a5e5482e8458f215727256cb3b62174b12d42e24d44bc8b6c43c82c5650f2cc9393a4344549713c410226d2f08b17e4bc19956cdb26ca904d9526989795e1b64ecab8b18b19522ce2ed3b30c5bd430a92e226d2f15b14706f4ed671674bcaf1e42a44bc1e41e4e913b2bcab8d359c810e91f42e24093617459cad8d32c4f12b44eca18e90b5286b38d596713509c99d6ac74ace9d89da8e17f6ad5b2ae45826cad06195ab3856b0a1e20b124cb53a4176d998534a50d3958c4ec5395b0b11c432229cbba765cc51d6325e50d3916714e568116d5ace0921c4b517217759cad8f27495e0db50c63ca3ab628e28eada2633aac86c54758c50cd5858b36286b18ce9ab56d670cf0e92e55734c6d))
(k 8 15 0x644508793541a2faad22ce56c2ced087d597342a997707963d691d458cad8688ab86da8656cb39522d45ec5493f1a24882a5672b6344f10db1e2b8b220bab66b397b054ace978588db50d69654153286408d1143665691696e5650d10b1132b2891078b2a1e43c5651224099906db2a54a32054d1959426c6f84d9e22b604a215672bc5cc2bc5127e08b59cf123248b2a408578b109136cd1078ace5a58502c49b54c1364ed9116f36d430e115e30c18637d912455b4d414313556cab93630cdb0ada762b66197e19559d2f2a428e3b9571670c8b1ecc9215fc5cd5906448b2848c88c9a26e553045845ae650835c70ace19944d532b28c8b90a9172dc845b222e890856c408a1baa549e91a22a63b2b3a42c8859d210b3a865ec214d10d597b59d21645e10c895214e0a214e2e94290b72ca85659115350c564bb97f46428e899435bc113464ccaa62dea193f5cc10222c284df1a76659156d352759d)))))
(br 202
(br 166
(br 104
(k 7 13 0x15b0788af169322548ac92210a4eae60af5ec6accd84eaf65585888536d6704a8db2a45b8ab8d32c44e8af56d47053af6275530f1054af6b38b995e2ce07b59d7b2743222bd7b2452f19b1cf62c62c59c3ac851e21b648ae68ca7e13a17b1b6489776443844697b5f4b485dd914843228983587b2bc15ebdad236c29ceb2145f45f459c9322236d913420d22c5692a543)
(k 8 15 0x989850db1755ecc5ace2a60b21361366d952a3ab631e44c59cb11911b6d6a8633e5ec9f85bd5b50c2faadaae2eaa9a6a286908988a9b1616366c5bceb1b62de4e97b0b7aea34d5308b1cf274baa5e55d730b9ac666c2eabfaa69f8be8beaea2ea5cd8f04a9752ee5f4b9b1e4e8bb95e3522bc6f8cf35eb18ba836c9d176b18c795e978758d3b5218f3ad730d315ebd8b4b16b78c796317562c72cc5ade9fa86538bf86dace2de55c5ed6744c55d5b05d57b3762f64e9ab59c2c46ec13a5796f6acab1d621e6d8b39755ed73050aceb184b8ba8d5962548549221b64e86d8a91d22c4788589229a8548508e1274950479222a4af56d4713117b2a413a122799755ed674bcc3))
(br 142
(k 8 14 0x914ed5b1771712eecfaaa5cc56c264568d534e9dac615b4ed57010248b422dc58ccb96a16abea7606f1ec2e8c096a24416eb490a4a8ec93ab384fc5a4d36746a85085f49b2d25495a2ce50c28e54aaa1635cc55d55040acaa194e42837ca390a4fc4fdb10c890aa189f965674344d5244db0ab9556c46a85cc5ed55674569691325482d2538ba2746ab721526c459c50965264b51470b55ccb1863d6f50c2d5671631a6ad8555992e2ab90a898b18be9650d88915957350c2d5691433165fc2bc6149d5cc2a571063cb990a615b11aab1aaa0f6214b18b49221912642c6e7bb25a84c8f31aa4e9b959d2f1552f615e3722d4bdaaab984e8af1735552f04c8d5554b9ac62aa5ec5ed4755c16ab18c79732e20f634257aeeaa96750d21)
(br 190
(br 78
(k 8 18 0x56c7c85ed736cc4d81b6dd8dfaf6b999b06c57359d130b39853323cd735645eccc84cb62aa8508d2a26b189a8204254ef0d25fcc31a237d751b60db16a4095a33a5d45d0b53a44cab6a38c78132c2aaab997b1851a20ca2c63cc548f661ace9783d8e91322f63a44e599132675552b69d8b786d952152c78bd92a3e463cb50b1b1e31eab8c7ab212a564f32ee6885658f37c2ae5a85aa2636d3518f2aa18f55cd3ab65dd990c7b2215e6f82bcd16a4204b559d43)
(k 8 15 0x89825e4da8654ac61632a55712f09910244cb50812bd670899020d333230cdb15e54ab615527655cb18950ab9162ea262aa15ab38950ba97850c8992f20420571075345751d22d239a2b6e0ac61a9382b1aae58855cad962061aae4aace276664b18b1a8615b2f6a39575d4db058d8f5541863d8af59d2f2a47d0b1889a86102aaa722b45c4cc9323622b56723455c979390c316a344508a908b2c42a8c78a92ae3a82a430c81285632b42e858d732aa2aa9d889ab659c16a89aae0c356c9885a8af59ce91f4f1))
(br 206
(k 8 14 0x2cc5384d8af0b395b5a4df214810899e208c902898f12bcd109911915b12f2bc1bea19a64fd69204c28ada6a4884092f0d30f6102aba2613604dad28c9026d8990b48a726c5d2a427e34c5794e1132bcb309d9472bc9f8b4ab26f8539473569085bd5913b59c979210df4fc56c56cbf2422429795e2b606face409352c45ecb38bda86909a6488ac897ae655c4fc13c8b1a6b395b3c48d1670604c32840e129cbb942e6829d750c3615b95cc59c12aa181c25389550d5308124237d6709a986ad89a8bd95b0c359c9abc260430c68a4228aea302acb2228e50c2a64bccfbb2b98bbafe31eab8a997756c362b98d5a8e56c9db0a1210e96c42e97f13b5ddbd1ab64430c689c2b3856c778e09736cdb128625ecb8205b119b2b6489c2b784ec0812a5bd7059105394773cf09bd6e57b5549d)
(br 214
(br 78
(k 8 18 0x1b12eab38c097b0a9362604e797b59c14756db158c2b6bf8749226055915b17b564b3a86c88d49470a3942b386cc70b9aa986446445ab624fd670b3b56a9b0a35236c5f8cca263a55b0a10bb1b616aa3ace17f51d5b6042fe65cbaa8e0e93b2e79754bc63c68a8656d595cc1864c8548a185fb624084d826c57ade58cbb953142ec8a99430db102d89522867094e11a6880e6d89d64c90a3541595ed471475cc5bc59dcf0b5152dca5e17b59d774440492e64085d0f0ab22e6d88d25389d9471c26f8993a555)
(k 8 14 0x26c5d858c692bc2bcd1024b2228e1b6dfad2322c58b4ae215e26ca137c18617126cbaaa66d850cdb58c50c4c430d5b2e66dad206f30d670af2fc0d35ec10423d7b1ec691022324c829d532b64f8b497514e1424d8ba899522f65bcb996319159c2fc6d8a3af60b1986b3a5e1b6a1ad22a659cb995b60436c5cd531a228669d3b1b91a2978a1a7eb2922165204a396305985d95b58c811526184292f344f117318f2c6c88e90e956c50c22d532d22b6b18a9ae68984085d52f30c2a51308b3842dc205712bc3840d657a26244d159cb5))
(k 7 12 0x3826e4689992320d1644345390d13c57509116a3c5850850a1967214d116a16723225ecb97b0db50c8124444cb3b32162c2ad23220df1a5695c40c35c4ad9b615b16f50cdb5a40b7a864d9b6ba8dc89f97e175671673162a64d8b4a869783a8ba85d4656448109b5a45a45d44ca9))))))
(br 111
(br 230
(br 161
(k 7 14 0x15f2de13ec7a26126578a98a12fa31e54d132ea17524c409d22da5bca9a4211a5f5590bbb363b8ac95b5a49b0b50b50b52c57517d2265485b48d27429d59175484eb0c9afa2bec5874aee9d8af89fad22be5489d069abe5d42b5570b49529f826d752da4e856b2e09b2b56f54cdb)
(br 157
(k 7 14 0x6045a46d9a116d51c675592e24d57f0bf93a58d7d06ed475b577074ada5c4cc93f62c5fcbb83269fadaaf9636142bebe9692da62c2fa51c9b09d3a45a4b1ab2bf97119f1d2bbaaa0ad59433256ad260468444d9b34e1aac5ada15e58c2444eb32bb84e9995f55b)
(k 8 16 0x36d5b062d6936c3166db222b6ba8e95b45c436c5b58b069ada5f55b16d274bab1e2fe0cc9162758f09d5fcba8dbab6b68b4b2ea982b5531a62a6ba89d1d63822e45b55356cc58bab36b7862d6d2fe2de1a72feb699717f56d990d3ab65bd7554d5f17d18f5fc65d530af99b1eb3b6c7b2e5bd6d17d56d6344c1b6b68488dfada16d1bc5a49b2b2b7b162d2322a98ba9695b5310db0348912da0ce25c9d36c9b0af2fd5b4fc26cba8588458e95b5630baada54ceb056ad25542fa645631632d2ddada04d95a98b262aabf9b62fe2bc58c5b4b92d216d13f5a49b6043ac274c3172be8275995fcdb0af1a6bb82745093627e549595d4199614b6977244615630912bc5b57516a17f534b48a6aea548549755f4b156d47)))
(br 216
(k 8 14 0x18b604b29992e25f455463d6727463d751670619775541b68998b59dad113316113275556741b6b3a9aa98aa8c78aaaa689ac634a191674de8e90ad34c70d7554c2757d56c5dccd89b09b26a5f4ad1ad0cd97756d7d24c5f4db1211b68e8bea9a2ce5f4204db274604336afaea26a485771990eb2b63a5775f436d6776c5bc5bd7d3160eb2b6588c8a42bb8b78beab633d8f15b336b38dea18758b39971d6b18694cbac65fcaa96736c2be6442b4e9614c084e8bfb761773a4b1b22be8bb8b159c27419b5f4c0986698be97f17f275990e0afab19b610236c5f4b15d55b51c59c15e36d6762c98831ea696217229ab49b659d430e917e17e46816a7484f9b64d9651692bcad56d3f)
(br 157
(k 8 12 0xbb8685775b415abd96d5fc5fc2746755959cb89650d69772f64eaaa2ee57c28e57afe302b3adae78ad8c2ace62c6945b55532236e565695fc1a15557f2b60912dad0ace2d2a39592bc5dcb68aaafe2b6c28bdab24eb7a1625642fd1d0db17eb68204912b436ca907090a2a42fc5b4b1234385671692ce8e8bf8b6ad22d226abfab60feb395a4585a56d113474644b495a578d09472b617f51d670ad57c5fcad8e95dc59c3a4e15649d6640d662d6715f64c316b696956d3f)
(k 8 17 0xc598f56c56d5f1b31b6b38adb362dac98b88bf93a2da2aabd9a62fa5b48897f664644594d32fa2225fd9956c1725f57b0cc93656d7f5d49faae29a6ecba9690cca322bd7f0c8aeac285dcb305fd912fa5a45895e13a1592444e95e618d6b381d2d693a1d2cc9752da5f55509b17227c2da5c8b6ad25f4bf9b61367584faee1a617f2b42657d36cc316d29a332be95e09b27c408db0c09b65c9695d40de6197705f49d11e3d95eb384684e8e92bc6657d17d2e5590db0459362597709b3ac5785697d30cb156d4702ccbb9691ac2cd595ec29c5a46b0b48d618f1ad7b12c66457ab606b12db326c11aab8275571fcad8af166cd8b695f113162be8cc8af27e468acad2758322b69720912b5690b4952be89d36d43))))
(br 104
(br 216
(k 8 17 0xdb11a1b6568a980ab63cad1752745bd4d54d73065cd5916a98ab9b6b38588b2aaead8b9967162bea261b65a42a45f4c89b61ad614b8857c34d8f5359104eb222c57d0afafa5a4b544c322a6a425d5730b1089aa666c2c4698e11772bc2bcbe93ab99562c634c6449d36d6705cd9d4846d91d2faaa83cc579771775f45f4b16442bce117d2ea2c4b556d4719d2ce30a8e85ccb1b22173644b4b1632259d8553462c6ac6ad672eab9836d7358d7d06a8355856b49d054891614b8a3a5d4139274549863ad7d18b2bd554bc5d45882be644b4b16a68db59c31e3accd84289d384b2a9a4757319d23aada7e1651c21cc29a589772bc57c78a2655831eb994e2ac14e5a90212f58c97040afa4e8b48b4afa579d60b523c5885892e16a5b8b29692fa57ab609d29a4759115f4e45f56536d43)
(br 187
(k 6 13 0x1211c2a184e95e558c881ad912bc474ba84aafaaa8bf1475b450c50c554b497d2863595eb395f5ec29ca39d62f650d570ac89112a57ab612a2fd3b)
(br 121
(k 6 10 0x2e62eaad85d58f50c9d855a7e0b69165a8d31525885d4c88b48b32d4e10aa967274c31522ce1164fd6d2442fab69693ad2f0eb0814ecbf)
(br 88
(k 6 12 0x29a908a68af02bc4b534b49d61f48503aad25348c822d4d644a905390a66429d3f1a6468ad0b89910ab2bccc9522e62a48b06d34d7d17d17d2ca45845a2218f5f5750a39992b634d39234b5)
(br 66
(k 7 13 0x6d81ecb32bc0f634dad116235130c8ab2554ba93a0af204708124af35a4e85392113a2262ae759662dc5f91ace82b4811c24441669791317e3a88988b2b65b8645131d66d825cb33542dc4bd8f2426445f857a223226daca1022aa6a93a02fceb1643491614e6993f0eb2748d5b456428e578b31a6bd857a860d307b2bd7b44c5ec5ed432e62f6a39d61734bc66d672be2b23ad4362c2dc578bf56d4d)
(k 8 14 0x4bc9d8baa8e4fd6d1ab02bc898f62cd7b17b36c30c6d8b48b4ada4597562d2f09c93a15ab4a7655c15a9d8db4fd6716f0db63c5d4a6875b1e31e578baad215ecdaf61b6c5a8605f274578a18af5f45349103592e2a430c9d07b1164884e9112bd2f02752f564644ac97b51cb6a4205f22c2dc698fe0d3234a707f2fecc82884b17d2da4093a2f65ccb28bfab2122a695e8983549d0992a4db18b2e62de186b9967274244af17f2da9d8bd93b55cbf18b0db057afabdace06b2faaa96d06b59d4709506b242bd86ac8b09d15ebda5e2b2758db5cc17f44d7b1d62e6cdaae1d69f864475af615e35675b1e25ecd875b1636d4305989d5fc664b6b165ed3b1bdcf))))))
(k 8 14 0x5f436d5f0db5cc29ab381e567152568535672742546daaa35a614ba9550c293a468458b513a56862d675351354c13a5bd8b0beb0a35a3166157d5542aabe9655fd630b193a5bcba93154c13ace8aa95f1b32be4e85d8e785d9e6d6ac62aab8afa2fa2ec6d9714746154d5cc54c4445d9630c893ac591a1af1b662c9d16f356dd8c8ac6be8c29910db31658d7d535674bc54cb78b7abead8b795f04db265fc64d7d5542facdace177554274b391a26206d2ac6dace56aa61672ee5d5910d6aeacb8d59671d6c2ac60955d4b385696223a2bc5882bd675f46eccda9a1325f49d0d691a13abe8d6a9a798274589211d20e24a95ebb9562fa2c45f49d0b1534db12117d5d4a69d6b98ab85488d2facc8ba9d234cf3844c58b5a3cebe91d1c4d282c4f112e2ea6aca90afb5659c5d4c2b3e6986fdab2bd4d18558c16aaf8bfafa2be478cf97f2bc3327084096a4a838657b7e11ecf857afe57d6715f36c9d56d47))))))))
(br 142
(br 106
(br 111
(k 6 13 0x13d2ce1a226c2fd551722d55762c2cc568b95ec0d35bd3f58c24cac84f58b4fd5f1590af2b22ad7b0af96a2449b1592e46da864ec2be9d8db08c95e26c4f4b915a1554846cc555954f4b35ed47)
(br 104
(k 7 13 0x1bc8c8ac80d637b220de51d195ec9d8c8ab65787797309357cbf2744882452f2761222f656c6f09117b51d772765784647086f274b30bb92a5baaa2aa4ec10eaa9c25ccad8aaaf606b554b9a863225d4c6abe0b71bc57c93524b5)
(k 8 15 0x9f89f8912bd4313aac85555934c12e2b54324c322ad869af6a382b24e8af614564bb17e8c816eb98fa06d59cad2925c42dca397b057a425d469b1e28e2dcd0b325242dd71554b50ccae62e62dc9118b2ce9f8acab62b24bd6322655c9d87083859b2cc558d315a13a5b8cc9212d54722c24228ed29912442424c8b9122428aa8a13224e8a389e8ad644a48bd8ad322385672ae56c10a4c8a184b93656c9793b12151ca109728e17eb9922aa8b8ad25ab2a2be1b616eb3a7630a1c12bc44d7909b56d690ad845b265b8ad9a611364caf2ee2f2bdaaaa3817eb4ab618557c1e6e0ad2b3a7eae85c8ad17e0af15a2459b1191a6c584d96a16a62d432f617ead8db1bcaf85a85096625c244bb08b1765685d84897e4e8ab89d0be2fc9b18b2ba2bc4b816ab49c234c2b636a325685a8a195b2bd7b1bc2e4db63d17)))
(br 112
(br 90
(k 8 14 0x1672e612abe831645ca3ace5cd9955459d690795e40cf665550be845d7d62cd31ad30d3d6c4710c7b62684c0827ed7afe2844fd8b5a456d951632be59470434d8b0d350cbc8d156d91051afa12a28cccaca17d4ecad94730c30cab04a9865b8619720a18491bcaf33d670f30c5ae616f62cc32c65a46f1369795a0ab8b9a862f29d8ca97951d6725e6790a07cb6aa18c0a7a2d236a7cace2f22d231ebc9f26c5550c0bfa4a82b65a517555ad0a18d719416626c715540a930d670c3204ad1b1255991553426c4c88684b9b1ebc879ab60ca856b62a195b64410256d915e56534575)
(k 8 16 0xaf30c6792215230c870a11869e82bc689222ce4bca39865188b84984d823cf317526d5b5f45e4d884084094656a7615b4f46141e429ca35d459cad95a3783c8aa9464da8e0b7342b395f28e97856c4da8ea698618155c30d630df1572be8b8b1b2aba8baab62ea30c8734c2eed085cb1e0ad50d7d14d037977464ad2ea18559ca6b221435d55528c554186aa975051d6729a618af6446f4bcd12745d4ab9431471166786556f054aceb49552be13a2dd7317530a29a2ce56b2a2c656c9b51c2b53b30c5d45d4af1755f42eabe9720a6a32b39221461bf31e57ace554102be830a9a4e8d88ca8c2bab2215a554a934430c5f4af830c712bc5993a186548b90611b130a48869ad22a4ad45c5f4b48b4a9aae92a29a0698de5482a4c30a9345670cf1692a52f2b4344d089e82b6c2a7a618aaa5ed88b92748d0df0a39421692ce4a8284af28c9795a1be5c99e2dc85))
(br 104
(br 90
(k 7 10 0x1652fa2ee2f257cb2afa17d254a1ae635aad89d8a4a5e3325f4a3a42aab620ca97950c5f57b2beb384fccc8c895ea18d31912dcafaca568554c897d50c5b95f0a916e5ecafbe2286322bb95f56c5cc362d4999322a195b59575)
(br 78
(k 8 14 0x2ea30cb98de11a18637afa36c172a18619de2aa144d31b133229a30a3218515f48499234464af8578c35342cc8d0c59107529a69c22c9919b1190b34fc97b162329d857a86286b98de1d619f2fca3a76bb81bc0d4934645257d2e60995f53b63457cb188cae659c5ccb3a7e1722bd431471772b53b644471630565194fc8bb161562ce5dcaf1d6a1815ebb9751d636d7351c362408a39329d8e61021912046f0d08812f2102aca32102465910af22e51d555d428e2ae56ca38de28812c512ac46438859d191e656902e2844c2bc6f146e293228e69456c51d67644122b39915654d0ad36d7b)
(k 7 15 0x28c458d31430758ab50d912bc2fc5dcaf16eaa8594ad14d16e19111e32aa18d2578ad063c871b625422ca32b4810c8ace4c8a68ea199254bc9591f5190715549106448c946488489a64688c8db047a322fab394306da32b995f09dafa2320f6b388cab6378c69b6d392a06f264baaaa2fa16e16ea6b4e1cc8d0d092a0ad14637a325542fa5691a15a554db5eca9)))
(k 6 10 0x465b1614bc8d88d8ab6be93a0db2324e9692141196c45f5952f24eaea1be2648d05cd430555d4af85e5472a4cf17530c264132c795f2ae132a3866463d795548544c51c554da8caae6136afa8656d7534cb5))))
(br 106
(br 174
(br 170
(k 8 14 0x122056c5ba264d874a765a85b97e2cc5dac61de2cc2cc9b0951365b826d6d2be5d854c9d92222651c9dabe0b71363325251324474ada5a81d2cc9691744285a91a2542dc913848b18f28e11e1d24d854c5d19351c499422264c96a2ec28e4896e6986ecb70b30b3284558348910c696a5096e16d63c2d55f2f65fa260bf11a4882d445922184b713b2eeaf9ae06f12118d44cb528e2ac5bcb70b74ec4ecbb2440ee126af85f86f164b515617e4ecb316e27631ebc863d791bd7b2849b06c4b33324a81bd4708b2dc185791562d4e909d9662dd3d3849d09b03797b055a265bb1e9997704eace9d84cdab1ad2f226c79af64ec5ed9b074936ad84a97b09d3a57751caf)
(br 180
(k 8 13 0x1791b630a89844d9927e19b6649f97eb689d8d8b169e85c857cadb164ec16657af69e9590b32da31e51cb72be2b669a26089b3ac78bda7a27ac288985aaa6bc87155f2de5b58b0d315e19b1428996aad9360359a2578a697b19763c950d12d414d2dc7095e5083bcaf2cc0ab51c2dd3b2bc9f9721725dacefd89f9472760b916a7085c9de1472bd6d14734d670c7ada2da498b3af65f81c234dc159d593cc4cc9d8ce863cc595e5ed3305baf215edd8df4ec37cd359d77)
(br 175
(k 8 15 0xb962c2f6bf9851b622616a16a7091636d8b73c226508c59632e42d4e10b52c6bd8899e2c684e8bd97f2845fc791e22f654cb50f16140795c53f13f2745bcf162c9b1632f666d490db1762ae89ae62a66aca38d59630e134e09334ed08b72d58b4f43a44d8bb3361353a58b6b4332c58a39d2cf869c69d8b4fcbf0b50bf96acda2634e34e3c9b6b6836c1be2d4e162d3f2ee1a6bdace2f634e6a56716728ed78a4b2e62c2f6b39776745c413abdb1a9e84e8468f14d42fc664d48bf2269a9672d4a3862da536d6d1a716d734d28b56153b)
(k 8 13 0xaf2c634215e26d8f08d51d6d09f9762cc899a617e122b6a6a0cd8f20fa5c8f10a996e63cb53a45b4a993b16d2a6c58a996f66d130b682d51322c6daa658c9fafe16d62c27ec58c5a76e7866d53276c6a7a1b64ccc5ace0b55b46957916d0b53a4d28d30912dd7756d0f0b50b70bc9d29a89a96d17ec789a9b6336b3a7e04693aa98d326a0bfa6a16e55aa65aa261a72bc31e9a85791322dcb0598d6bd8cc97b15b2bcd38f60f6bb8bb9352da5d85b49f18f2d415ebb9c25ecab09d16d63c2d48985088b2fd3517b5659b4cd73))))
(br 153
(br 182
(k 8 14 0x2e45f8bb05caea2ed690b3972234aa85c87797e51c1ac3e84997268ad25785c4ba972024c7d56cb906d172b4844c9f2b415b63c3eace44c5f91a578f208d2d227cbb1732d25c85ec368d15a45a5111732d259cb91692f65695505da5e18b63d670bf44c5247d234af24403697e2cc44cb115ade9161229f9e21626ac64cb98b995b2ce2fdab1e4332b3a320f22ce3842cecc9a28ca2218f34251dab5542fc2ce378f217e6891a2320d72fd5554c9d1ab22631e554bb82acb9b1e8985baa62c4b4b262fc15563ca997764d6703858f15e336a3ad2045a262bd8f19b156a39712344ec1ac22ce32ad534bc1a238569155059af666d6951c664b4aee08734428e4589735d535d424cad8c7ad251c63d732e4b5)
(br 166
(k 5 7 0x2b2bd96f50c2ac2ad5909d07b2bd7b03d95e16e55ad216e564ba976b985b99b0b75cd5b)
(br 198
(k 6 10 0xbb5dc15a7085798b17607b5653b4656702bd594657b04a96e15ebb97131eb98b3aa617554c3845795363c3bd790ab3362ed6f0ac99963d7b1990458bb4bcb75cd55)
(k 8 13 0x232b395b2d2bc9751773445a57116916959c5dd731e20de2ce5ed770b72f6ad9351e42b6b98c2ad2488ac8372c09af465670ad81ed5b44435d534657515b07b465851472ee2ee63d5b1776043b2ca975332234c2ab2b98332ac98f28eb981bc5cdb12dd850ccb26bd8a39535d555275ad050c550af385692e626a2b61e6b495e3c835eb395e525190b73c41dead96705594216e63c9aab6185285595cc5e4332acae6d28bb8b98278c22f6888888f627651dab59c4456f19954d190b39665bc0e166cb35cc55854d192fc5d859d850e15ccba96e19363c184b75ed552745245cc6e45ed7359c244bdaaac285d8af173173614bb922ac82ecb92260bf1b46892212257ad21ab59cbb8b3af65cc63cbdaaa17363cc2857af6b4b5e1675ecb98345190af5542bd7b1475cd8502c8bb1e42fc1745f96e488d15a5992359d))))
(br 139
(br 207
(k 6 11 0x16316f16363c6dada11958c1c62ed63326b6a7e2c6bd967026c4fcab13e2da5db16889350bb36cbdabe09b2ec59d9b0cd9911b6b28b78bb57c5b5a10e317633c6db1e0b517633c5f8b95b53562d57)
(br 86
(k 8 14 0x17b2bc699e23223c82fc6893a12a3ca321c250cb692216f2bc3445096a1e45ec59c95244adad230a0bba8611e4db224646d12a2b62b6368ad86d4fc4aad219e15e35838471b164583585799e22c5fab60b538cad936378d684aad2684cc98557d8f1431a61724d9b609b0e2cc8610524d32da4d8f21362d4bb050d6707958d910ccb225b55b2bc1a64d8bd89b2da5dcaf1672d5690b68e6b32b49490b3adac282cea496ac692217f2ceaf81e468a32b693a88835eb2858aeea196f16d13a122122d597503c95ecc8578bf2ea5ab22ad82e44d9621726d8d58d59365fd7507f09d56cbda26af84d81e49b5d42e4db55d35)
(br 109
(k 5 9 0x57d432ae142b19361a65c8555572fc15f244d72ec50c97)
(br 229
(k 8 14 0x1572cc5a8a693d2da54cb126c27a508ab9662d45b4af22c22657ab604da6a5892f2ec27c16a898b925e4d89789b2ec4d4b357c1362bc5c82e96213659ada1212358d0b35345b4ad97604db1e5a8b317616a90a7ac882ad650b50aa9912bd8f176ad8aa84d95b15ec8aee2dab785b56f4bc5dcc88bd8d32dab7869962a98678b50d32ea5883f976ab82acd3055d7f26c4f8d72d464cb318b2ed5f1ac4fca182bd435ec2d45caa6176ab89a8559620d625e5a9362ed5f16d0b15d42ed3d56c97)
(k 8 12 0x2ecaf0af5dc356a184dade97831eb2a86286b4857aaa15e27488acebd8275113565ed5f0b30c78e08954458b0554b534c4e8df97e0f25daf64daae09b1565ecb696a136444bf54c2bc2d49b1660b115610e5984d97216d59c4d827abe5d85dab6c78ba1362ac38cb915e1672e4578bd95326dab17b057af6a197617627a4bc5989507f2ec9b1632bd9b05ed8f162578438bb15e4dab688857d430bf98b5d5572b615f0b955c66d5b2c42c457a9a235914d497)))))
(br 111
(br 163
(k 7 13 0x4f417f32a5993a56c9e84eada5885646b0bdb7658d3d08c8645854f49d2da589360af86989d276359422c470a7a09b276589675b4b50b11365542c56d1562d49115b13b2f64e84d94d1190b5136b4ada284b10598279996557b2c62f656cb10b6afe9da7a27a59d212bc23c488b48912c4468ad05b45a5b1214c8b0a5c45ed214f4b9)
(br 157
(k 6 11 0x5f89b1721221222ac5983597e4681ecaf0912ae5f8b32b64eab21662e433e2cd592745aa7a172b68488b90bf2342356d13f2d42ccbb859afe2da67cbf2f22daad93a9a83f83f96236c678cc8db56cad)
(k 8 14 0x57c9b0910a11228985596a16a4d95a1724b82fc3965984597ec58b50db2e42e49b0d31192da34d8b2b457c2be5a831ee5b7e598d60c793a2446b1b656af61362c416d2d4589362b5991a2ada26ab82b26895b1ac0d6509620a124cb5057ab2284ab004b2bc6451363d7b1acb30ad92e5c85c8b509a89357c33250b22588598c78ab9664e855db315527ac795f2d46b07f0c58b116ac795f2b63592e4d826cb30588da2b668b1e15626c9308992610e1361a2ad926c88bb89b5a4b50b48de26c1bd671624884884eaea2ea2be56d9b2f689a6a5683224e93625c26c911752c62b4b936d430b915e11626cb109b04d8912c45f967156498489b609321c26cb115f2fc2e4db56cad08b08713610e508cdacead8db25d3f)))
(br 104
(br 87
(k 8 13 0x4641ec2dd731212b2aaa8616e9d8a394317731a56451ca1aaa55835ab61229d8a38bd8875dc5dd590bfa764fd8d1ec2f62446b0a18d63d8de4e8122b28de5a4594ca8f61196349794722c9d95b13b091255772b466c9f866d4759c5ed43089af63d8b48e10ab2f66454324451d5b53428e4ed69172085644286c7aea2c4b50ad3c45a42aa36b2248850c6f091048af637a5e122898bf0a38da58b7e12f12c3d820cbf96244d471192aa322ada2212663c1bd7f17f51d792756d)
(k 7 16 0x2ce0de97845a260bf0874fd6713f286ba8b10af91689b1a0872b421c971132ac234b702dd6944c9317915a48ada19156c1c21ac2c54722c1ad7b0bd8de51d130644e151c4bc6b4ecb30d724c286c89b62262c44380e2a396207f2c5135b44895616644c16259b22244ad1130c79ae3780de898b15b5470e124cb516d0b511a464b6a2633e36d3b2fc9d04582348b264429662442ac4996a163634a696d2dc1632dd132b4f1))
(br 188
(br 69
(k 8 18 0x2ca8c971149089ae62768c93a13a13f1c2588b734d530b70acb4a778e156c2bc4882dc464bf322a993a04895a13a765996455b4d59d097ae658c122ac9552c69d856aae1134d43845b9352b55313f15359c2cc384b71733bcd2a5e31eab84d5532ae898b39532b24d53b2758d03e9475a42ec2d2588359762e9492441f4f10bb09fb1e7888995e1622bc4d4bb24466c598af51c6d07d21424c63c97b3e06b1221f4596644b8cd826d6915313b5fc59665472921911e5711132764fca3a6a5a89a84d84fd8f2a60bb4fd352c626aa39992e226a57b223c8c88a9a6a524911713c41b43c851c6d2c448ad256854c5105aaa618f51cb12fe2c826c5970454d49119026cb11472459154c162a996a9a93ab6844d5317338451d5b1572ce30a5b4b9a7e51c51d5b0db16d2fd531b4644b9869aa651c6ad5b4d54d)
(k 8 16 0x644b48da17150ca98b38b8a8606d5549b63c18527436b1e698b984b8a48bb5cc9d15a5b8c88baae69ab1a18f18f0b10f231e49b22a186049d09334d5305f95a67c49a7e1694fc4b8934bc136c799b51cb88da038ad22e82746b04ec7926d472ce33e5f84e9690fa588b22b42aa3eae2cc8ba83c8ad9221a634e9f9990c09722c57554d914d42aaa993b5256d05fa320af4646741b4b8b22a195a1662b42a64d8b91b4d3026cc78de13aac84e9b6a18c2a32c68c88c28bb15e8c874a8615318544c6d06d2bcd353499))
(k 7 12 0x2861910a15cc2845cce159d851535242bc5c8a49362444fc9794303592256d49384ad04909138428899554244bd84e84e96ea18fa048a925691ad68a482c8b997b6641221c22e8b246aaa1c1164a484d8a15547d02dd73524ad6342e40fa588bd9425b855d910b89995ecabaaa4d8c78ad8adaeaa38a3aa609b2853f34c6441724695515ab8a86061614165913853d)))))))
(br 154
(br 90
(br 105
(k 7 13 0xa485495a15a2c55b05682b59555cad95f50c56d475f42e48b817230c8754d795b5751572a651d211472be8980dabe96528e5685e55b5b456d5d0a3adaaf8ca8b6a8eab8b68dd96d2b6aea7e1475e45e46f93f2b45cd5d54ce9)
(k 8 17 0xda2c5910af9160795b55d0a12b4574ad8ada8e579d210f54c14299ab62b64cc5b5791b4afaea0bc8bcadaa9aea162af8322508952bc2856f19123cafab64e8af85d55b1164ecd083ea72be89c91a179384578a7166b6854d1327656c4ecaf574092ad8bd95b5d4ad33c3a46784ccbcab62f267867adaba9722ba1626449d2da13a568ae933276748ad94333c56c15aa985f49d15aad81d2c8aa655d6d1532b6af986ba93f37c50c6197613a2bc22cba99e4fcbf066ce9226b985cce956c524149635732be748fa2ae5cca19330ba9c22eaad8af9573a48b0e915b574af5f4468998e1099b562bd3915f13308b136a9854cb98e25184d96270aea2a6091645792ba74ada0beab6588a984cd535b4ab8be89515f61457d6d56d75274d7))
(k 8 18 0x284852bc06a8c8478aa0911544e942618b904585088f087116c88be8c8af2284ccab64e986037d6f54c1bd5731e4d99f03f8da30cab0368c3142a999f22c2a64591762c4fc0ee1b49b37d5b34cb115b021e4daa62a66f86fb2a5891713311916f5e451c8f54caf8458bb9471422bca318b2542fa8b95f2a64388b8a123d5b30c13356cc32dc9d17921437cbc972133146509522b62f245c508509be4283d95267aea04cca35d4c315b2bc428bb05790a5f85e5910a10af5ccaf98611603fab65f8c364430ca137c910bb09f976ae8519863c85082e49110ac897d0a385bcbbaa6535432b6c897d5e42145f4a765415b5e53f22c0f2be97357454c1223223ca8e5f55b15b57cc334ce9))
(br 116
(k 7 12 0x87aa627eaf8ad97b51c63cafaca15e2c6a38a3ab621e5f5570aab1e51d53654d315f04c8438ba4d8e154c2be9f96e2b6a38c2a760cba8ead8cb97f4ec63d43654d70aa95f2faad8ada8654c10e63d430874fd8b1551475f57b17e0b126cb6a766f8708b71550ea6545b466cbd9a630a70afa17d30adc8be98526cbd8b1962afa8e4bcc3)
(br 112
(k 8 15 0x21c4bcaf9532eac5943040a8651c614a4aea2c57b062d9566cbdac614331e16d2bcad28e37ab64ec16d56d6f1652da5bd531692fab3856c97b56af859cc28ad1ab1cf2b57d6c53b0d8a5eb18cd84eb1656c5f53b55c574604ad0cf99b5f4382b195d1631a16ad852a6d78aeaaed881635f4ad6c49cb2aa389794928e54c0eaa3b0aba98605d1474444fd8b22c2a69f9570ae8bab2ab1a8e1754fcb695762c9b0c796f16f55c9b50c1812fe3d95f4449c8c287b5d46554714755c1ec3565d44e8f68b95728ebe96d56c9d9ae0ae936d88c2aea1b12be5f45697562d571750d895a444bab169f89f8af93f1115bcc793627e5588897562d5315715751c32aa3aeabd84453f02bec2ace336bea8e62db10c2a8ebaab631611762d7d1652a6bd8beb3604a9365688b9b13163588163c31e5d59117b2ae5bc35d8f5f59550cd3)
(k 6 12 0x4695e10227628e58c9fabe2a616eaf93655c9906c5632725bb2a2aeba9ae0a91364c93916e0e22f63162cc4db5e4cac62b45781eca95d432a54aae5b4c3)))))))))
(br 140
(br 106
(br 105
(br 97
(k 8 15 0x66478867a2e06ed6b0cf2ac49aee19eb9a1e65d5305dc378cf13a358db0db24d5322eb388bac646c1bebbab61e60b71e6a982ae9a88e94d385751e47e92a06b2745e4795645dc1e44e9e65f81e4448de089285593346da3e0b39124e81e44491e47cb68448753342d4990df1de4e9363146043f4604b399a0df6053d2aacc84e959067ab25ac790f11369e88f9b6c28a68cd185564898db5cc30a7e8db1811e2ac91319abc8a6a6a5083cc6790f23e30a778f227a5a9720892263343cb3236cad070b0a6044f45ed4d0cf15e798f20794f42d62bc9d03caf6a6ace7781bd6710f36cfd09b1422bc2bc5dca13bccd25547)
(br 111
(k 8 17 0x31e66c8b0316ccb1e5249aaae0baaaecd96950c0b92d2c7b362da88ac64d82ea44c62d3d2cd6f32eb580d6ab9360f6224b103daae2fca1055c9b604991352b447caf5ec1622fd7b04eb1eb192e19a23c06d1a48f2b41492b4b51811b4990a122ccf126066b1e59c59d170cd15926c1acb306d2e4334ad5dd430cc95a33e588af10e17b5dc1122cb3e358369352e42b53f236b595613f28618a428b92c41b45c9122641365f8b1172508ad04795a11215a369621362f650956669b610e15e2cc5a8c2842ada5c8ad59c5646c4bd96b614bc82b5672f23365ecb5b0ab48b4ada2f215ab69671672224eb32588c291b2de2b6c98428c297227455cb50592bd7b193322b185a457b0ab5a7a1422f25ec2e56326c569b604f4b32245b4b115b2e49b0b12742b6368691125682f6b383d96956d992aa5e4a133547)
(br 139
(k 8 14 0x65cad09b10e2925bade0d62b4cf12e18f1bc5b84d8b712ea985c8bd9c2b38db47c2d62ec67cab0b5b3e0d64a9161e24c8ad33c4d431d8f16e36d1f058ca9aea8f92e1772ca0951ad632d259ce10509c2254384ad5ac334568b70c692ab59353c4af50c614a68a6ada5a41c62aad61c6a983844aaa6332254a4ac656a7e15a5946658f12a25c13a2d4c78de79870870b169a82cccf0b93cd6b09d12e7c82844a99e7184b8a112a2b463c2cc50ad6669e2ab8558b7aa62f2226b78af66c2da322bc936b1838467ccd15ebc8cfb2e554b6857870a7e44d8503595e67d675ac69cc799b3262deb59b62ce11f26c558fe33c0dabc96d19a1422b44aace4f4af5ed47)
(br 90
(k 7 14 0xcf4f432a9eaa627aa386799a508ab17911b2a64f4b728e1565993a15628e12651c6b2848f0b38f228e9e9720cd54c3322acc8955335471b114731ea9a7a4d89e95a157156a385788906b23c23d475ac2ad53051c8b2844488f1326785ac6b23616b4f457a8e2c4930a391e27a51ca11125b9c60555474f4589362ce4f4b917e27a51cad03997e2b44d8b947cf3)
(k 8 14 0x7e96619e5f9422a613f54c898d899f09b3f4a6a8ec2831e51cfd05faa68e8f2215990708f219951d6d4d4b10f106d9fa15636c6d26c19e7e8f32bc1b479a3a4c836c9b0db19d51ca1334153153284e122c17e4c9e64e822ca38da1329a95a13d30a5b47918512a7e89f94747432c2b54319f11232d4733428e32cf11c68985682b5432e56509ea8e28e2845995628e27e32c51cb312a4381b4cd33cb104a96751cb70c2a7a2da36972181254588cc9493342c46d2b4e1028ebd9fa147274f31474f4af0ab13d0b351caf0af2b4f10f33028e8b92656b)))))
(br 171
(br 111
(k 8 15 0x3221722fc61362162185790850b33345fcbc8cdace5aca10cd10a588c796b28e56b320bfab29d812e1265fa763084ed796c58f1915dc2c4aca8e0f626c4999b0598ad9368b89363c2cc5f8935acbb867c5697e2be5985893e0ef15a5f8a12be4984393518f24c974ec11a5985ecb696a2cd3d17912e58a8ecc87c8334e10a38de19ab59122be33637843d6b17f57d132ce2be9e942cc85092e16d13515f2ee4986f28444b325f9864e80cf63d1762c26caf8cf50c30c27c30c7b035b324d91f09b38d170b533d7b11719b59430d7756c2cab786651327c5f89319e35e664c35ad750d109715912e688ad84b9a25fa760b317e68a2e1a2a3851cb318e2e4668bf3e45dc6355f5245245f8b519a6184d888a2e12ec7817e25dcd63d3b0e322212e65c9357c38d6b17951d9958c24cb6856a2e13666d5b05693eb58cd866ad6a38b69672b233456cbf4ed3f)
(br 181
(br 102
(k 7 16 0x9f8952ea047b32588bb13f2be5983f8cc91e0b1664cf2d45e42ec458b316a51c08a5a8891422da5e4b167d9904188b1792da5a88d6651b1992ea4a93e718a38ad05e4b527ce309509522ccf0254cf46ca3867ae6599c20b333c2748d93e28e12a678a393e459de0cb45c1167199727c5f8789762365d4cf52408f166cc8a4aea332a385cd992eaad9c232e56c5cd473bcc30b308d966678cb16a2fc19e4a9862e4f9)
(k 8 16 0x8da262c4ba8878c35e45d48d93f5cc19927ce31ae046ccf385751e2438a48d70ba9ae23ccf1965887897e1a26642fd9f23612661aceb68618e11753ccad0f34745ecbaa7a5a8528294bf58c06794acc8d6332cfa7611710e3c438c9f67d3f05f9e656817e798f12943ccad17235d750e35cc35c4fa3630cbb077ab259c9e9131761672b60b56653b3cc8997e0bf21ccb05f9de618a39ae13b2fc2fc598bb17527cd73e44f4142438952b24f4c31ae1865a86b9621e624c57d9728e5bcb33849d))
(br 188
(k 8 13 0x1f45687196a315532761c635c89a8e0c331c5d86193a23a3bcbf09d05fb1e458458de5886b8e31e65a845ca98529866687196a18654c9d2842ce4e8b515318f16a799772c42d4a109d16214a5a81bd8f17351c13a284c35dccd04e8cd5b5a138445664214568a6822cf32d4a506b9621842c42ee9d97e17ec79470de7985dd3b28e30cef2740a55357515a4fcf13442cc5287997713b2365ed532fc14a4e97631e5b4b50b316a669f21de06f274534f134559)
(br 139
(k 8 12 0x2848708f12e61850962196598ba8cf27a5a8664ad0a133c30cb333425c26d3d16367c6198e0b557c0c590eaf9760b6b365d93ecf86053d51c136cc8b103c93f29463d6306326cbb25c63c13ecdabe33260547334e30664b54f4b38638b331eba83c98b2c613530c4bab65f85bcad85fafeba8b10bf0ad97ec7a7a17e2cc2fd8f59c9d19929a31a21c5fa6a0439752958b16d58c4db1e5d9e619a0a53349b1661635ec2da56ab65f85999e14a4d4c30b28a49355d4a52ecf1)
(br 104
(k 7 12 0xcf5d4664b117e5a8384d717e4e82d42fc9d294a39e613b2ea07d664b117524c898bf2d45d8ba828ecc9621764389d97e798618b13842fc6189dace7793ad1824cbb16a2b427eb6975294f10c694d59c2e6af8f30b513ad097717f23a18f5fc78b3aa98c598f5357502154d13aba85cd4d6745dd8d645b1)
(k 8 18 0x66d753220f35d4bb0c5aa61f2af87cac659cb50b56042d57318118159cb989a83bc9354d7527412a4e82753b2fd7709b12a147664ef15f2eeba99a3c40aca364a88d15a284342166b6a8e7799a0a13356304a9c23e4384668ef1e63caea0cf66c3bd471992eaaf8f922c254fd12e11f1472764f9c209547cf313b43c4ec7997e1c2322a3abe09eadaa395f13b5dcef27423e274ac9e643caf9763c41475b4334b317526c56866c9f1264ec5b54738cb2b321c60cf5b5754d45dcafa922924fc2da9aaea7885d5350cda6aa18595994ecd09770b393550d8f28e798172b6ace126898b697e334f92d5a3))))))
(br 61
(br 204
(br 102
(br 68
(k 7 12 0x5b8db0de1f28794713b06721eb585ad0f0cea39de1860b35ac7c8de2347d15f0708cf94732d5f0a15cc3bc618b6b58af8f39635ac9f8de45833ca39c65a8af8c733e30c56826cb502d94a5d8b338c26caf86f1422b4db02cd5f1ac618b196b2fea39f28b82be2ca8e0b22d651c8b16a26cc313e18f2d68d9630afad69d8b39552daa39662922d44fc5a54716d56c6f2c4df)
(br 112
(k 7 12 0xf2718b30af9360a527ce316427c679422b419ebc93b22c1cd2855f27e14219e56d8f4ecdf0ad2ce58ca9826d5b15a2dd5f17b67d170adaee13a236d0abe222a99860af59c6f8718a146c50c9fae627637cef0a10c2568a9867ace56cc31731be2b437cef186dd86f86f9561162ac419c623c2c4579de254568ad9962b64ecc367d6b)
(k 8 15 0x28422c33c2e6a393b30c196b59161161bca9af2509de13f0ce4f82ad791964582ad4745c58c58c8b09f46c51d3f2e65a80ce20c5588b1f416951c7d2d45910a589c63e42d659832d6b2846841657909ead25b45b57951c0d42aa418ab134734a15acb517717b57ccf821cab05a8b24d8a51622cd4745c4a832d6b3bc54cbd8a997b5acad95f09b2ee9d9860a15e426c50a2e142619b62d630c478269362d44a9f23c828e28e37ad22ac7d10a2be0d0afe13eb58db57d1b0c6ad64453b08dad69f8ad8e196959c5a57f51c0e35ad3b11b4fc5fc276b4af255469d6351c30d5b06edcd5a451cc6aaa28e9e96a0af51c6851b5ec59284df)))
(br 126
(k 6 14 0xf212a0bc93ab39861860339864e8c715eb3830cbdaceb59791e4ef0a398634e439be12e18e3c89536c2d64e8bb0b337c6d8952242bc266778b236c2bc1bc4d8a10c4df133254b1)
(br 90
(k 8 16 0xb9aca57d8d30a28e5fd6d0b48fa5e51d08711119e09b224c2962c6833c6f8e2344448708df0528ba71962b68508892b455458a3aba88e8dd89d2eab68ad64435c438f903b90e31a7081e4e135c554c69e64e8c68d10f24681863c82c91a7084ec8d9c251c5881ac8d9c2b59ae3cc33c0c4b10389624e8b591a6880fe3c94a1626b9c6b6838cb11a20e31e5554741427095ab38d18af98f26ca391d14335c25c3585a4afafea39421362765242bea39363885b95f58cb115f16314209b15ee1af6a386151131e059225474ec52424c57d47164b137c31ead9532fe31eb382258f4ec5ec4edaf0d75fd473cd3d1532be2d2a38a3ac62d657d8d08f06b8f213613e6b8e22e8d11120d15d4bf8fab68b597513d09b554792c68e8b595b2be03e92626c50abe8d824c888b6ad6af8afb1e9d9be0b19423e9f22b513)
(br 60
(k 7 15 0x7995e23ab589d91f28e0f347c2ee9d85dd3b3bc7984a8f308a1e67ca8e47d672264e87084e9de468a38b39de568aa83bd532be34279b0a5d451da34f4c30469760b3234af08d5b45d45ad130f316b35d672741c6ad8baa8618ea9851cf35ed3d1352b517054cad05b8c318aa9879aaa4eaea44c0c370c1de618bb15331daf0af3cc9d0af0af2cc5d91a1de2d24a95a2d65dd7359d33)
(k 8 14 0x891a22541be2bc7d0df0df2ad1d11d25cb106f9629e85b84d83595e9e94213d2848d0998c31f2388558bb11121cd104a8c354c47d7f224196a98a992a1862a6999de37ca10c31532665ac6892a1332dc31a508892544442ad4712a31cd13bc2546b9f20a39864a84a947344f31111866face0af1c268857ce12cc5b8bb1961be0de37d6b35c21c99843abe15f25c418ab4ec6446acbfb0a2ceb6a8e16734499aa677868825cd159c5588b3ccb11470b33e4508a38c7a766f82f6af94737cb113b10f54c30a7c8c09422554730d3d0ad95f1bc4ecaf942050a762da6356b3e4d744c9d)))))
(br 182
(br 104
(k 6 11 0x1262947882946b9e24585990a16a214af17f27405a966af9262bcdf0a51672d65a81b4b515aba85d8c88c204932d532743cc42ad21752b42a6ba94a7890e0af1ae3bca493a0dac881f4b508525d692c42ecdb)
(br 188
(k 4 7 0xad8b15d454c67c719623c9131b619a2d4f9)
(br 153
(k 6 11 0x588d4832d5321daf16655575058a920b59dea48f2079684dcb0a16ac08588bf96ab4ace15e674bf8c093b2fe66c5fcc0aa615ebba922ce9f8cd9771975ac2d58f5d4cd0e32d637d13)
(br 139
(k 7 12 0x1bb5fccb86ad6756c3c447caa96725c37655aa6bd82eadd97b17b356c2997175356c8aa6d786bcc0a7e27a5d4b38db6ac2ad9f5ac6445fccb2b62ced186b93f3021b93e59f5ad5f0b5abe5a4a482d55f614c8ac60ad56cb797b2d659c47d630c0843963684b50ad31c61aa61e215e3c5bd07c99a2c46db561be6049d1853426456351d9b)
(k 8 14 0x1672ee2c6af8778f119aa386da3e15f04f1ae19eb38975fd3b15f1ae9f85886b96738c58cf31f2a382ea5c90e19658a3e5a89a825d672fec799b2f62eaad82755b19b2bc2c57b51c9f8236c7abe376bb8c293b58c8f8b18b1962a38525e113b6059b0a3a769f8d691f56dcd02cce107126cb50830e24e85987c96a342605492244f43e5671472366684bac636cb90bf8de0de6156912e2fe5a4b52c5a337c724788d797522659859b023722d4372c69ab302e4ace1e218138438c792d45dcb91626b88980db6fd3f605754d42ec2ea4f4d72745c852835d810b3b02634b3224634b93346a428e5999a1128996a7c86ac6ad9d34a9d99f2ea2beb19812a627a614346c0b562cebf8cf9816753f5256b)))))
(br 215
(br 158
(k 7 14 0x30c6448bad232a1c557cbd96f635491672c62be12a2a688a2e37dd531eba8bd9652925d56b16528e27e1751de4fda32556b60427e46d7f2f614759cb7965605ad063d532aabf8bface58cb78c7ad65ecb298d0d19ad5fcba8d0af6b49f22d646c22e638cb863a2e16eb593a3c43841aca11721864d8f316b38cb554c68c444c30f3a3658c57ad623631eb19be9d859cb52a657cb7879ac613a2c65787196ab588d9532be32ab18f10af5acc351d85)
(br 137
(k 6 13 0x2765ac9d16b14738c37c5fcb9b1a60437d7b1855ad5f46c5acaf06f89d3445ad330cd54ca1aea1be51ca9ac61632d4a686695316b2a64e84e8af4ecd73e42bc2bd6f2e65ecb58b795f31e5ad7514758cf1)
(br 102
(k 8 15 0xbd833c718f12557531a0d65ad811ad12a4cc3024aad6b98b48baabe2d59104a96313f12ad6ad264463c4cc6192abaafe2761956056b0bb1565ac6b4b538c1b463c7957503c986c89950b763479581254e11beb3831e4aad2342c69ad1a15d5551811811ae2e44aace2d62ceaf9630d754d7506b16730ca3ad22eaa1826d691636355516b26651d733e458c117362d0abe1422be6fa223c58d06fabec0839ad18448cfb46ce8d5aee655815ac54c65c6c5951a332ac0ad6baa9233e26c2a629456b7651c6d3225d413a7c8ad59d79)
(br 179
(k 8 12 0x5347e86f8d8a9a3f4310d10d161446c9d8579560ef3446b8ded88c6a924e81f54d1ad3f41be7eb0ab487e85b8558c32666389d8baad6186999de4e8294e32ec95046db16348e96a2e61e6a18618df15ecd8998cb99567c5d5b127e1fa2d5815ac37c5a8bc98127425d630df1e62d4af4ec38cbb21c0de578bb1a32d43464453b13b5ac24d1b0c29de3cd4730c384798af1c68b83bd4912a33a6148d0bdb5a3426c43bd8167430d8527430cfd4cc1e623a5347e8b535c2ccef1c6c28ad5e479)
(k 8 15 0xa394d16328ebc8c2abe1e24ed651350f15956b0ca92a6b46889d95f615691630d126abc95f0d15a45343c8df16a1be4e8b194d3c57f0d150d9108b8f24cc3bc54c58d1f1534ccc327438cbb0ef3f47884e84ead637c22e4e92e23a534b19531350de4e846d5f2a64bb620ef6146f9fa31a27ed891d2d412a474850df3f5690274e11c68b87e8ad22c5a8f22a65ac5247d2c61bc5ac8b2f22d4f12c46ec4d59b1734fc66c5a88b89f91665888986a984fc54cd15e4aa949153186c29175ac1862d5532aa998798bb2d638d4321d75)))))
(br 237
(br 186
(k 8 16 0x5a87889d16aa98a998637c58c69d5b17b54c5ed8f45c5dc266c797b23e31eb388d8c8b76bfaa64fc37c9f99f32eb595613f2ceb59971175ec56d7f17b2fea9833d9f15b37d7713f12e0bb59d3363c4fcbd96b16b4ccab70c23e33c47cc731ea99772d623eb38ac96b23e59d430ad186998b58bd9770cf59d4367c2ee999be2a65ac3f4db16b37d3f66c56c1a233d8f06b98f34461a3e0b547d6754c63d6b0cd95347d4318132a614ce95331e2d6688d696a1765acdb4fc13ec78b59de66d335cc6147c805b98e8f93a334e104ea36334f930c0c316e4e8ad99625ce10bf8d656ccf98e1125d8db45c13d2742c8ad0da15a9a8f9384b502554d0856348e8ad3845a9a20b56146b49a97f30a8b8899a22a6619e22d64fcef1672fe1422e4274c556c46d5537d5f)
(br 141
(k 7 13 0xb597905ac3796acd88316b16ab9827d732ec2d49738c36c669f219f5ac2fe6688f93a16b59d5f30c1ae30c9d3441676146356b4f44f4b107caf26696a7086689f1562e663c67d5f22c638639a27782345ab3629a2ce5aabe13d2d4830b525c4eca38b50b55acab0870b5185235132fe2f25889d9474f49d19716716732eaf95b6043e4558af8ab5257f1552b6bb979334df)
(br 159
(k 7 11 0x33e2b21b6b9b2235a0b16941a2d18f96757f1a36545cd915a45aca3879043b4aac83e8b59532d2688d8a6a5885d9b61f22b4cd5e45cc58cb49be1be2ed6717336c5642ed6710e2b659cdf1b61b6b992e1e22e65e45ad672742acdf3bc0ef4ed5b2be5cd9f6141de4e8bb1be0ef2746face0dcad69e96a36c5ccb595f1732ac1ae7ca8e28e4d8ad0b73bc57cdf33581)
(br 177
(k 7 12 0xb3897018d59db125d852d6c785dd592ce8f8a98b3a2ebf8c797728eb98d0868d59226c6870b0a18645d911171a22fec28c2b6230ab59e228e6d86154737d5f0bf9be27651ca9b2a5ac2b5790a6b2a5fc6886d8df0df51db12f213b4f466d472d430d6b6150f)
(k 8 14 0x634af8cfb3664577099b1a644d8ae62b663459db12e6c28b995b159634635672a6bc8ac95b15b5cc5557f6942be5984ccf322e638999de2be3bcc313b15551c67c89b362fe2c4669566faf617354c5cccda8e2e62e6778df56c54cb9ace1f219a59d1715b17f51c889beafb021595dcad9790cd86f8ef27459d7f05bacebb9654eca1b1a15363ccb97f5a470c6153d19b2c4644bc8f244d7b6f459c4ccb398e0e359cbb16a2d22d2c099131e2b62d266d6761466d6b4f42d657c35aafacec08604ad33ab995506192a156718619de12a7cad25e4cd1790b4b0a9e8adafe5cc4f55f058ab650c63d536441e4718b10d725c778bb59c3c49519b2fe2d65fd5f06ba8e5ad7313b5e4cd22c54caf96727a2e62b65ac58b3e2d6335793224f40d12acc71662dc57c378b710f5acc359ce11e617354c6055f066a1eb5859d8551c59cb98cd4ccef2745ccc795f2d611625d4736dab)))))
(br 248
(br 185
(k 7 11 0x1812551f0d6b3a645471535d42b615a5aa3e1865dd470ad4fda314908b2547cb2a33a13a24863d7529a13ace8a689d645b1056aea788a6ad26885a49fb4a32eba8d2b020f15344fc50c9fa923e4cd11b3f59511b1696ac3c57519f2ea9f8bbb023029ab3ab58a3995057a8ece98f1811771f22ee68935674604fd5ad33)
(br 175
(k 7 11 0x1672fe2fece8a6b220796b47e8bba2e36cb5b022ca0db45c5fcdf6041a24eb22e7859d810a1b02ce9971812d25ad8f4fc274274c316a2b629abd9be2feb5a360df19154cc32f668c56c342a9b5a35abd8ada6a8b89a96a16a37c56c6c4249c22b66f97b2745ecf13443443458f5ad75)
(br 135
(k 6 9 0x594322655671a23863457f54c2745a84e9a2ad8d597f2d22eead8bf9755553318118f5546ad7f1ab59c5fd3f1555d56b)
(k 8 14 0x27656c59d810df1ab27646c9f89fb46bfad20f332a45d5b1ab54d7509d9be28e36cd11bf1be618a3b4613a38eba8af33e59d175ec191604c7ace31e346c0ad61a227eb58a996b50d6f16f27e51c30c6f86face9d88d96719d34a9fad6bf833ed1a8e6fc28eb4a2e0f351d672d6186a98df86fa8e13a37d6731e9daf62ee1e259ca4aea2b2524b3af61435dc6ad531675bc5d4acaf6c88ac9755fc2eac78bd98f6742ce998c7a7ebf8b38d1644654c897750d697fcab0b7868af6ac8a98e08891b15dd671332d61be8dab2c0899863dab604c88579675ec63ccb9915dc5ec99afe46c5fd3f5a41e28b8c791750c31ea1ad62fe54cb5a662d69faea2de65c342baaee1592a64f4345555d40954755533a4f56963c2bc6f8789a22d59109e85693d1e4b517616a2eeb595e2d64cc8b93a15e6f86fa36c09062f60af59d8115b30264454d8f0c315ebdad22b62ce63d531175ed7525dc3))))
(br 78
(k 7 13 0x2b2bd8acafe6c4c8858af22ce13f4f56b17f57c3ccc7aa616b5246353515b2a67c8bf9112a6689910c575054d3d3e40d6acb1a2b2c88aca6a3081556c47992a27a7c87cb521dea48af99b15363cbf95568575175644bc8f22be186778afa2e1deb587796b52431ab5a6a2e612aba9593cc2f666cb597f524df16738666cbd9792ea27eb997f0a156c35d533e581)
(k 8 14 0x2d29996b2f219e284b51812e65e45a8af18f2ceba9e61622ea4a85797544cf11811493c40af59db109d96b17557db12d444d810b91672d46117f1975ac22d5f3c58d1f431e7983c93f21445c4298e1491e4b595e37c3023c8aa1842ce654c6a925aa3a2ea28e5796b1750a15a4a49be3222d2292baa2e5ac7914916b30cf14f422e31e6045a4afa2e1a11554cd8f5d4792362fe5cd3f0baa2e458b39690af9c24591b0e15d4c318f31a46cc0859d814fcbaad64a854d7509f96732ebaad65ecb998d0b9852b86b384daa6c0852af20792d40f26192ab49f266835aaf96b32a6457504aaeac78b491b0c7b5a525751be1e257af602c86f22c8d92a2ce1b65087892aa4b025e4fd)))))))
(br 182
(br 104
(k 8 16 0x58c58ca53c42d64596a1e22e4568498b599e5a95e15330c6443bc6fb32578bb2744ecaf96b0852e53f0b91171694cca996a1e6568a98a53c430ca9854d3327e658bb2757504b8da0a50b25ab3228e35cb3855893524384cf8558a3857956bf8bfb3657c35d5359c88b32062c893a0e31f41b43e84b95e42ad25882b4930cb322346529160d61e252851c37c63d8d46c930932c438cab1f4184ad0e322cb5169051da31964598d0de1ae5a9e237c8d04995e2ec78857c9337c8515f15335c9d44c0b524c528da1de2ee57c930bb98f4ec999e60de10a5285dccd9554ec5dd330ef57c935fc12e0cb2141cc613bca50971de618b591b35d530999be16b14a5ecef4ec1169d9868893a1be06f35c498c30931995ac3bc7994a444612748d04fca51b4f12fc2e4db)
(br 153
(k 8 17 0x29266454c16e30d5327432c6195a2d463d691532e45dc25c25cb518e33625cd754cb15d45fc56d8f0b50bab1e0895d57f27418608926c6597b5d49d18e778f154c6b45686f986bb8778b91861726fad61ae56cbb8b59995559f2fc2eab597b1935ccbf8bab362eabb84e8dcaeaa985d55304eaa6d089d85a4af51c2b4778ba98e51d5305cd692c456a2236b5a668b58b109b15ac789d826a4f96a2ac5b8b15ace31991692bd470cbb5663ca38d6afe78a262a66045dc2fee1ad6a485ac2eeb5b42342bd8e4b1aa4834254cb52f6a498f6a4bc86ada128e63d816bc2f63c5496e43c416a78b42604dc8d08790f3604b96141bd356e4b1e0890ab3d258863d753025a8dad6ad213a2145fdbd0499be38cb507d5a454c63d3b28e5ac14a5a9c63c86b87996a18e5284e9de0a39de4e8df30c891170dcad6618b59e6186bb9475ec2dc638ab0b52cc0f25a91a1664e9c216a0c3224df0b1384ad66567)
(br 111
(br 88
(k 7 12 0x2765fc2fcada225ac4f54727427e56ca395f13f28e558fa6684987115628e5fc9b2d457c1f5112fe4285f842a7a2fe6684996a33c8906f09733215e26c6b97ebf81dce312627651c9b2d41f4cf0852e5c909f963336166a390a28e5a84ecfd06d2d5ad0a38ab33412ec782ca8e5a838c51cb31148566569)
(k 8 15 0x5244906b664b48612cc1ac9b01d43083a9366681b5752d638846824d3b18151cb31490b24da7a7096a0a399a5a90a0bcafe0599c2af859a7627661859a8e9e9131c43346053d17f1473329e913302388c21362cc692741b6c086dad215b46c26c2fd6b2d46d8bb89b51cf90f914714726d6923427c46b0a22e51c2d69f9472ac2acdb21423e428adaea36d352e40d63883699a4f40da5a8612e4ad0684b5a92184dcbc211b28e7c87c96a2d60b52e55f4fc5ad496044fcc0b2217f15b4f4a393a27a28e28e6193a27c5699a3660dea3857c6f30c4396b0872ac5fc26d3d2264996a11b2b46699ecc89f82cccd66413b24c59d47664b55a489))
(br 181
(br 204
(k 8 15 0x6b88559c51c7c86144c5f836c1e4851f4bb0bb3f44d4ad0bf9112ec2bcfd0bf27e1c632c5f95e4296216e2fc30c8b86ba7eba8619470b70892a606f69c44a8e6183e9627785f9e61860de598b1385671470b754d132742c427c8904f91632c234b3047a8e16751ca99126181e444a764fd493bc5dc27c47819c7d4791fa4f8fa524b111a224e31770379ae2fc1bcb322415ea391a7c86582945922c11a5984691e6184586796616661912166166458e6912588294612b4e13340cf51c9f8528871626b8ad59c0d0a2626a528f22e8a491a2245fc46c45ace1f4b133e09f2923c8b10cf224cd38c2be8d8bbaa62a61ae8d8ad38438d3f5d41bcb38af33e384294892ea3345f9f22ea2a651cb13ccb5)
(k 8 14 0x65cbf91b3022fe2fe3cd8119d2f6cb9932ee9d819af2b026741aed099d5fd3f059cef0bab027093a2e46a45d5cd2bc13e5eca53c40afa925d5c917527ec09c211b147604e159c0d62c6a3835a369e8d188f16262d1311b59ce304695e4fc589753c4b56143424fc790d2afe67de11a52f62362fe9f8bfb0aa481894958dc97a451c22c57a2636c54d750b10bf6046da7e9a80cd13a2d5132eed08d0a7a5d4dc83cb52fc8bb8e10c29a919d6847929418670851c9d8bb69cf48e10c26b93a14a2bc2cce117e5a866972e4859c9f8f20379ae3c93a0d71b6334790795d45f94a13a44c274bf2ea1862fc57cb33345a9120b3334b9604f9))
(br 139
(k 8 19 0x30ce117f0b72ec1e25db36b197b1b616a03596a4d9ae33c6385a9962fc4444e95625c5c8c315a06b32c2be3585a9166b8ad19e18e5584e97e1e66187c92e0f206b1e4b196a7182ad491492fcf129432c568ab11609747cc32dd5306f15f2ec5b8b518b09b5e4b115e2e43c43cd992b457c789861e22b45797e31e15eb38db079b1e36cbf25d5b15f15f67c559530589c64b87885a8a525cbf0b1176334db0f12b53f04d92e13a25ccb2b615e2fe5ece31e25595f06687891626cd7057ad260434e66866b76116b3b3270822cb199a71b361560f258d9b36d47)
(k 8 14 0x5d8529e23342fc9d0bf19abba7613d2740793bc6bb321664b8f959c6d8459e20fa2b44d8cc9772f65999aa383c8469473346da3e1750e156cb184e8c7ac679a3e0d7326332c5abe17ebb8d99c519eb3879852ace1c25b825c7d38c4d4d7316bf8322d5abe46cb196763d3b0cc8f919338d5f4fc38c38c5fd9959c27ad39132ce5986656747c58c8d9132ce15f44cb3afe6ba8e5a858851cb115a13b28e7196a3bc6d8f216a7c8274f91531e4c306689a86d9fa3bc8b1e45d42762cea38f26193a05d1c4b506186b86b8f25aace0b214a153164b51e40b25a90a669c20cd384ad03853b59ccd8bfa8e4d4b2838c9f99a2fc4baa61c6164799652d4b166579))))))
(br 39
(br 215
(br 121
(k 7 17 0x31e5ac45810e658970b51864d8bf916a99732de266b58c79a158c5dcc78c7897654998c796f19eb5a86ba8c7a760d615e498bb13b5ac0bb5acaf2de16b2ec4599ea185d8bd92e99ace0b19652ce5293516363c2b4cfad619e61a7631e54d1f06589b54c9d8bb98f2d62ed674ccbf05a96b08b2bd6717926d471631651a359c58cbfa8e2c6b58b5b1e9d85a96b54c3023e4baad616acaa860af50cb794745d3d)
(br 120
(k 8 14 0x1431672f29d94716f54c30c30d531814ec998499855e44ec5dcbc99ab58898ce95a33663cb295f63459ca3a9a181524cd0c31495acc78a3b0a9e916d586ad7f13b66cc597b2e626a4ed6b16b50caf0b592608b12ea996e17e9d82925b96b4ecc31852d6a3ac616735c4d8b49794ec5d82ccd719a2bc5dad618b57c27c5dad6136a984d92619a9d97e13e2dcb59969f85bcafa7e27e6883445a99ea18458b554c27e3f5855e44fca18b788f96f26d530bb5ad1704399e2924993530d75)
(br 119
(k 7 12 0x8dabe0af4fd6b2a613621c63819a4daea5acb38b596769cc34cc0c357c2cd67093177126b38498c357cb597e4e861857d812f2528b599e2f25b99a1772d64995e1a24cc974ec27ab58b396b30c4d845845ad62f24d814a9db32274458bb9366199a2bd47)
(br 112
(k 8 15 0x62c970b52b42a64e8ad30c17525c5ab62071274568856642156909d16a3c96229a27430c999532d62142a657cc30c3474a68f2ba92a15a16e5e51b0df1ac1472751b30c45d7b09d08d8d5a8e3795e06f2bc5a9864756b0c309d1e4634b54ed670af09d18e8b84e95f0d193a9d84ea8e13ab59861261bcdf030d530b196b22c4da8e2a668caf96b4ed8513f16b4ed492d53d1772a61431172955f06597929471aa64f93b15f22267857c9d8d612a678ad63c46cb70b1953444af9861995544ed6911b60430d7905b2be4da8e0b528e1664599e3322d421cb315e718358ad32c2d4b70cf2be54ca38baa6661ad60598ad5ac4da861369f857ccf46c47cc30568c35acbb861ace9986191b17f2f258c8b0c326d471bccd)
(br 113
(k 8 14 0x5ac9d8b11722f24cc27e51d4d04596212a5086f3f4226b99650de468a3a7ab58a3a765784cd531264ec9708babe4ec0954f4588f2b59762ce226af858a760a557c2959b04594a13e4daa64ec5b8e593b63c5a49d96351cb5a7a2aa31e31e9d95319b51c1e458ad6cc836b5a3451d2d42e64ec9f08b1674eccf14745c22e4f8889beaf822c9f04f8d621c4596226d530cf13e4a82cc57b3219e4a84fc579422e4254cc8f24f80b2cc86b27cb502a622c9f22e21c318f20ba5ab3258ad62e61362e65aaa60d62c627eb9b32b584fa3619b2d62548b16326d471bccd)
(k 7 11 0x16b1164cc8915315345c999470c314727d6b09f4ec9d0a3a6617e2dd531472eeb58bba7628e2eeb58bb30c7917b2ce58c2ce61aee186af819a9998621c0cd1ad332364fc9f5ac5ac13e8d88b57ccf06b14322c13aaf9772661429f96326c2be17f57cbf2751b24c2aa59d3313327c28457cb524c292508b533c1861864d8af18f46c569261fcbf4ecdf))))))
(br 204
(br 102
(br 68
(k 7 14 0x17f19d6ac2ce598ad1f4bb8ce9735a42ce5cd5327e50d7511b356116cfaaa28627650d5563436c32c8b21e2fd9717f2e6166aaa8e1471bc23651c9f2cc5acad17e6f85b8b10d60db57cbb17e2ea5694745c26c9d8b59c62aa528b71f251cb5)
(k 8 16 0x26c5084ec21c5ed4717b33d6b0a3986bc9427781bc4285916ab48a384f88b162b581ac9f28e2ce5fcc795f27e3796a16a8b94271827c51cb593a3788518116316363d750cd91b1b6ba98157cbc8c79471b6aa8a39750ad50c605492f2372674c6aaab5857cdb2d61c633d3b16b2ee15ebd99b51d69284df1f209d15529422cad08f9864a8c22340c21bca50458de4a82cc61aaa468b21a357c2b44a8c35d422eaf8c597f5ac674caacec082e89533ab4854d9516a0dea38c355416579284e1071b365dc9d84ece30b997f51c73c6757f54c54c54cdb63c8b0cf1533364ece3058b1e6d88abc838c9f1550b7254e115a2a657caa8ad32c2f6598bb1692c413eb48bb14213e5984395e3a2bd9c63e47d07d09f1c2e6842aaa2b47c96a1debbad62d651c6d826ce31b61c236c51ce367d9b17e2b5171671422d25ac9509d142bc85b9472d6aa8a996b0af94a2eea3a76778a39b62d626cf930c79))
(br 126
(k 7 10 0x45c2ed330bf37c4ec59d3309d5ac2a64eaf216b2bce309736c79063b2a0c337d6306d98645d5306d986af84ec61457a8e6fad210e2fc6daf21c62ce2fc9d1be36d6b2845e42bd6b28e0de2ec9989738c14a8b89b2d66d84d8b494257c24cbf37cb1)
(br 60
(k 8 15 0xafa7630aa3838d3b0e351c51caf986d18b39530a557c57ca9aca8b8c785ac5ad8f2bd6718f061a762ec45d8f59c68c8babe1860de6b8bf19f19f2e6b39e613f30ab39deb593a0b3ae61deaf93abb82bd6759454c30d5f31e9eb3a1434f4a98af8b3aaa4e857a8e175274275670f34f4c304eace13a5d451d7b2e6aa9694cdad0a50e30e35e431eb39533ccb5071842aaa5a8599e636c5f8d18f32ec2bcef5ac22c2dd6b09728e2dc9b1760bb15f27c4d96a25ce316b36d1719b2d657c8f82e64e9de2d54730d1d147266266b384ead65e44cc4a96534263c5d53519d5aca39e636cad)
(k 8 15 0x4a8a38b5a92254b10588b70831621e64b86f2bd8d1f42cc37cbf23451c588a998e2bd3d09991f2be6581bcc325420cb3841ad61168795f12e2ce3796237227666d672e658caf85f85fb1ab593d3e417eb195f12630c66d470ad1862cea3ad615f30c2bc8d0ad07130cbf4ecdf0675475ac59ca3a6617759cc08bbaf22beaa85f85f85ecbf30c41aceb5a7618617e30d6b54cef0c7aaa31e5acbba762ee2f2c7824c5da76b591723e3862f65fa66b38658c31620fe47c59d332fd5313d0b992e58a8e7993a13b37c0fa7189d44c1365ac9d86197e1364ec8737ca104d9261bc294e310e4484ec2fe719362758d03e9c68e9620c7a7615f4ed472842864988bb3631e2dd3b0b395f2fe654a131ea98c0850afea39c628e44a7a1422ce4e9f20716141421c45691615a4d90e70859cd10e22242e63e96204491ab185553b2a64e97e11256859d3b2a611245d8f4f44f5473ccb5))))
(br 78
(k 7 14 0x5d445d5f2d633a254b5ab22eaaa9910a495f63459c4cd6b0449e63bd530e157d756c4362b3868b2226a3447c830c952a627a7caceba955064d9d3442fe68b1a4d5591845cc2fe2d6b39736c42cea9b525245fd592beba86857555430d912f23c83bc3bd731753cd5309a94937c5fd6b0b599a70abe1e75ac9997956428e63d331333e44ecaf9be0bf4ccf318d5e457d170ef2923725ccf91733cd6b59d81)
(k 8 16 0x1491f2b396509dace15e3086f8f3564850b557c63c2bd592ea5cc59d6b2be78821c3a9a22d657c2ce789162bc59d3f2d4344c08aa021cb522c715a4308a984cd8117f5954916b3bc790c88f2634c083cad2184952b4254d881f4d118118159cc6a925a85ac955a431c688c21862542bec084aad28b8c0ad635aba9791e51d0378c79062fd6b0b92926f8c88a38a3a2eb483e517292ba89f98f0e32ec27651caf3e56b1e417622ca497527eb59e29e8116b58b397f2f65ac1e55f2ea618ac95f13354c32e4389f966b5830d7b2d6a39de14213e3c88b0af1bc2e64f86f4cc8b9c619e22c26c4fcbb45c2e69fa667892a2e65543025289559c2e44aad27c8b3af2668448b997b2ca3c8a10a52eac08b29321c15ac618b59696545a4b591b604c888b9495d4952f22ce5ccba88b8c7aea4a9336b4fd))))
(br 204
(br 28
(br 126
(k 6 10 0xc89e55a430d851854cc950cd18e52852822e5993e294cd1be4483c8998c325471175057ad630c9507792a36c22c3e96327a66b2a19a36cca9be5e4a1)
(br 102
(k 8 20 0x4585998608d45c26cb538c1495acb318626c468b537c56c376598dd8fab582cd6b6541bc6fc67abe13d57d750baabebf97b18d2eabb8afa8e15f5d55b0a3ace5d4afaaa2aa5d56319d0f2a7a6b46ed9d115691812ea634cead66f85599d1bb2cc0ce22d470ab1752d65dc9f1bb5ecb315e6f82ad4745c28e9e96a2d619e27cb554ce31e533a635792842545a89f14a234f91dd11632c51c4ecb596654cc304a9812aa5dc774a9aea08acead62be54c2ad9f28e8b9c622e2d6b484ab025d45a8c33e4bc8f20558de458558af05b8c31648b0b70a38de618c24a8ce895214214b501bc6122cad045b3a528ce8b48c0ad6186ba955254790b592a0f212a26c8b2dc508ce94a2d6254ad224e1)
(k 7 14 0xc723a23431c09f18e4d8af37ca14f42d2d68d111209b1861122ce689262be4f9bec689d822c8938d1d0b309316408b59c2dd631955d45d06f1ac126af8c317b2aa605471bb4ecdf28450c9d9473cd3d2d40fac69332542cc45c28654d1731d3d0f92ec3cc2dc2bcc3254254bb14912a52a3a0a388509af48afba2c29650a4aaa8e830a26a7a3e446bba27ade826d3d6b4b50af19d2ca5d49a88ba7a254f32b479)))
(br 102
(br 124
(k 6 10 0x29433a13ab3b020b337d7b2e613e33ac0ad6136c68619171be2d5752243ca68d9d09b33e16e2cd4745c5a84489d30c79)
(br 164
(k 6 9 0xe168c1c63855f45c2a6718e16541115fc136bf9b6af97b37c2ea2fee699d2847342cc7d0cbaea568e89b9674890e31f55d47917b1125ccbfaaa2c56b)
(k 8 14 0xb10b1284528c786d8ab0ab54c54cb51471f57905e47d0a12d49f15e2cc0792e63e94727c3790eb58dd855a8e13e13e5a8ab147285a10ab10e27d5345ce316b14214a54c26c5084d94a14246a8e61822d6b2c4ef0b493617b51cb195b1634ec2c65a5cd18d55465d9d5ac604bf822c5d27c5a8418b55ed5f2840de4d89f1861426d81864f94226c5ecb351c8937c0795e45e4a1134294ba96b2f214ab3b3a11222e30c378e6a8e5086196731a4685aaea1de2f2a399d295553841365882141fcb50b522ca10a10851624f8fa15367467c5fd4714754d1705d47d27c4387f0b123d6b1e4e309d0a195b5ac5ed5f18b2b60c222c3facec094204288618445942b49be16b2d228414a658a15e5cd0a109d57ca996b0508c31e5691172959d0cf0a5184ad38445)))
(br 126
(k 7 10 0x9e9422be63c1869ea8e17eb59be1164cc790af0b395e998970274af5aca39be58817ea993a266153274b716751cc30c303cace9994a1be28e54d332c410e28e59cb117e57854d7517e0c3156bdace4ead677826c618af92e50844850ca998e3c94a18e25c26cdf2c4db)
(br 90
(k 8 15 0x59c11a43b1a0d15541e56747445cad91b08726c266889860af9a2439561116ec4e8d14ec56d351970439421425f8559a2c6ad60e21f44d9626f830c71030c891bc1128ead61429a9be226688792b42242cec693a7c85789da2606b12eaf81646f0d71e58f0b115f2ca3c94a0f25ba7a11231e1365dca516e5ac7907d2c51d0594a51369e91a718ba82746134459c59ca193b4747909d037aaa2948913b13a3c83c91a0f25697e2b659c165430794ed3d07d09da7a5296b2c4f3)
(br 60
(k 7 13 0x22431c51cad9e638d170ef22c3ccb11421762a62ec51caf45c16245ad614a61a3a1e629477852871a2e9e8fa0bb2cc30a8b9654f44cc7c8ef2fc8d08baca3bc1754cc5d5173cc17679ad636d492b4226598bb10f0b5ace54c6149aabe2d6aaa7656c4f43cc77acea391f30c0ef1c217e79b3a6b56703baceafea99670ef5ad7516b05add159cba9e62cea9879b5aaaa66176077acecea662ea554ad96730c30ce15e49d)
(k 8 14 0x688df0af9620b759c37c5acaf1f4a16342bc4482ac26cbf37c45caf284114b14f41be30aa49628e8658bf04ecab052956a996b2fc579a22d651c688bfa661a24cd532c41aca3834eb397521ca130c2660ab34487186ba85b88b10e11661ace708af95310e2be618a997e16e21c5face4f4f90b39622ce2d659c892fc3e8438aa97e6185d967041ace14a4b9622662d69d97e689e60baad656cc30b595f2fc598889869d8aa81fd3b27e47d6713b57cab05ac57ace438618b12aa558b38c34f54737c9d))))))
(br 137
(k 7 15 0xb586f1762dc2ec9e8f20ba9632d6478b915f2a64db0a4d4d68d12d415eb49632ea604bc99a28618126a34575116b591b037a362845a4ba96aaf8508b51a22bd3b0d158cdf18d30216a31c598bb1b4ba89d95e2ea2bdad1732ce58c4f56b2be1962bc35d3d51d850359260fe469a27885349e90a29a15e9e83799a30c7916a604f9)
(br 158
(k 7 14 0x32a9d85fd630d8a76b396f63427eb5b022a6ba8578578f206f284136389c213f2d2708e317436268ce10578e223cf309fb4257c5b826aa64d8f25a8c705acd751cf1614181615672ca5bc45d690c33c5ad06b08b3342d266a2e1366385c8ba99a6f8669867c8a38558a38de16650cf35acca879a2e30216b715692ea634cd07e9864b826d1731c95)
(k 8 15 0xd88d88f2a6830a8b8f28e8b59fa26623445c2cc6388a528788e32645a8a1036a9ae084cc4ecaf0af45c6d08ad688b8c316a7c82b58102d6bdb0259b3a1fabaa9208f3cc61830ab5a9a0c31e51d31a578b589996b3bcfd13331c950d70a494a788df18e2d45d59c31a2ce444ad063d670b551d812ea1112b4a3ad2d68d6aaa368378cf0afb0235658d692ea618aa851d335a445d810af1bc136a9aea7186ecaa9c65d4c0ad617528e618b71472364fc6f175302b59de4a86c4ca8df0f11dea9aea3622225089d9e2c686f8d99a159c342ce9772ea6556b6054909b09f2ea2ec28e4d96e448ab0892d42243c95529415e26cc32545a4b93e4cd)))))))))
(br 126
(br 102
(br 109
(br 88
(k 7 13 0x1791be0ad9366f8a194709b4fc8b34c5649104da2eb68b18b1a76538da14e0d44781a9220538355a45d2846548910f14257c29c832943e827c8b16923c5d4bc827c4795a28e4dad23e8a51670568a22957924432c32c9f11e0a55e49b1863c85e54729c456640fa4589107923c1bc8910f0de4d8488489165b45b49b2ac5b42f265ad6418314a1a9a2d24f56329ca9)
(br 84
(k 8 14 0x66c26d472e62ea16b5d55f1432d6b486fada16b3369f8b4a8ebc93e28e1bc51c4fae65381eca10de2ac36abc8ca8e846ca397322d531531790fe2a65ac6f22c2443da2e0831943d9be0b1a862d29fa3a5389f91b0651530f6136a3af22445ad6d22c5d4df16929c9f1d41e413e2c89b1564594a07927c27c58d0f15b1bc538ea6185086f8219422fa5e4c08ca1535e49114edc8c797914314eba91b19b186b1b462f21646b58b5b41ec5398e0ca38acd8d08b9ad2c78a193f65458cb994e24459d6d1bc69)
(br 60
(k 7 14 0x16b11e5e43787d31606d23c4387513e10a2f24f86f22cad0691171165689f2541bc438575532dc4f93618e5083229f94745cbc8136215db2b2a382da62d5326d3f57411ee983788527c2559122cab18f2de1635a45cd7f4fc5bc9fad60b4ac6565792e6a38cc91d4eca708b09527c27c910ad23c21ea393618e508a394e618165990cb5ac2542849f136618cd89b18657d1716b2c64ec5fd3f29ca5)
(k 8 18 0x2e615d27c20c9b14e34cb71760de12a5b4538539a634834ccab625b43624284f8deb48378d314ec08ea5684386993f2ac2d64593e0de09f07b5ccc529c29c236bf84d9734fcb389f9532fabcaba14ea49562e83685392a356ae8bca360a71b44a837aba2484a8c20d368c68d5d18eb48d21751ad32ac086fafa5e425469ad234986508664a705249f2f24581856329ca115f30ca503491d0d2a3abc8b993e54c16f5e4b3b365ecbf8bf96765454d9d1bc57d8106a57b2fe6045357951da315b2a62da29abca7e336b1936ae88b84f8ad574574bb0df17b13e68c4fc9b574ab1b459cd48d397b11246d8113f27c1cc5288913f27cc0ab214ac892a1a646cce97b0a55645fc9d96b2a6b6a920a9afe2e829c5d5cc2ba54c5111734652b0215a27c2e8d1885295790ab0592956d66491))))
(br 103
(k 8 14 0x5a42c424422cb1664156459472a5790a70a511a14a224b17a4175664174a912a3e820cb122c9f1a31622bc29d7709112a37af6b584685592211a5c8a3912156a9aba08909122c5d0ab2a42da558b69222241bc8b2c40de548368a92c4194895d42b6ae97d234116588ac85255950c2c56b1790ad59d472b6488589126983488d06f2245895e6f8a484596211a2c452845af22d6a48c36ac31667c8b0ab34c46aba1660a734c6914a4a830ca5052a2e5ac955d40d24a8b116b2ba4495e7881772445d2cc57846c458ba4f822cb313e2bc8d1521525ac8b94a6b84a8a70c311b5dc16e8daa6ae8bb8ce98b1f4b38bb966b58bb8b113e22c5accc94e332166322cc97b1bcc34ec244588cca8e1572a61bd1b2a446ca55e4ef)
(k 8 16 0x5cc5e4a71732feae93b09d8b3a8e4582cd6b29cef167153057b4eb3ad655c6ad772be1166b4b395d04d952338bf8b6ad656cb98bdacecc8b995e2ce13647853567284d3052b32bca8e0f219c22cb38de2be5985f429c792341bca5087166294b1664564af4ec3023022c88d51c30234afa08d5756b08711613621c58c34916378a391a54858c51c8b2a42342da3e88acc9622662c6ac82d656cb6b323384d97b34c11acc8ccb0245a8e489be034c911812844697951d5d0691421a6488d591aa49e22c62c61e57d06f2c6af959079294292af95b0795dc2cd6d16d58c2842848b14e0f24a9635fd3b16354c5fcbaa667598606d28e15606d2b46f19f2b26645d0ab332b585a4a916d6646657f1951522ad7951cdf2c42bc1943484695f17b2ac5ecd351c2c55937c5298629207511a488469532255d35d17)))
(br 98
(br 109
(br 105
(k 6 13 0x16f19e1656558f50ca98399734fc19e37c7351c0df0b49be5ecb156d470588a722ecf98f58c58d6f1792de18f56d694fc1635bc56cb7b1eca96950c28e4589954c9b037d5b2f6a396b2e628e28e58ace54cc3)
(br 204
(k 8 15 0x4a8ad0a70b496347409b5e4b1916a98a707912e3d9522545d1750595e431c18645845af245c538b22f2b28f21791e47d12a528758a50a52ba4f852837abaa984a986508b395d17327c09f15343c5f96330cbc8afa2e29c592949103109b0eb22e14a53843c9730c2a6bc9363c858ca7254591690f2594595791563e8850b18a52a665425d651644a92231e2d6a385287d18621448ab605289122c3eaf2186b5aa659c2fc6546f0bf62d632a4b11650b2a2e1b95ac7d0baa2eca86556529d8f06b89b1d6c7aba09f68cae8b58de2ca8b8b997f30c5b18f1952ba9f95f2fe15287ac62f62c659c25d654ec0f64d8af8ba92e59437986ad825d7f2ce9f8be84baca5a54337c81)
(br 237
(k 8 13 0x28e1429f94313f59c3ac618a1942af8a19470a94fc61ae619b4fca1867ae637851d531734fc57d4325c1be42831022c9fabab4822d5d604a11811815749905918628e4d89f9d61d64283685928c791ad3021beba861b6226459d1710f54c6e56b0cd96b4fc8d96715358c1bd4319f2c62a66b8c3136a3af2548ca1635cca3826d3f5fca71732d65e44ec1675e4afb56a99160975e51b1732ce5fcbca7e0bcaa6548564cb32254d8558c4fc4289b57491)
(k 8 15 0xb1a865ac25d4727618f50cb98b9ade5ac5cd472762861954fd7358c5cc64445dad5945ec408950bd92eca97356431e8db025e458c2a69f84ba3658d79153604a9244534b298113f286538f29c15ac0694746195314a54af232850c152bca7e59d9b16b16b4fcbc8c35cc4fc971ab19e54d5f1ec5e4378b796926c5345353f28e54dab236122b1abb03837c972c65cca185fd472761732ded6a8613f5cd6329c59c5a55f2a6136a18a70b494eb19522de2b2bd856446d656b57f1655cc31e8db024889f9531472c64fd6703ac854fd73575f1))))
(k 8 16 0x22cba89f45c24445ad62ea5394a0b58f640840aba254af0a70a72764581ec8114329c4a95e0ab0f68b9a626cb10af048902102529165b80f21025895ea384084091628c22cb1122102ae85d469162204a933cc30244af0a99224599e6585084896e2ea5485b902102528528ab95214a4899e6b8b18d317206b34caf0af25c0de58c8b08125c9b14215e0d24e859c8b045ace4084892e332508ad85ed6751cb59a65889997d2b62665195f2d6ba85a48115f12e0812c4d32455930c28c62cb10b12a4990b10975649f030cb108b244ba84888112628caf1bc2642e46d15b204d333c0d212656c750915dcaf96b30cbf37c27613b37d7f15957c58cafa3e6186197e2aceb))
(k 8 17 0xa11360d62a64d92a2da1f48b8a727614e14e4a95e6782b65299e1669d89b1d638cb70a52ea2bc698e32ec09b34d172fc28633d1731c6596218509a6781de699023a87d023d3d51c588bf2b42da598a730a35ca501a87d33c6b95261846cb1053aee28e619520ac823c9d59d4730cd318e16665821caf1a65d45645a4ac8b3a8ec284b8569a640822c8d33cb1058858b0a48836b024c8ac97527c1023621f46d02448134c450c29a6429625582c63e9751460509755a4488fa589020872046502c6b49624591a2b256c34c4789711a2854715218521c588bf5ac9d30cdf0ba8fa0a951c9d35c2541532a459cbaaee2c469ad62d62a451c8d37c25446cc7574cf38c2c657cb995b47c999d65c8db)))
(br 102
(br 166
(br 174
(br 188
(k 7 13 0x6c4e1034828d1b2a6d884fcb715b51c613843161b4e136c7895a0a399e28e6195a36c27e539c23c8618314ce97b51c33a5baa67093a2ee51c6d9530c5aa651da717b14756c8d9530ab18d3853f09f28eacb361473e41567caa628e54c9f1572b654c38d1b33c54c9f8f12dc54c46c5cd536c4c68a39536d4629c2c792205d2a66786f88d95b33cbda8e27e19b6754719d54ce10714b9b3663d3f18627e8d8d398f54c384d336ca1)
(k 8 17 0x1533e4042b369f96f36c5b836de163c0fa6b8e318648b2ab984284e84d8f91e41e48d674348a38cf1b65086d8e316337c915fc0ab09f1367c922284db0d11225b8d299f5ad8b0488cf5ac46cc309511a244b7059cbf8ab4fcf91426db1a0c537c758cf0f2be8c582be61ad636d8d18d5dcca8bb8778f130c7c88d1c2be833c09162d9d06b4da9c2348709771b6ceb1aafa360e7b3ac788daee0db73d8b54c19554c489b68fae617e34cbb99b167316316315770df47d9531eadb620bdabec699b14708fabec6afe19b704d498b5f45fc34c4895762d9d0cd9a95f447d9d5cd590ceb563dc63c8fae60db54cc799b2fe9f8da91f13f15347cbbae6c581a62bd7b51c6553f59d69))
(br 104
(br 109
(k 8 15 0x8f14612221c3a94e14e11b3e429c450390e11153f24454c7d0ea558558b395347c9506f8ab1d4a90a988f2ac2f2a9a3e5285e4b72a62b4850c58ce22c57c2f23283d8fa5b48f03291e54906588144a30b71ec19451830c8f0dab49621165b42553f2365582863092a5384fd731632c4478a984a8a73e4b719b2a646c589464286195308f986316a991d18411eb496210a2495a1862e618f4fc8d9c257c3a96e07519b3853f2365586195a48828c45962548de02148fad21d4b7254169214b10a9a864a94e07b18b54c0a245962b483a91e568b483a8b39f223ea99562ec27e1d46f31a1693e43a90a0ea8f96e2b4910b12a4d3)
(br 97
(k 6 11 0x12a5789151c4784a8912b62f668d4757c51cbf91a28e11e468ad85baa62fea38752442344588f294f11d62b612a1464e88d5ecef15f03492a11e275470bc9952fea392215a2445589d57c469533851f)
(k 8 13 0x5ac1d69fabe17b37d471cf18ea987182bd4327e37cab17f16d56cbd8d715b2c65ece30df2ad4708f06f4fc51c28c2ac8f17b2746f163055b229f91a2da21cd337d172c40a1ae6559d60af2ace322e528468b59473bc3bccb1ee5b85a4b109d1222346bad613a2c57d066cdf1a622c65ad2a38b99472dcf911f13f13f2144fc951220ad4fcd3236b584185889534d5b08f1772944888d92a2b646c8357c2e6df86f95f15f38c538ba95f17763d6f50c08f0ce718ba9be0952bcb79a6a1ad616931ea196747c0ca8d248af26841f237ad236a5882e6df9ab644d0abe9f9562e610634d5b17f2f22fab3ad62f218f2b44a8d20da5886f8af18f34c4eaee5585ecdf23459c1a6cd859996b996b0cb2d61695cd9b5e4644b697956c8751c2c4316489630ef2de4196e11f59c9f88d93f644b789fada2f22be14a8fb626857511f5a4ab54ce1)))
(br 124
(k 8 15 0x2d61662bcbc99e16b50cb98b5a365b86cccfaf2a389f8b597d50c54c33ca9ad655c2145ac914fd790cfaf2a394e2f256caf9531672f233abda8e618b999f1535bc31432cad95223c34c9b63ca38a998f0a18d35bd791690b9aa65bccfaf29f97f28e538478489790a1ac65897f1125383e8a727c23c5e57b11214e6289f08b2f2659520d314e6289f92232cab18f2fe5f4ca98b31a4aad628e5e4b397f30cdb057ae65f4bf96d13f6341bc54c750ba1665b45fc6524427c9d5e40478f6588a396e28e598af5ac7d0b105788f2c56b13e2a65b97d19b17d5ad4745cd70c78bca7e13f5e5a35acb1867cabaf2bd85bd792aec588d863cb351d6705d4b317729d6b0daaeac788d86c4b167d7d50c1a6bc97556c51cbd8a3afe1472a57d0b19222742448d2f2c78dcb1616351d695b4df)
(br 84
(k 8 15 0x9fae607b5ccabaf245847c66d3f36c5b832aa996e2f254cdb0bca7eb5ae65389f8cf19b51c36d530af1b62a62ac8b07d09f1166d9622ea22c22d1b33d6b0bd8ab94746ccf1531066d94e05fd532ad7505d112699630d351c28e6989f14a28e55a7e8b9c614e17946c46c458d35accf3bc1a61a6bcaf65ac59d5b19116347ceb30c4fc59caf8be8bdaf211b5f4bdace2f6bf85ec692c6c8a8e16751d6b02351756c1a6bda8e28eb1a22618378b195b51c51c51d6934c1aca3ad62ce0d35ec8d96351c1bd6b30c51c2f6a3986196b595615f11756ca3b22889622ae47c1bd43055a8651cb5847ab621c449a628e0ca5888d2bc5acaf80c51ed4734cb58568deada3667807f11e328de13f236379220de368b69561226988784d9a644962035936378378d31ec4389f16d2ac0f6cd9ad2845d17904d8de136698a369c34c558a35ec4189f15b2244fc8d96332c1163288309b34cad08329c7536cdf)
(br 74
(k 7 14 0x1422c68fae616338547027e7098a1c28f8a15cd530d316e1c2a982c6c796f38444858c9fae6509b60b79567091b15336ccf50c31632aa9a3e1732fa316d1abe2ea5f457d1b56c68d5719136232ab4aa62fa1a15f4c8b46136caa8e708ad8c8af662cef11f3acc31a334a19b1c2e0977654ba850c8d88d9c2e0afa1b628655ccf1a31c159c55d732fe29ce111b30d8d5ac15634d7b0cf6445d49f0b322517)
(k 8 14 0xd185891b16f5659d0589a35f5a914311b5f5a51530b136c70ad214222450c9f95727c286d89623858d0db13f1a633c34c314cf2aec784fcdb058b6a634e15ac2ac588c507b8d336cad54c8b0f11691d51e4509b653af21422f21eea195b27c50cbd96b2b60c7af2564a146c2cec69693224499e0ad14256c9f1126d8be85e56b5a427eb49b62ee36c31ea1ad657c33c6d96b59c2b55b6c4b137c38c5b4bfad21e2c88af82f667ab25a427c589b6a1863d3f5b42f62f658ace5fd47048b225d55b37c634c8b6227e0e345c6da8654ca76b46d))))))
(br 136
(br 117
(k 8 13 0xa9b321ab22d5f099aeeba85383c9752c5570604a93325256b2d25fd3f09f96a5dca9832e4f8ab54c57d4318131a5d45d59d4fd6b0a30cb1b6438af8a1aa62a69f9566889f8b593f27c5ba66b9814e2cce14ec50c56c6656d15f5ec29d7f16327eb4a765889d89f9570b156cbd9be4cc9f05cca72d46d8b189d10e4ccb154c6b09d18f0508c72ad9954cb185c8b58b59732fecd95657c316b58adb022beb986dafe4f8af96e332136d699d54d3f5742b2bf8cb865cb32d6ccaae16d55d771972feb18bb88f56c5ec14ebfa1e65c43d7710f58d530bbb562fe54d754ccc3)
(br 113
(br 88
(k 8 14 0x11e27a4f8ccada1a8af94a2da165690ab169234d10879332be3c8998cca86558b5857a7645cb491a34c31e21d532be15e9d8b596950db50fc15e345430a91a29d9530579a237868b2a2a650c8b15f2a655c23d630de34d1715f15611634d5737c13e11ec78f222c21caf4cc6b18f0cc93eb58d118f1a221c43ca754c2ad335cc0a91b452b220af0456b5e117b1a27b9635a409f7d4350b697f2e6228df9f50df1a2d691ab48378a71a2528b9b2acc858cd156547)
(k 8 14 0x22e4f8af94706f2be4f93b2cc13e5993b29c13e9d846843abaa395e11a0df5fc26c57af65cd4718f50c63cb997f1ab0df3dc8d1732fea38c7a86b583c8f70cca86cd8df57c5accc8469be1be1be4695e9d8af8b99432fe57d6b15f4ec2feb495d17f2e62a56d19933abda8e4f862c4d9755fc6bc8715d1a2af8ba8f71471f44cc8b14e1693dd5d1cf344b9b1ea99562860d65cc7b0a70a750c9f0a910f2feb5aa60ab32ea9aba6d8a18b9a8e28655c2a42546967cb98578bd8d31ed4766c4eca3822d432aec686f95e2866393e0b927c4ec284489755acb31461be578ba91725450ca75dc13ea39772b6ae84f977294cf))
(br 123
(k 8 14 0x17f0ca9425253f5ac59d470b3a8e58c51d770aea8e2fe0f6b3aee508a3aae619be13e51c30c3ea6b56d19959d4737c2be0c35acab37d492c41161426fa8e116a199e0235692c5471866885b4b38b3af65cd470ab4fca195334c33615f2cc9f5ac302b58ce93d0d15b57b0ae942bf8b68ccb3ab9a8e17b0b35ad4755c29c574ab186a985ecc5aee17b2eeae96751c142618ca95a1865385589f18613ebb966b582ad7f54d3316b0b333ca98b750ce116f17f15d63c2c56319b0b134c5585593eb58ca88716963d734fc57427d6b05cad6a18b58df2c55f18614e27e63cdc8b15ac332215732feae8c354cdb)
(br 112
(br 97
(k 7 12 0x19b0df2ac22ccf59c5f453aae2fa1ab1ac5391ab5a76276b185cc1ac53a1e13a0d64dafed684f8a72342348f54c0c508b284df08b33c2541e49d2bc276ab91ecd97356c1562843c84395b27c5ac56d771bc4693a05089b5fc6293e458c58b3aee5fc2756b2da0dead95e1771bc2546516a2d2508d68f2baa66195254674688bb92ab48b38cc92ac08228d15b433a4d98115b6546745a59511abd97757547)
(br 169
(k 6 9 0x66caf98e21c2845cc1e4a531c9f0274c74ccb5863aba5586596e13f29cae9b60f63164383a94e05d29cab0a72dcd3)
(br 187
(k 7 13 0x17532c5d4df0cd93615e5d4ab8aeab66f863abe0de336ad95f32d17059aae698ad8c5a665b82cc56d8f50c5f55733c15b27d9916b2b6678ad9a605727c574871a265a8e0a52d41472cc5393a28e56caf0af166b19be2dd3b)
(k 8 17 0x13328659c33c8bab60cf9beb386faf656d3b2e62b616a06b4eca39632cc1bcaf02c94766428eb397f4fcab37c8d0ada8e1be32aae93322ebd9731175f44fcad8bd95b51d8f0b495b37d3b1a31475ecc58ada2e22c31c6f96a27eaeabe18a2b415d284df2ac5986295e33c332b68369996046355d7456b27c1be1be274af5ac1ec18a4f84f94e2859f0cb14e1a632c639420f658cb357434cad07b19652a2e0af17322d4333c14e62829d432c611e29d3f2b4db09f28657c99956146286538538ad27c1be9f95f2665586796606d8f6538b358c1a63d8cf15632ab595e3485b459d9f37d3b0ada2e117332ae96315d4fc5b4cfa766f91a0af2cc574a10ae859ada468ae96d27cdf15d34c27ccf51d9b))))
(br 97
(k 7 12 0x11a19416d165691f59909d116a4831699aba56c59c4e95709d2cea385f99b56c5aca3916cc8a3ac609b51cd324432aa497d1a95d4b485a595169234a4b3215b5241ad59d6904589d4ecabafacc8a3ac60616657511428e55c66d5b1244cc5fcb1a8e5649115b5a55d28419b45d5b1690d093a1621426795b665674ec66c59c4e8be96d56d3b13b2340fa1ed7515e99aee11a332beaae022a76cc88d2eab589dac61676045ec2357f2dab496351ca9)
(k 8 14 0x574c897b27457cb58c6af6cc8c596b4fc59c2cebda8e3169f8c097d28e5b4235692f69db5a2d62fe675470c5afe9f8a3ace316af859d9f17f51d3b66c27eb58aca762f65b468c50afea38284a398b66462d3f57c9f16b2f65d434c9dada13e2768788b93b57c6989d956cf82fe56d3b67d6913316b4fc2b6468a115b2d63796915734d1713313f5acab048ab25f4ad8a49915b443c558da0862bcb193f5a53b1ac0290b2578bfa7e58d691692ce65458cad967644a9069aee1635b4adad21ad5a57b1ad2da59d7f66433abfab2a39620a957cad821ecc95f1569d9620699622ac6b09f5753f36c59cad856cb38af4ecb10ada76bb8558a1116af95d13b09134d5719b0a156c1bd7b0af1a44f8698ad95ebb85b5990b32a4b151ccf))))))
(br 186
(br 124
(br 109
(k 7 12 0x346b7ad61be554b3b1ea187b8a199529c688c7a1e1621a2b9ade2f216268afe17f43cc354c31e37d1b0589bea1854858c558bb254d1346cc8688df5ac37cc32daaf858cb9aa604d8c5116548a5169332214b154d790a70d714ebc8c58a763c1a653ac6b5828c59d8d25429c654952145a4cc962294d116b1522ac59d5f37d3f)
(br 111
(k 7 14 0xcf0b78cf1bc32c8d90e19e4cc7b13ec78bb95618f50cad97b18f46c50cab57c0ab1843513e2be1563685d2c4328b90678ba194a95f416623cb103293a2a4cf8cf85d20c2c45496a14e4293e0854cc20c5488f0a72146b2ac2e45499e15523a4f8ab16233c6e454b8ada85384fabe33cada36b582a44e88957cab8be96b4ccc3)
(k 8 13 0x5ac5584fd7317350c8d855aa65b89988d8ab173295530d157c1acad83c9368b98e1171e422c418ab13322e174871b11e4a51330b75ac2aac78b345c891790ab1acaa854d793148532c116628890348a763c950b512a5997933c2b64cd6b2a62faaf8bb8adabe266b58de2ee266b585f51b57c43d532dcc30a19162ee9981362eb3632c3d865ad68b8af9430d154c294bb9534cdb50d102fd5329457c4fad68b8a98bb93e998d62d62dc688b3a66b99ae2f22ac27e2bc67b1e8b8c316e17750c8bafa0a712a1122559513a5b855b42a982ac950b996e27e558bc99e5385591e1564e8a183c89533cb3186b588b8b735cd3)))
(br 112
(br 164
(k 7 13 0xa55dc35a65de13723366b4dcb1a675592fa1771d42dcacb5a2a65dcce94a33626637d77056b3634d175f5c908b94a0df1773455b15b45cabafa0a5345536640daa86bb8a1aa612a2957d664664f0b3a0a510a2c4f0b3a2fa22e2faa1aeeccb9232614a11214a8baeecc899afadcad617d664b58b9aa6ca8ee8bbab21595ddad34e2b2cd8cdaa62b659c5dd5365468c5dcb9bba3bacd8bbb2ab584e895061294d68c35f581)
(br 104
(k 8 18 0x1561a8de2b2177186558de186578ca0a3664c88350ab1570b71568ebaa3082dc578351462adb10a36842fa63cab1462a65b8b1986b48d24a823c6987b2ac638a31b432a1863792a6281a8652c430c45caf16611e11eb4962069254b71d411eb58b712a5a811e2ee43b3a3094a08f0ab21c69065a2e0d20d2caad615632d5f11f30c6f037d5f2ac2ce55855ad24382588f8de61afa07522c1a49509529c47c30c58ac657cad847c6954c8f36c0eaa18249692a62d23a83a8c24788b061254b70bb8c25295a2d657cb4829cdb0b11b62bc29ddd1176556b0db294afb3606f774ca8a519516346cb75dc0b720c750eeb32184a50b10ea698ce829d9d34d9554c85)
(br 204
(k 8 19 0x3795a428caad617411b2865cca99792d2b598f7747f5951d96b41bcc699d21436c684b4b1e0eeae62c59b5ac5acca9a154c6546558f0ab5ad77174a1022ca11742b48529404396623ca50d406a5590a08557c50cbc98d302b588e8ce9cd16645ca56e4fa8ec8a5654ad18404796227450ad616929c5a91763ddd1176b4fa8509792dad08538c58d606a598a12947915f2362b62c68dafa15f2dcb50790c2a98a18db15f2ac286d585999e3d89f8c69dd50cad93e30c23aa1aee18b2e659ddd54c528ad9435f56b0308b5b76ad8b59cd58c18553054cb196b145cd2259525445c095475630952cc58cb50a110a6fabe2be45c5f4c366c2bebf867d1d2fe8bb1e12a2242144493e2f25882dc4fa8645dab186b586846f0955f430cb71435ad770b50b113e0ab50dab5ac1bf1ad5f45ca50a50a57d473416ac79631de2e6bcbbab58b5a2e2d612a2251d30d531cd65459)
(k 7 14 0x1b159c5f48dabe0c8a86a98c3654998b1834d1d5ec6188eabe2f6a982dcd362c1bc0c26d95a2942fab3986cda2e0e6862d1714e4cdd96c4693023422b657d8114415b605cd1690ee655b1224604448aab425a4554a998b6c4796b495045d7d66c36c6c58f474a9857dcd16d2ce56d810beab657db11534cc34c50d5f2a61b15f46dace56c63d6d45c362af9532d5ad2f25ac6d))))
(br 109
(k 8 15 0xa982ac6282e885079294ca9622b4174b3952a9b3231e3526742a5912925fd531432a6b1808714a508759622a55313f58d995e4a704fa864fc50cad8c7b3619566d3f23acc8dd99b52416243c7b8ff8cb0b11427ba7e1796ecb9b4e1eeb3b325bd535ac2be63cb115f1914fd9f45c50c14329c6913f28c23c6595614e23c4395acd842853847d691d4ad18b15a08734ca7254654a31521c61d4ab54c1ccb1875b1e0479eec79160a711429d63214156478165e1332caaf25883a821cab16e4a8a915a8e823c5923e20c7b8cc90a529a205691621d1f2fe34ead83aabe58cc30ad18645c28430cd369c22e65cb3b360b159d8f50c11227c68a862a450c588c35256b0d314e32e56c4745895a46d9b186b1827d6b23a0a1ac68eb1e16746ca48da9520d15aca495acd8c595b2d2d6a7e03296d236cd8b12a42b42d25fdbf2a46fcb39432c5990589931528d97b0b156c2c4cc82a59927d436b456cc357cdf)
(br 103
(k 8 16 0x18f1e2156286788789668b8c31a4bc866cbb8b49592b6236afb5a0872b4a91a4df00dac79c63bc6f19929208dab615aa1afa57c6f37c525592c4162788ef2dc166a48a18891526f850c953c41e437c8903dc3988b0fe3e8478f222889664392be8da1be54962b582d634254d8f38ca917b18b2f6d696b0a956c2be54a366f8cd89f2ee21c63d530831551665e5a117354ca118f2f23c8bc96231e448a195b2be5dc2ac56c7b15f2b655c9f2842856b1622d6449be1162866f8b13dc21cbc9decc85dc46d9b37c2d42b4589beb5844b2a2ae2f6bb8df9572eeb5966a48ba0b522c0a9ae63c8bb854b368db322eea48ba19b2ee54c61a92788cc9ee3bca5)
(k 8 14 0x1552da56c58d5f2ae758b38c5a1e16e4cc4cd591332c6529d6a986ac6e41e4b14ccef1521533bcd15ac59cf71a60655bb2c6a4aa678803ea3ecc96929258afa2fa2c44cc89332b5856d1f0adaee59d332a466454abe292ac9be0a715f1952f2a9ae6758539de2a60eabc9a208711e8f95330c2d4619568e8344ad057c9f8de718d315917f27e378b197b2d6af82ce5595f63c1bc559495acdf1690ba0de7195934c6b09f14a16b2acac9be31e2b26fabecf84ccb59491bcad149156292698ad3c4b10df0a49beac8a530d17)))))
(br 66
(br 124
(k 8 15 0xf627d8f0aeab65b91b0a72ac2aa5b851c9b5741365baf216e4f8a70a72acf70bb98e5785aca709514e22cb71362a65acab34c2e651d9d05790e27e558d628e57429c55af2628998cea8e5e428ee2abaaa85dd1715b19b5fd470a557c31e538af14ab58698835e44cc9f956cf99618f654654d108b13e3442d6b9b2a31e5bc9f8b1afe53ad22d6c68314589161a60daad29f97f2de2deb9aa6554b194e0c52aa674a717328c529a2bc862d3f28e332af82fec58aaae659d9971459c54d8b5a42fea398b6c45a45fca393f7145fcc7b2ace8e295b0a751c31e538c79c52ad535e55d36c3441792c46f1560de9d89f63c32c4783596614e2bd3b08323619620c8d07f1ee234b313a1724585991e2ba539562764fc574b323633e6593eb5809f2d4e11692c5790b5b3a9e8bcafe1692c5670cb93eaaa8e19623c5389f96b27659caf95613f68434c7155d6744fcb4b2a634b936cdf)
(br 109
(br 169
(k 7 11 0x1995cc255691695bc6745559919965427eccadab58474529b109f94ace85885a59d28422cad0ce95a0d36756d29c456657919516216f20cb684396334c5b4ceae6538b695a28c529a20c796f2fed8b2a32ab49a905b58f1a6b4b3a0ba362674e105d1c2c5b320e10ead888e95a2d22b5c55e55d)
(k 8 17 0xac8bf97363427e6fad2292b68b4850d73564ad8c6ad6ca8cc822a8ebc83dd7b2be62c21d7311b63c63ca398b5ac106a3ab6075b1eb98c6ad62be32ab9b169faba32a564b685b4b482e6c7ad259c5e56b2bee29f511411595664368d8853b3211e29d690df28cd12c41b12b55d16d0ae9561562f2538d2ee82e6635b1774b1114292ce8ba0b486d5692c5dd31a2283492a15a2fe5e48d95b17951c9f0b49562e45d0ab1723a86a5472b631a9f8d2ae84784796227e51ca714668b8a18d67c8f8ac95d2d26653f2b62f24f4ce8bfabaa3b2acd866c791561556646756d16b5248b0caa925b45acb6b32538d129427eb498d0ab0de34d170c794705922d995e415b5a4d4979362c786653f5ac2ac5e48b1995fd4757404512aa3ad2564564aa9495ac2d69faba18a50caa9792feb194e1692e42d6558b16642d65ecb3956a48122ccad2568489630b59569f8569122e55d37d1d))
(br 112
(br 174
(k 7 13 0x21c6f11d2bc46a2e2ee55953177177654674674c7b2aa98d8abe5b862cb70bd8f631e5ba2ee28c68ad0b98e093e316bf8c5aaacc815ae09b56658d71416e2b4896540f74cdb12a66659d1330376c5b32e29954fd695ac56cbf96d1b16d4d28e29b15a40adaee5adb15546c57f65405baeead8b4b1e1a6a98698cb66db118f2ac21c56da715663dc55e4234bb8bf9775a4715796754702ac8d2d2ce98d1696547157911b31559)
(k 8 16 0x2d60a55ac8d0b71562be5acceafe0a722e2d5c532abd8ca9475cd1d664684b59952a65dc7958f045d9171451c539172d6caa3a05fd6b714764a3b2a8e8ca9e536a1c563cad05ed4737d9d0ecbba6d4cead622b323226746d5a42555919518f254acb1a0cf88a2b42ce55456a3ae298d16728e13b63d692d62d2a9b3a33e2a6ce8ab15a153674558b252b32bc82d2228478a705594e2c857c7945ca50a52359d5b4332b59471995b4af9590ca96e33aa3ad214a9d88b83d8578ad1469d8de1952c54707b0e34eca566c13b7746f1dd51c5aca3b2a0a31bcaa837ada20ca518f169774106ce8ce8f65298d0a55b4254539a65baee14a654b6843b3a19967410e62d9d34c33252ada5baa633a5b48d3442aa2b4af8b7634b683c2528bbb320a5665b30a52dcd0ada16ec6b3a31aca8468c697f674ca97356549))
(k 6 13 0x57c9f94912a32a664a9aba2d25e42aa9d97929c18b1669fad61eea9aba778d322e19d0ba344528b18d30658a3ad62ad990c71ac450da3785dc6f28e5b456423569344369be16b38caca9218d524f145cb1))))
(br 86
(br 112
(br 164
(k 6 11 0xd0abe15b1bed09331a133ab5b0229413f5acb3b02342295776545ad5d08f2d614a8f967089177302184a53421d59d5b41d4508b10d20b32542b70886d7242cca51842b6348616057d)
(br 174
(k 8 13 0x6d861ad632abb8b38bbaf25b86d9330db4fc5bb1a19d32a1669e97f06d2854726c46c46c509b61633026759b0d189b66d7f51c18d604634892d2e28675c5142d1ad627e09b5fd476542855322c22c2ce6048b184bc85e4d32d2348cc942be866c8eb02302d68d8afa654ce85dc5d0a2185990bfb026745cc5fcc5b8a0decab624481a57d5e45aca39770b71564fc362bb9ee998d699554d6963c7d426cd88c7af2e285cc30d9b0a126dc56641366db5a6540c20356c4704b492a349991bc1b4a15f413e66d472d63365f4c368c35a5e5b132a0832ced88d35f46b5995dd5b)
(br 104
(k 8 15 0xd099d030b225285dc6103a93a1b41b41bd5b14e254518d211e1b45296211d63c58c56d1d186d18d1ace0d22ad1f19d5dc616c40ea24b42be82741168f9432557d11d04a8a55f5d533a308916640d20d2184955f58d0a9977294369d50721442b6478d20478c2528750da047d5b5f48f1a5b106906f0ef5dca511d1b4915e44ec13f2ac4ec7b1bc12223c518d26db3611f34c51c47d5b2d62c6af8459634ec6f30c2ac6758b1ad33a43aa610e2b647828916588c78ceb2a18f1a57d5dd69)
(k 8 17 0x1fc38ab593a20c4781bca522c610c79955a4e699d2f2634a11f533a11d16b2be63d9d19d2c5c508b9b6d69f55a4734ecb2a23a6758108bb5ab68378a194e5298d2441d91840c234c6956c52b6266408b30c610e40618de45883664511672ee37268cbbad61ad2fa0de43ace23c5dca995f1672e6ca97d47c59cab9666184791f29c184b56042be55cb1afa1a4654be89f63d8d1993aa063dd5474475817143a8c21b62cec78b36b439ac58c8b1e0a7186ea839244bbb2a053a3a27c47cc31bc30cd322463c63dad18f6542c661ab6348698f72c61862667b8a71bf664615f5692542ae2be5ad81474b480f6c08ea645cd169674c696d06051b2ce58c6995b2ae6f89508b13e5dc58ad615e3dd3322ebe8302af96d22e6d9530df181362beab616916959c5b55b37c57cada2e2d4c0899848ad22b65a4d331a0d31a57d6c58f6b4604bc9332946d))))
(br 119
(k 8 17 0x2cd771530a118f1bd770b595b1bd4757423ca70a705d05d15b28e37aba0ea688a72dd1d0bca8e07b05d46c7d33c9f0cf04399ea48d12c40613451d29419e02d976b38a72dc67c5f9951991bc1bd7d56c524b388915e5ec2c5995ad3b15b2a602fdab1bd3b59c15ec68f70bea921bcb15ad3309503a8b98d259816c1ec692dc1a46719921d671735e41ee349420f669b461160956a4698d213b59cbc97b1d46acb98b39a6ad8de07570cb98d35dc14256d5d1524d8b497913a664b151c3dc2929d9472cc34579294c3)
(br 120
(k 5 9 0x1a6292588ae823c61058c8b1bcbb8ea11643891344c3)
(br 111
(k 8 16 0x37844aba07d2a42fed6848837952228698adabacaa8e019c8971446c9157454ad62920ee54afa348a3821d5b1162b62d2458125812d2549121846f1d411423c2ac1ee6192222450b32b48b48da524b10c7922019c91112bbb3203e9568d93e14220c51cab3dc474d31745acbe8478de1221123796614319c4888f2ac2f6ae850d9b316b395715d292b58ae91211ead9a62b608f1bcd32a41944195e14757c51d7b15f292b59572867b8d22fa07f66433234d69244452925899e0d323c5388702d91e21ca90678a70872ad1b083156698559ee488a3044b320634655fcccabe316b6a363325a46656d4ec0a96655f1995ad4316b18b302af96d4fc2be66d3f116ad93e1520de58c284489ee3483a9a66182ad6716b4fc08accad257414363c8358c63c5e5472d669a3a1221a21a29f845ac6b483e8a10df93d5a4916645b5492c4db)
(k 7 12 0x47c870955a4b185f46d0d998b22c36aa6bc8be8be837b024a8142228de12adcb32346a484ab1a1990e6228538da58ad618b57c0955cd812da12ab48c088757d1f09551cc303a88b06190e8f8b191f63d5f15f19731618b5cc872f22e6c7a3ea98c796318b19d1bd530cab1ab5a7e18622c58c9b51d5d061061a3eb4847854c8f47c6348709510e14ec78a9853b36478de34845962294d1)))))
(br 206
(br 36
(br 58
(k 8 17 0x3bc8b8f709113e2bc4e8d308d8d31bca903e91a1bc6981bc9d3442747912215e28e699127783c8a9112758579e215e0b3224791a23424e8b49227b9862920de6884d8c303c86f2cc9f14614934ca72241ee0de8d96629c8d14713b2ba136a391a5785787b8b695eae827c6d06d1475743d95e2dc890af29c3449163c5245655d274e102366f8f730c689221be549562665ccbc86f2d62fc5758f09f15f63c0de4f8a90b32356b0a915e17b1bcc351c5ac0deb5922559be28e1a12d6599122bc51c8d11b1a60de342a393b2bd8f0d1274e13e428c5cc6994e06f23e5383796e0a71a23791f2ac5e49b2440de9f83792213629cd32a4db)
(br 98
(k 6 11 0x11a0bb274f91e41be33c6daba1b63694215d15e2744d8f22ba2c86f8da07b1b4cc89d284e104787d19e3ac36cf9174a9030cb49be3848d19514491)
(br 34
(k 8 15 0xce2c9564682c86d2cce108d08d0688f75a4ac9560b2539c233c18d5ad1d3ba1565dc156c78deca8468a751cf906589b1a25585a45929cdb24408d3846d9f20e11f24e84883b91a11f2348f2ac4cc274c31224f86a3c83e43bcc32342cc1f26f95611a4f83e4ab36c61922156688fa2ba156718df0559060f2d08ba1ad32aae8599be7b8d695d2b25a451d951812d235aac9952661596b4caaba559c20488de12228e4fc9d95329c9f23a559b606f574ac8513421dd2faccad2619421470df0df5ad1b1a667846c7d1f25586f8468de618698911f21ec538c336ca9)
(k 8 14 0x4888906127437c5586f81ed592ac275173846788b96e04b16e332a391210e5d825859274c307d14965451d5d47c23663c2367093e5985199e15d2fcc303ac9d2244896e3791a05b9122ba292575570892bacc8912349f0ae8c3234a10a495d2349d0df16e5486f82cc6f91a2fc9f0b71b65483d86f16e07b2dcd71a62a45d8c30b72fc9d3e42d07d1660df0df33c6184496e4f91a2365187c88d2ac234a10e416630d5d1592340fa688e1122234604893e451))))
(br 124
(k 8 13 0x2dd3354c66c5e4a99674cd471471694cd3b0a1aaa17ea99670ccb1e2755f0b734d170cf18f09fb16459531365baba14a22e33cb30cf0b345cb105b1a61122948b0379161cc6987b2741164ea7e5b85e53f13f08b67cab93a1bb0d422ca50cf55d990489167b93eb58658224cb2dc2f2588a513a628c58af91622eb58a39175749993b2cc2a6658cf0cf22c1d4d30b73dca738410663c3794e13e18d44ca714a2d858820c6991619b1bc6997314a53aa659d790b90b72455d36c14326c6788d94327cb90db13e5485491a06f33c46c7b89d23413acc8f72364f966031e51c8d57d991a6b6828eab95f66469afa0d355d790f727e36a51c6f1a6b49622fcdf)
(br 109
(k 8 15 0x10e70c2ac2a655942458a993f332c78aa95d17b2fe2bab9aa60b4a7eaeb1e5385a4a70a56641c629c872a446c14ac090ea48153664ab2442d255942332528b496210e3aca9114294d08b9ad2c785c85fd4727e4f95331aaead618f57c57d3f1a68b8b59492da0ab1a63dd4727eb4855858942b38b68a1172050b32b496228e6642ac8b16d46ca957c28c57ca393eae9be16211d11569063c9f94e2281648b2955315333233259cdf2a413e54c9157579)
(br 103
(k 7 15 0x6d1791a678847d5d37c5485483dc51d5d22c3dc8d99908b5747d2cc2a413e2cd995758f0449a66642cc548f122d170a10af95216b57d4946c2a4d30a96642844488d922ae9be0da575790d40459bec094229c488b10c09be17d302b58b15246d0c09be16737cd316b3bca90e3116bc8beb323b2ae8588508912cc284a70a906f22c508d337c50cf705e53b2a4ae9deb488a059ad645d491791790452f25891615622d1766415338c8b2a4a5)
(k 8 13 0x2f21de548548ef29c8b8a988d5742d25486fa9215f2945a4b594737d990b59475a4719a62927887797914e45cb72c41422245885b9222ad4913b22e1a65e4b10912ac508da66457c66d1713332a2d26558f5dc29c55aa614646aba09d1691491696653b234284872cc764664664a111ab4811eae9223682b2aeb5a142cc8f23424e9561222840f2285995a4b11145742c46d314184c08a98a4858b32b589daf24584ecbb94716b54d991ee538225990b61bd17294e1)))))
(k 1 0 0x0)))))))
(br 142
(br 112
(br 90
(br 186
(k 8 13 0x2b41c456ca9ad24a9a136a1535a4d8aaa2a6c082dd5f2ee1a35dcca867abea18c596715a5551727e17b3168b9950dab422b49faf2a981c454d55684794aaad22b44ab1ecc8555570d999e08b33c4db1e0a32ad770b131cafa8618633c5bd7931ea982c5792b69f9f21b55cc3e5792b65542bc664c0a7e12ab7a861ee102438b135c61ad60711d925421c63c9536a555b119512ab58b5af20718cf1c4950ead0862102254bc847c951b512a388764952b599594d1)
(k 8 15 0x1670a998e7b830d692f26046b45a59525455cb58bf98130c1422eaf233cf70bcb423dca394618f302d696532a9e814668aca3b2cc969302c895a35a2aa3c8cc8c6b42604b48d09813326192a0b4b165e4c090e302684b492a12a4eccf2b4574bc98d0d192acc8aa8a335c568b918e2e8851670855a4b11731692ce68caa97317b136bf8ca842b325fcc0ad6a386b98131a59cbf869ae662d3f3dc5a44282b53b5959171415d6042ba6b8c0ae62d6aa851d5d5e42dc2dd3f62c713dc34c254ae856af27b84a98a1995e591214169604954f5b1))
(br 78
(br 186
(k 7 16 0x2a60f96c44fd995acd311f32c1565b8c716b32ca715507257d47cbcac659cad85f59931e684bcaae5ac35d5f13f1ab146a195631e162b5aa668850d5f15f2d6559be1b304ab625babe35e362d997954c68c68c255b157d7d30c18b58cb589eaae16ea99a62d62dccc88132c12a4d8ccaf630aad98e0bf98b2dc499a154c66d5b1632be1f2adafa6182b451b32332e48b58c5ab6d897934517)
(k 8 14 0x1995ac8b9793223325e55d0ad95f6142e65acc31532dcf70f728c15330cf71a24a86f5790d10d11b57d147574ad17d1632d61ad5f457c6bd47614c316b062cb357caa9865b86999638a7ad882be6193d2d6c298d3221a216315b34c710d2125b1028cd159d995f5d90d882c4d15e4186b38289571571857d664254b3b021861a67baba568688619ee6041672dc59aba3c859d991a26046992a3321e4b106c57d30d3d1c5c50bc8c73dcc68a386f85cad67bb0a59c102bcb2216e51cb3aba428cf82dd851792d630a30d733ddb118512ac69a11471be14668868af2c886b437e489a25e59130a30a5e5a159d4d))
(br 98
(k 7 12 0x1991645e428e2dca75a463cbcb3237c29d912c437c37c7b05a53f6545ccb59636c458c5a53f5e4a70b497929d5d1692f212eb1875ad614eb995d664db17922e16228cdf179575670b195a15a4b8a38a68a3ae6458af0ad0b75353f28c5349504b95a2dc5e45cc154ad1bc51c8d14d25ca30b4a9a4aace10a16e22d4d2c4910a306748b664322638b29b68b859caf5ac28d5d2141468b8ccaf22e8a39851855ac4fd790d897936d5d53479)
(k 8 16 0xa6857a2e29c53468cba891169534a10a70b72848534c10aa18284850855d5172ba63808b1ecdb13f2ba51c6151734c852e45a436ca3a9a342534791173022e57530c16e28c57857acea69a215614636c2048f979664a495d32c5b86182ac8b31e6d93d16219e12a51c8b0cb4fca30a48c34f41bc6192a0de204a32bc2be2f6a396b0a155ca99867b92205195e6885799e368ae838b320b72044aad231611762ccf1422a62a6bc93f2ae5ac5e5473dc910ca8c89692449529258852450cad8c33166d922122588aa30212ab4a7a0d118b66491091524244f727a248524df22e344ae9791b4d32b40524c3204cc95d24428cd12b48d))))
(br 104
(br 72
(k 7 13 0x4ecbf2ce528950952f228cad16332227414ac898d30a4a84a838b8a675990c50bfa9a2649d0b1b224aab215954cb58ac99158c336bc8d2ab213ac8ab619f274bca765f84ed910ce2760c4bd8a9b224e9467984ecaf2ce22c664bc8b53e422d5937c664a68286b295e5282bca519eac88d16a71847c22c50c8f9a67995a1d428c594ad0538ad34cf331422c9f8ad294db)
(br 84
(k 8 14 0x5f852ace5d433cdf0cf2642fceb030c755d459c9917516a5b82d57524c17e3884e89959cba94a7986c48f8698e62c6bd9995d4529b61673142953f1a61624e867cb38db47ca393f1131b669b0a2f22641629f94a27e46b3a1731bf5e4c5342235950b10f32546d8684952358d1e536a0eac281bcd392a34e32c756c41d5791d5185196ec8b99a16d422c5ecab9e63bd792957553433c619750db10e24cdf0870872ae665671460556842dc21c9309736c75332ba82ea3490e28d793ccad)
(k 8 17 0x15a18f1265ad675d466444d7903996228e6f8a317e28ed68956c428c99051d736c4162b58df5e54d0438c369c37c735d42c57b3e41915d4ac8bf57ceb1673221b12fd3b06f16751cad2ea778c78bf0cb0cb62cbdaae09717eadac617e2d65ed5759c5bc55cbf2ce5655307f18f2f65bc8f50c196295b10496442b455843996308c79532cecc85f4acaea2ea4994d0c4162ba89915abda3e0bf6c44c8c895a9d9e63622aa2c5992f21e6b281f463c6d1f20fa5b8588ea188f8b3218416e408678e31c43e8cc8df185655d42ca2ca79aea2483cd652b4b5)))
(br 98
(br 117
(k 6 9 0x17317e0a72146049916b1e42ba254992d4b71562766183d8a7143276b185885cd6929c29ca14fc30ab58c31e46745893f0b5979674796640f6d58b996b664665630cc9735ac6fa7e05d6645cd3f14d58ca72a4db)
(br 121
(k 6 14 0x1590d30d32fcb3aa656c1265f46b96218f54cbe869aee1a6b79572c65f8698ad95768caeab259d1f054d4d5748b96336c5f4b58d708112aac845ace0b9952cc9630791722a4d317316534c9136d430990bf36d3b)
(k 8 14 0x1f417e4591717454c990378bf0d628db1274b382cebc8d32ae2f2b59525a54d08b04d8ba8b8c318b1a92d6b298553430aa6b6213a2d6d89323c80fa29c698698ccad62f2538ba54b3a2d227eae9b1054c8b5e4698a717328eb4952a680d323d7916b27c8b0519161bd5d16528e54c9d8bca7e534654d897958ca7214db15f2d6122ac84c8ad1462fd3b18b47c09d5eca30a959d47165132046b16c2a9a29a59ca906146b0c445840b322ce5490a2d61792f659d472d655c2b53b244c316a5889d8c5aba09da26379522d4cf08b17e0732fd3f0ad25c4fc5954334c5a45a45d2ce09159c6995a2d262cd8ac62f258cb4a9a54834c5caba1431695e4d304da7e5f9020ad34c2d65697e19d204b16642aa698b4af213b5a4bf2a4204204b125c8536cdf)))
(k 7 14 0x638db15235c08f34c57917214950852445d437c4c9a631c614ba9ae4e8a994904392a31e4d8b9162a189f89fabe0bf67d3b2ce2f662cb5aea10e2c5430851672654737c079594c08a312a18e2f29f9473dc9907baa61794fc2a6bf98f2be899962544fc899a60ca2541a632af25890a19eb382f2bf98f19e2e5530b150c5ac588ab15334d3f0932d61a6c78b12557538cb5))))
(br 98
(br 166
(br 120
(k 7 13 0x5f84696b2ca2baa99ae2f217934ca10ab59c26c8b16b2dcb1089844c51a8e5788f2be122204bf3442eaa98baad62a6b98a3ace28eaf8b3ac617651d5735c54c2b54734cc31672b61ae2b269869962a381e4bf1a6a98ac8b150cf30bf15d2e611652822cb5a1e618d354caf8458699772ce67c2bccf9568b8a72f20af28cd150c061a6a345175d55708b08b186122578d359c2ce5ccaf2b634d5908b08b30c698348b72bcb151ccf)
(br 111
(k 8 14 0x142336538d30a71ecdb08b8759b622e57b6238427c1f4db0e151d692c444c28eb38a3ab633cb1113045b223165ecb595b2aebc96227d170b123e1ec51cad9a62ce5d489aae2b62feab97e15722ca330c23e618af8a73ac23e5889f0f658c9b0ad8b4a8e618b134cdb2a451c28c2f65755744c20466d571a6ad856d7f2a456c204c89352baab97e618205130e128c5493e4e858d7f0b1afec88588c362c6b4ac89ab22ad89fb0a1ad17b4d5910a197b11b59dad5a45fcac9675742ba4d4c30d32c57915b0a351c9fb0a3482263799e688c595b13f5fc6885fd5b30cb29b614618559c2b6c2a2e588b39c228656cb399e1692ce588ad986594db47c28c5ecc58a39795fc2f69ab22614c327491)
(br 121
(k 8 15 0x34d6302ace12545f8b98bf8beaeeb18ab8d356ca98f22c62549a9222e658cab9520ab15a0f24e9a624454ace6182fa69861ace3c8ac92236d5d0a917e0c28e6d88b3b22215750a90a354cb19162c6488619a61672fc9d3445cc2ce3c8d70a33449d173159146379220d75cc344ab2a42c45ecc32ce6982f2c8ae62ac29c254ad98609130cb134caf51c58c4e8a9826cbf5e4b39a617b51caf0b132c5bcb58bfac659cd71472b66da2e0de2a45d4ab12216231eac8b19b619eb3ad61ae8b83783794e2ad79059caf11f5dcc7a2e152bc85dcc796f26ca734c1d62a44e8de13a558d334543)
(br 117
(k 7 12 0xb1a3e0a14fc8f868a860f2bf8618574b9b1e5fd532861621762dc7b4fddb1631432e6a98c89732f29f85ac645734fd7f29cdb04590a1731791e53f16b50c7b0ba99130a5748511a5381a43d92a2a6518519864e9c22be19b5d4af8bf30d57)
(k 8 14 0x8b0539523e8d30bc9a63163c863c9f96f2b651d792a49b1471530a751ca930c1af2aedd82aedcaa6ba8d3045aa62fc9d2a4d4855c2c4652a427c194a92642a47d11a1172a46d6c430d690d1916162275a90c7ace16b51cab9535fcc598557463cb397d30a13a28e57845996b5b6215d5fc6c5752fa615170a92d21f45d4bf93a618f26b8488db07914655c4e83e56913f1e45649d29c22ca98459b6614915e412a19e1b4b108d162ac8db22d6b04895951c35c1464889d56454cdb22c5e4a75741bc638ac84b8a38de518379b64886393a688a99470abb624a959046aae28e56caf1752362b2a382dc53ab28f8d786c51f1ecabace4e8f228e2e64591b15b2bc2e6a3887aa615eb39575e435a3449ab22362c28c898556457459ca3173565792749130ce1)))))
(br 174
(br 206
(k 8 15 0x5d35c6b46b9e618f23430c9d0c7a66d69c217b51cd386fb2a66ca318f2beb28244ab986122604de8af0c32a651cafa36122236b490a70855c6b8f215e489e611f28e799a627e7586993f3c5590b59a613626427eb59533e4d704098633c22c4d8ba2b4f108dab2266b59be09d30c4c9d65f8b28d699b0cc8bab593a0cca6655d6b37c6785acc31a6788eb44c2ca6f82d87c9a612234cdf51c63c428c7885664664911a6a98758df1229f8b98a3848a7e9a9655e4db)
(k 8 14 0x3520fa58c6b86d8d73cc7905e4d32ae16334d673cc30cdf1d65a8c097903eb026f9221e616532ad486f959244db0ac9d62b26f8564c298617e7986f95936c9117d274990d31b637d690a984d9f26d8409be1b67988d665d905e49136c08b5acada2613a26a4897e38456c9f11333c244bc981091664db37c1a65acab9863845f8a39b67985791317e7895a0b534c34c5a84e9aeb380b2302898398f228c9d2ce6b9f20b514616a5f9866f8899d61a61be489b611a17e4c84c9e63841e6488e11a4654db0c319e36c792b4028ce1234699e637d670e12f20915e4699631d4db0f304a9e6b391315313227c708f936d95215b1))
(br 190
(br 120
(k 5 11 0x1021861866b86199e27c58aea3e8d591a0d75d4bc8ba34c34451c28cd130cad)
(br 78
(k 8 15 0x5ac5f9632ce186ab8b587b0f228c5f9321752b21aeb3a66181674146e69b11aeba83dace8b856af203d8d255ca30b397517528c491e46c49530ce10992ea04928ce134451cd31572ce1ec30257c7b13eac851aea1675acaf8222cc902ab8cd89709957c69ab60d217f2b4888ce91155c56c88aea40869854aae604992fc55c204d3564664265570b2519866f85dd7517328c5d44c868ab22544eca330ceb1730791a61a6618d10ab8de34cd759c1c28892a1a61733846b8d31f23c870870a66518558a314a68aea3023026984cc5d0d6b02ba8f2ac82353318608f30c1026194e234d105ecd111a61aae186698ad2fcf3)
(k 8 16 0x1626f88888b8a72c63457536c29c36d171a27982c5753ac0f63e4db0df16331e37cdb5d41bcb104ecdb37c1571bcdf2c5111f459c46cdb26415f2b6336b19be51cbc8ba9632e4529b61a6798ba8f31be6b80f66f8a736ceb17413e1a6ad8baabe14eb187b36c0a32ea56cb38ca28e6995737c157204df2fcc32b41663ac7c88b8c30b33ac678d70d73e48d0fa07b6ac36c7596b6645d11734c1757967429c14a798db0af12e28ce145c45c7d0c71ae3ad33186ba858c469f2186759320f608f30cbc9a62bc30ccf2b479)))
(br 206
(br 70
(k 7 14 0x13a0b99463c8af04907b3320b6b48f27c89135c117564618999171b110ab395e3c8b10c293a1e4275590cf2cc27433cb3244a338438446cc2864d1b564564b298517e5793f24410ab395505ad67245656645642cec2824957564c327409997e4098530c588a38af2768882499e2769f8855a4df1690b9b227983c9695641462fc4930ceb09f8cf16c15e67966344f1)
(k 8 14 0x19e1a237cc3054986c08b39b60c316213b28e61b2a6fad21a61620752a4c337c9aaf222e16211f19e40857c812de6d9226faca17934c28e618cf59c12222ca515326cdb091344f3051aca2d2588618b115e0de1471bcd128c9138413e1267c87c96e1f24c9ae3ac6f8564b3933091344f30812dc2645d4ac902618688d719957cf90813adad03d822eac8811edad0b39467c8ba708af87c8bc8ba15f3e45f9326b85f9751a6798ab9d62f25d4e1069932186758bf9be0795e4489c2aca6a12e13e17e8b8379866b82fcf33440f26b9f21462441ec2e81ed672b2998a71e4e12949d))
(k 8 14 0x162ca90210209133d651692f22d4c337c0204c35a4df0df5d5952a428c798b13442f662c54d75054aeabcb2a2f25282c5690f2102344bc922b29b61a63cc344c33c41a6b3827ca90d32444ecad8a32bc13e548af5d40bf5948114206557cb39522be56ca3922618369626f81a64d8b495b30c34c61aea08156c9f37c3c81a634834b026f850cb79be1beb397f2e6b29226d87986998678b5a0915e42c428c8d10259436ad20588815a4d15d466428d8106d5a4588b56b4e10c08bb8c098559caf84cab26f857c59c6937d75175099564eb0d12b217e6c4d70d70814cc68aea1862a61749517e2eaac9a6798604b39554443ac6186147b186b38a315f1776655b04ba2e2fe605331a2a9851aaa0811244cc79565751752b4e16b49d)))))
(br 86
(br 104
(k 1 0 0x0)
(br 112
(br 154
(k 8 16 0x9130c21462c3688b2ae488bc96b2b6d89a614d62c478428a69222d5792862cc59420c5a95e6784fc9113a22c678214df1432b622c910aba86538aba2e6984e82748b2b6378651472b655cd330cb16443626f88b9461992c4d30d8aa628c14ea9af216b2542555b2be28c2f24388f9562555330c54c4a96e2e45ac619a618634ccc9624e85acb2a8656ca9847cc597954c21cb998b2f233250ab63165b55730c6996aba82c4ab0b151c2ad5316d2f21492f25fd6b4cca98afa3e0bfa8e57c8b142489862a62bec695d0ab95330c48ada5a8bb851d6b30c186b595f0c354d8b2dc51c5aca996a679ee3321be1be458619ee4885c8b116f16f54cc595b27e16d2b661a8e2a630ca1244d31650df2e41bcc31841a619e6f867af2488b91b4db)
(k 6 10 0x2d6a195315d0915b4b495346c0de4687b2bcba850dad32a2ea3cc2845748f26d5334c11b204388de5d424463d6930269aca2b62ca8d855c9b54c302a4965095122205ad4ec6046059551cc3))
(k 1 0 0x0)))
(br 158
(k 8 19 0xaf33c33cc31ae468b16c46344ec1364ecb5b5ea385999e29c13aa386bd6326c69861aa63ab0a14760426c698ea19e186a391a11a30254ddd63d5d0a998e52859cafb4206f33c54cd363dad026c4baa633c5384ecd09ae54c27c26d536c5af6145ac4fb2a2a658d9119b13b6b42448d6342bc2d6ae84baa66bb0209d54ca198e2f657459ca997b1ec1e6a9ad66982cec2846ad69d9532ae1b1091235852f632a59d8151cc31ad3227041ad1b58150ca4aca889c214218530cd0861ad6284d72ca28e2dc28e7b99ec08c70c32ae15d51ccf32c2bce326437204fdb5604c888bb420cf295b154c54d1b13f0c71aea995b2d64fb0a708af8dcad63baa99622a6ca833d53149384c314959575)
(k 7 12 0x3422a6ba9ae1a12ea2e99e30c31eba9620cf5b458854c799ae31c61aea3e82f2b69c60fa6f9f231a30c678d71be4686f8c29324e82e844cbc9327c8b68b68cf3c4bc9eeae835c50a226c4bc8950336bbaea2ea6155f181362615532bad693a0f715f614518b127431c4cc618e2574956342aed085890a2d662c5ecc59a147c99861866cd7186b5abe0b947d5b16b1b913f2de5fd3335d531530971861c5815e5755b4e1))))))))
(br 135
(br 118
(br 177
(br 112
(k 8 14 0x334758af16e1163629d99e57c6d8314df0a711f22c47c3d90e24ccf0d119e7186798e04e8c71e4549726db36037a76668af12615e4eccf16e31d7708f0479b65e46bcbcaea10e36cbaaceb687585fcb69fa336332bbaea5649b3168f82d6b6b465245249b2ce62d571791115543f44d8ad5b43145249b1fa66a76618bc820ccf14908894e5d56d30c62c4d8b696a5a4b73342ea2dccd0c319ec5aaa2f255430cab84db16b687eab2c885b8c504d86d2d45c8b731ce918b19eb38634c312e32262c5096e1575b42bed5b164d8618c696eaa8614bc8da639b6a984b82a48b33c3364595e14a6385b86154730c5aca70579a2718db04d9c63365398e2d60af204c533c5bc5bc8f0c76bc74874af20813145499ed28628e31b62d6538c32dec5ada19a1b66284899e16d2bc62ca70ba93a4d98618533c30c590cf14e4096a09b1a233d112a46ac3a4b5b4a36cc75552f)
(br 182
(br 90
(k 7 13 0x8d4ec56c1653b0795ac4ecb58fe5f84ecb31c413b30c8b2dc1c4599c616b0fedc9720af38c618439be16e6382fd6b2766795a25e2d66a8af86aa8e5ac1c4cf664136a396b30c644bc8ccad6a9831667a5e54c6190209b66cb5a9209b68c7456b3e409b2243c881316e6b5aba854cc70df21c24d2f09d8fe6a84994a0a998e37c9b1ec31c31d532dce9)
(br 211
(k 8 14 0x3e4b49b617e6a8538cdade0e926c6d97e30c2f26d99e0b322c53b160c35bceb4bc3ceed8bcb5619ec58c59861b619ec586d831c9731ac8b561ab644c5b3619a33c6a91ae6816e6698631c66cbf19e78863ad2a985f8d7aa6b585e42cc578b922c22dab33c5f4b597932261829a6697530c9b0629362e42745489b30c5e45496e1864b86285c4c52f24d8a6952c89b61663142cc62aea5e4eb51c186344634d51be2fdaf06f837986668d525e15a5f9660c3222668d29b63545f98a25e19a4bc5f9aabc82bc664cd2fcc88df3a53b)
(br 222
(k 8 17 0x1e262c35478a760c735431cf15ac51c6658f2e2346b591a0629996858f1c162cc29492e20a933c688d53c44bc8885f9aa468c58e08ba9e2c798d7859b04bdcf63c789750f15346ac6a8c519e1aa788b95ac199355570d54bc8d6e427a36cc329a444748899aa4bc1aa978cc97e46b4a0e915a31c790813f43a455cad66451c664bc8cf31697897ace29a33c4697e548f15f44ec88862ccdb76978c7aea0f90eb33654b1e5fd4d5a419e51c6db3619e1b66386798a978c286d8cf18e1365c902a982945686d8f227436c913f4888a9aea534c30c7b720c72945c85f93a2c9aa079354204c5172b886a92f2223a2ba9a219b3f49d819eedb161b633cfd4bc3f55706daa61663152f44407b33d8f2a630d4d2a591)
(k 8 14 0x19ea98d98a98c5abebf9b62fe5f4c595319f51dbb2b634a6645fd7d31a9d819a6fb3656c6183f4cd0cd30c5f8bfa5e1be2dc6a9d225ec6a762a64bd8b0d19a2758d198b18b6e4c68335a1372aa85f8b73a444c30d2f0cf67ca3b82b58d28ccaae2aec58ada9a2a6dd831ed0b4a1d214ad08d56657f0a92ae332222d0afec68678fd1d23546182e51116e3f4568e936d937a4890c515733c3d867a7636c1662bccd0a69526784d9b615e62a8e066d9744465cfd4ecba94d0d1aae2cea68bcaeaa398628e1974ed936b432e326afa760db66c5b97135aa38abb1e6a866d573166ac63c734e39d166d751ab53433c5b8c31d62be4db26a982e4c318a1b663822c9d95e6783c82fc9d36c19eccb164ecd50af2222224e8ad2ea688dd8638bf19e1e5cf16f0bf33c31ce33f466c695cf31a64d110cf534a94bd91))))
(br 126
(k 8 16 0x18f33665c68c68d9b5d454cb8b2218e66c6dade1c61426d86f8cf4ec6bc4bcb31d2cdb0a0cf354334db0b754c33cb78a72a66184bcdb26d8b0a994a6e4644c3142152b4861afa15e36c5986797e32232268cdb30c8b0718cc99e97867aa6c5ace09b6bc6655d30a13b615a518f35ab49910db186b3afe32208f30c5f8c895a6daf218630a11610e334c36459b0bf1360cd116a9986c5a3e14a0d3b36679161b6c5825ec891661ae610e2ce2b4cf16e19e5f8a998e0ad30c152619426d854d752fe09b5d57717757464d710a15e4cd5240af33c6f8cd51c6d833d4717e1366db364ec36c2dd471854ecd50df0b733c638bf5dd5b)
(br 175
(k 8 15 0x22c6f85b8c536c13d6c4ad322534c318d1854f4112186548638c31aa5aa7a5986dae632219e5a8bf8db2e66a85aad60b526cb5aeaaa85d5553142dc5a8a999e19a4d86adb130c5fd9162c1864d8ba9d68fb321850c726c6dba619e16e2e4db0d52a661b161110cf2225a8d561416ad8b321b1614bb8d8afec8aaa1b65542aa6db0ab991f24424c438a493d19b5d4c89861be15a5d4c326c2cce30b52762aab599e18a6daae18e05aaa64bcc71b63149b0c72cc11f26c26c912d6638cd2dce9)
(k 8 15 0x1f2bc8d551cbf8664c797f0e95ddab17725e678d69855bd551ab19e30aa397f0c71b6b7a7a3168f8a68e918f2fe9d8f917f29abb8678d51b6a3ab6030a47cbca8e458f230a9d99e0678f6a3a260a730cbf1110c34eccd19b09b51c7c8c336c2b62f2a386ab226d86d9866cc1aa4f43729e9794fcdb69c51d772d60a9166678c31a21714f425cbf354334e90ad15b354db4ecb765c30c66ccf34e3725c451d9b36c36c33c26cdb51d8f09b5dc55d6b0db19a3a53b0cd1f2362535771aa44c2dce917f1aa6d88891f30c2ee6145a8cab220e9afec8b1eaa86dae697b4a0eb61436c2cc930db30d670c88db22c75ae613b26c1d24d96a5ac758b78b989b74cdb0619361aa9d82a52f2a66d977645556ccc5)))))
(br 159
(br 109
(k 8 13 0x314ab17f2dc5f82ec5fadad38668912e42fc5c9122da314e104f9223345b4d10b726a5d85285b9725f856c9f23e628cad282da7482e56d62c66d7973c5e45cc37ada6285ccb69722da568b697e33654cc547c5b42eab69725e53505497616729413e528b99aab697e17e5685499a2be146708b716d2a4354baa6a5cb723c8ad9730b885cacecb95219a34e1524f9762b65babe14a334fd1754d42ea8f97317959cc503c93e31456cb70ab334e12842f2b696705696e2da56cc517ec587096d5cc56c7142dc56ab6c58adb0a18f62d6d1a52dabc8bcae6172385676e434428cc517e2da5c8ad0b695a534a947d69)
(k 8 14 0x1c205293aad8b39562cc2cea38ab14756c5653b2bcd507b07b5ac524c68cb9492f29d98b2b65b8a30b48a54ecb33340f616d2bcc593e18b11ab58afaa6558bc87b56ccd0ad99a0cd54cab2e457c62c27c9a96a5c83d82858b2ac4799a2cc2d6b689316b2ac9795e6a9c611a04288d1de66ad60a527c27c4699aaf9c6314689760b690aa98ac9a21693452f13d2e656c2925e5b518f2d6b68a3b2e1566295f5d45fcb49752f22eab685fcab2da25e598fe27a46853853aba5b8ba8b73148516d534cd3ac56c16e5b4cd0cd3e56b027cab33419a5d56d3ad5304ecb58bb5b4b999a9785b49f0cd1d6a9875a5e628668558668af5b56b04396a1674bcb695e458b992f18a4d4bb1530c59755b4b756c55c5fcab95b5b53b354bf))
(br 186
(br 169
(br 78
(k 8 16 0x185179026ce130c6a8ad874b3663bc2b68c2abe1aa38431cb51a939262c3a43a4e106d84d98e74826c8f30c790d516a8f8ee9ad62d991995e56d1ab29262c62d733bc16a614cca3eafb9a0b99726d8e104d95a26a6d8b50bc9cd66466549384c3069d993f4779352266a8cd2840e96cd8515f664284614afbaa664fd02fcc29791e5d51af1eb316df9b30abb7e69dbb1cd0639773a43851f6fdd11d55e5995b435ec28c586da3e0cdadef0af2b6a6a1c23926656d2be68b2209b16e668b51aa3441d26a8c709b33468abe09b1565dcc716e3ac6d8a48a70a161422426cc6942cc98609730cd13841c2618688bf0688a71ac5f9865595b0e10c33349b0ab16e30d8b3bd55)
(br 188
(k 8 18 0x3159907973456866cc31d63365cd8b2925a83c8b555430a1851e5992d45c8d10c316a6685a95a0d109b3e4a71cf136c28c89853a43e468aae16a1691e4a1664c56cc3566184d82e4792ac26ccd6cc63cabb16778638fa8ccb021d419efa8c70c3524791f22924096a3c41e4d50629021f52d4a48f2668d98c6a9242826d9b0c31e24083cb32568569a22d2336c88f91a25cada1aa07926c524c32b4614c519a2e4fd01d66290226c5b4e12d4604b918516d3141725f8c30ab3147589b2d430c30cdb0db26cad1e41e4384c33161467e8429be08b66c2fd6b0c362cb528535)
(br 111
(k 7 13 0xc51670c998b3356d30a5c85b48532662cad028cad051902528528812e4664893f45b4c29352145b4b88448a5664cd64417e11662c519867e85f8853bc30c56cef1af5242ce619c2668a4a6a15b3355f18b167334ad885314a10448529c21c25095f18a66aaa149334136448711c22056d061936524550c0ab6af82e4509363acc50bf4d4b5)
(br 166
(k 5 9 0x5b4ad0f116d2e63c82da62b22568a14d4284f903859107eb227494a392604a10a53c41e4ad6145b4cd)
(br 199
(k 7 13 0x31c5a88b0c51bb31c6d9c215618a5a97218a2dc38c519721467086796ac581a2384a305b5bb294c72ac59c6656d5ad7718b0e12d62dc7798b5dc62cdb3341913a45a98e38cc582b4c736c23ebf80f252b3262c36c638bf204604f95b4cd0788db5b4c505297e2d42945a98e1b662aaa4d86d8d114a2b436c9b06448533426ca316a6295f26a898334afaaa15529cc504284d49710a7084296a14e4098a2fc37e4d8c5334214d15b4eb)
(k 8 14 0x27c1851e4fd0334e91e56d066b326455529426a3bcc71356446895a1bf18173479199554c50c50b69a23f4a50c52b4f10cd0aa99a7086d8ad991334fd0c317e1995ccc897f3153528419b26c3a4b7156638558509773848999e0cc9427089b30c664c50cf1869a96a1553845c862cdb186628bf0b7344354116629a27885b4c31c60a330c5b9c25a87781c4792b45a8bb98a16a1862d8db2e45dc27d6b1b614a314ab186708aa85b4e92d42d56f0c89d22d45fd1f2e43a4ad18a4d98e193316ee8c597773c3f87e9362dc6286189f2eeb68664790ab284e11af1335b4c59776443bc3bcc31912ac1e41e4644c59427793e17e2ac7f0ab136294fd0c707193e5a8c338445335bb))))))
(br 153
(k 7 12 0x1912b2b98b6ade336322b6aee19951cb9ad22de51d5502cd471c26cc31c5f8c30893f5772ac15a1beda8c35dc17ed9a5ec5ace0c6b6635631c70b2eaa831c554d53bc2acb50deb0a7e85dd99385670dcace0ef334334e1284384b396a0e16cccbaaa16e74a921c23be59cc78d10c3614aa8554e10e12d5996ac2d4b95b56b09f0b75dd5b)
(br 151
(k 7 15 0x32e2ce33230d9357c06798aaf9472cecdada16631459c5b4c52bc5f8332d5abe15e30cfd2da5d85d8d9aaae5815a708d99fab38274e1554628aaada6dae61c20538cf18ea4985384274fd6bc19959c2b4b57456d31e18d384cc96d0bb9c2cb98f554344c798a0d118d6646ccad384614c5149149284fd18d5b5795ac6642d6aa96d2dec7868d6d59d8b)
(k 8 15 0x6d4b685fa6a31573136cd9b60c565d6b09b5dc05b8eb47cdb04e85c90e22c75a3e61ae65ad5f04985b43da3ecd99e0c2ada8f9b613aaf96b56c65c18ab6b3618633c274db19b3ad5f15f4d42ce16ab78e3186d984e82849d2dc5189710a15a2ae508c54d4db0c29c21b65c8708b733430cd103c9b69a85b8619b6629d6b98628326326d798666c66d6d6e5852ee2ce689711670c36146cd551ab19a33d6d09f3141122d56730abbb322e6172b68b698a9aad60cd6b46b4cf0af3445a877866ce136c688b699ec2833c5b4db614d698a16d1d2c28d11f25b81c65789f14a6684e8d51b65b84e9a20e32d43f4af0b52b4cf0bc8f22d4388df3159956d47))))
(br 204
(br 87
(k 8 15 0x334b75dc2da749132b216b2fca49595dcaa844cac8e15ac5ada7336b9831cb756c13abb815a4398b38437a372d3ad66a986b38c58c5ace56c3445f87496eb5b1e998274c9ace66c366b3ae602b4c31c633c62acedc81864e88759c59d7317d2da66aeeb585b47e99e1aa718d117711a708ef07b1a217721ccf2dc2f21cf21d93136718bb8f633ccd18a2eeb5ab6a38354ac9695fc2e2bf95965c0e90a53547caaa5a57f63c33c33c8d1f23726a86ab2ead867c899862aa6a889a6a2aaac8acb1ab58c88e916d33e18b1aabf8cbb62c8ab60e914a668bf525774ec0e9524524c70bf5e4c6ad65a432e63d7306aadab58bf9733855516b51c2da5e4cb98b5acb4aee18b0e130c679161d216a6a8a91bd3f415a33db915531ce15ac4e4bb59d2f)
(br 51
(br 102
(k 8 13 0xbf1de57cad817e4494a4d8294af936558509ab3162a69d9c2102629d21494ec62d5f13b191316ab897b26b6857d7f1a114a3163148d2d2326c8adaa98c58a99b6b386bd492ceb5851ca956d110bc95f2fe5dc5ad674bc5e5472ae18b5dcbc8b6ad22aec88c58db19126d7f2d6a98be8b5aee2d6b685284d8895b57f3222fe2fec88894f53b09b18e2fd5b3f42ac224bf0a11662ac528913f41be5084496630d5f0508bf1669d9de11e2ac2846193e2d62acbf234d5)
(br 84
(k 8 15 0x9ea7608a8995a0b391a568aa294cf1b615613b2d65299e14a68859ca9955294db0a995b36c9b2fc222c886d8f22843729caaa2aa166678aa9a25a4508791b63e85f8229421b63c95a099b16b392f06f4f48d050a5e15a899550e1112b3ad60d62cc1125f9be17e6d8c8939344a530c30c1866d8c895f16d5549b1555acb4aa615659cb5a6617ead98e18613633c4f8a52fc186c893b0bf56c5dc61ace51837c990aa9326786195a89830d6918f14a30cbc8f20c34e5550bea727c89f36cc5)
(k 8 15 0x4e4c50d509b3143bc59ce118a5298e19e136528bf18e14a26c55d3518a56946153384b582cca5354568569b618e6884687494a14a6a856a6a26c7797e0bf2beaa8a495a1aa0892b51317f4bc354db2224e56d08d18b3bd6711309cada468ef34426c0e2519a20e2538c885f567194ad0ad2242aa538f22222ce56942709864e86f8ad97e18a18ad19b62d65dcad98b33c28c54d6725e708a99772d663836cc51ab2b64bcbb98e4d862cb393a31436c36c36d8b1e413a3cad60f23895a071146569c21672745193d284c33f429c22ca311327c2944f9b61131462a69e99e0f6314db25e5682b4cf35459862d5f15f5a43166ad5f55462d6b062d3b57c62d5728e35e6ec55d8b54c11256ad6b6851862a2664579153051aa619e97b161532b4db044942b5ace18b2d6b3862946bb9860c598647cbb94629c59851956688bb859c795ac15a2955336c2be3589b23e2ce999561772955b31c91)))
(br 69
(br 90
(k 7 15 0x57c5b4b996628c2853d15f0afb1659ace14a5382cca51350871c43c88908993d1c4a130cd51d226c7589a818621c790871863896e086468ab8a9a269a9aa3ac4d97e2be2a6234a526a33c4d9c6062c6f17e389866289785acc590e2d635ace10e2be10eb3a5e28ca112f26c62826d2f2dc71854cc514629c444a1050a761676356b0a162d2f33ce1)
(br 84
(k 7 15 0x644136c88d106b0b9ace47d7d2b4c317633c2ce23e5698626cbf0c309b122c898a0df1b62ec5f95a3156908898a18a568b3036c350e23e91103983d8c218c3516b26a57c452b42046f8c8ace62810e5a421d672b445384c30c32ec54c8899e5086886186894a36c5fa720c317e9c93a17427252932272174c55541761fa1369c98a1472b44d8a50ad314c336c1c43e8a533c708f218619e4f430cbf37c23e569c223e28c1bd2f3448d)
(br 60
(k 6 14 0x5285746191f22629430ce10db1864d93528c4e4eb3145d82ec4d45d90e618a998a56808f27c629352444c844d352b4bb0bb294d5)
(k 8 14 0x4d48f30cc516603298a26cdb2dc2ba6291f0c54d4cf13b25e0b7194628de2348f9a216d35455cb3b4611a6284188d19168c628a157c44d351365d811a518a13141463a4c529455854caf9676442ce229422da47c62ad21864695a0a518a316468469352b4c31566a85182be508d6618ab14e678629666f85d8444650a31c41c444c43abe234d11112841b608a709420e203084936c653857d07088959cbc96d644ad30c0732dcdb0ef3444d97e1132cc5f8568aa97e2941bc9111a5b8778645855ccbc8978a9b22b68af868ada4683bca1554c33549d0274a119115331659cdb27a6f9862fc67827ca50bc9b627c9b02c9b659c284a330cc50b392f13a32821ca12342a63291e15336c978a32b4528b7384264294512d22344484bc69c5932261854cc315362c558bf4f4a1354fd))))
(br 78
(br 102
(k 7 12 0x16e1122fe5ac2355725e1911e4adaa6b697e0b70f6b69660ef30c599426a8b99532b618e2ad5f13b0ae9794ed7713e32255452aa677814aa9aaa2dce10a48f26943563cb7213e38444aaa276326a99576456d3a459c2dcad96716757c6507487089f62c790590cad281a8c58b259c8d0b9a5e55d7d1af2be51cad81e4e92ce2eec995754d915b511)
(br 106
(k 8 14 0x574aa8f2448bc955284574ad2dc6f8b308717f15d5acad96e18b5b5731734d4bf0b68448a11791f4db0895544d4ad2dc3bcab09f2ec639220b715631c5d8b316a0592fc8d0890fa1deb38f202c9b63bc793a56d054c645671e4bf19134451cac966c285f83bd6b2e6dc87798e112c6aaa52857c4fb1605b8a136d7315f5fd1f0ad16b16a0793f477b72c286ad8564567077ae60a15fd5f0ef59c284284b71deb5aaa2ae54caa967155645790792d609710e68a5e15a3451309a8512b4db09d9772d62d6aa8b5ace2e65dd571e41c4d11532ee0f2b597f224bf5b4c3)
(k 8 15 0xad0d6b38a30af96d4ec5696b44cc305baee4bc2d42d56d2aaa99d22ee01c5853a49b2b21d2bbaa62eeb587e91116d2aa5198614216b23d6d2f2272aa8af96b2aa638eb4bc112a992f02aa35942b58358872acc30ab0d628cad59ce11531532d62ac4ec4ec644aaaa65594a088ada9d88d21c266bb855d6d4ec5b48faa6156b39866f97e088ada57caa8b381a9112a4a130c1ab57c5cd7d011c8704727c4786a3c84887919454caf96b2ce16e4d55d173322bc9426195a0b6b1e57cbfaa63a42d654c7913656cad31c20430c7310e2a615aab87e9110c32b56d0b6ae6ad9672aa54854d732aa56c3a49c81e4e954d6d153152b394a5f9b60872fc2ce2fd3923456830d9111a272aa95217e17d322b389d97e2ce4455930cef0aaa7221c31d2f0c30ac9864e55528c6d8c888711e569c210e17631d2f0b344c30cdb57cd1)))
(br 199
(k 8 14 0x1770c538456c5641125a8ad3a49eaa61535b52f15357c9b31c1fa528554a52a4156a98b704d9f21362c86f25cc50a918a5d82f24d8a90c52946fcad54cc736c102518a98b3aee4eca513b1f42d45490e1b61b6629592ce708378a998a2b40faa9a6a8999e0b50bf1645dcad98e52862817e4fada57ca52ec3145b85aa6a899aa17613e38454a221d25582ec8715618b4445d26c18e748f60ad863abe4d9d2e2827c8317e3162a67496b29c44874b8a3161f2294194893a49b2dc2dc26c5282aca5384e918ad882acbf05597e1f4b709f3bc509aa13629c2a64d97e0a520c3d8a994726cb709b23e51c54d672d64ecab3f4cd)
(br 221
(k 7 12 0x17f2b625e7182a45a8c530c314b716b14a639c20bc8b390e568a530c5b8b88ad95a638979761462ce6385b88f30c294f9314db0b50bb44c16e1429a96a2b4778c530c4d430cb524454c26a56986639aa17f32e2aec5a7656c978c89732fa2daada8e074adabf8619932aa5fd710db5cc55c5a49b2fec5aa617e2ec54cab59c59cc08b3b460e127c888fd5f456cc75ac3bc2e9c501a877aa6fa9d25a40c52a5531cd284fd5e4cd)
(br 188
(k 7 14 0x5dd570cd8d517330cdb1d6336ad86186796a2265b8eb19ab5a8e1b62ae554b49aa0a1354cd0d5644cd8cf8ad969645774ec2d4284e10bf0d898a55cd39b62b430cd50c359d9106a8fd644cd05a98e17f31c9b05aada3bc6299a748354c50b51aa9aa26a98b58668489aab683e86195a334a916b16b2e66686196b59cfd05499a2da554b53852f)
(k 8 14 0x979522ce2ce619c2074aa64bcc7063a5e7096a25e5d8bf0bf05494eaa8ad0ad1f48f84bcbb284cf0cf11a30cc50bb0bb244734dc9860b744c528558bb57c619352d430c2ed732b6639aa27654c1d2c0ad62a65ad6719119164d7105ba8e72c2ed2f19b54c13e898e133eb58ab9533ad7314917e5b45b4a50dead6b3aee19a3145d82a4ad18a2eccf0a917716e6697e2a663ab62ba2ce1c2ad84d4b55ac3acadae6c28749675b45ac11e978c50c53a56d0748c55b5572b21423155b7342da59c568c55dc5b4b3b022b62d6ac85acc31c256d67615b91732da5c46e56b55471744167284c3027ca52ec558ad16e30c5a9aa1523543545495a2b65f8ab9766d85f8a70618a359cad0a72ce5a82765aabe384a10a512f0fa569352ec8f99e2da604be9772ce2ce2ced19553161c25b5735ac5ac2ad6751c136c58d19775ad3b0224c8ada9d9772e6ab8af9770b751d5b1730bf56d1f33487))))))))
(br 213
(br 69
(br 103
(k 7 12 0xa6aa64ec2a662862a9aad837276d472d6b9843b162be0f62bd4756c14a628628a3316618b954d670bb09d922628549726d89d97e0e12842a470af25bc21d5f0af18615e1c2438508bf30a314c35ccc5ace2e61c65a98d5552f)
(br 109
(k 8 16 0xb95b4628b70274b927c15ac5986af89c99b2ce3542e450ae62aa6883554d3145bc0a947cb686b69cb7ad214d604c8abe55410eb9ace618c29672aab5a8e34a18a384274c359c2bec5ad231657c70ade32a32aaa859c9d5f459d792d217630d5f0b3a2617e61a9ab98bc8e10e1554b3ad6978b68be8619c269d6b2d215569421c21d6d62c1527cb1e292186b693aaf8314f92daada761c22dc5f85198a079122214e116f4d43225a5a7122b68619fabc8c88792aa16d1e5791425485c847cbf1865488a2ce2a4568d509b2fc264488bc8bcb1e39ac08b996f34ec28f21225098aa684b8bf1722be0e1615671355e59115f5541d65f8c59862e56d27553)
(k 8 15 0x4bc634af9692de5cc5bd7912f29ac882bd2f0a115307162c790b51ac8f017cad5cc2b56b0fd11f57d8b21c54ca359cc33845ac2d256c69d6b2fd3b2ce2e656c2d655acea385ccb59862ed5f02dca330c5b4bf54c2de2cee78b3b4657cc31c62ec5f8a49552dd2f34457cc595b0af986a98b585ad472de4ec5bd5330c63c9d9472a6b6a261692be56d3b2a6c885ac4d57351cad8b6abe438a9831ad3a66618644ab1722da5a8378ef2bc30cb351d67057a767487e8a985cd8513c5cc30a7eace2beaa979244c34bc59c16aaa95315359d6b25e2d62a6b6a762a64ed5b2fcd5)))
(br 60
(br 182
(br 163
(k 6 12 0x16b34e59caf19a3ac62869d811c22d6535851671aac88a68c5334c3013ec7861ae69c9712e43224e9aa08f9912ce6190e354ad19a0d55349c98a6d8b3838851a9a6286d9672e4cf)
(k 8 16 0x33cad8d68d38d3b7666aee08d3363547cab619abbb1e2e2794684beb823a46858b1555e462cc7b5e66cb4afe3161b64e8668f963c36ce918f4f4c8abe30a684c09910c5abe6bc3c4b495563cbb8cd874aaa6bdbf18f35e1d2af8dd8e95ddcd1bf376c887e9c51aa33459d911d2bcb263363c4b996918f2cec886ed8b33663c628e9097645cd054ad2bcb4e31e44c30cbbaceb58759a90ad15266d793021bf15219e9ab1e1133b6e0acec88e685696764585535531772be30c66cc98c7a9a15a30d5f36c30c7595b15f5357319b0f636c55843986b3869d8b09b3262fcfd06db4e6a8638c99b6748c08618c7936c88df9cd6154d54d1f04f95309d90e1ac5597e6685b85597e2ee4f9aa16b27ce306ecd79365ad8f2fe5dc2ad6731c5fcbb8628d559c21c4d86a93a534cd30d33))
(br 116
(k 7 13 0x2de4d98e2f2534db0bb5cc3142ee5b98e26c5ac2755b179314db65c1672a6c8a9a6b4335491492b6bc854cb90c8aa662b0a19119aa9ae27e8578528af0af5dd852e21360892bcc88f627ccd176314136a997731cef09f30a28c27c558b733459c614c8ab61536155531c26c18ea992618e5585186cd912aa62cc097354cdb314e10638f9292c089d0bb05db02d68f963c38c6d8c75c46454d0c51763344bcc75f55f)
(br 215
(k 7 12 0x1c13857722655899b1e66d670604c330a0f60f6578618ef2ad4759c1acbf099b2e89ad62d22aa5256b0fd0c7385674bc0cf65d491495dc2ee6aae25a53b0708c799a44c73d6718f4d5791bb2f266d711671b15bc9ab2226a25c778bf0c331c71844d7929a644b399e17759ce161553)
(br 226
(k 7 16 0x1670daace39aad83856731e57ccb97f15f372ad94d7042844bd5f0c759d4960457ccb98f5542e2af9732aac58b39712e62b659d811a35fc5c4a9b16b4815a7e8ef12f57d6716756c59cafb1619aaa8b39553857d0408a90bf5252f2b61134d4b38ef54d79)
(br 237
(k 8 14 0x2be604b581367cb02ad8c8ace1f23224f4b9b5a314a6ad20c7ad2d6aaa26abc89e9732aa6440d6678c30a99c2558bb59c31ea9862ace15a3f54736d851e902ed7357cb3a9a32e0b4aa65599b7049aaf231e5e5550aa9735a5ad1ad1f21f2e694926a5358109b1a32ee4bc1562057759dc11672aa2b64db5a0b919a315d51642b45aa9219a7cafa15a0db156b39c21fa3842ad4d0db30cc51c62ee54c428b9a6a2a656d1f33d8519454c54c4ed772e6aa86d8aaa5eb58bc97d13b6442aa66b2e4f55b1692f21c21c25cb0a5f42b6b48c2af20b921d7d3f454ca39de33654d9159c7b)
(k 7 11 0x26ac08d6ace0ef54c226b796b4d5791915542b61c2aa8c56b4c894d2f2b48b986c58559c59d811672b6c886456717d63c19e31d6723ec29fa2aa4f45dc554bead6322a3ace32263c56ca12aa669de1772e2aa9692ce2ce56d332e62aa5f431d715ad971691f26b46b581062b1e1aa778b3862b1e70859d8f2b65ccfd0b59fa3bc87030cef3547e8e12742d6628e153585245f1))))))
(br 78
(br 109
(k 7 11 0x2f23284d5790c22ce5e4a90e1152c28c292250854d792de57cad859d5328e5fc59d5b2dec2b222be14957c5e56b1943d8195b156c34a57cb713614a7e8614b9384e95f431c6187496e2fc5489b55429ac88c88c58e94ec64ca6aa6555c90e10ca16754c54d4d644aa92218b54caa9522be12e9da720b963ccb95514d272be98551d6d)
(k 8 14 0x2ee57a8e28c5589d97e17ea989d8b38f62724689c9912aca989d8c8a8e54cc35b421c0ea21cbf11ab69520c890e61abe0e94cc04dada5a9553a5530fd2be9798e25e2ee57c30a7486c4e92ceaaaa610626d2f31c28eb687243d90e1122b450956b38aa9911556145557907b59d2f30ce100b25b95e748614b70612762bd6d1550615b4872fc2dd131352be1a22256d068adac887b30c25e44cc307b2dc638bb244d507485114216e2a5791f42be385b11b1634bc8ca0cac884f8e10ba6446aaaa3525e453591111344645ad09f3e444549088888aa630d91167234a95b4cd))
(k 8 13 0x19e19f5341560d52ac5f90e2cd3359d771550cf59d73167061ace438c78aa9795242d41ec5e44398670ace9782da35a665f84f8bf0ab30c97a2626625eb38668c7524e95ac16eb597756c614438c6b1e0e965d790c7b2226ab58aa8e917eb6afe179334748bf0bc9221aa7486897e1d266aaabb8335771aab4821cb6aee19ecb8b685e56d21cc58e963d5b4ec266b396d2e630a2fa53430c8759d6b0d510e5dc4dab61c2314eb0ab16d2aa156b3ad62ce5b55b33d47))))
(br 222
(br 69
(k 8 15 0x59ccd86e56962d2f28e226ab85a57f1790355b963c63d8b0d2b1e635712fa64414662c74b224f59b5b5574ec3e255d7d3722ce1f259db911355d792fe2cec285747906e58f1e55734a1a544cb395723468d7d059c85574ab8e92d4372b39e20f16e58d5b466c6e57930a34e68d7d2aea4ad623e1a327c2fcb70d56e56b0569b6cd866d9f15e6785e55733667c5a45ad8508d191314644d51913a56d062b36be97963c73cd68c29aabfa762da15226cdb0d52dc0d2b826db1e61436d7d0a31c136d912ce628628af1422e4be99ea3ab62f25fc63d6f15b59c5b456cc896763c59d710abace1868f95d5fc376b696763459d8566c6440cf66d6d2f2abb1625e2f289815a688788793551319b31e5bd910b54bd6d16d2de9e861aced78b78b7a3e5e44bcbc830d670fd6ed1f62c2b659ce13661d647d6d15b0db47c3156d26d8f5a553)
(br 78
(k 8 15 0xbe8be9b61b6a486db221fabc8b38bc96730ca49c234a5e4be9913446506d82a4db5e46a9421a21b659cad952be8fa1863f4644e11670b5acebc82ed5756ca916725e2ce4bca9af2688dc98d32a0c31e57d5245e47044e5975f55d2b42d66a82e5670e15f4c8b622d623e6a86aace0b9362b39c23c81edb156c59ca995b2a434abc8a9a3e59c56859cc31b67e92228e1b156d771775bc6955d2d61b6b38639c274b0a0b3aa62a6978978979d2b598e16728c524b3a5e6184d854d9111a5f855d3b3a4186c895a11a59821cbf2e42fcb516b19154cc737c10a2b456d396444e57d11110a469a20912343bc56866da12f22aec897e3c9aa2722ae534b38c593b2b6c794709154d910e92723457d19129a2e454d110cdab69c95238251c88855cbf54c2a4ad19119162cc2979734322cd8c8aa65c8ab8b92d6dc8b593b1e156c2e5475f47936d6d)
(k 7 11 0x1131d231ea694916b56c1d2b696b0ac99e4cd5b5dc2d60d55acc34cd6705dace1bb59cc999b5b4292bc9675ad2f16d2d22d2bf86a8c799e2ee5b48718f0e95dd7956c19e8992f0d15642da6a8c53a56b4ec3545b56b0558e130d671a52d2314758e356c2fa32ebb96d06b63cbcab664c9d830adcace08544cb3af256d6b33d47)))
(br 231
(br 78
(br 182
(k 8 14 0x1e4b707587b2345c8af13317f4eca9859a8e29cab16e27655ca39530af56cef33428e3acaf156156599a231e5dc5592f2a62a62ee5592f1571775753b15356ccd06449c956bb855aa62765dd5b37c2a65dcab25e6897e15366cad84d8ab57c9798e08d29a67c51c68553444cd0bfa7651cb995f2a6d68bb93b13555cafb222be54ca38c599155d1318b18b54cafa5e17762ca9ace6182b6d68dcb5211e59da12f23c83849b1a22e43829c8cad28c785cabe316978afa7625eb385caae2ae2b6cfa8ec8857d2f2ce4eca39575f4db)
(k 8 16 0x15506555554ccdaba6444bca38b3ab62cea9b0a193644645a506db1656c1b68f95b5fd8515722636cc28b39d2c6abe074a76ae86545f8779d29d85faae19aa382fd9518b0c36ed8d54d550d29970d51c3635ad4ecc9b2218b55585099b16b38342aaaba1d2d282aad6b4a614abb22adaee23e2be9d94714955c0ef554554e92ae9d98b5dc1d24bcabb16b38d28ae9d22be0d163ccda8e2ce3a5776c4c985faaeadafa0ad66c16e3440e9384db2e55b068ab6ac8ad8d1186aaa8e55c1551223a58f5dc5554909156438557074aee2b55d4ec56d671931a71c2152c69420e9385550619c25aaa6bc81464bc778b762c57c778b7354354bf22c35aa39531a230ceb05ba8e57ca9ab61523f44bca99472b65b8e918e3442b65b827c6538456c3a47f614549352e44d454cad96e2ae51c2be438d66189718e568ad9971fa4d4bf36d73))
(k 7 13 0x1a516d2ac61a662eeb38bb8695911a565cc998f0b699a19a438d138c758b381edc55f45356d2f267ab61461ac6047b11630c30cac9d6b9a8e2ee0e12dacdae616d635674bc1d25c45b4cf171354355790911d2acafe0e95e463c33d935b466c67afaad8ad86b555244d78d286aaaa74874877ab635e5faba0d531add8ddaba376cd8cb9bb64c376aeb1656d6d5dd3b))
(k 7 11 0x3445cd9b038ccd18aa385b54733d5b067d5516d63ca4ae6978709471734d45fcc099b32e33e3857952466d5b5ac5fc3a4b683bdb116d635550ddad2dbaee226554a4ad60cd1d2645771c51d25b468b1e1a233d9756c0e15e49aad656463d690438b7334688cf56d9f4ec08b18d2ed2f5cca38654ae98d554704aeada2da9a8c0a92b581355356d66cb98be96d5acc5aee07b10e2fd3b0c55dc5dcb756d33))))))))
(br 126
(br 112
(br 153
(k 8 14 0x62d3f1495ac21d672ac27c1d24a8a12ac5649b2b65782ac9517d525753340ad33429266956ba9be2dc09b146bb96e2da2dc4daa62bcd705483c99a29c6b8ad172b685fd532b21b94bc669755ac2ea4eade15a26cba8b5942bb84bcac9755ad7352412a2f25082857762cab0acb165f48b08d18b0871acb99421ae21d7d5ad6730c2ba0a11ed5b0a91422046658b59c5749f1790c8ace558a35b45342da4eace2ceac986bb867c6a99a13e5657705799a619750558b6b725f57759c156b3962b58142d7861b72186beace2ce5f56d51ccb)
(br 97
(br 157
(k 6 10 0x46ad657cc08cbafa5dc31623ccd06b2a44e85ac6b0bb8d628d8b2b436cd7172b6826ca48d608d524d71852857f)
(br 151
(k 7 12 0x18ed5ace5b4b18478a98a996f654a11631472a6b69366d8af86daf24c41025685bd952856762c62c51c51d952845c8a75cc2bc408a711615e488539520baa925096d30a4e829d6929259c8d1690a1524b392a32a0eadc8458af234615692b458c4e8c72e56b)
(k 8 16 0x9b0b7274488af14930a32c65c2b926cd85bb56bb845abe5cc5dc2b2458d893aaf822d5f58d8b17717926c2b48f04e9b66b8dc977136c58b909b06657926c66d85156ba84a9351912c58b17933466c4d84db0aaca3e0cd2b26445d4ac9562b216ec89168fafe15916228c8b1b6b985e4302bcaea50a9232a32ac585088f13a11e28d6f1952c4569b615a284ab05e4679165cab219e0cf23450b72b5acea985cd851992da15d5e45e56d58c0ca5a4ccac611e2a64dada2d258ca136c6646585b9b6b9b762da5e436d6b67c2c6c297356461412ac2ac65cc58cb997d2d22e658d994c46656d5d40de1948717328415a439b60508d643854ca122d6b0ca9420d6b59561563462c4db23c5cc354ab1b92fab58439b64a8458a106b13a3345895e28c3549732c12a5588f0d313ab58dd9a32d632cb98d522cb959d47)))
(br 111
(k 7 13 0x8b58d8b0ad56ccf09b09a96228c08759cb199e6d95a17526c588a10ab2d656c27c6d936294ad33435c4d8ad9421422ac9d0a158cc701b4b12ac4f8568679162b64e96308134c871465caa633619a36ccdace26c1aac09311671a62ce65aee262ba8b38b3952bc8234beacec2ad60cf5f4a98b5972b68b586693619e26cdb0b396265ac60b10b126cd319e09d2a45899615326c51972ada8e0b682857f2acadb32668b11632e53b)
(k 8 15 0x558b74fc50ad619e2bc5dcb756c33c5b46795e2dd630cd4ec26a6b86d96e06d9362dc558ad51c58c66d5b2e42745585b95a2c626c43962a99a616e13f66cdb32c24432c851723565499e1aa13535cb909d842a5e578b10978b14c4b933c27cb28bc931142588a3ace564cb0b70b72b41ccb18b38a121c56d8b2c42dc42867ace13121c214cf0b492a5b9624d4b934d6b0c59961d228eb39720b4972b39aa14759c6b8cb2855d22c22c65852427ce33346586596eb5867aae1730439362acd366c19a2345e4b12e6698b717533d6b0b1850ad658996a382ac6ccc70c72bd6b098ad66784d831d6d30a2f267ad6b181accf62d2f18b4eca7))))
(br 109
(br 106
(k 8 15 0xc59beba8654d1aeab186fae209530a2644ecb195716f54ca130d910d1986b48c293b18558c2158b57437c264c30a504b94a618f219a5882556b30a332614655811475ac2de4bcc2b2ac8986195665790c32d6644d19795c4ae94208b28e618254c334c558bb162b4ace30a0c593b2c45d5a318e6156b05937c2855d7342846156b0a1574bcb4a1535e5910b1142b4ab60bf30cbc847979644ae86382949d32c16e4e8ab3145f9790a51963141531649d2fcc32ba3c8ae81f463b322fcae8ab1e46f9125a56d)
(br 116
(k 6 10 0x9e95326c14a1624dab609b56d533145bcbf16f31c2ec488dc98a16e0a110a45976528c71a335d6b0cc97129231e18acd95356c9b5e413e54cb298a136508ad8ad5f55d)
(br 102
(k 8 15 0x63c5fcb9a7e1366996315b0c795a3c8a154c05d2ac588f209f0ba3c9a52d2cc8438a68f2508d29690cb1422dc27c5b95adc85b9629f82dca9162b183c9530b598b2d2558b718f2b42b47914d2853f0ad58d5d1f425427c439420b11022a4528952dc1948f09121c0e6478c72856308f03148127c488ad11e3289b19c16e18eb19362842a6358b39622ce1cd4723c23c2942557516ca68a3af24f850859d752b4871e426c15aa98a3936479a6618bf98f28e162ad8b38c7b225fd530b10c595a1022c49b1a7285535d432c628328a530c21c4784893656820452986508664a12c5630d38892a6508618478ad936a995a15326cb134cdf)
(k 8 14 0x30d6b1a32e6b4a8e1521a6348d58cbad25fcc31793224882d26197934c48962b1826d5d2d69f8284cb17327cc8aae2d62c65e4690be91658cc3058cdf26c26c459863a8a98c30fa5aca502a47526c18e52ad612e0de26c4b95227651c2956b0a24e8b794714d54d7930cae8f214a0960b71e454afe28eb495330c58c26c5a4c34ec316b4aa66f8d29695748107d0de28e25ebf8a31b954cc30a364409b54c6537c6b55d2f248ada16b2945ad2f18b2d6a985ad5335c1bc2652f12e2ec5183382457325d47068d4758c1ac244b154c8f30d670b10b48a337cae8ab8a389118f55cdf14734cb126c1366f828cab9be5894a18f26c6453b14ab283326f8ccaba1aebc8d32dae689d89b2f26559104daf237d6954d5b))))
(br 103
(k 8 14 0x1a62bc5ac548b595e3e8b19790bc9632152f07d54c8b0cda8e3161314bd6b58ca71535740b9adab58b697307d56c5a56751caf3542a662d5d05389f4c435827c5385e47915255b3213e255750a758c578fab599a13b2cc2ac2b65ac672b458cb30ad34c2c69d94e316162b595b5d4cd0d31620911bc8b13b2b651858aea628b582c56b22c3162c49e91616734cab54c9d847c234b122d5b15b1960c2922588d390e4586693d19432c8358c2c6cd8458b3956c596b2b6ba9726f8d70b6a7651cb38b3b16186a98bc8cf94aad815632d675ac122b58d514a2c48b0b118a18a17e45a5e4ec162458bf54c5ac3353b17954d6d30dab0b5a8e18625e16d51cc55acc5ace16d51cbcab62ba2cd3b2bc18622c5992216b4bca70c512a2ccd50b32640b322cc32942dc5aca713b2cc29ca53342fc5ac9da5e54832ca70a71966196b2c5630a71aa2c45c4c504a88116253b2a5e41166283e99a2c4c35d4f1)
(br 106
(br 113
(k 7 11 0x972e41165c93e13327ccb08b294598a38b3aee15d334b38b68a119159cb954cab0cb1672f2978ab2bc15ea385c926ad89997619a0f2b684cca3ace4bcaf08b0acab64984495615e658cf97727cb90870d3167244af13e5885592f2ed6b)
(br 120
(k 7 11 0x15b51ca98579321165b421c116b6956b385f932b5816eb1a7a1474f4af1532fcb385084f8bf11f2ac5ba7e16eb199aae82cd6716b167614b886baf29f856cd722c27d730cd15327c67ca50ab59d6d4cc5d429421d6b6bc126a985fc9316e9d8c098551c1425b9470f646a7a55c37a6acb1b0a5741642bd5d4f4911ab15e58c0e23c8a997e5287d5b4c3)
(k 8 13 0x2bd470ab54c2bcb68578b33353b5742da32c5b43d9672bc59cab09331c7d1752b615ea382bd4759c9d916b582bd6717f2ce62d53167069ca159d475ac5ad5709d16d3345fd594ecc30b38b395ea395327615e33208730d6715edc9a51675cd6b05ada51425bab6998ad85288f93d11255827c912c65c89e9632ce5991a1620b151c116a9b7a28e699632e5690c30f628e4585f88728ead89f0614c5acea99562b69e85fcc29811635c53d4eca137c04b8314a517e49ab631655aa6059a7a458ad93a58cb6a766f86acb795662c2751f2c655c9783c96d2ee4d53b30d91)))
(br 120
(k 5 9 0x4d96b1714eca386ad531495ad750a315359cd717f28e57851d670b15acaf95732c2fd63)
(k 8 16 0x15a2855308151c588b99792a662c2045085994a2fe46a7631620427d6b5d4671ab0439796ad6b064c9b6ac26d8b54c13eb69914ec13eb593b0a52cc51c872f2cc8f22ce2c443859cbb96b11a65a8e17f5b53b2bc19a2acb9aa662c51d6b069cb9a8e5956b316b38c594757cab9a62ce5d422cbf0379362c654d772be0cb5d5470cb59cb106444d8bf47d9b05188747cb69672aebb95f163087036ac619cb126c65a8e021c9b0c8ab21624685894a45aa68fb1613a07b275674ccb9055cb92daba854cb113300eda721d472e5675ac2e53b051c559a6a98565572bec58a3a760285672daa39976656b08f1692fe6544d9022342849104d9025682449b16727a468a12c40ce4d88d17e5488f819c9b51ca558c1944789b0672945188f8b598ab48a384daa64cc26c3983dad6185a71465084089b11e28e338a32c575334df))))))
(br 106
(br 112
(br 173
(k 8 16 0x1a62665781a2a395e15e4f8b70b58f25283c8e908716b28e74b022d616ea38478d65cc66497174b50b51472bc8d5b431c5787056d34a153665552d415e55422caa96a2854759c31c95574079564284b17345648d1596941626fb22a685acaf1a63a433c34ce92ce5a86996256806f1ec952ba2d64ec6b9165b8ad0d72c407122cb72d41771ec5b9ae5785b96b09354cc704f96a162639be16e2a628eb6850aba5a8950952b4d303c93e2dccb2742b4254b719631c34c5685699613e508c75742c4699be0a38ae8f6718ad27c1accf09f31c20cb72d451c5743d96a4cc4cc7c89faba0872d5995ac33d3b2bccd)
(br 179
(br 101
(k 6 11 0x534af13a1952d611aa395e25c6698609d22c6e56b5e4156aa96911a688c586185dd555ad475742b4665470cd13a16b31eae98e5581423593a11a3c8cd30d33)
(k 8 16 0x569852da19eb98b98cf4bc21c678d754c54c51d7330c54c2b214232aac96d274c30889865aa5e31a5b4ae99ec591601acb534c93049a666381ac9333c2da2d54709d4bcaf04e83989d09524423c792be359422e41ac438932d4372628359422545554716d4bcaf30c19eae86288513a0c0b46214c6ada0de5696a2c42da578ae96a3cbc20b5302e097930a508588b515e15e2d4c30c32b5b90c30c693a574a114a314574c695eaa916b5838d2f09d1594bcc31be574274568679860aab3a5b4e09995dcc29790b5605475ac37234d6b0b595e71a7e28e37c186aa93a15a2b26186193aca851cc322c28e2349d07b122ca9a21772b4a38c32d42b434c4e9be344336a39161a66ad7719b2b261af215551c51cb50b52b4638689de0cf5dc638aaa8e61ad6a980d66893a06f1ac2bd6b0912da2dabbb16618438c58ae868aaab595e718358c306b5acc74ccab))
(br 143
(k 5 11 0x6697962c2ea2feca98b023c6b30c41861b16bc8ba8cd1626f86455916a244d154c564688b557cab)
(br 182
(k 8 13 0xb58df0af15a998478af15a6182d69994732c5695629424462c2b447ad67196a1a213aaa8aa99a5a42d661866a6626abc8f21ae0c0aa666d792ac11ed795509d35d6b02b48b0c7b726046b54d8b2d57516b28e16b2bc1e4b722c62c574bb95655c68d5f0ae8ad60434c6384f9c6a9ad61815ad4715d4ecb5063d3b2ee2dcaf0ae96e6b845956156156bb98e999d20af0cf2d455b3630c2d414a63cb52ac30caf16e11667b160b930c274d116a9d8d18cca666581e432c8d2bc1a2659562dc67856833e4f99922c1acaf38c30a344e30459c6569562dcb51753322bc664cd0554d1196cc93a61861861a6633cc75ad2f)
(k 8 12 0x15e0df6645798d30d5916a18a37c5a8ac897844942cc8b58a395930c142618cb6159d114186558665954bc5cd331854edad0c58af1ae31d3316b2ac0ded699916b5642ac9984cd995ad7531a6192a18e0de244ab09798e30c57ab225417730cab15e439a24e82858d16b31c5ac6b8d318d664558c696a31c9d17718f54d7957451c6384e8d6aea9984a95e19606b5acbf9752f25088f054d6b2842bd3b1564a9860a51c6285992d437c4e8559a612a6784e93e2d6638a399617951cb59862ee62c58d6b15632cb7099b1e51caf574cd)))))
(br 119
(br 157
(k 8 15 0xe909d0ce9796e5592ba5b84e96237c57408b5a58f0acb1eb58604c291609331e45af2cf8b5b2e126bf977244645572fc177574af1be668bc8c0aba11a0c36e47966456cc597f2eeb482bc59b1e197574b715b0931bebb899afe5f8d16b40f22444e98637c274d16442bc2bc458dca663c8488af3c4c89d2b683c86f56b2ee4e817e5dc9d244e917735a634b6b222fe6446449115d3a4af0911852fe4e85ad996355905baba13e5ac5b8c8986d585b8d594717965cc6986cc8ad97f0a55dcae96b2bccd55416666865ccd0cd57c3357f30c5749d0c6afe5784e85f85999a2759937d3d)
(br 169
(k 7 13 0x64462d552da68811e316489a65c9be0a390e4e812a638f213d6ac6ec2f2ddb22b68d5ace4e81123794759cd30792da6ac34d6762c6b30cab05face62c5b4b90c737210eb399a26613a615af06b17718159c8913edd83caf2332bf84cd6d62cc31675cc27459cc30c327c66aaab586f8d5aee19a2ee4e96e2fc6382fc499be69837cd362d5b)
(k 8 16 0xae82e4ab16d2bc10e27421ccd56cb75ac2ce2ee579210b3b562ceca9a31ab5dccd30c68815e5b5992ea33a5b58159c5dc5b4baacecb869c78acec28b3af229a5b430ccd065ace57ae615e13e65c59ccb5dd555ac3440cb65d7715d1e215eaaaceb5b2610e0f622c32d6b1a257857838ccd17732d6b0b937c4593e2ba2bc6885acaf22cb756d4716d05096935657857986b38b69553161160f2658832bc56cb790e15ea382bcb724c196ac8950b69162bcbf171334c306344a9862b2578b899acb8ba8cd5b49f021ca12aa57863463b7a5cc448225990cc98d275a76e422c3799661aceb5817233e66ad662c9f0d5ace0ccab619ab6ad64f8b59265782b6579551992da5cc5cd5567c2bd8b5acb763d33)))
(br 120
(br 154
(k 4 9 0x2ba2d608b244528af16a2d6ba97e6456d)
(br 175
(k 7 13 0x16d1a32aa28eb68b6ad6618a693229a5b46b4a698d27a5b414ac5aa66189e96d4ec27a9d9ae458ab96d0c554c346c295b2d430cc682b5bf5b4d10cf2d2b5aea1ae1a335d5d0d73440b135ccb5ad3f18b27632c2ae65830ccb5b44f53b68c32c568c31662dc6159b2763826856d57457418e30ca515ab68cb5ad63)
(br 98
(k 7 12 0x1221b48b16730c244619a215b0c298f65c5acd9922b38b5acace957234614614c30122a3996618bb0cf16e2bc4fad6b9836af2266ada9a1ae11661831c8fb5e5795709d94719e458b593b30c2bc5b9961424fc47c3e95e58da52455d147022c6d1671d23eb820fab8ad615e1b415e8991a12256aba0c7b7a3c8a396b069196c79169982b55d2e2bc822cad0ab23422ca53456d)
(k 8 12 0x998469a21662b48b18663430c266aaae2254cd13b28e25e4ecc34f468c56c9d96b2bc6bc5553b58c51d3f57415931a5757309156c8d05ad5b61456d5d53458c58d5d1862bccd6942ec5ac4f9471265a82bca38c0ad6ae9851a2488574ab1472bc2ba2bd8f2cc614165a1044b42ae9712d427c5586b8b899a57ad62266891a1221b41265f8cb16b2bd5d08d344344c32b42ea678c717e2e25a844d852e2334c309f2e2998ba91317e6894a2c60c0aba4897922c13f335710b497e2d2234cd575331850890b196646ae211aae98616316458cc0aba0b5ac644ae25a82c65991a6885755318f4ec2baa39861a2c28c08d15acad2dd6d))))
(br 116
(br 105
(k 7 12 0x16b2e41425c81e4b70cd2ac254558b3554568ad95e37aba0b92842ac7914d6442acad95e15eaa932056ace1675ad5f2ac4fcb719b1670d62da614ab32e5e4aa9735ac0da172b58f6ada8e08f1723d95b11606b62cab54cb5)
(br 98
(k 5 9 0x3c8264792742757903793aae89704e916165294992fc126b58999561325755331c1262ad3309322caf)
(k 8 16 0x4f8af0bb36c5586f11629a5aca3a66172bc80af5cd3f5ac9793b2ee12e99b72133294d28ae84ccbb15e575992f2488a2644574665335544cc4ec930ab15d18b4fc9f0932fc6bad651cb50e32762ec14a389560712d416a7193e31621c9d97616a6b8c75ac47c9f89d0e33341c4b18439ae5a82d53b2cc63abaaf8588ad03d27424427e3eae62be2bead8a99471473e46382a61f2e08fab9b726145cd715b4791a507b5ccad94213aaaad604e9b6af96b13b1732da6d89d9763e83eb4a03d869d7334a6d8c71f49d0ab2bca107922c2da51c6f5555d0ab2b60b25753b16b25e2aa2feada76d2813aae9ae5ad5f15b0b99535acd704593a2765faba25e1132ad5331d6d2d416b63463aaa15d07b554b55cc25c5dc664704b55acb8ae60cd5c454c9d17f575555b45b4ad85755b2742fead85b55b5acb50b59ab0916549d555a54ccb7)))
(br 124
(k 8 16 0x30c9d16e3342dcbb93b65c33c498a995d2dc13a4f49312e2953b0a516e61ada1161663786194a1765b96b57c2749d95f05093aa996d4d42d6ad84ea8e2c6aa851c51d5d2dc574bb0b72e46885554730d5f0ad8aa97951cb765c53428430c790a155c9d3140b72249d12213e5c89d94706b9b92dc0fa4e98ab585b9a318eae8f218e14a66aaa0ab13e48ad2b683144eada5e41a75e49d285350990c50b6986574792740b7acea98a68b393a3469ea8e619422ac12a618509325a4b934cdb16a2ba5a41729e8b597e2baa991a0b32345ca8e13b4f4166b697f58c274b1b16163316ccaaa56c51d6715b5d55f061846ada2cd4765c09d0489b6b39865085096a1725584997e2ccd30b54d4df)
(br 109
(k 7 16 0x3c85599a2baaf8b196d2e45ad350a11722f229ac8837ad255455417e48b22073244a12742b4aa853521285751b33225fcae9652ae554574a158c06f284c30a12b456c4e94a1f42855d664c503799a073043b324e862c73244a10a12645a4274316ae9225091261854ca11320c355ca993a5f850956122588428910a3956668174a157456972698a98bfa3e9a8224224559225f8a50d32b434cb95b4df)
(br 111
(k 8 17 0x2fcab1772cc2b6a98ab0934ecb5155172335470b317e2e5690308309a24e85f8590de1a72fc9d24454c2453b5a40ab1864e97e2cc568b504393a6889d8a50bf1a25a8ab0bf2b491664116678c306699e9d866a8eb191a05a8c7664274931160a533c668c717228e5aaeaad8ab0459570b156d9962c0cf186c5916b18aa858ace16a59d755ac244322c2ac63222756d0ad0932b219aa39861420d63349d09d44cb315b19a244b10899662b6c596acca76af866cb58a3ab6214aa85094d10aba96355ccc8b18a995f28e458b185546f08d15a898bf16245ad648822cc313e2a65f93a11609122cbf0322489265f93a2c53b02b4912342d62a6459220932753b2fc5cada6282a6b593b5e42342d53b02353b27445a266442ad755b535153061aa6c58a98c588999731659caaaae6182c4bb8c359d475ac23e21c5aa8e33c49ab61671c61acaaa8e172336a383683699a5684398b30d532acd3)
(br 154
(k 5 9 0x69844caf172b68bb5ac13e51c2fe2fedd98f5b55344c5896a16d5ac17f634b696a2ea5b4b954d79)
(k 8 14 0xaf27d3f2ea2fe55d130ab0ab2d5675ac2944f82ac66ad62944988993e5a866972a98266574cd1e457899aeabb85dc1b56b2d42441e42ec5aad6368d12b44cc5a8665555ad734bc2ce16751c9796ac2867cb55c42d4cd1630b51b42d6979475c5a30c7a8e5dcb182d51319ab58c7a7e19aa9aba19a33e51c23c57ace5582bccd21c65c55857a8e8985d85c86d1555c4af0b32d4079294b5176245994bd330529132d4d123413e10e27cbb09f32d6b0a99562ec598658bb4fc2cd6357427ec7822ccf09732d631631634f4b3b3225e5989f84bccf58c498979663f8b38c584f96344cba8d1aceb68c695a1569e84789f1ae59d5d1c4b557c4fc1672ac57a7eb58bc85795a15a15a668b31672e42d66595eae8668b31262d623cab0b99552dab595b2bcb50b50cf2f25c916a385c8ad88b24c18b23c4896a2ce5c95608b2e48754cd3)))))))))
(br 102
(br 112
(br 173
(k 8 14 0x2d6196cd95e13e56851caf0a12b53f18f28e5b8bb98b19e16e6d8a315e9d87488f05d0d6a984d8f62d654c6649fa8e718a994618a26cb714716e5782bc5194231427c3d95a678a997531cb50b287b2a6568a90e31a64ecaf0568b136ca319631c4444453f13f06532cad0529965784389112a28e4783b8a991e569a619d2ee62c872c65e42a652adaba96e68836c9b16d4ec26c58851cb15d421c4f95a21854cdb18a2a41945d46f0379a2518a109b2b4b114732c6382b4290c515a328358a22a6418cc91a4f93a16508f54c51cb136c6785890e699be17527eb593b0e35dc1ec4fc21c5dd7513e6faa64d815a9d89f274a319f2ea4fccb17731c18f07b67c5b5975acbb93e578bc8bfaa609b31e4e87789d54dab07b2da3a4af0bfaa6ba832dab0cb2bc2b5755dc18b32d6b17f54d3f2dd33)
(br 153
(br 159
(k 6 9 0x5ac59cac8b3a8e63c25e578bc98b27cd2846adab59962ce51ca698f04687f2ac33ebc98b27c1eca75ac27d5338c2d25753118b0cb5ac5fd535b4b7)
(br 186
(k 7 10 0x19659c356aa8c7b163b22acc5ace196b6a5e2ce1565b547159524c30b4ada1af1d22d2b695630d671b92b2a4aee35e2ac26d9b18f5546cd6718f0d6aaa55b16136136619bb0689566b58b0ab31631c51cc366d6d54c64c674beb2e2f2ca9810c707b30c55ace0ab292156b3b66a98cb8f963c16aa49b95b56b)
(k 8 15 0x5dcb9897ace62c9d8674c696d16d57431ab3b82e18cf98134aa4ad60ad59ca5055855a5ec58a3b76071adabb97366c2dc5583d9de0952ace316d15a32e8894d32d6b0ad4ed8f074949071b36b698b5dc4bca399b31eb984bdbb59c6b40c319b5b49b5746598b0cb5657728e12f18651c5dd5932d731792ee3261d2c6adaa985dcab0ab30c3725598f25e186a9b16b393ae784d828e5dcab25e3f862d5527c194b732c26c59d7731c5b4a985187b0deb395529a6182fa1d2bcad6a496905fd6b2eea49475b42942da409112fa29577074b1a10ebe8bbadab582accb51d671671695dcbc96d16d534b58b6874ad65a55563caf1530c30c31ec5f4ab0ab21d670872faaa86b42ad6959caa97d071a22302748cb5b58f17d1d2bc8a99772d65cd4d1e5ab)))
(br 157
(k 8 17 0x2fe3620a12ad5d16e30d772d64e867852b1a31ebe8b58b58c3274c6afe5a599053b62b182e97d15d215790e914a19ec795e15a1a22d456a7e2fe5acaf0ad6ac0df644b4b5a2d26b58f2ca332be8c796a1be5285a856aba3226890b008294c793f2b457bda0a708a1564684698a2a437ca51122b5990a3956332ae8b715a28e664c31533465adab2745e45dd5d2fe5acaf67436c68c3156330c58c6fc53947664df0b1b76b583c85791a332b4aba888bc85aad61470ab275992c66f8cc8c0b5aae9d2b68cb8afada1be11137d8d16e30c635630e90a567599067ac66657915d2bd7715f60465c3a5991dd5e42d4d2b02b586185695f2d6564a10df16a748ce96b554695795fc0e95dcaf2be16230ccd97714a4e8aa84e9d25e57f5f549)
(br 169
(br 97
(k 7 14 0x893223563c8a1026c45244468890451e42849d6642241aca10a123c5aca714726cd30285672dad584d8509b66986996e5ad4d04e86449d0c5234a7136b68628a159d111111b126d63179191065142bcb5616e29c4d9a63025b4ae96932a224b2b322dab195a0ad09d345790b4b2a64451c23c519b6bc867ad6b3821cb5aceb982d45cca1136d9a923266746fcd8b5aaa8b99552ceaf82d5ad0b52f23a94d5b575)
(br 111
(k 7 13 0x52415651d7755462d6711f14ebf83288d5b4376c78d9ace5dcbf86ed6d2f25dcbf93613647cc68aeafe5dcbc93a2d61424e8329691426d95a16b1b611a558a567474855a2208963c5295ac5b321672f25084d96a17726d4911f09b5e58b04096ab68b38328ab16ab6b22326326b3ad20b58c26c4a505a902d6aaaba8554cd82a4b55b49b2d614ec58b794736c29c7b19eb182c49b08f2b4538d78b782049b5ddbb0bbaaa23ec7b1611f62d672acd3)
(k 8 12 0xc70792dc9b09f1550f25b9d6067adab183725bada1a6aa8b121c2eab99d61d6c5ad62922b231ea3af219d326b696f2f211a5557f57463cbf99515d5e58b0569472bab69495acab17916e2925e455434d7921c5b9361553ad5d0b69a62dc2dcba9d6c584fd5d0811793a4888b29672aad89a63223663acc59495e5752ac2ac5d5b90bbb32d78ba96d524bf838ce91995d58b0cc8d35b43ad755cc62c638ba99e11e69ace32a14ad88b9aeaaaad65a83d8b70430f62c4eb1752c66d85a84791f2aa5b85b94e6986d89d28c2dcc7046a222b42da59d1108f2b4d327e18d44459cad27459cb69791672dac88b3ad2555752acd1)))
(br 159
(k 8 13 0xbf8b99a56fd6b0b716b2ad5f3361c6c78c0a8e0ba98f5ac5ad8b27c698b70b597327c28eb193628ceb02ea718ad5b4bf871a92b5871ace5596a31e1d6a382ea478b295a71ad61b6316c7ababc85e59b0eb5cc0792d27c9652dc194b69311ec2921d2534baada7593eb58142b198f5e4c58b68a13166945e4b69c6b5832d6326d2f0525790853726956d2fe2dac5ad651cab29c2e6a387b25e0ca146b49b62d25682dcb534a5a42ca5a95ab58bf98b2e688828cb533662c62c62d6d5a459cab1672da5e56b5d4d1)
(br 151
(k 8 14 0x4f98666455428e578a7089102ba9860baaaa4e9a26585d55515e2bed18558c796ab38aa8b56546546795f1755bcc309d2de53b162b20aaa9216ecc8cca8e56429d8f32c30cdb5cc32d675e435aaa84d84d94ed186c474aaa29d951991992b4ba9675e462c538c58aab3259d7514d2ea51d6d30d6303d99e1d2718c09992aa332b68f215e08d285990af16931a508c5444654b29792da5a4ad30c31eaa96d58c2d232a2d4dcace16aaab3209d65c5ccb552416a67adaba8ba9790ba8c76741ecaf332aa88896311114acc8ad2eab69a235e292d18a48cb2740ce5b5dd1550cee186394a186564aa93a2da1424e99619619eb68bcb2ebab32332196c5b1e0b697f32ecc863b1e3d95e316554bf83d8ba986316694cb5b56329d6b)
(k 8 15 0x6584d85249b5d426d5f30c67810e2dc5a4ad34410e56986afb1609b0ad62c4f8cf5dc32cc5abe0ad30c30d751a2186af9b6ab810e3455f36d73177052b025f4bbb323325f53102c4bbad2ccaf2372aa851828cc32f2cc8554644b6b46654c31a23325d4c7af265830c5d59566413e6186193121da30ba986bc9b6392186d19755ad731555742bc6d8b505086706b2b4372ba91e6186e4bb9862c4af0399861bccb1793025f4332d98cc8719a6ed9975dcab5ad67037c5d56b664322beb469885f4ba986346c7ada15a5d468d6d5e4ae85b4c316d32d6758d47)))))))
(br 124
(k 8 15 0x535632dc2dc8f14d27c5f49d062aca27ea695616e26c5a4b189d1a642834c85314214b915f5355d03296e0aaaa6248bfa9a4d83c85887923c5d49f314c304aad22ca5c45c4510d3146b490a13abe85f44798a5b5750ab1462955534415b664b1a8e0a554c9d8b589b0c5936a9aea17d2349d29a2fa14a26d7558d6d0b593b0b156c52856d7d0b32349d6744294d0cb1662a64daea28e554c5ac6af863c4795526c10255b162d2554db04d8b19726d8cb51c30c558a75ac2c42c4a9936ad9a66f81a21a26da7e1be35611acc96514ab685b9a6a98628ab99957c69c52ada5953b6742d6a9a9a2a62dc6f96d5d4534cb9534ccd713b0df29427c56ca386f94ab69363146989993f16d4ec5b45aaa627e18e62ad60cca766fabe16a2ca06b5acb554cd32ac2c65a85cca71652d4aea7e2d6af8ae8a754c2d54716b0b554ca3ab62aa156cb8aab4a56d332dce9)
(br 109
(br 111
(k 8 14 0x488b10b11124d8b395b28e18651c56d5357ca91470adafa2fa44456b32af85c8852225342a4ad5b49d0ab06659154ca393615626c1fd5357d7502a657cad936588c319c30c9d1530a927457d7527c15b27c5d49b19c2a42b4812746f0c303fb32ba94262832c619520832b461ada2da2da5e5470bca8e2859726c0b130c3791e0b151c51d5326cc558c51c31e5881dd9b16563d57062ade0b15e415a40ada8f854aaa56d530b115b1974c4b6ac630ca9a8e4d81ec444c30a698a2148128454cb488f861a8e54c810b2ad25d4752b42b413640aa61eca923c08110ec796f2ce31639aa65945956b2acd3)
(k 7 14 0x274628a11992ac2ac5c85a53f2dc629630408478792c44a96e29a548a10c52da284ab13f2ea2849f5ac7d01e4a108f2544e8a3314c304795614632255ada0a30b123d7510a6284795268851c9b27e09b1e42da4da7eaf82c5992c64fc2a454c9f9563f86387f0a94fd5f5ac23c2a4baada07f4fd5f344e3))
(br 136
(br 117
(k 7 11 0x12f2749f94716b0a730c9f8ab95b27430d6316b2ac13151d631632929d9730b556cb714726d97055afa2ba5b81025ab462de37d8b05bae2aea7a1be16a524b116ebf97302dcb50ba93e6f8d12c55b57c4bcba84e8c8aea6f865d6b51c644b29a257420427c792c62ae0d6a9853ac651c8d30c37c68835846966316479865289d95d2dd6d)
(k 8 16 0x2d614719c3c843ac6548d312f28e31ea98a98ba9674cca38594871525356b5b411a5755357cab07d14e678c593b2a628eaf8bb9672be11aa98bba8eb695b16d16b13a314bf9494ec13e2c427c5f4b12753b57c0cb136af962ad82ad5f0c89562956d54d991970c893328e5584d9865ad6d15357d750c31972ce56cc514757c6782a4c304d986234a55b56315b10e09b51cc319e31628eb58a3ace57cab34cdf09d8a98b1a76af9622dcd70a99361361bec89655b459cc50508b514e5755334c2c65a9472a64ec276ae94e2a619154d6d4cc2dac88b556cb70ba94957c2d4b72b62ba37d6d27ce9))
(br 97
(br 119
(k 8 15 0x15e46817732d732342ee46ad6a3858839aaa28eb6a7618a29c448b109f1126449d54c27654c32c57a8ee78235c30de13370ca38f22665fb562a626cd31d429c29c274bb4ec2ced593b09d54d3313d044aceb585b5a932c32c9b51c15eb3857ada1e4a52b42da14e5e4c5afe6ad532e61b3356a9ade59c65ca98659a72da266a9aceb5875abe2deab874c54cb6936d586ac3dace658cb844ace5546656d5ac2da356b3996372b5ae6a3aea2ce2ce57cabae654d4d)
(k 8 13 0x16b28e22427429d7509d28c2eab58b6aa64798a2da0895b48d57c29c379520892342547909d2c413a3156b2c65b42aa5cd970815b54716d54c54ca3abeba96e3225fcb98b196b5b54d15328e0b126c548a1075224d30448a92be468c51a62ba3a93a08f58c2049d1992d658ca906716d2749b15328e153204a39565acd314a5685b5771672da26d632be2c628eb595334d4d05198a18a5ad9706d1021026299726c3145349b14a5ad6d16b2a6afaea6f8314b6a9a2dc2042dc3154765c2956d0c52daaf89b5d42dcaf8c50a518a26cb68a691ad5857d752da535631e429451d6d0a72765b4c52bcf1))
(k 7 15 0x2be03796acdace2f2a982e94713e2ac59c1e454b322bc535632eab683c96357c28e559a6b582acd30ba93e16b674568a525e5d4ab5b4afb160a91a65a846abaad816d1a615ab3b16a99562ea28e698ba8c50ab34d5303594eb1ad613ead85985985995a0a52cd6d66462a766f8d716d05b85798a4296a0b72da2e26296aba8534af57411a3156b29cf1))))))
(br 98
(br 112
(br 78
(br 151
(k 6 12 0x1750e90c75fc62d772e6caaaad68ca9b12d6c2834425468922aa975674bc8b39731855e45bca753417530da106d6446b53309132268868ad65e56d)
(br 116
(k 7 12 0x2bc13b28d771530d24d81a49b22c56cf92dc52857831d534cc1bc1946912e54cdf1160ae244b505aaa67c92618e29c5a83588b0b50ca9d9be4f83289f06537c3c89f93b1bcdb153153063aa6b593b29c5f42eebcaaaae837a660f231c31c5d2d4ab)
(k 8 13 0x1ae15654cc7077956518a991632c2041c4519161530d6b68952ac5344a8ab116b59860ab54c5344a9860690de26a5349114d1e4c30eb16d4ec2444aab6498a69552b65b830c68ada5584893e51b220b75dc14e349563e43bc14c458b52dc29c9505196a22c6f926a98998df16a4f8b589b0aaaa65389985ac71255990a3afa5acaf95318532259cbca9a3c89a87903cb22a6ada2ce19b5cc4d98b28d5730d751ad2fa4fc54c5c8810d22ba488ab9990b9194664a11532457922c17f4ec26d535545555706f59c59c534beabe32a5355347c2044e46912217d4e42dd4d1e56d30c12250826c9354c52824c4d48f1025085b53b1bc2049730c54cad8512aa1bc9f37c3e41bcc3344db)))
(br 90
(k 7 12 0x9319e30c31c5b8458b18a98f2498ba27e31cab13e748ab8e928c30212627c639d23729cafa3686044ccbca6a11e28cba92f4e41e44f9d23680df54ca35d40710f25b831c7966455aa67485b8c719e978bab68146459862ac28c5f47133c6f8b125e46897822c71035902979863a4ad)
(br 60
(k 7 12 0x13509b31d330a522c4bc51af21465f42da578ba97d0db3a4ceaf24cc8b05b5794e4388b19570af5b57530c6d055d7328c6155b0b9aa6b58b595e15e15eb58a39460a36ad532c62d61465ccb5af2369862d6538a986455b2dc5b4ab1621969785b46d30d335341476c463d3359c4cd2f14d5ac534a72340aaaae45837b32519631862b6a680cb51caf16d2ac6d8de0cf234b291617708d51c712c6534c359c5b4aa97d3a55d)
(k 8 14 0x45ace1d236c1bec8ace5e4910a32c60bc916488da2bd5b53401e9162bca3030d2f2bc811790ea5c84cd391a2644a51b422c5d5b45a455ca11392ce2ce5a54d1d248aba2d2146be8a116d1a25e5750a31d2578518690518519671bc8b30c74852a5e16d30c18c4d46f28caf0458da58922568b3859d332bc2aa458a695e33258863c6f8c2a9a19b51d5d28c614b159c912344cc6f829d910c8b2a3297905d1575e44894230a468bcad2a68e489c9694cc1915a5c126abc8519beb68468af34405e52f204af29c25e2844695e458ba88d1162c65d56937c4ec458b70a336cd12b44fc179284b69166d9630ab19e578e957485))))
(br 124
(k 8 14 0x57d3f05b93a59c275751755dd33061830d6d24c6b15f0bab722dd6d0a14d48b0aeada4daa6013ab6926c78548b58f22da4e97967455c9944d3b03caea139174272508810c31e49d5745747d0ae8f2be8362be93a13a428aea721b35e4988b4acea68be85f539575991942a65f42aa4caba4d8a993a2fa10a4c9722ce5aca99866985d45d4c316b6046e57953457c9a82846f6941425c90aae9550bc9672742949717628c54afaab8618619025e4302b59790c35a4a902956b2ba3cb3a0f20f2618e693aba80d24e8811572a5a32ba9cada6d85e49d0da09f0d89735acb3a5e4e95b06993aa3afa15d1b55506db4a554850a316d2aa4d97d0d315331d6b16b156998498ab2bc528f21722a62749b09d2ac2dab195f12f5acad84d95d54cc72d4e9)
(br 109
(br 117
(k 7 16 0xf213f2155d16b2a65cd4d01795c4b11e4b2afacc857d530730d25d4a68ba94d54c6525e4e854c9d06d17d275790be93ab58a996b2f22f23ca9a0855955d3a45e456c1e4b1186be8b58c32f254d4d0bc8f2b28cd9532caaeaae016edcaa6594a522c4289d08b2e410aa995213a14d194b48790368ea5c89d14d2a48b5e42745c8c89526f95d09d14a6884e4a50a525c534a90294795349d30d6d)
(br 111
(k 8 15 0x2ca2cacd85182ca698c7adacd84eafa34865cad2fa5889f56c172dc85cafab58b697f2caaf85a4c316d2e459cb10a30a50a11cc9f0cf8e65886984e8a11a6349990551162849f26d5b51c17d4c42444c49d30c534b117514d2c55b0a9172b6a8e5956305ad6d63cc5858ab62fa30c9d16d13abf8618619022840fab686195a2aa5b49d2a430c2956d24456cb166430d6317d15f1915b5992c6b2a762ea186bf97937213a2f2a6b2215a5e5690dc889b2215ac5b66322af862ccc95ab4ace1a60d695aaf8a56655b0d9b5a57caeaaa06914a12227415a2e94d2a425c5694ae68df8a695a408ba94d5e59118b15a0eace99329a58c6fd755a4163444c8952295555b553)
(k 7 10 0x379222fa348b90a98f225ebe851aaa4d8b105694d204275212645f421454cc71f4534b69220b95f413ed194a4e82dc558f234c488de09d6f4348244bb594a982949d1221bc4293e2c48b5ac55426caa9021f42741e4349362ca488de0915944eb4a13a0da28ecd8d25957d09d92219b1e4488d269417d1949d27ca99552655d)))
(br 136
(k 7 15 0x16b058a8e6f82c65acc59866f8a389d32c678ab59cb986f84e8e967430d7d55402a54d26cbe92633c5d49f14d294df56c2fc54cb12766b824422c54c9d97e2d6b3851aea61822cba9864f9be3456d0a993b2c4558468b90e92bc37ca55ac68828d532d613a5b53b30cef)
(br 116
(k 1 0 0x0)
(br 97
(br 120
(k 7 12 0x2a62ce2de6ad5322caf85fcaf9169d8b6aea29aab8674ae82053914ab697522c28e458b68911bc294a32ee5685cd472d62ee9d95e688ba94d1652b56305b57551cb195f25e1169999616d2344bcae8e22ce2ceae96d4e42d62e645ace4bc35645aa6a682aeb3a9a5b5631631570faa696d5d4cf)
(k 8 16 0xa32aa528992744684eada2ea2da5d5391b4264b69522da57c5b453ac655c25eb5890ae62d6b6a8e6585f56b3162aa16f2b56d54c2d6a9ace2a62d6b3a8e2aa5b45fd574ec20420454847ca9858a8e488409524595a1622da2c4a91464847d059c47d8b22c91235990ae93217e5b4ad048b222fd4d0589165dca3aceb1828455c6d2aa908a39215b420417e40836962be80c4815b4b55d418b162a99471530b151d6b22c1ac931770bf58c47cb7aa6162a39366985f931177099645550ad1914e454cb196b5356d16d08109b54cbf2d62784ecbf1ac2be9d8554bcad6ab85ad6f54d1305199614732e4586b5ad670b7aa62a63acb597e102358ab946ba93a6f85b4eb069c7959c4a837c22c57b4eb397313e2aa65a42b5811a6893a037956b39a6a98274cb1762ceb5a6604e88b37cbf4ecef))
(k 7 10 0x5d45d56b2942ea1162ad675ad4d0b392f1f4af19d1a233ab5822d672b6a691a3462a6bc8cf8baaceb5ada1462bc56c8d1632fc58c62caf3365ad6757451ca98539a60a56655b0ad95329429410a5c91a908a697d2c48b02846d29444d6b16d2e5750b322629a458588d6b18898a34ecdf)))))))
(k 8 16 0x57ccf5d464430a524614a492aa996b2be2a6d6aea708b2862d1f57c5cca4aaebe878aba01f4875d4cf0b599e9086797e18b2be4cc1366b87584da660ab6ec0e26b936bc90e1ae5e58b54c5e45388f1aeb5aea70ada2ea09d524df1332aebe95d0385792d6baada7c856d472a615334cdf16e2be6b854d5f31c27651cb70ba96335d5f30c2da5d4ad95322c57c1862a55f26435c5f53b2dc57d750af9322dc8d2dab189d95e67a7a1d21952d662c998c595f1790bc952b5a8e4ecdb5f430c5185cc2e654caf93aba98617519ea99be5acae9b6508a998b16b2be51c614635490c097321d6d15762d5330c204d32d43322764cc36261aae5ad7d274428912c416a11e2debc8df36c32c274c303088130cb528d6d0a113f654bc9335cd91384ad))))))
(br 120
(br 118
(br 159
(k 8 15 0x18b2ac2ad431fc4685f8b3314164a496e1022beb8ada2d616b27ca9ada13e35abf86b58f5cc204aeb16b48b4b2a3365cc62cb68e317e16d27d732157105fb3617e5252f0bf54d793f42dad68fd07eb36a48a496e0b32055f15f336b8856cd693e5c4c55d417959cc0b82382b685dabaa699a19a1562dd5310e1752259b1a70af2252f0a70a918acd9531752e6b697e68817e798bb2942cc6293517e1e6b985fada17e5ccbb2bc2945089d9662bc558bb334d51332c610eb982c69e8bf5b4f30b98bf3556b05684885795aa39fa1e62acc566c4f42d4bf54c3145cd974bc25e5aabe18f2c6d6827d8b54c978a392f65c21c2a67e93e0af3f48d32ecd80635acfd66c66d532ac5b4302b69477443558f0ba9712daa3b5a2ea28e2acfd66c65d2f16d32e62d535cc1563166b49f1ad63d6d0dab1656c62d6d5a45ad710d6942ba856c6f6055f334cb)
(br 177
(br 106
(br 171
(k 6 10 0x2ce15aa18a98cf5b423c5ec972fe33c66c7e97ea4867ae61b33626e4d4a925d45c56d0d1adac8abe09710e18a5f94a44cd1)
(k 8 15 0x574b78ae99e2ba5791f66cb984f55d57c5645552f22668818530d5f15d30a678af98e4885984399619e23cbb15f30c2946189793663b362be4bc29413ca118a67831c912dd7313b15f51c8f92f25c5fbb610e4f430c3344ecc32cc25c4d88f90e65826ccd1966389d976af8830cf0c7a762bca3a7a0a50792bdc10cf23eed88f8cf27651c61ba2b3843a261962d4528ae89b2cccd66c12e2b5170d3b1e35abfa762a65251f2fc47c5f866a86b9ada2ee63ca385994713666837845b3650cbd8bb59c2d6a3a7a16b1766786685acc34f54757c14267aa62fc2dcaf8bf44c15ed685f93619a51d9f03699ac885785b90e1e62fc9b19abaa3e0c50c52ec6d0cb15a31416a3a85d9164d82c96e06b116618b717e32ca16142b422ca53452f0438afa5e2f6479862be5d82cca518a0c522cae9426785fc979864b82cc4da7a1166695e15a2944b8b68e21262ec9b191314bf4edaf))
(br 104
(k 8 17 0x14e46862aa630c28eba8cf09114a2a457833cbb5cc56a86152b683d96e2722da29567234234bbabe11a57c54986438234a70b70a750c30c5badaa6823cc506194a5baea18a2dcaf3342a43145b8a95dc61852aa62722144ca765f832d9b22e08766d5f0a754c2bea996e09354c57cb72fd130538a51b45d89c8b984492e5b819e6290a5389c8c52942149909c98a468314c290a534a969425cc28d7af216e06694ebc95e2ed730c310612e20cbb19b2e657acebd85ccba9916bcc28548b71af2955508f91648abe14e1766785298e1122e6bd96e18e568b98cd97b29caf50d2f)
(br 102
(k 8 13 0x6b42d25098a1864d862866c7b50d711a115b0a52e656cc52be136a18a194e5b5c15346bcd68a9a92574b70a1a92286b8862a9a29a2455f08d14e35a5c42bc8131418a469362925b90ad885c45dc8b94725e448c329c16e449360618da5c4ae94929c0d25383e8656bc574892bc2bcb323414eae82dd732be5992211e21c0439965cd6f51c524a3abe35a97986065234978978b8a8e6195e22e4bcbf2845e425e62afa1756d5490a1b6a314b98c8aceb883d8a398654d6d294fd)
(k 8 15 0x1865cca914a16a25e5291608d2be2ce30ca906f16a9d90e11a11acd861abe18635e30ccda7654a7a17721ca52cc1524ec9794a1526197e0428ab9860852bc7b2a452aea1866154d28430c66c8b2e60af1ec2cec59161221525298557d2f052b0a2e6ae83cae2ac84597e62810ea396e186af83d85baa689847d5326c3621322ea5b88d5ec25cba891132afb0a2ea234814bc5dc10e4685b48730caf89715d2dc1e421c30d3d3f45b95ea38b38bf54c1ec2dd5344c23426c469029795a23e2342dd1318616e0a766d592bea9861866c4ba8e5791359c35ab982bc811bcaf8619ad25c6bc05951c5d96e234970c308d1bca709157d854bcc532c1ac5285495d25e1165296a19b2a4af067b3654caf8488af0b71524d84d93203d8b65495f29456a5e638898a395a0b76152f32ce3))))
(br 87
(br 151
(k 8 13 0x19e548554cb2045a456429ac8ad208ebcae62ce4b86a939554d10fd0d150c5a459c835ec6956b0cb25c2861bd7712e1963f44bace438bf1951966143d850c872ecbd859cc290eb58c28638f6c7ae60658d159cb4af62ce3f46142f6489a262ae62e6a1a9af88cd862ab214d5ed692aa2f6c983155529ac586386297eb5829a67af619eb5a8617e31433c30c152a699e3daf6116c5868976081314a699630ab5ae653859c812aa0ca97d59c870b5b36bc8caaaaa483354353411250d5518f5a45cc32c9d96eb38a1ad61675e4286c89795357b34410a534aa8ad1695ecd117310a678bf2a5c5)
(br 157
(k 7 12 0x2925a457423461ace524fd6bc2ce7eb8a0629867eada668448448469666681bcb32a45dc1e53910a62866cb32646bc4c9c5284cf0628992f6348bbada0c890a678f610e28c314b6a72619a213d20c31e5dc14267ace418d397f25c4f0b512e3d84b93517b3449108312e14a6684baceb682dca118a34430d6d2ac15a2956d2fcd5)
(br 161
(k 7 12 0x19e668638d108918a3442ed7706b2a4cf1a4146bb8cd9730a116a5599a0cd29a5d4a1173336598439521465d4d11733366299e3d85b48518a0bb156d597b2d65b45ad492b626a5255933c8d0334a109914243ae622e0632858f1ac478799362e61acc511310e10eb99a22b4d5)
(k 8 16 0x34a1aa5dd170bf2f20a334415a5f9aa062b36a699a8b9135b430c7584b8c532c1aa3456d1d60852ac4682da4095d1bc31ea6975164c532c314a966c6fc0de6a8bf9863ac0aa8de68946191106b68baaaa66841a7a3db861961aa3592e079314688284a30d61969e8f60c55545d46a868a9a2356d3341ac912ac564b4859aba5e4aa89eada2da4f5750bc996b385b4539962da3d99acdaf609e996196b38e30d50b55d4cf1a22e2574cd20c33c718554d526a2eab699610a1963c98a33468956b58e18658d525ca683549cb4a272c7873d9b5e46acd3819a62b9ecd98f19167d4d5b55b0cf19615632cc51692da0d15b54d0d159ca306bdab59c8705b99631432db90e3186354554cb73d130a11a21aa344910d129d5916d0b515ac282c8428508b2c298a0b718a429a208510e6883c99e54843a6aba86b4b39713f45a4b3859b5a5c4a698a1c52057b0cb0856b4b894d2d6b685b8c5344cd5cd47))))
(br 186
(br 171
(k 7 12 0x32c1665287e9432842949b0c332a2f667826ca513ea998a6686195a2be19a33d431430cf63c5998a2f6bf86596b59d711530bb89b66cb5ada65c22ecd9fa0f310e6685d9aa16a67a86a4856c358bb33c619522a618610a34244ada54866c61953644c515317633d430eb176af8cb08994a2fe57cc314633d7b34426c284d50a330d35)
(br 83
(k 8 15 0x5ec0febd99a0cd5eccb0a912e618b68518cd5ec9ab361961523159b07598a335ad1ad30c3357b26ab98b99551550cb6158f29a2de7557904dafe63c44cc50cd47d7b0cf186548a48c887556f66c6fca3b1e628c68ddb2237ec7aaa3026458b0cd47c21464cc6a92352645d5316bcada4d553066a8e16f51d130b798f54cbdaaab5863d9b0cd33cb78b78cf54c10e688cd0cd33d7750c62c5489b15318532c2f2a994d62c5cd97314524c28cb952b58548d117333408132d1318662865936bd8335493f411644cd10c733420ccf50d2f)
(br 61
(k 8 14 0x4d84d99a0cd5fc67ab60aa8c55ecb69790ab5bd530cb63c63d6b44c30c5b85b88528c438e30b784b91e619aa1131bc21c7f0c527ccb0c507d166314a933c3f4688b705288f13e2f26b4a120423cd1314b899aa387586a93621d1f0ad0cb33655466caa97354cc50fd5ac19630c32cc55cc66c32d735ad9702dca132c534bc98a30c334cf052a3e14abc9a2bda5e1d62de1772acbb1462cc5b99a1734bce30b335416eb78bda5e2a626d8f12f5dc5dc2ac9b66c25e52ae6638628205711af524a133d43)
(br 182
(k 8 12 0x15f66cc797705191317e26d5b026c8135aad99a8b8678d10689566686693616a1aa52831481334bf071b1e2e638cc09795fc6fd5f06198a1493349b0d13ac65ade8984085dcbf316314a519619618f204cd26d1f54c34431d530a506894a2dc4daa66684d8c714a6a85cd5319a14633e66b3621ccf087068b2226ccd0cf28d7750c2ee5485188734421ccb06794a6a82d65a96630a568d11525e4c31771a23ac27c5ba260d119e4589a91e37e4b9862266a98a0c50b310ed690210a294d133547)
(k 8 14 0x335730c70fe15f44ce31135bc678a4a3ea983f5710569fac28d10e31a25485b86699e0de6188f19727cc519b2e66b4b5abe4d5471790eb0cb21c19e628d118e528b597910e618af936c28c79556b45ccb58569fa2d654d7b5252f0b717614a4bcc718a1762cc28431d532ac5ccb733431c4d49b0a52ecd51711711b5524a533d43173061acebd8cda8e17b4bd6b0528e326c3349f19e1c65b867986a98b39471475ac1c6528618cd284284b898a2b5533f424c2cc3ad7310ecd88b9363365cd1317328e6186154d54cb5abe18e09b31ca50a53ac71863cbb9e6598688d535a5dca996e1162ec2948733d430b9ad651c2fe718cf1671a29791f28ebd866cbd9a2336c79530d16b45ad7157c26c284cd153294569fa0a531c21c5d84d98e6a8294fd3343446699ea1b8a0a19aa4d8c34d44f)))))
(br 213
(br 60
(br 106
(k 8 14 0x197336a49732cec08b989db1eb88bf98f55450cbf856a5e59d7905298e16e5f85b8cd32c17622cad15f08b3149a942618c891f25e4cca18af8bf2fe9d93633657cc795d29a1537144ed5d5e42d6978c32ce44d8517969457c61567644396bc6a49e9553222265545cd911732aa9782accb0592dd6761459c44c5cd6761463d3b286bc922196171554ae93627650d3d1712b6c89731ec19a31426ca530c19a2949b2ce638629762be2ce6395a0af89f2dccd0cd2ac56861ace13e15aa3a2665827c62a662b4524a52be14a19a4f8970ad22c5349b54c1653b2fd6d)
(k 8 14 0x28435e152b6ace0da59c910a5152152afa5e6282a4a993b5b4bf33c1521d62b52f12f294e30931226298e0a32444b8245670914bcb71132ac21c8986195359c30d5b08710227cb8a8e47c2f2a4a5e12f30d5f2b410227c21d5f2b4122b38a9a264bc5ecaf95aa694265828607b3157d0c560459ca9b22e082841ecab3155d09f0c52956d5346445740965faf206530c87284534bc89b2dc2dc26cb898a2da5f94a05dca68f65e4352841eca50bf18ab681a87d2345e4b6922559fa10e2daa6862af20a129571214cd))
(br 182
(k 7 13 0x9c986a39530871362a6898a99472be6195a1024e4c532c2fcb385fb8a67815f30c87057c8730d3959c2a656a262fcd119a06f30c0ab1149133438c6794a2fc2fca90bf059334c53f4334334334b3b22cd89997e0cd226a3843ace6188986898559c344cd54d4d0449661bb2249b069d5f1965bc67ace4386884d99acf866b221332d49d81749b2244ecad2fc16a224c30bf26c4ec912869e8a38c30de2ac1c426c9d9122b4bf44cd5)
(br 72
(k 7 13 0x19b23c8f8770be25eaf83347707e17c5199e15625eb989eabe4d49f0cf08fb2eb9865c2d668a5eb996e18d5acb9866b022ba9eabe0cdaf268868ae66b54326a279b709798620c27a618871562cd5f0548de2ac14d314cd57c9799e338668689c63146a8142b98834bc354a699a678af89b12f2be4391332c7f0c51aa27a44c5cc6aa5e618628d5334224619a21a551c6952f13d25eaf93532d6f)
(br 215
(k 7 13 0x11f26619157d3b03559f21c4ccc30d518616e5fa76b38214d1ad654c5acb98fd32e54ca1ad214a2e63227e986b385fc9b0e31a22e66590e17659d4d34aafa5e17332e28e54ccb2dc4bc618b99aa54c5aca99966294344c2765f8508fd30d3d0a18c50af90e4d8b72141fc224b70a1136a19aa2862863f8af943314294b753427c52827c658ce10c27c57c8711ca10af902c88893f4cd)
(k 8 14 0x4ed7f0bf99a2aa32d2f5cc3355b0dc9a34bc9ead60cd0bb19e30c35a6299697ae62e650ca9897ad6cd859c898b39732be5ad2f32c30cbf05098618a5299e1762b4186b98bca265b8bf0bf57cd10439fa1fabc861868850aba62828cd12dd4d3346576c694b395504391f4bc4bd5507f3342941965b986b393d57c54caf9360813344bc569a216633cd550c9a84bc4bc9b32c68826c712be284c314a19614730d5f0c3344ad0a195f5342bac097112f5e4fd3346505ccfd0b750ccd16b2e6438668e31a230ca30e31761526185099e32d2f1edc5)))))
(k 8 16 0x16f047d935b42f26186bccb3ad6f54c5e45b58f30a382bf8618cf5bd5b0c314d62c65ccfa76b38b5868b5a1d644c56ccb314294cf068ade35ea38c596b2b6679860ad2da6197e19635e32d6729a5652f5f432ea996f2b65ac62d2f0cb34418a16e5a996758bb0979a25f862cbfa665aca992f17f25e6898638c30cad8628854eccf0ab06b25e6184890e186b68378c3372898a19532fe4bc9b13b0ad5b4bf355691472fe19f5b58f0cf5bc3544ecc31c632c276678c319651ace1674eca196b21c56c3156723e50d5913b0b50cb18656ada19ea1a7a0b533c628cb4bc2da4389998616d3549b2fd9b))))))
(br 121
(br 106
(br 185
(k 7 14 0x15eac85a8d118a528d326a2d631e3261ab604bfa92116c2ad619f5ad5d16b31e68ada3225d45fa6a9f86186298f2352f1851a61a60c334caf2b43442bc45986629350b196a16a668619161ee6885d58515eb5adaa385798f18f4fc5642bcc693f0af63d6b05d95e1fc3141fcab1ae2bd790c533ca522c2345acad26408b35d6b0af2cc5acad0af27e5e4a52d407f2cc4b8c71565295934543)
(br 170
(k 6 11 0x4585ac8933428eb885f9ee1ee68949294294af17902fccd5b5170c78f75b53307b94a1712256d30c5ed5d26c22c12ecf9ae31c0cd1e4459365d8ab16f09b63cb316b2f257a861322ac2643355d2bc619a62ba1f4c5)
(br 205
(k 8 15 0x1330bc95a8f89d98f4f461447da114d31a614d0ace63cb591a15b45c3dcbaaae38a22ed0aa65ac2d65dcf74cc11615a7b8af63c2bdb34ec2fe5e53b18f5740d754d6f16355c63d5b45c63c5dcf74cc9b5b42ce5b59f0912b445c9b0ad2bc2bcc30af2ce5b55d16d22cc5045857ad627a56c2bd852f2aea7e16d23e59c6f2d68b8c334c342b688b89314a13611ad1b1e4b84b84b94a1eeb69a212e998ba82bcc78fa4b94d19abc81752ed2f2942cc64458d792953f0c708b94a5d8b19160bb26cb51a24cd8f0a526626c598d324c5c4c795b1790c2528932bcad069a7e18f22c4a9492bd6b0b5b9a16b604b4b820cd45da904694a315911ad5b426c3e8c695abc8bc9594cc2942d4d715668b3ea18a49530b522e4cc30d6b16b54d6d16f2d622e4cd6d116a68b68c30b6a9a9993b5fc2665ad9f1652b65b497186468c095b34662ce08b6b522de5b59d16d27e2bd7f57535)
(k 8 14 0xcd01e932116309712b46296d09b08d4f425cbc84488d2b54309f8b19364b84895a0f725c8d16317155d472f2b6846a6a5a8244c50368fe3156d0a507bada5a8bb1564685295a6885bd6d1ab59c2b44daf60b691f34d631bb31658c1a6b1b56a18abaf6c7817ea99635b42ec3589713f1162bcad50c674a685fada6294a2da50d350bd956a385d85697e15a57ab68b859cb694a16d5ec9d93d2b6a389b06d17b2345695b0bf5b4c5023cab15ea3857ab66985f88bada9a9860bd922b395d059a7a17b15e48ace4689e9362d62d656c2bd475742ce558af30c2b51734c5742b62d4bc95d4fc0ad26ccd4cc68b1e1774cc9304cdad2f234416ae2abac797f4ec19656835cba96a4b84b96215a6983357b2ac19aae93b2b657a8eb68978498335c15acb88d12b41c12b56b0d73459f50d69))))
(br 102
(br 105
(k 7 15 0x15a2a62b4950ab15a4888d046ad62d631462c8f2ac4d8244ab16f1ec3165baa65685f56f31e19626c5acad4fc58c42a3e588588ad156a39160b285b481244ad11a1dc50cb793f11a4d8952ac0c528e3b89b2345689514d224af05589554c4696e15e35c5b45a58f2a6292ac93615622c5b89b2b4b145c20423c348752444a8568952ca12a3496e13f08f50cab1432ec8d3442f62d6b78af2ac23d5b16226c15eb5847ab65695716f54cc3)
(br 161
(k 8 16 0xc50ba18a429022b44fcab0479022442dc2dc6798b2e631eb2833d734bc52433d2f1731eca9b3652863c9796f3a4a983f9225591608b20c22d7315658af20830de1fcb318f336478162beb5eb78b999b4fc2d44695e19e2fa63c8d06292a08d25467b5e336a4aca19e16e6baa616f2cc5696245863cc0a7e19b4fccfb562bc5956f2ad6b08fb362eaada2e0cd9ae9f820dab2dc59c66d3f2ac7ba6627e22c2dc2dc6f08120c31645ae6528234b72d45d80fe4091a08d4fd7313f09fae6428d5aea5296613f13f18a52863d3f2354d0810478f63141856d2944aaea5580feb28f72945d8c707b93f54cb72b4d1)
(br 182
(k 8 15 0x1164cc5ab1e08908b2049f2944fcab186102294b1081162be8569630c316322ce91ad11758c68a9a2ba674a68ce14a2c45a4b996b27d3f0be90245cb5828e74ae2528408d2574af1ad1a2ba98a2e615a9d9530d6a8e3457515d22e5ac6709f1662b454c9994a14aa38ab16b2c4f70812ba5ac8b8ae8ab2e6a395e2d20a993e2d57314ac0852b261026b4b98c9ae22ca68b229f8fe12213e2d25cc9116a2e8ad06116518668834461b225cc69045aa6908ce97d2e6a494a0a4ad6309332f20d2594d121410a9f8528c8a7e7484f93f2b454c9f89faf2a682925298f1a2a98a9a9a5dcd6aea17e14a618a9a9a6b5630c32bc8108b0b5186b99625b88b96b1a257445cb48645af13f2acd11332d6cda9a28e29a7b8af2c6be833a68a7e574b59475cc8d)
(k 8 15 0x6896658cc58b195717d5ac55d8b0c35cd3117d33a1a2a6855899986748b988b1734fc5a5632444fcb1aaeb389d83a5ad58c6c47497563d551711732e2d597517158c59cb19753457915b0554811225a9331a2d68b198b0bf56c28e6195d1a2b9a9a29a4fd9d02bcc30ad95e4f90258c204b89332945e4b58bc94a9f9d208b91a13e5dc81133224488b288d3445890a2ee1ab5fc30d774ecb79630af0c358cb9ab62c68f8b595d2f29f9d22b65cd4d2dda50bf2e62660de2444789f30c8b8f218b54cb18b9a8e1069d8c308311e689ee2e247c35e8f9a245d751472bc2d64a8598a687d2f25c42ad5d23c5d49514a3c85b848966122568b107929563028e619020de4a8b894a7495e6288f816a4f8c34ec8f8bca5e7b8618ada9a29aae8978aea667b861ac63c89d95e5d49b1631730f2a68534d13dc1ecaf2357b))))
(br 98
(k 8 15 0x16d2c4978618294588fa10223c459861160e24e4af13958c8d5f425e53855d6730c54c8b16b50d4d08116a30cb5ada12218628c244b695eb3959574cf0d78b697e186b9a72102564b3aba057aeed293f16d15e4fd8f05d5e59d058b222662bc9f97e5642fcb9acea68534a903e9792041ac4d8b518622c2c47d2a56d0a9162a1aea6b8ae9632ea2bce902e646a8e15699846a761a4a32c605298e30c6f08b186b98a19569784e56311a2c6ae92a0a914ea68932da294bf16d0bf59cac85da5e9f85594d186097a86a694a04594aa6ada2b5753443a4568102a395a61826cad2c41561024d8da11624c30c9b2b44a861962be8548b38bf45c15345c9b2c422d6b058aa6538d100f2bd91e56c45a8e61a9a1261265784a9561265682ce2bc8f51cc357427e4d8535172bcb58ad98622c22e57823cc32ad67234d3)
(k 7 14 0x4e4cf0d72762349fada26c33c658b58d2a766b93f2dc08d2bc6b9532ca15ecdad6a1865850cf70adafa2b630ca9aea3e8ad89fb361a93029fae6ae850cf72340bacd8b985d08b66cc89d215e9c868c5d2d6ba88d5b4d71432b617d5d5730baad6b68b6aba67a6a344b5))))
(br 139
(br 106
(br 170
(k 8 14 0x4d8afac614262aba2ce17e18ab39750c8ae2528f258d6d15f09b19e2cc5d84d98631e5acbf5b457c63cc51532be4daba458a38b6a865ec5ad5d2bc14932eae89717115d316d08aeaf2644792ea2bab18ba5b826c6d05089b5745d34c0bf14a16645abe5ec13e458a55b47f0b1aba2e22844494a0c32948b0bfada2feb196963c9b0ab04498d2445291611259857c8926c1e49509116b5b5632dc5ec5b852ada578a4aea0de18f574a397b0b328eb58c897b2dc9512228e2acc597b17b5aca134ccd)
(br 175
(k 8 15 0x14909b50c1ed5b0529362cc26cb72d66b84d8b59ae5d82ad67153524ad97e33e18f6b4cd0d759cc8ada2b6294b389aada2b6a39862ce2ce5f84d4c356c16e5acbf136b682b6a38fe2dab78a1b3e6b9160d750c26c50cc718622d9b0d5a865d8c29350b517f31c294c326a3d86ad6d186a3ab62d256cb6ad617626c2ed670c356d7b5d42442d66b85f86bb22c5ada3225ac5ad432ec2fd490668b151c5fab69f8c897f1912445fd5714362cc28c698516ea4819a5284b8b12dcbb17e18f33430c5d4bb17e5a95d26c2d463c5bb22c5844cba96ab5adab18598ab22630c4d45b976286d58668c362c30ca38bb1b16ac6c58b132c8831ec88de2dac5846a6a4d96b1675ecd3)
(br 205
(br 154
(k 5 9 0x2b6908af0af15b2daba8ad92a6b89098614735cb10cf85888d55cb5a86136b69a62922fe5755b08b5b4bf)
(k 8 15 0x3f5672b638a55c67a861362c66385899e25c1363c88b2fcbaada13650c9f84daae5e422d6734c2d41e43344d9a62bc56cbf2b421c9796725c56c6756d2ceae850d65056a86b18b6aae2daae96716d2ba2b42fc9b56c47c6392ec78de0f22fc142a68979fa2a9670af2ea59d6d09b09b58c1fc1e4b19365f8b18c504dac6b685b4d750c5b0b39765ec830f627e594b3956cf8b685b4a182f8f626c7931c31cb315e19a59cbb2b416262816c9b0de6b9162da54c1e5330fd2daad9865282bc7b0cf22c63859ca19065d8a196d18a558b697e0c550cd30a4ade4cccb95b0d32b6629430af2ec67c628d35b4176a185c5432ea3c8b19755b4698b6ab62bcc72b40d33356d22615ead857aceaead60832c45a8ab03fa26698bc96d0d359cad95e03f83fadab7a262bc34c5799e5982cc334af162b684584595e629ae08f2acd195b30d47))
(br 180
(k 6 10 0xae8bd835cb754c5ed475b417e4ccbb9535b58b0ab18b1632fd6d14734c5d85b81acaf186a3af6b38a3ad627e15e638971c11a21a25ec4a856ad65b97767d430910d7186a38970b72fcb584b8bf63c0ad2fd8f5b55b)
(k 8 13 0x47c69ac64fc5b4bb85b8c32cab79472ae2a615e55cbb50c34d636ec34cb684ba7e5bca3863c97976b3826d8f16e1a64b863c4b8ad33e55acea18cb8b396d1a15bccb9472ac2ad431a6a9b562ca12234c59cfd54c9f8a98a99a6a1869869a86b186bc8f869a7ea985f863d7134d635b42949a93f16d26c0964d9a630d5762c50c668b6863a3e33c5bc4bb562da618b79a62daa3aa61622ec44c2d49b09729466aea1a6568b6a8e2da61aae15633e15e5f855a8e30c294bb534147244af6540af2ad4d1750bf535b318669857aeeb384b95708faae5f8b399f34c186b3a8e0cf34d8f0d317e54ca3adab1af63863f4618cd15a29a12ed089fb1e4d4a387e85fac661aae3963345eca195a1aea38c305b9864d45697e48831e4b8c32fc9a9475b55b)))))
(br 103
(br 102
(br 105
(k 7 11 0x5ec17c3b9562cc17c599161633162ceb5966488bf05dc4287b244b32242ac2ac850910f22156b11205bac6c58588852cab59165382ccb182eaf2409490458ba2c450c8d6745e4c88b597b116b385e48150d4d18b1532ac2fc57af62f25c56b214a10690469752041025d5432923d89208d59c1bc5f48150cfd07b2a61b11a5650812d26444521495)
(k 8 15 0x3598b2ac234a688512a0f650866cd7af659c2acbd96773c6f50c3363d97b56c3142ad4305fb162ad530cd8bb8a72ad432543362fc812daad87a9951432da3f4086bc98a40af61532ce7e8c506b50dad1550cd902a1865d55286b582bdb517d5557b5c45b42d67e85acab50d9b2faa4aea16762c0ba8d64098b067294ab0d7b164582558b2dd5302ce55b4697ad60b366c5ecb68b32a655a8e0598e663c59421458ace5ad9f3160d2254358a12bcab18f2d61af2bd6731637a863362fc2dc5f98b22c61828d6d2bd5b6ac2cc5d8508a722c5342de14e4285d2b6458aa95b1ecc508b50c29a628d69212356d0b31622bc538c317615e2cc7b3f59b0b32dd63))
(br 126
(k 7 12 0xa98978ab0a5069aa655b22c58408a50a90af2557d5ec4bd6b08b16d286348488a912a1562cc578952056708b1ae28c5d0b391652b3608b0a31bc5f94a045b36ba8204c3644a915ead8315432c62a65ecb695718b156b39ea17e528ab95330c1f4286cf8c328e7a862d1f2ce102a195eb48244bf106ad83794707915e58c1064086f22c22d473d451cc305b46f22ca566cb1)
(k 8 15 0x58ca3a72116116cd81e521152528ba0d714a30d65030d214e56d2e215e1674e469ada58d912345d41ad1a2ba8b15b59b1f42da3d834d672a65b48b1671a6a18b39470791652bd431865582bc8b186ad83665b55318b58c8b0c30af34c3daf62c61ec45a862ce08d2bcbb852af6a186197754cab04597e66d5b6454d0af16756c5b4abaee31c17555574234b28ad99b22c18e55a5e2eabb81ed430359431ecb695656caf057b36b1829aadada5ac28c7b35c10c146adaee61859c4a95e69afa17b50c5ed570b2a8655d7d0ba97e2fa5d4b556d350a709566c5f8af2ea2fa2ca28c204af05e56d2045d08d2159d07d5d40ab2bc81040b221026159b22c322368812442ac22ca30ab2bc8d534c501f4af50c990409161b4564ce91a5085b8254265b123452428697902baafa0bf0a319134240aea2445d11ab696a33a292ba969165322286b496d1b12144c91a1f42358d0b6822d6d7048117b4d54d2c4f5)))
(br 97
(k 7 11 0x12f0bb57c25cbf58c6681d4a92bc534a515a1020a91f4430bb0bf56d630bf5dc204489772bcc50bf0b6abe1565784597e62854ca108d29c5f8af16e2f6a399a2de040936b7aae1262dd5f28e2bcad34c2be58c5f4b6aea5a87a96216a468a51fa2ea16d08b1e422c9156ca997e07e96d56cbf58c39e5bd5b57c57cd3314d7)
(br 88
(k 8 14 0x16d27e3362b25595f0ad292292af94a4d84793f234cd08d0235432b63db3a1ab57c176cf99b50c2ed675342be09157d5b2cea698a0cd8ba57cc51791b43e84e4c52356d0af15f051b361eca9aea5ad6d2d42863794d14d2c66745353f57c57c29458c9f8af63ca396b5356d0b898a10266ca4adaba99a6b86546b8af1531532c657ca1a9a4d82f6a193659c59c911432ce5789c8a695eb691a0f62be63c9b2b4c50ad08b1431ec54cad2045e45d28e1120ee234b31422a64d8ad14915a5babe28e1dcaf8a395f54c46ada1472f629aac8b71dc59cb1b2a3625348d08716e33aac8b6a8ea9b2210218f59cbcb820ca568704815b4214ba8ad5c5693342c63b9532d22d254c9b0ac9530a3ad257a3ec28b69855e45d423458caf2a6c895f09b5a4564c799aa182b450956156578669765ad673f4d3)
(k 8 16 0x2945784099a18a334bf0af2b44685b40f622ccd6ad5f0b520c1421c42be468f211a2e846922628ad9fa1120de57c8d15f244cd04b15f1ecb56b4356b18d5a862be50d8b09f99339eaf8bf56c5f456cbf5ad650d5abe19a2fc4fd5f13f17eb6ab62be234b2ad64f8b797f18b6bc4185b42d48122c56cc59365f8c993f16f136d598b57d5335c7181bb47d6328628657d8b15628657d7b0b3156316538448b192a5d97b234b58b585d96b2f6a18f62aa50c5583f8a762d53334d3)))))
(br 103
(br 157
(br 123
(k 8 15 0x8d2ba0ef1425d8469562dc5d14ace84698608b156b590a05d132234528d8afa5ad4308d08d10ab88b597d254a4838abaaf85949936210a6688d2ba5b8a4a6a1352ba2eada5a85f457d435ac286ce8c333450cb519d52433a66af233ab69620bb05b91aa19322d42fa469465b4d105f9163442dcb59575ec0bf574a10c32ac344b7179294589de0ce9a230da31575e42d4ceaba2ceb5ada1869a822c284b50af16e689065ad430b68b698626ace8c696d345a319d0a4986c695527ad88c79711716343358119d3442cec698131eb6ad634632e3e822ca16746358b09918d33a2dca159caa855ada2555d57cd5)
(br 177
(k 8 16 0x2ceed8bd8619772fa5e5db66c66c5e468a861867e8c50bea7a3f4a955c3456d07e8c50b72f25accd0595b10e23624c96a6553d0b118a5b4bd98637816e9e82e9525b4b514a2d61665b9aa3f41665b8b59fa6686698a2d8234b112f0b8a8615e5ba7a5a89e9aa1aa2c56d02bcb52dccd12f3f4836bc2fe618d7ae21a2be82a46aa7a2e250c2faa196e5a861ada25e68b462865f44f58d292554b6ad6af85b830cbe8e25a8a919a3145ad6d2fc3543623266c4d54f55f1fa2925ec2f69e9fa0d5254b7334554c517b2fab38354b55b40cd1bdaf2bd5d)
(br 87
(k 7 10 0x13d07d085314cd0a19793147b0b52445ac5e4c52bab68314b68fa6895613d2d4468a51621662f2575af038858af2b3ada6285e4e296d214b595d15d15d2cc5f56b3f4cd1bc2c42d6428fd2da6685a56b3541fa6689a9aaae810266adabc83e96d34483)
(br 213
(k 8 15 0x488b38b33341b163ccd02ed673542accd16d2c56b1f4167574aa9912f26a9320bf354588a51653225b4fd176162518628a39aa3f45987e94a66862952618b68c50aeb165f45a4aeb1e186bf85aada668d894702fd6d73c30db11a2af8adafe31ebcb222da0fa16d6355d3542d46a91a0b73544299a2da33a2cab68bca726284688533419a2c4c317d5acfd15f18d574b59aa338b298d17f0af96e2beb5b1a51cd5153041b5e2baafaca66c430d119a3227e8b698a378488beaf21395e56d2c47f19d1956bcbf8382d19976bd6b6dd6716b2ce155244ab2fe17920c5e5532fe1b920cd1ad6d78b3b362aa59cbf16b346afa5e2fa5545e5671672aa5582c5671975e45e4b3906d795b15b66c2dc2acd112f2d4574c516210e5accd57c634778b704f9de2dccd152314bf67c8b)
(k 7 11 0x4183f57170c5e459c55b165fd690a92ba2ba6a8c52fcbe8bf8c586756768c63d6b32618d59d9728ee1ada0b6a7a6445b4bf5fc3465c56b2d22d2a9a5e32a67cc695d0b696abe8cf9fab3b5e17d344548ce98a2b659cfd0b39a230d6d0c55759b)))))
(br 143
(k 8 15 0xc797717357d6d15f5f42beb98cfab64585582acc55d4cd095040b5a5c57508b2642358d046916668684d9b5a2be6a9475b5630fd08d1562bd7b0c78c2b362c6979472ae7e962045956528b195e1166698a18a12a314314af1495d44699a2a655d352d59505d56d2d45d42045a84596229cb73346984c9aa2a40b729c8519a3542c601f4795cca72c4ad95322ca50ac9661a65f8579624c8579527eaf215e16315917e2348b35c2b2a395e0af245673142d4578bf2ce6a862cb197633a58d7b05b8af3f4ceab60d362cab08b0a134cacaa611a142b18af0b334cd53355d04586a95950c08b2945798a2ea57c6296a15e4cafa2a47d0d71ea264b18d5234314314af574d1)
(br 151
(br 102
(k 8 13 0xbd8bda92554c5857c8b0f72ac2dd750b765422c58cb8aea6296a0bf057ae63b667d432c6cd91608b1fab98b709150cab0204b8916b9822c812fc244ab62c14a3159b1565385b8a75ed7901023dae6628779760f66bcaf8bf0c50c51ed735ec5ccaf877850abe2fc4791612223c53956c598612258c5d8cf85b862962398b18399632c48916319f5cd6522c57c2347eae658cc30458c538a428d52d420c7e8bf29c2542ec618af916508cd91e15f2844a9567b8238294a720c20cab2bc10e508a70bf2dcb88528a114e778a1abe04194ea48893f43f4810be9ea628955d56b)
(br 98
(k 7 12 0x1c42e93922c2ad751f411e3e8cb58c286116b98bd95e2e6b19791f47b0ab29c66cc582ac8b2c62bd6b05296b162458ab0811ec5ec6156b2be4898608b0f6b194e7e84596316a2bc9c834490ad6242b3b3a4685585498b30a10a6891617322c488bb9522be5cc2bd7b156b39861523445f8ab29d4d)
(k 8 14 0x7b8d1ac611632ac29220a13dc0e2af8bf58cc30af986ba8a18ba96b5ecaf09e85e4d150c9116b2343bc57ca129a1855ac77a7a18b24c4f56b0a11a2142a49222d6b991a619aa2d62ea2657d05797d5ac5d55f4f4286bca9a1165b8458c316b2645391a0594baabed18a195f2eab5a7a1715d412a102af8e23e83d932be8b298d0a75f46342657d5ac8d2d40af1f445845b5eb589914d5e431ab5850d6b16e459226a82fa5b8a716a4694d0951165584c94d2bcd13d41deb381de45b1a17b3454d6bc2342359d244a504a962264254af0a19621672c47d2942fc23c5f962bc85885897e618bc8c32a450c50d6b29cfd)))
(br 163
(br 173
(k 8 17 0x6a8cf9752d45486b9621521165a9861165d4cd03344f4b535a16a334c357c5fcca9975f4bcaea0cd57cbeb5619530a5e5755cddb0cd16219a2a4cd8f6b181bcb99ae3865095e0f20a11aa3f4668f261857cc0986302b597317358c8b0fd2e6578e1862b36ae87eaf2488db97333632abd85a8c358d5705298a27a6185d445973314a309e9165a83555d19b5acaf0baaf26b4ae99a29a5e42bcb517933e2bd6b2c56d022c9a98627aae8952845882c4952bc2bc0da498d59161021ec4988d2bc2c4a930cc50af14208b30cb1334d3)
(br 181
(k 8 13 0x1aaae8be99aaa8baae60fd5f415f3546897765ccd86e4b1615751750b52c461468d811a966cd53dc162b899ab682a5751975c466d851856e46bc58c7bb6208b30c58cb33541ee58cd5335a30be98558c334d30a12bc615751750b5614d72c53d19f08b2e666c7b8619a6d195316d17515e619532fa33630ccd17d2a65d4b56e457cb98438bcb3e5d466caf214d50d529a2ba668579fa0d52ead09b95b4b9867d972ea5ed7d09918669aee2e657c9e8c297953433e45afa15e30cd31793825c466d8514d5f56d2c567)
(k 8 14 0xbb95319532e19a19a508c55ccb6986344ae858c2be5998634459d5d163162bc8b38be9796c4d3b461a71b95e5631a35756d22c3d459cc505898abe8314589167e8ca83d83d90261845af2668b18459eeb6ae6cd859c9e86a8b15b59b0b6b36ae8468ba8689ea6ad4d1aa0c3162b39fa1eeb6ae62e61a22d56d0b69662842d4b157c5485e4b396229cfd0cfada5e4b98ae9730911162bab6b36b398ab19961fa5b45c4cd0479793f428ca69792ea6286294a12227a59da33540b68f6a6b463462ccd52ea669860be5dc234c30d516d5e45b55758c5b4af2ea5a8a696d34459c4c42456713d554af0cd06a96a9e97d3dc15e538cb862afa619a633659cb9ac6ca86685785982ccc368cd54f419a5dcd5554354bb82445798a2d42bcd50af34cc30ab335675757b)))
(br 181
(br 179
(k 7 13 0x31a0d560467d8d6ac354f70d55d467cba8ce9792ea70d8f0fd60463c34466b7e35634cc798e33ecbb1ab987058d18d0dfb1ab985798d1ee0d52d42c5651652bc69bbebc83345b4b52ca57b1ed5878dbd38a5947042acc7634ba8418d32da2c4628b6956bcb3ecd823c41b3e1062ad775ec2c4d98d71af2bc2c4b2831d9b162e2b3e19d2c46f59b0589162bd9f0b53dd6d0de868aead7aee19f31a6697734d7d)
(k 8 15 0x8319f66c5a8bd99a2ea08307b3359f14d19a90b5e3824d4bdb86578cf8a519a0d172ce09f319b5ecaf2ac264d305d5972fad7833ebeb5e34c2d4cd2ed630af33634cf70c72ee1a631c779aa16a27a988bd9630af6acba82d4b295e564bab6a19a5d53113c2bcc766c1aa558538c68b119a116b69560cd22cd30ab3459b67d8f0ba8f622c15e9e8cd33e31aba90619f22c19a635552bcba9562aa6989e869b3e08733e41858de36bc116668c534cb10559af67c698f75dc33e29cb10b134c7b8ba99a3829eacabeade08b16d2b25786999acf9750cd2b214e698f75dd7304599a16d3dcb50cd34c33467cd318f33e6356319f5d411a5a8cd3dd9b055b360d167cbb1ae31e6342ea52adab187b8cd0f719ac693d2d4d50a903cb3eb68cf86d57119f5b4c697d58c8b0a134cba8598950fa7b83dcf526416e7b88b18f5d4b52c55f))
(k 8 14 0x668beac6bb8336b697d1555b1770f72c65b55f0b6aee18ec785d531102ab95f66cbb066aee558ad858ce7b1ecd8ab0594d75b41ec5b96d3355f22c29c5787d1ea1561a65cc8b3145ccb296a3822e6b8840afa35634c2e269b222e2b996266822c69ae25cc22d213542d414e2bcab1eec586a8b52ed77059cc795635dab2f614e22d8b54c2c634d5b1762ac3542946a8579622c62bcc522c714be86a8812fa6698d2d5670df835664c8b714af59c4c4b9862aeebeb4e2922ac244162459a663418ad99a15b56714ecf85f56765c67c5381a645b3e08b13cd76ac334334b3ae2564908a92bc2a435d215d58f66d790b3066cb9ab23e95e33a15e3e94a08b3dc558915b42ec22cb31564685b8cd84696e458469462fa1aa2654d2bc2541771557d2640f65b893234bb09507d2bc5f5752acf508d0f71750a51267bada6a85dd755f4b517d14a53416f62c6f1ae4583589558c0a35dc28d8f534af314d1))))))
(br 97
(br 151
(br 106
(br 116
(k 6 10 0x5681126696ed28316aa8224b75cc8b156cb8b3858cc55cd7b08b2d62e655866aaa77858d5527a4d8c593b13d5ec6349e852b462fe19ad896ed58c098d18d3dc5c53d5ac30a5c53d58d5f)
(br 215
(k 8 14 0x5083dc9991625c2c6c5926d08388932d45d89d89718d0de458bb14926ca50a99161e42e6458bdaea5d845926356b1813650a7a5ccaa9ee5b9470b70669424385cda30de45857c8b24c2b4bb07d1266388f5ac30a4859d15a0ef59caf85bae6c68ce9851e46153d0c28f27e8458c2ad255422d6b6f42be478b712e51c5dac62d6149335551630b75ecb5a7a7b8c28909491f41c422cd118d524ad035a927e8a499aba8720e7916b397b2ee2a6b48aa9ee0a49776acc5b6227a24da357c2ec6288b0bb1553dcb75cc32cb9a8e08d0ad1de5eccd2be2e67eb564f4dead62f6554bc9730afb0a5ed3d58c91)
(k 7 18 0xd297b05b95a27c50ae608b5ccfd12e26c1162d4568b9b56b586ad6b2942ca458509ee5d5a357c2925cc8d0b994732c5d96e17e7e8b48779562d218ab396f2fcaa8e78c55ccaf9162422e659cb5b0a33aa485694d5e42dcc6862819d7330a778fd2d2b393d17357c59d4917332e3f4d29915e48b0468fd1475cd6701bcad345691675acaf0525a53349e8af555ab09b0509ad57d3d15f2f65ad4905baaab99ee1734846898558c91)))
(br 104
(k 7 11 0xaf314314a90bd85788b5ccc52be1521160af22c9117662acea6859c45a9a528d185b8f52c6b394908b2948d0b39162ac2ed5f1775ccad0910b396ea68b382fa458ea244b72b42b4a514d15e244b198a11229423c4598aba822d67234cd)
(k 8 16 0x554459470a998b6bc554a4ad6ba8ba97e176af82ce5691615a5d851c5d90218ea4aeab982eab5b5e16b5255f31607d2f256ae6554f703f4a10a4912ba8ba8a1175524b113d234b199a0cd2dc5489891a5a85d5492943341472de3784bb46409851529898a7582dcbe8afad6b18b396208b14227d7d07b0812ec2b44089f22d7306f2e6538458aa9ee5285088b15e14eb18d1977294fd0f716f68c28452827cfd6ad6b2c6af82942e2aa97322c294af2242948f0a517e4885294e2e25ac1840f71d48b2057d0751222242bc5d8f7204b1ae65696e1631d454cb79635540f72c6d896eaf9366685b8b596357c121224b7334b514d17911eb39631792e22bcb1aaa2c6af816e2185793e4084596324573314e9)))
(br 153
(k 8 16 0x5b45fcb78b5a2656454c0ce2dc815fcbf13959cc51673f429a6294a1325a8b115a2d6748b48c9a8e2fc5ac5646755554d6f0b8ada0da5f96913b3a57f074afe1d2b6b366a8668ef0279af1bc19ca9866a765f89d92e2e663ace28e66cb9b3e33e16773c13d9f2fa5faee0bbb860cd5f5af1af31c51d911bc19a4fb3609f5acbbae61d259c5892e0d506f3353b0b5ae62dabeaee5fafe04bb36bf83145bace2fead97e17f59d9f1cf54c3bc6357f0c6ace2c59f5ac44c0de8985b99abf8c89de1deb38bf9552cecfa8e45b5605a4d55dc09129c5284893622ccd16a1aa5696e16d2d46aa6a5f82ee2eeb5ada6a80d75b48d35416b2fcb7334bd935136bf93e155045b1a2c56b2fc6bd470cd1aab98284cd11a05ac8b3346f2b41bca50bf16b6bcd516b5cd673bcf7)
(br 137
(br 163
(k 8 17 0x1a65bc2d666abe04593e2bcc50b991614d644ae96d3548d0d557c2842bcc534c2be628af3442fa688a688d314f50a698a5485b84f98a5b45b4d50ae9aaaf8af2d427c5b84484491e6986a91a668b20973361aa314ab0d7b56b993e5bc66c235912feaf80ab142b59aa3145691e69b460569aa2345bccd34c34ca91c35fc1965d56f16f22c2ba6cdab5fc2ac9d96b2b65785ad6f34cc503149db7e336ad95e1535e4aeade2ded18d58af5ac1964ecc0b365acd1afeb686c59119b56cc297f2765ac644c28cd9a6d1abe378314334af34cb1)
(k 8 15 0xb985ecb58bd96b17b13e469221a924c529766a85999aaf85a9a326c29c1424789734662c204bb0875ad5f16b2fcd31730a90a94f4afad6ba8b786aaf60aaada5f96e09f14a24c3026c58b22c3164596e0c592629432cb76c4913542dcae99aaf85b57f0a918ab786aaf6de8116b697b16d26c35cc55bdab0bf0a509b3156f068ada2dd7f0bf15727d7b066cb518a335b157d7554c2be0bf6accd9752b257d6f1755fd5315e34c2c45b4c75ad5b0629a2354cf86bd7b55c37e2fd6d1710b71bc24cbf6ac2da668d52bc2bd7b5fc5fc57857afa15ecd8644be8af5fcbf65c1326885699a1222da604931a331ab58d38c5b625acb7171294d557d3b))
(br 163
(br 105
(k 8 15 0x17307b83a8d10973143148d11257ae6558e9829ab3abe08d2acef04f1cf0c98f2b799f2ac0eccd23da30162b395e5595f5cc644988ae9955545742bd950a915e37856962b3847847ade16f74caf5e429abc844b7e29d731ad7b0ab0b99122e67b9de2e61352bc27a5b4af2c4ab8f76bc6b16768c59caab3e05bb469eade3724d4c28508ef0ded18b71aeaf819a3db462ac3593523d6b06b0ee1d25688f05f55d2f2e785cdcf2ce569163560ce5e48b0f65882b4c52a464c2bac9b9e65cbb95e0b10ad79c8b0458ce508589520d50a13346b1121ab1ecc506b2b4af6fc11a50850a6a0fd2ee18a468bb99a3229a8668c52c47b2bc0ee5795acf83388b0672b4548d70ad2dc3f49703d9422b48f57d5b)
(br 106
(k 8 13 0xc88aa8b6b22bd85b57966c5b5630bf95f614cdab61714ec5b44695618a5b47eb362ce2e2668d3995336a696d5cc1662adb12e22da6146157b5742f69e96d2b64fabe30a2dac88aab2a15f5fcbd9a756c5fcadb3616f66c5d57f54c2dacdac637b9e16e5b409e3c89f0b99de7b9221671bcb98b9ab609159cab1791855ad6d2bc19656cef2f62b6468fd1ad2e2b699abb8b399b2d60f2ad8bf857d5b64419ab6ae62f6644b992e2425b45a46b573322b38c098535e5b4c8a7a45b561912f66155f2e6356b7ac617b27c27cb71852e20debd99117b322b38c896b2feb68bf97327d5f049ace156181244ad5b45ac8b16d5ccef3dda317330a5d4574e916b0a535c15ed49d2352ba9915b535)
(br 107
(k 7 11 0x17d4d410e58ada16b57cae96e5a8ad822db12725a8d12345b4a6857cf526a5b57511a5482b6a6a42175047a9a3a9423c88d05cc8b234a313916b2b612eafa9a5898a0792c62e69c97531414d1e44f9393156d29407912e0f2458a359cc502947915228cc55d4fd)
(k 8 17 0x8725cb50afa7a2d4a11322622848d0b527a3f4a91592421755b4b13145ec5ed9133614d314ab0aaa42b58cdab61956b45ad670e92f6908bdae2b9822ccb0c527c19c4f88728447859832d5f59c59cb595f22c0ceafab608759d7316b2bab695a3225b54d0ad2ee5b4af0568a1112438d4966302a682cd71294535910fd2da102534c51120891bca52bce96ac5e42956d17b5342b5731953225ecb98528892dce93dc5cc3789eabe2bd6317b2d60f516677456cb39fa5b45b45ecc55e48175417356d952aa5b5ad5d4cd04689715ebe8a695229a152908a32ea146146b391a6287a86291ab682bd212b417515e379460af28d772942bc244b714a0c8ada4598a5e457c2e6b39de1020de57963314ad0bf99159c2f6d097d322b691a1462b415a408752dc6283796d29575334d1))))
(br 106
(k 8 14 0xbf922af82fd8d3462be7e8b38af97e779161fa578cb8d397f31a579572beac8b38554a496d1775e4796ac17ebb95e52859cbb0b36c45f81362cc4f0bb59d5f0930afb1a5697e4581e55d2ce5fc9715e5b857c59da313d6342fd776ac5dc5dd692bd6b0af0bb97f65c2b4c52f65b4bf0d79b1524aa9911ad5fcac816e9eab2d184f58d5acb6abeb1857c5b55d3a45fa6a1771225f85646bcb759c5296b3bc5dcd396b5ec9a83bd672d6b6827c295356bc4d4bf55c674d88b48c8ada1a35b58d3022ba122668b395a5bb8a1a35b4b394a30255cceab218d524634b6b4662d3513d2ce31ac59692e231ab697b18b6056b57cf7)
(k 8 18 0x1352641169e85b9362c63dc8d2da2be2da7ba6a5a85a8bf2a43dca506f1ab57cfd0ac9675fc2ce5acae8f25655f16d081574bf3142ac59c6f0e190229468d6b2b6af81bc6b18a26cbf15f1765b8bf83bd672fc69421de716667d5f22c57c27cbf04090e0812b42da5698b57c8b08115a4f85691214927c5092216d16d57cad2c45542fd79294ef11a0ea0b71d45296d3a42fa2fa9eabe55cb68a52b49b3dc3a4528ad0be94a4d8244b718a5b4568be96d294bf0de1492daaf84d97656c8f58ccd08717e28c17e28c8b3145681bc8b33426451857cad122234cd3dcd10ef0812b45b8d10a53f428c2b4cd045902294e9314af))))))
(br 104
(br 182
(k 7 11 0x2ec5a84596e2ac2b45aaea15665866c9dace578ba93f0ef4eca3b220ad2bc2b49314a31c5ac1ed3b18e32cb50af98f4ec4697609714a23c8d15f16913b244af11a0c25a48f06111e5295a5b9ee056996a38379260de5b85b8b515a14a59851c8b147244cb57c27632d4719b5acaf0c72ad1304586d24c1261de4fd3b1b4a50a508b1b4ab0972dcbf)
(br 171
(k 4 8 0x2be2ec9315d51c0f757450cafb1a5d8ad1662fd3b)
(k 8 16 0x13b116af8578b996e226af94718d4ecad15f5742ac2dc2dca51852d45591a16a2ac2ba49877956578fa0c72945f8ab0bc8ab50caf15f2f25a4c88458f7234b75340e24982544391611f1c4378a19065a4f72e65b88f9430de3bcaf06316e638318ef11a1bc1bd5f32c5595a4886589792618e4fc2b52f5ac2cd470bd9762fc2d624cef2bd3b05d91a1435356b28e4ecae8578af8af5ac9d84594a5696e0de18e2cc5792606394a235212265584689715e2265a83dc8d294ae8898529ee5696e1c82bc930cb0972dc5591a0c8916528bb15628657a9a10e1de234ab15f24c2bc9f96e0de4aaba08732c32cb71762ee51caf1561162ee5ecb49793dc558af15f6353b2b4916bc2ec5a85291a27651cb318d2ac2ec484b5156ae8173634ef1f4af058d2116344c7b89509125c8d2dc57c2bc5bab61662bc25cb996e10e55a86a68294f70f72bc50c57d3b644286286579ee21c4aaea0de57d132b47b)))
(br 153
(br 123
(k 7 12 0x31e62cb5856aee35ebd9850558bb96eb6afe0bf4ec558b696e2eebdace25ea182d49f18e2844d831d6d29426c1365ad6d5fcab0a49711672d24a9470bf97b2555d3343344d89108f11226ca55b4b755403fafe5dc4d97e2ee26cc75b426d55286cd815a2d6c58c592a5b91631c1132dd6b2fc3bc5ac524912dccb17704599ad282dd7f28e5dd6d0b696e4697b2ad73)
(br 159
(k 7 13 0xb39962ac2ba48822d6b28eb989b0b3949244cb2dc13eb982ce2d466865962b583a44aad645ae65b9ae0b75cc9a9761674ec2dd730dcae63f432cef26ab59532fc0b167d6b31e2765fd6902c5715aca9947334b3ada17e12627c5dab650d9b)
(k 8 13 0x13b2fd5d1361364ec5b58f5c41b58d0ef1622dc2c56d0bf98f51d1318f56432d2f0ad2ba2a6b697eb48244aa97e50c2fc74adacd8a48d2ae213b2fc4d8c75742cc2acc7055ad65f8a38559224f854cc72956d0c713618414ccd15d28e28eb68de5b85592f0ab0b698e4d93e2cc2ba558c515326cbf66c1569785dccb07f17e55867c9f1ec2ac870cb18e97ad630a3bc334b31aea382856b10e25c4684b0f61d25b45dc7b184b75cc26c6584d84f93b3bcbf16d31435c2fd3b2cc55859d5d0bf99f5758f0b59227794715d25cb718f1475fc9786692f3bc5744ecef1535b4bf5a42fcad8cf89b5fc59b361ae17f2dc5fd9f15619f3345fd1327d6b0cb0c6ad65b8ab4bd7322dab)))
(br 174
(br 157
(k 8 15 0x6684b85dd6920caf0b489b18b57cb719a136598c695e45826c4f84a866abe16757cad1364596e7b84c84a87f22c2da9f83dc7b16626d5f2d42a6af9352841695b49e96a25c16d3dc9e96aaf93e1815b44fc1fc4389f2daaf966668c518f0458feaf859d5f4fcb719b0b55b4b495e6b85ed5f2da16a5b8b68b715ec683dcc0abe13d57cb689f07babe49b1e15f2d4b717b3165e55926c2dcafaee2da9a97612631a7785b4c09260d595324cac9162dab1b1aaf8ac98a0c79222d44a91631e5ac5b422cf757cb1b1a5b8b88b5b1a63c5c4b718b5a42dda52f62be7784898a16ab6b4615f24c5b44395922c0ea5a96e2f64c93605b9ee5a8af2d6bb86b56d4d4bf)
(br 163
(k 8 13 0xad34c59822c379a65581bcd30d32dc1a357cad22ccb19b1355ac1e4254aa95f22cb735c16e2c6af99633607b58c5b56b57c2ceb691a19b5b535065abe5b9ae5a832d6d10e0ad32c5b4bbad62aabd9662da0fe4fcb327c0fe57c6983098f4fccb1775ec458699ee558b684a93d2fe458b39795a42444aaaa2ce5e4af95a5b8448605a92aaaf8122c08feb688d2d4cd0d30d364c3dc3f4b69961966993566c3146996d58c2cebb96d2aab58b885987b19f1eeb6b36132698cdb8623ed2af65a4af)
(k 8 17 0x24d5f22c314af95615f1563789f32c17f3dd5f05a9eec796e2be050abe7b96e09f2b45583f96e6583f83dc8b2dcb697ec6857cb697e1265a8ab16e4d8b697b2de16ebf98e0930932ed5f55c5b434c55834c2fc934f49b26acd866ae604dad2d886c58b5c4ce867c24d3d1ee675a118b5c56d1ad1a13165a4b885c49b346d8a7a2d2ceb1e316c085b4c7b1666d852920e919a5b98f5cc2dc49aceaf8ee9c109f35c62cc798557c16e6b8cdb0a56da50dfb026856d1814d457ad69f8b18b51560bf1a64d8adae60d3684b98699732dccd54c2ec65869af658c32cd70ab0cd16e7b85bac634d8b05fcab08d62cf716d54c24cd30931b12dcac97f58c9b57d1f)))
(br 181
(br 69
(br 185
(k 7 13 0xbf95f021ccb57c1968993e2266983f84f9ee4d4d70b690e77a8e31e29aa396d2b6578254b896219a2c549056962c28604695492c4c2ada15627c35c952da1753f4c08c99815b4caa921fa392b6b0ad18614ab13e2dc614951931853f5491815b5b91814d53f05798f50cbf95f63427c10e659de0fe67c9f86686692a12ac69ee5b86597627e0cd1fc6753f244bf0cd31a50caf1653f52f)
(k 8 15 0xfd0af3bc226598ab17e156244b11b4614a19a609e869b3ae095a38250cad9de1eec28605a32b66144f4899a6a392a1a332ed7868d4734ca197f0d36157113f069a8e28e6b8b698d4ec51c6989f17617130a5697e9fb4e2fe2fc4fcad0d72ea9e867cd7634b50778bf9432b4a396e27c27621cad2ec44ca39a60b7334bf0bb17e6b9ee1492b46b835d3d19f5b54707053d51ca496d44ccb57c3f433aaf95a4d415a669a60cb17eaf8c54bc3347b8bc98526a27c579961814d4d751c35c2b4d350d9b0cd1a60ef0ef57d2f2a62be9d84896e34d8d0cd16ea38c69475b555))
(br 62
(k 8 12 0x17f316b883bd71063ae2a1b5e286558a38489de4a85586399f50c5c4c509d9662ac5dcaf3bc156a196d635550ab024cc750c7e8c54bc4bc31cc505598ea18a1ada5685b5350c0a6a6ba8ecd85d4b309515a5d85c4ba8f74bcb18b68b8aea4d54716d2ce5253f32c0b327ccd1a12d45d851cb30932ec1eca3962b69ae2c63dc24d750f72c65d52f31d5f050d7515e558ba93e09f10e6583bd211955c49a95e5d54706385295e2ecab1961762ac578cb5d52f07796d32c29257d2f2ec2ec9f3dc18a4f8b309789f5249a99625e27cbb4fd73)
(k 8 15 0x4fcab0fd4bc31c578559a6568658b393d2cd470fd14329ae08a185fd817059d1476140cb1a115a5db8a31d711136153d57c3564fc57a9a4d421c2bcab34c26a658438af34c8d16725e7e869b1ab98cf8d328eaa8a1846b1a15615a5b95f0b731aaa88d33428e5b8b895531a6155f1752e2a1a7a15f6142b5490bb0931564485591e122568a39962fcf715f18e32c32cb717eb18c29753029f8a395e2925c5550ab03f9567b89f96e1ee4f84895e27e44c8d1855d5735b4b5)))
(br 188
(k 8 12 0xb198e156bdaa60ad26d2f02444d98e9781bcab1eea9a8615e1562fc56aa6698b495302ed2f2a6a1b1a242634b7031d5350c2c4554569225b99a02fcf71914fdc116ea98a9a92b696a2e22862d4a495a34a524cd1495b53b02cc65865af6a69325b5470c527e16a2dc55a8609b4fcd30d71960912dccd05999a2c4d31bd2b4614ada9aa385cc245a53345ccc595a33a534c50bb50c33e6cd733167785b8a497e7ea5e2b631e34cb88b89ae32c5b94754ca4ada02957135ca3ada3142bc5fcb3966778b88b88368ad24d6d2fc2dacda9217f524b74ec8b)
(k 8 17 0x9796912f2a6c793b14a51c044ae62bcb1aaa51ccd12f27625c6bd474f425ea495a5b85a543066996196b68b982456d2c665866ab66ba8e0cb51cab1430ad27ac8855ae609b2b5654bc35c5b455d912b69a9490bb17f35d710ab97f5b4bf051d6d6b5694ec242524284d09362924895a163292c69752d23e85c54716e5cc2244898d2925699a09b2b5850d282358d69cf713f07b97632c8d19b19662dc155c32d932d21674fc67cc79671a53dd4328ed586b94722612e9dafe17f4d57505da925c416e4d8bf24c5c53b1a716ea3ac6b6858c90849b0ad089f93b63c3664d8ad1634ec26c972dc32d474f55f68c2b4c78c294a4f44f547056a7a27aa3b420b11222924499a2422bea495a1121c43a5490b29e96e4d5b1)))))))))))
(br 105
(br 170
(br 102
(br 106
(br 163
(k 8 15 0x3325745965cab2841975eca99364883d96b22425423c5ec952ac5ec274489564d8de0951665585994208754cbd9368b856c5757b2d63796e15d05ed5d2d63c91a2f64a8de2840b2509be5785cca116e2d644c4d9664581564d84792209b3846f164b985b87f03dc9b15ec78de21cb984d9732cc5a43695d5e47906f88f036b36438c88d889a3786f88f2349b22418f2d2ae8bdb322d6b884d90e44973284b509d12a06f16a3c8379224d837cb52245645dd5d15d22490846ae232a484b8ae62d256495284c3)
(k 8 16 0x2845acf30c791e1bcab16e31e2f233eb5b3645818f1acab1b6488af16606b31e558db284449bea18c68db0de618ac8b718636c56c5aad60db16ed885b8db186ae8618ab0a133cdf57d1b06f11b2845f86f9562365baa616e3cc3422255d0b55e4488de08f2245dc66c54caeade379361364a8a130c1664484d826d532ac9105dd4331e559426fa3e1762cc21c234bf2be4d82fd57284558284cf16633e43a8609a2241a166d5d2cc574c797e18f50caf15d2ac2451b1bc0b7aeeae91b2cc658508e31963ccab0cf0fe5d87997e14257ad6122156509b62dd17))
(br 116
(k 7 12 0x22d6b15b19754c2845d8b557d1b0811222545ac890af2d6b98bc9735ec2bd5b0448ea5b49b51c16f5aca728e2d42d44a95e2a62fa0deb5a865585dd430a751c654952dcf90b50b508f136254c351cf30458df14e558b795f2ee5b85a8df54c2bad59950a71bea9a8e10e3326f8812f216aae89530ce1)
(br 186
(br 112
(k 8 12 0x156af95317963cbb82acb49a254db11b531e5dd6b15337c47457c3e58f714d68a4afa5a84d8102a9956142619be1bf6acaf8dfaee0ab186dfaa617b6fd6934431e665535e51f19b059b366784db562fac5867ad61a218d55cb52f2bd8bd9ab57c21c65caf0af2dc63ca70a911228440859963254cf17b2d6bba8610231ab595954d170a9061aa6d8917199362b58c784d9be21c5ac3e4851bcb98cc9425a88e8549f2bc8644d8854999685ab09d11d2a5530bb90eb488534547)
(k 8 15 0xd08b52923ca6d5710c307cafa5a91d18f54d990be83c8ba5a99e28e65cbd98f5a43e416a67850986b49be1422ac08126cab12a1024e9e636c2d4e30408957340ea448812d4f945c254186628ea0f72540e4b50c30db1d41ea3bcc31b645c678b55f4c52041a414e3a98635a40912d881f22d423cc313a3a9023328eaf20204c55f40e51d0951a5ab04aa3a1564eaa609d3cc618b70c536c750538ab0db314755a4d104484930cbc86797d2d415e1366f8bcaf62f6779862d25b8ea35a0ce18636d6f1d451c408cf0812f66d9bea9832cbd8ea2d51d068b5a5f4644bd9e633c718d215e35c0ea224b537c1be17e7996a634448cb5ac3428eaf27c833cf90b53cc2de16e5a9e638d170f90c8b8aa98798ef475790224cf0cf51c7b0cf474a98f90cf2acdf174a9))
(br 66
(k 8 16 0x469a25e46f9f21f28b8a382dc32caf2342bc629561564a8204af1564da2e156458459121531f25b9a216e2542548106b11f28e23c3f95e1e44d91a3444496a7980e491037aba0b5ae66355d0da508f915d071aba508ab1f23c8ba22e2d4458559be15e2ac458b312a3d8599f2408174a70f92dc3e47b2242bc574b5848af6224a70b345c2cc559163482bcdf0ab05d2cc910bd8f728eae94222e57469053aba2d479234cf0ab12a1be4d82f25bcf950cab9470ab54ca704097605d54cab2841f2538344f925429c892dcdb0a39431470f963c9b37c2848b08f07b102508ab14726cb50449a25b837867ad623e2d663d432dc26c43a8e1990692558f0952baa38bb8d8aa68f9565382241ed6b156c78a1ab60de5ecac9731735ad472bce1)
(k 8 16 0x1be8e840a3e63426c37c8154cdb11a1a236c5dd6b16b28636cdf22e7c8af8a987536c47cb716f6845bd590a9b225ed4705edad3d4468408a9ab251cdf17b2fd7711d18d2356b14711714723437d5f73cbb87ba3ebe8448469d35dc2fad88d891ac897b56c1022740e66291a1d451cb59126f8f7654c30b594e2ee488a90c32841be30d772242346f06f1a230c9d08d1868f845cb31472bc51cb709b28e618a984d98622ebd98f47c55c2dd432a62b2a385bab62b629cc35dc7538433c6d857c558de66cbb84e88b54c54ca715b1a15bcbb97b51d5d14714319f51ca717b1c214729cf90b4af6bb8de19ec6850c8b3cd6b0509662a606f654cf11a5486d89d15d24436ca12ac122679f219e2ac0d4a9384df03d840aa64e85384e96e26c8916f0b7b42ca870aa633c54d692a42dc538ab0e12d23cca92341be678e1285171759d)))))
(br 142
(br 106
(k 8 14 0x1c4b53dc9e84e92a0ef30c0e2618922143dc2fc8508726c8b044ce3242e0890ae628e5acf72d4a106910a56424259822d912fcdf0679662fc6d0850bf3cc6446d2d41b4578bb1132d4e326416e4e8b989d51c51cb50b709b2d451ce318a15728e6194209b2d451ce31bd790b785a8a163d790ab2f22d54722c15328e71af24c82dce30e328e2dc6f04e9662d4509c236d170932a62ee2a6c796e19754cabb422f25dcbd8e11eea38db57451c798ef0bb16a2bce305993d1bce11771c22d479ae6b58f222e0ab564a3af615963c5655317b2b618564d5951d790bd95951d692de23631d6b0df05795938c77a422545f8f75dc2ac164b496a2641dea398616a4287baee47d7304794719628e4d96a31c6284d8b530c22c7b8ef2fc1ee6589517e5b851cdf09538caf1bc91)
(k 8 15 0x2dc798ba8ba8993cc9d09d24411a7996a08515f44c5ac5a48119b6e419e2a9732857507313610a578df132a396a7c84c81ccf32544685d4438bf3cc3e4df2d4a917508bb620d098e8b89e94e22eba8ba362619522d61c49105ba2e0a765451d5d284851a20b721428e2c6d8a2e5ac688538c31a145c6f8d154cbcaea14e2dc51cc33dc1be429756442fa5d42d630c71255b11529e93a1b11732f6a38e2136136a390a2f62f2356b5a861ab684cca2e18f47d690bc9732d6cca8e10e17b51d9908764c21cdcb1e31ec5aa6ba82a6429eec88ba9694f4b538437c564851592642743163895223e51cac85a9364c96b0713bcc305d13a16f54cbd9526d85f8b5899674618a398f36cf9067d5b15736c26d8f47c63d4309916b675593ccc5))
(br 122
(br 104
(k 7 13 0x9905d9323d84c88fb56132a398617e17e12cc31d430c439560f710e3d8c338423ed59b60c31b6d682fc87264272618db2f23a8d69c2a9810e19d2dd2117b2fc489321e642b7e28651d6b079a861e630d4710ad88af9b30c6986ac88fb1e9c91a1020d26d8798ea1530ea4e8a930c1d43cc31a645ab30dad2a64c82fcf30d896b30c5f9592648d0bf3e46d)
(br 181
(k 7 12 0x1426a8488c514e2dc2745ecc5112618c695f2ee4ca3619f66c1ccbd98aa18a905991670866c33c5d71463d5318f37268450d714f44f48d054bbac68cf861a2604e9862344cace8dafa5a859c8d2f65b4342ba8d8ae22e2b696a1b12d4336d88c52340f36c4b52757d0b5099234a91c11752a41b159cba93ac29c218a30c30a379662dc3ccaf04eace5b57735547)
(k 8 15 0x2dea99770bb867aa63845b8ba2867cb1e2eaa381025a8ba628ba95216a3849d0508509864e82e89d24422c99354be84e851cbe8a3aee1023698a1575f444c8d046abe4f4d508f0b995e121644b391a62a8e4e8e113d11a549860b386d1470c55f49d2045dc498b70c2b5aa3823c5f95f2757d26455c59ccd9732b6a397115b236bb91a6196ad8821d4708d08127a102264a391a5a8a115307127246899153081234a384697d264b52742ea4f4be96a234a930c50cbe8c309b51cab054c5d2744c84cafa6d8468850a391219b5b4812d4204629222fa4c85a9426782be46a8613a23e46aee10230c54aa619d54c4f4a917533abda8e7084c86784295e2ac8d112132234a10ad97b51c51d8f046b9a6c55f08d861af62acd8b82bb93d0bf332a993a15e236a9837a8e2ac91354df)))
(br 106
(br 78
(k 8 14 0xb715737c8b82365f8b337d5f19551c16b51cb73dc2d6799170cb0993a4284b551c7782854737caf1470c515e2cc6f0a117b3dc50ca39e614222274aee57c23651ce954cb505089357c2fcdb0b517ea98358599422d5470ab1263881acae9b61ee55947244df17b044a8655c88b1e1bc2f2bd8df51c2fcdb45c9b057d1b2d622cbf1ee06faae56d7708954c1163795957c1d44599351c9b089ad621c8b9771ee57c092358f712aa39422a62dea38a994747c0991229e9beaf9b6047936a39e62ae2bc56c285736acb581bcab07b2bd7b3bcc30af85cca1136a996a5acae859826d5d30a5a8bd9be16626c8b08b2554709b09b0a12554730c17530ca113d2bc2d69e9660954f4b70af16e28e59851cb32556745ce1)
(br 174
(br 54
(k 6 11 0x3145d8bf26c26c9918f11351cb3023cbb1124c83bcab254c3030d1115624c7914926444c7b8d89d2449672d447c1d24c8950798f21c4b551caf15f07309b225b10bba8eb48a38af5e491)
(k 8 14 0x31a5088905c49b6645793215f28e598b70e11365082845acbd92aa395e05789b615a12e23425c4a10f47916f30a22465caf96e6342c6708cbad6d08b1b325ecb492236261436248b1a6641c5712d410a2dc2be4396a508af8b52442d44895633212a22c59d172dc156285472d42eea396670822c7908511637cc50c9956087226c995766cb512a176488558a115f2d58d0888e255c2d49112a3782fc7906f90ab485d922449362e82bca102c9c25a84484c8b9942428384855ad9904d9121c422e5090a16aa9ad218627a20c51ccb21c4f45d1570e357ca3a26045953126c69be5f9221220bb9c65ac916845097148422217ea996b45c57cbb85796e8d8578c51851675dcc316e0bbb364d96a0af5acc99132cc2cc4d89095ebda8e1ee2bd1f1e48d))
(br 158
(k 8 12 0x890df22e22e6549b28417e4d9321be22e28e45d99264af0af34215eb888b1c213615e7985aca396612e51cb7385171e428e45c950afaae54ca394261832c990e314715e70a2e11b28e508ab37c2cea395f2c65a454cc2ade1952542848d5ecc324432a5acb8a8631e19b5d55f2d618f6655745ca98a99862a655d1b19730a136af9672d6332bd86657b1952d619626db1615c118f19b16f356b589b6146457b1bc2a64d8b586f2bd710c313637c8951cb5)
(k 8 13 0x1568b8df0b75e41564d8da2d657855844c43956478930aba2e3ccaf8cc8bab36a385f8e954c9b0795c430c5783c9360de136a38b5926448da5a85e49b191244c50a3b225642fc2cc57ad60a1332ac9be384851120bf26c3cc385172bc2aca99170ab5ac578b730c790a113617e2ac579be1472bc6f0ab1364586f9324886f82fcaf2640e25f84d8c33dc8996a2b25ac6d09948454cca84981ac5930c1862c96a19e578ab37c50d6b0899c68b922c6837c5f9220bf32248a2e18624ca9917167226c78b728e0f22fc7b9135acb55b48d))))
(br 98
(k 8 15 0xc309137c2bc37c9133c1e4f31f20a389959c2fca396a798ef0c337c2f2618748ee2ac888408a93cc7c86199e23417e798cf1d23e4b51b57d08d22613905d54ca936c778ab0ce91137c16a6f9112346d9862720db5e4a916a234f90a717e2ea5a85e4db186549e61b62e2b5863dab0b554d793a56d03d89b2a66d815e74a8e18e26cdb3e426c2ec990e92ac5a85f8e92bcf30911d21b15f43a8799323c8264f30993a4b503b9d2369860bea3e16a2bd473cc37c26cf31f25f82bcdf48416a61a2646aba2f65d40b29c8be8ce8afa72468c89396541c553204df0d20bf37c89a220f60f6139654889866f814ea99362e8538d26d82fc359861868f85faee12274932069222749560a76546195d036c61b56be861a221ad50cbb8c30bf1b68f96709b15e30d4765451c6b99515d0db1d22fd9526d532041ec6b9770b7956a98ba11e2fc9915323e18645c6b8bf59c8d3cc9d)
(k 6 11 0xb8a8e1535ac5c44c8b88ea5f54730c30cb715328e798b58ba99554ccd86c58f2bed6863c11ab597d55d9b05f51127246b162ce32226d6f2eaa9815288b225a57b45c54cbd874ad611a54c5f5856c454d7551ce1))))))
(br 175
(br 181
(br 161
(br 90
(k 7 12 0x16244431ecf8c731a38c588634b697d3d47191a6785f5671352fa2dadf93d2c45b4668b10dfada9a88d66ce1058b9a346568cc844dc1604335716349e87487499a37c7186e58133219966da13845c43a5352e56d3541aa17474ada2da44c8d0899565d41eabe96e4e8234b71aa10a354cf0850de558b1334f90d51be2dc362be9712ea7c85f4b127a33ec69753851d)
(k 8 13 0x498fd2c41f2314b30df2c45499e0df2c4ad0589be3167c95619a3d4b703d59b1fa5c86d99a1171be668d119926a7e96208d334674a6b027c8cc8b8b16332c68cc9326a9120870f92e4899b619e7787c9ae08d0931766a867b1a7a87a8fd36c474f907c9eabe9321de2e25a4f9345a70f50bb0992e4d508705c84a9664599e1665b99a7b86781dc6b962498a9172316598cf81adc333ecc956071b1655862ccf2c65985896e332604baa3a10e33c5c84a96619e559fa2e61c15a4284cf2c45ccb31722dcd50ab0cf962498c596e0d52dd632b48b0474931ae5886a8e32dc3f44e9721c65985a4b72b51705a4b133416211a439633357d0664b15f51d344e1))
(br 159
(br 173
(k 6 9 0x614659aa0cb614e121cc08c58b39ea33e708e906885896a8e9ae5b869cd516a2dc35c6a8b398b66c6151d384930e10e6316438384b91321fab48d167cdb)
(k 8 15 0x19f08d066962e09c236c0ab7044699a3145a9f20cf99a16a748f71dcd503dcab3e45b8db17507496a16adcb026a8dc9625c87c85ab0a3265882d4b16045d5a30669ee162df85a87c91a11a6ab821422d4684ceb462c4b962c3842ac6f9420b71f2c596a3d4704614e09423825a9aa35d8d0df0b136c7a8c68cd1853f4e11f23825b45cc66cdf614d50c699a35433e2e4d55b4b56e5670b111d33623a58b0a1ae38cc2ae60b519a2b46a962c0a92342162b881aad7ada0b758ccfb46c78156468e1334568b11a34742cc674a13545482646e4e167d6711d15d354b396ac681966a9721673545896a1b93543726ab362c4e10e1475850e1046b3a7c8718fd0cd32c6b86695a384b11ea0b733470a3a16e2c48e96a1b133a122c6aba614735710e15a41425b9962ba5a42ceaeb620b96c5712d4d562d3d))
(br 141
(k 8 14 0x14236c38cb515633c44c2ba898df28437c89b72226be8355132d466c8b8be8c53e45f4b51b933a2345a85ab1a6a82d58d0b5704be9c2cf87c8b91c21725a838d1707a96e7c8e12358b0898e119c1fa5c847a26cf86658b37c63986b38b891d2ba6745c4b5066962162708c76042cc3551319d38d7b1b3226234354cf6142c42c51d11d3857d0beb2e61a920679666f8b91a23166186f8ba8f53e42e4c30499866286f9aa3982c45b99a1d261830ccd2b43e462c5c9867a8e68b3986574d522416662d670df0cd3446ab3e17233cc31cd5d4e10cd2ea2267a8479c6186708e90c52c45d4f90b39d22ce718b309362c59c749626a96ab686198b0f930235430cb131e0cd30c704d51f2c59121be1be6198b69c1626f82c59f30ce106a85b9f218a678cf986b691d1675f4b519f31d5b)
(br 163
(br 182
(k 7 14 0x1c90dcace68d9f152be86fc7c8c367d71030ce915a0e130cfd5f42c4d56641eed2868cd5724705991b96bd850f91aa2260ed90ed79a72266a8355356accf82d4d593a2e4f97944d4c306d913186cd87b9676ac336d796767c19a548c51ab29a4e8e93e5b90cc9713344e8b39fa1266281663cb9a6a835dc51aa3a4b52c581)
(k 8 15 0xb719e16a3f9570ce94d1faba8618b16043f5851a30cf3821b6df96207f6ace1858b3e7c8bd835cceb46cf8cfb565ccc35f41f219f37dbf0f199f68cb987a8c53e4c31c137e5aafa3521f2ceaea33a186bd8b5615b959c0d767461b562cec0969059cc35f435cbe8b3986d5b321beba985011e6d8e92cef398617530c678db37c69c30cb71521865c8748892c40e937cc32ce7086f8b135c37ccb0cd1d2474b521c0fe5aa26c9833a58b2e33a6e5670909621fa386ceb32c096967d5b0a11523729087e85a51d3845a4d50c311a2c45bcc99aa5ab0a30a2c4b382b465967384588e968c3a46b86f0589f2d199a2ce362d18b11a33a4b55f42d43266acb165c32da3197162be86a8b5615711671710e096eb48d9b42d18e38b4b461625a59f16930d9d5ed3d))
(k 6 11 0x61861af6604be8b10568db3346a8b50c32c53d07b9862b4588c50f72d46aada2de36c162669c61665b4e10d51a3284d78d79661f22c4574d562d3d45c1165f8db5cd57)))))
(br 139
(br 113
(k 8 14 0x16e2b41664889e8c0a86589753851d04d96203db3662cbda7a27a498b138431635cb69624f4b7226316b396a0568fe15a37aca5ec6f83d83d8b19160de54c9b09b2acdf19f11b1bcac94721cb101bcb121c5683f9667099a33658c35ec98d608898f1accd226c582dd1b0cdb1ec58cdaa628ebdace0a167c899675241b11bc1bd8f16ec5837cc78d6bd85aace3425a464d850875c45ed7528459a7a0f62ac2e45990e2d41e42b4cd1621365a83349eb16558de07f2cc5d8c895a1915b4b892e88867c5a99129a2b4b14d42d4b750cd5)
(br 111
(k 8 15 0x6dac6336a98cba36169156c785a9a12d231ec8ade444322b79b65f426c558db6fc3144d8bf16a65c9362c18b3151b0668c30cd21c6da36cb8c58d617267c0d567cab5ec6b82ada330d470e98d762c9359c19a2b468c3466a8cd67425c4d84d9862add3284285af0ab0ab30d675ec1c22c4558589b630d6f0e12d4166b79aa05aaa64d8db1563f8a98c31962ac6db2e14249b169e836d6319b54c2a6cb99b46d49066c6dae23361562c4db5d45657711b5f41ac08b6456d16d1fc1fd6936c0d6558db5f58b6fc56426cc5b1e236be85883f9aa3145684d9566db2e1361428d88d9c22ac314db24d43)
(br 112
(k 8 16 0x17d19d0a13359f17d33a6d9590cd175196c28564b116ebd8db47c5658b0ad191354644b50ad0b48ad2a6589aa39a4e85996aba847c9b0439962224d8ad62c66c21c3fb165999a0b962c8f9b6b684984e8b51aa2b57519a33e31e2dd9705b8a12c45d4b524d1b0b1136334cf8ba90ecd825d590fd15a2d49306b334116588cd2dd8b0fd36d430e9b3a644d184d8fe1acd786bd7530a142bd8c2b2ea98b3087049afa5d426d8f6ac6da860be96a30c5b8b119643866c870d65985b8de16e26c569260b72d47e9ae3560d64992e1aa2d426ca10db2c422cb706b2b43424459b2cc7f62d3d03f91f1624b862d8f2dc46cc5966177574599420b321c47c5992e10e618b10ae92a5b9aa0b732c5084a8dcb0a5f4b90a13545993a12e36c3785998f2dc63c4e9aa5684e8508cb21c5987f33413c62c8db3e2362cc7f2d567)
(k 5 8 0x13a27a50830c6447f284cd0bf19a62863ca38a1afa136b698a27451c378c588b0952ecb7334f9))))
(br 174
(br 143
(k 7 11 0x15316e6682b4cd30c5a80f2568953342e63b8bf30c1b6619420c362c9b1672ca5c9aa7b816aa993616a5c828e3c9aa15a7e89c965314284204ab15323ccd09326a2c6a396a61809730dab2ecbd822c66986c596e0d526c302112595212b4c30c318526cc536ce9)
(br 141
(k 8 13 0x19e629b60df30c3e4cd0b498a142669b617d33410e7e94212a4e86695a70830cdf14716e7c96a0c30b75dcc291a1be5dc62cc303b95a5a8c728431cce9855a4d559c3143a4c30c32b43e4b506f8bb2ac1663788998b63ccf18651c5b8db33431637d6703c96659c59cdf334694e918f28e33464d6717e5a87496730c38c6fa262d26d9aab681aab68b563466c33c64cc334e50b023a6be8c6867b025f59716d30230dab0cd0cd3a4708d10ab1d25aae63561aa19a3551333c4d8c35ed49)
(k 8 14 0x63c3556d1b60669b6a486dadac686d8c9b36c284f59730aa9855835cb772c694508b936c222b38e166d730d519d2ac4982e4d516a5b8558b73e434ea99b61b669d690ac9a11591aa7086aa223e4ab0e166c354930b936d670a982ac8d6c4e11f20459724982d49326c24c6f0e116737c4c8c796a0e16c46f2ac22c5d96e6a83342849b354db4f58b06bcf71d24f46d8d596d5c58f2fa6141931acc31670c35a45a4d2b265f5a309b33e2ce61b3a0c359d855ed4706a83556d0f91aa2d58566c68cb751c678524d799d5ecb98b693d62c1eec2a8e6185b4d516519a34a3357b55c594c536d13)))
(br 111
(br 141
(k 8 17 0x898335132cc71b360936bc19eba98a35474b260c51d23846a92632e6d8be8cd1aa678e362c35463d530508a99622d4d524c09d24cc5b0228ecb8acb0a5d469d7d2ee0b11692058b64cc30cd11e67ab630a3a633d811a109319ebe8db64c23423c5999ecb8c0aa6067b02cf99356d490cb95609b2c43a45f4b13842c4c524c334db05aa3a3142cc23cab11221ccd33d430ad9aa2a659c8715633c21cdb04e94d18128e668468ce99a3144eab22b413acb97b326beab6618b38cf44c2d2ad9591675f41fcdb19ec58479530cfb32067665772ac172c589710e6da86df81525dd9166c44cbb8c32b42b58b056ad2ce82d4d56345dcc58931c228e6191a37216a3d93a1b651c7199a1c6be8c783d96951c2d45889d1c249849afa2ee62c2d2c5afa2d2a398611e67ab619a166678c78bb99f5f4ab0b119e4982e4f508f334db50c634c2981525b1)
(br 159
(k 8 13 0x9b2c4286cd98b0a99c22d454cb156c56c2b6cda8e62cd521c0b693d26cb517e6a850c9b0c596d26c38462916d196209b0a3936439aa14259ce156c93043a8619a3e43345a4e123a3e53d0cdace6a84789b1bf0cd3e46b50c5347e8f91aab6b16558c88c583591e55854c6a93619d1ac62d432b6668a18d52b662c7e92e588569671365f8b189b31451c668bf15b23cb90b10cd1724785c90e19a15b2fcd51522b462821d5b2e5cd28450c32ea196d58c06b6fcad17231425cb10f91aa3147eb62c584d8bf0ad3142b4a90cd9365c862db12c55b5a4db)
(br 137
(k 6 10 0x5f4a496d09eb16316cb83a8810b2ad2348b49aa2a41365bc770d54f426d692c4162668912e54336c0d22e4db0db66ccf)
(br 161
(k 8 17 0x28458870926cf83346299eb18d719709086a88d3848e96a3262d254c509aa589264d81024d90e08d734dfb3e33c70cc98cf0cf67d772ac26c0da31e7096a15326c64c26d7d384b124c284628669662b21fa409726787c8224b13f48e811e14235b2211e5a99e2fa33d653340932c45a5593f45a82b235b3263ccd0cd5942d47e8c695931ecfafa708358cfb3612633ecd8448e1565cd19b68cd52ad8b026a5c8b154c8709e8ad0772c49b09d17d0d619b5b49e97d26cb51812d25d4c9858afa59c9e95a2a4e119e49ab611e2c61652de65cb491e6681accd1aac595a2640ea5693606b2ac9d05599a50866866aa6548b489caa60b29262ca4d8d2136a98b49aa5698a097316568a10b69fa42858cad1424e8908569221225b4d517d2a43549e93a4d81945b5690ad4f41fc9d16f1dc62cc8aa64d85084087f26cab334b104d95a3546285a4c083a8ad6c49b08f2accd2e4db)
(br 173
(k 8 14 0xdb23c4986a8b109736c15a4799e1672c49367c0a1354b50e11aa5886280da62ad2142669622e4db0c51bc19a7c8a68cd3142d45086b18a0d6589aa0c52fa5c8d50c533431466834e2e98ab49626d8f64d818566cfd1b65c8508c09692ea5b4b935466c5f4a11b666859ccd2a41ec6043a56d66cb521c1112c4628b51ec498e135c1916c4b48ceb46cf85c85cb3e6fc2e4b499b6c46c5976046641fab48668a918a2b45a89e93accb4619969d975f43823f4ac9915f4b4981070afa2fa275911852d42d569302ccb2619a32e9e87e8708894f5930a1162678d69851353f4b90cf2d57506f0cc95a3f46689d16a33ed191e08f36c975ecc3)
(k 7 12 0xd18c29a316f6459b0e91a73224e42b45c91e2fa74b466d86459b65c3e40c368c58997284db4f418636630c58858b8e508b364467c64c5f59d2ac2accf0b11566d823c674668d526c559422b474986d184b84782b5a31bcab0ad19e30a644ce9c20ce96968cab30db30ab1b6156675a309730d9f59d7b))))))
(br 104
(br 209
(k 8 17 0x7c8779861262b60f724cbb15b51cc30a390e09547c8998655816751ca930cb709f9472340bb234b71322ad130beace4e8be92a5d45f9f217d047a3e618a19f24e8488a953429a54ad26d9ea17516e7c8559c25a8ad02ce5354325429a5ba8e2acf90b6b1623e5ecc595b2dc2ad430be99d59c32d6d2b6a39c22f644c11e3dab608f22c55a3e6182dc588a90f72b455a862cea383b83b9868f859459d475f42b6a3b222ca30d1f23c156408c5b3e30c569470b2b3eadad26d99a0be9490ad664b109d162c8856cb715b644ba85b91e28e438b99432accd3842d4e303351f2ea709863bd1d)
(br 216
(k 8 15 0xdb1863bc17d1ec1c2be81cd7d26428ebe8ea6186b438575132be9f24e87b8a39f223651cc30c6ace30cb7051c389863849d16abe91a0916340a936c5584696e15261ae6c8846b0a2ee50d690ad98636d7d534f515a1651627181125b9522ac4e8ef30c1431ae5b92a2745881fc47a86634ab3e411e2dc2dcab47c2dc5594714d11a5a59d0c363456d7d0be8c5a9a5ba36b3821cab0b12b62acb750ce10384588f56457318d16223e59cc30ab1627cafa0adaa630cb38b153428eb391f2862e669d5b5f57517d5c432256d1f2fa1565f456a86b2862c2dc85162a195b0c331e50c3d55b47d6936ccd0668a393a2d4f91de0b296a5884e8870b51224ab223161562dd431772ca15abe97556ccd3851d)
(k 8 17 0x13a6d8ef1471560da06f234a916d322234a393a618322a695233a23e4c9751f24eafa09116d4e45f54d23410e4690a5b83d82864eab20bab22234c597d1ad672ac2ac870ad92a2a4b738421423c2e45d8f62fa7c9532745d56936cf509c9751133e4ab1624445b96a2b408d2ac479c623654cbd87b10e2e64fc8d86b1472365dcb69662ce478a6b1647c21c47a8655843ab67084384086f06f23cab02ce4aafaba88d29a17550cadad22b64296e7c8336a391b59cb687097713a16e58ab613a56c8f1732b65682b4f747cc304eafa3321676ac588b95f45f4a95d41eabaad24446945959113a2c48509d1ee569b666864416ecca8616ead9c23bc2ac254b738d1d)))
(br 209
(br 97
(k 8 16 0x3265357d32232219123d3d2ce27ac29b60ccafa674b68b68db645ab5cc5bcb68d29636159b13d14d1fa2b44e4c9a7a315692e23526742849ca7a27a74afa2fab9850847a721ea0f51ee55bee272d4acec88ce8e96157b0ce87a94d1d2c88749c1342c98748749c2ccafa0d59d2278cf5cc062afac89ea0fd5f4e11d21b6b992e18a3a47a8e11591593526657d30ae7af606fd915357b2dacfab61915ecb6825c47af65b5130b7adac5aae0e91ee5b4bb3561ab3a42045b9ee0f722c3d89708b5bd9b09705c92e7086294d3a46acc70772fa7b9560ad19a3d56f06f3dc638cd97e6dae61160d58b92fc8b16e1bc479d20e92b245ade09e1ea315670fd22c2c4e125c34a459ee16d6ac5c96936c06f59c4792e3dcab62c1aa59c22c355592ce4a8569622de668356a695a6d9c20bab5664c9704f04f25dcf2de7a85f52108b0de0d55347b6ace956d1f)
(k 8 15 0x35430aad96d38410e5d8e92ce07b56cd716732cb719b2ac3629e85b8ab5b423ad8ad22dab3b169f8be84d96d0d49367b9aa3d415a4d84db1616d63c5d4be90ead9c20cd0e135c354ad22c24c7a9761ae1aee58438f51aed58f65b821d5b0be98b2da7091609311a2fa67cba98d1ec62d773d43dd9b17d3e4bb33c1bc2b47f17716f62c63d9f3842ca2dcbeb3e204f90d68f96ac67d652ee17d3e42b4cf62c3e4e7b367a956a18558e90d52dc22c2dc58d7b1ec1ccab3842c62c67a98e55ccf47c1c29e9730b99f210e6a8ab32c5bcb498566c64c33ec9b0a5cc6cd675ec5a459c749395b473c474935f45b59f56d47))
(br 137
(k 6 12 0xf50c511e8d8524cd2fa748e5ae606db025a4baa8e52451d6766c0ad3d4448b551c5b9350b39ea1eac9afa11e6d8569d2ad86b8448b52ae7a8e908b3dd8b)
(br 143
(k 8 15 0x1b62422421c27b8e91b6e087b8e92c6a9b165241852d4ce86844f1ee568cd0d56442dcfd19153412ae78e19721762ac458976ac67afac5ace15616e25c2e43b9ee66c1fa334e9204bb0cb9472ac5d4a3b2229abe8b705b9ee25c25c812edab012e6291612e55afa116176b396ec583c822c448ee668f518a6dae61b615a3164e8772c61b6a9b0a4d85f43f4569622de5ccc899b17333ad5877dab5f5750e099923ccd04789e2e4c8ace708cd9932de0f612a3b89b16717e4bb5633c33ab38ba8b9afa674c5b5a5c85f59319ec29ea05698b604ba985322d699d1fa5f43f4b93a55b0569fa31412a2b4fd0b91b45a86d94d2a4f502acf762c3d55b33569)
(k 8 13 0x1766d97d02fac8b56b39972ee2fa7482dd8164d5b1671533a58519f19a17e628e10b917d30a2fa2c9770b916ac685a8de7a85a8ad0932e4e159c0ad59d7d3a58b0db0b53a5491971916accd88d81b3645cf372b98d4afad58b9b36b3859d8130a69cb98c899719c2c46ad812e6382cc969067615931911c166c69cedafa61415a748c51ae6157373c70c1fa6b4e0b025d5ab18166c59c7488f64c3a57325c2d4b49930e9b2216974d855d41ae64d8519d1fab385691d13ae08cf6059f56d47)))))))))
(br 180
(br 163
(br 102
(br 173
(k 8 14 0x7c8ceb320de1a74fc57b1eae868d6d322322c997519715e47db10d75acb50708f308f33c1aacf86e5755b4872d421c2b4db19e1525b8b191333e58916bc81acb39792bc47821d811a52ea5b4cf2f611e2b57916e1ea5e4af67c69c224af1b132ac89792f6778332bcb3e2bd1f30c1526d84fd531f25b8439620ad67c8f9860892c4af3442f259cb91522bc2f24d8cbaa65882e413ca99624d8a90b12d666caf05c93616d33a4d9627c8f60a121c5799e142136ce8ad302644c98cb99b163326b3aea32e644b6b3e0b126c508ad5e46fc69d9f5ecc30b682eb0216319cb126c6185ed5d09b2c41624d88f31419423c6d30ca104d8ba32eba9520d523c23cc308126cad36cdf)
(br 181
(k 6 11 0x6ccd28a968d812fa32eb88cf8df166bd8d18d9adebc838c898b365c5f5a317b0cfb3accaf2332b8a620af44d73)
(br 189
(k 8 14 0x6fcc50dfa7ac988b8ca9a222ec88df16d3226199359c654689935cc63c2ce5ccdcb36654c898f5357911f17904288137cbc8d17859f0b38f347cb78de0df1c55bc36d1f33e2b8b388faba655c30d13cc891b323eb988f93d0f75e58f674314372ce8f359c6b4b3b4665c386b798f1b91dd71d9f5e46fd731670dfb32b68cfaf28f85f46f86fb5ad186f96345c5a8cfaf298b4e32e2da0f6cb96a1b559c8f9a2112c8973029dc7372cf8cc8e299d69c26cf908f344379731fc26cf708f2e661af231e13126cdf0cc94238e4daf28b8508cf8dcb7e6456765575)
(k 8 15 0x65cb39a30b696736c4c4bc8d3ace63c366b38b3b2e47cc79960cb5d421c9f8db31ed3adab1bb61a223e4fc4fcc799631e5abb630d730689ea1ae4c43bd671ea322c7aa632a5b447cd1079a3e63d1711f30d6316f177067986b783d4c32bc30d1f2ac0bb8fe70956156578ef34447cdb5cdab05595e1ee6798f19f36c6cc3d56d0cb3e46dade1ad65c32aba8be96210e658d5186b3861a7a2ea6e4e39a75b4196355b10c9b72458e396d69c196b38d98e38d55b5995d5791673225b438e4daf22f2d18b3b1e6dac623e2dacb83dd794c438c21ccb15630d6754c116b791f0a765427eda93123e5b4b50a933236c58c6b8b7b66458459f2bc82ace11b630cd15cd9b))))
(br 126
(br 106
(k 7 11 0x1752e4628a105b8df284db054c9b1426f9620df2e458863c9506fb46b886fb0a1beae9429e862ada186b985087055b16d37cb10bd942baaf222e163214df0779726585c98a12a5b86f95e5dc6148b85583692e6f86f95e588574bb9420b768c2bd772545dcb930d67)
(k 8 14 0xb39de12a8f82c4438da6f9860a10cb59c4596b2c51705d08f1e429c8712a262bb84aa3e1be116428950a738cb133cb90df14e0a11d4778ba92a0f22555930c186ba967116097097142bd96b06d0ea6055b30cdf2c41cc618102ad96f30c9b08506915b30c30d672841021b49b04d92e1fc39942589be2da539b66282ac499b62b609721d672ea4f4b90439172e4af0812ba5b89e94e0de22c27a8b97211a5392a16723e4686796f2546141b56703699f26cb79b64f4ad30c1bead8615950618dabc86d9beb39751854f437c2346197759c2353d574a115b0beab6ce86dae65b49e88fb6236237d670b38c311656af211f12aad86f8c792ab396d2f2f4842846b3a5b430c95142cc88f8cf8ceace5648d08d2b6fa84a8df5f45f5792d62ce2ce4284c48731e4a8a1655852c4e1))
(br 106
(br 66
(k 7 13 0x9eb262da0f32bc67ace8b85a93d2e656db111765459c59c8996a16ab6aba17b30a9ead616a2ba16a36adabc8658b715e1125a88f16613d2cc9518a378ae8aeab615d2e458af216e8982cccbad65753d13d27e5bcb50b92f2172ae8ba96ab69162ce0ad96d2bab39722d4870af19716a2bd7b2c6126ad96b4f409b5b4b39726d82e4628b35b4a693d2c4df)
(br 60
(k 8 15 0x17b2cd3d17759c15ab39135e457464cb38a11b12cc1421c259b0ab59750af3cd3d1855e41363695a2f25d45e43dda369d6d2d45ccc28c28f90f5704cb8d19975c53d0ceada1b4a68ad089a3ac2af20d8b0a5c4b5a7a0599c2d3ada5a84d8adb3e44c79aba4585c93f068ca11669e97906f59c59c9e962708db0af3cd170bc95a26c0ab3d42b4db68c4f43e55b26c27a1795ed6767cf323c2ee5ecad9ea15b314f32bc1c44595b0de2b42b4f32ee678b685ecab59c2ce55ae65ac2bd5b3bcc3)
(k 8 13 0x16722608d2e45e4b70de0de568569e61b64d81b5792c48b0ad0ae8ad2e567062ace5883024d9722c53d0db036962b3858af215a62ada6f8c997905c9be33c2f6568de2bc2bcf359d1707b855af615a4a86b59c2ce6f9b644c5bcb597b4f40da234df17b2b43e4798569becf8ef15ead82bcad1deb986446d5e4c30d89932d61c6384449669e85ac5ac911669eb0a5cc3dcbb8f33ca0e11bc7982c9725d53d59c5757905689b16644da70b39beba8388915e56d08995a1c237c37c9b1715ad3d2ee5085c4a12f26143696d2c4b5)))
(br 122
(k 8 14 0xb59662dc614a72f214d1b4c30578439be36861a7a1864f48d2a42a44a95a23e23cba81b69e90a0da6c4488a9234df08f11f37c0f26186f916b395a0f91869e94e1f203d8da6d8a92b4beaf211a4f43e4ce90a2b56b2e419e0590da0ab2354d06d2b47930c6face2de33c1b48d2d615255a2614d2d65e5133e45e4136a987b37c5382b4a68da619b66282556717d1261e62444a9561425b8e10df9b159cb891a56821c89a720bae29752fa3e56d05c5b12353d2d459c7b97538a19112246821c5b95923485674336bb8b1ada336356c88db5cc21436af22ce15e4a8db5ed4d14d5f4d1)
(k 8 13 0x1863626e461a72372ba89c9620852e4578f90579de5884d88f0be97529a369de2b229ab391a618458a71866d823424cb1ada2b65b57d2c456d590a69565742d45586195d2bd7b15d1a21632bcc356d670b916f29cdb3cc12256c614b3859c6d5f4c3054986a68498ad86d30c66cbda9a5d56d17d29a0dab695b33cb10ba84da9a3683d8ae972429b66f98a0b79626181b49116b167322618b795d17929d7b1e4f304d9866f913019cdf16229c9b22606d23cc336c444678b71e615e19f58ce11ee37cc32d4ad0c31752d46c46c57517b36c30a2c65eca92b4162674955ad3d0ad1a35acba96a16a36d791751912d5733842145a8bda3e6285d4b50569755e44fc5aad65743462c59f23e619c21b63bcc556d1d)))))
(br 159
(br 139
(k 7 12 0x16e668ba9c22ea6a8708df5658b0e132ecd8cb8d08db34ec58cb8335435d465d8b30a0db3357923ecdac63625b58f063c6db625358b5bc14e7e83ccbc97635e7199a11d1f2c58c5b36316d786ab02316d1a7a0e166d850cf9992ea604cd4c56b)
(br 121
(k 8 14 0x18a2d6578668d8866b82ad858ccd95b335430ada3a16316ea998f3357919b15b63d5d02f215ac0b828eab657432ab9855af219610e5dab666ad60ad9a37046bad6336a1a7a2a62a6adada366b396a2c65cc2e2c098f18f54ccdaba2de58c2d56765433eb386dae663c35d5319b58d7906a99d1793023dcb799a0b7604ad50c2b4d198f4f44f5850b71ee35c10e17cab2ed735ac8b04a8b391a7a85b4f50c89ea1eac7a9a548b696a2b432a2b467d9d5cc15aceab633a5356d0a1967654b6aea1bf336b982acceb36b3856ab62a663d6d644594ad856b4e2cab58b996354c5ac2b4b19b6cd85356d63d79334d1)
(br 109
(br 104
(k 6 9 0x14d3d42e454c1f2a692a5b88f9912ac21465d1f29a58c2148fb365682b4cfa8615ab98b9a3eb28458a72c4cd)
(br 111
(k 7 11 0xa10bf0ae90a244a13540c792e368d52c4ad15215d11b3d48508531e568569525c88e856d8f0a91bf50c2b4aeab6cd854ac64d826c8523a2ba3697215a366a68b7aca474913141122043495a21433656a3e23e508c599718f33650d6f062b362c456ab6058a62d398f18f56d6326c50c63c2ba9896766d8b2d6558cd82ad8b10e2dac799754c63cca97958c50d6b29ccd)
(k 8 15 0xc50e12b43366558b366043b3eb294d0c5a3ec79b35cc16d2625744290e1975e49b1bb34e674a68bcaea63d8b334334f509b1ea62aa63360f969c332d39752a666af263d630b299a2c42ea2c4cd50c98870b0a14333458af25cd6b29c58cc591d18a2c67e8b186694d1853f59f026d5b3e42b59929ad38b1aa61bf0cd1fa65d9b54c3765d55369d8b5e41971a75b58b2b6316b985887e9b129ae096d67d7963c2e456cb985590a668fd05cae66a8b295b262628988a1b3e2f2b188e87b9aac595a0e63f470839963334b15ac15347c15a7090a668214cd1367e82f24d972284d511f19b26cc55748b)))
(k 8 15 0xba9c21993847c816a58b3e6a83324299b3462c4e133543043b1e162475851a30aeb76c29aa07eaba6a86a9624758b1f29e815d4f47b96a286459aa0cd2b4f50b513d59431eb29792b658ccd0952ba6a8d19852b68e9c20a750c2866692a19a7a8668cf9ea9e8d511d19a5a9f25b86f8538ba90a2b62ea4299a1592e4444b526c1faac962708ba8c79627c819a6f95d26c37cb115b16d2c4bf04daba5a9aa02b44a962458a71a214238c5896a70856850856916588ae96a6a862d6d2b67c9261bf0d51c237e8899a222ba86fd435642f22625b5bf334f762c66c3355918b5d47bad6336b78668d8b661be8895965c19a708bc9aa14d3351f63cab07baf22fcb588316b316b188f9ae2ba2b68e8708f5334b50cd16b3d46f0b6ac653858ce114d3d4d12dd53))))
(br 161
(br 183
(k 7 15 0xcd29a5384399f3442e25a8a70beaf219f5f4b896adf82f2cfafa59415abe82ac5b88f67c43843afa35c5358b335bf344f30bb16a29c5eccf07998b334b70c59c3334ab5dc5ec19ac895665435c3225dc6b99a3dda15e419a4d9b61b66faa60cf9e6f08c09951955dccb8d754c27a468cf8f7a7a44cab0669566a837c798e12ac1be5599a588c59770459c537ee0b3e33e7c91333c33e0d767d4d3347b85aa7a5b87bc8b10e6db465c56b)
(br 143
(k 7 11 0x2c6344bb867cdb37c11a688689b6152345793d433c558ac824c6d0dfab24a97d2c4e13f43842faba9e63dcb50d12fa2f62f22f66f99e1a2332bc9e6cd8ac8f1ac62c6cda2e2ca2e656dbf2dc36c5eccda2e0cf5646daa62dd9703458b0b29a2cf9b62f68b8a986db3e678ad8bdaca54cb98c59651655ecbeaf279b4e1be67c2c5170cdaea678558cf8af18b565170812d4f301dcf32ecb75dccd)
(br 179
(k 7 15 0xcd963058afacf8ca87aaf20cdb3e19b2f66ac8f0af33dbf5f4f30b70f71bf1761e6caaf62accf5dc5e5532d41762accd1b607eaf62b458ccd384af19f15e6aa2e1563d48b811a1522accd17d2b4f367ca991e68819a799a2778cf8678b137e6d8588db21c5646d95619b16236ccd0cd99a568b50db355170be8ba99a1ea335592ac49aee1ae36c64d7754cdf)
(k 8 12 0xd785d8e11aa0bb334594cd8d53856b03d9fa1c26a81dc4d87f3ccac99abdb3e0b33f45687199a15a6a9630fd36c3346a8589790b119ab19c21fa6db3e6782a6369622b2336cf9722d42c422ccf09b36c67cab3342b40f97056b67cd51930cd8db26c36c668b12b2cfaf6df811611255ad624d9f6bcdf024d9f0cd2dc2545a95670874ccd37e37e5a8a73cc0e13f4a70c52b42c4d51ea1562c6ba83594e668be866cad17d5acf70c59e65ac66c7356b5d4be99a5b4b533c33c798cd1aa778335170f924c564d52d60cdb3e5f4b10e18de2d644aea1fa37e708d50cd64c66d9f564ab01acb15ac3547a83598aac8f70ab334cf37d77))))
(br 169
(br 143
(k 8 16 0x16ac88558cbb1616ebd9ee0bd94e3166f8c32b4db16f05a9866f8ce97556415d62c2b4c337ca69b6628bb8bdb1634e31615ad3868b1ee0bce2ba5e4bdade2c663d6d0d129a29c19e568a75e42d48b8c59a229c618bbaded0836ca719ec79591bf0d396334453b165b9c22f62b6508ab17b2c6c58458c5956c78ceab21a764cb79970bcb1e2de619363325d58b36cdf0ab1c218b2acc32b211e2ad8f2f615618f62c8b2dc08b2dd8b1622ac31665cad112254c314e284db3dccd0cd0c309b2b465cbdb166d8b50619b6708ad98b33c6742a54d344332ce8a919d334664714a92eab686d8a915a34466a9abc9ea1620c595b2c4df04095937ccd30c0ea4d8564b12e430a588b72845685689b1862dc5099a34245c684ac98f65495384fd)
(k 6 11 0x33c32e33c354588ad56c24c6d98a6f836cf53442da5f8b12d58f0bb9a230c10ead9971ae5dcdf59c33c6f8d68c8adacb837d911ae4c56f022ce133c334c59be0df32d6f59d17))
(k 8 13 0x3547c96a3441627186f05898a1625a8ad37ccf63c5e45d8708c32dc136c785f4ac99a6197b0951752b22f662d673f45a814ec591619f5d49b334e145c3c6c58df17b1bec78cf8162459c27e8ac87b31417967c724df22ccd66c59417e335b166cbc9ea2ce16a5daee678cd8c5bae0cf32a19a8b95966c5b8cdbaecf86c58b19b316b39852f622eb6b1e3220cd5e5a32f61965ed672e6bb9e615e37ccf837cc333e6d96f036cad0d28ccaf26d99a2d4e10d11862f2679ea2b218a2a4594ad0459620c36659b17b594cd36cdf69c3345a82ca2b4cd34433459cbd96abe866965575a706682357d2bcacb4e2fab799f30c2fa618cf8e095a25cd117d2d5bf3cc2d46f8930cd1a257431466867d9b2b433e2b49b2c4df36c3847a96e09b16f0b767cbf0b159c6c419f7051d2b4cd2d41ec23c8d1622dc35c93344344973cd8f56d1f)))))
(br 190
(br 161
(br 139
(k 8 16 0x1162543782b49514d235773341525688d05acb30b5966b192a2845388b334e10cfaae5ac63cbb96b2ae4a838495102234cd18f0e12ee66ace19a264f92d46283162858f0ad19ab19c2314db33c26c25446967314334b915a16b21c2ceb19652545ec3823dace9e85cab20329a22cc7b040aee5083590e23433c9506b2c64d8a7334e12bc336336458bd83d8cd2aecdaea13a6d8bd8cd564e10a90d715e62862972172314ad11a18abb89096a2ca31eb195703f956bb88d334f347c1166685788b33c1366688d2ce11667b362644986284599ab581b4cf04d8d2594c509915a5c9b633633c384930935acb505dd672b2508d105088b334ad0ad1fa5c8b52ac2d41665485993a26ccd3e4df)
(br 121
(br 104
(k 7 12 0x1770b963c1cca94749503d9720992e51d1562ec1fc7796f2c49d121095099484f52341fc4791f2d41626b8f53141622a42e4db0734851d2b415a2742dc9511a2a56f08d0fe12a0ee5688d2dc564ab47c778194b713a0924088d0872de5582346b2a4594ad23ccd)
(k 8 14 0x2c60c51f2b18d72058f0c788756c69d635bc1f2b196f67c47c56ccf5dc23c07b2e4cf1ae33e47902b38c786799f59c8e83faee5bc19a3158f1630e6b7847936ad83887919f2eec088fb3259d652b41c24e855d1d2de54836ca92b40cf66d571bd23a316abb1e37e6449e8e919b2b55b0ba8e9314a48ad5dc67c274c50b92b5672d420423c679522342049511d2ee5699aca87087c8ad0f2668534cd15a5485691d1f25c8668668792b4b111d29c15a4086651d1625dc7908b27436c3e455d1d162459526288e83c9ea23a1727a93a4c84c8c79572ee90862b223dc314e902e4f5275670e93346c4336bb8f65944851d2b4b55e42646785386d9521162a4ad07ab024c8c093a18a2a44e9621ae66ade0ad19a4f435cb1056b46c0ade2ded783e4604d4acab7b3e1565796a0c511e0d73149908d19b23c2557719959423cf91ae5ab3e3bc2ecaf59d6b))
(br 109
(k 8 14 0x8702991e4d9be1bf17233cdf32acf831445b3e3b658c2c59f37c2b4669a2b386557b17b5940595bf26d9f37c68aae0df55d8b18b65d1f16f22633cc58594cf0ad3f4157334f90ab9c28e8de9fa5359529c18a4d8b906299e7a9321c21951f2668b923c7a91f3441b427422c4d9fa588204b295a19e5088e95206519e408a114e5899a1162a455d950cd2c4b298a1624747a96513a5c9bec78cd88eac614d3e56f16308b67c664c9867b3ec782658b47c26c3351308b58d6f16f31e53af20b2ac667c63c8723c11e27454ac644c43ade0b712d1f345a706fa261a71a72cad1a261a1474b297158d6f0df0cd1ea314cf0f519a43868d651a75ec69d4918d58d6f67c67c4396f65d6b)
(br 103
(br 181
(k 7 12 0x1f218d3354d2ca1f244d8104f4b538429c1a4df33467cfd0df314b10fd0b515a7b8c50e18df67ccd0a695b3343365a9ea9083847ab4662c67cbdb3a635755dc67c37d6f65c08d384af05795a15abb9733d42c48b02bcbb95a7a8fd18a4c8bb8899775ecdf0254fd2c4334e11791ee3e4b50508ad19b2042b48d1f25a9ea1b12d47c8fd2642d42a58d37c3d4c567d67)
(k 8 14 0x1ea33e6686697915e2ca2f6b195b1262c6b38b39567083d840aca5e47c9ea5a82346c4bcaca3e4f52645eca708f15e18b5941b5592ce55857ab611a56d1b1166f8558628a75e42c6ca85697556cc591b0932ec334ab07b1a35ed672d421c5641ad8b2ac498358810fe0fe55831a35956468835ec24d5b37d77070b1e1eebb95b0f52c6b3858ccf8b53341ee7095a05d1425a9ea315790508439670888f6b195b384b565416734611ad896a7a85a98a4c86684a855c8b0e25a8ad384a70c508d3341420da4799a558b395256c31458ccd0b121c8b37d9b))
(k 7 13 0xb788daf20ad1d2ad8cd6542d42bcb7af210221c2c466959234df2ac10e0ee2745bc8733437c8d2ac1ea5585596a499a27085a8d14440b92da6f829a66b82b786f83f99ab39567c80b52bcb78ef444bb9561d21163a4ba93d1ea5b822c688b796a5bb3e16a0de669be7c827a5a8cd59c6fc0a770cdf5dc664689792ee2ceb9b3e5585482c48309d35c5d44b27a58cb508313d58ca709d23a2b4668b11b94f4cf9161497bc5dc6f2ad6f3856b)))))
(br 163
(br 173
(br 111
(k 8 18 0x1624d93d1630668c526c7b0cd2c4b90204a69526d8e91621525c83a4589593142745ed812e4fd0873d43a4548479725682b4b69d25a840858b32668588588d6942668674cd6642e52115219a5a91a1b11b4d18f51522344e8cd0cd2b53d30c0872e410e4d84397258b361fa16a5c8935dc9e81facd90e3348d0ad05093a2e422cad3f4548ba96a1620d6b391a0a1234cd0569526153d30ce106d9752e4b385c85c9526682e4cd152468b39b12ea3a4b53e41ea3f4b903495a07b0da1fc45b4e5099a0cd2845c9520568d6498588508d6578b386b23c3d45c90e5a828466c6191e234cd16336c1fcb1314cf)
(br 119
(k 7 14 0x1a233c0bcab259cfd0fd10e4e9722ce344ad08d09d2e45d4a11672b4f515d346046b22346d394234e479992f6ce839e23c8d284548ad08b0a123c6708d2bd6719334ebc99a29a16222c73c8f15eb38a683b95a0d6578a691e668254fd13a34ea6ab20d5b623c8cd12a2c5753141fa508478672b4588af3a4c3)
(k 8 14 0x274991ec19a688b53844f426a478d634459c614bc942344f506b095384ad03c91a6285a93d3a4c309907b2d41ecd107b30cb70705676acbd8c9936798e79571f223a5782dccd1773a42d46c4b905a972578cd3e459ce10b934e6daba1f266c57af21c2172578798ad2d4d163c3147a8668c55742f25891610e11acd91d1621eabb8ba9f215e718bb8cd10e2bcf32d40e12ced882d4709421eab3b465e5cf0b918a23cf330ccf026c5793216a3448d3cc5dc708468e11d25a92619a3441a24988b384b11672dc15e708f533c26cdb02c49b15e628589592ce708d19990ad142b389aaea7e8332578cc91e708b733413aac856a4234e1a26fdab1a3285670b395e669ea09d23cab9b614215a15a50b2a31411e7e97208f1b4b5195334e930d1f)))
(br 179
(br 90
(k 7 11 0x30cdf8655cf5dc15e798b116eb1b5623e6c4559392eacd86f4e2b463cc6bc6fdab0ab1c170d770b12eecf8f32bc2ee234ad1df70467d9733c2ee2c4715a367cdf5ac142588e0aee1868f8384619be3526c59f68c32ecf9770e119f3e48f0e095edf8cf8fe19767cdf5ad1b0df8d49db38a68d9f5ac2b4714749426fda70bbb7e9c870d991ad37e3e5a927a3365dd915d57b)
(br 126
(k 7 13 0x15e15e55af61be2e6bbad617221d9b33c2b48b8df11630ab58658b595e2ee558ad2341b437cb5b0a254b13841be66822ccd2c4db06b0f38e146c32a478cf67cb7b4636c1d223e7096b2ded18db1ded58c086a5a332acf84e94d1ea5785684699a142628508c52c41ecb937c37c478f533c1ac558df91e68cef5ec1422997708d8a6589a31a35ad9b19f34e68c1bed19b6346cdac60d5a723567095619e3bd6b1b61de6fd7b5ccc3)
(br 122
(k 7 14 0x46ccd93202b4628b96c57317368cab0b191e6d80a13345691e255a346cc302b4c3156d18b19b666cdf09511a48422c4789519b2ac4699a2361bf10e66dc11de235b111b08d1f2d5b3a37eba93a6886bc779bf6ac30c37da36043cc2a5a332ecf83bdab19e70ccfaeeb58578668a115a2745489937c5d40d6dcad65cc25c1e42b4cd19f4848f19e11e77b46618548ef0a92ea5ddbf3457b)
(k 8 14 0x498899321e63bc359862ac44c619b64e81562c65e4af30c30c993a42e4db1ab0d4ababd96b3cc2bcb9861af6778f21ae37c3e4af0ef1be6782e97254867c2addb68c08730d730c35ddab08b186b18cf9731736ac6ad9b1ab19eb58cd96b37d970c33bc22e8d88d8ad30c689ab1e138a1a2e487cb720e367dc30e915a2a5810e96656b14d58d6d05686fd4d2ac8f1de33c15667868c8f36c234568a130cdf0cd9be186dfb2a34e1bd6b0b70cb2bc37cc345c2b55d0af18627430cb791f15e4a8ef19d234d15eccd))))
(br 158
(k 6 11 0x17b19a1c15ac6fc618cab2ebd99355c3844c8b58cd29c162678c28cdb46708d69e65a8669ad23a1ea7c9be1b10d8b5e68c8f1a366c9b1a336cbd8dc8d18e97056b30d63)
(k 8 15 0xe92d43e43a59b0e95ac6798a02bd63274f919e13a619ea33430c32d8f04d59b30d6f19e14e33cdb0cf5ad73030d1333ed187b913062b5ecf835d9f68d6b015a7bb5e1ae6659f19965d6b226ab8cb8cfb460e968c629862d57b067b46392b5ae62f22727c8d18db6b41ae3e59f5ac44c136628ad36c33ccd1c23465acb10df3a4bcb3634e5acd7869da326cb9986b1ada0cdb82694908d59d2b18b1ab20708cb3f47a8cd99ab1af219b58c55ccd1d236d6d04e4c51eaac9772da30ab1af60e1156cd97b1b6b9a3e2e618a5cd6f089a6a1f267d6d2e66156b1a32e66457b0644d3bc2d18c981fa67b4ed1b321b62da66a2e199346d39752d4346ccad607e99eccaf20c515a6d87994d3345ed752a41ad3224e86db4a6288d07486d1eae095a1b66b4ba9fa0c33847c88d35a668644ba9863e46599b2d5b158d31))))
(br 143
(br 171
(k 8 18 0xdfab62e60ad3d567167385b10254fd22c1be6696aca83826181edb303b986cfae61a2c5b622b60668eedf98662cdf090b1615a6189b0c325462856c3165ccad95a709860618ad3855b26c9d654db15b1793d433658c9b07b5cc8d8bc95d32a1b13d4a762cc30c5832a9ab76ad9867080e956cfd2361fac58ad96a2b63a4c530c935dc2d42c4cd09d4745cc344b985cace33d9b6c4336b98b3b1656c0cd16a2744b87b5ccb3b3656c4d4b3b16ca98632a5ccc597b5dc3166957357419656d7717719a5758b5e419e36c15cc33963365d97b5ccbc99309b19b30cbdab6df9e616766c384384b90f317e618668e1234334709be07099a3148b33d8b0b39e63857b08eb1630c186c5b260cd1c2c58c318b26d9b36d17)
(br 173
(k 8 15 0xe136c15e16a37d6333c5d4b196f0cf6acc316f0b69c16acbdb7e097186df95d62cf359c09d31466aba316162475950af2e42dc4c9ae1724d862cad234b5047b160e65b8933442de4e86689b18a62dab19d0cd3a5a52da04f26c5f8af16ee79861622ba1a222cb91b16542e4df62c0ee2e4df2ba4d81166f84d8a123ccd03b83b9be6695a0f237cf50f50a90da3264e9be5bcc530cdb0c99ab39e3ccc30cd9bec58314f32bccf69c3d41365c9be1322e46684789734458c6b89b32a5a9e619a36c23cb51be7088e8db1ae5b8b184996337ccf63c07b2d4499c22ea68c705b10588fe0fe5b88d1266886c4b55e42d446aba34e704d89327985f8c515e2ea1ea2844c95e3b8ba8708fd2bc1422c64a95e74b2a0e93225d595035b4e6ec8d08d17eb79630b19365c9be618708d896a18a334df0628992bc5a8668b537cf533d77)
(k 8 15 0x708459790cfb627a8382d89ea5e56766c3343342c56766cdf33c33c468cd962316618695d70c31676546c4c6b463ae6c5796cc6ccbd99ecf8659ab336b78c596730a18b6bc5bcc52cad18b391d654aeb1e798316628cdace2d4c308b08130c5348d334254ac9750fd0c591626cad1675d4cd3842544d88d23a19a688b916a3220c32fd852de29ab681ecaf59cc53cd171b13821956646c5c10c31e6d5af218645c30c8bb56c287a8e90b935607ab624cb82272468bcb4a7981d92619a30cb105ccf372c5ccc30b397330dab2dcbb06284699a798df1c2658655755ec59c2d4bb33d77)))
(k 8 14 0x3862dc15d16a344b72bc33cc31de11a35c678628cd7bcdf5dc6acbd87087096a05088f1eccd37ccf63c2fc2d66685ace12d4cf08f17e316b5986186bb85b4b51a2c78524e09795bc334df0ad18a5f85746f9792ca628ada3a16537ccd63c2b421cbf14e37e478335491973266bdc12f6b786b96a61a263cc3343342e5bb5e45a913079ada18626c899b662815a345c133462866af2ce85ec33c3766d98acd86296ab6b2219e0f3334166b79c219a67ad616a3859352433c19a30cf319e5f870467b366d87ca26c582a436c67b162cc5099a0b51f21be619422b421cb33853d0b29b6186709bf0cd3e431661b1a31a31a31a7099a19e61b3605d99a314bf3cd6745d57))))
(br 163
(br 104
(k 7 13 0x88ab26b46742157933438a668c535ab68ac8cd0c56554d0899592751d0b10d73cc3cc3ccb70ef30c6d8b385796f6745351f3845356d33436c334c31b106d9bf6ad4d6b4bb8d6aa67a830cef19d13f1112a54d1661de6296d334ad09109d122708db1de8eb22042b227a8564f50798c33d59153436216eac9ea0b73d5916743d56d15a15248489a3a14d4fc5656f14d3bc64442a3e6691a1e638419a79b5a1c25588d0f35b43cc7095a474b5)
(br 97
(k 8 15 0xf51aa3144c4ad08914ebd8d199132a12a29a5b4ad0e921c62b361c23a4a714d5ecab16f0bda9a0e95ec775e4534668e10b7acebdb2a1132da558c8879b2a1853b26a59533a33a535916fd676ac614b38167274b68d6c2b7e64d6b0704c2b2a359790cd3a55b2bc2debc9a305b54d2ac1ea534ab59dab0b69560f72da55ade59d9b1671ee66c8b0c2aea44cb3ad6191674bc9a356ccf0e9181326b381b13d437ec8b3a0de7e956b3b5606fcaf1ed675ec1212b46acb1314748ab84f07b39e32e3390e5085085090e3a4af56cef09707492e12a314748274ca8cd1951956454d59caf6acab0d70568509ea358669d2578b71d725d5b15736d1f)
(k 8 14 0x5bc1727a8cd870ab66682c4658b976cd521c3f47c86d8b799ecd8669aa23e8eac613a2e47e8ad99a314d72260d71aab38ba8e1070b66668b39aa438669de10e3dccf226b5830adfb56664c987b99e4fc44da5071871b0a2751d1ea11d1f24e98a1ea1eac88599d21b633cc55343dc3d4366ce9aac8871a3a568ac9a52ce7eaf24c8678ab043a7e19e4fd7515e48489ad6070aa6534ab5ec38c7c9530af5ac7999619a47433d132c66d86d82bcf331436c5ed1f334322708db474284fd654a71750f31aa568798628f52ac1965b87a9563ccad59ca986785ba7e2bd5b0559d23e42bd6b1c52d66785991f3556d1673362de658d6895152ba833cb38d508754d9b5e459cba9635ec5d45b8af0cf1536647caf2ad8b3ae21d27146aada1816cc694cf32e30265d6d1713324fcb695eb599a17b5e4384ba8579f2ad96b474b5)))
(br 97
(k 7 14 0x1af3dc8b14e07aaaeac85b96f022d9b3169aaae2ae14d23aab8cd66c6cd6734eac8ca83d81ec4b86b4d5bf67cb783587b69d5b3cc13555c14eabab22dcbb1561351d2334af0af2dd5b5dc1ea1952ecb70ee31da702fc6f22c3b82749915a53aae6d81ecb70b71ab06c4b762dcf69c66d5705e5a766d6f0b798b5659719b0e91c2aba6a4581327a8cd1c11571ea5f8772b48b1a70a173cb70ab8b6539b62ea1ab1bc6797732e408acade4d4ab54d1f)
(br 169
(br 143
(k 7 13 0xe90ad36c16e5c9ea17936c36c2de63cbc8be559c2538b383346a870ace2f9562dcb50db0cd2b219a5b8db2acd10f71e633c5387b96e356adaee0f30679c2ac879b1e0d112c69cb38373ccb722c29c2d4f31cf2f6c78668264792b42b46696a2843347994ebc85a85a9ee3cd5d0798b73347a9a2558344568a1156bc85f817ccd344b706aaf24c866d3f2ae69ca70a12ae65c6ac508a769d5d36d8b09716e1792dc22cd1384d7)
(k 8 15 0x5acbab36e3819aadb323326c5c763c871b165c14edf81ac5ace16fc5ace31ee65cab0214db33429cdf9ea3544d45acd89756fcb532e4385ad9963c6bc3ddbf2dd8b06d9a21c73ae5587b9b62dcc681d25ab1adfad6d9854899088b226882da659e65a838daf2de19956d8f32e5b9ae0b74fcb78c5b1e0e31ee3f8ef17733d6b0cda7e16e1c26d8cf62c21d972de39e0e14fcb790ec783858b30231ecc89fb1a65d6b16b5dca71bf0f3b16c78d72ee3bc1166b85587b99122c65cb762c0db2acc78b733436cad18a538474e119a31e5b838c74b160e129c872acb54fc3f46badebc8558444b51af32e5b991066b166da7e1ae14e438ef63c35c2ac875bcd150c334bb8d709f8ef334748f529c3a421cf52ee35c990db13f2dcd107f0f906b96e708539d29f8cf2d51b))
(br 159
(br 121
(k 8 15 0x4e96315631e5783348731e056aca2e4bb0be0be7b89a85592a3847b8cb21d6b2c616e2a4d706942548d2dc10e5c95666825cb93546281e59f2b55d22c354354b595e2d67a8c0821cbf1652bc912e42fcc52642c413a4291129a668f519f3140a95342c4244ab594534c78db222cd99a19a1225684892a29a4ea3ac8859cf515a3226282a5110a9534cd234d1043b1e13508763d5b2fc27435cf708306b1ae3a4872ce5fad608d1d223a7bad60cd6555b2dc28609d1a2bc8d63a45ad6721c12a23a3885f21c4696e1223d416eca9110575accd1fcbb02fb3e0bb17c4487492a16711c59c6b3446590e558ae8cb0c78f6ad96b2bcb5)
(br 109
(k 7 14 0x5c8ab15a3145f85f8c51bc3344745941bd4d334628b19faca80ba534cd6548729c14232a6685588713a5c87b95a31475cbf22c13a5c93229a58c2c66695d2e4a75e40fe29c214873348e8c50f72b4d10c51631f266870a9a0bf14d21cc591615a15a10e53972b2af22f24c8d88b6b9219a534b695b11d29ab1b22688694b90b947d5d63c1111722f86690e5385c8b756c65412214e3caca5c9761762845686a853b36dc8b13dd6b)
(k 8 13 0x6684c95e0de7786696a6a8448634d50d5574b696a0cd4445786a972b29d206a9c61c65a95e7c85d4dd857bae3799f14e0ca94d66cb299a19a8e90e14e21d8f0cd30214d5e4c09622ca6e5756fc16a3447f1c6b39c21bf19b1fcc78a767c5b58b0458e15b4873dc1a2588b382b44e8957045c84a95e749aa1767a85d95b195172ba8b10a72fc12a6686693a0ee5a9d21aa335673e46e4d286f1c63441dc474d709112a7196a162ad8a73842ecd98d78dfacec584a8d11162ed9f3dcb7)))
(br 161
(br 181
(k 7 13 0x1af0d51e6c78559de18f332ac99e1af6645d58f18f16ac6ace37e3bdab0a71c614ea682acef0e10b53547995ebb83f453aca18d3354d07e9721e66c4cd14d3848b066b825a82b24cb1e16aa481ea6696acc819a708d653aee678578fd1160951426689908b3f4132509ea2b422cc533c6881aa5595e17931e668f533cb559d9f)
(k 8 15 0xbb99f18a3f443aca1fa1f2668875358f08b1565dd9b16e0c78fd58ccf029acdacacfa3e2c631658ca6b1eb79b60af2de2e51d08d1722bcc53cc2bc2ad8f0c7a3a5d41c63e58f334b38cd9ee678bb8b8b1e5bcab85b8ad222b29e65a82ce55b1e1c2ac911029ac8a3ecf88719558ccd8ca8cfa3ec79b631a1b6b297108f866acac78b2adeca835d1f66c2f6b785b8bdade19167d8f594ab877acedf83f85ba3ebb9e66883d8b38cf8cfa3eac857b1e3bcab0cd11617619334a67d592ad771594d43220a733422cab67d6507a9320ab67c8b56422d6763ccf0b3b1e0b72b51d15931423ac795717759c9d0a72ee0d722c54b1e3454d05591632218a67b1e15622cb786796f63cb733416e5d51d0b2b1e669352d4f30116cface10629c3f433e665915958b0a121d8f33c5356f1a7165159334a6b360cf32ecd88e94d69d8b18b0ad0cd29d6563d1f36d79))
(k 8 17 0xdf85e48b18f2d463cbc9ea0bc9ea67833e5a8f50b53a55b19e3daee1b162c62cbb08b03d92e29d8f66c16e334bb0b719a5ed9f6cc36266d8b6bc2bcac82bcb52b20b56fc2cadf9a25bb3e12ec7ab602d44cb3e5bab62c6acaee0b52bc64ca711617656cb75bc66cd98cdb1eb3837e5db6662c2ec9a8ca8cd5659b1595dd573cc55834e66d7918f3362b4ab9a21724c8a767c66d8b36d1f0b508f83d9ae5b9595dc2f235cb706b96e0de16e5a95ec7ad60ae8d136d9b06a8538db334cf1c23bd6b55d1b))))))))))
(br 95
(br 175
(br 139
(br 118
(br 171
(k 5 10 0xb6b32c589e8b6b165556b0c6aaabd81aa5cada3365ed5558cbb15574c0cc93aaaaf6df8645633165ed1f)
(k 8 16 0x1671e57b0334bd9cf4bd3d043916b39392fec58555b12feb18d596332e2f66faa60fe25ca985d4795ec1aa4dac68f89f9675ac336bd8d588faf623ecdaa65ac1755ed1f19b1552ced588f996a98629551556c44b8cdaea1c144cad0cd5dd5b2d6cc8a98cb97b11f2aa25d5b26c2ea508ccaaa898b5a7e67dc513c47ca98c0b365ec12ec0ab619636c68868b5ec28cf827d5d15609e4583c8fe67ccd1760fd2e42e4628f23449706892e2b459d5d33e4eb5609cb22aa94958c1ea2a65b8872d42b49d15b37c19f1e4cb2946d83c8cf93a0d62048b17618b6c4b197b47c27c40ab66686f91f0cd56cc50cf88d274d16642e20b94f44f4cd16ab4b16634c089e850972c28c6a929f8ca0cd1b62728f82e52f2758b1a10b523ecd8cb54c54d750cdaeaad81a2c88a956cba8a68a6996a996b6accf8ba8df1aa32e1aac593617526dab1b65ac2d4bb272b185358b05a97632d6b16b6accb95b4fd6d))
(br 111
(k 8 16 0x4d59b30d5b18b2a65acba82c4594c33142b4d519b386baab6458ba86358b2ea558cb0ab5ec604bb97d12e2b42441957d2ee09162c36d9b604c31815b432d750a98c3714614915ed5b15555c2f654c2b58b6fc3e4588d50d52b415abd98614a2c4cb08115a2fa618f92d55b0cb2a6cbb324e8c596d2d60b11acba8b692e16262c6a95aada7e0668d5186bd99b0358835eccdace2fa0fe6db16336a4b7e16d12c2059b18b0fe5283f9b618662dc31556cca9843ad6cb859c594db0bf98a0b51226291a61b161c365d5324c26c59c5092613a2345498611a1365299a13611a2cabf97b32e6198a31e5acd556d1b0c50b697f17f2ea3355546cc596b65d63)
(k 8 16 0xb297f09d186b38b689156c2b63563f9cf3e4cf82ea9e9f21f25ad6d0cd1225b55b4fcd717f2b613ab38ad9424f40b68f26597b274c32d20b59f2ae8c316b67cd73540792c4bb0e996227c9d15b2d627c6195211a162b684b82c86132c9d1532d630c4f11f55c32c54c5596b19627c9d2442c63791b2b619667d6b15b4d4c7035d6763c27d6b2ecd505d16e30cb504d96e1ab1bc0d6b5b3e1361bc27d6b46c56ccf96e0fe569aa30ccd0588d54fc3549d23668830c46c5a53f0b22558b2c42c4c51321692c4ad0ada7e5081326a86a95ac8821448b220ba7e9622b662c8d8beac6b28ba9635ecbb0ab18a2540eab196227a56ca10b690a5c88d95b2c65698e16d2e430cbf98a2ae3f45356d13f4f4b10c52b4a90b10b132c348ad9aa0d56045fd852fae9856ccb30c4f4b38a10c35f4665555ec9d36cf5)))
(br 159
(br 118
(k 8 15 0xbb6bd853565c4b782ed855cc35ec2b2e35e35eb18cb9ab2ccd18ab8b35cc2d4e963438a665691690e96c4cc96b6142b4b99b933e1d2b5b021d2baab60d1b2eba9710d519f56c758549b63b665b0a0b56c4085695690db0b916a6fb0a19acc8ca2de5ac2d5713a4abb169e8635851a7043ae666b32196ba8d3b0218162cb58c086f4ec14a6a9261965b96a16b362c0866d6b362c286656b1b162d8d1d32b6bab7231619b6146c58b6e46155b346b4ace16f0b4b8ac59974bc27d57024cd559c3552f0d555c4bdc52d427c6858b53427d750d5ac63ac06d916b184993ed585a485116cb84f9d610a334bb62c1b6568346c6b32604b49aa35674a760f96ac4fad62d26a55b69c2b6cf8a98a98d569c3546ad53714b594d16f4bd8b32d6d)
(br 111
(k 7 13 0x8dab62c42c43e55b4ec08b56cb790e6a8b28204b799a7c8c58ba9f2cb865cb6b22276122c5862c8d5b44d9ee6a95616a08b62c11ab6a7613a2d648942091284284489169e83168d9221229d8b499b574d18c59a75ad6709ead2604b684586d2b55b09e96d26cb5354930d50a95bc62d6d1b30a12dab199b0d39aa3158b65c65d490c50a524d670a91fa12e12e7eb622761aa6c58b2b42b56b56cdb)
(br 174
(k 7 16 0x62c594e90b4ace778a68889d65599a19a6b85b9a236c2d26d98a23a5a834e9d93a26c66813609326ca10b92d58b0b7156668d74f4b98498d398f38a13624cd70d75ad8b5b43346bace7b8db0b8a7a27a5c4c094227ac2850ae61eeb38b89815b41c42a643a2211626cb726a1bc614c6ad65a9a53a4d50bb02dcd535c7493a2d61ae4f8ce96b2dca682dcc7ada4f45b4d296911a379aa668669a21ae62826c9a9d22dcb516d26a27a4d8c536cf9)
(k 8 16 0x18562cf72ce5b4b99aa3d409b3e4cd04db3656c9d9aa74818a4096e75818b336b4b3a1ea091534d56445aace4741ea2d56763416e8eab6316336b98c28b70ef24d5b68c354276469260b5354b7156b69a21d6344588c505d8931a29d86693e32c27a5b59f15a077b164984995a34411a488b92ad670d15ccf73542b6344ef1ae3dc3a4688f7354b70bb13a3a42dc5ccd53340cd0d61eeb995b27c8b35cf917318a3ac274d115a3f4db0d389f1f27a82b4d52e6344355673dc13e6a9d23ac4d49e98d0fd284db2641ae5b83886ad6d5cc2dc499ee31a8d821ce926a2dcad1733e4d52d56b))))
(br 141
(br 111
(br 106
(k 8 15 0xcbaa63363dccb866b32bf865d9919b1124996b2345fc24d9705a8cd234335536654913b10e36c618398a50a50e6c58c324d672b614915b614a12d22b63884985657f2b624ca10c362c8d0930529423f8b50c593b24c574c6ad65644386b4931bc24cad986468bf8ae91a2d4b48e2b38ac849ad25ac0fe6d8a51d33225949359cc50b3b620664f76348d5ac644448d98a52d6c6849ab211a378db13b2ac30c4ec9326d7f0c6afe5ac4695d5ed552441e757569048b9a34e5759723413649849aba5a849849849ace1c465c8d2d56b15d03591ab584d86f05a8912347357f2d25749362cf704996b62c24d8f56d6d)
(k 8 14 0x58d9754cb285247f2da588c58e92aa2ce162bf9222ca2a6595975b4c50588b691a4e84088d2d4204a91b915d1652fee996b59c62c5896b5b45ac33ab396b2fa39ab6b72cb80dab69264d84689d15217f24cb6999684274be8a929469c5a97f5ac2fe48ab2ad98a0612fe7b87bada0de20462cb6a9a468528a691aad8ad88108126cc50be97b1bcb58a52a4cd30c5ac16a49aaa15526ccd47427430cb508d19711a34236c7f59cf50be8a914aaa8a691a6687a8b50b5244668e952411a11a7b99ab684382949b2d621ccd56cf9))
(br 181
(k 7 16 0x488c33145c86389117609f0389262dc574b88cdb327248d5b58b08b0b1302a49422fe634cd8cdae62dc27c664234c3126cd95d2e22dd8b5540e2488b90c594a4693b0bf926618ab0b92dd673dc7e9aa1a21325885d855c9d2646384984988d2444c9ee6a8b502349d1bc13c9309336c548b530cf50cf0f70a695733e4599e668cf82e48b08b27c499ee0de669aa31cef0fd04098636cc50b50851622e46292213a0e2b694a3341c4c3354e9)
(k 8 16 0x58a3a0a509d244234399913d42ce4e89d85291aaa9ee4985d99e0ef244ab0912dcd5054a9a0650aab3aab8912da5f4f50d51f26293a6d8378b71b607145b84e8bf91ad0aaa1368f811ac5b422dd673dcd51673f42c42dcd51a138a5f4524652ae4e85891f2a4669ea1533342ce56d7d3140de669fa74b6261854c9b08d0aa8a5316ab8b704eb0a2aa46922d896d1d26a96a09b0c30bd8b530c63c5099a468ab0469864d8de302614bf84e9c52aec58bf936136c785c8469863164d88989b7156d24c674b3826d9d5fc2358556444cb1859ccd62c59cb91631552c62c6b6b16618c585cac64d96e09d1fc628fd18e6d9aa18a18f26ccd0ac99a102629861361bc26d591861222d454c9b1724983f9b66a9d207b85546f2da67a7654ccd1a21570a98de4d93a3342aa4992e31cd53bd5d)))
(br 143
(br 118
(br 177
(k 7 11 0x19b33c5c8c59863c62e6cd9530e930ccd0618534ba986b699a2aa186b683359166cd516d19ac5936136bd84788916a4e4614b6a5e758644cd9db175664bdaaa62c53466430ddb6c430c2b5995d5852ae06196e4e89715729a13aba8ba94a668978a9aea08130d392d45d430d2f2b421c618fd1aa55c6b5752ba5c4b95b4cb)
(br 186
(k 7 12 0xb98664a698a19168c5b5ad0c71aa3227ab32b983a5bf2eebdb5616d56cbd99e0ad1ea13a75ae663c3d55b2e4614ad96d5a45cc1af25c9d17355c30a4eade618adaee0cdada4e8a6b0a4d8638b98c336c4d83349b66c186d5862b4ead9ea0dfb327aaf61aa5544b98563d53)
(br 204
(k 8 12 0xeb039b1626c8518b33436ca90eb12f334334a95ec33456ab619b30c25c66ab60a925c2a51d1b13358b16d2b6316d199b0c31b6b99d619a54c9b06199b1b6b995355c8b0b996d34a6158b0f55ec59c7584693639e61a722b663c63d8b0cd12e56c8716917d30ab99ead8832c7585099a19a4d89e1d621c7f06693e24cc769c0cf62c6dae65eca9aae3c826d531d6392186a9b3605590e30c75ae65ddab12f1732722b4ae8fe0c2a5e658c29a24b854d856c58b0bbb4e3561a29c9862fad88639b154d5b0d10e63542dc9b12f3344bceb5ec11ab9866d9154c54d7b55c9d)
(k 8 17 0x352aeb1668c1c51d2d89a935ec58c5b4e63c30c5b58b68dc1074b162de6356d66c19130cd28c799b605c156c0964faf60e90ad56d7d30212e2b4aeada5ec0fe16e4f9b61cc2b48b186b997213956c5b4be9852de5758b0655ec346c8aae468c284d9a9362c698f18d62c3f42d5b30c2b926a430dad31ee6b02a986c4758cd19418eb88ae9aa1b6186f1a722e21862a5391fa355cf5b40cd64436ca95b46fd672baa684d8be98e31e2b6438ab33464463a9a748cd8be862b026186d86199a3226b4eb5cc15261aa61b125e338d8ade3225b454a9a0a13f4e90689864bb1645826d812ee3a41b94e58d18d1555cdb11b129ac8836859dc1575811940619b6d6a720cb4e46ab221672a4705a35356d275ab))))
(k 8 15 0xd593a04f2de55ccc969334eb06649d17355c54891314db0db153274d50b516f0ad5f41e4812c60f25299a1fa4b9d209d26a5585b9960d526cd719a7b85d8f716e3ac67818b3348b3a42743564e98a6d86289d0d59755bc62d57334eb0c88976ac1162da669d63542a46284f36dcf0234eb73d990cc99a25ce956c08d362c59aa32cf718b0234cd55c3a4b6ade25ceb58cc368c3346d836cc519a2d48b0628db2ea25c6508d55c9d0d514d36c564564d51262b6be8a98d52f65f4619b64e861ac67a8618b73dcd1016d62cab0b69362acc32c618b2ad532f66a8618b7344f7039e4daa62e46d9aa58c2dc34a284d536dab02dccd3dc5a8beac604589b3357d1b6d59860db2c66a89b5ece904e825d736ac36266ac62d4c304e9864f8ab3ad5d))
(br 137
(br 171
(k 8 12 0x2ec628ed0bb354db0a99da3165acd524c5ec6d862cdb17b3b56f2c61b6344930db3adcf17b17b5ac36d7f17f06fadac58d7ad64987a8df0bfa7676888ad632c7586e57362d970ed0ed36c24cd115d1da6a976cc837cdb06daa6768b99d6196b58c306d976bdaea09f3e417b26cdf30c1764ec4eda333e11a31aaead62b493011ac5aba15527a2358b5ac8b15d2ec4ec9b27c2744f8b58c0a76498aa84994216b2aa2d93e4883796a29a4ecbd96b196468bd95526cc3354f7)
(br 123
(k 6 14 0x19616d0df31e6859973d8b2f6ae82da2aa2349316ec593522cbd852850a6a559866a830ce79aa2d415d5ecb49aa1aaa496b2841866aada16b355554ec1266a9a20651812441866a8b55b53b1765acd7)
(br 204
(k 8 12 0x36c6887a9aa056b16336362c59a358c2ec32ca15cc7f0cb0c590a6892e2fe2ec67af6045b16df8668a933dcf3b40f233a6d8ad84889d24cdf3141be629a239e37ccd022c19cc333ead9be16aae9aa0b51e46f81be284b115b30cdb0df07130cd50d53449d3d462c555b10b4b16cf96b2fe64467da71a7316604ad8d183399e186cd8c595556d7f05a99ebeb9e13a2ec3343c99ebd9da9d8274810b55743147c92e2fe336b197316325c2b4b98975eced0508d51731866682958f19a678c584baaa56dbf3b468876abae786d836d7f31665cbdb7e10e12e6d86a8db2b55b0458bab3662ccb8459cf69c69d7b56cc30e19a732e4e870c18662b4ead91658c9337d53)
(k 8 14 0x62c554628d11aeb98b992230264436c915fc5cc54c768d12bac582b53b5fc4ecb55b454c37cad0314db1169783b4cb1d636c875cc2da6daba2a6574ab0bd8aa96d66d5331661ade05fcd54ecdf1812da3a6bf9da2da6d926362694cf8c897d0329dac0b8a062b026f8d1244694c099f5b55b0df1a719e16966cd18db1a297bb60ed21c5b87695333c37c936bc316d39970c6b36176d78b7b4e2ded1a5e1b662d7f5b46bd6b58c0b568c3b5851863462d4b49a25ad6d05cd6f15556ced0d734418624d550c31a719456ab66f85545bcc898ae6837cb50df645bf0d73456d54d75))))
(br 157
(br 123
(br 182
(k 7 12 0xe9061ad61862b55d11135c14a6187cad67486196a6681353a4ad0752d45c98616a58826cc3294334f937c294d106b9262aed1849833a46a6ad19860c6b3a498b7344714d296931e34666c7158b55d5d1630d737c3025a849b4a5a55d0ae926688c09691a32dcc369c6bcd198b155372186c68ad356b38b104d4c31e58109f186186498ad18b1acb55acd5)
(k 8 14 0x1867a8428b716b3e426c74986668bb8aeae21af63463c5b91162c58d856c462d6b35409737c5a825cc335c24c619a27a8e90b58b533c06b235111d25584e88d30c574748c32dccd19d19d0cc9be63d6968c614234aa9696755d04e8df444d9852b1e15a30a4e95d24c12268866aba30cb76c42745d8c68ef0e21564686322c61815a5758b2ec9308b2dd6b355670cf186054d112accd1866f8669ae1be5a85ec5ac61ae2186be99a748bd8cc97b37c6357119d3322e2c78bdb1a31eb4aba0c368cae861859c9137db161416eb48b884db1e63418f16567615b12ae5a86355d2d21d2b89855acd54f417b574ef2d63d435e30ccd0a168cdf0df2b43d46696a1116bc4984986b96ad185b85bb4611a9a9861115dcc097b574614c0ad66a85f47c99a1855acae9aa37c2843c8d50ad2442dcb52a6619d20b5244093234d5274be8cd34549))
(br 177
(k 8 17 0x1ea36c354df0b519a354334e930db117f17f63c2fe6b5b16446b5772f60991aa4bb0a1aa09b5fd392ae35e5fdb1664ed1851d219ad09995746ac5a97b33e65d6b0b509735466c2d5ad32e2fe6a8c7b6a36ad382aec8862b4e6a86a9b64b83348136a74868cdb1aa569da2fe356d39a309b37268cd0b2e618df0c7b4eae83567496a69d6b5b45fc758db31a35e3ad7d1d21d2c286d8334c33a5a30db1d2354cfad61d22d66aaba06bc5996ad88ad33c748664b89852d41165a92e6a85fd9917f2fad88b896d3a4cd0cf2ae5b4a93b416ad89570d55fc6149d0b53a4df4f467c7498d1af1d267ccbb0a332635a72f61da16a65d855ac1f25a8d512e04bb4e12e5a9aa35ed89da18d3b4ad1af12e2da6a98637c69cd19a516565ce95fd49)
(br 204
(br 60
(k 8 19 0xd51d635c55c19a67b623ac1ea4e9b618a2d4d7059cef68c4d4f517b36cd50cd0cd2946283595a7498616e3ac6d822ccd0cd3a59f17b0c367cc50d71d65a8d397b17b67cd516d316abad62d604f99a679de1a73bcd516736c1f2668204cd30c6d86198a31e2cec08d3aee594c29aa74aba0d631e49859cd38568fe6446bc74aaeb68b399f6142d4bda9209b644bdaaa4e84991633ead83589b2b64b84d8d390e0c6529760d89563585dce91a569ce2869d5d35479db11ea3f869c871565d85a9a756c0e91fc810b69362ad5d2b61d26184d86ad7f2ac6b73c5fccb87f176ab99a0a52ec2845499a1529c863c7aace0ad59d6d09cadac581bd3d55c6c5552d4cf15313933c6a98a09b2a6528c30f914a2b461861aae5484d8c31f26282dac89851555ec25d5b274d536ced)
(br 78
(br 173
(k 7 14 0x19d1da68ce2835c30d7737c66d8569c0bb9bebeace555b10d3afa62d6b18f12e1aa0cd3b46d8bb9ad345e17343b46059d0931dabf86fb4e5f4c31776fc1da5f4df1d236c644d52b41a969cdf0244c35547cafe19137d776c413d30d7d68dcf0db1a219a3b46a8ce0b13446a8fe18a1b63b4d10d1354972d6d586758118130c7689eb0a5ad9f)
(k 8 15 0x74ada6143869c96b59c35ab6b1618655d7f0769c533a16720c1063f89e96725d5d16d27ae6b4e16a5ddb170c4f45f49738a67cbfb4627a3866cd6d346ab96b65c2aa55c70cd525ccf86a8ab1f20d52b4ed0b68d13b4588f92042da409b610e3b41aa7685558b344db25c18a468d5272554354b55747f0ab96b6bc1a76bc74a925557b073d2f097b9e9cadac58c5862d8173c2bac58df5dc0a573d8b25c7059f0569be3b461af6b38568bd86fb16e78bd92e55d7f1adbf0e90529262dc619aa3ce6d86186a9da2ba6d8ce1a23541526d9da1de1da3d4d51ae36c9325c1aa36c9327a62c59c35a925559f0b695512e1a73359f15a2da1364b8ad354ed17f17b63469c3e5395b45b5772fa688cfad616e112768f91a235c6d8d38d3aee6aaba3fb5609f334574db19f0f9574d519f0aa9324b8db3b40e26a8972d42c436c4f0db08521c973443543556d2fe2aa6d93d55cbb))
(k 8 15 0x19e668d50bb08d17b10a25e748749025282ee40afe4bca13344b83988719136c444cd09eaaebd95215519e54a727684c8669da2f654ad6191272c58bda921aa36cad08516233456ab62f64e4569526f8bd8314912f66f99735611a10e314ad33c3b46a8ad56c1daad92e15a15a3148114a15a548358a526c122628489b126c54ab604494a6a91a669862ba37c1266f91a254474850853443226a9da17f08d26a6a8db244ad03545884d4c306f36cad37c911d6628344c51a71b53ac1be3586791a314c30429be4d9da5481c4c304498621cd501c53d2da1ac569aa30c768c53a4354f90d13acb50631560813a4b719e0813a4c302e99e1426a9de09b3a46a9f211a22210e6a8e928416e4d85b8ba44850956222549da18617d2b476ab61226a8438fe2acdf3348b)))
(br 213
(br 78
(k 8 16 0x1de3b4b58c0af61d236d7d1672d6c686681bccd0d130ced0ed1f27481dabfb1a1dac09a32d66a83b49b36c4f0f91b62d4688bf9a330cb5ada19a3bc5696d0cd1da36cc30a518d2da769aa1aa4c861b462b6b58ce1b167c5f46bccd19d3026a8d71b6a48c09d22f69e8554669da0aa9dec68b7352674d51ae36c2dce90e93156705dbce27233adaae81561aa6d9a2358c597f14967ced16b16d3445b4ed2043a4ad0e916d2aa344ed1ae36c6342d5812f636cd55747f024c429da688f918a1da1266b9861865741fc2156d3445b4ae98a6d8644d11862fe34e6456d3b45b55d35497)
(k 8 15 0x668e90e92cc5f46d9ea1d635c6d8619aa07f2d4e968c1aa5a9321022b456cc315b67d6b01745b8f92d46188515a31430c5b87f334e90c53bc6daba34a2dc59ccf18631e3d4cd1b63ac164bb89b2ec33c4d8668fe3ac5d8c51b632869c679522ec1f29c96a34e6685a8d39766a89cb22b682ec4db1e21c355a50c316e176438ab334e90a91860d55b4c525ced05b8ae99e30ccd0c510a3ac669a22ba5acd51ae2da6d83344b9ae7c85a95d10a2b42d42d55d17f302b59aa13609b3549f15d2ac1fcb708116e6199a7486a9af09b35ec78428b909b0a1214cd15a0e2628438712d4650b897d3340de5ab02748c893d0d51867485aace25cb309b34e34e1aa5a8ad1fc336d38618ad5fdcf1a710a2fe5a93925d6d3b48b))
(k 7 12 0x32225c12eb6b16316cf87695a2da59cbb8aaaf6ae8c697f2f6d1857437d8162c6b454da131a06fb1ab39c162d7f17f0df2bac5aee2eebd8d6df8c58cd98b5b462d670c35fc684575673221da1beaa8e95f437d810d8b5a1ad6c4d1acebf8bfa7ae992619b3462fac5861b225dcbfb4a0df30c37cd516a0c8936328e915a5b4ed6055b)))))
(br 118
(k 8 18 0x25d8b0812d44c8c595a2c65fcbd9a30d2b8a5fd8b28466cb196605daf619650b5e2f659a920ad22cd7ae62d625c5acb30c590e6685dcc5b0a4e8c597b2d636cf506712e61ace2ea5fcb18bf88166c19ec58bb1b631d732d6aa8a98d0b1669462ca999b60432c4d84b84583f49c867911645f5342dfb9e1eabfb162fe73d7366473cdf836cc55cd750685a362cba8cd98b5cd6f0d3b8e1c15cd9b0c6976d78edafe19e25ce78e7adec583acb331619e62b46b185a8c7196b5ada16b13606b22c4d8cd73c6709b06b08722c5cd99066b32409632842d4a5173066dab5cc6acb732c6d93a0b932cad1fc15a2742dcb532c618c50c898533258cbd93a214d125c2d2d5862adab78ca17614a6d85d93617b1fccd0cd31c2e6cd85bd851856658b2f6e78618c084d99a43833452a9231a2e6ccaaa4e84eb22332332645556942ed4d6ac2aa6d836c9d16a528be98e136438c68b6b0a5c85a9862aa5b4cd58ce9)
(k 7 12 0xbb0cd22c196316779aa1debd8f92741226658b36c18a6d86dada7586a8b68c536d630c584b936748889d65a81fa0d6549b63a4356359d65ec6717b09e9d6c5862da35b468c911a3116356b19d2b78628274933d47586a9d24b9860b98bfac6f48b51962c630d7b79c18a3f4db1de332758b987598e74b5631616a749490e955458c915bd6b))))))))
(br 180
(br 182
(br 169
(br 118
(k 8 20 0x33662c2f28f88b0c763dab1111fa0f26ab32d3833831c7935413631c792eed58df8b793645b762f2316dd86ab4e9f830c2a4ad69c7eac60d990a408758cd3445682b5bd0e6b42b182ced59bd6447927e54a9a10235638ebd96733631eb98c32a45c819a4087931411f6acbc9b5392d38c29b5336ee8665dd37ac79c50cf136d99520f213666972c584087a8b9186714a93325689f8b998b69c356c5ace15219a5b89b63cb50cb1be3ea332eeb16bb8b98c30d12145c82d44db32448ad3542dc6693f2ee59cef0c590a1d626d2f13363c2f29796731c1be4d86f9861865686199a1525ca3e19a3d4758c313631c6f96a1b71bec59bb1e126d776fd75)
(k 8 15 0x5d4889ae05699d09b5d4a95e46195d36c1a2a68db3ac5dcb78bab4215a316a697537e6d845975444df0d10c337ca69de09f96a136c78db3cc31c2345b96a0a6a662ddbf02e96ebc9227b85c8c71867784d8b11721752364d96a0da3bc5a95a12e16a4d8ad156469be6a86649115a16a7c8a91a213306f31cd50569226f8b51a23e43bccf63c11a5887789998e162234df354354618df3145c84886d2b43e4b524c1222d454af21862b5172dc1b446cdf1860851b4d10df2b4db3d43ac30cdf0ef1aa15d35430cdf45c534ba8df0c33bc204f91aad98ba822885204468ba9aaccb4208d4cc5a8d115d06b26c2b44f9de6a86a9561de6786289b0d5574f963c1363d4a69ae14d2ea619d63bc3bc7c9aa1aa34eae8d13dc355632dc18f234eb1331d6ba8f708d1972acdf15d3551133419a24cc30a915d314db08b1866a9170c30b136c2c49337cfd))
(br 157
(k 8 16 0x2f25ec9f87b857ab627e2bdbb0f72b6ce8798d686ab56adb4e35e35e6a8d6b46b1b1e0d5376c78d999b356d68768ccaf2b18d099b6fc3e46b4d568d7f0c515a2d41e66b8d11be19a2c66f9da33c8d0891ee1de2f27b91634e7695d0468af112429a219a236429631626f86b4575a7234b53542bcb1a5e1ea2d435cc519a16a25cd50df1da549f21ae37c344f51da1e633c444ed33437c7a8a90678f2444ed0df09111a889630752b4cd30c71476876a5e5a81be66b3a7cb4219a15a7686884e4a93b4444cd1721a337c7b95a6182726b9861867696a1da3cd2f0d115a1526f8b52c57d0445a33dc344f30619ea3542a5c52226b87b8d50b1186df8b1ab66f86e48b03ca22cc8dcb560cd6e46a95e76b36b38bf8769ad2ba3f85e463dbf17f6b43446b8d56edab1111e63346a8ed4cce195e2ba2ce578d5afe356ceb3205d16e2b48899a0d7a666ad9d3542b45a8d71be335a73dd77)
(br 187
(k 7 14 0x5d4bc85b8eb0629a21e6668689673b5751670cd1daba9861da5d4d51751ea17f59cba8b73545d4ed6643545cc5d4a69da5583d46295619a3b4cb0933542a4eb30c35431432d67152768d73ccaf04f88d0bfaba5c8b99226a8b10cd34411a619ea1aa2dc6695a1365d4b53dd330a6876aea35c66cdf0df1ea152152a69da578b395d3553345c534ba8eb2e65ed1f)
(k 8 18 0x22e37c2a419a8b8cf66ced08b9b666c22e3559d376cc86b8d3a2e1da45c628ad1fa15a6a9b6458588ae9aa5787051758c6751356c0df3e55b46c5bc2d476ac615d2f2345a756c1ad69d5b1a758d1716315b2ba6a97336d3f066ab61be3b56702accd2bc2bcbf8cd35435a66a7e1aa7b9753cc1e6668ed1aa5ba660ed0ed4ccb919a5ccb785bcb39da3acaf27e17b0bb3546cccb0e39bd6859b3b47585cc4d9da6dac69783b5bd3321e6334768799bf30c2bccca5e9991f2360cd8c30792b45485eccd3f4ed4bd630579e60db186d3876b1e0ed1b6b3b368f87a86199a11666c6187995e15ab1b4e8b91b56d7d0578768579a2b78daaeac58618af0af3b43b56f5ec0c5986dfaeab986d8cd9be0ad19a8f8694c8a5e30ca93b466da358c31e7686daf20d562d170769e6d1876ae69f81560de6ab1e5786283cd2f33463ced1ab0d162cd54fc19a7992f5ec66d734cd4d))))
(br 83
(k 8 15 0x5087598a15e664a98c7ac6768668b705bd5325e548c78bda5e5b9da16f54c9d8136bd9633b52f3157917b25e18b2fe9d8d61dab181accd1be3166da7e2c64fc58cfd17b4eca14f42ca6d8314314fd36d9b16e3b43f4b2ad604d9fa6da5e0ed5ac0bb3f4b58c3136314ed16e9799a18699837c7799a19a468b916a3143d4314df19a568cb97b1993146c56327e76aa6988234f523a09793b2dcb53b416e4f4f523a2ea4eced2a42767582a5753b431e5fcbda764ccef3342d65fcbba7627631e5ad9d664ba85fd3b58c19eb18669de09cac67696f36d2f2364ccc55544fc16e9fae60c31e662ac62a633c33234e4d96354cdf8b1b362c6bb8af3b426cdb04d9da58c578ba99a97af61da22e336678b7186b18df3f51f)
(br 72
(br 119
(k 7 14 0x6281e42b48b4ec19c569860ad3cd331672667b84ccf34fccd02ee628ad4ecc337c56c4ecdf0931162765789d92f2660de6f9775548d0c52b44ec3dc255ad0c3276ccaaa2f29f99a3165bcaa9770c7a66bf93f15b6145557315b376bcaba17b4ec2b219acca7654c4ed850874fcdf0b709d953674d691a3353311d30a1b5790c72eeaeace05fd8f4ecbd95b37c5756b4f4d50799ea1262ac4fc5c8b7234d508d334d1)
(k 8 14 0x694931b333c16a1aa68a7e58c97866a664ec355b33cc2b4db13b0db2ba6a827eb386f3542ce9d96316f4fcdb6cc4ec2bdb311646c47d6330cdf09d83153f0d158c2d69f93b2b6669e61ea6a82d64ecbbaaa6a9ee36da52dc1ea334b70c32226f87a8ad36c26611658c8d91154c10a8e9651652b4db37c6798a0db15d15a30d5337c1ee554b1aa656c2367bad636c334f52dcd565c15327646cc504d9ee669860f7334ab0f514d334d10ae9be2b47a862952344db03795a1beae8aa86d8df574a69360559beae94d1c418f45d5b15d4ed3d19d30a33a5342d66fa7a2c8b58b53e463c3ccaf236ae8d12340c34ecb58d12a67b87bac63d4b73557b))
(br 50
(br 126
(k 7 15 0x9f8cf0bb94254c678a991f2c633c5ad3f2e4628ad8142458d68f2a9a3e1ad28454c9b07911626d994bc4bcaf0508c347c2ec6189b0a12bd2f58c21c5ac8d156156a992f1730ab65c9f4fccd3b43b45ac25ecc95327e574ed186669d61866b858d1f2a624c15323423e55a7e5c8c515a09356cb597709354c58cc3284ed37c25e25e25e6195256c2ba5086f9362153f314db)
(br 119
(k 6 10 0xcf1a208534422c689521866f98a15e18a15e6890a1862725c8c51e4ed13327e1e64cc4fd5308b4ecb70a6a7e10a9d89f3b422c22d7f33c2b410eb3a765d4c30f319e10a534ed0b395a534c34bccd)
(br 189
(k 7 13 0x368a937ca69863e46798a1be7a8a984d8a9111234c31f20c30672acf315b27658cb7344cd04098a2dc53456d110f35d4cd12f30ceb14d2ba4f4569b609ca66468629864bc2725342f25b8a684090a66b8a315ab1e454c4692f15e0f21a24685798a0f2314a1444204ad66453425c568af16a3453958ced)
(k 8 15 0x6684ccc337c6785ac9790a27e88963167534ed1633ac55444458db12eac789dafe5ac36ea9ae60eb4bd770df4fc1b1334ed1ea1b630cdf59ddb1792760ed54d3f03d5a74ed671674ccbbb320409113aca699a3d46d8a69a211133465825ccb085334891422e428cd13b44743b48e90227e4697715d2b61da1da9793f58c8db622ba1daad9632fa9c823563076a5e25ebb93b2d6428ae8ed4e5af2220f347d4d09f97776599315a50409171566f8669f236c5d4f5099aee1590ad5ac889863e43acb154c2a64fced2ac1167693f27c3b4cf1b12ea37c5682151d2a4db067916344758f91b69798a19a1b109f96a30d1113f5d4cd3ac16a6b9ea3442d40f25a8a115a6581e5b12226686693f344ed0790f52a4db2dd97))))
(br 39
(br 226
(k 7 14 0xed5743551d2d41aa2549d95b27e3c8b91022764499a16a4747a8d51da4285a8ed01e5533b46199a2de6a86d8bf99a9d8999530cb1aa1da54c9d99a3ac7909999a4ecf72365baf62d635416b1e4d51a29d8b7876acea98474b38c31332ce6aa7613b3553f0b713659d53334ef0b90ed19e8f81be588ed56d1706f9172c42dc569da9f824d3f354fd)
(br 215
(k 8 14 0xa9a7e27e7582d4d50f733419a9ea7ed2879933236332b58bb8998df54c758768759868f91b65c2e679a7e62814d31ced54c9d83b55335419a768889752d4c306aa662ee8b8c32d60df334334ed0ed3446785558f2fe1dab39aa9d8334d51bea991a0f35dcb595313e2a66798a1da04b9867ba763acb75ec54c2141dab396b2ee2dcd50ed33c214d11771862fe6786784598610a76ace2ee142b39aa2dccd4ec1aa2dd3b2d69f9de0ed19e24cb38b754c0b915a76a3e618b5a7e2d619a37d5345cfd)
(k 8 15 0xad0c30ba8ba102569b66287787a8c31364b8bb099af63bcaf35434426cd516e0ed0ba1426a86891a7a86d9362bc1da6d9d61d637cb3a3a62859d532ee0d537d3b3bc8517f1670ed1aa6b57f4ec2351f11f54c54c618469e62a66798a06f91ab397b27e5dcb589f8c354cef1170b99e616365d5315b5ad3f044b4a1eebda765b99a15e1e41be4288b91a588950db2d63b4a10db1531da30ca10ad9b65898a2a62a661876a2e12a6788b8792dccd167354fd0cba7e27e54d5b06a8c33b5332761da56c8f88faa62222b46a96b4ed7b0a998f4cc56cd897547c44d6b0889e65ad3f314b5)))
(br 126
(k 6 10 0x3ac6f8db2c454cd51533b445c30c47ced2a46a91a11713d1527699a13d164d51172c447cc51e43b41aa6d9534fc3b52f28433c15e568850852840d4cd3b427e9e97335489)
(k 8 15 0x1da2d658ccd16b2224ecb50268f22345cccd10a6a8bf8c7a765dc8f8ce8d54fcc50b51aa3343349d9331534fcc50c52a64d86293327e54b660619d66683c9da3440ed54cb599613f3accd1ae344b50cd2b422eb18888eb1ea2d45685691134e76aa6226b5856a665484489b0b593e2c45089b2d42ce669332341e4970669da429aa06eced47c99aa61d6bb899ad662b2e1be3543553d0d52b4152428428a908d3556309b1522a6618ce0ad25e4448d133354af05a9aa234568a98ad2a4628f27684f8b58d3ace0ce2dd7f4ec8b8a98ed47c4f45b8d10ad3541fc339d69799abd86284bced16727654cd51026687a89d92f36209b4bc9d9aa6691a08d0ed174cd05ac97953234cd2662c4d50cd1c1354ad18a3c87688115d0d53341ea6a9da50815e76902568a993b26662837ced2a65485796211a334d1214ef)))))))
(br 119
(br 153
(br 118
(k 7 13 0x791420b69aa4681e4e9284285753343542bc6685197b3a4664ba87132c792941966ac63d5b2f65bc63d7f3cc0c35fd5b0ba936bd825cb713e658ba8ccafec5aa62ce5ec30d394ec2da1995b58b54c634c58bb087186332d5996b39734bc30c1166185bcc321c978b732c3549f5ac9d13b16d30c9795304f8c35b57517b5aca9)
(br 121
(k 6 11 0x1026188d27426cb783c820575274c307927c13ace91a17530caf3341a22ea54879334a50cd12f294e9021d671861965eca515326c14aca84fb1e2ceac97b0c6b3eb5a764e8748294796acba99a2ce294ac98f2bcd5)
(k 8 15 0x529d215e102a98e95fc3a4c6ad603c8955fcb7aa62957525e6684889793a634529a22a63ac5bd5b15906f17d564caa723a53b2d6628116618116c68bd84a9ee379862944393a2bc2cc6343798621ccd048afe4fad610612630c6b05ecb7922618c7adaad82dc4fafe6ac5fd7b32e2ea24c5b89f63c9b167142244618274872943785fc9d17f1e4b713e65aa60b5b5666854ccb1752da59c54d7f62cb9827c670fe31d6b2752f04a99a0f252863d793165ec63d7f32a4e84997f31e0c7adacc97b2949109114a2dc0f2b68b694a11a5787b9224990a2fe2dae0936136ac85ac5ad671b12d6bf97b2442d61b12fe5ac9114a3893a2ce2f6bf8de89f2f6b591acc8d98ce97f63c2456b5b58d4ecd5)))
(br 157
(br 102
(k 7 12 0x2b6bf8635a15b4bd96b0f75dcc306794e0f23cd5d1759d0a70a133c408538cf23422c5b93e29416b5749d15e7990a06f10226c5ac9130c21c9783c9ab1ee2bcc329427c1e4a51867983c8f713a5b9d214a1861da10e61b1a0ed6645ad8d22c10e6188b136ac94214a5642945b4bb97b274509da2f627d6b0bcaf6ae81644d91a2548b1e413e6189b0ad96e5ac8b244d5)
(br 106
(k 8 16 0x2ee278f2344177294795b43445589b0d12d6c68b6af20875ac44420d6b5dcc795e16b1a246ab2488768851220852bcd125c2945083dc559262ee578499362fe2feb587baee1d311649b1ec6862cd9afe2febdab2489be061574c88aeaf2362c28cb9672fecc87bad62b665c655671a532e67c3b4d89796ad770a997f35656d6d037d9d2fecc9b159c37d7715b2febcb1e2ce27c7bad61222943dcc332ebdbb62fe1c3356d896d33abb8bf9772f66cd570458df55d8f063d6766459cb32b6b5b822f20bb8e997f63c9317721c9137c59c0e226c912dc2451130c2fe55d993b459c08d6c5af122bb95717b0913dc41b1e688122d89ee0f72f6b398b33e5fd995ad8d18f31665cd99791ad37a71468af62f667d6b5649d)
(k 6 11 0x332294ed2a419923539056c8b13924c2bc9130c2a4a5314df19918a7482bca907a952468a50469e62f61c4ed0bd9da0e27994a08111a3885ec713b4629864e8910629e633c8505783993ad899d474d1)))
(k 7 19 0x16732c09337cd519e65d1b0c33ac04e9ea2442aca519a39eca82757554c275773442dae78354678ceb398635619a68af206ab32b68344664cb27432ccd59c35e6ad535d454ca92ee76a5ec5867af606a8ed65c3b45e4668459dae78e79a2c5865876916116272558bb345ab4bc73cc35cc37a32c35462ccb93e0cd1fc678bb32db707f09f0d51563b4cb6ddab18e97ad619eab85fd5319e2dd5b)))
(br 182
(br 98
(k 8 18 0xcc8db1d61ae36c81079342ae84095d21454891085322234d1054c813ccb581d4409526f88b9f216a1165499e14a30ceb1790df2f66455336c294d10d110212626c7916b1ad54cbbaf6644ed5d412e768ae8bb9da468234f908d3b4af0bd8e20619a154c5cd8f2d6cc8469e637c590795749d06fb22368498b715e36c3c8df21437c5cc688df2346446d2ba489aa2a627c30c5185fcb397b66466575175645534cc5aca983e4618be86f20442b321771e4428cc8b530d715fc33aa9b221f23b4a34ec2e2bf9914bce906f8645753b4a910a2451116717b44466c9986fd572c68b8cd97f2ce9dafa4bc15e9d89dab62ced5aee38219b36d790ea2ee27d7d1752c69783ccd71d637c8d0f333c7686791726612f3ccd11be0813323c9da5287691725e56cf963d39)
(br 118
(br 84
(k 7 13 0x19ed58998998c35ac66c8f95b33c6852f15b25ebb867b223366b45e4c798d1f53aa7159136adf8665ff1d56458b0b506189b2b6ffb7e644dab4218f664e8ae6a9aea2fe13b2345fcdb0a53458f1ab0a5664b9afa2ea2bcd5aee2ae0792953b2c65ccad99e9c84e95b0db26c55c36d5344c1b64b8ba9865cd2f1176ac64437c6193a9d8ad92f2bd11)
(br 90
(k 7 15 0x4e8618f22e63727c87f29225e54c8108719e37e3e4b729244837c8926c30cbb85b8df54c204cf1c5750525e10d0aa619ab582748d55cbf8679532b65ad756648908d0528a4986468528528c3235c108d5cc5908d13421c529731fc0b730c439260b2234a50fe44821c9f14a388978adaee4ec57461aa64d8f26a8ab86fb1e2ee978408c35f415e2048d4ec1f23c87108b204cf4e44bc4cc4596e25e18d5255326c5742245193630c30cb74ece9)
(k 8 15 0x1aa26c354970b98fe578a30f92ce638ba82947154c4685788d44430c3099117734a7245fccf99b524e085dd49276d69911e459c26c890bf8f25b8225bf079186b3ad61862bac78aead69d85742dcc32e62c88989b1a15248954c2949786857f2eaa98b98c35ac5753b1c59906597b4cc5cd2f0bd91a9d889344d508d12f11a528be9869c84d826d531990df2053b1494bca53a49d07f13e16b5242763f852449235992745fc9b19922c5cc7d4d0aba29208d1ac619731995745dcbfa92644592745fc5fc5b88d27c63ca996b1771a15fd492ba4e9121990d44694a3c81e59935a524688a519b3720f2d085b83faa61aa4db321a2c8912ba89795d09db326e4b89122040896653b13b17f26c791994bca53a4cd)))
(br 122
(k 7 14 0x1a133a13b2a62766185cd331bc63d170c35acd50619366d93a0f21ae2dc812d43e4678c795308d2a68b88b89993b5fca993619754cb70cc936236a984596ebc8bb8cbaa65fcdf05ecc691a8d846ae6b59aa16e5a922024c9112e6a87ca724685ac54c468de6a8ce975272354f3042aa6354db2742724696e688688469e63e437c8116e17f1d4db175334a9)
(br 106
(br 77
(k 7 13 0x26657416a13a52b321164288d1c454cc79170f918f2a66f846c6192f1bc498b72d599054c9d8b7274234bf96acca6615363cbb9ad0c793b23431eddaa616e36ccdafeccaba448a98978c7aba2762ea0972759954d333a46d8618abaee7b8f215718f4ecbbafe11b31e6f87c9262dc5e45b8c30b74cc499d2a9825cdf36c13b37c9d4441110c31bc4ec93164df23491)
(k 8 14 0x5dcdf4ec54c9d96a25c910b51492442667b93b1e41b66f84896a16a3c9f2528ba03c95e498344610f91e4a511236859cab15336c664f31792ba316634cbad654cbfa7611b29435d6b45c5cc4ba5e2ba4bc5753b5dc9d02953322e3595d07b8c7116488af16a2ba45c458449be4e8999732956b33422c68917049b323445ac498d62d68d82bc910916448b0ccad65eccd98f0c3236a99562d65ec6655716b4ccc797713324cada766f8df86fb1e09db32c78a9b42ae8c78c7aa631a63d7f4cc4ec444d0ababb8d08df97b66430c27d8b55c62cb9b2e33e6fd8d0dfb1abf8898aea76c79775acf70cd16a22eb18999172742d463cb589db226849d344579e6468a98224b51530892762ceb5844aee6193a15627c5ac8b08b2662ee9d9126689d96b0b59122d63c986344a53dc2d617f30c5fd6b2e663d332ee2d69d9ee488db0b98c34bc4ccaeaa62ba5dd3b3a4b7))
(k 7 13 0x16b2fa0aea76458a9a2e15b46cdf3e45ac30cdf3dc45c275333cc6884f85299e2dc4cc684d10a963c4cd6b3cc5ac558b59866faea1332d6345750ba8a54cc8917516e294c31ab332469d601a2448fe528b196e102469e637c8517f25e2761be30c816cc4cd8f0c318f5e4b8b8a1f21711d4b75ac2d461afa0b51be9d8b5a5e12f1363c9861712dd33294e9)))))
(br 189
(br 98
(k 8 14 0x798da688eb0369866f8e907588b9be46b3a1aa4ec18699aa65dc2946a8dc986b586a89d9e63a5950c797756cca85b830cdf1d25d5bf54c30cac8b74cc3a46a9774edad022e61973344f3032acc986408a50c3264df0c33ac74afa4e837ac7af20f2b897d5743ac6f87c854c8130c5b8cc94a5f4e916b22e0a5344a318f1a2a997919eba99a2fa22e47c25d5311f20454d335d42345a8468b54e45495e1d20e9335990bba2e15e9d9534e45fca98c308f33ca958c354355ab1391aa3a5630a51aa5ac74b3204bb1ea99571854cc54d5b0815dd751e4ed)
(br 84
(k 6 12 0x8d30cd13d445c58d1f1330c332e294c7aa6cc814ab3a7209958ca74ec2ea678528bb99b58c8989b45c33d3b0a513e3e59913b33261aae7685b86f8ba18f1da45c6b57754c5dd5b0f34ccb583b5171e633d575d4cd)
(br 70
(k 7 13 0x1022dcd119e7a81026196a6f855cb50af664345110cb13b22eb18618c79772a6658f23444ec2dccb1631993d4d10cb1a2be93a9c9da045d99674df1d63b4cd030ced1be54c8b8d6a66bf85c5331954ec45d1b13c2a663ccc89ece8b886693b03c8b559c9d986cc95d0b3b328dad615319d63d9908d99f186ccad62225ac2ac9d8c3664df0f51bec88b59331771332ac9d9beac9220c36447053b2d609b19a7bae20c35acc785ad8d3b59955cd5)
(k 8 14 0x4ea761e63e42a63e454c9945c9d8a993b2ee619da27cb501da99afea98cd93e63cbb815d2d44b8f2768cc93a8b8ad9770910915fc3a575236a98768aeb1e1dabbaaedf8ae8ba95b2c68b91b3e437c5e4bb8bf98f2ee6f8b52664e85a8619572ee4e9da33a382ababa9d9aa1ea1aa1754cce930c1aa4f85657f2ee61a762a609137c999aa1d24ecc32ac14a244ab9aa8b88b9332ba2b26188115d1534cce93cc112a9854c7913b2a6cc9aa55c1865fd3b2a6749da66805d45911f58ccb54c4f8a9986768e92d45741da2a64d93b13c4884d93b3a454c9d8e92d69e96a2664ecb586193b13b3b41da3c87689b6653313c3b4f509b16b276618f51b6488b995d3a49d3541029d8eb1753b4e083dc890a9b5e5dc1daa993b2c64489e276748913543540f26aa761333556b33a2761336acb19995ace9694cd04299a3d46a891344b7))))
(br 98
(br 203
(k 8 14 0x4d8cca765d4ab93935c45cb58d109913b34446d6b22e2d613b6b4810b7126564d530c5d4bf8ceaa66d93a07116eba8991b6be822c9f334f513311b47c17154d1f36c4e57708daa613954d632d60be9112d45f59130d5b45c15e22c8d9222a64cc8b8b5a364e8498cc9b62455d354df1770c32dc30d2f13b36ceb029d2f1aa4e93306a93a9d84d89d92f2d6489770813e4cd173574e90ba9570cf58ca91391732c68f827ca926c8b09c8e91b4af17506727c204e933422c22c40aea2bcb506b5916c42bcc89aa2764bce90b1a3e4bd7517515b33c7496a11f33d391e4ed)
(br 210
(k 8 14 0x915dd170c8b62354ce99963c5bc5bd630911391aab1aee8f8ae91b5ac57444cb196b63cbc8b5ade236b98b9b3619145d771132e6b8aae18631e30d6f1990f330d6b06b9e64f827d8f0b713eb59aa9981b6c594e356b986d93919e1b6538cd58c3b56b16b1ad36c911732de32a4e96b1950ed6b5631791ab5c4cd3a52f0ccaf256cb186bd5733eb58cc857999356b595b2c6c78bc8ca9ad19563dcf0748790e9665cf5c42041e5cf19955ccf8ab99f2743a4af3cd7f0ed19130a6b563095574614655ad2ba4e8d58911d256caf5dd3b)
(k 8 16 0x1990df4742fe5ccb79752f2664db0e9157664d52743b43b4a10ab3a4cd0d51751d22eaab89db32768664d545c3a46aa663c88d9753322c62eacc9da32a55c999d61992ea6d9be5486d8549be1573546f91a1b42eabe8cc9aa0c33546d9be4e85583c9862dceb08b1261bc47cc316e33c91055c5d4a72f24e8abb326d8ab9aa0a94746a9be2e836c5ac999aa4e9d2de8a98c5874ade2a65bd790b7916b583a58b3b462ca74bc2eac584bd8b5bc1d2c5ace1aa6656b4cc2cec599f0f31d367d7f4ec2fe9d89db165ad5703b48b0c31da6da5e55c8fae63165ac75aee398bc9ab17512f362c78ed9ab1ad4ec8dafeb1933088a762444ed3319962c4cce959c5d43ad2f5dc63cb383b58f2ceba8669635fc5d57754c0db46d7d0ba8cf66c6aac62c65e53b13b5c422eb1aeeabb220933b43a4990930d1234f315704e9362c68d9be2ae758769533a4c304d9da3a4b70a993b3b4b591b33cb5)))
(br 203
(br 84
(k 6 11 0x45cd71be469ea0992fa6d91d34454c30c25e61aea758459f22ea174df3345cc2649cac62fe2a6b384edaf58c59d390db5ccad863ad6cc85ac6d98b4bcad9335d40c3634d11b61866791f55ced)
(k 8 18 0x32c8daa64ecc30245674ec8b06bcc317f3b53b22e4cc2c662ced2661793b463d7f4ecad831a7b986b5876ae6cc854cc32362ee9d859d3b22c4ec0b661a6622d6b24425c279b6116122b58ed22e7a8a992f2ba2ba9d9d24e9aa0cc8b189d96b66489354ba9da3d430c1864f8f258cba9d62ee3ac2ea9996326c14e9d95b27ce90d511256c7a8eb13b3a4ba91b6440794cc224a9b322367a9aa25e46cf90c325e759962ee4cc46c244c79534cc5ac26cc34ecd53dccd0244f71ea468ed19a68830c8d98b54c2253b0c35dc29461ad627658cb58b5a365cc5cd332442ce196b9b16196999630999363166ac22c9d2c665aa60c34bc664baa66b5826d1756c58c63444b329d84583284f16b27c538f2669da19625eb591b2b64eccf09134426cb195b0c34ecd703c844916998d72762ea669d61ee22c30c591771126d4b3aba12e33422d734bc17f26cd51731ae30c244cd22d333a4b5))
(k 7 13 0x332b988bac6adb1e3b60d558ccb272674dd973356bb8cc8cc9962eed58489aa156748db1bd30a63c3b53109d5cd6f067b16354654d59d20ed6acb79961aa2a4db1d6b1a5e31e04e9635bc3a5ab30c3b5734bc8dad62b60c33a467c7b95d3543a4cc9dab586a8ed5bd3304f91d25e3dccfad658c2d46b8cf8973542d4769d22e2204cf99abf82b67499a354574cf0ce99a3a5ab0489aa2d4f75dd3b))))))))
(br 170
(br 90
(br 175
(br 118
(br 186
(br 204
(k 8 15 0xe119a598b18449be2cce30e919b354354e30e91aa6f8cd26c58c21c5ad632cccf0c68c729425cb189d2dc33625c558de634870389124d99619a3ac4d98a031c8f30c528eb0c321c4d8e218e15630cc51961964d8f20cd08726c638f89ab30dad04db42f286b43a4c7b566fdcd714891342b6e68448cb08930c9b0658b72251f1630b33346288d9be1aa0b25b88732c58ccf0cf16347cc30df56c1366fb7e378734cb1ab30c6791f5cc3b66ada137e3926fcf09d96b58d2840cd26cc31760c3334c51532b66f8548478f24f45ad2f31c2045b8c689b21c54cab12f274cb0cda3e2d69799e7a8df973061b5eb198f1e536ad98df92f5acc983b6be9b512f634224f8b9ad795b2e6d5873446d8d1cd5cca10598a1152439131c45cc7a8f213e3e4979021133e458cc323a3365ad2f224cf15b15b64c4bd634f5b9)
(k 7 13 0x3a418654cbf9d2d88b6865b62408bf8dfadad0854c32c63c9b372b68f255c3365b5b91d29c8d08659022ae50b927c99106b4679536856d362644ab9523623b66c47915237230cb9b92392c88638c33a58506790e35e63c6ad9b075a86ab8c8af6378389b10f2748356df96b39ad78cb98f6c46d4d09b155c30ce922571))
(br 177
(k 7 15 0xbf89db226844ed7d30a0a4865b325283c8cb1b113d6e4d69124d86589b284d53341b12a58d1af7046c431a25c6e4c5986d89c12e65adaf614644615b1272d68e0ada052b56658b704d9962dce30d8b1a5d86a99a23e19635452b56618b586ab1a6786a93931d994bc18a0e2678438b70b733ccb0cf54db109b15332c67a2205291b38cb719e2ec2da664cf2cc66c9b355130930a508b21c4986148f26c6f89730c6e46196e31ce9)
(br 141
(k 8 12 0x4491a26cd51ea09b234d89be09d1ea334c70d530c354df59c08b1fccb03f9ab32cb30cb2ec32c3555733431a5dccb14226cdf19e4385285b4d88638895c4665391c4a998633418e7c86393e3146a95317f13e54c629be12e61936748d683556d2bad097d1db342c28c2b721323a46186f86f8cb1fc5b89b35437d5306f13267b321ad3721b95ac142d0afecc9aac683e2332ab8debf96b1856e46e4378dcb5a7057d0cf5cc5fc54d9933e196c293612218633c711853a58d6c513)
(br 213
(k 7 13 0x1d232c21cd8826cc718674821cd532c2a6638d09aa30c54ca39969e86186191e20c1ea679561065b8e304f0fe47ccb17618663ace3c8d89ad1d22e618631a62ccb275990e289d524684c5ace6b432c2957366474afa13ac8a5e1861aa668b38a391f32c316b394226c8709d99e32c618cd67c10eb38c308732c6ab2215332c574cd0d528e61a7a33218d33c664be99630c7117319626c870cb1761aa32cc32752f0bf9861a530d2f3a48b)
(k 8 15 0x899be09b25e618b33540f23f83c92f2dc47c9790e6583c8cb31c28656cc73a42cc6589c9863541c421c8f9962ec7188f8438b3634cf0712762944d85998619e439aa97856ca999630c1bccf4f416e30c4399638d130dc83f9420cb26c5b9126a99a09b0712cc508618a13552f17310e1ac0e22844ca5e2e9960d61866a8354c326c4bc6e54732d132740c34f48b08b13616661afe54c26cc73a41530c36c423e5ba5e21ccb18a18b36255c898de678e21423624bc44c9793647ccb18a4c8d892f31c1fc21c458678fe5082d62d9425b8bb0871c127c558bb26c13c30ccf04f21c0de8988708751c8f8fe2262f69eaae6585ec9b31cd507199e1862944bca99366586198a25e63a721aa157694c317631ce91e599)))))
(br 174
(k 8 14 0x7c8e29b1385671993623e5130be9c27b8be8f91867486c4e10e130c3a4b708d33d3d0a3afe1c2be817f1bcb99c1214e171411ad08e916eec8468715a13847487096ed899a0b59ee1ee5b9850b711330ac78e958c850e944464c65cc998554cc5862cf755cb5862d6b1575dc38d9330a8db4231a30a5dcab99368470b8232663464da10bfba23425adb1615490e317b31618f316d8a767b8d2831ee7a76d89d234264c3a58b46d710abb165c4c283a48996724dc51932e2326e28a99635fc39e9d9d25b87b84ecf76344ed670d0b1a898c71d2b5810acdafe1ad5fcb8b26a389d84d87090a35a5089dace6693d1d203c96e718df44c714d795735626c26cb89736c44ed6b3dd8f664d5)
(br 139
(k 8 15 0xbe93d11a1535d4b713d264d716b2a604b936d5ac633e2c625ccf936cd826ccd1914f57b1752eead8a38bdaa609b32ebaac666c332d88d09b93322757556c6641c48b18531a6649d2c6c5986061b36b18abb165acb30871995b48e8be8d0b565d46c4bab0a9e85d59b3162ea5b4beb5658d9114327acf8adace6b9c2061a262f69e98d2c64e84f42fead843ace6a86aa264eb3214a6687c96b05089f5acd51862ac54ccb09b28ebd8cbab62ce66cbd95b087136708cb15622621cc32742c6cb95b335750c31992da362bea421b93e5750d110e6a8548851861366a99a8d9be05984f57531c5d4d71ece111a24c4c858ccd0791327c94a2ac3846b9631a25b859d6d0cfb9a2fe5edad1852f61aebfa7a28e67d6d6645accf8d294716663d9922c38437c9b16e2d6598cfb1eba867c9b07f2ec5bac60a122c97026c9f3351b354e3)
(br 181
(br 99
(k 6 9 0x1f21f2da8ccb360cd66d8d17d13a30ab1852b32978678a1b361c6659671861c23e43851d1714bdb55d4336a18bf9850cbb1aa1ac635c619ee1c633c6187b9aa3a51b)
(k 8 15 0x31e5ecc586c58f5d42fe5c4c79aab697d0384d531e62cbe88d334704d78bab6a51c354ecb568e86acd50e963cba97d5b5990d0a7a30d8513d09e8cbaead89850cd684cc9aa11b354d89750694d519a7186a97537c758719c2cca3a17538431e5fd991a55c4344224e30e3385a119931ee09aab690a1d26ac3dc8d88d065ce0b3e5fc1f44eb56978bfa7633e1eed588d46cd57445d474afa3823e4c291b1ab59c16746c5fd2f6ac55c59dab764bab32d08664cf1cb38419a70ae60cb72c44d73354da8cc9571573d4c30d51ea8db62c681c238afa2fa33c70aea1c237c3e5751d262833d8b2ce3565cc50d9f63cd50e92ea0d08b762cd510a3a439abeaeacc8748c79aa5f4baada668be8baace63c1aa18670a5e51d854f463cb388db0a08d92244c97846b9230aba9aa1aa112468b715266844c1f4509ee6a86a9be7c8b3897aea708384ba9aad88d58cd3a599635b9))
(br 111
(k 8 13 0x30c678384f70a9b323e57502dacf9264d8ba9566a8cf50c5d547089b323a4332b697d18b5c4c29ee9d85d45b5211ee6191d19e3326687c9d212135abf83dc9d6144857118b0916b438a7bb3e33289ada2daba9aa8d8bd8b697d56c18d35a6aa7a0c356d750c344c7493a28619e51d7b19917150d3b09b62cf707498a6343a430d7533471430c68aea8e83782957f2e26442257547426ccd0a4b42c69aa1a118a668ba8cd2fac699e8db7e0cf4ec6a856d530334cf4ed630d551c4318d2ea18528e6aa7a17f2ea5f4c344c384e92740dab1abb82257162c67d852fa9d9470e150cf702644e8c51ee618e95f4c686799a19e8e8c68448911756349311d51c634489212ea52851c9b334d546db1)
(k 7 12 0x5b8cd31435ac288eb320593558d04ed3d1c57d17d35aba9c21c21c40cb1c47149b29458c658a997f136e296e30a19626d4968461547354f705b83aafa2242dca53345f58d1712763325c4c2a8e1c2bea7a7486682dc8d17d2764f4810992eaa39ae13a31a5f48d384f511d08b35c7a8eb063ada1912ead8a3a5f52f2421b1474950a386b8cc9b12941f44e922c69aa13b2945b9755b4be9ee0c71666c4e1334d1))))))
(br 185
(br 161
(k 8 13 0x5bb3e33e558558b706a8ed2ac58cb73a4af02ecd55acf75dc2ac2bc74b9e58c33e484ba95eb5b1e0e11da8f85d4c763c1562dceb5bd530bb18f19f33463cd747c63caf19b17127d570c7b9e35acf847cab2bcb1aee15363448595316362c7ade798bb854c5dd7135467c6ab1e66866d7d1c5332bc8d68e5b1ed89535d40cd67d8f5accf05b86659f1992e254d8b33c19aca8c59662bcbe98f3cc13e6a8c79c213e292c68d53b41bcd10ed2fa679c64584386695e0d52bc13a579c25dcc70ca98b2ee7099e31663c63d9f2ee719562ea15e678d517519f66418ea498f2bce11993a415ecf98d19f6642bccfb5631ce304f9c633e459eeb58b899906a9c68e81fc629e62d67b99a3626b433438dab524ed2ed2f)
(br 112
(br 151
(k 8 13 0x1a2334872c619562caf3cc344b709f14709f15ec7953334214c59a271842953366195334a391d0cfa3e634ed2dacd99e12e1d2ca8ca98a254c322c3546b46345798e30c9d199147068b3ecc91610638c62ca70e92ccf707490e578a98e7b1eba99a0ccaa6bc97706290a1a26ab2a8e8c78a3b32b695630a19a2ee6195e16d6e5751b90dab3e6186aadacc8ba874838d9f354316354e3335996346accc8ba842b326359f04299a5799e16d18b2da4599a2cc3551d0cbb323558d177095634c33dc1aa634ba99a15e5d44e9da3266656d31d6b)
(k 7 14 0x32acc84f9ee2d2ba8c786a96e30d670e931abfad62da1426a842b620d53628e97d0d15b4f70ed1951cf2facc99a332b69d211d3e42140eb4758f7143b6e7afacc8c7ad21a265c6cd996c466c5b454cb6b9accb72186c2aea2d2372ba88eb325f433257ad63ba37ebeb62b3a8e19935a54c851aa19e2faa3867b1e366a98d111d254142cc8c32a631e54d79085344cd5d430c6fcab0c30cd35a634be956d8855b2ab38458ab3dd1f))
(br 98
(k 7 15 0x5d4c30c32fa3acd71f21ae2faba8d88d697d5d4cd08d156979e631e31ea996f1ad16958c122b1b0a9791b15e0f52c665d2f0915bc57ace25e1e43e4d6902ba861837a5e5182bc61a3e0c2af23d48b2c65d45d4af2da978ab92f0f507130d7528c2a6378dcaea8999e35a6644086b57b05d664cb93e08fad2d69426c4cd3b413e7689905d8ab4bcb71d63cc22c4a89f30ce9)
(br 91
(br 182
(k 7 12 0xa494e28e1f2c795332d7507caea9c9da25e30ce905ac5ac5a58f2a6659daba82255317151c4bd333a4cd1ae3442ee3e85a47d2440772340d44bc592944e8f228e5ac5acf71491f29792265854c71a261d135a6e5991c697851c5758f08b10eb597732cf72246b8bb8a38dc92f54d992e2748978f7344d5)
(k 8 19 0x1ee67cdf8bab1e0b595eb3865a4213a16b2bccd3a473d7551c35a485471d2ad80418b2634f71f2659aa3447a85783e48b0be98f73c3549d15e31aba8b2658164cb5dc1f265b167686182248b354e94bc33d1b0ed47c18e5fcd68c799e2fec68bfb2a46ccb96f54c99876a3e2c6334f307b971334718d119e1c61867b8e9355475ec2ee5ad5b06698d31eb5a660cb63c35489a3a1b144c44d996b432cd69ee07911235c7b9aa66a8e33218f2d62ee1e45ddb91cf63d8535a768488ed6343dd1d0768790fa6a91d3e4cb05486596b614ed33c332659ea0910f7224d53342d6112ca97133431ced3a46881f41642ac791128e9aa0cb58ccc98f063ac65d96b3b4e34bda5))
(k 8 14 0x3d45acf30dc9710cd12f33e7197f664798979d2b58cba8e6a80cf225133549c84bca3b32332a98a9a92ba85d489102244cd12f171354e93b40f754ccf31e19a445470d52a661851cd51a27980af63ccb176768f318635c52431e6cd2f2d6cc8c7b721da63c4bc7bad6c681e5c91cd6657119908918f44ced28ed69aa19e4bcd15b48d0c319e1770a147ccf18e76819e23ea392f3b47c876986ba99a1d60a728c898e318e31e51c6799a7686191f3cd7b03e479ad614e38c744734d6b326e4cd3b57510a31e3b5395b4a9)))))
(br 85
(br 161
(k 8 17 0x62ad6978cb98e2bc2bc678c50449d60f24d8af31d8f074af616b5ed75063ced5d5b75dc33c2bccd37c0cf1c631dad224634ba8e9524908c6b3210e634d116b13d04d9aa66af615e335777041a2718579be5185ed6b31a0ccb363a56b0d5ade336b5b8275d8f06795e15ee0aee11d3446a86a9c637c354e92243f67c1aa768b79771bc3d6c797d2d6c685d87489b16b17cbb87531c9d063c6f3341bc478718baaee3f9aa2ee2eecf83fb9e5bc3799e09b3544bcc79773a4c71e41366f8638c53b43346393b0c71a2b59c20fa2546299e2d619a33c344e15dc3452f38caf1ac44c578a30c53344bc214cd15e7989e8cd13d31c5bc628cf19a27a638de28ce117515e6f90212f65c5b43e4a9aea1535d4bc96d1d26ab1e4b817537c8f99a2ea112334df33c74aee1aa2ee18d334cf146768e965d1b)
(br 163
(br 112
(k 8 14 0x1d610a718419d2cc8428e957422cc307915219b5d41655d0792a4cd26c10e3a44299a4a84088b03f9363c98a13623a0f71d22cadacc84d8e3574d508b0df274669a210e3540595b49b1867b8b392a2ee1aab6a5e1aa6c53d7043545fd671993a47b86fcdf186344bc8d55d41953349f13d32a336be9862da9786287190a8e8ae8bfb32166718d13556b0e91995d4574d54cc3dc474950853349e8c29993a53b1bc0b27487492a0e9314b68d620c214679c6344a3)
(k 8 15 0x17517132c116a991f33ced0cd3ac5c4e923a1aa0bf9ee1dcd532c16b1e4d538c3d4d10759321da8898ad284d8cb1d619a6f8759a2175334e30718b2344d50ba99a28cc51d2cb87a8d119a15e224664f707716633271838c7b99b1ec9b1e43dc1c62c8de224689226a86583329e9366a8c51ea4c8164d508519a37c9b186314e90579da3dc354e9191275110cb038d9f1be5487f0ed2dc7499a16e678549a20ed99a28ced0c33a47598a1a21ee1c63b47926c26cbc9d26aaeabd8334c30e333c0f2658dc9ad0d699adf832d9921d753b430ce90eb19e628cc8613222145fc6584f8b738c1fc3b89b11e13663ce370431e7b863c9b1c65b8de1c6136294cb3b40b25b89b3a4790bf832c591bd992ba488b48574b89ee44da516b2fed0844d7f2f626d990b703dd696b49b5d4274e9322449aa0f35d421cd53456d))
(br 151
(k 8 14 0x6557717f5e53b13b5c444431ac59c22dd6f0e103c9c21aa6693d0e12a46f1126345bad60b75bc18d19a475535d454cc5ade0c34ec4ed8d5dce173c5ac5bc10a8e8d50ba10a66830d854f56b0619163dd53385c10689d60cd1aa19eb5b1a111634c306aaee19abc97f19b5bcb384189b54dc11467086688e8bab1a708d538c4f414a2dcb5b1a30ccd3a597031eba9a2798e30bfa762a60d6a66668d163d75066b8ab59c22769c84d8d11991534cc689c20d630d6b16b3e44ccb59ee2d62ea1c27b8d62bc54c9b38cd504eafe13aa98c50cc8de0deb58524a5634cd3a56d)
(br 153
(k 8 13 0x3a6cdb262de18a57ace16d5c57f1750469da38c5d4cd18a2fa618d559d1717d0749862dc15c28c9f074986378b773c4284e9362ce2bd8d5fd3b03147095ed58384f962cc98d517b4ec3e44ecaf0e137c4f837d3b3557f1755bd8f0668638669bebab1e09d37d670e119a29263c31c618d6ba8950ed1c238c6f9461be314e95fc3a4ba8eb5bc3842dc61afe7baa60e321418a768d599a0d52bd8d045afe2bd6d19f274e90e30ae9c26a81e4af32c3a4709861aa30cc70af37d670d50748459c66aada8982bcb68e10b695ed7ace153384549be33e15eb6b1e18e18d2bcd78c6b3ed58df2d2cb8a9adeba81d25d4e133415d32c7d0df2242dc8f354384c33dd6b)
(br 157
(k 8 14 0x9d64c19ec995e13e2f67c874ada2da6a98d5ac1c2b58cf16b354f707baf25a433d6d54c1aa6686695e15e35426cc318a37ce90d516b5b470826cd29c2d89eebb86a8cd025d8f354f71860cd5dc7b99e1ee15e33d7718f6356b65c37c1acc30dbb661c2bd88e96e5b43a5cf0e93146f0e31be3546290a15e32e5b4a304e9c230c628b73a5770cd1be30c9b16b0d5334b6b1abf89c8d116e1ee6783d4cf19a3441c6bf8bf98b31eb59aa07f3346195d3a56d11b2da5483d4cf0599c66a8719a230d9705799e6286e48f0f737cbb80e257aee0af164df28c19eae8df2140fe6783895e37c2bcc31161864e8679ee378598cd0c79ee718519a22558d38567)
(k 8 17 0xbfaf6ba837c7198b32228c204cd10e30d755b4cb831ced0ed334334e307a9753b47199e3c81daba8638cf63d6d0cf0e91c633d6d5fc0cf3b4748ba9aab6ade898678a4afe63c18689ade458bf9ee1972da3856709d4841366a99a10e458439ee0d55b41e45184d8cb5b4ed0951ee21c37ccd0cd1dac6876986708708669da136c78c8aeebdaea8f8136669da23e0cd47ced32c688659131aa678659ea19a3661eebbaf62ea33426cd55b4df0c53a51b))))))
(br 205
(br 112
(br 157
(k 8 15 0x13922209330ce9074afe2ba6c4cf25e186574d8a7a1865742e8ae92f1e44a8aeace6284d8cf3dc3dcd11912d258c735990a49d2bc95d0bbabad899a378cc817f1ec4f99a538d538c4f45fdb51b54bc4b8c7aba5984f8b337c23c4b89f09996637986ed86a86a9113dc4bc5d12a3629e8529b118f354cd63430c2726284f9864e82cc408de2ba4299e0b39e65989c87118d214cf08f19e6191638a139315992da13e1bce91a210a6689c91106f3a4c32bc33c26cdf1a27b94615d3a44a8b49792fa5b4b19472ae222ae9ee37e6c5671694f4d7)
(br 117
(k 6 12 0x1755ac5d58f17517533422c21454aea4f8d106657f2ae1bedcaea2ba7496f30d4717513e1bea38a3adea98335470a4aea61a3e0b34c427d471b516b27cc71460f6578970cd3445b45ac7b3152f)
(br 69
(k 8 14 0x3342cc25e1695bd332865798a10e688599aa798bf8ba8ad8de26c5acbab72a38adade2722eab58baa8e998cc8a388f45d570b688f5bcbfaa62a619aa3a3e6189887b03791e215171aa24c355470ae8429312ba66ad61aaa989e8378a33354727c4bcd138c58c366a386ad4756c2da73d5762c55d631bca98b59634bc28c668b6a5e47458d5d15d54c6cd472141bc58c5d4664beaae58c6f63c2159f50c2cee08a18de2c65d4cd47c1975ad2f0655af2ce97841a3eb18c596b55c31eb599f2c62faaba86c699e28e59c0a32049d0a93328e8c2a7a5257514704923a51c9eaead887b8c32ba09b3dd4714759c51caea7a6a84f54317f169614baa8e888998c33a4d7)
(br 61
(k 8 17 0x8f8c31ee18e25e5f51f12f06f38d7717d30cab8cf16f17d25e59d1f0888cf5d55745d631571632ea5e58f038d4967d770ed33e3327057d01025799e5197963d7b50c2c64c41f2978a31ae4b93627aae84d986a98bb8b697d0cd5e58f1632ea27c518ae9be0f258ccf040aea4f4b39ae0792046c55d27a31e6695e2ce28c9745c5f433d6747c59c5dc888b39112eabea2e61ab631e2eaad8baaa61535d47b8af5fc31e54d755bc5bd2f4cc0d138d9f03349ea2e56d9f08305316f20c634e367d2f31c27c4744bced0b1aea6693d31c25eb196616638c689ee2666f84f4c72bc3358d6d450c3323359f1b533eb38b1a7a1667bb821b550d8d33c33c33ca70cf2bc33cb30c7963334e34c42ce8b8a1a7a6b84cc4f4d756c3a5991ee58cab89eaa6ae83797530d6b)
(k 8 14 0x35d3d1d20e333451b322de186be8b6aee186524bb9ae17733c664dc98635d475d4166a39430599ae3cc6393a31619e438d766427c5dcb309f35c498a192f31c106a389325e67aea2ea1773dcba8dc8dea3986b58a18638b34bc45d5b066a3e61ac616333c33cb30b335c5d42cd2f31c498c598633ea1845c38c9f03793d27cd703e4af1bccf11731c830cf18e4986791719f51c38caf06795e15ea389d37c6b94616b6e445cc70de1996e455ccc8379463a4b68d59b967dcf51cc356c31c4ccc35ec4b0791be27a2bc0dea39661ee6f9aa0ea31a4f84f8a38de3c80de6fa2e4bd630a38df1bcaf06e57b51cf70b33cccd1110cd0beaeab1a3e54c2debea660de66421c47c4f8f21bd7514627413a5b57b3dd4730c2226197703b57527c27d3d07530d1707693e9783c93d2a625c2752f2945d4748c324cc70f313e0de294bea3e4cc5f44746657d2a6baa2e1d25d42feaea661d22de9e97554d4735c9b)))))
(br 161
(br 121
(k 7 14 0x5c5570d725c0d525cbb19e2e25acd70c758c204af63cbb87b98f06bb1ead8978ab8f725e67820d772bc33c57b1e9d8316ab99e2da5e4d722c35457936e582bccf0e933463cbb9aeda807924c1e4851da27ac79366a83d8bb3442946389f334578c78b59162ee63c9b35c678679751d21366a8ad8ccad66b8d115b1da5acc720d9f)
(k 8 15 0x3353b2366f8d10bb8ba10628c459020f62ec5f48b0bb05d20d6b126cf9ea03db3e668234cd46ce3020d6b18f2764db3e27a25e2ea5e4b6b1e5ad9f38c67c5dc6653b12f25cb894a5acf702f2bba5ecf96b3a465cab8bc9a15dc242bb9263a51b35431a688e944425e6383d5c11112a4cf0a91756b41d2638cd2eaa48d683ca922a4cf67c23eb885d4cf19abb8b8957175146bba2e54d1b04bd6315e2c62bc7b2362361ed7506f22c5dcab946678bb18a0cf0ba7a8a1334813b419a0f63a4ed31c6887b822ecf98e4d84d8892ecd50112ba9022ea314598aa18f1bc8b0cd46ced33c5d4122b69aa25e528cf0cf25e5d51d38c33e33eadaea2ea6d4cf93619e21c748cd46c5dcf737cf9))
(br 98
(k 8 15 0x174518c313211a2da6191d0b3aa623ac797d27689858c578de30ccd0af2ea264a3061946889be2ea758dc9113a4264619f21ea3ac5d4cd0cd3a46782056d35cf303829c99e3c8cd0c33a446ca303c93244433d391131743cc4d94633418ed59af1635b52f09912627c519d22382785d15318e748a325c2843e4a31d21be12e618930a30e244ccf2a424c24c5199e3c87a9130cb76c284cd20575040a220f236a9c859d3928c898e96644e49791136225e74b5636a25c33d4715326635a356c2999372a395730c0f66e4ab9863bab690219e32c51cc31d60f24daf6ba8c78ab9b159c2652f1b1335631bced)
(br 182
(br 77
(k 7 14 0x2ea7999a14a748749f20f91e4ba8f71d233e9785d56951c67c4ed571535fc55c9d92f2a6c781f2e89cd5d42257f25e1c674a8ecc84b95d18625e49844a8e15324d49244d5038c7918e1be61865821cdf30c715d42265fc54d2f147334890a993b2266195d28e4bc791dd38a6e5691226a85192f4e46e46a83c851b72618c73a4ed)
(k 8 18 0x33c7b83565a4cb1c619a6f8bb0cd31ced1ae1ea1e4524409da1ea292769126787c9a2ba8659b9028d3b33c689ea9c821ced18e19a798d73a42441794ec912d654d1b0a4922ae87b92e122a38b88c227659ca984ba5e14abf8bf92f33eb586784299637c6ba8ecc8a388915d24468ad26a833ced1861c63cc2cced0cd3e42266787c81a9da0f638c46cb31166799adc86e4ed30c294d69c516b1dadca921ae1867c8619da7aaea214a90598b59ee2d6659aa30c354f303d5390a55d4cf1860a321c899961966a9da0f70f7294d534431c798a39ae748e21660a33b4979962c659cc88768ccb7e7a99e1e633cd107b86e46f38c6b85fc97b32a48f20a56e46654907924c4bc9722420c164a4996113524d7244689aa091091344d52148d))
(k 8 16 0x13e27a37c4c88d3d411b05d38d75334cf08d9be334f90cd0d68cf51d750cf58c58c3c98e17733c5dcc746c31a47d752221be5986f936619da1576440f2334ed057aba19e8d8c328e598ca96b3dc3342453b17f44c579c66a8618a49da3344ec769aa0cf55d6b76432c2ccd54443cc679a21a21534f432ca33b5390ed2760af2ea31ced19a8b89d94706b5475d4639da4f84cc23d473a4b7851d750379464e84e9ee6f9860cd3b44cce93cc5fc8983a4baaa69996307b9755e47059108e93d35aba97f6642747b9221ad664e951c51d1f0bf9129d8c891f27651c51d9955cd526c23a7c8a98f9334334f30df30c4f46186188992267827d470898f6678c3334ed2a57b)))))
(br 215
(br 55
(br 161
(k 8 14 0x6a9c6067a76bdaae0f62a60c719ea9af63ac4bc7b8cd19e9dbc20cd3ac5d4e313b33c4ecca9eee58c586f98a31c644c69950856c42bc7b9d266b6a19e1c66a86a9953dc342ba8a9b62668768d53a51b5dc3dc5f466b3231cbb8784daaeecaad615e54cd99770d10eb5dcd9875aa65b8bb98b5ac2d6c599eb7847c354e37840cd2c6bb8ccad63426fd6d785e906abc23e85ac7598e5dc6a9571772bdcb1632d6071aea358811f44599e1d22ea2d69e9c218a6f81c63b46b5ec9d96b33c116748bb95e58c644cc867b42ba8634856c4cd6d45ac5acd54cc3444ece31d637c3acc512f0f358cc725d8f)
(br 112
(k 8 15 0x2ee3ac0b763dab18f62c136d5aee97ac6316ab9470d0afe332c28ccb4a19a4f4749676543ac63868827c6b354639c60b1adac785d51d665b50f73566181acc717738d674bc35457863a5e28eb397545c63cc599955d6b08b8cf1865acc7aaebd84bceb0eb63c1aa3a4ae8cd5fc335950af1d6c78ccaea5f56b16b5bc5bcc792f62c0d52eab68bab1eb5af6998428c2a7a31ec889eb5a5dc31ebc97d30a30ac88be86d58f6b5993a462c63d7b0bdb7e3e48e8c35ac5ad470c89d234ad8aee7b88e84099a3145fcb587baee61a5e2da2f66b5991b15f41c6bf9b1644c28d09b11b15f58d06b95e1266ccdf1c6366598cf16e6c58f59d3b)
(br 189
(k 7 11 0x19e2d62ee37c67a2e30c45cf355c19e3cd5763c5bc6656b31e9988887699e3a437c7498a18f3a42dd7f38a6687b9a29d86f8b89bf099b32d69855fc46c45c999b95d59113d1d25d58d0ba9da8f84eade1916ac5ad991be1be5ad6308999eba86592e1963acc763d53)
(k 8 17 0xbf9953162c62c63dcd5a5ebb96f0e30f315d5fccc98551c9e8e95ac33c66a761632665acc5aea1752dc798a99867587593212f3b4c5a721863b4e909da2625ec5818e9791f63cbb93b58c1e56b12a4843cccd1572661da2753b3a5a53142a6678768e20548a532c8d99e1963aca39ad31e4ccc59e619e66479ad619a0ea629861a21366f9f231e1f2b198b2ee1bf6643e4d6b16a98cca9276aea0b71da112798c3136668798665b930cc53a4644356b39571674ccb1b1e0cf356dcafa9c8a991b17f1994cc9791b5ac2fecc99151c658a99771775ac5ac684cd3160f9685130cb4bd7f0bfaa64bd8d026657996bf89992f5ac62d5763c55c30d2f6448d0ccad607c863ced224a532c1e4e31d2a998b2dc5fcc59771752de061a5e999ab62c1e4c5afe46d5317f31e3cc63d2f58c9b3556d))))
(br 45
(br 161
(k 7 11 0x10e5b9e61d6978f71c616e314e10c537c3a413e758e30f737ce107b13e2ea4381eceb22c8d9da0a511a4384088f2cc6349f3cc1f4da8ba90246c748f72dccd0e31532ee0a53dd3b09f5acdf0cab3e63c4b863d8d4ec3dd6b2ec1c64b96e6a8a984db1e236bb83ddb55ac5ac1cd17070ac65dc3b4eb4bc7b1771632ee5f56b24c5aca987baee17d5ad2f16b63cb70b70e62deb18eb3ccc7)
(br 112
(k 8 12 0x71a5e2ea32a97b1651c1c697830c67a5ec58978df1d64daa60df18b30d534cc1915dc7998f55c27463d7554c63d335ec6d4618c7030cf72cc33d63332e08ba92f08b6d5170eb17733c7b8359861e65dcb351c28e9e8e91ee6b827cc30ba90a6f8ba8f72cc6ba66b5813e619e60c79eeab99719917963cc2a8e136bf9ae25e63d6306b93e6d497aee1c61e6478d718627c63c2349f3dc5dcdf25eed8678bb96330c444f712f1744a8b1a7a2c66c4cd6353b)
(br 182
(k 8 14 0x224cf0b71023b4710658eb6845b86f86299e1d65b8f363c54d770eb266a38342ccaa631ed69491ad18b5dcc799e76837cc7aa634267ad62f662c679770cc8d733d6b0619d61f26faa6dcaea26631e978768cf4ec6e57d4e431425e51cb5afe18aa99f2136314f30c53b4e907b9965acc58831c63446353b1ae1e625e5b84bcb730c28e5b91e1124389f02dd534bc9d8b195763db926c4bc59d3b0e354c2fe9da8e2364bc428bf9473cd6b0b31ae38c4daee0df54c46d6b6e47f0c79224ec68897ac637258c79ad61e64e82244f99a5ad1b09b1c613621c618cf2246b8f22ae5ac5ad3b25e2d6a3835d6b4ccf7234d5)
(k 8 15 0x133236a39770b70c716ecc8a39ee16e8dad62d65dc97b160758e34bc6691b5dc1c63968f96ec7897ad6b18b18a397f2dc58d8d0b71eebba760768df30c4bceb07696e8daa64cc3ac6b9771860cb3b4758e91ae5bad617747cc796b58c2d6978bb98ac58a387597731646d53061aa6b19360c69aa25e718749ae5b84f8c530c3b4718f733c13e619369d830ceb1be38c37ccf0baad619a8d98b3b463ca9ac61da38d3b2a59706a88f99e2ee44ce58c7ad68b88b98609b1864f8cf3cd570df13e13e7984f98613ec7a6608f63cbb89c99e1761066789b3cc4f8c31db1c65b8df9ad2eec6a7618633c344354cd3cc5bc645772267684eccf38c5bce90634cf1ec37c9f19619e798b70f326d8f54d7b))))
(br 75
(k 8 17 0x34463c6aa3eb188faae2ce999e6316316ba97f1cb0b88c35d5570af1e62eaabb1ebd9330abaf646d6745c1da6541967698a18623e759c25b45b57d58c32d330f762c655434bc0eb4bcd11c623a0955f42551130ce10c295d4f430d2f17b3dc3dd713543ac6f98a2c665c21d670e163c5b4f335d3b089865db159c7ba763ac6586584d84d9e6bfa662ce18abfa36a386a87498a0d0aeabf8c9af258cc78bab161d24bd6d2ce708c5a861be2eac791f5ec1da658df1753442dc438e93545c4b697b30c8919712f32e59c4f58f6ac65cc997f2c6758b1af61133b51b7043a41363549d96e708eb18f38c59c8984d9aa21cdf0e92262543a4cb936618d1065ced4bccb63451c2c6cbb1e1aa3a56d35d53)
(br 161
(k 7 13 0x1531771ec4f44bc9e8d6b589b17b1712ee1dabd88993d5adb50fa6783b49f3ac54cbb92f3a413e33c33d775aca99be19e25e7084792f10e33cf30f32dcd10439da15e21c639e61e670454c79b1a4f86f8ed07b17463437c57b6a5288138446c4096e0895d4cf3344ecca933117063b32b58799660fa67867a762ec2ee63d6b31a4ecaf1ac5dc8b8b746cd5)
(br 112
(k 7 12 0x23c5d49f1be19a578b718d1be2cc5b8af3545ac9d9ae2fa276a99932de2a60d75dd3b58c5b4be83cc63b0a63d3d18f3356b09daae54c8faf6f485d5531535dc758978978d74746693d5ac2aebb9172d62eaa9af617733c634cd1ae9db6a0b722e2ee679531c14bd6b07695d362c685accf1772da579ae9dace2d654c9789785d56b0855ec9f1ee2765799a175334d109f15e6345bc9b35413eb593b35d33)
(k 8 14 0xcb3e427ccd1770e31766ec664b1ad630a63c205776ac5ad934bc38c798caaeea383b4cf19a2c66aa760ed1aaa3ade0e318e35d6b11f25e64c6e4bb953326a39962d68d8769532d6b183a4d71c615d354f74ed972dc0c72667693e45c2bc54c2bc8d1ec63c4693e6a8598cb18e2bcf31572d66784ec7bb1e276bb96f2ce31eb191f2dd7b0e9079122164309aa0f927c528a399e13e4ec7984fad62dcd51263f86695205499a33c65aea1632cec793b4e46a8639d2768a9876a720a53342945b99e19e5dc5ad473b5750b71da748a996b0a9a365b9aadc8d58e91f24e57d0579aa1aa58d2f0e31ae1aa67a2648455ca39ee112524cd02c8d1354852356d))))))
(br 225
(br 65
(br 189
(k 7 12 0xe11c68b87699627c7987b8cb2dc11a09b3b43dce10e13a49f51c9d87496e1473a42bd751ee7999a11709f54c13a3dc9b15ea39be1473cd1f06fa2e19679ade23e5bcb706f87995ea38b7179574658970a3aea55cf763cd505dc6b50cb39471675ac9d8578abb6615e9d857ace44d990df96f50cb5b5618f2eeab9ee2f228615ebcb1e5dc19750d776fc50d6b5d4cf)
(br 161
(k 7 11 0x2bc8b846cd554cdf04b8b3354f30f33ac5dc7996e1d65d89d92f0eb27c2bcf315346c5c4b70579e637c8133426c384b593e31e9d8cf97745c3847496e35663c5acc7b3e799ae0b68fa2eeda8c6aea6656b0abb1e67ccb867d8f5ac3dd774ec33e3e47d56ccf)
(k 8 14 0x9f3341795ad4711b1ab236578f75dcc78d5ade0baaee67833d5b54c9985bd330ed54ccb15b23e8d867c7b99e15ec78bba5e9db2e5b85b8cf1da2d654c14a669f233c56c63d6b2a637c5d84099e76aea19e63d3904d8449e6669d22e251c24d5312f5ac7986f11b0debb856c9dad254c9b16b0591f2a384f92e5743dcd12dc47c3cc9d1161222752f15e3767b91a6aada2de2ea1be19951caf16e6a8718df3344bcba99e16612f33caf0cf38c2bcdf16eb38475671474f4ba9aeb582744d9be1be4f835d770d75acaf14738c67c8f96e11f2eeb399ead8978a399a7582dc579aa1162bc7b99a31e59c5dd9735c5dcbc96b18532e6341c56d59ccf4ece1)))
(br 75
(k 8 14 0x579572862b62fe1915f57b0f962d570e12f6b3a2e2423225ec30d7132e0f75ec3dcb76b4384658eb1d2d98898e91aab6afe1be65c6cd7f59d5301b11bd8b36667d6737c6c4af4ec2f2ad82facbab664c0d6c9af6326cf95e0baafaad8758852761868d8a9936c98908c30c328c30ce909b3dd7b37c54c64c5d59f56cbd8ba97b3551f07485c4d526d3317554c37e27a484af1eeb88df993332d684e87995ecaaf636664c6195346c4f47486a8bd89b13a61b5a1c2beab6bfa8e2a6076996a983457b51d750a9aea1be74a661f222c79a860d7136a38bda860e93ac65aa62a6b393a28e7b8b38f74ec0f63cc1e6bd93664c7593b51c384c58cb59caf63c1863ac32eb6996a9865ace0ed32c276b69aa2767094362d2f)
(br 161
(k 7 11 0xb795335cbb8e30c79be23a6b83b4c55ddb516d2ea1164ed572d65bc5d57733c1f2295753441c2758b597738c344df0df3142ee71838d6b2bc5acb33542d6598b78a763cf318b2f63165ed772d61e6b799e358668f70c7aea2ee579da3146882cccd0b3344f318b2d62d63cd6f0f75dcd713b37c8113b0e30ed1aa6f8d706685e35ccf5dd1b)
(br 112
(k 8 13 0x1bb0518cd5dcb5ab619e56c4f56b62c396adaf60ccabaadace1955fccc8bb99917f0579aa79b1e1d22fe5784d9eecaaf62ea0c359cbbab6332bfb5617b664b783346ec70567355995fd6b51c2eaa3830ccd56c16e61ace8f832a75ade0f62de758598d10b3334e319930a6183326195e2dc30cc6966b3ad69786442bdb15dc63d6b2f631ea3835d8f55c23ac788eb165ec444749b15dc23accaaeda8da8c298b1b5664c6ad6978678c31be30a62cc798d342b585b5a1332ae8688d76c5674ec62c62d6b0b5b16978baade1aa5bc29c5b8b35ac5d4c563c0e95ac97b326b42d674b2a12f3acb38668d55ad8f5fd33)
(br 182
(k 7 13 0x1a231638851cf3322684cc835d3319ed68668d698a6186884d9be7c8cc9a125e19a55cc5862a66c7863cb3b32525533b57508daee18f59d3b19913b6ad7d18f2ee97a720b712f16e30c89136668244c3314e90ba991332a98abb16332bf971177316332bfad62ae26c2d699889aa6aeb1e1a535abd8d585c5792d66fd7b0af07baf64db1ecc9a10b8af23459151c166b58cb1773165fcc34bcd5)
(k 8 15 0x12f356b781ee6a86199a9791b5ac5ac334b5afea38e583a57f30cc584857f5acb7ab60cd63ca392f4ec16e758c313b33c2d65789d37c5dc54d7f2ae356b79673162729d9da2ae276444af12f2fed5866ad666444c9793ad286f83c9867498a36622e65432a67aaebb8ab98663c7996b07b9be5bc678cc88db5a236caafe0a3226678f763c5dcc354c5ac5ad7719955c274718af1eec7a7635a5d46b43b4688c31aae2826dc53dc1366a8f30b738c2bc3349b3b45fc2744d9be618bc9d6ba85b8cd18a74b321715fce286ec7b9aaccb4a07491b334ed1a22f238ccf04d91a38c5987b96e6a85b97930d910c30f721433c9907b96e1d22bc7b9366a84e8af4459551d7b))))))
(br 75
(br 245
(br 151
(k 7 14 0x1532c631e03d98e62afe5b45b56732e2dac586dd6d31665d533b458c2dc9b3a4474759a209e3dc58ce927618b54cb18bf98f4ed6d2866a81db63cbfaa6ba8758d5afeb1835461ac6c5967079b1e3ad6d17f0a362c3558f4ece1)
(k 8 15 0xb3a662c656cb397b47c1915ed432ae56c67d8b15b09558d7f2e20df9be0d8b56ad9c21c2d9afab3a2e0579c2df9570354e14f44f4b7146bf82557f65c3846f86fa7255c4f451afecfa760c515b384b6ace5ec46d930d709e1be3cc6ba4259c1bc6b0d71c64a8d991b28c136378b73a47bafe0f72ce708f317b2ea5fcd51da8faa619756cbd82bd5b1bf3b64cc6c45b5a156d752aecf8ad8ba8c30c53a45d4f75ecdf17b2ea1862a67488737d930c9aea67c54d970d55ed1f0d71952fa6b435c62ae27485b8278e930c6f8a99961e66ba7a2b62e2bda4233e6acf75fd470ca9e610e1c22c6bd868a8654cf30cb1aa384b747c0af17f2fad8b9ead9750d76ac2daba97b0cb6ad5306aaf632cf751c2c6bd8b1aae1f2c5818ad893a1aacc890ac62bd5b18b17b58cb69710bb5d54345c0f32a61ece135c28c7b9a215e3dcd54ed8f))
(k 8 15 0x2ae1daad9631b762c3153b16905fcb74bc7993b58d8f2e20b18a9a265d45d4a33b454ce9315b30baa8e0c35f4354618e3b26a3b7e22e13aa3aae0f3186a393b67c64427c665530ccaa679854cdf1d261b5a1e6355950519a23553b1bf0e94cc3ccaf2363dd715fc3543dd3b1632b68bb1ebd8b181e6c7a5e2fe6ccc7aa6186abb1609f1363cc61a8e35a37d5331ebd8266a9a5e17f5ed473ac55c5fd1717f2f61ae30c57b262f65d59f51c28c9eb1e12263d530d8a8e74ab60d509530d3d0d563c518f718b2ce97a767082745f56306ad531536648ba3aba8708ba9aa9e8799d2c7867d7d0f363c3553b55c3ac5f5630629d6c7a5ea1878c2b626cc31d6c99cb3662b68d9ab0c31d6bda8e12621c30d7f17f27cc787b8ed47d5319f057b62c797f4ec30cb38d10c593b30cd51330ed54ccb4bd97))
(br 161
(k 6 11 0x1571ee2d66f85dc689e63343dc6899e1ae33e7b84fa366a8eb15322e33cdf1f41beb599f0c74bd330bda7a27a678bd97518e768769d231e54cbb9be23a6b842897870aee7486b465ca95dc3e4709a163d75335b5)
(k 8 14 0x638ed0cd27c1d2b595b058ccb614b89330cb56d8f0b593b24419a48ab619a5383b52f3a57709988f92f32c678a73b4484b191b38c22ead93b2c654cf51770d554c999ee25e74b2e5b84ec4ecaf63c56c4cc3553b63cb706ab1e38c2a655d8f3349f13b28e28e8b83553327d9f0659da354152b593e17727d5337c2ce2346d58f1ee9d95728e67af618f3543323a4d52bc3dcb70d537c474669a223e356a38cba766b856cd58d60575ab33d974ec4ec4eca399ebd831eb593b33c5b8e31ae45ace1d61b36547058f32e332c6ad617551c33cdf99f5acc7af632e32ebb8cf8cca5ec68bd98d2f2c7a760c723ed597b54db51531750cd65d6b0c716b2ea6683a56b0cd5d4d50cd1d2ad8baaa6c78c68b5aea9782f66a95e37d674cce1)))))))))
(br 102
(br 116
(br 112
(k 8 14 0x8b362ae8529da2d6574bb94e15d244428a1153204204a537c204b584aafa61818a6190229c2bc186ccad6186ca92a0a5204df16d33a1cf6c5952fa3326c57957547051d996540e35ccd50c6b625284a986116caad60f90915242d6cd840b1e39ecab3245af2199294524cc8b9916275950a55e4a74bc56431aac98f32af08654956e43c854c79644295790a515317531ac792a102d684284e8f2204ca895575b10b696b2e65ecb385b96b5fc529ee1ad1f27bb1e16e31e1954bd732ce31abf9ee45837d492ba1366393a48a66102524142a4879902768ca9b131ab58b596f0d695ec7a66057ad657ce36642e6cc84a93e5bca709d1f22045bd5337d43)
(k 8 14 0x1da14a1da5088512a205430529791da3c8618ae9da508768bd9e630c8126c574cb83c8811952557b2dc28446c186508950f2a393b15357c9b14914a35a6a8f312aa18574950ae92a57cf72dc3906f8d511b3b461abe0d55ac09514eb99ee979772be4ecb70b59e614a274ed0af31e998a719913e6fa86d281d4244d51fc3542cc9d2dc5ec5b9022141fc1fde907f1da0fe6faf61e65b8cc9713dca50bd8f71d4274811331da0ce6184e9be5288526d6d04a98604911e147484af30c8104a98612f15e6194a3c85d42ba3493a998204af30c316999912f630c7918b2de5fc5bd4309f4bc8b3cc27c27cc8ada18e23d530398f25eca53b4c5))
(br 106
(br 72
(k 8 17 0x1ea1da658619c22ba2845654937c30c9507d15328e2fe4d832c7f284ed1470bfb4aaf82d6658fe2956d11750c09b164ed12a5b838c7d136468f207f5ec4d96d37c12a3c9c234a196b68a50850e313b28e6f8b247c8d11f2a6147186a9ada2a6234b6837d7f63d5f26c2841bd5d186708cecc82d67092a0e350cb68b71f44182e6a389d2ba7082c8e31493848d0e10c6b32b9a865091614a0b24689b0a3ada136afb1e38407f6941bd6d70c528b707d2344ccbc9c23b62dc468e163c7901fcae8b73b4cb0db18f31c9b0a13844a93a1ea0de70857cb6ae62e670870aba71916d58af8384a494232c47ad60e130d950e10509c2a48a4ada26c54cf95e411e2853b13654c8f9be13e292292509c226c5ccb717f31eb6a667b85b857d7b2ce136bb96b0df0af9be4dab25cc8d0a98deb6895027c8d57c5b96d32d1b)
(br 112
(k 7 12 0x5a44582e8f252452822d5d0998de30c790ae9664cc6125410e718b99662d62844689d30c4ec2854309b1cd28446a8e6f81424594a2757905bb1a2d6a3abacc82dd5d09b15d2e62bcbaad62d659d3b4cc22d5309d13b254c30b5ae631e99a863d822c8d08d184234574c31e422c8515d2756d)
(k 8 15 0x17b34a0fa2ccb70723322554307686f0392959906f26645c6192a4d8c88b9b3a322d6879947065abe5c46757b45c5ac8b0f35cc3ccc305923e26cbd9dacc8196cc8f757cbdaba4682949b0c30de4a8528fe2dc0b2598af9962543b49b2347b006a769962cc478fe0a532cb70378c30f7574a493a4d826cf71c642827c23e438f71f43b47732c2d66196631e214e30a3aba30c27cc79da2949b2356d0952422a61beafa92242524524df50c63c2d6d0abeae830d3b08551c45d1f1171950ed56437a8e47c63d3b26c1471fced17b0fe6f8a9a2e1eeae8718f718c27646cdf1752f68b87baba4d837d8d10a1daa989d94715d6847f02f8fe8f88f8aeaa65d49b0e55f1750c763c2b2bd96b67c57d1b16b5cd43664164a381beaca8e2b29d9362a61ee46a662e6664bf96b0df3dc5745cd471fc38cae84f8a98b26f936af8378ba97338d431eca1)))
(br 186
(br 182
(k 7 12 0xd10b98ba768a48d10df0f53b41fcd118a408689c24e832c71865b5a1696b46518a2e8798e318b5e45e57b1d45ecc883c9ea1d462cc898a769521473843852f17914764445c998df1745e4c5af632ca90df09b384810658e89c22f2dcaa61c2b5a9219614e709f2344a5)
(br 112
(k 8 14 0xb99da30c31c35a294d16c414e4e9da2fe6ccccaf21866faa60c32541b15f4d11975acbc8ca03093a0c24a969344a709d1522044a8bd96b27c3b55304a8689b9275bf15f21d1d6654709d11d254528cb95315362c6895f22c316149332b9af2e794e35a618085634a538acbad6978428a108e8e31be33d991f2332a4ad606f8ca4e828865254274a51026885088113a0f6529da33254cc7af22a631a5659f19b2a633cb4ae611d255b529d4317d17d37cc789794a0d0a5e3e4a50df1f2beb5e0656bdad18f0beb1e32832af60cad6b8a2ce35666d5318d5ac5ad972f60c25fc519532d2c78f625e1f25f58f0438baa99ad29d33)
(br 84
(k 8 14 0x1d664417450caf93e2e2c89da1da7185285d13e6f87199622e34454cdf06f5acbc868a66bd832e314c30638df5ec3143954c31ac88f91860724fabe7691d07d15f18a768df2043ac71862a2e5e454caf9da2a66f8ba1e61643c8cb0df174a56645ec2f6798a5186758e31431530d46444cd971cc28465cf50ea3149f1330c7a8eed9672ee2e6cf86794614ac6af676876c379775ecaf828d7b54c5ed3337c37c2845ec63d5331451c4d98d2365cd9718d50ced0bd9da718ba3d87183448bafa6d8f30d11c63ac751be4747c88106fb2232ca50df2f21d626cdb17907d33ce31172864ccf317465)
(k 7 12 0xba3b4528408a50cb3b468abe1a237c284ed03c8e6528294791026645d50c17b1e4a51025b85c4a11a21713b45ecc885d2944085290a2554308b93305d3b4a10812549b0ed1a25b8721714cc6197912f1992fab597936c0842e87b02e89b204478f2768be8eb06d1536ec0f40f627dad174f517135a6658f3b42957928412a5a57b14a102c889d344c5))))
(br 66
(k 8 14 0x8d18a2dc0f23e8b691645c3151b0790815ac22c3caba25e8b8bc99514a574a16645748b92209b142cc87c8a52362dc7929c0fa5b85b93b29c29c9b3dcdb04694319c26cf715e28614a4d8f2718102528fe1ee1027c936083244524a70b5b2e7c91a1952ba4684f9b6509be2d612a9d86753b284199474c50c505b23c474955ac5e4a105098b4ed5d22c3321162752f23eb98255b154ca387b854cc7ae6ccaf212f67c25e43b1e0a51f2daa7651c1495cc528b9b1e979533dc2549d5ac6645acbba76ae94e13e63c0cfb1e5396d4bc4f82558f1bcf709514225e539160ca93e4bc61053abad893a0c20ca1ed8f0e322c5296d2bd330a513b28e50ca70c7a764cc57c9d9367b84d88127451c1849d32c31e4d95e0c24584cc50d990a52bc5920c54ca194718f1ee4d88b15e478ca8ca902276714a9947574a137ce1)
(k 8 16 0x17b0a9ade23ebd9360b99c25ed1f6540e15657316d2b2c597b0c51d65bb9e1c2c688d8ca9c20cba366f8629c21eaee28657cbd84085eceb51c1366f8f95f4ac84bc8128e17d2746f3840de314e12ddcf0d10e136c7a8eb15337d1f0b7635c30be9b60df31acc9f23327082444687918a708579f2e783a86f9f213a234e13dd8f0548cc8a908b294e30df29c294a118a3d47b99e3ac3dc6388d8910b73dca731a2be122a987bb1eae83149f0b73dc47d5d22c2a595097b328b83f8659521ee4d9be6d854ca1ad6102ae9333cc13a3dd330f73326f83dd5d3325384e98a2d24582a56b09d37c54cb592f66415325ea493a3dd33294e11759d)))))
(br 106
(br 72
(br 87
(k 8 13 0x2dd6b16732e5fcbb8bb9a226d3b16b1c29982cebb99632e5b832c68afeb691f17726c1a2bb9c2a38c58b68708cab32071255692f2bda8e34a5742749e9c23324bd6d5ac26c574619c228e5ba662de18eb58b4aee25d431bc15d2343a4e116eb5859c74ad6bd8709670e15ac66ca4ada97827d6b2f25b427c5ace12da1c2bcb1e5ec23467aeea185b58f2f631e5b57f12f12a3dd771b10e314213a4ab323456b4ed8d13b3165ac51c31ab397f2d69db2e28e5dda51951da1da9d89daf25ac8f876a66bd8cb87489e96b6658f17b62c33d792d25dd4309d06191aa48951a230a9e9c2ac81a226622cf74bcbd96e0cb4bcbb899b1eb68ef0ed1de33a6557b0d10b4b5677aee332b691f51c63cb5a860611a24e84ea8e26630c952ba15930c8d38573)
(br 123
(k 7 14 0x4796e0ef1125b88f14719957c2be5b93b63431c5bb2e5ec31abb93b3167785b91a1deb68fab582924e8b592a708bd9360570ce21c4f8d59853165ec6f5ac5accb136af86341bccb5ac5dc275732f6a385e451c9d2855316b18d62c28e4eae64a8c58954ec4ec9b3bc11a6589b5b4c304d98e5ec46861ada32c23c5ac234b6ae6978c69735fcb74cc57c5ec4f95f1ac51c51cbba764d82853b3bcdf)
(k 8 16 0x1c63e9330afb32768c313b5dc8f86896d1433a51b2ec0ba9987d12f28645d3d19923e4cd5d11f1594cca19da1de30aaf97316915957c57d732ce2ba0f23a4ed5dc2dc77ad6388af97750c3a454d675b51b31c15926c6b19905f46c44c7f1332a64d89992f384c719c07f57c468b596f097b1ab9a865d86f044b1a5b9161435bc4cc1fc0fe3cab205957c2fe3f96e899da1a27082c8b782c8fe47ced1c24385cd4712f5acef076abe5ac3bd472ee4f99606f26c1daaf87696e27c8f89b32cdb17605bc6f23e708ef21c2be6593e618cb8bcaf62f61da30cef1530ed2dc4bcef0f47117918d1732d6cc8e22664da8630a1ea26c3a4ac9da388c357c266748f50db1d24bc9b1a225e77ada2be2dc2dc74a5e3bc445436942b26197901bcc32556b2ba12a689c2638a1828419c9b1acc30a198e9e8db37c9d)))
(br 78
(br 116
(k 6 12 0x5b8a9a2646c2ba628b316e15d31e5ccaf22626cc74cc2cc4489d844943266638a10f228e4ccb726c30a3c95e7682ba7098a2cc12a7096e0d25291614a2bc99)
(br 61
(k 8 19 0x711421331a41ee5b81a27a8c31beaface2ee9d8e12244cb622ce007a2f8af27668ab2358f72262547107322621c6186f9360fe31c5f11615d3dcb722430c8993208732c578df285990438c30df26c891331a43149904f4af1be3584d8b73dc3dd130ef116439421c268830cef1e64a8921991141127b8e1226ae86d0ef0359de38559222688c2025c378da619432662a64ccc726c1da5b9960da6289e9131865981b43598a0c631ccb0f31de59ace1ee30c08a768c33bca10628ef1421de2f8b71363792a0af30c30cef4ec79068abe2bea996b0c35ec15f30ca13dc234b39e628e19d51d7b05fccaaeea3ad67782ccf31de10e294d150c22e3dca12dd21)
(br 182
(k 8 12 0x15d065a9218435aa4b8235a1846b49b574c89121661ee2be638b59171473b49999613661897966448978c30df1da574891c5990e11121e61bc30c896646583099915ec88659750c26644bd9121c31c62cf3186196778c5b220496841dec686f1e6cc89db2243ace332314db3440d6996768f71de34abca920bc9367b8d6ace1366daba2ba62c4cd7f31e3261b6aeaa611215eaeace31663cc99496b4292bf98f705a132213331c1bcf51a10c75ac2cd4730c2d654ca395f23e659da0ed59c47cb736c51c12f4ccb58fa266b39962d64ecc33dc28eb58ce9861863dd3b16b4bcef66479)
(k 7 11 0x26c628ae96e44c2d6c78d10c737d430e159c1da8f8c32ba5ac3b4ae8c354c3b51357c3bc0de70852abe6199516b070ad6c6af22643843cca518b1bc6d96b3452f07688b1a2778bb0ef1367b8df17f2f657c3dd6b14a61a7619619332ce10971be5983b4cb2dc2bc30cb59962ccef0c315e3846d8f33144ecbd8df26c2be26ccb1b63dc7087b8ef30c1643795e06b30cdf28547))))
(br 144
(k 7 14 0x3bcaf0af634634bb0a1ad69e846d5f14950cdf1a10ef51c8f95357414aaf8a195f264308d114318e30c54cdf28414a30cbb1471475ac5ecb9a86578d10689530af50d8d37c8d041af62dcaf86f95f54c5c4bda869e83c8af93228e62a3acc83c8508f31de578d10b5b3e5cc8b12e0f263874c284f72f66455f46c5743cd4347c2f66f85648d16e3147795e17b18a57ad611ab9a8e18e2be6f8c554c7b0a39434f4e9)
(br 66
(k 7 15 0xc507ba5e528f513d3a4bb04f49511a0ef574c51e47080fa3d98d5ac0dea391f13b1ed5d22e2ba2353328427a474ae8f21c22346106594a3147116b28657416ec6a660613dc8d27a50b320cb08b314795b43d4991d257826c8984dabeae8286508c5665170f3264574e915d1d29983683bc44ad63e97922e5756d31c11a09b51ca193b4f4b32da0a52ee8d96d31cdf)
(k 8 17 0x13e2941e66291a2545dce30c53a444816e30c952664b9ee1061bc4d82dced11a254368bcabaa38b5a8611a3b57715d0b726d3b23e0a12dc32cf308d3144f43792a04d284468c51643145b93633650cbda3ecc89e82846f4741de0b25b942142a18999367686d1320709912262c8be26c2dc9991f32c4791a3d8418c509a2549e9d25782ce63ca38b231ebb91f25e57832c22cc50da23408a658fa5782e8e318a5d89b0ed47ca55b427a186b691709715332c54c9b15f224225433b4a515d22e4a8ae8e928450c4d8e918a4c8768769d21ee3156d4ccc7)))))
(br 118
(br 84
(k 8 12 0x11305099e618679be14a5b8bb0c8aea688b398a18623631d3d068a3651871a2617631cdb2443844ec4ed392d619150d7534433c17cc51e4344678c706199e6285d8c317718659cc746ca30a98c737c718bb06f18e2bccf4f40de67a263d8b38266b3a72688678c51e438c314670618c55d48b0a9947186baa36518718ba98a8985fcafa362a66444faea2a6889b6b680fa67a7a314898235910a9b226289f0a30c514a6d93d5ec9909917430c8d86188999e0db26cc754c37c68a661a21673bd532be528898bd84d0fa29426c5d54c9998a0fa186678a511f3146d8438a3345475d410e36ca9abe31e1675d5534cc344518b398a36d3b4e599)
(k 8 16 0x19411631c578e9244a50bf97529c3898a0e90cb1532866394a708990e12261536640b2cc82c8cb1eca118f196b88578a53e41965e4af07b31c815d42ec639992641332bc658bb09d946678c759c11accab227618ea995f2da2a6cc9b69c85dca315e15e639d2628f207913956436221caca8e10e5653332c54c1023ca8e0f2998a38a398523e3c996065a6650dab1ab196a391116e43aea0c3284a30cd9332d657d592862a6b398e0a9a66229d209b15347ccb36ce12742bc43862aea0df9c23bd991754441ec385ad13b29cca9a5167276cc86195e9c85cc7b0e10a38c338477b56ba8384c34443bc8f9112348727413b2bd3908d27415e14a21d994e55924446c31c30c638af4449d0912864c82febd973564cf88d837a76b382759915ec78c7a3e2763221deb3a36bba721470fe17751cef15350c9d18aba9461f22a69c89d36cd1))
(br 142
(k 7 16 0x8511b29c143214a91020c75ac54b3acc9b619e19e429de0912bc122528a96643bc50cf32741cc3cc2752132db10a96744bc116548af48428c910f3274990711520ef1c4a50a90a91c46d0ef1524eaea6881ee389225d41992ba344408d892f23e362a392a618b712f32c71068897986d6aea4e85d46193a54851ccb0cb2dc4a90a13a362658d12345ac578388492741b629c852cecc8332b5b6225e5395d07130c79314e1)
(br 98
(br 78
(k 8 15 0x1964ec5195325e18e889de07327219951ca31911d630c5296d4bc20495344f309914e4cce904aad625e408348ca8a99953a46656b2046152f17d1996549529c11a3a427c951ad12a9794e9981dea394e59d5d0ca8249025389509f25eb589789517d12f6b46909527d331ad17759c9daba37812f2ea24939204468d6139204ba8f214e4a986097b623885f47112a23432a72124d1384136a38aeabe089adedf9670f31bf2bab788989dafe294a394e3f86c56f12ec781746f57d530690fa2644ece127c45c26d5313e8f8b68b68c75ac5f426d6d45c194d11532ea4eca74bcdb)
(k 8 12 0x618619de09530ceb0bd94e6d87c8678979e63325d4db0c31b6759523e83d46199e3e4798eb1c23a479063874af24cc8b8ba04592f3ccd107d33c2d62e9b6548d08750e14cc4bd1703a9b63ac748e15e48511705d1e4548bb8c734445c644459a22bcf3026652a72689d615e294cf1b56d0798eb344578850b69167081863ad6b09c986998cc94e708cf1e48d0db1c21b67588d0db13b18631ce11e426651ce124210a6d9131d20da759161b68d83bc0711e48d385670ef484214e92bd5d))
(k 8 18 0x17c9797d32d332f240863a9236c598b596e5388b09f0c71eca98a391a18e599be029db108d2facc96d1240afb5ad8afaba80d5ad4e48130c9d0ef0e206796b12230d2110e28c8b2342447d063aa60c5a5e778be87550cf30358a39324e4f32342346190e18651843833238afa1244888928c1c48d3844bcdb274d1051cc3274468798a39864e42bc6d01bcc31d47093a1862dc8d09d0daba9a206b1463e86893a1863446f91a658264368753443849d36ca9)))))))
(br 118
(br 116
(br 111
(k 6 10 0x16d21c26cab0ab5dc2ad533344986299b2d604d98ab6862ab68d89d0874fc9f04daa60a99365dcada364f8a996709b50cab31c3325fd5b15b54c16d51d3b58c33254d5b0dcace9c8bf95b09b2b6499970716e56d46cc3)
(br 113
(k 7 12 0x2ee558b683f9062cc4d84589b63c9f0a51770e22949f12e1a527e558529661664986951327c2e5631fc27c66c1e4ab1cf1bc6acdfb02b68c0aa625c9b3545dc5b4a19771364f8b1a5e638c8826c7109b63c7913d2444ed3f09b12eb1858d2f31cb7)
(br 99
(k 7 12 0x3c95631e5d59f0e1274bb8598a994315b2865b8931432ac7915b16e23e5593a4d8274bb0bd9ab2dc499365ad2f0a196e54c97ac609b07123ed28f211f0bab72b694926d6330c244498a99720b95b42f838aee4f8a983e5ab0c89bf54d1f2865584f95324c9b064c9b09b5fcada3e16326cad8b35b42cd6730d1b)
(k 8 15 0x47c9d90e09b21c8fb5229423c292c09a52fa4399156c27cb8852ada388ae97118d16d5fc712760e2978b992f2764391611e5984b8ad93e1bc558bf9531568f85fd1f11f086388a519427647c770451c423d5724435647c9e9221c4871a512e44827a4dab655c2945589b0bb1364f844cad97313cab90ef3811eb693d4ec73d2f23ed28f22764bcb366427c478971362da89aea04db264b84dafe12e6158b1570e221c6ad9f0269b91c4975b423c5b459843843b162da599c24bace34a21cc28dc9753226646c57d2da4bab68d8e097130a5245284586e4591164d96e11e498be8725713826e56d171644c589eb0a25eb991f13b52487059a360ea1b49b11f0ea4bc8b25d63))))
(br 151
(br 204
(br 143
(k 5 8 0x1db22cc58cd8bf9b309b58d7b31c26cc30b30cd31ceb04389b1fc3ac6189116321c9716331ccb)
(k 8 13 0xb5aea22d6d33c19ed38dab265ec66cbd96b70d7f0beb4661464ccd8b1b9670d7f1a35eccba7a19e32c5cc7357f0c35f4604be8cb21c7aa9217322cc691330a59830d7d1855ed3d0c7196186166b1a720711735acb33556d70432cb5859aee1e5372c6af616633d810ad5f4176b19931753ac33d3b1755ac31c5acd50d55fc22ccf1cf2c69c832ccf2d6ba966b685ec2153b33c1acd50cf19a26cbb19b19e334e304b9aa618294cdac65ec3d41e44b99b26c59aea63a7a15333c32ce30cf19a5d821cbb1c62c62da4596b33cb35cdaf1c51391bf35438d7f08f1662c656859b9e67ada5a432c3556d61433c6a8d8ad26153d62c3342764585985990e3d47f33c2dc4388f16625cc30cf1420fe598e32ec1165b8cd89703892e5d90e3169f87a8cd8bb21c21c15cc59ea2744b2a612244d6b1fc33cc332c1762ccc331d67))
(br 182
(k 7 10 0xd518b32c322d18e09aa2fe62c62cd56b473c73da10b96e4b4b0a1a130a388618c29963548b2b5630cb1635a426c31ceb1760f265b0a0c726c25c619d6163614bb2a432c32c9b1b92ecf90cf18d6156b5d432c2de6596e16b32c628d52ec2cc5d8cb38d3f)
(k 8 17 0x11f14a2e659c31ab9a925ac870f92dccb09c84e58131a38b5658cc317d2c652447c8b33c18ea497d3223621e5524b3b021e732c5258121c13632d813d4d0822dc16945fcd2b1a2ceb4847cb397d1e50bac6a924eb560cd196c09694fc302da9671eabab8a1c11b559c1eae284d916a4b026446058d0524791c57d045b82116d1832c32c8b5f430c65b02a490e3465eda5030d7d2e6d886c5736e45fc1bd856846c41bd8564461423ec29536c58d1430d6afe6151f5a56316b11f1c6336c6ac62d66057316917b2865ccb1b6a336e6b5a16b614758cb3d4634605ad322548629432ce7caea064cd8b9a685ab0d51ab32d8d524356a4afa5d4c886186188f9366a830c5baea21cb1996c293a06693e2ece314932d3f6bc13f59db513d302d6858dad644c686a88f99619618d6c51f1b1186b9ac616738d3f61491)))
(br 137
(br 177
(k 6 8 0x4984699a2dc2dacd841a3a678d88bb2ea38cf902c96e5accd84699e658678574a132c62aa609314366cdf1660b25b816d6b16d46c50cbb33c2dc2cccf32cd5)
(br 141
(k 7 10 0xba99a0b227c618bb0e35b4599aa0b20b71bc5b4c325c55c870b70de3263b61bd672e6559531fccb06956d040ada2da4fb1e0e65bb3e04395a1666a9755b47f33c09330d671995d430d850cf09124c5f4ba98626d5b0cf0c588733cad09f5d42b4ba98611226cd55b4df)
(k 8 17 0x2b613533d431b559c346a18b38f56b49a859b0a54cc784d95337daf1ad0b39c6c786147c9ea314cf15332c1ad27d430a954cdf0c0afe5a45accf2cd6d0cb55c28e4381fccb2ac32cb31471aa5b8bb14716d15313cd50f929232d5730c0d6618b30c35d41426a93632cdf27463c63d670a12ce30cdf061a8e2d667966196196598bb0cb30c27ce309b18632c2848706194232c30c65ace388b33548b0619162a66f8cf3142b430c0e2618b717670438d8b19f56cd513b38262ca999e4784f852aa60e233cba98626c30ccd1d61750a51c49f38c10e6a96e19e5d9422ae142a999608f0fe30cd50b70a113c1fd5311d2a65499e2a621ccb59c54c5d4a999e628f20c351c30ccb838ab66f8bb16714219613e6195a1424d85b5572ccd527599)))
(br 158
(k 8 14 0x19318b664d50cd63c598ad9be08722c5989b2ea6584d825b3604daa6d7aea638b68eb1aa2cc56c444cd17b355990b3b322f69c8439aa056afa362c2ab6459861aa16b23ccf0614d52724d8a130c1851bcb599615a2fa9c8c29aa618cd96d2f62dab599e59ac616719b6bd851670d526c58cb36657551c33411d2b4cf186cc85088731e6a81c42dc5b487354c317616e6684185b4b310616647b5e59cc599e458618df15d30a55dd319a089664d515318630a6a94223a54c26c5698638c444cd06193638c5d8870a133c284b73541266a86f8b69aa61855c6f2da67966d7ac69d8b18474cf18ebe86b5635b4ba832667ac61b558cc70cdac63adcf0c723a54c6aaea1aab6ae2a18ba87587596618f5acc59566f85ad8531e0ab3558b38c1566a96e0d538cbb03f89762c62c4742ccb391a4290e11d59cb732d3f)
(br 102
(br 186
(k 8 13 0x604c78d4aae286286d08b5b721812a4b30791b9204c55b42cc5b4ab14ab38708a19362865a427c54a3e6e41e48f8890a950d810ad8872a5675b41e47a8c79b95b4ec8b49b96d41245b5697343d4b685cd9b50d816bdad0c89b56bc13e54d911570a99422ddb51eae6a860eb27ea198ab885ec8d9536d418e8d9690d7a366787196754d6d0fab5e3565ed672a6c886196311b59d7f02cca559c54861942b982cc65b1e142b18c7963061ac6b69361362ac5b8a93d51f054acead81e4b70a99166787c87aaa6558c305dc8123e2e849081164548ad8b68b22848f9732149f31599)
(k 8 14 0x1362ba5b58f21463cb3a2239a08726d6d3546042686059150c2dac88c521488b4a3d464432c32ca1172438a196735ec786d48518f4441964290e328a1846967186d79661aa4884d813e4db1e172439aa1aa59ada458e088898a0b322d492e613609db4e55c9b23c59ada0c71966a9c53620b69366ab228f8429112a630c15631c852223c81963cada6aacecc85c4d8a861aaa485b88708b0f26180f2ccb22528b9122b6850943149354a9a22b1859c2dd7109b5b4850488891662e421421c791964dada6aa3607f0a18a1b1e5b48527ce30eb37c354b30df59c21ccb16706856762cb99492da42832d6d1226a95618a116b38f52dd3f))
(k 8 18 0xc796e0be98f50d9f3165dc1bc488d49b51b95b4245cf63c294378e799f63d994eccf0a51726389d02dd9f27e31ca532c2746584599e13a13a6a91e112274c730c0ab23c5089330c658bb0ba96d12231cab0ab23c284559861865d4930408ab4ec5d88f986cc99e7a846cc319633c47c47c58c9b30c58ccb0658aba365acc30b90c21c4d516b23667966b6816d3328f985384c31aa1165ac18645a3e67ae626a1ea25cb78d519633d1f56c3366ccb682a4c79a366cf926a1b346d712d66785696d11b33cdf50c27607113c378a11cf47c6a9162745ac6aaea46c1aa5986a9424b824c1bd4746c56c8daea6f98615a5d84195b17605084695a2796d4ec4185c976d58508fe0e21fc508b922c33e5d96b5d4cf16b15633630a5d5b30d523ab5a8e17756c46a2e47c1732ac1fc40b360fe45bb608b2159f0d583fb3655aee8d847c25c45a36388b730ccb59c87))))))
(br 111
(br 159
(k 8 18 0x5c5492b61522ac21c2a64d93e6b8cb4f44f46b4b6836a5499a3145a4a9adaba86b8cb4f4b145c3a426c26cb15b41ac3145d4c0ab63d89e94918156ca9813e568de13ebaada2944f54726c20424440ada2344ec7b29218d5ad3d2cc2da3583597516f50ca393606b2044895a5599a0b33356709f2e43dcb38ba85d51d21cab16268827a4fad603a53b5b49f2a633656c8726c2d6b695b16d5d45ad3d2ce3d9ae7081432b64d9675d45d44d95616d26c28eb693e156529d2668ba96732cf91972da2da58835d6d56c2842a65a56d2c591051cab21d67035d6d2ce9d84fb162d6286c59262ce62cab3dc28e46c1bc55b162eab5ada2362ad4307b08728e4dab6156b399a07b2cc5582e25b49308754c9b0872ad8b09f08726d5b4f4d5)
(br 141
(br 182
(k 8 14 0x9096738a4e4ba9862ea7c8b1021ccf04d88770c33d8b31e56ce12b4342644ccb8e35e59db95d4cd04392206120c5293e2b6478be8c79f251c529367482e466866aea6781224989f3a4c89672ea1691b4b59627084e4b106d2ea668be95d3a45d56b30cc50b119a186b38a497118b294b48598b8a8662db30a51af1b962cf732213e22468a26d08898678e31363354304499a598a19622761ee498b162d8f7340c6b8a899262ce26cc5b1eae859a8e0c362c24c724cb96627d130ab2262e8b390e1722ce5999a35e332b3aea093344b15acd5)
(k 8 14 0x31e594b48b12ea316be85f5133145f4619d22ea3625d591061b82162bab322fa748beaca66865843843b1a242628be89d2c4234f70ad334749861961525585298e156668669867c82358d15a0d15d51d0c32ca668bd84e9a130c9d8e0ad662d7d0b49854ec382beaee30d5d38413ad68cd1ad2ee31cb89652b46a4c8b1a35262c594ad5742cc18e488b327418e4895a2ee62d5d614d559c31a2b46a9b10cd71419e668c78a5355991d2b88678c899a63c65c24d9131e8e8528cf34263d8d5d4355690ab065cab1266884f98ecc8c50ccb42344cf0e099a314678ca1f274afaa18bf9a118d6145c4a5068ae2b583e4679320f72b6618cf2b57d0794aeaf65c5a1121162bf830a898b1634a515d5acd50d897b6842957f08d2e2b597d3342fa294e13a549))
(br 123
(k 8 15 0x17530abd82cd855ac33c1bc4b98635d670384970d509b1c22b4749869eaf6bf868cc086bafeb5ada12634266c4989a83b92615a3785a4932dac59aa4d8cf50c1a13225fd7b30c30d8b09b35403eaf63581ace35acd50b6ad6618525a126c9f049936a18cf44c2ce678c3286a98575772e25ec44474afa74c38613688b1a18626d7b2e2604b586896b5f5af0e11860cf1863458b71463c664aeb5e68c2d24db4e39262d6b3540d630c4d86053509735ec798b69c30d6b354d715317274ada0e917d35da7025da735c74ada06191a6b89b6c58505b4cf18613a5b4d56bc66426d8531e74830d7d2d6136c79ae03e9864f8970cf186498d88d893e1aa2c9560c355c6a84f89d1aad8936c5a7a1b10d534450926362354498f60d525c24c46b625acc318b1c61c60b2d083f93ad886c4ad1acab59c0cd1bc3849f26c26a27c9b354678b69531a21422b45a49b3549350d3b)
(br 177
(k 7 14 0x62c35e6782cce3023ce36bc5b4b333c0de24dd330c6ba7a3a53b06a99a0cf664d6aea1861ad68ccb9421c26b8cc9aa19e3326a8669d330ccb9669e86189119935466cb5adac28708f91a332e346c298674a8e049ba631a2c46699e9d8619d2a488b866c9b35467a2604d962719970c593649871a7616d3545886696b31e16d4f4b316d24d3b33d43)
(br 186
(k 8 13 0x2da1b367c64cc2bb6b3a8eb586c4e92da1f235464d1766435da31cd1f23548bb5a1f22c432661a2eb395356c5ac4d4b58810c31262b4b69aaada2612635456c498f91622b66a8cf956cd838c9f2de1aa55ad632e7587c8cfb3667a861a15fcc89850c31cb0c36fd3d0c35f55b067ada4749ead60c32a69e96b2da061b7eb68b6b522b42ced0858b529eab68b83a8810bd9362dab5849ab66a86a93d29426aad99e8988e86783593e24d6b0c0ada684c889a9c52fad484f868d7d33cad1994f55b1d6a18aa1622ce898b6a8e1ad2c45b443a2e13e898c51d2ad84984dab65ac7586a95613e5ca8633228e708a396b1475ecd54f49d)
(k 7 13 0x28e6a95615b51cc31962fa0cb276be861b1ab384d9672fa1aac8a86135604cc9672faa48b38beb621aaa3b0a19f28e6a835cd528eb3ada5885244e56d3846a856cd519651d8513b5741475b431e6b53b5fc6144dab630abd9aacc8132adafa2f6372c2a8e3626653b30d3d0388c50c515aad89a9326191108308716d56c1ed3b26c27cb303090e1ac3798616617f28448936499aa89828e614d72c45f4c51563e4e9))))))
(br 112
(br 181
(br 179
(k 7 12 0x9e85fdd130213f31e6ab425d4524525817156d0b6b42302f28e29a16d463aba36a2dae88c0b8a19f605c11c527ed885d463cd55b4ecb42c686a8c697519f1861991f2c6a365d4d55b4326e0815a6ab1a7156d3345d433c618c71aec6b0a2ea27e64d854f5b90ab068d476c43dd1b0b33a4ba9860669c630c6bb328e88e98e1d21d2e0975362614b11753e57d)
(br 158
(k 6 12 0x704ad2da35462d5d68411a61897ac63726b8d50d52c49f8c76143165b5a13720e96c5856343dc6191d1632c57d0d89a161575)
(k 8 16 0x6e46b94acf8c698f6ac3557f1bf5f4e90b30c7186748569aa7b83ddc50e31ee6ab4238a06b336cc9aa978294d0b562e41e4548598c525ecc8d733d750ab8e90e316e2ac35cc30c32ccf70d726a71ce0b3ea383545c8ad3dd3b0d50748b138c354749aecf86b8b95d53f1751c17140ab4fce30e3664618f719933cd54bd8116d0e9334c097d18519f23a335812fa588bf8b6b0a276c089dafa7b8748ad071a7e31c6789f9663dd6d0ad4752f5241a362d6923a1632eae6b3205899a2e663b9ac089f89fae66c4735993726858d03146a8ad6646fd756e471463c33256b366ab4227e1c633438cd504597533cab0cf2dc6bb3e1ab5d4c70cd9ae2b4f76056d0e90d88e967c4e96258c3e4f7058b7ebaafaa18cc8664c08c2b72b6858afaba82dac79c62da1aac097533c704c31432ea6399a19a2dc5bcb697530c30c4e9ae2da46cc73a55b)))
(br 139
(k 8 16 0x15b03157756c5f5631ec1ec314ad8a1906ba84799a8d82c51b24c31e14a2dd63236236ad99a35624c65c58d7f47cc284aab619ab6aea0b74bcb693a17b1424e94319b5d53d26c4e411b2b56d0b695ac599a0388b791f22d8b2f65ba5e0b199b236b6936ba897a9215a1aac88668b68b6b26322bf985336356d1a3ebaab614262c16226d8b2fa13abd82d2c5b62adb5630abaa7a023d7513aad856dab0c990e62c5bb9e4589e67c23e24d8b1b108717d2549eaea3555b25d6730c5b4c584bd6312f62c9b16719a8d9661aa2dacf8ad8d597f17d56cc293a1996451d15b186336356ad95321d6d5d41aacd8a98be96d56dab1ab2dec58b78b4b165b53f1855d53d03fab6b39ae2861754746455b0cf9aeb696218b166316ad97527c27c5b4569751bca99361435d4b698e668c585994a31c5ba5e0c5a7e4d8b6ab61aa33e6b9165d4bda7a16662c56cd759ce3)
(br 209
(br 157
(k 8 16 0x15b5f4b69862ce3a4d705f4b6b42644c31c634222c5b59133c3347493d25e1ea14a59867916b38fe1162d2c7b3e186186588d725c0b3b62be827ada6182dd6716725cd7275ab0e699a1d23556d23a5742ce1d2b698612e1fcb315d0b359cd70598b173c5b4cd2ae4bccf99e4584b8b69911d26b83c92f1626193acc811e6c42ae5696667833d85354136568a39aa61a7a3140cf18d3553d0c79aa66b5e19e97ada16e16d2dcbe986748c686799f5f5430e935d6305992f38cc28d72d22dab3a7e2d26145b86656d30a7487486a8c34f41424f96ec585a4c31062ee5f5b159c644c68c5a7a5b4cf013ed39aa322e2ada6b869d7716d63469d852faa485b4b73166342dd7d06b93a4f85dc932c622ccf50cf7)
(br 151
(k 7 11 0x2cc8f96f30d8b1c60ccaca5b58b16d2deb18c333c58c3dc63565061ace4f57513d6157b1ec23a4e85982947b31c5b862d852ea61a7a18ea1816e6186a9c6c5ada4d81ccbb99e2e66386b57713a2924daf638c3dcc31651ee332b689d0e34fd8b2ac14a6388713e1025587196d2dc6184f59113d61430d6d1435d56f11f25ceb)
(k 8 16 0xd582eab6874afa4bab6162b784f8b697d16ead98e16e0ad27c9b3dc5bc5d5b50c525ceb067c9b2c6136d598e2dc9304f98e5bcab0d59561ea66c2ac63d9f0ab62dab1e473c63d9f22c2da3d85695622d9918b3dc16d5bc8b58ccf16d06acc30c31d2bda7a4d84f474afa6442cebeb32332c284e5995b55b09e8f75ecab51c5cc2c667a8619ec597b1d6ab8c58b304d99a2865cc7b12627ceb1432ac2ac688458b69362ac689692cec584f99a1d6ba9c631623a16e64d6d03d93abaab62eacd9ae9f86685b4f55d430c9d043b362ae67867ac61911d213abaab658cc322c6642721ee568e930c66c619ae4584599ec597b0cf18633217d3a5ab0be90e1996ac9d5d55b0e7986b38b3af60c75ecf71ec2f667859cc889aaead58b3b162eab79860cd21c0dec59865ecf72ac314668749750be9d24b887175334c304984aa3aba8e90c3334c73ad1f)))
(br 174
(k 8 14 0x3dcc30f72ac08b31ad596619a2ce7b8d732630274a9234e6c5854ec39ec7947034e5b9ab4ed9938231e51d813a41c532e6b8d39c562d3b2fe7b81ae3dda74ed675b45245f431c2549730c5b86a8cd38d670b396d2b45b4342a494216e59d8b0b3b4ec29aa1aad89ee1471263dcb30b6a8e618c798e08b5257d3a51b18d30a5a4d68c2b620a9ac6c2856ada28ebdb429e8c085b8c99ae1c6668d5826cb762cf75b43a58503c26ab16b69850c59855bdb11b15a53d0cd1eeb981aa59b161c65b8d759d3f)
(br 216
(k 8 14 0x5951d0cc9655fcc8b5a19a2eac88f76343ac64458a36be8beb0a19a3dd8b17d11d2faba8cd56c2c4e087b87b8b2aea668ba8f72743dcad7345f463c56aea8e8ba9690678f75cce087a962be8568f7645ad0cd1915d58d50c1ee568614c7274644c68b333462c9d85ba360ab274f55f5670d686ad9926d6306457d6659326a3265f5850c2936a984e8be8ccb2223ec2aea08734abe9d218a1d26659117d704cd56c1d2d686b4cd1d2ad99917d4d41ee1ee56a3e5f58562c5d4664c887bb166157d25e1ae314978ad2dc56cc2a8eb981eaad93b316be85f4b333446c4585dd9f2ead698d0f516631ac597d3dcad1c51730ec9c16655b5f40951c4488792dc0f24a8910da4985fd1f0651228d93b1bc644816b49d59cc31ad13b13b58c6ccd0b1656d852ca1af3169d89db0abe8a39675d53d)
(k 6 11 0xa51395f45b8638589164fc5986393a11643ace10e12a6651d15a1564eaea0cf22cd689d0b74752f0479d61754fcb318e2dccd03351b31622cb70b68f622cd718e2ccf7))))))
(br 113
(br 124
(k 7 14 0x2dc2ccc7ace6a86a91a5245ac748528c7a262cc1eeab8ab9d264cba92f68c226d285b9ee51cba897966df84687b8e91f467c2345ba26c787b97216eb185c9672cd6b3556d175226be8b3813e31ab68fa2842dc5fcabb1ec5967354b1a260d79eeb69361351352e4d51632dc302b693674aba19e14733db118e31a60431eb3b5e28659d9926409b2c62cd996d5751a93451d)
(br 106
(br 181
(k 8 15 0xa1a5e634898f71713a446889aba19666862d1b18b1ae7b87b8791814fd9f0793343dcb106f1263024f8b73a4234235990e094a7ba5eb6860435c8d5b4aeb0a27e66433e35d6d19f44c7ba6a2261766b91a1624f4898f70aea7644c4fcccb3e46c7b92223a3dc9e94a27e6b96ec78b687bb1a3569e83e967074b3e33eb38c593b3dc4fc7ba5eb68b693f31a6153d0b68e663cc6aea528b38b10b73dc5c53d2ea8e8b688b09f3dcbd84f83d9eeab84f9b916213ec685b8de13e67a3619e4f57544c5745d55733e0b73a42dd674fc06b5b42da3585622c9f0de7b9ae38823c3f8575673a497a762ceba89fa7a2764fcab93d16746d8b07f27e6b9660d0aba352ba98d4f431a56b2e2e2634aeb165fcc286bcd5b326a47457138211e25e5983f9262265b90a056b3246d9b16e236c2b7232c1a25b85bb7258ada2f61d2c297f52563)
(br 209
(k 7 15 0x1672ee614b697f2e662cbd82cc5c58f0ad5fd3b1a54bdab0d899f39e30a7ba762fe5ed4732639e2b4cf9734bd9917325e44c8b17b1ee62c17f316cc98d5b53b55c1a531ec595718f25e9dada2ceb48658d75cd3f2ea09e94a51c7b0458b34f4cf09789b4f4a38de09b4f4c59261ab4f4bd98b09eb625fd3b2dc51d730568972cca38978bf9cf4ec6654717f3564ecb76bc66dc10b73a46858b5b563)
(k 8 17 0xb703d94a24c37b1a0b72944991d03e8de56837ada898b6a5e02a91e24c7d16d18d2dca523a58819ed7ada31e2feb68de2da3dc5b4e916d26c93089afea3832674ada2e6236b68e598b5fd132dc62c51d9315763c2f6a3afe9e88d85b5c54ec4ed4759c33244c9fada3167ba6aae8d4897afe0bb947664bab365ecc58b323663d670568b12ce0b49665691b3346f0cfa5e2c46694a2ce5d58f1a511b2eac698f2c62b4b750c2c4568c799aad8b38b3b32c28bf8d98b38ad6ad431cb2bac995718f67c66c33e63d436acad8c786f62c8b0c7a8631697897b2633e58a7e1628d8bf9ab1933365998f5d451c5fc6f14a5d45b85ba5e31e51cb158d6d0528b762cc297b19b0bfaea6acc9ab614a2dd7b7446846858b2cc2fe6159b3262eabda8e07b14367cb72ae28662d3f09b25c1431ed3f35d8f4f517)))
(k 6 12 0x23c6689f9ae19ab1829422cb11c424cad01ccad2da25e27c458baadab58ba0ba13eba88b14a3f82cdb10f246c6c48b234cd33c0ad33467c89aea6795604a852aea898d89752c4234ad344b7)))
(br 117
(k 6 11 0xb70b750c5f45b9ae5744bc25ccb12f314c301f4b72042dd730a9196b584097328e55855aba18a0a53a4b730ccd04795268844cad96e058cc56c4e28a1aea5b99a3451d)
(br 116
(br 97
(k 8 16 0x664c689a12e27c7d075027c6d5b45b4bf8fa25e9e9aab582e29e9aa171354c0adaa389c8795f40e258d2f15b51c3469d84ed7151c2b64ec7d28eb681f4bb2f6c68734c69754f41f23dca497118e3eadab583dc27d3b13b28eb18fa27645aba6a813e1dc792ea04d1e4449160775ccc5ac66a95a11224423c9093e15b51c9508f0b191e4594a6696e0b751c2dcc70c5a3e2920da68c9328e5685249318b13b524b75742fe5c46c52f2dc54db328e9e9aa2262769783025bb8aae97d181346a3ada28e54c5d4bf8594aea7ab186a87514aa48c0843aeaad96e1994bc2dcbea76574a3ada669361ee6645bc4ecbf96b6ac1f45adab2a60e22ccd6afeccada3726442b6d8b5aba8c588fae652447d6d63417556cc5a3e2b43dc63adabe834a8fb325b55d4d42c65b823c791d4c5)
(br 106
(k 8 14 0x113164ab16d0cd5c4c2a7616767c1065bae62e64381dd3516e5685c92e27cbb02b56d4ec4ec9312e18515a25ca3a7a27cbf96e2ac9b01f49e91150c5b93612f26d6331c13d28e5b8ad1ec2b42dcbb22c2864d45b9764381dd430ad2dc930b727c113224b72ac46cc75ac26c62c20c4f49b4ecbd889ad631cb704d8c73dc9306393b2dcab0c798121c9a8ab04da7644cb709b16e2e49f05b53b26c8991b24cbb166ae8274668f619b5cc4b91626c1ec2ec4fc7b5ccb715b51c1ec614b8a8e9d84f84f93f1814ec162c0a8ed585b9473563561bc2ecb118ec08ee26a5c8a3afe1a91ab2dd431734fd8d16d16d2e21471bc63b024f8b70b7634cd0a3b0a28e2dd714f56b09b16e2a64f8a98f62a6cd8b68614b693e4f4b3a7eb58b5a8e16e61426c5ba7a0ba52473d815b53b574d7)
(k 6 14 0x27cbe95316e5741764f84447f2ac6b84f89b1160439567c8ad11214a2f67c9062c6b595d1472ba4d9ee5b99a314136a18ad84da862dc19a5ba5e2ba4c9f22c426c50d112acc7)))
(br 123
(br 104
(k 7 12 0x658444bb4ec2944699ec683789709d21d5d02448d0912ed8d167574639262862ce50c7d0a1841ae65247d44c47c870498fa4895d2dc6342dc33c6f0bb05f2dc9144c10e6797256862c2453b2dc62c9705292e51cd718e0a558c59d132ba14ac59962ec2ec62cb70b719e9d8bf8b95749318b0528f65b8978bf96e33c8b1ae31c5d850ccf0912dc5c8bb24d6b5b4d5)
(br 106
(br 181
(k 8 14 0x2b4b68c08e2a923721f53169ab02b68c731a0f95b4618bb2e47d0bb31a2e2634b70a39862dc6f18e1865cace048b9a568335811812445cada1762e45bb1aa18a493d13d24c4f54307b0a18f62782f93e5b83598e30a5fc5fcc698b16e6153d2e60de1265bace4d4c32844bc2c621d2f6bc1715b52f62cb3862d3d043b16b69674fc2cec09732fe142c2a8e658ae98d0cd167575a10c58de614244abb1a31c63c9f4f41ec4d4c30c31bc4ec5fc7b09122c9f2746bc68c4d4cf10e19e3791631c33cbb08b0de0de4e9860d60e23823797f22c30c5b0770fa44c635431ec9f5b4d7)
(br 209
(k 8 13 0xa49672265ec58cbda3e50c5ec5ecc328421c4b8244b712f30c8b12f2ad8b1492ce2ceb68b398f62c6343b8cf13ea184e84590610650c9f2842923e8c7ace1062864f9425ba762760c309724c4f91a5d822c468fa59c2e249852adaa199e2da59c3f861a3e5597214704bb36a191619e5d8ab84faee1355b58d08b62c644b48b6ae2c785b5a76153b35c1864f4b6a5e0de89812e22cd75b54700de2cada97b16186b385583d9868f99631a18d4ec6357b52458c9db1e2dabf8b193b2ea31ec689daf69e84f89d8592dc342ab8b4b4e714bfadac5858c4e9861266385ed3d13d4ecb731618e25e618b728ebf94215751c5b53b35c1ec4984399b12e27cbb13b35c4ec5898b12e27cb750c9b)
(k 8 14 0x18b07159c5cd4709124c5ccc596e3169a8b382c96e2ce4f4a50b38dea39350ab47ccb0c693a4ec275a108d276474a517351c27c37a7a6b8b3862d3d294b91af2fe6145c49eb160d74ed4926c16eb998b17b316b3816e8fae62e65dcc098552416eb9b1632e2a6c289d8b4b32c5a7a2760d76658b0b731eb9aced88c598d136b685088d850a76a498513b62c3925c4b498162d6d2e614730c30cb719a2e56704fa7654cd71730bb62cbd89b09b24d1f69c62c54c8f84d926c791106196d54d35063d6318f5ed1f050a3e26d8b2dc1aecd89b51d7f0cb0a9ada0de6189335231e9eb160c0b16b6a76316cd8d498b5ec2ed7355d5d)))
(k 5 8 0x4c8b6a8e13a2648d09b4444f413e2e99a1324684eca3b4641838ada54ccf)))
(k 7 13 0x2b640825d674ec4ecb704e96d4ec2da4e98556c5b56351c2e60f6adafa1915f456d3d51d7516d17559c9dad60b159c13a58b6227c0bb5ac6b5472c428e1ecb127d7503d8cb0cd2da0aa9e96213d2c432c81174b5aea1620b16b432d535d49d2dc274274d696e09d27a5bb1a27a2757d265170ad8d18f65ad4328e2fa4e450d751755ac4c8d891a3c80ba5acbb50c5ad4713d4ed6333cf5)))))))))))))))))
(vacT 162))
(vacT 131)))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(vacF 162)
(brp 142
(brp 180
(brp 157
(vacF 157)
(brp 163
(up (br 90
(br 170
(br 77
(br 205
(k 7 13 0x386dd9a10af3ac70d6d5fc32a2f2e19ee2da65d750e098971c71d1f6643be5fddb0e2afeae8d7b2ad5b061cec78738ba8e0b7abf8e0a3e63d5b15d1be47cc7aae36634a7086a8e1464754c1adab7860d9335606ab32d9ade306de86f96f34c5bc37d93304356b68b69bebaaa60bcaeae38e38ba9b16458f020cdf71c3dd790df5b5bf0f7322b786681eceb0c316d3245eaea5187589e1bf5b46fcab3dd7f0d6aeacb83358347d7b)
(k 8 16 0x46c2ee89aba6b463cd6b2a0cc9ee63cd50d31463ba6b53d1ad2ee7bb620df6ecbfb12376ca87baeabd834d6f25e5d41a6669bb37d5330618615e15ed78df60c19a64c64cf72bc60cdf2ac37d530ab0619be19a28caf6fc75d7f31ebd99635e1aa384488bd2ac37c384f707b9c237d9306f2847c85d56d38d830bab1e60c6ed6f0e164ccbaa618a60ce70e118f38c27c3d8708f91bc619be1867b8658e30c937c5bc6f97f354ab057aea654d89cebd8fa2a60ab64dbb03dc6f6ac37cc996f2ad830e10709be558c78c138c2bcd51b134d7b4642f68f97f17f39cc784791f37e69ab60e1b5abf8a9b1e23630c30d5b2a6c985b4df1d639c0b26f8c90bd355e50ed12a4843ac8765c2bc7b9c235697b060c137c63c4a95e47c09e9e8ba9464857f070b1e0d51c2e3b7e156bf9ee242255975ec97))
(br 143
(k 7 11 0x15e708d71bee28e20af0eb22ce10af37c850c1b7a15e4645cc8b6ad610bd99637c314eb1ae608384b099a69833465cbd99e1866595217a6b86b8cb2dc56cb586f9562e6678cc9d618f22c6656b35c33475af67085089534d75)
(br 176
(k 7 12 0x3062ce386c1a365ccb58d79b966c5ac75b6e38a6b4ea9956ac5cd8f08b0eab0664ca99961c65cccd9932a67583b573153655ab1bd1bd6ad6b0659da1526b864c871f2754b39be38d1b65c356b983846f8c56aca99562ea1be628c78df34c5b99627a55ceb16f1ad3b46b8e31d537d1b1732a6b5b662d635c5e4c79c632c60cdf1d516b1965e9ee18f35c708d56ad19)
(br 187
(k 8 14 0x19305bb4a55cbf8dd9a164c5fcc9b5aae8c98bda4255d951ad3b417aee9bd5ac30457860860ae6558304ab1a6cd83dc1c67b97aaead61ee34c34cc132c3051b05e8d3644608f75edb11670cb60c38c6f8eb0bd32cc12d61be32c2ad6b3dc37c6596b34c334608658e13dc3dd671a6bd8558d719e386718df1a68db121664641ee5e9c21c25eca116b1ce35c15e5591b38cb70cd94224cd311902f4ab3dcb71a6659aa0cd2a4384549536fc2f6b39b10d6b62cd8df8b732ced17b32265d6b0df34d75)
(br 220
(k 8 17 0xcd8cb0cf1be38c2f4d746c35c32c334758d7196548e122c44b322bc37cf71951be69b120de9cebc8698cb97b39c34cf76c475864cc197b6645ec953842f6d88e2b2659cdf1171730e12bd992363dc6988d9bec48e20df32c678e71ae2ce37c5ecb399a1be3b4cf05588937ccb1b11921d42e9ae548648659ae2f2758bc9ce2ce0b2659da5b8dd8a90cdb625b45ed1737ecc8bc8b3ab65ecf91790431c4bd3843368b8df99331e67c23d7b5e45ecbc9be69aea1da3624699515b31237e76cd885bb2a3ad7b1bc2dcca8df8b732a37ada0de0deca8cb9be698484df314c115b1a63d46cc5fd9f38c19e7199604598a7385ec71a42608f50af1827586ccbd92a70b2a1c219eba85e9d60e12bce30af1c66591b0438c7a26cd8cb34d790a92ea5b429ce112115246cc50c5304334d337c85)
(br 66
(k 8 16 0x1c20eb38471b6235418f38cd519a0cd38c5b9c219b334eb1961735bccf99e4585ac2e6b7b628981cc8f19ecf83856f33e438488678963624395763c6f9a60e33551b05596e33c6645b9aa16e7c8d315b0b71f4ca8224ab1cce70ab3acc10e11dd5acbc8ee8d99bf5ecc7b4a33e2f2d9b3237a714775b36c438c65cdf1a608734c5cc32cbdb1e5b86f8febcb5aba84f4669952bc654c10579963322d633ed69955ec5ed8f0af5e4694b5aea718f50c91aa7396e1922ba608d51beb68cc9ad0f518f2bd1317a0bd2bc38c732541bc5e99a21cd30d897a3346f86f9a60bd38cd546476cea8f90718eb1bc66c758ab28c791b32d660c558678e356c7595e19a33c8b06f12a21c56cb5a266984584a95e34cbd385e5)
(k 7 13 0xd09821992ba6086b8e32f415e6f9f23d5890439be3546b8fe3aa1ee6656b0c4956355831893ac1aa57ab60b38e2578509eebd85fd6b1ab31ead9160eab36bd9670eb63c5e5830bd56c5ecccad6ba9c22f22f6ca8bdb1e1c22d67b8df60c356c187b8af5ecd7b128c825e199625af6ad6b2de2a6c786598f0a13846cce30af39c5bceb5ec5d4b59993562f6658e1ab6bf96e0cf2f6ef8624ba99b2bdbf19b306d78c197b5bc15ead8cb63cd3)))))))
(br 115
(br 173
(k 7 12 0x1795d415e30c2bcc1af6568d719534a2f2ba8fa27e2bc9b0bcb221835e57517559d6d28c6dc66d5f0b39c16e4b0b3e33eae86955d2f25d4b3afe35658c6083f63d96e5781ac8f1166986bac20d318a5b4af26d8f44c704714cab06306b099119159c65575254694508d71675d53d)
(br 117
(k 6 10 0x36234abcb0665c3145ed7517d60d6d16d16d5d5910c532e1c5315792da3225e47556d3245b4c144c1ae314c796f44d730ba9ae306ab8c52bab085ec609be35d3d)
(k 8 13 0x1996949f897ada372ba86ab0626c5cc07d665a54c59317359c1aa1ae51b065d46c4c48c1aea9e8c196d199306ba8b7b269883e93d5844c434698ae62cc628ca91359c59c2ccd50b337c5b4c50caace3145f60cab08998a59c598b7936186b1916d58c89131bf34a9886a8ad226315792c21da226d1a7a2c61da2ce65d954c459c376dcae6bc8d8a7a0d759c9eb46342b09161a65ccba81c4d51795d45d5a544c59c2f2b18b1b2a978a313d68c8b5b4254518d88b1b469e9792c217932a978d596360d6d09ebaa18abc9bb0d32ea314648ea9aab6a264db3638a15eca833ca15d41c559d7f04d84db7271d793762f259aeab68b6871d790cc8bd2eedfacebab220dcaea9796f0c55b5731b11972fe5d49b2ce142f28cc9b134a625a34f57b)))
(br 105
(br 122
(k 8 16 0x27a4d82dd3d32abd85e57b156ba8ba96d1755e468d3d46c1ec4384398624d5b16b1211932d655d7d584c8865d614f4b68ca96b5cc3dcb685ba7abd86198f27a4855b7a44c43466c5cd56cbc96d2c217a624b0a7a3224f47156d0c51952a64dac227aadb561894f4b995b1535856b60412a17963c584f916154c3e56d2b60d74fccf9167090e2ea3e4b688b13613f3e55b27a0da3dc47c9527a22cad9c24983d84884d8e228487175254bd0f710e24c2deb096d16f4f41851323c152b096d37c21c4995e2de45857a3e618cf8bc82555b3e42b6ba957312508f61863dccf8cf90e4599e3462ccbc93117d58464d5323e2eab682497a07f64d73067ae645956cd8468f91921ee0e23f93f2f4cb)
(br 113
(k 7 15 0xd703dc9320c56d5315b1ee5b8558af15b33c67d5f44d790d717533c2acaf5cc694ba8bd4c465040aea3dc0da98a2606799abcab65696117d161654236b0aea16e7055b2545d42ea5e9c55e47b8b30c7855af64d91e05e936589ae15b33c56d9f15b57c57a26b68d29890b311e1310ab23db116e625a52d6d18b5aea3365ed6d1af58423c2c4d756d3d)
(br 112
(k 8 14 0x2b60a15e5a3574b98312ae92ab099171423c574cca2611b2b633655a265edc51c52c56d1610b092a5cc47d5b2dac18e68c4ada16b2cd610a95e4f70bc88b5bc678ad91b63d130c792a284b69992c44c4c495b0395842b44a8852059165430644da711355c2ac3516d4c45b5732b606a9ee60d790b15b4b9826ccd56c3e4cca263286a842ab634eb6989645a5038e26cbd68cc883881c4b32f5b1694b0a7a2e61369e8d5a6247c5ec1f2e3ada47c6453d0caadad78568bda7a1917556d65cad8599313223228fae6cd835d6d2b64c46449527a588c78cd91e2da8f8b305e8b1236c7953255610a93325b42f4508ad1f21f2b682c56d6e59b5e575)
(k 7 12 0x6a86a9755ac35c658afad6b09311610a12d6d1a7a1962acb5ae6063c8f26c6b88b66c35ccb5b42da47af67b8588c8aea2fa3e447c42b4a654654ad1aa5d57906484196b2a6bc91f19462ac20753dc60cbd84d9eebe8bc9f20f921c58aeab682cccf1860b323cd54f4df))))
(br 140
(br 113
(k 7 13 0x5ecf285e9a30f2d68665d55b42c60e25e8cc9aa050af2669fa322c48ca1135e46657f163182ad85fcc13dc7d0b10bd3326a8c15b426cd18710bd2fe166d19820bd16e6090a9eb4a0cdb8e605793227347357f1790fa7355b02c53f2f46085e9ee5ed6d12a3ca68c5ec5ecf75b42ceb6afe1962f466af216eb0abae2827c6b9613846782c96235595)
(k 8 15 0x16d32c694f293d5ac4d97a1732f4b59866b85989f9aa0da6086a84f4791ee668d29f24d85886098665868c4d9860c33e4f71a527a678694c52c42bc2ce3cb326a8b396d27a60af6167714314bcb4a34a9e8b0b2ac98ca8b69796945e4f919916d26cd558c47c629610f95e49ead66f8c4857461ab63465e4b6af61792c25b4f706b83898f3dd5d17f6658326c19b2da61ab65ccb59162da2f4ab714604624cc97b0ad6456d7541c53d0458952da12abdbaa0f75855d16d6659519127a1cd1c41c5732b66442f56d71415d33c712ac2f227a2c4bd1c5b10bd35433485694e1))
(br 160
(br 158
(k 6 11 0x6b4cc8a909534a708bd1c62c646cad99e189694cb0d2b12584d7033667baa32c2da718e12f58f0e159cccaea1612ea1eec4ada664d5)
(k 8 15 0x5f41fa35583694384af86b55f32e3327087097a17a7aaea17a6a8589fa30656af21635f41c2ca8c99961c665c7082dd971526595f5d454cb98bab261fadd95656d7959c2f2654fd1751992eab9b121e53aa38d7565c664755890f57057d0a93826645e5a3695311ad19515d2fa708fa0eab2a7092a35a3846ccbd0bd3f438cd69d565d751aa0e11fa306372c9abeba8d6afa7aac20e097969c1eb35ed2b76c187aace7e819e2c51b0899da65b1e11b56d7d2e6e287558331e1a163dc50385c135ed298f2f2d38b3b2a6a8d09c5058b061ae8986bca93dc6ab2a3aabeac21c11523ca5e9ee6b41ae708cf1c13547aa263361aa9f89fab61d566d630d19b966cf759d89075b2a2c61ee1c6588e16e435c518e305b89b224f76844fc7258f694bd06e4bd3aa708ea9be372768618c91ae7595219617a65cd70c937c5cc6f99e1be59c214cb19e7682f5b913617a35cb138dad5d56d))
(br 100
(br 186
(k 8 16 0x6f870b7e8b870b2ab389b01659905b8df1647d06d2b437c37cad2a48507195adc8579e51ae1f4b397a16e59cf55e46843843e89b16635c08571d791ae5b8eeace3badf85ed170d7aceca86bcddaa6df8e36e59908b8c8b7e0df1fc70b2a35edc8659952a567040bca644dc9aeea809b38d991e5644d09b95e4598bc8f735cb397a1bf1dab3871871aceca8bb87932e6b8b19b95e5ad5b41c63c2cab5a6c43f47547ab2e306af8bd1951957556d35c26c708d8abe5986e46bccbb5aed8708fd6545eace38e19718f794bd6c4ca9a137a6e42dcf55e56117b3221ea7959719534afe812ac8af65e85ecb98ca97b645d55b531)
(k 8 14 0xdf9575b42c64a8f71fa1fab69b10b71972be5b4abafab09ea2ce0b2f29aa0c5584b6aba07f15e3f5610fd5e42dc718b0ace5e59707bac2b68f588f8af16159d9711f16769c71ada29865c236cbac2548b68d716d3acb718f15d12ab0866b62708b39cd1615b4bc9fa43829cfd0fd5b4d8b7e1211af46c608f75841ae7b9135b45842c56d56c305310cd332bcaae1fa5ec6b4aeada6ab2a0bd0da306aeada242ad9311910f28e2988d68d68e2bc862ab60e360ccd92f15b2c53f070a268d89886bae67b8c16c460c2dd6304d9621d697842879334b6a3e30625e0af5f5831cd3351f5fc39a66ae630639a6692156cfd0b996e19638c38c9b1795ed6d0b709735d5b355a5))
(br 182
(k 7 14 0x625af67c2cc33c719563ac6bb860f70c170d9b27e196ba8d69a51d55845f42ad677143dd892ead589f9753ad830e30cdb4e6249b0d58df26d750ed17937c66d570d6af2ba99616e75ac602cd671b944ce11793dc589862ba166bc99e19b44c6e56707bb362c4d532c166cd867af2718574e10439da658e360c1eebc8658d52c42c5c118a18321c6e4c359cdf46c69cc48c4a7e1aa384718bc99e8d87698232e644645795d55b)
(k 8 12 0x7159f19f5d4be8ba99147c5ac5acb70b7236e28eb075b5ab18cd876dc5386cc9ad5d434ab18b1996196ba825d633ac6ba3e0dcb3ebaacebc8d68c1b825e4356645a527ec08e09790cd4fcd18c167c69471d9f1bf6457556c236d69b90e3b1e2d6cfb8a0cdb8ad89c90cd9f2dc8ed9ab33e3b660d790f56cdad1ad366b3aea0c1b5ae38c1b66356d1baab086f8719824fccc8c486bcf71894fda51675859f05e9826bcc88f56cc2fa65cc8b4ab185ecdf07175438cbd1a358c5b9aa0c7b2ed897f35e31edc8cb8c19aecc8e98b5b5ec89675d53d))))))))
(br 115
(br 96
(k 8 14 0x1772acb3055966bd8758358d1ab2bd98a27a36cad1630aa92a3157b0df18a558eb29c2dc2da229525ec2b637c8d16e1be558584aa95268cdb1d427a674b396d156548758b3af62c2b687c96e1422cca961422636ca916eca90a1993f45858535427c4bc2a4eb1bc2cc548db15b3e4852ee07368c214a92ac36d61314ed0b09da2aa1cc1cda3112346bd84497b1d656c6f0db2b65d5611d4654399a30ca912b092a618c98cdaee35666d6134618a18a27cdb1d6c182dcde90a10a4f84fb4609f63d6156c6c4554654851ab614628428c5695e50578df59d771672da56da35ed5d)
(br 84
(k 8 15 0x35c2ea6195a708136ba82849b30a5c9b67689785ed7936cbd0ad19e13619e578ab0ab0cf5ecb30568f65b8679be7683e9b61b65c86d9a603e9675d5412f48501cd41324bd8d1855a827087e94129c1566797b085324ed0b915b156678c91732cebd8b98c91853846757b6c4376558b09b6a0aea2b61de618d586149b1563acc316756ce117319236ca7064986bd87e97232e0a122ccf1b62cebd9daca92a32a18618636d753b4146bc8db2f41864a8255753b442992aa8cd8eb1732f2bd82e6b38db07358c2142149f44c0eb56cdb0eb44dbd5e48b0979b62b659c2ac458cfab6d18d195ade89b1671734bc3f49512f36d7b0c199b1d656dbd584c317b047af64fc4fc9f36c1361364789f27e6d8ba13e2ce27e59d5b6f4bdb061361b6d58b19d62c6bd88b4bc22c39859c852c6bd92a2c635622c73042af20baadb7a0ba2149f05513e56a26768698bd8ab8bab186d8f260c5ed2137cc5)
(br 144
(k 7 13 0x1864a84a95d1be648cd8428fd5cc59cb08c8ae65ec6f47eaf22e6d19861d65eca70af0af1612ced5b065ed5d0af3062f6b39be62859d7b17b6ac698285791732c6579160b3af6628b30baaf65c9be6a8bd8ba8cd8aa8d55ecaf1162f6698bdac6bc85e4d368cbd)
(k 8 12 0x38434cbd5ec5685ed673546f429aacaf636cc519917b2bc69b2618a0db5e4b09670db555bd0c30af1465e8c5384314509d62f2312aaaf6c182f2569c212a5c8b3842aaa5e85e4af35444cb38db17b34cc556c19e14661459c6d95a64828c53b0a5c85388b2f485031eb3aba708ed0678c3385950c32e4950bc9412f4173504b097a3b4951922e57509795e15b1162b6a095e34c9509785592a579420f22ce6f95d0ed254b90951161b6a097a6a827d732f61daad8ca89f15d34664d590a15ed83055830c9511ebd95e0952bc8b0ab2e656c9759c27e4b839832a509865b57b2bc45a5e2f60f2cc8ada7e05b9da428a73ac26c4b97313e4584d8b79866985689f37cdb314fd))))
(br 105
(br 102
(br 170
(k 8 14 0xde22e1eebc97a0deb58509ae56c5ec7b8558a922c618a71b609515e618a70a914e649ded88c196b0c90ce8dee98378cb136e3af66f854d8f0df5dc2bad796b60cad8b5ae60f766c10accad656d79026c6f37c6195d04db8e15ec799f5e57b0a71b130c8b83157b37c314215a55e5911e445c67ce30af29c33c458bd3bc26cc309b0db192538bd9522f6598cb37d970cb08126c2ac9504592a1beb597b2cc1945ccbd99b2d64a88d1b12c2ae8b58ab214a70bd8ab2544d95b2bc10a4a95d2841668f82094e06529d77177284534950a7196b0837c57bb61bc9b2a409b1fd170de23cb58b799f57445caf08f1362bcc32f4e1)
(br 186
(k 7 15 0x7c85e4856645e8665792b6584136bc95b2c25e81526f99558410a1165c86f9624d88f0f929c26ca9058b5a47c5e942bcbfa32864cc791f54c0af285170cb1b6538c35cc4c56b05e4df34a8faf60a95e461ab6ce84286b432ccd97b6657947cc882c4d6b2e644bc8204e1215310d6af2ad95a3322c454826ccbaf61965ed8345c11ecc8a11366183e485162b5a7a33a4c4bd96323e5345ccbd82159b4c51711f0e156c33653ac2ca8ad9735ac95)
(k 8 13 0x2f256b320e11be8f9020df6b453ac20e17955d17956c30c63ca716b11f36d730ce8d75848f9165ec29c47cb096b22d91023cef30c23ce12baad92aca84789b1861a5204c88548579862a6588cf5e436cabac26f86d95d07f29c619f218616b30d6105691e2bd5b3bcc50aeaf22f26185ad7922c0bd26c56af22844aa32186186ce8d6995226bcb2e1862422d66959917abc895644654b582cd2137c4a84a98635e5e55d5840a12f490af212117a508951365e4c3056af2aeab60bd0bd23c1be48a4231e4ab3a22e3cab596633a0bd3851709b30ca14f4d5)))
(br 126
(k 8 14 0xbd98a354214cb0bd3841be6a9c61c64a95b06597b2b670825c46af66fb0a0df354142618df3145845ed95161384988619955cc950b122e18a6f877847cc31624aafa11f2b66185894e508e36158306a8b1182b0858a62102b687186a962bc865d312c25b45e42da708ea588988e1254bd97a12acc84b850af245c56d6b16b37c1be6a9792c5855d43045888f868da738a6291b0d3aba09b5eda366c2c4cb5b42f62f6d1986989732b6ac8e08694c368cae87a8d706faa66286baeab08ca97b0ef2c2b58df67425456c6b972304674ad1a328426cc5162c2825cd51562dc26cad0778df35437cc52c45e861942bc8c78af5cd210ab14e2c62c6384850df1cc1c21cc8523c37cc32b437c1be4595a0e64a8c314e58856865cbcac6116ad9834fc1026282e8b68ea2f20ea629aa588c937c306b69852f25ed6f26c17acf82ded191e1622f24da7e9885b88b0fe346478c356c4fd73284db)
(br 144
(k 8 14 0xd585e46798608f5acb99166a845cad97a18a618554bd57445c953e4584c786299e6d8bd84a8bd1aa47853856ccf22d9f03c9aa579c619e67cad96b0ab2f658416e5c8bc942af83c8d19426785095e15e5482bd5b2f2569860bd99e5c8ad15e539ea0b916226c8b16b29c2547a85684a8af56c1bd68d5b284d51a50ab916de8af2ba55422d613142b65088b15ab98d0af6619de1aa2e4548b10aebaa06d65c629ea1720e31366759b2d6bc8b59660ea629aa3aa3d48d5841b62f66198a3242bcd55543465d4d52b4df)
(br 96
(k 7 12 0xc7aea4a95519f11e4fc19e5689516b1969fa2e2b6554899595744c45ec9529ce31b619e13632cbd96b1bcf70db0b110a0da9eb0a1664f467459ada6a86a86aada27a4c48f85c9aac2aea156aa9be0b112633e6795937cc5)
(br 84
(k 8 20 0x899310f722636c8f88561465cc296d14d47c215310a0b1e37d9d0dc9b613642af2ba826cdb1ee6480c35845d55b3bc07baa6619de2ea53b0a1eeaa9922822622ee56b2a554a68c2ac2262372714d896b6142c698ae656c45cb5aaa2be2b666cbdb725dc63d1f674654d8ac211f504b129aba856837917185184b5aea30c6d05859533a8b86791616e5390a7092a0ea162214172284870652c5753847783a85b91f08b23d7536c30c1266b8ea7b82d6708ef4f423c5ec9b3dc6daaa5e833c12e2149b09312e619be29cdb0be83883aa9ad288537cb10db44c2c4ef31466cad85586f1de27a9fad610a17a47867da35ac8f9b61c210e648db17523610a6d96e32c36d7b29c0ea2e4db10e1b65586da7a1261c255aea6f8af89b16f60c3151327a5d42d64989b05097a4385691a22cef11312a578614ad92a8f81949b18a2b4df30cf5)
(k 5 10 0x6d863caa8db2f45b4bc95a708b91550af17914270a2636cd50df31461559))))))
(br 140
(br 102
(br 170
(k 8 15 0x2ba654659c636cd88b98aead618932a675c35ec5ecb9b1e10a5e55b1b12ba654106bd8c19566f982f0818f1aa5790633a32ed8b36bd88b18f336a98bfab62ba65583037caf70c45956de8cd8dd92a6bc1962ac5b8af3842bc2f4a738c778598ab15e6f8bf97322c850428bd15610a4a9c23365ec559be1be2f4d747c54cc9870dbb2f2bd8bdafe1792fecdb062f61be709564db320de2d63bc8b0b330c6d85e86195e31e598598cdb1e5cc8b3843320d52cc51af6418518c19361aa59867906cd9be17a1366f956d5863cbd8bf9162ad5d0bf93614226cef30c24422ca9142bc82ad830449365dd7b37cf7)
(k 8 15 0x1732845ccb794e0f26185395606dad67c85785799f22ccc842b4aae8cc97906f574574ab29c534950cc8f2234ae837922254c3384284379ae09b2be618db11a33207930d5d1622a4678de6f98a0449425e858d4d25438a6944abd22feccad605593f197284b197a718224e3664284cc9a538438ca692a8b822c7097a35a50822cb110accaf209e8afb3a588af1661cd2c489664568165992acdf35415a428bc8b211629c8f8b5ac21c23bc7b9860559c23bcc308b36d671ad56c951832f61de36c708c556cd78b3b2e0db0f73bc7092a10e558c55855d0df0a125430cef2a595))
(br 96
(k 8 13 0x2d630a0faaa88b1367c81d4f730c17a3a8c51626587c99e10635c4388f15633e4596304b87d3144287b92a10a55aba1851426a89545c25c3f46a8ad27c2551f30cdb09719e27c60cb684d96d0b110ac1b0a1671159935432a4295a6f80712f6478b18ea8b86b8af33eae8a70ad96b2f6478bb99e0f7574af554bd0db19e2f42cc1cd852f68b8a70c29662dd6b0ae9ee5ec5dccf5549509b15615623c4a95b13615b2c69f9b68b85dc37c9b2ad7b0df12aca8369830af2f42bc950bd2ac555990af5ed6b354e3)
(k 7 14 0x708ad0615673842bce315512a6d81ee5acd75546d9525e822cf90b398337c5698633c59c30c578b38bd9466f8b38df33d5d24437c0f2d28df06f9364b963156549b662836c5497a0df2a4c52146a8255850952e40a726c3064b9be1364596336c57826c8b0a937ccb05e4a914225cdb35c27c57c4d82c5832ce3789737c2a459cdf35cc30791be6798a0892f428438c6d962bc845ad630c27c4d8c305898a57811e58b0a15622d672e4df354fd)))
(br 160
(br 106
(k 5 9 0x77b0ab396d2bc09b36c891670b396e30c9725459c59c893242da5e8c909525cb10ad92a2ce2c4bd284fd)
(br 126
(k 7 14 0x35a1624a85ccc192e5e861870956161674b98b08cb9ae5cc9718934267425dad5b40a936c975e436d672f43d430c970db254b10bd19d0bd6b5311b95cca15d44fc2c4af16d0b3952b0aea35a4299202f5835d464ada17a2f258ab6d28ae866428c2b4db142d690a6489507512a284584b6967324a90284853244a8a92c595)
(k 8 14 0xdb2f42b4a11670a1254e10bd2e5850df0eb0ad3842b4ed0e10ab13d284778579d637c284db3b43bc758db2f48561428459c599be14233633a614a133c284db21426c1d4c30851d62c4cb19e0d8b0a7096d0e1214db0a11672c25b49e8b1194d704b8e1194584c91427b8214cb19e324ef2f40ca1965dc4d99228423e50986708509de0cba625b4c91723b4678c337c17a4b8c910a6d95aba83bcf70c330a33e022b3e55aea679da1617543248516e33a6143bc6c5611b664aea15f67c3245995637232432459956ba99e15a6182e9750cf215953840971921922845d5d475595384d7254a9)))
(br 100
(br 102
(k 8 15 0x3845e46757b3228f8718df1de36d6719d23e19d5ed672540c165c951deb083b4951865755b6542dc575611122b4508952fe16eb98768af0a130c5b8ab59c5ecaf8ef09f9de5b8af56cd50bd14e2a45b82acb3bae182cd88fae633a26c17b38d171be4287797b35425454982e186c57b0df3ac54daf0eb5cc1be60b36c7b321de12a4d85acef1d629a5484d8eb2dc26cab1e43b46f982182adb5631e1aa1c20d520cdf63d7b2b60f626cef15657863c6f0618debd8549be7baaa1ad33237c5e90a2f2584988585fd2a45e4bd19418698898a2e56c56d9519d3b430d6125438c33a3d9993b445d95077b2a12a769861526f8428a11522f57959c2f454979095136142bc98606d97a2a466c953851708915229cdf0e1152694ed55575)
(br 144
(k 7 15 0x65c6148b86a9861852142ea4295a354df59c1be1beca95d59cc515d18537d7f0df0b72ce1af31e5bceb16737cc5197254314ef6541be428ef0579d62366f95d16b3bcc50c557d8506289b37c59caf16e2be609aa1de1fa8b87e9bebaac222e2ea2dce32d630c5741f46198a758b595d3bd5b0578c12ea30c2dd5d3ac6a8629b619e0bd982b59952ba5b85757b26ce30a912e1831bc4b95e0ab214d537c142b582556b2ba758ca8c32a42acdf3bd55)
(br 126
(k 8 17 0x3266d821c9715e2a4574768df28d670df07d2a4b10cf1671675b4df0df2bc0b747d5904b90e15e51ace1be5886f96336ccb06f95e778768ac9be2b25b9362ce0af2c6659791672acdf1de5cb0a010ec2ace659da306654ae9d62ba6d9420ac9da658509d6193614df0cb19e3bc75864d59142768b756c1995ecb9b7eb6b4a17b5b43c97307694237c37c8528c2d65e4eb1832da6f9621da5b458d792e6978564eb0af0d88f24b9860a913e428979360f24b860ca3284ed1ae2c619325c42b0656425d6737d850b99860fa4b8a718509fada59c9737cdb04b9be16d674b087d36c56ca10c99be4286f8a159c5cc50946ca98a0db45cb582ce6d8eb6e5791462c22ce569be0db1468b97aba80a1614c30ac9ae8b95e0ba9ae3ac3ac6b9864381563fa2e30cdb0db18658952152538758cb07935c30c9f9b629c973d40f22c24b9721b6428b1059097574a109b18635cc105597b5b45b4b107912e2c56737cd5)
(br 84
(br 111
(k 6 10 0x26ca31b60872eecc832c32aceb685ac854c5752b436c5b42c2b1b3e4b8585d51b6c1817cdb2140971edd510ab385eda527e5198a07912e59cc50c560c26c851ee5d555)
(k 8 15 0x1c11131b6ce8ceb9a2f6a69ea085664bd8bdb4aaa84f98a34abe8778708ef68c9f97b332ca8bd9991995557504a84d9615d425c8988713658cf536c6781ad6b3bca701bcd717b2dab78af05b0d72da3693e2b65d55f3d47784a84697512423e4687d0da32a56c951b95d4ad17555407968c68d673d44aa9a0a325446ac2708588c285999d262ba8c12f62eaaa877b2a4a825c7915e62875495234eb30c5b4c181466795a0cf2b4cb16d195751610baac2ca855d75674950db1752555509709b35c4f8b194e2bc598b69562dc67c6d98627e35c2da6db4e27d7513f0fa36ccb1610db5d4254b719610e44c47cdb2b4429c27aa2e13e2dc254ab17526c5e46285baaa2ce1ed7b07b15546c5ec955d42e666c7b2aead8428a112a5b4ab33c2ce2b4f52ea2c22dc9530c2541ea3eaea2aa2342dc952cc12aba94215e14259856ca12dc2ac9b1751564a90a0852bcc53aced))
(k 7 10 0x5b4e30b6b0a2da38c9b3b42b45d49b37c17a468114ed5b5550379c637cd516d1992ba6a833c3b4cb04f9da758df2158557c22e5ac5acf757c30a5755f3ac950af89b15d56c354ab0bd2beb59c6155574ed06192a5741f4bd3acb7)))))
(br 102
(k 8 13 0x17a6ab32142384c51da1526f85ccc31831b15cced17345c33e8f9b75ac30cf70e11832a4df1c31c222d5d62416e16eae9222045084d97a16e468658590ca548758769162ba6098a0b9b32428a905390a5e9c2d285389791f6dccf832caf11f2e66e5991736acba9da38c6ac3b567042902cc8b996b1755e4bd1ab574e10e109b0ca549becb8d88d51770791825dd6f15e2f28f8608a71366fbee0790c36fc1e4d56643b4234df2bc2a4ae99917a60b861be7b8618549da08130c1b930db1254769c20652a4df5d57b)
(k 8 13 0x6585749136cbd1da2ba30c1de384164b70bd26c9112125426cae942578df35438c7685e8769aa2ba3b4b5848af60fa45cbd38c38ca72dc2f43b48d5b417537ced0bd36c224bd8bd38c38c8505796f3b42daae9ee32638c2ba44893244664aeada6f8574f722e5e9aa4d9821de1a532c6a867aba1366d98214e182b595d214c502368b88b2f4629b62d67580ce469862ea5e429abaad65e8953841946588537c166385751822da6d81825088a12a5999e1b6694c53b4a9)))))))))
(vacT 163)))
(vacT 180))
(vacT 142)))
(vacT 131)))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(brp 170
(brp 156
(up (br 118
(br 141
(k 7 15 0x16e17a6589e8bb8bb96e1ec2a42bc895a56734c3bc699670c71a60a35dccb224ab0639a22ee5a814655aee54c979965280d356d5f0df9962be47cdf8af34cd18b55dc5dd3b59c9e81de559755dca30874bc970af91e2d4146778d334428cba98a1a25d82e42e42bcd128cef1766a810e7784395eb393d16716717abb95328c5d49f32d23)
(br 145
(k 8 14 0xc68b59de56d9907795b34c6a821dd50a366413e998a30812d4bd32c5cc54ca32b667aea07995e6283ccaf19e6a8bb17515e1024e8d696a6585a97534c33c5d867818f2a4bb29c6791e1a229cef34c2ec294af1752e45e8678bb95e5a9964387785e85eb32678d68bd33265832d8d1e63bcaf28d670bd0579025a99908d34432c2d5633125d42459933c2f45485a58909f5d4b534c6aa7a0da2d458c2cea09892a64e858c6449d1b49915e16723ca9952688479690b3932ab9a609b0a96359918d5d4a30b39ab17315eb19751b41b41246246d04928c1bd573441a2368592649d35415f2a613e998cc94655c9d1532d5bf0d116a28227cbd22c2be21c2ac504871641fd77274312634ba9022825e9772d56732cbf)
(k 7 12 0x332b595b0d514614663821c972dc2f456dad33228c1b45a956678d35d415e15e629e62e62ee518558a32b64b99e17b2d62645182f56b23ccf2d45acad96e16a07933cab2b6638ad8b495669ace13e1d6354ab05aace2d622ca333c152ad96b2dcbf)))
(br 94
(br 145
(br 95
(br 181
(k 7 13 0x5fc32d9f23613a3dc729755cc61428c37865aee408c28ad8de16ac58cfaee4887790632ed1867c911de46c55b1adf846d8b2fe16eb98658b70a9394c68358b73559f22c132698c696a3ac46cd708b18d11648975354a118b30a2fe5dc7298d67c3547bb469d82a472b325ec6f5751996145d56d0519a22bc658a90344f72442be6893a1224c867cf722c264af3546b8498f719e65cd363567)
(k 8 13 0x5d426cb50b554c264a9b1a1ca19669aee153264cd88f16e378cb8cbaa655cbf872b3e45859c39469abe66cb50d31aabbb460b533ca70991462dc6fc5dcd691aaf8c687b8af5dc31a5ddbf274d50cb0519aa5ecbf9774ecbcb3613b2ce368d29221a65a869826d7f2bc31a369462d5bf5942dc5dccf836ad25ec1964e87b9462d245b1a2d5bf54cd10afb4266c13e6b91e11ea982aec697f57ccd845aa66a82f62eacfaa666cd528c65caf821d5359ccb4cc58cb395718b07baee31666d672e6c285ddbd5e4b6b3e1cabd8595852f6d6854ccb1674cc518eb2f60af6b4b55d541))
(k 8 14 0x5b8999de72832cb533c708b486596a69813223c579a2394ef0e533c31a274d10915045a8b599e69ace0b59aa32c664559a21a28d85acab2bcef0a0b326781dea99670b55accf0bb9de708a09aaba9462be1995fcbd969028c6d69434c5796ab283555f2f61bb63d67336c69a20bab3edc8baad26c45a468d7518f5843bd7b6940d66586bae6346cf867ccbb26778d08489aa66d676356b4f4264b585b865d9f2be5fcba8d327ccb0af11e688af827d5f6b45fc478b70b7326bcaca196266c58634815e42dd7354cd716b0c5af26b8c5ab659ccf0d718d0da15e4889d34450899832d33634990af9aed1827c4e88f19e65ad66aa420de28468863c5e565091504a996b141284d723c5b890816b54cd123d8b08f5d4af9a608d33c709460ef1b42d6488fa26c4584ecd71369984d8448b997f31e2ce5cd8d18d57cbb8da4b822497274d1354f7))
(br 103
(br 181
(k 7 12 0x62c3681322aaea61cb18b99165a8478284b508f265130b5242598ef023d132d56734c27a44cb396a728b98c69695d459d9f0cca3e31cc68b9ace51865a5e3dc19b50d9f1872be142cda3e08f14ede90232c116cface11e1a233645a3e2ccb38a70cf90665b1a908638c5845b3e7458d4f4f10f707b9a229c6d1321840ba184a11731732ce369322048b08b34c13222c47d99694b386596711f32e62cb99163dc22cb39a6c69220b72ce6996a394bf)
(br 160
(k 6 11 0xd29851e23946b4b52ea16e0b554d132ce2ea2ea57cb72c659dad68454c30ea98b1b5a59c2e675aea4eda11bc57c5dcb19670eb2dd1324c2ea3c59d0a9aeade94a1af2c2326bd9675d47b834dad44d8f)
(k 8 15 0x16723c8b2ea14e1468f85cd6317322cc48b996763463cb99892be578b1aee3ddb13c416e4885bb7e15b1ee5b9462d427654cb722cbf08111f1ad28cc69320cd9776b49907b20450872b1e898d08af19b22d210a9aea58c45a5e1462be5dcb9a5e33e08fb36634bb9324b858c972441ec54d5b18f22c538cb205211ee7885d48996a2261424591e0ad92e908bba264c9a6175634518a995f71423cab8a98f728c204cb6845dcc6862d7725c1cabbb122eab999f2dcbf5e44ec12e4c8bb9462dd5b051aea14697a1621653859ca1b1a3364789088f1468f9160b73c431a31a4c96e4bc22c8f24442c9d847d6722ca31ca5f847854cc782dc5556d211ca13d634909224c9a623e5846b57731a19b22c5d93b23c23c15344c8f2ec458e223e5859308114a23d2f09792117ebb897b1a44c379612dc42cb3840885b1a2a91f2c222ca32d587)))
(br 133
(k 8 14 0xad84c86a89990259b422fe56cb71d60d32dc6b8d525c47c16e31a52b122b6d085b8eb54c61c68aee5f8df9a103693271abe15b37ec48d7aa63262955f05fb0e36668aee17756ca996e438a98eb63c1d6788df8b72fc2fcd35ad7515b0bd932c496319357c2be1a65fb465a86986bb0ec78af8af17e14a5b86b9690d2ad2b9b1e68835d930c4b1eb485997e3ac57d5b5ad3d02845a9c66386cd7f0b514a6357316363cb5b0a0a512e658b30d52fc2fcc397938d770e33ad2f)
(k 8 16 0x30a5a415652996097a8218e244a52b68988996a5b85a88b12e56ca305ad132dc16ab595f23c978a32cc5dc9d85fb461e2c783785189d97725c264b30970da44926c38ad92f27654cc7a662ee185274ba8baada2e82757724d41044aa605fabe369261662b6a9a6613a6f4baa82d080fa308c6922688890c58de1849d2dc34c32c13b28c59c8d97524cbf17631c578da28469ab60cb2ac699120af3c4634d308b037ace4e97e1a62e65fa421ae2ac5d8ef1b4b35acd5))))
(br 158
(br 181
(k 8 18 0x18d33c26433c62d653ccd309f05285ba4665ae613e2bcb911e15616eb997e17205b93e91996123264bf18ecf826467cbf1accf0cb17e1bf2fc9915e24633cb93bc3bc3e81a6c6ace1dec99321b95cca12ccd548427448ca538463c6fccd96532a67838459cd729433c4bcc9902ca8c496732ab2b825a86b848cc4975123634cb18e2d4e10918cb3845b9a6548294d7123196708624e134c3265a96733ce505a4d52fc2bc64c9d2ac7885587899e20c468708559aa2c66784696e9185b8cf08591e7096a167167294b49aa167594cf2fc910ab0c792f16e5a8f30b533c55b260a51e65a8cf16e2fc55ad231e32e7786358959c2dc55afe9194e13a1ca5a86a97eab82d4558c49c22dd232b615f42cb334cd1)
(k 8 16 0x58d8f5ccbd8484b921624233c4bcaf8c699e4984e921294d50b199e538519c2c38c7861d892ca63c196d194a8584e8d32be61c5b9233842a46b8b99e6246708d365432656d5f3362f6ca8395876242cab196763ccf2d415e2d45f8f329416764ca54bc1962fc2fcd52941aac9956af85ccaf96717e2ce5a94a6786792f1e62ae58c2957342db30ccab633c16361cb997b42cb48f35942b68596919e3cd891934bcb70cf0cf3542d4468b199eb489b8b319e0ab32a52864ca733d731632ae5cd6942d8f05b8bdb3ead97f0dfafe5ed63077afe16e32c2ac518cb33c798678b511a16a7998d6c414e798bf96e2fda30df93a1220bf68c9d634d56256710b067ace68d89189355730b9ac62b6bdb2a2f656c31eb1ae631264cbdace156354df8b75fd6508f19333c5fccb17b08f624c69c209111a2d5892f6594b70bb0a51bf214af0cb1bf2fc9d3555f48cd1))
(br 182
(br 106
(k 8 14 0x918f117e0bf56c6344895748c314a2b26cc8af855b1e326b580af16b28cef664af98959c7b8694ba848b1ab5995312332af97e16617e274916b5234cc2cc5288916748c48cc8972a0833ca30c79122e41b42e94a244ab0930cf5ac5b97e14a1b49712f2d663c8d02dc8b59c8d83bc4891a2759915e04163459c59c2bca5634d19ad1b42ce06f59d89322df9ad1ad322126b3abe19f59d772740debf8a32ce11acc8d695e09228c9d214bf0b39760ba18b28c850a30c5946b398d1b406f67cc69771b451933274bf0c590a5b8999692bcf748cd1)
(k 8 15 0x5a8cb0bf34c6b86b98a2ea0752765297e17e978234bf1464bcb734416b22cc38b908b0f248c5296a27614a45852ace6891e08118f61cb51751ee0d729587344a31910bba42538bbaf26546645390a0c75e48118f2ee6247058708b1a610a47cbbb0ed68c98d5ace33e909895ac6b42144087948469b2a5a8cc92129434c1a64796a2dcb90598a33c4214bf08b17628cab08b1465a8b396e688ba31e65448461c40b5a5a86652116ab585a94a16e504b59722422ce22c5a8ab5ac28c32c8b0a33dd2316e6891a678b386996a31c67827477ace68816ab39ae1de5cc234778cf16a2ad67344a305dc4694e698cf16508108d2241756934cb50b50b50da528678b58cf6fcd68b5b2a316b291a08d3bc67aee68a422ce5cc5cc5a85a996c78cf4bcf3))
(br 78
(br 214
(k 8 15 0x1a234c17e4b8b33542c630ea992f1211752fe99abe5dcd51722d5a1059d850489a234d773558f01bcaf0491a5244bf0c4abe12267cc49931896656705fb566657b0ab0f2baa661ee1772c668a420d14ecbf654d548c2d421ce52dc2ee9096716716748cd70b3a666a8bb85997724c31c5989092ec7877a46689e616363c5b9892be19634c4b8d10b72d5770409332cda10b38b363c25c930972dd850b516ead8204a3068b4633ea08344af0634af32ca70a31966b8b34cd6708f1a2176518b91662dcf748ce1)
(k 8 15 0x6b93b294bf1461ca9784bd95266196528638b3196a08559a20cb266b38408d128c23cf748ce102e9c21ae2f672b2a61cb704bcc738459cc50d332c2a6c297535c2ac19963d2348448ca30ab4bc29575344f30b716a17e6b852842ca53cc2421de4856b2ee23e3bcc7859b32b39e6469a21852942959908d2a416728ca508d3dcd10688d33dc5dc598658d32a513654e102647ba46c48cc8ef17e246488990bf34d850779e22ae22cbf1b42cc23461417e2ec8d48d9912334c9904c97e488599429084c9771a135e34cb361c1963125fa462461b5c1199175684cd95331ec285f8264285991225f8af0bf2ed2312e2be0a1664afa4659a4299811a5fa462465982cebb94a15e32a332af8ccb125dcbf48c15e558b30f748d8f13c0c7294ab13b2ee5f8558528624cc8b21848d2fd2324406f48cbf55cd13558d))
(br 70
(br 198
(k 8 15 0x2dcb587996a698d7053834d672d49099961c14e2652116ab599e23e30e6446651b28c31e4782a4ab1a68f8bb855a4677a4224204c956908a322c2e659cafb320992beccad65f8614a361ccf0cca467b8294b58b596e5fa16688998990a31992fc194cc9ee68833dc92661234cc19e1ee15e99a46c28cc94ae48b26b424645825c529692fd1b05da462d62dc678b3851a7622c5d8b71369197e7b9a24881a28d97e09d926488689162e4678ab3dc59c22d332d624622c2468dace689761232642e56b2bc6d0b59761562665f8249761662fc8b6641a1116cc97e2cd87067ad62dc658b90498cf2445c8b39761225b9a208b2fc679427b8246b995f4cc5a4598918bf166b9ad630e4b95e07787799eb593269a426a8678d10344a96b5230899721ee44dad34c34c518af2d4e1)
(k 7 13 0x3225b9a25f872a5e0484850a5394a70e5264484a1654132698e561c34c2e6c29ad5041b4909325c85f8a30518b7244624b2916215990bb61c55c294bf12f2ace5042a467b9a2678978cf0a31992a4a0811623ca359c7797348cd101e4c5152519ae16761c25c31690ace242919a231461c90b22699e61e63dc978a3052996142678d344c13332d670628f2519ad48ce1))
(k 7 13 0x859c62ca6b88d8c399e167204af2945d42ad530cc92e14a558b559454c7b85aaca6785cc8742cd11210b30529e21b4af1761762bc9726455c5b8678c7052932579e20af194789566887b87b8cb332344ab18e01accb48c689561a24849792e2d66795e1a25b92203bd6b2cc5ba42509aa246123664a505d4cf22c14ab39a25a84094218e1ae32d231421964b8b52a4e1))))))))
(vacT 156))
(vacT 170))
(vacT 122)))))
(vacT 129))⟩

theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, true)] (rootF 4) := cubeAll.1
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, true)] (rootF 4) := cubeAll.2.1
theorem cube2 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, true), (170, true), (156, true)] (rootF 4) := cubeAll.2.2

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
