import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H3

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
theorem closedA : ClosedP 2 [(0, true), (120, true)] (rootT 2) :=
(pb 1
(up (k 0 0 0x0))
(brp 0
(brp 120
(up (br 174
(br 142
(br 146
(k 8 13 0xa79de1eea58ff2cc508cc9525ecaf8509de34d47031d6b29636ca107595218e166678e31a6588658a311a66a8ec081366da7e52d730a909b0cf32c2da67942316284a717e7585f4cf0cf09f3ac69a8e0a12fc224bb1526d84dceb30cef06d9aa1b64f85199e19e699eeab85f8891661fe274c11420d3274448a136c2ccd10cb1665a85a94f0d33057d0d11de1a2468689c62f2698bd8d30d357cb351ce716b13f09b34c5d86992e7785a4ef36c3bce31572da192779d611a3442ccd508d2d4e705f8b59366a84b889334284c13dd3b)
(br 182
(k 8 13 0x1571a6e283dd5762413f38c688d32640c5b569f94f2f465836d3f55d8946c27eb989fb0255c2c423ed296a2f4af85991f504cb5d40d119e4991f09932c33c1321fd3f29e639425a85a8992ea54832c992c4469e62e639c47c235730d11892d5574fc664142ab91aa38498b52d616aaba7608f94e2845acb31362ae3ba7e2aea78564a12d214247da951c39d3b2f4c10e89a12b2d28cdb42ab9892841a14fca15cc39c55c6545cda14fc4fcabb1251ca1704704608b34ecb988b4fca38931ce1deab8b89891a5684a394209b17e7b8ef4ed8b02d6d09892844d9e62ec304931a6ab98e2ec6d8d31de38659b269f8d0a8e3326253b47c684a3af21ab23e1694fd57276859a159cd5)
(br 194
(k 8 13 0x196196748cf2c42ce47c589963cc23e6483fd4b09f1663bd4732ce92741368f87989334c34ce70b30e752ca7839d4b29eb38459d26585488b10b3126d9420ff0e939c8f99604d8de798e90b39166599e469822fe5dc47d5f57c778d351ca0aea2be598a596b59c5aca5b12658738ff04b95b284ef0b315f3fc3fc7593e1166786798726c26cc752c42c5f822cbf3ac33cb30509b633c0c25098e4d8e34fce90cb0a39fe7584d8a395228e748459662443dca133c59cdb09fabe71851cbf34d1b2f42fc6589b85e9ee4d85097f3bc1a65989b0e9132c48cc84eb124482fce92ce488ac9892841326385e922ba8858a11debf9ce13f34c8589fabe2b25e4749deb98a591229c598bb1a63697b09312e21cc714616b4fc132c9a964d86982649b64c5f8a71933bcb392209d3dc26cc712e28ca147cd5)
(k 9 17 0x5085097a19e51c8d30418442c7785f8ef36c1dcd31924e84e9621b6448910ff0b3304352508b32f48d3a434c2446997a2ae4d87b8ff2351b05eb1211a1166a41d66593a5e9d21893525e9322ea3445d4b1069045b1219a30da12f25089108db82589aa1c12845889d3a5fd1942be51d7513a3dc30c6489d0c92ec5085898e1164fc6397a748bf85e9d25183a4b118e344f314f1673fc7b87b82ccff57cbd07fabeb998146c4ec7484ec659deb587ba3613a2d42d46795b132688d0989284264a91923a55703dc7155c1962f454b622ae34455d4b33c7f97ac4a3619e3bca311b26416a388993127981fe4b88d99e3bc4dd892f49f89d0ff1de1de638c92c4e914f19e2e655c2b6518ab64cef0a15fcaf82f49b1de4ec50b126ac2a08b27e2844e8bd3a44c83a47baaec48748bbb121327b86daae8dbcae081c4baaae264c48588a91a2798a38cf46c0a333c38a659de31cb13a46942ae63b426aaf23e82c4990992f405faae8d8aba3e5eb1217a47c27e8584b9de21667942244d50cb1aa0cf26c8d1222743bc42c678b89873bcbd2843bc678bd2c4e9032c9d1c427432ca162418926c3dc1bd1f34c9d0ea3123dc688ff03ba3e32ccf2340f72f4db2165098217e0b3234b10bf0bf34c509820c712e5086587797e4e88d2f4e913419e658e2b4242c47c47da119e6a819e5e8bb4fce90c705e8d5685570515fc18e9fad62fe3a4759572645dc7486aaae518ab8abb562eecc84b9ee659de0e90e224432ca9684142d08778ad942ab93b355891f5cd))))
(br 117
(br 116
(k 9 14 0x19615932c51ccf27c5883fcc12cc55c5884949f0ef116589961760bf3bd591a62924d8a4b2a17e3bd813249d055cc133c06936cbf274a10778ab99e1de648c72c40ee1de498cb0cb57c9a992126509763e865822ccb0a131d5f09f07d2ae4993b1969a83fccb234b519d19d26ae086d93533a26a46b121167343fcbdb3a33ac493b0ef5247d0cb19e51c6db0a19e51c2f67f8c499e4d8c28c28fe30af28a38fe8d863b0ee08d098567431ca98b199e4d8c291aaf88782657519c9f89d3bd810659fe32443cdb0b1af66789d116348651a49e93610e142678c715426c6389709b6847d33cf2883b562fece8a79476149e8feaf87f8cf23412628ca993612630c2a942779356a4356d49810a10cae68d08d0b8a6a4316d0b4a9e8c0860af63bd8508b13231cbb8c313e14230c4c9de2be2649b15f2359d26aac97a0438d21f445830cd30cf22c9128c5986183e9925a85dc5f88b3249d0b30b31b424cc70fa2924ec3bc9322cb106484596219e3fca31f41f49706791625c8d1331161bc9d2f4c5)
(br 98
(k 9 17 0xb133c31ce70389a6142cc8508bb9de284c712e29c4987f13abf9cea3831d4b3fc39cb785491e3bd5702a94222c3487d33c6045f4b7aee0ee39c518cf52c5255726a162a0a1eba873863aae609960d31873243b4c70ed6c47108b1a61427684589728465ca906f2745d0a913a9a9ce1422a4c313f0b69521ce508ba34c9307d13a64b3a2fe3fc2f5470bd54c51ca98658f610f54c9332450421e9aaae6183e96d0d22d41a49d12230251c9f9424d4e75d424c4fc598a939cc141c1ce4386092619e538ba9620ba19e174d32ea17e33d3f182548be8438931869d89f8fa2344889d146284770679074fc8b0cb049a7e73966798a9864865a8283879a7e0f62fd4707719210e162a38bba82659fe0690a48fa54822ca717728c5dc34952292798e2d88a493f0459622f547147302bb85e8a4afaabaea304cf46c1627790f17941c28c508ba96330c4983bc9334c63ae609331c58aae16a0d2468a11622ee10e589de1572c45084591a879960284690fa838c71de658839225e8508ef0c131c58853c5653728cbd19655ccf0769221590ba508da2fe1423d8cb2f461456ca12d4244751a917a3e81e6ce9222cc8d0cb11e0da499621361c122ca114e12232cbd0fa0b35fc8d1b326a24cbf962348ac98273a720599922a43499603eaee54cc94ec3bc2747784e952658a795760455d3b30c0ef334c32840fa2a4cb0cb0cb51d810b5069284488b68c08d2244a955ccf04394230e4dca794722c30e4888d03393a1864888d1a4b339d25)
(br 89
(k 8 18 0x739a6ce97a1f44688f0c72d46683e8ff0ff0a939d7505aabe2beba96343ccb0ff13943ca31393042749d85fa8e1526389aa6e4fc4fce73cc1965dcbd1622d42d4c30cb30425cc90b53341fe57d872fc3342f4bf19332c2c54951c57c6687f8a094957ccb0972a6648c69b687a362dec28fe608592343e85a86091a27c890b526457ca10c127415928ebf91a0d20671c454c7f5fd5f060ae69a97a11a2d4a908d08d09f26d5f05e9363056d3341323044ea6a0932f44e8c1234668a930c264548cd31c674608438891c40da3895209b0e25e9320cb5d4478ce95309d8fe4f8ba0fe3889d9323e99217751c648e734d0713f04c96a658659ce2840fa6595213a2f626e9a8d21ce3fc8d08d28e6698207d2ee51ccb32525)
(br 80
(k 9 16 0x604bd5d4cf0378fa1a4a285d32c32c8398e0cb1f5250cf30411b2f47699e3043044587390f2f46385eaae658639b60e0883b9a3e99d24ac086911b33c614cb24a674690c317a39c6d8fa0fa63b7a1853cd9511b19e31c83925244a962413e55c4b8a717e1ab2ea58cbd39c39d4732c11a11a4fa0e2fccd0ba9961368d8f308d09f55cc133c28e8d9071e60d2608e71711473423e8d094737a58d8128a659520cf1544596309b304c75ec0c74fcf318218e32c15265aea136234c155c4fc5245cd3f2ee6782fd7551d1b05a8174b551ccf14713f28e4f99a0fe304db4956d0b50ab99e334c10bd2b2304990c10a597a51d75175049a7273916182296ba95228e639961962f46193f18d36c292a79570539c69f99e17ea3a3627233a5d85cc234932a66acb197a2d45499628e56426ccd2fc234668c0952618ce82f53927ad4822d9d334c115912663a0eaf8668bd1391395dca39960bd4e451cb128c24c6daae13a2a630c5d57d28e66a0e17530c30cdb49413b2beac83f97a48c2f4a5a8e274cb1970c35f4a386da4a28e29c9ba46668335252ae678c7304ef)
(br 71
(k 8 14 0x1928391b013eaf99230d070913cc3cc5d4cd2c424cb552414e668779822ee2ee13a608b13bcc3024cc941c5888399a4e433a4f4693055f0c918e305230c91592da608929a65b47791218246869922668918932d45899eab8274c117e18e5a8b139c272494cd0cd3040c33bd0724a648304a934c3bce34ec5dc5dc53a9e19eaf85a97743c2fa33d770ff29c46d0f2a42746084688d8fa274a955c48c7998e1252743e85491a26426c2fa3e9524d4469621162c65496a7384b8c70b10a5a4a4eaee2ee4ecc10d32ea305573bccb)
(k 9 16 0x41c648a911b2761924d96a1e658813e24cc70db2649b0cf09326d1b2f40cf55c5d45e9de17a2c535734274302929b13265fd6312546c1812fedeb9aba95209d6248d84e91b6046243f84957756c53d812e2272a2b56162ccb8211616a648cd11b0695d426aba9925e85e9321ce5dc22d891395d44c9621624eb521b11c42d44e8a9162c485e8ef177302312de952baa9265841d3b0ba99aab8608cd1572c455cbb0afa0e3fcbd1ce20e4944898e4d846cbd1520348ba548bd27455c7398218627c244bd09f17a4d99a2c439c274ed1072f4992fc2a45189917a718588739821b65e86099a5386185e98e13e0b131cb15dcef26a51aea1628d89a8a74d4638879232c56f0b48d21fe58abe458518552641324f93a6585189293a24ca33bc1b63d8931965385d8a72342ea658a72f42f49b022ccb4e48d8f32c4cd0ba87fa36274cb18e36ca9125049a0e4d88393246c7985493b2367188d84f8b127445830cef0c343c4ecaf95327c41cff2a4cb3247d6745242d46686797a1822d45e8cd55c34c79a9219e34ce729c41c152698c91b6ab88d93730e09334d072ae5e9490b539c9b09338c5240d21c433c9b1a68d8618c918d335072f4798e72fc13e5e8244bf1522d4e30b5029c712ea8d97a678778bd04c97a5f9921075d49c9251e6668b214632420e6493636c0bd1ec9b0bd28c7999e051926668ba89c99a5e8e70cd36ca70539571de5e8c095733ce31f58b0604752a439c9d0a92d46685484c826992304b519a1265247393a4d841c9293a778588b538c1d45a8c10608c95649d1621ce4c86099a5f84d8b119a3048d0608712741163884e89b164b509d2642648d09d2a4cb05498e0772a45899e2ea26c22c51d753bc26cb50311163fc1fe459752c4a9092b026748d13a1de31cce9326586587fa72668ba8f308d95222c4f9c533a28eba9961529285d99d264c91f579))))))
(br 137
(br 131
(k 9 16 0x1662fc4f8235670c127c57c2664f9365081c4508fe27a4d97a0c127c4cca117a62846cbf846adeb684698a57cb332c46c458bd19a314ba857ccb304549862c62a62acc512213e0fa5e96a2640fa5e94274818a2ae57c9b2ec2924584993e2f53314127a2d657d4946c11e13a538b32341bc3484e9422462e24f92662a1e6185ec6290f18d21eaf89b22c2fc4f93a1165a88593b24628a4f9766581bc479425fc23c284912fc23c498ab95326e4f84fafe4d824450aae17aa098a639aa0baabe0de5e85e93e6584e8a90bf11a6a84586749d73c6f47b31451cc104589c942628b495218a6ab329982744898a2d42fe6289b2f427426ca116a314cb0598ba126659528782fc4b98a26c4cc87996b19ce0b514e2cc5f8fe1325d86589f14e14e27cc30bd16a7384f8b514eaf846cce8f617abf9cd2cc8d0c11592ec5997a5e46ac9db122645fc59982166a482c83d9665cd9d2345249d82d5495e42ac6acb359c624ba8c12f407d6f4bd18216646b3a33a2f4991fd6d0c72665049d8235795242645acbd11acea1618e15613e19d1f56d1744c83e99d234a299633a182469261da2667f94739ca90ab9863cc6399d0ba9221f4bd1331522444596317d43ce70c3a1e9d98a688a39570274cb2ac4886a90e2344c83b986b78a38c32fc73822cbf16b24621648d39292166a3ade5e8ce99957cd3)
(br 127
(k 7 11 0x21e1ab52c51aea6584c831454996a58db3ccc525d5b1822cc3342a4db6042f59d0c15cc5dc608518b52d2a383e88f166449961b656c2a423cbd18a334975251b05999d1b64ec9b04c9367384d9969c8af81165997a2d4c308d11265825cbd31c13a19646b5219657c4e8cb8c726d5928a6084b8998c316a5984d8971222925998e1ce31cc1314e9)
(k 9 15 0xb789b88d9e65995b0d35a44ecc10bd26e2d26587992ebf88dabe1aa2367993718257d87147272bb8d18b12fe3cc46cc13124e54f0bb9690871aa27c589a66942c43556957c1826998aa3aae2ae2b255c564bd30426c628b78ba93e2ea628c155d2316631225c3a57f2723cc3cd5706998955c624699aa9183cd570db284c153c32cab8bd0d31825485d469923182abada2ae1aa698c10d332cc551cc71591593425dccb0d318a2acd30c731434d8953c1a61a6c4a964f836d9f67425c598c157c2cd753a40c157cbd8618c109b31ce90cb98a6aa9625d7f0a918a29e458598a798a638b682a597312a597b3044b9e618a5ecb384b8be98217d22cc553c3042cc4b8ac982628c3936638ad8a792e2fe5983155911a60ac617a156628a70bd2c44f9a69c8628bf0688cb17ebb89e9a65b48905a8c52ea4e479aee4b84f86294f07d2ea4f84991e6386288f30c25c5d46a98e3944e9361aa13e749a62fd5b09e96a27c314a108f17f1c357ca167411a2f4cb29e2c464c51d9f27c664664c73125aada0a151cac94e1a132c10e6394234256cbe91e29d450ac8fe0935b4c52fcc155ce702f4b336c55cbf16916936cc318a1426a825cdb4e415f36cbd176314e90749362a46a98e16609716662a7208f3157504da724c856cc704dab65e84898a08b2342fe4998a599d21874e46aaae73837855ad619a0e51eca908b2c457c5493a315690bd09b18abe8bb97d17411a7393b2da57c1ce5e89f156bbab21ce4ec930c29526d92e18a23430c7382ec8d16a2844c8af93abbab229261462afa1ce186b38b488db0aaf93b24c11b5a4c2abe6d96617629c19d2745389716aaf8e20e52eaaf9672ee3f817a72aae4686043958955ca90638fa628ab9755b52332d0f)))
(br 127
(br 101
(k 9 16 0x2685d1164c8c93b42464c9752f42d4c11621da2e6599121826683dc6251b1235d4bd0b522427cc91252c448c991f42d491916296ba9621125389909930452c9d059b662eeb9a3608d9824e85391b116274b50b507f274b30a716a638e2af811f52cc11a45a9d22242c49d1323441466797a3e85a8bd60443c5d4bd0bd3dc6088f8f717943cb514f46d6d053a1e2d4458a597630441c6097346c2d4c757c2d4224d107d2c43b4c107d2f42f49d0e73a57b26c0639d233cb11463e89d099159274c109190707b94622cb31f448c43c7b9664c84c982274bd047b9a4949e84988f0f721cb1ada2644949d0711ce3a45d4d102388722c4e9622ea1c45897a3e96a9a819a3045e946b7848c7d1322f4c716f27417551ca352cef08b1461253dc8908946cb307122c23639c7b9664c96a16a4e8514739761475651b1ee52cc10b320e09b304524608d2146146608b51c47343ea726797a11b674458ef272494cd0b51252ec46c7b88d8fe2966084f9252ec890f714503d1f42a9761823f85d8b322c9934452c8785893a11b2ccb508b15946cc117b28e519d24682343a86a1945d4a497902ea92448ad8a58895dc9db3a189735a1033cbd17b525b10d797f524e6b121497357508913b2cca5b3a495bd1f40f7674448fa1743289d1072f4410710890824682d28f84f4c359cbd2f23283896a0b32765245eb122364c9250f728222c8db3a292ba8fab687383e83e88f94722c28c8f13d59cbd33c1f4b31a441c6c563182a29520cf1662d4638cd0ca5882ec5d4b1907166518fa3486785196a38833c28cb346c2ccb51761463a5632341411a43d9d24e846cb688d8fa6789d2a46a4ac8cd0234b351c54a364d4a793b304c5)
(br 115
(k 7 11 0xdb18e4c84d85a823cb509f91a489666885996227e27e4889991e62a4a0910fa1362cc9931c1ec618695257f43c489661624b87b2cc4f8c991a26c55a7e6283149717f2cc3153f2f4e903bc5f8b3494692b251430c59ada0ab0692745d83491a929752fe62982055b0618264c930b50f6244b34fc27e59ac61252ac174a91993045045b53f2ed3317718210e9f82353f13f22c4cd6306096a5fc972ccd10c51760a94dd3330d07)
(k 9 17 0x6898e1769f85a9d220e4c8a31075d4166a28e9304514a085b46298e9f97b2961a27b9e60b320e4f429d3f182688cd0628e95049f94b33d1b0db08d33c2ec618cd14b31458a361ca4c85a9d21d2315076045b45b4bb9670cbada5dd3f2968d8a5aea0cf1f49a9372b274827d3f41c33c1365889d107264469d21b61521c4cf01c58557c6c4c491a5985493d2fc28c648679862cc9b15f2f674828ccf2ea30cc546d8103a458c8f33c6d8cd4e46084e49f97628e5189b186838648624bb344668af843a7e51c51ccd94b28c4fd7319324ccf0bf1666d81f5a939a31419e1dd7752cb696716d4f4c346dab06cc6da7e28cb307d1321c46387799a166264db4e411a9f8710714e4c1031d3f3056b0c11662c44c88d10f1f4e905da7e31c27cc91a283b3a5e8345070a918a1a283b6219a116548b32ec8d3343449113a1a25e83e952325076740598a91f5070b31e6469a211a588345a92fa22c6397ac4841db104ea0ece883b1251848854a0eba83e8488b33143246293a2343026246c4c48fa2350f2f4e90c3af613613e26c4897a0b317ac491a11a549a21a21665e9b60d12a4c9054891344c50c533433657c6bcc2af6d88bd891162748388911d26282c49b07d0bdb664898a2a575046962224548910688b143c2c57b1f42a4614691d12c62cc7d10f5b458c912f58933d1b5241732ec26c3049331cb1863946748166b1a9231c2e65d86396658d4541c0c107d2d4549a22fc669ee79836c6797d2a42fc6bccf5ec61467abe1a257d4b0cf5b412e6798a0678bf624bb946a78b68bf0599a2628468798c52c43cd7704f2cccf15f36d4702ccb118a2d4cf17e0fa2a45a8ce9d135262491132688549b614619e6299aa0a368f85d89b99a060939234cd2cc5f8748f331423415611a2ec934fc6256304fc9f2ecb341c3dc3dcbb4942ccf33443342f5390a3166748f309f3042a54136d3b)))
(br 97
(br 131
(k 9 16 0x658629da5f5390ed17a9b86a8d317b5d5491493242d4b496b1921ce4ccd58c11a6196b78928c5316192ce8cc8c519216abaa1e342342cdaceaba6a2ce2f4658ab9ce6053d1671da34eb58ce96721e65830ecea1e5d4699ce5cd410cd16b19a1a95acbd6746ac355c148c674ed10f19d31c674cd2cc64822ced7943b4468a95e5495b44dc2853d074b526049e9ce3026584e55316d342a0869a7ad58639775cc35e48c668d78b3354691922d6c38ba82a5e52f2c49da14274a92b18698cc9823525b575199048a1eba88b13a34d9d04f97955c659812e61cf54cde91b33226a60b3a9982ea58c6998ab98ba8c50bd34c244508d33359d09911a60a721774cc6389aa1e0a321e4cd9d2f4c0850839a1e31c9f146ba8342ba942bc84f93a66557022cc54cce715f302b1a6e11646c738a119d23658cbd0c109d2ce5e863942ab85e869932c0a7a2ea12e3446689d1a6ce8488a10d26a8509d21335dc46cde846996b79563b54956428442d672a633a3bc27cbdae60bb5cd6f0bfb36126b9885976ab8e73042fa3a5490d5674304e76f434212655d6b2926a8a99a20b59766099a39d870bf10b5cc2a44d9ce2eea4ac619a234d35141a24e5870bb04babe3bc48c4b93e6083b86892e0bb3246893e2fd8706f11e3bc1aa5d93e2fc9d55c2724bac62ae2fca318b2f617b15612665d9d3549d0c50d5284548c90bb9aa558ce9a23b59908f049a465ac649aa13273b0e13232e5b4bc9aa6256343d3b)
(k 9 16 0x2723044e57731d0b09dab626621663aee304f34dc2daab94929e2845d445832d232f64b8c72c6718658b697a29618162462a9e5b557159056cf35f54f52455d6f1573025255f46c0519969ca9e17d32c7485097b30456c5b4c128c19a59ce52ec312328c117d73423ca16ac1d2ac8d5182cc8a4aea06929c59cc534d5742ccf0c513932c32d570bf19e798ab85a46293a26ad5ab6458ad9a655c22c971353042d46098ea78ab9a15b429e4e9b6929ce32e24a7389daae1ce1aaab84799629e4ed252242ae4d45d94b224638d35dc296658b69ce4ec5e461d452b2334b497555cd78518bb29631cabaee6084ec8f14b1a631cd514f0cd4e4a304eaae5dccb0bdaae608ab9d2ad8b985ed3931c494609762b2152728a31a119a2e6a29593045b57555c57c9a97d2b2a5829e92aae6999e14252c1755dcd528c65865a4a18e18e18ebdab22ee6993b4e5233bc2b25e8cb1aa1521596755f46c9283955717316d55c55d3b16b2ae658ab98a6a8c4854d6d674aba3616246c5e8cd18a276c3a721ce55c3256d49569071a7205ea725d45a91e264e71392eaab81a2cc8b318a338b3957394b18728bfb5e12e1a2518e5674b3aea658548bd059d7b1bcbe8c932d1b15714209d3244b84bab23145b4778c55accb355770b9afe2b217a285730db4ed390d55ac38d5706d9429284f897097274728e194b59c6744b916296ba810c8f12e315571992ea5385d49758ccb48c2ae0b11f435ee697a0fa1a4c505acc5524a0adaba858d492aec493932c246b98285635dc55c2853d5b5250ba9572c6508b99262e255cbd03e92e2345188b32cd50bcaee0d55b55716b5251b33d0f))
(br 102
(br 146
(k 7 10 0x13f34213f6856b2c63cca794b33c2da598b69e619e51a8ec0851c4db0257c779b614f5dcb594713329eb6963051a8e36c36c91a9ec099624619e1c6162c0863b42a38c95b432c27cef0b111a7183bd4719267aee136284db55c1767b8b115616210e698bb3bc354bf083a4609b48c718d33dc3bda127c176778bf32426c304ef36d3b)
(br 156
(k 8 12 0x2cc9173426c8d085977734a10ed14f2ee778f732c42c838f71771462ec24cb13bc7d14f20e628778a314e3b41de488a156434c8d0db0ed5dc87843c8d56441d5f32d9d3dc879071f4468d0b9aac8d48ef31454cc1860891764d090b2855967434250b2a1a928a678509de3dc41c7b9e6c5843dcd33a0bb0f732c518fa778e69a61de32c6998abb833c85a0e3dd635cc342b583cd8b2feac8d89a15f43057906089f92227e50ab2ce83e99d654216bea9e27c798ed674be81a648b9a39a50b4265439a698f76c448c48d95342e0860af2bbaae0cb8bb22cef13f43c0bb1f4459de7b827cef41d3b)
(br 106
(k 9 18 0x11f524524a1654b898d3423622ae079966468a15ec29ebd936342afb820a37042e2e0962778fa0fa07d27633c9b0db57c858ef2857905e8fa0bd245a108d162c685ac5dd576844ed8d2840fad8aea19ebc862d7134218b157514a7b425fcc694215718250af2858608b1175244d37343cc6d86d9de2ae8587991a21610b1f44694e2ac34c779622cc50ad61660aba7e4dc772924e8bd06a13f18457c8b11a13727460a16508538539de2165f89b24441c29c6589f9428588d0c71232d25e9de3eab208f5ac5f8f30ef50426c4fd0b1ee17e5d4d30ba9a626cef11f504a70ef0c72ea858a09a1175564919963dc2cc639e63eaee20e3dc458d308b3bc5f82cd6b5053b6742aed28bb865449912e2b3a1ad62c4fd9d1a513f675575c40b5b668f8a0b3a27e0934fd9d5cc67557224126f89221160858cf2c63e9362fc912f4029c736951f0a755c71573183039a3ec9867b16e6a7e1dea38aba8a50b4211f2ae4eca1292bc816631c508a74fc4fd5742c2c4f70f3234234baa1e12214eab8b114228cef06390f4fc28e53aae2f611a559b352451d450bd504cf0bf9425a8674489734fc2d4564c728a8f86557118b32ad09452f2ab855d594ec47d410ab89319236c891791b54926dd117732a61d6b2365fc29d572242c8b511a3041eea2862da123e5cd3f2765085087991b2ae4992313f2aeb58d22ae4eca097a52457cb48a1049a1e17e29d570a131d3f276342a283dc24cef0b336c8950426655c890ba1ee41c7d16b0b32248d5259d7056d)
(k 9 17 0x3e848d6b1662342347d1a427c890cf15f26c698c546c2ac5ac6d9ee0a10a1234bd0f727c55a0e28c2343dd6b1b626d1b0ab93a1564687b942166448bb8db1ee8d88f9772362368793728c48c508fa459462cc4e89b07d284bd1561222f4d31591564683d8870cb27ced05d8fa34c4e992838bace834c328678fa23e09f9a2469660b341c910b328442cc710b1a6274bf674234275b1142628ba798b68f729216d31ca117e142524cf0bf142ab85a8f70b336c5f8489a61a667a3e21e0d22849704fada879de508fa29d231663143145093a1ee43c8596a0ef5dcb11770b167428ee89a15b48932c04fada5050f32c224d09232da33d5728c57c23ebb9a615b19e1e69f977744c084fc9b6a424426d416856d0bf0a1122678d319662a3616d5242f2b6879a8e3d83bcbd1e634c3bc698b351c2cc6999e16d136a4956bb823e628ef51c23ea389b5b431cab8a3946bb93e42c5b553027ca33bcaf8c52165dd37069a162da7986393e9fa0eba8b590b0a15e4588bc91a28a4ecb58b1142e0885842d791945dcab9632763250779421622ccf08d0acafe50a0e14b27c3d8a58b121c27c8d19e7798a0d20f650850a160b32757719e1de33cb10d117e11a3bc8f08f9164d88f94e246588678ab96b2ea779423287989d885aae7784599e62b9a1667c433c858ef0cf1b63bc39175114a1028d1f6a414747da9744b482ae4ccc6ba2ac9421a535244b823486d8ef2165e844962197326d09a90ef5e48d5b43bc62d071590ac97e29d5716d4cc565694fc1e62fc77a7ebb88f8ac9dea58b58aca0ea28798db4dc234768f313f26e1766c50722d3b674c1))))
(k 9 15 0x3369f8bba1e17732cf705b46da3e27e779aa2ee1b66a9eebf86d96b30442c66c305730cf182bb842c93182c999610b305530932a630e182b9a166a85e4d5192304d355c2ee65842ccf55c7b90f0a117d2c456cb539d39033c648fa588a1069b3a64c25c5da1622c2442a9426a833a858ba6088596a7482fc67a7e39c3042c45aa7eab88f91623e23e469a611a2d4f73cc11a2ae6798218e39cb5060aee2e22a6b697f24c5e4a98d2aee58c4f57b1635fd5905aa9218e508638d355d6b35507031469a7e7985d92509755c4942f55734c3a4ab9251e69f9ce16b36c5dc25ccb8e74fc34c731a65f8588bf25c65cb3146c397b3cd1f0bf1571265d89283055723cbb91f1d2698b99391732d29283fad61a6aba7e7785993902ccbd3a4db1460893a4b585184ea46ab9968782fcf31572f41966893924a73855ccb3944793f1de2fc5a49fb2a17eb6ad62d2ac8126478bd93e5b48f976919aa04489d3542f44e963624c10c128c304a90a9182659b61aa09d17e6a91e12323cbd16213e2f41bc9d3042c460af20c12751f34cf709d0fa2ec1575641ec691527398a05e8ef274cc8a355c458afac62b6878f732c15616ab59ee25c458498b32ec13e7ba4613a2cc5d8990f722c60ab227e2ecc935507043c6895677827cf305ad3f24c799aa394bf0839561760bb27ce917d49419cf3314624ce8c510f3a467423d0f4e4929661561d15b559354e70f338c33a28cbd0ef1366a80d5391aa5d9b61d211e6282f48f1d20bd23c6a98a7781529f83693a7997e08f24a7396627e152314f347cd32453b)))))))
(br 154
(br 156
(k 8 13 0xc52be3fced18b3461a957c3b43e8bbb9a18731da956cff2f439a7f8e758c3b5455d4c2829434cda818665a66ce8c6b0a608de98a1965a91a18a10f64443d6b1f41844c8234d33d58d099b1a21eb58dea9ec29235ac72d6f0a11d2b7b22de8266b7b1ad08c896b2e6d288396316b43d85087ad6bab9a20e2feab96f0c30cb1a659c34d6f41d33674bd0598186ba8fa8397a073aea62922332468658853043049916a76ab216a13b24439cc33145cc9d8c5125284a50a1030ca179433cb318a488c283955f2aece8c5294186af839d3b61ca796b2c6d497a0678c71967f8c3a76af861d4b59c18e33cff1ceb1865472a7632a75aae1c6294658eb18f10b58c7b99e14a2f4e553c7d0eb10f18e1ce18e719623942d6d48798b164441ca10b5b525299e0692c43525a912264508e532c7d5157d)
(br 171
(br 182
(k 9 18 0x1b613269869a4a58c61c929630929222644948d34ded0998698cf29d071321ea34c578eb32c34ced033dc12c52521418e41c58ccb62433c58ceb1869282f4af18630e988989eee296a11a07598a294314549869283e8c16247b4991b40fa5889999d0a13b4c10b1182c48ce99215e1f53ba7598292853850932495ed21420e38c31ceb1ce9284c8ba0af494850cf19626263b1218e0da618eb304b566441cb391f13132659dd13821ea2bdcb1d60ed30469a620bd30c744ed6859b0509b90a11da5499e1da304d308d1071d6768e6952658a78509da6d8dc9c1345230878f52848f85a86198237276a6237e3fa87876a3ee4ae63821b62bc41cc348c304d31d61c134577262c3b120ed10e989871ee0cf2f4689ea0839327a8589d66981425e98217a698b530c2f42f4c10853445a95ee28468a5083ad64ccd58d10d13dc14a8393161cbd0990d1174469820bd1d636c234c3304c38d33b59d1990cb19e14a5a9ee3ac33c2fc539d632cc10710c1664528b530c11a608839a22c4d30698cf2345a95e16748c75ac692b1a32a2f42a45a858841d9932233cdc9120d141ca51071b333d230c4acead9a11f407141d0f18930450876b4238cbd30c1f46256b0bba1e32cb50c51920cb43c5ad632f4c307d17a71a620648bd0cb2d5a30ed3050f10f6543058719b1b933a372629cd336cc99105298ad0a4a75aea30241c41c262c8b9a10761dd1087b72645c9342ba81da65a620b530c588d1132838589d6685c50cb0cb324324a513234446b3a0dcb36d097d31a1da186d0b8a6d4ce9d108d7045f57130545)
(k 9 18 0x2c6748c11770adac6d28d296314ab8b1221e21e75833cc48c10c332d0f0c30cb43d9119138d315d46e4b89a10af645590314f55c42944cab269431581060ab2728565a534434460a8a0baa4a6485f87790f32cc31752b260854854aea6282ec5f93e175314a9186304e71590eb262ba83a9930eb4949d9de69830498aea32a5ad5936c32c619ca4e8694f50f562441d81107312988838579a24cc3056b56421e61813a65a1e18671a621b10fa879873ad752f59d0ca82bc6094aa7860892b2a58cc31630bb3446786889294a32cc33d41a260a8ab88658e560430c7286745098639a6d4618b5b3a659820c3304d116aac82e26d98119692898971674182ceab23d49d1231b558cbb80c32d6ceb62989630719894c443ceb735753020cb0c341c528d1624f50e90c8ad61d2608f75ad970e95fc305712ee1d2246bf97758c1311d6ecb46bab9a3b219614a6898226430ce96d441c389ea2fe2ea5c5a312612699830c931914c56b098ad6cbb3aac97ac680eb31450a4a1d636262b3a362382d281917c5b119d724dc9d63325c4dc9912c6e6aea3eb2a071a4ab1838c679a14954f0c52c633ac38ca9490c5494c8aea75b020a916a19e588c90af3442d4eb0f320e16232472b3a264224e930c7d19d030d911f4e919d2646094aa28c6841c2c4cb514929891f43149d3d57d0658f309d41c564c14c42b2878f32ea0ceab2609ab3121a2c383e8c539aba8c715927507171302929860bd182ce8c0a4a0cf64c878ba8c1494a70929522d45e9c613127c5a8b89752f4cb0bd1752a45a98a759da3321923446c4bd13217a4e9ea13a1d25ab2a0cf1d66585dc66cbb9d6548679629286584e8cf3d432ceb05e9ea30cd341c2d42d6658d3186838f34c5810ceb02a48578cc8b5b1a6089d0ed2d61a630d8d2f433c609a20c131a5e8c7284304b55653d))
(br 135
(k 8 14 0x33ca28eb2be0a5afe09d5dd493465b56317f57c33ca2ace61859ca494558c7f9592da68811e5e8b191abb8bb93a17717533c7d13a5793b0a70c758d4f1c105f47d2bccf05799228430cb54c5450db2764c414e284a527632d450679422f45153b0ceaee29ccb30c56433d452bcc15ac0558c339d6d0d5ade65a9e0e353c2daa7996b1832c2eec09860c332c17d6a47d2bd7558d4b1750c91ce75aa69282f49e8659d6b786755f266186116678af5ad490eb32a1491312b267986b59672beba81825eade3ac62c62ce7192314769662743b44e98a18a6186497a758d10eb295750ce8eb5bc30cca8d12d6baab24ed531670af0469ce66cb5ace618468af0af5accb02cd7d6547696b0b698208b5ad7530ccf0d10c13b5590a50e730c1ce619663ac6082de459865d430d6d33d5351507)
(k 9 17 0x16a1a209950c79834d5941d8d14f1d933aac98246868822c729d21d283826474a0e0d141d9d59c3a459d0715e3ad750e91e6a7853caf18e1623625d4d1196362216ba99e83ad6be8fa19361c34d43069b0e2d431c5788d18268a0e1073463eaea0c70c715e68a0e10a69857982b5ada05aada638b396b6c418e8390a0d116a838a15d441c990dcada2dab89750cb3acc13b43bc73867b023166043fc3fda31673b492996ba85597753c7715f0e35dcdb18632d6f21c30c689fe1a22ad670bd08b1a23acff07fb1ea794e0bb9250eb61d5f1712faa79de5787f863d892fa5d56732e5dccf1cea1863453d87038aee31c64986778a799e2ce29e2d4cb14f31c5dd8f14931e315873fc928e73a43fc31d670469fe30ccf26e0cf32c63832ccf18e30e304a15f54f14f39c29e515672b2579e6a5809753ccf0cb47d433120769fe59c5f51f32d750da8ed2fa23e6856d2d6a28a2aea60832ca78c752c0bd30cff0b3a9e6782854531c067b523ea8a73afa748604a79d692ac61a2046996bb8ce9825b5430658faba86884685599e2fcb31761a2638c10d132c69a0e0579a22d54352c929ee14a30ca78e70eb1473fc39cbe8c0b1aa785094a1475cc6583458d1ee7a82c460a9e664e702ad4f14f3ac53cc32a67383bc7d32c1662e9eade82954f0c53acb18c2abec0ada9283266341915bcd33d433a75b321a63ad8117f19d372b7986a99435b41fe31ebd9811915bdbd34a3da3b474860b3acc87b8509960c32f4d30d119660b1aac8c38ceab21a661c4eaee1963242f4d33ac5dcc095930a382b689d2fa7a86898713a7fa920459622845a9963a4564b697d30438ad486a452adace9912e21eac68d8afa688264608b32345897d34d4541d33))))
(br 162
(br 105
(br 86
(k 9 16 0x798af2ae2ae2d2b58f3262057aae2ae7aa169f98e0cb1d218eb584c4bf55d130bb9e657a8e08f2a463c910a19eaa7856d5726c23c989860a94c45995e0e22ce4c5571d2122798b8a869f9ce0da2ae4b8618324c35dcb591e08e95639c5acc35dcb486da7ea18369d27781dc3cc8d4fc1e64daee29e26c3cd791668e83699a244f70a99362bc1c44489935422c1b499122748ad8a7825d751cead936116344cd14924411a5044cace53caf06685f1224b88f08b1ce4d84d93e2bc4c45a4a993653b2679879842d7732a6485392617729d5313f2a66d8688cd51c2242646889f3cc12627cd1132adafa04faa64d9daab88e93b0931b6a98bb9562ee4fc5dca992e2ee32457ad2798488a7936166a59cea1a3e1471525245256b1a2488488bb844a8e3bc8911eb585048954c5ac912ac2445491a1532425597d264244e73d4162458589333cc1623688f0b1214524912ac54cd13341761c4524911527a9261622641521fc9928229ce706d1525f47996b2a6378a98a7132558a98ef0e72a49326c1bc224ef06f23c2ee2fab78de3b8479ce1532b608eb59de15306f59cb59165f92661853807254912244c308d0c33bc9306192668824c59d6b2a439d7d0c3344992bd07)
(k 9 17 0x6095226485089898854af2608c91a2428bc81bc4593629cb10b1324448913542f268429c59b265acd5024cd6b226a87a9a2838648c89aa47d431c11f51a26b5a93426093236ada0911672c485059850c838da4c9621d2648b898214929c50d71355870c91072c4608608e515e4c82c5072a41132c4851ca0b1112b89aa53ad61323542c454a0e618d14f41b40cb1949eae229c6490a244194a90b589e9524284f4855c4689820cea426a87513d1b4994742a43cc9927213265827d573042862e23445b4a9192799368f9da01072cc8b1b41263694e6a8838a72146596216b19e30c14e558cf2142ea0e1622fcf30baa926a86b4d520e3456d2441776d45897d7047056d04989a0ed1942690a5b571045344c103cc851824e46ab5a654b59b91076d5491b11a2b49a93422eacabba35ac88e0ae218220eda8f51aa5d58d0f55f42fc778688f32828f82bd6b1aa29258a0ece832ced182504214d11aab6912668b588f9522d62ccb10a90ab09939cd10b5b3a0de4c962a1866847cab1866884d8932c4f30538589661c5b11b134452448422449952588599a2ce8578b59a25645b4a9265070b11ca9c88f8b69de0ca23c4495223e31a50cb68da17341d6b2ccd6863c8f1121de29e3b51f26c5acb35c46743344da3e44c26cf71de15630d07344c10a70a7196348538538d25d877986077244af0c31c444847ca70a7224b30ef13e2ccc114718220e2a64d9665ac39459ab22bc993548d))
(br 119
(br 97
(k 9 17 0x12f16b65c3a4e70a49ab2b22956f41c5ac2d6bb8bba62ab8344a516b5a4ad1313549c8e905cd595bc5cc5dcbf1ceab85256f21eb5a0e578ce93d1cd07f8db2b4a95e4ac8bb8a92b2c6810e738892b4162ab8e0a7639c6d5f417955c5ad532ee5f5c15b44edad0cb03f88f2b4539ce2b2112ab95e688bb8aca0e20e658be8a555c234e75c4c103394255c458af25e1aaa18458af1772942d6abab65689095b4e41ce2faabab6294a4875ae2748334748d55dcbe99d32a668e90c7354ab86388b5ec224bd95eb59690ad0ad3445f4cd1773555b0a90ad31d5341c2d65b573054afa5e45dcd104694ab8aae39cc161c1692244899a19a5282a4cb0af3542bd390bc96b2d2ce8bcb1a6091a2d65a4aca7a0478da9e8cd0911f45283055715e74afa07716b1d25794a2a61792955730431c14abb9952d6abab62d6b495a728458689222925b45b5212c422c5f5072a43a4a516d28409f0bf5dc7396b55caf1575bc0fa388a12ae0fa5496d31c0c155cd11693945dd491492850f1531795a54b2b4196878b68e555c2445ad6d142295073342bc39c5e4cf55c3a4eb47575)
(br 153
(k 7 13 0x284658538729961aa508a914a1b62b66595a196284c15ac2d65a4ad18232c73a8631a6b472a7214218e32cb10db2b46b4b8992294609d227c539472a62ec8589b14a668e70930bf26cd51a207d2c428e4595a2a42c4c10ac9473049f32d07)
(k 9 18 0x1690cb25e2e683a8e2d2a5883ade072afa674e90e92b4608d5065b3a28e5f4cd41c2b466a7228e71ab6107565430baab6b68558bb0ab17633ca38559ee31d7312f28e50ccb0558af3546687b9962ec67858836942294c724c4bc65865a8e71822c7b9560e932436c559aa578a984994a126b98284d50933a4ab13938cc705598e678638639622a438caf17321e459960ab95a9f97718e0ad3346db0e0db19ea49392427b8559ca5d8fab5866858a722a62c467a0e07d2bc428b6962234d506d06d5b4c105490a8e8ab8728a95a431c7b8af5dc335070e7304ad1570c71573352f0bfa7e5dcb797309fae6136c9aae33ab49aa17510a668669aa54d070a493f0931c672aae2ee5a483aa61b65495aca8b48ba92f27250c608638cd41c75aa609f9b6668669c62fc38c5298e1b61ccd50a52ec13e5d9823ad5761c1ca638ab1921569f8a11ea5248b1732ee22cc704998e22c9b15e6a84fcab33c4fc7b9b60cd21424c6490f2ae2bc5f8c72b455d3938c36c648a52ec2acc15aca70bf96d3542ac97aa61ca9c82855330431ca99d20b692f1d6305792d6c188e9d26587585686695e304db0e72ac3dc4b8a915e2ac25c8b32d430548b119ad88bea721562c44f8a513f36c2b64fca12fc3dc9f9920f639c4398e569c6a783546685e45cc8b0e34fdc131a5686aada3685b48507d3a44bccd0cd35441c9f95ab885e4b495a634e50e515a4bc2b5072a541036c9b4fc578b4825ccb56d751753042bc2ea4497911a6585da5e1571cc6589f1574fc5ad6914a5684f8a90c727e55856976838428a50ab47cc15cc4bc32665aae0bf2445788d35409755c5dab65ac32d692b42ac2b4bb41c9306daae4bc17531cab1826a87b8bb12e19a6099615683aa617515e6585dcaf55ce30a508b13f2b45785698255825cb495a156609b608d25c192bb95e0975dcad156658558c10ab2b4bb50cd1)))
(br 133
(br 114
(k 8 15 0x5d85f44b8c114a619692bc1362bcc115a13629c304af32c30425c23c5d567304ab8fa2243f88f156bb996618ba9662ee09755c5dccb30c15e5699a71a1e18215e6586d9661b65da3e19619a8f93918216b14a8795a15e304baa7e2fa2b5570295812b4294294ad182be8588c15a52f31c13660826d6b4f427aab89b0a91f57d16b16b08d55d8d07d5f4af09c8748e23e94a1363045399a6785989115728653c2b48f2bc2ec608cf29c53ccb03e93d3541326395a0beaaebc82b57d53ccb26ce7)
(br 84
(k 7 12 0xad3ccb4b1e2824997d18f282ba9962bc32cbb0cb2fc15a6388789f94e2bd2f0ad2fc31c2ae56a1e6184b90f15e659c615e58c58cba85da7e2955711f50cdb0db03797536c6195a4f44cc8d30414e1717147d0c32d53d11a2ae27e79a3a09eac638afa10a0a15c4bc91a6085f432d911f459db51492e2e698d5d4cf)
(br 144
(k 7 11 0x2c46582d50f18e2ccad82d42bd6b31c2b430e458a7674cd4fce309720e4fc2d69f96627e5d8bb8468cd41c09aac87d2cc0de3b94f2b4af16341cc394f2bc2cc5787d39c41cad22c6842eacead61575c410722ca15e4cd1672f28e98e6a815a1328794ac98b195712ead8284d50b89426686456d2b53f36c2246a8c916b2c4474448a11862bcb508523a5286a86ab9a468e68cd5f42d4669755b4cf)
(k 9 14 0x668c91cd2da5a85a863aea10f5d4d50c93348b0e32b625e648db1750a75a4d50d5335871691b612636cc707d324324cd4fc30c2fa5a98e3342d4c91b6285631695cd8147c7a9922b65a467b1e2ce5a5a106a926c88c09b663464c31d6706396ab1afa20e50c50c50d87045b1e839aa2d260ada1861621c64c87395a2da6a98e11f2b46a9b626633c5d855cc316d26439cb3a666d8569691072d655d6d31cc10879ce2ec5f86a9861735acc712f21e718294c72fa43c43d6b33c8b16b19e38a668db0cd1321b65ac265a13541b6c99572d6568c15b44bca196b5a53f7046d0429c60c312c4fc5d33c4bcc90c91825682c47d15a2d4e92ea19e5ecc39330b39ce324718b399e2ceb5a7e43cb302bc58c579ea8398f35463c7a8a73a56f50c978b9ad6cb8508cd1861aa7aace057ad6bd8c797358d0733c4fc59ccf12f43ce3107037a0e27e499aa5d4e722c5b44282bc890e725cad0cf33417e3265acb33544fc5f95a33ca10ad26630c1bc85304db05b4852ea13f5b4d50b6aae569920b59575b45ad3d2141b4ad30429d812e655c5690a30247839cc15f42aeb5ada1661aa368b693d214930abada6496209e96b41cb69aa2b4608b59672fa9786aaae5098eb882e2b599e5b4ce85b4cf5d465420eb8b62045ad667ada2eabe96a36c1f45a9d20f302bd7533c4b9963a47d16d1b418e979574f4c90b188392f6545ac2d6caae29fa7a5e4ba89f95732629e578d29572d6b1845aeab69aa1ce21e31c839861c64fc5789f98e64863963166658ca8b7863ac6d6861b3a12f22d7919b5b4d516327e2bc638cd95b55cdb2b549))))
(br 161
(k 9 14 0x758a706692e0cd55cba8cda7e7999e186186b192e2a4cf0cf2ec2ecb31a10a91aa4695e29e75833d6d1da9f9ce0a51ce29cd115e1a25d8db19615e648508b116a2bc5297d33cf70c38b89e6344af0eb27e31ea783cc5e575182548609753446daae6798f2fad89a1187644bc864461d713443045997d4cc64cbb85d8af33d7959c3044c8688b51829982d4af5e55905fc679526185f4bb98d6c42b5713443ac344cf5e557032c9715ec7858ccf182be8609b6a79ce2ce2a45e4b18b18b8acea58eb32c36c304cf034429c8b5c54b2c66586bd6b2f257b1e0d158c266598659a2bb8bc96b59c5dc9f94eb98a78558b196615e30499344618cb39cff474354568f30689e6658296a78a795764c2b56936c2cd772bc1a2ab85ecaf3cc5d8ab92e678bc868aee16919ea594e0e958c973fc39465854cb308d15e5685993629c166468ad0ad5a4cb13b2ecd106ab4215a54d6936cf70ab1630ad2fa7b9660972cc2ac5996a6a821c474b3344539821666d8b485e5772d2b18a58f7304cb05089b14f5f56333c58cb4850867936bc8c394e5d9ce8f84587f8f30f62ac589532cc1dc22c8f14e2ea4b8af30c16b4cc8b0c316b12615a7b916578292b595931e459761870a72bc5653339c2de57986599aa1862f62ee63cb51635ac1bd6f2cc3b45a8c12ec1772ccb53dc2bca90ab06f0892f25595e2fa63c63cbb5bc31eb9ac62e67b9166787385dc7d2bc6441fe9989739c5a4af054ca53ccf70af1166796611a33c5597612615a634bb95e35658c2d657916b787fa661772bc67aae11e2b2578932ecc334507)
(br 189
(br 77
(k 9 13 0x196304a723e0d15dc4f4bf4fc1169f99e14909faae909aa29e5acab99e2a4af0ab99e09758c5c5574bceb031c31d633ad2f0af057a5e7589797eaba262b62b2538658eb65c3ac9f8b595e304688e55dc0569d24b9922d225cd161d9329e474192c995a32c3b474afe29e979391495acc73fc3ac9915a3442b5694bc26431cad4e45f8b34fc458cf15e30cf3058cad31ce906884995e9f8579661ca24c599761262da4c8a131c2ccac8598de2849709f9e60de979166a86385a8a93ac15a688a925c53c688aa29e29e4b8589d64584b9ca659ce1961263557f0e70cb33d570679aab585a431d633544c4cb16934467a5e19a1166585293f2d2688b59661aa679e61a23cc345570d11b4728b32d6609ee1aa2ea6688f98248433430c29c578b309995630cc735415eba8f733d6b52433437e3796b354738cf18631d572d21e62ac738cf186182bbab61ce25e6a8c70bb0ed22ccf06797eb58658a94ec4bc678bf11631cc358d07)
(k 9 14 0x738ab8c715e28e458f732c22665ad61697142ae3eb3a27e5993123e798798e097155cb598213e14a3b45599a1752cccf08b19e304e70579565dc2ac489ce0853fc51c7d15a3b49f1772fe4c82cc9f294d141c182182619ce38c6787387398229e578e50e716d5e4e751c8f85e4ad3fc3fc8fb46ba996060969344728cf3fd6b0ce8c10c32b4d10569820a1304c327e738459ceb48972623945e4c132c23a4f4cb0af17e648c11427583ac7d1824f4cf4bc6598e6389739c8f8cf0c5aee4c55717d3ac47c8e8e711d3ac47ced19e60853830c7b1827389719e3ac8b0cf08e9666886898e2da5f8244b317e568e34fc33c8e8ad2bcf30998ba9331f45b43fcad5e4b593d32c1ea2d2ceafa132b68578cb08b30c1c8898c315e2cc6f19d264ad1770e710a3e891186768638c3294d103e95e2fa2eeb68af5d42bc8b06894a6099e839521ce58c55ce30c339423eb89913442bc3b48b1692e268a0e1ca344ad6f465ae2344cd15a345796d45c53d0d13526e56d1b51b55c41a2b895a0cb2d468adaf698205796332c2b4e513f16d41cd10a1305ed264b899e5acc132c32cad1ca20e1ee428ad107304d11712b21eab58bc9ce658659ca2d25c45256b344ad6f432a5e434441d71635b5055a0e5acf533415a345696b416a678d14f5d90e71c60ff3dcb39662ed071075ac2ed2f2ae16b5a4bc982688428718d13cc6099a20e4bcab8b495715b60c5a4abb1e3957926625e2bc7ba8220e1667b8e55accb6742c6908af0970a7142458af334608618569ce7285999e9c8738af05995e1ce53a2614e39c5d8cb47c0ee29cbb1e632cf705b4af47c7b99e1161e63784cd8f32c5987987991632c5a4b3266a383d58d27aac84b83795e6185987b94e1662f25b5490a15c4af5ad073548d))
(br 182
(br 84
(k 8 13 0x8988795336c5c4738684ed14f1b4db0e310f30c39cc7186339751a130439d931794c49f9b65685c4ed29e3446199eab87f87f9473ac5d56b038c7d5d46714111f2b443d6b11a5783fd750a139d63046ad6608bb96b07395a234c117929e21e61b561ceb18738eb1c65ad7555ccb19311668431c64d57714568688e72ce1923449915a9f8325c50db18e324618e72b44695e0aba3eb8842af20e7215a11676e4c10c107d2bc2bd1f1411a29fb3a18759c59d6f1674fc59c59d79167685575d4f3058c39d932d64599d08b2b457975056af2609962ce5e410ac6aa60faba969076893214ad04295a10a6091a0391f4528b49912359d34443c59cabaea0fa326ba95e2d610abc8d10853b4c133d07)
(k 9 15 0x3dc33ad49a25c40a136c36d13113344c11531ce71856986ab88786795e3dc4496a2d6a48d10b5a1e64aea1215d4b10d115b5ac99087aea5684297130443cad9311313dc2845899e22660aae6584284596a31c166389751626789f8af1162925ad75334568428eb0da39c6798204990a608739750b321424cc12d44889d94a1660b3215671495e4ad0a50a52b59d03e9536744293268a0e0c72c4528f693218e344ad0f727e61c4fcad2cc344c1059132838e71ee1ee5693f052b22ab9a205790a648649320fa588ad4859d0528853446483e96214a0fa689322e2174669821473445795abc8524cd122324528ad4c41826da3e79816666bda05991f305071a53dabf860aae5accb1a90997b4ab86090a6885c447cc132c6895a08b29c23cbb061942b88838d0858d0763ca3ae23826857f1c119eb59661ea3827443d5716947058d107644d11936b42fe24c1a2c7a0ed2841da55ac64dad524d5027630ca99268388394a13f1732ed072fe7f841c87b82b595734434461c2cdb95ad490ad0ab344659a14859d23436cb887f9a23dc30e9f8f70f747c739e629e0c15acad94f16b5dd0f0a9ac68f99618e58c9f89f9e653c7b9aa18f3544ecc119138a19a063aa6499aa2cb5a1932d6b1867953305710baaa658d210cb19e33458cd50cd1621796944fcc3b3a6aad6a4a0e2f21e636d1f047dd12f2d29b53426081b4cf089b1e0da499aa5f43545e4b89826d836d7109366cbb96b2a620e6198ee0832cc71710b563cb59aa2fa588c90cb131354db0879b627e738ba98e56a9211e182ce839d135e4d113f11f3cc3ccf717533c738cb0cf41d2155c9b))
(k 8 12 0x21cdb3fc36cc719e0e3076982619ce10f23e608739860ad4c4ad93f31cdb19e2f25c4eb55c31c67831d691635dc29cc119e878ce8b197d1f41ce63873a3e18e7f95a147474eb5d439c5f49e91d33c30461963684ad8bc8af2fa2faba8c13ad5732c15e7f82e6679820c155c33d670c11cab499687852ccb18619630ccf0b3a1e52c5798273815a618ab94a14a57a1e7184d83055333c33ce30c130c16aab85d55730c22d5329e659d69781d6182b8b1a0c343c58d332b46ac56afa2ce3ad3d32c266126b18af2cc6383b4a998e5587699d116be8992ea3e88d15a618674ba8fa1fec683e8af2b4cb3440ab43c619820b343d6316b1222941943e9864581426091a1f4af33d07)))))))
(br 156
(br 186
(k 9 15 0x2f2429822c40ef30c678fa448929cd1432ac5e55b2bed0891125224f5036d25224cb0cb1867287a96a2c8c53346b448452ce50e5564394cd1f57d085a262941ce89b2a14330c739fe2263fc7288a1a6314285a13d41a618436c658e2314f51fe295850a51fe0779b638c69ab61dea186d8d354cf54842143bc56d952245899a568da87f95a30439ce50e53344842b2cc9ce629da0ff1fe639a36a41d64db9a39a668fa1d15dc3fd432be34d9d09b196568528739222ee56ca9959734c5039c9b6a4ac8738e33d4294e93161d6a18a19da5a8122a18acb3a3e8c895a1ce628a196318a1431f55915a0cf31491734372a19890a99ea50d911531530f539aadba61de2ee7f90750c564e9883a8662b520ef1a6a996f0ff58cacb16c19912a650ca58ec8ef564af8bb8acabeb48b78bfab252cafb42ceb4661887863d773343dd631433fc1dec29730ecb1e1dedcb9aac89f8488610cf6a5bd18b286c6867b0a1ee34d5333c5993f13f1855dd592b6e68284cf31c6e4deace7aad62b662c1f59d2860ef56ca18ceabe0f71de918a554cb4841cc715b4fc2955318a20ea1b3e0a538c73ace296c59ea0bd98e0db186ceabe18e77ab60c757d4b3fc31cc487390f10742d5b2ce3143154b15b34d1361c3143e875b3a22630ac5889b3a59dbd1633160cf58cb599d64c718d0ace15a1b3312a99223124cb0a7a88986db16226c294a04d2442ee48869674cd504bd)
(br 190
(k 9 16 0x6ac6982eed58ff034d076acd298f58cbd0b566418631cff395a917717a39c1a6778779d641d3b099861b52728f298f33c2f4cb3fc276838af2ee1b16742bc8d8fa5e8779ca61ccd0c31d61ca1965e8e73fc5dc7399e2ee5287395e3342f4b9833da939c6f4d30cf04d8fa5e99a838568bd1ca334f758d4311307697ab189094a2f219eb1857b0e1b1224d30b108f1ee488c11871ee5097a314cd076ac60cf1ee3bc3dc9b224588ad334899ca1de0af33452866ac69085683e98e33c4d85699a3bce503895a698c56555712f0998ee9d55e43b4bcbca73419d43d5f1ded4aee3144bc33d0f0a73bc7bb166686a59919a34cb19bd3ac17ab398f1ce59cce91e675772f4c78d49ceaf8d486a4bd50ccb0dea861ca57c50cbd6a5891675ec2eebc85e8cf0c13943525e94aaf9362ee4cc57d791772f266891b0e0c3286bbade779fe18a1bd16965cbf98a5ece718f34c7fa26a5858c56b1e0de95ab48628ad58ce706d92e33c758244c7b9a1913ac678fa0758cf63c91216c2b7a2c66f43158529415458c6289dade758f2aee1ce1a63ad8f61439c58d8f33c31421667b1e52875858d8f33c7d6a4bd18518529415733c6394a2d47d13b0a50cf1f4bd0b50fa73b5214a754ad39405799e3e9ca06194a7295a31595033ca1286518a18d323c1d6509961426082247d394224ad18a66a9e1a61a6394609de19d2f4c705dd432be5e9fe1772c63acbd182738182a19fe1ceaf96a18a39466b2a30a3ac37a5099a294628738afa1e1ce838f71de1326997a1326082949918272a66067a3630a699a5099304bd11b1a6304cd08594a3345a8991827287398aa7864c29c838718cb5dc14a679368d8bb8c89a539d630cf39ade97a0cf1c439d2115f664b5099394734c11a60a541cc53b559)
(br 172
(k 8 15 0x62859cb1b7a2cea786114f2c6e68628b3a665eca70c7b7a39ad2ad62f64c97a2d42d636a39a6d4d51b5304ceb320a353c2cc2ccc1142658264f50458b35acaf354304d36148d1cd1cd1a42848514a668b78d5abe5fc675691e509732ec88bb8b7b2ee68bb8ef2ce1a6bdb0aa787a9cd30a5aaf665c778ab3661ce3bd851770ab644d30bb98f34c50d6717757c3bd6f674674c896f32e615cd4cc65c304ef2860b38f748dbf0f554cbbb520ef34a34dfd64434c62cef6156b04cb221ce57d9d39a34ced2f58d16917f0468e694266a42c68ed65434a368ed32a19642d8506189911aca8b505796a285853541b4c105bd9d2d2ea8b50b18c130cb4b4a61430c34d5f0ef1a6b7b1a33a50ca707b8c1634c88bdb0a10a64477b4ab586959d3b4bd07f84c8c12bd6b0b50778e768cce932618ed3953d)
(k 9 16 0x18a05d8c709b245bd14a368e52b41d6a994f63417741d5317756c39c39c6998f126ad8db0db29461c8daa621eb5a262b60d356d772de758de96b14a14ab78b59ea59d4f2f416230a628a51cace8c281b6354638da615ad3d4ce8ce845654ad03dc7795f305ad0a995f2b61b5ad33a5099a0bb8bbae641c7b8ef3053b33419abb8eb29442d1303bcc32843bc7b90706134cad0f7334f554c4ec3dd770cf3fcbd87a93b34d67121090b1e2429d99a16b334528ad3d415a7ab0aa789081de919072b42eca50cb2d4f51da6a41829d8f51c12842c8284eb2ee9099aaf830c6a8cf0d50db2b5993d436ca505098266aaec6af2037aa9b1658c3154f0cf3fc9119d033cff1d65e859cbd1a62ce658a798a7ab7a1a6ca91a10f33a4d8a7a160e26294a0ef33a7a8629890ef0ff2f462922de872b2a1b65295ac28cd0a71621ad2246d4912420da5899a121334a50bc866a4a6146d14a6086d80c3304ef0e42899a6b450c66a421796b418638a427a8a994f614ad061052941194276a0b3a18f53c7fb0a3489d8ff1e564453d8524424422848a82668c884506e49b14e2b48d184114309227a97ac683943e9623043bc4895a31a5e822c59c458e2618e2ad6244f54f569))))
(br 182
(br 144
(br 161
(k 9 15 0x29c2925389faae5a4ef0589a61a6618d141c1593bd772ce2fe0d35dcef55c159264e74fc0bd2344c8ad1627a8c905e8ad34436d872d6579ee15a3344fd6b1da19a36d8747c15334c344e73d42f44c96f15a618778d48ad30c34cf333454ceb41d9d0a105794a678f71ce382c6854a0e5e8e232234cbd1b67246d17a688ed6341923687b97a1a2738ed69499041c6d2a4588659426285099a19e41c798c313f20e7387b996264b502f4f736c7383d4e71692bcd10f715e658659071d61922c4ef33417955c1cea7b563acb795e20e8d8ab8b12ce39d3f0af1a53d4f733c850db13f19a34c619de23e2169f95e2ae52430cf50c916266a0e2760d33d5531627b95ae282c65a4e715e47c7b99609f9de2bc7b95a04ed4f5a4f727e2d27397a30cdb04d86d1125881267ab1a4c82ee7a8bb9864746d15e04c986234389eac695a15a37a634bd1da2bca934c2ae618ab94a2ae7a8af0a53b43d4619692d62be6f4cd96953c634ed2f42d463579051a46a78b1ad6294b133c2640fef69bd0cf2945788637a2b4b507a8b56642ee7ab7a15720ed1bda2e8cc9692140369327a8bd1da295d1352c684ec5790a20e3bc264e719e7ab9219e2ee30e61a0e3bc53d3f2acd16241235e4569961a65e82f4f52f2678c90e72d6628474cf2d40cf1b6528ab17a7a91d34415f5ad0707d39c5acef30c28422ccf0e747454cbb8bb9cec982f439cb53d5a905dca333c41cab29439ceb19f2de3bc3ac69abe55cc368c2ae57cc315f34c6d8c79ce1de8e8af9d6c38678eb3b575)
(k 9 16 0xa52d25dcf70cb2de2fc39c69b3631e3ad9118f17e4d8a516f0bf59c4f98615a116ce8d3335072be1fe17a6d8d30a12fc15a6d90b1ceab8738a9a363accb53c42c778bb10b11f136668c9a3a0a14758936c3d45dc5899a7183349f216474579a60c7284ce95915919e7f8509d62bc2b41626386892e5659d3343fc674cd1a656457ace0a116a3451d0b116a2bc2166395a2fccd55cf3039cf534439cac9a60acb7e2b273989344649fe187324738c4abe7583447f95708d5659d2be1e642c58ad60f62941f4b113e5699a838a7867abe16a5d456d8318757c5882c4ff1a236d9d7442ce7f8e315729e6d85e9a60b5284cf474266162c3abe1daceb5a1d638c69aee1e636c758e319e2be699570cf0cf38d4f6251b4fc0af3bd571a62aeb18f702150f13f17934c579de2d42d226c6d16a7b83bd3f13f2d25dcaf335572b427c8f869aa616954cf71ce0cb16a7b87b97e2bd570d10669a2152768ab96a2b4bf1a69f82fc2fd8713e1b62fc974fc36d1f11f34d5b3cd3b12330a18148cad16b0eb5bc2bd1f2f2ba8e28bcaeac9843c7bad6ce86797517548c3d5931d6c4815ec497543c30c5799e18634c9f8878ba9861b67ba465682bc6995a66aae16a16a16a5a8a92cc2ccb16242be7590ae0861d8916a8f8589895e4704bc95a0ff47d7508d1920fa588344ba8fa234bd0598af17a6890a1bd30cad6742a65ac5885acb13bc2d67795a1864d8589a62359d3350713f066ad63fc61a0e3ac2a6ce8b1186f682f48508536c36cad1a63ac2b4c37142d6cd85ab2a2de618b5af22d6c3aea10a1f430ca786db0e1c63682bea78da678548b10fa285ed1932145ad752f41865f4cf2d46746753f37a64cd16251b19b0eb1a2c38cd3927b418356485694de85e4d11da0f7174b5714334334335bd6743dd3b1865684ecb115a18633cb5058b327f8eb6243b42a4688fa2c43b4a116a2b5753cd49))
(br 141
(br 103
(br 186
(k 8 15 0x163062ac68795f74c63c54af231ec58b78f7074cbd26c2d57916b3150f0cd41d4907f8c996b2f6669635251f1b320eab8ac8589773142a46294918b2f468aae17357cad8b5a9231e3b4b5aae1da57c57d4165dd30505493351f4fc31454aa65242bcf35e4314d31793341da549c62f21628e8bc9fe334b301f4a919b5257907faf2b59421531536e4474b32a4166668d534c2a4f31992922f4509620bd3ac34cb11e662ba60cd3142f4ff15219a69a3e1e638c5047692534d8b51c28ecc91f2e628e41d8f02445096a354596b45dcb987b94732cd10719521992a5251a2ab83ad79186505490bca922925599a14114238c458fe6cc538ab9861a968cd12f42f4a9866b1e57c142d6a8e0bd6b5771a155c3fcd13b543)
(k 9 17 0xb88690a12ac6b4590a39662923f96a0da19a3fcb32c41667f9a22d62c447ca1a9e29e6897a0d353c14353da517b604c98bc9d628eb49162be54d0f0eb1da509522b62f21eeb19692de57cbba8614234a63ccca865ad570c328658cb4aa631e69c7b95753c3366954f0798d319b50d4f5ecb5866d7b5e45bd9918f2f22f2be8529a2b48d196b2f26655751c5dc565a30ab1e6a796b0abb465ad992d29f98216b1fea08a0a1e598a4b161416e57923eb1831eb48e31a158ce4a82af841d6956c22c2cd0f2f23ad5318f2f233e5e54916947c50a9e17d72d571412d656cb487fa9253c14a7198b199285574fc57c5a54f27e1a7634b48c7a0eb18718a7ad2ab8beb32a1b120bbb4a3cca13320ccaa657ca134ab798d2d218b504a1ac60af57ca785085098a0a967cb151d811432c61fe334b30a131463caf93f62d7317716f18f58d411632eea18a1862ad2604a7abe54c2d454cc09d6a399619a5c45c4e08e0b02644f686188d2d4e49692a434a474428a51772a6474b515e5489e986cc8a38a395228e474a98c36644fd7127c214d155d250c5326292bc8a10acb4a4fc2b650441d496957b2c614eab863d43634cd09b1e634c5085e99aa784d8b31428e8335492ae6185ad4113f564284cd43cd5))
(br 109
(k 9 17 0x4c982266c2829d675a47586056716755c3545eab217a75a7e15a5e41fc609422d238c57acea785685691d2a4344a50f510ebf821d7f2cc51ca533e3f96f18923cbd0b4a6651cc109eaae524a39412bc182cf99a15707f634c11a5182635850a18528e25e8d518215256ad2a79ee0852f43265e44cca153c32c58d935045f5490c124a5f4b4a8e28e186a7ace54859d690b333a59cbd167264214a39822be59ca794a1824fcac93d0bd51ca49423f85e8c68af98f4ccb318f2e66085e85e986304eb0a74fc53c618ce9a2112658c12e6b4a867f8578bd0d11664886892e12ec689f9821712145d43fc3fcc11d6508758af182428ce83dd41186599225e85e93227e53c65d41294091215690af304504a50b32ce9f9a23f8ab8bd3022a64f4a48a7a7e5048515f2ae5242146586597aa0b4a197504a785e8ad0f7215496f4a943c1ea2827f95a1691ecbd0b49fe28e7a9660a1a9e29ecd9530a7504bd294099294b4a9e2bcc113f16614e698c13351f)
(br 104
(k 8 14 0x15932c7b8a093e57c27d49087aeeab85dccb2ae5247ba9e2d232d4717717727a524c31ee578a397e0f3141334bf1c69f8619412d24f49f94709714731e598ad8c113f5a4bb1752d25f89fb3a5e8598af17e3dd7304ca8617750c29c25c8f53cc304ca7e5d9ea2b62862f651cc12eabb851cc15a43dc539412b617b2354727a286504a3ad259996524ff09f07f0f557c1fc234731471f4ab1472923e9532be8993e13e6699614132cbb055a8e5786697e0a398f2acf508d334579a62d633252432d8d2d2a995f2b6167354ba8c1132ac82f59d1965254114913e57cbbaae07aaee55c8f17b1bc5dcaf50cc30999ea2fc2ecbd15e52425caf94106d524c30a91411fc51cb491a524cb3fd07)
(k 9 18 0x17a1867f8a395f15f30c2aea38a0abe4385e8c326c51ccd0bd94e51c83851ca096a0febd82d543634b319b14757c8b3fc2ae67c43a8e2f67f883a82182a793e6588f9e61fe11ebb8b111a524ff0a49fea382be469fe9f9661822849f07f97a234a70c393e4d8608a10bd26ca4a1e16207f54c54d6f2cc336a9af22ee878a082cc5a8d2952a0a0e53d5f16f2c6564ad94f1492be53d7927a1832deafa867f8bc8bc93e3065055f0afaf250cff51ccb0ff07f0bd3fc5887f90e2be41cc332c57857cab9532ee61a1e6280ba294cd26c3f8588c32a451c6197a314bf3ac14e50cbb1360930cd54c971561592ac3349343ccb044d530cea825e55f0459eaa389b089a8e578a38ab13e6699619a5fa0e057a7e23ea794927c2822d457a3e599e60895dc15324cb597a5c40b52f44faa69987a95717a9e82ceaf9265bd430ba99aa4a0e3ccc33545241c52146084297a59cba875a4a5f80c24f97e17e5e99aa380913345497e79a7e08916632cb1075962a985dc5bc871362de899662bcab0eb24c51c11e6697d4cc21c5f88f15eb589996b24c24c2bd6b264bd056577126cf8a9ade34e6455f30d0734c44c55c4f4a9292618ab82ee61a825255f1575acbd14129266861827c6685d4b32f4d351c59d4f2fc13e334bf4fc19aa389f3dce3))))
(br 135
(br 146
(k 8 12 0x39c30c1426085598a7385a4c318a65a9e33d6315636cb586f4b359cce8598c307b952b485495e33ca91ab5e4b38c558c334568c530aba9961fe2bc5d4c339d412ae1421826d89196a2a6648b18a10a914210e608c92c6ab9860a91a2ab96715758caf0af0b319659c50ab6064ad2d298d18558d5f3fd3d181056b026d8e70ab99209f55ccf15736c2cce73ac18ac782b6599a216660826cad3142be5998e738af86dad6b9848dbb2c619eb595e7f8c0957033c9f2842142244295e1fe36ca169431c62c5990ae4ae22be302578b981ed5f604b198f285ad08904fae64284faae234d13353f)
(br 171
(k 9 14 0x61dc50db1690db634c32b43425e8c3b82608304db30cca8ed2b45a899664332609a219961c5a8304bd1a2c69aa9e8315a10d5262c88a7ad219234a6d8f7694b199615ef68658e7312e48e899d1f5645c9694634304ed684685892f468c182d1986b4bfa1962d65e85a4c697930c6949930436c4c94f3dc1522f4c31ce1692b45a460986354db61dc10d530e10a568cb09b3dc704c12c63661eebc98b0c795a32252b3a06b11e57b0e0a323cc12c6c69a20d1196ce8634db0674a5634d116a5684c8634d12b439cb56241b4688ceb1a2d4c10911462ec5785dab61a2608b5355994ec39c36c5e8c92b4668cf0cf07699e34613e9194e758334ed2ec13e7698729e6d98215e334e30b18b3a466d86697638cd10579261a215e778bf36cd54fc18617a3356b10a17a5a858cbd625310af19d664ba9d62d617566caf0af29e30dab2c616acc85ab12918dc999312bb844d75071aea91839dc93320c338c5acdb5d5310db4fc2ea4f8db1866695a0cd8e72bdc531216b69468b3a187694c30429a52f4668b515ae482d4cb0d167456b320ef3347385e996186678a99793457541d49)
(k 9 17 0xb397a31e688c52d62ea569892e204d8779863347584cb4a5e8b49c93457557cada824f4036cc74c43dccf0a319e31e558c95dc5dcc35ad751774cc0a139d8f123624312988cf5ad63524a782fe1a2468cf4fc4fd5b5ac9e95329e608245750af063a7ed298d2d4b5859a8232c67513141334344c319eba93d57c0c74fc31d99226b585ad3f3349dab619a05da3e23e4998f2769f85ea66b5ab21333349d8ba986a986185786885eb0abaa824cc61d3b13b2d25d5591991235ad3f033cd15049fac61865d46693b54d7f13f057a1613b1ce32da5314704c29712846ac3053b5e57f53cd50bc91661c39d630316d1ac61aac396f57d3d0caa764ccbaab21a256c166ac9ce18eb582cc27cc93ac126d189b1a2738c757d3f113136658c558c24caf27e5dc32c9f8658d558d3b0d11ce1266a98618f58ccf06297a345751631865d56b0cf1961ce18639d636f463d7559c0bb3553f31a1ed695630c51a22f427cc30c4ac665ad219661432c674c32263acbd0c319668aeaafa8209b0e744c668eb19d30d690d50bf9869d8eb18e33c3b4c79ceb186387398631e30c529a23ad75163163664c0a7a19a19ace9811ce99aa634a224468a90b50d16f466873b0256816f6e4335d16f4335c90d16659d1743883bc658eb1a53459d2143242d65e85e992224688b793f2d4710cb1a233c851bd2b5c5056b023022dee0867a625e4b509f9a21791866882d4c333d636f5890c91962f26784c4cf18619276842891186224cd26c5e4d113109b2a6bc96a1ce56830cd115a334215793bd7552507)))
(br 153
(br 146
(k 9 15 0x1a2b48739fe30ebb87386db0e77abe1821a2738738cb36d571773dc31a659de3fc3ac8b31475871b0e738459522b61ce759a606d952b49ee0e75a41b6738a91fec6982e08638638c11622d4e70c71a1354a10a10f559ccb6140cb1b650b1e2ee56c758d0977304e71a52eeab839c7fab6356d08a530ac0ae20c311e7a87b9961ea1a930429d6950ce70b49ceb38c53454f0db17e3dc0a156c56d993fc36d5f5cc57c36c1fe66abe31ca160463c344638c098a7f831c694c53fc1b67fb1e31e48ab6182314eb0598bb3fc3fd6957ce70a79b62d6ad86d8ef0c71b673abe7a831d6b2be0f52ec718eb15f0c163cdb39d574fc23a3fc3cc7fae26b53f20e0b33dc3d4598cd4fc83b4a0c3b4ae097105ab820a15c454b4aab9d60cb0ad604694a1704c59676140d36456707f8eb1b5c107ab22d6b7a1ee0c916a1da5f9d605a97e759820db3ac7194aab8ff665471990f541c20e64d9955caf867c3bd6f1ce2ee3ad8f664665630c7a0e69b2219918e18b34cef644664e77240d3645070cb2fc34c658a13bc3ac63c77b3230ce76f40cd0c93ad8f41c20e6597e17e18a36c649a618f55cc13bc3042b4688c163ce75a553)
(br 131
(br 206
(k 7 10 0xd363c3fc705a50d16f58705e8559ce7f8cd0ff3d53f13f05ea7efe8c693f34ab881ce489aa3042443e8b991a68b32ac87385289f1866893f39cb58c331a5489fae2b89592ee2cec7873b265acbeb32ab9776346f58f0c797eab96f0f7604cc83ac156689eac785e8d15641a2ac99ab486f4cd0c78bd1990ad34d572fdbf1573bc6656f64553187022d6f66c2cd876f461dc90b58d561d990234d52443544699a2a45acbd69549)
(k 9 17 0x7f9432acc50ff2cce70d12ec5f86898631c30cc918f13155cb18d132c344e08c0a926689f8a99576fc3d42458f186b397d0a495630c6499a698ac8acae61995cd471992e65accb147046a86ac8565934fce70b4b1ea982a6b385ab265f59955cc1055dc10f5186635677b4991a11696f4286deb0e16b3d4658c3aae30ec7b3263427e59d6b16b51cc79162d616621c61cab91e27cf50bf2ae89854c2359934ab59361535acc307a9661ea5587786f30c21c47936a18659572a652431cf5186bfb7e2b22a65656937a16a2922925588524460b3218e2ec658b31992a64f8c39991ee559ea1ce30e6654944d931572a628e11251cf56b40d2abae228e658a38a3b4211eb58d2ab21225f97a28e09b214c911a15648a92669aa18b3d4b784fc7b8bc982b48c89a6286695c905e97f5a5bd302a38698c98bfad6de84284fc89355a5524356de8e731e634c0ace0d3604bf96f2d20eb27c3056f0c13bd9354c31c758e719630264c5a839cb5694688be326c68b48c0b2218632d8d59c30ec09a55f42a663c4f84297ae0861cd2a7e6ac7b8d35c4608214bd08927c3cca51866899aabb8a1a634430a18f35469b823225f4c78ff34569196f68b38cb1eecc83d463cd517d39cb3b323321736656f17e6596a18f352a994318759c3dcb399355d8d0bf2fe306b7839d412fa6a58f1433fc1d6738ff4fc3d4e097956c2f43ad930c331eb387796f2fe7aaa617d1ce588bd16a18f2d4be8ad32c5e45dd43345496f589))
(k 9 19 0x1530ef53c42d3f06da9e54cf70f751c1a65f8354a498e9f83542f66a98e9f9de3fc34a9f8c13dc2fc2fc7ba8e28e77996b58334bf0669a633260814260a8e639d61691d6a39b618e7190b01a6568cd1871a52d4d542c42cdb1c663a7e29e10acc93e17ec8871a9e33830c53d691b4449a616911d6646d4fc2d2a7b1a15a2c4508688b394e284850d163453cc3304332609321822ec15256986264b518f2a61a2634c102a5892d4428c16642645a4b390a664c69a6658cc8bf089b3256cb89877b42f45db4a1965a8c38d3332c69aa7381914fc852b42b4c9ad210b10b27c73b26284beb32196d28c399a13629461982182c69de0852b45e84d98213e1b64d9aa2fc060952a79962fce713134cf755c34c54c3046cd8753c1a661d4f17eab9ce51c60463859cc999d19d1a2aca3a3ace72923325a4d28db13618e4f8d31672fd574fc5045a5571a54fc2854f3dc7f9e630e196ab8ab9861d6a3877860a9e57c10a608689323da31e4295a0c157c6253f2d464cd56641aac385a8bd1a29f963694e70bd18632414e7388531a609fe0db25c518b494f27e538cc8c118764c3353f55c3146086597a2be4fcad13f2d46642f55718227e5dd5f2c68e84c86d92e2245ddbd16a2ee659ea27e5a460a9e73a163dd43)))
(br 171
(br 204
(br 146
(k 8 13 0x3b4648509675f42bc73b1e23a3acdb18b1d61b650aa62ee0e75f46f0ef36c768c930c1525c4234c13ac63ce70cb08d48c6d86d9ce57b66759b61eacd875b1e5dc738af0d31ce66cc33bc1aa918db1ce7ba8618232c2ee7794634c1925486d2a44c8a10a129432c32ca1234c10a92d42bc7798a0a12a448cc51a6639d6a38678718d548c354db0bb31e36ce709f28e2e6bb84f823ca95dd2318b36c34ce703daee629d60cf3ac738c794734c1824285ccf72b4db4753f0d318a12e1d66083049f34c182699867782fc4f84f96a6884f9b609b304d53dc34c30cbf0d51a27b95e0853247786a8c327c15e6185794632cd141c3b42fd4713e0c33bd7d04495a3442144c8a1304db39d3b)
(k 9 16 0xc71a6838345071874fd670b528436d1f0db0db31c5494a638db1964286d89f9c613e2c4649a63694e1ce4c46fc73a0e56cc315b20e51c5ad3f2640af30e9da0e31eb489dab64fcd10f31c617627e6886895e31ce72d4ad0d10d31a21a2bc90a0eb22614a5489b214ed06d276284c30a10a131c2846d136224224d111a5a98214a1a24c859cd11da1864c4ad0ad06091a6886894a9db1a11a08d3449913f3b5a51872f22f25acb119201abea54932192768c10f50b595e9d89d8c144cd12159d1bf31e18e3456b2f21a2c686fc429a21a2d1868af2608368dfb3a618778629ce1de698649b609b3dc2ce7bb1e36c739761e669434ab5b26638b393b30c4744c89d9a230cc161c1824ec509360af3042bd3b3440c341c7389fa1659d8731cb518f27e51c41c738ef4ec61ab616a37ece82bcc79a22d461a8618650861d4359c44d475c4d50b1867ad65a8c3054ba2ca8639da14e2d65884c4c719e5a834c718db2b45ab0e0b5176c39aa246284718858f55f4c31a21a22a4ed52437e59c7257d193734d10991de38c30cdb0c99b66a87a8e49862bcc69a22d58750c1aa4c8699670854c4a71da2ce688858859763cc7196a2bc34c7185a94275a7e1de0d30bf36d8717d0d361ca92643bc739860cb2a4b50f73da2bc15e7bb1a32a778e706094a5f85f90a1962bc5f8e72d4d14ed89051ce70eb33cb518659c3acad854cc73a233d233423a2b3af20c31aa3bc1f4cf2844c414267a7ef5ad613f3ac739673b4316226bc85f8eb3b54703e95230d3127e19e63d4338d75))
(br 186
(k 8 13 0x15f67416acd8569ce30d911c55a439c6191d7240ad29c4c9c630da10ad16a0c32d54314338d890ef4c53129cdb22639c304c39d630c4c41aa67a7e27e50cb51823aca716a322a1b0e1a150cb5986668838a1b22684ed15327e50ce32ce5e8b48714ca9c95a462db90cb74414aa18a3ad22169f98b64451d79334286bb8a3ad219a9f9c62d24fc5a49fb22b39a216b16a9882c4cf3ac3ac738bf44c54c899da30c1aa4885686a922e886784f8a129c5acb116a3b43bcc30d4694c39810a1744bca621b674cc599d0c399d29cd2853b2a2d45dcc31a2e891266861d771874c419a2f4a70af19e5a8c313131d2338d49)
(br 180
(k 9 15 0x18a2c4c48bb9894fc34cd50ad3dd4f1b33366e4c7859c57ccd29c15aaf986e2866afa07d714d518f1ea35458b12c384d85689b30c3130294e6081a66495a2c430cc1187355790c10cf19a5285298a14a638bc8712b43dc9198f2c42957d49453c4fc7b8fa0c48851f5ed61c3d41c95a6d8a50cb19e34d8f19231ed297d0ba1d662a4a0f76944948518d2b4694c15e430e428ca839d7d2b42b58f07190ac48c153c674e2af21957b42344f8db07d325a549430430ecd8c12be6246d30c5e46e59519b4958d7f4a9163091a0e15f48cd561c26c658838e72b4c10669770e363ca3860afa10b50d8961ca718916338a6588f89d9ee39c7195a2864ec34c42d871eee09aa0c4c0ae0982a797a0d289fb3a30e4fc50caf13b314b3bda19d224cd6e46243359d6d5f10528da33a6548518f6941122e88515a668568899522f43cc9294ac8842982e283358f0e3316215892fa2fad2821589645c9066b2a276dc81eec6b8a0cd68c92b4a5f4644c6b0ea1863d9110b31e5f461d8d6e5672f3088ce88518230e6a97d06690a2b41648d14a92862d7733663c6957d069bdac685693f182224cd6e427619a7b8c7a7ece8cd84288934c63d3f14731e54cf71fc3357d15f18f6fc63d0b0e71ee9d8c6b360ad33473afa2faa3b0e1521865282e91260b8a31e7f589704d1)
(br 192
(k 8 14 0x29461c2951d07396a1b61e6678cb2147d7142d63eb3a067a7e5ab122621ce5a95a0f729433d3f1a6928638638c32b42b4e70db0eb39dc520e1c639c91a4a13129e568548cd0c33152508e8f52b41ea569924c9a627634d8905684c9a6b595f0ad63c0d32b4c78c79e6c3867ad6e28132568b118a6992349415a638d319ec4a7e368568e08cd1d69283352361c334678568851ce38cad0ad6258729c19a508c51520d3334b149433c15a718eb61c1c6e0a4a5a8548a13b53f2a607990ad2a9eb8848c48cd32b40992fa9e94734d070e753c41caf09da0e53cf70214ad4fd712f43b4724b519b214c488f8a10bd4c4131214af1a6e299630e5ac5accd1863b59d11f2f23245acbd18930c768c99311931eee297d2d46686687d0cd30c61ced67507038cb519a9185a8cd41c33afa9890d37153116327e30e7383d4a72623346197934c6d2b549)
(br 210
(k 9 17 0x1315e43dc428bc98238a276429da1da7b4996842144cb222d624641dc51c50a135453c991dad082d69f8ed685590ed6e43929f8c1058cbea861424ca9e3541dae9ad6d086a8c16e471468ca78a1b0e6ab230897a066ab61862864fcb599ac38669822d6c9860a766a8ef8b594f132609790cd176448bf13b3264c9aa2f26483898a305872fae286a8c719a19a508b517e1d6628e3186928c38cebea24664dc50a398253da12f417a16436cc38da17a30e648cf1964286d85e9ce1b6c38e21a5c50e31ee9284ed7924a608c8b3a54b8215e3147144cba2674264c5883b3a092215431bf2b66a8ce98f28692b221071aaa399d5e433ae89c90bca8edc9c1304d1061d131793acc11ab0f361cd50af19a7b86d8759461ee71a4a10735420e33cd52bcce96319d1aa7b85f45dc75942a78234a519a688759da1e6618b53040e333caf0b515e334f70c139c3ac578579cec7a4aa18858e704695e2245a8a199a19a2bc5a9426a8df8d567439c858d10a10c5142579aa2d6ce9e623a2c648c284f31a2a785099329c284e096a3b43b46899a60867875a461da48cbb1ce2866d833c8d0b517e3248538d254fd7105a8c90c91a2428a11f45e8738853dc344214f34fc2f44296b089ba268857986ce86897913f09b1869885ac9b17e63c7999ac389193119a3486683348916a83ae20cf5ac31ec39713445ac6895e2f22d63489f8af5c4654b896b61ca70bb18e39cb896ac9861d310c333ca135549)
(k 8 14 0xbb36c6a8cf0d50ad2645e4b134c30c334d30cd36d87030d3b27ae2848da1494494569b66086185e58933a264929a60ad53c6189924a578698919b62d4679ee13b24abc98212320e4c419e6ad23342a1b123b420e9db3a27630d257f4a92767944eced29e7b5a10a1b42e6a0e2d4769230349da9884c58961c6254f744644fa931724625b911f14f58c699870698f75ac5ad3b0ad53c34c9d9da61dc584430431ebb8bbb12c38c39892d420e3dd3d12320e9dad63222b4c3867a46a7b825e86246e57915e312bb87b977182e082bdf5644624c8b263123042cec496f3dc57a469d8bc861cbdb3a1aa20e3dd9d182ac83d47ba4664d8974433661d89246187625c5372e0891879a0e20e3365794a5dd9150cd11251c964c684dabce38c73dcd34c494f70d36ac53caf66c66cd598f1a731ebc86696368c6852557c6fc92ae61e60cda4a7b9ab15a528569a658d910df8cd41ce48c11d634e6cd7761d71))))))
(br 146
(k 9 15 0xd3504dc9850db0f534d9119f39c684698e70e7645750db0cd34d810d119e36c739c32462f669b320c733459c838e34ec3445a4db19e31cff0bf05fb0e17e83a7631ceb0bf0a131c6287fb3a0a131ceb0214bf675075cc19e1666d9fe0c767469a0e7a82edb30699692445aa7627663c9b3025d4ad0ad26c508c11a22d51d0b31a2132639fe1662d4eb39d5b0e30e3176738918579c63d4b998e0cf18e598ce9c636dc31430f548c3d4e312363cb98719cecf8778d30c539c33e918b333c6d823d9f38c1a739cb31b6166b987fa461ea6998ec081c6679a22cec2831c596b5750ef16634c34d070a936c704e30c29b673852883a7663c714f50ff39cd15a55f1a71a731ec886689198ec398518a1420f36ed875c43cc284bd8509d6e0855a8614250caf0eb302628c70f32861fe5c4c530a1432ac718f3344e76945c43d4334bd8eb18e50b820d139d4307598f694c572459c189284c78f50f531c6d7042bc6253b0c4b82c08f52a418e508c539c2147385695e3d4d16f4654342bb8bbb220ad39c54b12e089d9891ce688628628e31a6548629a2c78b3b0ab4a9e1ee1810ab3dccf2cc59c3d49d9ee5d8bf0bf17626c156b38a19eeb49b616936c9d9a61733fc57cf531c7187f8cf17e758344758689667f8d341d63)
(br 131
(k 9 14 0x17e2cc2c485ad62b25a4af94e2ea5a83bc525430af31cab0578ff2ac2c68596731c930a495f31c7b96633a1327a8cd0b50b36fc2d5410bd624ff0f531c57976093292638cd0b30b35a53b3ccd10988a395e29c2ac9b3bc15624c59a765f8b597616b1225a4af0af2ccf30bb15e5a83d466a16132ac85995f2c609b2ccab16724d6b1e6639aa37acf9695d43b57b0ccaea30ec096a15f2a457cb495ae285a4a967424cb89b95ec5d4b196a4996330e4ed692cc7983fd672b21feb483e95e559a21752444d8d10b51a25797e16934661cff08930e579820b31767a85d8a71ea488aca761a2504af13b282093345675a451c4989b2d4d539c28e1563556b0d51523154106d3245a45a44889b22cbd4c43446f459d755046482ceb5a1651cd50cf8c7ad2a08ba9a273839cafb324c9ea21606d2924589117a5ed6b08d344cd34c304b183b45a9922be63b7e04d97a126589161164c9a605eaea62864b3a31c504539a6d48304c54ec2d43b49f07f96227ca7334eb)
(k 9 16 0x53c3bc67a461a27b8d31a52e6638778f718ebd87f8f72d447c85aea2b258c48c5a9a56542f4b4a8261c36cb19232d2a7845867b2633469816a66a92326cc88e9a2ca824634da7326c8969292c38c996719aa0aea1411a2525751752d46f54f6242f631cab17f1de8f829e334af31d2312333c6646397534c3324897b30e292bb85face1665a861c6655f3d448cada3e2ea57c57da52f46954931d0b08e8cd2ac5f8c70a72ec564a4922246bd8b518e53da511f58c6557513b2b2cc9362ce18e479a67bad66a8cc87b8e75ec5ed750af9de3dc7f85fc7b92253cdb67c3246897b0c91ce33e23ae297b345a517b17aba9321927583447f8f71c65696a29eb4873839cd16646645599e17a36c694ef0db3fc7b8b567c1ee39da55ec1da61ca7b4a758bf87685e96a678d15d4312a78a7b0eb498208b1ee2bccf1ce156156678b50d116a0b568ca7ab2738579b62d67bb861560f559c8b0ab1a653cef0a72ce25cdb066ad653cf767c5aca78d18d11a553ce716b3dd7b0bd0af34453d875a4d550c2ccdf99528219d1a21cc39c9b2eabd93b17b3fc2942d6c08508bf1a2d2a3a2824d88f99a3fd9f56c10e66859af63fc5f86a9c32bc15e6696a19a42cc752435418e6ab220bf4ec739a233216b332c89aa5a8b5aea23e1ceca94310b2eeb58ed149345a556416aad9413ac167624cb98328ea0868b4633aca8adb0eb48bf8b3b2615e2fd870679eed28d289139c08736c324699528f8de9cecf8c387bb4a0c5694e75ec61c5ec214cf0cf2d5c51ce382c4b023ac47cb38c50d150d690d2b262ce16250b0239cc753cf3))))))))
(br 158
(br 165
(k 8 13 0x46c9296734c079a3ab3a8233abbaf63bc0899aad898d5fc0ff6c5413a55f61447461d3115734cbda3a59c6147aabe1860ad39c7ba863cd316c41d261cbd14357cb397a615b11b14946143a4bd725a91432365dc3246185a9ce9287f8f52c60eb494494689eabb9221d246c5dc758f550c92b522863a5310579a2738ff50c1a2739571d2af8af9a60ff3ac7b85a99e1432b4609ce54a3accafa08eabe2be6a8ef5fc34cf32360b50b55dcff0b399e3424fcbb9ce8e8739d6a1ae218633aab8678be8cb3ac6da4a1da2fa618619d21963dc63a4a1ee79af62ae18f55ce719e15739d251ee698ab9253bd810bba86346879772faab9821fe8d8609e63623cc32cbbaae56857c77a1e6a8af85c4bb8ef6f4ff1b144c1fe28d430ef3543dd1b3d4d10d3046abe26c8d8d31de6a8f30659fea1a8206ab323245883dc71aee54858b1a13abe9ea1521ea665773ac2c5810759523dc738ab9a657d1d49569)
(br 141
(k 8 14 0xbb98651c978af32c3945e8c91492e2196b49a27f8689ee0b52cc494cb092996618c13ac23a7b9672ae51c9f8c08b4ac659ca49fe6d8ab8ad9631bd5a4ff1bd157654eb1572e25f45c4a14743b42b6929862158133c3541da978b332c3ac2cc2d5592bccf059a1e29c8398619621e29cc31c62822ae618acad66797a25e43c7b9a2302619963dc2ee619c6182678304cf2bc33d1d1ea0cb41c678658a14bc2cd473aca90b18cf52425c5f825ceb33d5b0cf21e0d133cf756430c2fceb1951a22b26196b33c79aae4daf62b21572ee7595933c17e8e859a2616629ceb1eaa387a9590bd32a17a48875b025642cc5e9eaa385bceb54c3d49319e0ad91e59cac97a61a0e6983d42d51d55cb888e8f720e16a31e196bb8689eabe8d89715ccff58c41c63cff0ff20e59d7d6346f451cf51bd0db1867aac6b487f81693dcb31967f9a210a234488d1875982354b533c41c5a4ff30c33ced56543)
(br 135
(k 9 14 0x19e4943ac285251633026593156c63cad97125e5bd490c79a160430d952d232abeaae3acb18c35c433c618d55a456cd12920c335468ab20c3604acaae16919541d63065a5e4c55b24a0c332abe84c86195a17730ccb24ac0aae548898e726250458c568cb1633a549073ab649483ad25641256057732a19e30261868b2abe8caab2ab936bd85dd571811815a53b13b56c30261a6230255d530990c33542ae11e579aa304d1564ef1690739d24bc5f430d8132aabac6074b025a55b4c4057868ac6664c69aabfb2a33a65460aaeaca1624a6745f45059936225e2f430d571aab48b1ba248833abe8728cb6c444c83b32b78da9850598c719630d0725e4957d58da905f460b320b54bc8389d2f42d4a95f5b158c30e30d7d33ab79570bd1863045687394117f30cd50c30428c7504be8c94bccb0e70d1952658274c32f433c614d5505070d29910e57146d986abad2988b49570c32ae76ab214124a349576355f)
(br 171
(k 9 16 0x8982bc778e74ec39d130c741c2d4cf654149695953621d232a48b3275867434439cb519e92b3263424accb221872f45498d6840e22444c84899e5e8b115211268b627a85487486898717739d43067b6665460ae665c18e2a4c159c5dd9d6643046782b4c119e5486783cc24c4d9825ab5e68b628eafa09f98e858589a60c32641b4c906d26c0da569b60d098ec3a16cc84c84c81d28eb82568da1d62facc9627785a8698c32b46d8ef5242c636cbe9861ee44c3bd075ac64cbeb0e30e30e4b90716b33c58d3f42c13630c658b58c323c9906d1072626195a698678d33b4bd0c6bd24c43e99e3ac6593106598629d070d327e36c30cc68ca9ce9895ad884c4e708393158c9f8f76c4b51a527e1ce83883b624c8c31a65dda10990d330cc90d334215a214c96542757d1070c34c56b0b5a626db3a1d634ced0c31631a6678369b6929520e933c9d839ccb17e1529888598e26269a2672b0230213a2d4674ed1815acbd1a51822d4e5060b3a644d10d165429c17b4fdc52646cce91aa67439423434ace9326898215f3046999d3b59907b8ef0698578e2838cf04c8fe58cbf30c2d6e78f729cbd0cf2d4354bb826c7111a10a4c9826882fcc13958d564216678428cf3bc3bc5e9b610b2266d95238c44ce50bd19d3dc698c111d2621b6898c12a444ce51911d61ce988648609a62ce6aa3a17a7ab0e5383bc224a73042f43bc729126a834d0706d2247295a3021ea6a95964407128c4b97a2b45f4c10ad1b1304a90af5ac44ce532cc308983dc9110a304af564234678244af14e6a88594617abe9ea68831cad19e2c42c4474cf2a43bcd50c1065a3a3ac7a9526d83bcc31620a93bd1d324176234549ea2bc3d4bb96330cd149569)
(k 9 14 0x64a0e3fc24ad792f1d25a8bda4aad97715b15b1a6928f35cc56d6f10728e07f9de1ea85ab66397b5ac1233fd6b5242d6749251a6b1b021de56c2e69296b57c665430c718738c34c2a458abe1ceada4a41c31c2f6afb622b6de9aa7a8638638d10c9162929ea1fe15250db10f56f439c9b3025a86a88598e1ea5a95eb18639251a25ec1aade96a0b550cb5ac6063ad619e7f8d116ad8abe8e83b55b15b152928c8a862863b55f3ad710c112f35441d9d2fe50c2e617a38d9d4c4c08778db18e30429cd31e61e671a3a02c5bd38a6d571354719eab5834ce70d360456cf515b1ea5486787795e36c2bcff0b139d5f4941e6488858ef0b317723d250d55fc234738ce9aaa19ea68ad20b505fd9966cc8af66a84d9e634a37a37aa1857ad26a8f31826882acd51821d23ccb50d10d12f54317b0c99aa5a57f0d541c6094ed18ed0c298f182d28d29ea18e1a26147284597a31c71ad2ce8688d51a50d53459d18f305c9031e6a92217b2cc9d2bc34418e5789d524c90af2d431c5c47496a50b7a17b16a7499d0b53cd815ad59)))))
(br 172
(br 186
(br 118
(k 7 12 0xcb29221e52d85073aae13e8383e83ad4b284cb0ff1d69083fccb0ff3ac3ccd999e52cbda3618e2fe284f30c133c33ceb0839d673a7e6289f94b2d630a50b1a5dc6189f9ce30a39da96bc52d1f17d30a6a4c513f0c152d9d1d50e77757957c0cd215b51571cece88f93f61452cc118a69836a735773ac5ecc301a54933d1f11b0cf16652c688e55dc9f9fe1a6264609ce17317b2f4ab99e3ac55cc341d43)
(k 9 16 0xef0b542c524c509b89098652472b3a09b95729253b3a648b5041c8b4dc3553f1575f4c5274c686a4ceae233a18a5aa9210b09f41d3f0a520eab9a20d1314a9a3614226c41c32e83a92ab8aba36618ce8eca926a99a0e8a863bca118a1bd2847d1dd33a0ea2955b15741cd10dea92428ab98210a728ec818aa58e8aaea48a4a1e1d93544ca42ce8e5274354908669ca29668b1a28e1a11a226452a8e28e5a937484aba3abc834cbd18a2dece87597725c698eb2f43ac6757730c5dcf750c8e8a191f54c34c62867833c728d13fd770d118683a868d830cd532e31aafa6e0d0af23bc62dcd10718257d9d09d0c3334c54dc18a3ba6999a18a30d9d5240609b66899a0eb334b50b517a50839c1d65e99e3bca11070cf3bccd30d4355c1ca538a499a6343fcaf8cf0eb50c31cc52d4292614508989d25a8474b535436a5e8bc93a609ce16a33a2d5851ca3049907f99e33450d1d0c72be4dd5b14a23a609a20a750c31c2b633c75996304e757cb78758509ceab8db9973bc9b986a58524cd0f52422be156a197a73439a798d5334b507988fa166683cccd0c142c67b9a1826d51d0b497a2948eb3a68a7ed181aa9b9430618cb22c54c1466185195e524d53bc4844fc8b0f72ccd30d510f30c659491212ae4fc87992304db674774e52740d548c719de5ec6286a9a60c7615770ef17b1573bca317734c3bc34c61baecd84d8ef3941a6d78bd8d3186cd99e39a6aa922be1de6a8ab98619e629774dc3bd530d327e27ed486a53f3dc4fce350cbd0608ce877a1eb88ab9a29b8e5019e6a97aad8ad9a239439eb88e562d3f0d51075c4688e550c5dc32cef19b50c2aebb9a62ee62846c63a0e2f6879860ef55c87aa61de674d5524cd0b49b50e48c2c2a7e28ca99434756b))
(br 190
(k 8 14 0x18a18a799ab1331ab52d430c51072f49d14334c724bc8d355c17ac683e8da6640fa369a21811f4e5199614614a3907326296bf8f31cd55ded1850f5635d92643441da52baa2d22ae46c0d12456950dd52f416950cbd14a17a768d16942f4d298a0f31a61e67bad26689082c97a05a4cb2f5331333144c8ba17a07f9d636cbd46c47c739a63893a1222745287ba361a550c993959d08d9431a255c710713143143686149b1decc97936a674d10ef2166287209f1865e8e218d734692941a414ec29dd33a694410c297a388c52746341ce6299d5c446d851a555ccc942264c1083a3650c31d4b1472962867399521e55cb503eb4abc865817a638e70c55fca1b7a6054b19334cab855c7d39455c26d7b2be286d28d31a53151b53ce9)
(br 142
(k 9 14 0x428992f46a8c10993440d11c5c51320aba865e9d217733c7f90b305cd0b884d8b31a2265d90cb3a48d0bdbd248455cd11c5b50cb11b1771d6a193221433c599aa7a839a99982182528a1b7a1de66a6626e52ca1b1a508508d50e9294734c15ac4fc46d692960c33bd5728627e2d66982ccd365c32c634c1236af89f8ef1fea1a665e84c8b5992294294c1664266266de9572857904cd77326a191b0de9223cc6087994a2643048d4fc23452846982182c6aae6885086a9321a6cb814229cd50d52653f42c3bc39d3f50d2167409b33a23e68a7e7989b8a7b2613328c2853f18b322b4ad66a82356b0a51930c9a7e7797a665333a43fc679470e328e28e7f94f57d1b0679aa132e68c10bd342664bc9d21797347abb21d29888f9311d962c604992f232674b6a1824fc3345e91b3323dd332f23459d55c0d15ec344b1aee7f8d18da860b466757119334428468af2ab8af8d51a22ee36c618cd1927f94f09d14a77a66067b3234460af61913465e8c89a2bb85086d9824cc1ce999aa2d4304ce9a2b88bbad69f8578bc99e33a9f8354ce94228c528bb93f264ef4854369431a4c81c6af8d346c17e8d9aa15f46ce909fa1619677b2699869819ebdb26748f311b69c3544fce95fd4f077a6610b2f6bf969236324354991e610e31ce91a53053f5ad85)
(br 198
(br 70
(k 9 13 0x4cd6b16b266c282ae2ce99a0e7a8c116b6149914b46c2e2da9cd50c5acb88b594f614615fd1991337445fdcd3d45c44cd85794da991354484b88e50559326882ad3b0e5099485430990da90a5e8e555ccb08b17a264264d141c264b51a226433d531861ca7f8ab50d1b11b2960af50c46ca59ea2429d9852ac52c7343dcf50d2345435c4d511b2ae1376d4b597a4d9364c95750caf09923c2c655c992f4650a185aaae52db55c434c5fcb597155ca5b9a0ca2642864ed57734a59a2296c2982ec87b9370c14cc5bc32e77a96bf834cbd2f4c33bc60996664618ed3045389939414aa593b344304919690991cad09aaab8af8608bd332ab8d12d248432c6983dcbd1a22a6609de19633454cbd0ef345974cd07030cbca1e3dc7fa968d8618bc8bd0a534439ced55c47c5dcff1ce1a239c7f9eea58778e720e3dc508bd19a20e3dcd148439c34cc78c79de838619fe3dd3350d9d0b3099966c2833c4cccb166608679420a133ca516ab886a830cbc8e6a9e678e73045a8da11b15739c879962bc758ef0ff1ce618e311b29e5accf2f43bc4c452a1e21e52caf05997a304ff394e9)
(k 9 16 0x164991d20c99534cc9b94b6146144cc4c9b63681a430cdb1a6e6979050d571a42eb3ab898239419d4ecc30c33d40c14dc3d5435c5a50bca960c152d4f038a2699b0a6a86d454d852642946918539a528e6932328e68d26086849935465c0d4616744884c873b6a194851cd10a1322159d0991cd132349822964c4ec8a1b9a674e907441ca78bfb464ccb5867465abe23641c990c2abe344c10a5af67493629658cb49cd0e939abb8b48729692be99b3a20e35ed49915ec4cd6b50c286a785dc996746746894f214264c10c30c15dd6b34ddd074a6e2ae2ae2d6bda764d8b59373bc9984d899874aae77a9e060b9a6d4ceae20c119e4854f07bb2e55da3266bd8cead21eeb584292109990aceaeea1b4a262276ab9330e92aea588f8599aa3048d899a0e698ab8b5a622ae9b8d1a9618235474a9e15341c4c56b33a999de17f68c6d53b14b346ce8aba6e2fea78aba66af87a830cd9a422ac715d1182da868877a665ad9d1630ef20ebbb9aa18e25e85087342e2429ea5089109d10a5c4697643425081a49d3d4dab8a3ba0ef216368a11430ef2f4690a114a42c52d4332e774657340450d4850cada9820166a18ef1342c93a348bc90a0921a43085d06a8c132e348a18ba5e8cb9711643bd212841431a62c851214d10215072f4728a594346c6a922ce99a01ca60b3aab84f99d1fe33d1b13b41d5f08f957674d3055d0714b3fd9d50ced))
(k 8 14 0xe9314658698e71ca22cb59822641334fd990af266de8af93f6945e54b1955a4d502652121e19934a6a94e9f8e71663bc41c8997e6a86a98a1aa1132659934c54c6299637a60a660c14fc5ac3d5333556906aaf23a44ca964e8a78d288d8afb4a1776050767533054d336040a131ce918233a6a9934fc4cc69ac65ed6b0d513f4c446c83a66b48a58a585ed4b2d26a8c15fc5251b0d32c65a446c31cbd9aa11674a7eb58bd96b14f46c53c5088994e6a8c20ff234169275072ce6747109b1771ce628739de7482a8b5b9a6082d254c8741c54c9b2f61ce34cbda266aa660468e726ce90c15ac44c5acaf354b56f4bd19d0afb3a5ec62a3633a8384c9e613a26439c8d1426742f68d94b6f45dcb583ac6794f46cb5af658da5304ed)))))
(br 160
(br 186
(k 9 18 0x4742ee43a0e7a8af6cc66ace5ac23ad99955ccc59a62ce24a54af619a614ef0f31da3d44c5691d6334c518f1731a6c497b0bd2a441cc50548d34c424cc539c33c2ce698c741c74a16b1898836cc7262394ad0f52625dd9d083883b5a9897a3b4674cd0e316b34c5cccf0931de6aa3aaf839c69a0e3a415a1ca5e8e34c41c69899eb58cd1fe3ad4906284597a2b42b45eace988c31d62ce494355313d43d5770eb0619debb8ff262668cb97f17f0cb2feb39ce15214a629fe0bd3d4988cd1d233a6aabe8987b8af8ff44d630e70c49aa7b91f1fe0bd5a5970e705c567624ce9964942d28f92519e0cf59cf365ca90f71694fc54d1f2de6982fe598d3354618498d307f51c5799619651cc719e14732ce31d61d2334ff57c3ac7f8af14e33c33c166c78cf0d13fcb52f6b391f50d1d52c2f4af85e9531536551303eba27f832d0719e0c564cff1eeb18316e8b1a23e2c65e9da1b63459d29428eb488391354c524c7ac62d20cb64d633fdbd07baa633e1febbabe29232cbb8f71772be4d8c558ccd0c2abe6740b332c32cd119aaf8b98cb996b19fe30a2d2162af99630a5ea8e2c61665e4ce9527ba3a8d85dccd2261fe44c6f57752cb38668c507799abb8759860675072926286297ad9a26a9832cbd0cb14a778c50bd08597a638729860bd31cdb0bd936678bd99a3156b2ce988c681a2738cb65cad1da31e196a499a3125fc5ed8b10719626274b2e5e8669491961a169c528cb2f65e8679491ce7698a1672f42fe5e82756730ccb0bd1966686f4e69a12f4569ad3a50b58c1d6ce8334cb3fc3a2c7868827c911b65e827cbd2945dc5a4d13359d44c19abcac633a0913544bce307132c31cdb07492636dad2f4394ad0bd3353157d0f)
(br 194
(br 180
(k 8 13 0xc68d50cb1aa1a6839130f565443d3135444cdb1524e8a51a50cb1133549d3159d0838d562c37a51d2f1ed0d36f507063d4b4bc6f5076241c59d09d083b7a489aa9883ac528d546d4f2f424a28e698c7196dea0e7a8de8f56543fca509114b3d45298d44c14a2f5bd1eaa78136dc8839eade8979ca2f4ce869b1a9895a14f2be13f1eeb59a62d6779aa1ee3cca316b0e71e64e95a17a0d3274d515a658354f50c752c24436c6993a738cb49428e3dc6797a1664e8cb14a316548ad46d1d)
(br 165
(k 8 14 0x929da1ea36cd50cea264c4ad0af9aa8e833c8d0b11b429c91474d51523144c4ad11329e4c429e9788e91346dd52ce5e87a862b5a1b621e898ff6743a46a8d31b69885d8bd0eb32c57cb34749d1313b42443fc62b5a3d4b56c45ec778d30d35c423e678e711b36c6983fd1d32d5f6343bc1522b436cbd5c45bced62460d7b02b4e95c4d30d33123bd530658f324a3a4678d55ec32c6782cca91ea638638cb3fc136cf8ebb1e11326da72ee73889b2ec48bb8799ce1cea391f0b117a679a60f54bcef56c34c39cce9521fe34c529d214f34d2559dbd)
(k 9 14 0x1b63ac6585ac6db7a635310634b332cff0ce865a26af8679fe1daa7851c33d773ac898679fead8758a78a7b7a5e85e95e37a3b4ff5bc14729e67af657d1d06d9fe0bd2fc629d64758711d17b32c3ad531a62d657c47cd353d8d46c2b620eafb3a2d417aad8f517aadb3a08d674674bd57c57ced0e91893b54f6942be7a83fd9d6642b4d2a621daa7bda0f52341ea6a87a9a64e8bd75457c0db2f4e918e17b56c24cef2be6ab4a8e82f43664e9ea698439da3fc1da474cea62b58d684e8ff674e920e6746a8d695a3b5310d525e35a929ea0cf46c568d509d3a51d57c1a617a2b4db47434c36c6997ab5a9ed898e33c6998b0d33d41ea23ab59a63bd471311d23d459c34cad1aaa3af61495ad7716b5c4524798b59a6b781c65e9d20e938c63c929a6568b58e346c2e26998f0d35acd50ff09d36c769e6a785e8eb167167354ce8b33d436c639fe1d21892ccce96b2f426c26ce71de6a81cedc8da24a7a8bd2b51d56dbd4fc1de2fe83a625dc43d130ad3fc6f489841dbd3d444ced23ab38ce8899aa33a5688397714a1ce7f8315073d432c39ce9475a50eb0eb39cbb869a2619609b41c779aa7a83bcc73fdbd56c64ccc96f051d6f2d6de9ea63452859db11075bc67476b320cb41d8d4c431c7b8b58e93bd1d54c2f4738f516b16b474cb0cea6229432d1d0ff634e908e97a32d1b57d33)))
(k 9 16 0x17b6f43547495b15b32c56d1b2de28646c6a8e958da5199042d930ad625bd3329f81ce79a7e2be8daf60b3b7a738cc98e1676f4ff1ee6c54b029ea1946112658f362456c9fb3a16a2b658c8916350c39d5f1de6a84687d06797a47ca508f94a674893a5a519d09d3a5ad5c406955b4fcf35c474857a3658d9509f95a05c489705a52f26a86984fca91a65687f99a27e3bcaf9aa18e1e69f8f75ad9d1790d31aace8ce97a17e56a36b4831e0e363d770d347d4f2e657ccea362be674839931530e75cd774cc79463d770c78eb53c3a4a56d45dcad0c7aee1d2528c49eee687787447faeeafb3aa585e8a1b1e5cc1eea18e70ff14353d8f2e6daac60cd14f46d6f07f91d19a2b56f57c152215891b9355630334f720e658e71731ceafa662ee4c433452abece82bc3451f294e28d51312ee56852b3a33a66a96bc8dc8528b996b13115a7f8a50a52d653cbd7e5b50652f4a91a22c450ca511a2b5e5036a2865297aa7b7a1e52f5310a590f4c4ad23ae085e8daa621956d44c4bfbca56856821cad4c466b82f68f29aa19a0d34c461ccd14a14a30e66854a626e5792b4295b57143dc2f44893141c8f82f452a361aa8eabe0cd57d0f0a50c319634cad1312f4244d50a53442f4cd52d9d5a58d0cd0549960a932d630a92bd1b1bd0a56354b0234a92c42c4cc8ca9528e806d90a548f5665952b4694cd09118a23a548cd67434c778c505dd4b052aee879122459d0896942258d13b1961de3dcf523421414a42b1a569a2b486b4c699615ece8ce9ce2de53cb498d11d0ff53c758225a533453c668bba3a57b1e1fe57c83ae62ee5a4afb3a8d82cd1d11d1ab3fd9d0cd1ad21457d9d5cc3fc27468a3a2b4769ce19a19a688b519d2c46b4ad3d53f5c525)))
(br 164
(br 186
(br 177
(k 8 14 0x354648d318a1663fc6d90f30c18a1927a96a1ce38c8798610f654d10c34c439c6486392164c41cc314238c54c13132d8926c1ce62af61962acc316b18685a1ede95a20e10730c7d4c4b7ad486186593142c1966198a878e30d11d619e22cf53447593163c2162ad771a95c4a999236c7f8c49711fe5dcc368c21623ec49436a4c283a50b6046a49f9371530c333d0732638c41c6190b0cb3150f6f418a42d0f4c56b2f42ee3145a8839164d84d9a2157314839861a220e619a62ee5ad433340c30c334cad19aab855c7f8c732cc5286186334a18e698137a654a941ced)
(br 171
(k 8 14 0x34c629432f26685ac4db5e48c664ec8d30e7315955f46bd813161a230d9d19e35e13e30d9d3bdd1432834dc868bb2bd8fa83b5d1674daa8604e98623e69af60bd3b54377433c7798a668ce833cc3b6a664f53022f6caafabb81de4f8db3344e87187799a5e848ce321e1de24669891aee6686698132abe8be8314cd123655d91124e9860a90c918ec38c5302be8bd943334b50d328632a5498b302314ed3ac1cad78a1030d7b26c6999a1863443e81426193a1f5950b599717afab022ee3146999ace87398906999ab598109d2f618e1ce4bcad13a858738d1315955f425c758c08508e3654a90e719513a395d15ec654bc8a9302c48739a676a2618e3243128797a0c75ec778a33342f634d6b34a1892f4548669420c93349d0a199a56b9a0ef2f6b583354b0c9246c3ba215a32595674a7071b1250cb5020ec495250c779421de87843c2b4719922f5770ef21eb5b3a1a63245ec224d35accd30d31)
(k 9 16 0x6990b1c6156354778db2741a642cc71c65e8cf1771a95eccd12f0cd35421669a0e7a8314cd3fc31419e19e65a46146669fe05e9233fccb20ed4833ce920eca8314ff60441cc308918a41d1317718620e4bcbb8c32fabd86786198ecb8658a116a20e32cbd62421c2f46594e17b1965e98e8583a4bd1de1d26386799662a62878688e5196246518624bd10a5f4cf0cf31430c638cb13a2b450c5197a33cf54842cc4fcff0d11a63545eccd41c28cb98589895f46686698667a361c610b13663ad616aa589f88b27e2ccad14b3b4c73fc5ec779860c73fd130ff0c720e3553f3d43149f89f9de34ccd1d628e1523152f0275a34bcc310761cbc8778ad1aa35a839ea06395a778be8619de758c393f1793ad891bd2fabd831ccb314ff48417e33cff1a612e44c8393618a34ccd16b6047a833cb53ac5fc5ec61d8909730ecb9fe066b4e7fa5e33cc346c3bc5ac2b439cbb9969885acc71b639d131133447693619219e768b53ac344246bb8cb25e5e57b3340eb2d4e905199e39d2f0e95dc16a5dda332c18e5186399eb598a87ab60598cf50cf70bd34c41d1b11b05aa867b8c72b43bd4b061a1e6689782c54746c43c2f5891893b49b0ed11b1dac49520e951c30d0734c4bc83a863bceb0838e92963b454b1242c41d1b44d53)))
(br 190
(k 9 16 0x3d455cb78e569441c72b0206d6044e9a6097ade25e62a1e0f309d41d6b4cca5b7a3520d16a498b32334665d53920c3a362d690866a66d493169407d55cad9864cc274ed09d19ab5b02ce87a83d47d0eb2f461c67ca79a95bc0c719e5a89d3d5577c5a53aa1220cf0abbe2689ea3eb3205d1dacca621071fe0ff1f47aa4219e61c83a3610f7356f5aca58979211213cc3cc77a662f638299a0e22653c7aa36adb7a069b6a3684cd5b56ca596f4bc41d6b16b28c57c1f49b1a68d84e83eb7a659572f419e3e96208f33c719070e35ac2d63e8de8e239a509960fa798678e3196ab96a05997a2d47107d1221a9cac0b120b58b59b633e6996f4c53310765425e57d312eea5856d9546c5ac0ff2fe83883a1eb58c4aee9994b073a5e18631469a3618e39c7f9071de99ab618941ca58c4a1e46d6f6f41b634cf52ee1ea5bd3b1773352104489d3d43d483a2624466aae0768f356d2120e0510ff1ea518cd0da395215ac2b6798738d341d330638e71e625ec9897b3aada9632641d1b1232b61ce34c1cead98636836a0eabb0256831cc51b621613a2624598a51853ca319e488c39660b54c43e8618c4a9e3121ca6187396a3ad876046241925689d16a11322cc398a16a18e629871f439d7907795a61ab622653d716f54b03bca30c334c3ad991cac083eb2aab8cc865434d4f30ead83154f5bc3fd6b6f43fc3ac1b4cf53c2ae6790730d8146ce9)
(k 9 14 0x52c41cd315210f5accb2621a54c4d516b3fc5ac1feb58c93a414b2d69892129cd51131b6162262bbad63ac36cff4cc9d08d839c698db061325333a43a4b50db0d8a665e4f51b165452c6c5334c4d5275ad07f8afa62c3844ac61ea1a6315813d4988898ff1ead8a6618b44c7a93129c9d0638d52447a96a2662f6ca81d49d036c71274469fe2441a6489cac08b58b590f2965383956b4cd316746c4f49230c99a648c410db1ca7f8639632d62fc628b195e488854710ea23416687859a66312478309d220839cc50e734c6d922898c3a0e4bd790d35ac2c6bc96b23c1ceb196b1b6d7897b16314f5163055ac6c48cd834d070c743d0b10f2344fd2f5aca9a62de95a2d602cdcd4cd893d47499d3522625dc9984cd3113153c42c47c7ab1220e16ac4a62b1b9a19e3125987fb3a1ca1ca1aaf68b54fc43ccb98958c69cce8bbaf699a62b589883fc7b8cb58d330f52d5ad6c415ad884e8ad34a998b18cb3a40eb57d871f53da26244c43c8d9caf4ad6ce8d2853865ad616b2a6d8a0e1a68d8e214e53c38c6d2b42d642d4f3a5cd0a10e91ad4bc33d071c4b560454c19754d6f61cb18838838184ff22674ab63121fe8386da36b1a6606db12b19716258956cb78c4aa61a6b8a3648c718508c22d4e9262bf8b196f2ee5c44c57f3125688d97b2c60e95c4bbade1d2c987f91f262c49962e297a9e21e9886da2634d6f1331333a58113361c32c1d2989074cd7b01ecc743c7b90710718931ce958c38c678ad07790b21c31c9b0cf3fce90699894c47f96341d3f0bd89b33c718db0cf31469a36b5b7a5e86c4ce8deb121164fcad16a79852cff22613a758c094b5bc13a75a1e1e61e67fa7e9783124d8a94cc3253f41ced)))
(br 180
(br 142
(k 9 17 0x10e49463cf72ce9992f09d2a5250a939c62456a421de21639c2f463936999aa12539cc10f324a6984d8d30db0cf32c699528da9e034cdb18ea78ff1ce99833c73af697ac60bf9aa99892aa646d5f05acef1ce99ab60a95e4c59310608a93dc33462d332f2494ef674ba85e4ef0a94c59517d03dd7d36c2b4e7125634a90cb1828585f98d2fa4c43825698d5e4ef17926249462d7d34c2a4569312e2caa9eab8ad89785687d3554f04f82ecad2a432cbd39c2be618d32fc146a78d33dc316cc89315e17933a929a60bb274634af1a6619deaba7612f7145e5750bc9de34cad05e57534c162215793bcd50bc9de30a3543557304eb0a654ad5ad330cb06aa66d28b5aea0ad2a59507795a13e538539a62ea658d28ad2ea54af2ab855d333041967f87199e19633c8d0cf0cb14e2fc1f4cf5e432c598af16729cdb2a42ea2f2c297e69a36a3838cafa5e2be34d1b1730db1a324d9517508d0ea3359d34d570579aa15e3dcc90d531c598698699de3dc8b0ce98e718166ce9aa3161a6ceaae28e718c129d6b01766a84f9a636c304cd674caaae1a60a73bcd50779aa654cd1c6b583dc3359d55cad0d31c68d8638bf0ca95a17e4daae79a660a92b46a91b038d8f3cc29c63ad62ce8db0a09b2d66a91b0d53cc71b4aa782b4c733a19d2a4c90588c9674cc8ce98570436c64952358738cd19e36c334e30568a955cd362c2a46d95f59c39c3048d17b2be4d8a91a658cb34953f15715739c2fabf95f17d4bcabb6201f4469963cca90cb2f4e70bd4bd9d03cd7d2a42a47a8c10d31e646c2b4c15f5c10b3a361ce38d2f069b1e32cf36154f073830ce72b430aa7996798274e70d32bece98d0d333a26cf755d33034cc1162e0837a568a51621a64eb82be99d0e72f629e6995f61416633c659ee34c2bcf312f3aca94954b)
(br 190
(br 165
(k 9 16 0xbc94f1a297853d2f2b42b5570ad50c79856a4a3042947a8728739c51b6569c136a5e8e095a25ec2b620bd33c658c71a2c48529313054f14f68c3cd330b10a5305790f51a23ad2516c2f21a214abcb3e7f8674659fe4cc304ceaf20a93ad255dc55c394ad1572f436aab9221791f5bd0569b634c97a3ea786c459db51b547c46cc51c118a92a9ec08344ff0d355d1319d17532c15a659e64bd310624b137e658ad236494d689994f1a2495771250bca4a33aa19de31c46cff30cf57ac156658bca5e1de3fc55cbb8449ca2ee7b9961fe3dc72a5ece8629e611f50c628bb9de09f3dcd308932c50c699e60d12c6bc94f4bcad1b50e52b4ce8449a20da628bd3041776c4d15d4cd0cb0cb39c8d8988f50cb1ea2f462dc15fcd58e72ae6dd8b0c598a50d9f6d4624ab9432363cd6714368c0ba93a668baa625e8779eaceb620c10db2b46194a0f3286568548c13153108f8da1f4ce8c13342b4589eabc85dcba8f325e15a305793344bcab8f3226c583e9b533a5e450c6299a7f897979143335630cb0a546cf534439c778f71e650d331b518a50c27c43cc31ce56851a5e1ce7986047a9860a52f4619b63146985e99718a5dccf057957294c146d4f05686d93a548274a93ac186548b13d439c6d0ad6142b4d149447)
(k 9 18 0xbca1e2f28396b24a1c110b18ac399a18a528659ea0b3b6ac08839ea0ad60441c7057f3d4625676c462c62d0f0d141c738c59dece9860ef1893dc3dcd362c1b6879071ee34c5dcd16756b0d298636668b2a0c318266861b2a0fa1de3dca532a688738d13d5791991de1a61de97862a0e1a67b9523452555c1774ecc113132c182e09810f30cf0e3394a30e532c60a163626242c63d5892b4609252a430cbc9de1e62b436ad8ac62c6928c131432c928c106bd5b39cad1ee69aae0c539c8586d8628705812b4e719615a7aa4a0c5334929820c339cab9e69986143e99e30c3669799615e55c36c71b021e68f83e89d15a658344ff3d4a902b4af38c6d8cb19e3d55f0978cf3acc51a68da9e2360fa5486598a4bc79847cbba3641c979c51f4a913a2940cf53d1b20e29ec2883b8a4bcbd05486d0eb2f51b11b17a4e82ad07714c51c40e72ee9989999a345070b12ee4cd6b0e31b6344628899a68d88d8c54bcad0658569ce5ad3114a0bd1a6dea3617a6698216b46d7515f32e07aaf2bb93b7055751c394608bc93317468ca78c115a4cd891336742a468a4a13b484ce963077a7658c2f4728cf266bb84843dce519ebb94e15a3054f0db1e62942957718668aae66855d251a22f455ccd0ff0d13359d2441f423ea793b6d42942b4cd5e4356da91f0bd182314569ceb1873a4ade8312b18738449b1196778cf55c34c7fa366197916322c2a46c4c497a2b43126d8619fe8da9e15a1072a439c0febda0e5eb621861de658d3624cea661522c44e83fca92b430c73ae292802ac971d5a52a430c7b8a3294ba8fa19a488308e28abb3a6247d1225e9a27a8838608bd15a738618d36acce8cb4c543))
(br 198
(br 165
(k 8 14 0xa5624b18215c13d43ccab99a091aee668910f5294624a19fece850ca714339c57c19a7599e3d4718ef1ceab858ca50c4b827a8a19753345c4af98f1893d462513674d168c0c365cd336625e77844c3053165c4c44bd813bd8f0cf1a63343fc304ce94a618ce8f53446aaee2ea15a5d4cd0a53046a981073a262aec5b8a30a3959d06195233a689eaafaf22ae3bc87a660f51a6e08e09820ad5c5b50c16143cc34c779821fe1de5298f1eabb8a18f519ab886086599aaf8c78d32e23bcaf95aec8bb97131e6a859db505691b63cd31de0d3286b387a9ceafb8a3ca3829882f53114ada815298b826d45295a3ca06da625e8cb2b42f5b51aa3088f9c134434c6785499628668868a36354f56254f0de89153c2acb118634c294d11aa7783bcad36c344e70d133cf51d668434ce0833ca92c42b5856041dedc8608d106d3ddc133525)
(k 9 15 0x41c4bc568e720eaf841d232d636cd50a5262608705a31ca59d891a60a50cc97634d6b74c15a4e8bb0d5312d59991cad19de123234214126ce8af2246099a2b4489950ef294d10d307a86999a295c11b4316779a21de1de698a52a5250d516b43c39c7b90b1deab8d98ef4945dc18285b1e2bebf8f30c0abe3fd1b3260d30e763c1ea7fabe4796749459c3ca494691b315a7ab82c4a662d62ce1d65e99639432cad071aae494a518217a30c624428ab9824948f94a678489aa15714e858ef1d63dccd4bc38aab8f2b126142ae39454b12658669e64bc312186ca95234cad4c54f0eb1ee25e624878c7a0e1b65e4528705672f21ee529a214a30ee2b2218f0d1294ef0ef34d2555d3b02f50f10f41c77986069ad68394f1ee3bccd0c7a0e294668839de758928ef29e3dc5ac2d66ab3219d156ccb1e2f262db341cf54cc16313334d0725e5e8a519d33420e2f59d0bcb3aab883b0a60830c999520c341cd32b53154c1ce2ee1fec49eaa78bb96730c34d872665e45dcd13d42947a8d14ec30e7791f2ee2d68399a0db7943344e8bd1562d6589ea6d42ee778cd1ee568758ef0ef2b433c6d9ee52a9e908344678c129456891262334312998d12f27a92558c58c3dcde8688bd19e488cb3fc36c2f4658ad3fc47ca553c1533dd4f1b3342838234d13fcf546c294738342bb8718db34248d897954f07794a7586187b9e53453b0d0a76316cd89d877b66a98a799e29e29e4945399eb88918d15dccd05d4bd30c1ce548bd1bc3823897536c48cd10569b618633c579a2529ea19a29441cad1232f53155d43))
(br 186
(k 9 13 0x988fa3147a87a9796143d41867aaee2d69f86f5b11bd5e54b18f3dcd552d790cba966186194b5dc1a69f9575ad311bd49424a9f8548c555d9567450cc39852f20839865496b1952d619268a7e186a5b3a1226140a74fc9b19d50c698c339455c38d3f2a531073a8e44c4fd6b2f230d213d4b1838ca94c45ac7f9251a230c98a86286a9861873913674489a24c4c2b621fe3d439c72a62bc87aa4aa5b7a568a38d69474c458cab85dd9d52c43c6ccbbb3a9898619f2eece9a205dd0f4c53f2a6b58d896b0b58ff262ada7e0e3262b5a8e1eaa987f87f421e918b39fedab620eaaeed8b3a61a96de97a020e5e986a1829d4339468aae19150c928b1af2a98a18a397a0bd6755706a8c233a6447d322d0b3a6e47d3943d4ceae2b583956b68c2aece8a76541b33d5d92ee6d4d0a4a33a1e69790b1ea3ba14a57d9d5dcd14fc3ba728728bd2e2d181221f59d36a5eb622f21221fe3d8c10db225b134436d2552ccd)
(k 9 17 0x2b69d8f5344ab84289d8618c913b34462a9e54dbd2b40854fca19a25c5a50d132a2ae2453b041c7b8e72cc154bb3445483bcd11fe618b89627a854b02085344a504ecd30cb94a6d9523d42ae3153f0e73fc2ccf50a550d7127418a0548f62e2478cb3acc90e73549d09d15215264b323e85dd570718d318636d574ec3d55b177276a9836c3167a98157c57c718f35dc3ac7fab69fae20ff3443455750c1eec786d9ea2954b3359d13f0f50f554d3309f889a36538719135ac3147aa661ca20e739fe14e4cc69a62a3831e3fd2f5e54b07b13e35438d2f1ce15346c43d6b25e8f86293132c34cb58d50c55fcc49eaa78b58838b5a36a3836645a6209b32c6249f41c77a62a98ff10f0bf41d632b69994b10f0f721e3056b0db0b3b127f9471895accd8d52a68d8459532ce38d2f53cbd05986d86d9cea594f2a67aa4a0f50eb6051b1471fe15ac0a7e1074fd3109793a13a3551b6543d55329611b1821fe56a8e0dc9814bcad52d791310bd2b43d4355311ed2c6107354799474c441c73a263fcad1b4d287f9ca08397a989131893d47f91a2363cc41c9897a1a60ff39d071963027995a1eac489898219610e5e8165070f74c4f513126c41d132c66a93a99b5a0ff04ea4a7aa7e0f51fe4e89886587b8ef3d47393a31e274eb54c54cad019619645a0e98aa63fcbd4cc2621a33fc5ad310d53d4a71814cc1ea4ea4a9fabe18f3543cc3fd5f1314bd790f54954b67585)))))
(k 9 15 0x1dd31a1c6e6850dcd2d6c880ad5e51d2847183e99a19e23a2f473b0e30e15a2f58930c19e8e88e9866757950dfd11d0e72b42b4a70e31b12ee6847358930cbd073a3a38c362a1841d43734bd2d5d50d197950c30d9d6643345a83354729c619caab859cab85a9ce488c10bf9fe3bc58cbf9ce3aa275570ff19eb395217324433cc56b41fe2fa87ace2fa9783150f55c38c8796714312365dab07c50f6b4b397d5fc5fccb8a918267abe5e815273a5e3128796f0738ef2847190f55c32c6595a28432cbd0cb2a4e70d509d32cf50cd1976cd5715b38eceabe16317a2b654afa05098e34eb1a5ec486c4e71ee6258f2de0bd62419ec48e32a5570cc916664a947419663832d9939d7d08b1c6334beb6a6141fe2fa738c776d890748509965e8e56a55f2d5a318d0e30eb2be6384d9ce5e98518a15731ca905497d57c394af9fe2be978674d53bcc30c909d14647438cad2a43046a877aae28c7597a0779aaafb0a1ce30c39c7b9aa7294ec38c198912f28e1cec1952152c780d5394712b4394c108b02cc593546293a1f4a16b44bc31d830d530a061ba2569ca3a254abece86598905498f32c6995ac68186508b266af2a588592f0d3322838e52862be0d33559559c2f4ca86d9caab8c283a4a1b523bac88da9a330ac488594373431c3886119ed897a15a15a8e9521c6728548aba3aca96a1de2163bcaf17e34c42c644ccbba6398915765434c6d9526143362c6879732f4cc98533c55c878ef1c634ce55ad3f))))))))))))
(vacT 120))
(vacT 0)))

set_option maxHeartbeats 0 in
theorem closedB : ClosedP 2 [(278, true), (144, true)] (rootT 2) :=
(pb 1
(up (k 0 0 0x0))
(brp 278
(brp 144
(up (br 182
(br 96
(br 157
(k 9 15 0x15d1932fe4bd6f17634c47c7faf643c4bd630669de36c6e8d18b7a9e574eb0779d634cfb0b5a7e47cf315f0d353c21e758668ed3fc43cdd08519a2ba33876b0a77ac221e21e698fb1feb583ad6f3cca76dc25e5fcbc9da1f66e8af85ba9e75875a8623e5945955b3cd870c30ff3b461cb78b593f5ecf313f34d670b19870af59c352578c19d6a7a8627ece8b18eb1e66945dafe0eb53cb18f330ec98c39a31a9342694af0fb14f69436ec18d09795ecc395275860c3f9d6c98a9a1e2be9f8bc976978bd9a532634a2f6b4a9e1b75ccd29a316534ac9a7e2fe6fd631935756139c674bc8b7aba61c214a78bb2b25756b066d5d15d59c9f8d9b0e79b1230e1bab385bd691a509b68593312312c3873b36a7a860bb34453c68996196738d08a7ad223aa99ba978978b98d12d26953f1435bc5bc36e695732de9f842b1e7d8b51ad312ae8634c2b4a1723ed9318f3266956953d613dc15e34630ece9a54fc342e48cd2f2574b7869b4a5f9e63468785f99d0bf68426c574b717661cae96b674cd95e6e82bcd132c2ecae9a62d22d2ce97d15d61c6f59311d684db02f2b288f2647c9b62d4cd8ae9bad29ee1a619acd8c30bf27e799da2d20bf62c624a117f1965f4b4af2798ce9a5336684c4a862f6342c599b30c66c5746956b314d33bc0b4ab2d2b4666c725891892d25f4bc9c92bace8bf88eb3668da10c515d2e48e8698cb2d59339d57)
(br 161
(k 9 17 0x36c5c4ed2b25f53336e5ecc98d19934fc2ed671a5352a788e1832dc49b0e6355f30e53c7b8475874fc624c3ac625e33c9f85ca9ec986355f3adb30539d610a2be4691d17d3acfb14f2641ccb515f3b42d5875fc0976a5871692be4cda11b766c57da50d2b52a795e0acb4ab585a5595fc39c133374f32bd6709f8db93f2bd6161c6fca98c3b065f56f67428a3acf72de075b1aaf99b2c65ecb38172d9a9ec9853ceb2f658d7f39ccb057c5796e0c4a9e50b0e77817a284eb1e65ba7e0b73ec53c579d63cc61cef4bc3cd670584992f24cceb1e6187334ef0999d66ea0e29e58cc38af86f4c9b66b18d984bb4a9f8d31332ec58cbdafe5c853da513361c0ab6954f17d5657b18758c5e4d2976578af8af84f9f65e4999760ed694a90ed64c37a5d9935f42bc694a961ceb39d8f0634b70eb1b74cce757c1da73857c759ce998fb2d616139ca70cd2be77a7e1ce58d2f12f09799a778e761c1835fca99f6514c38af25e0db3ec5a8d15bcf7053b1e2c6c48738850ef2bca996916361cd10d327eb586896a4cd075cc61c1eea78c336c29e579ba2be5ac618698db186c39de19a30c3bca7061ae657cb73b458c31ad19861ee58c61af23366946199353c58c6d8d3186c39ce8f866cc38d2a9e5e4998c304fa7e33ced36c3b4d30cd95e30cdd0c31a661c5389706e98634d0716e2fe61cc79894fc2e2a29ee1892fa6e82fee49ba999792bc34c4b8bc8856943b4cd1a1312b799e798b985e58763c42c36c27cf35659b18733633657ae22e229ec78a7b36678d98bdb366186199b6241866f4a528abe8618234c314ad28d297234a61cd099aaf9de0b52ea8e857b6e15e5d8d0987175674cd98664c2bc2ec5e4af33ca7b4a10a4746f453c61b4a468c99a52d4b939d57)
(br 159
(k 9 16 0xb28684cd55c0f3335570ed5c463d5b0ed564b28b2af67f9e6d9b1eb08ac8b7ac2c98c78c79daad8ac83358f3b557306df82f4738c7aaeb098308fa16306738bd8e09a22d5650e719aabab2d182bd59057ab2b283b5570ed29c6899a0d15946d8468ed674ff5ac64c5956b0eb1eec78c7aae2ae64ce7306a7b4a1a233a2f41cec5aaed98739576fc3dc3cc6fce73441ce68b461ce34aaba9e15e39c335574cd8f0c795753c68b121572b2694e72d439d835a447cce88f8999690f346cb5879b26c78ceb06ad965165624366594db53c624714cd23e1e636c26c538af3ac3b479a3e34a64ce763c6ecc69b50d99d719d37664dcb1bb36adfbc20ff39c264b79d61a266ba2d2acab087a5710b299a23eb89c169463cb4b3a1b564cce9a36255761c30e126d1a5e62430e5b9613125d436d6b1ce16a83b1e18768c3666ed8731a60c61da3694c4aca0b919ad08c58c599a1a6c3b4a346c4aaeaf8688ba9ce30e1a518f5bd872be34adf8738ed68d612661ce18e919f6758284ef0429a2798998fb3ac30ed284298e5d4ed0c38d290a1653ed93584584bb39cff2ae3061dab88fb07cb52b59c15143ccb28ef0689de2c27594e20e3bc1626a4b29de538b09c9634d29a11653456b0ff1de99813eb0b922e2ab8bf961694ed33573)
(k 9 13 0xc185bb1e7b8c78fb3b4694c386496e334eb0b730eb287baae17955c658c98c9b4ab29de30e0c4ad268dc91c968468ce49a1634a90615872ae49b4a1d62dc3dcab0eb31d930a91832f6d2986738bf875875ad28383750755c59c55d9b39c55d5f01527b9422dcdb063da139cc487b8ef1ce6859b55d4f4cc5acc18b5b0e29e54ce70dd5f4674be8668bb326b385acaf61c2d436ced2858f0deb0e56c5bd530b529e3b453da563d1f25e41d531535d4ce883ad664c674ba96b20ead841d7f2d6aeae614f64cb7ace2cec5b1e2ce236a79a515d1a553d8347c53c59ced07cb4a32666c8f0ed1bab3ad6ab83b46eaaebe8b395d2ae0dd2fecd83cccd55d6b675a10bf96767454ce730e55d5353ca96f4dbb0e2ec39c75b261b66756f2ae64d8719334450b36e29a10799a2ce99ac781eee299355cceb4a3262aed28d2b7a70461cd29bd1b42ae64db534a66aca2b634a3b4c99a155cb299d5f5791a11576946948516b2ae5d8ab9871f61b59317330e53cb38d2aae668b38c30855aca78fb37455c64d1f1ad352b9aba1872ce8d866c54d7936d571575aced5c545))))
(br 176
(br 159
(br 102
(k 9 16 0x1b63b4758e31492ee30e8f8bbaae1b6b99de0db0598ff17747da5224ed0d116f2242e6428b597767461cbba92a18a18ceb26478694b4b2a2bc6898a1da5ad1f3bc216499ba1495dc2f424c8d0b91845cca48b96546549106510a5894e0b9b4a449da7596e1da3fc85832a5388ebf91a478a718762d0f1a320c3741dc538b5694ab0a71da5f8c38ab946e18c39775a4e30c3aee57cca9d630e5dc61d6b1a22d25cd9519d594ef4bc17a5ccff08934c2e67683fdb318757ca73ac6b4b29b60c3ad66d9f22be15eb597737411e5ac25c69aee6792f30e36ce346c1733bc7c91634c6d8525432e632a518b996b30e6d8779a63741fe63c850892f4eb29c2ae32aa48af057b3ab29de688b541c13436aab92661c6a4d2830b2a61caf07f8724dd2dc2bd0718eb58fa11f057ad65ccb2857b1e655bf2de8387790719d5248fb0e1c6ab9160a52cc48874c8f8c7b3ac3847d772aed2912768ca83485fb3aab8ca8ca966112cea922ae36abba7632221ad28f0b3a63565344f3)
(k 9 14 0x31a0dd5dcb285e8dd3ec6887db7ed299518f1ce604b2b1e594c89a9302b599530e1ce2f4695572ca688738a19c65a97205eb4a5b86d8aba860e72f447cb734cb90e72d60e76957731c39cb50694b70688bd6954338c50cdb0c52867395ea783166e9ee38c3b4e70bd195374738e316b1ba698674f71a61de5d9a21c623e6996a0912ec34cb53b4b70699a234a5c8af0d12d4f34ec1da39cb51491de07d90ab9842a92604ed1b616e7398e16a2d6798b70f308692e2d4b734438c6d97a7b82d229cb738c2dcef1b632a1da5b9ce1da8d862d731a339d072ecff04bc5dd43214c914a2c45bc594b7b4a62824663ce5aca57cbbb4a0db246d2ade5e820e2dca5374112d286956536c6397a1ce6541b6c3ade1ce2cad29766294e11b0a72144c97a31c46c39c5d932628a508db022ecb112f1466e81c6bba5e25ec39927d831461c9190d09918a5eb4a5b85b8e750d4f02ea5b99212f295c9214324bab021223741124294a0991225fd77085224bd05b93e10a4ed77325a53b4eb))
(br 157
(k 8 12 0xc085b9855bc3fc778eb5a43bd7b0f32de1ba12f5bcae99275aee077af61deaeaee878bd90f2ba738a787790f1ceca8c49955755711f0758b32dd0f15f19b5ece718b3262d256cef55c2ba23e5bb261de3cc6d4d296eab8ed6b4ce9c919b6a4d29b537ebdaee69855c5fdbf39cb787385ba5e2feabb6eb1839cb50ab94f32c2fc659d62ee55ca79c618f5a4b795736cbd0b4aee55c0bd2dcfb14f50ceb15710a50cdb0a18cb5bcb49572ba7785a9a664828d7b2de574392ab97b31a5bca50b731e55d230550da2d40da5d96f31a574bd5a4d104bca50bd53c5acaf50c2c42c4ae9962fc2c4d117a1a24293623a4bc5749f0ab1954bca50c91125e853c552c4b7374f7)
(br 161
(k 8 13 0xed0e320e0db41c55c55cc33bc30c5b9e61de71b0e2d638c48ca332ac3ad6654e4a92c3aee23e5cd6916955cef2bc55c654c9a3e41d1b3345dc30d6f0bb9de41c7395e46c5d48f8cf1de39c76aae25e47c5ac73a0eb19760e753c30c5dc6795e1c634a17a4b9cea787999aab8335772d217733557067aaec987c8970bba9266866b26c39de09719e6185e9721871da1da77aee66866b268f8c319eab8cfaee63c6359515732261b4a63468aae634c999a5edbf1772c6b58d28a70a730c694af19a47c1b6669936fd870cd15e1767396a839a606295e2de32abba9232cef0ba96e2ee34aa795e195366a48578bd63d874bc694af9872ee15ea799339c314694c90cd18a0cd6cc6d97a538c396f6545bc5ec655875242ece72e661a0e7587584bc23cfb3acc90cf92f3acb79ba1bf55cd116a05eb4aab97217717739da50d99ce36d9353cf7)
(k 9 17 0x2ca75b6e0e730e75b021c6165314eb694604c39570e747cc70648d1196c78e72ae21ac091f3dc30258cc38af314ab91f3342de618ab8f70e741c39c71aee16a53d930c98b725e7d9a933a30e1f6af85ba9ed29d61ad5cc674674d1beac3834d9d66cd2aba5e861d7719611d186c39632dc41cab98736c2d4f30f715e778d30c70b530ced0c3865aea3e82dc5eb4a2a874d871955d4a518b1f6368ce94f0b995f605bf6a4ce99561c595a52dcfb1750b761ced2145bc6a587574eb3240f71f4468856741c961db733e5ecb7837ece9a932ac3973574baaee07b9fe1f630dc929ec3857aae316b1a4629e2ccce98b64cd10f325e34ae49c532a0aa162ae87590ace830ece9d6192638214b719d2f4589ee3e85bcbb99216e588cf14f14f5dcaf91b31c34a1e4b739c7243dc57ade5ecd2a5e7d86885504bc7d2f44bca56945bd5d05bceb4bc324f7214b337458c654c2b0e5d43fda50aea1e3bcaf0e70ef2445dd750da5d8d30dbaea61c61c6d1830b761d5d0e70b296ec382dd8757c61d2f6941932e6ae96ebb9d60b339c678d32d4c51773261936d4b311f6546548fb4a0ef326db9572ee628695570d35dd8b1653526d43a2d2875b6a628da8dab268f8d9b163526959561c324588db874db761c7a55d183336b78c3b4a18f695572259d33549))))
(br 196
(br 161
(k 9 16 0x64ccf38c314b18b49870f558ca90dd63437485061861b0e53cdd13f0dd58ca79b61755a4af854b0e53cc50b19694bccb6dc41c2dc8397a25e658bb99e0dd1b4ba98ab78314e71de41ca786db0ec99d62761962d233cb13d415ea7855cb499b53cb58a7ade659ba33e1bac385aade0da2d56916f30e66cb9b1a37e13b53cd19332d6db8b57b453c30e6d9222d5932f430eab86cc912cc4b8a314f5a457b6e1225481b6c392f2bd6f1693265bd953d453cb982dc589ea246578b555dc90e4b0e30ec998d187326b1891ade0bab4a76689ee19d2c44c87a8589ba15e26457d8d2f5b718a15767461ce9b6e1a23b4c397967c61c38cab04c9eae48da1eaba87a9c92d463cce83d5c967ccd9a37b431edb8dd0993d58d2a40dd184758719eade862aea6341c67a96ac99a62d21a12f5630c7ac6b98cf8375a333e548991a23d55f03b5571a2be9911335a5bd0529da0fa62aea33e5ac58c33c838f768cbd16b3141ee20e7ab7e3bc4fd6b3440a16f4c697a3225bcc99522c5791074cc1ee7a86359f3265e932368508b1ad63ec39c36c912f44c8af93b09f9633742c66e9ee759523d427e55cdb19e1d66e9da1ea588678ef0f52bcd121434c7b863cd3067b6634d571ee2d22fe3f8cf2be4bd6327e738619da5a976068b0e32c234d318a77855c429de57877a7e1772bc5d8b5055cb994a6d825cdb4ec578b313b38cbd0df94f4eccb14f0bd3d4d33dc17a6985e8ce8cf95f2dea49731bf55cd105e9a2579862be75a0e06d5f45e4bd0cb2d42d4c50b1abe4fcb49a253c30c698c561c5a425c4c97a6d8214eb3b4e70bd0bb9ea6885bd6317955cc30c31793d4b519f17f58c2855711f64c9fb461d676867d631ee4fd6b163193392ab8e715747d4f33cf1)
(br 157
(k 8 13 0x34cf71a339c7197a0aa36e30ec990a176d185a4bd33aae8738e32d4d10e731406110ae4842b2a7b857aba19d65443d6b2ba5d8d337443c758738aa3755719b2d6ae8b534c55caf2de0e768cb58ff23e59d630c8864593374cd8f918f3462d56955cb78c999b574f732c15e2ae5ac6984295d2fcf716b4fcdd0c09ee32c7396a15732c5f8c33c43262fd57326c38abade16ab49531870b55a55d3dc55cb48f12b69f848861d3f2dc4fcbf1ce3bcd3344f30b49a22d43425498a2bc39cdd0b52d20ab1c64284286128c53ccb37436ec3854ad20fb2dd932de689ee1b36543dd6b1862d271810a68a7e7785a59539cbb0fb32a5e42bcc9a9e186315873ad2f)
(k 9 16 0xb49c664c3bc2fcc39c62c62aeb498716930ec99ce638724dbac60e72f42f4dd0af34569051aae33c64db766c33d810e305096e214dd61cf7062ad21ce63d8719359437a7687d97a0da62b02758c98d10c338e60423ce3838d9b2bec08c094263817a7b9b634d8f07b8b49a33267396e66d5753c798af87baa62ea7386ccd1ad26843dd9314aab99619b31e5f875ade5fd074cc68b6e19eb785eac61a25bc78b0e16f61cdd18731419b6dd570d11bac38e5868b4261d6f21461d931ad24623ac999f193071b0e64df50d1af2e2aae326b18769070f33456f2d41e6758cf12332633c851231a62fa6796a23615264c8537419e34cb51ba838214f297a1f66e8c5685810e18d0ae657d810e0a0e675cb0d1684ca9933743152355c33eaf97358c3449994f5bc24641d631c167c67d8118f2ae53d932de5abda29e2d666c6fd7f11b53d8110767c3362466298b058b26bc9ea0cfad6342c5afa33a3b59b30d5710758c352b19b718166c41cf10839e2b58e99c11d61b355c3ad2f53d9361dbd0a999f10763d9b1bd246ab8c7ae65dcb785886f4c32d464cd118ac3aea2fe2d60dea0e48c768579ba6191d55c55c83adecd85bcd11ba366186919930639d330cdd55c3ac3ad9346c15ece86987b9b65e8b51ba83b0e0cb20ed199f05ea0e2d462b5a1da2bda157d5d52415ec786d8d98db9b3644af05bb6667cd1b0eab84ccc597a15f3b52f0ed2922be839ba0994bcc512f5d461c4cd5f18753d1b0ed3cceb0e3031cb720e738eb1c92d261ce32f455c2be508c9b22b586398d61c46d4f3745ac678f33c47b45cd7531a0f15ccb50ef39231e73abe2ce2d48699d61cd10b496a62a3a18a29e5ac629b620e19341d732ca20ea488d96e29238d2f1492ca799a229e5accf3fd3f)))
(br 186
(br 161
(k 9 16 0x33668c76b6a1920fa6287396a3b5a5078b361dabbab21eeb5af667454cbbb262ce5dcdbb2a2d657c57dc532ac3827eac9776944cccf8d1b6eaf9931a32be78878b0ec186899563430eaf8c3b062e6ca9775bda908fae658cab8699672661a22e4f70f155d9b0c30f5565a50fb31e1dabf8769521d65c83b58f32468abed085a9730ed47c1ce3ad5f23e30eab8ed7141f59d0e2abed288f96b31ede8738af1d62bd8f2e655c769920eb324990bba6668ca90d12941a242972d08e2b2a1722ee78878861aae648d98f12d4c9bbac8832a2a43147d39c659d60a99d6b999d3245a8d10ab9a239c758b50739d62ec2ed9d3143bcf130c57cac8b70d9a6616e3e5a330eab91f2e466cd299308b3262dc2be68b42d198732a7aad20919e264ccb0db19e1da6983b5e137a714f12a432c64c619ce11f3d4655571a552464d8f33c3b455cc38c9b1e2a4af9ea6996a0738b51ee2e8af9a67a8678d347c3426dce70bb36c699a555cb91672ae61cb795f16f32633d8f34579)
(k 9 17 0x32c32c69a0e326326b399f2ee73883b2257c41c8f92f2fe33e1ee41cdbb0633636eb5a5ed4863dad38a20ecdade1596946a441d6f2d6cdbc21b70b10da9ea5aa0ecd9bd16f695790b79e616f6a5075dc346bb830de11237756b61d4905e50719548cbba9232ab4868cd98a4b366d46f58f774e2b02644d0aae33a326346adb5a1a354c74cd195b0ed5bd9b2d6d48c086b58156ca4b0e1536d4d499d30e2ceb583b4ee99d66d8f5e476cd98bc833d7963c33c2ce31d1f31e39cabaa676b8a5dd91066d791f6548b39910b3b36ab992157078ad6b3b363ecd1685451833467a97357cbb83d55f5acca85cd5f31e6559119120eb185acb9b5257d5b1c532aab8645dd34a60c23ac88adb4ae28c3b5a34ac785c9ad16b33c46cfb57d8116b07b9b75acc19776a4605870c1ad6f0a921c568c157644c7abed98c7b5a5dc68d8332ab481f44c87a9a23b55b0b597218ad18ed1f631e68abe17231e688b598a0d13d48eb2a4cc0b73145dcbb3d4ed55da10b90b731455cc91952d455cbb83e8b50b53b5e105ca0e0fa799ced2879a461ce55d5f5653f))
(br 206
(br 161
(k 9 16 0x17d0b10f31a639c7b8fb34587085107335910cd3242debe87db2261cdd16719b2d299832ab4a0e47d9f0d364c64cc6867ace5fc17abbb3e7b8314758d48f35dc3ad8f16b0d12d6c195ed286e8d297ac68558b59a616b6946957775c9199a9fab22f62f62ed453922ee7057717748c839c937ec399a30ede8c384fc978dfa0ec399a0cd1bac3a8adb83c5872facf9932de1334fc5ec20e578cd4fcc38d31eeb5b4aa4847cd316919e8d85dd6916967cf71910649d6919695bd530db0d12bc36c3bcc3336c385798a2f2678374af07aa7e4ec8528a0f54cc618d11dade976042b1e6d8e346c5dc2f2d29452bc3446f4d297a1a222cdd0bd33cf51771bf2bcb7a767b8d281a2d29792f42dc3b4bcb4a5485798a2f24c9ea4743bd3b07791623e3889930c11a6ea8a698698839b638c2665b9e62bc1527998f1871e6bb9de1865e45dced47c17718a26cd33b42eeb492329c46cc333c47c36d0713f0f35dcef08b33c8533557)
(br 159
(k 9 17 0x306c38326605a531c5ac6eb22ad8adaca342b48638e71d60eb18ec396b16b1fe68b4a3b415ed29ba02fd6b28cef1ba3ac3443463758729c23c51aee7199aa48df86fd6b61c3026384cd671a2c88c88b798eb985b8e33345f8eb63cc188599231d8756c61d690514c964468aca0d119a0775776a4cd3026f4e4ad6c38112669d1595a5524f306ead63060b134c7883e9760d322ccd1810bd644995ac1fe428bd0a32d27a96534463c2c56b4cd5b05e8de9a2c3830e7799a34c654d11bab5a928382bc698dd1ce2f5331323441ced1899b1e2fed9ad20ed1a2d28bb99a79ab20688bd5dc1331f65e8cd04499a7687a9a2bbb4aac965099b1e60c31e60da53b43fc7996561c3cc6e8638cd38c594d319eb5ab618a2f4595a516534a6688e9ba06ead6d29a2a4a3634a18a1ee3c4bf1932ec1b65acf716b0e726cbb2dc2dcd305b9ba3ccaf4ec0c7694171315a52a4ed0bb0a131c2a4b7374374b11811c96941842a94e0a934ced266264bd072573684d28c79955a4d13d418e1732ec639ba324854742e60c75ad87374644d089117734215e1b651b223e8dd3454508592618e3444bcef19e0893bc6896eb5848c67aee1de5b9da0db2dc374798e328c1ed2243bc638db24450ad620ec794e0c719e34c718a11e6b5916112244508c399129c4bd6965431e5dd87053b92b99da16e34c644645ed2d24484d97a2a42dc8d3445d07796e16e79885aee9983bc89020cef26c26cdd0dd28c7d0cf18e3cc6d9422c42dc679230933c42d2979c631e6d94e30e6fc42d8f0bf5dd330e30b73bc1125b85bad22c4f31b668870dc93b48533557)
(br 157
(k 8 14 0x579de38c15e344648d35dcb28b123a7b8619931a67387c85489934cef0d343c5796b37463d9b2f61bac98f93dd5723e0dd3dcbdace5bcbf99619a3743bc3245885b99a15e6ea3e69856d873ac3742ee66b0eb786685e4ef34c374af55c19631e214af3745f83e9771ba648ae98715763c5a4ff2de17e489a27b9e62ae1ce878758758e30f31c63accd1baa4866aaec38bb0bb0e31e6668eb0429d6a495e1492a675854cfb0af5acdd064ad65e4bb15316b55c2f5792d26586e86eaae16e2ed931535a4d13dd2f)
(k 9 15 0xf31772de1babf8658d31693358f0eb645071912ee31e75863ceb5a420eb48deafe7a9ee057b3661d070618eb177067aba8395ecd8f71833460ef1d633caf66c25e75b26375a50e0aca1653ac79b260cd0ae9d6649c91ba79aeec3ade3365bd531bd3359b19b63c66c8d8f760466db717f17f5ecc78cd17b375a519b57431e66b261ba41c3757d10748d9f0669bd5ecae8d35dc5742243ccdd3341ee6e8cd72cde8334dd166c986887f99a9186482fcef334654d10cd374374d341d875ac17ad28c524615d6f448da566c6e8698bb9da5b9e648dd10db1773cdbf1073a6e8b7a392e0b1e392cab0e23661c41cc391b15ede8d098134d9b0e8ab2d299a20e3745b839d0719e5dc6e95e3368d8df97717d6958703bd6b41c918dd2366686fd9b1c3336c083357b5e4bb9876f4c30854755752415e28430c57b02684dd1812a4374d10a90f72c42a46e9a11a1244d11f40b7122684599ee688659e21d6374b12340931772bc73a0ea9aae46cd09523e8b13443c43ac78986468ae82dc5d91a6187588d9762ba7b9420973dcd10552ba3eca937416e32c7d32437415e5bb0e1fe38d1b08daee4bc46d5706e95eb585b9070ff46cb5b0e6188d82dc89162579a216e344d33344906d85b8f10b141c6db0e2bccd17b05e48d3351b15e68830e3ada92c41b6c388db2630e75861d915dccd2245dc56cbbb0e3dcc9057ad65dc61cae843c97942b587b99212f5ecd16a4e48cd9871e960d810a99a27a5913742ae468c88d133419b3751b2a4574574f719155cc9684850cb18731c698d08524f708934c3dda123461c59cabb4214641caf1f4d10c70eb2bc55da11a13dcc926545))))
(br 226
(br 66
(br 141
(k 8 15 0x30e30236d8313363c7d8b89792d267a66758e32ce3427bb1e47c4bc33c6eb36c08678db0d119a33c638eb4bc644cdad6c9a9e31e32663987193322302c18c0b0e142c791f4fd5b066a5e3428e838c6ea5e33c6da9e23a998d0b36ab820ec7a662b641cc9854b36c09570d10eb374678db5a5531830b519a1a26ea5e29e33e1bac9aa631eb386eb0225eabb220dd4bcb598361c644d08dd0b38dd63c41d531a155c7f66d4515733660c41d53055d9b13e2d2a99b68f88f8eb15733c3ad0763d430654dd1422a52f17a0f133c53cdd15336d5f0c7a5e654c18c5abe68855cc70dd1d62d50766d49)
(k 9 13 0x16b16720ea285ed2f53c59c5ec999ce41d4307387f16b5143cd2f68466d230f31ce515070d9a7662ccd943266b4aae2de31e2f25ada11913754502f58f5e44ecbcb2266cb5aae1a55ac684bcaaea485a46b56f50c978c7aaea7bc21e664c3346a4c79d6a183ad5f4ec1de3759313b12f335692461333350718eab8b48af8af286758ca8b49baab8a1a461de2dc97b26a7863d0716b27679ab6c386843446eb26336685234ec8e9331070a519b55cdd0bcaaed0a8a3220ca9ba9db26157644c0a0e20e32ac99d62ae91aa625e0bdb4a978c08cab42ab8c89a150cdd1b728625ed09d60a9b22a19570d2b42978c08bda8632260557196cd8ca92f61d9353c1ba2a4324d116a978ab826cdd5acbd1936b455d23524f717118f1ced29a30d16847059532230264433476ae221ac79a10fb10b5ad450d2aae64463d871a50cd61d6b56c5ad493cc1d6c786d8f747c63ce729259c334c89956946fd9331e644c3ae2ab9690c90eb2dc73abea18266529ba1325e8759333240c7474dd17a2c56b069571302644613345a859858b1e31e858c79ce60cb59a22e2524c8969655070cd075abe19a374a71840f26e8c90c90e0b4a644dd181334615ac3fc578e719e334b517b306694c38d08c39496a4c8ad619a3d55f1493420e355d912d23ed8f344306c08afb4a2bed09da0d1644525a518b5a5954bd3f))
(br 76
(k 9 17 0x3446d8d09ea162c0850d7b143236b78e4aae2b6725a130e19f50cb589daaec886d834c9b41c34cb1604bd0ab98e4fd1b46c9f98e39c4fd430bea86838862b64fc698758e726d7b1572867c828cf50a352436c69abe73a9e739ce4daae1cec3a86075a86d18699368397a28620ed19921a2798da0f31b50d0a509f16e31cab82a54339c553b41a631c758f9069a8655ce7154c569413f3245ac9f8649674cd070a9a0e6889f8db14f2a668868a922c51b1b5ed0919075e453da103d4a91432bcd118e3c4a50f70c9a9e8d90719120e5653f0e39ee47c8386da7e10727e3f9a6a18a190761cbd63430e62831cf323650ce30e72862bc8d9961ce768c98ab93b694135911232b621ec98d2a7eac863cbd99f48cc98654bcaae64d0715f4fd490f329e4fc5245ad3f41c1868387aa4620ea989d9f22e557604d32d4694d08a9af21ee54c1662366393f342549da2c45c8a99923a83aced19418e2a628c6d3445c89a1e63b446ca98788a99ee369a252871841c9fa922ae20eb5b02134d32d545)
(k 9 14 0x1a643c514af1ee27e2b6c389f9873c416aa29871491da9fafe1a65bcb38694d11a631d3f0ada7ec3b26798a29ee7ba92292699875acaf9590dd56c6042d5932dea9863d5330e99834c62a661623156b32a1a65a8c79493453f41c31c374689ee1eea48a495e1bac381daad8d1694b483b4eb57d3f4bc33e4cc59d7b2de57875860ceb31e6345aabe9f8c785eccf99359d070b5b4a9f8bda3e26667c2dd3f57cd303ad5f3d457cb49ce2bec791f61c276688659521ea5885fc9fab25a8b79872765e86d8d31ba8f82f5a52dea49eea1836ca534a15217a788508c531c1b4d33d42f51d0f118e17a2c4d330c1846182f4a9162368c5036b4a684d12bc1ba6886e8f118e528c50c32841bade9621e20612a4688bc942d2854838cc35e5bd2f443c6286997a31c286548bca76315a50c7294ed15472412f704bd6948e86998634a0c315e67b92ac839c174d318e7a8af1861931e2c39a52f56911d34a2bc694ca986bc83b4738a49a67a84cd9f33661cc30c7b4a61cafa7e3369db025a8698549ba18e3b47894a14a3b4e4869b025a822cdd2c40f719e52b425f4e09870a55e4d151557)))
(k 9 13 0x998a7a5e0eb4bd451232f64cd6b16b0d1525070a4a46ab88f887ad62ce326a98afa92838878c897d524a291e838b39f232259cd29a156c48c8398a2b68faae698525233226847c8b58a29f2292c99962a6246ab8d0a8a2de54cab8d1524f30aba8a2cc2f4598c91a2a491f0c8a8ab3a0e071ad6a48c0875b22a98644f955c6945e865b22302648d153d2f3dc18f605a532631ec88e0945167215a11912e6695951932e62e66056b0d116b52439d812b2d285ad5b64434c638c91a2ab9e62ae5945258332a326ac95f32218e34a688474514f515ee096734cc8ad6838648c298f694718eb68dd13926d439c718eb15f3ec38d6b6443ac694e360468c7d8694d15ada10694c5524214d1322caa5e9f864545069469b1ec08382c9b026159b07597a3e468b22a7866d8f25e55c244688644b955d456845ac3e4a799536c6282d4f30c0b82724d088eb22b583e56b57cd31911575ccd14fc20e6987597a0c716e7598a0bd694db14f27e55ce317d12f694d15251b)))))))
(br 162
(br 161
(br 184
(k 9 16 0x182a584754f53c8f98f6347d87a91f1ce76860aaea797b1f615747c739dacd88f860aae1da42a965485ed9b31a3620e72a4ed655730698c931a0c93c4ad18d334334ea98218242952c3869830c1d47a952698a53b4374a5859d4b3b4c11c421418f214bf8c7b1aa78ed6c5a505c94f6b4648d517d304275bd0d30d52e4788a797331e60a3a31e66847cb72ce39ced6a431e7d5b138a23e5cdd90d56946c57d0b998f634d298215a32a6aa3a0ad33cc38e717d304ed052cc39da608f50c7b6230e52da1326568ea867a9664cd534adeaf20739da1872ae618fa32ca905bcc33742c4ab9a6152768e2324668778c3a3e4fc5e4d797f30e68c33d9b1af64d570b59533c430cdd19a8382d66e9765bc234f11927b95a0d2aae45841c77916c386946f5871a45094e17955c4bc55d731de47d8730c61c61ca73dc1e4b78679e211a66830cdd0579ba508c919ad2a9e6a8a7863d2f1dec38c3a3e2d661c8fa0e14f694b79ee2c629663cd2a9e35e619931a529654d870eb3b4e70d0afe694d18a7853d7f694d18d8af2c786bddb0dd19ad2873a96c399355cc17340fa0a114f32cf70ed2ecdd2145c853cd690a648cd0bc87d2e43dca112a374649aa1bd7b430c678348af34c55ccd1965cca92b591)
(br 172
(k 8 15 0x3521ba5dd9f19564cba8db8ca877aee2ee7bb3e18f41c3ecef64d9d19d1772eaab855cbbaf664c59cd304c8b5182c9a7e738c68f10bcaee4b89f9ce8f89c85ed6b1571a66199a17b334d116b2f260823ec6af678a0e0684ad5d4dbb3a17733c5e4dab3e4fd8d13933a6e9eecd8ca99d5ccc197767cb197b03ecdd346ceb2633ad48cab4219537eb38688fb5ec3ed7763418f734785a36d447da93421f65ad9d0fb32ac6aead78ab8bd8778e755c37e39d8f33d790ce9de0ef6f42d46a99ebcaeea58bc97319d63c5ec3458f2d68385ec41d8f5ac6758b1952d6c1a7e2f219aca8bcaf6ab86a84683e9aa3242bc689ba3359d5dda519d1ba2f6678c782ed8f33639cd141c3367b87b9cebf86e8e7068af683a3e0ad39ae499d195326e08c99bd5e55701a2ceb7ee49795dd7d)
(br 188
(k 8 13 0xbf88d99363c41d8718f5bc31ab9aee2f634ab797f16f63c2e67baeeb594b06956b3d48f8e753c3b4b987b8c39ce9d8769bd1a1644c6876b2abb96b097a7639cb9856a3ebeac625e1e6578a58a5867ac65d85eccf0f1684af1632962bcc118d33a58cbd98718f19ec99a6738bb97d17d0af2eeceb420ad674cf3dc1ee2e67895e1a62f6679ce1cec7839c61b3a2d663d8d18f15e698618579a66697d0bdb362fa6999e7aa0eb39a133a3b5a1644cf3261873bc79a0e1a15ece714b3e43e4c9a7631eca841d9532632a1a67699e1bd6458f54c31e68993068a0ede8858e768462cd98ad09cb7ac799d32667858841dbf1dc739820729ce3dc990c30db274c133a7cafa32aee8c334a33c3e4eeb3a6f43ba7f5b134ae0afa1951f26a8d11c15f466b421f2474668ce97d34a6796e1ca3446694a19e34ced5dd57)
(k 9 16 0xc31da9796f20e0f541c8f83058f39c33c2d58f23e0b563ce77346a4f76c441d390569ea4ec8fb4215a39d9116f2c61ea12f37467577524f70bb2de778788bb9ee34cb1878b0e29237458cf55bd075ac2def08f0b0e0cfa72675bf32ac88838f71ce10767c3747bade5dca5b3ad887c87399d1ee60868a0e33a3b4cf6a430e2ec63cc399d342a59ce33a46cc3a0e1ca3056f0cf04c95e294679e25bcf77056705dd9516f3264e433e64cdd675bf64415a1baceb92382caa921914e43b4ad0698b79baca9876745fcce9c1305a11772de59c6e87290716733cbb866cd11ca23a4cb2a3041ceb3b0e19e1466543bce5056aee67b9661b3a19e39cb996f73436c7a9a63942dcd15dc31e4c9f233c394689ba0c318f1bc5baee568c10739322bc838f159c42cbb8c35bdc16c5575f41576f42b4be98f714ca8cd99518f346beb9a2fac68569950ad3b5a16445f4186d183e89d2ae355950e18978e771d6761c3865d8f15ada16741da61cb1869aced0b6a33a2ce55da11daec94913f073ac65257733e342bf85d85db42ab8a4ad632a635671953062aec78cab2217739c7c8979d641d530ce976b585ad8d59db7061aa620ebe99d2ce33a39abeaae25e1dabb875aa61da3ad8f64461c3b4688c96b4cea92b78568d1034d072b4c306195ab5841cad2d41ce688c927e2fa838619d619228cbfb423e8738739d6769e2d883b4be8cab5a978e997d6cc5f5a11075ac1dab5883afaa48c685acaf674684b9afa33a658c68beb4273861da13367aace0eb4bc7b90723e2d66cc8fb1a0eb41c274f75bd536a575))))
(br 133
(br 171
(k 9 17 0xb2864aeec88c8ae639a17339460b3a1af6442b460b3ae08595b319b7046bd9159d7d067991056b92e0afa5d58b0c5afa1aa5d5910668dd644c9ace15e34c3e4d51ca5d57306aae659c3558b5bcb98f92ee5d59d0c91cd3827299d5f441d1d1c30d31c41c5730698e2c59910bb354dd30c3946491d3224c8be9491b559c5f5912d5951af32a32a604ba8e4afac58509a156c6bcc08e49a15f416a678be9ba6f58b524b386e8c5973030dc53744e431cdd735af604334caaca68430462cdd6941ca6e8c119b3166c4d795a6857d7046841ca59db10c11cae084e8dd0c12b5a15f4b28b99930dd0f141c5bcc70c333d9b1c1695590648639ba9f8cb0dd394374668679cabdb02cead60cd9a56d42b591182b8834ccd071b9a39a6995ac0a9e23a33a62c59db1594be862c675c15f4b3b42041ccd734674ad5946eb220e6a9ed7866b22322b3ae223a11d27266b6a15abe88f87c9a162c316698c59c6d794f1955cdcd0970e71b6838f967430c6388789f2dc27cad29e6e8ceb22c0b0e067b420cf3057d0a30b7b9a67b4a1aacab16362655732ce0dd67c41c6eb360f362da5195336c08ca98161c61c3758b6842de3bcc15f5c1069b160d31aa8395b1bab986e869a0e39c67b361776846e8e08d0b2ac0b0e1a12446857b3059d5740d541c7c8cf2bc26c679ca136608698cf1ca2f66098619d1dcbd9730d51ca6f5910549e62ca31eac9c53943543c4af1a639467867982ceb5e5685a93906d394394c133a1e238c6987799e382674e52b57d1b10af1b334267587354678b109b0956843bc6d3055d0ef0c99aa638639ce0f116ad799e1622b45c9a68e8b597732a20e3e59f31632ac982d65dd732c638dcf0b90ad2c4e50c30c3394799821162dc5a9a6d7833cbb95e32ab18549a6c88354518d32bcce88b182d28ad9a12f61b6838c10c31a638daf19d3e58733579)
(br 181
(k 8 12 0x5dc9f883ade61c21eb392f32c34c9796f2eebc85e4b719d2f2bb8bca0e2e2196ce98d694c3869acec7ab6baa0e15e8792f083ab69f9770c5a0e1cd62cb515b4e5871af1a60e55f50f0ad1ba6758759c694e698d1baa7b0231666cd78adb0ee0b02302d299d18117762c43d9d19b382b3ab216710761dc133a2ce335af6c42bc31c97b2620e698d7ac6060b5e568304cd67464d7d43d795944fc5d4b7863b2697825ec98c1a7e63bae18e1deb793f29e18e38c294cb43db710f27e53834ccdb3a3746c4d0864d9b674d50294619ca568d32eabeaee13f2de798bb09f9aa574244ad2fa2ee699e236c6ea0ea483c46e872b26978ef07c95b61c61cc118e37432d670ef5dd0f0608e564cbb0c395e63c3950f34d73)
(k 9 14 0xbb95eb78c10af2b6c38e705dd9f34c5dd6f0d0aba5943546eadec3a3e0c319a23ebd9a65bd670fb0c95953f1870b39821dec398e2ee594ad861c66a3eb39a62ca3ec5947dace1952cab386ab225aa7ec98ad869ace2ce61c734ceab6192c8a7e5bc191654c385d96f30c9d059d9d39d1d0bc8b718764c712b4d50ca863cad5e51f08eaf22f25aace17d2d56f16715b47cc332d75031c30d6517357463d872eeb79de2ca2b2b78698d52deae8574db0c139d530e32f21c65a866abaada1e31e5dc574e753d391953025f4788e70af19f31c334b50b50cd59cd30d331e5bc57af6a49731ce1e2be8f91b6b1af21791e259cd317939c6d9322b254cb994e2ee15947cbd8bb59c68460ab25cc5f5653bc788609b61826eade1e2b19863261a6cf85b85799e2b2684d51b63756f0e758d5d0ad95d3343c449873ac62ca6385796e6a86693f18e58cdb0cd37462cb399d31e1b6b285c8cd47c2748e9ce2bcd361d0709f96330eb2aee61c63ce50ad2fab197b1635d59107197d58d79071ac6b883bcd5193394b1ae60ce9926a8ce98f2fa58ce55bc1c1634bc878b3a6a8ca85959531c2d42c64b986658609f609331c61b0e728878c70c705ab029f99a71ace061a1e186bd861b0ebe9633742cab198753d2f)))
(br 119
(br 181
(k 9 16 0x5d8838728d32b4f112f0bcb26ab862d5767c4e57710715b27427577182cebba1c95dd7b1b11572ca6099d0ceaae5ec524ab8d364c64cadb020e55dd6f2b5c107b8d305dab2608428b91653058d0a31e2172698698f927e578ce9826a91a33abe82bc2bc7d3545dc5794919d56cd10d53241aa5958b2fe186ce982ae8648ab9827687c85e4c59a61f4509aa27655cb29821f22f2608d36743826a844b3a2ca6098b4fccd6942dc16e5d54941c609765bc1752ed7743c5bcc71ca5696562cc12ea2eeb79d306597b5e4c599e1656055b55cc30bb9ee4fc5e48b19e2ec5d463986508458c318e2ecb10bb2dc57aae2ae5dd7b38c62cb293f06593976cc70cd3863ecaf13f1573057b3cc31c31cb78de8c155c62d3f20c20e558b743c5bc9f9f6c98578ad30cae88f1472ee7987aa0e276608b295a18657b1613960455d9356c326be9752ba604bdb3a1cf5dc2e45786092a33a254669621764e8ad1daab8678d13dca3af23ecd36bc41c272be8bb957182ae98162c694c08c08e0b4ac5872cf36756506bd5d4e4775812caad85d469466aca9f80cd774896741e6ce834d9d2b5c10f71a15edaf5dc5955b19d35416531c334af3cc22c3350f16531cc30cd19d382479a683a92c38d28ab9a931e39e6c59f1b164c3bad79b3352ca98d0ed0d5655a55e435433e658ada721aa5f4c69ee1962b5935e5c11590adaae51c5dcf71a5595796745f4272d7b2a3160892cae0aee4fc5f4f96c4324704d56944e46a8c5aead4843c5958718e3dd0727e0cd225770d53e59d0e518e2944e5771ee1aa345071f2335791f415a27ece9391a933a60860996668568c11f230cdb0ae971694bc87b8cd654182ac865af2ce8b2b1a6a94218e3dc7c8b28c14fc3dd773ed73)
(br 171
(br 188
(k 9 17 0x1a331e1ce4bc4bcc3684186d998f346528b997d41c51c51c6d982295930d9ae65f59519d1872e6669f25f4cd6543e5872fe19a2e452b262bc5ccad986d98d9a9e0e71e683851cbe9e6608c9a5ec58ad8669f23053b0e30c11af3358b0f94ec5794f63c670f91b31f27387c98f1827987c99531e5f53b1a11f25f4c9a5ecf8de85d8ceb22354c31c632279830cd534c3cc704ad1aa4f830ced4e47b84f8769a615e3b4f314a15a674c3135770d30d33cc5f4354e70d33cc3cd8f1b61a61a666a8e83818ea39656cc2dc6cce09bd6857719d5f412e798d30cd3558f56c3942ee729da5f4214cd2940de2fa4fa762765b8ce8b12faa38668ed2fa978594f325e14650b1e6093614a14a608a110a08f294428a10a934ccd03b58f366e691a1773b4ad0f51a112f2eec998f0a1644ad6f414e66851c9791a4d8c30669ca34c61aee2f630cd995ace84a84a9862e4304cd574254304618da1ee34c6195abe99e0d31e2568ad879aee19a7cb0e37a14ac3b260de3542de688cd3cc33c9d9861a6c9b5e0d1147335073263e43dd775cd1d)
(k 9 13 0x342ad9812fa2babf8b28c9afac88cf8d98ed6445fcc897d1dad2866991654272ca8655c167c5f5915cc32ac08565c16942b476b22d194217568c5dd9514961ca4b0e604be99557415e79afe2e26546555d1b15f5731711b15f5910a49862923cc69aee2eebf8525952e25f4baae62fa0faba85095ac89dad78bf95917f5c4c88c98cf65433cc8afa19a2e27695d2faa3864dbd1753b45cd5d0e0b62beaee8f85dc61861b22056b82bbb0ebe8d09913346054f1392eaca82b57d2b2594baa3a25e5dc1ca618d31772ed75175304ed1c10c16ccc08e68c168433d951c134a685775758b0609a1564334564d50f332433cd7b42bb8d9aca1923946a8b99773345cd5d65451cbe86a9a11e61a6be87991d2dc34c79992bb8c8b1ec3816ea484db4233d771870b75dd650c3b42475750aeaee6555903eaee2eeca8bb9ca2b4678c15f4d1173276594362d9afa2fa978c884e86c5c12b57d089324224b715d5657730d9d))
(k 9 15 0x21e64d77087a76bf81ee97ae65dc3ed7f5ec1ee33507182c382fa698af18b1869caee19a5f4758cf0eb0bea9272aee97a961aa41cba8688fb64ca48d29870f30d11fe689e6355776446957b6746c4c885dcf347c284ba83fca141ca70c11932b4fb5cc4ec1f633a6a94e1f6c3b661aa6d8c3992bfa7e0b941c678c918215628cd51e62e60f3645930f30f36459d0ff3165dd753443cc3cd9d0609e6c99f61fe30e31c609e64e46457530d6f0c119e1a611f306bcb3aa38c9ade326b98a396f5fcc103558731c578d35dcf314918151c61c51cc3aeece8beae6838b2835464cd35dd3b17d5cd395745bc65451d790a594ebf9aa1a614752c1aad0ade6086697f15ebb8bfa7e2de34c2f2b79825cd750d328e5bc668739821f69fb267980569a6c9af22eece97f05e4d364d7351c0c1694a30d11aa31d731795dc15e668c13cc5ccc35bd0709dafe1dac79774e5591713021f62b462cd55dc60cb283ad6561c60af22ca61c28cc118b2e231e595792de2eeae9aabf8b7a72a78ce8c1179322a798718317b0d336ecea8e68c30ced1a161c28c34cc35dd750ed0c89a266832c9d19d3054b0c32ee518a3861947674644ceaee698ba85cd9351c5f56f2ee2fa5dcb2b0e1773b57f0cd187177184678b7946688c3986ce98e798644a11bf1875dccf8c3ade0ff61cbd9772ea0a361d7d3442eec39a128eaeb3a1fe5fc3fd8717d2e661d8f06ccc7916345930d99a6bda8e37a2ca69869b22bbaf283853d8f18f18f3fd8735a1e35e5a119d5649d8c88deaf230eae8668e5675774e55b)))
(br 105
(br 224
(br 156
(k 7 11 0x17717354c302bbab62ee62d6b43c2e6b997756c36d6543c18162d0f5ac5dce761c1b6b28bc8c3ab65ec56d7363cbba0e15e15e73873883af66787398763c3d4f70c799a5ac33caf1ce30c76a1eb383166eb023365659d0cd19d2b56518b0b99652ee66b3aca830c579bad08cf62c3345ec9d674caaba19e19aae89d063d652d6de8deb4256af2ab83d463d570cf2aeb5af231e56c2b56b6054f)
(br 171
(k 8 12 0x6897d04d0b923e7a99d2742e45a8f1474ae8564b29a15e413425c3293abe8ae88d67433aae8ceaca20e36cc7af2668b997d2ce3425f55d374c11810c15f45f4728f527452c688a91e21825aa3a13aae82a4589a212e61858841cb130d8109d16b3055909b0b130d5d3747103d4135cd5e4cd2ca11a2659d04cb3aae866b222ba304589ba6a82eeac9732f6ce8c3b2217317766cc785ddc962db119d1e2b588f90f19ec98a49a161d7d2b25f4678be9ba56cbb9861af5f42dd7717d2eea396561c71447847afa1625f56706fc79374bb82c4790d283b3a33d6b29ec0839a3499a1074759314b342de823ad7b266857d5e4ad)
(k 9 16 0x1822ce7b8bd95b0b75dc5cd9f1a117d136ad97761d1f18109d5f42eec3aba23456a8e173344605671673ed3f33acf8cf15e4fc31a9f98e63c1e69faee0b294723cc597e31c7db0e1650ad604132c096e9f89f99eb3831ab9a7e31663daf09fb02cf9871491aabb8354f509d57478ace7b8c69a5302a786746e85c99a6a86595a30e30e4796e19a60a1eb5859d0f18e33c11e1722ce7a99ea38b387d856acec0a7e04dab6a39772a617232a66ace8f9e6c98bb86daca63cb58bc96b2ba1261c424c996045e4c09962f27aa8e2ee59c5dcad85796b59d810bb0ad604305a519d335654fc15359454d8f1730c35256b61c66c3b55359c334574ce98131e57aee87833d6514f5dcac87997756c19ab9aa619d56419326d5b5e45f4c9abaa386187aaa618b6045dd5d1e764cf359d1f46c5cc61c5cd8154cbb8bc973564ad8d8aba18d6c431ec6b023021ce63d875f46686eabab3863d7d17d15b63c6cd535e459d7308b1a2264caab215328ee68dd574564a98d9acebbb262fa2eec38c0ace0ad605531672ee6555917b30e19ad2aca13233e4eabace86746eaba0b15243dd651965d815a589ba2645cb021e632ca499a11e3e4af0ad15e2342b4cd3c4344c68ce93a5f46e8b39a118163460478af218633d7d2b42e456889334f55ad07)))
(br 217
(br 131
(k 8 14 0x17ea99951953343c4ad09b33c724499812ca15739d0f0ceab29f88e99d10f2742ed8f19abc8b211a2eaca86798154c61d6513f19eb582d51d0bf27433c8d0ab9826686787891a2bcad5e42e62cab5a7e28ead95311a54d6b16b33c688789936540f1234cf5e5570bcab25cc344bcaca15264cb9aa62f2adb1e2a6186678d15dd9d1ac67454cac8a9b02594ad31a5f45f42ecad152334b51771ba1ba6a8bc91a798db55c1e6abaca2e65dcc9aa65384682345495a334b90f519aa99a206f336179564beaeeab9531575cc564b9b3e1ceb186055761cc347c5e454d7714762cbd9730cf5acb18ac8a4ad658d3f16b2a6c3966064d791e2de981322568be93a16b04c95abc9ea2741eaed8569e26044e986ce86745686756b2ecc31a26e8bc86884688b5e45645b986ce8b533567)
(k 9 15 0xb386793f2ce19e59d9d3dc1eeb394710f5dd795ac21eba836cad47d9309d8a3aba13b59cbb19a33ab2ad62d6c998223e2f65ac47d9351ca788784e9ceb39962ca56c56d7728e17d6056705399e2bab38b3a7e01aa5caf2a3aba12e5e4c88a730eb385e54717959d5b47d930678f759c56433d7908d19ead8678af59d4715d15951c604548f119a5756717717925cbd8cf326ada3e2ee2ca7d87dace9fb3a28e1812fd6714733c5dc3c56719d33459cfb4fd6b3cc16633c57b0233e6585f8ac95ec78f55e463c5f85accf6058b51c51d8706755d2bc3d54f5dc61cbb86897767451daf1652ee7d867b169f859859aee1490cd594b9b0ebca1e14f14f61c7715325c5dca715331c19353d772f65ccb70acb160d55757951c2fc5b8ba92e31c5d4ceaeeada3e8d8474669f21f26a8ad32656c6083889f93233a21ead8ce8cd3e57907caf2374d51643cc574f729e1f25786a91b0f72b45dcb29753227999e0f32ba6782555d354e70cf0254b533cf30f938c3e42e45a99e738574d515a7b833cf318f39c574f730579029c5699e63cf30bf19e7b8af0cf16e32a79a7e19e5743546091a27411a68a7e73b3a35833a6085c99e738674e7354568b70e716e718ae87c8dd604789ee2ba37e644ca8c08d16753f1ce63c1da5e47895d70c3b425cad31c63d8b33c579e6b38c98ad8dd153304db0e51b6679470cf5dc08d3dd772dc654cd85c9aa15a3356504ab2a618b71915dc30c768dd2ce2dcbe8bc9a5172bb84b8d51ba3055d0c30c35dccd1dc5dcb28b2b226046457119d6548d1910a919a618bb8449862b4ed0b12caae8b533cf347d57))
(k 9 15 0x3349319133a1f2bc8af3cc758c09472ee3426a4c898115e7982ccb73ac3ccfb4fc5dc15d2bd4746c798a7ad62ee6453f0ed55c24c7a86756b37eab8af1f6b399e33a2f227e33d9d19d3055715729e59ccb0ceaf237eb38bc967574f305ddbf59ca7a7273827c6795a31e2d6a79962ae608ce9790f133aab8ab99d574d519d0eb5e4245673cc2d65dcbb5d4f70cb2ae14757419d66da12eeb38ceaca2ee6755b17728e56c5dd6764c18766cd1b8e62c5f5bf0beb221dada99d5dd573cc33c564ad84db261323b5810d133451cbbaba79a368f8c787aa3e1323445a96b2bc4fc674674af5dc5ad8f07aa3e2bd472ac2ca5f8cface28ec58af0b52ee172688abb7e19ac38579655e45dd5d47cf31790951aa2d59519133a5e48d0af574e70abaee1771ac5e56b2bcc30aeaee1656756b17963c2aea48d497959d9b1492ce2d6ceafa16a2ce6185798f5e59133d070838b53444ec2557d09551c51d6b30433d575acbb8bca8e6a87d9a2324950b51792657d0ae8e6ae22fabc98d254da98236863d5b03059d63d6517917728e8d93956418f594d1179565571791b131a3b2acb3a2f21eaa79721ea196166cdb3a688ce8f33056b2340d2468ac8f524420e112b58bb8891e6112b5aae618921473ac55cbc8ae97919d5951f3ccc13340e2679592e216a2f24c8b99792fa6089a2ae2ee09ac096a9c862d571322f25dd393d4182468469ea19e304c30f55dd6b3b456c2fa6055762c2faad95d15d5659d0618e2b582aeacae62aeb887dafa5ac5c43ed6b234c10a931e5ac2ae53d5d254bb88d4e40af1863c8c1254d5375a5)))
(br 189
(br 77
(k 9 14 0x1470cd2c69789783b52f0a146d7733c3446e833a5daae5b858c75a5e53c3755732c594c69e2b1833d792ec33a5daae5746e9aa2e653c53d7f30e5dc33c6eaae9c9ce2fc57a8e1821825faae33c738668aba5e3ac9f89f9ce2c832c6695e2dc4fce71f42bc6a8344b74fc6789faee39c9796614e2ba5a95a3c45b9a22f21aaae8ed304738609960cdaae608af33c594ae8768ce8c1575570ce97e2bd873351f3cc32c4e4e70ba9da394c10f11da27272947147304cf0e51961752d45e4c13cc9782ed491665e56b344ff0c9a8e17933cf11630a72c6574eb186668b195d19e2d4e708b09730c5a823e5c8a1334af1793047389f8b59632bc2c6c68de78839cd28cf5644bcc316e644bb3540d7aee66d9d574304c312f2ba61ca12d66ea0e16a33abb8fa2ae2d6c691a1762ccad177574d10b93ac2f26898223633a2b4cb1827285745fc710d12baabb3a0fa16e508b31a24285d95a15733aae9826e8598594a32c633a5acb30ad5e4d103c4a15c4bc98153c3043366eb3aae99e2b20bcb3ab585192e1f46eb4a27e2d68385099e7885c433d7955c5c4675795945e4b99a5564b597630e12a2926eaae35e3757f0b5b5e684274c12ee33d9d574d53dc30461cbb9a239c30ce50bb8c13dc5cd2f374fb)
(br 91
(k 9 16 0x14f1a317f575c107695d5c4c0b5211b6055b16507b9aaaea920eb1aa668c111b1ea769bd1d919ac6af22ca3ecb58c1af23665dd5d67428428579076942ba8bc8baace5c4a795b2ae428838cf2ae5d45e55b6743b4ad85699a2b66e830d5b6745dd576059118102ed6b674dfb421a1675951572ea59c55d9d6441f6ce8704e1b3a6fda16a419e8f99320e1fece97519d55d5b0b5b3a19d2eeb59a34bcc78b58688b59cace9935bc1ca1866eb3aaba92be8d48bc96b2ea3ed830fb2f2c688f9830e755cc793b6442ec759071960dd0c6982b19563ac354574dd2ece71cc97b22322bb89ca7663cb582ece764c29e979773ec4e42ed2f2d646c344579f612f3dccb60c830669fe394182b19ce11626439ced3ac3acfb13f5ac2de688c19f6574b59ee598b58768e53fca78e70fb0d630658ceb0fe0fb1dc73976978ce8c155cc30f50468ad344659ee374374af0c308d3448f8ed17939c679822ba5e4eb0d12ba0853445f09f90aa48ad334f318f0af1fe186ab9761769f87f9ca27e75859c5959d5ac7d8674b2ace6897916b53c3745daae1a23755d3dce36bc5e47295d1861867582d4cb3b4674c10850c7a0e51c9c9d627e798759ca66841d9d2b64fc1ad765b7176ba87f8df9e63ec7393b64cd11811c15f4352beb1a2fac8876b1e67467467557654dd0f519a0bb39caf1071f2374ae8af3dc3051d1866aae60eb18233a3055d0b8982619ba33a594186ce8dd4e4e515d33a1657645952f1a15acceb6e33aab8ab8ecad6d29a20dd34a23a4b8374bfad6ae9ee41c6185a91d39cd50578f53fc6742ce5f8b324c569e617f33a4292f165304eb33587)
(k 9 15 0x2e4668f56346e9ad0bcb1abc9492ca5c5bd322684d695a18d35e66d81704d095a1735c5a90568b919ab8b22f68ca9ad0d11fe20eac8765795ad8d26429e564b5b520ed6941ca56b7abc8bcaca609075e5a117956463cc9acade9a934a6442d637ab8af25645c59116b2f2d4b1a15e3b2c69dd37aca8bc98d0fa668c8b5a6a8705951c16b42cae09d91cec68c0b521ea635794e41dd5acd099560470c654e78cd9a17746bcc185acf119e305a1785670c316770c3cc1e6b5acedbbb2078b5eb5995296deaf213b0f363c63db35e46846f5796540f33e4838cf5e56b55c1aa1d63fd8f306bc8c356c3942b438ccd1ce19a67841d6b35468a921f9334f083dc33ce56cc395b776447c6dcff19339c7b873a0e608db86097669430467a96de833cb10ff334609d6bcacace815b41ca78cea8e574cb3ac2c62c6468b1a3a274a78635793046743eaba659ce17115d684af0e725e41c51ca799675833ab3a5e2baab9072ecdd0ceb4233a2eca4a0e1873cc83af22f28d863467ced5e41cebe867c8d5e59d3042faceb2214719559cab9071cebc8ca97d0ed71473b22ba9a20e7344214ce9752ba788b391b3b43b5391ba2fa2ecad17d2ca19d5e4ae9ce19d5e4ae9d62ea2b4ed304cf04988d9c61673ccff2b446ceb0ad41c1dabc9a531a2f2ce9713042ce5dc38d871872bcff0cf2c67587599541d39334a9)))
(k 8 17 0x5dcb9810abcb0e604f539a32216b5e48d08511a04591abc846ad630cd513f3dc38cbb19a2f2608c8922469a2b287b8d10e7304344cd5659d0f56b4302b585e4cd08d3557106a99d0f73443accd0b58d1674c1235650c9adeacb1a5f44e42e656ca92f22845e4cd083132604b53d4609da0856755d0a4afa192c0991075aba29e55c5e56b344644ed6c436c838af1d66682caae9d60c3aca5dd5d2f2306ac97d3441f26d8215653accd08911a33438cc95ad9d0e315d2ae4fce70cea0e4fcf71f22ca3d4cd35439c5a8b90c73b5391f41f65dd9d2723021a2be8c356cb885bd812ee302b98655735641868f9915c55704bcd518246cabae256cc096f53c5c433d6f1575cc3345ccaf5dc10f60cd995e3357f15b28e53c1ce50aae2fece936362674815741712bad78ceab22fae0ae61ee5fd8119d0c15f4c08cb56c10a0a1654793dc4692f186a48979f61816bd4f5acdd))))))
(br 174
(br 156
(br 157
(k 9 14 0xc50ce98a6085d96e15e69af62e634c304699d6312b1abe1a62dc59d5f61c60c60caf057a1612e719a6a786996118959cbe8b485c982bcaae1ba07d48c6eaee342a78508509ba14f1f45e4508c25e81f4bd1aac48a798930461cc19772e4b705e8be87d3758932a2e4a905eb1664cb9987062ccdaae4d8c5972172c397e59c326685690c5ab2cd9671a161cbba9e699ee05798757cdb2745797330a5dc1aabb9661732ecdd03c98a3758739c2cc21659aee166374cd95b2ee769a615e3142bcb717b1792dc2c4adaee2e6af9a67584d8dd06a9721426eb4a1ba5486a8eb09b374d33dd0f0b79672f61da59cb716757ccb0b72be61ccd15f0bd15257c66b0e6d9fe29e1a3326a796e1821a6a79ce2f6189342c58c4b3ab4860af23125acc9ab62f2beaae31664c64cc5a9e5acb99ee0b91da6d8b9891b165e45e5692b664c3dd85354304c50af3356f03ccaf0c35ac6745796e6683dc3dd9f09d6152303e95e3c466ad66a86a86199a698698a93b43b412e698699aa2ec790792dcc55dcef)
(k 9 17 0xbf95f09bb826955918918b6b5630d51d62f266aee0bf99a6145dcc530ee0b2a1955fc13632c16e38cbd6a5892ca7f8a999a1a92f4578ff17b1de66aee19a31617abb9a63143343146586399ab79de18ad2ab2ce857c668669a6bb8698bd88d97557c57cd33ac3b4758d343c1772846099a778b797b2be16f182e79770d55d4ef1772be698ca9751953345e8dd1a6879863dc3cc6e90f1ee0a1316304629aa182284cd3bcaf56457d635cca78bf83bd731a11bf34d671731c160d5f15f2f6bfab21a90c5615c131a15ed08579736a5cf0af6f46a57507598a2f59d1ee33a3142e462b0a69ab2bb8bb97f30e2f2afac62ee1da342c38c19a9305931bf31a60d7f0bd9422fe628bd98330ab399630e58cc99831a93743aced0c39a357cc19825b82e4c496766cca8b39a36342d2c4b261da3046eb0616e43c759331a6bb8d187bb0658cc98b18c4b0664cc1615d553ce70afb426f468441caf0ef5fc66d7b1950f33058b7045a48583159b216e08cd83cc6999acaae664c42d7f6742bc3bc374d30f31a6578f762cbdb4a5f46843745eb3a2b6316382b99611daca9790e31e63b42dc618af1a677b3a195584de8b999d70431da12f2c399abb856d890e6b1239ad099566c564ca85b8e318639c67b423b57753d57))
(br 157
(br 121
(k 9 13 0x61cbba3e0c4a6e609872dca38ff11f2ce39c18b2de7799abb8b583eb3aa385ec6a99ac3847d871875ec7388f8e759c5ed47304af0c102dcc1624bd97e05b9824f86e95e738458d097b1795f46f58905c92e1ceb4b166086095e77aae16e16eb785bcce96ec3861cdd1fe5bd893ac6bc2fc6888e982ab860b0e0bf3457704a88521a674bf14732c674ab8ab97e5dc8f89f3557b065af6181214bf374674658bf1b63245ec5ecaf3741233748e8db6245c9825481af48c7d18212312e7f85a96f35e25c7d0c12e57b3446485f91f1735bc3056116b59cdd2dcf70ceb0e18b674b0b3e19d2d65f82d4324b967c6a89926c758b92fd773dc1ee1aa3dcc4b3e5face167086982c58df99f05c9827baf25f8af55c08f25ca3b3e2bc609ce31639e25d7733e316ab8c10b90d7b2667d5728ead9de1a961c316342c3b3a342bd8c3891624c1026d87304304910b72e59315b28e5dcc38254ed3b4648c12745dccd6745ecc99a519361cd50a3b26326bbb6214764c694bb8d9afacf97b5845f58925c30c67caf2f617d15257b1264cdd47cd3)
(k 9 16 0x16f2bc8f86d8b73dc624ff1a60af13715e61ade2e67b8d33bc2ee17b2de9195e21e458bb9a60cd5bcc13bc2dc304184b70b99baca85bad228caf0c12e459cd3057aee2fc64d4706097ec38a3b3e30a8f9367b834cef0b917b1ba579ee719aa1fe2dca38b79671827b87ba1e28e3dcef32c17223a17a5c9a613613691b127b84e851d2312e6985799d3341623249711d5a425cb93dcef0f7147166699ce1f607da6e51d6f3bc18ab19ce0fb2a69b8e70c551cbd9d629e51cb39a613613e2bc759f654c34d1d3dc17d336918c33bc66ca396b34c614c50cd18ad29726082fc6e8d11bf36cf70ff1b66290b0d29ee66cbd97728e699461822f67386dad218307d1febd9ee18adba9e1733dc85ade0d339c7f8f7216b383ac579de2ce5ac35e6dcef1ee73d9334c34c615932fa1deb7b4aa399619a2ee5d843c674cd3bc43ce70d538c43cdd2bc3343346e95eb78c48bdb3a75836d891de1cebd86bd372ce5d9931472de759822f61ce47d7728e1ceb39a617d1cebb8bba6e18d306bdb5e1d6b7ac60b93045f4d785791d304b4b123121f4c0b3a35211d3059317768c5a59d5ec62435ec4b3aca8ca8bd0d51ba2ee624e897a3e8b59821931f4b96942d2b38b3b6e31260cb391f6bc654c1a8ed99ee5bac221e09d5a4578b49a62b6bc85acaf5dcef05dd4725c6e9ce0af43c3345a46193a2bc13ead9a61a6c99de13a312674629a61766e9ce658674d5123344718ce8af3741b6354354a317904e97ecea464db121aa7781729199d354d33dc2d268d692ee619933bc858db30e0bb30ce704357733a739a615e6e85adaf2ee1ce699c61c63545848904daf259d2306a936ce8b38caac26e9ee5b85ecc32a617d3162f2ce9867784891d62464cc58c52c2674bc86299d2f2176b396139c5b8bf34c5f430cef3423750b0b71a60ee2f6ac8acad22b25186da3a4d848d7b312578be873b421b6435a52e4f730557))
(br 165
(k 9 15 0x1471590e736c87abe246292a78608718a4a46578c7564ef19d14953da511d62429e0c56cca3a3a29e699ce0c53fc61c334ed47c3ac3fcb998a474e70d48c53fd9d3040b91736a4ff147334c1302182a79de1fe31ca788f94f39c3048e8ef1b3605471b3336b3996b085a4d362d9d2fe5ec33cde99d5e439c19a619debb834abcab25c8326deaf20d35e43bd7768434c718bb9ded28738cf17730c38d236254f1893428e8594db0d339c62c51c618e0b36186ce9de0bb2bc116c597d30ce75640cf6cd891cd5f462cb3b428e9821bd6242bcd0857b3aac85c54f14f5e4be864d4f684b9069b3a2e462469a9ec083bd7f2f6604cd06293a34c5fcb38d098a60a3a65aae066b0e33aa3857ace5fcff11d55c738b287f9d61da375810d14741feb2982c484746699e3165c8af2ce19a3ac57a8e6989b97f2ee10ac38af04e8af5dcb08bbafe09761c4e8c107d2bc3b461942ce99a057b3a584cd60462c34c66b2619355c55c64ce762cb998209d2bc2bccd18b2ae1cea3982ce82bcc119abfab2779e60ed3fc6e8604c2aee678fb1b61b617753c679860f10ed674d11e636e5fc314ceaee3cccf0a936cff0c714f2ae314cf475891772b2066973314ed1e67fb4a29e1655dc15ec0a8e2b23165e57718b53d5733c51d1f34c15930c669da34c6a8ab9771895a4599e21a930cdd57d1b)
(br 155
(k 9 16 0x509653bd595ac186ac8cd1fece8316619de47418b33cceb36342af8c55655715914f2a458455cb91894746755931419e53d573bce70af0608bd99e8e8c4ac6564f706088e98e2ee5d9ce36cc511d0cf55c33633d5753c55c5d58b1755ccbb99318b246182c2891b260c1334cf2ee2ee57ad6ac9de0935fc26d631de2b2ababe6a8474d50c319e788e70e73ac0f736d1d1ba1ce36ceb1fec4875b4a0ff6242c6609ce36c302a99473ac39c35ea9b126e839c6d8cd3fda52a42bc7f98919a3ac62458cc3aca6d8c49ba1894cc594c497f3acab9ce0af51c6e8599d6bd98a073976ab85d8e758c186b198e36c6e8595b1163624ba9d6af82ca638ba9766199316b5ccaf87ba8e0c34cc5ccbb32661cff0bb18618618657851b0e66aee0c930ca38db3ac2ae5dcb99aa18b55cb998231a1333058b3260f75cca49aab58335cf0cd1866a8579bd3145accd8a315733cc11cf13a64d776743245e4d10a11726a8c10d5182c28c298a0c966c30cd52ee39e60b3abaab277a0e024d573446d8c147427448c33aabb7a668618c2a3aba86886559d334abb0e157066aaece8ab9ce2deb9ab2609de292758a4821a67b1219d304c9ab2ab8608ff3dc304eb26cf3060a3a3267585fc3bd931a95d5731bb2e61aad995e2ee18ec98eb2fe58ce70ceadeb2ab21933acbd875b0e2bc18aba99d5643acdd161335810c48e71812f56153c32468858d8930e509d66e83757b67461c5dd7b05fceb61db3074da9346c4ac6b08738e30b098961c585633ad9312328e5dd75071ac63fc8ead62ea474324eb3cc29e778374af39cd506e90a30e1d76557b0ef1e6b5b3a33a6a8375810ef654d2ac266a923260cf3bc6d8e74741828e986186475811a523a5787999a15e37491b2a0e76cd4f55cb7)
(br 153
(k 8 16 0x2fa5d549085a0eb99791823022d2c5979675590cd03ad4915e798d53dcbdaf6ca86eb82624bea92216b98ac9af2a63fd9d41c474578858c519a838f755d7701e6579631d61d6bba0e33a3bcba868af60fb3458918a7fa921deabade05b9d63bc31c799770eb41cff0eb2ee7ba9255d7f2ce57c34c79879a362f21a6c5aae1aa5dd750c5aae1dece9822ee5243cc5e4c59de5ec5fcc5b4ace8ceb026687985dc62d815d420e2be60af231557564b9079a9219a3cd810d141c3446d8bd304739fe2ee2ea7385fcd55a41923158161439cc14743ccc58ba85f8b75fc5dcd36cc2eaa485ddc12d2ce8ceafe2de33abf96ed28ce832d835d4c58a49815fcef04fb3632d5f3ad470bd85ed9b030a4cbdacdabec08c997f69439a36c76b021b67fb128d8b887b817ed9ad273b121ce1decda161ee34c3465b8c339d7755d4f)
(br 164
(br 117
(k 8 13 0x61d8930630ea796f0bdb4664c6a58918965456d9d5dc67461cc5066b26d2a8e1af53c695470c18d7b2633ebd96f51d752be31251c2b660db31a551c66d7b5d460c1f5473dd7f32c16237461ccd5ec5ed6f05897751cd30b1624f306256331c312b1b0e306342624a716e1a658ccf0c1b12c3abe1fe5ec3fcb70ff0ff2dc62b1230e33d5f5bc3fc694af96e31cc38c4863b0ecda9e2de624d9867af60b72f5833dc6745fcc184c8d366c315876cc3065fc7b0cd27da518737e5f42fd9b5ec33c60d7f57d4746c61ca156c60d636246259d36cbd95f0bfb3660c6954716357ccb0b32be674d30ca8fa28e6984e8c98bbb3a61c655751f4ef09530eaf9921a558451c2dc6857b34ac38d36746c55f3342de2dd8917b6bc5dcbd96f6746bd5f37507)
(k 9 16 0x1892f65dcc18c3b0a5b8cd98323c3145b98528c314cb1770c56149187d9babf8bb8bbb661236259b123655570db0bd9c6a395f46c2640b72459d2eacab3a3e86d264d1099274264b50839ce1a6ce97a1de39cc51a537435266cd099527430635ed993a694cdb3a1c6274950a333a342ca97f1f45fc7b8629de17f6144a9e6368ab99d15717b5ad951955fcdd355590af9961368386a9a6374584db0d338c33683861c7d33a6a8146146c3b3a13e57a0e15e13a519aa34d7705baee16e62ac2778bd847c18e4b9dece83e86a9de57aee19d584d33cccd0caac21aa0cdaf61422fd873bd071873cc69b3a1775d46f4ba8d310767c46cbaade57d6b1951953426a8d78778d32eecd9a56746946cd9d18abaaaeac839cb70e732c6a8ad8e732a179624b5b0e83ac61962ee18e2bcc38d3625570ab9de6a833d5f46d4f30c16f1aa638254cf34c34ccd3cc57c29ec997f31cc3867aae0951328398909917935433cc555c51d6134ce70b70cd99e67cc397734ce301266a98e18a6693a07d41c5bd852bc34460c3cc97354628cd61c08f2f26ab0a33433cc534cef03e9de2dc30634c6bd7b41c6158719517f6157709533cd509510761d890db1aa5cc41d872f4f74740cf0bd8faca9e21de639a21632f6c48e71b65e83bd9d1832146d99a0ed17330e628bd0c93dcb70ce9a532a5b99ab085786da0e16e638f726441c62867507334a303bc71af657caf10f5d40cd41c6795e312baade35e1ce629892beb18c29ee6582b6688588c499d2be5e8cd33c629e28d857833ac39de16b3444a8ed0a95bd8931c62466a360ce952668b11a2bd82dcd1152324f73ccff))
(k 9 15 0x46cd338c798b78f31a661cef03056f3bc628d30f30c71a67799aac82bd7b17b06698acd9961072bc3cc2fca3304ef3fc5a4c382c246cbd5dcc58c5983196e887058317762d59694062aee336c597a8d8ad9830ef5fccb1e61625fcb76cc62cca86c4bd5dc66d071e632d7b3ac3fc474f70474d36c4474f717718b30a5fc993ac3dc69b3a838e782fe7598a2fe3dc5fceb3bccb075996afaea33a33419a639de2f6d88ce89934c34d753cc5dcc1b3a5fceb02bd5919ace9a619b674e197d5ecaf8cb19a33c6dabe2dc4c9922f42654f0eb2e4669a619e57c698db1da62b620cf2bed98658af34d7546c34c3145b862996758314cb0cb3ac3ad871ee77ac2c0818aba8659dec98196d998a19677ac23cc7b8838f31932ea7b860b3abd8578c2a3a3cc6a4614bc8c5b268e97541c15e6054f584ce9a62be3265ed7f1a55e45ec5785dcc52f6ba8428dd30469a0e19d5ecf30c11930ce98213a65b66628d99a6b09d67387787995e182182738ef07899ebd851b0e1e21e25dccf19d19e798db46cff1851b362cce85799353cd305dda51b66288dabe2f261c3cd7734c3746a80fa6ab4a61cf35ec61c699de66a3e1930838cf5e4609a32c2699ce0d30cf62dc10bc99ed99ee36c3666587899328c64c6798e302584ad9790d533cd33bc5e42fe5ecf316134cce8699c607993a2bcc3b3a77aee2c20f3585776546946c59d0f36845dd7962c6747785dcef6c581334342e68bf8d50beb1660b82182355a317f15ece8de860b4264c172c599319ad28669a56757956557)))))))
(br 178
(br 164
(br 102
(k 8 13 0xc79770b1b625ec8517b64c3bcc9841d8734c34d630de9592c6838deb26bd95a35a2c624c5b9626a841c9f99334c5e49f856cc3382b594b0f364d77061ab65ad1d61c306c38689e62ee61ade7783ccb764cc3879a463ad3b3161071f43943ac71b0e11261b621de2dc839a21fe5ac689e6bb8395a32360ef4bd870d141c3bd6b0b595a7988e96b1fe63c75af2deaf6ce86bdb12c2326ce87598a18a674d31aa1b310a18ab0b263553f17f1d921472a6e3bc6591b0dc9de66d0719b27e798dbb0ece8489aabd88d8851aab1b2a2b209113462c7598a1f41f48918b6756109107d1b4649aa0fa0a74ed9d215a5)
(k 9 18 0x34a5bc6f4a9176688589ca13f37a688d3061a5e32ce517f25e61c9f9ed1a5244d52de9d84fda50d55bd590d15f40dcaeeba8acac2624d10ef37a6485855939434a2eebb93f5ecc396f4ec1ca468469761e6549fe688b11923ac62b3a354675ad1f43942d4f53822ea0f517534d870f558db72961eab787ab26d6861d1b17b5fc68d2f2c66e4bc97d68c1eabcaea2f6c799b0ba9a234d876dc5dc63d630d797963cc5af65d868d2f52c27e798f50f50f55e57710b58cac87aa9ec987a8c3b3613f3cc41cf564ca5b12de81a2564ff5d43253b10a16f37a61caca7630e186bd95917b2de5b9fe72b3a568122728368b56241aabf8b7ac22fe5bc5858731264d4f03952f30e32c6aa76ceb4a0d52c22c2a798b695ad74463c4fcc38c3b162f6bb83ad2f52d9d097a762f60eb4bd3b674a7b26075a362dd8731613f39c718cb4ecb1b120c3176718bd9ca312b18c4a9664cad6f40e696e9f8ceaded28beaf6ac8d888397d2d40a92b5796f46f46dd871a358c46d4b036b9ab7b121965644ecb587bb0e6a8bfaf20d56bc628a5af21d65bd8953c37ac4b16d29ea5e823661d850d9b62c9830e97b26ca98a17b674624f517b3120ea1e5b131464b7a32665425ec999531434589052c34d7b0599a63897a29668b3a0e719532675a5e1d68d98a0c995252cbd0c7296314d1625bd0c91a2b78aa31238c64cd316220e1792fa839a6688c2992368c385e45ed9d38c5e4eb2f4ca90a13725e718bd98741c13f41cc39a67b84fcd30d31a2bd96f3cc17618a4ca7e32652cf304c9892ed0714b584e72d51d))
(br 165
(br 119
(k 8 12 0x1d6de8698d13d46949c857aaeac9896f45c8de9a233a6486d1a62ae608ac9390fa2725c9813957d04bd4f0e51a27f8f50cb0e732660ab21827991ac6855caf13f1572bcbb1372ae2443d53f13f2465798e123635870618619ea53cbcb7a1935646d0f5634d306f4ff62c674c6ab26087f95907d29e2de4e5592ae618e09572e433c618b915926581394ad1371375645655730e25e0cf55c33d7725e305791873025656129c25ebb8c59e636c55c79ab268836d7918d584272ce87fa5e584abb161e62b6918d51b13257702bd375849c833a304cf66d572eeac9860c599e0af2b4db55c5e4c595730465819ec7aaec9838c518509867f8c39023252f53ccd)
(k 9 17 0x36c31c26e55d1d36cc11ea3446a817d31cbd4bc474d12ae31e658d539c34430c6dac60ff1b639dbd53c36c36d4f0d13fc91019e719fe5eb020850cb344f3063a5e2d46886099618f304c59e673a3a0c74bc5e4cb0c761c4bcc39827586d8978e73ac1fe7196a12e2cc7598e18e689ea54826cff1373ac3acc393719d5dce530c1f6c59592ee678bb9c69c8172b091d304e70ac9ce38cbb9aa31e2c27396732c1866798733c6899d3163ac31660986739812ee19a7a868d8119d334e54bc2b26781828e926738bb95938d57075859cd89ce61c2ce7f8a713f31e739a28e95930437e6c4bb9873fc5e4cf334f35ec19a4e4c38638608c753d1b14f182ab9b625e3542c6549962bc5d86596a1936143fcc79a3624b09570ff674c139c0c9694a307dac253cc112f26418261c4c94f4bd891961bd3ed393acc5091a9e29ec38b99e6272bb9672ae0f30ad62c38c79ab2bc829c61aaebb8fb2ce2c217746d933123542bc36d1b55d4f33c1b3326a791d060a9ec3ac233a798c794f59c6742b2bc9ea5dc35460b161a362d1d0d523a0c9a3ac79824354f55ce702ae8db3661cc79b60c319ea79ca17273a3e6980c3a72619fe34c61cdb0cd18275b9e0fb2c2728be86398275b761ea36d891aa18e4e4b39961b60cd8cd962c09ca2e4669fe47430a62cdb1a67aa361790c761c61d4f3ac3acfb1ea979570c294f68cc585e5812ee9c8979aa624196c086085cb1aa78304c2b6263434cd19968eac211d62d5739d5f))
(br 159
(br 167
(k 9 14 0x146868db18d0738cf3950d10d3350b18d3bc694c51c10c1346e69910ad7058d33418277ade6040cd435d90acb9a6087348698d355c118d645a55ac34a1672fed9b62644779aac983043dd9319334c1dedb95e1eeb79aa475890ef16b23e31408d2bd95435a52de31221a1365e9a63bd9305f8cf42c2ce859c63bccd097085ade1a63bd930bd6958d35a1d6868d28ef18a669820d364cc6866a1618a779892b46245e8c6b02346b78b38c497ac99a50d9a3e23ed28c56b40af355a50e534c64ce70bfb4a1eec998738c314eb0c930ec0a1a0db42c3ac62b4a3bccd2dd610c4b263042441c6858d30e7315cd69461c5c8b4b2a62460a1a47442c2166a9b638c7799a18736c77836a669aa31ec4b7a30e604c899311f07d33460b4a1ee38d8973442c334d31ce1a67b8d29c6868b88c9b128e96e2163bc605712fe19b605870c0b36c4838d811ded183bd8164c334b3b2256aae08f8bf31e6d867aee32615ac0ad6698728699d618f19a699b6d2868ceb62417733cd30d2b8259cb738d1b)
(br 125
(k 6 9 0x2f6c7897b66604c53125ecff12f10d1de7f8cab3abb8c485cb2621aca859cd36341ca568bd6053b1390eb4bc5cc72a36af85e846c8d17ace8e097b18a46cad0c98b518e569e62ea3666958d17b2f4c15644e563)
(br 181
(k 8 13 0x16705eb9a3355b0e51de869811c6624bd8c50c533a77ac27f83226683942dccd1e686b4a1e13f266b3ab08f55dc19d5a460da531234ac096e34a1e669b0e3ca1a66358110d06aa1ad28c5654634ca8bbb4a644cd17b34a5dd9d58468cd299510d62459d9d0734f719a5b87b8f315e698db1dec8aae9d8d790d58c5bce52eadb993336e69b30cdb0adc82edb36758d0e5704b49754e4ceb0a5689c8e51a2c6866ce5704ad18ac08c686e5852b5936f40ec9aa3059d2b646b4a2c25d4c28355ed2eaca86ab1a868c68c9b3a072bb25b8d32c22b6584c0b9ad297a2fe4e45ddb75a59d1c163c59d932f633639a39aad9674e581085b3ac686a86a8c1675a51a53726047659518d67561335590ad96e3260adb12645933441a6c899a7985bd9d0bb64414629d9d32233a508c50b4b3a644ad334176558f334cef0ce99a216638d30db9de34cbb38c5fc624ceab65ccc299136d1d)
(k 9 16 0x21a0c562436c7d32a3ad3b0eb21a634b90f31d6585770718e51613acbd60430275864cc139c71a3a36223ac08eb31a7a8af8315613ac0db8c5674cd21ab0aee3d49d8d1a3a0cd33abb8694e33229d869a3aab8588b38858fa112ce99a0b11226698a634394334c517f2ee6aa1a31a1cd3550d0c996f2f6285b93349b96934aac91d1590e31593950d0d33d438db924670c6cd8734abf8dcace1aa5dd91071aee6cd6133434d1d55d9529c5648f817a5b9aa17a7185b9ce9d8284bd3fc38c56cd33d43cc60cbf9c6584c899a3221c6c48d347434cc505d58134c604ff0d31c62ae3cc694d56f53b191302584cd1911c68eb0e1e659c6d4c89d9272668698c5585952d46344758911d19aca897b46276ce88683268698755cc699d32a9d8ff0bbaae66877a3ac88ceab2157366c886459337a30e9db12312b1860d9d326acab62461de3ccb7011a5b8caaeed2a1a32ace98d15f1de5eccd1a532a34a668cab3a635b33fc4342de5cb1a346668304cd1d16359d0c6b46c4864d731b15dc67466adecaa7618f694694bab3a3465ed8d0cd65559584d1))))
(br 157
(k 9 17 0x32abd93933a32a6743bc6959d5ac3ac735a51a5304ceac2b78ce9950609ce3950f1d632a6f4d198d5ec5eccaac6bf8bd8bca1e5bc584f764c2feb1897b0e5bc2726d86d98227269a1e1b64dc4e50f0c3992979d618234cf754c32c18b634c49aab48b584b9771893e5813dc1896052f18275834c77a1e39c7586a89798925c759ee305930e51b13bc5fc634ef3543058905bb4a16e6d862cc13bc64c779ee34a624eb5856f0346d29d664d2f0c16258753c29e61ceb0ceb0e6985fc6dd812dcbb9390d5272c3a1e1d661c3948f9a63bd93016e85a5ed19873226256356c34a326979822dc858d30a90bb2dc3345da5e34ce30e305c8629968e864c6d2b45e57d34c2f2b497d17d64c2e55b1790b48fa5659d07d64cad394564be868cc9b7a569820c32bc644caaf262cd191615e5e59d5a42dd7718156cc9834649ad256c224ad98612e20d9339469430d9d08364cc1060af2316c087c95b182b585657913ec98b5af6192bb9a6669de0a735433a5e9962be5ec6998619d2b665869b2a19612e4db265b8568569a62dcdb0af2fa334186b495b3942dd9315b3265dcd3179056b3a66cc319a68c34d93304ef19d0cd36c778668c0af262cd33e50f0e50c39a55dcd31772ec62d590bd36c564474b764c33abb8ceb0e64d7d1f22fa0bb244bd0bb4742f2be99d64cc139c3bc474d30645890ef62c2f5a55a4bd8f61dec984745e5bd64c5e57d3360b9435a50910ad6f48eb3a6087caee1935e42ec6d8b79a52dc694d306895ebdb3a0ad34c728c11b6be8c986f57b6741b5910e30992dc136bc9a636da52f5233dd57)
(br 155
(k 8 14 0x5847b8d2873cef0609773bdc1674674674c11d662ade0b5b6e23a634ceb9e77aea58c61cb590f635c16756f56456d770c761cef18762430cc0af61ad5ed634e46055f0cd083b0ec087587a86db0ec0b123460eb68cc558c25ec08c898b0db20ed1ac6afaa61861720e31ce6197a435a319a65417a67466b4a0bcb3a5f4c30c599e3046f58f334ef56416a314da98b2b43127b97a3166559d1231236742f435461b3a5f4cf0d1b02ad97630222c1de67b1619561d9d1231c6578caac6669ea176304314739b63e42de689e63dc1e6458c716f19a61cc306199a578f70ca9a330cbb3bd1d55c19a18216e6698d695610779ee38c624d29d697848da53123543bc31a779aa16e3bcc29821dec4ad6b781f67795f0cd3156112f16133456b625fc2dd6b0c3a5ec4b020634eb4bd5f18116f355892d6b187c8394cf1b619b19ede8cd9f2304c33bc33c778f93dc73856cef0bd624e355d4f)
(k 9 16 0x183182306738e30678669af30e71a163162d2c38c7982394ef55c0ff31c71b0e1de608779cac987282f4d296e71a361b3302182c99ce42c19e638ab99a718858c695f2dc42d81395630bd1823446243549718233cb718d0c961c23a56ad2304ef3dc68cc485b98f604182c48bd183346afb1a1cd1ea312de98d1892c226463cc9604bd6943125eb26362179214b718b2be30ed2ac2304cd3ac35a669750f569430c66b3a1ad68c30e61b3abd8de8bd08b16a30e6199a16a2f42b4e5187334ff0c33ad810d199d30c7d9de5ec674335957056f17b2debb81af3bdcd5bc6f57719b1957042f5af43c34c34d8d3dc5dda55ac1f6bdaceac8838e71ad5ecc4ac634a1fe30e34d8f1876958157c5e45a861ca70e32d4b18728e3674674674b1af262d9533468c33491866ad65f57730c30cce96b17f3160c33359d65559019e698f731256b7a1b4d28b5034d877045ad891792b60cf3dd8b7345dc69959674bd061dc1734655791812f2da85dd796c418762c382d79875e4ef6f430c6986daf2ce99a7aaae9c83558d19a1ee2ae678c49d661d8b0d30699ea1a33d58f35a5e98d1572ce42cb916f30c66b021933166683358f34cc6885b3a2ae3acc5564334c4ac619a0d31d67ab1e346b18d6b16316c6abe0c5196758c9b6618e6cd5f4bd53))))))
(br 186
(br 156
(k 9 17 0x605913fc57c7f9952eeb08afac618d59cf5018676abe625811816a4ce82dced0639da18e57cef1a6187735890bc9dad6b02674568c76b433ced07698e3e818e6a95a33ca12ce1da6299d67cf50f502a55f3b473589604eb076979346c4ac603bced6743bcd31aa33cf55dd5b073b1e41c7b8684e72ee6186295f18f2fab188698267457c57d773b4eb1771da2ee5acc78739773b5633d54318115f39c0d531c9d1432be568af8639ce76819e769ce628c79071072b46355f0cf3b4d33d431eaf86b4ad3d4c6972312312c787d1a9302af8152c097757c31c3d5371cd39c528c12eec49da75aa60186dc9816d4d48fa728c11b517f30ade95a2746d443d731960b72445a89d0c53043e9ce11215a27e5ab6a7a9da16f2be66d7d15f31654c7383ad371373d45fce766ced0a19825f439c3144c9d654ced1aac7b9a1560997e4e51721a139c4fcab314ad8618cb13f1322d4e73b50d0d509d3043d4ad6340cd9de999ea1a6618eb0b79867884ccaf3940c30dc8f2bb9de5683fcad2643bc9d3b419639ced07f9f630c76b9a274c167559)
(br 164
(k 9 15 0x1590729d6e68da8739776a4294ff3442166d8638489e219541caf0fb1b9654ff3442ae5dc8796f2b661830c56cd12dcff39430c695610cb17b196b09ca75865465428da95dc5dcdcab256cd105aab2738ad9b67a8fa0e55ac18a325950658d31e2ca8ee98aa99d60c57e4bc862864b2618a788619b7355d90ca98a734764d56a472ab21e2107355630e72dca192f15b6f45852319516ea392f192c09960b7604659327598a0c556cff0e718661cbb96f62448c2ecf750c778b73542a66996a15b1e454c81132629ead686cc7a8cebbac08758b50ad9d6674b79773942d4f56a4c4afa4e8788e30d11aa30c7886185bcaf3542d6ce8ab96f2ee619a33c4710ce9e262ab219f31661db917718155cad8c99de36c699e26056b0abad64bd7907ba86a9b7a314734da96f2b60d236c2c4e30b533dbd6242b6998adb4661c1de6259f2c6bc8a1ade31230ea18c4af2315536b4f50db0cf3447182ed6f18e7781e2de8cf344344e35ec36e5b8de9de729fe568738ef26e1a68f85ba1e5bc2b62eeab85b9a654879a7e51c50cef34c31ca92b4204698991ce2a4c51890659ce152ab9a65a89f84fce71951cebb92355cbb3d430c5dc7a96e50c39c8f996b184bca907312f32cef1761760f26396f1b61767d8639e618a5ed0f30ca505da5e1612b25acc72662d6584bb2de778ad8f30d15bcb1b120c76242dd6332c15b4bcbb18a32c314f1152bd9fe0b75ec264132d9a5e6283152f0565811e262862b265ed472de65818a18a67aa697897996c48314549ce1526782a4e716e978978cf5bd433aced)
(br 180
(k 9 17 0x19341c322366ce93a7385d97e57c5f4ce8c521a1ad2b432a6a8c98a93142f2bd95ace97d3d42fe645330eb655771330e31915ac998de8f55e57b17333a2ce62b2a0c9b2ace97d3bcaf9fe07d0eb5e4a71330699eabc9522f22a4b50ef19d19254b2a0eb18234c366bc9de458638d51829986996ac986e4dc8cb6ccd69bd1a658af22f2b599516a644f147464ccaab2a388691d11d674474eb19d6542c6434b91a30e76142d6abb3a8e87d9d621a0d555d9d65430462862b3aac97615f2c615f58d0d2e41c65d8b50d361ccaa3a0ff23ad199d5643eceb6dc2d65d86986986a98a5db6633abd82b5b557c33a9988eb0e654af9527a81ea5dcad61c644cea3a0629232bc8e97b674de8f55ac675953c42e5a54fc5ac999951e2694345b70e72ee2f28f957060a3e23ece9575641b75649d12f4359530c62cc898d2fa5acdb8c697d1914359512f0e747d931a3051d9339c5da1aac97219539cbc82dce73146550d17d1470c539d9d1f425eca97919d564cb15931a28e86ae675864c9997930e30e4ccbc8b56f4ad1950c30bb1f4d50ca8f2628999771a161c6856b2f2568d16746e4c4856b3a152bc8d16341963e8ad13330e1f5b51e13457d3d543)
(br 172
(k 9 16 0x55cb78bd90d06993ace8d50d50d50c11b33559d2b43550d04b9aa3bcbd95f0b52e42d455cb99aa78a3abc8788c70b534cbe8305796745ecbca1a15ae69a219618e7f87fa3654c31c69aee18e196698c139c3042dca1177314315530c5182739d6768bd8b797b2bebc8af979604196c299d6946bc6e56f302695730d30ed6943ccef62d3351c2d447cc319b34441c918cdb3abc8d1abe2fe33c584ef0c1182bf9ce674b98ce9ea7b87a8e741c5f468cf5266bb8bb873a0e3ad8f64c6e43147585a9ea7681de728e59a33dd7d1f439dcd0729da3ad9d6943b46dc33cd28c155ce706957b5dc19d305af3425dd573bc434d297f3dc3447a8a51aa27456a0e34a1ee6a8f547c39c39d772be2ee3b4ef0ca93a8398a5d83549d15f196568cf1792d463439d772ae61855cafa3a1962bc8f95a688675775ac3aced3c5430cd8d316f1d93d4d09aa3956b0ec9aa39da319b1aa3953305dccf2845dceb0d11772d4f50c530a5fc3467f9821662dc304628b73ad4339ced19d19d4ccca9cd1cd6a58d19d18d33a1da30ab5aee0cead6389aadc85acbd95e41caf16e63c41d8142c2bd570a1ad67a89f6bcaf86048fb0a56c0fb2bc788e215e628998cf3d59d0f56345dc639573b59b2b40f339c3dc698c5354176738699e68f972176ab9810629da75835250db7654354bb30257a1a1832ae63db51ea6042e4d10f1302cd8d79a930a1a266d9d4cc68cad98557c66cec8c0b0a0f56bda91a957d6b4753f0e51b93441ce5b9571e6768788619792667387390d36c2dced0e50e7304ff0c13ec75abe1bd5ac9183d4c79a23ba64a3a2ae1a28eabe2be1e28e93e23a2b6de830cc11923159d0c33b4afb3615e1d631cf55dc3c43b4c51ca176609ce2f26f4c685bd33186ce8b9a4631aaf9aa07d344628ab97d30418660b3a355a53bd37)
(k 8 13 0x17b474c0aae30233e75abe1fe1dac995f3b4afb4a0c73b4ef3fda91875dc57c196729d6085196769920ed31c7598ac083ad7d15a5c80b332cc73140c9674ef2fa062b665ba1a0a519d2644898a769d60cb31432ced34d950d12be2bec38ce8d51935e4689de077b266ab2a8ea8e31a16f0c12ec314b7b2a0fb6b58127461ccaa1a0b76041325b8c139ced3ac3b43bc1dad498157d730c565416eca98163c30257d0d1a5654ce98d2bc0b52dc2dcd14340ee628c093218a5a9da304e73fd3f1771725f413a1da314e76a4c7860caf97d6a57312f32c31463c7d2e4eb0eb0c90c92e41967598a0cb12f39ceb30c9d0a398a30d0d0739d676818a86873b3a758c9afa1d676aeeca839cc10ef3263262745a9ce698648cb1ce0ef324538cb6dceb0af0af3ad6f0db0b5193354e70c93ac2b4688c93bcbb47543)))))
(br 190
(br 156
(k 9 13 0x37ed08e5b3e0cf30c73a163021ce5cabe362172d0af61dd2e5950d2b021861866eb621de2cec49a55ac59d8708597269579018277af259ddd0c8ad661cbc8bf982c49a56f45e462d7b0e517730d0b34acaa762ae10f1934dd7319d55d612ae5dcc29675ecb716f30c7d9822f6728679da1dabb9de2f639cab8ab8ab97ad2839ced34a33a99aee698da9a90f0b6a6a5bf0b098b30da51a95dcd18c7869b1a1612ce60b3e352585a539d5f0ce9860ef2e4569ca2d43bc3bd331f639cc142d5909795f1727383bd612be2bebb830d2f2be34d633ac18f6f4bd1366a42ce76b021a963c584b3b02af8ce9811ce61c3264d9ca32d7b0c09ca39c6a4c114232cef3fc68c5dd8b1571cebd8d30a1172316674c10c13ec30ced3bd5952c186838f70afaee0aa2f4609727383dc3dc83a66266cd9952bc15ebd8d79bd63c6556317f64ce719d5dc3bc33ccface1ceaf86fd9b10767ccaaae61ab22fe1ba838ef2de16141c41d5919ec78c7abe2b22eeb18d490732a15ebbb1e1c357d7f39ceb0bb9de0bb39c5dd6f30e34d5f0b918639c3bced30e1cecaaae167182cf9af1ad5bc34d7716f61cf74ed43)
(br 164
(br 176
(k 8 13 0xcf9b7564695951a31f66a48ebda274474b51ca5d81ba16e9b9f64bb921a313b5acbd0a51c9264e518f1a91ca7f8acb3e62cd10e72765ab4abd834ce4a3a3ad931c933a09d1ca7587297aad9ca324ff16a375a51c9475a90b564c3759561c46c728759a962c2be55cc30619cadf86e9ceac8af8d3474374d4b0ea58758c394a07d30e758d31ee4cb4a5e8758eeb2a4e8ad0e32d40eb6d47d1776a43acdab4a674569ca0af98e32ce516a1d6698c93b42c4c484e8aa394295a537581)
(k 9 16 0x64c4756b1951af316c0aae3021feb59573943445e8d49ca3d5a50c087ab26b595718556dbd0e1b020db61c5ecd1196f0861d073026983acfb2f2302c3a360f504ecdd6a5a5326c38cf8658cf1a27f8e0868b429d86985d9a28eaf61a91a27f8c3a761babb846cb54756f06997a3822d4f11da1072ec639ba2c5815ac326d98f68cf30e7ab5e246bfb3e23a34a64d796f41ea6787a9bac586f4d103cabcb26de85ab6a7aaee0db1da37467b5e266c5b02ab86989d8d364c6a5a51771576f5811933021bade93a34a5bcc9868cc3604aba361936f43c447de16a4d29810dd7058756d8903e84cceb374acb4a3025645e8c90ac9d630cdd27464c7f89782c4b70ad8dd4bd3b5ac50d776a41bab5b02564ab9cace88e8abb161932d472ab267c6542f55909d32a7a91d724064d6b654e523ae4b3a0d08c96747a93a15b5ecaf96a2be5acce957395810c08619ca3925e4e08e50da1ea529812f5c569417a3ec2f5c10f52d476b0212217a344f523a2d5e162468441cbf868ad6246ab9ee1a32f4624db1c63451b13b19d56457d1d11d55c346af9ea6983e8f292212f5ad95157564e57b4990bdab256cf68b5b1255c1de38c20e699ba3dd1d07197656c6789d9a61baab8b5993296146c3877aae68b7a17a37a28cd11bd324678dd5646d0658bb3d4c08c307a8839866e86eb021de3fc9d959157604f136c6f4ac8779ea76819f41d8913e20ebb9ea2bc1de7a986244714e0ab21928e9a64e8c09891c115728661ab21e634c7ba3a19f2be2d67b8ab8bb2966042258933cd30abaee5646795b38cf52d446c705570342bdad6dea7632667577097af67f8ce83fd6b71581394ad))
(br 172
(k 9 15 0xab95f2aeb09ce42cce96e2f655c8583756130a674e732c1ce85876af62f2ab8abb3a60865442d7955cb7b261ce17955c60a16bf8b788f9a61ce2bc69aae1a632abd9ee79833d1b2ae1d62e65bc38d7b076b4a5bceb27c1d63dd9d161394bdaee2f634ac0863da564ce72dc23634ab4b3a19ec9862c8fa36bd96119d2e633e64cdeaf25ed5734c4cc7bb4a34d570d35ec4cc76b021792fe7bade13237a569e2196674e519b1332f6738cdade609de1d62c2cf9a916f68c1ce62d57236d2abea3864cb72c20c139c694c999d2dd5703dcd10e730472b263665cc6958b0c1675571810e564cc69a5584ef4dc5842ee714b0a36304bf95757c33c584e72be1ce62c39d7919d34a3b4cf55c55c8da3e69873866cc11865dd570ed2ae2c2738ab986658304ab8af66c304e70c31ce698ceaee799dea5851cafa6652c6f55716723e6bcabaf60e516ada9a967c66c17955dc564c7159f39223e55cc78bb95764dbd1c51773c58d2b46a4bcb4a05eb5269837ec9b8266ccf95af68cf9c91cb19b5ec6fcbdb1e11f20ebdb3e19555ccf9bad283dc3c2d29caabb2633e372c9841d93725631a5326c6857cc799e3bc8fa96b082f455dc11c1375a514b09d55dc9072b263264e8d1b3e1c12f5a55a59d17b11d2663dc83b261da6947b8d29deab8d19932f658c64ccea662f2ab92e075b1e5cd0715f39cbf8d288eb2667c6959d55c67cceace5d8e08579bd1de3268e8779861da5e4cf55d4b30543)
(k 9 16 0x17f0c29f63bcbca5e2ce4ccbf8b38f56d4c29a36243cc8eb3a167382674d1b128d82d66743d4b51a25ba765e462587266ad84ec7a95a296c482e53b3055f16731633abc91d064d8b34a61dc12fe0d361d670ca93a0b1654e51892163958734ace8608e2b261af714ad33a695794ed570779c1274654e51b50e096a7a9bd23a5e4ca84e86e8bd1a2bd85ad813959d1c45dc67c7f9815ec5ec5ecb54742aebc97b4ec5fd6b30ee09851a237abc8e533a7787a93b302af95a05e8d13d59d6945ec2f2ab9a32d69d85a99d474c151c1a30c15e53b17958dbd0b50a917a2d5c50d318968c99830989634ad0bbb120b568cad0abb122be266ab95ac5b8203c96a6f5c15e414746c7bb4a2f24eb3a7a8276bc93a0998d318636cf52a413a2d4f51ca276d99bd15762dc1054af2b195a5c83924e8759caceb2aa181fec08c09d6af84eb2606058b61c5ccc59da302ca8bcad230ec99d6d28304699ce1de2be76a8e302c38a39870c10c132d5f0648d12bc304ed0e52b4ef3fc1d6af8af8e761c39d7b15f34d1d0cb0e723e4dac6a58312d48d9a3a58cc0a962dc604579de57d3719f17265430e5e4688da1a65a8a593a2e6a3a3aab85c86792f23e41c2e4e49ce5d8b398752c41d930c5a5e3dc839470c782f5a539d7b326bb85e98f2e4326b1b2a17a352ce864d9563d873ac3046e99d18762463c41d631ce55ccf98d2ec3967387caaea583042d4cf39c77b268ea860b95ec72435ebdbb61675ecc795f70cdb8e4b3e5d85dc8faf60bc97a07d32ce5182b497228ecab4a1ee59d8d0ad8a3a865c91d32ac982ee69b6e1ca33e395a551c694f760450c35ed8bba6242ee67cc7a86e49b714364cc0ac61ca374394bb995182d88729953442445282d4d3654609da1ca1a564c6959f2e48e9955e5574ed61))))
(br 142
(br 164
(k 9 15 0xac82647d8d15dc2ee68ab218a61c6e8699a2b0baa5ac34452d892d60a5b06b085dd4b6243ec3dd610c55656f75431c698c50b716b31c5acf73758115431c5dc62464ade5ecfb0dd0b09ba7db020cda7e859891960dd1aac486a9de7b8605af0bd1bac4976b590a063b0e2f66f4f705534cbd1a2bc85ad772fe1de2d6c3841cef30d810ef5bc2d661af614e30c2343cc71943224779a2b08c08aba862ae35e2b6c3b7a60473d6f3bc63c16679ad656d7b5e4cd17f0dab0ec4818ad8989605731af3121af18a3758119ab9aae19218e6e860ded37a63b261bac0b121816f41aa5993a69868883b02312718d52d44dcd79d306db5e5cc142429bac09761c630e7799ab582c6469a20f355ccd0e18ef1a666b02bc8839372ee13a0ef60c3bc18ac1a9ec9baa2d58717726e5d8c3883a8618a224ef3345fc34c7baee2e65d867877aee374cd55c0cb0f4c50468aa6e83bcc9214324e993a18a5a86e8ef33581585950d898a0a798a325611f61a63246a93211a1aa588c9034d4f3149914f2a5b116f674315897540993242c63127b9422c22c2a796214652cb79326a84c9f6ea8b58b5b620eb5841aa58871152d888d86591b34c99754c5154324d88da0659d616e61c2f6b0973132979ce2d628e8d9a6628af8759f63dc64cc39de19646c839a66484c8b19791616543dd7f25c3bc2fe7797b3dd6f0d898ea58b18a32ecd527585)
(br 172
(k 9 13 0x18a1f6c08d57540eb46cc516b0dcaf650993193264d5181296355611611c164ca59822a8c79811b434c7783bcc9704314710c0b8238ae49321ce60864d3329e5e45a4b998f5acbf9aa18152d612742f25e8c118a34450c4dca19f611211260a6613f5dcab8a5ae65bcd10c129619b5dd3f1333dcb7932ea8c9981604c285e8c2998a596929c52cab9863ec2aebb9a22ae2f4c0af25bd9b4fc9bb7e52c1834fcabb7ea187d877adee68ab97726e4fcb794368c1ce5b8c1344950d318246864c9fa865e88d98a19f264c98b9977284b796935533754551571674fca589b9861a2286a594e10b1e69f8448605376f4ef1a650d6b09f9a627e1814fd573bc4fd0b286998de82bcef28650af266b3a1d92f45fcb58738bf94b63dcd30a6084fc4499a132688858b3a8660841d432f59d0c109b9822f5d533a605610a709a63932122348d109930457c489432f4304264af1e4134c78f527464cb790b066b5ea197b2961ceaf9426a8ec86e9813aab08a593f59c6991b0a14fc224af33432c99063ce750cbd10b08b50cdd6743ac3ad9d17b3dc2f69f9612fe17b2cec797f0c7af6d48b3b3aa19ce6091a2962be2dc60a6e2365ac3ccb59823453f0c107d982c995f15f1de788d493f52d431c58d)
(br 180
(k 9 16 0x3346e8ef14f1722d48d87799a1de335d95e4850bd8bdacea384ed6b077a8e4ed9325ebc862d9125e1e23bcb58c7a36bca9e1b938ad992f12aab9aa13a33451ca798a0eb1de3345aa8e1873154f6cc0ef314bca8e0b7196d9a9e69869a16b08ab84ed912c2a7b1214b13b28eca861b0e097354548c517a3053307a53f28eca987077aae3144fd890c546c60a661e84bd4b3edd50c11730f35ad0b1ba3bc6d8c74cd81644ef266624bd863b0eada7e16232438c778d55ed472a61824cc3ec608d55ed4b2143746a8c51811522b579054b7e2b4e48798e4b16ca85e8d55e5570bd27628ebc8779864cd5b0839a642d531331f64bd4b6f43169f87793b56cbc9530d9861cb15e4ef51c0c5ad627eca9793bd571a31796cc2b4bc9a61aabda8e54ca712f30c1deb5877865a8e1de6d8d317f3cd5716b16e6cc7f98f56ca9a660ff4cd4b3359d07ba761894bc3dc3bd6b25e6a869a363826083127ba76b0a9e23626668cb5abe12f57cc48a79aa29e60b826753f16131215225eafb82152ce85854f34d4b63432625e4e8b79d55841226ab12a78754d513a1aa275c51b316b2f6deb3aa38624ca8c4a76e483058918a705ad0dc8a7b2ab08cab3aea8e08da634450a5836d3f274ad14b2d627e999aa2d61deada760af16e2b44e8b93542b4f107b93b274c953c61077864cd553d3b13b57c1d66f4b11723c5475e585)
(k 9 17 0xeb3ecab8ab9a260450ce28a196f63c50d773121d63bd4761c3ec304ab9a22f54334c638f75dcc198961c312c3b021e8d99891d60c53ad8715734d4b754192a38374eb0c961c61cc150c35419ea1982bd86d97955c0c13ed7b286a590a2f610750c75b0e0718eb50ca9b0ebb94b0b797b30e64d6b22c5ac3a88d1126182f661c8b18729cb15e43fc2345dc893bcd13341ce1eeb7a9e61cc08738db1aa37439cc51a642c53cef55c55c64cd30dd07398ac0b0e3022e634ccd18164c5cd6f08961cef51c63c73834ce764c668a7875a5e2e633cc7a0eb1867987326cf85d85ab261076fccd2f2ab87788398f0eb61cd795e2e62d5b90629d63359d0eb4ec236d7aaeb7a86ca8c08a995718252cc3824577112654bc8488ca912618a394b344cd6743681cea3b02326a196ada8a58a5987187296a7865857a964eb1e0af52c9b99330ece8c98eaa8e0d52741aa32dd5314724c152ce70f70e75ecb1a760aa30e3ecca8738aa628738c90eb1923bd472758161432617b38cb18d32bc3bc624699ee9d89d99635e624c99cea78608ceb0e0c71fe30e75b121963126a9ce4d8758609ce6055f14f34d4b16705daf635eb1853cc164c53cd312f31e759ce0c12ce7399d33c34cef09725e3bc3bc739d6c3819a778dd1d6c3861d8f2f42dc32a538c33746a8d11a636c334689deb98bd96339d0750d8d))))
(br 194
(br 118
(k 8 16 0x14f1a52f6608609861a63142dc14b32c75982a391a1422b42e6c99824f99d2ee29647cc346c2b469869b3a1de5ec4f8c3304f314b16329edc8ca8d2ab2a385299e32d4b2c6679cac9b4a528d353cca8a5ab20c72cea5857d4b5bcc39868f83fda514732d9d0e30afacea58314ff19216e7591f4fc1ca7fa8e2961caa3996c08394f68a593f31e51cbbb4a4882f660b4a3e213f695b92d55909109f96e1225a98ac087593a7385657b0bb2de64cd285d891604e502dc91192c09a61e61b634c6496e15917f39da514a60a7e0c139c32cd19915ed634ed61052c2b53f34cf30e309f9a631cad1a56751b3d43ac5dc529ca3025a8788d318e58439cb50c311f2c2529ca2c66f58932c1924e8b515b2f6de8348af97b60433cf514a9f8302569860ff2b4778e4ac2529ca978c486d03c56b2b4ad9896f43d4ac96a79a920c317f3265acc12c233e182d2b3aac8ceb02182326d286951f584c494a3d571)
(br 134
(k 8 12 0x172316799821829789f873a9e6a9890a52bc73b4a31e57ce52954b32a638f71c618aa58c9604304eb1fe728f30af604314609d647c09132a5b98a16e6a9ce9f8758ca94f1fe36cc52bea38699a52f6489aa3ac39d630ca922324f70b70b724442d9505b986529ca14a36c294f717b394c14ed610bc8172c996a276172c9a9ebf82768596a5d82bd7f52cd503dc3dcbb4ecd50ad6056b19538a72442caf9920d9b2ac09c931432d4b17b296724d50c51921a65a8c09cadcac2ac8654c0839cb532ac7a9e32a7585cb2ab49cea79731672b65bc56d874ec5ac53d772cec0af2073b1ea797b169625631a52f6a58588e28b1314604910c51a5394a5072a9ecaac20b916a698bb85394f42c18e8596a2642d29f9932dce505ccbb96739cd33142d439ce51730b56e4d51b95dcad85dce57257b56539)
(br 86
(k 9 16 0x47c56451d792727a861cef3127f86993f1593dcc3a763025a434c9b9332f23fc4e4c098664c4cc61ad2ac8584b49a6564564d54ec5e432c326389aa266e08c556456caca727a93a2c21394cc4ed930ef52cb49795641043486d8b096b32d3b0b0a76488246639de7f8ac8779592f69d88d9611775654915952cc3604e50d184fd6b3d463c57cf54cc2bc63c8fa96bcab22b2c08305594ec26e5dc6e53f266ac8658f553c8d8cb20e27e2fea79aaac94b0a5ba23a2ac872b02b0b6629e0e356472a7e1e29ca163ca7442d65e5fd6e4565615ec1a15ad590ac861b02728c09a6b09b157c8d0b4a96272a795206ccb59812e43362d6c79a67aa9e31e57d4b5a5c16340cb2e5610fb0cb2c65cad215b060b1ab097209d2e47284896ab4a7613b062ac26d93a2c25a84ec30c712962f2a3ac253ce52e213b394265a110b14f3bd8f4e5810c08c09c65aa9218956c3546c4c5312a48838b1a72699710d51c1272bcad22921c6b4846d693124e4d32d408d9a6a7ad257d8d3d5ad0c0a5e0f529eb58a7b1e9f859d8f52c5e41c52d4f56041c65aa9ea38548bb0f3604a3a762fe2d61aac98fcb3a326e0af22fe29e23ea5a3611f33a6053f1814dc3266aa76b58c23462162ce699e618f326dc8a146c1b34edb9302b596aac89d8788f553d890af35e057b3a73452d1f2f2ac9816cc7a9890c0ad6a7ae21ad1de2d6bca9e3823821de1dee0b1ebcab618f5e45e53b1eac4832c3953b302674615653917b05aaeead8acaf236246cbfac60d33c4729c939a604724c096a5e41a45ecd99ead883d5b13156b16b0f51e2bd94b10758d89525bd)
(br 78
(k 9 15 0x1de5ecaf816b4ed61304728d54fc5ecb0a7211b7041aae09a14e41ce6084ec63c5b9ce32c6d972e88e50e56043bcd55854f0991a61324683bc8d08f39a3c8bf9ce3bc7b91a724990c9ba26a4a114b1c4d50d997b2be7a91f3c42ce65863c59d392fea78bd95f4cce705ed392fea78afad69d86196b47cc10d538a6a46a4c994b3057904c979354e55642f218acaad21b6ad8b58e552451cca8bba921226054b0c396f654325771472ee32581584eb0deaf2072ad618a304fb4fd611610c11aabca8e1925ac728c997b354c38c3ab61ee394c3adea4a761008de9c9655475a4a59ea10719646d81091a7eb4873b7a2ce27e51c2bd674cc18ae0aee26652da30634d53365dd3f5ac52d7917723e619a62e65a41cab58b59aa4585acd5182272629320f352d7916b2721ce608e54cc2721cac0a6e30252d7730cef13927630c59c9fa6685ab2ce8c79bd072a726758114f312ca839cc12e43121a69c96a29e6a9953d44ec276c08c7862a762c6a59727d8c30eb0c551c1b14fdb3147604c4a76ca834cb918a65451cee98b0cb1b634c7398ac085c94b315b32be392ee8af90b604c4b1e1ca314604410d28fa9eb081aa9787ab3a4e56907fa724ec1a69c9eaad834de3169714d883dcd54bc608b1b12a79610ad8a79a630253c9d8adad252cef4e431ed8ac25caf2147654b08b93023127aae20f52d40c3abe7ab6220e5fd63354354c909917f3541327aa366281aab19ea5bc58dbd6240eb1b63bc91192c08488d572561525ad)
(k 8 14 0x9d9b13044ecd5584336b5831e5adb93549cad25c42ce2dcc78cb0b731e73860a3ee889f8e8b1ed89815854f0c78e894a1b339cb90e56056107ac0231edcad2a583ac738e6a721795ace53045dcb397b4e48d99353c64d3319b1b97356b0b3a7264cbf96b26464cb5af26a8d286085c85cb6634a23edb982a7ba2b0ab22d21d6ad9491ea34c0c33bccf059cc3564e714b2d2196b09d62b2272584b59a69d98228e524a908dad234c584608822464e4910d352441c8d923272ac87f85c4eb1e41e55912239a7a81cee8ab2147107564e72444fcf5265a509c9492d2ca9b16f4c516b09fb2ab09690b5a7e3dc634b498634a6346353308daf2a59692bd590ac8b715e2d65d9714fc4ccb4a8e0c25654b3d4d50ada72139654e8ac22441de6187b8ac89fac29d932059564b48bdac2489aa2f25842f27790b564c13959d)))))
(br 198
(br 172
(br 70
(k 9 14 0x4ccb382546eabe26edc868b4a29e6aad614b29c7dafe18b3747a8d7b2a3ec355a54e4608fb2f660a666fd7b2ee689956bc0e74fc3058f5ecbbb4a2664fc304d157c0c163d4f27ebd9ce1cebf97752c3d4355954e5430d78af93b73cf190b62d6f4e46dc694d19ee366694f7272276609de41cafb160c11aa7795f4dd6b09190b5ac3bcd9a9e29eaf89c9f6bf88d8838609ee4cd6b0f758c63c57cc7b46b8a86e68264695437643bc728a194b63c3269b8f74ec15f69464db950ce73045fcbb85ad3b48c1ee9db262ee8d89ba0e0e764c5ed070f548c53c9183c54f6e452dbd5dc182cd9eea19aabc85ac838e74fcbc88d907272bb96709984ca7ed29392dc2de9f8c7883a7e4cc304694d54dd6b1774e46cd7f3bc354344cd2664e49da162662bc66c345af0d135e33d773dc5e4ef0d799f3d4738b595e266bba0e2968f8c58668af5ac67c57ace34a60da916b1a94cd774fc3ec5e5a92d6bf8d78bba961ce5dd3f1af1af33507065ad6d28b88fb2f275b1ea1b3a1ca195395af03555f39a27e394ad6dcd294e19559c59d8137457c394718eb17adb86eb025b8d789f9436dc7789f9432ce5bb3a1d62bec789d9793bc57cd9b021de1de57b3a9b82bcce9de19675a0e1956dc3aa6ed9336e17b52c52d5f6a4654dbb5ef282fe9fa964e5cd0e51827345ed7969460cbcb3a33a12e52cd139a694695953742e58139d61)
(br 56
(k 9 13 0x34c1eea195e1d639a16f1a59d30c47c18626a762542969989d932254af0618d32ac30caf16731c5b9ea6a93a0af244529a217b1de608db0c99a2698973bca5a163cc7b9b67798238c6995e14b3441de609b634c719861de0af52cd30af31c7b8c98d34ecd50c30ef0f750d9d14226ec08a196b47c59c9ba76788698a1ad619d354674c74cc5fc3dd43734f52b44dcb0859cbf9614fc33d392f252d7b11f17b2d618b5ada51f69f878a662eea58c59674e4d307dac227e739070db5ac788999a34e45e439cfb5fd5f07a9a647c838618618a595e609ce2c64fc4fdb72ee272839d62660734fcbbb4a2663ed933dc5fc34d7723e1ee6785dd1f2be8385796316357cbf9ce78a865e84b8b3a765bc9b94b15f4e41674ec9b9431cc186e6a72b584dcb70bd3dc4e4c70ad34c16e2be9b8bf9cee6850cf726e15e63850caf39c59c9b986229827d86990b2be1a957d6716727e2ee63d070c315f2ce609cea1a660ad14a7b85298e089154d309dac22c25bd9d15f59c4fcb391f50cc1344dd)
(k 9 16 0x688bd10d64c3454b1ea71423650cbd7342fe1e631666ad619aa1b9a13a1e6b79930bd52c50c8399abc88f8bd0f31436a4e72545ac1860e4a10bfa962f6c992a14244bb26e98227619a9f827e2ee9bb9e669de2ee0cd4dd6b2a64ec3bd4b6cc3926e8bd09f97a3759319b0815a4cd0bf9ce17abba96a1b3a13a13a7a868d432fe286b89791d92650d091182275a91430a195f28460ad61432857105399a182a5afe07a93a77adee684cc9fb6650d6b1335dc266e7ade1333bca1af2508d105ea864c87909d0ef5bc91674d505eb3a33a3546117f17a4c866b2a19a0c32f44e8cd1ba3043d45e92a675e96a40c119a778b773c68d5f15f286bf8304b70ef1ba878afa6e1aa2fea19eeb5b9a9c826830d9d13b3acc105fd4f304e704c9965c8a58e48990c13ec3dcd16bc13f57db31070d11f6d78dbacebd8dba86cd852d430e7102afb5213b3ac698e313f1a650ce77342659d2f413a3445c845902e682dcd1224cd0f709f932294e513a15e244d50799a2204cd17a8683043459d2240b33053b33a4e83494a33a5e8e6b026eac226e23eda8a1846ca14cc1144dc69304344896741a44898133a2046748958411f1424888f8a11a46086a13f1844d1726a87391b20e4e4b586590714f46c264bd8953542d6e6a724d8718bc8bdac2738cea72122284d519d2f2bb96e07dac2bd83ed6157c19e7b9615ac1ceb09392d6a78a596b20ebc8a790714f5ac9caee6981c69f91f2dc30460caf19b34c4cca5abe29e2f675b1e47c5ec53d711f69f9ce0cf0993545c425d7b39d4f18319d5acbda7e7b8b59692e218f39d7b2f28380c24a8a1354bc8a79792646a59d5dd432f441c39aa196b1712de286b5937674734b5a9e6080d362cce94f1e49518239a50cca9426a821eb59429c86742298231e5e8c794a60561375a5)))
(br 156
(k 9 15 0x10a549ba1521aa3cb82286ce8234f52e4216a994318f0b9704daa9ede84eca9079705e50bd172674858d792f57d810f50c4aa650c3167aabe6e839c7fa665ac3d4afb0e5e857cf5186244d50a19d630e9d84e8bd0d361cf52e40916f42b4f5354548c08f5374354869720d260431cb9167286c890d2f41ea69b1ea78c21aa14f28666b6aca8c593b2ee16907799a67ad657c1d666aee2d2302af9ce23634cb5864cd31890d35acf733c2dcb5aee25e2f4cd9892ee7585acdb1d6529ea18233632ac98b4ad67b860ace182c39774ec5ec35e6f4c12ee999932360f534cc49ee1a61a6af9d6c7a9e0b397734c5dd432f6c78152b39eac48c798717739c34d8157d4b19509b4ec33cf50c7aee4eca788393b0f559c63c5addf246bb8c117761c5dc758cf0e73054f704d30d307aa0e6784c8eb29e4ecf70db0eb63ce750c39cbb98727685878841cdb19e7a86088db5e18e5dc2f50734ceb1811ea1ea5dc609a661ce757d535e460c1861ba7db02af87db1e15f2d2e2a7e64dbf0dd7d4cdad617ad2b0228660583073a8646c36d871d11792f661cd2b52604d31933dc29c7799ac7a9e18f3543ac3bd812e666b2a19a302bd866abe31e31e39d5f16e5e8ce8c10bd0bd4358f694ff014e778ff14f43cc16dc1de539674fc0c9a9e34a9f94edb8af96e698af97b13a1825d8a795e4fc6986ab2a7385c8dd16f0d55acc10b70b716b3365ea9ed2866d4f31e0d56956b34c1724e8d53bcf74ed61)
(br 176
(br 167
(k 9 18 0x624c18a58d9b26d49a5060d932dd950afb4a1937348d2e434caf85e8d2ad62f6c195f2dc57c3fc17a7596ed788595f312b4a5ec08c08daace2960e757cc4b0247875a86658658578cb73439c3bccd1aa4e86995f1d150c6dc73a6e6bca18e75ec50cb70e73666990b0c1236afbca5e86057b2be0cb334caa866e86e8739a23343ac859820409a63dc4cbd2132e897a8682f4e51961c66687295e18738cd307db0e7785b9873ac2dcca8a530236e669673743ac2bc5c860922a59810af374e723452c52d3f1b76bc2f417aa595e36e759220cf3ac61cdb9b637425cf7294294304eb1af3ca744e69eec98698eb1bac0b123ca32623621634cc116e7d839db530ea18a18b892e605cd2f465450ca53026e861d433344fcc38eb12f1aa7b83dc6997a73a1ad2b1e0c1354304d309f9ca3ac2dc5a5433dc2dc7b9a65e8688729822466aa1a17b0b75bda932a604dd0e51ba1cab78eb1a6366c98718ef0a19de698eb1822d6654d996edb91a0dd3ac5bc5bdb73043ac609ce0a76dcd30c09a62bd670c7b365bc3edaf2d22deca8244bd604f76243bcbd8714a732a0b750c8d6dc4fc7face66836c7398218204b996a18b73dc3dc619b634c4fcc09ce5e83123ecb7982d48a53026e839c7b97a304b905ba7e2f4918d49823745c9aa35a654cd6953b1870c984d8a5305890698b73045c9aa7b8f91cd32a1022644887bb9a5e8e8995434304244d5326d287c8bdb4a34ab4a5e2be60cc7b0e19531eb38ad0c79a6c38679fe18f6dc6096e469ca34a312694912961fec98a584fcbd2d2d2860b265c98139d1f)
(k 8 15 0xca95f1ce32a6745bd7361c1ba83b1ea198115f0e70e5162b98cd654c0a7e30e352754e71b35cc4bd8152c2e23443dc83ad69f937073a7ec4830d8954c1869786188fae2d983ece730e41d8f0d9986c488fad6a1ac630e30e36c728e726c35239cc157c39423466982316c385ccc119ad49813bc19a688e71a95ac2dc4355f63c62c5ecb5b52ce8bd8bd16b57c66b020ef3359507d97a2c6688a50469a239a1ce3dcd12f5a9302655894fcff18921e42c1ce75abe3dc21ad285bb6664c739b71a631277ae61ceaf96f0f70e71e6df8af96ebd8df99b32ab39a21ce3dc1a55ccf72fe5bc4b86d9ce59cc13ec1c65385bb1214e698608b73bc38c5d8cd59c3544bc6d8b10b9354d996e16ebd8569de34a3125d98134cf75ad3f0fb1e63ac36d1f1b71a92d6352745891726556f06a4db5bcb5b3e16b5a51f0cb1aa374d7a5e7b84bd7b05b9cab788f9a60d55bc5a52f3dcef1b73265ece750d3b))
(k 9 14 0x7a9811816443ac39c30d2f0d55dc35a47cd0972af86d4c36243356b58c30e5e46bd630e74cc68abe7aa86176334ef1f62ee698608cd3acc3a866041de39d433d436636cd0a865acc4ac69d88390b27619a25ec08f520eaf89d8d9ae6c485dc3446756b30e1ee67b3e7a85e4f56541ea0d56ccb93dc6d86d9ce9d8979231b675a86a9862458d433463462ee7fb3a6889796312f0c13ccff3ec39d330334f33bc48d4317f23671497abebca9623e1e537ae09793044ecc787b8f562c34d7921a0cd0ad2e470cf57041eaafaf21eec7885a1abf9aa16721a6ab123423bc3dcaf91a2f257ca91631de5b8de8e2b021c666b820c73bc7bb6642c1aa728f7182d28de9811b53c46e9956252f06d9532ee5acd30c9b125b8c48f56cc2f46a8c1312d28568b3858b121b656b0230265869a3e3d55f46c6d464c3125b922304e706d8ad2451f1e54ec804e28910d16246dd95179305bd06a97a2740974ecf72b432c9d8e736a6085b91f434b90ef16e1b68f99a0ef0cb1a67b87b9b65685bcf733c7389d95f2ee1eeb596e0f11a61b75acca9ee39d79022cf76cc558e70f716ec3b826a861c24cf716e458d1624f550d4f))))
(k 9 19 0x1b56254328e312a782e434abca9e6aaae14358cc4bda18f0c795e64d4f19a6a9577643fc5bc62839cb761ceb18918769447ccd0b764cb7a9e0e353d572a610b16ee78f705b9933dc64ce517934d57157216b1a760bb276738d51d60bb39c75aee244b78a514f2bc2ece72e6bb9872de7f87299a19a314c39d6d296e2763343acf313b1d65b9a611f33458caf0cd5bc694b7a7685815e688d518a265a5176276b789d96f0a518a5bcff0b13add56253f055cf35dc1a6bba3e2de58c739860f34bc1cebbac62de7b9930f72deaba761ee1773dda50a564c47c7b87d95eb78578bbb4a698858e33354f02bcb71ce28e658b137433c739ca19e0bb4fce730e6286799a75a86b081ba3346286985a9fe3ac6696e9f84fd3b42c42d5305a8c50cd24461cb11925ba9eb0827561625810d50a3b4a0f755c334b7ac60c519ad2b0ea1ac2b882bc48c9f932ab85a8993cc64c4ca8636e16e27e62b0216ec9835e5b96f4fd0b16350d610bf94359c64d6b1af1af5fc5aca1a7e5cc9bac62e65e4e48bcb7a19ab8aae3921932f2deb7211a1e4234e512233450bda5cd7b0f313b42d6f029ebd99339d432e65acabad26aab20e750c55c2bcabb6a18a2dc2e4d539d4f2e628619aabb2231242c4ed571572766a88597b33428c5b8c998139c5a58f2761ee42c33c769a619a71aaea7af229e1ca6a8ab94f1022244c85dcd33b426416e9d9226ab4a0659ee33ca50911326a8a796aa1815e85aee1e6ab88595761ccd13f1a62bc668739d61d631e4ed3f0af53da518161cc558455c5a46a8e710f5cc6a59b5ec55cbf8394cf1a6a78678c50e51e65c85c85c9ca2bc5a9aa1e666a7e858738c198f1b72bc5ba7e2f65cd570cf1aa2d266cb93dd4356539)))))))))))
(vacT 144))
(vacT 278)))

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1.H3 := by
  intro c hl hr h0 he hne hav
  rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact useT (by decide) closedA (by simp [e1, e2]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) closedB (by simp [e1, e2]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
