import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for Green14.W_3_17.R3.H2.R1.H1.R1.H2.R2.H3.R1.H2.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1_H2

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
theorem closedS : ClosedP 6 [(133, false), (129, true), (132, true)] (rootF 6) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(pb 4
(pb 5
(vacF 133)
(up (br 79
(br 74
(br 67
(k 6 33 0x1764d99712e18c204cd1352344d47f1e22b6bb9410db51c36ca10e64ec8d84c9861a426a648e207b3348915f5643a85e98229a39cb10cd2cc4886d8cd29c57c850cd1e2564ab1932be4e8334ed29439cad0f519ab58af)
(br 86
(k 4 10 0xd513623c2ccaf1863126695f18e3dc8f8c1)
(br 90
(k 5 12 0x124ed1362dc2f499a6a17b2669a9ce1aec28c6a7218a39c9d10a4ec5d8ab)
(br 87
(k 7 39 0x4dcaa8b70c61dc179aa3d46b8ae9223b41ee9ba9a1ae5e839c9b04d0d53047891aa385b8f55ac11a608bd0be3b493035cf72b2ae8790f72ec990d710c2cc359060f2c2866b222622cd651121ae5c84da821a45d47b9591ea3b47987f2c25aca09911b435cb117b20456c970bb2ac5551b142162628788f32b2504c70f51323b4c30d71ce2f4638830c62c4408c31563b47a947172194a093a1da3cc609411e2564a50f34e451d1f)
(br 70
(k 9 43 0x9a89aa761aa0be668c50d2aa8990ed1e42fd5913b10c2ecc31ea46c3354d0832ba534218d751c3d4738bb2dc5647f0d72767b88d9353aa4c431569312c882c26aa7629a35d5b59417e6a8730a39ae628ba29a28e5849d9372b2ae85f1c43d42dcd72c21dcc885d0fa23c508532b25a48d8f1262264228a30861aa73855ccd3b44d4690b491b4ed656343549a8cd2ca5c85ba3e0a36242e4c118aa98608bb19411e7385f99a338ab95b0d5314970399ea35c354b90cd3b44b8c523eaf8c1354648f108e1764995f18a1da2c8628d5144318550ed19c3254726246c2187d0f12f466d9107320c3b89903799a3c85f11b2dc3cc3589a16e224248251d4354b90611742fce723e1a4225590b90ce24c769ea54c9b099ab62f6594ca99135e724b098b32619ca986908a5655515b1fc3c44312e5dc694c514247caf8608ed1ee19c8f95f26ab58b58ba19f304bb9d92be47cb485d16e6bc7165c51aaa584c88551e262c2886308e59461d3b10635c55d971875ac47827a661c43c9531ea1aa9a86a8d70de61d830f15643354d2621dc3389706b9827388d8fe26235cb90971462e86093219a348669422628f8da2aa3043c88f326284518810d245cd19530fa1747a9a92ca4d4ac8cb8e22e45b897294146669592ac3d5390e729c28d41)
(br 115
(k 6 23 0x4d8bb2662e4b489ab0e4c4608609ae1daea8990ea1a4408c3b961aa499472c20be35c5f9531b626cb71af5042764d49d1763c4ba93110265c5186912e264b2b12266534b10bd29c4d4a1)
(br 96
(k 6 34 0x334158c70aa64c4996b2ee3dc2dc832be51c35cf12620c73542d0f12148f8ad95f54c1ad3715b23c5188f93b2cc334bb0d52441b45b95f122d489a97a0d72f4991861b6508ae9721b69c8b11552948d8a7)
(k 9 42 0x2ec639ad1e2314575590d55546b8aa9421123c4284911dc4ccab8d71422258d15517431c788a60bb4d46502ed5d354aa8c519aaf85d95f1e24dc990cd1a42ac628d71e2a984889a0c5334649c12622a6af86a97636ca50cd5942151b0c547c9c8ad8cd2e457c5591b2ba2e4b29b72d66ace78693de3ccb493918a5dccaac21552be6698d30e2be7a8f7092264c09591724cc6b96530a4d5911371ee3c4988db3025948f95b31a5848d8c90cd624c18b92bec584d8ab1661e2629390a61c44c85d382215470d70f2334a3334648493226b47895d4dc339813aa6a44f28e6ec6287311e134428aa96646c9986dac22043d8991461bcc48a130a2ac988693429d8638d71da2e4c59262aa2624d4ed3125846244cd3563461d5f18a1e2a398327619a348624d52cc498a31612a6d08aa93131a8f8aab0a1da42899272cb86484d4c7132788638b93b4bd1771ae4ec9b86b97a2e4630279da4d46183318a244349ab09b14c4dc62abe23c14d3b17a15f186668ca62435ca10bb2649c91f1021926d88f97224c2ed1b1465f861d692364cc1c45197e26e628789422cca38b925c47c639891321745587b17a4e48d8550b61fc0e66a97217e4b836ccd4ecb58a10bf2944786b94624c358b320c1767687514a654b28f32ee61c9b8891352145f87332213c9c93312665c599590c218c5e8f129c2e45da821920fe3c8f10ba1e24b8a30c9644638630ee1a49a8c51e61ee3c49da661eaa0879b0a24cc393917212e5e83f97628e4c86d94a10a9b86694e284b70bf1ae56cab85b8c61aeaf91f0d751c3c49b98a1ee2dcc327254c5e86514e5043c4f515d2e49d0db0f156c8f9413121d4cb8a693a26a5583a8e6214528b327229c5c9470da314b1))))))))
(br 175
(br 181
(k 6 36 0x2aa1e4b11822d44ecbf18d3b4429f70d53daba86fdaf33264d8113b63c35dd10ed2b44ec83396334bd98730631c50aae75cc495b23e684d897934a2ecbf96930a2e48d961)
(br 194
(k 6 26 0x2d23dcd08b732647ce99712c22d4aa9af23673c6b8832da33cb297730e2a4529891722ba568ae87b39261d3b)
(br 61
(k 7 36 0x1ae12c6389caa60be3b85bb3e19446c7b99274c46d6911b3343d5612aa1142b66b96a16a2ae588f121c56458932196308314db5c43d49a9021b64785889c96a334308456242d4789422aa1b69cb1a16a5c8314d77bc2746287b99a32ca915b1aabb86d8b496e428788c71ee4986a8b918a7bcbb8ad9525287b9762ac5687b8c54dc9d88b)
(br 101
(k 6 27 0x1b12725f4ac982ad91f09246cbc97a0fe55d750c223e5d8c70c526c3b4b91352fc1726d94a1ea3c8ab9aa18e4085f95a14d4e4a92ca1b6648aa8ed58418a9c9621da5087896e334b4971)
(br 178
(k 6 18 0x5a9ea5f89a9621ae438c91562e43dcdb3122f6668aa96e2f2b48aa98d2ec3c29d9892aa585910f131c36c9ab021aea695d)
(br 93
(k 7 30 0x11b27268cd089c97b56c4eccd35226ef789cb22272c18ad90a236c088d97a1dab8848b0e0c519e9cada11b67cc70c75843186696e21c234bd8ed26c334810db2a4588bd8ed1614ed690cf2363dca507d2765c89d91b5dc382555392d43c51f)
(br 187
(k 5 16 0x55c4989daf635c39aae2acf715531c589612da56c8d9592725f4cb91f)
(br 91
(k 5 18 0xf55ecf7172644b8858a6a24cc693b12e2fc508a51521eaaa8c715a18e9b8b5)
(br 90
(k 6 20 0xaa8528c73b4aba72264be91f2e23145493b2d25f87695618e4e5610f72aa508ad8cd21c3b58330e1aa5885f8b498b26cd70ed25c4ec9d)
(br 82
(k 7 33 0x8d93967c628632a619cc68adb526048f8aa8632a436c7b98e24c3d431a761524d466b4a2727acc48f512278ce99cd2b21aa4e9532f2c888f8fe1f43048b90626e3d49a90e2725885493521433462b4619a2c4810639b6355971391376041787d10a47c3f95332226a62b1618d2361547b95736c9715b1dab88788178a13dc8f99223e4e4ad13926a3b5870892e44d4bd)
(br 78
(k 7 43 0x1ee2f45ed5723621445c831ab64446d8f2fa68cf486510e10c239832c247c3d5392b65f9470aa64cff81f2a661c3a8770b60c09da7a97231455c8d939346164be81f0aa2142995b30e51cc99530ee1f46088715212ccc91f0b62fa6292e18a3f85c86a9ee4ec239921063b4630d5152334248813061f43f8c5192cb8234bf1ea5849311b19a568568cd26a314f10c318a2364198e1b6204b109cb263dcea8751aa574d7)
(k 9 36 0xd711620c3349db465c43357532636c3898b26a54c9c855aaa1b64b9610f115579ca99390873a2cf9822763143f8d7272554e59cf3a26bc9a9ab6941eab69390974ed8d03193615b304a112e3143c9920a6276628609b626a508c5aa63245555b0cd78c4987912ec785e8ad935236674c15e411a769a50a13dcc58931ea2b6ba860b025843b9b10b225ca99790fec486786687891e509020c594235cc109b156668c51e224d830304a15547b9a13520d2559611615a4d18aaa3e5e4575810bd1fc2ac7929a2b6c195327218d7b0c13d21cccc9f310e204508f74dc3149b95b10e5682f4c115a284b091f18a46cc706299a2e24d95b2364e44788715a26a6389331a64c4d48b1824dc9d9621da0fa5343c9910f72c4db0ab08e7891726e1bc3b8930be2f4568972146b43dd3532e6ac9b84d8ed15920ccd15730cd28970f731c3248115b5c45346ab1212e568b4ac21363d460a762c44391b2fc0c726c789aa46c31d551ae2c24dcbd059314555530cf2b42b487155644588f52642f42f4f726e584628ab236214479170ee63c2e87b96226a60855d4d0f75ec2395b0567f48b91b0965f87b98e26a4dd5d0bd21c6a451ca13b44092218e1f45f8bd0611863a8f11ae2c43026199a30433cd595377c2c42a9222fed28cf92e33e54cc51575c451d610f12342fc5888b2fa16c1545d18246c7bb1605b3d476ca3aaecb86d957312665029d134a6b45597b19ed18678ee11a3d45e90a27225cc087d0fe2c4f29e132e2acd28c7142c68a697b23664867a7624c9b8ad2a43dc3c4c10c13144d4ed0f226a588ad926754568d519254c8d93b2d2334b89613a6c38ae8f52ea694c386a99e1fccf8232b67549c9e917a182b89371860479da7a952244c59531391829a826c9b9da628768baaba4dc418872842a4ad0c12644dc9a96918a6389a8d52c43b49312e35cb9))))))))))))
(br 70
(br 59
(k 7 43 0xc48beb68ab32274cea98335e214d09a335261c7a8b91322945653723e114409712725f435c35d352d426c5d05f46ca08c993b2ec7055b0d73143145aa662365b854c7939c26aac8c525c17624aee0d73d4870d74c4769611522b4508a7)
(br 82
(k 7 55 0x1acf70c55dcda9e10ae16cd181d3ea6443c8830c926c298adb067545988f32a3c42288535261ca98668de51cc99311465c434856cd5564be84d26e1710da23cbb845554e09da26a1e4388f50ba5c4891022b68f86295e29a3f8970ed2844d4bb0f319e3e8ab8912ca4586a97226a9c88728219a5486794e2365b8ad)
(br 84
(k 7 36 0x632aea697e30cd69612fe46c9c88db2617e449370ce1f43f8bd28e11e538e72762725083b47b99a60846c7699a39d830f52e455c738a726e458448650fe08c2394d0ae29c750c117a4285f8e72b43b49305f99a8f8679221924b8ab15e2dc5d941)
(br 75
(k 7 42 0x78a365a8610de1945e9a509a1d43e87f28e26646d590d21924e85aa3e224b4853282154608f72ba634a987915d28e3b4a086309a5845e94d0fe634ca89ab524ccd535a214118af0bf22c9d87ba6e4c4c98e716e2b65d85795a2b65c8ab)
(br 86
(k 5 11 0xe7182ab98d3b4a0ab62ac1a4e715ec888b0a33148d85a8ea29cc189b)
(br 91
(k 6 32 0x70c9daaa4dc738f513226ea68ae93a1eedf86ab224e4408f30fe4c4628d713b46c5fd531421ae1727bad628e39cb50d7594538a3a8247c47ca385f9ce428a98f55c439cb5afa17e2fe7b96b1ea4587b8e72ec3d4a3)
(br 80
(k 7 30 0x33c5d9da4cc35d3506099acb8e714e26a4589a8bb31e2ccf693709a2a89ab521ce3f8911354e417e9aa9a6b49baaa33c3355323e182a39a30ed60cd49911324e44188114e4ec738550fe2cca6b122d23d4b90bf1ee4284dced27657830ced46c17e9a95921c3041e267861aa67695618a3a941)
(br 83
(k 5 21 0x334bf0ed23c2a84091624c19899172244419411661f43a93b09d19aac8bb0fe3cc998f7)
(br 92
(k 6 27 0x6aaba5ec9a9e69d8f532265c5a97d2ca35c55cb4ada21c4e89d8bb39c8f87ba722723a8911561ae3dd470f51da35cb09321ee3f8618d513a45833ccd2c256cd889354c3b4c50ed46c3dc7d)
(br 85
(k 7 49 0x249552b211c128712e2194c68aaaee2dacb82f14763c399a90ae6544284d9061aa9b86a96d27410cc50456c459862b6e276c391f0c506126d531595841aa66a9a5045789d97a0bd26c2cd592243dc2ed3315e47c9908317e40820c5f99a4eca307919ebe83c42c99a3dc750d530e3dcb508f9ee3b58316d1ee3147d0998af354f30bf132458628f71fc5743c96d2a66c4bb8b51e62bc4d85994d60d350d223e355650ed4e430487)
(br 90
(k 8 44 0x1c4d89891e60e26086bb262141082d0a31bcd687a8a22da7886a89a6a42185510e0d6679a10668b6902aaa8e2bc20cb6a361e29d8669161ee334c1afa26a3a82cd351e446cbb899ae2086ad93213628d410f71ae504c1899236765870d52da3e8bd9ad1aab089b93b3266bc5b6012c26b456d3518d50498b1609215716b33d6d0f21d4f728e4882fcd524c3351f0cf1553549a8669e25d80ae9a9ee3c4649ab32a7a4da8bb34a62c578931ea5a4a08c50ea6b4c996123eb288d98d26a3b5390d519226a628f111b4e4409410464e8244b297e2ae9a9ce1ae334554ed2c2a98628f71da3f8265351aa334bd)
(br 67
(k 7 30 0xb8899a6217a9a9930c154c339a90d728c2fc669da1ae3a8db9661468f9830339eaa387aac213a17a6690a1da4c8ad9762363f85e8bf24435d410e74ec9b917334f198f2d2084a38f535a6448d9612ee164db87f0ba19ca984b1762649b93b1ce5949cb121da4d47d0c91c43dcaf)
(br 63
(k 5 18 0x5b3dc799ae0d68d8792b618c4983c4cf18a9d8518961e64885d11b2ec9b9410ce264458e7)
(br 93
(k 7 24 0x7b936ae8aa97e19a998e70cf3b42ba9db261551daae93330c5a59106799a3d5710cf5f45749a97a26e1e4b4ab21364991b282136504bf839d5b5356d0cd2046b4355591ee5041c5891862b2ca8aa8c1194228a32621a4409912363b44299324412c1149b22c5b456d89594305391590e26291f)
(br 100
(k 8 39 0xe265cd884d0c633cc18451a96b42c8f510a4d4578768249864d86c54d6841ac4db1e39c2f8609260b626c790cd6446a4579322b626a6b9461e11daadb1613555d871352f46651b0aaa6a3d44c4cd18670cada762762b2a3ac219a35ab09693221cc9897128e664238e71462f4aca6e35a26c354ed1eea98998669363b59315917e1acb68990a3584c50a69332ba56555012114d686aa6e73466822ada1da9898331e15c354930b62bc5e8b6ac261c2a95323e51cc98813422148d8f118a4e84ecaaa6a314c8866aa626c4ed591025848f94d5941aa9d87a93635c3c85b3265342fcc51743dd4107689b0f7274bf1463384ecaf26a3147d)
(br 60
(k 7 40 0x1ad2766c4c891b28e094338f70399664d8d0b0e6a42a836ad22f63e8751da1ae579613541aa9d99e13a4c83cd57132268448ba2da2fc63161594274e717b47c5b4930bf22c3884d4bf04e97e47c39ab24886b83a1da5ed7d0f54c4c99391465c4a0953)
(br 64
(k 5 14 0x2d6c49615542c9da19e789990922aa4285791619eac96527610c33953)
(br 66
(k 6 19 0x7b97e39c519691353b45754723e136a682f8bf136264230960b63b4575470bf26c5e94d09647c650d51821cea68bf23c645390a31ee27466aaa0f72cc518aa17e28c570669da8d8398c117a46cb289b54c35541)
(br 115
(k 4 11 0x4d4599aa9d8ab91656c4c8452fa35c4d8af)
(br 78
(k 8 37 0x17e0bf5ec6d19aaa8990ea28e3146b8ed574249ee0e62f85d0de654db91710628c3a8691da11c269310c29a83a95d1941ea6a8f12f417e6a8f74dc19a5f88626e6458716b0ea276ad95522e10cbd983146124b0ab218a2366bb261aa18a9d8432364985dcbf0864dc309951261242997f2c215c2e9830e663c768ce26a3d4304a323651c768232c24dc710832b224d53061a8e8f84489918c2fc7689a932be856cf31ee18c8f8cd02b1e23cd7b5343b4af0768c15549d9ad28e54c348650821749b97d262124798750aa47c318a31065348b06aabaa08ad9570ba1ccbea7219a26445)
(br 51
(k 7 38 0x2fc354cd0d5534554992e21244ec8b0c126ed08acab62d655c9d95b0e63b533199182288d688e1dac187984d9823b45708a1aa2683dcbf6543b5610c154c8f9414cc6786f2e2264c19c72a60b47884d40619a9b95b3de61ca096d08e47cca85f2cac78478bd51c2aa608aa17ec884d8c617e4dc5d0f71a49c97d0ea1f4bb91b1262bc2fca3)
(br 46
(k 7 32 0x27635ca3030a664d8c9a6a0b6328158c61e2c589db0e30e4ec6f05b1243c239ad6276bb91b13b1ea4985f0c147c28d5305b326418498ed4dc26c4488633a1ee5f9162763b49b9930b62585f85f1143149d8f70969c8334789e65ec259372c2be89b9321362a85f4cd23c1ae78b221f4a094d)
(br 169
(k 7 22 0x11e7b8ab8f51da518d893133435d770a365c26d330711aab485ec3899ec784d8d57946b5610aca6a5547bb6e6099ac899730e5949a98d2721842a84705e1644d96b62436ec589b22c28c7d0a35043b5371971e23b5af0d720c6a47b9373ae5854d)
(br 155
(k 6 41 0x2fc09d7b3348b8893de68c9a95b0566dcc58c335258480d3b3047b98717a1821681889624c389a129a17c7a88b0bd9ee4884d0fa2bc2fc630c111c2bc692820f13155927228ccc845)
(br 198
(k 7 50 0x26a15cc19cb3ba154ca8488be6a4e69d93a645ceb9df0bfa764d9a52721343e8593262725e86a8861eedb86a933136bd8af2360913dc8b0cd9aac38abab22bad58668916444d4690cd1aa4ece99b70e661cd49c1312655d515d7944c85e9462dae197d0d73ae28c67b162723549d8993ca6c4be9953aa22da31333b42f6b69596843b56115d6b44ed691355c4a08a0a3e15e55d4d)
(k 9 40 0x1ee51c4d4892d660860ab63587130619a2289a97e28ed68a3b3646c5ad8f04553435c7897a1ee4986b4bf05b2245e8be3065782791b0e656c2cc5b0f72442cda308a2582fcf31332cc2317b26a3dc830cd0cd2244308f1eec982fcc31e64d42f91f08624c2c8910c11ee6794d0f12f4690a39ae1ae999570d512c33c470cd20c2fc230cf10c2f99315c3047693517e13535c8912260c6305e8609aa3155719ab28628c10d519e66b0e2663263c2adaaa5758b0496444ccb5ac20c518b5ec599910c61348d9b53543d5611469d83c55b0a318220c1191734615c298453262ccd09ad23e584d74e40453356d322354b09c131656ccc9652765dc499390ca11c219350be17a518aa276276aa8293aa70c3b499ab6092c88b6ad21175b54713b6844ed8b2ee19e4ed390cd28e3dcc88591226dcd198f37e60cde98b1ea354bb9d52d2ca8b8ac217e219ad23ecb86b8bf30e60c799391ad4d45e8590be1348f8f529a6449dafa5041822ae769a54cc2254717a2769a8229350aa79ced9d126264c078532ca65c9d98b3dc3dc768860d53dc933221662c89db0e1da308aa8bd1d416c229061348f88f9ea2c2a68a38bf2764894106a99a5782f4c317c9c86926c1144c4f70d728c3888f2824c8608f10c12643046693647c125610cd0bf104471064e42b85522c28c678cd05e95e448fa23e5749a8c536e744ec9913a6594c988b316266aa93b13b07133662ab60e27a9c1012965354389121ee1ac990d72f6be89d8f55c434a6a8cd23e1cc608492fa5f86688a58559))))))))))))))))))))))))))
(br 78
(br 87
(k 6 29 0xae9963b45c8c71120a4bd8ad56c668bba622ecb0854a3e6bc599ad16a3dc5b9930d51ce2b67a8f751c2cd3705bab2618bb95626e1a4c50cb1ce438738c54ec4d4a5)
(br 67
(k 7 23 0x3d4b93342a47f1620aa2a43f97a1240aac78b128c36c5847f5744d435cbd30436c3a90a0b93b4a70a92ec0929a8ee17e4889a8cd5644d42fcdb2b26b48b2764dc2ae6d87d3061ccac93b39c56c738f52d41cec893b2b447c7396b2624e4488830ee3182eced2945acab)
(br 90
(k 6 34 0x568bf1c4d69531861944798f14a2042a8f10ee17e5885f9460feca861a76276648ad87f2f4a091f3264dc74c5896e51cb08f517229c1dcc517646c988ab)
(br 82
(k 6 33 0x26aab8f22c4419811824c42288b1e261c9c87523e1949b86f16625c8d8a90913145187f14e2e4a3862afa17e768c919a204a08bd)
(br 64
(k 5 17 0xcd1622dc1ae668fe3c436854b2a30c538c715612c64845a6a1ae3b89a8e72b49d891)
(br 203
(k 9 49 0x2f2be8491e6ad97e68c219af1126c4bb8418fe2da5f4db0f314c3549317721431856d571cc4d58123e1ce789ad0bd54c28c750f22dc3e8738751ae6944489716e6c48b87d35a264b91ee1aa9b8ab93360c68c2a581584354c099933432cd19770c336d8d07d15756c6d9920e70c91969aaae4e59308f23e1465f89cb3e5e57b062aae2a44497719226a5b8bd3024e53b05e9ae3b45b4be9b6c389a9791ee704d697d2b42fe6a87f16d2f42197b15a5e4d58490a260c6288518e1d4c989334a75c56d171535dc5b58723e68c5b9610a96545cad60db4d5310b7152a082f235467daf5b49b86daa64c5352c44e45656b2c2624ca9a30c61466289cafa146c98aabaa214314652f62b45485f9da71ce997927636c8f931302c286d8d51ce1aeb58cd3a6324998cb2ee54cbd94107104676b1e1cb36c36d3b18a4cca71391595ac0feb6aae5047b89718a598c39af27639c458aaad62b6c7981172504568d7aa62a64b8db39247c5393113160d8b0a92b24e43b4b3162214c78cd12e2b4ab)
(br 66
(k 6 30 0x11e7a89732645cab8c1133334575610d251ca09532ee46c2fce71da1963f98f23e4e45186514e2a43dc6697a26a25c8b8c923e39c5f9392c428ca992619262839ca32b42ed31)
(k 9 52 0x5f84716236c8f97f1355dc47d532364e4c198b18626a3c8c0b0a18615247af62eed685e946106c389a96623e5549cb220c15f4aa899272cc83a8e226aae89aab22441069a8921624d45105f8922a48905e9aa12cac95d0a2154418be1773547aa821aa49854c7a8bd1ee6bcf12aa2fcb70519661e25b8aa952a385f87517720cca989132304ce94d0a961cc1899a8e28c25ac22724d43347695226abe86116e4c42585f1463e84e4aa9ae304768d5054afe60cd297d1e69a89330ec98ae8cd16624c5e8db2ec3c45545b8f135462cae9b62c4b088322c19f55cd54dc05f4cd3511657432ced1462ccca8cd1b651ca084963c24c574cb0b61449c88316e46c638bb30e318534b11764dc2f961266304548ee2ae2ae6d98f17619a9995326264cd685523e6c44c9370c351c608b71623dc3e8d72e4288792b666c4199536e64c6d8493ea51cc0845386264d505fa66238ad95d152c1855cf517c2d66ab2211e3a8598f61063b9850389ea4cd770831f4349872621543286f39a28c9c94117a1fc8d8b91623c42dd370cd5f53b1471b62dc9d94e2ae4e46d97f2366142a9ab35e0742293135a1e6aa95d0f14dc458519322fe694c18bb2a43d86aaa62f43f91f14e1aa6587d1661463b8b90c631c2494731401f2fc85c6d34a2a45e97d2f218c588c73269a87f18b2cc55d370ed1f4b08b70ed51c35c6d98a2e49704d5331dab688b1524ec628a315336c8f862a8e29cab0f71da3348d91f2822642698726e1065186b97a1fc5b97b135314b094714e1ae6d85fa762e4c909995d09e2b6634ae99622c7ba6a094479873264dca084eccd2dcbe8a7262304a38c51525682f8bb04197e648db2721a43982f9ae1465e8b32a61465c99306b9aa36cb70ea2ba5ed8315226a5046d8511763c44c9530b625c3a95917a1a48b09996eb097d0c929ce7))))))))
(br 66
(br 84
(k 7 39 0x28e4e4508f734a6b4538910ca192a686797a29ab084d98b23e6b45091b2d446cad05b24c989830a11ec0e8519761e2448b127629aaa8508fe1d43b85f89b2ac3789cb0a276528c2a820fa9985daee19e578649062aeb58789962a69b8b7)
(br 67
(k 6 34 0x18f66dc302367c5ac770ae1cc5f8c12ca1445a99307729c1dd831ee23cd695314226c34a6a1d48d96928258454d1f19a51c9b8a52aa2ac4d4db)
(br 80
(k 6 28 0x1da3c4258c91b626a378738aa1f4575551062baac8770f219aa686696629a4c91b0f15ac4b87b95e266588769120db3347b0c51d4314669960bb4d4a50b15dca08b7)
(br 86
(k 6 42 0x579922f9390f21943799332e15e17d910a31f4d18588ee0fc17c550ce0e239c970861a439d8735e47c535831352243b5410c523c204730732ac33cb5276074228a718208c4d96b16e22c529370732fc668f7)
(k 9 60 0x31433d570d2564c39c723e1352f5390da7895d1561bc3b93335a64cc29530cd322bb85514d0be398f31471343d946272c18628461922281d0a2354b584d4d528e588598d5102b28bb1532ae3c81f49a8b1314b50cd2ba9d8598bd1da1bc9328219a9b9551ee2ca1629a8588f21da5e93326e504378671ee164409950c218c8f91b07954caa94d23c19a518b69623a83c4c50c53b43b4cd29a4586a4668f71fd610cd1ee4d828c58966738d6840a6e0e29d8bb0ce3dc5588b0de47c58869236504bf03989b147244ab276504738bf36c26c575351334dc40851aae4c436c5d1161d4314b51715dc4c4b10da554a38769ce1a4c891f2824c826aadb3e1313c5572ee39c5dd932c26dc31851b0e504a991f28e24c7b88f0bf2c4334db20c3dc3b4af17a19a5f8ab1322ec2a8790d539c4ec9c96215e1e45749155411e9a9263163dd530aaa6abb83fa821aa3b89a9461c4890bd17b4cc589370de1aa668ed2940f3574649b135436ced13b4d4c38bda6e1e2a98cb0cd1eed2876a720af354930f71dc4d5771221e23a87b96a2f46c4b10bf39c5298223619a694a39793b4738db1764ec498a51ee5384ccd51223c47386a97a26e5d8a99265c439cb51535048b87baee2045756b23e1fc4cccb0af294988a31665b8cf89c8628f133e658bf2d22f8611ee0e4b08228fe20ce99a31021dc8f91b0f62c43a8b315e4ec54cc10db1a454cab26e18c528e72822dc315470cb23e2ed9316a4b8308cd2664c43dcbd0cfada1f44899e1a439c4b0e758455d7916d20439d9331629c528aaad22d24d4ed16d6144d42d4c52aa2c5391650a3555ab0c525c5b4ab1395dc0e6678cd54c1533b539193334ab876b3e5545299647c33e6793b51c2c5410b498a1969a8f714a2fc9d9b627628e738db2dd97)))))
(br 82
(k 8 38 0x788d511b2ec9993b08b2b47684d17129a47c5899a1765988d9591da5f8324c51263b4a68bf28c3b46a91213633c588cd1dac68334d51bc56c4597b176335370cd0b328c830704ba9da2eccd20428c78a8e26a1aa6796a18e10b9369c97f3d2724c288317e768b126a5c42e8bb18a1ee6486f0830f2999372d63c4a91331da0793b4a91e22d49718d1da51c988a10a22fa2e8c90aa276669531316043b5950f129cc59870b50fa9c8b308919a5f898b0a1dac8866ab219ab2937664a326220c6d86292e4e4bf95905a68cc39811627a43a8b92d6694e091b3061742893b2ca29c788b51924d4569821da1962ec5f9361fcc29912362e44487719229c8b9371665944b8ad2a65645890e19a32c768a92bc2e4c59970a926c6aa820ed1aaa69220f74d5770c51575645981f2ca08cb88c114e51c999370de5dc5c87b2f260c568f71065045f89893632cbd02fcf7354b7)
(br 90
(br 88
(k 7 45 0x15b2a6336cf96b0f2314be8c10e625c54ca30492044c4cd3fa6d4e59ab05a15cc18ada8e4ecbd89a99e694d686bad21894d454b624dc5b9851af262c587a9221ce2853913918a458ab8d72725f86795316e25c578912d68f864a8217a8d87a94e1aa498990d50966386a95617e5d8f3)
(br 72
(k 5 24 0xaa9aadaaa82f9ea3c4a987a95625c3d4930bf6543988116651c618a90ee29c5c8991da3143a91b)
(br 85
(k 5 20 0xcd3b4678ad08354c5498304d9da63847a3e1eec386694e1da9c8872ca2ec9d8971822f44c935)
(br 93
(k 4 11 0x5049b27647c5098126a2a45b8a718a1ea39d39)
(br 76
(k 5 24 0x1ee9c9da2ca7385104b1bc22c2d0921546485b1423c45787323e25c3b87523626a518c528e54c5b87f)
(br 75
(k 5 17 0x55c738c31061ae4398f23e0e4b494128e5848d9531da3545f8c7)
(k 9 47 0x2a47b90628c6198f3261bcf484f3320f13148f0f51f43becf9e61eed189305d22c33dc10f71c43dd790b914435d8d1472cc2e4d515a0cf1ae31d572f26b4798752fa73433d5b2aa9a854a6e0d55ec4d56b0cd56ccf9993265a43cd6161c67c4d4c0ad66acb49a528e174cc99535a30c499891024dccb96123619aad88b1242a4bd06199a3d430cc52843b4599ce152a093b0f729c18a678f33ce5a4598ad08b3343353717a31c419ad14e24c7b8d50a95849d9412fc3b42366b8cf902aa86aa6ac182e9371aa704d19c733e694789990e24d435cf71422cc4197d15b0b6aea7699535a54c4596116d355550f72fec389a97b1242a4c90f50d53dc7d23632e3b5470f75049d89314e1167387b95a4d85ec39aea2fa5f8c527660cbf87b98622c3549b3041aea395b19e0fe35ca317e61d1f0751e21167b8f33267ecef96b13531cc69a123e2b45c84da821aa9d84c4ed4dcc38e717a5783b4c69751266b45c5371ce28c56d6d2ee998b919e7d47893103dcd75fcd7aa646c5a49ab022a66bcbd1532b46bd8734626ae091f14e5058b15b19e26a6b85f9ce144538a12fa2f6c18bf97a1eec393b23ec286a9350812fc2fcf52dc0c935478aae764d48e73f61cc335831315d4c98bab466d4b091f35a2dcd29ab15e62cc28c717275c5e9951ea5a45d55314e5056515b2ea39c5d4d70fe1542d98735e47c599612362dcc29ad2a62f43d89a8fa64c5393b11b60c5c845136284639470ea4dd3907b0c3126b589b276314398a11025dc9c95b1da2a49b96114e39c8d8ee0aa9752823d56b55c6694707699a1ec8f879a6aad866a360f51ccbf0ed1e44d56535a18926c26d3554c5c86794e2d2334c49331ee5ac3996535ec186695b2b454c3c5336142fcad9ce2b626a6b89b4e430d370ada6a3b47707687b0faad8e728c0ed2a45099e4d48b0e72d628c7b9a50ea6dcb28518e654c4598219a3c4af0cf4ec87)))))))
(br 91
(k 8 31 0xf31ae46c638f71471ee6d9065546494d26e39d952fa614614b69622724dc46d7762c46c931471ea16c5e91e14d334c30e72a439ca70f147c3dc8d97f266262c38e754c2cca98a3aba5c86d8e72643145e9422aa2727a90226646ca68f332c36ca9a822a626c7b8f32661e29d864996cb83d49bb163146091b22e47c9d9162fe54cae91f29a18abbaca2d2614538c2a9a2445c965276634638cb1824d49c95d18a2ec548c313264450b1226e1e4c293523617aa992e14d354a09311ea3cc7bad604d354668971ea35c6d97e1ee2bc738f516616c8d87719a47cad)
(br 95
(k 9 49 0x2ee7685ead630c6b8568cd12c6a86a8c1244284668915740d63288e2aad28aa95d2641ee358669462b866b0215d554be8bd614d68adb0634a1ce3348b126b88a923c2b4d506235c2b9c736e684bb98335a3dc538613766a4c78bd1e60f8668738d6bd8518ce1da8f81ae668f323c498911aaa68549a930624c6a449ad6574519121ee5886099226a0ed334c920428c22cbd9521da668891e4354628b1144152518f32d66a422ccd0ae224831351ee598c70611aa33cab0791aa658768c519a5d87b87b8a322c558f5176335590e70a11ceab8d72e44d46b8cd17a0812a48b156224870324ed2a4408f71aa39d6105d9da26449048aaab494109126a2ae1226aa6e604348bd06a99aa693906aaf64c44584e26ebc86683e2b6d28d88669aa35c790c33141243f0f731c2248317b264334458cb5f44dc6b8c52cc17c248e22728f866bde2fa5744e58f316b084dcd52ec7543066aaaad68638f761426632ced5c45a46b95b26eac8ab0ed1ee398a716d5046483347a9da2ecd68ab11640818e998073b47b93123e244a085f11254832d8d21c354668f72e42ec204a92c456c930a91ae7393606a8da2f53519a2b4628a94ec3cc639751ce07c4c8ab9524c45057132260c3b46aafe1e42a45f3025e4648b11353d4d68768d55342a5850c729c224bb0bfaf6b087698618e408aeb4a18ad58beb162b6ac85d8a121c2ec36a761eab49b61721866b8db106644b097710e5e4499810c6224598b10f55f447d5d1322f4b898535a39c5b4bb146534a0aca04155c6289306d3d45d4bb0c50daae87a92230c56c7994618eb296117f4dcd688117a5649d8f72d2124a092e1ae3551b)
(br 75
(k 9 49 0xa904c8a91964ccd094167c649da1da789a90d233e5e9a323e1ae438bf9421e2b29ad0c91daa9878ab21ae7382487f5a4448f317518a2f4548d7304324810a91e407f0fa31c339312d2658572a6518e72e436ccd8c7bb668cd58d728e694739412b214c8f91b64c3d493079ab26a8509ee0d63c47b8ab8872a48b0f70d721c630870a90c528cdb19254c7388b32e18c798f72663986b85e9ea39ca09470739aaa68f711658aba4e4db9712c2304a6853352204e99fb3c272c618f10f2519533ee76c6187336e534348c93622f499ab6074118431aa22c229692fa24c3191f0b4aa658941076939192ad95214630d1b1b14c41fcf31352848b95915b65c7b99362c3553b056cb167c3b4db0d664c9d8e72a6418608c918a6544c8a11e62244998516220c8f8d508618cb494129a1dc399470d23d48d86d27631cad058a6a20c768a3ab24ecaf0c109cb9e18cc510239c50831bfe0bc4d45118b76c36c230f236218c7316d86c798c716d68c5788335609636d971755f4535a51ee64ce99311314ec16c579725c4355612d247ca08ad61c0a11fc36ca92822fe63c5491618d570ad5744d5830c931c3b47aae21165897d3564ec579a530e584b491b6342e446c6d8d532cac87315e5043f91716218c3491f0c351cab0b128e4d43153b2cc2fe6d8c10d27ec459ad3262240e8f731a184989db0c62046189a94239c5c88728247c284b11665d937)
(br 86
(k 8 44 0xe7056d911ea534389312ba1a535038906329410f51f43b4c88ee51c7987b28c56c4335e47c4cc7a873aeac18a708f2cc64d371361140e9690de1d47b8d509a9aa15e4d8cb31c0ca518e619631d6b0e72841e2ada761aa3d4b117519e354ab0a322c33c5898a2662a53328e63cc18b31166e5028f341a624f28253427344186308a7bcc885d2364ec649362e4408a123e4c4ca8a32fa65c268c511229c439712ee32ccd033ce70872c4c1a6a608548732a64c44794d23e4dc6688b1ee1ce6a98335a1ceae8b6876a6a6386a9352244dca9ae22dab48af15d4ec574992365058d)
(br 84
(br 160
(k 2 2 0xea738cf)
(br 115
(k 5 9 0x3246b88121c2f93715e9a8508c10da62cc287d36c4e4b1)
(br 155
(k 2 2 0x5dcab8af)
(br 157
(k 4 7 0x3d469554418b932a2ec9c8bd)
(br 187
(k 4 8 0xd7314694b11553343d876a8e2acbd8f7)
(k 9 47 0x17c7b97d3aa76c6786d8c23348d8998f75ec26a6b8cd28c68c7446507514c730cb5ac32c670db2fe538668c707919c518cf38a1641f83901a1ccb59861e24c4b68ba9350e6c08eab4260cd1bde1921b6ad97d66436c334a316c0fe2eb221621da788cd23c1d466b2a1925e8bd94719a508c89cd0c9554990db3041e4508cd1624588d88daaa6b43b55362c3b4648f717a3cc059db3ae18c788cf0db28c3d47895523c4cc35deb63c5f4cb0c9262ca85d555322508f4b5a266c99d915530426412916266bc9ab0bf8b6b5876b16cb84c55514656cbe9a329a8f83cc7bafe4c46799514e6b46d8c1326d28788ed17b28430ccf1b6c684cd9f162c2855ced3066b48d8392da6944c8bd4e43c46486d8fa3044c8bd11e19e589a5356614538a30b14e48d90e2fe3c455cdb32a7043d476a9a1eab691f3025ac3d4f70f721c32d713062c44c9a50c26149cb1217d4e4168c3372104fa8c735a46c518cb17a4cc3188b2d6304fe81930a69443971362314669311ae5c85e8f71722c4910b91331ee648ed58428c35cc5162498a38e09421da9c91b29a31c36c439921dab0864bde192d289cb2a1dac286294624c7b89c96245c4898d2662f4b58991e23d899976272272585472665585c99138230c30d5539a034298812d61ac608f70c118e509991261fcca8650cd32c48822cb928c3c4b10f10942846db1a2ec5e85e9472ac1947b85c83ea727683a06698e7688b1ee28c588bb1ec3d4710ed584890788f5314768ee18e47c9c89336e1fc44864b1a1ea55cb9156284cc83d4c91943596b1e62a6c38798c729c4c4aaa6a45c788669961ee608769321325e832c9b2a6458a985eb5e58899b0a1dc8307f2fe1cc334b12f616c60985132131334c51221ee55831d175ac28c628c130c1423297a1da3dc589160619b6ab94e0c53b458a8e17a51d610ee378305331da1dab588730a4d4448c730e07c618b91474c467862a72264af))))))
(br 195
(k 9 47 0xf11eaad9910de5a46a9a332e18a768990a32ecd68f71592fe9b82848f1ae1e4cd0f70cf2769896619a4dc6a96534a6442685b1322e4c1b1213754cac9561ee26a98b5e0bd2729a8b30e246c649312c41da98ae219a2ecb490209356c335595ac3b8c11465942c9773c46485b32e30c3049c97a35e4e57f2e2352c2851b6a182d19a53964c4be8b91020f2768cd2d262cd5993236654d68753062ec55ada067942668b129c1427685fcda9931929aada5f4248cd31e6943d53b1566b48d85b2e2204c29b12d26d87a89b47c2f4668b12da33c1c87b9263cc4dc768db2ec354768ee26ac08bdb56176d89d309b60c35ca306a9375ecb306b946be8b69352acb58638c61ae26d8f0cd6542c42c4cd6240b32ed3526274cc48db32ad28c496d5a436ca71395948d91f5341aa1365e8f535a5f4c98ab4d46684da6e5dc5991b0c647c8305da6a3044c99917226eae9912624e45e8a12e2092768a68d29314dccd09b13754d9306b9362ac2f56b1da3189aa761aebb91b09d8f74dd690db29c3d4a313147c8915b1594dce797f3263cc4d47ba76644508b91353b419e788ed3362e49da721aa35d650ed15b33c892e21364091f2bc4dc60d573362bc9d8ed135276ae8b6ad21dabe8aeb56276cf84dae21ae4c89db4a4e467898ad6195775651375dc4d5850ed28c5b51b14e36c8fb1a2a6314314564d51ee9b93919e36d611390bd55c518ed1b6192609ad2e262c3553b3961d42c4769336241b69a8a20d756c98b566544e5850ed29c17a518c154c0beac942276c98990a3204b49832c2738c486d9ea3b541)
(br 76
(k 7 28 0x3d42f44ccf50ea564aa8559e6304ca9854d4598f705355d5ed37137584354aa99132ec491f23629c5c8ae98a1822eced09b9623dd770f751c2f47690e628d70fa1b64186d2b22c4c486f3162bc3a8911552ac21c8b38e46c8f9611ee51c618790a24dca313520473941)
(br 203
(k 9 42 0x17aad9723347b88b3165a48f845a622e24d58105b5ec22595079724e085eb221eec183c91e26ac783dcc126c335990c1272d18bb87b99a5981e5333225f4c59c911e654b291f6b41e5850891c42e47a8e6266225610629da63cca84b1ea10c4999330a5e4418f7316604329310a25f4cc8734dc04a22cc515b694aa85131e664599372443d49a862aaa5acc197d34220c355592ca47c3488b2ac3b43398f1224dc4490212219a6286b936a3855c4cd6d334bb98334a704c08c1a8e5e4c29d319662cb88c50e217248b5e0cd3553b0d517a7383b65a49b334988f729c0fa32c608910c91e5351e254c988f72d61c4288732b218c5388b15333433d6109b64c3dc5ca765a48f84da8e4dc5590e1365d451a820422a65197d08a6441eec89e21da28e408d520c9d84d1cec4826c448bd26e324599a92a66696b32a32cad83b5350fa4395909b39c39d3b282034bb9422ea6446a873155334eb95922e2d6bf9611566dc54c51af671c2f53913729c645a31ce0f755d9f3862a6b489ab5626ec584cd355dc2f44da7647c555a51356542729ab5a2aae0850afa26a2458916d27267c8fb0a17aa0b1a1411534d4c49475b420c6486495b32c9b1ee116348ec8921b4e08711265ec598a12762ac2453126e266738ab98213b3d4a398b0c563c4d8490a215cbc98d3062ac9b86d5f43c49b8a11723348704199e35c3155314c166b693561455c51cd547c3dcc71174e439ca71e6588b898916d2c414658a6a1691e57d18972c5a4433566dc28cb491f3967057b18932214cd89a93ce17c478871e6504d78cd76c2a666ba21da3358d0a093520d951416647383884da8e5383255763c504a3b062e2b087aaf213663c58a761ee31c910a9ad256c9d85ca8e2c4738c72843b431cc131426cc99db3825f45fd9f2ea21cc18b136ed6851953306584c097132a7bcab0f528e6b46095556456c51c9b1ce60462862982d28b2b0a62cdb)
(br 80
(k 8 52 0x2d25786f0c33c54738232c55d333460bec586d8cb56c5d4ae97b65426c730ab916bc8368c615ec187a9061ea2a87ab022a6c681fccd0343b8910af224308511573cc3d4f70cd35c9d9390f29da9a8158c51363887b8ea0f5334c796929cc28b49622725d8769472625e4538710ee16c4c4db1767a4c284d0c25743aa9a19a4ed6b1330f5136a3ab21da3dcc91751e2338618b9156684a98618ce614198773da1d4178570c62ec678a72d632c1689101a47c8d9390e24ec268f21225a4ae9331ae3e87694719e598124cd1ae1f43a87f2b25ac5784d29a2cc8d9852721c4588c921c1da668f32d25ec9d8bb1eebb8930c531c5ec7b93b1ae3140491b2d21d45c8ab19621cbd0e3aa615ebd8b34dc4c45d8c91da17a608751ae73941)
(br 83
(k 6 24 0x1351b65548910614c2887f08921c26e7a89898e5c8730d61c4224c11662441ccb12823dc33458a765dc7385c94131246c769761ee40933)
(br 115
(k 7 32 0x5f192a3937276136bd8b90b355c6bc8311e1ae608abb964c49c8a30a33b4564b6b260bea986a9391c10ca76b221a45a4ab8a2162244730d55041da48883624262ba8ea2762ecc588731e6d8acaaa2ae565830a69623042ed9324c1fc6b8db5f42ec9b9712fa1847987135a23ca99952aa51c8b09b58432481)
(br 196
(k 8 50 0x911ee588553b668ca099b18e3964d86511e6c43a97b3a2614b58af1164e45d9791da29a2da6696956c8f95d0e22ccba86118278828ced2e43b46790e26a2c8a39852f25fcdb05197236d950c15541b4408d686d2e42a832a6a6544d4613322f2ae89a89219ae882a90e1a4388c10af5acaa9b720c2e4488cd162d282c55b2da334a38f73326dcd68bb1b618abb8a38be3044382d2d66bcaab062823d49a9555c4204518c509b245610cd135314b5985362664c195d1762bc5996934a2ba6aaca14d326588b91022ec398c30c222c7692626a204588914ec56c668c593167cd69b72f23dcb28c59b65ec4e5852aa664b0afa1ea2c4769953065849d95d2ee0daa6b021b615b5f4b11dac885895529a162a991f6342441b4b11024d4518690e25e4b897d32221ccca6e1824d44d)
(br 160
(k 5 12 0x26cb15d43b56b29a63c2cd830af62cf38cf14630cc9965)
(br 67
(k 7 30 0x1761fcbe9ea2e4a326254c28a6a26a1dd6515d1368f89a851a8eac858b6219a338ad8cb0cc2665dad619ec988f8a699a3a8448835842e5950999eab482f53530c2c4712aa0db4d4c109a97a3b46d92226a398108f122c36cab13519e5784d8d6a6a54d850559365dc418db46c9d937)
(br 155
(k 6 38 0x336a68793566dcdf82d2b27bc3086d09a14ca999131a324d48ed0c54d4ab98b1591ee55cc30c55843cc830f72e418a6695917a6089a92618aa387b96619a2c5770e60f2458aa8895c45557d0d24e451881)
(br 92
(k 7 32 0x2ee35ca32a62f49889899a1aa7b845b1e71c229650af3cc628458f72ac5f46b9330ced188f36217151cd19a52c23142d95b2364d8239311364887b857ab6c28768cd136598735530cd324dc98338646cd897d2e264ccf93162d751aa33cbc87b3a656cb898b1467bcc284d2c25f45e91b36e204659330c52bc598d75a411e2ad3530c6c4629821023553b1261ae63c20c9a9362bc6298e19ab586d93b26a2da7b9621da4ecbb)
(k 9 52 0xd52aa47c7993126a0b33c45e88326c4d4c90bd1923281fccd1e664c2e8ea30c2bd651261364587987915c224a31332ec33c32a721dc2248f0f11aebc8ac98a1129d8711b62da4083ccdb17b14726c7a8a390222cf497132246c8f8cf0a336c989c7326634b2ada23ed885ead61666288f3320c9096ab88b4d41e4629355dc2ae315352ee64cb897b192334c70249471ee6b8f3136498ada761025d862a725885e85e9922da3cac219a3146a87893618a268408d223c3a8f33424e44589318e47c4d47916b20cbb898b1a18a9d995135644308ed2aa5742f85b0b2584618e61691e22ed6d18a1e25eb0a176147354b16fcc7847b2231cfb8b2b1661455d7b07e1aa5d8bda3674c3d5790bb6dc0925895901a3cd8d09a98a22824b4618ed68d2b5e184ca9770ca1dc2729ab2614d3d4791912ee168c30f7272458710679aa3dc5199505a694890b11ccb491f1395743486b9661d4c18c19da2725783fa8e7885d9b60d52baada762b2aa89dac20fa4084d2442c4b491b3266dcc78abb3e32cd68ad98e4c49d8611764cc9c8ed322554ca85b186584c29770ee1c4272678ed3157d07b9121b13dc832ee134b08932365a48f9a527651cd488b2f2144678730ea112518c52d6106224d28c92c4c1067a8e2cc6187a8ed2a64883b56d5ac6c476a6a1eab0858a724ec3d57d0db11223c590b31a432c630f71ec5d8c706d1626958516b1122f8a696d23eb286690226a26c4d55d27247c2c53b2fa2ecdbb1a1223083243fa6a4eca308d9625647b8af18a324348bb2765f4c89390c25943dd612f4418a38669da3dc40aee14723c8b08f3ccab))))))))))))))))))))))))
(br 82
(br 77
(br 184
(k 6 33 0x2ac989da4d4af87d2ca6943b56330a62c8f9a72b2634a985b0de31c2a54108a61c0e265a664dc30c8d141324504b50cd2ec598f115a46c588b7)
(br 93
(k 6 41 0xc75bc4dced07e7bcd38c1ab676cd99950c7624d49bb10a2643347f060ac69d83b9062243dc5f91a2bec38b785f2dc534ad1621aa598b19265f45c91b2ca166a08a10c2172408a917a29c9c86690e28c8f931)
(br 70
(k 6 39 0x18257ca68b50da18659455d5918a3c8478f619a788dd8b6154ca8b31266a8aab2646c3b5470b32141ec770cd22c4184496e17e648448fa47c2d4c4a82114408a12fa1ee708871722b4988b127229c51953)
(br 92
(k 5 14 0xba91f5e5353d4db0c72b4798d51825945b8b11ee4dc598a7)
(br 178
(k 5 13 0x6a9991022f420ca310e29cc48b71553045a8cb06494662941)
(br 96
(k 6 30 0x6f116664ba8991552a43e85490e60cca8f316e3c42e8852b268cc08830db3dc16e5d4d536a1acc79332a64dd350db28cf486d962254648a717a24c8d8ad)
(br 88
(k 6 29 0x7f5f4669930cd22ced87ab1a4dc5a8932661bc8d8890fa284708be9961b62a84baa621c334b713128c2dc950d52cc9c8a70cd314568f1)
(br 67
(k 6 30 0x1c23347a8c4a8e10acb8890e11e4384510fa204ac8a114757c3b47126a16c5a8a30bf0db6248f0e11bc2be5e91619a9d8769321963b8f326e3dc504b315a2665b8f1)
(br 86
(k 4 10 0x4a99a08a638812b61942a8cb18a3b41e4a3)
(br 101
(k 6 22 0x17e4d55f26a4e8a910617eca9810d516c2e91b0a7504c489910a28c2a46f11618e5b8638aa0793b4b50ed4c4508af8f3236384cd)
(k 9 53 0x3546383548f8c31ecc526e2aa0eaa699d34613c9a8671264a91b0e15640ee3c8560fe3b51f31c36c9d3520f2148450d54d4a986ab0e734288670e615cc482b0b624cb78a623e5bd9503f9c25bd9907f62c3dcac8d60f21ee9c8512ea69c499cd3326a4309850d5255910ab18a1a4188f509e6a4d38f723c3853308f9c2c683b4a915407a709020c336c27a7608f8b23c84f2241da5489a0e12ae1342a93b0d260c3592e58cbd2621ea6486187922c2746f0c73c45f4649e61e23b4b3071272418534e128470435ece9752fa3c4548651d52ac5083a9e62dea991b30e47c988db17f51c2244a8a92ea285950db18e648a98a3b12b1a9a0ab7059133231426883276668534e398334a58c39ade0e23f9470e1624c986da721f41e4c51263cc4e4690c568c2f59132e62c2d88326622c7893b02e1bc8d94e135384798510e258c3c8d51064ecc689893b3344d45b0f74dc19a6aab214231c890c51543791b2663c45d05b15225c618bd15662c8b86f1422ccd19372666542e8c92366a49d9310ea3dc788f550427622c548b33d2014799a53343ca6a93a57c3b85312e20c649532d422e36c3f96f1dae09590d51bc4edaf0d5144d389d9af31eb186daea134c6857106654cc8798f703e448448e6276c4876a726a4334c70388f2be93105d2f43347b96619a2244d4d523c2aa4e96a1b65086d8711e64091f0c69e66484087f29c2a54112646cbf0c30d651c458a68c213c315531262242a86ab3261ccb8813165047b9310ed1925e85f9065642b8a9a6e152c984597b4cc31c5b1421bc5385d2362cc5a9322f64d4a98931062d47987b0963c42d9310aa46c509390bf2765e9930ea1f43b88b0db1a4334b321419a0fcd507b51c6185512e1a4628f32363c47a8830f736cb70571174e48f8f718e18a4786f17e6344193111664c6183d8c33345a8b726e3c4a3)))))))))))
(br 70
(br 112
(k 7 40 0x799674ecb598b266204428533b62bc565d55544ed633062665184d0ee1c4499a930e47c9c87d12256c6485d2be19e0f26a96a3141e4798799464dced0f729a21ca70f35dc3cda30792c4354b18b11523691b12e54ca08ad)
(br 88
(k 5 18 0x2dca394d2be4d4ac8a119a4cc5d8792364c45c8af2a6304538bf)
(br 92
(k 1 0 0xd5)
(br 80
(k 3 5 0x9b9530f62cc4a8f1)
(br 172
(k 7 30 0x7f1ee22c5791b13716e534579e22c661c9306a9eec18314f168c33c7d12a17b344c11352aeb28870bf1ea3c4831650f7555770f71332fcbb0bf1ea448689462ae8f81e4cf4e423cb3848aaa58cc1b2619e33a66a2e2b6595dd0f126a1ee999372ac6355308a14d3d48114d5f4b88a7)
(br 87
(k 6 28 0x18a4cccc989167244518b50fe23cbe8451023c4d49712ca33c3148b0a32dc4998715a47c9c88714e50454889)
(br 83
(k 3 3 0x1da3344a8f7)
(br 75
(k 6 31 0x3dd5f16e1ec4a88f2a6194458770fe66c4287997661c3e87898a47c9888108a5f476941272164558a31525c4438ad)
(br 85
(k 7 43 0x9b8d54cc3186a9da33e4189bbae08c3b45738229aaf8771ee5dcd499326a54c16c891262ec7887b0fe47c67876a7222c23ca994617e4287d1532d43c5a317d6ec8d8a6b0e139644b302fd8f3553b0d529a57c9d91b10a5dc608bb0461e4910d12b46ec7b8619a260c3cca323ea389a9315941da6690e15225541)
(br 62
(k 5 15 0xb28f30f21664a887146204478ed26a1e6c18251820a4988c5)
(br 160
(k 2 1 0xf5184a9)
(br 67
(k 5 25 0x1ea2fc67952768892de174c98913d22143f91b37a6d4388b75543c5650d15346487915a54c32935)
(k 9 58 0xbf166204769e632209d97e4e96334a67c9b9a26a9313260f35ed390f52364c4b5a9a15217e688f556c266bd841a763185f8f70aa9ee6a85d0a962ce997f05647cd285f0c664cad9470ca2b8cc9cf0c359cf4abe0ba2366a881272236a695f1863c4a386f22e12c2285b23e5fcc78ce0d11e62d5551da4c48d97d0be112188e211e3b44ccd526264c9509d1dc12a6a85d0bf57cbb35205d3347aae20f51aaaa90a11e10657c769aa3cc3b8551866949891f27246cc107bac6534328290d2164354f336a7b4de8810aa734dd85f10a644be8cd262b2868cd514d2ce5f926182334988712fa5944a98a1ee2f659d5f16a094b996f3d268cf293735245c3cd4d30e64cbf8bb0ee1149c8ed23e4c42a9a71e22a4a38632362cc91276304f73b245cd9977356734eba093a67a50e99134a2ecb79a312a224298ab8e22142682f8ca1eebf8378466d44ed3734e154b98aa96a182e085b0ee64cc38c53aa2ccf28f11025c49c8a902fb1a5ccf0a9a9a87a8cd26a1aa7689522c3ccc78f7135254354bb0d524c8f8c51ec1393b4164a910a0aa2a46709a274304c51335cc33d471391fc55d931334c433d1f18618a4891b554555650a92243d45d34e0f55ed4d0cd254314930b34dc5d87b1ee4d4a308f27251cb88c114733c76aa62c64ec5d8c4ab60f4cf99b34a45c4488508a5944985704665c2591f2be1eea68998771669a8f10b61eca399327246c98b061e63d46087b3b6774bb9e93262245f8c33aa15440868a9a68cbe8a32be47cd491b16b3c4555390d53143c5532e2272b28aaa6a29ac38bb13a4c43b96e02fc9d674b28cd14664c988551021c49991b16a5cca38b30ba2dd551e2534b88668ed5f4428f20bb1264cc26aaa3d45487f1e26a4128b517b26ab29710d128c55cc51353048d84ea8e19ec991f0a94c4a999226e344ad)))))))))))))
(br 92
(k 6 25 0xbe9da1ea9a89aade24c3d4a728e3124a8b32ee2ca5d8ea985272a084e9924cc568b71623dc5087a92e2d43b4d510a3049b8d1)
(br 78
(k 9 41 0x28c4b8b70b34d4354830ba1663495326223e658312744ed31e6941f89923e184a08c736c56cd50962d47b9372de244148931a20cb3d4b72fc3445b8548db32c5987b18622c3dd3b2ac16f2fcd51da5d8be20c4593b2ae63cb385faee16e478552720f43291b23e2a49894714654c348c73261f45a8ed0d51da3c8f1102448355a516e644a39532ce56ccb91b276734c48f1112c08554d509d97e30cc09934d45b9312bc1664cc7aa6a55cb389a9332dc3559515736c288a330a46ca39631021943a97d23e4e42a9535645342fd352f4344708f107913566c6186d9a224cd38f131e26abe8b7b261224782c8f332663c3db2a22c5646d88f0324cb3a1b64ccbb0af32c51d1f0aa1aa1e47d0b99e630c578cb15564c388552366acc391f1162ed6b11f1c23285556f2ae47c4996b2362dc1e4cb18651c5d8995dc55c2c8d20c3554cd8f31a251c6595228eb18be97a26a989533141b44dcd129a1b60ae9ba6a5383ccaf15654c518f716a2f4ee9e530a24cd29331c246ca09630d525c8f8b1106734689c52ce51c1966a955186a69920e11967693517654c648f11624380a4970f217e9a9770611da49847b261b62e81f0ee16c258e10fa1d4448551e229a5b85f9961c28f868916186a38830bf2ec3b4c7025aaa5f42f8e10fa18c2c9871761dc659631e231cc50c71b62365f8f72ac344870ed2042b27a9621ee648384ed1aa4d4b51771b65e8c88f72cea9abe17e3d43f8b38e223c8f9950d264c789470f52dc7088b1662822a8811524e41a8409da21c518a72a63ca1a4bd26258c85068b3a05731c2bcf317632c988c31b64ec2a47f0b314c2a95f17e2146491b5544784d1aa1c2518450d21865e8f13022c46299a0f74d4368931561bc9b8cd1a217e628a323e29c2691b16e3c4c1)
(br 67
(k 8 41 0x6b19e23e7b8aa9961969c8f10fa614b893b2623247a89b8f33129a89918216232c66abe1c22cc6492a1c2334a707f1522d82c4af25c33c5d09d9623ccb71351a23d55316f19e4d5650b519e2a4bb0148ae7043689929a2841e88511e24c5689719247c589312fc33428c4b96e19a548bb0a11fc3c87697e236539b62622dec4822aa646c568cb0de5ac36d5f11b1b65f88f9462ec9d88daca2dcab16e6d98d2ee60c378e12762444a85f12646c3d98526632c2e99d0ca3244c88516225c53953096654458a13261d4558f71462bcb28ad26e3c541)
(br 175
(k 9 30 0x46cc531cdb1864886197a17ac88a38bd6643c46aaca1ea4488d9262c63148b2e2142c08789da1e29d818a5e89556c1555523ec583c8aa8f518e61c6887d25cc08e12a4549863dcac8d5102614b88890c554cc08ac97a1525b8a11621da63ace0973d4549060de3c454ced304614689352b42dc2ce4b95b2ae5ecb19b62364986b60c3d44dcd51da428ad8a6aaa47cb399211e20cc185d18e2c4488851822767b97e1e23b4344e15dc15a2fd4d18e3b56b06347d354768a90a6a6e5f8b1962186628c114d59430c890830fe5e85090a22e59d770c522c354ad0db2042b57123e5d8768a99b637e314c59aa3243a88513722c344ad2762f48f87698608b4dd810f751c5bcc10f75c45bd650e15ac3b51b1e261cab03f98f2fcc085d17a3043b4d5070aa69a8c92ca5ac559712d41ec2e9590c67a470461a9a1da2fcc113b2ec4dda910a6045a8d51922c44dcad13b59cc38abaa647cb299a26a2ae214b518a2ecb189ab1622cac89a9625c4e685d23e1866a8c11a2594cb)
(br 71
(k 9 56 0xed1ea1143283739a64caa867302184d38f316a694d58853ce5ac8f9312de51cb187d0626bc638550ee17e244db1a24dc6a89931a3dc3c43cc6daaa5b8a38c7164448a38b5ace47cb29310aaa68b38f320428d1b09702b8beb324c4bf62456cbd1e226a17e4d4e08d251cc10bf5ac33c7d18e19e498518ee6945a8b72664dca90d50b51f4788c52c42fc688ed1525787695731e1b4ad8a31e22aa6299a1da0bf3b5552e247c3dc4f0d51c44d5590ee1ee9b8c30d512c5786a9313143a8669621554ed470d5264314910f72f4498c708346cb30971aa2769a95a2c665cd59a52de154c39a711646ce79470fa5ac3188517a4dc378971ea2c4ad93315e28c664d55041b44d4b51da0e4cf8652822b4194810c22143b8db12e3145e9c219a25c568c12822f45a8b12665383c56709747c1b555322194358552b655c5f8bd1463b4988589521dc554c50bf1e2668c31824a8cd89b98e3a66d8830d126a51c458ad26e4cd5b1122f63086dae20ee3693119a194194af0f75ac3d4b51351e69d825cdb0c23c4570c715e4989a8c529ab285ed9516a20c9996529c12eb18d62de8d8788ed30c2a47aa823d8668a72663842b4ed26a224c38991462a4ad8ab88b236628c31824dd5306198e3c4ca8b729a2d45886115a4dc53419e5a99532620cf498d1122055533451c670b51623b4850db18e4b86695e5045f9332841c25786daea5ac4e5410e12143b87d0d5224dd99318a75c6251b0c5284504a71311ec7898730247c2dcbd16a2b417d530c5116618ac91f28c282549531e6b896511f28e54cc115325cab)
(br 102
(k 8 47 0x36259caf3548317e2665b8b51021466185a98e17ee086aa6e1aabb9930bf106ba8f48aa1aa2fc7913317f6258b1921a233c4b0da46d5513761c106a68d10e13548b0cf16a1e46487997e7743cdcd10231d630e12ced48638ba1862fd8117a47c5d9311b60891b6708cf0af3dc8f8c329c58c6a8b7146134649912361b42dd992ee55c5fab20ed1a2708db1143441e4bf19b20cbb851112734408d523e46c328a71a429c6896228e344418db26233d5302894d3842dca7162428679371560a4448f315e5dc5893b2365085f85d16e344e6ae213159cf10aa9da18e5093b56c2a6708d50b556ccb0db16e29cc10e11553b4c50c916e1e45095a2a653565)
(br 96
(k 5 28 0x2763c4c52625bcb595928e2bc8d9631963cc998999aa5944287b97a6345a8a712a2b4bb89116e2c49b8d1)
(br 178
(k 6 30 0x36c6288312a644ab86d3022bc14e679394d4bb89aade2724d58f13b2ac33cbb1352043c5d517e2245889a96a1e2638cb15b1543dc789a51e48d9411aa1aaa687990a2fa35589)
(br 94
(k 7 30 0x1a2678cda3e4c4c1862ace19e34868ae25ec3c49906b5bc315470d15ac314450c30c6578408a12cc285770c918e658832c62ec5aca696e1ea3dc63a821a25a85a8bb0f52dc8914d186504ab1bd26a3853b1591794e43c54d16a2ac3849b91b50491137214156628f12a430c678c51964d44891b0ba2aea08b70a928cbf)
(br 95
(k 8 41 0x5d9832a46394d31619cc09e90de354ed07f0bb33d7d1352bc258f70a93444d44baf20a93b597068a9ad38548288feca86794e0e6cc86899920c1aa7a96218b4d4290ed099625711351336a4c913532c2aeaa9350fe33c5d99918e4dc810ed2d45549b8ab0db18414876ace65c6890a0993557703f8c225d410db2fa3dd5905f1524885d0813da604b79cd15653489059a9a25c658891062acad14d2dc3b46187f23e214bb8b717632c3c975282604a30b72844c51b)
(br 93
(k 6 20 0x3dc3b48d9b6315371ee6a4d996332259c8f89aa62b786499e2b65685690a5c44ccb30ada6a658548a115aa087696a27653881)
(br 83
(k 6 25 0x15636c33cc503d2444c89733a69431d372662b4788d116e22c6587aab246c32c850f720c648709332bc2bd470ba4ec3dcb5)
(k 9 50 0xed1313c4708d1192166418598d128c3442ccf56743b59507a56c1927095a152a38a10a31223c4599e534e5bc1a9c73524dc5896b0fa7a49a9871a2164288c92ee1664a98a0f533c9891b15b3566547995763c930f72d631498b0618e28c7a8c9106658d89392621a2a6870996224788ad9374d42aa998d116246d6b1520c938454b1a1793b4a3b26578284f50cb3b47b8709a23144d4ad0f75ad890f50cb1c2a685537a0d46d89130a51c8d9670f128c62ab228c4997f1e4448b330e6a4e38af0ee1ccbb98934e654269591ee734d296b0a220cc29331a2324c68f1196604489833d22c42bd35644054b2236c6a9daaa98326e2853b0344f715e6058d1ea5a87083cd571c21ec329462c47b8f52621da6581b4a336c654384cf20c2ea629470e132d7718d3444ec38493162c1850a6e694acafa19e3b46886d89319262ae20a30fe7a8b51da0a912a7698a65448883112284569320cf4d404a5198a1fc4493326236c24cc713229a488c90ad254bb9830c52a424d371743c45a8b126e60c26a509ee2aa3c4550f1644488c92b21351f49515534461b320a332c6a8ad1623dc7a9311b64ec2e99514230c78a820f25542cce13021526489914218c589310ba36c418ad1961521fc8b2b25c45aac60e14d43c86598a1da5085b0af254568630ed31c2a5412761522e8acae22823f931062ca3122629b618e3543466d95b2e23fb2e4b86a86a8b34d47b8b50e12b48507b825cdb3d49987b8f24dc2aa9a2a4be931146166788f32ee1ea4d4ad3222765a8a10ad3142b5712dc5645655319e146a38f135226a98899b1624c2dc7514d2149b83aa8222c7b9810f72cc2cd910fe284be83dc67ade3ccdd91b046568788a930c0f6458d11960342886b30e094799af07b254508b330624c4c8d515a6289b876aa6b88999d7306804c99b133e3cc418b30ea5f4b88cf23632c98ad62665649ca762d4ab)))))))))))))))
(br 178
(br 104
(k 9 56 0x5a93b35a7b4e686f116144498973ea9c97b0b66d43b87b2e625c61871326628db0325e43a8f71bd5f4dc8b196e6542f5712b216acc8aab0a16aec89d89c9e61a4b897d3c21246d9ab3525ccb1b1a0b5234ad9b13521d4489122f62dd4d0a30944e4bd92a17e6485b8db57c58cb13d4ea8850b30713d41f4b73542dc5f99a0a70da04ade961066c8d4e4b98d7634589ea754428d52fa3346497122e5dd8b15716ec88449c52b62faab95f5a4025234bda7260c5a97d2be6b4bb99316e29c1b5591ed5cc2349d8d72ee6dcd6973634b88c6b2237ab08b3963324ea86310a6ac6a96961c0469a967d6d2f6254f504a2da5a85139a29c7b9971ad814c6849abe1d46d97d3aa21458b1e18a1aaaa9692b658458ad62b2658ab9721694ecab0479aa57c678b51466085858d0bd2d43dcb915964cbe9d537a214128b316232cda8ab34c6f45a8a32b2d287a8c696e2d4cd8c136a114d888512e2ac5c8b10a232c3e96354c5342e5672bc234e70579e23145c9691926d42e8cd23e5fc2a98f34a28cb99591565dca98a7574b78c7)
(br 115
(k 8 49 0xc79a617a589db2f614441a1719233cd293b0fa7ec6083f8cf2e4398570b91aab786197e114aa9ad0ee1e4389770cfa622094e55b2aa5bc5c96a0ad8651225e97d4e57908f17263cbab2617535e5a86b93611c319d90822544184936a674309f50b21d461931102c489c86baa6b98ba89897a5382345c8d555c5197d2b26d4618a705f35cbc97735a554ed8773565cc5fb22139362ad9762aa2ea5a93124c2f49d95e27634cb313b2b6c28adb162a65ba6a3325756315d654c185bace50455cb398d5342aeaa97716ab4961)
(br 102
(k 8 37 0x2ddab34cae86db12154d2857b0e64455c5b2fa60417a6aafe5d46785b94d2c4b88ab0ae97eaf8aab9a2c62f6b4aee2bead87898a1e256cc89952e20e45f97732660c3d8af2ea2aca315d13656c6d8753de314d28aeabe2acd89772fe46cc109b54c1b6a6a3e29a3c57305ea9a65836c7ba62644dd9970f6314ac885166654438bb3325f4c19172ba6246597517e2bcbb94e0f3554a99ad2d42fe354c49eab08a6b520d3694c487bae26b8554c4a9ac78c7153102b687a54d5bc354b9)
(br 96
(k 7 35 0x2ba2dc5e96d2aa6a97d276314799ad2b206f1165a9465745bcbb36a35e3dc9d97d2f44ecb70f32ac3dcad8b554c57d770beab6694acaea0d32d4254f321c54c98b0219e648ab8f72b65bcbf0d329c1ee9caf22a657d7313b1a659a6a46c57459ac626a5c8b3865ab6578468af1345dcbd97f5a48f961)
(br 166
(k 7 27 0x5e8679a6b38b391abd9a90ea57c272deada15ed589c95f2ac4e4afab61646355516d3544c4bd8950d4aa63c4b393914667cb59b715ec6b0a1542f47b9f535e5fcf08a7192262abaf237a3559516f33e57cc396b34656cde98332a2bc4e4a31e2c084a90a2da614c71b1584ae9892d22aeea9a5)
(br 66
(k 7 29 0x2beae9aa1ee5e96d14e7b96a0b617d8f0f15ccbc8b79721323dc29cf128c5b4ea8972ea1e2adb221313cdd90f11b328ccb13b2cc1327baee19267c4b8691ee2ccb105b4f12f4871392de5d8b796d61456caf0f12553523e2aa1e657ace584f29632365a422941)
(br 176
(k 7 39 0x1362dc4a9ad2b23546487914e554459731566ac5185d15f5c43b26986a992bd8c53d411f504d30ea694d59662aa504adb1e34a276bd95e2b3088d2af22b6ca8d6ada5ac2f5530c56444e57518d604504b6b0a0cf5057d1ad2aeb79d518e73444989)
(br 87
(k 7 30 0x9d98ab3aba1ae7a8d317226ad8849b5e0c54e48b19d6545758511f6cc3ddb92e264c9889caaa5a43667aa820d54ecb711b06d4d4d29a935e22c5c8b75b42f47989535a5a86a9691eac687a9961a61eaad86d0ea2e487067a6a28c588b92d2638b4b221a65749ab022acbe96f)
(br 85
(k 6 32 0x1735553533a67c649310f74ecfa897302262449d534621c6589d96a314c395d1533c42a67a8cf23e518c70989ea589752820915bcaeab22dec18b7afa5ac1a6af96f5dc598f3)
(br 77
(k 9 51 0x574589692c622c7b95f27261434d971415d456ca0b72262d7898b660b1ad2a0b162ae65c8f8590e22ecb49ad2361dc5f59930a1b69db7a1313dd7f13563447d930a09aa5a5550bd28c57c2355533226aad9851391a6be9b52d42f4a09692c661cd68d296a4ecc6ae21461eebf91f60409211aada6a5543ca6a4bf99734646b5e3dafa8591392ecc99711397144d581196282c18bfb162821b69a9464023083d5392826b4b91413245058519d64498ada2ba2d4ab8d55e5af2fa2e2c689317165cee8b90bf76c4e4830bf7ecdd8bb08a62cc99312c673c8d9d11572aa174eeb322aeda8aab3a2dadc86abaa7d42d4872be104c888134a764eb89523e32cba96930a5758915716d1572f4c29ea664ec8510f11042d5d113575c4d5b30d762c2a931079554104931556bcd29930db47c67cc32be25428c5b35a264648bb06dab64c45caba26a65851b220f14d5750f12fab48ba95d5c4c507aa825b49cb2a1465d434cdb11e5a44d4b916aa98b68bcaae5d46b91f1d7614555910d56543d56919264cbe9812baac89c86da6a234d69890b6654b191b32667c6a8f727657c254b69d5554b486999216d3d4a30fa2be5d89895b23e6758713b0d34e5830f55f57b1412b23dc3dd3b2a61226d86b946282be8b92dc26a5c95330e7bc2d9950989ea54ca33aa1cc8d8bb16e5a4d28f111a172a093b29c3549c82ba6a2e4649952ba14155d830d61dce79ad16e5a4c28a318762c5d93b0d55ecb307a8589aa2f4bd861172604354b30c5564e7989326282cb858abe255570d3324d69a52365d45b56323e6545d9a930e574b498513154c54ca08db2dcc5ade17a354a08b52fa554c7)
(br 67
(k 8 46 0xc79770e685cc09c53f623c4a9af0d65acec8adaea0f2be84a8ea2d67b9550cf17e6483d55764c105830fa25c8f82d55b57c116adb4a2b6d58afb5a05b35d1b27609928c4888936c2ec6b8f10cb5b4a0ae21ee1e246c7b9671a6554b69ea5048fb221a636cba97d26abc85e858a6a5d459ae62da1bc1e29a9eac48554f5302c282c42f4b6a827aade2724ec3255f2dc5b5951b926a25caf97907646c9d9730f206c499b12e220c8f9311621f4c298935a35c35ca316e5c82e5351961f48f8b72ea538cbad226a4e4f49ad4321dc409ff0e25b4645891392e4bc8625396644d4930bd6d41f571167272c29b10f25644b96932a5d48f95b54c4ec4c4bd754b195d)
(br 83
(k 6 32 0xd32a62ea788cb30c448833aa186598930c61fc5a8f331e2dcf788b0ba62c4e4b6ac62aea08acb4a1b64a8a9ad2196bb8c723623e3d87d1412ec146555354ec4ed5d)
(br 183
(k 7 27 0x3c45ea62504aa8f31922c65d8c718a19f3d4a0ada36658cb318d6941a6a0afa13158dab32a6b45ac58b3a26abd8c49532ce58ce68bb1665f5811631b12fa98b5226a5c95d0b6ac659d830b19a6bb83d56762c5b4c58bb57c55d59)
(br 190
(k 6 35 0x15b28cdb33e33ec49fd196644e99770c29a85ec0a5e55735a68cd58bb30a2dcb99752ce58c58d413164c4ac91b17b26a5b5a51bd26a5c8b3b1a2b257d691b347c1b5810d31e23dd5d)
(br 81
(k 7 43 0x3142ae6287b96a9a9b134a4ecc199107b3220b5162789ea184248c912e694348550fa6b41291b2343149918347cec89ab0a5d46d9392a65fcf50c563cda9730c5754c19870fa614d591f01a6945d8f72ea1ec3a9d9262264c08b51261843dc970aa3248d97a1314ec35d352cc2c48d8bd2dc4c459ad20f13155d0d70479e26292a26abb81b42d440a727a97e2d23722fd352e455c5e8f731c2dd41)
(br 189
(k 7 33 0x6299e354589352aa1ea3e8ababe5ccc79751b62ba34cc917567c0d32f4f52fc63859ccf2aa254f30b19aa2c5890995c4625d513b604e283bb061aa57595046c8d554c1b5627623eafb4a1aa4d4b90c71352f5b9098b1a54c3d5551e66d4cf8bb2d44c4aeb0a06da6a54c915b4b485a5551a66a45c86aaae5b5770264f54e55b)
(k 9 46 0x59c3dc26246b3a58817e7a9674e4bb1573242f4bfb8a1764e43d5352e465d1f15b5a42c456d975042ceaebaa362d68ad883126664b49412ce57c5f91f0de282c79162ba2ba9ab020b14d5730f5162a98aeb2a2824e42e4990ce324399d930254cd69af0fac583d2b391f332ab95f2a6694d59632365a4c5b661aa504b38e26e42ed550abace554649ab167574639ad3aa17cc391f316694b49952c654ca097363454ca08c52762c4988f33521d49a89aaba2aa1a67b97e2a64d56b1532364786495d30c6b4ae91f3d254c9cb2a1672f58107aaaa47d690cea62c396e1ee1aa58c8d2ba47c659b93021d4b98af8ae96e4d4bd0d315559c6db361722d26a8d76ac2442be6997258d5b05b9ea4d49c8b92b6c58598db1ee3785f8b71b62cc8f98a11a4d49c9621aa638ce95d2fe5cce69d53d24e59513554c9713509ab1a54cf518a56c3c455c9aab647ca097a2b2658c6ace26ac09731535d463879644554554d51353d4d998b08d2e4a98c716e1d46d91f2d24c4b99b53626458914107b9662e4419872fe1e4b49892beab98b35a6bc57d632361c4b98b72aa654a98752bab883c5351a62ce5e89dae26946354113531a554b70bd5a4272698e626a35c970f532c5d5b513517a5d85eb021352344c9e613b26ae6ab61eaca87918a2e4b50f11ee59cd28bb16e2d2de9712b258cd688f9675757915d1414e4c08792fe6b4a99313622c4af878a6ac286989335c618b30b1204638c5139564625b5093162fd849c2e1e41d58723e5e55736657cb391b2c6504625710679223088daee272bf835d395cc6a5830ad9e23dc309af30e1e4409717549882cc6191f0c22cebf9221f4cb040b7604a5e8be1772c4ddb260b34e5ab0b12c6d685985a9ea1eab19762c6272cf98938a282c6b160f52c5530f56546d84d53917a5b87a87a9aa2cc659916044d4b1b0a2721669a97217e25c65963324664ac87d6956d)))))))))))))))))
(br 77
(br 88
(br 96
(k 4 11 0x15f35d5715abe9932a62545b8a318a22c538af)
(br 157
(k 5 10 0x26615b5a4b1afa16a73b0657c5a87d15263c499330aa2ed39)
(br 70
(k 7 35 0xf35648f8bf33223e788f71e613a478b1b162b2a98a6b1a2643b8a396a3243c95f1762aea082454d126314afad26b8a0b261022362896e29c3367a8b723e3cc3b8bb362264b31330da51834d472fe1f4d99b53624c44797132661c535412bc5a4951354dc5597b1b129ab78698b539c0f14d4d322c568e1)
(br 100
(k 7 37 0x1ae9aa662bc698971aa1444cc3d47561426634d6d2ac4d4ab946114598a6a3e2f2b185ecf54c42a6a3b2e19ac88a68a695eb48b6ae21523c4998f321c2a58d0cd30c1b66694e1ae5b86697216e498a69761a64a89a8af39c6284d4e72b43d51b0579e64d47394228e57d9304a9aa39c518455043546297e26a26a4a93a30a4d4b5)
(br 92
(k 5 15 0x314418770f2b694136c9a9ea2fc578bb2361aa69832d3512a4e939)
(br 184
(k 5 21 0x1470fa7aa6a46cb496328262422ccd1535bc4d4ab1663c4f687915a2ec63cd30f71b49b8ab8db31273933)
(br 91
(k 6 23 0x3c4cb13335c7097b1b63dc4996323e4c4354af14e1eaa38f31531ea6685357b28e598a396a26a508a32721ea6283d49d2fc28d1b)
(br 177
(k 6 34 0x5a4508b50f27a8e11311b4c88a90db5fc3b8ad13134c5fc7aade29ac687a94e2da418a09762825f9b10a6a8ead88715b39c1ea989962fa4c86abd232e46d5f1b12fabc8a6b0a0da78959272314cc937)
(br 73
(k 6 28 0xaa3c47a85a9a61f44896928275cc49cf1e647c398e71322b4368a69aa29c34cc52622ac5786a94d51c64c950d52cc5491b)
(br 201
(k 6 30 0x1315f49a8b6abe1c4659851e229cd29b1157504c58b508f3849b8219ce2de2b88f92a1ea5687a90e2d25586d2662bc4c51b14126421cd31762be9c8f3)
(br 102
(k 7 31 0x54d9751ca98b4b2e6d88f9aa15e358cbb161545d4a114723e28e989535ec2848707b9521ac6d0d72cc32d1b07913454d8d0823c49b835465384104ba9a6147354ad1a30a13d4c30d72ec3d45fd4715b2fe6dabe1ea20c789462b25b4a9b221aa2b5e91532be6c4b507914462999)
(br 64
(k 6 28 0x26a57c5f98735cbd87355c73865bfa2daf49ad0bf4cc36c8f1562daa087ab161e24a85f88a1969c8d8a361ce5786d0ad34c3dcbb2d23cc9b8b3)
(br 141
(k 5 17 0x314b48d328262cc38a71062accb98d0f22d45088716628e36931)
(br 81
(k 7 37 0x19b2a65e86f09a23d5b13729cbd8a90e61ea488bd8d62723287aba60c536d8b0e1104788709e9272244e706d9eac4863d7d2644486d8a229a388f317d33e0de738bd1ee5a83f99618a56870b1a47c3d4315354c44d58308f23e4387aad220c578bb0b5504a38b3)
(br 84
(k 6 28 0x4e499afe384738338fe3dccf8b31e62b63b89bb1a0fe5d8a9af60ea4486295e20c5591f14d4c43886954d2720049d04598a3d59105ea9aa385357d26454c8f0f521c4a941)
(k 9 50 0x17f1963de1355356d0e22f2c486d1c234ca08830826147f07d2bc36caba3e26e4a87394e23e5f869a6205522ce59af3ae2b4ab8db1c24782453565c15a2fd376b44c43a9561a64385fb6a015b16348a734a18c3d8991e66c42b8ab97e754eb9b53126ec478d715a6148f86989997a13cfd88b95a31ee58b497e0f52f4951cb78cc891f1b655cc1ab621c6b1cb2ae3843b8ab30a7fc3d87a9221c4d88ad32e47cc388f2cc176999571172d2578a73062fe378710ee254e59cf31a36c989971ee6b45598f15a21c3d4b323e4b85f834d6f4d4478871b6af81ee39cbd3546d95b1a61e5470b333229c14d1666aa8e4d4998ea2fcaf9a909a9a6ab86d91e2dac889bbba13c3e98d33a4c44191f5ec34c5d8d71964cc4dce12d25084d4d338e13734d9132e21c539472b2254989b53165fc3eaa62be51c2b55b1ce1a64385126e2cc2b4e1156264659863221ae5088b0f514455dd71e62a62286a89e2a620832b3217e2e86aaf626a3885f9061aa114368f218c30cab15715aaf8458fa26a5b4cb09b95b33ae090e1963b84cd4d2ec2842fd332bc55cb69b626e5349507b96d12ab7a822ae8f86aa8e4c49d0b69915fc5d98d16621c478f11a61dd390af17a2cc7991f0af34c2a8ad28e628af8bd33e6243a8bf17970448823cd73dceb9d32620775b47d10629c6584d55760c3d58b16d6b45d5a508b0ea628952d247c5785ea8e2daa083a9563825d9b51e6264b509d1e234ce9a9a5e4c4a6a65c74ce738a694f487936a4e42f2b795a2dec39fd28e7548f856d7f0ba5bc2fce763c56da307720c3e873966336438699321c42b61dccda6a478f308a26a2889c95e56456d850db6b4624adabe1ea558adbb615e3c46995936a658739761964e4ad96a2fec58788f716ab489aa6226abd84ea826357d))))))))))))))))
(br 115
(br 86
(k 6 34 0x1666a8d31311fc28c8b3122ec4c48d1021aa4c8b92f21da619c11835b49d851851a6ac886494220c9c97d0fa21c1184391e10e4d571031946c38578538c62cc270a354c3b59713158c23c930a32445b843)
(br 87
(k 8 45 0x1d446a6a4ecba9952826ccda9aa3b42fc270bf624504b919f20cc09390acade7acd988338e5d4a0b1a29a38873095386ea864b621f4574b09390d5624d487331a26ab78750e20e6baaf60d22fc431595b470cd70ed6442ec64885554122df93b2aa17c64863086184cc8713526bcc488b51c2e4890d2ab2504810fd937352ae8230e604eb78248ea584d89b31ae504c688b2640b235c5986333225cca82331a584c087d354218359323d83287917e4789a94212a5bc3556d28e5a856d5d1da51cb49461591ac3a8aea6a3b45182f56f5e42f44311e1c4448a116a4e46b96d64c37e4ecacaf62b2b78ae9ae2762197f31a08c508b535e1f44e5830e264c2b2324d551c4e49716f5843a8b92744e4a39693264985754d3067dcda9af1425ecd8961126264c493161c2f2554d51ae2b2b096d11e14ca098b12661cdf9b32dc5b49a8d329c26a9d9415c4be8a9)
(br 201
(k 6 28 0x1864c4cd8430d62a6c597b3a6146b091e2dec393b0e21aa5b95508f2640d8930ed4e46497f06e29c4a87d16a60c5d8d7)
(br 91
(k 6 29 0x1dd6f1926ec06cedac651c2f8d706e284be9710c22044c97512e30c9c839126584c39412d22e461ca71462ec35553)
(br 81
(k 7 41 0x28e768769da65c1c8691166949d94736d7f0e216cc396111263c2e4632aa71c358953a61da5843897e31e488254a950423c7706511e3e85cb120c313a768de2cc7085f96a16a2fe6d98b3b6249590c94dc5ed8319726423c870ed2342fcbb1353c42fcd7)
(br 90
(k 6 36 0x493027acc28531ae504c48b905226a9d85b12e61c2a87b18610c538991524c49c8931a61dc7097d2e21d4a38f119254c3e8a10ed16f54c87)
(k 9 45 0xbd96d30221c54c732f4c955c9b9a73162044b854b0a704d6a6a6a4ea87893569436d8f06117a9c82b9221acce95d09623c2d810cbaade698ae8a135c34c491c216f385590db51c22e12cd33545546b9790d61aac287927217e26aad89aaba1aa4e5555fc2b2d9b163cc30c7113525d7f3b53542e754c89fb3da70cc299d31669cc695b5b430c2fd7f17c2fc510c91524084e4bf1521d4850fa17a2848f0bf5042fc730649593169a8851aaa98768db29c3b4610cb9424dc2f8752442f4b68610922daa985f12e4dc871e20d63549c86310a21ce10c31ae2d93a0c31222042a8873b58917f05b0aa916ba8912de7cc0b86b312574a69da21d6101bcd510e30cc48479524e96d2721d43d85536a0dc4b9d328e54c082abaea3c42d86dae2192ac9a91a6384988d708a505950d51dc354b797f32e624988a712e385830b79a62fc99017c9daba6a8d728e6bc389cd31266c2d85527222c708850d721c7885e9a62544b87513229cb887d2a646826a6d96f56cb19b139e504ba9d53664ecca87731a6bcda9ad10a4c43c8c914e264b898f3ae584c1b0e17a17a22cbf28e0f2d89751a621c309392c2204768438ea75c9887b10a284ea8910ee61c548c911e598ab89d2f22eaa99870ce17e56d8f35a6943994131626a9d8549061a6cb8438ee20434ca70ed5c42a46999735e74c309b9262204b893906e29ce790a19d275951316d43b46a91213ab1834ead942c4864a8e152b084d49d2544d5a912e16c469833622cc4c9720a12fc931351353544096d1ae244354891721aaa0845baa5849c8d316f2b24c8b7b061aac498f0491ae468c330e284598971265d834cf29b12c26ccc899b163564469d32f4504bb2762bac481acbd38434d530bb2046188717224c5398732e35c509315a426aad9b3166584c499d33e6543b87135a1ac2d89a9423c4ac8932d2264c69311354ecc184911a4dca38e10c35557d)))))))
(br 92
(br 91
(k 5 14 0x668b6a39ea54cd51262bab18b327229c4e8a112e1ec408a3)
(br 78
(k 7 47 0x4d4bf19a2a6b78c4b4a184489930aa18ceb9ad2ba63c0a8730cd284448478bf28c585871894c40f2768ee2625398323e3dc5b4b08910a2a38c10f52142685e8ed12232d4113531c3353300125c2d8c90cd2824a9b10f3314504bb1264dc5988d16a2b48d8af)
(br 73
(k 6 29 0x1352762555b26a30ab18c3abe55c51c3f98b1545a91b3545e5391861aa4489aae245c3d4610f71dc3d48714207abe93114e2cc638a90f630462953)
(br 76
(k 6 32 0x618f71aa2bab093b2fe1ec2f85b1561ccc28911762d45785d07f2baa08850f70be468a08b51821f86a9351ee4a8509062ba44876a621761047687a2825389aaa66c436cc723626a568b3)
(br 99
(k 6 37 0x63d5b4e4519d12c674c449b507e0544a98317d1068f8b51422cc538bb2c2154b79332e20f4d69b12d22fc30d4119a4dc988ad15e3044b8c9)
(br 81
(k 7 49 0x3d49c9b511210422d911521b46b57d3966c4e79972d218ca09b62fa2c85719a0e4334bd15b614ca9890e62449882e8f5282508f30cb2fc4b88f88f0b261c3d89138e204772760f2625610ab9b64185f96d18a1b42c8773266b466853a8e25d832362629989516d26a428668b61866086596a23e568b326e2ec7b8af)
(br 83
(k 6 35 0xc48213b42c8850c63243246299a10455c3d8c264c3b851cf520c1eda52ba61c459cb2623ccdb1824dc488bf0db6149d8ad0ed23434c42a8216c6193312e3dc5d8af)
(k 9 45 0x6a9b61526a85d19a7a91e6ecbf9932664dc5a8c951cea9310bf4d45853b02f97e468a38b628e6cc468892fe4dcf70cd1563089db0e1911866da7218a3186182f9b63b84e4db20c4d4950cd2b423e5f898a76185830d51ee5f4628ed25c3b51b13b135354ba95e0fec5836c5d07e6ecab8b51e62acca8c5a6e62411c8d22e2bc318c90db64c549330ea16c4a9312362b49da8211a3543a935272154af84b82a18c5597f15e5e45e85b12a4c48d9330c26c4548b6ad24ec5690a2720a95b4baa823dc418ab32658d8513515660861876a825d81148fa8e4dc628649da2825f82397a1a6b19a31475fcf2876b166140fe57a76316af8e6af22824186992e2c66087995a11e2d8769861343dc890c21865d9391024c42ec56a6a26abeaba16d3347b9833161849d9660db3d434c674cd11a1dc2d91e4dc34d791922ec3b53b0f518c4b93130a60c42855cd34d48d95d12a2cc334c12664385d8b50c616a438cd3263048f8af1126b45599616f0ab0c2478830a61dcc9854b822aea09b632c1a608f34c13b1eb690e1aad88ad92a6149b9d331657c9c84a9b54d42a476afe16a988c115a61cae86311a25d53076aea1da9a8b4aba324bf85e8fe7a43b60b13914454c630db20c4e48b0ee4ec3b4c10e625c7b9831395049986696a1a6598bb0cd234578852840ea4e436d470c625cc987aaae6546cd53135234bfada4c45a9330b6314768951427449d9373621dc8d8af1762b44d4c10d311aae8c31664886d84dc750c24e4f51752846585aa820e41885e91206e7986db2a5bc07f36ced142ae866be61b69a823ced1040dabc88f26e4085a8db61436c7a9533221b4c28732de204798553e6104a08bd14210e9a9521da1ea2a48f91e4883f9560fe2bebd8ce0f51b64390a1123357f0f360c3185e8d52bc4dc2f4af2341b4438ee1a68d85796619a999310872b447c3f92a2ae4185092e4ec7b))))))))
(br 86
(k 9 70 0x16f1858f33e104b19575a4358bd3ae16c62c6916d57c23d910f74d423c4306691e149d10d51cc335c13620af2555b0d51ea3dc5503a9c2c482bc813c430c79a6611e2542f47b1023281288f0d2204708ab07e1a6c79350e60aa648be11ecb847ba615e655790b32be4987b8b31dc3851f0f54e45e4408c927423e7bb0a1c230d7f0f712ac686986904a26a619522be23e7b8e20f351d931061371c2334d32842551b0952da5e42f98d30a66c9c8791bb3cc9a8c917417951c7095f3543591f2b62745088315e1cc2187090246c8b0c32643dc5fd5d15257c9c99734662cad89b92a264ca99126a0ec3884307e1ac8b8c92365e58307b9663e8b68ae8cd3c48f98e0c328eb689bad24e4b516d16a31c618770771ec2f5852b645cbf8f315e2cc8d95d0fa2844c92203797a2ccf72be10cbe85a87730cad91a07b3349a96d2f22645e8692ba98851ccd0b48f2479c117a61c418771262649c8a13222d49a89132e2743e97f54c5d41fcf55043cc57d750c22c651cf70fa5f45085b2ae1dc9884323665ca98c73264b82e9830f7234498990b331c25d333262843e8831022a4bb0cd3460a49c8671c21ec4986917a65c4c8f12362ecbc8c71225043cc6d116538788f716a3cc4c9351753257109899a1f42086b0b5192a9855076244339710a12cc4b88f30a64c1488b14e2a43c9792722ec348bd282428708c33b4628ad8cd11a5049b8f728c3344a86f2e25e44988d262318348c1a826441a5351ea34cb18d50861dc3d8ab186658328cd1ee2365986737623c3c85531e5c43599133a214b494130665c2cc9517a25c5383f8e128c5d9311e23d44690e17a2ec5a9973221aabc88f9ea31c788cb0ee504628a70c221cb707f19a60c578ed2f2384558a70ba2dcca8632e221c3cd5b4ec3b4c1)
(br 81
(br 155
(k 6 42 0xbf97b2c271cd38910f270c649d530e7dcce98b3b66b45389d0c264cfd9830ba18cc081b2661ec4a8b70692bc3f83fb2e20ca088910a3dcc287127254c4d4a9)
(br 95
(k 6 24 0xad98a0ce4691a46aae30ccd1792f42f83c95722c5987688d2f29884cb0a1da4187691219a4286694e1325d8910c311a55d7b0ae93a20cbe8c14ec1926697b25416ac7b5a2dc1e6adab246c638f7)
(br 93
(k 2 1 0x7994d)
(br 96
(k 5 20 0xb536cbf8a74d4418cd0aa234ac8a918a2dc4a86b1663dc7989918e324234af)
(br 87
(k 7 37 0x8d1ecf351c2c9390d74d4214c8a760b232459b161e6c98708629dab0859b0e0be238a38ed5342cc8f30a2b617c950ee1da3486bab20e635c449932c211c379061da488530e246c234f50d629c8f8f70a119a638ad8ed1f432499147504504cb0f522c5e8b7)
(br 91
(k 2 2 0x36c8f935)
(br 193
(k 5 24 0x3355728e4cc158470b21dc8d84939e1c4ac98b30a63cd693b071384798de3243dcd710e16d32d41)
(br 65
(k 4 7 0x141322196c49ad2b251c468f7)
(br 100
(k 6 24 0x19b47c548db1c25a55310e1b6ed9c711f67cc786b28e3b4618a38db64c51c632822b246876a3623e598cd9e64ec63987)
(br 201
(k 6 30 0xa38f25ec2654731e614e7a3e3842d8a741674cbf96112e1da6589516a1ac46847b161aecd854ccb21435da51e65643d53b30e4cc7b935)
(br 99
(k 4 8 0x47ca091b0f6254284cd0ed32c998f7)
(br 59
(k 6 27 0x13230c8f8a72c21843188f90a534384a909917446c7b0a94c46cd3b31a152388f711f2d42d49507b3cc30d7b0a9204a082b10e19c4e8b3)
(br 72
(k 6 23 0xbd3b4c32fe29c54d1f0bd17c4488f8f60be2858d0fa4c43988510210aa083a8ba0da388651e223e4cc3e82732c35c990a73cc468b3)
(br 160
(k 3 4 0x7b8db15211e708f3)
(br 76
(k 4 6 0x5e996768d716a16c5993b)
(br 101
(k 6 17 0xa130cf12a4509c273c7a861b1a0c2288768aa65c30da511f1ea3c871027274448b510e23e56c999a52e24d46bb1e1b657561)
(k 9 49 0xf12661e966c3faae51c30e9c99b5ecd68f797554c7fc4b9311ae3dd8f15319f30c8b04d4db2f4870e6186338cd9e61862d86296604baea5e8c55a48f0fe36c47d8706e18cb69a528e1bc1bc270f525c51c5f0bd104c886d91617a43876b1e0e40f8730ce2cc7989e19a142a68b30c321c3b49765456c8f81fd355fca397d19aac85ecc32a647d8b0f532a5ec285356042a43149722d2f43385b09e61c398f119a1d8629692f63c495018575284e39cf2b247c7898132a5a4314cd2622cc7baba17a38e7093319a82ce783f8ce97abf98f1ee3cc3e8b335a51c39859b4a1ee328630e1322209313022542f93a1ae8d89ca7614d1e436ced584534384d723e744a997b0ce22c7b8bd23423ea986db3e2cc2f53b11f5847991b2d26958d0c302d849284c51352345117d29a0f2769352b209c2898d10e2746688d2c24ecca8f71542ea6684ecdb2a57117529a774ff9bb0360dc1582710e61c1c8508921ea3149d32e5846683a90209a308410570ecce8670a26344a9710a935c468f12364ec7b8ba1313b4708508cd314598411e20e467c87336254d28c891a1e2b883d4ed1741bccf8c34d40ca668c208d4d45111f33e4d461cc35ec23c468b363c3cc70a761b6b08f76241c22fe5e98723e5b4799970a25853915d4c49d8b339e4cd8506691f266618669524488f8e21863ccad8f511a1da4483faf61cc2986530e1c44a93b0ba3dcc58bd23e2749885f2d436c1fd9b1ee3349d8f30e62cc998e111621ccb8508e12f64787d12a0de47d5305eaa6c789a85d234334248e112a634b88630ba2347bb121c42f44384eada3c40a87d23e54cad87311a5c4c385f2725a870a360653346d89716a44b320a917f25c408592c273ce99a541651c4e9b63345a99711646c788870d61f43894e1b623c5e91f1ee18c85)))))))))))))))))
(br 91
(br 83
(k 5 27 0x1b6668f710a6344399711f58c9d8bf0bd4c47986daea51cbe8771e246c468bb1821cc3889916a22c2a941)
(br 67
(k 4 9 0x7910aaa8f52664d446c7096a3c4468bb)
(br 93
(k 5 17 0x58d592da1eeaa8d706688f30d3b0c25c45a91b2822047991f27226450931)
(br 70
(k 7 35 0x64d6f5fcf73a624c8f98d3522fcc586aa821ee558504f72144dca3b2e22c3dd331471ae4187313718b5bd3513725c3dd3b0d72dea983d57b2ba1a49a8c12662ac9d88b1f45b5870c228e35c4a91f15610c428930e622c4b93b2bc325610d71dc4c83ca725c44097d0753cc988a1)
(br 90
(k 5 25 0x1ee6a98516f4d48f9390aa054a086b91232c789b52c246c7a8771692f498857b0e6044997d13228450571)
(k 9 48 0x2f6ae9ee4e446c31cab27430c3f2ea2f6599810e12f43844f09d324da8648aa62cc28cb1e26344b87a8f74c451d3706486f5fc5e86b8975a41b14712e1921e2b4abed187a8ae9aacc8708c275cc3836c9b9aa2f4648c707e6d42a8f13ae184c698b37e204599bb23647c6b931272c18205551ee9984e8489aa774eb85519225c7897517a2046b8bf8db54c9ba6a26e1aa35d472bc184449a340e664c1899afe2cc989374ec5b44c53515e4dcd48b6ac261ceb9692664ec2f5756443543855d26623cb18f109d54c3091f26246c9c85510220cc38b318e4dcba8e215e36c558975c45fc314c31e2be86385a4d53dd410d512250458c831e254c4e8612624dcb89161473dc638833b672cd79a33aa664c69ed18b654318810c254c4b9a916647c6d9390d531425cc91e23166b85515546c36d311392fe9d83063dcd5555350f52664ecae9352a63c49b8c723668c458b32621547116f23e54d41254254cf8cd17a6442e91730e0ecd89af11e72c7a88105247c2a8db1220fc628b319258cb89310cb5a4275531e246c9b90a1ee4e461987346384668618914ec5b4b7a6a6ec36d311692145bd3311f26e23d7b0cd26e47c9c9332364ec4a906282be8b488551c26a7b88323e22c9d8715c457d8365c3dc6489518a6fc9b91b0f74d4998649ae5f83555f28e214308af1ae2b2a99260c32544991f2625a4cc88332a5043788b15e15ea38852665c44097d0c24ec7706aaaa4ecb089317e4cc6b8c92e20fc629390ee46c4597d15e4dcc11e61563c45bd3326e3344cc4b8c151c74c47b4626651caf07ba8ebd8b7b961e25fc579334ec334f313b26e9a87096612e988d70f50b49227b97e1022624e9391356146b8f10d55059707b9223d4789793461cccb96d102504c29060ba334555356442049aafa0d53dc5f9262aa309716243dc609321393d45f95d12e46c30963132214658c130e1e4638bd26e3c4a1))))))
(br 93
(br 157
(k 6 28 0x2ba2296904724c6499912e60c5793513513aad8798fe4cc3d4799bf33a4d4b4afe11e6183f8af2f42b6aeb0e26a5a841a366a8998c22aab88468835f4575311bf5049c8a914e11a40887)
(br 84
(k 3 3 0x29a35c488cb)
(br 78
(k 7 34 0x17e9986baba64423c773021ae3c84b98e092bc89bac22b2b189510626631824b0a0924885e8c91e216c338f30e21dc488be11a20caf96362435c930c34e45bca116a32c2345e98d26e3dc4187112635caf0f717e4591f155182988768c226656c5a88921c1151b07a9da5845aafa2be5fc7d0b69933542f8c311632d41189204334a7)
(k 9 40 0x1aa334bf0d20af2c6bd8631da4ccc482d98a089166ae91e266d88832da4d43b44512e2f43b9392345747b8b507e4c8658f7282c987b82917a184b08970aa1dc598c52441acbd96326625431b0e1324dc3f9bf1162445788919a282b487716a4cc5e8be2aab882fd631dabe8665373465fc5e99d3de45c675612daac91b1ae29a15cbd9a72aa3145389112e35ced91b27245ceb9862661922f461ac626a29a76af6409331a619a769b139601c9c91a4c42d8552fa314459c51225843b49914e69cb88d712e6a4d198130e5d4b68c317a46c5b4f13041443c82f8c33dc5f8f33122d4408ed5e4182b19373ae1f4dd8d721c8f8648324d323425cc3081196564990fa19a5e8c39ae22e4396106b8d355569046aaa6259102295d234408690d54d432c990fa154c084b1e2724e591b1ae5844b8bd63c3b45e98e0c34ccb49350fe26438afa0ed554ba88b1864a89b97d58c3b48b86b97d19ab6bde3325645bc9519a5a57f0cd0ed4dd7108d272264b50c317a1f49123e5055b11f2b62245058d17d1a4998c70ee5c4aa87d236604bc8b5262624388c10bf244304a13261aa7b8811da4984786188f3544986a8be18c4c9c30d56cc308d70fe11a254c905f6c43547b97e2aa7686b9021022344788b2fe70ccd0770c92348516f5842faadad22aa3dcb514d47c658618cb21c8dabe0d317e2bc490be5a42bd3107d1e263869a2e2cc304ac9420c757c579695e4504b504a9e616c7a8df95f3dc4e5590ce29c9896916914ea68b311731c64cd72e2aa83b56f21c2fc578ed5f47bd330f716f3545e8a70aa184d99870b626e9995f18e3b4d4af61da408b18d51ae11aaf97f10e284cc86b8c25f42d8550be32c5a8b6ae23145395b236574266608a716a3158933583))))
(br 89
(br 194
(k 6 23 0xb494d2f62deb19a715d2b260d3b3525043d5331593c4354550ed24438461159276504788c92e265c5a8ed61cdd9311521e2be89b92647c5086a9ae2c6b6887)
(br 67
(k 7 34 0x17e38451d8f0f5644508410fa1e415cf33ae31e7b8d18e18ac1eaa692a06c23d1f1264cc558cdb0612a34d5912e12c3347b98229a3b55d0d31a43582f4d35e466c8b0e215931e708d74d43b48516f17e9b88f88f2643b93b)
(br 59
(k 4 7 0x3a9aabd91b27635c498b5)
(br 160
(k 6 19 0x698f10f3384376699ee17eb883b58357423c550ba9aa574798f224cbe8b69020f317a7a9321aec38102b792a2fcaf0d32146385f9922845493b)
(br 76
(k 6 38 0x2aa4dcff84117a634cc9390a230c278893126c45f87aafa22c1f86a8e61aaca9970f5244245632761aa4786b8fa2d44cd710d52142d8479021e28d86a9561ae508c70d524c5482b9d53b434cc5)
(br 72
(k 5 22 0x16d26a3843d4c508d1c2bd98b32e2a430833ac66544291b31231c5a89a9263043888b27617eaa8ed)
(br 99
(k 6 21 0xce47ccd11f2541ecaf1631ccbe8a917e1123dc690ed5c412c5f871274bc82fc4b13a3c88f9695841923a8c223e58c9311f25c6b898a360f2408a1)
(br 80
(k 6 22 0xc3335551a66043c86196a1ee5e8619921ee3e89bab261c3dd1f1354e43b49706f1541ee5e9595743886990a2728d8709261ee3a93b)
(br 78
(k 8 42 0x9d957322124399950566645e9173546b8e9ac63dc8d9390bd8de708378b61ea3cd7909c8de78899b0e19a3dcb19372c2c784ccd70e64e43fa8e2fe2a89b870a6a5f4c098f236624a38f75bc1bcbd95d3124ecbc86ba8ec1813d470f34ec35d332bc07c468f12fa3843547915725c4e563236a681b49d8de2f42a87337646c7a8f125412e258fa3363b53109a91a4981c26a8f2024354f529a3a87a88d17a24ca397b052154bc93b0fa1d4610bf1da5640a44915e08c3c86d23615e498590fe388708712045fc578932c6254c18f70f135c9887d31246c398f61862fc4995217e2aa6690a29a3551f06697e25c7b85fa76558788891aa5a8ab84f12658c7085fb0625cd891f272334c5)
(br 66
(k 6 30 0x2f67993714758c478c13a665cb88c509b9aaac85ecd88b53326aaaa1a69a8ddaae1e62585f9594ec1d47106a892348279161563b4611595e43d5610d54cc26a609261a64b82ad4747c47d870fa3dc9c8a9)
(br 84
(k 5 13 0x34c75224798f98f71ec34caf0d34c4608f10e14ec4587106d23c2a893)
(br 196
(k 8 35 0x6f1a61025f8d4a661fc388b52723062d8f53461ea478b0b0235a4b8f10d34c435d350aa28eba8b09bf2aaca8ab94718a5d41eeb4abab68234af1e26347a88133a1542d9a32ea754c7b7611a1024a8ea2ae60cb08d376c5342548161c62c5f88165c2d57917b1ee3d4b79b12f2584789ad47c116ab9473165bc698f15c43541d49524c384c58ce29a5b4e98933ae25ccb98132a3d40f91f30e254c69db1e238edd867272558305472ae8d8c18799c29d86b8ed1c230991)
(br 56
(k 5 19 0x17e5f892324bd8ac98f3069d84a8ea61c3048f26247c4997d0461ec2a9710c2204698f7)
(br 73
(k 2 1 0xb53dcaf)
(br 48
(k 5 12 0x14d112112b099a15e5e8690cd3043cc6b1561824a87aa760f23387f)
(br 74
(k 7 29 0x19a0dc6f3542b8bf8f63dc1b41fc7b19c34cd70bf1cc3583cd3762c51c34d311375bd6307911a2243691609e4cc690493c40feaa869ac215c628ed3aa2d833a721162c66a98218a55c4ccc125c2fc3d9834ec1ee46b2e0ce2a8b507b30c1bc6b95761c354bd87b47c47cab0d30c351caaa3617f1fc81)
(k 9 44 0x23e4787b9311dabd87f0cd31a5556316d7bcea91717f75ced84dcf70de4c58f15d144384c50cd376cb870be622e60933192266224bf1811475ecbf870a6eac83c8649a64083547f17e1f83cc6a8dec18628c11a428ed688fb3675c4798d376204df9311e27bced8690fa4cc7b8789825787baf20f52de66cc79633a6684cd0d533ac19ef23e3c4cb8c93ae2fd990f715e5bd8704cd7b2da1daa399a5fcae8f30fa61cc68f15c43dc6186f37613cd48c517e9a870a720b26646646f2ea3b4eb97126630c6297d1821825f8810c11a4cb9352f24c59517a6a9bf0b25f4d881f0aa72cae9f30fa1048b9fb34e65cf79d711f63ccc9c93b63c4618e126a0fe5f8abac61823482bae261cc697935c2f42f42f4c35a41f9613063cc609311da47c9c9970aa61ceb8c919c2fa768b18f551c730e11ee30cce9ff2fa654b89790a216cab8691026a49a8f12c64c4c685530e3043999923e4e43e86a91a358bf96f3062fc9b8618d24e44dd610e1634c391f3b607c789ef2ac2fe66835ade2bc98a363362fc5a8af1ee4b82fd3311b266ac87f34614c5789c9e62629a9370791a4398570d619c3e8f722c164305592c258cb895d17107f5757d0cd204398ac8aa5e451d810b625c789310d260c559872729d875cc1b8673cd79a73f658cc088b3465bc2b9371a346ced9cb0bf3ee68c2d9d737e6ec8f8c09e6bd8bd83e17e618971e26343853b1574d4224551614ccbc93118d17eba85e9352aa7b8ab93b61c09a648556542f5396442bc5f9830bf5b4eaa2b22e75c7a8ae94d58cbc8b4ac24e458c66bfe69c4cda91975f48d8970aeaf65a53b16f61c5647d07f3dc2349d8ae986b88aa96d4561ac3996127660c3f90226634dbb044aaa354b49bb3aa5b4b19752364c4b8b2235d8b)))))))))))))))))
(br 87
(br 195
(k 6 25 0x3355b2f6b49c10d5564389d327218e4497d1422b6322585372343349c94135c106234bd3124885e95924c574a097b75c548ac98a26a9d85b595382c686994e1ae5bd7f13b3040e29c96f47c5a993)
(br 157
(k 7 40 0x7b164355990da1aac198d0c22ba428b5081624458a13ea2feac87992e2546083d8d21e6388bfb0a1613cc9115b6042186a8d615d1ac9917f4dc2fc930f71dc6357115626e418a70cd1f43848907b4c4788a917a46ca0939)
(br 69
(k 6 20 0x69ca385fab65643354d0f728e4a8ad92e28e308a38751f4384a731a19a3586297a224264f10cd33e564a086b1129b8a11021dc988a9)
(br 198
(k 6 24 0x46aba5bcd51a63c4f799f139312c98c4b7e5c4d49411555b434ca10ee74c7086a99647c6b89723624cdd969)
(br 78
(k 8 33 0x4ccab67c7086d0f725cc987519324ceb8668bf35e64c6b8a691a664acaba47c1ad3914e1eea089c8591eac48a095228e56c690cca66504cb11f2de3b91b0932544cc368c21ae354bd1331395ecc9ac22669889c93532a64c558cb15246c359412c2254890cb1592dead98914272c9895d2723848d9d76147b8f56fc5e91b0da20ceb9d52aa574208658ee1e64a8932c2196c985faf629c3147d0ea10c478611124c47692206d56c658e228e33ead96a282788334d54dc214334e117a4d43489508a5e41c4430ee29ca087d0da24c7887526e4080c2ad8f22aa7683a8b24cc584b79ee2245394112a3ae8f89cb2617a4084a9264c43e8a10ee35cc7)
(br 59
(k 5 27 0x792ac3d8c92deac8c10d22f67b9311e226456d371da1c4308a70fe32cb894111e204be8a916a2841ecc7)
(br 160
(k 6 21 0x7a8ed1da34cbf5bc8b93923e46ca38788bd16a244ca9911ea4a8b78fa5d43b4890f75c43cc7b1962043085e9921a4508a9)
(br 101
(k 5 19 0xd516a6ccd79611122141399b2ba25c549d70bf264c991f14e46c988d3)
(br 73
(k 6 26 0x2362fcd486292a574398d498e1849a98116a45cb88890fa264788649da6bcd6876afa3dc609931bb2ac988a9)
(br 96
(k 5 16 0x1da7b9aa5643549511e1ee488690e21aa358ad92e3c48d91f14e22454939)
(br 84
(k 5 24 0x7ced1ea7988926a244bc91f30a5c4699310ce46c358bf13235cc58853261c478895)
(br 194
(k 5 21 0x66c99aaa264648292c27ac76da732635c4796d1e2644384bd16a6a87b2b229c8f91b)
(br 56
(k 5 20 0x1c2a395912231c4c91f23617ead83592a2fe2086a91e4e4509711021843d4a71122dac997d)
(br 191
(k 7 31 0x40b5a5c46b9992b6798bd0a691a5f9310d09da2fcd99420d52fc910668f6158ad8d5312c09cb15b2c2336b6aba07e348ada6a0cd51cae99f32a25c064bd0d710c3282b0c2624369311021ac5a92a1e63845586b316104e586d2c2448999475e42843e8c53225c4aa8952142ba6b8cd17eac8ae87bade4c82ad4764c6b51b0f74e435c671393c4335370f729c3c51f)
(br 197
(k 7 39 0x3cd5d56c318f53722642fc670866c4358adbae2baba9d31392d475d9916f2dac186ab0225c78d6936a26e5bd890ed19a408bd8f369c4e5a907699a3d4613760d2bc8469692aa6f4d8846b3218c15a031323b4d78b5102184449bb2443547d0ed0d2508999a93a61fc4b9ee19ab089b9ad5f45557119f35c2851f26246cc98a7)
(br 72
(k 6 27 0xd76fd4d137574d89893723c4c89350bf5541b47d14d31c5651b3522248f8a735e0ce9c831cd5654988990bd2d44086114212e3c4ed)
(br 188
(k 5 18 0x17d5642686126e31c8f9d12623c4c8971302664508a72721aaca8ed)
(br 76
(k 5 20 0x5a9552b61eccc8a3ab22246b86aa3617e1f9711556441d57d10216a9887b8c217e648a10fa29c47ced)
(br 154
(k 5 16 0x8b95b0c22664688932a1ac5a8970fa35cda9a92625c4c4939)
(br 74
(k 7 37 0xd51ac6984f18e1fc13c670d76040e8590c23c84dce13dc6bc6982e2dec886b9061ae328358c61aa2187b89208d1e4731555d48f93906285f2b23c85e89e3486a90a1ae7a8638fa17e4b8810349aa31430b121aa3143f8850c2ca86b8bd22456d1b0f329c78846b321ae988b5)
(k 9 45 0x15518a2fc51d5932628e2f85a45f75ce283c8a628ed78a6b522aaae8208c217a7b8a70bf2b62184ccd511c28e56c6d085205b10bf25c20575070af64185eba233a3983547964402b2666b91b51c698aeaaa20ce49b12ea184c98b6956262e583c8da29c358733222c85e8fa1551ec768bf39647cc987303229cdc9910d646cd99c513311aacafa1e635c2f4d51fc1ee6c5ad2662fcaeac23c434cb790da8e56d3701898a1a62c8430e61acba8f712e46c5846117a18a708d71e21449b91e0bf4063dc9b84535a3b5550bf134d39d134272c60d5d1ae1f4234732fa1eaba8bdbae25c5553138a6a48f91b1e2cc80f6bd8ab164ba95913717c4b8215931842fc99b322ba326428791943ccddc062aa564ed8976440044715509451c6b19b14c5ec730811f4538d72363c40825fab60f32344dcb78c23146b85123c3f0709ad03a9c256c5e91a5748d9933ae3c4cd1564483863dcd69fb234399e65bc5f8a3aea72c1c8971aa12e4785f8861ac788ab1a94dc5391b18c137664d6aaa58435cbd34225c5f8731e24c48f91b2d43542d23147b554e986aab263837aaa3822c86109a20c6487f08e0accd0d672cd09a90c19e6ae84b16f6bc6757d079adaea8a6b8a1aaba8a70d53dce98d70aa99a6846b82354d23cf483f12e3d435ab60b233a64ba20d7234628a71ee2fc4484e15d66d610cd46c11a4dc139e53966bc0091b2c26697d1da29c299a911269cb68f764c638b4a3e3c498991076a8e5ab2a17a16470456cd6a9a4dc89082112ca8972660823185e8c231c3c47d1ae5f46709b97e9c820c559752244c4b56041aa628d21370853b5ad3525b4e98a3a661acfa86338a1f43a91b38235cad8c71e247c7bae218a3543096116ac486b8ad9312664dc8d8650810ac4489b8d71c23b44491a09a6557523e6689b8f231cc08751ee1ac5a87d2721a4a1)))))))))))))))))))))
(br 70
(br 62
(k 4 10 0x4791f3167b8e116a1742555511b284b8879)
(br 169
(k 6 31 0x28ec78870d35bc998950ba29a6b8572b662c5a9d719231263c4286347c3d5310d210a3d4629a932255ccb8630ae1bcbf873284b88711822b64c4ed19157c5358711f25c3b8b7a6a1aa4889b9325049c893)
(br 66
(k 7 34 0x274408b504d18c3684091664c3288323611ea386923e116a6991132244bf848ab213aa086109d1acc387512e0c6274bd2721262d4e10c51822765f9422b23b8558f51dab88798bd8be1dc8f87909a22cf10bd1541c26994e0c52f47b)
(br 80
(k 7 39 0x2b88f015164ed0363dc3d85108b21c2688913a3841b4ab06999a15c5b0f520434c730f55641b4631261c23d5331ae0b2204c90d220c305870e147c488bd272685371e62ace899538661cd79632620aec498d0b21bcbf9a30c25742693933621c4e88b126094998e1122a68448c918a18476b5219a2aa7a96917a0b2c4b221823dc6986b29a1564388b102325350668adab25e9551923cc550f51ae1eaa68c9264534751591dc38941)
(br 100
(k 6 25 0x23e2fc3a97b0f317cbf8830c65c4a08431c23b434d550951743c43347b56c9d84e84a0926a86aa660922f4c10f51c44c8aa9352d447c4a8ee0252fc73)
(br 83
(k 5 12 0x7697e4484e9c21e6628b526a1dc998811221ec4c8bd)
(br 59
(k 6 32 0x1e25585f2c26c4d386f11f5bc438832664ecbf8698d2182338b6aae1ee34c4d0e61eab185517b24430c4bb2218cad89d11620449971262534768f3)
(br 189
(k 9 42 0x9d1026ec3694d0cd5a41047539216ac4898aba69c7885ab0e31665cbd0d31a42a8ae8f532e10c911311aad087a87b9aa2d56d0768d5674cb98b276575a30bf1eaad86107b1cc3547b9061551c22acd33cc1246847b9a615d930b78f33356105ea8eac80daaa9473324ecac8f12b66a8831e6204709314cc3c4a386f0793b5711550cd3b4c10ac84e9025f8b5654565390bf0cd2d4950aca760b6158373061cc418478ce2d4988612da5bc2ad950ea5f440a6a1330bf4dc9d96308646cae9aa5849c9930f616c408450aa564708f134e51c3a9872625c4adafe0bf27655c1f85b0a26242b85d30646cae87306d1e43a8951e2654799aa2383544883993a5f8699821d43d85b32a2549c8f11c26289d8bf8ab09e62cf39bb2b6564418f52c665cda9aa2f42293718c5c42c64e95b554b68b0a661566fc9aabe2624187336a46c3b4aaa8e6242a869afa3844a995272c88a38b534a19ce196f1e61e4998830c21d4be8473b264c4099115657cc498737e6c4ad86327260cb098b32ad48a3a3e17a082be9932b24cc61d3b2c217c3c95b1da1743991f3224e499)
(br 76
(k 5 24 0x62cbf56c7b844afe64cb08f30c630456d5d0ae1cc9887532a1042f9890ba5542d4ab2761e4628ed)
(br 90
(k 7 29 0x3cc7b8cd1351e43a84ecf71ec3347307aaaa4e87a88b21c62ccdb2611e1a656d555bcd38550668f53dd470e11e2c6870a360c52e266ac21aa2c22c8f526a4487a84497ea0822cf72441daaa9061ee58d1f059112ca85f86f28e4b8b699917e45c9311f19a5588f8d74c43d4bd0bd4e433495)
(br 61
(k 6 31 0x4923e5fc268970ea15c2a843a7226e4985eafa5c42456138626e708c508f17c355330cd18c2249516f6543dd3111f624288308f23b4799550ba1c43993b)
(br 67
(k 5 23 0xf5362584208bf31a5a42291f26211e8d97a504504f11da2acb18a092a1542747932a22c3893b)
(br 74
(k 5 18 0x17e70b5e7a99132e4c4bd1e222c60855a6a28eb784bb2a2047985d0e215c2a86d)
(br 196
(k 6 36 0x4d4bf8ed15635c108cbb1a29add8312d2644d99312c26b4b19a723e46c4093905857f2743ccc14ec6998735264c0cd236ab93ab79410713843dd470f55c42a84d0b66d478875)
(k 9 45 0x26e5f93331a34c4b9630461ccdd93962cab86683c97ead8668f726e238698f7504334ed0d509d2d2174cd69c17e66b4617a13a7b8489c234c7894736268c76b361565743689727234c708ae2b2335611021143343dd3312e0b62385d2c246c768570a23143491f1334e42add70e61eea391e0f708e5fc47cbf18a2049c8453326c4b08832f45584a1120ba379260a086a9124e97e798368b18bf5b42fd7f11b6345058b0d34e41ae66b462aa998449262aa12866b4e3c59105e99a13aaa8c219a26e5e9820f502917cbf1c4554669412b224c7b89729a35c5594718c7d4668f71a613a332ab8d755462db115f7048d8bfb1a266b7866b4e19ad18a3b4228278b2e15634c5ea6217a1331864eafe9d8558644d09d9362554398be0becc9aa10c45c930a279c118a688e376309b308a20c318d734e14c388c13464c4408ed08f6bc9da6a0f50c11024e97e4585f85e8f14d4798790e12ac389410bf3b4988204bd58c17d3b5f42045b4489913621c2ad8369563c4b081b0c622c1b49310265cbe93108a1849d97a1cc6284b8f2304998830e23b5a904b86697a618913ae5fcc79313060be3c8609ae50435c930ba15c5bcf31da20c3888b64c1bcb69393aa6bccf9dd37655c45c66ab626ed391f13575c334811335844dd631061cc8d86ba821c22b9310612663c8f30ba3b438863276c389894726e6c435cf715629abe855ac222c2ac932762dacb8613222769a8669022c6c586aa821cc2fc790ae3b49c9551063cc38b6a23e334a398b34a1aa148430c65a4c699112217cb083f1164ec550cd0489aa3789708a65c9c8c509a1948d9553625f4b086a8f23cc398ed0ae56c308e126222c3193b1d42823146088b08135cbf6540c14d49d97a584b48ed0f21daaa85d1e665571)))))))))))))))
(br 80
(br 99
(k 4 13 0x3a8c51e23dcaa8b52c65a4648c10e22fca091b)
(br 59
(k 6 35 0x30c55861192124ca85932220cb79b6192438f32fe1ccc189126e19c4c85f2761fc4094d1c20e24e8551ee2765a8a6a36504274a92c62ba3e885)
(br 160
(k 6 27 0x1632b62d2989972f4288650de4cc4c8890c21e47691b0e14ec3b45b09a1f4ae8850ea61c7b99532213a658a9)
(br 101
(k 7 27 0x17a69ab62fc798bab121a6c28aab221e4c1830d552d42d5790fa1e21da608d20ea318991532142d45f95247c8d9390cd3142b6768c557c2fc768d71822ac998d310a184319221322a89a95d19aac8b78cd266c98ea8bf35a154388c92f264cc29315a43b563)
(br 66
(k 6 30 0xb55349a9eaa98c50a623cc89a62fc2a93b122674319871ee5fc3e9331121d43099713a1c44c8971e23041fca9)
(br 62
(k 5 15 0x6bd7921cb4837879a8e6b8a98fe2447886727246c3c8ab2f62649993b)
(br 96
(k 6 24 0x15b1da9a8cd5548f8554ed51c195690657a43345107690ec1876ac62ae388832364ec3cc550f725c54cb78d335268c9d9e90e251c8f96309a73c910ed4cc3c4c50ed1ee4c8731262d49c8c9)
(br 76
(k 6 36 0x2a6314309630b621cc693107a574c98f722e46ccb9a618caa995112144c398331215c798751561bcbf85f1da4ec998730733245f4b5)
(br 100
(k 6 31 0xb794726e0ba988baac61aec791f3da2f2b48618b62b2c88248cd1844d59306125cc382d8c6156398b49751d41ec830c31545355d0549eaaa843926156c58ce89a0bec18ac8e20fe798ed0712fc9993b)
(br 90
(k 6 18 0xb4935131554788ed38224c628bf1e619a6b4555c10ed54cbf98362454d8507527451d1b05d2eaca8831534e49d873)
(br 56
(k 1 0 0xbf)
(br 42
(k 6 30 0x1e23343a97d2fe70c2f94731e18cbd93706b25c7b89c98a65cce88109b9ea734c99e912246cf69971ae4c4ce95b332614c8ad218a4987a8c32f665cce9e9236c69830c562430d550e62a63f9330a23ccca93b)
(br 73
(k 4 8 0x1c235c7b8ab0c24ec1fc7090e1865f8ed)
(br 67
(k 7 23 0x2d266c7b8ab31e6b4bd1520d24e88323e26a9c8b4b122aa408aa9c226e624558961863789a95b0f55546457554c4e42f5692664c434c70a6a15c3f93713c2f4b493323e4c44cca9614554769691a63dc318d70813d45103397a2a630d5b1121e42b84532a624138511e663c9984d26264c8d8ea1753b47b87558c3353b)
(k 9 45 0xce29a34ca98bab12989c11c261ce385bca391e9b89babe2623a90593738e35d5b061a6eca8548d223e7b8259534d49c87054d0bd4d440bd23123dd83069ab63b49707aa9a58ca397b23e4e4a98ada6aac89c8669ea5d59709aa723dc68d6f262092b496332ac8866834c8f8a91ee5e86900a68c2784d31e5bc4c59d0860a49b8f63b43c45d0f2654c485b11e3cccb8768ae2ac610f120c29a7a84932e3b4788f71e64882b26f4ae9b65347697d4d45bd8f11f65cd69933663dc54d3105d08a65cc498f10660c61135604534750be1c29b8f315658c9d0da989021fcaf9c53220c42d85d052478f70c357463d7d3ba64c229352fe1a4314750a991e4e862af23cc54ca907f1eeb18611e92a657d9708135c3847aa720ed33a35cc32d2ad88307f23e1bc189973d21747b96925c30c910ab60d5517518a2a63c4e09893b69a9d730657cda97d1755bc5656913920c988989da3ccaeb0a1b6152628e60ed30c668d70c51fc9a86127228829ab79865ecca9833ae63c398831e61ee2fa6619a4c4c59690e61fcc2979106244cb8e146c3dc6b8ab18c066aaa5587308660c419b69d8408cc8d330c2f4671332ac624a90c311e308a69120ae218abb2e1e64b86685597aaf87ab4e26eac81027a91ef485eb1e312318534bd60c334510bd4e41749113946c36d3b0ab1cc3151f2fc3dc9897f0d6734c58d731e18c7998715671caf89d35a7a462d5916933217434aaa26e3b57917565c55448aba46c9c8c79790c66a5530e66542a676a664ec174510cd3842ac9ca3e1ae41b1a2b636c698e138664c8f8a9a7216c788a991f56412cc4b462b62a65ea8e16930d7d0ed094298ca85d2d2cd89abd217e3841bcc526eaa8384c316425ca91ee17ebf8618c217a3f8c48c34ec4186687097a33876a362a6cb8708a20c33b5330e63cc8b)))))))))))))))
(br 96
(k 8 37 0x7047b8f119a4dc69963082114b084d12213530c612f45f89b8610db51c6191b1e2559aa1149a80909a2fe458329221b40e91f0bd4e432a55b2612e2785fac61ee244cab7617a4a8c48aa3143986b8fa19a309a92fa46c6b03e93a288548ee1562fc3dd891524e4ad96312a16c7987d3369d847d9517e428258cd26a32aba88b10a13c2891b0a91c44a87d2b26943b90e07689daba449aa1e2ba8830e22763e8aeb2a1344595b2c6314638d723e5c4438552ae1dc4a9891e65f56900e8bf354d487d27647c428952d23b4b50bd2c21ee5a8830ba21c629710e646ca38c312258cca91f0bd56c134850c21da549320c72fc2acf3324326439591b6244b48850ed56c648c713210c269a918a1f4788cd32c26aac8669b6a986a8bf1da3cc389cf0c22ac4191f2a646c3ccc928e4983349c86d3b4a7)
(br 76
(k 8 34 0x3b8ca3243e89663c36876afe1da3c9a90ae1da3c4ab0d74cc7986f1960be5f876a6226e19261ae21529d85e84b22c3d4c517f0ee1b49987d2364ec4197b26e3c476afa0fe3dc510c51da1da55aaa04b1927a8ed21c1b45e8a92142a45d0e08c223e5597d50430c324bf97a17a9886195661c2e8833a247c3d5411d751c3b48511e244b191b65c3543b4c50c512c6597f1ae1daabb1218a2acb188732663c9d95d1ae23e6ab2a0d70965e8ed0f757c2f8769961861f8751922ac8d94718a4ec448952d4135262e09d71da5e8ab3a21743b9891552543c51b0bd214c08a38616542f4c9282c887882d9da1dc20d890e62449d85e8da1f4a09371ee538ac89caaa4c4ab91f2c251cb895d1e24cc5a94110a4dd53)
(br 73
(k 8 35 0x891d44a96a0bf17c9139612aca8410a20ea4e8709ae0951d5350bf4e43c85a9956a430e48b1217a1fc610b531ec98308e612256c670bf46c2fc2f44b38220d3b0d74c42fc6316d3521925f88f2042d47b99b322664c988132e55441a8e1c24d4c493908246c3393b1da6557d0d71a43b8710d528e5583f8c72b266c769a92662d5530c316a2b2a99890d21c4870f51353dc4a8639da5487b8bf3261d49a93935e2a47997130e6a49d84b0c24286a8d72aa236558fa0e147ca7)
(br 90
(k 9 48 0x51d1f063ada21d530fa74cc185f3963cce083dcd515b3b4cc8c937a3843e836b1a0c7b3ebd83f2b663836bae7646bd83171584ee9b955454c66d756045ed310f562438430ced2a41f4a9b0e1aa1d13548b9891e656cd30893b4999160e13ae35d533828d86697568c5a4e08e0adaaf87b98f62c3b43d98a4e469430ced19a4a86a8a95e43c4a98d51e65c4c58514d45a4c4afa06a8fe669a531656caf8c50be4dcb788b2c661c3898d2f61cc8d895326bf86186690e65876876ab632c8d831ced255850952d278cb08c732646c3988d8d64dc62879b1623c448d525c1c2668d30d321c7b94e1ee5c4648c510e2549a9311e24284d45e9aa5044795f34e584ea8b086aaf6b485d10a25c4a8a723e6243982927231c6291b2fc6f3b66eceb9d536a11ec782314e7b4fa9d33060fc8f94130a72cc691b07121c4487d35268c4dd610bd31c4a8971e22f64dd5f2620f51c5890d31cc12ea39521da32c831473aec08a9b0e2d2be87baf23829c9351395fcab0b096d3425488519647c9c84f302634da9a932610e44823e63aea4a84391623e418769aa6141864497e5e4174f70e11da9a931282ca8639351552fc3b5952364c4788a70ea26a4a92217d0b2618550d6054c09a330e25ceb98b34e614af87d0ea584c98ab17a0fcad9631e23d4224ed23e4e41f4950f751c2551b262324629532744d44d57b0b254c1d4ed1e217b6649a9aa12abf88507d32c3b4c50d3186489631dc354709711921dd3b)
(br 72
(k 9 59 0x30cad8d55b4d187f1635e4c288107e30c7695335e3c4639c526e2541aea6b4a57423c149a30ac675c90821b60c27bb1612a2d851c9564c31c788f75645051b1416643d5b11471eecb8a0b225e8cfa6633a36d350c365457476aaa18660c511691e2428aca7211f1daa998a07f1ae7bafe13331c57037986c48c98ca156658f31350ea3dcbf895186194a39951e62a6628852365485a4d323654c6b8c509298834a2f8b48de5fc3f8cb2ac7115314136cbd9972be4d46c5910d55542f68fb761ee14857d6967c57da52720d52559505f144794bd96f28260cd39a9272654999610ae144d89970fa1347a86362c6457f0ca0f52a4cb23617a26e6aac63cd8d0610de3b46d9931ae58c478f30ca0bea393a2822dab48c30c26444099933e6bce59d72be6349b8e12ba4d42c9971854e43287bb261ee4a933086274288ed0c61f48d9891e615cca9550e25fc659162823c47099126a4c463ccb13c07b13a6dade57c9c9951e22144e5590f74dc9987128e35c24857236194799bb20c2fe47c32d6923660cc89610d2194d19413263d43e9170563ccd528e23c7906b18613a5587b8c32f45ecb784122e32cad8974cc6a4d70ab47c4d5311521343295d1351849c81b45e9aa30c9898a46c4288118e5f85e95d0bd314799311863b4788709529d83b5531ea1b42e8bf3527543e94118e34c4198d156184b494e1e22a477)
(br 196
(k 9 49 0x1cb5bcc79d312a13a788f33ae5e4df97d1c11841fda70f15fc5fc3787b02e104358b1b367ccd39c70e63ccc792e2aec183fb4a1569983c49d0f1254d38c1b264ccd2b3215663c619a707f65dd50ab9861cddb1570e22884b99161c47cb78f11a646cc711f27251c9990605d4c4f718f2fe5bcbe9d75ec194788e16041fc998970672547bb160fe21c5586697512ab783b98a604cb9bb2fa05b25c78afe2628d8aab1626e2888fb4e1259f0cd0e11dca98bca6e0f66298112e3a6c59a50f1156bf8d0996af9a90788d32a4c693732266cbf88322c1747689718a1c4789411341745bc7697d2826d4d09bb2f26f4369c2ce8629ae0c33d4a08c512c28e2ad5f68c2044f0950db3b4dd9333b635cc99373ae9a88f95535469c186669312666446b93518a46c659412a4bf055898aa616ccd18e30c46c989d730e4dc998f11863342a98a3543987523c4e4354e14ec3d43b4c889cada10e6693310619a6b83693757c655a30e123c54c7123e684a095217ec089a8bf2eabe861a8e12a3b9a90a94ec6a84933a12c148511e2ad8b698334a2aabd95b2be69c4cd8b35235c4dc3b9d51c2628d2b466f45fd7d19566c3853b17f32cc08d69aa155610318a73344dc539d108e12cd199f2be62c3b8f31964e4de93a3142757d0d54d42695b1ae22c479810a74ec5faba038b625499332a31ccc9bd1e258c418f72f60aa309a734a124d495d0a2604ce84b0d26349d8d7282b887689b94d384798490a23c43d44b23613a6a87099613c6b86197e1c2439333521c29d99d614354628bf29a184c68f52821c569)
(br 95
(k 8 35 0x1411847b8a72f47689b99a144628d53dc5730c6a8c917f334d396323e0ce1a53103c9aa9b86180260c324970649aa1aa378be116c68408cd18c1a4870c920c12d410491843ccc52741246548123c3342a4811cc19a618379aa23c398871165046d01bcd51e464ab219a0de6a85e9350cd5ecf71e61da9c9a90e60c26997110e0c2538a922412c648e211e1b62f4649aa2075b499a821aa4b854afa4e4398619021aa389a914e3586a84186194126a99ade5586d8649521a42f6768f3354388f71372aca0a761aa17a258478c21aa3898f1355c4cc8abada35c6757d0615d4ae88113932c2a5850d5254204510813243187330620c6286a95621c8f9a50ba1fd5f0219aa1ee5e8613de45c9888711e282558308da174af8cd21458cad8cb2be324668c531c09b99a13c799751da25cd5224ae93b2aa644cb8618d515f2ac952f25c43ccaf8890c63b4850224d55ed952b619262836b0a21c6b97d5a43551b)
(br 157
(k 6 31 0xee4787767cbf8584db29cd183b88f152c9823cdb20436c47b2e15d30d811790d56ed6919217a3f86189e13130da70db33e438630bd1f44c5870bd12c2f45d17f654788354db56c7993310a60ccd9410ab282c7883)
(br 173
(k 8 29 0x6715254c5a58f11f61cae8b4ade2ae67ceba6a1351fd9718f4cc5d4a9aaa3365a57d17918e1fd951571525a4ca91e382302a98f233232e4d4bd2fa3b4b195f5fc54c668a915331c789c134a1e4aa97923eb8830ced1c4334a98a99524cc6a90a1534e467c9531e6746a9973ae46c8f95d03e5a4beb1619a5d4bf88b302694b483d953224638a3ae21e299863a6e278478b7a664dc8d96916934c639790d31ea6289990a584b1ab218b5a4ab91b2ba58c9c8629861e45bc5488f60463d970c3554ca9332fa5fd7b11f2fe5ec9a96f11e4e4788c56a423c6a8a3ad226655d9b0e1336c78e0b521526a5390a21e42b81f32ad18ba8db0f15bcb185bcc09b658ca93ae46cc78a6a3e5a4ae99533ac285f4e10d33d5410548ba92a21d1f34623eae9e710a5549a95f32e5ec6693760c0fe4a8ee1411fc9c8f110e23cf3)
(br 180
(k 9 50 0x19221c3688134c4b91b10610e4a84498e12ac99331ee184348c323e534a99171c261c419cd19664cc683f236794b08a0b1634aae8ed13731c890aa26e648f102c9aa4287a96d66454c8113715f62c951b374c34d3114d2bed897a0c70c24a8379ee224790ae99a254c58c723630d550f51c44c4ab82daa99973343da8e4dc6958b1021c49986923653869814e69a6ece93334e1c451d9310655c3b88737a7b4c19d318e47c7691b0c24c44c4cb0bd6c4cb8998d235d81064aaa5757116d095554324ed2363c44dd8d0f718cc3933069aaa6385eb7a17ab883556d35cc08cb64419a3f9e607d57ca391b0d736ccd94132e4c4c7b4623edd8768c75e45e4cb86990a30cb09871ee74c6b95d34a1a4c58f16d409b9ea2dacb9a60ed36c9736274c5b5810d335cde9dd0448daae89b86322ec58768825e4c69912660f4b88f11021a6429312f435c550a215c388730f23cc3095523647866869a3e4c4a08438cd67ce6863b761eac984b30e1bc2287aaf274c5058b23628ec18830e61e42b98d2e20bda8ecf98657c57d371e6564aa8710ee21465ac611f1471fc4499a32c7893731a26eaf878af2196c198f0cd35c8d8710eebf86189991f1865049b9d73325d4dd98723668cc995623e6388fbba1ea9886daf21346b86911e58d950c58f532e79cc09a32b26442098d1964c4d30f725c3dd5d10e1a64c4950f121451d7f2f21f4334831e61443c8592aa6543b9712be46c3893722c57c2f55d1da31c268d761434c7a8ed37658c2291b2c26c46598319a384254c708f4ccbc97f1861bc6b98a07d5357d)
(br 74
(k 9 41 0x5387d3160c20f56119a2a6505310d72c2a384b9411441ec79063aa62b8a98c9554705a314769429d971e623e21c799470de25ca09562c63d4669610de51c9c94116f2acaf98b1e254933076a821ec229a31ae154c38791e655c54975376644cb9392663d59f16f23e4e40b9d70e13dc47d8305567c318f30964c4a08639aa2ae5ed9d15361c5bc4d2661bc6bb2a282554325852c24dc54d5f0e61ae2b86bb061b64b8a9a7217a308dd90e4cc768d623e3b44c4a097a2a416c651a41534c4c91aa4d4379972aa4dcc18ab1e23b43086930e16c99afe1c23543342f9563c4bf84d26635c3185326a1bc438da0fe3543b4c910268c999311ea35c7729c8f8d33b6694355950aa67c1ec773226640b88f8924e4a08cdbaa18eaf863ab20864084d09635c5e83a8d525c2f5cb11f61c2d9a311f17ac585eb2e23eeb85590e184c302f9da1e4cc9332ba12c6fc3d1e20be1d4789aa1a6988548c31b4b18871ae3cc7113118b57c439d734a1c46d8a9ac22c24c58f30e17b62c98b2a69c1fd3334626236d7f17565c3c539106644dd8af93935da903f8671ec3795f2723d43986d1e625c4393506f62cbf8d70c615c3489e19134c6483b956428768c31aa2fe338851e2458ab9370962f43b56123e51c5497f1161da668d70aa6a4215310d74cc334c33143d44b8f119b4d4af8cd0a730c9b86d9aa2623c4ab1532bed485051f62c4e4aeb4e26a4dcbab0e07929caa89e0be58417d555641b4668c617a2ac830a713162d810874cc6b8f364c504a395518a65cd198b1163551b)
(br 69
(k 7 38 0x972a44c4cd1573dc8d84784a57c5b5752e2214eb9370db10c2f46690665c2a65e97926e385610f50c2ce866aba196aa83dd4d5f4d284bb2a5fc1fc790e60f532c570cb16425c25ccb29c3dc34cf52be4dc4907897a214bfb0a3cc1866698a1b617a418491e632ac28c52364e87ba662821f46599d3ae46cb08093544e4bc8a726a1acc5866abe68c9b91b0893544293330a18c2087d18a1e4108570b2694ca9551e61b641ab214438877)
(br 68
(k 9 46 0x1a662c4b9752f46c4ba94e2f654cf49b5106c68f4b2e14ec78bab061cc2b8769e21f40e8e118e153504d504b1a6d283282e9ea355d704b8a99aa5d4bd23c354418c61ea354549311413dcab02e9ea34c5fcd511451c41a362625b46387ba6e34c1299d2aec986688f68c30c639d531e75c41a662ae262baae22ea1ee1954107a4e4228d73daae8618aa1864c46d96f32e1549c9960f52f49c8973262a6c881eb4aac8114a909aca83d4c31440db2acac963354575930c24e49d1312ea31a9c93317565c9b8a993a0742a96334a144335951c2574870bd1da535610f70c33b470986644f89970820e4b19312c21942a99f36a1fc189dd3265042d88734a1ea6595265421c4d0c720430d1b0c7634cc99d0d61f45580f66199a6985492e2fe54cd50ab23c32c4b0c74e46baaa13a3266a8e20a932c6690a11e798358cb06b34ceb9a337654c1d4db26221c40898b26262389ed0ed74c4dd970cb55430d9f15520c10e5e9ae2ea3dc5491e26e3b5710bd13a6387bb1e1c2ca8511e66a5350989168ca274a088505f0fe0e84e9da20ce28d52c25c4ae97a34817c668f75b4768cb137214ac97536a67cce9d73621f4b88baa62584bf93318e1c42b8f30a21e4aa9951e21544f)
(br 202
(k 9 46 0x16326a3a647cd31964dc10cc317576c26e3fb160fe4d5a70a914e308ab95925c3358f0c375c25c35b0615930d7d0c519a63835a6199a7b8bf89713423ecd90e3ba7dcf999130662c799db31e2ae4297535a4cd7918b1475fda3036c7f2a455b6a19647c9c9062de47cb09636142728fbaa1da988a98c361c3d4669856043b4b68a931e34cda93106dadaba8f71373344c461bb623e4dcf398508223ec1bea61c47c6197531ec586189a604d1b321522ac999853a65e4e88451e6554fa98118e61cd198b3ae63c7b9c10d2b880f15bc7b1fc559d311f71c2ac870a218e2495932e68cea88fb7663c269db67c21d1b0f10de10a36ca716f3ccac8f715446cd88c52c247c9cb2606694e5649d33e68ca6985262156438c2b022aac584d08a3dd5d156428c704a0ac259c10a65f4319370ee1ac398450ce72cd08c7b7669c419853ba46c1ed7b30e16cd19933025d4cb98b2e2134798f72621559d0db13a3d4768cb1e26a8274cd316354c99d523e134b19756343c4619ae18a18a5589d23c21c4289e10ea08334a68a7215a9)
(br 84
(k 9 47 0x1397056f26e5fc4e5db0c7094324451cd3363f89cbda57c325f31396642da6db5a28ee58334f569c19463b220ca2083fbae3821b6768ba18e1eeaa9374d454c5ec6713416433b0e16d26a338c31352059705d1631fc40b1635c2acf30648fe0fe638f33164b8b68bea7234c7bb1a17f1eda30c716c5bd331d71350ab3b67acf554cbe9a321c0945f4668fe17c6393305f15436d97346664ea899b1e2aa8f83e95551c2d93a1da1ea439c131a644329d723e3cd850f52de47c9b8ab2666c4348f74c4788998d76940f63243b55313925c51cd6afa17c4d4c715672cc293136c9b93318662825ca39c734a7a4c38d766c618871a60f630c208d32f263b3e2de1ee0da3dafec185e89b8ab8ce4d55304a16cc598d186336439a50676ec799830fa3c46b931266c983a88f8c33b43786526e62c9985d15634c7984134a3dc710c90d22621fd532140863f8cd39275c3d53107e58c5588334a614d396f1a665c8f8c71e2214c99710e25843853332c1da628668652f4334309564c47b99f34a3c4798850e24cc3d45e902478384648ed3351b0c91dc54d41)
(br 98
(k 7 26 0x13a1ac34cdb0618f26683a8cd69c3357106d92ec987989d1542143106493a3cc4511f61c3846d06d8fe348698cd14c19a3f8977b416453b060aba6a4eafa2dec7866b521963180f23d8ab36c274bd1bc29c4e97d1cc3d4d72664c42f48f11f1b6334c7)
(k 9 40 0xd32ea1db3169a9751a62141e4cd17f15c5fd331757553936a4cc2a8730a215c3897d3aa565810bd5c454c830c70d2cb8411fc2acf33264dc21434d5318e274798698d218e54d871b15c466d8b31a2f8428768f5275850649b63dc970bd2a65fcc78db3542f436d7f6942fa3f898a3e55c43a820ed2f44d49d12e3ccd29a92fe5f59113514d564ba93300a16c2297d2e2754d29831ee62ca09850f725c4d1572fe4e4fd9af3465ecd69a530a76cdd98b34e4cc184c710e1359d06dafe6144398f3263ccd2941584262bd86a8e119a8fbae2723243ae4cc9d0be3b6439830d22a6c98612825d45ecd33765c41b97d0da3dc9c956aa83843d4d52747715946c50409c669a617c6a8f713a378aa89a9b62ba6688732e1aaab89cb226145d46a8aa2722b8379391e41ed9f16d58c8f91b2faaf86a85bcbf9a5362649ea3b40fe5593a71cc98408ae93a58cd199729a6942b94e19ac1869b1e33e47c971ee57c2da334769b6b881ecd35f40ebaea408f70fa20cb19b63487aa7213a57c6305e90a2d8309e615934c7713117c9986f2361c5470f50bd1c72626daa655c51c5e89d354354512c23829b8384db50421d830bd1546646d8de3164d42d93717f4c4c89a51343346330e1a64b86d8d22a6584ae8874e42f4ed0d35f49991b0ee1c46b06ab1668cbd84506a93a3b431cdb2f431c4e8db6645e48f94760436d7109b9e247c76b0a0db2a61e4bf8a704e634c093a47cb89a7366664ddb260cb275631531442ac570a73241ea76a620f12744d06a97a35847cd51e23884e9372f6eb85ea821ead48a09a61eeba87730c6e4be8af9c22fec791b2c62feb08af8c7694585d708218e32436ae21c2418a9b0e4c4c698b1aa6146b5413224ccd705584b8f13466a4438670e16144b1a65e97509a2148f))))))))))))))))))))))))))))
(br 175
(br 101
(k 9 39 0x15d1626442c58b2ee2fcd49d52fe35c5a9da6642885739a20caa8d707f26a4e88516e60c3d8db16738459c54d912a42fcc71172ec698618793144d4b115516abea722ce56c6999d3066bccf97715664cb7b021522c445981342214b595318e68cd495d1da2b43e85f06b2fc5a99f2ee75cbc98355c1da2b4cb9c721c5f95733a2c4c898118e34c62b121062aa768c217e34cd105590e1e29a8bf15234c3e88530610ebb8bb3a2184589821da1daa99572e421cae8973b66acf58b51722ecd48cf32454c104f50f22e4ae8f11625bcc28853a2604534ab17d644648ab8cf3542e9322aab884c85e9da2ec688d318a2a56106da722c4ad9ad18b5bced97338226a639a70bd34cb58752ba21cb38c69a267c308aaaea5c4bc8c115732455cbf2fa604b09855643b4a69572ee7443283db1e54c6095d18e7ac688f10a92643e959162b18628bf15b19e5fcb5172604c8a3e1da554609573262dcc08631562ba638f123e67c5d9672c66245c8a928466969)
(br 181
(k 8 38 0x10e3596222cf38a10d72fc3853b34e6a479c4393b63c70caebae29a6983325e4b89910c665c608b5392aaa6ac58a68e1254d88c72b6092768adaea1ed01a1b3d27947683f0b621caea6a3845095934e6c4c98d318ec08438a117e3d4d49b916a56c549815cc6fd8315d604c6a6a34cb898f2e618c438ed2ea1f4508952f675c558c11e264c6395a2aa0c6ad97606357480d91334d08aa96f1ea5b8ab9a21da8d9850aeaaa3d45b8ad34663c7b8f132eb385f8633d21f56305555d59c5586315d55ccb96338e714d299335656d891352dac38b69752b65c8c8afe47cb4961)
(br 76
(k 9 45 0x2ec6d98314759c36d8b0f546c59c9332e56c1ae5eab21aa3a89a9373125486d86d26a5886b97f26ac9856aee2f6cc8a68ad31a4d57d1355c44dc4d4952bac2856a761ae17abeac211e0c34dc2f95a558b08beace4dcb70f71aed28769472ba6287b8f122c314850f71762b4c186f1260dc5597712a5849c8cf1a635c4dd9935e1923156709a9ee488ad9373a25486b98e5c42f69b8c755c59cb10d72dcb1863a3e2ae8d97e17a4d43529bade4ece89dd0d32b68d98f14d3246357f3061ea6b87b9161d44188d92e64c61589147734e48852a6574ab91f2c6314768ab2842ecad851cc959ca98adae2584b905bd5b3d4f68abac2614b189123e59cc78ab9aa54d911350f72fcc18b11566c4564a12fa59cc113926a2b69b9471da6245685eba22141ae7a9622b66096321cab9aa7d42794d17623c08f274d55bc55d372c62042e8769595dc2a5971c51a4389930f52b22eccf9f534a2a4b79730fa64c8f84f1aec68c99a61b6be8ac8ab1ec3a9610d31da0eeb791b61456d8f1571913325fb121aa34ccf2a61da18a9cace0651765f95772435c2aced2241b4c1069153314ab87a27236cc496330a4dcac85b2fac18b08ab09d1aa7a92633a36c2e9390825f4f189319e59c4084d1121b4a991617e59cc70d53124e436cc50f2ae83e94d182508beae21da438a689d2142ec3088b11a2a49517d2dd5514705f9da724638d3554b5)
(br 92
(k 8 39 0x1862b475cab16e1566a95326e0f654c4690e1b6b189b98a346c38b38ae1eaad85a88d1da298308d52147b8c904e4f516e35a54aea5085597d34467d8302bab65f83551b1da68c5596324c3b46a87b24436cbeb1614734c7b87b92255c971371f4585d10bea725b4489a55dc5a53b0b39ee1f4b68c510e54c3d9730ab47c9c891236344c188f5742762dc4782098a2455d304334d18f71da55ce398f382234c39632fe62c5f855cf74ec489731a23045a8a918a4a83b5472c22a44886d8d3192b691b2e256cb18b517e7a4c1ade2b62f4c88f526e12a698a12fa214b8a6a0a917e51cd885b1ee314db16e4e859cad8973b49c8bb9a63dcbb15d13a724c09b10ea6bc5597b3525fcbb9632362dc4d47baa6c281aab499a4d4d287b93a56c8f8c51765882fa769b6638d7)
(br 95
(br 99
(k 3 2 0x9ba6a7b8cd)
(br 174
(k 7 44 0xca784e19ad07213c664bb43a2e64083b13b2ae4483d0bcaaa4988f19933cc28abaea276438792720c66d876ae22aaf484eb9a26a5b8618c91ee4b85bad2156c087bb4e0f233c6dafa6842ad593521ee5694d17a0e21825b86506e1ccaa9891b64e466ace27255c7bada11a2dcd11ae26e69866b0646c4891f)
(br 180
(k 6 44 0x6d234bd1596b449a17382624c08713ce6945888512e19a6484a97660c29a66afe76ccb8cf2c65845a88138e7a468868afa664c28c52ae36c8d91f3225b46b9772e23045b967)
(br 179
(k 6 34 0xc69771ae0dcd898f3a6554368628369da549af2e6152689610c32dc3b53b0ad9da5a86d96d60c3d57917b604685970cf22cbea721146a8b11063dcc28c9182334d9971)
(k 9 48 0x458832c636cd5939046906548bd9a6aa86aada102235e90cf6842a5a50689aa5a854ac21b630c4690e1aa36c9734e27255d9716d2f41fcb992a29ad19a916126e30deb06d93b3865e4b6aaa20c4b9db0b5355991372765b58117b26a4dd750db1862351f09d35c16a315391c574cbb09d9aa30c5548b0a936c698bb10e5d4b691f22429a6a90a1a34ec2aa41af6bb8ab8d11764985e8c31da5ecbb8d10ed2d4459973c6ad86696d19f56c4a9c513a25c439ad2b419e7694d33a4d46b876ab62aab09811122c65691f06d5b41da9c96a0ed645a313b5dc228851aa3358b061aae26a58c931b621c1d91f2da33cc90db2c42d49a87bac25b48f8d75c42f622cd5199334678534cd0bb1aca131e7a41fc870876ac55cb51af2aef5856ae2086d48adac21aa6d8ab9a269c3dcabb121a6588bbaea58d6f1571aa24cd2977332334c08ad2f656d8313727656c688b535263c5697132e6bc8f8c0ada162418d734e584ea97732275cd19831262de3b58912e1a6edb0a19e3dc6a8c312655cd998326e25c634bd9761eeb6850aea3443d4cd32e21c5553b17b724b898507a92ebf9612fa22d5913718613a2f45d9aa214588872ee2de689db12647c569561b618624c5da762d42f57d46c1ae2d4ab97b17d60cce9bf2e25d4b7aaa7ac148aa9355cc4d5a334a1aeac87b942344f498115a5b48d8b11a645c4389512e47c5d8db2b6608508f727627464977312314b08cd26e47c438ad1ae74c4596e0495542f8bb1026bcf49eb34611c6b96d2c260cb79a906663c4297f16f6141c84e85633c6285889625c6988f10e47c2755b02ecd310a7a84b2b44a8b70d511a558468ad26e5491716330c39633d6f05f6ac8b0f52843d45553522e5a86793530413a36d3b46c91)))))
(br 93
(k 9 34 0x6183f91ee985b332aa88dae66a4b88558d15b42849313961c354830a16245646daf626a6088118e3b4554ac8f13524a85cd552da75ce39b1366156359a360c5649daee26e20c2f8c71aa5dcd88d333423c36cab21c4e4b68952f62044286694d26a7355d1da284f68cf2b429aae8d30f15b58106aa6a5b4b104b96f5646d87a962604e48d519a5c4c195519231c1f97d236ad8ac93b0ab4e476ac215a55418d4d1421ea6887a99a1e25b4c50cd63ce1847ab61424683b85f5fc558688f51e25fc3588d25c334872743d46d85d1863b47b8cf11a1fc3b58918a304589521b605d56491366694688b72c2554354f719a4586348d9752f4c79e7076624418852e224cb09912ee5b44ec9d0d115a3b4a91825cc5749c96d31464875dd52b246cd398f0ca33cd51756043d5850ed64c5898318eb38be95b18e5ecf09630c72dc5596d2366cc428c50812b65ecd31da5d4bb9712fe644c19611b618f575675a4152768f713a2dc3e8a115b59c5e86a95a3c4b50f71a259c548430ee2d44a9f71265ccd79872ba314b88adac20fe59d770db64c4d58f15558c5dd8315b29ac48b114d1e4408cd2d2614608d535c3d45cd8d1e22d4bb9913025ed1f)
(br 90
(k 8 35 0x951eabd93717b46ccd26a1f4e08559ee79cab8768e1584314c908f0593148d0be9ea5b45d55b2f43dcd10b78abb3e3c5473b2e389cafe0874e5630f720c34d830d1161334c70cd62c4d4beb0a1ee4887b8ed0e1254b08d1192314c295724c1e266a761423c4558d31ea31c489852c42dc9d0ed30426eb18ed3542a47698b17546cbf8ba9c23547b9b3106274d18b119a5c46098519231d670ad9da624548b111b2eab397d2fe72c789a51a26343e8f716d55cb88d52c61da6097b03e9eeaa9850d15843245b4b13143dd831532dec58508589864e89c8ed31d791752da584c19ad2fe284b78b719a2ad8705e9711753b4c497b3823dc5b957122204688b13ba6644aa8e54cbb98531a62c608c71aa4ed690669e90f2344b89d71522546c4bd2fe3d4c1ab66b81629c9832f47693b11a74caa87693a45cc78c930a214be98d18224c419892c22acb38768d15a48d8c72e2604344d52ae2b497)
(br 78
(k 9 33 0xd10ab1ea4b88f1b62aa19c59c23ccd384a1302156788508ab2443c4344db3043c4b108d0db1573b43c9912ee68cc08b1285350a118c2ac7d0c11dc2f4850ab1fc3d45e96729a61cb70cd3242acaba6a0f27a8249cf5bcb18d113525c318abac274cae8d536c1947d0f50a130c910ab17c3545706d324214a91824dc469771e2628254d10a9314534a11da47c93061ace23c15661ada1f44b84b23655c3291f2723444d487182314ad0e113904f3142c53536d830db2f63445091f23668cc096711226e5689b9da638d58c72fe2ac2b91f3ae71cb085f3c624c468f11926045696f34654cc58b10ed21c9a93763c3144d4972362340f96f0fe18663876aee5f4535373061dc6a87a962214c08ad0c7334e48c90ad304bf8f13aaad8b795d18a5fc4dd7b17f3b4ad825ace10e65d1b0ad26ec498313731c2f29a9622ded191f2c261cb6b0a30a1567a8cd27624cbb8c9a6e2b4830d111e59c4e4c51e215c288b70f26044a8629c2534ea8751aa32467d5d09763c56cb130611f30d570db63423cad9062cebb8588d564c20c6285b9aac48ad98e2ceb0985182334d7)
(br 80
(br 85
(k 8 51 0x6298ac4ade21cae9a63dc42875342734059eb08e45c378db1554d4b98ac92228ef387a9261865d4573ba06ae18628ee0f27686d8c61f4309830f72dc31ab786331219a5e9521b6c78a98328db57436ca93243149b91626e2728f8ed0c2bc86d9062ba3b46699e0d34dc4895a1375bd970db17717362cc79790f2724e69ed1b6b798915ac88668a95fc4dc708851026ccee88b31e624679533325dcf698d3266444dced5a44dc4dc9ab1660cc48ed6044dcb498361417a36ccd4ec54c20ced46c4e46198219a6387ad352c478987)
(k 9 45 0x15356cb78f12f4ae847cdb62c388ed0adb3e549c936678cd78ad31a55c8d89c9691e2384ae8671227ecc59d1366604d78ed1eeb3867d5b2d24dc8f9631eecb89a89ab1a3dcb185d53567d870db64c316b4b0a1863b53b076952c48a98fa0932f5830f113534cb10cf20c2d2ad846cc991e76cfd863106b38aea762a4cd07a98625440981067d673d436d3534c29adfb1a1a63f86195226e30c48b5629a4d5590d361c4e5af2ae47c36ca68c358c3e9831eebd817a9aab6564678770e22b4ee9ad346724c19891526bcae9b32ae47cf7967302184b498d32663cb186330a65cc88f131c19e314ed16326e314cd05e13b30c334355ec31855ccd12c18a6689e5641d4610cd3dc3f8c7106174c187d55415a6398d2ae3347b9470835ec51d67236b998d12663cc59a93ba7b4a991f26a2b29c9ea2725486f32655c9d825392574e69631da1da2a5550e21dc3a8e10a999a4ec188910963845e935314755870ba26a568ad9ae20cc187d0cd2c4b991a12662c8d93b1dabb8548bd0fe17430cc515a2c46698f0c64dd7f0bbace5a4468d731646c4b97f0bd47c5695d18a5b87b98b2763b46686793b59cc08ad16f2d2ad866af62c4c38c723e648619531a61b49b9171522f4648b9b1e0fa259a71575fcd191b34270cbb9831060fa678d71267a451c678cd236b38baab6254c398115a47c9c96918e6a45b98219a5647b97523618c3f89b97a19a244baace1a62f4c2b1a17ac08aa96728e5fc549571555d44b95312a47c9c981126734d49822aa3e8aa95726e3c481137302724ed9dd28e7c4e796727224423cbd0ce78ca987d12e4ecc7ab61a6568c294d182b486790626a25cb122c2b436cb70cf16e548f72763043d55508f1da554cd0d35dc85))
(br 194
(k 6 27 0x9daaa36c67c9bab65c4c08e096362cbf8973ae754ed8931555644dd690d7b164ed5d13b26a70cad96f6a4c3b7e5bc5898338a65cb49a33da63cba8871b674cd397f2e2644678e130ec68aeace2a6b6876a365848f8d7)
(br 107
(k 6 17 0x16d4d4384a90f517d2a48f96355c3d555135634db2c663cd698312a634708be18ab385b55b5a423d930f1304534c4ac2354668548cd2e24d4628291e224c3b88d1925b95d)
(br 84
(k 8 37 0x11f1b64e49d9872b65ecd11da1743f8e104b9ea5684aa6a1b625d8f0d11b6b882e895664345a5139186d180f66d99a4785b90a18636c298931e21b6559a51ee5e87a8d12444e412e184689b65b90619a3448b0d133c344c71823d47f38263c8f9612de244d697128e0dc2b9a50c625454c7b063956c48853a25ece49371a63449d877126304648ad2ee60c7898a2f61a6344344b70d12a662a723845eccd13b5dc648831ee5c4608c759c51c9d8851a22443344598a588ba83296115323c9a82fa6e5f4c49ea2c581)
(br 91
(k 8 28 0x36d672c26cc2d2b398631ccb8cf23647c1f58b1754e4564c52c61377453b09715622cb397d18e5ccbf95d2721ea62aaa17d3dc7a8bd64423e7b8791165bc2b9630a21a2aa8b7b123144185318e4dcc8af21ea2b4aa9670ae62c639e3186272628535b41869b8d354c54c334ab2f21c46789da72066ba88b15a1f47090e15619a4196d062aba5f49718e47c9c870aea316a98bdb02cc85588d18e46c6853b1c233c6291f32412a5684aaaa584cb99130e34c254f50c7314ba97d30647c34c8724c2ceba8354955544396d2e647cbeaee08f9b67a93b2c425c668ad2da58c36cb11061f5710a995d27233cad1861e4b98f12b22aa62a6a2aa36cc1)
(k 9 53 0x16923c5bd5d62cf5a6e5b4214870ee13c8d91f19e16d2b5393b63161d82da669913966c4f79d131a64cb0956d186a8e20d151c4717565c2b4baa6a3b49d830cab23e33c9d9612443e8569060cd26a7a9b61a35b43547a9a2d28cfb0e0bd99a47ac62daab86187a9350f536c8d98b3d260438ada4e4b103dc8f9370e22c4d32ac3e91b38a6949d9d32c220cc08ed2eabc8438468d119a2c44a8b4a6e4ecf55642c433c8f9a62542b48f24c0de5a4d58db2f66987d11f316334ad18b11ebc89ca3619d34db106b11cf593b1063b4cbb8211a0f52de46cd09873be18c8f8e111b5b48f1da668f71b616249afa1a62983c443986b9847893056926baab615624cc591b2c236cc90be9862eab0869ada574e883b0ad4d48f8532b61e43e9530e220cb98c915324d7113926e1e22542d93b3ae5848f0ac9a66895b05eb162c4b18952b656856ae614c4187d1da4b8b68d29394d47695d6641e2568955fc33421cb693534d7713712a77468854cf5362186a39691aa1e44391b2c2698232765cc4b98912220c7b8b21a62c6568732ae47cbe85310e3dc2c8470fa7ac1f4c5ac23b4c9858aee624bf8cd2e65ed8306d91e3844aaaa15a3a69a9932fa1648f9a32c6334498ed31c4d46989710218ca38d12fa2b6ba8373321f4b191b32e6449c95727645c6d9712b26944288319e16434d552c21fcbf91f1da458c10e10c30f611a699dd0e2684d187d32e60c7885e98e1924e56d1554d431cb98f15c4d495319f26e5ec61aea2ea346b6ad21c29d83d4cd1da1c57d30e1e2bf9790429b6234ac98226a5889c8c719e4984987f5dcab0d119eab87a92214c3d470ab61b6b185895a62812a7a95a11b2b4cd1a36ccfd8f70f762c3158706e29a2f8c3b0664ca99c90cf634cc9771164ec64c9d8c9302ae861afe5c4b0869ab2554298831825cc768c70f536d67))))))))))))))
(br 74
(br 86
(br 96
(k 2 1 0x23ce7)
(br 203
(k 4 12 0x18b3423b4ad93931a47c7b8e115631c9a96b)
(br 104
(k 4 11 0xe4b39ce2444b8b1534788711462ac64937)
(br 200
(k 5 17 0x13133a734b78ab16e4d44e55b1465a4788cd2d62624d58b13127262c559852a62edd51356244c88d)
(br 90
(k 4 6 0x18b5a49893530a26aad941)
(br 84
(k 5 25 0x26a4c4a398312e5ac578b70c92cc56c8717246c9d97713223c4998911a244789412721745d8c7)
(br 102
(k 6 34 0x29ab495d065384c48490aa1a4195cd0e15dc3dd832665ccbf83d1723241bcab16316722cb70b71868f870aae19234ca71373a2c68698c62fc8d9c10c94c42dc8309b9aa5d84490e262b5870a76192518c7)
(k 9 46 0xf11ecc58b7354478b7876141534910d51a4354991021ea58870ae6186d1878a7216934c2c4f156c534dc8e1194176504617142a8ed15b4d42ce699355ac2a7029410e229a5058d1e21629a91a2ba2f63d4891021a6709330f50f42ceb4b1a0f147d5318d0d55749105b11270448b261221a86a9621ea4c856cd3714385810d36144cc8fad61a62a84a15e354a393506b56c8f82ec6b2b647c9160c1acb595306a734f69953a651c3d93516956c39c912e64cc769a309122c1d8ce372382635411b94d47b899a8e4e462cadaf615424d531dac7869851cc323cbdaae1861a6578910fe3ccc18f726a59847cd51223c49a8ad95e3987b8f116b2dc7990616704d6254126e5d42dcd69ea2449c9352e407b1eaa3af62dc399b318618cc98bd87a4cc7696b1167b4489350b754c47d7316b20c4d4650c355c4d4a09372e42a8812723c86994e16711e5044884323e2c45b9aa5f81ac598833666a8b72723b51b05891f67c7b8a717e2dcab1351c256c4d4791e255c539931623d48f9392c671cbb85530a2e4a98ab2365ad7f0469ea50478a6221429c618ab16b2cc3995b07f4d4c914128e266176a086986756c3c857a8e4d4f695316622cd50bb64c56c730bb2ac4293914e3b464822cd311e3dcbf04b1e21ac9a86955c6cd1b25c3b45b8790c94d49895b16251c8d9391e23d49d16f11f3dc141354ce899326754d784f0ce174318f334c1d53523c5bc739121ce3889316f11e2e47f0618b35745594d00aa38354f50fe3dc589c522e324738ab0aa128a388f1942ad830f52825389a90a4cc5f97f1065cc8d86a95b26264c478771321244189703a1a43c8e726a5789a9312ce4e8489e24e46d0f726a1a6b385515b54cbb8bf26229c9c8b913a7547697312e46c558af2666387390e28215eb498d2c62cebd8bb0f71ce7886549a983354bd8f16243dd932364e443933372214d98b11ea5fc5386f1564c53b0f718e2e4a3))))))))
(br 85
(br 88
(k 4 9 0x9b8e123e51c6891b2764e4628f1)
(br 181
(k 7 39 0x708ed0d26345485f9a2276fa9a11760d6419d11165044489aae63d6c98913761ec15c9d9351775bcdd8990b6618870c31613dd5d0cd2d45dcc719145c8d9530cd18d3b4a113315e67d7515d2f4575813522e47a98715d18a988359a63c48f9a3)
(br 90
(k 6 33 0xa7684cd0c534c2bcc712e12ea987710e24c5d8b73820f43e9871ee4c4cf9411ea1da3287a90623e6889d1223c4d498117a224385350cd2e44c93b)
(br 67
(k 7 28 0x1b6b9a9a2d2ba8b4aaa504b08f11da19a578890e619a5487a87a9a6688578da1a60915bc8f30c4d4b90e117354c5391623e3b47885e9a6c28930c323e3b48d9921410cd54cdb15c47c479661a2388768af25c1a6b78832ec2dd331332fc24d3b)
(br 70
(k 8 39 0x350d2344334d508f1ee1d9a90b61ac3d85f85f1c2539a12721743442bce15343dc450e1634459410ed8be634d309b9830f6bd9ea17e2ec830a31a65b81ec490c61f4358f714e2aa698b731e68c6ab3211e49861a3e26e2dd530d522431434c509313d4bd0ea9ea5cc769332c254d8711f1e634c3ccbf2cc3dc7718325c34c354f515e315591e2155355350a31aa34c448830d26349c8d108f5647894116e68cc397339a25ca991f3ba46c7a8bd6445345353316e16c3e81f276664d19bb3b261c5193123e54c619a126a548228bf1da17c9908f17e2c23c9a93221cc29cd108a2643e86996618c448a91ea24cd08bd10651c8f88fb064ecc39593463c48d9dd28225d970f326a3dcb9)
(br 84
(k 6 28 0x18a47c51cdb03e4e417c8f2fe774798af08f1944cc8b0ed1845983898623e5186292e2ecdd8a3a361a22e86894d2fc3b4890ed2e42e4912820713b49aa7618a4c8f1)
(br 92
(k 4 6 0x66aa6ae8ed26a4ec618d1)
(br 89
(k 4 13 0x5ec359471a67cc5f8f30bf23cdd91f1222dc8d93b)
(br 71
(k 7 32 0x4cd8b5a4f5186bd9890ba244eb8db017cd362d5306f1dc12c850f71c454cb723e2a62a6bdb0e10a14e3c84b0c275c5d83e18c3d4af04920c4c8f10f11b63d4d10db0f530c79953564354618ed27254cc08e123e6a44c8f13225058d0d316f30c7b23631e51c5d86f30e9d84894118f4d4a316f0bd314bf1260c534c7a91f1a236c8d93b19f51c9ab2e1ea4d49c8c514128c578fa1ee51c97)
(k 9 43 0xa718e18e998930ea4c47a9bb13246c7987bafe1745d8668c71b654c5098a1eaa082f96e36671cf59591a2385d51123c49c8b9bb60c717c688f563c4dd9f03718e518850d498a266638f30c21225093910a19c319811ea1aa3291f26226e698931e246ca0889132578708f30af34c7a89b96e15e518aab3214e2b89331e4c42e94113218ca98db19247c448f162c19c6887a94229c6487b12226214eb0a8230c768c52f475436c3d9530af3b46983d2361255518e5cce08d51ea174a08993524e4498891a261cc08910612f5910c51423b4d48f51e61943a93126636cc48f13769a8708c517a47c988991761ea7b83d96e23e5391b22d551865dcc496922e56431dd7137654c08a30ca5d4d48a11a97546486d33263c9895d0c615e699bb16f54c9c8db23624c4c8f123e5058d0c51ee354c882508e0e618a57b060f6cf82f8ba18a5189307b2f42c85e8d20ba328890da214318491762664dd3513937e388668a12ba4d58111f19a3cc9b99111224cea866ac2c68644d124417c8b16f23e2bcb70a15047886da6246c3a8f5274354b08539c2314eb8bfab218e2b85557322c5859132a264308368d3214e9931146266688b7aa636c498e593131e8f85bce12ba54cea86319247c6d8f52748d8f161418e6286291b51c7a87b96e4d447d5326236c970f50c715e3c4d126a2f43286d20c2dc2e6a3899b166acdd8bb959554989850ed634af1354e43549d0c2aaa4889b9460d61a85e90a1eaa085b06b18c5bc891321162e8bb9260d66498307615c34ca70d33c48d9531b66044b8f764c5d42b29badecb82ecaa8f715d584988d12bc3d85b28215c7aa76366d189b8b70da68c0d85d0e6644c48f52b23cc648a1132204dd8a71553342484517624cb497510631ca08a32722b24cc9d9393146886523e46cbf))))))))))
(br 90
(k 8 56 0x5847091e31cc488734e7d4d09933ba63c799953465fcd48f8ac22c2b48b0b8e12e1e640b163ca3cc6488720c335e91c5272e08c5b062bc28479946768851cd3dc248bb1471e66988926235c5b8699752623dc998af10e62ca71950f47387d1e22726a4c68e71ae215350e731631659ddd0e760cfe91b6141dc798e72825ac8d9693aa21c648f73129d831ced2fc18a768ba1da6bc1a8772c61ccb49852a621c649830c747cc98c7a3626a9d9311e21e4428450722dc1e8650922ec6988328e2fc448f724c30c3853515334c6b97a18e39c7b8b08c759c6b93a0989a65e9370962ecc69950725aca08c92de624428ed3d45d4b90429c26887540c428849624ec99a1e49c95316e1f4b78d726a47c38866ab63d4fa9a102a2e45e8f13524c4a09dd2363248d0c918e56c468bd3043b42bcf516e39cb198317e2748f96736a26ab796b176c084c47a8c11e25e89d2c455499)
(br 87
(br 99
(k 5 25 0x2c48d85fa6a4ccb78cd26e236688689e229c8f99330218a46ca10fa4c4608f73762e4598b7066634d98a9)
(br 67
(k 6 25 0x1ea51c7693126e3c47983ccd356c46ca90f322c5b8831221ea7b93b30a39c3b8b10f14d45c8991821f436871)
(br 96
(k 7 52 0x2669d93538e784c38713ea734e49ad1ee064ac9991a226e5b862b265bc4d56b3025d4bf9b51161ac268b91121dc9886710a11cf28468ca5846b91f2e6ae86ed7b2b25ccbb9932ce51c8f86d0bb2dc3589d98a224429751167555512e0ea4889908b26a5e873946284538a91862c49c91b)
(br 88
(k 5 23 0x34cd522c8d83844b24cad97f2626640a8c31e26444c8bf13a2a49a8a71424e463cc51352345c93b)
(br 78
(k 7 35 0x490a153476840a6a9999d0bb5847b9395541e6708a6ab6c48768ee08f38443066a9aca87ba6e1555bc66b220712859904f2142858d23e1aac78bf0e139c3846705986b13c39ca31cc1662792626a44856c4f18a4b8ae97a1fc2cd410c529c4d4aa89ab223ccc98890fe1dc399890ea1e6a08a114e10c7b8da272504644bd20c2846506a9066885b9524c45c8f5)
(br 92
(k 5 13 0x2dd3b1ee3d4488991a235c8f869ab622c548334ed3145d535)
(br 104
(k 6 33 0x5630d6706b554ad98d19a094d489331e64cc293737223cc19c234c4496b0ce28c8f93914e1dc3e8bb2361aa7a8c511f3c454991)
(br 62
(k 6 35 0xc51ae132ad848906104b393104a3664784d17b1848f86bac218ac586287e1ee298a30861d43148b1e219ca38458e6146378598e71169d8378d71dc35d413022a49c8811421b45391b)
(br 91
(k 4 10 0x6191b1ce1ae999471c21e69d88b1473dc4c8a1)
(br 69
(k 7 34 0x5f922798e726a0e6ac848b3246c4b85f8c60eaad84126e1ce3848506f3dc988770e120c0c551cac87f3548f1461945385397a18a244bb1e21c25a4c89d52ce1258109114e23478893236c6876a8218623ca111217e4c8b79ea18a5483b8e118a38862a7202b51d1f)
(br 84
(k 2 2 0x33461899)
(br 76
(k 5 22 0x358d6ad98d0e21ea6187533235c3999332217b2fd3b35434d1b23e4c41153911b50446c7714e284ca8a3)
(br 68
(k 5 18 0xa68e11da1c27991a30ccc85d94e1dc0f87127225c42845282244788e7)
(br 143
(k 5 21 0xe167c4b18a2ec7a8730da56433991126604315393266b4d986aaf65fc314a30e1634418f7)
(br 54
(k 7 33 0x388d7574a68ed46cc58bf30a6bcc696b32264cd9861a760beaa8ad9e610c3848313b4cc9a89da6e0d7535870c339c173354c33066bcc78970e61dc6b8831ac28c598ce03634c7f0989860c635c6b2764dc999350861a48f16b26e4ec7986131a1cc219811352fc318512621947a8670fe20c37876aaa4986691b29c4ecf70509c29c83b4e150433485)
(br 56
(k 5 17 0xb48d75745f95b07211a3854d2624e4408a702628c3f86b30a2445a4c5)
(br 181
(k 7 28 0x9d9a6619a10ce63c34cb32361da3149306b6bc3b5e31a57d446d9b11b71c19a769592ec2fc830c526a34cc6b8a35c4d5750c318ab98b49ea1c23d4bd069aaac98ae866aaa7b8b3b0213b6359115d5844cc3853b1da18650b121ee7888d8d31da3d541)
(k 9 41 0x17a0de6a8f30860c551c9dace1a62c8358c21aa8d9cd32210239d550410d6ad8708e71d4334a10ad8d634c249b31760f47a91b30c39c9d840ab62841e4c326e644731352f667c3a8c51661a4ae89aa7627631555061aaac887a942ac85a4a68d646c4d4f514210d810cd1863c440b1226a5a4a383d236102708a119c13c2f4f519430ca70a7186384269ab35246c9d8f364c1242f9851ea1fc789592ce184c093528c3c47aa7218a0ce5e9ae0f31bc618538e6c6846d690d33843993334e1e26286a8bd64430c7394e26a1ce42a761463f834a721861e88d9661aa7988d9ae1025d98d23c3547086f10a085354d988f46c3853b0c30b24c46998a3424e5cf0f3634972d2cf89aafe4cc488850ce1663986ab1e3cc4cd6f17b10c6a5b30912d2c485346f70c5a45d92e26ed286a87a1aac18b39ce664285811395dc62834cbb1aeda8acb2229aea866b822ced786194e176c69930cd4c44d4b39933766bc379a914e4e53b61c12c19a628d634c3155b1ae46c5d8612723d56101c2349aa584c303d284408ee1aa35cf70599c259c668a11ea3c4830ad9064ec518f55044ec30d5b33217c0dc6f0c61dc418669461a66b9870a34d435d3913b332ac8e70ca19a184a10cd19c4dc684d52f47a839c9a896a689db1a2c24ec564650b359d330d52362f4b38f135251d6f17307f2cc3198332646c9c86a92e2f4c6850906194bb0ce8f5125310b30d346ca70f50c31da70a821423845e93b1061a4298bf14e1bc3197f0bb3147893531e218508ad9c26a4c98a32ce63cd38f53424e45e86539a7747398d2623c4b998728229c8db221762ccf72343849a8430be1c240862a762ec1a6628a31a45d5910c55547b8a70f72665988d8d30d2c683c8f130e64c7a863102418698a239c93))))))))))))))))))
(br 89
(br 78
(k 8 38 0xcd584b39c263cea93726a2dec19d70921fcb1839d7b3063b4ea9632ae3cd472621555fd3b0d52144d4bf0ed24c384f714647c4893917a076ad670a821554d4c49670f216e668a73867546391f1e2cb85f8f72c635c8308b13b2dc970379c22aa9a87091e624488f717a4e4c385fa825cc3846696728ec783f9267543851f3023c4e68856442c2bf98f46c9d8f2684d386d3325ac3893130e55c6098f0aa0fc7881910a4e4cb89326a5043089700a1342c8f710623c738d72a42f45497618e25c799ab3064c45e8a932a3046688505646cea8591761244991f17e3c49c98a28247c989672c45c8f5)
(br 92
(k 4 9 0x37646c8f88d8c322c5d96b3164ecbf8f7)
(br 71
(k 7 27 0xcd1ce3c46985b1ee116708c70731ec9c94714e46cbf3164ecb59e731a316998852822445887ba6a46c639bb272c78768d30d3314384a96142fc739261a6276709021aa3c46288d2f43347a88d27229c488c130c29c708e71623dc9a92e1a60f6bd8731625bcd99cd1828f87394623619cac86117e3dc9d87123e4d48709d9aa19ca08439a62444591b12e3049c8a91465d8a08e1322704bd9391ce4d49b91f1674ed87)
(k 9 39 0xe61fc258b123639c698f75ec5d88d899a6a5f88db160de16eb18e10fa3d45894123629c9c86a9c75753b0bf14ec783557b47c18e3d93527651c2d8550e261405ca723e618930d31c22366393b35a9d9bb2ce634b18f73167542fd8f0570cc2685506b1840882b0fa19c518c73da17e8d88330e664988d739a47ccd2a44d4a391b18e2841cc7baaa6082fd7529a5545d92e0aaa76bf98b0961cc324bf18247c9c8bd1864c4548d31626283144b26624cac98331e4e4ba96f0bf28e2dcf326acb8628c317e1e25488d8e755c3f83b4a94ec2dc3fbaa4e43545f9822c417e62a6a0fe2fca33b61463c54117f2c62fc62b1e1620aa9d9761da39c1c4c318276c8d9d51d43849713b20c1fc930fa07a9a6cd8f10fa24c60a3e29c7b9162de58cae88fb1e4c43cd7b16123ec38c493355c534b117a3c49a88fb02266584b1afe0b647d971631176bc8b13126a628c10c356419a5f91b26a574c7a76b587991f13219a3398f12612c7386f11f2c4408b58d31d447d590d34c44296928e30c4d4b70d31c2cb8970b7a8e8d85887f4ec3888f982438c58c30ed39c6b98f17e2ec3b4871333dc534f518d16e5ed630335915557715516e4dcb1b1216eea8768cd19c19a378bf0c7584618b73323d4988c11ae2ecee8551ce3c4a90bf1161ec3cd590924c863b0e0fe2fc459062f64c455ce118ab385d92e19a57430ced14e19c089354ec1cc5d4bf34a12cbb8a71321d46393130219c9a8d71c234ceab2e0fe4991b03f9a630c738c139658cc193b31e35d470872ba5351f0f54e43d4a69352aa24c548f7272428574ed6141ea4695d505950ed3563dc5f91f0bf31491))))
(br 92
(k 8 36 0xa096e5e89728e69aba19cab98326e2ae458334b72ba3d869b8e6cc3dc6a8961523558f0ed2c62148715d17ebb8768ee11e5184dcd55fc2de5b9221ee3e8669761aa0fe354f524c3556b0cd4ec6b93126634a1a654c76aea2dcc593b1764e462ca94d45746a9352de2dc6687f31435a768aea3e2ec8d941262584c70698da3dc3e9320ed2849c94707a3dca096b1ae4e8508b70b75044c8bd12647cb086aa8e21c7a93332220c5491b09d9aa6691a2a64d4a389318a5a4c116216e47cd1)
(br 88
(k 7 23 0xe11eaa696f1fc35c8f3169a87a87aa6a4882ec3b9173d49ab1217b3d4c300f9ea31a789321ea3986a90a2662ae9a97f1765f87a85f9a64389b89aa9a1944287310e55ccb99132625cb193a1353d48d16734434c4ea8e1ea5389a8da14e60870a722ea6281d54d11a5493b)
(br 96
(k 7 36 0x314932fc6b85fafe56cab8628e60e6b789a8961aa369531a619cbb8738752842fd7319247c142aaa8e0f72de574d55a426a2dd5d31aba8508d6176314a388d1924b8574b720c2dc3dca12d25e824c7b9aa2f4390ca26a32e689461aa4c88f88f30c3cc2f4d531c51c23ca1604244b7835cb75548711f0f3234ad87b96e30ca92362aa9c8a7)
(br 78
(br 122
(k 2 1 0x56d37)
(br 54
(k 6 26 0x1aa76a725ccc558473850b121aca98aa8d56444d5810e11842fd6f11647c28d410fa20c3b8f10c51c2548354931aec98548ea0fa24862875302538d590e4c47b865)
(k 9 55 0xae96f29c989590cd16eaa8971b647c47c870db68c2f44dccd3063c4c98971e67542faae2deb1870ace2debb8669774ec0f4988f130268cea91f2727147b93b62430c53a8216723cd51572661aa5d8cd2fc3845396713b16e5f91626e39c2e93b2ee25c755552ce58c8f8f31353b45504391e2765b9591ce29a5e8d551c29cc58b70d52fcb782dc9b9aa9a8bd65c1c2769591ee3344d48fb1273478973346604354bd6442fc638bb0924c46d91f63c4ecb38250960ac9a8c71aa1ee5b8d71763891b0439da4d49897f1e617e2dc8b31e60cc48f1176b596f4d46a83b42a7e4648410560fcd29773ba75cdd93b0ce5fc13cbf05e97e518f31392ec284552d617a3f835470a6a1048b0bf63c565530bd1dac889ab120f26685f9120a123c490d51c43e85bd3359c8d85eac62bac08bf9551aea3876b9a1da28d410bd47cea8f156c17c29cf71e647c35447cc93da754e130e276c984b27260cad98f09255c408a323621c5d8ed0ed25d610bd1352fc2dcd50e2428086324a711e754e10c92fc7304596f4d432ae38f72fc8309a96e0f6a395314e3b8d103529a2aa9c8713462aea09851c94d40f638b3210e3e82c87130ac685fad63021e83f8d617e4b8550cd46c17e76ace19ac586d8ba1344288b06f39c30c66a8e1863089d90607a4786d96e29a36cf72622ae6b83a9a21b65d8f10ee5486b8709421c25e85f8bd2dc9891b0d622c6895328e1dc930639aa2fe6b9910a35dcab87309211458c9331e1aa24cbf13b7544cd670e122c2a8169861c26686aaa6137574c49a13227d5610f11864b81c29a95332623cc787712232424aaa5391b1591862aaaea722ba5e91f05e955355472622a4c50ed1852aa509812726943dcaca6a22423ca91ae15298866b321ee499970c31442ec7723614ea08491a23c4ae8a31221c465)))
(br 67
(k 9 41 0x1892c24dc8f88f2e63847681ec50a9a504a918917417e508bd1143841a8d765c16e5d9060cd2fc4185fa3e398a087b17a3388d98f25c1845393132e328668c91333849b8ae14e3cc2e8b711e1cc3391a1e22de69b0a2447382ed374d41daa0876a8ec888daee4eda511e19a3f9670c24e4229932de1b6ba9613de25ca391f1c21423848b0c35a44184907a2444dcd31ee2dc6b959236aa87a8e10b765c9a9570ce25c9d9391f40ec47cc794e25cc19572c219c3989127627807c419522365b95930a4d4999370fa5dc4b93b1bc32423c611c2234698e208a3245b9630bd65c990d71ce23c770d31323344b13528e28eaa94111a1a6c78991065dc999372b265cb18e727225d5305123e1b6b787a97e1ce458670ae1cc64985122384788653442fc9d8bb1a24987096f0ed23c338712e66a4c789117e2ec3dc990ee29a6889a90a089335a50bf60c4cd590f55843353b5ac1543b4f505497e46c2499a69c4987d1352f43355d195064334d10f56942882d912564b084b0a92ec3b4771354ecc29530bd24434d6956c264538970ea67c19a2540a1343788f10a3d49a8d308f3346886709e1f43d8e10926742895d0ca244ac9691e222c6d)
(br 95
(k 8 43 0xac832a49a9da36cd19cd3726a4ada765ccb78d734e5343349a97610c1eabd83d19a25854b020d72a4b09376142ae54849664ba89718e47ca088f2723dcac8d31351b64ecbd0c31da36d8913b1ea12cd10c724423c999aa1aa3dc668e70e728cb70490d311e10d571ee39c998d507f2dc1866a92219a68876a3e16e41869ab21764b8769461b48b0ed1aa1a65b926276334624ed1aa47ca084596e1aa4889d8a11da5ead614211634c3c9c72ba6a89314635c35cbb1b619a538e71973b434c4517755c63ad21b60852641e48d146768d51ae2dcac8bd122628699391a256d1b)
(br 65
(k 7 27 0xad937564788f55bc3b51f28e234285671ee1ea11a5e99a1ea4d4acb221772ec5090a1b626e508a925c51c9bb2e26a9c89a8a91eaab82ec971aaaa85d8ca1ae1ee5089e1c21762f9161429d83dc238144f710a4ccd496f11a2ce788e123c799910aa2a47a96e688a08d72724cc9bac21c24d46691b1e622c5b9461ea3345e8c71bc1464d59f2de2588f96f1b431c73)
(br 69
(k 8 38 0x61b1658c15cb718a142aa8768e218c358f30962664c8771332341aaa682b9421da3c57563430c54a360b718634c799172363dc998d567ce195311aea8284bb16eae81765097a1a6628ba0c52dc530c52661fd5b13325c0e08f12dcd30d67a8c51da235690a91f42849a95d19a9d834c26a5e8be0cc8f2fe3dc1f44b2764ccd283f07665c2888d23607c4cb1e16e2a5610a12664287094703d3343f86f2822a4488f32aa3283d4bd1d434c548e10e13146a81f2c213c1787f11a1f479aae06307e5d8ce31e176769ce31617c468a0a7639c9a8c4aae76c8f94e16e4987384998a29c314bd2c21744888d1e6144788b70c347c7b8990ce4dca306988f94610c358f730c4b8e70ba2144c8f51e23683cd4d27608534c9b9ea3543e8910da28cad99132e12c788e734419a6194d1ce19c469971aa1f4c69d52d64ec7b8970993d473)
(br 181
(k 8 39 0xd71ea314bb8f167cb791f19f5a454d930ca31ac898114155c504708ed1912dcbd0a108f1e6c78ed6741422f8799ae338bb8de1da2b8999aa23e5bd8513158c2ec768962ce554990669522ecad8bd18ae38205672442f43b5352143d49995756435c731411b43b4644f51ae3544c8bd122314c30e116e534b1b4a2aa3549a8f32c66bcd48b3bd612d970cd1aa6dc3e8f309654cc78c51dac5899ac217663c368b74ec1fc35c9896f2dccb98b0e61b4d191f0cebf87893b34424c6997f1da2ed830335332dd73)
(br 84
(k 8 46 0x5bc3599a3d5392c66d8bdb0e18e3386dbb61b6ea8624f54c4625350751843249cb3264c0ea989551c4d197708f96f36d8b0a365c4d4e583326e4ccc4b06146268631ae1dc688bd91a67c28d5b0c31a2b38911a61146341929a9da4b864853ade8d85dd6f11a68cc59d53124cca3b1e1922e8349751423cc9a98a07a19a6294723c07f58c7999a1b63849b8f35bc998c72dc26e7691f32662c988d71a2c284e4ed06a4c4798f73065d86b8d118a498f10e10e134e1d4499770ee23499937342508bb504314b08b72144d4769310ae4dcaa8c52642de2ecdb39c18a325550c93353b)
(br 73
(k 6 25 0x2991f31e68cf51322846286a9da5843d463cd362c3d59118f23e68c29b2607663d3b0d318a368618d31ac384650adaeacb850aae39c2ae4e48f4d447c9a8ce1463989d8de2b6c18a7)
(br 70
(k 8 39 0xc796f1a23248f97f0ee734c18972ba62c25cbd97a6954d2ee0949986baaa1a6ad8b7ab20a728ce10c950447c710a39ea4dcd50ea8aa2e8bd869992354990bd4e4738668aa976768538f50b72853b0c48539daaa8d70d73544b9392b22647a9336641421467999a3846b8c19aa2dcac98a1a235cf11573da0eaad93b0ba63c98837b0639c228a73126bc76a6a0f117a6986994e1a64c8d114639c9d8d519c28c3c47994e4e4338970a314e7693b1c23544c85728239c6d07999a3dc709590f729c7386b9aa26a5b9a32e61aa4b8f139a6a4a09dd2363d45eb222362f428c9a8e730c7b8d365c3b4a69631a63d4a089926a354bb9831ee3c4649af07a3cc2b88911f25c3b93b1ce1fc73)
(br 76
(k 6 27 0x1a63d5a54d49b9331ce144aa9930ea1a45fd670c246c3c8772c251c2b9411da18e6a86946a85d942769f523635cac98a0f523d3b0d526a754b391f28e5cc5eb2208f9daaab2e146c486d)
(br 106
(k 6 18 0x1671b647cbb137224624a68d130abd8668fa4cc5ed551c22ba3d53b09731c1ae789893145559117562c3c873b2e18e9a91b)
(br 34
(k 6 25 0xe11a61a4378971ae4ccbb9e1322504c68c72b26541fc6685ea9a7a862aaa19a9d8629e61769a83a8c218a788e70cd65c4287d)
(br 173
(k 7 34 0x1e218a4b8611ce324c30ba3cc398d70ce1c21794d1760e28f87f26e5dca32b258c3283d2827546996f0d73d4324628e11a63324dd6f0f559c39d330ae94655c999a30c2328b18ce504ea8699ae0fc3d58f13517528d911354ec35d770ba946cb851ad2224d284110a5e83c4a11635bcc704d14634c3997f28e47ce698b2760a330c3a98a2f46b8f11ea19ccd0bd1b919a768d31eac08378a31ce31d830769c2b08d1)
(k 9 49 0x36c46c7f0f25b8538f52841ed3307328c1ac5d0d31dc2dc2dca1624338618b71c42dcf10db31c9c86486d942768910960a313136ccf8c73224e4788853b4b386d8ba2bad383daee5641e8d71a26a4699611922dcc509111b54d970c703f96f314429b635c1e8d31e22dcac99127264c564f54d45345387f06b8fe3d8f10ce46da30ed0a330c378ca0c336ccf8b70d63cc329372663dc9711b504359374dc6394e09a6989cb260e4ee83107e6185089226ec386db2e19ad28770ce6ac9885b1e618a51876b321c232853ac218a388508c219a5b8628c60f47b9331ae0d67a87a8c53443858d0c51469a8698f51743148f8f525c25c7d0c52144dc7a9972624cd811e25048f0f51924c4a09912ee29aaa89c9da2443c53326a5d81a65ecc6937534cd8793465649a9333d49c969153314aeb0a1612ce604cb84d26269c249865047b8d13123d455d774ec15531665cc191b30e324a32ee28eb798a10c448f70c219cc083d30a344a686510a4dc698f528226e5d9330bb634325351e268c9db1e39c1b69a8669c20766989bb3a24434d830d33dcc98d739a754cc8f10ce56434d1f1354e454c204baa62d48970db2b2d289896327221854c8f2de3c45ec619222989888f9b62a69b89762c674d111f2a623e69b1e3164cda30e713136d47070a6a34d5716346c3d4698ed5842365ecf512e3b46b870afe2725d8c7302584998e759c4d4d693117646c2dd4713157435d617744c4c78bb2de55ca38d1122bb86890a0639c24d4ba9da6285b9121ea2de6993534a33448961382c885d9a531612c3386b31e28c619571c23c453a8211e4d53b14726a34c3c51b65cbd))))))))))))))))))))))
(br 78
(br 92
(k 8 53 0x5e57b6155d2faad9311392ba5b59513b0f45fc5513b694a08adb2e2bac58769161571573827a9b6c49ad03a952b18ae96d29c62d5316d5844d58f3264dc669470bc95d0f69a90a2ba23c6485511426a6588517c23c5b0a08bf8da7a8c359c335870f50c34d44d4a09672625f86593517c36cb134a152c58a3ac6b78618cb276734b39632c21b6a09220b14d5831352ce574890768c94d4c71470f654c588852b62a461a3e1da39c2f84b11e31c228f32c63b84d4cb10a5789d8a92ba5d87d03f9314d4c50ed26439c6392e2cc2da298b323e2644588923439cb51391e6624d715324c55c4197d3dc58c5696e0b52ba7688b18e54c538971266089a8d75ac402a0b621762a4d1)
(br 87
(br 195
(k 7 39 0x56c598651e26acc489932a3dc63d7b11e5bc768a31423243183dd352b43d47697b5ac2ec7d0f773430a768d55fc3849aa762da5059116d6343dd370a337ec982ecb31eab086b86b0da5485d96e2de3dd1f0e11da448d106aa9a4dccd0ad1a2638688f32ac4ec798aca6e31c3296b0462f4d79b111a5bc558732da1dc4b8c91ae6248f9613662a4c50ed4c45345d87ba764c4b794e2b64d4b5)
(br 83
(k 6 22 0x7a8ed3253527662419a768d11ceaa8998f56141e23d8f314c5545b4cd1eac685996a27643878a3619a3e8910d13143cc7717732c1da2d55529a224419a732267456a030fa3dcc70aca6a3687aa822649891f)
(br 157
(k 7 39 0x1552b26c45dd3713318aad8bcb8a34a3856b0c551c2aa5f8f75844b84696a1bcd991b0ea26ac089a902132328709461374d47895a2c2c997d1672c256c5997d26e3c58f1331da56460d355fc2f646d5526aca8aa9370c2604489560f7384ac9672841c29ab222c26344c8ab142194c28ad2b67349b97d2fe6ecc891b6242847d01f451abaaa8bd3342b54107998a2b4b70d518a2dc771352a4334890e721c0e13555534458931)
(br 181
(k 8 47 0x14d59ceb8730f730d0585f8ce1941ec6315a324418f31961ee3b85f90e18a5d8cd102714f29952fe5f44c8853ba4d4d89b91ea2ac548d1177564bc8648a90de1c4708872e6024599172f2314d28c2ab25f4448709a21524c91f34e5dc988cd1e2cc8a0b6e1a25e89996e31e1ea2fce28f335663c5d8ac99a1aa689851b171cbcaaa22e5e89ab125745b9c926270c7891f13269cbb8ad236bd899ac20b71da46c6b99919a5bd551a1575930f51aa1ee9a98323e774558a0ada2dc7889310e69c5e97315a654bc899ab23449891b6445ec9a8f52c41aa244bd8e126222e658cd10e694ac8709a2724db97716e614b0aaa2eea091b1e22b4ae91f634554164f731a3d46297340221c5056111b64c048891e224c6889917a2dc569311562c4b51352f61625b8cd2c24c581)
(br 198
(k 7 32 0xcf8bb30a6ec5097f26e59c548b713308a6683c54d3ba5e9310468a14cc988d708a31cbb95932438489d3526e2dca3354e159c5d8c93825bc5b9c30122f4549cd2f26cce493719a3c4ee9ab2ee4c59904dcd55ec709316440da6a8c919a5bc548bd5b459c4c4cd5744cc9b9261aa5686aa821c2144a69593443d4b113947c3851b)
(br 93
(k 6 31 0x13526a6a9412fc64c6b1961da5497f0522b41949723e3dcc08c9a6e1ee5b8a12fa4e4354b117a1ae478ab18616e1ae9999a1da9886b91217a59cf10d526e2ccb089710a2b44ccf3314438548493443151b)
(br 98
(k 8 41 0x2fcd51e60feb788517c3b8cb11e2d46baaa1c29c89a89e0bf554450c93c428c7d08e10c298358a364c1b45f92e28e599af0ada662f68d93931625c229a13b232cbc9e532607470ace2dc8f8a393924c354a387a9a2b0860d6731e714e582335656cd29610525e44b8ab1a24e5850e117ec48369472723483c9351861b44b9cd1a2624d591b34a584558ea946ae82acf30f617e5198e15b1ea0d231aaa5740491b284384648ca27232270afa1aa5e86a8f50ca4e4598f10ab14663a6e1a2568344e133454931)
(br 104
(k 4 14 0xcb1ce2cc8f8c71626a8b51ae1dc3699130a194e1)
(br 85
(k 7 43 0xcc8cabd93713560cbc98f14621c2357d3260ac9c9d33021a4048a9141384498070ea1ec384a1376574284230e2196284cc9e60f33b54712e1423d4ea9221463e86696219a3d43e8691322aa40ab211a3d5310592da368b70ed2f47891f16a1dc4491b)
(br 73
(k 6 31 0xbe5f98309e4dc568f50a225c4e46d36e1c45a8e4b02ad89c8862ccd793128e1868d85fac21c2be846cd508a6445ab122661fcc70e121c588b70fa2a4c98f7)
(br 67
(k 5 23 0x102709353222245a9610cd1142dc972b22a43cc8d26e2f4d28318cd2fc2dc8f1323c4588769ce3dc3687d)
(br 201
(k 5 17 0x16e7a9526144c8b126a6648f870af626a2dc8f0c76045689c9475742b5370ed39c2c48d0792364b8f7)
(k 9 42 0x1623247f11b2f47689a97e1da618244c311c11d8f0fa266c18971332a45bc6d0a91e67388d8e6282ea80f2709351e259af60752cc30c591c42fc385592243b45e8ca15532c6b9320f339ca08e11392446314d2842a45049c97e568a093928e1856103ea9a3847696726a5f4788996043843b46a97e5059506a97e565371351ae1dc9c96104a39cbd94726e3b430c5f1c2c481fc65ade5ed1f0bd15a3d4b71370d5384f7166708c93543f8b32fc4887d3763c4c79bd3625843b5673b669c6b8970e14e4d78b395b60c1d5a51592643854111217e548b6b561eabe8b7a3e1aac484e44b102588ad97a1c27b91b16ec5860ced199554285391ee3c48f889052144a091b2c21f47a8d728e518b38bf1da28c408c314d2c4354ad1322f49b85916e2247b8a91426386487b9c24d456d3709a2ce3e8711122fe2fc910f73c45544dd3528c0ea76bca0bf4d4a0b0673417e9a937694355990bf46c624650a32f44e428ce11eec28c19472cec08a3ab228e46cb715b2641457d57426665a6217a06b104658ad31228c049813222f48f8890ca708592fa3d43e8b72364c43d4a91626682147a8f63545f85908e6bc6b8d796f46c488bd27211b2fd4113315b5049cb1617e534a90812c24484513217a2fd350228f62183d97b47c2cc71046cf53353119f25c7b8771622dc8d0e126a27230a205332b61ea4882c98e1eebc9371ce654384a10cb1dc4b8730ca75435d475541da135390cb5547b8530ca1dc3794728c1aeb399211a218569320d559cb70c72242ccb38fa1aa5e8ea96f5843551f262604b50e111a1aaae9851336542d59923e63c7b9890c22b43185f9221ee2f64dce131c3e82c8e21aa3845a97d2661fc6d0f52843b5310bda6e56d350e10bd26aad88e2b64d49907b2661aca90cd0f646c3596218e3b88d86b21430c4d48d0f51b45e8b315a5188d9332dc8f)))))))))))))
(br 90
(k 9 46 0x1a25f8bd1e21e4d893939a5041a8b31da0d11da5056d59c35cf513b6b45b51b18d58426e9a835382054769a117a3c49c8e72c21ccad85196d59c2b6799eabd835c9a97ec185f8d52fc7a8689463126b8518d556c3b57d17938ade8752c21da7386bbaa306bb91b554354bd1395042b66a8f21ea9b8a0b82c586a8e115b5b5850c364c3d5870a0ace135186235551a2614d591b2825fade0a34d4c10bf1a2568518ee26a4c8a71922728f86b8f517b5b41e55b2f21da8f87732624cb78c90aa2645696b18221c458a758c5fc1866b91b1da224bf25c59c598bf2b62b44c8c12fa58c9b8bd326164b08a71a26389a87a93527258cca97f2d6584b7aaa504dc9762ac988c48102aa95b052194109572c27698d30a3041f88b31e45cc19c714e2f4bf1462ac6189932c22c7a8cb18e29cb19612dc5ec5f93711659cd888732e32ce695b35a75c5d9ab32a5dc9d9851823d45b8ab23e264988a72c2c085e8229ee1ae9a8a71553b5530f52b61ce768a351c1ae4e4bd8b32349a8f116e194568b39261c20e85baa62f6c99870bf5bc2287718e3248d8cb14e47c988970aa22ca38ab182264c505ead656c2a88b1e27248d97b26e31c9d8c506a17e9c85b9ea5086a8931922dc8f91b28e1ee4189aafa25c5393b1761464088b0f72ac4393128258c659611ce3e854ce10de4dcc198b3ae28c488730fa144368e71426b4ec9b936264c5b88106a45c459cd34a24ca391b2ce58c5d8ab132234689411e60b46491f2624e4b1)
(br 98
(br 100
(k 6 23 0x29d572de29c999e135e16ea39371fc568992ce4ec354b68ab092694108ad2fc498235357540be6ab1e584c991f0aa4c4c38a9)
(br 102
(k 6 25 0x15d164618b728c5d87d0db29c0fe6d8bf2ac4edf50688d71c2aa85a0d15553715d26e608cb2a61ae6399323e4c430c2e9521a22a48f0709a259835cf31371743508a61c788ad)
(br 99
(k 5 23 0x734d687b1564cc6b86d9c22cc2fca31894c42fdab12e59c18cc11555845e8b3aa62a48f8ad2363442a963)
(br 84
(k 6 33 0xb19ab0de69c2c98f1967a88b16d54cca8c110a18c4b8730ae1743e8453266945d9b64cc2f8f12ee24c3b8552761e6558d1)
(br 83
(k 5 25 0xab9371e63d4b69532ee4ccc98ad3aa63cc488f4d44ed312c251c5d8732c6091234d11821642a8f1)
(br 80
(k 7 33 0x35c2c95b1ed6f30c30d890bf234c9851b0e1591bc97046aaacb8b7b061dc5d8708a22de658632ee24c5b9ad15d54c1bc70b1e9a8aaa362ae9887090a0db266aaace2aaa386d9821e63d4ab1551544c47a9e21469b86d88558c8f8ad)
(br 81
(k 7 36 0x17e55412c9111e5ecc29370a218c4298732e11a5f53b0de1e47086b88f36c2d8479760f63b815d352640d435c596944ed1b0f11f430cab0f554c1a27a8db64c2651f0f12f436c7aa620d73d4cb13522c3c4b328e3042a8ad)
(k 9 60 0x22c9d81904e654bd91b272764d09a735671ce9845ab64dcc281304279479837af2114278432fc4d4bd0bf2142fd770ba1942fcd713b17e5d84786f0bd2cd8f04ec3f2fc5f07f18cc18550fa036d6d344bf16646c5d92e2b6555470d72da3ccf109ba6a17eb696e1e61fc478630d26c43d47316e2ec389ad24c2cc5fa3e0f22344bb2611636c770399a22724ecb586896622c1586f3da614d781519f24cd89170d735ac79a33a60b3674b6b061a2ca8c1b6e2b2b785517b5cc3624685a69c3cd7706d194bc83523e64c3cd471472f44e4f10bf2dcf53ca38451c7088a684ecace08b0f35ed3332624cab9392da51c5b8bd26eb08478358db2fe9a91f2dec383453b1ae1b69a93732a5ac2a91b28e1f45991f1c2be806f5543897e7548f9b131e6ecd516d22c2dce113536cab1d51c24dc5d96b2ce1b69d9570b325cc79ab2b624c458ada722b24d4bf0f12f4329e52fa47d5d0999352fc559a52fa60878a6226623e9c859aae6581cc3b87d10a24c9bab222c6d8971b12ad5315d1612ba4dd7b28e2f4c39f512e64ca996d3625acab91f19b2aa9c89dafa2aa60931196b186883cd573544597f12e084318488d236c24dd70f35cc36c4530a69c1267aaee11a3f8bcb6e36eb09310d76b4d889dac6126e286b48d5ecd282c96e1336b53708d194be89ca3626e2fa9a8db574c3846ade64c194b693930c4ecab0351562e8550b61dc6587b23e54c788e128ec485b879a8e54c9b8ab2b42fc3426d8d712e9a8f30402ab8f336d355f41e8b70692de2e86b8ae1ae5f5670cb0f622d6b0bf60c23d872ee0d712c9316f1ae38825812cf54d48517d58c6091b2622ac4dcb095718222cb38ab5742a8478fa1dc3987a8bd1260e24796612ea391f2a62b499))))))))
(br 81
(k 8 49 0x2fce11b61d42997356c769550bd3d4fea6a08e2fd6d2364c42f8cf85f1865dcfe98d32c1fd610bf60c36c510e1234c987695d59c2c4991671ee4dc2a8750f646c7a83f962584539312aa4289303797a30c5f9161c2c483dce11b622cab0b614ec38379e250432d8f0cc8db4d47a931236144ca85f0d616ca99372aa4787a8bf20c0fe324db16430c870cb1dc614478770e2694c09891ea8f8709122ba3e8bb16635c2da2ec599e61545588712211b1e65f9ae2f4d101bcbd384c711f51c3d4b70c916610a5f85930e1947883b4bf166b68b6a622da8f8cc96d1e25d83d8fa134a985d90e2dc2dcd70e132c588ad30231c5e99a15a1b6768cb0ed334c1)
(br 66
(br 152
(k 3 2 0x17732c1fd35)
(br 84
(k 5 17 0x6d9b6769671ea2c4c98751262ac9d96b1e23aa689611962ccaa941)
(br 88
(k 5 24 0x2fce12b45998f2ce504c388f0e21945d9630f564c8f9471e63444691b1574ec2f53910e28466881)
(k 9 46 0x1e6648f71061aa4c8ab2fc6b4cd11f12c17c750b74dc3851b0d51bc2ac770aa51c3d9391d53c43c4a70691c24d4ad1a20633545383599259c268610e247c9c9a71e214c398750b61dc2a9470f6114cd9532c211c6891a0be504568991121843b87d3061ec9c97f096384a38552a63c43388714e7383511a3f8469066ac9b99b1db3ea66cd38c61bc3cdcf3061b65585f9122ae23823431af62dcd99ee56c388ad1375043d8650ee4e4688e10b61f42585528e3c443a761352b59305f61c2fc668b70d23d4788b18ab5b4684ac9b14d4538ad2364e46591f28261c4c84b1ee5986587a97e15a669420ed2fc9b83f336584e49d52823dc708ad2ce0fedf85bb2661c5cd7b0ed15ac289905f12c2dd830c233ec58e71b615a5385f93b56c2ac5391a2b2554a10ad0ad1fcb316d47c384d111f51c5bd1b65c1da318ab16e3dcc98f515a344c386f1ce46c9713505f9663785f2b625c7898515a5e4c99531425844cd6728e1668f8e71b6c789d91b1ce63c930db26a24c3549a96e27625c9c9412cc8d95323c2cc3446697e10e5b8ad142458185350bf1c2b68891ee5ec1e29a94e26a5b89311e3445987899a5e85e96d049234b1887196344379470b61ecc988b0aa3c47a8792821cc708a705917a5b8538ee24c2583c8cb1a259866a3e2da51ca09375cc2dc538d11eaa986a9551ea4c85b53526e5542f87b33e4e45557f23e24c6917b2da67c9991f2721dcb58f50cb18c9d9873aa64cab0f51555b5e52362ce1ea345556142669a95509a32c5991f2ce3d49c91b1a23c5791420f74d4eb97f2b4555ed644124478b68964d4458991061ec2a91b2c64e4568131127b43e98519625c3b9ab28224c5e85f8be2dc8f9760de2fcbb86b10e2644196b2b624c2dcc92c61344cc653ca47c8d9a527226a5e86a9a254c568cb14e584c1))))
(br 101
(k 9 38 0xae20436caa9c22fc7a8f12fe75c385990c21c2549350871b63189a854887554508f164431c9a9571ae47c12cd5aaa67c3186bafebe8534872ae5548d8c71ae47d790b68db2fc2a4c323e9c88f96f17f2da2c4769ad2ce5f85b0e1334c0861152bb88f9820aa1aa4ccf10bf4d435c2fd7f65c4d47d116624638a12dc1ea3b4beada17ead8d71b647cae85b1e2312668c13664c5a5534aa8a91ae4d4bc8b12ee5748d9e707f56c2fda722e7548f845b0a2a6cb8c91b626a2586131e3043b4c362c5541e4709aa63c3cccd30ab185b9762826449c8bba664d4388ed2cc17c334309ab21cebb060d526a16e1f8fe504638c322e63cc49570bf47c568b30ad2a41da999161526092e1822b43b5671761146b91f0553344d58f055c7f2fd771aa58c15a7aa822cd9511f17e1eab19770c205f4cccd29c36c36d7f32a33447d5313956c4c98f0c229a548c1192b08d105f081334308a72fa2246086a9e22aaed9c905f60c2fd8f15a5e4dd9d52ba3444b8a916647c988a12363ee47cdb2ac0594cc458f118e3356f16f5fc2fc97045a6aab85fb0a272b09810c9156ae86689114e1a43c85916e184ae8971925e4a11ae2ec35cb315d7548d96323e5f4688c15646145b870a3e2a49a8d11ae36c9cb262ce0d55bc7f1da36c55cd718229c458d13aa64c77)
(br 83
(k 8 36 0xbf6450897a70d7f0a13d4478c714d1633b55311a1eaa086196f65c1253116f17e3249d90e11a32470b2a1b654c8b0e118e13c710871c24186d9760c939c76aee26a5847393129a4c86496e2b236cab0c29c24d44586397e5758917f0bd3d51b14d2a63851f0fa18e568639661ea398f10b7aaa5b49887d42263cce8590db31c36cbb07f324c08548e13aa575612b27744187a9162de46c8716d2fc5e8a6a3e2b47899a15a3b8568a124409e39d5506f3843d48f15a1645e94d18e2044895d08d25c8f9a22b236c739770da7541bc87156264989411223ccd18b791e1c49d89d97a344788ad30625ccb98f51c4d4c1)
(br 85
(k 9 55 0x7a8d50da6245b58d04675c258590669aa1ee7a9591122658305f0e64886a8c224c565811d716c3489cb0a4d44ddd50d11d4bc95d17d2f4344650d11f41aa5f8b9b123345bdf50fa614bb89bab208c4998117a2659709116d3dc708751e61f45d81f04645cea8b699a5748b0bf1021da468f73aa5743493518c4dc549350ea1f45e89330216cc11373245b46695a3b64e5bb3260a93b45fc9ba6a2cc56a761552fc768e121c1895553316d57422d791616545cd9716d6045b49315a194409391c21ec3e85b0ea64cbe8871551a23d4cd0e13245e98563c75c9a8cd1ea64cb10f515926a6a8ad0c6224ea8993123b4c98bd6448d859a8e2de3847a8ad0d5654e99b108651cd987b0ea0544694d0be264dd8c910221c8b9391522f44997d17618cc88c123631cb706b2fec388b27630cb599500e724c88f33ae114d538616c3d9391326ec1188326e1fc8b8e106a9eaac8650fa21c408c92fa2a4c985999a24cbb8bd2ba2ba345470d5754266768f719a51c6316d604c38c70d15e458b320c316e5fa820fe3249717f1623b8798f73c40067aa6217e6d84ba3e0fe1e24384096ea98236675552ba6689d8c936c5e8751622ecc386d98e4e42f8b72823c4a1)
(br 69
(k 9 61 0x1ea4d48d13935e754f38532d671591132204318870ca225e7302664b58810ce574c88291ee68c8d979112754c988713262431b4a11ac79b73a620c36d3b15b132564119cd0c6724c2afe15ceb8b6b2e2da228550f61d45b42fcdb25ca3995282384568f11e60fe384186aba6a614b308d2725aca08ad1a24ecd69d73ca6acd897d10e5358d0c319d6449d8b12ae9b829a1bf23535354029673ca6e46d8ed22e5ac2681911e76c349c10a60849c8619120c64c87f1b175c2284dc45574174970b31eac78f2b0a4ec34579236104408653aa21cbe849356504bf1c2aa82fcd516231a7a95958c1aa2aa4698f26e5acac814966694ca8874d4c10b30ed2347099326e6c4eb93b3023cc6096758411e358710b27545e84396f17a3f93311a1547994108f344a916f1ee18c3485991e67c3f8b608d0469aab68692825f92611e2b5530f711b25c770419ea3451f14126e4ec4d5330425ac298ca96f3dc39c6307f24c2443b0f75744c8550ea64c549390822047085728e6043d95315a46c2ccf10e125c36d7d0711e2468588db3042d8870ee47c7996e1062da304bf4c42c65b9b132e12c3b4a91c217e418788c617ead88714d20421c7b15a2c4a984523e4c46d99a16e20c4b91f1f4276ad8b98ae134c69a729a7a4449af0d654c9c8293aa154b59a13465643b5910bd65c399c90b201428854a8e3229886db263dc8f91b2c6604124f5157204a08608e7122308531571ea588830fe2cc3388d1e24dc998930ee3cc3e8ad0a69c26694214d39c1fd6703e12c5e86726e2a4ed8832c255c9d8a695b1a2ae89709258c39cc33261046685b11714c3183dc7f5042a98127215c408870ca5f48d8e11e254c2a49a9da1c2508378f62dea386a9352b43348f0f72643b51f0fa3cc3b93117c2fc4cc5f0c66043e9171da75c439391b66acae8a126246ced96323e1aa4ccb708d334bb)
(br 93
(k 8 41 0x4991e468c108f1ae4c9cd3724e4be86510e6c4d787b08a3b4c886aace1aa6898130a46cb19412c22766d876952152a686a96226a568ae96f1b65b86b8d12f43b53105f10e35cd996b26236c608b75cc5bc4988f0b659836cbf0c22c4c389318c2fd7f0f52ba4e51f0f30d117e6348d3342daaa9353241221b647a6a17ca116d09dab25bcae94d2c633a7381b08a61c2a99318656cd518e2b40e97930a1949c93115b17e20cac9b61aa5b8cf8ee16e3e8608c65fc2dcb78be1ce548b107baaa2a46a9a20be6485fae647cc1af60a955481)
(br 73
(k 9 41 0xf30b12fc4ec2fc8f1fc288ae8d217c4c84687f0d61b43098332e56416985244384a10b30f52849b97d332e28c78aa1852fcb693922e154338972f260c4caaa64c23c7507f75c0f24796e16eb089c8f73168f89a8b117a2288faa61eaa385ea621663e85f8d730416476b2aeb8f528219cc39ad0de1eca69372c258c9c91726251cd885f1c21f4be8990b61d4788ed1ce6ac5b8e61060d65f90226a384ad0b10f2574eb9530de61cc08f13222f43a8553261f44c89108a06c708830b63186b99f1dc35c2c4f521c26a4ecb598f1ce6b4d515a21cd7967142504708671e22644d4d717a1d49887d3262dca987b2c251c3b9873248d8c78d508f9663c87697e64c2a9951ee4dcc715b11e63c2dd6d0a211e3a8c715b79c63c6b99233ebc86a88a1ae409950aeb1ecc85f8c616eb087d1ce1eabe8ed08f3043b91f28e46cc99316944d4608c71da5481ee6b8751ea9a8ed1ce2b43b8ca20511e46c2fcd51e21dc6095d2a65f448ada2a4d1)
(br 95
(br 141
(k 3 3 0xb7354b70d29c8b1)
(br 104
(k 7 52 0x15217c25a7667d12a11112774328c119a7d4f382f23e10ce691729a5cc9c9c33da5fcc19a508e21c6b87a97b56c488d281539cdc9590256546349708aaa8c894d19908cbf9392f612cd39b332e6e4d080712e714cd84735a39c3796332ab6860d7b152b78c90ceaaaae86690216d354bd1b62c40997930a124be8c7)
(k 9 40 0x1da5341e466866afa2843198f0cd195330cd7344cc49025aaacb85493564435491162135534bd0f526430c599ee14d55d8115b1aed284d46b5dc3cab397d19aac815224567554be9e710e68cd68b117a6acc1ad666c6698f38621c1485313556cbe99f135132355953422844d5833d20c34d57739a68cc08b117a245571575653b1551524d5370ed16d354355351425e4589ad1b619a618bd3241aea686aa764dd850d89ab31e6d86dbae65c288630f2124589954e43549c9550ed17a5496d09959c998232ee1244696b079a7659876b2a4dc1aa7999a1aa1ae2c46b3044ec3f06aa765ace69792723d4c3039af23286d96d3247bafe1da2e69a898ada1dabe8589c5266c58beb4a26ad386ab0a26636d8f1824dc8f8f716611a2492e05491a9d8c306b2cc5ddef1376dcd098b31e60c3549730269ce991f1ee244588d72d6614ac8bd06b9eabe94d10e5bd6313b1aa334ad022a6a3346d8793025b49c9a109a2b44389a9423424d49897a1ee4b87bafa564e698557430a554162b39aacf98d34e4dcc79573ae714d68f71664ec509991326c54102b1e61aa7389117a5647a8650de124b596f1b62aa08a4695d3348f9ed10e4e46b96d5845ac9d9b745cad9fb09e0bc2ee5ed354dcc4858c635bc6b83593b15c8316b70c4d4d6b1619f56d4108d1321d83182b0cee3825b9a19517a41af21ee1146113521c5ed6116d5fc4edcf08d63c4ec5303553522e58c309b130219d5b35a584c18f725c3dc6509886a8c6798e62de5b4668d227612cc32fa0e63dcbd8e704e5e4039411bc4d4470ad2765483f9420fe3893917c334bd82c9b6144e68711622aa9b95d2de244a08ad1ce324a6899155356284451ee408b193b2ba2b4668bd1663dcb713508136cc7)))
(br 91
(k 6 20 0x23626a708f74cc708c10ee59c79ad64c46d86a8b325c384c70d71f4354ad06a9b658ce707b1ea1eeb591b50431d3717f4ec2666a9470f52049b9621ae31c7393b282648568c60d73d4a1)
(br 67
(k 6 26 0xb112e384ca8c12c639c568c926e624aa9523d49a8b391e1743c89a95a58c25c8113539c25c5916f4dc9c9413565084b8f13443f86d8ed1ee564910961f43b8f30c64ecc7883)
(br 96
(k 5 17 0x18f1425f42cd6f2fe60cb99773262a498a6a12e47ced1551e61445e99a2ee31846ac207e648ad)
(br 76
(k 5 19 0x1da6396223cbe91a31e2a4970d730cc986b8be152b18638ba152b095323e6541e9cd19218c56941)
(br 100
(k 6 34 0x23e2b4c69dd38675cc58f131e46cb39470ca1ccc38e73264eccc9a510265cc89af2d6584999771a2554a08ed11f5fc468c3)
(br 94
(k 8 39 0x1ee4482d3ba4cce11ea3f82b32e384c597330e114c191f1b639cc699305a6644097d30a11a9c8ed5b4508218355fd30ce498131a694169931e21b63f8b34d46bc5991f1c31fd6b11b07b8463faee1664d491035cd52348f8ada6a20872436d8f28e4b91f54c30d3703d49ac5619aad95332e46c56cdb30d6f0244e135476a821422da6d88908a5848f8ba0fe23ca914118b47c2d93b1840f63596f0fe3345f0229b6604b39af2d6204489770361bcc98253665ec768cd1a24ec9985f1e24dcb79061e2175310c631e26a30ce496300a47c0e9cd2ae6b4c1967236774e1897322224bb9332843188107e104c7)
(k 9 38 0x2847a8f313536c418b1152199654cd04c57b2cd5d0a90e14d4ad0b339c23e618c76945bc63a6e1aec18568d71ea6247893728e20c6689a962ad836cc33323d4a388935a162418b365c1ae398830bd966618569ce284788c2037a6a618598e12aa6a8708d759c54899ad64c42c9836141626386ab0a2cc3d56b1ce3c4acac62d639c29a589330f7574aab5656c384a114438455ca39871e265cce9ad0a947c359991ae478f375c1aa0f55ec792cc7993333e1da5086a9912b43d5990ed654574cd0f34dc1f86a9ce1da334238c2164490b31b61fd8b0ed18615a31d6f54c31c6b93520439c549393445749b9390ad4d47a9471122059319f46c1623d4d69cd36651c3b9d32c6b78509da73c738669a24e4ea9932ce6ec549d730662c8d9310cd35d771350cd1fc39ca913565c3b97728e0fe8d99f07a36ca995b2721ce68afe0ad31c1fcd517c1b4588ad1943548d83d46d26e3f9392622f6768e707f62c23e618f31064788db2e10ca98450d54d43389a8d12c42f8652b6754cf91a1da67c2346a8b38b6614aa95d34e664e69f3167654c998d142204b998333e74cc59d732eb18589ce1ce47d7f0ca56c2f9531b6c785557f1ce67c218733061f4258772622c46da761da2842b4831744d4508c61422cc6a89d9621869a8c1b4a1b62d854aa61f42f87f0db1da46cc70c618e5685d0c71a2418708b12049706686aa6635ca38c7a765049c9d51ce35a5bcc79da60c8f96654c3dcacb0a2fe63c970c364c4ec5f12236cad85d0c619561))))))))))))))))))))
(br 70
(br 85
(br 90
(k 7 45 0x1256f17268cc988f0f162c128aa8a224c1885b55308c5b58d2d619e9d88b0ea12c23caf0a35046248703a8f7624831762a50e85b8af4cc314479867a43e8910f247c6d4ec90a1ee6a87b95a14621cc18c30cf34ceb96f5843d4771b12243dc9730e1e2588991824e45e935)
(br 67
(k 6 37 0xf534d6f3466ecae8dd9760947acbf1661242e4598f217e3d5831062242b87314d1843c5730fe4e48f84796b332284d091b23e768769824d42a6668bd2143e8b59ee1c4488a30d3266579410851a27088d92e4ec588ad)
(br 112
(k 8 47 0x22ccf86315e0c4d09330da34251cd508e19c4096b1ee3448d83597f5848f9393061dc488711d926e1146893318a0cf354af12222c9d9613ca5acc1ab21ee4b86687f26e344a328266a6e118573566bd088153a20742380b1e763cbb997052094b98450961ccc396b2663cc51c8b0d21c43b9a335218ac18f70da1f48d8911665049c9420cd33c554af20c4cc9b97f0ba18c698852766d44187723e504c396b3062bc348a10f219a4cd590dac88354cd1dac686997a2243dcad06899a548b1)
(br 84
(k 6 32 0x5796f5545185f23661c8f9bb3345b9991724e4698f72a633c608892623c49a876a7619e3186697a2142e87712e5044c8b1)
(br 181
(k 7 38 0x4ec5d868ae62ccc997d3ea1aabb8852622de4187bb6e3228b88b9260f2f4845142aa8b4a9a266535353760af4ccb70d12fe6782cd331ee4c8ae8461aa3dcb68d12245551b060a62315530ee1335549d9615643dc7b0b69e25e8ac96f34c54cb90bf5044c4ad1621628f9a3)
(br 81
(k 6 38 0x22d3b0ba184c685f0fe0be508b68d13d43b69d8b62a62b93932228e348508c12bc3c4590bb24c3cc7d0ed1c4569870bf534b083b53328e2147898723e74d8312e2245b8990f22443d8b12822e29a9591ee4dc5e875)
(br 80
(k 7 45 0x668bd2ee1daa39730ae3c4f6831a7629ac38bfa3e28e8d866aa628eaa9693343c54d32e0023dd7d0f56845bd93352874665b51c161c65da30f5204334572361445d93b62434cb312633e3dc8b0cd0dac88789770961ac5d93b322184598c11a417b23ee79da3c4c691b17a128668e64d49c8771321c419d5547753730c5bcbd5643b5832662764cc6791f2fc3dc750bf2b4564911620ed23c5d8472fe46c5f9721f42aa3d93320ca08b7)
(br 94
(k 6 34 0x23cd49c317214d34cf12a61ea3dd8f0c6774ae98d18a5fcb98ad0cd2fc2bcbb0f722c092698ca29a2283683d22416c354f11842cc2fcd550451d1b07b3065cd6136206b26a7b90a2c4608b0a762824d5711064c43e8a7)
(br 88
(k 3 2 0xb49ea3354d)
(br 86
(k 3 3 0xd31821aa788ed)
(br 75
(k 3 5 0x34d9f11e3445c953)
(br 166
(k 7 30 0x19e598f70b79a63c48f0d52fc244711e299959392654f198f3c2c68689372ec4289baba2c2d4868b9a2ba17d831371a63c45d0d32dac385f95e24c33434d372662ec3e84b0fe2bcd496130626e5fafa1dc574990489ea2cd350f146c1a66694e19e9891f1b10a73dd530f1224a0939)
(k 9 50 0xe61448f18aa387bae63c4d499323e19aa987b8d6266354650f71ea3383c55d75c498368ae30433c2f8c61eecc83d48f12c54caa9861723766994e1ee1aa6784a1723b87b9160a7554d1030d9d574c49d3366664e19971a24ccd4ba21ee3444784b14e75da30cf1335bc5791f62c33c618af15562c2b8aebae5dc2587308e1ee318773323041287b90a68c358799a2bf81b55533e2aab88650ee24cd19990d675cec9d123e5fc998f10596246897d6442debda361a2308344cd16f33cd88c108b1822482f8ae19e1f87b88e214ec9772361ac328689021f4309a323e4c44984b10618c398772fa2bc691470cf3dc3dd373521d4dd9d523e23c6884b2cc47c3cc5f60c0ec459332ec1da9b9972ee60c33d8b1163443197f4ec60c3598b23e30d610f71e61ec129770e660c8f87f2e22bc598ed6342dc4c55361c38935272057ada6a9371e2332c59391534d4de86104a1f459878a665744ccf71332ec3553b0f1634344830f13044e46517d584c1ab20af4dc598c117678ceb9d135e2feae85dbb662c4ed972e25ccbb89d94e18acc91f2363ce3dd530a76342ccd115361c75d610ed60c3893926ac783055918a4c87b85d97244876cc12f6316b68290021fc1248116d184354713522da458bb0c1aded78bb93b6245a46a959356624554c15ccf5860ba6684988bd93b2e6dd876845a6e5dcbe9912761e4253461da3ccb69062147b89916f22e9a83b432a6eae8ac8ed137574419ed32a74c5987111623cb78850926c4d48995844cc7b9a924c3cca70bb13b3b4892722fe678b708f2e48f91b2fc2ba2fc9d972a084d4cc97f3622e40e9d732e264df97b10a1245b8731826ec6191f19e564ae91b2fc91)))))))))))))
(br 80
(br 92
(k 3 3 0x4c55d3b457535)
(br 91
(k 5 18 0x1654d26a5542f56913561c2b98b2fe28cae8251824cc5f93b26e1ae628e7)
(br 84
(k 6 28 0xcd3d4168608aa1da3988311e4e49a89330639c5e9a10ea2b4c38c915e5bc488bb0af0f62f44987526a3cc64a9a382684cc86d23e6447b88d982b58266eaa9a70876a76214a08f1)
(br 66
(k 7 30 0x34c9dbea70ad2794555995742a9591223d4229391e25acf69332c61e2599a90810a738434cf12b61742b86511e5ac999a9262166aea9a18aa98c10d34d415eaa94d1465d8999621e63067697e1a64c89a9ce0e128c1c5352b41c2aa91b64419aaa8e11dacb941)
(br 160
(k 3 4 0x22d7d2f45d8a3)
(br 71
(k 9 41 0x2aa3d4f5262a689334e1bcc68350d326259d8f14d18a5f8f713b1e2ac85fade6a46a5d513121c6b4aaa6a34e5a470b221c29c83353b26a1c2a6a6e18a10e768e156c1e2338e10b61543b53b0f7305950e11ae4d44b0439e206d30ced29a128678bf1743b53313905928cf30ed2b2738a690614639c7095a2b60fe4c51b0f54ec70b4606d3d44c54d15a20c990c51ea4d43b4c11a6388708c33666b47882db5e39c4199906346c9d89a95a3989d9591c23a87a8bea6a588a68b795b3aa0acc88b11ae654319d9342664439330b24ec4485f0fe6691f31e4d47b0e11dc31e4dd4d0f356c9d83baaa0ee768ad9061c4628a684722e20c58a3e4ccbb01b4d33d42c95b04a21c9d8bb066b127693518428c338d309e1c43a8610d220c7b867a7621c4c81ed6f46c17a678b62ec9994e18a3d42c43d54d46c34c610ea61c9d86926a39c315391822b434c870cd18b3d45910617e8f87388729c056ad9761ea388771ee264af)
(br 67
(k 6 24 0x3dc9a93928e4dc2f47993556c64ce70f358c9985d0fa20c378751da0ce7089a94e1c43d4a30159a6588768ee0ca5687b8e61ce9d91f)
(br 83
(k 6 34 0x1ea4c4acb3a15c7b9910de0b47998331a5cc35864a6a1c2389e90ee564b7aaa1ea334bb0d32cc3d4831892ba2a8ac8bf24c8f8699321f4315390cd18434c2627a99aa68124519da3d9331ce1ce5e8698ea0d34d491)
(br 87
(k 7 35 0xb24ecc58c9384459bb37e64cbb87d11217c1fc595544896b3b46b87697d3d42fca39a6276304b30ee2aa624810c947ce49870f520c38869a6a1354ec38b52276304698e10e2ac87516211b34cb48710ea1343b891352574129872d633c5d88b1e20da58a9a2aa6249ab2219217c990f54e433c9a9ce1394d4ad)
(br 58
(k 3 4 0x7b8ad0d728c588e1)
(k 9 48 0xf70ea93557417e358b4a7676c8f9531e6aa878ab20dac885eced60c5ec670f54e44d46b8b235a3f8c89ce1ae708b129a1547b84881acf5262bd8c523e3047097a4dca30f334c3cd6306b1144d45f8471ee26a768e13460f733c7f1ae47cc18b11ce4987987694624c6258d0cd63ca98910a3304998e10ed126b1870a9a26a129db35e08928d830596442a8e71aeca83584099e1ce9d8e130646c1281d0465689a8f52621745699716260cbe873102384768cd2f66fcbf97323eb582f69d9351ac1e9af32e124ed99b30634cc39ab3a646cbb9a72c61147989dad602c119a926668c9b9312e635d9314d4ec6b93536a4c43b51b0a21843384931a6844487d32626a3b57b32a2047b89a97a26aa68e128c384ad2ee18a15928d351c25cc2186123637862ac61262a88d9a66bc258730e123eb59330bd1fc1ee4988a60c119a326e2d87a86d0b25ac8b95d1c22fa5e8699594d4092ac85b07a99a5184b08e2f43c53b1c24cc3f8ad26e6285f9351a658db3019429982679730b251c739e626a1c2a696217e39c730c10ce384cea0b1ce3cc3993929a5ac5895915a1447b84a05b1a617cc515c4e49d8e71c24cccb8591dad1815cc52724d59315546c8b05f87a99a0d2629893526acd39913263dc3e8e128e1ce5691b1352c417c570e71cc79916324c391f0275ed6f070a3e126c796f04646c9d8f60d619e9a8d6873ab63f87aa7217e699af1121dab783d2d61744d5830863dc4e44516322c2f49115b24c3c4711912b44ecb3b2626a58d731ae0435544598a26a1ae2c8930f31fc5b0e71ae3d8ad8c326259c6996229a8f867a365d85553b2663cc568d71864e4624305554d4588930a31265cd370cd3848d96613734c568571ce5746b85898a3b42f8ee33e0daac8250f60f4c1877392574069c12363dcb191f0de1a6b39472aa1f46287b9820fa768458e64cc9b8e726451c66866a7617c4589305538483)))))))))))
(br 81
(br 86
(k 6 35 0xa91866789a90e3225e89cb162762e8a71676b4b4843aa63223994128e09459cb52ee2bc4d44b13b4dc2f91b1474cc16cae9c21c23d87d15b47c3a873b0625c39c5d9392c439d4d1163dc788d1)
(br 69
(k 8 40 0x18438ad23c45f45baba1da238932661b43d8590964dc739351ee18aac833cc51943a8798cd3844ec4cc6f16c26a9d952276204549371a2304db8a70e71ace1aae19a3049d8653566945b8d121c39cbd0ed46c314991312c4334709355342ae4eccf64c3224d4c50b61a45496110e4cc408e716a3dc4c91b0f13d4790cf1ea46c19a53b16a9855ca389c97d4ec9a98b16e72ca999e1da8d8f713b3443a84726e64c9984b65c2ba9d89daae46cd288532a1fcb49472c226a2c8c89c23349b8f729a1843d84b08e4cca989d9a221c5489917c3224d4164cd2b2679e50c52d27aab60abace678d120c3443155b47c3d4aa88116a1e49891f052244588bd0b14d4c686129a1442a87b0964dc998e71ee264608a910e1d45b98628e29d410f514e338548e719a0f21785f1322dc8f9410ce2f4bf)
(br 87
(k 7 32 0x5f8da628f529a1ae3b4750bf30c35c6291e0c33d4890c524c3147d0891ae5a87a8e21da2d53916d6342fc6296d272534368ca0fe1c22c861624534768d208d98a2d4ed3626087092239c7b8bd0710f72d47a85f0f233d3515b47c3d4b10b321c5341c4cf08339ca704b2643d5410d728e534b704b64c3d49a8bd1ce29cc689910a3dcd98b70da5848f8cf166c3937)
(br 112
(k 6 47 0x1a12cd6736e764239ad26e62c3f9b10ae20cc693909669ca08790ba22420d910f65dc499330c219c3a8ab9913cc3889710a61ccf83d8da244ad8628c6564688870a9534c18e71ee2c45e8d7)
(br 94
(k 5 19 0x5f456c4298aab9314d4cf06d344d68cd2365a4ae89a9311cea6847a8219e5f9610aa51c60875)
(br 160
(k 3 3 0x6b9333d4184a9)
(br 166
(k 7 35 0x236192ad8cf5ec8d99a1ec5ec4b0de1342fc710c97341869c9261ea4e4eab0e1e6c19a71395fcb48409392ec5b47d26a19a588668b31542ce689221ea5386493219ad48649310945a4b734a584335371311e43c5470ea39cae91f)
(br 88
(k 3 4 0x67a6a4ec738f3)
(br 58
(k 3 4 0x1ea67ced3348d8b7)
(br 72
(k 6 34 0xbf8da214d695d2b2276598530fa69c4c8b7236628ac94e5dc4d4bf0aa6343389710e18430ca93064cc5d8831020bb3cc1395522e6884b0f64dc738f7)
(br 76
(k 6 25 0xa91714d45a9da2ec1a4bf0bea726b97e324c68970a24c4308890d23043ca6660c7b9470fa16a1b4e70f512c3146315554c42876aba26a3d8a996e18aac937)
(br 66
(k 7 41 0x7ec67ada6ccf29a1674d88b32626dcc39d934e1473355d0922ec3084b0ed7b42047f13947c7b8a72a60d67882fa6a0be3c8798aa1ec3c466b062ba9b8769ce25c0cab690e0cf3356115526a5b8ae96d26a24c2f95316e1e4988d20d12c2b6952147096b68b33063dc39c9a97ecb876a3616d31559)
(br 91
(k 4 5 0xd73d4788c696d4e49a8e7)
(br 84
(k 7 36 0xed0bf3cccf1e618c9a9ad34e15c13a761da3387953b1ae1582fced30c35cc90999663dc250b51f422ec49352fa6959f0d725c324768be3c4609310ba1ae3cc87012966c38769ce236a989309999a1eac884710e39ca98671e24c4648c12ee1ea9a8b60e723c5990604bada644ed51c0fa768c960c04ecf32fcd116d324f519427667b2619e46c689870ce30c448f114e3dc4997619a1fc7b17b1765fc7b9e52e260c648c112e65cc5a3e2aa39d37)
(br 67
(k 4 9 0x6791ead91b2a629cc98f723e14e3f93b)
(br 61
(k 3 4 0xa391f0a73b47398f)
(br 207
(k 9 45 0x1834e4678bb32a71c2387d1ee65cf18532fe62c56c5b19a3366fcfb9cd3b65dcc59833ba33473a76176d98be8d112c4e5a10bf6b433455ccf5642ed310cf1eeae9930be9ea3346084933664c9885f9dabd867b4e33a3242595d0cd2247f0e74dc3449c82ba6639c3dd5d20c59c3b57b0ed56cae8329351843b4471575644d59719d4c479c831ce1fc39d3723c56c55d592fa18aae8d89925dcc184b26ec38316d885f4ed6919d2723b4bb9a73065642595d32a17c550592d21e2be8bdaba1ceaca05182645d90608d6272b68ed3521fcc897d69456cf3b422fcde9951ee335990bf8742e86bb6611cdb9d12e26a4d39d73565dcd691704a64c3457b2ba39c334ed05b5fcd28d8b061a15b46685517c345910409ea3f9d917b4c47849d8c22aab4873a6ec48aa8d10f54ed8d0be95d2da39d8933a3b4c69a779432473864869344970b6ab64c4f28892aa1a42a840aba35c790790ed4e51b05a8d13d51f0678ed33547)
(k 9 60 0x19aab9cd3d66fcf49d53a228e2b93315b63c3d5a113362c33dd708e14c266b3bb606224876aba0d6409a72ee2f65f85ecb49b73ae6c4f3aae9d81b4c56a43345556d7b4276abac21e75b5ab0168b6288128e20c546dad1531ea51cd89b703346331435cf55542f851266cc8314cf0c54eda507697e2581a26299a6b4cd9d335647ccb9732a6ec82fdad1473c4a70cf1614ed930ceaaa6c4ec9990aab7abeb220674ed830d717b4ecbb0b69a21ea76a722722a66749c93b3d43b4c10d151c6747994e1a4610ed05f8da5b4f520c1dab895d0be204c18fa131334b68bd8ed35a4c48f8b6b226945d8d73d58d15d1a22685ec9984f2ee6a4cb88306a144ed1ae266a99472721f48f8a71fc11b55465cc107f5746498b35612c2784d34e51c41a7660c3453926635c3098d0e2598768d743a1f4259f517b6943d5d13c209c305930826b4599a1352094e69ed34e60c3f9d92ba4c4788bb16d674d89120614ec9c91f0fe2245394706b93b1061bc389ea3691b31a54c788b20cd3221cc619395543b433cf55b460983154694344368d75b4ae9262da0cd5743b56d315870b6a7227278ab21e631e6b92e19218a644a98890d21743787d3263ccf114e32276a6a2b6186574289b732e74cdeaae0b43e8470ce79c8d97d1ae224d69a734a0d64eca70c26ac5d84b23e5a44e5532ee25cc18810aa4cca39611e44d4679ce2f67b86b8bead22aab685f5674e46496117b20c3b4668f32e664ce997710612c8d94755c1395b56715429cb38f20ed2fd8313947c51c6492617e3b4ad983134334510ccaaa4481655535a894d2b1a0fe2aa678fa3064ed870f154c0d7205893422ecd499314e20cb8a621da128bdbb21ae4b8c104b39c2fd3506ba6a7b96a15531537))))))))))))))))))
(br 83
(k 9 51 0x584648a3a362de5f8411a20bcf599b34e5a4c197f18a1da598b53344088da723dca08f30ed2ec19c631472bc51c891551e6204c39830be3dc57a761ea5b88f9721dc2ec8d9532761dab08f310215c578832725043186523c3cc768f71c434c970d34d44ec7b91b24446c428fe0af3b47b0d324c3dc990f32ae998769ce13926a3dcb48cd3d45d9370f64cc4993b2ba2243f8992fe24473ab219d32420ced06b3cc9a87126639c4885b09b9ea7b826e6498d2ba2644087134d591261e63d8972822e8738ed1f40c399e76a765fcb79690c625ca087f1a620c738f165c2da668a90611a65f8991e6276c79a90fa276cb8b70e25047b8912661e6688752a647c8705a99e3445b8e726a19a9d8668e72a4334c48aa4cc624d8aa625c3e89995e1ceae85f8af24c2fcb90ea5043d8f31ee45833cbf823661af633cd31172ecb085d3061fc459412727a8f3122264d291f5344d4628f11da568a394133a5648f8e72d21ea3454d2c433c439b115e4c4588e70e722c498991ee46c5a93b2f413b33cb79bd3666345788311618c2e8d306715cac86123e5cd552da2aa5ccc397f34e1842a90a60c9c8910e21fc4393304195258c2bd895344b8e71e6204569411622f4e1)
(br 92
(k 9 46 0x19a1dc1fc768f705519cd897b0f615ab485d91e65c145e52e21943b4972e620c6493319a7a8250ed35434d1b13939c23d370fa3049d8339672823dc5f8bb31661cc1867a760ecc799323616c688550bf244608c32c65ccab87b92eae8b688b2b61ec1557d27212e1ec6d236334575830ad65c2b4870ed2a44ece7182318ae825c8b122574d30d51ec8d87d1ce5e9aa3b4209d305a166ae8cf2e223e3b48b0a91dc2ed7f0d5094df876937334c38aeaee19a2d845b2e1aa23866a661664184b8ca17e39841b261d43e8adb161529d9d705b4d52fd8319217c5709c952334344bf1ee4ec369b117a194891390cf3b45b47b3624dc4b8e70fa324f29c92d22b6a385faba2ba1887a9120fa5e8c12ae46c5993b24c16cb693b1415745757b5ac2feae859d5d2bc608871e646cb70ed2ba2a4e89713664cc9b93b0975f4b597f0d51ec60825cb521c3b59711b2dc4486519a1f45d0a39bd11b1b42587b1aa6b4c197b01a61cb499534a15e6696b3ca7a8a0b621ee998a0b6a164128e72fe4dc9db222c617cbe8911822d4990669da24caeaa61ce2dcd72620af16a2a53b0af22c5da6a1ee504b48a92721766889aaa620c34c7b1ce094609b13ca4dcec8992c23349d87b88bace51cb496119a1ec8f8b35744d47b97a2769891b2144ccb38c127627634cd50ba2645e8973162eca99b127230c9b98a18a34cb1)
(br 91
(k 9 38 0xc496a21c2a4cd0a603aa08b3ad622c3358d2e65fc555331aa1024c4910a91842d4710bb23621cc69cd31661ce09b53aa5c43348f0fa24c690d51e42c6b7aee1ae28e7ab2e19ab08548be1629b87a8a92365f83aa5a97d1632a5550bb3c53b06a8811ae3cc8f2665785493b1a12d53913111665c4293916a5687b8d728231a438a92722d4b089331629a5f8a68c21eabf898ba23cacb82510a4eccc9372665e82cc9c8bd36a7a86aa8260c9d8488ae5ac448930ee17e568510b20943c987266174b98b16440ea798af3041e65556d2622f4c185b1922b44998a26e4ed3506aaaa7384d4f71a24dc8f89d98a35c8d8911ce3345faba1ee2666688731a2c49a9372762f6b08bf0bf39c24c5b56429ab188717e72cd59bb30615cb091b39a1eaaa83d37a2bc2e88533a17cbf9872b21f4a393b26e39c128c12ba1e43a93318a4c8678d518b2a423cb112622c4c86ba6a26ae99d50f219a628c1272564ae9872c24dc73aa60bf3d45d879182584988f310e4d4a98e716231497)
(br 84
(k 9 46 0x46c25cd719a30d330b54e40697128e1542d9932a62047882530e5fc5e8791b54dc3f8d61f46781fcad88b2fd350bf0f147cad16110e2e87aa760e6738e10804ad1ea3c56d1335542ae67a6a7684b80fe799ea6b8d317a1541297d19e4dc7693523e3dc2fc9aa7616c589473263c4708e70de0146d0c306725c9a8ed15a3841291226a3d425cd71a23b97b0e11a226a698f60b59353ccbf60c1fc1a9bf3aa30c9b8bf16d324a696b32e3c43c8d30aa46c6787326247c3d4ad30e17e998d70ed2647387a8bf1169a83d8992c41ae1eccd16cb30cd2de6ccb193123e6b47b8911352649d8e717a46c2f4b100f18c788553261d43e9472a617c458ad1c21ec830ed1ea0f6369351623dc709931ae61caf16315a2bc7692614d1c23d4769710d247ccd08e16a2f9e539a634c98830fe5ac56d372663c4339530c6272334bd16b1ea7b89312e1944c8b107699e9d8ad1ce0b69a8174ed10e5bc8f8672b66343189726a1da7397e35a3c4a99391ee5ec5ac7b2b62b4689612660f69d87aa8e2364b83d9623848f89d93324c56c4987b1c23c85f89897a3489d8cf1fc33e6b9671da418c48ad332308d64785f93515a47ca396f23654c419a51a235c2b48b15e2f4c105a99132617d6d1a226a4e4ad0f55342a9530b65845e8e121455458d8d2da6bcbf98336a5bc348633264cc37a479a2224589310ca2b41a2b3a9a35c5849a97a3043443c8b630c5bd1f2ec0daaa8c48b52fd41)
(br 87
(br 195
(k 7 32 0x5894d0971aa5d8f718319a9d83894d5a42ed6f0f550456c9db2a272b08ada6e1ae102478b334c0e22ed332d24484dc598963d4ddb161064ec5f09d9aa1aa7b9352b43849d8da6aa66629830e234cb48f50462765886d0f7734355ad35e176b986513b664d897d312654768cd17b20c5a48909713b2ed7f1596444edb322ecf8588ad2fa738b393b14d3d48f8e72c2c68bd93b5c44ecb5)
(br 157
(k 8 46 0xb30fe4cc5d86a859634318811b16549b9a70e11a426873b661943159f0810ace184331631e678aa8811f45c4d99160fad48d49e218a498aeab20d2ad862b422f4042bb98f3b21ecd8a6a0795a470b2219a39c2cce134251c678f162411b354bf17c1e5390b317e4886a8bf1ce3889b8630bec981949360c20c9a87f3dc2fc8918d1933348d96a2f60f2599321832cc771bd2d26b4989d312622c449b3362194bf9911e251c708ae8f7624dd91b3264ccad15921ca08b1)
(br 181
(k 6 21 0x999a74cd7b31a22cb98e11335bc5b4c50d521410e99b321695749114d2b4504bd16f2669a8a08cd2d42b66688f2e6584b49bb126574c10aa8bf4ccf71411ee33498b221692de998e1564266aab262d2504b1)
(br 71
(k 8 54 0x1bb1da72c25876bd64cc30869ac228ee9869b1a25c289950d20a4eb9172ba4dc129590b30b23c4d508e2aaad878a3e5043d4b505310c1ec7d09a2147386688566439d39062ab649840b120d210a5f8ca2b61a4830ae8f23987894719c3147115a304534739590e21f48f9b531a6bc9b93321c314224f32e23d4d706aaf64c85f97d4d435c2ecd51dc2ccf70e719a5885891b1ce4d48f9391e63ae69b1618f3b4668871ee2c4e10419ea2b42993731a644428713ae2643984318a24c739350da2f8df86a9ae2fc5889926a1dc7b8c623635c6a93537e1dc569470a62c593)
(br 197
(k 8 36 0xea8e119e39c2053516f684ca87888b19e39d5b1a635c5351b15b10cd786a85fabaa089a8b3aaa704b51612365657707a9e6be8488f11c2164408d226ab8839c459af2fced08b1695b47a8972e235ce68c93525f4bb991086654d793535633c9bae62726c42184935e5a45893730433e46c4b60c67dc70b31164c83985fa36bd88d8ce26a7b9310a093959c7b8c519e2d4b88c11c25689a85916a46ca08ed1a633d8d1352663b49b8f71f446c890850ad22d1f0709164c462833a6e6684e54d6ec6bc5691b19e33593)
(br 154
(k 6 25 0x794cd3322cd09ea0ac788c10fa3cc7b845a6e166ae87bb2a2aab8873afa07b5ec588e62b62ba3c8be9e6272589261163dc58b1a10256cb50d722422c9c9da1164399308733c56931)
(br 88
(k 2 2 0x534a0971)
(br 96
(k 5 22 0x1162ec5f9c726e30c5689109a6ec5e99323619a4498d0e224c3387719e4e4ac8f7)
(br 76
(k 4 8 0x3c8fe5ec569711ae7a86790e342768f7)
(br 86
(k 4 9 0x3d4678e714726e6a87397a1e27b9891c222457487)
(br 201
(k 5 14 0x12ec188751c699a123e3c43153931277ca083341796108a07cc18c934e3ca6e5f473883)
(br 51
(k 4 12 0x39d332fc7687d0965643b88926e21c61939)
(br 67
(k 5 15 0x1c45f86788222c4886917a1b14e47b2661f47b87726e384328e7)
(br 59
(k 6 26 0x1921eaad88b2e6b398a5f45f5371ad4ccb88a39da1ea409d916a1ee9c8acac26642187b106634ca9890ca1d4d5889)
(br 204
(k 5 17 0x3dc8d88b2b6504498f534210c5d88918a17e3dd371226343dcb7a662369c8e7)
(br 72
(k 5 16 0x28e6286297a1d4c495b12e39c799370bd1f428e628cf574ca8651023b43ccb5)
(k 9 50 0x9898f236b393317326618c46ccf2623c56f19234c799d51ce04551cd49313aa16770c7398f23e0ac308f3102b49610bf5c57b0d317ead846c98b1e30c970bf24c3147d11b35c46c6295511618aad8d08d218c428e709a47c2cced2e624c219713920b4409615742ccb0a36e196f38e18c1ecd3133134429311e20bed89f514776c56dd908639c5e9cd2e67ecd483d8fa77cd3a010d275c4991f3a6bb80cd1ed7b674258e60d31663da6e2e65ec574739331ec2fe6790a4dcbb91f1ae694ea9db1a6ac8a683e8cd354769b12c24dc708e73526fc99b0606134a3d8ed1c2c68f707ba9a4dc459a910234c218c336633c8d91f2ec56c7b98d1332ec9b90626e4cc3555b1165b4d09fb0c66cc335bb35e2dae3845b1a1a68d85f8862da499a711b33c4ccd71336fc26e3c92e2ec4191f2622e2428709ee2aa738bdae62f4f28f1352765910791713d4aa91b504584b888d90a2c2b698d3b21f46b95b3825a8708d71dd1613cd5505a1aeac95d08647cd98bda6e18a4dd5b1a62fc498629761a46798d28239c3d4bd5f40cd4ccfd97166c7385fab609a4ccc31e20c6bd83157f322555590bf504c191f1ee33c3dc5997b2ec3cc7d11b20cc6873a6e176be88e0f719a5f85faf61a4738810f71f46507b18635c708e715556cae8bf22435c5982c2a3ada629b10e6282c68b696a4dc3a8691ce204be9711c41e6408831ae10aae8450830b4218bf04e2f67b8eeab23061ed731370f75ed7f0d51940c2a3b661343cc5db861cc0b308cd98f63dcc31712d45c5910a6902be8342669713ea08cd99a539a644ac9170c60a41686533e0f4e98d70e61bc7a8f6e78a68a21763485d88e25c6a49315d584575af0e10c551cad91619a678418b546c2aaaeb1a1e630cad8bf31a574218932b225c309911c24486a9ce47c2fd410e74c5950368f217e5aa7214d2aa3d4cf87a88e0e43555b0f16348f99a1c2c884d28239c9c8650712fd89)))))))))))))))))
(br 102
(k 3 4 0x35cf51661ae6293b)
(br 88
(k 8 40 0x2b63d48f0cf63c7b85d3ae1f45ed310f522c3a83d8c3ab2598738f219ebf87ab562b6c58738e26b45b55317f7649b8488bf5bc4dc990d760c306adb6212e2daad8f726ebe86995a1ee5bc5a9769a9630f564c4c5670d75a46891b23e16d2366b9713ca644624910f224cbb93b2a6744ac8c926e8a4429d910e64c988bdb62675470d12da7986787ba665a46891b2626a4c68252a647c4dcd32ce58c798569cea686a4ce97a1d44598b1922b45a96f2e2a08e1)
(br 169
(k 6 29 0x1312d27b95a51c3c55d04614c739af2364e4ad8650fa564608833a64cc6b96126e5fc709711da314cc8768590f53dd55)
(br 172
(k 7 41 0x33cc51661ec9c8c317a186c897647cab87323626a9d88128e0e72ed830ce1323784d4b33042441dc991354ece6afe29aee862ab635a28e4c8c570424c6a8561a63dd970910c5264ad8aa9a647d6b09a93226e37b0e2ce13359cb35dc24c8305d93244833c1226a97e39ccb8c52657b0bd099186599bf12e1cccb95b2da39c8f0c91aa314650b19324384b8bf10e3dcd10f505b35447c935a4276534995f424c750be174c98e1)
(br 98
(k 7 41 0x2b9671bd3cc168732de71c3b4851395b434d830621441669a9221da4b9a50d32fa9b89db4e1aab99872660c66b83cad21a63b5612360792d46d0ee16a3cdad1ad0bf3b55d3261d44ec5b03193216a3691e126132769821a63d82d4489e6304d10991ea3285fa3e1662d5470bb1f45c4214b33c4708bd)
(br 190
(k 7 39 0x1332f499504a3937362266c58348990f2bd8d135a16a25c2b44521c3e93b0bd4d42b8aba360f23883c9e645c02d22c5d9ad2625a97e29a1a6f2b1a09731a5f83d5841ec2d4f315ac18b696128ed283b2a096a3449ab321ee4186b8ca7a83c8d70a26acb48f131220c3287d3b25842e8f30624dc9a8d156c2d4ec93126a5ecb793b30646ca6aaa12e4d57f0bd1b43c55d04a4e5028e704ecf52b416a5682359ced13517a608e1)
(k 9 43 0x1a61e6354354f51da5f8f71a21dc344bb0ea12e449bd2d42d58d0b19a2f287d2c2b687aa621c29b9b10f31aaa688d8d3316648598a097ebb8498698932cc9998b60c1da06d3456d2d56b0f712e34c3456b17c5ac2d4f761c2aa5fab61a63b55d2760f23dd7b0d15bc128408250f1276ea869b9a1aaec9b3266654c48690ea266688e110624c4ed8d3066c49b8c916a19e429312721927684515d1a622c3b4b52765f87092e568344f71940b2488d70c64c4f29413ea23c4b9cd0d31b4568f518d2d4990991391390ad534129cd12e2ec6487d0ca5bc1eada74cd19b106e35c4c9d13167b86357b4dc51d770f728eae8699c246c23d3105d99e9d8d2ac220c7395b10a0f65a97a1322da7a93b1eeb885a88135a112b89c104a5fc9887ba7246c708e706a97e76869a8e60c2cd3b0c62f4329371e2cb83cc699a23543dcbd1da17c3687b9e21eecf8aab16174329cd2b63842c9b52fe4dc9d9d91712659104996d554a38452620746486719e18c5e95b0ca4ec568972e235c8d91f272608264458598ce9326a8970ee1ec318ce90274c4e4ceab64c4b891f1a6aa9773065bc9b94104a46cae85d85f182768ae8ca1543e8e128ecc83b48506896a3849705b26447870906132b185a8ba12e2f84884a1f4ae93b1821943d4ad1ce43848805e4989955cb50d50d51dcad16d21c3184ecbf2ec1256f0f50daad8409ce14d07d55cf72aa3043dc5696a4587a86981f46995a2d4609775b4329ee2765d97a1ad2b44c8593b45543d53929ab985e8354ad3dc76b221ae3a85a93b137382d49393ae654769bf1821242d97f0f66acbd8750ee1f4cb9871e25cd8307b9761a62f88b1824ec7386f0923c42d87b3561dc3e87530e4ba6a1392ba6ecbd8252665bcfa9e526246d6d26e13724d550f7264c1847a6a19e9d8aeac239d93)))))))))))))))
(br 95
(br 141
(k 5 16 0x2725bc25a9a344b68c798a65c498b92ae28cd58ab0db5fc9d8d5)
(br 85
(k 7 36 0x1da9a922534319a918e17a4d4769121221847b89660c3344716d2b4dd89309126e9d8b6ac23445fc668c12ee574b706b3162cc9ba82282554609a5276c486a9922825b4b927218265868902122518aa8b728254876afa1462fe4898629c18a244d515d15a9d9321861fc87065aaa50862a622ba6d8bf99e26e124b581f2b25891f)
(br 81
(k 9 61 0x26a2a557262144668d118a1333b4a10cf18c178619921da1a2c4b2a1ce208324a92fa2e86695b6dc18662b3a0ed285910c51242a4670b22ae39c7902d4a90f51e4811926dc328762ea4d462b1e0d6192508c218639d611ee2721ce359ae3128f854a9a19f2feadb4a18a5d823ca92da3258d26e0fe3258106917c18a509261da5b464b0a1da4ec3490a16d2d5a705d1da5f435c9da6a334c09a535abb8b6840afa674d09b12e2694eb94d1a219e6691f2c22eed685e48135ac4899bde1dad98bbb1e69c5ed6726e62c7b98d302b98be8a11261fc5a85915e74cd291f1ee69c6694e0e732483076a6a314739321da4ec739a72ce4e42ae7390a344be94d30a3dc4caba13233559099152448628890c924c4c9821da26a3b53926e5f43b47a834a6a6442486331e19a4489309e304ac9a526e604c4a760964c86193563463c64ae609ed682794e214988f765c624264692fa39d830a90a926ab69722ee19a35c624cf315690c52440ca2e4850c92047a85ece75d4b38492d22445a86198a334bd04083299e9a8b695e2e4628618be3042a48f1121865a9831ee3d48f873106244998cd2b44b828469186264cb0b50ad9da32caeadaa08ae8548691129c93518f4cc7391f0bd19aa689a9960ce538830a21daa08990511ce5a44190a0a4ac8f726e1645682f1722446891626a3b46598e1ce22cb7)
(br 91
(k 6 22 0xa09eeb18d534a7a8c926e5649d97b2661b69a8548c92765f49c9c15543dc9d912196508d28d51b629cb0972116ae8e718211e30caa93519a5a836c798a15045a9323143d4d7)
(br 73
(k 9 38 0x7a82ed5b29a1a2459a64cc214ed18a1daab8ab8ad99e9a87a8a0939166b68c50f54d4769810ad635950768cf1759908bada55d710d71da608489850f75e43b4812ea214689712665a49b9833ae6ac31468afa1a2a69a555403d614ad0ba14c2c8699823083042c916116699ad35e74c308689664ccc884b9ee3168f9c71ae6ec2b9832ee3cc3048f65c4d45a54d0c12b4678812aa71c2c8c61da0ed5056d29ab09395b49a9a906955c2985705a18a1084892e30ce097d2e218c9894109a6646b4689021226b9812ea144d28389da2f8d496b28218ab399229a26a9b88119e5f5591354ec1a6578b6ad22cc7388b0de1670dcc1169604c28568b32ecc498d1ae26a26aa69412442e840ac61cebe8d15743543155d15a1aeab8871822cc1829a9921a6b38ae90a26a5887b98647c489592821a64cd4d10239c9913528209a3c8653225842c9691ae30c689672763b4890ed1ce538162699971b415ab690229a4c86990e2b6479811124c44cd351d755c9d88519229cae8ed2f42f49a8ad2ae17aa69330a63b4738609922aaa093b1665085d8d507922ce385a9ee3f6d78c908a0f4c0931062116ab88918215d174850ed6b4304a10ae9aa9d87b962344b90bb1ae2c4578f731c35e9a8913ae33cab93b172096a086a92e3046957d19f5a4f382fac62f4354b50632046891f36e6ac83)
(br 76
(k 9 39 0x35cbb9336a42ec7ba7629a6d89aae62a45346d8be17a34c5d0e08492bccb0db55d3326e1b4289a33326a4c09a134e4c4699632b636c5495723e458aeac2322315670d5266314315632ae2a4971910c93ccad1351dab884d54d2b65c4ae9630da4ecac85126e3cd7d0f31da448bb8d329c3b4810b09552fa7aa822ee34c870db1a64dc488c928235421cad65c0babb8cf2fa1bf4dcad14e5048308126a2b4998cb26e3b42f4ae8ed314a11fb15222c7a84ccc51eabe94d26e152598538da2b657879b06152438aeac26046456f0c5284165412e22049d8f76245043b46aaaa1aa5d89a94215e2488905d22c42891302654628a095a5a82f4a918a2145683d1a63ccb10369da166458a92665dc658b51063dc2a49aafa584b88a73045f43d5351da5c86996b1b61a636c358532b6ab93311f35c3d46dae61aa289a51352e4d38aa8d517265c8bac6282cc97b01a0b534c355552ce69c8f8510d24782a4f55842bd5909aa9a9c8258ae15ebf83695b25c36cb10db4ec4d48907a1aaae85694e244628cb30c624e7)
(br 83
(k 8 45 0xb1b5a3f8971024c41fcf53b61bcbd9bb034916428cb34a2d47987314d344a913b60cd3836d355bc4ed7723e1ce9b8bf9922ae2889a89db36438490f534c579331ee26e5343f876af62d458cba8871a25856d1ee604999a731aca86890629ab48654872ec3145eaba0ed5d4b196909247c6984d4ed21cc107397a30845864a765c8458cf12e19658c871625686d8d10d1534739221ee638768db13758c58d3b2c2124b49121a2176628e75641765495d23ea084587f0b54eccd)
(br 172
(k 7 35 0xeb8f72e630ccc8f338247cd51ea22e4b9671a21442f4c532a3242e823cb39ea3148f9421ceae8699ae6ec2c4db05d10a17c509761a21a6618e721c4d42f4a15dc354589821623445e91218a2057d0a132c3143ccbba6e668ab8b4a66304439911921e6679955ac18a9c8cd58c2665793923eb086a8cd18a638aa9351ce5f53b)
(br 75
(k 8 31 0x6a90e578db1a723c69899876ac63683b4db63c2842c450ac648832ca930c1eaa0a3e0872c4768762aab88549a219236d6104b31a1ea4885d0924dc3f0ed2242a5971ee2cc4cc8b1750d35b5690c912219250aba14134c2088f08a6b47b9711a2244ae9352e42a42a4489412f46895d266584449db19223c8f8b30d15fc76aae6543549a8b11ea2a46896a1793545e8c90d355cb095d1662846890a16a6083d4d30ed4d434d571525749c8f716a5686d8588d54d4c49632ba2ed3b0af3122c4c50b10da23c448b31a22f4c7)
(br 80
(k 9 52 0x2582e91660430c670cd76c3cc290622722c8abb2e0d23189c8c20d2ca861b760d622c5f0e61da43876b3a27227867887272aa9990cf1bc4d42bb1e1da3887695e26ab9ab658c6557535a45ab781537626e249ab23e17a9c89cb8e1643344d05718c15d8f08e7a40682f09e2bc3797332e1cc810ed1443357713726abf82b57b0e2598bf84b2f6c182f476a9a7a4c1977322604cc9950e6b38359ee3423b4b1967092644629db2ee65cc19995ac1ad331554ec3b49daba04595210cc0a6a7387a9222c46b82f4549ea157624ed1ce6d836c812ec1ee3b53516a1aeaa8af2ba1245891f2722445d9122721375d557262574b909126655c5dd3b29ab489a8cd0ed4cc5991f26e2bc249690692443ccc53041529a8db176334628c13246cc6d8b91ee674278184f522cc69a727612c5d8af1ae2cc149952721bc2d5af12239c44a822666586d9390a9534a088f0bb4ec5789dad22248f9551ee2445c8cd214314c7)
(br 100
(k 3 3 0x1b62ed3b2669a8b1)
(br 187
(k 6 24 0xa955c5d9671395049d8e7302144b48f326e166ae83798a2ceba89ab5a1aaaa87aac61ea3197d155704314c118e33421ced)
(br 174
(k 6 28 0x23cb69cd18a304ad02a664c198d0815041b9550d321ce19730b235c288678a09ce48840b4a26a354b90f717d2da7397a1da1a6beac63442ecc70af32c6d857)
(br 157
(k 7 39 0x1024d45e9b359ccaafa1bc359ab34a2ce0fc35891266bf8769352e268c9b99533ebd81fcb362c7d436b5a0a44d4650e718cb585aa821e116aaa9121311a58f0a960c5d848b4e2aae08b9182624554cd39a144258491aa674279693023dc36c368d52c418a988f52b44d4af)
(br 190
(k 7 29 0x3d41a4bd3d54122e4dcd58988a92dab8832ca968c5c4bb14d2d2c28a093363c30d7b11729ad28549e61411cc570a939c6d83d456aae9a854b320af26a5e8e72c45d49a857af69c87a9a226a6385489c96938247cb599f1664798a1a63b4b09991aed68ab8f330420407936d4107a4c49996f2b64dc5783388730c739351825484b09232c63aaa0c52c45119726a56ccc9c92c27149b8d13465ac999ad19a3dd7f)
(br 92
(k 6 33 0xad10e4587a97660cbf88914163c1499d34a6b43197b3625a4b09331aa12c504af0bd2143546d9221962b8ba87a08b4d5370bd35c6385d9ee1ee288c11a23344d4b1)
(br 66
(k 8 46 0x34c2e9da4d4989e10ce18cc899903b26a5eada0d321c9885f65c63c4d54d2aebc832b8e19e6545886e356c186796603b5045908769465d6b0ad6742b5bf06d11e1fd8b08b20c56c6d8f51cc1a57b073952644588130b218c3f83d0ca6744197b1343b48905689a8d27248b5fc2c4491ee4cc688511aa1ea3446a92229a50458935352354570d11aa9b87694129a5e4bd9372fe5ac998d11ee0a4e39a90922246a99d0a21e431ac22fe5786d8912b64c42f4d35a44dc3b5353565bc0f47b9312fe34d9131669c998cb176584c29a515eb88768d50d123c61058a7262857982116174a68db5542b4cd)
(k 9 38 0x4d41cc668669864dcd29cd35a1c436c6518f0cf4d4ca8174bd53434d3715b584c28f72664583dcc322433c5aa8228222caf18e1da5d8d12a42a4c10c11446acb10cd1b62585e8388ab91e304b396b2662ec8b3145a8c518619c609c10c21947a8cd30a3449b873a66116698130da5484f0ae674798d718e1447b87a896cb87386d9522c57b05e9626a84087f162d48588c532a248619961ea162358cb2b631c9b8db1ce2bc354610ae3440ecb395226a328a697617a6289a982654910af08b1b6116628bd0e716232815196224a09526a46a8bb0a23186a89b88f34c2f4c514d2ec2f4cb2ea29a738632e2224988cd102654768c11b6b4826a458bd176654d585a9021947b8619121a2488688e65ec6383895e18c41869996106a0952144b484b0c33144d4d50c5124798be1223d44e4ed342584998af1ae5ecce8f30ae1da448730ed2c22c5890960da31873b06162b599538e3dc9b8a68b12da6a8d10c2ada2445e98a0dad483f8c51442ea5eb221b6225710c55a432ccd0923057f0171750d359c99a9a31eab81bc8b282c88238ba12238848b1a1eecb899af2092e3899b5a166c18204988b134cc8ac61229c858b0239c34ca90459aa19676841b8e356c18f318e65c5046917c2c4354ed1165d89c9350bd17cbaaf62ae0ca488ed5cc26a6a8e74dc354266b691631855c4d4e722c76afe06d354a083d2242a5950b31ee58c9b8e70e659cc58bb2665fcbd9832b66143b5ad02cced106b69ad1769c8c72d41eea681b4ba94d5049891f32265cc19a65ec5a8ed1025accaad20b11daad93134e08c5996b30a06c0a98316a2ec7998a28231c39cbd3162bcb491f34e63cbf9831ee1a45b56718ab88a699a0a93b487169304ad))))))))))))))))))
(br 80
(br 66
(k 9 53 0x14d2aa708ad26e64cbc9c530a55c1a8552623c47a9350cb26a438611461ea678b395539c55456b1623655d870b51f4488679ee26a2c53b1355ac5559709da6a384798669461bc488e60cf51d1f0ba0b134c7a9990be1342e9cb32665c9d8f72ba64559099a9a5b8aa8ed3141ac17cbb88716e658f754c34c54cb719e0d6c58f32d259ccb87088a4dc9d86d1662d8769992baa084d43d9461b4e39c930a3d4589533d60b1384cf99646cb785b322714398739a61da5a9592aa0b13849d8b52de4cc7899a162b48ba95565c5dd1f0b12aaa0ab60b514133ca316e2c4a68910da4ec738450ce2b86683d95e39c1da3c53528c3847a8fa1a63845b0a31dc3145d2823dc650cf1622dcdb0cf081334a09470ce3c44d47a9a62a63b91b0b14ec34cdb26e1cc1ecc522c3b4588732ce2d48d9e528e22c8f8f519a1c2aa8db20c554768f518a2dd630ed18a2b43796907f55c0f45506f61c1248332e2cca98b70ba16cb187d23e5547b8b525c3b4c19910cb33447cdb2722c433458a9a0f65987d0c219a7b94116e4cccb94e1da36c314b719e72c738810ed2b433cb494624436c5b1352cc16c970db29c3b4451773dc8f9391162d49991b2825d87a8678a313965caea6a1646d95516e5641467698a2bc1bc588873343085892e4cc5d91e07095e9b839aa64ccc885d07d2dc334a706e1c2458788ea2b2c99392360c99a6708cf55434c7690e2d25559715526a418769661125d867ad64ec47847d5311f574db13332c489412ac26a7682056316ea69322a639c314db2b2608504cf1571469a9392662ac608f50ed36c628569965549d8b71ee548b9)
(br 76
(k 8 47 0x2f658cd329a62c9c9c539a1394d55b1676142ec9a8c62b2538ab93525cc18731851917b50287330629ccc9355bc6bd731532b6bf87b8be17a1ee3f94626ac68aca7611e5f51b0ae2b6378a09352dc5ec9aaee0b2204753122b21e8306ad97a268a9a6e2fa534c71372b628cc793929aae89a95617a659952661b65647a98a2bc1b69a93b2ee644ed0ac9415f476b2e0ed314478c710e30cc889332e5f4f099d0f21b4a098d55442a28d672c6554b50bd1353b4ac8f73041b69a8deab65dcaa8ed18e504ae8fa0933b40ba69a825c8e7)
(br 71
(br 92
(k 7 38 0xf34d49c9691393d49b86d90e46c39c931690f43b4510ed1dc488d98c662c4c53b0e60d34d55d051952ca8458ce20c1d4610629b621cc10db29c4dcab0ed58c9987a95d33458c48ad60c356c9ca3e2727b8549761ce578ba95d5040ea699352dc39c971352c46b8c7)
(br 85
(k 8 52 0xbc3582db16844d09dd3a20c4d49cd17a668c58bd4c48b86f1a102c6d91b23e3a63849baa60bd4dc471893dcbc8a395e1da3b8b71591eec29391122365686111f21c4dcc799f1e6c68910a997a9a88b95361c3d4768a21ee318628af0ba2b43b8f312c388c393728e65ca31cf2de4e4d191623e3d4b11a32f63b4bb1312de788768db15551cc39390f69d8669061535bcc584990e2dca91312aa4dc750ed12251c3346daaa608549530f534d6b0d35042a533)
(br 87
(k 7 42 0x4dcc51164ecd59861c2114c8979554534510621a61e87f302634c29312d64cc798e71754d45549aab215534c62b1e1462664088e4e4334f51352b25ac9c94739e28c9993b21c194668d33423d4ac97930a6746287730e4cd990b51c4534448709a68d830cd347c3346994e19a308708c518c418739ae1ea2d5411821c21e4b71352a47b87697631c534b1)
(br 160
(k 6 43 0x6d9d167459d4d12e734988910e21dcb585138a3cc4999133261cfc9a63b4c487309a29c6398d26e1944385a9524ec518751621a65695d266184258e732a4e48d95b)
(br 67
(k 8 43 0x26a5d44d4a33c230aae82587a1142d58911b5547a45b38e33e55ddb0f55649b96305e96a6689ab0247c2d43586baaa548194ed30456c931572a6d782d8cd0f49da5a9af2b273c8b9311ea6d4be9a930a6b4d998f23eca89b9351ce2d58d0b50bd3d5390911352a4590591b66bc1e85d1523c83a8c21823b86683297a2b27a8c615d34c608e71cc2a69a9890b64e5911351ce186aab3a18656c670ed3cc0869a87b19a568609e23dc3cead8c113565d6b1390cf4d53b0e12c426a7a8b123e2b4b717519a47c5551b29c2dd33)
(br 91
(k 5 16 0x1ee47cb48ad2ba3d5530b2384998510e215cca96912e51c8da9a554308c1)
(br 57
(k 6 34 0x1b63b4ae83a9c20d67cc27a6e1fcce96b0c21b69a8358ce1c21d5d70f50c46b8710ee45c608c71ee3cc3189714e28c2d93b1e239c9988315224c58939)
(br 96
(k 7 37 0xae8519553820b4d09790ee68c2a89751c6b1462f2458d30c6224219a70a616cc78553c23c4d19953425f5350432aa51cb19694ec1bc610d329c2f49d9523dc0c65eb3a33a4189ab022ec999370ed24c1266289da8e2ec6b9c923e2886d86d4e4b5862ab22b45a8c7)
(br 84
(k 7 32 0x12e534448ad1166242b9950f329c7b99716a244aa8e11553b456c67c5f4d41e4673462c64196b0db4ec54d37076a9a59cbb0f729a4989a85f27246c9885e9ea45c798bb18e3c49b94626a5f4a68e20e12f6cd85a8e127226a62b122a6a38ad0f618c33c930c75ac47c830ce1b64b876a362767a9371bc54c7085719a1bcd713b1dc3b5330c20b54d4e7)
(br 153
(k 2 2 0x334b78e7)
(br 115
(k 5 23 0x9b8db1a6488db534589c265c389c92a676cc09371a617cacab61843b47728e5a4c79632ce1ec6b955)
(br 83
(k 7 32 0x30d3713755cdd91f14d51c2189ba721025749a93930aaa86d8fe186ce876947102272ae93531ac48204d31e2d78668c316430c910318da2886986d8d63a85e9ee0cd30d9517b1a65a8338de2c651c9b8b625c58cc70ed316d18384cd1ec4c49bb0e2c65d85a98f0b16242c8bb4ec3349d9060c64984c49d98a8d861)
(br 65
(k 4 8 0x33e5e8519da3d4789952ce5542d4cd)
(br 49
(k 7 46 0x4c4bd28cc89972fa6248b85101269ce99ff12e3cc51cdb09c98aac8368ae2c43b44498b64c1a45b070aea408b1ade18a3d44b0e11bc565851752bacc99d0d30b67fc4b99932665c311592442186713956cc385918e0bdb16ada6a19eaa87693524c0be518d7654262298971ec23e5e9ee16223eae8e20ae9b8bdad61dc9d861)
(br 203
(k 7 38 0x1a30a64ecca85e8960c42c8d71e658c30d990f125c499593ce45cc396b30219c48856a6a15af48610c331cc598d30a3dc8f89aaa61c22fa9a8e226ab78708d326a31d371752d25e4b385310215c19a69b124d4b593b0c217ace8ad30a4584dd352c428e186aa8465bdaf0a31532fa368a21554d539)
(k 9 52 0x2c65e8ad3d42f6618cd99e46d7532a1a6ce8beb566bd4730e62c17b34cca9863b5370c366428e62ab62ba564bb07b3cc4dd850ad1bd534409930b262cc89990da9c836d5d4ec534911591c24dc408ed4d41223c8e115a3b85357b26ab58d993126e4e44d55b3164ec259851221346713126a51c6695b26ea986d8a6986384788ad1d44c45bce799f39a654f09ff356164e09c50ce71cab98719f4dcad89b8db574c31761dc9c97930a4d4b593b322c485103d49d98a4c4cd26e4d46f13518418a3c9262724d46696928e1d42b8f33dc2a65e94d1ee639ea6648b9d73920f4769cb356314e691b09e4c43b8451222ec18876aba16f5ed530a69c2238ac99f62c19aad93776c19c4d3ba14cb585da76184bc9850ba24c9c85b3ce1da3f98f0a21d49a8c71ee18a79aaa2624ec8b4be9752f29a89ac1622400e9a9261ea1869a85e15a05e62a8e2f654c638b61c2338611531fc7986686f0cf186ad94d15a62c2b423916276c28bc8d645cd99953024c424c7086219a24d991352047987093126a3a8670cf1fc30b121264e51f0a69893847713b39279c35a6e1da2887a8cd16456cbb1ee51815d3504b62c358709161c29b8230b654c309171351dac784d0de26a7b85e98e3cc568f125c2b668ce698f3266ace29a10a628d470aa8a330d3735226ec587a8620963f8679313dc4dc230f569c5d5870e13cc3d4511262245d93b3d26047896b0ea1dac28bd1554d44b89118e4e4b50451ea31c5a86d97a2ecb19933025a434ccd2d66b807528cbe8693b4c50f53c45d89307a34c17528c4998a63c9d98b16a204f49810aa3d4da8f10f69a94d2d61647b9372b2388cc93b03c979384c28510ae564b7a6a18e9b88d926276168712c4534ac95331e36cb398932a15cae8771c21c24dd550cd2d415cc792e1c237855d3528c2ecc713135c8f8349891ae4dc9aa721c2288710bb2c58d))))))))))))))))
(br 92
(k 7 35 0x989352b62727a9a32360f42d8910a226a2a4cf0d31eab7898966146b49831561792a5950e72bc419330af32c4dc550579da6089a96e0ba28c2292e2eab58988f5122324d993947c5d8518872d42f476ac61753d4ae99a1ce34cb111f1b67b814cbe8ab2a669a822b66b8c7)
(br 160
(k 7 41 0x6d2ccb712262c3c98f11269c568ed19711651cb52ee0f25d93b26e1b6ad86dae620c3d8648ee16ac486d8de1d42687d14e0ea5186d9ae0fac69330ca25c5783284515e2b4e38b30fa324519cd0ea25cad8a73222acc18f30ba4dcd499d3841b6baa361a69c89d9ce15eae83299631c58995)
(br 90
(k 8 34 0x33e43ab64dccb8832de3dd3511f4e45787649b9853847b9391ceaa873b06a98a30ee03cd19b32f6704159ad27220c9b93315e2d67b97f30423e518e62a635c9707a99e1aca70f762c2bc6b89c99e62851a361ee9d89c9532de133384b787532aaa8e7182b38f551c315551062244b8b31ce7943e85531a3043a93714e2449d9832de5ac34cbd1ee3c46b8715a41d43dc9b9a6385630708873b4a98e728e2fa3847d1ea4dcb18d33122882bcaa96934e46c4b99f23e58ce4857086ba87d30665831e144d09daba8d68618a30de40855d892a43b51b1bb654de82bb267a4418790b4a66e09635545556b0834ec6356f23e2b46582a9121f4788d717a668569351ee5bc4b8c514e60c3dc932d25d83055528e5b84dd572625a4b191b30629cc391f1a62bc449ad12e51c418f31262ec5b8cb2725889a8cb1622f4c7)
(br 91
(k 6 32 0x8faa66d8b115a2ac59ca332a2cc618931476ec245691392ce438a3b56262b58568de1628d83e8ad2bc268c72ba32c998970f20f29b8639c22ee4d4c51354ec0b27aaaa26e608e7)
(br 87
(k 9 35 0x3b53309e63cc39933b61ea8d834912668c92ba20c3a8a314d3229a84d4a361428ca713527278c988698cb554218f50ee51c39831b5a46c870aa9a6cc86686916662c8f86f19635cc382b0f559cc29c52723c45193560c4d466567244146708e219a5d8aa9ee30e4ccae9a12723c43a8cb0d247c3891b2ac02899aaa9c21927a9855a4334c106848119e669991553843495d564638b10388c93849c8f51470465586699e71cc998731e2ec5383126e26a618c13062c45498a0f521c34cc526a18aac8f71624b83d8cb14706130d3310e1ee5193908e244588e71350e74e4ad0f51c43849ab1a1994cc73061ab63b8998e130a266408f55a43143c535574314c10f520c5cc2ed332ac4d4510e11ef3b6a394e4dc8b0ed1464dc588c71222acb38cd1f44d45a4bbb1220c5d88915a60c488c70fa266bd8c51823c4d09c52365648f8b15ac5e4aa93531e25c4483d2d62ec408831667242287d3021d4ac8b13063dc669891396353b)
(br 67
(k 8 43 0x79a8e3849a82e8d1a8ead851cbd6445a43d53154c1ea3e8e226a2f48d91f2cec683db0623e30cbe8b496629d5903fab6b58a387f4cc19a51c54adebb8384a93923346f04d54d2f4b491f1c21c5850cc8c2aba5e92211f1fcad86f19e2587691f1dc1ea1746b99a076a6aa69522a62ab2a03d99a174799ab09e28ce38772b2ada6e0910fea69354e43b4184b78b31c232cb599ac4b9e4d4988a98ba196d98238cb68c32d970ed144d39832ee196319ab0ae4cc51c7b0cd65456d371ae19624c7f14e19664869b0a1162585e9ee1c4488771e61d43e8a323e4e4650ed1350ca678d307547cc1033ce14d4ad13119a3d4b11530b11fc998b79c23469b9bb0ee3c48f9391822b4519560fe33c699590d33842f8b11665dcc29971525547883f8b315ce70c48e71522c4cf4ec1c2154228a715a2f4cd2b669cac8b12764dd630d70c90ca3b4e12624d4698e60a947c97)
(br 115
(k 7 45 0x30c384cf67ca684b27613cc39cf35a6cc789e90c67fc9b94663c1c251b1671c1fc9713b1e2c286d9061b63d8708e264c4e597070ade4dd590c15dc384ac9920fe3a8678db17c998c8aaa1624c47694e1922885d4cf2de2b8678ba9da498568f22aa59a6a2dea38aaace2aab18699ae5a4c1873)
(br 85
(k 8 42 0x1551a6a385f33a65c628a39b63cc3cd7f05f4dc3cced0f11da308a386528c488a986b4cd55591147089186aab3226e5547d0cf2a629a5751f5641fc488ae3224dc66b0e2624dc1fcd08911eeb7b160f534c488a3332564cb8e22ee4dce385d3de6ccc899518e78c5e9870fa604cc8610e130c789355f419e359262fe4dce1848a8e458564164cd33d930cd60c26abb89331e624c199323626a798ed1e2d184d53126e36c4dc8b63417c618f60fe5d87b8c74cc555390ed19a60845cd312246c6791f2cc1b633d3520c334a68ed2662a66d8a3a364e4a90c50ad34c29ced1664dc751331553148f99626e36c4dce3afe6447899f23e4ccaeb0a19e2c4c298f30e3c45695d0ea60d3b1331da0ed5553b1226145894d17a60d6b)
(br 69
(k 9 42 0x1a61743347a8ce46c79830d4727262859b46332588e0b0a2ae384588bd1e29a898ad60ba4e4c495d30a64cca9811da9d87b8ed4cc34c3b470b123dc988451664d4798b124c2722f2709b31964c43c8f306734c534b11665acc69950e14d4cf08e1ec9991b63c162699352665d85553520c58c51c518be17a9d82313146c7b89a9762044d4b10c52449994e5d4e286323e4ec0bd570f629ced0ba154f49392b21da7a83d2de5acb18813025a4a698d08e19c288831ee2ec698b11c434caa9310c34ccd19391e61ea598830c21c44893b26a5ac5d9521ea30a32d3555d16a9a55cb11c90bc698671392a42f4610bd0d648869a2d77c82c29bb67ac3185d54758c4d4cb0cb68c4e5732d60bd28c65b4e162645e90633164e49d82eb36ca8c5aa61eaac832d895a45551b0e120ccf0f126a3d87ab0215333c58ade1862888f893196f38668b12ec99ab62aa19f56cac8934d47a8fa2d226aba82999a2a61b58913520c3349a8ce19e67ca9baa28e8f8baac66044d58d0a228e69866b2a26a56c9991b2c651d390ba2a5971331c23d45487d1623b8bfa6e0aa95d33c659da14e9a933166144419392b2608708ed2b436c730ed1b634c97)
(br 83
(k 7 34 0x3b4c92b22444c4bd18e0da6287f3026343e8c3b160e14d53905f63c245910db3164b86196618e449371394ec34c62b3a3cc30c4b93b2de1cc3091b0da6bca38b31ec418988d318ab183d93b60c1b46194d2ea2043f8b326e184168f10c31ec7b99d3061744198d18e4ed890639c2bb82f4789da534b49961da6086254d03a7047693b06527620ce105d34c51cc51966687a869a6a5885e8db2765d8aaa660ed4ec93)
(br 96
(k 5 20 0xcf2761d53536ca387327219c2a8ad1ee35c668832d65dc599592de31c99937)
(br 75
(k 8 53 0xa33663fa6a19c30d55135194ed8913021eab38a6b2a23ec39a30c61c24d4aa9dd0ce744e493132a69d8b11f60cea81d08a08c448433266343087087134e1e21869aaae54858ac61c28d8f326e34c3849a8d363c31e9a9473824dc70b2226a5548d8690c2654799371a6ac862ad21b623e3f8d61351fc3d03c4c328e46c308d71bc2f8adb3e3cd9d0f51da28e30cdb1cc47c9309ca6a5749b859cdb1fc4989a1966ac3fa660a34d4358b62d20a998a368de18a4d55d26e18acf96317f6841b58d3aa5d4499830ed47d8903f8e126e5e8fa1531623f8ed3241bcad1063dc32cb306d8fe28e61a7619647c9a93b65c638999352764dcbb)
(br 68
(k 7 16 0x1ee17a7aa6a2a6668e10a246c5d99aaa8668c71cc1523f8ca0f620c358c626a384a30cf0b330ced0f50ca2ed950cd1b62c53b0cd13528c146ad9c23c4ad0cf1ea3b4770c71d41e26786f16651c9d99d2d255c798519da31c93)
(br 177
(k 6 21 0xac97a2b47684ec7f152669024ec7b91b2ba3b462b122fe398708fa1a6b581fd8936c192a6b1654c2d659b2e0cd4c469b1a31ab78549061ee9b86298e272658b1)
(br 89
(k 6 22 0x19e31c4196f162244c399123e634548793063dc6b8769ea0cf3b5352b226a5e8bb05da3e33cd31470bd59d3907f1da33537)
(br 183
(k 6 26 0x15517659c999850f63b4c48ad0f155c19c6d0f165c195a70a61cc3a9872a61bc244c33062ce7b98f28e62c6291f)
(br 65
(k 3 5 0x56c708bb2624ec3b4a9)
(br 155
(k 0 0 0x0)
(br 57
(k 5 16 0x9c96255d3526214c8d86135c3793b2663dc47cc318e24c7687d)
(br 58
(k 6 34 0xba204e13c65dcaa87104e0f22f9810f12a49c8772361391c247c7f6241e49c8c23cc7b8c48f664c575952762b46198330e4ccc785b0ba1444989118e5186b)
(k 9 41 0x10218a3b55b0e12a4a3366604798f70462f64e4d99760aa2ec2ba67ab62b86189c946d3848b1a35a2445db2212217cad8d719c19a618a6272ac833cf51315753b13b2a630cc918e2ba5d5870db0de2ec384ae8ad22e55c1087f1753b4228630ba36cd399e3247985119f1763d8618810f63dd8938e34cc0a6a0f59222b4668bb17a3249d99ec985d9bb6bc66c118531f41fd3330619e35c298c728e5a48d81a4ed314d98231a654cca8453025d4668c926660d8f0ed0f54ec13130d870ce9a8768ae1c23d8769e60e11ad8d3266bc8d88f89d9dac787d3064cc9302a4118f733cbb27277cc29c13560fe8f847cbb56c2985d32226a3825655b24c33d8f09d8fe1ec7d3064cc63b460bd28c4086f1911ae6199334660cac8f319234ccb00d74d47f1da32466ab659c54d310d49869d88fb8a184204790c50d74d4338650ba184548ad262654910f526a3b48db0a144a308a45c698f31ab2723d48f931236498669ee46c4999e3c4339ef3b6604fa9a10cf664c688134645cc99753d2754ca9853ca644ac8c91ae32c8f8aaaa6b483fa6609aab64c4b393b1e65189a9ee114c08d319a4ccceb1e0db0fe66d351da46c6693b2d25547d046126c19af62c1267a81fd331574e44995930a604c69ad326144c1a6a588498498d31fc1fc6f0cf31cc18cb32a5648fad60fe35cd995715b67c33cc8b8e022288c918938455d7d326236d68c30f50572a69a9c12042283d08130a7042e962272b38be89a97aac86299a5a41dacfa66186b584887f51cc185db5e1ea7bae60d74d4258ad366604b48f3176176988d328e46c4d4ed0c963cbd93b18ebb84d44ecac9bb1e63f89db1a102c583fab61eec299f0c217c3487ab8e1022889a98e5a4a3946025ace6186132a144dd85d38e5648f8d72d251c3e8f718e4988f95b5dc5d469ad628ec18231670fa2f49135e4cd97))))))))))))))))))))))))
(br 76
(br 81
(k 7 35 0x1f43c94d37a23ec687baba2aa428ae8a226ace8c1b02306438b734a1523d462b122aa4d44d4bd6443c54703c9963148b0b1312144ce84f2b2574798591ee4ec770ed5843b4b50b523656c6d036d5d4d4c90c90649b6628f716a3c459af61da6243b4db16a564810c90873b5770629e61bc5a8ed14e3d88f99f1314ec6b88b1ee2d4830c526a618628f32ac29a5fcb339c26a628b11965dc5e98e16a4486487aa3e5c8ad8cb2bca0937)
(br 90
(k 5 21 0xd7504568792b45e9993022dc62ace32c8d99539a2e42c8f10ae4e49a8ed1ce2144e4b1)
(br 98
(k 7 40 0x3b4f52e2725168f235c325350ee1ac3984b2762de6a9cd332164ca98334a834354ab0f33043b58912617f36c608a927622cbe92e26a1a44d0c12e4168d317d1da5e85d8ae4ccbb829cbd564564b30f52dc54d3717b30c568b1)
(k 9 68 0xd359c354725355bc59cc5b1a1dada9d72faad9e940e6bc769b53ae634f39bb346744ed9c712625d009a941a174ea8d71763cdab0d326ab58b3be215a408590db1aa2b69a97a282cc99317d6044d5711355741ee6a89c9574d476933326ce85e8be1622886d85dace648658fa19f1fc5f4354ad23cb8af62f61da9a90626a67cbdae639c23d370ed0ed5f5770d50a69627891209159c4e57b3124dcb318b1ae25cbbb0626a1aa699371352725895e0a91b664c6b95b3d4da8598c35744185f1da1743e99937618c8f9531124ccab9392e6a383a8ad0f5355951371a62a426e5693954cab1351575ec9b94712626a3f90a0db3d48f88f2823b4a70cb11b3545f4f51da5ada51350db5753b14d1533822a4da8530ee5ec2886530229aa39571023029c98907a5dcc195b18b35d008593323cc9b88916239cca859aba694b59a664c418850d532c614a718e17cb88ed2765cc3eac627228e3546357d34c65ac22b61524c4478bb2722243c9db356734ad8db34c53878ae61f42156126e39cb193b2666245690e26237aa084b33a5dcc59810ba35cdf9370b126e4c476a6ac884ec9c8ab9b69a96165c4dcbe89aaba608428439661da4d4ad91e282cb98910654c5587694e31cbb8b3b2218ebe9371124e429cc1266aa89b8af15667c35c459a65ec4b87a91e2b6608750a3a9a8d85e98e36c1e8f32ba3dc17c872762deab91f0f559c645630d364cb08e72fa655590f32ae272789331165ecbb8679922aeac93b1ee2cc4c4c12362b6ae8ad0b11669b83796f58c2a5952c251c8f8ed1ce59d7f1c926a2c267cc39952ee2ecc09e90ee32ce693730a114c596b26abe8b10d720c3e97f15e0f47397210e624c08c33225dcc99992e260c4b99d2b25ec9a9470fa36c46d9734a6ac5056117d2e4ca93b2fe2ac2887a90a574609371ce1e4998c72aa0f4b7))))
(br 85
(br 181
(k 7 34 0xad54c658659523cc5bd890e61ea18d9d0d53045bd7d36e584638a992275cb984895e2a65c9a32ba6ec3dd7f19219a6782e4af24c17257b0e2ec4c51f05345fd9f30eb68630ea3245da66588a998a2ee2c4d10cd117534b08c95643351b05a8f7554cf9bb08b1eec79311622b45ca7617f32cba8b918a5bc988ed19a65d83)
(br 84
(k 8 36 0x1a657a725bccf8d10b74cc46cc318e146bb8bb2f616a554910d361c28c930ed22447cc90479b69a9a30db1e6c58f11330bb1da478bd192a688f82b972c18638f71dc3446108f2661eaa697d2ee184c08971122447893165470820c4799a23e4391b12259854cc518e3c46894d17454c1b9771c24287096d0f74dc51878a364cd851532aa2cc9a87d23e344cf0229a22726d87996a3c46489318e4c40a9bb306604bf9710c66544884cc8f1945188917a47c678970bac686d859ac29d8798b912e31c3ccb31a23c46498218a3cc3d4b32c45bc3353323665941)
(br 72
(k 8 38 0x23a8e438b4b16674d18eab3e3ccd28a6a6e28e708ed1a228c34c6db060d12e4651612dac38712662665d87b06d1b64185195346c23caf11f0de36c6787aa8e4e4b10f726a344c70bb1ee384c18ed29c26a7b986058a8e7a8d133a60c5799f34a2fe709411da28d910b12c236ccb1531da2da33d3564c3629a947326bb8354a3adacc86a98b0f21b44cd352824e5550f330431c2b4a35743b49a8c1aba9d88f8b12c259833c9d8dda6a6aab22a614eaa9610c72b4b5)
(br 71
(k 9 45 0x3cc4287a91229c988cf1821e6ae9992e23b48f8db08903763c9aaa617a54c590cd1a22ec3e9e307e3cc3b8710a24cc2f53520430812c67b162d8630af2dc1aa62b2a16254c458611821f4238631b61742da36162564a9b0a1861fc69858a6abe86098b19aaa85bc539972c541133182354334c562433c704788e13222c4cb8390f1354c32b42b45e906316598384769335ec618af1623c53b0bd2a60caa39970c63b45d9910f245c789330bd11254d59089164c28512aa33e8d86a9065842044495e15c9d9410e22f8c592e3822043a8f30fa2dc9d91f0be45c998bb15e3541f4d113761cc6871282144bc87711225c429351623c4568c12725a9023443a9f3052104bc8a72ba1a4c085d15a634308f123e46c9c8510e26143b85732220c9884716e1f4318890708921fcb11165049a8f70f14ec4b8b30b63b47b06897127619433986276c59cf0a261c788b12ba1e2ac93513530454d4d1474dc998f3062a8e5794117651819a699371a27443b8ad0763dc6d86bcd354cc69971e61a22b5895bc73dbb0b31c42d4f109624c20c570d12ec588a315519ced8611824cc9d93921c1aa668c589b9ee4c5530c6144448c106aa8e57867d6d28c0fe17d536145d8972664ec54cb10d316e30879a6a2cc28c870f630cb9)
(br 189
(k 8 40 0x428e653889162604999a326a0e61f89bbb62a6c783996e2debb8a998b65c4dd870d319c3b43354d6742c4c11720ea26e1d4f723e2dcd517516ec687b86699e419890c54e44e4cb94730e6d8ae899a9a146bbb3e1ee5dc999e61b65345aac219e54dd708917c096628a76142243551f60c47cd117728e62d9314d5f45d8a695e1aa4d47aa762ea1b65393530667c7b8b329a2bc36c895542c4b68ed26a112aa88f9aa28e6d939066aaab08266a99125bd8d1553442258311b68c214bb3122aa9d97d64414e3d5470a3224c59d72c2634c39e308a31c6499f1ee2da9a8aea764cc5d84495e5f559)
(br 92
(k 6 24 0xdd99a68c228c912634468d790ed62c3e8b30b69373025e4f71da54d5d1473143347b0cd1ee5a866a621ee608cb0873164b8bb04b8f527251ca09da518679860bb5b4b10c34ec5d535)
(br 68
(k 7 32 0x65a3e29a5993126e63cc59730b11f49984dd6f31e33c8b11b60c47c970a712ebf8708f1574288988ca3043d4871da0752b436983116518518be0872b47088b1ea28ca09916542b4658a31665a81f4b5146aa8609b61ee36c4399f08e28c590569822c49888764c28d6115d2ec21cd117f4ec344af)
(br 195
(k 5 13 0xbbaa63796f16f33c5851b2fa14ea08a09b66eccb9a31661ee9d91f)
(k 9 47 0x6ac6d95362c34c971b6615691336bc6ac8fb1a12e1b84b8ae7544d4b709a902ca8999375645cd1b053b1615a238ba16422d4118b23ecb851d1f1b66482c49734451ddb1d718a678a3afa0db5fc6b11f71c3cc6695930430c3cc7692e2055d0db32c0fe54c7093526e19cdb9331923056f21c18a8f93519e5fd8f0cb0ed33c438d33b65cc9bb3e08e14e438cb1aa33c6299f11f2fe4b81fd3362c54d5d15d2a66088fa722a61bd3721438429cdb26a32e6993717c384648f70d510a60aaa06721c7b88564c25ca38cb1822147691f10e1acaf099b5615e29cc133e41829d6f2665d81b8876ec63cc71333222bcc49cf33a1dcbe9a533e316ae91b38e64cdb8b498f3843b54707a98a1f43793955425cc10571825b89a93320c67c870d14dc2b5411763dca309bb1611f62d9724c19a768d331e2bc2bc930ad4d4314570a746c2fea991b31e504a39896642b58136e23ed18bb08730cfd9930d3304384d11061a26386888a3544d4b10932cc62d6f5dc33c5a456afe4e4c099728262458a761ea3b432ca30bd22c2284595e1ee308d109764c2f48315d5e43b451bea1462b87ba6e3ccbe8669821666a89997631c49899ab21b63858d17f68c214768db6149d85056933a694258b334675cbe8a09462bc51d3b33c3d476b221ea3058118f2fe5e43c9550ee1c4ca9371763b4ee88b0be28c68a9a30cc4ac214e08b3347baa60b2d58799462a65685384619e2586298631e9b89b8d35e428e7ab022ea32d850ad18a2289b85d51f54d8b0ed0ed2b58d05399ec98d50f11aa49829ccd1ee5d85b8871a66047b8ea19a32caf0ad4e43b4bd18e15a584d111b1964b8c10f32c44cc588b326e32cdda6a1160c35fd8b4ecb50668c72bcb79cb3123c4989db3525f4a68579622d42c5af0ae604c68c59261a6ae91b1b64ec7b86995a68c24cb332e5040ce5190e47d83)))))))))
(br 92
(br 88
(k 5 19 0x9a94128c5e8971352ec638b326e24c618e715e4c4368871a635c9c8d1)
(br 87
(k 6 25 0xb3244498c912e3c89c97ab38ed15a6246690e29c354568f323c5058b0d51f45b9372d63dc738a38f31473b462cf709aae85b9ae06a89334c7938233c6b939314584ad8f528e518c12624d43dc3b5674ec32cc7)
(br 73
(k 6 23 0x16d1fc548873b4a38971a21ecd293b0815743b4b30cf20c25cb70f73165e87bb062ba3e85e94e1766b8c126231c5184e4cf1a62ccc197712e31535)
(br 69
(k 7 41 0x1965a8893ae18c208d308f33429c290215c42586d8e66147b93332267c2ccbd10a35434c7695a15233836ca920c46c5496e18a2cd6b0791ee2cccf8590db3b466b1615a3b8768d31941b4d10ad4ec34d370a71441e47d0ad1daae9310a910e9a8768ad56c14e6d95d26abf86183c8c30f60febf9da3dc798b528c3547a867aba152ad97630421c56cd511f2dc97)
(k 9 43 0x16f11e2dccd29c4e47523c54ca0946144679ea19ae88668624f52a58f0cd146ce85481b4793d4c508f0a928d9508f272c28548a30ca488448c519a2f44b2ee19e229331661a6144d10a32d46a83b48f14e5683f88f56c335370bd1f42a4259ce1221f4614629daae84199116a3349b98e07f3b4c903c94607b5b4a715246c5a90a1da60832c76963122354ae8630e65fce29932e26940e83f14e4dc3e8851663cc7918e344970bd18a204d8a6235c112bf8cb2e235cd28bd2ee6b49883f35e1146a81d1a6194ea88315761c619931667ac608c71e62aeb78cf16e63c9ba6a18647c5d49a94e5dc649a933a0fe282478671e6614d89a528e5188f8ca4cc6585495a1ce4282d4ed33429c4791f10630c1e8a219a28cb70ea9da34d690a33441ce5b4a958c0fe6d8961524d47d11b11e599372ba16e608c792e35c870334a91ea34c3549747c9b8d11ce4d4599af1e6c1847ca31523349897b31e35c2597f0fa62c678813dc0f6769731754d49993737e5ecc9981062674d78b39ce36c428890a22cc3e97f2620f46684798a304ae8970f529c6491f1a235c2b46d9aa3dcc19762b6314648a730a1cc318abafe4dc669831ea19c998b50db2a44b8f74ec36c1e4b39da18c329d90a21da538b8ad2282368b30549b6418bb19636232d390f56442ec6986d196bc866b2a4cc5d4e70c54c434c5d0e725c3e87aa6a26a9d8ad8d326ac58a0b0a12e4d46696930a58469aba146bb8d11692c6334b70b727625c668c51a2bf89d9ee35c60afa2ba1a635498a822cc2a53b26a3256b)))))
(br 83
(br 88
(k 7 21 0x4d54d1661266489a97a1a636c9713363c36c708fa18aa388db0629a578988af5a44d48313118a26e7bac60ad5ec6d9a5166738708e7272266c596a1961a27a90e19615abd9820793d4194e13343d4738f718e63c69aee1ea9d941)
(br 72
(k 7 38 0x1351946588f0f2769a529a3445b9991e21743087d2d2504418e71766743b4871664cc9b8731ee19e3dc6588b2b43d451a360e73b47f18909e39c9a9851062eca0a7613b1a24c49a8c736d5d0db1894ec510db1eaa38738cb5dc47c930ed18a578b6ab219e608b5)
(br 73
(k 5 19 0x3b49a82f0661eccb9af2c655ca3867a762bcbb9831a61dc33caba3615c418c7)
(br 160
(k 6 26 0x2d46490e12e638f116d28cd498537e1cc7382a4a362c2a58716f5dc36d3115e4dc7a851a761c2ce8bb0c26543c4b70b51b65dc9b99934c7b933)
(br 86
(k 7 38 0x39d312664e430ce126e51c32946304384c504628e5785f57b306214369891e2614c987099654d5d0872362e8788c232233de707e10c1e8224a36343d462ad223621c8f0e71c2c3851906196cb96f03a58c32c739162dc4b8bb2763dc22cd318e2ea19233cf533451cd1)
(br 196
(k 8 41 0x6696a3843f9913822bc998c30f1314385bf0b5584338659e61a69c898b9671cc393707b5ecc58629b639c21d350b519a4d45b9390b216a738750e7644578db28c2dc698b5614314c6a3e16a418598c31e67b8c88cd1b6bf846c8760c1da5a8cd3041e2b191b16a63836cb187f2a4c89872c251c35937182634458e723e2d42d4f725c19e76859a9a4d4659331ce2bcbf8c318e25cc18db2c2c088f8c30cb16e43aee19a205690b52ec554610cd4ecce95d)
(br 187
(k 7 22 0x2fe9d99a1fd572661b48f86887b23ea98c10f734cc389ab2615e0e29d88fb1ebd87a98a0de2bc8fab218647c571331ce4191b0872a655c609a323e1dc6591b5bc0b6bf86d2661fc2e953182314989a33a65cc8f8d31cea38999472f61ea9a93b5f447cbf96f23632d6318b11b1fcbfb2e1315bc998d108930cc7)
(br 203
(k 8 26 0x16f09aade6d90e0cf1863c54746c39c5f49a99e9d81d8a991639d630f72ea6082ccf534c2d49999b1da344cb0792ea61477c8716a194999c126e58c798d130e34c7ba722dec58658db1551851c2d8aa639c5bd351ee19a69836d5575c2daa9b521b6dd9bf18b26a3397f26e5ece593b63c7377c870cf334338751ee694b48b6ade0bec798130e0db77cc7ac6704c5866a664dc2d53b30a4c5950cb236638c591b1a322cb98c91964b854d6333c8b0db32ce199322e4e47b98516e1cc19e9aade10e9b9872f672ceb89cb1619a63d3b266325af0679b635a4391b276418678db1160db39d3b0b746c6299530ace983)
(br 199
(k 8 43 0x2deb986b3d65f45e8811e647cf98b316ab185a8b32724c4872e21a6b486db2a1a619acab52262ae821c668d358de7153262eb85aaf217a7b83db461a65d99d31a6149b82a5473241c2439460ed66cc10cf39c71ceda6a0db17d7f26611f58c9705353954c9a8f3166614ce8cd1825f4ff9c32de344f29bb3665a439d37266c5854c4d45f1965b58b2dedf8b7873b2a3d50197f19e75cd198b326304c391f37ed283dd6372c5cc2153717a26a438c910225cdf8cb1a63d439ccf2bc1ce334b193518ad6b0617a08133c6910e3053b)
(br 157
(k 5 20 0x368db2a4408611a21fc2146d883334384bd0e2324d195d0e761c33cb70b315e5d8871822d4c18f7)
(br 93
(k 5 18 0x1a69b9331ce3245498316322c34cdb12e20436d393ae0cd34c7b9692bc8d8b9bb647cdf8a3)
(br 200
(k 8 35 0x33d3154c51d7555c314c30c22dc1da3c94672c4e58d33216e7089cb461a6d287ab0227263862a6a2a6c59370cd3dc08b2a4ed1ea31cbd08d8f234cc90648f75b4709a505eaa64590619b1ed8317526a62cccbb623e36c8d8c725c3ccaf1351a29985fc2e9a3376184ea9db4d4708cf39c262bab0e19a4d43c4ed17a20c34cc71a26bcc9827ade3dc5bd3707f26e57861b4626eed98116f10ac58bfac21ea998a9b0e60c3c47693739c648f35ec1da1475eccca724cc9b8f334e68ce095276cc58e75f45f4de93916d7545c5753b6744d29c93ce69cc38c719674cbc9a32621529a9370f162c5f58312e12ebf87695e6045ecf71924cc73b2a2fa4d4b79333066942a55561417a665472663c4d198b26e5c4ec97f0891c2ba86b30a2ea17ab898a1ee4b85e98e3cc648e730eb485e8669124ccca8af1a2695a9)
(br 71
(k 7 34 0x26220c8d8a3ade2cccc8730c33c42a46b34a3cc5bc7b076a622189cb1a6a43c43d8bd1a6be82db3a39c36d350a2236608549021af58c8f8b1b1a458619a761458c7f0c326ad189707f0f63845196a3dc39c5855362c39ccda6e2aa1027a9371845bc20451a8e57839cdb0d31b65490e1e639d33)
(k 9 47 0xbd4d42196f0fe23ec69e732a3c4599b726258c8705e9b66483c4bd1845d57139631a34c739865742f5c70d36fc34dc10d33444d4c10c30f62dc2e8c13ba64cc68851a210aae8cb0d32625a99a1393d49a9ee0f551d5914723e64c709460518f1224c30db39cb88c9352344ae8c1166664385635fc0f2768e636229a634b8ac6755a505a8598c9334bf8732e21bd471ce3047bad22621c45e8d10e63045a9a90da1747997933239c5753926a3dced9595f434c5b8070c279cb79d70aa3dcc99cb16630c3495d1125641e4a30f35c4658c10e616a5e98d1ceb0839661aae214d88bcaea4d4398b71ee5f5a326e17f54c9a8c92de5a4d283fa6ec581bd4726e26aab8d31cec185bc8f8532f21c49c88f946124429b646c8305f0de21cc98630e676ca388319239d330db14731a4c56d26a654429931063cc5a8731162ccd18d11a63049b93325c18262c678f366c3cccb2366fc8f95e0b71c25e898a6a186aa8669923ccca8d30e662c6093767436c8f8768b758c9995d61419e9c9471a628e3a96f16a2dc5e87aab228eb88a3b761a2709a32ba28eb48a3b4a0f65798526a4dc3b4c90ab95261842b3a1869998a2c646c5bd5361c1eccd99534a0ec5c4548e10da448a33926a44c4aba6a10ac387a9021c2c098d0baaa65a86790619e36cbd1872c6c286783faaaeb86991f16a764409a219a7b844a6e64c30c9b86199e3dcaf13719eed89cac2336c18578ed39c798618af10646cc90b79863cc738c94cc046668af26e4d4334d31863dcc69932de60cac91f3521c4c0881192ae9a308919a2aa5198726634cfb9c322e64cd48c9187584b496f26e3cc8fb161b630c738c90c94d49c9db1e634cc199518a47d9d1bf23ebe820c6b3057b0a91464ccdd8f315e4dcbe8490c2614d19830a2674ac8732d25743f8810c32f45a85d1a6304c38cf23625cc7))))))))))))))
(br 73
(br 193
(k 6 31 0x1670be5755b2bcd79a9326604d699510e624609cf2ee4e4518ed236236568768d523e5647bb1610e6253516b2cc2bd8d15b4dcd5831a6615267cbb13955c3b45d98b39c9d997)
(br 90
(k 8 37 0x1c233ca32d22bc9c9773466bc229930ee1ea43833ced1853840785d0ee6bcc98d359c4b847b021c23e8570f52ccc68a08a98f74d4799332ee3148f86f0ba3c42b9695ac2cc59d5b2ec2a4708439ce4dc384c50f334d630f71ea9d8768b323e3d48307a91e54cbd13b51c4ec7a94146c45c708439a639c5d9cd2660be7bac21022a42b4d32762bcb09120e12b47b92226a146a096e1e654cd10ed1ee6083e9770f251c55d353541f43d4519da4d46a8d11cc34c554f731c384b1)
(br 88
(k 7 32 0x13335c7aa824e4609310de63c4486b0ba214188e73325dc6999128e0af5348b1022a45185d4ad9eb0f23dd334d456cb88d119234cc50d123ea98a687394d63d5711f2cc23d970af28ec991b08f23e1e47386d18e5acab86b12223e228d331a2049a91b1824e455cc52faac93b)
(br 86
(k 8 36 0xcf14633a6453556c9d88313b3dc28d690ed1dc63d7d1e23d4244d515d47cd686a8ba1525d864ac623e2a6678e626e55cd34eca696b0861541a9971e647c3854135a1bc3488f3725f4488890ba354788a908a4e4b18d362c3548b17515b0cf324a32d63d45e91f1a6114d688332671c9d88b1aa1d4999372c610c3b8c626a1fc970a346ca38d10d119e628768e726a116ab9472364ec3d8972cc384c39c53562ccb593910e4d4a991b26e6449996e1753b4c1)
(br 196
(k 6 41 0x49314768e10b25541a88332668cb49c733a1dcef93735a6045b97707f47c9888b0ed574308769760f4d798d2d6584a396308a1eca08d30f52ea598e71ee15e6a93b)
(k 9 50 0x5d446d6d32e0f29c9ab1176948f9470e155c9b8598aa1eeb19c13026344487b9061665d97114120435c87159114608b58d6b1e9a84895d1daca82cd1f15c4cc8f899a760e6a385b0760d42a8572c631c8d93126a4dcabaee1665046a8ee0bb314768bd10a282438a33026349b9472c615c1a8830d21dc2d8fe19ea998a5b4aa84132245cdb91f2721da428bd2821442b88118217ccb8352622ecd79ab0e6534438f715916e6898d2e2654c09370c54d41fd530ce55c3b96322c564e714723e5acc7862aae4ecbb9872664dda307926a272ae85e8ed0a61cc9d9373221a40d26790a15c478d128e47ca313720c205c107921c2f48915d26a5d4a38354c51da4d48b98f2bc8b0af46c354768bd2666386885197ab88770c515e60963302ad840823d5321418a3c8693542b83b26e4e4378519a250470864906154c098d1ce2243542bd350d72363f8e10d250459ced244d1877194344314c11ee634304bd11246ca38791742724289ca9a18aae8ed3a60f646d311315c43b595346166b584894d1a41eeb3b5e10a1e4870ed15ec986a8629da5d876ac64ec3b55508363435c67a6a16e7389a8ee0f22e9c16143144591b26e2142f4d10c51e218a9a8d650456cbb0bd23c3dd8f0c51a44d4e70d53b4448c110e1e85e8811c24d49c98d18e2cec78ac92233cd596b3022dc738b487b1223848934c1a6ad87a8ab9dab38b5b260bed29330871fc17c7b0c522c3a88108fa9a3b4b30ed5dc3b4830f526a398618cf2ee57870a361ea35d4706b97a5b8aaa762cea08c11ce54835861959314698ed0ce2cc22c7b07961c3e9c10d22042a857262604548350e60ecd18f31066345d9ab26e4ecb185b0fe3164ecb714723ec986bae217460843a6a54c3b4a30d165c63cc711f55c3b91b25c1ae34c788a918e3444197a1521e4c505198aaa83b481574ac87698239d7d))))))
(br 93
(br 90
(k 6 28 0x548a32a4b086559cb49da20cbf8b72f63444298707a31c4b8a08fa3547b9372761ae6682da76a825683e9751ae738409121a2588aa97530e9a983)
(br 66
(k 8 21 0x25cd51da2a41626595d19e5c5350d11dac98688ed1744d53b1370911a26aaaa36c2bc1ec973143dc549632b2b585b8792fe4c4518e715a2c4d78a94cc166a68a32f6344aa9372ba5641e4ad13b4d49995b18a4786a8ed18a2aa5498214d3b49d9412d225c6d9020f228c6999a1da354738db0db23c7b9af1a633c408cd2ba47c8b2c44b8679524d4998478fe4e4c187b0b1196b784387e0743085b8e2152a085489711423c999161da6097710239c57)
(br 69
(k 7 24 0x7d0ed091534d507d21c9b8ada6a1949d95518265436cc50912762dc244af2fa1448f85798a10e65ab226a2a46736c6984f1a24ec148f31e2144b59a526a4dcac88717c344548659aa4d4628c618a2c46d8589aa1353c5595fc1a2354aa922ae8e70b11ea39c3387d0ca3049b8c52ba21c3549da6a5689a8db15934c30cc525c4dc7689a95a4085887a95a6682b4911524ecb59732ba25cf7)
(br 84
(k 6 27 0x9990e63c1e53926234c489912c260c9d91f3122dc2b8c71922cc9b8d132a26a7b9713260f53b5551821e262941)
(k 9 41 0xb75a46bb0e0fa9c98f07d2ccbe98d31264ccc85eaba1aa58cad1315ec3559509739c534ed0ad1a66185b8f331c6885ba6e3346fc9cab216e998c90668fe56c9b9460ae5647698a0b71ee5685b9222c4a0a761622eaac96d5c41464888fad26dcc883523671cbd93b26e1147685eb1e19262959266b08ac98229a2b44b9753466947383e9ae2c43f8bda6e1225ec591395f44ed8113b6345b8c916664c989711966dc2b4f74d453457416c972f63155b2c64c43553b1353dc4edb12d22bac98cd1925c4339375fc2fa4dd351ae11e6693b204534ae8c526a4dc768cd0ce6bc9d8e72eac18b395b16d2c42457b2e2604c99ad1a6146315591595845fdaf0ed2046ecf71ff634988cd19215cd897d2c631cbaaee0cb0ed2bc1e4a32b2488cd1e65f4ba9711ce2cc649411a631c40aaa17b14158cad97a664ac8d10bd4e42d8c715a1e43355d0e22b2b889b9ce1ea999550d53043d4a3051ada25c5683f19621ccaa6a1ea2bc589352e2304aa91b1a23346d933146c78519351669d84ecb71754d4698af5dc1949a902122c184bac24483c86b94626e4e4b12d230c689713626dcaa88103b32cc48ed18221cb08db23631c355670cf3345351f0c56cc3c4bf8cf58c5545553364c35c8f8af2366a456857262bb83256726e61cd991f182c68999556bc2c6b6a8226a31a58b1e2627bae60f23d423cd310e4c49b8cd2663b4cc97110211e9a8574a091e1ee9a96e15d35573133133162cf963102658a08b160c61c4095b18c4ccd115d64c23c33cf5196ac8ac8ac922c889b967266bf85985991eb097708f166aa8489553142c4769821352b4e70d136c64ade0b70fea68b39223b4ac8f7047ab69a86ab2a2ba668d107aace9d8a0b225dc26a57aaa1592456107991e554c507918a4c4ae859aaabf8789823256b)))))
(br 81
(br 160
(k 7 44 0x1a71666147a9e10ea71cb09713661dc99865b1e154398f30f622c3d4db0a225c79c7a91e0ea2e8c30b339c56ca3b4a10a2b854b321eac4854a7615a4498d0659331c247c2aada2a43d8e72b64ec2485d2d406e548e761c3d423caf64c3cd831912447b85932a2dc2dcb126e31c2dcd7)
(br 66
(k 9 38 0x887d1ce3b418d4d19a1842d93b2aa46c6d8890ea0ec5346691e2763349cb161da3355d0e7164b089987905e6dcab87b3966448d8f110651c988771cea986487b07b36c5f0b11b63cc9d99134a64c9c85b0f671caa85926639c408ca1a216666aee0ed33c5a8b1362334b49612aa1dabb88111216633d4d15e6589883e98b3b4316a9a6a5541c8aeb0a1ec4d54d276184449331ce0febb8ba26232c5dd6d2aa8f8574c51060f25888130a1c432d351a4266628cb60c05984b3146933c9d91b1c2574c38751b63345786696233e419772661665a8e71a25e827257ab655c55d5d1e2314034692d271c1d98335a34ebb8aea7664c66834ae20693b4caa8e1ce45855ce71ec3b85f0b487916a67aa60ed33c4d5911cc2d48923e344ad0af4dc2767a9ee33616254d8b0c939c4496919a36ca38b31bd4ec68866aaa6942cd773061961fd1f0f53dc3353765c1a43b4db1ce3447a87d0ee0bc39da511220c2d91f1e664c9d95516a2cc989371ee1ec9702915b4d4a3845b2a1445a865aa64dc32c5b0f61742c8610e615c1d88f3061dc7b93b2aa5842f8d123e25c6d90e0c93149d89a9663ccbb93726239cb719f0ad62c1d8811ce584998770b23dcd286790e3447a8b30cf32c1bc750e75dc9d88daaa2243147b3062728f9371352dc988832a459c33e658e76442b85d1a23d44491b23e1c4438db05999e4198312e5dcb08611ee18a5787b0ea3845b8628a24ecae95526e56491)
(br 90
(k 9 51 0xe128e13433c5b38e344b086187a99e438679671bc4cc54d5763c55cb3bce18a17833c66a8ebe8335557641c5691755e43b45109218621c4ccf51e4262678e62663858b15516433d93068902bd8bdb02054598599e63422ce7a8b31969c859b1a2623e8a99061663d58706f1e6bb8378f60d13843f95e1a20f630ce10ba1866488709e9d8aa93b2fa4e5850b69ea5b85b8b32f410e7692e2a658868a6e39c1dacf9391966acd39a132a5ecc28bb8baab625c6585b5b47458b1d12bcf39a517517abc855c4badaa98c799f21c55d810c575c55d8d07b4c455cbe9e633ec99ad2aa4ec9b8b74d41ce458bd2761ccd68af2aa134bb97b36a51cca96134a0d46896923625c6193716e60835d573dc10e3f84398639c588bda6a1ce2c82a8923dc4ecc10f24dc688b72241fc5786b91e3d4689530af32c7b8ee1e62c4598f727615c4b8e760c5a43b5470f75ec5ea3e18623c658f11061ec3688b1ee25c329971122cc3c4871e639c55cc798d2ee6b44488332622c7b8c51962cc988af4d43c51f2764dc39d831a2334ad)
(br 69
(k 7 35 0x1660d21174d47f3c43c8a90ee2bc7383c95a152ca8769e61ecaa8b7083344a389154d8f1e40bd571172aead87aa3e2facb8771661229d8b6bd26943c5e70912bc0feb695751c3c47b0b15a44ed890f12dc279990472f426254c792b2ae8ba8a9075244650ed0b40dc33ca91622a86595a1e2575710f11646898a15320c36d5518a2dccd0e74dc2b44d4ed19a2a662873aaa608418b71a239d6106097533451)
(br 101
(k 8 32 0xde33ce131e4387aace0fe3a8d71520a90aa679120ea2b86b96d6940a4349660ad654ce857166ae818637afec282047f5dc4d5590a93048f9550a205754cc50c50f218aae8c134e2243297732a5546d88715a23e4b933152488ae9335a447c9a90626a34a6291f2aa2a4cdb261b30cc448ee23ec18c70c31620be62861166644e79710b2578d11333342a4628e10874d431a7a8ad25c15a6293557447c78b061e2bb88f8f163c204590cd18d890b32ea2bcc28d72ba266b399131a31cd397719a47c8d9312e2554288c535a304689592d2be8768bd1b6344b48c12e2574e788323e32561)
(k 9 53 0xab953262534389c132e5dcb88691332cd351954ec788252b44489a8be2eac98324ed62cf189c88959c3858913b2722e864a8e1c2225690a21c2588328fa15c188f723e11b325551353d46d847cc935c36c9ab0623e2cc970b20fa68876b4a1352b4c726e07d3d59908f0f52c42c46b34a186a38348be0e4598478b626a1489a89e162d68150a24cc23ce106d124b987b0379b61f454cc591b2b658afe0b422e6795a28e64876ad215a9b97715e3ccc18591a262825cc5112ac82f2ba9c52fe6b4a9a6a7349d99d1ee25c3854718e224c28c55741ea33ca907d3446384798ab080d2368353144d4f51672b47b8b385a1a2248b68ad1a2d49990f56344cd610c551c4485690e18a3e867c6d8c68929a9621443dc3dd7f6942723698f2fe3a8568b12d2418b391b2cc314ada6e18a30c3c8ad4ec30c738f6071314a39552bc2c23d46895e51d7709c8989b633c289a91e27694d05a204b085d2ee39c4188910e734598d71a2ae83145895e31d83054d5d3151f0378da575592444d4628c1aba4cca38579065b85983299e384be8b11860cab396935a60c7b8349ea3442f9a523e51c6d85498a0b63d4568970f11ac3b4149ce344534e10e76943149da8e12e8f8baab2186578a99ee1e25991e0c9315611470c33847b8d15dc1a278862aba2a69a8db2445a47089ba9a5b82f8ad1e26397a0be8c54d4cf1b6344d28af2ee166589832363dcac8d716e4dcb48893041947a8b70d155417a479521925d43d93365423eaa86514428ebab022ee2cd9706566446c99b1a19e32435c8f54c2257f18208336d933062a64c5871335841927aa760ca9b88fb1e1ae3258b0d70835555d18a2b4cd))))))
(br 90
(br 86
(k 7 25 0x135384698cfaf6354638f119639cbf8af08b0cf3d46a8af10e19e7b8679c2b38c50cf33410e3c5532dc648768f516e5f4578f30c967c47d77166b589a93962c1da2a5671c22d669a820e722c704e15a41393b45b8e10b34d56d1ce4884389160c46c970f73046893b)
(k 9 47 0x5accf3d47084b09261c418619da1ae1fc970a99ea33e9b9472dc31468a7613134c5b85b92e5e86a8ed31c04b21cf516e3453909c85b8970fa5c4cb87334a4c4549626b98b1ee5543c48b4d42ae3d4638d523cc588b09747c76b022ce4e45885b0b13442c4c55ec46cb59330e2214bc98d1925ec9c8770cd33c739350cf4ec3a84b1aa1245e9661ae21c2f43e962334b58792f63b5690ed07954c54cb799a31c3b89caf613c4293b0cd33c258e71aa5a46296b26656d61314708bd3ae64c4b87330a3c4c59d13821c4d0876a821f4b896b0f52dc6ad3b1a76343b47b93b0f24485e8d34c43348514131c1da708c563c3dc769170e64c47886aacee78334e116e35cad98f1a646cb58c5276635890971c23b48b9d70e64ed3709761c51d812e65dc378e72722c425d3519212e3b4c696b1623dc459cf0de6049c9af2ee3c43f8710fa39c9d87726a438cf2bc25c5899619662cbd8a0ad64d46284b27656d8309716260818635cb708f384cd0356e464835c8f21c3b9791822146a95b2ee1146884b8ba32c788cf23e1c29c857ad61da9a87bb0a152c189ab020ba3b4599e932e32cea9812e261cc795337a5f4bb96b316304b08cf23e634b78591a6b487ba620b33b53b0af314344e7282ca8669751da1c4c79790ee6ec658732361bd3b4790a2614bb93717a4e432cb1092214bd8e70f74d40f644b0612e4d4c29892de0fcc09952c260d5b05e2b64ec4f18312c6a8c91825a457afe17a054aaa51cf69cf262769950ba614b0ace5fcd59a50ee39c4195b2a625c8d84b8fa1661525ea6a31c9b819625c579894d56d06a588bc98a1a13b4790d14ec91))
(br 96
(k 6 18 0xbf9ae5789a9522aa438c70ee13b36c9123e46c9c89a9da0d2628619961da1a6668f71a23558906695223e43ab61ee1da668f32b2bb8658b70f73355305f4d70c6738db05d3547b93b16d314b107ba6a2c4ad)
(br 87
(br 157
(k 6 23 0x30c9aaceaa9da3c8f716e604e697d3223241e55b356654668598cd6343b4489351ce5689aafe18a2cd830c55dc5549a8cd624a086890e19a548b1)
(br 187
(k 6 21 0x46d6d10e2246586a941554548a3ab24d43c4ac96d56c1ee48b2a266c69371355d44dc548871a26c4d49ad16e3dca39621ee2c5891922825756b0d35f4224bd97f4022dcc09377043b47314710e634cd)
(br 181
(k 7 25 0x1354ccc3866ade29a4d4b10cd654c18b39223dc1e659d4d1625b8b7bc647c4c56915562434c384cd64c2c58d1675845559901e4d51c2b39355745bc668789692c456afe1334d448ab22fa3d48f8d31ee60c3e96116e4d58109996663c6991f1e62b45e9893265a4be9a95ec59cc5083324324d1)
(br 67
(k 6 20 0x214cf0ed5a41e4910f122c2b5890a260c1965686908618c8d92e0f13b47709720c2a47d1335647387104b8c92b4d793111e9a8b10a919a23cd10ad11e22c6893764c3444d4912dc2ccf7)
(br 100
(k 5 17 0x7090a0c25698b0b12b28d8ac9661629b873b9e5842c8ed35630c4cca91026545e8f7)
(br 154
(k 5 20 0xf245c6aab65883f1a63cc564f11ee11e9b836b125c47395d1592cc35c5899e18a54870b2a4c4568ed)
(k 9 47 0x1a67aaf61844189731622c998aa9c270c1a58d2f2112c886f2e63b47980f8618c2549850ed214738428e73543b8510d517a628738972d2c187119e0e13445e9cb30a644c69933066647993706ba8e6285ec45a9a184eb999326644c68bd564549220913d476b0e0d35ec9b84ccc52447b83d952122c186730e5cc34c972e239d8f0bd0b6ab2628ed0b335c2458f23e5cc9887b96e61ccc9813167345ed370f7704f29ab10210666835d552243357131a6155d0c51521ea4b8ed30e3cc679830ce39d7d1371854cc7b97d2e23cc218731e247c5e8d70366386295919a3c44c4d332c1fc9b8b72361ee488a69c2116245910d50544cd8d0b3a9a328a38c61e6f68229121c2c5848afe6143d57d15d64c6598723e4c4679830f52a43dc972722ea574548e126218c5b8d105a1f4799910ee4cc388153061944b98a1ea428a69da1aa739710d52f4ad0d30d52b4354ed0ee224e59ab0a21f4d299918e46c9b98d2e21a4739875043f8c7534799e338264c7b933316554659dd2f2604c287723e4e4c683712e5642896134a6642c9d11ae5fc678354569ee489713220569a90273c48f3348913761cc18668c719646ca90d31aac78ed1ce4c4a0b2a1aa23c5542aa614d51e49128222429a244dc87d0d231c791e15049c8851ce644b88ed30625cbf88910638422c452b43b430ccd1ea23ca906b99a5e822c4295a5f454a6e0a93347689766451c669411e23d4c08a919e1aad581e4e10e24587d2f661c9b8892c25c4cc8bd1a2654d28e763d5b0830f656c20cb73be5fc2987122e47cbc93119e10625c8b0d363c2c9a51ae2a42a56138a2d25746530a6442a5551ce4e4658ed33246ca09830ee144b88c562433c4084197a12c429e909e144c197b3223dc458a6b0a5c4be98f18a3443cc9733264c46d3118639cc385e8cd0e2134e11416340f670a6e1c925c6d27234cb1)))))))
(br 66
(k 9 33 0x3b422cbf95a1e21ea4d4b31ce51c4192226a5b9331b62d6688688ae08b55c2b98a166648d511b0de47c7692e09126a59867916694b888d9124cc17d7f0ae3246a98b11f25cbdb1e33c699b68d8d318ab599d0f70a434c5733220c6884b26639c152678e13b647ceb85f22c22c3d4b590e36c6d08b95a21c588d61b62dc970971666a91e1a6324438b74dc16c59ca910e5fc4184b26e3542a4658ad22c99ab608f122a699110e324534cb1024e42f9991da28854c8f16e2c4688489ea18a1ea5892e12e4186d19221c738ba1162b415a4597a1963d49710e324449371da4cc650d304797aa68ed1b61e569022cd32b4688d526e6646485d11f25c3546d8ad5fc36d6918aca87b9332361e41ce25c8f2c42664b8b3244ca87b91f1ce648872b6ac8648568bd1aa3b4915dc4cc3d54d0db3b4b49930cab084b8d518a1ea2dca955425c3583295a36cbd86a91e4c44385d1da5dc610ad4ec15a658c557419e3846895a36c9d95d17a354cd)
(br 176
(k 8 28 0x31c33d591ee334c09af31e23c9b9872ae6349d82d322224ba9d12ee1bce78d52f4c18e72cc31cc90fe54c4e58f3d4768c918e3029b869b46614a69331330f622cca8d129a3257f0a39b634c7085d19156c910f560c1da385551925986db1a12e4186d8cd2725b8b693331ec586243fafe33d3b08731ebb834c8f87f3343c94d276448c794d32c33d411ce5485489d99a34d6b04eccf2de4cc3591e624a98aa9123b45fcdb1ce1da8f84b052674289692ba3246a95b0ba5657b)
(br 75
(k 9 43 0xe98a91aa62c4483d8e60db1c2548f71ac8d81fca95fc2f4478ba0912a49998b0b275c1f9392623843fb121ea2f8689161392ce1fceb9c12a4c506b97a3e8f30c786f0be9a91f31c1e46106198a0fa3847923e768698c70dab485893526662c46cf52b451c15d1b0f15fc8f87f2cc17454cc518e64c5b16d0e10e11ed1f0c536cc915b0639ae4780f1a24180de344709b63557f23e65876b2a1353d456a767a4ec84d3b4a694715746c1fc350f52443dd972e22ae9a8c4a76754419370c65046993300f9b6c788f18e1da2e81bd7f23ea983e94d236d28708f7654ce8f30a92243d4650961242796932639c6aaaa0628cea82b38ed2ae4ecad0c64dca9aba0db5fc36c8f0b33144e459b1a23e63a012f24ec47d5d11f1842f5932aa654be83f0be1f42d95326646c47ccb56413b344459a33dc51cd330230c4ed5d0c61cce195326e1e4649731e62a4709331ce4c49a8b309ba765686d99631c32d1f18a46cb70768f747c336ab9b60ea9a99f11f5641ec6d9622b66386db1a1da565951593cc8d93b1ce4cc9b99760c47c87)
(br 172
(k 7 36 0x75314f51225bcbc9332d246c8f99308151c35c998f52cc3287a9865dc4e5630f5166be866b8223eb887aa6e11e448a38cc9ea4dc9c96e19e9d862afe29a3684890e39c4d4d31772fe54ccb0f51ce54c679a218a3896218aae85f19255430995)
(br 100
(k 4 9 0x3348fa6ab3a82598d116e15a9d8ada6e2f42e933)
(br 193
(k 6 27 0x2c51f3347b9525042b4d50f551c2cd8b0d51b41bd9b0d51142451b0ce63c9b8ed1351ac6d83e8b31964384d4d5144196438965f4ae8c50ca39cad93b)
(br 174
(k 7 58 0x771162ccb7861ada6ec3281532a58c1e87d18a20c2e8cf0d2124d08732366a8630e11ee62ca686371c6386a96e70c0e87897a61cb597123e6145ed3b31233aa09c90e22443c4e71964c49c9772fa18e768872e62045f5350d5344ad0f1122bf8244f12fa5fc8f8652c6344c29c928239d8d2aa36cd28d7)
(br 170
(k 6 33 0x668cd22cd333e634229392d64d41e87718e1743343695331433c7d0e14ec9991b03698533ced0669c221c830d3112175990ed112bf87a88926630ccb13707f3d47097728e46c9d96e244a928239c6a85109213cb499d)
(br 157
(k 4 5 0x4d4f50b15a4a0859c668f2628d5)
(br 91
(k 7 29 0xb13d42d95206e4585e9ae0fe2b8c332661c43856ad2282c684482a6642b47d0d53442a5390a216f354b585690e1d4288b10ae3cc910cd28ebf8c709899a998c599128254c41a6e1a27088daee1aa3c8998b78619eac893933e9a8789352d24dcbb87d1e62ccce8510b15057113539c51cc5)
(br 67
(k 7 28 0x598b591e2ae9aad6488489161a6c28768ee2d2c987aaa6162258698a9a6a6587895a0ad6441ecf771c47c3b4a95dc535a50a90d723c5b0ca39c9b833cad56c30c568cb654186548d30cf35c5f0a215a2e87d2c60599ea16647952668618cf36c384d1)
(br 190
(k 8 47 0x6788db82408bd0f52a45d5c50f51eee38248ee1a6e69a907368c504f30ad18c30c750ad1f433c5731a20c148590e24cc3d45e8c32cc8f06d282b887a8ed12c3d476ad207919e2f4f56740a93d4399970e24c4a0867ae2479620ad2ea3d5472826245b4569a61742c9a36445b44787aa82b58768d34dc534c71ce1370b119e478c71e277cc79d355d3505b56323ca6b4a06d1525b47093323c6293562c2c64593518ec28568568b123d5b055d3523c76b321ea0f53c46d8bd0f55045045d30261c148e12720f46391e634998e73166149ab5a19e39c9a8cbb164dc998772b663c8d8db0bab98534589ea6883cccf16739cb484931236ccc85d0c66b414afe18e1ce548d335c314788d319a4ccd696932cbb851)
(br 202
(k 6 31 0x22d5730cf51e2568ed1ae054998768ad20c3b5a90a964c3c5e109b9eebc86893713c20d7333219ab5878b3a1a2335710811a2b48a6b4a0f53346885219e8f8668b20c624856b1a19ebf8669aa5dc3346a966504288e7)
(br 187
(k 5 14 0x2cc7f106488a998e63cb19c13263442885d316194b48d5)
(br 98
(k 8 42 0x26a1fc38e2b56d1532f43a8b11aa6c4e9878a6a162ce8548621e27989cb160a43182a4ed56c3d5850db6243b47123c1fc78afe0fe1ccc5b8626ab5876a6619a33ccb0ab8b133c3991b2d654cd8ae635c679620669a9d936271459c732620741685b16d5fccc8710ea1f434dcd3a61628d87aab6116318490be1628f89cb161ae278b3b0e75c0a8768ca5cc36d890ae4889895b36206ce98f319a19a58ad20fe2c8a993531c152a39c13ea664659872663b43a81ccad5a45e97126a5982f4b108f3342f8c72d67bce4b4a0b15a5370ed144688e1)
(k 9 41 0x6a9225e4ad1ae07b2622ea2b49c9472f4d31da1f42986690612cad8769e61dc354c70789aac489a9c21c43a8d70f11aa3d4bd99132e5c4248470521ea568e69c21069a8750f64e4b102919a2b8d123c34ce726606a94159c8f98b2b4c8997262614eb8390e212cad8d1272244b893531a39c998ed1ae61854d8b0c319a3c48f06a95ab1866ae265ca385313556c8b8690cd18c2b45d0ae3b48d87f1e62da6786a86e162194db0fa20c7389c9a24cc8b1351ae3b499899986b983848f18e20c7695308f345370bd8cd0789220cf5b4cd2a4389a331a14cad9852d635c988b10f73169a93723cb993363c33c568cd2661ec1a63f92230c258d123e3b42a49a98e65a724d4ad87b0be8048b87b8c2272d58591c23449893319611f2b48b1330ad4d56f05f63c354cd0d166434456b9a14159dad0504ad35a47a6e19e4d4e711b26a2c5850cd1ab4d5750459eab880c69a9eac984d4ad5cc2443709c9eaf685e9391c220cda8632826e4588e71a2a38688ae1226d833c8f31e6b8ed6743447a8998cf2a43d59d07517ca08711ce1dc18e479733544d5970f5664335890658a9245c314d6343457b1415c439c5b1da64da516d18e30c6693308b0a09161fcad3d4b593126e1475d4345dd3aa70ca99910fa31ced91f30e65cc098b2627047996b26663cc2af62f6c987ab8e1ead285706231e23c810b26643c57108f39c1c4db0ad56c768478f519a6bad21ce2da2a48d8290f22b47f0f13457f0c307a9066b89a8c732c329370d651cbd8e72ea1c46886d1443541165e8cd0cd354588b1b5e32c8b98534ccc8591a23ccbf9730fa4cc6b87a95216d1eeb18d734a794e59b13b662cc39972d632cee9e930a5fccc9331a23cd910a91aa41851141634152baae21aa6386389617a9c8c308f384388459ce0751aaab8ad4d435466a6e3b4b3))))))))))))))))))))))))))))))))))))))
(vacT 132))
(pb 4
(pb 5
(vacF 133)
(up (br 82
(br 104
(br 159
(k 0 0 0x0)
(br 88
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 94
(k 1 0 0xf7)
(br 96
(k 4 6 0xada2e5f9531861146395f)
(br 83
(k 1 0 0x155)
(br 169
(k 4 10 0x51c9c8a331e33c4e97918e32448937)
(br 58
(k 1 0 0x155)
(br 120
(k 3 2 0x9cace7a8f7)
(br 193
(k 2 2 0x5c4408f7)
(br 98
(k 5 18 0x5b91a2fcaf99331e324458cf3aa1f4b893908a25c618fb55423c69)
(br 38
(k 1 0 0x15b)
(br 100
(k 4 9 0x2fc7a8679e632cad83d34a51c70883)
(k 9 61 0x45ccf18612c3286ab321bc55d5f0fb1caed8c48c66ac33cab1337843edb33fa1869b8b34e4ef9e306274cf38fb32e4dced8653ba2d4d89172666cc31b1622c3947b96e0cbb1255d55186bb86a85d46c3dcf31a3734625d534e35e1ca2bb2a1e60e845d6726e4187a902154c384ed6507d31246ccfabe2042a9360d54e4cb03eaaa624e49d5186154c58af93a654418ab1165dc9704697e6c41f49b15655cac8fb0f42ae46cf51ca3cd9b17f26e106b3ac616a3ccc499516e395c1072a6626c9b8edad632cb19b912e70422b4a1ee3d5690f706f28ce11650bf4cd6f16526e438ac879a72385850fb1694cc6196535633c8d9c130a2ac70ae641a3944b9892363ccf09b132a32db503e9ca1ac4483d2b23cc7092a764e297916704e8b989dafe18c499221f4ed91712e32c5984699e144d99f535430c6797b46c2fc6f27220c32cf3083704274518c30c63cd570c31eecd8488fb186bb8b906193322e8a5079f52e62e4d51564e45b8831e66e43e8cb2eed7868d3b734704618799ee45d850f72b2e285f9675bc28cacad21555515951c22e5f8fb21c0747b8f334a30c8b98736a1e6b38e50f34e465861a665cce6b2217e56c9515513a30cb3947654f284782babe30ca38931166147b8fb26c5bc4e88d3842dc598e10aa274618679e6ea9796742442dd5716733ce883e812186cd8451560fa8b879b4a2ce8d819372704bc9d930a69cea8554e55642a8cb38a3485649995f674658a35c4394a909d31c57c9d9333362fc339472b61144a89d0ca30c6599a12235430cf716a18c5596b10e6dc418cb22e3845c91b28e26e384c714661467b2619d2665956728e31c4d8668d261c2cd7b0d55bcb891b3925dcca8952f27349b93b1726158f0cb0912fc9b9931026c4449dd36a1b4618391522dc419d52ca66c7d86a8fa5e476c970d21aa4a87a91661ca396910e63c638cf2365c4af))))))))))))))
(br 77
(k 9 69 0x961bce6aaa654cd9650e61542d8511761c42e8650c313e4a9690d218c98989071304799810854d4a08aab0a5f47a8570669412fccb09b9da3057117d2be62c558852d246c2f94102e18d730ed2fa4b8adb0e28230c7b1311413342fd8b2fed384f91619ac98771f63c4334b705b87f22e6ecc599b0a271432963372774de84526a2ecea9850ba624348851f62d436897172aa8f51e64e8b98e4abe334ba9ee13957ccd9572365949883d0aa184328452d208f2fced1692ece48728ed5d43ed930fb22cd38f51e626a6587738a624b88970da604beb1a1da5484ec658b730d790658b713a728cd2ca3ec7a90219627c218931523cc9b93b0d61bc368572f23dc870ab8ed334608f154c214368cb264354554f71f41ec395990a21844a89702258ce69932ea0f67d88113761c234bb3ba1f43357d0d5264334cb2e2236a98872f21946096934e55c79ab218232cb485a8ba264bd18b19a3cc7d8f760c3943949a9963a819a8baaa4dc7bb1e0669aa3b4c351c0c46696516a05cba99738a51c334950b27547a9630aa6143591709f3cc9881b12615cc09710c269cc398b3122a4bc9832d222c3498f1761dc7b88110e1d43e8b91475f45e8992cc32c254304ed354c50c11ee334ad02d9da3dc9b9352b21f44c95331e1ec3a9931521c4bc88715a594798b31022f4a306687d394504bf10a54c2e8ab0de1b4788f728e4d4ac89d3122347990617e64830a3caaa1cc3b8711326248d88110e69cc18b916a5c43e89c81d3045d4971527049882c946174648fb302564598b71765e4569352ca2f4a398e19a1c4429421f63cc4dcc3262588668bf29c3dd3f)
(br 159
(k 4 5 0x17e59cb58ac99e13a6291b)
(br 102
(k 9 56 0xbf33a134709aa32c5a9c537222c5c4cf0c324c3b51b0bf4ec194310aa755550c61145056526261c428871063cc578a0b262f417e30e254793549f0e51332fcb893a31627cb89ed1a43cc554cb5a41965f8f31761ecd78c7ae6214c89932e26f42fd8d15e31cea84d1061942a93116ae38728ba16a106b9b8219727d5315911217e65893236774c189f11a33cb496557c0ba658b35f4594750bf07297eaa9531061144a8b711615c3d96523c2e22548917e51832c5988312a54cda8932b646c618cf03526e98aea54854865262152729370fe2cc638853065585f8349863682fc6585d2a44a8c334a674a98d562456cf104a8ed5545f9420ed17e30c9baaa538328bb9aa2f4b198728228c4e88332667caf96f31e4c4548f351c0daaa9c70d257c4f89bb16114c789d126694418a30f63cc659470ea2a4c10f32d62ccf70aa89f0fe30cfe8b995e694e091b19e4eced1523c4a398a1e63844f9922c42dc558af17a408ad)
(br 96
(k 6 32 0xc5275752e2704348aa9522b64f854bc263c5559309f4c4c09791862449b8519161d4ed1e21965089aaca1ec6495317a2ea4d4a728e19e568ac87b2543ccb70f760c588fb)
(br 78
(br 88
(k 1 0 0x139)
(br 83
(k 3 3 0x123845f8c5)
(br 100
(k 3 2 0x708f7384b563555)
(br 163
(k 3 3 0x1663dc518b9)
(br 193
(k 4 12 0x629c231cad887172194cb8851123ecb8931)
(br 92
(k 5 13 0x28231caf8651863ecc093517a54c4288916607f2fcb7)
(br 192
(k 3 3 0x1ab564bc8c7)
(br 50
(k 3 4 0xc88bf3b461959)
(br 94
(k 1 0 0x135)
(k 9 57 0xb78f299835b221b4ad9770962369898b18d79413cafbe22bc32ced0793dc1863fac6aa8bfb9a2641fc5d0b73d430c30d1b24c32c631410a4bf0ae11b504971394dc2d81487722e2647b8ed236478cc8fb26e5049a9761ea3d85534e3c417e355912cc3dce119f1413dc319e51da1226586590216e8b81f8861eeb983dc4caaa34836bba13232dcd07146c9897d12e63c498570b61ec5a8f11c22ecab3aa1967981224689339a2ecd999523656c3697e18c658b53aa3cc3f85531e23c349310f65187b9161ea3a84dcf51ca205930e50e53d445c9f07968c395f109922e2344f9f9654196b38861742991b0aa31a4b85fac60a43987a9662cee985b0ae3cc27c2b89765c7087ab361463d85b8973ae58ce999b346704fc9b339646cbd83f32eb99a70bf5dcc987509bb3eaf89d85aafa28dcd0b39ca9887097724c7898f116ab89c93326a1a47aaf209111e17c8b933332074a08992fc154cb11419617e3c9cab88478279ee56c2fc9f0c34dc168b3b66186cd8990f6704148f507a4c4f28b52821aa3c83c9da69cc79d513528c7997104515632cb882a1ca5d8570b62ce28cb317f1eee6865b261543dc8b1e22045791b1c244846cbf0bf32ca913b1ee174ad8532ae7b4f2869059644548e13262ccee8b71f60a48d87aafae289c82fe32c5d9224e43689326e2ce3c9aa38423c3c9661d4b188b0ab64ce087b946154ee8811323cc8b89709c9225a9e5554ea8ceaae186b88bfb9a714be86aa365e478ab20613b4708791f665c7993131e1645189f21c384599bb0c6794cd98b35615e1293b126694e69c526e23cad8f113e6bc7b8450de1fc1797b2c64c4b897932e2a4368fa0da0f27697d26a13332cbf12610e2fc972f24c42a8a939a5c47d8c30d528cc70bc9ca384830d51e20e15645f9910c89aaab91b1163eceaaaa30c555392fa6283cc72aaa3dc7089711e2a4e291b1e23ec9897121425cac88726e56d53))))))))))
(br 95
(br 80
(k 2 1 0xcc9c1)
(br 83
(k 1 0 0xcb)
(br 76
(k 6 49 0x6643286389e0f42984332a65cd196f3c20d4c584b2ee55c659cd17233c5a9a7282604c188926a3dc4888312e28cf48bd2621745b9712ca21c428812b2114648b323630c7d8a9)
(br 100
(k 3 4 0xea91a998ad12e2bcf7)
(br 123
(k 6 49 0x6b26a1b4bd95f3be624f097f35e094f2851086174559372cac687916b5bc1229aac66e44ddcd0c28140e8aa97f214245691555cce09bd30a6542298138a5d4268b10c67acea8b530669c4a8b93ba19967541)
(k 9 55 0x30c4f0fe05e4b8f52ee6f4c8867086704f399515f17cf08733b41ac9339a15ae28c69394ec4885d2367a4d39351523586d27671caf98b2ee10ce09910ce5bc9986f36e46cce8910c624cad861a6a134d393111b614e685d26ebe8be845daf00e6ace29973c25cc399cd2d62a49d9da46c7a9b731617c2e9a70c6bf8549412ac3b456876a82224af01757d4e49a898aea195790549393b41b8d392e2448515b1da152a097a1522bc4287697a244e689326e6446ab3219633c388830de1443d4790b22acbb8ccaf22ae5485d2362449a9460bd32c6a84997d4ec5d59117d5e49a98d122624989cd236d28658b505925c4799d05f28c57cd51264ec9884790a2449f1990cf155354651524dc489412ec06a2ec48859354950810f5354358c4a6e1e4478adb4a33eca87693e0a42442d0f51cc3b435035254244670c61cac886a8be0b530d970e52ac57d7718b322b183d4d55cc4d4a31521aa428768ca11e228aaade20c5c9311412b4d391a2825dc1c53312245c448af1522348706aaaa7d81da4fab64c5810d5186694bc989102754c093108a186be88317d2ce65865972072438a0ae6332b18659561cac886a97628cf28855942ea55cbc96335e6acee83d32a714bf9cd3865dc2f95f38262cd39813322f4de98d3b4368a08fe24cbd96534a4dc5593b1762bc5491b5c42442c83503a32cc69730de24c2196f19e234be85d4125ecd18bb0e23ec8b8812e221c2554106d58c8d8832cab486189a92235459c89152598674d526e1b48d8b52726f43c8951760b2beab22ea2ce6a8873025c4bc98e19e1666a8bd30a5e4ba97126214c418870ee27c30c7112e2ce6589a95a2ca318a32d2224b706a9af2ae2a4479da244c50d50b88d62a4c3272272419621aa56583))))))
(br 79
(k 7 30 0x17630c2f85910a1a44898b2e25f4628f70ca1743d4be84795a678729961ca5e8729021ca5c8729521eaa385e8ea28433c554c89967687687295917a6594721c2ae518ad2dc244204cb1552e430ccf31c1e27d8e51e62b43e8f518e1ca5892a0c73c43dd553243547995b18ec18a7)
(br 100
(k 5 22 0x26a4a8c75544b8aa95629c5a8a328e62c3d55b2a61d45097910621c548cb0af3843c4bd1675c44d531)
(br 94
(k 6 33 0x5d4cb0b92ea9899d2663b4cb2765a4e09cd21c2e49314168c3d8fb0fe384e393714231c4dc988a14d44dcab07099653851b4a2bc6197f10a1caac87aa8e254c18f7)
(br 83
(k 6 49 0x196ba97d0ea1dcbb8671c23c4bd86f0c72ecc69c5312664d29d534623c3089110a1412625c4ab82f2c6244cb21c3689310630a7988d2fe2645c84aa761e63f8b3266174e694726e2dc4c5352ca2acac8b118660c7d8f7)
(br 101
(k 9 49 0x30aa09772622ee2aa4195f33cc98b90aa6cc4c86501a3cc3b87b1e433c9718d3265bc5d8cf2bc3b5950569ea5b8e0af2b38afb8a131505cd05a85a90e67b2e0d61f5a508760431c3b5671fb18e15caf0ea69c3396f2a62dc2e85130267430b122c62e661444aaa5c5c70e08ad5058b0f510e57d6903b539132aabd20e55cc31caf95b2ae58c8dace282f484bb22694c285d16e604b499539a65c1b9537543b463857066154dd8370ad2bc2f029897395990e12cc31c569aa3ec4c5350af2822ae9887d0d54d42e9770b20ad59c579bf64c5c8c71f61d4998990ee51831c51ace0a43b86b3820bcc589735669cd295b0ca1c25784093210c339cd062174599991e63549a96307b0f4728b71f657c8f1711ca2dc7d9351a44d4614ce9413b45c90a0a090e5dcc4aaa384518350ba2cc5b8fb39a21479935244554ab96332e16c5c97108a6bcb49311e65bc2a8b738a23d7f0cf10e3540acaf0862143d81d16e3ec5991b2c65fc348992be244ab0791991c2ba942262062518ad30c30ca99390ed28c9a98a2fa1ca9aab217d59cad93111e5c4c58852f228d650f52c4384a9)
(k 9 47 0x504be83957d33c0da518e53062a48b91a1aac08aaad21ee5c83d4cf2625a4b518e0c7254ed09a9f64b8604fb1e62e87086299e1c25988d16a19e409330fb26459d310cf174194a91723945b91e2ea3b45d8fb0f72bc549352241664d5551ea0a359c5cd5733c729831da6158d15b37a2247b96738a2e4c28bb16a504799622aa1aac698732663c5cd6b3ba734f289712623c9d97934a71cc182e55b614ab9812d262c8b8f519e2d458abe26a15f2c48d9cab882fe5f4c993734a804ca9473225c4b796b1e6204deb3a2666a9695543dc58895635590629f63cc598be98e26ec0872af260c409bd30a3b4568b91e265cb891719e1d4ab0ed09cab6679061ee05c8955548f1064c49aab615a5baa66a88f1864c41a87b9316dc23ddd0aa0f4328be8f562c1126a92a262c39c539a5d4194354f528c4e5810f1794505690a32d411267baa26ab885a93217465c931552ac234bb0b11e256d9f0d564c3a8729521f64b82c667966c78adabe16641833c8d3141ea72af219e798adb0626ac295318e1ee5caca11b2b61eab38e12cc8b9692b21dccd9331e664c4b8950ba16caf87b1765dccf983116504559531721d4769371f61947b90e1ca3543b937306694cc85d2b2384588ed2141c256ccf1354dca1)))))))))))))
(br 78
(br 74
(br 122
(k 0 0 0x0)
(br 120
(k 3 3 0x9b192738d7)
(br 86
(k 6 37 0xc916e2cc4f88709a24c428552be794bc8b90ca0f45788f1761ac9a8ae936394574a098654c2d481083334db99715d2c48d9472b675499864b9a344608a7)
(br 192
(k 6 34 0x1cd56611574c897715e5bcad98f1f69b9312ce51c998693261c4479972a62d4509d52c26545386527215454989236694574ed)
(br 54
(k 9 50 0xfa282bb8e73543d86f28e2cc7089c9f62fe6b876a361562e89d8e1192288eaa7e1da17c5b2e61d4a987bb1e20c3dc76abe15d3dc3e8632e63cd6b0d507526c6b0c88f257c7085b23c574d115d58416c599163ab82378933ae22c358493da1748b9970ee07cb993319218caf8d106b684b78873f220c9f8f32b254cc7ace17e3b4ab8671ae1c2598e709a1ec970768ab57459b0e26a39c585910ab3dca9b161563b5930ed15639c798b328e5bc3187f3267b44fb122c251cb39891ce4e4c8b061da26c498ab31a186268730c71fc4b86b0fa0a26899318335c1e5590861aaa386aa7e2663b81daaa9aa8d87b93e3ec4488310e23caf00a5e42a8b906fc9d89b0327d42182b01a45cd57246485d17e20c5c947092276558971f622c8d93913e1c4999d531423c558af12e5cc4585f2ae167354d707f24ca999315927c344872f2754c78631ce51c629ca0a2324629a109a608a91352d450459947322588650c5284988a7)
(br 80
(k 5 12 0x1da14c5f8654cd1947b8bd1ce304734b51623ec3a8b3)
(br 94
(k 4 7 0x1672d66a96119a2d460931)
(br 90
(k 3 3 0x13464a6a262754e5)
(br 88
(k 5 24 0x3247089ca8275432448ace57c324d13ca5645c95318646c329b719920cc994713555cc89332f265c988c1)
(br 83
(k 4 8 0x1391e6224c4aaa26c7b91b0c319a324ed)
(br 96
(k 6 29 0xd70f616e488fb09357c18c7dad605139c6b0611cc5c9931864e4b18c716156c548550ae97e4d89723619aab8872a611b1449f0d5214bc8652621e6418c5)
(br 98
(k 7 35 0x4daaa35c00d3cc3846bb5a25d552ba2148bab26bcf682d1f6394aeac26447d91b3ea45c9c84b8ba8343942d133654c38b7ac61ca675933427949f97932e54d670d57544d5832ae34a584350b722c3cc8315533427e244f326a5d86197e2aa5489f1724c4354c9)
(br 84
(k 4 10 0x72b1a5b8cd2c23244d93f306684ad8d1)
(br 89
(k 8 39 0x15670ac2394238851411ae26ccb9c9644739390e21c2ac9b709f0c74cc738f61c21ce5fb321125048b1f617e0d6999972deb382b93355c1fcb0b4e0ac90a6a86aaaed084cc70aaa9a85f8c709e66473ab60af1ca3c85930e1bc4f8c6b164cc7d84923c6bc738f31c249835c7999a1c49d91b1f6c7863cd515e2fc970aa079334db8b09ce25cd395b11e58cc393932e684a0a8e0fec48a0a7e0c6afe738fb0f359c2a9890e223c2987532e31cab8bf28c224669732ec34aae93f31a3cc739473aa624e69611564dd8307099a418aaaf21ca5c8810d73dc98891)
(br 92
(k 5 16 0xbf1ce30c5b8753e22249f81d30631c5789f2c23dc7d935)
(br 152
(k 4 6 0x102324559472b619a3c8f7)
(br 193
(k 6 33 0x491da16c7987b2be15ccd9352fe664ab83d37eae89b13e62462ce51cd56cbc86533e276d28a0a8e39c6884ba7e6443553736e4cccb8ab)
(br 179
(k 8 60 0x18d35a5fd9d10a14ceba29189775089770b2644e4aaa15ecd9590d610c4084b0b62ec2b8931a23343ed1b1063cc20c8f0c69aab08574bf0921ec2d86b22e3cc630e57545556305f9916b42458d08e18c3988f33624c408d261c3ec5786b64c35a574c6973336794d50e15644cde941e7e47058b0bf22c24dd73aa37e8d8250e164cc39631a21cac88831e6c281763ec8d9c9354689910d63cc47845326aa8ba0999aa5faae15d2fc1d8330fe66c428932b21c48d8811611ec6884f10661cab8bb32616c4787728c3ccc695d19a648e48791d4344c88890bf30c519413365dc5d8c974c124970c98344cc9b8f32b2634635610bf3246dd5710664cc39d53221aa8db2a1121aa72b4219a438729553f2b78578e163c2fc728af2fe9f89c8f31942ae3dcbf36e62d970d531c2a83481d2721c4c48bfb0a754ed06aaba3b43185b1761d43d9bb2b2334b78c922e46d5b07931ea9979)
(br 85
(k 7 44 0x2b24e5335acb9995674428690c33942ec3388e382504c88c322c5dd9707dad6b789d93e272b19170f73241449331e0bf18626cfb26e164119630923b4499bb17665c8b98f13ec486b06f1160f44d8853666acdd8861f63d8709a22764dd5909333430d931021d5553422ba9f82ba5f899b165cc459170ee2ece1aaab09d50bf2768d8872f21f44b81c4a331c4185b28e19479953)
(br 58
(k 4 11 0x7ba6e5546395b2ae65cc58c91e60d2668ed)
(br 201
(k 6 38 0x16f3ec4b9893ce54cc58773466bc7386337630a4f88f2c25dc4edcd554688872ae754408652f220c6493f34251c6396308a46c799970649ae136b796332e668ed)
(k 9 53 0x31a6b43f9590b73dc3189738a7c4e196f554d38452b627c3c87b99210ccb8853360bf2766aa660acd0afe61c12239c349c326e7750787932e66cb795b2ba4d4d098b5fc1e4df9eebd98f0b75dc5754119b36e57cc89a12b2ab9530b78f71924e4ab9c53d61bc238975542b89f34e184388771125dc398d109666c8b95b0661143e95314c3545dd5724c2723955d0736dc458932ae1aaac8499ae7b455c9713983458dcd13b4cc5558d26a154a981531eca9d51412768d8499590d2504e106ecf70a26a98911ea386b11b0f24dcad89313e754af0d121cbc8c71e620455c3789301a5dc5d99730a6241bcc313e31c479da176644429b712e774709372b6204c48932c61f4649733aa3cccd98f2820cc639772f655c4788b1ec4dc768aba6665ce186bab269cbb8930ee154a380d0b627c358bb95d3ec35d870191f46391b1570bf3b55b0bf0de6882f65b88b5fc7b07697e5d8ea91e54c3b58f2f2204389461da418768ca2f62fcaf8632ee5748d95b3121aa4cc5baae1daee85b8aa0f21e84d8d61942fc8728e0d717eaa95e20c2fca30f334457c4511e684639531c26687ecf70de1cc2fa173d6134bf9e526a384f889db2a6441259b18d58cd3851b0e16ec596f08e1f4478571a206a3449318b844438451021948b84cca097e6680be7b9aa56c2289322c68c30cf71c2cb98f15d54c33403e7d97e1f4c78bb1166483765b8f72fc9d8cd5ec564b7a1d1165ccc88acb1a76cbba2111e6acdd8413168445cdf134e61c5fd9b32e27c645410ca21cb198f2a6c2862d3b2b63ecaf1061f706856d5d18621cb787130a624ed0bb31cd09791e6b587993527257c388e11da2bc7d8e54fc2fc316bb9633d224c6893915e1ac0e8e131e1e4998574bf3aabd87babe27ec382455d5bc5756b06b8d6f2835b22276ac8b9b2e01a1c25742d81d27222d371ae61864aa62baab86b92e17e639aa5e4418650921544091b28e56d61))))))))))))))))))))))
(br 83
(k 7 32 0x1ee5b99ac28cd57435c590f725c5bc830f762cb889c9122042bc7b8571125a8abb061029d93f0c718a4d84b93918a5e8504f31c2245610639c23b866a8e2e43347b9353242ce55c788b8ade4fced2b43ccae9352aa5846290a19a2d4b088110a4d462af60f127e769321ee3b49f0b7a6a4e49995d10e55c9fab213f26c6d13519a1b45687712231c3ccc510a6089c8ed2ac14662c9c8b50e2205550f12f4d11352725f8fb)
(br 99
(k 9 72 0x59c76863196764218570fa804f284d0b6224d59970ba1912cc451765f4d19f934e714cf9e336e4d44f9a50e75641583c96e2da1e81d13521c2a9cd3aa2aa418d088333428c590536243348107917d3b4990385671da2988716e5f4e29bd34e6245696a196334518b3634335991262b21c2769351ae4b860466b1e25cb5ac60cd3b4c287b2c65ec318c3126734d59d535a46c3689f34a164614d757c3b421cb55c428c048cd2722b40e98112e4d4b90ad2e623679a8e19a5e87086a99a28cc095928e56c4c8ad12e1e641ac208e35c5a96f19a0eccb9632c22dc4b8e72bec185545a91b38467541272584be96d1da2b4c687531220ce69992e23884085d8b359c518768b2146c1879ac24dc3546d05910435c471ce074205a316f65c3b48331a754e687531210c3d8550e115a43851ae26645849728e24c5c8ee055584a90ad2d65ecc91592cebc8518ad30423cb586595f59c4b91709711e4cccc88722e4f89319226e6689a9461ce5e825b062aa40851af226ad685d92226a549a72c235c3691b2b22ccbf07d08f28c2397d19a1d4548b50e215c9984395b32c4e55f0cb63c2dcb315f46c6b8c126c1a5574cd9911ae0ecd526a6fccb89f33246c5f89b28e3045e89915a2d4bc87986a8e159c5b8cb28cc509c8990e21aec4870ac21046a8768b266460aaa1b45653516760459c970d52dcbc8ad1864dc4d57b0cd24c4dc9b17a39cc194764c2fa2b270ab6304798b72ce64cbc9620871469a82197e2b45891b284106564489bf23632c41312504cc8771462fc3a8972f22b42b4871922a4c08b50f32c4355471862f4c189b182284ab0c90f31ceaa9a20c11722ce22aaa4d4569793026948d9530d728c3cc973061b46289328e2a4598a116e2c46189b17a325310d517e2c4fb)
(br 79
(br 88
(k 6 25 0x1aa5b4ae8832e23dc299412f65aca391715e46cbe8f30e54c46683d4d52b4334b90ad30426e6a9923aa394ab0f51aa6586ab261925053f)
(br 201
(k 7 27 0x83334d711a1b47b8f126a4dccd93b1f61da5e8710d52d43dd791ca46c32c9a99926e1b5590d760c1aac88fb1615646698a19abd8578f730e3c49884718a394a91611ae6486a9612b41e47b8b925c3b47390e2aa18a6a8630f674c8d98f2fe57c439bb26e4ecc193f2c255947)
(br 100
(k 7 44 0xcd4ec2d95b34226420dd50ae63cb79472a65c43f8433726b43381d11611cab8f112e30c22ced0ca2043d83296a0c65687d0d52bc5c91b1520264a30e62c91b354ac90a0ad354ab0e71da5d887051aaa6585f8ad10a62c5d9ad3426949ba621965e8248e71aebc8c5)
(br 67
(k 6 36 0x2aa6689b95a1963a9811ee1cc409ad12e634b093f30e154c787b11a2ec8d8fb2a62bc9d87d1e62ac2886d16a564488c13061dca38e7)
(br 95
(br 98
(k 5 26 0xd51ca5849f97732e4e4354290ca2d43b8fb2625c4ac849182114568cd10a2ac4b9912ba20c2a4c3)
(br 84
(k 5 24 0x2dc5e9611322142c94130a604988711f646cbd8771561cc5d88327660c0947a9ae3dc7393f)
(br 85
(k 7 46 0xed0f21840c9c1071224eda1332a45cff9c33a63ec009eb052684b0838aba64432c630d51dc5656d0cb08c6e4bb2e2604554998ad08e74c5da6a2765843b8bd07c2286503f22c218c13aa26e9f86910a60c668810d52cc9884c4fb46c41979)
(br 65
(k 2 1 0xe71ccbd)
(br 75
(k 5 16 0x21995554ed1ee4fc5e959282262428b72363945c87a96a1cc408c1)
(br 86
(k 5 22 0x5c87911e2244c9d516e39a24876ada262428fb1ce2d44986519a1cc7b91b27e30411961)
(br 159
(k 4 11 0x2c2479465ac8b8ed03e5b4c0aba32c66935)
(br 64
(k 2 1 0xcd70ccb)
(br 141
(k 5 15 0xaea725045c8c12e2164329c31465e4ac89db362ecb6931)
(br 152
(k 4 11 0x2dcb519a608bd0ca24c4289926e65c36979)
(br 57
(k 7 34 0xb6b1aaa8792f63946b54117b24cd099b0d765c35c2305106b305990c331239ccb96136e074e6b221bc149710e5574c086ab061aeea86baae1a430d3707a8d63b9790389ea30d5b0d516e2182f8c61142dcbd0ca2e476885)
(k 9 51 0x9d966619161c4354b50fb0c34d4a30d512c65597135714224190fb2ec739770378a2c49591354dc4ddf50d566c1e4448da1aa224cc83e1aade83c85124c3347d9ae2de3355d5544ec2904b2d6565571377543489a8b72f4575a10b697726e5ecb7b3e30cae9df2be7045d917166754de8cd56c4ecf09e92de70c5d98b22e3dc338690922feae9821162dcea8bd1822182442d64491685cde81d0966dc5e9aa504118d6959574334430cd7ac5555708b31a36836b12276d08691ae7546088e2b6304729410b239c1b4250d519a3c8f53b439435d351eabe80d6488f5186aa95b28275424cab9ca334530aa8793544516b31656cdd8a33aa3ec9c93517a1c45a8e70da1a47a8c60cea6e4ec493aa5b43d4c48c655c998ee26e0f2aeb0233e122bf9c339a386bb8230ee6f50b84b0c617aae8cfb1633ec48aa97631a7a81f8a61ea5a8433d66841485b847082684ca8bb3da14c7d84311657c339bd0ee18c9ba6a342b798108a33e7687aada094be8693aac2833a0427aaaa5759f1ee1dc218b72be3b4ea97d2642244c8790ee3ec9a9591332dc609962da574459ad2823ecb78cd60c2347b823ada2beab9eb37612c668448c607c2989903f66c335c51e36245b42916d6840c64e5554dc6dd410631146b5951bf1dc334cb1372dc1ac318b3312264248e70cd3958b08b24c22c488b710c3ecad8cd35c355d516d60ce697d0d260499b2208a304394b517ab885eaf20773b46b8c31123ec7b9851762d4738992e46b4ae85aaee5fc5fd7b01f19cbc9a108e2f42182932a65c5756d18230c269812b638aac83188a1eac88aeaae1aadb8690922e4be971196335610b09ee1c4ea9570b708cc89891263d439c17489394769712f219c850cb17a4ecb08cd1822d465))))))))))))
(k 9 45 0x3545a8da7843c9ae4dce99831e245c7d86a98309a9ae46cb5ab2ad93f15558418a5646d51c3cc690d51d43d4bd0abb0656c9b9595743cc7b9355c4314ae93517a228cbade16a574354f762439c7a8598f25d86b8f519435d7906fd55354c30c615d35c1ec891763145e9ca0f267c5d8a31ea2386288615d39c7889a8f255c228752362243dcf51ca428b08f72b62f4318b731665c3384310a24cbc87908e1a4354fb2ae4b85645e98a418729160795547a86a9e66581dcb09ee3d472abe0aa30c7b847236314a095a1ce554ed0f72ae9889a9591ee408aa8e50b7574ac93f2b6134b79972fa26e355610c620cc88651da1065e8659161141e55308d2ecbd81e2449666187295a314cd0aa93535c628f119622c318470ce10c5d9470a22144b80509a18a328ae99a3b4af8ad30439432cf30cd3b49b8568ed132618bb0cd306654c09792363953118251c788b51ee5582aa669813b45a9610a215a728e72e4182b087d9ee394a9))))))
(br 95
(br 98
(k 7 38 0x27255cb69ad2366aaaa58cbd8e516d644d9834a764dcd398334211abe85eab222eae81365b9d336e58c0e9ed1ae5f4b986b22e38a348f2344c30c35e41c47a872b220d41e4490f51fc3b88334e1ea9b95d2e61446d01a4df91b394b599b55d6f0c319445d3f02dd551ca5acf52b25cc3283310658cea9ad132bb84c9521aa574ad0d535a2de9fac214622c9a8991525582f51b3ec2dccd0c32d43957109a95a9885e88a304648a1)
(br 85
(k 9 57 0x7f67c245995547684308e1f6458df93b08c4ccb987e0e23783cb8200416e7bb123327a83f90a15e3b8ae889056214258af0ee0e8b5bca0916650b8475b467d6f1772b20be728ed33e624b984322e368dd96126cf58b099a3166dd630521ea8d8c599916322c93342754d52fa60c98872851204568ac8ac93b3942dc9b0e23d4318e1ada122e29850ee2b26585690a2ec498bb8d6114ea9eb366654d097d30620457a6a1411ea3b45b81b08922c7d81090a0decc8931732ecac83cba6755551962763b9a12fa2041498315a4c43891b28c4189d81e9da4d4229591862dc498831f6204d097d2622148d9412640ee7b9610da32cc10cb1ca438768ca2763b42cae22c25e98127e2b24e4bb98910a3d43289317621c409332fa3043b8ad0c628c9d9832822aab09d52e26653703d56b3066a961122598c589dafe1ca30d6b2822d67d8bfb5e2f6d99893562dcd09b706b58c149313d646cbe8cd39a19ab68832e64cc4e4cb2e2194439d50f5584c198127ec887684cc7bafe0ce768d5a6e2dcb08aaae635e218dfb6e2ec8b84718d22c5ec851333344cc7bb6616e5b4772de6849f9aa194244c10ed5c42442c87f0cac486695d3e270c575392da21432935176604e79f33a61b4c48467548d8669ea2363dc5cd6b67c3d49d9c32b27548d9321ca498b58ed1ea0927b99f0c1334c08e99267045ed852e2194eab1626ec197d11b2045fcb097a2b55f0cb065abacc865a82194149b3182684d793110621cb888141a604c19630866e4d689339a4fcb09d52362f45b89b2b264898af20a31852444d8af2c26550b97b03a8440c9bd0426ec8b9c11761b47d87703e18c228cb1125741184317b58c66559051714ea973554f58dfada20c668813065c4bc8871822f43293f344554a10cb2a4354b1)
(br 88
(k 7 31 0x912fe24cab86aa6a11c7d96b22e214354574c32b245cdcab62d44d56d15d754468ae8458ad4dcb70f546c4d5311371675746d0a09aa5b57b07aa36b885b8ad20439c8306aaba2b6739320c3394b91372ba438b695226a608d1167324508cb)
(br 80
(k 5 14 0x18918d3528239c5e9391ea1ae6693f0cb564614850e22dc7d91b)
(br 81
(k 9 53 0xd69a98662c5a8f513b24c24c4b3860d53446f16d734f39d30359ea3b4ef91739e11d5b0d52cc376b69360f2db9b33427ac5541bcf51da1cedb9b328272d570fb5cc1bc7a916116d38ab95b4dc24c770e21ee609d507926a304b70c15c45c82f89b0c62dcc59e509e7843b8af17259c028851a209c9b99226ac087a90627255c6b8af2b670c768e72645b459d392eed68aa9351a2324bf9762dac1824d3b04e13ce99a53d65b4ad8e714122c608bb1f623c306ad9362cc6b9cd13b604504e69b31361bcc498613660cb709a9aa19cd9baa1aad397113b3443dd3709a1c4f2883172ae8c08b997f574bd87aaae2aa608712e22e4db8c35840f23d56d2ce67ccd8c13124dcd998326a3b45a91733272d3f01d816430851366aa8493c27648d3d626c17d1732e2b64e5731a513cd516d1ad4e47908b2dc624c6ac21ea6345ba6e136344bb1610a4d089ab4e26ac18b089cb32a08ceaba7545cc2dcf555c2dc2dcf51dc418b305d2241744d91e1aa9f8b909a1c4910b52824fcd6802aba272584e71852c23f8ed2e22e4418b730265c428c92f4bc8aa9a539e6ccf19b907619c3c88f32a1fcdb96104d39c6e5850d52245758113b26cd39730ee33e224ad9161ae6dc9996e39a35d370b0aaacb85e89217a164851392b6c89d513b2c25cc2387717a6458d15d22e60c459673223b5570492765d85b85f0b24987b8bd0fb5ec5b80530c2bab0a7e1c4a09792e234865059ced322318c332c30c5e43288524c1e46f2b44d4738692c235c8116b16e5dcea9b93226dcd29e509a2d4e59a126a65c4d8b396b5cc4edbb17355c419a70d556c408652f21443884f2c232d590c31ae2f57d13f1ae624df97134e2b4bd8cb2768d86b99a1da18cd68bd116694c58853025e531)
(br 100
(k 7 43 0x8518632c3b47341a2dcbd84d2c609cdc9591a20a46b9a135a4fc59c2592660cea9812b6734d38e726e3424d83f9025c470cc889316e35caf97b0c659c66aae0f71fc9998119a4fcabac21aa2fe7b92e2e61ce999760da608830f71945481aacaace5689aaf214155cd09812f29887390e1ce5e91b)
(br 102
(k 7 39 0xe54cc5784b2fe23cb198b3ca22c4d95f1776b4e691b0cb8e53553b0a0b224986591b5c4d09a70c362445cd7052714688bd3061146645b86a8e5312a09375743b43c8d717abe8aa8792fe7b8e696d196ac82f4e51ae114b908519435ca90d510a608be96d262568b5a7e17a30cb693f2b22b42291b5843b483)
(br 176
(k 7 48 0x1410b71b4bf98b2721fc319e93dc4c9c537aaa8e739a31aac8bdae615530c791060d685e6a95d11265cf19365e4575950f5282db8c6b421ce3d5771cf69c24c850dd973354bf96f13630c269a33667350b8890c32dcea97932a20cc88fb13299830c8b97b555c30c11ee344af97611e9f86a9415b40f719cd560c1fc998c325c35c7396a56c0de7a95d55c11a5b4bd967354ab88526e26422d332f45758115a17a658491525f4b886517221c4091b)
(br 96
(k 7 31 0x1f65747b8ed13b58c4ec2b047114d508f24c3b5d50692644dd811ae0d5554b71062e42dc7686b08a62d731a52142dd3f0b31223ecadad6194658870731ae2440e97311656cea93712e5bcab9630ca2e4658871062cc428b759c3b579199134be8ad2e22a49891b)
(br 91
(k 9 43 0x6aa82574208bd0ee1c4bb96f102167554bf86a70457d910d556445dbb13969c4cdb32fa09d8350acd555c24cf71551ee7144d91726e5f4738f206a644388f533e57c1d88134e5f4e6a110ee6541e83f1ee1446103c95d3546196f16b5ec148813661dce697734269cea95726e4487d88b8351e46317336669c2ea030e614c7b8930c65bcab96b3e25dc7a9913aa204beac615d1e4b3b021ae5bc499631991f6b986f1ea6f44097d2ee0d4db86306645cb58be1f52e66149c9aa3d48b89b155644dd89a9ee2aa5745a8f75ac17c6915d5bc3d57d3aa6f4599810c6c481120d42e899b12564a09aa5f4e29d5322aa99615f244ec93926e39cdb9eb2ee6bc4cd8b34e5ac4dc930bd0ec554f50cb6f426da115d0a4ea9672fa6043188910c1a5790c31661dc468d72a44ed710c49392b25c4dd99d59cae8aea822f51b0cb0be438ac85d17a654c88248f2234e2877152428af93338a624f29591ce34ab1819126754e19bd1025e4d397d39a5c4438a92ae18cbd82930a644619a13025dcb78cb236b682ccd50c62f4548892664b8ae91b60c2769b95a15a30c6b9914c4234b915d2ce9f899)
(br 77
(k 8 58 0x4ec892da395149f537a76cf38bb30a70462d6f19f56c7b87b98b58c05415bc62b6d18619f675c7384b06f31a114ed83b0e218c2e8da2b666d9713b2bc3d497052266598468862f4d08af8b1ab62bcebab21594d5eb0c32b2d384e4e295733eaaa6e0823449d9596545b430d5f35c4e4ad9571ae3169baba0b55557308d1ce4289ab0227630cb68a633255d4115724cd50ca184be89c95532c35436baa19624d7907921c1a5710f50c34eca0a3611a39cb905e996548998ed1f6408bc91b4c44dcaf91b60c22d3f)
(br 172
(k 7 52 0x7288b1bc498430960de369350d22d4de9c526e6cc30d9b0af35c268e713b6ac4cd6f0522d622d6d17a4fcd09a50911cead9aa26a4c879c0ad8d4027dce09aab18b6b4e126319008c6afe4b8b7b9a1ce3944996327e59ce69765c42ce9cae62ce3949aaee2da4dd833021caab83c90a26a2884c9062048b8653aa2aa6585d9675743948715d46cbe979)
(br 66
(k 6 27 0x2d69a8894cc498992ba69c8d8433aa126ab8ab91e1263f86892e6a88110e0c6658a097a1a23285eae220cbc9311722a49f8ad)
(br 159
(k 3 4 0x70cc88b196a35c4d537)
(br 73
(k 8 52 0x4ed0095b2d6cf9b733a77c2287105211b244c282f0562bcd58696350b9eb09d9223dd5d1b72ba1fc6181f34a6bce29ad042064ef9bd66436eb5b4612c13c4d39a58c56cb505f654d099716616b59d410866a85116b3b45ac630b525c395d50d51da57c41aae39c4389993b2ae6ac5d8fb32ebb89d95f69c46c6515b236c18345574dc4ccab8bb08f2ae685391666accb9a5306714228470ca1448b9ad35c575812f25f4b883d4d11ca5e89d8632e446c6a96d2b418c8126217a122575552ae7945c8651862047d8b51ce5f4ea84515a46c99)
(br 188
(k 6 29 0xb355455d5d16a1b4e285d1061bc4b89c8be728d70c658cb689a8a2604ea98b2f62ecd691b0ad4ecc18f70e73447a931)
(br 192
(k 3 4 0x15d4ed5b26e1aa9a931)
(br 67
(k 7 54 0x4e4aea825545a9ab3ae644dd9e534a65cca8f384e272c69eb38a282b88b5b0a2aab18fb0ce2beae82eb9a0a4d385ca6a282d68a0a3617a2b49108b45ccb08d8d61f8ae8de2821966191217a318488666642b4af0ad08418c6113510c3b85691e1412b44b0bd1cc4e4bb0ad1b44c8e726e4ec4188d0cb34454983)
(br 49
(k 7 45 0x1735b4cb9c51ee1e49a9c31ca1acd99b740e6447d96b09914c1ac2b3b66ecd39833424dc57829963504bd88f15a17f1a2ceaba1323482d4491dc22cbd17f10c57d57354ea84c9950d5644689961ce5c8658ca5c4be8a90d120441931)
(br 92
(k 2 1 0x3b4e7)
(br 101
(k 5 17 0x218bd624009353545480f1a126a554350713443547292e1221f9c513246c1481c4ed26a194b534e618f5)
(br 65
(k 2 2 0x3949a8ed)
(br 184
(k 2 2 0x4d4688d7)
(br 84
(k 2 2 0x236618d1)
(br 152
(k 0 0 0x0)
(br 50
(k 3 3 0x1ea2647291e5e8ad)
(br 190
(k 3 4 0xbd15a2647a8bb)
(br 76
(k 6 32 0x159163ec22d6326a56ccb8453ca1eaab9772f6092578430e74cce181508235c5e84796614122c530bb1e4ea89a9866a91b16a2364b8b3b06174408ad)
(k 9 51 0x276186096358ed0d122c6cdad3d677c9d8c59ce6ace6873ab63d412c2906f3163d5910c308239db70665552d6df8e765c7ac74d675cc55d172ae4598b37a71ceb9e705f6ecd582faf6054d98b31736b4479eb1c31ce9d86fdb7654234ed0523d4e28b5b22c68cb830c9162537137272d084d57b31a344d998b35e67c1358935a4dc9d97361456c378fb14c0448fe1bcb99351e4c31f6bb86653326e104739f93d64ecae9410be3441481f114344489d92b6574b58450a612cc88151ea5dcd087a3224dda71ad33e276479b31ad75c5ad9116d66c22de316d35c5ed370523d4e49eb34e12cd088ba822b6aeb4a2ce23c59cadada5ccc58451da1e4bb97b0fc39c11c368de19c770de86d554c58862d65fc7693702a684ae8412ec574269a10e2266ad861922344b995e2ae38eadb062ae234ad97a0ee5dc7d814a766245d92e6a8b39377546b49d94146c1161f65ec4dcf730c2455d0e2122c4876bb21a21e58538e0d2208150be0d6578273160d63683cb8610cea89ca361162249b91b1743b8bb1ea69cd0848ab660cd51992f42663faee0f24babe09b98618623d7b17671cc683c9ea17c2198b05f2ccd19e30960d6578468ee186cb8bfb56834f59d52364ecd51ce16d3b55b1670a43ec973062f4ce9a7342575e509107da664ece38b3366654349a12822bce506f4dcde8a0ada2365d8ad9a33b44dcab9731e44dd8317f70c1bcabaee2d6c5855c61922c48b9b2e69c116ab9ce2d67bade11b2ce4ec73843155574d517a5cc354769ff22c4ec8dbda1a24b86ab6e2aae69d513556c6b9770f4b225dcdbaae69cb78db8d15ad630479573548d9bd0f214c6255f1d52ec0a9a12d66cc579831ea2f4bb8224ed1ea6349d8d117a754de957176684d98fb59cd389aa6e2827b8972d440856c6183d35a3dc5b557354ad)))))))))))))))))))))))))))))
(br 102
(k 9 55 0xf35fc9d88d95eaa8bf9717b45c45b15d63cec9873061aa6dd99157754ee8675b76342826a85d1345fccb0cb1ae5755f0f30e5664385c90ba774349af382134af93162c3e86ab4226e394450b71d53556d0cb3b42cc684e50d56648d98d0b755c129ed3b21547084508e32caf97123c354b6ac61aa1ee46aa62aa1e4ecbca0ed5541c2cc9aae68658c60f24989d9d9344205b91160e5574bd07b90a4189b8ca15e3d4bf9bd28e4c43f8693423b4ab95f30618c228e518635465b1226e9f81e66b8e12345b8c31965187a9622aa624ab87d0a63843c9c536e4dc9d93f0c328c58b2e08d39468893342134ee84539a4fce087d11665c1285531a28c329891063847695f6444c47b9e21e5312694b199512665c239591762c4d71da11a65ce10d23dc2295d0f2be80e95d1da6084688315e0749f8450e55747b97b1825c8554d726e1a4999570c632c6195f1e25645c8b117a644228c128405d384498c30c12dd551554c4729520f335c6593f1463c41697d38a2849d97b0d254c32cc31826285f55d2b45fca39933ae5bcbb9590d65acc39cf08e09cc193f2ba1d4cb8e10f21f451caa952236418aa9722f4385570d52144595f2a618c5c4418a92fa70ccb95932c568569861ae628c108ab086588f16e2b4af8b91064ec6886f2c624c549a508660c9f8a311646c345610b726ccb8f728e2c46090e16d23c508c11da5cc354cb2d654c9d82cd5535caf9592c267d5b0d51523b4c90a11662bc2aa768d51c2194ac8a110e0d45696316254ccb1e2344ab)
(br 176
(k 8 50 0x14717326cb59cb1592cce288b354f385510a624a387b9f62dc59d5d0f7324eaaaa61c2d5972f269c244a3b420ae8c359c793143dc5b9822ba3d4429f116a324e69db654a98c6a7e04f574c6a0730e54cd09db1122d4e599334e75462d4128c5bcc693f3ca5e4a995f39a6dc2d96332665cd09c910a61c6097b1ce3243d4b5396c789b9672b431a7d8c90fa18d6d06b28e62c1e4c31f66bcb39e10b25b4c48ad16e4fc4cb221ae45d1b13b1eaab8574b384507a6a99539ac08830505d56347a8c6ab2314648b539655ccb9531ce4b81f6b7aba266ac9960af1f66a8b72ba3246091727e32cab0bd9d55749d9771122827086b9ce146c484913225c998b526e57cd595936e64ccb91b2ae304d199160cad83dd5d0f759cbd0bd5f42f45597b5c435c3c93f1ee408c48ca2e454887)
(br 100
(k 8 49 0x1352ba144319361e63b93b0b6184b595328c314551376846847d04763435c6d0860d439d6f1337340e8452c624c408652e23ec7b8830c5384768ad13f3aa11c32ced59c32c769675e42b44d96730c59cc11571353dd5f06315e4b87b89b22c384769560d539c709672ec548554a39ee688628519da9887b8d718663c999931a27f4b58bb15632c798fb34a3041a879a7e51ce69672c43b4589672e455c768c50d732c5894233a3b4262b395e3dc870e72f415ab39551ee3b541)
(br 85
(k 7 48 0x798cb1372bc3dcb33aa76c3dd5f1731b45646592e276238acb0e24c39a65ade3d4a08c8ada4d9371f630c4b8708da26428cacb1a684ea98122e18c498f539a46ca0b261cabe87b8fb58c3ec7296a18632d890629c23287bb1e2ec56872a8e22c3dc7d8ea186d79711371cabc87bb162be6089aa7e1e6408a91412f45888b90e1c23dc830e51ea45cd113160c45d971e254c508ed)
(br 96
(k 7 42 0x4dd37555672b216eb19770f35ec3a8bd16b54c2385b98616a4b8b335455439db91364984d8cc95f35d931356043456f30608a268689161553dc58b2e194be8162479aaad85fd5d16a794c98b72be4e547167754b882c4d555c6748313f1ae7889baf21624285e9422a45c8cb26246c7687690e2b6628ad)
(br 81
(k 9 56 0x1ae4dcd09c73f669c338991c25643b91b0f765c2d89139e754cd9410cc9ae4dcaf0d523c3dc530e735a3a8aa98674c4dc8b0f73364dc9d9361ee3d57d0d722e30c9306a966bb863cf71c23145788f3ec2da9c870aaa3d55b1350b31bc498e72ec35a9a9622ce4ed810bb16a3183d53532c2fe9c8f51e6c38b69731ea5e84d8d718a08f5fcbb1352c459d1b2a6122458530b998a26cc313569c26d8930256c63c931425f4f2871196ae89b8d72b60b2b687ab3275467d8b3a62feb985991616ac78ad97a1f6bb85899624c2dcbb1375f4354c5302d287a865ab24dca9af21ce56c7aae21ea1bc3dcf3204112738709f632c478711021d4a09891167948d95d16259c56cf12f20b27a8930a6284b89531ee428ae8ae98a3287ba620af32c4089b3b42dc1daa0876ab657b061ee3b45788b2f62ae4d89bae62ce5fc7b159204bb8b71324ecdf8fb306c98598d70a62dccb8c539a32c6fd3519b2d4a99911ea9f8ac8f71e62649f8b50c6194b89792fa284a09832621c4498811e22f49c993162a38565bf27e59cc48579964186b9720ed59ce682ed9f15ead8f50c6194b88cb1724c4ad0af13f3848708d0b391eaa91708f3aa2d4ab9533d44ed5b28e06f2cc8b0b50b527e7ab261ea5e89faee17a578b91621e6388aa9061ae328b6ae215e618871025e4658ad17f3c4d1)
(br 118
(k 6 22 0x2e49f98116a9987f15d504ad9b73022825093f21c4e4710a116c1e45d2c6154789964dc4595333e65c5e8a9)
(br 98
(k 7 42 0x4ba722cc3cd3508d574bc9632de16e6588d9260d42e9530645ad614aeace25c59d571674fc3cc9915b51c328f27545a85749a8f2be851c7960c2dce28bb35e5bce495326ab882d0976641ac799062fa5e89d9373c41225cd557b43c56d116171614fb1721ae5084dcf33d43d48bb2e186569cd1521e268931)
(br 92
(k 5 15 0x791e630c853953516e4fcb38f51e61f4b10f57341e43f14215e5a87aa8e1ae2f8f7)
(br 94
(k 7 34 0xd55749c8b14d4be9772d624c4d4cb3aa4ccc79ad1ea4fc354f71f62faa091b22e0f75747087bbb231a44ace26e2c673b2e26e575531a20d53dcae86a9ceb689a8cb1a25657905f4c326c6899d1ea5ac7daf62da4ecea97d2ba46c439791f6504af0b31a226a6590a1eaa3835d6d64c59c674cb15eb88739422dc4d531)
(br 80
(k 4 9 0x16265a6a57c6189311a3ec568568cb31a70959)
(br 77
(k 8 39 0x22e7ba6ebf9731e264c26a1e4d535c5b55b0d757c2e89b96e16a1e4575393427d979068aaad784d4b722c1ac458619ee11c7d8bfabe68cd79d72ec2f69c9261261ee59b2e1ee64c5b98d2bac086a83c96ec58b689da6ec186abaa5c43ccada361cabe87da8215e2dcf50574d50c34e53728e186b69622fe2c4355412360fcbc9a7302684be88926657c8b9471e260cceb1e1624085653954c62c2c5372fa568de95b2ba734b69551020fcd085f32a2244299331e54ca09791eaab86b90606196a6b8ca06b5745898332665c7a87f1663c4429414fc39c8b91b31e3d4a08f721c1e65f4354b717614441963564cb0d74c42c4a9)
(br 101
(k 8 45 0xc28b9a6656c688af31a0f22fe9998d2e656caeaaa54cc89410e262c8d9ca3c42a9d508277cd096d1e6b383c96669c2a6999415bc16ab3afa08f5643f88520c574650b51673cc789322fe564a98d155cb88728872b435c21cab863565970f32fee289aaf27347a93115b32254c9896226ac08384e52ba114348fb1e230c9a9b72e2604ca9a10be4c4cb87a9ae62ce697f38a694598590b53558915f0b12dc5694110eb18e48f515d354b69912c64c4589cd34a794e29a132a5c42c88b3025e49a95363c09cafa7288912e58c229952823c95233a5b53f)
(br 67
(k 3 6 0x1675f49a9413947a96d)
(br 65
(k 4 11 0x6b8f72b2236728fb27e59c3455d1ce2b43f899)
(br 152
(k 2 1 0x674e5)
(br 66
(k 6 24 0x7d8598b71ea3cccb95b1352b699947266599970aa7844c8932c6575590d164c2cdd52361f63f9530b355caf9aa384409710ca2a45693f)
(k 9 53 0x5047ab7e5d9570d715d2ec8d9d708e1d46183f27654cad86d59c55c384d723c2cd7706ab3e11eab92e0de4d47a87ba660e2de86d6145ac9989e27edb83c8f71eaaf8488991742aeac9161aa5649f95d1cad287bbaa18c2de564d51fc4d4f12c626646c9f96f1ea4eca38536044cc599265c43d57911b27658c4c9b70e71261588f05e6941197f0f622cdb9d707e5cca98c32de5dc8b93b1663cc739ee074318812f27548d9c51ca5d9e334e376ab8f10fe5c4a0b1a1aacb89c89b8f33dcad9175ec26a7b95a1863287a95215a354144ada6a166b691b15945c799b92ce26e66473a825883ec59c8f2fe5d8b31354fc59d631525c4c197b30265cea86baae1fc8d9470be4ed8f1852b62b2b681c4bb0cfafe2da478f2734bb8970aa18c7d89334a63cde97911a14c9d8f72de1f6e29570ea56ca39d52e2aa872a8226ac196a15d27e4ece68e73549a86a95f554cb86a8ad2da65c8b8b12d44d5a737a2ce35d530d71ea2b5d528e26aab85a8f556c4d5812e2162555730ca282694e50e12a45751b6243545a87b8f12825989b95b60cc885d2f64ecce8a962c11eaa8479862b5931551ee35ab393f1325c4a983f1523d4f293b07622c3189312e644738c595d1662c430d7b11b5bcc89830d74d42a8aa96a54caf8931ea25c4598d3022641d8631525c4eab0a26e4489a95a3c45556d1e65b8b693b056d7f2d6358bb0f2aa83caba2b23457b0d15e45742d4354913dd892e22de5749ba821a21ec650d72dac98fb3aa1555eca08bb46c3cc810992242b2aa99351c1ee1e4789355fcdf88907e2ecaf8652e25e4a09af3aa2c48d9860fb0f26b96e1e65487b95a57845c7d8e130cdb86d41a6845eca90c28f2dc99d2660f25a8af26a3ccc598f2da282c19cd1ee26e7a8cf8f122d7d)))))))))))))))))))))))
(br 76
(br 176
(k 9 64 0x4cc7a8bf6341e89b3960f55058337a1eed39e518a51cf69752ee54c3d55709246cc98b50ea13b27e5ac3e8913549995a799850ae7acf096338e7a41b8d32aa57c37a0722e46c4f99309278ca396518a63c4285916a604c385b07620c1e8ab2e672c469532ae4b8ae95733c254b73620bf5d448836a7e4dcae97f13b55c348bab4a1769994707f0f446885106314bd0bd29c17a6985e97e4fc5c9a734240855d5d0f27a4b593f3862baaa9912ca4cc4098565435c8dae21ee5944d93713e5dcaa99130a2eed393307d72c595750d554c62c6cd3725c5a82a89a2baca85e97565c248234d764c595810bf2ac2cc75079abac187114e20c5b8812ae46ca3846ae25182fcd32a41ee5d4d71225543c8951745945e97521c2b4b2ab60ee60cc708d97e35cb888731a604c394730a3dd7d051aba60cd093f302694634f72ca1eebeb1231a54cc30d2aba448468f73045d4c184297a1545198b2fe654e186491a134c389732264cf29b10e24cc5a98927e594e70bf1853544395d32c3dcba9552ca624559cb3aa55c5a8cf2b6304468aeb062ceb58b28609ce5e86ab222aaaf9530953145547a87528c3549d9913067258f1e12cac08b398626ec991b14e174248811062a4b88b72fabd8b797331660416d3f0f754c51d8709a64c46989322654b295f3625fcf28b518a55cad8cb734ac8fb)
(br 159
(k 7 35 0x6d26a282c296336224cc087715e14cc487515aae99d3d4c39aa704c28f12e26c47d9c930258cd1ace14159d951da2bac187da7615a4dcb708d54c1ee62d5d7342beb3b222ba8d835c7387715e9b8ed1ea518b38f72ca1ca658b334a39ca993b2e4574519632b22ce3b49aa6e5f8a097f236c989a9422ce3b49a982382504568ed2c6285d5057aba2fcab13729c59d971522ce5a947)
(br 163
(k 7 40 0x2ea26c9515e28c644b30a335c2b5730e70f45555f3421da609e10ad2d45757d0e5314395770ed2f47888dbce6dce08a156c9884a9ea262b188d27671c1daae8ae9ca4ecbb9d52c62bebdb0620cd189c8ae95a5c4e09311e257c694d318e28c609625bcc984394e262558b71f62aaac8f7)
(br 83
(k 7 34 0x2aa768f719e18aae85d89a996ba9770c9504428a11122e45e812215ccb3b47891b0c65183f8d711e3a833d3b1b435cb30a326c2ccb792a1ae3dc9f0ee1a6314498a107a5749b8a32fc17e658d714633cc70ba97e558aa9672762ec4a98208732c7b08baae35c35d4160c694554ed1ee2557f062ace3169d89f31e2eaa995d5ec59c9b8cb17e26e7a95e2ce4ec3f8f32c46249aa6630cac8fb)
(br 81
(k 9 56 0xf51654d4d28aa9912e21c4c49cd396694a0b1a2a4be8bebf62d44cc6ab061372348b2ea3ec73826659b1a3ec7887aafa3e8be8ee1eac08b10ea27616673aba0cf35473982634369a12fa794ec91a214239970ce12c549c130669c9b97f19245c3b8252ea20c3885d0de1a4458e71e15743551b18a5c4988c11f624cbf0bb19e16c3b8b51e65585a94206d39cb902a9aa5d43f85131a104e78850ca63cca9991066442ea150e2284988c51563c4548fb3025c4448956141dc6298e2043c2aa8770fe59c999892fe39c4b8a934e4c4508c716a1aa5c97130a5f444881106304ed09da6e2ceb99ee07d2ba6b91b3225c418e6b9621da5c8c50eea9812a739aa224a083f8fa12c5747a93509c3ccd71425f4609750da16c3a8a09622767b8810e72a4639871f654c9b0e721c16c428552e22044398f1317eccf8b52ce504e39653021722c89aaba1aa3a8104bf26c588c130a3ec5499605d55cae8ed0d526ce79cd12e63c408872622c4509c72fa31c3d8f72a622c5c85f9222fa4d4cb0469ea6284dcd55042fc930c51ce1fc7a92a3ecbd0788ed17a679331575fc989830da2349b97b1363dc4a8a10f624c9d8fb64c59cad8f09da1f43c97d1825c45c8752ea7ec35d9334260cd386930261c558ad9550ed59d5d0409da65876926155354c99222ba3d5370b321c3d4711352c45fcf709d9ee5e8ba93b3c47d95e26a6fcaa9531ee3c4bd9850ea2d4ad97d10221c5591b0e72b65e967196ac835d671f626c8d8b12dc35c5fcb38f1354c3)
(br 96
(k 8 35 0x11a2f46b95b2f63b4648970b139c6a43304d8988d223ced2c6114498f72fc1ee9aaca04d1da6ab2a3521da5fad60bb3b5671351742ea7696a13639d530489eec787b8d764c62c7508d1da1aaaa8b52e426e5f8589a65583dc3497e39cb38af28439c234f32a65acc496311e65c5f86f1161d4ca89aaaa4c42a84d23659cea85a8ba4a8b70bf136254c70a116a5ec1a87512e65cd88c709a324d496711e2fc7b96616a4d47bafa1e6554768e75c43b45d84b93e284998679ae564c50ed1ee4185653532c12e2d4bf2ce17ec18b38aa17eb98768de2ea2fc6d12616a2b899abe2aa4289b8fa02532caf08d2ec59c9116e3c4ac8952a6594618b11663dc229a92364387b84297e548fb)
(br 95
(k 9 53 0xb51ee574218470ce684209333765cc2d49f18611e34c970de3ec3b4e70d226a0caae9760b93b44e4f70f42b43b4b51e434c7bb222824e4739623762f8aab662661fc2f9cf13e5cce683d1f639c3b46d16a4a89a95d24459c575552cc574b595511426e9a826aaa9ea69aae1555d42d5575bc1c93d5391ee644784ed0f734cab93766415a7a848b1a39cf589735218cc18b126e31a9d8aab8a0ac2986d09e5bcc58452ae5cc2185d33a6847d84589a30c5e8f75fc1eeae9331f655c768b50d52f48519b06991e61434aea2f46446991a35cae87f16230c504f70c21622e8451f64d83545f1553d42d49b0a23ec588b31222f4c50f52ba4cc3548d6044d43d4c69390d2314a098117a59c8d2ba2827baca0e72ec3b4d328226c8b8c32e64387394108d2ea1b4cc84335234c5a9e312635c5e89136670cbb9fb1d9594ea98134260c3b9a709678456c971675747b8711675045747a96630cd51f621caf15f15f186bf95704f5ac1d8a0b422f42e88719e27c629922ba694d093309225cf49c12f63b44f9551366645d8fb204245310369da0f4568e71ee30c7d9521a639cb3ae20673d4b58739da4182eced0ed26cc71390c555459d415f431c3d53928250831d3310e58c3f9310ad1a44d48f0c965cc59a7065084be8bd0ad2846789a96a204b896508a2a42b5410ad2447d8c316220ccb0488af26e2ccde97d086324b28b9a663ecf48952de31c658850d20f444aaa5047b9561353dc639571a62acb38955640b534d571721444495d1861e4628971ee32cb70ba97a4ed1b)
(br 98
(k 8 31 0x32e6b86516e12ab98f52ee54d675949a8f51264c4af8d53624cc1688512a5dc3787b2a663c8b9621aac184a8ed11a4f8be8ed16e12a5ab0a1625582cccf16e30c30a619625685896728430c2c461ace1ea2d83b32a11ad093109a2849983f2e232c5c87d2a619e7689f34a3242f8ab25c14c60c9b164394768ad12a5489c9851ea1ea569312ee64ca98a11765ec7683f192214d099d1aa2dc2f9711965e84dc9b19656c5989717333c5596315d5ecc289a8b12f4e68711923545095316a135590d51563cc4dc6aace35c5b8272e2114b295919e2cc4b85917a2844f98e11a2f4fb)
(br 94
(k 9 40 0x234d52ec5f55b4e46b8beab654c5495f3c6b3859cd7594bb869b1622e35d6b0f54c44dc3b26615b2ec7392a06323c8b0ad8f723d6f09b95a1a64a89e0952ec5f058aae19ead96b1264ccde8d726a46cba9661ce11e2e4cf1eebd8fb0cf99735669ccd9812d662c8d9174e49dafe166ac8cb83c4b3a72679060892cc7d90a1ce46c9b88326635d7117522e1fc0ca789621e2ac99608b9393d44490e18cbf93311a62c2667a9313820849a9ae0e42c9c715339a4d49518b57cbd9371aa3ec9d9591ee39cb515f15f55c2cd5912a21cb797b60c5d410cd71f632c598892821f69b8851725647b89127c2d49d8f11ee5647d97128257862d5b11e2b6578ac9ae5f4738ab88d2b2ae86b8fa1aa2084a90a3dc57472a821a6438698ba1ce2f83eae22ba8d8a90b132c7d88305f4c49b04d99619e1ee6b8b33165dc369332fe5ecf513146ca10b39575d4284953b42ea2366baa655c738911410934c56515f2ea6788db06704b989cafa12abf97b1f66744d5592762bd9319d2ea4dc1fc430826645d53308db52b998510624c438cb39e34c4884a95d5fc2ea6b9ea45c7b86aa8226eb185f44325c4e58f15d2ea679713621594e58d1da64c4e56b6946743b49ba6a3543b55d2366386b8ad196648a097d2ca4d4659730fa2ce594e52f61caae97f30627c4d9771ce2144b8fb2b2694548af18e4ccb7)
(br 80
(k 6 22 0x1392ba3244699d12a214599972821f44c4af0ed2eaaa8789552ac99843876a6a6587bafe1dabd8c318e3ec73959)
(br 92
(k 7 27 0x5d87b9a62d4354ed079af63dc4395e3ec9887dad665c30c2d4f72ac59c7daca24456d630699aa5983d4d525c574b10699670d32c4e55f43541dcb11ee3e85d0d50d556ccf1060e5574b891b26255c4b9ae1ee4ecab8ed1625f57f0ba9da27c5b963166184648c31f6659373dc5896316e3d4b899332e6c44988b266194988ab2d63eca98832ae46c448cf1962d48509519232cc7)
(br 85
(k 6 28 0x3ecfb394354b30b3272698ad13954c3245d15d2145a8a92e62a67689db06316b891b3aa58cb597d07645c5b87698e1f6b288326233c658f1)
(br 66
(k 5 25 0x26eae8f71660aab38aeab22cecb87504d3ecd50d20d4419312e2614a985d3262dcc48cb10e2d4548b1)
(br 89
(k 8 40 0x678ad92a12a478f71551ca6749987d2365f5590f31ce4cc4e59521c4087a9390439cabe9332a43dc9117d2c417c7983e9ca5b86a9830f359cac89310621c7b9312fa30c6b8910daae82a4ac8f11b58501f4e557475091272c7aba2d4cb8f22548b97110e16e6198d09a1ec3e8772ee2a44185f59ce69371263cc4dce704a4c4408752fe60c6485a93e3c47d8f72b423c325591623ec5b8c32e621c6992e0e55043547a97511e624d99773161c4b78c319e4d55515d614634d31121ca4e4ad185094e686a8f12b29d89c94160c614569591a43c49d9591126146997d644394aa9354dc56caa8aeab21dc4588111e5f4798fb26c39491152578b39632724d4355652aa30c34cc6aba564cb01dc64aba654d51264cc419551ae25c2bcac9ce0ccbe89116e46cc7)
(br 101
(k 7 37 0x4c59b2bd4116a3249995f17554c3a91b0ba1ea5bace2b6e68ae922102639c508765cd2898a6a23c2b4d50c710c6b86795d2c4394aeaca10e326728d507b2d49a92e1e22ea7695d12211c5d4571392eaaa8b138e1d46b9a132e144b28d56243b4a99652fa4c49ab02162554649a13826441d8d708a4d4af981332224d79c534a5942b63cafa6358b05690e3559d0ad95559d7f0989624f8588ed26c7d8768b202dd551f4792a413e3c8f130c57559)
(k 9 45 0x39ced15d354198933426642b9410a221cc70ed26c46c478d70ed0f2af8831ee5d88909da6a5f4aeb1a2b626c728e730a71cef85da7222eb59bf26220c5f4d7236cd8738569a60de4d89e2b657c9a9311e6ea84d8b123430a7687aace5a86b82bab395a39cc717c56cae98569457d770788e71e65acc71eebd86a8d716a754b896b2ee694c48875cc39c5749b92a3dc5747bace20c6bb2a2764d59307b91e11757c739624b89a8d765c574af9922bec186b9572364ed7f07b9394d4c28a912264cb591b0b6694a0897276276b38f130c3d473847936458fb0d52b627239c9a9315fcec8831775ccafaca0c9574be87997626e438639221aeaf93b1f6272b28769161ca618769064f85ccd72d6614769e735665cc88b3a2e2b445c4dc9526c4388b0d734c649931315bcb88f313e356c18fb3822aebe95f0fb176bd89ba766945757f63c3543b4728c1b2263cf098938e1f4c39c537a8047a89322e3cc9d88d1ee22e3dd672b42ed7f0fb0f723c971676144eda1106244cb97d1e264c6bb3a0d51ce6b88d9923b4b88fb1e63dc9d96f33ac58394c31ae39c27d1b0d726cbf9331f65b82b6ae9911e262c5a8f51ae604549334e44dd4126264c5b9711e65783c86390e30cb98448b5234e09c534a67459d5d09513664865d6730a714be9a52fec98b39162ea7d862cd50ed5ec9c9ce2ce30cb70439ea4b8830d72449a93b5540d54e5370e7554ba96323645ce28931e217c999bd12e1f4649c118e136bd872ab621cee8f330a1d4be85d10655ccb8be9852d42d4b756410427cb11521aead95319d2ba568b39da164c68799ee22c9d8c9086564cf))))))))))))))))
(br 95
(br 83
(k 7 47 0x157504c688908668cc597b2ba554bb8438fe3342a4c309cae63b8f38da2e4bf85932ab387339626c32d3126e26a60866b061822ce65ad2182508ab8d33464dc9318e0d34dc5d93e15a4a80a95622e419853b4998fb2b23dc8d8d1162244b293f)
(br 99
(k 8 38 0x192568235549899525c6a9a70ad1a427d7b0ad644d789319a1ce5185d94125432cc10cb2bc3986d0c912621c3895d0a66444a8831821a4b98bb146204249362cec181fc6090e2546685d9ce27c3989b0861441d8a31aa5bd8909b1765984d8bb13532d791370cb5547384b05614cc69a7262755850a3182628519312ac15b5f4e71660a339c9b2a42f44b96707a144ae9692de57c668c10da1dc578732f234c648a32e4254649421824e46a8332445f42f8c156456d651353ec354b11ae46c68961)
(br 80
(k 8 43 0x738678ed2be1da64a012825acd985a86d4c456d771395f44e56755c2f5a10a34cccc9ab1765547b8cd055d3519a39c6793b30271c4b9e10565dc138b53826ac5d9da57c9c9821ea4885cccf1ce3d4b90b7aaa4cc9c98d62c578998d32724d817aba96a2c6329c533a2b460935135214c089ab225e4cb0e732a5cc4b8890cd4ccc887390a58cb386f166bf88d0da7044dc9f2be30c24c4f8ee2a43f8593d20865e91719208c2f85113625cb697304e4cc3c9910666acc58bb2fe7693931433c304214cd2e62e49989b3b4488f72de2ccc5af62824d40c35d4aeaaa76b0a175504574c12ac304d705e9aeac87a92a1573d4b396e2ba4dd3f0f72c47d91b)
(br 81
(br 141
(k 6 40 0xdac683b096276bd9e119d2142dd731720f2ba85b8ee1265780d36660ce79a12ae2b4cb9a713645c9888312a1c44096111e5c4549792fa2d4b49811962ac6693f)
(br 172
(k 6 23 0x6a93b27e19e16e73ae626e5756713b17339d7b1556ccc18b9b7616717c5baee1f65d49513b69c4d55b13555c408832fa1c4bc8ab2c232c628cd)
(br 102
(k 6 35 0x478c1342144c18cf354b68bd1366fc6586b06b654559650b22d4e08c30de5c46b88126e1ae5b93f0d52244fcad0ed20c348c51a22ccbe8a9)
(br 98
(k 8 41 0x4e4b68479226a89f0f52ca9a95b2eefd97f3c265c259a52ca23ce095d35a584d98af554354ae87a91e458ae9396141221b56d2ca1fc6926e0c93b57503534a4a8369861921850f265457a725fc1a8ad05269cc19cf2ca5d4d69ea4dcb089562c56c7686492a0ca489361551da6a9612ce6c50297b2ca574ba8951866b45d96926e1dd731061365b8d28ed4fc3b4ab0c95e45a87116909635a6749f91a694d72e2122be8664ab99f33c4289130a5944198312a4cc5d8ab1365fc5e93f1a2324a92622f21c4c106492a288fb)
(br 85
(k 6 24 0x2eebf937266126b59aa1a2b09d3035955355731612b4c093f1553ec1647a96e1f66589991226ec18710f7304408a91065e4be931)
(br 159
(k 6 42 0x76ada4dcd289db66234278af3ae74c3b5730ed2f4e599b22e69c39c9b96722e72c8b17f26c694cf35220c3487110232c358b52f22dccc9b73227eccb8a92e22446b8b3306594634b297716a7a935)
(br 101
(k 6 27 0x10a9a95d31634aaa9ad2d2316a084f906282d387aafa7685e95d6142e48f0a219e2e45d4389864cc2f96a0d2578910d6902244aeb1a2820c56113326c0d23891226a2c8fb152344b28c1)
(br 190
(k 4 10 0x17915a2f5352ce5a4c29410b73d4b0931)
(br 77
(k 7 33 0x6d5a44ed5d2e64cc8b9d3306084149a730213c5e96d17b58423d5719112a5d4c09733822e55b0c20922f47f0e719435c5fcf70fe0bc9709c91a5549998965c4ccc913530c3d4710e720cb889d9825e4408648953b4988a9)
(br 87
(k 7 29 0xe786511a2f63c8510d274cba89326626e9a8d70e3ab6b58ad9da2823b89d9353245a9693866487f16a30ce99733c256cc887712a23c9b9612ea6245c8930b31a44e4d13aaaa9791061da24cb08270ce1a40889115a608711022247d931)
(br 94
(k 6 29 0x316b08e736a4dc3ec9a8f757462cadb360013557315b5ac2e81938259c0d26a95a5c4c08704e75a41b5750471fc3449513b26a6b45995d25c2149310220cbc8c92622727687696a09139ca9)
(br 91
(k 6 25 0xc91ce06a7a9832826844dc2fa661eaab86a8e6116db82eaea45c22ccf0f525c234c308d2d4418812e2614388a92f2044988d7)
(br 176
(k 6 23 0x5057f1ceae95722e1aaad8aeb021cebd84893b2eed38aead62bad28330c5a764e5651415b45b4c19822d474cb6986124388811062a4bc971)
(br 86
(k 6 22 0x1aa4693955d6d2e271cf096935a4eca08930649daae89caf210a449311820922da7a92226e324b913b2ba5d8679063ec4e4f7)
(k 9 52 0x2fe999f6784ad91719e182359c136e2ecd99c53721fc3dc769122d412a1b48d2d2b3aaa166276b391e7ac4d4aabaa03329c86741a74c8b9a2c691a5fc5d969112b28d88e70a40615b4d126a1fd8907daceb9873b5212aa09a10c9396624bb844a6a6dc608e755c06d1ee39c2683543a00cd13c22d4d091a1fca093534a23c448b208f1665acd99d322e39cab95b1766a9951554d4449a538a68455d652d2164c4b22089254770d11ea5ac2787f0521667d9331bcd38448955d43441921648d2b63b4ab8be4588b9352042b676876982418d297205aa72368b338611ead9a52ce1cc55c9534225cb48ad8521aa3dc591352ec3dc890769aa3285a8ba35aba86790216a7d8769061c4d38e71e439c62d672dac18adb02352325710ccaaa595850d526a1953713734a784e19d51a54e4b89732d26ccbf89bb121ac608d2ada26ed39811e155c1b4d719e0c111cd287913774c6b864a82192138ad9372243b48f05f1643dda71372ecf291a1dac18ab9a51c75fdcd1412d66fc17af62b6b284d0e2204418b35742ce2667a9b72fe2f8bb1da6141b47692a192b28768721f63f86a91e0d44484f96669cb8839b12112738d68932e44eccea6e1da408830e2428b687b9ce3b49a9752ca33c139b10ed3047d87913e1fcb88738b307e3b4891a43ec59db71167acb99a12ea12c5a864ab62042787b8d60a427d570f71bc478e70d233c389860cf182734d68d15b57900996a3d4bd885282324689520b584edc756cbf973176754f51ce144d09a91694dc56c6353b3b65ed0b9eb3060441986f34235ccb81b2e62141d9170926a4532051e460cababa3fa56cab8e39ce348ad95701a5fc288113a26cc0d97322e13c3495d25ca08d2b0a15b5b4ab99d0a630ab589bae630acc85105a6ccb497f59c35c7bb4e33234a5fd9d2ae124f0833282db85746d23c5cc773544dcc313722424cfb166204bc8a912a134418712442e531)))))))))))))))
(br 85
(k 9 52 0x768bd2822c45fcba8ae88d0b91e458d3508a7041149b92a15e6886f0b59ca448bfade32233468b2a15d3458d5545cc6688e0ca3d4c5022aaa634ae93e08d334b33aa276d487b9756844ecbd15d5644ecb115d664d51352764e4cf0b70bb334229973a671c679261ca312668895943945b90216b2726cc9d9ca8d8cc8f715e7d89d9551a2389ca4dc3994123626e329350da45c3ed333fe0be1e89bab27acea89ba7215e3c8470f72ec378354cbaaa4f88d93724c2ec9b90a1ca6788116620c58a1130a224478953426a446d5d244554a913b604b885749999a244cc8c31f61da229d51020f4628a92e25bc689592362cd6d0cf16e3ec589810a099e8dafa1f69883547b8beac6344de89c90a5d4b78cf554ac96d1f65c4b28b7162694489820fe1b4009332da6e4d49a103e70cf093126a27c0398d1021cc3b88317a5c45483d1823ecb29812b22c4688b332419cbf8cd3625bc648d14fc3448702a4e51862ba8daaa4dd7915960c2624fd5d2fe57cad0d29333867b8c1362614af9590f55b43ec4497a2b45993f186306468d15842fe17f4dd5526632ecc8c52be60cf59d5126282ba9632da6a89b97a2c2c08b30f52c42c5592e2204be9792ca46c7d8d1262b4858c2bd552e6a095f36e5dc8d9c307a5fc9c9610bd244448d12f2564555350ee2b4624b0b52122678c90e23049f8b11f62a4cb)
(br 77
(br 96
(k 7 37 0x2aa4e41732a4ed5702570427d7132e13e989a91351eeba84b2da1262ed6308e6945fcb69732d44ec970cd21c334cb08d19abe89dab22dc5b561047254554fb0292da24842af208f554d7139594354910f720c1612dd5534420cc90c918a5489ba7e2c48d8b3)
(br 159
(k 5 24 0xae8e726e2baaf99f2ca2d4408832f21ac438a92e2314d88cb2b266cc18e51624d46491b)
(br 101
(k 7 37 0x2aa61aca734af861b0a66430d8937e604bf84f1aa10cc888317617a2ec669ad2825948d98927c2484b31a62c1f85c83f0bb334555412243b59505d2d42045a8c6139204690bd1ea548ae9a20c33b4710bd1ea4889896e1526481a5555a41fd61155564578b1)
(br 84
(k 5 15 0x1391ce4dc3d56110e204d698d1ee25c7d9411da18c988c9)
(br 65
(k 4 8 0xc593b26221cb79ef15f46cad8e7)
(br 118
(k 7 33 0x9d8c504f12658d570ce7ecbdaea25cb48bda822b6398618931fc62cabae609e55d6f0ab9415d5970c92b6cc8aa93b33225c6b0afab6c185a8e216a4dc699833c65a58d017d9b56cc1ada2fec284a8d2276c089d8d3af6615953542d45caf20862e57d2e2095745890652f4308458d320498887)
(br 100
(k 4 6 0x1652beaa93528255c2f55d)
(br 188
(k 5 20 0xcd8f52aa39c4ec9996e236b7846c9bb3ed388dae216eb98289f675cc88f732a5a4b08bb3064c4ac845)
(br 98
(k 6 22 0x2aa34cda9571ca2ec3949f0ca104ac85112e574618b52e25d44e4b112a3342deaa9a504e564398971aa35aae96e236988fb)
(br 91
(k 6 24 0x73ac23344916a2ba5c848b0a5a4de97d26a18cac9bb2e2122448d7554244690cd1ea574729bf37a4d444aca37e67cd19c311b62c308810d2b689c96d2c21749ba661ca46caf8f555c554728b69124b88da6221c4c4b1)
(br 152
(k 2 1 0x38885)
(br 67
(k 4 6 0x236344cd93335e3ec56d35)
(k 9 38 0x19d2b2bf89997a624244653548d8f537233e555650a22b2ab89b96a2726983163297aba8b2868aba58d9511b2ae0d522420ab657c5eada33e1ee6192e18458cd08b50e54cc244432ea69c498613626a4e08af16625cbb0b315d1865b48f35a46cb10aaabe65c7b96315955c5989708646cd705556d089564ae9970f22da588bf88624c565571ae654d50c2318554664d791b5fc8d18b5b4cf9b938266c5e8b11ae26ecb89d9372dab18b6aae6a4d081d2eac68cb93b0f757cc291b3ec1aab68bd96d634499a92ae2ae69872a36272f58bfa761fcba98526635d9115d2b65ecca96d15d172b2b021622bcc88b91f65b5410e515e35c3f98d2c62447a99712e1225e8aeb52122644b311b2aa55cc8ab2184234bb08d3ec395330e71ee588b5254b8855cb691b554ac829186754f589334e57cd09412bab485e95d1c363446d6311b2d45c85a90a614cc863372322c589daf62aa2ed33302184574ad9622aa58ce6991302ca8adb521aac489ba822aab887aad21555659717f594556091572824cc58ada17a4eca09652f67b8999f6276d3ade15739c318970ca58c6b9171754dcc696f1eec186a95b1412f417648aba2364a89cb021ceba8ae8fe2aa4b8611552243dd970c49aab28b515557c574fb2ae5c4619591ae125610ddaae58cac8f71762bc499172822b2594a091b16abd8a08c60a4d48450c5afeae8adb4e34c46cac95f0f51869998b15e2ecd498d0c65a4b2aea09b9aa3cade1aac19a10bd2bab08a0ada1eecc8612e26246899a1ca1ea8dafa17b2b67ecc68f0aae7044b86336258ccb8b52366a99b15b334614ceabe282618cd9ee1aa5c8fb15911619a8d8f71724d46b969554b886b4d51554d4ab9912d25bccb99b3022c49b9852eac48a099f16a624ac8f71a26543189736a644cb9852ea2f4ae99b1625a46baca1aa55473b165f57304797d1121c4589b51764cc4b9171f65b53926a18c81)))))))))))))
(br 79
(br 159
(k 4 8 0x16e1223dd5d19a35cd55849a91b)
(br 86
(k 6 27 0x55c6a89c96a34d5b3760929889bb1a2c44291b1392e29d8b6ad22ea4a82313120c2d4c511b2dcd68fb2820833942495f18a7855d1921ce60820c99a726586aac22fa112ae96d334584f7)
(br 67
(k 5 21 0x9c972658cd2826343b9ad1391b43988d12a17a7d8912b24ec9b84498211e5898308f39cb08c9)
(br 74
(k 7 45 0x4998d5acbf957352604af9db33265cf19cd0de56439a7656c9c85317a08e6485d0f74cc419350ca39c7d83c96a6242f4b90b9614388ae8ee2c49884e4fb2b6608998ce0f546c4306085e55cac84325c3ec9c9761862f469072aba4885eaf21aa768c5)
(br 92
(k 8 28 0x2d4433b63ec8d12e2a4376229a53043ec394bd2441ee6b8a22f65ad411cd3022ae0997f22e7d4b4b2e3b62ae5eaee08d1cebf8f519c3d46056108ab284899605d1e465845982244650d516e17a488c21ae3b86b9922828d8668652da234608a911c152aa8831822d4489615bc2f43c8549da32579079079334b78510560d72363cada3057519f1c922cc18f735a24cba82b1ce5a45a8731224089b8c12f25d4648651ee9885bc6ab82182aa9762624dcb10bb0be4ec5a4931e322c11aaa8975844cc9b99a0daea81690619eb889c8c245c1156516211c4089b9522829889b96e46c89)
(br 88
(k 5 19 0x549ce3545751b0733045b9ad2d2644c68d31ee3ec8b9310c8aaea08ae9023245d8cb)
(br 101
(k 5 13 0x5e871394911522dc2f5790ee19a6087a9415a4408c915d3ecac961)
(k 9 42 0x2aa5a93505a9c11c48b1a611c2f8768b260c628f53221953b46988f19a3c87b92e16a5d876b02052304398de26e9885a9392b256c988455942ae5a9ca1da19a3248d30c23c4e5575043b464af21ce34822cc11ca4c45d8b51ea6b47d8852a45051b0608cd08a468c51ca39cc09893422a53b6b4cf98b15b5ec56c933426a4ca8292ea2ec31460a6e3349d8f70e55643dd9d0a226e2a5410cf6943dc970ed60c3357730217c9896f1f63d57d09da6e2b2cc85906d704418fb2fa33ca0ad21ce39476ae21593556116d1523b5850c119a3dc7393b0d5564a091b38235c72aba0f53544791b18a30c3347a88526208cae9ca1ea3057d1060f2349c12cc1da1a4c107b90a1e4cd0fb2a43b53116625c1251b19c32446d390d65e8648d52c2564b498511b25cd48b31a6c686fc7bad61392667b9bf5fc268d73525ecd08c53aa2b6498aaa6e1ea08c6b88537614cbfaae2da23d850f55e43057d0ee1f64b8d49862fe1844b8ce2ae248329a10e225cf09d53945986906a9ea8d8ab96d12e46d4118517ab085f56d16d1b47917f17655c4b96b13757cc195904127660aba1ce5488da624884dc911613d4da8212e2064c49910d21eab687299a604b48e73821f66b9750c64c4ab82319220c39cc10458c25487288b25c236728f71f608c648c11aeaf87a96d5e41cc308ee08b394c52dc2cc4e5370e556c739a52fe26e488498ba19a17a598e72823389a8ed0d63dc73ade34a5fc5b49157c3dc69b0a0d51ac431572145acbb0bb17c34c668c118c654f19413aa644c18590ba1ceab8671572448b048abab084e4e55945b41b46b98238835d5708b3dc970911dc2eca906091e348dd8430b2644ca8e72dc3053109b9aa34cc196d34235cad88f2e2564a096112625c388772621a47d8631443dc8309146c8911b16a0e23d5390f52a47388b9da3dcc187aac23ec598470b7224229592ba32481))))))))
(br 101
(k 8 49 0x8130d3926a5fc008770ba3ec278d51413ce5a87132a2bc21c5f3161aa5b9a139a15e4485b9a61a48b09990e2148d8a615e4185799a164225550960d39da448fb6942d4330d3172354428a20dcbb8cf1a21722ec5b844b166643388f1160cc1f9a531a6242ec812da1c43b84b26616738271cbc9313b49c9cd09e5fc8d82932a62c248b717a0ee4486b15a604b50b52bc688fb1a64b87d8cf0b510e2b4c30b55dce196f2d66dcc58d322e354218631a269c34b2e34e5fdbb1751ea10eaaad21aa555610aeaae67c33e26aaa9ca4b9691120f4910b7169574b08e54fc1412f466d572c64fc7a83936a1e4689ca3356517505ea72ad96f10a6b4c59412aa344b69611764fca91550af354c91773042825d96215b25d59)
(br 172
(k 8 36 0x11a694739911a2c68932ee794359630ba7843297b06aaa88d95d5bc4097130265c354b508d60c3955b382614e28dc868aba594d289c8e556cbd0b316e34c409330ca56c5a8bd3ba734228711624a8adaea2bab487b91b33e4cc2e86534e33c5a99a2ba4e49a8e72b6b685559d0e75b4b396b12a134b195b19a6082e625d551ce254d526e46cc915d26e272aa8915f4322574e52fa594b58cd2f657c60aae11e4dc5b97d2aa654418bb2de4cc9f8951a25a45f5910d160ce696d08a334cb9771821c46490e26ebc961)
(br 102
(k 9 44 0xa09992be28206f2dcf72766a91b19219c6b8bb39a18c6891a1ac204ab9d50c23448d86d2e55509992a664cd977276b787284967c2dd370b74c45e84505ead626eaf9651376643559b2ee734d0aea1af2dc6891b2765ec5db121923287299e1160da8d9522620b92dcf560c1166a8590b718c5c86706a10ccf8252c260cd086b2622ce699690e533c3286d1a22f48508d9ca4389d91b5c40ceb227292a63462469152e08b5b4e0fe55cba8abae22ae3198922e316c18ab97266c2e4bb1a61b4e69d50ca2aecf8c92c226ee18afad22aebf8ab90e33d5d1770d524c54b2e0a92dd7d0e526e1669dab62362e8458a09aa1aa5f55d2be73446d5b07a4cc504c91526442195a2824cc46c9315a4488d83d493186aa8ad2d41763955d34a734d09374fc1aa2e4f51925745d86931a624408d12e25f44485915221ccb9a72626fcbb95b2ae6642b4d35b42bc6b9061571ea9d93f26e6282788b2da6849f9e91a62d4b18cf0ba754ab8691ca768428f70c93542b57534a2cc629652c22dcc1)
(br 176
(k 8 39 0x1eeae81b92e1ee568bd06d2245ada10914fc3dcc13521eabd873b621a6c093332265c1aa322a0b16b695708b16b3d49dafe1814ecb3b066dc6285e93f2da25cab8c15946b8699552d4654b2aea11a2b4678973865ec9b9a73425d4c18e70f7574bb0b7aaa5b4ababe2da35c4905b5c73544e55f56c1bc568795f433c871572aa6accb9d734a72c289a726e1e4da9a10da35cb688709a214ba8af2ee194b78952b64085b8692eebc89d95530c23c8304b8ad3dcfb13b2ae56d7116f2a434d1b)
(br 159
(k 6 32 0x2ec316a096959c648831ea7299f36e6f4e38fb30a7ecc49a93324e4dc99146c236afaca282598b395245cb8979137304395cd0e56c4438b296326e4ec7d8f72d473da513939c46c9bade2cecb8bfb8a116d3935)
(br 100
(k 6 34 0xc31a212d5528256c24d6d1760d413866d332764b8b31ce69c9b83ed415d42345b96d5bc3eda11370f42bcad17f2ea589aa2bac087dbaa33cbc97110621c98845aae1ce5482590216e5e91b)
(br 96
(k 7 22 0x499aa35a7685a8f71a70dc970baaaabe95d30245d391165bcaf05a8af31646ae635a3dcbe92216ab88830ba95e62869a621aebc8aa8f7344554d49f60ba155574f726220cab87baeab589a95a10a12ce29ad1554d4629522aa2aa4d4e72ce7549509ca7655c6b8aaad65b91b)
(br 91
(k 9 40 0x1570c58389aaae8b53726dc504abaca2366b93159c3163555d68c574d113112621cb78d119e3189d8d16544ec46d390c65ecd39c537268c569ab0f241872b9a39cd2935069a769b826e9d96f3ae214dc8971f6654d68731a2614e51ea5ad7906a9634e57709da6eaf82549ba762769c8f76042c6b29ef13573cb79ad38a134e59c112a214c280b1f66ac4b8f70e25ecbb9a31655e4688c32be5484dcd523630cbc9ad11b6144dd391ee694bb9355d44d4b297564446c505671a2276c59652e6b89331575b44ed7f23468abe4e4b52da11a129351db2e41cd7337a3623c84a8ce1a4dc9c12de4cc0465a8950f22e48b0952dac884693319e6bdf515d7145747aafa172988b199f1eaab8688de2763183451737a33c3d4b52144cdbb0cf20c2e4e70738c3172ec9520cf5f44ecd12664c47b9662d61ca46d670792c65dd3b1f62548705cababa8b993b23662cdb96f1ce5d57104b9aac289a95d5e43549da6eaa81a5391574ec35cae8212624d4c882d2de1bc7d89526eaa89daee2ced6858861916b88d52da6289d91b0bf9ee55cd51ceb482b4e713b25c89)
(br 67
(k 8 40 0x71734b556cae8bb32a55c48a7222ea0869a6e1fc739311671e49d8d8c0219c4784b0da114448adae216604d370cf4c4d698536646c428911573d4e51672ec24c6314145c5795a15a2a4578b517a4a87287aa36b782f4769a62b4488e733a5745d08da724dc59caf34a734e29a71ce6ccd79312e26acb19352ea614a0b1a09a99e2455728212457d5d0731dc2c9a506618c288f50962ecb29550ba254158af35e6b57305995b46c6992e0b53944b8bb20c2765049b99f34a244ca8890962769a8e723da1056cad05aab669a7246d6d057cad1ce59ccf35e3b45f0cfa36276af93515e7d845847aae998bc9395dc45d8315d34446d69)
(br 75
(k 9 42 0x5d4894e45fd9f33a4ec3185c9da3dc7d9951f6ad8d322e704b38ab88d634d687bada2eace8bab0210c2486048d3b40c6aa8932ec3dd990b917f244ababa1223b46119f12230cb1858aae13c218491e4234bf9ad0bb3b5910489724a8b68d2654d506d0f5244c68ce2da2ae3d4b50f20c65d835886674698690ce3b47108f0ce2f47da6616a5747698a1221ee5a88db1a3445e82348b574339412bc505711a908b167554a09573557307aa3669c9b99f3622f4d0991266bc82c48d8b923cad9351dabe845d1b2fe1fc7d86740e65c349792fa35c3c8bb37e2ae3dcc585332e1a4358c675c5f0998b523c368fb1865489d9572365d4354691752c45056d3fa236ca97d2f23147dad20cf0c2479064c420c6746d0b91626988d11b2ec1f98d11b2241b4671350e6388a914107a2aeae9221da2ed6906d2eab684895e38e46c9b8a93121e445d9f32e2f831afe2363546296a0c6998629f63dcad098a3655c45c932cc56c619170adaaeaa8591f63dc3dc61ace2cebc8331062a498aee2826e47a9652aa5b47b8d38a66649886a8920c6d28698b21c446c5f0ee11ef78488ce0feb98689061ca3c89532a1626288dad24cc768511332bcbb8fb0d52d43557f16642846cd399e67c3f8d708b1c45747315b1dc3389117620c0d99d0cf24c5553504b2540e8490cf18c5047aae21765788b88a04b30d372ee60c989732d23ec7b8b326617c81)
(br 92
(k 8 31 0xda2b5391a55d45a8dfb7a1392d4ed22e2febbab62ea3384535a59c7b9b93622ea11e1bb23d3959d410392da998ba8b51ae33cb69831ea2bab29b157c4ecae94111a604fe8a0b3a3767d8a091233c504ad13b65c7b96322e5ed6b1372b6b7856cad2da2344a97f1ce35a2c5632666842c9e107a344c0837644505711415f415e62d6d2fa30c2bd7512a7d4c886719e5c4bb96f2baaa88d88daaab48728619da3d4a90ad2da35c739064c4354728f501718cbf8d71ce2d69d8b68e75e43d4910ad1ce33822d7569c3948dae22662a5910a20f55d4b116d5bcb28831a21aabb876b060b15b48504dd4134cbb86a8fece8568d757424caaabeab8768bd9f50daae84590220c429692da3d455c2a54133c3ed8b1675c456d650b2266988d11ee16d2355535a46d73)
(br 186
(k 9 43 0x15b2be39ac1856da72d6f68afbde2662f6afb46266c0826657a723ec739d338a604d185f306cd8e7b7a6cc6a5bb15b6542bca09a62b6ce97736a6fc33aad8510ca2c4c48fb254bf84795b574d59bf30cfd8a097a35ee7873a6660c428611ea17c2f55f3c634c229173666d4c099d2fe65450599342cf87355b2ee69cd99b738a33ed299930219cc18b5af60f2de9f50be6d4ce97f65c1021ea4aab659c6bae60cf3b4ce8d317a1eabf98a16a3b4569cd5e42c6b3b5a17b236a0997266be8698619da6047a83735a548ae9ee0ed57cde9d51f64d4448b69665dcdd8952fe674228f734a58c69b225c4d898d0498579aa769b710667c629fd1ae6f4d88f70d3236be86a9ce2da7d89bb8a126d2833b0a18ace9b30b55dcb98b32f2214ae971554236aa95d5bc5553102d47297aadaca1ad35467ad203488b3945e8d33aa3661489898a0d2df8d18ca674e689a87a162b48478c63525ad6f10a568569352243557f0660ca2f84ddd52a41da34c8f6ec0e6be86ed7d30d5d0d51dab684984b5dc2d5550c520c17d990b535c2d5a115546c39c54b062b6b28aeaf257d57)
(br 178
(k 8 44 0x282bf966b3b3a2043183d35658c39d7705f624f29cd15b236c195f15d3dc39dd538a65ce78d31ea614dc8650d217415b39d7b37a2256d0234e19732cd672f4458d69672d4394c18cf3362d4afaae0f528258b3e0d51ce23cc49b133a2cc8b9b956da50578da7642e89511239c4d5b711b6942358b30a26adc9cd3ca7accf8bd2826a45898338a5758d1412fe60c23c58a726949aafa28235a505555bc4ec5ac8d9570fe0943c8211765b4bb9bf0765cc4888912a634f28652c63dc31a7217cb78aea6a418a08c310a22846cab8f54e5791415c43549c96d35a2547398d26ac081667291e2244a8e72822fa9a95238a988634b69aa25473b2228246d69)
(br 84
(k 7 38 0x998c51352b46b84530a17c9891b1ea1ea468bdb168d8c32be18cb583716a2ecc297f1ae1c4448670ee3ec739d137e2f56313915a418af91b06e4c47ab322b6c088d95e0e239cb30e72aec1856b1a2da2f4d08f510635cc188917618d730d74dc46d6f0bb1cebb84c53526e314bbae21ce3b5ad0e5504554950f52c4688f7)
(br 175
(k 7 36 0x2d46896d2fa3146b9b30f234c4ed5d2f659cc895b3daaa97d18a352ae8ae9a6b58ae90a12214440b320b55558508d2ec31a5a912236bc83458d68c554f89851a25b59f08d19c4ecbd15d69c4e4b686a17a41857aee2f22e84488639a67846d3b2b45f4b1155236b78c5ac62c6c08bd95555c2b5711575a45b583)
(br 187
(k 7 37 0x6342992a2ce488b13722f4ea99734666cc59e30ba2764987133a34c2bab397b16656d6b354574b698a2d6634b1b221a734a9c9e367c56da115b664b79330d30e730d571551863dc2c45988d574d11635c44e58115d2ae5ad690e51ce3b4b3af22ae408499f604b4d5311575f419883)
(k 9 41 0x599333621ca3dc5d9b136e3b4cc93712676cd3af63626980712347389aadaaa9373aa6dcd38d31ea2ccd5372c68768910e72346708d2da678729021aa448ad8b32f46b4698f765ce6859c8daaa39c9b9a72b6b99da3d4fa9371675044ddb709535cd986aae66acd293538a2ec488fb1ce69ce68c53522f4428499ee5a88d87392639a6a8bd67c2545d0bdada3126547d9b322e2ed4139a39cd89b726665cbf9911ee5684e4679af38a5fc35d415742f6a0ace588504b316a65cd88d1684574cf83f35a634d89b7266194b99a932e69c8b8d73f6644e694115d6949b8f760c3148d8f71af5745b57f15b6844d4bd1b160c5759911b63446db3155236cd97313b69c2ecd08ce11e244d316d6443dd6b58c15a448951392c46786aad615a5d8574d559c35a5a9da1a2308568d11a6408bd8ad2ba3c85a8b10cf2b57315510c2bc7718c23c8d8579da5044a8bd0d714c2ba679e11da2456726e3dc319ef08a418505913462f4cb96335a60c5d9374020fce69a934e5b4b99a116a2768dade11b17aad8b330667460cb68bd2f6124ad2e6236ae8c8b1a2aa319970aea36d696708a5bc7b9375e40cf4ecaa8bd4e46984796a65c67c91167654e09b739a714998e71554dc245910815b49a873b4233e229731ea5bcd28f734e56d7d13960446c39d7f0b6afe999375a459d711554c42ccc187a99e00c109c534e78ce693532e20cde86ab2267c1f99b3f60f42e8430c619c988aa9da09b98a18a41aba6c4dc9911aa254989cd112214ad0568710f2ae88b0b33144e59936245c6a99737218cc888910a4c4b115d1aac089a9371ce26a46d91306b88588b5344254599911553d45c53510a344b5ac60f54e476856d3b26e56af21da2d5691350832c65a8b15b557))))))))))))))))))))))))
(br 77
(br 159
(k 7 45 0x17f2e668cb18b92da35c4dccd0fb2cc58c9316e1cb5858b15a664629aa30ac88ac9962a4409710d12d4575870d720cd49650d146c35c6b36226ec99791730b9ababfa6a1ae46d971393943344d537322395890fb2ac66c6591715e244a713757c3549a8cd2825a4af9621e6788a10b3272df87aa8e60c4393b)
(br 101
(k 8 54 0x5a8bd15c4f879b2e11c4c5ef0fa1441399902f19c329c732a594c68bb1e2114d287b2c629ccd0f335c124c30bb0b26a8438822a67449895756c35c62ca991ed383d8d71aa5b8428699726285b840ab6af8504ba83a98e5cb121ca388b995b6142e477035d5f2b65a43558f336aa886191555391532be2dd350d33243b4690b725c1e6aaab21e621cacac20ed1a623cd38693226245b8b932e584875e42e656c9a98b5549cafe0ba548668d307d3b46a95a0d755434c650bd56c6186918a214af9731765fc388ad27258c648c716e2a4a109c95519a2baa99da35cdf8772fe25cd49732c2608be9221e6236ad89a9aa26a7896205735c31c8f22e518518cd0ba3c4d106a98f28cac8b1182344b08a71e669caf)
(br 80
(k 8 40 0x6084916a669a6ad8609ae5e4738f715b4ec27c7d32213e59846ccd62c3ccaf0cd1e64287697215b4e45f15d1c43dc770cd2ec568bd1da6685b0e25e43b99726a58c9c8b909617c5688531661c9d8e71e256d7f15b5ec3d4910b315a3f8668bd5cc1da6694609f34cb785195e1ae9a87108613e439531861dc5d9633244e428cc91d415b3d2769a616a2a4d717a4d43b4c31926285e95b0bd39c579832be64c429a70ea5e4ae8712f646d5903ccd73d44393b2d25745498d0ad3248d8669daa086b8c51924b8ac8872360ea768c50c31ce518d204b0d2799470af39cb10bd2fe6242684f18610c489953222bc5c9412de75cc196933a5744291b1da236439592f657d851352dc31208f2f53939cc70b11da558fb)
(br 81
(k 8 38 0x7a8738de7995eaa97538213c6b8750d12d41d48932e6a9792621841f6aa9920d52e6aaa8206f5b47f0f326ab88a0b0a11ea984d55b1f64ecb111b116174b90fb1ea56cad15b2a65e85e95227637e4ed3713b272ad859aae316b29e50a0966ca868b120f62b8a395b2341d4d70af554694b09221842688308f31462c9b8d10da5a4a38571f66146fd410bb3cc6296231ea983287f1664489b89e4c4bc91b5742f42d555192254798bfaba1aa4885106ab7e5d8c523613c4e49b9e226ec689ca2e1aaa99572f2585591390d13d4a713527656c5388b192174d48f1304584aa9021573cca38f12765ec418bb2b6668798e75f415ead85c91e768788e7192314768a711613c6897d3264c4b08cd30c56c39ced15e1da99873b7e2ec6b98e1823d48d8ed1c460cbd8af27667c5d8cd18e0eca998b2363c4988c314e5f46b96e1da56c87)
(br 99
(k 7 26 0x5d4ed2b4ad2f24a8598792445796309715ec98ae9f610ea0955021d352b4a90ac96a4484ba6215c5d46aa36023ced56c5987f1f643972155354b71754cc39cbb07d2aab08768d32b25585d8ed20c688788ab3826645e9652e62eca391b0c621c5b8ad2fa2e4c48a908a4c4cd0ed304538d7)
(br 96
(k 9 52 0xf74ecb69831e251c8d8672b60ce7688b93722c2d4930f718c3355f0acaae2387a4cd8b54dd8f1371e22d5750d71da308b795b1374ed8b0b52b6c096304ed5711651cb791b554ad9595f45f47d0956bc688799571373c4b30ac9ee5e8af879966d68798f116664cc591b4c43dc6d4d321413e4dccd1a24d4871355e41eeafae613e2ccad9750fa3142e8633365e49897d5ec2547b8b51e25b8b4824afe22cb983f16e35c8d97512a4ccbb09f0b53b4c90d309f1a62d44391b554ad8c92ae564c199711e30c5eac209f554768930520f45a8aca362bed684ab2e5e43dc8509f324255312e258cb9861112344458b73625ec479611cc3b43b4f32e44e45cc6b9e61e6cd9a92fa1ac7895b2f223c458ed2bc3cc4e41f5571929a96216d3545b8bb2d2624bd98b08e64c6891b11651c2296132e6942687b93e3b4690ab8b1ad2aa98b1161ee789d30bd60cc09171b156c2f43f2e21849897909a6a48d9472fa3b435cc50372145756119221ccb92e0495544d5591625849105b9e20d73ccbe9315fcb995f0c22ecbc8c917a5c4c09692c25bcd49935943dc19232aaa162628950fa2ecc58af2e66b4b197b0e22ccb08d12a41ee9a8b12b6418798c30cd3b4ac9171e25587b8d334662cb293b2c62c4cb83b0ee5ecb08d10cd30c5e88b29c2beb685baba58cb28c911646cd79833624cc268553aa2f4cb8b53527d86198b1e21145d8d754c3b4ad)
(br 83
(k 5 16 0xf12eced053314648cd26654c35cbd18613e5b97b1721a6438a98f134434c9896226aac8fb)
(br 93
(k 9 55 0x1e65ccb08e5684329c138679c2b88122e21ce78692fa22cea98337e71cc08d715e5fcaf9351354ed5d16a5c49991b07e6447a8998d718d1ee7d96327645c3ccb30795d44989c9a621cb884693330c34c570435f4738729022de2dc2fa6aaa85e824b4a5a47999135a094b99a90c221c9997132a5f4388511ea4d5850f72c257d6d15f276b284cd55276204d89d534224c4397d3526ecb99a73061ceb1b361a23d5790e711e5a42b8812e266cd896139e2142f8d316a24c8b97d10e46d5b0f31a210c45cf531411a0ba669a21a24ab1215e2048b8e73b446d3107b8de2bc999b103a0eca09892be584354f51a60d52bc7992a204619a310e2dc9702f96e46c799bb1f62bc1aa73ab24c46199217a17a3249535e35cb1973352624af9911861e666864af23422b8612620ec3cd6d0c325cbe881079ab24785e8be31425ced0bd1a4438fe1ee334699851863b43b88dabe56cbf86a92a11e45c8515b0ecbc96d0c34cc4ed350fb31421c9715f5ccd387d95e19a3f9312e42fe16e7b9aa584799833125b45555f2f26c4d49331263147a87aab65f47691b15550456d652622e4408b324446c575391021a4bd98110a45c345611ce58cac96f2ca2aa9a8a0ada6245648d15b66c334b91224c5530f7236418a09532b63244a9520d326e5d4951aa334618f72b43547d9393523ca9a9531a62e4b486a9225c43555f2fa21c335891312b4159bd2ca204b69b111a4ec618d12361ae06739cd51a646c7aab620cb1)
(br 91
(k 8 35 0x6b99aaa8e51893444595f06baaab68f10cd55c39444b063063dc558fa1e63c87298626e9d9350f7604bc8334951164d46a93104e23cde98a0c333479866afe39c6baba079aaa688ab26646c3e8c59ae395711412ba55cb68f15943346b88b10c3347997212a12a5a8b33322e47288b0860f4418791e21d4499d11864dcae9221cc2ea6a9171921e4428c52da224478f10cd5c4799472bc16a6bafa0612e65a4dd9630ea75c648c53ec4ccd72362723dcb32ba19ab08bd92655c3957d3063c4b2ab22c2001afe6a9ee1834dc578b3254af92e155175850952621ceb097130a24c2195f18a568ae86a9f645c5994730a1eab687b2ae5d4618f12e2594308ad0d74c45648115d2244f9412fa34839d57276564688371e646cb10f71ae4c46697a1863445990e13335d53)
(br 100
(k 7 39 0x5b48d09f2543cc8531667c2185d3344cd7111b2a42bcad15539c0ea6b89334e204b79870fa3186b94764c254b907695e41898b021c49d97913b59439d350d71dc7d8c50d526a5889d9371aeaf86b95f2825bd630e75ec2b64f9552626ecc99bd39e18c7399532e62c5d56f0d763d5309f30c54c5cc6b98d3345896557454c34d1b21c2bc7d8b32ac17cd11171ce5745792e11b35c35c9f1843cc4695510e3343555d56413e46cd319a35cbd)
(br 92
(k 8 36 0xd1574f708d554698b52c66446189f0e75b4548612f24c4be97122e46c1f87b2ae2047287b90e1ee1e61ec3395e21c21cb19a6668bc8af3b417530caba6ecd8ba8d30951ce618a91225b4f488d2e225c319332c23d4beab62ae3cc9c91b33e2aca39bd1f65bc688ba9865b4989621aa2aeba8d31e617c57879b069a83555b19a3943547b9865f4584d359430c3dc9f19a45d5f0b791e39c5d07295e27cc507a861aea7bd5526a314c597119a17ab0957162c9834cb119a0c327d3731ea9883)
(br 87
(k 8 26 0xb79730f362d552c22723cd7b2621668d8c1a763b4104668933624ccbdab65e42b69daca10c3b88d87692a5c45c5752ba5ec3f8653142147a8504e72aa3b43292a234729222ac7d85d47992a9a8669e20ab334a903355b35c4791b57c4e4b991b0f334d7d09b9552e65ec394d118a6a8f32c21aa6689a9022ac7d97d2361aaae8b09265e55915b1795649996f0a21e4b699332245c4597131e6243b9472f6344669692823d4799621a61a2ad8fb3863941f98d2be18cc98f12824cc768cd2363ccad)
(br 84
(k 6 22 0x7991b2aaba947236668871e2236ad879ae62aac28aaaa611e2f87d95a0b53cd412f61e63dc910f7214334950f317b17a66ac21eeaf88d9da1a6558668f717539cc3)
(br 89
(k 8 40 0x26299aaa4ec618f13ae63cc596328209e9b8aa9a22aac48730ee1a4bc88b1ce2fa504688c1b1a5a4aaaba07f3cc1ae7993eb089d8ad4d4c29391ee0a09ca66af615b46ca093726a60c9d87a8f727cb508bab6438739261e27d87b8cd316b988d87999a13e6a8be0e52c47115d2762ea9b9912665ec388f7312276c28f10d34d4334c335ca393732e7b4e79cd31a19c229890aa4d4e097930a6642f9312724ccad8870c24ec2b8731a639d550d32043dcfb16a4a8588d112a5cc9d8d31ca558b78c68cd0c35549895d2fabf98f1eeb28354cd1262b48d8810799ee688d32b64283c49d87939a1d4b49731e62557f116754ab8512c23dcbe87994711617c7b9372de2aab299a24c4093316221c6995d5641cead8c31ee3ccc58ab0f7574eb88710a754a097d1025849d8d325c27c7298a1ca46cb095915662c409372ba55491)
(br 66
(k 6 33 0x56cd516162c799930d25e43b85332a3d4a39890a25542b85ea364e41224f8f72d439d651591c44b9a65ec998831a23148b87d0fe5ccbf8fb)
(br 85
(k 6 35 0x1ec7d891097684ac86f4dca39873326542d9ee1dc4986110e4ccbe8699da204798f516f174c78554f762c58815ae617c988c523645c3e8831a259478983)
(br 185
(k 5 22 0x2fead9ae3ec39d550f73d44597906e204288c52fa504988f30a08fe75d1b15f62c55d6f0be21c76993)
(br 47
(k 5 13 0x9ca366c4b897d26e2b479811d5b334358669ee3148b897)
(br 67
(k 5 23 0xbd19a39c57d1730a164d79eb0ed1ce4dc369a61f44198312e63cb08f512a3c4308d134e3ec7b8f3)
(k 9 47 0x58a6a51cbe8f701aad297abf9a11e67542b8d3574a085a55335e4ed8515362c4180ea9cab6af839c8bab645a6aadaba2bad782b0e2114be9ad1ee62cc289ba822fe738ed2764cc4599760c574768ee0fa2366689c8bd5743545315f20c2c93b314574668d8afa46835cd50d53356d11b12a2364d46a9a52d26e4c28f52c47b89b8a61c43e9413ae6b47688308d4c479b320bea6a5895d11a22c3399919a288611392ae46cec9533a25744d49524439c3546697a1f89c8c591b5d5930956542ae9b95f2764e58d09119a3947bb3a17523cc695d0a251c3e91b32a64c8b9533723dc999d30f2674669ad2fa5a4b6ab22a656c768aba6eb885655b18a5b4a99472e245c9895d316b187b8ab9a631aac8f332e10cd39470ee3d4ca9532d25f4c596d22e46d6f0d52b2272ce91b5ec50439d6d262c884f88bafe35c78d5f30e5a462d3b36a1aece9950e71aec19d70d76c45646bc0a1ae4b9710c2334c987d2de3dcc69ad1065f4c88f3282b28ae8aeada6889a8d717557c9c9f61aa51c7b9632765ecdc8970c63b4ad876a6a24ceb98b2ca06caf879a72236b788315954c224fb3b20e718c910d13943cc950f761498aaa1ae4e4989550a26549d9352d239c9b89f1e64084d57f15f4dc4a89c95530e6ecd31160d54dd530cd594309d31351f6f39912362aec18a0a624ccbd8ed22ec783d4b11ca334e88354cd574b786915d34446d7b0f320c2d4fb11b2623346aaca1e64dd8d1411642085895d2541f9950913b43099d0669e6aab121e656c4c51b139165254b51a2565790a39ea62c6a8bd10217a9d85eab61e6bc8fb11628e3395d1861845b4710ee6444197b1ce56561027c4e4c33948b8c532e9a8cd2da13e468abb26186a0869a361cc34d6916a3c44d4f51ee16a7d8aeac21863dc9113b3b4318ad92e19a9987d106344ad))))))))))))))))))))
(br 83
(br 125
(k 1 0 0x139)
(br 172
(k 4 5 0x79ac23dc67870a6a46d55)
(br 104
(k 7 50 0xbb2761a4e59cf28e214ab85b0c61440e83d2c66dcd79a33ca1d4e69a12663348d9ea34c648832ee3265cc870f55bc554951552dabd9a51572da35cb19d519a7888daf232c31a35d652f42dce130a60c5853f0c919a9b89b962574558c715a2bc608c3)
(br 88
(k 6 39 0x1ae4c4388650f25b4bc9352de24c5488511a25c4a86d182624488c32ee1bc639a530a60c3b87b13e5eca395d15e5fc9993f2763cc8d8e1)
(br 79
(k 6 19 0x6b8cb2ae3144dced17f3164a832cd30d222cab1372ec48865aba1ea3584ab0a5ec6789b8bb21c254ad1064ec3b933)
(br 94
(k 7 51 0x2723b4a086936e6a4c096d54cab8a12ee68c98aea6744b9db32cae93f2361c258cae93130a68d7d0e60bc4186f0da24c32cd72f6b38c126e0fe6385f4ed2ee1fcce98a19a618ab12a1dabf8a096615a4686796e4cc9a863b063dc2ec7bac208933cbfa761853b4af0c969415e8d8cb18a21c518491125a4d2aca15358547)
(br 101
(k 8 56 0x10e55cb8a8235aaa9b722e1ac5cd3113162c0a56932a2621b98d37e2a6c291b59cc081539a768ba8fa224b50a325c30869082664ce8e10b22dc9a9912ba1460b71e485314131382b3a823849a8c92844d5651352cc5485cc7688716e62ccbaea1da8d99a31e4d5331330b73344304094621c9108110e324ab8b52debb81a63c464a0116e19cee8f334665c1f80d0fa4096908b10c2e85b0aa3145d8613b25e43289115257464d9d302634db9db2365dc34d8559c9999119a25c4487b1c24d4ad0c926a6087696f0ed334c3027234cc496ab3aaa7ec1f5db1660bce58c51825e4c88d719a46cb2897086104788a92bc4e4ab95d15a4d57f07a8af59c28d1b39654cb28ee19a18cab08919e5b461ac20789eab3a7e19a2acc7)
(k 9 66 0x2ae3167bd552ea174d48911e71729c9811a173c4e56d2f22def085916f6148b89d92e1bc398830ed16c2e47d1393144e4693b63c43b5530ea4c45d89da364c5ad1525e4399c512e124e68233323143488d8b2236d18851395b462dc13ce2444c5913022deb488dae21daca8768661e2ce89cb0a1daff8b3906694dd8890de19d731662765b88d8ee3849a8798cd90e9b9cb1ee2a6c387b0fe4cc6b93f11b3362ec9d93f2541467a9a931a2ec9d97d0fe35c9a8276665675542cc8f376694c68bb1ae3dcf315360433cc91575c43b45dad21e6c29cb2de4cc9893f63c11b33c63d851121fced5744fcb9aee15d3cc3cd5760c3144fc799fb3226147a87d36e769c3342604bb9a92fa10c479310e22cc3b9351a630a9d89511b5c4e589d91b5bc59c459312ee1dc8913161c1eec69523c4c193326e57810ebe8c9234b68d727e1923dac219d59cb09570d231ac89750fa2dc23495135624bb85ab0261c4fd991315a4d289fb062825c9c33aa1dc61d3b0af1ae5d8852bab2833c3d457a72768891661dc3f9773064cc789532ca58428cbb1ee46d7b28e2c211e4d4d32ac2d46b8ed28e1dc9d8851565dccb961236bf88d867ae64d4c303c4a31168d93b15e62c7093f13b0d319e7a95d1125a457ac25dc46d7b0f12ac35c9fafe11b5cc870d716e5d8768d627e2dd830d74dc7b82ecc31fc384aba6663ccd067841af6324ae86516eb38e10c92549a8699562ea5d84192e46c2ae679315cc1765198a1dc55c8d8da1c26186791b5845d5771672825e4cd9bf116314ba95e26a3f89a8f62ea4d57f13b21c54cf113b334a393f2665689d84d53b22421c9a96a0ed22ca3ae60cf3357b1661da4b88d9922ec224af30619e6a4931732acbb86697b5fc4d4ad2ca2549f8772c24ccc11352822840d96539668c999370d72ec678ab11b334c7))))))))
(br 80
(br 159
(k 4 8 0xc52057716a768a31e24dc73959)
(br 125
(k 3 3 0xd71ce9c8f1)
(br 99
(k 5 13 0x5549b8799262de588ca9352243cc77156324738bd314518c32726243089115e2d43c95a51c8d8b7)
(br 172
(k 6 28 0x6b9ceefa7266c4299336a10e5897f0f2384bd8972c62bc4dcb30c126a5d462aaa2dc1a67899630a4a97908d6343cd571562e6ae89bace51c8d97d)
(br 91
(k 6 27 0x16a21c57d671666b92a28c4d5550f52e4254c51372145544489a2aebf858af625c35caf18217a708e72ba1e4618ad1353dc6453323651c558cb)
(br 85
(k 5 17 0x14630c8d9730f60ec1a8cf0fa57cbf9631c22725bd3716660c78947)
(br 87
(k 7 26 0x14735c6587a8f156cb788da8228ec39810cd5a44d4690a31ee5c87ab0a1e2458e72ba1e65d45688508646ced07a9ae4a84d4ed34e64c3589a9414cc628a32721c4c30c5076a82449391ea51cc38f70e24784d48713926a47abe2664d49c98226a3347b854a8230cbb2761665547a8ed5ec35d8315d2ce58937)
(br 101
(k 7 21 0x21cd74cca32629a8910cd6443049a98a262ae84b9721da194c91762ce3844b95a1da4d55f2ee17a21c9a93e19e8d865cc29fd386684449690522444f99117230ced50456caa96617521d6316719a574c28bd5fc13e789973225889a8bd2a45d539)
(k 9 47 0x739466791b5d41848511b6ac5d4770cf7a4c08738ea58c2188dade79c3d8d31e22349d9671ea724bbab66fcb987d282634c78f32663dc3d46453926e1c4618932ba598598fe1ea624be8431864cc3b8e7322574ca96935657ca387b9853c4d70a30ad35616cbd8a90d64ecc35fc2cc8d842b2a1e67a8e09da1ae9b8ad3340ea698479862ccb783511621c9d8e72be1dcc892a19e3349c96b2ce1dc998f71ae1373b47996f26aaa86bafe254b98b33042cc498e760c1ea35ccf68c9a95522e1841488b322144429df38a674b58710f23b49d9e7266604b69cd13956c8f1731eabe8708bd2e64084790619e2364795a0ad2444316d19aca8772ee1dabf97b15b5bcaf8c311b1ee554c115f60c39c254c15a4bb0a98cd0f33ae62d3535c3355d12a19e768678d61e6398b190a19ebd89c9165bc9d8bd067a6a5698326e2ecbb98a0f535c6455b34608c0e83d08a58c2f9d72be34c3d56712a5dc348891352f42ed730f3574c188d8d730433c7b8f31ce5689c93722c33c7d13721435d8d07f2cc2cd4110e4b839c9509556c9b8449861cc3a9771375bcaf84a8ee112ae8af95b6144dc6719d2723c861b222b434c9b8e71223c4c69931ee6148d93919e4387b9371fc23d3b1551f4304389660bd5ac6797b236c788d8ad0ee314ae985112428738799ea17ab58ed5fc1ec678c30d646c9da820b346c4386b0ae33c970c11661da4797615b23c799164f8ab89f1ae6247a98f10a21ce48cd2de60cb499128e59caf8d318b5045fd1b2c433cb98e71da23cae9850a39ae6283ccf5214314a30cf57c3b4c316222c5e97207a9ae798ad26e26eb78e712e1ee5e87aa764cc21c5693e1622ae9ab0215aae87a92617a4d5790f51a64a8ca91b38a3288db421624d4c508364c3d46b8ea1ee3b84fb063045d8c32be3b4c9)))))))))
(br 79
(br 99
(k 7 33 0xad15b1e4c28830cb28d753b45d49a8ed5743b5932fa26ec786b8891443ed8d0895543b4a90b12d41ce1ceb795a4385a45895a2d46a98215b5e44085915264c5a9550d2d18448ed15c2de14d751cc224930b10f26782244a86299728ced0e615c288b528e33c2b4c12e446c44aca0f323633ca39122c46b8f13343b4c308d912ac8aa9561ae57583035ccd5556104a8cd26e76abe1e65d8788ae9353ecb70ed2c23c4c9)
(br 74
(k 9 60 0xcd1ae55cd49ab08e0e4c89332361ae61c9f97f224438551612047a8e5072aba39d7508d99ac986b4ba9333556f3362765ecbfb421aea387a866aea1549c9d539a18ccd8bb0fa14cdb9330ca3d84495567c395811615644dd991372fe51d8304d1552cc7399f32451c830f52aac48ae8e6392af8aa9f61752c2ae9550f5224770f515e3884ec7d86bad2ae92e22e0b735cd51ea25c0e87d1921ff35c728e71b4505c1161714cf8652be2aa7d9930ee0fb3258111e62441b1a3c49887a85d83955d2e489174176aa9752b29a86b8cd31a324b79171e21d498b2e31a554729350ca5a83dc7d2ae1cc2e8f50ee428269610b53d45c9222c2172ba93508926a3355d2b25e82f45545d8b71ca5c9a510a1c48d9810f23ccca99912270cac96509aae8f516ac285d96b54c4c49a88b9cabc89d8f307b35c4315515e394789912621b49a8d21ee2b26a48d15d2e4c48aab22112b285708a11c3a872aea684479791221a4c093328e5a49896117a54cab86a99a6183dc798f52a64ed3701acf74dcc32621a4419472d65948d8712b262c394b32f23c45a9560ee0f66b8b516646cd30f31222e4619da11a1aa5a4b919a784278692be1cc3e8bd1ea1aa55cd31023b455c8f0ed0f135c9b85122e54cc885319a34cb7b2e21c4e5790f51c446cae95916664828ced2b26186b9062bab08b096a4c55b0c9093354358f310208c348799721ca618ed05b9a64789baa60b346cbf9332f65842290a26e9f856d5d192668c595d50430c699561a6af8669061ee0fe739f617a2ccf11352d4ad055ccd0b33edbb19260cd495b26a26acb879a722444b93109326a5e8871972c22e8668d754c4ec9aa7e1f6428b09065e45a91b1e257c569822ba3b45758508f2d44186917a334c50f1169574798e515a2cc429ad0562dc388d28a21f662c598af2f64ecaba8215acb8aea8e1aec989ab221ea6488315d17a3e85e96a2ba6289c8f34fcb1)
(br 91
(k 8 45 0xc1aaa7b81f0ae3ccc097d02208c0e9a33223d4408c111a4c4b887328e46c28e3dce72cc6b8f11615647286b99a1e22e4a9073b3e394c285712e24c830bda8e35cb5aae1721aaacade19a2e55f0b59ae46c9b8e50e51ee5755923c584574d71726187aaf20d70d32ccb4aaa39498957594354354c90f534c850e50f523c8b0b91ae2181f5372b4266aa95932c564bb0830b5334c5059a8235cac89baae3ccb591b28e5889b8cb2d63dc3cd354fc2c2658bd18a2b4db96539e5ed53)
(br 93
(k 8 32 0x3c8b31ca244ad8fb0f72727395f17115d3dc738e5116234b90599a6439791552b26483b4d517a3246697d35234d750e71fc21c335555b43dc554fb18a3d59b0b32724ec7296d0c939c768aa9a661d8f0b31a62acaf87f0ce25cd48770e222c46cc96343345c899922c48ad89c9661a4c09871226246095d2ea5bc5598f594289554e4248f33d6604ea9ab0fe1640e8410ae3042e45fd551e4b08c91a63347d8aab1a658628a34c439c799872d61663ec7a946a0876902236554614f3282564b08bd1224c4b50f730c2727a86c5392cccf0a32a44dc4dd5d15b2e4b58f326258845ccb3764cc6789112e32471c772f6204618712c2124334c52b22c4608f71ce63d530cd16254c9a8f52be5845196b1963b53f)
(br 88
(k 9 55 0x2625a439d5d0d57bc4c5772f62b42b8851e6092ee88735a3dc5ed3715d4ec3549dad66dc4eccd9771371cc499db30610d8713173c1ca668d215d35c911355f45b45e9353143cc608608f65a89daca1ae5486b9a60c90f34ecb328eb786996b63c458574d50599ea788e52361925696f1a62364085990e2623498f1523dcd688b33c5b46091b28e5a44b9890e25747b9b539e5dc569911ce55c4dd9754c4c45b55d2a6c687a8ba8c93469b98f1f62cc9897f62c594798e3a6a6b5850bd1721e4f582536e4cc2b8c50823043e9d93327248d9ae33d9f15d60c6243bb7a116e78b6b2e6d46f5b10d56443ed3b0e551c408710fb1d4c78ad10e34cbb9ad31a3dcdc98122e3cc5496b2fa9c8738e53221f4b597b3821c4ab8f71923044388b31a276aeab21723547a8e50d34dcaf1311ce15a679470713047b8f320c5fcb586691e22c9b8d49f6af815eae9771921b4c397b1669b86995aa0879873a6ec985d49a9ea564be84910e5dc698c11f657cd28af282574cb079aba558649352825a53f)
(br 101
(k 9 56 0x155354619d936e68c159ad2366841b85105128c2e4d71553cc339390c62cc67876820ce55d45d4a31e2438fb1711e265c7db1e322e38768b23227044085c99abf8194568d528c9705985699a40b1215a34828d755e456d8113133e5bca08d52ee5fc7dad2039334238831e24782ea67829112ad9552143d4ad866afe578ad851aaa4e585022e3ccb497f1f65e461972cb8b330a33c4b93926a115552accc87898a2fe55c3298507525c298870925047d91b3d615cb785103a71c4785908a654d19ab10a1fc208f1106664348f318a3b8408d71aa504628ab35a1daa98fb1ec3956513915abe82b4189463883355526a6086088734c5ac448c51821822a95b10c2b4518872723ecbfaba0adaaa438d32d235cbfabe19aac89a9391f62bab4869a82564bd0a317f3cc43ac2135224aa8ad6342e43e9793a2654168532a667c459ad15663c6198505d6243881d3566343087f0f610c3a96f08a34c34887182204af9a33166a47d941166394ae96117a3cc9103887f10a2bc1f9c723622ca09d51025182334a30c5987d2de1140e95f0a21ec219a31a635cb298d17a262438c12c25747d9921461a6798cf2a45753f)
(br 100
(k 7 35 0x698d72d62b44d55b19e2ea8d8d695b62c46d710861aab08aa8cf23642866ade1722e89ab020f74d4b8aca16646d9911b2b64b87d90e1aeaf88d9062ac3343dd35304504a3b0e11ad0810a3dce735439d555741aaaa93717225cc89861ae5ac8daa60d73dc789d532657cd09692a61ecc098730655c409c12ba306b7ab215d5853f0fb22c3d42f97a26abc8a908d9ae3eca395d186628ed)
(br 96
(k 7 40 0x5accb96d15e1c43984b30215c4998319e146ad846b521f6d69311972f44d4d30e71a48d8f10a33b43ecc50894ec1462ba669122f4b30fb0eebe8aa99720c3ec6a4890e72e5710fb0fb1dcb50ed0ed6a4970359125486baf20f75756f09d9f639c6991b2d662c28d6d2726048b8cf2b62d4ac8c5266594cb8a917a20d610f317f2cc7d9560ed6a55f1614fc5847b8cf2142e467916166438ad)
(br 92
(k 9 44 0x504abb7619a3cc56da9574c497116a3827a8ed0e72b69b87683a07b56d531412a63fae88b0ada5c4ea97f0466d58b161554d71525c4e998308a45c679471da20c8d97b1941e66b8e766c6d47a8ed6043d4a0aca5e43b5310669aecb8ad873a6ebb833ccd4ec0f66b91b64c35d7d0599aa35c7317a26e5685fcaa95b2ca519b9362074db9893461342287b402754c09972d66fcc99333ec5742aa7b95b1d4d48b32666e4d28bd08e6b42199303a6d4c08f50f74ec6791b1dac286babe1ea574798ad2e25f4a991b0f6204549771da114970893943cc5e9933063b53510e22c574f39170c25e48d9712fa55c438470ce2a4b28bd0f725cb093b26a394c30e71da3d45684199a15a6786b9ee3944388b09b90e61b2219e3dc3cc875bc0d73ccbd99a2f43d4830f546c768c31f646816ced30630aae8f71e66c4b097d276394598bd03a21c9888d1ea33c8d9221863ec728679665586b89b99a30cc515d045aba39c67ac24ed3f)
(br 84
(k 6 22 0xa99370629e6b58cf2765699f2fe604429851e239d5b0f75bc19a67af6322488770f61aec18c30f53947d8af2be18633c870c52ac5ad3f)
(br 98
(k 5 24 0x272584ad8fb26e6a8b68bd0d73d4f10fe4c45688309a51c2a9750f13b45a85d28c728cd2e234cae8ab)
(k 9 47 0x7987b9aa2f44c4892e21eab485e88e0d71373ccad9122ca5b4bd0b32d4cd0a391b0e6754db9571eeaa89aab661435d312fa24c7d879b3e2b87985a9aa2f44492e15b2725e8d219a4dcad91b28e12c7d89109239481032eb58bd67cd720c2aa5185556d11a3942988d93b334ab9812625f55b098ad6c69710cd5042f46931e25c228ba9ee6b4cf0799ea4d4c28e52ee14648b12cf99aad89ab1e7349d9b531a68c9b8adaee1aabf9311ce3ec354e53422aa349c1155614d48971e2272c198130e2f4d6b1608da8e55cd710c33c5ad552fe4cc7d8e73025dc418bd30ab08354b31ca564c28728cd2f55d1952aa155354cd0e54ec2cd3704d17a488af2c234c2193130c1e211b394cd30c7a8e71ee3cd7b08d8bd2fe3dcbe85f08a624398812cc2cc910ca2bcc19310f71ec798711ce5047d8ce2361ee1225a9aa3b867ce0a1b2e21dcab9ae30c4b97b1ce4d45798726246c789830cbaaaac8b0a8ec98518bd1372b6479ad0f546c3988312e26ec986b8ee16cbb9cf0ce5ecab9971ce4c55306997f1e2598f72b64cc9888319e1224ccec96519e7dcb0ab2b782cd391e64387883957f2765c4419312b29b9531f65583347996619a3c47a99e39c584bd0ba67c418653263eca990a1e26a4b08ad9ea13c4b88757c0fb3548dac29f83c413c8d8f3224ee8a330e669c53026f4f29a939a5b44393f0aa9aa30c679415842357115b68433c831555d42ad9f0d764caf8394afaaae087b8b22c2be8fb30a6249c95326625c739310ba4d43bb220f50f2518f717a1c4ac8512361a57913922c7680255d2823ec788c319d2ae575350d53947686690e1a64b8852f21ca1ca7a9cd1da678575371a6c78bf85193b56d8515b1ca33d8b0c1ab64687b97a1aa1869b91b31ea986689b8f323c4315327621c5a99728e644458ed10a0a4128432ac5fcab8ed57c3553f1850c08f2ae8c316ab086693920cad))))))))))))
(br 85
(k 9 50 0x2de2dc579aa3942e4cd10221c5a9813123842beae95a5c416e69aa61a6be869b8e70458cf32de698af266634e08bd352684af9c72e24ecb09bf2fa16c489530371ad8b13b1a63887d9461eeb58728bb26eb9862caa93534ca9161594418578fb32498870a361cabc8578b0870952668a332c2bc5691b30c334518953b421c518cd31c3ec2ea9baba3d4a98519965f45e8ad1e6628768cd1ea254df97b18a4c48db2e06688f21c5c8a918aaa9611468b87a8c52c65cc7d99718e1c4649df30a2f43ed612be0745685792e2a46bcc31162443686f1262ec468b09eeb68578a319a3dcb08b72ca25c988f33041da9bb06122254438a351c3cc698e51aa45c3eccb2da6ec408c30ae8cd3066a8fb31c23c710e520c3ec930f7244358970ee4d43ed3b272304b3028c38a5c9eeaa8ae8ea6fcd49af17a7d93b1473943dccd1823d4798cb2621467691b32e0d628d170cd1ee45cb31312bac187293b5957f0cb186394554b31122443b96d12e5e43691b2726143889332e5949d82e98e3ec648452be0af4dcc393b34c608ad17a18e6a98334426a9b9bf1969f8668e523631c574569461945d4ed0ba4fccf15d1a224c2b9750d64ec2aa709f632c31cb31a645ccb8cf2c21d4c28cb8b55f41e6b4955704394bd0bd32460819561334394aeb0619ea989fada2fabc8f756451c65866aa6788c295918a5fca38cf2d628c488b91a657c60863a6a54c6596d3162349f8d127646cb1)
(br 81
(br 101
(k 9 47 0x98ace1aa5d4c918a0f54d4a09312c4314b3034a6a4882d48125c4c43b575654ce82e85f0fe64cb885e16224434875076384d28b32aa428771172b67bcb499d34e6fd7f0ed19e2c5850a09624c42ce409dac481a4a09691aa6795a06559caa9a70a2674459172e226abe83130c4d4555411410ca5fc2087534e5c4e897930a77ca998905e694b498d0cf4d4ed575675d5553666dc329693ee19c8d8333fe63c179db1351748b8988ad56ccc9852ba15a448211531a4d3878b2218420c912662cc3a8b10ee164870b51ea5488b97222e6683c48f3ec554ae8c30ed21c2c8893ee244e187736e4c4ef89cafe35ac88d731a3349a9811555c4c4862b321f4418711623c47d9a72bc1730faaa95d2d24ccaf1223ec988cd1623c441aee1521da9a84baba174488b130419e56d7515b5f42a9852f22824881e29caa66cc3282962c54dc534e084ce8a09aa304599811622629a85885e15a618a0975574998752fe2e4668fb2ee694548e12f42f4634d29353d426abe8fa3345c8c11f62a5650d511e3ecc715527218cd11670cd555591552722f4568489555747d89c96ab08608bd18a584ac85eaca644a982f34a3353f)
(br 118
(k 6 29 0xcf10a3145d82f0ca5744686312e6046a9553320ccc293b12a19e738b8afa694f385719a1c43b93315e2e439d7f)
(br 102
(k 8 38 0x1b75542ae31aaa9755ac4982f0fe4cc344bb35c9b86a8a61e67087a93b2bcbb89f8f61763d45b98b236674c997b276564bb9690da594d29a130ebe89b86a9c2458aa8cf4c44ed4730655c95324f310622435dc50c62c2378110ba67c499e509a66cb697d3123143848128e6fc3ccd126259429aba2fe5745b98319e4ccc106aaba5fd5b0d1214574ad9972fa4c468962036a82679e21613d49f87ab1e4dc689331c2a982ccd515535cb90f12f43c44198e1e2384870d52b4554c3)
(br 163
(k 6 24 0x58559554554b319f1615557515d5ec554568656248d8f328254c6cd730739f6bb8adb426dc2c5a716d2bac78b697f64445cce9732a635d9715d162638adbaa2c25e8bfb063c49f993)
(br 67
(k 6 26 0x15a6247b8f512e17ca09670ca1444591b2c264c3d8c33063043b93f16e2e43f9591123ec26eb08b9aaa2ecd1)
(br 190
(k 6 28 0x16e2c44798732e5a4c19853be604c697f2623145553526e3c49d88b1ce1e67089b98646cac9a518e2e47d939)
(br 99
(k 6 35 0x584298893545ad8d0e60acc89890f15b4738c11f669c3a8b38ee46cdf85716e5dcb99832f23249986795e64c63c7b0bd2a42f53115d1c4408831721f64d4ad)
(br 96
(k 8 46 0x4ecb5857ae6ae8c51a52d49a96d574b08653ae69c8b8c336e67ce59db3266f58909e6fc584b39121aa2ecb391e0f74dd7b16733c4dc35c7389ba7ec79b90d211c6286309e734bb9733a676c6784b62c2ba7b8aeb4a5c89baa62ce4589a9662ba584b3b021f6cb8aaa360f759da91cb55c6755b01ecb334a1bc278c52ee55cd52d61aac59d112a64cb29872d254c618f2a6e6a57509532435c831373c42b65a8e21353549d87b9f65883d9356c44d4b395760cbc86b8b55c42344d07b96a988ad97332e584479b116a55cbc9312ce54c588cf2f4548ad)
(br 97
(k 6 24 0x194d2837afe26e4797722e324b29931372bc4586b9e2649a535254c2a8750d22ecc398934e584abada1ee3887896e1ae408ab9ce2fe5489b96d2c43dcb92f24c48d941)
(br 176
(k 8 54 0x16963c5984f0ee794d29d132a5fcf193b39e684e986f09a2140f611e6c56b59c7b9a509e2dcde8532da4ec254b310a6a89b8cf7ac4dc67af62aa4497916d624c08bdaae3164b82ccf572c24835cbb19474c75027eb9a115acd764c575a70c49ae4181f93b65c2ae6796d22c554b696a1aa4dd77064aaa2dcfb15d7342cce70cf1ea2d64593b2bc1766b9520cb9ae79a3617618aaeb0a2ba254aa9a51c263454aea1b713739cb383112a1f45b88b22e3ccf702f8af3557515d5fc70d55396644bc96532e6c45a88332646c549572765c83dce719e6444a8bb1062d4448a92f265cdb9533265686353b2d611aa08c3aa6b883dcfb15a3849c8651162d4b891b15265cb29b7326734ba95311a3143695719e5e8594d12821ec3f953152254d09752041ae39d4160c55d3313b2baad959)
(br 87
(k 7 36 0x7a9ae628cc92a624df9c30d72e40684f1e26c4c68d1079a72378772d2324354574d75043186507d1695743d48d2443453b13924c56c4d55d23c56cb115b2f43cc7091b1c42b67a91b204384aca7e2ce5b85993b16e35cada6e4c43542fe9cab62b6c49bf1a21dc9895a1ae33c709fb37e61c789831626245c93564c0eead8f52764184e4799ea448fb)
(br 193
(k 4 8 0x2d64dc8d9aa5aca09651ea9f8fb)
(br 174
(k 9 45 0x5acb999b17a1ac2893939a7549a89da3676ce29532ae5543442b91e72c4dc9f92626a23d7b1672ae4fd8f0d506f59da90c514c684b495517646c739cd33c4dc62885342c297109da7e23c648bd5043dc33d670ca7d449985604342b3b127941c259893352324ec9c53b6684a99fd39a69cc698530274c9a91b28239d8b03b8b759ce48a0aaa2cc3dd8922e2ce4b9710bd604e695334e74c15cbb3ca1ec8d95718a5c85cc9a9591729bb4a2044dc695852aa78cd49410fb62c599e52a66248d8b911214c9118b0c9315651351f64ec499572d63243d84134e72ccd881236594329411222245c95322c23ca98532aa664ca9dd3f613cc59652ae74c458b734a604ac91b19233cfa8b289522440aea34a5045c87b96e604e08c513f5a4b893b0bf8dac489daae17a489171ad33c3ed6b0555944fd1b0d718a64879ada7944696207967cb493b2d6794c09893c613caa87b39e234f09710be684ca8c92365dc8b96756c5644d15520c18a344b137a604505750e6224724b93825acb695319e2ea59d5b1065c44091b0b93244295a15a564711555e435d31)
(br 94
(k 5 17 0x5999eb6aeaad9ea324b891b1266b45c8951c26947d96927e56498941)
(br 86
(k 5 17 0x2da3d4bbab6344c591b12a64cc28652a616a9b93f0ea6b4798f7)
(br 194
(k 4 10 0xa9ab6b39c72361dc3d9cf27e5fca08b3)
(br 88
(k 4 8 0x385572b269455d672365a468819e9ca6a7055b)
(br 84
(k 4 7 0xc51ea56c3a8479a246c9f8e1)
(br 160
(k 5 14 0x18d32e6a98916e0a4488b90ee6844191b27e2da78875)
(k 9 58 0x1bd234c79b70da55ce4aaa3ecf29ad634234911737c4e089a8c6a72c887d9262e6399b316e2d68d87b8f61664b859ccf1bc31ac7b862aa26a7ab365a42353b15739ce68771170469ae4787f09c8e10a64d4cb957554b50b322c354e70f77344ecc90f75cd03afe2662aa8d8c554c4ccab95312e7acec9d732212ce58e1366674e696919246dd30d51d44e4599e213335da90b57143547a957077d67554cf0ba7144999f3363c4d49530f6bd9a734207d1925ed8d4dc5b4cea621331672344b89cb6e4c4738912365a463d3b0fa2ec3896618c2b8551261d42e9a92a63843b99f336224d39372141229d8e70c519e6b9c53424dc214933ee1a27d9a70ee1ec5cc7f0ea1c4ec8e1102704988d20d12da7984696935cb9a070d766ce79b938a1a4ec8e10f303496665cd56343f8709923ec3a8e70f72d4555cd0d73c4e09a73426a49891b62c3c4c587f5dc6a58702d82399e7a9371f61d5930c90b5192174f526a4dd7505d16716e3d47b8fb316684348e12a6724ac8c52345a87738a244ea92a26a1ae4c45553533c83064a6a3d46287a9a22144589112a1bc418cf1942daa99d726a1aaceb021a21023f88f0e722ce988318d16e6786a9595cc35c6798f64cd0862b820d52b24692a2b26488dbaa2fee28ac8ea3c4c39813521dcbab4a26a46c3eaf2059a72468b51871bcba9c133623c3d4811fb6dc4e5b10e21a4e38594789aa2d5670e779c7d93b2665a46a57f08f7145fd1730226abc87daee19e328950f63248d8479c21dc3a9372a64c55b099ada244db84ecb59dd3ce1a48d16e1c4e99170d12ecd397736a54cc98b4af661cdc99b03205412865126744d89cd3d44ed5b0653c4d49d905aadade9a11064d48d8e708d2664ecc984788d2766ab222fe1b5c516d1fc5fc770b5254c087b04ab3a7089aaf21353c57518d6949887bb824dc3ab121e66349b9352b254c4d5751eeb889c8e726a56c7a8f32e454d3f))))))))))))))))))))
(br 101
(br 84
(k 6 37 0x998e50d32bcec95f2fa2d46b99a2ec3b9bf3be56cd09bd0c365c9c8712f2104628cf15a3d49a8f11f60ba588589611e25e85e90a4fc334d11920ad33c970b161460891)
(br 159
(k 7 50 0x1c2574d51ca23ce398116615e79a053aa3ec6b8c510233eca9cf1696f4c69b90862f47a96f06e5845b5650ad3341dab696a344b1999066aba588b0ae2b39b705b99b59d7f0b563cd29cd1633465acf134e2ca58cb0989346664bf9c92f273470b2615d354b4ab22bad58ac96165c1e2569692c2c8866b8a0bd395b115f3049a953)
(k 9 56 0x19e12e568348ba95d0a2194c88e12aa1742b88f32a45c3090e0cf2b5bf33212ec098b09895533c33d712b66fce198b30a2145e9913025a4b90b3314bb8429aa1ec219b72661d48d84384b95a2e433c5997a5b810e569da6385695537662c63b2631e698fb0ee189244c99531f646d6f0e111631ace07f25dcd09735c63d350e099e479c10a62dc5c8292e61f4b197d17d6cc3388b8ee644ec89a91270c59856b6a6dc2085ead226acc89ab8a2c6d69a739a20c3a91b3d44d45daba6945758113516a178cfaf216ebb8ad94115c26a6bae2272798c310e4c46996215a19e31c2dcd532a272628c7b7e2aac89c73261acb586332e34c78878b126dccc95b1ae46cc58fb2ee30cbc98159cd29310ee5bc9ab3a15b2aa7041f99d3366c4d69a11ea9c8ada6abf8638b30b399e4b9351f630c5884b87e62caeb1a1555b4588bd2baac859ca999e19e569922aa2a612e9c99319e6cd6705e5c464935356272ac999167574d3856afe12254daf15923cb79cb1f635cb198b1392c42c56b2ae5a55f0f509cace4881f4cf0f25b4972aa17a634beab22aa1ea9c9315fc4c5890b130c11e33c971e65655d058aceaf898ad210e2da6a87e1e663843992b28b895d00974e43e90e5a8c95544cd5b0d22826a8bab7e654bc96508757456d1b59c654aeb560aedb8fb18512e9a84bb4a66466581086272628d71412c42aa314b58f332a56d335a42c44e5553266845b8ad5fcd385bd672da3c4e29a7336654d99c33ce6dcd59df18e5e469935162c6879955564af13533270c998af2ba5acdd9a9135694308432de6fc5d97712215acf84bad2594598d718a62cbf8fb09a564c10f51c256443ac215e266aa8c59632b42c4d715557c2b55b1172f4384a9ae631c2c97f1413b42b5970a2304ac99a22e5b4a98adaba0d2aa8c10ba334d1)))
(br 96
(k 9 49 0xb33556d1bb6745b42bcf35a45cc8b16755c5b5930d767c58d773361a4d195337a16a1ee9b96730254c9736201e3dcbd0599e6b591b09a51c988698598af3cccd0971742bccf16319e418a9b52272ad89aae219e6a45a8af2da2444b97728e56c8d85d24c4387b9e219a768795670d13345a97b2e25dc5c8bb3622447698a1ae12e1069d9e622c738f11dac58b98ab86aae6ae87b96a24c6296f3624ccd496211b35cd499226a1391bca39ae15e9bb065e4276aa8c91da26a35d7357c6ec2ccdf97a574565552be5acd88cd1e23b45ccc50d298b2556f0ed24cb8aea1ee5cc628bd1a2548478b70d164c12e9a8112ea17a5a9662b6499812e25e4d48872d2134228a91063146485d2be5bcb38f119ab285883da6a3cc988a916e174af96715d4dc7698e04b9ee2cd5d12260c6b91b18a18e398b9962194ea9bd3526bc648b916a7d8768e09394d57d04399e3444a8cd1622cd970d71f63dce69a72b20dc5b9633626e47893b2d60945a99332e21c549792a6594678b318b4d53f0d72ae1653343dc2dccd3062f4ba8cf18658c639472b63ed5d355610be98e1165889715e6043b4673265ac48895192094af98b2fe4fc7896928e59cad)
(br 197
(br 169
(k 5 12 0x999370d522c6796d3a6594ef99712e3b49881b5393ce35c2595f2c24cd5b)
(br 203
(k 7 31 0x3cc6a99e34446cd72663ec4195b06b99e6bc998691f6cf9c10d11e24d45e95b5c4bc825ccf5cc56dc311b152b798108d8951e6604bc9a12da61469966cc8be8349ee488738cf30e63dd50b30f34ec7baf60951ca34cc2aaa1526793b17a334c50679aec985c9da1ee9b82aa7a9aa2e48dad21aa58cad88935a5c4799c33024ccb49312e63ecad09c8d72daad9621f633da72ee1da9f983)
(br 176
(k 7 36 0x2f4b534c59d8d0f561ce68b7b46224419713426543dd7d0d0ade799c53564ccd29af122167504999cb18a2f4d71af64c27659afe1aa35d8527e0a95056d13b6044cc9d92e0b55046bb062e6d383cd5d2b41a635d552ba5dd750d52144cc498ba57c7384ed5d56c574fb)
(br 178
(k 7 33 0xaa85a9eeea95b1393c5991396a4ae8ae9a950416272bb21a6bb85eb6e1e64c5ab1411eeca88daf20d756daf1ce13956dcd38a58c35ca0b0611b56cc1b4a5c4504c49522c6c887b95d0fb2baaf9631eac68a095b1ae6688d9852ba1b57d07aa76504d79922c635eaa8f75cc59c9c8cf9ee4d58f0b5ace3ed9313b2bac08adad207956d750a0ace4c56f)
(k 9 47 0x19e35c6299b06e7ac369730f35a4f296316363c4dd6f1f631a41857aee1e6eaace69cdc9a535e734e29b116a3c48b8ed1ce2ceba85ed7556c68433d391991aead8e71373ccdc9b51675f42dd733063d4789e122e604dd98d67c1aeaeafe272354679a21da1e758c7da824d56d17b26e2daad93b64459cf713726ab8873a662363ed3104ecaf3cc7d8e511734ccd85ad8d2e66b88d89d9a6b48a08d57143ec48ada1a2de8699b10d53dcb4bba1222d26b99e12a2445c8e12e6574c515d3123d4b4aea1aa738478ba1ae1f646cd11ce38435cd32627342e88d92a4986686516a1773358d2ba714e69732daea80b524c99b126fcb767c63c2d56d2ba635630af5c426e7aafa17d1b4b48d13a66345a56f614768688e2b0a2449b85d2c676ccf9712fa4c55b02ccf33346b96b392272998579ea73c3ec4ab1a1a231a5792626e32879b3619a67873b720b33346549535ee18b49a604a9a246baa16924d7126219a62866b8a26ead8df98967c11a68b7a19ab68ed30a175991854d5550f71ca764bf9d518a6f4369c51393d49d8fb26a4ccc28ed095236ad8bd30227658876b0639c9f9522aa1ee7a8d09ca2aa6b98117a45c739c52e61bf2453f26258c2bcba9a65c43dd7d0d711b15ea096219f505a70af0fb3dc628e12667149ab2226a5fd831e218a548ed19e2361f6bf85899e39c8b9712fa4c4bbab60913dcd484aab65a92e27635c6896d2664fc31476aaabc84785b4b115d12e45c953445558539a6a4bc9af1da2b4bd9732c669cbb8aaa6e23666845afe5a4b897d57c0cd34446ca09ae05d1ee7ab1212a7d841ae64c47386b8fb17239cba9e93b67143e8c537add866afa1e6bb93530aaa8ed2f2c98688d727620cd79873427043cd6d30264c2e835262384738fb26a6ec62869ade07f554950f55e446d7f0d56a4344b134e2825693f0d12de2b49fac627646ca915d60c7888d93557c3555b17a3b4c9)))))
(br 92
(br 89
(k 8 33 0x66aaa2aa7a95708b92635c1aa66aba1e6b78870aa6145acd337e55cbe8799223942666aafe36e23cb10e51ee418fb59cbc859d5d1ee9b8aa937048aaa3ec9dace1aebeb2e0e55741ea368852ee73cc894730e669575cc2c43e8830c260c628811a61ae5797d1ee4b8458e50578beaa87f2ae23c7b8f530a244bc8bd2664a8729864d4f31a65ccf696f37a4fcb18810fe5f4d297f1ca35cbc9851ce25c5858316161c7d9811862c43955d2d24d5650894c425c5798311b5a439c2b1065f4988812e245c9993726a2444387391ead95e2543548f16e1dcd39cd352604c88811472c44b8b5ab621c1fd5732e5f42c45799e2824c5650e50e5334bb0f32aa3dccba6e1ca39d7717312e5758915d12ab786a98617a12aaba6a1e65bd830cf1e66284789715e6987aad2ba8798799ea3949a9312b6548c7)
(k 9 49 0x1922349c9351523d43ec9a8f327e734d396f2e245ca9ada6143d4bd2f226e5687d8f522c768738f51daad8738f70f324c9bb2e08f2ec768f326a1ce5694727ebf8768f730c35ca386538679cd998f36e684619a33266fcd39733b67c4698853525e45e8f527e5bcaf9812e23242b9a52765ecce88b2824d43ccaf33c3cc26ab6aaa1e67a87baa61f6459170f733c618ed0b68951ec5e8b391a3d48f25c554b388711b334678f72dc3ec15ece9ae26e5a9a11221dcc29811a25b4bc8c330661cb293f2de39c4b87b95a5ecadac219a35cb58439ca3ecad9355f41ce7685b4f3334c71550d73cc439d52da57c4591719e324449632763b4ad8769860af5eda517b714215531375841aacf97f39c554bda8e5c45ed8102f9ae2ddcd0f33440fe0ae4592e7b86b8d327e6d444865302614f283b08251c4588718676cb893139a20cd39a533654caf96b2361ee7d95b10a0dc5bad216e35c7696b2b65eccd0799aa54c5e8e70d73dc9faca07f3946b89110abc872afa19a344c71394d425c1226a95e5bcafb06ae8d38cf0d53b457447afe2765b8c72ee5948b8bd88739c5ec4397d4d435c638f35ac59c9db2626e4586b91b63c4dd5f16f60c35c9c9cb2f622c9aadaab86b91b19e1ea1dc6188d2a65bc594d492a4c44298f32e1f433ca923c638baa6a19ab886bada26e9f879ac22f47d98a6244a95b2f21e4d284d2be1d49d8631162246949130e54cdc9913942ec4517565c3985eb8617a4298328e144438cd0e76dc334833621ca998be8da2343e8d12da3247b8f51e62b66783b8bd3142ae57d5d0da315691a60bb1a66a8cd0f66c47a91b1e6578af9171b92f47b91b34a314a99bd2da65c679631ea6c473a7e31cb1))
(br 203
(br 193
(k 0 0 0x0)
(br 176
(k 5 20 0x46cd735cb997d2e246cf52fe55cbd94712e4ec21ce126e236638b595a1aa6189ba7e39c7d95b)
(br 159
(k 0 0 0x0)
(br 206
(k 7 42 0x9ab0e56c9d97f35a6ecea9bd356384e089118e20cd98fb1ce71c9a84897f5647b88da6219ee188dae25e45657d2ee6044d47895a0abb5eb39bb10663c7baf631e3dc970c72aa9b87b8ee0ad23cd32cc3dd9f0fb18c2e851ccd15a15aad8911ee1dc4d5590ba67cd09775b423c4889d95a46d6f1751414dced0ad2b2c2993)
(br 191
(k 6 17 0x2b647aae51caa88d84497a6fc9508d1e43146195a37a4287aada116c98b28f733435c8d8f763c46c56c47a72b589a8b78c35653b1da18c2e977)
(br 223
(k 4 4 0x6b96b2362a4b31672b4cf)
(br 98
(k 7 25 0x4d53956c8f06699e549a735a2cc5f56709a9626a86a97a4cc64859ade2fa56d3b0d69352ccad0668ad2da3d55b21418ec88d72ce6b4ba8975cc15a2b647aaeb887a93315ab49771bd27626a6b93363c19e8db262545bc548ad3b47d937)
(k 9 43 0x17d09caea15a9a856ccf5f44d49cb4e598ad93570c5f4650e71dc2e8ed0c34cc649531ee1223dd370ed17a3349b89326654cd698e26ac08bead226abb87aa8e3440b319a59c5bcb12b44d4f52663455b0d11944cc7711b54c5bd852ee6b4799411eeb682cc9a9811ea4dc9d9712fa4c55b69434c1aaaaacec68738cf74c2d659af23ec8f2ce4c45e97123651cf19b93666d4a09ad1221ca7d87aad215ac28e12761f6be9a134a3dce095536e4cc2b97722e0fb5b4d13a6634bc8f367c3341629c94130e1f4e98f759c7d9b31672de4d57b3ea1eee2867bb2694355b516f5d4335cd0fb236e183dccf6346387aafa1dc989690fb67c554f30f35c42cdad0fb32459db72ee5e4a9aca0bd1a26a8f70b13347995726e3ec649792fa162cfab21a6c984e47a9851a2729550830b133d8911b5c43cc6711b1863ccd287d2b2c88750c669c2c4e71c21aa9a8ada662ce3b86689334c2c56908f126b1847b5a19e279d31ee19a5647b9690cd354b31f631c649ae0fb23c384ad30a3b4a9876ab62b69c85a8b135c1fcc916b1a235c7d8b32f4554ba8fb5a4335a10f569c3cd770f351c5d4b58fb2363387d9124a8344cf0cf35c7d91b25c2cec88b795b5f4c0879baa1d4e08cd1ce6dc39c8b175214395ad0835c4d09791a23dc5bd7b2ee66cb495333e0fc769930ba1dc159332b26944a9471f64dc4bae635246c11b35c244cf4e4998c72f2282f5ace23623cfb0f5262568abb8a262d28b3afa18c23dd314770c3ed6f34e4dc5acabb962cec083faee764c286baa623618d2cd671553ed650b31c95ad730f318e2b4e397907e2147b8653026acd39cd30a6b4a997d1c245cbb9351ce4dca3b760b59aaaaad22724dd7b2763b58f))))))))
(br 84
(k 9 34 0x1ea11ead8fb1e635c2547b91a26a4c47bbe21dacc9410f751c3e86189ca6a46d7315b7143b4a0af61ee488768ad60c3dcbd0950fa58845c9a9ae3cd6d15b1863cd6f06b08f2b6234d322c1f635c9516d25cc90ad23626e9c8af082504728912aa2f47b8f321407390e34c8f56c7b99e11a15b5f4bca6a0d755d831623dc2354128e5986b88f17a24cc285992e2b4831851922a656d731f660cf195f1121ee3d4bd0f320c394af16b5bc325950bd504428e292a5ec61aca19226e768ad0c32cccc9d938a734ea9471223ec3d4bd26a254c50950ad1394dc5e9ab2d633c649a71e6768b116e3ec4991b31c3dc9c89cada594d1047a3650434c2f646d5528eba9a1162774e09bd262734f28931a220c9b9660ba9d83ccf5314345651472bc568ed076a36ad856abe6689ba7e0d351cb2ade63d550b34fc51d6d2ee276578d69121ae6787f2ea1aea08798f619e5acc49c21eec0846cd75e42dc6896d5ec3cd390f71a22e89b9552442d58507925c5ec6798a276c186b8e21c2638e71f67346188515a56d61)
(br 89
(br 75
(k 7 26 0x59c9d8d5634b496322eac9831624cc3a9851ee2b435c0ae5d9555a472aba1f672c8d97a15e5745fd691eaad85a96726e3dc8f1220795fc1e5392d20da588f730c1ea2d55b3065049b95955c1e66a8e71863ec7bac226a35d7d0b51ca1acb49311ea6287a8b12042e6614ae8bd1eabf8f72dc0ecad9a611e46cc7)
(br 99
(k 8 43 0x2fa16f5cc579c92e27ecb29912626644398905e734e995937615e6195b19e6694723615ed48579aab08891732ceb7857b7615ee984dd671c4355f511b30cf293109535c4d5a70d734e1b9bd0932ee5bc268c968c4dcb739a282c684a8b5992cc96516756cb898116151c4dd593121dc688872f25f55d1d52ce604998d104a634ac8b561456d6d1f63124d4a08a0ace5a46b9473225883e9e211b574b595b1764c41b8b52663c5bf0b52443543556f60c1c2ae9a61e659c5b88f15b4d4ad)
(br 171
(k 8 31 0x204cf2fa4e4bf9b73423cc0cf674f5141574911cd5c4354710cd3443584e4368f3574ad19169c3d4aeada31a11e6aa6a16e9987888e2627386787a93556c5b9b7366754c683bafa6242c4a39aa59c5fd552d276d750e52ee10eb295d5e42da624cf2fa5bd8f0bdaea2f6b3a6e0f31ceb7b060f52b44a823c954d4b51730fe2449c9350489e21e4b104e07cde8d31a239c2598334e5b42993326e6b84a8b59ae30cb69921e623c2b5672723445a9472d23246b95526e254830911412764a9a1362122689bb34e70cbc9db3aa63c3457b18a604998aa986306be8852da5dc73867ae2b08729372c2ac8b68569ca2ceaa9351624dc629cb0ee2f4488d13065e4c69332ee56493)
(br 170
(k 9 45 0x18d1aa385ad09c9aa4a9a31ee1c230c8f1c1236458871f639c3345787739215cde97926222ce513931eea8578d73aa39d6d0fb7349ba665ac1d9f537a704e297d11619cd99a33f64c47397911e6ace68faa6e1dc1fcc9139564439691f65bcb69760712bc6a9a20571aa668e52365e53b16b15eb88a38d1ad21143cd373aa76c4588da763ec2685506a1c45857526239c728b4ad62ea9c8b0ae273c335890e521cbc96d2fa1dc68aba13b1c24e4998f51ca578fb3146345745fcd5224b78d16fc2bc7088f20c59c5d85ad6724cbd849afa678dda6a0d10d124cd51ca1aa739310e54dc39c550e54d4df88107d89e575890ee4289c8932e66ec9a9593aa10667ac61a25cc5a9b736268c324cd2363d4ea9712fa23667ab61c22b6478d10c9254a38d718a4c49a8f734c19a648890ae754345392c65bc339793720d4c897111e5944088308121424ce717331aba9351f61dc634f726219ade868b861eeb687b9ea19ae286bccd1063d46796d2ba4c58916f68c5049994731e73db716d2ba3d4c511b21c2bcd32fa4dd9911b2440892c245c499aa154cd272244df91b37a4c4798d71a65b4c48810e63d43b97126a5f44cc872dc5a585)
(k 9 52 0xd89371e646c504d5266024caf3555d0f55f56713518527e324935644d48d9020dc4d45f4e5244236489a616d1e651cd52c6644998c31f639c9b8f15a42bc354e51ea7e4ea8fb1ce2047b9a5396794b19cd38a34cb69353125a4be8ac96e4c5650ad2b224cf29cb37a6acdf9cf38e5fc618679c22cebb9b934e704588b739a724e29a53621a4d19473120d4db8f11a66441b8d12fa3064ed5b0f34dc4388126620c628f715d5b4cd1350f559c989372d44dc5a4a0ace262b1b1e2ca3844399235c708d33927dcfc9f337671cca8752ee5a41a9a72c62e6b69832de794e685eafe21c629713626249b88316a344cd28e1c4428e72f24e47d889186244999851ee5f4ad95958401b8f2aeace19a618713321248d9713567349b8ac9ca1f6684384af6345b48310e244dc8e73222d4789b12f24cc31e30d6711b39478aca2babe8f71594d4989470af1ca4dc7a9a61aa33a6c5352ba3348dab62c23448123c1412f66a8792d224c9f98f1762c279870baa39c395830c34e41b47316723cf29890a08f2c28739a626edf83e88a134b2aba6dc8b8bd1693d459cb12f221c7b8811e220c3553513b272ad859cbd2442bc244e526a60c4288b1a6154df87310632435979314234368832d239c7b8f536e3c443872a36754b08c92b45a5910f52b6504b526218356d472664a86a8e53622e66fc6cccf57433d351352dabf89ab0615d51cc5135324b88a3ab22b6674a0aca15d3cc739650ea73c998b71c2b0878ad212a5fcd71471355758f13326a3848116926a698aead663575)))))
(br 170
(k 9 52 0x35e729aa62443883192654db97b0ea334b48f32c63dc3942c2c69aa46c7a8f32ca4e4a093126a5a8689ce2365856f1355e40e5634ce88b38e7c4c98792c65ec27a0f10a79ce99af2de5dca38752ae54c8dabe564669355cc3944a9ee5d43796326a1e4665bb3222150885dad21cabd84baca70cdc9891021dc799792626c4ab96135e1d45a86b99a5c43996e1f6bb866a363d4cd8655fc2de668f717b2d43359d3ea5e4228653361dcc88872e24c49a8c31eae284b8f519a66cb59bb36e694bc84133a664c893926ade86a86b92ec784989709746c6d04b9ae5ac46cfb1ac2e67d8b72ea644bb95d40677cbd9533a66eca096f35e334df9313365c4c78f32ae2144596b5b41392d24a8d526a5b98a17646cdf84f3ce504c78e72f251c69a2e33c2555b07b92e4d57d09b96a56c739350823ecc71671ee21c698d116a654fc8bb3b2224b798f332594dc9713626b4bc9593266dcb493334a754f28f32623d4c89356144dced1330b397b4e53727656c23c893ea31aa0844b7e2f614cb707aa6ec987b90a20c35ce70bf94135cc9aca06bac26686ba36049584956241a26a8cd366724c98ed3aa63cde8c52eacc87baf20e756c344c522c1aa9b9921eeb887a8b75dcbe8fb26a11b1b418a9b9dac289a8ed31c3543455b236b793115b51c3b4648e70c93dc9a9413262dc7dada07b354d79b13123dcb69691ea3349898f28e4d57309d8e7344870b511a46ccf16b3ccaf)
(br 176
(k 7 45 0x31a4dcb389bb2630ef88f3bb2724d0875362794c289b96b2e6bf9332c65a4ea98134669cbc86931260c615750f726eae8a0bd61c256879aee5f4a388511655c9d88b98556c1e6314ba8d14dd6f11b2d66349b95b5c45d47b8cd30c3dcadaf61a6448698971e66386b8f7306738569f61e643959)
(br 173
(k 9 45 0x954d457d690c52bcdb8a9a8e6fc989a13326042891b1f65757515d2c4b186149d98ad282049b95710673cc48f13624c4589a53025a4bb96f30a46ca39631f6355752d459cb49a134a5eccc9c712e57c2e8812d64eca9ae21aa4689993545c0b14d4b391b2d258d7528e4ec46b22272ac8b39a21e23b4b1ada19123c5ec3959f2ba6941a859332ba96336e68ce09b12ae5ac9d82c4e72660bcf798710a9a89cb0a1ce1d8739675a4988cfa3675cbb89d8d119c3195937e45dbb0ab9cf1069b9bb35eb9855d373243ecafb063d46a45e9332ae70cd896716a78ca39811a246c7a87aada31c2886aad23c4b188d8e75e4b885896d2ba694d896937ecd8a39a564446cc92626b8738478e52f4638f10f12b2b696336e5dc46d7315f7645b5e315f60c8b8c91ea5a498991594c39d54d4ae87d0e25ac3c85708268cc48e10d122c3084f08e684339312e22b45749a90e116694439316642c4b6abe5cc6a46b8912e614c9715d59c46dc30d131c55d6f2765a45d48d9da0912c5bf0b39dac887683c95aca85695d34c648f515e678ba8d30579aa6388b1062ec358853766549d8e70ed1cecf9a12de5b4b588dae215a5a58909515c1aa57a2e2ea678649a2714314c1b4a3d451cd71396145b5590235392bd770d55959d0951a92bcb382e872aba2bcd7302714bb91726237ea38618ad55c30a9c8912d67249883530259c8b9472d4d08729a237a51c5cd57276c189aade2f2998ab9b158c4d5713225a418a4a9da162354f50d73257f07a95d354999592ca3449886795a6685bcc48b7b4e4ccb595a66ced96938e4ec4cd3719a5ccdf8fb2be564578f50f535d7d)
(br 163
(k 0 0 0x0)
(br 182
(k 6 29 0xa08f50b154cb98c934e5dcbc99d3062bcbf8aea7e1f6af97d1ce272ac9cb3565ec4288b38a734b78ed34a21c698ad)
(br 178
(k 6 39 0x1531f67d9412e61ae789b72e227ec69b913f334329e52f24c4e99b116a644a98f70f71767a87a9a62ba798ae992b38c70f34d4564aeb0a5a4d287db9a2b255d7d167214738d790e22cbd95f0b74ecd596f)
(k 9 41 0x1764d4788fb1575757504b91a9a9aa27e8d8b9b8a17a9882dd5d12a282b398613f2c4930f52ba27e4dc9898f32658cd8ae66282ceafae6fa87b8c793115d59caf9b13066e4b175459c4087912e0f2bfb422ce11a5bae22ae698be8f5131235910fb1221f6588e71864c48d8e11e64583e8bd2b2bc89b8f51ae3145e99216231aba95f2667749d9931e2644b58930b15f569059cb157c4793120c2c49a8589eade85a43548d2559509dace2feac87da3627edd87aad66c4399712fa6f4999316742821ce6ed6934258c419752faae8f12664d5851671412ce234b11ea4c4bab120ae9413ec8d96e45c8505fd752547284ba6a26ac89b12ae1aa394798f23c425c8d1315acde97d3121cc998be26a3682dc276479a65fc9f8a993b30c629793265f4b893118355ccd9334dc5056b22e20c648f12365685745dace46c9c8e10b26744999507639c649cb0da6acc999e18d4e45657533270cb499513b5fc575891756044e57d37a644bc8c919e5c48d96b6943c66a8e134a39cb38ad1f64c43c97d1575a44ccacae26241766ba822149f91b2d43144dcfb33a59cbf93b2d6644c996926660c8d861aae3d57b0b49351571aa629752823ecc9983262565371e22d455cf52d645ca98cf5bc16a3c4c99915049f99d34a2a65ecbf98d1e260cdf9cd2ee624aca6e22c3dcc30594cc9d99a0d71ce3cc565911025e4b89332fa24c398f11067cc5a9b132660c699574dcb396931c2769b8f30f734c870d715f17b4e4ab93b3129b8912e25e4438cd35646cea86b30633c368f319231cd09a21775ec2ece718a244c197f1161ac3e9311e67682ce394d70b3a6ebf9953521f4688e71ee1da6497919a5f4d297507daea5657b0ed31d5d26a33c988f53223ccaf))))))))))))))))))))))))))
(vacT 132))))
(vacT 129))

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1_H2

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1.H2 := by
  intro c hl hr h0 e133 e129 e132 hne hav
  exact useF (by decide) closedS (by simp [e133, e129, e132]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
