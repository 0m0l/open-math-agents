import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3


-- Credit: @bigdegenenergy

def Avoid (c : ℕ → Bool) : Prop :=
  ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
    ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b

def Inward (c : ℕ → Bool) (k : ℕ) (b : Bool) : Prop :=
  c (128 + k) = b ∧ c (150 - k) = b ∧
    ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)

def Central (c : ℕ → Bool) (i : ℕ) : Prop :=
  c (138 - i) = c (139 + i) ∧
  (∀ j : ℕ, j < i → c (138 - j) ≠ c (139 + j)) ∧
  (c (138 - i) = true → i < 2) ∧
  (c (138 - i) = false → i = 3 → c 138 ≠ c 136) ∧
  (c (138 - i) = false → i = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)


-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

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
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
private lemma and_op (x y : Nat) : Nat.land x y = x &&& y := rfl
private lemma or_op (x y : Nat) : Nat.lor x y = x ||| y := rfl

private def scanRed (d r : Nat) : Nat :=
  let x := Nat.shiftRight r d
  let y := Nat.shiftRight r (2 * d)
  Nat.lor (Nat.lor (Nat.land x y) (Nat.shiftLeft (Nat.land r y) d))
    (Nat.shiftLeft (Nat.land r x) (2 * d))

private lemma scanRed_eq {M r : Nat} (h : Nat.land r M = r) (d : Nat) :
    Nat.land (scanRed d r) M = force3 M d r := by
  change r &&& M = r at h
  have pair (x y : Nat) : (x &&& M) &&& (y &&& M) = (x &&& y) &&& M := by
    calc
      _ = ((x &&& y) &&& M) &&& M := by ac_rfl
      _ = _ := by rw [Nat.and_assoc, Nat.and_self]
  have keep (x : Nat) : r &&& (x &&& M) = r &&& x := by
    calc
      _ = (r &&& M) &&& x := by ac_rfl
      _ = _ := by rw [h]
  simp only [scanRed, force3, shR1, shL1, and_op, or_op, Nat.and_or_distrib_right, pair, keep]

private lemma gatherMask {M : Nat} {f : Nat → Nat} :
    ∀ n a, Nat.land (gatherAcc f n a) M =
      gatherAcc (fun d => Nat.land (f d) M) n (Nat.land a M)
  | 0, _ => rfl
  | n + 1, a => by
    rw [gatherAcc, gatherAcc, gatherMask]
    exact congrArg _ (Nat.and_or_distrib_right _ _ _)

private lemma keepMask {r g : Nat} (hm : Masked 279 g r) (hr : r < 2 ^ (560 * 2 ^ g)) :
    Nat.land r (tiles g (low 279)) = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (r &&& tiles g (low 279)).testBit i = r.testBit i
  rw [Nat.testBit_and]
  cases h : r.testBit i with
  | false => rfl
  | true =>
    let j := i / 560
    let x := i % 560
    have hix : 560 * j + x = i := Nat.div_add_mod i 560
    have hj : j < 2 ^ g := by
      by_contra! he
      have hlarge : 560*2^g ≤ i := by omega
      have hz := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) hlarge))
      exact Bool.noConfusion (h.symm.trans hz)
    have hx0 : x < 560 := Nat.mod_lt _ (by decide)
    have hb : AtBit j r x := by simpa [AtBit, Bit, hix] using h
    have hx : x < 279 := by
      by_contra! h
      exact hm j x hj h hx0 hb
    have he : (tiles g (low 279)).testBit i = true := by
      rw [← hix]
      exact (tile_bit g (low_lt_512 (by decide : 279 ≤ 279)) hj hx0).mpr (bit_low.mpr hx)
    simp only [he, Bool.and_self]

private def stepLite (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => scanRed d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)

private lemma stepLite_eq {M : Nat} {s : Nat × Nat}
    (hr : Nat.land s.1 M = s.1) (hb : Nat.land s.2 M = s.2) :
    stepLite M s = step M s := by
  have hf : (fun d => Nat.land (scanRed d s.1) M) = (fun d => force3 M d s.1) :=
    funext (scanRed_eq hr)
  have h₁ : Nat.land (gatherAcc (fun d => scanRed d s.1) 139 s.2) M =
      gatherAcc (fun d => force3 M d s.1) 139 s.2 := by rw [gatherMask, hb, hf]
  have h₂ : Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M =
      gatherAcc (fun d => force3 M d s.1) 139 s.2 := by
    rw [← h₁]
    simp only [and_op, Nat.and_assoc, Nat.and_self]
  simp only [stepLite, step, h₁, h₂]

private def advanceLite (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advanceLite M n (stepLite M s)

private lemma advanceLite_sound {c : Nat → Bool} {g j : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal 279 c) :
    ∀ k s, StateOk 279 g j c s → StateOk 279 g j c (advanceLite (tiles g (low 279)) k s)
  | 0, _, hs => hs
  | n + 1, s, hs => by
    rw [advanceLite, stepLite_eq (keepMask hs.2.2.1 hs.2.2.2.2.1)
      (keepMask hs.2.2.2.1 hs.2.2.2.2.2)]
    exact advanceLite_sound hj hn n _ (step_sound (by decide) hj hn hs)

private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advanceLite (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advanceLite (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advanceLite_sound hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private def readCell (table : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, bits => (0, bits)
  | fuel + 1, node, bits =>
    let entry := (table >>> (21 * node)) &&& 2097151
    if entry.testBit 20 then
      (entry &&& 511, bits)
    else
      let child := (entry >>> (if bits.testBit 0 then 10 else 0)) &&& 1023
      readCell table fuel child (bits >>> 1)

-- Reconstruct the branch code used by the kernel-checked propagation test.
private def unpack (table : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, bits => (0, 0, bits)
  | height + 1, bits =>
    if bits.testBit 0 then
      let (cell, next) := readCell table 24 0 (bits >>> 1)
      let (left, leftLen, afterLeft) := unpack table height next
      let (right, rightLen, rest) := unpack table height afterLeft
      (1 ||| (cell <<< 1) ||| (left <<< 10) ||| (right <<< (10 + leftLen)),
        10 + leftLen + rightLen, rest)
    else
      (0, 1, bits >>> 1)

private def cellTable : Nat := 0x1000b18005b20881e000ab000e380077a0480e001ca80a0180068a007fd02bfd000b03fafe2067ee0015d000cf80011c003c4fbbed000e23eafa400358f9be47e1f13f2f8400196000be7b9ed3def61fa7ae0009d0007d3d2f440011a0006b000e68007840041600017000063c2f0400038efbbc789dd3c6ee1e476cf2bb4799d93ceec40027e00198759d5800549d474cebba50006380051400278e7b9c741cd80039400170e5b94731c93a2e41ea71e000ad000a08003d4003b200120709c1386e01c46fe000886f9bd38ade4002f2000d06e9b9376dc4001b6000b66d9b58006f400210d9b65000d9800211b06bcd8b5d000b535ad61b46acdbb55000ad80065400106000650001f80006c0043e00218689a1800014004360022a6799d33ece1a066cd1b34691998007e19865cd2b2c6999534eca1a864e00151000a3322c8400294c7b1c6498d80062c00308c5b150004f8003dc001e4c3b0d000a430ac218860cc4b0463181352c01c65fe000c9000572fabe4000fe001c9000ed80084c003e4bbaed00011800429745ccbaae45e1712f2b8400100b7adc5e96d8003796c5acbdad50006a8003996859e0014d000582cab216658cb4ac5000698002e96057e0014f000e980018c00080adab4571598006e40006a001ec559558007595454cabaa4561512baa8400180a7a9c5794d800254001b0a5a950005a292a44000de0005b000f58007a14450ca2a8451941800509404fe000b24f93d28e9e14c4ecb0a75000ba800591384de001a10003980012c0005a002044c9318000640041c97a5c4c12d266961344ae0012e4a92926a9440014c93a4c4d9258003c4001fc91a450009980021c002188fa3c4811d2428e40012e00170469192368c12445e001b5000188000f11444e000664491122a8840039e00201001038000810c42c86a15000fe212844003c883a0c4390521e8240030081a0500062202804001ae001af0009c1fa7e0fe3ee001c30001d8000a8f83de001f43d8f5800150f43cc7c9e5000c11e278400148779dc3e8ed1fe761163ac9c9d45f8e98003a400134739cd000be800288e438c729c5000af8002a4000f200057000301ba6e0de36e0007a368d91be6c0e035c709ad000d28004c0d434e00134348d18005d8d033e00173000db8000bc003dc65995000fb192644000ec6398c330c5800248c430c669850005e8001c4000b05f97d000928008a400022000062e8b91765c4004445b96d0010a16a5a400420599650001c8007f8b02bc5895d00028800024000260000a2a8a980000c000005394c2a0a51565240006c519442b0a115a500bc27c5e93c3009d1824e0ce26c6a935000668006589825e0016f0005012a4a09624e0018f000c412248400362001be2388d8002408c22c479142488980017c000d04390d0003e10a4240011c419050007010240400336001921f87d8003387c1ec3f8f4220791323c40031a001a70002e800110741ce001e7000f88008740042c378dd000120da36400418358d41c0690e23407219c3a8cc1d8658004ec001dc318c5000c30c23006417e00155000458002605c16c2e8b5000bd0b22c05e15e001690007680013c00098298a5000240a2284002442789d000dd09a2605412c2a89500071800674003202388c120450922205610e00159000bf08220400066002090010107a1e40004e0001e0e8390761c03e0de000f80d835800750340ce001aa0c8318003f4003a2001fb000ee05a164000a4158540b82905e1403009e000c20982507e124002ce001c10006e042104003500f83c0881d8003ac000da000750008f8000a40044e002240581580088400028098240501102e084000840781c0600d0320601a02c0d8150009b8005580801c0480c070050460204200c3b8043a001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

def case_3_0_3_1_1 : List (Nat × Bool) := [(128, false), (129, false), (130, true), (131, false), (135, false), (136, true), (137, true), (138, false), (139, true), (140, false), (141, false), (142, false), (147, false), (148, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_1_1_closed :
    ClosedState 279 (0x600b0400000000000000000000000000000000, 0x4000000000000000000000000000000018748b00000000000000000000000000000000) :=
(br 193
(br 117
(br 160
(br 173
(pk 8 13 0x15101775511ae2b6deac14b6628b8671c8d665a496c0a2e43c65a0d80d9324f4df2df148cb3f3d5bea8b1dd8d665a498976d53ca144d164d5d7006ae9fd25b6a8a865cb5865bfaa213cd6e5fba167249829bfaa21f8adae7a8a6dbfeca5441456f535b6a972d98a28e405312e7832d9ea92834daa88bacb544a8973b67fa685cb59cb28fe5c8b9332d8c8b93fb6dea1551bc9e33d4cb35473b62785cb8bfd1498ac1e5906be2f55ab6149eb81449320b36b2c298ad51196fd6fedd04631f8d5318a47e72620cdb91c42e25791ac60a6f56232c64427fa6dd57)
(br 96
(pk 6 12 0x4f8d757840fff2db4b356ebaf9668bdc5be8343d96f717217adcdf14d8f748a4f1f472af96b340a7fedaa89ee768c6f5693d8cab79ef6c0b2beb8a65bbb53)
(br 52
(pk 6 13 0x1343f5ea62e5be321b7bcf6141fa105bdd9a63a4b6ade83417d407b3ea6326b1fa0d2e7a6278653108e1efddddd16efd2387b682b2d51)
(pk 9 22 0x5ff83f74d9ffedf13decb59aa1abe2f3096daef535996923572f805ab8f57f32c4f1fcfb5ffca490b73f9965da25d37ef2e768a4db0bb0f497edc66f9b6297c9eadf7c97613e833ecb74b90c76dc59f57132e4b19e72ba6d705a99764fe89e21a0d9945917bdbfa7f41ae9b2d512c5b54b59aaf8bc6b92c065b50429bf525940a692ca5b148650583d96f5573f4c66b46aa2f53f5eaa8b296e7ee972733e88d58d87bd97db10dd341ae20dfec91647b853badf7116e36f68b2f771fda989e13c41b25b63f0b3faae553f9b5960d771ff8ae1fac2ae5b6bff9407b587774c7732c2d2692f72edfa293dc166583dfaae7aaa26ffecfb2dd67a86af8ba2fdb74dfac27e95cfe0b36b2d9e1af6cc6a89964567d4decb9391b5248a27cc4ae6d65b1c298ae6b06db6f501bdcd6ca5cc9ba18e13a65b1dc46bf55cf629a4eeb3ea74baf19ae927b058528d0748a1b33d243836d2aa4cfa5cb5f9ab383ff66ebb0bfa3982dc526229bdeeb3dbed35317865cf5d93ea27816b7448cb34574688d7f0b834315dc232bafd848a72d58bc134fd06b5f878b25d014aedf21a72819c38d28a540b3db2e7e3da0ff7c9fd65aa3bb))))
(br 158
(pk 8 16 0x4aca2bba84bf249a2b11c8a1adee5468acb5b61cce5942b9c8c7c5a4ddab90fb63d045b2da4caf0b544fe6f9ffdacafbd35883b67cb75f50cca397b3440e7ee827b5c978b4fee27ba981cfdeed44954c855d08aea5c95da89390e2af8cd4be5ee8d9f06742192bedd961c8ca4a34aebd31fb07dbb56f1a5785eb7d09c8b4aa647e885fcb580a65657aa3ae02d5457dbed99a8d31fb25f4d1952aadd5f0ca5fdc62bdcb46853149c865d0cb97da7cc988cb46abef90cb5ea37598a753f680d8e55d96db11d12627f0533fa258e755a4a257a258ecbaa832a621fc1edb66550cbd0abe554a28d31928912895e7d0f3955f01a245363db814d1a2bd34678efdd)
(br 153
(pk 0 0 0x0)
(br 156
(pk 6 12 0x7fa50a7b6aa345601265962996b3415f474ac4f6a897adc6f8daf56d9699636c9b7710f0ae1e89190707fe33b76d19658d5ee2ba676ee48a7ab)
(br 167
(br 118
(pk 7 10 0x15d1422ca268aaefabe32319ed2298dcc32944e9aa853bf6e251167dd36b8d74535c9467a62037e36319470495c290bfbe1e7fabe5bcc996ba24def9fa8f2cfc553fd28596b99612e94fc553da648a4bc60d)
(pk 9 19 0x450b2bbecb68f15f6cff35cf6ae5c80a63f552e5e7fa2288acf2beed2ebb7a8cadd8fe65227fe4f9d5f1b62034abcb9f3f15bd4cacf05ad761fb6ff2deae76ec6def83af53696cac3c7333db6af916f236de926c52d22b83196f9ffe8ae6d9b5ea1e2bfe8a76e1405b6b76ba320dd95f7d5f4a1706845577fba65b3d8ca452d92dea22abef82ba52c557da22b85687972f8a5b1acdeaae94a2998c8a61aeae308feddb5d30cd2a282f9374ffc324a835c4e735ff4cda2beaa6d048c9f81bbaf68c864b554957c453df0f0617bdf0fc664ee8283f314535e5146ec53738ff7d5c1083cfde6228a6dbfacb0db450ea6f56533aeb3c49f16acb3ccb3eb8dfe1297f368aeddf60da23f5867dbb67d8b0c263557f2e5757a0567b83e201ecb67dbc5fbb3cc15e56bf15fba4571344e607e16dd7219b7db450526aeaf87495eacb51d17995ee074da252bbcdcc28ff4a6dcfdd96e6798d2bcccf6d715d7975d8c86d3fa292b8319036b7b6daa8abaff574791c195edc5be2928a667ce1fcda3f7f8cbf73cafbfc8abc8c9b46d068453f2abfd7971f7115feddb3de665b8866eabc4c9))
(pk 6 12 0x18ebb1c9a2f505558ddc6623365e75e46db2b583d1a937d80db29ccfdd2e59f246208f2c657929fbdb3e2b7f98dda9))))))
(br 153
(pk 8 17 0x5b802c56cb7b0fada296a2efecfa3c9f5d50d6d790ee8f7eb0ce0b0f888469d04c98ee2b5d479fd95a6b47e9fe74ae464d3588b5cfa7f2d252be7846746d5255ef32c959e57fd65cddaa4457f5bbf63c29510933b5cea41a6db0be2d9af915d475cb60aed34a2b18e57ad806d365ef9125a130b8d953eb42eb603d6914ae0aee702158e50c0de755fed15b7d6cd3659ed229ad97e24f69369be6d3fc2f2abc5beb4673cff65c13b75acdbecfe0f6c1429a4c053cbbdeeb09fc8a0525519dd229fc534ef4c199ac8ce645dba8eb8093f8c80ad2cb03ebce7b1dd35bc5ea5c614bd57974ffe7422ad3b41476ba6d5ff4601dfe39ddb7061b65837cee8965f6bb28c840d23b971914f4d3f756f77)
(br 99
(br 177
(pk 8 17 0x310a031914c12aeb25ef768c4d7eb50b9d42daa9d569ee04d30e5f744eb20b76f5659da7d6211bf589941cb2bb649ecd3692f368927de0ce2d1b02d7179d768915ad85b2b1246db62b5e57a5b0bb315c34f8b15f06d711bda3dac4953a85cfbaecf6c48ad6c32c2c17b716d1e29a26051c39a33f4ae8d0ae986d29d58143ca142ac3698b1c8afc71463da8dcc7e7f0a06ec4ca0f9d23658cadba66b5445e41566cd12c5ae14bc98eac732777)
(pk 9 18 0x5b27b489ad7172d345c19ace693be171a4b4a3d512547d947b08cea65b352b4e7cbc6516f4a41ed32401e9480c8e964b6c564f7e815b969159da2189e3352a732ce3278360ece3d762c7469db25718acd374d551a3c59c724cb4089efe3b4061952b6f199ffda8f29496f0076f922b279ccb49209a3dda4304428f185d3e03814bc41ac4d15dc6c40e49a94fea8cf82868e4d1c7b5182469a7299d29fddb24bcfd1585d3e03233f41e0a67f689264a0a238fea528f5c46397316b8d1e64cfe7ca359ab36718d17b5ef7da3c89783b8d941440a2e5cf85d2992094b66ca33b16457644f6095cc685ccfeab316e26208fa10a5942aa379b66c776d10babb503f24ea3946b6c565a491aad772577e821da9ccb44f0f96f8a05bb80ba3a7c56007597a8badb2c46570b9a113f1e5aacafed74e4e484d090cf4b9f51217c19db652e12134ac28725534fa69b6ccb25570b6b517148885d599))
(br 185
(pk 0 0 0x0)
(br 93
(br 177
(pk 7 14 0x14ced3a9556e65cae15742d0565a3da693025c9267abb5a4254c4b4eb02d2d323d7a92395caf25e6d73865b28d2e7571ad45261d6e32a69145715ff06f5622de0d1ba4cf576ba689bb240ab2e739dbaed22b1bae41777)
(pk 9 20 0xfd25b69315889d5510e61f491165d26b90aeed018e5f0daba7c06cb2e4b456a8dd0e9ae43e2e51adb4ff94a4dbb7535accb96fabdd927b112d05ddcd310c2bc90b9755487f7c5c87cd32a88a7f8ee50215d961f95c571add22d44571aa4c653a87ee88348a755479c29f4f7747865065bff4d1e3fce7bdc8860fe745a5979c5c6bc91978f35b88c524513c3bce3e0fceba41f196ca5769162d970e8f95cd7e7532a346eeddddbe15c3eed7ca7c1cf43ceb76593eec9097ce1fd442f8290e9eaade48ac6fcfbba3c13fde3f32a0d0cb93ef25eb94083667eb7a880cb9ba574939b49da6d408655a922b6940824ea5ebc915a672162c294a32a9079fd961cc7e47d734d3e24c7e03923c6d732aa2a9658aced124f64915af4521d11e7d97ba3284a64ba9a9f029b2d3cfb4c725b4bd7dfb90299daaa4a4ce4a42b2225276b4aaee4e63598caeae524aca0d0aa94c96593c2b1316ca7b1491e2b1a9970a9303c41964f6e64c94fed26ed75eaed0922b65c9ed2197f925b48adef76ae409e5f743933b5888f2673ed32fb5))
(pk 9 19 0x16f774b9f77409a60be7344b775dd5b2e49f456f57e9a2bc8adea699728f3d51ee65bd58cb7a9afcb9ddc20757eae2ddc7e377e9722bfab10e3df46eedff50e7ab2e5bee78f92145eac8460f658dc7e130b1027696cae5caef10ac1fd4a482ade49050ed7c176cb96d1e962a9fcae3f1035020176efe6d03c80b47229cfda055b2e1fa52cbd58bacb051abdc49659f8adeae9eefae08e037168c236fbf51da49a0dc2ec3e74badddb36ac0ce8c7e16274daddaa2450b1581d2ba52e2d20fc2c6e931e3158541ee9eefaecb014d033a716fb772b9b7f59604d7b8beac436fc7852e427c6e0f7eee5027eaa2e9a74ffab5d13f5c4a575c4229bbed515649e8f5c8369cdc597ab0fe6dd5c79a62785b53886e2b7d93d1e08dfa26a744756d215b831e3111feeecb24c9eb6372cb69a7c7d7b8ac8cddc52e5744eadbbb2ff4d3036edf1447eb5175e914816dd59ce3c2997b))))))
(br 183
(br 103
(br 165
(pk 8 26 0x792c7e65a7c4ceea98b19111f8e694da3ca369cc7ebc91650aa55e58dc5d90ead9a578ca034f28dfa3112de23f1cdc53a94da7a0d7f9a35f9f9b4f587ac1d4f8a19a25a252e76ff8a2674b76d6586eea6323772088526c3f19ed133aaf9b56e658fdd6cbfe8acd60a68781e3361658adea027adc1e99c521d4fb2e3d461ae7c8ccb198f5ea941ea3eba906b320aebe3222c338cc521d07e13d2f836516e72bdc1ffba77f41b061513f97c6699fde3fa276d19ef5ae46fd3ecf0bc6cf54dbf5501b96e771f77f3667b4794fbacfc1cedae36e29610d99ed9ccf5a4e9b494acefed5355ffc6247e6e3fcf73a19735b8fc49b9b8ae4e76dfd8f)
(br 167
(pk 9 14 0x9ad838f033bd417252f547d7c6d252733fb2cbd39add1bee4a8eaa5a459cd99b465a677f494fecb2e439ae414c6a21a53dcfe21b68e5f74478da40a58ad833e06cce1bb4a49bf0c894d59b453e30615fd7d80629b60e742fcb4447e947bb60d4110d720fdd106f7efd55993c902937a91135b7671e7a05cf2d7c65a41fb7f960d8bf798c85cdb3acb2f4e6e21d5ccaa32e33a16e7a1719a7ecebd7b955b63dec330789a313ca2e7f1b8fe0f7344b8ce887794367f2861772fc465c8ef5078ea55435cd180f01a1f7617119542e811183d7910e862a85d2979528324d110d85db64864376ba53d8659bbddb63c157bcd76ff89bb6fc7a98b931934874506f50d55a4eae621ce6ea551119e33a3de47bb1e93a5e31e8891ebb11c4a50242991c8c47c984b87997b7097253f6dfdcf)
(pk 8 17 0x924b468ae4b144b44501a4a176bf5b54ff8f7685ad78f7bc5323d9e689691e2dfd548224396e79f1aa597fd5508b1ecf7f9d3f56e7f21c873caa0fee792c568c04d4c7ec4a33a542e678885c17a9ad0e687cf4f85c7a3f4f47f237e8ac3a17a9f2e454b03c40f2349972924a2f783c32e94ff251a2b5b865658ad6eeba906d9dc1f6e72f5ae77cf7a86d513af7a1d19ef01a5759d63979d7388add19433df3cdd97925a2b34d6b9146e0459a0fc33a3562d1f5ae44fa51bb0d6e3210f62f7fd637fd6b71908a5b62c4693035365ea7893dea6d)))
(br 105
(br 165
(pk 8 17 0xff03344855899b6ddee83429804dc61d1f4d2665843dd79976e2f7d48a19d5949d55b1444d6b9a184391221b5429ab33d033b73aa4ee9fe7d79c523c8c5618f433aa3087463bdb8022999f4c4b15833158dedc040cbf5f4ab62b45aa0110edd1ae6aac3e535f97206937f15b1c7109852b8c40d10edc6446b77f0122b43f09a3c13a93a919fdaa26f310dfa2a8aa2621b2c36a9629430dc4c66d562886cbe3f4ee031baa4fc089afb46035bf3da55f4c65fc4487ea9a4a67f6fd97d724f3d35846cffd19aa26b251584c4f02784e6331ccbf7bcba731f977533e3e78bcc38d5f6146a91ba3edd06bf4e62537daddbf46fe3a7c4fc0529)
(br 158
(pk 9 14 0xb7142e44a520102b0193253ae7ca870d88746a9b7d74c36ed0e2aad97ee84c0d1c8711bf2efcdfa348f76618ab33d50d3f8a50c57827f6b735db0d97f9597ee8943730d2dbc4a35db7e029fdcc3f17680dd0433c7659f2eda350e19b5db420ae36ed4343dd2321c8773e294c901b25fca4a6b43ad1b06c34956ef6bb49482abb78b0c948e2030b9cd1494ba80647095399578bb494fcbbf0dced255b89f1dc8c030e254215ead05d2927c59237699dd6f976555b2fc38cd2655399290eba339d23adc0daf5be4a8e1ccaf318daf47eed65e4d485bbaa25f295877a915666dd5592907b34f6e8732ec593a245587c9ca8d4a51b5f0ce4b043fca54bb59c674496c4f91261dae73453c67bc1edfb347e254aa4f2ab325223f2a9191ef6fd2c7e922354a4cab744f789526b1dc1ef7beca903c8d07bed6c9b6dbf047e57db7eb78183bfca576e6bb548555bedcdcb5d6c98e3eeba060a83db6568c2a56b6c4454976f7b6d3cae8e32a8ba7749f95da02b9)
(br 175
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 154
(pk 3 4 0x7ea4a24fe2b)
(br 157
(pk 9 18 0x16e1eb4f64a4c38f7e90e5bc0dfa67a4dea43fee937e0d85f07a86db174a648ad523da55fd38b0bb6fd726fcc294f4dfc56279678cfb723f53551219bb63b6cb936ef4334986cc50ff280acd8e63f2846f51b928d1d9c39c188d550ba2892af6dbf76b061fceedfb76fd029bf5a2a185df2a52156ce59fcdb31a2df852feed6bf1b647794186b97ed55d37e8dd1a3499edfca2f77fbb17acf7e97a1449446f3795a2df8a1a53c1c3ebb9200abd38e14fca06e66cff94f61b9fc8d51316925dda86b067e96881a0cc3c6e460602453236150cc5296bf0cc41b246efdf949246fddd9faf7aec56cb01bf9495fa7edfa90117223a930cad24922b3429fa976866929483da03bf17665d72c30ea32c25cade2b25f4a7a61dad2c7451483241765664e89887192dbf5c80d86cf1aed123d4a59e2be98f7466b67af29f1ea6763c94ac39d36edfa65d8e768cbb2c5644fd74c562e51a14c0ba53d34611b6f12a361dda65cf70cb1cc61d6e0f254a64aaf1)
(pk 7 14 0xf69361e987b2c0f09301fca2ec714c4691c12aa322ff2b76871e56edbf731b6c3a1191376c91722b2d638925c8af972d0ee2bbdb704cb456d75eb1c5304f2b75cf2e556385cb5eeed4637e2f4aab7bfd890ebd1946954b5d519280c5a3870bb47b98264bb4d29229f1)))))))
(br 119
(br 132
(pk 8 17 0x37e21b8a30bc72bb240aa730788bb5cf2675fa2b00515eb9519b83fdc88698b68968ac732a96a28b772e727ebab20868ee76b8ed73826764c98084a4403a979c6e0300e9e557cad3a4b37dfa35493b0c6bfd8ac1357aed229b8136ebb47f07949dcaef44ddf9bbf51bdb486e2c9fc7f0d5bf32f8779cdce6a97d93af26208c1e905f68e92944125ee24322b49a5be1b9d4c4bc1baa24b54b5e4cd23e655b55b764b3754b5f7e4bcfb91be56032ebb4e23f38997daadfadf76248dcb4bc108293e7b16bbf25d6182ef2bb6e6c59924df632bb406964823b8ddb901916a24f6b)
(pk 8 16 0xa1928449c8e2f15e8d276e5fc4316efef62b05e435dc3056261dc276b61bfa0d4a937ea301f8880865fbc9d5aaa1b831ffcb5f396e934a63c6ddab2feff46336b88eac0f92f46f7934721c904abf823c4fc9cda0dcc748bdc6a4a8bf7fb97f8ff1a8ddda2749b98dc9b8866d6ac4d564063497b15acd596d8ffec3b404dfbdf726d6f8bdab23240e65eedc3181bede5b8fc2fdcb59bd4c789e06ed70ab06e0ff93dcfdefdfa8637e226ef7079387e1b93b4b6f388636cc6d77f0262f39efc5d877079cd20ed93b0c8e3db0db7b90ee896190d1803c4c9d745e736acdcd5ebb0ea46522256e4df94631fee4df894915ecb76c114b46e2b93012ef3929d70f44d358062b2f22962c0f3d7df39cf0c9f51))
(br 127
(pk 8 19 0xf78f23cc4bc7eed138b1650c724739b34bcfeedcf7d8ee952601b9bcf48edfeac406a4cc5cdbf79bb44ffa4991c27d346178cadc01e1c783c67958fd2a75a433fbbe4612a3bf5a4bf723fb6ae87ac98ad3e7a078199181eb7dad27a0baf232fac5ad696ec2898c9a7c0f2bcfd583306bb44ba233ab63fe910fdd58cc567b9e5bcfad27658d646c273229b5fe11c2105a4f756ba1e8d986de629a7a6f8145edd584c4393475d7107a6d14f4b2ced1f621b56c36fbd4f5c4445bc5e3b677721790d74dad71f24198a6864f5e6b579a98ba05ee989fe4d1c6b61bde1f2d6fb2f5d0f6d65f2e191ad2c5a2818121318bbe0997ad04df281049f50c1e99c8cbddb9e94461f85d5a8767898fc0d2916a24f)
(br 113
(br 99
(br 145
(pk 8 17 0x2de7a9973a17250795f1fadcfe3cd9409695559d95afd6e11b2f2c35c4d5543cc5ecdf1938d3a65bde46d7fbb68808c9d4080d68aa9cbf79b38d94650e1afca9ad119014f85f884a757168765f3fb763484e9a7b5289d5c4fe8cbc7063a97a2465c58e8dbe08b1dda9486018b14cca35b7a55ba34157e51fdbb65fa094399c17086ca7f465e31c2e329fdb06874f84ece339665bbe24f0298444d4386ff5f6aa06da2756285c020c389a8d01bcf8a33d48c06b71aa34196e39d2a804e85a3bb235eabed7ebca7c2fcd7edf5b91f965b91b768f312fe4fa21989a9d110aad9bdeb3b4404ea17dd8f78a637078d48de54bab)
(pk 8 14 0x4d1979fce450c2fead288133fa32fe2cb72305f17118100806f734205f1739991c84edefd179433285c870d9fcbdae817f84f805978701addafab462bef30be2232d103743315e45dfedb2605e82b16d9b88e5f63e28e497720a64354cda37edc3ed56753e655b85effab10d5336c9e91e5098c86e25a1a3797dbb032be8a3c80f83dc9ccaa4694f280c45268d4790c02e4aebb19a1b72ddcce21d193a4f3fadedcb77260239072943a9ca4cff41716094248e75136867f99c1d63c8ea73b79a293393fa672beb792f8860f4d6297511c9f43465eed))
(br 153
(pk 6 15 0x25165e1c71108240633ce1fd1becc6ed01486c064a1d19ba253fb557437ced66f8ca731917f75799309a3b88264a33cecb27a3dead26d)
(br 93
(pk 8 16 0xd7408a689f94cccda6e409783dc808f7543fa52d104f4a753fb7e6d40a284336a0400dfc9736bdda2ba5d1c8c914523119a074d93073ee6e30e80e93ee8f19150387bb12916f27b8dd10c1dc0621b2c6a76a574d020ebb917db4d75d1fcaaa9196b89e81b78cb74db92865ee74673b6c98bc819ce78c65a439c0774cbe4527b49b50273ee45e1dc3e2c252307ee436fb3688cda430472f714611874ea7bcfeb7e7dcf4d022786fb4eec5ec5b6bc914450dda3435be1d154fb2f0e1a2fe06d964f10dfe27772bba4da7c81d65a8237da6e324c7daddc586cd7f8eb2c4af900a1fa6ffb90959665daada8fe708e8cb79192ac78d671b767441b21ad138fba75f646354bc1f4ce73453adf6965f72ba8f13d29065f7f34dd7d978badd979188e43f513c2f0549e21b2eed65)
(pk 9 17 0x62bc91405fabecb22eac2adf477cb89dbbf739cefbd71964a47da3debf291b77bf5d13bf60f1bf6ef562f10d961ff5621aefa998d5a523ca1304b7622dfbb5ce356fe7da52c75df5871cbfb32b7e464eb7fae326ac36dd81567e444348a7f10c21bbb5484ccaefa8442981b2abef5606efb837f2f72e77f1cbdcb561b73995d8f0ed317d89f3ad213aaa73d586ee77127af5fdef5d65c6ab8746f508d55a22fd29738c85dcb47aec12d154b7eaf85c43b457bcea1ee45e1551c0613710a6435de9c98085fa5591c6cf9c06da3484c2907804bee86ac940243475d078b76d3184f9c099fc425e956b710dda8c03ab786f5601937108f76f94534360db29740db339a67e589af30a63694d9346a384f805f7b39d5bc94daf56fd77484a2e04bccbc6417bf8363fba324f0cac36dbd5f62dff27546fe4bb913164617cea14495314d992af3b7d584db79d960da356e6d6ec93253fb99c2a8e4c627d2f955f7a4bd037449a047399e75411ebced221955b577671e3abccfe3f6f81793d585ed58c9fd0211eac1e81935d476e4462346bd46880bf88700cab176174a2761c31596b38bd0fb95eb8bf9bee29756ba33cfd33d))))
(br 191
(pk 0 0 0x0)
(br 107
(pk 9 17 0x2e8db8c78b2fd158335bf4746335b86fa68f218873fdb85311465519f4ce6fd813686eedfcb88746562276b48943b9cb0781b2c57be3b45694cd3bf6ec2a51c0ced69e5f2f21c1b94c5665adce991aa551df91ee9822957abed96a8817e9a354f2f87f464b15bd4da23a888e1c7df4fe5b17cfb912ac7e4d32cba18a2f5b7465f3916a276d493cdf1787eef8bf7221aa3a456438bc776fd75189ef6190e507a55d178f290f6fc0d9605e4f76b8a05972e8866e4644340dbc2ebb4bdbee2e2c430ae0529b63c17a32505e8c943ff38c968af558062b179fc6edfc979e55ee57416a35d3f9962b134440e07a60fd1211a9cad0d42b09c83748a3a6cb117554319653dc9cdfe218bd1dda78b6edfeba352fa8b58f33fb66795b9e985e11e7e0fdf7db8ee5026d6589e143e24746d26d54436df13cac717c5dafdcf)
(pk 9 19 0x21de33c6cf3ceba4b4f9cdacea24a4f693682521ebadfa820e941076a214d1ee9eec38317db7ce8f1b98f5d76ba603cf183a01005746b5174d29e2c277728154d744f368563fa8fbaa416f2b3b74d165bb27b720869577a66d0f1970089485ea52af31aa6b7e71ad451b2b5b5611b2c469d54bedce2b7aa3f56e9886f70e746f739d448a027fbd948b51dca3dd310c6e5fc4f5491887c5bed647822fed2a1d45d33f455716fc56f56cd19fa375bb7c7eec18a6d4eac0d122b7ecba3a8ba6435d066ba351691d9453457512780a7c16b2e86376b7b7e9d65c6e1588e5b74d664b31f3d449edf36d4e4c2196f1fb71bff56df5d1d4e5d44fedcae85336887a4560f0e5eaea2ba21a3d2965aa611c6e4a6e93dec23a8a3c941e1accdfa0ff516546c723dfbbe75dcbfd02a981295546f9447f4fd816954c56218cb15f4f880b7f4d95fe4c536b31583dfe1d5a144cefe8ca1c5548ed16fd8aff4a42a996477f318875115a3d59264fcf))))))))
(br 198
(br 178
(br 165
(pk 8 16 0x25b3cea31dd5744e9ba71c6747825759aa8d7edf8dc2b5db1cc760a3ea71bccf3d93ed76c7eb4601686d9c0adb1dc8a4a46abdb0b5563b880b840aeb5d5b544b9370157472e75b35aa2276a257ae51bf8cb712dea8858c10e3052ac6704c61379778de1e155c5fd8ec3ee0cb370507bde7463386d1e0eb0a83cb5f88f4aeb38de3542fbfe9f8d5659fb9a5abcb9cb64a3f3fb2c2ae9acb919631dafcc79d48416bb119bfe9ac22baae805722bcc65518c7ec7dfd4f580f01543a97b8e55e5ca1a25bde8210a863552abcfe5c97783068ba7bfd2335a1ceb0dd9ecee0bd549aeb2d9eb6758ccea194676c1fb2d9bd7aaa19fa7bc361ffeb2c1f77043bb4c53)
(br 160
(pk 8 17 0x3ccc705a48e1cb143bbcf0cc8cb9da2e34757649320b22864fe05345db3e9726318c8bfaa8e0f3b3c2bfd2cf1922bda43fa7f0eb1921fd2e60d249fdda79873f07fad5724fe05b4c62c0e6aeccbfd075bcaaac36e0daeed34d18eb216bb2e4120b835d11fa10a37b50d5445f1d5aaa886dae7ad9e65ebb192485bf55d551dfb9daeeaec087f7836ab3f8241605b4c62cbb1bfc7119db247f65b6c3237f7963b763932d6d8609ac64e793a65d44dc0a16c2a33db2a327f1aed8e7f46d21b349db240cbfed6209190bfbd6699ed3faee08a7fe08e76b1c67ac72e70fe8d979231d68e575b6b601e29ede08dbba7b5c47b58908530491da166e791466b1d767473a3470485f65c3fd8b1fdad09ec47bbd7fb53)
(pk 8 20 0x745545c96d27fc5b0104b1bdfa0fa3693d9c8234792b247cf662039e12639ff113d80572cb99e8dec33f9727bc13fcea3fe4cbc66048a16d25512e4e42f2292d63a36a808167f7c723c90108de1e8cec1cf2f0b7e78ccb56c64d16b9accb97211d2896d84f663d61728e4e32a84d84c5970146ed218f68ca0d46d76d23a8c8425791c434724d300ac6d209dfb761bfb46586d77fa1f95e0c78fa41e57c93b4685751c6e9d2f2ed015da4310862c6e835537fb456f9210c0176ae5182bcc706ced482ec6e3f6311c6e8af6847bf1bf47533bfbd619054ede1e23a4b637b86517f5ed10f0418c6ff4019dda57b97fdf7698f01bb59768ce37ed65773842d77521b1167a3878b91ddae8d3ad3519b)))
(br 118
(pk 9 17 0xd6438ff00a34fb0456cb87dda5e37e06631bf232bc028963a06376b6014cecf825c87db93a0d1301f822e70c02370f8b7d53b7ad7a2f329d6b902af5c058bb940ae805659e5478bc0cc61960a1363e09721e0ba164bdd82f58bdcffa2dfac6e0066f74159706939f9a6b5dbda18aae0918e7df86ed969f050f478bddf9bdb80acb4f95ec71b9f8c71ff5a37f49c0040d141bf5ab2c24b768bc16e7dc88c7e3747857310abb26ac89c05fd1bd4e0788e22b23d3bf4cafb70d73ab763a2ec561b46700c2740d6c556631761bdf9c4556237964f5aa26e0c34af1b8d918acd342b7bd7a3f453bf5b1d043f5bca37836e06e3befd4b95e0a952deb8725a3c0ee15dfa4f5b056f8bb457adc21e4ba6f7ce837033ca153bf5b1d60c1a00149c1b0e11d0695f0e154eada36b8ff46c370c0a43ababe35caff18718ae2d2b9ae7ded15b5d1eee08dcb905732dd54c26c33e7f95e19bbc6654709e08df0ea21e0ee4bc7046475ef2582a761c7bc2aaf5eadefc2395e3715e374aeec14fc1a33a2edbf465718cd76154e98e1dc58dc9fd9b)
(br 153
(br 165
(pk 8 15 0x389fc2922db9b987f4963c1e47b760a0f6bb376ed982b3587f50e0c55a9bbabc9987f015e4170fd3eb067f4947bb3d68291ba6397f3a68fbad305b4bcf98a2df99db9fd8ec202bc828650a01cf229c47b612d5eae9bc782bf0e26eb6787865fbacf1173bf80bd55d357adb6cffde9ad8e9abeaae236c4cd669f1c8ae3390e57ba66db3f59c6f17777711766d61f8c3c0a97bef8e97aa1af2c73b86d95f6f75436388db701318793c03eedbaf26300ba6f367b1cc7e2c3fa097199e53d8add6cf0ae7edc43994f64ab144c0127b7704fb7ba1e30b6de6d6601b731b9ff453c1)
(br 160
(pk 9 18 0x5bd6570463e3705cf60bf5aa6991a57f4f89ed5f1c8d995ed25b0974a2744af057f707d2ed783b6633482cb5ae2b906f1e39f5c625dae2b097dbc114cdb31b14504ddb6c115e8e3dd6f2dc9a77f7ac4757fd43b5cea6bf13c0657b6cfecbc934c1dd1bf52462f59adfa9218b557d669b2f9e84265c38c31610a491c0f9bb711dfee3087559d2fd60e82bd1a3b05fb244d34d8f4ee92475cf6d997235445b6b9a665d5179434cf63dfd38b1ea1cb6d7eb32847e67f65d51df8b669959acbc98f82a89a608512c46797e65dd46577f48d33dd62985f191b91c96336c62d55d6d99792698633a7ca5a0b12e17dd5266d05f029ad3db5c133a2ac9f5812c76db2ffa248ab26c76dfee0ebb016f24d9db25aebcb13aadd5f5d168a67b6db1ff425426b11cfee78c67f65d5102f9ee29b6ff42aa8e0fb446fe80c1e469b15968b7eb493acca92cfc114fa7fe08e7f5e5c5186575aedb11fd922b1aa875d465dd7312744483796daa1f0558c5761d1c9e992cdb4d98c8ae9d441a692f6ed26b22aa3b63f8af74b75c45693f9885c1e7)
(br 158
(pk 7 18 0x63af36e550f6af2b63ac3f06dd6894453595d9ad08cded1552e0a4de92609cebda926b34c4ea864732faf511a683c70ed70fb709a874ba2416d6c50aa5e853b7d35ed25d278374c617a135d0fc14917b820dae88c965f9c0b9da6b67b1c65cebb2456169da029f31cea321963a1d6e7b9d6cbd63b3caa4a57e0f1)
(pk 9 20 0x1141182cf60ab68a698baeb3dfe6ecc63db3a63cf3eae9fcd6698056bf639adfd75aed12fd8f000f97f975e51a3d6c6bd7e9ad056e9865d348b82a8b3d25b45db8fc61c62ee0a4dd669819b7dbb082f7657a603782130b92faea28e1e042c6454934d5121d2acd3758c8eecaf4c3ceb496684cd6e771229a6a88cf0f7102e1ee3d6019cd16bb6fc26e70f719269f4edd3a8d1e5d4fa1c4fad40e791411bca0f6355d8c4173c8b255107b49899bc44b595145b78f371ed5a17017ffadce75c904bf5e09a6491a6649d5bb8b37ae3dda63a49ef2591d03c92ba144b7b8b66efe742beaf175d1896d8aa18c6ec92d933fc65c42e34f598b465fe06dbf177fbcc45892c571169c9809b6f905ef1118b1bb69a588c96b79bcee79142e8e31103325dbee2d110dbdd28814d3712d73995db133acf2389f6dd671e2491d7b5eed662bb8b9d764f0402c456d9e69a3c2f96f1140de31624b183edce279575ef15eb746d723bd3fd9b0f6ade1dcb9adae8c38dbd2e47e992c568f60860dbbf75c928c6f740c7776e379bc2dba6bcb5edded469d125ed62bc9ec0f9d0ee09e9fe9fa6ef4d3d8f7ad4909b37daedeb1d3478dfadaf5101))))
(br 158
(br 117
(pk 9 19 0xadb6d766b498393b4b693148942d889562c14cb4ca93f78514344a482897545b6936536c1f866ba35dab913e567b1967d3598cd17f1c86b10cc67458ea196f4d3f91d95882b66886dbaf9ae1d287e4ab0c8757eb22be41a884a56db5c978758781eb9b715e0799710fe35ba4ef443a52e47e659ec8e7f2f01e144fa337ba1cb93ca4695f101025dc529f009c8bceaf65a950b44d6e01a1816cd1780475e382d0d1d45307f658580456f60b5f1b76e6b159b6dd9ac1595724e638c52b61e9ae0cb7af8afc94b666ee8e9508ef7b2e48e25639e34af0661e1514c5edb9581f5171d34970669f4901927da0fe1633e72deafa7c07274d65c99c48d65caf0e8af4276e1547e427457a130b7b43c376250bd76c7390091a12f8bd7ba14825d91f4d3bb580f4f9e52b0261ed08534a5782993ffa2c50d81e554684dcef79ac14dce133bab855019076c3772bc64fe9f572ed5f02999a7fe56593dd)
(br 126
(pk 7 11 0x4ee8cb3dad5f228d53f04c8f75b90b807ac1304c9cc63f22b4c16e8c6f71dd1ff9c26d6721f80eb9bf2df6e2f003bf46008f45b91ab96e8923ac93ed83f932522bd71b8adad9adc9a2af8bc8b862bc267f6fdbb89c7fd6b9)
(pk 9 18 0x62d052703d0691c8c4f9ee21dafe38af4ca8c87375d3d05ebde7205b93fb89922b597502dc9fdce252ddb55ce45409916e09316aa3b9dc405960a07cc4bdc42f02f7146f947dda62039e0cbb7992bc264ad7611cc84d3ae221a52689da452dc876fdb90be170d8183734bdbd0cdd83d1a3edfbb57a020bd724562e3ba3f11dc42ea30eef786c7eb2d75ae71f80813d5050ca446e0b055a7b2707e5e6886ab7d11ddb1d6b663f03067885cca5beecac0906acd1b4568fc5e171fd6e3792ed016ee81015fc5e3f27cf0283fce83e7c31472d4f99ba68943314e81b9da4beef4d0b7ddad23b662d76fb46ec66b42d63c45f85cf6472180833ba2dd8eb404291f9ec149fad6c311fcb57bce08e9711e75d32d6afb345e0b45f269d24d19bab20f48abd46e76b88c90869d4a02056678893ed69a6b24d7d87741fdba86895d272f40692471277a476dae316b7eaf46f8c7e18f10bed996918adda03d6b9)))
(br 113
(br 171
(br 157
(pk 8 17 0xd16bbeb738523d3374c35596d675e78bd84325517a970079956bd59d4b956dc4714e4d88943b92950dc5a53676b58ae0eac5bddbf12973a6da5ac9bcf62ca04637937cbd675852f2ac9557d1889ad1bd31ba52c5316498c8532bd7957d8ed298ba5fad847ae729773b4b2f43871fdce6aabf288a5f8c6711eedd21967680f559e129c55ca2f7b5865ceec35266b92fa307ebb03239de349abea1a6e62cd51cae349abebd4dca25b96ee29496eedddfb44a5263934b2c05de5d77d60252923b2e431c42b360f1f853e98f84df4d1b5d1e106cdb1fa6d62973221def19b7ebdc341e3c62f955b7d6b9)
(pk 8 17 0x13acf60d7cd70e0177f23a34783f3c7c0f51c9a3d82b90fdf6c39955f0fb5d863ed4663b8b4a8232d98e2477da238d107db8c2ed23fb4af11f5da318d2e6bf1904b5995ce3ed875d03f5dfef587bf58caeb9e1ccb821147d576653dd72bb1e047de321b6e1e1bc66529458e4343dc6dd1a74b713a23f1adf8fe823b704bdcaf3ca06fd21dd6621f5d0f837a736b383083ef364d80c8e8d2b9961761b70f0275f63988c85c0b726260675abe254876fc261565b115ef4daf36550cf9b0b81836cba536e8c67e384d85827b8f18f5bb04d7223add3ae39e30888bc8e26c765d1bb472eb759c5ec4615baf518a1b8957ac8fd3871911acedb32c5ee2555eb48f8a643))
(br 117
(pk 7 12 0x2e42ee1807d65c879ef1e3df6f1acda586dc57e7dd323a361ffd66d23beffb367117b6d6e431b66b1cb136d1a57358e7543ac725c8255fb10f4c757fc5e7ba4cc69f07996619969f4716f15574bf5fb1628f7ad3f2607a37a7fb7777)
(br 105
(pk 8 17 0x45c22a85ceddcb5575fe35f8d0b1b97d53da6a8b617cd7e8d1e427c6c576b1f091262188fb760a6ae2a7c62b62e713f51e469d07af5c58c2558b147bd3ba00d8b6f610d889461ef4d3aa5e1f72643103713756ab156e01455f8183db515ed10e8a63d3c22f214949a58a9d7edbc6d52e756ab14a09da460f0a36199bf19855656c5c8ce336143a863163c9eddaf8b900cae2fb5423875b1ed870a4d61b5d3555ff4487028256c5bd186c1e7a2280ab450a4c6be8f231f69fada237b83d72144afbf0ea6d1b6eda4620ab6ba2fff367ba4c0670f95f36315d033f5decc289e5695c73ae9c39158b56acc0a850ed5b854a9a4457f31a6f5526050eb79096963bfff38ee777)
(pk 9 16 0x41acb297297036bb4a390683cea465b8fd72b3ae996ffd35d7f59ccb6907b2fce768d57f313aee4268110c5c6cb1f92972bcaf45cb2f62e513a676fbc13f6a04bca5c97c57113a83bce453b4ba5d1e86fa736218c318a52a1b4d3b788e77281320bcb15dddc5eafb2cddc5eaf8ddd183c6e2f9d65c311ce896fd8b0abe818747d306d1adb0bc4549aeeeeafb9d9612ad73ce0c68e8351cd95f81e987f31a3619c604cad55d739b417185df8bc95751791fa6f07b3ceff5526bbbbb2e7a06d3ad701ee28dafd39b32c22471a3c09b44ea3512b92298b0d74df86fa462d7e7658d5d560b976a39d17689697b9b597dddaffc0c42e09fb49518fda51caa0fc2e3eed3a9292f00fb839b052dd2e896205f2dbcd12c60472a1990bc1c6d208f123f04b5dadb839b6208def019956de609a095b498bb5e6c44ad82ac4eadb8363bb85ffcf))))
(br 173
(pk 9 17 0x17970771a861bb72461943deedc8533559741675470be14f0fa7bb988bc232e337e3d7ba412bfc7866fcdf7747ae432bbe9a97116ae18283f370bbd31b712b88e1bde0b366d25320ea3214c6e9feaa218d1ae4e9959482571bae4368731056b2d85cf4c29c98b65a1b0d7aa6bae7a6a8cdff869f741a3707b5918d71b8ed8f6b50d723d0d95101f6e4676bf573360214ba33680c9180d75fa301199b062b22ab2cbddaea3f5526079fdb63f250fc37eaf6d191f9f49755438f0aa8a1cf711e7e0f3736c3f76c8959438f18056cd7d34649855c9387e328e2cf18e55c577d5477700833bb02db68dddc8d4db09b6ea1f0c136936811eeaf24dddc5f86058fe5ef7db26c716ddd72ba1e14d06ebb5894eafd03d941560f4537e80f5bcbb7eabdd04d2bc725bbb50c4498fe9d1ba7fddc19a4d432b9949629b6b2c76812ff187bdc8e565741a0fe4ff40ee32c36e570f4484a1f06863710f798fdb7fa4e36d720a66d195a12e0d677db7f3189cda33abbb85c1)
(pk 9 19 0x8caffe1d117d34aef309b88864566b0991145ea318dc41ffa7ec78bf5972c135cd814d1b6c07ba9a58fe8c6b9095bc8fc55197b7f5b79e6b04b9ac3cb903cb9db0fdb61b32a25864503d1ac7f707770522318672d4affabe329b1ffe8148da57ad2b8af68fe878c23bd1f80caf468bb3d5cf58bd6d1f8ff2b5c87ffa8d8f0ee309ef6def0f7101a351e06caf5bfa7fc12702294a4d4ba7cc954162b67b5cd30f6ba0a57ff816082d09f4c0c3a7d6d75ac109878b6357767b0ff595c5319e2d0f0ff58eb458f2bee5fa026d3a674dada5faaf9d36b8acb66b693af59d30ae95199acaa1f820fe4c57fed5443f6098ffaa89a68a555aa28348cb7a7fedceee00f6d816d95ffa8347e1b974f61f85fd5440306694bf41ef6cfe98afac74cfd6122cf10d695d3e1b5c5effd0a2b6987f5d650acdd3332b1d9e022be19a55ed260a8ab61ff772d001a5c5719cda655d1b497715c6711a65d6621a7db78ab8de1fb8b09c6e9b7e341a1e1bba55c686d5697702578fbcee9f32ba6db3ca1b234da1f6f24d6b59fe87bcafbbd523407ed89929717b03c7e3dedb4699a865a654f8ac1e5dbf6e8a7824ecb)))))))
(br 173
(br 165
(br 119
(pk 8 16 0xcb6e827a3f9bf00de92c6408becb2e0da6806dcbb127ed60596fdacdd1b527d83c4b4683e6f2b9aa7a75c516d2e1d4c6f33fabcd340fb7d35d13a819de77a366d3755e67f5561443878bb6bc1230d60f37608fb6b5483d827e2dcfe062ce478cf518ff6ea200aa48dfaf707a4b713705df928ba2c92c480b8a6b12d0ee0f7e8a2a3bf162c3a23d4d328e0c2929946bc15446f01a2904c06f42eb59bb05faa918c65bb864f735a341efbc1d50a7ecb865f7078d5822b07244d62d8cec5bedfe2dbeedc3dfd47d3)
(br 117
(pk 8 15 0x1d7e29a012e30085f31bfc6c1365aa419c57aaae13c647e2b87840d2e3d5fd0a286abb6ac156bb7182bf555cddb28a42c0a0ca4a1ef75716c78db617540a012da2b2fd5583c6570b3a8676efd0f5e8fcb60d936896d2565d53f8f51598db63babc7e3bbccc61f8727774c5216ca19a1daa65f3d21c4f084c67e2b0caaf4684f6cfd2bc36278ebf879658a6af7463a3f7cafbb72d3d58ccb5e87f53ab00ff4d2ed1f7a39dc67509a515e3f7f0b8a04d5c16e26d3a86354d9579549af54b6074ee37157bccd6ca165c6135e8527501f47778a269acbaa3a9a1ed35ee7f79b2fab96ee8f79958426d5bd1f894da752b87864bd714a07b6fe85a5c0b1d35ebe3448a41f44cafb5732f8f6e9793186d6ea18ceac5715c3c7a3f0a4d)
(pk 8 18 0x1d332cfa0b11bf4fa0b4a25cdb5917a0ad95b4ebbf1363f119964a29650fc64048eec15eb6b20e5c4b99a971cd641e26b28a478cfb750e32c8f3c63259d7a020b06c2119f50fd74659727ab1068cabc5c6e6132d658ad7a2354d26cb81e9d34d505e6a9af22b05b2d6db601ee6df79b428957b6c3ab9a256ed0b77465eb68fcbd191feed5320681d495cd5fb6635b8fcca6db8d267a15fe6cd69a03daa1b576d9936b2ff449b7e3c69d6d9b93a9307a9357b6fec785)))
(br 153
(br 158
(pk 7 14 0x2eb2b7e0b51d2e14167525087457f49ae8c82bee8c9bbec7f5e86a0f1b91dcd186e95acba06484c7433f95343d5e5dae61bb0babc676480a1f32878e2df893f8bb261f2535a32eb7c531748d5e016fb2c91ff4d253a82ae8c86c1319abb9d6fadb2c1c87f0b66abc27b693a8809b12d8cc1529946d85a26a27f3773faf47f49aa4cb448c4cb6b57ddc1)
(pk 9 16 0x1518f2316ce6b702988070551176dc26d56ab02ff7ec14b782af0f1184751055d47eba1c5d16ef78791b68cfaad8ba752e82db879db837a5b9fa8d3adfa3c4439757dd5475c11dfbf63315dd2dbd707a6066755ebc9d57a35b7d7af76d043cab373b4db3a18a39746e9d76878e0d8c6dd776fea571261e21eeb54d7f60b822e312e1bba07ce9f6f8d6f0374b98c66dd129d712e997f51f4e4cd864298cb1fc89057e790a6ca29bbd3046d6d6635db7bba75105d74380f0aba07ed87dea0cbaa8c329d4525a57a1c66ef4d6c7fb7db42bc72f5769eefedf7eedaa203dfa7fbaa8f4c19ea9afc95438d4241b769f57e95e1c95e6a8e452d226ebdd1aa5a14725b867a7d4af6d14f04462e9c8d8d7606707dbb7c9dd2da2ce46651952ec462393f8f8dc0cb5b5998dc6f549865cb9fda5b6eb2c0e797d53d47263ba2dda7d4cb6dc11fc870f90e8d01b4445185d9ae8e336fa742de1d1b5e55a1a196de87136478732a31b0e4b69343a8662aab0fb0d190caea3e2fa60e639b4497dae8c128e08d1512d263f8c6afe0533ab7a25a4af1fd193beabcbb4623d6a982f798c2feb2f2777))
(br 117
(br 158
(pk 8 14 0xb8d8cd6df00a5498ca870796c2ba5922971c8fb638379d52863fb228adbba885b13f82d714a7f636ee1d5f69526c53fa282d0ffb0fa4d2d16d2fef321410ffa34bb587dabcfc1ffd8e6cb12bb2fa262ebf49d364c2d2f6b39ba2f5246309fdaa22f0d657fb6bc4b95b62b15e017d8e6e371a975d168d63d2b9c82b6dbf120bcd613fb1ae720165dc742cabd2b6b8047263468bd25b6359fcc62f1943807ecaf76858bbd2b6d83df786b9)
(br 160
(pk 8 17 0x9a57ba94caf6fbfc8a0f6e85a1cfe8d07f72e5558288b320db8d453178c764123dd3ea1cba5db7cdaaf4ab1a87b4fa81947b7715513915c5e3e5577aba775513c7b60bb268da350f74da572e8caa257db19b54b905eb922b570c697065b74575cebb5831bc934fe628afdf499acc6b908d079fb4b7c37faf78ac0f6934fa92625ff4536d0a1c9d33245179b472eb3eec4d328120bbbb1bc10dc3bad5a3990e32dcb75788a6b3f6fb6879fc3567e6b5e5b62f057f7e83e0d658c5136b142ba65c9fcd615dfcf95ffbeba6bdb032e571571b575fe62570f359fc5735c1acb03901bc1e871b03c29aeb6fac9)
(pk 9 17 0x19b74b95e4c40fd94c6ea86bc8d6b93905307bdc5ed234d345fe4559e4c025bf6151732d5d193c601db18bbb0c5bc9882ac1eb993499f4ea575e4ff8a3fad711374d0a15dfc95741f87e2f7f83575cbee67aa50fa2936ed74530b191bee29465743c49dd2d051917feb2cf516e8ea8ae8bd06864ea4a09e21d37bf4295fea89f87d48aedb7984ae28991e8aef518deef54a5bae575cc1f6e99f997453ae2974c49b7a134cbfc418da38abc9897c9d59fa0ae3326456fc91257adf457f89a321e7f24cfd3face2b21af345115e67fbce4121bea29dbbdc0cc9b8362e9a1978a8a32f7cfdb4dd864af74175cadf5780474f1d136dc3c1caf7578bb3287bb7d45615c5f2601fb09362752dfb15b0dea4aa676a81e76b66d51979dd6b2e831dd2b8ae3d873287faaa28f0ae323d79dd1f0343e8bca50f875215ee86d0ff52e4628475b4025caec39ac1b756bb26362ffb71925c62aac4d623d03726cd573221ef40cad22bca87fb479cc7bc3ff57272cd359a2b6fbd5ae1e49b7c0f1b2bfeb6859b)))
(br 205
(pk 0 0 0x0)
(br 171
(pk 9 17 0x5e9acee30fc5aa8825facb2311d5bfc2a2e9efccc545fd6ea96915a6c506a24f3b51eca1d35aa96d91ee5363ed61ceb235db7d26e67a6239988fd96255db84d7a13a94c385f9561b7d897f505bbf68663274bf4cc95e6c1a26bb75ecd89e1c8951eaca46ddb5eaa1dfc4e8fa1c34b2d7ae9eaa1dad2ee40dbed3ad24a25fd47e3edfda63c4ebf89d1f19a51965c470bb49a1232b9dd0e26be50747c45dfbf83e64f423238f4ae9d47cd9cc7e39888cbfb4c9eae49a5fa4a4b15918c3445fedf7f1965a6ced2749e193f8b57a5bc12f74ebf8ac7f23a369d5c9ad95232e1ea3edc44b649d4b55bf48ef454515be1151b2ee6032ed931bc38dcb7bbf48ebd1aefbb70b8e4db95e5a8dfbd3007e9b6e35233747d466c5b8bb229688fb72dc6a7fd30d48cb543a8b588717c6b8dee33fad936dee46d91d5e3f37ca188b28e67f69a8c23736e5aeed65c9eb9)
(br 177
(pk 8 16 0x8f3692b83dd8caa45c67f735ec947959c5ea3db6e9efc94ae417c5e572f50a6e60bcb2c66cf6edb2674cda8f0fd7b860b0eb3a36a763c2823a3e99ccb5515c821cf4afbf5c9247e6d2e57aa8b107e36bd39ea96b5802ba2fb0d96dae7ee9a4c7bd48c5e412c5ab2d2e4cc9cd80a0fc2b2dab2325ba7fa37faa0e89ae98b75e77e0abd5c954474dfa8c6e57055c9ae18c57bf36b2a672bf0559bf1c8c95fb132a6cc676efcae8d15b5c47246eb9056b2d8b612757a6b0bafcd11c88959d8de4b4c889621164af21565a39140341fb1658ad6db44974d972dae64f77)
(pk 8 16 0x3a224395c932275076495174d25aa22b90523c47dd6abd57ab8c2971bad55e48bd31105c37bce9b7d4b82b8ba67e0afb5c6956bd3a935ef115c9eabd113a83a717da745bd6e9d0ef4cae94c99b029182dfd1a5d729222618bb094b987c96491bed9661929117bdb7512781edb1941d252dfd496f3280b4a6d1fdc8641fd447cea1f18d80caf7076e657657e29bbbb88a1f3a8cb0be750b463733fa893cda2de453ab2c2b8a47e35059147e8b2914963e2315ccb3f74eed4777d7311784abcbccae7531dcae9c18c87e6aae8fdcd964f063baacb7f04a8a4afcae1d0a6b54afae2fba33bbc90e62f17a1fc82b5209da59496edcc5ecb93d6e8f6974cda078ac07db9fc7ef7279e98bc57ba7ae74dd4d58b0fb5da649bf179beeeb939)))))))
(br 153
(br 166
(br 116
(pk 9 20 0x3141e64dd15645cc6270ae05c02273befdef1d747b08dd5ef6f8475bdd3dabf5787d0b853a92defbc8787162eff620c60de36b79c5b14daae3de4d3a755bba024d7edf172b85923a8f95d442ac8d40bf580d0c216f95c8c2d0babd9bbb00af16362e220780bfe4b105e3a5e4edce6f6b344e9dbc824f791d3a09f8c0bde4af0e88d45de6ff1193063ff39de412f8e74f7efb11695d4bb88651c085267564160b828f2fbe5368f47fefd122212ef79cd32a5cb42e24ffcb54b85d188db588b49d6feee17dd5a79e4535c0abca7c4d6bb59e7a0433488f73dbe89a22dd85327fb6aeb4c6d00bad741976b8cec98f3ac02bca13b1d6bb8eed5e317f9d4db790f029d426b14936edc5f5b59b15c79e0eaf7ebbacf63857ba0327040c637241e5a2e016082e0039fd6c163bb017acb5cd792623593ba03623251b3d94113246175d7dbded71dda7d3)
(br 152
(pk 8 15 0x1e8e755d31dfe1e62ef6ea0b9e57c0205118ef40a016ed77d43c1ed5b0e89a182e7f581f0102b146447baff3a9fe175dfb03d4fb18bfba1737eb0eb728d58688fd9d63231ebe75170086575d97e25df61bba1feb2443de5c1aaad20a37c6092b88c2dbda8cfbfe1f00cab0f0af0f96487052da4dbfe3d7526983992ef535e7ae9945d6b4ebda4533ccc90ca4bda735d69c79f657b89d58aa5c7bc4293fee24907b8b01eb0f55bbd47847f506fee4ddc1)
(br 104
(pk 8 13 0x810f9adaea89d6e352479d66d5b49c76ec14058f159b5516b8b2f5352a4875b050b205795e83215bf3ace6ba4ee59163dea0f19fbb31c2ebca059e01df9952bc8acf133ac1e451947943cf02fea2722b3c1453f0256b60caeed60d4bbca0f177eca5c663d6fd0d10b184c1700a2c9b710fd63a9bbeb5b7b199ac444ecd4f9887c163c2d0a0dadceab79e048f5a5c40a2e040df5b74ea3eec989)
(pk 9 16 0x549cca88e612df127d5d35458f5db962b874f5daa58eeaa201063f52bee80551a1bfd94631584d538e3ff04b63d1dc43c8d84d19d6f7c7d335cb60b52161b5d79e5d759aa7375807b0636baef3ea3ac239b45c93bac65d0fba06b964c360a35d77eb24bd4f8ccc58ecf05758bd57cc6efd80243becc637f34b77b77d70400d2e9458addb342673158266deb72ea27282d4b9d4c50ea8994d30cfddf5aa26534f78c4c75898c17282cca037b00d29715bd6eb7fbe4915e6ffa8d61f6bd2e2395dd6fc26a8a1bd3b70f12ee2bdbbb3c84b274c45aff60564d52a8887ba17e98455ad35d8b9d674f5d9a6a8aa6e974c5fe5acf34d5232a8b9b189f172d1cffcf6a5dd5101136ee1e2de68b3c8a1ab1c426303726d7678287fac9158794b1806865d0af5d8c842c61327c9fac8a0786c098b9689c03d83196f3eab601ee5bd1931bd5c4657d8afba689eaba94405c648260133c3dc56cd3e9dba3))))
(br 160
(br 175
(br 113
(pk 8 16 0xe9bd4cb89e11a7dea97d6f39196367ed6ab179f9481d199fcc5e60650e1dae5f95c32d5efd7a9d6465514c6c32579cb6598deada0e5cdb313cfec262f365e4c31a08934eab86ff43edb0945e53df51ad3a1b126e571fd65997d221f6ccb7aa7c1e34bdfd4ae468cd12cb47309ca21448d44f0a6e5206b6ed3ea8d2b96e0f3f995961cbcda42995edfdb2ec03d85abd603e4c36cb5746b6ff704c537675716ae2fc1265f86ff4697559cf98e83c5bf063621f500fc77d5fb8235c668e9d13cea23695784f449fa8f28b2eed)
(pk 8 18 0x4982d1d6e2bbaf04ed1b8cb82c3dbb7ac7713bd7f1968d33a4ff5bd56cf8dfe57d4469a723b5fa157b83e35a40f32cd607bdced0a2af11bfacd15a25bef70afb7313a2cd46955be4f1948917e396b7b5eaede0f076c49a3bdedb07757d25ad70e507ab857f7955126f89aaf8dcf8abaf5f6f8b2d26d4a6393d8cc4fc383c67d62beb9599ad0b48d20ff786c5b6ec40f0cedc306ca29f52dc63b6e1edf7e8cc2b2cfbe273bede087c5314bb15fecd238c829bf766c4ab31557d83559e2889343b5d96d55aace8e9e85b9cb7d940a6cf2ca0a229d72b2136e3498f1bac164987767950d262fd946452b62a887d66210a59e4770f44bf43375bf4650a75c53c1e98233fb2c560b7bb5db3e9bf4aed3))
(br 165
(pk 7 15 0xeecb22d33da7c8a3dae6df57c65baf0850ad848a22d9b2dd673058f1ea9ea57af20ae748dd657bdb55bbafb3c30ceadd967f67bac2adaa27582c4579389159baaa1b3c3fb3d68ada7d33dae2a1abe7d1766d37cdf37d5d54e66fb37acdbfa278c6b76f82f2c6b7c34bb43d6cd2ddb4530e48732ebecf057fc1)
(pk 9 21 0x67b4c69867a7aa33c8acd190a0503fac1f05cf5b18f1a57e08271d0d9b3ad3045606c695fd35a92608aee996ccad3aa07982d245c77b08a60c995e1e75addef07b051a37921708afe09a63157ff427865abcda353f8aa31eb14f04758a665f4cd30473163ab24569b6e247bf3d8231eb14ff56a48cb1596dd32a9ef4e99657f1db6e9fe8d4fe7a8b5a567fd258acf79fcaa45139e0ba629e1df1c846d33ac697b6ae380df1defd70e07bdc6e8904b3c2de56c0db79706df4982ad8856383d0b5e43349a932d05b10ad335c1f41ef68f6742f9b6f21b7ba75ef39b66c33de4d2c47a298c8507a15afbbeb01e140ad36d82d8ed2056d8930a46d3896581da5ac33a8d03d56f26d190ad763b2ffa0530b18b3cd32dade98ed7bdd3188c594533dadd8acb715b7db43c8d74c120f39b8fb8f783dbbeb1cbdd1a3ebdcae1efad9ae9a4e2472ddaa805afdbb55e6df6dfdc107f651577bf6237d9b3d8434c3a1adeaf70a673dfea8d5b8d5fe903aeb1cb570434ce83c63efcafcdfde4a9acbb07541d76c9ff)))
(br 180
(pk 0 0 0x0)
(br 158
(br 165
(pk 7 13 0x65cb5d6e6890a015d2a2331167814cf5d5444db37b98da69405af293110500512c7eb67ad1ee7bdb12a4b9fb35b0af22ad639ec08a72f6955c6199960b5f7f50c1287bdcff0e3ac96be65bd0101639a1a7dbb05730ebc58bb55d8b72b7d96e1e890b7ed96f42ec56e5a3416660a596dc07dbd0d13b61d4525a011dc658725ed7c5215c4dbb6629ddc1)
(br 171
(pk 8 14 0x4bd62b37e768c5abd752cf08cac4ed0c73714abb52667a74cf3b5bf23aa7dad35bfd607cf73162d15a5596b605fe28b5c2e2a85d97ba05bb7ba8e62060b82f4be3aa5bf6ec5fabefb25cd69dbbd6451cb541edb98ebc8b86ebae6cbbb648bdba46736cc4d6a1c3995d6545d65b7b0faeb7dabcf68fbd76a5d5f6e768b3bdb6e36eddef578a7743c72dc4e6794570e6b3d85f84b7adba19da14eefb82f1de9ccf2aa61c725b95ee27f2dcfe4765f2dd7adf3171a5c930cb577db28a6ec9c1)
(pk 9 16 0x18e0adc4c7557c92cf31c7094282c8e2b3ab5c53170b8c7d6d822548a35548f55e154c6d9a53e9945302c0665b4d68135bb4df1a7c1268e5f89add960d6d353aed925a65aa24acb8d67c6135bc913f869295c17f8695c9495398a6f425c4753e7b06e4c53c10946dc2689eb1e91569d3984c19c97e48936ebd09adaa26439316296c33545d7ed35d65feb92f8118779739c965c5205faacf98ad16e8ea881813abb4f9a611f5f8b2d1e8587f5b8cc90328ab23c9165aea9eb34dda549962ba25b6f70782c0201a0379a87d45bb6b37654fb4b652e553fb76a9d349704d9f18b2b8aa5d1215c26cb1836eceba9544532782af16d2439726b8e48d35a2b54b2c6231c5157d9a06555f6edc1666cc592a1eaf02ed5fb765956480a4c567db7bc4d250f1556e2aedabe7744872e868c0d552bc2a36cb14f077ee802b2f527501baced67b073432eebd51a6cf11605546332c774980c16df3a9dab62e09d463e2287cf6a8895785cc7df5e526cb02b7caf3299782006af63b043c65c0baea4cf6eda6b4154b5ef6baa5da0b126a7055e0ea1eafdf34eef1)))
(br 194
(pk 0 0 0x0)
(br 171
(pk 7 15 0x1684ce6b8d751b662d6789a22fefd066a1aa450d1f6efd59eeb5569efac7d545d63da4c6d8acbb46998f52ec78d96e8e38ebaae1b46ba6c747badf6cfb766fe9758ecf7f18ee6ba7f2e914ae75b3deae67fb7354ba4a2fdd67b0f7bb344c53c1)
(br 165
(br 182
(pk 8 14 0x6fbf7b5b6295dc53e328891d7dc6f74f6dff5b3c2ce99d6b614c1d7a68f3d0b4fbd5d6375b35853ba93679f6f71103a22f30367a4da6b43377ee5823b3a3bb8b97ee5b8af5eb8c48526f1e22996eb67b661eeca45d6454fad5b0a2b9f6db6b349bd59f3e6d835fb29156ae30a053684ebe6d84dc4063ed5e8d7109f4eefb8cb1dc5793ef75f1d67a95d1adb33235e73f6e798bb59c6af8b67d977453c1)
(pk 9 19 0x26e2ba3ad691475ad0cb6d455b0e7742eee3713abac71d515347298b3add63ab8af1c9d44d0f18a6b8d2f3e5d59df1b88db2ddd9f0f8ee9760ae6291cc2b8acdb7aa18db053c6cf36f07cb31d7a9c62bf8e6db14afdd367f068d8de0af96d08e4dbf1aa8aea8a2e083bad22871d55c6af99f3eb4877a9cc15156d1a3c02a336badb303eeadaa26f6e36dd3c130adceab58e1aaa1bd914b4d3c75d072c77998d5e18f054359d570855d5255436cc8a5a3d9a78eba3adbb6fc2855e5e0e121174aae5ccbb3d432285a3ccf23f9615754b5bfaedbf0a6a968e41cabd1f7706ddcc5befb686aad865a6cf4fad13e45f681e69eaadc66e784511461aab5e7133a659ecaecba3e04297915d1a0ab7d574d77078fe9be5a2dfd4798aaf83315e2f9a24b49f2b32d1a456abf5d6570785d5839f7595c4d199968d946df0b1c6299969792d6a917089831d5f57da8750cd54a15d5fa862fc30cffaca331496dd731295c137b328637557c09c48eaaf995fa29b7bbbf822d39aeb4c53))
(pk 7 15 0x66e9a57335aac6933591ffe18edc120f3442504971add545c2d0c551bf37016d57b1582b2dd302d858fb7ea97ea7c16e3551743849b2e8f0a32dd343ade145177f457bffa68f08d53122bfe39d79817f6e7997fa7d3f8f6eec6b7f7ec7852b23c6220a6eccb0b82c173cf8cb77f9bc7809db95e8c5db70f7ef4d6c1af27edfd3f87f0a2b8f6bb3187fd72311b2d1fd369ad))))))))
(br 158
(br 171
(br 117
(pk 8 17 0x25af85bedf2caf051158afdb95f2bcbf238bd2a3ca2b8f374d34b612a3b96d1b37abe268ac2b33872a22b35b8bd832e56d76d999acaf2abec199f6eb25cc74d2864e95bbee02552934faca6b7595d8825545acaf2896e86af8cf1d33c3b5c7d8fad74304eeb8ce5b328cd2af60afd34b72dd7b8e2fc2517446abdc715add699e2883a26bc73350c64731e46b8e594c45b319bc2bedc8ebd1785e2999a56e878feb164ce5738bece7d70e39036cbbdd1a0f0f4ae98b35b4d11cae6b46e87ec5715fe51acaecacb1a146e9a578e5bfb776485d66bdff77a096f8688af34725599ae92fbd34567db6d2651a1b28944869a22b2486ce1e973fdeaa8d6b7ec7534cda695525757bb76e0bf52ff6db36dcc56e2578c4bddab9)
(br 152
(pk 8 16 0x2b29bc39fb53161b565a2f946218935591168a5463c393ab7710105e57dbe5251f92564d150cc406d8eed74f6953881e3e1af1eeabe715d35fabe7fa5e1c28a7d11743d0e21eedbf92d703c7e59e4857989b9196f2411c396c1e6b934b8511957ca628bbf08b6e5a4f24662f97762b5c8c4b906e8683725abc2a59252dcee7e0550d9353d61783c7595e4c4322a745d0b8e4ba65a0c988619574e6fe876ec6675180bebb1963dd6aaaec8a6e22b4d1fb5c1f532415e2bb761af7bec3cfe3f17824d3ae6ba7a8dae22fb117ae4ae597)
(pk 9 17 0x7c456e2cbde9beb217a23988a7bb5b6d83753d63d02ec6e330f1faa5b7d665128cc0feb65d720f83286edcfc5e0fa9311119e3346a90dc1ecb5b03cf796d1b7a1447a3f54f58bc96650eb336bbdf6e07bde8ccacbae4a96784b46344c5f2b2d6c6fd9737ef8fac3e2f5c9bf6ec1e07e79e563aa91ca18b4497dae8c460fa965c6234d2317316e55f178f8b3bdaaf86d54721957dd65c947931520fdcb7e170a652e297b7919d665b952a930b9ac2fc908f8b66a8b557205fbf5d578cf75a5163a532c29ef9513d9d62519363bda6b9214ee8df925cee6dd1c37cdceb3a93f07b3c29827564887d11dde785789514f76a9eb5b05b91abc3fac966517aa2b95a0632e3af7e2f07d48898e2f12a74ac87d3a7b32f1cf1594600e1facf6665eb89d693b7ddad81299e6e8437ecb83ceb6bc9994d77aa8b6edcd70cbdef59ad5146b92b)))
(br 165
(br 117
(pk 9 13 0x6f8bc6ed5d2a9f376db5c80a5cbfa86df0664b22b6ded5219850e572e6ea1ac16eb736f92a5b86afedf448537c5e895cad1f78e8260a239db2e47f0982646bfd057a7b2e4bc7b2df6689033cd65f52e8a35f9d7e14f660a72ee5cde95f8bc65829f59a872e551ddcfc3aa28cb8532bc1f3e377aac327f6d8c7bb8bd2a757b1127ee0c296eb9dfafaa41e2b75d7c259777595fde9962dd7a57edbaccbc71f1b1c5257ad638bf3350cb932816932e5bb904ae0f6249f320b15c971ccbc516b0299296cef4b4db638e0cafcf6245e968905219dd1af8a6dcbd2f56f12aaea1093eca5c8af9ff1c0f65dd956cf14b414e3db99829b1caeeb1e49f04d9532eddceb43972af154cb4a4cbeae0b3ca4733ffa28ab029deb1c64b46f879be8d1c86f6d542ae3a277734214caac7448ccfd2c32d6af4df2bedc6eebd099cbe303d52af14b1f7da139af465abcc5130ceef95057aba7f2bb35f8ccfe57e7e5d826c385e5a65998e5d7e7b27c94cdf6dd93494a1cf4b90f7b6658b7f78ac967b224d67c3b5f4add)
(pk 8 16 0x6aabc930f1fb98732d57a047ecb1587357b1c5539af5b30bd51963a7cd6774ffac5e32c78c7a6315b7c3705eb178d50b21db60fc7a89959e31d96cd6cc0f18e5bb236789ad032593ecf6a8569a53d8cf19b54655e4145aa0455a1a66cad5acbad96b42bf419f168ac169fcf6aecd6c1fa525a2522b020846689fd2915d676c061d45619545290dc564615ed9e30953257c65a1bd7c6896f8b7d53f0a28a0871254828aedc0549b9abeba10c1e130ceedea33deb0bd01f5a2568bb7adf2b1f875b7e8df1a86e6afb7c5b99754fc2b2eb9))
(br 117
(br 201
(pk 0 0 0x0)
(br 175
(pk 9 14 0x626bf57c22aee3639891e48ea7d85927765ba5caab72bf59dc1b14577549d34970ae0f05f3e57fb54c99302cb94483dcf97b1cae0db8b17fb6ea0d78b053bb4c5972570acc1965d95d15db291d1a98b6ecb992d62552427d96f77dc9930c49f31d669503df6a912e07b5f3154dd6727da3d8630e6ed5cb9fd132bb27c65eee73c512693e3f7bc72fe28972c349d3405669fcaecde344e28a2ac3a0aedb07928d7afe4bdcf63dae31ee1a52d6640ac9714a7c95120a56954555b81e248a4aa895757b66361543cc7018a4c4ab25968d15928bd9711e4c71c1b71017728abb2dc192b2f242aace0f1b3e968a6641c665cfe5a931915e893a9fcb45e550b79214f14166da497b2f8b70a78a293d0aaea927ca26a4b2c2f3b81b922f61b2f3f5f05a621eaf190b7659fcc49597926edb6495518957772f389295c38cb3bda752bd8864b4525514f4ddf)
(pk 7 14 0x554902f76197e82d358e9f689eca099acbe2827b879f69ac724b4d05b1af9410fb4ab283cea92c58e7b0b93d9fa3510f892aaf2bd639ecb93149fb31cea5acd49b2f5f631ed4a7d7d82c2e682d358ed13d8505a6a558d8e35310930e95512e44c494ac73d973bf5f21825594eac4f6dd802d3efb11d4a86b7bfb64b29d4b6c529b69262b939)))
(pk 9 17 0x37237d935b6f7817268fc456cba2f02f1ebb6eb724501c90e64bebd2a968a4dde970857a92fb2f5c82f0339b7c8a0f4cb75436a865bbae57a96ee625d1782fee8bd03266e52922c96582dd734c8e1b33f4ad731c707eb4c46bad313feee1ba5ee804d6b4d79314a5c97b7351388adf6374f83e62ddcf6cb3faa2549295eb6cf291c801afd158b6ec49875fa25be4c3603572c5b2a4a1d4a59724560b5be3bb2ee57c69315ae6e987020a65ac08fb9af82ef80314c62753df15b61b3502ddd5102182d265a2e4a457be01726fb4d12d099d5183e6324d35446ab2553e6b491f11cc46b1342ef79885be5195316b4e85c05e37833b4d639890ddad34a5e739e17213f24b9af991723d4fad3def8aac72508af79964ac5aa2b5499e20672754b4156496cfcea6ed4b84cea2999029ecc4afe39d402bdf5f92d7158a7bea88b83a8a6c741a60f2dd92a57ad98a176384e4aa4573102faad52dfdd826c354972d67b82dd60e974480d9726fb20deb8cf684be19da6abf4b8aa2e52ec53891f4db78f5da1cdb60343e19ded59c66383625f4d14d1fbda36d2fa2493714e833a2ad5c49aa8ba5324cddeb))))
(br 178
(br 103
(br 165
(pk 9 18 0x7b7dccbd51aacf6af426a63032f43ab52cf408586e8f0f6fa4aeb1cb0f5c7824260914dda5d5e13fd842d5b32c7e33f15a65c8988c32e78fc6e65ad9726870560c23cf47922b09722e59e69bd4cbcab5fbf8cb3db3c5799e65a3f9615ebd460c5f2f76dfe687b7591b5f9d69d32f76c130797848f7bccb0cf4686efc9d6099637dd8632d2e582bda3a5ea33df2f561967a3db659c421968f99f966bb0c9e32a8ea5b9f28aa465f081a8a68eef34a191483c8b3eed60c19de668aa4d7e66ad57983bb91ec11bb578dd1f8ab067ac6e8f60cbbb1e1f8c5cbaccb679b3669b354b8b56c20c976e5b3d29067c338f7f98718cfe0ccb6bf085b379833bdd0d3f6ffe99e65bac0e853bb366f32d5e42879aead0e78dfbab0f5fe80ff51f8c2af309fb2cd752668fd722d32c15f8457feeed435831bfabd761f4ae1e6ba9c18343761feadb32c163767a7c1bb7efb1e57396154ea5719db7a87a3f04d33de65d8e8970ead12d2ec6e33c4ba71ef868b7f3d825a6fa8e9ec8cb51f06f32f9611badbfed478c3383391b42df55d7615f57bffd1183c6b8f6ac05baeef4f51b2e47e0ae435b043cc6bd478ae5cbac64c67e2e30f32caa8f81a9b7)
(br 177
(pk 9 16 0x55b757e4a467445c612755a354eb79492181765c1b8f27b4aa1b253fe08fa1c665c57e65f08b7a7f4a707760aa7f65ce9f47d1fa146763c8cae3fe0bd88cca996097f0bf3a20932cdf4eb2fed691fdfa2169275a4f62982fff4aecb0bfc1259197a6bf4eaf2cbaac9842095b81838162bc902bcc82ddfe9a66cda4539d0b714d5f92edf55188f4ae65f0baf2fe05e58d6ffa8f6b91e0dfbf0747768f6ffab9625d60dd73f5606567fa47d7bf60b3dafc18c85c750846e1e324e9158223a932e4648f02bbf72c651f3a23ac149bb7f46fcae5cb0c960f23756a90ef20eac609cf196192cd68f2e5a7365bb0c3dafa7b9d6ffeb04b91937e0ab076e322b5dd582936ac7abab561da47bfeb60b3dafc1c92d126cf439f5863db9e6b49609721441ff3f96d77566afc396b79e6bf66b04b96187ac1924d19ed7665add86121965717cfe5ca1bbfbc866935bf49b5f3d24fe5cb4c4997e3dadb5c79475315b2d34daefdcf078d1b6da4795c5a4776dc932fb5c66adcc77ed7275b7edfd19eb3587efb7acfec3c114f77)
(pk 8 18 0x3e3ddf88e2c866c72f362e627e918cb5beee21fb494b92a9fcddcd709af2a9eb250c584d5f6ab825dea4b6318aa77d2925b6b9d59fc9b0ebddeee7510fda553f928d98d8e0ff46a5725ae4cb3d80f0fd5ff4cb3f947525eadf70635d5cfe29eed60c7bfe83c4bbd4951e41261f1bcaed9bcff496b9d762541b53ab45c1409ac61067344b5aacd3ac067345d65aed1aa0ce5b9e3f2d98c1e37234925f2d52c36f8bb343f578de79e6b086a98f4ec0cd98a6ef0445d7bb99)))
(br 113
(br 166
(pk 8 14 0x1adae9f11022437680803a7aebbb3b53a1b566e8c96cba6327fe2de25c3664470f7552669d9dd01f51885c573b58e18ce95dd7fc3e376c686f4e886d3cb09b16182ec307a3c7cce78c41fdd3aa51612e85c36cfc332a7561a93442664bc8b9317ca93dfae8c5aa10f8b1892e1b67abfff036df85c57d4b3f1c621719099eaa947bf59f6fcb928b1c6390c1e3e23dd03c6eb97680f58870f697e8bbbb619746c276f037fa2183d53d6619bb618d4eb67b1fdef3fd10d5cb9c1)
(pk 9 21 0x1f88f3c1967eee085ce45c665453759ffe1ed09e7a3cfe4a8f872239558e5fdd01f268f63b057202065d1b5c945968f552e5743d5d45f8751e196aef5935659fa7fc2295c8d14d117eff65aaaa51e5cbd40489d65a3c53557aadcb9d24e88b7deaf682fc5765919977aa29a326cf4a4049f67a3c575d6b35bf6ccf47803fdeaecb7b8625779b473f76b0614165b3de6ba0f570ff25f3c8af57ba7d2973aecbb5383ab758c8720297fc9a36163b046bb1c7d0e5c8d0929317af2ec7476e02d2e203e72c25e17075a2ebb68855c2d7e323da72d76df8324acf6b8a51e8e2304ccbda8fb71f1bfeb2b8d163a74d7e8dae226b2763c95720269bb4861aeeb5608e3719834cbbddd6d6c579865b6edccbbd405fb5dd57ed5835ee14ffc9310ab25c997d5b3f48dd875aeeb03dd608cf58e7f199d176cbff9159ec2ed03c5d328db3dab6efd4eb2eb0b563649b566c19bb1cbfeeabfe82eabdc7863daffb7915ea5cb7ce5abdbc1ddc23ff1981))
(br 118
(pk 8 15 0x72751ce18dd720b2dff9ea65cd60219529863dc331ff19dd50cd100e08b6d711eb901129ea7c0fd167dea05968cfa6715dbfaef55d0fc1d58cbac1795e6e3f05ec7ff00a4c3e2e8c80a756d3fea3ff0d1e63eb8fd3f5103c771804199d3b4364bf7e38f68ca29ff587e10b5dbde57a0d2c87a9647e8f17aeae31ccbfc43745d6684f0c5dd443f066c0b17b887d3e5b1cc08dff58fd07cd996e2d59d6948d5878cb07b89ae7dd7827e7a8c9960b07e3bbdebd2d253aa138ff48eef58d5cf85757978c7ec70bb6587baf04544af2d3737fd6f7ae6dc2bfd40b27cb93eaf7de1e97201dff582fb79d6bdd503c5dbdebd7aeaf060d27)
(br 108
(pk 9 17 0x19fae1ed27474c5117935795bff1fcb48d41075512506626ae393695b014f81d52905a2b55755c21b26e0c94fa8d66ae7e2fddac1836268f686d1776ff5d178e54f83d2ebbc119eb6c124c685ca75bca13c10faa217b0b1c95180b968f34dc48605bd586dfae2165bfe33020eabadb6fe93bbdacf13bd6167f9ec8aeb30b464c67b4a4d79ff613fda577ad6c3fa31fb4d447b4fdbe1ced8729f8642eded6fdd3900b436e9ef0c3cfe1fb5706e0eee5d1aac3a936fc294087bc5452bf5b4fa86a897559679d463dd67a87d69f08a7c660f3f64da6b47b377fa135452927c0b0f65d92f54c7ba656ac1d4718c7d0fc61f1a37dd5772cb6b065ddb8785725394f9ef07ebb72e0d01e0b4a857b7d580a6ea86d5a55265beab35fe882cb5b960c89bfc72f8c5bfe3b7334f6d58f563ab96edd60c3c3d328b219ab858660a2e5cf976298b7bd89f9776cdd6360ee0b328a663976ce726febb57fdc127)
(br 93
(pk 8 18 0xc776a04bc4e17a5e16016908d3b367f1fbdc0d42ffda527bba075ea237edd80b8af47eba270a61da81f73f853d717a7c40af2ff75b3c6ccb7ea89166c721da9bbacf50c3e6897b7f0c1a9791464ff9b19b7c1ffdd693b4e3cff138df8fe6d1444dfc1abd1ef6fdae591e3466eda4446fcdc969d2bda5ef364d938112f34dd6ed21c79c44e7f89d316d98c915c4dda4959712602377fb48bd1e43889381b07d60200bfdae8e2f13a34e975fe2f3747cdd457231189b60f47804aa35bb6f026cfff345f43a95443752972057b0c16d71a87b1eefa87ef7698f9b0f5010051dc43c638bd26bdff50c72daef5d7632572e42602ed219740eeae7fba7ddb5477712a3c650e43f07ef1ca213175432f0bdb6ec3543edc29a0df5169d73cb927c1)
(pk 9 23 0xa3addc39ecdf8ccd9b632dda4f7700f4736dda33016a82c1dc660b5a453d93b54c4532bd8ef7b6c963176b7e7b2382f7737e32ba6bb761f36b61f017a8e770f6d98ad6fd8e2dc8ec7688cdda02cd0ffbca4def0f005bfc79b1c590d2d49ffeee35ddb9fc26c731d9b362dcf41ec74a49d72564f6374ebfc1835bdd3110dab0044309a390e6eeeb56df98cdc98ea5b8862fff02fd761e2180bb7d494d312600b776685c2530e4fd63559ed2392c65a32624ce5dad3fd35632656ee6ad689c2f2d71138d9ffeac2dbb05c33fe0c64da202279b0f83e620437935a3bbade9b17b1ff3da2f1ae952d4990c05dab63361e79264e91c7b27eb1781ef781f262f03c02933daf5746fffcbdef76ae5970cb9a83c5921db6226ed291bfeb61cdeab30cf1b5636dd694b7e6361bf85ed5a3868de8344064dfe4a73c1d058b76fdfe0b2c8546e7f5d6efd7af51))))))
(br 188
(br 113
(br 171
(br 157
(pk 8 18 0x46436fb495423f510caeafa1dda07cae8f5839b032c7ccb4dbc1f316ece9bd53caf51863bb5707722370068c1fd35cb58721f1da573fb4fca0fe46951f6ad29cf23c6ef54a2d58769969b791d4333c4769658dd52aeaf8948af5e9548eaf9971ec3b3c4a59461a3d7b6be32470e5cba18e9cd99767dc63e2be479b32dd37b4f6a53ab4605fe99548ed265d7326094b4b119dbc3a6f6a53840be555eb66d2d126c2980c7e4d9e6959fc6bde98fda4437b529a5d8ec4550bef692abcabed56e0c279206af40dfca8d358cb956f428817ef58e035e3a5e86338706deacf28d0195db635a5211dbf7652e11caf9046243d76f29bef6d48f8bdc3461a25da4ee37078be551dbb6b9eb)
(pk 9 17 0x8ae0d4b85ef4648c8f32ec11167f10e5aae0af422c9a367abed50b825c6f1ed560b3dfd29086d0c19d9549a36cdaefb6914baa68cc3d41a5ba931ba63a975e837238acd60c1ba5d43eb0338d1dbcb664b9ca94be945057fa87bf4b947ef8d657b5c576b91dd229721f6947e5ba7dbd4685a28cc57a2a5f6cbe067238359efd8707836cf6f84dea0f2e56faf5d81b944bafb67badae0750e22b90f1743c777d95f02f5fd08c836fb6fe97eb2e60d18f9e67bd40ce1bb7bec0670e5fd94438deae2d1057c99295d1963b561e3bb8a1a8fa736391ab470f8d444d614db66581367d0d71a6d1efb6ec2b80c7c361e00df626170dae314fac0991d1e307f6db3ad36f78f4d61564d820ea1c47a61e8d5c8ed5e82e949ab2aaf41f4a4c5365c8aa0ce86865c7dab7aa6cb9d701b57b422fe6c72f6bfc7b4cba3a6caf52e2652f7ad14643))
(br 167
(pk 9 17 0x24ee30525423791cde297192bb9625c62e0500ce46e3360ac6219b9714da3f7dd31c77217837f2c24c5dbee9dbcd115c28dfc531345b3048fdc463d39b69a5c0dc98280c436f8ae3f0b9fd6f57cddd67f3ec1902e0c7e408fd8cf3df3060bae31d7727a11ede7fe9c48f50e8da5c9195caadadd8bb1b972575e98d976ee15d3128b7774d1fe520a3775bc2e656599747eec0c0ba3b77017435195cf56d6f856baf73cddc2e15fb4d7f190baee92a8d72aa34782ecf6d2baf25c8477a7f3d5b5970a06dafaab55b0acf7185c555eb7d67453451e4ffc197f8b457f8c9295d0aa252e26d435d345160daa26997fcc58cb86d1ee9bee3780ad359f1a1b99c7debb32ec75b6e986551575bb198f79b42df7f350fd7ae2b795d75fe2efa8da5749b2c144ced56d2e5d36d8db32ffba57e5ac19feba2bf75339a9fe3f2b86775cbaec316e95e7c660b521e1dc35cf7bc7bd5d96136af413db475c5d318cca98efdd1fedae9aec1bf9636b3c7eb7b4d74d79114c69b2aaf5797b4636fdd69ae2af1261a314fdbeff5e93f755c452f245ff6dd77fa2e9298d6799ef6ba6e2658867ea3ccb6daec1bd7bcb0b7bfe7829b4cb6d8cb056780de6af127a95cff3459edbaec53c1)
(pk 9 18 0x7a8ffc28af9d60de6cf49292bf857a4395cd61f1167f13b42fb960ae86ae96f8fce9895cadd408d23f44b100ae9b16be8cc4037c5f4c3ed2c5e675b78b8c672e7458b6f622e5735886f33ac0e7b0991a754206b49dae3858e31bcc34d0515be0f7a821f1514f18fd71eef08f413bf6791aa4140f23b7b8b0f831cbb9290a1f1b25dd8e133a866156c5c691b0780de61f6294bb145fbce7c637996f336f9eddaf8c410353c83cea57c5126570b4b826f0b8a5bc338678f4287cc55e123a6c43f6f173a6f518dd341a2f1a3ededfca81b0fbd6dedff96e846f5b7aa5f62be3e36625710cb950dc5955e586973a6df89171d0f0e1f7267ac19109d6f57da7de75f87237bcdf621bd42994e991dbe5bdbffa0663d62c38781eeb7d8f5879f1bafddc19b0155f9d46438c46f4c06718f4cfc579bc1349d78267badd5a69d6df915ead74a9d6e9ae4d20ac2d331ccaef4b835e42e55fe0b1ff3d4031ed07dc6f34f8f50d6594bb8865b6dd3a5f1d320c7b7d2ff28f7ac3d46f718f5e6fd7598e974ffc1c986872bdbcb91987836ed01e3546fa8cccb74cbb196c34fb6cc68d196f6a1d86db4681fd3b7fee0dd069623d5e66ced23a86751c9fd85c4cee777)))
(br 118
(br 165
(pk 8 15 0x43a34fa3ccb004cb1915c9b5443a31b99603a8f7fbb20d0047a57df83d47d300dc4316324a4d67e0ea57a3e9bf451d1199be550eb2371fa376fcda28d7e1c3f66d845563a527e463e32bd7a8fa777ac710b196876acb6359b81a43bdfcb41a6b9f3f2e82bdde0d5f876ac7d49ade5735a8eacef8ca9a032bcaed664dbb3e0cdc596caf75961f8203dd65731aced5c25a0275f46c11ebde237ef595ef441bd6573f15c64cb810a078758762adfbf2f4d632f8c7e1462969ba363cb616caa023d5bdef7e815fa7fd6b9)
(pk 8 17 0xbd0b91d7c6574a88c95c46b90103f0bfe1f2307ba69f3d11a6598e7c32f3e6a5e347865c56575dbd19028afaee9974aecb3f24dd34ce5aba2295cc7cb3a7bfc43f04a88d96eaa86752d9bbc2622bc099d4cc3f0a2edf0f79fba6c6f3bb5f0033b8b3d31f993a62edef4f83cb963b5b5603cdcfd12886e1dfbbf0b3d3eb14bdeba60f51d5dd73a64a8c83dbf3ad72b6020d87ebd76ba68349f358285963ab96856c5639765b0db78c57b7c42d08ca1bea12a5a333aa39bbafe1b5ee975858601a887e0cd832d0ee0f8abe325b567fe047238a6cc8b95647a4a86c058a9f1ed0dbcc2d1f2e5b06f945bbb5e9f8b584d1190083f614e33761f74e3def1b9b3a7c5bfd7b9))
(br 103
(br 165
(pk 9 16 0x6582cfa1d1962dcf65758cb758ca2a7c0f6f419458137383099f3e247e7adf87e1867006c0b6cccfbebae3cae20ddb15bde39613db7dab9b44f995f4da36dd71be8e8af75b6cfb3395cdd84c660fcaf65a377c332b7b0fc134c6b6fcca089f9bf15b89ba34f4505bb6fd14bd2bc7e2ecf7ac3295c6ccd47fb8fbcae6549a33dbd191fb2e36cfc560ac0cf7a0acefb706833716fe9a7287e0ae41b32df623536fba5c1ed76ff5e30f41d32954b932de507ee39e6d1fe60d965cf2c2bbfcca234d3500db8c6598385febc69c62f4fdbbb974d908570f26c6e41dd8815eb686ed96c16d2375e104e35e347886f465b4d03c569feeb1833d059f57a65d1eeb0cb9eb3c167d75eec65baf0b6a6c34d7a812134320a3f8b45bf0d32d7bdc5b67bccb32ee2db5eaf18fd38c637132db68d8fdffd)
(br 167
(pk 8 15 0x81570fd02cb8974e310beff44f955c429be902df15b6c784b8fa3c66d716b65734c3f1558bbe17fdcf2e4c836bd3d4cf4632cd9e7b6ad95dae6992632176f83632795b6d2df8f31918bd93318976f978d9706cda2dadf19930c755465f497cffd2f42523f558f2db775cff8fb6d864c5229f6dbcb9f3f678144973295db67b32c25cca570b497db32e0dfcb7a8434ca3519ccef52d958ae7dae5ea194569bffdaadbaec3c312d439b4664c4b86fa2bfc65c19f8d7452d2f4b91fc9929837f2c396da5c954664dbe63893fda4ff6a969148d078976fa3d726d3fd77fa1595cb42b6d0f6ddd5cb45b0affdb5c43cff628c8bc60741bdde4d5cb406c1ffe5a3f9371625db7f453c1)
(pk 8 19 0x7ea32bff82bc78cc514435eaf2571fa7e756557a0f0771fad81ffb5f17eb33ebee26372c8ac21e3b8dc7e397cf810dced619a60be7bae3c17613448adf03faff4d66457191f86d1587bcd14ca1af793d95ef50f21e09733601451467acc626cc7d7fa0fcc98e8e2213f15954feafd14c621bd704d3196bc8adb60b3e8e2cfac4482f799526f54779cf01e7dbcb6c460f7bcfaf514fac48236460f39614c6e0ca00d632625f3c3f36b3c1edb65fe825c3db6b91b38d11aa3a1e8901447aaff6ef211a0ff6ad033b5cfc2f3ed192a9ecac6dc31208da34c41ec3fd14f07ff77)))
(br 117
(pk 9 17 0x26650f2d0e995dacd78d2a688372089a3da7b74dd67e1edbb8d328bbff0bb4f84735997c657eff4fa1a33ba1e7f0f662af8e4fc7fff837771aa21af563938dff743db416f14d069541eae5b32ea88d72cda6b019c6df8cea71df2ee4159cd6653ab88cc6d71a1eab0a69d4675f0f0394c8338cf77155298340b2d8574af10d6ffb782c662b6d14c6114dbee22f1eeffaf62a816330f2d804fe3e5330660b1b5bd8a7a49cf8a60264e310ae3008fe3794332b2a2bf8c3cfe3ab7c652d0b194b67c10abf7989aab30984294998a65d8df2bd8eeac3396814c5e3078744d16f758f7b30ce059434482ceb37af1aba57f6e938270b36b7632013bd89bbb199fb6d5dcb2d11cb4aa23777bbb88af9391cfee8ae5a095338d38d26269ed6fa1a7eda1e1ef834995dbb6bb16f5e3134d09146478daac2ae6dd562682cfb5e6892147eecfc3da4eeb5d20f4ff4fe0eb746d2ac55e25a21859ffdec7a2b2b96aeb683d49995bbba2b06d5c6beecaea0a24563f6d0b11478dcb35da25b60b2bd598ac46ad078ac798ac7e4f748d4486c1e2b6d4347ab690d1e6603c8f7b49dd08520b6a2449cfa23c62aaeebb44abfe8a7ab)
(br 115
(pk 8 19 0x3d974170468e4517750564d2542922997b2f214d8687c9a0b218fcfe0585c56bc8cb6b896e78cf56397582b695558748a1f9bb03dbb904437b2dff0033fa62debb32d6efff3c3f3765bfebabcf5eee3f91c5616f17991d18269bb3df58787c14ccf49899ed5a8c86ba02120918cd06886f6233698eca0314bac2c021bfac9d7563a8675f6a8e3be2b1b64109a3c66957b4500ee8c8baf767505ea80a647594799baceb7405b446675d5ad27)
(pk 9 19 0x3fab6ee2522b40a34f8d667e01409b8d7d5987b913822ee574dbd6d59b82c86d69c467ad7fb789c27ba005beb5c494b4f58a71e8341e1ecc9b574badf85adecf2d499a24e15d89edbfb936f592675696987bdcb36ef85929691d7be271affe2700bad86d1a3a05929693fc4e016975b0da21e9ae1632012ea52959bc933d9338b41fef2bc8fac2ba2a35bf862d67b4b4f7667189a6ac4d1affe32eb9333cba7beb27619085734c6df689bacc234fbaf559ae469f75805a3262ef593c8204eb51a77065a66d7586d1b68c984e94c7fe84c3d9685d847ed5dcbfd744300e6eb8b5f2d9eff0be5781839dd85eee7fb34193d31ba2e99822d558588c666b4a4597ebd9387c18a4d178b665a3ab35877c6ed69edbf187766b7ea5203b93fc02170f87b1ecc5291dc05bb89c3c010589c5321f5b566eed5bd4eb376eb1f7ead2e85d02d5859d694aa3ae04daccf03f79b5dd61ddd02136fa3b88359ceeedf67886d581e3bbf59e4eb5a7d3))))))
(pk 8 19 0x3d44b8dc562608f7f5f11aa30f5f12f8694dc1b54aebc88f2f495ccd8284946fd9b050495417ab1c8fd41af50a5c90697a14f49c014b2e7bfeed167ffe2f341adf0bb861796ae5ae0bff3611e6eb9276b0b9042ed7ede8afbfc7a630e170fd578bb1cb96a98bfd6d8bbf0642a3d2317e219d23cf107a8d3a504771861cf18dfec90879d837a7360fa4a77e31d7bc7e3fd74cc774d7a3255618349fac5eaa914baf52ee19512bcab6384a533e12be2fd858f755f3601e2fd5b1d8693c44395cc6c363878be6e0d0ba7a62263fc5e6b1cb63ba1e457580f87e336edc1)))))))))

def case_3_0_3_1_3 : List (Nat × Bool) := [(128, false), (129, false), (130, true), (131, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, false), (147, false), (148, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_1_3_closed :
    ClosedState 279 (0x60260400000000000000000000000000000000, 0x4000000000000000000000000000000018598b00000000000000000000000000000000) :=
(br 155
(br 156
(pk 7 15 0xacfe91dd47e23924b644594a551e63676f3a46bd25fd08edc1247798fc2f95c23b77c6471f9291920cb3eb6cc856b8cb4e918470daffa552b80f259542b5c6dead5c7b6792d1c90af86462a9185f1b18c3db1bcd192c7ffab6071705dab9f51e9d13b245c56d70f2db0954276e014c88c5f9ecea1a98d8647f724b62e079b)
(br 164
(br 154
(pk 8 17 0x87f51135b3c9724362deee08ae268890e0e8534417e5dcd64bbd4639b6549672c96037a9adb8eabad980a7ad7346dc5dcaadcd61c6fe8c3f13bfc0e888be187e63bd87c4b012e53fb0c07ee9f0a6192d6f675b0580645f558a9313e1911245c831385567f1b0a1ef43634d8fcfec7199bb6fc6786b71e6e037aa4415ae02e4dbad7258dc6aabad5748c9608b73b8dc6ec95c35d3e8cc8d943f8c187c4c961b0a9181566f86adb2c59cdcaa1b01e191cd9c19c6e891797092cee5f2a2e270dc1f74bab57f85c394de87890b27b25878645f914aaf31c9b31c9a34bbfe513ffd)
(br 166
(pk 8 17 0xc61e501dd3538b1eb7e16c30a7a80cc64e95c4fbdc061444afaacd40be566cf5d460051abf8724c7232dc64c6c325884280bac1dbc7ad89d0a22c361af331b548c5c2b247542e0241831a1adb2adc63192f7649f4089c5d5b1b6c9655ba13c1fb118d426d73eb042979051213d7083ba552392453ebd800abe132a8fcd64755af8605d8e646ad7c2e026d959494637bab7d3)
(br 175
(pk 8 17 0x48202658fc7160159c1ee88977be992deafd0df199a9d1371bb327f7fb6d960f6c6b7ca9963fb79a87e57854d665a548ff496f50a5703e664b33cb6d6f1eff41bdb91257b427f351eff6e3e2cfb3ec1edb31496036d9bdb86efb35096d5addedf7fa4b821f149511373507804bfaac8fc6c6b57b2afe9fc900bec50dab2c78f223924d3abd86ef147e9f58c7e659fc6db7ab1992c29ab09954231aeac26e58b24bfb6fabe087e175b821e8767728b3b94148df47e6e0f665d6415208d87b25ac1b427ffa1988c3eb39a104aa446c227e37262c564cb7c6675118bba2fbd35b)
(pk 8 18 0x7fc30ca4fa1ff666a6ef5254456f07fd99eb6d961433e41479e66a45167090b7729559fcbacfb39d18d185054c61b1a87a159f87fa564e88d46646653f93baed5f4cae1ab3af66a83a6b0759e5ed478cca4c953f73ede9d2306afeb5237b221ec22f947eebf65bef5432e6f1b9bb7d9aeac8d5c462acd1e09355e67b0188eab35619b68cdd6f1ab841155cb9d05fbda3fd7a85920e5573761bf43aaa7cb84c833da38c2b9bbf6ce47446f72b2f9567fdb782bdb84dbe6e32db68d86904aa4f37e576188a6182aede630026efd17f671d3490127bd8c98617fcba3c8c04cfeb7e2f97231f86cdc23d37eeef543e85446090517ca3361fb8961d372a864f672eb3cefe855b))))
(pk 9 19 0x3db0c8c3723117f6ac0407d2e0a5e51f992feb38448fb0d7ebcd6712f275774831386edca2b5b6b98c52ea915e8519df18f6eb0c75155f774fa1e2de0fdd81723862b6080331ea85d6d1cd9aa4aad4dd9c0d628b5db67db7372abed82f7ba0b6c3326f3627239592789f4c4791e6a05b5cb2899b4ab2a89e016ac056bb9b0c2edf20cb4da1a14be02eccb7d2f9d157a7190d728e8bda0582442e528ce977398e32a91e0c6950c8f48365297c231eaf30b0c1642558df36278786b8b3ab4bbafc2bef69cdb3b744d2f75fe15cffb372c1e2bc906afc8e56a6afe2d4d52addcc32fcb3c95c7a7b79823289cde724942b82abf8b8377561521443aa7f492d9f49cda27b2c249a131255b47a4d8374ab4bbfc16495bf17609ec0799724343f273b7a246ef30c78baa57ed9853c1bccd532de614862c946dcb4ceec2dd4feac4edf36fe84960997c3606f6e064ab74b9fc7eadccb93abba2789c1dc2cdb9821f745d57b5cb694ab37d33f)))
(br 115
(br 171
(br 164
(pk 9 17 0x3224bd5dd9866522a992f564af27d1985ba552586645b8985587790bf1647e4bd51f04db31fc123d99436af867d172dd12c76cc3959c397d986e3c8652ae55b8fdd1787b176946112fea18fda7547216e7fe5d5dbf3dac2086c04abf672ddbe09278bdd417eabfbd8b87c327b6385d1eaf91b48bcd517bacd82663be35b89cdf13b5dd5ca61ad506bfbcc4a86fa923a93cde5b8fc06f1e6f4384c729d7446693a45e397221f1f86d01b1f74dc21c547e65e60ea221b7b32cebda0d8dda518c8b87b269547e904bc4f2b70dc36176bb8a59d4fa5bb88fc8ef777f405589e9b468709ace8f023bbe21707d548ceb3a47ace59d1e4d3add388bc2e7b3a845aaceb740fa7d67055a1f14db94e3fa659d08b6c27370bdd4afca478ea116fdd946413f9ae37017fbb23aa027555f7b170c85c7f02ac8eaf100cd55079d7b871a1e47ed7229bd0e751bdd93d3)
(pk 8 16 0x342f68f59cb3913668edd2adee557ef4cd511e624b439b92bdc1115ca2624bfb74347f5ee5e7e13ec4f6d546c316e4b46cb37c5fa53422fdd359c96231109586f2f1be4ad876e3f25fde20cd242e228c0196db8c38907d2cb59fa4ddcb9b0d1685197409d2956f69bb97530ca8657c9d47b2b3f492a2d3f97a1cc432db1fdcb61a34c51e5617eb73f0d5d0b7d1a3d3a21d9e144cfddb0e4a7c6853a968f0ddeabfbfdbf256a6df1f4a128fb0dee46111fea6c319de89f729aac5bceade2b19a54c9ffe50354107773a46d7228772cb73fd4dbe3393d3e24f))
(br 179
(pk 8 14 0x3ccdc8e39fd5e9b9a29f62885c667e7f318c663c41bb5053a6591dbdd7ef4c35597fe95dee37310cb377ea49a1134a26efd7a9298a758ddeaf757f26bf74fc9c6edea156792c3461caffc67ed547a248f2ba4dc6a85edc36a90484c6848f1640edc2a6fd372e6d531f192ada57191644e094e6f5a41f2896d1640dea630b95db86d182ed18e7abb18bdbc579cf618f63db762f590e47e17046ca723f654d120cea5ee297fa43)
(br 164
(pk 9 16 0xaab656da6f21a555b68727e08e3adf96d998eb719459c7265fe131fb956eaa154c994feff5bf2e3e0e5bbb7b4a31d4666faf2d666ab337d195d20a8f6d04c96df12d591f9aac96dba40adb7a92edc5e7b837a4dd8517857d2f517983009fa99b38281596ebbcc4cde37f2a418c612e6f7443eebd27bc795907d1318163d2a6925a37ab8368f69307ee872ba7436eb0e5964bbcc48d66fad735dacc96db6e654cb0ce917bd4960a57caf6f827a4651e2f057d065a7dc32d2f70bf5f0d6da1b94920d9f5b6251ec1ba2630977ec1ac1c9d2f518da4bdd68cdc5bc9ad0b886eb74a645b625302e87d564b32a8e9d5eeb33166b8374b342b3e540a22a0a1c371fb8a5fcaf6320892c376f59c6e1b99436159695758d9b2c31f2e87349bbd87ebca5c9fd1aef722110c8e5c4cc72e475582233b385f9cb71bb5d8aab732a4cfa87d5611dbf9c46377598bac9061ae3e72176f8117b8dc9b4b88c5c22db23e3593adaedb1af6e39733cedf1f3a87db38fcdfe5744d70ddaf670198e5071113b8d651dbc20e1b61adb1f1bc7a546fadcea93461f3dccc1cb2897d1a4e321dc8c7b7bfea0e45d63793d3)
(pk 8 17 0xf8c8f7a659d1072877b8cd5263f8d1bcfc2bce36e9de9872fa5e380db68fd31246ddb9c4e98edcb78f17f4c14ddcb9b0984ea6f439b8eed09548e1dc4b8e5d78ded0e6ed1e560ddf2fa19b366656f5fd1bf6dfa6015f43aac96cbc70e5f21a0a0666624b52f6e6ef706e1b17657f4252ec715944622edef4bfa7e047a64b7c99637fa62ca74960b6e8dee275cb7b91258af1767edf045596fa1ded3a36a5dbfef127))))
(br 193
(pk 0 0 0x0)
(br 107
(pk 7 19 0x11d53f0dfe9a304a4754fcfefde2af8cb08cfefd187e9bf457d715c3e870cfa6fd41c1d352e478b49d0d31664cad7b7b7e7b668e5f4d18dda0eae2e073346abfe3d9fa4ae036cb41c0f59dafd34781c1f8d435922b6096a3d961a90ed7b78d58747d31bf118f4392d67494bc49e01b8183dbe41dc6dd192f4c3d92c3637fb0232ad9aff57e1c2fd3127ed5c6ac3b5ede079b)
(br 167
(br 103
(br 164
(pk 8 13 0x1a467e2fd99624fecf2b6d0f7475679fcbc7b8bb545e33c2cca9f75fd9ca110d9d5671785c1b17e7b2c1e9745eeab7353e51a99b3cde3c27047d6576315cd7ec7e4e825aadd81d937162baf2751d579b7236add0f4cc4a4c5c33be3fc5716d50feecd9bc905c1eb05d4f6cf2bfd8aeb53eb2d070e59d1906fac98b49ba0362e2f759309d2359f4dc51198c1beb041dc5dbc8dd6f318b38b254bb322e2fcffd)
(br 156
(pk 7 15 0x3daf93575e2b54b4fc12af9c5716bce78479f82456218f4e997c92fb57af3235bfa1b6036543c7e4b24c541c2b5e8121beb1d437264a3f07a8f4eb4deb1763f72fac6a9d15c999649b7e4a155f594d5a4985567b79f5bdc1606dd4b78b233cc6bf3255db8af34bbdae525cffd17044de887f5a17a8d5b68c169885f3d82a1fe87d297869636db669d03cd4568fb79b)
(pk 9 16 0x7f466db5574cf3963cdc7d4785db985c5eb7855ec956bc580bd2e895ebd8bc8e806704a41078b8c6375e86ee884bd2f930f54bbe46cc8c5e25742ed757b6e2319215a1ca23298b7a5d7ab48387cf5fd2eb7037be8a415e91c95d45c4a5f9ffa02c3d125a1a8dc0f0ddcb07ddd345e0b9cdd60f25cf02eba6e5db746ad658c41cae6c7ac64192517d340d8dd8c941e75b9b7ef31798a1be9b756fe9f8b79995d9ed5059070cc2a42f428f679a969f872f4d2d679fb6c561e37ea92d079a9b68d2a4deefb02bc539db8845e0aadc56228d995ca632a576e63df1f83532c2b3a3f1413247cb7440482b49fb4fdf66575bf8f5a08959be2b2ec8c31df13be42e3f4a0afac97da628bdc591e8404989ca3fc5237990704dc53153e89f5ee0b20e4400dd35c590e2edf6b4ce7fef1)))
(pk 8 17 0x946ec23a9a2871fb0af43f0ac97763da63a9eff8fe95cc539c8673c13dc0b2c80e2557ab72207470d79b0d9c95d4950f79c6edf7d7e29a7b22041fd2b9c5ca1e7f72dee038868d2325bec6e15d6f3fc9928a1e9afd1912b767bebfc57164648b8bca53f8a3a961ceae2cbcdb2b8bcbc968b56e57463995c2e00682cfc06a8ede0b6d8bace1b0e4bc0ecb15c05b96331759d6f1781c3e003b4ecc5d961b60a4b8a3219c5968b38b8b4721b322b9d5e8bc318545c6293525cfc518fff507))
(pk 0 0 0x0))))))

def case_3_0_3_3_1 : List (Nat × Bool) := [(128, false), (129, true), (130, true), (131, false), (135, false), (136, true), (137, true), (138, false), (139, true), (140, false), (141, false), (142, false), (147, false), (148, false), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_3_1_closed :
    ClosedState 279 (0x400b0600000000000000000000000000000000, 0x4000000000000000000000000000000038748900000000000000000000000000000000) :=
(br 173
(br 100
(br 106
(pk 7 14 0x20d07cff723b09ab89dab54c8c69d584d5353ccadc578368352553d2318dabbe32d108bdab61a927e15c4220c166bd34fe9f745babc0f2341856a20bd1a3cd6d582bf2c62c9d359ba3c27240fb0cd7d30b0d5db8548c19c1bb0c97eb56ac854d610d377ec7e904fa67701b6ab10be55e6b47d3c0dab8ec9dabc17f)
(br 169
(pk 8 16 0x3dea7a3c3e14f8f1f0fb0f82d63b02ecd9da8dfd544ec3fef21daf099cf6d4c5742acd6bf0dab0f9afa68c014759ba63f1e61fe927820eda3b4f7e8fa0f9f6a3acc8cec6cd27553c7ca4ff506e9c7563919e319876187c11c39da61047ee361813254d61b8719c76a7a13b0e78d4f619b06c4dcaf24389b6aabb3e5823f8de9f719d9a465f2a78ec9b6153f4e6b13676fcbcdab26cca341e52f82ec221c7b3aaab250bda998139d1439b69a3909b4a9f74f96ad282566f59bb8c72d2b553f4e1eb56418521f1cbbd58ef36ae6c8353d2f99434716c5b50ba4c95224ebab611c926177b84672d5a75593d1f34e390e43ec1753b68c9)
(br 88
(pk 8 18 0x134b4fa7e6eaceb309d175d374387a7d1987685414fc7f59c782c8deef57bc1ec3076bf98e85c8aecffee2bb4e9bf0cff59bde1067e2be9e7687e09a715c7a4b63bde760f07d8720c4bb56177bcfc6acfc3f0447f46aff42b1e91b5e1eabe19ac49febfc2b938f7fd9b53e1dab6bf07a608e8c315a8ece5183b38e5e5ff5ea3f6d07b26173ebfd6a11483c11e85cc5b756768370d4655ef920da731bf83c15e15c349b1ee8af44b69f9db4f0c5430f935556b518d6e397890abd5ab5b8fd97d8b74de323a9e63d384757a86fd6d9b348e46d7aa1ea60f9d50e3f9dfcb564a6870b906756af4d254d58554f1f9260e5fc83a08cfe65103fdaa4dad33c3bb06b16aabc5dcc9)
(br 79
(pk 8 17 0xaab0b4147dd2850175986b1e76d3c7646fd1af078db428f4f96bc16e54f6191bf43c221176b4e3b0abf5ea8d07aba4a6b0f7ee087fde07dac7cb56fe72b0d07a159b6bf0c7285527fa8c60bfadc8ea7d30ba09b692e087c9adc8bd62e5cf735dd7f96e7f021ba4aceacdeaff9b397d2601886accfbfa6b1fa5764716e8dee3350c72e7a3b609f7f75db6e9ced08beed38af1875666b1aa252f8ccfa7e76d3c2675558eed6accc4054dd09ef2fdaecc05119a867555be5b500513d31020dabca6ace671da4d14495dce294f043ab61be58ab51d8d3e1a25efa7dd3b435ddb9092fbfc5baf58b5563f6ed599ad79134ff109fe9c1fbe48ebdf4f6d2d4c52d4761b4776b8aa1d59d043e7d49ee65105bda91f4e638a2acd8232453eeaced54d4fbd099a71995c609f49adb362fc9)
(pk 8 15 0x7b24d6d7b7204a8a99cd7afd7330585ac9f95af1982f0c062d79d3c96083cd723618f51f510832bf5e7f69c3948c8faf3fb4f7a0a292174a140a24ce92dacdf56a15668e4a9e4b6b31251a7526d6680d0a7a2b3b0942a3dfa3b3b5b916a25547dc29fa8347e0a933b3587fde304d6c3d39868fdc89fa60cc16143e7e9dac71f9f4d6c10ffbc6d250987819a343c8fdfb3607ccf5627e9d1d0942bf5b92a266937eebb051b1c7e41a4c14ecd61ff784e130f478c1930f91b0fa6f2ad0dced358476e1531376a54eb968935a0d7afbdfa0499eaa22695fbaf0f878fde0d517ca9e2b83e330ab5f862bfea751aa66be991)))))
(br 93
(br 92
(pk 8 17 0x99f5e2f7113c7277887926ba4a1ca785a96d9df3ac10d51f43a4def6093c1492d7055ab05eae99de04a559d3e36fa783bc288f47dfe0bbb99017b65b8adaeb784cc47eca36f76655be1a4c0349a1c43a3f7971dbc9183af05bb577637867bd3baef5ddd4fe9925ea3175dea37d52305adea6e8f93d77749af704ef6fa9e3f6d02933857309aea2918279b5148f824aaf45eac8d5b974d6f512d4c582dd98a390da7fef05ee574141f8ddde2e82ec8e0b579fa59b426389de46969dddfc87e477fa861f8d5debb8204ce6ed1eaed4f5e05aeb89037a4def3762e36599d26662eca25447c9f44c7f1e528b1df79f20a99c835dd5f29195bb49927af439338592ac9d158d4a682fde1d27a5)
(br 188
(pk 7 11 0x72ba622347b6a0d18edbc11b9760ddb3b46a5d5e4726eff9207ad35f23fbb06f4f770591dd0e8da46aaa61f0eff32492f941bd37f18ac4950fa36a86c7f25b772478da576ee7e54b04ed4791e7eca2b9f5516b91fbc11c39a86c46373bb8837ba6d65e4982d72ba48ee15f9dd18fd1fd39b)
(br 172
(pk 7 16 0x59de3eaa2b7bf44c73bdccdd82274fa72d4918893a9583ef029523519b0c535bc68d1fb075c353b63cdca1cef3e82ce63b48cfabbaf69c1dc868d44d3a4f4aca1bb04fa0b02c2eb82af5ec77369d0e5a2f6096a5ad38bdde943e028ac6e031f43c797605e7e8d159f50e226a47d30476f6e4fea7a5420cc9fcea39255cc5a9cb7687118f978ba6fbbc9)
(br 132
(pk 8 15 0x1762eede7d32ed36ae91c876a80ea4c6a4fd77fa31f9265bc6cdcdd9bb6543a748db904dbbe2a1c645e7e7d6e48c6e77db026935d10af5eff946371aaa7af1246e62d53f2305ee4fe15325e298b94b549229b8b56aeed0e5aaf5be7f65097bcc37c92dee16a1d92c7373f27a51bb5d3e8c5e5b773eaf42a2f3f6bf6cda0afdcda9297043e9a83e4905829ab964f07dda5d04a296a87c9ef309bfd0f251d4836f420e89a9d1146eee2ff703efec1049d4643e7df7db6e52494fcd7b728d37d3)
(br 180
(pk 8 16 0x3b4f1bc36b82d248f6bc2a2f6ee2b8f4367d44c96bed8ddc5ecbe54d377377db30dea4a09928a4a26e5bb88756f20cb8636d71788805ee41e5c311c56d65494a72caf377c13bc946e755ff1fb67e2bf703f8867323e4aa1ad5534de0b053bc77b5e9e5d86e5afc38f0583dc3054a778bf6dbb86ed5dcab51985d3b9fbe45edc86f0e49b925bba9ebd178877fc93129e92ddc262f2edd40fa1c15475e6623fa78e56a2f32ed0c14eba9941677ebc64fedddb969ce5f3986e655aa1c3e76aa65369dff260d)
(pk 9 18 0x18b92db37717b72f34d9ba9e12d3b96377f91243ad3ba6493b82e9e21e4b5d1814ddfc7f1274e7f3bcc71fd8ef798fe4c705d4d28993cd782925b677eec0adb3d25c1a23cfced13d82151b51af50faa7de7a974c169ee34abd7368fc0a98c560be0c7754582353b529a731c7b28dad3b968d2a2f5250feb9a78f1efea8f251fe09763d7776e45d7fe194f41bdeddd1a0b0f9ff4ca78f8defb69226e48ddb68c25a716beea78bc3e05ecbee179a80e3c16460f91f4c2d452f34492bfd9649defe230f828d7b517d49f439bbcfa1369ce62f4345dbde04f6f8b3efb98d28ca8704a73f772d946a870e80c3f249e74c6e233833777fa6da7f965924b053be0d0bb1b80fa3f93e8de4994ae779b916899af734aed9d2109e76889dec13047e3dcfd2fbc53fdc25ebdb94aa90f80821f3eaa5189e8341676b283e0ea1d8ad3aa269d2b041b8fdcc94b43332e287f5d1e5d8dd92b728f3efb8ae7d54c1bd32481d0187c1649370969c0505d3c2603178921d05ee5fc0de488875af05829de1ba48bea49e10e1d921f6b82c14ef83487397c92b51c9929eeb1e778f3717b917a1cca0a95db3aaf))))))
(br 86
(br 180
(pk 8 19 0x4506bf4576ac2d58b7e186e00cedf57eb280b3ddb5b2b815db1fd0d6acf28b2bb4ff5238bc57821f49aa2089b994e6c11587c176bd741f5d6bfe42f4be187bb37c363c96a5b113986cc0fd585b9a7ea8dbff1e3662b0551256ac1febcca7f19368057e56f6dafbb8ae6d6baa25e9ce3e9faa0da7e9d6da50b1afdb544dad38d7de906ddcfc73274dab6c169d511b63e9ffe140fbf9b6d666536ebdbbb4e1ea375bc50fe327559c6da7049b63e9f530f42ea1a25cdb3a4ad3ab8933b473d54ec78f895ab34e4ad5ff912a791456a7f3693ac136eefaa140874e6494bad39b45e47abb62cfa87c5945ab3122438dae6bf3b5858ffe1f46c7f1beccbad5b9eafac9)
(br 116
(pk 8 14 0xf4f96560b59bde5705717b578205aded8dcdc9bb6e4dad39e844794442a1d1b6831e4d9b5a72be0e18d9ef0dd3a7f36a6da7227c801a329325eb8473f9da2aff16a22d3ce82bd3f915e6d3b52d6d19a703dab0d3a6ed48f8a7bc1bfcc30bc7afa4188e6da717b1478f4e995f0c3a5aeb9915c6e72ec7462a76884cbcdb6c1e23436acbde0fd503def4e997bbbbfc84ddd32ac598e192e0c91b6ae0b608da47248feca39c6d768b75796bf770151bb5d5e76a39b1188e9fe415f7212ebac7ddc2efe62d78ddf54c5af73096af3688cd872f75188e9f14d70dad3916525b05b71f53)
(br 132
(pk 8 19 0x32ebc8ce4f6d813162f6cf4968def1f93af793c88137f9949c8ef90f79f91c95bd0a56720cdaf954f5e11ef4837bc9e146549b771350e15593e87dfd361fbfced09a6c1fef0186c1942bfade7d0d815fcb93dab7f6e4da13460304d283c49a56d86c355fceb8a1b09a6c2b566e7a0980acd2e9e8740a1f6d8bec599372393fd4fd6488e7681941679674286cfa1f7f0792f6c4703615f19dafe4b4dfa8f91ea4dead5bf8fa3d6acc22ed3380c2991ea4b6ac367b74dc1b3b50a7e706a9995fe372717837bd1c8fdef27a55b16fc301f240d8582aebfed80b969f89ec214162b4b82230da9e0fb563d4456f46e8412ff1b232bc260f9439df6d27770484ea6fe9b1364b867fd3)
(br 204
(pk 9 19 0x398fd2823a75b609ef5a96a3f74c3f657ca9b69ccf5c114a09e76a31b92adb0588c11b4a6ac92c8c1627e1836376bc782d93c4e5ae6d3a0d3b4d52c58282ca78b84baa8d66ba6a1ad4535335c945f517f0666c4f6216a2a64e1452d57f3b63c0868abac1a2f13a9ed3a24ed1da0a9da94e492c32bad3c7ba73602c96b8b45e471274c0bd664a73048bc5c58b0a27a4ef26e45e0b198da1d498da1452fff25ab6c3769d2a6c3e2f34f1e049da1da8da749978fe278245fb63cbef5b20d4df4c0f978012e537e5ced333610e8c8ea0d4ab1ca76a55a1a25c2baefca559b93cdb244e745d3730e49de2744c8e6d1f89c9695510caec28140b01ab0605499773f04d7aed13fde1af53d78ba77b5355c7a3354495aef79f84c4e83553c1019acd512a22a0309773b6aadae7ef541a27fbc6bb0444144cc2aacaaf0495aeca9bca89295e67ea685d50f)
(pk 9 19 0x3e64edbd5d37f3fc460addfe4f574e9e170de6c249b1197b5e8343fa4c8d577f2745d7ee5c9e267cace07c17e56a7c9074f7f1eb25af06e9c2574c36e67553cb4da608bd515d2a24f0759d76aa2bafaff369689c4c6b9da1362ad2ae91d1adb2a26dc7493d33f07eddc2627ab86bc4c292c09f5def193d28942623b5613921b3223b6cab0f0e647151fba619aa232a7aa627bdfa700a7e96f506393c9dfe9565a2f136ee5692469b44f09ea99689cda2624edb5cfc543771ddf22f6e70d84fa0909c946f4c3c3e4775b13c5e3e9b5864aa2e9bf8c56112b302d3c5a2351bc91e17862cda7cee686297f093b4057e5d976cbcd3cf2bd5fc4f1af07b77f92d7fa6c46279fce8a28489241bad3dea46c77167d7bc5e873bc944f325aed73248d7468ad79f95a93d1ee9a9e1111bd35ac274cef2dbe4317bb9f2c52f7fd38dad39869151e0b04f22e2a3c5585366de0dfe3682460689dae4f320449c9e7f1ba3dd3a880e327f162e93c9cb4da9b69cff53139d21)))))
(br 114
(pk 9 19 0xe2356dcbfedc9d0cdbc6b8c9014af9d3a63213b712a2fe23e348f811c30fea7adcee0a3fa46d8eb892cb7711c63648327fe217db61b1f353f0169e086b083a269f4ed6a872f54db9924d8bc17fa889a47b4f6b8ac7d866406d5e2e3e6341de370dead2691b2f5b8d29d5b8d83e9343b0cfa0d87fd5af2772fe4aed169daf929f3ad792d36272744528ac2ec3e2b4e83ed7ed87f4fa885ed99848af5ddbfc00d8794dee5cee9e1f1d75ed580fed8bc7eb56adff73a46a1f4bb6e5511ab3d0fb73b76e308d4593b29edceec140a05c2bac70f9acc15db3a24cec664d8511a8abc6c0a5b3fb722dc3e76d2892d8882b5fb66d8cc1d82ce81748d8b6a89c5518ce7d6d9110d3f801a1b693eb723f4fa9861a1ad4759936b78bb692f38a758e76b0da78f9ab0e47c1466b75230cd2b7ba0e5f4d8ba7ba9d8c8ed0b24dc34e673a60845ae473aa675d08aeb5fd360b6ea632199b9db0d5b9c334ef95d1aaa6e0cee4c68dc36b2a583fc3c68ea17b72fad660eface34ec2a33608ed36f7607191d95b6965d4d92c64666f8616f3f9dc4d49b28c9673f92665afe9911bfd)
(br 107
(br 103
(pk 7 12 0x573289a3303fd5511b01ad44441a57a7232583c6ee1e3f6d5b0ee0b6b303ced1bb6cbd03dccda7e963122876b2dab4b6cada703d13650583c23b7d94659727a53774da9e0f34b684f3aad3a6cdaf52513c9376ee28ed4665b3a8742bccb89ae28c3f62cf64906a9e0f03da72b1f8278d8d3b35b8ca82afb607b6c7a2b3f89f51c1)
(br 113
(pk 9 19 0xe8da341e03eddfe1522c387cc86f4f16f1b43b76d39b748236e5fbe5386816f6dccf71e282acd12d8ceec37aa03687081a269dedc2f2578a3199b953d2987da818b71d59eec72ae251b50efbb1c878ae6ee72b57a86ede16af5ab3d50dac5918ddd5991ac586c00d1c8cbe2fdd9b43c721b3f46ef50de1a46b161d944e225ccbbd66d2fdd1c4556e65dea350796eb17b63e7a232b80cfd0770e9cdd83c51b15dea03bb8a2113c3e769b5b909f060c76df159b72769b5a75703adc9da6d69cb7b4e6d3b7d43e37a51a16ebad3a6cee8c4b85bc9709757032326dc4ea2f6eedc8773989e9b467a6e1366f6f282578dfdf90d42de7a65caf1b6ecd2389e877ba7f0eb72ae6ef536b4f4f3b006330ffc874772ddd4f14fc343c03fb91f451bf41e65d6bf21180c1fb932ea79096a267a3f55c61a1d6e43c6a032523150360f198754f01faf4c1cab7feb1d09fb603570bcc41e9b586722eee2fba278781aceec3af7142e2f13f6c66e20b7c3eee76b961b3b19897fd8dc1)
(pk 9 17 0x1d42bb516c3a8ce09de561d87cef16445af510ae2329856760b4a306a2018e53d32eb78f94821e214b4a66db27bfc1d95aa2f51e8f92b2596a1b597f90b23e44cafe213d97e0d2aa2ca251dc2a5b1eaa2b70f03ccbadf6ce23b832e8e2baf07cd39dc1fb9e9a309b37079b56f00dff2d3eed0e7af50593627a9e3f09fb762c4df0e5732857439d4fc5eba371b957db0e888ae4346f92e65c8e166d8be826505e96b521a870595cbbb6770dceef6d362f373d334d39dc7684b92c6ae0f599f844965e77fa00fe4224736a7b5e2d2e9882baf0b15adc2bccbfc846c6cd2d0d48c4d717bb7f9953e6c3a7e88348edccbbf66daf53ec587f439e8554f03c3dfd75dcf4c15b2b6c1eef0bdfe7685cd38fe397755da71db5fd4d3f1cb0f057e59f8d76da7369da34e7ee99d46feee321717edfe8acee11c3d6e5d2eeee17179ff6c35086eee095b8bd4f0fe9974da9b69c768d7a6e1c5476affa2b8ce4ab3fb4e4fc11b)))
(br 79
(br 198
(br 98
(pk 9 15 0x859a443e2f6bc4f1af754d99429b5a75d36def13c32da9684f6d95cb42c4b6bdd34996ca209e26579b513ef22baff1b6f336af477713b75e7127b4e15282bcfe27c4048995e6d7bd970bd254e92d94cbdab4e12de5f788ef34d8c4c6bd714dbb4bff40983b91f5ecb6a7d69c41b3a4d9da4bfa65dc4bea4ec27bca51bc421f3e85ead4866c05dd5e93c5ec40531d3b1c1edb5ab151404d750a245b531193e8f182a78d36d3496f79949adb4de1527790278bd8b3383aea0b239410ed065f6524381be75592f25af5f41fd958b6a1dc4ff79f4e2fd3fab2f34d97bca17a8def789f17eb6d29dad8a0cd87718b81bc4d9d5bcae1b3b5b8da7f1daf7a6cbc09f6a5eaab01561457a8b76b21e9149e5fe056cc8efe9b369ef69c762f24d6d621f2d4bc8f43ee31e553313f7de17ade65dc1b8bf44edfeea7bc1456aaca7462761bbf7e9dc45e0f53bfae336d7e26d8c26e36f26c837de5e9da5fbb5660aa744f5bab256526763a826b8cdba13284d8ef97e867543419c89228afc76c4ea1232e372944c5ff86a6e74d08eefdf787d49cebde65dfebd5a9da5f0ec9)
(pk 7 15 0x1c528586c3edb3b95e044fbeddb4ac63c93bc176dd31107e6d0a92a9b6c94447c70444c8e164f4a1e1d44c2f96b34fa570f1afa94ebbc0f0fccaa09f4164b279108405bac6712c9e15252bb469cac64fe4b1174c5b60ba6f784ea1a650f95ebceee3293e482f6e0d1fc2f03d7be67755aab326531343a98c905b59af704ba3a8ff776bc5e1d6341eff93b6332511fd))
(br 191
(pk 8 16 0x14f7bd5313c3e02cedb9493bd5ce273318bc4f0e65d9977e83c5a7de0d2db924d4d194f103506b6c4f7e8a789e16b6930e0c55187dea0551cd971dba4e493a3f93b6f515add0693649a9a30aaff5a4eee88813cadb616920f7fbf43f7e8964709a30b617ab10f3d7e755d27f06d2dc8460f2d3ebb49d32e4f495da9a51fbef7aa7413cc923c1ae58d5fa3f9b3f7491a27bf7043164db8b24a9d13ea609f52f5a7e9c477e88c7e1fba20f7bd2d25a42dda724f728e482c443f5353db4d39b48d2bdfac13b553b713c5e711282aa4aeba7948fbf72bb36836eae34af54dfa236e16cda8c5b1f60bf4fd23929c7ef08e5746768fc4582fd004f2eb731b8abf63ade68a3608287e4cd99)
(pk 9 20 0x4a6d6de0b56b50fe3fc11d5a741b520dfe919d8d391e29265b66917566ddac912c535b64a29f6acd65053dd525a43ac5c5175f8b3b69cd97c8d1416c3c9a9d548fe95a723bc924da2b2592919d851756a20d4bec51fc96be3cbcc6d85ba647979c94e35b975ea753bc4493da7799869b44495ffaf4dc1bd5c6852829243ed374d134da8278fdeb8222926d0fa4da71b782ff0775eae5a09e8dea8791588daa4daf0fd0c7eebf3831241e1db5c50151a487c5723490fc7969dd4f597c7541a3041f74560a4f114d8462336750784724449f6a36ae801462c3aeac536aef066dd4d38dffaf4501e192be3caaec8a9313ade86d344a0caa64a3da90a2ddfe6d0f067531946b618a75462fab31992d36a2a6c13bc2bef13a47ef75118fdb75f79076a5f797a56031a84fdb2d427a57bd3a275c5d6a68c34e27af6a665d1c93b13)))
(br 72
(pk 9 17 0x3f8ad522485c295482c3f3a1117a487f893c158bd6a64feed239eadb83435c9ee98bd363a9cb80f553672ef50baac29b35308cbb55e196f2456d8924f3689f553613c31649834ed149082e741117895920a4f4d82f920a5a4eadb5eed0c9d1837891c11c8b6def5a8bd2aa5ae1f4965d196a1b577048dd30cc15269d5d7ad4ebc4e15c66930fc94a60ceb82d4aa20b278781b6b94f92ae24eeefeaea94d82c8c4e7ab692b282b9305eac34fab6f043355d268cda26ebebd6a1143c43c82d6b3afee22a216db250da470f77a49fb480f755ab6cfe9306839572f2b51fba82cca7f7685ff065e0cbdf9638e51bd47ea3059fa2be5f4983cef0d836b83256513b37bb3b51ad9149128fc72f9de9436446bfd47eebf6d378237227ceb8b608e33613c7754dfadcfbda747255c1b4ed1ca35b1fbde0f54c4f162caedca312e0f1fb6e4aa23e354161e57a6da7005f06329295b66a04d4fa89b43cfd3a3de936aa301fdc616cba75252aa2058adab5207e093da40e96a8cef2d60b769d2dbb4469d3bdb6c14913c221b2d7cb047ed3a78342b1)
(br 65
(br 177
(pk 8 13 0x2f4968c233b6ac4692d7c9eb86c354f1a4d6dbb6bca886293a6c8e4bc74629a373b0b03e8e9a37736d59a6f16486f762b1dedb53d88dbaf1bb12edb0df48693bbe51b8b4f92496b339d49dab8f7874c478d4f2d81f44d5acc4a4a7e29a3b877de033b6c1b763b92c95acc3b030dabb04305ef0305ad9344a250f01f5125a311c96250f717798325944a325715e9ed39fc4a7f36b4e1b3f0d46ef7918654f2b87de807e16ac361d60b5e4c985)
(pk 9 16 0x1f85355bd8e034e8a99ddef41a27ed8350b793e756ed2e324dcca2a67749db5774c0ef40d9d1523b2f6baf5b66e3e1264a372b855d270f9b40a6bd49b5d3d78d79d12edb05bde0ac107cc582f7ad414c8a949256ace82d82f7dd305b751278785d5b6d8b83e3d2f12800687b4b97bd07a16d4d7895525bbdabb74c5e1d02b6d531781ef7d482cd7825ccba56f4b40785b5178740f5a81e158e2f03c6af78bea7ca52f9823d13a4e1f212dccb9b5a70ad21d81ed7a744e65ede69d6d6e5ea6c6495a713c5e1da9a185b3695c2b1c5e09e2f0f2b82d2ba666563283d244e6d74ce29d750eb1466650f9d32f07f0677802d0cea1d5e71442b6ec0bef4e9341f2f09e0f2beb991cb8fe061387cab6bc46ff7f2e9bd6aa96bc24643e06d707901ab507bafc07c83cbeee755e138a181cd9db6e69c3534edaf3bcbd74224ea3164f6131a6d6f88492f769b597f9175941e13cdad3a50fba64eadccb83cfee27ca650fb893e493a325be9c1e35512171ddc7e42bdd4fed383e5593d6ea60fe761f00fe4433a137883dd3a8a3))
(pk 8 11 0x12518fd4f397db694da749355a76ad6d27ae056bd4189aca235b060c67652b07e8376c5636fd36c8e4b4676163046d246bc9ddaa423f5496db11ea3662b34dbaea8ebc5e8fc8c2cdb92fd3b57397c6dc5aeca576d8c9ae16d1b776b934256d53d943c46db250789b4639269b64a46af242b233af2f828b5daa6bf5e55ca9257a92c1ecaef1b5a7544fee58d44adb0db96a8894ec6a7e2d9b551a78585)))))))))
(br 188
(br 165
(br 156
(pk 6 10 0x1b47746b6dbb36c66bda8e0b3e6db65a7334ef8d02d112afa3b83dcdab055b2860596d36e6d5f4d195115e395cc2e8cfbb35b668db730985f049e8f)
(br 114
(pk 6 11 0x16b6dbf2bcdb0a389a98cfc565d758bb362b5b06c5626b7e2233546a6e59e5394363fdf96a861e9ff6c29b82d1dfed1a7ab16c1758774db046c1daa876df8886e6d8353fd)
(pk 9 18 0x7e8da69ce6b51bdec102cb55456b06a4461fad88c1e3fa9608534d1d59e5491d4766f918a7617355b97f95aba61d82e7ad0bd0f2d0ac7c13aceb15ad4aa5a169541f6af78fd7a16a41f85c136d5200e80cee7ab55265d5146373b1399ce9bf4756af76a8b04cf60aeb28c71fba8a699502ae0fb52160af661a7815ab3cda698beb519d9bb135531981e3f16bc536a1b4f52698fec11ffe8772e8fc3c0fa90551f955e9d36e2a907fec1be7cb62d17e6d96bebfd8eb51f80fc127b2f81dc9e689685b889b1a67519ad3a189e56f2936bae28d2d3ba31a71f9fc6c5a8ff4efe4db54bacc75d54c52f5fc86712a63a07219d756a3fa99f2d8a1f067f59dfe9b639c180f57ad40bfdf47e6cc4fdd50c17049ecbe06aa8a042c9ecd54856c72074eaf9cd6ad30589e0a5b7941764d08150d6b4db6a9ca9dccba31f9d89c387774c664385a42373b9b3d83b463341a3695ffa0eaf97bcda8cec66016af3d758179ffab5ea2b00be9e2bff074e0d11a7566cd613aa33b8a68fd9e02eff6d1f87a0d1a95cff8233058dc29b61bc642cd3ba05a62b0f6160a4f61f82e980b5a2d6b3c169a3de4337fb53fb)))
(br 157
(br 156
(pk 5 13 0x46d117057e06da2ef346879b6d9274e6b6eed2df)
(br 191
(pk 7 15 0x924513d523f51aa527896877af56bbb24e78d125526bd41a872bf68c91596a096adc5851d2e2206c2e18b79b092ae27c662ba26ab3a2c57ab8ac1862da32475e287ea4c96865c6318ed4c0d6ad18fe496aa62b6d9b153199b314953f74a343ef513f5980bf954c463554e6c7fd255689a47e2f47cea2101a6c7ed2af3f5b5683b369dea94657a7)
(pk 9 19 0x125a71b636a934e8a64308cc99b229fdc4fd19d3d0434bac6d1bfa1f26c76d214b6c3f240e9687ea7761116ef8ada46e9b0ed79d3d4c920e74914563fb4ad114e8b3c17caf5a3f64e9b5d38322b1b1eba6489e34ea9e98db7ae992d61ff0da5530b5fff5531fbe057f55f5d2f24b8cf6fb43b09969c1de9c8d52b58e6189474e7e778a9eb61bed533703d6b1d8768ee8a2d9be5ab38733c9e5bf33c651ff2bca1d70ed6c35480c36f943b26d66f141b9dea90aa222b3b8de3c0ae346f6a8f548bf0ba2f12396b486d2d1ca864747a7033b506cefadbb9d65a57a954c0fb067936a148c96b4ec2470330e826b43bcdef925a32d3b0aa5e5714611caf21ad7b52d5e6173ecfccbb4014a3a5c66d41b176992a98366fe42d5528f1c906569323c6e47aa4adaedda0be2a1b66472d69092fd87b508f76c767815c3dab77a5facda5b3615e2cc76fe1aee33f0885f492383bad4d8add16900c5e66e82d66e5dd36915e7da8465647691f99d38cffd26e483f1f21db68d92378f13d53ab21)))
(br 151
(br 160
(pk 7 14 0x3f04078ac7924927969d3a9dd0d3246ea88cb8375ad85ab36c6a0b638dc7e183790f1b8ec28370effa3fd20a3afcf974d315766735c686b8d17c67fe8fc7721adb8327fc74ce7fe43)
(br 158
(pk 7 11 0x31c6583745b0676772e56eb49d3854d8e938233740a1596bd69352c163b1056c7c13bc644e1c1d7a7b53e95e7dd775247f52db01c909dc676cdf2b8cb1e7f05acdf6096d020bb7f5643)
(pk 9 21 0x193f91ba668bf4e6923166919bf0bbf8c92582dfc68141d3f8f51765159e343d793fbf417830e23409fc7e60a4ba6bca0ca9fd907fc098b938d50db43c6785c0c0f45d3eda141a27fff8720c281b338785c192e9fd8c28c1de341dc11a841b6ba602edacf0a8da6490ce98d32410a5105c6b4971bfd6e0fd86b32bf07ec360cdbecf920b3bcf524fd9ec77c17f74cd45640ad41b565d6cf67ff84c2eb568bd46a06705cf967a1a4fb7ed17a859233159de328ca9ac91921c670240bd47a2ecb35211e056a2d4ee3151cfe45ff19cce49164561fe260663815e90d6c2d44c2f818177fc9984239ded59e11fee51031598fac20da32460d52f5e9a30b6e8c91da432c56a0b51cdb289556706387c10b899cfed5e0e7c68175a328ffc2a6b484fe198e5477bc36633f8d1159a09f4cc8ccfa9ad931ab3ee788a7c2c3599cb719163472df872f4c72d12b2394ffcb7cbde362d5d1cbd3a9e0fdfe810a3b52bc6299e7f1720e4842f791a4be7f583f649549681ff591d4a4dab05ac74f4d2517c6ca435f5bf4c867e01adf3bcca45f84cc48b8a7e99b560c38c5609a23992148c122b4c9bc82cfb74c6a7eb5ff8374ec7)))
(br 155
(br 166
(pk 9 15 0xcf1d997fb548678cc383b24ef1dba6a90d9a8e6fb09b5654cd6af286f9617dab9ae2a41b39c9c523dae5ba9b1d5e1951b21a2fdaf247b2dd4e8774663ed1f531475aea5c6a26e21df6d792a90c33833c905aa6e8f9478d8842d50e72e28bfe5be4af07e431ff7a7036fb922cb6fe9537a8a97349a187cd31ccd3575abb4ba5788e3b66da8952e3b532fbcd77ed522bc8ce923bc820c874199e36ecb23ba1a0ef208cc3ba1ad624ba60ce5d5ab19dbf6fdc50dc06f32bced0936aa9b44d6e9fd8af0bb54d5172d4136b44d595c822d95367b8c924bd5538796ad0d6200cf24b5846e065aa7da7610adf69f031dd1c698cdfa76833f78ee5d482d30dfd801e9da663c3cd71f90c563b3e876a033bd412d715beccb8b14af7c819de795ea470e36bb8e9c0e5920cf8ac73bdeada26031d0da20676b99669dae5dccb40372ecd31e9dab21a3)
(pk 9 18 0x656cc4d68d513ed0cac44a31ba7ca8959f3ae8e25444b6778b5c73bc836133297555b7e4195da20effd530b234d320c8fa89585f84daa8a553fdcd1bc3ecd46c26aa3c26bac71ad0e8fa8d487d7ec784ea6b4689de79b35f5869855c370d3877f906cab0d94952561dc6a2c9cc562a9aea67f1e91d46ede2fb10c5d755a8ee16d524189832d75b5447774c64f1a2133684ab75ff09858caf40b7cbe20f6ef5b2ab144cda8cad147e18dff2641af466335b5742604f0fd4699068d397fc431dcbd5d2af2e634600c397672b0daadd27a38421db5f14210d9ae6b23d8ae9b5ea61b7f353bcb6a91f262ffa887cd6241a89adbba974cb616a773ed70f69d9ef5b7a81a8eb5df71421a7d0eb5317a9eb523b862fad75b06af6aa48f3ed70d44366ab2f97fbe9db44874f8eeef460a690b3c4fc3ab2c37d85b34e9817e7cef3d54dbb3bfeadd38b38ca2b3cb47ebd74edb0cfd351cc64fd815a3d9a4b5c6435cb61db8c8322a3ff86d27cd1479319027e1c368afe6a062b8f2f487ab))
(br 167
(br 156
(pk 7 13 0xba1db7edbb6bb6c17ad836fc83823068ea1c67f6dd819fc62e5a945c1af6a214cf1941bdedf83a3333f4eb6e981b1701b0bde368a06a35793d678bb5c28cf7bc95d8d495438f6873725184660d457a322e4f69)
(pk 9 17 0xddaa26d34e5b6dbf4fe69d51c17783e34a88c6bf47fc5a4566987f360fb4bc97eb699056d29b6debb04555d11b7edb49455a8b5f7e68ae7cd39148c1fdb5767cc9e30674e69f5dea37609823734c2b6cfd1430f3fbf5b574d3230d836d1fb4e46aadb922e05bcb368de9c146edb05ce0da5a32456c45abacdd3abed233faf51bb0403cfc6b8215b60fe8eaeaf466b491cc6e865b57b0edb9243f62f3247e23794bcb7e1fb7e7f1766ae8db6c66de4693c7bf2e3322f6a40ab6ef0166aba73548f50e9794a273195dddc3c2376d26fb93fb830e0dd516daa22b6daf2ddc3cff820b0ae986e69e36a48d0fbdfe08cb3d9aba6a36f040645050f1bc90d3cf019af511915a399c7dc954416d3ba6f515aa467e082c561967b5c8334df6143c23e781f2553fa0c5868b9a3b08c88e3b82dfa32aca4cf64515b6a3907fc0cf4e555d20fedb62cb88664fb6c2bfc071a1d1bbb0371bd7aa1a1db42926ba1bc19222906ff1068d74c85c4fcd454464fdbf1f1af77e9336ea2147f5d926e2d49b0422364f8cb05ae1b574fb0e4defdae0da1ccfec1eb8c3c6c9fd8f))
(pk 9 19 0x15ef8c8ac22e221dba605678ec7d3eb4922b0bee996cb45475dacba2b3b5d544160a5b565bf7942d3b5d6fc14b65d2de99dc5935c3816be91415ae873b69b7e23bde0da4d5923b0b440ced79201aef4c17f68c2356b4dd307d19932bb11af267bba6091dae5af79d87d565aeb5a7f7fa05d6a3375a72d57789c47f69c4ce6622da48620b4a2bddb49c1bb0e71093922b476d82c0795c77db496be0dd6b2781ebcbcda4fe768e9f13a6d38c8c1db34d25d389047926ec1f3bad6c3bb815df6d61b47dd710985d6b25bf0c5b52fcfa170d98d44b624e296ba65b398c85938c91174dac699596fd6dd33587ca772bf153e0ee1bb506734413261c174382d43b4ceea21b1bb7e037aabb9534d7b25d3fb463d8886ce58e5fbd1e4232972c2cfbd8feff4926b6b8b262e204df66b47c932ed9b))))))
(br 183
(br 96
(br 158
(pk 8 17 0x4aeb54552275d3b430eeb7d2aa42f13ad898e0e87745ed5b7eeb13adaa22de26bd6f8062d03789b7d9e8692e414a50dab5d6bc8a769cbcc59792ad382aa42398b0f6846b12d3939ac8a273a0970c26629f07adfbed5843528ef4e7700f4718c1ebd5668676ad93e3ba9544c32a43ced6784d3e6393a5c75547cae313adaa423b42f9bd13bdc774e827238c5aa44d286b96c765f89dd6ac0f687670b3229b91eae89daba1ce91c35a7d86cf472ce9c841ad4c2061caa229476d589702fe1d71a54ab528a0d677a56b830c4d2b6f1d9572b346fc84a951d8d6f95517a1a25f5e2512e2575bbc445b548c929798677ee416d1899ac64f920d28ed1b5376f11d70e0a17b8b58ccc34ebdc8e76ad86ad542f6313b8a30128fee9597)
(pk 8 15 0x1dd9a97c8381616af89adee356c3a7639ac120abcc9569554cb8d58bf7db93687beda51c059b2291e4605a95d1de691effd59ac7584d0f2f8df23b90b5d85fa4cba387b618ed14d7022f6bc15abe2f3093708cef1e6aa5a293b8c372c8d54c76baf51eb5d4466e119ca3dbf759dea9dcb3425668dea633528dc766bada346c088cef1947a7502b782821469d34dee5ba9bfe6c4a376fcf65b1d82ed2a7414519c6e5b54850cecd7521dc1e3d67a57b8ddbf02ff2cf0796ad8985b219b465eed1c51b4e2aac4fa707b5632bab781e13138ddf2c37ba35b359a707f4cd246eb79b4e69dfef326da71ecebe4779da6517e359b98e9079085ed586b2f6ad068d75ae89dffc6a60d))
(br 82
(br 158
(pk 8 16 0x4389c367f6fb562cec58ec276ae860eb516e459a31b9867cad3906172e966f76ad1c93bc03ee89b7c1265dab27c268c153e4b52e65df30e41f14a38b58ea3585f1bc089d4a2811a3484b3a77c8d778e899fd1c179385d0f1332e638bcc78b56274aa794f2381c68c6e0a0f13a9d784a951d877e1be476a9dc8896c2e2675b4fa346e944d62353089a5da1191092f91c4c57bf8938613449acc4ea77aa4097b4833fa5e25eed)
(br 152
(pk 8 15 0x3b61a1cd11bb7e22778a94788fb79b8c347dbc77252a75dc96c1b92e38f9254a96e4aa492225b1fd2a381095f51935b8bcd9fd7241b194a9ef8b24c5525a8c9d0af929d2da3810524989c6a479a28fb444b35c48f255264b7537fcd8ea321973336d27f0bd3cd2e2fb50c725b0d6fbb165b4a1fc97f4bda65c193ffc885edd36825bd1afb01e6b46fc8cce80ceff7bd2cce7bc322dba8dd87e4a088e8551c4a2af7f1fc7f6685e496f89f69d31668b25b9b4621c653e6b23a6d1b4837e2954fa92f)
(pk 9 17 0x35ed5b726d0668ee8b022f6ac141dc0ebf89b49b1f2a9191de6f0b3412d58216fc64777f9acb21410a81e4266b92e98ec6e5bf4a84cd751fbd3a3a36920552195dd2ff0987b605b96bd9ab38af6905c36ad1fc5e61d6743974e16cdab6bc169e12349191df336f312c14329b17bac8e9a45e0a091b38a31363217e98fa9c24e91bedffab8937010c94ab0511d2e9d53fb3edeb27727796dab54d754f36929938daa0b1fa42d1b51e92ba2f57fd85a45d3aa7c4d4277d9069d6fd8459a9eff019b3f4b7e5fb90bc8371d5aeb66175b36ac6c5fb1f4d3e484ee35337124b6640c59096fd819c12138bcd666a48ddaac2ba2f36fdabcd581dd2bb93e5ab022fdab45178d6b78a37f37205ed5e9f50b307813ab46b66b3ed869d0cd9d6bd41eb2da307f4c32475d66b484665f6657f9a412e22fab166c70fb2f6fb1dd7a48dc417191d6af7162d591e6f732418ebc4c596cc04e48de75e60f57824f90506e7d84ef1be904dffc6a60d)))
(br 103
(br 153
(pk 7 14 0x154d5290fc5ee4f36862c97c79a62a92dbb51257b88ca336aa336c2611d865193daf78ecb61776b98670ce827b2a2586a29b36d3c5442755fee3b1eed3fb4a087dd6c10a8e9a995ef1efe13078e61350d524f6127)
(br 151
(pk 7 13 0x12f975532e0f23862a5f754b58dc6979a5779f8ef5e46c2549948e1f63bc5d247347087f548764f9d2d239bffb46274fe4695a4d352efd393e32137fbad93e6b5e95714ef7f078cb8ee77bec37d2d783cfcb16897bc76d78fc9f4f)
(br 159
(pk 8 17 0x43854661f89e76e2bac4ce261519bac52154fc7b544666f1e09f3a3de763db66d61872f732b7d863d1a4ff14d14ad63b30f893c8e65449dad23f6699ad5b98ecdfb34ff4784d86e65a396881d08aff6687476963dcca8920d9aaa9b334ed20dccb7e4554d8b4ca41b57c5f75114808783d0b55b35a46561d45d67e3e52aa29d2794f257691e2eb84a904ca46e353f1cbe2a246a94552a5d6731af5ab7c93cff8349c23756ad8665118dda6a26fb89ef69a4f3b47592d545a135443dc5a4fd28d9e2954199f91d9a2a9cd8c3895e528d75b5843879f819879f8a53662360c3f23ba98a289c4c46238d251546e97dd7ff52ef)
(pk 8 17 0x53dc45b834b4e29f1172d84fb6988c6eff13aaf69fdd28314b6747721f751d798535846ffeb67da9e4e8d9aaffb1df7389bc7bf95277b76a88dc1304cd432e2e13893bf660f3f04df26280cc84af1dce97ed664be0f13e5d7a4f1e6e0e4968551f93b5c64290ba50fed23f4a9b2f6490b08f5f7078dde621def4dce8295507a31de320b9dfb303d1da5286d4db66645e37d8bbce49bf03a7783c56a5886efb34d524a251bd441dfdcaa371fa6cf29b34db2f33aa2cf4de4a873282e6d4da33be8e88d12c29b41abc68a244bed8537e63f9cb91c8a419dee6c29b21ff2f4b410cebfd8efbb4b88aa129afdb89f9f60939585a5c4de3f566b))))
(br 152
(br 169
(pk 9 16 0x3d714b7a6c93bcf9334b61a8dc1b2de9b41186a28b7eacccf244f18623e1cd30de9b24874fbde0ffd3bc592860e855fa37a9336f06e0b9ac8684c6b37d34cf0bb72099accf2db35594346fa69f3b95642e33f66b079f21b3706799e4a8e8b22d93e74549ad796ab7f989c96c2bc6e18b079ace5924b0dc728993c1bbec5dc1b72cbea999c35d4a55b3c10ce819c9e591accf5e5597bdf61701243675efa082e7bd0ed6f72ab92055719f9d04d43d77f23e5ad0d13a275ad0ed0f109dbdefcf27e9a94438c68ecf89a62bef7275037e27f578f96783c4c6e578af1bb378ebb4af56fcf74d8ecdfff82f8627fedfe1436fc53f2ca0be1a1eb237ff2cac314a0d0bb7fc57a63079ccc657bfaf42e7365d1440492fb0899cdf66ff8aa6af192ac475fc8ecf5e83ce67b42706aa8fec2cde221dbf474e94359c6df906c226cbe1a275f7f2df9c5f7c5b3c1911d561c346bff6cb90c90cab2cf6fc7aff37e3d8571495667e419087dcc6550bfc93af7a7c7641b133ffdccff19706cde218b352a37e339a579f3848fed0848ec206f9e9fb7af4d7ec6979bfd334c4d61f26b3d32eff7ac3c92593edc9dd484fa341df8120a98dc53627a868a2ac8bada3)
(br 159
(pk 7 14 0x1aec4f2bda40cdaf5ea437478877ffe84ea40f27f58fd1bd4cef13c54eb9fe373b46c30439dc6ffa1361a335a3c4b468148777ef7d4f59a11bfc68ce729c0d1bb48f4775243d4c23a652ff43a33a308844e6fd1236b4823b6b8dd864f4bc40ead71e3b7300a6538f6b0dea41fd74f)
(pk 9 17 0x12e3952062d2a3552aa87116b1b894a9a7519131effaf51ee8f3dfece91cc5238474fb29a67b2d8a4fd1daa71c067678a9a6386b55525ad72399249effaa90ca57fcb4d09a38d7edfb1a5d1cdb4b08e624b5cfee76f0ba6c2a9ee370dc931359a6108f7b8df2aa373fc7b9a6e769e2498ff5ea6b0f69263fafb9d3bd522bdf61eec7da2bc0a59b8e63f21bb1d2ffa8c47a1ea6733161a21daf258e4914a259b1e7543956a677ceaa49277b1c96076a46389b5c0ef3a379f8fa9a50ea870ab371d24669157d12d1bb44f91bf6b89cce154f8f6d62339fd296f0c528f884d99b7a351efb1f3fe2ab9a6e769f02315f3248ea904798b59c6b8ef223a4c392552641d99f261d52c22bd86c2a91ba5d18114cec7f5860b8ec1d0cb1e1cd724ef0596b47d4f59243704763538da1c31243a631e23fac764981119799227a54ef8718646a77e6493ab7a8294ef7e803bc1c6c98f551414e98a1d0225d28fcef4791e3b9)))
(br 159
(pk 9 20 0x966386778f5748453f14ef453f4ea0d3ed36049f262d5bfcba8e0765e42ff09733182590ebae5e83fabdf974e6f3426e20f4f622df989acdc776af8bcdd3090af9b471c5ab7d910970efb3bfd81005f1be6fcb1823f262d5b9beff4d6c309ba706a30fc22b7da4c61c43fc989bf4b250ccdcfc1b8fc8fe5a60deb3287e1f87ef63775ff84b6972c6a7e46d68fd72347a43bac7a477109a0d468f3ba9094888e753f714124d9d476a78a75c4d9137f5f36a60e68c9c46c3089ab46dba88ef5cc4d608c8bac7122ebf9871b81b9fb56443f5debf708c3a3e519e89a3b75e19898a0e8baca3f504148f47e1d211660781483a8ac53d7441dc6e0f3f049064731af4c52f08852372af1f93158e87116fd4dad2835e75c5183c7a2675aa62303c8ea7ae62d7524f)
(br 166
(br 61
(pk 8 18 0xc6c257908ee6b2c9a5c5fe2f30ccbb4e6b566b2e85d198117abcb2d58ee134737021698fd38dc9f716ac9f6acde49517fb72eb6aea4fc7b8d48838c7706773d6ff72e9f1b0f53a6e870ab977fb569f1b2db5e492ceb1bd493ecd0a989b48f5303b0ca82f6a5f630e15e3d1539559f72bffe8ff4116204cc86d74476166b174e5ee2eb3347ee24e31238fdc457d8caf711ebe7da497caa4cee60d)
(pk 9 16 0x2a6d59082575dba657b192487ec922695e336154bad74c31db3c6447f61332eeb473723cef74cc663e2b57f69451e734fc91392c1acfbaea4fc05f90abdc51aa41ffed63466dd5aa67b99754b89b96fe48d5a308e1daf255312218118cfb6fdab36a7e4b0bfc4eba25d49ffe87fb5615fd357d33bd193e3d574cb7ec713ac5bf1eee61c6e3177217c67be52f9753adf91a1a332ffb920edab469f1bd4c1a6971799e7026e5755379a0485ab19ba740b563732e8e11e3b7e8cf7247d39f66d6add63e5fb29e37b992e2271519f491dbaea4fc3ec57491c7e1305fa76ac85c60d3b99ac6456ab1dd6c2bd46d9b499b7466b1b0e9c37d174d8d184c2af72eb2e2c8364a26bf0e35d54dfed5bad8d87f51c085ed30d8514648e638f74c7d8d772d217611388ed237fba71b41b70d87ed6f3dff605a40be1b5bfac23feb48874e317edfadbb939c90cc96157e8d6f792faea4fc30d8e4925c5868cef06fc8674268cff372386ea5d33ac62330ed387cfb58da7ff24e1fec1b41))
(pk 9 20 0x166dcaa78beec320d7e86c260b39f0492b5c64da1943ee649bee3533720da76823f4b31d637b992db3f6a728e1aa935859b5cdaa987f548dd8687b994c0fd872ce7f15ae1b86eeb924b54ee4edab0a1e9a8f198dc9c468dfe586fb2f239b5be3a6422e3bc8522cccb8e9c198ec333bcd6c31dee74e7ea9047544874ee989f338f549de5bd58f947aa6a91da7c27c5b907ffd550993826084cbf8ccfb1b962e19de5b330d9f86e48ab27786d1a5b4f99919fc67f74f021c49db904b568c13a935c1a08ff794d5125115411e3eb114fb09a6d58bc8abfdfb1ef1e8346e70cdfc7816695defc77d69f311ca83567615d6ac5e69fdfe8d89c6d7a70f73148e1731fd35e9c3fe3989969e59b7dc43eff4cac31e63ab16f317f34ef76fb5477d62867a2cd79316b3ac2510e9cfd8e6d0fc5ec2b3d3db7f7b9920f61fb56bae32996cde3cc4262fa93f4309b84d3cda735d6f91d9b53d277)))))))
(br 168
(br 158
(pk 9 16 0x389ab4084dde618c74aac77c36782a5131bcaaa00dd7ee635eb7c86e2b6439d818b631dd672a6d5677b0c625fc40bb7c659a1b19e7877ba8859a625e43c12b20462964430511a88cd3fa385c9f4509828d417138bc27772c59b0e2cb0da62b3b04be68ceb8b5604c551c0c43ce8552186f56277565985921798af403172e85d7a02f9f795eae958c1ecdc413b5655bcb832bd7ae23b850eeba633fa3ada325dc22acef90b3bc5e7711c2f98c0eaef2b228d4162605702162f49191add9d2108149f79d619181d95b04bc1885c2d9a3b469d6985646c308cac5fa5589c4d9a3f813baa88e2b2037be97132757a52e2cc4c11b18bdcb89cbba1adf05dbe2f196682e13166df0a0b84c172cc5ed7c1351090c0d34a89b7d2514179ae0f14a0582b04059d60c90d45eb4582c5cd058aa2c9838a9dba323f870ac8740a558bcb60bc40ad77581f03257582c38561f4ac17022f13ccf3a2620562d530fa530582b889b7217ef8fc496bce8ca2edbebd2cb8dd6ba9)
(br 146
(pk 9 16 0x397623f7e9cda484d10ba511972eaf1fab42acdbb923b9d62578fc5b87e49452104c3548ee7795efd21470ad8a41bf4d0bf6e9a48d4ead7f3f5eac11de682bd21560bdf87770cf33695d3afe8d326039202af7fead21056083a21746df1c6c116d829241eab1cc46a9e3a11a6c11a379190cb0783fd6211c95d0cf4c92462b0582b4c7fffab0293afd27dfab735747e1ffbb560fed5ad66a6ff47e0a555e0fd8147ec1ff271f6ebf57ea34d60bbfcd5fee7aa4760b2557d8368d56443fa8e19ffa5b7a8d9ac7fa3d4e9059f554bedfb825e2eb04fe312f13bea3bb2b5743084170a8567a308e63d606dcb473bb3c99c2edfb669f2be0fec90c9f6563fe4aa4578250cff6fae96ade2cbac4467fa8e7d9fe64b58384f554bfd2401c9c11eeafa7a4b5ef0f88582794760a551a817f65b4974cfcb3)
(br 116
(br 194
(pk 8 14 0xcff7612347f19e0e181b634a25aa919979310d15b9e3bcd11a7d82fbc336310eecf46919a42dff721a6c4157bad3d8dde48f99347f4d5384698769f46874927da35a67733dae9f1da3c67839b530cc940a9dcbb820be0c397fd643224dc78262d23064ff8cd532d0fb9ec4831f858c8ee922fdcbf93e1b9222f91f8c969de7704b8a7e161faa48d951de5ea98c84667a7260592106d8cfe4bf67dcfe0e12cccab8308cd31fe792a7d52167b449d05b35d74c6c8c6169331345d9332ab385706490926cdd37ec10f259b82d7fb3a68c93059decd10e7ff8653f66811fb9369ba60fdb9223624cbb83f61cb0f1af7931fab)
(br 176
(pk 8 17 0xb4db4854ba078c2ce536d2dfd645f936bcd1d062ad39ecdfcaaf97b49b114bb8af6d058c31d9a6c54d982c3b11ac8c472d26318e6e8e937558fe637c817f4b837c9decf4f8abb157c8585a598bf0459c79b4aedf6ac2f9a6cf4f81e6820cbf9aa0c7bfedd6691e96915f2c113d1d1ed3562cd8c4e16728d5fdb668f469f73ec3c11df83751b0842f0559eb7833486cd24182193cf6bfdead860f70d9e9307ab63d363a2ac915f2d3f6d33303830ef59662f6ad26367c67f1fdca23a936bfdb3c33d8852bcbfd853e5e0c7567f60dcf8673e066d1a6790e157bbfc2bf694bff7ab2b872b8c2ed5b830fd157facdfec339a4da8f4bff69f1c1a3cc18e5959a51319cb1a59e0c9)
(br 218
(pk 8 15 0x193154c1c88ee4ea77498fb3ed1efa67ba7ef266ece995369c7919dd699e14d2da9b7719eb53a72cef5350cb48d1ad2c772270b0ea391d939259e2f2d2cc7c8bd4f044d9789c5a2d4da34bc8a11c92d05f4689d22928d8f69d4cee5d254ea33251f34327311bfcf50cca8f198eea7839a2863a8cdbb7bad3e66c9cc4089791524674bdee9851d7dfb4f8cb27048cc15a5989f2cc951f67dcfe0b5c8e49682abf9286620bfb47f4ea784337ba8e86c4477bb1eb34eafb4f8543d3e5b94a9fd3e8c2cd1a5b4f998f7229f7d8ccb7533b8b6cf61a3789aba314f984cc845d212e9cc4fc1ba858077e4e79a66bdc15394af71922bea61b5eb19b81)
(pk 9 17 0x3dfe4237dbdfe66c19fc9d582dd994723b4d93869b49dc5d5e6496975a7360aff7e7a7c663bc1a981a29f46f7f962cd8bc8ed6b049c8a307a7531f3a41dc9c1231f582b4b3c21a6b4d3f63fda617e6d02fb4fed6a360b35e50ab3d85c4e6652505570f3e3318e92392a9d58f7457f83122f72d9dc7d9ab34c599e3277768d3bb3cf97dc999aa56a4815cd7c985f3249f0fb631c657ef77cb3f34af71a9aa66e041146bebad9e312deacf734dab4634dab330455c7981b023e4231e99d86ca5a615322eb8f2d91f4cee7cbfcc59e7bb0cc4a98be4d5e493134d7a1698eadee2f93072a5fdf45953bc7e913a27dfba667be4725ac2ff6993a7581188b48ae27d7f85c59fc818be5a34afcaa31f25a2cd0ed2776ad9e666799e2cd1bf640ba64bef530b35d862f39e6acc587d30ea5998826966625b0ed25e363fd1ea1b7e4afbd58b8f8b0b9feabb32914af8a396fcb361c911e332b22192af33fa753c17f))))
(br 176
(pk 9 17 0x23d820b016d68f61a53a63069e3071e42591be951a1862b1e067e3c105a7830c171be82f8c5f6fa53baa812e2fa502b1e6d46a9ff184517d8ab39482c02a501e4feb42cf0560c0aa792a4b0c2cf0425150bd991e179b5797a182d633d56df4438d1e9425f6230755a0e9ed0ebb1aae3c1e3a0b0c168d055ef05aa2e531bc2d4d8b3849b24146add561c7f1820c1f5baac163caf7f21fb0c115550527fd64195de3561b5b5659051b49297dacc151cff415442e8b3652f1b5b565912e1d12ecda7f1b9d35ab1ca3bcba5289e40b39f15e36cd46e10373680d7ca7b608cf0cb20f94be9bd20511d55c27f0c772811982e19dda18f1820b4a0ca9e8acdef216796436c74ffd3016fe1354136805a3d0507820b3c2666b885861f0a21f05a112e45056b89451dab10b4a6f09363d5c68f2456082e1c9fbf7186c2231e0b54a34a78f7058a8160a8fa79dcc679552aa063b9c3549cb1fa41f4db0409b4867922af790e847bdae3b9f46854d374cd2450b8bd829b9384438b454d7821674cd325820b87f7cb)
(br 182
(br 80
(pk 8 15 0x25a98d63b1982cd348a2cea6b5254f0b324996fc2ce9e7c6c2a7d4c28250ba9a4a3d4f190b6a6a78b4b30aaf9d10e2245137c694492816b319985024541b7259924bc239d54497d9572c5ec112fa37b0443515626f8c50e04d38f5a344451a2cc17e2666d6a98288a6bddcb83e9f7be9a3310d4781ad05b288b44e13d36a6f50e57a62325a598500c15ee16492d21c5996d4dae7b7a8bf055ff613b561acca8c82a561c45bba286b3174d181db5f2b02320c89d4dab4a61c7ad04d1e92c3358bdbbe0f1)
(pk 9 21 0x24ccc16b48f496b850147c1d564333582a1aaf153c21dc2c4d7aa48b6927b5ff1e27059285219d0655d4c44cee492bf05c3c849c167d0d860b0de840b0560814c36be850d57814f6d5bac816fcb3178150d0b359c44b66f016a6160cd830e1f3d82e190fd8d365dc33f04b64bbabd0d1764aec162a086496e746fea25aeb5eb3d862f1b917be35ea3862caf93f630b7259b0caf155a5dc69a599796af528226594c27e4a9e2f2ccb708a1ee70e3f48157c63d00c1709c93bdbf34c2b5cd7358eee996ccf54ded6b89ad0ef0182c7acbbadba686abc390b35a767366b0bfc5e2cd3e778284eb692d7f908aff3bdd34be68b5c67c684caf34c5eb4c85984c69ba6b6a6433a15342b0d23413efa226e5ad2745ebd6541411d69ba6a8887930182f4286abc0835e33ba745e4ad772da60ee8e0b246ac2c5e09ad23f4c87ec3aead5321c2a6b1b9e9a4b56112dc0819ab2bcd35c6f96185450873b3bdd38d1954085fe58662af05240a5472e944586e982c15aec2a9b4cc44d6f146df))
(pk 8 16 0x4bbb34c2d58bd24c29e49395210872b0a4ff2135996547b82d8a133eb4d17f02dcf0694c27b551358060b39b0b55cbba1a3097b56ff1fe95a626f3495abf69ac84b208685529dc1def188796b0952b859af6a1aaf61a2492cfb15aed087ae9baf35fe13d7624dd052d6b8282138f324f476e9e69247627917aa7d3c243f60194bbdbd37f9698d3e77887328e52a48d13b16d86923b565bf3453e5466fc25e30d49cd05bff5616dae86b56ff61a0d7c1e648ec265b0330b7d11ae2aa08ad0d2a272bef422d88e951151670d631dc5b490035b106d607245551434762cba6fb342550b5cc07433bcefcb8311ebddabe0c17b0f0632623b9774352c0b7243))))))
(br 153
(br 182
(br 165
(pk 8 13 0x2be3b0ca7bc56e71c7ccf89a571d84ee8161b46ff68f1b1b42604cef890e3b6785a04ed9e157baea1cb7268c47aabedd371098133b198136df63b4685da6775a7d9a609df709abf6c0d675f699fdda69411f2fee8733d6b0ad8308d4848a2a7ceb1d01fb8af5eb89bc78504d1a1efecfb1983bbdc786d9f3e6a33cf69f05099b60a775502910abc3d9dc360aabf61efec26cbfb8e9b7ff68ffdc1)
(pk 8 17 0x2c2ed79d062ade8a942c342938a62f909edaf70554234765c35e4ba6698c1923be2fb9820d983b68d926dbd4e7d36bddc1ab4ee402aaed93f7c279b94623685122516a324aa2df9bfcb58b613eb71dcbb5c2916bb5182551e6aeb04814a172789bf431daa57eb4ee04d6b0bb40146de223e65bf0bee5820b1fc5f63dc57c8a57e57be7dc7695f95ef98f5532e2e2bc12130d325aef9fb0368a372091dc6f4c79b80189825bba29f2a192b310be339b77c103659a496dbbaf74fb9f26239c7bb70857ed8dc769f7d8a1abc26b7a243dfa7b6371da7c2d15ae36e4985af1e0b057c572b5d851e0b2d9be93ec368cec74ea65c3b9977dc915edb7ad5de97c6737cb5c42e99b68f28d05aa2e99dc15e132cf0a867bfb3ec35b2a7d84f7b6cbfb84a2abb64fc1bb4f))
(br 152
(pk 8 18 0xc43ea1e4671ea9550b82e8de22cf0517e69a489ed73219e5ed6d2476fb304eaae47943926708812dad35e3222803568e44f05072d25a83d7a5608ae326bcead54489e5a9583f292d6c2cd21daf2db08cd614a96cb4614a96cb49f0a697462d96b0a581130b83239554388846aab4f5e4a1158eb4d779a6a90669b5e731ca5818fe21f7faa917490428c597179becc61b84c13e2b5b9f6818abe763c8e5a3ec5f62feaa43e48e63ee8ffd733e78999b)
(br 158
(pk 8 18 0x36c77436ab68431f15545c64c7231902b1cafe08c89a8646b34554ab4eb6626a18b93857a49a6c70b8cb1083c12a5ae69a4ab98e2735eaacd4a3227be1f37adf873997a73f74e8d76bc07525f86c16f901b5edf6db5c544fa16f7b5f043c1535e35a97c80c6ecba75acc103e3b4fb18715ff91b6461390abeb3e2b98c149dba7fb823f2e0b22a517369abd034d1d1465cc7242f92a407e0ed87dae334f6b550c12fdcc8ef915eee182472fc02f05aacb7b68134cee275502da1448cbeaab52ec51585dae8a0ed9bafaf9d0ea8a2db042a6bb5e8c7188e3e909144557c482b05b6d591baa5ae89456bf558789dd17b74093a9158e39114c92583f2df6b3185d9a2c18456bc959f6f094e976fd15af99c14ba816be1d2a60ad89f1)
(pk 8 18 0xf7ddd3efb35c3a6c7f6398c85c597b84cda369138d71a442f5f75d47bee49f79f36ddc1310be49cddbe33e6c687043dba09369885da467e934997b5766fdc08e9236cc373627fb71168f2b8cd9d57434917db6954e6bbaf8ffd1b643820b15ec71331af5e64edf310484fa86060a32bd8f058f90d9cd51f70b6653edf82aa31e134f7d91dbbe13580cafdb1cddd05a27c4658a62f70946c2a7821071dd1dccbb342736c202ccd9b2507b98d79ed25ad841da51ca73a8c7f119093713833f2633dc1262478ccdb98b536373988f1fd81))))
(br 158
(br 184
(br 165
(pk 7 15 0xaf668a5535c1884161d9c99a2ff540baea51b8cf4aeb3313b510e6cdd5109fd5f4a579aacda90b43033d515efe4be956394485c1485c2c573a0517ec74490f6631d9a7346371d95d18dc1ea19deeb056f85798b05b4dc723c83cfd282f554ab1f83ea75e0a7d0c769f3baa866150942b3c561519fbc9fc343cafb6c14642e43c1)
(br 151
(pk 7 15 0x7ca51d9febc64fe3675f35acfb6ea7f190b95457be9d4082d8ee054f49550854f1b87dd65785657ada4ce9b645492bdaf544926b15bdf821f740efe59e947caa293aec0475f455e852a62d513190c42554707656078adef1da503f6f043de447d3b1ba50787783af2f)
(pk 9 18 0xdde03c42cff785295522aac43413b0a5c71b9754519ee3b04afca498c38e53781a4d2952ba3a8e6530f2aa386adb3d8ba390bc7994cc477a8657b6fde4fa49de08699ec6e4a8af8e5bb32a550e1c66bc994f67537e655b54a311c363c84e319920eb5f1987328e42198b4d2fbc2be8c56a920d6c0aaea9ff94ad319328371598d6cdda534d86c45200cdcaaa9063759d71311c8b622434618e43469f1b80363a31ba753ff294edda1d5065503caa12aa8c722a25d4143f34fc6d8ff04ef03ea4c72a9b6c721a5df16f4a960f88451dcc5b8b044ae38f9753595e36d8782cbe18695ad1716e84677af431f7a53224a66386948f2f79883d86e087c462b07a8df46e0eb04ecbf5e1551ae8dc079290c029b79de2295e2c54503191d5a11095425325b1cbe477430d6644b8ecb62a6fcdd12bc4ac7e1d96c457c8bfc70b31c628fdadc58ed74a0e6baaf71d71dd482295dfaf81)))
(br 107
(pk 8 18 0xfdc5ac7371c1077b1d2b04fd510d8ec8f342bd1c7e1b6d61be3a560de8951fe6dd250fabe7796c6e7b76aeaa2d7b040f59e95186d24927507b414a63ed468d61fb34c452bbaf545829e4561dad30f8e5821e36ec73740c6cbecd653a8f5752aa3af94c01bb45611a55454f0ba4d64a8e088e7cecbca7b7c3225173bc344ed17887c8e52a4bb4bf720952447891d1435dd1c858c8bce21b19958ba730bcc59a7e9477af81)
(br 156
(pk 9 18 0x4ad134245146a54aa924703b4724ef2824352de80cf68e5ed9a68a465b3e334e48c16dc92f13925b60b1596c7696cef6d9789c0bf413bc8a22ec1ca38ac667448a22ecbdb60be4e4352baef45c078295b1ca7cafab2634aa88aa87684ed19b782031a3471769d7d21adb4a1f60ebc07da2f6d7dbf083755b0661768ebe0e6ded66332741e331a70e5bdaceacebf9e4352bb4af8858e09a2fa748d2811a1ac33ada863334217d7a95d42b5415b6f707919549c67445e4ee6a5d7817d282f95eb7ede093915cc0ba4a33e95e32342cd31393a2329472dd4af46e0924871d14ea50b9a6a8a24ef450596c176951a0bc1d5a0411b59de9582d7d7f1248fac35bb490871de385741c14a5eeb2b84adb1d87d88624bb657b9ebc668bf6d24cd0d527830b88ec1504aa99c565e94b3df)
(br 93
(pk 8 15 0x9f072a2d3fac95ef6d93b24830583c947715971e38ccfb6f0438a31bc915893470fe62bd710b15a280d2873476b8ac4f9fb8af516a606e894062b6da484aa9e292354c789fa9e648fb90056bb0789091dcc115f2c1629f90663efa500b752b9569edf40b1c0b3d74f3fa96203f6c39be47eaae294d7102a78fdcf16a6eebc1bf65e4d19dadb007b1c99fdf22b5d046664cfeacaaa397a32af9bd6fab2457439a31ab4f5e0cb14a6391ed397bda619573f6be75eed4a37ce603473b5af08f024f2d7b117456e20f9f11e490d483fac58e42a33cf3bdee9449c3b1dc5a244a72dbc62ec6a1ed08ee65ee8cb9fc77078c186af7bdc1e94b39f253dbc12f)
(br 86
(pk 8 15 0x2f40b564e9975ea0d376d8ac6bcbc8aba3a20a7e9447356147f246d928ad541ffbdab39ae853ea3cb23fb51a1e2565f0405d1afedc8caa95e0f5e8608af35432d98e7b0fbd2388c65c6eed54582db01bf9791aa7a4a24c15455e1b91dafbbdd0af638de337768788e8b66082c1512951acb9ffc9d4d1f8283c7d7c9fc3ffc99715cf80ba71ce93883ba0dd9707854fd2823beb5c57742e3346220367bde23905b6834565e0a308214564eb6162f6c15868cd5136c1456775539657a35ef3948dc343c176475d4acf65f0424cf6e8ba1e5991a75b93982bd1c9b772a93ecf46e0a7457d183d1a377697c9c5)
(pk 8 17 0x5388bb33d822b26859850ee2ece8b895d751a500bdfb0543231905dbe3f609661453dbe6ff5eba17d7521f047937146728d46adbe2edf8563801e7a56d8538324252a21e65cfdc412aa26d9932e0a4ced3f2350c8e1d465dadb7f13161dcea86bd49551280db6d7aa2c10fcd2f1188dc5d6943e1789d6c0f1d67f0422a35eb6e4dd35e735d092dca2f12da350c07a576b7c2f6adaf5d6e72bb1bfd7b567d35ec76e415280deda718ac4dc12d8593e235b02c975b5e0e6158faf195d0b5e9a2a1a258e4692598b65f52dc8a19a6c73f97b72ba3f19716f306d7aaa558fdefdf4bed09382c76bcbc8a38bfa4ee4ec2b2bd4f254dc9f4ea0105d4d19f3b67856b624d1c5632031fc7e8ad7a502393cf476d8d64c0b187))))))
(br 118
(br 193
(pk 8 16 0xff56d2bae204dedc5747ed5c0a9e34c1a1d44c8eedd78c42d3fba653db55b90fc5d5bf21372c7e8f02c1694f8dcc9188c26dd8f92902ff2bdef62d2ed2f014373a4bb37114143cfc5e354c989545eeb76d3c4703fc5d606ee7d74f7685ec18375edf6b668e22f49769b97105835be05179f8cbbed276a9fea46923f38ad94feb08f56d7b085623b48e18bb5af2f1f88c32d78d70fa7bb47f02176f899ab616ccc6bd7582fd5a0426bd47691aa9e6acd6817eb88bdd67e6bd2414263f718347b178cbadaa0a6b8eef691f5eedff150819f4b27dae330be4feadb927f0414d417e9098e2b4d25a0a9fc2c73f4e822967840ce121d5b342f31f8a9f02126acca4598bb6bc27126e1249554af6397b5e8113e4a92c72f75b5e81e2ed8f)
(br 178
(br 114
(pk 5 9 0x1edea3216536af71c22395ed38e6e651c7aca1854550abe9297a6d02ed)
(br 93
(pk 7 13 0x41a0670fa1a688cc133650c2a4a50c3eea0f92a75638558bb459b7cb45d2ba394f01528dc3d06b96573f0fdfe3ad883cab4f3047e5eedd787b5698cdbfdb32a83c1f233fc2af9d7b1cb4162be6d1c2ba4b5f15c464fc286321e2c854bcae2ad3d3672c6ef9e2ed81)
(pk 9 17 0xa35ed5a38bb4611bd9b84a9d409468e5ec1a230dda485da4083c3aead9a8e198343aa3051bbb6aec3a18b348e47af13b1d27ac0c978b36bd189c276bc5e7b3704fefebfd29e9d230ead2c2ba4aa49b80f76a32f22b7c5d231787ba6eb119ba775e27130aa1e929d3569b2b9da8dd603d06a491eac7aa777faf190a26d18281502922f1767eeb7a8d787918bdd69b76b4a744e978fd760d1326c95d618f56811aad561e5d6356abfad28e31d55faba13a6d8fd63306816c12ba4b55d60a15c8dd48ecd7b75eedff1508c7e8343ab2ed2ed2f6f80f3f40b7e769a20f97868a295d823bcdd789c0f3b40b2b9296c9b6ac4e05158790aae2f693020c90595c94144e2a1d4243b5765e4ca45492b9de4a3bfd46154ea6ad035768e13ae98f5763306855810105820e97a6ddbea167d7fe01e8ee28cd7a6cbbfa27cd06c9635e2647176c55879f82a88eea7ec087d19785ec1d796b8bb411babb43f271666682ced2387c46ef60ebe0df9065e6c461f194fbb4bc7fb0d4fa6c3e8e22b421517e7efd41bab1ab4db89da8c46f51f9da190ebf67c3f02eb13aeb6f8560bf43e3de464b4e850ed7e9fa9fd6efd7b187)))
(br 198
(pk 9 18 0xfd31274cbbf708cbdd2e85c68c25fab4315aed37e04d195569d4ae44dd4512a3b2d04cf6edffe20ea328a9b1f9b87fb0c6f132aaf5db4f0eb1b3589d378f9b0788f76f1dc93e598098fbf5513b2503f09c0a9e1e4a0cb887a6c94b476afa8e989edf42b35b1d2bb459a9f0e05501bfe3239de3e7c1ee869226ba6263865da77a35ac334de34cfa48cf0855df132ed8f370a1b76e5cd692cb83c46f48678cee983c2a6b65d1caa3707213c60487927c956bb0f4bb8bcc39ec555e95e76cb87c358f92c2a92259df17685798e741daeb7ffe40833feed87fd9b465e2387637fd02f408cd369771b89b4a38639bfdcd0951a09d442895756fd7089b7e971079b8ef6b86fe1dffd63b6bba8cff4fc370fa9eeb01e37131c98be32384a2fee45e7e0c6351e37ff2339fe1e6ba4e0512b477b04bf8bb43b41e5560bf4bcc41acdc2ba4570f3f0af9d690dff66e0dd79c4e2308998dfaf37137892f4ae03e67371d8c2170536d9887d783d3ed9857f4fc079fbce0d27)
(pk 9 17 0xb3696f9bbd78544fc8d06b7fab18af7915aa5a7edf2371d785059ae8bcf1b763975ad832ed07177b07836fc2c193f3454ff6eac2f0fd779fa9e9c6e26fc59b8b042c16aa38a7e2f347da3bd782d53e7c3e7e27d4f4517f1818702d330223190a83e99f5251d91c3bb4bdbe03dd67e1f9691b48bdda1fc1a07e177e0fdbf0f1da0dc10f87e462f77c38dc715a2f5d16a9ed22fbcb34df5d178ed827737d745f0f33ebc4c5d3160bcf5e18b769ee22f06a3702bbc5e395d4a1f0dfacafaf3f1a5ed2a99707e2b1c8a392b9febc0f9f4f6a78ffde552358b692f7688ad78e465b935e3f5d2f0b4240dd142c5e7e0dd6af426ede302d60afbefa9192a488dfa8d3b768056fc365b1b9fa9e2e1ba9e3f2fd5b3472fc47ea7938321b9fb972f13825f7b5d1d89d3c5d1da2912ede3020de9e2554476eb1b9f91805a8b5c3bc28edae6b252141a7e275a09b4a9f74871dbf46e5e1e7512b954fc8c4a465572ee5a35dbc75ffe2581dcf7378ce7d24d6d7829a832598c3a57ae2d0eac266204dfe6b0230e9476685e5a6af484e24d782b88c3a5c4ee7e6e053485db9716fd023e17b72eb92ed8f))))
(br 178
(br 113
(pk 9 16 0x777f15e21ff4cb8cbb169321ff2f92acd612dd7c3f61b8dff766c72218238ce761560a9e3da64cbe197adc60b8f9bb0fb4dfe2333562c6c3e76ea4fa8eab2c71343daca171ebde8c7dfe619d9c9ea1f6189df98f1b93e370dd97dbfa093e1734c4f8ee1cd30fa3e743367e1d28df1c2a9e87a3fcfb760e96e1c2e30e41049cbec33aa4e1c3e7627e1c72d3475f769c44ff9915bb0aa677ba30ba9bc123b4c385ccf6db4b7e2bfa0783b8e30a54d4d8cfd2239b21d26dfe0feffa86c202a7555c421376927daadeffaff8fd581e28695bf0dba62a95e7f98c868cbc21885747e0fcc77433d8cfccfecdb8821e6bfc1bbd67494fa324fb4c2acc839f61a51bd040fdc6ff99c0cd0c553ad7dff0e606f7ab0c9f870f9d90e132569a32f3348cc623b087ef931fe8dccbd66c0a4aa7f9d07b5dd3ddb025d1b3fdd5886a781e3f1feaa214feadbeddda4430a5d3f8aafd07b3dffab02e7ed34f10f04b3)
(br 103
(pk 8 17 0xcd9d712d82669b896df1b7e770c20aa68af219d178d8ebfcc2d09e56690aafb8029be06fb9085e74cbb89b85c7eee598cf784ef2beafc5532fb34d9f8b60a09dd5f6f053b06817467067bbdeef4a2a21720ddef3c11bf13eab6080be13792553dde837fc2289c8e2722aa968fc8e4262ff397dc2137698fd59acd760a1c25628e8f08c0f698dcaf47cd1475ae1ee2e58f74a161ac2a94c11bd470c3764b0f1ba517b8207a5a8bbcfc5775918ecd3834251d7fd1fc415f357a5a951e2132ee27e2b91e62377b5d6831ef1e0b07bdac31db04afff4f76ebc1fa57fa3c3bd9e947fc111ff87f1fab1d8867c886ffddc0b7f82eff359de3257370782e419fd3cb3)
(br 93
(pk 8 16 0xfe1b6f5bb82e9d3c95be2187e57a9e4a21b48727ac82ac8f50bdf941bd58eca7feed8ab2120e2b1fe4d11931564ac8fd8a0931639cb4d283d485376f6ed8e0bb4bc657a6579a6778bdbba6d74573559afd97d8caaf32141a6092b13bc759d4ef79bda42bd5a6284b1cb8be58a95d3c33bd1477b88bdc356457bbd2979f8ae2f1ee379d7a804d3c7ffa2f5eb8f07919de23d06ff1b9aec0ce7e1f997c6e315fe94472acfca30f4295c63f8de5e95dbaf0ddee354af1f9fd687ecf18e0962392415ea676391b4ddaf32f2bb66078ddea76941657d1fbdc1edb1b8721bf98741d5f4bcf5d1084af0791c371785f23bb72baf4a087eee2d0b1cc70579668ee1a74dc31e74cb883ee5c821b3a9fd597abb63cd7a9ee20cb775ee22f3f4d8fee24af547d381)
(pk 9 18 0x8f2944b027787c6efd2d9fc262da27785ebd5b0d34bd7ffd59f2ff1fdf193a0d6ac59ae8376af32ee2feff270f8b36ae4c8e21ad3fc1deddc3855142e0137a269fa7f5ec0ad9a7ffab6284c6ac42bafef8cf783421fe57185d5ee2136adfeb49c430b30ccd218dc5b251b9effc086761d8639710ec6466ff01f3e10c7707e19bb467049dfc816484bc617ca88cf6f1990f3d2b7e1f0ea33b163f8cf7e0cc5dbfac81520dfe04bfdd7146657dfe55db09db45f56c4e91c5dac5bde5e5a117917c55d0ce928a3c3fc809afb831c8c906150951673c834fbdf6f62258543e93533b7e09cf3446e3bfffd2f7680742ae4dbf37ec43e1bf3bf42552f7faee298bdc3e3eb14aa42dfb56d72d7f8489c2f3837caa8339d2380a2756dbdbeeaf048743b758ebf9273be037f734d76ab05eba1e09aa98643470e8b0d3bfe0770ef77d3bc3edf979fe1fd584c0826af89dae35d55d3ba0edd589ae1fd5c1a3447561eb84a3a9dbd4f61f7d6fcbddbaf02575068c6ed018bb56cbc4ed76afda83575519d08147c541a3a706ceabc10d4464612d7ffb5da27218ed409bb048af3b7e7dc4b1177640b56d13dc8a15194ab106fed19fffd9b))))
(br 198
(br 151
(pk 6 15 0x72e26432bc2187a0d0ffb9d2fd6080de7ab20f6dbdffb820bfe47019820878dace0bdffa0f74c0775b9ddc15f07ec4f853ef05fc1f4f)
(br 155
(pk 8 17 0x46c361e221865e635a7dbf1bc7f64386c2acbbf8264307a30c56fcd6ff46267dbf81a3855c228664d31dbfc69abe1f1db8837139d2beb8d436ecc3698dc58b4ce1fcd6e4edff4d0f280ef2b8caafe897bc43719d0377f2a9da8e8653f6d3717d8de07dc53b34c3e4be0af80d037db7eb78a44cff0ff119a752541d3587e1d7193edda4d3a1e86deefb57dfa9f14b4c06e1dcb84df6fa9f616e4edfd197984ff4f825844e9eed03b314fd7f3480d3a7850edcb88af852639a3f5dadce17147ed18a86f319ad3c2d53f40ffbb2e3efd9f990777ba38fb109a68ff7713f0c85bb7b76f7becfdc7f6e8af6d9b)
(pk 9 19 0x32651ac0efc1c6b5cd71eaa871bb7776f123817d8abd0491efb4efb70b4984e9918be2e61062aecbbecfd0ee264db361eecbbed4babe62f69f8253ae34f0cabe392eeee1310c10f5f1ce683cea26956628c86ba30fa7bb81815834fe073771d866e0db3ff47f1bee443d2043cdaf825670f5f3ec6efd0ae141bed2bccd1f92aedef33218ff4cbb765781f3b2de8f0fe3cb0cfd7c638ecca1f3f61b8dff766d4f0653f740ddd19b7ffa8340afdbf7238b8e7ff6eeeec22efd994af15ecbd3c4325c1081a1bbed33b1c9d56526ddac5a33b013333396d9ad2d341edc6d34951f7f846554788c71e2b3c2ec76087cec26719c550d9a1f3d376006bca571874173b69ba855609a31558e09a3403e21b46764a3ee740f89a26930d91d184a67bf647932cfb0d2b4ce462b7ef68c51fb2960e6a4e7cea11efccfcd3d0fb9d020d1d155b760bb728c7c00df6fa1f46bf88f7fbf9d40fbfe39f437a0ce8aafb3fccd877f3ee6cc2550eb0efb1321a33b3143afda7e749f7dbf8334efdb0d298acd4987c07819543e26bd30bee6d1b4ebeed2f)))
(pk 9 18 0x4632064303b57cdcaa657f077743fbb887a4ba3b0986b1ddd67eee3357c43c1065f091fae30073f5f1f0d61c9afedfa473ed36ecea1483aed3ec8c78cc5fe32989f53f9e6f8fe3c3a9b26339f0cff3219fdbba3818075bf37bdf260333aaadde4ccb3eff113fe197d190c5c1968e82ad43075feaaddd9bae14cf1f66adf23bcc8ac405585ff1980535668fd55fae31e21e0eac71093f97a3f0cdee3b678d6cf7b885e633614a1b062c3cbcc4c6412579fd18197a3869e119e952df157c34dc5997c8e7c78c1d67b765eff76c09ab10c1fe268c86d595ebaddd1c2ee2fb9fa6b61ff143ba9bdaac230ab96dcae5f7f370761f19994d6773fa785d9adf1a6abec2fe5e21e9086ff53d566397587dbe53dbed5cf8507079fc5aeeacfb5d154d47fe2985a6dd3fa78e46b41adf31d8414ae2b9caeffb57bb887825982ff36f9fc219bf5f6ee3f1fdbe3f6132d364c639dd2629f8423ce39dd267feee26105ed11cbf8c9b8325e17318341a6371ef767b777131fdd208f337935f15c614995430f197abe0e85ddbb9))))))))))

def case_3_0_3_3_3 : List (Nat × Bool) := [(128, false), (129, true), (130, true), (131, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, false), (147, false), (148, false), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_3_3_closed :
    ClosedState 279 (0x40260600000000000000000000000000000000, 0x4000000000000000000000000000000038598900000000000000000000000000000000) :=
(br 100
(br 116
(br 151
(pk 7 13 0x3b4adc88810e790f74367b7d668c6152576db4604262652473d0aeb1f599e463b05a5d584a7667e1110c6d9c4894cbb4788cf68e1bd21182fd6c635b7d590c330d8dc161a26294fade5183250b76acc190bac77a4c261bcb7d36a82905ef306f7084c558bcc7085de50dc16354b9e30b562f9cc00373c93ab08bde931051c09708bf9ef7919756a25c5f85c8fc62ba7)
(br 143
(pk 8 14 0x11f3ceacd0d968cf319927d290a24f6225e24cf7cbe98b7fddd58946e1b24ee83b4a150d97a2c62cd0c579668ee9484175bbad749cc62edb8bd6721a2ec97f57c5021efa08ee578dc9c6905ca4e26d7fb4f2c6ac656985ae75ba65476b398cbd1cbaff73b0ccaadd677d490cfb82e26a1cb385c8c7a5e9f273343749baf7bde0459ccd17f1902e215ef77337eff6d5a0b48e553e9044b812eaf23a82037d9def349d9790e9cd7610bbfc25c0a53239f5ab7583e9c9193197f84b8187ba4a6dfb8a1cd634e8e54d61a1ab09be281dbeb18de3c34e876af3c7622bac61daae9a5e07)
(pk 8 19 0x10e5edc8f790803efdce622ee22d0b8cee74e02fb9ad3488b883cc45d242d3986d0e0f33714a7b9eb1a4c6e528912da7474a690952098d25a771d32605fa5a7756e65357c038b3e901ce6e21d52b890c4fa23666cf3e92c0e7325713890c9a5e69dee6781c2cfa4dc567369d17ae0974954bc4a35e3b9c21cfc4b44d2d44d172224f5585c69c070339175a1ce65aaff3a49d6e9e6751758c469748978974ea072f2be94c630db4ee24ba59fb9d59db0c0c70f5f72ed718349845d9c1ef6323dba0147375deeff0377b916bbddd6fc67f2c86b98336a3b679cb21ae7b9d3bcc4381)))
(pk 9 18 0x337e36cf2a2fdfeb50baecd97417fcbea19265f1051601d6793414449701eac02ef1b0d2c61ada5e96698ef562cc995d860b326576190e2c9da2d1a3c27497104164d9f41d595d8617deab2bcb0b723b932bb0d166e2c91493d8ccd30575b0dae3b04694b2084556725cabdcdf4e31b4ee7055c370a05ab023b841f7b0d0ae8529ab73819f7ef1a414792d28790d1c6ae219481902ff73b0b187591b1eac8b73b0c3dae2b098067c6579cb01e284e6c8e1cb9b796a5671831641930cdc77251bd74ee36e2b8c2c73e95fdc8b69c5769c429b47a443ce8661be91a9d97435d58714d99d59ab11ba458f816653498cd8c8b6543da60bc7dae17051d813ba0f82b69c86a2cbe5564d585da611774d134b684ce64c57dab2f051c8f4e71165e1739c2edb793309ad70ae188211047645af76063c96cf618b38b8b59b8171138283445f6c1d25302fba8e43a550a875649bd788234d9319eac2b9265715e6772f87f492cecd7e21f5607586707ab92c25c968f3b816b83e0a87614095c03aa01a3d5703a15ae6e15cdd2e20dd9207))
(br 116
(br 107
(pk 8 16 0xe86d298d521832f583a2b564662e4eff1ef5bb16fa87b90ac7ba48dda69d45c0ed50fc253f2d5bace2e0fc952c56d3f11b3152515adda76d273086ed2c44eb5b9dcf64293c4c60acf6d36ef7d3ee6d56c12fda884b5313fd39a734eb381ccbae0ad6fa71556e92075b6a834eb5aa478b67922c7ba2c456edfd7731b36f92fad78b1ef5c7707b6a215bb6ee60434eaf8e5b5796a9c4363d1bb23957dad511d28b93836c795aaf48ab604884a37d383321390556eb4fd7934b98dda76fa2daae217d77fc41)
(br 115
(pk 9 17 0x1b425b3e48849d0209319ae36af189a08cb32696b726d21d386db52ce63798ca1cbcb58119e64c7a871ec363d0f6c5996793dbde94e2bb43a2892cdd86e39920d9b5bb14d72e905849bc1dd0382b5b83afc28dbf5b3c1bdd75fb929f938b340fc8ddbe4962b2549db6dc810f1277b5a47e736d8e2424769dcda847a78118e63409f80be798c65a4aac6d7974fee07f276e6d5ef6a96b0f13de7f1b888ef54b7d0e275be6d211be3af4fe2ab7cfebda0c0e9c273f156201d023b928ada734e2df893a04d98ebfbcd7da4640aa5abe3e387943e917dd4081d18165bfd3a70fc9c2687d4bed7ba0f62b6ab3aacd338b81cdffcb702773e7bcc46e3abbb6b8cc5605d59f68e41b02e939eeb4b5652b4eca408add6f70bce6dcb8b5db64b157b388259373cf67d6b8f633465e0dbdf72813bc22515894145ed1909b9e7eb381759c3f226446ebca83f0b91cfd396643)
(br 143
(br 164
(pk 7 11 0x21e73ca1f55b975d178ef832f18cf42170bcb16baf3d72de19a317759a7798d5b6f2757997b1d0e81117108978d0e5b89a871cf064bbad617aea1ffc1133045d727747634d226b616da7dae5efe6b75a7d6f1642ac3436356d8f)
(pk 9 21 0x11e4b25311588bca61dfeaf88fdf7f8cc98ed69beaf8f465d41d77dac64109fe1c2e3b11251358e78d517910b8cae82512fd373e1d7a5eb542edfa1ffcb4eb4f83c2e26a485e736cd75d617231fab05c2375fe8719822fae2daa3718a1d2ae9793a042d5a8c8d6f93ab99ef5c07dbb56391ba4ee90edf8af999d75c765eff458080d2cad6ab590abe2d0dc79fbe5fe096d61b7fd9c23950ba50b3179d42eba6861c32ba87ff0b317a53491d8dc4d05bb37f5d231fab3ac8c6e07a1c337bb99d4f6dfd721d27748f1d75c765e8b31d23f8fe56354857962852cd16b55cecd6b4aff0adfe4b199f8441d03eb12f4973e7c3bfc664e35464b7962fd7757c45ac2cf6952e4596723af245b097984b30f6da332d35d144d736af189a0dcbdaed996967196d213427f716688b6ed9ac3a4103956d22f7a49de2a6b8da5e239ed78a33cbc35bdd3e171b5b9663b19e5eba7b40817cf4089bee07797e7a791be6ecf8115222ddce4592ad0f6bdeef134598f644bf3c2cc7a7b3bd75259f030ec4871b46ebd1375db08879f33ffa7))
(br 151
(br 168
(pk 8 14 0xa6913730837236b8118adf8b26e2b95035b57577790abde4dfe06ea70e913a9f15d49b434ad17b585c4d0ae28e2c0deefad8e648c4d490a90cccd08ee0839361ff3ae93b0ec5ac26f960d95815ab761216b6ac642e0df00d51d04dd59545586bdcf71022a657bf0609726bddb3210b9102bdae05b5475791bb56174a35622b7728db790fd25ee40bad7bab5bf170ec41fb0b7ebc934b42ebd01aa28eab3f61ac21730b0d3090dc6a3a1fb085c365e68ec791ab816e45ec3c1f1643cf)
(pk 8 15 0x20f082d743707b6d0f1e3f86bcf7fa51111e663b4392988fe5520dee42d6bd31cf7f9f8d68f11dc80db7e662f72a979e233b33d3f8444110be782e94f6754f821330d57a7b2217f8c979e7533c5676da7e432f408d5d092ce8ace2d228cda1871b924b55d2e7fcf62324fff8633a82c6c6e6cc7ba7f67299f275a099c799e1342eba4525bf2f4cfd55d871d41b1025a5f89a2f870d4fa2b9ec5fe4fbacea2d1b3e2df37a2f0bab22699c79f9b3022b4aad7923eb4fa4847b60eba47e78d264b43f5a7dec943ebac2ebd3f02e97a44692b387ebd15b57aedc2517e92d0884fc3349d3b30bd2b9e0aacf6e58d888556b77f85c4518363f0be94ec87ab))
(br 111
(pk 8 16 0x41bc86966788b333723316788c86ff3d9346c1a9091c8b3dc2e37b912c8f127ee8b3d869c8b7945d85592896034865e389290f73aea905e38be58b4ad6d6e4070fc0e517a7e40706c3fa2cfd298898c87114a60769f17dc11d250f27a55f3dcb4dd298affc870fc88d46ee2d715c7dd11e367b3989605d9f95b3c498d4cc967b679346d525e23c431b7154ee429acf7c80e05049a5ee294e5d6430e76eeacd6ad54a6268e46c392b8f2217914afc469f1592df252e688bf93bcb541a39a77a4cbdb9cf07de71199a9722d6a5edcaead87d59a734fae1ef9fa725b9b5601b8f22d72325bfc0e08e1d8e9ee9ee38b87cf69bb981)
(pk 9 14 0x398322e2f3e9f918459a3239642d0a248e3bcfd9a5f0e0ef13ea910e672d392a5ad5dc87cb8bdd911762ff70dd9a22689f5789ce2697817ce724b47f5b93ee61d884d397bb089d11763f5a47908e79dbc82f74ab54d355f7baaccc79c2d0beea34f474f71e43bc4ba7495d7d4d4aefc5ce2a5d7ad56757d0d8c7f247876d8acea1bb7991d5b65e85da974ac3a337e169cb7ea3a1b2216ca2e2e54a5e17b4b88350aefc721b1e999c471cf2661b05c9a392211274948f2399f44338d566d08bb71f977e4390ff286cf361a0825bd65eb4ef3712772839d9add843199a4f58b585a5282fa7e2f72432bef90b4fd8995aa2bed590e62d535915adf20daee6089fd6ec77216a8bd713b560226ed7cae9dfe35cdc447ee2c3607ba2ead5ffa735d3e6bff81d9e276ab682fb7c39b1cf0d70f25afb97b81))))))
(br 112
(br 158
(pk 9 18 0xdfe2d22fe1c1591a1f9dbeff21cf79dce5dce19a4dc34f3a75fe274b9201eee77f48fdc427862f1b9c37f8bd6c2e30acf5ae1a248c1577c8fd7e17d1a273cd3ad979160bf1df111f4e27dcb101dc36793ec3ddc8d7a165b62c5ca7ae1ad6fcf5055f32cf86b628cb65ed26937c12f917e6b3117f113ee4e5a65a9fe0409e685b3231dc7fedc88f3584dfe170b1aa2421052b879b31648c5b09da91e99c5db9d2348983c42ffddf7c4305c262243c596a9f8dcbc03ba3b663531efad47e42590ae16314692aa04d8e2e473ff77d210d1a8ba7c5e46ff108fc87a72cc154e88dcfc2f8bf23a749ccf0b8d53a370dcfcbc3705cfe3f439ad6aff706323769d38e4b302a2e0f10a1c328b1ad26130b978770ab9f3a2c83c9f771aadf9ca7586131d8176e8b4213cf2fe31040a1073c14b3d22f08c169d6d88e7f11a5c73c133f06cd4689cf40b18707517d205439a7bba07fc39017e4c1eea2e0e4ef729f0160f179cf140c781134f3f5405a48ee4db622397c4e934311cf170e2ff393acf8c6d097ae2d0e7a32f408177fb18ead51ce92cc87ab)
(br 104
(pk 9 18 0x646570e6dea956cf2655fc25f0b80292e42d73612139d23870715db9f3d951adfe15cb31dfaa33aa541212c8b6cf358d56b1d96deaff9b1c5d8b1790378896615cf47615cf476e5549871e0ee3cc393134af19cd63d30dfc971831add65b1d8c1b946c63ad8ecd7ea1e825f7d104722ff3c1b6fcd60b22e3c76595792c23c971064caecf61879f87e39e20b566ac7391e20899095e5b9d7c8b20f0283c571642f66e7c416b07725abc0787bb8ae2cf84ae75739d84daecec482476261106759a9b8969c1205492b83fecc7fba1425d6e75affe356ff019160b2584c2b0b726ad10585bee7cf2db11524da7136ff13b36dc8b2e523c2ae0b18b7c5e2ec66d2ef283f3c45b55ce2b82f31d05ca890992c5fcd8ba19f1e41d9d63b124b82c23a2c16d5166cd1791226e5dde20b5974729f0185dce2f193a89a4580b01c416cca0a5df5615b9045d05b6752c9262e8bef5aad9bf8b28902c163380c6cec6e47ee71b5b8f0c48b69f72e76ee00d16177388b5e20e1e9)
(br 98
(pk 8 14 0x63ab179ad861798bbfb90bcd6e76d1bec44b116fe190eb579111cb1d59ac6ae82cf35a37c3b0caa4f2af1583be19f5abdfdc9259a6b33c760a47787e6dbc5fe1df4e0ee43476356d30f7b4f7dacda3b7f909640ecef0e07d7292cefb5ab2c37faa84aef5645b4e3b93396cc65769ffc1dd9f4130d6a96c13757f2ff0a30e22d85ced385f0c224582dfe34e45908ee596bd20b9542f6e4ec2545d7a870437cc9a1c9d6f4bcb7566d2acd2adfe6d6cda72b9668121a38646985d55fe6e5ce16c3eacd58f94bb98c3b0cecee0d6b4f1936d385c87d5b9f3cdca6dceb637c6d0ed70d345b9da75ab6b0e1bcba41ce198843fc976dfd59558a6b1876a6b12d590b8ef0b57b97ff109)
(br 92
(pk 9 19 0x52f5d0d35d15e6b595dcec302f30fe617568f5ab095c2bc822bc3b1d846fe17caebfcc5ac6b8f6980a8bc3d2811f225f02e86eeeb3b4e793413abc0a3cda3695cb361b5c17da12a89dfe3ad3e2face268299e9f050b28de23aeb0517fcc684425a179dddf56398e6d3bb95d16d321840b682ab0a96054fbe4165720a4c4416ad026496d208e2edae979ff20d3e26d0d5efd0e796a2082d8c3899f3d593a8595647aa96969a209a69d575aa4824594dfe5acf7532b4dce679699ad25a2f12da48456db107773770721526968b6140b585e16b7e5e5da042e6d02f3966b685c2ecddc565adb9e572cc2d4be2f3144b164e45f9162d3a245ddc27262c8b617322929b3d265bbba3a1a12e72897dc47ad217fcb0d4b164bb0894b2f22c6ab3a9c9162cf776d6990c4a645ae8135845bb1a92988d8b93127d622f5da63d8f06ba1aaf1103969e779eee816d882df6104799d8eddde6df2702fe414b06a931de2086c7adfddd16d3c33f)
(pk 8 16 0x5790e6b610e70c2e92ba1da674961f998692ba0b271db084772d5a3d94e548828f6f82bab03b3be1a4ee76f8a24c61119e6ba08458f538dfedf3a2e533e3d42c0cad05b4d876fcae6b1ecf8571d88a04970f5cb860bc6796667b4dad1e579f2cabc35eee65f6ac450ec2178d6d582c7ad37f8ec44ae1789d85ab8833e1bbc398bfd3e6b883244b0e4d512f15bb93c4161c3e239cec699bb2cc4e22e7cf1c42fab0b07fed5966870a6accf1eb561c9163b6adcab7b4c44ddda71785e932b9888b4eff6d2cc6cf8b819f0ffdddab6b32ce480d93b4d0386433f)))))
(br 104
(br 160
(pk 8 16 0x93f712ce70c8eee5f0385c1d3a969eacf6e152247fee263eb1c3699c89396dffd6c1b993058992275a722c3a2b24fb8593ff2d1987f566b0fcc71f8b82427fb8545b96e72936670aff869d77df141f8b9ac1c63fba26d5975edff92696f8547ee0c429f69a190ab56cdffa92cd862b99e574686aa3432269b7cdd13ab84e32d5e7fb82ddcaf90aab8e6ea35ac17c3920caec48247f522cc41)
(br 198
(pk 0 0 0x0)
(br 168
(pk 8 14 0x34906cf7baba3414ca8cbfc141516e447eeb6f18b29f0572a27c874b5967520985d13176ae8d25d361762085616b9ad528d0770217053fc0bab82dd8821dc51ad62c10fbaa406c35373a6559e6b315482dbbfc0981aa5fe6b0267757d259c90772cc04966ba8a0770f92ea99d7aa34cad4cf436dda4073bc2b4dc433a6f3bd845cb51a573b85e26c97d0d81d661e525d4154a6d1bcbe2601c11cb2bac407814d98574bc8ae0a1f6ee751a2b33fe2a18e279de9678b305166dcb5de5795e52cdb36e6751a1af7979540d46ef180e121313782de51a1660b794da35184c4eda82bbe219c814d8afff4339909a6203bfc2cb498a07c202f2ae7536efcf3ee01458698db89e26c5c3fcef6b089dff6a09713740d14b81b5de5b7dc8540781c35b)
(pk 8 15 0x61055ab562e419ac57220ff82dd05c7b054ce6bbac2206eeb89d25ad472268b80c57810078d497815705097dac96037bb0cf106e87714320a09c731045dab06a26ff233ddfe6b1ac7a135babc416acd2f73b015882ae16eed88302d8e0f83e071040fa49cb09a5556dd9d9344eb2a72d58edbb0b7419b0a5f1c8760838832633133f8197ceae9cab7058a68ed6a3975b0c0288ce9cb0b0c671045e3c06f0d5c1d93502c38f6fc15de0362fee99c32a8fdc268f2f20c76b39f53af32f61bad36f63204ccabfd64657c264ed232ff17613f9061ea6584ff3a0d89d197da84e87ed57933020d8cb085e3728540697dae323d18355d8eee5f1c60b9f8e5dca036da6f1514037ddae265e5576c70da671dc7d17a35bff8f70f9f40a4ee5610dc7dd5b))))
(pk 9 17 0xf51f3c427526b63adf0a8b2618e23eb62c9af96f73f006b655710a9ad105eec36b93c2cd75fec36ac39094ce4af6e5980e21c8ec4161ed8f33d8534c7e57496b89f7ab4c66d60c755572d1ac56f5496d2cc5a0ad5bd5a615c17ccd49a86926b6d0a598752d9f075579042a4da76ed7ffa92208ccaef535bbc3f77308628c997b5457c2626d40a30bc07698c32787531e173875c20705da7406d25993d1ad8fc2f02fd66bc23dc5c390fb4c77ab4097a2f7acfa1a65eda956556736566e73f1d62e69805f5eacb34093e3c0b394f56816bdba1c3e5701c0bead028c7ec392007d6553991d0e9d2cd8612e9d0fa7e61c9b6dd69db161cd1675a7594859c97af85db5dd69d8f362f486dc33d30c25349eadc7acb22203b5f76d38f0f0eb38a5b0dee0bd8dc5ab7be79f82e04d27a32f15c8eb767e140bbcec73db8d3166e722d86813f017562cc9e0158699ccc9866c340d7cf63c3697b4e2cdce810d3af51c0784c302e28c231187cc621684ea3f2f2cc9eb65643)))))

theorem close303 {c : ℕ → Bool} (hin : Inward c 3 false) (hc : Central c 3) (he : c 278 = false) (ha : Avoid c) (h128 : c 128 = false) (h130 : c 130 = true) : False := by
  obtain ⟨hl, hr, hn⟩ := hin
  obtain ⟨hs, hcEarlier, hRed, hThree, hFour⟩ := hc
  norm_num at hl hr hs hRed
  have hj0 := hn 0 (by decide)
  norm_num at hj0
  have ej0 := opposite hj0
  have hj1 := hn 1 (by decide)
  norm_num at hj1
  have ej1 := opposite hj1
  have hj2 := hn 2 (by decide)
  norm_num at hj2
  have ej2 := opposite hj2
  have hc0 := hcEarlier 0 (by decide)
  norm_num at hc0
  have er0 := opposite hc0
  have hc1 := hcEarlier 1 (by decide)
  norm_num at hc1
  have er1 := opposite hc1
  have hc2 := hcEarlier 2 (by decide)
  norm_num at hc2
  have er2 := opposite hc2
  have hLast : c 135 = false := hRed
  have hOther : c 142 = false := hs.symm.trans hLast
  have hCentral := hThree hLast rfl
  have e136 := opposite hCentral
  cases e128 : c 128 with
  | false =>
    cases e129 : c 129 with
    | false =>
      cases e130 : c 130 with
      | false =>
        simp [e130] at h130
      | true =>
        cases e138 : c 138 with
        | false =>
          cases e137 : c 137 with
          | false =>
            have eA : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 140 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 130 10 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            apply close_prescribed (l := case_3_0_3_1_1) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_1_1, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_1_1_closed
        | true =>
          cases e137 : c 137 with
          | false =>
            have eA : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 140 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 130 10 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            apply close_prescribed (l := case_3_0_3_1_3) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_1_3, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_1_3_closed
    | true =>
      cases e130 : c 130 with
      | false =>
        simp [e130] at h130
      | true =>
        cases e138 : c 138 with
        | false =>
          cases e137 : c 137 with
          | false =>
            have eA : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 140 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 130 10 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            apply close_prescribed (l := case_3_0_3_3_1) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_3_1, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_3_1_closed
        | true =>
          cases e137 : c 137 with
          | false =>
            have eA : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 140 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 130 10 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            apply close_prescribed (l := case_3_0_3_3_3) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_3_3, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_3_3_closed
  | true =>
    simp [e128] at h128

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro c h128 h130 hIn hCenter he ha
  exact close303 hIn hCenter he ha h128 h130
