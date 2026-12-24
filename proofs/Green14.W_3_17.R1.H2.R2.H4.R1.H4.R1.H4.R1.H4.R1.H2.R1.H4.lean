import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4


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

def case_3_0_3_4_0 : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (135, false), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (147, false), (148, true), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_4_0_closed :
    ClosedState 279 (0x30190100000000000000000000000000000000, 0x4000000000000000000000000000000048668e00000000000000000000000000000000) :=
(br 126
(br 122
(br 153
(pk 6 10 0x3ff5d8e73de89ffc8aafa4d3e0320e5a38be5a7cc7fb1cf29bfd1adf984185bcc27db66bbab65e06dea76a77f)
(br 165
(pk 8 18 0x39ffcb4060231ef54bedbc77fe9318e76922450076b0d87c96436c2a1220f23c736c8c591100b22db5bf2fce1b6841b50ff8287dab710ff84563a77f4450a4c43f2a418f1ce7665638c7654a4a1679c8cba7dbbe8adda1108e472e7bce2dd9529ff499fe5b85f2ac798e8bb40efa3ab7944690586888ee2c9421d929c724cd6e71128466cf69d589483a222282694a3ca1330591aa75ed46d09db3ffe67d72d35c221b07ed98c73b4a67252463d72143298e7284ec88a1c72d6ad0773055985f62abe94d27bbd52e37fa7ee88eb839c21a36fa5740b2841e1b13a12215bb4911a4e645ae83e3802538fcc951c9ce75a1ff3b2d35d3e5ab99b)
(pk 9 19 0x15f221f46c43af35f63919d5053398e3fbcdce44d6070feb709bdb5f5398c5a00e35199d172e530133af31b619b22c0b63b76e76ade62f2cd6c0ee6c072d72da4a722b939c6ce74199ee53fb72d9f364580256fa11b01e6ca73b129e10eded319125a85070049ed296db3da4a1738118e47314a59a67a6766b544a562dec57cc4d6abb4a59a4597cd2e7361155f9b7387a16071a5cccad98cbe739b4586da0dea08a36deb85942679ec5d9bc5d83f7e3421246e61eb5fdf8477ce55a1108bb1b4ce734a8afb9c16950a11b7a80e3d024d60391c81a06b8e82fafd10662f7e99c8cd8b3409d8fe04b09edce01116ad675e9169b07f2c1cdacbc0884e848c5f9d1016c2475f17e225bbc6cd601a4372af34711073da79736458d8276f452bc98b999e1514daf9cae5a67639a13060b6b15f4677361308a330588d94b58153e994a33b0398c176d56176f629690559ad17ae02d1402508ec7b67bfb66f323966b7fe89)))
(br 167
(pk 8 18 0xf59b20c96538f8ece633f9675b2e53ea97a994787359cb947bdbd6d40a13ffb5ce59b7c830d910b3cd8d80e4591e6d86c77678f6a173142fe59b5803a3e891653467e52b65732b7659c12948e5a3d6f3c7a4502142db7d99b9c5659db66b3af8bb3e92ac5da2fe53edb6ca0a6e94db1c2b7404b9dcd5f01c7f022f66d297bd7106046d0ce797dbcb0d9cdedb647aea901bbffc36c7c36fb221ec24db2300ab9b4ff966f645b5b08730f8c1a841e1b7d9368c18dccb38f22b66111b3e6c1ef96df15cda84072e55283bd404d7154a1614996c7a4112e41c1e4b3bc41c1ac3ec78f5c8a115b7623d564c352ed846ddbb0824c68abd725907220f7327)
(pk 9 21 0xca40fe6df09af4af0a84bdf4de3a509b60305b9cb6d72759e5cbac76f707a3414e133b2e41e031f1668d61db0d9cc05be00fb6d7252d2e716653ace50a6ca980e50bcc118cf367603f57f013a2cae03c415086ece589ec0e5ad8a6766bae6c7b4598c4e1791cb3dcc9c8e7f2cf5c7b314d98c4eef1840726ebef61bf4ecd86c5e459577641b0b101b6b9b20d85d645c4134b976ccb35b0e7728594211f39f40e68ef2d098c7edfe7690b0faacb9a849c024673cd84e6270eac3ae1b0b2851cd9d80ea3904916df3b1dccb3a516852acfef91084b84833d6bca54124622369d5bf089e6d02a99d91614146f94e5048d4a0a74355a28ca3a372f0bdb367316626f09cc59a2d02b61e2d4cc2b5080d49f480fe67f0780d437b6905bee5f33f8594246b3af446275bfe64528adf3676799164618a0366d7a313df2c8c88b30fee703917b7afea03ff)))
(br 153
(pk 9 18 0xb38ddb140f522b694091601c5e789cb9940e09f33fd770e5bfece0717ade1b4f8018a416134084378fa7c0db71206a3e08216b5ce07f31682e5e53bda45dfa901ed1174b4a1d20b4580e05f480fe669284625ef901dfebb8ae49670aeb5186bdc042eacbd42c2f297c16a7c2952c3e31f0085d847d9e57508d5415aa581fe1c974fb55b61ef40c394bca626f9c9adf523d483c50a48a11ef05938169bc5793bde8d6ba877db34adbd626f4b1582c097f88da5fa847639432701f8911fe127c7ccffcfea4a50d49eaa082c9e4aa2ce373ae3a45d98e077395efe47258e717c73add8fc45da749c8e081bd1894e86ff750098f38550ea1d1c0e7ff3aee12ca1ff6f94e2718d2abbb69d98e85a8ef5da85ce3d79fcc097cec9c3a3ba745eb38e5798bbae3d8f1a7d6d177ba4075dc7e142065438e76cf4fb5d9bc574c2cd5bbd56834e3906b71fe201d8d116fdff27d43ba52f0656e2398eb717d524a23b1d6e44ecb7115d93c54fbe0b7cc05ae0eeb5294e035776d8f)
(br 119
(pk 8 18 0x9495bde0346baf7e1e98eca4560a483acb3402f305ffc9580dca7446402f8dcb6f895006b3eee65bded798f72b1b8bee5c5a6b1e8285b5f1d4ca527b4093196c487f4c6c1a4552229be41b6600c1a6d2d224a42bf97014954f53e0123be1149a82036d54dbeac0f6ace97cc4855cbb780fb57a6b20a2d3db56c745f70ac9593b92922954824513f593d9ac140a8bee0f6453e9535916377c0a634696adf73be6dc0ffb80dcdb47b05bad3d6ad8e3ff70a03fed4fc68e5dcb62aeddabdf056da5237835280618e13a5f27296795042f828dfa20995f2e27a6b3eb1cac8f48a7fddcd1a22635ee023133b6f6566cf2f6b970526f4a63d4fade374bce0d39c22ab26b4ffbb9b6d77)
(br 82
(pk 0 0 0x0)
(br 109
(pk 8 14 0xd203daf99555ec20df4ec7b9ef02455b9a35b31f96644794598ac3cd6e2fa4146c1a5bfbfca213294822b737b4ce31c5f4ce51d19a5749424a456e68d0f49e543690fc1a478823a5d120c8bf2b09104869cac246a11ed3e11713d09565229eb1073d29914c6aabae2f5d3be3cadb37c8b6aa43f6f8473c632a9eddfd306eac5d99c7275933a2b35fe0b06f9156955c3eef5389d17387cd59ed1584f903ff29af4e3bfdcc8c7b856d1c6dcaabac27d1bee3ee3f31bd42933f3c1a948d7b87122bbc1981ad52ae9738d3ebe6508448a67b9cf61d5abd28ac3ee057eadfec7453db0fba85cc0aff7730a50b6d77)
(pk 9 19 0x1bfd21f3a5797d060d2d9ea16cc8aa437e7a2ac74569f133a289f451f5ebffbf7b20c007482e3819f9235bbcc2a42df1186524b7291a852a745cc6ffd4d2e7b792f83e2b4f30691e20dcf4f6153887e8322ef81fbeef9dc2673dbd77d8dfe73e73683d15258ee6b0a94227af17f8224aa95d3f23e4b2dfb4b291f2f69648526ac916167a7cd6a123730444e91f50525957492c1a285cedb5dc731ccf425a84ec2527510b9a35b3882469bf0f97dc2918dde50fb9a0d119fe0ab7f718e63b6e66d652a98bdf10bcc0fc693c8ee0d22a9e22d2a5bf03ef3055b3a5b96ec75a2f4411dbfc948aef8dc05f46913d9178b558adb837d4e27bf7c7bf7c316db46e946741a1eb4758e7b3eef8bb369cdb63b822fcae6015a5de5114a8045f444a82a3337bca43e01f94fae60a9f44d1dc12d9b6ad7aa0d0ee116fa399b5be7d40cde1f7a8ae3fb851ee44f959ec55828ff9bf087b3c78fbe94a5eb))))))

def case_3_0_3_4_1 : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (135, false), (136, true), (137, true), (138, false), (139, true), (140, false), (141, false), (142, false), (147, false), (148, true), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_4_1_closed :
    ClosedState 279 (0x300b0100000000000000000000000000000000, 0x4000000000000000000000000000000048748e00000000000000000000000000000000) :=
(br 153
(br 114
(br 166
(br 105
(pk 7 14 0x37e5b330298d89f0dbb56d8afdba223d67919c221719c705df2c496e5080501a8d3e3cc9debfa5bcba36d71114c2d86ee942ed7b02aa96b8447ab79dca14f8a661a8c3b8253af5017b742c34653e005686c2ec5ba3d768f86b795ea0eeca5ea4676bd974fd298f9ba816983784def61fb8992709ca1690122282768eefd231bd7548f6768ee9f5b3b)
(pk 9 16 0x37db5759e16abe647e463698eb766b9c880c7e1d2be0173bcd52761d845a7a5ae7a96fdf8042ddda76a4af8d8af82464ca46768da7cec210da5335b8eb8f50369dd1f1a623d7679ed50347eb735b3d24358d96bda2d14c95bac71ae1d1ae1d8ce80d463e1f21266320ddefba3f692bf07e65c4885cec2bf4b91dcb1585cc92a46e2bad3b7c080a76f4688aaaded61ac7368f844da7b6951d67eb8144c98be5a5bee2c02fd3b5f432bad6310d30246e75e9936c1bc197540b491c3c80489d81dcde7b2061e488869da171f16b3c0346917d1c594b2a8c37e266f7fbf48db575a6a10b773f172e8927ebb84371e74c8f6ff32ab711d6fc53e64025e8ed111d9ec6fc53a63ace03ed4609de75f6f815a3efbdd944f89ebecd7ba7518a137c769d79959186ddb740aace3fdf66b55fe2d5e79cb72311994844babbdd6d5b))
(pk 8 15 0x14e7594fc45d23bd018b70ef3be4b7a86f4064e538ba4e37f3abbef7a8508459eb65bb4c9ef74d773b44312dd67bd6e2b0ca623e50b4f483b751a6b41f2e9156cbad3d2388aad991742b47e00454659ae5c7fa4ee25ae87d1f3b4fb0869bae5f4edbd6cac1fdbd868a72d46b7fd6baa12709bd871d6fd64a5bd9a05fd2d0ace08f7acdc715e8966e150f592f16290f7c2ae928436395e80c2231437747a4a463e0dfb7bceeb3c7a508fc953b9c1bed36fe5dea0fa5166f48c15563fa5ce50bedd1a6970d8e552df83b22dfa87ac218fc72f7b6f01821c52dba171e91f4a46d32714c113ed3f5084dfcf7a2d87fe5d6f682d958840784bd6db7e8d0d6961f69f3f99422d611dd288e78deb7286d9896ab28b972b05bcba34d6e550ef9381da86f4aa5a436d))
(br 111
(br 165
(pk 8 18 0x38fdb7ce961178955b656f56cc110dd2f4bd4070e2ea55e77aa31901aea5a7425bd5b6fa9dd3e75dc4306b2086852fb948fded05857f1a58221beb5d5095f04be963572abe89552dc17776f7cc20976df737e95bc6de934f5ade03131f879d2fa49557c2bf6fb66325ef886e9183ac8bee33fa815fc76f1e63f07bd48befac87ba964a477a29815db9437445154c6ebf5e55f2bf74253a5e7d15b32b5e8707be4b6310d4384070bd72b0ae82460d2d3a72e154e9e514c062841592deb6d1233cba51dfe76d0714a61b57d2fa3630196e0bec6ebf51fbda31f144ebdd7775e90c919b486df0f6fc62104abb96406fb2e88fecd300c38c736abbb8918469d354a7ceea01220868d52df5bf39b)
(pk 9 19 0x6ffbdb48ef55777c802e1ea5f62bc50088f58a108f9dd6d57c804ad5dd6ef4b383e2217c1ece8dc2ff9fa8445305faefa43117ea1047df7c80dea46ae257656eb50997c6adf7dc3a55e6d215bda157bc06f9176f50560beb7bc060f87056f78fbce470ff623d7c53d5ef1b77da46c11cac2c194fa75e6352b7b51be418de68e9d2b6fd4b4abbaddd9b120cd9366d0be00ad4da3acdaaeb16a187c61e29b0f914a9bb17d4211cd9b4835b2adeb14db1858e97c463adcae50ade7d3fed8a6037983d633baf587f65f032dcde92184b54907e6df2a4daf51432b3fb6647b56a88c9603d60704b55171f88e2be2d98ba4525e2154ebd6bb88614c04bd2e2fe9019b39762b3e7e3c5143319bcc62b9445c25769d3a286f637c60315dd0e4ab1d7b5ef75fcfab484e98e1cf2e2843a32b4eadf9dd9b81))
(br 105
(pk 9 18 0x2700be1a21ab30e1f2b8025723bb4a2b4b0f28f9ed6a490a8ad4e1581c7b0fbd5a4a10a11f43a527db0d30e1f3ecfb3ee33a4187f3f52382bf9fafeb5cb7af4ba471f70f3a23e67b0f68e9d1aa4c86b7361efdf5091c5602ca166b1f7c43366bcad8d9943bffa4e16d27cc0e1aadc43046dfbb3ebcadb5cf650bf66db46d8f82b10da42b234aedff336dd9336816b929be6d36d2a6c56464e299367f4e83424695996dd475ecd959fdef4eacec65792c3193a7f71935a00eb4fe53b88815380e8e1652e0b3d58a5a2eff2392606b43755d8718d6f8b66562055f5d5a5b01d61e0de070aa34d42b80d23a30affc647629ea3eb4093da6a0b7bdeac20c395c015e53e470aadc8337e650ceab53ccaf8f18f4290095caa5b5aa5de8475a12ef35ec3cd94e258ee934d85ac2c7014fd0d8a008cb353e3e4e2388ea105095bda8efd3b46a899b13dddfa9)
(pk 8 17 0xba692e3bacf5091bcebbcd806eebcc2f9188b36bbcdc0b7c430e89fceb364a29dbb5bc5632e74d8f829abb8adbe235950e076820c6adc57e63f37744387d5562b9b10d42038f3064b5fbe7766c072581922725894feb795dce21ace111fdcb0f82dae2f6ce0340b4bfd5d748d429d0b8cfeb42fb77a456676040379dd933679e972dbf04af50336e701dae4b138dc9b138350d87576dea123aee1f7a64b3c95fa397be13799395c8dae218a6d3))))
(br 156
(br 114
(br 154
(pk 7 13 0x23499effc46b56135a86f417613ca22050fe695f21bd678ca25bea10636851ffadc123cb856c0736731c8e5c9457ef5e6cd21684bdb7ff012f75b2844f92a5def52ceb3ae0ded667a498efde391592de9156e9b338407da6eb1dcf2ad2f4bd897b4280355d95624d08852d9ea17327)
(br 166
(pk 9 16 0x37e4e3b2d8b7c08d2f28c1ad8a633d42142f7cf5b17ab6509d91a18d6ede9d1bbff138bd3190a37808f6339bf6bb96005cd7973f7e5961aa1f68252bd01930b4379e14d6b7a7c57e05e6774ba3167318a64de4a4b424b62d873112dd2c7606243caca888ed1c2b8ce225ea366b7bd428c117a852d859113b35b7a918ecbf16e14c29cc8cb64b81b22412668a614d35088ee5a8646509ed12948f28c712b737be8e891c6393b08e702930f9111d28add12b6e5a34221f358e6178169dbcc866df9ad8670b8f4640dbcadf8d61eb4467aa09d875402950dc080584a17bb7e224aa4d18ea6b6fd3e2f56f86f3155fbdf54447127614f8052a29bd8172851844531f05d9ad2233d0ea8e0959c29902c7893181b170516ad2e64c7446097fb1d86f2b8c2969270b29d1e91a4c6606c97f50cf236cf35a85ea2851a74678f5a19bc2991fbbca8a1430850d9ea970b812ff50d12b769a5bc117535851052dd85eaf29385f498ee27159c8bfc2ec5318936fb546c4ee1234b9931d7ac2b7190fa46934a2360c7f78b337b766b50adcfa4697013beb)
(br 134
(pk 8 14 0x1be2f0021b5097acd096f7bd5b86dbe02b63488a7c156e7555c4d2df2a98c020278add022596ca100eacd58049df4224705ba6de91d6c0608deadce54a2ff6fb880da76f323fc298cb6f44b5ef15bd844e2f81088ffe2557b58a2f1ca383dffde81762c99bde2156c12e04b232164869eef586a8518b61b61036b64ca105b6fc4697d26b86d4bb7f261e53e85c7a23ee25c8c091b0a7bcf29682b1d6b86d43c422db6fdaa34916ccb47b5bbd27eb)
(pk 9 16 0x3af48962e34a33a502cdf71d5a5fe744ff5ab099bd03eb76b5cdcf498886cb225b496ac313d6230ec8cb375995080df58c88c65849bc55c2627d2146fbd5080c46f7ae39eb6fa4556b8ca497b8421b74a4041da35a8a14ea7dee92aa694a5e11a7dd64a64c7114f96f48ec4631f4a4cc74b232d5bf4a6de12b7e6e12cbc614768c59a0de82f78a5efc738ec203f8d9a2a85f6863799ee20338b97d313ee21bd6e5837063b00dbc141cb8921318e4cbdef48972dd62dc28ec9d72ba98e6333a7d41dc4b9644960cd7edfb97df40a0091276df8da31121ff51082b7e26f89232580465959f1118b2cf00bcbd6a127094af472ace890fceaabd5c45b63add25ab23847a187645050855897f8da12b72edfc51264008c8741de967ad8e46b1f5ee029d178b7017fd647a94a5137af71c5aa58c819d1206cedefd3859e06d423d54293378cd6a7a8fa94db8d9a848ad292335b92e101ebdf))))
(br 111
(br 165
(pk 8 14 0x2a8cb0b1c7d370368e8219089aba82f98bc02ff3acc75bc4960dcc32f33cc0fa0eeb8ce6e2df6ee263d0a3064dd43366d818325852c18e46fea0c7f557f58ca8495b6e64f3d56f1b96c00beb8936bd3a2dbb7993cc2b34a583c882bf32844fdbeb0ac3da6a2ca86f4065bb89c18cf9bdaff9b462985eff9cedc31de80c2b2855fa18f782ef5f214c063de2caf20b6350ecc1e8c84776750515bcef52acbd5083d75eec0979cde29cde16d)
(pk 9 21 0x11f085e6dfedf3a9ada11f8805b316fc2ff00a411bcd8a60fe03b632e236c965501178a61545663adcffbfb624d20be7d40336e3d7a401190ee7f2973a8c85f17ad4ffc77c0195f6c838756fa5a82f7f1154bc530537585f6fcd86923753f895118d4533f9ccc846e6dfb53dbffc40c95a39b42eff7acd8354b235641d12daca5c1d9bd2438efa587c1646440a68ce60941c06f46dbfbd4965737c8cdb7c60336d24075661720e2986372eaf3d77c6e1773010aff7615aa91979b4e54239825855ff8518a60109fe82d179b69d6be3f994628453bd6907b51d846882b6a33fde82403c178a2d75bef46ed229ffcdb6c722783cc53a084a754748c1cefa52f012df48e972bf17ea10db14ce7a44f4991a6c7f196ccf62bd1a85a33782bf47fe32b3b662b25896c29b5bb66d2d104eec056c11a5a791ba8227b0bcc5abfdd4ae69a5c53057d046eaac747369aafbcc9ea5c5beecd211fcda5856e833e75582b9591fcda56ed1550476ed26957474e89eea29978ea2bf4be17b42e49284bd460f238c5a5d6f4398c5da42f9ea50b9999b81))
(pk 8 14 0x23a8567799b4751658ef940efc0e56e2e64285efb68d011f7f98e05950853e23fc13ea508539b25cdadb0a252c2cd43896f921da405120f94f3bb57a24873e9b938c2ff3e855a87c058fad4fe03bea1102bd4b6d89c468177cd542137a5eed4b8e512274a43909e56f1ea5eed0e164f07c734485096cf7350b6a53d9b66d2591c8c4dbab0804017b66d0c2b46f79cc4f259b4cdbf09b2526edb058ca28169b25202f6bca7f540d51cdb8b7c4b14db627855b)))
(br 115
(br 99
(pk 6 13 0x8b29b5988af67d5e5c583e0aedca11cd5dd1893464a29eac9a3b1ab94c37267b1dd366d2575b446696cd92dbf11a852b3787d89165cb1592c4d3db7e3e996dc94329e33e8ed185)
(br 111
(pk 8 12 0x467d1d6c632360ddf47b0e52c8a841150adda48a0146f92ab48773ef5bd8a13ea5b466f08a7c7b15a7c14c8c1b215e92df4105d44ee13a8fd6e26ce68c156d3a912575912af9125e35eeabfd52fa142a8bbd00d05d875ec590da4c464b6f95512129b66f17655d50aa2aa25d52633c1dd1180be8eab7690083eb73eba99402688e58d791943e6d237144add5e9513787d19947201691d4947229b5f91e7)
(pk 9 18 0x67e59f1944dac5fb4ab3e66e7ba232a8fd7408f2dbf4662dd7339dbf19aeef9796dd58afa321a89194475f1b346df37c6eda9dd5fe889bc26d052eedb84293ab78ac2b0a29bc3e65195184b904190a92c3e1d6901049519c8371be55e8345ce8c66db5dd51ab2579cc80be80cdd1f0503faac149bf09d6e30e872320868f8e467756f4e8a1462bd56e7011ce9b1cb0990c8e58405949a1552a753089bc2023c73a1cb0d98319737996e40a24eb7a63e28c0321d9bc6786e373b6917b08828915b6119d8eecdb5c675b6f70aa82933d86c96df8af480fb358de68ccadfcd99941284d59149b6da211e71d4b954d11c808462232f6bcd7c78d3e0a11f4f9574918153188512c28c78d3f3774158ff66d24a7564d36cdb354ca450aae66dd5a37b2501ed8caf4a80af2659a392212932fb2b836906496dc8de6023fcf59030adccc54973e1b0a7e5077451410abdc8c65140336051dc202e2953e8f1cde94bd83c63ba285eb)))
(br 127
(pk 9 23 0xf30ea3694986c068d2b2359936bcd8edf2ab0b2ad4bcbce4d69eda49324c3a1936954466d14b2f39119873460f1be43a4f2942f7ccacd6731ecd7ceda14235a0a45cf03f6f9f6975e3158afcaadf154e6df7d02cdbcca748dc4f36d23ce3d3b0dcfabd6788f2e667cda30e69b7cb7ede9dba1cd19947a738f4099b22498cac244f61b039797d164cd63d116e33e874288a3dcf6ddf8057315815b7cdabfed17af522c988cbc916b321aede3f4a25b7e7b1d9bf115e5acd591de16ac49b58ccf97b96851db9b6c08237b0a6853526a0b6dc67d0e836155f4732580e4cf1a6ef200c648c0319233c77922e7845730ca6e34995f4d889e3619c3c79eda14d7d0aba0e6df1b5d5bdef01b3c962b2303665ef0180697cefa1ed47415b3639917ae69b466fb3d6a736d2276a102a4cd60ca57a15cd18ee0315b4894722988d5e856b3564069348273ae9ac8c97d59414c7b194a4d59f91574873466b334533d9eb2f87aba6b0c969ac6bf29d355f065766c2b14dec52096e935aa4a9ac6612b7cf58ee75d20358eadfa1f53da4adf86e41086b8929e532ef9e6299766d94dc61d1f)
(br 111
(pk 9 17 0x2243b5934b6cac448dcd80dacd2321b4aa7a30d8dfa17115fdde5f136dfa18718e5a1005a63782265a62594acaf4561b5bd1f386f85a18e47e6f8e4568a73237bde17c7ef30a62b39827487e6d39b7c39d598bd54a30a61d6f9ebf4369ccaa155d77c3a6faa43988687b7566fa0af318556f733cd6ada3f69bd072996673de847ec3be5e8a6479d2cb51f4ee9f0e6df89548a0deaa518ee230dfe852744741499ac770f8dfa5da47d8de1f35b5d89bede5e363a930fc4918d93791b08ee06e33978d8e8effa155337d6017f4ded771f80c56d98bc1f4891406dbd229b14a197ad21f891cb985efc98f09cdef6d118f79d4e895fc48aede9305f12a5c56e23f75a4c3ec24552232f5864c2cdc0863555d3a9c7ac230fbd88dfafa15576b261f3ef59adcc2dfa71d62c46aab33360c665cc56370f9ad5f4db68360a6290fd94954020536b3ab9d420bda6f040d5e79d8ea6f0671d71c6b4de3580f66fa6412c02af730c602d77368c7bc59c7612a92c084c7430118ce5a4505a46c8c598925b99ea732314c69a5c46f50f8034ea0caf459e2736110b299beb37d9eb539b6911cf2600c03fd3246fa1411b1dc59736f9ac97d61ce25be4b0e6afe76d0aa1)
(br 103
(pk 9 16 0x1ee370d942e61f5497ad3be619c3db8c01abd4ceaf8f8b27b18af67ecfb3d7950893e75bb7d293234ef9e6c725b9dccf6359ec94cd84b69df55096f3c27abdbace864961eeaf7b59e3263bdaee1b3da2598c3e2536a44b55ea1f041bd1ec96cf50b981e8fad67b1432afbdb19c58b679950cda3112c75bcce461563acf2673dc4d2dd9a7a538fb3c44adcf59ec74a77cf29258f1b3dcd29e6284e50f92ef822c0c9b7c32553e86cf6afa843dd364581936f86b229967a8578e24f74d86c19ef91a587cacbd15ea11e6033d499ad2f9caab233e896159f072a2fe89956a25a75beafa5ddf3864c2f5ca03e5f6b67846fd757b8bd4fecd33ad4a0a6c8aeab8f97c5afc97ae8b6eaacf77eda0b3127e919fe092378b2e666efb4b5fadc3e5f7167f56e47bf07c05767ef842d9b47520d8bb6dbd51a1f1648c33de56292d59ccf127a1e55ebd4ebee46334ce1640cc55262cba2d9efcdf8a692d3a4625c7716578c1666f5b90d2371a930933a35b9bef706ca15ecdfebca8a38cd87af77a8c6f37aaf1be525893dcf74e9fa5091a4dafdccd6f28ccf7a9bc9e3eb)
(pk 9 16 0x1a4360d8cc95bf6973548fcda050feb9adc224a53e508a68dcf548286b212cd6165f731fb48c8e65abd79a7c02a914c39ad6d93f9437d2d6b7e18c053e2cb0aa66c06c25292bf1fa35f28476e94c7f3ef2993ba348552949aa46b19a4c5304495b6d51dccca73d1cb1c35c984472fdbaf5b6f71475b6d62991d2ebc61bf4bb596e9b048e54ef28ccb766b1c94e6caa3fa9011f13fbf113dd4b9bf14cee6967896cf54d001a4bc343e33c8c97bf008fd2580917311a8ada2284b45008da7c4453508f51ac8ede690ab3de5df87535996fc1d114c036f26719009e58ce50b194be91b184f46898e1f57c8e97012336db112f56123184f1a850d04aeabdd29e15bb1e6f13f6ecf2858e15342c744adcfaf39bf7c5bf99856e46942f745046973980cdf364de33c65cd7435b1b0cd8d829a3b9187cf488d2df6115db14d297b)))))))

def case_3_0_3_5_0 : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (135, false), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (147, false), (148, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_5_0_closed :
    ClosedState 279 (0x20190500000000000000000000000000000000, 0x4000000000000000000000000000000058668a00000000000000000000000000000000) :=
(br 153
(br 105
(pk 9 17 0x71785682c6a90cfe2f6eedf4415b05abad1d37ea12db3e3c22cac961fc4f79ecf7c412f45e7b9fd8eb48e7d0fb6ccf7111657009fd9ef667bdf1043ea18f439154815df89ff7ad168afbf0f85894dfdfe07a392990f4ba8e89bcf53e5e0510fb0cf556b44583d5a17b14f5691db75f8711a2a3eff0b0158725c6e9f0da864b5c7110fdd868976b95cf71e2bf51c7e407cde19b95877cc701323a72fbf8ace7f32c9f3defe909cfe1efdef5394ffbe3f81c6f9545f8eff21803debe5957fbda633de1f678feaf97ef9b46f97aaadae4e1169f07ea8bd0e628f781d85bef6cf007f7448b23f4321ad00e3de073687dfe43d985803de89cc621c2c44f633c1b0600d35d7c2e1caeb521d8a2695d9eb511314466f7bf7ef801ef49e48711355abeffbd27d4334176d8b2015a077fde80f98b3ef56a17c705f475ae1f61ab77c49004d6cf4f95dbfefbd3dec6da4350a5)
(br 115
(pk 7 17 0x5b48822b22dcfbe3772d10c02cf40bd86fb6a2e208f6d2074caf6eeefe4422c8a6b05b9f7c44a2dce7f116e73fc967b6a506ab0deb7d1617328d43ecf3fe077e40b4eb8e7ddda4377afbd88bc37a7f6914d5e5ceddccbaa883fe0f97bbf508cdfa2652d66f7b5b3c5e651ec3fbfc489eee70b2353fa820336886d67136886033fcfa58f577)
(br 113
(br 114
(pk 7 18 0xc46fd8b8b29ed009bfc4431f05fa412ff22ce700df250bf81550adddc650cc0be99d238d5690c1f05e2a376b88e907a8e32cfe5f6b3156bb448dd8ead56769377638040fe792ff30333c330f88b5c3a9f50f1f5)
(br 102
(br 156
(pk 8 14 0xa8151adec3ad71d74061420f1ac982c2f0b937e95489705b2ff80b4981c2d1e56a4e3074cb2f203931e97b49260330ae9bebb2980723c0f99833765d1105b2ff9bb8d12f696117db37faeb77f313a5e5080400a566e5da40f7a46705c2c4a1b50823aad0eafc9effbcd664711059e6ddc061ca0faf82d032623e7c3805aed7c4581930b99562c40daae8bac0d01bcebfacfe51420b0e53744562cf9810e997778ead)
(pk 9 16 0x738bc647cca8757d6a73add1af6fbc6e4681e15f92511117ac65f5900bf94598d038eb4437eaffca2cc6cf23a07fc5e4446eb4115796fd02afd0d1c63639b97f9818e1d4fa847a6505d679739c0fa397b5f0ca02d10bad576b25ba4cc5ce86f0b96f71fbc3fb1ebe6bb5083c58a4beca824368eb7f301326bbfe5e1778c385cc4266ab0be922a2f7c3543e175b7a1a38e87c165ad65fefe02ccab40baee711c98b482fe5ffcdf45b6ff5ebde3df0ed50b07d8a00f7702176acde6285d956c485e32bb956395ab57faf38fe62f4a762b57f95f59dce53bff83348acf2ea75eefc143bf0b875ce0b1e6afdaf2fe28c75a4a7f14e7fac8fef81c3456942ebf59e4c160dedcfed0f3916c71fca1ff7bc150c96aea398e9bad78fc86e9d01c1618f950480cbc075b8ba2a35e28e2d42d93284c182c45596b19db60825e16c9ffcab16bc5fe2eb8af2395ac3803751beec3ec2b607cc63aacbfe4ca11ce325f72e3079546ade0a529c6704a5107919de6bab5aca38d17bdf2baff2ebfc2c0eb761b4fbfd43aaf7f77))
(pk 6 11 0x189796e0b6aeee396918417c5985cecf692d11639d54c591ff0eee2caf59cffa42ec397ad73bff7c0b2d73b6a5)))
(pk 8 16 0xae78dccac764d692ac50075a1956f13f98f9c95a5bb8df22cf381e23913a15bd7c6b517ab5656ff7c15315650e84653dd0fcc0e72e5a094fa05ce0b07b6f77aee0864ee7658ac15b49436a459f2bd0fb3c12f6c0b770727b66ff87b6b37b43f03c4883fed503cecfddc8b15b4af4ff285bf1391dbeddc8616abcad2758b1166b7eddc2b3cae70a42abc85a23cbf9bdb03c7d46f9388645a58f))))
(br 156
(br 114
(pk 9 16 0x16bbe27ddda48b3dc93059d23f58024682804079e1900ace45aece803cf4ebaf1d922bad4a1127bbaa5ee8922d7a47d706a06df394692f6ee5abb2650c93555f316edbe458891dc8b6fd89ef67b6caf7beb1664e9ecbd79e91591dbe1d48314dc245a856c1eb26dfa0776c439e795c02c259c91e6bde5dbe0123ace18e35eedf2b18d8e399395d296eeb923fe0db6f9e342c2df32ff7b4f8047bff9a22f7665a688091050b777af3ff6f8287fef48d2858d677bb7c7fdeb7ca1795ec9f2846acf0b73db57fde88aff5ddff5d7056b722b9d58458e9f59cc65eebb3c7bdebe367ad85bd619ab975ad3963532b3f1c04812bccab5396269971fdd9e2131b9938e5e785b9eae59e5b7a85c9e96ccaf56efdef4966792db756140605ac2630f808bef47cafa9fdfeb59dae274a5280fdbc91765c8cbe32fb1dd6b79736e5e00ed43e5ceeed71a58b6daa1d667bb7168de2cc3ec72bed2b92f1935cfa50eac9303f266b287d4ae0f7e5deb6e45b098e4c956b57ca3b9f525293def54950f58637d39731ad23928ad72037a1efeb4fb5d2492d5a84577adbb9)
(br 80
(pk 0 0 0x0)
(br 105
(br 157
(pk 8 13 0x2f42e7559d89ec9509294957e5558a46ed8bb2848f8eb5f9d20f3682ec8e50a502e635b524998c1e2b23ae454c988d157bdeaa121d1bc8b69ab74a64de80b77127d5a56e07c55eb1a5c8b4d25ac2e0da27531142ca915a4576a3bd1bceab749ae6f4bc43492b5f531d955091872b452a497212972e5b57c67dd2cdbd142bd6d039aef55e89d1f6ec07a905da76a572508619dd9a378b20782e757285dbbd6ec41727404656e3e5cc99b)
(pk 9 17 0x10e8d0be750b92c3e4987d0fef0528ebcd8401625bb1ed41785c55856e0f6d8f81b728015a86786a06f1e8ddaaaf0debf15498592d708cfab6db348ef6fbdcac8d15bdd294dae4a130b1c1605deef55be2d22cc2f723eed8ad87b5aeba4bbc0a92d29158db164addeb90f3dca1258d79315943bb3dfaff85e7d3195d843481c4ef93983dec3faa870e64e05c8b7b669a2178f9cb5443c91d49d698e860786db991da5becf4b017259e2a0f5a03d2cfaf700101fded58699645b3c571c286d0bf7a4713b4862b5571160b7bff0bd54d6ae3a36dec66622287f787c6780e6d2c9f2f7faad4547bdeb7ab56dfbad07ce56b311d3e8bc44167b133bd95c162f4daca4c773c2f43f780736fb90d928ce7d11359ed6acf7bbde39ad46b92cf039ef6d15c75080a81c03ea1ef7bdbad2a90d59fe4176c2d990d164e898c04165698d8e5e1efd99d5681ef422c5f8e198962fb8b50c3e177c9ec075bbe94a5))
(br 113
(pk 8 17 0x49fbc05e6438d31a8719160f971cfbd672380cc72d444bfcf3c15763dcf35ef9ccbc47252a080c05283e00942d61a7665763809e359d6a11a316d09b407dfb90bcef399742edc88ed36a17ae875fa7cbdb987110195e6ce5ac8b698238eeca458041edf4dabe1ce6cb5a5b6f532a35a67a4eb105ad574dacae2c941e5080c9b28459ad9eadf3763c6e2ce59ca22577ab2cdb4dac72d3a4eace77760d88366ef63361e08f36c56bb918db60f358227335c4cdb4c2d4289e988ca633580ef2bbeb262248e50a35891a59bb066ec9bba2cd6a8d0f039b16936500ed55f5d1665082fd42397a5cfff)
(pk 9 20 0x1443df33e78f785acd1413b83c7ff22c4581563940a4ffcc6d58bc3973780f1c679e074aab45a349c8864073e7b42a657bc7bf97cca2ee7dfe2de23a2ed6732b976e06072d64ccf53e15296e476ace61cefeb80433f76c459b54f66f8b313adf9b2f3da043db60cbd8bc2acf07fccef3bceface6d22d7d58df6b4ab63983c3d8e40602f78da4f8eb38f6935ab3c7732835b3c3c44bc8bdf08fcb058ba62df04e3813790f9b2746ef8ed5238bdb61623add1faff83d8ff98cf2f3682ef81ef96460f4511cf34433dd71da45ffe6fbfcda0337ab001f9e844ce63b1629b6a225ec23d22d36179cd6af308e1006428b2716ed672d34bc447ab39a2afb77616ac4188991f7f8e611cac177c0605c5e73473e4e7be6fb6cd98c3c08aaaff1123adcad8467995a85df0e4b7270b87232c261270be3b56238d9b5efcc2956f7916bffcdf2da64d9f29b01e2fe591013d6d772ef)))))
(pk 9 16 0x1e917ed0a5086fdcd74b71f7cf8c8b40b691a6b3dd6f799fcd66a7f835b567a523f651bfc745f138845fca7fe17b348cb9e816deac2529510b0b6e209100a7b5abb9e3e4ac2a6acf6446a3cfe4655b8d73d02b78b6cc7706029436adb2bfccdfa2f77f51fd1235bd503ee3531865e7ef99e636fb6a50fca16b367872dab3d69ac639162aaa05678dde5050e3ad5d4d637ddc5084d2671352bf2b087ac2011fb7d3a5bf10a2a8bc5539d658466dde209116829260a373df16d8a11ea208154eefc2eefea6f8b51f9e52eccb3ebd5b6145afc8bc3def6fbbe94a5eb019bf4f9add68d0af1d023f004f3811fb1c1fcdedd8e2b46b6dedbfab3fc7ec7319cfc47f9e8eed2d987fc71fb9f88aff16ac7edf6dcc58f9449290501f16eee8d64b40e78fa624291f98c6540b54aa3ff90a71dcea18e5ab20cb4d2e0cbc7fbe6d4a80634e39120a7e55f81e23fb690910f75bed1696ec7b53f96f3ff9408bc2047ec711f68573b498dcc0949063f2d22954824573fbc6a0bbe35888d6fedf6d4ab9)))

def case_3_0_3_5_1 : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (135, false), (136, true), (137, true), (138, false), (139, true), (140, false), (141, false), (142, false), (147, false), (148, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_5_1_closed :
    ClosedState 279 (0x200b0500000000000000000000000000000000, 0x4000000000000000000000000000000058748a00000000000000000000000000000000) :=
(br 153
(br 105
(br 95
(pk 8 13 0x6b564775d32f6c29b885814da455eaa10075d71d25e80e43768dbc70ee1fc970aa7c447b36298f535fb880bcc36dfdea4ba754e10d6e89310a6bae2d79b76c7801dda338e27457be3185657216fcd9da29d48175a573dfbe01712d17312ba858a3d64c2f6e6ee3d0b8555ad697b486132840494d9e47af72baa66c530564a7871c95d1f4bcf9a4f465f638f394c94ff458e5703775433d5a51eb4d1286d263c7aaba5c0403852b77cb889e9b04ba9e3cba9bf500eb74db8b76431776c9)
(br 87
(pk 7 15 0x37ef5c40388642c22e4db6ced011e63b5c526b5d265908d2c6f6a0353e8b7d26ae37714c696faeeee130b829aecdba93614ad5316013b40726cdae8d0dfedfad71d747a174f9b44db7f3a4b3685d6a121d19f03b5ffca18f3a9337f3fbb8070fe8c70a6110bb1436a13690cdf8dfe3cde9f7063dcf4029f14e6ce2b737e008a7366162bd54eed8f)
(br 175
(pk 8 19 0x2274b88876dc93ea3fcc8f4e942932baa462c385d1ee2e4bf856d2f52845da3c7adb96c07fa86fa5c5bee52741bdf47fe8875bc37ea2ecae8f76c921e74aff6b78970abdca10db7c1b31528885e6aefbfd15849b1fe8ef528f14e6c7e8cf849f39d158551f365a8cb0bc947a9db42b9ef0e3df12e4b14c6dcfad9ef0abd4154ec387ea367428978cd6dd89d07c9efa7d105596ae0bf6f996afc4e9426b32e4deaab350ceb8e979f93bb8e25b4995c0a8a7529250ef85b5a2b285964f)
(br 183
(pk 8 14 0xc4f75080074a8f175a5f45da662b1eb5222d79335c86b0a7c8e921b0d81d3a27b884301d292d1eed158360da7e4a35ae13bfea64c1ef4303fe8dfe385349bf542330aa1768d0af17f90cfd253fa340eed15e7fca0f2f16fc36db7f90c8d5e929fc0e5394210c944a0389d1eb400e430992ca74a1b47bb4cc3ff7e5b24dfb5ff64f8b1694216b881c262794eed4f8023c6ac865fd3bf6fb2bb638c8c340e13c07df0a579c5922b1ca2381ca718deaeda987)
(pk 9 17 0xf7910db7e6d29e3c57a4a51584525bb86dfaae2823b8bb010bb7e92b60d153bfc94430b0da29b7e2bb09bfbf926fd4c985c058b9efae02df2fea4dffbfcf2486524530aab1b5785af49b001f78a625ff45ac593266ee24c8653808ac2e5ea4cd84aaf5e89bd431e93bf9fbb62029f9cd80e57852c729c6395ea76ef844925258ad8ecd113304f332972bf769180e272f71d9a22d7ec2026d803fac94682653a6d86a455985a527c02a1df014d6808ee0b099b584a702da5ef4c6b721877613beee89099b44f37713d8542dfef8d3bb91d4e06df74b8777dad7b81b29c647ddb942f70dc5301a5c0dadc572b7f372413a29ad27bdebd012f96fcecdd4b1710760f7eea3cab585b6333e1489b79b7c4f1dcac6e02142437d80a6b4658fa46ab3ccc6afbef422fe97019b3698536c7df89f243b886539b4ed4a05b373a5514deaf780e31b7e93c40b490a7bec3534387)))))
(br 114
(pk 9 22 0xcb1f57add7450c905666ebf73994f33f9ce2b6aaaadc88037f15e78036f942f6e7716bab64ed718abed53abdeba1a69773a7917ecab7ba5bb6ad5e42fadedf9acc3fddd222fd5b8a69d05bf3742ae302194e81f7f4e88994ebbf678b7ba4519679b6f43e47f5d9edf88c0af2b60082ec57ba7eeb1cc57169f4c5a671ac369fba04b7db5946dcf1fcdad76e73daf92112e31d94037b8ca7445bf14f4864030d88bcb6e035ddeba7c659eb5bf11e23f244ecab00ceffc5fa2be62fe0aeddb41d45332e90d25fa6f496fbcb6f6f7e8becf1ad249d697bdfa5db7030d6fe8150d6e0d74bbfee32a6bd56e33ba6dd75a0cdbc5acd3109cc4c9b45adfc1bd03378277a98bfb7e1e40ab8dbc2de515ee3a65237ed6777f36f2e45a7360ca92fa69427b1c8ff9e2b22a774b88007485d85c6defe4f8d3b64aa74af71acdd67c90531c5aed868853a3e714eb28f5035486eec9142d7679e6bcbe4cf035a22d39b7685e56bea496d7a6901a5102fa268b2df8cf1f66b7e69eb96c077480d2a4f1368e2cd5b00938b64e9f47d7ab769d491169996b82115a7d8ee5c5dbedb3643)
(br 102
(br 127
(pk 8 19 0xdf697f05d1eb8a0871dc6d563af7491c297f85dfdcf24ae3143e1692337f82e68bfcafa40694cd103e6ff5a7b19afe2f8137bce523ab8b795e2574334363e91a91a84dfbfc7bf4b9c1e7bda58f3aff320d56e40d6ed3160ab7f1f61233764cd87a350e5e71cbfc6a2e30e852bc9147aff9d629924de5298b3458a1f3fce4606f498104bb24f559f2e79573a1171d03a9bc0deac810776fe0d8b76b7b87d3a0ff919436336d86bff565e61f0e983ba0bb7f5d08b3d743e1946cb508fe5d5bd2ac8abd2697981c1e475df772582d48dbdfecf323fe6c0605e6dfe393325b6d71cb9a2397f80c0ef94a43)
(pk 8 17 0x1d5e54759527363cdfcea57038cd01dcfbb5d4addcf616fa42edf7f19518d2477aba817faf336383dbddebb87981ed4c481877f9a4179b408e5fe3485c353b5a58fe6ff9b37cd3ce397feef3ab5326526ca7036a7738071d6f8c77fb2b2c0e6d5ffa40e62ab235109dbe6ff9b1cb7c3b513e61334a6c2f3ec76ab0387a628e58a1c69795ce3fbbce9be6f87c53439595ebfdbf1839b0e5fe5dfe87d20ea082acb1d5af2fe607ddbf8363343a34b719c6d9b4276bfc183c54f9ac2048675a56f9cd80e98997e41e8d32dbe5ba74cbf324d3eac85a76bccbf6539065b783d1ad7ffbbdd0b73b7480c0ec7419a1d7a02437faea052c9))
(br 127
(pk 8 15 0x893799f8ee70fab9c5fe7f1146ba39f7c6b30a24a80dcac789509ce0b2b77e756e49bfc5ad61f2b9156effa5ef2c5913ffbf6f922df123a247f34e8e2e4b3c9623bffa0787c72cabdaa080c7f2b80c2e3f9ac6355d9adbeca0bae8a7cf24a1278e2ff3215c1ffeb723b889eb50bc9139290ca08ee2d2b8ee6ee57bcd6fbeff0c57429a86cab779f3c9032f391272396f73eee3bfe8ac1ffff775a87cb5ce3dfbe7f6a91ded7998c932710c88a7468889ee792a16d)
(pk 8 15 0x15c8f8340b3f770bad278ccd9e1f4a2b0ffa48ae71ae8d5acfdf1acd263e1942fa1a509cedfe2d884374839627497ee711a2cc4a86eab87f47ba7268bfc8a44b1cbaffa5ef3de2ab15ddfb78015db7878dc575ef5a715d7bce245578196a5da193a577bd8e9fcf7a4d79d0b29aa175d14f9cb7a849e3cc4f55019d4ff57712521826639977caa47057957154365e700eda897f372e57b7d4eff10c2b8caaacb64d9e2394eca1f0cce700680cb3f948592bc1e0393bbbbb6c9095bfc4ca9d138935788a50f9994fe24aebfb9c2dc75d4973efceaf3bb86131ebed57b5d2739c3ebae5c7b5d50954fe73bde5daab2ef2fefeeeda7b77cfe0b09b771f714de27739ca0ff718ac3a1700dd355ef564f661b74561384b5e55fcedaca4f5b)))))
(br 156
(br 114
(br 154
(pk 7 11 0x39542b725158bdc700c567d75db8b51a50adc0a699eccb7b849cd08458634b53951bd42b77bbfc84eab506a14576ef316f9e0ade5b5a18f657e5a2725c37a1fee50a508af7f5619e2e8a2706709ac0dcb98c1d6258c07fedf9b)
(br 112
(pk 7 15 0x3897644ff8c80459e3ee8ded598d6e1780369bac16dfd4225bb6b0fb4cb663844b59a8f28813d75c4b0fb938b36ec296a3597b3dea2d4b7cb8bd9e02ed737bc0172c1eb1dd7ee75b3c1efbaf191bcc3eecf7945b9eb0b1f964e2dc44f59ec3ab0a2f33c443e0e8d61f75b080b7230852717a537a35804b61973dfe7f8d57ab5e29d0aeb2d43e6791dd602dc8bd29df)
(br 105
(pk 9 20 0x13e642e5bb1c7c348cdbb0c992c934a4a1b50b7fc64c2cf63bdd0db96696b764a9888ddd9ad241e9f7dd1a17fc02ffad1132ea1f1edbd4930b34d7ff14da26f9da7b82b5c5937cabbf5834685bded424a4142c98312a7452ac148a5a12e534a742558919047424b4fbdc0a6cd3baaebbb5e23ded52468adcaaf57b86c531efbd17614d245eaada99e1f3b5cc920966acedf06c53ddb5f8c81dcc956f4ddb98b70533bad3b5a47c31fbced0a6a10364a62e3f24e41efbd689ad8a49be0258ed15bdebdd2e0238adfee9d3d8b2c21f4774ebd58e14f61f47a14d67b14d85d4768b2f50badcbd07c599214d9f120470b10bb3d792d6ad2e646e4530f9ee0dbdde524fd428f70abd0d9da367ee358dbda29eed141afda2b7c767af252e0d96da229a480cd9e65bb1c774a4f325250fca679f299878d4206e6d6a4a6dc2dfbf9f142c71980e17b0fa7a3dcf6254bb7e19a4cf18527)
(pk 9 18 0x6e75639979ec16bcc2829bdb1e6c968d17997fe0c5a65e2b4f82a6dac0f5cd363ddcd370215ab270c73c6abdcf691dc679a8a6143ca2fab6d86c5e0512cf6d5e7ad8cf08b3daff7667d2e1cffcd52364da3ae6b014f9a62d3db483d57da477bd0a699397184e65c48edf3073e60114c1a114dcb30689b38b5bf692dbfc15cbbf3aaa114f88d4dbdcc61f816f8b4443e9f14c289b3d8502a6dfed5acfeedf0fb4c0235888d6ff058952e39184887d6a0324221aa8225c299573ce3bb6d9ab18e7a7db74b89f9b8902edfa5dc417252cd6913b8b7c29b6f5d82766e78531cc833459aff818378e239cde78e627816f831797d025b753466c5325c2ce6b9e7696e29a2554280f8bb7336e23a82e1fb1626eacb8c9da6fa24dec4edf3126dbed638ee502731cb563e1edc5fe93138a6b69fb799))))
(br 105
(br 115
(pk 8 13 0x4de02119c859f68e9962ef6cda18ac0b4d8f7958ee1dc53dda7f542ec771587bdd0e117b8a67f8eebd750678512b3ddda3b853014aa4eec49a7c3c776d82cff1caf5d49393c5b1057b7e14525b68a4d8adaa4db3c61f76faf447362a9d45311711c12b70f1979177561054fa6932c28ea9bf4a856320b3e8153eba9a24af102a8ccbddd6ec7fc5bad1d4735c6e3793c627b09385)
(br 87
(pk 0 0 0x0)
(br 113
(pk 9 21 0x185c58671e928f92ed36bd0a65091c05bf6da341cb1f7c07143395bb76329b17711da50a4c361da14e862e186ce8b32995c7a930ddf034a3bbb00e01d0d4e8a1768b7db14de5011f7f8dd80bfc574386f49ef2d39428e80c3fa86e4c43b470954ebbe6d4ab23857ff0a5efe2cf0b87c4f6e443d2edc94bb7273f6bdeff0150837cb387882cd2ed765beeda687c044f0ba521ca29af34fc387c1f6fc0230ef91e1d9e0042af3f78a6a19b625b9d5bf7138bdab168f2b71bb79ac5facde11e699dbb2283caf36171eb773235f989eadbdf8e6678f77701d5fff853e57a3d61c9443abc29a357ad7fbb19348f9dc9290baf4597946999f77aec19a35269e414f28dfabc05d771a4b0fc4721290bace2ceeca196af5a413c58a3918e606a6f9449c62507850a6932849e08d41e5bb014f8f61c0da85eb27b9df09bf15a56e1526348f5b9f57bd1a0bde8362c5b9b72bdf5e5dda07b5)
(pk 7 14 0xc737cdaaeb57bfbd9e1f3543ecf7f9c58859ebee9d07addefe5c7ab9adcd76af33fe51aeed43e083f21c93ca108e1e50bdc4bbde03d1da13997aa19eff2a54bbe20fbde2f56f7a91db666cfb57f81dda0044f7a0089d8e6bfcaf289ee26f91d844e615b808f776676a57312dc76b7dcbe03eec16891f4a409ebd0389fdc1e2873c3cbaec0389d869743ed85))))
(pk 9 17 0x5c613cf89a1f7b7f8cf32551bfbb88954568de227b727357002eccd1c24e5aeac3fe60aefb6817b576ac20bfe5abd22781bfc3e38ff89ecf6adefd701fbec2b76ac2a51c459a0456dbd5b7c2f6b9c4f79422b47e67371816b9b5bef7fe0aa59989787c9465ae7b6d847465ad2db07b5c53010f314f560a0a6f6328048a2fdd93a6d9cc168a36eceb24e1bb8bc4e16ea321f328116df426371f9097cb5868b28ea10a085f100b5609bc402a114d19fe14df2f8dbeda05997b89144e160a973d6cf349a412d8f5a59e0fa5233def79bff7c03016acc8729e8ccb6cf252ea3579e39610b3499943e1eb6fde021958ec3e6476f99ec2a1ff572b2ff00247f9359cac227b8b56ff031bbac96f9e1f2b98a529400cb450b11ada7ffbb9fedf2840323a35bbb7ca1cfd5b6c9)))
(pk 9 17 0x1a69f6787708b4cfa5b4fb3d948a2aaf432f7ecf63aa1630cbb16bc8aabbfe7c88b3e32295782c829d4843a908ad2ad9627915a7dd64f910897a143a5d5b578e0dca217ca378c34c7a3a0ec68dc6afeabe60668ac26583789775b834f8451a8550cca15e7af4cf39c89b357df2bd7fbdac215a6aa67b1c7beb66b9c25a7f7e32f3c2815ce2b22942cf7eb4d5fbe0aab799b2c9464f698de6324445cf00c5626b9ce722e3a7bd9ecb5b758335ad52a8dc505694ed50f5cb8e865b3c476357adffd0b6e2756f3e8d475d52de21159b53a957b4f82f1fd6e3f9f7bcca667573dd03629bf46163984fe6f0fd7af7fd1ab3e6b1b899de5b74e8cd8c7e3b8dbdc441bbdd1402b629bdf596e3f47e7a9f321a42b8fbf1e8c8bb32ce99edf8a69f466711e5fdf734faa77ac27f1db71ddb42803333e5a4dc60cfa30adf48e71364d379fcfa1e30747a4a9eca69918c2973b0994776d221c56de4da53e781989319eb9df2d5329a4cb3a5baf23b85f6d0ad39b)))

def case_3_0_3_5_2 : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (135, false), (136, false), (137, false), (138, true), (139, false), (140, true), (141, true), (142, false), (147, false), (148, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_5_2_closed :
    ClosedState 279 (0x20340500000000000000000000000000000000, 0x40000000000000000000000000000000584b8a00000000000000000000000000000000) :=
(br 172
(br 159
(pk 8 17 0x4d1767aa61acdbb1e855b6aecf8d0f19e94f7dea1716f0f01a6deaf616ff93fd4e20a515cc23122c8ab5bcae91045ccc7bbe5ec59df209f5716f750e20d4de886fe3e78a9eb37cac27f23ef92c0203bd401a9e7c38d603807a3412c603ef8f603d4f3dabae2fc2e2342370ad7cb9ed663331dbe5d5a0fe3402db091d71a35d671e1e169a8c7ba1f0175a537cf7a6e1c31aa8f4615b0eb7c69ef4dbd102eb3b95f200d4d851bb6f6ae6a802f9c72d684cf0f71b0de5d33b3857c757cb45c25c705d9463555e69b07bdef85926d859c076aedb15ee9563ff56fa9caa06af759c1feadf53e7b561708dcf6d8f64dba04d4b6abac3c0d40229a036549ad0592ab7fa88d5a873d100bd8592ef)
(br 123
(pk 9 17 0xbd158d54e7f009163df973fcf82b9645560b5388bf7a5362b544d178d7560b9f0b8780e0664e57b701cf719ad45c3e5380ee280e7956f13916172d007555adedf89a5ecaef0659eb79347981d6a5e17a2f57ea32a4ca7e10d39a8b01d8620ad40cd7a475ec2722d5f53d6bea6315a3c8edc22099b55fef448828f2457f81d844d80df62b05be5e8d3d6a2e46a7df643b0943695388d4329cd2f92779b119a8b67a9e2f242f327882b50fdfd70fb5a0385d6aae5a9eafbb73145c01e35f68753d6bbfae00f1a9b0f8df4d87fda0f247f22c63a15669ffa9f2471794e7f09d9def07c6a1ea039b3fc379191d05feaf7a48d5ae462ce3a63b7016aa825a2023525f1a2b382442959b2b3466b14d804f6d614e5afb2aa5f63df37c2d016157d105aa025ca25de88b3362e073dfa9c4e2f54e9b0b9351439de9fcf42c8fc8c6a5e2d0517a2f569416405c1895df3bc3ec3e0283eac2f73bde7f6f9bf6a02bbdbe021e65e14f73fb7d07d581c4ab55435e4f447e330bcef1657a336fb11aa3db5538e33bdf087a209977136337a36e039f7be685be03bbc069e12af567b5a5b926cd3bd6ab21425dc5969ec07d72ce21ccd3ec4f759de6df716bd5642b565e8bc1)
(br 143
(pk 8 17 0x1795d3d835999ca2ec3360afe9a665be68b15ad44e53a5317af4ca8769a5a45b0fa8adf27ba98c622c5e2767910bad42322ce525fbd3fbd6a695be0ff530f4d94e7d8dfc2576398d3d1a039bea77b09322c778325666a685c3d1f70f26ca753d8e9590de26d1abd0129c4379ab7a2476aaf83004bd10980cdaa62e2d0b80e538f92d43af4056ea7cde3af7b616e3a6513655fb08d5353f0a417950e43c698eb5d94eb5db7b0563977ce8f2da1176db3094f1a1e15d7915c665647cb46825f79b1a34ab5310a6d691eb41c117f0ba349b469598e994f68d0e5e58a78d0f14f2f4da348f585406ef)
(br 163
(pk 7 12 0x32f596aa99f4f71a818d457ed04acee52473dd8fd5be59c570f5e8153f1ab6fd73c62ba1f0cfd422acc659024ff531f82a6d29e8eb8f6678738d15bdef80ccfa98733ec8f0e7a417947fab12e9b7daa6f45ecae0c79ef28c6f458e8bc31c6bdda456e61fd653d362b231de145e9a91e78f60fc776d07)
(pk 9 18 0x7bc557cb4db1abc1cd80c898cbd16b1d437b5d92a4ea798df212e7b6deb376e09df2bc88bc53196aa863a5cf9b79a3f7c2e13faa0d69e458bd2e5dcc639be42a819a9b36630fc96f77a89b657a34fb718d793534b45ea7a6c114586bcda2f931dd5a8bd977f0446ef80c7a175b9f27f01c6a960875e496e52c742233179f54f100db7e0c0726d1a2fb61a3be7f16e8df6df9b3de9f828381e8d2580ecf0c1b1d50ce1572e3501f069776f994077c8f68b7d80d4f4b04f1a6511cf18c066519e71403e39eeb26dc685fd64819799ffa87a2cf2200feb2419dc69579b3617e26deb259b8a2fa7803f52abe5be1fbcc64ab2ee8bc135bbc628b5a467540d48cbba10ce6a6994047a262999fc4d913180b7d740e17af3564aeef498085e80a566d5398bd77bada9ab5751782097591e9380e7d07293be53e918080e5af6139f4c61eccc0fd6030f963e2808df013f81d79c141c010bc0e7305ee2caebac70081c3dc13f34fad3148a5ec6110101ea782276d817acef37bb198a2f03fd9cc01feda48d84df0b58b2ac5ec2179e3a9b1f580273db41f3f56d7)))))
(br 162
(br 163
(br 123
(pk 7 15 0x3d12037b8b87f1705fec5facedf37d6f01b3c9596449bd90d2d17e2f4f9beb80a1f01058143ed5b980ae0daa16074b7de2c95ea0af5cae5ade5f83eac82ce541ded3e1b9ec77f5508d405c4ef64b19638e46a5bd0e0fb98966a3b82cdbcf450ef74b8587b37e266f2240232bbe434f458cd5ae5f8c50177c2e6ac683112e61a82d84b4021bc49128dee79776304d89d245597a5)
(pk 9 19 0x3e56f52b9cc170554c2da9c087dec43c410bf7b17888336caa27ac6301b6626ebcb4e6d0b66875bc771e8bf7b31d654e59fc1f059ed42c7d65932c7b1ec2c33d8cd50fbec977b7a997853f534a0c6617bfb397ac160101807eae6d960d0c4977876c37dec1ff6638f7530595839487b980be7fd58787326a5bd10df58041d7858ded421ef09f48687bead12b3bd9f4868bfb63e0eb4989f1c16e64d008a1b1fac02fa030069d17f3650ade155b5c4ee565825bfa6ccdbe5089dee24df44f8e05cb7564b6fd0c270b7b0a16f33659ae2edcb4ebecdb6f936f792f96199ca75ce54ef596f31c7336e5acecb0f12ce2c59258cc57edf595cd58e596fa6934d9d3a3afec229882b9a85acc97be284960f1f8accb00cc62b2856b6cfec26f8fcc78fab7b882838d43996b485df59e4e92c9d7d996208e6f78aee5a762087f58540601992e25f4063f7287d9e5fc31f09f48310bf8e47f073cb7320c729009fc0a01375bc3c24e88882abb1cecc3fa47f363f8fc6af7edb1fe787e17d596ef))
(br 166
(br 159
(pk 6 11 0x1f2f6df1644bb3f3472d987310529961bb429d079455b6a18c9b84b7c1e8b7c5decfe481714bad091fb2c3e7a2ef)
(br 143
(pk 8 12 0x831b8048809fda416cd7d89c830a116dcbc15f96f52234ad1eb6e39c26e941f445943939646aac0bf8e801a57d63e8d5bd85f2ec868ac476c060ca032edca01bda40239613ddbb48fa008e40c69235573a3163dafb69e5a25d105de10bb72c244203f08e5ae57d22fb2d0702f9cb079981e5a2f5bc67be7282a0b70839a3d93b2f9beb8592d0be1a47cbf567ab15b35bb54d60b19b875c25dea5e6e9707)
(br 155
(pk 8 15 0xcc7a1e22891efd4058cc2e737b0fdb81bbdeab7cdf0a1f4a0fd172b2c8968c3aacf7a8061c571f3d4280dc14d1016139997ab6e116dc5f8ebbe3f5a1fbd110a75b30be37d55e9c58fcb44686df177b9205f872b75e80c023e7bd52266af4025beac66ef99a22e6b405f80d66dcb5eed5b37542872df0febe081b856ad2a1d24b7b085f6f82ceab98d505449cc676edf0f9ebfd51034d4d44b7c5def5f07)
(pk 9 16 0x1eabd7f0379be4b34df41c1b9978a70683bbc24e598e2fdbe09def542f245e2f5d4c75a1f6ae08cb6dbdc31d18b65b943e32d25aa1f3d17b8adb737a0f6e7db6627cbc03820adf62f8a5d3a66e765b0402838eb1780c44f186efb17e79b3013ecae01228cf2267f5e28cb017cf4471cbf228e63f45ad03fcab689158acfb7692fc10db7dad75fb986917d6eb4e89cb394ca5b9e69a66cb0b704f1743706c558b196cf7780a0e1756d710fae41c4d50c2e072df4a3e2b7319a57d6ef458413707bd10be37177fea8cdbfaec135d25077b037cd873285bb575d82ca0aa1b7e7cfb7a9ca35c56f45f60a2e778d2b74aff20e2bdf1fe7af507a173533b5459c6b743abc94f9a5f185df28dedf5beb9bbdad012b73d172fed9ef50c545bfc5ee6945637d588392497741c245e03e03c17afdb1d1b8ae0a059a5c7c14bd28aedc0707))))
(br 169
(pk 9 15 0x66654071992fb48878224f04cb77831c512d19510d8ce77a1bff650b1b480e97f0439997f6bd41f3c6ad1d038f2b41304cb1b9293ebce9b82171b92b568ea836e4ab0380b5c7d8dc348be7ff718ef87833625a0bf625a6febae6ac8b05a842858da59a73564631be8eb4826e100b7d5999daf1235650a1d2ad8caf0dfd59896b19a826b2f80e548ab0a0de9420f2c86aaf58f575921a50c5018709701d2abd0c6b73f86c1e5912bec1697aa3bc03b140428ef1987c219aba6d046adb98cb27d9156d53182eb8fe7dbbc0ec4cf498f4b3b167cef08603b48520fabc1c1c8912e12f530fec6593545d861a9ebbedef6f9427d2b3ec4a9f47f0f695a7b9ff0f58890be2b7f285968381f7accc3ff615018fbf516f22ac574bbfb2da44d1bbbc39456b79fda4df5bda4fe1e18d2996b60d6f5e9ffd75c039fd420de25ab194d7cf218f4d4cf86e54594b83c41)
(br 181
(pk 9 17 0x3ccb7db6c0fd66cf23166f8552c7a2df0752c9050dcaf9ebf69a16fd6f6a194265ad3accd073a93ae58cb2580c5e9cf8b58b728cb31b96f75ebbd076f8dc5ba59ece6307240495ae491a8040fe3ce1a0052c66482d29bbf5e142ce17c0fea5e9cd6f6b37b028e6b744af46fe172c6e0b1144a85ed29af1e83c8950c7ec0deb705b12b7d52de4ea85bf4357058e0f0a2444b6d42f5d505f05b6f5faef67c8509f8057a01f6dbe006866fc4adf0d7b0fc029d5e85ff50b26046b1fe897b7a9b9adca41b082d5cc4f77a83e8db967a26bd5ca5646e16140f285bb2d6ac3d16819dbe396affc8305ab98896ac8a09a986942b7886f67a1a9883a0df3483816ac9a0b0a94fb284716013bdbe6ef60b920f65672f2d597d82d24960f41c199d5beff496ab7e9bccaf61f2b7cd706c50afcd1ca7f0f0f442cafdc5b342f8dd157aa6286a69698ec5b8b0f6fd2af784071241837303c509646ef616041d537c508ddca1467021ca838f55f112f6037ab0b5797d25fa231d94e40718c596a80e3322585ee059ac75f07)
(pk 9 16 0x4b0feddbe44a5ddef825b97af76fb950707a3b3c5048fc2fc637b8ff14897ba0e957787edb6fc2b4eb04cb6da0e4a08abf7c16faf4565087ebd7b87d269973787c2b1fb6edcf7685943f32d7a5eedbbd070bab20dae1bea15bccb07a5394508cdbe285be44621f0c2b58b55ef5c729f69637c04334494227116fad7b0b25ee7f8fb62d58a132ce700b2fc952ed5b83572ce2fcb5ef54891221bdc8932d6f1fbdd69eecdd50a09b9ac25a449956eff0fb0b1033cd0a9502c5fb37575f0604335ef3c608f924fbd5694f98250ead6ab9887bbdeac6f82c6a96e5ade21a512c137dfec891fa5c1158507dc76105a859e0af44fb98d7bf60fa2416a1c141ccd317f96b1d6e612ce651090762b733050dfe1054a8e4319651272b1dfd7c1c1f96512b715c01e7294b2333975f076d829de4bbb083d124e9fc4eead873c958597b9ca33d7008e70b07b5c19b34f6c30e0feb15ed955672905309b65eb6603a75a54bcbb96eaded4283c41)))))
(br 156
(br 167
(pk 9 16 0x2c5b0d65c6861d996a55a9765cdbde2f5e88def98d5bbcc4672a857a15cc78d799420365dd2ce3579adc1ecf01978db7b13a2ebad2ebf658dbd2079b0a08af603113a96ea82fb08e4fa268880d2acc6d5659667cb2da55f4589a6aaf50701c1f6a641d8d62f3dfe5bace03bfd7a7a9cb5e95d8ccba9c087c73787d5f3aea93f7a5be7978d2075e83c94bd007464a6aa7d26b403a7fafd9fa432edda1639ec0716a0f74286add5e89a7b01c8916066c222f7f8fd671d42fa851ef5396f50be1a8978f631d59e2695c936795ca19d47cf8d9a0e456a83f843f5d22bfe04f51caff2eca147abb2cb3c102f01e4d770456db32c75fe90ebf9b7aa6754d96bd60dd4ab12f819c566597e7b5eef066a14785be1e51428c603871a0e7a87979c6031771e41cc2a10d50bac18f4078f20f674692835469d7543515942468d4fb1de9780a201f4857abfc945736307fc725ae71f8d091add1a50cfb44839283671bdcba1871b424b1e41d8c41c555ff94222b8317f33ab84d47942b79fd52cf07)
(pk 9 16 0x6bc2ce67742e5d3ca95632c5e057a46739492c2ebd2ce494126c65439425e45854cf071ce89319ec4e017755f3122e713af60649de234e8bdf5c0bd362ce835f496bfaadda707ff20e73a6d676bc03142f57f87c07ced78732c88cd9664587bba272336b51face630b936b3ebdfe0aa9eb8bd2f4d8a1359cabd4db984d8ff34c68939966c22f4bccd9b7c919ccb36e17b41231196447592f3d82fb366c5f074a2d4cd621f2f20e19959164b5b396bfcbd376e2f56a0b67b0a1dfe5e73778960c706f12e550bf67ba1675b91d50a126968e6b3942af7583f3af4e580e7379b9c0e37abe6e8148ab6de6e041f1eaf76a911657ac60b24d12e4b2976a87dc58b2bd119f32ece2d16ff97ba748f670d473239aa870f996164767222dff20195c97d4e76e50f389dba40825ce2f2fc2505f6853e7322b6de6cb3c1))
(br 164
(br 117
(pk 8 18 0x1aae2c4b778ffbe0bf4b255ea92fbecbc268bf25463eab34955d17bbd3edf9b08735d0960c685677b98fed07136ba7331c5108be6b3a5f2f0d568fbb7c759d6ae2688389a7780ea9be733ecce3004f7166cc518da4673cfe57ba7ba6cfed2b50c5b54bc2eacb505448e44464d75aea9be00b4d57c67547e7322df1c9175736ff318259dcaacd237993185fb3ad423f1c23896285f94455f60da4855730c5a851e57b398f7cc7192ced9ff82eaeec09060dfc73fdaa0dab10d7d9428384d1f7ab3fa0e8740b5c839b318897f1ae2ca1df6c67219a977db55fe4bb381942eafa9674dfda3dde7d8d559c97cfef7f36931850e4ef26eacbf07)
(br 167
(pk 8 16 0x115fe6fcbc2615c5c15c6ce625dcaa709bd82fb3c78cb7d95cfedf469c5815015d170a0e5f633eb009677b5b60117bcc1c808ce6d97104699b4382ac331746b5400de8a3fbd131a9cae220bf8357f4dc5667b8071d46b4ed89b330b3c6bcc9c67f728518e459b19ace8d5d29cc71059629c2f84ce63ce8694cb3bcd1a75ee143e31de719d74c65aca2db882a17b235e617dacc66b7bec331798a31ccb4bccea2f19f16871e85072c73f8874b4d3a98e031066c0d071cbbcc2e45ef0db1f67a9d747a2ff5d0bd9fd4220291017583df5539742f030acdb6de60670bca75df5434fe053ad4e4568e7b2dbe237964644105227f3e94e00af2f30030abcc72460679b434ff9e0085f46a1c731059600b3f6d0760eef)
(pk 8 16 0xe71a0e03adb77996486f1bdb576c2a1b4e8429b6920cc45e0165bac1c833bc8ee2e276788f266cf2f39c7eb806b75a27218c5d9e272100b2c3657738cf4405ce80d6f6fc7bbe20974e61733c9cc7aae00b2c0fc784c15579ba172b859890726053ffe05d5c01658bd26df83dae9962e6549ebc0a7cd715daeaf9b91eef1925e0e0ce33cad982b3c3920ea710411d318b888538e42f5d5a94e6710455e88dc172e85f5f241782febc831c89a3e3901ae9946dfb42a9c444c56416159e226db3e208cf05c51347e05a20b3f6d4fb304376c5efa9563ecf191fa9c2e0662eba0a8d56fde3bc82e538a711afaa6bbacc6620c78cf2e85c042c97790e4d8be37e2e7f89f5c26f443719a2a0167ade0b1e0894aecccd6b7a81a17668aeb9792f077ff5)))
(br 174
(br 117
(pk 7 16 0x754bb83c6a04d4bbbec83e3b36ecd84c5e7f3187daf4a10e3b38cfa1340219cd43f7a5ec60127ce600fdaf66c39af465019b3185d58027ec29b3a0c1cb4af6d4bc02d580a3900a543083f6e6015eeae6cc783840683d9a14297d1ebd04d5574bc917a574abcd4d8ee92fbeca15656fa98884bebda99351e0a5bb15cc03ab6bb9c0cd2eb72abe6e872918cc44ca14b7bab45bab9b81)
(br 112
(pk 9 19 0x271ecaf747b5a1f0b98cfe0d4f6b42b90ef65a654574bf9f758f5e07b07d2efb5ee7cd89c7b134d617087112aaf4673c679abddd6101739cd8e0494c4576872ae540ea5f7b0b84d8784c8f3c179a1156e78edfa1cfe6896a255311cfe78e58f03f9444bbed8c158939bda9c4d8544f9a53853e7855cc54c8d1f9a735a13454d3abd85c7e2247e2fded4e8f39b1c0ebbfdab037495a817fcd98e33f1c6cca22b5c42a5d6a1c8b5380ca73dca46f7ca26ac3e0a874be230d1cf05f9e3d2068fa2ac8c97a2f20ec5e541830b4386ac74391ade7af622906b788387129a976af1472d25e4d53b1813b12f039743d73eb3c7a46f6b472ff9b5ae682512fc1f052f539558c8b4d8143d0da9d271c66a48be6ca75ad58080d4474ca78b25c14f9efb0be38bc8b7fa5814d6170d8977fb5dca50c4857af71c5e630baab563d853a5453bec2e3bfc0f7d832a2934fa3d3ae7eae6dcf07)
(pk 7 15 0x27d747917f22f258ce0e81017eb907882fe812229c5e39cf8ac6e03466745cf52e4587fa54eff7b09a6c39ae8dd5cf2b7e22ef02d945ef53985cc04b4a9c1620bd85aa71ec4e5087c636926ded4ebd732c587a4be5a751ad21cbcab1d4eb48dbd93af6e5bcaf94a22b3ed3a006879cb36a9c41eb00a0fab)))
(br 167
(br 121
(pk 8 20 0x6a1b35bb1c0cea022f1fa307b05ac8d4459e03f3019c2aae5dc2426b701f2e03f67d91a2083e14d0862087d1bdd9e7fd233d62b06b9e2b0ade883292b7a21e0bb50620b559e0284c3ea0eae91d456d2c743832cccc09825e8a831066705007fcaeb43e2c3e02f7b6366fb3537eba0791e900bd93a0cfaff4804e5a743c3cbcb394ae9d2205663d235bbccbc61d44cc718b0134a74b4fe3d191ff5f81e78fae5131dc5d9fd41482eb12edb0a8d48c1e11b948be11bd80f2eb3f93ae5912743f48570305bcd5ed5ca5c2e7f222605d8e99c1377bd812f963a1d5c62c0620833b7315c59a83c0343be41eef0b42b37ceabafc19ce9d59e77a417d8546a0f6d96e1317fcc9d0f6b77f3948184c42db11056f7b63aef2f4829ad522db089ec1562b07b1dde57010acb)
(pk 9 17 0xbfedb329f3c5a01b8b7db96ff2d00910b94f1041ed97c4c176234b9378b9e31e65f9e2694e678085079934be7df632011aaea3f04cfe355a26ae8fe22ee89a2f026f53fc995c5fabe6cf0ebd645d522c7af626b3c63ea98e155bd2b98ea3db76b597a429a33498bf010a07dec7bfb19e7edcc65ea1a969a47e8d6f3e3d48c3e6ac7048e5a74f7aac88e44d2be32bd04b1c73fe02628042f1e88b9c7c140d584a68fc4c8a0bf3d1348cbb57659660f5aa3312ecb5d49b3cd11cc7b899ed741a97e0f235bceb3c8917cc20df6fcec53a9ec660a0f026f3133898cc89ab1cbf0480c0e09e67a91b831e8500baaaf917ccbdfe010f7fb3668ffd9e0a0522bfcbcb306edfabbedea0a1f0c70f0fadc38f4bedcc642bff80817619d33ff87c695e8f9796916398829707))
(br 177
(pk 7 14 0x2de09968e4880f65a7c41e4b5edea6e3676f2d07bed04f834c5968260d7969d1f39238239b5c5993c9943e2edb3194fb2cc3f826cce694e4b205aae029f6b878bd12cd0b59af6d71785c2d2555c1d57c359c9660294dc608dd5dbf77e0e0041644669665a2f0f477e2f098b8e7074fc41)
(br 187
(pk 8 16 0x67b6e499606e0fa5dab2456db21a132cdd6d71316cb6b9e8bac2710435fbf0511cf3cc0bd7f5e2fd951143c84ade20eba7c049efcd6ecf0be0e05f5e60e0217ccb4f8febaeb0599b85c06dc7e0afce9660a350f3af966cb030446a0265fd8f6d7a7f5c4e4fa8f61166e391a997af610dc2e392bb5f025b83db28985f222fdaf050018aec473c72deb955bbd9b9660e59be10581005d97e1725cddeccb23882cfd244119512eaf9bbd8f5eacf32f5fae6b8296e68404642e3f2c84c0bcf525aa150ae0f92cd1792e02d77a8f2886f655ca624920eb1405afae0e914956a8041459e99d249dec3283ba6209be0e946840dc595c44c759a2fdde0c915bc0b0865390f75f33190500233f6f577e0e2dc04643905f4edd0bf497cadc730244b3c1)
(br 182
(pk 8 16 0x3d167855d81a74dc1f24d665819cc5ecdaa678876d7a0736f0f8022617d9605adc5f82906e7139bc92cdd6d7005aa1701e89abd80ed8025709b2d07376d3af104034825bb6e823e88b1c2dc67b1cb09b7af1314e6e0503d6a68b8e444d78ac41d709d255f99ee20998dca7c1c32d50bf0bebc6ec1c7e366035edb8fdaa09ae85f2215f8765059ca7b110a83cdcb393ea62ae85c6780b0997af0cbd9b4b54590480135223da7c83c802894f849b9660271049c6e0a170ddea3d67997afd72dc2e00424aa275bbd105c4da413bd9245e026f83a503eca2fdaa5d098f447edc7a888bcf6261b07bbc1c80e0e6bb654bd228e467d5a42ecfa9566519c613308becb164012eb9d38c722c86c26196868be44b3c1)
(pk 8 18 0x656f9517f9ef51758404cbd78ba1facdb888ac88dbfc6023f46f4484c5bbd8473c9daf610d5c2035be91387bb76101372cc5388ca7cf05308fd1bc8309b547cbd11e85f1732f5e0ddec062fd6e3967e9d704655056a83a02599cc63a55656dc2a59002d77a8b2f442617c5c00323cd2cf4bd8971c85cd51c8b3882539244966db8e4b36a94e026f8385d0f80850649a571e915f23979b160483102645d9293408f43e2fc04832cc1245f80ade59906d7b72c833758a268bbcb3d1136dc5f8927445f83e2fe7405e6132cc399962fcc88f36e391cb65d562fc04958122c883558bfd56681ef566dd010aefc1))))))))))

def case_3_0_3_5_3 : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, false), (147, false), (148, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_5_3_closed :
    ClosedState 279 (0x20260500000000000000000000000000000000, 0x4000000000000000000000000000000058598a00000000000000000000000000000000) :=
(br 103
(br 159
(pk 9 19 0x14ef4596924a7e37629e7f5bd062732c9354a766a0e0725732347316fb44f24a08aad291925b6c52341f88c753b62deaba715d925753ccb003f1c7398c5735d32ad4ff125af448c7d998715395d96734ae25513c43311fa9e5a2cf1c3f2d5a89e7f8992462e858fc27a9e7f892341d2ece9b07f53a4929f9ee1afdfd1ae505dd23129ec01e3cae2b3ddd2323cb5b64348d9a4a5f92409072dd0992872305bda3c3faec795db6924607cacd9b87331fe9072b9067f0eae2c664b9d7595c4908f8119a54e887174bc98ce495c543fb34c6ea47c0ad77795ba020ef68fca9a95eea9c0e5a2527894561d621234a41c56c61e8f0837331c3cb5540a7e2c67958f231aee541c0f3603163ba20972e2867754f63258d088588c54aeb29c66570913b987292f15754f03f1df3f4ca41c7f631f8b50ffaba10e335239d6fb3efe81cb417eae4adf3f87bb9ad37de632049140715f55fcd7423d92dd68ceb3d9bbb1694daa16b3e378f6464a477e4678f7151e483914413bffbc40f63d275466453e907103aa5a18f3c730ffcbeac7881055ad9241cd7424737ab)
(br 151
(pk 9 17 0x2ec9178c9242680e3c948bfc7b03eb48f58f9e3c64be6a5159a63cdc07c987c608fc6f261f57da2ff159ec0e347bdcd4fe15a3c83d0c72ce5bec1e4744382374672d3e7a26288dc66f572fec07a674d5e55fc14926dbb1833113974222dbbfdcf562045c833184dcbb4902d0b1d430fc935641e08dfb9b35fa26dbf25db307e9142c132c4cd582d5dd4336ada4839fed21fbfda4cbd5e0888dca113fab1163fe991abc52dc8965e09ab29c3e83b7ecd0fd6e0fd963749632dda17a9949fb7db94ecaa257a57b4a58a71799cab1979af45fe9e609d4a120e15c42cb05f4a9d9a3182f474cd50e82ff2f11e4a7b379b2796e1997912c2eea233a258cd199e5048d2d79114a5e5705c2ce9622176ccaf3aea1ff8ea0a7f04a13d17e8885ccd3c13748fc0b748187c4d319f17b446aff0b85e1fcab1eda19d5fbd7ecb0846a41c2dc1573a889a497c7e8f1fa8f812556e2e644db942e958f5643)
(br 155
(br 166
(pk 9 18 0x7c8dc5646c69d05c6f4f003ce96dba86890798c7a2373542bcbedda531e81f3a222eea5537c171c1b94dc0763ba277b0b4f64520c2e0d56eb8c0ed5333a3f09d794cdab11bbeb24d60cab19344402ec5b944401ba68e7e522d706bc906ba1b8a6915bf956b03df60b94e8720c7e13794b73978e92d991bec266a16fbe55728dfb77d9544e323f2337cd0b4a735fb6caa5b91458684209afdcbbe0a68b82e4d222dd5b9e7a5396f72ec486e00ccce5f37b738b7b84266e64b8f76ff560b77d9ea0f16f500ccedc6366bcc866a0c7744322e559e11066227a2ecd01926d51e89cc4406cdddb3f8b32078f064b5cca5cd772d8caa5a8fba457984cb783c2b81c1ee53d85b9ecd0d59a69a32cd6791dbb95296ecf19c7efb5419d522b7d6f25007df7c68c354973d91506f72eeabc9cb314b75dbcce6837ddb703975da0de583ba73dda9e1ca5280dea33366f33db944f43abc1)
(pk 9 17 0x1aaeb3a5ea50b5aa896cd71ade96dc926ce3cdf3edb36ab7cc91283784d4b9be2324161aae5d99aaf286c838f1cad520daffaeb3a305aa65fed7573e81cdb28462d5117e942336f8a5ccb19287147a9438bf6e2c33d73ddeaf2928755d6746299255aadf03575d5d5ab9f69e3f7e4f31f99128d7e65e6c6479e895c959612e4a3f7d9a731b6f62dee57a2cf050b990c2627a2489112cb6a9cde8abbab7c360edef5073cf7aa8e9ac97e99a7822db5bcc9eae598beeea2589625b3d5cc66b120cfadb895672fb30de54b76f86d670f4176f67af22827a16b133b566bc8957cba9759d9eb7e2dcccc78e61cbcb86b1ac3410ce735b84739c6adecb7d32d735caa3246bd596aef448ccf35e7419519e5d4f59dcb3bbe197b4f76f32ff40e2e1962e4b0ff05b65089e1ce9ec7176a906135bc364503969e889c730e6dfd5b1c9633c10585ca1577505c75df1b92d19be954e1f4bcc4fb8d58dffcd5af2876302c3180f76b3c48ddab331a1e8b066f02ad0e6436d969337b5ffc0dc484c7f6bea12b1e6b4938b0d9ad9a2a6ccc95ce892c303464ae362a84d32b5c51096e2c662a2f1a8eb943579471e0efdd))
(br 93
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 167
(br 164
(pk 9 17 0x1951ad250ccad2ae50de6d2a737e1ca7a7313715744e1154ecf37eb5318cf5d947766ba105ee2d572994baeb2d5ca3753d0c19c61af11e999d662bfde417696289713b557419f5aecdb7dd6de3c1bf367375064c6abb755e5ff144eba178f4d25367974ffbb127eacf1353cd742297c572ce375aaa787fc55dbc9be0975ae2af2275d3336d1ecf7dbd56a6a23b7d0d75b792462df7c8eb3e9acf18ccaea33fade6ce6a784c1eebb5b92fbec3349b4dd39ad5d7147dba9fd9e5e39b8aeea9e6b55d09bda2862f22b19edf35a9a8376e55836323b7de631bcd6ad7e8d4f8252e52e1991a35d4534baa753dedeacf2e822dbbdafe66cf019ca89b76f37f3572d96253e5f2baeb8b1388d0a98c06fb357ae84db7dbd6de481f01f2d4f366eae2c736ed4f09abb3ca7c141ccf6a8f1a4cb16fb4beff3ac66de1cd6b8a538cb4429d27d62f3fede2f87145c52e90767ba879d2e8abaa7dffd)
(br 156
(pk 8 12 0xf35a8c918d45ab53cc955ac6f2e2dffa9241c474a8d23996d55a3ff6986f1618b25d0c96b7b3f049518b7adfd33f20a1996352eb58a3e568ad79d5bd18b6e5b918ac75e7fe9286b1fed0d4355aa1af23150757d56fd1f6e0ab716eb0653a7b50fea3467a84963c6f5a1b2c5c168b95cf6c11edf2bcf1353542e60a0e427a2095bb42753547864564d63056f451e1d7051e5ba5ff3f3606beb6ed2236d5fed2a5d186a98da56efc5a4fe2d8b0fa52f)
(br 162
(pk 7 17 0x275d44eea9b6cb5ebf91bcfe50b19a6a8e8f4465a4a8e982f6a089b7c1e6ba105c4db042e65b9748bc9d017e2dbf572f74209d57fb3ccb72a4dec64ca02eeaaecf32cca53ecc4e863f3054bbda3fa0e0973d4e6d59bc1189142bea9166cd51792ea093cbe0f7ae2b7ebd170ff8337a6db8d080dec5e1746f5b86973142a0bddbeea932f5bef753bdf5b4d19fd)
(pk 9 15 0xcb2ef9ad439fe907233d1478a191f584782db47fb637976904c56f31073051f1a41be83ed5dbd0f7a1233da41cf452afcc254665e97f08cc6947346907a5cfebbbe08ccce60cbd35173f15aa234cb23eb1aa7c6d9a98a7ccb25f4a32ce64f9cedc8dfd6ae938c85b9948c66f4704197cf6f33289a37a304914267bd761fc1158327fe23f04bbf8c9d6de3da213af77f25198f7f919b32b093a6dc92c11d5b76eae2353bd82bbdf06c15b8ae26175a6abe08ad1e8f2af990eaaffe6baa0ca7f0fbd109a3f046e2b03c07bd167a306ef572c90fbc1c550dc594e83bd9267d252bb3c72d9e93c1159cb46f7bc798a83e9a129074629a94c67d7e678dd1e41d4e4d1ed9e7f11bdf60fcf4a2b5bb42752510efb975ea4fbb96bd0db7e1591d19bd18f231e8bec1e210eabc9fd60c4a8f7abec8f5ddb84c87498f45f77a1eccc47717558268f4a22f5e8b3d1e251c67f7b91eef43826ac62e9fd8dbe457c86ac795a2f5d18cd4ffa11f82ed5229f6716eb49aeb96df878c6f352ecf0b914437492ee5dd431e2b4aeadb7739b))))
(pk 9 16 0x14f336a8dde2cfbfa35caf516abd6ff8b491a51c5b2d073763f906e23f255ee96fc4ee0d3c31bcc0e4563af56a2e81d6aa79754fc70bcb56a8f041edd6e83ebbc526bd13d4f41ccece9b14f7301c2a9d3d9ea7f31b49d74f659367d4e89dc57580cfa2f2168d0ddd03c78cf2cb3da0e0551c7e7f2281d0739b7eeb13c952c658d51e41c655e88974cd8d21365bf5bf20f4f79813c720c8c41dedf30afe2c79077e9962f63075d579e497a40ee51718c09a974a74639b5d0e5636a8f7bae8a6f2281e3c8d4f1bb7b0fee553c86b2c8db64af44dc3da3f88aceaa792d1a25609fde646fd3f5ed1b126854f3fae9d67bcaec5d75f153e511d69483974367b23d231c83c52de336c604988360db379f1645fd4692fac1cb4bedb5d369575cc7f5a88c30797f22c78eaebfd1be287985d1483a3ce8d2e0b98de6eb430354b23ed846734bc1438ddfa8fba07df)))))))
(br 151
(br 121
(pk 8 18 0xfbca9fdb6023a1012d61bacf3f83ca4e884c04eaf6cf74ccc5d6fdec659f59db60db89d753183d00dbbf86abde9098c833135b846647c059fb607f9cea268017b195d32b3fef075636c8a74db01376c059a93b719a1a0b1f2dc269bcf16fb6509ec450e6d9987b137d41eede2596508ae741e8a77d44b8acc6c1285a59a3edb1345feab0188b04a169a01b8b924194ef76f1123f258acfacb2841615a9f76ff4f142159c71a82da5fede096f6cb285f49e19bd4a149bf58232df59e7b33dab4da4d0e1f7e954a16a9ec65bd52650bace99e94cca6366a1c3ed51ab9cf6d796f366a8cccf3db5597ab4643)
(br 113
(br 156
(pk 7 16 0x46d558882e669f6bdce0baa89bc2816385daf73b0b6daba798d360f32d1ad7b9cd4d598d02175baf4e6284cb07b6def4f6bd36e51675bf3aa8b3865b398e670fadf9c66344cf6323597ab1cb3573aa16d9e898e9e9bf6ab89bd986344cd89e509ccd6172584f65ab81718da6861fe71b3739b4f8cbd5e7a5)
(br 158
(pk 7 11 0xff7385fec6b38d6586b38d72c6e593f4e8055ccec517d201e03a4d33669e7a187d8a811c91247078e533a7635f6ca18d7b1a2745999c726ee50157551ca167650173e841fb2c6a9b319a415d9655ace72328f80e3bf82588b29f66a028139c34ceb96e51a80a6c6eae0fd8da40d4fe72812239637636917014fe7a5)
(br 162
(pk 8 14 0xcf357bc9626fd8fdf2098f9b709bd1db0c7459f77b1117ba4593d172adcdcb7b2c3988abc295672f944845abd235286356d98df540273c226a108a535bc5902c180db97e94c597b284694b1646637319abd21731add5fa860ef164f8dc25778a5559ca878797c23bab7a2e58b205de8f164b04bdca13503d9ba7e6dee4baf43085daf7b371ab0bbd8973ef44e7c599650b955dd4d081cedb2d0e3b89813db1a85c060cc2fb63f6598de884d0b8e4f44063564d1ce907daa62cddbce861c51c98a666e448fd9650eec09ed9966ac9625c66b7a6dee2cce98512d23a8049612333702bb69d1f8e537318dbb731b48b23f06613639c87f8b65bd1577f)
(pk 8 14 0x23d8ee8b455651a84c041aa247ad64f63e5a023f20dc597ee70050272d1e5a5d2d0aaf6cf27a22680b953e0d17bd24579804b70e5400e115d47472957d0200b5f9eaae54a9b8f8cff85746cdf6663980fc53d84d7dd7c83bb02956e76318aa1e12d39e902295873c110950c4d2ace74fe4459137557a571f3a8ea2df4bd7cb43192ed9865fb8d5f2dc77ce86e831444633b96ea5fae80f9d2550c5fbdbecaef9257504be85435e43f769767b0c080db863fb1ab6c7afd87281bd8049a26e00edbdaba86ea610f7aa956dbc57a88ac531ade671b602cf47994ae3efe1b37078ab38d8dff7418ee3fb0e5b1c08fbd41ccfed99ab19953ec22d01cf4bab))))
(pk 9 17 0x15cb7b2c3e2fd5c061b7bdee0f67bf4fd3a10e3e83134f6753de72af4fecf0ffd55c097fb5bc279dbb1f693a82efedeb741355c26fd87e066cf539daab51f34d197ce75a199f024308ce0be2edca426a7cf6bc62ece98e83f667abe4510c027d87d9f02966ccb2cdb89e196cf3f7db498e9f4ce33dfcea3ec9acf7a9d48357b70ae1b4383d9efd57816eafa69558b33e873d887917e9bd5d96f44fe9e1cf3c65918f55767dbf39ec57679d4bdc22fa790d2c3a89aba13fb3f808ebd1939f0e526a7fd43092e7d4edb80926d64263df1616e46c6f44953af50991dfb571fcd52289f257ab1805e66ad3a10053ef5346dc8c7cf50014fe85c5be468c0934c9ece6343f6468ff6835452d611918f145e973c16e0968675a5f26326e793efb7507c4d43b3deafe072133db42b732c9ad11a2d09154e16e63d35c58fb9b284b2d1360d475bb327f349fc2607997bb06ca132dc58b27a996e5a3aeaaf4f30926e714752bbd2ae2f1a6b08c33ee59a8d51e332c2acc29b5b92f40d5730b9f3cc99e01ba87cb3dec0c590fa30bd72a9ea1259aa0ab6cc2fbe596afed3fc759f15d969487ab)))
(br 155
(br 117
(pk 8 15 0x142658344f32335d5bd66c2305a752dbb962cbccaa89fb5bdea26d125780742ff2244d0abf50beff496eecedf03dd5713d4f01fc503886015e43357250578d23dfba5a2794f3a83e7b025e774cc331377c07f5404893d89b759e5b539bd705d2dc5229ab180fa56b91b19ed3bbe11203c6d6f44e2dd6363d4c6acc226449f8e6df4482dd55e9e4d93c63b7d5c8d6a08fd5e2b1d8d6b740ea7)
(br 109
(pk 8 16 0x65a355674a707320dadbe53cda5129ccf44a98581c64a89b74348cdf1105ace008550d2303dd1eae624ef8981600bccd157dd3b79b13c3b9fae60704f4681d412844316ea9b7c979b552dd956107331851b76144978e4beccab9609448adf2f501b71f8010a9cb439cb530f7ab1bd10c728b5596f1c6b38b3e1afd3f0555f59c970394375ec01c021708bf44434396fe91ce94e8f029d8f7c9e03c8f3444e736014b9e3d89746996df5d29e0167996ba32edd1bcbe0cbc25967976a7378d57b32cf693d0eba05541e42af6a79bb3e6dca4d8cf9b0109ecb4a0639bbbea934e8377b805ca2b6fdaf7cb08acd8fc4308b7ed794f4f05ba25c5b1dd9b7fb0a9e21d4decb794f26f3f17e5ad667bf565bd157)
(pk 8 18 0x1aebce46be9e6bc0eff4b4180466d5b7c59d1efd16e6419891aabd3f5494b488399670b5e31a9714d20d12356e7f6db6a8dd69338cc6a8fa1a272d0d5abb187a9e31f3d89cb754833508763cf009aaf6e523367e87b1aceb8bcf0df72aa99f36755bbfc430f452f85fdbc8975a786e4a18c2673011f80eb76165a6d4f0139bccaf01caa631f89e4501f36039423f12c7739b0adf4ff6bdea8cb10c0ea866a53c074d9976fab575a8b90e891a9e895461370df0d7a8db74e976edcb3d1b7a75ec1cac26edb7b0fbed5c9b0188b7dea6ecd47e57cb78dc718fcdb25dec4b0a86a9bcd67bb8c4b32c039bc2a019a92e3f5703dd)))
(br 159
(br 99
(pk 8 16 0x30c7bf48f7e5088ddf54c3981f7e13c2fd365099639734a7b18c25cf69d25b99961cd0fbea9997c4730998d0e07fd538e31a011aa4c57e93091c87b01cdc12e34c70e5bc4723591afb4b0e77d36e6839211598bb72f5a49198aa789d509fd1a332b92b99ca6c752aceb6ff51a0f4792968c6a5cb47e92e2b980e013ff100f26b880528946603c79ee6c038f6039d7f4ae7f004392ca553ef8a1804e0c4b4375e1e2137c792e4a467b9ba9eb801dfdb6fd7309a57717e9fdb696134d8550f001e30ecf253a3491cdc4b426a7fe9c4e29b03b376f7c92756fb6dfa5e584478a5bc473612d62cdead07)
(pk 9 17 0x12919427a2a7929929e8c3a9d56636f1c6a6f86adfb7b76074da1e4b7e32d4f23669cc7a24a732320d742ebe50dc7333938b2319ef813fa64aa7234d9b8355548d940405c7914948ca1538cea7ae0080117eb3af239db32bed24a1e2d266acf6654938f4cb21cd7453f110cabb665234b41c14e6e9d1dc9e56f32b94370dfad3a2b3084dc59d512a780e7abdd84156dbdd539b377b07e73711dcca1fd50c73f12e077c88786b2f5c658ddef7a8df6af763d2584f7cb564b65f589a946a342c200ee75bd84e52c12df41912b42cf85794ab17e934b308a68bf63a4c52fab12f956a612df5a6f996a9b54b75f89aaa19067301c5341d4dc5917e837b0fbadab9b0046a3375bd172dbec63f17631c05c58fcc62cb08a5c05a6b0907be354c6f95e6971973b0d4f88e4e60dcf638dbec513a839c7738c8dcfc29a32df6ca3525c0f7649743f85f0387f03b0886e63f85fbacb2d1cce7e2235d2d3f456f50ce538a36116fc349e5f726ce329d5432fd96960e561d78d230f7ae092b25ef86581c7edf11a7f65f14dead0757))
(br 196
(pk 0 0 0x0)
(br 163
(br 95
(pk 9 17 0x11a8da5ce23ac7fd1231992d5357e020ac585928494ca9ffd15599191ef469711e6c5953250b285ab2325e28ba46e7038f53e37c96ca961c4d89e99d3e947aab32855c509183fb1d3c075d23390ba7246869984f7589b2b759ede89424a6e438a1dbe3d125d6fa6c7f8f252842c8d4fa9eb8d4359f5b97f143992e8da5c5db3b7c3a007393f92b9b0d5bc1dd70399669e278bce50e3ae34a15648f46b3c5fc592c977c038075bccb3dc806b5ea6167988a397d08f94e7c54e1d6ff52b8d53eabb2dfc1cfdbd4f525ad40edfba377364b18c43a5fdf25dea7c529a8d5b7c5969630f45d6fad767f106c8332deacf17b5cf5106fa1b0e81d1e08d3b6f5284508db33165c4c19b25a3f681642c6a9b2240203be80747b619eb872d22fd674491b56a17f0d591d69038cdbee27c65bdea6afe30381737b631c0e2b4deb9437507)
(pk 9 17 0x13d3603b7e7b0a1231ca549b7e573f9ef7c713a85d7939a9ec40712c39ecb231a98cc383e21b62468c2591b9967d4a69bdf86f5626c3d0e89639420b3ca30c38e532eac16059883f889f3e65a53d8c6c76fc32cf997fa29045eb0b7ed77b1ec659cc59dfeadd4c20db19d4d4389c634abd5824df8257a2762e19f739a57ae665e8473195db8b9f439cc9c7be3d9894f2d15cfde997c4d5a1c18c5f1cda77f568a07fdeb00e04f01fde8f214a377d53a18eb233f9cd2c71d09433e389a0121e867fdf31487a1d4dec7234a5b5c251a5cffc44fdf314c75362377fa2900d08e7ca13086faeacd593e837fac33efb198eb8df6bd4afcfa7f178fdd0bda7f6175bde9b17a5871cd5f3173a1cf500e3ca17f50c949babc10f3d581dbed757c5e5a6206bbb6592c36c17f03987ead96d7576d80cbdfade3ab57db67b0daf24b1bef36deac0e8d07))
(pk 8 17 0x10f26348d65a7c5ba791a13523c56dd4c32c949c431eecb1a2532cf2a364912559cc6fbdf3ee732ff77fc46fe7cca8f4ab11004e6194d47350c0295846e9f57920d53f8b8336006671ed1a65a7488b42c936a784c075799f144f2a780e3d6d86c32ce67bce503fe9156331cc0746b8b39c0729aebf8fdf88f0384301df2fb65a34f647ac5c4aa780e752f00753cb4cacb38b01614a2e2cb4360f15cd80732d822b7f17bf4f57e89dbe0ba6c5e7da35fadf25ce2cbf03bace80f3fb2dee08e83def873984d4680ff601d9725bf576d865938c5c7abf45c0e276f9aac3edf8868f2e70feb5b62b17b2d8229719d56397455ef3fef11a4757381f6cc7368d07)))))))

def case_3_0_3_6_0 : List (Nat × Bool) := [(128, true), (129, true), (130, false), (131, false), (135, false), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (147, false), (148, true), (149, false), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_6_0_closed :
    ClosedState 279 (0x10190300000000000000000000000000000000, 0x4000000000000000000000000000000068668c00000000000000000000000000000000) :=
(br 102
(br 114
(br 146
(pk 8 13 0x8dc77d05198a8f70c07c868ac6b1d5ae70662a1130828cc5417f1d5a4e4485caa7cef9162fd84e739d87af0bdceb3c087b0e8ace5d78cba5572eb3d65ce8bff19b3e0a1f0ef08bc68b01f892f13c08553a095832f1cb671a1f4adee7953fb6f3d7aceb74887f685f448690eefc3e1296369066149487fda2a6937065c75bcf8287dce4595939fe7b445e60b58c66272b891b86e794c0d451d303c418c6fff6fa2476d51be3295f1d0eae87f9c2d08bd56275e455676dea8edce149d26f1796bce7c146fcd63ec4df4debbce73b4a2f5f4f)
(pk 9 17 0x894a4560fc6bcc956b88b494690587cd252ff0f64af78ec5341f9bd9ab4cac77fe11ee0a05158fad7ff39389f4a47561c339c56bbfe4961a7cfa6227e2a71c4b5ef3e4389f8d5af77f90f878e0cbc47d86a988d5ad750c1f39519c6786f7157f8afaa601b8c4b96bff1d6216b8375bcc7b879ae71159dbb9cc747a8d057ad6f9f4baf3fc5e325a27115d83e92b561e3a10d71627a19daccb4dc96240cc1cb4170bf272294faa3b0a20dbf2285cdfa74ed6bc588bb06583a9bfc2d14bfd86f73285ebae25382d2f63945a45bab1217e8a206f914ed52d1d850f7c723df968d2df2dd5438ef8b37cd62de2fdfcde3e1ac7f0dffaf624deeb17e1750db8cb416c6fafe97b8198674de021f7b56bf8674dec6f769d78a196e10b8150ef10a8b3de22ff029d8305a1b8d8b1ef1bd7a5b74220a4e0f52b7ce54eb6c075f46e448b017f5e38d1bc073e936f237bdc7bc6f656123159c70a3fcf4f))
(br 123
(br 146
(pk 7 13 0xc70ba7b48ad0e6505094d691716ac81d1dfc742c6f1c4f9f023a71c36155ad9ae89e5bc2dc73def88d3c2f09381b9f31d781b2a8887b2771c26653d6ecd3fcf89d03715de971ff04de2fb874a0b1c146c6a9be9e8bd702a160315936651b5b8d353ba4af00bacc7057a6e91867afd3c6c18ba43b8e9575d16dfc9)
(pk 9 18 0x27cff8eff5d13b0f98c245ffa7cffae0339601ace38b037face8b6be97c80b0fb9603e7242d6bc2ccad20886f1573e02df7faebf85a035a71d414d8df822869aa6f5d2d0e9f6df888fa82c41412ee9e4d4ae904965046e15703454f7eba37cd41eb794e2237271c600a6da4837fae94ebcbf80d82ef8b488dca72720c221ba9c485e101dd789cfe13e1051411b4de57c2a050dda57a62e5cdfba6f0ea2f5c159c55d692d03abc994df6932fb817e1bca9ac5283be2253c49385e1016d7ab254d01816d7b8b178fff48bfdce5b1417d64065bee2f19682d7f0ce0d6956782816b382ad030be2f7581d179682af18d3af0505d666f45a53e42f9f65e80f2fb4de024582f57962c3ae2069f5a538c53b0187c3122c5e1d0fbe50a80f88f34485c8b178778bd2396f96846ec40f86cbc6e1953e16b98677585537a2e6e4d3c2585cedae030448a0a02b3bf89cd78ed6f438bc06934f0c6f9116bb4f076028a16097c9c0625e691616143cd677ce1df4a47c858c65559cc517af4a4f))
(br 113
(br 146
(pk 8 14 0x50d8e0af158d0db97df31d375f7f0144b0c0363a6cc8319f302ef30b19eb7f807f0ebe6537ed2c756bed5969a1cde06df10f8e5a63365e02d5e321f7ff3d3c355766ffc7b58a6ffd670531848563919032f1ad1acd8ff82d7da1046d8a2cf0996ae828bf8e913c4381828f41e2ece85f06f498c0d36aca1c1405177f8cf5d7f0ce31d652d0595e870550dd737d3d1616832b4bd674db9c4a968bd0ee7e3a44f81)
(pk 9 17 0x2d63a1f48a739ce5ff08745e9e5a06ce7f388c76ccca2c5e5d8103169794382d86eb05bf1b9f1d8405029f03f9cd87fb387f0f98f3f981603335be143a272eb79b7d8c63bed0f92f80ae71b4824a1ff303563a9e4075798f6dfdc405864f055f61b10d2b2cf63a27a2c5ad3863d0315e4585129ad628bc7d004774b817fcc8b5d02abf1eb2009e30070b690509701d17d609775a2c5dff565c5b768745b0d843f8e8182f98e61ba36d79b116e587c2d7f0cee738b4c5852e0c3e63d644a9f0d61f583c7478d5e0582ac5b1d2d1e30b4d4a185a6fac05feba4d98bfcbc0b0370ed5e70f88b59a9ef8b4c72d0aba9b03162f5f07d6f2d0ca6dbb0ff5fc60661bd692b4bffcdbf1773d0e1f69c755903022f5368604b161f32effbae6cbcdf87d718524533c2d5f564c2c74038dc0c5d7f63aac85f9d4c57d9fc581536e2d2037fefc9b7f8048a0b679686b8753f9e65c76e81d565b7d68b9bc6cdce1b2ab4eb7c43e2d1d106624573dd07fd9955a75be3174b9c16e0e8e816176191466ee3a52eabb3c6366d2fee7ff0c864249b50ebe4183bd9b55c5e113fad4f4f))
(br 111
(br 166
(pk 8 16 0x58d9bb9c62f8c3fbe3f84f8dbe9944d7bcdcf8f7c03b88c7e313cfe1a42def328d95cdc97110be04fffcec340a7c350d58ec29e501adfdf158dd3e62c761618d873c0b0ef23209fb055b19fcc9d505d6355e80e3e82c45d6c32b8c22766f57df1f16351b055ae3e68c0a9685a0a1665c27d3179c9c3093b4ad73c089e7f8340b425bfaf7985dff8e3214e1fd7bfd889c08b7e4e950142a0a1ad8372bbe224e16b529cc5c3c2012c7e2d0deb3a82351b057d87c19048bf4fa1e7489670b98a9c8cfbfcf4f)
(br 146
(pk 8 15 0x39c1755c48301618567085816ff25bf45bb0b5a870507cff418c63dbed5eff5bbee2ba4f81665e2cf3696ccc6d0dd088fbfe6fe7a782d43888ad6ad7c713e7c1aa57efb6d689e135aadbf5d16aeb7fbe4b11a785e10d26e9d2bfcc2a90675ca80b4f9f45f0887df76f5bbe278b45be6d20b4882bed5fbebae218c2c833286a6ad71222bcc62bc2bee1bc227b0786df7bf37d3f9c9c618b392f9d86aa01c75b988c5cf37879988d82ad0afb7960d6e63ffbe27974ff62960c624196b1862a0d2f91450eb796e9df0a08dbeab386d7056ff1cc43e18ee87f9e6fa7ebc3ffe5e615eaa13e706eaadb4e9b6b5126327d268422ba3fe16e388b0a274f181)
(br 126
(pk 8 17 0x29d84f381008e2d5437c8f8b7d4ea6f63a36b7836b7edbece2c1e6b9afe523d6bf2fe2addc185ae2d9f9812334f13c9df4354e9ec4b23711b0469faf3e5709f021d0ff382e5642f841680f9b7c1a8d9ecaeff1ca469e552ce11a7b893f9dbf09e56fc753a46150ff3a7b6fd3ea603922075aff691bef35a79bfc8df25513f6639c231d4f21578b63a278dade26ff313f6f9c9c1140ee3e627c08584e4b2d1e85abd13cfea785f3850c5430fa5b9c03b486c1669814f829b62bd86b709e939cc77ffc4b4491f1f3037675bc9e137cef9b88576d8fa7c158986db0f93c17c3e07d5e2becfbe1aa9f9e9faf)
(br 188
(pk 0 0 0x0)
(br 158
(pk 7 17 0x5adfbe96db4f81ef6a6f398f9be35bd3fbec6944b8720b0720f3829ce2fca722ae8e3193a2afdb7c6f69880acefe1288835d4aa5ebc15cfc418e0393ecc8a162df4159db30d8887cba275e87c1f5d7164387436dbf7dc614e22fa9f08846f4a713ae858167f5e855785e6862757e1f2861f22c20f9f39e662538e2df1579ac1a8238be761907289ced731b7e950fb6f5f4f)
(pk 9 20 0x79c4a867b61cfab2eb7f89d8428ebcc9d6b665e89f23799380569171ce5619741f6f915a5771dfe7f95f0dfcdf8e50db4a249c8337e0a939131c073d888048305cae1b6fc8b537fef8112763690a48aa7c2166fae96f2d6d928f3f8d121f6cc2f1d41168fbc7df7988306fade61f43cdf861acfafc3a874de5a169d7e52bb6c7d4107caf86c75e08bbe0205f7cb7da5e510df3794e03ecc9c286a13be99420d84965b8ae20d5cbe61532b76094fadf7971270553a29aac9ec7c2c2d71350a406b495e4340b25d0e27eb362c20d6717c3d8dbec1465684a4b16c3906fa06c3b3efb406828142f178b0f81797285a7c156b4852af0af5ad56327df5d3cc5a0be0b0da516a9063ccf61d5c60ab55f8c74a6362de0ab41543ab27b17d2bee1bf8b079e2ac1448858f8868fe6e16abdaf685c42d4101df62d6b363ab2a0b5e7b57f74c7110c6b5c5aa3cc3eb5aae28c4eb18e317c7fad20cc6799e66305729ec2cca3ccc6a187c1569113c9e68e1be37805a7d6b498c142957ef93cde5053e7b5d1f42e22ff0e346055dc26285e74b8b94feba83230b8e2d3eba4b716bfafd8c2d4fcf4f))))))
(br 112
(br 158
(pk 7 14 0xcd610b06339e580e14f3e71ce3237f37b42a79a3406e76853ec64eb38177381c6fe6c75ae154fb8e391a81717398b5d6a745e69f63d7848235f320359f67e5b970b3b970a8f42c66c6058154165c74bdf0048b1742d14e58176382343270bc2621418af96cd6fc703cf917af028c645ee0d13de556763df79844dc11bd047655f9b7c0fcf4f)
(pk 9 19 0x5abad6915af178b16eb5d3505bf816baafad4ca6fb8ae8df606a5dd75f216d980f5e7fc70a717914e3740c6b0af4323e2f5ec67c6a850184a626f5a45cb275658ea9bd95c0111a2400f2c8de52248deef9d993853285aee10144ae6296ab27b0075ee863db8dbb2bf162b3cb0ab1d7bb156bc8049c285ae8b507f0eeb82ca743f1625f1562cb56b9064ebaca7b8f4f67bdd09e41ee1c5eaf86f1bbde6f195ee46a7031bef66b111ec4e22ca461d175ec2e317e2d8e881ae0d75e7af0b9fe712c9f6d98c0c14007546aa1f156ac91b96167f9e57dbdfcf7a030bde701ab21525bac2dffa7dc01565ec617df20157b96c501c16bff5574bc6338dfa28cefb43de80c7ff16ebd3ee0079f037586371699f1d7af5ea086616bf86706bc5fe72be178b7c8bd9e1c581b182e37b42455be57ae203cfb0dd06abd8761bc06af878d5f140d0742dec29a5773dfe4ed71ec6dbdeab4a2bb564662feb9bd174f))
(pk 7 13 0xffe64f01d36d789c8dcb1ca1563aeb468dff312ed090d468d8e5e3a4789be22df09955038a23670d838b9d095ecda3185ce4ec318afaca57e73170cc75e5d7181f315e6181f6cfffe06516329ed753788f38747f6f88aea03419459fc443b36739cb3286d8e8b61851746db62d59466c32ecfe2baf5f4f))))))
(br 107
(br 114
(pk 9 16 0x2ead432b33948b297be63a7ea3af53d7ad90a9a071eb21700cdb1740ca78422ca76fe936bcc1fa0ddfd7b09be0a04ebc6febdb245be81517faf6c9173eb42f6bc8b0b7cf84b0b7f83186c5852e5f35e778a35add3cf437ea6b55935a0d3990685f974c4d11fbe9ac422f635475ed905ec206d7be5f285462d961df3e51dc03c2460b515ed3c7c072b9a35847ec636d9ae546aa3ffa5162eb684c8edf63af33e46d0991de6df99d8e856df469eea3fe4baf54c45aa61cd16a988af67495bedba7eb9d4d16ff8f4d2df37cf6b56ccfa9de62d3e5cc06076fa7b758ccd68e46ad23a88d837d19a1cb59e42b1a075ae112bbd18e6b2b250bf0325b5dcc63ad12d8578ed7a8e9810c558ee8e0646f95e87d1796c08894e56df22ea615e7dae170fb02eb4fae8e45e3ffda091cb4cde5385d1c0a45463c3ad4adcb92817c5fc19696c72c77f5e22d8b753476476131d44597f929af41a22fe52d7a15c961f2d88af6de462c9b83d573d87c9f35917511103a7f1)
(br 90
(pk 8 17 0x1f42e05f5e0ba788375e05f5ec34fb79cdc5b20153195c1a177107ebca7df1be375aa9ca782cf6a870bef98f89583cbbb7af2780713ca7690071f9e95c3ee227ebea253de639472b6412a79e80db48d8ea35c4cd4a647f35abeb8ae37cace4585cda03ae8d617178142ec2473d866150791cf694b1ae85bd948a173695c5faf1c5b2a538fbe07df377aeb3cbc8b3d9433ab1c2c1416a5ebb2adbe0826231589746a57c705be91617d7d3c9e94f900e0d1b8a7638bc2f0bd9a8dec65607d62c16074f409164f69231858b021729c6153a865bbe0b22da47101d1c8dbe6f9160b9a2c74fab2072ba9d4507)
(br 126
(pk 8 19 0x11da7fcad3657d9ae656357da35b6d20a15eff46dba7a2dbea98395efcc8e8d0a919b615a793c9e54eb8ebcfe1f5182d6f0753a221729e9b0f955e41bad6bff5ff605ea61ea9c4f1a69eb39f47effd7ed9d9fe1c5ecd6278f5cb4f1fe7fa2dbe2f73081a6bde445b7c5ee7209580bef263907cc9b3e8c75eeb05a7fd8f633319acd7aa63eff08bff53c3e8fe775fae8c1f07ad40e83dec148cd6117a42075ffc0e4f22795edad80c0ba7d699e061cadf73692a65e6044f0f7fedf7329e4118f0245a6c63bc59effd3ea9819583971fcc8e9f018a71785e2e7a1f6bfd85e0eb5c0722c3668b7d92a55d701ff87a9d21d845f4f38958fea68d07)
(pk 8 16 0x964117a4b3cd67f4704f4ada9b41a7f8ec3e3d9b54c06634606d85ae8b3fb65af1de97c89f3ac75b62defeb7919d07112f1ba7daf07ce8613d611d84d5d9416bc147a66eb9b0f8316551d7a9d39cd8aa313c958e83d3d8182e4187a5e006d65f25ae5b05f8aa1b4b0ae94e2bd296daf537f03e9ed0d67818d5bc68e6bc16b610d01c0ca705924fdba78d2df13e0d2a8885e5acf4b7c7caa6e531b689f1af3925b20e3b2f401640f9e36d7ff8f66d06f9b6519a4d91b5a4076cb97e40dade0b6154c6b26344fdb2b))))
(br 112
(br 114
(br 162
(pk 8 15 0x1d1b7bde29de62f62bd14eb788aa603a449646367ee14064ed7c20dcecd6d711037f78be72c7a99deed715dee3d6bc9dea331483118def5be036bec8bd13fbede79412f3176f713b5d1b7c0ab78ee03c79f611cc38d71a5595c16e6f49beb08d520e6f114f939b43d1387195d2acdbee2f857ef71e87b26fa434143d3df5d8eb6de84ec2d762ac5b05f723b97becbce11b0d75bd9ac6b11af49e586cfb07b795c960039bdec96b416e6f72cafc47a27e71c7e75fef083c88ab42eaf72c24f5f9dcb60e1959ebea85bd2f5fe3dd3ee8b)
(pk 9 19 0x5f44b5cc78385eadf7b771057d3aeba06e9569ae5f480f07ff014f58e8156f01e0eeb61010458cdca9f44fc80c8dce08bc77fabcd2a1918fdceff0908b5bb3585ce140557c954a6b75af60db6b5596917dcbf7271ced2e5fb9c48eb5bd01c09c4662540edf4f6ff2299c179c00ea54288ad7bdfe67842525a0b8ecd7387a66c69ecf97dd2b3e4e111db88c5ef3e0aa71ee8db702f387b276bbcdc475db90f8f1b3fafdf037c1d8eb963d0beb7b8e90086aabf3f8e0a330cd5a651bb8e93de696cccae78d3b8963d3ab074a51af3239f259ec64fae71ec15161ed1b3e6945e38d2932533e0ae7017e517c7e54a88de7669cfc5430539c14063dcfe3d641f2151ab4cc8f09387b74c6bdea7d92dde6df18a33ae27e701866df409f48c1c64617de6dfd7b181f3af1554c667c96462213e4589b37b985272280527f746b5fae05c1f1c00b7de6893a93e8b409eb647d4f919ce4639df4ecf60a2670a8d236ca2c5bb67e5e6a9cffca7bd12468d6cb291f2f951bfddcbb6d12032318df36e73f9909384f83ad6d))
(br 162
(br 106
(pk 8 16 0x67ca6060f7f1a9189c078d45670d5bd2083c6a4fee477998683cc3520bacefde336460df2c34e6f3371a817aea3be75d81c9e96e58f66b6f18a08198a5b2d79cef3d03f0bf92dcb19e439941408415bd597d0f67b2b3de31a8eb67b9480cfe67bac2fe5669e51c33e86f7cb27e3a16c4b5e7297b805938f56b5eaf15936914594862daa03d9c378373d49b1d01abdfd950caadf91f39e4f95a0701b1d73ecb9635e0bc52d56c89f1d26633e01d273b2d889152601c23589daf779b32bcfe0113c075fe467f418040f2365cb0e8af7f13c8876654070e95e2bdfc021b93d5ff3f9844e11e859ca48c2b8c489ed9e2f807961842f1567d00deaf7c8fedac7ef)
(pk 9 17 0x2bbac00907594deba6cd2eec7270bc218c2daf190c61d282f70b012e6d7ea85459f22bbe89c440750ef73eebc8b2bf5835f8a2e1d113994e06a6d0f0b1825f2c779938577808e8770d5bdef3b35873f341c7d1d8ef3d8d64c6320de61644731a9e6b5270bce00d5de41abe37b94ef827f792c27df622650512e4ef942a4d01afb12e036bf076bc566af16cae07445f79135b5c736f8523a6f82f8153eeb117c7d8317603bae22df1384a62fa7912f01a0be275831ec566035793e09d685cc5ae4545b9c0e2bee476d0af1267a1e33db08bbf772c18dffce631bcff6be56837a2a05fe76bc6e1959a4f9c8b6171630ef0b1b82d630a8be0a88e546fceafdef2c06f7007339af106d97988f39178a22daf779e818db2c79bf0b8a4c5eb56a11bfccc70de31bcd8417263191e718c31e1711aad897b93fbc4ba3))
(pk 9 19 0xd90f61ef5cd7eb7d1c844abcb7cb3d1c07723aa9af9c94e576454d70718ebc77f888d6dc9c4f0627b229fe70f4837fb5f5e12ac727739ed6c680ce3424ec1d5f7f94e627f0564536ecd2758357831560d411df5f8e39c9c457a015b951f827f39cbd7983a7dce335cb73a552093ad8df7b6b1ddf022cf3d8de358e9394e03864d60b915de39e86eb20c064a59a55629cdcb11e77c9d1012291c01438e7139b80fb61de291397ebc029f5951bce3ad29228010a850b9066b46f39f22720f9a1613bbf7c8bc71842cfa62cd01b9da101602e5cfa778bc19c262cd0b8bd9e9480e52a457323acec27b228de7df30b35e61417317dcbb421858ee743df0a376392566e607ddf4a85f10b99146b6f9c610b3e8cd29270670e57cf61d017cfb68d0cc2d4421d7d7782573405e6df710bebd7b193c8c04e77431f9dfcec766abe1dec772fcace1aec059520dd616e58d49e04aad8de1c6af13c7ef300d56bfc9f9d5ecabcc4fe5c3f13ce6f9a0ef91c27191fbd1a37dc0da0877989168d39be5ca47cbb66032381cd942e31dcd164e62cd6cc2914050b015cd1602b510ec531df02c8b015aebc8e4f636d4b)))
(br 162
(br 92
(pk 9 19 0x8412fe48ebddf05a5b3bdce3beffbdae93bc795834062dfbc69d3980c143065bc5b20ec5e76bfde2596f126afdedbe821b12fef3cbbc6b3e54fef72ce036ba4cec1a6e0765b0a0939d9cb43a756c7a6d17d8fde1411518bce933d4e9d80a418c241fbc2a476895fffe5ad87fd0414d1e7d7bd461af314727a8209024d5f3b24adef1a393f2a733f83098e541609278daff759d123bf87a8f257ee613c8fe72c9f06be96b1ad83d21bdb5fe7448e1eade729b58dfc7f5d739adcb27c9c74b78e7d79ecde33727bfd2f6c31345aaa9ad5d0081b71617da2c2bfc5e9f5fe5a8b3bc2c3e1911d05b33f9b6fb232f7dfcb82a3f9f43eb41488df6f6f78e3689c4c445b7ffce153788d41223b7dd7f2a775e13c4febd531382e386577d3baf499af7be7dfec475ad1bfd6137b1f5bfc9c7a7b5d54c8e1784df654228742ec50f9d4119d0db8fbee32743e5e855a171f791cbdacf2e1a81644f699caedb7dff820d4e8e17c0f92fbe9dd7f39d9417bc8c8ab509bc7d682d6a539141f7107dec11b7fff39d87da2c2c0d9ed1ad4d66f907f7ce1f5b01a0f51)
(br 77
(br 114
(pk 8 15 0x37c4b4e9ddeee5f239fc76cc9c3b1f239d156406baff50402696faf5fe012d93b210d32cc5b5c65018ddef7be0ebd2d128978c74a9196d7ab45ba438a0c93f7f9b4b7f5e3eff09357371dc2a2ca75b6d72d92c4ba2f4ddb7fe2da7d248d6b5cba2de27fe9d7a2c5787ba438b12d22b50dd6c6c98d2a212bed8af1969f717c8e72c5d5750c46b6afc32ad9162d90f55fb59bde63b2469df3237283f6f22cf2f7014796e2f71e9ad6daf2621e5edae2ca49ae837a114f83e139ef3b95d26452f7c62eba5358b2d87c02e2271b6e52f7394b6866d845ef7f818eea0e393e8b08a6f164937febad493482cf20035269bd6bae1f5b4751e7)
(br 106
(pk 8 16 0x8e31639de7fabe45ea836e7510bb53175bf54c2c5ad2448eafe3b5e3e0cf998c9329c2f3e6aff7bf816799e6d9c356f37111dcc65d6ce861d355bf99494ed931fbc7b0f92caeb789bca73fabcd47725c9e0169e48d5341d1a967399106a8c4e50c4f138f407930f4894313cdeafc2bd0d2795054f51e73b0083d985808bc7f1c69d77bc4f4585e870fad5741635a81a3dd7bbc7f1ef370593cfb1ad45fe02d4335b65fc0b6c989ac9e310cbaaf3c9cc6b5154d0e5b5bde7b13c07c75afee23358fed931b96075b26327fbcaca0d1ec7a41ae85b5f1d24c8dcb3586c62418066fa8abfe75b21c1891c076566651b5bdfcd00d58b3282dbb27b58f475a4dfc7ae5b5c2f1ac7bceac8024594e16dfbac9e4bc9)
(br 98
(pk 8 15 0x63364707a1f5af388b73bac8f3624dc46c1fc5d7d442d5d39b648ea98fa6c9b49802a98c8fbfd88632213aacebabf7d8e5710f83e3df791bd4386cd70afe7ef0243ed79d1cc8e2b361260ef16571346a3620d19caf2d43baefb194f9cc00d565ff06f7984eff0587ca72fc0e9ca0b1d12bbdf27cb91a8f39d896f7b88f40199258f8e79dd7564f61062ec307ae02fde3e0faf68653f39d8191b6ba2fad070e2bd6cae9cc5e071f2ebd88f9cb0f8e5f1629b4b506a6f0f85aff625ebbaf778f7af4195ad7cde1be20c7fdaf9b319cf5d160a87caf0161f226b9ac167b04a1d5fde9cbad7dc3625c0083a221b23f981babbe23cc04d13d8fb5e6c359ef960f693e5eb2b51b1a816227b406b5e3ef7378ce66bd5e6bd07af51e75b)
(pk 8 15 0x6b89d09199b6bf5c161b7bd6fdd24062537f0dade1386dcbf71d862930d96f110df39d8e5d01baf49916b7ef0dfe73b4b8341b0ee45eb82cef0fe3e77b5c8b045d0cfcf263d03fce45bfc2c621b5a8bc7a6b86c3eb38bc7ab5e722f5eb61af008f86cd4df113af008fbfc4f8e7287f23897931dc7f1386c221b72d0c238f93c95d3a221bc7e73b01d447bcca653cef953edf82c0b399ce0b398bcca52a45bacae839de1987d244f1070f9ce0266caf13df28bf725c7639c9e1cf37a4c164f6c9dbdd2c5bfec1d388d89b62008cb8b420eb679ce20580bac668b5b0c7bd711c6f7679c57be406d99682d1683fbe0d37))))
(br 87
(br 114
(pk 7 14 0x3dceed7e3827b7eccfbfd5303de76b48b5db64e471f205117ffbadef79396ccf08df32e2f33193916b96c46db6d21a6b8ee00d2645b2b79196c55b63e017dd57a9329c8b6fde0e6db9bf1fdc4699ea33fce2f4776fce501cde4fb6f5ce2db1e8d7cb60fef690d6b6eb0d2d7efaedbff0f55925b6dd60339bdcb31b9856cb49395c7b92dcc069f2bb64c6b7bdf83e1a8b)
(pk 9 16 0x758d75a91d01cfe9d5bf71d8b693406bfd75af3b37d6c77f792c8f0688b06ce522f5c167782836b788e7f25c119f2b8e353b82a4e7ce53b067535d04b8c18d437433a33817bc7ce8735c9bdef8574368b5ba880c22c6cda474f94e01db3ef4dade735d6c873038fe3827049cc96161bc23286d7a05b5e931f12672a76f4360fa7de75157f39db9677819a8bdebd3ca3531a2dce22daf2a666e71e520be70970838aa75946b8687cb1946636055af2f27357f3aa633191f5b460d95c4de4fce1f9b7bd19c43625c337bdc43ed7cdadbe4fec1deed70960ffbc636bd6ffde763dc3e332f1cd9fc4f0e336d782d163283e1b33cfef5b834066e10d353954172c01cd43211b1e6f4984e6aac85e16bc50344b91940d43b49aaa33780e8f5339b82d943fce761841d78f86e357b81cd69b71df72bf0b0ff38658e27b647399653189313f9cd6168b5bdb))
(br 82
(pk 8 15 0x9caeac914c445e9088c520b8b13e923d4c4f6f02fb7efc23e5bcd517bdef72d633e35ed2272d9f18e13f94b98f50e330a8b8903f28b083e458ccb75463994238a5efc23e87223ca40385ce3de3d00e1c74cbb623bdc4497e5ac400dfbf7bab26b6d8f5173f518f05b5f57bfa6e75cb33c7a0107cd373a893763a1ca08227ade3063b894c3eb7bf823d7d0df29b964fc744a6f6e3a7bb607cd66d2d0771d1b92acda45914b67e3c2b24964622b3579e6b39ccaf5bc8e93a8da4fef71ef1f074653ec718ad95aeb34f82cf34be73de9d2270bdc4f3cf9c9c192dcf05a7c968b83507)
(pk 9 20 0x73c983b51d74382d3e0a02bcbf5136b78ce57bd0eb792c6ed59f79cd6f09c3dea8de80a6c2bcf263e0171c9ca73de4b01d499ad479e7c0c3ef2593cdf6f498e70021571e7bcfbce64b1f0b3b063f2cd86c0147defc7aca4c1d358cc040ba98e5e6ce5c1561b9d016651ff79ace5a752619417cbbfc6c15607507a8f3ad8239362194a6d663e33f7b076782d26b63b92d3eeb4398384b7bf9e4c5a7708e9ef10d4683586c98ee3e77f61943e53ff3c982c4eb78f8660b6fd6dd7ef07c8383ee5907f7a311d371275154c21ad26a258b5a567399dc7c1e6073b9b49c2d36fbc963e1677b61da1c155102fb8dc868730a1499968c72703b277b8bf098ad02ad95bc5f008ca98c5403bfce008d92311901ad917ee241a1a6dbdf78544ee123a8b7f9e4cac84de02665173851f087053b8b7ad6f82ec885264e192291a9d53021e4fde14ada183a53988b493bd6faa2764985e79f8f)))))
(br 172
(br 97
(pk 8 16 0x1be769602761df3b1bb5cac658d83406462315f0fb7c0e2713f5c1e0a5bc54c4e2ef1d7fbad2def11ce754c7327157998d19d81681ddfcb54ce60b04a77c9e1e2a62f0081ce66346b7510fbfe62c2d910ddf23008948948b415a56ff94b7c1bb26cb2b2956472afaf20120d4680641a963735fad11a2912bb2ac8160d4a67f1c7e2d639189f1be90b9a364e62f82ed183e03f3a8f39383e539ec76b3be47ec25befb357b5317a7d394b972dd24b0be34c4b9c2fbcc9c227e4ac064b2308e89c707466d0b091dbdcd53818f)
(pk 9 20 0x1af4b67a7c8395b965b7bc6e1da301b481f43baeb57995bde41cb646efc1a00a7a1f1513e745aec0379951ce6367677840f9cde94acec2635e8bb195abfc54e61f0bb1b5b39604596f2ce6ef0acf1cb80d46b65395ade030333e8ad1c8b449fd208dc6d442a28ec2336ca9c129dfa371cb4147e46f39396e3ab9d1c66dfd787d2d8d2daa216f0775b5d1ab7a0d16ea3fe08d0bcb8be0373bde2342ad015ced31b069cd6f2754daf45857d2615199591b9496035bc2d3996df43ed7328ece51580dcb0b6ff79b7f378f43e86f318ace68ea2697bdff06c0c788e087df3b1bade569612796472b0764b279076bef8de0d0198512467b22c07fa3c087fac5433d1c6d6f39e3a4b9caf7926c24fb9cb5af0a39c165941d0e9621e8209dccbb2b87354d12b384d7b378f4aec68cecef37cfe131afeb35b3d1c13dbf9ea9b5fcb0745bf0de4b8ad6f7305dba217cd7a38afde8bd6aff39b188b6bd26568d6ea2d90f))
(pk 8 17 0x1f627efb4b6cfb1a84df65383c05a5ae2f3bf6dbe1b7ba34075108db60b6db47f9f3b6a0441c6e35c830086f9db502cac402b1e4e6641d365b16c37c9c86b5e3c83b2f395160e4a46eeb778276cc7b072db1cef20f5f7b0835b656a880e96ea2bd46083c5691b6b88d1eb60926cb5b2c769277de72a2df118d9b6a8b1d37b7e2a2461d6f8549f0b070b04b016fb37b5db327f9813b0f72a8042760ed723ecb5ff2563f469fc19527e7313b6b9de8d17877eb8ecafadb6a4ef87f61099cc0886db7ce1773273b22dcb3bc45b5e0def84cfeb7510fff))))))

def case_3_0_3_6_1 : List (Nat × Bool) := [(128, true), (129, true), (130, false), (131, false), (135, false), (136, true), (137, true), (138, false), (139, true), (140, false), (141, false), (142, false), (147, false), (148, true), (149, false), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_6_1_closed :
    ClosedState 279 (0x100b0300000000000000000000000000000000, 0x4000000000000000000000000000000068748c00000000000000000000000000000000) :=
(br 102
(br 155
(pk 8 13 0xeb16bfd4317aa88aea2258e551f174d5bf921a9a8950c5e76d5271a2a7d213916c36b86432adcc9d4bc948b03067fe2bfa429eb61865719164a5ef35abb5cc217442fa74646e764588b1979a35effa18fda32f922c108a9840944fc8cd043fd71e00697dd63ed707fac8b3287fdccd1835d0e3b7179eb794916bb131e5bc43c995d1f5a9d832dff9a976b9af764e911e1f3d9243eb4c9161530fed7b87b48dbccbeed41a9256becc87692b8c04c961bf7cc32bf36f8fc56bdda9cd8269d89d1b9db366c164a4f)
(br 165
(br 114
(pk 7 13 0x557d2dd1974d51f6df499af731def74375d2e85ea68b9b9f073ee0f66deea7a314d4e852740085c14e7368dbe1541594ea4d82a3e7006630a9550d0acabcbe18e6cbc68edc7c0ddbbdd9a4586646a787c8dedf66873df999187c5428bd7d108dda50e0215696aa97190f82e335b85217346cc434f6f828a946fcacd05a5c6577084bbdcdf99a3469f70aba8b9beb)
(br 118
(pk 8 17 0x694d93613d36377bf7e0b25bd8569b7984f6a6a510ada48b4d9e79a0b13cd61c6d93c8c1ed3d9a0b6f8139d22d364f351cb55158f48db645efc28f6fd7982c3cd6859e605eff38bc12d2fa05a7c9e232a8891915ef80e291a54f46717976b72a9a12544efba853d3a17b325055bc195d25329b8ce5e70193d366a763cdcb04d5bcd401158dc2df5554f4d96f1f4a9b9c4d354e81829937d4f4d80bd9a35364f73dd02d6e3b6680d36131ce5dd3d18f99a5bb35f46e017ca87e6b74dec2331b86e72946f3e87f491627827cde13d5427a25ef61dfd9858ea53ad412e35a0f9919594f7b4b5b6b70d4665348c798b91e6813669a8cc3428d87075379edbf35198b93c3e1412e2782584b48fcd4f9beb)
(pk 9 18 0x3fd6ad5639d6143e1f6dc7d075bf5d75958ff350bbe07c44f7431abd6149e07856f9760ca6b9c7a1ce0b0eae8c18acd5d62d6cc8cfce077d39c56323d1f2eb42b7b9df6114e8f8de6cf95cbe0f4fb763d13fd6324e87ba56f7529a372f5e67b7bc1443e8d6a45f6df17a1d0196f39a7536d57b26f1a918dcf1990fa36751b87df7779c04c2f66ba2f51aeb7f9c0f4f36d3a0780bdb6a68aabd5dd57ce05851b62684df405ed85d7bb35bc3615426fa1e6aff6eea779c14d5360cf3aaac0b4d911f05034aa1615d9ed86c398e53a16350a9beb279d8f3237db99407668aff77b4144d42242df5859a0bd6277cc60fed67888aadb0094ecf116ff9a580ebdd2c1aef80fb633eb18eefa742af74675e80d6a1cb8e31cdb61defd0fcdee0bbddbe39bddf263a1e0e961be6b0e054e6961633eb0ab789d329f300bbee632828f46a69d8dfcd2f9c9efb4a075bedbb1c75c3b37385b34065d6d0b7ce645dbb9df45272c22d7aeb1adb825ced0bebdc84ebcd9bfd)))
(br 175
(pk 9 16 0xb3dc752b88416039f47be73ba78769f04b808c1c054f0b0da2b0dce4f073abc07213abfe9edf1149e22b49f4b5bf3ecda904753e67b08ea71ec300127a9fc59ceae3d9bef7a34d53a29fce9b439697752c1dee1600713ea52583b4a3c04e73fb486c1efdce6bc50fa6b4fd4ada98e2f4be4a94961cd81978ba92ed1ec3e7a7819b64d88dfb655dd493c05bf73b491e43d496804aee7a9958f83ba98539fe4e97e845b3513f27f72fda0edfad52bd4fcc034dbfd8601b9cec01e9c1c174f25fb10ed75bd1a452782e7c9f38e074686dbfe390673799f44a41aa4362e4f0b0ed52d713cb59ab701e6da493362b01cf638b945566fa8f61914cbed21d11ec245d2fd38b0b15b367c877eb0753d862b6929e5b825a7148f60e37362ea711ef76baa4aec1e6c61c7aa4ffa456278049b1ada5b675a94dec1e9e8beb)
(pk 8 18 0x769e6fee5c921caea9bfff5ae49248eea6458738bd0dec35bcf6c1dfeea573b7b96f311e96f7f6fc134faacbfec58f5bf9d934f2519a1688f985f1b8b47ac332f9ec440dfe6c07d579a8199586ac8faa3aed2f54c23cd13dcab23df5d79deda78fe932a0f7b62dd9b8a28961224ff2afcea47d5ab085f7c3ce4e286c4586c1c19b0cf74bc7cd952f756583a48374d82d4b0d25fc0ab57685e9fa4f310e2e32d74929cd5848cf3035231787117eca25a4aa3e6cac9f43ff9b427d192592a03b4357fda4bf0e13c879b29ed5da097b32792a7353c568f3e453cca55c596cdde8f36fa9f48083d8ccb4163e6ce64b35536b790e039364500ec2ed7fe28d42a7d0beb795c3a874ad4b0d83d3c4f008ac1ce3d52bd751b91ea94d8dc751bc577c19ef59d28beb))))
(br 94
(br 114
(br 170
(pk 8 19 0x8b1ce8b1791d9a7d4b118520bd624dd3b465323a22dc549632091f92d7fda127751c8b758938693195a1edfa2923a48cbb7e60407f1cc81c64aeb15395ce0aa70fa49ab2768fadc979dd6badbbe110ed22d270fd6d711a49259a647c562cc043ad7ab5cf0e7b12dbf759542a11257580ea06ff9799552c8b4092bafe54a85acf8cd037d643e5e76a96af8cdbf0976aaca1e7cf61eed7adf4521d76a43995267b15059b3f3e5758aa3298b60eeb8712c2e68220aeb3246007e56685c647eb73295643bbe5758da9d0bf202a4c95f9559f68a80c7c9c56452c29305668bd7de5d244e8f812da4592c0c8e0296687d6a59182f5a4514d99e2086a3a7c1459aeb934a43)
(pk 8 15 0xb4598bceb4fa5109ca138045e538efc4bacd0faa6669864c3eefd9a563f7382939dbbe31008ee0338aa6155ebdc8ee8f4c2baf745cf9ec2ab0aae828b7e239d6ec62a8d3a031f27076b0c94deb529c0401ba1f516237a32911d10c72fbebe51dd3ec61f07c594fa278831a34df6f1527eb047da32df8ac8b2d43fd63acc1b890c92458e319d7a3e015f6a35d49e276dbea703360f70a9b61a2ffdbe05460c42039b15b9ceb45dd1161b2d5bd7a3f8107cbc63ac56fa1f8ce01452bcecc2e0a4bd1749bfd6842ff0856e2a306039bcd10efd63910547d6fe73acea4b5b9f575ce8b112b79b81276d))
(br 156
(pk 7 15 0x2a95efc14b536c2ff3680429e6c3e395e8ac1585ffd62d07dd6e24f81011df31c8232702df29d6f75a3a1d86622edf229948e2cd02164f23003276cc39948e62da941aa17d694562529d3e1f6d05005cd6775a02c24717b7fb20ac941e0aacb0ec96f0f93c9f6f07)
(br 174
(pk 9 17 0xd99f252f0473dd7c5e38c541e7f73ec847d93ad3e7d255d4b77a9d7aa985d7d0592a6e7c0fd2fe37ba256e02b5f873d8fc3fb3d6e58770fbdc29380bc29f3f84b3f8585457b2e715c3f3e8974a9f75b3d860a2b60eef12cd91a90eb5ce94145615928283f072700b4ae73db3c56df97707270fd4f6c367b2e5b9c6a9583a338ed7118df23d67a7dc586d7779582702edb89aaa41eae8e4f60a238160a4794460cedeba91da0ae79218fb30b1789c6ae74bb22a1ce155c5e016ec3e8713ae8fa356fc0a85a7c6a1d3b7ace59748e62450b3679c08ee2ad86b67159bb528e5035dc567b3c345d8d4ca48a1697074b2781f052aa583927988356c8aeb8f5faef15a49d6627f02c15276536e721c4bce0a9b61bbd4ea9813d2d6e25cf6e5564b7110970ebab52b9c73a5fd276d)
(pk 8 21 0x96e5f665b0245b37676ffdc56a0113c4e5d00aa951545be8bd6a27d9db71c1c7b4aad2637fae4b66bad24161dbd6029f1790e0a0b3d93ec897a909e13b6b8aa472e94250b0a9d98b8bc7e4ee723a05864f3b5fae2967f63029ffdb40227c90db7409c9e6af6b6553db71c1c0b2066a3fd6a3d7d00baf644bd484383b3724942aa9ffcef13b5c0ab2497ac06e74989c04ef6193c8c4826a17c7e16c0804fe5383e4fb3533a02d2828ac598c60b9b2ed018ddce10ed5eb11c346bb30b274a4523a7c15864f54c73b37fc445af382a05d61f60e4e307db73b1c9edae21f49c270a1ec3a8709c6ab500f1eb25a94bf3))))
(br 98
(br 162
(br 115
(br 166
(pk 8 14 0xfa1f7b9e66a3dbac62f6855c679d3dc434eb3c739a91622d2afa4eb978bcce6acbfce7c221abef64b83231a2ede6d4e845086633e91de757664db19e3c11632d09b9ce7f0fb6fbc60c8e738317d4583b62b561f3b6805cb1506d151bf39aac23745c7de89d437854e63035ed75a1bf1daefe2742bee654dd1632191f48e21f30fbdc1efa17b0fb0e8606ceeaee3f9ee8453dc3fefe7678ba87f7a2dde0ec295e6aec0247a7475a74e665e64edd37c2175c5cbd5611949bde9ccc68b27)
(br 152
(pk 7 13 0x2387c262773ca1c26355b290a8fbf96f119df73a578be1a8bb0ea2f9b4e643b9736c6f9d5bdfc2584cbb078d6a42407f8b18372c07736154c0ff3b661ca5ceac73fd85168754cedfec558282c556e5a4c3ef7e7bc9fef3399d585ee1b7fd85161f54c3eba9b32b21ff296de74bbd)
(br 173
(pk 9 19 0xc8f64e0120cfefa37258fe62ba41952e5ade0d8588b50d12091a86cff412104baf5cb7b5bc365ea59b84d3d9ded7075953d81055900910cfef0b1a86d1e0316179e5ae1b47d05f47bc7bf1c3e8ab2b79d8042c7c1ce82a9095bdef259b9770de470af6ade9fc3d805bb1a83ef45e3dd49fdf425b290d9b86719ab795d20c6a98826f2ba422f17a768f4717a64d10089cde6f1d4a97bc0a5bb7bd95f44b05370e91cf78ead5009dbfc3fdeb6581a1b1d429448dc024f41306afc0ebc49c3ed9f7828fa370f8161e35abe80a60dfcb9ec1eb527750660de77857f2e0f5a855d5b6f4bd6c8418bc5f39ce97ad9f7bf91112a917b10cb748962a92102a4195e7f054360f8ce0d85103c8ca5eaa589fd5fa38097b2589d3a1b111f5897a228071444ff29bc983efbd277a038972380741687bdf785650e1d49de91e3c363efdecf2730dd74daa932a011bdea592ac4e166f63c40355e5d06aa9369de12bafe2701e748f4e80e25c361edaf7a270ff16016f7a59cef402d2ce77a4f7915f7)
(pk 8 16 0x68e101c7f5d0837d3b2f07d155046e634b3f8dfb16f4c6ac8acdbea4efde33fcbd62a25b2f8f090cb30efe2bc985febbee117bb977faa68e011384e2cc967bcc7bdba752398de6c241a5f60c458043327e2c2a1661f3e9a24588b6a93de766162f4bdf7c22f5cdc427cb95fa33b64f8cdf9bf617dde8f66fffdde6a8c805e1bdd993fb8a19c4c3f84bda2744b0dcdc413b3dc586962c943271c7de9ba2c8e07992e121d39992f5c5b3bf0fe4bbbcb30f85))))
(pk 9 18 0xed05bac2f7edd6ed1482f7685c835bc32f331e71f052f51f6421f9c8bef1d475e739c7c8e1575bf92c21c6ed94b7db5f9c177a276378126e470f6f79357a3eeb9bba110c6794c4b67de3ec961f7500fbcf6a082c145f61f7562c06911bde86f9c0e50e9bb659e52c430a50c1d0a8c8880584166c9c0f2ffb0fb80b8a879b458891c2f40337d64bba76844342fb3aed448291f640ec3a874987c8a2412caf10c3a79444dd9e5d63fef4642ec208def3fbb643e14630280af7aabbd6164f78860675bd3a6f843e05e79b278f2e8cfff7da6cf7eb0adb141f7f391c59bbc074ed438ed05c5002fa434152a8b127ce0b24e7c0250e32f725f9c0725a3c7cc222f15b7d603ba1d7958ced760f7273a4b1f0d9f58ec2c3b6db5f9c060a8d5dafbb224fac6e9f6d9e61f6c8760fdde6038754750edb0fb6766116f3710eb6c3fcb852f4bdc2630fcd84bbd31bcc65b62ab498dc935d1f1f50defd14987c5da195f8a17db69bcef9c9c38bf72f55e5d85f3ea6db2630a71e8b38ce2f1ecfad7758517ba386a0b6c9f6740ae77b87cfa9629c071789c8b6db5c1ac4e9d09376bf39af3613bcc6e1f38a6c24292eefa9))
(br 114
(br 166
(br 170
(pk 6 13 0x79ad4c57a712daf49d1656d94a7c3a09d6d3ff28ad2a1cbef3e5ce7fe278de076f5c38089f342b2a52a1502bc49c7c8e710bd7d0f8452b670123866045ec243)
(pk 9 17 0x7b8e25d8f938546fd742b53812a601191f59a1f15057dd6c333b4458e2f34f6c24fd63e855ee76b0e0407034ce68081fcd27eb2398b9c2d7343f537b8dc5ec22a7c4e6794870244a08f4560f2ad4aaf34fa45bfd8dc4ed0221ff6f13b6a7bf00939e691cc484cd499168904f1025da2becd276ec8a1f39c048ec61ee8b3b59a37ff23866de90a511972e76a241353ca8640230cf28af37da733690d6ede09dd6421daca42414b99fbdbf2ab09c7c8ec6408224ff2a557a198abf4560f4547d8602a2cf5998f45605594ad851cd22cc31137f6bde034dd854648e22c8fd652ebabd01408ba0ac544286fb500ad9da81a98159332bd62977680a040916b9a4590adcb773975023e36bfd1bf352a4ec603cb0de59216546e33ef1760144eccbd4d79475fbade53ee799d406a82fd274bb004b2121598d3b2afcc3ff2a9d095e9fee232a9be82bf87055e85d6aff27238a088803f2ad87a3f53cd03e026696ad5fe7d62916b6ed17a090578d4e07da31c043da323f9ac24ed707b47c05fe62a1b0d6e6dcd17b0ad8a9f1618121c67))
(pk 8 17 0x39d02ff19008bca725adc09dc5690c73e544eb78938113f2e8910fdc4093a04c48bfc599165b5ad76fc6fdd663458688c8f5d6b55a4e1f0a1f7fc397c1b443ef7275de7bd737bc73ab2fa3e93ad43e250f872b0ab22b0fdbc148712010290f805f59a4a204f2bcc56fab387d9ab5ca84a8e1f1f4e2b3adb5cac14877a0fa97fe010fa74270f8042723b294a9fe4589eb20af880497cc37e4b166338ed7dff0fb34a7cad4ec8109dbe6f704aded917cd954c10dcb6f8900ae62b24c5a2b09fb98ffd161f66bcd6aa9857ffd77664de268cc56c71aefdd9ad90f855a4e3fd6c3a87eaec15255793b6483e7bd6d))
(pk 9 17 0x130ae81053b276a40022a62c387057f593be1ef39a7bd338cb974823eb73607db52cfe1ca738caead94eda010144e775375abeff00885746e4700e270be6d54c8f79255bdabd6c91ccadcd9cbe66cda7c2614373a7de5714dbe84b8f9a9d6388040e6343bca19a5503bca6a3bccd57dd502ba32e5bd003f1274a2ffd9a907f8e4ef138be073ffbca736502a9902271e9531f8de24fec14dc6c8089cedff13b96fb8de1f6182212ba273718321c59e55a81a6a372a604ae8c80fd9cc4e0128ae75a96b79a99897904ae8c80c67cd5b9b00670387d0ea4c15fc4e6a131f4644e0c808fecd4ce81ed6e33f3bfc3e1149b34750d456fb7a1f2729c01c2b165fae5f17d25a91ba5f9802ec048e3fb21c48ec8dd849c6cceb88bc64e21f39a3b09ae6f02766c9fca99e61a80a0584c89d38ccd409cd85fe2f470e3ef12e2bb79ed673947280541715bbde759edfefe710087ba9bffb6339b80089d2ac21e541e40122bdd20a06ce6b3a7bce512e6fa15b9b1e79a02ef5125eec99a66b982403f3452650fecad82c1adbd4d9361f05d93b6d93b0dae1682c15285a5e857302117e1c6453fdefba338acebfed95b4594eda43)))
(br 118
(br 90
(br 158
(pk 8 17 0x12b9c2bfac56a0b96c6d915e1d10a94e715b19391c0580e390554fd6db001eb0b2b8bc2577f39f9d6251577592ace76ecaef161759a5664b6364aced3bde64a5e1b33eeb05a392a9c59f679df40baabccc67b472e63177985ecc6685c543ab64a7f31ca507851f4979c9f7c738beeade574e8af63aaab3d95cb329d6fba45914ba3245bbc4f3e11dbe64798ec60c9c6d09ec0703007351dc2ee917b62bce75739d1614babd02e02f305de64fb32388b2d88b5e9385364b6bd22ddbd74f)
(br 162
(pk 8 15 0x6cdd4672b9dbef3da74d93a9db1e29c4e4582c0ccd61d4594f8a23ceaaca39de45b489cbc067bc6afb23e88324cf67d57bccc363d1ee85bc105959a380e2ec8b69779673e6cb082f54d1dee1f51c3e13fbf39901c1614e0f47143a06906f7804ee57b080cf60f3eecc2c47d27b87ca7e7ba34c7bdc0745ed8c55bdcc4077514e2cc9fd90fab8794b677ad225fdc534d2698de3271254afdeba938bdff77b651614d93eb6c32458743e003be9dd994e470f65b271d80708166f49cf647039b30a98da53a8b0b1b78403a05cd416eb85edacd8ed927184a68cc4780e17bd69f743865a5bf275de6abfdc5a49dd5161f0a36405a42ba398da54eedeb)
(pk 9 17 0x19251de2f59a7deb5d0103aa63142e7e2bb4dd3173974ba03f5b883c94e23f0a9f77a9c0f66b9dc40295f4f8052f8a83fdc0a38cfc4a070e5bb2d03ae56df86e8287e48260d6f32ad9a5100815aa7e43e68a80e06a68f81d6b4f1ebf8c9c21c03d6e76f825d1bcfa3fd21fb0a86f6ae9f77ddea71ced9b49f8e2e524b1bc716f9dc69ebc55b97f1938b309567d203a875051fd65702d2f172e04e2b394e0c7e3d69df8c8eea394aab961d8df7789c2a503f98cd2702966ff89c0e01d1c9d055a94e0101c9d745e2cd3e0a53b9603ad5cfc47d1fa5f31f2ab30245b9df7fcd60ae5a7c3e5380199850fb882a034faf4959a2a9280c12e21f4ab0ad0c928acabe622bb4de747e5156b3ed278f0ae9f3b314ae17c7692bcd5f1f8bf557136c5f4ba9c79f10ec7a949c1f58e768e2edcb35a751eeb1f92c08953e6da7cfd17a44a945748e02b5f4705f3eeb692505b9df415693f5387c1556af47e29077668ffae5109f7d63aa8fc3c1f8582b9d260f4a4e297eb07ce3e54c97bdaeddfd9)))
(br 162
(br 105
(pk 8 14 0xb057fba3db78b3e570835a9abfc350745fe10b9dba49d27cae0bdbd902aead483059f79f1b80bfeaeef1b6871bfbd3a5d2da2a6ced011b287f7a742f2f7ee1ec2c77f193bb217d231cd57a5eb48bd69f775c2081b5fd93647b175e93c2812bd4f9a53e6f364e1ddee636357f7402b3b8b557a36eeab3a46efdc5df7a766fd98589d0751edfbd9742e329461c7bbda1d6e6c1ff5f0bb0b4bd96fddda1b33a4f46710a3c0eb7e17613778d667fe2c6a87bd0269dd504f0d2730e9f70a8b)
(pk 9 18 0xaef7cf9160b38b0a4dae3058cdaa6105af6e80b0e826c543b6d16140f68b5bfdc1f3e9d1417b0a9eec558977b67429a93b5c1f5fcbc5bdfc574ebaf3988bf0e7df6939e75fc1a21e5ed76da7415a4db4ef399d90dbe74d8299059381b9661732bdab2f734a6daee71bce8db7b4dbcd3b8e90ef71b9eedbe74f93e3743cdfbc437f38ddef1f747c699d0793603a879d0b88eb413b5f44d0ff3be5743f5c6fae878df7b9a85eda4c931a675accfa4de2eda469de361176d661d45bd87c5bfde9d0b37035d56cac59aabca6c9c59b7f3a1efff3a7bb7e099fc9e21275ee6ef604d1e990f2cde793da1fde3d16156c17b0993a94e45ae82c4e1c5dbcaef62bbe519fde0f78b13a4f1df73dc02a1ffe9b4595dec73bdaff138b8ea5743bdd4e059845cb39d0a07e74640a09b887fbb43c617b0b8a1d2da2c9d07bde59eb805a9c5e653a41eb7b2b36b305b9b15fce2cc8aafde9360bf6fbc23a6ecaeaf1feb163d57af1a743fd0ced66031dd3ba56f7bc00eead4b37fbde270fe8cef66b45fb4973704773a6f22e3af70787c0c14161aec582cf400b3c6afdef744e1f5ab679fdfb6ef))
(br 114
(pk 8 17 0x23791cbaeb166035841096245640dbf12d87cf295575c49ca759dd64a2cc07cc97929edd62729c4987d6732ba53b895c0e91a54e1f54c3b8280a2bee3e959293ef91624ced01828bdac7d43ad44e458cc490513eabdf96cac03b7489d54ac06faeb5ddf9ae7c40e91380d74598047f640e804c6152757a2b497d0279f1befcb476d700dc5b2631f1c47c56b77413c38dd026b6b8bc3d9b9da39c4fee76855b4583e09ca79bc0a2cfc1ab3a4d24e8b0f9beedf716c3e9d37eb9b)
(br 96
(pk 9 21 0xc18dc0378eea069ffed13a8319d3abd2745ab743818bf498c0137680df4ae9d5e37444e45834410459bb48166ad42e01389391626ff060dca677da117c440f59d6faeda088b3b455dc0916eb49320aa7422cb4ee75be8faeb9341d56cd0bc8bd235d0ec70181c64053e3ae757a0393fcec95e378f6c9e1d607b79bc6eb2392e272de2797bdf5cb89718d673a2012bd95a1b66451eb1d12e4f54c0786f14e27d21f56f2772eb3fb76c23addb373bfdf4b42abe9dedb2d8280ac395008cbe7ac9ceb1395c55278e30a700b664f2306e73bdfefa5a2da7c7acd0f82938780e1ceaa07482f7bfca7b386397804cbdaedd9df081a01cf98c356caa8132ab7cd57a64d2278004bf3579555b203b8aec0dceb3e913c0981ec995d31ce80cdd27aa6038f9a49b71a9c083880354e031e8b34de977ab887010ef8144ae91d85694e3e313c058465bf27282278f8ca7e2b39ca44fb164b85563eb7e777bc6bb619d9ebf3)
(pk 9 21 0x3df586a457b5aeeb3fdde8b01aa61f178f68a3a1feb3adfeb440917ee306b64bd9c062f9b0c740cec942cc8b0a29c4e459ed90541ebd903e77bf84c0f8093c4937098182f5781059adce5382f539acf62cdceef0089cdc29dde5b16614760ddec76570f6fe4bf58498aec024f26e6b0f9940a0e5370fc0f2e4bf1814d62f166febc7a457924aecd1db946b13a5016ce32d664bcb0767b0b4382f23d745e57f72e3e1339641350afd63d9ac280c12e6a0b3e2ac599047a6579407261670382bfb966301e68fe3a0023e0600e020ab50beff16609197f03f0b63a0335a4c2801690b0535f5a5d9f39d09042cd6e5ec84e3d1d96c143c4b8d69f75fb93e99c77a821575ce1f79c7b9f055d273586a577393d53db0a7d913e1625c13f5b9ca76becb9695ee09cc63e0fe07011398c2c5e5386a33cfb7efdf)))))
(br 114
(br 174
(pk 9 17 0x14e2ad2f92b057bc7d02b9f7db7057b8fd9ac24e13fa5262bc26d0c886c2e753c7eba177145ee77d25538684ec99f4276222c8a4159bce3f5d6dd90237d0f9c5695db1ed0e5a76acabe75668fdf4318ff9dc7f488cc3e8cb4ec8fd9b3e73a9e63738c616846c1e3fbbcd285274b0b76c8a98c9c43096bd0d913589277db3e53b46549be53b5ae9535ef5f4c856f713a4cc6d953ee812c54288bdedbd931886a785e8adb80e3555bbdedb0b8aec93b68f82704353dc19109c7ccdbc6653c43695646cb49d5ae9b5d3b8fa4cf70434b03b7a930d992276be8284e017dcfa4ea99da2f49a583d5a10da7dc7d7bb1ced54d2c8a513167a2518debd25b70667d1ceccd9add9066f47d0f99496c727619953e9ec196552a19bd1fd91eec30f815f78df7b4fe70adcea7b0c7e2183366f23ee5b95bdb37536d5b1eed9257b472d2ed1b2775b96ef7d29b2189fb7258364b3dbdcdfab23f6cf0e934a4a4c597bf654eff30b1dfa268a411900a6f0ce4c0ef09dd6ebd12cf61b7ba6f0ee90fb6efd63b0bdd9a1f9b01705e6f69c3eefd17ca3b0f8527eb)
(br 166
(br 105
(pk 9 16 0x871149050fb948d2c6a7829db120a924c6121f014fc3e768e3187a54f0f804ff76c6f8ce0ee8ce220f82bcb671a477e5c02ff348cf24aa62fe56149f91c62a12a094c5b0a480bb764113c60b24fa1408c8053eba2d70b1cd30253bd9149853df2d3849c2a7e6f3765b18a62b57fd0e323fbd233978d8e938198a697f1bcd7fa42a2c6680916817684393b76477f7dc66a9ea7408c89c679ca9b064f23061f8900843f71ee60c89f6e907c93f7238fd61b4110c1ee9e21e1bf5ee1d3b626de282b7c491dacc61b41360c595d081e5f22dca64126f3b48bacbe96e811f05cd78624c166f1e5564fa15459dbef8e876b0e28bacd794437bc5c5ae6ae809747dd28b09058dee6797bd9dc74c08d36e04b4fb845b347eb7216901df6c831bc9e338d86602f8766f7b1ed093da13b19f4805e5b3adee5cb50fa25f247e20b88ba4ba7b5a913a7091e9e363dccc53ccf76320643a3f277b0f911bf19ddb0ce93003267614f27238fe6f715d40b0dec7b00915b37)
(pk 9 16 0x7fb5d3e22f310cf700db57a4aa75840aaf6ddee1037e3af414737169a177beab0895ba8b2d5b2cd5eb6cf8cdb5224e1ced75e910118f9a3f6ce90fa65220a025a11ba547e654833a4e0da7d0e0332b9c62db98689328dbddaf53000d1b7bd3db374660554fba02dbb9c441e81ec93b68f8d71b11358222a3e1b87db508ad36a3f5ed4cd6370f91b79fac306f5c196fcd636d7d374c31913a2c17a297bdaa4c3ef322db0214f0afb910361f223d371946c9952a9047c6f3a19436b7799103abd009bbe95313bdcb789dee56a78f6e21ee4e9ef737ba33085ee76a4c663097a32dfb48a988ca8cff8849c36f9438cd3da5e5f761853e897d43199f4f621e43aa19ec667df708e86c667d2f5ee2719b0bdcde6e8b09c091ef6ad9271f9ce9d57c7eb7a99110dfe0f8158ce21bb063b978fdc7cfbe790424e361419887b2f363ab798c0a5e98f0cedcd39ced10c7c5ed9cedf72b6d5b))
(br 154
(pk 8 16 0x3ffe53647e213b9e6b76cf39da450af39cc4eda78b486e63ff7158be1394e456c886a79da3987dd6813b5672d50254c4c43094ab2a8ffdc04e3e067298d69dae71d62773a78fedf1205a2b5bdd0b6dfb6d2ded09ade07fc2e8b30dd6fd0e52b759adf4623b92237bea2c17659a6c80663a1bdc333fc39a5d0fe51087dcbadce8857bc33503eee6b71b2e57bde67949442ca43e448d9236f057b8e6b7211faf3735d639ee969f737b456b795516b703e9f14916fd2aeca57e55a4ff23ac664e1f14ff76cb0cf60fd6c5dfb8544ec761b3489adb2961fe76fc46f8ce2db353e3ab1c9ccae50f85a2db1c2a930ff3be49c10b1ffd0e283aa73af2393d96ffad91bd8e3569fce1327458ffdc284b10d16337ff64630fb9c7d0ff2ef7272bbd)
(br 162
(pk 8 16 0xbddbf2d2b6f78b7c49ee3b7ce17bc3e4e17ae244369d05e77c81114beb082ec8ca893b4c40be955e846de93b23e738b7f38b579a829331e77d22049b9402fb8a26a93f3b1cdc143eb66408f26b66e3b915f20308ff29d4b03b8196ca75edbf6449bdc7c1f4dc3eb77bcf743aa4e242e0a0e6bdf722426451195d5ee9c24ef7804507ddef3e405dbd605eead55b0b493853b48a1b3587dd95e8287b4397a3299cdc3a876db959e53e05ffc64bd0beaa1fdc293a590e1f26b355a78b43de826172f42e13e5da49fdc2805c37dddaf7f5912ff36c0740eaea4df58e1b7b619b98b5f9ced0966e29a07bd5bd4e9b8a6b94360643ae76fc84e2c1657a65e5c7ac24faa1b6938b1abce4eec186f0df70ab68b)
(br 178
(pk 9 16 0x13e6b458df7e9d046756c04e955a63093b47ed21159e845f8bd2a17e8b1bc0ca5452cd1faeeca580ebd68aac9f51638c956446044c597bac6e4fa4453db9737ed245030cbf414fbac729643e7b932193a4a9f191128aaca5ab2210d8dc8bfe323646e8de961b0145ad400d2c36e2b4ed08bac9d5274c08090998c04ceb294ab086c420f818453e1f9303f594f8dceba49fe6de087124765449c096f9649b94111648f26e70fdbc253d88e96c8449459936fc35c088b254cebad9e704e3a06b8b7e6f2616cdc5342b94015a51786534fa23a3788e94de82977a022ed1656d74bc1daeabba44381758ed018936b2b3d637810f90a61aac8274aef58df9b9286c6aeefadae1943a7b0ab61958de37d2033b607fc49f5865aeb6020d6b43615aa7b59c25bd59db6d75b03637d257c080c868b24daab501819f5a2c069f66e9037117b5b49aef38ca32d23d3d8f9c773b48be41e5cb4ea51fa5b7e1f296bdc289691ff5896bd7389610cafbd04eab486637ed2677a653a9bf09b4fcbfe2bcaad22d0552c858e80d28e1a8b0a1f27f7)
(pk 8 15 0x6915901b0a515a7c9d02ba92df81ff38f48294aa2c03ee8fcab403251987d3245b7e5b0e8edebd27108b7e06431316aab8c641f7e55a56477d28b36ceb473b445e90f88c08b507caacd204673175961d24e8ac01912d954ee290f8064f88a54afcac2b49fe6de7109902e3f2137be8cd3e968909d8e329f2221a035d1f0fa1f277fba3f2b084e45f38ebff76fbc03e453eb5748b09f9c13a522c2a597459916552bbd))))))
(br 106
(br 162
(br 115
(pk 8 16 0x365a4fe13bfc7f68857dde61b83dfef30f7fb7f2ea0c2af6afc7bb652c06e60c9e0e664daf6bbee192bf7d2c731f7fd743f9c3a0ff8fb35bd5314d0837c8848ebafac709c7ab79b9cedf89c9eafc3ebfb6b4ab27d5d1e9fc36f7f3bacbacf008b7e3a218489e6f0977427b7d4fdc017c89c6af39b3ba477d013d993f59b77c2c1d82da579eb0ec3f92c25bedab3f39fe598fe2786e025f3aa2cc144ef59c535ed6cb4cdeafc115cc27a5aa69438f416126927f74585)
(pk 8 17 0x3fcef6bfcae0fff7e6ffba0e8fbaf95c3edf00b9f64fb6eded610e7b782bf95f64fa6d3d017d2a7eb2be573e87c9bdfa2873aa587c5cfac50b06e47f33fadeac9ed1bd13ce26f01fdb0824b88b7c437f75a274828f79ec8ae9ced27bdf1ef3257dbf752c23819ef23f6ebd912c121f3dedfeb1137f49b40266a4f61eb0a120efa24f6c9b44bba89e7273b0c562baf73fad541e767bbc1135f2255f97912a7ba055fcfb7fdbcea7fab8a1b08f5fdb227a9dde0bedf2f26c8ab7c4379916377f0c5aaf3186f2f3471bbfb6430917432bfca443ca790fbddfe249606315d015a08be471bbcdfc0d8bc2ea754c4fbe890ee9077eedfc172bf59b41931b1e3cb642605df20909bbdb3fef6a2c3e25bda35098731a94e136afb87db261a0f1d9164feb3ddbeda4e1707))
(br 174
(br 96
(pk 8 17 0x7c197142ea767910c36dd59da47c3529cfbd724962709ea983e927b7f990150e0b27495a91443eb01c128b97320ae57679c195316e71ca213c2ad9e5cd4c61aab20b75a549c8a21b6ad8024b87d9a5af913c96a989fa9a04fc7ba573e96ca611d4e27368a71ca4e4727b18e5dbc960a710ede7da095c72c04964f0f04f54c4eb7dd2d4925bb2dae59447fb4aaaa669573a9ef1ab4b094effebb3829cae1e729b45fb2633644e12fd0c8a4725e01a13b693f97c1c0777d7cb3c9e6dd931b080ed2a986393c5e03dd738278ab3cb4073685d745e3687ec8f9b2287b23527b080fd673ab26d21fad6c306acbe44493d8eeb615bb4b18652955646ae70d55569055975ae9dd865109e19565d6775b80b90560f97273b)
(br 156
(pk 6 15 0x7792c3beb2d9ed5319a5559cd4d65b01f9e4e593b202c5617faa62ce7c6f97f0129cea322fd277041aa65789e393b7b9f4b60218b48f5decf53bfc2c3fcc42ec2a0e0eef61a485)
(br 90
(pk 8 14 0x16c39764eacd5d01c9cda01ea618db257abee5c9cf6a9c271d7aabaa73be9365863cdf47d6d5b1d87d2701ca73943948bb32ab680746f4b410aa1e6180eff4a3236bfcec2a9431dd2a7445ad53a9ab09d9385769113113a5779a46cb35a5f5fe655300e1a83ced86946cf64d927b6ad8779c4a26d59dca54c02eb0f009fb322ca375677284f54c6799046a4e1e765d2035865666f0f7bdeffa3de62ace3a13b4a5f5d39b945d53a3a9dfeba0118ef9a1c9d6f01f65f4ba61a35874a665f70760729ca683e98ec9dfceeb22ae817319af667322808025d6abe4c6c7d99393d2858e88c9952a96caf12bbc9e1f690afb24395dde30b7e5777e0ea71b43d1e64f3b60e7bf581727994af694a6a1d9ee9709385)
(pk 8 16 0x13e4e75a9cd60e8e3bd65b19a6a732c1987649c356d54c159a5f2a55688cf2e5a55384f53d2771de15c6baa0f9f6c59ebfc33cbeec89da2c34ae391f3941f5b3b0d97d36add04139a8ff1127669de1e1b2b9ac3bce6c9ded20f6221598ee6a75994ad98d3e1f3bc51d4ce17353bd0e6529f4a4e05fac2bf58f529ed86a70a7986af70fb970998c9d67368db5303b81c046300e804ed9e22fa87617ba5270f9eb54ee9de8a18d4ec754c4e09ca775a501da172ee88e5853dd7fc77da033adc09e4e013fcde7787c4f23bebc745b0fe017d7ba50fabcd463b0a0c95358779436132a1f1d5b8fd2938fa09fd66abbd29ec7ea7d9d98583d2794e0154c3faa6b6168749e378c80049cd5673f9dbf46d0a9fd6c195d557e587cb698b7e9fd85dfb3cfef))))
(pk 8 20 0xb1cb1d9be6eb2280e16fccc6560be1bb1c15d67581fccb7bccc66cdceb7ad8c776601cc61363a35a1e0e564e238282b2ff33f81402e5c8691dcc8601c8e09d0264aaba897584e1d876b5316a1adc4ec2b5151c6cd08bf7d9c0e4713fe4ac0324589c485f39438cac86b964b6fd27f00694ae23a0957c4a57de375888aaf3077a52a978284b03112cc16eb4727a827f04f2aef182bf7f2cfe3f8adcb83d847d9247a08be43d90108527731f9148ea980956524ea9aefc8fca70e3729b356463a5e72791fccff6c8f32701dced989490afec98de6b77bc0718366ff80b7d5659a1f0793fc8b5ac8352df2ec7f33193cacfef7014fa3bbbdb3159682412a033b82c56ac8a5b37bf64f77b54ecd54c2d1585fe415ee4e436d)))
(br 154
(br 86
(pk 8 20 0x9b5e80eb39da16a07816aa5166af575362707ffad80650f9bb33b66c724b5b5d1cf289394e04e8dfb315366ca95e0f35bfd537598eeb3664f275d4b5ea514ebacd5e89ccd1f9da97fbbe5e86cc858ffe870a9f6ba86453fde8c72bef406e68b23aa653b7c2de6b0723989590c1269d7f73dd92270ffbd3a80e09183cddd45ad4ba4e0eb6a338e81526f7abd3a07a621343387f5aba919d89f4661da2ff07a45988537a97ceb74f)
(pk 8 16 0x39d02271fb64ec8cf4f799ca7d312bc73d04f5ef364eef44b84e458971e938d6a4731b67e56c036fbf2342c30feff398c4354c0382c73832e714ec910dbe97af30198ce50307b3bd221b2787c9cecd90ea0710db213b9c7c8f7a056637b97fc0e2191c5eab24e45ae91f67e4c73db340fecb347a632710f7c07aa852cabcd9ad9819df0f5e98c9d024f5b2b3cc38c436c87db95592754d74c7f209d4145873a0471b1c9d745347fe6d911645053a85c8ecd46754c877a2f5cc730ed6a6385e75df327873bbd8aa70270bd9669883b276cf3be9da29d9a5b54d75d653418ccab994e4e14c56a175d229da1b395b389da10eca76a82ecce7ce4fdf4a0fa29b7a0310b349c771f85f54d74a7167c33654ebd1db3d3eeb66aeaa60facdd92bda13ab1d6877ce4e45dffd))
(pk 9 15 0x6195d8382e9e052740bacec057285de723f99cd6a0f6ddd9858af79920beadfce7385bd04dfb30bba735a8040ddd1ed758e628b5bd3bce95a785e0121ad81e6aa032740be84fd605fbe7dba32938d90e14e71f41d49bcd7407758e77d5cece70d89c45860cc1663276fd593b7ac21a2d6cace70220b228b4d5be73a272ce8bb7cc0b850724ef2ebd7385730eb550eb96228700722d35779c1c6d96380eeb033f95cc07cb89510d04e57321c0d9e68617cc9c8a4728299c075d08e448acf12a392df588ecc04eb11319385b0c39938fcae453123b64d91fb370f9cb8cfa367b27797bac21de7d79ae72de23b202ed0166519bdc6a074450e19994b9dcd2a17272cecf2a70bbe1b9e61bb041c377b643793477588b0089c618bb7f66166cbe4e6272d94e0e8b647343272294fe6458f329d0e5db6647eb6f8521a5))))))))

theorem close303 {c : ℕ → Bool} (hin : Inward c 3 false) (hc : Central c 3) (he : c 278 = false) (ha : Avoid c) (h128 : c 128 = true) : False := by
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
    simp [e128] at h128
  | true =>
    cases e129 : c 129 with
    | false =>
      cases e130 : c 130 with
      | false =>
        cases e138 : c 138 with
        | false =>
          cases e137 : c 137 with
          | false =>
            apply close_prescribed (l := case_3_0_3_4_0) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_4_0, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_4_0_closed
          | true =>
            apply close_prescribed (l := case_3_0_3_4_1) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_4_1, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_4_1_closed
        | true =>
          cases e137 : c 137 with
          | false =>
            have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 138 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 128 10 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 138 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 128 10 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
      | true =>
        cases e138 : c 138 with
        | false =>
          cases e137 : c 137 with
          | false =>
            apply close_prescribed (l := case_3_0_3_5_0) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_5_0, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_5_0_closed
          | true =>
            apply close_prescribed (l := case_3_0_3_5_1) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_5_1, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_5_1_closed
        | true =>
          cases e137 : c 137 with
          | false =>
            apply close_prescribed (l := case_3_0_3_5_2) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_5_2, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_5_2_closed
          | true =>
            apply close_prescribed (l := case_3_0_3_5_3) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_5_3, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_5_3_closed
    | true =>
      cases e130 : c 130 with
      | false =>
        cases e138 : c 138 with
        | false =>
          cases e137 : c 137 with
          | false =>
            apply close_prescribed (l := case_3_0_3_6_0) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_6_0, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_6_0_closed
          | true =>
            apply close_prescribed (l := case_3_0_3_6_1) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_6_1, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_6_1_closed
        | true =>
          cases e137 : c 137 with
          | false =>
            have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 138 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 128 10 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 138 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 128 10 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
      | true =>
        cases e138 : c 138 with
        | false =>
          cases e137 : c 137 with
          | false =>
            have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 128 1 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 128 1 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
        | true =>
          cases e137 : c 137 with
          | false =>
            have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 128 1 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 130 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 128 1 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro c h128 hIn hCenter he ha
  exact close303 hIn hCenter he ha h128
