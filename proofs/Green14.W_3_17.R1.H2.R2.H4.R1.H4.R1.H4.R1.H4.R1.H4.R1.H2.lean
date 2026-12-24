import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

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
    let t := advance (tiles g (low 279)) fuel s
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
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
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

private def cellTable : Nat := 0x400306000b26799d8001cc00374cdb35000d3332cc400144cbb2d0006b32aca19c64e0016500070322c8400292000986398d80036c001da000fa62989316c418c61cc7b0c6498580030c002d8c1b05000c48005fc001e600131000772fabe17e5ecbfaf460179302bc4002b2001725d9758005d40031cb9ae45d1712eeb81845be0016b000622dab6400302001a1000d62d2b440028cb3acc5a9652d6b24000da0004b000242c2b04003ca001e05795d2beae4003b600052569592b6ac40036cabaac589558006795454e000905495180052c0034a000e7000e9800764000a2001f8529498007a14851ca5a8d000ea28aa214c50e001d10002a282a04000b49fa7c5093d29a9e14e4eca7a745413980034c001389ba6c4e1352c69a4001ba00125000352629840028497a5c4c92d80022c0026495a550007f252944001bc93a4c4b125800614002a091a45000588002b92047c90a3c4911d2668e16e46e00161000552328c4002d08ba2d000c880041c0036489a24451118005b91043e001764390d22a8640019a000b90007a2128410a41e0007f0003c20a8240032881a0500050202804001c6001bd000268000f8fc3ee000463e8f9800114003d47b9ec3e0f5800180f43ce001c63c8f11fa78400250779dd00075800688ec3ac769d43f8e91fe7410639c859cd000a6800290e438e00187000721c2700e237e0015f0009b800210dc36c6e9b50007e800568d835c6c9ac378d58002b400134699a5000638003dc0038200059000eb800728cc32c66994338c9800200c831c6798c340c51a2624002f2000b4308c1186600d42fc7297c468bd8006640014c5d975000b18001bc000c60005f0003216a5a0b62ce001be2c8b116e5840027c5795c2e0ad172564002f6000b62a8a9156544002ae00135000e1800170a428e001b8288a1800218a027c5293c2989d8003009c26e0019d0004f1324c40012e0017c2589512e4a09a24c53925000c68003a400352001cd000e711a464000ae00043000ef8007cc003e04390d0001b8000c88420c4290422081112404003c6001dc1f87d0fe3e08a1ec458f42387911e3c0901de0015c1d8758003c400110398e50005d0e2384002e20007d0003b0da3640035c358d41b8690de3407419e00093000cb0ca324001a200127000410c2304002702f8bc1885d0c62e4002a6000ca1685980023400336000f8158550ae2a05814c2d8a419851122284001aa000bc1384d8004ec0032425895000c50922404c11e001670006708a2240020a001c50003a80013c000520001a0f83d8007e83c0ee001f7000f70721c03a0dc1f86d000fa800100340ce001e60c83106a180400bc2085d000348001c02c0ac16854108298002382809e000a8098250861204608e00095000a7042104001900f83d000aa8005101c06c0e835000978006c40036a00067000e402a0a01604c0b824060118001ec003540781c0400d8004f40028005814030098002fc001b00380c020050320202200c278042f001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

def case_4_0_1_1_0 : List (Nat × Bool) := [(128, true), (129, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (149, false), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_1_1_0_closed :
    ClosedState 279 (0x198100000000000000000000000000000000, 0x4000000000000000000000000000000060e64200000000000000000000000000000000) :=
(br 153
(br 162
(br 113
(br 114
(pk 8 14 0x1eefa398e7ac6f3dfec33a46e09bee7da2b9baf044297e1773350987e093b17ed22e0bb7b984e088ea6318da9a46e479bc450ddd92f91ace5f914b634d140bc7730edad83d8dea27ac06e919d0ac540ce9d6375af64104ad16b180daebadd71f0379947c33a5672689063d6a5288daef67d1057428902e4e7d23e22a3f0a25aaec33b4859cf1da46cf8569cd0371b82d2de62af59e33b4eb348d842c1b09156431b79db3f5997309c242c89dec24343d84e93b85036c7e5824c636833de9db4be9275adef)
(br 122
(pk 9 15 0x338cd19145c08a6d2f4dc5c114da6ed61c87f216777c784d77984ef8f72cef3bfc44dda848b897b18d61ddf23d65182e13de5598b1957ee049904a4a2855171236b0e43f976d53c95623ccaa868ab91876c4fd762550661c9613040b89b8976191bd98ef51353787d6d44c856b1a72f49258cfd7a41118d6f21a22bce9985d8bf123ef97892d6f2ef45360993db48def58f6c447a5e6d9e9604b1792f523d7a42a97bac34ce271a1904f780959c2fa9f6779289caa1331c79f6cf093bcd3bfd45c18d233213363bf62e3b5873b63b651b36b794d883b378b990991a69b15d755f20dcc7479dc390a7961b5cb24f78de33b19a6c547aa82c8374b4cc2bd0670b984331e9a26e0d084c85972d1edfdb3486ed324c8dec91923c7246bd1b8d13d6fe19eef43b54cfed96ef7919e515c6c1204d563444604bd9d3bc7ca2bbae3f8abe213de1b8a8cf3252de290fef1e3dfcbb2c2cfcd049a59ef74dcd36d0d58ff3ea7933da5238ae6978a47de1a2e5bb3d9f0faf646a1ddf61c721dde8a25f8a18fc7bc1ba3476c77f871eef6c6460904c386c3706b1588632af884f7f6f5ad)
(br 102
(br 96
(pk 8 14 0xf747d8a4386d10e8fb197e53d0fe5f86d8779971a46d065ee36c3a09a7e6c21f4d71ecab0a8a90a6b8ff8f9e99bb1e1d0a73bd69806cbc2a4bcdb1f158c69aa806e962997b1af1f04acffb8dbd2c975c7b036b1f498f7b1f0371fd22c3e50fa612f8f551a5ecc38a2512f7b0972f24c7e462d9cccf09870bf2ca5f1f3609954130e62a49694bdef17b604ec2853da2c68469f49278924ca3fa4cdd8f7a1a488f3c47af58f2f25e511a1f4d84938a18cc96124c7c8a6fbcf718e5931ec264b7f7d237)
(br 89
(pk 8 13 0xbd59c371d9b5eb4ace09b2e91e3b50de1c397a4d57a0daf70aeeda479e02a2febde124daf4378a28ec249ef17abf19cbd629a78e3b35370eef828f2fbc373bc9c3548cd86e920799ccb186f19f4c095db8f4be2aa9a57ad3248efd2d346ac8d30d5e99c3386f19fb77ac5828690d13523c5b09db0c2c76f3d0fd2638dc9c1bac8ce65ec0533f5924b7863a4b9691e917e0a6925972c5851d6466c77e52afc937b1f246126478e02a72c21bded893238d13)
(br 82
(pk 8 11 0x1ee7b28c8a64c7cd0da6d4d3426450a88a673c133dcf7a40871ddfaa79abf18b4a3db144a7e18fdb8706d6163a318ccdaf6efbd1d8d766e784ddd98ba63ccd36bf23f3f3e3d89c269cd779f4a122e1a6c38af72c2ef269b31cc7edde94647914a3c7a2323d9b9f0a35f26d87c73c258cea2378a6e669da3cdf9f1ee615e84259f35a4a3338f9e88a849ec3d895673f72c7b9ec2c59c4d4bb08d2b39357ab74922e387bbb1b4788b8f4460c99c26f7a5cf0646709a6e3df4b34f7229bcce3e7b23)
(pk 8 13 0x12d1f091db22a0934bf2e09b0e6c4d33236a2fc3297a5d542419da466deb817af5c45c957a8eaf61342e61d2a9a5e331e3186d975e8f70db2ed61d671ec97a9b48dcd228ee103c6762af4c217af5c30af51e33e7f787b0d7a9d82107f6ef4319614d874106507a5dc206854f7faef7231310e263bcbec677bca1514d297bd8c904da6a608a979b4b3b7a4670f25e4bccf4536d2161f54526898b961779ec361db126cf7eede3cbc8777f1f0874919fb6277a21c872698431985d91f2f47b26e2984d20a888f1c4d62a9a6b9248af68713c1d48f897e6b4bb10ec626188f142ad36784526984d36977e438ee5830bb1344c5e3c0f4bc43c7c8a6c979df84bca70f1f3bd171c24bd92f19c930e27238d))))
(pk 8 11 0x871db540da640a6f612e90a74356fe31cb2f775dbc7331cfc8f23e9d094d7e7343bc413733563d0f8a9446f13dc271f851246d3f8ff4ce67f1b47eefc5a172c47bbdd9fc8d2f898331ef71fdd777fd8baa82abb3f8fe37def7170987f3d93748feeba345504d1ebf416f23684a64e2f5fc697b854731fbbf1fa71e3568d04fa7bec22f7f63e478f18d135e89bbbe166925ed2ecc57d58e0f78ab1f4869611e3563df78681ba6638d98eb74eacde3cef3d85c3716844a778ef17cd18adb58fea47d1a47de2eb9a51fef0d6aad))))
(br 109
(br 173
(br 98
(pk 7 12 0x49215fc8d3fa281a5bc2af807c684b190bea090fed72fcaa5a13d77e97955ae598d85790d18cbfc7fa0d96c9c0948c36ac7a834230340d91809978696e4e342d9984f1b1970a340904f6ef48d9186eb21)
(pk 9 16 0x7ab20a33749360f06cd4841c8d5af326478438e1b584426bdb07a17090e3fac8f5836cb66e26e2c237acd61be335336586bad05563533c76b871b56586baf1c846ac72d1699bcfe8c645482957fab3492e10cde43d6705bc1bc6c1afd08eac1592585f19aa4b1529b07b18fd85296c2f20f262cd248a270de6d66bf049469b59c8fd4efc185c69a81d675bfe15c9796466fad271e6a6b1988fd66acb06f5a4cd71dae12f6acb123d6f38e42385914b4cde7f407718455a0dacc6d468d710532b521bd91eb2340dc16c28d6301bc61b4be356bc8371a03765691ad717a36b76111a1a32cca43f6da90eb931aaae2d845b0acfac6b71d84d50b76c2d6b199a48edde9689259c8f5bb1dae5e8d90c8cb086d1ec61ae598d5a0dc2a1c3659ec21c6e5a1434875c99ac0708d1ae3f2ff88c35524218216485fcb42cfbf0850fdba508e6f2d271641dc7e4be38cd9c62afc6079dfb5820e664397e0f71bdc3b7610759cbd598ccb40e2c2ab36873792f5990f6c3571bdc1c3084236538d91a48615eacc0e43f6c07de969382167a4c8dff5e9))
(br 155
(pk 8 15 0x14cb47fef2f45e86bde141aefefae5a1a318d723bf96c29b7700d5a8fd2bd7b80d977b99ef75aec8d3f8a57f18e36f4564bfcb88aa1d47b8954b1eb4deb09659cc62ce4b17ee3039b8d1dc7bad7c69fb348683ff75a16e90fef3a47fbd0d07ed531fbe383f6207ebf0398dd71dbd663e35a2d1241c2dcf7db1c68d72fe5cb51fac66e79129841c59add8a1ceff6470dfeb35d98dfd2e79db24824b7f4acdebd729492f32b8a563bb7ad9b93debf9b12ffb2571af1d1f7a47366b1dfed1fee0dbdd1f4a7bbfc18c939adf9b4797bdbd79e3d9307bacfc64bc2b8617bb19e5de0c7de25c61a1c6b398d5713c116731f79b6a827bd692d87738d26f4e3d21af73f5cda82038166336b40dc13bfd8ebb8ccd1f924e312f3567cfd63d33)
(br 179
(pk 8 12 0x613300eef793304e24ace02ccc63266daa01a360f271a03ad0d7773c63cb564ee13acf26796c54d516793f23df8b0b564897c915dde212d0a6ac9a50694fcb2ce2cb7fefcf112f99307027094d868b427d414e5cb45eadc8e532d27f26b5601d7e37f9248b4e591e368de0eb3de9714cb09bf59d59287cdc5856743a5c3653c73373782137dee0ea3aeef5a35cd46bbaf2e4e0da1cc71b2149126c323d6fe19882660d41d8c99b2143da14497e3151083a1436215fb106c2106846bff23c9aaff5c9bf875fc85fba73fbaeef9304b599ad3f)
(pk 9 12 0x13eb1deb4ff1ec98cc584d7d67b9ac98d6f26e8433790cdaddb7a59de070da3ceda62466dbf5b8cd4119b0119bef35c6f699aeb9335f97f0ef7ffb77085164aa11bff92fb5814cd41d89a6f75ead0d4daf40963f63d0d66b8f7a79428b253d30d5dfefc119b7f93049aa6f330209b6f33104b4dc9b5417e12c7ec62294844bf2dfa6796bbd7f02cfc63e98de8e0e1778789c369bbb08d91eb3be4c66d435d63342bc863c6e9887108f4d693199b6a9788cef34cd90eb4fb6b1ebb88dd6ef0db65ee1e0f4933bbcc6cae1eeb75a4c36ef3327cd1bcec6ba4c63b199b50cdc6936381e99b5c461c6631da5b53304b332d639379cd0b58cbe24c7bf6ef0417aebbbd68bd35d606f5b5123d9304969a842fd896b351e809fb351ebbf1ec75de5b7a667f2f))))
(br 105
(br 124
(pk 8 18 0x123ffed534bc17e7fefa41b8a85c1ec9a65fc1ed7afe26b1990f6b3fbd4c18c9a65aee5451a81959fddb30e01d672a8aad70d61d58c631970e070955fbace55e50d3cab385362a5b94f58d88e8bd137f76959c19215bb15ee19f95abdb7e33d3db5ccf3dc6daf2a29feb0f75bace7fa98f7a418d664ab3fd4fc8092d9a9fa3d7e7b85fbb81bde91eac7a98677d229a58e979e0c9064be9dc3a319f46a8af6d725e0cec63f3b914343f26914c6ec4eb33)
(pk 9 16 0x19d2522a08ef798204934cd4c7ba5eff87452a6324133f534b6919d7c33c8f5820b4f1878c62ed4414b1145c9c634122891144569cf40926997b92f451040e4d3353362a696338677b0cfdec7accc20f90c756f283264e1af041771f95f06bf1c10244f05b20df044b1f78587258245f2662f8827b2de59220aa633b4904c9af7891e609399bb6a80a78e3757260f60729e9034cfe4323598f0f53bd0c7d6030b937ca2b81af8e9b8de79629e390eb037b33a419ed5c989b914c76a66c263415b3ae1c137457047a4cf9364e3bc8dfc3b9fa841eeafd42425d27baf4ecce0ba09a4379f42771fd07c81f9ecff7a18cff0f9ed2eb87fd2451bbbf593a46b47db3c7e8a3df3cce12f82d47ebecbf6bc6f21a9972f3dea61b411165e7b8d936a66401ec24d79f733eb5f019e36a1fe33c6d4cebe190c67d26fb99f5c8c41096bf2f1ee779e676a1d3d9e6f4bd3b1d827b6d65e1ee9b9e67d6663d))
(br 101
(br 107
(pk 8 12 0x1df8f3f637984d83602e7fdc1df266fefb63c9ccd9a86c931e6bd76f37b99a9dfbb2fdff80cd95db6a3b3ffdff99c0f5ee5b698d958f71b7ffd85aee1b7f95fa9d9ac2c3863360d21ce6429ae75d1e05f7002dcc0a319bdd706b8165eb3e98729d998142169bdc6c7ad75866216ae4c358146cb7dc6b10e85d65a561535cce7c30834936bb37b8ab1996c576b4390e43eb1a834cc0bfe67cf1a61b2de7eb1ccc4b5e62b9563bd68316eb27a1)
(br 114
(pk 9 13 0x3fdee36f20146cabf9cd3b8f60dd5cb6d7e47fd7ae04ddd936af9b6a9571ae7b66946360f0ad7ae48daae696de0e6fdab9b2aeec59c029cd6c4e039ea053bab9579183bc5daa6c7bbbf092decf17733dc6c7b07ecc9ee361b4b0f76f159b2f71be333f617cd961108d8f5a839f18161b09bbbb087b0932056bac109d8d80aef6b239786da5ef70e5eb37aafe46b98c0ed63db7fd708224edeb6a038d60846359385d25c62ae9a26c101cf63dbde0aaf92905e44d038144bc840f02bda3a8426f05c1f6103c0a7567320d83ced3732ca7a1ef5e38826dbd672ae6f08c18c3d3732c6c369790b50db3c9197ec61dacd5f8d2c8f1ec75c7ad2355ddc4cf24dc053fcff1769bb34e5e3f5ea64ec32f2b3070057d0cc579118f532f3d57194df71e412d66a9bbb35bdcd4240a17faddb38cd6579e261a67)
(br 115
(pk 8 12 0xcfc94cf4b3b8de21dddd764beecf73014b42da14b3f9dc05d0efe77ab2850e9aebe9875e1c2d4395e7a46157fefe877bfd8e63f9cc5cd71fd7ede16b9824d6ac2fdcfcd09b28473cf24ccd35126e373fb871ae5b23f7056930482bf7ee3d24cf5478a37301409ff7ffb8748c2dcfa136640a9dc773b62db29aa468de6d285e40564ceee6926c0548f5bf733d4291878b4aa7b9ee1d4291b29427bc3a466d990d97e7eb1dea3fafe3d9f928992334dfff62cc673dfef2ec59bcbb1929237a9b6ca190f598989184ead43a61a014b4552dcf125efe461545b279e919964bee67)
(pk 9 13 0x10a08caa8d008dffec6702346a089afc2fffcb71bff6ae03c386a99134379dd5cc84dfc760d33f1b967f957355bc43bf84ff4356af6d00772eaff5c1fff6137f5fa09fb5708c5cc71df190e9204eacc77d731c6f0983acedc26f4462cff5ddb96098f614762fac2ce5f9b0cf09a6e5587b855670736643bab80344ced3717cf339580736ef3ec478b89afddc6f038cabf08d2ffebb78b0c14681e15cb036731dfd991d99c0713ab8bf913716d1f9f04ddbc19070be7dccd8362e1340e6cc92f3501c2f9f4b0b34ddfe2e67761373e0bd2beb84b17e31f5c1da81e0ba94c28f8d1316632f70b8f7339ee6a66c23b854dde435327602c77979b1eeb5f0266dee0c3224ac36ee0acef0a09c9c380e8421ddf420cee19698b67643fbe7cef9784f5ad019dca53bdde4c779352c2ce92138700577b5c69bbdaefaf0eb75c7867c2959dc7793471deb476967706f3bab89bafbc36a17dc3bf91a25d09ddad0e23f5bb3bd6cbcff4786e67a3ddeb4abbb049215fec24d872f876b4033bb5b2bff79b320b3a6e4b1ad421a8f7f7b157776b5f12cfae7f1eafb679d888ccace08c36f77e9db587131727))))
(br 115
(pk 8 13 0x1247e642d5f8eff4c2b17e87732df7164cf21e3dfe6ff73233ffcb70ee1d4305d303d3f1c6b4053df97c7bffee671db62f27713551566b9ccbd72c866b38e35bee21cacee2fd422ceb6bdf48cda65ccf71e9f878bebd5f93d69423d23f71b57aee261ea7e779eedb480e3f309aadaf7d2a167db8b4014ec7e611dc4f48a352984279e09d08699dec2f5bf2c992fc6fdde237bd24b23f1242b79273c96bbcefd386c5a56a500708fdf937cd84ce93fc679aff8252690ea182e9aa81fe90d41465ecce1a8c540e73492348d14f1cc76b5726c54a2c8b2b424d71263c272c8930a85e3fc446c991ab424d78706d246b99e46ee09cefcb3a46f02346c7f0b0d84fa45f89c652a89c2346c7a6f9137f)
(br 123
(pk 7 12 0xa3059e5e49130ecb7483d1dfbf31cbcb0b8c07d85a89c1d61dd5c1b699792f03ce6d68ea6c6aabbbb0998231865a8eeae67ef0334bec25fc11c66b4b354c84b327d26e92ae6311ac61a6776be7f)
(br 111
(br 89
(pk 9 14 0x779b19eef07bb3c98c3ed37d9ef361b8b968877782bef0a64d03f31c2358dddeb4788df930ae12c38d7e407de136b344b0e1e2e088c37e4237bf42e3730b11e21c73b02bf2c2ed5030287bd990190e0281eb3581f780c56770acd701f7c7c708ef4dd9aecd9bc6f37e0656ab397bcdfe9e4ee06792b21c4a4d3633ace51aa6fc0c3fbe3c5c7a9b2ac36151dfb5c85fdb706fbe3d6d5f488723cb4c88fb26c75cca0de420d7fbae66f430bd27e0d836f5fe11e5b9e6c0dddeb42e05cc2def48423358eefd79e0dbd32550b6ddf6778b6dc6b79ef8f1370ff1726a6fadd9b08f2d37adff9f57a98d83cdfade47734f99303e940f0f61537c7e0ea3bc708360ff28e1b0d964663ca56f35a94345c0f3661c0541e6c37b3e469d33487965ee3476e948f1af0eee32c1a13ae947c995847d357e42306cc60f1db1bb86f40f5b513)
(pk 8 13 0x157d26619b541bad820cd8cf719d6069bf030b99cf06567f702a34638c6fdcd1bada98691266f2084c867ee6b50ec9e4bd7beb3499fbf3c8cdaa053f14b0a31b657a21fb606d32f4914a8d35a5926a50f6cbdf5996320a35815ccb581c78c51c6615490d53382b3887930de67040c231240c19bdc0f1763d612c59c96d53382d44c498ac83e40d77131e61429a498d042a4b3b899da395303d42cf21de63d6118bcb544c49028b87ea9a708f27ea9baeb5547d8379f62e640617d26655e34d9e424198fd60c925ae120d96f17f21679799a6f069912d53377045ec14aa6967863cd125d266b589298c5f3cdd5c695ee799e4dda4d8332dd247e7815ccd4c69337914233b26c8550b4ad0ff2bc5466d2053fef))
(pk 8 14 0x6d5a6a88a90a760f5ab561c1ab19b025a7155bde7b348aad27b591a50ef6629bf32d98e121c6ff2023d965695f887d306b3c55ff33bf83b3224d41b6a9cd8ccfd904bc8ded6ef006652f1b48f4bcb6d75359036aa6d2b20863da56daf1dcc97b4ca9fb9f6762410f6f5865eed47af6663fc5bb255b9ed38aa842997e872d066e6d8adf88f82fbf63d673285b2d7e5fc42ffa3d9ea135087ff67c29aa845a6badbf03d47865a6f7328cee5eb0f5856b87792bf7e33e14a1f2d5550481c330934c2fa856d5422fcbd34af714d2bd47e797a30a3cbf03fbace03addaeb1a4a62fcf775da6f51eb3837e65ef7a1eb5d62151f0e33ef429b94d78fd6562f467d68f697b99fbf154ef3310b0e09d28f2b6abd814331bc39f97619feb0a3d555f))))))))
(br 154
(br 107
(pk 7 12 0x30d425722b031986f0cd8c8f7da290b3ee66c36b7d35ef9013517a6a04aae456fe0728ff7362b057eb7b9f2f5a4ceb401a8dad0887bd5b99c249384e550669518973fce10a3c47e551e5b808ce1a874c1980f3fd8d7033905fc792f7dc7ef4328fa5e45366641154261c87a32b6a3d)
(pk 9 15 0x1748c663704a1b8cf481b022385aa1724817f8b7233076cc855a609fa194f69a1e76a003e5fc669ed206c6af3a29999ab8726f02459e46acd8bd26c691965813bf838fcf891c58336e03c735d2370732b815b8cdf4832330395fc3ce67349a8b77b692d35338f535d24e0374a3ff5ce42e6936c7025b17577a0de3357451be2cd2350b6ca19a3c8f017332de868a22c4b9f360ca5c23519e22c2ef3237571710748334d570b39ad24ba8d16156f08b5735363fdee6a8a2aa0c59912f38fa27e9845154ca6ee75bfd905082b1a3e6c7d946ab978ecb998206bf19c9b0bc31c69b8d994502e5e93dfebf972299da8f57c4b81c1003996f2dd5c8237d5c0a2806bf1b346bf38f60caff606417fd6f45ab998fb2f5f6fe9e4fb234a0aafce22b8f5a41145c9eafea22e46270173317a73e20aafce8ae0dbfb9d7a4e1144e36fe228f448ef8b228eb938bb164521cbf57363fcce55d06185f19abfef388a8ae3d176a20ad06919fed6557731a4ceabf396f781273738e7338dfefd8368641323d73b50cb9c0cb9feb79ad5d1439e71b2d8b332b))
(br 158
(br 157
(pk 8 12 0x3c8e6248992b996c7cf328a2dd2fc53f0c7131fad82581d145a7e8e3f41c4fcc7c16f59e51cfc0a16dfa35a49fdfbe44c832e2796c0dc99676eff8a1ce5e7f0ffe53d1cfe1f1ce5a5b27e78793606cacbc3bcfe4d6fe4d0fe380b5602a6f02b563f7ff29e8e0af63413207bf833fa5a4703c6dfeac7eada5e938e16ad9265a16d6eb7b2dcd6b43107fa47ab6580f278346c157f16d247f1fc5cb75f91327)
(br 172
(pk 9 15 0xfedf939c91f13a2c114fe5dcb9da9680e1e83d48c13b5e5cd2f6658a48e2c77ecd07b1426c2f38cd8b6286387cab8fb7e6edf580e2dd688fd58aa8b3f477203d03b9439f8a9974df9ecfd16d74787ca50fe873d9387f15eae4c6b8c83753628709165ae6dc15c50ae8b8501438442d2add9222d6b9f509aefcd24f0e13143d6bb502a13a2d344daede2974d38ab23647d2324717e1116c6550b62c7ef634f84a9b48fcfe6e3edfdbeb2a6192da310e7850eb45d4702b949b9cfc63a3915c4f265b5609b9c91a5dea0513d74b6725196dea052d85bc22e9f816ac38472b42daf31cb7c36fad965339c26c589f590f89d1c1eb5013ab27168238fc98efe70f6ef2d2710f9edcb2d8bd643e276b6a47c8b728e08f564e8fc9e380e13e3e8bd61708fd5c3e8e00f538fc9cafe21cb0b3c772cc732d6c586bb94a8b0c2d2c8f585305cb4c732ca7160a67f0fa3845e70bfab87c2d969f98e5b992da2c5793731fc67229de7e3d92fac1fcb5593a5a78e31d691c4eac3f9530bb1ae9153c5585cc9ef487aad494f5354ae2e6fbc9d2306cff467b12cc7acc518a6332fe34f1c16714a6871eb9d5463e92daebd9f92e31dfc268e4f0f83)
(br 107
(pk 9 14 0x9e27b990f8f6541a20a3d6a4bc87c32bae72a5b08b978f666547bd3e43e8c8665e54b63984da06614bbdb9f4e38efdce0e78fcf530b2ffa4095cdce5a6b8d7ff39e5ccc7e2879d2c535ef11eb223a4c591673b59ca1f33468b6a1fe1f459caea0a8e2a6df8626166fcc8bf1535bc7b7e61c563035e45796e3c7eca836bd7124c2ca31d1e4f2f1471e0930e85312706d4728ae03273c9e5bf4f3ccbd1d1439daefd8f1e64c251fc5ad6a32db18fd301dfa51c7b510faaca617e072996f9478f9b2ad0f8bff27269b143de9b1547162a9a632c59334c475587c2ee2b4f584a316ea3c5e3835c791d8e2c8a6dcc3522eb35c784151f4f698b348d992dc8e5947e294c552c8658b5662bd8f746090123f5c5b98fd931a5644ac531414e3e6d1fcbf86c313939d1927e74c0dcf8c42c997fc5e76f)
(pk 9 14 0x13e1732f9cc50cb162b8257368f16e4128498b6949e2aafcee60dc5827368e22805ccca89ffafe4f57f21df2e8b8f1162949225a9c7c7c322ce824aee6df279a981c7bf939e4f23cbfc7d4e3f5711f23fe546fe3cfa9e413e2349035fd2f8f4507ff3ea23fa52f3496c863e2f4c13c78fe451384e9733561ca2d18e74911e92cab648c33743fc8e3e60ae323fcb9de878f12843bbd8e3c5e2da8b0995d1a5617f9184db1e6a1bf8f0926fce64d8f5b9858c66c786fd675842a4799bb178a63a3c137d5685cd40d2c3e63c9c21d6ce524fe23c8f2735873932f28a2d0d78f7a86aac0723c1afe45f24ab1c5a075d76e3ea71f0e52be432d3d2f3cd7db882e3b520aa9936b3721f39b5c2c24f1a023fa1ce74a6a1531c87a54a9aec98f8b1317092432cad4c5b7067d48be70d3172303917ce4596c91accc898d309c58d491acc4cc832d32e3991e2bfe394c04e2f141309abb178a1512377e2e909cc752c582e43e6594dfdce663c1913072c9c8b5709bf88f7f07f4d8bc51a62c8a22c7c72c0e457f13c71fdcf919f3cb96170c8ed855a46577149c217a567e3e2c09990e5ff1425f8e8fc58b91b9b7eb))))
(br 174
(br 122
(br 113
(pk 9 15 0xdb499348dd9e48d9e48f5a1c19cf64a2e673858f72ca6ecf0ae28e4de054efd37463ee1c998499f919919e919924a282e136c2ef7b8d8bb15ca1e460177799cdec591b93376d51ad14d6871dfad0f23ba3134b5c1b91e43af1c62d623dd371a2a877a60def58a054dc1441873924624066d22c98e1efb08861cefab3917123b088f48cdb192347b15d70828dd8a0dbd1ec87b0c8f1f5997f1ad063d230d6ca64d6626dfc1ca08b9b12f23a9dfa6e36c374822c8cc9ad9613466bdd62298c8c34ce5b99647868c4da386c648a621b4383687d2338e2fd8a8c92f3381efec7ac841dbfae25886418ec3c2ddb0a9ff5e2898154cfbc3b480d7b8db290487cf321b67bfb48b88f1b7bc398eb09b0e439e3dfac33cf33887778ba8c21d977bac4f9c998dc0cc7a08b84de1c33ec29b9fa1a2eaa4139332c24902e9bc384de3d8ebc5e7)
(br 101
(pk 9 16 0x159265d5a8c361ebfd9e0f5371704de8cdb3c1a7384703b5c66050da1df6ff1eb2a5e2ae6c4e190e1fb0eec7d836b09029387a2aeec02fd87a67835fe370ccc727b9eecbfb2d86c379c76367b8d86c7bce085c80aef3397a49a636439ecd7df57157fd05e3c8e9e1b1310e6c871a6658f59f569e138ae51a1dac2e09e1ae5a1d9427cefe0722fde8776439cbbf9c050e50f463943bfc31a6e73de779c97ec22e6c8723c13172712f02999087f4dcf6ef32e3d0e438b830fe2fac8f3f51fee1fa92174dc019bd74dccb8f360389f8fcfe723d238ae4133c5d7f3e1f6edb2c19f79ca1c7da485f85a6fce198146e35a6892824d721344df77fc3989cf384d17134d782be67934a305fdfc3c571e990fd876b8485c8703426d312179181e9d8be7946070af779e518c84eae2ebed66b678c9ac4c069ee65db54ff7d9479e3dd75edd71c6739e13492d731eb320528df63d33093ee065d81ae58b8c63303819cd1e789b817f7fb87035de26c3ebe73380c1206c41e91e070f5ae130e16d3e7b07b0e739e0056b84a1f940283d874906702bdeb3f)
(pk 9 14 0x67762e0652c24c51382072cc84c14bc670c6676abbef333f80d1082a555589866558c957e32f57b132ec690e06ff60defe782678191e01f79ec5eae1b826bbc5d46648e11e8d5605fbc4ddfa47a337574f1acf124869240cfd4dc5fbc23d658e421bbd990422e1b82ab0335e6f211befabe904dd62eab0631917d6470d07b43deeb21137f270a374e65fc3ff7e9029c9b11305c78ffa467faaae8fe760abdd18475551925888702b9c5dcf493f9748419ddd2190e7438b814ff9ed21fde678ae1b0e448147d43b179c331ae5e3380e3599fdf9aaedfb866126288429998057bd03eb324386594cc6c5064924cfaee815ec0bee5c545739fae3d18b0e73ce39dae0cffe3987121cb6ba1f58155443c144390990184637e08f140a6c58c3177b1994390f83d870355a3037fa4858a33997b7f3f)))
(br 114
(br 110
(pk 7 11 0x4119c8a8f88a01e6737a29d458740f1fd66933dacce248920ceb339d4574545e4a391d0e8753e06728a7dc7cfc5d97831d8493047e6408a276f82641bccc18b22c6748dc02e649e09f46f085ace9e06e36de1cb26e630df06145f3cca2d5c2eeb0d35de974644f13daeba06b5ce5a29d99170959c23286dd0c61e668d179e67ef)
(pk 9 13 0x8b7b1ec9c4dc95aba2821270c86aaf92957368a0d83557498fb1409b925cb1908de378b17ac1b0d90b45abb157c32d21933882ab914d855d1595a46e65a4c63386708c4f146ca6769e3cfef2aec51910b114c9178a6c22b2a2c9ed233e7eb1a6082166609f7bc1b69c325a2b14157456532675f7648d57628ef691bb15bc62c151b8c4f07b48cee419cc68a114ce0e22a2c9ed233f78be786b8f64f04aba288abe2608b82e725105c8a37d94e3e7e02f16450a80ce4fc8fe9ef006e0af04c87e33ccf7c584f14085e983de05f17af327799abe9e396c917dde9ba8dbd16ae6daa0652d14975199c0f4b8af42934ca28453d993391fbd114deb17ac54bdec42df71f3dd1f228e6f59ed53f1c6076b92c06e5ec582e332c67d85fdc2143a4d1751eb0c68525d849b04c8cf47bfcc9b4506f8c8588a3fa38faf8f428d2dacce5e80feefa12f738aa33f033cb9ce4a2f44c33beb8f5833a1b1758e44bc85ee1e92fc5d77a036995d4b33431cc2cc98e8775afaf3cfdec38c0ece133b1c95ce3330dafac719907cf451571a4fbc62464abb7adcb63bd06493460c83e8cbaf649633ee799c1c7577bcf450f7a4cf727fde05))
(br 118
(pk 9 15 0x1ae17e71fd048d3fc587f1fb7b5f581fcbb923e7f026cf1ecfd1c9eac07ef6c6828b72c3f3f897c5636b8c5bd0f6af5e3d64896870c6236f62ca7a014fe9e978c9b9c23f98ddcbaf426dfac0ced32eed1a13a8c0ae7c9433a08554b39dcc5af84576f7f019f5bb6f653d0d7d6133840ae73f00f04fe8b47c36c5014fc4b92e1ee8caa3d3f03b5e1c9607e7f7b18afe37172e4583f3f9901c3053df9b62f3ec5bd0658a7e3dd78e3f8ea085cc7870e9ceaa82be4e1038570882e7c6d8b3871c25b4c68fcaf5b8af4b4d095db7f6fd71e530c947bcf33d185844e0956aa0c62ebdd6fe4e0484da47fcfab2f4137f31eb2fc7c639968e099478f7a1fc3aec77f371e693f84ef758abb08366467a306e34ba27ac873941e7c9482390bd1aad7e2fc463047c944d545e92c242535f5bf99e43f397a197be7bd855becf63d33d567bc71b8562bf9f8cf0b0afb5991e827ccaf81c5857f4f3c134b5bf8cf1701972f9c3d3fe7d1becce062857dc4f63415aa6c094d8bd978ee2f38f6979f7ee8717f8a278c9b1e9fcb83)
(br 110
(br 90
(pk 7 13 0x4bce9cc7de2cefe8708726e4aaa69194a832d79f36cf4de3dfabd035dfc92633255cfb2fbc9c62db8beef0bb15ae1f9fc19a33387e2ffb8ce972c64acf3386342cfe1cef18f2521c74fc1ae11a8cc92f7b9fb4afc103ae589f0e85eb9705b7d9af0e720dfbf25004667251fc384799cf84a17ef39362165b05c8f5b324b9de3ab38fd3c67cf45)
(pk 9 15 0x18b2ed787c943161dae7e21d1f0fee59af2f17ac0fec51fac90fb7a0785d64133d051f1557f8c45c7dc88fd192e7f3142c4d8bd6cb298bd02fdfc2c0f928ef1d268d8b87a1b06deeb0ef03bb176b019fbc362ba3e0cf15ce68cbd26c5b5f3c8fa2d7c5e81f2519e33c2c0dbdef01b7a1eebc722c07139477a22ef75e7cef2a8d77a878b338be3d65f883a074fb589713b5dae1c22b5c7ec5ef1d47c7ede87045875181dae438be784533e2c49c587115162fad3733e67b5d6e5c26beb0d01362daf9f8765813c1124d703a2865c38ecbe4a06cc8b804705ae17975f13ec51fc0e62c3b5c04fc4d3f845490cc5c38129398a1e98def2e318b17d75923585f3c62bfa3e3fc5ec908bcfeb6594c130ff178726bf82fac361bab89f9fde04dfcab15c556b51c7c06dae0be7f797daf3e3125fde5f01526b12febc58bf18f))
(pk 8 13 0x114d9ed8afe1e9f88f9fbbf1562318c71f3f809bd9fc6d0f1f6b83a8a7d23e963f29eeb8f0646dfcd62747c4c0ce13ab3b67f15d1f1e8d2f67f104c57f7bd63da5d5655a3a1c9c6218b7acf7f1fc3d3fab8ae07ac5ad9f1fc72980ab36e75bf86fbc3ddebbcab15c097a0c78e1347ab1fc63bdc7eb2719e37de0b60d491b133feb8ff88354d97a266391e85a5c1355cabf7d5bf9383)))))
(br 122
(br 186
(br 160
(pk 8 12 0x6bb8028bb1fc8d2e61e9166797e8aef1fb7834cc1577f4dc9c18fd19a2a2b88a17ff60462299e592f6553f0fc651973fd37a5e31cfa29b019ba8dfb95c43bc82346fdac8f436d355c452ac5721c7d9bcdaf4cbc80679665ec6f1babe9270118fb69597b06047e4fdfe4cef67cd369c703472d0e7b63990f78e7e35c36d36312d0e6be3c583978b8fe5fc2a915e4fc7a05cd77f228c43daced73f02eb)
(br 164
(pk 9 13 0xcf7bd4c173b89864b4cd4da42dd6d29282f606415cf092d5c690664dd4c321936d307bc58419906435ef4af433c1f7abd9e641a2e01b5f799f0f469e4381a8735956c22e2bd681535f5bd89bf93816d84cbf865efa4325190d3db15682ec53dbb9889c57065fc35d19b278c8b7bd8dee1af15fce61f4d7d635dfce6df9aa3df1c1bd99e02a059fcb22c924d7378b32f322fc4478a329d7019937fbaa9f9a41bd92f73247036f7c46731614f9906d3e26f0e73d22e3fb484fd84df99e75a1d71b4d2d0ed25a4ff0e248f687591eecb76fa7d73f99b48d876b82e3fb5dbf5c58e70f46d941b7b9382d8308ddfce978547b28d57367d9ac353c057ecf626fe1ee3715c5c0b8d9ee2bc9b5bb8931be8d3cfb519b0fb9eb6124d6f6cbee7e124494ddcdee7db2ce6f708e1c49ef07ce0e68729e8cf7ba4d8568874dc08ddfce0c5cde05cee5bde627b1df9e05cc7de6c1c98439ec5ec23d85c9a02b9ef78737a486dee2681400beeb3bdb5f59945)
(pk 8 16 0xe73d9d8da465f03be8c2e0c9dfd3c154f69b93898050dee732e63353c3c4f00ea13c056500ea151bc4621d7bbca32da790c4c43d842e4f813af2cbd8e65a6a85ccc6aba7e70a8df797cca6e8a165ad14088dfe668c0343a4c2e8bf63d0dfad199744d5d87ac2ab59ec53d157fcde7e165ac2a6f8b321695fae2c4f146b739903361364f4dd8e0cf39ce098cbbc5d3763aa98e1909855ec0639bdb59680dacb4c5faeaa7e0f6665ac7cd0cdacfc5a7799872d8e4b4dd6158ba983bef33310cdbc13ad1699868118f2fb8d1e5f78ef1b78ae3307939ec900eb8f6e7e1ec1811b1ddcf1f24f260dfe4ee1e8460680df1f388c0356836ffe49c0a22c8ae60d331707f2ff1dae54c7b3f06638aa05155467f03f89dc963786f1180a2fe61f47)))
(br 190
(br 160
(pk 7 10 0x1c715eac557245733cd8f277272a898b847f097eee7213f787226fb67a2814cc6308a04ee5bddedc205d6115a6348ae5535989cbca289823bf7c9382708cd73d89bb9a411808c5ff7cc571ec11811f93f7f93)
(br 164
(pk 8 12 0x6c7b738de902e4e919613f9c8cc58987e155b19c64584ce92784fc573918a8a7a4ee37b4589adf5017270a8fcb411d49c2a3965a7e09acccfacef0262bc59162616938fc309c68ebadef48d233d84b7bf59385dee4323d8946c57067bd7e46ecd61fdc8b7bcf67e39c5cf6fd270e1632fe26f70384b73c49115ee13621ec4a35de460cacdfafe7bd315e4c3f08a6c1709fb00bee1dcc62b88d772d274589f8427a284c725b172347)
(pk 9 12 0x2ff88598b2fb909c0a31a8c82b8ced29b80a722e09d05773db8e77202faad08b72b4e58d23f7b0298e19c4fe254da4e4f6b4429f968f64e057600bdef6615989fc5cb09c8b7202d588b724d22dce67788f18b1fe2adb7d63d57a1727011bc58fce27ef07a8ba6fcec563c5716b9930b3de3285a8a261ace40a5af75304cb426b97accfea3c42356480b2b86b7b0cfdf8a9de7181515d96eccc361b7f21ad1de7f3389c46f78ed14ff042a9f9b24e3b278aa0563b7e0eb99c9e0563a2afffc97914eed72d46e3975ddec6bbaef67e97a5713adfdcb74bf4d140a1aaba7e00b3f792570bbcb2a288af78b3622bbca2a2c772708a773dc571fcf64f1a19812fe00bc95162ba0f189f8409939c88b09d5914e45c66014398b3bcfd548ae731a00a2e4d275b9e39189c89025ece56822b91d96f7893309e338ee7b2289aec6851a2f1898af2347)))
(pk 9 13 0x4f5ffff91fcd23da0be1b72a9f86df61b3d73146ff48fe13f0db9562b95627b4f7813f0bd8f17b2a869e9b093dfeffe49c73a297a23d58e5c3aa67bd4d7a7f1991ec2f64e7db162b857823c572164ab8bde34836b0a655737b3fcf0118fef677270118999e5b458ae3de09d716fc20387dd7a4fcf3fcf8cb6cabca34596cd81b3230aeb29bd5c1b62f79ce92087e1fa6ee44937365b69628659bb845b97eb767e812e69b905e17262eb0ff8a498ae2711515c270dc83f6c5efe793072ab326f5c4f9ccccc7391cbd638dace44d8e3bdcb45f399fa8726315f478e960b3cf446722e354963d990cb455b3362c054275e326959c533779e0c7ac8af66b72228fcb0b14645322cce11156ee1731e4fb7f593ecd85b3cfda281cbfb59732f5fcfc6272f227c2c09bd8c4e466b6f370c99088b4b6922c67e7bc2158b4b1cb679fb4b98bd3f2f58acf8b3fd3da5fcff4bd576934b2c6299e7bb208fcef79abb3e70a5e7ec3049fa29fafb5199e7e7ebed3da5fc453dd2f22c10e60a3139f7f084ef74afa59f166c3c3e62b86d049c362afe61bed1418c6e9438b13476f)))
(br 126
(br 182
(pk 9 16 0x469ac054a263f08ad39f62f3a6e313179daf648cfa94cfe7c941673ec5cea53f257d75931e08fea26cddce23e7e3160b4c69b24cbe711c4ccf8cb43ff642cab4ba4623adcff15ff1ca62281a8e529ca3e12f65144dde0ea08b8c63f037bdcb23e719960def6bf39988a0b3e18d2ff256b7f41778bf259fe29c8a5397f3589908370db9eae251df2f692adde7d714cfdfcab25e4f3ff785f89dfcfcd834bf93d5a09144d1fc859ab84cbf013fb491ae092c795daf04e599cf2383709bfd9e216cf925e73467fdbcbf8cffd84c778de7eae3979e679c62bd84755c71b105af142ad5f85e5fcfb2db141edcb748ab2424733314253bf3fce7e1fc4c1091fc27e047ab7b3f07e67bf49141355bbc5b84a36554710b3e7ebf114ef026668ad75591f3e2b823f7b10c57b7f55914628cbf87ffb1945ef023ed8a1ae8a6333de672373)
(br 186
(pk 9 14 0x5b95714fc4abfc9c1fc4e2be2e4a35c07fa2d0339ad8f72283271538f9cc3f9150b23f536285487fdd1fa996c87f148b2fac7380dcd6c4e39f784e3fd64d78dc7c19aec5779cd20ea7d246072faef4157148bce3ef9c69ef35bdbf8c47406f895e0dec4c9c09bf8bf3d9f9162be4b9f0c5e48feb1e87b3f45700d79d66b93bfe4a09d15f251fc0cfb693ef85ac89cb62db99f80d792dc7c8fa1e94a996d8a73cfeb364235462a571c2d8f915ee6edd1c1f60d82a5132739c66738cdcc3a8ae731cdfd0c4c9e8a0cd0e8fa283343a2a2b85ae70d7da1c7cc948f915542a261aa7bfbf8fd4c1cc7064e9179c7390b63831ffc49c24b1dae1156c8742c4c9e0550c3f9b43b7f538feb1cf740494dd9ffbe76510b39c4e65f66d14ab99a2ce0de763a2855f9cc90b05fedfd3fbc453d9cc5506860cd14aa3bd14aa0fece73bd8a37f631cb38a319b6fce722ba1f39e3dd19ae66a915ddfce5ad68a6427ce65a666b7391f2aad3d9cdbf0779cb5aa3f8aa59c5578e832422ce2bd83a98b4c6fb1df9fe74f3fcf)
(br 194
(pk 9 15 0x16f8a4ae2734dbde85b9fe284f2509c8a6934f841ae537f2d8fdb8788987bd2ff7f31d58785edfcfc62bbf2574822334f7f86def4451fc7e4e13f841dd24347706ca6c7ec450386adb954ffcc7f651c272da3e09b1758f62d9ecfc3f0987f8bac04d2434fd5b7dc7f642d9f8fd27457137de4a43e3d9f89c54e5ddeefca98b67e6b779aaefe3e91dee7c1bcf874feef0fe2ba478a11f399bd247f651c4a0077f13cfe1f2c2854383d4e3ee5ce1f96e3f9fd4e949187ee748f143fa5e1f25c9c2ddbff7eedc7ea7ac0b3db0b42bf8fe55871fdf5d2ef64e1fcaa7e4f09c57ab0fe1d3f7a49ffecef3bd673fcb86324f79ff38f63fa163dd4c6c8cbf8fea57bbd1de4de73fcb89ea9a393807825849afe17e3d3c235d570a727b7f3f06bc29ec8e35e5dfc9e1f061d0fd2ef6ef0fc08ea622898532298d92b55c80dde1ee15de1c34a317255a661954c663f8ffdf7a07f4fefab47085bec4da4726a8df8df9ffdfeba9c7c3f9256aae2bf88070b9635d6ff6248fb1b95cc99a28fb458ae191c2cbf08c19ecf7adcaa07bba452a870adc2a67ec74e23af5ef17488591d3c555b96f8a37533f73cf)
(pk 8 12 0x19e1aef4859f0a99b8f89f3dfccf1aecfc5716e6be7c7f9c131b08fdee755c570d6fecfbd239387fd6737a424706b7f2113d90e5ac4cb5cf9f1f658fb6996ac99f238a9c7d68fb211ad15daf9f7f361088febbd08b9fc9435bf9149c6335c8e1fac7db0cb6bb5a290c7f644c09b491fd91bcf827daf9f12f3bb8265efe905711ff1d627956262289fde3f368e22bb9f148e25f2077acac2c3f22e4ab422a3fc62660aed0ae1fa1f0b1644e0cfde832bb5c1d03a7dc61178dae1c277ade7cf0efb2424733))))
(br 118
(br 186
(br 107
(pk 7 11 0x2a9ec67f61cf58c7b7078a35cc9ed8a0cde4f1cd8a43ab150e0c4b0301bf80cf6e7aea79e059277e97826efd633753128736f4b87f87259cdbf0abfa13fce6b1e9fe5c183dd96dee6e73f98af747cd8973e1aeeef20f46cfe0c6f033858189c2536118c7066b80d746dcc3d3c9dcd702bae3b92ce67f034f47)
(pk 9 13 0x2606ca72f5312ed38aab98eb7a52b78cc58ffc2c0c6fea6a38f8543f830c68bb0a6cb8c54b3986c8d27a59a465cd35bc1962f0b1fc740e5cc56fbdcf8f7cf8d73fbdea63297d84a5970d2cda9c7eae3c50f1f209fd0f160b90eff2f9f36250155b634113188c4c7bb18c856a61ec2a6b9bc6b84cde2efe174f61513007b0a595e36d721c1eb1dae24855bfa9c7c268c8b386608f40549e1d3253037fa9cb84dcb39d4f357464d7335bc31c64a6ff2e0986ce66fc631b4da9ae8562f3f5857b19acaf0468713824e00541e7c8e264eaa1a73e4767c1970baaf359544c2b9e668c864f6f11bdccdfebcf8399910e553d99763de9cfb4c4a1e2c75525f951a3c5e4a06b4b31955d8cf4b1e8079fcf53019e7b3e96ec2a79f046d20f9ccf80dacc8f60cb904cf83a826625d7e7812b583a8cee6ea71f18ccf16731e7cc83492ec3e204b61378415ec39f73d7046792c2a585ce64c56799f6f33c2a04a17cf9973558b5f))
(pk 7 11 0xc547567ddeb0cf89767da38ec4a0ff14315de7ebc7298cf7f0cfeb761297425473f3c266e7817a31f891fd74ba7e8e1b839f23b4da44a62b1cd39f5b8cb0dc4bae2dcc826284f58964592cfe08c5d1cd2ab9fa8e25f21f827ea2ae55dab5e458fcc56355f341fbda2d65d8e4ecba8b734733))
(pk 9 18 0x2ff6a32da2ac8da2cfb1f6a32da6e8ae8a65a4fb3f45ac82ca29936d703aef59ce53e55cb68624c593c8b09b9658e37de8ae8a647ed2d7e70fa7e63991155e260e514c877b29ca2f3864af7b47ce44eafea3ec2a328d99270bbc738553c2639ce704132c8da2994dc5d2cf78730a904d9909e2c797407e6ad8257451ff855e647d15e65147eb7b222827820dcaeba8a642712b89c6517356eae1644c6477c58644cef19d22f8aec4be70b1425a284ec962c2a45e907316c5068e5de36893bc9cfc4594da4cf41427a2854cf36514fda7250fc325a33bd2ba48547e8a397791592c59b731a469f7f2b89c13765453f74d5fbcf083da40f4dc1fa6e0d679eb9a6ae7793b544509e36ff67a2a2c7ed32b87e7ae69abb9bb09d1f1a5ab16196fdc949626e8aef30d144d1cfb0f0b97a97e7ae7a2a3fb21b17e726bd791fe3059d14ca2fd75835caebdba7e1335c8c76cf233751ac99ba7fde2d9e4369784d242a7d9f81859b174b636c76be786efb95d709945032f68aa33df915c88fc50df58d775db3f0fc2cddd269f24ae8f1748a8fd78e1b51ac99ef8b7321))))))))
(br 157
(br 109
(br 162
(br 106
(pk 8 14 0xbd01e07b7debf80da7b1f97ecda6adeaa6657ea756bff0684e1efe3ec97de5b2a60f1ac1f97dec6e38254387f9fd111ddba9afc0e03825ff83ea9f7c690e1396d5817e0fd15afb378bf33ef6a8309657a0e276b0cbed7be58ab965ac845955dadbdfaca35e3bf507fdfcd8edde92f257469b5bd123471de8fd5936b7652afd8f47bd14bd531db97aa602ef4b666a5e157f49b9bc0b4738c54e340d5ae338c66d5ef1debf439f8de97ebff7617a5afe4e55718b46f2d27ab092597f2fc8a5ea34361eacdffdf838fe1ff8e6f7ebf86d2f43fbf0c7877d778965ffb642a2c69f5c878d3ff1eb13)
(br 114
(pk 8 12 0x54c8d728163284ce546c11fac8123ab3b8c831bfe20f297e1fa3446f2c1ff27a4bc519795726efb31b8e5e7fb36a625aaec0971cbc3fbd5bde258f7f2f12f455b520b2bdfb97bfc7a12e0b59dc4b3fcbf2d9383d144c845f9dfaf43bf19c7ee4293c110ebc6825f8c9ac9712ef1c6a436892c6afddc2dc717eed2ea62581cb5de1deefcdf2f3947d9bc11b57be38454fbd7e25acfc590bf7bf13192707a29b)
(br 126
(pk 9 14 0x10e099bc849742b3737fbffd67c6f08427efc8545126c0c89fdfec39bc4bc1a24b6422f484de25ca78e37e7cc5426bdac9cdcde85fd36c60b62cf7a24840490f29fcbf367e04bfa37bcff4b8256b8a5f5c1189bb5e648bdfb4b96c2284d1bf6d78716c79b19e77b2f01208d966e886cb6979fa5b2cb5c4c8d0a4497e4bcb6c7db35c1665e37fa5b45fb21097c69ffecf3bdef770fe3b1e8917a5b2142afc2111a265ffe96c3d0ed899396ef52ec60255fa5d7a6c451644d7a420e1be37be942ce262281b0d0da1d3713e301302cb3ca3b6277ab3fd70edf1967a983dff181cdf283e3f52ef04936decf1bc7e63d4ef47bf361eacc16434850fc626fe027537f00b2c86c1e979651c227fa0d9644c1c763d8dd602f19229dc45a20963bd9fe5b4bc5b7fdea483f2299b65e76c78b1c17824fd9b6f7bc3b60ebfefd18cb6f606addae14f58eff6a8efc71dbdff41a2581f1f9fd3766d2d85bccfe2dc3bbd16148d3f86563bb77a7f9dbbd134917e8d779de450f17e2653d2f4b2b709865efd925e8c84ff476a26b13ff18dae5e1d4dad)
(pk 9 14 0x4b867cd86fb83f82fcf86c372f0dbd1fc9736f36f048d75ffb05b5a8a16f3cec25c69fef6a65e8920d83dfc977a5b1a262cebd3f8b66f5ea5f1a3791b2f678656f4bef7bc6bbb6299701d2ede7fbb6bd1308ae31377f3691a5f91bde0274af1edbf4ef8e1d4d8f3bd6780e16cca97e3f9af5bcff2c8927f0b2fe8a185941d7a1ebf7b7c61fd243ff8a9427b6458d132107c070f506b36f43d8d04d486507c8a492f4bf4bd4c1cd92f54fbd7f581efb96d7a46b8d68f3bdef1e676ef65e1dbbdd62609bf189fb2108a423be384bf1db21f5c54fb09f190eab44bfcdc63dd4892dcb8efbd67cf33faf44f59b0f7f30b3ca8a5b5ecbced92eff2ffdc1b2df9fd8ef319b18fcaff7f2156ded4c16dfe371abf1acd8845eb190fafb62c8da2f28125fa6e34b3079fbff0b7a46acbf89938265e8f45ec2806dec6846de86f1eb36ef5f77))))
(br 154
(pk 8 11 0x7ebcd44f73b7e6a382b8bdc54f3517216fcf8d963bb8eac3973c321b880bd8afaa841be4e68db8fe10f8c7a5ae2bd3f7dd2bfbb93dfd619eb2a3f86cffc61bf2df5700736eff5f30205fb56dcfc8be441e35bbcfd8f47dbcac93dfe46b9c4f5ab6e216cb2e232f22094fba56a757330f30c5219279b6fab89727d580230f1b9dbc3905eb7e621ad79b9c24a5fad5b3cdcedee23ebd59ecf72d4b97dc8f53d436ac2ffd41a7a835fe6edc397ea29b7f9a225)
(br 158
(pk 8 10 0xfd37adbcb7c8296bfc8b7f29eb688d626279265be63882a9e5f898425be6cb2989301248741fb30da1c71ff4955cae09e3adf10d6bf3f4b53c4c2349f6eb5c7cad8197e3533dad09e5bc76216c21f30840fe394cc727812d95cc701f3fb2ca7e204c6c355745c87fc71ffc216d962d8d707720d753e2a2241278a8caf566e1f234e3039b1fc4c789b038b3379b7f3564c368d12a659bc4dfec7379cb7e6dfca6778c57bffc04f1542fa8a6e56f947)
(br 166
(pk 9 15 0xd625239b125f63b2dd4d5609473ac7f25c9c399f0deb6fb932100e7f35e4c2501781f1fa5df61ae87d1ea62f42695f5096acd8b61321c7298d6253bc1eaf5dfad9e6b094fb8777b5e4c2dbb249fea7adf6ab08f88c0fb5ccf04a76d755c38979c4ca35fed255355f78bdd6fb2195c5ec991a125fa392504d5327d98b62504a5a31becfb6bc9c381daf75a486aadf6e70e70d4954dcf797a2d85b1ae261a16d1ea6e45e86eb932165f897a04a1a09184bf03d5a1e1f2da22d924fb6390bbc4bd5892877792f2109890495b872ad5336b43604d5b590824bfdef781f51aeef025962f50e5ea4b2b5fed5317e7dc392ebd215b9300beb9ae54c2364daff7de2d808cb1254c7e5596c928abad704aacb62fc4eaba9cb9b25d7a1aeab7aa28990a38a29e1bf70dbdc34c74b8e24236b62577)
(br 126
(pk 9 14 0x475b3fb9c320858c127e0a597c7f6118214519eecfdeccc03b89fc36bd0990bec26e6ab90d5721cbf5fd2cd84d1fc8131e2d7fb10ffe4f39cb48543bc5fcd67ecdbda9e787217ae5aaf6b63ba98b6a9f8becf77d9fa454bad8f6253f46dde6bdebbe7c3f988cc5f808e37bddfec78f0b37e4dcbbe11afefd2e5f81edcfe3b939ba992af08972d4b18cb4c48a3f3bafcdad80bc8a54c26bd7f00f93e346f7fef17e3db54aa0712cd55a5b8de252abf9ff947c70ef7633ddf8442368e35c43f617be11089bdbf8d71d9fd7a0990bd83e3fb9df6361b1fc86f5fe03e1b7f2eb8f7a4f88263b6ff7a8a71109ae5927a5f3e7b894235de778de3846cb1532784d3f6e5d0db88a4263fb8cd8460dad3f826ff7d8dc6a4b5d1ddc04d7aeeb60d7e377ace1aee4b4ff3c35c5d0db8b5ea67b771aa5a7e8e6607889eb37bf9ab7a1291a22afc6f7f1f66f7f0716eb4fd1fc868267f7f82627337137a04c0b1084a04c9d6e75ef416bb55d2efe65ec871de7e4533042ff121c2fd71507a47658460e8f557238fe92d777fb17a7f354f7278d9fcde252d09eb4ff6e555f8228984afe02f09dea5c1c4b2a89207c8b1a3c5cb4681cb5ffbfcd1)
(pk 8 14 0x6b3ec25027efc26bc7298d603b891c4be4388bf7fa28fd6d7a38fecec5b4b9eaab8e5bb597bcf0b6f708c1142aa422afd7a2676f605b4b3f6a84fca39980d475e83fc54a4488519f5379c8b42609de86bd873ea396f3d4ffa57a836143f21d4260bdcdb96e5519b6e29bd616ac017b906db802f73f5c534704c8d777b5edf91a7b6a83eba1eeea3417fae2ab43fead69540e1b2d5582da5b755fac28edbc2df2dc8943155f8a64b3f33f27d8fe1b027e11bab0d3d95695fec3d4d948683d3b25732cdfd8979470d87a4b89e7fab323d4d868d57d7f2251044905ec07f2670fd1))))))
(br 105
(br 158
(pk 8 13 0x1ce8205e0ca8ade09e4f2041f3940f98eff7f5105e6c00998224d6fe42a85526fe0bc14de40b583ede01e7bc805ee5e45a07c2a26fcf9e39d8e7e07f141db83fcf6581f16db94c07c1bceb12cc50eabf332ca662b9c73b2f3c1bcc986dce03fda5b7cc0ad8197cd2f01492ad95626b106582fb77287f1ca600bdc86d1196270f6ef05e2713c4eed7fc712d562ac9fd59ea9096629fa8cbcb607e07f1d6ccb62bbf360c7f2587f1b05e3d97e05ab2ad253b4b7363383f9470ed43bbcd867d6cc767ca6b4fe0cb72df905e4102f1f5c654a0c33e688a44b1f831147fade56c1749b5b79391)
(br 172
(pk 8 11 0xc70b605192db5f9c652d9f65b72fd48e62a5e4f5b62a6ea576660760567f591c2a7afd71ca7e60143fe70e2937762905d04b70be2bb00bc1332b8e58b6e3d33a23cdce7eab4390e0f93e1c4f4d21fc57fc72998aab134f643f8afe316f4c577a39f8331405caa8732ec179e6764f4431a91ce7e7427ef0b6a9bb0f57e628d57b16cc8d505e73d4c6d339305335e1ce57652b1c978f426e7df5d4af9f5dee7b834c9df2f16f3e4e2c8675812f345c18d7d6050c8e3634b1c6d61e0d33a0a9358e397e7a13865c6c7d6c6eccca5778765aaac7871fc527f26ec7ab10eee949c762df199c991)
(br 102
(pk 8 12 0x628687606f39c8b676c587f1f3e2101f73bb44214f3ede33e5b1cea75596c0a3b67e07d530f67ea9a181ff50971ca621c966be398f9f4a80d29ef5da14d34f6b45b0e121dfd4c9e36adfa98e2577f32a645193bdc6820f875f3d3199c3dcce4bcf85b0b633233a6807c67e3faea47625cbc7a06ede979ee5996dfe32ec3bb19fef6a64e629f83f6f5b97a3d290631bcd638fea632197f99dd9991)
(br 95
(pk 8 13 0xfb6294c07f21255b8fb654dd1ccc08ea9b2e1f298edf50485e5714c4f324d747095dfcc1bc5fc80bf96f2fc3e0edaa2e391ded517f2660b80d6e64bf039985fcbcc5f438be11b15e42f0fbae391aa2e0d02514dc9f4ef17f218abe11bc85e1fffa20c99804175b99fdbcc069eab7a2fbffed1efe61bfc9dce688e76f7ff6896da25896533c9dcec0c86cedabde3f83f905e0cf787a3bbec59139902998b8f727f307966daa7ff235ced7cee14bb99f191)
(pk 8 13 0x3bf98bd3b22f317a45e727532700c8af8f312c3e0f24526fe1f9fde51cef79a326b6a7938760b9c9144a71811a4afae47c87d521edb57c0df6e441a7e08e1ed17d0346f068467e9e3ef78e9cd1110f36efaa405338028d877e49467fb4dd8e456da99986731cde7d84b442301f3f8bbcc3ffe16eda2a6175bf301732fcd1761542abb05e27a20bd7fc73b298ee885b2777f3932f5eefb3ecec3b97bdd5432b7263b03f924c937905e5e8d87763195ba98aa3186ac9bc82f3b9268ab72f27220ec09417997265304aefe604be6fbb68c54fb3b7f933cc3b5b932723db012c3e139f45e9dbf9682f93a204b45f76d3c8fe3edff1cc72da277267d8143f9145c5ebf9dc99391ff87)))))
(br 101
(br 158
(pk 8 12 0x4f1b12e453bc848103f736f2783f7303fd06808dccfffe7ae0709f8e26a34d9cdbf905e0fe7bfd29c1938339e7100bd1dce321b7107ee7930fc0f8159494bf0c9e4f519020f80dad2c39eb01846f2797396a4a3cc9de57e7e9eb6739cef35b06c184f3281cd80be51c0065733ce05e7edb401ffd0380ef53604470332ae7c2c32b326d7e5bc36193370c9b064f46ae1bc23bf6146f17361fe266cfeef0625eb306e8d172d13d64e295bcb6125591ff44c4dbbc182e3f4d831ea260fe41791)
(br 162
(br 114
(pk 8 13 0xfd4594263385c01449f5e34b656289ae42a357c4dde4e4bc16e37effb3213026bf4b10a17f7e4285d7e4bc7bf736a6e6fbe8839fda5e74ff62712b732b38be32963df89cef8d1717e25fbf1d81f6e928f7eb71227330b47fe0877e5909c2e77ebf1dadcce3992ce52fc6ee30cf1bfe27ac7ab596c1eb9cc970a05ff3d432261f8cfdac9f67f926e30bfdcbfbc068d6b1d9c606c6898b80d7ba6e668143ccf9e1cd6452ee1da93296c7185fa700a92ff993fc2cb2f78b202a6fc8ebfefd2c9959c3bff165fa652dbc1b650d9bcc86c7df4e0b8dc1321b65ffa357)
(pk 9 14 0xbf2cfee21ffdd9bcb7ac24a08d57468b9fe76c4cb63aeef12492a1423655f8475fa1c5fa1d051a2e2157e1dfed5d0ee5aa8ec8d130beb16c092a96d7ffe379677f96f580dacb73cfcac1aedf571ef577703732d5cbff2412fc3242b961357e217ebe78b958174687abf77013175f8172c99abf9550ce597fe6ffa0738c4ce51e8cfbb05c6de44c174296dde374a0d89a6c680f13678de365fb3f3e0bd288535ce58ba6b98ec49f709acc1be52fc7a4d0ce0ff5f5af813ed96c2afe8aa2e5bfe0306e131fe1bfdbdc260fcc10efa59303cf1e45c014cfd8ec6e8803e4b6f653346e794387df92f8bf0b7e96ffa4a5b9bc323705cfb065bffde7f80b8346fffd86c0edeff5705e7d8591702fca4285fbe08ffef06c5cb41737bf99ab859d1135f87dfa893b35c5a09bc2bb04cdbf8bbce1cac1889afc1917ab90a1ffec192fffc4ff45125b94fe27661ffec1b7f32978cf51ff131787931d3817d377ea3a9b0dffc4c3f89a1413f3871f6ff57771cafe0dc8d13fd097caef395df1a2951a49137f170b32f0996d6eb27))
(br 154
(pk 8 11 0x4a0957e21998b733a20ee66e2b6138950ffe7d9f6bf067ed0d2ab24a8f26747fc36e77990c2ee767de7ee13d112c11fdce270596f1b6f6f7afb83af9e4b60bc2da7938943cd6e9e5fad8a702fa2b43cb9fdcb70de60cadc1dea2adfc468b9b149ff8c7f0bb9feb7810b601fc96fde184336e59e6dc3d8e7ca90ac6c1b59c5dcff5bc170e4e65bf781cdf9a26757)
(br 166
(pk 7 10 0x15bb0942dbb8e5faa9cf657ac933d75e7814f2a5b77ab8f6efd604aba1c56720bc1285faafea128d747770b61723bba8c985bf51aecc26a9cb6b5d85fd59ae1277472b271d859821bc4a4db32d00e9bb9bbd6012daba9c33d57931efd84d0b84dd677b34f5be7)
(br 170
(pk 9 16 0x15720b78bf7daae37aae0ebe02f0607affaaeec6c5d7c4a55c192fdf6288ffd5743b7efb4dd2be42467e1c249c5c53ad7604824b7c27e019de142d7b01a6cefbc5c9de51cac1beafde09dd8f7eec4f1ef841ce571d74ffebb0420ffbbab8b8678bfaadc7844cbf1c85c13f0bda386815776bfea3b23aebfdcc471fe4f354bf731aa075f7617f949e3d4dc1a2e00a1efa9ccec0309e517e82ca239dffa4a04bb3a0be129bbb2ae4f2fc7a2f0bf617dc85c02f2badddf78bf2dd1a929efccffc105c17e9c6f08cf502fea137637a5e8f1a23e4a1efdaae4e6235d381c6497f0b6fe102eca05e649c88d17396fef00f0a1d838b86c7d76e57c7695192c27d0be682e325bb7edee757f2663ececd72702f06aa351c3df21dfdbc9989c15f91daac9e1ffc3284c35f61e82717779e57a541fefe2e649c3fccb377f0ff3f8b997dbb2d05e1dbd8130bf629f2675793)
(pk 9 15 0x6b7fad9ac3375932e602c2c997fa1a6e1499f5ab864325b0b6b2e616ccf3b1cdeb82cbfccd5c0a8c9ceb2b6d7064deb9572db97ea39a940f14ab24ef60723a9ba5ad895dcccd4e1a5322eef3c850b8ec2ee6071e12fd6c237fdcfca58bf04e5b5ff84fc05d2503c11eef62ae0fe4b6bf868e05b4df3dfe2e67817b30b63f4df3eece52d8fff759f61c99abae107395cb2641937aeb6779e6663a9e57e13d5c13e16782d8f5fed7e1ff8432c3abb3ccd1c7ae7c3310fd73c73ebcfad8361afce3f4df581363aa6e04c5dac675f9eff764318e1eb8a5de0a3b90bcafffc2d3f792347ae292d7733f08679e8e1a560ac794733ff1e5cc421dbde7c27ace702f15bc9e40dccf7887c89ce72b17e163bce7e44e257c95a38642da5a399d5c3be573be70b766472b07665670b672cbf733f33cf03cc696cac5b2747ff07b96c264ef79fd68704f27470f40f5ecc9cda1fac9fc738cd647bf79f8e0ef792b026ee4e8ffe388765613bde7f583d7193300b8996d377660ae21472bcf0d93))))))
(br 125
(br 118
(pk 9 14 0x2ad4a316357a21df71a50b9f90b9d157e10f0beffa4a2af567be552790e6b67a896acf3773f11c7bf7846df6a47f263deac7f3241290d1283805c4ae6de0943184dff8aee8a84411068fbffb20bd9e155ced3c3444afb23d5a900a733b847fb11c255ed58053987a9250bdd13f1211ccf23bfbed499f17ab2b7cf3f0d8bf62af47a3b5fcb7559fc7ff7fe12ddff5747fb3da90c74ad58bd55f3709e2dbaf895b71d39cb014f0e3dbb983ec238d1f4bfaba381ed5c853540ac7b7096afcd116c5b12ad5b7f21256298b6e5f91d6cfe8418fe32f3d9f5e98ea320716c72c96f61d3fe2e7f1c19b31641c3f56636b34dd5777385cc785daf71f3ef20fef63b17737912b78251aebd1b0d0927b3f1d5b0eddb59ce163e2f99e4c50fede0df3da598e667ce94feadd0eb)
(br 119
(pk 8 12 0x49239f87ec516e4afda1a5bf13f5cc098ab46cb2b622124f76e7f91a5314f6041d08e46a9f650dbb99fc18fb0fee687b57a4a8fd6f79d5d5c0db4175ebdf97a2d5ebdb19dabd0705ccf1daaebda22f427b6ab9348adef0b6b45a1256ad8b48d09f873ab996c70c5736342064cff0b2ff571da76dbbfd081a82ab877f8ffa08fe76927beaf4443a9b2796c7f2da4b42b411517f2dfbd0e1cb0dadea21907845fce65bdf5707f7bf733d70de5b2d59496864c2cffbdc7f0bba7fb32f7823bdd39fe09ea127bced7f3757a2931cd8e41469fcddb47f7bf3be1d43f9b496841f9)
(pk 9 16 0x11c0922ee2de891c47a1f22d97b8e3daaddcecf338b16845eace0380ebd59dbf23ac07ab2129f6fec577c11ece65206b15fc24f6c3b2dbd98b04fe53077446fa7f73723fac25e9db17bc129d96d4f8eb0ffe40cf7b996e7eb9f96f00ee5e495ce606789ffcf78929fd49b1253d87a8caca4aa56c01f5fe96e7395c1b952d831bc1fd496452e6dffa7e96dbf9ab81b32c349e5bf12dd2a365b0601836abdbf7a4be51e84025ab0d2df88b6e6fb0fe7bf107fed55e85f6e62695712beeafc9f71a5abd3b2f5257d0aba3b7becab9dbb5f66492bf85ed5cabb1c4afb6f7986feda1730848ef355df6ee317cc074a93e8476473888e9e7991e88c7647361be3de1bc251ec24b997ae5c773e7ac24ab7427f262f7bc37f98fe3d3a7ed822dc3459291e5656fdedf422af94fe190dfe46f73590862ebdf2326de7de378dea70e5b7f95357b68110a736e3bfd42ee304d0436bdab838e509e2bc8b63c6371c5b7619bc6f8b8c4ec23c7945f838bf628f608bdf10ed7be31bde728ce07a0d67adc6498f886333fd753ac882e2099bd5f8c8871fdb1c88535739b706293b6083652df57036d5f)))
(br 89
(br 119
(br 111
(pk 8 13 0x1672a84c53112f40cb96bdf2c59fffbfc6ac17b9f8fde5ea8beeda1fbda224f4af7d0830cbcc126b9ff45f6f5099b17225105fee4ccf20d13fcef364418ffbd0de66ae2247ab10e0dc540d55927cc1544c88ff7a911906d1175a5603508768b91d8e0c3e11ddb42ff147dfba70ac7bf172d74f4608129dd11d91871bc0bba76fb84b86882512adecd26ef5a2e5d5cc961047152f6ae1c37a88de6eac72ccd5febf9)
(pk 8 13 0x49685eac8324f252ae785504c3e72068f4223bb4f113ca62784fdf9541bc506f68df577241508585cb7bb6af6d11c3efcdceae6387bfb72aa392b577378d0c9810092a0c0346d0fe8abb7bed44262e14dcb3df830b89f1b42aba38a2133655d3d68f7ffe1284473452b573b422a357065b40ba70ff1322b69cb8741015ddae9c39364f3b7ad5e8ad3255c7d594691c4547fd04226a945d3f7d5c23a7bb6856957053470dbf6af4204ed06e88884545ceae2cbb4ed37420d2508e235aa45464c22b6a8ad08a3422b61c1951169176bb1dfbb4d8fb3782e06d52d7a9121db566aff5c195840f1b1ea1e05f6d100ab7acdb46f17a6fd4895709804e16c245641bbb7db04ed7bf08802edc0229a4d67b5576f2af2a76aae76ac84cdd083f9))
(br 127
(pk 8 11 0xa255f27997a6f23ac11d6470efb438c8ac8fb22edf68991d5467adf53794c441a6fff04715ed8905fbbc523aa81ef5f310b3f7a2213fcc7bacfcac1d911667fa49adff4a46f6a633cf367ebbd3cd9fad0e56067fc5fcbb28bcd428e9e09e1a17a47d61ffc3b115a47cf1d99f72de6069bc2cc6ad0ff1ba4de91d66b23bcd089938325ee7f5bec5ebb75f9a840c6ba12db719e1a2d1489be6e0707365baf9fd7e6ec25e7)
(br 111
(br 155
(pk 7 12 0x19f3ca397a52b5887d0e4f6f5679e5e8f2effecf47c713c6cb3f1239dc2ca79deafe60a53d9f12a0d3ef28f4200eaf7b6d0b25c26c4c3d4efe54dc5ddc47f20f5d9bd59de4ffc3bbc8b9bfb01759ff8b23227acd726ec06f23b83709eb797fa49e4ee0d0e9ef5d28ed89b3712de7fc36c70ef8ffeebc9de91)
(pk 9 14 0x10e77223bbcb9c4a021b3b5a3d4ecac79ed03a172c2ae4dcaade563ffec7bf2ceb13752957cb7913b6843df9b22779bcd7129def2ee88b8a3e17288345f655bcacee5360c345f664fcf35b4e581a897a477ec987ec3c991c5b7c40fbf1ce2b03515b7bc6bbb83bab95f7a94f55b454264bd5091c595ef288ffe1a2e5128bf6ae1ff66abd1128df8935bfd93d7e9e637bd3fc87d269f17e51abbba3d5837d996aaf4464ab7385d5e8bec1285fa37fd1cf5d1648157172b1ff0b59af68fd72aea24708e12d1ff77f29e1e14767e4c564e3bc8ac9f2cfa3d09447fd11e42edf43da10f8babde68bb3228a4ddc932b1ddacf15115b9627cee76ac926b2f48f56154ac5e1f1642395a885476bd0f7b3b56e7616ef5aba3f5c5a15aac9a8e2177f21a3ca38ade60617e87ff67c9fd877471d8b8bf74e3ba945ca56bf7ffe529eef4a176c76e4ef44462c9247b0f134f7e4987371a0ee1e4c0c6f068ecbf78c9ff8a593cf08c7f893add883e40bfbf2ff5b7843eb7949bd1b9113))
(pk 9 17 0x1e2e315704d5727a4abf931bc1b3b133791d601ee7aae87f7f263b64c25f27d9661cc1e4ddd4f9c01892aa3961930bf55d044a4c5b91e883f7e0d7e9cce02bd9f6037ebec3d23899d3878688f48e0dad3eac13d1c1aa66dab03db84b4418de6a808c1d5808c1bc41e4dafc8f3760d755167e2ff32c4fbf2841a3d4e1f0131c0c5508de4797604d1791e83789095cc0d7a4703f84aa12d12f5ec5ed123f91d9f63d323cbb1af1ef6a6b38a106d60f48e5eeb01896ac355252582506d7e53cf08ff5fdea8479a889761f6ca0d5f80936c76fca20fc214ca224360e851c7311fc8198a7906b17fe88942387c1bf5de86fe8bcdd8f529829f92784d0829955bf145426f125508c9f0fa380e5a17a6f59dbfd6440a1dac807e11670f1aebd96f46791d44441836220d0e242311c31d257d729b25ff76c47550ffafa2224711d3d6b5f92b3f))))
(br 97
(br 119
(br 166
(pk 5 7 0xee1d69cb550bd2b39c3890f1475ed5a5efb27a39f60949dec399eabad2b27)
(pk 9 15 0x5de24e23e455ccf939c8b8495819170380f7f99234a279389e1ea64e24f17ab81fcc982204e28e7fe8c106433fe4fa22cbfc8d5c18c5ce5c6ff7a99cf330f28f42b684e11cde4e56191376383f2440b2b7fb769123c102e6f951bc891eae660bb151f8c817cf02733cf0d2b0829bf90de2c9982cf06f3632b7cdab999176d500726239e06592920cda3d08ed36766f5e90437422e088b8b357059cddb80776dbacd08309281e85e327e41d9117a506f2213759fb769bc597bfb72264584d89789763975c4aeb7f7fff46083784622046c67ffde39f67d9db7833f67645673cff37bb4ed36190edf66fcd1bcc91065bedab357337318afa8240cac3f13d08063ed9e511bb4dc5c9c6f065bc1b6f1d99ab864fb06497fc5fca84881462a490d09c0b93f9a200b355d8d9108db42276db4a25ea1489fc3866e65feed6e174c88c98470b90cfaa4805f693fc823da66198f57899f24f441b27d10cdcffaa8add0ef6db5705d5ee4af53b0cd5e88ec8c98552b164637ab97267e04537068b9381a315ee8866d5dd9133cf0fc4e248454a06d07dbf913d136053d559fbca3a7d0ad))
(br 111
(pk 9 13 0x33a20cc47a159d1b74cfbb67bec669b9dacfb7593cc7b72816615d33cdde64f9dcede759c7da8e6e034f945dfcb1445c171991fec5905f3774e4f9dc8f2e15c23e69dc9b9dacf23a482513e77470b9dd1ff3c9f60bd1330cfd61266088851217a266d5761db36eb173599bc9fff626ede762e091d8b81eb22a226e1bd9e2e12f1d742053b4336f3b6879cc83560d179847a22ffc81219b540d1fec41e5167ff226cf339cdfe1bd1f6785427a9dffd136cf32215e65677739e6e7e9c67f6185cb448e73ffc10b50a56e7031eccf3cf2e703a1979e167bfc8e3bd58bf50f94f3f1d849174167cee8e2cdd85ab376567706bd5ddd1fcc39d8ffe2d73a1d5ef6da002d8f2a4f068f423c65e3632ff872aeff5a0b8cf9107ff587ecdc64cdd98eff1fe7e77d3d2142ed6937a7f90f2f0d9dc2bcc26e7677ff09bff9b17fb2353)
(pk 9 14 0x4711c73ab873a287efccd562d51092d5ceccc5f8335fd5d428fe4fb110f1f27b72f5848083db787b31b7a8d86ae37945afcf69c6d644cc22397ac8e1202288c91fc823f1869bd47eccf3a70f513b913397c10b2115501b319ffaebf464c94250f0550968f9b330b7680466ff2cedcff129262f8ac180968fbff6799acd4f45d2a88d13858cde143fd81a4711cf651ad7ccf0bff2fba2b6807fffd91337d0068cb5bd88e799867cec66701feb2abf199fd9119ef32b3fc2cfc75af8ab8cf1bfd8a8ce6645d9fecf168cc0cade6a10147a98440c0616818b40dce7aa82277db23843913643bb6a8ec6f79a3b981af33cd471476e1c8ad12563c9dc88ff2395877c54e645422404912b287cad028079e2d01bd19fe6937612f38ec128e065ccee148802bb5c25d3b94f2223b8739387512bfff0358e27dec4473169cef4236eb0b0df8a0237327fec7acbc8e4b9e0ed773c8e1afb1eafd5bfd9daf58a639d8da3b78526abd8ff37b99f4bff27d91d7af5c9442fd8d89a3e1333f)))
(br 119
(pk 7 13 0x66a97c0423db12f768151a108847b6a133c7e5eb89602862654c2e2208e7a84fcaba84082ebe92ac87302111716d82a1fd23a1f499cbc71c4dd5eec050891c119793757bb088fc0a0581106565f0113e52d04711a1144456c39f8f17204175f497fc04b461f2880d133b222e395a3965a51798f32b5b0e0e68fe7427e0adcb5f092d081c5)
(br 111
(pk 7 11 0x49a86bc8e22021660573898171113cdc098bbf4cc133cec132227d1ea600b02e11592f5c17111102b9ffd4205c197bb85c96a206223babc0524c62655c77fe1100abffc4cc61dd375087bd5d8d3422770e286af5e05d4f94470155b3b9e4ed84649d79dc7757ffa485f3d95a1f793bc11300689acad9cb3b026b6099119a45e6ec5c1314ff9dd1ea6bf)
(br 127
(pk 7 10 0x7988f421ccbff2d6440302e92897fc54d7e01e1608bf4177092262fea7ac88e20baa6bf41b6af904260bd72cee2bf11c4714137f846b884ffd1c7bd4c8a4a2fc238a230a126b7fa0ae479c211c715fff8448e5bc559c28ad775e7e10427d399e7f9f84feb915f2b)
(br 107
(pk 9 16 0x7347c73b33d7dce1e8440a0f44542b64750f4c81efb81611d4926eea6b3871e9ca2223d9c2022a7d399eb43daf0dfee22417ffda847b88f6cb6a1f324cb4072da980e5a1e99cf20bfd9ea1285687ae2b2113dea63ceacf6a988cbccf50b8974f7a990542e2929ee1e845572f3edc44711cd85d4cfb5587a220f5c4472da9a4bfe63169535588eb3cdee035640d37fbb888f6c07b2f6b2f5c74014b615ced687f7ff02f9447599e6b6ad87aff11c472d5b0f45b591691c3dff494ff10a457ea6578b48e1efb8f23dff1e70f8ac3d2d59711d9bc23aa6b396abfdc6f3cfdfb623a8969c4223dff59816bf142b26fc5b1e6b6dfe15c50bcd6d74cf50aca4a2db1802b1d1cf363b9d6c443d08ed605430534711f359c2382b47ba39c720636e0eab6111ea4822b6fd0f463c3e8e11b1cbc16773c731cacb4ff0c78f263b657e6eea659809f63d2d2387745f66f28889bdbf07b2fff076b3e66f11ed8160accf7de3c98617eb780f61f06761299f27443cb5a1dd95915099c5145db79a861f08af88ea11102856b6a86bcf30347747fd421ef27e10707727e150f4e33d4205479c20267)
(pk 8 13 0x8afc511e91dd381afb11e50fb2b8601f911a2261dd987a225a21f1eba73f4b43d497fccc125ef755c5f5f8962d454116b5f5f8be49c3e0292ac84b8238d7c8e59fbf59c33e4e1f0119e47cd192b497fea67399e472b056efcd6d3fce36b5f226b2a612f3812bb6ac7851ea70fb19e2d618f5af8f6f278a8bcbb425071e3e553b31562b3d86bec07f28f0fa2a3fd1cff6788fe4f246cc67a86ea3bd57444b3fe15a1dd87617fe27e487abb33fd0e2217ffd43e7b4c2cf2f08ff471e2e3f3670fa2a112f808f326070fd4c5111b303968084a1e7c70f80a3b2a4a67)))))))))))
(br 161
(br 113
(br 156
(pk 9 14 0x7394f8ffb58d5a639e934d08cbd669430ebad1686ef98a9cc6583eba659d7c57a739adffa225f7e87c8439afbeb5ac6f8d5bf2f0ea16b33cea70774643acf9dafc402a6b8da5a2a9ea5587ff0b61cfe73d3ce184a307333ceabfed30fef8dff3472505fbfff8aad3ce9182abc61fffa26f83aeff8ad21fc48b7cef9fd098a9a6ed51722ff3db6dc7fbddd8ff6919df6985defea2d16e92fc343ae16ac8da3219697fdf0b42eb3a74203fdc2f79b8683681aa5ebee3c86adc7346a1d69ea3f16baeb3a60324354b51d7137978c9a8fe0c39f353377f8c29bd84b3694d0ca30e7c67bde434551eb8c80d59e7c16baeb3cf475cfc2c90aaebb4acdff372cc1a0cbaeb31719a12ebaccc6fe61c52467f3fd662e5a1abaeaa2945de49a7f308fe7fa6ef591)
(br 147
(br 162
(pk 7 11 0x3fc3fe8e1cb4ac10ffe9b8bf91fcbfadd86b0e5a12f0fea5be477e933df05c52132d336bcf013faef12acbf78baeb44689b48be6e33e44fb3705f76dfa3f133ecdf4959de18cf6b53e32662cdd84c0c2279b8cf6c553eafeb0d)
(br 170
(pk 6 10 0xdf2bc6715d8ed8ad487c39b75a0b42a3289a7ccf3c2b04dcacd5ec572f51462f0f89517f2ec7632c0d4ab289a38f6193da917af6522667e1)
(pk 9 15 0x2f6ac2f9beb239d81dbda28511c2a6489397c2f591f3e2d09f525a131684c34cc4aee169e3232fc278a94ef7687cf12bbd7bccc079c1d723bb123387f7c4ae872eb30b84c59f8a910eaa453141917ffa319f191759eb0cf8cc70d850e82b1a6effe1658517589877e872fd66bbad495846eb7b0f1129f396b076d76c2f7acca9331dfac43ddcf35805afc50ecb08746927fd5487d65612f0ed7df033c5d17bce5f4cf9da80467b943bb1988e32c176bcd76e60efb725766bb7217cf04fcf5cb351dbeb4096a0a964cf1ac3bb049ae332d1312e02ec660e44bb017319e67bb09b96fad3d78751ab7c6a453d9beb42a6fa55640221a575b50d7fd1c4c2abc2ed8f5edeb9510f8921fa579012ddf027e10d77f5c09473519843e24e51c7b3308539cfb713d1d685408b9f6eb564471a91ffd9e269f169a85c75c92aa0cfa75210fef890a7fddb6a5b0e3f81245d147a85dfd0f8589af5d804b77fc226e35d497ac53b6532aec43acc9be950350f8792d3939afd750ffe2554b3a9cfc22e2e89b175bbcdf67)))
(br 151
(pk 8 13 0x21f125bbe43ef233a21568af8661fcc9ae544bc67bdacf5f6707aee50f8332b99d1cf1def731f3851f7ee50fbbdd9cc0968cd463d569b3817f2dadf7b2bc044d6439b696d3c868efd9ccf2b5b5cad43e3d9d84ccedc3f842f6b21307fb3bb126784c19b6e673c1967bfd32d377b3ebbd087ce5dde82af7876aab72dd68a6e76743e7799e7806ad0a812625beaa20d132b47)
(br 146
(br 162
(pk 8 12 0x1909bcccd66eed8d7dbf3353d43af050ccb7ceb35b7d30ed987cc64277a3aecf14b9f0a873d9349e91a75f4dfa3b69b8bac0075ff09eb0499b50d36566facb7cdd872eac7ee2ab424099dbc55476d7ea15be4590918b4afd75ca534c91e6f88c91fec6bbcab6a2e0d57ea5e448ccf799869fa12332dc24f39c282b85509bcbd67ac27cc19d6a56705dac9182e856b450a9481a62eb7635a6e06f884f9bae01fac1141e9bebfd130b38709bff58cddb5f7)
(br 177
(pk 7 11 0x48cd476da91fccf53519ac8b477bb76e1c39473b35cf168b694a32b2f8721707cf3bbdf23254d443af1d4ed882f6d70b505adfb77d3512a0dedb7ded64ef4c096b5aa3244675c75ddb41d46adf75c6d519858eb9fbf9db16e7bd9de7b1ac1a7b27b74f76ffebb359dab3918999)
(pk 9 14 0x6fad7fb59581a6fa8fab5a9c358c6e568cedf3c39ffb58723321c2d55322fde01765cd3bd5f2b99d79e21c8791b919e299cc25c90e3991b9f23a5171e6877324687678b8259e8714dcad3143d7315faeb8e52a53b7ae3ce6996c534defe68ea15fa6cf3d7297161c95f5d6a702ee4c559bd42e24d3137175bf45a5206f796fa9c8b73d14d7e69b1427ac7a85c49cc3ff851c15deaf721c890644dd873d41a73799cad04c4dd379eb9181987d6069dee568b41a679e56ec155c8e487dbe32fd4f5d7e3bce71d43b727af232b1c8a4ed7e1cc9f5a3bdae196c676245373232de854e2ed18a639468a6855a7baeb7c77b97639133d705372332ddbeb53f9e8e0877b9e78ad71d8bcb8d52912e43b43faed3d615ee5ad0eec72860947f321c9f52560ffac91a1dacadd8f73feb04d91b95f08a7f91958994662a7bb5de263d6122c2f666a4c8158915eefff6b80b9073fe566615ee4b3857617cc83759967ee9a2f98e144c97269e2ef269953aedc1d3aa8767e633cfde5daee434dd8f72aa7fcdc8b85fbb331feec8731a90caeccd76fcf4f5e7b5)))
(pk 8 13 0x3df5e7dd9fe8e0b79f3c3c47b3343e7af9eec7aad1d9999f0fa3ef873d61d78716aebdf595b3c67954ad1fcc59c5a2ac2ef8f15a171551a17cdc343b06bdfeb8f7779fd637cfaec5565b96e0ddf7badd23bd54f15b9e7a89f66e1a1e46d5551bbc5ffcfae06bdf3facac4288d4f86ad1fe5982f780dfafaccc88e7b73d46fdbffb495877b996a9c086491f7999e4f30b95bdc7f77a36c263f577fbbae256e731fce605c8ce4616ee4591057b5dcdcafd45bb92ef38119e9bd0aa2e7df9949e652e427d7e6629c43a9cbe2a958b8cf9da81a171bed3595534bdcef42bf59bef9a5e21ab4d2cdc02af5b7c54696986bdc5d68b5499bf9959a47377ac8f669355fa933236d)))))
(br 105
(br 147
(pk 8 14 0x1be7644d47b030961f0473bc587c02a1ff7ff1cee58766b0f8a41af5337b07d6bce225a088321f5f817df486b9eecb0719154e556bb50977f9c37dee478cd9c5cd62b8256ce32c436b81437daf8bced5461f870a76295418efde1d46c52a9ee553dc8a55b7065bbe0d703c516e0e8f7d461f047e35a87c6abfb38b4be447ba91eea5de3bce04418147ba7d4915cb33cf18aec015ec29f9d560db38746b8c85c0a5266d40d7b87d22bb5f01bee7bbfda9d8148eb)
(br 156
(pk 7 10 0x3fc43e7bdf5b7483973e2a79cfbf42d60bb5a8b7c7f94db50f94aa98377eff3b5dbaf8a106adfe3b6c8c086fbca9b6b5af874ed7df218d7ffb68fddfa16b09a7f50efadb6fcea7076d2fe069eeeef2a4e3795b15cd60d725a2bad4af91)
(pk 9 15 0x14216e78a5760fc0feee3d26a462bb588eb711cfcbd0c576673f5c3e2d1e67def1dbd3bc7b9d8bd29eeee6a44a76b91822bf3dd8bac397c614cc74a4b6bcf17bde18fbc8b5413ed4fdfe1dbbd9562eb1e8642583b8c65adec18f5879152660314ea31ee0e463238d4fada87ab5f72235f69c66797e0dada8d7ee3107b522a57ccf03d75b998f70793cf03343e7e072ae7a3875e1c330d72dc47ceb7cfbddf0438393aeb779e12af7777a1de4d32f7779e665fd9c6be721c8e02b67cff31a434f772bff59c6551eea4f731bbd6be0b3eff3c633ddfe257e06bfc0dbd18dea3192c9a673f59991a98218b8f5a8fb1e8d46bce3cff80e463d5fb7007ec143ce0d2309b700fb9edc919903da34a4604e33fc647abe09f6325e4bedd14c67f06e327c2e57b7c9ad733421fa862e02ffa9b90f9b4ff1eb5cc92b83c495aecb87e76aa70b45bb37bbce22bfa9af9e93bcc605da81afc8ef44141bdaff0c2f71ee0dc6be33d216bdf4c381eb50195f6a3d3fbccb78d6e1e6aac6ef23236d)))
(br 125
(pk 9 15 0x144fc0f6dad66a3b6939b5ece2c98a3da12bcfd3979f78fcb08ede7ac3486bb2aed6ab06f9f781a58759fecf7a1ecb7f20da1143befb1af98f6f23ccad08f6dae21ccdf53422916f9a1abe8d5147af338de60371b553570fd53be1e86fdba9ed2bcb752d68466bcfbcb700fc60d799854e9b6a9c08723d29157a26fb482e06acc3681ab099f7317d6eca488942212adc062883128f1719cf7c09e41a55b5b70d7e31a833122a4f55b80bb8eafebe61bec09f695062203c7e0c2e829c9c655034d6a3db68857d7f5390a7070a7f452a762836a08a03a953b5d61bfe5576e0404da7aedc32f8cf17d7d79e7a949fac5136a1551aee521a47675f3c47dd13b239fb58239fb5e28a7ed579e1f91c33e8d8aeca379b7d7b398a0d2937de4761ed29be6b50e2893f0d545d8a1c51eb88961f)
(br 101
(br 147
(pk 9 16 0x2587294b73c0f5cffda8f3d0ef3bf2601dae16707cf27c6bc380f3ff0b5985c1b50e772c22b77c11e335089cdbeb32d935f8e35a0b5afbfce089ceac4bdee45441a27e7d6c9e78718356ecee7f0c570e5a1dd9681323e421d3475af3885766a5a077fae5c9f901706556bce35d0a3bf201753a68eb5e7d6eb8065a9eaf7e86ba1c9fdf0bb50f717a22208a57a77e91c0fbfe6ae6b025e44d1fc25602e79a222ec027fad45e543c9de15c64471ece077eae1c8bf846a239e0ca46b8c2e261a09fb911aa1ecfad7c1de72eadd47ec9784dee44e31af396868e3fb3bdf7ce227a898263377c1707914faa15c7ddd2ef3bdcbab3431337c45641d67076d9e261a444d3181ddb0ef3a35aeb147be239ec5de3fb525111c0da2fb2b01a8efb01a33eb445c4c0d2d177ec1bebcfe137c32fd89e0f7777d5e4f652b06532f70c329abbe957ebc8887a90e779c750d54b9ccef85acae513aadc426a1e65fbbecf7da9ba3ede77c17cf4f02689aca85411cf24463eadd0f858cf7edd5ba1b96192e9f4ba87c6a5ceb3abf7d2ab20f6157ebcefb3c3d5ef7d9f743d958d5fa2f2a86275733)
(br 151
(pk 7 11 0x1dd6848ec477d866d73447a660cdae41a66051d8b681289d99d5c192fcec2745c99dbb5af88ae5fd9dce05dd80bb2eb95dd990696e76065d8bd5e887387d5cec0eeafdfc63beafcf2bef99e79aca32dd2a38def7c4f4ad13209b9d6ea3f6660cfa355faad0b7a2cf320b8b795edbf666d63d25767adca27aef8ee719dc0a5b8986998cf09727d805b7853f79472b)
(br 146
(pk 9 13 0x1fef7f25588e22efa1678b9ae39847fd0e0261a468471a35de44ef3d6803c7aa3d6d44335ab81294d45f8699e2fd9eaa07ebf722be1d91cd5c4468b8abe35ba35deb40d5bb4ddc88ec0df30ec5fbc0c8c7b9101332d47d7f76991ab01af76ffebebad1ae1722115fd58461cfaeb7fccd438b2762e5b9e3b069fe3b11ab8b8f772cec4295d7e417fee0d67915f1d888eda8d423c29f5daafffc3569b5cf71ae63d31c98ddaa9efca951a9dffeb0770fac0cb73cfcac06b888885b71a868266a4570bbcfb91ff1ee3fdd8b91026af6a77bb1aa8d31bb170d0d5c8d73b461afbb4c895c8c32a46ff32191318cf3ee19d376211d96e3bb096fb91d6350ee8c3bd310992b1a9a6edc426bb7b91ab99a760dda8cd3fd9ad5d8b824b92d7185cc6ec34196bddd18718986827ee3fcc82f15dd91cf33)
(br 172
(pk 0 0 0x0)
(br 156
(pk 8 14 0x7106829038e6076e1e7303e9c9a1670a838d7398d772df5d7df07306036b80dcc1dd701addf007df7fb5dac39cbac398074b6e6bef9ad0a9cf22208d398bbb23ac4f946d71ea0e3d41cab6e13e730732e58e5d134cec88f76f97fc6721ae778cb97bfcf6dabaf8f7357107e221705dc7cff816d13f4b77cd7fc8c38f3be7111a18ae3bada0d1565bc62d0b9fda6ee76446adf0323)
(pk 8 13 0x3dce5c56e0cdc7fc330ea1255f6024caddf666560953c8c3899818be3bd499ff824b2b9ae17060f417e72b457870579057061725e05d3d2ffd01e7f0607b76ba9f9e8402328df63d332b29e46d47986acc415abc8be33fb0a4b4af7ffc35979f65a6bff0e34e34324b6a03d555bfbb4c3baaadf7c05ff61cc5ac5791911ceab6af202436f8038bf394b50d5fe3d29333205d0dfeef17e7296a1cd19482cf1efb4cd5eccc391abd99b9de6dcac165cde7a639c862ffae98100fce73854b2134a79cff5f1eb53239c040da803039f79da829072d3ef3ef878d5cfa76ea70862ed404955b8f6d4ccdf21b5590fd7b5b99ad1fae6330ff729f4192b8153bcdb81361bbc5dcb4382e3e810353b5e7710b219967f56fbef72357))))))
(br 93
(br 123
(pk 7 10 0x93126f37731711b3d59377efbb4cf32db68b44aee62445aab1cc6b0f4635149dcc44542eb48db4ac0cdccb1927377ac4a2adbe2909b50635d67bb4c1a699adc6137b76bee3b868991d9c39b8c6ff1bdce645480b9912bec0bfdb53dd2ffd76dc6d56e447b6d5f)
(br 115
(pk 9 14 0x2da251e4b47f2f6f911aa1885ee39c1cb77f2536716bcd266a351eb897cb32d6cf9296d027e4b43566457e145c79bf9049c61f072c2fe4d4b48c3bdca4adbef25a2d3b168b77cac17f2447e172d931ab7e1f11cab5185da958b48538c35be567d7047e48afc4752470b966f7e76a51910d5be8efe353c9dc8a2be39285a47f2c50d4346bee4422770e790b88e6ae200d985cb435c547c940bc38a647c767ff0637b8bb51e2b4dfe79308e77463f73c3e111468f0f89532e5eb3f309a388d581322be559ec2eb767cf1a847956980cd5cbc7a02b571034790dd36f910456ebab73e84fb28bb1e47a87cee02a397c16c9bb3670bbb3d5c3e8f9e2e9979e239e64dcfbe3d566763b5b2609c3f44f2fd3b1c6ecc55c7be043147afeeec268fb3e4be1)
(br 103
(pk 8 17 0x7753cf3c4f108cf1a379c947200dae4bce051bf42fb1ae066fb97e13528d56d9c93270abf581d4f3c23d1946ab59a4af2147dd9e6b565fbc9fe4b0f8a9830d4188b9616d0739bcb2aa65b4e6c622055e404a0fbeb688d4d67ab8e30277e104a1faa60c71d4cc48afc2245422d9d8f5af823e278b2a1c470d755fe885ab9647652dab8415cb57a35588b18d406b96035cbd7e5fc7b1108845e57ffe35d67e1ca1e8cf6ab15776f95a7b9bef735ff1c7bf57236d6795701be5687b3f063dd2be4c63d9febd9c22763b2388e77de6f92532239fff803967269b8cbb0f4473c1aeb39251bf6ec625925baebfcf339497bc9508a4f7ccf4ab185afddf4aa4a66af532b)
(pk 8 15 0x590a6f219f75d3877c5fbcd17335086e5984d4f736754dd77841c67b947b0bb00ee26be6285f76e6a09464d46b8afb711e887c45d86bfe254e68ada0277e1678f57c792a603b9969fc4bb1fc1e83d85f51df9913ccfe03628f5a87364a4ea73a9bb2daa2227aa8adb0a6a3d073767f72c397622b413844eceecfd3b6aa23d87ff093ee95351a9d70d1959bfc89fe9535d9ccfd4dd8d44553f3088c53975dd9aa547695a98f75872ec73e65a1cb596bb7987b53cf2b2dc73421ac350e560e5eb2b6a10a6bfebf07175dd9aeb6791c940a1dd4c6a066f8956d872dbe10e9cf596ecfa1e7))))
(br 165
(pk 9 15 0x2da560301cb46a0c0452ad03a98fd18d681c0b167494607035d18c0dae6439addeafa06eb8977c7d67f980703b7693a77e81c926684d270bdf1ca61127fc190cfd73092e6694d039f6dc090c06163038799385bafbe250180e04864ddfa1903dbb5dadb79c72cd6fe5a2d49a4a5b5436e0c2549872e8e4f7d6d094c2d6352dcd41b5fe8f3d66f894357d6b83f386fada0e06735381027c18798fa7016b35822b706928446a03e7b6b96e9ff4e7032419aee311495ac367f1d622fa0ebe6784ad1889ec2b928e58321f46236d3eca3cf3d81e077911d2a6bfac55c672dcfbe6a5177ff7929be6f8d5aedc3c8be8ec2b679f43d9965df01fbe4ab7df43d2bef93d45968d9eb75921f0b3551fb0dfff0f6923928a3cf01f9e9e76d3b3832992b1bfa48db52510cef3c01d4bcee3cfdf1eae7dfb68779e193ff8f7c8d4ccd4812565a31d91cf0928b5c68cd246da3b518efecfb7df0877b6851b2bceda3b6fbcd57b3de9426a5b4d5f6fae2041f68f8408a5aadab8ced6352bf23)
(br 189
(pk 9 16 0x760384bce02238b7472dc4bbeb6b5bcd48b5ac5bdb4f16f89406d607c94d20947fb5b6c39bf9fd399e79eb59f9c25732edaf335d2d6047881199e60e158eccd42f3f2c28f8c2e2b7333d92f380af359c0d55becff5b7c49328f67cf2dae767d09ce473eddf86c315d246793d19f4753d33c3315adbe143a87cb19296e7b4813f6ab51ff856f173b3c5d561a0cfc3f650bc347cb6100ee2b3078330149519c7fc012384737980b9648b9420ee24f567066f1786dcb681be12b678ee3a7a3e75105873de2cbc2c7aef9cf9eb26792a91954238b3c766a64f374f5638968d425968f673ccf3351702b52d68edb234946b5267aa6296cf23331a9bf9e1a84ab6b9613f9e66a543ce35094a11202fcf9e12a8423a93bf0c981a0294b67331f6ab8d092dad64715d8c334981b9de4f373a7c9379e6e3d4d5441a661cf9e4c3303d9f3c14bd89031d84af35b0e5b8262b80b42337e9ce72cf287ac9b9f7cecb74753e13f)
(br 85
(pk 7 12 0x1179509ac930301a93f2b0117e69785f41aac8b3051100d8792889d98749d38d6ecd2b69130864d4b6915997a9330cabf1c46a615c2523a52ab20679eca1aadfec1b6d0fb9bf86f41996e7adabd78542642fd657a11164d6f74a860a3496df0a842d85cb26dc3b8cf497aa197a4f960b9dccf5b5e13349bec69e1508918be109f332d03e7e4a24cefa5422530c57)
(pk 9 15 0xb7b68d5be2504a036a76af6db0e2576a762dad739b7c4ba424b52dc4b43ce3c5429204f579b9c69128ac45fd48f5c945b53cf2cf57da9d24988becd46b0ebfebf509fa4648c2232468ea0dd237f3cb3f24648d9553246fe7967f5eb8a523248876b92c667fefc7648c93ac242877ceca4873fe748c4a610071ba2bbc23c2ca1bbb548f550f696d6a12c8d250d40fda12aa7e58d76b78a9e70148cf0c577f36709402d0bc27eb233dbeb4918fdfc9576a985a05ce40bfc8eda1beff23f0de803b680e7f8b7e163706d4ec6adf1bf6d871c2f7e844bce0936f420409761288750b3f9c2405fc128616f083ccf50f6d4f412d4d255201153db317c67daa4053fc8c6cf6e6a1be6a25e7a1066efc27fd3990fca113d37d2a6af391cbc53f681a83096879cbe330a57e47d3879b89eb8663f75d928a4efb57e1ab250dfb691b5de80b8ce5fe5802db84b2339c6e1a84a371f97c66738255a123352291dada6612c8fa70f5d9cd56d9186f7a6473de945d83376521dcbdc45c44665f8d0fd2312065d99ebd9c19de81a2966fbe46da24e2b85202e799866cfaf44992ff509f4be8ca762dbe7eff3e4a1dc8c7766e7715cdf6b37e879c4a6163)))))))))
(br 125
(br 151
(br 172
(pk 7 10 0x11f45db826c54722c2dc7cf139c5dbeb03a11aced1e478f8f762a3b5c58736ed6bfb38299f81c558383d2796f3ec58f239f8a43d09e859258b1ebe0c135d192deac433f82686931e778a0e67f09c7e7e2f5c3e16cef31d0b2db918ee16859ecb6b40689ae91e2dacaebdeb8f8e50e38d654a9427aaea6ac0d208ee2eb2e91e9e0f714fe1f93)
(br 112
(pk 8 12 0x3b6f128251cdb831543c47a27b171e8945250793f3ec50bc78305c735b7a916c50d8b89e1f1fac0f715164bf7c07aab4b44154761e280c0fbe0f40c2e07a264ab9165b760e6b6aad6a5bc4b0f87dafedc4f021beaa72f1b70e3fd4f77b144ddfec5e33209b7fd9c81abb5ece0b81ef9397ddb8a46f362c86fef279bab87a041e8ed67d45485c3d320aae6b23992d4b8dbc4b6d)
(br 107
(pk 8 12 0x5b53c4ffb508f4760156c725fa14e7e56a4cc739069f4447b1dccb46b035187c7a3f51f8e5a13ca6635d1ed0e298e22ffd8e5b21f37e2fdd4b1402c43f1f8a3d288151c4992687d7e7943f168e5900e1f49b58e5ae2f3e16e8442df3097efd01f36becb68ffe12572d0bec06f2bbcb68f7418f4df6795b84d11ea79b295ac092ad10fd128f4fcf95687cbae5e51d4847aed0eb5109028cfa7aeb140e13f3e00b5ade2fe8cfeb18b432662818f736f)
(pk 9 15 0x687f25bc63fcb3e16d171f0f80b9919b85ff4e7cd5d167ebd469fae39171e43b385b45a3f4c5f82e013fe37c8afe17171e261de92047f7797fe40224c8cb75785fb7f1ffe17e369efd4a7c5f6d087b792162b3e7911e2ef35718ffa76abbd51e59b1d1eb79f87c14b0a2e97ec6656bfe8138b29e3813628102fd8ff53c04b75b0962dcc04fb844d8ab6c527fbf2c8fe64bf1bedfd59f90b602bf74c4fed005af06da2965749ffa1b5b130fe03efc7391aee2c7d09a633787cba47d0f89fec781c2cdfeb9add3dc60d974aae6f3fa07b443e2ef21e4e7f55716ae064b605e6ae43b380bd5c42c53ca3d1c5ded23f16841bed1098a8e398177ffd0905c0e7308c32077357d9c4789377b41ccc8b82e8ff357b6810f273a100db51ea2cfa78597f23cedcf162c35e7d3c7924bfa36af1fef6f))))
(br 146
(br 159
(pk 9 17 0x2dcd5fcf6ab81790f3f55b8ca136a063e0336110bd82162a385ece3789cbcd868c08584bf3f9268d8aee1f28cf737efdf21fa92a3828496509d7b579865fa431f072924bf656af308d6a5fa7af68de63e1c7465283a7a45156a5fdcac5025b8f141abbb79c3e6f5836e42e9ba213cdbdd1c5d2c9b5ef9ad1c7eaa1429a8368e6ae448fd863bd3284bd76261ecbf6512aedac9153c26f76a0dfa9df9eb538d304c4113591d720c15e65fdc125a7a96bf425dcabf2193bf4bc1bc74bcc22fcd59427aef63e440cfbac82ce612bc7eafcf6d597596de809e52fcbb6e8e315dbcf5c3e0cbefdc35590e7cb8a6c3f5e6c57bd77a04fcab80782e42f557b6fd73ed2a79736e098417ec64db8dafd64644d1b4f16142afef47ba69f5c4f42cbd65b0cb92e838ad418abf18369b867d56ff68f0657a0c41c5490d86f148fded5b50210d2554fa823b659b17f78c5927a2982b97fe2a7d65e96efdf71377ef18d73dd7aed9dbc506d4979eed316675e0957171c3609a5e4dcbd8525e6de7dc479aaaa0e2fe83e9571d1f8bdb0c70c95fa5fdedf5915f)
(br 163
(pk 9 15 0x7229a396c586b163a12ee4f6040e51fc4096c5a1fc722cd207cef431de72ee466c2ad18e2d4dd8ae5e51d4e3c9e68e126a0bc385b9ed0f7ed709721747025cb58b08e6ae4c7f335d2bfbf1af573f411b158d31da849e62e315ab0bf91db231cb2f6476ee6de07bc18ecdfb5bd7a09b53d77b43b71ccb4c279f6e5e88772c92b77f0c72eb3521c93748d75bd7a265ef9b58b1da6495578c78557e7dbc3e28c26d4a3f331cab96d4bcc60aee6af79b71771c27fa3fbbcc51cd1e387f2922997eb144dab781d601dbb5877b5062eaf41eff6bacfae7262eb031a1fe0da8d758d6647bfe3796b6f02a455dac0805aedc4122812f4198bada89af8c55e86b5fbfd8b0475cce34b819caefd6a45ec141d6a0ce52297ebdd626be168bd5ae7e4be0bc0916deeb73ebbbe46b4bee60b742b7c864de3f5bf377984cf748cb45abf0a63fb5e5c51b99ff1afae3d92546647b415e74ef71f5c591)
(br 165
(pk 9 17 0xd9fdc8111c073c5fc096c7cf220ae492db1e1ccd82485e619b68b82e195fe2e47492ad8b61721ccec5c768fe408584926a6cb4ec3537fe8e639f92159025586cec49e6b63f7bde16715e6149fbe63e0a524ca9b7f5eadeaf16de6dc51b17f4fd57b96a8f0201dcccab728e3e1f363cc3f977ce5747b78def57e852e71e6c09e63f5eb0d1e6c124ddbe3e43ac1dee56c7d0fb5e79de5277b938d546fdb89e133949e0c9ef52d4186c779b2dc195927aadaa9060db50daf7c81b6b5af81222ab442d5bbddc5be404ccad4dbdc099dffa3d6e42b8cd3b3610c7adcb73576d1e4dffe64825e97ba6e23dee9672ff47626f6e8ff1cdc66ed37f34c4cec79fd35026ab615ff5db4dcdbcdbf5c7c01d1eabf5de2214e36b6f2465e9874c685f839e305ccd99ebd1fa6b839048bfebd36260db79fbc606ffdded418b0f288f37dfad4af8ef5a2d16e76b7bfc80e550c5de0e066d7c1791)
(br 169
(pk 8 15 0x5e85b36047f1b3b67efd778b98732f5ef58de7f9bef031e4b855097316f211edfde3f028e3f4d45c778bbb6b411aef5a1be3e4137a233bfc476247f090a6e6c476ff5ea3cb6b7b613d6033372daf75837c1d647aa83be266e3698c78c6faffabdd78ee63be347f9ff1f0759b08d8fd659b59ae3d9eaa26be1f80cb68df23981af82f22022b7be5c35621551d1fde5a3547831b7f6bf4925a36e71e6bdb3f4371f77581709731db735a0dee5aa96f90aa590973d6462c12ce7fa51a09b8f87c175df98eb8f00d8b591025ac8ad799f8241fa92e5ded44db1fac730d5fcca3c2a9a96d77f400ebfb1fac18c7b99fb781a1)
(pk 9 14 0x8f03e391e3f61a3f85bd7fc77eb53916d79e398041be611ed7de0423fbc0b5c59bbd31de48b0357c37e477a0b17acc222c4bf4378fea14bef1fc85c34da3f5f7839e3eb9c23bca5dbd6d62c0bcf273291fbea6b6a6d7ffc5225d4af852be6b8b360cff8674f9f7221b06b3c1b06adc4bca9c791cccdc7af6e7eb58b36f306a662f3f59160cc59050f98e3246b7e5bb1dfbdb8b37ac1ccdf91db3639ce1350d9af7c591036d5cbc86c6bb7e22a8dedeb53ff800c69cdbfbc1bf26799ba3c64730947c13717aeed08a722c47c6892e64f2dce637e381791a3cdbcef40f78f51fedf52d41839b79ce3865486bfe07479b02bf6d17a1b379fb7bebacab29d1c3583a4648daffc6dfe0dfd0303c16b6a32442bcaaa08da6b62bd5f168210d1201ca63103aac48857aacade3237c829cbc02c02ef4d99e7626e336896fe30b3ca1d4bef56705f937fd5e9b6bae3e3c8b9ada8175a3fd6f91057f5c6c5910f28d318b03910a60bf918890475bb9131f0353808368f17e597f824968a463e0c9b2d8118e5be168f5d87c05fe39bfd17ecdedfb51e6a0df69e6937442a35fc6ae4597b91c5eba113)))))
(br 148
(br 162
(pk 8 14 0xf16ac75f11b4a07b4b1f2e17e9af575ea5cd957521eaff1db417a261ad70308d4dddf1e17e261a2e04c2c8901189fde379efbbe3eee2fd0ae30135fff91a75ddf1e2e1fadee6f11bca6138b518298dc0bb8d7d578b2e06edcb68d55f4a88c56afea3c7bdea2e4582cf8e298a91fe357ef0b6b72aff9fd0ad0193fbc6c707e45e81cc6ab97a5931b8c0fbe5eb7cecf1abf785955f7c47d5fbc26ee55d88bd7fafcf67f9e357eff31f18a7e62a5c77d5c271f5a388f73fcbe2aae13620b7c48d0fe26bfc71447efff5cc711685f14f1abf785faaf6e2df11fe264be2b4f1eafc82f93)
(pk 9 14 0xfdc80f5a4fe1f076e18b43e42af6d5f0b7b09b26e3cbbc4bd0e5b9d084e1cf593eedcaa3d3f1042ebd130646d4d5cfb17a131bfd3c56179f1eafc3e0e3c0b9ceae38944554baf8bc3ef37677a5c3d1574b9b12e6c7ad702ce927d5d4883052094bd482ca6c9a3d060971eaf8b8ab9f5c9af11eaf8362091bfe357eae246be01dafe6e212f612693d7d1f1eb916e1c5611c59f0eef8f82716d7721703a112feeab82426e21e23d8f85c0c1eaaea6ac710738ed718b4262e7831e9f8aa55de2e5c6148dc2ca9ab878a7a903361c58227cb8f4183d175f87da8f3970dc1fcb5e71fefbd047adefc52ae2c83863b541b8e5e1f0e50e438f41e3f9e1fab856f2a6fa13b6fb9957eff23c596df143572f7ccefbe3ee212ba7ad8b37a47af7143cd3d6c315b01bccb4c63f1684c73c9cc0e3cf2ab3ed420c62ab2841acfbf0919ebd62836a3d3f93))
(br 156
(br 167
(pk 8 12 0x110089ea3d3055f30ffb9e6dade4e1c526facdeb687928e97140d09e44dde7dc519eddf94a2f8b0fc780bf90d71806ffc7f59ade4022f425085e8ad08fc55f47c3bd8a2e95c8f90cb8f80def1f81a231fa53c4e604ef6b39f99302e0d0ab1feeb24f14a5f23f5a08be2c3eec0db55f751352784dc5cd6da07e82558f87c1047b855575c3f1e66e6fe8c3064a300a1f551df9facc793e87147a21f58cb06bb71f0ab8fc150eb22d8d6a743f28a71686f7dd05c8f9abbd0eb6d58045b8f83d87e8d3c76c3a5541598f23c775510e6bc7eb2d3f00fd65db7b39c7eb3b81c5f3)
(br 162
(pk 8 13 0x52f30a6dd8fa431e84de23a8c7af5ddfbdc3bf2bfd716669a9ade5bd7ffc7348de4295f45917e748ef399a47acbfbc3595cca95f0e6efa13bd9b865ea5fe3eb8bffed01746d28b4183f96e9ab05c0c0dfc43e81742b7bfc82f1d82e975580bc6bbfc568687f39aa8fa1700bef1fada10fab583a87e7f593c4b4535512f553af88d5eb8c8fd65ec4bd671e76142b388c335ebe9ef11e396e78e1719e99e815fc48f175a0bbb0b31e4be97ff3ae2c6b479bf77e2a86fe3f581b4775e3b982ee333738ddfa75bb5fc503b6fff3ccdf797fd32d85fbbd69fc55bf97e3bd6f29bea564ec77eb1dfd5dbf3d31f1df4a5a061be1badeff20bcb73ca09c608d7ede1e36e32ffd6ec2c9bdffc67feb52bf57)
(pk 9 13 0x11f6b4fd3051bbf8f10e3c7a770fa4c1e83f63da546b21eb98db438a01e1f7900fbe76b6b1c7745cc71f7bc90407d30fb59bf5721f796b1ba914914f2a32e1563ccde8e28f40f58fea10c7b8aab9a77ca5a30f8ed55cf23d39e2b6db75f073032600a4d0b8e173bf21bf1945d9a70bf4661f7316c64f38bc71db1df5fceb21f795f10f8e68d0b97fe7481a79c77996d4fef05d163ce2f1c7f7d7f3afb4793ca9b685b0baac3e008dcc0c986fca48f046e6b277e7bcef21f79c79fbe75d5dbcf7628b2c51178b1fe211eb78a63817318f755747b799614b1c046eab824f8c7a1cc7294a63af615924c7b982c38ea524c7b981c534c59ab8177323c7b8a0e84df351a8a58fa4080dfa54f687a3482e861ef2acbfeae04df059f101eae1befa90f57f8eda69034645966f6fda47b7c2ac7b9a5ddfe391e3d1542cb1e3f5bfe283d47a3f571eaa1326f02e9ba858e778ad302e6f765b573147b441d3a9d3da1eb4c6f2dc170d70bedff06f735938cdea6af6df2a7)))
(br 162
(pk 8 12 0x1aaf9f6edb506aff181a17770fe555bfa837c8555f09b8b8b2de6a6dc46f7d8dea58e371ea3c54b563af91f065fe1c2be06e351e9cd7ff78c7185d7d1f7716466ac8bb987ac75f83d295507a0f6ae5fcfb88da5778fc6abe1f63d8f8fb1eaff18718f8468f63eb212ee638340d63cae0f45fb4833be8d67cde852f3072f376fa5234fef377798f94a1fc6f4f905e795bb7c77f186bf18388f1735066c6a6f52bf57)
(br 108
(pk 9 15 0x1de2fffbdd498e1ce6e95cd7486bdf23bd1a542e49e8f16e7af9d2036341737ade3c378bbee46379646f069ce381be7a7bef46f3980ef49e034de4f52f3d21c7caa43999efa10930441371a38d55ccf24ea73e31cdc61e5ba75192a7fd4e0de731b8e4148c6bfe6c78f181a6ff2a57fb439991cc469cff45c738ff2790e36ff2a46f7e8ef1747f91e549936be6f9a76e9d52ba3f7e842afcb309f749fa8f6f030a7ace41278b0925a41f7f286f431747ff9b0e4de12559e30774e1677d0cef1b7939b79c69ffa0e7420cdf1ea447cea6ff3538ef3bf4e68ab3ed1865fbdede3d5fade0b9bc6f49ef0d7379913cdf56b2fe3f9a9de7f8637fa4d8cdd3cdfe77b571f66a3fb2c7c72a13f13de23576d08fbe51948d877a065b5e546f1a7c7c355908ab2bd8622af53eaea723e7d89ed65c4d13c6b0c6bf66f9497bd5f1e9f6a10bd24bc6ab6f7fbeff4a1b70fdf3426f8f1e419c8abbfc5dc2cb72fc8daa3c47f79574ae6a118e52afbeae22a7bfc1c6891f7851ffd09be3c2556f426f45518de8f03efabb99b11f463eeebdc454fe50d63e91a3cb743195a8d68565251e806def187dacf193da8aa598ff371)
(pk 8 12 0x76af8ffc8a43d5387105e1b155f63d5f170ab93dcfc8fe841efd4399cf9ef076a2a7b5973f342e23f05e511907be4f2e5f6bf6e0c1b538714dc93fa0dc0dc38f8f7ec2e3b7d436df3f44f53d5cdf1ba909ea3ea27af5947a0c0f57c24fe523eb8e5ab52be0d8836be2ae2c5c2fd36be2e1d3a98b0dc7c4855ccaff36be522aca41c5346710fe217eabd95ca3d8fb5dcb5)))))))
(br 113
(br 169
(br 156
(br 110
(pk 8 10 0xcd18655432d4519561b484fc13999df0fa73a34390d542aafa1c2b1e47a7b520a1cfe43a7d561cbe15860cf853c2d4b99d3bf9285d8f23c5c23fc5cfa7ef0e7d3b91ef1e3ea347fef319c2dee64fe86f76bc3efad0fed7694d3f94d0ef235c2e52bde1cb479b0bfc78585af0fbf2ea7063126e9b3648348778996a29d0fe78e62a8610ec619ba6e8426eeb89a87ba5d632abddac7eb)
(br 118
(pk 6 10 0x337487637bc7874ee629965fcec35da90e2ec3d19eebbfae7ae3de4d9f9be288b98ce6b7761cc5d04738f36be23c32af5da214b1f754472661bb105466332ba6f25)
(br 106
(pk 8 11 0x1d82e78b1d6868e598e0d4781a66c23ebe3adc8f23f1d372ac2e5a1af7ac62ab45a02ab7c7581a2f2f3858655f9297c7bd992f1966f1e445a177211ff5c2efe0bcb81be178aaaccdd6e45686d1359682ac7b7c3c63d545514fa7c7730b0cb9916675c490ac7b7d55fd4e05d548f16c2e3f58558f8dc7153d19737791e2e97d11925e2789eddf8f6e9cc8dab43bd6954c8597b358b3cbba733a4fd2ce99d392ef60cbaeb3558f7f22073a9eb0068bf7ad4b8b28f7ebf99b09ba1)
(pk 8 14 0x1a4a6319b29c299aadc3214d8caa6aa7c711ee60e6b31e33eb639c7e3aa83dacc791e4f1cd36b37c7b715319b0832615d1ce1d8ca53523ce65649cca57206f79858ca9ddc736399d709a9931e723b638967f0563dcc8f29aaae99f5d087f730c79bf30bf73164ed8e960d19ae67e23c1aaa7b7f034ec0dcdcc98e34d55646c3623e1d548f1cd6dec2a7783f8706bbdfc8f69addcccd089a2fdcc185d70dc1fcfe1cc47de1b99b08c73af1e2db1d9b86bdd7eedb1d1c247f798eed9651f928fcc231c1b92bbe0a25cb39b98e3701a4db8e06bb2c984cbde9154590c46ab1e91e3b981a1ed0eeb8f68731c687bd237deefc6238f175a1cd0f1e778b275dec63c3bc4f6ef551678fef9bf9cbc8eb))))
(br 151
(pk 8 12 0xfdbed79e06176c7d9dbf7a6b5b8b4ef33154263ae3996b9cc21363d79f1e1ff250af13170c9ff9cac730bee63f89c78de0cf39fcd2271e57ac0dee68f6b0caf8bc3eef3e39c135bd60c6e7acb4c75bb73583d8cbf8131899554d48f5b7c7d080d2b50b7c2a94ca182a1fa30fd54ef6b8ef64a5b7b33733bc2b0d50adc704382e4a151057b9f998a9a19fcfe1f76385e4acf3787f2ab7811347)
(br 147
(br 160
(pk 7 10 0x17472c63bf58cc6f5123cd545dfdd0891d1e24bdbdf6caa44d75843d6f64b33c78d0671e23f49bc8946d7c2ddb31990671f74d833016f0cdc8497ec7974cced954648ebc7730e16edac88f0d5afb71ffd55df90d1e470b3eb2b5128b5bb61b2cb79af49130876acf1e63b514662560b957c8edace6bac8997f)
(pk 9 14 0x67f3817e8a3dd8b81339873555f8fd64787c1f49fc2cdf915cf61a2e13e65a79c39649e163f8aa7b8f6ff594620baed2248f695ad6ec8f69472b0c8c5bc1bdcc1a66de166a8b8171ec2e65fca2193d88f32d22f9a3c4c9f5cc573d06d77d11bdbc4bf3d82f0dc68986ad105e2efd0e7d751379f5d44de15faef1379fc2e26bf18edfdaabe476d88648f5857e3c50fe4c5fc02f355f89aa8bf439fcb21ac3d868c32f13d826bf37ddbd2691c2e3cf287769b9e40a8c9ef85868bad2b0330a2344c5e08e60c8dab5ec63690b20570bbdf79983664349871cb6f61dfaa9ec6a64ef2a8ed0dbbf632a85475cd4cb782c84a6d1661def490e2fc361b0abbf34acc689f6c0da3e8dcc25c7865cced541563c2f1a26bfac897a5b0ed82de3523c31bdbe9e1db9c665bdb0bf862fddbdb24eb631a8de157b8289f747f110925af62d16f6f4e390df3799d1b99685affcf618212f8ed61ccf88eb320b5673cbbac5a116facbf819b35d02b867d38a3750510576daaea4bbf05bce33df1159821cad43e6a070bfd496bb39db23ad7e2637))
(br 146
(br 158
(pk 8 12 0x197f636fd60cd73951247edfacb56c2c96dcc3f49b4fdcdbca706ba1d04dc3e19378d8656718cfc926ee8de32ba19369ae7ae3c478deb0369bac4c1bc085caae45576c6c26324f59b4d1f8e369badfda805d24e4e6aa1215015c7026e9b3f0121763c2cc71b4d538e4b58f9e8e3798e52b794b1ee6f204712e61762cda2d188483f315b1b1663d6b99e46d1e2c86d6acc7ebbf2cb1dcb73d7db0aa1a2ac78198f2db983960ded557fc70b632aa59a3c675898da691)
(br 160
(pk 7 11 0x8d0c621f0b5b5eebfd06ce63f021773c6f1ca50c2643219c74929464fdcc78f6c6ddabd633db7e1b194d7fd71e3348d7786836bf2cb7ff8a50d63e7817a53119c78338e63b788f2de38d91e65375873092cb797a2cee5819edef0ddfc1857a97bd956375830ebf3ed913fc63e7a3d5402f2338d0947)
(pk 9 15 0x37ff4359921cf682acbf905177599136a20b8e8e2cb1d8a9e4f38efe7b8d8cd06937f7b37f9ee5b1d9af371b87551ad9d8dbdfeb8b65f76e3f1c337ff6394c23dad556e8ccddfa6dbc2a428cc31c69cf58c647b4ddaaafe3d8c67b5b21554319efb6f7d67e318f5f88aeb0dc1359ac2b8a8597bb99f82439f6c9baced553dbfb7966ffa2058b5e4e6248d59f9aa2d511f8ebe438be7ea251355db7b77e35e380dedad0d61dafce0a6b1557cb4cf6afbcbc552c8ef2afff88850baa9ae78135545f342b6b0e1d77636639fc9a778571d9343b9d5fd1e31bc40ddcb2d1b4924d73ed831b9746bfacc85a47b3d54243423e5f9b847854fe6ff4979fd66346f1b84dd6d44c88eb8d886361fbfdcc30bf90c15132dd79e048c661cd2e97e633f048877bac9f8edfb88fcdbbacd8528bb5c78e5afb6096b3617e615d75d4e6b02a262c9bf551af34d67fef9eec1247aa85aab9e0923c5fa3dd71ce7aaa9c6d1c47e38061f737f9bdb7fbb1247887e3ded64f710eebbd77b53)))
(pk 9 15 0x37c309659f7b8eb9ce334f5ccf3f7c7ba0ba70aa5975da5689beb2bf3765b897e7aa82d0d2b04af59f0fadf7c2bf318ee41fa4be6851ccf798b34d76cbaeb9eeba1337ade466b7e0708b2e6a5ba1357e26156dc296e9bd67e2a876d65cc0b9dad4f42331642698e1cf7820dfb1985ff58f739ebbd02c2e704ccfc862c2aa5858cc239a1fb84f5e7c3e2d519cf6e1e6b546b2b72980bf9471f875fccc46fdc547eb55412d359f1085d5575c6c37efe66109eb2b8f0be1ae7e7342e76a7973ad0d46e662e86332bb6e1bf342333579961413faf4b31ed673c135df31666c261bd6567e79f3514afd3f9a44de6de39861032e67f30a6bb6c60c6c41c21519ba2fc8d2fd35744cdd0c7eb00da7fc70fdfaedea173788168755142aa5334a08aab76fd0ad030b7e6e2f6c237b19b7982b1e36979d782e98f4bdec5937aaacaf5e2490d965fcecc88f23cb297fec6acc4fb60cd5fc79cb731bdd8e6553197e26be34c78c9fc497bbb19bbb6cd62397f9877a09fccd84dc8c19d28f17ede11e614bb18bf59fb9b0925fbfbdddbcc36b31935134dd62d036b9bd98c6977fde6a48c66b9f6cf719ab4edef48c68d3513d666450b)))))
(br 173
(br 147
(pk 9 14 0x1b32e8fa89f51e1631e88e7d452de0cfd41ad502eab2af9e160adcbc80d37d13992ccd14231140cb727fb79fe2e921505e18def53c9cffb4ccb7fd9c081cc5d543b7eef8923de247afeb87c35d6f08b5ae3cf08b63c0d0db5d61a9ae3c0df0f0b6f997f20989c9beb5af480bb58739114482be3c345ce56d12b034198f6910e638fdf5a1922eb10e82d723d5443a4b49ff5b5e7cf99e67b79fe39cf6bd9cba76cfa21973a1c86ba196cef119892868a19ba9beb1acac19d6ab87c3dc133ed8335220b929828c7827f8502efe05ccc11af675fd7887c48bd7f4319d6329377e8bc3ffb51b824114c6b434c46fd8d0dc5cd42fcf6de0341786e2e0b834f102aa20dfae068bc6aa86c429ec2e2feaddb47bb5fcf78a82f06fc634356f91485c6a17871bc7f17f212f7cf2621aaa411d3a384bf7f17ff5d88911e6cf23c59b48b15c37ddb4dc6d0913e12edafc76dbe2233c9882ff1c54356958be09ed826ec7ed91564de3718aaade3e50e7e89be6e8f350a887491646dff11869985cb3c8dc781ab748584df9451cb0bafc6eb01b8b897ac1bb9c129049edeb1048a1a7ae782f2dc6e3586b7dabd9991)
(br 151
(pk 8 15 0x10fa380fd0d3790bf8123ece87ef457db80a92d5e4f4d8f17bea1ae4baf33210d93f3e0055e926c125bc0abccb4825fea96bc2c29bfa5a0bc1097042985dfce6d2165b52c3d79e51f585cbcdafe73026c9f1e14b1f5e4f087f8590e7f25a6c79fac46c74f3f56e318f026fb68758b5a45b191ebdbac1b192d966bc9e0fe6b991ae87d35e4fd71f9f01b5e1cad8f77a664228f0b4785a8236bc9cfa872ab5b07f6bd58a2feabf24e1966f451211a395843d9f591ed79f015f)
(br 146
(br 162
(pk 8 11 0x154c534872d14b0e5523c5b4515646b711a49fe1747b1d88d5556121a04955cd5639f9a1320245c36888ab50e47e09b2465f979fe41229b0f2cbfc4fa3d4e559bc542a43a2b8f6ffa5168258958855a17f248f5bf8a519c29febd1eccc243412336f0b843c3441850b646821af3ea2f46346bb731ef4248562ce399d7ee2cff412d69199048bf14f585491937a2de370ee1c17625f199e62696e4ddeafd3f7dd242a7b8f77b55a1e462692514c864b743c8cedff5b5)
(pk 9 14 0x197f06b997c2c9bc3578326c6362a49195b10e3e7f99bdf5d62bc5ebd84c6eb330730cfe56020489dfd46ad1c6ffe9aedc3235c8ff41fdbffdbe1b79f6f7a056e50eab012fc8c0fe45330e561c988b84a9cbffe17e4d26e7f385ae16f438546326a1e18af26855051fca7fc8739b58d3733ada8dc8f85fffadd1e5f11faf3c6d23cd8d65b1e2a89d1d4e09fff2de3f7a23d644ea723e8f3b166371e9badfc47d1fac1737d1eb48f3bd6a787530299fc2a8e0d4db31bd85c24b0aa9498ced351abb646fe2dbb524c8d5741b6329a60ae33235d29855bc7e9af0b48cb0a6832f9b487ff63cd46a2fd35235d0aa48736aed85348f16ebcd58c8f354532469a8e71e66ec7192354ac78f35e163547c8dfcdeb3b4d56e4791cd7fc271aadc48d759b2decc6b6a794705dae3c4d578c5a8c5e51d242a06f1b121772d447bb534d4357b1aaac8c7345d66427887659cc9f1facd6d4f28efea7a1))
(br 155
(pk 8 14 0x1579e11e854e1ed0eb46d0e03e65fc783f54a5fc39b8fa1d61eb93ef36f8368e6b2dcf8f2b024f676ff568aac47b1ed685fc6aaf905a1b8fedc6eb1db8d1cc6fe797e06eb7b5a66443cf591e3dfa72ce71e579348ea767d0b7c66287c8bfac881996e7c78d62b8ff31e4be9bb5b7c881bd71e23ecb47a39be46842a963c821c9f7d6f3a9c278bf7f9ff1a026c59cf8f09a9e36278da9fcf581727468b4ab56730efb617b3254bdb8dd645fc6795825759b0da9e3c092b47f315f759e11e4e9aa7a16f8ab39ad076ec26de64de3c2ffb71f0df59e43d7ebb1123d7150b86fcd681b8f8dd6563983984f6e3759991d20b77f9c05566597fabc4dd4eb78f1b5eeb2fc3)
(pk 8 13 0x3c5a81abf4da6e9198fd60905ea5fef93c5abcf5832f666370d4d22cebf3d21d057278e175e57fea95bc698d2373d0cb52c3a0ae6a6976c8abf371fae8463adca65a73379dbe212fd37f6c2f4df6d6e0dc4676dda0f4bff5cb2d33c05bfcb31e150c25f5e90e04a1ff46d3f4d90e6fbdede908ad42ba150e0da7f4dfd06f598cfea6c70af5a86459a6fe8f74390fa464fffae5968d233dbbd1beb06797e8fe2a855a6ac6691902a76f4c689ad759991)))))
(br 181
(br 151
(pk 8 11 0x6c2dbd330a6bc9eb4acbfda8f39dac43e7239b5cad3631d557e8895532dc2ddf333345a7edf766b19968b5ac2b1f9e158df0cce5bc49f8124e1478695ad3671be8204fbf726637c49ce1f3f1c988dee65205ce7d41ab4acd86cca19969ccbdda381b12c3e5a1ce73b7895557c7eacdcc366f25961831fac124661ca4f60928a63e705dacd9656c78b4120d728e579f)
(br 155
(pk 9 14 0xb757db5bf7ad629c4a7619ab5aedc19e68d70e367eec7ab9d6ef89ba946ff3ad18e6c82be398da6eb0df3f8239f7d699c7e7812e904a0e6826f5c7c3eb691ed2579f23c6fa6e26b7e3c5a398658f4dd625047d9eb23ce6254dc47addf65a9c25c56d6b3ed8569bbb16809e28f84dd8e153ebcbc3988e080eb8f1ca092e8f399faac12c9eb52f8e19f63888e1d04063f5894d81b21a6eb8f0d8b3d69bbbcff3082242e561d9cc5fc8e666049b26aac39bbf63d647834cff306ecf47eb31092b19a3ef23c8b887fafac6679198ef5888d673fc6e16e79e4c4e71e8f82fcdc5447ccc79761e5aa5f779a2e149ccb73e6699f7306f3e6352b382cfeba6eec6fac5a1223eb386fafcd2c8779a3e790904958ccb31fa77f5d1f67f0ae67de4e625d6b3866f56b11fd7e7384fc12e9c972df23308f9359f30bff58cc59896b134d83f7feb19b99e466121ea257b439375a9111ace79964f5af5c821233161f2bf4b9b05e3f58f9af32df58df491)
(pk 8 13 0xdc7eb289bc39b78d2a5aeb19911a4c9bc6f7f8872d39efe9e70cfb3729fcf1de7587320a91b87de427ce74955af9d7cd20cb78d2a5aeb22250179a8f506e6f44378e35b99235a526767055e9f24409405cca483cebe145a7d569a4a5fe442d9657a36e4ccaeda196bbe6e763bc886cb31ccb4dc0bb9a6fe6398b5d7169cf4eff387d5a97f2a70c7e76af273a1fdf5f0a5e6379fad45acdc57ae9b4ce3e9d644ff16e52e639f9227d85cb44457b929332b0042ee6e75fb6887dced4660cbd26f6a5ef9eb01959a96fd63782db7d3afc9142c1bc91af75e3912388e1123a8e68648badbeb41112332d064c6d50f5a90ebb5b510d4e1bd0c2a4f91a386b0ab371c8f9ece37)))
(br 151
(pk 8 11 0x66e592d19bb99999b89ef31fa709eb58c72ef11f1923ecdc6436dc77e7eab8fb1c198727cac5f37f55b44978e6614147bd301ab63e15a1f28c242f2f1b3b91de7e6687e3e6c77c7c77c7f4bb47168c78f308b77287c7b333596b9e8e3e398c782b19ec2d3f8f8b4345a8fefa3d4c336b518df478119b5bd87abda3e193d6aeda048fbd758ab39816bcddfc8f6b35c1472d6338f9b21)
(br 147
(pk 7 10 0x3f996a328eff9cdfb53799ff1ced7b66390eee78638f0cb5036e74a3e1f0b4c63cac21d8cf71e4795833ce36d75e7c47b5bd87b192b23ca515bdacbf833ef6b0cc0599e8f97b19b21)
(br 155
(pk 9 14 0x10efaa304a3a81b88b7d6b1d7e0ba1f21fc71be8f7fe7270d73f0430e624e6b0db3f9e3fc7fbd711cd6cfb9146457d9e22b42423bed610f6e1ec21b76c6b39e7c463c2731e3c8f11cfe7f28218f0fddf872b4d6cf91c75c89b089cb3723b3e8fc75f88fef35b9d88d6cdcf8d66c84461c9e0ac669528336a99fdb359df9f359111fad9a42b2e61bf088adaba4d696b48f5b4216b3f9099fcf591aebf1d9b43f909dabd9fdb15f9e2c90b54138480bf856735bbe6117e47b5847b6b21ad15590459fd7613599be7a08ebf2c9dfc1afb61adf22470adbf9f5b057b3c50e8f6b235ace63b6d6cd276323c39c7ebb090dd39cd9f58b6ad6bcf90fa390e518ef52a1f12878d36e72da319948ad16b586642470cc33e396a5edfa994deb228eb6116adad6169ff3c331ce791cd9dece2d82358ccab6b4cced9fcec1b3fd2c6eb22bf1c86622b7126935a586bcd43e24966e34476b678ef331975917637f675b59f3cb5915a1beb61f9e5f1f)
(pk 9 15 0x3b7de95c4e4bf5b1bcc64b218e61633bd057f992225e8f24b4f7a1d1a559c8012d09cdde7a7bc011985c66e2568730233e7ef0483ccddbf051cd6e120949ff7f33611eb8e1cbfb1ccb9d2f1eb8e035eafe78cae042467de17e5713c140119f7adeee6fa457f78ef3997f4c14c7331fd380cfa8cdccdbf7ad1deb4671ec76d0f3d71ea20e647b4dbf7aad6862ab4e7234799db477990d61c32f196322859ac7f21f9da92bb1fccd62fc3bfcdde7adbc890c82912d06587a377bb41977fd39df77fc5a1256cb2f62ca0aba05802fe5a66462c92437e6ee7351fccbcfa716eb222c7379abcdec3375b9ae73579ddd36d0df778da616a33296e8654f52332817997b19a02e63bf7f3b691b599448dff9a4935c382aee98cfd61bc8809055b822c74a7fabdc2d2349d6fe1af3edcd645ccce38239680b5b9994939a3bf27bff9ece37)))))))
(br 165
(br 109
(br 97
(br 155
(pk 7 13 0x4f79b4824f31150eb719c9b0d93dac0c66e385256f3ae85e924cd845e997983a4b7e5f8f3494925f938320e5fe0ea7f079bfeb2773f2b282d6b199b3b7382a2d51808ccca488d2499b7e0ccd866237c9de17d4cf1fc8eb5093ff8e436776e732923b79a352555)
(pk 9 17 0xaf59b0aac591e645952510b79b9c0b1c67285bc2198666daa09527ce66085eb80e7399b09e5ac2796bf6339c3310b115bf6164da2d0cc1b496ab5ae7592f5c5e926e59beb52359b0a4a738ca9298c32b9c1c6132064c685bb0776ff7c1963b6f3de8d52d24f9ffd25c4ab3ec96679dd0b8d077d38d812bb73c108e15a6bb5c3a4ff9ae46641cb9dad3ceeba85bee3493ca6b1450b118d3bc8c12fcc6886859256b9ffdc41d893338de6d6e779071cbac06c8d1126677273cc5a66ed5739b01c6aadae5366d8336a866d6b5cffe92ca8a11790d9e44a71bca4d0b7639f30bf3d51f7be4509bf26a2e2859e221d4926dffc625f922b417842c5a0bc2356b5f913ddc9c8dc1d7fcd9cd244226bd24f42d57ca012b6759363cdb594178e503911e5bc935591592da799ca177ba449acbc279274ff2cf08d3acd71dc2322ab1ad269e0d7232672ca37e1aacbcef74a17237f))
(br 102
(br 89
(pk 8 15 0x156492703572cf7b3889dd26466788bc9bd945bbf4fdf26c91909857291bd0ab08864644ab143e4d8b2e506dbf919d7247c6444a03991d7b5d9de5e65ba3de48a17a48f1e1bd1bc42cf14d0a4e491c9bdfb23af35322bedcd46f35fdab1d9fa075eb7f9114379b235164647673671b3bb71e777979de96e7ff6c8ae3352285898216dcdf42f367ece12877b384be44c952c78f0c8f671faf31e6af3bd42d3c133b28694250f16fe3f3d7a7f910d9cd766d7bfdd88e16fde13611c26b9edbf8f1ff1ebdd9f3e1f0b51f42397e6791287fb7f1e7284c9effd9f3cff237f48d8f227e8dbfde421696bc6c8fcfd9cff237a4f53)
(pk 9 13 0x5b36af47a1ad4682523cd47ae739dab671137f283d16d9e86b57f85719ff0c2bfe88f35323dd9dcf7a1133de6858dfe1089aabd1e46a0757289d0a8f42dfb5ff5c718d2d5fecffe378d445e6858423536cf798858dffb5fb3de89844d4435f93c4a1dd3c64197621bdd9c321bcd8c83c88bd435f8af7983ef6c213a961d0b085c78f63242f67f089b182209568d9e36f43d8dbb8e212a5c7f29b39e64ff7f7e24db3bb2d0237a4e26097cc4b335f8f35b0456c6de6263cd6ca47111133dc27ca0588f1323c4a9e3677639cf4a87ec7889dc4e96f58cf708bcd6cf32de52859e22f31323c441eaaa34a111131dece8ffae5a8d33d4222e35789afc22d9d1e50b677a8889f2ff86b92ebdfe678b6ff8d220dabddb3f67bd49a98f2960d4de66221312585cf0eab492b243250c03c28b6f37fa4b284918c6ccc9c3579a170c4d7e110b39e228594e2489211273cfdf9b62c346226d943b8ff4b3becf2ba1b8f288751a160dbcdf5e4610eb9ea5c6fbf214d7258f38d42bbafc42ca714627d9c6653a58f342ca777e54f45))
(br 112
(pk 8 12 0xc62aa5b8c0f5542f5fb466dc8abcf6d0ee053fa6edad7e322348a56d57c6692789e3d720dea4ef8c880751ef8ef1e28daf461f1ee63248393f9c4a1ea7d7fdfb125af19c81b6f351048a495397a1ed4e1f1db4086387c221eaa70a3484d535ea5839f62fc4cb688c68bf06d7e0dafd8ea6a41be510b861188afdefc2242e340e8bc608a4f376d784a2b6ad8e545348af63a2ec46b52f6889a162df3ceea6e442c450a111476de559036a9d840dbefdaa8d4902671429110fd4fdfa5ffc133)
(pk 9 15 0x1a60b5fa2753361949c784eacd5ba98421fb88ea66c4c38ff4426f137f36c8f7b8522179ad8b626bf0431e6f69bf8165b45b1fa6f671305bc66ab09971033bef71b9319a6c678c09bb8135a67eb53bd3dc595134a890b33824918a92fcb098e4b4132d02c4b593318e1f5f887cf7860ccb6be88cb195305e6ce21d4c613197266937a1cad1534787dce10b09aa6595f85172277a679e5e8defe1b7b8d75a5ed28262156afc5f84cfbf2dffc82f1241659514368a6a6bf1c6635b7a66441c1b579bc2d71ff490bf36f3b696d087cc7abefcc89c5dc08b5f4684124fd7122893fa38691949bd03b38012fef6da0bdc8b5441fc0be8ad254496f1bf67037a1ea072a94ce5bf80e6f7e898b705eb48f9026a9813f0bcef44945a8a26cde2587eac08c68096b8b488f130125bbe85f50477c6fcea6a20b6a652db88aad687b0beae309e6fcedaee28d087f967957ae2d36d7208a86a7e47181c4a1b17ae5a990bdf08f6b80f6fcb6d5bcea7))))
(br 97
(br 119
(br 114
(pk 9 13 0x2ad204b376f0c249749db26d66e67672bd2a1bdcb070adfc826f1f6d6e46da7aa3c32cd4f3891e39f508b7ce734656ba50b3d4cd1711e64c54922fc2567cdff08f7ae79924b2d4c593fc3719ab30ea7facf53d2a28f0393c43a85f8c0e656e2791f473cff3fe88b3a48a163ecaf4e1710ce96a8f06d9be9221c79bbe0cae30aa6e587348d4c492784465a9e6842cdb155fa466d428ed57e2a49e3093c7e4cd37b933b3b55d91e0645f34899a33d95ff1f530c67fb79123ccd3f5bfc8decd5b91b6823da4f69514782497e2f449f9a858ffcd3fd9b1f533618ae6b4911fe06effb0e691a9837f3749142cdf0faf78a85f817a4cd1ec66e45aadeb3db565cc0b2869b99cf51125eae3224351348ca6d1eff23928ec928f3377c72df4790a5f93493eb9e116f9be239a37045be8fc5492e9ffea61c67b7112537be6fa89f5da3c3966a3f677a89233750af8aef885cd47d1cf1da3c328f7a8b237bfa436ff715122859a57a0f67dbd16fa48e2bea5e9ae852f4fb45c8f5df11e3b6ad)
(br 112
(pk 5 9 0x2e560b81fc82e35479bd9bdb5e45c88172b76d5)
(pk 9 14 0x4290a072250ad08807bfdd8153645cc5b63cedeab45c5a1dad490450d6db78c51669bdd953215d9457b6d50ad7262b7c57e7c6fc7bfc8ad931cc6289485885823730450b7f1701f53046c55c685363c6dc6e448e29489bc5848a1186c59fd5cb7f06c8a840a2166f0ca6c1e44368ee62e0e4a846da17eb39fa0cd59c5e3d6f6d73365116546f43b74db4f5fd22fe1102830ff5fd134a89123eda24a5bdb422475128b67a55b45f34b68a244562e37d0eda166da7dbd1a77cab51364715f514af12242e4cc9462aec368fb384a3d41bc550b6f46dae48f6f82e8fa20cdc6ec51bd36e3c5abbe125789cba501fec791a15be4354d823e63b12fd47adab4225a3d44942e31524b2bffd48adb6836ff5b420c10b17a648bfd5c98328f2224a8f02e64d831a42e4568ec37c0a0cb4370bea2d3d5f676445b1e2e23ddb7ab356f9d4c37c2feaf35b6d2b02e72c8e9b88f2a13d2c9342b960254b4f1700f222ed576115137a840a1350aa1063a778ace256ac1b4f10f8f97265e9bc7f9bc89164a64e6e11378dfb39904456d527c78bbf89e11f6d17cd3cb2486d0ba17d40dc6f4b7e856f927)))
(br 111
(br 155
(pk 9 15 0xef412ef876df32019b3b2d497670eccbfc3b332d3644df5b4469b08a9773fcb6a56acefe42963331e5b945aa4aac61681b968757a4958f2b4661deda3b88ece092b124c659cee666c3379770bea1b7f9fe8f01569762c31f9e6c8ada67845fcb47f9116db54e678ed9b937766d9e443309d9c236db0e680cb48ecf2f433cf223b70b558ac47670b734ca47ff988cff32e68369b6fa8b8f103cf07e99d36e14e95e9b0151fd94d8c466d7a76b723d3732ffcf22349b07899d928f36269febdd8bd328f0cb1e9be7ecfac13765cf7f833bd027bfb7a24b375b9f1c2fc44acfdf23c4fdf1befe3358cb39fc1bb3732a783bdb6f391e220ff1e5aa4d807ce78836f17fad06477cf28f423d46375cb2a70cb1f9e221dbd5250ed0debb38bb59dc773d4ad1cd2311b2b4acc79bf3)
(br 101
(pk 9 14 0x19fcfe1218a42b929bc37b3fc20df251706f13b3bc212a84d56d0ac0ceffb5606e00984e73bfe8e5ad376d53842df337293b0f1fe2e0bd09fed6850b91361bdfc30b591a9bd48dc67c9bd10199fe73bef8943087de6e77d3ff8eee7523bb9c05549be19d1ff4dc24bff0a6ccf7d8dd0b02e0c2cd82eecb5ce928336fe9ffce753e1321b3b51728a8419dc37959dc432b37bdfe8a22e3b6f8946fad1ed49dece6443c95fe3266937381b5b7de6761dd7e89b2142ed6766ce7385cce1876ff33a273e7f3d0b00f9db39dcc951c023072601f8493cf1e51378193e493bb9ccc6f2f8ac937f11f92bc3cef317fb07f1779b5a863c0608d0a936b3f9dc336b0ba1537079a8ce89fa6fa136cdf355080562367cd467479b4d802c79faf535361aa8bf4d9faecd6de6d99edf3b125d9d64c80beceb68cdbdf61a9b47b7e8402cd45a76334de8ff9165)
(pk 9 17 0x6e79651ff147cb65f084a6ce73f847eece15f845fec8eb737b37d9ca2fbf09aa84255b42ce0ceecdff43d6899e6fd9fc26a12a84cd585b425e75082593f1143e2b691fb383fe4d6772f856d2b1719ff0a84250e59947ecfac1e28ed615b96a435638796c250ada24a1bb0d4f473f85b3a856d0aace0e8c1d99d9d6d1fa64f0adb9ba3dbd928ff7616025f1f2ec2616292ce3f5be846fb6854f17967ebc56d4d11f6db0b2f911fe4f2de1908479bd925ebade63c3d50ed6ca6ff46b79650dd691066ffaa4d85be6e328f3742df1bc448fbd210fd6f9916f7aeeb23f5bf371bece7d8dfe48f09bfa5a72a49b6f91c94bd23d6e0b90eb57bea46da73bc82e47ba70bace44f53501d843bc9b5ef4c550a42ace06e364535db0459f585a14cfb3772c1eb42f4bf8736846b202c1fb6e361e5923f9602c046d6478d8b8cc880ce708c6685f2b286ce337bfd2851e12f91b38ccf5a2df36f342cc23f5bc560cedc88dc01747a6efdff7f367637f380b9d99b541f7c2e3cac93df3cd17f0cf9378f1779e7f090ad610a242e66f20499bb6a9e41739607adfc1a83cfe742ccc1)))
(br 101
(br 185
(pk 8 14 0x8f6b16d53812dab79c32fdbc817336d047e7b2d13b8e613d360673c2bceb3a166cec946e660b399b557c3b8102537e8fa26167842a095c7fccd512dac942a37f21bc3373e4a37219fe91857c3f62f96a3c47d119dc7fd13bf2944ee37330cdcfa32342e340253833cf2fa167843981ab17d0b29c37812f887f61921e7a1666ec2e83a8046637f911f263317ee9fc94eabc9401f201f3a9eda71b9d56234cc0fcf849337cd54493353971a1e79990ce6465f42c2a0cd44de0103d9c6e71b9fc2ab0879e665f42c5f81f965525b926513799e4a739ce6f33f0812c982e04a28667e4433b9be6aa392886b3a8e7998e32308f7666be8583bdb477d65bcea77d)
(br 167
(pk 7 10 0x1b38076d6ce04027fc68a26ff22b3976be028edaddaa8d12485928b4356a91a6af91a91376d6a6b9cadc190cd117765d124ee2bffe89b8d0d9fbc7beb69951731d945fe92b50b330b5e6da6fa160cf7c07b684a64af19b7c65394d99ba3ffedac940b81ff86acaffb684a64b68da3ce59f0d24df77e7)
(br 203
(br 193
(pk 7 11 0xb84ac23bfb0b82319f380b0cbf2588588adae62168576665f0168856025f0142206c5daa5bb390c9f0b81a161dd17d82e5fb7f84cd246a6f067c6e7f08335f81f933cdf567184ab6a848a91cf9e008fee7176ff26790b378dee7f0fd83ba277332f917d)
(pk 9 15 0x1f63bc94a2fb221dbcdec6fc337a8bede60e20b0ea9a3cc85c31dbce8a9ba513f5459e50918f1ac31ce02b516d6a2139f3e3c1ae13c2d9ecdd485785437678bf380ade67833a2d9fc2ecc80e0d5332fe0ea92199dc33c1d5345fab1aa51367326644385c30d539c12fe89985f85d44cdad7d0b007448f191d7479480a45bd370fe127675b51e15015bff7c9b36c7da8910fe151c9ad150db99f0c6a739aa877c67a1617dadb425867d8e719ef9abed48d56d0d7b3b9de1b0878b6f39b6150163cc9be1c7be65486ce4f4b68843cc959befb51c946cf0d44512d2499b9c2a02e7bcee8a1f22257842f9f3ea106685c36a354ae73e7c6fa170f3c19fea35daa16f23d43cd48998396a99afd137cda3eec25f9f6110cc0426da6688c96679dc960e666859be85ce2b3f9239119bfdf3c8cc84cf37d9efbb733e18dcd9d4237db6bcc9b3ada0cf85910cdce8590d420cdd3f80adfe476f26a42ebcd838ee7e8668592de618775f12535497e45f19a161e5fdbeacd803d11805ffdf8b40c33033973b5cf272127f6a92ec21ce0d3e02070cc04b5cc216665f3973b5c969299527d59))
(pk 8 14 0xe5916b499b3926296bd9dbc08b4ec13e12cdad46afb14ab3b79df19ca91a9c672de0f288496a8d752de6eda1d8ee8b7c88a4e6e33952730ba1ac82eeca2866f3d0b02f230d8066cb527fccf38dbd4f84cc42dfe493c2209981cdb543675b48285f19981d4af836de7a80ee6f207be037290719c302333ed5df1ae7e8119817026b8ccdb7db433018ccb77d4201b5508dc3300ffd6701a9368586f7dff8cf06020753e1e7))))
(br 123
(pk 8 12 0x28e78779a3b66e6fa277f08763bbd42f4be9da3dd8451ed144dd850b06e3611b6811d6c265da450bd3041b22065aa5bda0cd1acdb437d6d35e316d358e17d590d4e3e166c49ef88a8b9857a1a8b18da517d5bda85b89e13b9da5a128bd37ecfe17f3675b4066c37a7264e6ab6fd9c5905ce6df6d7fd2315bc720677538ee2916172df6d330436212844a06609dcd96db5c4086bada3542c3363710ed3342c236d820890bd2359bf377ebb62ca16ab718d03ea0b91af1b556133088944699f85d8d6b696142cb69c671f6a17a60a95f)
(br 103
(br 155
(pk 8 11 0x8cf86d266929fc03808cd253ffbd70cf6fc1dfa1aefd0717c56e58d20e666d671cb6b1d9b5b5be562ce363d40b6fe922315cd43cf330d86d9e76663491d6bebf0644949fbf9e08f03ace0f7c3b678ff59f7ccf8dad7c35c791deb9e1fe665bc619f3ef95f84d619eb39fc191faf9c66b4bfc6f35a6dc64ac3223c87c69b865cece07bff7f3c3233ccac913304f59c18cf113377ccf8c7f91d6bf61)
(pk 9 13 0xf7f1e37c4a8f19ba7090fb68a26f5f5b7fcb6bec2577e37cdebe1984db566c200848ceda1451e0d7ca2e338dbe370ccd0bed00dad7c0372dd3959be3d935d3b78df44cfc20f090bfb79060956d00d3f1c2e9cd7a3e70107292ad6b14e6b35c07f464b4653bcc7f381bf67d7fa0210b79d6031ebe37a89ac9fd9c3af0d46da09f7347c23c2b6b7945be8fc97c8cdd47253b91ecd3ba8f87ec4351cf0223df3551c950b337d4f0d66ba9de485f386f1b8b2edb68dfb742ced11e6a6f214af6c2ceb24fdfc94cc367118e13cf8eb012dac9411e3356b42ccd7c6be7017f0a711798f1bd6d1c69291333cb0461e7673359c6b5f1bc456d2166605afc0cc250f15823e5bf92547504ab68336d21666efc2fd58d6be29de6be3cd9c64215b4f6335e66b36137de6a22273fe8add39ce11378caf80c79e466f6d223571b251142ccfb60e9))
(pk 8 12 0x1eb1e7f8d8b77c88e2d2393150bbeadb69586cde0381ef80e076d018d75a1637d0b508051e6b6d4f0129afe8dc1341894df42cc20464956105ce44f5a0975c70bee93488f5b9943635a24a09f426a48460472bfd24187cb249939749dc1db401dbefb596f423fccb4a8dadaa16e20b3f9627f281ee8c81d7a4f1b8f15a21f8eb7db08776317ae0dc50a6bc7580acedf9ca070d74460e8fb089e2f5c5a78ebb0beac82f4081d67361650a3ebd6fa403f29b5d77e169b6320755e9671bf42cf5eada373a7ff329353e7))))))
(br 185
(br 147
(pk 9 14 0x135ae2b23c56336a776ce792f866f29a39795253d11348d2942d56538272f9494f442fd147bbafda5922d199487de72d439cfa714b19af3bcb674d3344609f677973a1cfa17fb51bc95bf864309b1ce2b19bcbe8787952bf37ce29adface2f8cd2c4382f0b61ca49cfb79331cd7e8e9e86c05e3b7d288da6b98a75a2ce77e7066c6495efcf2bf17e12067725926730d46a7a1680a4af26b856bf65144de216f2ca1987e9e85f66f443387efdf54fb8a0ea43517d32bae06f0d4464c2c8704b8c96e7522599bc30ccbf45f40dcc2c8735ce65f790af4e0dc6c3373bcb2a6e9e81e1328944c2c6e066e7f086e9af7654946b27017e77d290f09c2679526c516f991bbfd84159dd0e438b87f2b2da3037eaaf0dcad4e4e0b80b5af86f523c2366ae68c47bd77c1b86d43995cd5eb450b33e5)
(pk 8 14 0x2dadf1379db392359c965b5beee02f19d1005c6ac2167843974617364f0e3952c65c867e7583dfbf838f6b3948f8729271d39928c57b9f7f44cde455a8da8b0d196ca4cde6da1385b33720cc2352f2a30b93ee4c5e4f30e2914b1824c7efc8729494cd11866f2b384ef2ffb3958e3669c99b58f2fb33016b1e86f47816b0e4a28f17a9e896a3efccfc208f6bb3eb1c79ef54781959cefc7be167e36a06ba6ecd766a5fb9a266858171c8f5cf4619291c4d44d323d0230b9afc672858e49be42ff947359e8cd998e338ccace71c305ddc0db41dc5ce5c76d1bdbfced6255f0ee6fad03e70b75a07ce73af80c06d41cb47d4dad27288c73fe8e7fd170f4e78f59ce723f7de6ee06daa7))
(br 193
(br 167
(pk 7 14 0xcc0bc71914ae62be06a1519361ea49596e6f0cc6ab747af8392b6a6f0baf846071a146671c2021988a3c230cca20bc1b99b0e6047190dfa2e3272d57c3957e8de4cc7a0cdcc56ab5a00993df8be7316a9c2a29cbf0d24efcf6d050b7c180daa9c6baf9c0bc0ca8b9f933144cc44336b4dc130f5ced57d0b0b6a3d24efce1beda1373645cebe25)
(br 197
(pk 8 14 0x5c179b3867b0e524ef246ac02e350dd27670a9e8bc2b3d224f0e72f3ac125189c25bc21c9f67883a958d732817a461ae6aaad954802730985057c6a25f21e88dae02f2fa5c11e466445239d196d02399985d7c04d1194ece00a6653e12be9c792b005954a4633d0bf905efe066e644f202eb367784ac19b95590b5b5e10f45c9f555f08805d60f4aca22219b5809b0f57d36856020c333ca1f59b3818050f7c2565fd3d044178cc1e958d6334b39afe7a93efc14938f202ada0bdcc88e333095e10e33342c0cd2ce693b389947ce1cd55c671c152209982e4ba336be23ce4cc0b999696f5f4419a9146336b85cb424d87b6d0a44eca05e3987a765a93b39585b83e71ced46f43036d0bf6d5090c736fe712a9d25)
(pk 9 15 0x220297c1121753d17d6d5f854b68f3e115ed51f6d6fc4799bdb4254dc88fda302e3342c1985f85feaf8d75c307f27ab1aeba11e6ac399980bcd45ca31985f9443a9dd1e66bf5f3c8af6feda2257445f558b6d1b7b3c1dd11dc2a6e2101488446b846145f8750cd4afdd706bb3ada13d150b7e17d252fdbf7edb543461cd1face161ccce8afa16510256f353b04b45377e913753d3c243515f0b2785fdbf7db7867a0bdfc095b3e15d45d80a459e793cd12fb3c760291335447f3523edadf8a4ec0522de6d83314ecebe293b784ac5f15d11accc7ebb0f57d2cfeeb84dd56446ceba6ade3cecf0f58660111cd0e48f8267441aeb199ae859b3b7cdfe17fb0d7cdfbf6529c10910278722cf42cf226e6afd2279f08f2332223c9dcfac479aeb04e17435f99afa166ca217c57e4cffb3c97c5fa247671accdce145cb8ccc228fd6be85fbf143ce8f511cfca4ea713)))
(br 89
(pk 9 15 0x1acf09588fbf0f3e12b07088441c43e6d04f450cdbc943c35f9d92c46184d42748f0afc2c13bdfbca9b0835c9d0b51aaf94439380842d56f2dfbdfa948c6b08959380f29b63586bac6a57ca4e6b159bfe618e5d74214b5de68f369b051ac2cf614920e039d9245c88a64c4283927595f91dc06031137c99deac2174f41bd861c509bd24b3822b2377bd61ef670b361124372cef61266b616b9edd3a9c94ac9c2c39f7321ce7ac0e37f4f56110e726db516729f0ada57ce643f413719b50adef6649f670648f364e85bceb06cde1bd1e648737ac9c884e0de0e2fe40619873d80460e2ed7e7672b0f617499dc77739266f73a93db5cb0b9444478d4cece6f7bd64ef23d7ec05f4f459b0839ed1be4e6d72953d7b088d7ab3da9272bc944c06f1b991bd9ce725161428b2497bc94376d2b056ab7b1ae1b4795c39101c73031cb099671cbb083911bca2134a9b62cd84497bc97c82f)
(br 81
(br 209
(pk 7 11 0xecdf770a40bcdb21cbec6539c56c3cdbe8a190d45d706f5276be512b0709ca2bf928d6077b5a57a3c7a733311e3d5f711456cde08b286e0e51713372ce4a0bfdc1ba342170c4544db0375f158dfe10716e6d842cdf0cef056317c6647b7dddc451111b946572513)
(pk 9 16 0xaf3a9ead8d8337ea3c250ddb50c952da1297d1feb44222bcfad85402bcc2fd1521133c56224e5fa9e822719aaf8ad4856ec0579839fa1abb47d1c940ccbf45496d5110a18868ff3014a49cbe111580a5f05f53d5b0be2b19b9fe9ab78bea1cf813d5b5912dbc94bf57dbd42967716d0af11ad8d742cd9cd56d15fec30178ac5f01442d4b50cd1e9c22f948bee50b0178ee33170cc9c76525645370cc05159ccbe2f91eb62ff28454b5c05ee711d136ca510896d1e6609bd7d1432dbb0cb45e5ca289bcd6da42c87e4cc5b088d54dcd50b0defd3335b69444abe6dc4860876750fe8892a8f42c516f33de71eca3b944de2150f917c56273bf02a6bbf63c37feb8c25af8cdaece44ab6b1caf8178451ea266859b09c561b5f3c8d77e9390d44cc8f7eabd7d0b0bfb388f57c32b1968f856c4c2dc1c6e360bfe4d7f485abc6b80a05e2f81c5fd3d36d2cee0457d56962fbbf2885bf422af04ac95bc42e1a586cfb22c95dfdd948643f7e6797c560e37f3c450b23d2a6f37d2aee87928992647ae12d096bc5b57c8d5b4cd671ad6d330d4db7d5e5b5e61afa587dbddbef6667b8dadadf5f777159))
(br 201
(pk 9 15 0x2dcdef607e4a365b441738751bcdb3c37735229ca40e107501c0b83a9d262e556f82e6123f4ae1f4f46b93e39120dcf25603c88dcec20e60bc732da9183998b81333270cca45a521bdb457bc89d940bf672b7b07ad31b3887103b7ea5921b5b5426c3764b04071b0dc1788ea360afc97c9eb8d8464a4e3986e1ec102f34cdf8a1171593d717b59cc8722e328cf181c177181f4f41b3215bcb8b4f5673c9b3fea46098c99ecb22302fb3bc8cc25e1628ce4a76ba342b35cbe7209a9c5ebcdb1e485b28aa077129fdc1701ccde472211685eda561e45c1c7164a56b3bdc3093ab29c9de4710b3ece0e3988e4a665194603d85eeb3866e5afa58ab29f4c42db3898f252565b54e7339c7159d2307d3d7b804a9e81ccdeddcfd0d85d7c3657a17ac719ca910b5b92864af7ac11c950ccc0885eda12b7afa58a36b11366fc37d9f792bb90c0de1fbf0ee87579b606e4ea742c21d0b9310e4f7dead9cde23928985397ebc2b5b5671bfce5b445bebe2fa6480559daccddc6cf46d61096da311334b71e5)
(pk 6 9 0x10c45440de739bfba9c942dbfa226669b7c42c2bce1e80beeee23cafba6745c421feb7888fd6f116317dbe57a55be85b8944451e5f5381b889eba64e51115f3ec44cf2513))))))))
(br 169
(br 155
(pk 9 16 0x47bfac8e8476397e799e5bb5de859cf18ecd596b5b836f49e8739fa4edc1e83f73c3f1f9eaaefcdf6b47a84333b0fd673c11f0f83526b2b73f0cfe390b67d4aff1e0d87c7667aef450b3cfca7551b19e5397d7e67b7e1276e3347067aca72fc798e7739d0fb597e3c4a6cb736723df75deb1984479b0e53d9feb5b9663852f07e41d71e1fd08d71e615e9cea73580be86dec374df6b0868f63d663896878f3f1d9ce3321f3f20afc79048f3ff3309b00c9ab779f3a9c19aef676f837b621fcf9ce7d185bf8fbd0ecc25519a61d9c2a8f5d9aef7c590fdf4af5b8afd6b76339d3cc221faf6698eefd563f3fdc13e873de7830c225135041aef63a7e824d1e99e411d0f74a268ea17e5985fe557fd618c18b3955ace876960953f057c12f8f3d700f3c9f47db90e4d7180cfe4d6b91e1374fc171af8979c20894ed7e1fdf17acfc70979f67c798e3bce16f9e5ee7c25c70e9ef7c67ac89f259d310c2b72abdc79faae4c1d26eb012d0f42c23bad9e6607b35e1c7f63d6127f0fbbd9c7f95431edf483425ea76bef894d62dc0dae0b819375a9e3f9c01a1e3cfd9f0fd099)
(br 156
(pk 8 14 0xff267713fced609fa58f28e8b9cec32d27b7f87c43e3d6b0872f69dfe7348a3047a10e0b5690e387077f9ccaf84bcfcfe413fe91a77edc63db834cf98d4b1e0ddfed43fb5c0de0a692f63df33cea702e7344a26fa3e1c3e21c16913da847c37fc1278647df7d3bfcf928a1321ce87d3e4b28a871de51ffe49a8b0573084bc78704f20bc1fc3e43e610fde4a755f9691bf99b091ef35148c87c178f35f84fc747d84b6799cb5a3cd487cef4794ffdcc7511451e73d09451ea159cc93d1ee63a3ddf9dcfd6c43ea25f82738a7a3b8467e5082f30b19b063bb9c6b4ffa62b97c171373f8d39bf9d587f5a0c1b98ef6694bd8e33efe41791)
(pk 9 14 0x1a7cc664225ec76f1bd9e0abfadfadfcb6849787e7fd22d0c9fd8c5a2d6317169a837905e411fb5b49997c88359aaf91978c91e7fb55e8d644d77a05863b0903aace43eaa587fcc9f8f4355cfde31bf87b0f8cdcfad561104b71c3036a223d5f3591e7bb7b3df53c43e91eb05fe9e0a11f77d16e1acc31e227761324786de647de0e91dbcc8f3b19e787f6f1ed6fa47f320b6f6f7c7f2091a8b9e42ee37b2af79c60d5367f625b260c897199b19105e0ff0f8ee0726d71e3b8f67719c9b5911c8c81b581b8f7f79c3e09f32d79e84865b957ec44f321f19ac2f7b74f21f2f9c90f954635fb084f4aa7b0b23c669e75ee647a7e8584f198f35b7cbd0c60daddf80bc07a45e3e1f512887f31e1f39be063302b520af7513fa79ee356ce33edbfc5bb1e782f1b8fd4782f51351bccc8458405331ac0a330ccbe64fc32765a3e9acfc0a7fd216131864345dc6b41ed049a66c2516919f7f23305e4725)))
(br 109
(br 177
(br 155
(br 162
(pk 9 14 0xab5ab68d0473685f52adde1a4e02634bf72826c6efdf36234c6ab2df5850b66ce56f89826c76b826e542a3568693bb91a21d6572dad3f84cbfc62dbdcca7fbddd863ef2ce16d254b1a6c631e7b71a26414edde3b81dc6297491aee1a4b1c71b9a6d7f5809367e0f51aef770b5dc2dad0903bbcdffd3bfff36147bad0b44bdcfc13235de92f7770d1deb38e83b613541b778d0e10b46426c6b7c60e8f4650bf3f2ce3d75c4b3b81366b1d6d2634760986f18cbdfaccc59c17e0bd6ad9fca53b82582f5b72ad95c3086195c263b9892ee51dc644c9e93877638986c75dc76131ccb6b90ea6aa1e5d6adb18249fcc8fd4b3f9b63b298e61070feca0a6c77fff0dad8659fd9b9e16cd86f186131c9772ff8f40763842746c78b1ceffbf8b37ff28e84e3afe26b3eb93)
(pk 9 14 0x73363bc424bf9edae87cf3f47f97cfeb00e8e67d9e67dbf39ce1dfbc767f96d69fa384c3642335680fce1310ab71dc79e67be214ca8fd63fd69986667b943e8e234fe8fd601ab6575b99895dc2dcf1f799aaddde6ac26149fd50fa385298d1ee5a95ff5939de66426caf00ed6ca3099394b4fc196699b8e95c6dff94b0e03a9874eb1deca77ff99e78f5f267f1a1f39004b79436e5308e7fd2409ef03b2a3bb0cf7abfe34cc1c86afdb843e790c84fecb16ebf8ef5d6035dc3ca3fa8ff0fd597c197c2f3d2a77ac9c4caf21f7ab3655ee360fcbeab87fec4339613ac847bb3862ae3f535d6877a7ceb8c0e23c345be75ae20fe72e33604664217c95d6e7e663db68edadf7d1e3294b6e21dbf2b94f3c4ae036d77ff8a1f11c7857bfa19effc78594a6378f6f1f3c31dce7faf2bcb66e3f3e196f22610e5f9fffcca3d8f21d62ce1ce785a7f3b9b47b719fbe3fb949e824d704f29843f96e7887fe570ede3a3f3c1863f3e1af1e43ac37f3e061dfc74767ad33c9fe75b3f93))
(br 151
(pk 7 10 0x146dc57ececfd60261fab470f32633d642197ebec6cf568e3d75a4c858c4cd637f943e93471bdacef932100787d1daf97482de8f943f567923d0b67833ea196f21b2643ac4dfc16cd999052d2dbbd0fa4f94725ab66c12ed1c73885bf64d670c2cdd5efd28a7f28f43324c67ca5b213f)
(br 148
(pk 9 16 0x4987f31b5385c7eb3b682b5bc9c6edb7cd5e5ad94d6b66fa0a6fbcafd1d46bf29b4d6e349bce1d0e8aedf49bc93b8cc46b26a35f19ab2887d6f26b799300fdb8afa403c98e8eef24692f59387bf88ae1afd379ac0f63a756b81ffb2f168dfac66775b63222e1125a2c81bc2c248eb8fbc720fce6610587dced42d73ef9be4f3e7622bb5bbc34190d59001d759fb2664de690d76115ddc6435fe263bcee718d7778ae1a3bbb63b6cdf11a48edc9b59fcbfcc8b89563523c6bb3c3bceb1ac228eb6120abf1d0d6bd15e5e11479a80e6b8f35b51130b1271e6b6a22cafe082bf49b61fd676dfb271e223291d4ab393fbbf6a92261135b501ec21ace55705196a19db6bc32f373823ae4e1c23e419391ac3b09e70e35113bbce2b8d6e343aace5a8b6db5ec616d5a4ae2049ac24eff95e6104969aabd0fca1689359dfc9e95e7f30877fcc843eecd5ffb3889ce396b6d79b887f17e6b39b0bbf6a873aef25bb5926336b5eca357986a676d0ccee5ad71e9e7e3d)
(pk 8 15 0x3d5fc9eac3f54afe52bf527d7584e8e127599898ec1a32f9864d6b31b352893bf92f35090cb8d559e6cf7e8dace6bac775597cd4f31b2feb27492940f32c9189cf5d6432f035c47e939a9b6313223ecd6aca779359c9accc123f8c6d5e75ca89821ed9dbff0cb2f7fadf0ae7f9ffefcc86b2a2632d2a324abccc2c65598d257103fccbbd6fb87c09fb1ead66b2f1ab2911946ae5ee09fb09259485fe64ccfc7a29c73b51ce8fb75a121afd88821720afa2e43851effb71247448e5a99333f2890cee558485b7791e339cdc341966e1bc2c226a3372202ee73e6065e4cd6ee48ff30e8afff43e3396a3d1c74647ad3bc215bf415de0fe5bfc347264b692394b6934667cee36d))))
(br 155
(pk 9 15 0x50ac26bbf42bf5b7e3c8f9e37cd6f24f1e475391e361b8d193ef8c498464e2d7905e44d61b11d9c7aeb23adc6b139b23cda039ae1b8e12dc6caf7703a8d622c67429d1c9cc2638cc19ad9d91dc56e52add565b1b3bb2d8cf5e797c36b70c3a4ab35c2a1ff4638c61b0a8720a3bfe9b6b8fd63b59b20a475234c21a38ee17a9dfad90915f9b63df939ac31b5bdf9b6f8ee556b939123cdf7991bacb48a9cf31dba18f0cc6b8f4b01ab68f77712f807f27bf3f8b64c67fa92c91bd77736c642afc680da8a81af5637703876f5d65bd206bff1807f20bc8afc5d4b12d8c872ffccfe23c0feee247af836a12753859dc7ac1b59b1d2e4c5f84997ffa6c556fa9c9ddc8f28161ea5a0697eee4e442e9c63e84ec763321e3f3c19fbf0db1b3bfed9c48eb0cfd71edf074bf8f6f998ee19f183b1a06f1eb22be08845cf03aa4847dc470125577f52375911fc8fd7424ea7ff1dbcdbe29dfc33f594f1e4711f9e6b53bfe231be47711b09d4eee1dce4cc1b24c2b31ebc7e784de3deabab31bf3d63cc615d2753c34f)
(br 148
(pk 8 12 0xcf19d60ceb938f1cea738b5cf85feb07f87258af27feb7eb8f1c2c8b5e03b887f22eb093953b5a10ff867fa4b5066d4c9ac2d3c50fae3e4cb7a1cf0ffd61675a1f093af9d964142cf19cd799b51a9764cba59937eb2de56fae85c4776ce8f538f4336b7931358cc9c8d168cf8cd45509498cc6fbb8cde49ffcc69291eb31e6efbe208496ef8a78724c4e775155ff2cf28f29205e631dda5889219b48d6d75b36c8ae6f632738d56d677f35f8df45779b8ddc8d11a0edee3f212de3e4c7263f566876a0d7fc0fa43d59fbf21cb3b8d1a8a2c8ff29e1e34760d37f1f6f5bf91)
(pk 8 15 0x1fa0dbba9c550ce09ad89ac9c24ab0a090d469aa3424b7a72a91a125a36f185b565f594943bf332a8d7cda552735a343bb4870f1866b30d9074feb5ff09be959e51dd567eb377fa48fd66e6b718166d8cc4d6234d7fdad2449016c64e34ad3bb5f9afc362466c8408eac272c9684a9de4919ba502c1eff8d2a849678cd40dfeace384b45850e37c6078926e3436d647adfc880d82aff47ab7107eb1c28db5d60fde6d360da1d971fac3f94d1d4e154f566e532c84f183f97e6d1523d646842c93dfe2dccb4750d59a86bfe65f6e21fdffa6167f44136c67ffdc8824fffbf35f28ee92953d469ae544235caa4bfa9c7a11e23f36bed25fcb223d58cc492290f8736bfa4d0c7835ff4663c42de4796c1e9d8ef8cce7eb07abfe1))))
(pk 0 0 0x0)))))))))

def case_4_0_1_1_1 : List (Nat × Bool) := [(128, true), (129, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (149, false), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_1_1_1_closed :
    ClosedState 279 (0x660100000000000000000000000000000000, 0x400000000000000000000000000000006099c200000000000000000000000000000000) :=
(br 159
(br 160
(br 111
(br 185
(pk 9 14 0xc6556239abcbe0dc6adb239f9f554c67d376134c7ffeabd1c6d63b239822479922a8b0b4f634a286458ca6c548eeaf8bc2a9f53e1f5dd495e23e991a6352c4d66a9dc47060e5d316bcfa9cb32a67dba033d50eee990c31b106ba8e21c15f08e5f5d02b9a71a79f14b10b6c6f14a7f53e3127ebc1bbf283bf29b67ae2a5c3d5dcdb23abf643d58911fac4dbd3077e54321b98f51b7e2227ae6b1d3a988ef201a7d563941b1771157edb0d5a70bd44d58ffaaf3d4d55f0bd440f7ec3f121ca87a966a60dbf57dd3cd361b2c517aaddc31d97f8dcb8eed4be6ca2f22f2231068e7e9a25d679e9a65ff50a7fdb21ebe2b18528e14f2e998a970d926f35751fa61147874460da385f31b6ca40f5d8f9462fa36cde9ace4b8e657b35351ca73f0a794c63667da90dfa08efbcaa74c0426be86286fd7d632a8fa066bf280e2bbd28ab4142f5f1e2c4b31bc7335e20de6acfd4461bb8fd5f42f07d97ab776a2ecb86daea2f1b0177a20cdd2db0ee536522368f1f)
(br 164
(pk 7 13 0x12b92ffe3f7c47ef1946becc7e20aa517b7e3fd923f4d763af770e9fc0dc604b31fb1fcdd0e6dcd598333408f363993340c534a31415281f8c17d4a53fb8cf532ce895d48a552fa21c8b7d30b19f57fe68a5161df8ca97d149ca1952c6a61913d3be22bddf8cb1d9a0c6a5f696ceee99a97442dd02076ec3713cb5865b37599b4b7482734281d395)
(pk 9 16 0x1440dbab8f7f895ca5f582bfe1e9895d30774e192ae21e0459a9ac43b9b0e6070e94fea482b141dc1d1a5d4a6c73a5e5459a7ca73c9766d1baa71dc473bd11dd2a5f1946d1e1c7d14639f8cdc78f831558edd0c5dfa70b341d7a1f88a235d1af6a8e29f03a6d056dc7c1f0e54ba62950752bb4e01ffb9a0c4769736cc1882e695ecd0f1bf1bc5cd59853f131d6dcc9d920781aaca4e79a9934a31dfb9a62b7fe2c7d422d88e8c762fadf8c7d9266d2d9dd8622f4389f53caab2e94aadcc367f3f4034fc366abfc4e86cc72bcd8dfa0ab387e2c68e98c73606166f5e6e8b5d90bf0c18e71b3bb0c85e3f90c87ce76ea14bf2b8a47cff630a7a30c861669b18c6338a2d9ae6d72a740d0b74ef448f8c7361851e4dd8e3b0ebcc71d718c6770e6e36363463bb8c7eff773c13ec67ab351e761874e529a9a3c9930ca231eb8ee3ed86ab9b5becabfe981)))
(br 121
(br 91
(pk 9 13 0x7f1c985da01037a804c39f1db44039fd302f1746d6e7308e362ad37f0209e9f80e7c4ea7f4af5e18c2a6d98ee7016ffb44c37f44021bfd35da39a2cd94c7ba63d139dc7b63cd3195ab3dda23c08c201632bc30b35e6e4062d8f441b4edecbb5c4d8fdcd02d9652bd8ecd31ccbdb7f03a66a628247f5d02af65ed19ae4e72bd74cd6513da1c78abf92231b40899042fc48c74113ac824e151b5452829f735e1bf59bbf45fe88a8d51263bf95e3681a20da01ed13e291203b2e210a26ba7e5d8f87fac319aae37f1c46d039f9510a27e540c698de390ae2246c9d31b17515c5cd166135dc745994c20435c6b28ca3f319cea3017127ad32ccba150240804be418f94ccd41ab65c52cc257b3712aceed705bf130c6ca22a3f32d9a0817da046f1638027165009b59ca8b303af22f34f504835d01d93a61dd1f1fcea41c70084988fc48d418fb2975c7b764d6388c68b38a58181cfc3)
(br 107
(pk 8 12 0x11d1d3e09ffb40ddd0b560ed92ecc95989af28824efd3ff4ff3f84dda044984ca89a5f97427cd3f3e2784d93cf97436d37fd753d04061b597b42fd3c76eb13c189af311b85c9ff8e62e8e6e2e9df3e24cefffdb9e18e240f442368cfe4f5ace50f1ab306d83ffda768bb2a374432f6a0c3d9036ccb2bfe46a1eee7cba7709af67282779309e92626eb0380eab3bf4e5fffed01c4d932755f6a09234f7ac76d589a325047eb93f7590b56d507474f8f8243cb8dba2becc4fb41277cf89a01771ac0d351c2697f5652d6239a83129ea7)
(pk 9 13 0xf3265f0900ed967e3e5f0309e2aecc7ecc6d39dcacf47e3406578db4f8499e92cee69a4cee9a4bccad37ff26989eb33f9b6be73aacee5f09ffe554d11c4347c525e65d91451fff3d8ff68cdd2ce213fcacf82768969f1ae4b43cfbb895cf896992e466b943478b1fc36ee38b8cfe1b42372c984a586ab2826e343930e30dddec08260209a19c58e824ebffdabe66b3cd5da09c7410db55c8bb5683da03443fe0f680c32ee7e3f466b0334c480224da8ca22789f444f6b9ee6e25a88a346ddcf8fe073c4f4380813ceab011b4cfb8e8c71a0b92cccbad0f1b1f5208ebb562389ecf89d63953d9f13dedde3e3b5fc0ed33bf904c06073581e3e9e09ed3860e27c22bac4bff6f387b770a50c8a9b23fda218aa4b9547b28da2466a5b8c25c31b77a302a7)))
(br 120
(br 127
(pk 8 11 0x65079ae0610f9696acc4f68a892681e5c475d1568e5303c7c13032ac0d1cfd3c3958b4a3f55053122559576750c4aa9e8f1fed2190da674c627e5c868f4a91e86abd334c3a275e0e915139710d2a267e2409c576a8c7c08d44b9b33eee39748fb3ba65c5678318952d9f6c302a2ecabb61b899b44954b8fc478f83df962e06328d88ae2ac697a507f74f3af1151f9ed94651b10d5ecdf347f6a3894f45)
(pk 9 16 0x1c934ff27bb63e2ef68f163f68cb8a00b65e38a35ce6abeda58633cdb148f0c9b43ed85e25574453601c76ad119e6d8e3286a521ddd331c4c86e20432e984cd309c321b887878b29f43ed4f8d4ba669d109e6832e9c338a8eccb806e50c09e7ae703a1878ba06e50c08154d730d11771da6a26b0bdc8156a6079b44e2a5026c3901371f1e6e2061af374452e9c3d98b3a1c8cdaf7eab3ba61b8699a878da8d0030f4ceec9da870e88bda3ffb51d8b1e768d9123a39c4d780d1951b3448e23ff8b393c527512af1ff471959a45269e5a552bbc4e8e6f147d9ed86628c506d478744676c2f1fb0e3b44f3d14f8f872b926e996662699dd924c763f170422808a27b12020db55ed3a6c932acc51c4983d3dfe0e33cd71c73a1c4825a86dfe8e9e8a09edd2a8874f1d2e8248e9efa24d3da72a9b048454f2aa0a3fff6c7c7ff684c6e47cbacd4f05299734cbba2bc4caf0fb401c984a7aad5ed4134f129a1c253c6d88c4e71b97a1cba13571f06e2ced1d93f))
(br 113
(br 109
(pk 6 8 0x24cbeabfd1cd780f9f127ff9e578080245739b3a039046dc882e40c9d115eabff31396b31af559b11a6c9b59ad9860a5973d73855b6c7ffe2a9b4f47)
(br 157
(pk 8 12 0xf4f90c860d76be89d1cc1fad561a835580d0794973d74cd4eaf829cdaf2bc7d1dba075e866e89044b2a819d0fb2e06a74d895ecd7e83f5b75e2931fd00d895ea4ed9e6aa5fb1af3a6e881e9780370854e7b6c7e6d86c04ed106d3e8f2a15f44d86d87e1e9ed45dc733654bb9f2cc57b34e9b006c42e76ed10c5f56da7e9b90311b3f18a914e6a7a389e3d40356659d0cdf57eacc1a987a60a4c81c7e9ed694b6c3a6c5792afd669b621e6b14f4716d8059fa7806c4975217e06cd62ab3a6e8857d136072f3eb279f19bbbf21787fea7b52db5d218e9b0d83d047aaa9fa1b7ea0edb4fd34d)
(pk 9 13 0xcf195a8ab0ff3d2b0bce22e157b9de62a75ec6898408c585abeaf35c8a335511c5cd9871512585dccb99e6aa213e4b24b926cbe9ea3433ca8a31ce73c4ad4cc466b11552b537344084f06023350d3c1c063d4db0268a81d9aa6e609ceab0303b3e04c64559932e18110d979fa531c368fa251a9895132ae7a0723f9c0e178780c6b98cba8a80d96046b81eaf346a867df8659a0dbcdf5bb9f7274ff196ab722ad0c1c04d5336f3d10ea64313f53ab6c3c36c30b1b6f51ca195636fc83d4c397c9c9883b6c6d3c658aaff32fc80d884fa99f6094a22be41c9519636dcb74ee7d374c624d1324f566bf7c758f14707ca42f13ef349d118a79579ae41cd9b3419351479d101a5cba4fc28351a5e8b1352bc35e4e8e6e229462571cbcfad9ddcfe7ff84bb172863f5ea6c219eb8d8cf2ec9234fa12fd4fd23ac71f283629e01b113c7d1dbae4031d31874a2e965fe63533ea6e7f4cc468635f281c86364e6a1faa69cb664b81cee9897f26224d5f465d3a38bb6c7b31fb9cf0c86569b951c2f578fda87a9)))
(br 112
(br 103
(pk 8 12 0x1eb0c8f437ab2e993ab513a9eb0e55c443255c4d449880f953555450019bd93ca46b11df9ea03d92ca3d7649b3b0c59b88afd317ef1863cd26254ae274871f951facac71262655aec82587890b30f23f0e3f144131c347853c73b647b297466a6728c6ed9d86ffa604351aca8978886fdd373a9496249a03f136b31a92b5318b88d5e6b661fca033b92c7e1f5def581f8807e2413192ded663f123b8fde34ac4868f0ee5321849b47a3820c9fe896b1f4f)
(pk 9 15 0x9e62b11678a950f10f14e8744b7f021b80a70d34185881359c3350fe50b330caa3c1e77168c36d92db1b4f12f7996673a08780c7c300a348f024f70e4edb4fc51ca95128a87398d31012341231595e31a32aae961aa674095596db1e17c789285f2a578a78eb6c48256dc6aacab630e8c85e08a72240617ca8537a9ea8f4da65812ab9d43c1926294d5602f1d905312f14aacffe18369340da4de9c8ffe9f07b42549e26751e2e4827224aa31dcd1fe9db5ed63e25a3e1b9b20a6d4063e1bc106f460249f7fd3389145d1963a1e986d92a4b63d844ce21e195c43cb4571c82035d4561e986daec9d9736455c7cbf47a78d906c4825553e3e197640ceb5074c46c91b3b0f6462049b328722507fe34237cbba69c14e7523ba7ffa309e250c1209870a24824a756ab1fed099da373f))
(br 110
(pk 8 12 0xdfa1869c4813052ca9d304e17109899504c97716992ed3b6e190d8e4b89838782ce8eec30368f0ca343719513e6227d9b2a374514655d4306d433ae36521c7e2dc2cd578f67f9a124fb8e5c4fd18fd3e12a53b5f0c1d71d1a5ee898c46d74baaf26d87444f863862409a18997d3020cabb0f1425c308ae54f89a304c7c4338b2c75c1bc75299af3151f27e8c751f9547b2a4a0c68d1fba4321b2c8f9b3210c6d623f3fa3ecb1a1d1ca491d128a5d0daaf18dca253e3b0c13f8ac6c68d1fb369f68f627cc5481b4afb6d3f2e0531b626f612b0c47b6d3e23bda28861b40e8d4f82669dee5cd33891cc522b28fd4891edca031ec498d148d16d8ca134561bdcbd283f464c6f281d2f1f4f)
(pk 9 13 0x11ad50972ed13ab3d5f052e1e46a8c74cff1dd4131cd42f65a5fda4767b14727b12f72036d8c53552f72354d703068c78041283da6a04864a1dc822a5e25cdb74435a9507ffb73f2a354ed3b79fc6a988546b90f6fa74c68a94d81b4c5f34af68633a9640305214cb2c863db3a8ed628ffe094a8c514e9c0e2c11dc4527523f6b10ee7d3f93d1cd64740db6024d745c51e20e208ee2f99e212f51b95eda586431f55309b1a21e7a094ea9bdbfe3a7edc507c110507fe94a7d009c9464460f83c2c3d9f5c68fdb10ef6160e5edc71a39799889cf41e8a4367c3da1e94ef1a3fdec3dbb98ec894db6ce9c9b472827fb1470d507137b7d419bdaa2fac4313912d6f61aec9c8b3357e8918bf5aa8b1a6c3c545aa12e412ee74e7eb4ec4a67e0539d5141fa2e7c7eabddc04c4b20da1d75f47fae881262f6863118ecb5c6e28a58614c6d8a3a94f)))))))
(br 175
(br 111
(br 104
(pk 9 13 0x337d43ba78cfca669dcbe278ce6f66db9db66862c6d38b59a63ea0f5e26d31077aa63e115673ea8e607639b0c25556d381fe83d79207a766bc78f54a40c06a73aa06598ed59487c36a76c9f0e6b5c6043cf2f38e5e719467929f38fa769a9b48c91df7e630d527d9658585c1c32f4ecb104fe2bc91489f719de7036e44ba3379c1c566c8accdb8466ec8751e577619ce3974dd0c629e7fd22399497c394ce688b1069e8e392e60cac7c94b84db74deaf0674398efea1d63cd59b13484afc9734d064f29fe6569538d374d3162cb29d4544d29c22c445dd11033a235abacee0460ce83a0fc80c458fa8063b9159b111d4e19cb254ee994eb19c9668c4e4b34d2c6e815c6be48e30bdbb122116683876580139d7b3d43831943a1d1927301630c7740e1f923e807ebca39b1b1539f)
(br 74
(br 103
(pk 7 11 0x3ac5cf0d5333c743b537273e4f01d9f67db267e2e1b118f25ce511f73e3639688fa87cfd98c570d4eefd739ccf1df3fc96b86fb2acedc18e6a2c72b15d71ede88064f2b15d6dea61958f0a16c290f465c87e49efdf5d32431dd38cc76e53639f1943b8ce7d2b534f2233f8c86cf67e2c6554cfa9e3eaa63a0e22caa1ecf4541d8b19f43a9a7f283)
(br 169
(pk 6 8 0x18b5efb34fd0e99ac4bbcb6f445c2b7638f7431cd070bc42f4da5bdd46500f96db1bfd4f01f043bce4f83d9a2b3a53830c6364f41e501bd7658c3)
(pk 9 13 0xdf4f9d45e5ffd217a1b3e06ca74e4db61e1d0c75eb4ee13e5d7a81d7ad6a9c9cfa9c28fea18316eb4efc9cf2db22f1d1cc6d6313472a7d4e46c5e4a92a9f579a73d9f3ab43a33fca0f589a538ecbc88caf6916ec4d923b5f44ba82bd41e070c064f9ea070d75045eb6f9e0e4363958636e6a9543176df3c1e1f6dcb6d040f3cba06cf2f945bec7635e54c62fa41159d8705e51f50e695a057628bc7459aa6eed61d9734acd051f7ebb1ba104ea2f5ad67a84f882be3aec913475cb70dbb1225c2628bc0ea6d34e7adf51cac431a0f29d2362faf079f8510cea2f0e8be0c34e65579d03e7d62eae6cf3940c9e069f67b3ec6a72e819740d3e5d85e33995ab5e5169cf255773e749542f2553eaf67b3f17ad03c19c89b26569c21f3ecf77ae72c19d0e83b740d3ea7970197c03a2d50e7450bc5f869f359681e7d9f051523cd209f06a74ffd0a7a24703ce663be34a9c1c2ed163b35e09ea72bd883170addd1b24fa26ad3c2f1fbb2f5117d98d39d0f00c1c5662a78621b4a2f1d2bcfab)))
(br 89
(pk 8 15 0x7ea559eb669c69d4e8219f55c3856069f53b2b9442baa976fc2d7540d4ecae51cdca0372babe4cfb7c0d4ed515be87240d4b986d86de38c74aa1b3fae0a14e399e5a98e6cf45bca6b4d1040f94e481ecf93952a2e81c2f239b6be35e7dbe0611039753db63c222322db15c1464be006164e9e97e0a8a99f85e5d9200f240c579e32c0c1681c17951519acfc14658e2b7d53e9214cff25d53959f8242baaab29320635ae395e7754eaa0e78efc14c9e9598dac9e8cbaaabc7218c8460a6572a83444af24b73e046cb7cd6f2d555feb3c5ba57924af381209c66579196079219569de173e44829534169328c66b93e65aaf1c119c9755c6729a7ac7cf2a04d3b2d39d)
(pk 9 14 0x4f437316877bbca36ce97c39a922ce975559b71a0d65a2bbafa742ce7c579e19c3e5c07ca874ee0f4f9acb436569d4fd79a41a7e35a7707cf0741e445d3a8a9487d3a0fd6639326e8d7cd27bbe7c67dcc1e67f3eebc915ecf5a3af2ab35c13dc62bfd33f1ca24f955a67f9bbd531d0c66a7f9b7c632db5b9f10d9fcdfae0c9079bf324a2c6e3b738f7c1e13d54d3f9442f27a193d79298cd6cd111ecd27f2e91feb3db60571c67343cd21f87ebdd2a6d254c6da794a285e9e0f1647d5bb2d384f470eee3edb347718d167729b8ff466f2b147742b8c64866b2cd30ac527bd383f1edc54ffc3bca8b18fea0f37e1d3e93da6572dee1853fd74bb8e4f52165fecdb75d6393ccd27e965e7c8b118862aba2df85e86188c945e8e0ebfd8c8bc5b5d72bfd8ddf81e3a631639db79f01f9f33d535b66d97ae33ecfd2257790a7f5ea4f4d2cbcfbb774fd1ccc41f9f76d3c88c418d8bfc7689bebc6c93c569bc30631d73d924faac864f18c9f458feb3fc2311b3449e8ecf18aad0bc445b745a45672a2f4f470af3ff406d8cea7d5615e7b50c5f424b9f28ea2f0c5f5ca494de1f5cb74eb1e7d683))))
(br 121
(pk 8 15 0x7302777967865ea8efc6c96507e2aef39d1af9d4e32b9d446f67dcd9ee55a5f22cbf1a3fe17b3ea3db04527b5385b1628b1da5c944de220f15ade71964d13b92c1324b3e6f0f692146f363245604be74c76f8513a7707764bf81e70fe05e557d5234eb8e8a5e64ccf3949effe703c757fb60c34f82abbf3a825237db202762c8b0e8129cf02b693d4df0a04ebc9165af7e8d539f09eff8278a9c7f269489f06384cf94ecf8d00502046e7b37895a0a2c018b13c4600d1c522d042549d86334561d6694f0c1d720eaf9589a385a86064a1b1a2dc6014ac09dcfb2c18f10180af1593a3f84d27ccfb3c1f6c1f2435780db2786da5f6e7aaa3789c2b843c7618382be09258966c0c615ccf77f664f32c680ca2b2754b5)
(br 127
(pk 9 13 0x1cb8d888571be81a95ec651d217a8a1810489fca7f0600f0d1e979c09145ec62d16298ecc7a98f3ecb7d2888996d3b10875f44356bf3c181408e58a34d787619a4d30da8658ebae2ae1f6a3d28a38a659be254a07aaaa1d392580e030ce30daaf0077c4413476584ff8874a49f130c183bfa1d0e89021d5186d396e279ca3d287bf7202926512c06190c65a3d290dbed451722eb93a5121f9b3d2da7ea80c1b53c22a67f6d75a7144446d06c6a5029ea2cf3c241831f6c0c0acfd2813cf69c093c4261826879e0cf2cba06cff8d29d1763474cf19666c347061e30c279e1fe36b1a36889221d12cc279f1a1b52da7620c7e5966936d90c75150ea192c058d218ff452a6a34ef1cf66d2cccfa19d7f2cb6c756777df944434b1dcf069f2b97)
(br 113
(br 79
(pk 8 14 0x36279bd9b8a89ef33cd2a4aecdcfe927a279bc5b66ff323b3f9a0d955e4baa74c74873be691a7344d1c4418db6923185e03826ba774e7c199f18c2f690cd624b9b70bda6e8630bda53df596792914aa5cccd0a63ae9b5cda81d5d7185a795776a6521e20f93fd4e780f063ae0fe6d2952e0799acfb7c1eeb8313072ccbcf830260d53975599fa5ba7414e5c2ed65b66b4b89bbd53d75f7eb8b6c4de17883a1d75c4de12980f099d2b06c6180a99627bfff4a98d9b7ca1ea9f530f0db4e78861ed242f695167ccfa893d593ad41bfd2fa217b3d430f3f50dcea613c6dd4db30497559a4b2ab1b60e2ce25617b909585fdb0999e6b0cde961e788be372eea865aa90bd9aa32ee4a57907b71bcdfa1ae8d8a2eb9bfd3b275a7)
(br 104
(pk 7 12 0x2190ffc18c3697df0a3472b1c630df4ab6d80e0672b3e0374ab0132725ce06037380c3008876e8e2676d0ea78a865e6396e9ca026618cd1965e7d67004cae90cd7644e165e7c4419e7c91ca0d8fa8e405b26c31b71cacb66a3f3e93a234fa9e598ee7c8d3e9923466a39ca73789f73e0e1a9)
(br 74
(pk 8 11 0x41cfa94556d954cf8632e55a2d2743bfdf1dfecb3c33e341ea4692b319dcf8333cb737d6e36f6688a5ca63ae15b92ab77ae2318d1aa4dbcfbe80385623957c6fbea358c10397d266cdd972a9f4678ce231881e1419d032ba765c12eeb7f5fd762fa3ea359e6783eccdf6c81ce83530c1690a6362fbe1364bf04b72190edf3c4b17c0f0fccab0535a317231e7b72ad5e5b9d77eb1d9a275a720905cacf724305f392980cda7cdfab971d52ced534835a7467d0c19690cb267cc9d15674db2a643193a1e67f3d4b5)
(br 94
(pk 8 14 0x755c9009547ab4e7c8eb59ac427aee7de66ca3ec9032939f05574e058baa830bcdb1db02af13f7090bc57ae8c9dd28e336e93ccdd39f0639617a8865a46ff54f7fce630bc018510a926d0689d1ce75cb6d82efbf6f9d97523977d9e3373ecf09fe567d152b6c69cf06dbed2635ecfa218ee8b3efe7ce83064a5a56e413a63e7852b7326de7c63e780dd536cc717176e1c757e7d6e8f2e81efb185e6b35a9a2fb66145f7c225766089c3a4fd0101ec5cf1e03f1f3e1799be65b95fb25d11554d042f2a22a1b607a9a0dbc88cd92eabf36ae89d69c820380766a9c1e509f85ed234d9e7c42f694f9a40acfb2c07b7e17a8b4d59d002a5f6c27c4ffbf3a6397215441ccf62aa20d4b5)
(pk 8 15 0x39be8fb9e80e3990a55214c60400c35bc298ec2c5f7c2214088ab4f45a6d83ecc02623d6075f7aed3d025aabb30899f36d96012dbafa3b6cfabd461402dfd3d37ccfb3d651528bd5a7a0f5d1be8aa144d9b0c219581d1c692ca2a29648dbd3dcfb2c184f8881cb8ded2a2b45595adc1e65a895972d0a984d155b6e4316160cb56e0e2e92b5331432150ede89a59a440b4e7407b3eac9926362678e838740f4f8967de35a469f4cf9668a9d0390d073c25893668a81c743c1a9)))))
(br 103
(pk 8 13 0x144513aba66d862e9c6c73e42b8d9e36e88cec697b30c59f0b0df43a33e3693df4922492e08cf1b554f60ccf81d28240092ceec92ab960a5c9b43cba9301630c3fb780ebbfd9868e0c5b8629e8fcb4a4289e8a8752c7f258efa90cab432781ee5830a1cb1a0fabedc98c57922a61f0a42bcb5c7f21d2faaa859c18641529d2cc3e181bc152b7ec83b708aff183be430df2a7836abe01e25be0c86a547e71ecf1623287b3c047646d259bed925a2b2e67cf6ac925cf7b2241b816cc31b1678d6f64b364972e6b1b2c72e0533e26cdf4f51f73e4b8c755b30cf5952c9e59a98785ba58feafd96f135be1365e4f3e376b75)
(pk 9 14 0x10ea534e32d2a6d8f6c42b3e86acf90cefecc6d0f1bf1ea8734e3e9a736c23a9a695e15e7c73440980f3e03029597d343534fd514ae40cd395d84cf851df2fa7ccf83b3002dc2de43d16a20affa25f69c6d1bc10ac378317da8da096c4375f0d5fc26eaf76d8fa3debe2a67dbe968a829e8382a50820f7c8632b4fb208adba0b4e0cf6ee5bfe63661a38869600a976e126efd1541df3f47f57b7896070f65aaf86f652bd0f7c06868fce20d5a4c55a4ce3bbbe02fa10d0be4c05152ac4d4980aea2b8e395592c040fc60fbbe36c14f97433b901a51e6953563a2aa52dcce85e6f43455058e1060affdb1b486cf297b667ddab69faa3c73d9f026f126c9957e58fe0413cf0c01689bf9f005ab78848966fa7c414a6fe1206188e31cfb2df4cfaad0c1e65219b2acb402aad2fd44fb3e8678d5c9b50f1f2d761802a1f6da82556364f884c34713ef131cfd2827dbc6fb3cf0b2a233824cb7966658cddcf9ea6a529ebe38b242ce9f3c59e0ff7ae6c94542c2c4463ebc60ad985b30cbb0b4f44d9b0c1959d))))))
(br 155
(br 109
(br 187
(pk 7 12 0x27430b54f28ad6e5a93e55795ee6171d473c90acd749f55aa84baadc0130adebcc7862bdcadda877e5008d2a85ba33be9dc08ac9e88864e6a4321baeb721a55aa79be43528ef4619cbe7727b7e50fb5e6a69dc86b6e353a272bf3)
(br 193
(pk 8 12 0x76b28ce934595e76b7e4c37f26df658276a88673b9064ca6e73f1cef1559dd9505163193a32dc9e0acceaf38c9eef9f4a8e33399625fc77555cb855f17ea57cff1aacce477c5b94c5fa3439bf2ea5419ceebb70e7d6c718ad97a7cc87157740e87971aa2b43aad0cce694377a24e38edc9e17e8cc5ce2fcaa87b457a7865132a20a7529a8e181fa7d7adf98e75080a014ee578a96f8ea8745a70ce930cb0743bd73e4989a43ba46ac2cba82070965e7d43da0cadb4a192aedc38baedb85a41162cbf5f3a5)
(pk 9 13 0xbb0fb487a4653c46575d586038f5cf99603aec3a52bd0caf430769d6c863d73eb6ed9ea14deb0d3da878435f21c99dd3c015dc215d9f43930533915be8a636e87227af435f5b13c95cd73e01d3e1e98283bdad22bf499215422b3934e1c902eabef694dd1a717536ca33232bd53da8ca4bd9a6daef68790c2ba2693a6a2bf48d3d135120ada80b4afc1654697d4bc31d7b46595cc7b336491d404ab29c37d0cb65156fa5253149858863b4495f3e6127ba28ce73b74b6cce2755b4376d2f194be934f185a878094f695517522f5498e83a8c19cbe93ed9270aeae7a5d1d19ccd22938f13d9d4cb933ae52956537f7475a61863b8c564f47749269ed412a05ae16e84475f3731cdb12430efda7859d71b79f93b37d349ca86ab01d619f95ee9d19471a9978e857a4ce3fa1d56be4f05df)))
(br 103
(br 193
(pk 7 9 0x19f4a863eabbe23da2e968d8f165ff1014a373b1d43c6c9864b84dd4dbcfd984bc59157862978bcf830cfb1632f9ace6339108e7d8ec53443e72f90a637331dba1867e511637d72ae7d8f893ef88b63ec91fbbeb72dd9f7eb19271602f7cdbb310ce5934bc58300b3ee667d6ec58cee33ee64588b14d1545a77e500f958f893d1)
(pk 9 14 0x244f6a3a5109c1375cf809cdeea869ee20779419f97c4034299c743a85e37f2738c4b71bd905c671e502959209e34282486fee65d499c58dd44292d468602d59fc8697ca3ad4c57f7c18f8a94efca7f1ca629e21ae89218ef8efaf80be65c282916bab9ee8974212e2d75cf8137528d7c78aff245d65cbfdb6a0d686a34bba435b21abc7ed62c4b955ca9e0257e5551b510e55c52d7fccba3a27c78e7e54b9e59cb471766126e62caa5f9fde251a5e7a2a89d52e8f957c25d2f8c4b121fd17c917c674bcf6ead43127cd72ac9f314d19b9f27dc92e3be3162bd8ea9d4aff16abe25c74252dc68b21af81419164f6385f4b25eeae795093298960746e782c371df0f0489686395bf309b53a93a1849c84e138fedca387e7be0194c5b9b62eaaaca96af00d7d2621a70afa59c8554589e5545a5afa4c3d5f9e88aa2c050a386bf6e7221956fdf111512be7202ef9d1dc85eaf8b21adc86b757c28df86af065b9540d2d7f95a9161666a59b99862dcf5e950055d50e8c0ec5a5dc2bb6e00aba94f48757be0c58c9cba893905a4fd99c58c0a0689b))
(pk 8 14 0x4d37d88df5f5d4041aa7a9542bf9b80d42a579b1399f8a2d550a942581afb5096037421f9be819c77c8632dbb8ce4797d50177c56d4724d014668149a5637c07aa0cca95be8fa2b0355a32e14ba50d6e017bfe615e6dd9802bc52ab34f9c5640333403ef5defcc20dcd799b8dbb712bef89f030c0ba2079c81e27c05b70bef34b861fa8d781621db8af30b915acb58b12b442bcc236da751b5019ae0becd860cd7f122c82bf55486ab45431b173f2d1ef80c6bfaab2b12a4aabf93454a049ce9b)))
(br 165
(br 167
(pk 9 15 0x23ce7eda9c1b71798802f6dfa2578b7323ce77eefb1520ae8c6fb84739895fe89752d583da9e76202f6d4e6ceda5e22dcca2c4dec852b62db488bf52ca2f5d5bf370785394a2f03ee1b30de51c5e04d945f169645e53e906366025ccc6cd8f05093661ea409a38beebbf9f16617ecf94e6015d402a2e7e51758b73360257d2476dadd43d496d836c1f6666e0f36a4079f6ea5d68b9ecc0f36a445a5b9edbb843375283441f2fd90046f094b7383cd85f4b5182d2071bf2f82b4997eccba856966cdb188e4c3e8e2f1052b13c1e6d84b2bc4605346026dd9944d81840bd6cdbf31c615c61a309016cee16f23a9e54ba8639723cce01e96a26e2c6f98f892fa311eb3a30f09a8a35c95ff77c04ddd54852973623cce71b7d18f127d2a06d660ff2e075415ccb95bc92fd5539260052c0d49b1652f0566d2f7701bc80c98566fd1e8e2fcf)
(br 174
(pk 8 14 0xab4b5f4b80de4b45993ccaab7257a5537378b00f6524c67b92b2f8de5c07d9c585f1b45fcf4035f79b38be080f0be1e9a7b1b96665c50616fa399e4f81ecfab9319eaf0f67fc80f7703d9f1375209be2b0783217bb6df4aa5afc5f463931f3ccf89e5787b3e118df9f1799f579663297e7d875268cfbb69e950f2acd245e26bc3bc5f9f2ad8a85eeb9b847b22bfca1c9d5fa1ed2f0a39075ebe17ebeea373f0fd5e095d6179bf9f0de6765bec565255b36647a17abcd8368d8069745b2a5f461f9e8eeaf00727660336f31276603379b83e2c06033607d1aff286fa5f051b115258454932fc61f751be2f06f4bcc26c1f179e366ea16dc2930302ce0835f5d6bf65bc6ea43b80cfe2f04719d45ccb958af366f9f8a5af6b95e57d2857cebbe7e0faaa7)
(br 104
(pk 7 11 0x116de578323f5383f53d9b7ca8be977542fbaa2405b848b3646750dc22293c1f9cee1d96f1d54551a2ccd3d7640bd35fe645948a58aead787fdb6687edfb26d827a91f9b03f5ff6cafcdd962b105c3b22b5f015bc6e4a82ba3131548f4aa2abf487d75d3c72952bc074f98f38fee153a3824fd7492a14c5e6edfb39f)
(pk 9 16 0x17f7cfca3b253d7e933c3f290a7b697a38dc538ab60cd4734d1af22ca4185c5994a4ff7f658a0f4f12fc507f9b9487e52e7b2334ca5e5080b5e00a04579e376f0e73ccf81bcbd1d9629ec455ce77792fc5e37c6eebb3e5cb4979322dc99f02856480a20bbf0db4fd9afa27380375733107c2f67c4a91ce8a5212acfd172479bd2c0597149152eeb9a4554b86f4b451b40a9c456292e73a2a9edb0a76f4a802526d94e0dc73aea3745fbf5f446f0a730ca83d8b0bc026fa94586fc580c98deef17e78df0f3794e37e4984ca83c1225c9efc5f9fa30f67e37a9c0cf30b184db168deccfb6496df08abd98cc68c4b0dc4a9ba86fb112972b28c49b9d98b7d025bd8a06e8bdb2240500a02c91cdc29ecd22c4e15253a790ae6c52148ddbc36c4f42902e6e9ed3b344291b81fa0c5b91062c0bb21f94831b55eca79d4e1ac4b999b8db0951f294f17efd78672be885389948068ad92b804528b9749d1df4bcdf0a702185684b94bbfdfaf02b7e79be6f458a31fb78e30204a904879fefc5e0dbaf692d8728253162966cb8ff7c8bc056fd9cf83b3))))
(br 170
(br 111
(br 109
(pk 8 12 0x2acd86ffc5a8e35cd3829b9813a2ac0614f345e022bca687d93cdae02de35d6dbf214b6c51b5dc760846d7b546ac1147cad9278dbb8d508a8f3fac339deea411f5ad66365a6706df504e90a639b7703c93cc7d2790edbd913d481b7df12d13c8a0a8d1cb6d0e0236ee725665bff98aaf1b02077d2cc6d15e34267dca036d99d889e15b7e3a11a7dc7d90fb8e4f1f6db298faab2bba5593d0e073fc879e95299197)
(br 79
(pk 8 13 0x13d56a7014de375f56b18d73a33cad9f33e72c5318d56b5cc3a52324cf57e91d1f854dabdbe1bbac528da7fd250ae344bebd0c773351f495639e7cfd3e2f0609f9f7700f5e798d74ad7e7f58a5461cf640eef750fe49415cf175b7071fe8e7714e4fd7aea9e579cc77656f24b6da474ab3bb9455dd450ec5c68631a7fc7ed3ff75154e69f0b1438bb8eec85401ef94c0e1b7ff2a4a2bc6decb141baf632bd9a3c35e43c51bb842269edc7fb37d9fd7703fafd90fa363fd9067ea1b491474f622dae8db37eff18856af6683229b03774b274a44f1b1e23f361fbfc6d3c64b1d997)
(br 74
(pk 9 15 0x9f3a0c4719e8c1cb5287539cc76e852c418d36b12e807feba8ffa319f576bd4e0a5643b6642bd78c6187517948c6c7f4186252c662aaced18628755a945e3ea2d2a76eef94c01ff989cc75483b2ed662a70e8291dcf07762fcf8e6361dba0ee7fe4dd06d1c075e45dd3bb240fb2e631d075e469f40c9af7ea183472352e59c68db1925d3e7a527d1dbac43f5cd17948a4faff14a3b14f31d6e7ea38c476bf7c739d299536f64af349d0ec88c45ee63a6d83aa5e12be2fcf1fe3bbeb7e27db63ad2a7072dd9e20a332aff0db7e8c29c77f59a620d1c1aac6dd9f33505df3386ccf474c54949e25765fe7fe7dbf67fa0eec9479c49f0506d70acd8e6dd13ed93116988ea9410da14762f0b352c422f63b318c75a7f41ef84f5a1d290dc5e0c8bc77aa0c60c753fce1f4754877658ddafe5)
(pk 8 13 0x3659f365cc5b0af4808e14fe2f1dcd3b7c0d2a20b1a354fc2d4fa1c0edbba5b78a3b80e174a9ca4cf80b644ba2a0a92efadf9cad96f8af4b14e801aad3ea7310a8a4c60a18dd037cac7c239968bab729b1739571aa44ab9d99250239837388e1cffcb3ba059f62a763037af95be00ab1ff830059f6362a71fc59b1b103526731418c0b3e9f33d0f1556a72901c5eee3b8c67767a691b49408023fdcf2b22fcf830b6555e2cd8c08af31595308118fd2980caef9be36e5b74ff38533551618b66059f72b1aad89da3))))
(br 167
(pk 9 15 0x2922cbc5d54d9ae8ba80a90b4a3bacbdbf3728d051651c5e3901008db9f94bab9a936c3148bd9b30e79dd525caeefe8de93117d9917a5eebbf0372e24ac097482cb814e85a51a7f9d2e0281d72a336c77e1cf38bf97fd416e8efcdf9fb70b78153851a9e70254a2dcc1adef3d51dd4ba81476b7c5f9b820bbf66baed8bc14985bf678a055b39782a0acdae2f2912f1d910520aa62f0b3be7368095807665c015e2b3166ce851bc6eae7df05545cb9d0480927324babdbc549b12602e7538a1d1ce25d3caebbb2c40b3e6952b970d8b2828dd18109f20a6d8adfa3e753c30a7b645f2f009829d2951c5e5d53ca8532f25f055d0ea0b2bb2458634620751b656d96f9d149554f2e154faa3299710ee1e78284bb94da0b5ce9b5cb128e18538ead16c5a3c0bdb368e036cb25527a2cacd745b51954d92a2d722fe8e0aa72b9709aa462a2fa3093b3fd35d4efdd4df0dfc9acae81ca8d1461b31165cb31165d64308edec92ca3caee9d1152edf526e2c539498d178d856738f0758d17a2c528bc9b63c8bca64dc85d60aa45d62973d8b27b8f27d4e2c9162b8f1eeea4bc99b1ed2717d181cf)
(br 174
(pk 9 14 0xdc4f538e8518146e4a89502a7ce54e1570cd8b74faac6ed93a572e72474f6033da19b438ff27f4e2bffc6c1801ffa57f53d04db00d3d4e3b179f8364b521706cfc230fc8a06f65ec59cf92d6e2bf671d48deea00cfe2f059c9feff8e469d9075e28ecc6c51d98da936f94578db90140abff072747179b2af0732767fe3936a737024aefdcadc02959b15e5a06866f64ec58af4a85695123f55fff9f726976d589e8b15897ab39cf415d59dce5f4d9753913d5eb55ede9e6aadbba8edb93bc9bd8e4b60827bebb969caacd3cb8937b4b9b2986c4463e6fda3955f5462bb969caadec7ff6c18bc771d5b68b0492612e4afab25eef0416de2a8ab422e2bb99f72f6157fe952b97a3127fa0292616b7a4e0bbf25d2649927047d97192174f0df0526570f1f)
(br 153
(pk 9 15 0x12c052b8f1db72b637073663b0764115d3ff91e57e97bc7410249b2677f081266e9a9e83b23b5a43720a1aeb4ecf54e9c9f8627e4a9ce126bd885f49d1f4de0fd66839f261d749504af0c26c98a4bcda5795ecdf66cf49df0c582490afec64cde4af38776b933ba153d56a17b11e5b69933bb17d0ee615584af571dced50cf17b346b9e2d4274931b2451deac384f7b1c9dcaf76d0d8c9a2cb71ef1d16a11bc12abaf4fea94c82bfc6c891aade3b2bce7e3933cdb1fab77688a9b6bd3c934bc78af7f84c2845af97b78d91d132a7faad2f0fd65165995fdbb23b0e084b95a2fdeb91eaf4ad089715dd18a0974923aff978f393a6ac9741415c3ff22d0d06565f471f218067fcbb1bbf01a5d3c3ba5d3e3e7693c875592c9527b99725c085bada549e6f299424f4baae1e3fd51ff4637e28ce405b7ff08f2d9fceeab2998eeb7f1a2dd687374c2d67479e2ce3cb6b71bcb833b106eb351cbc7cac76b193c12f426fa34fdb831d1a7e1802ba744f8e40cbca86fcea7)
(br 195
(br 76
(pk 9 14 0x1b46ed98253cbaea0ac092bdf3a0e4eec8025a62fa579df0c58c63a0e836c85d739fff1606fe21ec6e24ab755225ddf8fb0c972b7554e058c4a10144312b721814ac620679606030aa14972364c34a8162ce801adce814c4270d7834bb98b05c2c65fc40053dcdec4dd5483fd0cad265c08a069777f5e95430281539b0485b8de088aa08acecb897033a15e626ceb98b3f4a1af05b93ebe85ccba9c3a1b9c8368af8b720c04254f386f8455dfd7a1f39bec522ebd2a18c64b91ce562409d03680c258f9e08398b0682a62f01b40472e52efd8d05179881218142bd792d8c3d92d8c36cb98e52c5770af0dbcb2a52c53b6e12bd7a1b18c6ee3bdbce0cdae72598a9631592a517e3adbba96e0057499718b1ff92badc454c274af378746d98964b7ffdf002c75e9330f843637e0c98df06762f8ba3)
(br 83
(pk 9 16 0x299bcb548140baa02489ac25ae02a6ea337d98b06fe7c9b5c7c5c2f0b153c8fdb77525d1fea926570e4b8a46f92d48ffc6ea72219dfa90bac78ea23cd9af7ea558ddf81028ac932ea415b3278e5d4e5aedb5088f72934b9592eea8ad270e6fae9bfaa39478131e4c579e37ca882c150d785d2b6cb7d055f566c949ed6da0abc0c329c7cf095e620c35e6fc6db64ddd98bb7ae0dfc737bd8dcaf39311d1073d1dd98b0ecb92e6cb5b181bcb890bae7662cba18d8a790a42a7863b2c51b6c697026ca5e2c0aa429023f538160ac0abc0c3a7e06f2ea41cab4a4015579676bc013b752716e443313f0e5635e865be7c5886a6ebe24a92a2d668b5df8075e97314f5213daded8a52a7020c6d753751bc72e49d15ecd2d062d5d97531605154af215dc670204f87ad4c987749a78013133cc38f2653d07408035f26d550bd8299caa9160792438670bb109559c849e7b955d64a2c264e7b91c8104abce6acef545595815846850342015590d6eaf4f50a9978f9b1ec01437b30a094814d4a5d0cc58d051f028ac918be584ca98c7d2e562925d6d989ab1f0d7521ae4c6de3adb318ce6162bddd447cd927e18ba3)
(pk 8 14 0x623a3d812afe71f9d51c5e1d45adb0c64d2b9bc760956627ba309ef7178aad66215a0adb13cf1f03f3aabba12c0b7802c75ea708b63a15c12bec94fff6cfe8cdee10ce0a7150528c7e53ff745267d925304bc64e18a482e4022ead49b9308bbb2472c59163f7eb993df22f4106ce82d3a93a38be2c7eb9972bcf0d939972b1f9266f51a5c2d95c148eefb99337ecc5867dd379d0e8db27b3cfc66ffe3a49b3570b37df16a4f3e2e2fcf8e427d081290ab35f7c3a63e2a4825218e8ca7c234ad35c04e8a4637bf3ac5cc583df985c9d030ec9d3f29faa1cef80b64fc3ac6efca4867239789ced6277e0904f15204b99494e7e9e1d0e8fdc8928d015d0fc62e2f0e56318c9ea729410245e66a2fa30b4d785520c26c87179d8b02d783)))
(br 188
(br 83
(pk 8 14 0x369707fb227863af8bf0b1588254ade26e5c7e3c462ab016ccb9b8b3a1b5d3bf2795eba5d77e66e638e1ef3718de2c53eea07e0cb7279880f665cdc5a9036ba062b2781409567ea70cf80ad92e65bf768f61241399ec08052e52c57715fd53d88f06aca627815b7eb6ee852ab82a7cb83b56c58221424088bb442e39d385253dd6264d8a6d3b42acadbf31bb464bbaa4ae332614c9adc8e4c901d677319323bdbaa24dd701974f18c592697312b371f)
(pk 9 13 0x37167749b85adcdbb5740809c16fdda3b71c4dcad6d890dd1f388b5228ded05cc6284565cf66c09da4bf8a8c1bc715adb13ce77649163fd6ec706fc5ed177552519dca30317e786cdb193eea02a45682b6cb6c6de27868e2d88796ff09a54ae5c1b4a89ef605024b96e5d30b768455bbd81c454ee3974b7ff4abb6dba318b8e2b7fe753853a5c08a378a9f9c1d02b37678e9ffda7ee78be08831792e73915526c67c6c97312f18bcfd3cffb6c27d4e8bd8a1d51f84ac1bd91e2df8d8c463e27ea451a35bf19f4d789fc5e004fcd917899d8b060dfac86fee8568b331a6c2c189ff85b2c51e137e64257ed3d728ddadfff9feb23b1f8245e5d0fc4d4e5dc511fb6c7fb20938fc123e53a2f3dd1b7e194bc7ae7e23e31a9e5766fdbffcda1ff063e4290ae624fc2c422f95d9bc2aae3e7eb6d3fa7))
(pk 8 15 0x13ffc041d3fea8edb377213ffff62c08bd3da764ff8e86e0762f0eecdd1168bcfda7ff7ff42b2e9fa123a7f178fd730db7cdf52d91d63169b41b9462d36312574fb377e2c0a8e0a5179fb4ff86e07f1794b37ff0ddbc1fff83f8bcd9414edddfcf897c98971fff965d595c0fd6f6488b45e5285ba42ba577215815685637e2c56e64fb6014059f117e7e4dbc1dba15b3ede2575b4bda41d97bbb243fd752f3f8bc567f8e8ff95e2f8b93fdcf00e634f1d04f7d53a094bbf28ce4744f4f94897318ebbf03ce1e2f61ed8a79fa0f5414a9c82779c3a7f3bf023d8ed6f8216779611812bf74eefc097395d3cfe2f0e92e3b041b7d1fa79a46c0da2a9f69730db7da4ecae146e61b27b49cdcf84cf39a9147223691b8bc0ae2787e530a634b8eb18baf)))))))
(br 120
(br 185
(pk 9 13 0xca62a5f376942df2bc73260a75e14c37a6189f345be91f1db1f45fe6473b48e8f9883e4d2e1ffdb1f47874464b80a58e4c40db8a31596fa69cd63e04967bfcf17c2f823179a94d41b69a18f9c9887e627c234e2bfc8258d287eb7f96a030241a958a3ec8d405312e6868e0e2f0659b7fa1c2f08ad3a2f4390a36ff07a2896f0b50cdc9b5254136d585303d16e8918a964e1822b4e7d363e95612d394ebfcc4da36af2e9f407a5866a8f1f3f0d22acfd36ef99a81bd3617e28bb0fccd58cf3351aaeb7e3f2e18a6a2f62862ca86ab8f81fecb145e0d1c9c131c655da012f60cfc22c79bfb41f44ecbbe6fc585e434a86c133ab790cd3cbb51742cd29a7954da558fce16451fd2875cd8254a4b65971888fb28c2da6aeec30fc2d4d25cc74a528fc4d4f411534aa7b3f5914a274d7f987e7f98ea6e184e7d6909a4ea53fba430c51694a513e69fff12716abc45ff6f9f830fc2a8fc8b4b0ce3da8ea7)
(br 195
(pk 9 13 0x67ab13f4af210cea0ec837e514d2e6bcf213914e473cda6934f89c8ce42bd78323e47e2f1a6bc9545f0ce83a6c86d96fc5e7f260ff86d2728ea2d2a9caf3789d5b2273d8704fa5594b5e339d8f855294d9d4390e86ab57c7d179ff683a6316768777cfc18fa77ee9383a1d5395adc3bbf2e57a2f410d389e99cd9d15615257711953cb8698bce92bf862dc9bced8d9374e98eff45f26af00a5c623a46a5ec5832655856953b76186ffb695e571b65937f8eaf20cbc46a1e08b55f0a10e543fc729abce985bc273900802fa69cef18fccf1fcf02a9aec9d3f314c506d379ed5409da6a7b3f4ba9c0a7053e06fe33a9f023f8bc39d3e115372e3f4db1c64db4e79be2716743e9d4b98b288a7dbbc61be055574ba8a356fcbb1a9c27e2f4bc17237e2f0d4e96edf53b665c74e07fe6fbdb64cf8bcfc1749e954eabd2fbe4fe30bc539bc26c5002cd9d3792e2965c7e371304e67c5b709625c49c8122a9d8b2a19c97138fee8bb16174d39c4d9d1c492a797726f0fc6f1f99cba3a19c740938ba925d7925cb7b24c8ba8a7e1b5d76adccefb1fcfa1)
(br 200
(br 104
(pk 7 12 0x24c75bcc7b35e956a81ed9ab3cb655e9586033a2d7b550cac91cd78737664d581fc9b2c133ff4e68e5271ec51c06ec52a2601ff87e6d1e8437b48cdd3575e3d96e2e0cf4ee92bab8649b1f3)
(pk 9 14 0xd20de7fe4afd2d43a8e005bc26746380b2cf23a876a349d69cfc6e19e7e0c16aae4c740cfda90a47009d278bc439392b0c55c335f2cd712e7b311fe7bcda70c77c3fcf06a70ea08779c19e8168efa820334e711b350d9d2e20de7bcda73549504ec580c55711c4af5502e7538cf47437ab17635b26f94e67711e65b88a9bcf355386e0e26c49bb9e13353ad3cbb908a6353a08e87237f1a1bb4e827d1c44336fa6f36713509a1b4e765d7518a08d8955d1b6972389ad5818d2d399e1306c4ec58628a55a0c3188df02f3c1956870319eab8bc764da867b1451a4eecb4e7e0ddd054cf798ba06a745ede4785071494db18620cd27169c69e56cdd3a31679b3765c9d3416e6eea38bba4dfe63101c7e559de6d3d99e471d82004c39e3137eafcd2afb0c87075ec6db5c5ae339439c6725a873b26d43a1b6cd3385a62ab38f4a381bff4aa28e9c6872bcfba174e8cf9e049c366ace5a50ed40f693796e0f8b15856b7c703c1dd38e07b5ab174de5d3394c1bb71d07f1d097483261ec731ba4e9873c1852a0d99dce790daf9b4f1f))
(br 205
(br 91
(pk 8 14 0x6ff3c1967a7d03124fcead4139a7c7cf36027ba5c36ecbbf8a5d12b747fa503c512baeb4f9f42196dc13ef805e7dd1e2fd2709cd3e79b3394adf1bfcf11404560d5947e47c7e977ddf123377fc54a6c23b7c956acb8b0c6fc04e45550137be6aba6711cf186ba6780a18079ab4f2e860226552dc42714b5e5d159c54b0fcc30b355edf37d9be591f9319acb5783ffd5d6689d79ebf7c1a390ce24eac731dc77c02579e366bc798645f5e0c36678da1abe3e8be4dae9)
(pk 9 13 0x18d3e64711c4745334c585e5b88acb0cf323e9bafb1f1270c0ce210da91e3e431ac7e5c34f1f38c6b2837d6e17c7df4378223f9e0cbbafa03e7388860c65b36e90c0e69551f43713fa517cba5471a86a369f5c86afb4a691a7cf6f8ff6543b58f99c32c22a8a0f7d2a7108ad29f21a555f1f6a4338886bafb1f0f67d4503d2a389294963569c71238da1b8e24338b7ee819d0caf3ce2d3c6cba9c86d90c78647f4e78d98d3ecbdd0698ff1aae3472b129c86d31f7d117e97f0c4649e30a0d1c2e8fad694694fb7dfd4e1e3be6aca1777cd596342ea1ef9ab2866e2343df36fa37d0ee80e98f99c9c314767917b5002ebdaaf68bcc4191793ef8d48e238dc9501a873c01d7b577d4e19e0d1e2f7f156ca0a7be3143a2be9a78f87bdf0d31f7df3063be4545e0d1c8bd1f43b512017630c0fe66a00b0747a53f))
(pk 7 11 0xa5131c65452ca86fdbc0174ba6bfcc6f1d5d5da1cff83dda135bf66bd2ad48fa2c5d3a1b878bad2d3db8fa389d4147c1f8ed098dfc083f8bc63b58ff6e791652aedb8ba3f6fd90cb8ff6a38a5130e32a002fb6974d7f986f834ab1c9ced2591f9745b4a3e7505cb4e2d414bb1c9772e39e388df93694723f37c9d4a0ca53fcaf65c7fb51e57)))))
(br 130
(br 164
(br 121
(pk 8 12 0x1dccfbaa2e8c12da73d37e14e86142a9c08ba74ba429dffda5be6f6ad781e9e7e06d9bebffc4581cd078ea90e9fef8bad274ee22e8dbf3ecc1dd234f29bd9b83ffcd21d021d379fefb2c18b6c72bf486f578ba89dfa30df16f20ecc28d05dcc7e51f1f854ed691a535be0e0de119f834f6a59bc877f20ed62913e20b2adfb84e812ccb36fbccb3596f0db415e77495d052cc1e82dd95a37110b74af47052e57fba2eabd67cba4e875a4f1061f8edd1fe82de0b0b993c671d346ee0fcd702327cd7a377f23b974b6fe631cc0cc7662ebf8b6ef05278127)
(br 116
(pk 7 11 0xdb466799edf01e313bed3058fb64df28dbc6efa1f87e43cb9dc6e2a85cfe073ff7d5ecba68c9e2465778f86fd1d993d4b50df4acb93c1883e5f7e0aa5c424d9a8c519cecc9ffe2cc1459dd6fb48c7cf004a7bed305097e32adb6b30f1c6c4aa77ff0a49b7433e64f1ffd1c7c62010ffa6ebb843efdd97d927)
(pk 9 17 0x12e0ffd49fe6f01e92d99ad25b73b25d51c7c5b6965281847378352a69fb48060f3f5234bec7d3c1ad1b5a94df060352ffa91a9f63e4298d2e2bcaf02f49dd9b304fb6d661becb74e8ef4637da6348eb72b48a7778cdf8277013525993c682ef47fe51802a3ff1651a7d185dd0a9feba3277b36fc111e5fcef7688c04771da33346951f1b11f4ffe4a7058f8b6d2df3c4fe951fc87973f0ff9e4398ef98594a39b13b815ee974cf294aad7fc19f8d9af112b93d67c7af7ce35d0ebfd7759a7cca9118c08e5337fd8cb3394ff053a196585b796602be977a35382cce98dbd5f4af22cdbddc116774d789e8e076ce95bc192e47222cdbc080a8fd6c7fac9bf59b78cd1feb0fd8ef8268163340af0eee113ba6eec81eff1bf1950ea3ff8d3f4cddf2d9dc5de50e6c7ff46a538ce67d8fd98c63287bfd3c5118a6fa771de8ce5a5067df2d93c717716d2b4be200efa54a55b7f82a9271be6f1b9ec7403529f6cc13df5077ce305524a866c16e93f7c4da299c747666a1d148ee7b4b1f07418b6d34a4f1bc9731a91d154063f671605)))
(br 168
(pk 9 14 0xd2349be2c4b5f1cabe1cb562f1cb7e2d960cd2951cb472a6f196975c7fe9236e07518ef3a08fc3f5feda503ae77c369553f3b64d2958bc486db2c59ee2349106f4fb8ff77c6fd9271a968284fc19174a6ae6bc6f9c831cb669436d9710b8423df6c93b11c4693538b8dcc58d2b4c5be4f9e293fc64f0e98b45e14c5ad54b1f02f6c257c3162e8a747c1c2fd1a3e09a5ecbe5a508fff86f46d451b7b4a5e0727b72948faff685284e8bfd4f8488b82056fd90a84ff380e2f0b74b6ed90ca7135b9f118be8f81da3e7718751ff1279d7483f47d7dc6e71cefe196bd3af89399f7e0a39916c4295f0fca62c3e8d8fee18f8a40e62a7a514e522936e247c72a3eefff452d2056a0891faf6a87286d77c545e4d0b406efe25da553a7cd962942df06364fda48b1274f)
(br 172
(pk 8 15 0xef4602013f405bc3ba43f016937d9830ee414b03d67daded4a3410b29612572ba7a3770f03a965d37bbd181710f63bc5f46518ded2b71bda40c7df437ca6aa5a078f9499c4b76b7b5004df1f69c03bc40548b33dc5e6300f17949eddc020380a997a371ba86fb8a90fa743e8820dbecc8f71520471291ea8f7103179c602718ced3a0905ac7c0a2914b19460352070a41ef91f034102de3881ce65c09b49c62f1c4d36edf0c6ccded271026c69d66ba01796f1cb6618a4e23055c40671130f3b163ff4895f487e3a1e0e25d471f291e3a4e338e3e2ab95ebe26763be14e151cddc633b9d0d23a92833b558f050c4ce771db3417d8f91f45e14297db63ad31f45e150a4cec782bf8127)
(br 192
(pk 8 14 0xaf26da513a7cc54ee8f8143ec5a3e538554bafa2e945d4f8eec75669eb8ac49d3c3a6f3b8df464e8b09d163f9dc5d7c13cde4e8b69ff4ed1fe9793a2f3657c2a82d7a7c278b36f0fcf41665c3ca43f297f1b8ee1685566de3b97d3e3f7509ed20dc1ef3edbb8529f8ea76c1522d663bc7c75df9dab37a87b7815a8a5132913a1476d7401e958916cd02cafa4e91f06e272e44af2bc27625f5b1bd1787ebfda12ecf145f458a769c023968c7eff8ba513a1)
(pk 9 15 0x21eea024eed0a6ee28a71a709f7dda774832c14e9759712d7545e03eeb2f28fb6eb88a55f18a8cb4d2852be8b7102f984e3885296becd1214ed387f272597f141db30a7b3a30b868d2f1191783b70a9c2ae206840f1f53cbaf6c47eeb88cfd09fe33abb447eeb88d7c45a5946520fba84cb84b5fa5d588c4a7b28b4ba855e4070dd53aa5815ed275623154b4a45b1f07dd53dbda8a35f1be2c16f641eed367b6de6c8d98b02f488f8fc24a57c074bc5a7d294a02a1ed393e6fa14d96f817a4df3399a5d34eb57089f6ba79386f84fb388f48ce97816fa9dca15c0f65bc5bd77fb917d7547d6166b87f70d580f6563ab483df04e8f95677483f67b676bfcb6c7e27ff8fb371d0785f030fed3947e22f651380b3a0741c4fcdb1fd3b2150532fdf074fcbe8f89c7a9dd9d3056a14e04659a79545eb317d17f682745eb6328d8fc253ca5edf3a1af)))))
(br 185
(br 110
(pk 8 12 0x26553692a06273f0a7af3220c5e45f5e27066e157a936b6f946cdb6219b523f1493b1107fd8a049ede5db60721c1a58f8046af139a451b0347894fd78cb34c5a47b290303c3a5219709b6fb880c9d4e8e15e24fd1787fd9cb8097b067ea710e3e8bc450353f685d4554e8f86f1221893906a414d9dd27c50a747e18a4c49d1e1782752e283f5394b7c76a3eb47e29ca47e26e89f38a3f2f2a47cd222e2b7d2aa7196ee01b7c77d48097bdf53a3f2e3c853b253e0c6688a529f4aa9c59a947e2f137618629493b145e0d20e9f312712a13e8b8b0c48434fcad2a9ca58fa391)
(br 100
(br 168
(pk 8 13 0x42f363f52459be8b669fecb14ff1b00d4af8fc361483578d87d1bd93e3b31609b493475ff197160882f98c522ed49a6d1b7d8fc3086a4d8ed9b6fecb88930925ce30bc9a6d1b8f806f152d24ba0db6be298b0d81c36978b1cb657cfe94114c7e64f447d4b1ae582886cd26e4dacb8a469f44f4336bdbe9a7fb26c94b941fece68a77295f9a337658a5255217b37977fc4d23f1b6cb14f11fb4efa6833ccedec8871f29cee86531f29c438f8dbfedf21e2b281b49bb27e13d29f49127)
(pk 9 15 0xff6914e5d2cc076dafe2ef841edaf38b1423ebfdac5b7a1196c5013e6e976ff8046527c5774b9fed904ef92e62996d2df12ca117141265a7c66b2dbec5d919afadf5374ff0798b8e7fb15bf1f9386443f195dad3877551f96dcbd292b99bea5f5d3c5a15c4577149c66c7d161ccb81c09789de3fda04bbe9a50be7e47fb5a72db66b7c777896e927af08bf08463f0ad9a4b3f62a5c6ee10fd8a97b74dc1584614cbad693c5694de3e5b8c6df271597d2f708329397f16df11f886cb15ca4eee3c6ac770baaaf9b32e01e3e2b93a50ee978fa2c0a385c2949048a367d1fe3a8537707f9ba95e21f96d94f496f1c755f1ca077d3b9145302832bb46fc2f18f8bb9a372e56261f983ff304e369e2fa7f84d98ff7c7f9e6df972b1f8d3e625fc5a77c9d4e3ba4d5e24c2697b4ff0cb82a4df469659f4e33ecb93ef882be887274a2d27f38f8522709cffcc8b15fe27e5792babc45dc9f480c043f269f49c59a913b188746d989c7f2e1fc991f13bfb39f))
(pk 9 12 0x139abce0ab31a9b520da3e90daa9073beafcf9ad98014e54b537b22f84e3cc8ebe873f0e50f9f0be7e276a0fd7d0fe79bec846138392b13c11b4528825586d49abe7e1aaa8d50c13f9aa9b09677028beba9dc4975f10b3870575cf46d521e71b590d6643b594c15f405353058638d5775272221d28d8b6cfa531b274704aad054309ca40a70552fa3b9eb0cd390cb4ee4e36b292655939b1c99f55939befb6df99e4657ae7a2fb7cdff5299563e9ddc6a4d8ee9367c7d55a081402bfdb295bac28ca72655b67dbaa4cd394c8d268ee82befa813dd55682bec3f6dac7c79b4e3bc6acc6c099c46d0267c8d22a9f0475503a7cdf598d80d1553e21058dcf81e3e0ffcfad033f4d2709ff2c95395f89f2591c1ce33fc655df325a7c5a7fbba688e017b623c288e96e6344f9c9ff663b9c92c0cf34fb28da56a7)))
(pk 8 13 0x14e043f29fb402d1f23ffe189f9b0fd5e15e9f971f8dc4c1391e4dd8bf4cf8b6e1482412054e960a7029d52c4f8b2a37f488bc4a95fe029d3f4777144c0a34fa6d53a2fc50a713ffda311a3f2e09fc4674244daff53b28751f149944dddf8647c30b7ddaa70b3a4e21e159d27176b29d218024553a2f29716f83b0fb6e80f14a9dc51f9795220097b1d6371831962f0368df63718df43463f53ff898553a1d2e994e332892556a7e2f5189f2852a3a728a509f895e9cc64ab7cc5950d8ceffee5a353f686513caa192f431b2618c548749c862753b2efe2c2f)))))))))
(br 124
(br 151
(br 155
(pk 9 15 0x712ede8e3a6017efddbaf4a86febf1d50cb34327e09c68817d8d338becbbca4546ea13e5a0081ca6f56e04f8102da6f56e76bc8600fbadadf4e89a65b3b51f985aa508587c94a81d209f8695037a03dc594a52dc756989f60c0efbdba540e9918b19b6651fb83a1207ac5fa5ed03a5206bcc77703b5fa422ddb7b5e058315f16b73ed8fdb0c62771dd18ed2a27ced729595da677de885b016bac476afa7c03ada550cd319b720f6d2f987252a74081d03b2816bd0edd06302747707f7e9c773dc3b4efbf86005b4c29d3bdb814f84131e6810759618a7ec18184a61bba55f65bbef4e948c160fa823ee9e89048e99654bfda3df34b43ebd948356cdf4d9f7135e15e56c77d367a777a23edf43ea0c33b13fec6c8a602fb7448657b293a1f74bdc4f7614c0114df53d054b0ddc8824746527bb8d2ee2dbb56efbd6070bbcbac0f0df4822ea1ad95e867ded770389543ed5d3b4be71f)
(br 170
(br 113
(pk 8 14 0x28d7b5ed39c5eee403a8ebeac13c6da5f54634d99daf1a5f45edb9c50cee9810bd1d69ebcde28f3d0e874e68aa8e0a8e0e6c652397294d9935f54608a94a1e99eb869e9e94e6d99dfd030b915fb99eb9423e7a34caf4f56b9be93547e588a5a7d26c28af2bd1dcb4cee9061a5f74c2680b7d12559d1b194602c01a3b979967a7a4eb12cc9511d6e05ace14b3099c4ec1)
(pk 9 13 0x1461d9bddda63584a8ecc3b7769a8dc5f49f52697b9a73deccf6824f63af28ce24f694113f8aee20d9bdc8f716f2bd0c6cb1802d8f1d49f6633f4c8f69acf1546e2a433d699edf5470cd252a3b32550d4652039483168bd7dd37b718bc08ee3a3b83a2408ee02fb0c578addcde468ea8ca32bc0bec311c9e3eecfb87d468aced8eee51b4acc7de9518908bf676bda77b06e3b765e6fa24a8cfad38fa69c3ed79ec5302ee768adee8ec63e1a7fcb63a528e0e86f6efb579f6af0766698b6d37b5982b62030457816c514c1823b1419dd143a053f0c62fb318625341405805b49ecacc6ee0af2bd2ed63a639228c4acb3630271dde8c69a54b3016c6efc34d7b4f59adec8f0c2da6d35ec71c1ca28369fd9d69c828772395bef49a7da1ceb04fb4c19ed8c09667b698ac69f4f8ec4e8fb0339cd76872c4ae8fde0b))
(br 175
(pk 8 12 0x8b1ba8716791023e8ed9d3ef4838e2a433749d0221a2a4d8259e931be948e825be8ea6876324774aa86691d20589a7a4d134e815c34767a2a214891cfb7342989123be85623bef34ee90716399484f810d1f608471f48ae9b60d00e7838bc6911062948bb5e6c4458108832188e0cd3b13a035252819da9a23475da8ef3e9c76fb12c9f0386b310df7db4b8b060b)
(pk 9 15 0x47eac853baf8090c9677017d06ed906e8b6c97c3c6f1bd0e0b7d97f14191e12c0614ee7d835f0e85f1dab0301863cc3d2e2dc47bc162f8658bd216a29da0f757114a070e3b7a50cb196e29f73461a5964530b641c58e5731788a1de0f68229d5f4f872eda303fb83602dbd0c696581b74a2984823ee350517b41c168e0869f66c5e9105ae194825816b10dee0fecfb35514188a074c161d8355a28ed6e53259af9a074805c62ceb28cd86711c6eafb0a546062f0fb068a318118da68ca60bba01c4fd18d28a0e2c13e8a0e0b47222f8073a0a603c4c0f71694ba35f047d20e1d3483b8e8e962c0f3b88d451daed055f6b8705f9f24693a4382ca31da658657b8c1c168e459745eb4c163c557a57b16761887a505a3911dc1761893bc7fcc0f17dbaa91f47d131fba6694a3eee453caf3d8e2a48671335751d95c82d1f0390da73407bab28014f21acd8f3575ba445d0cabbd3c168b8671f31a515463b40e1c16147061c7d1ddb1))))
(br 153
(br 127
(pk 8 13 0x2183d86b299caf76cec6e06b4ce40d710180cb434cff61b00d5a8f6fce4ba0fd3710cefb1be7831370c7b15424f6ee3dd5b886d1aba9e0fecbdb236e96e1fa7e611fa69791eb65babff6994cc7fa2dc0752da5f7463b38d3dc3925937de5e71a31054f956e4299dc9f2d3edc91e5a7685abc70e4b74fb53fdd89a7f27d6d66058de89de34dc46727b11a667096731ee32e2d0c7d38c68a9a77419ec1c4eb4fa7550185adca766c63a1c6cdee8c1b81b8e816baa34b00586d1b8bf27ce346ee1ef2f38d194602c6ec72f447634f1c9e69b890caa0e88b5890c3194dd8f7679dd186eee31aec2cb91022cd46ee0eebbe69e15b1c9e12453028d77a2c4678099df655a1bb2ac040dd247bab1356659bdbb95d1166eea23289a2991537e69f2f1f)
(br 99
(pk 9 14 0xb34aa580896be6200c35d4921a9586892babb9704bcf20be7c91d80d14e4065c0f80d67809c8ae5decd84d46f244d0273d024c75e778d97d11c98d8f824ffe7a5e4bfec1dffe561d95bdd342a2691e14c9f038efb16f8e3b76caf72b76a572fa201a1f1e364bc1bf6078d51e62a8abe0207b1c47b1cdb4d7795bb71971057dbfe5e07914a2d2fb729a25e71652899d5f7507c6e1e7eeed67a23feed2370560ddef6ed4baf7f323e8ba2ed4d0a88ff69c917ebcec6e22ce9352cd897ef47ee8972ff6c5f47c2b4d3617d2c8f95dd7647fb40970cec58c4ef1f0e8bbdb434d1249b1f97f7f312d6e21a581b525748caba06038b76443cc723fda09b2ebaa3e2bdc8e5c93bdb92e56be3776b50778fe93b7d9102b9720ae582c046e00e377bcbf78d50571aee338924d978fd19789679af8ed2b2e188fce2ce5f6020c32ef66c04d36dde1e02ee5c6ee353)
(pk 9 14 0x1b26bb447f48be8fa2c9745a5905f6b5116e4ec7962199befe5c5cb92e4982d2c82fb7cc3c077e61e96032e1b8b710454e2962894c6cec0cb80f6207eb01ec52d2e19ac745e631dfc85d297fb7231cc7440c164b968cd2219a53972df30f0edb352fccb7a2e411cb24ec0c5e984aeaff73a7181e3243dd6749a43d4a027427dc60c4544dd3d3bdfa6078740aa54650ff31bf0ad34768fb8a2f145a689a22f362df819d73cc3cfe4d08c26c59dd31e62c26db52d879fc3fdd92ffb2dd840b25e0f33544bd7097e7e29a379703e74e7b188c74a8bccedac21458c083fa718a2df7a4ee98c6223b7e634db91625869412c3ec23b2e3782c3b3fa1f998a9ffdf8fe5d7edaa79862eca62ac9a5b0bf75e28debccf3ed33d1e761850f3a7d92f357d910ee5efb2d856fbf7a219a1e9e334b09fd943fdcb7e72f1f07)))
(br 155
(br 103
(br 109
(pk 8 14 0xfe0483c2867e32ac46c585a9f570a216e94667e30ed996534f518f65aa3e377c540103b28475df82befcd2ac76ca2df77408ea277df645e69e1dd1363640fe6a20231014173eb625402766fc6e0c7c65f7f3e5d5e93df620891245397df220c90a65dcdc745bee8d996e2d84f3377ccbd7d812533375ef912f48d518a695bb9f658970384c2867e314697dfab365ea3665c253dddabe83156acf88bb91a675a0207a5)
(br 108
(pk 8 13 0xebfc5bb1c0b1b8e3ba1bbbc3a0dd9752a195761e3b8803a5b84ba428790a29b1862ec32e1f571d312c9f1c92c9f0e977cb060580774ee185c2edea1ea37104bc550c9274863949258e93ee363b3df2ed78a65a215ca7ddec54532d5d7d2153f8eb6627e190c1ba5cb74a9daf6bc0b827e8345ed78a62f574ea7e1bbf1c3aa32ea553e5ae344cd37da6712982486327593e256f4ec06a7dfe0f861edca8aaeb8c28ff69e9ff7da6005d983da79aec017beff1153fa7d0a3f94e1a94191)
(br 117
(pk 9 13 0x3a0d0cd13f6951f6e5cabb6e5d017bf4462e55df30237ac48d2353c964906dd1dd31f68774b7b76fbeeeb4ce96ce352b100facf345d1221deb4ceef9a872c2dd2eb4ce9dd06de889e12bca0d4f18b94777ee8774c8974c4bba66f819befb4add699dcfc14e32497ea51956e96b31777fec1f6e3ba7403632fbe2d818f5d7505d3cf8ba956afb1e23559a5926e89667df012ee06d54ba6444b3b9cb4a7d86dd9beb672dd07c4b20c28e3418512b3852dca942fcdb11104dbf2c25afc5309b081ddc38d16130a4b51dde56be61e2f7ecbd7635337ec195bcf8be1abee940fb8f4f6dcf5c1b6f8829b6f83ea5b73b2dd9f6f9be3971dbcbdad186ff9beedc22e5a53b1e3f6df72d99043686745403e338d2d670ce82afcaf2ea7725c1487579916c0ccf610dbe56a1e37)
(br 116
(pk 8 14 0x632e2dc0efb0a433b0ee5f7dc44b84f960789fb7a32fc121b83ae93c760f2ae7127d7c675de5fb2dce20969be81e07c549500e1eca2dd319c21cfe4384f787b369beef3eb2966e2edf637087325f58cbf884abec0f2fe26b9660f13ac433b4f01d0dc5dc89eacd43d37fb7d880fa9e44ef4d8c3ab94372143c5c7be3b5dd37d1eba6df7162e537c6e03a877e504516fa2eec8ed75eba6e2c437192598feba0f9d9c925a5fbc5d7ae99dc310725a1d765dc43f3e559fc5a121e2d091b887beb7218910c483e2a0dc03a35b2e5764b1206ebf5d01bdba5d199f8c2d0f1a60f9e8077f2dc8755bb973ed7e37076d9f7d87dd5a07e58513d465fb94d967c0d4f7100f87f1bbb5)
(pk 9 15 0xe834aaeabc3d6e3b03578970fedec869dbad3b5581910e90a0397e4d970ff32dc388793d6aecace138ce51d5bdb1685376270d99c44ea1be32a441d5ab718b8ddf992e5f9752ee408a8dc5df2a69e9e83d46e2eff5355a1d079f4b2e889becfbeeccd37d85d4b3ad3cf831698fbf3425bea8c5e9d0ecb8713b47563c41e943ee5c5eef9d224b8ea1485af6a14c9f34f3504797a63a850fcf83860eb3d075181a9ba33ae47d51b1095bb66710e98b901b7406dd6a5d71855a42a5cdf2bdbe6da6741d10a342db93ab1c77b701fb2df8653d92078edc3848c559b4259ea5b9614ee25896df860ee10c541b1f7c315079e9dc52835fecd783f832fd6eabae977977c9ff6350daebc5af7c76713bd4b74429de0a36d7942dadf7ced866ddbed46e1a9c61424bc7bf581baada9e5b882fced2fc7be5c053ab3feff2435862df15954b3ba30ff35f)))))
(br 99
(br 109
(pk 7 10 0x67978ee3387892073d9345b8dcad249b2e07a5fd3fb99f7685d19cda4bae07417d1ca9a729cdc67d2346e92094b83f78973dd35da150352a5f4137e5c77e4cbc0374926a08b9de5c0bd595682241282be4177e487b5)
(br 163
(pk 8 14 0x19d9f579dc1a9d832dd2d7e46a520a2f8ace407c4566761fe5a081c29496d57c579cb57ba97cb03f281e760b0112cfa4945976df397bb897507165ee2ccbceba2a4bc0739fb1565606edbe1e921242e560673e59de3b37d2c3b2b17ce7ed243cf3070be73f612d8ebeedc4e92f3fddb7c19f2c1f1d92c2cceac73ffedbe927db7e5e7d9dc1b30ad2cee064f9c9fc3c167bc3d240e82d412dab1cb305fbd36bcddb88da3b7f8576e1d9a958c64b733aa08440623f60db778195bb1dabc675d425aea6dafb50f4d97)
(pk 9 14 0x1c61d8baacac0ce7cb9772838a5afc8cabbcc4b43045e695c544aa6a5dd3b160ac2e4b39970e64a854cd4301ffb3b0fba2ff6a681fffbc0f37788ce65dc422d3406883552c5b95344bb95aa9425b92d54b1607c3fcc6f84b51f2cb3924ae5ca24b4306d3150bf9bedc6ee2c05c4e9b1952ecf4971b7125c5b9df988c5bb4042bd25e5c161cbcfcb97392659d9c6973b13e7bd721acf8aa5f984bba27c2e065b2b91019dbcc3981cae95220f161e0954b24bb126ecb86586a295065f32fa5bb10d567697762dc4e8967243c4b5f011d144ec00b97938a92c3cab3b4ab89d1c57e2c4bce23b3a809fe0bf961f2fde096d52f07af81f5280af9b3ef2c4ae1cddf311ff0f3ecb8f30a80cc65eaf0e4189fba088395d2a741a830f5f00d2d7500ce52512b8b81896e7150f978b4df7)))
(br 123
(pk 8 10 0x3dd9fd37b0dc06e0e3b84bdfb9c60d883714449c4cf9c545dded0a0ffd39f74dde038e244e33e9c73eeec6ea03dc4f75d219d9dc3fbc7f1cafe8704ed3b619fc1f28fee7bfec09a0f644f819dc6f044b0bfedb9097b2ed078b8fe7725877af7dafc9f07ded57c4b0fa034d1da192dc58ec867d4418cf8e3b20c9777bd8c436a391b20dabcfbd7c7bad11a11857d6233ef3110c9629a392589f7196b18c545cba2ca0aba1e0d497cbefd38b)
(br 91
(br 113
(pk 8 12 0x5280e98bbee34c1c359c07fb895d05ba59006dd77df4f485d3b0ff70cd02070ce32d1de6fb8b5ae9a58866c87a634d6e921a97cb0f10c3c0fee12c3f4edc0fd37d97ab7198bbdd84bf77784bf74d096b4c54f2d2e5f4eef982692ee878ed2d2aba025ba59b2b84b03974d0f1e79a4af6e950969299b2b8783fb85bae80e2b9a09bea0e2ebd737dcd52c590b40e708f55a96336dd2a04039c20fefa74c89e6089d8780ca8d3ba00e941c532ecb8087c306da69a1ccb96808b2f7cfdd0d7f33d4b86541af73de1911e5cb81b53b64bf9bb0f4b7117403974d360772babc1c2a5d71f70dffb9a8d5356ed21ae7d9ab700ade186b9f5b804c61c2aaeee9d1)
(pk 9 13 0x1c6d660c36322c8ce9864672587f967b8db4c1eb54be5db8fa4b1b02deed316161f5612f4da7a7b06ec4abed45c47124fb9e584b71650f01b3feafb7152bbc36299bedfbd5f74ee974ec69bdfcb03d0de5879d70f71c544bef7634ddb439dbfbc2b87f9777ccb32fc39d334dbee20c958eedc6e3b7da18e7ceac9236dda59fc646e1fe5b55f1ee3e92f4ee8bafa430a6ec1911ee058e238adf4ca62ea49c4dd1023ccd89774e370f33eed3b0fba4ed75daeb8611d71b87a68e30237c0de8df02378202beed27ba1b28a5d2f71b83c7c0f9e62ebed10baaf7de15f943943cb8724967295f7cf81f2c3c690ef5e650ff747c1c0f5e84b7da8d98de086abb465bddceb18f0c08e40403b1298447d35cf9057b807cb30b0c4a7dafe796071fd5fda1eca2f5fc3b6bdc96ecf814bbe8f576fdcbe97f2c9e8ec76d43eedcc6e4cf83cf125b8cc76ec52e0f8df4e0b))
(br 95
(pk 8 13 0x25b50633e0c040f77ba726a5a8e982b3cd0e1e11944ec44355726bd50e76d5e6079fc3680cfaf54d43847b23656cfa4547f8968ae98684fb57d8f343c3a893e584634ffde58762bf35b66d0fef0edf6925facc0b029f16e9f4b2cd25150d52d446d3f8ef27edc0672d47777610d5f6a2df3b061df9bf66abe9a37972940d31e9c5f1f6223416cc030cd2b5b08de0b1defe493e8d5e63e86e779f29568ec438571e7c74e7d02e881772f8ee0baad24771abec5de34a3b89eecb6fb2f1f)
(pk 9 14 0x1dde58a52dd91a4e334bed0d1a3253694b439dd49f38c1f7e9c58af3295e775b3a700ddb3d75bd37b05babcf5da5882276f377e5f7351bc167b802c537f226a3bdfd7576429dfd90a559f4bd7863da14fa5120b18f69d9af9e7a3b0d53ed596c2fdd7c7c3bf5032fd6cc561d4fb62a71babcb05f8783398b4d1249a4b788e375ef0b7b2127be1d4fba7a14d754d05331bdb284dcf83ebfdc26e7de60afbc0ce27d7600c3cfe4dcf905f9ad8ff0f269f48e9b1116458c957a683caf14b0ea4df73fcf35b0fef3cb3e90ea0f4544f8145ec84dd9a1341ff50109a1e07ee1cf916268baa2a8b0fcfbcdd9ea32bfcc6ec7d7ffd9109e867f269b67aa2cca4ff709a8776d6cca8b0f6ba6118d5ee01fb9c4065fb53d73f84f9cb51d88b8879f5c0ce4d49f5d40b17e66bc4d5151e271765f9f6bacbcba93e8a81625e76925f8976109f3c6eab28a87f78ab8560672b2d408b1de67de9ac87b88da031c477396a2d817e58efc469fd80d766a22e3754d1b8d95b278110fab1580fb8df93cdf0da1badbe8baf88b6fbde0b9e6fb351934b1f97))))))
(pk 9 15 0x9b2e4b9040d2f668a92e652081a5ecc6d06baad9b14037774550da361f9e8de7755c19d76cc475d374794ba145e6fb749b2e21a8c2830c7ba76fa3ba375175f4bb440b106d1bcd5fca516dfed476e29a79966de3b67a6a87cf87805805acc59f790ed5bdd857812d02cd68c7c0ff5e0da8d5be6223750c6b3cf8108aa3f660617f2e06d4e3440601aead402cd68d7d5c1bc3dc4fe2e16f6683638c4b32752cf1da81b6d4de1ee32f7547c7183388176a46e01f9f5aed8e6f735dbcec6987936090ba794e6f726b791c1f570855ba50ce3440711dcccf878797748a937dd0c1fdfa60c1e3eb9f7d3cc44f37621b9d100f3e23a70a01a68ec9eb621996f74d10df5df774c658b68b8a3b11a8d53cd92853b818f13bf9adc30961920fb842143cb29277f3712186ef701e1bdc2af392bddc3793f7090da6bc1b5d30036faf09770896776f1dca53da5db5134b60ddeede3bf7147abaf86ce2d37b8de0e24fb85490a8b2aed89e711bfbc8aec7110af2f3f708d5eeec45eeae3a7a23b01df4f1e9ce9e15dfa61c60e1776697bafce9c9e71a234cfb8e4f22eec6eb23))))
(br 164
(br 152
(br 155
(br 109
(pk 8 12 0x214cdda9daa30787d85070e5af3d0078572fab7ee1ff0fb49e20f8b361bddfef57bbd0a41f75a8ba1ef56681eee66f97642768bbb2ec07dd257b4956cadf78a30793d34b62783fb81ebaa41e072d9761f64973da8ccbf76b75057deae96f7df4bd5d2137c21621e25c1c955bf782c39d65a524d00a8cb4e8e32d6a14dd5e9087d5b03fbc9c580195bd6cb4bdcf720ecbb8b66ad2298299c762d8b6f77613aa2a4f8716fd6eec92ba89be9510fbe95ba184cbeeedbf9727)
(br 79
(pk 8 13 0x26e9dc77ef13c06c549dad21b63b63b21df04c5dc3cff3bc8253ca6d8ef824177a581f0f31d3f209ff295ba5d6927bd56dee4f5799bdd061d7bcb872dd063d749bef7279dcbfd763b21a6eb9876658cb07e7dc7601f29f6e9d31c5c2b71f7cddcd2bd6b1d3272140f521aa580c6b0496d71e5a7ff435a24bb772498e8765b08e5c6ce699aaf6b99a4366eaf6bd119e5a7c190da610a1bb34cba1ed4ba5be980fbaf72db4dde6a5f93fdee1dbde146c94dc3324d929793f37c3afb20f779b7485033dd46debc7d70336c763183cdd363167ba8d1a5d03ce6a614ba3b76e9b110ed202edcefff3bc4fd39de27731dec5461fc63990bdef26989f9763164b8bad365bd5884e72b5529f75)
(pk 9 15 0x1745d5bde2bd743d481d09fd3bde9b11bec4872eb13b350f1ca66996c6e8ecd43f4d4c161ec299dd30b86eef9be1ed352049180e21525cf6db718ba5de536cdf4abfd77370b852bef9a9dc287a9ba87961e1d2da084987b52d83ec82173d5bbbde72bbc6ab732e09dee5072dc0cf7ba6a774c6a7fc2deb4cb66a27c1c984b2103356ffa8b45a9627c1a5cb763754c5974d4bd952db7cdf0f0c40d2e0e6900b5b7bf708be507412e9beba532eb19d15e4b1979b754e9c16e45b63fba97646019384f2adf37c3d49de1aa9e32edb6337bad24fb22db4163f0f07305bd81c7eb67793fb875c06cd7780d4b99caeff71dca2b4a441f25be5809d2748c277b8c429b3d09e1d978cef2909ddf9a1969b596dbba8b6d8825bb62f61aedb7d00fde93d1d98996ca760bd37f22c772a5ddf0d55f752a2ea8bbbbea437c77eeeea969ff04a5c196ba958b0f1881a549ce9757bf7a3)))
(br 171
(pk 8 14 0xf507bfc8609a601885678a334caffa6c4085cc1318fc1628d3e8fb4c1f7599655d3599df7dd41f40f4d04411d218bf583a38d969ba60da4f874ffa78ac4ef7183a42ab8387717c109534ffe57d35d318ee69089521255d8772ba704ff628e9e58e5823ab74c185ba677629be467822893f87e3f78ee3bd374d8dd64618e098896824255c9e3b8ec14d3bca32109f77b18d7134b53eef042d7f5183f17a3e778ca1242054e3a700f781ff841e9ddffe3a32c7d8f94e9ec40d6096fbc0ffc57b915ec74f63ef442543fbdee32a0c5f570e7dc1de750fef04905dd4e3104de9ffe0c7cd6038eea74b0ca2647d3c36d9e8fffc18bc84275f2c3d0474a70e69612c3fcb5a1d04824a92a6f63abc3d68931c9e8225ae87b98bc1f3f)
(br 127
(pk 7 11 0xef1093d89dc4177ab8858ad237d5ecc76abb4a6f969c8c1de8ecc20ad39b313082ef463fe9b4f90cd13662544d5c09d9b4966d3abbd818bd1f01dadacd36966cb23ea5887db307f1438cecb8741fd327)
(br 131
(pk 8 13 0x9ef13dd76c44f095d9be64dd908a476ba89b31741acc4e23ed55eb313d1d3b2bd03d66025d2380f2d89ee8b68eed8829bb6647d040d744e13b7add10b3f32659de90e2837ec831ec26baf17ee5b293658a2ea622546a6ceae316b1aef9befd3532c1ae82aa7c5afac40e98d3f765c359c22eba769fda257e6838b3bd8dd06fa6303d8a7704766a5b9756f0f352c7b9cc1e0c23adf34b75ac49c03623c7949e0b148c6fae1385caaed05b1ba8d6961afe469f25eb9c8e7cb0615505819b63b55c8eb7cd63169a14a5eea2e9d00dca1f58c732f1574ed8a5e0b122085acdf2ef0697271def677b1ba8041d976b7233d26b94ec193ec60b7fd3)
(pk 9 17 0x32b7e3b65e28ec4d4fd96235995f438fcb9718c1f0ef94454b42981658275a42de574e474b8af4f0619606b59ac406cf22d89d3a5cf722dcc18ed8beb7e459bf007c0f958dc66fd8e150ce1de3a2fdc8b2d35ba6161d701b7e624b989ebfb8638e18f98bbafa74459db8fc865ad63a5374c9cc56c82bddcafbbb29a9e02bf641a6b14fa203caf4dd962d5c03e3d64c1df7c9bd656ae1e03c66dd3bb176ab862ab9f89d901e2413ea4491d8842b159f787f52620fdd4628247270ee0904abe3bbf9c55b18e27a580729bb85327c0f05c6c452e51d3eeb0c6a50e7bba8423a1ee0b8d88c6ea1dbbc6b9d9d8233fbc193bf87d2102983fe206e3621f58842624f0aa3ad72d6307c1de3075deb93ec60c03dbc63cd3fd761e3a8c66a8e9658cc495cd5ab53d03d1577e2dd4a7a5825adaddae3516eaeb79303256cd4e5631d060b90e0c1e6381eb743e6b5ddc1f23bd88aa2ee793c1ea4c41fba819218f940f0abbf16a783075687474f8e4f7df20f95e064a7b8d8eb45d2dadf8f3589382143fbf59de3a12ddc10ef34d4cd353ba2332c9f07e465adce30b81bb1db1c0ccb8563169ba723)))))
(br 155
(br 109
(br 111
(br 105
(pk 7 10 0x2752548ae8f124a929e3789242e4d9d43ba681dc671a9d7fe054d5be279ef66446f9353c774385d6dd87d298a28a9f61c2bc4626a785ad5bfeb776405d0b0f2b8fa5a87a209e29b1df19671c2fb910abb29d402cba8ef3261c95317929dd3fc649e9d4ca1d02c654ea8ebeeedbf)
(pk 9 15 0x125c60271a1f644a96ce6e5ba80f78e5527f37e1bfe3e9da443abf92b936f1ecad033c64405890e2561fcd5efb1e72bbec3e82a5b2902bb9654e4fb945eec750ec932445bf7fd610f59c604f34af2765a455e195cced2b8195bd16805c6a4f34a808d701cf453e494a6bc6dd25466a1ca8a6bc37edfc54df4abfb2de9f635df4a4025b0a2924a6162ce0b3f1efcaef261bb052149d4572b829be8a6346b71a1df4a616eec8b4117dd9045460735f8cfa05d0afe6b9f758ba29be8119402fb7da5e4fb9d3fcd4ffbd2d876fa3eb7e3a3f9f40b1dc3a8fdcf73dc27e97becbffdf8cd27bcf496dee9a21504890a05bf95c5b5e82bd3b2ff7b8b37d4f3dcd4b69a21748d7bd6febca57193c5af1f3188c5bf595ffca515b8ccdd5e9fb2f70992fa4d621f4ca526469f571a1e57850ae35bfbaee196526aa2fbba14a57bbe6257bbbe2ddea529d70ae296b4eb744693d08a8d740f9e885225b257ba9ba48535577ece34ae296b315b3c4c44293d3afc6477ffcf52bdea877457f2408beceaa56285d2a23c694ee2daec69c70ad404f6573afc7fe7a949880ad8b632196693475d7bbbfb267))
(br 103
(pk 8 13 0x12fbe44ed3c6fee81bc160907bd174d6dfef82a12682c077ef5464f493016cadc304ae805bf2f431933353698c9adaec177c3b931bfacff645e99b6dd446fdd86757ad874ca31364740a5c6d21e5719df1bd9882fc47b7ab5c7762b1a4164983c306e7fc9a2ef4f124e345b7fae99cfff74a3fd342359b3aa2c3ccb7fb101762ce0a0fcffac3feee83eb8c76ec143361c15fe416ec980f177a4224c933ba1d1d53c295c6158d599681559cbdd21ccddea5b0a177377776af5b0eeb623694e4b6ea1c73be20b59a8ee93c860a37d4a1b6cc64338ca0ac757ad8dc10b92d528eea582c42ecdd4428396c587b5)
(br 95
(pk 7 10 0xa53ed7b7cee28be9d194752e770f1bf66321dbd1b832922f4ecd5eced2d9ad9bb8af66d1da54b7de6b44ad1635431a3be3137c018527a1da787f4f0c0f1d96c6edf6a1351a7e4569426ff9a9ff7a3547987a6bb2193)
(br 87
(pk 8 12 0x49a7a2dbf0ce37f2ecb0ed4333fff7833ffb48377fdebb6943664c75d9057fde9088550d783bd9baa0b9710ae45a878a8e4c5befa26d21b1219fd15a59306e35854333ad849a17deddda31c6e95bd0a55b1b8b677feed0ac2b52c9fba683a6aa52b38dfe71e2a21ad9ad2c9fbf0b66ae4a16bc65579d1ffa4b6673d5fe317620aaf6aff31d6e7fadd5f2bfbc2c9b546ba4c1d3291d7dda5d9fe8693bd17b2af73dd97b5bf0a876c36f96cce21d28926a9c642ee4c3aef0efa7356cdd40fe1f4e3b6a4318bb352193095d6e77efd3884762e141a99eea04b931089aefc17c908ea87762293f76fcd4b62ebc67f08ac9d2a68e5de876bdf970f)
(pk 9 13 0x15c2e59375a4aa74bd5d033aaaea8cafbffc3bb310bbc6e2a926375d3dc9319dffda27597bb6d926127fcb8ee3bc9a337cdffb5d0355585936aa84fc3c312ac98ce154b39fcc2747f87fe72633a5c1277e4d190a0cf46772b1d1e7acb41b43ff36327da25727e912f749ed9862b19d2e7677ff22eef78676976d29feba6cbb2175cf7430567fc9e928d0bef6e0768fdda4d231fcfbc9bb126978e119ba1be8c2ff75c10ffe57bc426b1a7b842d3ff477495005aa83ff3724c21e498b617dfb42a9a177bd0d4b1a7b86efa393fbbc77a1f9a55ff1a21f9a8435f9c99c9312bdaa27ddf73d24c75dea860f00d64b5c28af1297a1007f198efaecbbb4922cba57c16762442fda94ce770ee72d42bdabee4da393b793b98f9863324ee67ae47729ecbe82577b30b9646b1a5933f5b)))))
(br 79
(br 116
(pk 9 14 0x177fda61dffc6e7b86f2fc612d67787539445c2849dffc4b71dd3bf2925d307f0a3be6e5d3ba4befd385d95f73b5743f339dffc22ffd5f0bb27d88b07092d2149d25d3731ea2d95e152e773b0ac97972fc645c29df3712c7aeb3b853b85fa8f159777e48d163f216db0d6b32e3596838fe17ed250f3bcaa07c4f772db33862aec8647dcc542303dfef7a397f201fc9dc7e3b8af731dc7f9bec8ef73d32706f47c922c14deba6a319d2cbafb07c278951aef2412fd74dfe1dd0a4bc54f52ae7ae4292eef7975f60f87f285b74797de07f7c5b5d2149c0fff90bb27a93c07ce286fd264fadd0e374274f3d7fc88efdde9b9865bb5b8ef0f03c0f9afd9c56c6ea409cfd9723fe935d04ffe1399775d92628fbcfa5b69cb949a6ba4f6e2925c91e98faa61bdcd35d0b0b29d3224e9e13948bbbe673de4c2abe90bde27d3b6cfae3e887ea770ba638dee4e699a65b5d992fb2f1604e9751c3f70bbeed386cb03da693df0ee12cb764dd3b2ce9fab8b1)
(br 122
(pk 7 12 0x14467d9067700eebdc57ae83d33a51a88b66a3712544ee7d0184657bae065ab651db9d8dfbcf70dc3bbd839f5880ceca37ba49a6670fbeed3a2765c27dc988f7a32eb4d8e98b)
(br 123
(pk 9 14 0xb408ddcd3520d97d2d992ef3bdd38c7881beb8c649c6efa6c47b833dc3bff16fb854f7a304ea0f37f76c9394dd31cf60dd8c4f8db315de33a731bbe0bb8a407c05b1cb6d2370c631cea5f8541fef261ea4f07a94b03e13bbdf466864a5c138d05dc5d3bff2786e258ec6ef7cb247f8dc9e594958f4fc8c5ac0c75c0c033aeed4901bb464e6ee472526c9b29e4b3dcee8589422857fb27bb918a97789ba2d638b5aa7fc1024962142bd98e0f92dabee3ec1f3500fe3bed056c6ee4f71f71c76638dc4eab774f8efdf76aa0b131c0601fff2c8dc43f682a64c3bd90377bb9f8d4b63fc6a1e0fc8350f061656c4b0f73ee1ae854172157f73507e6bcc431833928476b87eb92d880c0f727d72583d8fb80c273ae0f85efba084c68514470a4b71f7eb075ccb8676039ae77a418f2c3dee697697e4299e273ea061d7f10ee19b606b71d732c8c2b1d38b)
(br 111
(br 175
(pk 8 12 0x9fea7d80fd7fc75d6cec42a2e7092ad677e4802beb2ca9047d52a77e6e90c113be9ffcff5b9dbae169ebe4a76431f98b3bfa7ba297fc7f9ebad8fff2ec4aeb4ee668c60fcdd73d92254456f0a5a7712bb2cec7fbb32c1873596907fcfb833bae7a9dac8af062c8b2e6df5a57de921c0ef5fd664beeb10d3e234a0e59930a07eab43bf7dbbd721545680fa1d2a2e54f516819c6cf7cbc2b806ef5df4d259e2fcdd3a0321c438b6cfafd72e8f1c70648a71667bc7f5c72dd079a5d5a13d21cf76927b6e694f395f5de6e91674ec68726d3f6882ac6870b38efd4dad5177973d27ff8ffb72cb1c9e270b36df499af377d48b1)
(pk 9 12 0x1749e00fb1a2cee513b3bb7f74df33b98777433ad93d883b8efcbb24765afbcdcc6e9eadf19badfb33f784fb53fd6c45c2a5ce5034aad3b8b73bf301a7c51d65b2a74f30b23a0fb359a0aa75184a67f42c476ff27e751dc751bf6b45cb859d8c6fc7fa7a4f830fcc6e563e6e8b4ee13e6fcb244ec86355c4871bf4acc90add3a13f744fbb974bbe588a8ce9fe4fabc9d4e831cb21dbf2d27cbf995fdc07eed8a783a63a5ee7bb50e60c9b5c91ead20ceec56ebc5b3dddcf32e088548bd2713b2b8ff350458dbe937c5a539b98ad99c95d4276794ae439bf971db7c1a2a578f530c69d703e5053729dc75513fdbf778fe5c2d3b9d85f7018ff423a72948ead3b8e588b729d16c9e76c60d2fe76492a0e5e3ab4c29420d68b5df3700cb79472833948f916fee19a15623491fbba138d9b9d3b9453852649324a72ff5d8ddd9))
(pk 8 13 0x16c3b51dd13d24d2eef27d4ab6a4a22bc19ca73727f96d4c9896389d7632e579d10ae54a218fd88eb9d9766eff5799bfaad9c476a2d2eb831c4b62da89d736f5ddd935852c65c3f34838b6e43f532612b0dc41dbae058c3a4bbde743c1ca584461033a395c35e1f9e59d4b8165ca5a19da3ba0316ecd4b214613f721f8e8960fe64c3c5d0f0cb95cf2ec5fdd86e200dcc982c2dfa0dc9f65c21cbf90d793720eb7ee1d996637dbd41884659c8760fc8760c65d280d89dd25d2dbd4a5265d3fc3b7515290192e0708ddf93eb8191a9736c3bf5cd621aeeb2e9619def70f7ba6a6dadcebb92eadc458d125cb09eab79371eb1a92b0c8621cd25c0ea48603cd77e47d7119708aab14bd3)))))
(br 94
(br 117
(pk 8 12 0x9e01fdf25d260d6c59efa55f6354a80feff28d57f74351ad7862e3df933bad92adfbd11a066326258eee38d12df4517d3b92f944a5b7de581807a7ae5a346942cd7dd99dbb0521d59e8e9c1d233e8fc93cf56c5859e5b540ced5b82dd15a34bf2c3cefb8fe6b919160e5b96c312df4ed20e01f5e80f81d9edbb191bda097427a65f7352f574d711b3d46a081eb4b96ec596314b83e746fa461e318e9f4d64b28c5f2dd53a6393eeb351349ee658c41f6a863ef23d37d8fb69af638527b3d707d987e07a907c3ebf8fc0e039ebfbad80741060337d2ca37d9d9701fe581ec72d838b704fcdf0961eb6a5a8e9cb6cfa579d7fd31be967f3bc13dcd23d83a53496ed39ac41c01e692c2581bbd7d3d3d7537a37)
(pk 9 18 0x2d1ae42043fe29d3f516ca86bca698ddef6e9666e6c98da7ea16da6c6835e0c7b83779a96cebbb4ee002d6dec6e2d8b6c76a80fcf53f64a64cf2c925374fca2d25b9ac11a83867af2c7f0b74cf504b7a3a7de01c199ebcb3cbb6c5b0ef5deb9eadf4df407adf4e0a58d56eb30fdf79c376885d7d5b41039f9e581d74cf4f77d01ed41f4f4ec801da87e9388b72dd662594285259fddf2c3ce3ee2dccd4bdd4b2e9aade88b2ba41574b2d74e99d37da635c841c40f4fd434cd7cd9bb8accd568759ef9f50e2b52ea3956fadcb310e6dd4b0e9f8b601b5c9f935180d662135bb454c5877b1e7a39437633ba91263ee4d246eef1f726baa4fc1f00ea306622d9efa744f703f6406a33cb0316d068847de0c757ad9300b75d6d46b71b96e38926e9d972b))
(br 104
(br 113
(pk 7 10 0xc40ef3b2ef00da87b8af45d710392a1feed33a1ce34c493394f2fd74c1a9063cba6392635e67aaf32deb7401caeaf270183fb80f5d9c2f500e70b8d97a677480497c4bf070ff73a39988cf7dc62038378e93bb2ef3f)
(pk 9 16 0xe9c118605a5dc9034b92ecbe58c2392fed231224ac37d01f69e5ba2edba540c3579272c0c0b4bcae3132c07dca037da8fc47e0101f2a8ecf925180cad786a0f9ac0d962ed78cbf4220fb9857bf98c1f34bdd97e40324ef6fa48b106654397d50e64b3a4e5190cb7af2ce1ba0183e7240d150b0b5bf96032a336adaf01aecb9dd30b732eefb9cc2de1cc607ee38ae9aa826983e5f216eeb4c3398f3d1dc3e81e95d33f2b10c7dcd2d43103d2673d4b73aecbd300cc407a7d52a4bba700da52a63ebcb8570ca5542fa430c7d794c374eec835e53fdd1cb74ff7a5d2d93fccba7280deca87fba1ca7f06d4cfb201f43ba01aefd99c6372bbff807b201f633f80f65cc6cdd62088c0c0372d7b66e9dd3524e2d85b0772e98075b6901edc6e394e66374bb7a27863c2d756cd7cd2a315d030f16d7a063701ee5063d7951a7dbba6a60b0d39795da40cbafd334aeec93a5c18f70ce7729e975f6e5cbf78d37b1a41d0546374bb12b))
(br 89
(br 116
(pk 7 10 0x214e6766b42f7b9209fbc2144b5878ed75cd49def2215cd48ef0f0ddef384ef13e6b2a2a48c33d0f52d40779637f92ba03aec290a96a7bc3dc7374fa70bde254edcd493f1827d36c92e3734d74b601f585b3bd3247749e142bfdcb60e27bc09855b6b3125ef8726ef79a87866e738531bbb22d8dc6213cc909f93a6a6db)
(pk 9 16 0x1dc220276f406853b9c6fbd6012178df676e833d39e405d3b48b67d9f79b775b98a4ca71969475b5c4c9853961da09cb6a89938f77c9dfcb0ca82a2a827604ee9806df828c8b4a4ee015c0cefcdd691a6339dd6da4d60ba841b9375cce33b96b4e6e63842ad08a9aae5f9f2cd75094206e80749dd91f66aeb11503e0677e416e65dd87d6772e9aa318334cc60697b0f9d906abacae5633b87296eeabd8cee0ce53b8ba23ca5bd70bde0b686e9d84aea37569d8ecd5e332b9492a5d9eddf3e58b52e651aad64f9afc90ca32a7c63992b4ef0a4435c9fe4d186a9cb5bb3d194c28a89f39d0813bee4e1add3c2fb8a5ee1b9fc8c1b9eef61f904832331d6db8f974cf72bcd37b19ef56e5b1bb10e481f2c72759dc9cc43dd95cac52e3d8cacb03ee5d65d5b66ab8cec0e98d5ee3b3532cd6af41016a8ef7f4c6e760b))
(br 99
(pk 9 13 0x66e6375b3dfab807cb57503fb12cf242d4731d3100d9efdd2540193df3bb88724ee56ea3f0971607ce8baf972e7999c12a4bd9dd4077eae7945917e6fb2ebbe4bcab8865a2ddbcc8b1dc85a874baf8a2c03ec54db979522ddb1d52b9b65d517de015d60bbf754879231cd8d2e09c1e07dddf09d75fb33865df117ca4598c8be57607efbd425f2a2f3dbaa7fcaf027fcb0fba9fe7d2b970e5ba807cb15878726edd52ee22402416d6f202335670198e90b40c1d2e2c3c4b9580330c38b710c7c44f9690d8aa55971649a40fba718a7c6295fcd2ad5273a03354ba8f32303159ab279e804e82fddf1cbaa5c061b8bdfb8cb0ad3ab9203eea2fb0ba80a9b36931c3d8db4da6587b9732caecd6479659e76eb3f7126d5030c4c7f32723ff7600c972601deca5dfc8a5060b1581e2cf7d485976e3756a37)
(pk 9 14 0xf6388381e070643e0f780ddef660ce85b5a17ecf43c415b3b078dd48bf17e53148385fad94bdd3cf7769df7684ef82c4fc8518d3eba762081fbc298e249ba765c083d9f46ee5d621d4b601f7c3b27f4ed323d37b15e0e8201c0ef7d3a09eb83da56c5b07b4bb1bb1166ec6a9e587fb803f745d7de5d6035d625d10dd94c0e99d1644f1ebdd09502d6c9500bdfbd699ca7291525eb09f0604f12589f25afd1a3b92f958dd828bdb30656cf5c6e699be698331df60fad80f80593c4f59a2316dca617625b8df63f1f667493ed7e71bef96e805a1c9e27ae56a1ea60b04550ea1b9a7a01454239703c0f5b3881c40b7d020fcf45b1db7e7107b6cf707c8c429dad9ff78e238c0abdf67d9c453d24b980e2ef79c5cf4f4db2e8030abae539ef977fc7d13d9e9cd1510b9e9ceeece6e032c3bbb35796d152f4b60cb0e36ecccb76058dc0896d74b8566bbc7be195773743bb7df781f1c927a42ec8caabb7d752da89e76ba7db7d2a554bd992a7ddd3cb59805aaf2aef3701d77925d4ba15c987710f5375)))))))
(br 157
(br 123
(br 79
(pk 9 14 0xef0a93ee83fef9362ec27c9825b37cc9bb212e9dc3edd6291e18046efe4471b0b5d05507bee11dc23aa7dd8617e15f762ec25e6aea3f18f260ff7abad8153d9759615c305baf771ee7f264332c71f4e4e8bba9e45977dc2bf373d9fb51762f1d3bb8eb127a2459a92a25785aff7abe9077c893795d7bc0d88f72cb1d04fe88dc1dda43cfa631bfdc2b3eb49d063b8015c8f4e0c97196f2beb102de57d1eb6e1976f8a05dc6f5c776eec4ba4f3493e1923bc632c86f576c60c087141735ddbbc11043dee1b81d78642d70de1ebaf506ec21104c7d59b0f143ae0f0c9e50dd4a5f92ae2142a7d064db674eef3ea4cef74f0bc63a72708aaa7b1ba8335aee42143d6078ec87ca58d697047bf799ad269430ff25783e141ae1ebaf5f2d2ec34f93959d960c551b617036dd8c901fe213e29c35d4db85fae1d7079df8b3418ec4f7ab2c8b18bd3)
(pk 8 11 0x1bb4fbc4a81eed48c572a97bbdd5c823dc1eb607c1ef1570f08205d11ba90ec3cf71bb4863dc2f759a85d8bb0d3d6d89f8963debda4187aa57bc6bc14b3346594a0d783d30972af712ee9a9046a7b41e51d06bfaa5ddd32100dedd39ee4f1ae95da201bd56c1e0187e9ab80f7bb5213f257b85a72acd3507bddc4b64719b660f19d3ab82587e996e08f76a6933d24b943eaea234a8c28eff720f2a2a6965e98333d06d1f73d41d31d1c51d8c5b9))
(br 111
(br 167
(pk 7 11 0x1c90b3bbea599bf638618f90bbe4aba6751aee18e9967c9d20b5a41f748e9e1758be80f866383dbf772e468bafa3b2e03fcb31fc53f9237e4bcae1dba421d737f0cbabc98879648e691d07096834b87b501e0c3b2e63ea79f532d2bec97b92a7406f721b1b6c32dfbb274ddd34d)
(br 131
(pk 7 11 0xec26bb3a7e4dd0d792671bca4c43e9da358dd2ac28cf1fb30fe872a8d77614414ff0c26d2967e5a895d34e63fc7ee99f9213c8d8f916eb1d235809cbe792521e5f2f9778e60f520c2d31948e632fdc1fe41875fc8aa870fe48b87d5fa035a69e98f358a68e539831cc1ea4c40f39988e506a73d0c6dcde31f587a5d3)
(pk 9 13 0x5d1d4d38c46bb9553ce366a19dc65dd510fa0596e4f41f9693d659e23f10f2b91774f4d52b133d07d8bddd3c74f2620e717a7a35de7500fe322cfd1bcda0eb2d3a8545d796f1019fbba7a68336eb98e8743d5f052bc2afe0ec143555e76ccba9e2e80dc766671aabd0c457455b33b9e9facd19c7e835bb7c3d2f2439297c715be9ac71a93e8ae5c42a348af29f7928275a415856e93c1bdd2e3d66496dee3d734f5c71eac6c70add3d4b763bd48a7b125c0c63aa8545bbddd7031cad3d0add7d7bb1dea76eb88b861e21c58c6c715a2e57ba616748b116c764856798b3a25c0d0cf374e8de8727a5fdc27917d762fadf80ff23bb5a78f55a3dff4b55e9e798b063dc88f13b9a2ead3d48a7b1d29a349f589a4652a7437c380d07c8839a0633b4bd4ea2a030e6c7c908a87c385df53783413a1d2c21bfe9cc73242e1193ea63e57d638a1cafa0ccf45bfbc3f247a9139419661dd8c8beb12ccb2ba3ea0b7e4580dc6ab9e975e588c384262433783f53acb076e87566cf50e0c3bacdf4758a9a5d3)))
(pk 9 17 0x4b12f1268965da526c5822a976659cb98dd5c43b27b11d9c6cd2a87909c9278e617469574c0f0e2520c399d0f86b383dc183879f83ba601cef24d363a435cbfe484f0f699e3a4d34419a64f1a4eb4f936e3d5c40c29b3af34e9d5c3ebbc774ccf4d3f2f9214a7b5819698d9afa3ba6c6eb912424dd628d8f84f15e0eaeeb8bbc9109a53d57711a4ef922109726ba629e1e18a9554725d74690ac759a50cec193efc31ba4f8d3f4cb1cdd70c775ea659b7e583d34d8b34cd3522d8f826b14492cfea6ae09209cf5a659b181ef3bc4d7971f55e48a4d3ef1f63e148b7bf4c6b7796dd7116fa64f3bdd87a6b1ba8ec34d98962699da0f78021e12766d2ed8875d0f67463e576d87d0ffbd88070a9d75994d103bb72fd8f7803cb275d356671d338d66c70de1ee2ee5c765b59b1523bedb1ab92188485e4cdeef1cfeea47da611f7604779ce9824fe8fbb97825637)))
(br 163
(pk 7 11 0x3b208081879b1493fcb9585eff8df660c0262039fa8fdc51830e89b2feeec00ee6bfdc1d759b19776bd2182cf73bdbc6ff21cfb9d8636e412918934a44add78524ea1932bffa69fd6c4d29772e6f82c1f)
(pk 9 15 0x1fef07eef7907fdc13bca7e283f79f7ab9eea54b81f19523c5117be8fd234bd5c79918ac1d1fc8c5626c5b35382dfbd9967167781eb328e5fddd831a30ea5c3dd9087262b616c2a4e0f10e28af45fb8a4a762d9d5edb11f7647cec43058ec3204e4a08862f03ea708421621084276b327b1f712e2f0ee8c3e873752d04840f9d0f70729c85040fb1f9918a747c4b0313fdc04b62f1689a0310c5e07eec289e82c5d2118fb81e0fbffbc7b8c48646a7084ee3e2407c9e659d814f5ec517a787317bbc1f3bf747392621eee7927717827056607ae83e74ffb47ba8ca79701f756695a30cb4ab1817884795a5e4939e646033c80f262f0ab87cb8b32cf25bc2722c4e1e8bee85d62021eec0eb98bc53cb8edc94b8a48e0fa3270aa48de0cb46dfe401fa9d04add213a6fa391a5c0f25d741490dd4bfab903b3153760a16774de74378db2e1e06276ec141fef4716963ddbc033ae43dcb2c6744ad9bdcc5174c3ee7694f73dee9bc65a3d1938269d5a51f98bc1f71)))))
(br 169
(br 151
(br 111
(pk 9 13 0x46cba61d85b98030569b2925e4816c23d922b7e34fbdad56456572c68299beed9544021580b2f39d01ba611e0ad37946803e5805bfca779c9d4bed33558ee37d91f93a4ba6f238fbba95911b48953b0d42fb3edc6ed98de5f23852c642f5f6923b124466f3bb4bcdd37b49891ca7ceecd2825d4de7713e8e5f4508e6118beef8b386a13b81e48b7b32ddbe8d186fdbc756637c048aca3b91cbedf8ee5fb3761e6fb0c08a7c69a7cc8d1669f7765dc86d28e28dda357d8975431e6ca742ebe8ec15a486fb69768fd58f8d29e18bb837e65d363a6dc18a78069fc9ba7786257923f5ce1aff420deee62eab4edc65692ee99462251994fb779269876ef561f98fed23ab75a65f22adcb74f87f6310630da4760bd504168c0e1b490d36add141cdbf6fd9e49b2d2019d2bd347a5)
(br 109
(pk 8 11 0x7779558b609555f1ca021327de7d156123a7d8606e5b59c9f786fdefd390dbdee89a4655572c10bf0547de7d861569412fa9e3e9df27458875462aa8fbc0922fb238d709874bce468ed59c38225567da79bb7d3496e7b6c9cc2f3a42f511db0cef76c2f832676acc86a11c93d0e1789559e699a87e645e730bc4be859d0a1ace76b64e6179dba42f7d863db0c33486cb75f4cd1161b4d2c1469658f1ab3658c3768fd5)
(br 117
(pk 8 14 0xa7da194a6046d627b02333d31d34ad47b5e6ee853b45c6d46b112010b7a7da76891dcdf42f514a897dd9a7c0786ebe16e8545f76636a343b85e3bfb37a1f686e24fb516799f66e41806f6b11dba6feb33b5de94d35134d453e738c68fb859cab28ecb3a21960e9f4e00c144132e9a8c310c885c3be958585efbb34f86582415a7746515bee1886a2450bd42fbb3062433e1617bec217f3d9a8fb8d3ba67beecc1b93a510498efba3661db2cfb8620ef99542fbb33ed9ee41a95484f9d1f6be10cc30bdf776cc21acd8f4e18c3379dbf60dd8be7234d98ed670fa71f6c7a231dcfb20b0d1cc29f21a84defb3b07c92dcec5b8dfc7b34f8e7dc0e4c822b5bb7d1a3)
(pk 9 16 0x1df7846c3069f018ca1e24e469f699ee7c876241da25dacc3c235f1c97f1cc32e9bf90a240be8ed067d51009dc1a5d407d0816f23f268c2cf9c598952e98030d4627832e9db891a45a5622cfed6e76375f19403467251a82e6cf8bc06fde7d025512c393758c09667b314997f7e8c76437793efbb33bdc9733e8ef00497666571763713755209746633b8ef04a3095103178f31dba219d890ec4dd022cfec7427f9dd02d9960c30d21b4c151e97aa217dd238433b57e8d1d23a7c21f6a784f9cb1d98382111d9550a3df6d22548a17beced991c7686e2278e876ccec1a28910474877489bc87f606a3d284146bed3e1aa208f0c354759d84fa8c3288dd84837f089d84b9509fb33b86fb21a5f0bee8ed0551289596b783f505153e621a31768f47cea7))))
(br 152
(br 131
(br 109
(pk 7 8 0x3fcef3eb2bc5a84c9f7b8d0eee4e1e3eb8c252ab6352f436ee102b7057688ef0decbb956be4eec0db772f93a7b124cca1b3c43da8be7b328ca66a8f97c4cb043dd8cd5f0040f3d53c0902cbd3c193ed21)
(pk 9 14 0x1e43a7030fe53daf859b1dd238a44e36bec4021894b19dc9e88be4509379868a18af8176433ba0b0c7629a31d0c2a978ed0c3f957fb4844bca4c575f2020d65ef7691be518e97f6a694afd5c3343c74e53bc3c7477878ec1d320b95ef570cd0f66d26b1a683e8c9783d14a794866a7674843bfc73453030f70d8e9f62be17a0f82041d218741bb8272915040f3a42be3b4d37fbb21009141b182c1ad13b52294fba8910597c18b603de1e52c4e3102b6638630589cbf9a17ca5af887c1005cbdab67607bd7c1d870584f81329cb17d0e65764e1b67d1ae46025bdec447353bd9274160ec3d9b4c57a6afd9783f957c123bfd020f4c2931baa0b008d3fd3f65e367f59b74193d10a57c5f6af7ab83b6a03d2f07b22aebd97a290497b1f94c762f7ed5f0ec3d2f229397a69a087904c7b60b09682ec06d5e5e4ab1d07b4bd18efd86ef4c090bf9be9555cc4353a5186afe84b563f29890859b14a9ae98b63da08ed99ad1167041e314a9faf5bd03dacbc63a64305b9))
(br 127
(pk 9 14 0x3b2599475dae8976e4521886deec9f12c774fb7abe427d153b485c612dc6edfaf1b722bb53fd50c6ed414fad077b2d1194bb3b53e0f9c699a53fd534f3877ced2abdf11c77a5149c19abafde3c721337433f53ede768da8bda6cdd0ecf7c194e90bbc1b4e3d362efaa04434af6b7c10acca63a786434aa7c0c110ced07b47613fefcd33be9d94098da4fc102742fdca9e3b4a93e05be27d0e0d48b33a48c74bb66a44a91d967ea1b7a7d179c48627504ee3bc5e10c36b2908108a0c4507c31b8c091d89381d3bbb9925a29121d77812461dbd4cb29dd0237884efb1034de17f74091c5159dd23a2974a132b4a086876cedc25485966fed4ff3d1831c9f773ca2cf1667dcd1f78f7c0f54b732c4ad09a68fe8bb2adf19a4f95fd1209f76540cbb4406ef71ef810badfa307c28670dba7d8f3b92098802caed11c3be3792d6f16b36eb2ced1540c5e16b5197bffc468d56d95a4129ea24773d5049c968211347cf1f)
(br 123
(br 84
(pk 8 13 0x41860f20b3aef9bcec5ea1ad8cd766f0fcf44f13f4c27d3d3aa1cbf954887b2698d307ddf1a84ed827427527ae83fbe669c64f07dd82fd49153d061b1e714842fd0861eb1043ced699de710cec9e43a24f97acced4dd087664fdf12ddb28ed76434f4710f7c3a4d41ed3b48e9fa6c60b1bef61475a2ae5ef7391476a220b3b51ef8455df86d1bcec3d3c1f1be761ee559f3a9ba932443e7298ec29c34b13d0f940672d5f3710f4c4163b374f6431d248429c11bccac766e9f69d1ac433b2177b36e68182fd07a78606531be5363b953ec46f9bf9c19b41f38cda4b82ec436f1375c263c2bb096259d5c305ae9897b1daa859b5710496ec9f19726433bcd210f5f)
(pk 8 12 0x39ce743284ca490f4b03d15a5046f5d5b9e5a2831470d59efcbc0dbe5de622f8ef38310607dd7209260f87bb18896933bf90ef381e654bc43e582be420dfe5ce5f319792f0fabf68ea988c68cbc62baa0b624aeb4da6b8773e99a676c60b1d9bd0f9c66bb3784553786be1074c0e1978f18370afb5148c50f9edd2c311c7cea65e8a239ce07cb703ee1d365214bf8e5d4c43a63d53b076b707ddec45375d3e303467c151d44be37ad96ebd3b1da0b63a7077ce73be09ce0f8cd03436231ba887057c3103e341053830f9f4cd3412579c638792a86770486c7d35f2104d69f7dd49783d8ebf57ed7f))
(pk 6 11 0x14b2be9058e7d1ceed5643256dcec0b29d0eeed96d92fa8d8b4ce3367c8b62f1b2744f4719e3fd51a6013af2ca3b69f181ddf3b65a327f3e927))))
(br 158
(br 168
(pk 8 12 0x2781f13c27c16e707dc99e55dc9572b7f2dc62f162ab5f7544f9a754ef7bd5c678a7351485fe5e2495706a91384f75c2789393ed1fcea44e0f9b295ac4e065bb29050693e4639c189c4f8d01a56b7a30217fe713c8e5e37adc1a28f64fe88a2b3965807e95ce03e6203f464eeb9b5386506831461bce09f656fc912a368a436d84dacf72528cacd07d4e334979b7faeb2c0db1d47c97a9c4a6d25ec63c840844b2d9a15026dc479a66b2ccd32d2b10ded)
(br 172
(pk 6 8 0x3aa07dfc0f63bd7b48bd46ed0ad6e1383f936d852730b23006881fa3715b6ed3b74272dd8938840fd18427b293925b9b4bcb7b3278f9669780fdb96ddd7267)
(br 176
(pk 8 13 0x651941f513a6f09ca733801f39d723397c738addbe22ef3b97f18c32aeadc1f513a00d46a7e71589d6d99ff53e042bcbc29c82c6e8a0fb29bc339662b1ba563c66afd5c32cbd57669fe8f03eccce1978d4e82e94e5ac0da1e28d669f5383b66e79c1fed09e0f9df2f334672cc6737a28dc55d67ce33a2a08eaccf2c0e951feaa9c19f9edbfd1d52fb9ecc3aa6703e01f0fff4bd77b4845b652bf579d4491eba2faeb92eac1447afd5c1227393744da166ba2675213b792275fcd513aaba28d7d67da67ab)
(br 160
(pk 8 12 0x195bd19b2aed120d09c07a0b739ad931d2b3a88f7223dc9bfd3a23f9c14a2e699b2f82c4c8c9d7b6e83358870a75ed31180543ce58b9eccf788c08a40945c4652810e1053058914652240694599ece4e92c29d67ce2982c45ea89c469b4b6cf2d9a66a4a7b0201f3600b4da754c2dc47b1ba2fec799c337dc72273627c3476b37c4992e63c38408d7323139b64b8f12a9f28ca42ef119b5143c5dcef1258df1187f12c921f2325e0f41b6cdb8f129b4b34bc51b9f714866caa59fe477431c73d58e63a4fba0f6cea7d70e524f77fc70e5c6543bedb952db723889f5c7815f)
(pk 8 14 0x48dfcb6ca76301f1b599d2e12d59967571ffaa1d07c3ab758c07d44efea7c5185767ce599cf240f853f3a3fd50294fe7725d5ba738724f53f2597f439d05a59665b07d94b6c8f715f4da245203544768c9cea8ef12966f539571749c77bf84aff24ba6f3914e52279edb022e83e1d7416674ae857145ceea89ccf1e246277f17ecc13bca0affd53118befe73c905a37cef233d19c83e0ce1a4f598273393f42b85389ccf1ffa9f035663b6f46c1f027f22de686a893ee8b34f8b3c464b8f27b344ebe292dadb1383cbf46539489c33695d707c796d89d6c342929dd7828a56d80fa9c369796c9e899d887b338f74a0ddfc3933d98b854ade315a3097e4377f5fe48ef7f12d66a713f542fe6a792f14d99664e5c376881b7)))))
(br 131
(pk 9 15 0xe70113e032a13d4646311d5f2104220c3a8f107cbde00e1bb4bcf5355d866f0603a6a57c6a16e6abba744efbeea184431ab7f2f241b70c840377f92219785bf2f27485fe55d36ce682975f41e5ba190c8616487a5fcbc90f58677ca219df2d7af04358625ffa8e760f4c9dfc1de711a422694b16b10d1cd41af84d29472f8238341d31753619f74da41fc97f1a567c91a6b3e4beb9fa731003a6339100c830f4c0387c96a62047f65e368fca4f4a77810c85460b12e8848e76461dd1196cd4753ce5c24bc87a79a2ccec3cd33ad44f63a18620f4f075de0c07bb29c3cd211c4a504e49d8843fcd7c21f27bc1c5ca737ba2e753751211d888624d43cd375aff25ce29414be88363db343146a6bba7a8c990843772fd98a32f59c1006dcba8e71bc84f0f1b6977762cc6ddae8c7357785208b88ee70f9206da5daf8ce0dd1ba1b47624f1f)
(pk 8 14 0x779cc4a2f3166bebab9e1814e1b1d7dce317e9b0c68d9bb24c1d79c5e79afdd21120857e946f510adf52f0e6fa3adf877c91151d213dd8edfab7e4baaa31f0d618ee952101e82b9c8a54dfa48e739c91a15df467264f4efa3d5f7974b101b7254f501d9c36a0c7d926fe1dd35210d8c5f466b7f0d1f4e949c4f6934a8fe8529ed2a35613d44848ec443175c505d8cd868e43389a676b871d4422a18a2fed830c9f9a43ce29430e3de435d66ea68dd400fb841c36a4306dc34f4701acc37c163b53ccc5c466bcd75866fef760da0e6882361b0f0b0c1ed29e6807c1edf38671215f1323)))))
(br 109
(br 179
(br 155
(br 111
(pk 8 12 0x35e5a6ffd9b24d2ba2559c6c4b4883ed596a78afcc36445e665f4d3855a571e8a946a9d90a05564657294b5565592a05f610afb5657446cbe8ad57e75e7442d7876f176afe514d3c57e61da14ae88e51df9bfd3c04e346a94797d63b245dc2a8eaaf649575e55988f1765da5d92ad3c57e6be15974e331e48d57f7c35af43f3055ba9d5ab32c911996abfd52fd9be0232d0b6e47fcf1065aae9457ea559696eeb51aa1f98ab319d478a958a16dc8ec8f1df156563aebbbff65df33667)
(br 87
(pk 8 13 0x28bb7dc4691a50e3221ed38d73b011a9a7ad7018b1aa946e69c755ce7bcea02d4bb2d40ffbed1d53bfb1b97aff34e75c75fec75cae8865d28a5627df561856d7cc4d7905888fa07bffee1832dd77f837ec45a710ccb55fd88d295e863d905f24f576a0bd59d47249d7aa1ff629434ada99c0d3b06fd5396579dc29880fff10a462c3102d0537cc445bf7d8643097e8ed4bffc4322f38be9c51768161151309e6157df71eff615e15f73ec6e15ffd116f2f18879169c3542596318632dfe0de35e60ddefec02621bf415fe0fcf46bbc40b86fb234a1e7f6875a2b244bc5e4fc0c2154be0a3b092dabf66343080b3b414d9159d855ec7d84f65b655f755a355cc2b593)
(br 99
(pk 7 9 0x1daba46c997cdf3533bede2be77188c557f977c2fb146f68d412f6ab3cc6762569ad50919cff932f91a19cbfcff63e8664dfe5fc70e6bc4bcd89a864d3c695a482b3b95e766f9143034ed9726fa24ddb44935d23efe1)
(pk 9 13 0x1e7d56b0ace4046fce6ad4a55ea98f68c472659566273e7d5ba242b79bb9d5196eced2dd8f6744371da6b3bb2ebd0fccba96602ded0a6cb10f7324538659996ec8c986cb55534e1d3888c9e93ab4fda5108a88176872428af65f6aafaeba348d4a8857d350aad637647d056fbb2187dfb41b8c274e297aaabda1e755ac9922212aa6fb6619daea88d292ad3bae9a3df9161bc70ba7f731df6220115babda08ecbcce315bd9da9500bf301eac70be855ed3b7cc04b746a2dce4697c274097f3e8e954955d7ffae393d4a03cce3bf69a0abd3c3196957d52f846a1a7f77fe395eff03cceba5ffb491efdd3a364caa3b437471c28d78483e4fed2476addf6bbeea5f0b90e893cf55ed44c957c9beb9c766a49914f02276b32dbe91a5b07b593c711a55cf49b163aa12cb431d549a6b54a9264697645f1af8b9caf0eef3265a5f6a04a1c991c707df08d4af2faae1adf989a453ceaa34aa5b16755059d84d02d053a55968edd2f846a1525cc986c1e4d3fd6ccff6533f))))
(br 151
(pk 9 15 0x6c8adf6156568eb324c8e47dcba85189bad79bc0b20e26bcaf3bbf5bcac185c86a84b93b94c16e7a555e058fb0e9e2b9369c053585a1a964c87b212441381ca572ca524f119bd72e888987e61b2657d220fa455f5d274f45f99b2657991863b8497da776471d9d38a61589af238ee2cdf4d969e4c2749a78476cfb812f6d395a2dd85d1623edfa27c3220976827f51c0e892247a51da88115dacc48eb2ae9169f9c3eced782231cb7e4af2b2633c31e57cf7d9d995ec4461f5a76fc76af658dc0b395ceb4e27a3b2229567401daa3a135f4a076ac15d289af025f5db2cba47aec14657619676ba243eb152c9a7c3f30c7dc4e0af1930566adc1ce694f70e40fee86fa159cd2a882b66a3694fb05930cb30add9a32c7d468e984879b05baed157da4518c3768fd5)
(pk 8 14 0x4ff732c1947fb2b55389faa6701ad444b6312756aece721faa1a854755a86acd9416b5e4b9f1c2186acfab4bda1dc76e845e375eee9ebe5a77baabcb71c5a9e1975e874ad4860e5a7bb89ebeefcc33911753c2fe699be2ec1b27bbd119c3b09ea7a16e8ce4588de3a2bce9bda83a57440edd438aba52ce75f56a1574b5fe667ea938d4e9cba234a0921eaad46aa23fc3168157f39d78fee3764fc91e23bd119c9d884923cf6dec857e3d16789efbe73fcff97bcb115b23af7490a6fb27a4cde3a9bd513af55ce65065fbe71342465d9eac68edd539caffba2f60120e157ba31b9e24f085af8d27ad19e87b34ce27d10d5013a33910ce09a37efa5119eaca36a353ddc6722c42d6f0ed111bfe6727f549da7)))
(br 174
(br 155
(br 92
(pk 8 14 0xea8499745baa725d51759d65c7467070f0555f4b9dc845f1f8252e5f14e19dfcd3c0909d41f92674bdd43b972a8e526f24ee8d7c579cb8cce1ff9f577c00583891dea97c7df243ef927746be0e6bd7448ce35ce40e77aa1fda512f892a27712e12078c8eafa49dfcdd814e5d24ee4ba0bb19c7ba2075cbccdb0752467b3ead7958641eedb1c5b63f681c375eafd21424be76aeb7c0b1b5f01636f50ffaaedb7fcde4c15c13dd415f29c30ce125f1d527ba09ca7fa420f7e4e6c1516c741e526dcb8a452aa2cd8f0a5b41275f1f4a4b61593cb72e38ce89fab75d8fae130a293ecb892271dea9d5139d52ae7a1394c525b09e89b760a7049a5a1d41eaf693a8a594eac3f510d6cedda0e412d0390a4e20f889a07411d36faad7afd9)
(br 116
(pk 8 11 0x25e724f7464a97c9c42f197ceea4f715e374acbc2d99dc9a9eabcaf0d1ba543c1ca300fe33a822950765957ebb68501aeaf8cea2cd2b0a85525f4af8b2c389c0e1b4f6cb3370cfdb3b5295e3df0a5db92933b80f2e9e1da555e9d56c26f247e26d181277e4f4e03cea0390e07850d0fed168d812854d0f0b41e4f4d16a2c9eb67e25fdc9319d2e1e127db1aa4ba2acb0eb64f07012b60e4aabd6865475154b6cc0e0935d6c3c61e4cbe774f7b1e21b40eca1b43a78873ba785343f1becba91dc7bcb910beaf850fa5b4f01f8e5dd8058d96c5a777f3e90b0e27a1497eaf1dd27d9)
(br 84
(pk 8 13 0xed01e42a20baa78d04867512f079fe39dc8422c93f62b0a1868d7b93b6947eb96d942829a6bb453b2eedf01ced15ea7648694f76c89794c6a0d78e3579b20ffd6aae9098e413568c2b99321ca50f03ce84d5aa51dd9729c95e0ddbee6093aa54ed0c9796c3876ceb2f38dde7a27bb42beb24fc670fd343fec1faa0aa7e53076c54fca7be25e1f926090b90210fca705c90fed00f4d4129214287e82f177b2be25439af97d1255fa20b9afea8f69528cee249ddb3061c1d51a4a0afbb2b)
(pk 9 14 0x7b0ebed27d5873b6c735dc7e46c93c9caa279b30f2e2d94bdbb88d2b1f8927f1f8b8f6eebe00f4d0df10d8aff51b27ecbb86cbb9381cd7f27684e1ae2ea555d95f8601b7b2369ef32706ca62b1c7b32f26ee13a4fc98a827492b1f84e3f173cddd7c1faa89c9313cf5278dec93bbbaa27893ed833f885c3c1ceaf681d3b86d7cc253e7b34a3d85cefe61b961c607eabc9d0aa87eabcc9856f124c35f61ee8c4e2ebe1d53be204fb37403b1d546dda776c29da5b03c2f99ed4407d9931ec0e936389a237153a072b01cbe63ec89a03e7a03fd99fc6944d3d8fa827b6bf907e3b0595546234fb265551a483b0598e0de8c9c11ed0a054e8b4d9ed88497d19307735e3fa17828c182d46e5d515a96bc78c39465572be2d2d8820f4bc85c9c6a51581ab4e59639092e4857c2d52ad9c68721c1c3f664cbd036ccb69783c2d81e4c4764cffad5))))
(pk 8 14 0x13a8eb92f865123fea8be6503d3a990e7a7ff1d82755da769099d7a055fe2be89d8e9c850c1abf047fc686527ffcbc1541ea8ed210ff451aa45070abd8ab268385f760d2b97392773c9ddd824e7ec3b55ffbb45697ff2bd2ee65e5ba304ed00e152d8e5daab83449792f820a908153ccff8d41edea9f8dc4e51558371b27f28420e13f3dc8370377ba237bcd44af03594cfd53b60699d4451ac9068de5cac1da193c48cfd5ed53b4e0385f76a304072de4842b322a5b9d8b337d7b2876de33cead516cde4d04c3a5026bcdf07aa29087ed877eaf6abb21d5f07aa3b41e4b789316aac0e876a94a08ac2b446e270d836ee725a15013d464cd89528d079081e72ab03eea5a2a8fa55363ed993f24551bc1e4f06dbd9))
(br 184
(br 151
(pk 9 14 0x93f27991d7c7689012fb66ed023a8635c99670c59b786fdf424e5bf3f419369c434159c9ad8d9b3365082ba32dc88c6c9f8ac74f5c2bb3f77ba20f769d0d5e745d4b425a76fa2431da25945a34ea5123b74882b125a354efbd4a8fce0d3bb4fd667b9d1bd9af0ac3a411d02d0ed3c9d10fa3f015491f9dbb4267bec871a75a729e863550ce59d05ba39e7686a593294a502caf32a08ff353c334db2d0a8b4e8627cc19afa3f82dd0cdf109a586763bcfa0589d0e8a3f542d2243b8ce4b7ccdf154babaafa4342f8277da75405a19df99cefb149f48885294da77e774738cb2780bfb51ed2950cefcebc487d7b90fb689da45e621f990bd0c4342f02f7defdaca005f5ef457a59885eca04f55f40b1f64f405acef5efdb5e7d9f4a4128677e62961a179fcfbdb74e85bef2aa947687e6bf53)
(br 155
(br 112
(pk 7 10 0x39ce7ef410e80424760b4facaa4d0b84ae817863fa50ef06cbe8c87afffec72448d39c9135e22c5c69c4bbf30ecebec9c8af04e6810aa8752829f7a01e2525045d869ff628edb1f8aa1f957fd247fd1a69b23aff429c8e8a625e2ca1ab46026dc1ed21)
(br 105
(pk 7 10 0xba9b6ba9e1c6fb7508d2e199208f8eea4fbe2ee68229e0e7242719343c51503eb865aa52948207ea9eea52b13e610e4e4427525b016b492921cb49d0c426c2da575790eef347fbbd9f709ddf0ed673be02d91de24e4aeed1)
(pk 9 14 0x93db755ad61f5240845ad6bd914ce4fc38ce60b7d2d5243aea026caea02b42dba9c6054851d95ba1bfeb27092b66c8e56c9afa16fb42da127a9764e4fc03ce79d249b4613d757d07b654aa4820f2db37cdf83a0c2f3edc6298e49db641ca6ea44d914c5ebb5fcee0908e4d9432183f548257e6ca09ea0de83cbd3bea94a2b754efcc6cacfdc6c97948a457ca136db29d9bb446582a9119d8e7a3359ca94fe5e2d39154b4e6db35d1a4bbcd3ad2aa8dad4a2b4d0dffb80b52b921fd39c921a94cbead64b5865eaa97641c69c9e3f9bf42f65084cb196cd3b51ac928f25b26dc1edaf120922702768744cd02a27b47dc1d70207cd10c091bd0eaa6fb869c4f4850bc69f343fb466de8dfbd224301fdfcc42f3543c6c854ebbb0b1b202ff07b59420b017d0ac049e8becb37d83fdc20b41d4eb89ee6de84d0a83f81d9765d7005bdd941fbc40b15a955426f55a70fedaf1b2eb8edea8ad34a479958ca422b52a8445cdc68502289f5c7ac561f688145428408adf7649ee9d)))
(pk 8 13 0x33d44a1437d888729fe62479f1a0873d167b7ea30739019725eb307d75ecc21c9e5f0688bb44ec8fce0dbb5125e128e0243b20fd7c1b72fd653804e58e449febf04747629c4f38732f006897e08869283ce03a5e2fc112443558207e701242df86a3d53fd90ec4a8b9c1249abc9a24e546bf2f29c2f997fdb23b045f37f39044527cbc22cbced941153d66eb84f4d3fcbd064c4f22b78b34175cef54fda7ed)))
(br 194
(br 155
(br 170
(pk 8 16 0x1e113a8c9bee5b2dcd9fed91b1d9fa220552f77ee7fad8d9b72e2149a324b4e49924d04e4f5ae3c0276324b65c5a770b9da02d915890828d90c7af5eee4ecae0e9bf3d81158fa297f93de81842a97fb92f7b93bb027a30b9f0937dcebbe857de213b826befb9bf3ae77b4277681868fddda152f5d71357a6fe5ed3d78030af08853bf09472ff719b810db17d86cb1df761342a1decf84b7ee0098bd8dfbd2da986fa1eeff5e83854ed06a1af5d72d809b5aa931ae41bbfd5f04721afec85706ff83cbda7933fdb269c6fdfe1f7dd0c43b25b9a710bae9a0fe7ea3559b2273d1bedfb65365e1a7ff1b5b1b2414789d14cd9850dfe42a4d602ab0c764572e35ef8627fd65aabd9364ac1baf14c0c286fcb6146fccbb93dd)
(pk 9 17 0x3a5f0a6e89cd727f827c9aef85eeff1ef9a0618ff24fdc1fec883b423e9fe015fef12f69dee3ddf64c885f0242edbe1c9f825563f04225ce6fd8dc3f16c43eabef8582b937dc1acdc450d0bc26d0f26b64847550580bedd105fc823bf0c2f650429cb5c0fd5ab285be2d1c957d5cf5470bdf6d519a42df035e747bbb42f03dc96c9084ea87beff85efb10dd075d3b5b641c3ffee188688cfb10b65fc720cdc43c756ffcf4785f4740beac2f650845b10bdaadf07f737e39f08f1cf46583dfff621534e5747487aa2baf1221a94fa449a2177082d3ffbdc32db2faec00e834b0fffec079ee3684f41fff0c87f6464c027bbfe3c6b7f28d1a55491fd78a30bbb1cb5c7c2f3c20d21b37ffec1fd78f10b84aae1fdd287e3bbc59a3f4d09e9e23fff1d19a1eff1faaa480d557f8e824127e3ab37887c1215fed))
(br 163
(pk 8 13 0x16677ce195795e77abf61e60bb3ffaa59a3c77ede49d5393ab6f5c9708a25ce68e7cd1dd788207653a7384b78b4264cfca303859a29ff552f75fb69db22bdecaf3b1be358176e772766fa1064dcf780385476372697528366fa4ba0f7ec884763ecc2c0affbb4414bfd9b2ee5f5e5599a32442bbaf0ea8dcf1f2b92f7fbdc57848735f2f83f65b9369e887b985bb5e8e71b4e482dda8d7882fa7690814dd9faf482cec762167f680cafd53a3b4ef9c77bb1c7679fd56f0facd1240b65d80243465ce71f802efbd4a1fc668c91ef70ad1a49fe090b993fed215fa1)
(pk 9 16 0x9757accb321cf13c7fdecbc88f7973b87fa7bdddc46a7cbcbc7f835dc0dbab7447b883de136bb938865e18be89a13a1bedb9ba3b22359af174ebe33448e9c4c5e77538eba78545ed672653b9e504e9179cbfee82e12555f3f0cb12a26f3dc2bced0d8b9d3caf83fe049dc6d2bdc909fb4e223fc4a0826fbbffbc7f197bbfc857c08482cb6beec28f2c9a070a82999827427d79d8ff27d7ae9093a9eeec531957487aa24ef0259483fe4207aaaf9f94a0850bd94a5af12a7a117c7d09a6ddf45894792219d89e705312420772683458b9234e87ce03d7c84ff67b424c05cfcfb269e31f7cf1f4bd1bf4f6276c1af727b801d65bf59a789e1a5b7bc980b253c7ae1bf4f30b3aebdaf7b0f7ed34e36769d3b4ec69dda375eee34ef71b13c6cf7766f8ddbb193a3b20f75f62ec34ef72fbbe719577aa0769d728beef54c73cf7049db5e768d084f770955874d9770955812ee05a7769dbf4f937ba26789309a3b20dfa78436fd669f457b26f6c4a276fbe723e1)))
(br 155
(br 171
(pk 7 10 0x1463f21f9a85f60f3f5b1d146b6c3c77878fd6d2437ef77d10cead7fb9845190e6becb6e1ff87a5e3bfc4f351437d8952ada690cef52adce7235d5a586cae53a77795e86fba55b4357d29ca6d9306812cbba8dfd94321f9b11c90bd5facaf5ba19c817dc28263d6eaf4321f9d648ebefaafbe1)
(br 166
(pk 9 13 0x3d24a5c942b7478736feec44b8d3885c8671fa5e943f1583e8ef56aca7344fd8f1df1d3e3aaddba6d0eae23ab0fb5677458be3e89df2985293fb84753af5613be02592fa9e8b09ca6956f64a52ac254bf607a7f2c30cbcd3ba183ba793a1827e4957d531a5d93aa6256668fbd39a7721e107b9c2b8ce434b9d54bb91d5668165756085c8ac4fd9fed9056d975d3421521b2acac62f12dd927a20c8c61be87552e12eba696c39eaf87bcab3541af0b5662ea8465598f893efd78eac397de2e30d83cf3592e9d17ca3fb8cee29064be42b938fa62310ae4fe10fca43d3c4da3c49d448570ea1e23df298c44be69dd371d28c4d518ee68913419ab2f8e9383b88d27c4ac7b89e43263fbbc77aa0570a970932e9bfd717cee18bea792e853bf184619436694936ac757cee13f958f893ecbb)
(pk 9 13 0xef13a1e681e5b0c5d5b849d0fc47fbe0e494f8939de1fbe393f77d9a4e69e446125cb7eaca4d8911f7886abef0f1dfbe2b4d3bd4ab6355564e37c9d4fffd8d68b521391ee34da06d98b352285fd567d7193e68100d539a9e0785187a48e8124bd7cd1fa844a973f64206852ff76337ddff0c084fe5fb0532f757e8658701c46784f0a92acc596ef3352ff718a14749dd83bc929fb1b2ebbc20f292ad2bb9c8b63fa023ab016b73e230fa9e7ffd8987be443ee8d6dff8e87db6f6462a7d779584286cd1fcae4bd096fbec8d9ef34e2175d348b03ffdb4e8b7245ec9f845e7ae49b472f3dc67a36e4fd0d6c009b6cb7eccb604fdbfd16d9012152297f9dcab2bd9ab850c230d53eaaf5fe9fe55b59f687e5854b8ef8ef9c9085b6d43c97d0ee85b6d42e6044b9dffcac368646bb87788c6b312daff18521c1b77af2b03b5eedadcdbf4af2ae5c75dd0ec93d1)))
(pk 9 13 0x234861506acd44f717d89565f4165bc904aad66099d4b3cfead087bd093e8c2f0139b42864f14a29a4a02b8135ea3f2c9e93abecb3ff08fab09eab28780fcf48d738254bd527b2f211be1bcfea8842362f212353fb4a2fb056cd0ac9efa393fa251436fccb1a3ff35b1d9bcfb72a37aae4e79dbf333884d88d4f1fe72574446cda753867510b32bef1c9024e3bf9c55f79f793db4209d1c469f49c21a49f51a4fe6ec978b375c01b3528d7d0fb664f44438d03d24a79c7972f1daa3ad341de5e7d1ba207f984f97a393f2766db1c68e214be4f428610a12faa509f65da44af19e767ed38fad70c14e3414e35949fcd3ca11fced1c12279fa8ca4748f38fb0b3edadc69ceb945f9f42364ea8464dbe8fd0c7257b2e34f7430a13ff732d0f65d85aa53e98d0bec341f7c64e871a3a3f065c2f7db933515f60a8e3360a7641618c59e10ee3c463a228969c45b85dd0832ca8621a1c6634cd334663485708a32ec26dac91356630d95f44357bef68875596c2869e347d2991a8a24fd3fcfabe1))))))
(br 174
(br 89
(br 153
(pk 8 12 0xbe9a09bd5108543a6f2fc1d905f3a0714a3bda073f417ee3b4e974754e81c3e5c3b05e9d4c510bf9e8afe4a1e34776748ef15363edd13ad30e0ce75a7d796dc5f2b20a15744de74f5caf01fbe9d9d327208f77501e7407a315896d9364e57c0e2b832e17c395f3a2fbdc107de7b2f415f1d3dd1c16075aae5752dc778eb2fb4379dc115edeb7b3d508504456c96e5cd906be7e370774c370ea5dc80ce4d319c7277c8ffb4043513a617a7cb6e4e798e569a69f01af3651325ec9f289dd648de5c6986a8de6a24e56a7)
(br 152
(pk 8 12 0xea8854e54ca4a767b90fdd34f9a753105aea87a667b70bae999c272eba753df05fef24ccaa41ff794d4da7572db1a6ef271ff55570bfde22abab8d4a0b1fd4cce09f4c393f290ca6aa0a5afd4c25e98cf6d9087895ab8be95a9876488cee755f211df6d98eab9f81ff716d9572081b2cef6591afe98be03e09f995a61f90c5e0764ff9ea9dc854fda0ed44cb046387d5cfc5b411d20afaea215958e2daeb1807a6035b823281fc7755217c3d8e071dabf04fea60641ebb0aa5e401f0aa44a3472f7a09740d4141e6fd3520d7edb1d5d2825b156badd13d1d8be766d81a671db76863b659da694ceb756c74067bdd2fe9a99fa21dd9775504ab060db2cd4d6db4bbd327d9)
(br 155
(br 157
(pk 9 13 0x76860fe474f24d1e5879d026be09def23b4a7e13e77e234e14c71db63bb85930350cb676ba87e5db645486bb9ef2934bfa506a4123b062a85c860e945b03d55aa7e7964d13e77046307b1c37527e9d9d975f085cf4f33a9cacf43b5bc292a961fc6a455da6baa6db19ead9decf43c0e7f752bd0cecaf433bcdc3bbcc3639d8686a99cbe57e38be3b81d7d2b8f48971daf9b60ce3a8b6ec054b69a5593d1db85eb5fee431db3b0afb8c74302c93bb24866dc14292ffe9857b84038677ea3b8721c14cb3be52917cb8435551d4f55794ad993f4ec36c2309e96fdc3bf53ab3a6156bf4ae32963a9dd8ebeef38d8eac74d0c2c713261d2b8cdb08c4d67a52065c2f2ecc69d405a6b3d29af1de536ddd434baaad5e15f4a3f5f3cbeffae17fb72a3b6d3a616ddaad37cfb93aabd0c03a55f31c9d58fbc02bbaa3b4307e406a553ca42a34b476f2454397e71caba571f962931ccb5cedd27)
(pk 9 14 0x9512c36ea5f6e1cb6d92f2d81a2abe27718e506db6e3baef83f4ba68e876cb4ab923bf3b716d2f17c9f7c63a94fd2314bde0e0cb75024bf3ad78be3f77deb7dbee2ea9617e47ee4ba94975f41652273a21d6ddd57411fd5d49e9d848cbe8eabbb24a536e195e76bafaf29cda76d0e0aba0ed0d75ef5593975525d9736f7c03fe47b83871d384918eb2aff6e9882c76bc91a7cead58721fa96bde5aa12d7dd5097f2afc169f10fd5196d3f225afbb28ca452e49e2be5b7a696258a5e596e4b4c1eeb6e75473fa71dd485216ac1e29fe55f062f8fc0dd5735e5d44b0ca97e206beef7c6e1aa993e406ef7f20e0dc7271a5f96765c3cbed3a1bbbcfc5d7323291a637097c65181fca14efde1aa7fc91e27709e4a14770d255385e2961dac83b953252b0a69889d81246552f8cab43bc92c27fcce11dae9652e4ac292a67a452f8d1553750e46e4b9cbb546773b058f2d2a061ded45428d3f056d9054a4bc640667b6f1648550913ef1a35282f3d15546d5e512f5606e443b71324bb2b3ace113ace16a93a9d9e619b5e62675f10edef13e379d670c13154e128cbf952dca314a8f3d9d7c6db4b5f0f))
(pk 8 12 0x341da8b57aa210a85576f206870f1d6f51823dd35041f573f1570529f0d03dbc3cb53a70da41af9de5375b6c17d4a728ec14873b8e95f4b1bc90879d5e5178ede4e854f27645f5f05eae90993ea76bb0c5219c56c73d40dbdf4f5c035beaabaf43159771f48f277134fde55bc91dc1291aa7686778654e7a37a1fa83b6f4c9c7657b796e1aa0d56789d79af0b6af03cb687f2ded2ecfc1d95f576f523b3f013709db7cbaf80927e5e09580ef8c673d3ecba91dade5f1dfd5af4b92eecfeea37))))
(br 99
(br 153
(pk 8 14 0x2589befda390ad759717c349564d4b8b4161e74d8cf4b77692e569a152dc572f0924d1d9717c4b693b161e5b93fbd4c4f92ce44e12a9672bf530972a22abe720695cb82587c304b861e731607c4e1d9c8ecae5decdb887fa5cb87712e5ddf921cf697e496e451f643da4bc2e1d25b9208420d450edb89bdda5879c95d44b78a0bbb7975f21c82be3b2f13d27da474a9a5e54c9e8ed7b3dc85f3b54c2a32c5f39e4cbedc7226a0af8ef6877e4807c0c96676972415ca4bf964d415f0f82c57b3c120338d5f784b760d5f972b1b82add87b5a1b2e56a7)
(br 155
(br 163
(pk 8 12 0x20877aff24b81cbc969a33d97c138af842ed882e31d6a875a53ffa2094c7472cbd0475aa4fd7c160710d97ba897578cea4760b0fc97e54b8e9081af8e33549ffd208eec72176ebe0b72087ba8ab69f15f79ceaed2c3c57f915eee7224dcb5452ee0b03496297249282037c52d3e195052ddaf8be339c99d413fc66552789957dc94b14996e483dd6dc04c16e44b0647ed20d8e0daf00b00d5b81788ddb4b25ec73f76be12d0eec1ae48968f354e206adf1d425af90f6eaf9d7c4258964bc3bb53c775df025ed2241d792c4b6903d25daf95e0ed7d58cb075240d4b5f3dbb972b)
(br 181
(pk 8 15 0x3512481faf1c9ba8937c1e2b970921c83727cb0f13af8b78b25cd5032b025f972ebef207c4b3cb9782c066910bf50bd5e9f1c92c4b695783a17d5c5878564e74cf5751d15bd81aa4b5fed9dcea615bcbced1585407c9d5754b2ac18fb63afbb0f16e1525cfb064b0f3616035db01ee5da433a85f30b7dd84bf25fbadd1db9784fceabadb84e97ef8adda6d80e722151158df15af87e45a7c56e419be0f831d44c2e456157baf4d)
(pk 9 16 0xabf2c65896e51297ba8fcbac8c4b4312eec5873e58dfab27c19cbc922c923b6878abc4567648d172f4d13abb157055d86e296be4168b04bbaa1dd4bedc120ce397930eac558361a5af825af86849564b04f8f2dd77c25497164add439b58b264b256f5ee12cc33b4b5f36c06b3dba9dc864a9754b552ea4b8b82b28e4b9033920d03df08a92f219df8b8af88a925cb058875677160976c439571baa5dd12c39225c606cbef92e9775459751952d7eae2ce09d3d10c29cea2fedb4b4baf82fa586dd4ce1ea4393085fdf15b882b30ae805a190d2a0dbcf5da581f2750cb0d2d5fc9116f29703e82dc908796eab28959384b10d2a97161e254aa2717e2dd9580f8bf0f7dc4e95efd12ce5ab8b10be2c13f3a9da1c5866d951da1cbdd443760ca475862182954e8b6d7e4162cab9e92f458650edb21a5575c7957d2c3c86762ea967346dc558f19d52c55f24ec0cf34b3a0192fc7957c17d2ee2e3491c966f9eb944a1dd77d49b)))
(pk 7 12 0xea5c8c27c3b87bbf23b9dcea7763994fe2f0ec1612cc7133a81ec77682bfda42d22db212dbff29cce1eca4a77204b776508b798bd2e4cef295f918782f8be7e1fde538413f930cbd5bc4ac15f32c5fdb57)))
(br 94
(br 155
(br 92
(pk 8 12 0x35e2c9724d7dd5fd1d50f00f8fce949b0eacb8fc3f695f30926523f0f1b87e8b1d2f9849ffa01f1fc9aecea0ec9ae87fbfd89748d61631d7c48bb2e8bea9165f0bf2e03c58fda77afe9083b440976c74f2c69ce85f878dc865d7c42b4a88fc1c2eecd11fcbc59db36689b2528220c9bd94c0b7b326f6921057fdbf2092e9debfed9da42be28c18b919e24117e69cd3ba765dde9183744789dd317d5af)
(pk 9 13 0x3c0eb3c7563fb89a0e8d26f4e412dbd8de4c6986e0e82209d0061ff636373f82c0683e449c691a8323416be07b640706851b20f49ee03ec9340726a09d3f3643b6e26a09868c5818688846e01f4e0396def640874cd237074101c1e0846f266943a5e673f82c49c6a0b1271a82c857c07f9ec99caefd303ff1f2c0e7419a62980cef262ff482c20b4cec1624f643677ab2e91944b2a485e21783d33aa06219307617875ef465e2cd30348c6c86cecbf541ba5c0646a0819d53058b77bb64d91b25fee61a216accee98baf25c0ec99f7765faa24d77aa060864c728eb1b3dba963aa4b033ba62c025ddf2c3d04ecb833ae9096e96a60b9d53e34eba3a064b17e1d69faa7d8774cdf0782c0327a0781ac9c97d85825dd0dc878e750c677361bb7c1f5ea421031ee0727fa7688237a25d7686e4241075e0780179eada0bd81e1ba0a9149aa82760b3f14460dd2609ee413a1b9f81fb4fefd80f3f15a0d78318ab1c0fc753f8525af89))
(pk 8 14 0x15722f7b81e3b26299081aac8bcb73cfc699084bfb8e9089ad3abaf8b30f34eaf176d82299c744fb3d82bcbf554e10b570fc1fc9d2823d81d046983418ba269a8946bce91da7162b0af8b2fdb610c8fd41fd109f232193fd0217262edb1a7aa213aa83e646972ae215275407e491697a233d780324e80e1e0e2edb0dc69068d13da7ab23fd4f896d310a5ca44b077935d91bb4840c29639dfa0d795f17d13f1213dd59d544935106fd5fd00f69aea7c8c0797f23b6dda425b65282977ec2f392ea92e1ee468b413fa2754cf5f57b23de881f2781365f5f4426cbcb60f807c9790fd85795cb95e7f4608dc06dabed8d31f7bc75073c1d4f8d34fd7d2867b8adc711b0f3b2fd51fa9da7))
(br 155
(pk 9 15 0x34fe9a6035752a7ae5dd31b17d0587a98617d2be203cce49baa754cffa9f31d504d3725d54fd781eea83d72683deba7e6370edc86777b81b69b0da74c979faaff704f9d867a935a6bf4c37b70e9a6ef07c1b9f9faaf55cd3d2293f2bc4fdbc38b4161e0e1571a21a0f9552bcbb0c1a91a57e135ee4c295f833f02e39621f1033f3cb439572606765c5bfe8521eedd7807aea7ede187af9d31540c0e030f3d51a07a677484681d7b54237ec2c3a0f5f567f1613fa6ef1c606f1d2748619cecba0879699207f1033a048bf7bc9ff543a19775a4b66709f22f503fd074cefdab76cb40e1d078ab1c33f8970876ea7ca406f3575e157c4ee0601d040f941be5562aaac0d7c3ab88d3e992468e5a64b5cc2ab033a03530c9f640f00feed33a157644def3f055d93f5f417da15eab03d901a69381ae9f0d55c68ba67ea818bf62a072e740340db74f8ea834d3a7ff55610570bbe599faafae9f09af97ef2b)
(pk 9 13 0x9beeef00721ed002ebdbc769f81ffb82370566917d3e0cf6e0faf0aa0703d30f974c01f03f5d310ef53d50e0fa6376e749c06160f9dd31b34cd3369e078f50f65071a6866cd34bc37b73c4243c1ad30326d7a1f6f541c5dad3550c70e0824c555eb47960dfb4ff7f5422af6ba1c574349e9f15fe66c27c346f2e56a701d070d7c295f7546e108255e860c578cb4a18310ce86fd20e19694307c98b15db61486ed25b7b39221552ac42796528657a1f696c0ae0c6f9716c1204d78785dbc01c1e76bf485fa09d17fe40987dfdbd500f07e49a50c1c59f8be33887ca03534d827cc35e27e187f2469d708181f5e520a535dc641e9e18dea075eab3389ab35d3cd594c3d301ae8352a2e8e58ad327d4e8ba0f4fbc94d99a6b30359ba683cdc3712bc69a689d53e157c40de618ab72f8bc81d79dea9b25a15c7a9d0689acb0ea7ebcf12dcba614f81c3e4e927d9)))))
(br 179
(br 104
(br 168
(pk 7 10 0xc0371b2de674e439799d621f62d058baa71d314509d0595807229d390bf03846c7360a00ce8398adc035b838e53a564e39ce7620f05e987e09d3e8d7e9db623951a658548d82c3452198874c68dd51efa69f310718abdf631a3e5272fdb8e71fcafdbc9)
(br 162
(pk 8 14 0x7e10f6efb05c1dc6873eb17df280e99c909f073109fb702abd33a4e0ee192c413fe8ed9349c4fb8e0b620e03a605864c1e0b01b71b8d3e70c6dc06047ba0a0e02abd38b004032b9889f0ef5f95880e9db939da984327d6e20a0e5ba18165e49d00e3bfa0663a62dc4331072dd2a0792747240ff404c74c9cd382c09f72c34aa2a9c59bb6ca2fc4fb942fd3ef172c5985db86169640915da22cc2ed65953a1fa4e9e03a7cfe10e5621cfe619d39c72b11d738cbe4c3338e48cd46bdf85c4bfeb85c1f94aac4cf40dbe99384fbc2ba2349f862349eef2479bb533a7389c29f39c08cd234e93b1b7d38bd9)
(pk 8 13 0xabb928b3923b576bd0faa7e725d53aae48397ebc90e9ffab0ee939162724e18bb0f4c0618775464e3e81f465b8be481fb14f416e8eb4c415a64f0715c9c31ed744fed0ec792639ba5b47bb73d23c53b2d0cdd7f57c21da76571ea4e13b848ad886ecb13c1f89f3d7aadaae0ffc23bda4f46b9c93dad07ec5c9120fc796749f643722d05f87aa05d7869a795eb60e7aa2c0ffd49d1777643119e8e83ae937aa7e82fb61d4c0ee9939a6e21b8138ace9b2dc1a0f1dd379aae075f4dc9d0d5030782c03727e3776d4c82c69ddaba2ed9892fb88be37698755dbafbad33937be7e1fb)))
(br 94
(br 152
(pk 7 13 0x4fe7b35101d5c47803d79d3664c164eb4fa7462c769d1ef474e0ba980a34fceb05d4fb401d79d49c593ecc8bf7a2cf105865efc58328cdf1fa61a2d38b061067fee8fe128863eea20757b6c0125d5dd504ea4ff747455c7cea7)
(br 151
(pk 8 12 0x16602ebe0b1a7ce1d3f74e2dc4ed832e0ba9bb75e5f1b81f7ab179a716e39e3348f2cfeca8c769ce39e772f4fb45917b36627bb517ee3ec57058b76cd9c5b4f5e1fb4eb31fcae0b45e7100d1f5e0669c69f66bd2a741f95e4deab4f9f172631cfb0769c8f5b86fd66d3be8d92cb4e762d17e9d10cfeab898f99166f9ce82ebe8a0bf60ec16560c2dffd0ea7c82b167c58159dd30aff5960c049893ea7e72f84f98830c53fc9679855e65b344f9c2e8d185927eb3c4f9f7ab27163f78fb62757b91182a03a8c9f1d82f240e856bcc46282c59fbf74473bec1f4e0bf70628a8bf9c79679675466c51b18f8b7147)
(pk 8 14 0xb75e0fc087e45a463fb30bb167e1eeacebc8fdebc45db63fb7a26c85dd9aff769897c164be462eecc5d7fb8af1b807d382c9534cd5afe707f1c05fc7fb83b4e0b0ebdda716563dda60e7b9a61bf3c8c1d727a747bf3f967b83c1626b4e2c1d733ae9b2afee157440e4c03ffa6701f3360a5965ad946debc6e7ff605b8b621bd78c7dcfb07fcea6476780df9e0b45897d4e8c1b9ee01fe8079a255637a993cfc01f95e0b458fda79e1a6f67e8adf63782d16698d31bbde0b075c0f6fa716741bd1851c16e71b8f7af5dfb6c93d167f45a7)))
(pk 9 15 0x14488108be481f7db89b3a3b8ebd8be12d340e17d34763424ac4565d4c4741dee0b030b8a5e4d4507c6e0aae50564e87e6116552702c0fd13a6c11c715916f3019108b95c88792af3005bf2b91273be57571bec568b3b848559179a562cdf15939d0c7cd7d37dc196ff93512fdb865959dc0783e072601e0b3a5f7615fce74df15affd8dea628a380386b299c1dc57899553d988bfb4a7f7ab813d155cd83bda7b03cf757f7a9c2f0f705a2d261243139c40d8ebe030ca9d223ecbecb1383a6245a72ea54bee2ec1e4c276ad9513f748d9f38ec5f711f637c5c309d161dc5afb8f9916952550c48e508de24f9be4e27e0b0e30c4dd227e98bdc0995cec27829efc73a8ec9ffb1d9889d1797dc44f8c6dce6ddf8b47e484faea76f61ec9f82c4e744162769ebc3b58fbc98d6e73a20aff277ba3fd9c949989be66b7e54627657988155f25e6762c0c4740b47061ed1fdcd3accac6387b813be7953a123b6f499db7ea3b8d131c035ffb0e97ce50dfa71777d6e17edc6eed0613a77e54f83a5ffb158382c1ddf3b1ca553a440aebced12716e76313bf3030964f81cae44e97e2ea7e1)))
(br 184
(br 104
(br 157
(pk 7 9 0xaf971394807eafeb88ed80e99176821f54ffb4b6d75eb8a9394bfd4d75d77ebd61e990dc48476a6ab8495372ddb16d949c4490837878e9f8df5e54c7ef22a775da761f57ccd31d148ef38b6ca57c3b1b6d8fe2c71272107fe10e3749faa1489c2ab6c7ecd334ed4fc30d47)
(br 151
(pk 8 11 0x416ed471134c24769d09f861a8ea10f092789e65da7f27d75db3a4704fd9a9ca44c323ce76838c59d090c9ff4c88e2ba5f57d0812769d4daedf9d4c22a8dda8e01a121809108d456a9e6224786024e3cc45aa2cdc4448f0c062c35515e212bfc90fcbae229c7e02a249fc2eea4e18c544f12a70a712721e3b456e67276bfcc3cce245538fc744aed093a8cdfda138824363acd451581eba7d9a1ad3ed868fd5)
(pk 9 16 0xd9f7f43083c04f29c81cc213e243ebf9c37feabcac7e0e6c56cc6dbc7e040e96f47cf5e28cd92e747e044c0d10baa51948128c13e6aa293d4e27d4baa362781ea4749ff41f710b61f81fed0ac2bfb1d5a125c0a181f7117c7e3a0c2b83816e53a0ff687f78e207ee7ec03c081f771543713a6c1561a78e712079d073901a42227102a45f00e4d970add507012689a572e25cad7c3d6e0857dd503fdbde15bd822d771503ee2f30f15865196bd0c1fed3bee769fc22c1c3d6e71bd5db3f8c8103e44af479faba22ce948120a22860e1e7aa1a79059eeba0ff690e9d4c739b075141f00f4160e69888176c33dd05bf8e526838e40f76a1843d5d33a0fd4c54c0da79088f280e9803c841f4ce20874ce204e938f7ed3f0369e21e9bcc3aca0e024e07409c684134fee38d2a8cd215c57a7dc72b89ed0370d9a97b9b8c090820b18ed795e8627b4e7cfaa04f6803cee98388f13da318c89f86048438becdffa03425b8e2048f3a9da7)))
(br 151
(pk 8 12 0x2ebde69c3982c0457ee36710d3c16021309dc41c43d7ddc10be5d6b2fc39922f975c4631c5be8bb4ba4408e2237522f2f83b57fcc44afa2d3c162792393b566de2e8ed75a77b89d0887da1660ac3edba4427fbcefed145c8ac15857b7dd1c016861846cb472131f44e9dade094b432276275d4a6e86c6a84a193ea77b8561a8ee3ce04e8744d812c3e2c0b7b8adc5da1d07bdddb5e0ac049c53059ca72938e56f93a93a13f058ac4dd1d8da18abda12f3707bdc7716e2bf53)
(br 155
(br 181
(pk 7 13 0xc543e2e5c97f2391db76a14b5f134b776d78727b476e487dd40456243b0f01cfb0f38dd56e091c544095cb876a590b927612c3d6e38f6d0750aba587f6cbaabbcdf656bfde2bd2e1daaf9ab74d0a85f76e2f609c0316f30a89e88b284ec2a871607eeb88be12d7cb62fcc3c95ceedc039d81eb4e3ce025fed2e88b77e6fb5176959d)
(pk 9 17 0x7969fed3883e0202bcf49a9686e31608aae717d9ddd4045624057be0273740357f2c4b0397ed3cb877e6196e89a49796e4817da48d163997ab84d5d62c2e9de7a967291b96db3cb12da75d65dc57c1cbdfbebe0ba80b2a5e477c054eade8dd12cbe0ed9efb88fb43df11687de2113e760ff99be12d7c71dd65fbc73cb83f5722cbb7539d7507c5d6e9ce7914de64fa1a5af83b4b66d97a230032fc600b368e804ed7d2fb60909716032eb5c43d48016af2d26dd47e2b1212d0fca394960da234d1152c2d2f4915af85b69679cb8792ee53cd7c15d10abb45d448ac86f37daf87a689c39fb1db7687e6398368a9bbfe011be02c655ce21c77d7f94db28e6e13e960bf714b87020ad7cabee2962ea86e3ce25a0b07c49e6016ba36dc65c3c5de738f34df08b69cca961edf13af8ac0fbb43f3084393579c1f1aa39812743a22e1478160971607c3da72889679b11c581f0f22caeeb89d3372dd572afbea45f2afbe4b8095b8bd9b))
(pk 9 15 0x1de1e0100dd5380aaf88d36dee27532af81f7387f79051ae37bc5e17d2dce7401f209275219d84b29de753f68932f8781e6cb37bdb603f07dce1fde208fc064c4ea0f92d04488297d9bdd7e2fed09fe71079ce44807fc849dbce5984fd9bdf9c0b7802c4f442b37b8d8360fbbdef9bcf2ea7ab80f815a3a5a0cbcf7b6c13fce27e5c2b3b09f0f15f389af1ce0456de1c861e797a3a9c7ba5a081d07b9213604bb5b81370adceebce76b4701e0f809b538013b970f0359601c2ec3fdc019785f970f21b6c4c979440faae6c3622f2fbbf14eed8d8da96a204cf0173bf41f45a899efd72027407d9ea22f89c0fb80579d2c09f383ea730873162f84f241cf3886e88b9741c469214f39ce02084efe78bba74039c9345236c5cb92ede2ae2455fc8102a0bbce2376be962e9d9d0907374de9f0369254899707c3c3b01971ef2e77f3a49ce1ecbe1cee16f03570342e126db7ae0d5f73c78bfe6ed2c23cdaecb8b51e895b8d09de0ea5a1916ba97c27922cde696258ef3eeb2e0ed0f3eea07c5f0062c4fc9738ede707ce9b7103943c84123908542972f2f130092276961e03d2ba1a5a88171075942da2dfdbce39c093a9da7))))
(br 157
(pk 8 18 0x3ab6e3158b1eb0c9c337d49c07567ea0d4b34cd67a0eacf358c7d334f2dfb2c384468e9f4a73549f41c2cd1d59d795337eb3f3ea4f0f4c7e19b0fcb4bc3cb26fac3eaf6909bc7e8f24e54ff5ce036fa6442ddb807e274be3ad4cc84e8b4b8c5c94b9684baa7e9eb75e1f94a2c56170add8a5ea66f188a4c6a6e4ad938274bd4de1024c56de104f69ff561f990c62bee705f8b7bc742bd53f019abf0aa0b0faa7ee7f085fa781ad30603218c49a0e2f92778e9498f3db6278d83fa104ffea1f25bfc22db1d6f27a85c4469f58886ffc92927ad8b6ca4314dafa9e578459f6356db1290a4c2cee6c3d32747)
(pk 9 14 0x3e6c433afb13d0df611389d1be5d31f83903e6c5b9b0d3393da66993c5be98454fb5ee7aa1fddfd534d0c9f2e57e6278d3b702441f4761875463f135e81215385f909eeb303e7403de7e8089c1d0f0152e3420e275da4df73fce9c2e4e9324ff79497297781d3b734c3276f88ff1d4f545f6c5b279db148ca7e9d781e0c83aa6db9b7a61fa0bed87e6798f77ff694d7d084758635abddca74c03e1e8b34d48fdc8742708fe582bfd4de8865593a5ce83bea3286a74c087bb8b4cea0b1f5fe7fda426980f29f3861d2907c07a93393c8b416779f91607c9703ed3ead59486734ca49a0fa7dc80fef2b007c3c7fded3edfba980d3f03da6e20ce3abb62294a79d551899d5091ffd89ee49defb3e88a9e279ff544f2dbb5f753af1ca2b22b11532293f248d22a0b0eb948a4e3feac3f30ffa9e98cdbd8621f240fec86fb69c16117f4a4fb09ea7ed87ce44ea8cd632fb17e83fe4bf7ec317256c26e70ffb6be8427ebcc4a4522715bb74c22bb79c7e1ca4d8d415149f920340dc56347143415da8a82c1d2b18a2938ffaa8fe1))))))))))

theorem close_H2 {c : ℕ → Bool} (e128 : c 128 = true) (hin : Inward c 1 false) (hc : Central c 4) (he : c 278 = false) (ha : Avoid c) : False := by
  obtain ⟨hl, hr, hn⟩ := hin
  obtain ⟨hs, hcEarlier, hRed, hThree, hFour⟩ := hc
  norm_num at hl hr hs hRed
  have hj0 := hn 0 (by decide)
  norm_num at hj0
  have ej0 := opposite hj0
  have hc0 := hcEarlier 0 (by decide)
  norm_num at hc0
  have er0 := opposite hc0
  have hc1 := hcEarlier 1 (by decide)
  norm_num at hc1
  have er1 := opposite hc1
  have hc2 := hcEarlier 2 (by decide)
  norm_num at hc2
  have er2 := opposite hc2
  have hc3 := hcEarlier 3 (by decide)
  norm_num at hc3
  have er3 := opposite hc3
  have hLast : c 134 = false := hRed
  have hOther : c 143 = false := hs.symm.trans hLast
  obtain ⟨hLeft, hRight, hCentral⟩ := hFour hLast rfl
  have e137 := hLeft.symm
  have e135 := hRight.symm
  have e136 := opposite hCentral
  cases e138 : c 138 with
  | false =>
    apply close_prescribed (l := case_4_0_1_1_0) ?_ (not_goal ha) ?_
    · simp only [prescribed, case_4_0_1_1_0, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e128, ej0, er0, er1, er2, er3, e137, e135, e136, e138, Bool.not_true, Bool.not_false, and_self]
    · exact case_4_0_1_1_0_closed
  | true =>
    apply close_prescribed (l := case_4_0_1_1_1) ?_ (not_goal ha) ?_
    · simp only [prescribed, case_4_0_1_1_1, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e128, ej0, er0, er1, er2, er3, e137, e135, e136, e138, Bool.not_true, Bool.not_false, and_self]
    · exact case_4_0_1_1_1_closed

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro c e128 hIn hCentral he ha
  exact close_H2 e128 hIn hCentral he ha
