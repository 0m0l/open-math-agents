import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1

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


def case_4_0_2_0_0 : List (Nat × Bool) := [(128, false), (129, false), (130, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (148, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_2_0_0_closed :
    ClosedState 279 (0x60198000000000000000000000000000000000, 0x4000000000000000000000000000000010e64700000000000000000000000000000000) :=
(br 98
(br 126
(br 109
(br 192
(k 6 17 0xb097156c6396f4ecbc95f5dcc48e72ca35c7f8c3266276594b18d706baca6095b5440c1a76594c9aee39c970451ce26cb31ae2ca5544a8b710658cc998230c1262ccb19221764dcb18b3332b29393754f)
(br 212
(k 7 16 0x5946b8c338e37410236acaa68dd1925544c8572a24ecff26623c56c4ecd699b31235d6f1ba1af2ee5e5652a2045594b18950ae374bba9a4ec6c9fe488be86aab61771869d8d518e2ac31c4889b1aa30d2725c6e8aa13b56cc49852f2254999392aa54469)
(k 8 15 0x1fe13735c9386c9fea68dd0c9963584b78c11ba2c69b816620d99382535651932de535613fca8a9e2c2ad82aa6953b2c62a469527584186a786595519956d3b2c64783044117662c6253b4dc5445bc6b4eb8c12f258d652a2a786c8a9534ff14f053d6f29a2ed3735cad8ab0ad98331a625611865453b00dab2a9a4ec60b46374a88a68b2aa24ecc4a6e7f8fae8856cb1a4e2546181f9bac98b7146254ada9e35c478b08ad94f2aa534b11866253b26629e624a896330a374ada6e17717d37e12ebbac26253b0c19d735a332ada7658c8f14f12a58ca895b4dc254d19651ba32c9b94d1b22a24dcc38d96b4ff24449ca889b0b72be5c4dd26667c9c9551a5bd)))
(br 179
(k 8 19 0x272595532a2177594cb8ff534ad86e84095135a35ab89c9152e29610ed1b260cb78c11bad28b895b5540b9aee6b94f306769512665bcadc1a5c830a6f96f544ad95731649c1466b97d4e43065bd61272664af95b2ae5442fa738d753c938ff2443749b87392a2e4b2aa629caf89729a49cb79575849c9512b652bca0c31a65c8a72fe37c6e8bf26e56c9395504dd532a26ba720599bab29512de344518fb1aea7b0207f8d5375652a21793b4ad9652a20dd37c5f9793fd4d2de18371c53cd706e8d537cb789749cbfa724cda9)
(br 186
(k 7 17 0x3fc56d6f0dd29a3052701ce3754f26658b32254608d93721ae39c7d8c91b2b0816632c5f8a353c9995766419334aa798539d613623eca6922f28df05bc999ba28c4a8e72b63ed531be1daaa95f0952b60b3704810da254638c321ce72f228caa8fb1a20a539c6b9daa7b020b33265bc6a8a11fe2fc688cb1463ed651b20cda4e35d7d186364b2858d651da638ff534354b7977028c6966c6a92a6243b4ad90e30c4fa764cda9)
(k 8 17 0x165182684c69792e2544a69ae25c6f82b66fa9a604bd97d2ee55c728ed2e29380b2499667f827658c1ac8b2d663cb7aa24ccdf24e53c738fb0b90b79be3453b2f249ced09b9ae49c7f8df2fd9f0599fe3ec4cc7f823cc99ce3446f8b92cc14a2e4e732c14a6a9f65882a6998ff58c5d8fb19657cad95527249c1931da3946c9635855b1fe1da395551860ed0e51964bb0a3046a86fab6295514ec3025e4938a534a738bd2723ec7fa9e4a89b8172de9d8ff2ca64c939331866f8a51a23ec166294ad97718e5c89124e768c128d83))))
(br 127
(br 168
(k 7 13 0x1730cf4ecb39be2fc5282c659b4233ce3019c6fa9a304e31f653c614b28fb29ec18b38a91aa2dcbf0619631f6a694f36cd909296529e348411962ca5886926e5fcbe9a1336604bda76678b997f3565ecb196f61425cc79852be594b181524f88d2c638e495272446796574412eb99632fe57cb2b7a1672fe93837c69152598d692e33da9534e9)
(br 166
(k 8 17 0x234ab12e2a4349372c627cd937e28c20cbf9a919659c9b9d257c2d659c6baee1ad5accd2fe32461b3e4c4939931766fcaf9c612a33464ce9091352334b89671867d8b58c326e6fcaf9c66caf254c31a988695712c2664d68638ce30491112179744bb9eb29e3ec0a514da12f22ec6a45d9776b4b8aea1c653cb38fb15a5f820c9526e32c498a91562b46089136cd91463526fc6153110e0b39664887d1126842be5ada11936a5312a464cba9a93425ec20c4a97f4c4b192e069152d487fd6710e794af8b38b336c638b74c4df3a565)
(k 8 19 0x1a4bb829c5fb425c4e13025e49d8302c997f05494a6045dac27198b2ea0bb61c3845acdd604684c2ac6b286b8e91ba9d9772aaa993106b46e8bb14ac9ac26943ed791e931ce099916e364bf86a9893749a8bb2c63ed75068ca30e132c6b8db5dc1b2709754c418331c5a99626cdd584a9804513a63aee748c09c258cbcaaab78b305fcd9254da9811661346b824a6096e10a618d90c98b3254b59831866583265add5304298d510a31cdb3741932ec304c493128d832ce374b18989a10b24d4cc9811ba6d9c209d25c6249b8638a90d2928ad2cc2145a9631b26e81665499637424cbe8b318116a638499b64a8bf4c4e95954f)))
(br 101
(k 0 0 0x0)
(br 118
(br 167
(k 8 16 0x165494668b926e67d932941995d4b399f3365595305caee5d4bc946a69891ba2ea5e428c7848f16ead828d83326bb9222ee6b4cd2c65942041fa4e3549731215204392a549725d44d96316e2ce494c59372c6668bf16a5982dcbb2d62c664c5c8812d4dd36c24cad80a956c97534cd1062a6638c19672ea3a4429666242146e97b0d55d46b8cd2ec728479831ca25c6e8b336ce70d115214c3186d16e31cbc96329a29a418b30b2b265344988909719a35444b6a19a2eca887f71c9504b8bb60cb78cd2c64e4a69512e4fb)
(br 157
(k 8 17 0x16f2f2334744488e10dd3a5611724e41bd4dcb99222ac5c96a384db1aa0b36b42c6c19723846a9be2940cd2cc518d537c5cc146634b51c2468d536d7156c136cd8b19730d32942c45c97b1ca4bb0a35408d2cc2044b8b136cb514aad85a8b92f626c7d8d31833546d8bf33d51031ca51be69c7484bb5a14a58b0a68408912e4e45f9466388f0db16235cb91a616b1aa6798b0870ee33cfb1a641aee56d5515b2e667cb09c109913628c479d22a40c72457931a0fa19a23dbb1662945c9c91125ec294cbb3ec289c8a933a68452aaa1224e4bcaea58868d9718e2ccc99732e255c346638cd2ae23d792c658416a6d97356d775340cd614fb1462c4748bb1ae5cc0b116628d9f17e699391ca3544b8d75442a42febb98519a63b0656d53)
(br 147
(k 8 19 0x34d652e65f5672f25dc3462a44a8cf5dd5530618b694be9732ee5bc374538972e65dc738b6555531672d6a88638d1b3223c63459cbfaca1d233c5d8db39ce30b2b0aa98fc95b16a37cbc8c69976a434c6789516ab38719533a42e46397d36c0b124cab18e23c5d474aa60a52c42fe548a51767385d8a519aa98b938c977dc18e2447488f664aa8b29752be5c4ab825d7b11266cb2ab671bc218e334529c32a617528cc98df1123a4e30a35acbb9571a631d8508e38ca99652b6cc96705f4e32a6b39994e42ac638851b62e42a8bd16e20459c9714aa8b9617b38c639c92a62240dd6a4bb88f2fa488488b133444aea1992a45c838c9717236cb58d31ba589772a6ddb6a2be59c558b59a62ce5d4b89792f665c739c62ce5f55367d4d)
(k 7 16 0xd35c473aa655c11e29463b2e25c39d5b2a6a682e2ad89714a54d5101bee893e152739771623ed671b6a6827c6d97b2b6294d2aa2374bba6630a2a430a4b8cfa9a4dcf0ae25e4cd58c494af8892aa374266a98a324a33c0da334db05a8cd2e46398528c6e818d24d6b4dcd32a6a6aee26e494c99551ba0da0a32e59f2e629d671b6594a92ea374172589be3354d58cd70aa9c92ae334bea72224ad8ad9774cce1))))
(k 7 14 0x6685bcb2aa6c08cf3844489716654413a66866ac6a68618b91c22ca33d5719a2eea6a6a2c22cc5f9930cd1aa55c186355573646baf2326364ba85b9751a635c588e954c6dade36c5f9530d22cccd89f186354549b20d533c2694d3a5514ec384a68c19631d25bcd92a20709b62bdb5162418335b5060ca5354338ab15e342b297919a6c8669d24a858d6f2a22c46694d2e54f)))))
(br 88
(br 126
(br 157
(k 8 16 0x614da9951b6b4834d5736a35430973584b185d5610254c72c664c3a8d53ed5332a37d8332e53432a1f4ba8ba8d50d2b0832d37534db1f25541ba4d88718316e598ab6dc5a89b1b632cd097558426e4d9610d221c5c963534aa9bead831c951aa0571325c9a11960ff6543e85544a9f21d1254ca96f10ac29991aa5cb066f8ad14d1821952e67f95b0fa4dccc966354578691611aa5bcfb36c52aa215526c2542c22ed85272664ba922344638a51aa5985549c92a2b66a9722c20a694a544d931caa87d17a3444d891156053adeb09392a6554a89a616f26cdb3eced)
(k 8 20 0x29a5442b6a69552e412632ca896305dac2619b65bc5c8f91da05d94ab29b5312554768b919d052b222c21653546494a1f96629c658db64cbc9511863165d83eaea23c638971525288512a6d4aa9951952aa624b97245453939c2ca654a88176b792a2ccb287d15e528c181d2ea75cc495130c544b9364534c98bf36a594294a89552ca6a8911363446d9da7da9e0c2a7261835412e304bf364b78dd53cdb1723e46f8598a79851634dcdb14a2e47caa27f85846a8c70812f230cb18c71aab29551da6d86546a8b932636cd919606aaca68d6117254cb5ab6554769ce2a630c6142946d9671be29c584dd594d917206fb2228cb18489b6b085caa6ad8ed53439c6d82cd533165e4b78c71fe32c6d94f29a6c9550a514e344ed4e527))
(br 127
(br 168
(k 8 16 0x7d8df0da33cafb0a5ac18271a724ec9b8bb1b45b9bf19623ca503053b2ca53cb59f632c3eceb14a5ab06154b98a31662e42cc5c9be57ca98c114a19e3040679525a5955946c8bb1829b8b938c1953325555f2a69c8368cb0e62cc6f45c97f32a5ecbc9632d2c18db4eceb354ac82b25e8d55a467858d6906f4aab06ae9d6a79850cf16632a54c598413544689d1225645fcca9592f658cb54ece90549ae32465815cb537c32c5c8bf1523045997917a35c4ea9e03e9592fe5e4bd1ae6f8bf1922745286f89d3ac37c5782f4df09132c5f96a274e94ecf9)
(br 113
(k 7 14 0x17537c2d2929753342d6929d20a73166d44a8cb0cfb1a5cad659c5c9bb11e5ec6589897a1729a816cb28df14e989670e45ac9a8c10d237c7595f2ce23a726aaaa16359457c176e7b0617f73c0a929c4f88e57d6f67c30ab497505d567142cf9bd2bab79550a51ba55451aca939b34e553)
(k 8 18 0x75a9e17e1830f675a9e54cd526e19331a16916a5d4b59be25c568bb5945c80646f96a2540ad255955e53b5641669d9672de4d45c8c11f230d5533c6480c72d62ed393ec08f12a6b4eb10686ce18c71769d95d02ecfb1ba378b717e2f53960c0eb62cb3a723a4b1acaa982c62ed930c72fe305533ec5b8cb03889d14a499ba03ac730fb14e2548364cd51ba7241f6c996f1ba9a8625392de262335c10a716f32c5d8de1e3294988528eb2c62ec930e630cc4b4eba8bd1311e71cc498bd17e6bd77186ca9632a616f2746486b2c6625750cb1b61c45e8b39ba9aabac18584aeb0620c4786a9d235c5e8cd18617564cca9631951aa1ccb1afe30c9a85ad8317730db53ed790b50a535e30ccb96712e19625ceb374558db06ab062ac65c4e8b524ca99d22a630c528830bc9d70d63a59115314ad08c316a4a9f6b2a9e634d9)))
(br 125
(br 168
(k 6 14 0xce9b132eae8c310a3e5633322fcd69595345946b8b92b2a785696f16f0dd9575bd8515232a5bcb513a6c8d70e917e30c4e8cf3322b4759f204b8d7172b7b0a554ed0f18e90c21cceb36e35c6d8c13553b)
(br 118
(k 8 16 0x65cc697935cdb8971b6335773422ac639bd2ae54c63438c29553644b0ac60cd19731cab97969c195245971ae36c6686133a5d4c69c6585590a55d4bbb425ec4889b0d56d46d8cd0f92ee31c574cc94d2c236454cc7294354479c30d52dceb5fc6b86a95d2ea638bb19a2fcac96104aaca6a94a17f3262dd531aa7582b2655b5332268528fa6bb222c2554564489892aac194d0aaaba334b7993332355972e54f0ab98d2f665cbcb16066aea59cb796b54c5d4a9a9aa7a721833225cc489cb2f2ba99732a5acc68f29b517216f31a698b90a5355570bf0a51726a8e954d610398b9156c98654ba9ae2e44a8b317e2d4699f2ac86d8912ae342564ab9525e45ccc19572d69caaa2c23262e44b8d9634272d39992aacb9535353b)
(k 8 15 0x1393320b713ea797b272554a99aa35ceb13118e5641aa35c4ea7618d6f1611d25646396f0758e92de418cd1592aa698c31ae9daf2678614c58c898b30ab4836a6145cc0a4b8a95853b01ec6d8b325d931b52c65841ac988b0a76bf9895d40dabb8c59770da9aabaa781754d4eb262ab8bb834e685912eaa9ac64c54d07115a1b52045a8ad20c29415e358ab186c8852b422d49553d650322539a62fea98b92c69d86b8b913a2ea5a4608a50fa27c830b92c65fc4e8e6a7ade0b5a621aa9daae2ea33a6a84a9752ca354608eb1352ca61afe5bd9505a684ba8d51353346086a9654c5b553c928594c724a1252b5615357936416717ae4ac655cae8cd0528bd32e184aeac62b2668e95342ce55cbf9972f2c5a725bc5acec99f30e6245c85e4b298d5ad5705ad75334b298d1723a54d4c4e3)))
(br 118
(br 102
(k 8 20 0xd517a02c8d12959d36a1f5750528b366465cbba725e499aba2e424a294593fa2cc5a8ca97524a6b8b916f29c5d9f237c6d89716a3acbf95b175344638b94ec719330f095b0fa58ce68db654165751951665d416635d932b6529832f22f4675d94945aa6eac9850528194a30e61ec710b2638410fa28426e2f9931a63ac7c9995e4a986386d97524a9b85daa65987158515f494ba8a51224e46446daba4dccc849527332bc8a915930a5745d5630a70fa284dea4ead9c62e54d)
(br 157
(br 117
(k 7 16 0x272664c697729e55cda8bd8bb2725dd5569c17536c52976194aa8d31851b22742a98d2e42ea5999d31a6e8b50b935d610b0b5a05dd551b46eb1a644da8d112a5c99d2ea06512ab0955161272ba94a272544c8975654d50c9a9e55ccfac25cc9c9512cc5a836975354ac8598b08b517217c538d5272c19ba0d8ab264583332684d11a635d53)
(k 8 16 0xb518ea682a4936d46c868db52b23746c9530d65d9731a72a2664584a8b4654cc298e54cb78d514e3e45cae603db2221c468a731c6a836972e585654d1f22e5b528c53c359532e6197294d92cc214632aa4e45d9662d45bd972f25bd7f16f2a29b8dd2aa7485a8534a7176aa9362acb19612de54cbab223745d4ac9534dcd71aa05fc911ae63953534688ac94d3745bccc98b3e5270638655646a9992720dd5649c8d530ab78bf2aa2b228c6aaa2529a625c2e45845c8c71ab2b6664b0bb20d62dc4d8b99371726b8daa6897034c9117e35d6126e6646a8b92cc5840bd2d55930a685371aa2e4dd36c2aa6982146eab209b8d642aa2354aa9ae60c1aa375952b2938970a69511f256d552e4df))
(br 117
(k 8 16 0x554bd95133655c1b235dc5664c686997915d1a664d63176565611d118559c595752aa32230aa896758cbbaa61ae184428ac8419752ae5e55d2aa087734f19a10de35ca997549cd312a718326ac99914a688166b294a55c5196626cd1976284aa8b505a8e66bac203394a5b8952ccd91425543226640dd794a55d5653445a8d754cca84a8dd37658cfa99d3aa2ca0651765980ac3f64cdb96658d652aa545e51652aa545d12943ee5fd9324eca9aa1632ee534e2b2a354c481943c8d5624a8aaa5ca9e17365419762d892a263468aaa14a2aebb95132a36a2e4d183284d544aa95757cd505fd653662e4cface2f25fcaa98b12a3746895757ce31671d12aa35414aba95d176594b360ca695154d39)
(br 147
(k 8 17 0x1832a65d8a91d20bb3e4928b92aa5746e9512f26b86a8dd36c6384996314655414e698a504a114479756641792eeaf94634c5d46b97b58c5f98e30a034d912a2f294a1873426b8bf744deaca56cbbaa6bc9912f6594de8b91bf2f65946d8dd70c6b9a7336664a984898715213a3d84198729433e929551b46e8176bc8e92546855518517292862e882f24895133254cb298e1846845295330a698ca04391e2e4c717655c19cbf836aae698dd39ce35340d1554ab8abb2231a5c95d12a5fd7729e17e5cc6b89131a57cc19890342f294aa9aea2ce60c719975746d8b9374a882be6b98e59c4a89b11e2e46e95317f1652eab39912ae54ce353539)
(br 107
(k 8 16 0x14ab78b317237467cb79a72caaeaa62d69b9932aa24a65caa8a52f6284478912ba322c39bf33e634bd97531c508b92a2d38c8aa60a91727058d342294aeac2a683755d1ba5acd69852beb0a6607128c59aaa634b29791b609cabe638549852bab0849832a4286524cd317229459a6e54d4d5dc05756f6456554c2f25cda72ce18d5acbd95f2ea718b72c2a681e4dd06990a7c8c71660f62ea6f82ccbd1f25d5890a40935acb19772ca2944d9a62a45acdf0fc29a6d8c71be32631cd32a2b9837c37cc98da5e4a8b5a2ca544a90a53e46b4dd5906e96a3e4528d918e29a3e46e8a513707e2945c8f918e2ac479762dc93064cc495f5d414a38ade5d8c72eea98c882e59706a94a2e435b966d4c495d5dca897914e18e54c5396124a2e4bca9a518bb831ca71baba8638911462a464cb1a4a3745d9375945b831d911761f4365372aabc9512cd4f)
(k 7 16 0xb2c586395305495d23c1aad699d32a78c689392ba5659360c2ec4689b33e55c68819cd1176354d95d4b318531a624c89371b656cab84a95313a28c328e31be1be38d25534aa8914941e86513a584c88a518e634154488652ba294b09915341224aa66ac9390584ae9390acab9665446386647c8e22cc4c97626c5345996f161272534cc951364aa8a318e6da9e5c8d3))))))
(k 8 21 0xeb15915e30c118471364c58b1ae7396f374558c116a32d4f29a19a03a4d3196acaea5a56f12a60cb29551720bd19abc82d2618af2deb2ab29b99e0cd37cb294f1ce2b45c8a50658b983e9462e4df14a9d9855bc759550b2a4e176a782b4a79592cc2ea5dcbfa9e554d1192758bf54c2d4568852ca1966e8b91950208ab6dc519790da9d963342264b29be2953756c2e4664b997f172a9835d6f13aa786b96312e324614df0b53062b59913a30667c4b8db96a274568a5132b7835d8554d3b0654912d4214196db8af294d712e0ae65cd09631322d4df15a9baa20c3374658e90669a632c618970559cd334578a90b9294d70951726f8830b53a595052b4e62456aca1a133416b3ee2b4d71ba1ec5b99a59454ac62d4cf80ad304169ae3a45a8dd2eab29bd5645caa62a6594568b50172d397a2959516a2bc73953564ccaa24c533)))))
(br 83
(br 102
(br 127
(k 7 13 0x29a7caf2384cd8c31aa37405918ea99f61f627c6a95f5e46e82eace87ac31afe5bcfb2be59d530a99793ac4a8c71522f54f60cd907f32e5e4644bf88f2be59c3f8bb13eba9693a26f4c095f5bd3926a09f5ac6195f534e3)
(br 124
(k 7 15 0x2945b89f3ac7386e8d70d53466846e8b533265cc1859ab69d87589b9755e54d33c1a16f4ba95b3225cc4ca761fb1a2428b793616f17e2cc55bf62e53b26eac8b38bf1ce32a57cbaaf258c2eabe8b933258d97534ed048af21d45689135c6188d1a62a43c9ca3445a8349ba274528342b8ac60753944a9755645aaa64c533)
(k 8 17 0xab95917231c6b93529a09d96d2d658cd555ca68abade04788631cb78b32d268d3b60cd905e5573069c9350baaae59d4d38c0496e4a516654d932b631d5902a6499666b84289b13a2be5c9d630628c4d84786baa62e44d9d6ac8bf18ea79a130a3b62cc2655b18e1c1146c18d31ae5cc4d95b54c2a6428cf0c98d36b43988f1d62e5b918eaca7615d6fc638b912727653d9b3260ab38c5c9ce2ea2ea64c9b9732d64eca7b3639d792a6035882b38a119e08f214dc89d2446c8b93acb33462fc2a4af9c6ada9a16f55ca79972ba153294599972f21aea795d64c172a78e88b554cab89b3ac49cb993b057c95244ba9d1276bc953535393b457933)))
(br 95
(br 153
(k 0 0 0x0)
(br 118
(k 7 15 0xdd54c056cf8b71366343754d2eaac86999330628c3d8e111a54c5c8adb266ac4d9795fccf9571262ae699de31c24c698d50a360c54cc1aa25e4fb4ec3545595911a2e4aa9531572aa778c7064d5334c2a64e8a938c63a9a2a62a6b39551653466fccf9535353949c704bc87d1b25345359d1ba5554f)
(k 8 16 0x6aa76554a78ab13b0aca769b97d33c674a99ba2e4264294609313846e82a6528ad3846eab627c5586987d2a66c83d8a30c332615364d2755ccf9c60c31920ac6c8bb1a61ad132684d1b1eaba760d960caca9ea89de31c2a22e4a68d953c1832faa79ca658c71ba34cb39fa29e54c0c1a622954f18254cbb029e4aa626c9ba3f5652f25446eaea544488833062f45289d1460c1554ac8c91ba534534d95ac544aa86094605d53152718f93fc1aa54d5126264cc18ab8d6aa61553045a99e564e118e3f40aeb398911a2a6534ca98f3063845fcc99794ec7b2622a624cc1ad60d52ea9d9352ca38498aae6c84c4bd03045d9bd3269c9fe4c4d53025645ac54cb39574e4ac88d17a4c4e138cfb)))
(br 172
(br 124
(k 8 14 0x374b7a9e4ec1824398316632c579a23754f5946994d04a95a3745a8b916f1d69d9651ca0c31a628ce51069b99e0b50549ae728fb674b28699a52ca3949bb1a15a674c68ff0a52e42767596a0f18af4dca79ae254e57946b8cf1ce24dab2b658cc18e50b19ae9b95373d510bb16a3741d66a4d116a2a4728498388b354cd753c6986b8a51363742847285daea3ec678c1b6eb78b30689d62a45a8fb1ca34d534ec2ac5482dcd716a698974dced0d70b95f44e8b319f0b79ae6e9e518639c1a2b294a394c497d1ba6b9830d31662e46e9ceb395b54c16734c279ba21c5085482a4ad5946988d1931825285ccbe96f10e5b96b0a516e27953394d74dd33)
(k 8 20 0x38c5a8cf31a4ec13729a609c65bc9d94f374bc95102d4b79a239c528dd53c28ca9b7226cc69a227c558a51ce3755b1a6534718e50e31a656d513bc7d838cb924e34c2e2574549722ac4a9ce0b32ec37430656cc897d2ce5fccfaa655c554b93acd1078cb964c161352b2b263755335c63a9e19f37e70cc7ae619e3ac7297d64c394ad85d8b30b335c7db5a31c8d1a60dd3f6759611523945e86eade3ec638d32a21a2adaa69d816f374e121ca68790b92f22ccba9c6254a781b4de8bd0f26e8a919f0d65e433d8915254d9329a6ba6e76933))
(br 81
(br 186
(k 7 20 0x131344479953bc534ab9d6015d3b354f91faad8354f933c698c90aa9372b655c779aa71829e6346394d1249c8d216553c9c94d0aaca833c8904791a15553d5310e7596f1de4e4bb1a6154718cf13b31c5b9a2c087d12276933)
(br 193
(k 8 19 0xb1967354e32de30ca895d08f06045dbc6219a71961655110a5e53b3acf918e57c29e0de96978d3b34257c2e4b6a72a88cf016d3126a1a45c82e4b3a7222ca98562355526e1a14069c9e72c2304b49cb544e33546382be65aca0bb196aa937060aaa5e95d24a7193b384ff2663f426a6084d4a9aca689791f20b1b529a9c60269d656cd5544ef0679d649c0b72cc4e8550c09632fa4e4bc8de1ec5c9a224cb08e53ac5e8c753c2cc54caa94f344728cf067ceb354fb4eced)
(k 8 17 0x5a96e03d95364ceb35423c9b8eb1f6708778cb1faad8c30355793ac7099e3940b19f654cd51a2395571fe4dcad94d38c604eb2c2355652de624ce9792ba3bc63816558ca994f2a4d712a3ac5c8bd53453cc096f2a69c87d8b30adbca604b787533a2a653c7d906f1979020585784bc89733e6742b6cb94f20c31ca99812c26146d7342a4708d16844ca767682b4d74cc38ca893726253c38ce115a30c0c98f666cb595138cd53ec728609fa344ad9330428931f6234648aa9aa3f4d717a0a9a6ea8955394f90b29512f224ceb1fa2a4728bd0499732ba5c8bd534708689651aa21c2ae9394f2bac982e527535393b567)))
(br 74
(br 193
(k 8 18 0x32c768ef0ed1f21de0ecb19aa75a760d93fc0e3354182528ce7d9271ba6c9813fc68a7256c104afe64cd91665bc5b8f93ec728d14ed5326a0ef1ba449252ba0b53e46885524a3fd650262399de5d8cb1863ac14a5acdd17a3f4ff3642cc6e9672762d45b8d108f1762d45b9d624c5e8c73b54f2661fa3ac354728e33bc7685b5b10b6ac6495bb18e39ce786a8c9584ff2724ccb48d8c1e32493876ae63e43f46c912495e52cc4dc7195b272b38ad0fd1fe0619aa4dcf91fe658759c62be354db8e33bd790de9fe604b69851fa31e0364c78148f32e5f467afe5ad3b3ed5112534e5847f87599e2f4b78fd1ca0ef1d66a8b51823fc1ce658d553c5e939544638284548608a92d29c9aa344e30ef1a219e758e33b555)
(k 8 17 0x33c638d502eceb3b4618718cf3fd651fa1ce494176769d638d5b1922725bca695b5540a51bda95fcc89850aaa9832a58c638c33647cacaa69812da1b22a6b78c31829d9353ec3643fc2242a8618e73654f15f4e5650ef1662ec24d4f29aada620ff3641d639c77a9e5cc678e32aa55c34e9d9372be4e49aada1de3ecb58e74c4d50b7069354ed24abc93309399e544758a9053ceb2cc718e515226c689da0bea9e599fa0c92f25445bc164479822f4af9b22a4e33fc0eb83a27c9a8af1867f96f364c08fd1f23b439e2c8851da1c63b54d1364d4eb3ed67))
(k 8 21 0x2b4939932de2ac729ae3446e8eb0b51ca3acaa99e0f2b262c6a68d119e3e4d71ce1932a4e31ba3840bfb1aaf94f1360ccb2e6e95130663471b9a5c9d6768a89390d92de3b4d72667e85c95d136554599512f25bc558608c313a4c4ae8a91b2544e33fc2a6c08ad2ba5b4ab9512d230c7e87687cac64e4608fd5343647f97929a9a9f609a1aa344eb2de60c698e71821f4928a98d51fa49c759ba1ba3f55b0c10609fe3ec295393fcb196d54c9a95732a6a95d2b653456cab9ba494e313b29a2449b8fd0354eb1a69d93729a5b94f06a9f22644ec9c94f32a274d12ec1953546996f4eca693729e2aa53c5998d35cb53b43226ba6617f1d67c8e505c9aa2f41c23241d64585b1024c4d530454ca93fc738d11ca718988e11c699834d4d30616f2ca605933069c9373b56721c658c7))))))
(br 103
(br 127
(br 168
(k 7 13 0x59c6d99b2e4b28cb1ae2fc26e32c7593938c658eb1664a8bf60c5956715e6a8c902a53b2ce6a9592d61f46494d17a748254e917e5ecb28eb1ae0e9154c68d730a25c166c186f17e5a8c19731666aa762ce22c31a549ae25c7489b4dcf9)
(k 8 17 0x59db92ee668ad06f97a334f95e4c68b502bca91be7498116a16a3a4579f2254ba86f89717e2dc568af3756506e93a37c083374b56247c85b0ba92abca76ac8b397717e1b62946a86a9651beb39c25e42f6b38b32f26ccba8bf0e35acbb85ac7acb6adec18609c670a723a47c8568df0bd3a4b68b697b35459a76aa80e35acb38b9a6e17cbf92518e66864d6b35a57463a4a614aa9d259c75aee1be59c928bb2aa2b4c302b593254cc98d2d22d65dd5513a1a314d753e5791ba15d64c718d90b31c63e46b2aa2d460868cd915e2a4608f90e928c5a92e22c578bb3222fc558a31c6191156244ad3a59503a47c83eec8c11b22845da6249d6b0a315227452939068c59952748dd1c6295951823560dd68cf89bd34a295736a5375954d))
(br 125
(k 8 15 0x3b2b39c605f9c238c759755955719a5e42e4b09973acab98d1ae32e5caee0e31863e4b0af2172584bc8e33b5590e312eb097d1c6334aead62545ca62a68ac9611b25cd5118e5bc1da355672de36c1671ae5cccab4eb296b55466838cbeace334b797355ca6812ab599729aaa8cd0cd31a26c5c96f55d314e417f34c2f9755bcd18c316617d254ba8618b3355790d68f617f2e64a9615e4b58a51893f23e44fadeac8da9612ae1aa585795540d35ad992e66fcd08c73365842726c8f91d22fa66af2a68bf96b1662fc4f8d704a9daac82f4951aa748db5453b)
(br 118
(br 157
(k 8 15 0x2d46b9462cc9bae61271c233472ab633aacb2664c6f98d30255459ab63347585f8b326e685512dec18688518df3024e4669572cc28cd30a89d255c6b84a8cd1465d4a69572cc7b66c2fc5a9a31722cc0bc9022cd81584b7ab62c20ecba8a50661ec0cd2745297e2d45c8ae2d656c5987b4dd4d18e18165ce38604bdb06b095b5557705f99a2945c8a52cc5f8dd2f23ac5c812a529665e4518eb5855b33a3a4584ad8b91d63a5551ae0a31d6c18e9544d50ba8b50c45c8e507493a3446b881172b79550aa99f1aeb886b98d544d50b30c6b6e735592f61d22ccaca9a0f65fcbd98317e1e5514dcf9)
(k 8 16 0x2ce938b332a5e4ce8da977172aa8cd04aaf25546e9731711ba264b297d17eb38bc9555dc59aae0e6ace36cb90b98106cbb4e36c932c22ccb95dc558265971b655ca895b32e5dc5f92a24a2ecb91d635d7d0e8b1a64cdf9772f2b08e697519a36ce356434c0a92fc9d5f46e836c6c99f36ac99552a25c8554b917e14a3356731e1725d4b28bf14aab8bd38d2718ea682ce5cd5917e354c28db2e53301a6b595b166294cd106a685acc9834dad2e2ba8975dc16e998d32ea6cc5995126cc682ccba977624b386b1932a25947296f5ccd756537))
(k 8 19 0x12232aea0ad93e5ec61102748cb17e4aafa374c68b509517e075334ac8bf56cb92aa5954d0ba8e50b519a24c4f89b56c3945aaa2558608ba9710a31d233599166ab85dc669462a4db8b90bb2d22e4830bb9462fc598b919acc85199331a49dc356c3323a5831ae2e4578bf544d52b230649c3e89b17235ca897315b306564bb95728c1362e44c9ff08e14cbb84532e668a334d6f4ec565330b99831aa598a12f2020966326ca92a146728d515eb486f8e5142b686b95b1950e956c698d74ed4d0e50b9986b683025f9ca2e4698d532e1e46b8729a52de2745e8d71aa74a76a882a2578c096f156669d21d23759518d0d32de2dc659ba284b51ae0dd30cb783042b8af2b4d759416b34c65841b2628caf1ae0af136418b9986334b782bce934db70c31525bc668548cd3065ccb784d3a416f5aca315630cd74cce556537))))
(br 118
(br 102
(br 156
(k 7 12 0x53cab85d45a9812baa98852ae14f2549b8b92e655cb364c0a7946574d71ce2fca51b60c753ca99572cd7703884b8b72cd530dd9762dc5c85c966a786a8e35e415d5f4b39773262e4d1a9ecb9d62fa38c9bbca5fcbd9776544c80e314d9b254738bb5d4166a79372e64edb504a92212766cccaea4dc9d9775e54d)
(br 166
(k 8 14 0xab0b1956738690b88a935c9314215f66c36c5d8b939cc715f13232a4ed9b0719227385649b95f5f4f92143ec7589b9cf18e599a32c639ccc85d49f24e2d633eb196717649ce738c5901ae519e333658cdb2e4699750d34dc57458d752be63aee6dc7196764caf8c7342364cc83ec718db2446c8af957156d19376144c8614ab127276cd9371f2ba8ac9872ae66431d271d692af21324dca98b709334658ce72ee2ee64cb18499ce6d84f9630af9755f4142f29d32cea99d62ee6d9663225644f9272c61635f4c995936a739772a67485d4a32fc494428a52ea0488a96e4d18bb1727395325c644bd89f1d654d5d38d5b)
(br 172
(k 8 17 0xfdb52bac595b0aeaee55cadb665986d4928d7234738b904b9722fc599795dc2f22e58b14656dcf64c0a331c6d9672f63ac4eaee56c31ce717d17224cb78e73e58304a8d10fb1665dc739f2845752ce24a1f639ca5264de8bb8bb326b7859ab6a9815b10d931a626c349cf6b42159333e675cf0ae62c5f8d31ae5bc4daa60df1d63ec6b862cbaade54cad936fd85e4a9b160ac2b99132e56c5cb9e7c8c74ec2541cebb8729f2c895b4cc19d36a5bc590d2d68d32a60ce8351ca529a65e4c187b12e31c6daee2ea2fc6b4df9662ea2ccdb14a076dad25cbab7254ce356c4cc64cb31ca2fc58cb79ae5dc32e2d464c4db6ac5867cd71662dc68a66734d33e537)
(k 7 18 0x1d158c25cbb95b60460cdc89d1725bcbc85c831cc5b066ccbc9f654c738d72debb85c8264950b53225c8a160c4e89b095322bc9d61751b6598a12f239c25ce917eada9e05c9914dd9f11e574d713e39d772b63647087b12e3220d92ccd18644e325d850e75dc15624c4d8b316e6b8e712e7cac69997354c5f4bf8b93b60be9aa598c89d63845f85189b97d3025996f172384df56cc599f17f0d160c5cce09752de7d98b1ae34d534ed71))))
(br 92
(br 109
(k 8 16 0x33207966cb1aa2564b385dc6a9462dc71b5e55414223cb1a9e29e59c4d99b2ee9b9551ec4ecc88bb08f37c5da6e644ae8b195d53c2e2584d52b29d95556c9c8084438d130e5655b0beab210e3549d8d716e6956153c9c93364c06e554dd90e4dc2c24095d60cad9b353c5844693929e64d3b26e548a796336499aee5980d72c6a79712664e47b15d1a4b530a354dd0af951554be84795f2ee0bb2b62dd932c6cb8acaa21660bcb18790d63642112cd772b658c2ccb195d11ade91e3742ccb187939c5ab06a78584cc88312653dad2fa08d23d770bb0df1662dca33553b3ac2aa615a72fa4dccc8928b52aa374758ef17ead868cc98b528c6eb2e24e53c1d66157d0b5664aa9372c2bb8f62ec2cd008931762ee31cad9611af5449502722a952c69712c256d5514f095132c98c72e238d2539d4d)
(br 172
(k 8 15 0x1832e620c5193337c708eb1f61532cca68a994d574c49ae035ca91bc7d13631c0de6b8d130231dcd1ba1a22a45e8e718e4a9891a70eb0eb62ca89cd13ed68574dd36a4cd891f25ab2a35a306548d12661ae06d5dcc719416662ce717726e688a117a3e41664e8e70da6f8eb2546eb4a0385771d6c0b065bcd98bd8bb8e71f26dd8d2e2a695b0b1b1a60da71525c45a8913e4a98c71c256d3b5541666b95130656c176724519a235cab9513ac5f838c6b8e717637cc9b2e55ca8a9a16f35cc58ad85d9ba534df4dd25)
(br 179
(k 7 13 0x10e26c688c199753c4e9ce374938e307197d69cf91ba5e8e72c2b1a9a4cc9b8e137c0931bcaf9332ac718932be1bcbb9522447e8b52664389989916a24cbf13324e2a4af9735349c8d5312c68535a729e574be95f2a64cd770a91aa494aa94f2deb09466b825cb31ae1e4a8854c9f12619728cd75341b41ac3f8932cc218e70554d528c6cb1a0b46e89b4e4eb)
(k 8 21 0x13929ed28b50fa2c64e4719a32a60cb94a2ccc6b4a4c87d7e43f430ae98d52a653cd596f2b66542deca9a52ba171695fd302584c2b5e2a656c35ca6a76f28da171354688c70aeb2e7d8e32de41bc61e53829d99729e0d718e5c597535cd01fd630e22ac5b9ae6bd33003125ceb0fb3f5372ee4cca893924a5cc7d8e32a4d51222745a89d85854f39c3f8fb0a78561bceb364b31a224a1666c8d110e5d8bb853ce72765cc7d93935e598bb24e38cc702be6aae6644eb2ee0eb55464c584eb3465dcd553c639851f20599aa2744c8e13ac2aa3688f1761bcb08c737d3b26651b061532f6a89772d662c9994f1712c236ea695b10662cae8374d74cca7b2226e1554ed5b2ba53c4ec6b94f1f2a8b5a09953c9d8731be544db88327231c1ba9c9c62727d93360cbf))))
(br 112
(k 8 21 0x2aa5e89913a6994f1460a34ecb382caa79332e6c096f33e6395d2723bcd7155021d37564ae8bd2aa68cd71332724ecab9b92fcd330616128c28d4f10e59c6889d1b27daee38c1a638c35c7d8ef13a5dab21ca2ec9c8b528c28c20439976394b29332fd932942fc3441b2a78a31ecdb112294a98564bb04e942a785bcc39b69b8893bc7195556c04cd8b294bf26ea982b25e93613b31c4096726604d9ae59d6f2729b96a344db06b2ca26e7180f2169612945e88735c1024dc4e49b9c635c638eb8831ae7d4ad9331eca51a25f8db2ec07e2dcbf0ba0bf102b29773a42fc4ea7236c594b897702dc5e997326d2ac610e2dc2289f1d213e31c6d892b7ab2615371594ecd33742a61f44e96737450828c6da9e21c9d9a238ceb)
(br 157
(br 72
(k 7 14 0x758dd2aa28c5b92a14f5bcbc95b0ad97713a374598eb36495146ba8e50ef1a62dc468e50da96f4dccb86e8d316e778a335d5902ccb51b228cd707c9512ee2cccb96a3645b97934c55577604cc95913a364bc951179534b78dd31ce90d918e1a61ba639792b60c75e4c195b2de4dcbd5dcdb)
(br 117
(k 7 15 0x2246b2b66a8e51b202757554c13a519aa688d914a374bb0c699735c5d8db1023e46c99912a28411ec69973063644a9f65a8ba83488d176b08f902299139658ccb94a2c2544be97512a674aa8dd1a40f9aa15b1aa5443f9463745b8d908f294be9513546e89916a6043f959254698d754cb3)
(br 147
(k 7 15 0x21c5b8a98d514a5f8a897932e1f45b9d229a65cdd05e8b556c5f8c71ba534db11e0a31ba62c4d84e9a65f8c729a66c28c699d26f86d9575bc6a98b2aa634cb8ab34c478d906895636cbd0ab2ee22c4d9a305293a6997e0a99a23646f97d2546980f24eb165f45597e36cbb3bc5346a8f91a22fc2a6c88db1c4354dd0b797d5646d8d53bcd7)
(k 8 17 0x15b54cb98dd34431cb787b2e658cdf2ee29a2fc3f8b31267d83a631cb097e3a45196f5dca89592a62ec54c55816accaa2748a315914654d6f3e4d302fd5b18e374634ada9a53d7736c2b2c58d91750b196e688bb17a24c6c956050adeac8a32aa2a6354bf34c34c6396130a3642dc598b09532d658caa9aa2f46c98560c254c88d929a34cacb2e7d94a177534cd8d505554cb087c8891aa176584cd8d55d46d953031cda9795dccd96153423d591aa2b2a9b223882de5595626ce798d0ca5d4f929aac9852ee3540532a65e8b52ace91b67786345bcb19f2ac98519b534a983e5593426145f8d90d53a5514dc564638651b61a636d6f1aa07b31d97374d7))))
(br 147
(k 8 18 0xa32c624c5e9ae60c6c8b7055af22846a97d05e48d2acbe8e917e354db56c738c70c71aa0deacac59af060d8b2545f8d154cd19766e81c4d716a3441de35d6516a664c197910e68ca88d52ecf90d918305195f1b2b29552ba35d5310624cbb0d72d4be9d632634c5089b122051abed18d304d9513a46bac66381f435db52143a96733a1b631ccb8911ae9281521c4408c730a24595214748748912542c664d5912235cd0a4a5e9755f406994a6a4a905d97e6eb2231cba95b33e3a41d2c2aa2a985fccb9912ca66ca995215b2a6549762b61fc429535946397d2f655cdf952674508e92fc17d545531b6564bd38d4d05bd9154cb289529e1aa254bf9672ca31caf95d2a60a325c6a9533bc73aee2ca59c31ca997e332778a996538d4d0c1aa63544397f2ae688b51b236cbb0be20c698b72fa7585d583035a264d3594bf55c5e8c7302059dad5d49517e03f8e33065fb1659d6554c54d4d37539)
(br 117
(k 8 18 0x37e698b72b62eca99950b338cbe8254fb0dd35c6c825c2748f0fe27c69cbf89b346f39a52feba9931aea99a224c52854c479a22945b8d913e35c499f61a2354ce8d71b66e9761652a26b86b9f65a80a5725932ae688284529aa132052a4ab2aa65541bc218850826a9a2518d91ba17530628cbe89d2ec1b22eca50c1975784584478bb364a88d26a92a0d910258c47ac21950a3284428b51a4d536cb353c3166a8d918b054d813446c98b1b62655f32206e92aa9a9e55cbb2ce3065446a9991025a860c718851766a8b50916d44c8d11772fa5344c953644354dd2cd39)
(br 107
(br 167
(k 8 14 0x28d991f224c44aea112748bb97d36c5d41b2558731aa2adcd2ea574ce94ac98d7b4654cc494636c54cb35dc5e4ac95d32a6754d0bd0bd96f2ac6a99d11e548e53e5910b29465bcc099712655ab22f4bd85aaee0ab664bc97d17a54d4d0ab1bc4289b2ee548d11fa354ba9f27783e59318e5dc6d8bc9652cc3a46dac654d370665932c6cb834663aee64c5e80a32a4ab1aac9976364a516e0a91761cc3f86564c5b94d2cca8a4a16a01947b2d463aca598d5031ca51362cc6d9223545f8d92ecdd)
(k 8 20 0x34a2d4c29632941322f45587f126c99bb2cc7c8519651f262c748584bb95d30a528b52ee1fc4999b1b22ecd4b2640edd8b72cc0e6598bb17a7cb223885d8d92c62642dc5e8b334c639ba5440a3295a30baaee3745f9a5166a99514e492834a5dcd09d21f2a899358c5d85a8d115258ca98bb0cfb3a7f4b9843ade5285496f2ea17e2f4a518e1a62d4b31b6bb82de5282d4991b5ad0b3176114449532e6b884c89126654cbd3740b72a46b17a624326549663746881a2318bd14a5ad951121745f869cb717eb285b8bf156729a67cab24e5370e90d395f3925d4c705a95561d53594be8c89753462846e9f239c0735956117a65c598b9879d912c2b198e1325ccbc98514a6fcba9712c21a62cd654dca9aee1ba1912f2638c6a6e585771372ea284f95654d))
(k 7 18 0xb2c59760c71a21ba345752ce4381ac5d8c1b766395732616564cba951354b392a5982ea4489564caf95b2ee2842a44b8a32ad931363e4ad89d2ea688931ce2f46e8d902ba2cb166e9c12aa2845197677806459d0caf2b26c1ac25541840feb223592a54a1133216a2a44a9deb282ca5b87364c5986cc599555dcc73445e831c1aaf29ad2ba8542497f5d4778d117a59c95364fb))))))))
(br 153
(br 154
(k 0 0 0x0)
(br 174
(k 0 0 0x0)
(br 124
(k 8 18 0x16e674d309a6e8ad14a0a9063775a73220c12b56514a6b8594dd16a0b51e4389691422a4608bd1726d425c55873334df2747281866f8ad0af1beda8a52d43742d4569d2b28658c32de21c508ad14a0ad0fa2bc208911421a84f0d2294d739489074b225c4b28a11662245c804e96ec5a6e67cb396f37416e579d2ac8bb0dd30cc497d34664cb89bb1d29b864c4796b3a2c89372e26f57705596f1a32fab2b2219a9b96758c5c82fac8989594bb86133a5d4e48b95641baac9a12ec1ca3556537a2e45942f4e51725d559224d70c30598ab24c5d8b935c4a8598c358c5942ccb38d33d2594ad93a172448bb564e754c112b386b8b30df34e35cd2ae22b437cce8ad2f25fc498e560c54c6a9d2b18cb1761a532ab39b50bd1ae1967289d2cabe86056754c30cb28ad14a1ca294d71720e91366f93a19533a5ccd724d3756551)
(k 6 15 0x2fe23c5b83b0f625c598bd0ba8dd0f273ac628c1aab69630521c45e912364a518216630cdd1760c121ce735c2e659967059cdf2cc5d85c8c114ac09ae1b660c59c4d8d737c56ac6a895b))))
(br 113
(br 127
(br 166
(k 7 16 0x5e4a8b5a6fc549be5e8690f6594af9531d62f2c29952549a8bb32e644c684f89d3a46d8a9083c7b54460935294ba9b21672c66188717a0bf20cba93e0953646f8b30db305653745ec5ac9bba25fc2547f4da9852ba2ec939a92b2ba97124a685ad37e57ccd)
(k 8 18 0xc48304cd5e4b096531a0b31722f4c119a6e81b2708971522cc6194a2fe6bcde96d354304dd0a5146708670de5846c8fe3746197f17e025c532ec608dd17e19d9318d8354cbd8254a5059b4217e58cb38db5a4d52b20cba4a355693a5510c19671d657ca50d6ad22e4598eb2be6a86c8cd3d66d419ac29552fed1819ac28d5152528518bb2fe2a4c16e46e8d499f31619c4797f39e6a8de13733414a2f5a1614da9551e50cd1c2da9553545918b2fe1944a88f0896f43165d8a530a67cc08753342ec684da89d28ce1214604ce8892ce17ebf9bac182ecd91462a4598c324e1ad26e59da924e6a9810bf9862cc2ccc13756554c0b36845c9950af96760ceb2da6aaa29c828c4f94a2be234e59af2de2c669c5d9a52d25bcd794636c5b4b2ace6a8bf4d460c6d9671d61832ea5d9671d6594609aa63531))
(k 8 16 0xa502ea938b96bcb18fa1652fccba6236cdd146a686d857d5517e2e25a4c895f55c322938e154cd507096d2fcaf99d32e5bc6d9ba9c983060836d632de3858335a395553222fcbf82fc508ab2c6c596d163634b7aae9a8d78bd96310e36c58d5930c9c8509610d65ecb18d92727094d4dc5b45c9672d661458c759c218638458c5b4b19d66a8618b90b19755a45c8b398b11e644eb3558d55c66815d1865e8a558cd90ba96b18eac99aa68335791723a4b196514a9896f0a6af254cc18e132a0b92ae7099b186364668bf3846c8cd2ea6446b8ab0b91823358154ca694a5446d82deb29890c110e2fc4a8d7172b5aaa19a5e4294b288f0c317623c669d65ad6d1792ca98aae0950be7589f32220c5c8d754cd54e4fb))
(br 108
(br 127
(br 168
(k 7 16 0x32db9342758c10b231c2d4fb1fa5e429a5c9370c2ac2654b92fea693729e3042c86f255672d20d554cbf01f4b515e2f4b91fa2fc5589705c96a2ac549bf12e1d4cd9651aa5b4b49f66d80ab58c378cb32a54d4d1d65a9691aa244e9)
(br 166
(k 7 15 0xcd1b63ec6b8bf326c2824c61af664c30ce195d3265cd851ad5d4950cd15a29e654b39f69a8608c312627c5d9974c43f86b1f60af27ceb993156b397915a4a8d196b16e32cc98bb1563f4bf0638c33ec6f8eb36c64ca985598e35c5b8eb0fe1732a6ec8ab2c62ba1c96a1962244089112a31cdd3a565)
(br 198
(k 0 0 0x0)
(br 167
(k 8 15 0x1f626a644b397524c7e89aac605faee7d8fd1ae6185ad392ce58c35a0832fc5e47499d25c5b9aa2ce9ab26b08685a52ee36c6e9672721d62245299d1ba59d935b43ecbc8e91933326b4b58bbb921d69cb4e18e3ec4e8bb1bc3045a8fd19a295c15d4131654bc98907316a6d432d9369c32c6d8de225771761d2374ba86f112a982f664cfb5dc5b8bb1b612a624b38db3ac59cdd4d55d60c0bb13ea99f6374658db0cd1b62ea5b58313e0e932c5d4db5dc3ed532c60db3853524c31c6d9c30baa625e4ae9532d2749631fa3747318e2d4ba89f1562ec529693ec658fd1ba59c835bc2ac2f2ba9930c34c43eaea684dd15659c4d4bb8339d31021ec6098e5acfb2547e8e102ecad16a7096701999111c30c49bd65b4fb1fa2acbf05f95a12e304fd1aa254619631560972d4618c111e2ac58c6095a7d8eb36c32c6d832c4c4759b6c18e62ac2d46b8c70cb1122444a8ad374933a565)
(k 6 14 0x5c89f2ce3a4fb07596e2fc4198b18e3ec2ecb38fd1d29b95d061b822ec5e8304fb1ba64c568bd2547087d8dd16e5fa72c19936a46e9a115a1ba59cbf30a17e9b8792c65b4c88e959553)))))
(br 126
(k 8 21 0x1272c60c33262b4bc89f15e35ced9ce3ed4f2a25bc35d3715b26e5bc1665e4639a539c7d8cb16f15e9d8c35d41ce2f4778cb2c2c996f392394778bd352654a89391965297924e18261a9e1be1615446e98b2a6394c30a99511822e4b196f3267d95b1ca2ec658ef3553b60c950bb98b35c5d8b930656c32c59830c5c951254b285dcc3354fb53c5e4c98b30950c35954d30618e53c6a9834e5272fc07364d610910f624c479372cc639510ad8e6b180b373d7729a6ac5d9632a2a79861755dcca95131239416623cb1ab6344a68fb31615c699892bc544ba98534258cc598d182534638d130d3b06a9662d63046382cd611aa30c63acaa78ab1610aa31d4d49cdb)
(br 125
(br 168
(k 6 11 0x1833aca68bd1d235c5f83056b166a788f5a4c28eb16a2a45996b09516a354bf16b1aa6d8b494d30a1f47596f3a53b)
(br 188
(k 7 12 0x6a9652ce5bc30a2f4b799a3a4b08ad0254c31a62cdab2de6aa76ab85592518e59c7589517aa6815e6458b0bb31cc30c99566d8b31631262ccb299309519a5595a27c0c725d771821935a4c18931762cd9529a4d4bd0730b697a5984e89f06b17647b524e49a92a2ccc30b313e58c13e4a986758ef3554f)
(k 8 18 0x1aa5f8ef0254a51222e4430ae2fc5998e4e4b69693be6bcdd97f0b53344b9a12e64787f3ac952c22fcc34ecb3aa61a15ecc98db05fb266f4d08c769c16664d6317e6d45daa60b91d62ec70b2630c52ac265414a2fc5d8b531658c9a9992c2619930669392745a86d1121d23bceb1820b31123bc95294d55d42f45f82fc59b262c2bdaee1862f4c58eb4d55d53c04a8cd31c6baa69d8e12ce34c6d9610971761ae3345c8951764986d8d51c2294778bb126c196302ad7564cb497716931d5353d6f29a18d2fcba9832ba31c5d455a6a3a46d9952c635c9885dcb198636c2953153417e2ed6112a30c195350ab0af36cbf96d1d2254598eb2b415660c951ae2b4778e1294306638d28bb2d258c5998664c778e10bb3acd553d65)))
(k 8 19 0xb7a9e5449b9790a93545c82c2c291a2946e8a988d2f4b28e71725d8176b29792ee60d8b2762d4499af02944d0ce67c5aa9e1563045a8bb4eca6a620a997656cbb9972f2354c915e75aea1925e44a8831024dc126b495b29a674358b90834c4ab0ba9223845799617a2e4a98932ca6997e2b612a304b18b724aa794d2a20e6a795124a6542a8ab29a11d790ca3843e8b91831562bcc58a894d58c8f2b4544c59af1a624c6585856533660c329392765dc24ca69729896a04aa76b18262ad98b4ec60d4f272398831a66a9b6055a76594bb96312e254e524a27c6e8d31ce36c2b654d932a22a41655343d95b2ac65a9e0b0ac6ad98b10632c69a6257815e9d94d36d270a698516f29a989565dc6e84687b2a65e8e735c1512d4a99aa09d0b189f2d53158412e62dd107d10223448b525755304eab625ca89632be5cca99aa5b8d13ace9))))
(br 168
(k 7 15 0x1662be1bd3927672c37cf59252cc65b06758d717e1a153cfb26e56c7386b83246a8f09462b4c68873ac2d45e8c337c2aa2f49396f2ca30c6a92aa7b0629a39c568d72ca304d28a52de54c60c618d316654c294d74ed593e41f26b8ff032c599fe3bc619be172354e760c53cb69830b339215c348ad1de9d86b9373fc698c336cfd)
(br 173
(k 8 21 0x9b826c5ca9e519550c917a555530a9926594938eb0acac25349d89f2de989ba1952de165584b797d4c54f1b509f2fa54cda97e36caaa762ca29ee08ac8a36bd373840989725a8b32ca0b915a668bd1bebe861d7554d4d01b95f45b99960c8f15e19123c5baa627ceb156166564608cb19a5e4559ce5bc5f4558a12de54cef53c16d2aa5e4b896936e374599aa6f95919a5bc49953098ae22e2262cc98f0bf95560cc8865aea2bc4fb6a6a9590b335e5545097f16d2aa68aa67585545f8dd54c659991be77a767c868cd99be54c738db054ce09a277864cb313a5e4182374893b61549539c3542da6a9a32d65793736c47a9e05c8cb1365bca337c112c19de28c298df11e6ccf28332cc2cd8d29a1a47786d182284568dd392684db4ecfd)
(br 126
(k 7 12 0x3746b8c72fe2d47f8d11f6a78c0a6e1be0aaad2688f91965b4ef28c1ba778d519623cf91523ed4f0e19661f235463aa632d271fe5f8619812da4dc1db5846b8ff64c64c64ca3452705830d10d53045a94d18b375a353cdb)
(br 124
(k 6 12 0xa98dd182a686e8d11323045a8c98c0b4e30c2a8d117d62cc0b4e60cbc8b30dd225753b64a83546089b35c62c6b89f1966e97e1960c316e5688713e2ccd100b2f393ac5814aa9b16738c31ae32cdd5654f)
(k 8 17 0x29eac8a30baaae10613a2cc1e5351824a96153cbd9aa29e5bc1825b4d08c353d9124a17f53cc582b56930a30498b226b49297e1311825a44c4758a52fe304b6902a7ab27094d0bea9e65c5f9832da2625a8186559461ae30c4b8af1d657cdb272568a984dda714f2724dcb692714f27255c8903e8eb14a60d4f5658b1614c49505bd8334664cb08b553caf9b62fcdd052a9e4dcbd8a7997262326ac95f1532be4c43264e96f26ea7b06519390a50c996953c17aa64c45a49c96116a5646e97b4dcbf04c46e9023054f2ba4e4db384ef0224cca9e758db152112a98bf0c88e221d4f1be2749b94661cbf97b024cb59026b44c4d29a71d6304db13aa7b2657c14aaa98e4949b8c1142564568df28c14a30555193182a797e1cd316a795d26a7db060c98b553c2fe3189b4dcbf1d6a99c2534ff)))))))))))))

def case_4_0_2_0_1 : List (Nat × Bool) := [(128, false), (129, false), (130, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (148, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_2_0_1_closed :
    ClosedState 279 (0x60660000000000000000000000000000000000, 0x400000000000000000000000000000001099c700000000000000000000000000000000) :=
(br 120
(br 168
(k 8 18 0x64815ec196b73c429610344c95e4c5971312cf89b39ca9836c7394a0c91b61fc598bd3447a9d66f84f8f52f23cc61813a4d98b17a584d111a0da0c113630ca71a262d7b0af3acf539c508a30e13bd5f06b56b35c6543246b8ce8a31de52af22f4d11ee624192344709ce32c7b9eaab8af8f72ae5ec798c353c1c136a6a4e6991132554d18c32da5fce767d4b19f0cb67cc18a7386a98bb32e7b8eb2f635cb58e70e71530d117a739ef1ee3f85fd5306d9791dac19ce3746b9d60cb3b4a32f6b38c3026c708b317e29c798ed3acdf36e5ec498c3195382664312ca9791da3f817e569be29c499832fa5e406b324ad17a688ed1c2758c339c5dabe34e1737acdb8e11e630cbd85bcc30b225468b5eb58bf1632ce316b58bc8bf9c13243088d1c2af9ce2ec779530bcab2654f755d31)
(br 172
(k 8 18 0x1de55c768c30619525dc7685d4a92c25b43a46f55d13e74cc68ed57ce71b355cbbada684df9af1da324f752cb396b2f2604bd837d671a66cccd8a317e2ac61814ec49be59cc18bf071af660c6c9a52c62fce730228d5f4cc36c699771de3dc1ceafac205c9be39d5f5541be2bc608d31792aa2ac578ad182af9ce2c4d98649ee3bcf55340af92ec698f2a65b5a71e61fc6c8aface0b7b225d55531e3a4bc9de32cbd95702fca13545e9551ea2e4748ed1c6324b597b3dd4f)
(br 152
(k 8 20 0x55c73ad63bc30a6043b9d733a294cc8c33664f9c736e3bc558e28429611dae09ceaf81dae0ac25bc5e9a734a65cc095519718627cb09c92ce2ce3a4649a730e36461b7eaf8be8a105dcdb3446fac21873025dcbd5541325e97d172384748ba354cd9552c258cb69833025f4cc9c31d66daba77837c4089f14a5f45397e0992fc568e911667c488df354469551da32c649eea99750ad8bb14e558325892da32e63c7098759c618bf1a61c10bd3644f84f8bd2fa3fb6255c364cc97d5b4769bf0688d33a4cc8ed31233adfac21d22a55d57ce72a61361962ac5c8bb5dc374768cb192a99eea5979)
(br 176
(br 167
(k 7 18 0x2bc70abe5b409994aaf96b2de618e134c768cb0f30d31c25bc14acc8e92f2c68da2be1b357c70b0e34cd89b3342c69b134614c5d8e140e66d371fc5f53337cbb97b1561551c21ada9112264dc9991d25e4be9de16b3745f8a52fa38c6597b0342b6aa65f4bf2f638c749793ccf7)
(k 8 20 0x63cb68152c4ae226c698344e90e31a26645eb0e17d3a4c499931adfabe384e72a65bc312b89530ed3846b89b3dc56cb19c93325acc4807f3126f95d3844d97b2e4508ad1a2b38c30df1a22fc798c30bc9a22b4d896b1327b44698939ca5abea68738b314275cd986f812ca90bf1523a45eabe738a30db13e55c739deaa97d2fe5dd33039c578b134230d9f2de3744c9522fc5ecb79a60a53363a4c31ba2c4b58ed1332ea6045e99b37cbd8eb1ceaf8674c298d2dac7833e63db32f673abe2e55717b63c998bb12625c5398317e2bcc32e659cc49770998ea38cb398131a344db0c78c11962f4e7af6384c49ce1862f4384e30c31c26f97b1d61a22b4e757d4d06259f366b8838469ae27389b52d37))
(br 184
(k 8 21 0x1791791a2b38a103bd79344c48bc8c11ee7a8ad55c5b4ae8d136634476952684dc8d931e384be88d1362b4304688d917a554568ed59c698674b38ad182264d11ea6255f39cb783d5892da7ba961890c337c518bd2de5ec69855cdb14235cc19de18955caf9ceaaa660b68ad30c4a9851ba624d71d61ba2345699712a344bc9b626caf86b83524f97b1da30d792ce634309a2384c499d0db1a27a9ce0c317e57ca92f2057c496cc8f1be6c86f8eb13a5b4d083058935227c598b137e34c5e9a1704bc8c25dc14a5ddd71772de3dced1b63b830c7bad626cbb946aa8704b58db1aa65d79067d7b6655511a384c4832e73bae6246d88d3727aa9a05756d2aad088913263c709890ad31e2fc68b7e7396f52d37)
(k 8 22 0xc9152364529570de2855f34626cd08ef1b660c0b5ada689ce35c7b8db3122e45dc2ee4f8bf69ce099b2f65b464c718db37e5dcb6b0606b4b9274c31b224cb68eb1c139c172364739be7697757d554dcbe830ed9abe65cd08ed2ae5ec7982fcef1ee32c6f837c689c634cd497d30c4a8f35b4648af867cc399b1daaf9be684558f31ee5dc77aaaa781b3234ae9be5ec548a74dc2aec78d335cc315e5dc558f71de0f896b1be32cc88eaf596719238cdb2e4ce8a11e635418660ccba6e37c558ef2ee2ce6d8648d71327381de268df7041c8649d118622c3e8652e4ce8738c30c91b63bca78c37044b1371de5194a0d730c49808e35c6194a26835156264329ce728bd84f8ce9ce28c508c3156af94f14f2ee779aa68877855cc788b30c37c659a1344e49771890a967446838d5f152ad992738a13d54d))))))
(br 131
(br 168
(br 152
(k 8 20 0x57c59ceb5fcd59953ce33c5a8ab36267c2fe4cad652c58cce8631823ad7d07f1a6334be8a51522feb08b72d652d5f39c5c96f1831835bcd88b72f60f2b722c8b709d5855f2ae778be99f2f23440cb3245397933e345a70ca7385c8c90db3044c97f1a21925fce599a16a72cbf9b11ce30c649beb5858c669c133259c759735fc558778cf5bc5db0605a81532e18c3e8cd2c2304b933c588e70608cd16267c9f1ce30cdf1d60b939a555ad0738df6b4810713026742ec6197f15c6f8b9254c90b916116230cbb09216629ceb18268abe768f7)
(k 8 19 0x4ab126046fabe68c588c719655c2ce30cb9837d8137230cc49a92de2859d374a58db29a554a4813e738299b625455ace34c30c09b25ccf94e2d4d306d12a758bb57c34e72cc19951ceb58086538c32d4794d31d6214588bb57d492fe3747681a6af97f39c558cb1ba68d4b3d4c90f517e2fe04996a648a9122152b88992ce2ad5f39c658c71ae09736c5e4eb3b235c55873cb08995e467d7b3165c4a59ce0e75e5573662fc678ef09f19d2c22dcc594b39c5c8b09793bcb58c301fcb734c4f8ef1ce30c5d8df2967aabea682f2ca9ce5bc518cf02849f3ac618e7296afa9206fc4995b27d5f324b89971792963240a516abc8c9674608ad59cb094919e0493026482d5a730224475892ce8cd13a0cf67d612babc81ad9d5255f39c5c96f059c9f334e49a91d628c648bb0758c35e45d8cf38a3045c96157ced02ac699b6b788916e26436267c5a8d332abc85ba9237c75abe6a4ef4d4d1))
(br 164
(br 108
(br 175
(k 7 18 0x52dad32e56cc688b36663d8709e2cc73c7a98f5e4eb1761972b666cc78d161cef2d611a3543a4608b30b11823461131a37cf517e618e51951de132748c116e3245a8c31be6784c8b50408d131a7a98622c398b88bd1a21c43f8649736f4eb1872de16e33c5e9951a22d58d3bc930b88779b12b25e4488fa2e2688e9634668112e9af233ccb95930639263456ae22049b0c28ad1927159d1872e2988e952ce7)
(k 8 16 0x698b196f2d26c4ab9b62f25bcdb58caa9bf36655ccd9de3aca595b1631ae6bc478df32e5a4bd8634bcab668c6f98763c32e4497b17b346c78a755ccd8ab95534e58ccd94b4dce70e703bd936541d4c697e2ec588cd32e6db0e285632e62da3947785f98919e6fcd19b6b78bd86c4e2985196bdad219a39c498a158d3760c18664d5b05c57933c5e89b1620de26cc48df2da61ade52c18636d8f55d5906191a34ce59a7132354578df19a0d315e3125a56f18337cc30b898318e2c48f1be6d9ea19534e3e9ca2f434cb68df0df2ae4d87533e16d55c6f98f3065eda339d6b))
(br 116
(br 175
(k 8 19 0x698bb32e186324c11de3acae97916130e3bcae8b123428c5c89d1de354728eb0eb0d317661c688a31522b4ae88d2f2354c31de0c12f2d895d126679430099e2ecc38d52c65a4b996f13265c778eb2ba5ac468344c332e2e4778d51ca3ac8b0d519e3abd609138227cc19ce3ac5d8d519e2c26e4c18bb19e1769a98637ccd0871be67c6185d8ef1be33c2e66786f10e37da711c0ea6186895d33cc1af61162ec6f87f1de33c21c6f99f69c0cd30c6f98d23c778d50de1fc67ba618633d7b1747583443e8992aecf88b1763ac3f8ef061892334df27dbf)
(k 8 17 0x5bca92b60b784656cc319e63c75af61ce2bc639de1661fc728f716f2f64d8db1562ae584638f71831362cc63af60b795626da31ee63c428b118ecb9521695bce58b7a6e31cd35ac518ad8bdad633c11668d8d2ba60c4d96b1522ba31e618712b622d7b5bc156b586e5bf63d575640c161c698af0dec78ab13e16963ce72e665c62460c6189937cd39863347b8d3142244c98d539669c73b1eb58cf2960c7b066e4c334e1be344db04cb1e3246d8d115669ca599eb78bd9b311626473833cce9875ec6f8db2d25cd6134e18e72cdf98734e0fe6f96f156b594b4dd35))
(br 104
(br 119
(k 7 16 0x75d9757de529a57cfd97337e73cb7824a6a55c26aaf9632ba55cc39426e463b5e0755df57cb199e2c655cdb19519e394bd8a91a67386c4b79871aa31a5c469a6aaf9572c650875d8713e39ced8ab1ca28c67831ca9102ca819e5a8cd57c728af8db29a285576c46b6743062e94d1aa22c499bf18f37ec68a11bf1422ac678b71bc6399b04b96a17233db319a63d5f06a96f19e2e55f1b69aaf2066ac6c186a8b731e71437e6a8b76e467abe31d31)
(k 8 18 0x5e8c91464f8b319a2855f35634c57c142af97b0bdac2654bc8a72ba548b79422cc53abe1acb997919235ca5a6a678711a6728c316e31a2e25ec3589d30624d8f05496d4dc07d24dbf26237c3d8c357ccf2ae61c0d2569e519a52c368c91bf306574604b196b306af9570c09712b59d1f455cbd8c968ca91a62dc534b896b1a60d4358de57c9a98d326bc80af27c5489d56d8f29655c679ae34673cdc98d16e52c699832be98b2a5e4c197e1ac988df19a35c4b88b196324538d30af95b4d4a69832d634cab0458fa2242acd714e2be98952729ce1bf30e574b58c72965b8b116b2e2694c696f64c15f16e37932069abe5b8758df186dfa9abc84f87f1262aca59a92ae5bc458c32ccf5))
(k 8 19 0x15f156d89a116e36c7380c09796c435285cd36a6144885c85acab19e5eca129c6f9ca2d461817d6b02657930e254b58c318e5b9a3326c08b50af9d636cb13527a814e738db0db1ce29c6395f5ac6785f867abeae8af8a739c588bd19e2e47f1ae2cc448c737ce513e2dc5a8c302dd5f2de63c5bc5b99b31e704d58a7176618df34c498b11ca32c55c5594b2be1832be6e5c10d66344f8e56bc164e49a12b655ca5aaa5ace73d4c10b70c189357c6d8d32c457839a258e204d9872d2af8af29c6b8cb0ad33ca91950d333ab4959324e72de2e41b526c37bf661c2becd8cd2b222cda89979460cabb9e2de61cab82045296a2dc268cd1beaf97231cef1833dc2c6bc97b2ba60ca599f32e654c386f869b12156b69b32f6b5817222cd519a304589563246f8ca8c93aa334588df31e678575c52f26ccc796b1be07333e34cb494e649ceaf9ca30d31))))
(k 8 19 0x4e98d33a33c6e8b13323945d8d357cb1ac22e664410299e39ca92ae35c4c8678e74d4af9d276ab22d4caa960870c357c4c9a91ce624244c0864af606bd7b60c6798622c6fb66aa99519f0ed2d631c61c1e2bcb58a3624a91be36c5acd3076af624cb59d7312604335991d628d5f0bb1ee3ac638db55ca5935584e94dc0d3574e92e2394768574cf31258c64864987312748b516e30e7b85c4668c116a3643b88b1a25b99f2ba65ced5dc2ac65432eae9613a45a85f4d296334e67db52e2674b78be99d5843a4ccb2e7696d33cc3abe0d15b4d48873fa3a4ae9a52c65d416e68cd12ba3b4c59870b71a633da72ae0bf61db35c46495916d2fe6ecb19970aeada554ac9631da67aee18b2feb89b11d2324c48769712fa55d590e8b3ab085497d3123946c4c4aea6fc7682ac69b7658d5d65c6c432a5b8cf3125f56d37e30eb08ed1772feac814e6a952344be8609d2aeb6aaf9ce9894d)))
(br 123
(br 152
(br 169
(br 179
(k 6 12 0x2b4832a4d55b4d49c131a5f4b29510b72fa7096a3a41c23948f2de5fccbb0e38a384d38cb33e5fcdf0cbaca5f4aa9710668b92642c5d91762dd512c23a4199584e9384ed)
(br 171
(k 7 14 0x314372b29693566d4e132e6acb08ab2ca498a532e36a5b9de18a5b477832a419522e464959354a715e6342a42dc32a54ada5fcac9aa544c68c505c88116e5b5c11690b76a4649527096a1ca16d2a4c38ef16e65cd50585872e6684930cb9de5b9c2ae85b97f0dd0fe708d50b8976354bf9593bced)
(br 191
(k 7 22 0xb2b4a638ef1aa294628972c273cd98cb2da3bc669521fc4699f3fa204e09b131a544629871920a933c5dc6eb2a61ce112a5a8e50f30cc98a2745696d0870e2274509526a8628ef196748cd8bf30e1b12a24c8e93aabe9c2ae81ba2fc7f2a2588c916a334748d50b313e2d4678c9384779be0991d2678df1062c464819e648cd2cc52819eae9a5664649c92e5511de61ced)
(k 8 17 0x3848f1612b2694b684763ccb8156cb98318a25d6931a25416d6c49d32e6ed5d0e53b4cf0cf014dbb34e72dcf366559a30ab6ccd097d31e24ce11ca21cd28a714a33e634539c93b46ab0e1c533a73d8734627c6a86ccd28a71aac3831ce11bf30e6a9df57476956eb9de1991926a4aa9492d4598649551de354ed17e37c374b899d292394564ed14ec68ca8df3460b1384a8b7210e24c35467abadd87746f97d17e2e4a89dee2ad20ef5dcc28bf0ef17e29ca330e634458df0a91da0c92d4768e93841c25a8df1da77b3a10e2faae89302e4ef33c599511be76b761a5314599db37e574ca8ed02a55b2926a8e519a37c769de545c57556f))))
(k 8 17 0xaeb065e4b88df0d519a61c564658cd39c5a8b91923a5570342cd8c95bc6f96716e55ce114e5e4ac866d6f2ae2dcb38659ce76aa25dc2ba3b55932e5d4b882b2ea96ab787699563c638ad99b31a2dc658c72ba5fc1d232e5b4c70d51ae3145296aae8c78a52de5c4ac98d1ca7699ebb8578a717e33cba86798f15e61c6e9c314e2ba7295216e132574bf187374648e33842eeae98f2b23b4e939c33c7689111661c0a8b7ebe8a588d018e52b263aba70c7698d5fc53813ad793e63c17f61c9914e3b57115d565573cd4b))
(br 116
(br 164
(k 7 16 0x1af5eccb99f15e6240fad78e730e2accfb42b596105a4c2ad662aa63bc5ac5eccb9891262ac9a992584dc8bc99e02395661d6b2c22643787d19e306624b0aba79ade064b5e25d7b2de0c5156584f319225d6b1de18730ab48c69875bcb0aa6a782a4c08c71624f94f1be284cb8933243f9610d798f60c6f9613ae72cca8ab39cc8ad607393e13ce59a73122acb0ad6634c394b4d537)
(br 172
(k 7 17 0xa9244ed31a69418e152314508c918a26458b663b45b2c20c79a5284589523b46f17525ccf5ec5582ee559aa3223942b45598f1cab08bb97f32663c2e4d899135a72c368e566ca118a679dea78768342588a91022457f1567446f9672c25bd532f29a981)
(br 180
(k 8 18 0xb0b661c226455ad661d5730637c678628cf9a30ae63809312cef18a6a8478c92ce0abb66d198e3bce15dce08156ddb3a10e6487511a584ca8c381f4bb18e0fa264d99771727795637ce154cbd89b9d73ce64c63c498c912acd8971562c4b787797b19d24450b42594b799731a5842acb788d3859b5f416f154c69561a11844c92e10e0cdb52644e1274bc8c90c79d75ec2a4649c25e477b4237aee0ab31e709752de1bc31e5f4e092630a5dc6f3bd5333c08d5ec13a16c4786f68c438b33845795531c32e548b109624cbb99e11a2ac459871220ab22c4c97d2ee38c81314f353c614b39613829a981)
(k 8 18 0x1da2fe63c678799da7089b04707695275cdd98f33cbe9c330e0c724c1bc574ed19a6782a45898e7996b193152638b330a4e8cd2d65bc5c98d2ac2ac54c5dccf6cc4397b1e66e8df3840a99321bcc719a708ad31e66d933ba5fcae97512e5bcbd8264bc98f24cbe8ed0bdb362acc98debb8cd8972ee2ec55aa6678df15e77a9e60c554594b5b1261cae94f0594cf39e5ecae8bb53c4189f30639cab9c29b85d8c72d63cc5989f15e32c67867aba37d35))))
(br 112
(br 168
(k 7 18 0x2cc644b08ed19e6e8c503345e9e633ca98c937462ade0f531c5f49a8dd2d45c9a11921bd33c4f8f33b4374b68f52c2b7a9637ca68584654e73122acb897327ca98df3d54d142374b78b48df322315352dab385497155c2d23246e942644ca88918a3d45c866c6e8cd18a2a4b717a2e4324ab5ad4f)
(br 180
(k 8 21 0x2c23526442d4aeace2d6ab9ea20f31a5986f34664cd99936744c88915221cb38c72c25bc18e3159d3bc5caee19d6342ae559af614c79612f618a1f4b68372c2037314314f51925846b0284a31521f4dd18a584b95dcb717e35e29a5dc374bb8dec781a1584b33222e4a1177314649852ca0519526645c8c55dcdd66ccf0992fa6c4bb8678d595d2fcb396b2eeb08c90c914262817e1bb0e2c26ac6299f31ac296729a354b79772e433a59d77024dd32ce5c99d3426c417e66c9310eeb9a36ac204354bb96718a518b39761f9ba0c931a314e08a96745c8c729a7aaa62d65f44e85f8e35b4b297704c889614e094d1aa284c51652ee6e9e6a781462eccf93e37c559ea0f518eb58b92da5855730e2d63d4c396d2f66acb794d53d3701beb6adedd9613826c535)
(k 7 14 0x2ba61c872ca2d5652cc2988b1e62f54f26a2fc52d371812ce3bc991c61062fc33c6f88317e30a1853566a5c1634aeaa65dd4f2ae024cb533d4d30a55d3716529a59cbf94f52cb914b26a2ce5c9992fe5bc5cc9952cc197726ec38b3033ca91762654b1021bcad8ef1127696b16b18f59c679b9050aee54d9d53cdd)))
(k 8 18 0xcf5ecd082646f99e29e37d530a739cc516f2d239c6f9c14d42d660c631ca09f155b13149a9832c4ac9992de654c48e71521832840e7306b497931252c8b1be62b426a8b59832de53ca9818a9bad654c5bb022ac5485ece516e589ea362624ce9831ae4d42de9a94f0cf3826d46f94f2aa52c5905bd353b4a7bf255c16f3b4d88ad29656cdaa6a53ddf374a6949013ed796f3d65fccd9c62ad6b0eb1baa9869cce8692b65a8ce916254b499b59cc098b534bf8ed292739eaa8977))))
(br 121
(br 116
(br 119
(k 7 18 0xc715e57d5d1b233476830ebb99b3a656ca98275656ccab10e2344a8ad2a63798e57cc78568c533c055926bb86f2a666c1bdbf31c19b264c733d61033d9b31c62ab2a782ae628a118e264c8af208b326604c518e36d5d2a615931c668c52bea7a922f261c6b8ed15631d35)
(k 8 19 0x19b021d9b304568b13225e4a5aee0d55eca99872ca5dc4f89317d33a0c32ca2cc6f2ee265693840a62b26086b2f2629912c20c293a2a46a8bb99b12627c5894231459ad27095633654cad99f16b2fa194c2b667742fa21d03b42634b589f2b6bd9790c50decb97712633c2289f12a5e4adaf60ab22ce799b186166379c2b49a502acb4b0a654589615ad49234c753c654c38af32e1790c4b5e7ad6b30e54a926b93501b16ecc3584ae86c4c31b2564ae99f4c44fa9618f30c628991523542f66196b32a5544f97915e66861d6b3646f44d4548ab1b26189f2d660a922ba01930caeac265c4f99501b11fd7f63cc32ee575310624c398b31e4696932e5ecca815ee8b125a4d9a622ad6b2c22625ecb496157d4955ce7))
(br 152
(br 171
(k 7 16 0x304bf2be63c668c52ee2be654a717114e3145698656421c4a8a715aae830cc49ba56453aa25e432a54829c55abe2fc2f86f3945ac2f4712b25a432eb584714e69c5a5008af0a25b4acabe629b2a48538ed19a2bc2fd510c31462ccac8af15614e2c4559aa2fc66a926b953065ce557c579952e217129cac8358654b75c4288af18e16eacaf26c84c8af1b63346e85c5870a71c4bb96d2fe63c32e5b9da6caa65441da2dd53384ef)
(k 8 21 0x3b585555872b25b4c79693766c9812ba1323b4ce8d531a2f4e113e16e19714e354679d65a4b296230404195ab297f2d2c39b201dcb7264c10b714eb48cd0b669c14e589d66dccfaa20c1394758cd061de71d6458b33644f9a7524ba8608e51b133e29c9119a05e16c389712b263cd90df21332e6f8c1314468e31ba2a4e114e57466891544bc863c5296b2d2728df0da3ac1ac718608bd0c78e6224c516b31e24c568b738d87296564d9524e71420a7037d0196e314528d533a2f4c19712fe5dd87365532f25641aa334519ca2dc5c46797b19a2f455875ca531e0e9ab66cd019bb264ce96ec39b2a49deaf8d7))
(br 112
(k 8 21 0xa92d46689961c7696f29ea5822c6b9de3b431c99302509b926a37c31636c618df3d45f8d73220cb90e628771665842ccb696510a1aa674a696b314bb811ed88ba32e27c49a9a5f42dcbb89332218d2fa44b82429ea638dd0be9572ee2644e96f31cae95707e84c6c98f33a5dcc8ada16e1bcaf97d1327a94237cc28dd0c7185352284e08892dcb78458990ab17e7294d24c6e822585072aeeb6902629dea783bd5f4d5690d70b09ce2855f35255cb6866c5a4ceafa644f298e594d48dd17d2ae644d4995152594ef53d51)
(br 78
(k 0 0 0x0)
(br 164
(br 96
(k 8 19 0x18a61c0a731e30d87704679b23341165ec548bf3146689719e30ce5053b02634b88c32da1ddc12d6408a91ca27cf50e712e2cc38c528971663f95116e2d437e61c565b10f23f89f2a23125a9ea1c61e4b88b730639c3822dd6d30a8042d6c5ae2c396f364669be28c50abe17b2d66285782399722c5e8c72e26c89517e3346a804f314a715625c2fabe2fce505797139cb98508b5354c38bf19a6b96155c14a174498ad2844687717e3645b866cc88835ec65c6bd7b2c238ca8ad605088d66c4189f16ebda9a54cc730e33418ab78ce8bf10661d6d37d4f)
(k 8 17 0x61c6282716a20ca719e3825a41f5871ca334678264b7019de73fe5b95915e53ae211a0b77a42dd87061b0e15a5a4b72de3346791ab89be30e2f4bd861cb71f4718cf2d267437ec39691bf5ecce95a73abe31c07157c57ae205e15a31e29cb7ad6508893121bf0a163c7f14e5bd7135c30e0b7132685792da555b119a31ca105546b2dc6380c25b8c777cb795f29cc781bcc396e31c548d50c722c559a114e5bd795c4ef55c3bc638cd33a08d19ad0877aae3bcec94b2d254cc68d5684c398e4889919e57c15a5b85e4a71793365a4d1ad654cc398e19b5a4d38c735a6f4d295b2de0c8b66cd8c9956ac85b8af16a1f4668cf1caaf9de5082f6ac99111a5acc72de2bc234df2c54f))
(k 7 17 0xb32842445881cabb98a69cc88cf1751323046296e3365494215b5ec3797f2f25b4ab906638322539022c4639be18a5542f26a952d08813d26b47295f1325d40ad16b12892264e882d4493925a4ba9e91aa19b5e455975704811cad894277a9e35c73935))))))
(br 155
(k 8 19 0xe718333e5bd551be0df1a6618c71565dd4f302065db331c2b9ab31e394e71b22ec63cb59970c32d6638ab2be16a6845b96b0c51cac7997156382af9ce0db60caf96b37d4d2de0712fa30cc79a65bcaf8639bea79c229d690326578e35acd30c108d3a45c8c918a0812bcd31621711a6314c394f3425285bcd918217cb68469c615cb48d35acdf30c658eb16b027ca9754688d331e1d47195e37e534d49be6d80d31c661ae2c796329e37c6486d86f13664c6b37e63cc5a2739e325970429be538931873021c4489b515e65c4f8c931e71ad62aa314618b912a17660842e608d102e8058d34c558c91d60c2b7e65c8112a718a957cb708b02bc8f18ab58a7604b18b516b2e234c548479575ec31aaf8c931e2a41f44e9a3152b8b822d663caf8c785babe31dc12963b8529ca608b59572c60b72645a8a92ba58d951ca29631d8b18331a5b4af98a688b183148115e2a460989156b58df8e357ce939d49)
(br 119
(k 8 18 0x32a5c451953172d385ecb757ccd86ea9e60cb78535953562e43eabc8caae2574c396d39ca98ca8378528b53725c5ad16ad897b12237c579c5174b757c0b95e4bdabea796f524ba97f2ee4cc02adb115abb96e5d46995f53c6d9710c38d118aab95f0c6ae254c569b631cc8983524d9031d572be37cc8a9a06d099364ae94d2fa55c43853553346684c72844f8df057d85177574b7057d7d1167292662a9e0db2d4d09911165746f8c729e60cbf96f544e1)
(br 115
(k 8 25 0x1e762c1925a9591dabfaa218b1793be674e08c132470aa23945e559534c296d2aa4cc26c56cca98b2f21792d5b312aa89871ca52c18d2aa65ca894b2da408a90aa902574548c21871be544812ba294548eee089505f2d637c3a9ca608635bf18b29a63426c7d654d1060986264548d129626c3a8d31be74a921a257c2be5b99f31e3246a4bc8c198b3525c4eb8d2704724ce8eb27d792d2624cd9831993125a4e495e62c13615ee78a92d45394b57c6099206898e1fc9f2be2344896918222c6f9c2a88b5ab2a69873025547485a5813229997559c316b497f13e2bc999a12aa5e4b88d103459512a704ce9710fe23cc4af25ecc5870abea88d998f12a61cad8628cb1a7704af8ab18e0c357ce530414d5e4c5b2a31437eaf9ca688af99511a5a4e952557)
(k 8 18 0x38416e6c86f29a21c4fab26f46885446b14d34e6546c98d2ea1d4a71dd32a65cb694d1a25245fcc897d16e3855156d6b0872d2564a6835a365c75a44596d384e316254c3a416a5b87935260ca9860d692d49f169312b98b713266cb89c25654d1da37416a2ce62ce11865654d1d20c13027195106058d2d6a68b59d7136d89c5069b1a2a254cb51726086b58d1362d4469b23acb496ea4abe5fc11632c699913844b98714a3446c979292a49b110e2344b8953323442ecb12f218d304a890a0c71b2cb88d16a34cc69590c138d6b04198711aa4aa6374b70af8b5982a499d2aa314bc8b48c73a4a882dccf8c75a4b59c261a9e6f957))))))))

def case_4_0_2_1_0 : List (Nat × Bool) := [(128, false), (129, true), (130, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (148, false), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_2_1_0_closed :
    ClosedState 279 (0x40198200000000000000000000000000000000, 0x4000000000000000000000000000000030e64500000000000000000000000000000000) :=
(br 103
(br 163
(br 113
(k 8 18 0x9f12db156c7d8e134e22c4c4cb16b0d532c6689f06a8b313e339f62d615622c9eb3631c7d85189e9963ec9f135172544218591ba634bc93d3545f6cc3ec14a384bdb2ed099b2ce167122385451b4ac85ad674cc5744581a311cd7996254a31312da6684a8a32dab3ad65642ba1726346eaceb58cb38e68d3312c27a6599309896d334aa88b5ac554d5336518b31724f4988cd2ba5645387b60c6bd3317d9f0644d51ba56414611ce799735453b066596719a1ec5584995916229419cab196bd812a4596229c5c8c514a11632c59c67d972da73c4b86f28cd50a3172324e11561226dccd5acff07094660ccf8b29790b1564cb19a2ac06a962254ab0e624cc1b2ebd83145993128c609791ba3945c83d99b1161bb3543d9462c58329a322384bd9b71266680e4509625955956d27)
(k 8 21 0x5e2ce1911ec2bc4a8cd16a22c62ace7f96f5ac0752bcf956c9d80b2b994622cff2deb58d117227cac93b05c89f5155b186708c71560c918d56d451ba5bcb99ca02bcb9276ad97315b0564cccb9671066f9f231c559665ec0af14e5c4dd1aabc8b928a37caa93d0599fe1464f4599aa2ec5387b162c1849d593062c49e8df0ac9be5c8306314e10de6b47e8f928c6e8b924e2c49e9aa0ac93d274a71061467dc648c50951461eda937c2ca554ac946709feb986a93d2b20c1adad89932d64f458a8aad9960c7ace30c9a8f21323146199a27cfb))
(br 147
(k 8 21 0x584708b11a22f46a8e52a25b4759652725e46e8a29553123541c205b744c7aca614b6a8a159515512f2cb9ae60cb9864cc89650594dd3fc559511d65f56b53416b2fcff1c6554c19512fa9c829cb28c5346e799317e066cd5bb253aca4945cad6a28b359c0c52046d4d89ba3e4668e71d60a12ba29429531334b28cb38d4d0e114259cac8bd19a3547e8f91ce2fc354508cd38c1b65f8673262dc588f91d62ea1cc5f53132c738e33243ee5f4f19ce32c5b9665d4c697d35a11c588b9262658c919a06297d29cac946334e11fa2cc738bf028cc5166b28bf162564669c64e8758e35354556c2da0708e5514a8ac2b79552f6cb9791551611f25f45c86e99ad789f028d9b13e564e11cab78354e52fc0f61ccac8ad3f4b356d3b)
(br 153
(k 8 18 0xfd2e4df2c261c5642b4f90a331e3344f9c2394a70d52b2204bf1b6ad80c715eb2895375311722d45e9892da0af4c4bf96f0bf1b69d96556c36c5288b3966586330637c6197d18e36d731764ec5bd5b5653d26a17239c728ab0d718615c6bafe5cce51aa2e4589753020a31723944eae65fce11ceb08384738e517e2cd310b91c26647c8db4ed5b1615653f13d1ce1673542f6b39ca584648b38bf1b63e581045ace1ca6d8b12fe3e57735c2ce4a8a51ca38d5906b9ca2cc6fa76a8872ccdaca2071062cc475dce78f905fac266c6b8df594b5ade614d99c731e544e327e60c39435cc789d1beb28c1aa233470afe56438c0a72fe3e46fbe22e4510f62aceb8bf05c98d3262acb297f67c6b9c6b596f0519a72d6394589ae2e42e4e336d6707284e862b9e658cd16639d7703d8c51965397716657833627ce129c648fd1f23546f8b31b69d8e356d45)
(br 157
(k 8 20 0x1610c5544669593949e85d47282dcff0b65b45cab2b797927e5545985bcb591235a4f5b515a36c0b95acacb6a78c6497915abd9395449e9912ea6a97d2de2c4b08dd1ca334a695906a97719a7c8c91caa28ac86a9991755bc9e82253d544f93fc70afe2aa1753422c45193f3e4ff1b610636cbfaa2645a335c2bc5656109516212abb89d37c528ad1313422646e8a91227c86283697158422cf90b519a146cd89f3845145f4b913e584eb09f19a7294e0d51b67297ead827a5ea8a664568d5322156514aa8b68bbab666830458961156488d11ae7e9b62940f6ac84513a33419ac78813360456649d56c618d53844f8aa8b12b258408b60c0acb596227cd52b21627c8e11452fa66c588d50fe2dccd56c3555103559365d3d3acfb)
(br 99
(k 0 0 0x0)
(br 173
(br 117
(k 8 18 0x508b55accdb1e056a622856b745450b12fa5549e9725e4a894d126584b5aea60cae97f2a24f4b8814658b2ed79d329a5dc5344e8d515974c2eabbb5ee18584aca7ebc828c6849d0b631a6555927aa294d5540b5595452fa584709591ca1ca3e53f2aa5353132c07d1ca4b955262a28928b29aa5c53d09f534e30c78452ea5e44ea7e19a167254708cd274c69615141a2cb967032da313eb693f2624e9874f41772d45b98d14a2b54512238c58961534fb)
(k 8 15 0xb0a624f42629e8cd1aa3ec598f91bc4f8b95157d2aa54438c38d452c2a6814a3347d9625f44c4e597b12e1f636c71b1e3db5a3e55901976b53f30eb0ab23543556d0ac8b1584a696727a555310a30ba8a331e334e1274588db0db5345982c263c669c24e94d80c59cc98db1972ce63c599935f43ec7ca9ae3a8a578374668df1cea68146649bf1aa7286f80bec18af344c28af322e8946564e11f218328c4a8bf322564488af394cb1ce02a5f770d9706b1ce4c4b092519a6f96616b334708bf1663e4fb51577))
(k 6 11 0x2aa6583fd5d5cd712fa06d9fe354cb0578ff1d636c7dac21ae654559590d72b27da9a3556b0759fe2ee4d5552d636c509bf1862cc759fea68e51ae6d8a71663ec618eb1aa5d5615cd79)))))))
(br 93
(br 102
(br 113
(k 8 21 0x1acc760ca695d2da3fe5f45c8fb14272cae8aca622c46d9ad3ca324de97d3222f66455d49c488c12b20752e266452aea3145ea62a68cb94d31e09f1f4d897a6b4384d15155b26a18956439ccd8d51362c4bfab615b5b55f05acc7b1626d5b1aea2a662b22b25342ea2947b16227c4d8c514e76d3117ead8ff4dc03156d2717f0a55bca695b51403594a7f9db60c4d8d718a9b85fd8b1461626b8a118a137624c10f611e314dd4cc3745e8758c71ba34e2ac5189b06d912be18232656d591d62da35cac98b34e26c1b11e18237475862bd80a13ac8f62c154b7ab64dc9f4f5530988a54cc598172f66ec2b88f1f607b5ec56d5f71c295db0d99cb196b78cdab615323c3183f396bd98f26c564af9cb1975eca982f5692ba2a6185214a29623547091e2be384d790e3155b49c5ecb589d04d5692b257c4a8d5304628478a32cd7927a14a3045994d2b2315373fd47)
(br 153
(k 7 18 0x574af9a335c4f83165644d93a3165654528e6585a5b513a5c415c344ce9892755915a31418a688770b22f5534dce111e2cc16f32c7398128e54c9d9ba32ced9af17a9e8d52d2604a293f2d60b895d1155326216cb497928abf95f02e53b2be4fd5915f5146ab2e68cd71867c8bf)
(br 158
(br 117
(k 8 18 0x2c55f2b25e4509cf0ee5fc6e9960c1996b897d2fe51411e1dc5299635d5913ec593b3463ec0ac97162c9109e7d89f2da57c5397f54c08f13aba97f2c4738db0c897b1aabe93f2b4c38d094532216d316cc97d154c09752a6244d7962604c397f2fa0e22c4d51b629c738d6da8c58bf96d54cc88db32aae81227c8c11a215c5c8e75f49d8b51b62c4aca62ad85d55f2da2443ec6baa639c2ea5b55f1226046195b0dd54c7388a5e4be8b916d2b257ca280d2489f62cdc11532b22847389b754951a70e762c5ed5f2b60ae62cba862c916955357415923cad95f31626d531ae6882accc8b31fe2e59509513a56cbc84eaf64fcd50c5afa1fe30d6d514196574b32f26ed753e54f)
(k 7 18 0x2ea2144ab165bc9d32a17e5c834e32d8b2625298e0638b94ed95214a295f564ae85b44ec6ab161895928a06d5317d2f2294564af8b317ac596d11aba97f5d4b6a8a2b46e8d520362c6e97b1aa2943db7643aa61955642cd754ed4f35c558a30629723544e8af3165ec4f82e44e8ab14653a9e28a69ccd815c4510ea98a335ce717f2de03162c0fe6cc478b9316dda9ea9829cb6a9e2cc5c9852e2564a2a767f8b514f0b79935b45baa67d8a1))
(br 163
(k 6 12 0x26267459b6aa795b0478c107d1a23059d142314306a2a62a7aa65bca29693926446095905aab25c462a629b85159b37e3555b02b4d56846289d1824fc5144e95b182295313ece1)
(br 173
(br 117
(k 8 15 0xb90535cf1465fc8f24a08f146ba93aa9832c753760ec688b32fe2e423c5c9621995b49d5142fa54c8f13b3545a8b9023c58b42644e489d6645c8589a2a295a1bb23caf97913a2eaac96923c318e713ea782748f2f235459a761962cd4d384648db1625a4bf87f1ce21cb12da604d59bb2fe26cc584389f31636c58bca47a8a1aa39c5a8b914d514ad0b494d2daa98db13a2d24ecd51722ab6a2fa1755f42fe478c9193275532d25e46da9e63c54cba8cb3762cc5c9712f2175664b88912753f57439e0f98246493a1f4f2afa39cbc8b116a1b92d2745b51621a3724b48b16b468c478b91d4234648324951a2d0afa16663d4d51531)
(k 7 16 0xee0f65148f06a93a1ecdd84e8d518aa787b1ac6298b1365f42f452a62565451b514f1ac4d8ba94518a988ad4dccb2a613e0c52f21ac9d2625745ca9e28c18a2c4388ad14a3744eafe4d8d539c598bf09b1532764fc988ad10a0bf0f6ba93a16a5c9ba3446a9f213a3542746a8ad2ba5288f1820a2886da87d4c4fb))
(k 4 10 0x264568c115631c5ca9e57c53ca99c214a7f8fb))))))
(br 112
(br 109
(k 7 15 0x2f4a296518a4ec56c63821caa9021fc7f8c759435ec483148d56c618db99918a2bc268569ba1c56523d4f26608353ca295f1ba1ba1c48f28a5b45a85753c6397b594276cba664fcd714f04798a11e6291a2f46e8b96b45b8af0be8c530647b36ad8c306bab25c4628c32f69986b8972d2564d3823c2b4f316ac58a3306a79392f6b2a6e15b11e3a825cad88f514c5272374e3)
(br 172
(br 67
(k 7 11 0x28e38c6baaa0f6a28ad8ad9c93160fce31f6112594d72942669f94f2ca0b90ea9b8fb4c475862db50da51c4b9311f6ad96a09f91e13f27cb2a621ed5b1ae62c5389b1ae5856517a674a3a9e1c65946b8c59830f64fc6b95b23c316b2854cb2b1663c5953156cf34dcdd)
(k 8 17 0xda86093aaa93328a0c22446edc934a1a526e40aca1724e94a04d95b1c5e703cd5b1ae688c31f6dd8595312b6295372d44c425d5b1454cc28ac7871554bd2ea1b46e9611725742625a88517a2942f4ce97114a20555275dd32a0a393a655c50195624573745297d28a54dc117f5745e8eae481a221a621b47589d0e310232c4e8c72aa5296d0811ae63c0c334e164817044e9ad4dcdd594790478e095d72462cce8f26c5311d60c591a758f30f6ad837e218c732c6989b95b172514d695d0218c732c5c93aee832cbfaba18e40b920c58fb734aa96d32c0b264ca285a6baca52871865b165fc11e39c65a7e4ecc79952ca51d5b05d61730ced84f8c762c1864eae26b5373746b))
(br 81
(br 193
(k 8 19 0x15d47010e5a8f32d45c8439aa479d62f4d11923046284b99639d5b2de13127e5155b3223144496f1821345bcb90d115a5944c46093f3144494e29428e5e8a391a0dd91ead96f3543147f88f1aa27463aca65a9e4cc56c51c594a39a1132a79963822ca53c9db5e1652b45aa62688b28ad8cb28e2944b8d798e4fc61a9e2ca7f8ada7662a6e0d50c51965b565172a793930e5bc3545a46a8c12ba6196f15b2ba5b54f51cfb15b16f26e1f42b95f137294d981db73d4756c9b9aa438c505e89714a1a46a95351c9b9fe02aab64c41c356d7d6ec53a8a05c5e32baadb62674c29bb51cd393949ce3)
(k 8 18 0xb58dd86d2de1ec25d37192ad9333446b856cb299607d4ccd7099a8a26ea99352ca4e4e32940c25286088f1f626a584aa9c65948901649f8c2469a507b18e4e9a26a85ac9db4654c25c9994e32409d262a798d30a57c9f8e3266b59960c90a711e594cb1f6a7832ca99c50e453a4e4ed5b1532c2614c393f0be95353cb88cb12e38c9dab63fd373144fc1af5854f266654a395d28a5c55b18229e614b6885694639531c62e4ee9a1061196dd9d10965282b6b29a22e41ecd72d4d28bd1c408132c6b94a2f454c9f96131a19638c6a88f56c30d336ec9d9028568034a51aa23c252c2b28990264c1332b2961315d1060a9e614b6931362214ccb4a2d8134d50d75bc478b6a8e584ae85294f16a584c3aa64fc998bd06bcd123c718c114a14f354a29471267d8bd262ad90e1614ec4b93f0dd8ff18a6ad933a626ca793b54c3364d8bd1aa32c3cd4f276ada6ec8891))
(k 7 14 0x1b72d2d78ff0d16fcc1b16605534dc7d86b86b94a3046a8989831816bcb49cb4dcb58d732660d8b3754f04e84d8eb12e554f31aa5a82a65ac9fa9ed79311aa62c11e1cf23c60b16a9a6e6e82d45b8af13261cd13ed5b00fd932d66ba6608f3261ec9b93a31e4e44ccc795f5ac5393715b18e2a65153726a3d94a374e3))))
(br 110
(br 172
(br 113
(k 6 14 0x58af627dc756c871965bcd999716f36263d8b2d60e70f69e94726e3043a8db2e4162224c88e756cd986545296f6ecce9892ca69cb6a8e36ca9a4e3be5ac62d5314a65ceb)
(br 115
(k 6 10 0x13a5997f2dec596129a54d5b18b2c254cd68c58db16213ad69535945ecc59534f54f0bfa7a2c44487d0da244d7)
(br 121
(k 7 15 0x5855b27a51c4cd53058a9e6a4d6843ba26ecd2a9e51c5399d17e5fd532de478b08953126956133aa79b118269c9993d28e29e56d53027c428c11a25d4b7acaa78d32da57c1792454f2be19716a4895f24a7157b08764cc696f1a69eb164e86b411ec5aa6674a39860294956b4429d1061c875d4488a55955b189186595474c537)
(k 8 23 0x2ca5d54f17f13b18353cc72d6d395b05d4b2b2e49cd71893ce6eccba622f4b69812d2644bc9756dcc199d53caf8a7ab6b78594d7266704adaa62cc21c598952b604898379c59a9e05c90aca8b10aea9eb2a7a4cc1311724f84f3064e95356c8f0adaea1b753c998306a7bcea9aca38831d4f1662bc9f996c58584ae9830c1b16a9a9e0c18915846887118217523d5317258ab604e8b32444384f13e35cb6b1602454f2b64787b2fe58aa632d3d3ac136c599d1ae584998166655e93164a96533a1a52ea4a9c52ca295ad04a8d12bc9d8c37045c96216123c2bc5aa6e31cdb052b2e53c5f8b93264ccb589989d10251d6f2b62b6a98b302d6f3979306b2a9e4ec6996d1972a62e4d89c94f58b3e4fd))))
(br 158
(br 167
(k 8 17 0x294b117231617f574ba9625b43d9930ee29d5305998b37abd9753525b57957cc0862c8f54cd6862c692da2cc5285b4472756535460c60d530d518e2e462dbb13abf8cc96f1ece717a51c2bebd94730664c2941af6ec4e91e5e4274bcb265bcd55b49f8caaba1ae0c323c6b8d1162a98ad9533165e53b5d457c392bc8c48bcb26715e762c4c55b18b54d653e41a236d6f1862bebc8658a998130630d9311e2cc57c9d89b56cbc9af5d430cca9a71665e41227c8450da57cd75b430230c91061b96326d39c52fe2795f1a314e14c658b360c302528911365fd5b0ad2ea0ac3d98918e26c6188f2de3326baa6b29fa0f5af260c4289f594ba8112ba965314b684718b18a2b42ba5d4b2b5e79c3d98613662ceb23d53054c813156f040aea5b4b28d69a33265b4c34dcf3)
(k 7 15 0x1adaf23c4399315301126a8fe39dbb5fd535b49b9ae38cad862d5f14e0f3162745af3a657c32eb296d1725c4738f32cc2becd96d1833221e664d7119957de70b6abe66cae93f744bfb16ad84784799334e694bf8af9c661d8b54ceb28e13f5742744f87caea2d41c6599fd3ce744c797f59417a71a8eada620c1afe7c9d12de3ac13e5c4bf91e64cc8823cd53ac7e9370f65bd5b2f251d3b))
(br 109
(k 7 18 0x5bc5e46288f354b691e4c43b86f3b62d4d19372dec184a89126e3cc2bc5696909ba627983557934a65c229d647b1631d4f5949d93327e0b286f53caf24e08708a09711c2bccb98b3ce2b4dda9e5c4bd96510e6a91e75853c8f26e5bcf3091172314a69cead8e3)
(br 186
(br 95
(k 6 12 0x2c9aa2954f29a02ab966d54f56c348b5082294599311aea78b682764991ea98cb274448b513e2049f8a53555b3e499821d5b1532c213e2956553c999e614d2729393326e354e3)
(k 8 23 0x9d95b24a4dc316ad93718635c574c182cd9934260d6553cd993b266f2816f56cbca4ea685e54d2be5744dcc995b12e1ae6a95d306b2a9e30c9a93b266ca8408d72764cc595611e60d362ca696f27453d3714d38d31038c7d2a69393b26e3446194f1662944482cc9b99570426c738af0fa30caeaf20764dcd895d27e31cb0a6216f4c45796114af883d8e72a623c758c918631e0729cc58ad8b326238c9c9a75b40d52dead89d2dec587b14e56cb0889594bda9e2cc6393727238cc7829e4d92712e23d5b32669cda9b327e5ac578c3534998a798b26e5b4342a78e31d6304b4ab64cd536bc040b02a7854ca749ca527629e618e30b09932622cd4f0b09531a42593b32a324528d556c719d6c192a1ae1e611e26e5e4791ae31cb59a562c13a24ce71e635c63b96a78eb05ac7d166a79311360b123cc995f29a759370274af1022c298a9e61c759e6ad81b16555b53430e5bd5b4c49a93738c87))
(br 193
(k 8 19 0x52b1631479a9e05c9aaa785ad3f1a153c262b697f2d29d9f216553cf356c719332ca5b49a9390aa684bd96141e22431639caf879166b296d0fa52a9e4fc4fca386b5472fe66cb0a6e31d3105b4bf3e4b7a7638c2725e8a511269c298c938d472763e4988f31ce30c18662cf92c2574b78274a711e798e753d2706895f1122cd4f056889354798e714e54d5b1c67592a27e4d43162ccd097932a68d5b26a5bc32257ca519623c73cc35954f1392de38c5a5474c400f373c8f2fec5aca6c55d2725bd4f05757938c799532be68cad96b51d27266015d6923d5b2661dc9b8bf4ecb1)
(k 8 22 0x9d1aa4796519631ca68a984b98b53c54c3545286a8a51554f56cc48b92e27e93305799509e4dc5282bcb113e29565312a79333cc272295272664dc5c8d538c0793e4b0a9e4d4988f3079d8b302d79992da6e45997953c9d9f229cb094d1e64c55b26638c01c93634ecc87b17aa793b5bc4b8bf03045ea9e4ec99b161ed530b2a9e35cb793b28e6f4998f90f31aeca93123c4d4b902958b11e2ccbca9e1af1721c8a50f62f55b27251cd5051ca54c4a98182294d1ab6a693917b2f266c6a96f2ca54d472fe9393526671962c895f))))))
(br 126
(k 8 18 0x428a530a2b4aa8a329a1862b4b78a32be54d512662b2594bf8695872da372bf8c154c64ca98830d62cc438a34ec56457d7b1261aa10664c87182a98c317b15964cd397f4ed4f4f42b62b65a48f326a78508b72fa9b84ec9114d18262c4a8693fc6a8c33141d45698910656429a08f0fcaf53c9998f24e4b97e14f20c9b836a9a4f4998594a8a9e4ecb786bd4f29a565371866096d35cdb13e05989b3225954515a3046d95956c06b4f4ad9063245387d065c7b15b376c19693166a96636c306ad96f10626c9e8db3154f0ac94518a0f65fc60a7a5c8db2ea3322e4b88a9354d739c1fea9854cff10e9b8c30a7175234b68bf92e2cd532fa4ccac8973362ccc79470a7aca5f4ac98f28ead9f20f918a1f459a9e32c4ba4e1ec3047c9790b6324c334429e7f87b24e344db03064a8c753c9398a5b4ac9ce798fb)
(br 124
(br 117
(k 8 19 0x514659310b30c09aa39c5396914aba94d15a1822946b8c32c4aca9e0a68b3146478a68ae3245c96aa29965f4a989d1822b41624789d17228a08713a5648f31e588771922b4c88b92d4579a205914f6d58328a12a6644393b2a629e154a997d1f632c9fb6aba9aaad82c4b9025d4f24e5ac4089d2a64ec568c318229ca503fc3fa9e54cad92a4ecd51cec194d5440da2746097230c32c9d95b18615f2b6ca8a796d04661cadaca554469a239cad0b681e4592b460c336af9872fa544c19535b5b556c6b823c419932e25fd5b1ae9d8658d72b65d4294aa971654196ba9892b6a28b94fc0b32ca3ec4b8c2528b68ff274568b9060da1182308218c1544950fd90a56cb685998b2aa3fc4f8ad68c6ec4e85ec591ae6eca89a35b5cf1e41c4bc8c113d4f3553d)
(k 8 22 0x832b459a9e638a72e4608d31650a795f5bcb29a52a63fcae85954f2624ed552da9e815d564608551862b5510c78cb0bc5988729e5fcbd8c14f4b92ca528c88a52aa51416d2dea9a9e32c2da574afb0a32c54d55153022aa6a793b5148f16f17b14ea796d06148311417aa615920d3b31c2dea797d064d4f21cd2aa61322153b3fd3d2f4ba85fd751962e4b6864c8764457c1523c86b11e28c5683133a30e5bc8754ccb8bf96f4ccbd82bc56aa264ca297514669cc896f2a69d85e459aca30c5c96f15f5ecb6883294d49993125f4aa96f1a223c5e83b15a03f10ac997b2de438af54c2dac99a72fe9da9e9e9aa6b8b50a398b15b4c45f89895513d12a1b12ca794aa8793962cd7515b266ac9472d440a8a4d8b481e48f0f626cbd2ea619a239cf3))
(br 174
(k 0 0 0x0)
(br 104
(br 121
(k 8 15 0x6bd752da764336a99472b2dd85885955b33aed9b325c57cac94731e274b69652cc182a994f18a1acc3037662c9523c5399353c30c61979266be97117d2e29e8a328e628be95a4d96b0a38c72662ca9bb064f4874c41821f42ca629692f62f4cca62a789749c08d2745593a57cbf98b3ce744bc96934a6048f53c13a0ad2da47aa662d4f36236c318a705621c408792d4be8a7826446aca32d8331e21c5a8db2b54556c9c82743f84e95315a18b6655f2346dab60b515a468ab09d1563325ec5395a30c6b4b29810d29291ea78874f4eb)
(br 117
(br 158
(k 7 15 0x2b26198b17256c21c32aba9652b25886b9b62ccb502ac4a93913ab29624ecbe96d042a9e4fcc30b291e03d744b295b0e2a79b6568af8bda765b4b2828c87047b364ec15a47b061181497127657d6d2fead8ce9551726cc9d98131635c034b6bcea99a11621ecb29a735a36cbab0619520d3b2a613b2c4514dd9a760cc0857cb29966ec4193b1ec5944f1650525fcafada4789d9a72ca54cc58b32bc6ecd753cd5)
(k 8 18 0xb59835145fc5889d13629d531660bc96260c2acbe9933066d89b2b411e588a72d4598bc8bc95313aba96d1661662be4799160c2da28d7936cd553c13a4d8b315926218d23c3c84790ea285a4872b4578b92c40855f4588b923cdb14511e254aa95329e6acdd93f2f608723cdb17910e2d44e88d0fe18c57815ab28b59a35b54f2aa5fcd799129e478831f65b4659a35149783412a25811eb29b6734af9532eacc93b2aa1792bea796527627654c37b22b6bee1912ea4782cccaaca12a2b4648b3346b68b953c438146b6a9e2d53b6d4d514ead85b428d5324a5546596b0b156c54d39354e3))
(k 6 13 0x2b6588ab0162429ad28a43a6254c214a321cad92512a08751ca9ab236d271311666b97a17a26c348db18e11a6b98a0ad95305b59151c9c91e25c8749c07b28d69152304d7354e3)))
(br 117
(br 158
(k 7 14 0x5aae22141a4214530a2598294fa9955d40a560d5b12a1026b44a97f1aea7939594a88bc9e533a38c6b871172704c485984e8410e2408d717f13a2c8b96655f2c47049d9530aa2b42c8b11720c21f6d189768c429b913ae08b11722b64eca89537a4950d1acad68d717f19601bcb5555812be6f4b2b1256c61ae2448d687b1ae2e4c1)
(k 8 17 0xb59835145d4a289d54c5993502cd83039c52966c18c12d254cc894635c890b30cb34a665830d736aba96236d4f0b49c114a5ec0c2b49c12f65885560c5c8db0af9663ec1922e4953322c54f27628ab293f2c4b697d2a64ec53c28ab29532c49db062e4ad1b706816cb10c0bfaba8db0ad0569622e46d846cc93b19917236d6d7dc04128d8110e36c1815d56b1622e41123048108a6b4b68c08c12558307136d4f0518b117214cc99669db6aad811ed28c953c664b89ae1f62ccb88cb05995a6746f5c1332166e5abe5a457c25c25c47a9e664cb2a628a53cbe9f6304b8b4236d8354460c5fc51aa65ac2be4a97f162664fb98f56c0955fc5caa65c4cb9792da644b5a724d4e3))
(k 8 21 0x30643860c8715e27dc307662d450359552e4bc8ba9912f25b4be8d08a52da56cdd8b960c21d8b2cd4f0a93321ed4f2eac89711664d4999392aa4fc629510a79513049f9b613328cbf96d0f69e9ae05bc9f72caf8bf294599890e398b56c4596b062dcb166554519472244b89f2ca5288f21c0855b5530bfaa64ddcb0a995f2a2528bd0674894cca9962555690a5304599ae06dabeb4821c2292e2cc47ab64e42d2c1860c8718a294bd8cb376ad9972aaa3a4e17554cb59472de14760c12a2084b94a60b422ca025d3d6dcce9372de35cc1947294b6aa6585930a50f6204c595518223c322a99831663045e459a8e36caa8b20a9a8a62cb11c426e5e44b8b13162fd8302fc2b684b598b644895a4ff38c306439891ae2c44b8c13ec5a8c3)))))))))
(br 113
(br 169
(br 166
(k 6 11 0x29c638bf0bd18a26d5b49c2fc648c117a7f96758cbd92728a27caf817b23c50b6a5745556cb999a5446a45f9511d617a31466ac656c554d49613223ac6a55b49ce9)
(br 173
(k 8 16 0x2c45499a514388c50438f63adcf192133384ac9451d6b596f26e10e61c9397e5fc0f6a388b0e51c22e46684f76cb785657f0cd1ca3745c95518217a708f64d8589d6067324588bd17e334e585a5833025c4e09552ca5cd472a29394e16135233464caa9bf35ea2b9e09f334a282b2c9987214ba8c12c270b8e2fa05cb32b39592ded58b695f2ce73c23c5c8e771d9b26c0c93a24b8cd514eb17e142c99550de76c5f9671d61ec4d92e1623245e8b38eb1725bccd9aa18a1a22f4853845519a16518ac988f2e661c6ec25cc930e342564c888319a43b62a396149ca3)
(br 117
(k 6 11 0x5fc588dd3041c2608b9146324b398b60ca8829d833162feb2a8a0a7146528dd08f0912fedc80c5a7794d0b0a28d0299967caf9672b2515ef17528a689626695524a6889513a3fc6e89f1aa5c86a8dd3053d)
(br 110
(k 7 16 0x14eb39632e65bc4782746993d29c4f83347f91e254589272c60a71f41a8c711e27c7b26d9b17e05888110e14c648bd3fc5c97e27c27a4cc5e8b293d23c6498e2c44f936c59930438ff1aa27c530872c4cd18a3844b9270a531cb18e523c1ac27a6689e98e3fc4b93323c9b07634c1722f4589276bc14a2e4cd0d311e58b3a3daf61853fc62807b774a759cd98b151cac96f05649f67c6298536623cdd8972ce5fc53a6658d6b)
(br 96
(k 7 11 0xc097a2ac27255a4e26e6249baea61492ad22b29e99a32415617c92a4e12a528b928e4dc8b0a312e3d9fe6a86b9552ca73c938c939463828d8317a146564b38b90a3555472fe181316b3a6605294658c3c93660c669594dce1)
(br 180
(k 7 15 0x70868962574a51d22ac3842f8753347283a874895162564488a51c234c890d72d65cc9c9271ecbd16b2e62fd6b2dad796118e26c5596706997a2ac588c73ec49455899b165844d8c706989b2f4638b13ede721c1621d45196d24a544d10ea3845e9511ca5b431c9293923c5190e0e130a3a8c7167266589512723894a2f65cca3ae65b4aa96113631c2f4fb15659c870bd19a28a49474962584711edd11652a262cb5ac613619a2c47faf631d37)
(k 8 16 0xb18b11223a47f96b1c2628fb17204d9a631c5e93623c538c7604b28b12c66b8588bd15634d2719b514314ae8b99bd13e495c92f65b4142b699135e1d431651d6d4cc628b105d13e5ac92983316a2b4237217a3145f8ab5eca28b117b3166045197326e4f8ff4f4cd0b29a616766cba96b306518315452ba4dccd38417e60c8914255435d511a23342da9995130651c5197319d2e628cc926ed096539406686e4f4d70d72b249ce78b12fc4b84cc9c89328e25d673425bc92ad63583446696d35635cb28d359c928394d75ec7b02e8c527a6698b05d19f3160944299b37aa292773cac8b913d08951493859c7b146cd8c5b7adc9560c2b3ec18ab3ee5949c8b105f8d7156668a74f4fb64ca5)))))))
(br 153
(br 162
(k 8 15 0x1991924d8b356c4788d1965a41cd3109b10e2c49d0a315632cdf1ae5e82b658ab266c1665a46bbfe2d63146bb9631d6516512e29c6399616b3364b8c70b23d86314e588e717a3994a3265ac2ceac95f2b2c99352d66859f19b2d632c9ba8e52826d9b39651cdd98b2ccad862d7d32e71c1ccc8ace6242ceb49bb51d31334448b596533662c5bcb598b2fe59d692c210e18a518cd56c6b417a314cd12ead9692ca624b08ad8cb2ca5856b16751d313840b92ac156af9673165bcb596d295930b398b3342ccd71c2b48628b297f2d65f49719aad9aa13621c688cb3265ac4485bcb5ad21912be5659367c334b395951ce594a16717e3145556c19f36cb38a51a2b795b19f32e36c66844aceb58b388717a325474c4e5)
(k 8 16 0x1960db312989936ec1ec459bf31e0cb146988dd12e6d9935cc0c69cad69652de61d3131264d6716731e5bc9b6b4709d137e594ba8658bd4c4c698f6b45c8e10c98fedf9d171d5b0729690e5564d75449a8dd96713a5ac6e821c2f8bd9675a4598dd335590cda6e2f6594b3ab22ce196b4ada70831458ad65ec32c458d69d726cb596710e05894a2ac72b2230a1be344e518e384e92ced9ad20e93224d8b396b16227c6e8609c2cfaca1675ec6ccc997315665ab298a8e62c17d5ccaeab63425c4c4abe19b3165ecc98db5b4d712e3042b6304cd1ba624334951a20c73740ca852ae8a92c4558e72b6668c11ae52965564374668ba96719b13e39d7d1625955b3120e92f46082ac5c8d16946095b2941a7374b11b62acc48e9595594c53d))
(br 147
(br 163
(k 8 16 0x31744d38644d3b2e1462a25942b8b298a6dc9b2beb999f078ca71aa6dc62b5e1bc3b8d360d9b32633af39792cac89db2e25b4dd9512aa0c615c3d96531264d592be08312eb48554bd162315312be324e932c16226cb68dd23c7085319268c32e638771fe2e666c8f32cc9883c8f32655af60b10ee2cc3d89b28c458cb1792e258cbd8c1806eef99622c16d8312e2b8588d08d53343286d16625c7b6ec1623845085314a5c4166458b49552da2f4b88b66a9463940f6574bdb76534bc8294cd14658996d891e1aa3242c4644d51a2324c119a17a0ec4d87b042b7a644cd010583684669732be64460d933766a9464381125e5a13c60d0996668dd66c7b032c5b116db883234b2811e4a9ba344a2965172324548a50cc9936dca695d2c678c515a1334b129d5b)
(k 8 19 0x17f33a1b6b38694439365ec6dac60c92c473829dc31ad17a61491136396324738db21cc10cd96275ab61a15fcb38bc8bc8951ba2fd672c6bd8628664d68a92c47388d6d45f82de588c95d55d07398a0c88c2588c1192baa62ad99a3365d42f462ace2fc3a247834ccd88b13a2ccc539d630cb10e32425c478bd01f1022f4a93142aa5e8691ce2c4324589592f62f525274758348372ba39ccd56ce95341d6d18658db62cac85953130a5a4708c297f3165a4f199b32618a2c53160d6729a1ce344588bf0bd192314588b91a25342846a98b18a32dcb17e2a8aa8e10e260c648b29a31652febeace534060c6d9aa51b9ed19993e2635f73c624c318b3306c997f57c6f47399319614a1832cc5f8c5354658e51c2b294d6bc9719a09713a70859c4e8e114e36c659a2b285ea9a3953156d452e62a25eca696d1ba5e4689933162e657cc49691922f4ae8dd2e25f4a699359d39))
(br 155
(br 173
(k 8 16 0x16756462863d593365ec5ec5d4b798f334ca965534c0a6202cc7b396e786351427ce12f6334059dcf29d8f13e5ecb98f632431936ed80bd1bdad1471166a8b113e518384668db28c224548b919a5997b0d527c7b17e2da31eac84f8a31966d4a394d5149b3c660c1589b2e61dc3f89f33665ca317e32c2f45f89b0ac99a2e43681eccd4c4d09626f8e6e3851c589750cd8b129c6ab763d8224c890e06708c438735471c2564b88f60aca718ac996513e1665644185d49f18a668c09592e24d96537d63)
(br 189
(k 7 17 0x6aaca5c42d26ecb389d2e26a9fe2e40ae314cd34264c334b39c21ca4f9891ba384608bd32621c63ad231407b67cb11ca385651692da594dd9a718ab3a620f621cdb8c50a669c4b89f09f0294b11562a49f1d2b49712a260c4d9967fa8e2ea5ccb89612ca5f403db5ab499a30464b2a16236c608b79793341672c27f98a334e94c54d)
(k 8 18 0x5bc988396399ab67c12e624cd8e61cb1d262569193564ff18aa399621c6ecd39511fe1dcc496f33e2fc659b604bb425c4ff13666cc28b90b2b82394b89932d2374704b497136d59068afa37cb2b365fcc493660cac99332e1a21723249718a3347f89f0952cecd8529596ecab0989691ecdb51431235460b9e26ccb8344b9136334df18a0c299a60cb3a6219359c594a28a51222a4a8962368e906e9832c474b421be64cc518ecda8eb194d00f6e59b75d4d9ab21b4c693927a544342a894d2622ca3fcc08cd27a5b4dd8588a5146a69b72fe584a8936cd993036e9896d1cd690cd5345c93d04d97a2c40dd704b498e136589bb5d45c97104d9bb72cc9b6eac95103d9ba09d152d09753065388302c474b4229ccf8b92ea3d851cba9892a2b49610832eaacb964f8a33fccb06a9fe32c5c84b87f88718e35d6917516535a72a62ac9390ff1ae3354d36d73)))
(br 173
(br 162
(k 8 18 0x3ac1db2d65e8e51623d8eb29a29cbd19239c438c52ca14e528658b92c6274d5122183294c88db2ca354e50a32ea3146d9c2e58aa2fc314538398871d6384588c928c4d97f31e274658c50c6529a22fc2cee78630b91c227c7d97f19636dc72c615f35ec19ab3ee63cbf8cb13e18ceb3541aa5289f1d67292e3340b9192594a31be3346049b19627ccbbb61aa3446486a9c23344f8c089f26c3ca599c12ce3994d71c05eb36c896937ec28b3862966c195958d470bd1965d46d8e72fa6f4628274a55941db31654b2234460cbe8eb32ccd05c87b2ca688450b20beb8e26ca30b4b366b44f991334bd3845b41d4448c52f43ad6b1b6316b296f39531)
(br 158
(k 8 16 0xc89831ecbd1722cced8dd5cc7398b2ba136a38162ca95524a688a10b98db1ceca8b99a91ce5c525334b2ab20c098251828cc9abe59c594f499131659d833c6598cb2fe1992a279cc2b2a10265448aca0bfb265459530e635592ba589d609b316aab5a66cbe8b12f4ba8db1ce31439cbd89f17a2c45295928e6d4cd01e4870a2d887d3260b12ca4d89d30671cc51ce334e91d603ac5289161cb15944f96f2e239cc79470588e733659c9b1d6dd9b137531)
(k 8 17 0x16d3764e9930609aa27cb2946708cd0c7b5a7445ecc09792d2d697a988c92da384b299b26c0a332a6ecacb6264ce11812f666864cd6b2a08272a622da2dadd9360e12f26a8b135a3a2ac82f5ad4c47371c354334989656840cd614b11c23544e96513ee68c558c2be36c73b8e644ed827da118a16f5cc6d96728e5fc8f19118a5ec4f9ceb1859c59b2a58c4996b14a17333257448b2a58ccd1d219938a3a595324eb17e2ca3140c52c4813045e9710bf17a6f8589d61632f65e4c50664612c427cc9322305753340aa8da4d98737e664e38cd314ca8eb3a531534c5951)))
(br 181
(br 177
(k 6 13 0x1851825342c4668d0ada3a466b0a7e4418c52ca77cd39c11d25c53165c1ac558d530a1692bebc94d189342315313341fe262fb8ae3844c44b94d1ca594713a5a3)
(k 8 14 0x20cbdace3a4668172518e919a314609c22c4558cd89f3125a45899329aa284b8cb11659c28c588b389f3be5bc479561d2334fb21c1a35a46299a3246e85e8c915617a2ad552da65ce917d316cc64c53859ca5514d0866ada304a69790cb8ae2e4708518da684258db9ad5c40cb734458ae162324a68df1b4d085a4cd1dd3a4458be0fb32e4f88b2ce25bb20c9182d79a32ce0b12cae88a51923a2588972cab3b9a684570589e31ba6dda30d12da2e4648dd6bc1ac74470965162e6ace3690e98b3e0a518a14a2f56705e91ac19462d259c172519825b4d507d744cb99514a2e4595312ba589673745585a4afae62e6d78ab18a0d55a46554d3765b5790628dd14e528d3182535673340f625d6909f11a5954d2ce5b4214439671925345489d007a0b9462c4cb1522ace198a1ed313a4ff))
(br 189
(k 8 15 0x68b26ac8cb1a10cead259ca51ba39a64caf8dd5646282dad08c56ec68462b4e57d633340c76747d99a314748b932659ce104f4c514a71c3d95632458819ab6ac617c6cc4d996478d303d9cb0becb83349ec1ed999f14a2f8732c6d18fb27c5cc6499f3a668ccb98e0ab1ec1f9730a631c4f8334ab1ca384608dd13e5cc8f21d3107499f322294c19966ecc98ac9933226ed7305e4cd2acc19590a61591ba1625289d1593223a4c1b526589323c406478529fb3962accb0989e32c4558b91ec9f65c15cf195f59cff)
(br 177
(k 7 13 0x3a2535cd18a18229414ac28a912269c9891e185312645453a269cdf65c0aed086d10659cd4b4604c49f00dd7377079a7376d099a2e47095f5cccf9059a759c0be6f8335910ff3a4d3b2e67c2c46a85729a315672acc18295671c26048b66c0737a4c899a2e470830a68da13346a967514684e88d50cd1aaa2830ad099a19161452a62478e16ec6286389f12e14a988b969cfb)
(k 8 20 0xa317c37c59caf9fe06e98a989951c25b5db36e4d9930cd2b22b24f4c88df0ae61ca3019ad2544a695f1466cc730d66ec4c4b693d2b2366b79b726c031251bee74b5e4f5b33261ec0ed91e19b66dd95f1651d2544b4a0f322058acaf999d32657c4c4b695f32651951684ddb3605a49e946d0951376cd86b11a0170d62546a8cd1ba4f8960d519a3749f3266ec4d95f1edcb3fccb0c89673767083a4708cd685312b27d80e66fb8e6bced8d31466eccf82bb1251863122744408a91922946a87712e3b62da564318e9382674bc8b4a62e38e632e6bc17c2b94e37c0e6e592e22d9f089182334488950333261bc319cb29c6f83b6d986333657c1bacd9db65c5f0b6b765c4aeb5e4781dc3f22cff32c4386ec538be17a3846a8cd21cd39f6c18ab)))))))))
(br 153
(br 83
(br 112
(k 8 17 0x35cba9ba6198114a1ec4d86b89b5bccb8af32cad8b399b26e15ead82ca6e96959c6ad370e716eadada06b5acad8c318eacaa64d40c331c5c96b5cc3b6618ac9ab26c438af2a69b88b16959d470b0953314738870a99466b89b9d20508f627ccb2a639c61ab2032d73574a31d25fc668738731362dd5b197564a3a629f859d6b26e5fccd8299cb03e2845acbf99621ccdad22fe9f8d59972d65fc30cec9470688c919a314e72cab5ace98818d2bce38230be2e47b0d6688c50af32c5b89b1e6ada8a0ac93f0d2cb97f35d3b)
(br 116
(k 7 13 0x15b2fc658e718e2dec495351c6e96b2b639c9e851ccb2ce56c9f9530dd10e31d37564cd16b0c726ea995105e8c916ea9965166b684dc9f9962a6b5ab26b82c45585f2a62dccc8c72fc1261bc4c8bd214584b796b2da228712f218ea8afe478e535d3b1730be2acd58d710e19656d3d3365ac0d72e6b0ad660d3f1591612fcc19a316631d3b0f32d62bc4396751d31)
(br 114
(k 8 17 0x2dca397d04daa65e42d29ba8e61828d5335c4fcb99472de0d59ae2fc668c31125456754c26c579cb3061ec798c31560b72f261864cdd2c267d7335665c4d86ecd7136b795b15e65a6eac865959061aa651c688cb614d717e2845785b3365acc785fdab39660ccd96b294438564cb2ce3dad22d654d3f08b0bf9654dccb336324f908716e31465859ddb26c22c658cd34626f019c72bd5b51409f95b1bab08fb9af54ca8afe5f854ccd35d3b15b0bf95b2fc618d72e69f967072cb896d31a27cd589b2de2bccb065b5a5955b56433e594d596f32ccda8e9b8618bf16d56c43867d671965fc31a5fd6735d6b16730666cb59a332e3cd4751531)
(k 8 19 0x30cc196b2de35d5927605cccca8e4fc9b9536acbf8af26cb593b2b627e0e626c6195b19f18656d3715eac96b32c08a514bf8d39650de15d3759cb993f031afe5cc0c61531953f2d21bd7f3465cc9b2a2cd8b989f9592a65bcb38b130a4c4fb97514ad39655146b0b39655149f9732de2dad605bade65d592ba2e6619712a2294b599616f28a4f559031ca506b334548bd15aa9afe5a4d1a766b9f22ac65cbf9312de2da18a21cb796b1961cccfa8a674bc99704d9c756c32d4718e989a27981226180d66b8c4ab2a99952620f497267c7335e64cc68c52ca1a2302614c69f2eca8ab5ace4fce599b3461c71ec458498b30dd1ec4580f668a8a4f5651125785b56ce7))))
(br 98
(br 112
(k 7 16 0xa313a57c4197f14a3046e8af2a60db3cc9d93f17225c604be8b90b923428c4b9db19aa29be27d5b18e2b64d4bb97f0a316e30c6d8e558456ccf98319a2b66da8a51ccb072a8a304638c8852b32714489465fcd701b6ba86b3eebbac25fcc198b09b1e656d530c9b02a38bb9892fa2959b3264fcc19473766acb38336bb9c717a6f8cb56ca31ef31e2ee5f43061e98f2eab38bd4c49f82f57756cdb51537)
(br 152
(k 7 15 0x1810c315636ce51ce048aca5accc9cab38c58af0cb106325772cab08b30b50fe2dc4dc5597e065136275771662ac9d99b16e7497d1ce9f83565ecc359c59ce932e3ccb5a8e0e5584ba8b11b666c7398f2fa02fd753cdaf594d11b6244cc8bd1921992cab096719a644e5514136664f31ba2f44896f1723346d8e94f42ea16e36ccc9bd584c89d25c4be8b94ed5b)
(k 8 20 0x153061aa65441269e8db15264c9f9792c230ce717a37c5ec39d610891b62e4738b114aa89350a98b95c47396b0cb05fa6e729755845ea7e31d7735cad9471e60970d25bc9b1ae2b69f983056ca312c5b8c317e36c3361946daee09e194beab65bca393635cdf15e2941662446dab63346b9ce18627c648a30ca0db3224d8e71126655b19a0ad6445fc5fd9f31ab0a7e72862c4e9ab1924d96b19605faca6894a0e526ce584799b2be6f8af0722445e89d19232c409364499905189d344a556cf351474830c6d89f16e3045597e35c0488b74fc6a9a3166b09512fc18b1922dd611aa4f4bf08f37c66ab67483225d56127a54cc59ae11e2f46d9531aa244528af1caad9fa51d3b)))
(br 68
(br 112
(k 7 11 0x16e37c638728df2ca1644e95e30c728b91be35830ca12625186a9653a4cb0728baada304bfb16172325672ce2f4acad22b22d62e5675dcbf8b38872ea98a8a0a32b2395611824c4bfa7e2c25fcb48df0728dd6ec5285b1beaca766b826c3d95b1beb393f1960a526c356b29613764fcad9965182bc5b93656c6f8a10a516e2f4c49ae729750b2294395651461ba2945c8d65c4cb56417a4fcad8d71462b4d53a537)
(br 107
(br 116
(k 7 12 0xc72e609abb99659c394c08c08c096d5dcb49aaa88af9812a216a39cea8b31f264ce2ab29e82b45b88f1ce39408328d81355611774dd3f0b517a355812dadd8ad07132462c518b72ee565370ddb1608f2f45a93f1c4302bf9673749b1812ee04c936dd8e7192c587c8b12b29b8d6a98604d516e6b4d51ca2b5510fa4c4b696f27a162395591612da0d5604648bd15a3957f54d3b)
(k 8 16 0x6a826d452ca2a4af95916a355771ba2440b928c6b34666cc58c31662a4304518c3192459ce13730c2fe37d8b0cfadabd95127616d2d6a993b2ba5e8278bd0a367cd52fc5dc724ddaa65bcb093117762cc312654c4395f1aa6ecb5a8a575670658dd1145488d1892f2488044a55b42da6455328a10e64d372f4294579ceac9ca31c1862e5672761723753d0b39aa26c588dd0a9394136528b115a2a6594ac93b28cb38589be3944f7143f4588c715a0c7294588c915a6e8a91ca4883246589b3123954527e0ddafea2aa64ec145294e1ace4ed516bc26c1524d8795646144d89115e2a4b11aa0c4ade59d452624ed3d2f4f9))
(br 152
(k 7 15 0x28a0c35943a95b1922f45145596b18651c5e9965a95d1ce2b47985181522bc9f1562d41ec5789f3065b4c314a2f5375640489863256130656d3f2ce2e227c468c315e658a51822ac30cdf565372ca2ce37c3241bec5ace6ac6355b5dcdf812260cc362cad96b0711be65acaa297e7280ec9b97e13751cb093b2fe6381813245f96a2c44e9364dcdf1ce1562c2624ac9470be5a89d0b2a7a5dca39360ab16e51c6496a2c4af32ce9)
(br 157
(k 6 12 0xb69bd27a5acb48b595916ec58df2a235413eb58c31aa54c62cc31aa5e56114a54d7f146728b92fc5e89d374568e513e2dca28c11aa2e41667e8b73162fc1815d4c912e3049b37d5b)
(k 8 16 0x153032d833769b96109517b3567bc648c8bb25faa61674dc6aa8e728b916639c09d1772b61b537166658932d45dc5e4ab1326ec79947394b38e7064cce9265f823cb12da264cb13a2c2798e73741ac1369b8bd19623d8b032d372d411e64c6fb165ec65975374f901ac4a9f52ca9bb165ec0c99566ece59b1116c5a6e5f873d11a074dc5597b2f218d27e9b91e659ca39cc30b52e55905dcb3823ccb18e59c9b10eb798112a614a397f2ee5acad8325832b230cb515b27a624d52e4f902f5591921962accd9f51aa62cfe8c18d517a64b7217a3126ab8a5c9fa6f860cbba6e2bce099f2b62842ee60cb296f1229b8bd14aac8c90c8ab24a832d8b1422aca99670a113e24c438ab26a648b3859cc98df196bb93f2a6c59bb30cb586489b1426746595e3160b259ca89aa56c0e2c289533e648a11af2b2674b2864d652d6564dd8c962ccb294bf39545)))))
(br 88
(br 157
(k 7 14 0xd11b65bc9b37c48ab60408d517a6e9a32a25f85d4579951aa5f88704d8bf2d45e9bead89f96a2f4568d523c2c25fd8b54cd18c7166544d73a45281952e452ab2374c29751752b25a5533466b84f81accd2ccbf828a2e4b78d6f083a5754c49b56cf9)
(br 152
(k 8 17 0x14a9b85d4a51a137a7056534a674c69853062f5452f651c0a51ad5dcc1a6eac9472ba6e83455b1ba5bcbb8c927e27e6b9ce0a9122624b534a5d46e81baca9a533aac9893325d53d30a5ac62c1975d4d2985392bbac260cad82c2e296a6955915a9f8b78ce9bb35666cb3a6e665473a46f98331a5e45c8f31ae2946eb2a1362ac0c98d392d296506597932e35d5916e56c73a7e614396674559972b619659c4d95b2cac58b984dace2e4cbb4eac9994f46145a86f8b7192654598e756cc1965312a2859cc8aca0b29969b8b9564cb96b51cf9)
(br 162
(k 8 15 0x2ee4b8a33125bc25c5f99d2bc61856c3d82b28e2ccd12ce564c8ab62ac5f8cb1661b4b90c2ace5fcc337c528244b319a1726b9ce17e15b33a2a45a80dc8f25c9b05f91e164bb99630c4d87d15ac587b09b2d656c31ccb6bca5344739e619628c5587d10e30c2b647a6e0ad9591143f5b112a5a49b1472be2f4b78cd3125c8ad98b15659c30c5598928ee99bd2ca5996b15b17231c13d5656f2ee5fcb59692b6669966f834464ab67385c8a918e24426c2a4cb18e5e85d55930a1535fc9b8cb2d6c4809a4dafe68c9b8cb1accd35cf9)
(k 8 21 0x3e426e5fc8318628c739671363040b67c8df1d22fd511b64d40dd5846a9d268c9b97f1962ea7ca7e6b8fd1e656c13762ca505f88f62ca3856d5328e579ba36c1c51666894a2b60d636cba9ae6e95130673826cbd84789b2f26683d95e9b8b3102658f3374558b717231c1969b8c71562a25c96f14734a6697537c11ead9ce1370cd7c4a510a26c5c818b26d531963562153717252b8a5d45e9ae7c804e91e358373746f8e762c15131aca9be374b91b605e8cb33a9b9b619d2ce3c97913a584654913745c8e72bcfd0dd18e09113a658ca97a32e374688d728e54c6396a578b33a559))))
(br 78
(br 112
(k 7 14 0x62d452a63046e97b1462bc03e9a25a8c137c578dd56c9f8a518e1424d4529af2e65fc4b8b71592ee2f4e9027c755d4be9614c419ac58c72fe15956c5b9424c44ba8a0c35cc6a94551ccb0358775ec2f421c6387d0b537c579a23042b2638f33749b05c8bd3266fab60a3316a299d1d251c1b4dd2e251caf16e2e4608d69711a2528bd1425155932d37)
(br 116
(k 7 12 0x12a658f917e2f46896a18e32cdd2a22a4153684c4ada51c0f94dd792a627eba8e7152ac99a0598dd342c59512fc2d42cc5b8872fc6689156d3b15d0ccaba08d31cf912a3445f96a2145dc37e5dccb4fcc48688ab19a69cbd8c74ec9eaea1592443c8a916751caeaca2f531)
(k 8 18 0x17f3265faa65cc0cb4fd8b1822e55930c9d80c95dc598b731266d4516a5c89f1ba3545585144d8b52cca38dd276619be1592ca9b815359c9b09b4dcbaab227a31c9f8ac99b4dcbfa626196b27656c1990caa2b166acaf95d1ba51ca88c589b1262dd5b0d5855b16b39832760d52fa27c7b2ca1754c41f9732ba5e4b29511955b2cc16a60cad9655640ab1ed5919a988d507057d31a2d4b9142624b28ab0adafa2d4b29a2a2a6e6f9f20b928a064cd11beb289f5146e891172304b356ce705282fc9bb162855911e33a62c7c9591562b25f8c71f223cd0b161f45183d863b322a4d8b5e5283e8cb11e61a8a18b137564bd97f2949e8bd01549b97e5643287b17a529b515a37d5b4c4d115e2a651c05f93632d8b28e5ec47986305590244bf182bb9831652ea9e96b28e989ba39cf3)))
(br 155
(k 7 13 0x10c599ae2fd672fc7993f2a237c6345f8f35657728ed59361363a42d86b1562e41f26b96d06b8d67486389b186334e1156a98604749f2a8af622c19a5f82cc748bd1c2bb9be2e55b0514ad0af0fa2f4569ba1dc5c9c20e11ae3766eab2324e90d73065ec5a9fa334db)
(k 8 19 0x13b262748668c33565949a9510cd186a28748c12a29d9ca054c5c9ba478df15e1ba6d93619a1865ecb08c8a62374e52fa2e4bf1ceb386f8db0cd0e6594608b52bc4f8b70408ad16e9d99917a3cca893f15e5f4a99451724d86f8c916e3a4b3036c64a765956114a3343a47eaa61be27e3245dcb2a62728b35145c97ead85c85b4c88d6374608b295126d530b636c5b411e6e93608f146304e736c45a7a2da38469cb2ad63225945e8e536d450a99f23f4729311c20c7544385451ba1316bc709352bebd9364fc45859470a8a4fcc88e91671823a48b0cd0f23845f8df1ad6b0748dd8c2694cd16e2fc648ea1fa9eaa65e4b48df2d654470a76bf8b3018eb797d4f6032ee584e585286697f17ea29e9322b593527e27e2344c46ebd628a5646e9351824fdbb2a26d82955118937e5ec1ba634bc8c15bc418ca972514f95653b166cb82e5510b65bc6d8b09652de57cb38bb96536d4568cd7)))))))
(br 98
(br 173
(br 95
(br 121
(k 7 16 0xa993772c7e8c92a22b413a584dd1ca2b44095e36c3946884e94a5341ca7e8d16d46d8ad15ea285d46e93a1755943457d15e9e94d1b63941ba36c72a9e37d610c09225946f8a309d2ca6f46f8e51522c4d115ea284f8895ddad30662cc99bb2ea644528c91a23a437e62cb28a12454f4dd31)
(k 8 18 0x8f122cc8529812554f1b637c56809b6b4b39925198f1be262334a28df0a88ea5e8af23c2345e49d96e37c25c6f88f1424fc6e8c136c4f902bb8df1b623cdf98f3065c4a996513e2dc6b4584b888928a5dc9113e2bd3b0bb9926fca285710223cb28bb9b62f53119a9b9ca3ec23c548ad1021162ccd514d2f42244e88f1920be2cc479931623754f16a2c218b27a408a372c6044eb6a4d82dc598c962ca684f8a64f4914ec668b282dc9d2cabe8db16219216637c5789d192c58728530723325dc57902f9ac200a19224cc599317a578cd4dd3116b2fe2dc2765b8b11bb54c8f2a20bd1a2648b719a4e8d549ce9))
(br 109
(br 75
(k 7 20 0x13127e4ec0eca892719653c32c4d8ae1913322854f2e657c8f58411e4882c4b388f2f44f4508658ae23d9926c7d837c5731e0b51b48d385450e529a5c46e8b10a7b329d96530a63c5b9631ad0c62dc4088f2ca28a7e9362762f4659bf31e29ed58cb016584b884728c73cd598533260cdf0c65ed771822b41f88f068d7528cb18ad5945b9c29b8d5)
(k 8 21 0x28a5c4b294d4c4b9aee0e119a5357732cb18146d788d1316647e8a90dda762e6469651fa1a4654dc588e91552a2234a28e12041b4b926c0da468831425c49f8c14dc019c71be7089117266c58828c6698b4c4358509911321bc4694d66c6e8b10c59632a4608e11462c46eaca4d811a3349b05091a708ae71c5c996478d501fca91720194932a54d78c589652be478988479452a45c9be738276609025cc5c8e1196594478d515a048a8a4ec939022e46a85cae623c6d008e458771824d8b5204cb8668cb1361369f8b12de5342353b4dc478b94c4b7))
(br 115
(k 8 20 0x334b089d11225c4089502193d4c4448970da544b118b13166cb926c7085e4b19622541d2f9aca42955322224708b902e3342740a49399713a498d658c534709163cc8f0c599b1262c6dd97923c0724a88f000ec588f75ce39652ee2eedda9e7495f3cc9b2bcc185ac8b1e61451c2c7870afe2e4ed93627c2d8be96f13a3ccc19652aa5445d45296729a2c47084999aa2971172b18588548728a92b42b847a624989713a12e13d102298428af23c5c9260a5274f31ac3842953f24a2bc8b0298b127a3a479afe4da9e538dd97d2622bc538b08295833f46a8c92540fa294fd1aa2e46f8c12c4152534bc9752a239613657cf32bd4f27e2fa13659c4b98b23c6f98f3065dd313a4b3)
(br 121
(k 8 17 0x146479a227ca996f04e93d37406ec1b5844e9964094715a7495e0d20a32dc5994f34472828c54966528cb1222bd4509b1662c4548a32ee11ea79bd2f618262ce29835d45e99953c358df28e2ca9e9ba64432c579ca0cb1a24689313227d751224e8664910d228c3e8b18c92bd6102986d5846e87d1463254d011a6593a28d7d4f4aa94706d2ca62d373a5310cda6e5bc5786b3060bd514a388f3066f81124d93a28c53ca39652bc1752caa7955274cb3a4e1)
(br 111
(k 7 18 0x4f2c47288d13e0b13025f44e8c93a472a76146302554a393d13a324e94c40e91829b89d2dccd17a35427a2c40aebb89b16e51cb5b5aa282cd8304b97127a6a8b11ba26d9116a9d9720b51162f4aaa7651c1bb71d9b2ca5d42295505708ccd9cb10627cb58932ce26d455dc6a88f09d0e93322f4c398312e51c8f2ee09b11e4b8bd1990b2394688bd6d4269471d21775d4b084d3262f5314dd3b28c5d427c430be32ca399a304e1)
(k 8 15 0x354418a328e53459a76334e91720b0a9e588c905b2e22240ee3788329e9b812d4527e3324dce0a9eba825c468a72ca2e44e96153d83026c57aea98973376b8a7e51cbb84dc59514cd3841c205711ea7b0619457946334409ca0b5b766844a89d0c66a8b10b7152264cc88116214723cc58bb93a3249b1d11625ac648b32bd3102746aafa1aa5d56b53c0b12bd3115511e48a9a51d2704789d4c4cd0be93a37e62d993821991844caca6142ead699930a265612aa2f4e13a4cb))))))
(br 158
(br 157
(k 6 13 0x13162c529451aa1811826eaa66640bf1ae7faa65446d97b5c4a386e8db28a51c639ba344608d511628c5597d1f6374c98ab146c48c72fa1d29888d1726da9e37d6f)
(br 167
(k 8 20 0x36daf3263ccc101bc4689d3a2658a75bc738c31ae3cd3127e62c3266e82c4dd1823ecba9b63cc2ea6d8f36fced86e8659e63ec74b961310911627f9ba13a7482d4dd1826d8d11f6c18e71560cb9d2644c18fd1f639cb31af3263cc39cfd306608bf8c1932234458911622cc5a9962bce89d25e4419914c43262de7f8e7254e282c8618b120599199122644d08b7a62ea9bac5aca14a1e6598d71b61b6c98cc8d48a51832cd7508a36c1d4b2af22f4dd57c5bc638594cb2ce6ecff09b0b29fe57c668af32ce91562aa30cb282e65bcff1366597b15e749e63ed470a5055b4260cb396f35e26cbd9ce3fc74813a6189f3f4738f315e0af19a304409992cac089d2be316ba96726cc99ba3ed53)
(k 7 17 0xa9815222aa6738cb32637c62cd739cc988912e354598db26e37ca389f8e70e754cfd5147d8e91730b99372de594cb2cea38ab3160659ba0aa91a2c4cb3a55f3025153f09b89d12e2bcbf86ad3714e57cbf96f3ccdd54cff013e7f832cff5945c999116b9826d732f6b38cd51d31)))
(br 163
(br 116
(k 7 15 0x276599531734fcb596f14f30259cb79b54c40b594e2bcc2967384dd1661662f62e62bc6f8751662d45899659cdd3fc32c559670d69965edbf07226cb582746f8b31267f8991c22dc534c56512709b048999302b9963156c29652ccb3aa2173332638fb2765acb3859ca799919a989b527649d6f17b11a2cc1ab26cb58c2b5264c911363342b996d69bb2c6b99673fc0cb5cd6519a644a89674dd4d)
(k 8 19 0xdf0a7a8a55454cd0875614c89793946a8b31ba04d9be354c99861dc4196b14e2cc55ace3ec0694e153ccb0a50e14c4cd9f90e149d735947d9392e21656accd96b272a9945276534d596f4c4a294f1fe2946094d3262bc598ab2d63ed6709d986302624b8853ccb26e59c7da8a708df1663cd8328c57cb385ac65ae259c53c9d9372cea69ba2ac3042c69b96f16e5cc6595f5c4a993f131514e51f630a059614a526a57c9f858d3714665cb795f2d62dcb38fb1be32d711827099a2e659cb28af852824460a62b39bd2c632ecfaca6e8c7192544065b3eb28df27658ca68b9374fd1a21372e669828a4da6e53cbc9a215329c4dcff1be2ca535913066e9e63ecb1))
(br 168
(k 8 17 0x9736d370358ab1b6a78d739c5f8fb1671b660c659732f60bf2e227d374ec0db1869d92232c4d8af04d94f1966d8bf1be30d451b659ca99712a44f8951422bc810ca1373b2c085ac573061b430d67514895dc2de6d835cdb1e65dc57967156a79530489b62dd3b304e529a1533946f89b85dd7712e2548b1e62fd3737ca78c11f614f30ce51cec18bb8c10bba9e7382e59b37c7dace0b14dc2761be5ecff13259c65a6ebb95f13718e354b585dcb2a6e7f93b2be6083a2c28a103e515371ce30cd496b2c657d4d36cfd1652e629e4ecaf9831a41c36b5732445797b32c5ccbc97b36cb19671ad0d6b02d09a72ca17e36c970cb2cc4dc6a8b32bc56a9e54c09b97eb094637c2c46a9129d9275dc18ebbb0a0bda6ebb9672c60b097f15e638db3ec598de9790fa9ba7657c5fd27534e9)
(br 178
(br 169
(k 7 15 0x2fc322494c5ad67397b1c26147d94a18e4d8ab1622fcc9b5615e2c46a8e11aeb58fb0d11c29c985070b420bf26c5594e2c4c18934dcc11d20928a61862fc109ab62c379731ae45869c5f96737a2c5ab3963ccbf93624e3853904a8c597e29c2fcd718e478749e638537374136739371ae0bab225fd4f19130e614cd97b49c33e6a4a797e5d4ff3745182e64dc9f16e7f9d23ed4d)
(br 167
(br 197
(k 8 17 0x2ac4d86ac9b374c188b0c09865acc98ab332728d50409993f430c558b324a3742acc139c6384c4a915e304638cb036b5a6e9e658830ccb1360b12ea6599315c3f8b59ce048b6e60ca51362c4738af6b49a9ba31c5f9e61cb11e6189913e5f4cb8e72c632ce51564a8fb1c20d717e31c3f96a0625a1326b78d11062ac2f1af1fe2ac20d97306218549772ea58c709931562b9820e7304c187f19630c7f8b518e3841ac5496f0fe32c5a8ab3953136c0d61fc196df9972bcb33065bc7083fc8108117e2c457b326b4729ba05bc816a4e08e535a488342b09362442fd9326e0e726c5796b1b664c59ac6549750e115e1c2c999f1bf0c715e36c73b825acc1ac60db2ea5dcc48e726c3fadee48688688e515ed29970d10799362cc9509a375630638f37042ada34dd814c4e9)
(br 181
(k 8 15 0x6588f14e2fc738e515e58c9119133270945057b22624bc8c49ca345310af1fe0fd5dca50913022ac23c558b131235d6f1fe608c8a9a1c266429c58ade294b984e8c11c236c6b9fe6eb4a0b658c4e84e9631b66e94505bc5b744749795dc17e36c951522c672a622fea684a8bf1b63942044789d3046454d0658b63a4708af1165cc6b8db375a50b7b2265c59cd699914a24c739457445b2f21c24eb2658c644b997f2f2a68624e91c25e45e4e54c5f314c20c8f39c658dd13a27c558ff0dd0af1ae374e72c47d8e1032c6b0fe24c7d8af3847994d24a51832ca68dd1524794515611e374559fe6d8da1b63fc748e106bb56b18bf0cb1d239c4a93a5e4d5)
(k 8 19 0xe1996e599f1f6305bf3320638963547db96624618c49b6d583fc830d48e13547f84e94e6586a9f6c9832c14670896e58749e6262534db5bc1932944493126e708dd0e1102264799bad68c622c5989711e70caa96f3a45293a3f4728708d51d20b1244cc9751c21c274979375d503b9460e134649dd53043482d4cb0a65ccdd0991ba2c41469b89917e2c46e8b51a4548d14c4db02f9c2294fb60c5587483a4c716630c9b1fe35c1aed1825ccb9736ac8f1db3ccdb3063ed63)))
(k 7 14 0xbf2f6254638394708a759cd79a11770d719662c5fa62b5a8a07f96f59c7995f35e6e8b31cea69732c60db1962b4529753fc2c474a625bc196bb82a4489d2614bca0d0da5bd312e2bd8528972fe6445899636c688254f31ca354708db62cb1aee177302306bf961394c48644b098936ce11fe9894d51537)))
(br 167
(br 115
(k 6 11 0x2d94e2acc12c231c0a61ac72ad65349a9312f6d598b26c53925694bd98b3262e4ab33404999a2956b29c4192a13629c458ab0c716326c45a627482e4c10729062e4c1a62374db)
(k 8 18 0x3fc9517726a5f4b09312fe3742c9615d53b2aa5ece11622ac7d8114468d5146b09532fa3ec558558cd19d3327fa9a03598b4ed7529a554bb8a69551565fc9b4c4e90ab3cc0a55d46a8cb8a52c4624cd37419a559771e6324469ca3ec04d4988d6b5bc26a5752c2554326358be9eb1f62bb06122669c21ba334be860e0d0b15ac559bd1bf2eebe8bd4c409149d7b2ee64cbc9a92e65d4668cc96117327c664c9aee7fa9a7499659c0c13062b9462c46e82f6bb88d2043f4831622ac9a8a3306658f30bcb1218969d612fa79ca288d2aa534122304668dd28a2f472979624a68b14c48f1aa14d26c358ab19a0989771822b9462ac3786b1e608126c37826cdd29a418a33066598e1311ba418558558d581ccb1dcff36c091332bb8c11752ce989c23344c4b117a3f40cb5dcb98d51722c4c49821362e4589613740da514e117a5545ac9d9ca5353136cd7))
(k 7 17 0x1be3953b1a63cc3f4cbac69b98b1f65ac9395f163294b3858d7716b49c588e74c435c798e935e1aeb389889b14a335371f606b4c7244669f667c6d8b09bd33219a7499d14a9ba765cd4d04a8892fe29d6b2ce2cea69735541f6528374cd102b3e2b56716e31c29d731e63ed4d0e94ed53)))))))
(br 158
(br 73
(br 126
(k 7 18 0xb2a6e5bc639f26b8b312a31d7b2da10c3b88b2e22cc5ece730657c5597256c7d8b513b30657c619b637c56c538a517e30c7f86184a98133276c9f8bd88927e69c2b53daf02bcbf56c6393f2e226caf9660ff53cbd96f5e40b953c6993732ebd8172528af54c489892e20ca6244cab21d4598ad4ec6f8c135cdd)
(br 124
(br 110
(k 7 18 0x13a4dc2cea386b99a5c4c19931d29b895322a99592625d4ca8ca97928ea7af64fc4582b2578b930a5d4459312fc6f8dd89f2fe11e274ba97f1725f8b31be66ab609b9ae60c74ada61cb7814a2bd952a66b895011d7f654369b512a9bab268cba84dcbf9752fd5b0b696f2b6ca835dbb11625c5787113a84c599312f256d7553d3b)
(k 8 22 0xeb9ae39c26c1a64293b1061dc588b335cc18eb1565c8f302fe68d552daa793730a7481062e55953c30a2fd7b10e22c5bca788730e17cfb54c1545fcbd96f36a65ca7ada4c4aa85796f3262f2989452da30d594ec9f9ae2542fe254a39a31665553b37cbd09b96d1fea993f2765695b0599712de5f443ab6564ae8159215952eaa784dca79595ec15eb685f3ed5316d1723fac9aea514c29d134a2e4b897b30e5fc9b8ad54c1726d59528aaca766b8ab0a3b9e11a5f429ebea625e43c98932a1c326cd19672b6654cb9830863aaea574ac857531055afe68cae95b5d4ac89115d2b6ca8ad214e903a46bb765e57b16f14f6ace58356baa9ebd8a354c2ce614bf97237d5b39c514529852e22b63a45b4608b12e220b425e4ac95d2ce29e56c27c4d8d76dc7495d2ce2b25e4559892ba5c4ad8b91d2e68ae03ca62ad8156a7ada9d8b127e5c4ae82549d32235c59da554d753accd))
(br 116
(k 8 16 0x36d4f26e3ac0afb32334568b117e6e97d16f2fa98a9e28e9baf611e564be9474dc9895e274598e716e37ced8df8e733475ab60d7ade61405888a6bafe2ea2c42f91e1ec9b32614d4f5ec17e57ab622cdd1560ab16a744188ff13e56c5699a75aa62b619a264508509a328e545851d4548b115a06e95916656cbd0bcab2544ad97d2eae0b2a2a22c5852142b636c6fade05b99a36c6988a1b4638dd5d435a844eaade3acceab22ccb50639532d4ad8ad5553b)
(k 8 15 0x9fa9e1d123c614518a76ecbfab609b54cd739c9d82549b1462745b8a713e023cff28a5f58313e59d4f09f1852c4b895d56cb3016222b4aa997d1722ccd73ac2c42a6558b127e56c5b97d182ba89107715c15b53c9d91e59c9f8ada8a6d9f62fc69cad95f0f627c528b10c10cd35c4e8b918614d53030cdb16617260cb39af5ed4f02bc8f2fe2746f99a3055b056cd7856bf8a79676bd0185f15e4d95b0298c169459cc195b744eb23d5339c5e8f303cc5c966a789f82d43b0a631d4f2de57cdb2fe51c0c2aced593614cc988b54c2d4b889f0d754cd186b8b32f22f2d69a353d3b3fcdd))))
(br 78
(br 110
(br 106
(k 7 12 0xcc8692be56c5985782fcff1d639c693a460818b224ff18b4edc52b608b2de32cff272b289d854cff0f65bc7c95b6649ca9e4ede500aa2f8c238b52ba94a29e30cd08ad9ce37c27654c4913b2f2595e93ac0472fc9505f94ab89120ff14715ecb9d91cecc9d205ed534dc5994f30c0af30ccb8a56c4fc95b4ecaf8458599474ecff3e56d)
(br 178
(k 7 16 0x352ad82fd8b5ed532e629cbc8b31960624792fc53aa64dd5930caf8588af32632cbf85b4d11863a5533acb7830c63860d8b2fd530c59732fe6a4b6aa6565373fc0c49967fae665c68466c578cb3cc2fc4f9f2ada621993123863f9af18e65d8b0cb10a2d4a99d656c6641c52cc2cb326a4d2a212ce5298919731236a69468b1656d315d40ff4c4cb182b783cd8b18b0c33fc4b9960c18cb3fca9986304eb64d4f)
(k 8 15 0x5c4ff3122c47599a31256c4c8d15643125cd531320b9352618e75c439d590b4c6a4a02c5891feae98d494ac8b1694c69892e22647399aa9b4a3044c93904a5c45c4c4a62ba8b915d2f25c4ba8e7495f515d2e2304738162ae82bc5faa67c99a3057571475030c2d2fe4e49502a684c69892e2715ad0664dc9a15b4167664d8ada6a5532761221227c9e91a2ac89969418b5ecc993f2be2a67fae218b2b2704adae259d5d4942ccb38a78588693d2cc86a5af6855331e4c41533e5a14ec4c47f9372761fe3169daa657d715d4a5)))
(br 116
(br 152
(k 6 10 0x29e3a89f56c4c8d15f57515a5b4ae817f31d4f2da2fcad95a5756513b2de7d47996515a05eab2ad93b2ba4fd8b0b99832765e8ad3fd55)
(br 117
(k 7 13 0x29e199244acb165aab25b49d8852ea554bc97d0b10fa798f93444f8714dc9a12fa7d4276154ab2b65ec4f9f2ba8d115a6682cc451f22b42b64ed990b99662dc2b98d3e4ec95319910a0b31bc438cb15a2ada13456d0332ad8832fe7c91e15b2ca4ecaf96e32c418b518ca89556a4d5)
(k 8 17 0x32c7c93f17a0bd5b45a9a22f662c559931962a4a8955065af65e4c4ada4fcd50494cb2a261d5b27e3e463ab20b9ab65e4b396f5f41aa5982f8cb1669f85f4ad9aa26c26c5998e2fe29cc198b2b6739793e5750c4aba9286a9250af9aa3449295d28e5995304d9562fd892ce54caf96f18913e478afbb25e46985b8d32ce57d97354d29f2b68adab2668ba9590b52b25555b1a61532de5b432a9e15b2a25f8d316d2de23c6995b334d50fa244ac9f29d832d4f28e60c3d93b14f306594a882e665a9e51c4d91e6b49db4206248531ca999a23c508a91622dc6f8bd0bf1665e4b996f2ce594a395f2a22dccd9aa7c955062cb999a2d55f2aa6a4a79594fcff)))
(br 121
(k 8 20 0x2ea64cce98b0c5aca51cc195f2f61cb316f295b5d5992aa3269c864d9d2daac8316c997131aac8ad2aa0528d62843e8872dac98569f2a798616f56ca999d2ca2cc184a51860a52daa79472be3365fcc5965070575714d697f2955b006b54dc55d4b694a5f4f966418b59460cc79375d4a38d88c75b4a50a78fe4dc539472ea19621c739651625545fccdaeaad936d0a8a0d78df316bf95f56c2b45887b2f2294b69592b61fc468c154c4d9970455f45697929c558342a99652bec195b3165ec609591625e4e753ceb155272664a29750c6b16514baab65c414a6394551d3134418b29eb295328e14f14e2ccf931e554b88c112e2e6a3986688ff15e39cfd)
(br 117
(br 124
(k 8 18 0x47abe5b4bea8a15f14a5649da8a13e09d94e0fd9313b23d4f5d4d29665ec2a653c572f25c4ae95b16216d54cb395b29eba8b73ec5699a2da0a9b425b4c316e56ca892a2b4418a78ffab653cb295107657c5688f2e609637c55b46cb98d15b7656d2ccbf9aa02ca5d5451ac4394e62c28a2345c8616c4ccada52854da50a702c87154cc594a255750c3276564ad9cb2be16416d714c31722c46b262a299a0d899912454cb29797a56d0b32b63465b5992fea28c1354d1)
(br 106
(k 7 13 0x332b689714a07b15a5f5992f24ec6e4378b12f21650480923d4f2e236a4ec60c3425c58308935260ca897d2e2cdab63125c53b5b4b3155171142b69a90b32aa624bc9a92da624599512f25896d12e68d5f2faa78086af9fe514be8afab653d3f32c5d42dd5b31a624bc9512aa59cb28ba9652a2554b3a8a276f48491965f4b88ab10e54cd116eb682ac9f8be8ae5c5a127613f2765e4d10b6b422c4952e2ba8831ecfb)
(k 8 15 0x5b95f16213e17527c209972be7fd5b2ce15d30c2beae97d276254ff156a79665ec10c57cb113617562ca297d12aad808626d8b2be4897518228408aaf9629f9962ce0c31ccbd89b15a294608b116ea994f3ec2a60062b47b34662d4f14607b2bc438a33ec598df05cc1227654c4a8cb17233a6355915a5e47b2c456414e62c85162a98b327606b5ec9d955262594bc810c98b325e5750dfaeabf9732fae497b3065b42aa595537a5a109291ec5a9e6182fa61dcf34e5fcc5ace175594b8810e47adabdab61ec17554cb298b2b657c26cbd98b29458b422b6ac819a2297d3b2a281656d38a1ec5c9df29462cc19752ca929796654f39cd1)))
(k 7 15 0x4ec09b2c46aab630cfd262304055ab2d29650b789b62d4528e9b95f0a28e6224b28d513e2b25f4b956c26e5c8d116609f334f485d1122e498ab69d9f20344669367cace1252aa5955915a3f46a85c8cd5155b0d50f9095182669722ac6857f2b2594bc8ad3e49f98316608f3e4bc8c116660d8b05ed7d6ecf19593165fd5b3454f39c488fb)))))
(br 83
(br 157
(k 8 17 0x564c89792aa2b42b434a529451fa3355930ab797506fd7f114438c2a6ea9817f684c98ff6ecbc8b35d45686dd9503347b2c460aea2656f53c2f4529b7132193654e2afe51c5998306b97915e2ccf90d73fd370b107cb265d53717ea99a3030cc4b2a166ba9f22fcbc8b79532da64cd788f1662de3344c8b12ea5e4d73fd4f374ad82ea2b4bea9e2aabf97934456c5989f34e5fc6b95902156d2b2c98b51535d54f3343fc5995b374eb0b107c87b1d62cc6e99a2857515251cac898b6aac8ab1a62dcd79932a656cc286656f16e6a4369850dd54d752d4a88ad1792b614664cbf8fb1a656d6f2a22a2c28ca96a2a6344ad8b15d485175554e9)
(br 169
(br 116
(k 6 13 0x2b624ab693f17516a1ec6e8e715ea799a17a1813749fb3621c359ae15616e2ac5699a2bc588dd1ae204eb0b70b734a1c45ccc73749fb364d86b15e3cc4b8cd1d62fcff)
(k 8 22 0x2b69f9722942ac5699116a3045b8b10b116e6b8b913e758c717e34c14ab394f18211e5555b15b09b1ae67cb99731acd38ad16a14c4d95b1ce5547179c0d65cc8518330a589810ad05e35ce716ae88ab2fe2ca5ccb682b567060cba8491ac8511e3054f09f90a3057329408f53c19092604608b915a5f45599ad29d62dc5e8a296d35666c618bf99d06c4248ad29485694608873acf33443ac2fe758f634c5f82ce3f814a43ab6e78473ac6391e0c722448899162694358cd1ce3ac4399335cdd06195b28a6881ec519591feb98b72ce2e6d297d26e0639912ca2287326e3fc9b66c4386397d32659c4588715e07369cc88a5334609f66b84797f0c2ace17f146b3b3634c558f326c28c5787d2aa2a4ac8c156c459ce17209f97379c5cdd11732dad294a688fb0d7b3e34eb395b2fe0d16bd4f334eb0b996735c08a4dcd39aecd8593263cc4795b374f9))
(br 173
(k 7 20 0x748568c13e4488b95f42b8872b2294588d796739c578bf26e0751ce2b57d26e63ce928e668fd04d9961bb5f4529712ca0b1594c88be9657ecc6a8a73858814ab2a8a2b4beb06758fd0294b5146a28c126217d514eb3ccd116f12e2d4398af1663cc5f8704c08bd32c799af2ce26c5ca6e3acdd)
(k 8 18 0x2b2619ae3a43896f172d38136e586331c478c33b63427f83cc9b0c6be8c89931a26dd5932c5f42b26ddbf3fceb031c69ade64cf905a86694a244cb2ce7f8cd8b31a671c4382d4669962645e9fe2dce907f8c112e71c6989b1866588b3cd470aa8eb336334ff29e5f53f06b8f333634c9b003c4d8c3594318dd9a7326a3a9e36eac9969b85ccd302cd4f38e30cf91972e6ddab268cbf96f2ca08f334b28b52626854f3fc08f2f45b95d18e668b10b2a9e4fc684b68911022344ca8e7f9d218e5bc609a23a42d4ff53c618971a6ac9752e25b44b8c72de544a28d34dcf332cb38e70ff2fe514be8734469fe344da811c3f99716a6e9451f22b5651825f4d0a9e758639f6c18ab))))
(br 178
(k 8 15 0x1955d4bf809760cb33ac5781e57515e688294610f25644a9f2a29250dd36a56c56dd12fe0e926c26c638d562c759fe1931ab61d8b2ce56cbfab209b17e688d72fea2aa60c9996ca857953564ad9451f6064ccb3fd732b698a8e09b0699852fe6e8f915ac5aa616f1563f4f915e54d592f656c04d9faadaea5fcb78d53122d5454dc4dcfa8c13261fe2fe64dab26e3581b6c997f3549b8fe51c694659ba3e47daea20cdb8638c136c79ade1ba1ba31c549b63ec60832cd52fe6943466e8599aa2d47c9fe75b062ac196e585a8eb1f231c304ccb5eca8bca62095112294d50b51d6354ff64c0e19226199716a35cdd5746f4449893824c4d08184a53e4b3a8a2ea1ba3047cb12b7b1618e0a53442fc579ff08a6e8c7694354638bf34a64c558fb1c43ec4d96f1563048726ea98354988af2a662d930e7166332304294f31aa3a5375d4ac97f56d4f)
(br 157
(k 7 15 0xc118e3ac6d8d1254c68ca8439790f623d9535c4a9f23f4758d29952f25fc748b553d7b28a0669e5306529ba1f4a28d51f634a758e95d41a23ec5f8e91b6355991453827dc7d8e968498ab6031dbb6dc569791327c8c11f62623e45283e4c98d63042d4528dbafe988fb35c3f435c6e8951d27c8db4dd592ea06eafe6baa6175332544db066474aea764c98b930a5459531e6fab62fe0ba9ba4dc688e926cc98fb10628cd715b1ba6d89f53d6f)
(br 163
(k 7 17 0x15664cff0b31863ecc996753c0b33754f1f637d5d2b617a56c654af16637c619ba3ec5c8c71a21845492a33431cce8c1172334a50cb2b62bc618c11025ec558fb18e334688df0dd27e305b52d559056cdf1a666d832a635545)
(br 169
(k 8 17 0x34a759aec58bf2b66cc3ac3223ae61afec591e57cb98759ae5bcdd18e3e474a9e0d09ba3e4ff0d518b26e695990689ba9c8c753c17e7f9b32de56cd0bf23161f63323eda51aa3042fe374ad9f277c558d51fe3edbb53c9b99aba951017e35c9b973644b395d172374a517a625a502458908a6e8e933a4dc6896a02d5cb13e6f44789719a39c57b126e8c11f656d255640d11aa35d672fe7596f1fa2b634c6a94f0a501c9836ed752b234cd104944188a4d8b91aa21cd739c16e1a16ed4f2b22fcd13cd45)
(br 175
(k 7 13 0x17b2fe6ab2a564c296f037c59b322bd7505c8bd59d513165bc334c98fd1e636c6596f565450d528a68411e738d721c332bd86e99d57431cbdab2515d10668d18cb1ba758294d519aadaea5441ecc598336631c79ae65997f17510a19a18332c6e9b70d11a4608cd3acd55e54f15b3ac748e71366cccf96663c6b87f8334d899606ab2a614d89967595962d7917215b3162e59538a614da8374d75e4518a9122294c298b2ba2e46ac6b32cff5cd3f)
(k 8 17 0x1311d66d8a8ace5fc4c43ed6f06f48f32d7f2f2ae8bc8bf8c72f2ae81aee59ba2ac638fb1ce3a40c9bce43b2a7c87488514a3ce73a62b7b1633e0f3b86c59bd132c187f0db03d8fe7fb2654420c749ba6ec638d132c7d8a30a535cc987e88536d6f5cc34a65c304ab35623c638ca9a514a374c4a62c585285a8f314aca9255bd7b036d67654c68caade5155b0c4c261d260d6f31a18b36e2bccb156c9818e376634c48f30d7515cb1d2b786c4ab59d8b0dbb4a6545bc4682dc9564d8b5ccf908f3162ce36c7996f654c68af1d2ada6e03fcdd1fa4aaf22e45a8a528a56d3f)))))))))
(br 163
(br 78
(br 116
(k 8 16 0xc6b9a5746595b2e66a4f299d5642f6988b79e116656d592d6575b53420cb94f4c47f97331c34264cc4a626995b0ad8e1072df89b2b224426e698df3323eca78b718e3fc872d426c0be7f89b1c2658b989913e66c6584f97b3fcc73756519a1662dc6986596b15e34c599ba34455b422dc7d861c5b89f32d5b2ce14f2766396b2b62dc7d9f2b683e47d8d32d659d6d5449f9aa1313ecb98e106fd5934263cb58b59a9594c1a62b793f02de9894d53cc715d05726253cbd2ca659673fca995b0598fb29ed093f35555)
(br 121
(k 7 13 0x34ca794d28a37c598b1a6e14f26e5ccad9792c432cb59531be56c2aad68f95e4ae92ac18658ce98d2ca65cbd97914556c56ca299d3e430e60cc997b2aa52a62688658af16622c4d95306fade2ccaf98310edb95f1c2264699feb982bc47996cb95b0c198d32cb195316556d3737559)
(br 112
(k 7 13 0x1865ea622249f8c114a5ac5689a8c714a2346095b32c30cad8cb26a574fb1a25a8d511225c6099305e8994c457993182618a71f62d637cd359c0c4bd14a1b53127e56c6095d0aaa625946093f326634cb19d3266342d56527e54c619a216d2e2294791a617332cb39372b6359baac8ad8a5312564ce9670b595b13ea2a62186624ac87d26259cda9ba304cd)
(k 8 25 0xb909560cb899d19d1962e4a985cda730d5909b09b30cb595b59c26c598d50b6af658c4c97929a574b2a9e04a8d50ae358530b6bfe4d9715ec458254b18996946aa769b8b982d53b2a65ccbdab2354c7021d9f5ec3f98319a31c599ab13e9b8833365cc7b34e14c6a9a65acad9f24d45ec2e64d98719a60c2ce564c181b09616ce7a9e0f23344a9bb0b3b4a354b98cd1ecb88534dd7b30cc982f626c7b0a69b96734cb585e59705892a4c4528c72e2c18166a7a6a4dcb699a0b15e41e4988952d40956dd735955932cff05c97912a324da9552ca2dc6aab630c26c5c9ba01a22e4b11b4aface4d93b2d665c31a60d452b23746aab60da28a5c8c319a15c18723ccf993734509a113226c5146a8da9da6e7c82acb5ace1835e4a296504c96f564564cd1fa325732aa6583353b19659ccb8ab09a18c4d8c91fa16a4d4b902cac3ae6659932ce26c27c6989b3269d9ba9b9fe6f8fb))))
(br 88
(br 121
(k 8 17 0x7f9fa2bcd3015693b2a56c654a532c358bd1366d4cc8ab4c56916a19632a295912f656d65060ca5136ad82d5631831565bd6929e5953733aa28a78b532e674bc95b2622b611e4d95f33a0832a4698b512a6594a19726e7c95b3f55934449c23c6186b1a6a993116665c0cb1a658d59306295314dc0c132c648d35cc0b2658b353c11e5e4b29969b9fe6e8638d326e56c31c69aca18e5e8cb0a995e1d44b9ba2a40f9564a6a4e614559370564cb374ff2d4e9)
(br 116
(k 7 15 0x36e1cc2a9a12be5747f8988d1214ad8518ff2b6b284c4850c712a25c5996b1a21fe6f9ad654bd012a9b96b2bccb2a62cc262b29a62f4dd15b037c6390e9889b5949d8b295b312ca9f931a2a4d899d03089121c6e8f297b1ba675bf142e28ca063953714a9122e887f9272b62bc0874dd6f2ca65cada624fc6eb6aac8658d315e2dc21c5798e56c2bc18e4386d4c537534b5013732c6995eb496502bbee70cff654d5)
(k 8 19 0x15e22c358a70bdaca534dd95911629e5e53b4dc23c23c2bd591662ca98a6e658b916716632c32c19f594611229898517222c5353b4dcd313b02bc8f33aac881306659672a6136618b93f45ccd398312a2d4529b73425a54f34e2bc2d86b1a54dd7b32607c5a4b295930e57cc18595a127220d4f06a9595a4b2a6e0c3564199832be26cd08ac96a29457cac99ab999603f936b387ccc1ae65749c99609b19f2ce26c7b306bd8b307e2b29d88b0b4b4265a6e699fe1ba5145a8a2ab665c0cd56d452cc6385149b33e30ccb03c8d10da2d4bd06d1873426198334a2e4dd0b98572f2db9672c6264cd4dc1952e5591631593125bc659725ac61a8a1590c19725656329a5a53710e5ac61a767e860cdd0b496f3747e93664c9d8ab2d665c061997396595b756466995195684afae622ccb1632e626c1326853b38665c4d8ab2cc58c0b624c4599b34e4f8d31369d9ba2d20b2b6eac9955cc9c9969b9fe6f8fb)))
(br 116
(k 8 14 0xa98560ae708c916e3ec55ade26c5795b05e4cd53c3e4af1c29b8519951522d43425a8a92ca374668b295516a0bd19ab699f1227cb2eb585a827c5497a37466b42265733fccb0d1ad607d96e40ade037bcab98e6b58b71362ad531ba2cc306658728b54ed3734c0d115c368af2a2595b716632c9b9732ca1bf2ca4fb422bd952542b49b1f63c88f2764dc688cd05489b1fe3c88f1c2345952142ac2a660c9d9b51522147d912204bd5542de9d85348931a554ae9651f63d9731363066596a638d59832d62bcad8385891222d43987b1f21893743fcb78e11522bd4f1f2b5853c9118e2d4e386ec4c8aa244ff5cc4d95b32cf3)
(br 114
(k 8 15 0xdd9712b29d8f34dc479861e66995b0b51922dc199a332e4dc9d84089b95366c2cee69f936e684a79a32acc18306564c6a629ba766195b0b71564d8330ae1ed590d665ca79832d634cf33444c4322a797924e1323063cc18d6b53c3999b23c55ade56c14a384668c331ac180a160d4f24eb59932de565bb0a51c262461992a28284f937e27cb29793561cc4d99b0bc8753343686ecb68a56dc6687313628d595cccf87c82e2ce9312d2ed98666cad87c8c353d834dccb)
(k 8 18 0x18619656cb78a518e54d83156165254a288516a21cad93104a9736acad94aac9a202f26694f4ec329672ca9b8132294cd1fa2bc334618af5653732c5c84dc5c99a21cd30b50d62ccbc82e226b426698e7c8618001255bb32cb1953276ac96b0c71590b88f95cc5a54f6849b81b2da6599a21cb39fe0ff32c34c5796f1160619a25b435a6e2bc7f996ac96b3ccdd1f60f25e8611a21a4a98851e6d089916e2d432c618bd6444680d6b59a656c45ace31c2dc798c70d318e32c6884c4c9b4e56c43aca528c300aeaa8f2448b515e344bd0d593656c65864461a621f4b399d1e4448873755915316e4d4468658fb0cb26a27c608b76dc4fcad93111a2dc756d46386589f04d986624a999b2d60d793e30d4f32cad81ccd319630c9a96f3ec4d0d319630c30c658a55144f8ff185a1334e1)))))
(br 196
(k 0 0 0x0)
(br 168
(br 88
(br 126
(k 7 14 0xa2963142674508aedb8b32ce11e21cacabe264b9025c572ca59c4ca6e7f8c337ca78ad81ad5b3365ac32a674ac8d6a79391565c8c139c7d87f8a79653065643067f8af4dc971860f660c61959005e47b2a4a9826593b16f332584b28d53ecdb)
(k 8 24 0xce98d342048a9a638664d759414d254c71462144dc4796656c4b8eb654ad30a0b795b0fa4dc850c2b2e5ac6d6544e82159514d2ee5aca795d2d29298d564bd05ca6e0a794aad8ad9725ec558db16735ce71962fc7d8166d595b57c7d85b8a31726746586588f24e704ce95368432c1cf71ccb9992e6f297933a7046f966afb061721c44a9b67586b46d2ca66415ead8a92d20b31ac4b86d19915a7045e8aa1054f0971661667fa6eca9d26a8654d713a3cc5f8c700da48a765ec4f8a710e638ab12e42b2a2dc3e8eb13a1d45f8953a46582fe34ab99973c2ac95d15a6146485946d30a21cd2ace6b830a5c895514568c7116304e70b927630a54c9d8cb324eb2946f805396353d9526e4ec851b530a59d452e66b98312a15b4eccb97319659c2cc6b860c8f2e656c59879564b3a6e6f818eca87d2d60caa6e4799737c85152274e92f4f9))
(k 8 15 0x598ab336b38c32b234ce70eb1722f44385149b8534ad28c439ae255671e631c69810a5c89b35c798cb030c7935c31cb915e528a9061b2a514da9732f44aab27c8bf07586b15e575590b726e2a4648a10b09865182ad4f3725ccb49a50d713656c57a6eac9962d660c0a78a67cad62d6a98731ac4b9532fa5645688156d4515b2a630c55a6e20c1862dca7b06564579972d656c608c94ecbf394534a7832d4d29e548eb02ac4fa7635c5798e3cc698e71925684e858ca795e25caa89d9fe638b316e14f26e154ff2b6658b98a929a2ba534ac9533e4599ae5e80bd32c8f192a79531563ac5b8d30648bd2bc4784ecf935d37394e9))
(br 106
(k 8 24 0x1632bc568665791822cceb2feca8166ba8fb13acc8bf2c62a4a553c6543066bd950c1b2a334d6ba284cc7ad65fca996b13e25c5f99310e2a47db6e7bce29370688b3654af8d254c1d6c88b317e528599531ce66a9e10e32c758cd166938df2c61b62fc1d6ca8bf1a4528df0cc9d666a76b48b90c931a594392188792e56100a315e6892e478146068df17264d832cce70b496360c25459bee7940e4aeeb09672d25fc36cb08b37dd990b09692cc1c8b919616653c5c8cb31b11b06569d62f545)
(br 102
(k 8 13 0xbaa9e2b25a4c2a6e16f23c5c8dd973655590415344ca6e065196cc85a8c599635a8a6f95305789b3e423c4393f0a524a4d97b1b6688c10a78af23c5c86f9bb2fe21c539361366d9ba738a1065a9e4ec5c9f604c4655d45c8b530a5a58b04ec870e2534b389d9f6538b715a2e55305a5751b6f8860ccb17264468868b42c282cdc929a3e8428930825995d42cc43ad2644651722ea5dc4398b615b5057cb308f345692b45c94d5ac598ad3a263ce09b934264531514eb)
(br 110
(br 197
(k 8 17 0x1e323c13ad68f91a26595e37c408799751be98a6eac822c4e97e2cc5c8db2de16c4f85c9d615915e15e528438db195750eb18213a52813a6593e344438db195651721b62e460a4a0d84f9a337a654b78ac9751545c8b79953062e46455357411e1cc609962fc738b920436c2d8b08b08d11727593714a17e7c8e71e53115c15465ce914a13a68c9b9932fe7c84089b0633f4c195d1f2658b90749965bcc98b936c2442745a8af32c238873cc2755932a664af96b2d2659832c636cae8b93ac4353c01b8aa36c7e83a47c9963446b17239caf5643265845cab22b4c195d04589b2fd5353c3a4ca8b916639c60a620579a2478db2c2324bf836a31ab25742d56130a6543799675a7e15e2b25d4c285d4b52f25a4e91825f84d8b937d3b)
(k 8 17 0x13615e26cca85784a3ac584655d4489530cb2c212254c688ac8d11826853732a4aaca37a4ecda9750c8b823a448ab2136245952d43a52517230a4c4122614cb172495611652ea614d096754c3a5592a6594af2762cc6f8b91f23cd370c2ac24c45a89d2ca16966cc29a12cea9b76244bc9cf24a5a49f9532762e4c2a6f068929692ba3cc738db0de89124a65ac235e5d4b3aa617529e658b312264c928df2769b8b97cc6d14a07496712e27c6489b54ceb2de2e41666096113a2de689ce2f45bc5c9be0af2ca494c293f37a2d623c9895d1e62bd4f2762e56108f1fa5dcb58f32b2122644ac9931e67496754c06b5ecc391e05c598c1026c9d4c4f31169b97e43809f2eea78c132c4395f17237c9d8db5bc6bc23c798b935e5f93f24e0c1172478e93ad53166059a9e529792d23042ea564dd99316a5a44597e304658db4c45c8df4ddbf))
(br 126
(k 7 21 0x1f5af11e62c2767c9912b22544b87b345451661d4564664d88952b2a298d2e4df16a3047d9271222bc0970970f65081508a254c5a8a2d49b1821962045645e8ba985316734da895514d11f6578284c5a8a4ec3d96f182939b6294304e7)
(br 124
(k 7 15 0x14a738b516e0b915acc9313acbc8bf1371363824c54d3163245b96a27ceb1822e4569962f40b7aea988715b1564b530a2b459427e518af14e529ce08f1021ac598274e0bc21465a5cb2954515a06129456a6279823caf14a2caa998532a2e40d6428cb0da27402b2144a8a330a538cb2d5453acd1009d0154d30a9d95d0c28bf2ce2ea989a2a286526c6085d4ac98309b32c4989f16ea29d61724dcc28cb2f4df)
(br 96
(k 0 0 0x0)
(br 104
(k 8 17 0x36a04389b12e748eb2d5990f25e414f28d6b2fe63caf8df0ba94a2f55326eb483a25ccbfaa62cc989792ea58cca84e9832f2644569994dd4f5945c8276da93a254e682f54f1b637c5a8b931ab78ba8b29b517ac8aa61b12d258c5495e2cc362529e637c5ca6eac819349c4daca5bc5c9460a313a5988f15e29c2ccb588f13629d4f2949284783099916325df71690c287d0b44a88d18436bc2274634382fe9cd12a38231a235b135e4bbee3245fcba9b10e8b0a59599095685e13066446d8a31be29d9719211e27432b62da9312d41c76c4b5b065fc29c5998b136b28cb2b4eb17e2f4072478c596625c6bc6d08716e16e5a81846b1025649d15225ca50a314e2744b86144a91e1f4b50f2342316b49bb13a569d62d22ea2fca531a2f5313cd45)
(k 6 15 0xb797a5849b85e8ad1d66d9530c298d3425d4a699526229cb515a648e7057ab22c2244359d64c4b79910de2fc538549992ba2456132aa784a999152244c295d4fc66454a6e5a823d6f2f4cb)))))))))))))))))

def case_4_0_2_1_1 : List (Nat × Bool) := [(128, false), (129, true), (130, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (148, false), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_2_1_1_closed :
    ClosedState 279 (0x40660200000000000000000000000000000000, 0x400000000000000000000000000000003099c500000000000000000000000000000000) :=
(br 112
(br 180
(br 167
(br 122
(k 8 17 0x32c4c99716659c6283423257768cad8519b318656ca89975ac24c15249997196c38b58ae8a924c6499720c10a508c51962d4ab54c1562a47d017ca163cb58de5dc5b43e8b11423158d2a20ab6ac5d97731e38c5dca89b31865edc328c34cb69a116625ca891e37d3b31c1bace97d1262e4628b3861c9313e5dcc557cc788701dcdd0ce5d863cbe90a684338a9172638df13ea99de1921ba31d530c61bc628bb9533462242cca9992534be88f05d896628c72ac718df1870c535e63d6b0628a1152ad9d52a25b55f0c69c1156224a118aa99860559422e43e8ab142d98b112e5dcb395f374324c52a25d870c6f04323c3398e37c3a6644a118a5b4c34ecf7)
(br 110
(br 123
(k 7 16 0x17623cb782ce23cb6976a996f24c62864d5f3226acb99a318e1bb68c3888716718ad69995dcb2817238887192376769765b463aa6558c78b308a594bb99114208758435ad595f1975dca10ca1dc598b911e54864832707ac2ceaee654d48650ee2e4478b32a42e4d49916b46d33c59cc899d04cb5a324810369723146495f2ce5ed852da0ce976134e98991bc449bb064c1e6788f2a53b)
(k 8 15 0xe98e30a992e63cc883f65c3789311e15225e24c9d95f674c78c913b2be54cc898f10e50b0e3142c2548dd8c906489103a338970ee549423157709d96b634ad863cd0a76614adb2265cb295305c8c91b43e8c50d50de264649021611723e8c9126187674b387f126224d4951284b2952bb8b585ec832e45985d5671669d8c50d32b633cf29af14231431eb38a118ad493218f10e2cca12ce31e2ccb5a76314d50409926ed9d352644b687d28463c614c959c6290a32dab31c0ce9675dcb19763544995638cb28c7063ca167465cb318a6786ecc788719d5dca118f59d5309718e2ccbd82edab2ca65d8f0710b663c59b420f62ccb18ce8b333ced4bcef))
(br 98
(k 7 13 0x1f77cc5588acc8df06aa765dcb59262d4248671be354c70f22ac1672ec6f8b315631d2f3bc6182ecc79771be31d3b3dc811a732e4bcb38c712618e3957319620c9796718e518722cc31c648c313e4bcbb1be1532be4989f25e77b0a0618df394449265746a80908a1c11126386a999382224ef2056d)
(k 8 14 0x768b31262d43b9d31c616659cce8a919654cbb98e18f2d6204c895d17631cb33dc24c558268548e51c66459d132679de1661662ac6597718654cc70be966354f715315668c2a44985d9ca1465f4b533c4585dcc72be5f4774af9a12fa5a9aa77ada3241c138a2c4d1b1a64463caf8ed7f47d1772a67041871f4b51ca504b7b1a2a5cd2d61ee1c561ca999e1d4418651961872ce57cbb8a33ea408519525a83dcc31963bce567425c648712ce23c5acb388f1666f8cb13e3bc61c8f1669d8e31163bcb38265671ee24c6189f19e6496b23411e548991660992c265c9737c4f8ef06194623c4c84789933c4d9ee76b0a354b9))))
(br 151
(k 7 16 0x715850c48b731459ada6c44c8d88dd186654b58ce96a264658e530a3826144c9bac38df2d6b080df704b6b0a3756713e33cdda7638223cd09810975b45b8c7050aea734cb9e516a5b4c2ac29aaa65fc3b45b8c938a5b44c97f3625ac1dace8df585510638b72eeae84495d31630cd898a6554d)
(br 175
(k 7 12 0x2da574a6951033ae397733cad98b5854106d1662dd415841a7362a9ada6297f2a2534186a69971727a9be0674b5192a093b374b69ce27660ca8830c6a9af3022854156c2de9d8a91ba56cca9875b4cb98d1f730c718bb9baa098b2a2534b3ac25fcf7)
(k 8 17 0x30e3bccb9eebf83beb7ad660cb88ef2cea8941062b2e2c4a68ed1966545843f96f12632d312da19e5346f8c50284dd14129ab08b71aa37d9d18a16a37d6d069dc365cc38679871125b46fac298aee56c16a1ea638c52d4bea72354bab0e53412626c5c98e354df2a23b5673bc18f3745c9525c54118a534b6b3a0c95cc639611121be6296d01aca91da5c4cf37465c10651b8661dab30665c6fac277a6218505a8df30e678c3675315bcad9c1061cb563c648b71be5b4a88ed59cf754c12e69dc118916e2c44c8d5574a68544c52fe2a4388dd39c18a35d5d2a20c5574a8ade374312ae86497b535670e29b15746e8e308135a2a5514c4b59ee5053b))))
(br 160
(br 167
(br 110
(k 8 17 0x57cd59950b2438b32c6049a862cc872e669cb185763ca89970b32c6544d49923722e42a464b0a6a4c8854cbb952b09513b41b30dcb0e3354334e21c63c648cd675751426a553033d9d0930ba3354332ec7ac25441925d4a8991674f59af5acc70cf0ba8a167461caf9d73225ec5dd612c6a18b324c584584d48b32a4449da544ef1755846488f2a66a4cc99527656dd32e65dca899105d4c2b321b4b92c20b25dc508cc8a100b2cc47ac25ccca85c96131e6a4ad9ab1925dd852a254824d7532e5cc6495b2a24ed39674151164bbabe644ad9736bcf7)
(k 8 17 0x2ee5a95b31a2745e82d4558972a65dccf1961b4609da16ab581bf7057b2b65dc5195209731c598ef2f436e65c4ea7664c45aeaa195b324b9831d995acce81e4b099915267ccf14616633c619ee3bced614a881d52a59d31ad480ba9525c8f724c2e8ef63cb5a725f44c9421261922ea584ed1531da30a2face9735dc770b995f1be2ee5ed613225a8ba8d485c8fa1959d3b49733c24ca98cd1be16a16a2f55325c6143aa634ed16a354beb3a37d7731e778b30932fa324644146548b96756b3521465f44cab615226425c698ab0de5dcb593a2d56131cd1))
(k 8 15 0x4c454c5b82d59d5846f93b0ed1be35c649892b6989720648d51464c55333c6b93b3742d4c283d99763c9a97d0930971ecd798b0c21712fa634aeb52725312dcc180b924cbb3de27c2e46a8b52fa335730548b916a6cca10a637d616746c4b182a48315b2fa6cd873aeb0a62a998918d0d9b7e3358539258ca69a92a216e6444f93156c0392a5872c62e4eb8ed0ee2346b8df61de70b91ae28ccf3f60a9b0e25cb72c6adac2a19de0a96e43b4c782acc499e38cf75cca186e45cab633c6f83bd75302a18b534428633c738ed66433a23cc5ae606d37c4ea865c8388cf17656cc498f1660c4b3ab99ee39cdd61419d1aca18df1cecc8cc98d33e65cce9d131e1562a43489939c5982ccc98bd2a4449ee6e8c78b50e333c63c599ba0b510619c4589716ecc8c117716edc9be16b2b6599ee5c8a15855f))
(br 152
(br 123
(k 8 18 0x3b46182eec393227cb3a725c4be96f09cafa2e6ae98d1125b45ccc39975fc3296f5943b99917f574ce8890ea951142bf967584b904c99761c6488b0b899e769ba0a934e638bbaf66c45dcb796d2d40c52c2cc8269856a49957419ed48dd19916e5c8893b46f9dea98bf96f0b086533cb38ab16e0b7314e75f418ebf96f0ae9615fcb79722fe5bcb99baa985a89b31a2ba33c6498a16a6e8d75dd4b063aba37c64953028dc5574c48c93142d4d71ba1972daa99c531228cba9511d55756f0c72a63b4649d934e6243b54b59d3b)
(br 119
(k 8 20 0x1525b9910b51a231430e16e58cd15dce713e9c9832fa5bc21c518b099d1b130e31e2acea9875859906d4c2ac24c81d5612a25c99d6e430e57476ac26c475cc38df1562ec584c296e1ba614ed265a90b097161c31e4985d0371725b9a212e20c4f8c530e6fa72bb85b9512da5f4614c38ab1513b4beac231e2fa5c4cf8b761c51824cd111e21c5c87b13661cd59be9cacea9989030e594beac230e30e84cccafa544b297f1469cacea98ad9bf2de54cd386b8cd8a96d50788d1722acb78bd61cad89f2a6b09952d44482dc4e8b524cb79be1ba7682de4e8452ce6fcab31e58c6b8df98d2de58ccf1be3ae58c768b92dcd15dd43)
(k 7 14 0x16a4b8c717223c659b66acb789c96d16111e544b79720bd4e4a896d16a584d1196a995d16f1ae02e4b566460b8a804baaba1714e4d11822244789b25c2396f172a9a760c7028d7f2da689971c626d3956cb098e2a46e8e31ae28c1ae28d8f2ba478971360d163c64863c649a223ca31aebf8ab52c0c3694b59b30cc9a32d468ada33a61471b12b59a9132b0975192a5817aa59baa8ade738a1)))
(br 156
(br 151
(k 8 17 0xb5870cc6b0e654b59c75d4b281be61d651a2735850b598e6e8c396b0ef142675712e637cf516ab386dc9705bb3a688990d48b53d6ceb6a634618409ea1cc1ed9d11a31e25c1a2218cf2ddd3285870b137cb580ae31cb71b6c396b59d6118a0df2f67a8dd2d65944c8688c511a22c6f9673065fcb19950e32f631ccbad6b686c5533465dcb18b39b13422cd6b5855117305b9ab1c636cd484c9beb39ea59461a9a0cb1ac12e3d8872a615d970d1b2e3f99f0ba9672f65b4bb8fe0628b911ee19534ecb09765ac584b394d38cc70bb10e37c598638b18632c26ad8f1bc5c8c50a116631418ac699763cdf94d2a268416731cb6995704388b92a2584689ea409de33d4f)
(br 167
(br 123
(k 7 15 0xb09422da5846286c45197531a5cd9d2a21c9324beace55aee534ad85c831a59977794b39bf2ac3797335eb58352126324509a1674b59ba14233a6959937210e23cdf973704f55d41772e459cdd372142674bb9673d4930a133a5dcb38bb1de37c812d65f5610c5535530b3926674b58b398a1c43156d0ce96754c02f2a58f5b4b59b12a26e887d8f61cb3977192a98e32d6031c6f2ed8f2d630d6d18a5346f9513d53b)
(br 119
(k 7 13 0xc71d718e31a30eb0a863145caee58ca68544c69a22c25f4b68de2f45c8c505098e1761ac3b9a22f45c9023966fcdd926558688584ab3457d29a2e8bd1ea2e46289f0df98d2b63157705db1eb385f575362684eb8634be96a3b64c8df5858724c16a3446f87b10e2f56134227ca68638df10e27cf520553)
(k 8 19 0x5ecc6926324beb0eba9970c797d24c65ac2a98bd98d1875b4c79514eca680f892ed7987386ba8c529aa985ec372fa6644398f196b68674c2b42544be9973ca274658b9585770cf13e59c146688dd30a65cc786e987584648b91992ce654d19a119231a684cb8cbac2a1956bb94d2b612e1753d4508b92a22f5af2c232a5f4ba95630d6b0615c117280cf530e264ce977352375752fab39510b38e3142be8c39a70a32ee234bf9a7634cbb1e07a63d6b5b53b03459959c13ac2824cb58c92cebb8498c91a2a19ba234618c796730e18763dd30bf8fa30dbf2b67a8cb5d435e2acb39ea5dcd4a9a1565eccf98f0b397563ce59b92fa5dcd0b0e2ce0d9aea5c99d30a5fcb39cb3725dcd097d61c13ec78d12fa41b86b0aa6638cb93b3a6544618cf0e08b591e30d6d29a354c506389b0f2324418bd24c2a658cb996a2e45999e68827c9710661c5a9d31720aed59973d4df)))
(k 8 16 0xdd0c51ae6881846b9a239c6296e12e61c1be4b98710eb982b6d898f16e688df5855334616156c0cf17a2e587584342b09ea314b51be030b86ba8b6963544eb98731a18732a1dc5c86118a5bab668a860ad94b2a63e9972e622d6b33a68c18d3155337c37c488a318e5ac6181ae6bc6293e54d6b07f30d5b2da0b093e39d6b19e2b6142b088d1363d4c352d7f3dc31c598b70c51532b616ec78d75ac8f2fe0b55b44c96315626cc094d2a267411ec382da47a9656d6b1566e85e89b16a584b197d18f18f56c9d8fe689ce09356ca88de85112e2e4eb8ab2e6a98c794d39c197584b530a604b898e354be8c506389724c1eaeb8d516a3145c96e68aa6c39a33bc73c62473ce089b16ec69ea39cd29652ea06389b5947b8b589716e3dd612a2314b90c50bd614b09a216a32cb989b0f27aaa65b42dc2a6544d12c23d4599261ad4337d67)))
(br 176
(br 92
(br 167
(k 8 16 0xc71a6284448bd13e18e1f43abd2774548411917259d0e4558b30f70b5b1a645b32b6177362644b38e32d6638ce88f3a62cc4c9673227bb1e19d25e2cc63b8a72c27c5ac698c331c7bb1e19d31c7b9431562cc50c4f9ded9b32408cf3526e41dcb29770fe2d659c02133d8706a5c92ce67d8763cb5aa66383f2ce99933eaf96319f06399f61d8f54cef0b38a157c674b3a962ac31d6b0d49b933a16cbb863906c78ab047b3a3bc285c16cd533dc930c315307055f21ca1877372595872ee6789f1462ce284a185592f1c6274d113e21c6f8bd99f31a679de0da30c11ea99652ee264cf3dced)
(k 7 17 0x7688b1326d46d8c31be57463831c68ace62cbd0b716b31c893b62d62dcb794617b18e978df15f14631cbf8a11a916e30465c4595116e5ecb58b58d628d9d0992ba50a5ea9a6a35c7b818d5bcfb99730e63d6b2a659c5b8618cb97f33cb3abe7ba960a9b2e16e5bd5f3566f8b38b782ec8919e2f4b7b0e37d770344b50da2dd870d12b65bcb29da37d5f3bd43))
(br 84
(br 80
(k 6 14 0x334d136a214b7b0e3945185a84119a76aee22cef29a29a5bc45a5e3ae27c30c5a8b33b46394d0274d199e5346589f2cebb8d58bb29a9794b1bd4f)
(k 8 15 0x54d4b0ef50c50cc58cb1ce5cc9a932c392f2a20b794631ccf9ab52ca992f5ac3bc4792f151286678db12e34c6094b3b425e5988f18f0a31513263e8cb674c798e3344b9d705988e778cb59c47863c478cb16665c4b99e1562ec598cf3bd4366460838a058c12cc2ee678972ea6aca988b50db953c68c0bb18e2d430ec796ebb89929aa19de4bc31ea18b318e18f1dace84ca867794b53c14f7641f1ae2ecb8859c638d353c57c5b8d750d8f1533065c5bb0a30ca2dc2283b8d718e26c4b84516e5a84d05d0ca72a9acc82b66aca896f3bd4316634697857d4316631e24cc70a30b7aee57d433bd4f6e4d11511770b370c2a2bb9536e4a696b53c2d4286c39510ce28cba98e22c4c8b70bb18e2dc18e498ed16ea19a27794b09114b1532d6a789b13e6385986f13e62cc33dcf5))
(k 8 16 0x30ca596a04794626ce706796a7b94325e6e835c76a9650ca796b1622ec2287131e5e85899a3b599058b1a5ec518dd1ce31c768638dd0f230c738b31be669a22344e91228437c778f72e652c57ca18a5b0a61cda9ba1be39c5446154329a668679da05998e2c465ace162c585a8ab0cf2de334689de2c543374771ca2ccbd8a313e3bc7b9530d318632d4f28652cf56645082dccf0cf2ce658c318e334286678c716a7783a659c6fa9e535b529650c0de5f46193a3344d06f1762dc768ca688a794b26a6e89795316f50c618f72965ecf56a499)))
(k 8 18 0x4bca322c6f9431b6b39733625ecad8c329e1672e656cbd8c329e2486f87d11635c9a9820df29e638c32d658c30c3eaf64297216753431418e28c4894f1ce669521f45cb3a68854ada2642a403c916b58c362470c30d8918256cb9644648b58c314f0ed085105d90dc8ba084d12a4d88a106d8924d4778c11ae1b6214608d76441dab3973186c49721c6604d88c718626ca78d1122284c96744c8674d116d2ce739892ee6c4678d71ee3bcb98679da0c15dc649950ed19297a9ed49ba06645caee324be96b53cc72be1521c60891725b8c92d6638df59cd882a45c8c931d4f4bc17728cd118e624c18df0890b93442ce4b9be5b9a11893b4be9de2f65dcbe95f2ba16b31d4b05f54f214c5977362174649894ec18aae8c918637d4d3dcf5))))))
(br 104
(br 160
(br 131
(br 119
(k 7 17 0x1630f65d4ae8b18b52f2c78a329a69c33cfd89958579302774ba94d31a6fd773165441ec63cbb85e58f2ee62c5e8d62e25e4a48fa73ab65cc18f29a2f255a8667d612b658d4f033cad8b72c2a18c59632a22d4a96e42e61aca78ba9812c222d4328c286b096acc8a10b93825c416a2947196e39db330a0ce0ce9612dd9f0ce518970b90f22a4bb3b4c7af20b75e4c18a18b938a2e23795d2942f25ccb51be6a8ad5255f)
(k 8 16 0x33c618712fa63c2acaf8354b0af232c608c933c0fe584549bd182644cf19656ca370c56c0c95e45c96e224388c157c00ccaf2e57914a254d48a3192304cf50d8d064abe14b65c5d463cbb8a329e52d6150cb9852ccd97338a584a318209128cb18cc9aa304a957ccf1b632d9f0b730634c17ab096335a654ae85a9852e6ea8284bc8b52dc2f25a89d142336574b99463f8d31bee18518d517a77c608631a61492845c873c735e4b71be16a2f25b8631be67b1aaf8db38c32ec38bc8a90b72fc3f9512eead93b0c90c5a036656119e6bc33ac696319e584c18c92d6a48bf29a5844b9c31462c86b07e34c5b8678b55dc618679490d62b658de92c2146584619da6ccc796b7e57957ce7))
(br 167
(k 8 16 0xc35acc78e31625dc4980de54b4263c7198714e0c3b3e6a5531426e4b1979276bd8bb99f30a5846089757ca904bb3aa883259d2be5ecbe9511822be614be98f584b1a867699e0c957cbb8a733e31c6995137c5f856cbd97a58cbe8ed05eb1a6fce18a32c663ccf97b57c1da15cca9b317aaf81bf675992c25c8af17a58cbe8d554c639560bc9435dd6114a6fcd39630bd973286ce8a12f23b4c7abe37e1ecbe82eed4ac26fcafa861a12a45d98f32e3b43d8933ec2c2489492ea6a4768a52855333cef)
(br 89
(k 0 0 0x0)
(br 175
(k 8 15 0x2c25e5e70cf16e5cd8d386045b3a5e4668a131634c6f8e28ed61c770930cea9a30e28452951714cf2f22041465c8af2f633ced25cc788645c8cf2c6bb8c696116a61cb88398cf5e4ae9420bb87e4735d4ed29a2d5791d714a2e5491f4c6946244c58b5302724bc95b0ab1422d42e4284528b519e1a5790b55258d05c16ade8bc9da0c3897245bd1da5d9d72b637831a5d4ccbd22ec8919e2d430ebcb7a75d6150cb73bc62ce487d07058b406ccac233c182334a30391360fc3b9df18265477c122c08cf714b58c182c69b3a13680c6359518d33c7d52434cb093b30e2f63596b1a71d30ba5ecc6b3a3e2a69d92c22b661c5ecb0ba658cb5164324b88519da6ccb0aee19769cdb98332a5ac2d5771632c27a4c786b27634e5857b2d6398604b18b569cc697b2c237a7c54d165f95e4e7)
(k 7 15 0x29a5457914d2a435cb887b2c654418e288224fb2643599d2627a4c88b56a4bc8146c7bce2f42dc7b0269c9ce16e1a933255ae61ac19e508d49990cf18e26c5eaf67dac20a96745a8ed17a0a92dc3d8df1326146646fbd25f5614c55309317663c2a4bc96e1872d4ab05b8ed6e461c9533c6e8cd1da58d793ba5345eac25442643d8a929a2f55b0b71da342342ce981392ba82dd5b33a664ba94d1da2ad6154d43)))))
(br 152
(br 131
(k 7 19 0x2c6c78a53667799934e36ccf32a35c649512ce37c2c23945a8db33c638d31ae5d4b69671be2c22dc5a8bd2de58c2f25ecb7ac25b42acd7aa2678d33bd770cf0be99e7180c1545772c25c4cf2d6768bf0b0932634ca8b51632c2544d9a722da34cb7ae22fe6656b06f2c62dc559bb0be18d34ed29bf2ba5c45a99ebb9cea58c33060b39872d6718e72dc7284c98a2fc3b54305f8cf0fe5c4ae9ce2da574e51daa586c4e195d39c638e35453b)
(k 8 18 0x448ca9795fc14632eb595e2bd832d6734bb9c31fcc3a722d6a484d8318992dc62b1e2ac7f2923245bb4a65c3097f18a5ac4d9512bd4b1be4ec2a263cb09492e2a598318d1925e4cf9514ed6f39ca19530d792e3ec75d391525c41672ba5f4b7949264b18bd544b88b505a8bd0b518a5b8d35dd3939c19e2f44994e13237c66806e2ac4b75cb18a90ab14e5c96e1ca2745d9da2c65fc2e8bb16a28c7bcb18bb2643624c87b1466553933d770585c531e4985c539774d38b931e614beb7e584c39952dc3065c8cf85b1224c9dab3aa60b09722f4628c716a174b696319504896312e498d714e5c8a885eac2eb8334991767696e27215216abc8dd2722e56131a17d5b4b78b696f5ecd096335aa899ebb85384c99d1a1584585395dcae8a496d2fa61ccaacea9a86778b3))
(br 156
(br 151
(k 8 20 0x12eb092663c59cb732a5fc584cf1aa778db0b732e5ec33a6e4c18db61d6118a7a8bb8d88e31320b26446557b30665c55afa6b4cb9bd39a6d46e8c56c4e75ac33d631de1865ac518e33065fc679631ce1975ac679770c319e1af5e4e74eca50579ce2ac318499d330665c718a32fe02c94abc8c539d3b2c6408ef5b4a9865cbb90258c678274e73164c8bd5845c4c59771ea2cc6497b2a660c2e25b9a918316b5c4518af1927398e36c3d46e9911ce0915c4778c738a26464b4660dc359c58aa206fd631a660cc89792eed3ae639c0a71be2bcdb3525d4da98319263c77b460c52a2c88e51ea32458b7e0c9544c79ab2ea64c39d7b5e56753431465c40ada19eb08b929a19e31ce30990b51742e4a697735654c93049aea544ca94d2f4c78b69531722fa63c5cace6a9de1ba54463861ca71ba1fcc33d54f)
(br 131
(k 8 16 0xe316e544a699e0a359cbfac258cc39a717e544d9afa5dca69ce3d41a6618c39de35c718e502647d1a6674ef1922fe59cbc9fb16d1a6c7b062cedf98d34e6c4c29612f2c786b9832ce31edf893132ebae20bb9de35cb714a324c18bf0bdb725e4bbb1ea69cead8db02f2c7ac258ca88d71b637ccf0cf1b66fcc69512b62f45b82f4df8610ee2e458cad9322b6dc96e1326e5119bf33cc69debba8606797d31659c5797f5b4a6a9605f462afe36ce71ea30c5b8b15b55131e50d3b1770be8b55dcb19de2c4528df1925341de6b4cf2ce294588c91ea558e31862da5445e8c34ed4f)
(br 167
(k 7 15 0x5ac151324a309d34ca68cb3d4be8e31621aa2f42d6648571aa394c79771ea9d9be0c695b30a29d6129a5e9492fa05dca324c970b38772ea645772e658ca69aa29cab3bc1baa994d0c9b3a358b31425e49d94d2a45b4c517d2f228cc796d2c6a19ca5441612646a9755f461cc699f1876ccdf9631612c6be97354c16d2445c98ec79de38ccf)
(k 8 15 0x534a885a0b528d8f1a65e46b8bd0de8b91323141f44c8c575c5492e35c75cbc86b4a16f46f0eb8fa1d7074d71367396e02ed9d2dcc2ab65842fab999e35553025c6f97a31cc79265f42ac5d9d717a09314e5c8ca9cb0dc9904c9950dc56cb1b7adc96e0bcac24c85b4b18d7545b931a67a860c7192a885b96d32e0c5694be96d32ea58ab3063f97b2762da63c7d99717f2da54463ad618f2fe3d9bf18e24c635831a51465d4bca9a15128c31a2dd7129a60cfb2feb5ab618d65d3b2bc17129ad69513ed532865b8a19b63245e8e31ce6f837c5d9613de5b80def18936bce187b16aad9a301bae29852f47d9712fa49830a4c97d6fc7d8b88bd1ad0ddd7152021bba408a72e4254c68d517a5342f462946de96ea9817a38de3456b89c504c96e63c4da9a61ce73bd67))))
(br 186
(k 0 0 0x0)
(br 168
(br 189
(br 164
(k 5 9 0x2a6b794f00de5ba0e7196119a5b8c51a6778c309b316314679ce2c55f)
(k 8 17 0x1529d95318b2e2374738c59da9797328653c362534f51f633c6b8e76fc6ecaf9711323ecca8a559c679712de54caf8a933aa696d0518a92dcf53bc126dd8b099133c6e8c91b63d453cb6a761a15dd5330639cb885c8990990d2644ed16d2ce738c91e92c2324b89ea97b52033a54ab6a69ce0b71c6ad93b1b63747694341c15a5486c58b584dfa5e07a982769b12be31c628fb53c126b0838aa695d3ca62d6126476817ac8899332bb9832be4bcce8a52e4d08af8a6899654c194f14a5c4b680d2dd8996a4c195f29a15cb18a52e2679525f4ef6e42be5accdb5a5b4b88ef0649431ae3bdad2da5fca78e26d43242cc639972de35c97ae23bca1b3a16b39c29e9d814dad32a3bcc5a5e7695b19736e69dad2e2979732b65fcda94f6c47d9432642bef49835840db4ecadade1ce3d47795d57c167324529d31b65c45bd3b32a62ce71bd3bd2f53579))
(br 99
(k 7 18 0x1791525b85a2555b1532da1322e4cf50c2b67795b3bd431921fd7729638c5796b2dc5c46454d3565fc09975d7f52c6f9ceb393b1771be38cc193b2fe28652ccf162838d71860152b6a867799e0449ba618a5126b58df1c64ecb3a9e0e3b322a45cace5f4bc94f0b89952dc9d97f29e33ce300997d4575e42f231457224c8ad608e644648d19830991916a5af09b25df9386b39ce2c4618658df077ace5ac5c93b1a65b8b13d52f)
(br 216
(k 8 23 0x584ae9712da1a44cb723821cf12e2bcc899d29a9d8cb41ca18be9de0dd192678c353c5c411c39c5b9c11755f15e274319bd1b65acc88b7192738a72ee25c2beae9da3d53b1961c6a7a5ebc9e90c999b30639cb098b57d490bbabe4bc3257f32a05b9327792f1744bcb687392f174718d769c5dd911962eea782e68397757c1072e6585db57c7319608e978779491f63d45f8c325e5ad4f25c25e2fc67850d7725e778fb1ae38c4729239c172bb82fd0757c7310725e29c618bf53c0996646495b1ce4ecae8b95dc6f4f49a72ee5cca4995024c6788ebc9ceaf8cb10753c1bd34e33d7957ca7877aee9789ee782f2524e757c6594f0276bf96b322bc9ce2dd2f2bca30488a1644a78c59a935e3144889d17d1ba30cde8cb2e62dcb58e99732766f4ed5e47d93215f1f55dcc196b1ae838cb1910e280458899196979730cf14e5ac61a9e5c862cbc86f3065cd5f5247f)
(br 225
(br 72
(k 7 12 0x192a695d57ce72fe50c53d7d16e69d772e260caf9de2766dc5798328658459c579b31eaa6a0ebc85c8c91792dc15d5e4b0abe3bce70b95dcce9a129a62cc189e2a45787685797f5e45c4a91fd076e454c2f2778e72a6af94f18636d49)
(br 87
(k 5 11 0xe39ce4bcbfb3656cb9abe53c838d70ad9813467390719653cc88416cd9535fcc8a5e35d67)
(k 8 17 0x2ce68cb895325e524524a992f15a2a94d04c8aade9b339c718cf1de3b4b71062fc7d8e71de249ce57c448e319e19ea78ef1e4d08d70daac22b4ce949154584e299515a674a487a9732da5c44c8b394f2e65fc77af25244917f1da4ecaf8afa9e5ccd08f2fc8e29ad32a2b4ce8448ad33a524610ceae219eb099515a54b7acc85c812932714d09712da13253579292ae8a49712a64bca683663b57957c658d72fe4bd811530b8fe19b5e4739a129213b25ec888918657ca7839c76aee68cbf96d2e6129a1034af25fcb69732fa6841f0b0af25347a892cc82657935254c978ad16115a674a4b321ae39cc89c515a5255d154264a48a4812a408a52241c99d162525991842eeb097f2f2264a93425f5bd0ef18b2e65dc67abe54cb38cb25e5fd8117718b2fa5dc67abe2da978cb29e5fc1cebb8d397719e5cd5f14f4ed0713dcf)))
(br 183
(k 7 16 0x3b4529a52da6b4b8899192dc8c59a729e66cb689dafe5ccc8b525f419e5fd611da50cb99952da34e5c46497d322224644dd9712ee654a6bf25b4548bb95f2d64ec324e71cc490f519e2cc5f8d71ce3bcdd94d2e2172644448bba9e1b8e75fc9d97d28653c838d71de5c4b995f2bc52c9d8648ed2e662ca91c6374af8e63cb3215f62d49)
(br 213
(k 6 11 0xe71de2ee97aba68cb392f3162446497d17f1c65cc6786e8e6cc94973c50c9d8cf067aee5ad4f17e2ce53cb58e74bc97)
(br 174
(k 3 3 0x342264b897d)
(br 204
(k 8 18 0xe22243165fc932e629ca794319de716173c19e3bc3b46b8ef1fca7b9e39801a67afe29cb99fb3a60cf1eabf98b29a50de776c839492e653cbe8c92864ecaf9610dd3d4dd94d76c39ca78ef25e5dcdd94d0ed2ce53c7ece33a62ce5381cedf92633ce98e325c57ca78ed2763d4be8fe39b9e32a29e644a18e35fc0cf69c65afe62cc88ce0ed2e4a693b2e65b4b88a194f224a48c90dce7bce248af006e3dace739072e635c6541ceb39072864ecaf94f5fc57cc596b3a64bc5f54f25ca6bb6112644a7869d7f3166446712f29e644c5811d953223ec769730e31ba50d4f25c4ecaf8ca9a3342a78fe1b853d7f2e65b4a494d28657bce1323241c9bf102224128da99529a5b46197d07cd08839671c674c538e629a3f8be8a7afe3bcaf73c79)
(k 7 13 0xb395f292ca9712da2e2534978c92da5795f372684732fe674b69a329a4bdcf2fa0bbbdaca96d3225f45ccbe95e16b2e2bf9732fa2e257cbe833d7f2fa57c2e2be5f5cf1cca6a9625e68cce884d7f5c46b4b995f33a2feb892e534be8ca99120e53cbe96d2bddb)))))))))
(br 175
(br 115
(k 7 16 0x1926cdf95e4ae96b37252cb08366cead66e4a595d1ac366c69611362ce4583996e3e8635812e211cb59610c696e62ce295d2d65847d06495d5e4e286cd615ac6b8640a32245a9aa17b6040dd67354de8cd13a238d30b5126634d89711ac2dc448a913234c7d26cb58c28b52ba634c5a96ca8c502bc5a98a5c43fb1a5e4b099e1825741363e8c571426ca58353242a56b14b09b7146996b294e5)
(k 8 19 0x608629c6584970cf2d618d1661fc932d6728f501b5d737a49871d4d0e2264b086f1fc654b884714a33c2d4c538cb737c0ab324bf0c91620fa5ec598a112654837a5f8a12f25297b2c23f99e5ac6981f895126674488a12d45c8d515a294b70ae9422d43599e2ec699c630c0a18b31fcb71862742f9a62c4498df3d5070c6a0e61cd9833655a0e28cbd9260b550c2f8e32ba2c2e29b710710712e2b46f2ba5c4a53266782e4c097117e5ed8d1422d437961067922574ca85d8e328c4db7a0bb3d4372bc9a70ae67cc98bb3025854341c1bd7849118d1521e4ae9615ec6b4b09c9605c518d1670fa5e4b90cd1226947a8c50bdbf25ab7a05a9b128cca8b930ec6899176334b08ad41de904b8ab16a4d85ed4d1818046045a8211224098b30e1be3d571372c68b38a1585d72dcef))
(k 7 17 0xc6b0ea985c56b031a5e54d294b5b4ead96d19e60ce702d6d396e65caf05bae2a5818130e5c4fb2da5b9971b6a99be5ec634eb9993e22e4ca9c738a1ad6346f5cf32e67d8116a5b4b754c38aa699110232a3958339cef59c2ce738e51ea6bc5f96f1a60e75bcb68b75ac31a16eb89873065ace756c6d94341c1a67a8df07d9be061c6f1625498d0fa1fccf13659ce505596729a5cd8d2f634e0d5634a52c22de4999e77aa638d4f)))))))
(br 152
(br 118
(br 92
(k 8 17 0x609592aa624a89611530752dd770b66688713e5fcb78bb81dcc298d2b2bbaa6678e51c637cef2960678cb2febb8c32ce5bc5aa96594c1819232d772dcbf96f027c67b32594ceae6585511991611a72b24c82f16e679671ba3946f9dea98334b719d33c5d8c34ecf70bf96732cae8dd0b9aee5bc6e961544b58e516930a6646e8608bf97b544b2b2a05097f544c3996c18e51de2f65fcb79a50b7ae65855109d3bccf54c2d4264c90fe30a5dccb1de0952c2bb9533826b4ae97f33d433fc0ae922634b18cd16a6799f2debb96b06daca5bc2ca584db1de2c26b4cf146bba8630cc1816e678af13637ced8bc87150c448a3186ae99d2d20cf5fd514ed07)
(k 8 16 0x3934a3745a83fc83aee36c6797d0e719630c4c8dd1b131a29cff16a33d4b624ab1425fc468d310e59c738b71f62cc5dcbf96f31a26d071beac860c2dc5655154c9d9ee34c02d932a899637c5d8b70b75dcc3ab2394348791862254b32e2ccff151282584b197b2b2839432c4bc838ce715e5cc4497b2862dc508cb033d515cc448b73dc59830eb99852ce6596f04d8cf54416e674dd97f5ec3364a86d544cb54cb58b30a30ab0c6b28cf28214d433fc19ebd8af1362fea883d0e263c6f9410564b75dcbf96f34659c62439cbb9466555152c0a0ac65449533d4341cc9))
(br 114
(br 157
(k 6 14 0x1435957b17227c4599717e0bf1365caba5a5071523dc618b6830cae8711beb78c2ace7b97f54c7382de51952366b695d33e34d4b)
(k 8 17 0x30e548bf2fe3ecb58c139c618d396b5240911461be284ae8c530a334b92f4ef18632437c5ec2fcb163c658df34a4e45cafe6196714218632c5f8cf1be649ee16912233ca72f62ec6f95d11a15d2fcbb8a92d659c508a75b459cb58a71423042c45084b9826798a067952539de7faa62ce32c7187f9071ce4d85ad591926143fd493144e43c8c91b454818961ca918a538fb1071ce5ac628c9634ae841c4f1ee29c7d99f2ce2a5c32441f632a734b5b1268d6f2ba2da6245b4a4b2a1865bc629735acae9fe41ca352c036b1e6f95d14e839b32fe2a4778ae8cd865cb935c549a75fc0ea324b91952ba5eace7f86d8c90b296133c594b09b652c5d8ef2ce35c1a565464aca584ff29c1625389f2ce16131a324bd0c67f8c119e6f8fb5dc0df3bc4d95d2f4648bf19e2de59c197594b0972314679be574ff54d43))
(br 127
(k 8 19 0x638c35c4a88c90c796f5856b0b0b0ea081caf64d8c532e1ac3a85934a30e5acb8a721c46d96d15118a0df2d62d47f1362fcc38c318ab48a8a72588ef031d7b26cdf96734a1466345e9952ca7788b0639be30d512e41be5ac6198a21c6396734a59437c618bf544c917138a5844582e4ceac25945a59518a5a83f86b0af12e6d8c9116b58da8b08675ab5a445b0ea0952a98dd96f31e0b337263d651822c44cb2a52c59c2a5612da09b2c254aca2fd7909b0b919e31d6131a3242f425c4d9725e464aca13619233cb7aca584b6aa66f864d6150543)
(k 8 19 0x18a05aad65c4cfb326a4a91925b4c6a964ec1791369c8c78df97f11eb5a964ec6d952136136498c51c6648df59ca09ce50ca98a1054c4daee58cb38df2f415131ed49392ce65cb7aa62fc095142146265532a25bd77584cb8bf33c2fc5e983102314b79552a273952778b10438ab1261bcce9552fe5ed532b652ca082a4931921df38e65c9c9525a44c9b71721524982d2f6ae664865caa96d2a4a88c52e237c31e548b93ed6f0a91be2c4649ad2e2bfaa615528254a766785443ea69d771925054b1674eca939cf7))))
(br 156
(br 122
(br 100
(k 7 14 0x544a99692b62246f1a62d659c5a9c629e11655af2a898113218a7289d9c630cf71b62dca999631c5f8c314f34cc18bb16a29c2a250d5336c53ca195930252c2ce51982729fe17e4ec57856ca8a9e5eca194b34c4f8508bf302728b51b62dd0714d15929ab38c32a208b2c6a8af26140a1564bc9a6394c28911ba33a3755153d2f)
(k 8 18 0x1241a6638df5ac5f9532b2a785654f0a998e29d614bc1a6ad93b41c2a2524b096937c37ce32dc4881a6c88b396b186564bb9615452f28641cdb0b49792f6a78a58a79892965d4b489130a524ab14b29ecab2260ca99431430bb979264cb9c131a5adcb15360d6106d91629cb58c31be694ca8a7af61be32c5b9b532a638a3544ff05acd31be63987060ca116662cc715e24c658df1ca9789d8b31528389d8e316ab5995116264bb96329a54c6185b4b537c549854bc8396e161264c09512d630c06b132a7b2e6ac618b5306698a71432a60b72542c89735a5346996a14325c6e84f31cdf17618637ce53fcc1))
(br 114
(br 96
(br 81
(k 7 18 0x1f62923146e99517256c7d8e6a189b14256c7d8c332a5f4628b90f45241bada8b92ee5f4d0bf23141c6a799517256c7d8e62d85dc83a9e3ec3769450c8396713274cda95b1f620ea787f9071ce4bcd08caa6a26c6286e19e19e38d4f2b63ec737545dcbf8fb2ce35c838e76ad7b25c2ce7f92f29a314a195b20e3ec33c9796753d9f)
(k 8 17 0x2356b32a3ec53c9796119266c73995172374618fb7e453cad9530d750c6192f16b4d44d86e0648e718a538c31f6fc8538d734659c83867a9e3147dbda16b1ce314a71863edd50e714e35c7f86ba8630c978ca96b4d43767c18635d6b19e41c7d8678c32e63ecb38e320ea792e0d720e39c314a70e725e3fde70a799e35c738ff25e1fe9ab6e26c370a799e35c7392f1fe1ae3fcb58c34d44d85ac7d91e30c314d09d11f6644a18c929d9f0a719e50cb58fb1c626c6d8ff1ae56c73029d2f20e6596b1f626c718db58ded1c12ce50ce88b92b2374ad8a18fb1aa30c4c8b93a23744d86e6743826e56d2e22e2a48b92b2f694e3747d8c3132654d09892e254cc28b914f5244d8b898967de769587))
(k 8 20 0x29ebc99d2b22b250c0054d527d5b33636d792b2408512965259130a594102b29b12b21531fcac97b60cb48286bb97a2fccb99f14627c6b9071b6024d877059d1326f4cf8a31ae564da9fee5ac20cbb62a794b1f650cad8ad9433020cf17a5357b069af6a795b1866cc6b89b534a59437341772d630c7dab25a4cba9e186ad9436c4c532ac883e2acb6a50cb199729660cad96727614e2ce3dc6c4bf18aa784f9f650865c61a01362a798117750c6d95b374caada15b60ca189917a09934c2daa795329612c6994336235c4c99e2f4a10a795b5a419ea79530cf50cad8fe19e30c6b95b3465ac6d983172bd92a0bd53c33a9a8a91f659d5329615353c838d72ca3ecb3a866eac20b933aa994b2b6176b38c516b0d51be6955353d492c41770de3754f2b650d792fa14f5e47b5ad2e6724beb425640dd674caad2594be9626142ee1be839675e42f25ac6f8e256cdd1622f628d49604c9))
(br 110
(br 100
(k 7 12 0x2ce0a59ae2cd41182548b926a2caa18c5059c991be58d2f0d59832ee73ab65940f72a4c289b2c6d083dca95046b4da97f3265ec9daa2a78e5a86bc89d98325e56c6d88b0cf25e37ce71561be2aca58a8a820a92d263597162694a8a9e7b8142678b12a263d4f14f2ea5e42299e2ad432a2a09831432a26f8c33fd9d)
(br 96
(k 8 18 0x6fa5ea897a52c839411b656c2b668d352f64ecb18c52a20a92a222cc697b5ace28db16ab38df0c34bce702a4af39ca78b111e35cfb2ee1532d65b41965e8d71aa39c3d8c084d8d31664a90e35c4bac25b4a896214f2cc319673162c659d431d59710c518a996b14f2da25e50ca7af624461c5f8a912e34c598e71aa63b2e28c2cc4d8b10e71ae2fca36ac5709b09b152135152b0aa61c4c0b0e28c15350c388a92a2b096d156a7850d612a22c2a78e75049306988b296b59430c737c143754d494b585411acff)
(br 88
(k 7 15 0x14f16d2d22a4c09412a61912a6a88c526a5e95b33a31e52c5853518a679ee36c9786b5673621f4c197a4d4b1aa25a4b885dcb5a9665c6f85996732263d4f14f50d6d2a62a230cc39692822ee54cdc9bf34e744b19a132259ca8a9ece86f8d08cf63cbb9f36744c96717a5ad4f1c5043971754c38a12a2ce8cbacea98d70b5ada58cc79671a6a58544d1967126bb96d19d2ee634b38bd53d43584ff)
(k 8 15 0x2f2d68bd0144915e4adb2236cc29752ca2ca60c1b43eb825ac61835c3e9fe36cb59b13225e8ada6a0bd156309b139204297aee8714511422f4a9804388d217a61419e3fca9a8656c7da6a4cac21163ec6190729e2ce4bc679652c65cc7d8c36242f237ccf29e5ac6186b5792c24d4b19fe4caa20cf54c14354cbc9512b60b0a8667926778d727636c197584b18671ae634a8a8652cff5dc18f2ee634dfa865ccb495133c9d8c31b68386a854cef1f60bd72cee95133c9d8e324c6182cdf9074cf1322aca88a30e23dc76cd38892a438aba8b2644ff53d41))))
(k 7 20 0x1021021027b8df306ac8d705598f5654f34a604ad9d52fa65cf72d24d4978db2c42285343090260853da13024d4cc943080591056d91135c1332314810b2624f49351521631eebb865cbbb9a6d4cca9ea09725c57905485b146629711fe0fb1be362a79813dc548db2c461ada16d3dc778df1531b638c5a82e55337c264bc8df2867f8ef59c16b07e33cc51365b4f72f634c778e353d49))))
(br 160
(br 118
(br 92
(br 176
(k 8 17 0x19b0c1aa65e4cf30658cad8cd11228c438df3bcc98a198b2d66acff5dca5836c6f831ebc975312c397733d433065ac4b97329683832cab31e37c618564a1aee704c6850cc29991761432f2838873bd871f6c799e5ad4f031a7b9831825e4c332e38cdf156284778bb0a99de2c45781161f8a141c7f98638c609ba0a13bc6f8ab1c616a37cf73342f22cc6e88d2866f8a105099378ce28e28ee2ac6689723c63ccc8c78e318237d870b527455a0e2f633e6f4bb8c12965ec730ab3dcb733d5f)
(br 110
(k 7 14 0xcf1fe545532c6b99432d636d7727656c1995d4328c138a5dd732861fe33c478bba86c28cf8c2b0e1a430cdf1060ef354678c33fc32eba8b51aa1950989b30e5dcf75e55f050abe5ac6d819efc8a315626a61577186afaf20bc98638c64abe5dc57ab618f33c2ea2d4cf1beaf9512b6a1a0e1223040051f4dcaea1045a9522ea354408c12a22c4648b21ad1865d4491626445d82a6ce97638c6f8e21752a4d51b54f)
(k 8 18 0x1873bcbdaa65743dcbb87d316af969016e24b3a668c12d65a461ab64ec0731b95dccf19a28d5f2f654cd495b50c35665ccf1be1e471883196324a1832d6932219a15225ccb8df13a0d42a63d9de678cb19250c61016d5333c6f99d37232c33c65ad228aea19a764658591c45ccb5982a78549ad0f254414f2be678cb1b6dc9773b268d6915f664067204598a71be2dccd19636c710678cd18d30a26df937230aa18c32eeafb1218d15209f37da72c665cb98e316e67889146334bda6a6e461abe0288926795f18663465832466abe56454936a7aea2d2063dc16d43a83a2942d2c38b7134a90164839065dcd284d41a8055f36a2dd9915b1fe1063347186f96e61c2ec718a116a5a50757d3535579)))
(k 7 14 0xa9306574af84d9352861ce6a42f98729e2bc8395217333c0af19ebc98b186304e7010629af2c2828ccf156b98b33dd5f0cf1520a626d7908750cff06791239c4d8e35e461abe37c578b486f0332bccfab60af952678af176544ada868385a4a919d36a635ad0af0679522f657dad2ee50833ca90a913630d5f1be38ca888ebc819e5490e15f1565481d3dc4d9661632a2679ab1465ecbb95350d4f324dd))
(br 110
(br 100
(k 8 16 0xc719ea798b2b617928c5da6aaf94f0e226c18f5e55f4ecb5a0e36c56c08e5ed9d0a908e2244d8690d60b27e4af2f630d7957ce7166043ae62cc5f9832b6ce8593123121ccc38592ee834b5af219933c5f9872ee5ed79166af94b15317ead81560f17a142679a3196b496b166bd95b05a4a1674164ad97b2d65dd7957d4f2a433c312b99691665e4bbabe2f2a7aa2183176838a32ee1acb597b32e2a65e55b2969a9ee50c152a995131658c0cf1ac50b3aaf837c598e233c5489b5e4146bc8b3033a50af665ca88992f25499e2f2284614d48a132a5e4a90c997b5e5513dd4f1531632ee6154f13652c589511122ee122754cfb2eaf9ab50cff)
(br 92
(br 167
(k 7 16 0x354618390d254c1565e9512f230c8119e0388b51659915218731ee28c2b1a7d4cf2a25dcf715223c838af1c62fc6393b09115256c3895f276c79512d65e8c324c674c697900a714ca9b516a6a4072ba9910e2c28144598a10522143e99e0615d4d52a419e5d40487d2a458823d9d31a2a2675791c56a5ad1b4175674b990a714264e9ac21d51526b4ca9972a269d9d5a409919a32a0534e30dad32266579204ff)
(k 8 19 0x18906f975142438f70c699733c7b899585533165e433c6f9611d4d4973102284a895b1aa5a4bc85e56105da6a58d533ae544cf3bc6d854cc79635ccbc86e455ac26145198d2a635ca595150cff276bb8e3061cb19bf2a267a865ccb593b2d256d070bb1462bc5f897061d352f6204c7af2126284558c397b2ee25d852f4e282d4a917a16932a5ccb54d45999e778b102ea49af233c559aa2f4714b5ac256cf718607e4c2bca2c8cd30e136614c4aeebc8bc94b3265d5430c12f25dc334bab2e01f9771c43fb2e6d4c689b3dd613fd5f))
(k 6 10 0x57c6156133abd8c71167f8fb0b08bd8c72a4ff2b63eda91c61fe39d9d2c637cd7abe2cc6b93b0afaee604d5a863ed89)))
(k 8 17 0xbd8af96b7f4d195b0165872ee26dfd33e6ecb495b346778db02847d9525a41972dd5f29ec79a313415b1b450b1edab8201e4597d59d2d6694ca9b505b987134655cd3fa10a3359d011d9d5dcb582d5873bcbd8b32a43eac385132a18f3dc831655f6641c6ad8ff06350738ccb97730e3961425b8b530e27cef2f6af8db4d43bc26c7795d15a36cb18df18239cff28605962cef9cd1690d62dcad2a605197e41c549ee508316448cf16e654e31fe609431663bc1924484f8df2d4608d31762dd0717e62ce32f61262acae94326acb9c51263fcbd90e27c2384596e1d567c548bc96361c278b71be839de30c5ecb599f142744ac830ed3989164b58b7059106fcaf2574f72e55f057ca13dc674c11663ec77817330e8396b32eaf9c62a4bd8b307f99138a4395916341cef1f619d3fa6d5532d60a1634c39fd34a6d4ca96b2b25e55f3dcb953d49)))
(br 199
(k 0 0 0x0)
(br 164
(br 100
(br 122
(k 6 17 0x604a78ab1862a42d65984f98a588a79a138cf71b616754c53c639a6264c38a78afb02754589a90c3304e516e7f849a9e57ca199b30215cc189915e2ec619a627c5f8cb1b62dd07)
(k 8 16 0xc689b18e10e3145b8c72c46b8c102d25ec5195a32e62abec0822cd7304e714205a460b022d4628b937ca78a157c5e4629ce36ce316931a2d4488c58c50628388ba4889d13250b622a406f98ab7aa65e45b9070b114265d4f684c4837d83314e58bf29a32c4c93532a5ed5320e1c61643598b0bf1c6508b499516e28cad18d0519792fc718ad4d45898aafb027b8a99430bc9ee2f24cabe2f2694ac8a6b1aa7829e318e20ab3fcc18cf284c4b4259c31422cdf1665ac838a157ca18142bdb1a5ac14257d7b30eb499553db119a59c18b57d9d30668460c1ee3fc8308b37c619d557d8d2b2655c12c463418d61d5f29e59cac8bd84dabe50db125414ec68c32b2449822a650c2d6a99072b639d6f1532b6b382cc412f88a17e4a1af2136061db50d4a141ca99951ce4c8b10bf16661818a50c8b19a59cb137d5f604e5))
(br 122
(k 6 16 0x8731a56c5dabe2bea78c713e04da0eaf8c737c5794b30e32ca980e317e58cb689357c5389f2d4df2f62445196e3940fa23cc317e0b7b2ebd8c733e52cd316e15f25cdf2ce244ff)
(br 106
(k 8 13 0x8394f2d65a9c631c618991f6af97b19e35c698b71f63fce51a62dc6d8c31f637ca1b220498b628c489ca37c678af8db16e71b825c8e717b0810fb5c5952b22644d875346c098d16a53c564c69950826e4c4b821be39d0c837d5f296c485b9892be2a55913226b9a06fb1a5ec488c3394738b50b38a317e2855f29e71ada1073947d8e31ce18637d5f1872ce26c27d5b28637d9129e2a42bec48b70b40493502a4e8cd1620a322c6f8fb1742beca89ae0b6a44839cdf2f629e14b2f6b79ce2ac5b9f628cc5)
(k 8 19 0x2be53c3894d14e2847d8d097136638ca6b3e6ec2d6538fb18618430ca796b0c2cf8875bcb18c39432be0fb79c418e70fb31621cb8ade10e1c4a68fb6dd8d33e14f20ec38fb10639ca695f6c457c4684c8b1142b08c507394e3ec61b22684791361b86d8e71cc14e679071ce2be53ca9b3e20c7d8b389b16632c588c30dc1fe57d4f1ce41cb392e36c6b9430e71365ac6595316259c6d8352678db314619fe35ca1b0e0cb9fe5ec3895b2ce50c4db0e1533fcc31fe29443ace2e44f8c319e2fc418e720e18a33c718831ce2fd5f37c7d811aaf96133c1562cc5f967314ff0e2a7b1a2d818a2344a8992f62ad6f0bf57c529ce50c588db0cf16650c3896b16236d071360cf314618b3033c6294ec395f29e50cbf3fc9107fb3e06bb3e2e2264e71562cc43a965ecb395d19e41ca1ade25c39c61abe54c5acbd96753ca3))))
(br 122
(k 7 14 0xb5814ebd952bca5e5cc8394302aca731cc1857d4f27614e5acc7176cc861865d4f3fc4a8b718e2aa56cb994ebd9a628c4ec4bcb795b30c389430a9224d288b1762d67f9a10c24bc6182ec6f186afb32a79ba10e0716645edc14ed4f13e7b9832ce36c5b88b0a717f53d2f38c176a794b31232c5b859ca7b4e5545b869abe1229d9834bc29e50d7b0be92a54cca99930665860cbb99630cdd3fc33a304c496f15e32cdd2962cc5b94341ced)
(br 110
(br 170
(k 7 16 0x1ad5dcaf96725e53cb28c31892f22f253cd0b5a675b1071ad60f72e6388b91427696b336bb8c3342674a78af8f720e35d992ca1ee5cc678d768db13020d773c578f770ca30df2d62a4bc95b2ee30c18c4d9fe3dcc716b0d68a964d772f26742de684cd99d312d69c12ce9783dd772fe9d95b5a41c65dc679a918e9d8d71ee59c32c618c72ee33cdda9e56d7b)
(k 8 16 0x17b34659d893322be5ac6f8e72760c71be2fc574bc4bc9d9351bec4853c559732b674cc499b286d69c119b1be5acc4a6ad890612f332b496f336624d89732b6dd81a74d5792e6af96f2ce3fcb487398650c1c6b585a5ef17b2d6418c157c9da9e0c590eb49732864d4df057c716244d4a1af24bc57cb9b6253c62cad9732f2b481426792e2bc26ce714f3dd79172664c098b3125ccef96718250d0728c1ee378ff0838cf25c7b9422debc9734d4a78c12ce3fcb598925e50c875eced6743b44d42e6cca9e6249d92f6c425e53caf0ed29e2fcbf8af18656c6b8ff73c4ecf770c0e2185ad2fe2cad895b153675690bca5e3dc6093b2965945a4b28c153cc7041a765dcb29352e654cad8ca95b2e65e54f5eda9))
(k 7 12 0x488a307959d18c5b89b3124aa2534a2ee1076753529e7046d13a132362bc8a9182684ce8bdb0204d33416ed68791023689d2e42f6669b90f22a4678df5dc738f72ce57c6ecd4a5ec482d2e09a9124388ea9c13030283888ace8738e31be3dc18929d7733257c50a0e5cdb125555))))))))))

def case_4_0_2_2_0 : List (Nat × Bool) := [(128, true), (129, false), (130, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (148, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_2_2_0_closed :
    ClosedState 279 (0x20198100000000000000000000000000000000, 0x4000000000000000000000000000000050e64600000000000000000000000000000000) :=
(br 166
(br 172
(br 102
(br 174
(k 7 12 0x2bc6997d3221da6147a8af2fa34c7907906d5e32c59515f2922bcf534a2758d1632ee3b47a9bd13a37c6e8db16e33c6730a13a37c6eb6a638ba8af1a66147aafa35a30c5b8cf0b30f215cce9671966e8fb1b67f82eee4ac630a698619ad2e25e57538d97)
(k 8 18 0x39230a2b46e88d2eeb194b08f1765ac338dd15e182a58ed39e16b38c5b8df33ab19ea2746147a8c717d31e32d0296623c3e5a75cc61818648b4ed29851962ecaf87f43e88a654769425c430cb191ecb8c29ad1f25f4bbab60eb89d3666f8ad9c634dad1f23b57915729653c614a4865df729e61bc65c40b11bab595b186718bc99537c37c478a115b2fe69c619c632ca79ead68d99972d656cbe94f5dc2f2614df1a6374f96bc3e458cbe98e5cc244608a1060aee051254c32da2bcff1562c4db1a61572d6f18bd8dc98d69caf97d5dcb897935a719f6ba837c719ea5d45d47c9711bd5f4b185e96b1ba0af3d4deb5a1962ea6e9433e4ff14b32653c7a4de8a567438dd34dd970ba9c634c579711f20f557c368db2eabe84f8db17a6b4ba8bb17533c06d77dd92ea5f4673fc2bc5e8db1c65d5376ad69))
(k 8 18 0x49406d95e13c6f9fe2c4dd1dacb85e8e48d68f259cce94b1623b4568bd0638d338d2565c2be35eba837c9f30c588b72ce4a8a50f23fd97375692747a95b31a09110a718db0724d48678e71b63e585254b68bd86f9ce928694c7274b91a67697502ed4311e2ccb93d55101d5e95a4a587f856c9515e52c5d8852cd750c28bd1462e4e30dc97d64c778df33ab18bd97710aa589b80fa5e4b138c10e2ece31567394f1fe3e4852fa1de31c6b50394f19633c6e962087176718cb29e738f975c0da2dc6e9be4faea2ea58c5b8bd063a866748317f2fa19e5b8a199d20d8d0199f235a6343689e2f45bb56b4830c2557331a5d4b182ec950851e4439f26f8e30f90da0b92547188720c2fad386f8bb2544389e73aa27a81b520d9716e34cbd2fa0412f4528836f4699863d4b58bf91232c4f9ad2f60c726e618af0db3fd790bd14a1be638678a31b63bdcf61551494c1))
(br 177
(br 113
(k 8 15 0x14aba8b10d650cb39ba0a913a3044897a295250a91625ac5e9851be2749514a769251825c8d083044eb2e5ac5286b10e6e8b91be036d692a25497a275253fc31cb28df3a62e45e8c333ac895b2ce162b49523da2e4be8a996531a65c4b8df2fab4828cd196b2fac99651beba982544f51911b275c31aa099f1626fdc32d20a310c508c137e0babea6194129c2842b8a337e6f9fe7440a99feb4b3e6e4c286ac769bd54cca997282ba95b2942eac888d2e25a4d09531beb586c98d2ba5d45d4548b12d26fc494dfb1a036aea2e9696ac6b32e56c1875dcdcb4e7b4d0953386428bb9750a91f61ccba962244ed23ccd)
(br 169
(k 6 12 0x668c2ace3ece09850bf99a52dfb29d7537e19a1fcb394b2ea669913a628cdf8b3296499fa1ea3261b26694b5d4518ed069b2652c669fad595d0c9aea28ca5aca18559d51)
(br 127
(k 8 18 0x559711922f4c299a0d192a5a4ae98d334629862ee05f4f518a2ea318a57c42cca55d4df95d2d2634bd8d618a254bab46668b4853ae6574b69752eea585c4c88a76acd0ace619ba21c518c798729e5943145045dc5c88f1eccd02c88d3349a8fe07b1722ac46977334b288126a18662886cb831cc506b11a34a5c4509865dcb499a2f5ab0e89823242bc3b8872d625c4699d334638c5374db028dc133a36c6280da265671065c8db33a374628c70c1151314c896926a5741e4dd0a091e28c63877334b310d970af80cd1b223bbe23c797bc30c6d8d929622c51818cc51eaa8969765ab2d63585b5df0a30dd1d917223d7130cbdace57c3343da668a307b4b314266b823157533a0b350431466986b382ca5d4b33149a8ab36d970ae8d9644364104274628dd694c31f2b394b74cdf8fe19a05ede3634a49753349295618d2a2a0975192304db56cdf)
(br 176
(k 7 14 0x19559c62ba652ca09bf694d902a4eab2ade8df254128c71de3b4c88db0b38db754c29bf364b4b4a7e82e4769fa3740b9146598b13f4a597b314b486c8c54958d0db3225755b032ae99ceb38769b628c928ca86956729662859dd312629cc299f1de929864ed51)
(br 190
(k 8 16 0x9728237c549d137e1b63d46f9912ea30ea09670a930a37cdf9ce7e9f51cec88c52ee504b48aea4a4d459c34262ba6644928f51de4997f02e56734cba8f51ba31c6694e6fd8d0668a733ee1a0519f2ce27492a055a40c32ce5dccd1ea3b47391e0cd59ce69a92e64e8815d42a47a9751721720e759c2d2be0315f502c1694130cdf8d66f82cc7912617136c6488d1ea478b91da34ccd3f5ab015d25595504fd02559518a63492a82304df9be37431a5c8f539c77ab619f34a4a8a098a2bd51)
(k 8 18 0x64424ab697137c739351de1ce6446999519119a19a52c629956c4deb2e6449518a3d4778d304f2da754e72ae6f4df8cd162d09fa724644bb9d528219a7a94b26a4955d1bb33e32a4d4b8833571794e9925352b39a30669a959cc394133e52d4301fcb337d916340b890a4a9c92ba5b4c69ce0ab2545197337c33e2b4e724a6d94b5441ceba8594db23c5b9432a234c2e67d8dd29c0cd78ccf8d634c1f9c712639cb29516fc0669b64789732614c538b324c6f94b33e19f7bca7836c4986d3343ecd91ea5448f05899a0db254c32ca3d4fd14a35b5606c9f61666e8a92a2296382284588c9182ba9fa6187e8bb99136c5b54b2e40a12c4e72967a8478398a711e245b908f14e2dc558ce24ccd65cc7))))))
(br 157
(k 8 18 0xb913a364a986f86996d1825dc2fd7d2e41f666aa65e59103e4cd1529b8d905d99a7f81b6d5a6e5843740db6accd1523bd37654a992a0dd334518b11de5287f828ccd19d1426ad372fa6f9531de7aad265c734d99a314634cbd8c137c7c8fb1fe33c5298a20c5784a8634df186504c50ea5ac769b63d55106ad912a26b452ada5eccf8c89952da14ad68ed2eeb582e4df0dd2d25f85596d2d22746e99a2826dafa17955cb49ad33e3bd530498a35b4a996b1ba2f46f8b33fd39)
(br 127
(br 110
(k 8 17 0x4e97b18250cc30d9182c682b6b997729e694b595310aa49910b289f2cc658c32967a85b89f634659532e21f2524658215b15c5c12da69cb334a29254c6d8c32e2628d89951b630c6147cb2218669cc894f5c56733430c1a132ca999a2049a8953145f8608d397f30ca58df19e2bd67365750cd18e52c6f8af13636c2bc6d8b70db6747d19618d2e6668cb10e64c5f9af0cd17ea99661a115e5d46d8718db2159318637d6701e4af07913a53dab1826694b2caa1ad22c264452ccb95b2d6275cf1bf0a496715e4f8db186ca8a49612e2bbb0e53c2925986b2a6644619b52ca186b3aeaae82ca618e314b1f59d2ea0c12fc678db15e0d6618df59c6581752ba595c131a3d9a70f9b2e186d596537d67032dd916e37dab57c342609ab2ee31d532cd39)
(br 113
(k 8 19 0xb396d1462ecaf8c10d0823cc103094967c9d6d4ca94a19c12a2144f95f13a2cd8757457cc88294d08aa2cc5dcd69a936a25ca48c33058515f31a2cd954e41972dab59672b63466e4168c32ce4a98d19726e284ab27c6098d18659c656b44295f0519c10aa1f4b68618a568c430c997f67cc389321428c645a11655304331aa08c38b30c1634618a30a9b0a34a2846086d29412a3ede76b5ab02145288f3245096632c2ccb598510a68ccf8a3305975dd7533418710e7f4a986f17e22d9f3225e9d52e215f2a6cfaba04eb3e4c8831722f46d8df545250609521865a467c61982b382ee25da72a62ee25ca31c114643982ba8a486197b2d65dcaf9533042845986198212e1c427ca110a228bb865142348428645533042142a8a712a1c44332575334f5)
(k 8 17 0x544649690469771226296918653cc10f24e453cc29d30cb96b5d4bc95d296bb8618ba9392e24a88d18a495ad15f2ba65cbe97f29e6f4b68cb9c35d54133430aba98713a0bb15a5394a5c41265f8db15a3a8619772a62a9850850ce68cb5b4e352b9aea29e5e55d14f29657ca996b4e4950304976a42ac6d8638db19c42aea02eda914cc152c5698a15d5e4d2853cbbb2650cb994b2b4ba8ba98a9a9b23e4fb1ea0574b31f25ecb48a161d952da3042ccc6b0a32c137296618c1284ad8b70c71730d656c8516d1d4b35d431ad48c30c316605993e1f4c9b52608619b2ba85ac5d4c688708d1366ac619b631c6754b6a57305d4b316730c4696b2542b6fd85719e6d8876cd513142d257ccd0c32ce5ecc549461c52d5110a0b3544c52d205daea4a98d2d21975d467969296cf88730416632cb588f0aeb48732ba28c18d35ab395f16e598a30b394207cae96d2e2618cb5d4cd3d4df)))
(br 122
(br 113
(k 8 14 0x1871af2f2ba96259c33e66cb6aeaa8991058b3e59c0b367cb12ceb4857465b3e5b455192196058ad22e4c3196cf8c92ae5b48b15f544a9030ea49ad6d4b12ce54cbe85e4872f610e6f59304dcc35ecaf96b37d7515f5440a932654d912ce5f5691bb0a164d755dcc119f19f5a46e8b32e2a1a92284b69572ee0cb1db6846fb3e5dc5a54915450cb395f2d666cd68c695f5dca99823da574be8951462ce56cb58ce2ceb68c11672d66d4d399b3825e45acbd9ab32e5fcda8b3a6ed68d08372bea9b3e0ce25c6098d10a24421cda88f2d658869cc889232eda97d2cd775d4cd)
(k 8 14 0xdd30e634428fd152304a8815d9f0cb8bb2cd5f2fe6f94f0cfaea674b496d062aea5a46188f53ca19ce31a2daab95d0cfa96724dd8ef32aa885d4e719e37cb69732a22ea5b54b31da708f1be32c678dd1466095d0c51ba7eaea0ab2d2574e702e4c361cba8c12d26f8dd59c1da678182ba95655cb996d3560c3654dc91e31cdf3357d0a89693265b4bb9691ba428732ba30c324488c51566a46096d2ed75053c5daea428a919f5742a4cf8b495d11e2e54f1567e96273aa60619ba52cb98a3334608ce8a12d659c186508bb5d4a885d8334c30e631c60860942b496767cdf1de53d37))
(br 167
(k 8 20 0x739fa6ccd18a33623747782fa4a9ce16236c2bca98a52c26c9fa3e413a739372fa31c659ba12a36a304fb24a274a98cb1f266ad21671362e49d2b6654f096504099f65cb29e11ba58439d7d2bd5d0fb35e2846296737a5f431cbb99f2ce28c39d7d26ecb84d4c72fa6f426a579bd754a98ed2aebc86d97b1963edab4e41fa65c479b60a53146188f39c36cfb0254db13ed99a330cb29fa3049a8c51ba3b4418a3165382684d58c52da5e441b26d3839c7d9263bc5186d8c734227ccd2822f65dc7d8ef30d7d07e9772fe3bc418c336d3702ec6eafe739e73563bcbb84a864c9c8b131412ac99fa738dd2943421566c97d2eccd54d75)
(br 102
(k 8 18 0x6e95f2954b2fe5e4ca98730a1854e4a58fd18e5d5a70c296b35a5057530e6fcbc8356c2ace5e4ca9574e42be55d9b0ce94a5e4ba98527c468c36d44e5d138cad85e52530a1f25fcc89b52f230a15b6156736a5e4e30c2b423e4fb5d5531b15f434c14b5d4be8af30e639672d656c479872f213d6930a314b395b2964e53736c5c86188f0bf18e314bcb4e18aa985d54b2d657c2e57d36cfb1372a67c85c8c732e33c9b85ac47b0e52c4dd7536c1975d4bca6e699da169304ae833e9293a5f4dc985182af86ad852ba56cc68c396b2b6caa9216b61cad99736c2a63183524a9c118232c650b36d4a52be1a736a5c5852be704ca91e5f41824e49b96216b2c4852e25f46cb1a097644d68d92e2ad8364e596b366b39a33262d6be8c72be6d418631daf1692cd3765d7538d77)
(k 6 10 0x7194a59438c63a72064aea3294b3ec6e8cb1de5297d17a7e832e6e8bd1c65d5394d452c2f4529615a4568c90ad17217e52c9d0f22442965e8e72c2294d954525))))))))
(br 174
(br 103
(br 164
(k 8 16 0x31a52c638549c6668204b512a7087f81e575254708ad0b29321662fcb799a32c578bd0459665bc5d8c98bb37c4092a0b116cdd87f9be56c658ad19491185166694b28ba8bb254c6a722d65646187098e2bc6696a6e838cbb8b30b9b1628c599575d4b10594ad31c4c8bd2822ad4b0ab1ba384619b32860f22bcb328622cc695152c588ab1765fcb798e5a82dabb97d2d62dc9102ccff374b7829c9138c791da156374638e30ff1c655cda966ba8af334f5)
(br 156
(k 6 14 0x9936e62ccc81161792ade8cd0ea5ad272ee1653fc669572ee6e96d2ea5041c2ab94317a08b1c25ec5796750cb79fe5d535)
(br 154
(k 8 16 0xe11ea25434c579612de624b69b359cde8b12ee5d40618ad0da2ec49b322bcb50a32f2639c22ac0d6284c9b32184ad17a639811321ca0a128c598b131c5c9225c4f501aaf25b4c998d05e4831523d457b325d4b6aee18b2ee69d652f2b39fea585b4c30df15a2f45ec146568bd52ce53d45aa820d7a96c59bd14638c2ce4c88315e62c2b4448bd3022654b0e506654b67c4d97f162639672445c9ea2ce05795a488b538458859caf3322c43064a9671625a8489b26e8e33fd43)
(br 160
(k 7 14 0x7b0e2588c71e4614bdaea668b386f1361640b3146cc9bd2d4ad8da0b3b165894b2965bcdeb5a654beaea26cad99a544df15e2ce20c31cb11265d4719ce0b38a338ca595b0c62de59c30a6f4e311cc8ada669431c705099a6f85b5640e31563d8df2cab39bd29619a1c626cb38af196114c5b5e2ad4349c2fe316a58a32b61643796f2ac142c98c30b215a15a558bd146a198e19a2f4e33d4e5)
(br 183
(k 0 0 0x0)
(br 161
(k 8 16 0x296594bf98e388c92f20b5374be925172324768d31c609131ccd62c2f65cd973065fc6698e6e8ab17254431c668af1562e473a4a09930c5e8a119a55c334deaf272ab218d13631ce117a16733e254598b72bcbf81c45996acc8c9374a89fe05a93262cdeb5e334bc82bc69ab2584c19991c65f42bc5982ccaf3327f97d1a638d6537418e4c8e315e1c62fa228cb06192a52c668e2d78ab2f22ca60c668568a12b2255796f4e50638ab1962e4598d91ce2c4634638b138daf15915e55cc59651b2de96b4952716b2fa058b325456531c4c967006a6e95a2844a8a316eb296b16239caf0a5b32254c98af1460ad20cff02bd4b2b2b29712fe33e59ccc9fe5acdd2a22ac6f44f9892d667cb39591467696a12e2444989b17638c7699a15e0c320c668a165c9397f0ac89e49c62cb3a9609b62ccd2ac28ce3394f5)
(k 8 14 0x6398b49c5596d1fe30c5d45c8af045b06544c995b2ae5a9ea1661a5494618f5192cc80e528d7336660cbab5e0a3624c0979122c99832f230c7d9c51ad38ad3b32cb98e18315e56c4d8cb374bc9febb8c59270c317628c509be2bc559a70af0e55e4ba9715dc589813d4c885182d454b7a5e4519691813160953745a966d79be29d2731c2ee5a8bb16230cc0869c2d4df15e618cb374549feb282d573064c831865785b2ee55cc197362c5dc5199315e5446d8cd1bf3b265ce50c31760ccc188b16617365cc1aea85ccfb160b5162335732da2e6a89910a132262ce569cc70bb99d374cf8bd19a634bc9513fd59)))))))
(br 110
(br 161
(k 8 19 0x2ce31a409bf36a1ca4d45893a5c4b28c72a631264c728ed10a049d6572c578729863c88731c2445aaa62c559024e7287130c791c24d413a7082d4b7334c498e2f4649611626582ec395272e2408f53023243392ac189b15e384b1861ace32c0bd95a2bce517d2a65d8729964e82042fe5c4b4b9e58cf52742b4e531d5939c072b7a45871165162b198619a1c44598d3064d44c96538422c0f630d9f30e32cb130258cac9670b119258c5999a394f502ec72b064a8d304a986324cd09512239469ab22c45f4b0aa6021cd3244b15952738c324b19892ca05792660ccbb5e58c19acc8af29658dcb053c7f2d40f263b062bc6c8cd1591623345797b1b22dd976f4c307113e6347a8af031c9916e5aab209f1e45a8a715e234cd16265860c950951ea6696538cff)
(br 89
(k 8 21 0x31cf530a324588c30cd24e30c30c31cf51ec4c9c62d45b8d354c2d22fcabab22ec9d11a4d4af9651da06b05649d65d331326198e6f8af1922f4a98db52c7f8bb95b31a0c5ab255cad92a58ccd9890ea214bb95f1da35a2ea3344895f5f4769ea4e965052cb1ab2594af8bb37c6984cc9d2c65944c9ce2ea768c931c05d495564df30c5d8d317e1632fa61cada4e57c2ec5e9ea55c911772ea61c4989f2fa55cad95f15b2c46499a718c69892b259433437a5dd592becb96558cd68668669635dcb2ab67fa9206d8b55dccd1332ca55cc182f4e32ae2dc69aa6938615533fd39)
(br 179
(k 5 14 0x13e618af2ca2d4b7a9e16a69ade2c4e315e39cd994f55c7f8db4e49987f96152cad959)
(br 197
(br 44
(k 7 16 0x1625bcb295309d16e27cf51c2334579592ae234cd9893065c4df2ee5949a9392a61772e654c9c93529edf8588b760ccb9fe618122b58cd6d45b87e8cd524266a99573229c93534c176ba9851ce27c09578c6f8b127c2ec7b13230cac8ff0ce334b10b11323345f93e488668bf31a1627a93aa48e5017637cb11da4895719a938b28bd3fc70a724d4e3)
(k 8 19 0xc69831fe36c408d3a661ce5d8b116ea49392a62f44589f1a652c7fbbe034d751c27549d17a36c7fa9252d970e515e3645e8ff16aa78e29951ca5f4409391fe5949a82ea699735249a94f5bc1926f8af16e1cca9a664d82f4a99a60b5624cb8af0df15e27ca9a66618be26a65ce3017e698e7199322322eab5e675b53a660d331a705c44588d17e61b3e55cb28ff2be6f8af52cb7817e13e3888513230ce31fea9a7236c6944696332a1c65cd5f0d31c61595d4ea8719ead688d5bcbe8698698db15e638bf2fa0c317e489fe069922589c6b2839d7733e1c639c579d35aca586349d2ea31c186d79632965f4470e317c5acbf565335246b))
(k 7 17 0x13a2dcd319a17e2ec6188d12e264729c61832ca7f9612a657d4b1752ca6f5391b60639a66646696a1fe38c648fd1ce3aa9201eabe8f65d8e5099976be96b5249c9be3646685d4df1ca4d4d3274a58db0fd1ca2645a96f2a63645e83f54926a6994b1b64083349304997f6b4e199730c9c8b72a67f830cbb8d91a62144c8bd2ca3955326a36cac9c629616a3947a94b2740e54ccb2aa67193506b45398317aa593930cb599729236cff6747d)))))
(br 89
(br 122
(k 8 15 0xc294b13a3265a4ad8a3008e7f8b91e49d2c4cb1da0588b5504c08ed26ab194b0b51da3f436b0a296b498e1751e430c768b7156be86358557c2eac997133656c61a960b159c998a585c96261c5b97d64cad8c3504cd37c2147910e254b10de544b48a1018e4eaee23c6f962614c32b61526144c8b10ba648bd0d697d5d4939692b665d5f2ae774339ad2b25d42ea58d774cc6ed5b5240b12ee56c792eac29330ccaee5b4be8ab18e1851e44e99317a325831634cdd3504a199a7181e44e95931c9a95b1961c62ec22c524ad26a50c67cac8cb3067749a93a2a4326a09fa6389b2c45dc03587abb93aa488728622ca89da095614254a9162282614ad9572925f45c9672a250cfd324e7)
(k 8 21 0xc35dc719b22ec6997a2d46f9af1fe0cb98e58585544912ee52c5e83536a50c9c89d2da2d41365dc911721935d419f38d751f652c5f81b93abb8a48cba9618ca1ac64a8a989f30a5dc19f136218d30cf04985244638b1054d5932a5e4c39432724889d6d4851932a62ecbb8bf1a656cb5334b29da5a4127334408d916330ec99c626c5a82da618db2ea2bcaf8b685c97931631c17aee669b2594ac815f6fd69306668b51726fa960b6aeea58ff2ae9a9852a256d2503649501bea88ed614ada66694a58fb2e43aac614116254c5258505ab32adac60b929234cfb1b6bb99a5942faa49410c192a324ba9692ca738af49cfd))
(br 75
(br 173
(k 6 13 0x334ed30a64cb28f50df2ca3fd4b2a60b397f58cdb36e2bcbb9ca2d4cd05d99a2f4659ea3fd411952a22d45c8df0ba963334938b51ce768a8832ab18af334648bb1ce32d413d533)
(br 180
(k 6 11 0x53cac98117a1532be594a79811be6ca9610a2545e9fa09d31c35aa582754338cbb99a53c578ef17a7a8bc866ab2196334f507b334618a70cd6d4c715e54cb0a965bce5)
(k 8 19 0xff0e71fe36c658c71732c655ca99395e418ec997359436c638cb17e59c0cb31c7fa96bc9411ef595d324c36c36c7f8b928c525632be6bca997b5bc3d4778db0d91da5b45e4b98b9a6a3d4768a20cc6486b69c2746d8e56d4c706c8b52f23bcfb54c16a6c9fea58e717526a9c836535167394738bf8caaea2da729673f54160c0c758cc98c9524a99350274c3394524b39651ca7aa8271819a3645faea214fd1c62c45c9d91ce28c649c63f4a48ad17a2a49a8af2967a8b50a994938c6d96729676a6602856d5bce198d33459ca98a115eac8c18c32ce2bd270c18e52ca719b505b8bd284baade30c334648e71862bd673d47d8af8ac9da5947aa925e4324e885d8a116230c648e35043a97d19a5245e818eac9952fa54c18967334cc8b52a22f4ed15e3642bea89533f53316d4e585)))
(br 68
(br 173
(k 6 12 0x93a66714b29411c2394a58ff14b15e50aa65244a9251726047a94b2823fc162648db17a08736ce524a3eb5e28252d67)
(br 180
(k 8 17 0x1b25782f47393a13a21d4f2c214b2fa54d5915953cbb854d4b7f416d2b22f4732ae4e88714b1b635bce618df03bc9d65cc898162c518cb2c2a596f2fa061ab259ca5873bce2f49d50ce1394588ac8d92ce1b22bc7d94f196f38b110e0619be36c57b1654c7d961162a58ff4940b12b259ce350c568fd29e524778df2962bc2f45683fd4b30e32cbe95729e32e634565b52fa61c3069397d30ef296750ca493a214e106f8af196a58548df9962f543394f5)
(k 8 17 0x4e44e9c62d454a922ea9c96734d2729653c6d8e11891271463fa385596bcc195f03164796336c3598e54d4b2ae72941192018e6d94657a9e49c699fa058cdb2e47f8cb1926c8e12ae62c7f877b02a58cb1c661c9c8cb81f4e31de619d9504b58d32ae5e8186324ab9f66c8a318e32cb50cb98334e6d4b089b2dea7963395350c18bf12626c658a339e5d4f58a10579ca39daf2bea78c59533020c593a729531723ec6dab2a5a4a0999591723949a98e718ef0b91ce5d4057566113945a8ff152618d99832ea4cc718e532cf5)))
(br 61
(k 8 20 0x334156509da3d40b2b26558db2c2cc8659fea595300aee6838c8f36ce516a668ff0bb8ff12626c4f94915e2dc5d99a32cf55040e35d4b194b334708b508f2da58cb39712966f8e7058cdf1b62bc5f8e316e54d412f252c7095116b2ee59ca5a4e39ce50658af334769851b239473881332584a88b929654cfd071949296668cb15e39cf54cc30a578df186254624568bd19a0b4718c48ea5240cb1c6daa8652ca486f99315a7fb5a2fa2a49986d10a058a864cce31de39c6f9710639c237cad9b552c9d6f437cca8fd0ea14628450ce316e54ca799a2b430c0a731c5d93a2854b16e644b39c239d9900b43a93a2845e9c2334af3d40a997a36466b7a57cf095938c738b09992a61be6ca969282da2ee57cc1af26243598e1861592ac6395f1c26f8db62cb086caa6a58b71810cd14215a618af2ae674571422dc5e88b1c63349d2a6ac8a30e217a2b4548a10ee3843f8af0658ae738b73d54339569)
(k 5 9 0x1492a253ca59653ca669851c25e4b29da504154a938cbc8fd0a49c6668b89be0ff52ccb3d466525)))))))
(br 178
(br 87
(br 110
(k 8 15 0xcc9370e70c316e5aca19fe608214c726e7e8b093718e2dc6886b1a61eccf1964a8c3382a18b72ae16e30d3729ec08344588b73fcc114f16e6189b19634cc70fa59c36cb588b13634cb3a6e72ab23646a83fd4b29255ca7864cff0c22ec0c352cff1cec095730430c0b552cc33fc5f93736418eba825e9b9430e6618cb52c69957395353160bc439af18a39c6595f28617e638db0a5a9224c629673029b9c22ce5d527061a965acb38b32be0c4a0b12667ace62d433fd39)
(br 126
(k 6 13 0x1ccb3504a498158cb08c106d8d12c62d462a9250c12e62cb1889176ba95b2a2a0a9e25e58d9312e6dc7795b1765454126e524549ea3262cc64cbb95f5d45f94927259d27)
(br 86
(k 7 16 0x64d4b5b4d68b51ad694c69b20d538418b64c61a9657ca19fe9c863a965f54f25e50cc68cf30e18634d2717b12a5f4b694f544708385af193112635ad08755cb1a6a2860b690223c7cb4ab08bb8bf14223c5394f0cf36cc7077986344428c71a633ca88974dd5939415739c6d9370a58d62fce118e3ec62c9796318e4dc6d8796344a9b2296564c8ad22da5ec6093730ea8a4a1ce2ec5a8ef1c21cc30c394cf2ce9b8cb1fe354f5)
(k 8 16 0x2cd4b25e6c84d4a12ce23c688a595711ec5852ac2729390659ca0598d6a592f3649c9aa2a215125448889132304254aca4e728a95f4588b50c32da4e47f852c558b61425f830c714bc53d4b5b4b48e12b258c4d8a136c31429cc32da354e71592820d54d49b9612822554b3bce50a7959186738b51fe3ec658db1c292819655895394709371fe354f523453c698cf0f23ec428911524e4b689a9511772a25a5632865840e75d4518db5f54f031a3599e21c77a8234d270ce834477bfa6757d2acb0852cc5986214604d34dd593947f8364ac885122738db029621982364d52b234cef1fe9282a426c4a8a333ce504bcac87320cab39c7f82a831658cc4a6a3e4a890659cc3b1a5d4d53d47d))))
(br 112
(k 8 16 0x5dab614330d4b31cb782936a26a2b2359a63fcc49ba052dab1a635b5a704c29da0c68a51f54b29e50c0d319636c6d322cc95a6144a831ca51432ae224c695a6153511a6c9690cb0fa0cb295770518c33022fd57028c61aee62cd50c34dcc08c752ccf02b4cf1962f223d6107699e284449812d26395352c5a46797931ea186f476849186674be99e19d2fa568c75a4c0a6eac9ca5241f46998133a5b45a84a8ff2b42b43e8a30f2314638b529418a244d58b50cec98a59571a6177316a58b528634cc71c64dccf3b4b4838c25e3e86b2863c9762546d867032c6288726ea582195f14e6bca9a5ecc8db0db306c398e06a8d627d8b31a1f4a184c8498992d4568db59cd337539)
(br 127
(br 122
(k 6 15 0x4194930e33cb52d23053715118a469a16349a941122060a924d47d5f40c6598cb28616e54ca58cb2deac96714b4d45d4c089f2de5a9ba09aafa6088d0baa9254cb798126a6e9c60951626b4c89352965d47d1ba6a96d)
(k 8 18 0x19930258cd288b52c9c9872ea614d91662c607d634b6a96524df14310a71808950d4b17319653cb0aea614c3166618bf2966944399d0da3e4688cb07b04f98662443a86c09675641b6ba94b0ba9662c5bd14e1623144b8930da29c7d39a1d57524416930c7d19636c36e4f95b3062c4c48c337d372ccb385b8c5ad2a1ab21621e5754c3977244af85d4c318a38c5995f1b6c0a6a60827cbba962c62ea2d42d573112a596130cb795f1c66c8718b32be30c5fc5b82eae096e64c5a86f2cc2ce214ba96b17e604c114a71aa60c10c169cb69671be31cc335e2d465a9614b60c1866f4950d621c638c7a96c08cb0608d959c4d8cb18e93a869c9ba54403558d2c69b9be5a5512b254c9a94f2862941aa1b49a9822a4e32da2b525))
(br 147
(br 156
(k 7 14 0x38c525771be29238c5f96b0e331a64c38d67136a1871aae67807e71aa6162f48d916a31d432d661d831be55c0b1304528d938c37c37c4b8d914a71aae61c3b4528d916a30d532beb3838d5334a63c6faea6e82cd6730628618e2ed532d6738a31de32cfd)
(br 160
(k 7 17 0x1511831861cebb832d931862ce30cdeada684ba94a16f0ab1865dcc698b1aa60d4b2a218b2f2354b3a96544c1a8656812630cab52cbe96f1c60f50b6558e316e3c8951f4cf050d7b664b695a5f4a898d2de678df0ad1ce21cb18df30c2fcd32ea7c9ca16f30aa89752fa9283146c8e732c1ea3546c9be39c1673d4df0b196273b26344b31de1662c6739675dcfd)
(br 164
(k 7 13 0x3162cc810c737ca982d44daea52ccc87d3040a31762846288f5d4b50fa2a4cc9da0ed31cc4953019ccf2aced1ba2ec778cb2a65a8558719ba23cc15d4f51533265ccb48b314a304a31ba54c73858c59ab629cb78bb21d7515307b11225cad8c52ac528ed52cfd)
(k 8 20 0x3946c8b518a3b40c73b46a99e304a30c696133c33cf911a30d670b11a264cc682cc589c62dc0733e4d31965a98d37418663cdd1da85435e38cdd634bc8618264c3156718b516e1326792a2c231cde9731a60dd1c6d29632f21c6fc932359caac80c16f4ad39cbe98131a2a47a8d92ce0c76bced16a92818e6f8ed2c6754688ef18254cb514311e1be32da706799e234778df18ec99565ccc18dd0694cf2b419ea187d0e66e88d30cb6ac254ce52d21aa0cf2a6618ab3020df634f92ea5b4e50ba9812da59cc789b156679531de76aa262c3b40b3754d506ab1a2c48d18e5b4769be08d674568d90ad54cb68ed2ee1b2304d52c277a4aa5987))))
(br 122
(br 168
(k 7 13 0x17d08739c6589b16e7eb022b439d4f2922b4ca8a1394488e71da07d394609863022b4c18b56f4b699e1752b2634e52e26645494329233a31ace9862ac598c758cbd97529ea5ad22b20bb182ac9812ce9b9490c30559fa3b45a8cb19e5b5811635bc30c559671962cc6796d0b3354609be97b0a34628651876aea5b45b4c6ace0e52b4778df31a5b476ab216d18d2da6187329e58da71de54ca18d552cf9)
(br 126
(k 7 16 0xba991664a51122cca599656c06aa5e5d46b16a59991186b196f664e09be06f96221c5d9832ce61cadb326b4e70ab0c35dc6f96f16e56ce505bac630c29cad8ab39c778cb01632ccab2d4629bea580a595659b166fa5ea4981)
(br 114
(k 8 15 0xb198633c28d6f3021cc468dd1960c11422acb499e5d4c08cb31ca9a960a53742b460b1a1861b4518e36945b8cb0a58c17a4c0912254cab6a894c697d5a5430559be38c1326bcdf15a23c2ee294d2b3a5d4ef2ce6184d820d4b12e59cc09862ac5dce333d37058c9132256849035aa78cf2c63bd4b2b5992eaa08b186bc7d33a5e4a0b2250c0c338c568c52deabace0528dd1be284519c623c73aae4dc64d4319697819637d932acb7835a56b165b4c98dd2ee1af2ee56981056ae6224dd31c0a32b57737a6a4c08dd4dccf52d35)
(k 8 25 0x654958d07c86393731ad5985564de99930e0bb62c51867438a961769b96b2ce2dcb79ba56c92818e7688133a634ad8d6a6eac9992be1660cf1ad8b166618912fe5bc4d8bb3744dcb98a32de7688f524df2ae53c778cb5d4a98ad2d49a83da2a94902acdf1ce23ca9a9255ca7aea3549a80ab3129aa963e45d8b32be56ca19aa19e5dc619ce564132619731aa25c2ac870c99663152f37c7186f8d511e50cb70d51c6c3b1a3e850cb49872a655ce72b402e98e59aea50c31638d752de97839c5b98e4dc5d8a198d38d590b74d46a9ba60941))))
(br 97
(br 167
(k 6 13 0x36425436c7d2c6684628f92da6943e4608b49512da3e54b2b4e50d516a364b6a4a018ad294b505755dcbc9572c6175524a1ad2604fd0fd16a2eab08e652c408cb1763046a8c716a9a87394b17632cb38b5564dd)
(br 172
(k 8 18 0xe731c4dcc29c612e3294b15315360418eba98126e55cb39be5a8a503fa688a714a5b47d144c488f2f21f204ab2e69d433c2674b39ba5b406ea192e185a50c69b5412da89b2fa2dc5a961375432a621cc29790b4b165dcd79792ce9bb020dd2d20c16fccb8dd1c6b188f2ce9b97b2da55ca09be19d2da46814e2d58d33c5b4ef1b63e8c70bb95316a2ac5f86b1f22b89314e31c6585e45ab4a634b489926e6795a01ed430bda51734dc6f8cb0e636ca99baa59ca0ad16a604ba97d30525)
(k 8 14 0x6143026f4e51469aaae54ca482eec388b55ca8836d8559cd69834e4a083f4729ba025e3599e569ca1667eb4254465cf913527260c5086ac5d12263aee59d4b0e51412a255ca99254bc7c86e828cfd1f2a09492a2d2818a97aa25b4ba8dd06e8a355d356041aa314728e36152f5447c8b1322166a0812a6e8fd18acb8e3524df06ea6a5447e8b31791423147c8408f92844a8a365cd511e1255a47c8a49813066ea6e6f9530354a98ab674c594a624c782b5252ee624d08a49fa608f93bc1995dcb48ad2da544d51f254cfb52d63)))
(k 6 13 0x1592ea1591baa194926a1493f476aea5d8738fd2b2a1975142388d934a5b4cb26e58c1e362c608d92ac7e96d30624c518cb3bc13564cd92d2304fb)))))))
(br 154
(br 114
(k 8 17 0x5496711eab833c4e97511e2ada117908659c5ec439793fa6aaeea58315a131a0dd685671520df374bba5e0ef5dc6e98b2da7a54b2f217d2c24b9bd2f252d4158cd79431670b3ada5f46f94630cc08675992ce5e4c58c31b6bb9810bc96f5dcc099eb6a9650c9b9c20bd322978c6ace23c62c62cd48a12cebb862ca51522f45088f196dea960c131619663c4e8ef18662d7735ea5af24dc39c678a5504f52760b7b5ab096d3022f46844ddab0f55bc5bcba96d60c274b696717a604a504e97d5d4895dc1f46b4b78739ea5d4c0af26084dcb39932965bcb69b632c639433754f)
(br 156
(k 8 17 0x19914659d8d36a2746eaae1776f54b0de85da96b694312f1c62546297730208b5b4c0a962d4102b78c7524cf1671b62fcbb859c4ea96b681f4438db5b46997d17ea48b5374e1017a67af2061b5669cb79ba3ec5198d5d41be6e86356733262d930a50d915e6eaeeb6a962fa5d408536c58a925d4beaee5e4a08c1943292505a157cc29fe2fa6f9772de3ec6eaae2c4d699f32e5eca19733065e53b06cada2d46298117a1b21464b8d39ce3fc709835dc0c0ad65589d172c98c317d18e354529811726f4e71fe6082ead09971627396f3162da32cff3754f)
(br 108
(k 8 18 0x4e8bd12f1b62a57712a234326b6972b18b38bb8cf2ea6d8bf3fc354294db8bb1522f5a13563420d52cd2f34a6045b89517a016b424a88d2da3166e8c13022a5a111a5dd2f17a61ac65bc5b419329467ada2f52f12a70aae4ec1862e5631c22540b0b4a6198d302d09932825e470a5e4ecc1a8617a6045f96d0db05a9f65bc658db5d4468bd30255d770ba9671122c2738bb2da2f46398632cdd53c5ecc18bd1993025d5a100cd99274df1b632c448dd1710b31deb68c102ccfb684c31bab18b682da6a92e3bc5785c4c094a225773ec6ea9e06ab326345c96f10a2f44e9772c6b69a50ad5e4e10c10b39815b4bc96338460c3d9ab12618d2eab696315e29444aee0ad14a2f56d2ea679f60b18f6d094f18a60c58d431965bcdd3fd4b)
(k 7 20 0x3266148d1c20a18bf18a6195f1665bcff2ae6e84cc5f9573756117a17758c316b1862d571be978b9a966b4658cf3d45f8625930f52c61eac0a965ac4893b5e4a7982058c68897275773bcc28cf0310d598603e8c57d4c353c599fe33c5d8d32ae6e86e86adbd16aab98d2f62943166e98d14aa4837433e4e9865e4e714aa784e92e30c6f8c717e22c4d96f2be32c2c6618cb53c598694cb96f58d49374c68a51c67f9825b575))))
(br 146
(br 160
(br 168
(k 7 12 0x1592fe3d4e697515916a4dca1b7a3fcec98d06d3523ec26eac9532de7296d2a62ccb39ea2de59d272f4c683d46d8c32ce1be6755906aabe73461a4e4b91ac289d0197634df58cb929e2ce274ac9fe0bd6540ae50877db75e4f096715eb69993d55b)
(br 114
(k 7 17 0xad1be1557930a54c7199a2fa38cb68bd1b4739590bc99628c2745494b2c62d4639862bc4d8930c6ac6564b697536c60cbd1ce2f2694cc96131a2bc6182ea55aa660c6196749d851c660c5e8b717e37cc98932a658ca799a05e5992accd17a7a9591cead92e05645a94632d773162ac4d8d32ce5856f2862da56c2c2168c30ea2f4b7ab216d2ce6b4ccb4a5d4668c73d54b05e5595bca18354b69a12ee2f463986a58cb49ccf)
(k 8 19 0x50b3a33c3546d2b6654c294f02beb69632cc6155b18633cdf1a62ee684c280dab7af25b55b19e30ce3634ac8ca9ad3321a25899f16e30cc29832cccb96f1592ce679be16665cb78a599e58cf514a06b3fcb797719932e64426ece99131a65cb7aeeb18cf1853723455902a8ba27cb784a8d11ac69cf09830bbb566189f2cc322529bd13a774332488c91622745d25d5338d75334778e715f31a5bc186ba95f13a734ad97938c6781e4528cf2eaa58e71c637cde98514b2de56c18554d7534a2a4bd95b38c5e8a998d2f609d694baa967d99ab684b8bd14a5d44a95b1751b62f2bb95b3166686689d1aa76448819a6ab1aad8c337c698af0ba94a19934a24457af22e4b0aee764fb1deb194f058c5b4af966294cd17e718d30b696152caf96337c678e749cd9)))
(br 155
(br 168
(k 7 17 0xc1b3a59c5f9b518e5d4768b90e33fcad8d335a1697fcbd8cf32a6047f86796932ac69ad29e19556cc294f3b57115a1be38c3b4b8b0a23c6fc6d89918a2b4c334e54c578ca8df1da0fa614e33d52f0728310b21b47189d37a5c4528cf674d6825c529de2b65bce30cf185224609d7136618d32de28438cf56744294f2b67297a0679be23c5d9722747294f3b559)
(br 172
(br 180
(k 7 13 0x8f3447194f18e37c7a83457d33a07f2de54cef1c62146997a60858cdb1de34c1bd33d2f52c698df65c3596730ca982f4c32a61771366cc890e654ca7afa7a9ca3066446082385d33c4e9531a63c60c16d4f689d6fc1688d0e60e62ccde8c34bcdf0588fa30a56c4f9912cce304f8c13566459d3d4cd)
(k 8 14 0x4886132634475c6f8850db4bcc1051aee62c678d329e384dbade2ee64cd696f1da31c6f8ce8ed0c62b45ccd9983326bc99e5854b0ce9820c128c558d319e72828dfb2ee6698b07797a3d46f86197712a5c4638d12d43a20b43297a654ad867577326be9ca38262ccbab61acfa85d6f4c99730e16745299ab18608344ef1b633cad9363bcdd8bf14e728b32f418228ce68db33c348d11ea2f25bcb195b37ccd52d8113a1820d10c34bca98fa729825c57d162654529ad1da19e344a78d319e978b530a30cda81a6b999f36a16b5a6f856cdf3d4608a50cf3165dc78454cbb9226746886d8d32ee294796f416e2acb313e65c528558b733da729e768cf8bb9952f2344dc8c16f42c4fd8cf19d35ebbb4e31ce333575))
(k 7 15 0xff03946cab66d8ef53cc683065e56313e718ef02ead5b3a56cc29c659cf50669712ec5f4c89851852fa274bc977152d78ba99119a2a59d38cff17732a6acc88b27243588d0fa274ba97d3bc7fa9e37cc68186c6b060f519a2746cb8a68411ee79933bc59aee0c36755352d69)))
(br 161
(k 8 18 0x718ab18e60ca599d2f20b998ea599e58c728e711a2145c8b316a3847694b316d79792c619d32a979271ce624625b72fac99576040b899a5ecb5b165f462cc186acbd8cf13ec599a54cbe8575642c428c5e8b1152608564b589f62cd086d30654c6443996357ccd3fc06199ab8b2260c0bd105b75652738c19a624be9c631633c1c65e8d13062b4be98654c774de9533355929e7281bd274469bf10a60cd136a08565ca9983395591b20c156458a4e634e716b2be5f4ea97112a724b38cf296089564b586397d32ca99ca18b57ca99bd3125f42faafb065c413a304bd10a19a72971564ab9c62ae53cac9bd162739eab48565790e507f97a39d8115a664c685e8c6ae268c568b8a5e31ca58638ff1c65c456ab267b5e1956d4b59711aa6644bd8d2a617f564b8861a5e52d9d5a551)
(br 165
(br 172
(k 8 14 0xd11c2244ad8f519e5e9611723b42f47682f4c76742eed59bd2f65bcadb5a6686749d016616b5a56cdf2ee54c5299a0c72de54cdab5a704ad89d1a276aea062cb796236ccd12a204df2a604e953306c596f3447a8911b677ad218e5bcc98b785e4bd19a63b3a56cb08142d68755b4316558c713a56ca999a0cf334688ef2ee36ced5d42de6385585398e6096116f17a5dc36c33e5dd7328c62c359866398333c4eb4a023db72f6cbb1656cc18b9ade186a9ad27283025e97b13a37cc71da5b4ad8b1ade54d51)
(k 8 17 0x658df166ad80b964d993ed5319e05ab021ca18b634c0b0626c5799e70975166274549634bc60c316355833d4638932c20ba9666fa4e53c1ab32ec4baa63cc6ac61ca3d429468b3231a6241e584d6d5b4c6ada694e51de49ca7b423d43b26694f1ea295c5664d50ab87789f2f66a98631cc98b304d99a7db16196b7aee09d3322eccd1826d4ba8176304d1157394c30ce9a2365273bd530df1831ca284bc9530548bd15e6c9f6b68664e597b2debb9dd2be63cb18b195f3025ec639b52de6f9530cc85d3ba214d597515e6c9813eccd4bd6905998349cb185ccef18ea98db19e0df58c679a714a2bccd95f0ad96f60cc79ea6bca9a5e53d51))
(k 7 14 0xdf1c62943b45e8a511ec2855d693465ec70c32aee87914a2bcb89535a563372619af0c154d7f32a604b695731e65cbd967033e5998e26ced182274b896d2e457ab232a2d667c5d4c12a6d79d92da0c3ba65c8d51ca1ca38c4d97a6342d4488e52de46819e294c7244ed61436668c6a9cb664b79632a60bcb2a409e12da58ce356cf5)))))
(br 126
(br 156
(k 8 20 0x524b38b4a9e29eca951036c73b32338af17724e544739662926646d8c7374c511216919a2eecc9951725454f1127543bcab9410b4b7aa79953aa5453b057b5a5dcc389d10217739a5c88d13a3759917a939aa0c73743bc30d7d3466f9811b23ec77aae28c6d8335692a6374528ef524cb9830635832de5f5732f64bca98ef14a55d514ecbc96701663cafa5a4df1ce0d53bc6388b18a3346eaa60cd37c73a9232d2761409753ca88ab96b2ce544ca8e76146e90a1f618e7394a066b225e44e889142204689670dd1ce978bd55c18b5dcc317264d4b15727659c448a55446b44ecbc95f5a4cc832c9711229473aee3754f3556d)
(br 160
(br 186
(k 8 20 0x5b5532c25d96716f32c668a306aa9e2ac5396d3ec9b8b50cf9ab0fe634498a73ce65c254d958c34e5f4c58c558c38269cd518a3255312e2ce1a7354be8b532ab19be32cf52c20de97931a60d632da67cb09be34465a4e0a1334738952be0bb32a398972be1c158cdf2da32cf52c21632da6d4a59611866f87a96d39d27684b30196279de54c4e8c71f6cc8d91362fc668950a9b5e704b78c714259c349ca5242be93887326738739610c212a5246595f33418ab185289154cb695f49c0c5962254b695f49ce7296334f52cc102e08d31b236c3689522436c4d8af292584778e71ca16d24c3f9370e094a6546696d2bec1836c7794654d6f53c0fab08912cc5096d1ca26caf8cb39c5196f19a3447796749c59c6196d292334f525d77)
(k 8 14 0x1ce1f6d282942f46f9aa5246c4f558c364658df52cd38db29262ca98f558cb387a8d11b6a5b265983549d2923446d8294ef1b6634e506d946634669872a634d6f0a495330c7aa661ca30e2bcef31659c598e749d772a20c7ac64cca99930624f56f5791b159d6f31a2ccb0ab60cd1ce5b47aac6136524b098d4cc0f514e63961122b1b260a7946b78b0a6663409536c7aac65b4a49612cc17a6a912bb9510266bb8255951aab19b65ecb699a18a18a18f2ee5988936c728ef58c658654de8c91aa5b4db1de60d514ec28c26ca48e51326f8598cb3262ece70a33bcf556d7d))
(br 164
(br 186
(k 8 18 0x1bd2d25dca98528db34a37d6d1965f416b69cdeb5a32c3a83ec689da32c1bd56c6191e5a49b96b36d771be0db1a6bb8dd0ea2946f9dd2d654cc7ac66686e98915e324312518832c60cd192304c72c2619b60af182328911da2d4528cb3bc193294bb19662430c6d8792da29447b2e544e753c2b619b56cab989192be9be5bca985d89f3146485536a6c47698f31231cbe98d6f4a78bb82adbd29ead9b50bb9a92c65cc3798a2fa6a4b19ba9992a32ce703e9992da62cd11be5f4488a51ce77a4e0a32da58c66855cdd2c65a4c32d62d65a4be9566f8c11923bc52818e5999230c3e8de96b2a253cc51be2b66e802a265ad102174528c73744d8ab11e4a82fa53b3e62d2f39cf5)
(k 8 23 0xcd3043488b15e4ccab9871ce49c2cc6098d0dd2aea79c506986999a694d497336ab79c54ec9398a2ae67cbb8c72de0790aa6f99a3bcf50df1da1632becf99b35a7d9330e2768c1186244b49271963d411ab18618d32d62ac6498b6b430c6985c4b32b64ecd096b58dbb37ccd1ce18e09b8c718666b3e5ac44ac633275433425d6f2d25448512a6b53b36c36c28c479773d4b4837d9306d92a30c5e8a55a42b66d96f544a9a7697b0a52c3c2669271ba714cf8b79512a697858ca79da694778e729452c558e72a60bb1326fb162f4778a33d56d))
(br 194
(k 8 17 0x30654cb783062acc388931e1fcb30f66fa5e1632ce604df2a6294e49b717630454c1666f8a52a6b19c91763ed2f30c2ce6a8c505f4952ce6a8c337c648a30c718a24c4d8ab2ce9b971195059b8626cd597b2c631e654bd986c08cf96d2ae30db7030d9f3025b4973660c558cab96734e65c5195b039b2a74c5199f2c66a9666fa5e32cf50fb176186376599be3945bc1aa2b9be65c7d9462e2122d68b098612e214368c11126a9b627c4dcb3186244c533a324509af0be5a43d8890ae2b630cb78b197f392604da9a73325bc9b1226d8fb4bd3b)
(k 7 16 0x31c6594f3d419929e7a9ce2fc7d8d32de3bc6d86d92f2ae9dafa04a9aa2f4609630a1b067aafa52c0a12a62945697519d3952f30ca786d8f514a1b63ec4289b14a97a76b6ad22e22deca94f1b65843bc971122b49997b1764dc779ea2fc6d94f19617328c778db2a616602398a4d8af1aa6d8e54bd3b5f41aa6f8cda5e5d4b99aa3245d8cb2967a8bf1de36ca78598a51ea3bd3b5b55b)))))
(br 122
(br 182
(br 168
(k 7 13 0x25cac8e50c71b4579332d26f4a5864ab62b258cde9692b66c4a59570e31be0b9614ed8f9192739974bcb302b302995394cc8a95a44ec578a933e5d432c6f8d519e979f2ce852d692b22141e4c092f1ce5d4768df0599be52cba8bb3555b14621c739ca3b44e8df1aa174ba9f2325790df1e3336c2838d2f29637d5b2d2186354648af4cd67)
(k 8 19 0x17725e52cda8a997d2ee4bcd6997296cc82eec9b5a57ca59532aeb499a39c06f93aa5ad20472fe6e8558b70da33c6e85f497975296cb9ad11e599be0bb35a23c359667199ac581c24cd8b2fee68612ea0998f238cbdb562965796b0f90da6149984ea76ce9852fe55cf09672666f8bd29e38d6900ab5ec9d37c6e8cb10aa594f292ba99a316316654b3b4a56c4797505dde130c668e31840ab64c569d514a3e4ad99152ca793b1e438c61862ca9bd223c6596f442a597d32a53c186559534ed69395590c99f21b4d08cf10a284c28509aa12271823c668c253cb19bd342614188f92f228419664cd4a9653cc29220a331c2949d1be1345b8cb0cf3c262c6195910a274cd5d438c67819a4b9c633d6736a5f41beb1b16d89caa0981))
(br 186
(br 160
(k 7 14 0x2967c8c72d43e414b29e619f232ca9b5a728ce9aa2c49d30a09125c67830cbc9632ce57cb30c904aaa65bcbc9767c8cb19e6a857cacb3e296614de94934216e30c5888f2b2704a4ac65985bd5933c2be5f4910af8d69999732658c1a95632c58cac95f3820a4b31e4f937c30a3c8d0bc228c4e9630ce0c28f227433b4e564c319e2be58c6783c8a15649738ccd)
(br 200
(k 0 0 0x0)
(br 164
(br 197
(k 8 16 0xa53742444e8ab35a3b45f4bb9ad30a3c8c91590b18f255c649665ac0cb9851e5592ae5ac479be7c82c4c31c62ae54c5d9666eb4e53ccd0779696ac39d331776c4da9972de58c528719630a596356458d6b65ca98a996314a634be8618e3312acb562744d8651c631c9b88f2fe58ccd9be1625f423cb19273264a9ce99b4e1baa79822e61f72d65bd59374de9570cb88f1764cc60ab2634b58fb8bb32a5ac4d88f2fed68b592f0b7bee26c4797f32a5adad2ae2b255d8d8acde9be2b25ac5d9de53cb5)
(k 8 16 0x5acdf1ce3b4304768b55dc0536f4e32a61da47867d63326dd85f58d0dc8b55dccf9694cdf72a22a63726698d266545850bb987386654558ff2c664c7719b30e3de39dbb71d5b0c3afa2d4e28a5196634334d599f31a999511632ee5f45d9872a2cb82757d25e3fca9ae6e09662a217d3048716217d3269396332a2d6275c10da6142b655cc9afa1b4c292f7dcdf1852b633ca78bb1ce7698a12e55cad92732a087274e70b519a768304618a51363149d0979992fa4e8d28b51561b4a58ada5e5c4cd37c5a44cae6aca9670cc492f2e261cc72a60df17332c43ab6294d39fe6e8a59572ee54c739da598ef049cdf2a64e8b599a1ce7691e1fe618b313a204a996f374558c1030d7d19e37430c55aa6609ce544518ef05c4cd18a55ca88b524e2b25cc5992711e44bfe5bcca82d4608cf2deac95124e654c9b4e1695f4979576f4df1f5af))
(br 168
(k 7 14 0xc132a2d4b48729ca72c999692a66f4a79823557d1f426eb88f93820df3e4b486aa4e2d4d49591cac687c95b2d256466d3725ebe93a6152f16e53c999371763bc739532fa274718f2862971142c294f1f2274679aa768c9)
(k 8 21 0x1ca34e5a47697d13a71a152b65bcbc8b500b26084a7141b9973265a463b5a4e8451c504d8cb1621749d0b315623c4385ad699a6f830c65979274678538a10e628c6599a7280544cb5a0599772d4cf0526396f2a656c35ac59fe32cdd0cd19e5dcad9792a63bced52cbf81f4dd1de5bc76a9e6543fc768c70d68f27e4528c12846e85a9710cb899302d69851825c4508125852e2182374d498164cbb96a0452ee5a8e316230419e30c4e8b514a3e8c7030cc2beed698141a774b598d2fa358a1394897fc1b4608618b1182705773aa5c4302f6b0ad3b3a0df72c7f88315623c77877b265dc54c19e2ec299713747786fb0a618608cf2ada72d253d8b0ce8c10c12de3e8a1394589851da1ba2ee5bc518b71be23cb599a3050a93e62cca86f8ff19e19a518778c311e54cab0619ba304528a111e33c2b65bcc6b2715bae5a811ea5b0654c7196b3ee65462d332fed394f6bd37)))))
(br 168
(k 8 16 0x30258cd393b0ef49ca7830cbd172324568ae0634d51be5a53b2ccbcb6e1ca2e4648a91da1526f98a1ca2d632cdf18299ac65ecb49d938a604b59b134615a69ce5a861ca274de9853021be33c72a4e2b82cc728825ec419a72d65e5b70b498150cb196b06f4c0ae65adaf37d332be4a85c8ed15a31c17a614e3133276614df15e2b4614e730421c518718cf12a37c478c2af2db9332be72ab22de5c45acac8ab8d51be38cc116654cb8b5e57c5786287685d12a2bc728bd24435471982c285acaf96f32c33cd51363b42cc518cb1ca2a45c94937c314678358ed1726146f8cf2cc2b4b888f32ce73e477c678e518a11c9b97f0c51ce324768d52b4c08e305992e54c718518ed1aa38cb79790e71ca65cdf205f756d2f)
(br 160
(k 6 11 0x1a115e56c659b716337cb38cf29216310c58dcb186718b1839d631967c98519e53c28cb19671863156318e23c3894329e54cb399acc858cb39f26146795b6c4e5)
(k 8 13 0x2ae32c9d99f1770dd1c6b794315b0e35bca79a72ae50d2703c9e53a627cdd87325ead8dd8bb19eabb1a09f50c6f8bd14664c2fea198b38cd58de86e96638c6a46796b50cb8b5a55d693341c2b88f917a186794ea8f915a0dd3e41be3d9c2e684a8c2d584e854d3317b19637d692de52479056cbb953604b92d2034e27b2a4ab026347958ccd14927626e5256f0dd1ce6b4145494cc153734bd19f6b4c992a56c32c678ef19a5e8f98856905e8f932656d8130a1d774cc497b276b4ac61f250ce69ad0a999a9997b0f92921f239c6f93714699b1a0d28ef74c65b92604bd9895a5ab30458cc98308cd50c9d94f095132608e103eb5e62c33d4311e34e59cc59634dd8d14320b0c119a31d6f19e2bd3760419d2b4c99811ceca8e10c7b3a4ecaf8bd2862dcc998f674d4ba6384a797b1f56939559)))))
(br 118
(br 186
(br 147
(k 8 17 0x2ece31a62d4ceb5e30a38c728b51be34c314f95440cf31d5933262d4b0564ca9a637c5282a8dd08f5645290e5a97d0fa14262c47831c6b18a284b52a638c0bb2845a8925f461cb998b2a6654be8f2de82ee2383138c6f8ab99e04d93a5f58b18a54c479f2d394f335490c598b374d311e25c7394f1de5cc294342704dd27462bce33e67ce31a660d771562ec7394f18b33a59c698c516a39cdd6ecbcaa60334a538c5d8ef1a609d6acb78c512a6eaa6a48df19e54539)
(br 196
(k 0 0 0x0)
(br 102
(br 156
(k 5 13 0x292c98366588bf3069b97d2d671aa636cb695f0664972443c8d117ea5aee0c5322a98b72da5dd4f)
(br 200
(k 0 0 0x0)
(br 164
(k 8 19 0xc6a5e09719e55dc942231cca97d0519a62fa254e318eff94b0d319e31cb50c52da615ad33e65c490622c4dc99536a5f4824fa9952fa3cb7a0cf16a2fd6b2e22de5f4e5aae072cb312e359992de67cdab5aa999569d770b113a1f43a98512a5f43c2025bdac299d6bce1973296508922942fc559732fa15619c6789d2b6294a102fc55b925cda72b6688c23820bbbeee68a51bd67cc5803acfb3a1f5c12dafc97d2e68a46bcbe9730bbb5e1d47d96f33a294977247b432ec28a56bd0a96d1f6705e11e55901e4cb9b62746e4519c634d772d60e34dcc996f296a99730e19b92d62dd8b2a631470ca59f65ccf958c28c16d295931f262d6f17e24c0d128c508792c64b9b665d4f)
(k 7 15 0x35e56cb69c318e1b60b6aee5ccfb0925e46d8cf31c2ac4b8792b64e95352c0529467d98e62d4f0bb9a2614678ce89d124ad8a50c287d2e616a2959d13a509b51843941af6b44931e754be92a382e68255af316705b50588526a462c029734b3316f09c16d42cc5388f3da24b0a4880d6de9b638cb998d56c538bf33a2ecc99771eb38c5092e294698bb8a516e4bccf1e537))))
(k 4 11 0x1dd6b18e6545b96d16a9c8e52a2272738dd))))
(k 8 16 0x12e2cc1b538ca59730e1077356154c38ab6d4a79953eca56641563e54b07cade5f4c29614ec998316c998352c9995b30a23d8d2ce54ce51aa60405e8d514ae98fb4ec36cb9292c294f0d513349c7294f2f210a294c28e50beaf260cb986d96666c3d89914ae9a76ad8c2817e33d3b2cef397b29e614e5292294f95440ad19a3c85453b294cf29e16b19e5253b2d660cfb18e67459967296528cc94f1123446394b355932be0b314938cb789d1ce528d30b32ae34cd55dd39))
(br 160
(k 8 16 0x294a5b263e4d098529e1aa2dc9732e26493ade58c4ecf930e4cc67b621534ecc397b29ea88c78e70cd56cba82449dade52cad95133c2fe64c1b88f5bca9828c5fb4e53cad8e72fe5d55131a7caf21c649c7394b2c63221851b4f08d932664429412ba8b78c984713636cc1a96679b10cf14b1ce4eca99862c64ec5f9612a639ccb9a67cb1604b997214cd1865dca79930c317e53cb78cd15e1bcbb8e73e467862cb7af65f4c89a71a119a6e5630cf2ee36d4b29ed282a652cc32f25bcc28cf29ed392715e1bd7518529e33cd395b54567)
(k 8 18 0x1860e65bc9d5a4dd97933e644f09612de308312f2374de8f9050ade69c64c7089b11e5dd8b2c2488bb8c58d11e45e9e1634ad8c59a93121f264cadaf2ba8b78694daade754559b332654d9d15e0e79de37cc31b6c5ad2a58b7a9e156316316c99bd30a2de50b4a6743c836ef2ade0f893a2acc99b540236d6f31ace8af1ef306634ca8619a2c5ad29d85286d14636c578d299b59c039b4aac953296057ba65ed632a659d058cb4bcc314253c1ac2784110e28cc1854c6a9423645bd796b53b5a44ec5294f1ce34c19e32d3b79cc29f229660c5f9592a60cb5f4a78d51c65bca994b5e449d6756d51))))))))))

def case_4_0_2_2_1 : List (Nat × Bool) := [(128, true), (129, false), (130, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (148, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_2_2_1_closed :
    ClosedState 279 (0x20660100000000000000000000000000000000, 0x400000000000000000000000000000005099c600000000000000000000000000000000) :=
(br 105
(br 175
(br 103
(k 8 19 0x12d7d0ba14d2de52ca89c2524578bd1b2a38be819b5bcb4aca3645ea8e2f662cb6a7e5cc9b85eceb156a496a034a8e7587713e05b9f29f9c65cc6a97d16653b2a14d384644bd9652ee1e331ec59c6314b98d504cb36534a897b2e6708325492ee74a7e3ac61811a2bcbbb665d4538ab5343ac4d8ab0d20b51924296e35474a9230cbea6ebc85e88717227cbe8b482d24a96e14d5a4a598b312a3aca354e12e605e87631432a8e564c897b13e5cceb15904a8b32854715274aba17b1c22a46a95917a5854d2961795345a59b3ced887734a634e13326ecb894b2c207f1a4e91ba545651b22f65a4284da9970de324c28648d519abc9c63145ece95254f0beaca5642dcaca921926c4cf98d10e5f49b98f27c2d49f9370de63c29a53ca89752bae28a718f29a53c775942dcbe95914e4dcaf02b4608b518c579c60cc6198f19a2d21fc5d8b32dd49254df)
(br 131
(br 97
(k 7 16 0x5e96d2d2544509c22ba74959624b48a91365acae98f2b27aa8e634bd8df1b23169b8204508d11522f4e102e4951a22f4549ff3c663ccf86f12426c6498f1b46e4bc86f2d27e9eaa681362c4c6942748d116a36416a5edaf09b1a2bc9ea2f549)
(k 8 23 0x2c25259b070b6218c749b53025246aaba56c5a479cbe9663f4794a711eb582de3793f0852fa17c5e96a1472deb291e1661bc588bd1fc689c2173384649d21890c45a8a106b1422542de358570b2344e083739e378991722d65dca591e61cc915d38656c9b85e8c91a2a69c27a95663c0c95e4568b11ba3345a8bd0bd61c4a8bd987574eb18115d2f4c39312a20255692d47917a624648b906e8a1204574951624caca364e10134b35742307e1f4478a716a6543b8de63c2795b1ba2ba594ca8d12f62d462c644c09752146e95b0eea898f4fcb59372ee17b6cc558545b13025ecbb85e4ac8fe3f47599d08dff2d22f63b96b31ea68468f183f0ee23cc78b32b61ccb58de1820fa5a90a595493d4b7))
(br 111
(k 7 12 0x2925f4594ce9492a2579bf1892e2564a49873d42fa5444b86f2bc649591512b2524c39ea4a8318c91ea3846187a82bccd37e3856b0668af15c38975324bea6e63c9f0fa25c6e86114e4a8708b9204598262e593f14e2cd9b29e3b827e4dd9129e998b52bc4fb4a25c6088d02fc8d3047f15e5a464829c8713e1cc1aa408b12ca2647715e344b55245245a85c8c106b13e5a90a1372e40d4b5182c68dd3d4b7)
(br 155
(k 8 17 0x5cc29a508e32e6d994917a4f8c79611b25f43b82854d2c2788dd30c39629ad79b32e65fc9f2fa0b49567a8eb1860b51323444d956334618b11d6a497d3241c63d4f92ea354b793f1492c2364ab2ba2f414f6ec419d2534788d930c81087186156154ae8c316237478b5e5fcb08b495d061ababf8ab19a07275426c9f605b351caf0b49422f40e1b2e708bd316d9aca31a624b59ea5ecb099d0b4831e3fad2c08c317a509610feae9690ee30c668bd09e4fcbdaca15e2f42bcd288d34e5dcbd9af17a3e8ff819d5e5cb12e5dd691fd15ac090a304a138c6ccae8ad162334578bd02f223c8531ac7b665d4bba665ec539d6172344609891ff5dc1c1322a78a75a4ae981182429eaa68d905990a05c578eb1765846a85e46ccb59424282d2c2718c316932e4fccc97b0bd96a3445e8c1634f5524b7)
(br 185
(k 0 0 0x0)
(br 159
(k 8 20 0x43b1e0b331663c9990e708d91baa383e8d117e1a4b28c79af36e29ccb8af19716a63cbb8fa2e58b2922bc0d89f2caf19870215792ee2e4c78d130ec58af38616a0e62da60463172428d156dcb1651421590cc358a70c23e8af17214e266574b90538fa6dc9888f30eca8c60d917a61c7d2621ac4b6cce318909912e9889514263cdd16218f1625095d16a5c4dc9312a20c48c92f25aa623f4a88614c8b36ae98f5946c9c217b2d43794d3b629cae8525952ba5645c80b8b531e25bc661c5e40857d4c3af2574bb87a4b8af216a4098f152e0b163446eb9606f544a48b90c0a925ecce9712a262d952ee1ff62d872b21972eed894d30e5d47eabad9830267579214a38dd18d28e0de7bcc78d106c6e97b2ccc384695d07715e0d9292cb9871fc1dd471baca82d4a70539f23447f18151c6eb823e80de3b9e33ce7eca731e2bcdb9af1853022d5471ad9b3d4b7)
(k 7 17 0xad8773846a94917a1332cc5e84b0709625096e31418762cc79db03629dcb29e7ec998c38751bc4c9511f20ccb30ee53c5394916a0a78fe674c39c2304538d51e2508c566cad90e04797a30e56ca11b2708971ba2d2624be8af2c215ec08d93c4c3)))))))
(br 163
(br 103
(k 8 19 0x50965384648b915ed19492d4748b09a52a2364384584acb1ed18708f9356544ca827a7096d63da31ba2ad6f29a618bb870966354a494d57403eb1e574c9942614bf96f35e364e1292314594c796f02b559594cb8d9292d09d2a78704a798f384758e90184c32ca6543c94f19a264e91d65798b0065c130d695fcbb9752de5b4d68f92b21c2a78a71d61c23045a8d518a5455d2857d0f92ca584c598910e534a88bd0215651b2708af0d91ba1dc578284579ef3a46c8b08af3e41787bd691158f29a2f4c368cbb85dce157453a961851615fdb33162d25146e9610b094d02bd7f2deed9c134e2f41b7540299c25957f5a4a296f684c368cba8eb05498b30a29d6517a525950284e11d25f46e9852c2525692ea5bd4f05097a5a4a496f0e08c4b162cd652c2708c11aa0be9422d25f4c4b52b296118b524e957537)
(br 131
(k 8 16 0x7a8e96e43aaa88e9162584e1061a7a544e11aa29d6f2fe36c5bb4608130d8f674d48bf18a64cb7977654a68cf96f1c215e614ef870ade2a97f05a8e96bc2a270ade5346f5ac3ea584b6949142b795b07a981196438bf5fd5d0ceade334186354598993a4324eb2bc169574dc9912a2324e116f1661fce91773aca11961a32d672c951666544c88116930272d5d0bf98b2ea5ace49925a5512b27aafa0544f55fcdb93f3325a4e115e16f11e7083465aade5dcae9ea354ab1b23a54b05bc549861cce914d2925a4ae8be8a11ba619ea3ac10a374f52dc18a2ccdb3662d2594b095d3842f4314db16e7e97e18f17a62ca58992ba2deb28d93840c51b2d088330ce90b79812ee62d5d33e63c2de5acd69c132229cdcad252d3d057ad6a49ea4782d55d1a2374b58d905faba5ac5e84f45aade559c217e5b8a71fd37)
(br 99
(br 155
(k 7 15 0x1a927d81535af3165f4c39772fe52c1c2654c99d22fc5e94d17d1ea60589292ae99f29e33e76c51977015e109d2a79751fa27cab1ab1ba4397f0618b523c5b8d517e1770db186bf8bf5941a4429890d61f4549eaae9c20e16bca78cf9930fa674629ea2fc75a9ab482fd9d2fe17f15e5d56533a67c67d493a561)
(k 8 15 0x5b8e127e53c584509d23647a82ccd798b142708d50a11b63d4c909995d2ea7a8c51aaac874561061ab261dc132e0d532c57b1274afa1864cc3d4254428dd3a4478c553c5f861ddb1d22fcfa99d1660cbbea7490eca84d8085971d227c2f196d795e36c539872ee064a922a46c8cb3a462a9e558cf86185d54f2926499d18a7a8b117e35475a9a06191e2fd9f032c9f5742fd3d2a2d796516b30a32c999652c218184c5a9af1b630c2a4f55757f1330de2fc3e88f15d29ab28e196529a7a8d953ce15a419d32c2fc5988f13e5dcc58c35946c9c2192274e90bf87711e2bd5d03e8a113623d7f15e618ab3d54b))
(k 8 21 0x28c6717a13d6b007ab8215c3eb49772c2c38ba838443b0e535692c22cc7f13e3458f12e0e107edc1534439f225c6ead25854f06557531e614d9b2625d692c230cb2a9e36cc0872d5d0e91fab093d2d2bf864cd18d527a6959529627a624a59ab6e56f03a4ceaca6057f079d955a4a48bd53ca687a99d27a5341fa3c54d30a5fd811850e91b2c08b51625bd496bd6b2bd372a2564b682854f2966743846a9491960178b22858714e674284b512dcb2661bc18b29e704599e25e8a71f217a1dc214a585896a508cb3859b070afe3c4998d101d4952b64fce11e2d996f0e112c6293e0e62640e628ca166cad9b30965b8c09452d20a32f42965e8573021e44c8d923cbe80951753d2ca535692a2509c237407511cbd05858f302264a897a27c8f2fa047b661e96912e2d2ad942789861a53462c94d0478870fe5e89715e1dcc316617a2bc618a74cc2bcd136cbf))))
(br 131
(k 8 19 0xa695b14b5bc688e92acac95d2fe19f23c27a7081bc5ea7a524d39ea634749595bc09e9455a55b32ec787f2dcb997f1beb585c45e9a732a644708dd2fab78b4942be8a93022bc5e9951b23742fa2a4e9514a495929aad810e219be31c5b8af0c08d115ea889ba923a46e9595bc5f45fce136637431e74a8a524a6ab627a524a694eb59860ae96e32461a9a52ca881592554926e5456f37c6c8515372ee2eea59d22f4cf12e04a8fe31d7f11e29ce9814d3d4a4b2e29cacad26fcb99be18f19b5a4b5a926fcbe85acc79ea5253d17a5dc6eade0b29760a72ba2f45889517e4c4ceaca63c6886a55d33a7ac628cd5359b2a2b9a7e14e5fc0d22e57337c6195d16f05bda92fab49bf34e10a524be9a52fe6fd4537d6b4dcdb)
(br 155
(br 181
(br 91
(k 7 17 0x63cf28a12c2675cb0be2ccc68a334e60455acaa28c7838d8f11e428c72c22c46a8db14e162214bd97104cb2e38cc398134a5c5a72c26fa920bcbfe1c6579491b6d781611f44c9c60429c6e5a661acaf1c25ec479bf04282d2c2344254688bd1bf1c2694f91f4e31fd8f17934e324d794903fa923d45537d4d076cff99363ce394937ed79772ca58417c29a584852ca364bbb1e19333237cbd9af215495e54f)
(k 8 16 0x38c3f5342caa2afe364a48c68139862f4bd8d493ea78b781f23f93363c2b88702c5c56f5249e94529a2c4d98d52661f2354c49791d2284638f138c9f029aedb2eca88f1463c4c489913e29a514b99566485bc1b2663a42f8f91621fc1f4d997531e3f49f0c618f1644396116220c518ab13e6190228a0d2ae2b78a75240fd1f26958f17a5cd3336e3c453a9a6d95e1ea53ca480fc7711e2bc950fe1aa5247a97306a9321a474857992ee8514af29230428aca992584708e22baba8bc8f52ba4f4a79490d52ccb984b1d2d493e1691723245a4648b94cd4d2925f4df8df8c09712d2ee9490b297365ca49a56a54536cdf))
(k 8 19 0x14ee79711766fc4397f13e2fd455cc29a5857327e61cbf97d2ca2dc0dd17c7f11e03d47f6bc2d1baa796139634674c999793125f4bf86cd4f1b152c5f1b10fee595e10c3161335c4be9651f2508be23c629cb2fcc304aaca5845945e4e7ad25854b36e5345d17a2bca49862dc0361925e4e31863845ccb79d67556516e5a864de32f62f66185b85d0bd595ff0632ea5846195e2920e1b1a664d2b6652d714fcdba9e36ccf63cae8ab07f14f4cc5384fd4d2c267cbc9b636418f5a4b0965534654604b8aba6245e98b31e4f53f05e5655a4c997b17a3442f2b297135e7fc5e9c61b35ec1c22a8ab5a4f506a579384ba9bb2e22d27a8d517aae8dd2c2a78d92dc1b6a693d29632453cb097a0ffae2a785b973574b793d2841792dc7498b17a3ad5d05e53f15d29e6ac53b66674b717932a2f47c8eb3246da9ab28d933d77))
(k 8 19 0x17d15e3341f4b7029ac6ad25ecba8c565cc39b32544f82dcb2a9a524bead625c07059b5947aa9a365690e92c22f4a685e83ea96314de94d3d45395637429a5c464ca6979352a48e15a56b31c2e2c79512ba05f464afea2aca14d65ce3a922ca18c5d92a2a4c888d0579492346195e37c62b56644872facb99f13e5858f2b219231c569af18a355775a45e81a75bc972fa64c69cbe99731cc78a766c02f5ab326594e3156e09b31aa13218f6cccd9a55946c9d2ac8c51ba3857752ccf0358a752c2ba29d9b31e2920bb96f594c78d93a4438e35645395153c06f8b5594a8b36cb9772bab999e3c45b815e0a2951266539be3859b65cc39775cc09737c53b3663cc39773c45b8c736d3f)))))
(br 90
(br 103
(br 165
(k 7 19 0x935946c8ab18e354e151c38c709a2d89071ee2ca32cd993f14a5646a8e31371a25649fb1e3856f31e32cb689f17a3446a8d91f231d5314e2da17e6e8d1018b28c855bca998f5946c9c23554768cbb8f305dc93049b1628459953594e11e60bbb565953f38d5d16d1523845dc544b694538c7b8e1704689af0e13154f)
(br 155
(k 8 14 0x2f2e29b305b9632febc99153c284fe98b51c5e97306ca5e0a93ac34e63d7b2c65baca344ae8b295d28e1975946c85f54f63ca396e60d6951428e2bcb9ad29e8af82f595674479a351ca7ade58cae97328a5ed610ca9a55ecd197329e07598f1be5b8b35ec63ca966c11abdb063142de75a8e35416e55865ca10d1312164ceaf2718b12c22cc5d80d6ce9c63442d8d91862ccdf05edb133a1e8a91792e65ecb48f9392298bc89303e5692de58d7916424d5d254eb57d49)
(br 175
(k 8 18 0x2f4619a714a5f46f8a12f22d232a53cc8b2e0ee3ac50b4eb2959544b98bc97f2fa5cc58cae8b7192838dd0d912a324ae8b737c5e82dd9512e29cbc82ba4aaca6f82cc548c9386708a516e83aa298829ea88cc99157565151062c56b3aa88bf6544a8c52ba284eb0caaa26e9591aa3654718f1f2694ae8bd33a5ccca85489f12a5742dcdf17a2ba71a623443445ccd98dd0b775ca3b3a574192cb94716eb2aa29f816c1e91a2943892e1fc62cb297b2dc2f6d89c734e58d4f2c27188728e2cc5ec6c8c516623ce38671aa16e584d3a9e798ca96f1690de3455d3ac5d9071a711a314db9970925643f8e316e192364d105b98f3147186f1920de5796519a1dc9537d49)
(k 7 12 0x95316665651962849915328a5442657d0a918a3445449e8d13844b811c2f85317a16d6f2ee75992b995d0cdaca3366c9c225c628eb51c28e7caca63ca78712c24f4e11aa7b804ab1ea995d4c4364b2a8e2c4e141c5bcb18544e10bb37c7c8e3754384b706c9c23e55312f18e5dc675473acc9048aa2654a78c51991425cc79162365a32e624ca796127a2844c4a394f2c24f4e11e6514a937569))))
(br 111
(br 121
(k 7 13 0x12f16631cc51c21693124a8d90d9204dd13e14e19d13e578bc9993d55130e2dc7aaa25e4c399d12a63c6c82dce3306aca7e14a09f38c5ac5faa25398f18b03e0e4264d90463342f24a8d9095204f515e5ba92af89e88917227e4f4af1b2574f1)
(br 151
(k 7 17 0x2d23c9ba5e4ac89917219706caf1823144dcd904baa25646398726e7a812a3d5b91a2364594688f52fa2bd95374515371651a22646c95903b94f5649b95313e344b69653d55f2dcb98cb15f12e1320359363ac5892a31c3690eb284dc5b8d630c5395e3646599216d5ccc794f28a5ec57c4d9b26a8a984c49538219cb389f18e53cb08775949b8d927a3d4e1)
(k 8 19 0x4dae6192a289714e428c729e4f41362ec63992a48f5196026d7329e4f4a48f1214c90c92e60bda925ccb28b11c21dc9b18a38d375ac7a8578b999d19d5244c8e22924dc26c528971c64dc853247a85cc851ea544e157c9f0aeabe53c9b95904a82357c568bf1aa564b4a923c42cc57d3720e5782beb5a6e0995247096d204ac9b205298f1665654957c6e93d037eb5b5e62c62a924f5373d4659861513740ee3d46c9c135e3743e9670ea4cd691c2a787a82bcc38e2a48a28c5a924f49919d1d470a6e4fc12ab4a62e29990e62345396129e4dcae86e89f112334770c51923044f98f04c88d2d6628d518227cb2b8e08c354589650360b4668124d55e4448990cb96d304409792ca33437a623ba923444cc67498899186594e30318651321dc4f9c64cc472bc01d616b1a5389915e408c1136a49332626c81824a8811a23653f0a70d621c608758bb1f4304c5524f557cb7)))
(br 121
(k 8 20 0x2eeb68719493667e9af18a2a40c3abab29265f44c96117a70a962dcb582da7a98917a22cbd95915e30549364a88cd0a89572da628cd3846eabe12e38402390ab28bd142af96e35457cb9aae5f8545652b263a7e09b354708655570810265512bc62885665451526e8bd06e9322e4b49591aa5dc469e218f1bab08d51565141265f4fd11a544548c50d795355cb99653855d16114e524558718ab1bab2a9ea59ee2ca29eab98728a3e4628364ab8eb1c6ac8758e15455f0c592e1ab5a44f4be93f18ac4aae2fa0b359c368bd12e499a32bcdd01853f2f6ac8dd0dd14ea893d3c52f)
(br 131
(br 117
(k 7 16 0xab94917a254b30324bd5249f0a661cad8bf1b231ce119a32c299870ca96631cc90af9925bd491baa997727a5141615bcaeabe64c6546555127a32cc90af93e2fce151c0bf192ca97713e27a70ad22f49b82f6408cd17aa485f8c519a4b93112a1c731ea496d2c2c395d57cb7)
(k 8 21 0x26e59409c324a893d27d531662ac5b93f03b9a757cc18284bf0b1704ca95d332284d388116e3648b57ccbaa62f4332a895d17e0bf15d57c9355c5fcad99131e28c6e9422f46c8c951c0b1126a39832ae3243b9512c25ac6ead22f53d0b7969142b28cbaae2f46c8c70a12c22f463a7a9b9865cce10409691162a4c32e652c264dd1625745e827d3d06a55d1ba3388b14631227c4c96d4f4c327e5e4e13d43125482545e95e2fcb706f17e2dcb78b997916926e61c5b94b524b78a98b74c4fd3544dca587f1422f452cd388527a2f46e8588c79262f5472fcbb8192a596954c9b8831362cc4dcab31c31e3d56910a2f4b7384f7))
(br 123
(k 8 21 0x29e4f4cf96f0bd5249e88d146514669a71e231459a6e1574dcb394518a2cc7893a5ccb68708d5292274b996d1e2559875ac7583d4e11d6354578a298713d5dcdd17e5b85fd4b2de53ccc9791922dc027d572fd6910a988116abb465842f95d0fe18f24cd197e5bc598ab52ca79c20c90c9524bb9455a4eb1e20a598e2cc558fe2fc5b86f16532a66454a62514a78b78ab1aa514b094b5a4dd54c0a5942b68b726c6498b2ce0b48ab4dd492ce2dccc8c93f428463c239a51664980e2378b918a704369ea594598a33241166ac3599b126bf9651061bc1af2fe2f45b24cbf1560b291e265c12cd4b050ad23122fe2aca79ea1c46a8c517aae8598a32ba5a5614dce1021cb7b2a1bc7099218a3345fa6e758f116932a2ac5e82fca916e2cc588638b72d23345f9c2b094518a0a7b86be8bf1a52ca654449912f45a44c94b3855137547)
(br 113
(br 151
(k 7 16 0x16e145264d39835f46a8bd1c20c3b2a31cbf1922a2364a7961385692b24fc2ce5e8af32e3d417ad3b72214b094e3846187c8c90c4b16b282f4dd3d4b75441b361cd2aca5e45e4b79835441026cab29fabe0a894f2ee584a717e61c9e97a3f4338c33c432a585452be4f537)
(k 8 15 0x4c45e95d1dd870fe4996f1f225c35e25c9315e1b263c5d8af15916d214ae86f1763b8dd7b5490de59cbd8234bb12e9983715e344a8bae0c498b59cbc8af5442bccba92165292498bb3c6364c78cb95e98b2a33a56c5f95d0dd1b22b65ec3f8bb1dc564a895d12e3088d2042bcd10429921822fc3045d524ac8d11c25dcf9704b757d3f0a49fa4f4a28a711a2922ce5e8f9049a925f41a9611f22f4bf17625d5f1921615e4508e12f631cc30ca9a7594b08e131229217b5e4b0969192a29a71c204c98f6557935e69c70a9eb585e4c496913e1e55d27abb85947aa9e6246c99d0c6b3a15e634e786c8c912a4293f5e4b0a9259d5f2dd37))
(k 8 19 0x17a2dc32418d1ad7919537ece8f512a574b70a6a4abe0516547097f30e2a25a4579ba0b703a9423147c8b731e364e15a4528bd0bd2b2524578d92b63e4524a895d2c2594be8bd13e5babe0b2284f12fc01c2aeb125a49331c6f1b25245199f31e29cb785a5492fa4f4a29612fc1922f595266574af4dd471690870de384c914a2c42c2ab9454dc4f8b39e53826ccce965654d193127a31c6cb125642bea882ae59d5f10e31c4caa24dd7913768cc906888f132af93728e32cf92bc2d2a99512be4dc0de9e95113ea38b08afb12364ac97a1b257c585373e4bf09e94732e644a2b0e56c2a665ca2b0e56c10210e549ba3f4d68c51f2ca8ad93d0a11b2a39c2b486fd8732e32e12656ccb8f515ecaaa2af8312b096955cc8979396384cb8b4a8e57d372dd2f)))))))
(br 110
(br 152
(k 8 18 0x5948d2dc639d6a9831cdb30e5ccaf8e95ac6786397d32e2dc368955943c9991e22f4659570af1e65bc78ad2a898705eab654c6595730e9e98697817e5bce133232cc08c554cf705cc5a4b18f72dcbf93d2facb8b38c51022dcb2ada0c9214b485b8c31665bcd957d530204c9332264598c72142c8b48c92bc2cccb544df2660b757ca58718228872b62da1f44d9b22fcba96e798cb16508516e2bc08b15eb896e324d957cc68c737c0e31523855f2dc55a6636d3f)
(br 158
(k 8 19 0x4bc992de5fca39375ac9f9071d636c5d8c719e1b26f8678df28e55c28e36c67b8e1572dc4bca39577dc544a59472ae38b5e23855cc71bebf9a24cc199754c9ada38436c679521072d6618a901bcbd2fc6796b1866893328c5907b8fe4fcb78d91c64bc2bc7185c4d92a20a9b62c09516a4995ac1c633c659454bca39570c1176364578b741cc31524cca100c95bcab8c72febe937264559ee36c3d4799863ac2c42a4be9b62dc6794b3445f4c78f716e3647893727e6f80b755cdb1be9b93f4ccb3)
(br 162
(br 168
(k 5 9 0x2d608727e649be6e42e653c599326e49333232cc884ab3a648a15f45c45aca99474bcb38b896753d69)
(k 8 19 0xb998519e7a4e099931e60c9f94726e1be53c53c6f973152678f3156b485ad851a21671e6c28a95a4508c281f4c1362354b48a953cb286c8326c396b364d4c025a407919a6a4c8bd26c9697b46aaceb8861459034952b48a1315a51991a259c558cf30a01bafa609ed10a07188a639422cda930a204d193229e5acab89796b61cd95c42c46141425689712a6c57118c54cad9472ce53c8734633a62c5999e29e55ad2153664679c1186614ad8ed8a11b2204c18ab2e633220467b82b498a0b48c65788712e33c459071022641a2b89d6324a965cb0816e37cf361c19eb29734dc1576a49916b364b29610f314f5f4b59d20c784a679523165845991a0265c11dcaba6e1bb2d660a9e62c6a9612dd7118a1575f462c508d92e655cb88e918a59d376042dc30c5b8c52e66f94f1aa3dc2c66f94f32a2a4b998333c3dc6a89719e5ccf35a57b))
(br 176
(k 8 17 0x9918717a3c4af8cf51c18e68a9637c9982a251cab9a24dca92d228e998df67417ac48c0861d65664ba95751cb48639071ee5a54b1be4cc2a65447895f2963cc6795226637d6917a30d9d1f415257d473225a4a58df26613318637c65ad22664bcb596529654b3a2ae644644b48b4ad657d472663366acc98bd16e6ccab9632f657c6fa6e52dd32cc5ecca8cd94b5444dca59072a25cc53d7b2a4b88638d115f2dc608f313720e63c658db14f1e641c31ccb384a90cb2a266cb998d2f62beba96507095f594bd8f31822bc4713726652cbd8d644b320998f773ce1081544afad20b718e16ea898f2d6978674d151c798688f352cb4b12b38618f326e09b91a8392f0fe2bd6533a2646f9812a65dcc897333c798eb57c53d7b26636c2fe5aca919a52ca786682a49310a64cc696f2f6b29772e632ccf1e61565bc678b319a7b8618c72a652d07384e9)
(k 8 17 0x3855334457d4f14b2be334608f10db2ce52caf9a316e0c116e7aa0e33cd10af19a57c6085e88b2de7b8f15ac0a93d4b29ee314bf9ab53d471be099384ca8b71c657c7885cc7a8cb1662457b18e6f94f4fc26462ccc86f9325ad891426740df6e4951021b4cc96b1a22cc6d8cf15664aca244438a319e25c5f8a915e32c79879a9e3ac31cb38c51966fad20bd1261aca38b5ace5785197e7882d2c895e17b2fa16e3b9be53d650f318667c5b8449be7a95757d2f)))))
(br 155
(br 103
(br 174
(k 8 13 0x2e6046b9a548bd32214f29636c8d33270aca31436cd48509c202706c392345cd915ecc98bda9e52d4d0bd8e9514a5afa0a112e5e4b296e165284be94b0b92fa6044d9892ec6a9c201bda1595973020d49cd1b6b298e709892f6748df8d11b675aee1c6304758719691a22a42d2bd9913ac708bf6ccba8a68e117637c3856505a4951666f8af2ca3ad492dcbeabe3120c53845fcaf8bb95f5a4cc9d615e57ce96045a45c8b49812545e8ad0625692a4c097d07b91a709d2b2857d8130a36cc48f752547)
(br 176
(k 7 13 0x57cc69812e6748594b98cd254e10609be65419a344b4af6624a7af229e5ecb98932f6b294915e624ca952334be9d24b8534a29895e45997e2f419a6f8f905157b29e2bcbe99a173302a69c26257918215f31a6197b2f22f6a79d22f48d)
(br 158
(k 5 7 0x6c44a9c21495ec709be2dd692e66f8d106fb06a49771c252d63)
(br 162
(k 7 12 0x37ca79491a11491423ad6916569cb899131664cd7ac653cb769428e538539d63a4a78c31a20e363c37c4bac64bca396e60405d74ca7ad262b2e0718e91ee50b1e5242e2a79832e629c9797d5a417969d8312673cbf8b72fab1838cc31d61c60b718e4c8cd3ac7b8e95e4324bcb4e5fc6b0fa62c478e91b22ccdf5957b)
(br 190
(k 0 0 0x0)
(br 166
(k 8 16 0xd29c61eec78a915e5d451c142709860c55cc5b9be0e163d4f5a415e2f4ce9c62ec4d8366bd97719a5a57928e1f4eb1ee30c372bd85249b31623c5b9921fca79be0ca1865ec6494f2546f8c35e4598df28e36c4c8b9192734c49d50a7b4213c758cd1be0d436b82469c2b286194f0609422d25e48d2bc5f8c919a0fe2649f9731a27083c86d312644b487713e30c3ea604b4a92164b99b30da1bc8d06d1762bcc937c2fcba8529c515e5dc2f66294ebc824d8915e524c887d2f25d4d12d20604ba992295c514e4a8af322234df3ad5f)
(k 7 14 0x324d08db37d8317b28e548c53a4718df1b62dc53ad202dc46b4abd8bd9db17ec786358f6ec4dae269cb1a9e52c1be748bd1b226c6d94729e04998618930da109e748eb2a41a5142cdaf636cc596328e5baca0af2dca394f31e30c5e45e4cd192344b49c62a429c2f4648714973457b3ac5d8bd815eb496f2f6618d96ec6484f1d65e4e904a8510ee27dc507f1225a42544896e1bc6c91a1c62bc6c8b71a2304c937d5f)))))))
(br 111
(br 151
(k 7 14 0x11a2fc3245f8db2e21aa2ec5f89b5a4c92e236d7321432ab39b733e302294674cfad2af94f2bc04696eaf9671b667470b127aa9a4f46c819ab8822d4f65c4091a25c6482d2d299729e578d93141922cc618e95946a8d95ed45)
(br 109
(k 6 10 0x1492f2b59892cea293f312584ae8ea14969c9717e0145496fd832ce5743d54d2fa62813a314851eaa696327a364e1)
(k 8 15 0x2bc2146a8c55ecc49921fc599a51c201b44a9923848503699238c4a95ea694f1ea0388da64a925855f04fc972caae8cb8d55e464b663acb383b8bb1c2575650973d54d17e36434e3f6bd80fe3cb2a16646b36e2838c8d1923ce69df135e2ed058d299d32a5c4b0b1227de908d0c934e539bf2f638dd75241dc578b91692ba2ccc53120e3524c1171026da52d21bd4922cb38e336438ecb8a70a72663049e9af1124db2e1acd98991726bcc096731257c6c9c664ad65b81693d54d1b23246280773a4e32344d85848d18a7fda1192a4af65f45797f0514c52bc7083341fda52d2a48b91c22bc18a458a506e4ccc49ea0528b722d4931a2e49e9b24683d57b3c56b15d03048d312314af0c492a314409eaa68d903a4e33aa6fc8317e2740c15bcb48952344dbae1891fc718bb2dc2c41623b8910fe458c51ea2946cad63254957cc3)))
(br 123
(k 7 19 0x7098e3d45142d27e942624648c56bcbf9aa1fc548f509eb5e708514c917a3046696629c7880a15ecc9234ae8d50fe0d518e508e13f4789c64f9870b49891922927e862cb49fa16f524c7987314ce97e6a8b31ea0fd3125843f98e2ccae8a93a4788156b094d2640c0afe5098e1421bc6297e3555d06398f5a54f38547)
(br 131
(k 8 17 0x1d24f97f5dc09e9836bc9f3847a8d95ac5f8970a4957334648a315e5742f6a49571dc5799a624b495d126364a918a11a29a508bd04fa9a574cb98e067146b49b270827d6b14918a6c9ea6189f96f01a51256b6bd492d2534aeb1227e5b8c5060a9263cb98bb1b21571f46c96f27e629d22fc2d65bcb29472c22fcc31560932ad5d1a2708478911aa5dc51ccd88d0b75ac7d1922fc66cb1947149322b789f05eac262cab9632de65d9f05e4ae9875959b4fca714527e32424c6496b1eaa68d905e45992ed58bf524d13f4db0478a707f12e324b72deaf85bc3165e8d91065f8b729c6498f1711c269cbb9a26d86d824cb318a62ca29a22dc0a12fc5e8a91b6344e115e3a55d51ceb)
(br 117
(br 151
(k 7 16 0x316498bf1c664a9a36434e648a10c934e3a4669f22fc71a8a072c8d5c4d92dc638e916258cb0a8a3140b72ce549c115e205650e6648ab9933854d1d23641712345f9b21652a4cc9853247c8315e91ccd3a8abc8bd2649e84f4af8c52f4a296114d2e25847893d06055f28a26d4d28e4f5910599612beca91257855cc931cd1)
(k 8 19 0x1655e5e73243a97d1d238c6c8c50c90cd1572ea1264587d14e335790bf57419d2158f1a766c674bc8e32c2302c89921927096131a429d76cd335346c81426c8c919abc95d524b757c9e94518e16e66ccf8d114e5bc534b38fd2fa2dc065567644c917a7e9492ca2dd8f2bcd383456f1730b2b16574e99a7322224bcb3658c5b94e23c0ceaae6454d63cb1a665f9b60fd25c4682854d2ce648991d23641fa4987b322688c519b07313220c4d9c222c538c58c515f2de5244c9653247c8f608514e15a233166d97e064b3626d7f3c6070aba2bc9e9615fc930bf36cc70b0b0e17eae8c915e37e1fcc594d2ee5d4ae8648cd2c22bc6c95d57d332dd47))
(br 77
(k 0 0 0x0)
(br 109
(br 91
(k 7 12 0x7c8e113328e574cd9873f438c15c7181d56727c5eace58cab9612fac49a22fc618bba664b80faa3ad658c51cbf14e5dc644d915e3e54527a2f47a94d4bc5dc57a7e5586c949024976364f52f215e584588c51b229c378870c7a9a58cb48d91566fcb0a667c8588cd3b26e4b49791b219a3645e8bf29c17a2bd892f2365333f48d)
(br 126
(k 8 17 0x364688c906914a315691622ca68d812ac5a4750ab965624b48ab96515221579534179294438c529c2c22cc2f86a3845e8d92926888f0a38566cce798f2de3649f9632ae306a6a665f82a4bd17e594558b12f23a4be8bb0312524c891ab597f3045d8fa0b594911e468c93225e82f2b39974fccf9652a4c89ad2ce214c48954bca396b53416128ab38a2b7a5a44bca2ba6448b39632c2574b5b222fc2343c9792d23245facaca94e2ae1922a45388959cbc8585670c1ace5ccb595d514b193f2aebf8ab2922ba312514bcb2a364a48c494917a60cb382ce3ca9a524b795d32abcb561a9a21af574584ce8e91b21e46a8cd17ea38c93224fc2a4648bc961334ea8e32e6a685fd672ba2fa68ca695d5e460cd996b585454ccaf12f29227c4fcbf97509f8ad2ac6a8bd11e37aba3245f82f26052f27e5dcb095d17e558bd169156604629792c25745f8bcaae5ad4d29cc7)
(k 7 15 0x4f44496955ca3965074a7e324c731e5bc3c459455baa0473462e4b29791f4d48b31d4668428c314e3041925944a8c319abca9a7c95e35e3a8c9186344af165292639672ba0ea16151c9f949352578833a45f855c2e65845f8c113d4d2bc6c9f233a2ae244b4bd274cde857aba69c28e5dcb099f2baea8b495d59d4d3c5890a29f21ea2f4a698e2fcc504697630c13e648ae8dc8c92ae9990a3a4c71a2334e1)))
(br 151
(k 6 18 0xaf8bf2dc7e81fa6a94230c64a9ec796718e29c0c95ddab30657c57995595691ad11a15e304688cd704192335791a2bbb02a69872c64f4b785e4bf08d18e18c6189f15a3546881424a8d91a2a7b2e2fc2fcfd2dd45)
(k 8 18 0x5e9791725a4708ad1a218c389891e229c4684fc1aa2344a8a55e43f8e1164bf1a225c3125e8cd12e2347c86ccc19423c4bf27d5f0182674f12bc418e929225c2f20a115a53d493a44e8992bc8d57c09931ca11723d45e87f13a3645d9c261853d8d0de05c649610f09422345e4c70fe2349f18225c3442855d4fd4d27a584040ad23e4c8b82508355692e2bc8b288915a639423446088d17aae96153c6caee58c29a5747d2ce2141a559cc11b2c79490d9182a789f04f94931c60992674089534a286054d27a57b5e39610aa498d2ee07f3044f8bd19230d4d63c31e5947c971182a68bd0f28ad21463a92a7942b58bf1611764fcce9670d533a2f43f88d0605af234648a13045f8609692f2384689fa2ed4d1b20d517e25468af212e1aa2ec4b8ad192429425854957cb7)))))))))
(br 120
(br 123
(k 5 11 0x132d793eb599259ca686095e2c4a79be3a4f315651c17a5eca79e65dc6594b3066a8a9)
(br 151
(br 111
(k 6 14 0x539963644084b986584798950a792e5842c4648cb29c9b5eca9822c9b2a65acbe8c30fe14f364b9ab23d4b08578c30fe3d54d57c758bb17e26c7988512ace88d36e30ccf86499b1b667ccb19f3d551)
(br 95
(k 7 16 0x14d294ac8d90460d57911e5a4c385d4ab8d12e29f8eb0f334e284618e311ea6abe5849e94f28e04f8cb37e58cd39a355cdb032cc95e4eb29e38d511790f58ea64cdb1422ae798e301349d12a2946088f15a2f4db14238d5130e1792fe5ccd896336c4589930e14e718eb4c4fd)
(k 8 16 0x15f33672cc99c63ac65834465af230ca78bb25c4fcc89731b26d95b2fa57c658d56542beba8644db1e6a886d8e34fd792d606097a364339c6a7ace179362648544d136cd187327e53c57cbc8972e636cf32d6ab82a23f4379a2564be96959c748a113253c61a8e2be29a545970ee27cb798727a14665c3f8ac86d1a22e46c99d57c2e4c38d93f4bd14d2621465a424c659692355130e6482ae23a625c45a45ccb4af2a694705e47519559c47a9a4c58917d10a2ec66c7f0b396332d69065ad25e4ff9a737e5acd1aaea88719d50f53aa214588bd59c3245598117a1262ac5d8bd644cdaa20ad545313f4db2f626c4f45a4af112a68ab26254c9e9aa624a8832eaf986364a798727a718951520a917a2bcb91623f46c93d30e354db3cca7)))
(k 8 19 0x1921524c4ac9510aba9a4c4fd36c4d84c94d112664ac8db1c625cf30d915b30e648cc9591b2254274df95132a5745688717a30c588952cc5841625b47f30c8f36c6aa8e0d905c9e627c61aa24cd310c913e3043227999d0e627caf31e1fc7aa9a0cb2f626ca89862bc538d51e6364c3a9e4f402f9515b48d36c244c38d93cd3f099b0654d5f27c658d92f65ac538d52da634b08b10fe0b12d6a69332ba61c3898d2620eb2c25acaea9a4fd5136c31a608d91aa2c4f359cdf)))
(br 165
(br 95
(k 7 20 0x30c0265bf5f4c7152ae9b31925bca3aa657c678638cb3450717653ce102e27eaa64c81727eaa616955d4714eae94f012698ae2a996117f022ccd86f24ca698e2ad4717633cb9aba336a79c27b809761d5f4fc4789f18e3dc619c60989c24c8af8c72ca9f82e257c6098d1c6c3a7e5f4678a70e155d5d05e9c233c31c6098f2da354588a90b8969574e12840c71022f4c7ab26a98a57d4f19a30cf3)
(br 100
(k 6 13 0xa991e4c96f27e51caf8e3051caf8cf41c5d93d1c6708d53443dc65c6292e7497718e29cd08a91b23846899ea78c3)
(br 85
(k 7 17 0x5c4b283856557474b2e564be9ed1461f4d796719a3541b235451ab25f4c52a22ca544e39b918a204d08bd1b2584e153c5cd772a65bcaf8cd33a36461861a8e344659c20a151cbb812a2b4b1abab28d928a58425d4953cb99d229ccf0614cf1775cc7a94930eae81695dce1594a29612a252418a748d53cc7aa9e7b85cca388f27e2bcaf94917317333ce91eaae814727ccb19e709a229d07)
(k 8 16 0x5b5712ca2ee594ac8e92e2354a4aba0b2977384b68c51aab485caa23640b6c395738a64d490bbada2f4629af34e2c474ab2a79e61c23a43a5b12ba29cf32ee2a45d8af32232cb29731a9384a38709d29f870863d592fa644ae9513cc4b8b68e135e5dcc78ea89718e5dcd087cada63c70b82718af94918e384c79d2a799e13128a1bca496f28e4c83542a2638cb51d7f14e2ec718af17d1661fc748e111e61cbb80feab98e38c579735fcf319b2a60c73846a8cb5dca38bd29267aba0459aa544af2ca3a47082ba565c11d22a466aca524c71492e2264b68e12a267a9e7b805dabe5cccf3a4a88f5067a8e57ce157507))))
(br 100
(br 175
(br 131
(k 6 13 0xa48be83045da92509d2544a68d10cd1ea5a4b29311b2708cf05449b59413e54c9b524688c31b26f824cb733e61cb7ab62944983d16614d7928e04b926598490be5f4bb89d34413ea685449f524cb8d937ceb)
(k 8 17 0x29c364654468731c2998b92dc68830e50ad259c2d8bf1b23052f10e053936a488528e384438971a209f94e2dd7b10a1bc4c8d12d2718a799f3a4cf0ac82f5951911c263c5494933c4f9671666896530ea38bf15e2a4c489f2f633662c5496e38cb3a9a15ea88d90bf0bf2b26b4d399d53465c2bd5730624cb399d5448b0bf2ae59c55cb3aa25dcd105baca675874bceb1bf33e4ccb38092d392e2ce62cb730e32a53c4c474b2e61c4fad216e33cb38b38bf11ea699914a75aca38e13e19b6742cacb9673accfa5e5cca7aa21b437ea897516533ab497326611663d6919a5cccf9752a2409816b43ac5c8cf33e29cd10daa6865cb74fcaf0c300c122d3f2f21bce4969614b734a30d5919e6c84d87305b8a765cd399f2f61b4690b63044385a46c8cd1d62eccf05a48b12acb9a721c4f8704eb17e29c08126c273646096ece80a7176e79b25b8d12d630d87524df))
(br 185
(k 8 20 0x18337c749891c25bcc7b2e2ca062b066b4c89b314ecb9be344b2a8a3f55136cad802385f12e32c36bf64390a365533121ac5d87111a6247093321c3699f0a773c588d936cbdace5dcab82f2b797733c538384c797e3ac6587e8d52ce3a4628758d519630e262b797ebc93229c16f544e086d366458bb1c26faa616727d6b3dc1fa334c49931425eca896b5e4678df0fd3a40cf54cad9635dc758af2ce63cb5867cc78693f47585597e2bc679a218a5e4b59892ea040ad258d9d59cbd9bea683666fad2384378a90991bea897b06fade654c79872d623474a929885e4ce9fa2ec608d92ae61cc78df4fd07070af214d27a578cf065c62af27c9872d62f424c3d42ee7a98137268cd689d5e54d17a7e94e6d88b029a4d92e32cb399b5ecc188730e54c09710e428cb5346c93f0439671b2a99692d658c2f6c28d15e41b2d3ab2a298a02ed4d65cc393d21ce137d2f)
(br 111
(k 7 17 0xa6af23a465ca797917e31cc3a5e5fc2a69888d41c1ccc511a26c538b73665ad2f1862ce53c4689b16e312c293e3062f258cba98313618f33a978c37054d2046d86d2bc0a72a243aa60a990ecb8e314e978f716727c67810e628e159c18a2c99930a29c4693d41cdb32c5149e98929e2dc1366399e384d908b04a96e5ece08e918aa7860cc796b336b798741d49)
(k 8 18 0xbf30e3f4a496732ec7865c6aa62b78c754c17e84c4198318e59c2dcabb0e758ab4bcb5831ca688717e61cb79c625c5780a2be8b2479fa364708431620e790625c8f15e6392f51c558c397d18e364534a98d928e32c534fd18a708bb15e0a93f45d8c19b22ac27acf98f2fe5bc469471b2314e13d431c7e8e117674a0e618cf0cf96f354a38f5033cbbaf261d2f1ea31c0aa59c4488f51c514a697d4bcfd36c142978bf2de364638cf38ca70535cf2dc5f8254a4a9a5149798706b4e09eaa69c259cc71b206f384528c50af2f62ece91c66782ac8b0b591624cab97714231cb7021d5328ea28b3945534fd0ab84a88d3d4678bf18a5ed4d14270832c5d98a05da8a5dcb590e7e8e13a4196a694938cf753c0bf97e384eb51d33))))
(br 175
(k 8 22 0x11a3346194715a2cd490a10a1334498c78b736431ebc94224c6c8870fe618b70de344cf266574e117625c4e869c372989e93ae7143995d14a274708cd12ec393304f9fa5ba7e1b22ec6194f06e4a74fd8718129e674b29b72dd2f38c5780f65e8851952ba678d905ea66344b315e14957466866a665081ec5b9872b2d38871992a2344679c262a8e0d90d92657917a34457a5e0ca8f6a39492a6284c382a6df9e72b663cac947364b72ba21c588b998f2fa55c3caa397d31aae8d930e344e141ceb007761cab98225c679322bc66a7e29c09d55cc38cd1826a95129e33c708eb12e979e615a2cc4b8a514e1e63849796516e4280f6538c10fe3acb714a1b45986a9e61871662dc53b1a67cb48ee0773cc5b5246882cd0714e27e4cc5689b0ee2cc16929cc50ee2cd4908b2669896e6c80747b2bcdf)
(k 8 19 0x58cb79fa7188f26237c13e1cc999b60579ee4bc5b8c73cc6d9071866f8a131405cc27214579be1e67bada0a11027b96e36c0c3a9e6394e15e6f89f0a129222c5f4df16e33cf73140a1162a798e1e4b78c316601893a619b62e4458e31311832fe2ac8b14e7b9fa6a8568d51be2ac2a5890eb186354718df29e33c55ada3066282a4db14e2acfd3642ae61cb7a8e29a11a254ab91e3542aea69423654f3164c43dc8d63cd192f3ce6446397f30661c302a39cf16e5355d1c62ca55c6c8cb18aa79164f40a6942314eb1b2a3a6609528456cb78db28e53ca91aa19e2a451d3d2b638cc093329e594d930c095215651963dc598d937ce1)))))))))

def case_4_0_2_3_0 : List (Nat × Bool) := [(128, true), (129, true), (130, false), (134, false), (135, true), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (143, false), (148, false), (149, false), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_2_3_0_closed :
    ClosedState 279 (0x198300000000000000000000000000000000, 0x4000000000000000000000000000000070e64400000000000000000000000000000000) :=
(br 182
(br 94
(br 154
(k 7 12 0x384332604e1244678384db2964f42eea58a52c6a597d2ae2e8ab94b29e35d3d29a7d8dd364c88296528a59572ba124dd30a70a7212232d4b2ae53cc9b32574448dd14f2c651cab83759952c250718bf60caf9630cf36cab825c6eb3257455a96f28224c329e23c3744790e63cbc830d993c263cbc8d72045dce1644e5)
(br 146
(k 6 12 0xa98cd15a35cd92be56429a57ccd2a22a2574d73027194f35a65c5d8a51ae56cd90b1aa27195f29eb395b30e58cc98e332e62cb7856cd51c6679caa096b)
(br 147
(k 6 13 0x4e4d528e564998cd38c2acad96b27608b12e60c8f16e32d53082684c197f316504aba761962a6ad9933422a627cc595b2946ea665f84ec910ad8cf51d5d15205f8d7244549473e541334e50a98cf2ae5544b94f2fcfd)
(br 153
(k 7 13 0x2bc5f8d71126a8354334af86695f295850c399aad9a14f4e31ba3840c35a5472d65dcad8dd30652cc89692b65f8a315b3355308f1fa694ad8a5864da52946e95b24451cc599729654c47838c4d14a3164790eb4ab2065b2e59cc314b094dd95b0d72d668cbe95b276d68a9ab2a880a15742a8f66693b17e34a3641d4428418ad1ae38c911b2285b108715b2fc378a16eca5504e5)
(k 8 16 0x3841aa60d4f3162acc29fa4f409b554c291e15b23c6b9aa2ac6156f29e52cc08a91aa9e9550be8d525cc596f141186a68cf3f42c6b795313a163334a595116f2fa54ca88d5504fd17e16f2a6c28c389d15221ca509d2b62b4d54f4d93ec2a29e9553127c8dd1c22f2224ce8c18fd14a29ca584a0a11b65bd4f33a35ca9b5a17e26ca58549572d66c46c4417945a4a597f316d6aaa33429f008cd2c656c64cc397b1aed68668db051a9e27d512c6dd98b14f52d410fd14a28c3d88d2f62b64e9850bf2de558ad98b54d593953b)))))
(br 154
(br 114
(k 7 20 0xa79572fc0549126ba8a3544e94b15a0c58d7514a51be58452d452ae53caa8d7142528d93549995d1b60e2316619572aa284428e30aba8a554a594f14235cd5224bf0da1ec35e57c890a12de15d2ea449ae5e54f0ba8a931a2bda10ad6443b9891223765d45099d0ee554a50d525c6f97952ccb5dc0b0a765697e28cb78cb1c65cc32e658e351c0708ab664ad2ba1e71c46fa8a6587d276a599e17e33c5d4a58a502ba44996a595762cbc98635cdd)
(k 8 18 0xcca96bb96132658ca698653c296618d71ce529b236c46829658ca69571922953b3646182ccc927a738296d685d1b26846999e64409d02e4ae8d6d695e65a9615e364a29b664469aee7095a38c2cc4797f1962fc9d85986d9720bab42a59572cc9d30a4f46488d17529658c5c94a619f638c09f12e658cf1be23c61a96708c89412962ee3083845d6c400cb26529462fc6f94b1830bf1c655daf2825f4cf95f0d09c2a5aee4e98119e0a78b952ccb11e36c294478d316e36c568cf3ec5f8b30baa6662cc89832c651c6d9c63ca8a0e753cb29570a3aaec294b0ab93b28c6c97505c8833846fa96678db0d7028d4b32c6b9c236c53c599ce38d774e4d500c74f4e729661830cb98ad52cab9473849d17e35c0a798635d3d122738ad30651ca593b36471817f2fcc32747398b1ae29418b32c5388f34e33c53cbc98b31d4b1b6708e34e4dd))
(br 146
(br 158
(k 7 14 0x6195b2be5644d98b28a5bc36ab655cac8cf29a668d7068c7919f344aea8a2a633c166c59af10a26d5b29a668d738c56856c614ad8ad93a2e4d519ea295d021cd754c4e95f29e56cd939c19935455981334638d710215b29a669b630c2a6528c993a574548db052b0a1b4ae8cf29a668d7364fb)
(br 162
(k 8 19 0x504cd1aa57c4288d29a1992ea574649633355b12e16626c5f9410da58ca6a965fc678648b756c6999a0b317e669aa35cdf14a0429465d44b8ae95f3164e87d3243062fca31a633e4e9aa36c1921ec5c84f8da0c468aa63325a4c8aba0114c9294b4aa632cae96b19ecf8db334e302945690a519ad1b6057ace2ccad2ea0a5166ba859ace4e95b34414a56d6724e0b32eec18ad96f17234d6718e2b625cdb1e4d5122738186a998f3060db2fc6f89f05f86511aa59272ae54c4d986bb9122dc57c5b8cb0db196c2836d8319931a60d4b5dc970af05792e5f8df18319a5b8a92ba38c17e2a4a115a0861dcb094b2ea58caf2ce03d95e508b7152669b639d5b05f8a73346182ee5add159cad8cb1bea58d706bad662c718cb2fa56d2733ce5)
(k 7 12 0x33c508db18524e35cd38e3634cd0a796352c938e30cd36ed5a966146b9271cec68a506b94f36258ca594a14a37c6799aba9b213a14a2b46d9b204e9020c46d9b26aaa22ce04e9aa6197d2c249c71aee58c334a795156c19629d4b2de35c938e333ce5)))
(br 147
(br 114
(br 102
(k 7 17 0x1222b638d5d51c9d98d15209f2be6bc378d729e529670c593e35c30d4f3e431659c6b89311e5297d06f1ae23ca96442ac1f9b533e30c664348c598335a59ca93e43687191e53cc19a31aa5dc678e332215637bb630c3225f8cb69c1accf8e335ca5685451471592ee62c1e5750e8b1659d532be32ca79ed10e58c7908f245b115213e65cd796729ea294a2ce634bb89b29e14e2bcd73e541)
(k 8 18 0x6194727634c678831422bcbe829cc310656c718b097d10a224ba88d122142aeab23c82b67395e30c9d8ad1c643864ca51362ac5b82ad6715153cc599716e7c97719633c2fe2dc6bb5a5646ea760a169caa96714a3061aad19675dc7c89f156d09932c2448ad8ab2762826a4b08665751067c93afe8cf15731a2acb58ad96b11e57456bb61aa30c891a70be25c719572b659c306dc847b4230c892745ac62c20b060415ac4589b67c7179c1b159d6b13632c9d8578b590e14c6bb5ae8800b90e4e9aa2a450aee29e59c718cb1064b8ab0cb0d620c5589b0d09124e8a98ab326504c19fa2b426c718875dca50ba8a115e23c30c4b9aa20c9d11a7cb76a2855832cb589b156a898b054d7b64ca88b7196a08544ad9120fe59c3548976c6ba8a528dd4ccbf))
(k 8 17 0x4eccf89db4e2bc0bb6eca519226d4f0cf0b314a2d2558cf644659c62b44f8b71860b99c65a53927651c56c1a21912b44b88f2cd5b0b596f65cd728cc597f02e88d2e43344e8b30b393a4b89995367ca3832cc899a22c44897614450b93562fa5a4c19652eecf851a8e1772becf9476146d05299b1562e4bb94632cd138c0c5881116528a167c618af1e4f9514d51b20e71f255ca793a4e4caaea3644689128e0cf24461b0a2b55d2766e85988311e30c6382eaa29492826480972cd5b1aea29732aa504d528cbf8d92b20a56146895d1ce09d3ea335750ad59413abb9472be564b28439675bc5cca7aa6528855246a833c790a79653546797e31d39374fd))
(br 153
(br 114
(br 110
(k 5 8 0x5dc8f54c6b9472ce654c31b6316a58d728e54cb398636d59)
(br 82
(k 8 16 0x6186b9732964ecbf86b8c31b261599354186bb99b2d22dd532b638ca58b711e56cb7b1639cb98d72ce51c6e4b489137aa99511c6ac830c59ca31362dc558478f189115628c7376c354c88a32b626c892fc2fce31c21472bece8a313a6ecc196b32656c5acb495b31e5dc2acb58af30615425942d798b32c30cc88cb089196334c895f2cee88a996b6ecd7514694c88c88d28245ec438cb2be6942ce6a98b2be39d770a356db10d516e59c2b65ec8f1ce19656c369aa38d856ec38cd185f83629c2b2c58d735e28ccb64d41)
(k 7 12 0xd69ef1a2564bc8488a59512b25097965ccb2ce1567182a4d7514568af2966b46b0df62c4d98627c51a8a35c7188313e6a9592fc13ac59511c65bc17f73c6b0a335d4532c26c6a810e63cc315e5684795914637c8d2fc316c78d707094230cdf32d69224062284af13e0479b666936364284c69592f2658e31451c254cc58d927639c6a91231a5a4b09511a239c28a65989122584c58e72bc6f8e31b55b)))
(br 126
(k 8 18 0x56c5598317657cb31222a4568a70a528a619590b31865ec5d851830ac39765c8af11e2a25ac9c9b21662e454cbb354a535c0524aea8a614af1b25bcc91aa2fe59c975dc668d78b393b5146c9791225645146a8a296f1aa3d8b73355b36c0d52fcd7324b78911b639c4f8d92b24ec548136eda8a5ecac93b0ae5cc975dc2146b93b12639c6184f4b91461d45f97519aa2852cc328257c6688927635cd52cc05b8f666cbe97262cae96b514ca83444e8b326c6a88f4ec1e4b79453355b37c30a61cb788113a42830c9d32a20466aea14b2926bcc32765bc66835d4915a56cda835cc34f553294be86882fcb98cb30c35caf8af2b652a7a51c64961354dd)
(k 8 18 0x1ab1e44eb165f4b30af94a59ce31ae30c6d8af0bb9ad15a1ac4889d2ea09f284c68f630ccb2ce0a55d459854caf9ab3025296918b2d61663c89d7846b1751bcc989d1462ccaf8d72959f2ba51cad9c60b58d65085993a644df514c38618a595b0b94ecaf966344418d7151016622aea635853344e89738c544e718513a6b43688333219a274b31a235c2ee1acad89752c03690eba967294619ae334e102b44bab660cb327238415eb38bb316174599ae73819a5988b2e4478d71123c213e32cb499a51c2745c947664450a52b65dc5dc4b9472cc2ce5c8c928e37c1e4cd6146d0b3175086635e105cace10aa9b3e51cd138d453542740e77149d2de204448ea51c9c89132a2b404eaf23aaea114469bd21406530cd92be574568912b24ec668e34f4dd)))
(br 157
(br 114
(k 8 16 0x354a996107848d555452ae2ae2ae65cc3ab22b4a0855c9f16e37c2398f0684b4aee6f8ad2ae448a99572d260da75158b0b08275a15dcb0912d6854c896ed4530e2015dcb4985136295512f655cacafe5f8bf82d2bf95654cb094e2bc01ad4b2bcd51b260cbeaa2564a9814b35a5a48d6d4d52faaa9612fc1ba5f8cd36d4f0db0f92fc508cd01b64495228466a8a3296f1b211237415c2245b8dd36c36b060835bc5797d2c2ac90219a22c6182bb061b4418db354d7)
(k 8 18 0xcf1f219e37c7cade52c1f656c4e8f95bca9a9a3845dccb97f11a604b48bb99133cd38c302eeb498d1eca385694729414e328a50ae30ccf3ece117e0a68a50fda73327c8b315b2925fc11ead97f01f5115d32fd8b28e5fc9d6643686bac6316698cf37d45055cdf29e2bca58fb1b6668468ad97f37c569b20275772d22bcd14e4a98f9554614b93321ec668cf0da186554b31a2384284d737c18b30c9d1721b430cd712e7c8ad0518c312e34c678b929670828d5b36cfb514d5011e668eac28d514a3849c9ba0d72946a8679411063346488f2d214130ca529aa58851a60ab9662b4b794a2146ba7a0c319e56ca510a0b31ae9e9aa6e8a318b2aa1af654a28a12aa3548f047b5e354cc97d1065554f33a08f186a28dd1023446a9ae0c2969102a28da30caa8d50559a235497068a8a554cf3ecdb0334b719223c6783345c882172678284b9354b356c2e4618dd192354d737cfd))
(k 8 16 0xa515ab289d3846b852ce11ae14f2d268aaa64c13a5d46d8dd30c4295f08735c57a7a16b19315a708bf27a528db11227a6f4c895f2eeab9690519c225c638af1be274c7a8e0d79472d2659671f6708df52d4535409d2e4df1b60478d5176c5aca644a69772e65dca48d937c6d96915a294a68639baa581badba9621c5196751cc315e35c35433217b2ce579a21b434889354dd2aa5145146a8bb12231c4494d1b2374db17227a36cb48dd0c995f294bb969354e753cfd)))))))
(br 177
(br 146
(br 125
(k 7 16 0x5999a638970bb99711e535411825a4c327e0d397d29c5496f3065e9351861e4d705c99a3246a8c51b225c34e535453c61ecb593518ea58c10558bd23c6095b1a60af95662cccb2eae99f0d656ccd15a177335452c2578668bd1aa304d712e9f9b6306564564cd29a35c2a2a995b12ea29350534608a535cbd1563246a89d28a1d1644399a72d25eccc9bd2f26695b50ce3)
(br 114
(k 8 24 0x28a60ca997b17a235593065f4c12c2635853369b95d2aa57cab9272864d4a7941296065dbb1a23d8669be64d371c635d770609712be6689529609714253c8d0da224568a199aa28578a71c6153334a786c9ae14e619820bd564b891215e5dc54d7b1161bea58ac97d2ee37c5b9b63da6eb4862837c4797f36c5b99a35416e4796111230423ccb8b74dcc995e50c93ab616b1262f4a99833342bc6281520d46091ea79731412d25c4b9a6e314cd36c1365ac6a99a0c595e6a8a90b7152315451834dcdb35d3f)
(k 8 19 0x306334b932e2c4af9912b25d49394d1ae1ae6344e8b90a88c12f5590afba25a4bd95b332171312b495b62ccd50ca98599712c2634a18b106dab25ecad943059aea36d413342c4a098106dad2504a897a32450ca89592ca529931aa6ba6e1b65d53507316133e664cb9926446d8d52ba0e698b175d32ea1852d2d59973065dcc695d29ac896b1b655cad99aa28564bc9973346181922dc6a84d96a6894d2ba1b65bc8f32eada8a5cc14b5ccb34d46b8609452b22a419730c5caee3049d0618c92f25d5772d25146c460969172588315772ca504c296936d8d12215b166a28d730a5a4ac8c15f4068a96b495b5dc2d259cb895b6542d4b49a71822448d1830b537a0baba8f6eeab20adb1630c559662a43697b2f265d413353737c568af)))
(br 147
(k 7 20 0x2865dc438ad28e18256c71afabd96911656d433c630cab96f29254cb5ab2364c19ba14328e56ca78a09ae39cf92ee2b622cc595f15b51cbe9672b25ac1c23e45899a59cb2838d7b565432a66eaba4ec504ad9692a253c62943292aa8b38892865dcad86380d7524a798e5849b2f64ecbe986354dd0314cdaeaa48ab1620c15654339cfd)
(br 155
(br 126
(k 8 17 0x27613b2dc62c872c2544cd97b0d66b94b12a17531c578b318a0af5d4c6ab2234bc9692fa5946a9ba0b318a614ac9472c4448c90ab0ad969514ac94b26d3b02ad85564a394b002d852ce5f4bb9662ce5f44789b2965655b514b91850c1895614ba9771852c5591923541935d4c4966a085a45b9492ea0fc7b1d51a224c5b99715659a8a6696f33660c2798b116224b72ce5dc6e85d0d6264649ae6f8728c51774fc2b6a09a72c254465ce599f35612656ccf9361ac34c6895b3755913f32e2dc11e59c569b134464ab624d452bcc186e823d596141aa448c55153b0df99d31a65458834da75d55929e1aaa082845699d2b26147b07e026caf6acc18d62b53f514cd08f0a92ca5d46a8b7224b78b795916e60ca7951152684c115928a264ba9831525845b857a829f8a489129e584dd35cdb)
(br 154
(k 8 17 0xdb1a63046b8bd1363740599970f22c59d5dd4b14235c12e2ccba8b1182319811b25d58d5dcd097d326628950c19412cc52c6d9722c46b9aa1490b289d0425981ad731735d4a49651225aa96618c91ae6e9be2b408f52c4a98b18a2ca3067bca49975d4c328635c699ba2b45e8bb93f3266c82ea4e97d1aebb98527ea29c21ba60c0448d6bb8b897904499723c6f9735d45dca3b766e9862ac9f8bd52c718c08c68ad044986a28bd282bb8618d717a66cbb8d318a4ecdd16e3062bc3584316e9f9b661ce5)
(br 94
(k 0 0 0x0)
(br 162
(k 8 18 0x30c6d92e0b7122598478912b63449737c698a51ae4fc7c866d910a728e559691b656c11e3447b147306e698d2fa5d4d107e1ac5b9666f8ad27e2d24fc1ec31ca527ebb8c338437c1f8a70d598331a3149f98b35c6b28e30cf933437c7094b1f24eca396527e17d37c7c8c5112384c586d98b59c9fb0615a2cc718f927e6984b8be866b826f8a533a3e45693f504d50b4b16284a1830d59332544b08a11aa3140875dcbf88f316618c516e4fcad1ae0cc936628a515e16e6b8c185294e1b63d98646b3a0bb9862ac57a9634c6b8578c59ae25c478479862b48713f30a6db1a15b36c5a4bb8bbbb2614ad8f22b65a46a8d723c2764b9ab33662cad8d73457d1c60ad09b296322d58664e16fd693823d826c4798610e7195b294136c58af14e65c629f22b660c16e6db3e2b53f334e5)
(k 6 17 0x3c6a9aea345c130a5246299d2866643041752d44a8915246297b30cdf1aa36c7c8e31b20ce97f6fce098635c4a97d1510bb9bd2de60afa2d4c6861c605532fa614c68db30cdd56412ad3975504e5)))))
(br 154
(k 8 16 0xe31865fc5b8a72d64ec316614d93ec374488a518637c29c4d8b31c65046fa8a4ec2a460b062d47d9623941924d87d97b31660c6f8e52ca6186e9c21ae0a739d4d1c257429c57857b1631c13662ce71aa4a8609626ea9e1ce1ce589831ca28a584874fd7502a4e71ba354514e54fc638578952f22a4a48d52aa2f4c08172478973646297528a9f9f6093182569751aa65c15e9f95d28a30cc99ca055b2e5e8ad29a5d4c18d53ec7081fcaf17a2b406197a304b2afa2b4c196f23ce53754f1c66d81b6374b794523cb5a9e50c14f316574baaca524cd8c32d4c71b66e9c25dca68b30bb9b25145793f29a15e3645494d18a5ac569b67d830d9937d4b)
(k 8 17 0x1ae274ad9530478df36c4e8e12d254ca58b53540cd5fc6355b156554df17a54c36c588bf9432b66447c8d313a54ccd3ed4d011e58ab635cdf32e67c708fb0d736ca594306d8a52b43588d28e7d8c33846b8bf9f22cc26c59821cb11b62fe47b962aca383f33e30cb59be66868cb595533e6f88329636c52c6d8f93ecd50db3363e4528b515e11a21cd197d19a6b99f069afe56cc689550ca59caa2818711e624b11b2354b30514b7887172588c96444c9592aa4d86fcd595e314254728890e6284aa8399910da2254526cc19b6ad86ec20c618dd1825bd9736c6c8df19a0728df16a584c319aac8c91722f46a82de5e9363765085dd453060fc5b9bf2de23ca936d7f35c52c2bc6c83246a8c5514aa8d58be9f8b70aa862174c105d2ee11ea08d5162368365852aa3046a9126d8b53ec3ec4a8b150cfd)))))
(br 187
(br 170
(br 146
(k 7 21 0x2a229e49c7198d19e35cad9ca534ce84e8af2a60469aa26cba95d2c26b9ca3ed3f06a85e97d1b635c5f4d553cb79ca3ec6f8e333e9a833cbe98b37c7396103c9c639c6f88131a2d4d5039c71b621e4ac8611524e8c529e2145a84e8cb29e2d4d691a6895d062b5a1ff5645d35a314738b51aa344a0b1a469612ea684b49f532a6f404497e52c418d11c66a8e7634ba9f52741a272c629a156ccf96b5f42d55d39545)
(br 154
(k 6 13 0x4fc6f9571f638c3949ca9e658b31be55c7d86a86a95d316728fb2fc7187192ac18c5815e729aa2a4d717e3ec5f40912e4bd574a6a9e2c29d9b6062c9d2de5c46d98153cc69ca2e46f82f24e8e52ba658fb3854b)
(k 8 19 0x52c9d1c236c698d714a39ca68bd31453ca997b16617552cdf19617d54ce317a09d10a5fcb38e325c5a93f19e294e135418b1a42a89130270ca58a7a8a6d9530629ae2cce73f4039edd9ca7e98d35c0fd1acd73eca994629a04ea8a314ad9952fa2e4d529a6f8c291aa29c32a6584c59692ae6841866a9532f41615449f9691ae518635452d2654df182d684bb3e7297e051a9e28a6f8cf2d62e4a994d2fc708274579867da960618bf2a427e6b89734a56c6f8bf3154504095215e3946b939112a28c13f4a68bd0c30619ae2fc358972fe7295b1be2e419715ca33ecd536d3b2de056cc5a8a1969c8c138c2cce7354ac81452cd7556cfd16a4ec1a65f82fd6b2b6678e11ce26c6184d8a533e564cb8cb5049d8c139527)))
(br 166
(br 146
(k 6 17 0x2f65ccaca6e56cae96b2be55c4e84ea8a03c99a151314d74dca29be2bc9a93f13f2b6294ac82b66693f36c4e8a518aa29353eca78b38cf94130a5a4c8a8a564e7)
(br 154
(k 5 10 0x17b4dc6389d39c5f99153c71957139514a585f961314a597116655cdf14a2f53b)
(k 8 17 0x18606bb565ed5318e738cf17a36c6f8e315329ea286b85bc9fb7613c32a5f4c29916ecf7a8a1cc9c98736c6985fd612ae27424dbf3ce33cd596f16619a2755b37c1455fc409ae56cb794f15a2f46e9f21bb334c88bd0cd10252cb79b20d92041a6628af1693345fa8a61cdb3ed3b05d4c98ce34c5a4136504adb56364b7aea5299a514276a897505d44e9362fd4510613b544baab66143689f162645456b44d13b17e2ea6b8832e630c630adaea06b96f5d4b12f25cc6c8c31e4cd05d43a99a5644089d12a588bd9392ea619ba6f93f15a145314514bd99a37ca595b13a2b42d256cc299a6e9f21ae2cc5f89d8cd2c4ad85f8d72ce6a43e8cd1a62762a43c98718e56456c1d8c735628c5989b30e669626f8bd0b294b74cac8a1021ca318edd8df30e66ca5ade5e4b98b49592965bcb98a797312e564a28b4a7635b561bb2bc13c6e8ee2f4142315bb2f24d8bf56cdb3f537)))
(br 174
(br 146
(k 6 11 0x614af0ba35c4382e4a999a6c9512c239c1aea989d1ce7286649d10a0ae56c649bb0678db664df04eb327199a17e59c6b86b8df1c66782b6cc969306508419bb2b4db1ce72a8a0508972de728d91ae2e54f1be38d35)
(br 154
(k 7 12 0x17f2f21725e45e89d4fcbe95f05789736cba89993a365992e239462cceaf2a599638c0db1b22c4648b9584c18bd4fcd719916a6ecaf95712a4e4588c199f36a5bcb5862d3f12e38c59a66b094b5142d4739750c36249d36a64c62561302514e51bf0e160c971971972f25846b8b52ea70860c5f9962d45e9ca39d3f032c9d1642de4d8fa17e2c4d73754f)
(k 8 19 0x142659c20f930aad8b373c6b93f0b515e5f4b78e312a2b24e830c668f26f96a5bcbe8e30b6324564be93aba82c5753322fd5305a9be6d42d44a8bd17e5e4c72a6a586b89d1662fd3f3741f25bc9d2a61b62d427432cad2a661a8a38c0a127c7b15330c578db1f2668e70578bd32ca98df1ce2d46196738416a2f4b786918b2d6a991215e6e8579612de7c9ae728618d90b92fc2cc499ae2f4b78374d719a19237c66a8a1451725f85f8bd17230c6e9aef789e2ea5bc728cd05f8cb36c6f8e7514690c31922c46c89713e28c73aa67e839cb917a54c16a5d55337a37c4e8e30c713a60cb38e319670965374a2a7205e97e38c65912334708e71f217e32d410658bf0f655cdd99b0fa59c17e7c82cccd38c73ab6a497b2d60b338c658bf2ce9c9ba17516f524338b330e2bc63939374a08659ca7e80af32ce11ec678bf1663f4de8f916a0f92ae334bf30638ce551527)))
(br 146
(br 114
(k 8 15 0x1610a99aa5d4b09ae0d73544d8cb33453cad86bb1a2842a656ccd2fa30c938d72c225dcd06699e564cb8634cd56c6b8b0a7edea820bf15e668d716f2a235cbd04d9822b426c568d509b1466695e5fc6f8c517e3166b9b6c5941296634669592f217c4b8c10bf0f635c6098b60ccb9869b85f4608d717aa7a6a19613632c972ae68cc999b31633a634b386595a448d705f8d75aca58b594b1c4ad8568cd1ae1f471b1e37ccf137059d8130c9397e057b0a5a4a1316658e30a11025f4619ae6a8564b48831f16348d37a18a67c61afa15e30c628cf2b40659423595e314518c331a2b4cd36c051a9e35cd12bc618cf39d45)
(br 115
(k 6 14 0x9b2f25d4b896113a2ce56c5989b33a35d412b2059b7a5688d30a16656cc1ab638c6d8d733a2345ac6b87f2bc639aa3c8910b3199324618c596716660cad9a23149d5140c15f456a9e63535)
(k 8 19 0x17554cac8c297555ccd18535c33ac297902a6668befbb1665d270675752b2584be87d2742c45998b1ae2e4d512706ed8b2d6da8cb0fd5319e604b489d2b249caf9ab1b632c6b2b666a8a0baaa61b656d59334a897902f57b2fa355532c22ccd709b326a2a6e4d4055d991e4b30ccb0a6555b2b26683242c45a97235419c4e95917e66ab6674c9866826cda99a3399717e6f42a88d13aa5a8a35c054b1a5f4ba98a2d470ccb8b91224ea8a2b25f4629ae1895a45a46d4672de2754530e5c46085a4b115b1466dab266a6e4d4df27e046ace2b419e6497d10225c62ab6a28d71822c2514b9a7e4d419d2ce5ecb782cca532aba99a5454135a5f4b096526a6c82eaa99573346b813aba97d2c2544c912e36c3344e95f3565446b9aaa293538cfb)))
(br 126
(br 147
(k 6 11 0x6a99630cbf136a29412e659c9d8196ba8c32ca0af5846399ea493b04d9862c4b28cf18e57c65a726e8628c15d4b2828cb32b2a296b266ad9392825fce7)
(br 153
(k 8 17 0x1596947386695313a39cc50e72722e44e4a313e2744b99f2a6374d505e8cb34a56ca8ab2504e50a99ba56cb593b10e2545189b9b639c2f632caf9731b239c4396717306b354bf9611866d9aea883745293b2926ba7264454c9f98b34a634a887397231637cdb12625c4f8a53962cda7172584ad9894dd596144dc6a85882c4a9b8a6e8e51b639d593325443361be328785a360c5996b544cc8b58cb0df19a27a921ce59c6da826baea09727626cb115918635c2cc3d99aba8192244ceb5a6843a8d558430cacafa16230cb788713e2257527458414659c9732430cd52b2a88654ba9423445f8c504d8af56caf95933a59c18a4da6e4b8d70a0983324890b09965fc1ae519a72a22846297f4dd3f36c5285f82d65297e658871be1ec2bc1224495b15a5f8c536c619ca2b662c618db39d45)
(br 155
(k 8 20 0xf65ecb795b2d2594589610af2b62cd5927630a284a33165bca59670da34c4987d152a285196735c668dd03d94b0c58bf13a3157526c69a8a05cac25a5454ec0d31acdaa8a6696202b635aeaa299a5949c8d7354df17a0b394a35ca31a60a326cad93b2965e9ca18a1be21d8b18e3b6a58344ac979142324284bc98b26c5e9890d62fd5b2f65785197f0df10e358a8828551614a5844a8a4da76021d8956cb782b55b73ca31a637cb997f0c528a282514238c5344142ad97b2e631463b764d82a49b15a31c28a3d98b0a65ecaf1accd0499bf0e60ad7f09b15e5d4a29830a93125cc399db5fc672de21c5cc4399b2de60c7b0ddb065cca335cdb)
(k 7 16 0x149614b48db2be2f218a65cdd2d2a78b31be59434ad595717252c4e9530b3ad626ce7514282668376a896f3223748134a3549c9b60fb2fe1aa6d89b544a48cd162c28c88629b62941522bc619b637c5c8cd2a66b833d5b18634cb316b0e628cc918625c408571aab094b2d20ad102518cf12e5fd5b3ed454ecac975))))
(br 154
(br 167
(k 7 19 0x1ae5a9835d427c52957296728bd9ce2f45c945060ade25c3959113a51418b65cb79ba25d755f42e63ecb09655f414b30c738db0db4dce52726eb7a0ba9aa2e4c127251430c16f785752fa5e4e11824e40fa26cbcac25bc529ca39cb993a28a5e4b285849d0cb3649c8b5384608a28d939c2fcd5594608e7326724d898913a5849f8c32fa5ec7fc62c62aca284bea8a7295a06b96a708ba8ba93a294a58584c34dce5375ad)
(k 8 18 0x57cb09811b2304718e526e2f4197604394dd5849ba7e13a2946b8e70589ae52d3719613a598d319e5f4b58d737c568fb3147189f96b05a8d32e45789d18655d610e34dca59aa0d72ea62c62cb58d74fcabac252c33a3146f98b52cc1846ac2274be9934dce551413a658e32d627227471a925e4b9862d454dc5e80911b26d95a375614fc17d21c679f62f46eaae1aa2e4a2830c7296f1b2bc97528a13a04198a4e8915154932c9ba96708a481227298133a2d45197e2c4c88089354bf3944dc5898b1664e8fb32236c36c7098308906b2fc4d8814db3edad16656a8a16635c7da925f56131a0a28b92fc5893f14a5c4c0afe5bc5194b55d3b))
(br 94
(k 0 0 0x0)
(br 162
(br 102
(k 8 18 0x2ae28218a3ec59b02166e585f95aad8d72965a42d27d9850d096f2a6d69ae2ccc686f8db56c56a920671362746993b2ccb785293f52ca796f2b236c9fb5a734be98d39452cc19cd14a314c58c5a7e5f4e10ac9be1462ce524df2de31d4b32635ccd93b3e47186f8394db0d686e274df7845286d95a38d5b4dc6580f25d55b32c6197f2ce15e14a6389d13e30d3704d8b333e1fc6b8bf13ad5832cf287e504b4827c9b3165ac658d62fd752b6718ad81a21b966604b583d89b17e2cd5b03dab64eaea6f830d7d31a166ba8cb17f02bdb53364d87909616caf96b1961f9671490e65bcaf95915e59c9b8d66b9f20bf59c6f8db0f638c6586f8c51c62fd5b15b2de2b4b48508e31ae64c6f8bf565373953300ba4eafe56c5697e2b66581ec4687756cb497f384598638bf16633cb395b38d27)
(br 114
(br 147
(k 5 8 0x674c319ebf9672b6274ad1aa5f830cbf2de57c6299615b2fce3)
(br 153
(k 8 17 0x28ccf87d1ce36d612a618b0ee26c418cb584c7859cd797e3444d8cb5a473862c658c558463cc98d668ccb96733ef78284b391256c628f9785751ce38c9d6b4c28688cb18333232cd52fe17f26ed085f96726eb086e5f95645493a35c719850a518b0af1364e883584a997f1a252c30c6885f8c31a25fdad2a6b486b8d11962fcc59835648d674224628ad0f632c7189b27e0d6912b38ad4dcb785d4e11aa21c5487d15a36cb38e71c62fd5b63472cbf8618cb1eccf8ac9f22fd7d)
(k 8 16 0x6b4cb8b097d2aebf99f2a62c204892e628a5142614c0c1a6344d86d8c512e27c528cf7855b2fc0b7ac2ce91a5f4d729606b30c698bf2c2314508b398b1361946996f2b61862fcdb0b3ac20c3316f78c196f1a656de15d49d1c635dad0db15e34c508c18e65bc62817e3153b584a59592747342c2565bb13c35462999274b285f8c520c8d67460c3f98132e6191264ca893b2de56c15a448bf14656c6286d36c9f8a595b15926c6b9f2c681b64b9cb0f638d5b18664c9d99f5f537)))
(k 8 17 0xb9214c58b518635c30c698af4dc7d97f05049c90ac28350fa2d4266689370e11b63e4af09e54cbf8b51bece91a2542bc0e72cc7092a1b65c8bf1863e4698f23257d05a8cb1a6708c7024e51ab6599ce56856867cceb323e437c059b9ae4b424a9511271c2cc8f96b56129615b49cbf93715e3847c9fd04ab823ec52c6596b29e6c49f9c126e4e47db9ad685847b2822d6939371f24fd9d5d40f63ecd184f1a6b38ad93737a19653cb58e7061966f8b9e1c230cc594f26e4e4a8bcaba8f95f49d06189b52cbf97d04e97e16a6455b4ec31ab2b7e35437ea891a5843689d25c27234c418fa2344889d1a259a6e13717e32c4186d13a4b8604588fa2344889d1a259a6635c27e2bc4a95b234528594af1465682eaa593b2b632c970cb2949f93a708355612b4c697d2de56cdb12a2bc5a8b313a52cfb0852fa2fcf9058ad656c5989b12a1669393f39cc5)))
(k 7 18 0x2c259c2b417d30c5fb5a60cd72fe59c1d1304c28d163462cadafa295590d714aa0a6e2ea5a41ae6089130e36cb78136c595b5d469cce8df52cb7ab29b9571b2175384589d32cec599f32e24c7199b4dcc98cb2d655c5e49b97316a59d4b4e4dd)))))))))
(br 192
(br 174
(k 8 17 0x264fd3757519a244ca8b917a2d47182a67c8e33749f9511ce30a374a99faac84a81cc5e8e263cde96a7082fe9f8c59432ce708c716637ccd02e56113636d990ea2244a89919a7e8e35140d92e53f16607d2aa25469829cb90fb14e6fc6192a28c6b99e7096a38c73817ea28d72d45e852cdf9473065a8bd4fc719ca1b650cab8306bea9e50ca58a59c239c8f0a58950a5a9e0796642aa865fc6b96a708d931c6f8e3375350ac8b595f3344489750cad8db0ad99a6f93527e09f96936c618b33344b95b1122d42d660cb38c329cd93eca7819eaca864d4584719ae30c52c3789b0e25acc695b13f2b65a97d514e51ce92838d5b2f62f2ac8872d628c3067e856ccf0bf14e33cc79f2728e35141562f67c8b307199ead96959c5a8952d639c718579ca6e9251725147e969564c5a860a195e54cdd332514a8a665d527)
(br 178
(br 147
(k 7 19 0x179374d58d316638c7088d564152ad8728c51f41f4744c78b33141f20f2378c7254d55f45282c26795b136728c51467ea8a494aa838c7eace494bd9552a237416656d612a63446587131e5a97d2d22ae609ba05a9ca358d71467e925564c599b50c2d6316718d92f6b38bf1ce60c55ca9831461ace2ceba9c251c739ba06148b2fcdd3f539)
(k 8 18 0xbe8fd2962cc5f4c280d16f4e10578c352cf930a5a8db0b097f30cb795b1b638ce537462cc18e516a294316579ba52c6f9faac82ead7b1656cdb2fe364a589f14aa78e31865653d02867eb56814f0ad2634c18584b392e50ca3ab606b99b306d395b2863e8a52fe7ca8a0e72d24dc638fb1c6a98684c98dd1362cc63a7a3145ba8637c6d82a6b598b31a5a97b2fa6344aa86578c559c638bb17926eba86189b96b10e26c478cb31a578664f0a865d4126a1a6e634c752c23cdb374e102559f39630d7d11219e6844698a5fc52814a30c578f26aa7a1a137cb48af14a39c6a9faa2a7202ae72afa294c116a31629c4d94312218b30c6d94b0c34dce53754f19e028d43634cf1362954530a1472966781ad754d29bd2bc53a965d43165ad752ae50c19f12ea194f31c61a965a97d1b66e985385350a196126a554d72be55ca581836bcad9829e8c52865a4a889153d25))
(br 154
(k 8 18 0xa197f2c20c1ac2ce9572965bcbe91a17d2de4dcd68d517e5e4c127e2248f62d079d30b2314bc97330c5e96f374a287288d2de30c6843044d92a15e6d9ba1714fc4a96f0a53045789b1529e9ce27a5f4fb53c35436c6eac24dc585452fa2f4a193d06a9611f69faaa2de5ac52823c6aade7297917e57c1ce9ea7e14e294489611750af36cbd9ca31cdd53cd70abafe514678b326e52c3549b96105848d17a9f9572f65f8b08dd2de30cbd94536c53caa8c32ae37c6799728aa59ca28a31a6c8b312a2945a93d17a5e4fb4ec1722e99110e64c6d9792722aa674449932f4ba9ad1435f45283554f1753062ec6dabe55c30c1ae30cc99a153c9f86792aba853cc727233cb5a965a9ba514e1)
(br 146
(k 8 17 0x62c9f614c99bf1ce3ecad8c715e36c544669570a52fa73a8652c2f22ccb799a3041692dec598329616aad99a5f4df15e1ad156668b494b30ce54dc2449f82d261afa6b46686d0c31aa6d88906595ea193f3954f02446a8b39ce66d6950cba8c688d2c211a5845e9ca26c36c5e8d53ed3f2de37c2b2584e327e364a78db0c12c2544b893f3953735c17a2fa2f4e53125a45aab259d2709f19557c59ca58394d156439cda8af33e18a2cc3554b57d8d2345bcab94b2b60cf2a419e728a51c6d68719aa66d6b03545b8e316637d9f14a1f8df8af13e37c6b57ccd0668e759d3d0c195b2ea6f8d73423ec2545c8d318631cd52d226e53c6acc18c195972d5b0910d51f4ad8df33ce55f545)
(br 126
(br 147
(k 7 13 0x15654c5b88f13632c6bab25d45f82acd198513663c4394a0972fd5b1672b263cad99ea2812a478d55f4638c295330c6392a2fc4394f286ac8c92ea6e8a305f46b8c743a6545298d2aea1ab206389b15e628d5254648b90ad96b664ba8d528c30cb498518eaca8a4e4e7)
(br 157
(k 7 13 0x17d0d74f46996105c98a519665b8a919233c5aab635c4a8b5564648d52f62de5a5452962de9ea6e6f830a61ab252c33ca18b315e9e8c937428a518a531652cbf9432b661430c34c619852ac2a6be98526e56ca28ca1a630c73564e509b88f614aa834569514614a28bb1b2344a78d76b423c7d8d71826185855532a5bc9b93d6244f4b48ab0af1f63346c92a3243446b8dd1b246889354db)
(k 8 17 0x306729ae56c9e8df29663cc4969172334a382cccd98b2de64d7d14a615450d715634c316ad8ab37c56cb48b49850d16b43591a624db1baac854cbe95f2d65e4dd2d25545ac1a2b498536cc98629cea295130e2ce2aaa78b3a6e544c293d0614b489b294e70f614a2d44c97d374a8aa66ba725c45f40b2518d79b62fc6caa237c1ba5bc6097b136a98b331250d3d2c204ab5a6246199336c5286b8db39c047986c595b54cb78db15e4dcb09baac835c66aea2fe60cd7aa251cb582bce395f18aad96f3065acdb14a2b62be5ad611862942ce50ca515f2b2599516e4e751533)))
(br 158
(k 8 17 0x2de0529821e4cd4ccaa814aa997d2aa5e8cf1532e26a9ae55ca38528b91a60794ccac99928e34ccd51406b89b2b660a66ac8c2ab2608d912e56c67a76514ba8a28d713e6243aab25153329655c67830467ab2312ad94b4eccd099ab24ecb896f29656c3a9753741515c40e9b16be9660b3332219723755b4ec9c8d7354df15e53c2b2544ad8b914a608d91530a51722f62e4c69d52a255cd69853046c9aa9c971152738514a506093f53cd91b62b6684c994b19e1b916a634adade64cd94ecfb)
(br 110
(k 0 0 0x0)
(br 162
(br 102
(k 8 15 0x356558db59cb795b046ad264c9f9751b6728af2ce4fcba9931b61f8c68b32fe5d4c330a56c56c6d8ad93f23456c9f18330c0f25f4579ca35c5a9f235ab22ce60cac8b319315ead8b718e5bcd58d3336a38b48b4afe52c6194704d8f218f52ca197f5a4cc97d3269b85d89b16637c33ca18fb1662ec6dbc21be2cd4756d3b16728e57ca195b1b615668c4d83f1b606b5a4e12b63e414a7095b18636caf28ed58df07c97d2b272cadb8a2d672cda8c3296d79835d432cbf8d52a651c5f8db4fd33)
(k 8 19 0xdf5449f8ec9b652ca90da354c52b20d72b236ca5a7657c21c688b718a33d273941be5a9a339e584a32964dc5c85194b1962e4b08f60e4278b09761be5a9aa56454850ca58995645a42a4528e115e2d46a9ae2de2b2b4a6e50d3b0a52b2714c18228873e5273949d9832be19c9f959422368450b2704688f92a22a40db1aa315611a217e2bd6b4ecb38c32be1cb56c314f935e939cac691a244754ba95702c94625c1463e8af2545c8c31f23c8c909519f0d659c7d8c31f25488d2ea2b637c7c8545832ea36c6f8f972c12a679a115236c7cb3e34c6d17e628355cb33e30c4f8bf34e18b3e44b93b32650cada6e0c5152ad830d4f3e5273957d))
(k 6 13 0x6d86b9be0f9234ad8bd2d53b04ed8d2ce5d45a95f2a668985049c6d38cbd4e4a1834ca7ab22fc4a8d129e5f47302dc8d1465f9432ac6b95b060ca335c24e35c8d15e5f9433553b2ce5d4e5)))))))))
(br 167
(br 112
(k 8 16 0xc591e438793426e95b1b22b4628d515b3064fc528a11ae274a3a8a2f41752bc5d8ad17a51c254b5574ca8a518a2d2a2a720658e71aebaa8a05fccd664b3975514aa8bd5a409d515750584c55140422bc51a8a6699660cacab60af1242b6478a71965646b9670bd96713a5799950c5d4b39694e55d375270bd2fa9d8d6835e4089723c6182a9a135c36c1b65782ea2bc8f31c6b96a3162bc6594b275af0c58cb2f6ba8db15e52c183275ad1ce28b96ae852d6b2ae15eae949073ad66843547397d30664d5f5d5393743746a8950dd39c6d8ba94b1b66d4ca9911725145d5612aa575ad4fd35)
(br 115
(br 146
(k 7 17 0x54c4fcbda826945845ed5116114a645456b4ad068a8a3942ea36d451b2ad9351a10d950c5c982be854cb8a7e5a472aba1536ec4e9a32e662ca534aba8af172564a88508608d113e3648f136ad95d0304a55d4b995b136354b88b8a6a9fa7a02c57f684b79ab514b48c10a53654d)
(k 8 17 0xe528a15d5146096236431415e3eafa16f2f2b597b534ae8304b1136294728294619bf3262bc47b1668487375750d78b9326be826cad4fc5cd4d0478c72bc5696f176354dd36c32a5cc5087d13a30cc11722b413f11e5c95a6f4618d706194a29c6b9ba534d91529e836c638a7304a99492f2a68618b936cc189d314b48d127a2d25549f83325d95a5f5350d12e65ec408452be9e9aa5745345c93f3f45d4568751a22ec628478c528620cc70b11754f4b395d54c26a4f4b395e294b49aa6ea7256c2fe182ba9592866446c939374c194115d3941975ed591465acd59930314c5ab6baa9260caa9392827e86b82ecc59aab495d3425f47298317f382394688c50c531623c518e51aa345750d560d5b062aea2c4f951527))
(br 114
(br 109
(k 7 15 0xc52046a8628c597a684beaaa17e2825846eafa314544ad8dd282b28cd03689756cca9830bf4fd454dcae8bc9651265d4ca9933420af15a5acb7983296478b78bd4dcdd28a2826846a8c117ac596b2bcbf8d28d54ecb99831451aa6ba7e9a81692d65e8a128a578cb18a3355b3124d44d4669822ba234a089b2d25d4b99711692ba504cd4fd25)
(br 107
(k 6 11 0x4ec92ab21ba4fc9d8a51594dcbf1960a9ad257525334514449352ba024c9b2fd352d249c9d9ba6184eca517a3344d45e8cd3044d4baa7e6a97d2baa297928218b59466a6e32cbd95527e4ecf9)
(k 8 21 0x5655762c0fe4a94710e28ca592e24c10251492b1667c5597327c60c374aa86b2fe315352d24948f32617f2acb994b15526a54d3b29c28a14cc98cd62c5949aa964ecbd862c8f3261ac4d9c118a92a6e0c3146354bd1a2304be85e82c2bc8a591e314c33745c4ba8c11b25746ea7e9a96719a0ab4fc448c126a0bd2bc449aa30d250a50ab062c9b23c164b09aa7ca8a37460a4e2b64ec056922618a51fc4d9ab62c5385665ca9983276bf8a113b2fe26c668dd02b58b30c6b14222c5315b15654c4593b13630c5294614b3c65fcc185b65c4595b13629654cbf89b2b62b85049a93f62cbd831ab63f8355693064fc668b297b3e46b23d372fc2f46185149d5042825ac5389b2ac6a85b4fc2f26093f09f9756b4be8dd2ba27c5e823c2b8bd00e06cc98a7374c31365f82b4bc956171274dd352354554b595d4fca2a969a82959334256c6e8bd1452b2574cd49ccb)))
(br 124
(k 6 15 0x664bc88516a5f462a6e49ccd2ea06396562c3ea925e4b39435740caaf6a898b4f46554d0be8cd62d4500a5354bdb2a65d514f4a68dd4ecba95d15d01e5991926ac734da96b2946a8c95d4aeb7666a8a5ec5ea4e6b8cb)
(br 125
(k 7 14 0x17e66a9a5445bd3d2c252c16a618b91aa9c9650ba93d534ae94b1ae2e42fe5acb897e4f4ba8a51ae9fa6a1820b4aa25557d3f432ab79612aa3149fa9a2de5c4a69932969e84f4bc88d3545a46293f3f5392ba18a574a28bd1ab5acae98b2e65686c97a5c4ba8d54fcc1a6a594db)
(k 8 18 0x14b30c13a2ba9e859c95332be9862fa6aa72594ba814c6a823d8b29a524a5116334bf08e1f49d8524c91026ba6e13932c2ecbd93930c2fa5754928e648d549c60c639991691ba4f4d528a0c515a364688bd1622bc8127a060b2a3156f3322d25bc468a898a5557d23c30c5a4d71062b63757d19a1822bd3d1626aa765d4b282de47ab65a4a6818a51ade21c4294b0c526c6aa765e43d8b081ac8f62cd18a31c12d20706035d5c75ec2eae79692f6c59a356caf2e65355b2d25ccc197d2f2564638136b798321c579465fcc58c534e2ea5f4bf86e87911a6b4a094d5bc6a9450beb16534bd9af2f2b48514ca8c529a0acbd98327edd8be94529ae78ba94529a60de356c8f334276b79832f654417f305652fa5ec9d87b5a42bcdd28a11a22c9d8c12faa68c59734fcd74dcdb))))))
(br 147
(br 170
(k 7 15 0x9c82ccc58cf1a2ada8a5fca08172679853b65a4a09fa2755900f26bace274659aa574ac9c22f45f80f227454d5b51454caf84e98d3c657c30452b4228cb4ace9c94328e6a8a29511822f433ab4a86929c62d615b14e7e8a531a17e4eb420b719e32ccaab6a8862ce317a68d6733e29c5b99e32d4118216e5ac6099f19e55d3b28651c1827e98d17a2a65f4635452eac28be9532de5d4a385f8cf5155b564e5)
(br 146
(k 8 17 0x658f2accf1ae64c19ab899531e594dd9512fa0b4922304bd13a394c98ae9323355938c3265a55939c0c5992ad8ab2b22cc9d30a5a4678c886586594313a5894a32415f2ed692cc6795b3341691e57d31a654c78c8abe584d500f6659832dc3689313238d5b31e1b92fa27d6b066ad61675ac5b74419a3d8d51c632c61b1e56ccf3942fa176c192a65cb59431ae1aa16623c528cf172c18d16f44fab6584a19462c25ac2a86d2d21e4628912c43455939d450ac8cb17e6797b1572be64c31a335571560ba96f11e61ccd17a364af94a5f55332ec28ab99e718295452a22b4728d739d41)
(br 126
(k 8 19 0x1af50ca385f5432a635c5f96f0c328e694ca96f31a574ba9614cc9dab20afb9e59c55cb3887614a528608312626c2f95d1125fab60595672ba5bcbebce388cb2b250c14e4a8cb63cad99ea287f56705ecc59ae2b44a8ab59ca38a727632c2f6559993161cc6aa8667a821612a65bd4705789939a67a862fe56ca1a765d432cb78d719e31cab816b654b1584ac89911e54c64a86ae8ba95d2665a4ae8a718e51cb2b3664cb0816aacac26593b1766182b259d610ce408c7192334cf5246a813aab9532fc14a6a8c32f6b38294bf0b331a1f4d513a58a726e8136324628cf5d4594bf97d0b360cc918a2c4c1969322584679655d4aca8a5ec5d45f5453125c4b59534cd5b272504514a09490a9ad626ca335c294b28b598735432a5955d28a588e518217332ade95b2d22ae5a56528a5755950ce7)
(br 162
(br 114
(k 8 15 0xbf98b2ca60cb58675676e4d18ad18316734626cb78af81ade159ca38c3334de94ac28b085956b59c658568cd02b466ace50d6b2ba22c658e2e8815ab598b2ba6bd671c632c16755d7d50d8f33c16e30d7f16b28267cac9652ea3464ec4dafe54cbf03588f1aa35cbe8cd5ac314678b511e11e5f956b38628b73462b2be96116a62d433e418d23d993223d84fad657cac947334b28628cb19a62c508d52ba06b23c5b95d1aa7c97e0d15d4e71c633d5b)
(k 8 17 0xfa549750adafa2fa59ccc97515a2b64e9467085f4b088d322ad81ae33c7d6345988d2c4a19ce2fc34ccc83f31a57457ca197d32cad8cf28e3161832b6588cf055ace5bcdd9532b6d59471e4294b49531922546795b5d433cd36441c631c659961343297512a28c5a8b715aad8f615f2ea51c519590c7346d699607913a5d95b19251ce32946185399e70834d7f2861755fccc85757f2d64ed4369c579673e4cd011ead97513a51ccd12e34ccb1673225d4c69ae2fa19c2ce51828c955f4b08b11a63c88528e14a0f62cc5f95728ead93a0ab59cbf819e5f5672fe5a4ab176384658d656ca399a71818338cb3584b498512a5f456831a689461ec4f85d4b490225c568b288516572d832cc10a704589ab1425fc9738d5b0bf8f22154339c14a6348d2fa334618a13e4d5))
(br 81
(k 0 0 0x0)
(br 174
(k 8 17 0x17d50ccb1ce2fd5b0b3b165ecde8cb33651cc6819ade9565854333c0f21ae668992c239d43055cbf5ec3d88b14e54c4d83c8cd50d4101362bc8f334d715656c508b510e39d333e40cb38d792d62cc2ca7199515e54d5b0b2b362be59d8b37e65c274b398b192655752ca6157d56cac9475240795d4b499930abe8850bb14e2fc728b112a479bf33e2fd8b2d608f38c5fab6a998f2be2f25ac61949166a3a660489c6cf8691ce1c62d56718e16a2547189d1ca2c4cd0af1662ecb281acbc95e73c6998e5ac2f6b294754c6f4e5965196394e3565430678bd0614d31d44a885034cb1595d11ce2749138c5a8539430e359c5d8d719670a726e8b9)
(k 7 15 0x1a556431664cc2ace29415ab398d50cafa8251c01799e5a97d18272b4a09539d6950cb79751532c25bcd28328e717e59c638c33042d9d1524c18d90a196205aaa630cbd8d5316b38bb196708bf012ea19472a648982cf98d2be34cb12ae2f665cb9b061165ec52ace0b39735e5535d4e34e4dd)))))))
(br 157
(br 170
(k 8 16 0x618bd18218f5a4b89612fe6a85f4b491ead84e4c526a19715cad86198234cd5062cab6246194528258416e6193f17a56c559aa7e9f60d70bd13a7d94636c33d4b2b27083548d17a5342e53d2b27c84e4a285f5392a25147c8609aabf9692fc5146a93d04698a4f47e8b55fc519ae2ae5a418a3555113a7dca39695155b37c1532f65ad8b2b65f46a94b2ae0a51aabf8af1461aa2955b1864e98a564398bd14a354618be8d51826d9530bd33a5f4c689b0912ae5f4b58d6c58af1af2ae564c18bd17d3125a49114aad91a5f827e5ecb4ac22f4812fa0b495128d832fe15e6d8a53542d6b085a45731a468fd2a65f54535c2fa5a54550ce5)
(br 154
(k 6 13 0x6ca6e62afe6d9f629ccb98b28e50c7094b1aab58e513f2de17e72983162644166c18e52fe3846783ed7f0bf1f636ccf1665696f0bf96b13a6fa9aa2ac22862c4b596f2964f557)
(br 126
(br 114
(k 6 12 0x4dccb9ae5195b352b496133a5ecde95b1ba0a98b2c586b1862ad850ad96e274528c32c2a2ab228a354282548c31aab095b0e62ac1aaa896128251462a6e6d94b)
(br 110
(k 6 13 0xc3149314648d532a15b3345993f05991e14a9b9575649c8d56141b6bf826d6f56ca1812a2ecb105d9626dade29537296a689b15a27c5a8a51aa34c678a715335d6f16652d3d)
(k 8 17 0x14133c2faa699a52c33ca99571a635c42a7a5845bc3148f18617f544d513f29a504cb8cf186a28408c58c92c25f4628a351426c488890e2514654a293f21c39636462ade644b897d5348f56c29a60ca5ac20b11ae5054d5bc9115e63cc689b0d61f4c48a131661c28c5b8d518a031644489850ba1cccc91eb7ab619a304c694d14d28a5898906baa252cb09aab4a6e0955449c9692c22b66a810aa49592a22344a9562d25c4ad96123c544d56140b12546b87518ab78c30911b2b0a9a04d92a3556f4f406b335ad09730c25c9f95b1566a89fa82a29f66d860c4f4ac8b72ae28c5897261cb481e57d28a5c4c499a13a18a274b113222ca88c90d119a6d93628a2e4b789d30e2241725187b3544c8db23d5b061a9a3543d98b1666b8b08314358629a926d6f2b2a68b30b0972011c8f6dd835446689b31262cc38519b70a293a5449b1b2614ccadead8254c39a2354166c294d0b32b6a28d5335694dcdf)))
(br 158
(k 7 16 0x2b60c11a63545497a31a354a299ab7814e6b85599331a2d4cf1b6b79b205ed8b635593463649b8b32966644dd4d3163744e94b1aac695733254467ade5142666c8cd07919928a668dd5f4624c58b70a299a3749b1b21aa1466158914530e664a88db1ac6c91eb7ab66f808523d5128a5c81362cc4e91e5fc318d16344a9453342e2a88cd28a0409aaa898928a31a664cd5bcd715a374f9)
(br 162
(br 114
(k 7 15 0xc19f233cb48b594b2ae5681f2628970b2b097d0a8936585695fc56460c6a8c51865fc5acbf8d52de46969584a99ae1b65845a8af0b096962c508224b48a12b60d07c89f5ac4d8cc98d15e5a561784bf56c314c58f92b6ac8db15a5f462951342b78bf2960c556cbf8bf88d09b17e3149d15e7cac2026d7f2de51cbeb3a4686d07f0d50c5a965fc6d986358d12b456c30d472965fc6b99ab4a6e2c256d43)
(k 8 18 0xbf8c3034c9f8af5a4ac96b31aa49572862d29b81ec4695305228cfb0d627c9b89b17636d5b3840d434ccc8af69ca996f3e456c08f2cc4dad235cc697d16b27467b3255cb781a22845fad25353716635cd337c584ad9bf2d60698dab79474dd4d2965245995731633c17d5bcc198d0a96648b19a5ac4e825dad2d627d5156cdf2a60c88db5f4a9ab62941ad2346799a60d6b29615e4fc5a99d3222744a94b584e10c18a88af1ac2a8815acf931456c3353f2fa25c15b19ec194328c30cbe8ad31a6687da96708669f205a48d2fd7f19a0cd322478b517ead81ae385832deb096919a5f473ca8ab63453737cd5))
(k 7 13 0x9b836437c6db2a50c9514ab484786546d8af23d3713ac69530ab18636c0bf5f4b7afe322ad83049b3a656c6b8d96356f14b0caa8a6e6f8668c13227c98a0b496f1a61e53713a6684e4b4afe56c5bc255694dcdf2a6294dd))))))
(br 162
(br 154
(k 7 15 0x69a7eba851aba52c39cc196f186294518db1762d46999e2fe60d3f384ad1be2ccc2829628cad10a2941f69f93a708b31a619626c9b8d737c17f4fca19ae594b795712a2cce73147180bf33c52aae36c9fafe2cca394b26e0b91e439c5995a27442ac26a89f8e312e065aba9f857446a7e5f96f2bebf93728652ce5)
(br 146
(br 115
(k 6 12 0x17f26c598a505d92e4fc618a52742ea4d8be95a27e4e95b344488c1ace5d5a70ba27cc88851752c46d99931473c2ccb495a15e2e463afa14a2bcad93f1729e856caf274d5019eb596950cad95e30ce5)
(br 113
(k 7 17 0xb12742a4172ad8a5274c9056cabb46584588d70d72c22c4a31a627479354488e5015252962664790621b4a68d31b633c728af85adb330a76d572a63949b8db16b2be60ca69625fcb78310ba3ecb5aa62cc9bb3e1f95b16913a664ad8c91b61a6394cf166ae8a681e4c19d32fe6ac4e94a5355319e32c9b857cb4afe2cd431accd)
(k 8 16 0x166c58db33eb3862cb355c4b8cb29a57c5858357cd697f2de5f4ac95d09d334ba8628db19a57464936ad8534ac98f32e62cb4b7a04e9a24d8d685d19e668c55d42ccadb32a5852cc195d0a115a6846a91233450cc18db1965acb089b94352c7b5a4ab83345f99637c2b43464d92e60cc596e2244c8658c797f3163149b08726e579b6ad8be9833265bcc298b1ae2ce19a6147119635dd12b60830569962545385e334af02fb1665cce8c52aa1f4c31aec78df33c674ba8ab28627cb085fcae99a29ca182bcd51266bad61b93344d86f54c2a6baa829f9ca29a19233462ab60d38d566469ad6534a0a7e7d8a5)))
(br 153
(br 98
(k 6 14 0x52aea36cc697d0e759ca39665d46696f14a54cb58d7614728668bf1493322fd6b2a60cb2749b8b317e57876d7d3165bca9936ad85f8d72be63c2c2708a50d739d6b28e9f8618cd0b12ea334a99ae17d254429ce354f9)
(br 114
(k 8 19 0x1fd6e4c5ace26e2d62c9a35d4658b596f3a7058b734e30cc88cb13e68ccd37a2ce5bc738cb3f58515a50c6146b56b2be54cac8a997e29613650c9b95a1965fcc59533065ac62ca18cb52ccd294be8668cb0cb584688c194352c52ca989f2de4d8f6b498d0e133654c5a8d504e8ad32c718e72941411b6658e72bc5a8da1b629414223dc735e27ccb1c639c3226686d99620c5a8e72bc7b56c056cdf33452a6e4d9672862bc5a8a11ce35415d2046683f3565b8c32ce5acd7052ab231a60d4b2fe5d415ead9590beab2a199a659f20bf956668a104f354c19610b589b56ca09473065fc2b2b597f50ccb1752d660cbf9b60cb16abf9e717f50c9b9ae39d3f)
(br 126
(k 7 13 0x15f2a26eccd89b17552cb32d62de5fc498f196b2b266c26ccdaa25c8cd56c1752fee382fd675f4c296b112e095ead89118635c2b6ba96b2fe9f9b62941ec4b93f2b61432c4618d71972b650ca9946648db056d6727e60cb317650c4fcd7354e7)
(br 106
(k 8 15 0xa897227416656d753346b819d5a54b2ea5f4669962ea5853709f91a6b9c22fa18528caf96b28e429995d4bf9512d65a4be8d72c23840b2be97516726e0e4b7a7a518f206f1122cca52740d713af094a57c3d8afb3e56ca399a7186685cab65fc275372d65d4b7a7a5843687d15e5acb39ad0a9a7a5a4b396b214be8528af2ce669ae7c81665788b59c156584a095e38cb784f15b294c193a2be62cb786147b3065aca0b1a5a48505989d28c7081bc588396642cca18f62b6a095e13a4f45697d2865d8c71e4e7)
(k 7 15 0x57c4dc6597f2862bc50c4dca197f5a4b394a0f609d15ed697532d5b013e29d6b6b4cb3065fca9a7e14a2fe5ac6bbc267cc98f256dab18502194a2cc6159f2821f835c1c479196274a51663595b5d4a39c62fa2ccb58344b30cb84e9a22dc479665fcb796b2b621aea6f859c4f95f5f4c196b01ac8f32cb396b2b634e4eaea19221421c4686accb08e1cc6b1e4ae82ced08d13762ecc5ad657caf16b2a657cc697f18b74cbaa7e6b9f2668e7)))))
(br 155
(k 8 18 0x33583296225591aab499b1225f4a689715e18b3763245193659c0ad73cdd98b5f42ca5f4d119a2fc4a8a15d4449852bd5b0cdb065944996f29a51c314c689d2de24466959062adea68b952c3625c827c6b102c58ba836b1625ca39db26d5b37c2eca58ad1a65d44e95b01364e9bead98a4fcac81b65683f1ec618ad8bf96f29656c2b636c5d8f635b5a30d590a551ccd3840beb9e4e85bcbeb166999a0d362ca59652a256cd50c196922c669590f650cc996735cf917d16560ca38544b928e2747097556c2febe9832ea51ca695b334e30f916927e3144496536c1562945b9e5564ba9851b60a507f2de34cf92ac6dace4fd8b06b9971c6bf98d2c2a18668db8f935a0ad1fa60ca18d162cbaaca59cb79475a54b00a17bcaf1ac5b99a5944b8c52c23063146689b0cd282f09932fca385b8c517e17562cb795912e51ced9366f8e356ce5)
(k 7 14 0x4bb0a2b45f45a99e5d44e9c25341672cd8b2d629aa59471ae6f850c579752c4e7314b48e30bf9c239cad166644a3b5a554c28594a097533c469856345a44e80de678b31c634c4eacea1afa04eb425998505989759c30a3c89d0bb13a345752940792eca51666b9c628622cba9850a554ce71b69e9aa053aaeb399713d18aa1826d57045b06a596b1ae6f8fb18b36cfd)))))
(br 172
(br 146
(k 8 20 0x2a633ca59973344eaea56c1ae654ce97aa886082f26988b5741a55a4bc9570acaf9bd334b295b1720872f44a89d544e316a0af182559531c626cad9510c135c4e9caa19932cca188b2de274af8df39e2bc4495337a25c7385ece7186274b88af1bea88b51a236d3d034e56cb137a2ad753345c8136638a3176304bd13aa88306ad941334be8d717331656ca5ad25445c9be2bc19d5458531652cb78baab60ad94b27ccd2fa156a98af14b30d6939537)
(br 153
(k 8 16 0x14329654c9f8658a11ae032d4330a66922204b9afa0913356f2a67c8a18588c33c22bc791c217d8449f9e116a48b164e814ebaa92b78d28853166d4f08a1985292578a58bf1ae6557531c384589851ca719533745c98e2ac719cb31225cb78b90bd982162ca93f334b889d03d9825a82d49d1f261459caf27e39d5d14a09e38c618af13aa8a7a16733a5c84e97d37a1a2ba983175614a59662ea21c3395113a2655b15b32626c6b96f10a5ccd134e63c4d8ad99a6746b8c497533a63c4da7e9b8c32c26d8a5027e429726b8b11b6738286559961222244c89534e32cb09b639c2f26096717e6195d059d530c32e6609896143988127e584ae9ae72826e585ad2bc1222ecb514a2c230a5d5372bcae96254c214529ce0d7182ba9672ba6145cd7d28e54cc3374fd)
(k 8 17 0x182c595b296176a987b2e66adcb29656ce11b638c7c8a505a4b798256c708fa2fc528b506acc16140a2618c11c22956923436c5a9831be67cd2916344c389131a0ce3443448f1bea58db30cdd3941735d4c68bb0795ccc98c31aeba9a5296634df28630a7c99a5454d1721bd16a2756f0e331a1b44eaa29e830ac58993261acd729656c6ac5594b09516aba98716f2e426cd71ca6f8bb09e9752d4528bb15e6e8b995b058b1247816eb9af252c558c111a2b6c58b133a4d8dd0c59912ce54438274cc891e59def56caf16f0a360c358931762bcd736cfd)))
(k 7 17 0x2ec8f012a9baea59d532ae2bca1bf666c4384b30636c6189b2a618e50d372cea5a72584dd027d7513a2bccd17a60cb397d0e325410eba9671b69c8a193f2de5f4e55744fcbe96714aaa89f8c337e5949b89f9372864a86788b27e66c47831e3188f186b282bcdd1e4a485d2aa57c1ad3f32c15e679f64dd4b0575612729f9492aa2f47299330a33c6193736d35))))))))))

def case_4_0_2_3_1 : List (Nat × Bool) := [(128, true), (129, true), (130, false), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (148, false), (149, false), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_0_2_3_1_closed :
    ClosedState 279 (0x660300000000000000000000000000000000, 0x400000000000000000000000000000007099c400000000000000000000000000000000) :=
(br 151
(br 110
(k 8 19 0x46abec381462d4d497a5f4b988d2d22d26aace5789b2ee02656b2f464aa25b4c7061d5f1dc438af18e18e3345faa267816a4f569192a39312e60a9ae6548b112a6d853cb6889316665613122da644b0a7a3246245a967047ac2284628c90c22d4b2a9eb498e7084b8931925546345aace2a2a38132be8c91b6cb88f2e65540b55e4b098955423caaa7ac386482b96d10a1d43f8d929e378b50a895f1fcc31b6ab97e08f1b26458716662c2a56119254453c3325f4b897953cc489b1862fd51554c73d40a29364bad20c2a8a67cc69311a22c86d13657977169262614a795a31c0c906a1644698b7ac53d5f17d54c6297b0dcde97919260cc492ecb8932aa2c22aa53cbd89718a60c9e96a2b5870b331cc314527a554388b484c879162e19791b25d45d01e96a5f42d88d24ca88af0cb1620b125c658e315acb8931515dcc395518e648b333c18a14f5a55f514c3977354df)
(br 170
(br 113
(k 8 19 0x2c619e2f45396909fabe5b8cd0cd94e2844e9313425f4338771b62dce79fac38c70fe001d5f08f61c50a7e678af13659c18726d894fd772ce5ac989632de53c6789f96313e5a4409fa538c727a5146249e89d9023e44f8c71fa3d44a8c117a05385f326c39675dc5f8da86fb123d4bcabe9f96e5a8b38a7016a5e4b4b4a21c4ed8729cbfb1257ca293631c5dcaf82f46f0be4ed6b10270c4fd8700f6b593f28d7730e5a4468bf28a538b19451365a8274cf8932544d8c71b22d4398af8b5204df2dcc9)
(br 111
(k 7 18 0x1b236d8727a2545394d27679cb893f2d254c57c9d96161c9332618a3644493b1fcd596e31c2de3158728a12a54c06a49abe5849e96906cad20bf24cb3a7e1bd3b2dc5b4bb97d2be56461d732c25bcc493f16e4f4cf2d428ac28c717704088d12a9f94d2c64d9850da5ac63967624a78515851692d658ccf98130ac48b59733065bc5a5776ccc5026cb3a7e53cb530a60416e498cf306a299f57c60cb596f27657c2dc6396b5149f967544c9)
(br 109
(k 8 17 0xbf2c2214528cd15e0d910a628c70ee2dcb09512da14a5f991055aee2fc9d8c730a584a994761ca709d971614a896d0fa5cd6b17116f12617253af22fe5bcc304f4b718a4ecd918e1b2bc8af0b718a5b4a893b5acab05e86d2a2538af12e31cc93d40d5a8e534a89c12f4bc969061d812d6624459b36144b8af046b127aa760cdb0ac389733ca70b598a38e5bca887528a564f69692e62544e8d2314678c70ee7343e89119a5cd870d9192bc94e558ab97116f30c2f9870e62bc608c72fcfd)
(k 7 16 0x66dd861cb6ae61774fcab95328edd94f29cc18c72be2ee53c6394719a2f45b8b333c189132ab9755e45fc7945b8c515718a2dda32be9f95361c638ac96953cbf0549992a66e49f9712f25b82acdc93b31655ca72de5c4c33061560fd2acc193d5d4628b70fa55cc72be2ae14e68cf284fdc13327e98961c9daae4f4bf99335a664a99812de6dcc30c398b4fc9e95732658cb718e1bd1969f8c715f53cf92fcf5))))
(br 100
(br 175
(k 7 21 0x7187a8e35e4d99930c3b2617733d7b53cb586899e5bdb137e354578bb17e38cac8872ce55cb48c30d11360e69265b8a515e1b4df2ae3e47a85f9c6bc8635932e63f437d7b1862fcb199f53d4d27629e5fc598c316e59c3840ba90e4a8c534abc8b3a9e6fad23e47a83d57929e7e95754416e2fce334e5fc4f8af12e0cb89f314c18930d64b8b70b73061817a45a97b5acfb9533b653cb4ace6f8fd18655d45)
(k 8 23 0x5ecab96f0db16e5f9772ce3e47182dcc309b29c5c89b11cbba0d0d6314d29be3f47c8d399719e6d9670df18e2dc708a311671aa22d4c28a6869ca712e59c639f22dc6a8c316a039a4bb4e4d8b719ecc86f2d659c69d8537c65cb598f136614e3514c3af21c64ec628ab29a2a47e82d6378c331c628b5384578d51512f62f63856730e27654470895314df53c06196e708bf15e704678c585e5636b46396737d5116a61c65c678ec87659730a1b4639c259c614b3a760b4288d48e114a2f2a890e6faa6988678c517638c7e82d42b2628e137c5faa6989892c61c22bc6a8e30cf15ec482a45d8af0d587913a538cf07a952689fa6d8e3177385790e353c5ec2d88d1a267cc58d2834a53ad22c45f892628e137d4d0cf042af25ac469b626c11a5e43894e65c678da86fcbcaf64b8bf1812d2cb860c7b59cc537c6a819e539575e45696b3f4438e351573))
(k 8 18 0x17934ac587b3665b9c621c4b89b2d2bc9af142314d38cd1a22bc6a9671c658d4f2ca16137c5d8d105b9952c22e4668bb1a2b38cf38d452ae4ec17314f564f91fa30cbf93b2ca6c8c3853cba9933025bcb6b2e61cc30932c254c71c7f16a4ec5c8d928a5b97337c06aafacb95921c27eac96128a20cb729a718628ad1622946a8a7053af2a28c715e564a89870bc972294569590de61c6c94d3e430e65cb52a2534a782dcf90b73645694e31ce30cb3022346d94f00b2a692ea99850c3abe53cc31b263c534b718e6285b8c730e164b98e39a732e61cc5354df5a4bf))))
(br 152
(br 123
(br 112
(k 8 16 0x508bb54cab827c678df172a9859d5334654471a76b48ab855c4d8e31664caf22ae13d12667aa65a9ba5742de5d4992d20cf5f4ab8ab0548c92a23d95727627cc368cb39770be96a5d4ab87310626c6b88b1c630d871532762744ec6196a5d4558598b934267abaa586e85a53d13656c8f30a32463c1855a58f2ba5c4cfa7660c9f2e61c71572ba56c66b5e35c9f2c6153614a59631692c63299e2766faee2d258cbe8b333cd99cf11ea58c330637c33c3f8ae9692e55333e09f35c4999f16630d5741d41)
(k 8 18 0x155614cb94e0bb98f27d071125a8bf020daf17e4f8af5042feab84f8bf2da3158f0fe0f605f9466494b0de5756f30e06497e5ecc38c155d074ecc30bf1775545d99731e5045b45b42fcc52d4a88124a90a92ee62ad21fd4b2e66785a5e95e56f3122b4bd8931f62bca09772fe062afa24cb506587b126bb87f3eca08c789915118a5ecc91a11bcb895503796a5c41bcc78c93ed6f1262f26a4cb9511920c92b4b99f6bfaa60a9b1e3244987d2a4469552a25053b33cdd1362dc0bd949544c399226cc793d2ce574a0ad2374192bb8b91ba59c5faaa0aa9923741ec6199e628c12ce0b93ec66cbe9972ee15a2e4528c55a4c917e30cb3aa219720c378d889933a304b88ad3ecbe9872ce4f45f96ea99be05049f30665cb786f9492f22655131e2fcc94ec3f89b2c652ce3))
(br 131
(br 113
(k 7 17 0x6488702346989329d8706494e2d458cd09591a6ae95d2d4698c72e261464a82bb99e25c478af27e63cb38b70df19e5acc28b52ce17a1362d96b1be274b489f96716e5acc91b6aa9970e12fa2bc2ee59cb59693f4b686c8cd17a7096a2d664a9663c17233c4e8bb1be36c9f897574384c48d91925a54b5053b)
(br 112
(k 8 19 0x2a655c5a831e5bcc355c6f9630cf18632c3884299d1365e4c29672de30c2e86d1966faa65d569286067aee66caea8669833c558c94ec18e5dcb538a6846497561c19ebb86a4b497533c47afa4fcb89a15741772fe4f8ab1666384332e5bc3ee5d56f34d6b52c0b32d47e99e36c09f13abb8db1be25ca1a765cc6a53f57433cd98c92ea5ccb186797134a58c649975dc9fa963ee50cbc8ce8fd16e6785a9631626f84f4c297333cdf9712ba5ad870674b95a4ae86793d11e50cbc942c78b88b7126614d89a74fd530a130cdf8d70f622cb58a316620d8f1b61861af63ccf94260c4d8b327c6581bf2d56b27c6d8fe25ccb825cdb0ae26c518b51262cd3f55d41)
(k 7 17 0xbf2ee5ad5314e59ccf957554b193f28668cbc8ae9791865acd301bc511861142e8a72fc31e164c199665cb59771b21b2c895d02753f31eb988f3064ec5b96b2ee4497a27d4106caa60c536cb18678cd04d9869d96b2ce4fcb5106aa943162067aeea19492a2554b49b334e5ac619a65046342d26286d10e2fe6044c8c732aa89cb282a98594cf32a544b389f2a6a18a898531e524b398905b27e30c5ecb493f3145ed51326aa9412869d9926f94b)))
(br 159
(br 111
(k 6 20 0xa9834d9731e35cbb89b1b264aca3746295d12259ca8ae65649d8b70bb8b384996e5fc5fa761a64f46299e5a9711b2aa82aa5a8911b2384b885c8b75746eaee1713846e89154d41)
(k 8 20 0x192699ae62cb796730e2bc498a52da2e6504db31e26c2f21d4e09a5564cb9b932a4ecb885a85e9ad14e2e4e098534a5c42e2c99e10ea695412babbaaa36c5f95b2dc16a60829c4f8c92d44c8af32e1fc4b9a628c5746487f1ba6555131e06488a28d552f25b99e16a5046e81520234690bd7313a458b1172a085355ca895d36cc380b293264aa65746d8775ccd38d72861ae68c6495152c574bc9711b6624ba877504cf0d88a31fc5a84ecd71b6ab89319e2f27b46daa6644ad96e7082f469aee1bc4189714262c6c8b92baaa95b2dcbc9732962fc0b53045f8912ba2645e8b9012e5ab0e4985d0de2daaa30e0acaba5a8a55dcd198f17ea59952f2504cf0bc8ad162ae9950ae9530b1156664a99520975dd591a65e8569972ae17921cb98a72fcd9504db0db2f261c698a099e0c592e2d55714624c6795332256cb7384fd))
(k 7 21 0x17a305832fc5fc9d8b530e0bfb1e9e9972a25bcb99ba5dca195d038ab49715bd6b1972ba6153b30e5dcada962dc0cacb89d95b2f69e8bb306c79a327650cbc8db23c6487730a25cb989e84f5af33edf94b13d12ead87730a60c9f504e114e1927d80c56155515a5bcf09792ca38415169d692fa3044c8cb27624caaaa6564c928615e6e97137c558cf))))
(br 157
(br 95
(br 111
(k 8 17 0x2dd5528271c5396f0870d313631453b0e63c47a9e05b58f30e26cc35a4a880b2116628d730cd984b31e15d695bca08b73dc1b6aa9412a216954424c1365b49318a15cc30fe36d551623557f05a58f5b4a893f28261d5341c5bc528e31ee6749f9ef30e3145928a5245989b05e5fc9308b2f241c4b85b18a26c2aa5e4f72fe26c1f9295792aa838d924cc902d5535e4b68b691a26c126cd9912da04ca78672fec387f34e2920b26357919a26c3345c8c9554174574a48f22ba544a28671625bca4902629ee618628b30ae9515e5d32ca1bcd38499c626c26c027524bc9162541c98a38c4984999f32626c26daf554f72dd5f)
(br 123
(k 8 19 0x20e4596e33ca796f2fa6244d8cd84289b55cc882e4852d2ae842a9233c3b97d57c1fcc38b69832a65bc649971cf36a574c096d192126325492faafaf22c82922dd695b44c8c90bcb826d4c899d2f21c45b9411125a8c115eae94509f0c95a46087719e24d4917aaf942192514a78514592923244f8488b719251457cae98729e2ac5ba9245ad22925b4be94529aa58bd31430e088cc311ca311627ca58b11061bd695bca08315792ba2d49e8b11aa5b42dac79411626fc4f9550de52c9e8bd30c5daae6b8f514f18a57c1410a92ecb78951bc49af20a95e46295153cc905a57957c629aa2c4b6835ea89556c41765496a514312b497116228cd09972faa08c50a9264cf3745385755103245bb16674ca94132ea48574a08fe374a886a96e3e57917a16a5055557c5bcc797930e1fca696d0bc95557ca699f2a24999753ce3)
(k 8 17 0x53897284b697f15f08712e69b0e5354f050a9657c2da57ccf65c479550cf1922f46d86714e05e4cf3346f34d8716d2a236cd70891b259420c852aa5043646f1725ba7e1791a2a495706887f126a489b2dc5e94d16236c18a5b4698dd1b62f5870af8b75e4b88d92ba2d557554524126af99731e6349e96e52c0921bc2c94b10aaa99215f2f2186a89262c4cb8618d115c5d9ba534ae814e5499f1b25256913a214bf9e516e27452af23245e8dd20716e6195d554689b6839ea01b487525870b514e554bf9c62c4a695118f192344528772ae18938a6c89912267c3b8e334625c132bc95d30e68d5755451861ccb8c938c4385b5873654b4fcf9)))
(br 111
(br 110
(k 7 17 0x6292660cb78d70ad28263c1e46c8992f22a26292615d0700ba4c96923c4b8932546c8d1122b49431a21e4618d31326a4a895a2da594b1049abe41c698c52864fcb795e2cccf2ce053caf5e49e953286a08b32ce28634cafa8a6a806d57c62b0a50c68857cd9979136c2943514af18254459cc28c32b4c9)
(br 105
(k 7 20 0x1692824fb4e50caa9925385a9a731a5c45ed410bc9553242f2338b92821dcd51c2b4aee30c16229c870b897929c5a4b799230cc788f33d8704aaf209710e6786a9c615d870fe0d51c64f8e116202e45925ce30ce5bcc95dc1dc678571c75e48535e0dc3f9fb3725dcc6965282514a481738cb757cc18d706498f16eaf9832fe59416e1c61c4af94f325553526ccc785dd551a2524a795d504b517f5153f)
(br 100
(br 160
(k 7 15 0x11abd9932f226c6c90729e50c3dd5133e0aaaeebdad6634a281365454f20e355792922dd69026d9d1ac172178f715ee28d10e233cb5a9e136544388d141c27c33cb915e358b706a85c96a334e311630c5789505b9727b88ebc84d816e7b8a56bc9f98720e71aaa50d5f)
(br 170
(k 8 19 0x24c438b384d88716ec38af13e50c472a2312294d98604e3aee5fca7836dbf29e2dd675eca288b1772fe59c2a6bd8c553d6925c0bbb76b49452ce0ee86abb97f20e59d7b75c7bc5dcb3af6604a293f70c312bb8851364694f2f235d7b11621cc0814e2957741cb394f314a1b0e2ce41c619a30c33144387baa250d9b08534626c41c7b93f27c2e4cf2860b514a304890c294e1365c8c1102e08d75ddaf16c16a2bd0716e22c17713a3596a2945b82f26c09b2344e9912f25fcccaf633c08c6c93f1365b9c63784585c8af16a41c6c8b731420e5dcbd8b724c9b0b516e3825150797221c498d90b714a2d46091216a2e46c88728a2dc9b38d5f)
(k 8 15 0x719d32ca2c4dface544c396f29e62453c5b8d916a59c06b3123889925cd120e06b0762bc6292659c5b8c32b424cb793606b08ee388d14a62c5b94f04488e1a4b597912ab39c6a497702b48159c368e113602992ebd9a51c2a785690e62ca690729e654629a55e4eaaa26140b75ecafacea298714f2de1946c99b16e26c8399535e61c628932f225d6720e26c7054f5ec2f2a7aa216e294402bc9362bc588674b38d656831aa7b8a5acd399d1362b4a896f3155f52569)))
(k 8 21 0xb930c678d709515a059af253d5f5ec294a7971634a29a21672ca6fce297d19e2dcd88990e290a1c44fc6a86f264c6861972bc85b8312b696738ac69796bcb59b135ab4aba18b1ea34459967634634448c35ec9f95d2d28398b36e69cb7b8a3dc364c38c52ceb5826c932d659c7b87f06506cace5ac471827196ea497f0f706c8c114a498d72f615f26c628d73dd0729e0378997349b031b560632244685f12626c3e9b27185ecd92ba304629db1792ce6453f3d49e96e27e166839433762dc538b918a4f4a796933d550aaa9e624a195d15d2f2364aaa0e5145b8bba7e0b71af0bd8f3018992d2364e316623c24cb48a52d65544ea0ebc95d15a16e2d6554c59c621c7b88f0a541d4904aaf25554f286afa825a981))))
(br 123
(br 110
(k 8 16 0x28e5ac6a95e5bcd78c789e9452d42a25f420eaf992bc8b11aa2d29ea820c29c2a096d2ca4f412e709922a4afa82694b38c515a594aaad235aa8a9e5d8990b3b125ec2a25ed4f2de6485055f2f66a96d0a796d2ca59cc08b52ec4c9c271854579187068ca95a4aaa7a6445e8992be594a296a32623c3e8d697b5e4628324d0b622f2429b52e25f5550990d88de17b2e22648f25cc9a0336ad79554f54f029aee5c4c385456928a5ed7927a1b113264d7b2fa354cb864825d7b2d2e299357d4f504cf)
(br 113
(k 8 17 0x2e45e95d35427ab595d29262ccb9872aa53c53a965b47c9420af30416e608e10c68b7112ae84f8770e2a49a717a6aabe35c09b24c6b89d2bc5acaa8cd346274c793e29d4b06b9c2264528b7065cb5a926bcc8abe5dca79aaa096a60403894653ad22a22dc4b8625415ecb48a5376674429816bd552965249f30e19f524a28c11791692dc5c8e12d44384f0bd98f1772a21a45098f6bcc39975e42e4c28bb2f261d555055f0378875a411a3846f10e518631692aa33268cca8a1544c688732e52ca753cc9)
(br 112
(k 8 27 0x1912ce624da83789b18a38a6c4618d52d21c45bb1a5f430c3789b16e31667b9e5dd7917a675791325acc19a33367dcee88935260424997322214c59a531259430c5b8cf2ee2ed4d16a61cc930a4f42d25c44eaba694c29d32ca0d53426194f1693122a4a699e5f56d17109b169172264a130c2d4c289d1066ba7a324b3a9607d6bc6798f2d63241691bcc916930c428d51711526796b28416e4d8770c69b913673d5f2e2a794d1ae15f674a68d70cc8f26aad22f618653c9517635cb8aa23d2694be8b72ee3546695304f9ae30c4c8b72e2354354590e65098506b93e284cb94f325575e45a412a3345d8bd7a4ea9c1674cb98507d06aad22a4a11720fab5a9e05ca9e52d6917a2dc30c5594f5ad074f541)
(k 8 19 0x50ad27f4c59972ce264c48b936a2b55d05b89338622c619421264da922f41862d4388bb52418653c4198a17659c5a96e625693246c45a4a48fe65cc48b918a1692924d98b17265c649890c929a6298659d4b1792e227d533de2bcea89d2923f8c930a20c44811d790afad2514bd9772ae6449e8bd2846796e2ec14a618093525695e43597d27a2f43f9572ba2bcb509d15f2dc5187f15e50936a0830c2a4b499e83889054b0a54430d0731233c18516b2ee8393ed78cf30eaa9973241826180e26aad23d88302a56d18a618bd0e223c5798f2ce1ec4196a29a544aa8cf3254b02a49f2f6648d508399912e648bd0a8aee67aaa17a35467a7a52457a826b8f5))))
(br 131
(br 122
(k 6 14 0x13eb49263144484332e60c5b8a39b5332644c59bf32e5a93d157155324c797f364384608872a626c5ec5a49b5545a4648ad28e5ad5137417927c2ee53aaa2144399263c4586196b3746895d13a6d94b)
(br 126
(k 7 20 0x31e57cb5a82544932da594ae85753ccb98b2fe0a95b4a08c92865fccf30a2dcb385b4b895152ca09852fe6b861cbb94e5a4548c1061cb594eaa96727e648d72fe344c783242144b94e6e44aaaa1575dd4331e5a54136c2f43a2af8bd1326ec05b34ae196b2d2c4aaa27419d694389692aa6789d15f19e35cd537660d492d4a294d2a217d2d46c89705a97aaa99d32e0b53546898911a25c6d8cf5254130a604e3)
(br 113
(k 8 19 0x17d32e6783e9c22bc5e86684d96b16e5e9690bd19a16c4e8c116d068b8a624b2af26545e4d698f5a55d28a0cf182694b713a3344f84f8b496e334528cf3554957c38431261d4919e1bc5e9971c2d28518a71aaa48b92ee6ecc897d2d228c708a733c5b0d517a2925a4cf1362925146f1c44ea965a9810a7ad22f27544a8d12964fcb2aa22d4c39850bda9e59c13e21c1a2e996e334528cf5e46088d0b48de53c4993f59c50abe35c5454b52417f5eca79fb16cb58b70b72d65dd791872d629461cbc96a544a7abeaa9921465e4568d52922ec06357cc796e2e4d915e0aa96ebb93f31e53c5e45c94f13e5a45e45ad4928a574d557c2d25ad4f17a574e12d43446d92e0c589f5e4b5abe554a882b4e4abe534a58e12a21492845aa9e62569325411410c497a5dcb48d517665cb695f26c2f65187d132304c38cf32e2bcb696b2346d85fcaf1923046d96b5442825a4b5384dd)
(k 8 20 0x31e49b36c384c9691668445c8931fc53c4c8b52866493d0a7aa22d4cd98d32e61cc598531253401fda35fd692d4c2997132544a9a7aa588f6bc359c12da62ca18932a6604c48cd2a21f4689653741c15a4b89420b51ba545692e2d78704714bb9fb31e2cc38abe544a6ad2bc8b49514f4a195d504312264b2af253c65cc39926149e8ab94f2a6067afa51ca31225ad511aa6e82d657ca8b5e498571693ba73c4e99319257ca89912d650816a368a95a44e8c796b31625cc398332eab9915e40c3ad25096b53c6c89d1ba2d44b831e499870aeb49e7346ab8b732e54d3d2baa09860ae97727e59cb52ca344a88c952cc78bc96b2ca6e867860c3faae534cdaf250caea826b82c4dd0678275571225a57928654a825b4b39652ba364db))))
(br 107
(k 8 21 0x17a04f8cf6155512e63ca19672de2bc9f9971a2504c92da1dc2ba047b1e9e9772d6b49a627a50cb39ba2ba59cc389f30a16963c2def4ad661d3d52c17628c3d9792ca6e94d2ba25c3f89f16d2de5fca13165fc5e9d539674ccb9c12da6dc689874f46496552c30e07f306b4a7a52cc2b1e3254155c16aa586bcc38b70eeaba825fd3f38417917a53aee60cbf8a519e0452f233c64b12524b505295133caea9636cc79950146d29a32f2574c38d91faaaaee63cc694b504e3)
(br 103
(br 159
(k 8 17 0x16a2ba1e931e5a98f192695c557c6d9932a2a096529abc97f151282684a6a9e06496d65cc383cecbaf2324688bd2dc3babe29e14e5b43588f16d61c3fa9263ca6a9618d33a324d298f30ebc8708dd19a29cc38bd1b6b89832baa08c385e8c11b6684b6aee5343044b94d2dcbc8324b50ae2bc4f89728a6987f554e30aa9b62e456826412ec399716ea498f2d45c830e2296e654bf94f31e699c6314599fa0bbada2f456997684a895f0b514e5bc3399263c10e29d492aa5dcd91c11426043b96529a5fcbc9c236cf9)
(br 167
(k 8 19 0x2d252c6d2aa2f4bb8d108f0c39ab3424baaa74c9e8504aa8c95eca582d46096d234438304569922d45e98f34c2aa4c8b92d27eb0e2e25bcb696515e5e4ae98f65c5f4bd95f0c92f665551346169694ca9852fa685412ca192684b89790fe3f4b4aaabbb62028cc917a3357b10e304504ca9d55448d01757d29c438af12e2e45e9b7053af2594d785dd7b16a5a555324d31872a206caa997292344fd7145a46a8cd1fa3046896d2f2a69c6036942569552f22d4579ba1323246296d3424f43742f223ca19b5714b8a82594296ae8c90fd13223cdd9432965c54125c62b0e64ca698f1790559261bd7d3425344f8664c2a82574ddaf21c4cc9a52ca50ca08fd5f4bf94d17b33250c628fd29a594c2992684972e263c5a4bc8b91a534665cc997d544a68bc8d297136a5f46a94238ca1a8233aee063cb92a26eca686b192d786a8b50d31262ac51aba544a10a33156951ce1)
(k 6 11 0x18513e574b787717a539971a20b5574a88688d318a2d46e8d95b40b35b54b0d1952478dd30e618b70e2355691329e9c22d20c28b55258718665ca28d136465c68985384f9)))
(k 7 15 0x16a5d8b328e254b287f52407f57579384a286c9450d9324624b296d59c70d79524bb87d1421dca296a7188b06edc1172bb94736e699ea68c4d85dd79059dc33245d8b39b25a87d1871793162d57734c6d9c622c628cd55429236430e1ddc5426645790364a71a514a2f8db0eeaaaee719532ae06c9c61dc5aabe54cab9c22c541)))))))
(br 159
(br 175
(br 111
(k 8 19 0x1365548b2a26498f11e15c0ee6fcc1aee16d3665a8358e30bc965654d996a50cc928a8393e59c083b962bc5f8cd2ce62c5996a31459cb6989374d51670b638c249b11b22d43389b2ee27c1b25e44b8c531ac194331e66cc59512ce2fd07324931452da17e34c850c917e34d8d2ee1eca08b3524a99b3316594b69b92ee2942daa498f2825dcb52a20a19922ccb3b025c4a08bf16aa288603e8b32aa234e194320d67019b0d4c959c3b9063165f941166f3818a5fb0e6bcb3861de92a67ec649d73666bcdb98f2825aba64985dcc689b13e6cc4b3d61af12cf5aaa72c0b5172644833de3188d17e6cc0d49312ec59c65b80b51249319238c238a525c43816e238f6064af21f45b92e12cc997738ca1b2e2cc15a1a2385c5172564b50aa98d1725b89f12e1bcd3166374770ad0b515a7186723ccf)
(br 103
(k 8 18 0x1426987b21c689792dcc78c92b20c597e60c3f62db2e1bc3d9c734ee989f2ee16a6459711e77cb98d12eec189f34e52db70d316a2bc3f97717e5b40fe11c4988f12c4bb1604cb70a495513e259df0f65645296a34cae9411a2614b6874d8756437b062b27154b38e5cc7738c30662c931926e8b30314f9574192e38b705586f3063254161463c649c60d33861043296d31e344a98a99751c6a096e19b30638ca9a822ccc92cacbaf21c707dc47505972ca314c95cc04b926e387732e63cd150ce1)
(br 95
(k 7 19 0x32e3726342646897926c418d356cb703b92602496a604aa94161c378c39f732a2e58b3265b9c6374588f9957316174ae95918204b34c871365b8b92a6374528bd2d40b55e4a495b2dc3a626c6e4b898b39e54d5b32e5b85b9f26c809624db939e5b9c6374991a22c4f5)
(k 8 17 0xb6af26a8bd2d42f2674b5324a593e0a189916a6496d384524aa94151cac8e334ca982d4a10428b10574a165d870de3b9430950be2a4588b52da50cd1038a3fb361dc4798f5e4c994314156d07384568564aa93232e1c22e55d32a1946888d1fc0b95e45088f2ea61c5e5b92ee4c96d1a27e8a395b2ca0d938663dc132a345792d4f515532a634c09711a62e2a485058d2ea5dcaa8363967acb3977366c38508a098716aaa9776fc016a1a91217c47906318bb11a5547d17205c5096711e1676544a8a1574a29412922b263c6492a345c12aa5a896f182babc972df88f38a698d116a05a91e32587704c7b960991a269893282324aa8b92eed9b160215cb34d793c624ca28699a219f5e459cc998f37269cbcab2344ca859ce5b0e34459cca9c338a62d79524a296a08f6541bf1bce79af36ef19c35e4a2a82ad9c654cb7))))
(br 160
(br 126
(k 8 21 0x6132407d11e3f9965b95d2b635c498192689c51222545aaf262c6b95d33ca38324548af0cac18d132a534534c69872ea3343589f192564e685b90097e344e798f11e83aa61bf100b824589112a294a88d160c6697716e0cb1924b8cb98f14a27c5b97e3355314eab8534b894ee09d51222b4eb88d17e05493e6b91636466b0665c384648648e114e4286f07d1071bc384852eac1977544c7814a5f9eb12abc8ad0be1acd78dc82ac649962fcc7af2838cd54caeae60a75dc23429c6599eb98530b99522bc4895d2b232461cab9b229cbf0851b93ca564c897a11a5c45b8d336507554214dc98d32e2ae62cff99919e5546e4a698d5c4ac9d31bb2e662c668d132e74d7960ca3a926d80915644c96a2b57731e05094d2f4bcaaa65cae96e0af15a688c197e20cdb2b6718b3)
(k 8 20 0x2e670c5c8b571cb8aa6284ae86f12623c19205483a50ae2344c99c5704cb95153c3b947028d7131ea9825ccb55c5a8d32dc5995b05445b9b6ab80ca85ec18b955cc695d36d7329656ca39ae01ad793245baa615234c559710b115312e27d830fa22d5717267ca92ba34c6cae623c5b9b62cca3a0e15934ca8839e215512bab9a8a3640a72d4479752e22b469d451ba69865d451ba34cd394f5445999e26c122aa9512ba65cb70489cf11e19aa88dd16a565793665555337c306a882b21bc25aee514d32e263c6b99714a36c1a72aa4bb060a715a518df1a6bbaa26789b0c28815640f1906c58db36668dc318961c3765e4d929a69897554cb96e56ce3))
(br 165
(k 7 16 0xfe68ace6596f2b670b1215d1a2709ae2bcac8f914e2b21f2374bf13e29d530b69c2bb8e302b2544c89993120c9554b6bc6674631552da1ae1aeaeab263dcb0a116a6246898733a3f464926bb9c60d14f4ae89e95d6246482fe35d772a66489128ea89c25240b51324b8d10cebb85084785089315243b0e51ccb8ad1a26c865ca3aba544e13e4cf)
(br 170
(br 163
(k 5 12 0x16ec290729c2c9b13723240b519e34cd92dcf927a30e574a49512da698db372534b73d46b8dd)
(br 169
(k 6 14 0x20e64af261cfd2865dc538a52da2ee2fcdf861c378bf2e267d4f2e62dccf3e4d8840e7e97e2dc538bbaba6d8dd05bada3246e4ce9ef3baa194d2e2374df)
(k 8 19 0xf92e65347e8b71ae3742cec38579be5741eac38699be5742dc6b9432ce575fb2141735e4a893d14a71c548bd1725394316e35cbfb72374db07e96a16d38c9e8718de2a40d31fa718df23c55b463146eb0e61405c88e1be072fcfd8dd1562bc28a35c4e8c12ae42aba122514df33e6db060dd36c3f4648771362d404d95666c378432e27c43f99634cd93e437c29c5d8a689908e2e466ca7704d31267a8205c312e61c189184b52f4a697102d5cb3661ecbcb461bcc385f14e132c594d1be699c65b829c6596d29e6c8b918a57418a25cb516e6142dcd337c6b8624d89bf2ba538192bc95d29d733f46e816e12c648b534cb934c498b72d4f9142534468df146544668db14a2a2294c92da328dd0b72b2322326244c59e734ac480fe489f233452af25a8dd6d4e333d77)))
(k 8 22 0x678df332644a79710c78c533c10a334a70de3641e4608d93f4c782cabc8c529cc386f31e5f8e10c8965514e39b72ee5343c9be2ca152a681fa6892e21c6f94960c10e5fb1e839b635c29a02d4df1c6698e15e46b8fd59465c6b98b1ae3143089935a194539655dc7c9463f55133c1161beb28d131abc8e33660d729cfd18a0d44690719e37c69b06a48e12ea5dc1451072ce379a26b4bbb0659432e1ac62b066faa20352fc19e7e98d2ce514ab8b3957654a731e38c708b7825d071ae2bca2b0663cbb8cf1038de5dc6996f31ebc8544fd15e29cbb8cf12a67ca29576c4d10628b6594a28e137d4d36cad819e63c6a8df5e5973660df0d13847c98a0db11655ce11362ec7c9eb14e37d7953441c15722c538cf0de214d6af26d89b1be5dcb2aa2a999219214f3249e9871ae678649560558c917a304ea9672ae2b4578bf544a29a235cb298736cdd5cc598b7)))))
(br 163
(br 123
(k 8 18 0x2f4b50438cf2f4669f620cb496d0fb2b65ac418b91ae2d230c7912253c348cf35a1c45b8cb14213e5bc3fa922b4fb5b4d51ea18e35cb78aa97f352678b7936354664c48590c49526788d2d6b69ba30e35ed19bf38258ca9833ac3ac25a41e9675612da6bcc89c105999e30c6aad22f5a32a65a833c61b465084c9690478d7116c38624cf11626c5e8d5142d19532d4a79ba067b126a4d2ad21632542cafa654c88bd0d493219d2a4704951aab49910b22f42a4e087d312bab1e0a95d4beaa62b653cb585995625d85504e1)
(br 125
(k 6 11 0x16a284d35a4449862f4468a90d32f4be96d2d20fe61b1e26c558b4a9e6389304ca861540cb1e1142d98918921c599a6334468a18a130a664c485899a2d25b5a92a4cf)
(br 204
(k 0 0 0x0)
(br 112
(br 160
(k 8 17 0x1a6cf85d4d48b955c5d4d497d312b082e4c29c132e4a99666ca58b138e1fc508dd352548db5a58f2d62d664cb48d78d715330a34ca59692fa47b3e2c216a284be9eb34a6ad6917d0d55a4c89896a4de99509532265cb09955d58f061ca91b2614b49d132265cb59a55d4e6a9e6396304c98635c2d6b495719664cc29b72eacf9631692a61b6ab8386ab96a5d49f33658d8f0c28b9196354b5ad2654c89432c6a7a0e04a95236466aea5f4f49a931261433a5d4a91753824a8d518330e6a46a94f0e2c28a596330e60c3e8a132e705a35a4cf)
(k 8 17 0xad8d12d64c8d9604b79850838b721c478b797d186c389f0d598629a6e4feb2632d4f0b91aac28598618c792a6143791e2dc6a81525a94f23c658d531cb58598b9342614951522e4d099329e36c5996b31e478b58fe2dd0768d69068c67b124c8b094f2c6284346ab9533022aca78a131cc88d730ac385a8d511632ca78a30a9614558b318916a2a44586aa0e585a35a4dd17f2ea27c5d4c78cb29a25c8f15617206f23ccb8dd1462ada32d632d6916b37a5b5612a60ce9e535e644c28d163ca99862c2c386a4c4899584f29c135e1f4508558dd1aa0ea284b55a5a333c3442c2354c497d13a2c42e46a94234cc308f2dec3b1e6b8163322624cf136284b530a22c4fb4635c6595341d4b))
(k 6 12 0xdd30c5b82d65e96968ca494f0ba8a9172584a6ad2554c334c16b5bc8f0fe27cdb32a16b1a253c6d9ba3645d1a22a4408bd29653c02b23c548b730c6db1e2965642a56913ed694934cc7)))))
(br 131
(br 165
(k 6 12 0xb68a75a4b099717134ac38b1a8253418e334549c217a6b4a496a0d32a4ceade322a78a118e65c4f9c214f31cf72aa55ad60dd3dc584a88a31565bc659c255553)
(br 160
(k 8 18 0x33c384cbaa62fc6998930a5c4b595b0b8ad660c5fad20382c79835a4e123c33a65c6f975352709551362fd53332694384b19ad352664c49552b256d431c6c39510e10c38d33765d449993385c128605d46aad2264a1172374499c261830a354718bd1222d46f8d9385af31a58d6b03658f2fa58cd39c2664d49552b256cb5aa6a785e8d518f30a08f1af16c1422abde60d7d1122f4c28a91837544e8dec798636c4b85d4be8d92c65ac6d8cb63d5338557)
(k 8 17 0x7a98633c538df05a97b3644c89b1627098515e61816b382619b2665712b2a799b15636ca18c78c38b9023db163c23d6b384ac8af30c284478478bb15e6796b53c538db336b49a654cb79611ae2fccc8df2e2618cf08b126a799b15650c30a708dc9632846f999302585530254e1136204c29861b30d6b22614c7ad625daf53c16b1658b1c26b4c28af29e7055b336b48142a9932164dc99931236429e4c8698b116ab482f2a637c6c8b4975312584a88d29421571a6c79a335a5ec6fb167a9860b1a866a4991b25a42d2644a1b1ea799e36d7d3741a67a9571be17b3d4dd2c2b599930c719631b650c5b8cf336036d993757b54d55)))
(br 123
(k 8 19 0x346b48995f41a35a44cafab79410bf96a504c382d26aada2f4668c13322645c8bd96d2a4176b88b50a11ba5ccb89971697054129a70a9e2dc27c6787f2fe2fc3f9f635ccd97114261cbf96f28252cd519a3d42d2be94f0fa1ae2cc509852ea6d4c3868c0f60d46f19e3544c8b911ca153ccda82534e11be61b1e0936bc18e244668b33844c96d292a5808d385af55cbf8d50d69fd17a7094952cb50bd3ec1aa5b4a49590ae6fd4f33a554ab1be61c050982a595b2d25046a82ae608d55bcfb35c0d727ca78b36bc5598706b43e8f62e44c96a5c414f1ed69099126055a9284c2a9662ce11be6196306bca15047d96eb58304fb2aa2dc7e4504b733652cc396f2fe6a8a91ea2a25bc5f9550352bd96d53ca92a25fce095533c6a9ba049b52508b51725841b324cb597d16e50a821421443597f2de764dd38553)
(k 8 23 0x63ca362416b30d8f0b49866e8d116e0614bd9976bcc3ad613e31616a235af1bccb9831bd61c2d485cc2ab661cba96b52cc30479526db1e25d413845f949021cfb17e5cc4f95554cb58a705a865d712823e8b16bca6959027d7129a2ea5c4cb85a5ab12a6442c8a970541384ac9421a67d8e397130a55c6f801e509c214b26463cc99422acc8985504519c25b47a95527ca48df0d90e39a711ccb97d0b2364478ab3846f986d7830c5e8a9374fb5ac18661cc786f5ecb69971c252407db1ed7a8669c558c32aa614b58709431f61a93849f29a1bd7b5055331c0d9504b51ba30ea19a72da126708bf04ba86524db96d34e21c638dd3ec1a618cac8ac8d928454b823ecb99532862fa50ca9b2e1e334c2e25a4a11323445c895384a99431be2d2264a18a0b6a6446c9ba17d0de264a99ba7d98ec799ea799b))))))))

theorem close402 {c : ℕ → Bool} (hin : Inward c 2 false) (hc : Central c 4) (he : c 278 = false) (ha : Avoid c) : False := by
  obtain ⟨hl, hr, hn⟩ := hin
  obtain ⟨hs, hcEarlier, hRed, hThree, hFour⟩ := hc
  norm_num at hl hr hs hRed
  have hj0 := hn 0 (by decide)
  norm_num at hj0
  have ej0 := opposite hj0
  have hj1 := hn 1 (by decide)
  norm_num at hj1
  have ej1 := opposite hj1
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
  cases e128 : c 128 with
  | false =>
    cases e129 : c 129 with
    | false =>
      cases e138 : c 138 with
      | false =>
        apply close_prescribed (l := case_4_0_2_0_0) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_4_0_2_0_0, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, er0, er1, er2, er3, e137, e135, e128, e129, e138, Bool.not_true, Bool.not_false, and_self]
        · exact case_4_0_2_0_0_closed
      | true =>
        apply close_prescribed (l := case_4_0_2_0_1) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_4_0_2_0_1, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, er0, er1, er2, er3, e137, e135, e128, e129, e138, Bool.not_true, Bool.not_false, and_self]
        · exact case_4_0_2_0_1_closed
    | true =>
      cases e138 : c 138 with
      | false =>
        apply close_prescribed (l := case_4_0_2_1_0) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_4_0_2_1_0, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, er0, er1, er2, er3, e137, e135, e128, e129, e138, Bool.not_true, Bool.not_false, and_self]
        · exact case_4_0_2_1_0_closed
      | true =>
        apply close_prescribed (l := case_4_0_2_1_1) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_4_0_2_1_1, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, er0, er1, er2, er3, e137, e135, e128, e129, e138, Bool.not_true, Bool.not_false, and_self]
        · exact case_4_0_2_1_1_closed
  | true =>
    cases e129 : c 129 with
    | false =>
      cases e138 : c 138 with
      | false =>
        apply close_prescribed (l := case_4_0_2_2_0) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_4_0_2_2_0, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, er0, er1, er2, er3, e137, e135, e128, e129, e138, Bool.not_true, Bool.not_false, and_self]
        · exact case_4_0_2_2_0_closed
      | true =>
        apply close_prescribed (l := case_4_0_2_2_1) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_4_0_2_2_1, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, er0, er1, er2, er3, e137, e135, e128, e129, e138, Bool.not_true, Bool.not_false, and_self]
        · exact case_4_0_2_2_1_closed
    | true =>
      cases e138 : c 138 with
      | false =>
        apply close_prescribed (l := case_4_0_2_3_0) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_4_0_2_3_0, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, er0, er1, er2, er3, e137, e135, e128, e129, e138, Bool.not_true, Bool.not_false, and_self]
        · exact case_4_0_2_3_0_closed
      | true =>
        apply close_prescribed (l := case_4_0_2_3_1) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_4_0_2_3_1, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, er0, er1, er2, er3, e137, e135, e128, e129, e138, Bool.not_true, Bool.not_false, and_self]
        · exact case_4_0_2_3_1_closed

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro c hIn hCentral he ha
  exact close402 hIn hCentral he ha
