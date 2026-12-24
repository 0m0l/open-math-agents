import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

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

private def cellTable : Nat := 0x10006280030400304fbbec7e1f580057c000da001be7c9f1800631f07bcf9bdc7d1ed8005ec0030cf5bd5000578004c9e879e00172799e53d2f21ec78e00139000653c2f04002c0efbbd000a68003bc003e600024769d98000d9d875e00044759d58001d1d474cedba50004d3a2e81dc73ceeb9d000ae800341cc72e0006b0002c392e4400280e3b8d000cd800221c470ce2b8500053382e01ca6fce6b7c789bd80079400368ddb75000d9372dc40033cdbb6d000d38000d4004220020a6c9b1366d840038cd7b5d0008635ad61b46ae000966a9a936ad44001d2000490002f80007400078d1b4500019342d01a467cd2b3c6999d8006c19c66e001946699934ecc40015600148659958003819464e000b50009d8004099063e000846398d322c619262ccbb15000d68004d98861e001a90007830ac218660e0016d000a1302c01825fe000e5000bf2fabe400178bdaf5000318003f9785de000685d9758004ac00388b9ae45d171800541705bcbcadc5f96d312b61bc5ae000db000268001440041e002230010e2cab216658e001fe589612ceb016857e001ba5795d8001d95c56e001ab000972b2ac15a55cb4aad000c78005e15454caaaa50006c8001cc003ee002170000a29aa6400044a5a94539498001394851e001dc5194529ea240020ca1a8500045282a01504fe001684f93d2a29e4000fa000944e939800359384de0007f0004e26a9a40019c99a644d931800604002b6000e24b92d25e96400106001904a9298002792849c95a4c4c12527692400152001564892180079c003ac8fa3d000f58000640003600007000028008791845c8ca2c469152368a40007089a24471118007e11043c8ea1d0003c8005190c42c86a15000582128412041e0017d0004980015c003b081a05000db202801043fc829fd000c2800658fc3ec7e9f4418f98002b4000420001f00114800880f43cc7a9e43d8f18007f400074779dc3c0ed800720ec3ae00061000231d2740ea39e001a0398e51ee7240010e000f9000f08007d0e037e001ed000e51ba6e0de36c709b4388d98003cc002486b9ac360d51c66a40019a000fb000481a2684002c46799c348cd1a6660f832c919945a8c98005d4002786398d0006318a6240017e00166308c1186604000a6001042f8bd80078c0007c5d9750010d800820b82de002022d8b580000400432000122c8b1166584000185795c2d0ad800128ac2ac5c9542f0a980070c000ca0002d00018800098a428c52944298a114e500a827e000d22789d800554001444d9342709980030c001ea001270004012a4a09624c4b9242609117e484002d60011f000c511a4608e22e001890007b800744000f44390d000de800804003dc41905001138000a0801fe0000a1f87d8000b87c1ee001da1e8791023c0841dc428ec220751123a08a1ce000c900050800230701bc388dd000c98007a4000a8358d5000dc0d23406c19e000ba198658002606418c368c41c86111e304002ca00199000988001b85c16c2e8b4178598003ac003382b8ad0006e80016c003a4298a5000d70a22805413c2a89c1604d8002e4001bc25895000598002d84811c2488c1304580023c002dc218850010a8007c0400fe00213000158000440001e000080e8390761c40002c1b86c0f03507a1a03e0ce000660c831800754003f6000420b82d05e160300ae0005c0a8298005282809c2084d000b88005382408c12845000e0800734003480f83c0801d8005481c06e000a4068198005dc0034600071000ef8007381404e0020d001128008181003e002040380d02206400080058140480902a0401601c0b80c060050420204400c2f80432001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

def case_3_1_0_0_2 : List (Nat × Bool) := [(128, true), (135, false), (136, false), (137, false), (138, true), (139, false), (140, true), (141, true), (142, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_1_0_0_2_closed :
    ClosedState 279 (0x40340100000000000000000000000000000000, 0x40000000000000000000000000000000004b8000000000000000000000000000000000) :=
(br 157
(br 88
(br 109
(br 184
(pk 9 22 0x19159ef247d7c27b1861e6ac5a3623369d5380a8ee5977c3e19146c7c2984bc574d909fba0d387050782ba7ee83dd89d1ed045f359b2ad8467101ebe06e36eb2b3e8607eb7431b0f526b10f655b3a5468d2bb641f9d3dc5a10faefb3ff37910dc76bb9ee1fbceb31ac71422f62d8d3381492fac9e0b9655c2ddd67de348e6dcf5e174ae9f2320a0f3873b7e0ef3dc1ebee1c40b597c07af9ac7c7b1d9867368fd0d1a33e711ffa857f387e9e0f2d7395b310f7f256d7e2ed2d2f93e79136f8fe0c56edf352b74e3667ca44a278f308cb7f08ddefab1c49e56cb41773e6d574f4691aa4d8cfa4ab8d83d0d519946dc675a94f9d040121312e4b938b58acad96b7c34ceab9b7d0a55c6e8d035ba672c83c8ba1867436b2340ba9378c884d60466b80ae5eb052957cfccf856cf9c416e33389e11ab96b9cb305c878f85f84ec8febecf9d1b3bd4891df8ee3fb7caa433ea356e360a475660ee6b928d3bccebee1c8619d0dacda52234849e7dba70e2d0469aead66a360dd51fde46a74b303e20765af8a0c64fd7549de2b1a84c8ab71dd59eade64fa18ba86eaec7657c2f83f562d35988d8f60d70c149ed3f648a2d798d91d5bad)
(br 124
(pk 9 16 0xea7ba83c3bd85d46ae1c0d6e8b4e1cc57e0b5c39d2cca4ca4ed4d695fb7cc2ca04fb22ccbd917228b74dcf187384c741e61ba08dc3a1f21de270fac8bb43d750ee57f3a778d42b1a8e9496634012510ee4830f03c145b5fc6bd44913dca908dc384bc169df720abf9847d746a0fcbe0b33e9f3a3dd50e1d7dd54e8207e3e351ec2f9c39d47b16756e4a75d415f89d84c75a20b3eea598ac6c635798f61025256cff53dc3f0c59f0fd9f92999f6c675ce17d9f4d292cc5f0a414620f67fc40c9c7c39d09bcb9c07d892a0c2af9b21f915765ba91eead781483cdff6ec86a9dac591716a13ac75b8dd4253bdc675cff0045a421cf9f36fa5e1d174e8f68a38709416a45a6d67c3c70e27d3d9d38974e71ede72b45af390e7e1d248f670e8a00c3d9cebf16755c61d5f9ce2379d3f76235d227c05d493ef587ea725571ce5c859dd2288a0f56a4aec5985d49de349ee3522a97516bcdc3c69b)
(br 129
(pk 7 12 0xdaf615fc8ae3736745743af539f548777917f46f9d3c8cae1dd8b3ea7a6b5815a7ab89eca5bbd6862ffd71dcbe3be2a49cb30d9f50c9a1b0d9c6bc153c1615ffe6de54ab82d3a52139298d4fb845759075eb92b9b658d739355b)
(pk 9 18 0xb74f967a74e290f753c6d92ff9568079883f276cf90533dc6c63f0948e36379bac0cba56cc6bd162dc6d3acf5a9c6e166b73ac8f0108f4c1771ab48d799b59f6c813d77fdd8020b53a48314c6baebcd82bdf84f23e7d0c86a4eb2cf4c62ad05bab97d3dd413f3fd2ff5fcb150d48c6bd322bf9f795a4cf918808dbddc56b74a153e8da35d6a717d5e65791b34a34fa36eb1803a4ae45cfd491cad4f85729af3ebc91a6d0c0ffc8cfcc59faf3388fc22bcae2303c9f47650671193eca0d0ce4261c33fba135aafd2368d20dd76c4af5f8d9f55a0691d320b341b3f19d7ead7582cc1f5e63e7062adf58ddef0785f7bcfa4ead1ee368659a906c6733fa72cd3f73544df27d0d833b29d4346d518a132b75a1ec1f2b77e0eeb9058ad5d2307adc3f9993eab6fe8d34d5b0c2b5f862ce89c6b5535e718fc99cb300e88d35ee6748cae6b5ddd1587133937657f1b3d4acd3d541e560ad7765e6bf934ce576b7381d4fd97987d7f434d078f605aeaec6c7ed4f0bab75fbe56a9c1e02af93c7c4f93c75b28dc236e74cd942aecaad0e48e8d5fc67aa9f79ba0f3a9a3674c430f1dd7c6de45f0f716bdf546ce9de0f11b8761))))
(br 124
(br 111
(pk 9 18 0xb156f72bfa5c142318c629101822e04765c459eb538ebcf2e1fdfceb129a9d010f70fd9fe9e3b9f252bc4da78b8d55e6e8f3d5697193ce8b23af3858cd1d8d738a71ed1b72bb14a3b1be769718dd6ef20b9763a2322235a535249e79459147fb901a70e26c6aed27b496603811d27361e4da9dd57ec70572492f594a312bce855e54e7416eb962a468ad6286b2946251350e37ce18fcb9e881fe28633598f6f38fd0459bc88d01a198c410fbac6a9d0efe1fd50b34519657444d85d03d76350efed23754e90e8853bd6a5e9daf354ca4f809a47eef354b217b9ad0d26bab5d80d9f976810eb63d91023a2987bead531bb2a19577f67e33bdddadea811abad771e77399f12f3ab7a233e2cc111d1ac0ae11b35de7fa42b5d67deb0e84e223af3a7994d9f9aab571775983b599ac69baf)
(pk 8 16 0xbb2eea7784359bce1f88c1b5632e79c89b08822b755808630a0eadc6322d5988e9c451a76b48acda23f2058cbb4f8a4a1958ea2eae1352e59916e9d40d14f74b3435b5964601aca4f6386c9dd4a71bdadc3f2530579655684e77aea1b2d791248e89c4f06eb7223a27361d0fc2b3627a1d674478a7a95e3d9474be1379d59f778fba860f2edd50d94aebdce2be087e57538f14f2bb9cef14e455e0e5de06b28ca6b275abc153eea199414ef752b1ec050782ea5e3bd0c0cab650ef0f37d72e28db09b81b599703c5b056101f0d7405c3c14e6bd8b4bbd96b57c430fea38c18e0258d3adc1756bc8288b4a645c38747f174e83a3745e5cee60ad85e414be4f0dd9))
(br 129
(pk 9 17 0x1e6b93cb1d5e8b00df5acb30daf2f1ef12b17f08d1631215c823e2a8b211ba9d1aff1b06d1df74c1d9f5459c6bd95acf7a9de45d8d5fde6bcfacaa48897792704f0e15ed7c59f891510ea5f4d27dca8d38b25b93da6af4592e4f40bc7e7c25e292397ac5aff3a1b20d5431b7b56efa0162df5f929de71d5c9768d360d9d80adc5df9da662dc53697de447368baf1eb5c91c0e4dff77fa654e77de45ac097b82deff4ce2f274d589cff36e7ef35ea73e83ea2dac35772eaf324e8b9369715e6cab4ba7939663ce0bbcdc8459ee3ad238b5f9f3f0539b970fd0c156ef782e077f02a6def2add743af4f22a4cf8a35e5f8923cd165e705bc836f22f22af86e6abc166b71be745b9166ebc069e6986ebd0122d62ac38d119ff156eaaca33637bae5e4f27d9702e05d9f5f9b68bfcaf3cf2e9e4b827d4da63b5ffed39f9b52e757)
(br 169
(pk 8 15 0xf212f7684c39de56121106cd953dfed4d69dd0ca374f829d923d83c197ce66ea4b642f83c89ccba3dc5eff3698de2997bd7247cd24ac0cf24adb25736c364603e3b44fa8d7be1afe0137bbbc75ffb2bf81f1da241afef7ab42af9b40f9f57f7fae8e99c0fba7e74536a9c3a7dde46cd1b455c6c4614444ad72677fb2a1a340ddeb971b42d17999f30ef31c45fe6707a5c18e7787cdd0abc68bde221b18de149f33286264fb748a3ce319b3ebc91114aaf0f94334d8ad111aba3b87)
(pk 8 18 0xb9e4599f65c05de23927dd51524ab0f785facfaaf28b4c46da1ce8bde7d20c22f15035e179bdea3e408b6bc47be02bb78906976bf5845f5fe0fb1d3f79f48b516911abab4516d7f99dc382ba20c79a5b359de18773afdc51fcefdf0585cabce6738ef45a685a72ec91c0ba02164d9f54e80bdeab3ce595882e80a1ad8a03372e1ece61ce6d4ed30e71dfc574ef2b437650c1fddcf5ef3aad2eb918f7e1568154bb3f090d6de757d663acb91ce372578d43e6dac53b9a1abf5cecd126c4e6acc232dc7bd14dba622a4836ab6daf1ff5e1766d6e1191667e55d791437ce5f8f79561f51bf13da87a6164da1bfc8b51f39531e26dab69aad0ebd490a9645aa7490f7af53dd95ebf1139b299efa6ebb2755d3d23)))))
(br 112
(br 166
(br 179
(br 71
(pk 8 17 0x1ce0ff648b825b26b21cf84a19160a20b59efeb1ad65a61faeadc6b5d7ac2fdd8b345bde1ad642d821c9b0fd3f4f0b3387049ac5b3873dd16f7f51751ada45cc21ec89f68692a8c18b7db44e823fb9ca8cd2ff1fa1b8703ffddd091749e62df092cce62201b58470b87ee1d16566387201411666b5bd1118924567dfe9e0e6a32a3ba86db34baeba92cfbcb2a182302d7477495f0ffb2f792fda9)
(br 214
(pk 7 13 0xfc27fc234f79238bbba8601a35aad76b3434f0bd9bff358950eb345cff3fe4a18493cd9ee0ad94327fb522580509ff4f67de4757951094f6be2090e1dd5327fdb3e6d49f6755db3e128b5111b9c920726d3c61220f8be817909926b523d8495f1b296fc09ac3f1887fa95ec62ca66b1164979813587e23fb07b3bb1a471f89c3ef4929629da865591e046351b87)
(pk 9 15 0x1d2f1560b7d5e108c0c3f39a7b033dc3f5d2d4f419b18521faea7bcd6305bb176d1661185518ab4353542c9c46b6b621f83d96eb3a7e9e3fc853c8b91363edb2e767c8e2cc7388db7f625dd1122e7bdb6d628fd95654cf70fd3c8751a9145fe6bfb3aa8a3925746c4416a370e5b175158d1623821ceffe59369e23d479460045b9088684868a230ac62dd8bfe62d751c4a3ec47fd0c8eeb848b7fcb743694ff090d1a452791dad989751a2c27ec9adb609f9dd3d76a9361483f4f23dd148c5d6491714bab6dac4bf78528a4721148068ad93596286434223017d4775d2f888fb11cfc8e87e1096d9358d704031ed3c52ba3147688bb65157912ea3458d23b956a4848e7f908961fa0956d93fdd7495d69529e6c5247750502cc21ecba22ed6926d3c4bf783b42c8234718acf6c48b10c9eda7401459021090ec01b5dda66d3c1dc4f690b4582acf51801577)))
(pk 8 19 0x9e12599ccfb18b589601427f6be6b035d141cf8ace2614f6fb6d0c5dbca064b7735a91ec7d74d92acf7431a6e1c9ec214afb7c6a14ddb7c7b047f17acda1ba87de51751818bff2adacb516528b9106c06a8d1670e7130803a8c8e616993e18869a1053cd9c5e5171af7cb3fb271acab1fd0c431b3bb18355584c0d05c14072ab1ec87360a85558c846286acfd7fdc23a20b764da4d27828ee0b9b4e3750cd6566db0d65622c2d37a8f3f571238ea53eb46964dd1fb1254a9b9f1589ff62ad0c139295bcec8ba0b93cab36f22ad0e8a9a8c6fb88be52dff204a2c4f7f97ca7ecda2ee7))
(br 184
(br 163
(pk 9 15 0x22c7f2cd464f93df74e0465f36902a523a8c9ec7ba31cf129cd46fec520b14a1d46e1dde018d8d431d3c8efb1aa2c5b88b9cc06357d93e05b627b1cc4638d5f5ac5da51242d3de44bd6686f127dd15c978705d4600b59a57d4d211f41718a789555e5ac49cf9b4a4b76fa1924ea623fb7ce24f159b2f3e065a176acd294321db126f28e42d3292c9bfb14af19a6d17f35e4da249f81c989f4b7090b7318b6693dac360a4f7da1afde54a2ee725c4f1b49ec068047213d2e7781796da9188acd7ef11c93d5309028250b91d329f33e520b9b447f619f7b9c50cda2d0e446db70f7434d3c65bdd6c4b70911b6fec40c905afcaccb734bd2ef0eea4bdb6412480d3f1fcfb11baf8a97386cc27d6462d3b91c208ca409edc42c2716354f6d7525c9e12f28bf89d66449ba2516cda0193ed34709fcf8dfd8c5ba8e45afb45c97b59d)
(br 165
(pk 8 15 0xe654645d8e7d39cba5463b8ac966b1ac168b86b15b9d0d398973604b90fc3a03166e604e62ac0b6e509eb1d97d8a40a9176b3bd750d621cc7b1d0eb9c6b5d3be1b01055ba78639f76d4e11ce86b0baadccbad7738e45c293cf13e8638ef8f5dc3c6a7b645c9e18470f519ce4f22e22ed7e32eb1070e74851c869e45e0200fdc3dd15d472e45c2add7c7885bc92d62dce2027105cb29ae70498656e59739597c9645d23434e1c0656462df64f70139ce24bb291d3da9c2e178a80c900a02e73870fcc738f9c22b6d378e474f67131c9ed3c7b08a2be3a69c5f645eab5f5)
(pk 8 17 0x7b4c8116db1ef7b429a1cb813eb4f92c232eb8708b7885a089b15b8d915e23da680b7896a6a180d85c8725304376e2d64ea9c7b258ab0fd0c0f674e7698acd885a65582adf653c0ea7c569331c237525ec657e9a048ac4d35ce093bd748a4749a693c2125e453ad7c707426dd6395a1a5d1593dcfb208b2b2d3bd344211dd228ea432e15a793e3d92c1fcbf74ef0b756643748b1588dd5c3d46e602b13778bf0be63bb3654fdd3a228ba743e9e10d523b2d96e9d4ffda6a463d85e6d0c5525a677661a45c924554618f743e1789905c14e87d7e5cca0b08e8d132c82df6ef1b3f6a8c157e745f1d18a17c911b8761)))
(br 178
(pk 9 18 0x1ed02f7bd6bf13a1b2e3885983111b69cc5b75c4bbaea498f6d62e91605d57e271108105cb339afee91446e1cba03625abb2e2e9dc75ecc46e2b874d0e85cafb29b4e89e5c409d1888d3648ad8402892d1def0a68f6ba07b31c442e063d4b3f7aab58746c7f050f6a78e0ac469aea1024e0397458491acb9092ce1cc41fdc72e1e49ce259d290acd96631d0a102769d263525d4d508f67d4a65aa892e1d143a73d942521fddcf2444c7551fc29811c38e57e313b2e23bb518f78492e3af3bde5a5f6b054d1584b1d0e75f408e8e391c2e45acc47f2945c93bacfa0cd159c45b5f9c387c74358f63a1d73f50ba74d62b546e71183a7788c253584a49aea35b7b6f9163597549173a3d7d45f67cd6eb34740aa5ce33f169def76f86d40dd00bbdf3ea98eedf33e92811deeb9cef35a383a6b6de7dbe8446598096054e9652390816f3f2390848a6491627ed674c2a8c469927fb)
(br 158
(pk 8 16 0x5e391730a4cb22c832272381821fee3844bdb1526255b84235b054f0d6f8e23a716435ac50148c2c576b72203df0b7222c4844a809668b9b0d2d6bbc74ca15239843e091ac3de915b6c1484a47338845d768537db6f0050a9c495c593a70a7ec4d2fbaa3b490a2e5d5d948ef1c24daf8e559cee66ea874e1d05343ad92937c778e38731d478c61d0ef1c8bf55b83a9dae386345c9dadf71e02b7364463e70eb7c75aa6fa7a0875349f1dea8c6ba18e949e42d7c77322e16ed62b10265b5a0a39d0502785e42b15b9b1af2f8e057e735a6adc439168b910b5b51f3e353a5231502778ace1d2308e426c1028f2575275504efd9745614a190d46eec74498e01bbdaccb551b53c70d80c44529b119a8b9667d9f67146311b8761d3)
(br 156
(pk 8 14 0x3b029a1f8e3dd0e93a5cab0f6a5d43ed641a223f7e391cc61253da93a364e1d04eb09de259ac416b3870569e25469482f308adb3c7ba157be611d1ec8f9cfb22e2e526ea2d1b3a6b0427526d8d0f8e3f6b594a2e59d3822e2c9d537e816f8fe2d0c73688d845f0c223f3a9c4f8645c13e082dad479848e70e74885d53c722e00dac815f929a6b7c6ab927fb1b4250cff430e1c4653544a747c093dc749917404a4da12d686478274b3d3)
(br 182
(pk 9 17 0x35789c7b2d34bf3872975659864adc221473112e4c44671cbb1a94beea32786ae2a4db180f63fd4702fb22e71c6c61dce6b140506a335b6f9d52e361847b35a7d0acae41139b7d7e4a313093c7fb6e157212f6fa3b4140015f9847b33f22e30a7973c755bd60aea70f51ff71c2852668027d917b92ea4ba94a4f8e156eb9167ca486a32580861fb0c5f68b8313092949ce4c22611a9cd26df054f0b304a52f6f692565351ac56e187ec14c3251ff8e0c4599665c85f65235528fe2fd088a947f70f5188cc6044e8fefb03ad7047f51e59984148b1054796622730d65aba869eb15b8741d82a3d3470875172e85e82529076df8e599856409793cc3727463084b3fb22c47a61d47b3871dfb0beeae1d06a30e849811d16eeba82064cb92d765606b765dd5c3d466b732922e1750a1dc9ac1888d35d4d7260fda17ba210509293a936c687c70c75db5948ead6539fa2e7306ce6ef149d00cdcaefc52439c0bed7e7129659a80a2d813b76a32cc01014373f61374e98e9f0f8ad234d1ec921782df61f3bdc3b0d5)
(pk 9 19 0x70f8b27df67371cba2d0f80c4edfa8d16e39172519840fa97fd98c7fcd13cbe7127d74e9fff7a67d84cdd093a7785e4349d0587ce16bed264f81fd0261a52aea322ee393df6631d02d45a94ab5c87b4ed39ed2a371d3b4634cff72205a83990fa4d87ce39c933a09668ebce8dba166611afde981ca469f975cc56039c4edf97a8c8b90e8b30bedc731835a793eba7443f7a67d924811384a7a693ec3e7595884725044944efbfee186e8c23dbed6227c83f6bba6b85260e89c0f6743e9e4fb09ce639fdc05f743fc737b22ed64c972a3d7670ffdda6744e47ce0f6df105acda4f835a183f6bba613d9d5270e07b3a272eb8761f3acc043bcb467f493fec0979f4f7307b2207bb97d82d22cb345d757e2e96635ae91df3980f777c71689d7e45df63f016687edc75dc0b7d74c21ed64c64a61719fa8c610e89256d3519ac8bcbc0b8e03e03458d6a371fa93e06b3a778ad3604fdc2fe3a4ce705941563a4a4c7486a3024c0cbaca461fd46e638761ba2935a4c49f52dcbe415242e73bc6952df2730fd8176b212e69f5f9d75290f98e3dd5)))))))
(br 124
(br 95
(br 111
(pk 8 14 0x2dcd4ee638062a65b2f6c753c34971b7112dab54d94c712ed3e778f8f1c92e4f2c5654371ee70fbf39bdb64f75f38e869722a654371e13fed2e86ca393a2fd7c1e33e879414bfb4fd9d1eeb439dc4d269d92795646b8f1f6ebb2897a45f8d1c9d43af0711d45d0db29b949a3a6eebf1d5db46974d65345d23068234db2fce868b86eec1b65a32453b53227dabc740e856d01a463192ad4ae3e593c1c85fa4ef2bd463756f73ce54c4305a2a73592f2019d97196d2fb73888e893349f0231e466cb3)
(br 113
(pk 7 13 0x7ba2b378ebf87bdfb3f6f6b4aa60c66aecc72eca0642656a4c0a8b488c1cd0b2dc78a99688a9590884594907bfcb91da1cd0b2ced7e0c485f7e46d7eaf92230e7255f35ce3a7101becc7538b1afcbf8ed6af97f3b1b20d20ca9bbd76923a2f639c6e0fa9a462bbfcb8f62287dd4596063b4e3c00d21595fe5e496b6ca0f07084c6ca9a630d)
(br 117
(pk 9 17 0x750cef0e9de2b6143442778ac3a738ad3c0f15a489b9889f6be22971d9f718c06ca49731ec1e098add6c10e53078988e2d25c3d6837b2bf149022e71dd0d15eac7fca6575dc3bec8d6580aeb00a8dbd6bc497496207a78560ddd913bd5a05690782dc3cbc768fc16cec79a7468de5c9ee3994ceb62d2b05aec18d0ae10c6c5888eabdc3c319f3b1dcafb10a978e5383a638f60f1139d09762d99df2eaf10c34f8103b976570e1b7f68b570b3e106564f46856394ead7910e5f579cc88579d96c1e0a214f71dce628779ce6d1d1378fca6068da612b977db294e1d31c4556cce742d58ac1096336accbabc653430d3dc7402e3c0b5eee1de70f66d1842d6570ebf0f66d0b57e6d86b1c6d220c6ca070378a7b0adf700f7b994c7b7331cf1eeb66fc94d071181738e44b818dce5c895becdb23)
(pk 8 13 0x89c4ef1d10d970e88ea61315a76221f862a722846b65da4283617d4c633881a0745c239b57afef2a722c020a329c8ed47119672314a2b222d1de393c24a462d9a9dc1e2025fc2afb3e3b37c7767e454f3a1fc0638fe5449e6ee4a36fd39a8cfe054e4962c7f1a5c7aa9331118d83ce9661077f19f0a6d0d35ebf1f908d86d67ebd7e611c88ce836dfc2b29ab872fe6d5111736a493dc4278fc1e235171c841e7dc79d0ed349e5fc9ee3c1c02c978f38f8136a696667dc75109e71e75e2278ed447f9f88b10b8efe9af371d0662e7fb))))
(br 111
(br 151
(pk 8 20 0x7ac6a0a31db903e631da46294c702314769c408b62f6bfbaff61362174f93f3f6a95966351e9f53c092e1f8dc116cca70e0a7b994f7fb5f0f12e1efb228d648f9940d7503eea43dc9102c63e160f9021ed1af8d4962293c6927fd9c39ad8aab965658fd3d86f75545d5024f4f87865d28dbb48dbb3e4b3b5abb0298d496820ed5a353bc8c8ee7dee502440870680d0286fba8afe1aa5f2803d91a9c7edce0e07e48f5b653cb14ef46a1d11107c6a7388c090217f75bd9896cabe61c7e4f2483c49d29e6d0c9225ec9daf)
(br 109
(pk 8 16 0xbe598864943ad5fd7c0e0f0e83a456924f43ad48c3efd763e694153a04d2f5a350db35e172ebdda35b71d9f7905e913f0c2543cb5a13db57ef21ee713680c5343b6bc3ade946dd59a8a020a4fad92743873c9b417a4bfbae8d053c8720738a0e927eadee00b92baef3ab48b72810172c6b9059bd9dd21d1669e6c2fa08ddc86d95e4e807e9653ae1f649ce317c07a51a00f4581c2e12bc43621c8d4b63cbce4e257557e7e22c45f84390bff767c162e47c2305c10b303c0e33a50100e6ecb03f4a79b2344a2b79d44c55a5451b9fafe9a694d22e5ada89a5253f191f875895c682b75661d5f1803fb4d9533c8f81f7e67d95a535e3041c4369790f2087d7e564fb2e7)
(pk 9 17 0x5db28ad1b0df8aecb31e6e459aee1a4e2a6cafb9a57f65af0ad5ebfb29392e36032cdce4f8aa3f01ee1d76be6f64f9562eebc59a4c1679f2ed5a2cc174f9d3c3671af65bae0a9e5dabdd7d20b336af5fe350d0447e7113b876d38d2e16de5fcabcb7d20f03f220f511663570e86e50118df107cb82727c6be22583f4926d58b301f530575c4f2e4fdfc0ef3f5f939c43f27c3df2d5327c973ac74bebc9f5f825d35aa23f0f1e74b649797462f95e3f75cf70f7f2a7cb27c1153aee5c4eaf0523b46e2ceeb052aebf3e86a7b8f599d3bc0edf80e885e7787488ec4e2f859dda3a0318aa25f8b33bc7406ca3ab5a3cea359b29a31abdcb7128437c3b7b0e5761b8872c49eb706ea35988f12f7bf183870e3f89d06b44456725a55596bc1012570f5aa26303882815d91434e71ff298e71d1383eff643a16622659dad4fc3)))
(br 127
(pk 9 16 0x25cd95ea7568fce8ee06ce2df273fa48e968ef311533ac1658cb8001f1df22ebc317dd407bcfc5acf9c74876701718ddd54e61861e1022794c59859b7c85e6e30abf30827fab167a36f8dadfd2e30eefe231e73edfddc16e35fbc858de73e4261d21bf5ecfc0a9d7e2ccc30c3c6274016febfa316602d132f8e61af6375c3c2377807a0619d9b4797587cdf22cb716abefe362327fb248731edde0f106220f2b0155607e752477759de5f1583c2f80b8feb4945af121309d03878253688c80462872bb27fbd21de273b0fe0b4f62b977d9ab31631bed5e4e7788c6ace8ee472824ac44dde5f9392e221de271598e75b4cb888e500b8c31ce6a23b779c644c5056e63840e6b32ee325ef3b8aea3ba2270d2bd92eefaa138eac88d69f62d9de22511b9162229d7c0c3d9)
(br 147
(pk 8 16 0x65f2367dc8b18d0d7673271d4ea687bb089c38c2c7de22754cc707861e431e46cfe1c83d76864ebf37d0de57ee70f6561247b070ea9d7f22c21238f60e9e119b5340bda18131d3bcdfd0169368bf9b4c621d762306305d76848e074f31067d3dcd02757e0702eaabfafc6c638ed53071ed343c7303873df2881c4ef217bada33fafc923d807cb4be635faa6bb925ad989592c5fc8a652291d763653aec1cbe3d8469a4d795ca881075423932ebf95b29892cdb23)
(br 151
(pk 9 18 0xb979a7c6d5e748b038c427c0677778a997b7bd84ca9e534f40bab9fec1cfd6efe2c623c16329b9a28ce76997229de2fed35aa2474fabc039bb5eebde2bf5fc1885c1acdb9815c5ab37325c43a7b572108e4bf90cbc91d73a792c442e4450bbc755e39cef4babce3578e910ef6ee73ad71a7f285793eeb889d0e57b04cad4f9dc51f450476935fb983b0757888719da483abc74e68cb29994c45d44c2c63a9725b9d3f64102cf80d0aa75a39578c7b17565b4c082e17a10ed4eb40e794d0c083abefe7502e31416319d617d4c1cafe7582cbf96431f56b197429e25d020e002b398765b4645690bc36b6215885e1d49bf916b55f942e4974b29084faf2bd4ead2bf29e054af030edc5755fa4c3e8ca7963085c6931f1dddf9f0c34eaf569963dd01ad57ba82dad82df5f8f8c2758105b7d046f9c7f691546bce8aa74035da0ef173c307415e7443b4e4508a1fa1af8f375dde86d29fade3fd842a98bf939416fb2588c8c3ce39c6e388179d79857e1e67d0c5a4f923ef110d7f54c1c3e361f7712f8dd7b9cbfb8e71c3c9eca3b5b1ade53695db2e4b11208cb254baa6ef2fda32580e2d12dcfb23ecbd92d95a3116c85f232b)
(pk 9 18 0x1cdaaf13c7aea65dbace2d1d780d7e753454fa8ec26f0ed1953042f78a3f207bf97f54c840590aa7d4632d5669e57bccd311ee41806ea41e59c45ba3b4b271e9a6c13d96e5599689f9f8bfbdfc98904e210a49b4175fcb4831b053b38d246c166801f19c483372167e16eeb43f3a7838757911907a4760f32982cc17f59c483f112c1e9e13cea8883069fb962b28f31ce9e30e341b3f78e9652501d461d7fd8757e9a03dee13d16ca7196307fb11d90d19ee61435faec9f64975fc8eea5693cbebb5478772d18cfebf126633aaa6a22994016504eec16a6b4f5655d9df02624b08309ebf5f168466d274367dd7ecc748cb30f80ed978f642f57c348c897f49279eb97294ca77f02cb4633fafc167c039f0b10702ca2f6bbbf9882d4f329064af236f316a4a89c516f2bf166ca31e31a4b225ea4f62cff95f84f0541b4bd62507bf8ea37a5b49231e38161d77f583ce26faff5af5f861cdec3c1e1fd8f14f2edd476cad22cd78b618284f653b693aac876bb0f68dc6bb83afc27b283bcb497d7e4ff7b2e72b))))))
(br 127
(br 109
(br 166
(pk 9 22 0x1e1181e338b60d0adf843b2b6d2779d428db43755f388c60a1e11f9c94710f81e3b08dd4adf9c2c1d8d4d61d99d7c18c460f2cfc8db0f0d40fcfcec7b03388d0bd64738819cac6d7ca567389b636535729976710b07c6a2d9c4369ed7c42d614c7ba26c84633afe470d4c543b8d6cbac94c6ca35ef758c558c6720c4519c1abff848e235a5d64718881db67c624346bacd2418b467cfc8f54f7afef3238511aff52d919c8e0df39283fb48d6c70bac6eca31b300476f7b651bde45f0a8819636ed6c6588354467b567057fafe2b62c7a5d63f188db06afe1d71a371ff48dc836c8cecf851d64567c671b8347ea28625e4206dc1e4692b6291acf8ce0d1efd2371dbfde6a2160463e7116a25109c1a391a57f4936bfdd6a23fdd6d919d9f068fc4bc7fe0a9fe695fc291a45bdedf2575b3f0231c542c0fe97196c729b57f490aba574dbb7b238c1aa2aa691199c8fe40a4916bde370f15343490f65523d9d07d8ce9df446ed3d18ee1d23b7c299de1145179c2adf796cc8c7c13793abe1e271241e3f8f8267942abe36744e2361)
(pk 8 15 0x246118eb4802ef3d2bfa47be1d611199c5d07f6cad82cefe310325c70e8a12644e0dba2371b6f9847e461164603ec277d1166bf346ab5a670abe0673a7daa257903a4656b7c3c91b595bea17d9f798f9ac468e1b2c3a61f8c4d330e0b30afc3eea0e09634a5a48e48f7d965d2b6523103c1634e80f3bc62be91b0d68ad6591dd60b9acb6b64217c599f6b4e2071885808eb47f7857caa390f05db2314cae836e74ef610ee235876d7dd40631229481c3cd63dd1265d4ef0758fc8c3c1de56e4eb4762707f4093996ad2f9155b3aa4270754a891c8756616f8b42e95bb951308eceec88fce5))
(pk 8 16 0x22f5849f55aaaa234c7565f9698e4882a8aab681666e6c0b3ba6b39987aa1ed7f45ef047d6cb026f7a8bc65d97741e0889f156bf33286114ef1113d78495eda2bc627bedae8290c8caf516d99c0788e599009e53a77ec8acfa455fc2bd7d7e3a3161877e5990f3690c297c0473ca6d54c15ffb22b48d332e653bd0c05369d2193eca4623920dc5622121e6d4905a3c5a5e27787db6587893e54474be34675d6c4d196f9de006889c3a5558bfbbcfe4de5c466401392fa317798e563a1d315f2068c6af2267434761))
(br 121
(pk 8 21 0x3e8d1e42b3e418932b032567473e715d8ced6598965d0799f20cbe8ed946bfc0ef3ed9f27d03b4d1b940f84258c3d76bd4e7d5fef822ce2df5d0f3b27c15b563e4722edafd743c771aa34a57cd58765922c8f9f4ca3608536c88e4fb5d11ec328418907a3bdcd37d22fb491e6ff996c83cd7c6ebf7f86e215c8dbca151b8391898d7e4ed89210ad7bdee31ba10e451cb1abfb647fb0f1f2fe0be1f5e43b6990d365db0f476c911ec552fa9cad760876e5c063ca475f1bafdffb61e3dc35841e6b4d6e85531d769886012badfb17f38b4c0637477d6b2cc1066b6b290abcac79c7138f1b20df5041c263e51c2f9fe47f3ddaf10e56b1957206a6dd524517)
(br 109
(br 166
(br 131
(pk 8 14 0x1bdf03167b6b46e8a04f58ee42aaca74df3a8b46e8b9c0f093a9d4d0959409c875683f457c776c8b85bdc34b28daf92aabc8b4ac788e91722d575158759a3b87fbe4522e2b08fcf766dbfc6c6e0385e42d55d60d657f96c40692f0b292e91a495c70d48416ee4eba3b20b9c3ef70fe130187d56ec7587d5a52ba26a129ca1ee0baed0a78820e817501eeca4070e884f3faa80c8245ffb8db6d24f75b2ae80a4ff3b2a085dd84093f561b1137578f4f6f73489217c6ff4301feaf48dda3510ff0c9549dd9)
(br 151
(pk 8 15 0x78f8d57410b597c7d3406676c8d8d6e35d2eeca683d1ae70195f099acb704b13411684b0f09db16b7db26bf209896312060b4c1cec0ce8d815f358d8131f358dc100f435f259b71a635a3decceca84a4be4b416cb7fd7e51a865b89a0fdf18948960e028cedc5cf4436d7c7c0ac2bbcce9a12d96103391445a375e6bfbde3b0a2587590eda186dc06190b4bcd7c173fb9b8fdb944f604834e75fa2428237db8d0f0ecbe031c46c0d16c73e2f80ce275a1da8e3965258848b71b3e0333a780008ffad818107d9bb1f0e3e0fc0c3c1aa6c504aeeddd023ee71a6a8ff1f8505f75897493dc68d207641b2549d)
(br 169
(pk 0 0 0x0)
(br 155
(pk 9 19 0x7982d78a1437ff9d948ed938c5b1dc17798966d13dc4098ec1ef70fce3e6e85dfa5e387cec5580555e4f24b058f387cb2843b3aa532533959948e1d65971838db6dd4db7bd964969da6537b9d82e594108cb72ec6598548e058ecf8cb25b847fdd54ce8479cb4a55504074d3dca4bfb30c4727a685a031cfc519d92b17b636c6c4bd67cfa1a90507d049e86ebb236dc645c2aea1c73ef3159af1533fac290fd34cf6f526838dc6d107e424718b7d766b07e3b0e5ecc7f0213b7b9c43c671bafe470ce864711d5ca60cef73897db2259ac33896712952f067097ac836cbdce394fc80a241e0907a4f889612ee83f1660aea6f6127b9c45b10f25b673e6934a35c756cca2cfa48909d27650c4912bea49404faf6d0c75a1b2a78358488dd5e64f2dc312fd1424584b35afe4a670da0b75041f9c5044c69a4b15d6c4a8d5134bfd959fcfc4693cb6b39b4308b1bd245097f840f8feb6272565db521674f238b29ae82c25ca1e4f32a1a93cc360aa5346b4dca121064b0e3517)
(pk 8 14 0xf7bb36efa5b2823fd7f27c152f431b475bc8d5ede975bfcdae306c91fc0a458d9b62f9d9b6ff459a4d8349c2c361d83f2dd76856a8dbac450949795da216c71f2031b2183f38a050eec7b9bbc091a86231bcd8d5f0836aba40acdef03b2be71861b09177245b07aebd9e9430fe12f1db8df3928712710d17182338ba9d0d58cb6c6d7403388d82c1b38f5c066dd28675486ca23a0588ee92574417b9c46c09759c5ecc94ea98d2cc4b)))))
(br 100
(pk 9 18 0x1e544075f82d743c9e9ae7007861e2b5fc5586d62191485013bc5a1e2b01e5ad60bd102e515b7553e4322afeb77929793eb4e8f61580cf13e8ec058ac464f4d0feb44e035f5d86f88d764f4d4203c369bf1d56c1d1abdd341a965ce20f8875846c38795b5d5b1279da27871963fbdcb2c7fa4ea693859be8d8c129d1a81b8abc85df3a4d267c76ea69de27257fe582c42325690f875a49bfd441d498403fa939fc9d358ad764e13806bf370fbc8061f35965fe9979931042158a4174bce386767d56c6faeea6130ecadcf441c520cb4f919ba6b4987e9f296ee5bba8d217ba6b762eb0355e4e8f682276f89af72907f5416ff718a83455bad0814faf858a934f93da6774cbcb0ec8a271e59b64c21e345bead86d96b1d86009d75413084f641e2db87ed85a6b1b61e6b31050db5f0f61a21010f2d1af641c7b8d)
(br 94
(pk 9 16 0x6dd50566b0f2488fc81cc49e9abf0e22bf2bf1d4c81cbe4f4d277380fc861ecb5d62a2521eb658a1b2d3f549f5a03c9f5dad268dfc93da7260c55a77adc16379bc9179f0b9722ce62addbab447b00f0913e5320d3532f35f68c15495e6b44ebe36992b5d81e1ca8b6de68679311b8db4d3227bf56c0b37873775213e84e61167966c622fcb3057d41e42cb5d08d5b12f0050dd458def007a50e4cbecb13e7dcef18a6b08f75a0d6237f966615f8746a932159cc26c3bd843f7dd30967f70b95ad9bf1ae8b70ad748769be80dad42865d405343d8c5ae881ed0a4da4c20bb5adf1ecc302279a1ce711585358e71d30afc58aab2eb43d7c1ef3deb7151b1ec6ecb3885659f5f3c737d4428cd27c76b49e7dba2ab8c3c4b4dcabd73eba0b5b79f9b44eacfae5446d8fe453513cdf2e706a6927884fad29f3b7427c4345e6b462074d25875a26251071d738f667)
(br 178
(pk 8 20 0x2c43deb0939c230ad8acd7be1ec76fe4d091587b51d91666107b8c71ec4ac3d9c42b1d17d7e3a76712d98471d66208c443d663ba2d320da42f65d2292984161ef8c31ad77f783438f8129cc5a417aa1e139ac738f7378e103be316b2fee33b0034d78e89ad7f9a0c4c389d7e5ddf51738ac4661338d29edd62ee9d58c33242f3059d5d242e34cbace3c0d798eccb189a6ab9c3d8a459bcdab16d115873826ad6910a67cea71dba5989c3def8bec26704c314983b9631a4d444b9c20526f3ba8ce316ed59f48f3e9498c6a2e31fa90370f4d611a83ba42525357f1a43f5f2977d68f659c3aea49c59e94040f23b46216f5cac7742d956f8e148b)
(pk 8 15 0x4d5664fc322863b603dc7b8c6156edae9ac140d03a3d95b4d41ad06b82ba158f6e705ad5e2c775d56c1c0bb0a7ec8b3468ba5d18b3f7387f8c566b798820309ab4566f602dac5724b30ba6b854b182c0b814ed04613a1f58b8c7b0e9c494c43baaec611afc0d50582bfdde11d839bb9d3cce01756c3be6c43bc7dd456bb029a03608f75a052693e0ad76b1814046c5c62ea7deb75050b8b26dcea71aab4749f432b677c12cc0287c768fee810f1ecdc6753e174d6105987b4d2d2f82b49e30348a9bb663c7)))))
(pk 9 22 0x7636213391c2692710fd78972587acecb40ec1ce6e735ec87d2416b1940a7b16ae5c242f25c25b2b24b42520f9c502778812d3384c42e33bf648e0328e0b50859c4975f45265682b8cad82bf0b2db71ac414c442ad1889623e477afe121f33f1bb4c4dd5a183d4af3a24b0547e395ed198ec2218d697217853345a5677305f6593eb758980252f4b8483c3f65d503fcd6abc00eff742ab7ad3fbacac50197a2af4d0072c501abc5b17d135a5d4b7c2f9d412bd04ea037fb58ee3ba6ad73a49ac394769d2f236e58ad34c82e2c406d3106dbb150e5a69905d87b3a5d721fdd0ad6958cd673d7a020ad33ad6e1622f9c56b21d9fad88ee59adb92b5ef6e33e9647382d009c60af3f05ef6b3e0b02d307420c70b3ac2692259de41868ed6842e35907cba3b2d29e8d005ceb4cdda2d33ba1a048ebd6817453212bb69a7de52e764b0e5)))))))
(br 151
(br 100
(br 169
(br 127
(pk 7 14 0x18f6a2b927643de8f9c855ead39b2ed5b33604992bb6534db25df5be7995c16a8d8e9aef09992ad0adb65945e459fecb2f35ecb3ea643c7c6d95cf6bd7286b2db2973abe1f47ccb3a032b596639140e3a1fb5ea3f7c207ebeb56a1b16bd33b7e636cae99f2ad6fdcaa31fa5babb4d51e591)
(pk 9 22 0x3c8e8759a9b70987ed574ef1d8d0805a458c3c0c497d8425582f743b3a231b4dea782ea79d3bda69ab2a583828242604cf696e3f08f67b05cae1deca00dd279021392dddc6ea74638762933a13a2ddcef29677d475a31c630e98f54f0877f5c694df53f960d58fe9e147ee04c71fc4793d760ca7cea6dd03289fde96bb3bde5a70d34d72ad08a9b5b3aef2af56fed3cabcf35ad317a687d5685ffaf21eebbf0ab72c15f956dcf8bd0318c5fd57d6d46476415a1ebe3e070531c2f78ad49f13e9a0f0ddd94d7a2ce96b57d87c560fcb12663dabedb27d030a50fdb2bb170d01af25fc1e8d4bf9c34ebdfbb7e6a8c31d76a5b7da67d7a79db4c95ee4f20fa84eb71a35eecbfd6a0f5ff2c8c8c9331c3efd5697cf3af24c7e87de20a5f92fa8d0398e02aa3d977ad41f96295fe5bb28de699fd791e24f699f764ae99b903dfd71f896e7783d51ad7c23c766b5ff96446c95e9625e49de3e230d95))
(br 124
(br 166
(pk 7 14 0x4b12b7d0e3428ef9cc1d946bf56ec9a8ac7b82d6fbc609140610688f183fb4ec071ad3f61e075dd70aab1b4ecb0e9e67ecf87e59da4ddd65c74554e9dead5f8e75a82cef825681ec8031f5681db0e3f3d3a86e1d4874099d524f15b7cbb9191)
(pk 9 19 0x5b3b758d387431593c69411d3d4ba1a902e247025d8ee7f764885f0f0fe1fdc3a46a49e5981e178424749d55aee367a445230598ee7cf47b8b1bfbcdfa68c437e977a4b8d0b91dbf7569fd03a173f90e0e9df961d0e8edd4d469b6efb216581b63abb29f2e43bd0aafee58aa1e581e7a951593dce25d4a2d79c682d75d4060d40677f62b27a19881e49b9d74ef098d4b71d27c38f8270e2b435493cb3a212a7380ceccb7184c0638cb4f4e1ca9a4adba46038d659d8793fec075e9dfcb2cb3b10e0d4bda03a201c8e5e3409fef675a130e8da2d31668b7748d7f5f9c4175c28596970750542c43d2e8426cb8d3b8692c442127a5f8c3b0261a34d49e699110aff71fbbef4c979358b4adc736f9c6761da4c8d0190c0cb9c606b45d7ad1db4dc6853d676432cee1a033872dc69ebaa62582c072e0ec40ac9d86b8c45233877a38ce80c2c426ea75aa6b77180e1ab48796d21bb82f2c06eaab42a97698740373ba9d6d61aceca907))
(br 179
(br 109
(pk 7 16 0xd94335896033c21d8858f6309ecd1029d693238e1037579d3ef35a10e0abf8f4019d87829493c3b10e5b8d504cb41b92c5c60a85329e00dc5e35d4353b3441caed319f0a6b079e6093e4f698c5f1406514fa92cc3650d12a8e1f8a0f8ff57436c9e9c3e2e0549a4b7468db3501fb607457ce2b64a406b4e0896453baf)
(pk 9 19 0x1165abc16622cb57abb870adaa06af2dd72076925e1ab3bab2c960a0b2932ce8abc10d2b8d508482e8cb92da6991465c06a9b4ca58ed5ad29f5232f4c3c39697ad0ba80a15ed75cc39730d411fb974b35be8ab1678d32970b48a8d4658d4b14bafd06e602e305420f44e305c766b56b4c75d9c0d6b1d1165c6758ec1c45095da6bf653c2cce6cb2e488fa9f4344fc688683d15219f5a308c37ae01e1a2bb9cbeb53f84347d6abb0ea60b3a252df5a53ea43b02f6d6cbc695de5a6af293532ce640b16cfd7e3523223c4bfec5e71dafc6ab70769bcc3496033ff09dd2fc422a03e5d1557969afce63b86dd5ae2d04fe17d5e81bb648d34f164aaadaf2f881a2972fb46fa6a8d1d83cea41d9673a2d3792b93e1a4b1117b11fc0f63762ddf2c46b43fb4c4fcb75d0445f53fb210deb8fb6574d62bb7d0d092d1ac5983d3325c3bd))
(br 109
(pk 9 19 0x169c5b5752550230ed2e1c5f57316cf900611edb92bf50403600e916dd72ea624f80e36ad697e9197ff20e2104ff31c3a0ed87e76e2278196e353dc775d2943228c0b15bdfa9e91a5943bf05341033b00acb764a6060afca9814b59f81b9c1c05f3356bf9a4f7510c9ebe6b751f04b031d6652ad5b870d50436cdafd99695e5f357148cad7c487c21c57e821e0aeb3dc68aceca3d8a087c4b0765a5f03f6d00bab9cc49f2697ca5d46d98b4b7099aa084df2ae072946c0ba8db40206e72cc6db9d74d60d68040c7181ecad89c504f41c9f2f87df43bdc38957e9ecdb0c4b43815200bb34f71a0f81c35a34ef35437149f2cce39603ed79632d0cb5c3afc57afccfb6d01430f05251d43c14b635ee3b30ed35acd9b53e9de0eb5b83a1e2a00e1f1a0d835b4412b02b2d8a820309b875fa15019ced0046ac01129d8d94f757d17fb21620acb4101b9e69c5d74d7f79070ea8203f2132dc1e0727b9cfa59bf43e2f842e22461e7a175c4b66b1a4f6c9da0a6934bf7ebc97d02573893634d4aa5f82e7afdf)
(br 104
(pk 8 18 0x8d791c5798d72ae77aa72a0430a9641d67d37e8427682032cbf5a4af5fb2974c8ad038ac3e9a5aaf715252e473a9c5c50f8c5361a32dac05c56ac501973adfa77a55081635ab20f7b97a975ba1658381f4bac97dfaa580c0efb0d258157abcb17996076b30ee34ba94c879df5fdd2621c8e0be5ae57e07d4b41b93139abc2b295fb8a29662af351661acb5bab8259adb6b6ea7b9cd82ab62e2d6802e43929bf4f727dd7b91e1fdcba5a0be8ad399656f5e06b6dfae8a3236e58acf8ae152f6b4d874ca5c151da1eabc155639c14ab0ecfa0686c51a0221a73a0b8d9fac6758bdaf7b3abaeb27d71c06e5a68410f530ed301ace583ecd1)
(pk 9 20 0xad78969d80e2cc0a64b63cb8762f3c5bf46b2d0380ec75fcd0ad210f3e8f816e3e76630a652d60711ad9ad03dabf44d315781cfa5f0ec3ee76770e09f0fb5828fe5f46b66b5be48c4b2ddc63e8b3525da7e9636cc4b63a977e2907cb16ad952e5c5714bdb35f8ece1cc5be5a9673456966a9a92b53e01c3f1a4fb2c1f05ebf04b17819bf9a0a624fcf63da03262a5cb92c97d92b9c39ac598286b310571a9607919ce29659856afd6e3b8d409c39897ea58b171c6b2ce1cd60f349f6386b9a70e25b2c14ae4f9695a0cb57fd719004152f4b7d3507723294aa644f80e41cfbb25727fc6962940f34761d969486a1f0c40e76196079ec5be178b4b30fc0cf67d27dac564d1d94afcbee7822fd8ea594b31cd6189cd06b5c63586bad52cc43f3e835492583c566b07978138cb2295629751ebf1cd64966b1ac07b5c8d4b157ce0b95abb6802c0120a84280a056eabe70fd62f24b05989d8cb22d2c65d2c1e0e6b1acb3530d))))))
(br 103
(br 169
(pk 9 15 0x2d16bd6fecde638e3a7b4797a68de4ba6babc785fa3d91e354dd02aea556a68ae5464babe5eb54d0dc1f57128e6b7bc65d41f65e754bf5b03ff6cbc1f4b95dc5beb6ae17a469b24930cc70fa469ab5376cab5d7474eaf0f70f3d1f63eba8f5f87e550c78f7a17a072f081a5e35fcde79539bcaeb5cb750f19557df23c8d97b6551bcbc20f5ae9859a542f43546d2572a6d3cbdbde3279aa30974257f2d3078318dae4de128551d6e5eff1e3e13cd6cae8ca57185e4756602f31a10346efd338ff569dc2c569af8dd47baef42412d3a8f642fe0abe2f09a4609b7fc206df90fa14331af842631b0ffed6e5e349a5e91f88cecbcfdad95af2202724ded231f0bc59aeb64e38f3c71b93dde9911ccb2ff97e8dc69a3eda64f551c8c5f7852fb2442f93c40cb97d8a85e6368c4383c5f31ae139b8afd926f6a727a1316998c8f67a307c27e7c25387eb48e5f0d)
(br 184
(pk 9 21 0x718950c1ebbf3eb9dd476594f4342f20e13c4f2905bf75075695ad65710aa89e86aee32cf2cde73188eb0c8175426b794c8ef162b6ed615e047f48d51da9666f0fafc1fc65fe2fb58b8d0997d461661082add3db61fc3f5f1247de263ad7aab84f3d25a473438ea5eaae3b18e12d356291a16b313ed3abc7781fa8ce3dc52bc3df5b9d4ae3a94cbc52a6381fa9bec24a9cbe5f0c2109cbc9765eb2578b34db55748c12fb19d0cadaf099f44b9684a6863a14990e0b605bebb6bcfae7d938e4748ce38e3cd038ed97a5d0cb4def1715234227fd84b5c100f5f1fc16c962d49cbd0b8a6b750be3b5464f2dcb26303c0f057b9cd4e811fdbcd65917d6263719d9a1751f15d53408ec3796e7a4f7eb8ce113f922c9da10c80ec26b75892c1884c7685a7979ac1c15b2562aad65984775437e81492c553b56286b40efb0d)
(br 189
(pk 8 18 0xb524e6ae053ad7e0dc26e707639a813591af108fea73ea5d5f65324702965fa0ee2399d532244b2733dd04ef3584f66bd252e9904be3273912d493987d7e08ffd7abca80e06b16fa83fcc0b8aa9a46865988149739bc3f5ff637892a595134537db5e984d26fbd55ad0d2cfcb6449104b4ef6b0b414e72a599bd7e1193bcf3c087cb42d02fed3be69157e38868a5db354cef052791d301fc8447ebe88a17dab8e2a0505ce6f079cc3e48d8a8d86cafe103ef1e02c7cf45aa3de3df77150b64ec5886dd737a12bb59149afcbc25e461f221f663bf7539655ce2a46e395c89b1f69711864ba19d4e67616b9da7641c4307b9c3e48c7646bea3)
(pk 9 18 0x10d0f4ba04c437ed9c737e8c2d097391038869f57c0e6b4b93cf2451c0b5a327cbd3bf50d0b48ab8a45f612ae3aa5cea631fd6e4937baafd570970d311bb4c753ada91922d49bd910b30bd74c765e01f539f31916cd69ce3ecb4fb29a704bead3437d9cfb2868883807c339833eeb4f2dd948e088d7904d20e337411b32be0152e3b2f1f48c88332b93c6b6723063e2b152f8c5c15e30e3b51f48ff48a490dc71292fc65290f8dfa630af2f54c4b34e12323fa59ad0b27591d6221b4d393c8ecb1d57e3f85343444e382a639b887e307b9a8cd265ed939f8e977d92e03c7d352ed675cb3aa6896d31cdf46e2f8df2f27c351c135ad27a989f4a41ae9cb682869660f215a69d673dc9e627dfb04a940befbd393d04c4fa132e3743cbd5cad12eea16f2ee397d5c9e874e62371d9ced925cb213efce6d343d917e7631389659782c341ea393))))
(br 124
(br 101
(br 168
(pk 8 13 0x6167d04598780e1b488128d380e1a78819252c6ce27f11102a215a6a9bec6c0d498e0427652d1dfc10ea3e1e5e349e472589fa6fb30a5ca412e67f7db4c63056a357d8ed3ca52e070c44861b8ee5c44d3531a0629757a49d88c370f9783722495d52d206f533dc44259f21c53851fda31d876ad121b8ff537dc0ad27d8ab4a4b11170f2e566af3c38280a593710ee342fb8cf88742afd34fd9)
(pk 9 16 0x434f3871d8923b2bc098527544331877f61db873148d1d89612d9f97076685f79787aac63ba17dabaa6034fa209684e1c7d855f0109fd472f2dc312cec869f5a0dd7631f3c2d327b2f6cb08ddcae63367c41b8186ed37eb0a0da8ee9c0f7f57f867e80c6f65c76179eb488c76ca34572e76505c7292225bec01993aae631527b0e588ec017d9f63141eeb91e04ddc7f23b46be1397ad41ec2063ec0c161f75c1f9379d72019fc437d84f2f52ce20f618d06ef963193ff46f2f09b8e46b53e051b71c1e9727d5a4f097033d11a727c9352c44d87b82cfe0505c08d8893f5aa4098b5060405adf2c60f62bb026b4e362498606d49ffb2cc7306cf7ec7ca9b4e966c9103dc7c3db20d9c053cd9530cbb1964beae430770fcc6cc15c6578da2234ed546a0f60c30ec071b5a4583b1a80c45561b3f23e98a35a22598be3ceeb91ead6ace373881e1aa96b4e6d93b1170f022f8a516d7c9e3eb50e1d5db2ac6454b61af))
(br 96
(br 168
(pk 9 18 0x102e6df05abf12df21058df034082cec3c22a0506732205abb714c2248b0cd8a2122842bdab1f1716d244039ebe2eee1a9e2bd3cea0e475f29aa683109d6f582cb12f6abcb53e180d509dc742bab873dfb48c498e9ba04f35d9263a76ea06f6e7fc3b4674dda61bb4dd41f0284236ebb68c8042f169e9b8c557898d2ec3a715f98e10e5ec01491acb9b849a4692fbbf62bb970c5757e5b3b0483b97389b86e8e06f2e3144dfa7c3496249a5d70d2ace1c0940a46271a7844b6ee9334ccbbb40c694b7540c34e1dee46bd6cf9c39fb8f4bce9c57e24c43c6fd8fc2176373157e9324c878d79c6e7eef3b4aec8b1aa9cb714c82a724dee353d6a75bfa5e166bfb630d3871c80e72f91844931d8d01d4da4a980d232cce1f7797175c617a4b4875a681f5c34a9b8706ed353e589321eb635ea9)
(pk 8 19 0x1267512cc444208e18108b0fec418507771fce9fb90f96715965f23b7748c3575018ebf6e1d04c442c55c708ca97d8ec5b21863ab2cfb8b352cbc5f5fb164b8d4fd5001b2de71cced8d7dd51669f75189f652e1d0444298671c4b8d9321807f69746a46e3b098c05fb48c7b8e8810322cbf2e7aa407687ae17ab5a43b0d2352e5ee38f41322b3f230fc00c3fa5318c51b9170235606e29d52444b04bea5f3773d051fce1c4fcbe0523197a7bab098d38e1c1e1d6251f9ea906e9e520e9ea92205f39fb5b715c674f75d80d49cdbf1a2970e8b016aa7f67382530dbe7a91896110548c1f8125fd58802415ed6cf55ae352df8d32f0f9ee8237468e8883cf4493aad110bd4b873baf))
(br 109
(br 168
(pk 8 15 0x1c6253acb1b512acfd387bc65baa6f13eee29d96c6f9ee39168a25aaf34bdc53aebf71abc8a833d3b3777148412ff367c85645a9ce592180ab320f8c160b605c51d8e3dfcbcc24501d79b878920354c4a1b9e8b6129ed8b12c07654845411172f3a01b9c02e1cbaf25044b3a2c8dc1b82f196e934eadb5ea7140604a6a06ad4982ceb539b0175649b505ec9ea9d233e45372100c1d0ff09d775dc165ed2c403bf57a0ca75169877dddbe0b2c4d3af2f696c334cea8b16bf30ae80ebd9652f2c48ed75ccf8ee41ac8297562d284cf959aa76a3bf18a5e20b38f2f076481df1f5d5f02e2dac3d94f)
(pk 9 17 0x2ba2b64936cd13d469d1449f9784dbb8aa8676d40f1064a4221dd75c2854f74e5bac686ee1e0792ea8c50906ee4bd7e4357484e5e075a829f209e809648972a83d46a3baa2d7a8ec9e6284685497ad7d0c7619f865ad5a7d10ebcaf51dcf476824fad3109f4e7110cf5a54793f773aab827cb618933bba848324f0f0a56e7b7689d0ae061d1b05b0c6c149e067b45ce1a7aa465fa72784f573617d0635d50d2327d6da96603a92f170ffb48ba4816f8e1228cbe34e9bee7861b22ae156355018b75186739978ccf3a2e322e345b722a54eb5633daaf371855f0c4e27387cdf20c8a1d89d30048aa2f31f70e1e7654c06a21f49092480cf7037058dab6dd6703741459d5bab182f8182ce1cf4e9bd205512e8bb7acde92557093b27459afce203863b520b5c51baa6cfb8cedbe0b3d20606e5f8124b2f5de29d0df51e3363a817398407b2574faf))
(br 104
(br 117
(pk 9 17 0x513bbd0770bd9fa98282dd73dc06289d52dd43be582bae03435a824db9e2ba3c3a7177b18bb8b084ee064faeda66a0d5f62d2033d1eb4b4d3e61cbce60cffd62ff0e3b1da701d80d098ff443d6911680778b01f1489b73884ea42cfac84252b1405a67b3a5e820c293012534251ebf4043d686b197a9b3e3c4d7729da6598089ed43457b5c619f80b16ca6e316ccb1eac5b4e8929835b1c9aee758fee313da97249e8b5c6b14231962c7797697185e2d1d9b4c67fab4d65c68221e88c5f18722d2dc42e362e026f53f0e16959cbb4970aedd4b6661c0d5fb7700a9bb3fe367c0b4df054ead35aac822eb059561a658e046e856f01eb8363d2cfab3493714470a1156377acd9b8ceb5660ed26374fde3cfb8d6c2c556e33ac6eacea7805a615775d7719eaa73dc519445b5b9369a5329da5eb20bac6e1456237a71c2f39d64a63b0b5265570a15b85072db9062d308ddcd4391130aaca30c4582ef79facfd6fdb38cc33758dc3160ea3d74919c3d300f74e65f1fc4b018ace4aeef9855afb80d1d687d72f9ce58896251896927630dda4d233865706f482c6e7ae195fec60584ce72b9d8fc23f6834cfd4c1625eee1987612c07fddef60ecd6e13f730965562964b78ae985d639bbaf)
(br 119
(pk 8 15 0x2bc1e47210f48aad75d2e47a987a245cd6befe1c187c3829e1fae0575ea6f417caa1221017a855ebbd91c8ed162e397789e93e24ba0f4b82c20c852ea71358cb4018e422a75abc44a285245455e513193e3afdac587b4b1ad5e21e9ec21808b4fd1130e5ed8b56624975306a70c1098cc478f0f3cedfeea73a44b26c6120a9c53a4d6e4a6fd31aec066221e8847123c7ab32c55687760b5eae2e421055b82efd75d72635dd13ee3f7ae473fb9b9854e442d75c4b3083f8a6611c655b2c8e61c833b8b0011568487015e953035a4168a3d25885a40a590a7e3faf760f0d)
(pk 9 18 0x55b9cc70f85e5af5c530806872ebba4cc7f10bc3e591fac2cbb516a28627b8dd94c8ab2c6ab51b39c255f24026bd160fcfa5c53a12380c1607a95bb0952cd4735e4f9cecb570f5099f0635dbf56e0ba123d11d981a7dc2ed6e21c17a2374045a0f0bdea559f2aea606af683721ca2d236375ba385ba04432eacdd9839566fb85585cb13996e43f87078692dd75d03a6d035e4fa5c058afb3a9c6e97a98a980c1e2cda674bd82fc39b3f4177182a7c9703fd70bf164fe92275c24662f61ed538dea6d292153588ee17faceb9720a7e18559b4309376abaf15e060b1fc9f01a02d7b556872414b3572e4743b316a99a875c79f9b40828cb82d64145112bb0535b588d97e7ddd4f0e300e0a83fc261d146ddf8cb705370e829d64badfce097a983c17ecc6cb73a22438380184e88dd2c44b386a9)))
(br 102
(br 119
(pk 8 16 0x155c72e00cec896407ff140aec772e62fd1b8243a63ec914069f2907d1017550123818766e4631dfe912c812f21c7631a8fe8cb31a8ac85b23bf492090346a0c631bb81a3603553f5a1d98b2223ca45f9d84feb352b20419bd4c441da988e2c871d8d446a0e530b6454844443a3c5dd8a2b11d94476f31fcc3b20368d8b229fba491e362dfaec43b4602a6e278c5d90e0a862d7e6e1e355d94ac91c4422b840eb870f5d8b62281c5afd6f010720234c0caaad1d84c68a99ee7ad182ff46cdc38795338dfa3712b48ab5d57d91da911af)
(pk 8 17 0x5b4f248a232e808dd96fdba3a86e45d72cd3956b41cf265cc70f88a12f11aaa8b30c649669d5e54760757a341782aff7ae3e330cc1157878fbaee61ea60dda45e33434e792490e80e88e2dc91153495552cb3ad1d81ba884d662d988f54f8cb707971240d048118c3a063b1151ad4fa9296594080c7731c920fb9da8fed2c404eecb3ded6b4043dc8c5b8477fa2e4dc17b4ff69ce9c89ce2d24c539fbf5114991e4bafda354c2492b568d7416a56437cde9622a71d953036325d7ea0590dde2c121ef6e979ba135061491242ddcdc777fc616a3b62d766e4382a090d5a354cb60942a5c2ba47a92159025026a0b7ae438b5fade020e6f9e21356a0d7e1ecdfa7576d8cb70fdb5deb32de881682d2bf071da911afd9))
(br 99
(pk 9 16 0x4faa6af5d84c6a1a5287875fdb7590739c315f8ec9f1ba9c7f7a2144dd02170390b801595d0875883c68760dc37bf76b6b84e681592532dba05a56e0f0d970970ba020e8e56a9d7603da9fadb92dcab1960722787af2bc3871f12c07122cd27ceab38c6643b4b703d7956a78dd25382dee7c38e9a51494c76f3829100baf910fc8d694fd68698688a2b8cb100690f1af5b482d69a7ce0f2ea42b634150d39d48d94e21da6bf086958502ad95036c24422731a885a6b5053fb3c705543020c6c730988de5ca482df5d8c706646611d221853e739480bd297d6dc9f29b939873cabce31d4f2e62738e9857dfa30a7ca56e37a220923525983ac2829f7e9e7539e7809e29185ae916d20c60b9daebbb482e3753917fa1d722dcb7c2efd0637eef7b918e817e96fa46cbc753e4391360cc411af9d4b5faad491c179e3233d6d230aacd91af57)
(pk 8 15 0xaf0c515fa25e8d0b21f818262585a21919674e0c4c273add54061a984d944a21331c02aaa59afe9d7c6f2e0ea2a94a7421c84a056e21c06af7eec80a974565bf429eed84061baf7eecb870fdd6efd295e3c6e3f634e625b5a70dd7c8c8854da313e38d2dc47828e3120694e174b4c1ce2b2cab690380b74ad24aae869b0acd5c8aaa6ad0f38e4d406a78d92d32e5987e5665d9760662c06ad8d167a5445292abd780510e17835a62cc245d9d56f5c972bc0ecb1dbf6342fa9f14d3229d709236a6fdb76ad0633ee0d69b2c0ead16697810329d5a2f8b3573acab07a5e46454dd)))))))
(br 127
(br 119
(br 167
(pk 9 20 0x19fa5d72d62978c6ebf8b91f297bce3540962bfaec07bb9bcb971afefd91ed86a7ac58f8df63215692ede363d6175fcdeb8403c5462b59de6d90de58a9df8b18a0fad78a987006f1ed6a9a950fd63145319c6ba68e17dbe0f1d62422bade679cc60f421a8dd1e18f3420b0975da59f88a1303c27be3aad476b03435063131b7f71d91611ec4eb7d8da517cc09ca637e703b5f6f0f80dc559ed8b62bce36c3877bd617f998d77b4219d7084beb5d1a82d5d75ceb7c728e228f48f237ed0ec6bbead03f5ac222c7622c778a9846c33853d8a741bb75e0a3cee2a29e705f1e18cbb239b792edc543aff084bc033cf23bb714f3726a3e8f58dd2ed2f5754fe47841a8647af1ebae12b9238ec4fd610a635716e91b4a1f6ee2fce7406f769d98d88723ba8f1378f3162d51e03077002f1f763c91e02bb62dc5b9456b57)
(pk 9 20 0x791b68f5a355395aa718c1439d380d5df4eb90c5abbf6c17a21cc29baf44779ef947050de1f539fd6ad5b8aebab988d5d1087263a8ea259033d10d1c15e47d6f95dde5effb610dbc8db054923b8d7f3dd59ad0c068280e716d7edd89daf007446281a0a28c31f55db6c21f97370c5c2b0cf22028b0da30bcc5236ee376946afe0908b44c47525535c8c579def14dbda358637470cffc9bc02a31fbc298d46ad6af4a71ddb67a37c3514c55c33f3a0d1dc6234908ee45af2bcc231799eedf4720cce1455afbc5a3bf47dbf77c86be1afe1bb46309555a377d5c27956a198a3819098c502a282b538a2281b4ab51f017bdd8506b41c819716a63cbb10dc1bf676bf6c3c0e8d5adc3f79be9bd7f18a38629eed96911c698fcf73f733bb1affb4b9e8b565bd1457098efaaf01a9379cc515b2ae157c0feabb6fb078ce228f4be6b75d0c8afb71ed8ce1eed8ce1eba0ad779fdc501a9c5b0d54919145bb72f44142cab6183a117c37d7b128da08dd08217bb60d1f1897f0a5fdbe2101a0a6e5f3a228c5a842d353ee625baf3b))
(br 169
(pk 9 19 0x5157bbd08971989c9860af23391a37888dcb17bfcc4da52f85eba3703a390f5a85e84089ef4abe9a379181f02c24ef5f4d0f0c6361b7eff7033867d6deb391f3af0884669e80e5d57d4787d7b18c56a8a11ba1bc8cd33a3b676c497506f36e3a8612f175493ae8a69981d4961c054d12efab3a68a6338010f9b8c70ffae8888c70f8884ba0eeba9d0ee0b337754d931d0f88daf947991ece8f065745d0b4c91c5169d1f0abc9d1fb6bc58de51a3e23bcabc8a0c95dc93432ced42ccf57474f36d8ce2d9bc3dc8a9b748c329b71dd24b367af3eb2c7c06ba00ebce87af924d597d96470dc3ce895070ce19c69676bd43d99579bcbb3dc6eea1ccacdfb083921d497a2bd19956c823a65f4598b724167f612936bd418e3a6e4286dd16a6e7ba9de874145af2a70373b44632f80df4def7c997176375cfebcb2caf79c1462b2ef620b7366f977e9e13786ef373eb65cf6169df1a1fb82ef26cde1b1d37bc96c2faedbe6cdfeb7fa39157)
(br 109
(pk 9 14 0xeba60d4ed04be493d408dc0633f7b8e11b878fd7a9c798db3f48ccc0d052b9660fae9ad35d42dd1c1cae6f0ec2d26b59a8ef17c761e3e239d47c1aeadb7343d2fbdcdb2bd38765fb3c0da9885f75b51a85f2dd75d4d46fc369c084cccaed648ed69c569a8b41ea7751b136b406d6fa5995a032900c0a031b36d0c8e1e3e9aad5f358ef269debbb686775f440c68814d7d40e658f3beea59da80c3e6e0c6d5a4fa135f0f1bc206b4b35d75359a818f95199b59a8e29055d359d4ef31579303533a20a4706cf689b292dfea520ed32b8db1be28b4a20ad247031c5c59acd595c1e8614e4b6fa8eb9995d49663b095be5fc5abb1491baf81c2a080c6dbfced2406370f11f819c63b039ada48a6e670f10d7f5ec7fbb1055112f316ff06a1878d54d79d)
(pk 8 18 0x830b37ff5cc702ce5cdcbe23742cd5e25d0fae1c50ffadad15fe455c3adaf88a88fe07ad5176d7f0533856e2cd4af3ea8f5f69bae04bb48b7ce6c7ea2be596ae455a8d378d21e028354a19ac8e16853e716ad4141aaf5e3e578b312f8bba8d0f8b5b6527f2d403fcef3f0e8ad79bcfaad65a08f9cc5988574394307a64660a78757434b4379cd5c4bab83d08cd5acb93021d2083c5a156e34352cf8291c7d343a0a576fa087dcebc29ad7d05b348d3b05b6a7797d530f81d8f87c8d776d320a17c2f35cbab988dc27b072fab4d43196b2faa6638b4d6ed1d1fc5f06e52576b351fe4639ab534a49714b04c71acd296b0af1a99b51d812ce8bd))))
(br 121
(br 119
(pk 9 17 0x21505a055a615288f7f7ef905fa517eed15bee3238d4bf0726a6156bdaf02d8793e14554ecc49f3ecb8135a93e0f3194bc5b355bfa1097371340ad4f593e93510dc13f3bd65584db777b22f11ce996a0f27d5a00d3e22fa85f68ed60a1bcb2aa76e31154a6b4b913e81112d2e0b76df4293bf8819703c2697223c97f6b5691db084833981c6f2e4b05478685f0ec1c076b18db72e617199f94a6111e30914211078977f12aed7bec16343d317d804abf4a7345db052ac11946a0fac468d957e71c82d29ade91043a31a8d645ebec52dd8dc52836e3ba12ac8e7ac2fb05ebafa8a9f0894bf39cd54626f06372473ebc227fce3989f989ae8a8f92ca9637409cdbe4f8d90e14e6f22ab72fba1174f6891a9372db29cde53a9417b9cfca52f8fa770d445cc1626d4e0af7d28c2310147748a7e1892de8476c1a2e9e989f49f0f426db229e5aee488e4c614b133797c627731645497317c6e4f88ae88a40f9de2a34a3e92de8311186a0b47b639b5ddcb844deaaaf14a441526633e84bbd2ad07de4fb6c8a156f576bc79c274a55852ebd4f4a0d3591bb7da957)
(pk 9 20 0x5bcd1b9f42c47d23cb308668dcabad49ace0f1b9f4b327e092e1f18a6c35acbe3cc37ac4a582d6848e17f3472a586b8f6ca5b27aceb7893d9aa09e62fa9d0d1d8438392c3152c5986f3109682a5af9a37db6ca115ed6f31b35cb645b338d052090886a0dda9c6a921a8f7215ca9c960a92be624f85b82bb307f706715cb5b887bb7ebe8d60d93ed6cb639f42064cd2129a5966ae0bfa13b2387dac140fb652576be34ae4f80f1f2b97e148299c6896189f55ee95e8a4708e1ead18abd1a2d95c76d74427d1caf27f601e7be64403e68454b1bbd06897c6b6422a97257f2487d0d0f66630f52c0ff245ea1017e8a6f0fc557fd31b7905f0f5ae98b35dcd229205bb78de9ab48c351df64d135b325f7e401cd1147991750d4add92e59b6c0562cbdabf9a457f81a424bdd3fdb6471dcb11f093f0cbb6c8a0b6b242cccb4352ef2afa516ccb1668687cba921f1fa0d52bcb2c599171e6cd3d924c7788846ef3abd9627e7ea9e96ec59918d7afb5761))
(br 112
(br 189
(br 119
(pk 8 19 0x86b080d4b2bff6a786bc580c8f5cbe4f8775d4b8d644615fa49017d4f8fa00c63057d5ca7816dae5cef5d1680cc247ae579cd2a579f7163eb08bbc57aeba8f5793f0987dab4a969848bada4886771d238b6921d117d4fa2a845af883baf9ce7327a1a2216a49dba0bded9b85ab9308774353f4f0e91eb97478fbbc7414a9561d16de91c1b528c6952d7ed309175b49045ea7d150681bedc906e5c449f24bdf3859ba9e115351d7f753965247d578897c7c9f06ebcaf0f9114b4f117d21c225909e6c1556bd4e557d7dd09d700c111f01f5cfb8b296af924fdd816a49a80cdf5ef789e5f7d27c2d0b7c27784fdd4b9a8951f27dac898c720b6e28ea1d7b6ccb7dfb)
(br 123
(pk 8 15 0x1243e73971cd5e6b9a0f84219f162c72ff4c96b640587ebc215dd2dd5f402dce3bd2c6a59c914e82e61f5783e2d22d61fe2f0b359b596b169231c2d072d6449b77150dd4b10573a2b353c0d5cfe4278f9350c15ce82e2d7ad4fbf605aeba6adc5bd382e6f220c5719405ad4b26b055ce5a51e791b7397e496609e1570a02f1a5815010f915539bef1c212bcfb9bafe48fa3eea7891c898e78fb561)
(pk 8 16 0x13c14772cd7e612687c9f1d5d7a0d4b3b50b3399f5e702d019b27dc522a20dc063aa3e2e29669e05a75769a456afb3992e27968f1a335f6514f966f4977527c22f76c2ebffae77970f17ae7a77a9cdc212d3bc3ff3915551794d33f12f18dfe16bfcb6e28eb82fc5c54f02df131b8a443518c9eff9a18e6c25e9b4e9f2cf8ed613e96222bd72435792ea702cdae41a3f98c9705c39e641706844e6af1cdd839490585c8d8d6323b4e0544397b729c31e25a6590e750a7887e2ff3de1fcc2fa9e539bc2d3093c6a9aff3191e38929a03af30fddd003ba45d449f788a7beed4bb09fef2975e7d922200012df8a4a7ea5068fe110dde5455e2dd2d4a3fddcd7d8a5919f79f4191f55e58a0c9e12223c5d78749bbbd8b8f0afbb3ef4b1fe7b7db0bdd9)))
(br 169
(br 123
(pk 7 12 0x7ea9d96f2f458a1f21167fe6cbaeea18e5a6357ff9e42d7be122fbf12c8598599f75f97e2668373bafd5e9e23bffa8cb597840d050b7dca778746106734c8516f5b4347e492407e1a632e4728abc6c45095953a1a9e1fa7eef3f845acb0553bd23978077fd45659b00fa3214eeff452dc93f2de88bc7239110d34c77df531b5)
(br 119
(pk 9 18 0xfe8486a29eb64033c88b0d313e8f4243da2aafa6e3c3b7892167a3d5dbb2ed09bae63068773d75cfa86065cf78ddd9606eca6dc2673434fd5ca1acb71e6cc2409f5ce60b2f69625a894370085152c3e3b96fa314367b0f7a0c8e038621d9fb4f08abce3622d31c7eabd0fd6cbf08cb09766e28dc65f9c26e28f59f4d9a29fa5f5d53ecdd9d22057e956864f2383a6d96539f48e45aa1e9bf39725a91eaa95e77dd44750c267b4ecb7e8ee47164f4f71ef4f4444405272d1a7bf9dd98d1914e6db279d8c7a86f1e5a68d1a1f78e4f730152f81dd65f4477731a11bdfa227b8bb54f41751546765a322a96f3889b3edd9b62fdd295e98c29cc74a52bd2949f97cf5c5457dc1a2bb84cdeb51446303447d39f54b023e9c5bb15e7bd88b9cb367d6c3a1d5de59bc3f7ce0bb2c63366f233d8904dbb97c38f3ba9c25f443420a43031682c54901dd02fa5bba14309d93bf69f)
(pk 8 16 0x4cf5d2e5c9f79263b8e01b1557a49e71b8599775d5e9e0b2bcde03937639bee0d097b93a7fbc525d7714e628a2acb5ca4847ce63996a7bb3a9e0ebc524be9e7368cde68c55a72cbce53dd9bcea7f8e846f05c4fdd3bc1ba882d2de3ca23184cdecb3bd3eaf19675343ddc557709d2fadc91286852c893f76179de7e9bc66975292e924fabd4437cbdc9cc1a5c8772d4a86a13f545267d1d2963b9686af69b3090c572d7693a5a1a7787d578e9bde57d9678dd919ede8db1213e0a0602fd8c5bb22bd080d32c1549d94f5cbad885d7e38ee450379d967a1082d24ec6cb176d52ed4e6ecb01528f87653ef374e87c8633f22a1d5790b31d3b19eb770fd3824f4143da7513dc278eaf8db5fb)))
(br 119
(br 199
(pk 8 13 0x3a7dd6e58b055146a74110e04503f0eba526ef39b243370fb8a63a1322a922b27de1a8067bbc4d65f29eaa0bea8b98d245fb2acf4828675c4503f0e11cd9564736375633a1aa0b9f163d090592d3c3fa05157979cd504595d8cfdc6e3c3e98d431f28d2c785441494ab432781a9af00c932c98cc74ab780c94c80a1a2f20b00c02dbd476e1a3d0af3afbf50401d129603af4f310a76b42a50850d150fba1f87c38f8d43a125770306c16946e354f8e2a2a96358483e75fdfc38e29ea5de73a1145be28f67e125f8a55cab582f17d71d73adb43059e8d424318ebcea74fec91)
(pk 9 18 0x4bbd1ba0fbc8b37849784dc97f3ef1fc4897793193dcdf6bf04de5e73cafa09e725c97f282be0d7ebec9e624b84f31819d9958c4105238f87a8705ce9e8d105240625f6a6bd7e4a96ee2bce2dcd996ee3c0d239eb6d08633d29d599040663975f7d92e0fa9ca75b743414c6d8afb5ba7988dc9f3f49f13c873c406524f827244bed1110a77a6efd23a0bce239bd2ef2822407dc5f5f97bd4e4fa8f4179c051e2d4784b2def37a041f659bc81f25a4f9a84f1f1c75391d04dd966f0a50bfad3b47aff6026f53f9427149f12d645f618b42f0e639a85b4e5f97ef26a5b13ca131d478c551a75f413ded235b23bcea5a7810fac2efdf26f51ebf22637206c7d4e1ba7cde44279b398dd55c52fbad896935e4b93e0a40b9a8f3588a0be80b74655963eb46912ca961fb1369e6faf04562fa43836ebf8a73eb67d0b764d6221ba8aaa7d0452df5ef5f9048862cfe25abba96b53988d7ec50c58975e7335b2d3cfa1560ba193d8baf3ea927c79f59f49f51eaf469121c480300d59d0407a54a191c45a7d7fd9d))
(br 179
(br 109
(pk 7 11 0x1768b796e28365b8b25bd110ef7e7d3cdb49b2caba495fe0b36f27aa40365974f73f75036ad38e12ecba6b6ee06e2b2d068a7c373d1fe6acfa198b1680f653d1a1a5feec4f47c8dba1aa0a893dce2181bfcf26b254d78cfe580c9e361b126e9d5ce3be7c2dd3dd7d9d17d)
(pk 9 19 0xf2368551ab3a9c06731b97d764f8207aaed3c9fcb09eea1fadcdc5dbb4190ab4ffd0dc9739c9f2ed067aade0344e6fa6f078721d673e030583fba106bd04aff3e03058e6bc124d51e5c477d27a885cb3fd74727a9cfa75c1eb45473d0bbf7166f38e5be4809621b7540bcbf4f7163c8f849686d3fe72208beb471682c12cd43e37018b212c45e3c6e8462c2e1c89cfa083b14567b12dea7d78b782cb563408b623ff8df3e15f9f7fa78182dc73d0dd4ecb7519fe2b6dc7a29f0a3027a4fa784807c72d09e5a36c6d1d4ee393c1aa9d3345969f80abe4966d6072eaab0905880bde710b15fc508a9627faf9d5687d7025f41a9baf38a3705579672443c5a48fa1fafff39b7bd96a77922926f03af6a0df39ac391f49afbb166f42c44386dd7de37a585389eb8240af7f5f1603226f13e0a019d74fc93d792cf8ea452df5ef1b97d7eaf0f3914fbc5248713e22258b2bc7bd9f39c0c912c9f06a6c8dd801913751ea2731646e36e2a48975e288ddf4297f9c89cc1fd244b362cbf6346bc8708396f7d2c2d2273ea09f019b5391398034096e019106d450fd8c6fe16ef5f769e7bd449f32d44e65f01be9bc4fa9cdea3dd5e45a0323c7d9))
(br 184
(br 109
(pk 7 15 0x3051b32dc3546892660a4f523e13c7c4b4d73807b4cc17e20a33238fcf5b60b8116b7b6c5a935634139c156f340353a786b2d4aad43e5f3ddab6df5310d821a4cd2f9aad504c59632cd40e9c05b769a85ab3c0f927ba8d867eb36596934a49e6c5dabb606e72cc9f0365adb037d)
(pk 9 19 0x36ce042cc8b349f039f1409e273b2eecfa2bd56240c7022f9d8a682d6e627d970d53e4b05106bc1206beaff64208dee4e67d0a742bb4931413e8dc24eb8dc6cb35bcb8b42dc6e8ab2c5a5a8902849acb39b2a090631f52c8b5ecb5cbc976973964f966bf522de05647dfb17f70d7048ee7af754998ea75cafc0fc3406a7031d4e8565fb720b063a75d9770d5b92d0482a7398420b25a492515096c5aec8a92ea7586c04156f2a62cb27c55bf59f0195bc04559265d48ecdd76c51482faec825b8f18b2582f889abb588281a1245c9957d0b406f10975c9f00c17abd273ef127cabe286c06af0662f52d741473a97d7e2a94ca68e2a6b584d5b88757bac9a580b82e58c55ee7952cd3c030034508051536d4e24fea625b8dc9f3e8318d7a93ca74f966054301324074a4f93cb337a95f859735fec853f5238293cf4c42950d01934b359348e86e72cc27a9442a54ed5b88731e96fb2bc7))
(pk 9 20 0x2d12b34a7cb8aea05d327ad8a21d554e13363d4c9a50dfe83d48e00fc58b69410eeba92cf8b41a8622a4a97cd2798806fa0482b482e68be624fba86f31714924518a786275cb39a2947de2127140c36a7791966379030ff5c05f8cd22d6a5816eb878415d2f1324fa4f8f225c59ad74160f81a589bc9f0543eb8eba48a23d0c4a06ef3e2f4852c5d79a44714da693efb5a94e361352e4966a406b6a731bfc8a1a8afb3c38fe8612e2909e4f5ac14250dfe6f23d739bef1675cea6f7973836a5acd2ff349144a44830298dacd1f4de42734346214d38028d8cd37a583796e72ce4ca8ebe54eddc6293cc152dc946cb784dce65f27c952d40c167a02cd9bc3afd74852c43b82899a1e709b931cda7c8aaec86ef2ea3a834362524b1527786e29f32a737d92a3f81ee90bf6be3cbde6f6b29c3e832bd49e621bbfc13c9dedd414dd4b4e359f7354a0a750d605c5950f649ac24b8b70d674a2553e4b31a72c4380c598c6a77d93e3956af))))))
(br 166
(pk 9 17 0xa2510b4836f81d3d099c8e0b53d35bf2a36da5e4205ad2f4754c843c3adb9c7d48cd34df958602af93de69a211bae16b0e840b897ceab53d34962288674c236c1af31eb568e9290c35f0f108281c740d4fcbc2fad889e6c4bc7f8376ce8eb869aa40c035c66103b1b069641466841db7c16046661e34f3a01a108ccda78e1df09f6a75ce218d29e6de654269ed020072d49814f18a8dd02f32549d1539538a756b7e6a19f4f714e84f814d73c11fe42331697d9f81788ddb6759781f9da9a326b03d91246a3eb539d76cbcf39d633d9510cca2319cead1bdd5579da4ce388ba7bb686741687e8bfcbbbe6a7f853b288863ec21d987e8ab4c22490edb49fba1e5e062d68c138a07250559c8424f4626ba2bf65e03f3bc7e8b2f827637d29bce1a76dc60d35a1e5e6e1e7983c926b6f3bc7617f8a1deba6b0c582b5ad22c6b5a8b5bcc5be07e2cd9ed785ce03a2619a0ad098dc0e3b06acf6c45b9eace371df8469434159f2f7f92574f5530eb06eda19af9ce80a9a7b8ef5d099999cf4eb1ec30384a813dd241f40ace7ba6cf67101aa7b76e8a98d)
(br 178
(pk 8 14 0x67cb55491d2fe39147be4cc20b3926e1e205ce7b916a7ea1ee15480a34103afeb459b7cdf37c3dcd5e1932cc7640b8e2598b9d7661159f1d321466df5d228966a1e8b420ca2e978b70540fcc5ef16d66148be3dad3cd01dfa33a64662ffbe937e8e3a14cd107987afe598c78e65caa38a711efeebbbde59bf4de68df2cc212cc0fd718a4c00d34b3378c41fc70380ead9547ea3b6b0490b5adb5f8dc76529919fbc5221dd4d624cd9907d9)
(br 184
(pk 9 18 0x1eb739de67278ad37afd2548d5be738b4070c019bd5a6727b58bac25d10c673b5adf1b4101bead4e7d91ab4f61f87b3da9ce71ce9fcd05b37a989d4740aebe62b756672ce3424da9f44b5df1c1683dbebae70590f739bcef095f9878e1881c9606596b665baa9bd7797849e9bf2a408c4f78e36c96df168ee126d83ac29f55cbc0c2796b6cf4db0f27e0c32b416988b3867d03805d5a5acfdbe2cc0318aeac4ce5681c632a9e3a9e989f47ac00565547bd9e8eebab233aa85c3bc04b3e3b58e385c776580c7599ee90d749f97b773a7a27a1ab36db2eb413ce9aa0975eb3d2e82f978b6c29afa739c671e5d1dc149b042d6d9f5d051378f6ad2b025db54f3d07d90f4be5b9c5d47607b2f39cf525d76cc4ba779ad9f1cebeea36d4fc719b8cf669664d078d4213f2f27d35c737818f9b7814de079b7e26f05f0ca487f1c4b73cd0320929a68598c4069e336b47)
(pk 7 13 0x4d93ad37893ad65e4f9bce3ab535766fcb6b308598e76f5f87c0f843eb70262bbb9d65a072f71de23b84aea69dec29fad030339d2cc0ea7e352af787cfa0b93753dd4fbdfb2c213d35d41c5980e1bc4f1c770fbef3781c6abfcbc71cb312d7e619a0600c741e4ff1c955fc4b076b47d3))))))))))
(br 127
(br 163
(br 99
(br 82
(pk 8 18 0x125e1d346216925feeb9d9560c35c638233535cfb943dccc631b457f7fc8c1626344d71d1168c18b5986467935c06af23b8c94be8e2a472a9ae76261dab7ad2367f8c94be8b7b58877de20d10d903e76518c4ed7b8f07b6a8c7d1857c5a272d5a4d6959a174eb0a469a350a791a577cbe3ad646afdd72711fd9456c4f24948d44d82bde29cfa37447f30af87f16d23795463343000aa3ca375c0bdbab80c95d0bc4e0b2b032e16afdd7790c657b953e8e82b0aa3221d7273a1efe54ec217abc358ed13c9274f695544aaa32ad3df651dc8dffb49073dbfdfcb0fbc9ed288c37291906bf12556e5455e418a37241caaff7cf23b960a7b96fd569afd967444c3ef399aee2357)
(br 170
(pk 8 15 0x1d79e8d4b83a82b227e8d08cd6d26b1692198748c9767ed31be730043a17ae8ae54da9192b9e828794742315b07968ea7125354b064ed251b16fb876ac534762c5b3efb371a6d4a83ca73d0d0abacd68d439a118759f52b962a95681cb18f1ab135b6d852cf8470d2300146f9f2887b66b3686bf580752b692afb3eb5e58adb72347a23c2eb055fbcb039b5d611aff95b64aafe25596ab72d006468fe411828558383293a319237d94bd60ac551a01aeb4346ed8dd111c157e3a28e0cd5ae235e007f9f59980ceaaf90ef3abe1b2d482e6d268a23f999eb65c37da906b6f38db4bd79eaf4d116d8d4a91ea3)
(br 49
(br 112
(pk 8 20 0x3deab1d7d8722d790b4faf2fb3b87f138ef7fa489d6a5ed87190fb9eca8c054d8e135b33631b954c2f26c83cf39a1e518872e792210ef2ab9f321b791c233cb47f290507f0bfd83fa3a18d5f71908bcf2f8fe87323a3581927205be61223b2b963ea19cdf6312f8fe144d78b7d437d8b4b5116d184bea2fb3ef7c7fc646336225ce846a8c3fe7a9c23aa3779546fb4305c58d6c598e863f83b5d707d7d9ae79cccb61431ff1918e518a23a4382c604bedf97097371d47691f29987cfaa1d188b595eff21fc623a0597619904eeb8ecb863c089c463175348c5aeb9118cadda0dbca93cb7c353a8644e61cc768bdef2ff11a53)
(pk 8 16 0x7db4695ff0c45a37db3fc2a1d78976b0757ef2d1bec2f27526d6d94ae3499198b0e9cc9a63cab5b8c7f6da461ad34dda41ff71a678a59e0a3b44448f7982e0a220730a09f423dc6ebba020b9482d109558ad8cc2f39f51da0039e6e0dd620bb8fccce51e584866b71d11fef25aebbcd7f719d4ab3e3ecfad661168c456db00f15d167b1c2335945f4d7c1c8c615f8740f4467a7e13c04d79ebf17cd7946d341b3e9bacedecb6384373d9e79873b5420c744189bce07069eb1dc8082ea5e9ae3b916ba330e0f0bd343bfec8b308e93db7f3328e110c597be343273483c0fcb6abf9dff60a24b06126b723da72cd29707861a716bf273bfed4a56a3))
(br 192
(pk 9 18 0x265f6a50dce98452374371965f40e3ac174c8ac4685cdc8dd3cf12a5f291b34a7e48d3748de779cf1b77cf72f800332919b4284e6b21dacd132e3270bde5f69190dad4fbd84ad996d34d71a2b368d6fb46b8d26462af9c6b6222e4fdc8f1105371d7e6640ebedc6a535f163185e4e0f52c0a84416d34d7f692223adf622db1a0a2b0ab6b49919f692102b9e232a7d0f1e5b16e782c046783d34dd62cc811e224f8b48d34d6a5a5f94950a38355111c2cada13556a520d815405f6335df651385ae4619e0a7ee5faa05e0f274a79480afe0a7ee70cca385155a346ea71a8fe3ad8ccac54831b7d15d5075564721cdb310eb382da44685cdc756421c6b63fb4c28741d0b0647735a4bca322b1cbff3c6c60b6c2faf286459e4e910ebca88fb8ca924623bfc47aa0b94d4e11f3c754e16f2235717f65d18bf4de308d7f05fec1417eb723dc6cb0d9f82e0abf8bfe305fb52470472d458fefb4324df85aa52f88a194bec171918b52aad750e555ea3)
(br 38
(pk 9 17 0x1d513ee082bcd78ebbcb3ea5274bb8cbe730b52330a96e8433ef5df64e2ebdcfb2316b5ad729e46f8dc130bdef38c84b9b7bcdcc388779ca318779bf144dc43bcccab803b728d5d9456f35f8ef0567d77eea306de0ca7fc3acf79bfe346e5582a8d793267fa50aa463ac2f6936d32a445872fd452eaa2211c3136fc74452e25dad740d7db4a673e3728744e43520a2b1a73f7982fda554b51f9c3d6c1948dffa885274e635e88d8df6c5fd485af34867c69f40ef2d2d6862b97145557f6b0356b345d3ac47c68ac2f1187d7d8febfe7a9ca2a9d30bc8119d5fbca5ca7c234c4497f27411bde4bf961b9174d6372e2d6d82d131c6a3fa08eafd3355a6b380b07689763a08e86ef3335506a23ae0b29117e46f2eff69dc8136f549cb54e638fe8b1d0877d379eae68c09d36bda3e37afec14568662c2f52950a9ca8eb172ecf9b5f6ba5d8d4357a8eed)
(br 203
(br 27
(pk 8 19 0x29d5ca8c1cf27dab9ae236ad466d945723b2bc85baff94831b22c7f24b067991a915c6ceb8dab9e1b03b28fb37519ae0fe277b493e9175443bce783b41d1fe35f691a7b41aa314709eeb918f28d81d275291f90c26c5b9047f0a755e73d5f19248eb9d0dcfb889b0a5a66eb93ee239e4e91dfb7c147aaa2a1d61371adbce51b4fb82274ef3eb0a3868df50e5c45f62ab7d04e817ed44377dcf579905258a0291828b4ab06afe875e1ad624907b0e3fa1b4875bef29b6e3729a3358d683183b3955e5a70ab0ed2868e1adfea5492ae4675df6bfc683791b463f89d4998923f9dea5f64716d47e7)
(pk 8 14 0x41a2aacacf16dc0f44a207a8c87053038dae125c29832d371a51cf74967c5fd4b6dd7e43a7d2b86cdc43bfc8f9f5462c31b18eaedb03414577ac74d68f443aa282224febc3b88b3dd4a3a8fe7190dc52b515c96d98e223dc6e0cfdef554b3c6b25f64e2e9ac8eff06af19b28722211a5cd636aa3047f6db8d05033119aed66b63a4cc381a2b6d82e0c33229323f31aca4569dadb015d647329f68f6761d5183ad875247546973fe76e900e74537e61867f944d73330e67b4dbf94fba8e37ce1e111cf18ca4172842bebf2ca58aa22a8017acbd9ba3bfc36ca9715829e7deff5799))
(pk 7 14 0x1d6cf3061186d4ff9560aa2bfa1d79e3edbb6dd605b5434b9ac55afe0b3d894a529748d1a0b0112f1a55b6e503a41f5c67c68dc835fcd77fc8dac20e551af3f61b7f8d34bc68df3d499811d1a69acc390732288d96baebfe0c30e75c7741b583d9e7b5a0f0723470338d30e86a45a310663b0d7f05fb4a91ea3)))))))
(br 124
(br 112
(pk 8 17 0x948e249291c579e42066fb3a73ba2b033c6458cd5758b7788ca9a4818eb37bdd39fba4c264920462758c98e5a1b7903b769fc446216588c71d169bda48c52fd5f1ba0bcb83dccddecfd4a3a19ffbd217a94c71129c7b99bbc952ea43c6b3658b41067444468416c91fcd69c2331c4420090222f1415023a71b7916ddadee5ee844d2337893b3e10559e4eea232e560b9241111f890a3ca95604ecf98f9e5a08a4f505c14cc6224c66315c39e7b9d44463eb2bc753a57bdf3f19ff91c22debedb88d1ca506c159e4bc3a3522c46bf4c6974440ba89d2e989744e2d1890042d17632d2731c662202bc4e98e2233ba26ea5d04e5aba8b1fca56916ae871e5b24eddb2eda1032f24be778564bb7ce90374ef1117ce62dae9de52b7a72ed7c3)
(pk 9 17 0x1970225c9d9f028d44c25181921b4b8415af10e17d19d3bc5388d9e0346d9fe902f110e4a5fa308b3d4e165ee8ad67cba6ba989749b8c854edbd168e5e19ab5d20d9f16b168614eb756b7f3c2d6fb16d5cd1ab16dfd9f119348367c31cfbaea6a4090c66dabf8146bf511d8c29bb87812ae9079f6f8b52ba57f65cf156bda319a8afce2d165bddbe2d5fd5fab348def7eea09743c4674d29a1290b8c1767f94189686bf195316ba850b66eee5ff86fe20c5a29d96f0e132d1628b77fac3b52fcda6103b92fddc0dd6c13f90406375f02692fc7716c418b78efe6d46e791a791d68b00165b4dfc16e2e54464ff60ad57fd85cab3edb407a4273eddf9412f3501e92d1afefeca813a349d2483cc3b29049d53251023341d31bf619925d534cb27d32a04fec6638816f083c23fb272ed4370603de20b253eefeca1e10bbfb2b4bc505b4ebdf56138395177888e84a9a0b19a4c743a256ee6dfbd26d0c4d4368d9f07e2d247f198da0f15a4a180f061fd4415257e04a47c305d2be1f298d1a9d05599d03b46b3658620aa8a9cc7058e837a7ce5153b77bb656ce2481de49cd286938386cba9))
(br 109
(br 189
(br 97
(pk 6 11 0xa3c4247bfbcca3dde2d0ad33b6eea55044c8cdfe92775d6b352fe74bcd2f436d806f279317191e59e66458dbc8d80d08b6997667757847820aca334cb69382d2f6e353dfd0d5b)
(pk 9 16 0x2644aaf2123891da95b3bcb145bb65d248b5479d5f88324d4e5b20124eac5b6a3b99c4e49ab54e56a4cce950ce86a735916ba3cab54e7bc8c8bb50f5f368035f7154782da1f5c8b5ec60f79cf76d9c092abf75d06f35fc86f3168797e37f5c90a7697856531bb68b63f9d36cc65d792632c22d246e28b502db378f308bfeaf2cb66511d7f693385144ae6179a741147e322c6810ffd716bdfd76a36ab7d4139fcae46a648e741bcdb906d23a3369abefe5132c34cf63923f877f6755451d5e67076ce91ca8d6158cd4793afc0cfca9e65a6afbf8f2ba77ab4d75153998c39d40d451c81af3396cd59c54e5b13093a463f8f3328db52b616deaa3b4d5f7f08bd34ca35c624d551471035506bcce35ab54e1dc9e57d632de49d1aaf2aabd16238cdc6af3a1f9e01d55d54729169365e32aaa23353c367e4209d751c77a4c4eff866b5748c357e657238b4e83b8b648199dd1c5b236b058ed88e118c12a38928eecd0cee4f2abf8232eb9e3be8ae1332ab8c630ded25e7a4a5e8083c3bdd43e467e85c6458d6271d2551036bcce23))
(br 108
(pk 7 14 0x8eaf2b9c6d2a73ac6a5bb5074dcbe10a8aa9b987475d3a6748c18ba3c5ca28f14ceaf168c217cddae45a9e476a56c4e1e0aa58da89cd7caf78d7af8d2b734d22ac0a4634e2d6c5c6cfafeff5f9d25025813a0b3ac0b56c1630355a60b794127ca7faba9)
(br 180
(pk 7 14 0xa2aad392bb1a0a9f3d37d68d11d1a9aaf692b8573a69a8bcabda6d455698cd6a6ecb0349f3c3735d05965769eb9f2f85b539ae79205969aaf19e79ae4e4051a6b79bced37fabceca91a335cb8cd74981aa2f20ef8402a7f9b4f08cf3c9d45bbaba9)
(br 207
(pk 9 17 0x376bb4d5a018755a56fa85790674c9d139ae930f081612f8d7cbaafc06af08f55af3419eed49a462bdb668e86ee806d48b568d474dbd43fb2c061348d261d06713219395bbb5278b3b319674adb688cb4a48d3acad825e0799a70ce953bcda528dad0d623204ad9974e4db5b3ab4575382ab4a64726270ce793893a4ca74d4983ed584aaaf1ab4d449f81eed2895d088eff65210f05ea3192bba04946f0dda6505b3a02a45fc5a85026d20afcb92167d7f7985cd6c6d03cc2bfb3e2d82bf28a080def333c994af7219b772395d461da17bb446742c90e5a4c079d4d055fc754fc751d6c6a825e664c9d6426d29ca1d5b72699d1e888dca32a92fd51bd7b5f5629cce16b3e418d4d6953695b15aaf34d97e79256cddd9f7f878d270a9cb25142d3f59dea512b6d3138cb2be5107ceb9785675f8cc7bfcabeedd27548ba0aaebf0ce5344da56c4e27b20466db74a45a0cf8cb16bf23aeb3e84385e7016dab901bde2f78b8128bcbde663fd65054e17bb4e874714eb6b088f3f)
(br 216
(pk 8 16 0x2aaff9e5f7bc0a3337b33dd4fa3beccb3935bd8c59e67ab7d9d5473a85bcf57083d43395d7fcf3a9a6bab4bf5e08bcff5a4b28b66b08c32c9cea899f7adff9eea6b5707a683ad1f2c6605b77a4a683d1dc60551afcf339e1c789d9e79ae614d5693ca9683c5d4d46e2a9a93e797def5383be359f829d63a67a2665fcb4d63b9de384b967c58cefd35175e558b3681d65c9cf3bd04935a03d979fa6079d6cb411a9df44ce8e5fcd23703c274d48f193bc9545490b3e10996173e331dceb12c685acfba8e94828811be793cae51bdab56a3722da6272fafdd432c3b4c5f159f056a2a9673cc4e81af55f7bdaf5e16949726d3365906cfa4cef5a823714beea2d906d6afab)
(pk 8 16 0x1fc352b378a8f035cbde3197951f3291b16f7879b855b399bf95c0c9e6b301523370cd2341f9caea756b886b62aa9e4ad4eb7f8d42845d9caf9188ed380fac3a1f3d9542d9a80c4769abc77d54719b8d5e6741a888357568da3134c4cae1d69f8a8ab7d6a78573c01c09847455cf7bccc5663fabd453dab8cee3d23118162954367d1eab5de4ad89c5922c6a0507c91fce899792ab4cae274dddcf2d35795d1f3e11d34d6b179b4b8c161d65f91ae3741af33e786321eeb9b8e819b2c0d1792b98cbae6d20524dbab4f6748100e67c5b19064636bd421a2a3cda2b9ac2093e2c664775e541e74ad88c138fa3f99d046b9a64e56d6b6a72ba013d6d215e65a5feda0b1ecd1d455e67d59962ab4d07aee0f30e754e7905dae7f3cb6ed))))))
(br 164
(br 166
(pk 7 13 0x4aa20dc6cb51a19eea1a56681b9b6b56a18ce43035f3a1c2a37251083cd783db48d2b94ea82dbee759df446c5b6fab4f7ba2b77d45d429caa1cd47293de0dcd47456ba864a1586b35953ad0e690ca4dec6b7f8ae5467b065302a9ad4ed59219f02742ed11b814aaf81ad3f55373a594aef8a436591bacfb67f0b)
(pk 9 16 0xba3d9b2f3dd6557f1eb1bbce956783ccf670f0ead65e0dd5b46e95359d574ba6d4ae7cc9d134564241ed8ccdb0ceacf59c420f49df196b3a02f6638655ace6cfa185671754d0bd23db0be3a6eb38746f72bbe0189533ae72c3b0a8451fb3cf1db3dda59dce64b610e54b291b5886c29a33995fd0c87e6474d9936806cf91cda58a2b919082cb4a4293a7d0ccea3ad6532bab11d7fdb0d63aba2e73dd654b66d4302d1dcb72a0b4f72fcaa18cce6451dfe64db24a475db0eb153f719b5829d43df2ceb3d48d191d25ae542eae5149b46d3999c054399404da9182e33f9886520af31b55993ac16e6d55ac746b1a38cdca5e7ba9474eb79c3ad6ee34caa8ac2d2dbcc7562679226e2a77b3e8ed06dcb2fa6bddb6075235ca8d69181005641606681e0abe4d36a468debe610faca8e3860b829de0b7d65664db27283cd62e333338269fc2c7563b686845d4948cc38cc3eae8ecc9b82cd6861e0566d61cce1ac165b1d039b90a1f51b7545571b1db6128cfe92f39f55b33829ac4cdd6da49ac58adb7d9185bb59d88b415c72a87345506f541a420bdb2ac2b5bd9587f19bd6adaa67c1a3d1))
(br 169
(br 94
(pk 9 17 0x56e0d6a65aaaac61c63942cf9e5adf1472da433f7be0dc567c9bd881ee17069b44c1a6f9bb18df69bc3e0d4534693a63b06dfebecc1b9cd8e5ad9c510b7630f7ad138d3c19062d13bea5649bebb4ad2ff7ac6f344e2207fc64eb49df3cb9907836f6560333a1822da032acd1f463231c775a62b3c4ad808dfb35fd34bf81826a9bcab400114dc618a198c672b1d67d435d9adef07b601e542f6d858ac730e817ac3749bada83472edb25741e7689060997dd4270bc31d279f67b6e6d99e31b1d25967d7bc6c1fcd86f9e4e5b03ced50c7b54ab2deb110ef95079b5349c7ae05a3756583c44ef99904f2a1f532cf22510d98e7d5167a1555f1972119e932ed311dd28b4dde38a7479f66459e0e98e93a2361b24cfa63d180875750eabdf2e51496fb3c3ad379ca0bca23be3ecc46cb6d57)
(pk 8 17 0x1fe369546a18422d338b50af10290f3344cdb6264741cfadb18c1b52e4302eb6a86778467d1d4a96a3b3347286d918e8bf959b4ce9506ea2778acce67c8559769b2ceb3c53b48d2f775b8c6e661833bc4ef73e9995bfcce9504e951d0ea6d12f9997f513bcfa3a0b64f2b96640137b9d3ecbdd1dcab13a4677851872eea377553cbbc82bde716990223659d6785edc5658cce99e4efada1dcfacf658ca0b2eff199d2fcaabc9))
(br 94
(br 179
(pk 8 15 0xcf963808b57e28b0e077bcdf16e785fe53ab2f3210383ad78865d507e533aea999cc9080e72f3eaf02c66448454fc4865c05de66c5255338a3fff70e1214bbec692338111abdd316ff4a8ae176e7f8cbaf2a56e4a1afe3d701c1b582b6a8dfb351809befeeb5189c2d20ff7596c2a3775718c5a46ebc05970366f2ecb2cf9f5444114967bafafccc9beeb86f24b3b4c1461871b81b2416f627918a0d7e79e48816336f6a8f79155e42c66af78f67e2c569bbbe3b13881ffc3b896c596ec427673dc1a5fd5ef76ae9695af3719e1dc5a318b4ede0cce3ebc8931baaf225e9978abf3c406abde3c4dc93d64c62cabaa337bdf65c1319924d79e67bc9c5a6443ceacf72d05c638de02dbebeb066f5c905c4eba5aaf71412f7154afb180c0bc4a25d19f9fee23576d)
(pk 8 15 0xa20ded72846bc13a2cfa659a6a28b1b9f4637b15785a2d5f8cc9d755a7d92bf846bcacce030558ee6abb25d7156f319cd0c4662acfa923165975fc4f673350cee19591b58169bb2c30e9becd8f457f0dd96ca0310149f667d65b280ece4975c2dbf8ce970a3faef94cc3bafb34d01a7e658d8b159f39987ca03123639f54462df4dc4e26b1d94c41527857d996ea85da2759c0c1b93ae8d56792cb458170d424e5bc46eecc9cd693aae39518f99901ce58b633ba0467d18b5b3e01a4dd973bc1c8bd8b2adc978ca7f493e8cc46da2f66fb5b3e922702749df36ca37159f2008ab023922f3b149e581abaeff91b5f59557))
(pk 8 15 0x4e6a0d72ed25581a159b49cb4a55c918a26f4e2b9399a2c65e52bab4672bc75a5d6abb1a36990ab1dede27874b96f930e5582f3e267463314ce2aeda26433df1b4b95d5ae215cd4672b7ab6b0cc337f9b054bbca93a28b2e9d5acaf3b4de42ba69de07a70aed60682bfc466a26596ae32d572b4c6778705290415db3eb832a3dd55e055e7469a6456662d89b8ad7ed3ca0bc1715d797ecb15aa6a3d5c9e541d7ab338d8919b9874cb2cdb941c56d3bd56371ad94e21d3585cb9235d4b8e8ccab359d4e23acfa90acd72a4b54246b71bca61deab3305d1577d)))))))
(br 166
(br 202
(br 161
(pk 9 20 0x2373de77a52a8de66b6d9ae1efeb6dbba0bce6b33c23495760db211b05b4e3d9a8cd72d2a8716fbf6a9ae0761234a57ee320c07b7c0cc26b8d7bfd9a8e1800082d8b7ebccee1f6b719487ee13470557cf08db84678b2f1e94321ab8ece365535197e6b6bca83fbc7ec9ac05f39eefd68c6ee361fcaa043cae52239a4d929aae7b88d3236a900e78c63d0d8981bd182614ff6b8a1f2ac21b4ab5efc3bc15e9c52a0f0bf0a72adb0f09b09ae038f4d771e55fc0643fe1d1f3ed415446c23843ff3806367103879e345aa9c2098fe714a9a837c629788b42305d21c2acc171287feda8e0fd8ae35d834179a106d0b8803e27a035086c347f6db0f297b88e3af0252ca3ba8cc28c8459ae3bfb29650689f186ba15460b86d0fca8d0c803e22a3458d89909a4841bc63fa38dbc2428a33dce3cd7051d81de6788763fbc91c4dbe4a7518ae0ec7e2ba14151e2002f34aa2c0e3b1306fac5fdf751909b44540e6d29865735cedfee03ffb3d22d7fd18d3f6695703b068e71916571b06bcc3b6f96e364755a8c46546ca303881294a8c37b187f24a8d2a6b4d887fe29f884f4da36a04f5055e7fda1a7ec7e1fcf7715763b6d987ebffee08ab589bdd1c69d)
(br 167
(pk 9 17 0xb3d30dc2574ed14b6f8ce28e285ea37530c681f75719da6df470980cc54564ff2fcf36da461159eb6f8cae30b4d9e36b5e37f4b432f71df11b82a6c8e5b837979e9091fde1db7c12a680dfba35c6468373c12f6d6c80caf51a2cd71063bec8ce6b909eb2f19adb65738de7358d6175471bfb743182cae79b091c8b3a9067e902067a8b30d464ed12f6546bd6d7861670f86bf9ac0376cda86430f11dafd6ba1b414a595ae65691bf7b0efa86762a3b23a326506f186f69b34fd6a125f13d9c47dd5c521b2d467603309c6f31d9b1f6227eb73286706f846d8ab5e34151b637d8e937c3e0b4127ef2ea8b78446746b2d46a3a9aca77a184613f25096461f6bbf708d70a0bc8eb5b8d1db207d1d0c84426143050bd5c06b3d0f6456f4a438cde954c14174331686ae610cba5ebe33a9ae3afee612fb8b0f66a395)
(pk 9 16 0x3d9e54665edb0f49650567b8cae7442473f70c1b8f6cd69f92897a6915546d70d4bfa487d0c14ecbe0fd4621e5e029b7bcbdbb997b6cf43f4d56ced2a2dcfb546f0e1efd1a882a950fcec631fdf678cbc21f495feca5b61e75b1f08feabc904fb16a6acbf169252650bff77841c4150ed19291bd833e3cca646465ff6db292538d57cd4c552ce91dd5719640e3b436cb6ee90c76dbcbf167f1e8846bbb7fc795b4103c236c9487edb2cd51f3a3a87d1adb25214307c3f018ea4b2878283efdd9e4ab84131d149ff29d51b0fb1b51aee10ac915746756e686f7be3a1f37d6e01537eefe471f855fbbfb648f9e3751b5efc712fbf437ce21f7e1308e20af9fed2ac1bf57eaa080b2b9dff63f8454ef3eff6b24ab6cfdc82a7a1359c1f6ac19b07ac3f6c1aa8d2a5711af2d90f253238287a8e86793ce0d423d2d9c44754036231cff73fad4f5b20f0210ff388d6760cdb041dd4e8065195d0f60c1193aa008650f4d60d0d4014fdbebe3fad45f80d7d6a2fbf4ed51eb1b4c60d0948e183f5ff706edaa336d761)))
(br 197
(br 175
(pk 8 14 0x3c96c44f7219e88c5239b64a4ecb20315cd81f3b755a80d341ea307c8c80cf454e1b6cf4f7cbc54eeb2f0f8464ee56cece29515b11fdef9c56f81c37bcaa94f14527fc59e1038daa8233fd4cf2aa795511c93a1eaa35663b24888eb2caa97991d978d9250f6bccb2e31519d8dbcef8cef247138971541b28289d2406f3d51b0f887d227bf1e71348cf54820e371bf62cbc2f23f83fa49d16e4188eaabe788d1f99f54850cde362550d5a3fb3eeba90ed44668258d2cb1565ed943238dd46d7)
(br 167
(pk 8 17 0x62ada57229d68b11637c5b36f3aba6b29de33ca8a9ba929e778567f20a75b29d0ae4715cb5160aca822288aaf2a329d95ff46d0f99628c14615d16360d3af421bdfd18c3adb19d8a9d686524a79c6dc08cec6dc7367bdfd9ad71776d0c8b116710fc635706bb7b86cf103a61f9d37d9ebb09f8fcef9c9422dfab38efce7167c10574527e8b7e8fdbb761c245ace77ce5e012747edf1b1dfc4ef0d9eb3fba8654c3148c85e82758ee8e08cd4cef0db91424f47a62c3cbd2a36897f504761f1d56b4dd44a2ecc53d130c154a7e8eab77e9db4e5d925468f491d0cef5d7bdba9745e8b5706cd765d1ab302716bf9ebc4e8ec69d9862b87e3a872aa6a3)
(br 161
(pk 7 12 0x1e46c467149784ada0465d93591c67003ff7f3fd8b3f9c7f2caacabf5c46d16c15b25a9a0acf84acb2a3588acaa158d5ffec7d89a3dae787f02cdb12d1bcf716b8241dfd948c65411623df1d8179fc9faed818269434d678d87cef057a67caa0fd8495ed6a3)
(pk 9 19 0xf30ee0d1bb6cf6c95c2ef7b42523c1b3cd681cbc8abc82415351a5775a8c08a96d1546e23f97c7a657ffd8de41fb5f0a5aa0865b5415d359dab7ec5dfba8e68a9ed87b50cd63c388285671da3b60af46b19c8ad5871ad22ad4deaa8e0a3cbd41bb1e445bc286f29f9af7b504ee5e0ea3915034eb68c3b0cbe25a8f06069cbceb6a7e7ee3b410e95b074ada0fd9d6b7418f3adc056dcbd753f4f6f664535bece9bc32f4fdfa9ed76bd99d35da9697ccbd1a6b20c2d697ffd8ab7f8395fdfe9b1a20abb2b069a91b2fbb7deccbd232d4adfd95fc39bc01fd38b5db52395b35fdb2f2ba2bdcf316f8abe4ca4a6d23645ba8ce08c76ca1f6b07a47aa74ef410fabe7a1b6c2d8ad5d96619dedb0370615cee786286b51fe080b7cefe12476b2b9d6dbf39789eff4759e7ba54c19e61fba8ded8ce3f4063725d47fd99ad70759fc82316a6034091f067b8477a3cbd11a95750c5b5705754d652e96a77ae8e800bf45bd9f29020ee7b16ab66a08e9d9ba87c071076a1320548ab46251190f915a9e0e190d5f66a373))))
(br 167
(br 179
(br 181
(pk 6 11 0x791f8e10fd2a73f2df3ad16f7a3836a1b2ddfeb5c761b6fe7161a5404f64e6df86475fd166b986a3)
(br 64
(pk 7 17 0x671d8ce16455e4c22ed4719f15f5aeaa3651072f547a47ef9cff45b8abb32f5463f8d6d0f7badebc9a6a319d49064204884830ee34daff7a216b91fae0a47c4e457ad2257991a4556e5e47a98163ad74ba1f07aa627698d7a20f147a05909191c3b147cf58d89486072f4542d77d8a6d876c6d3891ca8cda4523aebf47f91fcfe136f2119f626f18b7eab1e92ac52ac7fe8b57)
(br 51
(pk 8 17 0xd8ecde0db631c3026f4fc76827148b2a0193f791dda9ceec3cfe1e6c4e2ded5f3cecadf1d6ca8e19fab829b51501e5e2ef148e1f3aedb518fcf23b65e21c0ca0438a2a254a89fcebf3ce4759e0bc8fc79615f1fdd3f65791519566cd73859e5f238d997aada7c39a5c56f697d3d89cc2d2ff386d610189fc41f1ebde6bf5d978a513bda9a103e03715489b1e280c4fde584765b45bb1ec6458f2c21c4d8ef8adf1c221bc91ea34593f3c8ecde3ade64713f791d9288a8eb238ceacf6db26d29c1561c3bca356d96d290a3690d97648a1da9a8eee28ce2b7c70bce4fc1afb3fa6f79398eeecca3ad951c359b7ce6bbce5e3b18b369d91caf518fd19)
(pk 8 15 0x5df9c2f2bdec55a66f238266f61791d81f84ce2df2fb3d979b5af5181a6af74eb4a8e1476f0251ff9da6611dfbc0f984bffa2a3d8aca3f6fb5c6d22c794734de5c51d96cc8bc54f245471e04e5e4a16bae8fb6d936b0e5259c76385a5a6f247ca1eb6b29ae6123afea38a30db8dadb62a6b2fb7c2cc2d7292b8b66dc179dc559c761fe2aba0a6d36d5f2f03f6ca0b686d4b2f2bd4611bfb026f6f994761299de52be61d7b671ed90ef28a4da15e8251de2a6d05cbc8b0eb6d1b57f52b5a8e28c07ed3cbfde0587ec54c26f6f97daef23b167caf365ed257a8d19f7b))))
(br 123
(pk 7 14 0x42a27b28d3b1b22c1bf3bcab88b094ba2d9b37abb29de05339928db29bd35ad1c86ca16fade7c5ad44ecaae2b2b59ef20efeb5d57434779b080dc8d1d35673d22ad661436cb5ca4ea1f650a66ba188e559744ac5aed160a86ae1397d761fae9c6ef2ac8cab4bb6fbc55a2730c31c61f3b3bda72974150d5f66a3)
(pk 9 16 0x238ce56c7fb16d379576d2bbc426f2b84eb07ece8e3b0184a57cbf3dd46b8546cbe0415f6d1d84d8e10c2633acded518c5f2be7bc15c8e82a9189b6d853523798adb2be6b363877c35c6956ff213b37d022387a16f22565eae3b05365180c760dcf364da57238af94c3bc5d468bba11da63df4115378494bb714db519dace411837872f2bb08e751e981375dff38de032bbb5b784761a776ebbda0989bbe817314ea379d170c18d0cd8d708dc6acef0b3c59cc65759d836cb7e6c5e53df9c07fce0a7e1319d660c15709fbfbeec0aca02d5d179ef4bb081bb736787e2d9a7fb2b6cdac26d9acdb359b50eec1427e62ce3edf1fecbfdc810fc6843b26b29877679d836f967615f0b6b88633bcb8cc6bbd9d66b8282b4771be7db35c1a18c22be77ade4c287e133c8ad6af978a575b203d1b7468f3ceb08020bb3cab2900f2f36678c6a2f485d9b0b8bba522c2f5a915e2ab5d05571bee05436f54d4089d6e22dc53697e73469b6eca4ed67308f5021304ed5af0ea3fd)))
(br 177
(br 94
(pk 8 19 0x144d76f83a1f4175b3e6173c19ee22d54461757c3c4eea35e46031ded4561691b5d48f2f07f730789c4575dc575afeff18d567cebca081e75b42af3eb1c0add1d89cd766b08a26b8ee7cc2c58be405c62d1fcebc9c62d73450ef5f2fc1ed9979978ee0dd535ad9e176a0dbf9e860b4757567139ad06b6ea2236dab827cf08cdf40aecd704ceb6fe78464a1179e11a8f9750e89e086735d236787b863553f737c6de54bd021ecf5f2feb388f2f75614dfb)
(pk 9 18 0x2686bda8eb0bc808bff3bea9ad35be4ffa6f5d014cd8828cdfb26b27aa74450be77657f19d84ea9a1feeb4327526102fd66a50f86cbb2d79207ca55b01ead8d2b82671552b9144c0e3692d3119d4d7561358740fddb9eeaad30a6988094ec0bca6a96f9e5345a71cf0f7d8a117b1403d25ff768fc674341aa75e5357e2327fb086df4225ec2f26d9ac6d8703bb15bed2309546cedb10eb5f6c1245bcc12d7864a0d9fb2bfd8cd7610eb18cd7fb2b929870a7d8459befe6bb8c9437e9228eabe78aad322db30cd60c47ff5c8dd702dbfab3512b3d9867bdbf48c8c556b3f094635d9196beda1246ebb4ae8341706435122cde3a55164eab584479785a96e0c1fc74232fbae5103347f09ba81cc5bf5be27b5c52089056d541b5cab71916279b8387b28d0ef4d43219de9abfd9271fc3f1b52f3209c455bfb65e6e306c73d8c72ddc3f653bc3e1e52be9a5504e8bd26bb288b6551e32ed6fc6e7822afcde922d7f5111bafd837a47dae8de9252ad0dd55ea3))
(br 187
(br 169
(pk 8 16 0x1e7255540e5f09e0df6b55542b45a767306aaf3954dbf713df9ccf39aad17569813552ffd9b59062071bc190ce2fd95c4675341ef97864ded9eb54d60c45555708234d1f6366e2d12c9fda6698b7a23aca34fc0fe7b5093d9ee5ba88daa8983e0871fb50bd83eade13583f3aa3366f30048e2fb0637f068d08f2fa8ea9029a131e91dfa5587f09c3c18135b9c46d8a8ce23a35a7ed19c9f832a8c0fe5a6d5604690952b8ea305b6d598cf8338a3d36a527e7119c0e2327)
(pk 9 18 0x21aa308568dda7f4aba8f3da9567de6470eb67c5b83bb68b3c7dbe08e7f7e860f6cfe8d16f0dea5688d26987b28da8eb42b4fe0f7ea1b8b97826f7cead78aed54607e3e36764765edf714571e1c7ce2e2fec34fd95c1a07a988cea68593fb8a1f09e7df8a8de8bfb6cdecad0caee1b471508ce0b45bd95dd9f83cbdd451cbd5b3061d916590b3a3b6d0c872f54783a2ea5daed169cc4011fcbeeb9e3e0ac5a1e594d1eaa31de0eb419ff61e11db6cf0f6b67f163af5b183db4a95de8cea8c75c3cae6bcbc4f676ebf63e3075378f7538b3db69d310de7095af20722c4662cb3a136bcc7d8916420ef06d22d35a346e94afe70708ec5222c46ebd8a18bf02b548b1d8df9fec7969ab9b783473a1d8d902bb2ecec5b367e1b11fdb060780f835f8ab0acf2073849fb3fc1847a54a6943cbb27938ab8d9ad3d2dce2317a4d83efd38dda540ebd2f73d458ec3b79071e9b3aa6a327))
(br 212
(br 161
(pk 8 16 0x678d3557ee7aec811fcf72911cdaeea36d87e2fe1fa1a91b6d91cdbc190b5dc48b1ade57f469b5b6f3052ab150502e8c379ffd9e20b5185a7a3636a49eab8aef20f5fd2ad605814762a313038ed057aee4ae2fec697f95de955fe17d9cf36c75f915de27154c1e95fb0f8fe15795ae7be7155aefb3dbb42c01b0b5efcedb020c87d768e2cf67e3617228ded46a41c51c9f9afb65229a8c0e3d23ab310fc3a9559b8c8f51bb1c19d0c5767d9d87c6569916aa31951e871d2e28dca84a9685b7b9551c6fd9f6da657f917b39e57b5)
(br 165
(pk 8 15 0x1c5aa2ab093f5f0380f74f9c8ae287eda879786147dbc19ee0b185635230be3a0715d1420a057f8aabb428d153a5f38c68fef291fd82d5fde51a16c68a28f15476aef6d0e5e2fe86711fed5830aada3faece2f25fbfe5f519d8a8d5c455abfcad9dff67d9decae37f9d83bcbd232d89b744b2fd6135b770f0b5ddcd996e74ad951b9a2c191d9644502da95cd7761e95ea327e615fcf02d8a3d57eb0a8ed828db51fd8bacb2e32ad9fb4a1678bbf38282e45213ce45217588beb47cbc2dd7f470bc732b05d47831f)
(pk 9 17 0x2a31e8f28551e5f4417cb6765723bcaa300aff6cbb11ec7833a4d09b2f1d0b5a8e1b6db291e0dae4587f1c5765fcf08abb13582e0c359152321057a2abca1cbc0a9b519d81b5d5db34e23bb60aa8c510fd9e2ffe8da53d96bc08cf33e4ad55c0e529b5a1b6c60d2ad722d44b28daa692a654cff0c057aa515a1ab80a574313d9a8c7caaa525688f3a56a9e73636c33443c232595f039d6f22d69bf73c1b67f7fb66aa89b5d66c9b48e11cc797c3c185abb388be71866d019a236abf6236546b8dfe470e5e6bfa54f7ec7b3015655701fd904fed55ee28b4cd6c17409c555d88788e1d8e2e18ec40fb2bf8f5536c9b57451554754dd8ede0cea687477650ea39de13047fb3a7e9fb84f2f1c9e736cb73f7aa6dd11f08a419eaa3fb0b5dc631fffd90a176adcff34388be711b47db7e82aa30745f55430d7636dbd92fe10d57ec3cbf06d761)))
(br 161
(pk 8 14 0x210ce1eecbce339dfb40a955193f0bb4425bf64fceaec564690751850ad35d6f7e3849fa04611d8c6d6689efae07e4a3cee25bddc968dc6cfa541e79c2cb70a3fb27e13f1761f85fe9d5f8037fd7f0b7da1b28aa9f92b89fe6dae0967e0f099009e8da049ed76099c471bb790793f817886c13789dff73b51a90127f07a1b09e87edf409be12416dabd86dc567f166b811fec5467aa1f698eb458d8fc2fd7b6f6915028cc257c59ac4c619ec3fd0fecaf8b2135cabd3a23)
(br 169
(pk 8 18 0xa32afd0ce23c57468979bc7dde3ecf4af24e9b2fb495fceb692572bcbc474311df6de315a236d708e515d7ed33fd9d3f551b6c20628fcfb633bce89fbc2ad236032f47eea8fec9fc69647cfd3491fec1dfb09049d6bbb20937bee47b6405fadb213d202e378bd9ecc3cbc3c5f5d9dad850642b6c8792a1334d65e427e955b850260705bcfd879d388572b4a82869eace84c19fbb5ea03219eb57c78864bf9e8ce38c3ad37bcbd76730fddccbe860b779d13f77fbcaf9640e37f63e11962dfb5c5168d81fec38b02da7a6f038d97c6704cf37a6c6369ec8c81d7ffb07da2a2702f1fb37438c68bee28dfd9e8da71570bfab4f60779de555c5d99200ff636633d10d8cf44c6738d51bcbce88c6f5dba9ccd74acd)
(pk 8 15 0x22c7e542f8fe16d724b3e12c591d7fa8c6cb5d763a65e3aa8cec57ea145f21877b1b35baaed05f93b36ad70bf0da6a39a07c56134f6bb7a3f9021df21fcbd34745625053bda55d5a363b4d3495f66a3119be3cfbe1d9495cd7a8e4820555df6d6c31aabce361f87daead87f0fa35b2d2c59e95c3b0f714e282f48cae7bbe23cbc6f011d57e878f4de1f95c7f16ba000ad51f88cdef25bf14393d0ecd7378fc93b7e16b34bf1a5703ebe2682b8cae07558db5fb2b603b8d2f82c670a3a99d55bbafcbe1ff674fb2fe76d2571233b10ced3f5f87e5e3eed4aa399e906761536a331)))))))))
(br 169
(br 178
(br 156
(pk 7 16 0x1eace31bf406376ca47b604e63bde64dad266cbc3a9a1ee971efd4ea689e643df6c1df5cb8dc3a23cbc11bd62d1ba5c63234702fa66eb1c3f98eaa93753a5664f2e4984c24167b75f6acdfa8149f0bfb8663dfd7d939bc09bc79c46774d5b2f4ba4bd3a2357)
(br 161
(pk 9 22 0x1b9cc24aae34c9bd976408d7f2b6ca64ce37ab84d4704ef754deaed9b85b610f9b3cce19c2379c6cae9969813aa366e0b4f5b2269a6f86998cf59db633aa308f8ab2cdef0754329dc28f32b3d565b2848acdaa8c675fdfcde5fd359446eb3f95195195c3388d0a641eabb28ce85e62076664da666d8e365546f5b23383d245719de623426d07e674619c5ded35e3b3947a6d4c9999483a8dd7fa25cfd65abb06db03bd0266ef108f327eab9119c5cab88d836d048b4ae5fc94c9835fbd07b6f64e9a34d409bd8ef3ad9412e0d20d96ab8cdcaae3cf37824566f228f3213382a33aa4fc59d96d3573cde3d15bc54a2d22ae6502673cf3bc1e9a81922fe5c1e81114d0cf4bf1ab649d6f1cb51ecca8813291de611d978d553b4cb332adb0f37029bce1fbf02681369bacf6b9e1b364fd03bdceace23fb)
(pk 8 16 0xc5425e157d9b02a1b13af70182b60397b2aec8eda6cc8f745b078b4e80e065c0fea9acf0febb2bb2926a79a030ae569afbea0f83f67715457e03cfb514ee60f1eea7cbc691ada9cf4e8531dd236d3d62fe76ce030dee6539ee750ede0c528be717898c62ace231b18ecb0a65759de97c0faf995b69195def842694db1c6566da8f0699049edafe8bf10fb29923951dda757e997916fce29e981508d1ce2bf44a25cf4537e88d5ee42fbab2ee4cb855bce84716afccb7edacc9eb228979ed9ef551abab42bf8bd63aad0752356dd3bdeecca9149)))
(br 112
(br 167
(pk 8 19 0x47fb726f3e9be09fdedb31c52aeb63b90565fd42cb5b104e118ff53a1b9cfc151a32d73fac15cfd30b5fd12aa5e6da6cb04ffbefb91a3273ee79b88202af08c6f79f40fe584ea54b956bff781acf0a46bc79d2ff78c642fb1a656bfa7d69895409b00a8e9f49c7dcf2d838f29508d98a5cfe37f4fa971bfbd9eff11f9c1d37cc9dedb22a1845ea79da63bef67be8995c231933ef05cd9bc2f3ecb8ff3de2fd31a4db4cdfd61ebeae5759e9737a188d1c7eabb84cfda72f886b9f7bd6cb69f84b923b2cfa3c2478146a0e9805cb4f671035362feeb9414bfbc6fce6f3b979fa00a3cb23d6e0c63e2d8c5fd10bd6254bace23a71146ed23ab8446928c6b6d94a8ad754e372d80ff52e6ea3)
(pk 9 17 0x4aace7b8e836c36a867946b3a8ff385bca8b93eeb718dbd98b695fb6c638d373609bc4565c9bab33d7fb6424e22b869ccc72d04b6431c5bd1b004e6f5bdfd126ffecacc770e3f67bfe23c7afbc5bc40f80fe8e66fd027a6ecb32bfc564150a70d39c995cf3fc663f91df6231643a0e9b303f4a63cbc1df38935b9641516d68873ba2b16d320b0bc770f92a763a701df3d1975f003450bed7a8b3a08fe1f638147afbf5e5f9e6208e3e2375087c2ebfa970463775a70e87ac7cf3a929bf59e172cd31e7499deafd7ade11c50d4e230c01252d08cf65c4977a5deb78423c911cab0c9642dc32f0cbe5e0ef1bbd639c5f64f9f54a5046be49658f96477bd99bd87d8e824bbf5f6239e88c9522ae9eaa63ddab3d1187d9429fa9f6fd11a5c6cd6fece49d081019b317cb2826397557dbf41b3972f91df79e3f4fd05367598856dd58c4bd2e23d6e23cbe8be8f48300ec647c5f9e04e9bcfb2e1b426933bd43d1d0941f38f3c9a55d7ac3a6607a87e15cbdd04e877c3528ee1dde93a103b754af4db1a1de2ebd2288b739fa1369f67aba6d47d3124321151f4dbc47ef))
(br 124
(br 117
(pk 8 14 0x5292fbaf19a0ed117e5f965c68456be04cf62e3128d7e7d8cda31c87e026e1e9a2ac2f9b8c7010feb11967f1daa03ebe1e2b1d54d0aa6758eecb2ac24feb707fdf3633f71e15f39bbdd6ff7070c141b370505776559d656e5698c60fdfc477d2f568c6568af2f27f0ff45dbf54c25354af0e77828bba70db2f85eb5695ca91077d608373d1bbc8556716a546e560ff9e5fe32fd2ac6c7de7c9d2111ee82231a4cce369aafe8770f9de55b4e55f79e2ca020e6be51a3ad1b8fd0e5020f27e7315cd0f8c71d3af06d769c327)
(pk 8 14 0x1de3aea62129a0fdf3053af09ba94eb223f407866e4bab414d77e8cb2dcf3ac36233f9380abe9aea3d4ada812d53aefe1983f0c469983b3d88b51cb7c3a3f01866e1e21da0a75be71219141456bfdaf505a0b2a42bfcd6b8d32ae335cdf03c31e86d5a0afdb05764adfcd3cce216b96366fc62d5ec6e783af57f1193fd97f0f5ee1f1d3d930c8afb08091efd78f1085b7f71efc37d9b879b41d6d217e8628314e2be1c87cb53a831c48e3f856a7b5731ad9bf596842456f61e0c68cea09d62b3f4972dd7fa723822ad769bd4b9d063fdad86447db5cf54442ad5c95a17af81e5dfa368bfe241ad0bb8695dae7855419fd454e3bde88f4b87b2642ba4bd6a3904e222a3b69a33d5da0a9c3f4c67bb7b5db995e0cc72f))
(br 100
(br 184
(pk 8 15 0x79cc82d048e9548c4fd2a464575a86acea50f4b8f9b4fb1f6be710f36a5ce8c3909b6029f870597f35fbec071b6a1d5a8638397c6337399f7018d9799152afb3ab512654476e5ec86ff6be145571c6bf50d146db0586f0a829d48d6a778b76582f9d7d6a7783378c69deb5239bcafd956659e956e3433ce33297bfbb40178704392f057989ece98eb578834dc8d01dfa6e16e580faac6643c38ceb58aac64548db64255da9b66b5c92f3217db6cad0508d4a6c90cb9d97dc95f1f07b7764da996381e02c921b6c3e64234b9b401c97a7b0fb469792db65ec9d7d)
(pk 9 19 0x8d4a877eeb41fe69fa232391a5f98e16f7eb3b7e55fb96017bdd94cfea548f0dcf2703b96f50c0ac9c75e87cef49d932d0c2fa6ddbf63bf6655237d059c2fe9398e00c7f2dc09a348db62b1b67be799075e7cb46afe15357c1dcb3ee03246db21b5ead7265b20cbf46d987a5c4ca0a7efdad19d4d364d9fd238775f83fecbf0b6f6fce2df51ee2bc7ed2e493dd995cf276da4c7a430f72c9579a1c96d99e4e0040f3297368443e93231964e3a787065723b240e67a0a6fdecbe9e23a1d0189f8fe06fea4f6d24072330f3adf5d3d3bc4ff611fc574b27a92fb9188c82d0f3af113a69deb5952541158a118d097c34d5fcb47d91c3c171116de61ee3b1db7fd58ba1784a683447ed85afed0f7ebccbe078f82e220782e2223c0e75ecc868cef5431fa076f93cd1e2164765ae6e1b57e3732cb7955fccb1bece788a4c75b665a4bec168797d3654ab4305e3a9a4d9249fbd97dd3))
(br 94
(br 196
(pk 9 16 0x3ac7175937ad721f0befdc3b0d213ddbcb3e7818c3cf5046f01a0e5efb4ac31d0a28397c34a8ea478ad682dfd8487f79e647b3f3956032e16dbce03ad17f243e0cad45f3a6e1e1ecd72be74863b6a1fea0e6a27b3233becb6873419cacf4750c7aece3a2fee65adaf8f7731d419083cf61e5e59deb1b81e3fc31d38ede0dae7b316e4a3b95aa26f60a6ad02c1ed780ed98e60c414be0f6d25f72301b97dc64bbc3e3ac907a5cecc99ea260d9e97fd88dc8651970d78635f6d7091e3bdbec43ad08c5186cb050e30c8a1f3d05a0f06ef0e2a214d70716be0d2eb8618c6fb0d7c1eda3397be8d87d0f1e749a6b5c6e65230fa3e8d86c0635b4179eb57c3c62ac01ad9720b4cda371b11e5fef2ce82d31d1b8c5c05f407a4bc5a33b87c6907e2af11cfd87d9a38865c34b67f5d8cdf67d7173c74cb0266c3e3a7d416fb7b679bcc95ad325576331ff3c745d95b6f066727)
(br 92
(pk 0 0 0x0)
(br 190
(pk 7 14 0xde2fe697f9ff64d679b4eb3bdb6ff3384619a5442acb433a334aa46decf220764deb3ec286f6e2a0a7463223718720d7447978eb95f7a887a458300b96747709413aba9c54519733adfb111c189c29599c845162a735b9ebf7eda187adb4e63980cc6145bbde118b708f3f18c19675d67dce2da177b40a22416d07973b667cbc716d81d5ba542614f57c3bd4234dfb7d)
(pk 9 17 0x1b4cdb617fda69e8adb691fad964219d230fbb3db2ab1e3007a690e5bac53ec67eb5883a6bb9b41dea1700332864a8f1497bbfb9250cdc3c7f2558c95693342c56e0a3fe0dd64c52a4db66dc056e24d3200475a559f9e73255b0e4217ce0672ad620a6d5b8d8318e85b7fb35b135b82e0cec721f2d0d6dd68f0add670f95652f4baec610e5bcc822aed79d1905c5f60e157561c18cd70b15be0f2f755fa55f70e4deb7183476763fb32ac061fcf16edb1e9de2b436d829972bee28eb786ccdb7dc3087e15f7153f62ab77b9028268d02632ae1a71ad311c592ad60df67146ecbcbdb619d2efb3d52ab4842b1f436d9b7830ef339ea19671bb5df797af852bd16ab5b6e321ccbc470417c6efd8e5e1921b6eb532c738d74c1914be0f339194306cf16077bc1a5f6c141bb8a3bdbf62b3a0b2c676dcbd2a0012c530f325d6dfd9d7d))))
(pk 9 18 0x14af331cb8416f6632adfa7a0311f835fbef2f863383dcbc18f2f3d7da6a35de75902866328d59555682ceb27b5fade159de7bc67f7155bd98e8d5901865f677782cfb80cdffa3d4da758ed9342b1d3860d5ab15baac6e3628dd64eb71845565beb33063ae3a5d929d54b26f1e6f4318ffb383718b72f8691a3468c076a2c48a10cdeff8c3c039a31cbe3a17ff477ec63f5e87ae65f3f8eac4e383db6b81194bcb7559735dc625fcde8232b3fd7188f155fae3294ec931c53202e36becbec65e0b3de34b8d90f65e9a719ea697f06b1db7d1efbf827854fa37538fab90637d67a9e49599d0ca71bbde53c30f5c3b920cab67ecf7bb28d0231b97e118dd9ffb59f9391406a70e8fe0a919d6ba77befd8338bb59ba9b667cc7b8b50cf5043e075621e75b53be3407f604f7c6f71878b67798e5f4d60d3d8eb3d9798862b588da36b5ea758280b2a1f599bdf63368598a35a8df5f34d078c37b81a2b5d0f07619b407d537ee640e91574f7cfed36340aed7d61de3bf6f349378add43d341d6848a9595677e0cced71f6876a9c9738e1db72491b34131eb3d90e9de6c9b4ea0a764a5e64f301d92da9af7d5932f59872d3ec74c741d933bed16933))))))
(br 178
(br 161
(br 124
(pk 9 18 0x718ac772d3420b8b390ad78de9b43c78f460e88c8316d3502cfc586f941a31bfee45e7994469bc6f5d736e905edde85a31dd9e3d1dce2829a0c70447c6923b7f01f77b1997fab3497f047fabf1aa8f4db91d63b96bfe9d58cb0af4feafe0c5ddba6e57f31631aff97f66799bd027fdc8b1e8d57e13b913f6008d596338137c605506e2cfeb3afc3fa55c6aa6feb0f40057e9274bf26dc8ac2b811d95d32ea48e1727334a9447e588deb7a1e9069552a4fac3d01a496a546623472903352bd116336d0b94a529685e05e92d2f4a65466acc472eae65b8d58c023ed77d3daac6235f888dee5081c1985c371f62ddfec7f651181c5ca6e522cb97891b767e42419982d25e03d6a1708c5b16f5cf597ed2bc60363d7aa25ebf15bf5c63c396295d9fc8301a48b52a3acafb11baf4820dea48b425d71fcef11ab89522c2f3dc15291d6510669958a30ebb86a8cc7aca083f5ab6e1aa19b2b49de492d5665da1f119521c758ebdd8ceb7c62ddf2a94c2e5aee2ba4b7c565a4183c3d14c1e7468dde3b82c2534572a2397d9)
(br 174
(pk 9 16 0xbf5c8fe36a6cc8ad7f6f8d82b7199c719b8ad7f9992297a067a765708ecd69930e148bff41ef38c52aeb1ba6529817e903fdce903ec9ad33ecc0263f72cb17f723b03b2ceec9ac5635cac92fe0ee2bdf5fca9485671a932e65e83af8a8acf467a40eeb1a6e410fc51d5aef97c611a6767ef28fd0b89515e8c672e779a4ef652a88b5c8e88e5dfa08b20c00501ab2efd659992653bd2559bd62b03411b7c5a6b3bce24a41fdab8932a131fc1d995c245846c1a53255831d1ff46025351dfed2f2a338dc553799023b94c9f62ae14bd5c1711ef5c6aabfb563390a8d494f7cb636c1e5fd8c0cdd6e34057f3bcce107eb3ec7f0bc6677a5446ae2ed4fc1ebf4d083458dd72cb78fbb0ee22dcd0d35848c79518bee27bbb65aed5c8dc375cc34532ffe799f11d66b4bafef5b8cf594b3b2c0f8ee2bb3afe546e0362fec255f617407d64a8fe77bec46ae62aca20f8cae05c8700179c22d978ab2dfc5fc366e33a2d9605b374587b1bf6273dab910ecb21a2d5da31b8400976a556c57f251a5c6580d2537c218dc30abaeaccf8747)
(pk 8 15 0xcabfa66d40ecdc4dec41da9bcab65b6338781dcda4778781823b9a5719fd1e23afe6b652b9dc34a133f5c4668c7f5fdc631315035d68706956ca642cf3da90eb22a11baf8b2b7b265cce50cd246e4ab481afd8a94a98b6659644a9a92a6eba4b29ac9295699711ab8f16582ee39905aae4199013aa079921379719c0933841b5a955c716583d2a330cdc66e62c254796cc9106619bd4a866956b57118a5e3aecfb1682f4dbb611e0d1c0b6606a1e34c8ca6e2ad9b166f2ad96d8ce1e570bf1bf19d794d2aea433afcf4a98fe92aebf82538f71bcc8f94037491692aebf9b8255715dbb83c8125e9f99611de32a13577173f02e1f9b48e7ba37b9942bbdc9163b4fd965cb2c767b9fc111fd9d)))
(br 156
(pk 6 16 0x47fb01e746a56d70a6a3b6fecdbcbeb5b252992bdf8ea034704c97d1de7032efb4a816dbbd3fda09b7a9d60c12e2c06d27ada35d169e9de6d1589185ebeaf2ec1e5e3b31)
(br 89
(pk 0 0 0x0)
(br 165
(br 124
(pk 7 12 0x114d1cb99fbf4b45fdfc276dfe9c835fcbf5b1e2ad3afa41ddfe9e5ccf087c1a3bf5b484068345182e31acea7211de3a75b2f9da0395dddc7f01e7bae92b526e3678427693b50f8ee5fb05cdb7c1522c66435449a9798b78b2f7ddd99e422d88e8cea975c3540f88b6d78b2f977d9de94c2efd57)
(br 119
(pk 8 15 0x3ec561e60f95c8d2efda037ddd8b6fea2778d186f5ff460397297afae10eafe5fe5cac6bf8ac5a3a5faee28cb6760eceb559180c53b79d6e37ed107fe353afe8c5a717ea0aadc8ee0c0d774bc8eec5a077c6035bf4772476c4556906f379cad1d5d421d0bd0291b487c5ff567b0a81b75b71d07f2b01b6c77151acad93f1d8565d7cbf5d8d65f49afce80c7aeec7f3c36fac1e11671c546318b7f085ac8ac64f5ab6fee321c7157cdade4468dc6bb1f07e46057a3d23d61d2e5691477d6da12e4bc3ea5715a37dd8b3c55b236b1bd26bf8e962b6e0878a3ba301afffdd01551bd5545263b8a869f58f9d6935b75fc973af1b3ede0d1c470c585c8736c56378edd5f0de3a5abb01bcee2aac0cbbf45c85ad190e170eaecfba466b23b7972f3fe9157)
(pk 8 17 0x41cc9b4d695177768f81f5fd162ce43dc910990fd83a9f1407dc5c195f6d14ebb59eb3a89efa8cfdbc8fad26cf5719c7ada55a62bd4e3b7836d3a08a95b8154e5c13df8747991b4b9378f692fa45aae4447c1afc763063b15c8d32a72b82387cc8cc8be607a69e1e641dff77eb79623fb962defd4545682e343832bed81e885fc43bcf33e1c7981d8769ca3322972aaf3bf55f3de81ef0a8f80de256d6a7866af83e33872f5a681a954c9d95c5561da417751015fd7dd567475395e4c22ab9c55f8d4be5b5d54cea27e2d3b341a2ddd7e1e6d3a38c770a80f3a1a87c1f6a3b132573a6ef6a5b7682b674ef07ed4d47679d45043eca1d57b3bdcffb)))
(br 124
(pk 8 15 0x2a6a3d02691a3975fcebf5b40609721f58f866da8a33bc2e22c0fbd116da74f0ca80c465d54ff55d947ac9a3a337e88f4afe2074afe3aa9b3f3d07c069a6f8cae78b06b938a307e1ccb8b2b97c7c5762c6eda7426fad4e3bc654d9ebb788d474472b2ea4e8c512f1b95cef78f215660faa677ca8ef0af2a58ab39721c19e91d02da5315a28d2e1fcb2bc6f38437269e583bd533332caf182b18abf1ae5906ebd257fd05dee7bfd0e8d6e48b7583f18bcb0203ba5ca049b772a23d9)
(pk 9 17 0x7144619d2e119e157099368af1519efe0b98a88da4ae664096a2c4b85c233bdc62b1ecc2e1eb979188dae54db5d0e2d6338ae75a2b0601217959917f6ea7c536c0bafec1b58f92edbb96b78f1a8b54a11aeb2c331871c8adbc5d46ebffae658330680afe6f33b69d0462ece399470b55d160e3919a9af295ff475dd62461f476b3bc0fa3afe645622dfa6b1b579512aae992644583514626a77b0d699ebf8711c665cb6cdecb7eabb68ddf3cbe4584cfac47e308c458fcbe438d9ca332295f772132a64994a637fdb92648e42d922c1c7cebd003746bbdb5dfd0b5d71a57f75b47b674ef196a3c06f3aec1694bdb48a6a8b358c578cde22d8703437b2d1eb2d1c6119bc36e5b305e2a378343395a6f22d1e6987e0ff2cdfbdac3b68ebf147ac3b59d471e8e80c379a90631b6da480972351f379d3d603fd2d3cefd38a353b755f2f))))))
(br 164
(br 124
(pk 8 13 0xba0aa6e831e87e48887c3135ebadb7d9f2568c74f53441b7c6c7c79eeb7f4a821e307bd750775fc9c1701eaf287a07d067a278088371db7374d3f6a896a831af587f60ab58975263b46e002e3cb05958cd11425500c6f80d5602e33700de2e35f0f04ec6dcea435ab21398e318fef11ced6a81e1a89da5fc73430e3bc6f3a0207230f647a36ddc1e221d31c44337d88bd09c47577f094952946e4e0fcf43c2fcbca78f1fc75b1444920ee0f23cab79f2c1f1fc1de9c61a9)
(pk 9 15 0x26597b6c5f03599fb04f329a7afb5d951880cb7b663aa28cf779c3ffb1b83f1bd9bb15993a0061fcbc4eea1e9b0cd6cc18f357c0f6d91fa9f6a619342f15b3dd4a42697dd6576cca4485bae17a4d2aca766183e591fc3f3b9607a4b6dd407829dfb8d08f2abfa690d7445376c9971a192b3417d9291c70c291322909981eba3a2b4cb6c63baeedf49aea56ae530f749862e40d1f7b33aba919323a918ae55157a05de6995fc561f81721aa32c9c436a0348a42adcd016546324e2b7261ef7b5d1e7ac60ba1aeb6e35c64a499261f49861f81c4ca347decd8a9d0ac1f1deb6ddfce1672d26356f8ecaa2bf66f943748c06ba3123dbe710f00d7687fa94e523a1aa6e3019bc14d919c063148c56db2df188efdf521a9176c95380d96f39967b9c407d4a6ab0e718e9f687d4143a9548c43e7196178f80d4925f6db6c9480fae54547df98061f98e3a0747e423e365b1430304c8cdc3c7bbce79c6203b51a98e3a1fea48c75a1932867101a2b2549986eead35ba1577cdd4797de70fc3661bad9ebcc3c865256f756c993ecbf8a87e3732fce7da329180ed66d1))
(br 156
(pk 6 12 0x315864e248fe176fa1fd8a3d0406bedfcbd36b411cbc744fa69947053d5313ce1a533e77a45547ad311939d25cf3a08626a3a45272f57)
(br 161
(pk 9 18 0x8833d34cb6c19bd0f7417aa5a6cb083e719b4de9157363b6531500c6eb98d0ce255bb9c7ed763707fcb1bcc80eaa3819bd4b9e7d9373ec8e7a26fd91cdf2c7606fb20d4bb2c561b85732348af2c6fb2f406470f46ad36c89b628fe05796375bbd9b3f074dd962bd995388ec07f75728731d0cd598d5972b2449ca62baaeb8fe267ee61da60268ab29d5953ec666310cc15a42567b4547f30fef662d3207fd1cb9bb4bc3f8ee5f9de833a3cb9095272ce3e70b6095272c66199a80c4ce357ed5f3c3dc45a51a317f4b279c4aa5542920de62607a49f6972c61da2af4c723875c754791571da681464b8cdea6a90aee3529aa3c77f7726d760d27f337eb2c9212e3951de56983f8d999d7078cd25599d097d33475965548c412e6ecb924a8c45ef4128c748ccad5c20f2c6cd2920f6cbccd916d0195253ce37ef3ea3)
(pk 8 20 0x8dfb0d4c011dcf47538f4065399e6a9a29c66cfe29edaa080cadfd90c53b0e25f6c0676859f97d10747b2e31df63b9f747df14067b6a5384b2efd0bf234167cf58b018ee7e5eae1a97456353d31c7fb51d075bb9a9c51d8fe62cdde6d3dafd81a97cff8b01e5f51857951881b0fc3e6fe2ab8ced33a9a0ff91aba68fd91949948e331fd318e7bd18a318743643351e705d04261fe29d57cbc79c6ed318c0f2a822c6ca697ca17ec81231b4dfa37755c357d79568dfa1fa1a900f65f0f642f22afeca2b1f5c8aa43f5a5c70f647aae329d0fcbd90dea9c580eee4531e8dc3f3aa5bfe1c7c678da1b7ff45f31030d3c551edec07ca0337cecc6a5bc321b3c17caa99b519149))))))))
(br 124
(br 163
(br 111
(br 153
(pk 7 14 0x4bc6b4ab4d338a273560c07a6f3b4e783501a6bc5cea1cef60cfe01ab5a51a6ba0bdccc03d43eeebf22922b34f52b494388b2da64f496d5717f492bd4c03f4636d2ab2b987496d8d3a12855cf35c9c74d23a3f9aea2577381ab4d22b497b69e9df1bf655658f722196c5b069749c13a2caaa4c0d5b449306583b6aa4c0f464d12d16bc3)
(br 180
(br 55
(pk 7 14 0x8d28aec0d054e29f4a0252c174055eae202ef22abb5dafd62af7556bc52f350d8d7b80352d02ae9191a03f0996cfa69c796b6b5ddd5e658ae86bee4f26a470271a9e966eeaf037b92e135eecb81405c78df3dd1a4c5a784cbae3b6ab803bad240504d76d8d3a29633eab71d4b9682ae5d40c34ef95)
(br 211
(pk 8 14 0xef12f4a3472ed2a569d3cd278d33bd642527957960993c63b4c9e77ac4b21d3bc25b5ab4eaf572e583697535cc1a2d5af3848dee4db554d83bb3dba08757b4caf9f35d7e7488e74084c0679c88bb4d67eea320336327ef3a95673ddceb2778f75d52df75a5da08fed690be69e8553b1b4ddbecf6eda8cf9edd3486777ed47afc05c0b69d8d0b105cba0ba32bb2cd28667abb83067767abb6b0d)
(br 29
(pk 8 17 0x868cd35c71c7e55eaaf391db0dd221aab74663a22698ea1a1143554f76995559a78eae0567e72bac55f35a4ef7bb4ce28e35ed3248ecda6e3c0f9ee88aa49c540dd369d022f599995e0b10fa5ee0369fdc6880b8f1ad2af12ed2af9a4f059bb5ef6139727ab9e8a7d2972fc9ea27380c03975724855bf51eb157cd67cef2059fbb1a66f70f754d1760d02922bb3eaf2ac8d53999ea05a583ba1988b69d0ace34cd9662c46bdc06755aa7d24ffb25c17a46a78127e5bac5f635767d0157b8e75b8c1fdd5c7562b7197e46367d23e334ebc89742b17a462751f0d954a307b2ee3c6b48ecd767a2ed4ed1a8f5fabb8c57e916e77abd5c88ef5d24677aebd8d337b80c3304d4d9f60ca2332bb69d00cae136b3335b71de0f05e98dfb015)
(pk 8 13 0x1a43b3a1c29d6221e5da4eb1e9debb1a66f71d6ad60dc61237b75a4175787abb1aa771b499d291acb71c0652aed2f744bc6a9dc6d267a33f8455312f4e21da6af57176a6d2696d8d3a00f495c05e954cacccd9fc6fd95ecb19b8e1d408f3c6af225fc3748ab27876bc9b2a8ed69aaca525cb4b8d35bbcabc88b6e959786ab8bfba3f9de0babc1d58895a6afa5164b6b6e32ed552ab1bdce2235fa452aadd7dab81705925237a26d668b8ef030c6f39c55ad3579112358b8e1a671a3ce96596738d5fa4896738f4c34b6222031d71da6af5708779da6af24da6acc8b57557d843a9748f74ed019555ee32ddfbb4b4cce37ec7e1))))
(br 99
(pk 8 15 0x31ccd4b22d0635a5f679023f34ead3cb8ef3b4d0c875a46e411b56b609aed306b98a6b6ab4ed8c6ba0a8858a047f315443fe9bee9d6e2acc760dc7719c6919538dba5fd97ec02d3d9554c760da5561dc937f760d62ab459435b11656badd7091e53f1c3cb04517023c5e7f21a3cfbb88f3fb8f531107f571160dc723ba9a22da5042ae36a8aee3b9538a7f583508d4ec7412ab4e1b1b7f331c71abfb2fde784e3f8d2e3868ad978dba9afb16e4f1565f889530923df6d1addeb80b4a5c20af888021327a03c61d5fd7c307)
(br 90
(br 207
(pk 8 13 0x749e20a8ed3baa0abafe1d1aab44e6b911555aa76b916a31a1b1a4bad5306d293f249b5d440c51bf51bf52fce57411110e08b9141f2ad37731cb2aa4922e0b11f233a7b928779d26318fead35efe5c862ab49e8152d39aed8d7c0d8c9636a80f8768ebbfab3f2592dc8d43406f5965ae75b2fdd634bf5dc350aa08ed1e28232aa71d14e03bb17f2abb0dd206b26e8ec681fbb155cacd66ca2558c307)
(br 243
(pk 8 18 0x1bdf156f445531f8a2ef9d7c7f6b9162ec742f3bd8ed39e07296854be4af93f713f3d5c1df2a59c43b9e165c5ad16e0eb3a970caaa245a96431d0767c6c109b2b9e8d3898aa1520af8a05d6a9fb9ae714318a18a0e31a5197caaad2e9de4f67c4a2b468ad955dab9e5693c1c6335b2e40e71555fc77cd39e4e2f38eb3c0e1d568175388f3aa1a9c778e55e7176a756ca8e88ee4865d3c5d5c54e5ff22542a7eef38662553a547447e792315b771a83a2c88bfe0c395f88bbabb0fea589dd547ca9e4bfa3c5069f2bf5109a1d1b75d5eb0a7acd95630c5d43b547f154e7553a8afc5329de292ba86277ad6f2a0f0d)
(pk 9 17 0x12bcdfd724f006262aa89ad93c0e21de649e54b0393e87baf3a2c0186ee47b632bd5b6ee3860194e072795d9ead35b05867b63b6e11afe4a21de702dc50184ce2d0f0d3f9e59e4f17c5756682a0714b9b5a4fa719fe32b902bb3cd0e2343222ea4a97e2bf5179715e7651c36541daaa2574a8a5afe8c348b1141087e786945d5aeb3a0888b9408d57eaa62a8d38875f08b8d7add450fd545eb869d488264fa7073295c13a08ed55c965454e6631d447f09e6a2276e974cbd4442ac45629e05e930d05f3cae7adc35075f9e1bd65786ace855056f444459e098e868ab720aafe4fdc46d55ca496546b41d0d8d7f458fe3a6b6c01a779410ed1034f62fe880cb2b92088d691678ab35693d7227ab38652c8b1195a70bfd395d728b043dcbce86a9c8b5595f2be297454eb9553c49e23de5162ba9d247fba5389e12ae20b1cddfcf1a773eed)))
(pk 9 17 0x348cda6177492f69f1c31f2afe67ba8c53ad7a9f4910e8166931e6a94265443b6e8363ab9ecb31d5fa4ab1deba664a2e1cb515c80d42a4b6322c16a525fa78eae38e6ad233eed2502e3a95a6a3965b733d05c53367e8b035bbc509536f25a48b8e28723841396159f81cddd5ed76d3a06693039d32c0e5fa741d3f71a52d9e814d69038e3cf0d6eb1675a2c31c160aaed26975994d2a24f4958acff8c92cf0513b4a6f1e561a05e4e2ecc562d5e2b6d023c2a9f2c8b45c3a25e0d6bdbbaedd6aafd9465d83a4c0c7ad5467a5f6556982afe5d71e5f1cbfb4b28cdd40c5da9da340e9655688b9982d2a466836ab35ad9993d249b2a2969cd35e5592bc825f7475e414cb22c0acbf3a78eae268ae4b0653c8c162735cbfe28bf1ac91033687ba2fafd8b51eba45594a598e22babb9a91cac341a30ba54a576d5662b3bfab54a77894cc26ad6d2312dd86aa5bc211c915e2414aed19dba2e9aaa9ad96eb380d8029322c4381de71c6bf4a8fdc68f2335394f74b759c6b69579c8b315e55fa488335674e69af045a6a765b6aade417017a78eae5153ae5a5e46ccbad2a77922f2e1a006ad7f73acd6d802f3875e2adebf4c6e7ef7)))))
(br 109
(pk 9 17 0x67d579cf8df810f71193ce8cee827e7c40e7d7e3392e73bc71b3e3336dd5fdeb1c693c71b5d62ed69c4e7b344fabdd56a2b0e7a21cf02a1c6bd4ef0ab66eadfaf73a793e5a32c1c2783dd5ce2b2d3d27c0545aa5668e94383871625556994bd26d7a93e9c19cdba081c810b3015fdc69f03e7dbe070ccfa55241bcb16d5fa420ee996f763273dd118b64f86148eebd7513dd51717e0b8b60b1dd3d9f3d95426d003339225499de1de4f405062d3da70d554ef1280ebe18eb0cf535745df8ae90a76e9e3ab882cf9d62c4d71e2cef1a486693e6588fc49cf167d58c14918cc8119892d756b77d5cd26af9e9a83c333d184a34e3dc0d9623093b75d5438171983b1c341840f8f18bc78e3338fba20cda9aea03f4a695cd996694d41367b825fbb82b5d3f9f33e3a33e2316d342dbc78e87427cf1197fc574d49a330980541e67b2c62cf88e09343acb11bddeb9c219d8d7e1eba7a07b3ee3412b5455e45d0c36a721e35f09051ea08d82ade69054e129a2b4e75149849b20d973e02506f7411aa9d345b8626d6613c7ea1a6eb2b4f3e3166ad182d9f6599795e975c7c7cfb58d)
(br 121
(br 105
(pk 8 13 0x1e6e9ecb83cf599774ab093d07b294e0b83dc8bf156dd4765cf91063e20cba5cfc4671e808cc39294a7223550ef3a36f94e221fc448bbb46377e2088d58153c54b762d1397baae055eac89e9ef678ab4f7c55a31ac4d6dbe2c558de60690e08c6c7102aa7be7633df3cb99f8da68c430888df8cbbdec8b57bb1a0b20c9d65a3546a2c16a5e94c44585a0ff119e0c71679e8d95de7230d)
(pk 9 15 0x67ccf9ee8ba4da97e2394b02cfa6dd8db97b22591a5e81932a67dd8b52614cd54b50e7108c9aac6420b53486948e52d264792237b9359f8728b0d8aa26a2bb69c791b0184ea9621101a488d1608cd0e0c84d4ba705b4e638b7a1cd4c431833ff091118df924d4398e352f96eb9a343b7c85f637bda8bc86a71636e814150be23e2817bddda329c08054444e9def2e3c45a0b4a205e3d55269cb2658e2df78f16a496477a711a10b5355e427957a888d1c791194bc1452fc449f1415294a571e9376d3876333d59a879229eedbb359795ba1a8d9845583105e88870557ac40de790eaf6c6789e46c1b97c5ca91a52c8cb1bf1eaa5f0f7f1ed1b162213176d1bc47b4bb48415458e6b2e4babc3c7d2915167c468e0855f9f88c7767d8b1986aa521297e3e5e36e8cf9169acb1a95e3565c6d2e4bd))
(br 122
(pk 6 11 0xcc163fbd60156266afb562c47b4a48bbf19a66cb33d5e9a62f422ef062879f112ede2223f99e639883debab681b758c669dfc7)
(br 112
(br 123
(pk 9 16 0x868cbabe7b0a7f5a5fac911d96589d88ee0a29d56863b91d2e52c4f0d578582f7886c5ab3d68b51af05cef01297a4a76b160ba156620c666143618237611cb894f5287f18cc91fc9e63bee1f72dcb01198a3140c962c7f868be059fc5a922f19d2c17d0e3a1c8911072295e2cfb1c769c971cc75c54f1fc19ff72b3714c73cd479a1cc71c30d38a333b32353ba26defc7874145c5a7dcc22fe964d2ccf1b308ea09398b224bae98ea707282a75d2d14b17b2d4e2d45c2c4bd28158b2d16c1b1fc97cf2751498110b84adbcb82a2e2d178434a9793a3015e45e3acf99ed1d3a0892fb85e3a0c7cfba3a7f2f89cd45b929878f36d331c75e7c4cf1d6f97c377263ad6c9c4f4bb4a95010545d748d4de85af121a82a567ccda4f10514ba37527ae94388e335314382b3ef5b478c89cb4e714e3743a04e7932e1457c2f1157f8b3f0c124c74ea20b4bc72b09d4a355d2ad9f0b1477924913cbb8e14295046ad22c6ba2f156a55d934b34aecc2ba442ad2f9e6125327abc9c4cd)
(pk 8 14 0x10433e5c9f04450f3e7ad25e2cb169273f34470748b55bc909684d7b8e61874c70bd4b0cc5acf8931d3d359eb7a705ed21df8c82d2b3e67ac8970b271d825f88b3bc0b9e2169af705330eb2e1917a02c893c7704b8ee2c27a2ea66686442462f5d40322c4f7523b3e67eed7b94ebf27b3e7a77c31e34eaf319b6a209994b9f788eed25a8492caddd6870b7f1b5a7119765b8e53c32b))
(pk 9 18 0xbfb8e9c29dae1ee3518656030ebbe4187b8c17c3e18b5de5382da705acc450c2b61bdc3dda3a72d6ac6c733476d45daeb48ee77c9125a5c6434e37c5e6990b8e9cd79a7b0cd19ae54cd26bbbd0c0e7d6ad9a34bbd34d74335b2a645c45d531a89dde1468e1a669e82e2f5dbf05ef8e69debaad52959129d4411571dd18c91102de445249e6b3f2699ef24e1192cd39af4395c36542d107460f22a346c75d83d4fe26bc36ac56a9e182911a49794bda64204c05e6214d5b779b489497b8c31439072e6179ee8e1842e356659196005c6239a5ed14ea5e65d636c532cd8d46ab8e1afe0638c7ac3a326b490ab42f4701afe46e865c9a96097b4d16e3018aa4bee80b5d2d799067a4587f6ef7f31a79a269ebdc8b01911d0ef0784c10630c670916aa6580cd4fe718944218f8c4b94f474e55658096aa0d531d35b21a7116bc3b52683f76ba3a0c0d566d59d6d2f371cd14b96cf6d5fee85d73799a495136a94796d4d512120c8f78f7a6238e96bb3880c71803a239cef6015110eed26d3ddde9c0798e4227736f9c444126d3d0bcfe6c620ce622dedaf0e1b83))))))
(br 169
(br 103
(br 167
(pk 8 14 0x38a7169d3e5e5756abcbb789a4afa3653655eb569650f19473fdf64ae65e573156a918932c3465e0cb669d955a5757c316253976cbc64a65d8557ec84348e635c85e75b690723337b841e32a533d938ab3799146fab55f9782d9fa5efda2e463bbc189d5bb30c8ba46696593da6869e5a68632fce5568b3a04d8cd96bf64d991baff4a715d97b7b0c618da6ac652f690afdbb6534c6e43fd62a2ddfaae9186cf9e36995cd77ed2f8457ba8d8c7fb5a031ac746b77eabc67bc90ff55f9765c72795)
(pk 8 14 0xffb189ccda0c783578df2f03df69760dbb9e9cf06e3cbcda60c954bc937b68d34c5a74f0d2312e6dc7435dbf5e65d5336afc8bbedd4eb6a65f0576625aace375eae3bc5aa508cae4f40aa87822e9bb5c277ea4cc77505be8dd5ee4a3a773658823e36cc4c6e1fbb2f9eecb7565638bab2e6d70f15f82373485a3b9ba09cf28369e9b5ebf2795d913d4e3c8f97dfa4f17f11a0bf49e2a8c63e83763912ee3f2a706e5ee39c76c816cb843ac455973fbf40fcbcaec8d9bb096507c8e875a80f85555fc6e5dfa288d9c65c1ebe06f6fb83553c65769f97b5c7951f2e123ba19278eca4ba1a6bf69ee41f16789ecf7ea5c67f8ca8cd0f283c0f0e7e2a1c1f4a4b95d0fdef47b24f0d))
(br 147
(pk 9 18 0x1e225ae7a5e45d5a6a213964e2bded26ea35d446ba8e5bdc35f2c6283b59a4567e7e98044a6d9e2fe4c7576fd6798964493dce22d361fb999fa4fb5499a864eaeca0d9b425368cdce875cdc9f242f8975c4f95a581f43bdfc43e06e4f3d92aa75346c520a9bd2cca4fa1efc3ef0c9eca6d3ac953ae4a9526093ac8a83d0274e393c4b93c6349d165a9dee957ed0f741b2fcae4a65dcfff426866527a1ca805cda6e7ee21ff494d9f867c478890794e36f3742320ff935c63ca0a57fd2ea870782b8f2b4a1e33da541fe3c1e1f295c2fe46e873f5964646c3fd717c867a121e1c6241e6e0b43d4ce910743f890dba322aa5e8d0c6ec657b1872249eeb86ef663143c5f957bf883607fe99b2c093df2749b2a86449f6436a4f96797c1b57ff2a71185da3bf47242a74feba18d3fa952ea32bf85d574baffe437699b3a4468c5a372e7e9117deb1107dd58c848f5672e455fa235386085ee7109bd63ab2bb188c64b559da977b510b1aed58cfbae864ac6a2741d2d1ec34adad4d3daf978297c654f74d3d0bc886265e0f11f1063979c44432596d197bd3681b794dfd5662f6cad2b2f22af23)
(br 143
(pk 9 21 0x3109263698184fa5c4c1e162e3c183e9c0e82840353a0d4c82ad17f11e2d3dd1afc577398f66834b9f7c181b5c5771fc740aee62bdf46371dc8e499655abb65bf46efbb5da675a7d728d130c084fe470318cd27cf5041feab2c5de8c77b2c6e25bed7063ba7a41afebb3bc877775b6bb7e9da6830c1d7a9a56c33ac14882ab99ecd012ea1e3bb8e1a95af4e2107906ba0529d5a85de041e8f8cdc8e21da6ad8600dd1baf191da61eac535d7e3b91d9e16691954684ab7738b4d0911be3ad71169ab40969a0f06ea458668dc64236031ee11f8c165488c66a2fc76548c4f2dc6e0f8e80f3740b2fab5e4f80fac67a813ee0df8d54090274625f2a8386bf9eaecd07b2a7baecd098e98d38cfa7753a91975b114f4ea68f742b5b5e68c2c9b9ecd276f83a1ecf50ecbd0cf72abf5723d6fa4a18b72eb53f1bf64d2ecb8fe0927a1a9c9af7ec82311d25c49349e46ace27063fd2bda66ccd0c8bd45c52bc49b05fa6c0bdba757d4c44f75af02bf4ba7a1f43a7278f66fdd0153ae113d349461f12f1baefeb4bc9b2e95625af232a278f48afb4fa1bca9f2f57)
(br 123
(pk 9 17 0x3dc9c3e3a313d1fb50617eb49dbf7ebbfb15a3afbafcbd2e1ba69e874e3f60e9b8972f26ba98d3c348c3dcf794d31c4f5fa6c112475d69cc44f67baa6d7ab836aa74cbcf13d27ba9d3bd5b04e627baaeccac70c75956b2a4efc015f7021f65ebf4a3588eac77d8eafc97d3abc0fc905ab2f660f6380f090057ed7d75d71e1fb31efc3e74ddae32cd0ef2492e249ef77daf8efe21f0fb1cdb8527b3c97356d1a0a8770968c53372497cf72ada352827fdb4ebc84d3c54dcad821e63df93ec80a6b9fb8c7530dda6ad57c375d4a29d08d721cb1b6954de9d3bd340f5066b7bc6501432768d5bc76548c0fadc94c14257ee982e05c25af16f4be1028a7bad2ea87d71a6ecab57d4ce81b7eeb85e9facb3b3d286090d9535f1dfc53c9d5c48f2828d6d34d3694d570a5e5efb4c6367e17f2abfc89f9de1235d29fe8fdca7e9b35cefa5f08cbe3d754394ed37e9fbe10dda64787fae4f06f978487d0478f5c241ed30a6a3d729f83fe6a67421dd3bf2a0236afad2bcbf05578797b1e1cdcaea55f82890f93ec91)
(br 119
(br 167
(pk 8 13 0xe35fe9c8eaf25dd76ca3236af57368cb4f36d68eba79b5a3c195a21da6af86f71e5b2847a157a6ef85e6e33ac4f18c8d018c70d5f5a2a6da5693f17c77c1a98a5e8da621d5e26190424f4287f0e6f0d3f07fa1e55f76a7d2bfb4c3f48757e8ceb69c68276b5eeda66e68c8757c3104070ceb0557b487a84ab3ad59f5cb9bb1ba8f0fa09d794651f8c8d762a8555aa79ec9fa9a79e55e3d2eeca5cdab9d)
(pk 9 21 0x125a7dcdf40945a6fd50ea5ab53c73c1c3106a9f6f37e80396a797d8386014b1a2ab9d50e0617527ec25fad33a3f5540f2781fece9b87d87b3d830395cf4efd215a6f49ea78755a4f60e1c1d90f15586bf9e95486455fcf5a675439b8795cbfaee78471a368b43aeba7bec3f4e9bb06710804e8c50bd0a8ac6261e757ef5b0546285e7131cfbaf83abe4fd3c12e2f713989c18197ebb7d8bf1d7e87af9534f0eabf07b30c5586432171bece803d58e1da3156c4f4fb89860e7ed7e35ae02d5009c1bb0f60a1c1bee180d7d89e3af2e493bda3424f7d88d9f4e2e915d79703570237a2fa4df767aec41bb6d117ed0e34c4a2aa5950e7131d9e03b56b5439c5facf16bcfecaa472a98cc754cfd3eeb5ddc6ab445773770997cc520117758cc73a54dcdaf0c7e9d3bc2543ab81856a4a109864f7d8da3d715030c69fb2790de9bbc0e584ffb69b461206747784b9ec86dd18f779b8d2e75a1aff7ea98cb6c95c07536990ed7997237a4aff674e71a9f))
(pk 8 16 0x1fa136ad4b3bc02dda94ea694e5f6b66cf5790678b16779b3343575d19eebe8c2f094d202e3878309b4bfa0f5d0a771e63658d8431a53b4d5ef34bfaaf23129d6b7731da6a7b92dd5e6b9065d956af6998369a7e6c55b8cdf9197eea18ae3c7ab4aef9646c197caf2b4ad35d53c01fdad318c9fc3356eb91578aa68d328c617087698dcb757bc9af0ed20c55a34be6ccff4bf0783c785c4f8b07722a69ecad70f0ebf6b9bb4d5e4fe19fa0d8e32c1afee9dd9))))))
(br 175
(br 102
(br 109
(pk 8 14 0x6ba68939787d6a7501a68edcf8c8339565e1aa095ea75bb7ed4030487d3482a79515babdc4641dfa6ba9c7c6255058ad17104af5e4eb71c80f27a6a55ce01e5e29dc565adc4edf0c44f1a57b5ddd06579ce312d43f4e2687ad50169202d2a4838d2bbd0a5645da415766351aeed2b703d76521aa09d8a1d6e1d39c066e5dec2da0859d83d7a9c337190a9c3d3a71fec4b5078ad7c0e160303c563fad77c0f5aa49d6cb6520ca21f651f1cab5c0b0e8d6a80c3bad39c71e5827a0ae587d5b2a036b93ec81ed129963b7ec6afe12662e5e075a9f)
(br 119
(pk 7 13 0xe27623a616cd34baec7c62392e906ac62b7ad2e522ec8764e78b149c7e987b4845ecf9156abb1f03e0f6b9ce31219208a494a36b53e1608a47bec6475ab5c7673ab41e8eb516df6378f1e8478bcfe73c58f775b1eb5f6b888bdc72e735783927e83b20608d6a7c0f39c1ae47abc6babf6295f65491c018ed6a7e489)
(br 117
(br 91
(pk 8 17 0x15ad2bae3112083a9c165fa2f3709f4c857475bf13143ada72a76894e3820f61d541ab5ce6224f89c7f078bc628f7b8089cdc6b93e73cf686b4ac84ffa1d1aee732c06d3417e93d55ed01e9227527300c75ce86c691eaf2b32bb2a5def68d5d3ada45ada48a50df0e3f50d17909d6d2bae31d6fc4c5f7b06e27d5a2758ac95a1bab485aed3aafd5ed23d5e1fdd77874346309f7dc0631e3201c6958c47daee330ee1786a23e3de80723cae1fc1e4f88a962bd622fac63331656cfc239d5e5f398e7034abf4449f088ed5ed30192ad741271c8a583d2b342f2b53e39c9f77)
(pk 9 15 0x3a5d7873f9e9f727d2422b944af5bc5c64229718ebcbf63f0856efa5c45e8cae35adca954dfad71a9ed405f8bcaa47c09fad80b8c4eba8412f179d8a8f01aee5ddc1f08c05e22727c43649ea91483da4dfb5437f4ad1bf248abad9242f523e08fe9393fe74a8e4248883daf0d5793e39abc4416cdea083ce64e4fda9044bc929cfed7111393fc604e4fde9175b39ae84e079527d150d7bb49ec58c905eaf41110e7163e3461f1dc5bad83a5f3741af3f87bfa1be5d1ab505a67f27e57bf572d3a583c9c11ad4fa90b00b16c6682b51f69f5b0a1c5b25e2530f941ed3272b07a35054e35589cc4efd058abde915d0b16bc34cba3f08723fae54efdb50b0637ea4de74157dad683fb5d4e39c2729d5fb14af6abda7595e73bf57636a862f2bd15ba83c35c6c49f13889949e420f7a2b1cdfab9039772b6a160fdca6b62edda51ac45135d654e8435c450a0a341e270ec5d6fc45b7ee537767c619a8707aa80ff11108d698a13e3b1ab9c6b8eda6bb5793bd45427fc42964fbd0d8a87cafdaacc67c678817a631baa1b243fa97754cd))
(pk 8 16 0x6b83b6a73a0d4478da848ad5ea2ae2ed22b5c3b4040d668e5d5af4e82271c74ead2229d151e9d9a5c8964e75789d5e540bdeb1a8fe0b62d278c0bd3594c482c8f1981f0f1fc23c66e37e9b34d089396c07a03c62c5a633f582594cfee930e53b42c1e47bb10d71118edb827aa38e685b4adc1e51fd1b365184f79daed313e5812224d49588d5a56ee35783aac510392a9deb0acc4bc4783a49b858b5ce2d2a5d38ef8c4ead10d0197c076dcdce29379dae3b12f5689d646bab4d8c929daf595d62a7ab2e14b931d11ad4fa9))))
(br 182
(pk 9 17 0x9ba3352aa6eea25e2e9fc3ec014a9590833acc957d872eba7b187eb21b90add3c7d84ae9b8979750f1c07f97ba4bb8efba1d49e98e07f5f3d6c7f625fc748cab4bda93c1ac952bd6b515988f20cfb122da98fc7959a04dfc1ad8ddb1577740d7501aea7f0330fdd44adce9598cd57ed49ce340c8d427d0e7f210d4318ad6a2598e353fdd048abb148a19dda92fe7a4b3a07f9b762d66b2c664525d3c4a243e2b958685629bb7935c078fb4c32bf972024f6ed195cd284f0b019ddd568b75a8ec1c54a3bae34f68c3d68cfdeed1aae2b31857b5568ecab15c9e52ad330af4662fe875d495d7245db26e7a0b699d1748a25a615ab59ebb5a8f8d34a0487efefc73d7eda8ed5b341c5baa6693c568b81aee6318a36032b7b967ab83dc62b91ca912689691b2f0893c4bc9bfb8d5c711ab86284b98bc772cf499ae25cae45c712d54234998c1a15d6efd1d92bc735c2baff2368c5c92eab8e12cae48c884616713189ecbc06bfa464d25416fd5f4042325bb34204b732b4344291928c4b158ae9f2bd43315b4871a2e7e9579afe34aff547683cbcf53449ea7a38e432af167cf57668923f854d3d8db5fb31)
(br 187
(br 109
(pk 7 15 0x65feb2cab44edf1e55efdd213a7ab8763a0faed6fadc67d94669e2dcbeadd2377ed6f8a743a739b0f97687d233be32b8693a73ff7568ec96bdc727c1b527385a9b0bbded8cb3bd8530fdc80cca2ba1d5a4fb21627e8e848cc2caf5e4f8af1f06f4b8e809a55d5a4e074d52df00f2f06e3f94adc6fadc83164266c3707af0d2aeddc069a6c9dce318d)
(pk 9 17 0xaf2ad1dcd0f8ac122949f371608ad46335d6c5627178eaba1a254889c7ea35a6eb2899a542c0f68d0d7a62c7f13a34ae7a13e98cb5c8ec8e53a569e203889f7b969a8bac13dc9ce7ba899a56691a229a2743413fe8fe1b5727110b6517bcf514985189f138a656bd17a90eb08ca8918844ac0e8c48a78ac3ab552c063157ebe5e12a44e79a278acadfd1d34818e709dfa7a2f1d62e35484abd13d48acd87a47129b15d79d7268aff474886917bd1598aba2e0953acf72afe447eab57f1fccc0f1a86a904aae6ef60b224f9cc633478ff118b31352ca55eabc8c27568ac9f0d826bc85267356b7c0e278ac2757beed33caaa8abce686e5fd7586c9b43a1aa5b3ce6ad6f8597911e572756b7d4b1be6cb9273fba35a570daab48fea88b9270fa96f2df56a893ef73318b65eae0587c93d351e3fa7b8e04e7f62c3ea547b3ea1d6a86947a5c483343487160f93f6bd7ca7436cf31ce28ea97fa4d18c24ca9a2b91adc573adc61d8d8adc69e5ae5af0564f65ca30a63aad2795d9))
(br 112
(br 166
(pk 8 14 0x5ba6a7b1c6831533ca32ad061a62329f0866fdc7f5c2b7353630fb1f6c6418185dfee6e164ba7548f5a94d3701bac693cab2387dca9ce7b87e165ce1f9fb9ce871dca32a8fdcfbae12ca34129993fed23f1eb7fb5d80551ab845b138eab37f70e81266ba3b43a9f09a9234d1282e3738a9beb3ce370fe345b9b1a8775097ee5aeeca32dc8dfd1adc237f4c3a9ed47bcedf1add86a3abaa1c4f8489b)
(pk 9 17 0x4a8ba957bd179679543552c746288c4356e03bb34722b217d93e870d50d059d52cc7a22dc31cd5d40754fba8e7988dd964f84abf4747ee19717cf764f630d4bb9f7ee3ba631dfad8ac55a7722efce42e387a17b91011991c6294cbb11bf4c7e44fa683f7ba4791b8a4ff8f1d0dcdf117957eebb1ae1017fdfced380b4884433da946cc4bc173cefdce97ae132f48de22963929ba9b1bfa6c8954559765a97e8cb4a6fd7f7223d4d23896a1c562304f58aae58cdfa97110fd22c72cbed7630cc2dcb2fd404cc481a552cbf65402fa5493e4ffbca3b934c32c7f7a4031be71eed94a9149e27c26aa5f1be5ac93b524767012c82efdfee7417c24cc754835fbb539d0e6cfeefd1015b9bbcb4c31cd45206d315d5164fdcbe39c7f8d698b2a3c7f5579699a8351244d81563769fea9239ce258af461e8144aaaa5e457a7ec7e8b6c5897d879d6eb1553652956d3d995cbcf27))
(br 147
(br 155
(pk 8 14 0xf38f7b91db3c3acfecad58063fa5d36e9e8381cbdd963f86e931b528cbbacf98ccb07534f7373afd68d76624331a8ee56b83f35c3f87f3d07678497b8fe7117f13e3d64c76bdd09e3f0e59e0ec2e0e7a74969705187e14dbb88b7f8a638d40ca96352873d78fbaf70f80953c5679e8d5be4f0f83d1feb839dd919e3e34a96527b8ef23b9a351c54dca2b1d3ae924f0bdeb658db4d48960e279c7c712c3512c721593c1a32c9e2bd92967e97cad795)
(pk 9 15 0xee680fcef5c973d0bc970ffad99fa5f28c6ebd7c58f9f70d818f75d81d9e3b348ec6e7bfa528ee566a90cd2abfc8c0b1d6f94b5a83d599e105d4a02ca4f7299fa78ff5dc7c5848ba4a6f76012edbf2a32f4f159efd9a328d59e66659591ec867e2ad21da4cc75dec79bb6518efe039a8082e4b4683b0797aca765f3543fdc25d0676a38a8ca11bd8d919886ac836f98e47e318e69145daeb8c9ababf9e891d61f9e23abbf3e5cb00c3ab20aab2e0d0fe92714e8747f955d121d1ae53705e455d06a7f5d1d2ec9131aa415b2d94fe0f4991908f3a356e5f71a4a69b0fd546a5660aaa7f20ccdc713daf8bf4b09306a0cb72e23c51a8f1f4b2c89a16f1f43aa8d5ee059ef6b552cd78f14b4389ee3daf5b1a9fee8bac5a90f90976cb0fcb29e156ed92521262d2eaab53f87f29d018b378f8e38f2d2f941f0296668ad3e5764a1c25e87ba92cf2783cba1cbb33d65972ed9e374644b90ac8c56a8d8de37629d0a72dc74b91c1eba41ca89189546e0c5f7b5923251a50f752c63757f3ec52b2668419097cc4b24bb2cac8c96d7))
(br 122
(br 111
(pk 8 14 0x3b09d5e24af69bd6a573bf5e25edce5f52d4a31c9d5a1157aaab46ffa296bdab4925ed5a222412d373bdcccaa6bab59e2f27d76f1698163e7976b81dd67f6ac0f6b3fd737b0886efa32588bafab3af2e24edfc25b648a3c6ec8a16eb80b89fd4d07712d30349a91b773502c2455fe911e2926d5a29734ab48d7b07b4dee66f43a9a6986cfbb3f04b4b8d9fd6d193ada68eafe5fc4eef5e970481a0e4140618e68f3fbd8ddc675899708b8948d37776b81d893d036ecd75694a3b56fe94a48c56cd45cf4d431aedb15a637c5f38e91ba07ed70d416030d93e6eef42e0e7ba4fa32b922873dd7af770782eb333011d51baf27cafd8a0dab1939ce0dbdebc0e1632cdecfb80c3f5a363507d5a369b5fbbe9fb)
(pk 8 16 0x5d2e8d7139cc45e8ad1ed0b962dc9aeba16ebaf71d27dce3f8e719e4eaf3f89f49578d4edae5d95fc62cbc6b93e75803eeb5cebbf891282c751208d9ea5ba3d1979ef1e973add449d73bf4961290813bbbc594bb7e859381c1d120ecbe7b5e5131ddcd5b14360ad31d83fac8ec2c41adbb48669aea0f363baf5137705839bb7c3fa6b487badf283f9a84b1ff49b1ebcdb23a0df8c17cf3ac1be79d7a47f7ac1dc70cf4d7a6fa6ec99934178ed734b6412c747f4d0b1abd0def3d35e635b5277399e03e74dc061ead27f2ffb))
(br 117
(br 167
(pk 8 15 0xf89ce357f5c15a607dd4ac84af18a0f65a7b4c3bbce5b5b32dd4b4d5e4394d20f4bb2f05da62927f2849d759e8651f56dc8db8a6535de849a6ad1b35d484f42759564186c8318a5b8b920f8cdf4fe8ebb2b4d237a120d9e918cd7129c625375275b1395bdccdc70e9ced2cf8e75a8e7e28ef349ae384819964183dc658a4323ba228cb756cd0f89702ee31fc585ae93b3e39a12f1e0ed4bc6ac61d8c76ad0a65ad8dcf6e9c6bb6b23ca09d2317852ab4ec7be2ddd65e560ecf8d5a454c5b8c1fc513cd404174f95)
(br 192
(pk 8 16 0x4aa777fb12cf4fb1fcfb5394fd4f094844271e9590771c5d490b1d0b10b5d7d8dd49ce4ddf01755b8e543afd89e83fdf4db50646acfa48c6e37ac6e591599b9d694e553c4212adf3b18738aacaaf1dae093cfd93c2b1ebc8d7edd6c478243fbecb23bd8d2d3fd55f3949ea41fde5d638c9f9e36a1c3bf238c8494deb464f0bfbb5134485f0e71933de5cff62b15a4334171a535d8a484a7ae70915e78ee50d755b8c85a63a2b0d456b2ad7e82c94d3c0aaac59a734567ed213166bf7c79527)
(br 202
(pk 9 17 0x2ec265c849e24c94d2424f5b852680c47b8a5131c47965bbca8ef180d4cf9bf580fec56bba450fa5fb83a1d6c6fd0183a0d1cea1c7597b496ff69e6c1db7dd46a3ab14f0b7734bc6285eacd3da41f8ebdc700fc60b8160adf016eb998ac3a75b1d03ec56ffd977b3b3079942c833d64181e82bf62b95e34f159e93d55c775d44f094d15ca8cc0ba12904a68ac9b2aabeb65971f62b3eed41f906365b96574572bc7c76b93e12d5983d349e2b04807e49ff66381623c1985cc38b9d231f9566346b90b987567b178cf5cba904f1abc92e56667f0e32d9bd2f8f0f190f9279a41e4f0a6a1f77fbb5195a79ef23a3b33cd71dabc630fe2dd3f551dae12d98143a3bfbfda04c872e8c531b0daa817551dbf6e416e5dc71fb72aba4c3e7e5186c4a36527b8c02b9e3192e36aad74159527)
(pk 8 13 0x145fab2ad7913dc71ae2739d0ff72906ce5d944a3779bc7c54314af6ef57489ea519a5d234d055d16bbca543ee88eda5e120bbcb9c1afd565e55a2745196e6cd08aab91397f29e86c62bce0755600875f939d2edfba2ef1cacd00c36ab5e03f375e1e8f80c1dd5cff7a42d7ed23df13bec4b71c0c74fbb8a2748f771fc4f6533d5e1fab57227d228fd2ba4a28b9d47f1e571535))))
(pk 9 16 0x55cabb2703ae9cea45dbf8cd95c715e93139b27d48906ebd2606c0e6a1faf13a4d4b7c1bbd6920e330fd55ce31fb0f727cec59f5dfb2ebec4e1792c6accb6b89cc75f27c1fcd41fd24dee875d6b93e27d2e4e244bb5d9e276ac9f73a938f6a319a07e373a955d18b480c01b493e24622f2b4758f9f7188ec5fc8b75e1c6207d71581f85fe31dc2356dd9a13e9079d997b0bc3eed3c65e49d9631baf182aef76a3b56cd15caf1d952305bd7a7894757f15612e35fce35d4ae5cb03fc646c1b4f68d749f5ff8c05951d13d7ff5aecb9b838cebfd5d56e5cb4b8cd7f0cabfddef8c16fd5d379a025bbf19b85fe303af1e3ca94fcbaab42ec7fe59e0b9e85e1c7e55a55fee575cb57879d9f56cee13cefdf08660fde77ef8417bb1175df505ecbd763a0b8ccf49f3f5765ec804f466bb3449b2ec05179edd7525d96372a0fa5491))))))))
(br 167
(br 164
(pk 6 10 0x87faa4369579d0c27daa95e26dfdd91ee08e9e6eecac8d095fee830fa79a8c56f84cdb0f64871bfbd416f9483fd0b7cb2b23)
(br 180
(pk 8 17 0x9539cba815ab774f66a734fd90cc13b4cf6515789b556ba8d573c4f52ae35b7229565752292073e017343fb2cbc8b83af652a53facff4894af76472b1a346848d502a41215a684eed1adfd9153b38cbca5f7170a2cb7bbd2f3698b71b3d257698dd1bb21f769c0a9332eccbe87d1fe91c6d09ffdc760d2ce8d1de996ad96923b2f1e916d31d836a60eb6d67d4ad48e7a29271274159171d5241a689e1f75f641c87c9a8e522b1492abcac10dfd90b7bb40a9d213c56df3684ec9ce8d03f82738bbd28de378a9331769e5245c8e4d1287c8babcaf53a84b4c8e9520c23f8934abb5066dffd1291d598cff9c8a526f69afdbb4aaf23)
(pk 9 15 0x1ec8c357c675cd67e7aa4714dd9e854e63a7591a955b8bbbb58c16f8e1dbb23d14b2f3acacf906179de9a2bbf82b1bacab7ea91bafe41aee7c04ffdd07fad36538cad9a0b9572abbb29e6ca35fa4503f479595a7338c11be35d929eb0c71aea55172f6d2c194b3980d2bb23cb4de2f71d9faf4f25f1deca90d333cfae11da1b7c1dcae7e7e9a65476babfb2fe3cf23a19ceecacd92ba96df1495c4f69b4aec1a746d9b7e9609521ea7b253a5a6c1cd07c5fd83d25723f92b1cc3997e68ad4b36dd9a327ecbc6a744c10eba69170fca9b55c60c3e5635408e9bf2a0d8cce052a3a33e74669509a7a1daec88d2b96cc6a23416b719b28f3f4301875a57495f5638a1277654f511b7f20c2b26a96c878b63372f6ba258d20ccdfa950f1791add7ad97a381375d4418bccd5e468b)))
(br 122
(br 143
(pk 9 20 0x43cbc8aba91bab281dcf669fdd47a75bdc74ea14c6a5db8e6c3d91fa830d9f8d9eae82c77f75b787568fdbb88f7195c665fce71d7a7f75431245102d34b1b7e8764e52c1bf3ab352d5a4e7f159afe66870452ce7d23343eb34198ba3fbfd2c3e26af84c246a1fa1e46a4073887cc01ea03fc6d2ba3af414cf4d1de8cd401c7eec155a9a17b1ac13d498101d763549cf270d82dcf754dca521238c32b99e40b3cddc8bb3bcc16bb36074dd21d5d78ba8348fb4f3d16714a607aec1f699c5073c17462a63f82e9cbcdc43169999f5d4deb6750d9eae8c4be660ea96797dd7487e8b6533c41074f6310fcbe3f9c558f4a1c2a197c7e7c2597aeeee0a38c9b20ccc155cd41b9d514086e68284ce2514369039d75d38b3e0a0f81105173aa5eee702504d8368b0fc3e3d2f7ee7e088b03a6a88ed95ee6322d35ea313a97c79dd5448a3ebb43c75b06dc3627ba4e943527687fb)
(pk 9 18 0x96d967ed59ea08f7b2289491ee92121ff67ec4b270dbd50c3ac3907e903f9b19e92287e14c4a1886660b87fb3f743852c62dba5a6c5b8db2571e8d477a1b985ea1ce2219c5439fc74867781b8b04480ee7e94331fb1cc3ae09cc637f71c8f2f1c5a375b0bd979746c7f51f344a7d456675d4e206426d3550fce294c1fc4b5dbb07ee3a300ba905d28797fd8a41d52bbea5d8eaa23777b2570f5bade2273d03a1ae9fd4cd0df1d9ed4426f5d4e377e238871bbf1cf82c4aedfbbcf4d1fee8a99c7aae8f1eba244d33ca6867f0807c7eeea40d9fc5aa99b4174a1e5ff66a1b39b4c4b0db4de252069e2a5893f83c3707b34153f84a9715d8465f1487ce20f09cdff13883f495cd8e2bb27b0396fbb89677edee5299f3ac16da71566860ea8bacd58d999ea1a90250dd41eebb7fc59f21a9d92fe2b8918a1e5e0b39fc1e6d9fe29edd4e27a5e865765e756f935f71ffc44378f9cf4bfa8ffe3d6434a962fc78b1a871c49ec263f9c44a4182abb7fc4d287979a85281f6612293f87a6e7b753a0fef75d9c4409b0f8ea927fb82e7))
(br 117
(br 187
(br 102
(pk 7 12 0xea730e107b4c0bbb50f6a7529568dc45f5ceb7ce6a20e6cd97813a5ab5546e65e2b4a89c17877fb83ab7759fbdaa2ff41bf1b062d0e65f1de5e24d40fb980d7652ce6adddc487c772f1389eeb2a01a96ad1db514c18cbf5493aa675d406cbc0ac3cca6a5341dd4bee703b65718f83bf55a9a5f75b5fb)
(br 112
(pk 6 10 0x5dfed6c61767c6a1d4ced4ac3377b3f46333770e4482d230ccf1d3345a0e8cf9b33eba54f4f116cd4f316daab)
(br 104
(pk 9 16 0x3aec545a882d4addec16ce2d405c09cdfa95feeb3e7de3cf5061fa5b34140ecba42b293d05c27fb01a7d8587795cf8352d1d08b2d4af50ad9f5a82ff658c4adb72b32c6ce33328f157dcacc0b1836b32b75c7550ecf958d537ec74f49b2a83650cfb2f75d16c58d47595fa1d65b52d26b294389cac779561c29ed7e8fbb5ddd71ce271d364a92acf95633a9bc79d7fb5ba2ceb8eec183b2e9e30565a6d5630eb062b078e74aaee6b2d9c1775056356ade2e70e89d4b07a6ca840a872d0fe7da6bb01a58a2c7f7d853816ade2bb9b6a83198b515968ccbdaa62b399d896b60a3512d05c22d47da94b2f7d8582b738419d7da871070ada82ce658cfb4d15cae7fd6061cd9db72ac01aebff72d9a76adb9b163b506750d44f6b0e8ed034628382e8b0d4d58ab668b4afa5edfbb3cfd4f3b7d76b384e73ab7d2f01fd9bd2eb)
(pk 8 14 0xe6739d8c55102f559d661c006ce052351de30bc1d5466b14dcad1d7e862b5a3a59b6ed8c5da74e6b73ed1da7ddfa39df7709d6251bfd9cc005fa39dc36dcf5bf47507fd9cd673bd83366832ed6a950f70ffecdac19d3985dff71bb9dbe9539f55ba2c9a0d53f458e83dceda95059de09d5bfa739583a4eea750770044bfb4b5357380c7380f2ffb363fb9b3ec3ed4b018b562b6379ffbae1371b4ef158dd2a294d2694aedceea03fb4583e9))))
(pk 9 16 0x1a50c49fc097898772f83e8767b77fb52cfa8f4d48dd408bbb0de8c7707af8d775739a918eda85f43ea21dbf74389c6ee25368e1da1c6709fc1e4ff632f1f552cbc13dd84a674fdc76071b65ff6ea01d4b1d7558a37778fdba89ec4e13fb16a2c0fa4459344f2a3a22c83198ec3329158ed97fafed3f8cbb26e2d47848ac459760eabf66bc3738fb0fc0fa5942b9b03ba80dfbaebdecef07144ad8d0a87eb14ec018eba9bd26b86602ce97ce701f51580fdce27acda40ecbf69fc63f5a6e28ec9ae70380fa8ac117d57c5a43b6871fc4ff70ed4dc1b524ad2c0e5d21e5ee67b89c6d24976da2d7380fa97404aea320dee8cda6964922aeb2b76e72f948e67ba8f5daa1c4e0333e95ea1eed595e96271dc6c07776b34bb6ee3f8dc36b3aa81cd1adcd223525f2ec3e6ee3aeaf11a5e20aa92ed008f9b72f6fa329ecf6a66f87d9f753dc4c1f349d6edf168e49e8737643cbd344f2ae733e5f05b5dabbea719a32d5da19c6f47dce6912a193c5a4f6bf62edd9eea1c59c6eeb95f76b2335))
(pk 9 19 0x65e0eef548b63c7d63f74f08d1c4f860368e863995369cfd40c5bf7636522d5d2ec7f13cab9cbb16c4e860fe1beaab5277837458c558d553d8da2f6b344a1168309da6686a45b0567839ccd4a18b60afdc16e8a74464bf64d33f2f291fb966d6460e9644fd70e7cf2a6a479ce89c36a7ae91bd09c4f69739cc0b7d28ba5cacd1cef13d62ce20b48db44a86dceaa277ee06397bd02f4f4d1ddd79536fac3dde812394d75e54e711a38d3f622ecfad4409b272b2ac8e4a1cf34564d058cdd58d3e54da77aa83b7ad193c76fda1e2b4d277550e062a77ebe3ea1ee2b514d07752f9c43c67cb4e2ea312fb7d3dce62dfa9a1c89cbe754d7b902ea3b76807c74b660e9ef11ee5b93a6baa872db5fb60c05a0e71738c439d4b50eaccfee2894f296816fa870f85e3a31c1e5e316a9bece8befb73a9870404fd7821d68b2b80c9b6ad0ed5da7b95c1feee0fa1fef4a18a5e6bf9a4ef293885e864333efd45a79de5752d2c2d3a52ad82241d1aab5e645d2867ae876ffd88f23cbdd5341d62577041abf5e67dc1e5aa3d770c7582753aeac48ab5b7176be3ba0bf757350d4a46090d5998eaad750d481266311d4345d2357b503)))))))
(br 121
(br 163
(br 112
(br 109
(pk 7 11 0x28869c65cf67c27cce9cdf43e59eeb9d7baca4acfc964c2e46dd1c7721cf81dd1dfeea6aa79511b59b667ca48f26f59b6d44746b6ccb41a2f2148e46ae88c6e4cba6d6d82974db6b4e753d0f45a71cf0a5fbcaec464967d95b6f2a4d687)
(br 129
(pk 8 15 0x22c5a8b7d26638eed6287a74101806a7b5043b4d64c73fcd617792085b293d19fd3636e2de7915124d0f5e8b14386d4e4694252436a71bebb4729de6e48b58d1bc5d7099724cdb538a69afde526e47a6b31cdb45482bdccc27b31e9ca2af4149b3e368719f14617e9c53d5cf63b598882523bb7cbe7131a8b3e2c64a31dde4632526c539ef30418c15579a763b58f47f7925f829ef059334c396ff033069612916595519f0cc153d0e4d0fdca54fa74aca990669a7126a38e2b7cd9e96f9f5ffe26c082f0b5b17c0bc4f5bebecf813f250cc0b7de4723c8ddc83317b2b462dbc57f16d646541856e1840b356ef7e580e964a86d967874e9532442c4cd96aa67d8e6f88fef67916b7d)
(br 149
(pk 9 15 0xdad197b4345cd2bfca5422bd1c0bae5a69347c5e86a9fdf984f5546673268f48aaa5cd8364554e6a5a8d78b9333089ec6a7365d530c90a512cbf8908369ee90d0d425f1550d48a33d1bf233ead384653f9f17bda0a879ebb9e69fc5ef776cbdd1751d324d921754bc8fe2f4cd1614bae472d89b729bf3162fff897cf11f1be2f4ff2d0ace5c1acb07b536eca6cb30bd2f774fe493685f975781a2d368ebba4d4e93e2f7bcf3505882a4b3f455e47f12db9465d5e1a5eb19abe085e6e5274eaf52c462abc9a904c7130bf36b1de544d435ba7f1cf7a1273cf730f884de5fe4217327e4a2acde73f3e5f869884996e955e129e25f75352152e483c73d453f255da366102f79119069b716884f32e2d350234fcbe539726e96dc14bfc4d582ab3b2c36cbd3cf210d964e6eaa5d7ff92436cbff0e41ab2ea8892e52f19bc90f323ccb8794588c8bfc79551ce590986ea39fe493c88c971179d3da41abdfe0e4da10143705e6948b497fe592e1c86647118281baaf7923c7a4aa72ecf828737455cf1b65fff8bd95)
(br 99
(pk 8 17 0x1adfe16e627dc647918a09f5af28d7e3f84bbff29d5ba3ebc8d6f2bb2a3fe5812e2d75da30359729d5f7bba29da663a2c15641d53531df5ac35bfd1646ed06acf99b2c82df7fbc8cd953446d18b4a57416b3e33aafa6a05d4af2f5bfd8ed6923eae97203516827d35220a5e8fe534ab7fb4c0b99d2fc47917e66cb7935ba12f356e420bbc95f9e1a5fbecb5c88c78adc6d9775eb1561346908ce4d2c4a9166a632cb4a85b8b7bb7c46ecb1e6ed65ca9a843e59e274e09740ae79abe94e11f3c8426731b27c9ed790b76d96c76ba21c7a35ee0bbd379a5491bf8892f2f10565bddff76963dee3d4e3682cf16e4a6f7a0ca9161)
(pk 8 15 0xc716dea84622fa316b00de431f5613389d8ee84583697bbf1ba6582357998c4aafa122db5e7c789c7a021365319dd0ab333eb2a092e62d6da2f62dae86b17aa6ebae8b4886b364013fc5536dfbb16927972c63846af52d7fd6542c8484e8bc412f102b6771427c4a6a8cc5597528cc5b4ef2196977595189a851c54626acf8cff5098c57466cbab4e5519812e36f45e3ce2cf8cd77fb4ab20ca466ca255c52565320edb84d5357d6b2687d399bd8c5e466f1f59dd03796eaaf9af132d2ef175f32b4b9207b91977fdd011ca6ba27c53655b6096dbcda813217b82ee6e5dd957894f6a316dc961)))))
(br 107
(br 129
(pk 8 16 0x1f7e616bec068d3a98b951dd08c6bd2ea29908b0e119f8a90e9a96bc898e3cd38c55e1bfebc64f5efe6cf227d35efea2793e9aea7991c7bed44626b8d7529d98ee31af8d3307b944c42f19f7ac32f3db2ac728bcaad6c13e89509bed6e56aac6dd470b1df61301d522de5a79634cd3377f752bdc75578dde5338ca5caf22af239950cdd406fa451c02d82cbad1b9ae1e03fb209c40eaf7901989e5d45b4d290954ad7148dc3bb3e53965f6381775065a63c98ebc8cae5)
(br 164
(pk 7 13 0x3dada2cf498dc6ccf388de586cbd81d9671220ca472520c9fea711bcbfbf38cf2ae5a388bfcf3374938962e7ab42dc9555e73dcb11de6472879d1cf4d8cecaeb5e6c72a24c0c4459cf3d06b9e6f96e23befa9e909c72d4f54eaca4d2381d17d)
(pk 9 16 0xc70d5ee3158add555e0bbcc23336db2c5cdda27d8e952547d2f9893fe2cf80e9525572f2ba07a5cb0c7315d846cf9f61a8e04262e6f2c70851ac767c2365ae9493f5a7dca5146a657f790352dcf8cb955fd2f5ab5187094e69719a94d5f728675e1194b88c6bfd2aaf7905a7d6598eab0c6372bd063d5cb5109812f27e972266aacb45a4d5a0c1c1bb351e3ea9e3058eeaad31104561ed9cda82b5b5d1eb3eb9cbaaa51981ae5d28ce8be831715bfe293755685d5baacf43d2de51bcb1ab754bb7cbec7498d5adde65597cf5cb9abfe1a578c67d6667fabd87232a8f9e1b8019b8af3e2dcaacd9633801d15fd9e674e0ce5682cb1749fdf7bd695484cf8cf45a6fa0639f539a6f2aff5e78a2f46212df3cd1d94facb53bfde8cf76126bbca333d5398e7c46ba6a67ccff58d8c95a2f39667e3409fdfd333a723504eea77fbd4975c5b168ce2b3d6eb8b63b8d5773e23810bfbdcd8c8b1aa4fa85ff2cb647563078cea7cfb5fb)))
(br 147
(pk 8 13 0x13343989e83d309647584f1bcd568edbfd09e6934e3111a1dfe6b83df5f919cd77fb6a34c19ee69a8bd1ff9e7b8d8da9b45e687527985fd4f8aae51695a1e64cc19b09ead524522d15e7ed8b4c2a2d7039fcda33db53236a640ec7212f8acc4441b96b7c4be8d490cad0f9437b61557fa4935d44687075bc7f8bd3899e441dc24ff6a38d4a2b311bbfc2fa1db4179eb06ff3ac28d0e63d9c8331155aefbb633f9ecb3082564d0eb5cf255ae7daa357243911a1cc7b6e33ae4f75af99947)
(br 122
(pk 8 13 0x18bed62f52eabb667c6c559f675d7559a2c6f3d4ea430dd490bf4167e877bf63d26becf562e33ecc71beb6628756bdc9206fb4136a68999b4289476c0e623719835bf30b3ff622baf43f99fa26d6981d5adb19f0dc5b36b3f261ebbf76b94baca0cfafcc46e87117bb62519845d0e03eb558c8bb516fec69b3c8b52987ff5fc7b95a4588dd35c7f4ed00a85c479b5fc5ff3d5abf513dc6de99a9af)
(pk 9 19 0x3cb0b7c0eaf35cd3db15ffe1e3762ad968b6d37b3ea55941af93ecca394974f38cfc56aaf6b8a48eaf19909066d15fe73299bdd043694e7a9c19dfc23719e8ade2256df9067a682375e8b265feaf34d952ef22da995a1c2ff07c86c69bcfac6e8b53b69f40bdb41b75fbc4ca3375d32362b953ea945f3e24ed8b93699c0ae49b45b1ef246bab67d4a6d27c5b4399e8a5cf4cc5c8d665e62521060cccafcd32676df90f39e6192ff06c7f25365d2cf727d483db63fc4b8d99a2edb526108b1fd751d9452ccd1799b560c0c29574fa8ef17f87f95ae9e8dcccea1167dba7a7bdd9568eda7fa9d7f3d3567b954b6f4c1b57516cb4aa394b2838be6cb7bb6a65b67a95612643d6a7bf91ccd742312a2d95b74385fc157e6d33b556a2fe4459ae06e877b878959ea38dfcf41791b75335d45b688b7bd75e701baa0a54d71b526fedd7919afb)))))
(br 166
(br 167
(br 123
(pk 8 17 0x33f3e2f2178f568ede218caeff8cd0d0e0cc3947650669be633c6cdf76ca6f8d43fd51dae420cf4c831a623078b69a7ef9c8aa107b417dd156424d56bcfe623c728e569154d7907bf9dbfe676cf35f2a2ed6e30b5740edfa5bff5d1b90e50bc1e076ad58a6b21caf76406ab37559c35ead9fb3f9475b3f65a1c6d48458dffb282e5b722ace8769feba9a6d1c62d74fdaa587de3d95751ffd84238df0bb4c2579697f8ad6e99f169e9efd739b7cbebaca8ecf79c01a2485d7f1e2d2384ad9f848e1f8345ede25f0bcb6eccf4dffd0e1fb756f11e3eb16fae27e06e7b288b3b34d1842f4d0685b23ab1a165f088e52c1a09fe7dc42d94bb336ca06cb7cfd6dcb69a63f3ff83347411074d973d3420f3e9a178b48416ffd94667b9ff9dad1757)
(br 186
(pk 8 16 0x11a59ccb1ad6651b4ae8765e18c0ddd8c6191bb2ab5e81b8d42b388cabe5e328d87e31d9c6e0845bf36b3ad9794c682d5c2199eff80d8dcfd5d17063b38dc068cc3bcb1b43f9c14c78aeab8ac1e5dbcdef2dda6b38a6f4ecc67eda3c55c1e2b29f1655da451590ace29bd0f34fd9433f3bb36b45c2b1686f698d099d1a3462984c66da59d4d0e212ac16f261cbfc2056fbafde57794ff2349f99bc855bd35bcaba2d97e79fedb05bb0e00237b38d71a43946c6ff19dc60a63487fcc56506835b29b7fbff8dc2113f3f70fc6e56bbfddc66d33948d60b7bdaa4c31a66d7)
(pk 9 17 0x238ac3504fdcc2747e98cfa395cd6359b45797bef9e2b8d3ff5fde6d68b99f19c8365e8d6c81cf7c6a9f98c6c579ed7aed95e8701f35b232ec8c5b8f577ab51b45f879e9ccac7a6f69a917c267352dd5e75ddad0e14af9b4f1078acda42f41b3f76579f31a7e76c431f843f736314b77bfced68b8566d2b8d9f59068d3595de84712bc5c656d94695c67e9b06ea35520f15db28db5a1c215bb7c3baffe7da30bcae5f16c5ec1eead3784f548574693436fa6f38b107a358b2f88dad17459ae6615c5776520f48ab28df7cc6b39c46d19d58d95b2cbf4d846d19b285fbb526f8ec03066d8beccdab43f791da7e23b2ddb5a2e39ad89e10acae5f5b1bb5e7599e8a5bd5a8afc4078d9595d0d0e3d399ac561328752e68815f59c77e422ed6a1cf4d3795765e6fc6e2a358a580f4ce6572fa6dc4bd43998ae11ace3bf3760e734d6bfa0d979b419a2ecbe34477faba7e8b008d098ceb18a35b64f4a46b8d32f30ab9b52d7c35b5c0e4a5acaee14d1707e377159e9f985c4cbc42a8bab4e2d965e6d3510907439d8573688b11b06f418cacf5943c197562bbbcf6bdff3dd)))
(br 122
(pk 8 15 0x7c4b1f67f01b5c093dba199af4b45c0570bbd0bcfe3ba69aafe04c3d6c4298d2f7abfbde870330b67c13cf5d7a119356fae82d67216bb9818df8d4a2f3e3fb16ce6a5126b3acdefb1d9ae370f1fc127111a10310f08e09cc07b09d6efd4b3989368376d9e16d438c4232fd44e2ba855f2f0a5a937bfc1666ca6d8fddb65f361045758b4c3b6bfe5e5fc3f07d6c43f5fd4b2f2b8ae332eb29b75641d2cc22d5fa2e3284937f5d61d4c2423fc1268d5cf6d94b4ae6533a1ccf0785687f6d25948a37ea196ed839ec252125476c66cbd4da61a1c5bfbb5)
(pk 8 15 0x8beacfd23917b6cfb50cff58f8d53d87e7a679f68edbcbc2165a2bb67bab982ed1cc4272f751bb3ca41d5bc84cd177eab4d767da81b58a54b379160f70f9987e8b98576d4750fd97d2df61f023fb3d5d079e87ffba3dfb5237b00c96fa2ecf33c96bb2b7e1ff2a08b947478fafd573c22d773d36877301266bf08eeb4b0fa89ae55177d93595f6badb369fea687b5350d72a7332f0134b35b7cae79b411d451750f6acf3d35cd2d479d446e8bb2fa5a91b61aa39ac4aa5cbc1bffe875f9ae5447055c35cdcae3fc4aae3b9e466f795cddfb43a0828d0e56cf82ba0373061a1cd7054b33e42058bc64324defd07297e82a1d5e54255fe6bcf399ef25f65705f1de6c15d4a9046eca57bf36c4305ce87b5d9)))
(br 112
(pk 9 18 0x460c6fdff4f78d02369dd0ca0f89fa365dd33e8fd69fbd4e827b9f594c67e8fb9e7e858d94c719f9e37c2084c6cb7bc174bdec4ba7dcf1a6cbfac547e98ecb69dd19957e78d466945dfd1c79725d832f679ffa83a62efeb628cc6c63213dfcffe0460a4a5fa488a100cde63a9c3b3f38c406f21101a9eecf78898e94712f8fae7265c0c4465fbf3ecba9623deb09168fa5f7e8b45d90989f446b20b04971b88f08f464f81182a5c63051dd091ef8d6786de5a6cfbbe14122f5f65f8e2fa52f0191478f5d1c7a131a189f57f2e398434e7d12fb239ea7c476f2f2875d294b238c9417d7f8e20a2d8dd7eba9bef08ea77eefd3d6a1d4fa623b0091750fe725c7d18c9abbfa5df7d2f85321286f71ef081ed096f3c577f73d074c3ec5027179ed5dfd50e47f3ff91951e6ed26fd67a8832378de235167e5e03e930b4abcaf96ecacfa1c7a710919e1693f8d7bfa06796c0dff5289a1d36548c342c9fcf723b6c8acbdfa41659769d97fd97437a3b2d4e05c15e4ec5ab78a2f2a22fe91b5)
(pk 9 19 0x6f6fa0568c2f22f916bf442acb6f5c97d76957e85fceb7b8b6e85e47f26765023a944773a63d71bad83c254a03d055af72a9ff56bb610ad4db457f3d794a819e8e5f3395b287a66ba3eaea3b6e98f72645a56db3d36dc6995ab0633fea57c911bda05b69207341fa24bd83cf7a1c0dda7e2ad1d7f09150655b772bd22a208ff943bc5d52e7d39a0871ecf4bf97199631d0e6b8dc8e595d90cf0f0fd3718d5af4f72231039cf2a8b2f8d08430f9466a7d190656d580bf2a20c8be42aa7aa4187bafaefc95c917c557f7bb510588fa4fc9bd44c65db6a3a3434627e404c3e36687c81a232dd476f2f093b6ff65ebeca04650aede1db36b2f911b3e8705fbb17de3e6d93df23c99cff6d65d32e5e9c5e6068d82909bd6a33e9899b3909bfcb2ffd0fdf332ff2676655b6445a9fc99951257c2ef65b6be81a1d6a37d7f2406b537ca0848718d94ac376d2d5e2130fb2f2f8f3a4d7cc46fb745af0d))))
(br 111
(br 184
(pk 9 18 0x19ead6e0e7b56f4afa4593e0a0d4cd94cb198db6eebd6c582cacc6d7327ec248ff9774560b3bcd582e5c9253e2dd663666db134ef9327c2fcb4399f5664901b2d97564d1de2b3e999b45c33e9f5989400cd98f68950d1163a7bb4d5e033667abc6dc5cf88731da63854e7482a77b82adccc3532cd836d599810e6d660a7806d5a2e75c8105aa82b1c9b95ebe9947d103242f4f50e6c241256f9f34c765849d7cbab955585f38d0e27ba718e1a8f19b7f4a23f2d5ef406007f67a4f4152b9cef31c6a50efb0d4393d19a7b92ba753f0c49ba1ab55cd5d957d845f8acf7d84c876bd67c162f59eab67c8bbecd99c692416497a1239ccb4345d1c92ad53f074fa250cf6098ef34a2089494fe38599aaa1282954eb76adc6df5e4359cfecc6dd5e22b951f50de47436415269e13fddbe249137a39cc71d15335538b75666e54dd70bcab08c87330cfa9ac5261d17b59f096b5908c1b5908c7f67a542f4352d2643c14f1752a0d0bcbb249e7522cbe0a5b8352c9fd7295cfa72685e92958d219bda352c9fc36f724cac3687172bfcf790b26c0c4382827a94ced4131d0193dae083a366645adbab18d692a1d7ea58e84ca9b6351797)
(br 174
(br 180
(pk 8 15 0xebbf8bdedeb7527b8eb165bfd26b7126cba3c22f2aba1ac946174dd205ccf4625da466b702e7a3341594fcdde43e849972495a1d5619a4cbb8efb1b18dde9d2674f0bfd1a86b2f3f10d1d45b2d0446e7fed3f0ab61def6ff21a6ee8689f28de165e9d185c08f7d50e26bfe4caaad745d45cb812f5d128d6d3f09de1d1b630877dd36dc1ec97d1f52addd74d72efb05e5d41358dc4dd5e26701aa198ff059ebecec134d7650e74f4be4591af)
(pk 9 16 0x6925468cc1ce814664875b6eab71dadfe8231c759abb8141350d5022bba01413b5431ccc9e558aa6a45ccc8056741bb4eb2c83f67149e0a9a5522fab2e574c28f35112c61769d3559c3da2b1bd5af2db813d742ed8eb31f731edbac85b7920b35d67e411a4c3a7ddd47f09301955d19add769b966e45da16ba0ed38d4eb2a135d9216474465ae9c1d6b0be080d17ab2e698bac753a0aec53aac4cff15eca6aa755ddb546e0f1a9b1692375d3a45cb9778e209ac6a92748b69bedffa7b6e4578583afbf15d1d77d494d1fdf662eeddb54376987d7da489bfd74c77d6546bedc77faeddb556ef23fda6262a9d22c6ed37fbeeed27dcdb7197ec55beaebce5bd033b90b87ee335392b8eb745196567056666fb53ddacb5945975960b97a9225bb576ba6654d7597a33a01b3e82363cb07756cf9a595eb7f85cf506ed75fbaa095160c75bae51666b399f65897ace36d0e8274ff3d413bc7a4ff7a69f))
(br 149
(pk 8 15 0x1964d51e33590cc4613eddc9a23b9370508cd297466b9bf31897b971cb971cea4ea8ba7157524167492bb2b2e7ae3b2fc8950b5d4d7d92e6f7255bc2e3a4c49e7e4f71f4c3327a5d72e3acac49746b8e930cf4c1c928d7098cd349b2c478c605c6b8eb301792e89475f493c00ac9ae5c74fcdc129f8447a2fc85c5ca97b8e5d7d92e55e00b8f9f8ef0bcd233b5d1b2dfe7da55fe338d234ab4ac36a9b01d715753489b1ba96f3e11fe6a86374faf)
(br 129
(pk 9 16 0x170902937d7d8eb2e5abca58e8ddc75caaa4d7e8d41e28651b2ea8ce9c6cde4366f35e57b4c4f55bc8cca77934c9f967fdb119d67ef197a61d7d8cea970adcb965ab3d2ca3a6b05a492a03e4a51995618e757e03d37842065474142f19e9f3ef0abe11b9d52ebc9371c664f7dd5bdc24fbc0d38d52f8d6923a55932781a59370d6ca71553a925595f32e2ad397396f2199fff61d52df7def48208a97916ff330456722d4f065427fdb2de4f2aaa73598f2b263c4d6639f47f3c5253ccd04a5a48732afb031bfee49efb3349dadd81b93ad74bfc223f9f6ffb9077ff4f330d24b9f94bdc710e4f7d052919aeb8bcf0a9c47c925c4465cd0588ff93dce694bba9a52ea59a3327b5cac094a1d7fbd2929735928cf81ba56c42de8f41a55793d872e4d6f11b9a69775c5b31d3ccce9b)
(pk 9 17 0x1e12c87bb6e9cf4fa6a86ff0f7f286ff659f467fe2ff49279b73ad41131efc94d04e252c06fa4f8a3d57566d52d04b922d96a3c63557a4fd380baea9c142b3b86ed2bdfc8834a27b4dd13605530e655f66c79a77bcfa027e4fa5d05a56949ef77feacf27d1fde99f8cfeebefc9e4b751f4a4f0f7d3ff3727c7579ef1530b79f08826d4ef372930932c9166cfb2e2fde878d4c9f3645878c049f364592a4abe8e13d78fbc2d5661c19fbfff4c4111367a0f0e7cdd4cf7fc6e875e9e18eb9d22505658da86257f827fae3be954c4a6ea90cc710e48589e7527917eccc761f4cd2bf053d54fcf1c71173a49e6cfa348cd6adb25ba7a8608c67269dfe1dd24e3bc2b9d229ee4ccdb2d510577fd94ff05652513d7267a62481182e965cfce2edaa64a7be434f3f059ebcf84668219a7a1d7fd9d)))))
(br 129
(br 103
(pk 8 18 0xcf1bfb38bc89f26a1cc7431c782d6facf9e4e67bc91743ca8fe31c6b31f3cc26793be8385e4331c2ef2f6b5435db1d5e13cbe779b79270b131d766c7f9bdb1f3de4cfafa1e099f835ba218cde5cef20da478da9bd862cf6b3197793c9a77c91459e37330dbe277cd2ecc76159589439ad58c4a86b3f8906132eb5693bc494331fc59e127db59deb1218265cefebbd519f6b5d80085319fdc2bb63afc7898b4c6e12fbb5f7d3868d4a6336cf5f8cfcb3e8cc286997ccdd5e5051606904156722c7899829ea6ffcaa1d784fd31b1be6c6eea617d410dae535057ea795f791)
(br 107
(pk 9 16 0x172bba739c04f94d5dc9ed13ccd1613f3e07b86df3f0716f13687251e75f0e1080cdb8b16a7a4999d0cc5b9ee3755f4951734e627d04f6d17891c80212b054e6c627dbb43df6cda62d83116c9519ed9fed14e5bf1ec70b98098daf5579ef6c75563f522cbebb7898b2ceac5bfd045569b6356645bff2e5408f9697b86abee79d4f37263a9de119e975cb8e5a8b1e3befa442c09c8ba957eb0245aea6e232e0bd25e21324f5138e8f0ee29d75220a3dceb55f16cb89c74ca4717bda5ca4d5e5789c26239e49aa9266e2d12ee21ed65cf05e22cccfa2d2394cea18bc6ecfa778b45dd53ad7e7e7f708263dc4e1880d261ed51e5bb9c314984dacb87ef72f2b3a9c8b019f4898f4633d9603aa3eb4693658b52a3124fcfbc558b49f5e254db3c9519d5018c44a9175018c6bffc4f3f6f1ca76595e458b57244332abe8c5cfe23e9b4ab1689023ab16aadc77798e69a48e168eb165b091a5c532473d1dc123bdd806a72de78cb4101b9cef095acd06677104c3b8a696ad59f4ffb)
(br 123
(pk 8 16 0xeb98a9e47ff7d2cc7165478f7aaf343833eebbfe879263befa9e4bf2bb98ebb67cd817bd5d95ddf7be1dadb9c76fde2bb156ffcf98eb7cf18ecfa0278b0a8a78f7858b242bfc5b4b4931dfef7a8a957ecf9e857973cdcb0a224f43267ce225cdabc5ef24e064a3cbf8b0b70c9c66dc0bda65c31f3f2c31f3e9ef68782096f865a4dd2f22c6627fd4e9933e73bafd9eb05d5e0dc375ba4d103526cf977a0cc2f7386d2ed5b3e266c682dccf7c82f25b70b9ef30bec5a6ef629c6d3de219b0ec51e1d978b5285e16fff5c3d6c233f105c3c79b5f5f93e8c31de4b47f968be691)
(br 143
(pk 8 15 0x7f16c25a34303df4f3e8666df223b92e4b946bd162bc173e41bdc3c506b9a767cef864baed3ddab7567fc69c143abdf3ef66066334744b89a45e9a9c8828fe6fc699823c469e1934d6de4843da61691d8e9d5e0a4f317a08f5c1dc16453417c3837a6e2a961d67cf7829a129e86cb14f349e62da1a73ea77afa9e8488e697be9c0a8173cd0693a4ca8909b839f434ffb)
(pk 9 16 0xea1bc57b4f78f0bd9695e471881be3344f13c16f7794d269b02705e2a5113ea1cbb699e4f3ea18ff0b13ccd250c3180d9f434bbecd0079e9a788cd3fec48aaab497bdbc398ecfa647231c7532d2f0e13dde5c16d0e0b758d2c9259d7eb343f8bc3cd3bc5597f243380b3e0ccc46cc25f678c637597bd3c12f23f9a6f200a85e7ddfe14cfbc82c8b1fcfb8e73d0ccfafcc29e33e45a1afe9633df47f22df6e71655416879b9675c6d029a2874d1cbfd8e7789c6784c1b740a1cb9083efe3e871385e0ebfe870bcef13f5c86253d373e1381913f874d3fc4e63917964217042ad43a4f8a9628a4cc45882e672e1e26e821333162b3916af317de7c683f7319b0dae54fa6a5bc8b70d19b67a9c2ed334ebd965a8b18b50fd778972cf99f5c8dfaef2665da69bcb0e8ce8630deee562af8631c21d962722f4c10e4589cd98df48bd)))))
(br 123
(br 81
(br 192
(pk 9 14 0x174f5a5f6991d4b69a249ebfd6e991feb85267b7d9f692804d8ff7a354d7da4efe7e36e7898e0b1a9f65b1871709baa0d8872f5adf3c12d1e53277bd744a653612217b5daaf7cd1ee5d927920c633ea88631a9ea4beedbb9c7088d1c69c91568bce524a3bfc699853f1d53b176dd6ef227ed34915efe787a8ecf057910e44497d9e9591c70bfc46e3c593580bc64775d37c7576352c47245d35e537d82835cf753d9230a6a49acfbe8c5bb7de4f2f7047abca9c19bb719c54c704475f40a229a69df046a5054dbb5ff59916708f21198c7547945e5fed361c702a3a23ef73f1c3653ef831d653f53ace47253615ca4c36a59560b10a647723956c29b44125092557e7b6b191c141eeab1bacd773e67bfc8f974cf591cc5602cf33cb7ca3651ebaa58e8ee0b9202ecf636e4751e1627f3532e7374f)
(pk 9 16 0x2cd57919ea2cfbee3d75ca29a36630db3ee13c832367127fdc0b598471064770bb5ee0c8eff7247f5d3a5d3ce7c37b86965d1ccc23fa5d9eb23ed84e82d9c68f5d93438563cfa3d76936e840d634d36342a4dbb9ef786413e6dd7d8eb3eea1f724efbdee0643d16df7baa3c4a331c7278bcf669e3a31d6382e9fde44db13ddbefb1739e4e817135062fc5ea6d2c0b38863699b6557a7a5fc42f4d2775c7f88d3430e274d3b947e2d3c388ae04a3d349fec7fbd623c839a423aa527a03c76b103d73c7bc44e1c4f73d3fb3e271c864811d75c258b4db81239409fe8fa1e086140dd4d7539c2f04b285bb4cd9f4c753b0bc8bafb9873de87127078af69995b29ae8af45ae4319b0553cddf20282ca5582e0a51e6fb4c7516835f9e6567a9d853c087b9cf7bd4e0a0b7cfff1a8eb7d4e36dedd314e37be630e21705f3c70637fadc1479b951e374122deb3fc7111958d6055e54d76947aed120db3e8f389593d0e4406afbc9f14d408feeaa3c78dd092ec9612962c4272ca0c04d9748eb925d7247289a829b9179e9e2e8add4477c158b3d6db8893c3193cab588479928a7c05fe6c5d78a0aa8f40ba92e053710e55a7e7d0f0d))
(br 56
(pk 9 15 0xa5125dc59fd9f358cb0968c099952a5c9ef73c1b0dbabc710f4db6312f343939751a1797b529747b8b3f9441b8291753a5916e11753a095d59a1d84d7d732886cfa1654f238f167d7e4eeb9ceeb3211cf49dafec357056ef2331b0c48e25278cee84fcffd813de85aec836fbae1cd0e2871ae2a9331c74f11dab74fe1e44917d83acf5bbca28c17550f46d3dd56687613c47312df20a94e63533ef11b4163afc36f257bdf77b22f49ea61279e514f790b3d7d8cfdc8d9725ce7e7d67d551499d1e4474b17619a8f7dde44671a1c6b678ee559e9024a61791b36faa79e5b15641850848e370bc2c58a100f5b5bbde7ac20a9e18de4aa0a42864f178e38ee1686fb813d11e5abcbb19bcf553bcb7d76512fbadda2735dd7e2b3659ee78f5e78e333718d5ea2ac6257919d0fa315587791989408832179128288367d47b8e257b8cdbff66a066350668bcd2c0b6b0c5e4cf350588cd2e870d972cb62b9e0ee6ab3f92786c9)
(br 71
(br 89
(pk 8 17 0xca68b4fc94e752c3a45a9d0df20f5f64711abc17ce90a58ef57b95608c161a160cf9aba88dd76f9d1d4d4f71b7397c1bcb92ea711fd45eea3a9b716cf71abedc73d67c4743d506ad266cb21ae3a5cfb54cd7c8eb8c4e86aeb9eee74341d65a0118a312a6ba9735a1eaf1454df405d11b99e7be6963d22d4b790d211f96fdd832ea71357381588d5fe4af1b05d2511b53bc87997a71ba35964188d5e160d8d4e6a79708feaaf01986b2d4f9e3d3ddc55db2dbeaf757911d5a1df73ed36217aa63a0ccdbcd0e1b346fb41554c162b27b2c55b3e97791de1b9e4e52d7605fbbd1badd0efb81e855f0c54c9e91d3f2c17e871d97758d7b9767ba962f8ee4f0d61)
(pk 8 14 0x33e5b08c83437db7b4977acc5aeb7d3cab1586f8e2fbaeaaf2366ad2edf4371ee90cae8719fd5fdd4ca598e1b67e5ee871586d438b7f61ee36cffb5dc580b1dba2782dd5d715b9df6820fb85aef151d1b2eb008d4c70572e0b95682b573d4e351d62c25f6eb97e0d0f533f87a4f239d997c563d4bf848856164498ebe3a76602e45d6eed0e0444b3d551c152e0b158f0e26a8dbca891e5d0c8311e0291bb43f5cc5a19e97fed842f8eb8e441ba1c298e86437e08c3af9133e3305865e8c2f57d4382dd6d59b8eaf4339cac7d077829ef205b8e736f8ad9f2abcbdcf02c6e864162aaf2a9cc4afbc8722ba1c5e0174354d959f82354f32c6635cf075ee7a23fb27))
(br 66
(pk 7 12 0x25d742de1f167f7968caf71c65f927aae7938f48e441611baff6167dd6cd7d709ecb2e73251982de3de5be6118422cf9dbb4e77450e63ae9fc3733c67e4dfaf7bc9ded4c0e88c9ecf2718b3f99e4ee75380a8367c9ec5b49c4a2cfbde87fb)
(br 76
(pk 8 17 0x5b15792f9e10dcf31cfafb71faadc08fa9299f6242af24c92d26385e1c9cf9eaf5bd631274e7d19abd062978cfe9846997f8874f5534c43bc8df8e1846fbb872698dfd655bfbadc4ef6997fbd08de45c2fa6ee9223cab5521cfeed35b9e447bf9f9653a5d7eaf162afd5e82b71b37915f439844f5b1df1c7f26cc53b8e9e52f0355ed8d2f599e4b72acfa308874138afd3c9273b4de78f9663031f4d3ce84f0154f635b11f7776135613a4bd30f1fde134d440c98692505c77ddaef59823e4ae90b8efb12f768eb8e559242f71df7d49f6dc66b728731d7492a5b6e24aadc74cbd0a5ddd84194dd5e5d1)
(pk 8 13 0xbf8f25cc13d28e48ff4e9723bc9323314e667a1ecdb9ac967d04ecd7adfef0ec5b8acf01962d761635162f21d1997c46afbf92c24f19b482c3779f7bae62af23aeb89ea59a23bacfd2c9a3087d8d4da53ce38b71c2f22058ac4199a64ab06ad588eed3d1e45e20c6285eb71e6a72e41697932d06a9be28af5b9d79728a94d9e8acfe67a5d44f454e952576ba25dd5774eb2b106d2ee2bbaac3439f6ca4dbc94b8af36970cce6974f05bcaa814d6e3af2552c4de5e789e9a25cf42d9e238b6102f117d93d24d9e5542b2a9bcbcf0449e6ebe8727))))))
(br 109
(br 99
(pk 8 14 0x5171cc59844e02addd4e1688fa4d6198d6837bcca0d0511dc743654caf88e868d055bf8cd3553985be826d5133e6c1fe091629dee68b63a5da1cd42da74151e27f0015aa6a4e611c7aa1482a71d13855bf27369a9afd62616d1da537166d333ebfd70d50a2d351b348ce9c058ac259f4d73a9e0dda29dfe23a0c565b11dffeb1e665fe172f3cd2330511d1ada1042c662b2d4d8105f9efefd3579d22c3df7c56bf22d439dfe4bf34a03979e4e0f7316fa6d38d2ff1da1c4f0584461d5f8614d51cb5c97704d9048b51172cacfa7ed1a8e5e78fda8415969950e2d3bcd74e9f)
(br 108
(pk 6 13 0x6e350ac7442410bb5f5b3e67d7e017e26281ba035bfe28dbde0df120f3e7bd6dd5ea2176b345d5173a9d3e053f8989d50f744e3512577de2e834855982debf223d78adce23)
(br 114
(pk 7 12 0x1a4d2174d7f9e3d4386c8e7b82847e304550b849349f471d76118bca6e901d590bd3a1ba5ba045adf678dbc9d5ef961a3cf1bff8256046f58b7d711c413a415512d14faed0a68d5c116edbbde0b9b90817f3a405dd4d8c4aad3da31cfff6b00b05d3350c8e42697f88392496b1092f5b5)
(pk 9 19 0x20a7832c2ce80d3cb49f2383de4bfcb48313a4c5b2b3bc2bd4e245b15a0ed427a4819ef710750897a65ac5651e0660b88c9ed600e8abc255791f3dce1904f3bd751ecf4fc05a7a68d3af0678a81b5459cbcf41dda2885398dcb2c9432cf19bae4fcaf1a6373b96310cf3d0606326ed0463a196b5dad5d75d46a0a6c0833ba822b494de2ead6e0ebbabd1fc4ef0516cd1d16e829a1680d3689a7ef02e459060b4d43af4f2482e9a4709158936b195c781a4727b4b9cb40c5ac16a03fb406420aac6e7250ece482e33bb9f88dee29d3247cf01800faeeaff1479aac6425d51e75c1749a6aea3839e085def9905a79b0decb71b0da8853fed0b800495970245d54c90108c068d333a77a680c9ee71a72a84a2d05906f70fdb014dbe7a8a7e128ccfda4f16c2f74773ad678f13cea6867e74e2595d81751ad757e99494d556581d132bdec6632c468e3485d1dacfe35339ee74fe7c059913c9f4d7889a0bb3f38bc9ee6a8e0b46dd00b7f6e900be5319c14f4dcf936ea38ac20f88967c2d6f879fee6c797bb854326bd60a67320b02c2635ce1982c1c5826f3e06b9f829be20a0b4fb56d))))
(br 114
(pk 8 19 0x146042c9f1aa7ea713f55e408f477fefaeda5d701b1dfd8a07697b05a89684cd00c6ae2bad8ee6d6902f18b342de4f479ebb485d24aaf2d20b51120df299ce923668cd5053f67ecb5384bca4f4ae44a011e980f3d2621c628c64bfea25a8b249bd80cb924facd2f5630e417788b6270b2782557fc11da746baf2da921c80d029ecd4a216a482dd4c74fc2431cb5d782346daba5d38f5eaa7ce8789cdfeead39e4354ded4d1ad124d763acff2623d69108893cb402c8e9a8bbc18f9eea128e4370994dd444c3861e8f41121545e8ed334d478aed8765816a284ef49883ef49a8816cb7154504474a637d)
(br 104
(pk 8 18 0x1a00c1f7b2384f07ae4fa05478722da4848809f7ae32c4302925a1216a3d5df4c410b01859558abff21eba4d782d30fd70e4561685a4d11562bd4417559f42c39158482d0bce75eba31ffcf03a710c67bbdefbd7ca6311585a2c4ab1625bd705ccc0b7c467cd9d3e8b2f13ee79b93e09f2d0bc00d10b974d055f8b28c2f75c2c39494d7a0fb6dc7767e0bfad740b1dccc2bba4d44771a6af809a65a004fa16e2bc535560b60bae5598b02e66d5a769f5eb2ac0b94400bdef12d0b976d)
(pk 9 15 0x1732e0b752ad9f80844771e1e5c5b7f9065592e0625ccc9ca2d3094fe7c1101b47e2972c49f09dbeb8739dc394bba9721655816352ad9f75fc427e96082e3308d26315d0b67c3318f5cab80855d5294abd182d744b68ca5a169de168d4c95984dd59f02754c5457412958eaeb2994e271d0b2d97090353a458c6ec35710b73ebada0662316d011b0b69f09eba48ab3433270fa6a80a1bd4120c7aed182c2dcdf13460ba0213e1eed05599b47d75d13973bc11aab4cef090d53227c447738e8d26ba743aa1b55456e6211e049a8dd62788488df5b51f3c0f7ded6d2234c0088c9f03794772930b7c42c16bfc893fd71e475b43e8e8c5b65c5a4f820acef98e579a8b7c66d102e03b44644c169ad30d3bb4366f89995e61dd75515feb16d35d755a64b4972a8d6ed05ba399789d18e0b4d0c7353ee467c4c432fc66a8f3bdd7098156ece63735f15c33526ed1558ecf8e8d8893bee7bd))))))))))))

def case_3_1_0_0_3 : List (Nat × Bool) := [(128, true), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_1_0_0_3_closed :
    ClosedState 279 (0x40260100000000000000000000000000000000, 0x4000000000000000000000000000000000598000000000000000000000000000000000) :=
(br 127
(br 179
(br 94
(br 125
(pk 7 13 0xf73111db75c26df4909039d771cf371cbefdb96d8498d733e7554553265a41cc4759578e038009d63737c2acb7148b1bd571cc862a26eb83d2e6b6fdb27f22f65f0901c4e0a13d57a3cea86bd5138b6f57fdb09f8e92c27ac61f48dd44ad55719541bc7af)
(br 123
(pk 7 13 0x4e2e07a2ea2d4909138dd843e51757bf17aa2021f5dd551654931c6f49fbfc84eeb8ded7e9889fc9e422aed5e3e67ab48f3aebdd519f87fbd47176b3fc2767bfe48c2af75debcceb82d9289d3217095fe457985b9980b5f1c0d495adfe79cc9e59e6f9701de572a275c7def0c52ede3176b09308b5ef4993ea65ff78985e4c0a88f4ca952e247ef957bfde9157)
(br 120
(pk 7 14 0x55578637ec2be6f0f62e23b6bf81cf2a20aef67dd437eaa48cefc160fe2e2fcc4e3c5c29c6098556abc136b80e7482e7ce25a2aacfb6b635de655baabc2416299c77f3c01b71fa51b177106ed319b7efd5ec5c533c9f6b6d8babcd7d5916d05fb5d2624f560e6e270f379e4136b82ab406734e5a68255af2ae2f9e0781ffb5322fdae1edbce607afcda61e349f5fb)
(br 112
(pk 8 18 0xb3e90c480a4e2e6f7ec980e82bf9906238e47b4e2f265b3cc5ae3811436fe1aa47831071f37fac678fda6f7be4c24bdf93f70f6d60de5efc9857e185bcbd8dd7f7603f399977f85b67abdb60b7e73222df66bf58da2d9e9850123dfe186ecab57b282dfe0e109bd6ac9f96a023e0d5ef6dcf99711e1ca8ccb4afdfdd5e03b4cd214cc46aa2bf2febfd6cf6f25d72cb5137b6dfaf79846b3d7bcbd9bc7a62bf2dc9f50fddff4a01d2657bf7c58fddef40694790b9d716bdf0332ff7a1e5bc0e2fde587788dc4b263305b3bf57bf7d20d5dfdcbf7cbce61def996d0c3ef37bc8ddfe077791)
(pk 9 25 0xbf13b0bae7ee0369955fddaeaf15b3fe1511ef7b7c617a0464bff2c0aa8fb306406c2ebab76d0d15fe6b9eedf37def7f9bc5f8dd55eed7fb3d0f5f3686bd55cb4c8a311275539f2ad08cf1aad79723fda55a316b03481fb368cea87678ace717cf029b6de78b87b51e1f18baeff2fc4a7daf78dbf367e2dafc71af9febfc64f1d5928c2fb43c07ff88cdfbde1efaff62d2bde8f5cf6356db6fb5d5f7e6787d5e1f8c7176dea3cbff6d5ebfa18d5afeeb81aaf2735cfb5e86b8fcf5d40d07edb0e5e2ff431afebeb9ef0f1d59ee952bcdb7e46e6b9d73d3c4f78df6bff009b1b691026bfa21840f45efeacf4b83e6f5f8071884a72f797d5ac2c5d7f2efd08cb68fb7ac256cde4fc7f24c3e371ec1f65afc62f7e2fd45f9c4ac67b3ca6bf188cd9ff301a478ef56f173781d073ea88862732b6121ed8bb6c6ff78be312d87acfaecdb55965f842becea91efd0fb8fcd273c061d19b3b7f98dd96ca12694f150376c89eb59d392a8cc334e756b51ebd5ad5ef59d3980aa7eccded1aa72bf062dbb62f6352f95bf7e2a091882504f793bd16afcaaf7b6dda4cbf999)))))
(br 109
(br 174
(pk 8 22 0x17fc7d2acc4a55afebd9b18ec6d1ae32b66f59c9c062e46ccc1566c64cef36fed349de165b73f39af60aaec4d907d74cc6ab8ef17569ae71c1673bd3e5a6ff275fc0b79c26b3bc8453995b7f7e39485caa5ec6c3eff0d59cced72cb1be3bfd5b81c5cf4de82fb41de2a6c636aa2348312ab31bff316b62b54105b7de44ba41a0266f3bd27a3641ace01ba4f78efb42dc6ecfdbe73251d6ce26c7c7294547fbadd767d7f398ce1be77038ba0858519fb46733dd21b1f00e70548aa082963b631a6f57af)
(br 111
(br 151
(pk 6 14 0x6c93aa163f784c6ec251e0e0f9adbc9166f09e9490c2ec7fc0ec66bc01f4aba1bfd5a691a559828fb8ffc0f5f8b3fcf42606cf76cc263ffb5c79467)
(pk 9 22 0x7982790d2b7751a8fdfb9fafe073c98b793ed1dd5d58824387e3b375edb0d5d1a3db635468fee304c7f00ab6c5b28f6d8feff71a33d6cdb750feeed70fdb547cca22afe7781c0d05d5d110c1c4a921e8fb8d7efeffe0f9bdc719d24bdeadf688ad207750f26e3f1ee0eea4a81032213dff69c5fa87e775039e70023e8d78b8d7ffe1e75fff8452c6b3e91f510ab05d2f14951c5abd7807e83a4de3325490f3266fd38b5771fbc3de1fa9c6ed8d45255c7fc04452157ca33ce5841a73f6d9e86fabc023487ee2d1e6d0cefcfb5d7e57f06f2c747832029e009eed1d1e71064dc796f7b328f3b35d8dc1e3f8336701a4647f0a607659ee26b70e37da1e9fb08da595fcf5ab1ea4aed67c3f87e7daf2db0202d28cd8cb20a31fd7e3ad1a697f9dfab255fcec3d0fea618504d772ed30e2c298980a33857b18ab8073f4646935cf47e367f5bd79386636d15389456d4fe42f64aca016451f5749d50e41cb8e9c0f0f8cd251b7ec2550e23e5ed255c6ac72237de3f6daf15e615da81b3afc0735e3f3683f929b1dbdf1a0f032bf56c9f17))
(pk 9 16 0xfafd85bed7795787b1bf260e229c6937942a1f6138cf5bf5e3b13c8993f1c1e60721787ca0aebd16b8f3cb8b97e107ccd73db63d773cd7ec2b5af8d195c73d6b87b2b8c387b19d13ed69b9ae596f7afca29919bcf5b8b822e569afc7bd854eff6ff1f17019bc67154def7bffcce3b28dfbf7ed70f5f1157e6b8ef5ec1f6d52757b7a4c1157f56cbda13d10baefb405915af30e57bc95eaddda136d993afdf6e9e3b29d77e80cded37bc4e6b83bceb78dda396d9baf5f1a0b35e9c9ae27caf13795fa4795f93a89e6257f88ad2454f41aa35fc7329bda6f7b173c48aad4037cc4aebbfc7baf01c687a64c5c0399d1a277e9af94bf05a0bed012b8f9dba420c95c5399fe1682bfe3b282c60b6f87bd2778cfdeedfcaff8daf0a763087b09b3e5f5f9a4af1f9ad0db6ca7ab535fae6d8946b8b61ecc207578c2f59fca6fbfd7ed33175fa8d78d757a89ebede3879b0e567c666b0f6670f398ae7f7af39a082c66f79fe6d98dfab0b067cfce724e3857e2c7d5deb080ead65398f657a89875c87b6597d6bba6466735fe2e140fcbb1f065857e187cd46bc7a6d57b7c399b78efb5ae21ab8ce0ca347b2bc26e339aff17f5f5)))
(br 114
(br 112
(pk 8 14 0x2ab0afdd762e92ff127e44e1b558de4f4174bfebc357a5e60b18b6a542bf16003a44a418cdfed78be795e139137fa9d843dbae3496dd7317a18857eaf177bc6295d2ff6b1eb19b3cc5b7aafc6cc8b1bbc9bc6fd214f6d96ff1ef0a3cfac2d05932eda37ef8b57bfd1a7fae462f34af479168286d96f2c3e96d2257bc9a5e7b82ed5bc59e07ebd145282a2a4ff87bd020aec5145ec8ad19accca522bc847c74b6a1857854e74bca19e43e25ea203e26c27b3af79f3d2811f7d2b3cd6fb5ea9)
(br 130
(pk 8 14 0x5b05a4eaefe5f9ef39bae07bca9c944ed0f60cada97cf6d0d14c5c92c18623aecfaacb198de2e1ee9c941bc3ebcbfb497f416f1a756ad859e4cdd7276b06bd2b0644d692e35cbd07adfcf2975bcc7a93831ab3dcf1b6331bd2867a47af8b2919c76cf110cf1735d455e86f30b1ab3d496599abd7e457ac757a455bfa5d66bb858ad2eb578f78d28de60de6bbad4e66f37186692d2bd954d77bd5ec3e016d856d)
(pk 9 15 0x6135d2a6b568078ef6d16ff56861ad1a5b0560fccd1b8ce353bdead297eac4537b59245af31831bd537a8b594c301fe955b271ba8b7c6af7ca100f6b22f98d9e91ad762eb9610f6bf1b79a675606ed7526f60db45393915ab1bdb436a18df8d5ba5e65394ecf1887cde18d68530dd79923c200e9aa378c2b7f7f911474e5922ccf0a69d9f8b86d099ccf69c3db3c2d51ee56cde226cdf31737b463d8c3d36e5a9c28c2ebb172b6f2b7f7e99984352cf60de7546e0b6622b46c39d87f6b8dbefc547fd55fcda7f9b715eb9fe2a89ee94ec6c9de915ef798d5a29eb8def1b6d1ab7af7bcc6979a18e5ef6deb834d5a1b7de618b4558ba493bae7bd9bfcc8ad61d9ae1ae5bc1baef50816a2948458d20c95c7fedf33c490c71656dd78edff7a38cf5ee71915d88ddbe8547baa9c538b7d6bfe3122c6955fe4a6385d55a3dfab67edf4574b685af)))
(br 99
(br 151
(pk 7 16 0xa3c8abdfe62cdec64394bb2d50f66fb466469c3fd0d72fb5968f2fe16e37b391e228d0cbc83a96f81107cb322354baa5c51e2d96716f16a40ac59ac5bd41c3e07d6703f9cdf5e785be82611b0382dc1ee5966e6f0d837e779feb2b7c8bf08346e384df5e408dcc2ea930b193db565ee97ae77bed01fc9157)
(br 169
(pk 9 19 0x13e50bfe6a70bfeae9cef015dffe844f8309c3e07791e41d966c5fe1de6bbbd534ba735527fc7fa12bd2e0fbed0b7917f7daf2cac383868ccde56e60c6d96bc9daeaf0d8a4aa63f8928414664ea202d797f494ba1bed7907659b1015ab07199ab5793e51e321202da491e26a98910b28a293bf85077e9e4af75bf4d5966e49c9786caf120a931ba72a242ab3d7a3526d3ff0e5394bd5796521bfd94af4e5e5947c1c21af057f8dde5943f6bcdbde451a4fe752950aa2703852908dbafe6ea2312de5991d672f255113ed57b286f6fbd3dbfd39f384655e6113bc5b13555f4c86dc14039cd966ccbe01d15532fa6547a4ff8b60b6f7a67c2a713fe9631a6f2a73c2bf2e33f053796dfaff0ff53bd04c4522d512288bd981689914cdda31145725785132c8c5e10394eea6f03abd44b2a413979ec5b1ef930f8885db2e235351822d3deca9c9fe070ff51b9ef379136608b2c4de134a903a5e7b71e7f8d3220ff53a3ff6bcd24b24f8b57)
(pk 8 15 0xe6423fc89d76931cc5255ca4caeb8f31adf5c6e3f81a4ecfa1db0933f7e885958b2767ab549b411718486c4b69c94a4cc82e42fe623db73d8b4849705c8db8ccc397f48678dca5ad265cf7bed20205f2aabde2d9913dbc2d262270df676d91dedc5822a3eb67823e62dbdf33fa12f3db48b553413175293557f208fca307d502f22a96d04ef49791874f6823fea776bce2c7f82c58d0de4fe79f0f8327526d075c2fc244ff79cf751f6bc9d736c11bfb36579224175797bc6f6ade48fac17cd44f2cf651573c14c4177e10b099b6fbcba91647ce75de4d244f775659557af)))
(pk 9 22 0x3ed1da64572b6e34cf92701ba80edf1d8ce469ac2e2f63270da4e0d232eb02e30b5be360b391e9fd5d371b7ad6bd5a5519abcaf32ccdb5fe8d25c667f9b529906cc36d5b69480e4d9ff70a65599b3e7e37c8a419cd19035264789936d58d57c5c0af2f0dab20c1eead22d19e5401997118df1097c5c47281ab42168bcaf8899cfb4357a45a12a506ffb1f8af87b970054288f570fb42e0f6d157f04e25ca2aaf8899c05517daf3830f70a17c2e54bccabc0df84150d7d5dde17c2a5d8317fd59abab7f468955e0a4212454bb4bfde50c3c420a53d12ab4a5c16fe86bd851a3ddeff4ba1caa921bfc2f8de34de868a77825ff379de4552af258419abfd60504c169125556f9bebe35830ef6138c1542af8b4eb68c442584daebc6bae53a877b0e0c8abeddb4a8676507b5867b7efcaf8d5a9adb52a7360cc217b46ccd0c2ff540dd590a1d783097ef7332133bfdf682a992015b442e305652b6368d7fa1a9070a1bfbb06ebe762a12df22735ad785fd96bc9c66234ef2722e7ea751038480e331ba8a34d8aa07bf83dc6e3f38d5af3fc0efb756c216d7)))))
(br 164
(br 160
(br 120
(pk 8 16 0x244e08f12273337c61c4aceda2f93922bfefc9f520c4b427755fef9d53e48dbba8bae7da422109dbe754f9f4b782a0e105eba77ac92f7fb8cd18076ac5f1e41f190893aab65bdb303ec23b2b64f89c6fbf11b62550c2be7af1b75513c2a652175e04ca12ada7fb6036b64a7d037518bfd9ebe37f19494db848b46f9b998248a0922a7fb6ff73024ef6f2f6ba7533657fdab5f982ecc5bf6a2bda3ca03fbeeb36ebbff736b36858cbe638c663cdf6bbd3f4db6e6d5f8df30afc1e2600fccf36167ad5d57ebf36e0efb5d18ee5d3783bfd7e6c2b53477ebe02e06d65bfb)
(pk 9 19 0x1f2d2afcdcc4e0264449b4064f89d7ea42ef984b58885ebf0b69b76ffdc8cfb168ac03fbea50b3d7313ca90b3e7784b066d07d559e08aab0046ceef6bf4905a1249e82e72a7fc6faf9ebfc62fcc1df7d9f05c97fb98126f24cb2ddc6efd7f84efbada8c5ac75139884eff12b9ca88b066d01c33d83c893e277aa61862dcf8c4420df6b8ffc24e1559551378a95fe2cbf77d845edbe1bd502dafa3222eefe3efc71a942f67d5dcd5af6452945ecf6044cf1ed6e61f71a8e5fec5b7c24dfbf21507bf586d43fe28d0ceb9375d8db8d88703fa1284a1baede47cc3d2da6dc799196f9e96d36fc686fffb016c3d637eff3bc1b911a87d549f13bd526d0c21e094035ddb33465935a469fbfd34759ac6b91c3aaa5144b26b77a6aeef934d64ee66d1fa6f71e38477cf63aa46ff4d1b1042a9fd50a274d9b773043d45ef0e6d2055a37fbae778ac16b7739ef85b5297b83db))
(br 166
(br 97
(pk 8 17 0x9c6c307be1e527dc3b46967469941956dbf029505b3bc0a559e191db062f047b5a187736ed9b06de167e3bef772971a343391d5b4a8e49c1676d0d8a19483cefbb82de39d894bab777db5833b694ab69f710c23f9eb773687f0dad695711d93baf1c717530fda476a0e167e4575e386e86a510d15053beee91948a5bb8932948ce4756c5205be37fab47625e864a5222ad88979ee178e12cb2b7e07e4738d5b04aebc5ff1ada1c2715fa90387fd7e1ebb1b5e96b2bc7223fff6a886fd6623c95e6a37b10bd54408d5ff54b84440a6a276cf40dd3ddf1bbb4ba0ce856740ba89791c5e861291fff0638e187e0df7ce2ad1f73dc6a0fe34eed8df852ffa8aa84dd6b3bcbf6f9e9fe67bfd671bbb443dfbfe39be67fb73)
(br 169
(pk 7 13 0x3eccb556f87cb21e6e711be454379d297f6a0fc6ffc89cc7a0f229f71e996711b57707ff89f07c7093fc0a6196d9b064e07e1e38d6e122964befad88f134aa1df9e85fe59c44d2af08482c8a9)
(br 79
(pk 8 13 0x7df1c15b3bfcc2fdf2dbfcef3587f7c946ded0fb8dcb3c759cd7573c25d436f53ee6f399c41c2a7ce17628c8cbab07be1fa7e4438e52d6e36ee3b0bd1a67948ff2ae2b5270138e13beee0fb5aedc46d22b50debab507f775d8fee256c1fc3f8ff1c670973aa07786ded23eee3eeddd676b0fe3709732b6220e67f111bbaf1ed7152feba7bbae9225e3fdcc71751bb7dacf78eca123fdc54a7e9f)
(br 196
(pk 9 19 0xb62862d83c86a6fd831be3b60dc4cf43bf38e23cde0fb5271c7033291d8319c42cad60f67ca5c4133db54f88e42217a13ecff36b09730523594aec52ad83e1ae8fe358692bb1c7f3494fe6dc79ae83c8fbe921796dc42438f1ed53ead37c60cda0ca0336ecb13e530cbf8a5fb99634b6e224bff8f6aad271be1f83f2d9d849b59e2feffd5b2b3f43537e0503f82acf3ddac2d87d9ff6e64a2349c43537e15b5aafc15b7cce65f93eb516dfe5a89ece03e34a61fd9fe60c75f996defe8088f860df7f79bae925b0ed830794cdb8de255698711ef3476c34216c5639afdd760e6dc288336962983294286fb78e8a862cf70fc1e0c86aa46bc1b880337f1ed49c3e0921f4fd748efb6b2f63f8ee491091f8ef32956c1ee203cf78f6a9f028c6d23d0c122da47be2995bf02885e846f996c9f7ffd84b9e53)
(pk 7 13 0x132b6131ada27c33a549c6a36a1dfc903d751abb13eca848346bfd0efc4c1bcaadbde6b5afd83f77adfe6703ebae60f91b06d65222678ac44cb044e6eb1308beffe39889fe00286e347078281e57be11a3f71678dd6a4fc7234675fd2371679d8d66c33a39489f159b42b68d0bcdae2b527149b50efe496c4da5883b4304d3ecf712710c5beb629ddefd6bf7e725)))))
(br 169
(br 130
(pk 8 18 0x7fb2afbd127d70c1783d7e862f81ecb340f2bf30bec587fd873a503ffdeed84e16d0dcc711771568c06bb3eebe221bbbcb23754c2f4d22b46bbaa4ddf13b9f981e731168d767dd4e3bd010bc1e6cc7321dee0c0f3982d8788a68ef4d5f09fcd73f312468fcd7feb5f26b9fd99c228ee3607a1c95d888982c137a1fb54b2921b76743abe749b8c4535e3fe3ecb6877ebea4c190aad44c52df0b37e367da6efaf9dc8649529677ca452bf7bf1c444be3727b0f81557d6193cc2f5f8b5644e265133f9a2b22b6ca4530f0df4952af8b3a95ee222c60bb517bd3a9756a17c5f8ccd2ab7d0c662713f53a1cd05ef706e7c7)
(br 184
(pk 9 20 0x4e715e3918195fc6f9ed8be5d07b467a3b32fe33e7f605f540ebf52356be39b56dfea632aab385e85447875bc5673950f6c1606eb38bf7da3c189a0fd5807b465b12ff5acfb6674a8589f43bb06baaddf2d897a942eb9c9bd64e4e2b55289b7fcc7d85434a8870fd4b7fc747060c6edec8c82db140b983e6a94059a2b238bfdf39e32432df3404f4a501f833be7b9c4bf6c5b664fe69eeaf8e0b10f5f03c0f16efc9feac1bd7c3cf45f2ecd73f3fb0906b68d67ef3af9ee4d3789538133899c24f71b52b2a1dfa933007ea4fdab0f40bcc0fcc648e6e1e5b1430c64dcb61f52a184a90ef6277e7a6d80f371fce20bc27068114df613b515bc7234670de132c5c64b65fdc719cef9b7aa68c7adb16d0eaf98a433bcf6cef120dde713bf5f294f34d3dc1a34ea9bf65f89a2f1bba9bdb8c26bf591367ba70bf34dfc1b7838cdb93f9a67e3b9a1)
(pk 8 15 0x38b6866ef17f9d68558caec1f4b7eb20dfe4a87b608beb5de0a9c41789c404deda317bcc36eb6f673ce1e0cef1014d1696c0f123cecedb37503ab7ec16674a806dc8fc1a6baeeff078e6f34045a134a9eba83e19f6934a9ea49f574712f8f49b675fac4660fe71589bd8cf0545e5be39e62fd7dd50fec0f1096e8159d0f6e46134b7b6674a87ed1f3efd85ecfc07bf45ef549e10bf27ecf44ebf9c62722554e6be2c9341da23e67a050b3b67a1ff7230b3e6fd4d03d34e7f6674a9391382d49be5)))
(br 79
(pk 0 0 0x0)
(br 175
(br 130
(pk 8 13 0xc6dc4a0906dd6ddfe87543ad51783d350d1c8649aa1dd0c146f96367dd6ea8db3af77f3929bb8797b1dd9f3b4367a2bf63302d9bf6dab0f4d71a488f11522d8ab61309116ac05e5bdb3213789a5f590da9bbe2d8a2a128cd51112f9ed8334d22bff56a42db8d478bae32d8feebe07eef36f6c47307fb339245b43022cfdf2b29432d4a5e22749eb78a8830190623c3c84667386cf2903f80f6d145d2382e1e61fec66525baa5101e157652e3ddcdf2d887aeb8d7c1aa2a0b6dfaa2f5db8dce69346fda8c4661e6d490b36c5b66d25e0661e9a6dc640f2fa0ca61856456dd2d1fc7)
(pk 9 17 0x9558bc575b6fb0907bfc566d0bfbaf241fc748db70c6f99ff667434a83871eeedf26b9fd9b4a4918864a1f8b69bf647db1f673338ebfdc6a54a719013b7e60ce19cc0ff604ae6141e05e5b0943db91879c691c876cda674a94d5ca71dbe6acbff1c1e12861c7fb19f19293c5c70784ead9fd51b61cfb79a4ba84a190c25490cf3ac621b6fede6bd96c5250d778f5487e745446f9afe0eef3ac65efec6caaad6ac4bc3b96d0f8f34bb4d38e4638f6cce9549293193988ddf6d9cc3f5acd4043638c4bd0f6f773196dab673457ef2926f5ab40a21bd6adabd5870ad87ed5ed99f60f351c1f8d9ee36cf2c6cd43e36ad8a1849bb98e683f52fb6320ab515897ed9b7c6335612b51547f346331918c29a9b6286733706d48f3730fc6ca4564d29078b7abfb249be5b10ffb430b686a43854e1fbc55a11a6f697db1097ed9eae6f1d7c0e7d6c6c47bceddf6ccda8626df255be736ee630add2a1870a191f7ce610e6dc7a99d1))
(pk 8 14 0x11c67678924725e3b584a69adc6337dc8c9bc70cc812d0bc7c553591521cddb1af8e1383732902473099a1f26e0c8aed8ce3284c5b0bd87520ad83251b949e8f4da75998db327e86f4e7378e441f73dfcc2faa4352d3812d3edc8c0e6d2153599c7a3b3cd013d17c5f5426ed992f6de398804a1f0f71c3fb02faa337a6f9cc0791edfa79a436de3848da0f528254927ecce9f))))))
(br 114
(br 184
(br 166
(pk 8 21 0x7362e766122cde1f41019e6c6b06758527c5635fceceb19c6338319c3975d010a3ac9ac194d691e848f549a136787d9ad62474223c34f8bb53e737913e731883262a4fbad8f6220081a702a80a1a107b3c58a4233bed5904dca7742f476b560f0682c6d51c4072db386fb21ba0ac5c234b69b7524157f3ef76b9ba8e29fdf3b029ad0cdf0f087ecd69f1ff3037b8f9c32ce7156b0e0b4f6ce0ab66f706f9a96350cc46d8bb68115679b068c5a6b29da070a7fcc162869ff3aa476f7557)
(br 157
(pk 8 20 0x2febf5a730d65a0354e1edcc6cc2f3e631aadf3dc267139bcdc6f29575d245f099c4c256ba2f10ea839552ffab2eafe2fad3ca1aeba988a756878bea5e6c37e840bd33016582ebf82d6fd6ad6d71dcb4c552b5f9b428fa313980fb975189cc9f0c4e64f9bdd59cf98308c2f0e2d8adf794dd70f61ebe73359b456d5ea569cc3da7f6d1c16762d381bb9d387d6118b3d4eba1e1696c2e85b99f53e1f648ac8e1f3ce47ad0a1b99ef237d0048e31c7d8ac405d39b8d676974da0d06ecfde4869cbfae9b6b4ce47d51f62b368505e678c55ada4799e07b3d85e463e7720df5fcf7939f9afcda6ccc312e4db36852c8668630a1aaf34e3d69daa74985c5354acc2ce36397af3c5d734ff9acce4055f04cbe81cf31ccf317d57)
(pk 9 16 0x7d09b63ee02178869c4749ce43c2da950c66e77e365fc4daa2adf9b178bf363d23f564fc130cfcef78cdd27e23c3fe626dc97fb6a50adf69a306278a9bdf9a381ff371a944dbf7deac3ac637bdd9d7e26b387d5aba078533dd74dd4a36c5318dc6a7c1db11e91905bd38afc02acfce6db14d8bdb317a10cf592f92996cdec159e9b11ea55d84da3ce15433680c7aae1c5f6603ab4e2aafb8a55ddce2821f76f2d4e735322d83cce5fabe6cf2096a823bc1b3db4afe414399e851348f79db029af8712fa348f05b38e6b52dd518e937901fb64d5d73abe61d60505ebc50d9e0bcad755d841d8bcea11e3b1fe7ef367899cf053cd9ed39aeae65d05f34429abb793b01f35012b9b7aeddf9888e369f738829dd80cc40a60b671022d67d9d36e8615aebedb68627e6378f485e6db63b4e9c0150988f0f87bb6f34a82a97aa09e79e02d9d0d4abb086d8b54fe67a7da34a5755d847b7d)))
(br 169
(br 166
(pk 8 17 0x983596817f895292296c56ff57361c4326fe5fbc02e58d89970bc882d30cbfcd94bef57b384a898c67b95ffc36b646dd743b5bff2cabd9f4b7c69523d290a31d9dbed32ca18970755e63462604f6295d65be2b857554aa960dd565f7791e77a037cca5fe3490d9d9469511eaf709b1f0aec182d9c1eee2d35da0d9d7e469ea0b3f59aa7dbfc7a6949522b570f4569ed2afb94a8aac8ff52955e836e1364e09e05be590f740adc7f07b52c1d5208f463a537cb6c5cd8abbfefad0f7bf2d583052449c3db061e06fcc06cb0fd56d57e52c1e8c4c09a289dbe27f9f8b7268acd827be7717e8a86ec608ad82221dc2383270f609f4aab3d0c8e0a08ba96d555dd5de82782315d5d84d249a7a5775b50b72943d2f355bf956f)
(br 130
(pk 8 17 0x5fe9caef3d9c43afc67913ee909c60dd45e399387c261ed258bd396ac5ceb09a4b498e4d5d948ac9f3d7460e9c5b91f3c03e9c8f75b6587b4eea8c884662b5d57d33cc711fd96b3e783dd396c538bbed507cd378b06416db4aea68d98b1da914926a49342f492b273607e2f36e9c6feda6a0b4b2da6366921de6d4398deceb6b545e2cabafcc52417cc7417ec45baa2f015eaeb462ae9159148319ae94acabbe8fb1377c5705a4ee099bf043c63236d6ce6b993b786c33051ee0df659068c0557c5adf09c9576f5534cde7dc06aa71789d8a32829317c32595779be82cae46eaad382fb0a6773ec6c29829a7b5c9eedef21e4fef)
(br 112
(pk 8 15 0xde9338a320cbe87dfe18b4ae559b2d4a0274adb566fbef071e6221498d055ec5ebecb64e46224bd7bc6deb6da73f05c16941b88e93a6bd894e6fbbdbdc5fafaae8c588ebe63bd129246c34ac5168c6b2479cdd125ebcdfe3b8ac0c88f250a349a62db4e8c036f94fc416480d013b9fe6f23bcc0fff8dfa527ef17ebcf06cded1ed8b68633da32d8b501057f840604e3d6e8a305a6fdf4a051a66c33eb5abc9a64f763529ef71f8b7a0d3cfd4e0bbcd283dbc44a95b56796dff74a579895e2ff038fd3f7a9e95fe15745d17d632b2203e1f8d8bc1b05a545492b029a34aa49a7599b69ff43125a72cff4936f79965902ed34046311e6defa50c656b625ef2d1d282c0c91554def227294144f4a1e2dea9)
(br 178
(pk 8 15 0x7ed31fc9d7e21becf46e0256bd6b1aa112a8c518df85334fe1edbc551784de627f792aea0cfbebf40aaaf9c6f795ab107c7af389afa9cdb4d297de01d58adf388f5d53b8c4e80b175fb47c6ad53d66aa71aeab562fb83f93a02f35f9a5e755d7391ecc7a2bded62a9233ac4b3ae4c5dc66318a37ae1abe60b73de314c633aa87d76be15bec4d5f0fc0339df29525b6314f3ce6fc65ac471ca8884d837de0113931d5ab179d0c26c188bee4e8e3d269ee91bfde290c7c18ad7e52770784d9ca9c62777568dcc27799e6f7bac6e224d7bca7572b8042b695d05ae24e4dfeccee7b81331d0160c628ddf64ef41b9aeae61167bc4baf367ce471cd11b5957dcad1ecf1268cea44e6a93960e646fcdc60c636ad9c9bc670fef954de22b91bbf5f33)
(pk 8 17 0xa62e6f68d83678c1d39e8268d2dc9c3e1ed8b83ba322b7d67852cd5095c5e9cde2028a89b7ec1a951a7aff7dbee4e6c3f760c192cefa151b98e658f4a4e292bfa1ef6907ecc727f7867d9c28017062f275f9b190acfb6de1bd7c26827aa5135f49fde028d7f2605ef5dc2d32705e1330abd5d37b4645f834aa1afccf1cf06869962d47afc9dbc3da72f786f5a8bc4ebf0f613afc8b0c33f155fc5eb4cf0cf7537b998e7a6c65f4645ff78bd2a209c5837dcf41e6f6ac9c3dbed547)))))
(br 199
(br 166
(br 161
(pk 7 17 0x26abbad5549f29711a6cfe452691ba0476e222f236bafa5e6df5c2aa22708ec40b88ec262bcfd836f5ec3b6588b7cabe4e31b416c1e9496f7a4d60c6593fd23767ab3798bdb7cecd2cf269495d9ec1af6476f71025e7a2b3b679884ceced5ad7e19fa4a6ce314bf36bcc0d22a257918ade409e99f9ea900d3f546b3d0595504eb9adc54adabb4ddc46fde4ed5b)
(pk 9 20 0x7b5771ba80c266d520a552f5782098f60995b6fa2a9f1ac162d5c46c3f410646a0db9d89fe6d38b7c3f56d7e7a9f2d4daf271c18aea8262abc81be606c5d63fcdbac1835dd46cd0f8280d60d9e2530e1e336343f57fc8d0f82bab3db4c4399c4624a1285293686b16dc4f37fb9d533c3f1b29550ba5b0fb58c4532ae3e7c5c7d8e61f066ab7fccdf01f61d8b0b07c26c59636f9280b75e190ab7f17054d7141bfe0b182c8b82ddda36f883d71fdd5beadb6a7c1ef54ba1f9bdcd7311b35d7158759ad56995014a50d196eeaaf2addf9d837b0a6cb09d52ddd4691dead766df9ea0b063d68d2a570aed6e2bf31148f6de15cf0cd30e1ec06f2e2828d9b3f2d146737f80c8bb3e90fb7c6379879e8cf6fe32c736fe0a928c67a269ee952b4df6b0e5f8de3f714ad9cdbe5fba9cdbe6fc1518c1a33db4e61365b7d7e14ec459ecfabcae13cdfe2fc266f25212c6b85e4c609a771a2b6590b8c95a567182bc6fb5872fcdaff2fcd2c1aea95b4367ff82a3ccbff260df7e317fa54b3b4fefffb141a32e956a42d37512bc94a3d4a865fea5e66f8d1dc20d0fbc16ee7369bb14fab9b070b7db5e6570adb699682ae6da603f791))
(br 130
(pk 8 17 0xde19a8f4d22678ec45bb84c56a571938930fd50719ada7ade570dbd66cfb9d76adb105b706a51b5e6a73b22f7b7c223b5a8b38edbdef5ec71cd730ec454a52e356c2b1d767538b3bad4e355c2478e2eb8ad5b26a18cd4e5275c67836f6b27f27d093abe4bf6f06d5fb63d2539d826df364437de9d8b463848fbd249f0f3cf1b716a88bdecb378c453916793eda0d7a5254a660f53f9e223152bdecb61d5df7a8ba7a6da69a0aa535ba8a5432925134df98154e6f0b51ed2dbaf74a55c88f603b6dcf7bccf5f2918e8c539a48e3371cf6b13836aa2fe4ad6539e22ad816360bb4d5c7b6ccbf744e02c679eead755cf17)
(pk 9 17 0x9f0fabf2fe7e2e1f0f6829cbde0d9118b3c39d5089b188a523ef67e2e45a0812ae5feec488f66787c49e7b6efc8b7bd04df1ed1f4c6c9f09a721b6faf96ecb69e780dd2fbe54898e2705da5f6b49c585db8ca7eed5730469b67b4cde19af914e557461748d49e0a9ee5fc5eab7b4626f7300aff3312915539a722ebfd573f174995bf4103ce4b49c504bf55f46e9f753786d9652eb86d4e6f31811602b77992982ffbda4fc20cbc4265b11549bf3911ed5c0fe0caecf4d5f82397c6b57ccaebf6f1fb1aa763d3c2bfd25b8695749f84d9bc2bb78da5759f490bcc1ecbe1a487b8526ae6ed476446f785831dfbd390f7bcd6245f182dd83367729cb3ccf5c256ea90fdfeb047d51585891755391b88edbdf3275d7e69227bd709045ade22e39a2b66b3d5238e69b6b97bde8de475575daf068421c3fafd4ede5fb7760c8e2baa53a0554b720b798e632a5832b7ef3333cde375382bcfc92f54ab93f9)))
(br 174
(br 166
(pk 8 15 0x4132c4e374fd7ec5c79413fd5c8ad40989d3488d428d301c16f39d9c2bb8db6a31ae122da69f188d3bf16b7c0f6fb89e939cea811511c5b0eae252abc8877faec6b388227555f9cd151105bcabe90dc20ae906acfc62087d3e735f9fe37221c77dc55f8377109ace6a3f93f99b0feec39d64a07b9641ced17a4817d58d0a1e8bc2f5fcd116f9b44bc5b375dd1b72fce60055be1f0dbafde114cc5c9f9b5c5251afc4bd0541a30ec54144d75c5a0ada275fbacd8aaa550b3b5f6e9083694041a0d63131a0d8b0b42656c3ed361c9567ff1fdd1b3b4b14bb574ff22b4f8a03ef620d6279c3add79a922b8ed7f85636e137fb9150507b1b7419296705b3c6df4bedf33b)
(pk 8 14 0x412398e733780c0595f2db8becea98b4d96b9058a51c6bfcfdc3e3101af15a64edfaa8e78bcc15fe4a9cc9c62ae3b07645257203f8a3b2696d25a64efb6fc1dafea84396e3c7c2135aafcd8ec8a7200d27161b6fc4bc94c5645da8376598759da6aa728e02755015caec7eb571d87dd67147c2a5759def770d51b5d8df693f906d57c20564e19afd5a13ee2fb8a9bebf34ae88fad1c4befbeceaa3a724e4443e0fae14e4cfc9a5724d8ace8104a66ffa72fa4c7338b2d4efb54f3692e901fb7307cff2971799cdacba2940467fef3953624c2e37e54595f59fce31ce55c766fae480503ecc7157290bcdacb2eafe6d2fe140f2f9b7ce9c6b2fcda92339b14085e524f54f31aee949b4921f1136e9363990217bcc637f3ec730b7911d276fb717))
(br 189
(br 166
(pk 9 21 0x9a5b410187b27e86c5c4bdd4fb427750140bd7737b3848b4f80c3d934bf414ff9b78dc0bd83eeb8a0afd3ec1875b59646e350bcda56dc406bf4fb06731f268d57e6f61f0193ec5eb40322d7687e1bd865b6627e3f85f83ad0b3831b9b5c49ea8887f8f6c18fbaafc3fba8023dbce9ece237223fbc83b9b583711fde58057695b1b889380f8f69f49158b6bf751160c0c270fb177506f6b632929f3d064772dd347b5f8715f7f384c8a0a8e27f8fea51182ab5a6c4d422d9157d8726d02f490f358628dae160a85e5bc5cba3defcc5298d54c392b58855b4f8ba6d7dd7f17f27ef4da163d1f7959a45e4aa4a9ecdbbbeebf9a9644207ead92bcd2df8d6254b63fdd0dcad18b6c5fe8734206e8ee1ff338f0fcba6b54dfe0a1146a066929ea7e798fb45e3746afc6a56c3f54551abad5be5ccec0bcda760eb7514c3d8795cda388dd3d84e086c6309bd1163b69b2c1e75b49e82d5b23ef)
(pk 8 17 0x2ef92396c145f2fce615b7bc94675c26deb8b9161245b24a044092afc2f27f010f5f0adc95d3bc5fca0d687b6986e0f6bf063ba7a0315f9c23cdcd9bc379b0e15d36e2e239bc7bd30eb479db4d04e3058f056d443b066cea633b60da46da63305a088759c53bd1edbc0da5a1cbdea56cbe821efdefb488455a63251e6d3b26e0ca3c16d5bc39cd531d6339e275902ae382739a56d6b804497da2b2b91c26766c5c3b0e7345b60d4efb4aede0d46e6f6933437dc38323cadb5f927))
(pk 8 16 0x31ce78bf53880d7e6f17e1eeb5e69f60eab2c6e3170c5f775c5a9c4c7cc6f544426e012da4df87a0b3ee4535b7ca398b87b012906f378b6c5a7ad6625bea37293cafc1940bfcde17e8e2f4682bfc3dda9157060eaa6f506d74d4d63bc5cdee63ab063995b38affc9d5f6a82f01e5b2f77e571c54ddb430fc6cfab79d5e4be6f31cfbef316582d82c326f790aca534167a3d12a182de6da7600fbfdb6f1b71ace1ec3bf36a29f6c3d71b6bcfce0c8bed))))))
(br 109
(br 169
(br 99
(pk 8 16 0x53f981d7412f75f3038170672ad19ed0075d8fab54e16df821ecbffe0380ead1629de4e18b1b1f718ee17ff04bea74a89d658ae9c78ccc3b6c6da642f78b54109b7d261e9a272fab72c68660663e58b8b0adb015b63ea77da470b65f00d0a097b46ab05a979e2c6f3cd8f12f7bd267d7dba41f0fd6a16ba3422dbcf197787f852fb9aec1916c33dbfb45bb50f7755c1bf1a891de458d4ed595dfe31e77ae88e2b034c7facb959cde1ab571f0e66dcef54cfb191d266f5d5a87b074085f399)
(br 171
(pk 8 14 0x5f51b37a9c4e0ec6a99abc8ef2d262e3784b392396c3e3787fd6ae2732351566ead37f0d24f55455e9c99f3cbb57e995d3166dace075ed74ce5f9a7fb8c66bf3cd961b6c1dfcd9465590578539a2f0a4d395aafe485afed9367a73fe3fd7ef1fdaf3ba8a22b48ef436568d77cf6d5c6533baa6b52f7320771cf9b564d6db287c10bac1de7777cb3b1769975a4f7071985816590184c3e925f5d7799d8f)
(br 187
(pk 9 15 0x7e14d5c0b3b49464713933bd63607f9fa9e34d2fecf0fc63cce37325f87c0602ffc8ef797d951479e5578cdef8d234be3b8a70b6d9de3e157fc2d4e65778eef78fd7ea5abf3228ee5b87ea71ab7b96e1f8583901c2627c65532fbbd7e48cca772769bd1b8c97f7cce1ebb11c15b6bf90d7f1de6ba877eac12f43b6e309a914f8b5fc3e2b77efc07ad4278b5fc2b098f8af7fe97fed04bf48ccea63dc7b6991dcd299718cc8e7795eb27599f3f1ab9ca181d5e57a22ed27788db1f4c87255ce55a3bbeaf620d441f7ff5fb4cd3d5a9c7e860707caf8d719b4517c0f31eeae31f8978ca2b3bf4c15b1e0f869ab1439db032bf2f8569ec7f1f17d4e2762c3ebf511802f7d58763139eccbe3fe01079b38c3e5c87d62eda519fea72bb4c67ea742a4575bff03ea7b949abd9d7e3f521ee1f85b6c276503c2a60094f440f1fc7cbeef33bb1)
(pk 9 16 0xcf1b98f01a8f4e54e270f80fd5adb52a29aeaeb40a9c53f9ab43e296dff85fa97bb3c6e65db80acb88df63c59c7bb1fbe373382d1a8645b50805ab575fab5fe378b292aebf56bfd5dc7ad5d74c5ffd5a3e07999f7c002ae8cbb5b2ab7d658f5f837feba228ad758f1f17f8bd68299299577d3b9e618bbb11f79bbcb1797bcc5cad0fc8c67df2b6fc3d7caaff3632297d72379e861f83f0f8dbcd0c4322b79f57d8f19fa8a49b0552770db7d0f9ab9c89cdc1ce7869d5a5184eaf53bfd65454879b7bfd2652c79f5e57c523323a1a34de22944ce865b1694969a1a9f25fbf2348eca0fff862f5572363e07379f7d63d87aec9c8d939374905756783ea2aff2463ffd7c4e01e6e138eed35299f263c22b1e16d4a65255cbf7e1a6aa831b38e7b6c0fb3d552636ea804694549d5b1f6ba313))))
(br 184
(br 157
(pk 8 16 0x651fdfbf19f55e4c79dcc38ccbd83c232c7877b67bc9d8e2b3d8f9ca9efc793b03b9def839f5d47b135d80ee26761fdf751b0ec3f1b49a72e2ad2295dac099586d4e3bcf1267d23eaeb57c990380ac391c07f9331954b1f7ead83379f36d8281bb1ef3321f84c9bd95b6ddd07b8d49f9c088595e414df10af916f23d8069164656cef052163c4cec2f8feded035a3637efdb62ea489a053b4d6dbf302ed37cfdd71bcf9cc99eeaaf3973)
(pk 9 19 0x32877be861f868ed64c766debe077b0f19a64bda14c8d6c4397c8c9efd6c933f6723bf28610dd2f65255a65b686ae2636a1878daf14bda4c77e31b6ca931d81fca187c10cb3937f140e9956d8fbf01f2ed8d85426cf792b61f21cf7e676eaadaf0dff3010eb1c828b635c36d809c8e1cc8b3a6db733f9b4c3ad89827be7dd05d4ec993591574847c1c1e9156b05436db288aa0a66d47d24de6579adb8286d15b7395763d4ee67d0fef1a42130f934e2e2cf67607d7728e643df218982cc8af0b16ea69bf5dc579bd377c7b4cec79f416743735cbc8b255a1d78f8850d3db7b1e7d5756a9c23afe5380fcd34af74a5d4ad752b310dfd26ba993b5ec5795fcc3b75cb1a357d504e2fa0e3d8bf07739b577ebd9f46eb459c6de6da428607d0a19564705654957af01f86cfae9160267c437145b058113175c6926e9af593b5347b4de362d9df484cfe63cdb6ca36af434e4770413bf756d0de7d42378befabb250437bd9903e6de6ca6f3eb5abb1e9f))
(br 174
(br 92
(pk 8 13 0xff412fb16bf19bcdf9bcfa6b2fb171bd3905c143ee603ee6bafb58b797a2702e0a1c5bfebbc60b176f9eb689f13ef101c12f9ea9570854b19de0b7f8df0593ae916551e9ce698b0b413b2ec3e1379d0416d8dd706904f4e6af5f1a0b775bcdf68dc0e475fbc98b977b1190385af793b0178b8070a6f71b1f6706f13b1eaf2509d266f476fa080d7e733b5a90aace09aceb24eea937da8daa67)
(pk 9 18 0x1033ddff17138ac31e8a52df69a35e4e315667321ad7e8a2351648bf4511a8aec5ad9bcba9e998ac1cd8f1f4689ca7fd5cd80bc5d3504cb32c9567036bd1a99791d6d4e2722ffcae3adff8731f37aba9c568aad67d326eb323815d8b83caddf89f56b71ea09bc36c2aff2b91963d3e5f11a132717e4eb5af753e852f1bcca4dfec7833826ae0f2b74e4a6229b5f4bedf0acfb5b8bd50df918738b89c6757a353276237fc6c63e9a1cb8cff1ce647337b7d2406275763d7f238bedf1d8ae162f87d8fc5ece141f68995b37b8c9dd4fa24ad53e2fce60bfe763c2df4f8c64581de406bf1f0d8fe0f5f95b3d5a93d781ed451e207451acdaab3bc77bed5771b3e3bc8202d9dcc4e077a1c5377e2fe6dd3edb32133bf0a8031385b388cdc894cec796717cd66c35aec8c7131eaa67469d8afc1e56c6cdbbe0ce26992b9159f3b15d83d3e3c5f4175fab8fe3b578af1af24745139de2ec8efe5fde48e2719b8d4e8d3e99dcf17f3))
(br 189
(br 166
(pk 8 16 0x3e2756e569859696ae6904de1fbf62e07c97b1769a7db4f349563691d6d2fda0f03e766f1ec943cea87bf08eb07b8f770fe5860d69faa358da36c78f84fac93bdeaebf98a80cb5b291de2e32d87c65354e183bf34971b9afd058f07c8c0f1f5d039b5248b5fc4e6f1e7cfcde82735fcdba4810181e476f139cfceaba8d231e0f6384b21e6bf36f3998a0256b710fafce7e635bc41ed544ef107d744ed7e73982521796bf3d2068ef5d128f3ac87b8dca7667)
(pk 9 17 0x1f6e2af2bf9c53c2d2438d1b65afe4affca6dc5d05ef049af9cd7646339b717f35ad317ea71277e1ee69b87c06c5c62f7e030f673ea62ea3c06ea2b6079ace78b80c75db30647baa03dc4ad84ce6fb5ef3b070da761ecd104e735c667f25727c9c0ac721fc13cc0f696287bf30687627cb0cf238c721577b15bd0ee79bbd9525fe0d7e40e4e935d0f93e157261dd53f3737a02e0a4b68398e5e10987cf577cc77bfde2876d5c01ffc7ee53ca5edcc92fda35b7b8c54fcdc6ca3e12472bf0fb2b98bb43ee63ddac301f15df9f69bcf43f6e463cee9960a4a69956749a087d8b8dd7c356fda153e273ed48c3780c770a1f48c7b24cded2070c3e015d34ac8a606f266f2dafdf878202ba75df8a61e5f89cb21ecef01c15ecc5c4e6f00df6b589a0d59da6690512b6dd61b76dd3f2641d7f261266f1c828930b674d75b6e0720b741cbb8bf9b999d8f))
(pk 9 16 0x2bd51ed39194ecfa472ba9ca70a4fe2ee60a6fc671bca6d3a948ec4f8eefcda01e52d396ffce2e7dad37bde11594175b719de723469e835732fe65a67da8d9a1b04b5416d3c5d34f4060976cc7301e9a8f1b1ec1bc5df69d95c1ede42be2e7d0187b367aa41c2b8ce1f85b43715a36997d3ede1f26554a595390ee4186d195b28f419c8be8cf5b691bbee7ba72ca3b81c6d6a3b01e095b06743b51db175ff20d5bc3f5a81c77005435b5435f0f83f82af7e1875ff9b56ff051545b435ff98efff21c0535fdb7f307c6ef20e676999436390575058dd6c720a7da0baadb02ffcf37e043c359c7d8b83c8c65075b756320d322ac54c94833ed7fa2e7e86db0c5efc36fd054137f89ad154bcea1f358dc36eafd0fe51bc9bc437e8dccef66b81752d87c5518a00574ab3c29c9ac6e590d7d9be8e4870fb046c360b9bbcd9fcd5dcd8f)))))
(br 169
(br 84
(br 112
(br 90
(pk 8 15 0x4a8770c8d9bc822b3112a3bdd094c8aefc951df162b7122a0849cc539bf6293f7579d26cf319689fad52340881bb7617a35947c3185baa36f783e16da6fc299f58ff082cd56f2e849ef227df089cf937a380bbd5d4e456ca0a3e091146a49f5f6302f3ddd6c7715a65a6723e0ed5f11b8b4ed3c4472db170952a297b1dc1695491c797b0cf160a9182f52a389b7095285def2c4e3d23f0a4bd3d6a53c3a42d9257ab05e091e84afa287762e7303c8c6f538b438d398e4fcf4be6f22c90f88a956b747b)
(br 62
(pk 8 14 0xfb447d6f21b6d1a0b0bda40f9685e560b5a52437c916e2e8f03f3da0bed7bd46ac959f906124762ca236072485e774685a17cc8d2e3c2ae4a642f5f0947242f6973c5bd2357223de2471dc7a2b37cccae78fa11ede1f3163d427782e1b85f32348f9f5f6ac8ded6532559de3e4cce5fdc862b6d9de996f1dea57da2132037eecf7ed5126182e1145a567afb532b2c39059fb163662567828f4ef4cb7873451dcbe55a652a26debd32bb52bd1f1fad8c826f754ab7dd5b1e2fb4abc377e9626f0dc2603af362e75661d8f17215dc3243529fbaff844ffa6ff791)
(pk 8 19 0x6c4b4ae847fddb43048b5314b5aa2786af16dc5a24a2cad58adef92af690845aafa376558f2727da0bcef09b50b4ef5d3b16d843397882c7d4e7170384826d5cd14771382f63bd1539de84a98b6643efd8e6dd8f755b72c527e07679563ed2ae7b924c81c4bcb148417a4956993be7bb513bd195be418b4f4ab1de48fee8d1ba4d4e9cc905c28e2c055390f68eebeb5bad587be71398b2d30ed582d67ce5e3c7e66542a94249dc277c53da2d18f57aeb98be1212a1dd23baa47b6cf1061791da5ab093285d41c96da76ad58b529282e5591dcd142dba8e511e873220d44771b16c905b4841af88a949912f2fa191e8dd6ac8b2a5b)))
(br 110
(br 160
(pk 9 15 0xa37504ef58803b4c3b78da89df1da246178b42564fa77ac48710d649ca1d57bfce09d641b6f67d6780ea8c537058b7bf77e906cf49b401272c545fb92b519ca8a1520ece2d8e67d31d47178ed05a12f52e77aea72b121c5abd7f96718a835c815bdb917d1db36ef57edba3397bc0efdf383e00bcdb8017a33b6deba2314f5ace9c8c5d59b85529458bb3f0503e230ce3c4e0a04c4e6e73e714562559870a39f9eadbb8d4b3943093b6e567ae37eb0e390521c361b49ac81c1638c8a61f7eafdb744df283193f31e7224aeeab2b6db1462a4df44a36f346ff249742f718e573943d6de8c9c8dca5ee64fc48bb0196cc9c8ddb60320d0ae8cdb4fcad64c1bd655ae8398a6fd5fc36f23b4aa6efab506cc299657f2b39a21580e58a0c242b557f8f4dce7562a8c56330c834e5fe179e90c0e462e37ebd70d3962a439fa05d2a39f395b0e0d)
(pk 8 15 0x4e31169deba92de67a183ebe3be05d6726ac9cde1ee5c77e0ea8de1584b16bb2e95f79be16d7416dfc3f390f616e2e7daa3e98a3744cc10ede9ca94f7b0e071679c9bc475637888f662abf68c06ea3140e1e89c8981ece03f666f62b9e1676f6d18b613390181c6383a2513789c8998e1f0f6273ab07499be5c957f85e03bd6db7eaedef50fb675d8dd8a80cdf9e2f65b712918ac2f09c87cfa2055bdd9c5eb55d9def707551c1e8b6133902f3d9ca4a9787ba21eb6e720023e96fa8d88e5))
(pk 9 17 0x31e31ef3397fa94a2a779378889ce8c9c90897adfec5d8f52a28c7b2926f2a7253ed7fbbdd431f0544ffca6f289ff94de097c116d4b8cb7b02539d2ff52ddcd2721fa26f47114b8943a83d7ea28f39f2ff528226ca5a2f7bed317005127bc64344750ff29b397e88e509fe2a869ec0a2214cde0318e1562e2d43f0aa1d50b993551b3798c0629539f1ec5d55fbdf954028bf4662ea537b01879ea28935162fc6a51b55120879c8dad54a5626c7c8c61cfa0197c1b7b38b6d1be8c65a30b39272267dd1942adf47a222277bc6c297b0ea27ac6734603feea743e4455cae8ef31ce3d541b224ef44a0f1de0307914519a457625dbd8222926aa6c615234d7363c8087341a71397cfab623754eb316fda262d9fbfc1427516ffeb1e13bc9f7defb7064d3d3bc258b86c2663a4c78a943dd5be9ab5a39445ef8ddb)))
(br 99
(br 112
(br 90
(pk 8 15 0x53a4cca0b54563c2eff7af48f831e17d2ca8d538c4faf7f84951fde46c9c88f848ab20aaaf2795533ece14f166f1f06de47d393ea64de3f2397b1159146d1bef0fa7706ffd941b12290ce47c5b05bd2ca3320c8df78fc1dabe006dd08bd8b7f85f48de9c91d04469b38f499bc8fbc2fb3c326f17e721b3b50bab16dc5eebb80e67eff37b161b70b899cf173390fbdcda8f850c585cde1b705bec66c8e16c935aa344e558bf2844de8218fe40e36833905107162b0bde54793fbff680eca1f6392de1f0a6b50b2deaa7d03b8f366029f5e4881e7b01d96347b)
(br 111
(pk 9 16 0x6924e9962f20b9455e51d305de694ff4352b56a982d07160fbc2a98b164bed6505ea9a4a720706b156998f1c7bc81afda1edabb902e8d2b2844b26f5398e5ed41015eb179de3efb508108fc3e2f54d24ee7f9de92a259657da1562f49c581792504fb42fa992492f34a0fbed65ca6c71d98f60b67785efbb2cfd75416c61ec8e3336205e92867705e938b3ed0ee0ed5290d1adb05da4a5491273ff0a72ca4e5ef0f623728719ca3272497dda45b1387ea1a5198d34a3bb2aca46c5842b3391f02e6f23c6dd16784442ca4e9cdcac525e498beea444e0d59b22a2261ec3eaf98e13dbcd2afb3c889fec7e1410facaf7bcfdfa01bcff4d79131d39ff498f79b51557e8de34af7e89d269c85c7e11414160743c58cc63c440d1530cced62df68cb106bcdb4dfab2070274441af31e6c15a6077e864195c7dec46d3da8af9d9f869480829de056db2a12941762ffe723fe7)
(br 62
(pk 8 14 0x7bc47845551c830b64255e93df250cc6428dfed18f229b778f494ed0bffc3f6882867e268dd379b9ea34ff54791a3195590bce7e6c89b63f73f11f7225e86047e32850dfa37458fa50e3cde37dd8d54dba22089ad6e7a89cff3caa9bf49062acde793b4ff5152a18f9bd8f0de8ecf434686ffcff71ea51effd698fdaf699b67a9de7c2471611ec58daaa1bde2e7df2417a94fd79f7a3bfe64f081c1f62ee5447fb1e2cf511823f6e436d23e7d172e3d04fbd444d985396a49f7a800adadc9723eb84fac788cf63191631dc29567e82e0a3b8596f4ff4e7bed)
(pk 9 15 0x14ab5fd6d981d8b4c9b607ff18e3efa5ef0f0fea734a25e072036ae3cd982e58e2984c7cfa933f55e8082ffe3fe02ebb82e49acce608c5ff86e25e7dabba53223f3c3b9fe992d0b45e4e126c7baa54ca49df6ac780ef794672998263d5342992fbeabd4f2442ea079c87b28a4932778868b1f6b3d884c39564e1f75f552085a7b14a079ed247b0680bd8ec79de370f61fb4a1917d4673047dd02224021ec9924d5e6fb523c9358a064178ccef9c8c787b75b51f9ec0ee8dbbee61c9d4bc3aef4ad2fdd4e01d4bfdc7bd39067d429301d5e06a9c58a0b97ee7fc28c97f87b2d11f32e3c25eba6f3fc47b4eaa8a7227227990456282e3ba67fee408f16aae49060bb489c8080b1f52f05ffecf9e14ea498dd97bef08993eda2bb36330ed594a1349a4f534a1897b5699223e849d192bb36363b7c09d2f55ed3660de7ebb38f379a6c5a9d32811ddbe6391271b19ef5c8af7626da6a7a5499bca75d066d44916ca832f1e1b1a8abc8f18dfa015b5eb1a690b385026abd2337d57c911036ab239dc116c78b2706959360aab5cae91e739e5b))))
(br 110
(pk 8 16 0x280b2576a94888265684df44448191896af3343e520e0f2eb1bafe7f5acd1127ca4e47d19e822fdf0f63106f676507a2f789cf79bc4e4c6ca1ef7c23cdeb85941dfa11e7331def6527f2ff0232fb834e5945e08f97378ad0c9bc633391399ef2a27f639cc5eb52da4cc73ad442bdeb51391bbdea2c70f7a309d6a18ea3831bad42bdedec3789d9e1715650704f9e067aa089c89ace6f5f32deb0f385c5b75a89bd26170626aa3847a8b8cc3823cdcc38478dad539a224e3c41b6c6ee32b0452a6cc70f844fb8bffa070ff8707c21d3da0a68a6cfdfb4475a495e51d562a0a88b41b3a2f7e2c0fe520ccbb6f788f08f13be11ef7838d59b86c0ecf2b2725e37dfeb77bc857d63145dca6929a7f96a0c12279c807138014e4dc2b1ea7)
(br 123
(pk 0 0 0x0)
(br 111
(pk 9 20 0xfa9ca99392b669324fcebf80a37cb0fa4bc6de153e9a4c8f0c644bd9e4eff53e5ac53fca77fe321234faa4cfb5955e2779f38fc4c7fbbd76071de17a95e544bfbeda980759d4e31be9949dfe7f2fe0a7b83063637f650a318bcf20a4e056da9ffc4dfa03f8ac3f7fa9c5e27c648a192722b1131e0ac32d2f0a4677a72450731906dc7769ff1f08bed31e3f915c60db82d2ed20717a180fc8b1ffe27c18a6c7079ebeaa9c7d4781c14e19aaa57f81cde7f14dd47b1949c7660c82838864e63b281960c141ccb005e9edfd63cfb6e4ef36e8b3d62a518d315a1912b3d5026c7b4d5eaaad08a73e7ff36e9c2b098cc7f06e95e979d6fdaf271f8a980f2756ed99dc0989d4f8bbb4869705f940bd5314c16919dc3909c274e5b1a94ada2d5e2c3236d8f19917064787da139d359c7e37545e31e05111b2bd8b559b1c640588d7a73e753ff9a6a70c58998ea769ae695eb0c80bff48c569743c1a720e3f041f8c60a2f6b28bda47b164bc132c95b34de3ea72f292d263d2e0ae7394632c79a5687fce8d17d50971f05c450cb158f03eaa9cb1fe7ff5f)
(pk 7 15 0x652d82a944f17c62c624fb554eb079bffe52b8c1e632808f7bc280e2a11795108eada2f3396f7be63c23dbef7bc9efc54c7d5178fd49b1ead238dff9c6106ae32d1b169ca38b90a3703534560f63c9f06045024f94395d8d)))))
(br 89
(br 112
(pk 9 19 0x18e18e29995fef59dd8f0f3929e3eb7fb1e0a1958f2d829dd7c9c8148e7ffaf3c7d5a9bc5b04a42ff6ae726fbf094abca363dcc1f8b4711edd42b1691f560f6d583d956d5c8cee057bcf7b48291dbc0b390407de0b757b58c91dab48d533baf82fc981a0b1dc8ef21ef29bc36b3dd0d91c3b97f2c8dce5c240b78b120136f45655f9cdfea99de5c37d17bd2e1f72bdea5ec7c314a3ba189229dea4cf291b0ef6b533c3bb46bb4f72963ad68f11d8059e8dbf016aae46ee9fe697fb1ef7b2ba856ff523e9bd906361fb8b7f6cce616eed752925dbec64d2f399077e0ed590adffab33c7bbebab285d36615fa1f4b375263b82d0b3255b1c55a181efc55dab1eafa27fa64632fbd576a0477218b71b996789463affceff63c86a5871bec029ed9e9363c8e056596e1be924fde7bd944c49fbd009459f541b1b9906971ad80a87eb234b1ef7824144c6f403fdcf79cce29767f85f5fe0b6053ba9484b297baf7955ef2dce6fb395f95)
(pk 8 18 0x2ff3d8bdcff29d7e3f4bb88780fccefeff052188d23def69433348c6c1456ff0f3562b43122602f3331e3f1b4ba1bfc4e6fc3cfa0adfef3ab12be51718f0ee32ff57340e124533a5c8dff15a1caa9017849390f6713ed50a363c32a4e8087b62e9aad5d3604a943f78cfe5fe6625d0661c669abf87d074045ed531dc5600f393789c777368efe68c7709272e6a2670497d757eb595aaff0a8e16a25e1e6817aece526ad13dfceb2b942961d673785a96ca97c5b294b8ba817fc0672510006552e6e5275a7354c3803e79bd8e93254a68d9c2a182dce4fa2730e2d78c737d8617e57bd8f99))
(pk 9 19 0x1b11bc9c855f028c8a8804c2a2f2726f5579d0a87af88a2ba8dfc641687ae852f963347ec527673ee82078ad75f428bcb8c5ebb9cef89cc139bc40f2b405a3277fe0def15dc28e9829e2e03bf17cf5ab5831780dff543c16ad58be0af60f9a14bd443ed58bdc604e7adbac0dca2f0f2b0df8b1e5471626df3a81e58d2e1e7f2a339137faaaf83cadce6bb5f9c9e48bfd56fc4c8f6c077e809ab51dabf3785bf80e670e6c5da31780289ce57cfa276e8bde018c4d069cfbd7f2e338ea25ab08b5617a682b66c189c6c420c4ceb512f95edf97ad834bb562f69541a721481f7860e02037bc1e0b29a3018be0b62f03e8c5aa085c54063925f06ca1460c868c5e077fa54282f3884cbda5477038332f75d4038c644e6f077bd02dedb7045b5d9ce681460ece27db19b292f2a56378bec59bfa8273e855ff3c0adb5fc3d88f971cc73273ee0c4d59921b6cde9767bfc3aa5f6c5ea57f9bc40447a953937b3c5eff45431974a654a97951214a3bbc424fb97d9e5b7f910f339f7bf6b3c0e1ecdeb552cba8dd025a3696522ef57))))
(br 174
(br 99
(pk 9 15 0x3cd44c46c0eae520aba53f0916ce6ae9f04e2209eadda884ea21f4e44523f36947170bf4e6eb939fa455c77e40ed871b919bdd49f13b480bdff043e9f0bb09beffe0349c8a91374b8db4f59aa7cd84c9fb4dd46207658b26b6f823fc281dd160bc227366f7922af5e48c4e5a4c74fa918bcc566d1f685aea6d0bc7d7423c14de5c82ce459df5726f4e7483375d5652d61a79465771fff82550fae53903a72ff055dd9c13f59df6bebfeaae58e551fbe65d6c7ecdfeb95f3112417bcceebb558ab54c15fe9217cb9387d1e60b772eff57d503f267d0dd76a26cd5e5920c49a721f0a75dc007ce5dff670bb0949f397578174989cfabbdb4926774baac7dd446e937931dfefb4db9ab81c90e37cdca995dfe43854d015e606815463b46e43d57912e04eec2e81577fa69b021de70afb98ef0bc805838a8bf77721f5fb7606bcf54c431cdefd1bd57918eb56d984a8f1a9b270c70b9bc087f32dc839ca4bfc283582051ace1f2b98e26417dde113dc8478479064bc05cdfe680823dfe25d761d5cda7e658f)
(br 94
(pk 8 14 0xb72bdb4deae7367cfb58315de67310eaf076f9cc4e9c9facf8cee3d3e5a60a3ed698e62203e90fa4f915c516b02eafe6338285e2f6706b21c1cde0a208c43fe410fe69ccb88fbb42fcfb5b53214aef236916d29c8b64567d2e479bd6e62ebf6920abb069935a7ee457bae97750befaeb9c44f8ba46c1b58855672727c6e639bcaf5fab58b852b4c5cb4af62fbe094fe96d026638dc8b23fc98727415137ab4fa0e2270ab2cad98ad68dd67498e2977dc5e644f84a9de6f131e7e58bafee1f58df32b393bfd260e3e66dbb62a92d24565beabd5)
(br 112
(pk 8 17 0x2737e5f399bd5e2fd1505f7d51c5d4a54e627c6a5fb3f2b3bd758f08f75dc1de47aaf5b37ac834b813bf0d65ff39f6e2e54ee9b65cc382f558cd8f5958bc8267d02f55bc91e41a5c3eaacba99acd65ff01035737563dbc09a051a6f6f93d79b0eee6135dbb336baa8f2f8712f92848d612ea5f7da35b1d6fcdfe052fcbb9e2e0706b1ada4b67784b9b1e7104f8b691b5b88487736ceeb49de9973c5df5e55e158da1c5b4ee13ec79c58bb589849ccff39a5c63de5ae549ea81e713e29b1b1ea3c47df85997092df170d63309752f9154717a73792a25d7b7f8e25ed77a327e3511e265fc69bc9ee40f3974a93ed654f682cc9dee67daff63de440b581cef0bc56f26f46bfc4febc9c04cee1e66da565555ed6e25382cd20ad3977913b9e2f67)
(pk 8 18 0x49a8fbf4f8b5d71734bc8ad596eb575d7e5f8e38b98eaf4f8272d75c33055f9391d828f174fe8c0cefd3e6f16ba891313e038506dde4255b1a413090b54171ac198b9cc6618faa1fddd6c7bc956661a57f8a32702467be5be2efb4ce976b15867e75956e375dc8f7f85613a6fc29efefb5e65c2befffcd944d6bb0980682d342f2737bad798e2aacebb339bc1e6b4bb1e03c93bf5d95b7531efe05ead84ff9f5f6a7d480faa5f57171c64fe4cc1583436c044e7d337f8e320dff3961cba2cca9b4de1bd5139bf2fc9ee4809bc837933f359cbf27c3e9bd530e3cc240026eff12f7301d9c2b1e3b99))))
(pk 9 19 0x3a6ab4aed75e4a95b6ad833cd34d626ef8c59153f48d354a87e783db328ec71edef8ea0db87b66dd4a86a9f9822e72266defa4c4994e3c6ef29307991fdd0a46ca991eb1f0cb2637b5217ad397552853665ab162734aaa4fda686be40ddbfa4f63787d76c70b563a4a05482abb4771bbee79b6e72ea29abb1e53aa9b50a817b0eae35a645b0b72feda669cda0729c0e9917d04dbb7832bf9255d4cada2b2bd7829324a815c3c1ed8ea6f7ac29d786ca0dbccf98832ad5ad4aa63ad416641c415acc98e9c8cd95b4997ac8b43414e4de0f9bcb4fa087578f8bede18efab507352ea4cde379f77ad042f49f9fe87375dd73805eb1b3414f60df7b188f638ac2edb195b6f3bccd60cd2aec8c5301cf589b703d57d4224cfa63839be642abb1e62cb0be2f9b56a53d41ded877325f2655e0816aebee0a39910b79f6a6576a57dd3621f657506d653b436f3096d8d9962a1055aecdc4bc2e8566672aee6c7abd4ead4f815ce16fa64765f63dbc5f6fab4191b791ac1dfca04149f57af1f038c58a6996f9ac14dee3504d6a9c6c2914c6c09ef1923cfe1975e341fa8ea09015bc3fbe0763c9f53cca355e18f03e537a9d5dcc7b)))))))
(br 130
(br 169
(br 111
(br 99
(br 147
(pk 7 12 0x51e7f554987275bb80c97b3f8ebad2c05c59a6bb0ebcf757e9bfb75d34c772e580978faaff4eb6780d0cdc79ff9fa332b8c0ba4ff4eb67a531083db4c3cfb94b5de794e7ddc7e7e6c882ad5d8715d6b9e42377eaa8f9bc442a1b6d8f)
(pk 9 18 0xd1ac51b0645626306fbb2da63f5f7366b8bc52c7e29a4cbf8cbc50259cdb3cd18c382858d7763c3aebcd76996736cf1365a9ffcd375651bd966cc68c5e77a69bd963679d27dbc12ec0cf7b7b7366fcf2eca5ca02ece6cdb1b63cdf3dab87eefb6dbc5aebf8421f800b191f32cef0b6453bd082fb2c7daee3001fb1353ff82161cdf531e7538dd56ce79cf71f378590122b57f6517965af3fc0b21bfa1a97ef07030e6fcf5e00262de46ccd352c2d531560b1de87ed27deae74204b26fdb5fc1b751fff19b2bb7aa2fe6f22ffa72880baf3ee537ae41d5c27dc858c8ee0f86577de016e12c6fa113dcafca7eb2df75cb8f3661b378e8deea3a4465d2aabecf6ae2966f539fdd40cbb3084008db2996371fc299716741c7b1e1d53791f3bcf74331e09b5c1b178fd19ac5511b6eed7a70884c2236aa3e35d533eedb32fb7f08fbaa954c71d1109826aa3e579afe1c666c54e1dfc42136cf3f458c423377d5015f6c7b2df7f3ff8b39bc9eddf2c6ee1327e590e527b7db2cde6c1b65a6a04ef9ec8893db1ecd8736c7ab8de1d753df2cc718f9dec572115955965565914755de46ebc7ccb1e73a3d98f0876ba698fe106ba9c4ee8ad5331c79ebc7d377707b5))
(br 114
(pk 8 14 0xde69bca8aeabcfb548f1ded35289b963759cb1035a67791edc05f72660bcaeef24b8cad34cb868ec4713ef2c3d0d0b8c15a76f53c91daab39d661d4a4794e779d6b3b4d4bdb908ff3f0bb753a137d8ad75d89eb24a103575d5f61e09b96442aac342d50d17d056b34ef5fdd6a91e3f04ede3e88ccd229de18bb3ac44a33bfabea84af5a946f7962e935f1c76719a68c5cb0a3eefdd42f3ed443eea1788afb5c3bce8747bf7adf5603544c38e8fb83c769cfb4d2707b3ee08bb36e2db4d244c74d8aa2aa53abe7e38c76b30344787707b5fba5673719425d29dae82596ee1dfb75d9a920f099a313a891524aefc74cc4229f3fded17c26d703b242f15a0b17600e7eba1d07a2a8dfa79b)
(br 109
(pk 9 16 0x4cedc35cb69225ed304de24ec5d7d7b1e3042bb8d1575bb9ae27a33fcedd947eddc1a5e4ea7134d37bc46b9bcaf74d82c692260caa7b27701336aa4e16dae861db8fd45b229a185827e46b8ff91a0ed87ed9ddc3c77bc55301fff9d73b4dee3451ab4f3ad26a751278fefe40ab642c61b4f793ae49dbbfc80e7e12bb736d9e33bba81c8841771a7a1c968c3781c9d8babd4ea37f062f6d0bd6932ae49d64f71a2af6388652743808b25fffe36add46d9d6e3a2279de2795338f815795f3ad473f92212ac4ae30424f693c7ef22507f56248fda30e44bb6be0940fe527895c63fcfc15ab24a768724f12b29ef0bb6b74576222b8d8ba186d55e43e37b2b5d5f7ef789e86f7bb765071b64f651f8ef2c99c435ec9eb149caacb53a4c0f9ad93f4d8c17883e12b19f38ee9dae3058c4d566c5e25f811026d9655f78fffc3ce826dd082e334786dab052aeeb6c19edc6509586bdd71a6c42011f49b4d9ea2f3e7450ddebc7cd7755389c3c573bd0d6dc79c1e3e77d7a9c77914c5ab93c12b3050e594073ff2adbaddd453aa9c68f038d5d1f8b6b9db5)
(br 104
(br 214
(pk 7 11 0x57d9c0ebf9f5ee2bf2c0e7dca37115cbf59602cef3af707ead2ed717c74472d5e07139014b82e8434bd141dffd08b32eaf947f8017f70f0d7ff74b82e3742e3d672b81b9fbf558c6e4205e0f452fcaec5ccd24842ec39b1fabfa143db)
(br 175
(pk 7 14 0x57a898b8c7aebff56ddc0731e37b3d4ec5c9c8f65b905dbade59d2f83f56ca431d03cbb5ca2196a5af80d77ba99c73f057275f53a0e989ccd5e427f878fe57a2a884e1fa9622a21603c88f67438c2c8594dcaeaf31e0e2f926743749833f4a61e75fe454e3f039c7173606c9f4c366b8ad457f37a1db)
(pk 9 16 0xae265f921af9f89cfa05e0c88362604cb14ee0f0e524ac4ea9da8a34e6ad94826c1c7876aea622b669f8d9fffb42c9ce884a71fc9cbb221399694c9fa88582367039586d95b60afd2c8f70d04c32b6d7767039582e086d44d7043448775050762e0f167361b039c5aebb273a62c766bb1f27e1c8ce2ec8aa26c142db62dbbf48a6d440e5607ee3e448a6d447b86860d72a3c3d88f053b89c4c1ddb60f2b05c1126370733bd872bb0da181c2d8b939d09d4b2e911d6a593f05510b126ce072b0db3f517e9647b86e333620795d046ad2e0e3335d9458c29afe0a16db4362e4e1b573a027b91ca8f1bd5b6d2f0d0364ea735d96441fb3f6db565709c0f06d435db61feac6d9436a719c146607270dab9d36c697a5dbda456d9b868011e1c3922a1f83d831389a080f643abc1c661986e5fceb61d0c2deb62e4e740b0f62b0e574363767bf5fb44e63d2981fb3ee4143d81d95969fc3719ca3)))
(pk 8 18 0x224b80e2da97770fbf5d86c674b81f11ff4b81a4381133408b1b17fe45bb0cdfe3c3f1aa837e307a5d764effb3afcaa971f11ca74145eede0c9c6fc422765a9ca73ebfc7b10e46252b9dc4d76638573b17d7eb1707bfc556f170ae55375b5ec1ed70f6078dc264ec5efd7ca982d0c1e1ee44a456a643ba878ee40a8164303f19dcffbb13ad7fe3437ac8a0aa519ddb8cc2c4519ceb42068f0fb20ff4c6d2e7718ba10cca216ef7543762478a9a115321ca7510f7a6ef22abfba9e709afc40ecd162e3386bd9d18db8982eaa031d408bb3dc6c261cdda551b2a8d8e43204cd93f52c7433853228adfadea55f27753a8fd86450fd8edc023eebab8415728c9084d5dbc04cdafaec9d8f86c941)))))
(br 143
(br 125
(pk 8 15 0x176ead767bc8d863cd01615eabc3b342ead717d5014de85843baaed24f5afbe05e15e679913aaecfbb5e9cf369a4bfc3bc291578895e68436215d9c40636d7015e83dd58feb873aa2c5d9bd6eebb39aed388a0cd6f87ef5f335c79d380ceb4907f8b7cef5fc4a57b641491ae1f230f5b6419b6ff54c068aa739d50e838f2f434dd7ff0bdbefd10eeaf5c73607ef4ef6f221d6eeea7dd76083ff06af62aa073785e0f377079bd27d5eb5fb7)
(pk 9 18 0x22a0b376d37575d75be1a1797b1a33bc4c9a63dd608c7ae89c461be6194d85da63f6dfb3f0f631e8acba7954de691990a95fb52e54dd70bcde25e0771e6cc1f539945e2efcd952fd79ec5d98e63e2f4223acda88c554f3b845ded9e75596298cf365bb7c36aa3151dbbf03be8c9e266ee1e1ddeb5f8e04e6bddafe068883cdb03f5f31fad316b7b756510dbb2eda375bf668088f8ee63fb369b15d1bae3100d4d7dda6dec79b5da6371d75b8dc190f91bbf5bd18a8cc5b76d3750345a17b6c678a86643bab4dbc6de65db4d9f800afd02625d8d93826a99e8eed7e3f6e34bd03e5ba2a7a684f0b276d88617b78a29ded2170416fcc9eff37b4908868a16e637d5dc267375510fc05f4a1956808930bfe3e695d6f7ac7805576f1d1c75982b5621879ef55d17e3fb99ecd6b8361e5fa8f3b115b784c9f8e3ce689bc6db3ad54de1e130f3e3a76bc4bdb6cf668e9bc26126e3dddbe6f7bd5afdb839f1b6c95ab0169f914743a070f4f32a9d27a9a46f8210b4b98b77477904e6aa450735c5b0f63cdf3bde5bb9399fec11c89ae16da61fb60afcfb75d1150c2284bdcc3dae2181f0ab7e084cd70ceff436db9b1ff723))
(br 109
(pk 0 0 0x0)
(br 147
(pk 9 16 0x25ea94a596537f8fbf44f33e5fc536e131b6d3e213f593e4b78d22d7f93eecd29221baf27ab7b1e1ec7e9b0f7f58f37911fabe11f37f99fbfdfa9e4e138592b988a6bf00a794f6d659f8325c24ecfaa3c41ea50676de6930fd165f1c0f98aaa8397cd35cb3c06fd2687c268a75b05a69de576de7ede6214e0fcfd96e17ebfc9c0ded87d8a33cf65176b4c2f54c29bf5e97c19dd8877569f1dbde604deafdfa713647b7156054b538c51b651ef50eb8aecf76c5462a9c5de7baf6e16edddfb6718b94759e73af29563057f4e3d9e0f7a6c5d8e3bb69f1cacab0eef5b613f098f557a63dbb3aeade44eb8459572bb47038da4839651ee0e36164e1b1745636ae863e1cc9fe96f056db751f3781e4e8e0f5755c4fe19dedf258fd914a63ca531e1e088dd4b7e63c516ee6237b1e2995ed815e5436d9bc8965242b63f64a7056de1bc72ea0c87deb2bcc6c9582cff7ebd3644755f82d9f4ea1c0d5d8452b02dd48c84deb7b298f6f23)
(br 151
(pk 8 15 0x5eda31b868c4e5e4bc5c70b9bb573ac2f038472ba83fc0aa6ff6f52c6c2f3b3064fbd4f66bb65221b892bba98753f52fa8febda6cc238deaa372e7d075786c6f7557233d845d5755405323beabfe1c9db82c8e36ca370721de845fe8444c760175b0fb46ac73628abc45aded7ebfd0c9e5281d3d9fa6cdef53aa4a682c4f4d3b83e4bb8f788df3dbd7dcd18aede229bc1d94366f9eb2fe8dfe54da6dede80d948f6e196452f4aff25cc7116557bfdea9f647dcd1f53aab1e5307aa62b925dba97a83c43e7ed31532169a959646ff8e561efd304f464043e89c9317f30f5d8fa7bfcc0fafa9ffdeed8ff6db297e5c6fbd23b203e49ef658a765ffa697c6eb3e99bd5595ef6f23)
(pk 9 17 0x79afe3aefd31fab78a9ffcf6629e977609ffb2f6e105426ddc5e3a91887d7238f7c32390b7e47fe19695db85dfe0dadeadd595dba7b8116b6f16fb3ceac6595e33dd4c1776cdbf4b30f76d5995ef1bd30b57d93ee3b70d98f2789bc7f98cf36db19e2682de6bd384735d4e3643b614e0d658d77755deda69613eddb3ff8302f1aea7a50a7fd6c57509af679e8cd71057fa709baef707b604bcc5035ebf3158e87bf8fdc55957f2ced3a73d78cb5b368d4ed752ace1b19fbfcc7aea669a9c1bfef7b732cd70ded76d71e66da7ef018640f2969d7e3b81705836337de9c06b4c177e2f2cfe7db86faf5c2bb19fef6fbcbe4fc71be02643e32ca273b83d1c2ff19c544eeabb01f1c36cf0cb9636260f37a0dfa9d77438afea365dd397dbecaf76432b898efbb2ce39a652f1ddbbfcee263c258a0b9dfe6e3bb75f2873c4ef169f46561dab2f98f3b864de79c9e04ebd765fe393bb78213c61ffcd9e149b7d8f25da6cb41f79bc52b48de0d29562ebebeddeab9591))))))
(br 175
(br 103
(br 164
(br 111
(pk 7 12 0x14a86b6e3667e36bd9289c4556c277614cf598f03d9e2989dfe12eed3c7f8968f1089dc556ce71952e590f39c5312e4b761638aad82628f7bb6c0551906ee7098d9ee972f8de6d0bc0ead9d8c15b971b0939c267b8181bab72e738b71b467a8e648e70f82e718e456c2c71ddb9b654304eda325d82d6ddeb5390b6dfdf77fb)
(pk 9 15 0x49d602f960749a382ca51d8bfe3c717dbe0a7c5f118b7c3fe13152dcdfaf3b25b6cdb32b8d5e0b8797b919bc71e9471db627a30bdf1d43b7cee0b1c75f059873ad943fb7039866f05c259f2791c02f8c8acaff6fadc6fdbedc0e73c2f18dc51d982c87566ac85348abb72682e397d8471985cde1fa3f7c3785f8aedf1c07872ea5d81e804df577d2e032a54727ef38074391d9738db1b38aa5a7f33ab7ccfb6c3c17f60bdc52f8f35caf85f1ca491c3c3bb9f7c5f02f7b438c95e6be3b9b68f362c5d6c0f455dbedf1c252e04a0c6de6cf83c21db717849d65387a976c163b86c55f3db6ff6f23b50bb4f079d6f19723a9423e325282dd6d06978633d34440e25b6817cd49dbedc6f86645b636390d82c64b77a3cda17841a1c9abd4a99b48fac1ee4a9f89cda12fb7e34379a489cdb4785e20db6edea9d484cc3c49e297466456fa7e25a7f1d5b))
(br 149
(pk 8 17 0xfc07e4b3b7ddc77e88a86d95fdc7cb33c7661c849e86adb3e8f0fc43bf5d595bef233d77530e595d5a6fdedd4e07eaeedf4984fc7741e30bda7c77eb7bcc07e82cf05e8f71dbfb29a315796f410fda6037eb3fb732c25fadf3cd2e864acf2182ed1bc5c792cf2108fde6fd658d77f1e5fc2e410b919d84b6cb6d9e2571cec666c95ffcca3369f6e26c02827f81347eca46ede1a6c8a881e5bb7705a5c9e07e3f4964542f71c4c970fe09d912ba88f276aab96eecf137c4172788ab89fb4caecf52f6e18aa9d0cedbb88edb3e470d31)
(pk 9 15 0xffb46c766cc1ec025f2c92d265db63281d5c7673b7d7f6d8421f5d82cae36c79cea68abc4e38be11985e52e71b53abb7d23056f56b7078db7fb734aa84fb261d23475fc111898f971ce229353965feaebf9040eaf658444e8263cda94fcf027dbb7ca4edd9fb2079b57f278577fb9d6abfe794d7875b8c25719d726cf526d9c66e3fe0a4abdab1ea7148a49f85d6ad927fb0761e0ec93d6dbbbcedd16782334526764184676c467b76f67c34aa1d83c9e3f09214e9cc7a23bdbb5249e9795b27e762aab673dd86f3ebc9318a9c575a7bb6f9a79e71b2c3354c4b6c6e72597b5ff8eedb6df6fedde62ec661938f38ae3f154d36ed26db6ff6eba6fae82ee3714ec6d4d81703c84a668df05ccf17b0edb7d8c319b7f3b221069fb8ad31b21a95a6cf049d5bee76e70a49e76335567ab7764fc7)))
(br 94
(br 121
(pk 6 12 0x1abcfa496d6dcbda184aff047a97a4bfd8f1220cc543fb68616309b8c6f49ef91963d9e24df5edaff76a2587b)
(pk 9 16 0x1726b89e271aefddffb637d8151cf6ef87e4f85eba3da6e13d8f1381cd7123781d44c7c342735c1388ead4596df35c48c55b62eda3c44a5884190b3e24e60f455ae4f80b1db7731bcd7690f24c4ef8131a8907a32cf9abf2c786a924fa68201077320cde1fe7c4e34b3eeb10d15fc4824ea9b8d5cc4fd7271679f76b9bd0416ce67dd479b90b3f07b573fd83b844d7430bb5035d58b86b8ba58a6a1b5c3ed58bfd87b055cfc5c4e6c6a22e83f7cbae358b5fed5be38e6220733ee13f7529bccafb6db170f76bb6cde1fb17cf9d019f5bc54a194465c83076d93e73b173a3d9946bb1731ecf7d90dc7a5f0aa8e71131e310c9bc695578b3d8f189a82df2c84dea3c4aaae308ce59bcf77eed718b173aad92c33c3fcaeba8357335d2e22ff6527c4ba98f294dab13e22259bdd6861b15bfd5aef081c9f67d1121bc0eff27ce752ce9ccc78f61ce6ee397d9e2533636781c898f86847a5cde22b952c17dbceb3c9c1a89fec4b05b1e31eaa271d4bb3c92fb138e86d12ffba4d546c63f896e3403d771984b7dae8f69b8fb888c382c744e6e05e3b54a55563dd9a4eb1816d58eed1aebec666de3b5d5bd9))
(br 109
(br 131
(pk 9 17 0x1b659d53b3c02ea93b3efea26b8578ffc2ebba28c6e0d761c17c6ba35f2dfe6f2904760dde1d5bdc13ab33b578fdbb9c6a3f8ceb7f81d8b8cb0bf3b0e63c9263fad9b4f430858f39dbba4c1d6e3cde805afb606da5bce3de6356161771a780f05ef81ed21ca0134b7bce198b871e8a1cbcd9535ae215d9ae49bccd74658fdb258de1b9ccf75c83948da05c4a53fddb622b2a0137b5c05b486ad3f2285c10e73dbbbc8df3b0f83e2e1d65f52cf6ee0ea29b422f9ff70ddc16174536a0137b5c9fb71bed737b79714f2c79cc4e6dbfc7954cc79c5db2a639402578489c7e0b87fb321ae975a5c617614c7e95d0bd8a121d97dd40fbe3518f2ff93f81e2e9284abdab6789cbfe4d71300fe5bb81732b8c17ac66f6b8740f6785b7727126a3b6c7a7fb202de5a4edd4cf290eba9bcd9e633f4ead960a4315756f0e6d51e0af3a7f69dd797c079b41705c902e73059bd1451f320c5b33ceadd6b80b3b39cbeeadf0b6ba926912917cd7fcfc5c2145430eca50c7707b8fc80f3b38d0d49a57fcf0b08ad75deee4fc7)
(br 143
(pk 9 18 0x45373eedf73757386db9512ad0c823e1abff2ad44492416b91b368deec9b1e2cd789c3a731975e3e6ba4c4fa03c634b2cda869ae3af496ee0b51e22a1f1ced6fa3b524db5382dbdae17f8c9c3c261d8764f81d8374aae7d7a9c6e5f3cdb6d7bbc767c6fb9ae576131fb49bc66f0f268717770f93679bc2c26d727c29cdacff1b5c76136793f6e33c921eba1202ca224df07371e689bc0edf7ddcdce5571de6f382495743ac84e641eee0939b8bd6c27895ddf4543561e6ecf378df6acdde74f0b6b84f6b938125fdf0be1e8c945be93827f7279be1f1de97dcd22124f6c3e55b4efbc8d75509aeb4a326ec799c08acfb7db7bb879b6ff4305b3ecf1200b37df4fc265f53ba8d4a2ba6f09d5736b80b4180f0a75bff6cab5d67dc6339c6372f6cfa497e1b1f23)
(pk 9 19 0x1150fde59e9a6f2881a3bf1caed936cab38e1737dbc3f92ff06fe778bfc4aaaf20dccee3b6c0bb6fcdb2d2257f9d8596971ebc9fa7dc789484edb6cafd6cbcbb75cb171395ec5de44e1ec41bb48977722a3981ff84ec6e4f8599545c7e42e1143ceb656927833a192bd692f0fd6d34808943f4d0d73fb1727ffb89c2c399b9a595b686c5cec4e3eed951cff23904a279ad2219c5d6d962703929dbab7e7d0479a2b49ebdb0decf65b4ac81c5573a2ae36cbda4543c7b9443ceb1333ceb516da7f657f06fdfe3b4172c83556d883556cb6d099e0d93bf2eb5fcd8c9e158a8266f1d1d72757499c4871e80574260fc1378b95548c6d75fe0753c2d75540b7f877b051b8b043621ca7f3db61fe2e06aea1ddfc36cab284ae867413f96761d85cfaf36c7636e3007bfeb3d96dae5c6ab0c6c04a5ec056493dbd5e4d9ec780b3e7064db3da0dabae5e44c5738a5f1b2bbddbce8bfaab642effcf270174f654324f6c402367b875af63dcb15e138abbaf87c4543e6f3a7383b915c638f054eb5ed7c4546d93e4b8dbce9ce8cf5b4d0d80ba786c4e3dc6d913c850dbce9ce166584c3771e8f04db721538395c21f01f2c6cf87c8f6d35fdf776ba9)))
(br 149
(pk 8 16 0x13faa76215387a1ed85767a5d0c2db46d879b6ba0b43652fb3ceb12364243c19cf76c8584d2db4db36d944a685bafe6fdb0f05c8c890d65495795c2f5d07d10b6badb6bbfd5ed5b3c44ae05f0ebcde22d5b3cec33a2b9195156b834eb12076170fcde3a1636c977192f6e424f79cd4332a180fd1505cedc66ad6696e8b26de9658dc8a76cf4b95fc786f4f6dfac1cb29d61fd28e8925b9c1fe769eaa05fb66d6ba9435d3dce7f9b7b7439a0662412caedd0cecda6d90c146776e16a99bb5cca0b54ebd9fb2e38c55b)
(br 114
(pk 9 19 0x89d0a6b9511ec0f24d76459e69a1ae8536013eebb2ec0e40d51e6bb8edccc769a3da444e6b8c42ed58bb682b85b6c3dc355e6b9cfb203c46183d7a4b105f568090603c445e4189618592c157f36ab61349c455e9323c02efe6d4d61d72933b0a9d3867354af26d2273f6ea215e48e35ec277395d0d9a0f176a6c5c161726830fdb85a8b173327b68279388abd264794a762691551d9cea5edd447f9f81d0b3300b920f6bb171da7ae87b15f530bca79351bf81d9ddb1735d457ce2bd8d7051b9c058cfb786cd04f545d8585e82f3dfcda9ac3ae5267601870ba9d3dfcbb9a44e7edd447e29dd6fe6d4d5d88a3d616a9a6a94ec6613afeafaa140cf3d7642af3f7aa73a4c45448f02c47bca940ec2c2631baaeefe658ee6910dc9fb7017908cc2d3d74421d992af8ef35aeb7d5862e275f9a0444ebd8eebe0f09a0a8a11d092c5c944389d7d04c5c46e82c743ac1e1789fb71b5b38f492ef176d3315d4462f24441d051d4c164e669e6c3a82572c8264e86af03f3a2942f3d26760edc8e2e662ef3f22a7aea69b514fa9)
(br 104
(br 111
(pk 9 18 0x70a374ba9d9613e970b3b1a7eb4ed1766e579714e147fe759b0427637ab0b275ed95cbb4936c7d165043531e131daba9b3d04acc4a2a27d8ba08dc7b29d9ea73dc0ecb59cba8828f5bdc3f75b2169a5f56514f859d88f0a7273b3784a3d5857971ec1d46e427415ca96a3b60aec3d1ea593e11679147f52c9f1e71f914c727c7f27330b2ae20a9d149c0e2224075786f2757a28f71fca73dc9c0ffb42c10e5ba09171964f38b23f2dc9c6b8ba88372dcde4a6a28235076997c9f1531de7ed327c248947e2e3d9b3a0db0e02f4784e8087b46d8f7fa106e75245b36cca591544e9b27e6617b1cbd631fc7b85e1d1da9ca581edbcb9b8653b1fd443f99b2c7ed22f9d44726f3a249154e75b0e51e45f5ab66c2c0b6536d88a82c7f4baf62dcbb0581c763a33cccc791e5d82c740fbbcb81547ed9b99642451bda67eb072a3d94ddc05d01376597bf590999bce86ef1db9645538519b12d7)
(pk 8 16 0xefbe419e62707b8c0fdf20ffbb6ca2271f945be41c12481d4e6b89c8689fd6936f348226be58f58f69b8c42d0d4d1a756a76d9fe23e6ab631e3a3102877050ba1a5c0b8e81cde221728facd82a1812c78e93e27b90b4db55762eda17b4d5906970fce9e7eb690b4d0d276db099bfd62d6cfeefd71abcdef587e2c616c5ce8938f0b73b379646a01c45c685530592c6d285943cae0728048a0f19444d86f72db21d8b893a3d88a98f0e908872f6f1e0e90e5ee8f07841ad6d8f1237ee46cbb18abcd5f8f593d6454306ffdb01228481da539ae42d3ab973b12f7b18b6fbe367ed52e5cee450ce41ad6d440eeb379b4cb887578d224cfab3a162102c8a3b900b00b3fd6f30fe6ab64b))
(pk 9 18 0x9ed5b2d199ddb95db58baa69a91996aa6584f843bbf8478eb2ad4ab97fa4c169f6c99c2ad393b2c5ece71d18756f17edc97550be3b8b84cc7abcd8169a137ff6eaea40671c84b6d966906baad90bfd0c14b345e86adae9c78c49618f2f8124a0197d54857b14dbebbdb918370f06c8f6f89368955306625ceedc37af630fdb8ccda86455d063cdd944a5f655b2964fc4536a6a46178d9d643b625718cc719b99f6291e1d6a5cd48dff2e3fd08de2a6bdaf95b52e687199f562f9157146f6c485f1b38edbfe468ca99202f7ad77bea71943c6f3bdbb69cce7433b765431e7db9e6213ae5f28a57185f2ef12ede645418de310fb9c356cda4b06f2e1ef4b1b30e45741df84229751e6f0f65231942f12d11e156e961d4d0fa948425ff10a9c76a50fbb73c21f12ff9c5efab025a8f21113a0a3caa71479d4d538c66556fb7368610e4225368cf0b7738d1e6536a9d0dbbfed7fac87dab074dccaff43139d9bd261f38d2ceb973c7a9425c961719889d138a59d7012c50bd5b1442b7444ea5d63f081fa26f0f65485b5c3f)))))))
(br 157
(br 114
(pk 9 21 0x3cc2f3b2b80faa220eae43e9c7b15cdf71315cf2718c194987dd4c7795d1c2767d188834e7dde44e3a0ccbb4990cd08467778c885d4cf1984eec969cd29a257520db642ae33eecc727aa2103c16eff4ea52125155e507569b705939db98aa434e55755713ebc7b6b02d75be33678ef220ab7f0b23e79cdef31c18dde36442fe3373715e5759f5444ba05bb7056fdd888c59e774e4a05a9c8acf33ce3deb0161695de2f076064c7f5a942c8e3485896a653abd08064b674208ed5df5c8166fdd379eea37cec1ab3b67864770b5daae7f6212381b1591b0bc8572f785977bed0e9c214fbec1f542c97e60760eeef3c2fec9d5b368fbf787e76e0761f4e57368bfa19de5736e9859d29c4d27999095d74d89c6df7dd910228f63eae272186cb238447a7682aaab85dbec7e763ac58cad9b05273a17d786dedc3b54e75c84a75a94da162854f3b14e7d2cb29999b14aaabf9d29d5b4fe7a9)
(br 109
(pk 8 15 0x34b2afeea2b33b6920d3cce76e1b76f4e5732afefb2667cab2bbfd748e29fb73eae93efe0271c89ae9f7493ccf9e1278a85bc99eaf792b9c4d247654325a4ea8d9d154ff415389526aa6c1f0142d3d3f9e78555c6458bf8fb8d0fde09d085982aaae6ebd49540ce7df28fcb9aed9667c3eba15c4bb713adc0913bcd0249ba67df0c6258941769bc83ea011cafe5d04e7d7f0bd57329cf2ce1d9c6a8e12b812ba1f0b38bc9dba99cafbe1777d54ceff2aab94e7d783b812b84d27a099d0dc4f7134cf741fbe388baedccfbf9e520ee70e63b0c8118af723b6c936799e17763563a1fbf9ee29ceb7ca7202ff0bcf0e6efb75d041ff27a18dd79d3e98f2fe379ea55b)
(pk 8 18 0x25deff231259b402eed47a04bed354d7b49bfc66555c9755ddb8ec1d7548f1d8ae3b7ae5d4bfdce3b729cbfbfc9d4b7ce9ce25c9f526b9aebae84ab691826d509ab60deab4b59b49691a3e7812c4eff133681f93a90398587b59259b42d9a9a73b02bb992d5e337fb6c7b2b61395b1b44f9f879da63f88f30e82849c1df3f22aa63557af1ba9d49b1eb0b239804beeb3442f5b4b887dd4ecc78121732d7afe0ea70766cc830ec3bd5b6e6b9b595c6c3b038763a1c41c24fa3a736b7381615e77e6cb0927e44e6110756c966ddf172d3f5807f5907fe69d65c8e6aed6090afd223de62431b5b9c9700bbb59a70981cc7ab64b368cb4f8820ecb27ce23b7213f228285bc27667ecfbfca75d9598488f573a56cda9cf4f)))
(br 160
(br 164
(pk 8 15 0x2ec099a4b3d13b06d91ee0913a1b66edfff60930b7d890cbfc2db85897ddd9183842cbe02497be6d291faa44b6c9b7abcc83db3a5e21db2528613237a0ec171bf0ff7a8136cff8963736b6cd9bcac88fe0844cecd66d19ea587fc26d35a381142471b8fe25f7b61f62da7939b549244ecfc4bd4a971fc52a4893589df67305a3ec82582eec04d2c3b2739ddcd06dbb2967c063111857a99d5b0e6223722ae9de2412176892f9fdccda049ace7be77bf50a8ec9fecfee854751fce1a597c5654cbe6d4d220da96cf5f0bd892fbecfe4ea43f4893e70aa8eaa5889f751ebb9a6d1e95edb7f060a4497f770fb84f987dc4812aee9a6fb28d9f7fc051dac1c2cfa3915fe7fae891bc6f076c3fb7307e97fd637499c2f3db292323b5)
(br 174
(pk 8 14 0x7dfb2329b77a55f5404999eabb64576cfda466c1589d67473aa948c36f9ac9bc15ff670d98d4fb98eff360d93badc875eec561f31c299aeb8adf7a96705aa6529dfe60a62f454c9e1bf3f097d7fa4cac638ac3631bbb5c84cc715b7f592af0d056262abefccde6d0952d1c0e3ec56aa23d4b671ba5d48f44e9267c86dd98e8fb201313dd98e9ada25a39049f1bace73253754f33ab6014662b0bbfdd447aaa5d48a646d213a963727c42b2642a4e6b398c5ff54fb138c6ce67b5)
(pk 9 16 0x2967355825aafaaa600f55f574ef1b793d602e96f24b05cef1ec05cac252677da95526e7e6039d5792960e3d92fccdf0c39aabf4968e2463b31fa95b123276d53b5ab98ad9ad6ac194bae758b5df3684cadac6960b115ab896d585e1206a13adbf6da52e3da088f4d1e6f46dfe5686778a586e081ed5b4e61e82b7552de9d9127c7f25827f4b3fa4dfae34db81cbb136edd5cc136a750182d4b1a5084a083cb40d9d2d0bd607759a3db5aa62599c0b5e9ac573706751159a2b16447baeef7b16452d64df72a9facf34286ae56c16290b6e9624566d8d83e3b090305c3436f386d5cd594b75360e01c347b52176246e6d56ca4560dfeb09893cd0d5c3d61935d2dd4760e3d92c423ab6bf55e03399355bf32ce21a39baab6b3e64a676109d6ba375884bf48e6fdb33d14f06933a1aa9e91c33b644bba176deea1fd23634a1891b651bfc0e772621d663745adcc1b57037413b20c6a557593120ee08383eea35165d48a35c193571bc47437fb8f7c719b8f742a472ad0679b6c770e4e46e60b6de731c5451965bc0e73121bde45bd2d62c8d81de4be6b5727b5fb)))
(br 151
(br 114
(pk 8 14 0xde93eaba9b76bb4f749a96fb655cea826937a96efded60bd49f1d526ed3526a55ca2cb69baae186bebcc5d8eedbb71fc79edd16981c2d754d30e1ab265386dd54ed776fae61cea5cd26a97e63a521b5526ef811ea5a7ded7636c829d13d547f752fbd94ab29a0a29515357676a96cddabd79a653b4d0d0c871b4dbc6de74ed286f6e3b71ba779da9a6ea3bda55c69b7bcb4b6e1af33a0dbd1e92c9ebfad44d0ff6ea46d96f20aa5b6d943250323aeba9c78f5c17741b7abaa5355c16c26a5b70d79dd8cb1b79d4a76e3a4bdeb6c5abae29d54e37579ef6dba8a6f31b3d6cb59c376a7537916f7bcc6fb73195ef91)
(br 104
(pk 8 16 0xa5be817084effebc57e55fc1c6f32caf39cfbe77a9a0886c1deb8a6f4d2b43573bc2112db2fe6f869948ab91620f91681af7e9bcfa5686ae358ec26371e67315898d8597ade8e1435737d7a9cfa14b7a0f3539c10b0eb732a8faf3b02e570dd7b58392c571bb6d4e018dc34338162eb5bb8f2bd0ddd4fa6c1cde0388f2b8dd7a9a23aef9cc228380b8dbd0922b5eaedb0765b9bc4899eaa60b1ebd686af5e4fa9c1b144dbd946c4876374e1763753bd36cb4357223d37823ee4e28d4d86e221c897661df50e7b9578d90e19c1d8fecb1aa010931dee5072583762a76698872bb7b2867fc3e7e12d353a09b2e4762bcb81d9bb770a62c172bd288491437ec50890f8b7f9298d4d8380ee7b7848b077a21066032d8d48a92ae6ebd49d)
(pk 9 17 0x154f36db2f55da6f64b1fc3edf6c8aadf17b56166af98296a5672bccca9f37abd786d94f5868dd4edf799be9f7d10f4cf580ccd07a9ce7258ed7ff31b09686e348c3b0f1595c1c619c59ce4b67e680feb90caee2d046b4b53941c0788806b2915127c481b87b9b28eb540d799090f2927ef970725803b44b9bfccf9bc8632989896d60bd41c36fff3e25b7c1631dc17f7947b789224fec875936559d5c3eaf17f651b1056fe71f37abd78dd0d5393e7873ada84809759c2f23bb298b797b36330da99de44b91175718d41459d45046dfeecd0849573ad7f0a362471e2d5322e50752516557feabcbe366f658531a93ef7d525c850e9c24c6ea7366f22f7a960fd7ab825dd4a4531a96365a3c4212caa5ba8d4720ecfe09522d83c44239bf515cf594896ae8f1aaedc586e62d49ef798ed94fe6581738392cdf3a8d5beff71b98d9bc6552d2e36fbfebd0d53893caff147b7847f592dffd4937537847f0eca23892b92e5cca651d65dc78b366096eccd5fea41c9f2a60a32f8dd04cf9d2f348dd3f0763616123781ea73d87097c0e4ba3c233d74f6259db81deff0f022380ea7a3cd23753867a93e4765e9d)))
(br 166
(br 171
(pk 8 16 0x6b12c7f095b2aac19adcebab51201c7735d0b4c836906b9ae9e6ccb44a5ed550b15696b1ade7c71eab8570960171de2f738812f45773f518ae8117be66b5d6ade237de995ceba2502311ce22254357bb25cd07f7bb7ce2ff2b807f16f8afeb7fcd1c7f3652bb4f919ea2260c9eec0219e871d67b92c12deec027f01e2587f9f2ba041c7a13bbbbbd50e3359f1d0f8065ce5005e77cca0eff3b0aa25fe76f23a37c967137b27b9eec1f8279ead601c2c55f3bb7538b561a484edd7cf8eff32bff655b1a4850d0570d50e8d43e82aee3b5fb3fc333fd7f657a0643ebbf6d632a19aff76b23)
(br 167
(br 121
(pk 5 10 0x79ff8130c15e5bf46d482debcffc676b9ff47b2872df2b0bc7984dab7acf92d7f19e87)
(pk 9 17 0x70a90f58a7a4ddf8e52a91eb0cbc4764b60de87ad4a2496e706cdecf25bfcda296ebb3e9e52fd33bcab619f9b7a1f754cedef69f1d836c836a4ae69b7c25e83b3195b0a7c7cf1be766d1b5487f8fbdd910f1dae67bc8d8e10f4dafe6f0ff7c2743836c1bd1495c1b334f57ff6967dfafb8afbef73c132b194a693c249632bf4de860b7bb2d77933e86575fcde0722417b3438f5e2077be57cf793d7389cf113ab7c7bb2b1d0ae6f06809ecff85d899f769d9cdeaf9e05623f3d4b06384628ad94b299d3c5db3db4369d7a73b0603b7a52dac1dd85e7390cd6f8139dbde14eed9e57c719e3a1975dc77f836f2aefd379581b36b6f54b19efd79136f95b8fb233d0f0409b7c4bf395db14de049d8da09af5f73b368e92dfe0933b06bfefa79ef1d76d79ad4a44cad82b6b84ec6caf7c36bd3bc71c76d798ceb560c7a1bf479d92cff6fec8941d98cc38e137f1caccb6f9d6d90a72c6733128938a71ce160c4b06771cf68fdf9ad70194352bde6f2b1d08b35cde365fcf534da76563bc767c0644812df251d1e6967dc60f6d2b0321f8edcef11d258cf43f5))
(br 143
(pk 8 17 0x1b6ad146617214f7513eea27baa6e51b7a279d2ecd72ba18d755759ec0ef08db3ce79a1f1ae56f5040339c3f16c74f54b1ce331df513e1d370436270d9eb5cad3c71411e83fa2cf35dce0f849cecf0e75d8fee209b8d37ab5d3ff6a41fde5ea086bb2c8b3379c144fc14f06c0c3e578300e71657fc979bee461b5a6cf41750d2692d0e4d7296b2760c0b053d5d69035d32d6b6d54de777340bcede6362baa61fdd6694dd8f46f3c130773f939e9b5ae563a20b6aeba8bb82854f738b3c7cd739c2cee23fb8cd22b05296f22eec1fdc5ae4e3bf7c7)
(br 131
(pk 9 16 0x3abd01736ece23a7981c6fcd01fe60b2b36b5c74f3fb86cf19f2b02c7406a5ef8d94b1d2284c480ffe7389db9dd4620e6d4f0f5d41cda0d5b9ffcad373c2727b56250bdd5ae3a076aacae33a6b8d93a8a1fda906b8b7dececa47389d3e1e8933ce701a87fbff00fa2a1e08e8a5a7dd4177652bb0f6465908e8cb21298207705df42059b5d49f138eecffae69d80771a16583c3a17fb8aecddf3153c3882c9f379ee3375e96aa7384f717eb7c9eee68e87101b3e1565f56b934cb3c60a6b6b668733871678d613ecff16d3dbb01da7d4b711d3c6edb7aaef5ca213378e2061d3fb6ed34f5529bb2701eaa0c80c9f068719ecb28f6ba0bdfbe522edbe766bbc93b9caceacf5d10c419d6a287e7bee7291765b4907805dd833a73dc63561fa1524ff7c7)
(br 155
(br 109
(pk 9 15 0x28e9d9ae3bdf091d1395c2def136ee26f051ffbe8138aff9e38849ea7ea9be02a8a1ef9db8ce3e4ba6b1c7bacf896e3341aed38a85ef81dfaa20ccd0f8d71d0cfe7f10646acfbfc4f36040712b8f7fdd67cf45676032713a6ba91ae575db7d9f4f9fc0d7e71fdf2920c4e37c4e7653e4df13c48d93bcf9b2fd0fd55670952749fddcd184199db39f04f92dc6f4743e13dbede7a0499dc7139d93ef728876cf409d0c8d64f87eff2bb88588a848df577f849c57fcf138fe4f2b328173dc77bcd7091387a180217533b38bdd804ea9a3c35b10559ea5c769798aee20d6cac84fb8aee3e71fe572b07089cf83f6595d49fe691379b7c124b0ad9fa1fce4a1a4e112695771dbf343b0979b295fcf513ecf38e16713483dc6bfb281c9e5627b8d49ef753493c0ee39db7c4d71f4b8d44eb591a5023f9d6f93af615c9fa5ef15dc77a1dce2561d6f71fd9ea2a7190ae077fbd27c773587a4f5735859c43d7a73c9e567bd559e2b71d4fbdc1)
(pk 8 17 0xaeff656cb5a870164b01d493e0a5e20b0b9ecaa219c0a4f9ee1fb56a53d43bce0890f59fbb04f339e95de237b56cf897b2c1dd885596d93d6bb3d48938f55d0eb6f0e245bb275d1efe39e93d45955c16ef92427e3b79bd82d67b8f0433d45f718eac8b769e6733c4ef09c73d6ba90f5ab7ac2d74491538efb3e526b049c4bbde7ca7a8c49607122dd938c6d3065d5af073420965bf9eeaff7bc9ecaf50c65ea5569cfa1caa1f89c7f756556692f78f67d5544ed738a91fb94aecf147baaedbe12766b4f1beea6f866b09026769ed7025e87e3d5def8c6872581dffe797b6eebb03c52e31f5db28cbff4351652978ed0abcf53294bdef82f7640bfc3f330fbe5c24e76570b24587de570a0ef95ca7de13443e74785fbe1c6ec9dafc72b))
(pk 6 10 0x127aa087e35c83ef1dbd1235705b2921193885bce527b4d7f162acef3ab2cd1e06c2ece7f0ee2ce146d6e1f816bb279dc1fb27))))))
(br 178
(br 167
(pk 9 17 0x49b6e08960579bf73c62865ddb4faed232f2b6c571d6935395de6c1f6fd7ea5f1faf31dd9c6c0d835532c41734a95e60da279f7deecac0ce6dc75b5a65703c1027e723edf3de81d3ee27188d9009c5b48e1d875b46caef42ec7686ad8db6b6c8ec194e188ddd95ccb378770d2b9d7bd577ae1d868e9fb71d8770d1b2bf5678d5c3486bd1b5d2094b1636af575b44b05f1382f567bdb8d95c7686baa6ee68633ee1dbcde114fc6f3ede4c76ede3b295c79fbcc378ef566d2ba1af32f98c3689fb71da950d6dab77657c70483b13d5b202a7b169f6e123ad90cb9a36805e6fd3986c4b7b32b87e78f4deddb7a81da044fcc6525b650c4c8de871fae13d454f28f33b7876e470d2ecca5771e94de3f7c7a1551e65539bc963af65d7295e7c73b03beafdeb8fd36fb84b59d96e2b289b4cecc77cfb77410bbf3bb1bc2cffd6d0637a9ec44a6d57edcae87)
(br 161
(pk 8 13 0x653585b3fb23399f1585ed919c368915a38de781c7e9653b4d6b2b8d78042082f4b7b9c2656cece236d95d6d5a1a93a19f0a76359cfb72903b22eec7f39e95ec6cf6eade7fd9767134c38f070d21a7152732cea75c229ccc8e34f8a4948e4b16f6bbb9a0bdb7e68e4a41be6a95c7779f83b75eecfbab65610dadc62b0ea96f678a5d715976e7149148e0f67daaf603c5676cf7194ab7f7c7)
(pk 9 17 0xbd9ff00a08903bbb5da1cbe4712ca5c756e96025b8e5722e8bd3563538a1a1238ee39b74092c8e6d90d79f1c270656eee68a1ea83af45ae7a87aa27a8de6dd10180ebcff6e86fd3b130757728d44cf92ca1fb7abe633fb2550173787f574962a899c48ca30182d55157fb025890a3ecef0e5a2f5a6920156f05573cf7bb71d782b84d6ecdb14cfad5eb5c2600ef9c68f04a47719d625c98f77e6926a232bb780a691424aebaf548159c7ce8f2df3fec1dce135058373a46300dd8d60f4d39a093f9195e1a56d6a33fd4ebd3b719d8348caa15a68e63bbb3ee56d2656eb54ea0fdba8a46f424eaadc0725a0b0691a3e7802cedeebb6787baece7f13debd71ac0e3f1588728aa9dda0c3460e4c3d86858bd6d2f95cd77677dacd02f571545e03f6dbdc70d2ec5d9afb731b3fb51db8ed443d9ead95f1c67eec824b89b7682ae17b9c2bdda0c34ace6176ca765f86c8e8731)))
(br 97
(br 167
(pk 8 18 0x1b37b28a3de7259b4ae19ffdf73ad7f1bc6f061c2db04fc876d6f539c22da1896f4e739836bd291db79f61a361db8ec7e62c4b1cbd0ec798ecbd83c00aa62d29c76bb6de7fdb8d95ef860dbcfa3b7bc6cd312f71b6bd2b8edc76de36b7fde7d1b2b0da993e3886da3b18b676e338b652658dc1e86da0e6e74f3d1b4a583a59d624e11e6f4ad9263b1ce712b6fb9263724dcf8068fdf15b19d6ad59c73d61c75dabb849e464ece8f3f462a3dc565a51d385233bb71b9d91c32ec514cedc67297bb7f2c1dae03f6ca5b6a941df1c2bb97b69873abedd9f0928f2584b789e7dbc8de824aee7107b73d20540f434ecff76e0feb8326fbae0f68c720762fe38d59c74667dfae37a71de6fd86f6e0f6d09438f0dedc4b6f52bf5fe5702f7fef95d9ff7b9cae87)
(br 155
(pk 8 15 0x14b4814a447abb07540dce24b5ab0657cf38e5722d6a55372ab8c2bc35a9ac6e2bc364caa2c57fdb6fb29d8ca4b60dc7598568b9bde1dbc35f71055c6712c2bafef48e3ec9c2b540adeabb3c6712e885671399721eabb798f0d4112c77c7310ce36eeca4ad8478b199d8314b06eddefff38416562f7beefd29431484b3e731254bb760cd6fb0cad4dc12ffcb36d2e86c18ce5aa1a5c62258cfe649ff8db7fb2a919c4b17c2b540cf566fbb2b67dc6e12cb1e28b54a86a9908964addd837f959fec1b6c215256b71431b9832babbed7)
(pk 9 16 0x762b81e2b2ba791c29d8f248e4f2ad779e54ca76ee57c7869c412744c6b84decfe3a5c6c5868b48f1d93dbb95f8e976b19e6eef78e0737a5f076a620b4d8c6ef4be153dd02c1eac63767f81c4b711b73e520979d3b7eec6d19ca5c42f1c4244b292fd2c5605fb66d0e2cf97c6fe665b685fdb84d0e1e647839edc2f0c97dbee6ad82960ce112073897c179d985593f335b8e464f025dbc9b0093f06e60f6155d9582b8578eff11e972ab6d2e0bd27db97f0662377edca52e23c9e9fb56b8ae122ab88367118ead4bbb588cf7deaefe0729fc57d8b51ef331d9f1ae9f2950e096d73594b3ccead8ac91b6dc718a96296cf6c66afaee394e7b16a5c939a326d03d9f19d2352ce61b69743b7c30ea54a91e7ac9e2a3c9fb775d948ab25a48f9e4f19cd2db3994f1dacdb369c538b55e7c7c1c35f5ef)))
(br 121
(pk 8 15 0x1f5440e101473ee5f253d02666712116811ec38ce28ca70919bf719f3f55ae1b64aff198db76e6dd1e4fc9467e656652912c5637fecaf3238961e328ffc1f6583bcdc79fe65d39bccc25e82d1bff6578a9416c1931ffc6fdb8963b753a5c838c8483e8f2ba1c89546db61807d7478cc5387fb7cf31110a3de7db76e459f43c34678b4e237f6df6e609fc9b98060f2de8f61d4b1be06971139bcddb999b68647492917c1975c6dad4b21bec4335c9d50bdc6e60fb98de7db4329224ad7b5)
(br 109
(pk 8 15 0x32c47388294aff55ce172da1f4027a1587b96f26a856869f994f7b70956c1fea59fa3d8742acb1bc9a9d550ccf899281258d15b53582b67d06db5a9eff37f8f4384fbb7c77fd9f24bfeab0e14a7dbe258a764292b5aff8e3efb3fe68a8090782d1fbecfbfca4ff37c70ff71be397f826ff815ac2a87b614bc41712df1ff263fe151b89a1daa7c95ced70387fb5a1b5c9f0192fb5ed409c2a7dce2e71f609b67aa984b3ed92b88437df025402d67ab5855ae4f8e25740aa67a2150b87e7b9f04d2657b573d573)
(br 103
(br 167
(pk 8 16 0x4b7fafec1b6cedc61f6c82250ee1b94c65be9161976e9337fbd4e363b19fd4db26d16d1fbe1f7cea73ae18f29b7cda1da9d878238d7b0630012b6a55af1affe1c8e4a0d8e49e6777c70ffeb9d79618c62d39f70983f7ffcb0e3f365b8e76325fc392bf53f2f676e337e81303af68af9c205b79fedd0c8e521ced1aa60f12cda52631bf1c538dfb71ce13b2667f71d8dbcc472794af67dc7df7d151c77384cadaa61db8ec1b46edca4ec65d9e6e737d5bf0e76ec19493d7b05ab6e0b9060e6d32c76f3ffbcdeb0f47b5c0ca9cde06461c4ad5b461db68df3b065cf4792dd73de3d1d75fee11298cbfb0e764151e05af3fbf7cae25bc5cea98678eff15da46ed37e866199af4a4a312c65b495dbedef335d3f1c8132fe0bde705b746df34cff6b95cdee70e2929b86d63ede87)
(pk 8 17 0x15eedb25246dd7faab5dddadb29ab3738d9a5b24760a81d4af371e1b9efa0cd54b154c2f6ffac6eedff5842a26dff321b6b8f1d2e05e3195ef8eff75d8376ebe1271daed446dc847a659093d26fdff6d9c201a5c41a19eb65b624e3f9899fa65bccd6126638fe60f65b0e12ddb8844be392ef8db12a5dfe1f52df3587ea15217fa0c1edb4bb2a3ec8764191cd64b3ffb7aae76b8dddd6d87678947a20cf3539d7eb67b5fb74105e4f79b3ca7430fdb6dbc719e6da0d5f31aed3fe25d0abd436db8eaee71e9eccb7cf6504fea81def6e3b23b6cbb52b4cf33d16287695f6e8b3f8f0d06ee337ad769edd2e4f3582785deab893278ef3f6782549bce4f19d16798c3dfcc58de1cf4716a8bdafc7b531))
(br 91
(pk 8 20 0xf791cdeaacf398f583294f50e6c8cecf293069ef350e36688f3cf7d0181def1b2c182385c4b0e61565b3cdf76e70629bfc55b3d290a5964bccf5830bed5af57299440ef7b061f5e20af319d6a8e52071bcf1acdaf1ef16588a946a8e424b5abfd0c2de1b8c6d4b06d70ea95e7439290d35b0673ad407cf3062b67398322b54729047b583a9f52dab1b19dfea5e26d2b725ae2d475be56dae07149d75fd832b9d3e9ce44113ea9821ae075256c35d493f39dbeff2b8d9f583222919d832179b6da6d7ce9ea1d1515ce6cfb063de746c064f9ce2a91e0a7b9e7bd9e3622973d0e1369e8fe0ed29c2f27c6d922d8df14eb6f7a5c449787e76ba90e736bfd4b6b99eb93ad9544ca434a354cdacf6bbdd933)
(pk 8 14 0x22a27d03844621e0948a49c78ea5b3c3103dab6bb4b3ea5a871e2d718bdda378749aec3b1f8d91e382327489e21d50e45eac45ee0eaec8a967d50e3f0d77d1d4f99d5b2b8053b718dc119f1c3738e1d16b8ec3c1459bd4ebb35dc733edc885c3961f8d910d7038de7c4f66f3afd1b1b66da17bcc0ed723dbab6b51ae19a0aa85fc70f31b334171c8845ceabdbe0de8da365702e37a9ccd95e70737b2bdf04e8c18dff81d4e1cb5c3fc8b3e17bd07b9d25e21e8250fe39152d9f0d01d6bf8bdd760b74e3697696523a1aff039156f647171d4eff1c7713115cd767dce1884f7119cf7788a5f8f1cf5f61a0aecfa2edcc41d7fe675553a4895ae47b56b)))))))))))))
(br 151
(br 121
(br 134
(pk 9 17 0x167a23e97025a1bf91467435fa66880f2faee5329085f27697731cd72cfc3f087cd3a5c308e6a797813ec4286cb2b29c3d7cf25c29b13eee62d0fceead686c32a18d9bd49cc6647aa2f07b89a90b7055237a59cd5df4103e685537db2c4b5a371db99e9a9dfea5fbc3bc0899acbefb3d12a883ee779935b4df67bbe1b5702983fca1f91df6c3d9c41978637aa3ccee826b7d8d667df1bd04d6ae063585e25949443f4142a3df1e0aaf4b62e174bdcc8bc6c24cc914673d7dcd61bf26f367154768326f2e3863797cc4cb4df7674319ff9745d0af50c0be48b59374ab169ac08f931f0fd04faf2360af72abb990c24a694cc87e36770770ef745732ff0ebf9cc94c3318349929434110f773fe098c15f990f532b82d457be7739c3ca6533e2b20e190d4837a3851db299feefd8f1db8965232c84de5d3108ac9912b2c2b3d19a1f6f4eca36218580f526f79a1b0dff907ad1e5f25897231567308f421d8044a83e6edcc6de7d197750402fa3254105a9295e9b5706e59ffd481a30a3f354d804c6bda04fb905745bbf327a5f9e92c7a10f2636aec791)
(br 169
(pk 9 21 0x12f5545355e03f6c47abcab21c1415bdeffd900ffac321e86ad5ffb7a615d324782b6d6b7625d76d339afa1acb11ca28bb336ffd95db885fe47650706cdfa6f2329fc1e1a52c7ebcfbcc737bb7658deb1bb04695dbe514aff5221e5bdeff221b296a5357b4d98a5a5bb77f8c61f295f67b006bceb857293659bfde6311e088dfc3faabef11e7331d26a5a9d966fbb26a5f2c6abbd195feb5159bcfa1ebb3175db4cf7aa9b8fa0f435fe538dcedf4c1cf2adf7c0cb8b1035954b2e8ad7f991c5ab5d86afaec5ddb2bd434beae423d7fa1ab505e86afcaf6e68f5765f0e4072b6bc1a868be075aa9cfa14c356af76ff03bd4354b42a6480e0983fde03abd9429cc686835955e687be5d5f762b5383cf7abcc7319b94443ab5abb176aaadf23ccb8b69aae0ff7af818d76bfe55e2babcd801b1aedde89426afef23e636e9c673d06ebdef1f28b2def03be84536a23cdff56b4ae569bcff0f69fbd7c2fe8724eeff10abc898f37e077feee1e5381dea9fb)
(br 109
(pk 9 19 0x29cfa04b548d0aa716d7ee60b77f00cdb35fb9a8fca0e7a798e61f5e760790a9d76afcba53a343eb4aebe05f0a5dbf491bc5eb4f4066f3e9b27a0ea42647dcc384b2de36578458dcec3ee64646c4c3509a7b26504d62d5cc6a6b8a33dc7cfaae2ea8f3b3d5a83873415707bc8b2f389499373b2083cbe6f60875f356fbf63c3cdcdeb6c11c283be807d14265f22e8b7941cdef78d60f72b984c3ebcec3b5f04c339e896eb6d94f221559c3cbd9ad740cb52efbd89edeb6dd881ee37fae835ccb55dbf1f106862dbcf62b11d8b5ac316fcc6db60db4935fac62c2a8e04d5476d70d74947a6b576f00c7325067ca367a0efac7ef8d6b53d1ef37658ce6b0b11c8eb2adfecb3b3ee50f38c733d2ac8a4641c3ef7adb9ebcd87474dba34654cbfd7f730397b3d7bcec53e2ebe14ae01c061f719f50f295cf548128acee5ec1e10683320f6517d0619d81ed967cae8614c26411b67d7b3ef6b7e7a1f0f0e6a6b33dad8af3da59f31b0cfc325790519d3269bfc6f29d9046df4410c8dc0acaf33583f008339564567d7e163868040f67dfb9a80b1cb3e5f2db9441eec0da8194f619c2cb108794870decfbe458ab4c8ee259ad5c7dcd8f93)
(pk 7 11 0x2b43f8695c6de4571c2cbaf2fa9c3b9a0f6ee7ba7b29e058041cbe2a70db65737cc58295cb2cf8fe563dcc31ed63e949cc6e0af1e0bdb72c89686c7aba9da61401ddce632b8d5363ca477b1fb58f4d411a9efb66216506a39329dd8f7660f4b))))
(br 112
(br 184
(br 108
(pk 7 11 0x71feee9ae9c1757fec2964fb0523cd738266387d854b0d2f7acfdfbd4ca9f096b05124321f5d2152d91ecd97ec7d8914a1424afa813f7343d12e3265f3a9617d035256f23bd6378dbe8fa37a11bdd786f58f)
(br 100
(pk 9 17 0x1338b2c7c7c0ac8d828b2b74f234d6087c7bd6ca794f50b3929aac8e8d4faf2f85224d78b93e0a4eec20dbd228ab43520a4fd78d69357856ba6b059e9cc827a6b39fdac8259ac14ef731594bc85905ba6b032eec78f8a5b2234277237d41413dd764284fba527af1eb15b802d6e2d85ef35581ab26c68daf27c350949358172ac2f2787c03aac8e4a72605dbe365581beb8e535ac144b997a00c963b8290a887c2a4bbb1f4b16e8a355469485ba2e779ac21db2365ba794c9ba84fd3ca42ac853d1bd56405bf8f55acaec63d8d23a7817aad4d797c9f2fc3aec9ac8ae7264fabc5dfb1dc7d82cf7737a45ca47c2ac4a2eea48ef30ee23a65eecd2d8fb53ec2ada896f48b342cf262ee43a348e42ac68553c38b7c6d3c55a9af2d4d6af1aa48e2258b60410e171b0ac266384785f022ad3242b7b3a786b9327a907738ab7d8b25dc8e2ac3abd5284aad251ab1433a94831fe623c87abdaa16aa85073c7a0848966b06c62b6286c846ac793f593afe82bd01613e110b5828850d0509a92ef4b13cbe22fd9de24a784aaec93d8bba9617d)
(br 180
(pk 9 18 0x2bc067d52d5f3558deb16cded1aaea7bf54a31fb245c1773d5cd2b17278cd4ac40994aac6652c45d5e86b1f4a392648b8965222f342581def5132f4a52412de84b2ee0b55917278cc487f74f71ece2a87ec7984bb821c3f404fd0b38d2c0efa8412c569e0ec5154f8018fb1e558b602c7d3e7385d37ec4f2963a4fbcf5c4b5d0d8a2c637437d9b580e4b558615880e610b8e73e8ebc986accbd0b2e730abcfbc703d3a9eea0e61578bfb50963d17f307d455e4c74ca28ccc557a45cc2254d0d6e6a59855ef1e3f98bb8f57e611772bc94158997d7fc7a502eeb2fd57bee681cd8f130389653f68a2d6c90d16314f698e0392deaad8702ad8f1bbac9a648702e7d31e61fd0ecc1c39ce639d964386445c5dcab29317a9f67d1ac169ec391dc1ffb0955806735f93cab2eec78e637216f80d7e1d5f69edf5597e2d2eec7a7d642cb7c132802df1985e77a7c7c76beb3)
(br 196
(pk 9 17 0xb1bb4e31f723b84fdd75db2e3d630f46a750cbe8385dd1aa730abd967d330c201cdef3d716e7ebb39bd1e8b4ef30eccc86e735aafcecc6f2fafcc239cc2a72e9acf4778104aead57fee6863257be4535ad4f4c5c067a8bb1e08b453d31c74e1785fa7d916350ffd9163505d775ec5cc71d2bf8eb22efdd39f53e1e93f2463dac16c912cd64a1783981c96f48d45dc743478bd6bc580e610e6f48b80d8f99ebe627c8a6b1770382ee7d308518c28add46bae398f4865dd8f21c4fabcfa7998eac65bae55ec7dd89ae6baeb8dec79f40a63c6b296c882c794e5314c14f5b46eace6d9bf1f53fb1409f82c7b781c8ef23a31e474d7321c8d3bca7b956326bcee89feb86b665dd8f05997662492178b4d63d35afc2feb89629057982c8e17a687303bd2586f7ae381daf161840ef4d733d48f)
(br 84
(pk 8 17 0x164c6dd8baecd6c2d3d7ef9c5ab99f40e3177379c439f4de614f8105ae32e7fb24b0afd7c5f6f9ac35f1c4b730c7077e9cce77bd422eb114b39bd1eb468bf51171ecce7d54b7a243d6f3efdb1e1ad3ce67abf027894525baa1bed8f4f89ed1a353e4f568d62b6eb24a60efd22cde5f27c04ba5bd22efb5910fec8e358aca59c225a1afd7a2fd077dfa8bb7b1e73dcabc4d7a4d6b051c74d27bc5acbe39158594905c2d6b2fa18f47762e0bb168ba78961f44b7a45d8f026df18c2d7d4ed53b5a7d08169d4f39c857558c7a569a8d3591d0c05d3cbea516cc7a2e243ebf4f7d9ae4bb3422b9a787d035aa4d8b8d613266d5263ec789286c7abc753ff767)
(pk 8 20 0x561585deed664f3d29ca74f072bde4a715a76917428698e6316dde8c79ebc8ec6bd8ba91ea6a2f76309cc45db29905dd0a6537c8fd57c100baccbb8a58e83bd5639ed1becd4bc7140e174ca7890f7b53a103a6f9278420bba9a45ccb4571d151cdc70774ce7e45dc7ac6036f8e3b99855f598f41fd9fd8362898d09f507a71770fd6221d7eb705c8b37bf49f5d86c5b3bad2d7e459328642a82b55fbf5329e23a651720afd76ea1f8bfe4bbb7b1e099b242520e8d52d761d5e8f4295d8162eb742450746d3afc9f7e8bb9bc6f03afc3efc7a05fb1232de85d44cb7a965dd8f0a59b9))))))
(br 179
(br 166
(pk 9 18 0x61b8966b09635123660fd83b2bf6ce01477676621ece2169592b37ee65329eaadc737d7e3503b8ebb590f72bf7329ac667bfeb7361aaecd6df109ad77021ddbe351763fb4bc26d9c59b03fbc10bd0df06bdd971cef085ea2e6c3c376f41ec6df3f7d912c12826cddfefbc8aa89b179fb3d651671aafdfab70fbd2ff1111eb73d3610bec0ed5771dd27de08f1fb64f4fb09a49b07dabb8f93da9213f7837c21eff97b46bde2abd7da2c1b1f46b65643c2b7d20fff0917afb09a49b051088894252cbf4154b1a13f7e7e3ed254b1a45b287c45c7f9c0703705a2a0688f1155909b0d82fbc217f9b08764353607f79bcee0ec514843b1451dd153bd8b16cf5feab210356e126f2a799f9ea35e417b3bac8957631ec6bb324bfc374a22872370f6962438bbb0d26cddef0534bde0ab7fbe3a9)
(br 214
(pk 8 19 0xfd6752a927a657de49fa04edc13f3d985bef49e0169e24786edeb1725830f85eafc4b45c690b22b17e12ac260d213bc422ee2293e778588a8ae509f7fbd2789526c89ad4b1e54bf4767d479ea4f4b8f2149e36977a04ba52f2652fea8f0c5c7ebe6d4b08f4248a77b644b04f563f084eec4b2e7afe91f79ce1ba484b3584b4ed4930cb82f559c356bda5c4c2d8f46f2a5c2524d726a405585cad24a726b759c5ca7e36810b825fe16755a7eeaf35ce51b1083fa7f7688b5cfb36f8d85c36b1591561247149ac6bfb51f2643ef4f04b65fe51eea42df7a7bc1238496030839777529e3d5f8dc0d3b378896ea3d528b9107)
(pk 9 18 0x22ccd3c3d4f613bb3bc601bb51e03296c9de24897ec2a59b0d372fdcc58959c844f398d914a7ec278772921b923c13c4664a486e43ed563b3990598e9f670ab70094f4bdb7356f98e377fb931f6423f95ddc56f68d9afd3d2e15726df364397fd5649316427d7b7070456db8e0b4e97c5c0492cde937a0855fb96d0d0b6deff47211ebd9b7c75cb60afdca3c70b7dcf512eb20b2850d0d1b6f1a52e778d65b959c3d22e92493b96d0d93520efd14a5dd404ee7aace930b2cb1ba36e56749a9070bea71761aa196de136162e09feadbd00b084cd63844b0b96f53bccd7d70739b1739c3fd4db01e4d4b2d44c072dd8b7562ea5b587c0762ebf52c9645e5c5f8fce25f2ce18b1dd00e94bc997d55eb785fdfde12e45c9a9d4bc8421d2a50683a96a4fd59c3bb7b4ece05d43a90e6f05b92ed3b305b3bb7cb2d89def349b8a522153a4dc545c1c8f9)))
(br 169
(br 111
(pk 9 18 0xf79e77d52c07794d97040a8bcb7198f81f7de961008f87ecb5fa8f226c53a7a7b52f6416d082ba85615e962d2e8b83782dd51e44e25dc1136b906d4a1fe92ad2ed9497dc278bcef0d81d729b1b38d9a1527e3f6cbee3f86d72634224cdbc81d4b3e844bbe519fd793f49a9cfbf6771303f3edfe3fef655282b256ad4a0db2cde573d913ec6f1fad8b28dfb2977d085de17a686f1b5911e3879f6cc6e035b1365565bebc977d184a6d19643e4527bcea5f794a2ed34db2cbba349e4460ad63529bcf0a9484de2ef70beaf6be3ea4de5e75fb1705de7b2229de53dbeee5262ee2f62245efc36af55039f7ce262b3baa50de8bcb806fdec8a6242acd80ed03daa945ddd08aa82f7dfbc7d4792f06cfbb142dbc3916efce9a0fbaa92f1f3f4decaeafaf20171b8c61b1367d9ec8051a6f22be32c579118d353da97e17daafe81c8d03d385f9aedc4bdbc5302f4540ba93f03a7b356455ed743ec7ebd4e93b5766f411442a55d5ed129773d360ae38edcbbb78167aea76ede0f0d)
(br 129
(pk 8 16 0x3b8af31bed9437655ca4cc765910074f27eded94367d539bc88f58896b4914bd9dfa3130440c1f3eeca77135266f9edd44aeb7a35f2b06d569cbe57ad45ddbc4bb16b24725c32a52781bac9bfdfeb04cde5ddf448f2796f65aadd80f942bbda8b7a8b6e6f03a7856cbd42ef2cdd5ecaf24409f8fbae634d5deee0decb5ba7babb35ed36624c1c85765f7532c0e6f7d4b9e77eabd34bdd28979b750a67d00d31bcbab7919ec074d6557fd878afbaf347e87dd7de9711feb0f5fbd72d2cab2b39d74db57fa7c6bd)
(pk 9 19 0x9365be8239fe9feadd7657a715af50e6e24524ed5ef579ef579156ade37832935381c3b9cc0e6f4fc62dea29c7717d9a04f9807ceffe99ba03abdef3ebcc4a29569e038846e251d7aa5ddf4db1f4deeb81d2614dea1a0c15f2dfef2f62fb01c2afd6f79c6e9365beaf851d768cd9b2a7b2e90a9467e2686848296b4933d765f30fabe0a1322a2d435964cb8be869e8fa0c81d0deb355e3ea7b006452c8f53dbeefb0737037659c41df56a63bf7ce01d95e84c8a135e9e1fba331dd4dedf700c262c50ffb7168144ae387edb2ee63578ede1895c7cb063ddcf74344f21a857b101baaf697de67a0c65b16d9b28d677df46df7516efd7fbb7ca0f84b7ebe7b34606ba82ca512f868eec5c94d849897c271eea0cbb737f987775e3837834d9bdf7912b07bff46c0ef50d4f790329309f53a96492595f84bec1d5e57a7b780a5976e6e7b4e5f0325f7d86c4263df58ac67f54631bcb8f5d46e6f18d3df46ee5f71d26f58049e2cf5e3657a9ffb8f1ca2389f093da9fb771f2c3f594c4a38ac9e3c3faaf7bef3791d9)))
(br 134
(br 160
(pk 9 15 0x6cc2e0b72292dc94cc507e5f4320c4b1be561fbec2415ef87f6a8bdf88e096f5ade6e2a19724a6a41696b383e82450984b7c06dece8a9ed0c7d7eea132b3129076bf602df79462c3ef7a84afc96e678f27cd2f1abece61566e79d4b529cf29f602d23fe4c79f9dbe0663afea879cfdc0c7d7e6385c1148bdd8f88a3579b9ae5be935aafc0594bd2f6fcf74b593606ffba1800ae42f9ccd680477c59df95f62ce3156e2508b9152d298510e37d8a8802bb451bce4587e18b6ba588becc6de4c8b71567b921c6c2fe43ec43da0a3408278cdeb58ee862ec68549324745ee48323c559060ba650aaaa4cf29331c21f23877cfb4fdc852e5769316bc98e0ef25e9f886cef406111ea1a10f57d3b55980fa894ac4268d341662c4a2ba85d9635f62ce3d7485e92c75117a251dc0fbd1589477df01a2fe6100dd812fb588979566b679b7c9e842593148baa6b31f9b6f)
(pk 9 17 0x651f50a361ac5da49df74770eebac65ad3f4f8b9bdcc00631fa9b1fd646e1f88705f3bf4de1bc21e2ff5eb0512f5095a46c7ac2ffd129bc2992cd69faae631be8771d7f57e012a4875d85f487e5b88ffa9a4b1594b3f0fd59b48972818dec37512f6fe4fa09673292175812eca69600cbe5dba80af9bb7094213843f52f07e2d751c38c947e8c06562e5b6178576e1fa930047a2bdf750fc068b98dbc4f5d7e812171281aca4201770a2bf6efc8453793d76ec84c60f1f9535a5560efa42edbfd2ec4a751bb491920ae0151e82b70caab4569edfce6c52ef6630170a3752171cde65499c721f3e010b0451f51efb8ea9afbcf6f43d3782e5a83be565d2d6c163285b16ba9978442177adb258ff01fe909299bc108c64a375fd69b3dbfde80b9bd94acf6d442315e46e05cf42f1dd94874a945cd91))
(br 129
(br 160
(pk 8 14 0x37c2f69238572448243f29033d07ac4898fe1f9a8acb90fdbe3d987ebe0d65cdb7c8759ea1eb3b864bef26f752fdfa13753797c79fac168613fb590aeede0ca95e5e8771563ee7b3515f8f3ceb9a5523e3d0815f42588426e9527e141751348a3bd2bc437e95e26c45aec7093d93ffd49f57a1922055899afbbf04a49284c8e2b0487fa44321dbe474fea7785edeaf104ac5df991dbe6fa785edea52ec7740d78f81b7ab102f15a04ef69f22ff8ac59e87cf3dc26f28ef1e7b3ced7ad0853045b7883f7bd48da81b12525d8faa813bb6faaf56f79c0d6a9e63613295882f537c0c1d261b1edd86fa917d)
(pk 9 21 0x125b88119915be561b7a410da1bd0ee7a7785e4f33522d8f9ef1b93f409c41b355b93f59dfabb22de4de246f40da9c668963d22c6def1c4de9302a5cf5e1e849c5ce639f54e37de8ae04ca0f78e77c83558b5eb5ca1891e4feb56ad1a55bd15adc3ae26565cbce24f7a9be367d3d17e246cf5ce39c39d4e6a594912f1e5395877158d9ebada9b9bc093d3537bde2baf4f3a9e75a8ad27049341751cf726cf548397d2e57b28dec3214a77f8f857b0457194d2c66f63c4d9bcc67fe51eb5c9b7fb282803df5cfbd09dda30acbb3fe08dcd9bc9f8784d8dd3d93f4379eb8066e118c8b4f6ca991144beddfe6df71f32c85955e07063f2df0276e0d92d0c3dffa36aeea77b30a6630384ffde3607f3865e7abd00ddccbbd39c77034dc265d98c7bde153b2c36a7b971cc6269597606b8fe13de8cf9e943d9ec561339c775381d260772b3f44cf44dcfd2e1371e94df9ffcf1e335d9d756ca7dba929414a483408e16adbe210e43ae848aba9582f53057b3bc694ba2a69de3bd354aec17a314e01a07cafd7d355e0f8d8ef7815787df827729c6c0e6f3f5960155d87fd5eda91))
(br 114
(pk 9 16 0x9e5b9baf6dbdea53e847bdfef6a59bebdeb539f4e685d4af09eff2d3deef37912b06cde9e2bcfa9e2e851a8f225d0698c578146a3cc7226ce613cc6de1fbcaaa10b51b8b6f45a44e7d7646f1c449696b3d4fd7a9dd440d57dfb06c8b658b9f554f7948530c9e0d7f98c6b158566f5f814c4696bf464b2c5fae523aea5bd1694b39dad7e52c454b17c5f5036f20ab50f93faa3737935cee7f7261bee79a1316c3893f75cdd40f4e25bf79bce74b1f54ef26f1bd542dcd5154b730e2b573a975f3406a6d966fef3781b9b2131b4b98de099ee7318c9dad25937360e487df5e9ed62205f5ec1645ef1be229ef263ab1b9da3ba52c3afefa5a9dd4e69ea52f93e784ff33239061b02fe55f4aba11da172d8f2177bc9fa5eb917bb21b01f4549058326d0406574b692f534f7f793e1d5e9158b78709ae96cd2ba339a44054509e42878b52c14901f36cb49a5349154af2938b7a08a3e6f4258b5d7a9bb)
(br 109
(pk 9 16 0xc79f53dbc456f091fcdef12ddd943e0393cc787d96d4ea3b814ab995d3c8f36f6563cfae6cb07ce7af5381e3f2b1efa428deaba7383bd0149afa377562ee62eb7a4848731bfd37beb1fb60fa6f075ff50e6a7714fa6f5fdd5aa7806829ece60fc0614ce65d3d1dd1dbd8fd908a0d65b1de65e62543499a59aafa4f37812f7a1aa2896719a4f73b986ae2b7ce22060b8adf38d9cf2362dd02d5c15fb8adfbb5741b692ade6862ddf9c4faa3c47052ade66b374f1ce14d8bb567a711c777520e0ee69126a35d29ec4a5ed04b22b35f511c0953d9a964c54921c6c3f732a8deea025582cca82377a86e652f23e070120b1b92d94c4d8e2e350d43f94d150db2e6fa04187e36251575b37e6b3d0f8ab1bbc9671b8ab35454913225f3650fc32491f65ced58f93)
(pk 8 16 0x38596884476858010ab40696ebe72da68a7f31560e33fbb109685d95d47537f783f9cde730fbba8eec5fc79562ade3c6aff3ce9f2d17b47df1f258f18e5c1688a9c3eca853b53524221f9900e22319684cbafcad0cef2494b044e69918ceeefb522a329bee5ec3da3f81786dc7f0f6b576a2d5cd0d0b7f8130597b71e5ed1fc37b99cf6a8add07d3645a4ce6c780e1dd5e3f80cbefe1e96ebe725e65e806a77147d1fe775d1681f9dd497bf2bd9))))))))
(br 109
(br 160
(br 120
(pk 9 16 0x4f6f2e66f128b2b3a65d41bb9abced6a12ace996faa2aceb05de1554cbcabc00dd6cbe73793842685bc49e10b20a846e761d8d5fddbefcfa1ab4f1de3769b999764ec1c59c6ee6696daf6ca10b4e56da640736d95cf171974dfdd1741e12758565166bcba8ed058c5edafdedeb0b837735fdaa14f1b78cb8a3b0d6fd032dbb9f9afc7c7ba080f5a8511faeeaf69653f3358a24f5f91ca24f3ac8ebda111d6a6b41855abcd60382238b66bbd8cd156ce9121d86a5b9daf1315a675ba88476418909db5fe675b5885a43851ed495bc04af96504d6cb45fa1a9adbc098a30343f75657e8ddcc02b2d12cd9d72ea0efbbe08e24c504a47d3d5440e31c3be75d9edb91f28c29b1520c70a8ace4bf369882354716bbe4faa9b8e10de889732ce1bb4cede4fa0e13ced54f300261de212956e3b51e48ca8f789a8140b232df2f87ef209bcb7929d9674835d2c54253b5541dfc980ed3f730f34b2b5838428ec83751671e25774cd9dbc4a15a405b3be9a44a993b73121bae5a5041be9e6e15944a050fde4b2ca79ceb0fa080092e93b03b3b90a3b42de41083691baf87b3e7306e1559ae9564184ba44dadf977)
(pk 9 17 0x144481dfa361362ef2af0325f2e80cbe06574487a1907a22eee602cc39776905a4eabf43c996dbc57b1b60d128957df85f0313345cc7313791741e9973bf1f0561e36735789315d157917aa238acdb158188e037875d73120948e243b3695f1b11db6d224e66a5eefdbcf30ea361f1bc9b9d5018651beb4572933983be8a2d2af15b7836ce15d78504ecfb440d8b807fe1d80c7a8745260e219dcf1e2ee86ff824ed431b8823779d28726430fd1713d940f410853c4e91ba19773b012853d0dbefd4b7c10e5ba86db01d3c4cd523afdbc0f7aa08641df40196ae77572ea2e9dcbae603abdad3c0dcc8903fdb3591c95bc2f65ed54c0d3d9cdf77c14456eb89eade11c530fc4f897f9531a80a3353cd9d82a21d46d41dcc4fc56590274a4aebce35791b9d8371ab98ad9fb5bf93d9))
(br 166
(br 188
(pk 9 16 0xe2898e21f2040ca34b38bb98399c50dfd0c1cefe5942671c5cb1b57cc20eadeed93d2d8965a6e60e01f25130f6ee39bd0fc04d476cc3bdaa6bf7315a8f06c44cbdaca6d374bda19bc09dd15b4a7b9f657f05fbceea7afe1215942789f13e58ee9022d93e1fb5fbd869feeacdbc6e5d8e0676880b5fad081bf9b580fbc9bdced3f7f386f317cf4b29281e71ef105c398285c3f379c7e93285f8a6a2ca172c671ef5a7c699f7c4ed13379bb80b9f35b283b7dfe9e5fc730fc6c940751e57762e7ee4f5fe52580df3e9ebf85650b22797ffdde3362d3f7b1e6140d51559da67dbe0ff5a12fe13b4b6bb7bdf9de7a494ce37fcc9e19c1a3aeca7ef47839e7440a79d9d8be7e37c32d302d82bf6ab7fcc0fff1f738d07593f163beacf53d8db170f47c25b2ca0903e0b6762a459de8557f9b113ff01b96f80347a17edf8144d89bc6f47b629ab064b78142033025b0752742ea1050014edff3786cf74f1083c9f950c5ff160793c3ebfca4b6f8df3df31598f68f3ddc75d7093d1e8f683577bf097e0703c277d3c4bd0c1021fbe7be7963517)
(br 153
(pk 6 11 0x645f987e175ad04f78e18ad269556b098299f7c5565aad6459bc267a37be085673dd656be7447cf3ad)
(br 111
(pk 8 13 0x7748d86caa36ca8d3a54d175b8c2236a93c36aaf2b73bab0d9ce1d375106d7b1aef4bdeaab71281016f2a2fe70d8283ff79d1e1f3afc099e8fe583e3a6def4d6107ce76909aec3baceba0e71fcff2d507de9793d0b2c0670a69c4c239df7f7c0904711b133ddbbbf57e3ebb6139c7a413d1f39d17b87fc14c59c099de07646c0af7aa945551a771bc6c95956e713a328d8a353414086a829eed764e994ff36bf40a2ee707)
(pk 8 17 0x3cc15ccf43faa31acef78d8f471ebfe391c67df3cd1712c0a5ab62a76b0041435456cc3f3cc240e3bb9c6d538c85673674205cdfa125b829fbd55f87e36094f4e7e67bc6cf575a78e01f4aa9ad74cfbe799ef03ef87e12368bb9ca2bf309a5bc22ea26a6f1748d19c835d2ad190fdf12dce399c4c238b78e282e39171c719ee82c99dbdef657fae8f5eb37c687efb9e041e7cc8be380b55ef6ee1fc6ef878ef8d9284bcd1712cde6b6401a333a6d96f7807097986a671ddf02a2ee711b443798a2b691bbf77def22cd9ff1a5e66280b673af78e61fe6a459bd24c5df7bc3722ce9be8bb9c1e04611047722cff356f839d33e22a5fefffa8883fddfebf80b9c1d5165c592c3e0c57bf3eff28ecc68ceb74f))))
(br 100
(br 168
(pk 8 16 0x102b5759a3a3b71b2552499f41574851a0522bb7ff07590b3f1acb4f055fddbba88726763701d30eb3e133e874fabf2d8286943fdb26427a3d258b18d1b375a44a143f6c9825f263b1a259296cec468960be646bb712c96697e21309edd06e4df54d5109beebbcf6ea1d613e8730f05afd74561870f7a4b4c81778a1876ac67d25e431a365d67c11a259db9b7cfb546c3dc61d9d6cfc86cfc68dcd36548292874fa46b7d9f0f052e8967699108b6e359238281675ae8eeb7d905de645c4b22a78499f43dc6f57e71eca980d1)
(pk 8 18 0xf5f4d0ecd24286edd1ae7309f5cc9f1b2043c162c7445b0527b7d9f1e4708ba674c976367b11a0bb66136f92d13b1b0059eece2ac992dc6991bf21b67264a590f6bc2df1b09558d146362745ce7d0e81ed10f39c6bebc8db081b15c7879ec31592d3227b0a25e3af269f3e9843bc160a1f8bc6d6f98c207c154bcdb6996c837fb64cd930917058dadff033b7b05b7d9fa2360efc88d2deb191a4a4f1ba2e77f81fc987c742347e75260ef26e7541ed32ce63b6d8e8ee4b440fe5896714060b3dd6b261092977202079244bcb62e4b453e0b7935c9d835ba3a498e92c3779b261f9178daa0a3e03e11ed32c76ead93992d173d68528d05279d0aaa47e5fad61bf))
(br 178
(pk 9 15 0x750186a24c0c77cd76a8663b378965bdf9263b2380b2615d4674d71ddbb8c0a3b6fdf25097bc384d0dd688eb7d58deb6d8ce84aa4557e0f7aef55d9a6c535d51c2ea0e7b0e8ecdc84dfedd58c1d0fe385f3015d44de3c4b4d1b6b6e0b906330f264ba3a699db55c6a259dbc299c4b985f12c760a990d6de13ee45cc2254f5bef0ddc3e9c0fedde292120783e93527445a4fcd26abb76face1980bc712eaba9174e361757f6c25a4ddbd51b7380a67434cbb73b73084c23aba1f3665f1d51c6693c541d57c769a4baa246daf884950424555f41a245cc23b4e413b736ee84896be1f145b774f749a90d3dbb6d32144b0f9ddfd6e2e097ef7980be9338eb9e6376c9480c94771d5bc2671e9379cc9e1c06922b229ebcf8fb72ce9acb0d952eb79ce3f48ef22f6e9933850e7255d03ab5ab26e32aec53396ef7809d9ebf5348e30af333a4bacd4707)
(br 184
(br 82
(pk 9 19 0x6c862fe76dbbf1b2559c3582d74f49636e3b6c37cddeb75b05c643dae3b6ccfe606cddd2f6d81ddd2f33b677cf72151b6d915b2067a24db3a93fcc091f97e0b9293d74f338604e20b87e596999cd38d3b71cdb13d676d9c71f92c151b4e3601312e0466378cb6fcc56636db0574bc48777ee7c5c5f75ce21f04b6f6590f85f6f1987dfa155d17495b25de3d38d9751a12c485573413b1d4257c298ea7e9cd59cc1f1da7db77e378b8560ed7dfaaa3512710f741712ddb2737562f7e36e7ad2fc09890ddfa04e9ecd729a4f29a756b09ab03190f0cfac94f76c1e895d498df306ae3b1727fceb46df45fc02e772c58b592535fd3c39b577facd74ec4f13f644f5d05ec6e763a9eba58dd6d5a673bc281ed30a799f8d6bf62c16d584aeb992cf44a71be65aa09f5d44b799b07)
(pk 8 18 0x9337df8e616a3b674f0727f64bf3081cde0de4d5a6faa39cfa1629ba69f59603d3f6acfa8ed4d8107b399c730755ae78b9f45692baeba9f01c6e1cee67d45bad8c5c0f0d76855fb13e8c5254cae92c039f4c65cfeb75b5a84b3e06e1ffb55a40a64966f5daa314157c64dcc735f4db399fcc0102bebf345f1dccc27d3ad0c22b0c6e7d2592aeb8c0d6ad533adeb5f894de1f27cc2e67d5699f6c3aea8d8799b80362e0be71ad9aa36e70bf5f10af15c74f9ce476598ba28d6c54e9ec5dbf71c24de9faa144687f1767e7a4ff98dd68317cc5f1d0fc6ee4f356bad84922ee23437b9df09a9c62f9ab40636fa663b))
(pk 8 15 0xd64ff5f475ccd2694f8ace71b64af7a65744b4878b69ac5cfa2f8ef2f917869a4a13f277533e75a6acfa0c59c277cda407d532ba9a0e2b4261d49985bcfbd408bd326cb6dd6a7f646587c75d5ef0f37fe9054312c9a7eb441ad7de38e70e7659d62eba6993308c5c3fa418ab9c28f4c9987cc1f6ee27e4d9627d01659ce5dcc37f5a5aae4f7232d5bd60c98459c5b93217ace8f13556cd6cba8399c14e7d0b54e393dfe6dcc658d9ce9c71eabe81f3ed507f7fdec2095d75d27afc9f6f5cbfcd930b173e87d6f0399c29b224dceddcd6315d57225a69c4c20fef47d3))))))
(br 103
(br 114
(pk 8 18 0x17df775ad378b917b66ff93ceb52aebadb64bfb9df1bcdf5cfbcfa5dc886f29dfe6cc7227faa9e967de7d6100991ff55f7a1a7d47d314e470a65d05defd4ebecb1badc5d0d019bc3b9d4df3dcc7e607e1a535afb443ad3af9ee820576eab7e55f78b77385fd684dbebe3b71bf9fbd4e7ac28682522de74e471db8de590b6cedde6db6fbf1e6b3b7c348f90266c379b08b3675afcdeabbe0a4a1b0bb7e9a3feef530660687cd82aaef81f5aaaeee7bd560a2ffe2ecd051560594c0a44c6a2a98a2369e0aad2b48a1f3af)
(br 117
(pk 8 13 0x3fd7e44caf7839bf4c6ee773d3580ed37143bbf73d784294cdeff03871e459dcd6820621b47f521a41070bd7536ee2dfb1e0a6097f2a18c65d7072f9ce6fea0bfdf17a1ac7abd4e0da15d239d42875afc5ecfc0d21ca0e9f440bf2b1975d5e2f435ab7f9455ebda6cc079eceddfea2af1f4de5f75115243868df7d6ad7fabcca21dd5ef378dc8a38a277288cd957e5f4354eb20d91ff4f61)
(br 116
(pk 6 11 0x7939cbf82dd73d2299b6d0f4c3d3b1e99aa6ca37e488f5b64500da322f9b4c4a229e85dca4f74ccc69a95fd0c0775d55ea4e561)
(pk 9 19 0xde3b39cb187d5ef4432523b2abcec4f41e0b5d58f0c7affe21bd191d7c7eaf8caea444d4e1eaf1955f55ef98cfd1e1d964c783b37d1eba1e26757a0e651dbc879eb4df554e070357b170ed5aa7bf128b84325c7d35458ab2ea886be6b659554597971725fdf5a2fd1d9416a72208b911301817b971bf30309aa0a60c6126e6f2145d0c1e0bbf63cbb836776d8bf63d966401d6e3b2fa0528c3ea701c3e5f39cc79bfabd1288687a6425fe3190cbc97c43697fa10f9dd325503e51780be7b1f45198afc64be3343668ad10bea1a0712d14b926a7f2af922499bfd94367a0981c24de7ad59de77af4f610ec6c19a6b4c1046944b09bd6864a937e1e1ceeeaf559a95944a13d944a6fbf67cf4d839941406de5cf58b9857d043b53ab526fdab0d9dc4836f7e981c0f3dcf41f61088823ba2a423fe7afff45c2cf7f7d43005e26641ea5719121690be416b67b545e0f8862f09aa713080df5fe0dac57f055f8ec75899b67e38572811d9173d03ec2b91da64f61be5fe472bde01bc9bd0c751226c643e0bc06b7b2d508aa2e097e9431b9d84f42de1d90c4b0a31ee29917237ec797752df))))
(br 129
(pk 9 17 0x77d6839ead689e0f44443603afc3f5680ebf22e70bec5ce2ea63c6c0f9d98f2f9c58b8bea8711a98b38bcd0085e5a0e1e579d4749e0fe748e0b31ed198e23010bc1de87407ea144e83afda53cbe63d2e24965784b185ea5c1e71fb51dd7a4cc22882c1185d7968606d7a5c71ecfbc7e2f5a2faa13110bb5a238b859ea80683963f04909847815cbaa351d375e0bfe32d4476169ad2250267705ecb41d18e95476366d6ccaf3ce3b554477979f848fd0c12dced18e8487cc2f269430963e5c5c9d8e972971d177feeff0ba4b22afcb036676c7bfc7554c271d26efc1d1ad7a4de475ad54a528bc4affd2a21d1726cfd9b8a840552aeafe220ba98e3a38b1a371a1e2d34487f17bd07521eef8962fdbe44d836974339cf6b43ac05ebfc6c1ea89a0fc22611dc774a1a9bf3d6f8077bf67c5fa4d822520b014d7a0fe7b7)
(br 117
(pk 9 16 0x1be7327b3ebc8d8c79ce5f75df02afc4191d82f5de7b38448c5f1bc4c7052082893ab7739ce6750a3652dd547a924d671aa0842b150dd696c7c041c6587f4b1b31dbe82810ecc71ab2c15040fe19a5a8f41520ef21f7ab1f0d04afd9624c4baabf73b8c442297096b3a4eaa883abc3d9d3bd96dc60a02b1ea900abccb34a35d7491b4157d515b96af551d829c22946b29b3e3b12c441c4835408ecea3b0571bc9b3110786bd3a3fc6c1dfa07f493bba1fc47fd5301c4403a14930e7a759dc06bd0d03b69a159c1c653ba0a924778f175cc1c9dcf6d45e17b50515ff1f476370d63c05afc27d71cd7b5648e0a1baf10a4c0d69a643aed6356e0e03f9ddd17ec7daef82d57829db2c71e7c16480b67215f9d78d65da838bc24ac416213b077e8d61c7c042f059ae9682fb0da206d0d78427667cb184d7eb247050dd7ba8160b3726c6af8d4f68258dd9d1070b733e6b6f9d859cef7742a8d07af65ff8bd88586af5030d3a9e49aeb7709849489e7ba602afd3dd47a535493f274291d1b4f09af2f809ebbe97293ee29aa28e7e52d319c1df452dea7b098786fc62bc5db897c93cfaad051805bff61c4a39ed7e59161)
(br 113
(pk 9 15 0xf093cd9686b59968a3c7afcd85e3b016253ea439d798f1da341d87cea5a31e4f87c7b46dcea876b6e638d43fd7b2c350bbd867162998fd40a78b5d7339c1c27b2cfa23de6961b143276ad0fb9a8f86bd0403e70c85960918bd6a6526bfabe40fd7e1e49826b53f450d0e7d445320eaf08abcaf1493e25975462e023509eeef6c3b8da3c5a94b890aa19c59ce8041c42b44ec47a5c8e2281791a83c35e82165914454771bcd7e0ec5e8b48137e8906cf163507210015fb4d7a79d17e5be5908d40bd6223a8afc0097e2509546fe6cc178e9024b9623a6afc05879e8bcc787550a8cb86afcb3884ec248e2381fa9bf0065b5d9ec350f2fc9128afc6589434d0bde68122075730f358597c29848857e639dab5b8b8c5cbe61c78f51789596122061a1559c6c1f1797c25cea817c7eb6a8f47b4b5d8d80e8c35f438dcece35848996e03cecd627b25e095d50058b8f393511f21908dbeb9d503b0f86137ec7977)
(pk 9 22 0x3b174347d2104b974b07c2534ab436b40fa8a7c1e7d52cc5d44eb7363c2ee1d6248463e1b44513e96859a2d34041c771702d413b5142d35e9e671962948f0f6d19ecfa578658fd6ad476f2ea07d746ee3f5f5aea9376ec22f31f54032fbd4ba821214ac39968642f0beae8a66b1b6ee19a5926e30db8c4889d14a7f218a98b647b8ece81659d750168beb08381fc8fb394b4105b8646aea3ba5a8f2ce741de4c7d1115d81951e22ba1f56b0c343fd6dcf5a62c66c70b0f675fa1569af62e868013b3b0eebaf12c5cfa18060284244232cb1485d71dae34c956f41c1d075d6f41dc67d35c368a5c32efc0e869b03ce3f5e94c8a6ffda52e024d8981d2f6ac29e435f87d74842123c3e4080c5ebb5418a7bb2d44517b045eba0fea3c47ba85b6c76fdce8685d8ec76e590876360fc178518eb6d337e3d1e8c512e585b3d5dafcdc37c911dbe58d18fc59da6422f5aa64db6fc82b087af72f9963e0fe25ea2a9a4dceeb042507e0a9769aa6eb3dc16c232ea83874e966db08882891023e31406176e5a7e36b8696659186be805a5892a976152ffe1c66f485343202252962d8ed0c28c1dc114c242efd8f2eea48e8d))))))))
(br 121
(br 160
(br 164
(br 167
(pk 7 12 0x10c86f404afba8987d7e5dd49fa3607fbe59e946fc23ccf618ce973b37c3ddf1f89737363b2ee4b3fd0c7ac5ea52d55375529594afd7fe5470250d86338582bdf751d8d977d90ec931b7e959bc43251adbcf6a379e29760cac6f1282a5f4987e3f7a9d98dcfba97b2daa3948def1e20ffd0c498ec7c6dc66f8684bddb)
(br 143
(pk 9 17 0x38a1c2b91daa8a636df06a37e2994530fdbe8e28b4be4ed8563f8d59e0f0586e76636eb2a329583cca8724170dd90f666a5b7991441f1582ab621e7dd0d7c276edead0cbaec59f10cbb8989fbbf3fc120eb7bf75d712ead653bb8407282dd6546f89dbbfa5810e6e85689f621555db05b35777551fb12951df7c2bb89b7c07abb8ddfdcdedfdb36fd085577bdf37c266f3acded94c358419cf6baff54cff37d02ea23c4aaff7dd7d2f21aff76727283cca17a6dcdea517f9502c19258b6c50690dd6d2e5fa4f8724bf71ce7c0f21bc7f1aa881507a1b2bfd1ceadf92276c37b772f60b5ddf1b03723d7477be6f85316c632f6bb77737c26fb8905ad873be35ba07e93df1b23c2b18737447ef8de0ae509fc98bb8d826beffead60f31b8cc4a676da7f6dc18bdfdb67c8a6f8d6fc3cd60b2d82565415860defc163306c5244ed0f03f8cde937e4a04dc66f1a8fe82a6fa15db03267c5ae89fb73)
(pk 9 16 0x4a3a6dc393d4b82f04a8b2dd7fc321848f53f0bc965daeadb302c391dd26aa4c24cbfe228cb6860991efb49848259552c6e12848dd1c670b7f86452c483befa04267bbbbec17b1a5897be0b129522aca22a2d097dd008f3caff7d9be92328873ee6fdf2fd2c4a7f75ac6da5cdb6c8182c19e4b2809f18ec1e0b467ec656cf1a5d0c14bb9b9d4fb6ee0b82d24da180f2ee23c1633b2ec8176e72a486164de9309c3258ce3621b2a4b3c4383f642ee92338cd48aa80977259b80d129f765798b2aa05a4ec94c3096679ccadf8651da5dfa06cf498fe1d80d4bbf44d266d9d99fdcc550927ee60301f95ab094ab58fe19cf995a30583e3637891bf443f0010dcde5db0966c51c8ee2aed96b661139db12cb5b4330f9a4e51bc5937f9a498c0c497f9acc62aed89794c4ac1243018166f7e80c49fa1fcac2a9a91e3f8d2e616f9b9e3dbe0f9ca1b3fb6097ca126e8755e3c960b837c5e241e0fa4d2e566fd93772f6ff0dc3fdf03d84dfb64d54c35df06309653f79ca94533792d1ca452b84de45238ac11e6f0f05e6f71edfdb43921abff4352177f0d)))
(br 169
(br 147
(pk 9 18 0x203322b6d9566fa8ba83fbf9262ab91d9f559c8a4c83dc658a418acc3b00a89d627cc03f2b6fc2017d2e52b0cba994cadb7182a29576a1595c19016367e343c652e0f22d28dd4bd00695a02597f8ceea5598cf4ae3fcadfabf1b95dd73dcbe63e0573225e338255fcda60e4a5b6361b77b1c2a57705f5129a89cc49b652854ac16bf1adb4db27a52399157ec030c1a5fabac8520d1461a6dc5bea572e4eb12948ac4ff7920e6dff3db2b948bfdb1594976bae3b89c9b56f14429646c3631828fe1faa91e64aa21d9e31ba9d98b1028e64a8f52516792aea2b9218dd7ced4293d75c5729b5ea2967a88de98f5013ac165595ca417f8d3f39b47244c981edb0dba394ac57114e32283f2a97a3d2b86d0caebfcbe63f391b61e4321dbe59c24ab03f5b97f4c066543fd36dbd1cdf1b2b8b99919ff437d3f9309b7f991)
(br 143
(br 109
(pk 8 13 0xb6eb89b7c195f886165242aff5f87a66090a8dd7e718ce169903da8a7b95775cc2d9b46373ac836dae50a891359c863d99efd72cf805fbb7cbf6f8a43d336de080e0fa2b6da655655d1d686805b68151940eab805677ee05a190cab6de01b6ee7263990a98a956861f7ba0ef8a57255a1824a575d62620cae877ede415d05b0f5d19d0dcc13f13be36d187e162aa40281516cc02fdc2ce67c02a2876ddce4c22dd6da1a08ffd1a90ce2da191554a48649db295ec360feaced122739)
(pk 9 16 0x970a248b011172cc8935c29975aa5587708a5c4877bb955c2ef62457a622aa9872ba1e5db147ba9bc43df51e52d37e8a625a331c15d0f4c8794ee2b06cdc5ec64bcaeebf6f1a5fb745a6bf1b67a189672244c8618c266594eabf08f2e67b20c48941b6f9dc8a2da5f2abca85123dbe6fce558cde24c71391263825434bc9bfcb3955c2ee5936dba86dd67332e7243061f5fb2c10b6d1a943c36b96fbf5544ed9748e59157aed596539069748a2b01f47942f727a90c41869705937ac937e911b177c555ed3b5c647139c89992ab4655abd24aa0aba92ecd4a5d4ca5c29794eebc495353d849742f017ba17d507ebc47628b854b360bd74254ae6ecf2bf40512921f0bfaabf9855caff4ba1a93cc6caa0d31c23d34a46fa82962a58d0e4c45eb121620abf0fe4dfe40554de5991777c12e65519f829dde39416398ee2514ca2ad541734613fe6d4ab977))
(pk 9 15 0x2b85e8626a5ce5fa436f05891bc06371d6c55aba18987e73f60918c1fe26a5899c9bcd803ea9a5e266c3e63a5d4bca5dc032a57fafbd7fa97579bf00efafc1912c1bfda3099bdfa377ef7ba84cdfb7e60b37c49fbc166595a65dc5f03f820f215dfdb196f6252c265c91ffe0abbd0eb651b12bf1fe6d955c2189c5914e3c0b05d95055c1ef54913982ee4e49c977ff0bf92a523c07f7c33fd557e375fbaf75a33ec97894abaf7283f641159cdb3f5505c1672a588ff81d2e860393943bf7592a5e678817fca5785390518e3725620b0882cc70932d9bd4dff4929ea25cab4e4b27da50882d77fc7fdd17b6fe48904563848b7e2f37f8f44af3221f075bab392552964254f724f4eb8ca6fff0fed0fa3dd29caae165fe9cae54a0d750deb29ca9444494a22115296805eef9c15fa222b14527675294bc1487cff292e38f2f6b3cdec7292737f247bc62e47fffb844b388bf494defa504b2babdf25190ae37caf7849f7c28e062c987e71e61d9e360d126a88929bde37d43deea8df9bff28415fa1bac58dbd9441139c8b3c98dbd64449779995)))
(br 134
(br 143
(pk 9 18 0x7c3589384096bdf0f5bce15477f8497dd0732527bdc6f323849e612d306c30737c45360b0d34161fa9417799ee0a36d93594dc88b955c0ef1523a0d941d957f6d91b4d4b8b91d851b11e3d7becf87e97120b68e36972cc0664dc2caacc8319dcaa82bb2affd9862aef82db2af7e18e93923b7f88e758cc4a3719c120b0a62ad1d9f19dffe62ac33b1b2a84393128dd5f308f12ffcad60a59c8e2ce330a67431d80b79f5d37bf7fe5fb0c519fcaba16245c9aebd625026e101120d797d9e4b71b84e519c3014dc21fcc4bc0f0a847f37d817ff16414df411fe4c4d9e6431d272532ba5df37d89ed764c3e63bede7282f79a9635090558fbc851b40728cf309994506c87a77764d6aee60b65ed0d4852f473de23e18ce03c1d4ec85ecbe3b0a61226095d1b52f7cca3b0fde46efcea4185afb83cc824def34175d3416419e636ca128ad9346435ede1d4ab91)
(br 123
(pk 9 16 0x5602cac1c0b029bddad953243534b1890d6737a721f706bc782dd5a601acb3949a1ff80d6983d2d558e430c8bcde5ec1eba3390c672586ecf366720ac959fecc1e62a8621c1eca37328dce5401921f2a954dcab4be5239bd0c9605f532b33ce3d06677c208de1a73541f37837b374e457326cc3a986e133789b9099869a4a6a5efa5f2e01037973fc57b21fdc90d39aa38f0541129d81defa4c3077bf39ca29df89723dfe61d4a03bfcbacf816f3f57ff2bab589706baa9574eaa54709128d8ce079e6bf09bb949601f1da01df32984c92f7740709cfba824de5ec628d8eceb26fe65cc0b7952e86a45d5fbfd1c2f7ef87b206e02b70b46c258b19dbc47f792c788325f6c897e1c10e265f81c535ec24bf7f875f3135f90e121973f7e072f84e012d841acf26071b38f1defcc91)
(pk 9 15 0x2f8941e1357b5feaa99ab1281e9743678994b67aa83dd5c56ee17e97b28ca573738a3fc4c24ae6db3392f9bc3b87f64e4de86371d90d965c52cdde131c5612a5c6f543b83dfe12255c87e77b22983ef569beea8d9f6ae52c1d8fa7e465ee0f8242e0912df7013283dee404acc1cde23de6129fe7cd19a33ed3fd59e65712a5c2497745882d6c9775e3d4b417fb3f958ee6eb9950d35a378f05aa637f00893def338f0714aff5b9299bd741c280dcb2b8f295a6346177fdc94be643ca43ab870bfcae558d8ef6403654368d4a06b2a8f198b417df0568c1317f7c0eeabdcc8b380cc3a3a18df0f80d1d0cd8fde37b256ff59cf7e012b8d83c2c265f1804bebd851995fe577a04afdfeb146c8384cf595fea58611eca0a0505ffd5ee430e25940050c265f3460f0a332bfc1ba55d577be703cbd90c6ef412073d12bfcaecb478b60fa15097502e12eaaefdc433852ebf59c0e52aeabdb714d491)))
(br 174
(pk 8 16 0x3ec31ca52696bf62f2a0389331cdd39bf09da8794a8de651c8a5215c8fd5ec34493d950133324f4a61a15948d5bc5f9b98f6affaa14aff572394b932a11df692248373990bd34a4576a030e6cf98e1f18cc8c7572986d9c296a855058b90d5fdda1acaf0d15bd7d823fac18b1cb28203576f5f8dea83e4ed0c80fa966e2d4fd8bdd3798e0af537a06b1c98caf74c767dcd4b62f2a03f9f09931819598e8e08763abbfe1a08e166475dd1d32454d7f88efffb7315dad9fcc2723579bf75556fda9acea4e6fc5fad41af3e6b392ac3c90fb10ec3bccf4a5ed371ce4e3d67ff0c77a03263b9b1795290c7055d2baec3a5fabd868a5e686dfab9b)
(br 90
(pk 0 0 0x0)
(br 109
(br 143
(pk 9 18 0x6e570244d743ed99c83bba821a8533ee36de1fdf3c84fd5dc450fb0e0b370c0259df0f8a6f33967c1b6fa18e16da4f19e46ecf9009be29ced5d121b9be2981c07ced5d121583c24bf05d88be0a63b410570cab6def8fe1f370e3131fdbe250672bdc98059acbede1f5d2559c7870905bd7763551d855759d81f628fb83c8b4e47f1da0db19ec07c1b6c5b66e029a01bab38763722dfa3ee34e7c223b6cbf5d120defde5a60a3050738cdef768d74d6eabf6ac6b572a9d6ca39c8e4ba6bfda17eea27008d35dac59d69f8fe2cdffed0fd00a05441b4cbe3759caebf0386eea6daf67fad88481c9700995b2ff2bb5bf71a6674337c4feeb4657435f02575b2aeb57543f59c0f0243d3f43dbc020ce6ef08db5db7062cb6c3eda152ac8311c33a7bc59d9893adbce7c4fd0dfe8212d7e1e4ccadb15dfb45b7181909ba8192fbab3db6dc0660427c3afe4cbf6f1244b2b460673eb3ae926b3b8f648b390af4719c3d320b358146e0dbb4c76377403ef95f28fd173)
(pk 7 13 0x2b9bceb03d046d894107bc89ce42327671b287e1815602b25bd5c137f9fe559d6362506732607212d905dd04b0b37b46821bab18946737eafcc76ca11fcc76ca4b4fe881e0729f82c273e18156acfa9fdd9373))
(pk 7 12 0x19fca2eb3e0f41cbe6652ad5c28f0737a72bac70774a29a682b2b1e9611daf2f9b640e09683e6130ca519a49560a4757739515948c18ae3f7bb3e2b31c14c76470dbe8398a8ec1f36c4b0653fcf8ee4e43e3bb6c718e72b06c77303c06b292c1462c3ddbed8c338e73b6359b6ea0a01df43e0be563832ae630d)))))))
(br 157
(pk 9 17 0x6dbfd4eedc16c204a66ba975663b052165d31159f1da0417e4bbabc17d847657706e4c3e651b7e48c82e887f5abb29c0f0979ddc6ee1ef1064e304bec2411d853cffbbf526b018eaab8ced37967d5e47923b13b44d2653d5568cc167d09133ebc7928d8a96d0433d43ce4c32bb43d7457f98ec6ddb95f3fecc719f31c86332bd39a6cf7daa2b65c1c510caeaecc767ce415496ba13bfd119f935dca765ddcc32df5e44664ad55f30fb4a11ff12f540ef7cc8ce11c15a329c662224ab5db2cc82332be31f11dc5ad582d3411ca11bb57dd5709905a1ddabf6fe652c226c31ac15394313287541f44cc7bf4cfa2b054cab5e62f93240487cdefad08f7daa8e43718acaab3a382875aa21fcc7605e1375d4df1698424ac2cc82d4c959536599a1f6fe40519ddbb9888ea45554416c1665cd2e2486f2313888f983e3b01332e6611587e8a5c0af7cc355dbd6dfbff297795)
(br 169
(br 167
(br 112
(pk 8 18 0x12edcede55b6baaf048a55dbb49b6352cdb8db50ebcbf6e0c8d182e0682d37b7cf5d0a5fef9c6ed3013f0d2bfebe35e9d4254133e02b71a682263afff2b5e4af6f43882252dd4b3cbb9945b8d94a655cc6f859e820a05ff0b1ebb287fb77a2391a17abf2b3d8ab4d4e4a74be17acca204b60b3dafff5c8f2f417dbd0eb50526ce3d6efd76e5df2c3d11e9b2a05ebbe6d3b517514a4bbb78247169834163f7fca59bdbf723661306d70abffca54b9620c97de2dfede085df0a0bab7fc4fd021cfcdbf4b1ae7ce16309a0b7d975f4aff8d7a2bd2636a1cfdffde65c293edc75c1738a97fef376e5f13127fa360f84cbec0271e933f42537760d176e3c4a368427c32bef)
(pk 8 18 0x6f843687eddbeb5798a48af32ee6c122d6fe953d52cbfbe60a8493f75d1a0bbcc15894af8fbf7e8fda1c8e7abfad61ad71ef52bf9bddb8a5e13ef6ec592985311e0a7d7bee4def4671dba1afe565dcc737c7581a8d1e18684ddbbd1bfdb9097737940565d907ac3d67b5db6f36fde8fa63d17fcc79e529216ddf833a55aab46f0d02e8540ad1e155b9ee7a0568ca3b06f5ad45dc873b7a710e9407e511e8eedc41a1b648e365defca57ade250ea4672cead49a9d6b330dcb023dcb6c4bcc4dfa291487aed6a0aeb56a24edd76532b7e0490bad6c35bfc816721ffca8e09bd075ff89bc2fd41075d6307ff8120fcbbf37a382cf55a3de8fbe57b20da96cf07ff98b7870b6c5ff915e81d67be5899fb832fda1cde9541bf52f3af))
(br 143
(pk 9 16 0x79d44ed97567fb08545efdacbeabf039c98bc845907a96bfc9db76e521cdb61e53f605f546c13bea592f7e5dcdf285fc6fafd817e8ebffacb69a7dbd6ebdb70f0997eeb8b1ace3a84d8bf6685944ed8099c466857f92048fc6cbba9a205bca9ce4bce6bd6811b87c3cf3d15d50cf31b4107b79aeadfb07fa2ab8f848d1ffb5d5a21b5d5aa5c9535e63b4cc76f933e57f7fa181a12a2437e664cc4a03f6d32bb94122a9565905956dcd5d228f2366cc52e54779ecdb03e0152af242b9b03b8d72127b74467437904abf51e57206cce78339943216de0fcc362bcb9a2adbb56db198f27597b198915d0e4c039ba9c2612f3c60ce1e0b69bc95c263fd404fcb4dfe25455ff3c07c3d77bb9bbc101b1ba2bd197433f9dc6244d4fd8730fc83455d0aa26248abab965994d432b9e40eea3d61ebbf6ff3386acf71242bbef13c3bd6f386a6afe895d5bb68f39)
(br 147
(br 152
(pk 8 15 0xf24d09574c8af2a14a43b6ca1e3f86c6d596595e8ffcf9575bbf100d790921573dc1e16119db025a62dfcc9965a6be1f52ed8782ca74c85923c9af825952a42470580ef247575bcd1324757cfbf11d950c1e0be868897bcc02f996fe57f699c60f47252b471f99d6ad23a8f5f69b8cb231afe8848d9aead0fcbb61e85ea1f2ab1bd69bdb847063db679d6aa470be59664ac364850fc81a330bde2d5e4b28f107f19146322669a8865d5043f4a1c6260fca095705e2de881db4309b32150fcbfc0d28998ce05e569517c3c3ac178b7472c68c3c5617bfcd8f38fa8f071317cf547aec0ebf6d8db5f2a4c02c921c587c661e96e274aaf43a9)
(pk 8 14 0x6d9e93f05ba87c935695b3c07d13ad3b3cf0aec8c84ddb9643e5fa1c1582e1b3c5badaa751593f5f838eb767bdcb6d6709ab8ce2b009f9512b2baf82d9e8c824d56dddafc7705ab8ad64512b05d6862c4a16bf2f8eeafdbb782ce12fdd5abe37db3f4e238bf45605e56bb76f80459bf5f3c548372e7a0bb6cb07bf43da1c06a7c43e20417e30f8b25fa1fb737ca650af6cdb04bb6560b0566f3b338edaf878b6862184b467bb734032eb123b352a4892f13762a3fbf7d991517c6dfa0375a11c74a5fa96870fab72a9a2d7))
(br 123
(pk 9 19 0xf79d41d4e23ffcc82b3365edc03e3f1baa9753ff9f40ea420694be1f53ab1bfc143ecbb3e87ba5217cb3ef0bbbbef4bd2dbea70842ab3659d7285bef7d92ae134a7283a9c32aecc385023c1acb549fa33243e14ae3f2acab83c28ecb566469d50fbd5a60e516f571f4be69e7d9c0b2135b87f27ab3e9cc431a4d5443b4c6531aab055a7e5fe159be6ae4bfcf55c679a15c67a6a39e538aea767e7e070169a1756a672c714a6388f7a4708e26641e5da2d18b12453d15dd76ca648e152f760f009f7af851683d2ef7f14d03df4ccfa91d9e0a9a4b8152e9bfe0d835bfdbab83c2c2b85b895e69aed5fd42eeeddb2147d974d2b32a9c0ea6092eca389afdbb56126aa9c8a62360733e73323a862df6d9834242cbe1ea4b1dd42423c9058b534c709bbd58bb6f3e8d90c5aff17d9e148672afbaaee616f4e4d2967d797cedc1e3febd94150d480fd9194ce369743527187fb73753b5c08712d16786d9484a7c88645574c8ce16fb66a6e8ae296eda6b1414850c675ec1e5106e55abcd21078ae86a48f924cbfd70b2b8cfdd4b49bb735c2ab46d7ca2b9cf07f980cea5a4fc9ae157d340be26a5e5360752cf2ef39bf)
(pk 8 15 0xb14644dbbfda1811e2bcb92f5bd9a1a94481fa7e09a1b8c4d4b0ffb305b7779ed3708a8fe9d08a26d6d760ee26ddcbe0f1bcb2a82e6f9408fcfc3c6b8d996d33895de64b2a9632c7e7967bfbb15bb5eccf7a1c4c3706bce336d440e36ff4206955fe04cc9b35d0c3cb2cef0dffb2660d87807513df64bb36eb60d05e0f095fdd65d1591577f61bdabe3734bd8caecd977ca05dcda4a199764ee4503ba964543750d357b0cfa22dd57565f1317b1eb6834b2289579ca9)))))
(br 149
(pk 8 18 0x2fe38c05429b3fca862c4655fdd6d1911e26f21e0b2b835f0835b62a5bceeb1ab65cb3fc3f36d7156feff2b875e57f9b3adec8985312134a0dbb19651d68f135d6c853417f85b3ab3d046ea5970fac390c99637e15d5706ffd7476ca17872049d82d06fcbfdf0134aaee03efe7af23dca86264b2b19ca3cbf06bf565dfa05c5135d0f0595c7ff55d7a17f47bab8a2982137e107eca23deb759fa6f0d5864df977ed75770191c2a5dfb567a5daa3dc5c5898952446204fc338b5d25bfdb282e63fd5c19f86764b19dd59e5d577315948672ecfb9ee1bdf175055c33e26f85e52f1e147ef92db25394ecbaa3c6dfb45b0b6fda7af58a5a3fbd5c1e338ca36eb07e3b7e8354ff9195)
(pk 9 20 0x1f7dcedd405b3e4b0987c4276ba33e576adcd76545607ddacb6ea77f6c19480e8afc4478ab8ac0d22356f9bc76c3baaa8c54b5fc17ffea4e6d93b15c917f3b2b94ba9bc06b3fd91c4714a6d2aaebf551dad46712b4b0af4b1db980dd5ac5ab9ba9bc07f7e79e7d9febabfbed943c23ccb1b01b66eccb1a91a6c07f608f1b718cea57fbadeadb22614c49be16d9e0f38c41b191bc3258ac65ffb2a1a9bf953d3cc8e02de64a0efcd9f0be6b2c371b64aa3308f76687f8cf36e8128f83bb750261960cff6f9c47c4b0fba56688f83ba9fb5b982427fbe813eebf10c4cdf09bda5f08254d04cac17e605a1bd3b025e8f41657b233865bf7567081f878a6d1866867509ffbd52443a9cd761dfb3c44560f0451d9e0fff6ac1abab9a963639a9625fed6093fd7f035204c6c48cfaaea0f2fe16e653f76ad7)))))
(br 157
(br 112
(br 123
(br 114
(pk 9 16 0x6c44be1b658cb1c910d8cb22a25a774f23a187712baea275c9c8bc6a4f7f9687ac72e22706fb5b0b136f3056adceab7e8acddf79ace5ad82c848a0b829ebeb8362d1c81515e6874a0522a5f1ee37d44aa5017ae0dff0dae5e60b8c2a749fbd453cac16fa8c596b4a7a6839d152d1cd5e23b4e785aff4f4d0bbb33cea21754f4d0b2f8eba3b4a68e5c41f2799e5f757115e277936e72b6b3486b4e5fe66d26c2bcd99b48fd5305dfbcd9ee45d530fcac29783594c57fe874a11eff0cdfe9336a51ab3321228fdcd642a7499bf792a909fb7d02d21faa5f7bc0ba022efde0bbc9133cc222f7a9a51153de9acf39d541a0bff05d948e4da8b4f3c3f188ab4e42a2e60e4841b2d22a794b9dac017f3acbc81721c63cf210d85de79b5da7bdf87e73a99cdd)
(br 129
(br 179
(pk 6 12 0x114548eca6f354de2d2115cf13c149fbcb3efd5e796795eedcb736057fa67de4514454776b2905b5f1de37c4c5a7a1b2bc89c16ec29ed20af227e7badf858dab16d489)
(br 167
(pk 8 17 0x1e2a7790bdbfe777b3410d8f2f15ed7661defd045abba98f3bf086ff8a810b4834bbde36775d8a7bbf14540b1adc438dafc49ccb4d0fb757812a04b1bd9dda4f042c67ddecd054f767967a9def08098de6657eca3cccf6e6d7c7216b4814a7f7d2877ff2fcbda29fc2cfa54992ba8e5a5ab29e5c47bffb79a2783cf85dbaf86da6edeec72a709a292c7fa2a863decf4bd28288f5795ffe6acb1447f6f35480b96360bbde1e7698c64b4a87e12793252d20b85be20eecfd3d8e36e0a05e76d28655e34de7294abc9c0341c01919e7e5a9aeb9baf6905c128ee5a9a312fbafefff2b)
(pk 8 17 0x1fe4f1aa935858cd656f26c26063a9ed2d025cf188642c4e6106def4f4ed2b7904a4a36eef1e190fc4ef26135a9a70c5fe3fda64e7686ee1fa1a90c8b184cf717831f9f7612ca36426acc50c0e47ce433c0e1915a9169ad8b1e548c40e5927839cfa751751a564a2145f1b3deabe80fd844ebe07031b4ed8aefb71988f5c8d3edcb26da73e72e2678cf0ca6dca40fda6825b864562c65ed64d9e58f0593197de66c4782e15a684dff5426d565915e64c2625f6f4f7e06d4784f3efc9b76ada54b9f764fcbe3fbc9ee1765a55e793dc446ac93d277f35e23eabc0b417bed3499173eec9f89cbe34f3cbee2f2d601c962311de5da5ac8b9e4f2f92c3593da73cfa07235269727df871714be2f2752e7)))
(br 104
(pk 8 18 0x7bcb722089b4f631d3398b26b698a5763f85a45226dd6bcaf53867e4425d6bc6abf367306e8f79c9f85b9baf071723e7315e6c9c0557ff89c8b1fbef362a5b5b1ad91d146808c77217085f391631add5eb62736f82bd56b74c965739663c6339d9c2c56e4bae8481ad2b965863e5d1abab140479ac501f3bfd640bc777aeb30588ad2523355bcc45293eef7b2c5a575ff1b5e6f3c0fdf95dce218c4a3698f9f7d6071ba5770b7871f4d0148b5e2fb561ff791ff016bd8eecaaf2edfe654f6a746e998b1debc482cdfbfd01579b7bd49d1872fa6908af453e8907449142c415f97cdb3d4e714d2b12f530922a927611e61d8ccd96e9e61f9ee367d388e26be3c0fefc0ffc78b189388375ea739afc9619a9d49d0ccf3d8a524504f69f4b45b4249a3b5d1)
(pk 8 14 0x2654a31e9733cf3df88bccca2b482da2a07d4eb212ca6f7d282994bda5cdf539c6ee7374422965c142531e868153c44441a5c87aea5f7669af017c52ea5ca56690fab34a0a21ddf6f343157a8afcf7ae48b69914b8df3b9567302e7882e2d4d73c989354d677573cc9d439b7c3251e6b766f6fb54ab73e61d71a89417bb0bbe6394d19fcd7f96b9ea9563d755677fd7e9cf0e8f78b4c7f8a5c89263a20c5a9731e444b567fcd154cb7bc8f843e11ff4bdd6147))))
(br 155
(br 111
(pk 9 15 0x55e95c8a372d29e145a73ee4be3178eedc1113efd1902a9485a53f45f2c75c52f87d7e9cae4e2d1499f401d3d7f4444af31cfabf45c7756f73b70506d4a376ed2ff35e79f5171127cb81adf57d498fa711d5fa4d5676f2e5dff4975af05c94c84a27467a8adc3aa35f052610e97faea5d26a3e74f167070b35e75d4bef25663883afe882295666d20b1f1560b5d0cde6b376fe1175e6b3174974bb71ce7fd8714108aef6becebfd70d7afc441df49147fb0ed2b2d3077335b75d27b48956e05dd5a658896bf3f8e2c944c608bee277b863b7b1d3dcfbb4bc93678e92644d98446a33e34c711bf1d0458e67ea2f7678e876ed27d4d19300ae11fec779d260e972f9fde718de5e167e7d57a4ee101a59f4c0bfbcf02d94d34ded048b88333ba94166b36b28cfacd9445a65c82f213f3c44cf79ed6e021d1fd06ed59edb8e22ceaae2839e639f4f2824433dc42c4f651ca049f3f9ed1736db)
(br 107
(pk 8 15 0x1cc6df61d976589c0eaf1cc0e2b0e756768e374465d4e2124523c71dcd440efa25cd0199b5b82ee6cb138241c79d165b7c36865762b389baf4f0fb67404279f51969bff56ca64bb4c8bb29bec960f9d99e6b9694fee8970fa28969a0b78f27b32c747318d513a2f880e424773bdd527a68aafa31efb4d008aafa7eee63a8c9709e6473192c1f6a875743e5f402391e66357aa9f758a7fabbb1043ff692f5a693c4905c179fcbbfc1f43e63566fb799e7410b9be3bb72b1e7be075c8af4f363ce4b493ddbcbbec39b4d9cff26866a57ff9d65a6165708e5a75e6f8e1151aac4161b5576ef12ac722afed1771cf)
(pk 9 17 0xf317082de5068a1cc14fb8bdb356bf3569e971e35fd49ec04f1631b2982eaeecd5dfe78d5a7a4cd5914632ee45b4368720b69cf02ca2a3cea6a7bec9610efc841c74fa971389a7dd9f7c4ee28ec5abbb00a8d585e9705456925ea62584eff3cbe8b80d0bb80a0e369eb70bb910280cc8f1c48be7768a82ac40b694f613228100eafc6a8d8abbe0b3bb8e8a83405f56273d45347722d393e8db981d5e6d0668aff4d4f71c06f66fce8965c4aa5f97cd85fd155791c93da6e68ae3e7fd99e4bba17d15dba65fe1c472552f82dd05fbb1adacf540efb2e1225c2eaf057fa7a1b6c1b6bfa85f1c8ccdaac60a78a4ae91495ff9e4ffb02bb7368814913bae78884f7f9085a49c41cb57e6796e2208fadf72ca8844bef227864f05df08ed9772cef2337f8ea14b20177177cb7b3e7abd7f442cf9ce4295feb39e59dfeea1f27d78329db759cf34cb35e5af27f93c2edb37c72b)))
(br 111
(br 167
(pk 8 14 0x2fa5da4bd89c3b97ccfc8aca0bfe5ec2f849dd2e4ec2057bc5cadc94c8b114da37efd3579d1535f2ced282afd587e2eb4bfd357c0b1d8b097b5dc1498ff176ddaa7ecd721674d83aea71d3415387717bbb499fe74dfbf8e0f711e6c3f034152f350da4202175305e975f6acee0ad0e949ed25fb4a1f6e3842c52b064a98ae7b3b8f78fca765219a2b71dd40d6921657fd29b763047517)
(pk 9 17 0x1c792a70c736cf38a9c9c2cb098f27e08bb1ce2279593a893f49863b08539caf87c9f3b81978a88878e15a4d1713efb0d82aab493e81518427e4e8b93ee3b1de2773b5b0fa4ddb95dde22795338a2e45274e57b820aee5ed64dbcb6c18fb5b5d6d8b85859e8219a715ddb64f83941fb9c893de5515567693ba97de3f03faa09e3f4fc79c7ef2b775f7eac8b0fdd152abc472001789a84aca3bacff679c3ba013eda6cb5604d9e49f8bdbfd1a1f27cb9962571da4d2ff4b896aa7c2de0a8f12f1b543e1c57b2787fecb74927a011adafd545922d670fbc31be70402abeccb183fa4a0155456bcde7b6c016ab6dfb2f8caa9853cfc8f0711febd7e6d4ef7a799fb3c7b35f699190dbf6d3cf3febcdbdf1adb27045fb1f2787f4b9dd3d88a5ed94773bc34c7e6c22ddbcfbd47ec2caa9b795112be7b3029dcc020045ff124d478536010fa97ce127447e7ee9c9191bbf5b9e545252e9fb09d))
(pk 9 20 0xa514d0265a1a5de663d85be34e52169b7d4ef7b3d170f3caf7b09bd97ecf1b6579063f29b22def0ba2e79976172796e778e393eec9c70bb732c3f6f829775ed7c167bd5e3de5fa51774a4e0354bffc70e3ead6e1fb6cbb80b82bcf4abc7ac709682efda87fe2285dd5e58dfe05aa62d2ffed02ceda545c62b8c90abd94af7982ef7b0b7c0a32be7b328bbbdeff57fed0320b7f665f276917706604df9efc7a2e77072b96faeddb9f58c8e1788143877c3f2eebdc10dbde116fd94c153dfe3485c15b65dc481f476eea821cdbce496ed2edf3c3a9e084bba4c9e318e53479af6367d6916a0376e2c3da45462a53ec244b22a314bf88f3023cfb8bf3214bc76a949e27a5e76eac0bbac5f7c473762780b9771c880bc45b27dd93f6eff77514f1092aa89775ddb077cd34629354e2731d02ded1d49a8abde4d8391147731ceae94ed24527c4e9a660c6fbcf2f93eea1c48a8a97c9fc5bed5348c602ece2ff52d8d5bbc5a459a1f7750576d167a7e73c76b))))
(br 131
(br 111
(pk 8 16 0xcf038791edad03bfc6df5b7963d36fc335fc63ebcc398f56bca72a75d4d5133364256661d7f05c5798f795d4d513613cefbccc7e770db1bad03d1337bc6de722eedc4e9303a1f95db3c19fe922c6938787de75d4d2eaf59b03b3ffd0ebc0eefe4d459ec79295e7ddb69331e1d83b1dc95014e64c8b825cfc87b75b7e5fa055a5f5d8af790b27e452f9d6d939057e5fc9a883e5)
(br 122
(pk 8 17 0xbb1d7322c0adb0fdc64f08a875a557333a20706c7750cec75e21cf987f444e7d16287c0f2e865d50c3af7ab5a22a19e2f70700c9d84e89049c115b7443f1d25ad1546e9a8a7bb7c0f860f7f959e062dc758b9fa1906d588a596543513a078ad82ea459d63b3db98df45c3f22a0b9c2c320dc9e3b36ea3a6f90645cca645c2c74270c2ed3b0789c2f8ef70b6a999e733ee8a79c159e9b741d3ac839eea8304ecf4571f3f0bbbaf)
(pk 9 17 0x117045568cefc56eba648b85f20384e3abb15a284b7fcaf332917678df864503b56135e63c731d37dd43e3a164f7b9e6a754c7424a7cf0e6df278eb3fcd4e1217762fe4aca63de40eaf03cbebb865613d3555b606e773b47f449a55679b192a3a6424d147e0779807aa2b472456ee7b9282cc515a3b67e0e43fa2450c50fe4c95e6999a4fca07e8a1b86ed299aaf27624f6c8eb967bce72c7df92d740af7c250a77aeb4e799e820af7b6c3fad33c73337bf4c76061cec2d75082929ee4701e0a16bbe607e82848f7ee66ad7eba15a642dce6df4fdb77fd4410b9dd68bb5ff98973e8817ee8762be3b2b679cf7c9429cdc261e513b1543fd5a1894995d3bad15476d2173efc0b3b302f7c6a3f9cc5b1d678693b0a332107df93f90ec6def01ead0f9d75475597bd5a5697456bb1df3aa9deff99d7017760f15a0829d876cb1b6fe7ff87b878b6ad1d5d9bed2f39e4f5fc7)))
(br 155
(br 166
(pk 8 17 0xbf9171b3c856bfef856cd885c3d1d0d9480462a6d5f310674bc6c4934e2df03d1717fdfcf0706dc4f325ace2704bc84430136b4afe760e4dab383da73d36e8286611fcc3ce3d7f37c295f1c719061620d7f513cde2924f13c1dcf3e09a76e2ad0fbcef879a10fbdce3443bcfba00fdc47cb676ea9a9ec429e13dbfe671eca4b6b338f71dc3ad06a2160173ffce3d5b76341de9511c55a1f1d288ff3f0903b3caa71a0916b393885c746ba84d104fbda368974a0e7800574843f8ea6a8d66aa27aeb8f45cda9)
(br 178
(pk 8 13 0x2622e7defcbe3b713498555bf5b9c41245cda71512adfef89cf1aa87d02459b2e8ce1f9b6863383be3867cfdf92bb72a99ec0293ba76ed65d7180bdde393497447edcf499af28fcc4d22d9eea3a6712e603d491cbdaaa7697ea98be9bc732d4dd76e03d7e172dd9535db92eb4d233e3aece17b762c841e0a5c70ba433a38dfedc850c8e20f8e26bd83acce34baf291eceb905683edc3dc5702294d67d9c8b3603f3e2b1673a36a46ff6e379f39e3359392645ddba8945db91735cd1db89a09c433bb7df27f9e2ceba30ea36dc872a907)
(pk 8 16 0x19ead2a63fdd750f95a0701ef585d339e9a4b01493dfc6ae9720f9cfb7cf3e99b6c7607d304561d74ce25005d324babbee384d88785d324b4daae371dcfcc3f17d74f309735f93d04fbb62e825efb3f6da37cc82257f5a269dde1d051a799b2049f8ef3f07016074a311d74f599d0d1b544d05badb0fd3f734209cb2cfbc755469b19f3c3eb3cb7567be6f671ca424dd687e0b6fe71b546dccce890428a4d4aab0e1179adf559ca345220ae54549ad17133346b8203ee9f457577edb8aa6ddf3dc9e4d1d9ee2ba2cfe7e0eea5f8d81d1a2e9f71515ef91a5d2eef8bbdb7235be2b12f6c49bfd4a644b76e8dcfead6849a2a68eef18d494c8cd7f076169a6700b0a674d49b4d339f134ce86cfa65dbb5b9e5)))
(br 171
(pk 8 13 0x33e8eca18bf35da7ee3fc54e0705c30eec3aeb3d5ed355949e084323f0d8cdbf95e3317fd5a4c12d0d123ead5f8b4cdd83143c137fa4cfaa70cb883968c17e6af69cf2102d3e9b778e2f6710644bedc19e1462776896dddd426b1eedf5610fe219eac4cfaf176e390848bd58cd957d5f7627b3e3367b884fcc78d276f2ad0ba683d8a115be6d2665630e5349fcb742ff349e5533a2128e896f1e1327f2806c49754dec26c5504ecf3adaf1be6c6cef66f6652ee7605df4ef63c3267)
(pk 9 16 0x2095dcded75d6d390f9abcf2f8d407d1a16eb65f0a362aa326dab31283c3bdc15d2fa1a2ddc07e3f5a0738d264f03c85e2078c237fb178c042e097c36eb40f55a6bb22fbbe503b9147e0bab8a0650fbb432e28a3e3db663f0433e09ff768f8489c530b01b936789d5dc4a8a325f63c01f4a35be781eec7ce78d4e3ba245e083f6e56d8795de4c3e0d9ddf722fbb87b9d88ac8adb0feb4c2cf71aff92341191fdfbc4dba738b0840af7ab08abebf59c3fb67187d5a87cb3c1efadf2d33c87e86d37e67ff8f89c36a2d2f7a794559b4c69990201e3f6d8dbad0dc61e72c7ee6d564cbe4affbf2aa157fbc83f27c6c5b1c2ff556d8cb1b2fd516f447ff6d689cf91853d54764f9416307e3e5eea87f8f84a36a93c38c9467a42dc6c1beff0b683f67b28bb4771fc2de48b389db8c3dd3d0241b38db1a6c9ebcea9)))))
(br 112
(br 167
(br 134
(pk 9 17 0x2dcdbc82cf6df3a5e2769296eb82e78751e240ee17c3a8f7f852e7bb9379f46fafb21ba6b4a2f041b5b9bc258b105729a03d2f16ebb57d71993d34ab6965cfdb5fe0a5cb7c0e5c8d84d2c0705ebec9946c36d3a505028169533d7691bcdaebcd45fa8bf9359c7ee5f4993d9f9b0c55778dbc98bdb3ff21a30153dd67937afcc870c55cace59c3fa649838d1aed964c0907716ce68cbd8482cf529f90a2e4e149842f2e29ee2d129c20e1315a39301f9b4c3f10bccdb79586c05f5cd22608df6905b30b9b12cb7e7993c0397cdef4283f3a87e366f0bde9b42e563d1d886921c6e09dcf7aeba37b753d0146de10b86deafd0eec7095ec837b7e09dc172fbc40b9ee1f96e6f2b1bd343675da615a55362fabd45ed449ace033dc15ae8fb96c164fbf17f16cfcd8f34a3ceacc4e954c870b81394ff41365c8d90ac5a56e1b4d2282e252adbc21128243e137beac55b4c05e0a8f4d5f7a030bef0ebf52c8a82ee55334c6ad0849bceec5aed9f642a9)
(br 129
(br 103
(pk 8 15 0x1e7cfcd8fdff55e13fa9896d33bc3f7f6e5194fcda612c079fdd82536afbfa5f0a0ba9fa7a031dd7e267f40e0ad33f42522fcef0e7f4a07e7eeea5bb4cd34be7e6cdf5c3ef2ecbd8d4b8c97e617552fb9f586469bf5bebb131bf7ed35f750fdcdee3cef433aa1b290829eb54d4b3277f98bdb2c992e429f044f702a985cd8c5a6520a1f34f90c407eb87fa84a6170537b4dfa9aa9b7d85eda86f69a95e845604debb27885a6074bbc8de150ee60970b7c1dc58d7619fd2edbd845790e6100bbf4dd2a5c9f94debbbf27)
(pk 9 16 0x77f845f0fb4d76ead1877834a1302c9c0de651436fd0169652fd826f799a0365dfed2cf6d3f0a08297f46f17773db7702a02520bbc7c1a98a9c152a4de27e853056571e161937b499cad3052d4fd776577413f7fd34c69d9ea6de4ec2416ee7bb4d263d6520b8b316ddc961cb29fa458e3deb05f160b4a165782bf6684fabd06d4bbb5f8f467e6ca5b7efc3e1b32b4ff586955e9379f0a0ba83f73f7996b69b705a557cd78f788642eda57a99291675f3d3dca441b979cf7bf16d4dbe4f2a077cabb366ca6d6ccbda1b46699506f2aa6694c93c2796395bb9a0a9fe9bda693312f61f017f5a693c9ec2bf536fd77a53d42e5bf04ee5f10636a5b8a5ded2617cd9578df86577afdfa1f6faa64277127043eddd4bc420c7e27b4bc4d88acd3ddbe532a6f88e9965499b33f526df07dbe0b94de07fd706537acf61b062ddfe93bd61b5))
(br 169
(br 123
(pk 8 16 0x2d67b3f41f6fcf62fc1132ff9ee4d4bda412f20ff4de3c6ec566d04d30dbc2b94137af93e7e3ce9749e524fde49b4c9369851e1fd49b4d2ea9ac6e5c7804db7a5fd69a4c49c04ded766f99158ceb953097dc86e7f45adcb7abf49fa9359c3f753aaffaea9a089ff6e47e88f5ff5da36c616ffad349894d8dd4b65a89eb1a5f285dfdf0a64fd69938eafd1243ffef473f47e8de905f7eef5bd38f9eff44b4be1051b9bc17c7778f62f2feabcded20d8b58712424e2ec3f7bb416fdc9b1feabcaf0f9bb5f300fda6775ed2c654d34134359d146f7ea533eaf88ec399414f785a7a8a59d26bad5a7e245f4d2bff0833b94b2db56ba0fdeb4323cd26483ab30ebb53b54f)
(pk 8 15 0x2ad2e356160b517bfeed9ee4d4bda422a96d34984ee475361fabcdefd127e10874b6ffc68c7ebbb57de7b2ec6f08d180abc2b937a0af93e7e3ec52e6537bf4c388f05097b4fde164ed2e4dbf3ffb2e8dc78fad20b956454b987059fa05cab4ba29efcfffc2d995e57a4cdefd090b9f620b53b54f0fda50bdd46feba4d4bc3fc4ee44deb7842f7f976be6f9ec5ec2f378debe4f9f8afa54ba64de31f4c6f7eb7d27d497cae3c36b949b62b565f37826df0ff50c56a64213a40b66a5ffa25a502e6f99bbf32649734d675f30e4e25faf6a1dc16335d4d16bae69cbffa79591c12935d126190bebb77fa1ff080082926193482ffcf64983f77afc376eadffd37b8f04213fa365647277a1b09b1f7e7e21b9505a60a9fff842ff2b274fd9))
(pk 6 10 0x561bfefe14c9f5ef5d1b6530e5603f26146d5f2a45ff9b2129959ded95f369397e52c14cfd1b690582da24be2fa65e6972bb5))))
(br 147
(br 169
(br 123
(pk 8 14 0x288f08fd5a89729e5d2aead6751472693d0c8eba75d2ea2d5a089f3170a7b46eb845471b55f0bccbf3dd76525d958652b0baef9ac8f362dd7ca20c0b82cb8da294da8f9329a42157e6acce3da46b69eba33d28d3d9ebf3c02a2845a930ebbdb723ee449d5760a36b13d6ba3343fdc7891e8e200d4c8a4d09589eb428cc969974a4294dbb6fae84da358cf6bf75b9221026fe5c14a53413ba9f6ade15b465ed76cf04886b7a9c980936a3559e1587d7e699359f39c826b3964821fb7d3c4ffd6783ef2e3baf827ec5138b6f27)
(pk 9 20 0x28f62c8a2ea2da9d9b77410c97b5ad4de1c7de2129a0363752f6ade0f9de9362cba1647ecf1fa984a6ce4161b09bf4de4e2f9ee1f9776a0b5f81d8c8020fbdf9b2569d4c85bc37e9832364e13922f61b7e829720aeafdb54912e192f64e6fa9827f3afcde253c5d1f17ede0fe5d8a00d653949a95faca0bd4f12a6ebace4213a41fa5bb3fc75e76a8966722a72e9911532d33b59421bb2922b4825f4b9553fda3e2715325e423bbaed36f7a000928dd75d21891680050b7b2c9153f383778fb3bf5d47cbb1b6c52703f7ea14cacede9e564734ab32c555b6d30a57f5327eba27eaee33fd5877a9a328192174fea9f85ab064b845de32997ff85530ad646aea6197a27b5915bab295316aebaffe869e3e5fb56756507ecf02a518ddd67b7a5fa5ce3cc3b6dfe5d517a59094b857b2caec9939c8fd678dac962678d8aece0591c776f27d9))
(pk 9 15 0xbb9a0d47c35e57f779dee8547f1afb37d07dcd2611c7edfd5042395693e22d5afaa0829dea98f1fd07d082e56621bb91fcb2d2350f896ca377e9a7eace1fb2b982f8952f5d3ee63809bf4d7516a1dca38ea6b0faffcc31573a46c8703fdf87dd6e4133685bc937ac197ded0dc9564a636b23aafc6a756b0556659b917e1ad84c4398a9ed67591ce4fcdbcbf39bab28639bfded3b5eb42b92e51ed4f31b018cbd50406ab4323bed14f0fa8c9b1bca7bbb1fe6ae89a167cfe5dfe577608779eee8f310566bbb1bdd72c5535284da67f7f938971a821e65a5bea8ffbb39a084c56353fd49b1a7f69fb41aa979ad36ecc79962a5373d47b37a513789f640cbc2350189d7f540dbd44e9af6e4751add9cf69bd8ead68273dabade275fd5f31354bd567256a609d7f76ba55ace0313a51c31096f9355309369fa36faff49959cc31c9faee4c5631da635059aab9bb31d3f098adbc1f74646a2b2cd51194a84c566df7a97249bf779bf9207cde3791eeece5dafdd4755feca3bfee40d76cfa8dc4eff5f9b4fcf))
(br 143
(br 169
(br 109
(pk 8 17 0xa5145b4299052add7148b60a67b41fbf5753275d75ee298dcc5aea1bd6eb936259fcffe68c2e4182aed625596742be74399137a3fcd2569945436d88aa60827a7b7996368cbd807a207b6bc2637654553ddd450a37432f50dcc1fbfeddb7d7eea2386e1f9f727e6979ee520a244c3cc6ff68329a0aeaaee5116ca4144de83f23c111cdbd58b3e9ac8f68b9c98357eb0516c482cf7aedf398128e0a2529049ce4e2c122282eb390b99edd6f348f33754cfd6e0a3cc7325aa5596e1f9664c095cd148e7a52404157ffe1b0fe65a47e721fb9b57820e2cde91726ce67a26f15edfa15947a2a194a7883d7399e8054f35c8b91273927b8b6f27)
(br 129
(pk 8 15 0x1c6c5b1885ec5b7b57eeb828c99bf46ef32a4d7e6f2b3b898071b0fc9c9bdde7724c15be419deec4773dfcc27a5d260b95150cac0da6e7e0afd0b6f8c8fc533bb16a60bc42940f9fa5f2976cb324f0de930a599a532a0f714c6ed23e20e4dfa6f1a4774f349df9f91c4cbf758baa5c7cde429c80ab17ec9b8f3660dbf42f1b8fb7d4b1bbf5c3e0e1f8d9bcc581c177b4931bdc3a3130640bfaef162dee06c164e649efd37a954bbb9ecdf039bb9b2eff5d7277a3bda4bf3b82fc58fd4fd345b6510716fd5fbae2f12992e47bf4379bf4153e4d4a6016949ce40a4d6fa96fc475dafd0f174b3493cdeebafcbb5fa0aafe9d7656fa5d8b69bf4d9389)
(br 123
(pk 9 17 0x2ee7e86d5841c9aa613d77519cc90a1a6d52ee97f9759f88abae697ca2ed2e36ca11e266535a4de0a3ad8922a684554b6fac416137605a95342575c3bcf76df2ddf32900a61705854f71f3784b956aaea42a50ad39f91cca6f7eaec5b751ecd4b1f4990a726feb83e03c99bea6e3cd981cc7eed7dc995de8c09e2c4967430906c7d764c82c9b02a6f2ceba86d3097f82d2c511f8fed31b0a3eb94b49cd9ec2c9b3eefd52c9de94526076a5da6ea1f92e1f80123836a21dedfa735fb7e4cdf09ce4253528cc8aafbb37def4bba03bdd4d4762caa4a8726420264edb81dacaaf0521b84fee52f21f591e0dbf5be9c98e25bb6989cf7b7ad0837a6b911426057ee8dbea5bb7558af7243bba9082cc050abdd5fabb05920775f8f8dae15dca8a17b5d6dabba991dc971d8c14f5d6d145137bf6eafcb62410aedabb3856913f0398e9313f6ad76db37ddc798724cc730eebd6c523bc101d0c8247933f414776f75bc0209654bace6f1dc9ea6057eae5d59466559bd0deb23cd4f)
(pk 8 15 0x14bd0ed139bc4c4884528eea9e7e54dc79b309328c5de7ea2dde687dd43e073bcde931332a28fbc39de9aa3f77d1cf61b3798ea593bd4106cc649de8778205d6dd47ab365434b894f058a1cad23fcde267b8dd8b05dba3178fa684a94592751826c7b9647bb4d26c5ace6c1cbb8b28243eb81fb7c6d26273666fc1a98ff05b7d550e09b66d93c2a1d3007a982cbb57f5c1982920de844bd5e6cc17a883e867b7bd4177295be86f34b9dc4c930dda6af054f37cbbc10d9a4bae17825e3e934978cf62793bdca7e87e975f837d737baa0b4cbf7ebaa0b4d643d99a3265fa88d87e7b390b1947a0afd646feb93892b))))
(br 134
(pk 9 15 0x1b2160646cfeabb2824d8a2a1ae859564775228254523c1931670a36dff66389e13db5e6b1051b5d70fcbede1e68b75b20ce6eb893f9260ebb1c25f6f9a5266f4f626e4df1b7cda40e62c114bcc5c8d8594ec89eee40c98a368bf5a58dfa3d0482e6bb0b20a37a6b840f4b3c222eebd9c6e85eb4cae42808fb3c11abecc721c94c2fe4aaf337c6cbe1fdc9f70a62c87e0af7d4b9376de4e415c21f0df50267f698fd89fcf71f31d4b0c585ee5e637d45c9c2361b3ccd6bdacc16f06c9fcf74122a18f9024ff6e69f1e2d263bd3580cbd71ed05b4cf6f4d68bf53bcc45537959ccb15d4d27c834042942df66f822f62b691a48fd5b28ab379a7566979b14696aa6f5d4f896d050a3f6d1c15d3ee350ab26a2167ddd5cc75d09df6441379b432ac13d254ada24561787f7c55471b65528fd17bf)
(br 129
(pk 9 17 0x6bbbc582a4814f0eeb6daeac58ee2ed27ef1b52a0ca7bdf20c36efaed078224be09698942dc1cbf045f51ea17d56a54312a4dbdaca6350f5b5d53d8d500847f86ee68cab97dc566d7d87ee59b982350b9372ac8f7e82a5c4f16687c82da2f7d8ac6a6f87e971b164ac372f6372a9e28f1fe680aca866e561b82a0caccc988a8d414609e25e24381793d264d627993c2abe69a44a0bd32d20ee42255e0a9e6e1f95a5813a411d3c4817f7052404dc87fa5f76fbf1708d416969cbf44f724d6d2de07eec86136f7e9581c4dbf5d2a2b16cd33ee2b0fe4c2daec26866b6f013fd5149bd35ce7a87903c9b484c6afb9b4577e620bf277c6225c4adeaf27dd8770a66f5db460d77c3b3f2073798b36d37224b917b4cf933f3bc9edf6f2b824117b1af92f9be1284bbe7677620dbe77ae46e0b7fd8fd67e3f0228acdb046b2e93726c83bf27)
(pk 9 18 0x994923d2cde6b2927c0fd7b31c6ce671e4f9fc3e02ebd98ef1528482f637ecd3918f5c16ca84167aef762a7dc6a0aa50d9b1bc54b955601fae9b33d40b8de15fa9a56215921b8d9bc2f02ecbada09054b2f6bad582dcbcda46d06542c6b7e7a778653a58a5cf6371b82050dc6c7f37b482d2efdb42c93972d21fcb6934b1b95122fbf41665cdde66f09bf3587dd4acb3929b2bc2072cbd60cf685df8fe3285905b480b59dfd71ac7724c2bd677cd55ae42dbb3f6fb9470b34b5f84fdf84fb5625d7a59cfcc1f1cd2b4b363ccab590559d041e668a786915892f6de0c87c0fd64f323b7a72eae66b082daba5f3d35b7a7c51e6b0727ebb7e8fef22c91cbe05dadbc9c590d5bd241b4d89a0b667213b4b3749e7f17ed905c8f749b16b0cc16647c22cfeeabf265e655828fce5cc6506e5b9973209eeeb5e0984a093c6daabd66b257dd72de094106dba260bbf3be729fa20c51286436dc2a499c98b0f82c9e592ed13f8f3121ac951415b2db82417980dd7f8a5771fc3fa3038530fdcb6132f81c6a3fb99b6e80575d7cdc997fa1c12b06e6479cc9bc9e476d09fe70c5d41a76bfd5982ed89bf93fb))))
(br 123
(br 171
(pk 8 16 0x20af8de3916c479aea1f3a9657e1f032ba2cffef5a191e6afdd77d3c0f8643ef041805ea4f8af832ff09ddae8931c6b049fb8640fbc19b707b11386462163f8d5857f97c7f6380aff24cbdddd9a09cdaadfe7901a991c1722a9a13bb7f8b4242cb0ea23f6491cf4c7a983b30a7dd8e5d831ca99923b36f699f7682f6a60523aec4af953168de127806ab4c93dbbc5bffc43e37bfc63a6dcbdb647c9aa5097f89c3e31c5858fd163fdc84b3243fc142d4729bdb647c62dfa0bab1e3e1fdafa37d4649643e109b36f6bfdece6e9350d4a0b84e4b686a5bb1387ea634bfe4aea108216d18fa4ca549219ce524bada089d262482e0bba274ed9c89bf61)
(br 175
(pk 8 16 0x17893cd4e72094775411fe3e31554de2726ddab1591da53402f7c2f7407f2897aa612b34be624e9678526595786f66cc26de277b83357817744f4b2eb009c789dbdf704c931549487c22109799d8c99431290ac5ba431891f3992c20da490e71e4933da9b44929ac2511f28859b91b1b304c8792de271d6e4abcaff58b23e0c74fd849cdc14858f849bccff5bfc6393c13d621d8aa88c537c3642994baf69c7c9059b93635d7f858f821d056414de9a78f2585ed96538f4d5d24c6ffc2d277c6c6b91b17b4d9b0d2c16361277dd3c091337d1906d624125190eaf590b9363fd4103a8d2aa8dcca0fdeccab27906df0b9ee2598b0bd4ac8f82f69239eb655291c494b350493098362487d66f4b0266f0940554d8266f1bc26fb84fe8799763373049d17)
(br 191
(pk 9 15 0x1d5e87b76d30380a9cbf44b532b2a69bd73c29651f5da4c156168ba9d4b1cf299b4b0d359ea658e79389e920b7cf3f6ed6212e5ba5212e25d35c2f663da927ac771e629d137924f5ffab1bda74b422977547a08c5d544b854a1dcf462fa9337e8b4dd98c5d6cfdeee322c87701d3d07fc14ff9c948fe50b1061f9e8995db248aeabe2d1a54a2d7a9a9251750fdfa933fc7f2858971ed2c485275653a30b27edd97c8a0f82ab35137e9a13f576ea3f5f44f250482a2bbb2453f45930e25512d13f647f29583f499bccf499bf2989cd36eebb411dadb8f37bc4be2767a0beffa5d6324520ccaf596b6f4a47dd9ed34113fe85f373dc8271e1f69ae59eb20968b3d72833917c9c009e21dc16fdf3295d2531251d324c89477f321aa12bf4f127c113e509fdf9f8a61e96288f37c93f49d0482cf1f7656989d05543e6bbbad8ff390b5361)
(pk 8 15 0x3d98f11c962a981dee78162cae10549bfcd645cac7cbb159d715bd9c8197f86e03f2e13b9697dc26d3272ff2ca0157d9eecc58142c5af1a2f4a431626ec67dd9ac6fabd444bdeea190b4f148122f5dba82749ac2d17a58fdaa5859f49f84c297726bb84ce8d96e5bea52b2385345de24e056ff0aca58b75c4c7c2d8f9a518d9530921d213f22fad3ca5bc697ef9a8a4c9e52fab27884f79af959d984ca48e4e2ca4c1415b16262695bc55dde9482426524fcf351a54ca2f3961))))
(pk 9 19 0x1ab1fc436fea4511912cd679154af1f249e86dba98bb432130c91d44d266f2ee4f2b0de4ff6127a484d9bd749fb642e85216ffb198de3552a2e0296cbd87d14564207fb0bc617da8f052ac849f2ee9713d182c5281575086c9fca5dca5a2e3091713d548bd4cba9ce57daf8366031785ec5e56c59b4394916dcccab65214303fd899dc54c9d0d446acf2697b0eccac16cba4de5dc15a12a69a3485e7740a85627951719e3e933c476b6bdbc78a0583e938a07434ffb820bdb25059576c224ead2e8b813cdb649f4a66cd041deb31abd24fbc237b96521cbb89e3521027d7b42877255884d977694bb7b3c0acee53cdbca965c6f25c7ea3c369ec25c223c6a4f7fe786f5773fc8409a0db76cb081793c842e8b9b02d2576cf4f977270266c062ad744bf3c39248eed2bbf65c87b89b7752d04367762cfd9b08f5dd92962edc5a282269f2ef39121154506c69e939e34c6796d3e816fa4c32bb6ac1692e2d9c9f70c92def5043b7c5ed134c37cb849a49eaf45bb011ef7c4243231eb9f3407cfa190b5d0f14fd01d5b2b4cfa177c4324b13dd83500c815f0cde775bd3913dda2fdb6dcdd7)))))
(br 143
(br 120
(br 161
(pk 7 13 0x4b3fa4236efb97dde6b08acfe94933cd65f1da0c2a017cb3cbfa47f1d9aecebd8ef7ada502c2bffd1ae0ad2b9cf67c0e1bfa597c2027aefda35399776fd9fcf18fd038ed7fa4bf5ecebafccf69699b1587211252c26b4f0ecdf35d9f0a83faf9cd7e2142ad31d92c5187f417917214d72eeeccdf51e036e1cafd0651ed8a3361c494b099e41778ec8576f211c7f125935efe96f)
(br 153
(pk 7 14 0x1d70f97fa9b49eda412844a133bc8f445dd267094c1024bf3d825d7256b8526d132a86ea299b3c1cf07627f7512e61287c7667e934b7c3bd82cc155665900132b0f260584dbe3e6e0904a24be8326cf1a77c5dd72936f7dc08cb0e1e92ba0b1c625550417d6e4d9f39bf)
(pk 9 18 0x154628d46deface6b69f306a1e49b7c72a2240fa4c6edfaa2cf264383859cec427e76dc05babb44b3e7f0fea2473589323a88644b4c0fd46b9ab798c6575b6265bd1a6dc0e14c166acb5b0feec609b6d18cd24131c2354983b987667af9cc93b6ebb572cf03c124cdfc51a60a734795ddd42cd71bc27ebe826a1d97c47495d71964ab5dee4c3e6e0a61f39ce77c2fa0b49aa4c937143f35ce66e5dc3c0fd47965ae3b04a629298ec931db5f15550ecd1467dd58dbc7849e6ad7420fc6f63ee923b2cbab7efb3f485dc4a55a65b635615b6df60a965544f61e4cdf37c162ee334261dae6e11c857b4cb48d2d19083dd637dc5211b1d5baf7405adbbadd779e39c89bf37dab6981cb6ed332a49ded20ee63cc1bc990b483b9dd16df6cab4db94407e0859b7f316cf320c379b716efc0a7be82d31876c551f26778b60e1e523462652db0feaeedf08f9eebbf7cc3effdd55723677e1abd196544dd32f300769291cc504b8adfa0cd589fd6c0a5dc16c3c98d375029676e4e720b664ff7c42df133b33cc0ed0dc831fd39bf736b8961)))
(pk 9 16 0x14ef63f872a25f71417738526a216350942ee92d8afee3f90dd75c17a367c49efb8a1f9bc15dd1e4c21dd437432eed2715beba1ec4eccd476be1f1ba4c83b6eacc6db6ff038ece325191c3f0e087806a4cdc831756fbe6ecf8d4992ee5b1af0c93378fe51ba1f34906db3a8fe5f1a96d0efc95672fc41ca864a6542a350b2769359f7ce32797780839263abd5d01efcd6d283be59cb3c9a185b6bb4977ff7302ee8fe46d9e17f3c67bd399b4fe0f1ccbf7e2182cbbc1e3095a5c60978cd60f413d6e3d28edb6f2fcff208fecfc0417ae1bc0eaf055dc16d4ca793822e4dc7d5043e1b410f9770de7dc6e09aeda025e3ca6d495d07a1b485876ea366f0fa0977bf0be7f5fa08377eaa6b84ade5dc9d3e04cf7126d01b0697722db43f65823489a1879c5677e8ceb6244c299eff87b83cf50c7c2983b097c18a02a6f5d836ef67bc8caffe32f6d36793cde5dcfe5c84a185301fe5f24f0a6071b2ef0414d0462c4cb90fe5de09b7eb093a9))
(br 131
(pk 8 16 0x3285a65fe7d5d0735d76cf03a8d61568c17e3775496131c5d5b8d0119b281dfe650ecde62c9e21cde161da4f99367e9001a32f25b0d839d9253c3915a68ee3336a32cad7370a29341ca6af6f8a18a332dce4e32117ce6079d61f1dc9f90769c928dd94e3651dc9820c7242259534ded746425058c50d5bd391b0ec3e3787cd46e38c94402fd16dc79fb8ef39931fdc7e03f0f46416e3cded745678465a47e5b8d82c0bf302d568b92c3dcbe4137f17563ae59937ac84beb9679c7393f9fb1348d8df562a6776905c84abca1216195bd9d9bcca921aa3a65c639ce64d9fe766fc5d9fd7e1d70b3fb56db0791d0ab5d043bafcd261ceb09aef3c855ae5cb481c58c5cf183c77e4361fc2daf9410a32b1db7fa927)
(br 171
(pk 6 12 0xfd10f27c323b97d7576024321607be2130c9815f309bb259d6c95be19515633e97c0fd7915e1e0b46ba12c27f6dc4bf36983735756fa88675e244f7667)
(br 187
(pk 7 10 0xff1f038484ca27628b3d27c6d33904c35934e4439c9bc77459fe41bbc87f266f0b2c23b2701f490914ed0dfe439c8f858b91be34984389f8c3e844bfe6f03e3b09370481d950a78b6f94c2ab72aa499d8324f139ab1fd2670eed201a7e1977)
(pk 9 15 0x45ff47f0fe6a059d32636245c05930c3a13ac153dfe17433b02ef84d80c6c4c59c810eafad818d85c29e7d8a130e931fb5c17733b6c12c9e91ef0dbc0d8eda193c17198a2bd83216499bd743b4e53e272ee1d8316723b58a00d59119a2610389deecf071eb2a3261f19b3e721602e077518a1f9d885bc4e5dc3c531266e10a7938ec3161ae98ab8d0da44fdee28fd8a28f30e0a897bb7b3c06370850d5dc199170550d7b656ba33d6c05e4cdb0d547e919917216f1bf904f379b2735c36449d89cdf8a9943f499b839865dd7c6df193c77174cf54590b84e68a7e189caf63ad3c6d1dc66338505ed6287c76b0e248ea58d258b37b3b120b345a4ec42d703006ac4c5556519ce427d0cde362d81cee22a714661caece4be45c4a33d6c20339ca923390a18095be4e91ba723fc989cca8bb3fc81e04bb1748dc87566f04fa4d268f28dc2d9dd47a11f86dad89fee9caa88595299bcda187b83620bff8dc39379c6d2671213f1fa72e293cdf6dce2c34f97713)))))))))))

theorem close_H3 {c : ℕ → Bool} (hin : Inward c 0 true) (hc : Central c 3) (he : c 278 = false) (ha : Avoid c) : False := by
  obtain ⟨hl, hr, hn⟩ := hin
  obtain ⟨hs, hcEarlier, hRed, hThree, hFour⟩ := hc
  norm_num at hl hr hs hRed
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
  cases e138 : c 138 with
  | false =>
    cases e137 : c 137 with
    | false =>
      have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, er0, er1, er2, e136, e138, e137, Bool.not_true, Bool.not_false]
      have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, er0, er1, er2, e136, e138, e137, Bool.not_true, Bool.not_false]
      have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, er0, er1, er2, e136, e138, e137, Bool.not_true, Bool.not_false]
      apply ha true 128 11 (by decide) (by decide)
      intro t ht
      simp at ht
      interval_cases t <;> assumption
    | true =>
      have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, er0, er1, er2, e136, e138, e137, Bool.not_true, Bool.not_false]
      have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, er0, er1, er2, e136, e138, e137, Bool.not_true, Bool.not_false]
      have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, er0, er1, er2, e136, e138, e137, Bool.not_true, Bool.not_false]
      apply ha true 128 11 (by decide) (by decide)
      intro t ht
      simp at ht
      interval_cases t <;> assumption
  | true =>
    cases e137 : c 137 with
    | false =>
      apply close_prescribed (l := case_3_1_0_0_2) ?_ (not_goal ha) ?_
      · simp only [prescribed, case_3_1_0_0_2, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, er0, er1, er2, e136, e138, e137, Bool.not_true, Bool.not_false, and_self]
      · exact case_3_1_0_0_2_closed
    | true =>
      apply close_prescribed (l := case_3_1_0_0_3) ?_ (not_goal ha) ?_
      · simp only [prescribed, case_3_1_0_0_3, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, er0, er1, er2, e136, e138, e137, Bool.not_true, Bool.not_false, and_self]
      · exact case_3_1_0_0_3_closed

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro c hIn hCentral he ha
  exact close_H3 hIn hCentral he ha
