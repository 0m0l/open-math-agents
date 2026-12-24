import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2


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

private def cellTable : Nat := 0x1000b18005b20881e000ab000e380077a0480e001ca80a0180068a007fd02bfd000b03fafe2067ee0015d000cf80011c003c4fbbed000e23eafa400358f9be47e1f13f2f8400196000be7b9ed3def61fa7ae0009d0007d3d2f440011a0006b000e68007840041600017000063c2f0400038efbbc789dd3c6ee1e476cf2bb4799d93ceec40027e00198759d5800549d474cebba50006380051400278e7b9c741cd80039400170e5b94731c93a2e41ea71e000ad000a08003d4003b200120709c1386e01c46fe000886f9bd38ade4002f2000d06e9b9376dc4001b6000b66d9b58006f400210d9b65000d9800211b06bcd8b5d000b535ad61b46acdbb55000ad80065400106000650001f80006c0043e00218689a1800014004360022a6799d33ece1a066cd1b34691998007e19865cd2b2c6999534eca1a864e00151000a3322c8400294c7b1c6498d80062c00308c5b150004f8003dc001e4c3b0d000a430ac218860cc4b0463181352c01c65fe000c9000572fabe4000fe001c9000ed80084c003e4bbaed00011800429745ccbaae45e1712f2b8400100b7adc5e96d8003796c5acbdad50006a8003996859e0014d000582cab216658cb4ac5000698002e96057e0014f000e980018c00080adab4571598006e40006a001ec559558007595454cabaa4561512baa8400180a7a9c5794d800254001b0a5a950005a292a44000de0005b000f58007a14450ca2a8451941800509404fe000b24f93d28e9e14c4ecb0a75000ba800591384de001a10003980012c0005a002044c9318000640041c97a5c4c12d266961344ae0012e4a92926a9440014c93a4c4d9258003c4001fc91a450009980021c002188fa3c4811d2428e40012e00170469192368c12445e001b5000188000f11444e000664491122a8840039e00201001038000810c42c86a15000fe212844003c883a0c4390521e8240030081a0500062202804001ae001af0009c1fa7e0fe3ee001c30001d8000a8f83de001f43d8f5800150f43cc7c9e5000c11e278400148779dc3e8ed1fe761163ac9c9d45f8e98003a400134739cd000be800288e438c729c5000af8002a4000f200057000301ba6e0de36e0007a368d91be6c0e035c709ad000d28004c0d434e00134348d18005d8d033e00173000db8000bc003dc65995000fb192644000ec6398c330c5800248c430c669850005e8001c4000b05f97d000928008a400022000062e8b91765c4004445b96d0010a16a5a400420599650001c8007f8b02bc5895d00028800024000260000a2a8a980000c000005394c2a0a51565240006c519442b0a115a500bc27c5e93c3009d1824e0ce26c6a935000668006589825e0016f0005012a4a09624e0018f000c412248400362001be2388d8002408c22c479142488980017c000d04390d0003e10a4240011c419050007010240400336001921f87d8003387c1ec3f8f4220791323c40031a001a70002e800110741ce001e7000f88008740042c378dd000120da36400418358d41c0690e23407219c3a8cc1d8658004ec001dc318c5000c30c23006417e00155000458002605c16c2e8b5000bd0b22c05e15e001690007680013c00098298a5000240a2284002442789d000dd09a2605412c2a89500071800674003202388c120450922205610e00159000bf08220400066002090010107a1e40004e0001e0e8390761c03e0de000f80d835800750340ce001aa0c8318003f4003a2001fb000ee05a164000a4158540b82905e1403009e000c20982507e124002ce001c10006e042104003500f83c0881d8003ac000da000750008f8000a40044e002240581580088400028098240501102e084000840781c0600d0320601a02c0d8150009b8005580801c0480c070050460204200c3b8043a001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

def case_3_0_3_2_0 : List (Nat × Bool) := [(128, false), (129, true), (130, false), (131, false), (135, false), (136, true), (137, false), (138, false), (139, true), (140, true), (141, false), (142, false), (147, false), (148, true), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_2_0_closed :
    ClosedState 279 (0x50190200000000000000000000000000000000, 0x4000000000000000000000000000000028668d00000000000000000000000000000000) :=
(br 102
(br 89
(br 173
(pk 8 15 0x1a4effd4e09bfc121dae85d4f0e0a1fd4fcb8f7a786df313cfe42d2df1ec727d38b16a9e17dc0a23f78a6d25920abf6fcde391db6a342a446e6b49ff3343b2b919ad27fc2e6d9f645c5aad4d0afdbd2df7111418ff9a46b7cfe46c7d7ea74a1f3763f92fec76e2439dbddf6d54966eec6f9db552d62ffd3e16723ebf33585676a6f16f9bee29b0aa4ff9fd4ffa09aa63dd175e1f0235a2a4ed39fca7a9fb6df0be13710db5350e717d7ea735853fdbb0f8284d8f27a60569fd78d78e31bdf5d6d8f33f85e1cd62637f972515c7aba335bfcb494dfe9fe1d37fd8830fd3b2769f7c459a62b3425258249d9be7afffc1)
(br 165
(pk 7 17 0x29d2ba93cb426c19f7dbfc174f94e60a6c1266f8d83b960f572d0b98260f06f0a42ecbaa7bbec2863177f86f8abec4c4211ffc1d7e694f09bfc767ff2c14e958c1fef2d9e5dc6e095a0560f36660fc229df6ff4f985284c7fab87ac57fdc7d381)
(pk 9 17 0xe5f6bc11dbf5ef3f8efb7f8eaff0bf33c308a0f6d396d20f7f80de1e284dcb7fe0ef9c18362bffbef066f34c772c3e3699cbc1c730e9f7404e38bf11e24f106348effdc70d838ebf60e09e58ce4846ecd067ee19fe3d3a8d5c56fc7a291ca24140a4aaffd98bc97f3f49524fe7d112ce631727853c28b8121defc12dd36992d9d4f048ba29f4ba7b19b7fa537846fcc6ff335d33c78daf4799f3f9c4fe37231fd5e6d4a18c5c391ee54e58ccffa59f243fd1d1fc2fd9ed3d9b89f1ddc1c62b3f7e173ff4f354e09ae85c72f1cebc40e513c125dfcd18a2e2fcd51360b0d3e05e5997da46497e8297fdbcd1acda217c26bd384de55f37bdd04906c709a4183a14b7e172a688e1a79a4173e9ad3f8643b34f622c3c4456a828534f0d7430cd4f88f5f9ef4ec304ecce241b0e97f53d4c5d4504b68efffd8661e38d63b3eb3cfe1bf17d8e28a7f9fdc58513a54e940e74e0ef7e6b1e8878a6da2155fe5bb4ea7454de2c91fe8aa9a6cd38cd6bda754d177e9bc50255325937bfc7010df7dd5ba2a9d8f3ffa228456b7fb35af54da29b114b5af4de2936397c72a22d4dff8fd381)))
(br 82
(br 113
(pk 9 17 0x4dc38290e9b3fbec268f36bfda7df1f6399b5bb4f9a1f0674a6ce2678d73edb3523618e3a53737abf26ebe30d15ce9bcd8153c73a54360d6ce8905585b61ab5bfa1d8643f1d3b1cda0b914c2bb5f73d3ea62bc12f6918dc0f74b8dd7060aeba78334185da6389fc9f73d3ee828667f0528e91ceb7cda26b4c2cf19cfe6b72f494f7fcd8179e1e516fc1b35857e1c6cd7a495f6df8ac8a3f850fe2f87b637f6f1ffbf6534d0ee70d90e22b9eeb0cc4d9b35a61d4a9a5a76fb9cdf6118acebce973bf95f61ff175a58bfc31f5ff389e08ee936b9c6eff4f02bfc2bf4eb736aeb7d147f44e969e2a9c3fb059a53a9e9b34a6c5e74c0d7e1c226074a6d8e27b7cfee71f3fdc5cb171bfa6ca76684c945663153afb3483366df824c64fc1f683e66c384d867fcdbec3775f454dc09cb50ca9ac71b88aa1efd4fcc462b6d8d4153729f6e0a6dfe81872be60fb502cf4dcfb074be10e13363fa6c8b3794ee7a7b11ffcfedf2a7dce8f247927a5169d1e469b7f8fec3314dbfc8b021fc7de0b19bc8ae7a7dd2f)
(pk 9 19 0x1b49e44f713ad6f2b9bb7c8d36bdc0577f1c8d0223f7c57bcca08732d8b2ff6bdc27954f8b0af8abde9e27d8b1485ee23736c0b11eda5be6ab79ec2f5bdae86db482f79be37696cc571246a79f137a9ee2e5ade665762acca158a9ebc8eb1d5bc4e3e5b9c6243461409e8cc2f37ad0bdf6ba873dc45f7ce3ec89ed9e433af8477df0d3c7c1671dcb15adcc745915322c543b4dba9e359f1622b16b7b299cf98ab2741d04855d69f7290afdc6f871e1b2580fe37eddf4da1a3572f8b5d09c65e0df39cebacd4346bfda9be2c6d756f7bf7c4d85fdbcb871b860c12aae868d4549637130b74371c179afc5e2d898e4d9a6576375ac72c2572989338f9f1b45a1a92c879fba1febe5a04e68e43534d57dffaadf613cb948cc969f04a3ea6c78b2f0ae0dcf8f735d831cebf0f0467854ccca4a40b69f5cb0170a9acd3054f213b689a35cb1ce45bf358d7b6c41cf858e37b7d6e1c6897b9bb5b1e3eb788f4f26d14ea7bcdaf44a33bdc3da5f5336a9e1794ee52fe6398e84fca3775947c0e79046c47b5909a2e3699a2f7162eeb3e99ae2c5fbacfb8a6662b8b1e061f0fa626cb4f62384650af8537994a98caf69af5ec63c7c6f915d69ca9f153e7f07))
(br 103
(pk 8 15 0x66a30bca1cc213d317c3190f5c18e59e6fc4d1ea1cc3acc04f22fa30e9548436d3322a9a73fb09558c68c9be98bc90262fc1e094d92d185f83d36fb1f00845f53f4dc4b45ae31e9b46fbcd2726c5adb1f09bf7d36e24b07b1074e6f5a9983f7c72fe0cde696f0f5e01d17caa1b112d276bca762b7ed7cd467f2d817d3817a7b7c4f847ca796c06cfe09b162e29e362b5beb9afa6057cd2defebca7e9f070c2aed1465acf08d5233119cd61d3adcda52ea1b3584e2c35f61a9e4d4c09e094e6b7d82a53dc5296f1e3886c883c60e915a8c19ed6f4dae5ea6dc4c6136546188f56edf1109ad328e2442753daab75b1e21d6b8b21ae29bc265ba9ee5b563cffd3358f8e2ca7f29ce36e7d9b51f82a7c9e7)
(br 117
(br 173
(pk 8 13 0x6533222eb962cb5c1b3faa6086de1b9bfe311656b1d81db44656dfe279bf1c6f9a998da1caedf1a8545be6f13876abfd6c2bc7496ca1e10e7696f786dc399bfe1363d5c1ca86bb0e963d653889e7f89aae0c44fe65b0e6d153b7c79133fd12d6ef785a4494a789e360f6d8b52ac37ef870fe0f6d25b6c4c2dd29b5f74328d92983f8cae06f5fbed60892bf4cc32a1c94cd8f6f5d8f9f087626d1b06c947afb198d5cb5bb583c6217d0dfab7cd026f9b17fb4ea99d5aa32b685e8f36fd92efc9)
(pk 9 16 0x359fb50eb382a6d439edd7bcc57088bcd9cb61daa4ed38e33fff81d09c5ed7dbc2cb66d3aa7bf63b1e0de3a192e2a8736a243cd79b83671669f2d74cd0b836397ed4da9ee2cccbc7b477bebaa7b4eb7a9c38aecf1125b6c4c3293c0be2adb63516f75c53164fd7aa618679b638dbe2d8eb83f697adc7178adf18325b96db2bebd8b58946e1379961dafcd16ee3af69d4f62671f3e18f98c78726dfefb4dec69e0730ebb2993c5b50cc7ba390638de2f2f8bceadb7f98e2f06df66b07b6f55bcd6d8812d8efa9eba09c73cd299793c2aa1db42e2fcb45e3aa1daeffdf0b8bccd74799b50d9f078d8c40f0cd6bfc62c34c671b0784aeeef375e0cc37bed380de2ef8729fb1c97ac591edfd3b104b88f36d97b4ecd717f19afb2defa7d74136f53c309bcabe774052c4262e18c71a3c5f8e59e1bcdd38258e0367e72993ebe8f3aa9f0e36f1c09ca6ff7d8f48afecd4ddd013bf256786c0df993d4f1b060a243b3f3c92a9ff6ff3e304257a7f1fcd4f44cdb12f5bc9))
(br 61
(br 173
(pk 9 18 0x1c58d44a87fd3b078c4e5c7ade53c3d0e1d834d9b5f2eec2bee63fa0a5af13d0e3b0883e9e8d6c3606a907152a3c1ee95acd8eed43138a1ad51d6bca71e36b37b22870788a626b3833de9f8a3fe3d50ca7c784cd6f687168c24a8a69ea998a1da6d45bad5e6133143f17f822ff463da7b4ebd6ccc1e546713fba50ae6b7fdbe3de64b039e5c94ea4b43f11ed0e5735b5ca711a78b64a871dad562c5388d3c97fe8c8763ab78543c7ffb8541ec9cb73798c62b150dafe5cfe450e25aa677faca317dc963c6210994e3b72c715b1d9ae3de61a75b0d92bcd681f52fbcd6c4c6bc76450ed70b6a61543adc792f884de539de5467fd1859f0997dc8d379b43c12d950f1a571bb3b6bd532519258548819bff17dc642a9bd6ff6047be290e3b35b138a7494b4a786fa110d1651dbc2b1e4b0551e237bd67539fff4373e0ede7c4876a8ec60cd9a9d1e3ce1c7653ca757623c8ef8a9e0c19084ca70d9aa3b0aa1de6fea792ca63cf892a9facfafcdd8c9f4c54f10ea76f9dffc9)
(br 159
(pk 8 15 0xc51ed7d53696b83c16dda99a6d21384c9ef3136df8d0db7e4a0b3bf2512ccc761be2d892bf48c45b6b5ae65259a61bcd35cf83d0e4b5b6a7b117078bc4f05615c7575d646e0c0b999f53ffa1b063ddbfdaaebfd3cdc300ce3df4bcda4bc354c4e3151e7b23e7ee813259f2f0bc9d68c309dd6995f02a5b25d7c4cc5a7fc8f34d86271a2ff13a6cff54c4e2922989ae1361cfd7c9f7e89c9f139ac5f854c5a5bb8f2212cd63d1acb559d7aa3a14c7d4d60c235bb5bf5123c66ec6622d74f9acf8d1247538fe5d36d260cc37f9e625ff1e89c153455d3461161eef970f48b2ee9bafb493efd1bf4f9ad1bf63ea737f181)
(pk 9 17 0x61987753e698b6b4ca18d4e5a2f13d0c46e59b45b5a13c422fa1d7c8734cb7c18336107a9c6996b5989d0f027a4f81bfe0d1442d353a865b925a2f513a7257989f02642d9bf1eb4d653892a72248166add1c79f1ade35324b07611f53ec5668d5d398b3c5e3374e2f1df5f9ae4d4d6e0b8fa9f35adc9f1cac55bad8ea33c6b6f0e3cfe06a895d713b9f72dd78382ba79fc6f1a269a6cf1fdff8b1a268ca9f19db34e8e99a7f196c1ecd8469be54fadd86ff0aa837fba71613071fcefafea7254e491ff869f8f449a64483ce1f36264bfc6e1a32709aeac914d69f25e1f11ff2444dd50e3cbc18e7c663c38abfba69a8ec953c0e916b070096fc961ffb0709237f19865a12571169e9ec59a06609fd74ffc2a874f93adc15f8b4f228e4120fa69b157e49913bfc27c19f3d1e5fe3237e8cdab39a7248de9e696703297d67fd60ff2e15382353abec310fbf46c96bba79a3b2d9ac6689c67f5d65b1dad2beb8deee999ab39edd35d538ed86d711bf49cd6d3819b)))
(br 182
(pk 0 0 0x0)
(br 96
(pk 9 16 0x8d0fcb18f672392c32536a34c29f46e76ba4b7fc4442f112aaced3a9cdb1e23368d7b6ad9feba1e531be8eefa485b6ba349e31f5f2ce6d72c43f2cdab63ea1c8c7d869f1146ad492521c3e336ead43fce4504d1fdf4f9194e236eb3ebf8c7f062361b4e16db64afbc50c3cbec333238f5a7441b109294e2ddce652707d87af07d866fdae8d24d653c0c7f112b96051d29a8d4e8ad9c9699e81f2da7d690e4a8f79f10d9a9df725d30fb4c59e4919b45ae2b616c3e8d263c54d31f11759b41ff7b5c946a9f1feb64a8f461fe15655650f9a725948712d9f1b87e3dd6db1b63fd307c4a5a1f815b2e8c5cb7f98effe7650f8b75bd12a769c9b16648d36847e6c294b73109dce35615bef88c76286e561238fd3ad05b3359dbe1546e181b59d154ee73358ec216a54665b118108d9ce72d6bc4e7c646cd1396e9a11053af13eab29edc2da1c5e66c70cc7d6694e8c3e9303131fc6a627c6c22d7619fe1cb1b866640b9c3e9f6b8f6d8b43e1b35831d7b685ed78f6de1ad9295318674db0c38ebecd2ac09b417256fdc45e1b2ce9bff1b36d69a9e4e9)
(br 88
(pk 0 0 0x0)
(br 159
(br 40
(pk 8 15 0x11e29dfe9b54d18478bfaebea9fe83c36d29d8883cd6706231bbde9ed2b618c8a9ee5f35b8b348f4a7ace636f83c28ad99f39c48426eb6ba359d1e397dbf62d7099bf1fc18663f7356f5f3a2e73d358e5bcf07d238b8334e6a5a9cf887336d9d53e35ccc8f9fcd078b64f0d6ae3526fec394ad5f41e6b5b6386712a8bd36b44f59dce1189acfc4944dad59dce4a02b7189f13de0cc6ff15c2aa3ba631fe265e0973312ee26b731a3e29b08cb6c39bc83314ccf437087e5fe92a3c6e441e1f6b386118ddf5bf5bddd7c59f1c6af34fadcd31d99aff2b9a63bc3d204d6bf4942d1347af496eacee73a64a2172d6716c785b130972d8f7e913f416625cb0251c7abfe35381)
(pk 8 19 0x8762914836934db61539f04b4d4df169629a78eff01215c705d8e2697f862321d1a4b6d867c58bf15c4e3bf1f64b2a6170a72bb2db1f7c4b23639796e0bb1d3e2a4b1ab8fa78a35bf48222870bf12abedee2d8dd1e5f4f1f7f821f1d6db63baca7f0d8829cc5ee964a1dd3e7c7ac32791e3fd375f54d1b0734c224adb6bb4b0734de64b9f07857e99a7879a717f954263ffccaaba13187c4f5d10c4ae8c6b318b25dd8960a24518a58acc7a04cb44fc44f9770c4ae2a715d20cf42298f13689ebd3304c4f09f8eef971698cdd7cac9a6c3250c56c949a330df5f4813c762aeacedf9867d3764bed26068cdae1484cb63f8d4e04d222bcdf78e479ff07aff7442284cfb1f530bfd3c4691f43bec8aba38b5d9f6b88a507fa60ed18250eb74fe7))
(pk 8 16 0xd66c1cc37f84812df2d37e227d74cf3610944ad5a7a7b1669d319311a684a1c78c767d62fb5ba7a48fd3292156695f881948a5fe8d5254c8ec1ba1fde9eb6cd0e64fff3830adfdfb1db3461fd34dae3766ffa7c9c156925b0daee7138880a49d8ee71931fd32ad2af8cadad24badd36b8ecace1b4e047b425bed21bf46d28df8d67a06a531aba625ded4692d83b0e1c11c3feba647880265df146a4a889158b9e9e6689c7232668e4645f24bfc661c7ec0a7d9a45a6a7))))))))))
(br 106
(br 177
(pk 9 18 0x77399adae872eb59ec0c63d2e5db37e9697c0893a41fd25f4efd385b37ea9c0fda56fcbbcaf30fc26d2f36359f5ed939cfd36b16b8277e95da61c8a29deebe544ec13898fcd6d2f707725f794bac4ece74dfa46c663a07af22798b38ff8ebe74a9db26d6bc31a9ce63f22968bc7c9febff43bc2c3fd796b0836f9e54e63fe70b5cd5f1fc093a524b0c0fa13796574be708ef1d37796dd6b40dd7d774978b49daf348126ae1799defe2702c7f35fdc0653b29cb057e5b0c92511931f56d88d52d8b68f4936c9be889d9a75e8312b965b6b9ac361cde6ca367cc128369d1a8c225b29c2c316129df496486d2d43b15abbc3bcf4f06cded1095589d41324ef0626ceac98ca0f9e9efd39cc48311bdcb3f5b98ff75e2b80ee4daf0b41b341ab4e39656cfe9d79c5719f33ea88b5eef27c114f19e754456652d29f82b529daf0feaa3f1673ff2d1ba76bcc74a73f8487ea794e7faf8d829c2e48fda7544b6778ac815a59ca88ca9c96d90d088ecd9c7d09a7f3e10f7493bc469e81e739c96c153f5fae14efb46f386cad8d318fc56d79d11ba56b9ce35fce83c1270f)
(br 162
(br 173
(pk 9 19 0x306e96d06270b3d9187d6b6b32d1dbed8872e87aa3b39485fe16ab4fc781df9ecda4d1190d9a0f4ea8c6cfb2119cbf97cd675e4f7841c6ffb04b10dc770fb969f8f3cda4d1191a68bd9f640f22103e370162918b41bc8f5af7d31085954a6fb0f5b3967b3ef4c7d053dc78d92be6f3fb483691dc574cd68f3d2ba534a0b64ae9a3766d3b43b2730493ed91ccd3ec8a63c0f24f8161cc9c6a27cfa56bba604f7b0b2320c1ed94a6fb479887ad7af28f317d5b129acc41e94ddea9bee0fba67d83efb718418fb69b2f336589e67995fce33507c311f365de3bcd6e307a3fbb4a8478f98a0d8ba75a0c528843ed7f71dbecdd89cf60b1f84633118bec3e0ef9ebc88d5d94791e62b4fb058f44efb6aa36b8ec16276bfafcb51e1576156c574ffb2fa1ab65ec1ead85c1e8dc16c7315b7d478f61b6bcf84f20c4ed73107bbfdc927b9a8290b9886fe6d398d18c41eef3063d8a0bec060b7d0ba674fe39de32bb2b66f014951ab4e62b5ae18befcf5e455f8af19045067f0290d233d9241476467be2c1e0bfcaace7b7d3fe10033ecec9252782f93b18d3438cfe22abb3bd061b9de621b1f48a4b270e932a31d3b2a7)
(pk 9 18 0xd83bd2e9a0f0c6a6557da5cb0f9693e2d3a9af0f1c43d0f058ec3baaf8aba43f245ac17797b5c1eb043f3ed7017628bf1b82cab77cdaf86186c135bec429f50eef994ed793530b4bdaf02fa1b5bbc304bda64b3dd32d85a5eef41843c37cde3ee6f2a9785c12d7814faac71abee9228bc2f2a8c8242f83243ed5e5ed7825a70b94e2dd7f0c6c1767b4ef349191063b6183ee814f4c2e5b2f6bc7d889c63ac6188bd4daac51388f7bbe4c5275f1105818b6ab3baf203c5d8c1232a73bcc3759eeef20c44bd1417ef7118f61a4c1de28aeef110288993d816c3311dd4d4e1171cef6297e903ec36ab626885c4a21247b1bcc9c191eefe634ae9a3fe41f6185d8ec6a6b7080becbfa43972585a68ec449417a3ba506188c7ccf7cb1e8c49c69560d506afbfad4ea4faaad397a4bdae304c1051947ad4b5d5af3e03c5fe5708b4af82a560b5dde4fb2058ba0b75c1611d87dae49137c398e0f3ab0ee92abc98e097827c5cc63b61ecd842cc5513bc0bc9253f855396a35829c3f33a87d775e4f))
(br 117
(pk 9 16 0x1ae29690b8d67549875d6c9ac62fd6cfbd38d8e439ed866b08b8f763c838c57863cd1372e1c623931d31bf84dacb3bcc27b3ce4f1fb4e0837ecab85cb754d3ecdb299c2e15e66520c6520f1c6d34ff657d20937b355f0bb28f759f21c5de587ff184fec9f32af3fd1cb1badf2af38ce41ec93e574827d8fe73356e3f0af96b1d6e9503c2b9e1c83131ef57cfacfd52d05d977939f61347987ae2bc7bf76ba7bfb7ca3ff424b0d5ee5bf8c79f0a1a25884fdafb923f8fcc787e63ab1d0633cfbc59ec1b3de1a3ff4bcda3ef54b763a3c1467a3e1c2665cd9f34e631fa3c27ce4f5302b35bb20c2f2a60a7eb704c4e419af38c135bbcd2a23ceed21b3583ed0cd626d762b503519c3c27b4aeadc4e0278e93f3818794c6f3f13da52e3847e90889f3b0cc6ce0581e89e9c70f9a04cc5fb0f8670e44eba0b738160f224383df79aae04da4bc5f82226d2f8f9d2ac7af)
(pk 9 18 0x3da4d5f3116b9d1a77fd545ef35829ee17a760414da6b6c80b85fa41abe62a7e980feec3c16767ebccd52b85c1ef976abfd04bcd14fc61ba09986ce1580c8ed4f4e278c413f66565b0cf3b8ae074bf47989efd7d229fa779febcbc692f209173bf0bf4da1d93d4e03cfcc5ed15b480fc3a727cc5a987c03319a20f1097c09b4f301f530566863fd45799f83efd798c6173ed4d6a0f2fd7ad6c816e16cea6d7d3b48fae9b3d512d2d9d324a7cd607537e89e5e6d056c9fa0915f93a40be104b344f0aa77fc3189a584c5e702fd3e5ce6d79938fd1e95d1e277c91e8a7ed3af0c3871e6d5382f7381f70d4b1df9c60fe38d279e6fd6134c098b64d23b738f75bcde24aeaca34aba5ce120fa2f193d4a677e90cf3e13e4c6e7fd539ce01777666e744149efe0aded0e4a6c5317ec0823fd3f5d739068f35bdf5ed91f27ef3159cfb28f2706be7617baebe44ed98d07bc06c0df359def95049fce66e4fc7025e185ffd1ebdcfc957ca3c618fda6043110e1a1c7ad28fa997b6433437c2905d3f747bcdcc7cf5f8e71a71bafe7c114f8ec85950dfcf9f649d6a5))))
(br 104
(br 177
(br 165
(pk 7 13 0x107609b3820f2beaad5b31126d1ef3d7998a78888f7b3372c1eb708f641c46760e277954a7451e6c9cd074b0ca936563ad483469d88a5006ae3b0596bcc4507a7816d7110e6092d09a3f55af33044cc20f2697fb83ce255bb2a0f041c6a9623ce47ebf8c09ced79cfef2308c83e76bc57ae3dc8a349612f9d868bf4af7fe89782ef)
(pk 9 19 0x1384c14e96b116c0346c9611b012736932b041f2499cb6f777a37961edfd26b51ed6b86530b7a0e733eb8be58838db10838d9cf5420f2a73049821aa34cbcb1d86568b2a36c41bc33165b2635ed5aa0d5e2d2eb86fdc7b5a8ec04aced0a560eb976238a2f272d882d6afa4a7b0cbcb1f75c161bf70dd9edf4227d5aa0fcb8f5b094b6f7b5c8decc524d6efe70363ce1bff5899523b4a4987fb843dc128d7e9135b5d24cad4963b0730dfbad8b6e29341d1a934f354f3330363341dae7b7d90dffa9783cf360ca4a545e77883f2c1ec8a545fc42232b0c1e469dc93bc6c468f3f91daeff54e05ff16901bcc71ca84e18e586dfaef19b11fab380c1b7bf066c279a2d8477a0372eb392c5bc1e259ce395798aefa2f2fa5f9886a37a435c886e4c4a223b4786f1419498debe54a6fa0b0dad8d6c12d8bf77d3f9f5e1e78a22ff4ae8ec1e1b7e841c8a48cad79ec1e5b1b250982b2d907c735e2994dfa5e2e8ef484dfaa702b464e319b5df3417387d63ce88e84ac33d92f80def46b391e1b23ade3cabe51bbb0adae35f5f2d29f0c1e46f234a96cf0940dcb271823cb49271c7a374f181))
(br 117
(pk 9 15 0x4cefb2754c72c5db9adefbe70c5e7710a2569d90d87946d8e694ad76b02953cdc306c1b135896aa6af87d13f9d533b41cd417d03447536e220e9bd22b0ca8396b0df639c4d86159486541c41ccdf619b3389bec2fca9535e0bdadf6bbcb05f36e3fa09c5ecad7aebec17346b0cc41e7cef1349f6439a9fb2b7989aed62de767b4fb34166b05fb2de199ac3335b2b100b9bc5da4c9a7683f3908f6437b8815ae3320f36fb0fb0b1afc677d3f9c1a8cc83b0cafe9ecda9a2899c9e619de5e253f3a99f666a0f36a7b5efb35e6cb0c8397ca7e673906af94f20f5e7a4ce2f110bfec3996eaa0e4e425d27fecc4fbc372ce754c1793d8889cea99888abfbb41d2a08a5320f9c3a9989add9385a14e74f98aeeccce1b1d830b4fb97f619a7c54ccc9b716954d8b282d070cca9e6e19a9f62b1761309fa7fd994bc2f15b975392060fb1122f380d247a8308f3f1888524e36cf3f1a7add9a023cbd21341bf4330b9062f111f1b4473cfc75e39a9e3984ccd8e0573b7eba7b6389a66a2426a789ac70523911e7652420cf8a9e26866b984d95bf39cebc54f14b1fe5278f)
(br 162
(br 114
(pk 8 15 0x1865b14332c923e5820cbd740d26107a75ec30b8f9af2d9a16a92a2a7e538e06224b8382f4a6fa7b1f4c98a22024c4b5f42e72ce771978fa2fcb6a606270145414a6dfa86fa330b8c4bc4f2605d6b532f24e3b0b8420f4852ca8285c2bf956cc329309064775d81981a8e6163b0d0be92f3093ec92417ca627ebf0cd29b88f53eb426fdd8fa4a7f1c31d07dd81a7466463e94c68ebc14880f99a7d6994197363b649dec32b29690caec99b1c13999ad96532ded916f08224e1141d953f37a52f48e23bdc7a17d5ee21a22fb5ec51d98ed9615eca7a4d531cd63e3b3ecd63b31cd63f37b15a89c3ef095fca4d794332bca4af2eed535c9841a87aa3b1e89e837918ad42720e8207abc6b64b1ee670eb5e297de7)
(br 90
(pk 8 16 0xb5317dd861e65e53824b780cca46a4f6baa786138bf22bdc14ff295d2bb235317798a5b33ec94e2f358e6ae0d45fb262f735cc5bec71677dc62fd1434f99a72bb2622d6cfbbecd695e701568bc2bcc5cfddc5a405fd2b391f658a15ee6d3ee1782a9e672e986bedee5e460a3bc154ed7c3c2943e70bee67313e87c30e2fbbef5cd6030d3ee05b5fef08f7c341ef940a2d2799dde970705bb2d55a85d53c7032cfcd92a5a45395864a5e0f94e4ac35056a0ed4c2ec40e9e5134b4e24513d263d21bcb47fe506d5c72d899494e32ba43b6253abad4b5f44513b14b431e53d52d0b42cecc52a979d07)
(br 98
(pk 8 15 0x41e6daf05a4cb604fd9adeed95bce7aec3b35989254e1af9c5e83abdc439c5e839aca70930b6797f2afa3edb2b6f61dac59841d9e9ecd6d769bce7798c98538c78f3ebd281f7bb89cdb2b63126c9717eaf018b5cd95715e79db2838194f392e7ae20c5b341f9cef6129c5bf2bb273719bd2fbc6cf141929f9d8689319b39dcdb235f8693253ec20e9c6120270dce6242ca4d6f76cebb711f526f7679acf6e1813c24d7de5f797cb7bddef02c06f7bde6f097d74a1f54e62f7af5f67b618539e89dae95b2ca453b972d5d26d742e0b8639cf44ed74ad9de3cad0410d7b9ef9ef40639c2ebac3bd3d80c41dcd5ed926c458465b2f31cf7af373e205f8725ee61aa6e75b02bf652fa030ff3b0d07099d)
(br 94
(pk 8 13 0xb457bfb8af5f6946126f5cc70701b48066b88b4be877cef79e33d937ac7ad72b8a77bb5f839adde9407533b4dd3598bac761b924bb0c10fc8fe5abc9884bec257db0c368e7c93c0f0bb8ec84ac1d1c426184b297bebb08cfef5bc4b87bdc361f2fbb2f7bdcb061b43453b0c26f47fb61ad73b0d74b412622ca397b2904aa706f0d1c538bdcfb3bc79530cc4afbac7724134bc14d65aef2a62f6c862fa4a7b1da9f07d341)
(pk 9 18 0x2239d76f56f39d266b1f24fef578f453969fcc42513d77badae4be91267be71ecca93e6f690406e2defbd86b4897058c3f94ef195770a793d1ec45f7ae4752804cdb649da5af054c2c66b40bd3843caa717aded7af5de9707188fd17785ab59bc25e0b54c617d0c5f446719e284d0ce097c512d0d98b98c53d13d2f3ad9361754c4e93059acd6a5a271e9f282cca577d11e741c0aff97dc457fa989c8ee76c883314a815d6c3c2b419fd86b9e5e30c8e983e1678d6de73abe23a0f55e44b672bf67361983a7d9e350cb9cef2f53d1d2b805e0e33c51ef2f3ad3ed25799defb20f45cfaeb678cf0c3a94050f4179c67a747537784f6e97fd89d6ed9e5eebc303adf9f67d2531cf7759a7c16516192a361f53e77e7b7e99c52eafb0ee829ebaf14652f53c902c3d758638f529a7911e7f79081fc701f11206a79654979d86950c59e4bbb60ec319ab86c9fc4d0baa63e6505b0f1c1964c8e85acf2f1f22b0d88623fb547d6befe7f950703)))))
(br 172
(pk 9 16 0x2d99463b199fd3e0b67317f3873e57f49f66670076dc672bfaa76b80cd64f96c5e538cc3b09ca70ad78bc3e08bf1a4f5eb7ce0330e8bea7c23993eae332d31cf8f9d6e063c8d1ae969205037be672d9ac3c06c9925f2a8dae03359e309d621d0583957275cec5ef0d3023f5f0315a0e73b1cae24f9cfad2a71188ad3bb8103e523a3f6f8e1eb4f38e7dd91c0ebc40a548a2b00ebecd33428b71f2d8cd3edf8c7654f8cdfa470289d7d4e3c881f22794f86b035674b468838b3842f91c6e514ff189e9600dcaf8d131e4775d827b67e5670544bcdb2bd2f1b3e6f3f4975045a06f90bd2df37b5d192e8692e2b314e30fc82497d2d6712c06d98f2d8891dca8ca8f94f195c8ea82b3819b22f6bd2c8915c96c21208a7ede7b80d8f1ae94a204a722b315c7a4759e943567a7456b160ea0e0bcb52a6ce6ef03137874d6eb46b5c36d90665bcbee5ce603283d73a25f19a822dcd29d6f2b460f8f5f6fca9a4b442d90190253b489ed9376d73582a839523a0f1aa5098b517b764519c0aa653a0e0bc2f91829ccb52bbd2c35938c8c67020a172dcea6275a33bf71c2faf8fc3)
(pk 8 15 0x35c3da9c145ed9f705ed96234af29d1e97b647c0c05cbd9e33cbc11ea6af53b4bae481a35b23e82e8f2dbf4bcef39806cd05cb6689de5e16abd41d85f6066c63b2b70c612f0fd121bcbe50a45e42997707a7fe4cd73b4d4f85e3c1dad59a12058cd6acd214fa0ee64714b8068f211cfb36520f86f39d3e3b01ed7e9f17fca59c84f959c7679f3e1caecaf461f98f5fa6239fd8f583b490731115cc3560fed03a988d93437bda1f62f57a3ace06f7a9c57fcd6739ade9564f3488765fc94c4e6b0c1b664727894cbc79b2a5e732789c0c073b2f720e4527f3873eec11df74bd95d273fb4aa6161ced7e6ba17b9cc74bed1e27d7e3a5)))))
(br 116
(br 114
(pk 9 17 0x69ceec26ba34aedd81f3b95dbb7f9aa83a3e727c660e45f0f8bf9c8d2ba7c13abbad18cdaf03af19a6266c71953a2acb094e874b191cdb21c993137c59ce765a7cab29af3db4e67ce138c84b3be7311b4b45faf81027c766988e469df2739f3c0d1c89e04ee36595e5cc52ee12fb94c4c5598fc6d93baf44198d298e06be30fb66e301f3282089cee95314b31cc7b8ca70517fb29145ed3aa69f03d439ddf2c08523e114f4ae1dc594b54ced2a628f9cff2d311fe95229dd838e7312f2dd7a2cba2398d1f2a7f1dfe33095b77ff392a6245178ee4b92cb53e3f224ae4f028f5fc489298ed6e13ff1f169d8a737bacf02d9369ae21169f4409119b5f89b445439aec7573f4b0fdcba411dcaf9bb395208aac773f6558c4227cfa77e31bafc316f31564593b8e2153bcfa1dbf6b8d933c3026ef8bd37a4decc5ae08adef662d7b59a1e7ca9c9fbc1)
(br 98
(pk 9 18 0x365a71b5a772c6bccd02c2635f153190262649b29c39df417f7cb09c6423297298e2ada960a96d0e8d75ba60b6037f4da146aa63b2ece5b9c0b8117a7313ba2cf4d8a85b9e33338e72d2de35bf2713f64b77fad58464504f4099f46f3a9c9b16c4e390ff3a8283bdf10c209270cc085e271b604eeb41dffe3f318d5cd6cad273fd4e3de5b3e27810b00ba1c9e8ec6d939827a38ab895e0857ae22a5787a7b1ed2d8cc84f139e6da8d27504c45e815a5384bea725b642bc4153d92f1f830b47ef331b98bab56363979abc6a608a4c156f350502da53824c6bd3cc08a9ccd41c428ec64f01dc24978d5078e579c73aefd8114bcaabffe3d0da745fec0d033862c57cd0d4fed7aff630a0897653f6f7d767e0ee1c40d7dced0bcc97ffc4a70caabe8ec6f75d717993f5e94920bbfc2150494c627a399aff49d9858dfa7f34642f3630be36387cda772bc5785e73dae710933cd1cc3f866c9cc7096159f4502a4b9f197fa4cc24eb41529cc46402a4ee68394fcb82aa092de6d3ba7c66e042d42fae661f94ee33e26ebec563b8832ad7e2a9bed5e8dae598fcffe075ed3)
(br 94
(pk 9 16 0x32925c96d3bda4094e1fcf6b8e56799ee77bb5c877bb6429d1db3ce0bc75d37f3192c3b26c770ee768cf0ee5a7f89124105d590bcffb21cbaed956da08ff3f1868d75d95ec706dcbb1d18e9986ffdcb363b8278594677db0d13f765c66699c9c60917e8ec35cbaf630583baeb7f5e97772e1de6c1789ee5c267626530de40aeb1ebcee9774dfc6d9e297861f2fe4b710b1ca7c827885e6c9f5043ec23edcb617293fc66c9c65661839b1c58caff8c4f4b504729fdb6043e5bec66fe68f94c183bb1f1f8d2c6307e27b1a6d954b74c4ba3825e1b95b75ed30ca9d93c7e3b8d47f14ed79d8c8bd83e3a1db3cd357c43917d8ef5e4b80a790442f927b1e1adf1fbec37633482a7c35f239cc75ecaef8d44a6c7633f4700bf86ffc775e1ce16a707419a382dcefbd7efb8a5f4b00ce3b9547e71b30b73b8a9cb49f012e4b33caf5fb7d6b9c9f64618ee923b67ff8fe12f9cc31da7f5f8a0ffce0bc532fa561cd90977f36477c7221867e3b4febccaa1bd75be3fd9409fd6b6a5)
(br 90
(br 107
(pk 8 15 0x14ee235455cbb89c683af3881ecce9f31754dfaf18acf53c135ed94d8a759d5362810481518363ab7cce0919559c567d868638bfa9ad4fc4f61a53b1a3875d7a6d5329c57389642af2eb3a6d9f316c4654aa570d8a9af0a95d8d6f1af4db1e33fbe07fcbebd36d96d3b817538bc6fa824769ebc7febc5f823d8174afbd78585e0167faf29c4f6c8bc6be3787f53de34718cd76636551dc6832882f6cf9acea9827fe5632f57bfda11f1a6cb4aa27ebd1f4d0c4074d5cbfe5af73f108ff86f23bdcaf9bd79cca76cb69982cff1825fea73e8598e95e156cbe3310b71e05c66dae141095dc77f9ca5868cc4d848d66539945cfa5aeb99e698a316ce3c706c5d889b63d66075fbb)
(pk 9 18 0x233f58b41b6bc173e87e5b7c3e1cff81b366329cd7a6ce5de3063cefa0b0c5de0bcf6bf2c7d9f4ef32f399562734def80edf7edae65e70bf4398bbcafb5e53c0b682f62ff61188ca7b395aed79e5154389bcbe24411c277902c2778fa8122b5ae09ca7c1d9e09117ac4447c250ca7778a093c08580b3ebd95cc56a3b6b877b11d84f18a1ce53be7f9894eda4d23ce6b862ef37cb50232bddbedbbb22e2059fe53bddde81ebd7a510e4d6b8ee2b29052ee3b8b653319be41cc43b2bb967bf8f1c2754d36d7a1c2f9fec6607bd868d5feca533bca83c39899aa79a4d8ae4e99ddebb9e0af8e4a938c66cf7bc6c65222c8164555f642577c1fb653729988f78e2a0abde2172cc1fd8271aa6cac4e736813db3be4eeaf683cfe08ba6c9b4af1ce6bfd842c6fdc4139a3b311906b9b3e179b0b39577c124e3369dcaf27c6d684e65a356fb5c1af2dbf3f9a578121fc33648241c7a5aba3646acc5b97d077ce79989b824e0f467f6668df3f4d887edc67f5e4f87daed7bec59fec736bd373fcb3ce824d9294edb02d3))
(pk 7 12 0x16e733d885e9b29ebe1361523a423bebc40994e62edcb3bb3c16fe00b5aaf17b982a813e85c13af67ad313fb65b70c11df168f7cee602d2729ecf952aefec84747db7c9d68b6871ec895f9c8a39c7e63bfaf6d4a19efbd9928554e093b3fdb3c9d69bf0b8c9f6092bb3c9c11d70595dcb7dc0cdb5ed3)))))
(br 126
(br 92
(pk 8 17 0x30dcfc48ed76750fbec8361e9c0268ce7cfc5ee875d6193dfe05dbdf4e09ff16b9f8c082f45413f698a751f1d78ef02cf63e9cc4f6b0339bcd741fb0f836179cc2c3a983e20dc4120a1be713f5f4f1a7477c6f6803bc66f931aa30c6ff1af386a89239fa785b176b7f10c58de76bc8ffe15f9ce78153cce08da67f53e7c2f7fc4f1e94e8c97030e6bcce331bac4bd3cd325829fc9f0f8994f7fc6a83f61dc69cef020e94e18d3c7e7113d1b1dd7e19d80c61b13daebec6b11fef9c04c6bef1dcd631e79f1d828cd864f0760957c6d861334225c961b72d4fe35306c7a5e85f259f84c43b0d88c4261c689b3bda3fe27c9cb5de24fd7802a7fe61cbb03942a7cc1b9beded133857d818fc551a81455fe66c3bed2c4dcb27c1)
(br 89
(pk 7 16 0x1a6561f0d371ff1107dc70c710dff888227b4e86f9d0283a33b3bcc311137883e5dacd0f4ffb72c4e8d8478862bfdcc4de5ad9be9144f11e5f9d0f4f40a35b08faf0d6362241e7d9e1779d9ad78d84c7e9f61a6c7b4f5bb347eff25937ebfcce74faea1df193fd8ef04114af02d353c4e1386df21438f3aa67f220367b40687dcb47cea9d3d6d8230fbbcd36e387d3)
(br 107
(br 169
(pk 7 13 0x1f6e2f33d0f8ee18e33959adee730c4ca7d7cad78f89e8d6c476859e12d1d3a561f47f76204f4f9456688fb29679143ed98d456a793d1a0e22b5e4e9587a1f136e23eff627f969c4e78ec58147d34687753c1769cd6d7a9e3e012770ba67a7918aca71f4e60eb160709af60b085a123f44b17b59a31b5e3963b342d466b8d2dc0f18f)
(pk 9 16 0x13f5f04b15e6551c43f289f83ec5ae27982ef0129f3f7998a9e0bed7255e6b59b04bddb44ea23476c53e4401a363c4f74c25b11a2b574c253e8e6fe38e0fd83ae27e68ba225ba34450df29918ef5d9bf8b34225b0896caab774c275ffc7d3145c0ccfe2f8a7d3d4a62b82bbc20e455d74cefcd3f9af889ea707a8dee8f13c0bfc4a713d076bc41d1e27e289d4789fc47b3e51d4db5e794aa074f2b15af2a98cccffae16c6b49ac4b799a7c5c75299a48e1fb8ebf5ffc730d1d78ada59a269ace65a234680ce8b4216adf1a5b6b80f5f37f103f378c1a358eb353e0be8d4f9ad29b5ce888d1a6b6badf37f1083adfc43e26f47d34a6d735b4e6f1e041f5a23ea7e6f15b356b5cd60ac56568b88e126f7b88eb80b9a0a604ffc74e11789fc838ed4e00ee9cd8ee99758b887d030bbecb60ad7c34f0f35a7e024339bd3e231ef305fa7d1ace048cd33c7bcedc3a31a33235af37c092ff13153f5f53))
(br 125
(pk 7 12 0x38821f5ef6d3f1318fbcb0fb17f83e7be721dee27ebe9e8c1589b198ab4e47fcfe314448ffe9fae0321cb735ef6cde27f07e9e0073786d19ac89cdcbe24d89d289ecd74f0a154f673055411bff09ebf4c6bc5e6b0622a27f3856789cac26ffc1)
(br 101
(pk 8 14 0x228a428e5dbf398b1c0bbd78acc73c98aa38f0539dadc7ae59ad028cb70062bd7e3a7472f4d63a33b4f3c6772d6e73235d2bb5e063def880df3eb9d4c4143fa533ea9d8e2306d0eb7be9ce4417ecec3e9ec46860ee76fb72d18744ee238e137fd8ec7c8c5a23cb631f4f1a46caa159388da446352b8111afb0de68ca2dc6f1ca7b8baebc41da51afb81d73106ab75382620c36a746169dca70529faffb3b698337bd2086d339af9617631c545ec4d6ca199acd49b3f839cee9e69b5e36830981f84d6e9e66f1a8c66521b0bcc6a986cfe498f69eaf437cc4ff62dccc01f11eadcee2b7d822571f92ccdceba2df34e6fb0b825ce3f2585278fc1)
(br 117
(pk 0 0 0x0)
(br 95
(pk 8 15 0xf4f5335c3b9bf6b92d1a038f86f11fce2f75a064c0ec7b031e279074dd7c46a372c28abadf24b6b8ec468388331614686bedd8407cec731158f23c4029d564bed31f85af1071104ba6f1077d2748fd9d9ac9b5b05018f7cb69a4be177bb1c0f22118c178df64c06469070182cde7700dee0a2b0de1dbedae14b5e63b5efa1705f8cc700c5f91e16bc148c7f39536bc638ef9da4b4d3af8f74c23d78ed6caf80a287fb35b1e3c0d9e05bf2856748eb6e5a34839f676197da4da5af058f22c69e35d37844f0435f56a355961197b9ac1a732d6276520faf0262d3)
(pk 9 16 0x13b5ceb47ff84cf790493b5e4d9361509ebc4f71d76981a233274f34d1dc40b2773b7596d68b62fdd3758ecd329dc41336136f36bd3cd71eb76572d698ac9cf6e25b047a79691019eea6678416cec3a33313cf5e0308a1329c1215aed781b09668285da3dcb6bb5ef32d9cb284bd789627b1de5276cd7d0e5268d050466f72e3d7425dcb3e86c13da74daeb2a5f19adbdf10b6e68f7f95d1a311a94e72ef7f2fb5e440626c1d6a8bb5b057bdf64789e6b1a907150744bbdc4f20efb35adb5c880ccc716359d7d95d2629dfe716fb4cfe520ee8395c4633883a675ab8350d261d3b3586b937fb14c5cb0f2eb9ac838bdcb99e3dd31ec2ec2493bc8a09cf975a8d8ff19d55a9aa1dde56bafd7126f7b1df63b2d625aa0e3dec56a7b165363b7d90cdeb6fb4fe70b64b2bba6eb35ffb7e27b963d0dfa24ee934ecde57358ac7b1ecf09d8e7d0a5ee6b229360334e3f7fb1dc48adf8da0e27833ff5d05de9dc4ac739b7da4f5cc4ae08e775a02f93a0e5398cd915fe10f3acaffb175e76d381))))))))
(br 120
(br 114
(pk 8 14 0x39c3ec3ebd840a7a1f466dd8f79c6be6f158f605ef88337d13a4f8829ec7d3295c17963de7a79fe8120ed79847293ca0487a984b90710a34e62a1ed7a935b054379f8811149980533cdb1620e7b23c0a9e7a942b1e80c0bb897381814a98cb5e060977035b31ae51bb0aebcf28c42a3220185ed785d758a4c14006448cbd1c0a2fdd6b708c77d4680c143ee3e1a05da54b1661198510322d7b5c53cf4f1f1bf46eb0bce6ff5d54cc5ce072401978566b0152f6353db2bb8e171f7f81453b1e9e135d6f94ed3d4d035905768b1456d947155b2c55afb843585cac448c035a0b8501599c661762f94ea084ae337d35c0ebf89025dd7a9ed9d7c3)
(br 98
(br 112
(pk 7 14 0x364cdd99cdcba046cbcc832241f9daf1028ad78352269a4b3e3432a72de9cc556f0527917f891ce23bde6e24e539148e7317e68270a9315e13309c710a69e6847538bdef13e199c3cc9d68bca7712ed3f9c16c6f7371813d)
(pk 9 16 0x15f8169a9f360b00ce5c644467360be23af39f10fa53e13bc3d9cc2f8416cd33015ff7b389cda70a5ee451cdc50769c08d846ec8bb5e811586988a9e4e3893b4e2f810b8ad071f04c136cf3b086ce632738cccab29ce62338704e1be73bcf1912be2211f9f6452f8a05bd954364dbda0b22a7a786157c5d4e14e5b19d12d916abed9cd2671f62938cb4c289b5b8a8e741c5eff6c9adaf21ce6cf7be202c1ba1f3b5e8705da4cf64342a0e8c1bca2ef96f74e9ee0b3d8d82a3fcefa54c160db78d379b48e0da0e6be76c91a7ad8157fa6d0ed9b8b16c82c574686c7bce11ae249abb12f0135f0dbfd4e0e6875732be5930f8f58e53f381c90d780c544d360bcf1aa601a0ecf9d16a7b2f05b9ba717a9f535d06b47637122968839a78b027a0d7d7ffd5334da70d69e0ab896c2deafaf15cceba5a8bc6aa9c0e38151ffc591e823d7b46b02d17d38b09360ad7b116bfc2aa7b8874092aadde67369dc4a794ed3d4d76c58b84d875efaf6139b4e6d137fe2f0b9b5a7538f5de36277891c4d8ad897ae8188ad3dc5afb16ea6adcd7530d78bda2fa698c65a037ca2bc7811fc3))
(br 94
(pk 8 16 0x6d0185caed3138374f0a791f9d9a69ec87fa79550ecd7134d4e6b0a119dedaf226bd03d63d4a24c17f25717b5e3679daf4de2739c31e715226985679b3ae3e35e1f220069e5fc4dfc93bfc3661c0d4ed7d3c615389c643ee585d84ffb2f694fc42de7139cec2d7bd94e26dc79ded059849daf234f0a6cb9643520a677b98cfe2ab5f4fd71fdfee2d96bdae6cdce4e6bbfc4e0aebdb43ebdcbc160240c9daf39df28d586926873318b5f839ac89ce27d7a7a57781608747cf0b82a9dfe06b9e093951c8a5ec2e703021d4f8381b0a3915aee71b4ad2c9)
(pk 9 17 0x3cc3372f8bac287dfe73aa724268bc0cf7f88f43f0e1eaa63140c6736b9e181535982c2af969fcdaef620b044ae167b538152215cd6d3710b1a6e2a78ff582b9b36829378154e1f57c30b9d8e8f954e8a92fa41a7c90ad9e47753c159d678538573c9cc6095c7a7da9b94bfa1c7343897d842ea08251da119f8068550e73df024e6ff6d330eba7cdecd188bf4de09d78e3a76bcdaa7d4c07a153cb7d3a2b17359b54f3383d1871d135fed7b4e933a6d25f7d0ee35716b81c31b06ca0e57d55d273e9ac2739b894e6b0a09d6a1cae0e8a781eb0fea797929a9fe662d913c9ecaeb7e10bdafe38653d022380ce7a3e0ee30e418ad854e0354f2df47601ad0e78bb15bacbe48d653854f6c21394e17b8b5ed613abf5b9c3c6e729cd6570a3d31d1395bbd284dffe3429d0fb2b84fe452d6be9e81183e69fd4f408e6032d156cc564e6b3fb3c7cfad3eb1afa78acfe02ae763b986e6daf159fc447f5c37f65417c9d12bcae4e539fc0496938c3165dd3c37c8937f595c9c5abaa9b5e6bc1c7a1694617fa7969c21c6d53330f9fda7df0b58f84943ead816b8242bc12c5018be066dcdb208ad9b642c5e067593ee19b6bb5f3b4fc3f7))))
(br 112
(br 98
(br 109
(pk 7 13 0xecce81d983c9dc5530c2f7f94cd69bec9c2889148e0772647b65a9a29ed9798efff143a258c832f37d35d04d5ff7305dbee3c882f38fabd368bb052be9e496633caa99fbcd4f557129e619acf3ff0f3afe689dfed31fed52398f9e9f8ae207eb566bec7b0c5f0e9e624e9e2724de6cd6de72a97a932a9f84e3f79f123af)
(br 53
(br 158
(pk 8 17 0x29ed93a2cf0c59b2bd8d0336346720c037a9ed9de316fd0976354b21a0868494fc5e62bea78786a74586ca75d87bc3f78c7717b8e62538ee234d64b4ce0f624823bc1299d0d07a9e9e8e30b9d88bf953da107e730c5836bb4a31a41cbc095caac1c6a5150cd353a38e7210c55b12c1c379dcbc62fb1d041ccc4158c16a090d12c3c6cf20e8cf6f102c2e763dbd19d0d001a5560d2b353ca28ce0b6a9ce2fe9e5518ded072a8e10b9c1639f2a72a37b035b27444f90e221635b7762f2a8f1a18b182cb7a33e541dd948c1b0c171a20ec302b9d8d045f15)
(pk 8 15 0x3f0bb9c816bcbca76c9b273699265bc450e5553bcc239572a6115d920f4f05f3cc1cc3a8d2ec8ce99c3d8f12e7701848a092e504a7c7a2406f79dde79511a41e827bca7abe0367ff90712e3cbbd76ca400dcfef39a5f21a904a08c1c68838be73b5e178c51d5e33d5072a32a79dcaf91a3e8eede9072a3317686c7b18977ff61989bb5b7a35fed53cff4e33958e34e64b0c5873eed888422885076bcc682d917c54d696aa782829e0dff1bfc7ec621e71be8de8156f6af472c7af8f15e240a9e39b0bcc5539a5dde6c20fd908f41d2afb61815a3f3642247889991f3f9a054cc1e47ad7de102bb2ef0a1e7c6047faf1e6b4c6c71ec88b5f622140964241db7cdb3951f8b4738f1f98c9f0d4edaa83d4c3b0b56a9541cf3ff29db34fe727))
(pk 9 18 0x49b5abe2bf878a5539d02c40bdf4ad0735e956504257a0c6e60940915af48296cf081b16e50c58c696cf2bd09764340237b950c594f4fe73a2f695473aede954c639c5e53aee543174fd7b6634c507aeb65ce221ceaed1ad985d8a16ad6cf8d18abed7d5d978c25e22c5308cf3a9d8c05c35c961b0b107e54656354363a0b645d3db0b3f2a4b15a79742eafb5d98d8ed939b4d1c40f99792104a0526cd23c16c29579bdae655271ce38f2f09f557993ec984c520f02b5040a55cd6841d26e6cde76cc9d7a3cc4be57c244f8a7e418875e538d621468f7cec227057c56aec4acc171a8ea727b1857d0735a4e820f8cbd6f11635396b6634c31158b2582bed0ee6361b5e76138d5683d7820fbb99c448329c56318e64c97cf031fc4d789c4fbaad4ef539070538b8bf2a030511c5764c50585c1d3bc646c93b0d535a628c9de8b843b14fd7ef75a8059dc6bdc6113a9dee41d5ef61074a8c19b326f75a6bde6c26bfec290f293a4c6d7d46a7cec8f3d3c5da782ab13c2e8fb209711b2c20920eb47ee5c9c1f89e217d89ca7cdd785dc37db8907cd138c94f02d33d)))
(br 114
(pk 8 15 0xa771cd114032ab10c0988d63b3d8ac7b2347641a33cde4ee5f6be3844939b57ad28ce5bce52438e73bca719f880cadae14f94f9db318e8638b15647019df1e3594b51d8ccd60a476ba07794cac0614a9dede2d7056f7d9a37b9c01bdc56eaf6d70896cc7acd5ae74a85c7e744ee1ed325bf2933e69b3e70a4fb21af4b3f5e9cd4f267310ae220b4f6fd4c697d8114f177f8569774a6faa7c205cd61d504141cd2f8cdca052d890bf640c53fe36fb1d395f2776cad05ecd54cc50277d20ccfc35cde9f7b55f13c92fe381d7c68d675610bb64d793ec7816cca60fa97e242a8d31cb5af1c6d9c74af886ee3408ac7299faeb8b1c2a814bd7a9ed9d7c3)
(br 94
(br 170
(pk 7 14 0x3678e13e0fafa3381984d19325e551dc49f610ba86b5d34f042290bb2a65423e548325f31d27fa78a792b34727f384982d06c2aa32e3a5cefe47057cc4bf2a8e326542e3665fb3cfa2ab3de0ee3a46cd1cffcf4f13ecdd293195c744f71b782e7f57c5632e30ed3538f9c70c73bcf877ff85ecd841e1a695738c9f1d9d585ecd34fa863b0761dc3950a85fafdbeb406e727)
(br 154
(pk 6 10 0x2d7b9ca6511684ef02f0e2d69e212de71f848c5e77f99855ee6b30d4f3591d7b7f5c3482f14454e331f802fee638aef3fd7e0e27)
(br 162
(pk 9 19 0x43793c38d19dfe777d88ea3a8e03229ac2d8699d3e4be771dec3c35aec6f733c863749ed77faa87701f1151cecf4725f0bad65398e943cb666cc97d8dfce727e3a21cedf6016a77f13ccaff17b0b9e484f7bb5f0ceb6bb5ee73177d043669051d0f2e209a0bdef8c0c682aa9c6093a225df1c378482094725f71d778e981a1af27a498b07bad77f89c542f2d2a85cff1db1d321053c817f484bf19c7acf6bb6cc86e3a15061abd0d07a3b889e81bc62c5bd4efb3fc442e877d9af9c6ec2f29c4633e135b5c3527e181d23955844f0167d112798b0f0d21c5d94e29f0e33bbd2cf8c77aee0ef70bca98bd38c06f72be1788a9cc51c4f844b2bc4a726615d3bd4ed769a628e0a8247707fb8920fff7b84ea78cfce31dae5532fa5162dd2580c4e2f318115398a3af5ef841d58f755406e73135ee73189c078a139792c5c9f95)
(pk 9 16 0x19a45e27160eff29dfc35e5ec61fc565fc5be4f03ff96febc616917cff0548a1dca34fcbfc9c719c2cf906363475b3539868fd1d263255aacd08a9dca4394eff73c67d7bbccd1ec1fe1a665ac717e2718bf0eebc5608ba70d1038ee70bca63505fa9f071e829f9d8df2355d6f93c2c15b0d57c6aa72d0c55fcae347451d32e0e336be1a7b05786c1c4d7394f19f5eeff8d2c1fe100612edf858c83154ef63ac5ff3e70b1432c297ceac641bff488469551780c4b96f0198c3d2f11c2058060b9277e0efea76b8228ce4b31831d8cf8677ff9ac3bae18bbf0703fc373a7f5c77e0fa43fc3c2599e1a7f5c066229f07dfd781731409742ea715c38394660fdda33b6610dc39458cbc00b7d7162af9728a77ce1ac6354b5e842677e516cd845e2c182d28b55f45fbe58d7a55084814ce9f0ff742ec371e1be71c62a9d02bad39049e8ef7))))
(br 90
(br 125
(pk 8 15 0x2868722655a9ac7bf0b5c2d3c4f1580e995f4627b328330781f584f2066bc3a78fcbc5a2b13c16168adcc7fee158cdae6cdae5701eeffcd08b3e54abbed98ca85ecedf39b6ec9386d73d3dfec32bdab54d6b788eeb6f95b9d260b29ee2166704f2078622eb05d1d286e2df5bc830122ec37ae82a712082c3b5c5398b0c15e539c2dff2e194e6b3330c4e6b579e833c747a136e36ef9deecd31079160e18c39adee0f0a1eb8a826b050cc9f86ca690b865078f5d1054f96304a29f85db344ef323b7c276f94e664f1ae3dc515857fe53f39860ad560e22c70ce35c337bc16eb907fc14ff30deb1ec39ced753c4f31f73cdc4c44f094fcc2f7f8ad3c9ec7a8e7999bae7b13f7c3f311e85db4cc170c3baf)
(br 107
(pk 8 15 0x3d3093cda0f41d6fe13113d53ac93166bc9ec253c0193d85e6d7a3a7935e62d271a9ef83d096d1719a3685cfd4f71d7eb8b78bc0c698586be38f5c4fc066231b1dfe0775c4f7181d7b585e03a3d14f57ad40b66a79998ae87a6b53a051d3c827a411ab1d47a08093d6d03027b08bbfcfae2a735b1c9bc8e579b6042dae1f21e713fc731061a3e8b4f5c074abae6656442576b9144f0931cd0f58e7993dfee303afdd81f969989f9a62a7b8803175382e71cd17e6b31a985)
(pk 9 16 0x352713cc50be67d34d9d70d772d0ea61ee53eabec2b076b8de32b1101bee11bc7bb134d69046a4de356d0291c12c2419f47a7b359ee69b475848b284f1e84e27bdee215f66b35e0a4826b4ce1dd733e70d642fb1f8732a9147fa113dee5d86b17c6793c7ed71ea38d6823149c7a539158e356d810f76cb88520e5ae2c7d97dbfc1219a0e2ff549c635657442277fb8a9ceb047dc24ca3d15bec14fb13ca77f879e6539f75333d7819506ff1de29591753b1c09195df2bc12f75a4f8443e1a0f7bb08ca170e546729f3c9d8f5f6f721d8e9caf78f4a741cac6a12b0e4511472838cb29876cd9bc88ebf11539adf6f714f3d088676d6feca82fb27715a179c29daf1fb1dc5f4651eb583b2b09ee2f795e6d4a644d7ce110e5ff3b7d8f43532888444f15b3c8f4ed0727810b)))
(br 82
(br 79
(pk 9 21 0xc324c5dd3d9a31ccac3238d67d2604bc0e9fe5e5baf6c841f9c4ce81c32f1fc3fb691f4b9d4e0ff025e729cdbee73bc62dbce5d7b67ccf460b5e0782ce63915c0814a712eeb15a042fd7e84b4bb189cd9bbfc4df3680317129c6b52a744afbf954a2d0a55b8bab6663bac64dfb39cde6d9bbc2b4a63d2bbad9e0bbadde41c19b9b6412ab7653160ad7ef9bed96d9fcd08cf3e83bedb21077dbdcca3d9f3bef212ad782efaeb8a8226f86f3cf7ca77b825b72bce798d4e5272a25ee0f71812702c59a8b9073e85b3f3431470d6cf1aa3994ae0b75a9d53922b85d8ecd0589cb5af3dc29eddf8391bdb210d8df8eace1ebdcac60c49cf33c60dca4160a7286ccf9f28d460de79f6f05394a791597467d3ce6679ecef35bf86a7d20fd65e69b9e828e0838b89cf32fc712714c439e827b05a398a9d8c5390731e3be4f)
(br 61
(pk 8 13 0x4e2f09d8ad7bbc839ad2413ff8bd25ee2785f2ac83c08270b35860cdeff6cb59964e78caba8136aa61766d63a1e0a98bddde560bd0729e8edf36b5fb34fd0b5e152d6fa53e2c57b80cecedaf3195dbaa5569a665df6cf64cd049956a2b058df1766d7be71a702839382fcf1a6d6359073bdb26ce01bbef7365ee05855eed9df1559764f9f0f662c6e267bac6b67bad0d33cae0fa0d3c6b7581ea09893f5e13cf71593e86a825e6d7181c3)
(br 43
(pk 9 16 0x3277a9d02276bcc119138c754176ffc6ace97102d7b59253e7f6cfda0c13d83bfb5e2734c2713d0f2d904f7f2bc4f5677473bf9a6ff0f58eb0712ecf139a512456568671ceff5674f53849359eb1d19b074711f64f3693fa9ed93055f7f8acbb18b33c99e7ac1e55a0f144d30cc46382b5b679dfe73b4c0821d95e5e64ee624f4d6162abdfea0b5f4f7113b645d94f40b64e744b1d9a086ce0fd92704b07316d09f73ec93b5fbeb41ab5b3d8429dac9233cf47125ce9f6b18958c3ba13d1c679fbe678548902aff5668cec625ceb559a3386b67d3d079508e9e994c55f6160e77bfa4877bdb3cc479b5ebccb4f578a9b3c2b869265738277b5aaeaa6633fbe8683c893afcc2a744e6d233f0df603c6a8bd629e53c915a04ef75995068f410563d6cdd328cdd635e56650f3d81e2b05132bbcb79ca5ef6789cb67cbb2f)
(br 70
(pk 8 16 0x27c1ce3c35fe9ff64758e9cacf0d3ca8c18971593d8e3069319abe2b6160e2a496ec663066ed94a6f210774ce6b3dfb471f293dee611a8a763fda388973ae94ed395d9186fd8ee27b64e8b2ae20b3bb082c558aad9ec347289d13f619eccab1a9cfcf7c79b077f61493ce04ca2729daf07d9adffcc18b0963a47595a7878c6365438db23c7f6c112e1503d12f74cb273cd90ee15359ecfa38c460e41a9d8e27a3831a98c91d67b1d0b6244f18b9dff8e897caf984ab09389fb3be86833cbd0d13b5e7782fcdce2b3a23507866b9d020f0b14e2f07c9fb4671a816058d4cb273c3fb4b7c43e61503d03844346a0f27e1a3d0493329edef0ca1609715b132c9cf53c3314d3288689def13f1d0ca765ee6b564f67cbb)
(pk 8 15 0x3d7f610167f9c56ff4080a162b07471484c6096f95e5aa0f3e4e7bb0715850c8a43756ad7ca641c5d3fbff3c56eb354de174ceeb4a6c735e18d6ef19e6b3d35e6539493e7d1ceb1aa677d82b6325cef70f6b5a27898d29bddde716398c4e651946694da75f3fbe18399fd96ac331cf093e6c1eeb5e62356b579799e0b408ad83b5e0ccd973cf8d5c4ef2731696bf7cf7083f398b071d58e62c353a78c75e66b9d8e20e210b3bc9d5e317f87b4f6c98a17133b67b33e7793b6ad)))))
(pk 8 16 0x29d3c98a53ef989fc6bbca878243d07ba16f827e4ef281115a69abc9c37e412b05738c1825a127b98055389dd1679071906ba27c56d7611de4ba41b39547e4e59d122b27efec81214153bbd3e1520fa5af7bc016fee7c558c18ab00d048973108eb4bec0291d737df387ac1d745ee69059e48ebf954c53c9cec34fe94cd613cf897313e45e6b29cc5de5dabc39d5e4be869e0e6f7dd19b15b39f20e227781461a7923a9f1f8970935e6bf0d262b4f82b659e75c7ff393ebc8545617732ce7312a3512a5a1d3cb9e7649c045fd4e2777e0e0f6d))))))
(br 107
(pk 9 17 0xb734cd2d2f0bace53adce6a798e6b1f57aba17d7b4e0bb5ed3ad6c82d14b541575af634f1f7f8172ba5581809afa6719bdc44ee629891a55158245d4e188bb1c63be852171f5338bf1985c0c169f5315c17ffe28472b818ace78f038403e9e452b5a58260ca606699ffcbf11adf0195e67c71beb63921e50e8dc77d1fb7271ac5b5476ff9bd3e17621378e37c6960ba7d1872c682e6b4fa32c886f63a067482e8989dc6b2be5b3b82be59d3fd7b341ddd4c71986b8d25f2ff5e3470b3427f1e34291986b8d2d97f6f530880c8c3b310d154cee03117d1983b80e367d68221de6f2b80cd73e0551a730308a7d1a17ff19acef8e3589bdf28afe38d2db474846b45f53e0b426633e5effc339ac760c5fe39183a3d22358073e43a7df280f1c3a239c7221641d5b9bf5f020be6f2b91828f4d60e48c159a8ad78a431450ec6b17c0b574b5ed153f102b5dff0fa755371810bb1dbec13685df8c138e027fd3ea18e575530b9f84b468af7c86be40eb058e7f9a0c533ff35aa67e089a3feb50bea9f181d7a9ed9d7)
(br 117
(pk 7 11 0x93fb0aea6af9b4120e2d769eaf87715bef5fcb418d9149ce5dd799b5303195b257c46cd4c593db6455120620e561d5f2addec561952ad969c88ec1bda1fecee5e464225a2da5df617cd12ac74664b297f947b764cba72bba85279f)
(br 162
(pk 9 18 0x51cb2dad6bbe9cb30af4d713ff82de5b16bd0e0a66445707559358f44731a34ee6a888f5ae2a0f68e994fd82da67ff7df2d89f67f8ec238ad0365dc5d9ac1da39ccee3fcf62ad98247741bc9af03a3b9cd19caf9771aa7b0eac58eefb0a232b58b7a6741c653d8a89e82297de70b5a42eba7717e2d190b828175dfb2f1a42fc75ec4936396bada412ac7bc85d12d95a4e110ec7afb190bad0c48818291ea7847b99483b5cd726133dbcec17fb0544d41dee771850de87fb39818b796fd8ed29b1d29a1c068d3b8cdaf6b9f63b4a7260ee9346032ee1bc051933584bfe523346989dfe37d0cb8e2f70b5ff6639d828fa5a41c40d3ca4fa76c52983b6bcc481bc667708efde54610a22535ac2046c66fdd9ed5919a54ee2923ce3e226d42ed25a34ae9697e3a4c23968196a17d78b5af0899bdb25e872d0311fb1a5b2732276c44b4e84e20c418a42f29d0c20fedae7b0fad722768c237d9144e77c734eb5312b800f4fa6a0dae8e3a98e9d9e79f154bac25ed713f1ad72be918a1d6f63a3b8656de62836ba1fef9c2f177649bf1e7c1473989149e67d84e5859d27c11e7f64c48a5ea9b9c14ee0bf476cb150e313e8a3b851c0bcfec97fd81c9)
(pk 9 18 0x5acd61198937b316bf9604e97ce0af8e34beca89994dbaf19d71af3304e931767625a1c77d7b345389dfed7a1ccc633290a8f4233849ea34eecbce04e399bcd70751a12fdc61d4b2dcdfce761572cc437f01a9d498f61cf94ca4aee5a5840d654b5fe25878cf53ae5fca1ea29df5f0205dbb0762d18e520673988508e04c4205cae5b651bbb0315c8c7203d782ce8236c9cf38cd5f0778e41c7a44e9198950547b718cf9e042769d5f34a255f81199a70d4cea6ebcee3e2b0968d7ad92758e9cc8e034329586560e594b4f21f18e468311a530f8cdb3ce1495cca6bcc6324b20cb559365f44e5f6f2530e88538e2ccded9029b7638c7663392ee9d1ddbf1ea38d18e8a8565d80c9bce5b671c498aa32f08f2ac753a455739d37abe4523188514b94cf82d88a1c960b378bd15e5f3878cca6bc88edd6468a9ada379d5f49b7e0ee1c963771adf96cefaf9be046c938bc826df5ed26959c197ccb83d34664e2f16e3b2215ad8bf5fce225a477a7c208a34f53a2b6b84ee735b4b5d95d60ef1aeb3b811f119956e2d10ec84e5b9af5ed38e5bb1c8cd9693be7013692f5ba1ce62277358b7914e8ad95995d1c0cfbdf149)))))))))))

def case_3_0_3_2_1 : List (Nat × Bool) := [(128, false), (129, true), (130, false), (131, false), (135, false), (136, true), (137, true), (138, false), (139, true), (140, false), (141, false), (142, false), (147, false), (148, true), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_2_1_closed :
    ClosedState 279 (0x500b0200000000000000000000000000000000, 0x4000000000000000000000000000000028748d00000000000000000000000000000000) :=
(br 169
(br 96
(br 158
(br 117
(pk 7 16 0xb16cd926adf83cef0dd25ea6421c3cd5299edbf001bd94d648dee80f3b3ba480d8eb7e77b96f783c4935177db19b3deaae3166bd42aeda827b32e3bea55c6e1de0f1bfbcf67a8dc5dcc8f923ecbcc61f991c84923b83d0ec33aaa8dc7d7c89c4eedbc1de8e80c6511b19ceeef6d96c9692077bfb2219ca6b1767c8bb87a5)
(pk 9 20 0x1b844beedb7cc61afa866a3f331b2f24ef0c9d574130a92d9a20d9bb221fcd8be8c5becbd48598ef42bac720cc4abb2f6b6c42465037ccc63a20f3905420c43391ecb7cee943b249b9de1b30312c3d9e904555b3d066333c675768c2bbc63bbdcf30a98e82366338215bc77b23b98c10ca319fe4cb92d9f1a940f9d4d6811dbe9b2926cc095cb63b65ea51c360435fdb7a8cd0672a4b663c9aab358db67c9067144aa3913b36a4b68d2f8370af2ecf10a38a910db6f567c93bc54819977a9b96c77251eb24ef0877a8ee6496fb521f5271aa90771a2768ef78d6c3678bb89d1a521f30150f7ab3d2899792778f5019974a2d0b66c51983cd4efa9007ee62c33bce506742cf21a5df334550ca42eeae3b7d7cedbdcb6228d11aaab510d28b9744b2a3db596795caa1e8792e8598bbe449afe6ad7425a85bc5ddb68cb64bf3214a0cb55c902693a5a49d96ea766860bb8ecbb256a08bdd89e6df5ab8eca50c7b646e2471b0c7c51137125c1badaa4334388986d994c2eef7a53cced97e7))
(br 170
(pk 9 17 0x2be3b4683eb584077d98d9d0cf43717b7e5288ff90bb8b14cdab044650c02fb3b565742f32d61f94a0425787afb09943eaa662b9a211954b4ee35148b55bf715c7c1dbda33238f05da3d192c068d7ba5212684e1088d1d13ed4eb4be44965c069452ad1ed09911849a965cee3508d1da1468d41dffbe63cf71ab2e43766c59806db799882ae265cd41e0d68d214c5b08d41f93b6f747aa820f6d255cb51e107b69f47a4be80fdb38c79df6f3223c2a3fd5d9707a3b6c6fd972593ca3d55c518f30853c8ed1dc51e37dc1e4aac1e3925bcf3ee4a61eb05ef2cc419d87a5219e67f9a83bbff424343eda7c2a8d2583e7c879412588455677a9557da3c51d3bdd32dd7d719895277bed1ed626a4990778e329f0159fa92bb596cc3268622a3cdff265b61b55e281ad4ba3cf94abeae94cb69fa1a6ccc9ba24d0cb4d609c780de6944019cba11dc6bd371032aec31dc97b96b2e0f9ac1379b8be81f067712716fc3382aaaf8d264b65ea5188e35a485dc155a390fbb899e3d0f51c2ee1ef30b63446e78ce790671d2db3c8e51c7a23e90bbb88fa49322d17711b3e77841be8bbb6d9e423d69f33ba581)
(pk 7 15 0x4d91bcc26218ea3a90f0b9c2820601bf4ec76f198c07cabd7d9b208992b78e06a5cb2581dd7dc18f44a0dd8bcd218a9152cbebb7989928b6a095598b9c63ba572c256fd60c97e3d53a7817383b8cd8cabb0b56d9a431e0302a4b73bcc85a112f53368c15776f686ebda7791898c8cb8ae5b60a3c4da486e72d52acbaf68cca903211f5979b3747)))
(br 173
(br 158
(pk 8 17 0x126f70b7b287cc8ecfe328ecfe15dcc3c664b1be769bd9b87822207adfa9de15c946e9fe49eb821f5a8ec5b4911a39c15a95cb7770cdc02eeafd884e31cca63b66dd319fc2be9e0a51e5be3932cd3f81c92ea7464fe3f9ead83918993f9dfbeba5d3d839739bb86d93b160c5dfe3c1db1ec6b62390df1fc909b15a8bb90e3a2471375010dc71a4744f9ec9d5cbb1d6a3f099d879b13ab1c7f0e151b9ad82c5177bb5208da832399374b5183742919b5e28ecb55d1d8eed3479f06c536de62ee868767e5aae8f43d25bdc5dc0bbc6889db2f865c6024842e04f1b5638394944b17ceeec81fe576447991db2bc9962b833a8a586c10eb95608dcec49dc621e49d5c18ed6afa24e48eceac365c5dd8a5)
(pk 9 18 0x29448e31ec35abdc31e0dcdd5e6171b114a3cad46b72f9d5867b57e03c8896fa63d8f1ad63fec20c0792b8896fa6a915f988529bdee22628dc7e1a23d5374255b94367b3ec7dc622b53b4746024cb9cd891eb5619889dc365cc518918a3ba9a5719f6f761b051a19b7aa56a8e73ba6e5aae36392a475d492e852bc9ded63b1132ac7650c3ebb7188e7520d97035f33aaf22371ad71417609e77579d37ec1cbe3e9aeac27b96c776b86fe0226b1495351a778eed4248316cc483323ecb6081a7752c350c24e4dc6c37c6d37156a7dc4b6fcc658f77641e8f88f896cda95cb8da69971f87e5832bd12df39b6797024cb9cd134f0b6c744a308e951fa258ffac6c415fbe37b87e9e7bb34b78323cb66463855ec344b34b58eca8c9bad51c08ee06862ce64233e67067d0e0d1abf66892c58a3bfb61a392673062d8e4aa4b0d5f9a6934858ff433b26cc25f39fe91d8cfee8632e31953b83bc19083e886cd60c6aee822bcd1191dc28bed3e3c0658d5dd3fa6479fbd46a3ef83043f6c33130f04651dea36619892d1fb158c0b27a8e633125582431ffba79b))
(br 117
(br 158
(br 112
(pk 8 13 0x19cfda72c92587792c1e06db13e92f94678e05575f51d9f7792e3463cfb76a189a5bc2381a35758ef5f6c9630e1be437819cc6fed24c5dd89a1ebf7c98b1e7c8d63bd472db924b1bdd43dbd9529ba9a4bba370dc6a4bb161133e064b468de4c9f1cbf44e51a8ddde59b586a7bc55877b48e398dc740910bde2ee1e333bcc71898e8334d9374663e554d75f8ccc46cd37b3527ccc5761ebe3cc7e178d6842f9777cb39fd91be6a3307ade4388ec476d34eb3e679b86e9630d0ccd6759f871b80fdd9d92c8721ec580c9635c99671a6ecd7b643)
(pk 9 16 0x11a6a33c0cd63d3d9de5b25e184c7b218e5caff68ae2ee078992c0f1a84a9d51a1e0dade3b0bbc9630e3710fbf0db3c6e46b7e1cf976514db790e6525be8ccaed638bb796c4380cb76fba5725e1fa8266b61988ec7b27c6fef06e352ccf729a1caacd834a65b1e81ef6f31b8bb86526a639ed862a377fb78d67f1b8aa1bd0fcc92a19d4dfbbc6fb37d06ff2cd7ef4a69c63b0b31d8778e0f6c18d43a878e5ef20cd69f7b0edef067de3b3bf9ab8d637f64d7d4d41a6f3da5a246a258630e76e58dfdd8d52086c5dc3c6e11d1b9941ec7776c517534ed379ac188d8fdf23975358bbe186adf98ea18d4574f86c6f29c796199521cd46e7726eed8f698e1a1771b924cd3acf95f31db03d24ec1b9ded6d90dfa9a468df0d3d46e2ee65f4054d6f319e1a6c19ec273ef50d4ef1ddea2ee11bb213354992c773abd4ed5c0f259f28caf9547764eb3e3706b0e0f2b9e61f62589d7e418d56fd99f2d8dfda4f81ec4968d329244dd93b13f8ea18bbdda9))
(pk 9 15 0x6e8750dc5926c319cd995a71381769afb872dec33d50ec719f1a8fafc93446737fa25367fa733d83bbd453466779080dddc33bdbf75c209d5bf5d32e474e57d9977c660ce2d766f49c91ea1b627b11242357a9663319e5b57e1ac99d5ecc9a3436396e6ffb189d4f51980f4d3470cde9eaf96bf887757984c757b098cdfe4add82632ddb6cd092bac3909536be36d3ec632f309dd0fde5c6892c4f664b424b0f967363a71cb0d4ddac76c31f68d1bc78d64dd9b0376f2351fcb1d929ccb33f0f3358d7e8fb353bcf6fd325a0a91b528f9f7fb5be4760a8d5d37ec9ba35f9de5a57cccca7b11a8ffd3bc67aac9cfe2cc32550d6cfb783dbf0c83dfedf955f4fb6fdb6af245565426193169a0848ee5be9e7b68fa1b1cc4ee839f134469df0c18349be3fb15512130f06ce37cd534266a18be7a6a3c8c9a6b147693ff3bc9ba27cc5d3557da3db66d9e6627d9f134fb4fb6d71c9ba7f2ce9e10b34c405f684859a6257d97db4793e3d24b12d32fa248cbec833d8fb92c4df2cf6c087fd29bec6bb667c6f4d5c36d3cbfd29bee492c051718d2348e4bb7c961e8f4a43d9))
(br 166
(br 168
(pk 8 15 0xef4fabc1454144b145ac7b0d951d917c60664f4ce0c64e0c3e62c519158fcd3588f61ca25a62492da3d8e04311913e31c3156cc3e89f71dc79fbd46a0e8d2eff474481eb44ef6298a688aa390bd45a3dd1ec3b50cdde2cf518c38dead083a6790dab0865a6dd653e4f967986f947a3b182af97bb3c925761be5e57a90c3e683bd56c3679cb18c7c90c7ec4754884e6ae5b838ccfc09f4691d21f91931bd63df1918f9217381fd)
(br 175
(pk 8 16 0x9f8f74e9e497079ab5358b60eec71ea9810c31ea7fc88f0353d86ff358c723945867b8c3477f25ac3afae3c2af18ac7196fcd724815b46b2e8e6e353e457def8389a42618628e2af53961ec7983a4ad51d8c360ebed35eeb521cd15fc7628c8664c0fe9244732eabb3ca6e3509dbf19490dd3efbc1ff435bf5f287499f4e8dea4f91869f43b07fd630fb977b93ec36ec4d27d87fa2a378f3f19ab8d6a1f7fbf238c5457c3f73e91a346a8f1d8477ccf8d48ea40dcb8d766068d7fe8e7d98ef30bb99735becee25361e39ef7b8a9e53efefcad4846411fef42b7a34218f047ff2172e8c7f9976851c47f3e58033fc8a9cd5f628cbcc11f4352c37da3c0ccb9df2a4fb97449ee9f31c658a94476c3fdf93fd9)
(pk 9 17 0x11ffcc73f6f9cdea370dd8631ff5b30f9a60e7afe892a9e5be4e67e0d635f6fdd9620afe7f9b1df23f627eba79b023cc6190886b4afb1092d58e219523b15e9f113456b1f4f4708fafb835481efcb5f1498a5681a18d8af22199595a0a38d58e0c44fbbafb834790dd531a87955dbf427342191e92a97ee6c08afad25147639d31641d9830fad4840663e7b216bb34708e5b289882457d6a9f946a5f606e5c05443475ab5449cc844fb3d8a632541550d12fd1082e7dcf935f08f276385cdfc9af8f815318af9f25c1b1328234551e7d794480ecfb3d86bcb19ced734318f8ebfe62215628f23d65472e47d95a2bbd552fd23dd354b4d618f95f706c73607da8c630188f621223d24248e65cdc24a258ad58c7df5fd018f83feb1abb972d88f251ec4f6638d512478fd7cfcf7258d4b4f601d04c3812c6496f4c572514752b513e651e89d030aa57e54c595f019e592b58f7eec920bd4ae921342323b44b692d347d8a7eb3423e6fbc95db232e3f9f930f5f18deacd7980923b65aace63faf87ec62673fe5e4b12510872dc9af9efcd4bb97692da1c099)))
(br 180
(pk 8 16 0x4a247a53bce63b54bd46a0ed5d8af8d1255d907741f13a474e546f32f24ef25313bb665e4a4cef2dfb9b679aebdc07f60e9adfef52ce49de5b377f0926bfdb54d7c007f6cf0fc9af996108304edbfecd3d9a1263cc863a3a765dc01c381d2ccd476944975193bd1e1f11e576d91dd709b90c01a4dfec3927783561ed91c94b7ee439f33e3d083f73a8d6e888898f548d4b33e4898f9318677d7c77966771d9f8eac33bd8e60f2166f532c20cc86f7359defb4aa95bd5c4aba32c3928e1de83479ad86190e8ccfc6b7a8afcd11961c93bcb6fe6e0873220dff6e49de0c9dcd6356d96d253a3ba927e3c9d18e59997dc7608e5b431fc393e762385f548bb479fcb33ba5d981)
(br 187
(br 155
(pk 8 17 0x27d6f3d4f99e2295d33bd528faf9afdbb2545c6afd8847eca592a1c50daca97dbf48f8b4399ba03e7c8c464f84e7bb2378f0f7a63e0d17d4189add86e29ad39f49cecd38548c9dfed137983b132a43e323bd3a3a347863ed7c8c88610d1d74dc30fcda723bddb63cee362944eb3f6d87d37f3daba33f76c335ed81fdda7c671e3b032f9ba473e33119dd49bb14d3e8f5f29de336793e35318731c4e7697640ccf1ad527d2d9dfc5b1c7513e6555726c32db3c139e8cdbb3e9d5860e8b171e49519b3e7ebe1de6b7fabf3fb1d8c38db0ccd7b272ace31b8d5867a9f1f0fdf91e6fdd94b3a8b33eff0f40d71e351bbf4950726879f324fe3dd0aa3668679b4e877f3abe8f5fad13f559068fe9ed1d63ae39f154eafd07826d2e68be42526b76abb24e7677)
(pk 8 17 0x23a7da276c704fe9d1d1b6c6f9a05974cb68dcb7dc78f72dc38ed2861a3e9ade9d52ec1c761f4644fd0ee38711a975c676940c0ed3ec74690aa83d2d8f9960e77d902684a3133453e0f60e7531b4e23fd3b3f454a3d18fe689be860667a9f8f1f6ecb6118f9f4ec74c2b4b8a18f91e42646643b076ecb53b4a060124d09b7676b50f98cedd9dae34a3a21d81de5496d105f74db7aad1b07212be2d9da55500914e7a1cb6ebf0f47cc9df649c7e7f))
(br 82
(br 158
(pk 8 20 0xc1d8fee1921b0cdd8e83e492cef0c9ac1f6be630ecf0ccd65990c358ccef437640f3bc2d7b06d665d83fb832ecab0d18ee7792fcc235dca92b35ab99febe0ea6b0d435187723a49b2e4bf319532abb1db42e67f57e4215f0c9f3d60e63a4c1d3b08c66759f2b92f3d2a21fe41528333a33b1d3bc978630d83a863b25e556a0e64c96cbec876f766926439e80d58b4677caacb1d2bb7699c963b3bcb321cc58f9d763a9ad6c747a153dc7303950a0c4e7bdc1e378cff0e3932a31b8afd1e46e32a8df2373239bb268ce189950d1e459a1d57733c94a17407c9b5c957cf61f4611aeec989d8b5bad08d9ec884d693718c74947a72ec84c8df46b0c85d6acd6fecb2f3e37a9)
(pk 9 18 0x6144b7d2aa51e15fc762dd1169c30d1bd31ba7f421d955a33ec367cb04b78c271bc8772a3255b3c21e86dd87f8b3bd77df0c11d4cec392779bbf83b61afb4674f8545561531bb3155fb5868d1e4795f210ba559931c658a65459b0d135f1b3655379ae7cb8c651e51b2586afeeecd3d9a25126f74a6e223bc443dfd9de2337a30cf4a77b0c92336fcef110fb0c37d3468f0583ddf987c26462be33e67784cb337cd025fde3d0a31f472ded4682742d9a361f4d83a3d6f195bb0e990a55f9a31d896210f4bb2431f2cf31233ffe18c98625d28d38e6d3d052b42e58b23b8243610d4ab4a3b824762becf1cc91365c3b825598f2d39ad74c41b678f5594a9a3861f5483fb4e13a1871a2766087e6094a35865fc8dd384f4327a68c3165110a507752fb67b0cef13258cfc7446c3a08c189704b987a3cc277b0cc2c33bc8c4c490dc78e563bf91b0cef54abcc56fd97097cc8d8677a3c322c9dec30f9ec8dcc866e308cbba615f6b0d1a3c0f9067392778e71e642364f4c76237dc778f066be1f27c65f327537460682a8cef3111a7c094fbede06b0fdc231df3d1e4fb0d26cf1c918a86b3ee7a3f764b57e1954aca21f58e41ffeccc773afa5d981))
(br 155
(pk 8 17 0x729b9f61be9876622af941e3b0db7eafe1a1f4e5e9825bf1bf987d594724ef174c8647a2268a7d18ec5bcdc2795f378d490caabec6de0dcc8ee633fc431bb64c6bf1a27917d1f9bdc4b31bcd5f10d678971b92c4431ab9d17f974c64a25ac7633c86b0355f79cfa3c3409f3e373b83c0f19a58e9dc63ed19c8e855f4cb92fdc852895cb83d5910be43e15013461f6b7cc925821479345ac04b4f24264c6e92919a2c2f3d909cf8fa9f6eceea4ba3231709f8c3714afcd1191298f4e8cba610843f2444543221981ae53ca7ca3b35a5d98f)
(pk 9 17 0x33fa3b7f8fda3a1f564fcd1042111dbdd3ff210e55a277e11dec534575fe315fe8f4e0b7f63746fb9d332e3961b03cc828dfc05f338d1924cacdcb17c449e7a6cf2b792d1a059abeaa8df2313211c68583c5358cdbeec787b4764b4687cf82fbcc4aa1ad760f0f8422a3b8be3d6bb798ec3efa6f1876671b2e8ea7669ecd076ae1b798314c51dd1dc93760e77a34ba195d93bd19e7c1e378d04375414ceacfb8398a991c832d78a631d8d6318a83c2e3b25b105d2160685c54cbeca34a365791b33e6c84c4b8dcb68e3ce1a621f463e6df6b248cbcf96c3fb3ed188fa2317d95d4ce77524f0f3b8d4bbdcddd34795f0b3fb317fc05561e42faaca7ced184b4a57c65ed2c19ccf347939a504e3d1839a346659a54937cd1f60f0aa31188e487c45f61c6e5dede9ade4b4683e983218f133c681ee0f2d992c2a41e5191a9ff74bb2076f6b2e8c651a1b83dee18cb357c6b07fb49f3b46949e43)))))))))
(br 165
(br 173
(br 114
(pk 9 17 0x1e8336a9e8a42aecf5a7321e994ff9653c59c65b66da7009b51c804da87562cee442596a67e57064ce65d3851484dda9112a75fe14fc37ee3b0293ba4d9a014999567a3e751ec36bdde43eb643798dd5a13b87cda894d84cec6aa2537c54f0b61cea4a4218a953984c4229f944a7309d6462c7b4da4d9a398267353d79d57fa4c28ea760276a3b268c9361974289148756e0341f7c69304336da32cd08995d95f9914db855db89ea9f120172bb0f8f5aa57e64745d7eff0e5aec85b452d3eca307338de42518fc1187c969d578fe81a1363f89bc88c7eb75bcf63381d4d7d14adbd8c2125c693463f0ab7874c83ca42de5eae63f4a01e9373c9db06247f74dc6d2374ec7447c1865469834dedf499b52c3d9f7edea72e5b1ac7a997ae0d53014b2da8b50e8fd85ecc8b56acd2d452da44137edeadbc1fd)
(pk 9 15 0x4f4a34f6a7bfd1f8dc23bd612d126123f7369c284aba8476ada048a5b51bd9478da72a6af2ba1c82469ff57569362514de9ead8122f38a3aa2dda9b619544aa6bccf56dd31528de63f1bb6ceee9b61efeab68c6adad38986c19d56d823998d37aab510de57e4ce754bca90df82760472eec7d53dc7771b9bcc3b12fa59db0414bb6680bba386f877bba84805fd5db4bef33a2d39f96b6ffe0644c4487c761edb6ef72512c2adb3f2d575fe5ab7d15dc20810dab56f214be55d7fcc58f6c21083d10a37b92e6ed47e44936a857ba7bf8d9b821f9a736e29ea3f1159da736909dfefd8dde54176611777db0428ece45b1162b66b3da8b5e2df629cdb306a14d504a1cf4213e9dadb8c0296cf665d52d5aaa6809398b7cd12426a93ee3012890e95c3e0276a39f70a9159daa57e29320776719076a1d9c72295c6b74e0f477f60f74bfaa5ab603eaad8a0bc11aad76c2d1cace4219025675bee3b168c886256a192b86473396cc34d1cd0c661d5a1476b514a536c59ed488b565f1aa96905f6295b1b7aa8766e08fb5ab73bfd6dd9))
(br 117
(pk 9 17 0x32ff47bec47a346ecf5e42efbd50e6ff2bb7dc1d7e1ff48d1cc26fb1ffbf7db6fa91216b990c2bba96b990c262adf02ddfff10dd6341cdd486df7c84c1687b63dadbff28629a151989d489f54cea4792875346bfd37beb7774666e717bd36cd036890ba6db4291bb37ec3d8ed5d1af3711699476da254ca7d0da76f30bbaddff06ef519a7d26fb7d3ed3e6519867eadb1ffb6e1a9abbb6258dbd5097d2ded6da379da572da7ff1fa05dbff5d7c69f398a869a1e9417157fcecc7097fceacd2119af8db2593ffa26bcfe6ec381361f96f782877128c38effa0a961b1aa05dcd6e8edd5aac5376fecfb2aecdda73ec36dbfd8f3f19e4a771f8cfaf872c77d9f4b4567603a57af89754ce3c9ec4fad63b7e468b4290edf6867db3c7d3baf9375581d6285c1b7f4484cdd3ad0a1b96dd9afc668dfd12136d264afb1655c2d7fe6884777de9c3c2bed5db19aba35f2b4e2bb4e5b52ef0bb279bdab380f4fdd6685f6c5736c02b3bc996685e1ebe370db399543c16374add13029de1555cfacd3a21702ed8730b8d61d2d7f64730b8db734a250159e034a7b1bb05e58df6dcdd4864f)
(br 166
(br 170
(pk 9 19 0x1f67eb977dba68f6cc2bf69a9f5aad17eafb16dce2c22179848d5cd0afd696af354eab35f7da8c5a8b8126a8f82dfa29a76cda3a14a7c171195fbde3ccb83b3bd4bf53cad2b82ee5709677448563cef79997b78760ab50a488afb3c2eefb460cdbf1663d52f78d7f4cbfb4610359c8959cef6783fd9887e6d4af85dded5a8e677b0754adfaa00fa61f1595df69f61a2154fce682321c473df207d332e8fb7d0f584f85c2512b3ad1678f23c8edc9f6af1655539a012b4af52236787c7a2d43a7785d430f9aab5c1fafa63dcc1c6a691914ce57e95f963c2346db96ad559f8fe8a48f61482571aa7d52778f6a971ab15136aafb0b57f4fcc8566ce2c8842bee0f9e71ad7face1c6092111bc8ab43cd9c121c6e5cf96cdfe2182484738d6b66ff747e509f5acd0aed45202569b3b565f0bd64ee7b845bf7d95c1dad329ed6e4260cb701123bee4b5a46b72179414883783390d214ab190b857cb4bc60ce42946dc6af68afe9976d)
(br 176
(pk 7 12 0x1b827f5cdf6a90cffd2bfb865fe3fb3f5f7fe967bbada70cceb19b534daa295d0f46667fd631b8646e438896bd7fbc4c1ded5486c15a7198333eeb08e8854ba55e1f70fbd39163bdaba1b2586693ebfd158f)
(pk 9 16 0xb63d534bbcdfe32179ebe98147ffb4daa5ef257cca298f0be68cd153f5735eb0c781ec7f1219b4660438a3198f2f232333bd8388f57c846443eb2bae8bb1e5b394aef8d9a33f2a9c211bae3c8f548a7871acf7acd3de97eb0b8e9e8de6f933845b19ac28e3caef71981093708b075d34cb6d3faa37fbbedfe16709c57dbe5fe6e12b7af323d4bbcfac7d919cd692fbcee87bc7b9646b74e420a0a375da908d31b5a7f72bec1c9550d6a225787f9354d30cb9e43b57ac87fc732d04844de61cb4123da9319bc8662932b4c8808d7c66f29f87eb6ac7e68429f0abde1b44aa421368dab625b4e6df9f70119efbc48dd9b6a69de64787eccd46957aaf5846ef7368c844306f569af9cd891d8dfa4c8a7c4b3d89667d66d218f81fd0af0ace5f21aafdd7d198afeb8f7c6736ecae2d95c8674c148dcbad09ccda36d7cbb5321190afb830a45471a8233a6832a992bb134bb064daba734aa5debe1934d02dfabfd571e0cc79de15e8deb47f4cda4346798e590b3421190a6346e5a8c6b52119668dd1fdaa44fac186ef966b4d327ca353f7422df46bd5b408ed5ed26331506c6f41eb8ffdb7)))
(br 187
(br 170
(br 95
(pk 7 14 0x6d9e0e0aa3b1e65cd33bd52936780b8d3e4332e3c353ea1ba352fb11b4e9f198f6d8b96cd560863d3385cdb2548f0aaa6ab338796ec231989ae2038f08c0ea634110e5a7198543c7b4cf4f955969cddc8212c7a4d8f0eefb1ae0e5b3b)
(br 86
(pk 8 14 0x6796c7a05c254bb4e5c6425b16ceb236db3f77d37eb76a5d9e7d88f5fca34e663d67818665629b5498666bf191b466059a3ac162efb4789a2247cfd0c368b88426d3dac38c299d4b9b5d4d14ddb69c8c65c6a01733e7920f3be4353a27e0350e4cefb25f534663d1ca9ff95b4149f2424ab6ccb8bba5012db4ac29d11acd3d0bbaf54b8ffc09ba7254443a9f1e81d01a7fe56d8a63c282eb5468ac3243b69183d7ffcac2142e05eb8f7d815679dcfbfa9f25ccf1e4342ee1ea5495d86d219aa7df6930ac72e35a852c20a9feb4ad3)
(br 185
(pk 6 10 0xaf998575ab27d11e68abe14293bcf50e60edb1abce3344c1e584d3eb30a5345b360e77bed1fa70a2e438168e9b062cb1c19a560e55255d6d39f)
(br 77
(pk 8 11 0x30743b4e1db8cd11e93ec1da633f558e8b4e1d1cf61fd75983cb45afdaff7668b831aac5a7c6d4bc1cec229315a87cbe29a816157facb534cb5cf059e8664465aad5f52f6a7ea9775b4d273e079181eaa6d6a9aad346953e09ab546c1e3c4b47bcdeffd3b2119e5b6ec4ffca443d2ec336ed9e3d03085a772c6a29a94caed46796b3ec1d2a3c229ffd6988f34445f6fd2681ed508adc568dfb6a02e86db07842d3f5fe0e7629)
(pk 9 17 0x2dedba69f47926b56dfe81e82dd67629baac7d8aa353e460f05b69de02d2ec1c133205aa8d4d2bf0ccaa8f2c1d6a05f387983783360e9f10df6159e698167701a2e3d53f6dc8c26e2323972ec279c66a1553e2af3048ec180e9736956670951e4d15502cb62246fb6dac814174fa3250228dd61d58b3bd3e6432e8c6a5bfe9deda198f557e515495c6417442b2b575cce94e867077298cdbb5647a44afc4828f0162a9052aaa6727cc96a19853ac45a6da1d4a806557da3d1a2ce68b1472951e2351e945f1642676e982fda8f959ce695d347b4f4e0cd1e75b4ca1a37eb075bc9a94dd6640a0bd38c1c2bf51e257eb4db4220a6c388b0f5943468a68cd1e16e30e88d0671ba6b082c143317cda9450c96ebfd3584da250a91b4ff47d850cdac7cf8b5376334796c2c3cb54875abcff44a13ff2a37dfe88601555192c56218ce3da67a30e542f8529f23dfa357e4c22bf347a514317ca9a6bf63b54f309fca04b55be30bb92f0a3a5ce0f201bd1a4691a3d2aa9f27c91b3c2ee2f84f4e764277)))))
(br 188
(pk 8 13 0x185be77050bede0e6d1744cdafb7ab89b7d6335b027b67fdda9007ed7c6734788f6d91f5f01e44dfeb8ce774dc7fa253f75f22cffe8feb7d82e14d50cfad50b3ec6a0b0da34eedbfa0e06e542fed6ab17da6a242eff8f314423daaf8bffebae6557d889fd160cfd3ba359bfe2a85c5d44a56be44d4e3db443aed49ccda5b1a6373b012afad4db4bbdabb122bf85ed66bfd5447b99528f2dfb54b955f629131876c159d8bdc2e5ce67b1e16d1ee6a5d13d321a3)
(pk 8 16 0x6ecd33cdfed76737ba244c3aba2f30990cf30becaabe10a515f7cbcdcdfeea323a20640c45296fcd5f2975e44d67897c66e1ab83fb82512fb1cde6479dbfd12099334c8f18d1af939bcc84f7093bfe8fff6954ea6d10c04dc4430a52615379e9c4e6c74b0f42e9fa9c78218e323dfe21af5d447bfd950b8868d8fed00a8f6afb5f1f10bc49b8330da7c451ed3b9954c6df710732131e9dbe09716988f7fb0769c9fee68306f711eeaf752eddf5807bbbc5f77b51ee6f34a3247bdaca8ff7524c06daf6b9a24aac2f3a9678f4d307e1dee8f52e47b68c8991e0332edb799c7a643461257c76116981d61fe585f1a246e76d50b009f731bfdf223dd6cf324a3721cd36d2173334f7215ae9dc4effa2b81)))
(br 103
(br 222
(pk 8 15 0x9d48c1c866efb0153b8d76df68d0187fad1e05e3df67fa86d50b9de430d84c5dc7b6cef54826218bbecae3e47bec26b57f9d44785cabf29976d95dccee8c4a02cef1aa28895f6ff210fa5bda1b84c3b573dc76a9195d61f1335db3ae3cfc07ad82b990d53edb83865eeb7b605dc7ed9ace9d6f96a3959df2736db4e2fee7ca3e4523f32ff025f2d98847e6fb66ca72019187442f88fca3569c536a774a3afdcda1cc77628a5128c0e6654b8a567087aafff73ac1cb60c7a2c96cd0908a49510ceff2c7ec80d44cc6736c9b06055ee2621b655c267f70787f57af6f073e51eee7eab6699b646b3842e61ffc8391085dcc861970908cc87e72e6f96f8466af9398beca529e0febe19745b3873547eb553dbb0d51ccf524f)
(br 215
(pk 9 16 0xf71cc263984d4180d8f7988677aa41cdd5f20bbcd28c849bbef09b6a907357a0b3c2aaf830e0eafb6437da1c3d1e6d026730cabec607dcd6a431ea9476e2523133abd4a7459759287a3c076a5e68e338ae32c7a7ccbabe21ebed57169fa97d8f9339aa3559d5d3a35766732a9193391824cf2da9d4b15580bbcadba5d5f3356a4362c6d8b9cc5dd28e6cd0bb086565f75ea8669f5a84dd66a940d09bac3bf283273a70b8a63fdc7603eb3f5a7cda9ddb0179e17711b34c25575f799eeb579b3444064cec3b74b86dcd0be39610bbad5e642940868c94842e337b87da77d8cd5aa592bedd63356a42b3fca1ce9c531e2586ac257afb541ede599d3e3c69bd274ba9f5277d903a8cf57ec511952f33ab8053aaae3b99faf6f072be46d51084a2afc2ee6cd0be8921b4d7c82ecd2b8e4b52179866ccfaab5a5c1a8b926e6cdafeca5033ab33a1c5abb06bce280b03bcbe1f35db170ec661535472b39e3015475f058174f0e87c36f571455cb52bfcbb3524f)
(pk 8 13 0x1fe218481dc6ffe8edd4f69dbe25549d604fdd5d6e25549aed9121f0abad6f1e23c5443cb3f042aa1321254a2ff2fc2eb3b34d7e02ecd2fffcd7ea78f70fe684cd17f90ea88f6d23cf42ff28f95c764a218f7dbacae4a21eced5cd6ab3306a699de3b478bb5fd7c8d1d8d5a7668291f884b6108d5fa295a7331f2eaa9769cdad7f6bb204c60e2a43b6e59ee548ec4cdb25218b8cd4489adcebbe2a85d9a0d45de6214a6a8d7e1305e1ebf53b24f)))
(pk 9 18 0xc2260cdf689d4ba604d1f54c669f46df118f7ddbb4ef70ec8f74d5277448e5ee262935fbe56766855224633d542e95525bc5532e775aace170f889d935aa10f594fd4bed9e2269817876a9a694112314a670fc799ec8f36f8659ad55aeca51676861c642ab78abb6f33ac269db6f64eb524f00a4435f3ff351226f333428e9aeda3c5c86376fdb8ebfaf81521253e85d9a8cef0e5e6816a85c7c1522b8411114b340278a5b149dc197e52f537ded4c53e7dde6b3b344a1f7d83a8f07d6f5423a9679b5f62a8863c8f31daa5574cd3f7234b5f1aa26ff4f8c714929afde76b0266043316aab3be43bb96b38d42ef73904c4604130bda937647bb7c7b9989af33947647b29409ec8cae9d4435b3ac6415013afc39ecb666230f93764eabb524f0867d5d098881dcfadbfffa370ea76133fd8ef709ea897ded72c26dbba7e307b8c94ae05c44daff4ab380c3e7626f1379bfc75fb8fcaa1f6d8beaec8654862e3f2e3250abb2133b3916fb2f736d4f7bbe4aa2e6309ea9eeb72a4b626b8ee93c3f7f813391d4211ba57fced3f0217b3))))))
(br 153
(br 162
(br 182
(pk 9 21 0x2eb9df6c3c16fc3ec1d84699bcc15573c9f503109c905cdee7118de2eb9cee060fec266255baaf82b9e48891ddb11a0b4507545bb826185db7cfd3045e70505b3d6c87286c3260b241ab97ce456ed858e74497d120903099842c907a65e7086b8b9d0eb1c26b60bf5468166fc2bec68754679cf50c6ee930853579e482ed383ed9ae5b678717f22fc4c5da3405eefd9ad1a1f1167825a7470330db32d86285d1437865bba161d5770c4bb548d1ddaad3ac73448e0a48a12d3e2845e2cfa5eb6dcb65c879fa7ee3dc267ba37a776d26b60323997308278414e93a0ae78de00d15cfea932381404e28873d21e767b2f245b11bdd109818b6314aa1772f2587756a8d69d1cd3ad465aa09025f6d3e28227365c879fa68c27c66861709b0f083b99dea93e7358932b81b0c6b34fabfd23cc8a933b9cf9ee80984b9da57462a2852f939daf3a21437b9fb865acfece7c35b1aa93e702c26031cb862fece74344bd47c6f501eed86e1ddc11a4c52ddd3982fdc11f0cfb146a32576382c17ef0737)
(pk 8 15 0x2338ac9d4abeb786c4452e14eac305817316a82fa604dae5b15a9354371e8e8da46931f702ade7d6386426d5d31ec30ca4c16f76989186f7927b25b0754a3cd566217320b61b57b498996b82c2f751cdca91837b8cc44071f38c55616d0d6f19b4843647e855ee9925261b110532ed7618ba1f4a85f1162b4f1f1a492d8b166bc36a82ab7d31d87dbd0bb5457e03c9f5f19aeec7d5d89b23af63cd780d0587cb77a034a25a98d7a1f2bf175398b66b018bd62b53ac7926cb95db42518617984a2519974e924b60d56f60a12471b0fae38f322bc4bd76f306f087525528b17599ad438939dd37e7))
(br 166
(br 176
(pk 8 15 0x17467960b1a8925b24b5d1acb9e57132233b42f297bd1297c4b239978dba33372de728d4ae16f4763fb7127c5bcaf74dbf62b3ce3228846323ca6352d5b70d2c2ba5bec17737468e6e591ccb4fcee0c7aac95c1d49498cfd98a885f6dbeffa49037e592f15adf2054ec396ea4f7047dc96daf68c4b5ed629c0d44e9c281b86fb3e8e3258cb1c1f328425bce176ba7eea82c7366db8699fdcfb7b896f7ba3dbf64b7bb68cfe8a8dc2a6da87c44ad1bb352896eef18f)
(br 116
(pk 9 15 0x1491c72f1ef8caf7985e5dd8ed579b89939a36195cfb39be51ac30c50a2a0a576471085dca71f742d42e2ac74affb6fbe51ac3043756a8d116fbd63db40ab17d80d9f48b7e929f8f463118d6eb3da825c4e6644dec554b1a3bd5126298a4aefc6a42c5c74e19b0c62e7a3dea8d2bb10136769c42ca354c45c4211c874e1167b0ed77637ec4b704885a72d8f61b4db46ef0d2669873c130cd357ed830971ea94693e69b5f0d3c82d4744b1e3a1cd863b8f5839086dea5bef7734223d2db5df67b01bc5f779a341d9ecae936f1ec163d5bfb3ddea169dc3697863ec5464f2bd51a46f18fba23c843ec3767e58ec8c3b46c7b13d831fdaa586570da351eee9c3dad4c7dc765b95ef77c61162e5da69ea464b3dbcc87ec23b34775ab7d2c3bb35ee1c67b8d1eff282d9beb862cef52284bedbe7da35eb6f1edbce05bc4e71e8d86fb7b8b77344bddf2b7825e6fb323e4b7343148734b4af623b3de9c4987a664a3c76c35641b30d5fcf8e6fb2debdd81)
(pk 8 16 0x49be31915eb52acfa9bc44858f1e1a6dd19316363a3fa62b87d24116e96817fa6958c18b45f955e9c863c31636382ee718f4f868fe9e68a5f0d6845d5a9cfa650d8e956cac7ca23dac5a69ac63d670d8e04115ccc617f6bdc642296fa98e5a679c08bc73467db02a5c25ef10e7302af2852c58b24b60ad4b8c819c3ee20c4c8fad4b6f035e50542bc5c459a3e2b2d56c52710cad73457b34e6e271629957f33c788f62ad315a8479231cd64769a29718f3262bdf77a76e8c23df1a35c6dde60c3f57109cd2380df7ed46e71cd6ae7127767b0fb584765c07f6027d406737138e6a040371b723c7991eec3cd690af22909ca65de657c2361819972d216cce5cd186062bdca50d97814718b24f61f16fd96c5b2bf0cfb2dc7dbdd37)))
(br 168
(br 116
(pk 8 14 0x473df1a350a8f41099567dcd31d915642ef7468cd860cfee7e3c2de7eac974da8d67fb0cdfb6bb3c87dc0f0faf936cfb3c7be7d5930889fdf42e8fedeeb55326052fa1715c8e93abb1ddf20d163593090fb8177b0778d23699ea59fd85ad98ba7f0c2c47b0d8a950b8157ae1bde93492bb12ce453f98c59c8ff623c7e2b8a62cec1db5cb6c5f8deec3085cbb69157195c17f6c5311d91b9e5860842a63fb0ecb68d1a7747bbce073cddf92befdab39b4b795c6a33c306293e5a38ec5bf15b4f6159628e1b1d9ec7b66b6e1c6852e7ef6338fc1)
(pk 9 17 0x57ecd890982d845a5b4917e7d6bf2c0a9ae7cb66f9dc821542ac2560be5527c632bcd132bf0ab74d7e72d6b1849775b28b0d1ddce3eccb7e68b831c82fcfa5b62d86bef34bc96f390c78633ca03cd359cbc09cb88427ce10eaf7d8cf9f0ce76fd6c2a5e57d90c7f4d18754910b59bed8625c628b312e2ee26b4089f626b628856fb40c15e4b886ce1f2af2ab1ad6f61988bb885cfdc3944b8f8dca86abd1a168abdd6f20f0822ab210145519d9a25d0d7bc744ee2ee8c7d92a76ce2f455676b86c164ae601db7b7e9d923df9d865ab60b2de9518df116487c228198a2ebd20f3502143234a06e5b0c50c72cd03077056fb4c530c76df11130bb90ed73590d34df6c1f961be272494164bd9cd7d48e187ead74e86f967a95e1b036e30e9bdbf12f6746819ce325760b45cd78693314361792c4731935b7ed72d8ffb85bce31092bb02f86026078aa5d7a1792c435ca258b35e182cb63e0b45f0c8ed347d37f1d11b37b4d445860b766216289187aec6acf377dc4bb686303cc2140cec443cba9054618503e5b19e1ad68512116ba7c3e44b08521f78f3f))
(pk 6 9 0x4c8ee9a2c70eb6e563f8950d88a32de22c3370334daa8abc87661a3d5f3e3f63d86d10983b9f5671d685a849be9))))
(br 151
(br 158
(br 175
(pk 9 15 0x3703bcfc68dd1232b642bee0cad6ddeb9896c768d287c15fae39f22bac3e0541f3e4a42d6af95f108773e87d1e4960f57e9fb35212f584c572aac2ec587929f49758dc65daec1e424b63a12c3cca6ca31be55287c49b7d8ed63355f2fc66b1d6b3eacf1662b2afbb3528e061dc6e0acfb80ce59df91b33be6df017eb15233e75d8628363e551c0b9d7ad152820d6f8a62c71c8f4eb2bf4722b58dd98d2e3d53d8e53d4bb2ac71c80f2df47d9a90b015e5d62f6cd6f74f877ea3282c232157ce543cf9b88933392c20cd7f2b525820b7c7a57dae62b57dd94a1971e86df3ee2591a823dd95b16ef8d43a5d8e14146fadb210d6b765d895f18af6b67bed75abeecd4959b616ea1d7ccadfdb2384a9232ae7d4fa4d88a84a51d3b3e4c41354b6f4d0b2de6bf63b839f750f6eed8be4c34571372cca63b6a9930e37f0e3920c0df0d937a9f524af430f6c38ae48dd3e0b1afdbf93627b2c58f58f29f45d7f8a6202f158e571a9c9ef31e7dea6595ac1967c86818afb7dd7f3e393ccee35ae6291a57c1fbe83143afa6f0e77e4ed89a1354f106268833b0a8582b9efafcca626b0aa0d8f3e27c576e396531dc9a9d9c1)
(pk 9 18 0x12fcaa97a9b27f10a9e3fc51d84a13df0064b233a98a554f1450d5462be5695be220bb2a78dd1c057adea62f6c923997189ded098c7e67a7ca9a77b2a2b14b99f6762ecce606746fd090d2aa41ec900da159caa2323cad5f4ac16a467c92319b1cdf7cb3c8f662bf3aa1b7ce614af82ff660b4b9bef9655f2064b231ca676b90f4255474bb2490c765c869553c735820b12c3e3668e526336aa52184d1552623bd5262df8e42782099f67b64759c0694b793387191d2b1167db1316709bfbacc44ab61a6ccd6862495592c9290465bb19cced7d093e9564b15bbd290f7c62f909d3c27e9792028ae8621d3e4ba78e456b5463f0a7b9c65f82088e2068250d1fad7aea5820282f7daa8d106b53666bce3041ad6cf9eacabecacc594b8adbb1a8f9a5dcbbdadf1cb3c904cc2d6a3666af9238537c69a838dc17441edc6a5da1158d44f2148d1583f064a5d917188ed2415908242623b2a1b667f4982c64e63f81))
(br 162
(br 170
(pk 8 18 0x20f0ae31a2b8c5d5f11bd646ade8ffc3b90f5f3bb7e651da4c3e6ffdee88817fbff71867d06c5d38186a907d6d3cabd26123ad42a8251e566181a8e091f68cbf7c87c104285d31d3cf92f0459d84f93123170a3fd6afe170fe9083bb83b62a87d0b85ad7664782f92c551c5d853457e7fb0ad5f4d70a91a1a8e0a1ed23e87c75c90f851f4537045d96ba4d4d991cc7608284798b490f8baa8471564983c8b884ae05c34b84fe558ea391e0f4797fb6f06e9dea4fb1528d4cfd6572da3120a350fd65b6bfb81b3e2f9677108255f37ef35d04abf92222be13870250e15f71a109799dc47ac0c2379727046bd3)
(pk 8 17 0xfaa901a7dae77a48883afbbe35c6a5d1e328a1068a9f3bc2e3119bc9fe0a62fb3a6f034960bf7018b32d73442e65fec160bf19f68f6fd3e77b5c76c70505914746d228614d50e33132fa41607532e266207952e32f37c68a04dd4651e62ffd21254989952be3c3ec5f4185d528d0559daa0bf8c44c35a446fc623bf4907864facbfba39b82a610a0b137dd11a60da51bd8469bac337c93bcd4ff051a10981a74164b5fdc44077dc35115c59a9958ed09184fdc0caa3dc3e2e16482c3a976d3bef07d45b65c131ee1d679f6733de67033fd9e16487f8586f2bd3a47697d8140582ff8bd0a6686739aefbbd56c0276f106fbf67318b5dd1bfd566b36c2c7b6296cd78ffef5c1377f))
(br 168
(br 170
(br 177
(pk 8 21 0xc4b3a3798ad1688c1df66068d68b5d1c1dcb554e6e5c462d611c908b438eb28e2a238152bec0bf62d8b61977176952ad86b42e983caadf659c75a4955b5c7e0f4a15f4f3cfb84196fdce719ee0f1768dcf22d17d282b57e553acb64685f78f3b8468ed8a8f260b85fefc8061f63ca39681068e77058a3b1bc3c0dae11cd1628be8d281998a385e4c1dd1be42ff73c23b67ee17c2b2cec2c53b8c0de23b5c9741bc5968b67ef1e358d48f53a43b310c5b965b6b875f98c69dd520bff78ac3d2ba68f11a8f395c6194ac777648cf313f86287933a5ebf3ff2fbe58dfdc1)
(pk 9 17 0x663b6ec722e36ec732613176f77c68f6b0e47e21b52a8f9d21537de745a47247688b5bfe0d6b845a133287265c16bbacf60f51df2d9b05cb98c93098ae3ddad6e98a12becc5fb9ed2d1014fcb4998e41f88a57ee7f0603bf66775a6602082314a51fbf56e788fa6d5824f95c3e376a088165327a6bca5718bf0fa4cfabf62fc94375f954a9ad085f9cb7c2aabf0783745a094e4da2c55a10a38e5577f2479de4a2ce9c283188aa1315168e7e42b05cf1de0f059078212882df617e403cf6961f94797d9defd74da447a82e9fcbf70379f2d3c58079f1bc6ccb473f229f73e47a1afd0d12ea187ce9a2fcab2eeb40ee17665ad3678f0f4b7a63e0e7056a54e90550a45fb1651150792b14466b55a69052de5cfc1a907b31e875e9bf2e5c7a132ab08e543678516772fa6e9143b8cfe099ce0c917))
(pk 9 18 0x2b3f743227ce6ea22423b67ad1cc89037f806a08ad6b5272e1c6687fd6a0aac0cac777d8f45f9158a1edde0dfe94260ef43448718632d7f99654964e3c252dbad37e7974ff7db96a975b58e5252daa68267a68d1c3ddf7d6223b1906a77bdc660b931db14856a24930556d76cf341f71f53e32067fd48ef018b4689080c779a2c5e0c546884ce898cb4fa9f3d23cc44315bfc7fa517b92e633a63695168158bfe2dc342882d933198bfc0f20501911c1c088586aad04ca307cf5fbbec2dfe98b655ae688c8f9253a182ac72b3b45316c51437c6395d3ec4d54a3eacd3e42664ff51da7081459f485c8e492704b416075fc8f51d3af7d65eb2087725c08f9e48e95585a8f4110bd40c32e2e0f21c6745ea8c2bfd4c1479498e3411f52526f75781f73e82d9b2fefd9c0c5a451ea3354a1f73c46f73adcb1d98a34c51961aacffa3c9bd4174f91cfa7b95961a4b855ed7bce7f2163ff9673c1fd7f0acfb8547bbff08292e8931441be7fd6a67f067caf3591c1a0d8a3294d9feffa1f077fa55252412f187d4a38c53afd73112c6151084384258910b496893054744be5a70fb864762535aacc983d9dd25bf0ddbdbbc1fd8f3f))
(br 156
(pk 9 20 0x319a14778f16b2e0b1aa034517e5a15c159e061172ad29f67a527e3daf9a117c60cc795cfa8901e92d11fa4b734d25b0212c1370cf255821503234e8a34a79857e93176934e6b088818925b05a28e88cad466efe34c92542166b6689389e515fb4795551823e84aa77077df234b1ad3e550fe97b7ac0bc92d82b39b0649de810e724b68fdac25a029874c96b96cefeb0293a3b1eb4c93bdae34d312dffe096bfed867ad333582b1dae31d7bdf42e9d0b15c35ef81a36492c0ce4cafd9aafb7d8fbb1e818851def25a860aaf34534faaf98eaa11f1ee35a2384b8adb65bff25e087857d1c5d9fcaadc51a238d51be68c0ae1524d6c7d72d0d39a811cf0b1f5cb40be9b33ae3c0347188edf47823a8e2ec05afc7eedef1fc5d9e9558471763068f34be776f78f4aacd26b159f2175c0b85162c1e156ec9e7e5ff81bc39e2cfb33e79f74a3adf63ecccd697dc7d8552a3118d09adffee306f691f5ace8f04bba79f9eb30d46940c4667bec23f6be40c77eb0cf35c9beab20ebdd2ad0d09570822ab1dfdc46552496ffd842e5b410dbcd35be8e42e7a2359cb42e0b91b5dbfeb71252be79588d2bbec779383d3d9)
(pk 9 20 0x3d671e854967f7c8425f44d7e779d42c157c9582bff6b559a2895d3fb58ed3efd0dc768f3e4ea7f799dc262bc70d6f93aa28bf09bbd683f849be916e1e896bfe77567313fb971c90f36a2414a0be4725be585273e391719fd6a394afdcf2d457ed67c7276b4470a6bdd687c47ba233d488bedd36d842941d87d695f03785343ed24b7c820847b7257b8d4972b1d31147a39a5f223ee7f23c7c0c3451df22ab49fdf2b44a7fb557c239afe6e9df1c2b12ace392ae93f88dcb07bdc2111bddf3b32b12f98e93fda847ecdcbadcac00acf87d496df6e9abff963ad51ee9d6ba0e5ed0a45f235cb09f38d74d5126b22accbee0c7ef357cabd6390aa39cf4a23dd212d4d157c7267abef9f6b4bcceb1da7cd239a934a557d5457d1eeba27f383c2b5063ebdc552becfd564b24211f8587b51bdcc2d105be88d597db6dd347b5aead11b5c09055674b551f4d6d79335d8ac7af9ee49654c6ec785655019d65b4618b5f7b819564f4c57e553a23e83dbbafb1c963cc068ce4b0aa3109566aab075528f639df2a951c1ad07a686bf754b96c75547e9ffd9)))))
(br 173
(br 158
(br 112
(pk 9 20 0x19abf0e7e3d543839bd59dab6a3991bb774736f85e85396fad7832f5be41a1d9abb9501574e444d1439f56adf1771de89171f076aa19955a9fc5e9fd945df548308b2665041ecf4d23a27cd6b75af14f36f8ecb6f722876099e1d970a3b1c68c0bba5f20e24d51face1952a3992aafd55659c8b2e64c12d8e647323b1a691cb6470e329289f3ba085aa140f18217e341d22b7c142d24baca82f827602f8b1de6f7063060f3b6295c15243b15a264c5de1cb78e6bad5320b21c7b83c6eb50e8d5c42a35aa960e68e4c3dd952c28ee8d1770722f8ce0b598e25ade930b0eeb7b0d21a354649c915b8d88109f997752d4474690dc62e3306f73df42cd6f91aabb0519885bef73f3dc6623977421d65c03a8ecb8fd3a17dbe7a18d7a8e9d2d45f6f8af0625854358dd8f5acca50e3bb7dc68684b79dd1e6df4b63a77dc7c583b0a5aa228dee22bcc421531a352d97ca80646db35655818357ecd19a34eb2ebd0842a22b1cc621e2c63886f5aa3739b2e962589603d51139bbc5df0c2585ded4148ec830b9c9cc60695d262d9cdc48365ccbcc0cf9909cd8eb57100f27374891aa656a12df3988ef30e46425b34ab5ae385aa38d6e8885f39908128918e136bc6e3d9)
(br 175
(pk 8 14 0x1ae3d018869cc6a1b571d87af353f0c1b3987c77ea870e68c2be9e3236cb899cc1b64cac746a07e4264e63e86c3328a1d3b6f1a9f43729f2fee39637f779818ad9bb61ea96a7872473d65f1bb1f618d369e2b4985b110ec426b51c9dad88d01b370cb61316c9661dc62bc1a83c6e7660c67e30ae87b792cb65db37d434d62578dc3966bcf0db3f184f6f04d97aa1c6e136b8f56385b0d493d8d7aecdc51e6c58a1f95ff1855b21366ed8642bc658c38e4f31cb1dc427b2b55ba9)
(pk 8 15 0x1aa59b8af0c0e70c26cddbc117b0e13a909786133cc871da5b6c2bc83620de1ad69eb665c1715c4d058aa2466be89d4a318613370f694f0c2609fb8bb5b0a8e30e0bb9d113a99d36d0e6aa8665cfa87920ab53bd822bd0ed9acee246d9ace357163abf9212baa5b4389ab3d4a2582c46ad49cde6c10b554d4616d251989be23b6f3a19ab8a2fa00abe5c3c43b6f33f130b7aa62b8c03ece7379b14582fa03e77eab0425e673b8f6c03c3eb752cbec993dc1773919438725b43ad4ef358aab319de26646aa1f0c77fb8ed6a234f30d8a0582786eb83b60f8e4d3c723d8bbfbb047796c4c761db04756a9cba6f5a8d85bf72365e9e26792033bc3e2ef866e2df866b0cb156f00de80d53c0a6b0dade8d177d529ef31084c656c1615c73866bc1f57f)))
(br 162
(br 170
(pk 6 16 0x1556b5f72bf7c629d50b8b8c9d32eb8c2f8a52ad43437881a6523d5c657e292169d50c4cbace2925f79f123990d9acec51283d3869d5fad4f0358a8e7f0fb87036d90edbd98c4a9acae2f9dd)
(br 182
(pk 9 16 0xf51f67d9adaaf8c3660dfe21fedff26cbbd649de30db6629f5fee71bc4387fedfe5b11018062386e502277467c323a35fe39c965fa61f4cbb49769bd260d82b5d2629a1f5a9ded636f044418a278d1995bfb3058a57e2bf7c7c587c2bcc18094bf378d8891a1f2d860f6c4597c3371ea1626f1b499bb6c255c585d755fa4deb245c66eef112eaf2b535debfe1f116d8db30787d335095375a864147d0a47a0bef0582afb35465bb3d03e2af662986b55f60b1bc0a0b65e776c7d83a57a747a36d970d84d0ceba08b8aaf7337089ed1586c745db6c2aec19944e84854e632290eb1fd56cd60f845bd23a74293b84d60d8ddf61f36c9d01bc8acb8019155f8ad2ff25c629bbd45df54639cd5e10a2dd9232e1b0ba956ddc61b366956bc87c2ecbe18925b01f2faabdd09d411d08bb91c0a4eb6a418497a030be9f14316d6f4e6d5ff02923a30ef574e7719144a2dbabb314e6db46fb8f8b1f6959a37be9748a8d1120cdb46d59b2e43d3f7)
(br 104
(pk 8 17 0x778bb0d87d52138dccaf01b975a91ec55abcd878a21ce3d8ab554b8bccefb8cf765c69ab677b145b490db17dcd5f8d1d128c3bf59bdc8f4deff10665fdd6a133a2f5a4c4362f836b6944d63d1120d7ad7f75a9ec3e77aa58224b10fb5cef5aaa5ac16f1c8c3e36bd3ec7848cb82ad43e32ec51cc8f75b3c0d10b14e0c963bb4d6ab1979abf314fab8c60b1d5ed28f1bf8c5b4a22d48319238d836dbb8c07c93d87daecbeb38939dd)
(pk 9 19 0x5b01a3582a3a42313582d4888633796d8aff188d6d7bb264998e2a4990eb7d59889dcaf198155f94dbcf287c32b6f3baf2325b956869ee2c86222930f8ecd7a79773ab42315a9d5aaba777d04babb631a9a1169f7d13b95e438fa2bcad4ea3218b25a542ed563e846e3c11b5095664846ce4889dd06498890d35861b0feee5f7c61b931a310f8626437bc6d535415358f70c4422a98f3b869ef436176206c3eb7761eaefa624e1c3b8c8c70db42af87922ec3b14668de988b2e052b8d13aab52e3615ac78ff17daa15f8287dfe778bee2f76adc665db6c4c3548b7a1c7a951663ca916d8a99e3c629d9b7862da673ec7abf306ff2559de65cfa3e82c156c5ff378063b95cef0f82b5c3b828e6bda0c7bd4bb01c683ff1919762deb6c455e95ee6b5f77516c1603358452bde622e7b639b975a9ee7dbd8f1cd7a9379b2eda12f7a3))))
(br 166
(br 154
(pk 8 15 0x4935bfd182a4b196841289124c855b30f6d42480c452a98b10ad6cfefb208514643212ff25b976ca251c791c0ce5476c11aa256eb5d965cf70596ba226c6e096dae221ae47634449e45dcff72ed94b0f42bf0df63b10a581bfb7b838dee2ec8c7d9cc19189630d2d5c4756e8f1123c25fb8eecd60e1a4d9de50471fa5b4f865aff86bb471dd2dcbb387c633247ac74778d25812452ead433b38d3f44f2ee50fb471ab976f8c3d991cfdb2963d04b221b3f5bbedb31e478c447b5220b3d9de18e42474b5b462a6aad4e5be317622352116cae0482d945db59fb82eee0c6582fbcd03d5b1afb8b78d4d9b1eacf1528c691c9f5fd)
(br 168
(pk 7 13 0x62b18b2217bc7bec2db83191506cc854b58ceef755d8e0f3411514115ca90c7832c5316301bffa68df1acef51a8ff618474c18631de08f5cb1aa9085823d98a4c94e35528fcb1ec8ef721cf492f73e96a24cbfc3b1774662a6718deab392a5a92640cc55ee8d7a8f61cf6d7e0c49c68ccf6d7c18ffd)
(br 189
(pk 8 17 0x1156d8243be52d59ff45b16cf52dd5983afd2e34985c7bb448ad5c2df06a1c38764abf0dc149277828be6b54b0492a0a413e8fd856c9a1b8fc43fdb35ebfa3edea7dfd1af4c8b118817d2d2880cb5e66e30a5f2d46050dd896a38b4fffc1245fe5b66893f15f98913ca956ebf7114b4d6683187437aad9b08496971912c56a5a8e8d672dc8e238fdc681a0fd2f8aad6e795675bc8f19c22a55968632ef12471fada488c2874dc3347e7d62b53d911ed775c6203a7d630f24b7f63cd544919672ab6396779a1a6a9dc7ed9d2891cbb8f6e4901d17f5445e66abf4ef0fd9f882579762c2f72da512d23ace254b6a9a714a2b38955a2909d9)
(pk 8 14 0x25c790a242bf8302a3d66f06d9c781da3d251e6e30316c78357ecd474621d3791f04afc0fc8f8e6bf57e54d17723cfb66b5c5dbd70449b351c5df4d3ed1ecd438f58f2ef83fd04294462c36300ccbb34dd1c6a7c6730858a891bc79f98ab6571d857925db35afc1b0c47258f6c38fc13ecaed75bcd773177fd450afca9d347258731dd2552424b713721ce608e57c695e1ce78210efb4ab148a42734a22effa0b8d1c871767cc0b6e9ba3ee6b3d2a6b342ec475b54bf59a2398d9b1e52c79b648ef523176f76bfe86cd6a9177b5))))
(br 170
(br 116
(pk 8 13 0x37c32b5f9767414982cf7dc764609478760252d24e6895b8545dd8812cd5b8b8fbb39cdfe1530dae073d4d4b7d9288f5cba346abf076b4f6b739914705b7199629cc262d97d8a86f1dacfabfe3c0d195bbe312ac51ffeecbe7739210327a6294d398bcb272a1c8c91a3d1a6cc64d1ddbec04b66b3a5a4b8b6204b7d2ac25a6766b97c3194ad9e81c62b1f6a3fdaefb7d06b1afb927629)
(br 132
(pk 7 12 0xf618650f25ae3b110523fc38cc3d4b1dad9fedff94ca416950787603c92cafdfe425d1f19c8c90e0b97df66bdc1232ff0cdd34cbfc7619dfd55d93b619441eaa1c0ac4cb15268c05b0d3b338ad263e897497bcd42134958d4fb0ac16b635c732b7462db495a8b5311ead0ba48599fdc196a8e51c01bcb48344a38ec5dce642b51064ce6b1a9cad4251a5)
(br 112
(pk 8 15 0x72ef8cc5b3e93df4e66a491c06721608b58707b67f74791e9c13120970aa3823d9c2e108f412f942eb42b1c5734b7dfe732e332476512f8551bbbd50e61747bbee2ce34e7ab42e92158e638cae32385d8e91ef8dbe3254d2d0b8508d8af7a5f0ba3777aa085aa8f74ef952256723b3487932953fa86c11afd695c2e73390fa6a5b23238e5a6a867634d0e90635f842cd191ab295f9c8edb36fea9aa112b5cbc37849bfa7b51486a991c84b42156cc32d3bfcb381c6954b08e95da7155bdfbb0afb9676391d74e66cc5469dad1a5b47b7c47398261e77677ca87f8e72a8e5a84b7c3ff668947d38bb9b64b669b31afb841ea8568fc70ac2f91d1fcb9df4b1)
(pk 9 20 0x1265b35abfdca052b8db3098a825124244b42091a1aab69d240a0a425a79db382639bfc52b3a2487dc0ffd82414e62dc12d399366090be92d3e962211430a94c45f6052588becfb11198f818ac80da71f7b8155f38edc26422a113e9afd248c06f2e54223dc891ac10a92c5370f762d56722c163a12f0c8c42b692cafb0b4c85c1eadd382eac9ace47c0e88839195a82ae887583f2839b16c17d8c881ba7490a293b87b90dca92c54fe1ff9519153f994a541e7bc123df762becafdfe2907a6f1da24843ff2ae0c5221690ac8af2e1c6210b8f806077d98ad640792e37f86472294490fbc795c2aac52173bb48213b8ac2c7fe6b7c3f047bc7a2a9d4483c175c782d7778d431c0fdc15f8a485cbb1cc8ec1ddfc031d90d468ac1fcbefbfc63878ec44b4eff2ec4e71b9720eec9db))))
(pk 8 17 0xc11e877a245dfdccd3162416061de19cb5ee33498aacb656210c35a22870beb56b158a994933a242d5a8bb85f6b16ad4f6828c10b0e341e988856a245a5b10a24cb4fb9fa572dea0eb136707ca8e43f7741612aae0bbfdb5decc4028fd98fc60f52a72eff0b6f6bad7150a218ab6577b2da098a3a360862e0ad0bd2bfe31771b33f08efc783cb8f40e06b94ff970f6931d8f5ca8e1e0ec7af76198a395e317ecc43b60adf8d285d31473060f2bc863405dc64d56f1080aafb066bee1609bf783f1fa9f63b59c1b891fbfc7bd9caf218ffd)))))
(br 166
(br 189
(pk 9 14 0xa1bdaebecdcfd2b9a6779f87c35cddfa69fcaa4fb6bec9d321c79268c55663e62adbe95dd6148b669bdcafeb9de4d4f8cd1f2d989a677b568e8d3439b2468ed59bda208e6e14b4e3f6cc798a048fc296aada91ea094632a7d3bc3fd68fd9e9b5852e45d69f67e688cb3be46f9b6e128c7bec068c57d52f662cf37476c9f23f43af946efddcb4fc78a9c1a8eaa4fd39a8eaa5ca451e5ccb98cfed449c79ac4359c57d754357eaab87133975ea1f2685f8afaa1dc513977e9ea374ceba3f1b57e74c9334e3c6ef5d7730d972ca2631cba97d931a359ccb8e6c2a5fd4236beb3bec3640d06f2a87126c55f3647cd991b4d5fc78be4387cdd89a1fc510cf268ad891423870e87d5fb5d6d4149abe8cef56edf2b12db5c7a0afb94c61dd70daa4b7743f6c8cf7ab76c5f47a114c518743d6e8abcd671ecfc3e2c9)
(br 185
(pk 8 13 0x4f852c50d92c4fb08aa27de3cfc6ce7c8a16bb354d5e48b8a219a6d53154f136bd5e673091a7628718ba38c96cab1c7892335abedd6fa32a365b8fd34746234f83fd6c307363ed75845c56bbcd87764aa4dc6543b1d11b795c3687628888a57679e9977e11e786669b4d79aceafd8ecf83c6f699529efc3466f33e492c673e34f5e4c87328cc25fc96e196baf410bb5f34e44965775efc75a5a4a1c17cda9bdf22b3e3552453ae1dfd)
(pk 9 15 0x2d87beed6d52290dde9d6cd3c2572bf5d08da78f54823c7aa45287b5491527e47bad62378dcb214bccda460fcc48ea914aded52447310774bb4ed111c22388e2a891baaed6b767c52ed12d438c3eb6fda7b5778cfe0df2fb11a42c34ddf06745f22d7ce1fd65444adc6f6a2f48e22ad4718767b2d5aca34be1460fd6f6a2131b4e1ed4fb5cfd67b5fd32e92f579b6838c0e363b6e7ea5664546e856e7e475f084a9a5ac34ffb8879f27cafdae4b8f74dac7e84695f7dfa3416c335eecf331863f965514217ca973cdf2e5cecc7c18f9229ef0ea99f31b55b97afc9bb8a7139837f9799140ec8a956ad64efa5fac3e53f1e65dedd96d04ba5d1ca9ad0a256e37615691c610888dd86ef7bf5889238a5b6d4ae0484b57a3a37811374704af40dc86af5ab4d2fd78487918b15f36e896cad43705f981a6dd91bfc98c8a5a8c6964f916be15f6a255bfdd9596b937e7f48457df1a5f1b9ad3788f640dd5f1ee9b66cafba3ddc7)))
(br 168
(br 116
(pk 7 12 0x28ecfe29bf3bd95ff2ce1a3bf3bc8ffc2abe67eea284220c7aa3a339f56462ef075c520d9f3e31778585bec1fbbde8d2316cd31aa343acf321991f1a0b0d937a39f19ee992f16ff235ef0eef3bad)
(br 170
(pk 9 15 0xf3f8ccef1f519c8e162b0cf2b555d4907990a82abacfe0d1cfe0bb9559e32190becf9f1dad3b91a156eb76b5cf260690792241e2ee1eb76f785208e77419b5745dc38c87dc23b662ee17caa106321dfee2a9dd78c56b55340be8ed98faf708e556b25764a9dd68d783465bd0e1b362afcb567b66296b07362315ab3c52d605dfdad9b3da67d12830f7472fd12b3b4b4d320d48df26f75a896cc2d19621ceeb4d15b673e11c8dad3a2b0eabfc503085673e42a9259c2a4a77d9b96461f497dc7ccfb0c3e6187d1ac507dbf12e47dc0c8c52ff2ca9842f9066492eb6b90665f1dffc9a388eb3832d6dd908fc0fb5a6f439882206ebddfb926134603333e56ce5bc3f2ee3f30cfa1f1d85f4f9861f4ff2c84316b0a8b67a0f7dc294f994a775a0b54b818c8f72fd2b11fa274c785d2d551831183f2a2a155679f03d1c2dca98a240c148843e2ecafce559c8e0f2b324fb5d410f8edbbf90837166ba6a4313fff8f441b3cd604453ee9264f93e567ffd99581559cfdc47e4aa3d154317311fee46452ee87030aa7bb988dc641c99947062dc6625561c68e17c3bd8e78c997c34c525a995d3d5bd3)
(pk 9 17 0xa0fba8e843262b058ba871771e98586079628fb699956a8943b0f3426fcd8905abf030b4b64b20a4c06dd8eea403158562ee0fa160f15aa95fb345421a50460c4b8edb33b8bb83d6786b9310e826523065563b9fe729ee57effe5c5dc0c030598a219e8b5576945d7e63059cbb14c775ac5d2d62c39a621bdcaf834a668c92fa8657ef73ba5107ac625caff4256dd87189773446b1f20ccb2a4b271e615d0efc5e0d9a35bfd379df9e2a9d6fb3ca4a2b01894c6ff61aa90fbacaadac25931580c062caaf83c954372ef4133d3461a4d48e4b5cb61a465b3b3a340c1435a8f641472112ed234db5328c36b6207ee3364c3de2ee7446af5606d1d678e88d4155f07932f510d11cee2ee068d2822d9c0cac8d70fa38f4964c7d3bcd61612105acfa21f930dd79e49758d4ca893207ee1a6b4733184c4a137ab94c82c359de9e4627b0fb3637e7a3e9bf9260eeb5268e2f512da25c8fee27f96d35252e5ac31dc0ce6310839909dc3e890a9a21ba1f93f78f3f)))
(br 170
(br 180
(pk 8 13 0x661e6a403f28ced4becfc0aff9abe10537b5f6c4a87716e353241a8d5925b0e82f6cd335457248ec2c7628df8e177193f45f733b5d5c5ab58d62b69a1e7c7a9427e49956466564647a92db1fee13a0315c905ed9f81a9d12c4b01cf99a927cc63f960daf32abead5a230793a24a698ed856b3e36bbc4f9ac7c7227d2b6d1e47c2b5c70577bb6d2aa84a5b38b43b7e55055c9620f7b38d895dadd6d33db6ff9528f0aa17e7cc4e6fb4796d1c65d1e4fa53f3546ad7cfe03f334c02fd1d0ace7cb7a6c93277)
(br 187
(pk 9 16 0x188ecf97b92cf93e0773e535ee621ff9089c85876224f91e451cc43e47974cef5a8e7dc0c5c6c41c9fe97615d23954ec5bcdb953bc794ad7e476f34b0d6b5f9159f3b83bbf5f1bcf66b70d11b424536afa396ab63fca0d18defe475dc23f1e601b1c8379ded47229611ad6ac2393f3516db68d7ea7c763909ae93ed3af8ec7239fb4af8e5fd4bae94b8cf54dd52e317d3f6a94da438a199fc7eb1c29f918a6b5f622be8eba55a934cef7efcb3c94430663b9fd778bb59f1c88e2fc2af0607955b37eb47e48d717e8905f6eb1caa7ff311cd7e28ed2e7f1f78ecf4f91148fed47276830419d82c623afcda833b68be8a947b10aa29629b646c58f1a9718520a4e3208bb80a5a7ef954aa90eb585aa5369578b43bbffc0934a8f69b5802b36bddb4c52870e8badb0f96d1e7ed521e43bada351e0b7efd379aea510f5f16d6acf3bfe90b09fa1f07dfa01e95ac3e57de6b643208d6cf0f9ab0dc61a72087d1e220f9d39041f6524241bcd4527a11a4277230a45d218f359a6162d0774211fc39a69446b596a15361c830ffbc2921041c9a8edd6391a1d6ae8b0d4cf99)
(br 194
(br 75
(pk 8 16 0x5552f5f34714551eb2a4f87c40d17f5f317e6eace286f61f0c0d5575fa97ba3154375fa97ba6a69952889de68a487df6ae21825551169ae88aa8738b43a57dab88790cf3e698e5dccaab3b103c6d69f3bd1ea95d043c90aadd344d30f89b255f8938a5f8bb24d1a5ee3321ada6ba2bed7418e44d1ae77d7dd7f06f3455c653da3c2392a93da34ef0254bf72f8a6b59f55f9de7beb0edc6186ab8cb0a51547ca0c4d68ae8cc9621a2fad73bff)
(pk 9 17 0x2e3f34aa3c90668be4f712f9dd01d4aeb549e632e96e9863b298ab28f2aaa5d2d99e8d7d90ab3effe1ea1c643b5c6149881e33938a21c3a62c76b87cc7acad87a871908321ae30a4c4cf19c9c510ecf3da3198f4ef495bc20832cf8d02a99d0efb52219521e13ca53a64acba303ba796f1b1d2583d2ba657c66eb542662c2b38c55f0affbe997a9c208279468d4ae987774c92fa65ea70ceaa19f1a7772d1e13079106466b563f06157feb232e8acc2a7951eb78335aa1df529091e466ab6be442cf042948dbf65cee0ff72b0f94798dd7fe28c5f209730ff63b5412394ae737886b3cda13237d98e630ee98c974ff0ce28997dbf171a3d2b7eaff2a13049b5ccffc5f7153289b4260910cc7344c4270e32195d0cc783cda3b086ca8252b985d418ce7cc43effae9973b74c7d27fecdab7c90654b90cdaba4be63ee195d2374cef3fd85e6d9aea5c338c319b3d2a3dd33130b54dabb24c1e2d7c0525715bed87ad1bd30dda0cc9ac66f6c79103))
(pk 8 15 0x638e5513eaac541843e60c55f8bff779b4d3458f7195c72f720c431f4ec843b3fff0982afca0c26f31061f45fd2ed0b14da276a18a26dbb0906b5f927c4195426f92117fe77435aa51e699f44df268ad4e5a3c5b2523cd6eb5acf8d4ee154aac2eee5fb908946a0bb099895d1886a49e2b81d4f9b435aaabeafe522a98a7caed36796e49908d09b9643e6c70c563aa692a26f904574ee8972c841dc431e4bef6a043afe8467c6b427953aaa155f2b520cc58e082154bf684c5f6e862b6c55b91b6caadbffb32b))))
(pk 9 17 0x8a328e48fe085cccabe3588513e69403c85ac26042d641cfb5f1495a97c88921171e1862b6f8b4bb32bdfc31529c3b0f6cae0df8e3e2c5fedd49a6261b07a1361854766b46c909f177196555ff339a502bf9366cfe2d4a38196c0bbe28c3c57a90863edecfe438b9f3ad861273efebd3120f8b25349b4dad293ec71d84c3db5e2d4be5142cc36b87c57e04f6d33bdd5f4a69332c5f291d9866210f9a53e5d67512a390656461dc7af435b05535211594579b34aac43535b31d97ecd228a1997992e27525607a8c96c3371f8c5f21330c870db5abf2d8757ccde371778f74c31daeb9606f953a212150bba3ff06e06d6b9a9237476e2e8ec77c3a55f222e586c9e5674c768f036cd49f4d3e3754a3c7728b7e04810cdfda46fe279bb478d8c477ad59a1d874a91e440c457b456ff0ffd646c3114aa974d14b8d77fd5f82fb3c56cd08d14418fe8aaf57f3e1ed2157e7b50611e55f24187ccab3f367dfe106fe0effd6af93fdbbeb44c31e30f9d30a20ed6a034b1584c5a9dc16033f8acf80fd2e8d3aba0bbbfd671c7f0f467b161bfbdbc59d43b8fccf630eef5a1abd6755a9fd74df4f1)))))))))

def case_3_0_3_2_2 : List (Nat × Bool) := [(128, false), (129, true), (130, false), (131, false), (135, false), (136, false), (137, false), (138, true), (139, false), (140, true), (141, true), (142, false), (147, false), (148, true), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_2_2_closed :
    ClosedState 279 (0x50340200000000000000000000000000000000, 0x40000000000000000000000000000000284b8d00000000000000000000000000000000) :=
(br 104
(br 157
(pk 8 16 0x23cf57ea34f45afb203f86f2ef534a55b4e1e7fba762e367898ae7b25628b3fd95d31639133fe1032c4776ba75ba4857f8cfef57d82ae58719fde6f51f0062fe497f2a131561fdbd4fe106ba13151d9ed87af87656c2d8293e896d3a225f9a42f9fdeac5b38605facff233288c4dbf986f12cf959cecb6e0c7acf19091fad760343c826ce1d9897e421d8957f8bf3e42fd957dd66b68f130ec0b06d8adbc31da559d1ee587f84bd988bf193119a256704e55fe2fc76fa1fc52ff17f86b7a4fd47b5c17efa7b317aadb0f670832b9e0a2f6246cc3533eba572d1fa47ffee9d16a7)
(br 177
(pk 7 13 0x2be15d96b484dccefb4a0f01d1601c0f7aa2cb6eb4e033cfead385b222ba59dce164881d6c0f8576c5c31381b3f9fc6d3ee747e96fa52bfea1a528d984ae36fddb01a343af51be65fdd7c311191d44be2fc0e4afd3f405675ff56935c362288665f92a4a7faf85fe9c3c23d5fb5f6a8ecd2979c618dbf5deb6a7)
(pk 9 19 0x2cef320c2ebdc1c76e72e4b673b348b172e7bb361a81ae841896de16a9d4ba012ae0b83a9d165c831155c86ab54fa9f7de616df45fa7c22aff3b48c8bf5aa7df43b15f0745b54154e5cb366c14be57cc2e89d90cf0c27523a3399d9eaeb90aec44949c3b01bf7164ae76f44f68d254588ad539c4c642eb50f63bc29f11d38c2b63bd953fa8ae65407fd80f657a9b05c1d1e3d7e8e2cae6cb7f3c8526f15d6eb57a824f34ced5c39e42bb0779161d0acf61a4ce8d00df4034686fdd9e0a31055a8c516d50e88857783bf49cb602efd090a41ec1dec7d874667630d1de90b627054a1311bc3a1b07a8ea6711c1f7c699bcfb117ea677ae0fa76230e9c0246d1e335705d28b1fbf68d051102fcc43bf60b83bd7654f86b43d6ceb65cad40e7d5f27b07a2880db7758608de4d2ba2885f8ec722bbd01bd12d8149eff404fdeef7bacef6adb5c88af825aefd1dbd67c46f3daebee136d742e3b7a8455f5d3d85ff79d28c5b65a223dd9e586e0e57778b38e56c44d911fd3082dfa23838ec7becd3396c76efc50b627d186ffd7ab07e2dae4e98b073f48eec60ed9fbcf7fb83d09db15851d97f86a77f)))
(br 106
(br 163
(pk 9 19 0x2c93e0b3aa50b9073bc30a58580e79d298cc53e1b7f165a7fd231fdde41f3c8f6125690076bbf8133f80e8f690b9e9f7fac4891605f3f9546cda615a85df18da8d61d2505f1f1025fa17348e5b357b8bfa50980e154142efe0a1c9ff968e5fdd458b13bee3780e06f488de7f2fc27c407d6613b488f5fb141d2c61c340395bbf0c59c7acf22b087ab32bf2fc4cf5663dc51b77ad8d295a77bbd4e206d2e101c8b11679c4fe0bef959c12ff16748adc63c7f7a3844a785161ef57d059f484cffc5eacfe73d403e25677fb8e9230abff36716577f4a6e5c191e7d4aecab3df20f7a3842c6212e969f0d230be0f01c12996f0733b8b62b729708137b44e5feb381def41d1e31d0dc3888260be130daa6827a141d1ec5298574b878bd70c06c960769c31fc9ff4e13488e824a65ac38f181cfe8fe21aa4dc58459aca6c51581e0392c5043d6856a3ad3bf8d86165f7c6a5c3a00e62afcb42b1fc6c31872c1ade93c743a5f869c748cb5594a67f87c5e386ef3b)
(pk 8 18 0x3fc3dea9b479fc9415c3deab5863491ff92412d386f0c942bb4598ab3862d72b82637a33bdc36e601d9349c37da3f884cffb90f30f4582c45ff9fd84d2f92dc2ff6b8ac075bbd5171ed3863253ea6f45b9dea7abe5fe16627f88a6da76e47de883e2585e58c3cfe0709b4fc431630c31bc8d8f109b4e7fdc86beb26e9d8716ba531fdc8131f04753ac370e183e59492b3376ed380e12b4fcedc81b1f62cd05ef88fbddea7677ad84387f17b84c564ac2bb0a6cf4c386731952b0acb213e2092731db9fc942d9b690c61d1ef525bac33b1271ed3815870ddeb9))
(br 116
(br 163
(br 123
(pk 7 15 0x7d92f76151a8ec69fec441da864483bf84c5aacd55733a6f3ea59676ff1238542ed94bfb12cd68f34fb32238b7db2962283b1c3096f63b6fc4a12dbf4bbe1b1dbe88de5fa67c3c20597162f95c5a3c8bbc6cfdae9b57a4a8b)
(br 115
(pk 7 14 0x35fbc364695cb165fe57d9e4a237b3b7a8c4c5df358adf23d59dea18d6bc47a32d9dc9983be27f3887d136b67d47b1db186d677fa5054f63b61a1b25e27f6cbe815f13f917aa823fb2a3d3683d19637fefa565e72d5fe0c6dff62b7a9aece5bc8818fd852873311e0c617b6a8fb35bd8bf3df1bd8e577f0cef)
(br 111
(pk 8 16 0x6ab73fd4e219b0d5e98d17b91c4cc632abdf6566f536af5b900be669e5ca46fb94fc7c5891610b8ece193e3fecc121b1559b34386cfa9f5d62230d896cf0b33d95654ff39112c06f8e16c916d3d7711d71cefe67fab2aa0be42dfeefe23aeb47a7deac357a1b0fec263cfd3d770ff848bdcbd112ce730f8318b9f3e1bc94c633e31c3ca82b116ff3d8dfe615d1c85c396f98f9c396fa2ac0bfffc30daf5ea0db170b9ece0512deaf52e73a5896756b86e82d109a22d9aea7d8bf8cf02d866261c50dd07427f1f4118733e7c4d61620b085ff7f8a5)
(pk 8 17 0x1ec642a7d7af12d7b9b7ec71e741c6321db93f99416664a729f308afe85cb3df3a7cb3be472bafe366c441dae727bd94b0e502fad5d194677a0be59fcdad9e7223f9b30e366fe0b30ebdaf82ca797baf4b55ddcec48b7eef184efe27573a7c168bfc2fa1fd2dc58882f9d3e977c99c0fe122ad0b663d6ceecf61b5bea0bfc391696188bf46fcabdc369595ed9a596aaf8cacce555e7999d37b599f42f0e59c35df1ca55df89b43ac47b5aa2c05d1dbeb4af16f47dcb8ec99fd836b0a598b8bf8c584f6d718bfc8de279b16653dbfa5efa52ce58b1ffac7b6a390b8b4171fe97aa3fecef6feea017ed42ff6663ef59ef9c5be96c507365fe0394f3b2bc6276fbfe863ed2d1e1fcfb5785f7147a7936ecd891c3))))
(pk 8 17 0x2677513466d735c623f7fa5ba2505bb3d9621c9de5f83b0c10eb70c41dbf4ac2baf55c8628388bd422d51f7a710a0ec28f34eb77988fa862c2238645972956833d38c4b42eb3916a92d771eb0edf88f7c92d6ec57489897209876fd8e223f0aa50df63950a9950aa588a3d07e383bfc9cb608de977cfb20e23c43d911a8bb3d17ddbe0eff04433655bfce7a92ae4ef5b1f61f6231779724b8397873ad4a19fea3f4fadc1daec345b680caf5f9ca58fa7f3ca72abb86c95ee239ec55f1f67f1a8ac124b0dd8bf86ff4bc431fdb5c956a4b45e13b1edb399ab2464a8e476d38767bc44a3a6bf57be56eb1618bf2d490e6663118cb20ea4b0c7165fb14436663be2d9c2b7b9))
(br 124
(br 163
(pk 9 16 0x1be965d4ce592bbfe530dbd4f52b909d87b33a86d33d95dd635deb8a4b055baced268f331fc30be9fd2bd4edffce25bfc95a7478e5f43825ae46e0fa496d902fe15d7f81ced1634b3c2f98cec1a6cf694b0f79e07865fcc6d37fefa512bfcff0b8bf24c9a06f0d7abe5e2c43b938b13425fab0799c3603e35d6f59047ab3c8586a1ad33bc20a3fd2c6611abb83b4cfaff7ab3c3604bd5b3b93b4585873eab5d84c4faf51160b7a9ca58885dcf7599ef52595cf5eb331b93d637853298bf63a1b7dc275abe0d755b08db658e8134bf5e700f0d92e5305b1dc27beb99fea8b3b06675928b8eb0b6b8ccef09a5b23ac3785ae62f53b458e445a75dc1a6b54b2fdceeb250c52a3dfee7df0ffd793758626aff058d95aff0da2f14ee7c3764b159dff84e0b7ab8792e5303a2537f9f2bbddfe2c8d9d9adcb11aee0aef)
(pk 9 15 0x3fe6d5d7ad53f9295dd264a65199fe575a623fc3c942bb459ae626b82e565a2ef65abb900ae1fafe3fc733cd84dd7c83c71f31ff739bf308961b1f7aab84b0de3ebd77038390db2a1e0b01ffecf1a98a51d5fe8f6c98bd6bba2c0fa8b2c8fabbbcc4b86b4e6c80d9cb0e96a98d954587826ffb9ba39d28072b04984cab22fc76b7ff0545db4e1b46b9c89b22be5e3b5d25f62920ae1dc8f969deb63111e8b16702a3e0bbaf303bffaa6c4e01f8e4e03cd6e6bd1abcd36928b3f8bd2e0e00f849414b6d73689b69fd4368d02b9b0881f1f5c147c365795d3901e094b6fb67084352e7f5cc4949c66019f562b6d382bac7c09eb86699d1a625b3fbaceb2d9acaf64970ee46cc47694b498cffd9d955d0c23ffe9f6cdbeb9892803b4a972bd8e735bdd06dea0381eaee03fbb11d46be1312d4f95f4bd4f515929cf8af5debffe158d583bcf64ed16d3))
(br 122
(br 163
(br 111
(pk 8 14 0x3ca1ef57b9bf1b25a3d3e874ce1cbec6658751d1946d160d986f56209b64c7436169fe72201d17d299fcb4d51e3139c241564180384f0ce5bf1b6ba0e1b2260391cc562eb9f186c38888c6c8f862532deb679ae1b7b9ea4b7befcccf56790d5642d8784692d69c3dea7a9a8f903b48da2da630b5d0de63554484a646d7c20aa9786d761c1d1c6bace1e94dcedfadf1fa422f4336612d3ff10da5)
(br 127
(pk 8 14 0x13a4d338d83a8739416137ae122cc299c8bd7311a5160b4a41c1330917ae41cc422c971760b20e96ce961bf7f1fdf23c6f29d616b796e117111c87bfdce96bea6b3724509dc59e588fe5511d2d4fef5b7b497e7225690070991d8454d6d2f9333dc8d417c91c164a35c3a65f5728b8d93fa387599db3130aa13627f7b9ca6c8b0c3ae268ded98ca94376716ff704db3049fc9555c411d2e90d85db26bb66d913ca89412d99b2fd2c6204c077597fee554d91c3)
(pk 8 19 0x8b548388b18465b9b38e4cc475cc43098d0742e73f91c45283fe3bfe476113a4c610dfb8553e571872a9774d81fec04f3cbdc6d0710e5fa4c33f2a26895ea6dfeb5fb2b8cf2bb28bf7bd07390276bbda1c5fad455a4931410ade4317f6d2189386d07330f68749eb989f283b945c6900f9e4f621f3cbdc4c062a16a873f89e79028cd8d81b354c4064773c9949aa7bc344f2a16fb38dcdfd8d41b13b546792707217ca9546deec4315a83743055baf76e2cbf41cb38bf23a54b3bc6bc386cf72ab156e2c48e18b20596946f6203bbc8b610bf01c06cc34ca44c3a94f2af74b4f8131ac386c89970c1390e1561d3ef75aa597f864a67b6cda74588eb8c4c31677d058bb4bc211cae5ba5169707)))
(br 123
(pk 9 20 0x187ec443f7781ce14f99eb81f2208fc71f2276cf6b805f4389fd8ed2e4dd2e5860cf5c943b69a1da4b66072e6eb0e6cb385959cb96187da27787bc262e26b915b9de2b20bfb0d9ca77b1cb383da666b73aa9763a7d775d2409faae494572a7d83f6c983d765782bc4c9459fb6522512d0460dec04fec1e07c9d8b8f2b27d9653e59d360f3110826076c8fcccef15f90e5f7db4d6a72a7daaba7563eb989f724b406ed5338e75cb462311323add364dad256c8d431caa6f8857638b0987a9a18b136ca6ccd6391d84fda78696310c6ced301ed317a7dc586653aeb87cb94907b621d3e836353ea82fb69833699d5aa99d3ebbae925045d95e15238fd2a5869d88fdc58d70c89df9e4e4798c47bec2bf766732b09ceb96524940d81b6624d6ad41fadb759d36d30aa9b27f2a360f8e6ee9c8bf0e71cff5c6bdd925d619ad674dbecc52a5807ddd73d4ae1fb082d6b86d30f9d9de8b)
(br 127
(pk 9 18 0x7c65c811237d964e4761703865095e43cb723a0ab391e81759c2bb0d83f0d879eafb23a727f9542a905e5c212ce425662dcbebac5581cd0d1e7558144bf0aef08fa7c2d0131ff7c2961711eb312505f87b592d1c8c50d9fa6d2ed43d2b9363f0fd36e88ca9544d6a3f0d47f374752c2ab117e1722d101ff54e8aabef967b3412672621d99caef7189954ebdd36f8ce44d8bef8c8ed911fafcbfc352c62442bb02696153cede685433daace2ced082ac2bb11ad5ae6817629bbd73d015d968985c8e87e090d9f59e12e8203a742bbb7e114741dfb4f81b7dd7c45c1ce8c0363c81b0e85767d1ee786792d1369fee82c4cf0c26715015d8a9983c99c0cf971f4f8a9659fea4ab9270d99a8ff0cc262b65f663eb312c894351fdb86c61d7498360d9fe18473694bf4b0070ffcda71b2536183d20baf09ef258b3ea2ab650fae768b0d72b8e47f1c0992a5f07386897ec13951d627b20f70fbeccd8fae264f84696385c0dbda27868256f95087335bb1f33f86a3cc3e03621d4e5aef3c227b205f6858847940dec42e477f9aec731d8bcc1b25b5d676384e1136c938c3415dacec74f86189a9950daead74ace07e9d17b9)
(pk 7 21 0x8b20c2e093fb9d3623d17aed901c1b4db3d2987f07836074d8f843b16ca3c0fce443dc6c9e4978e99cea2531839870f0d8c60745ebdd20e76033b389b647e2beaf949679380eb5039d33898fc57d45da48d59e4f6e036fc838ed749572fb))))
(br 112
(br 111
(br 157
(pk 7 10 0x11e65482c3d2afb0be344e1a6183dfc8c6daef506d469c82fc994ec48de46728568f0b0578e23637d04f647867fc3c44683c97a4567fa1a904daf37bc2da634aed0b3c896d0f1b0ca4b6fc3f5dea8b)
(pk 9 16 0xb6fb6559e0b465caef3b0d3e267f8df694cc436c34141f7ca7e61d7498c96cf63eb879a51ecf4dbec8d1591bcc69c763cc5f61b0f036fb0aef0c17845a572311fd8fc16267c2625a1b439ea9b3986d2c4612ef31f87d07fc4a784c439ba82bb5a96a7e3786d33e48d259882bec3cb4fa3ec1f339f47da3588fc36754db082d6ad3c3c1d16115ec07915a5ddea352b86c176d28fe226c56b5a463a1bd08af8be98f9c3466773bfc7b2b8ec1ccfaee70de94587948d558ab1586c1b1fc729375b2f3a246b86c9711c366d44e1a8b0f389fd9eff11b8ebd439d33bd9346a4a941678d5a76f39c1e904d3678de1183ccee7137fe3552e6318f07d28b0b023c549a6fe2c529b5c8e11ba59e1bd745bd5cf3e1ec72bfcfe89c348f4b7d360da673ad5d2611d62bec7956f62ccf29e1097cbf19e57be555ade7b0d9195f09ff88d2aa65512390c65b950365fb15b35544e932bc58a6c0afd8abd5b0e6296ac995acc8a1b3e82d6ad3d28b02f0e0f86a7))
(br 97
(pk 6 14 0x2f0b47ec763860b4f9b36b8467ae21b1a8c1d94d1ddf690486dc4e25786c44ba6c0f3d96d3fcea7)
(br 174
(pk 9 15 0x7f89684f5c56ac1d729f06b7fe2dd4f8fc63ae436ffe761cd82eabe388e10b94932b079ec7a57c318a0f95189bf2bc8395dcb9eb5727d8b567639aeeb8641c0f0caad63e1bed8a5862e530d682c1f9f83bfc9f20eff19b8398662c147e335d11f40ab6a90bff097e9f085feb3b1c3074bcab0b834aed8e189f564f62a2b8ae8d24d33e7b941500f3f8bc30d1c341d72d3271aec550aa965febb8e190665483267e2c10ad01e46a3e30870d23ca81b464b59cacffc51215fe1aaab32907096f7e5497cfe89057b07f2d20e96aa32a7d870474aecd7956931b4f0d8df83e1b11f6c5bf564f657078d583bac3de7889c345633c56aa32b3bf9597d87b4c2c017bb99da65b3d9eb8b02acc48e0f3fb4e379ef0dc5059e3c98f76c1da67b170bf3ca653da4c6abfaf46d6baf8784e2d3e3ebfd6c17cea7)
(pk 9 21 0x1fd4e27c29262dc9185a8f7bc168d3095da64e049fda54f862f0fea713bfd8edc95d24c430a827a8d277bc8d24d1e1e0bc1cfe26f091cc5a54f862f72b9c38f3b7247613889c8b6b879ce1622c283fece1755c239504da090c584f8d6e54a09863557489c8de22be120246d6bfe06cbfc2179bc35386143bee782bec13e13a9b48b0b184caaa4be9b136b45f9883f8de5396b3438f89389b1391ce63f5a8bc330916621709f89fe4e0e14edce791b7e7b2bbac12fa499c8a7d1f867ccedfeb829f43dd65fa2c2e19fb905fbfa6d6715b8986b3c576f53e126df19842b53b1cbf1fbfd161623791be30bb1154551570dc204be5ce35fef941e622a85d1cfc59d8918ff899a4ce2f8fc57887c35ef8d3684cd939fc6570d7c92fb88ac4e02e5a5fcd8ac8f8455504dafea707c795c354e2a96915ccb57cbfda4166c39dab145af38c8ab4fc239cd545604cdd9d1786d34b2d9729f))))
(pk 9 20 0x1f84c14b900b6eb92d9e98396c04c568d6cd7d3e4eb91506901d8c393f1587bd4ec1f30817e15d0394f5ff53bd6c07fe3da7e095e8a75e826c587e2eb3adc0b49edc2e567a15d7213db94eb3853ecaf5842e49edd673309c5917151d8fb693b05e2704eb94efbc1c1d95a7d721e2d1f63f0576c49c1607e3e3182f9c0e3e47c9ee81369d9230ac16134ff384f2c443d7f0777a9c8f10c66677b1c76ff1584fdb95fe27359d6b7c7c85646f69a9315336fad0aed8e38be58ed73a22b83bfc9cb62247a262534685ffc1444da62e2bd1ee55ff0531711311bd445bfd6f4a60b08825265b5bc0fee1ea2eb52fc2bfc0e45a8e81dd76a98a373c8069f07e1ac62a6cd85ae17088c5180e2a6cc6d2d3eb18b531ecd848c073ef13d2b53e18458ac1613015dbed16125f7ec4cd72bc276716c8130ad67e2c40ef88bd89d6e82b71055ebb26604df4ef08f8067873ca3444af8e1ad821cb4cc1e3b2fc6cf6426d2c70c3b16baf860bc22d0723b63d77da2d4fb9)))))))

def case_3_0_3_2_3 : List (Nat × Bool) := [(128, false), (129, true), (130, false), (131, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, false), (147, false), (148, true), (149, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_0_3_2_3_closed :
    ClosedState 279 (0x50260200000000000000000000000000000000, 0x4000000000000000000000000000000028598d00000000000000000000000000000000) :=
(br 191
(br 97
(pk 8 19 0x12dcbea3a3c6ebf69ad2f97116e1447f050fb5594d1b24d0593dc8f52f0fcaad3b65f22f2752e41b48fde22ce5ed27361af41fe2ffb93642df66bd2ed5215f67c8df098ee3fb7157bbec448abdc137bf064b1ff39384a8dee39feff5b483bab621b3c1dfe87c1dfb3439abf494351a86d1fed25bdc29fd3f7d978240dfe8930b9aa56ec5b1de9c86c35bb640a92df374d9824296d063ef91f145e9417957972db1f4e23be5ed63dd3e9f8b4019ff73c5a13cae9d1ef9d927c1c03f10aa9b6be1fb0deed9f98f3640a8747bec3d5dea49cfed30fdb2bd00a214a72176c954952f0156849a2bbfd01becbf3c3e6cbdaf77dade9d6e5770e5435770faf47bded5eadf66d2735d3f78adbf96872fd549ec46fd54adecee4b3)
(br 198
(pk 9 16 0x63c1f6ddeb385dfc61325c9fdb2b381f85053f44a52d954dad9c1c33d2d2b6cb65cace212cc3f56de62ccaa94b9c25eb72182ce6eb6aeefe8f1caa46d12bf812e9b873c3eb754b968faee5be20c958246a3ec14b65632ad9c9a9577ba7fd9dc99e9f6d8e5d8e7f758605eebf63e0e2b494fb0c160f66bd375b3f714a013fb6eda0fd742814422fd6c05a969812d0b664a371548e5833f57e0fdb214f6cf2db097ae49c09a5e30ad6395fc792692a8709a16e9a2755a9d8a9c21fcdc3e8d639b7aaee9a2870fe6e0afdfda4dcb7a95a0b5a855c87be0cef5e4e0d6952d95b94b9b9b637356146af6e8db3f87d6eafc1d1ee76a92387c706b56739a546d549097af61c755b8dc372a514734aaf6e87b9dbfb649507839a5d52d9909785c1c09d2a5ae972250d9fc6a4fd773b01f744e048af66a5a68b)
(br 207
(pk 8 18 0xfd2d966c23ecb3548eca92db4f72b39b4f3098e4cf2cc3f483cf2cc3f7d85db383f38cd990b096ab387cb7727f046f59c8a2d982f998d6ae4366634dfb66af559c2e4a0efa97e9a82e3bf50f9f91f076e5b4bc2d0ae7f51792ad44323bfd796e5257a3f2f415ae5ff52fbc2b6170b25b12a58b60a9fa969938cf0f87fdb77e0e38b4796ab5c9de390fad41b92c156872dcf3bc3fed8f8283a10485eb0e1f3bc1c9a0d4ef5a0f83f9b90b643daef7f6c9a97e0eff0adc8734a8f23dfea1bd59eaee76365feb586a5a68b)
(br 180
(pk 8 19 0x654dc239f96af51352599fd5df4e711f92d6e4a20f9d5dc6e430aeff6470fe0e611a87cb4c57db096aa4eca1b55b1ce71af58e7207c771e738d8473b636d48fb3b4bc1e0e4d16e3b3add1de3b05fe9c738a7e8af5f28b47263369addc1d6a141f646c71f6e0b7c358c3c360788e1f554b4eb1bc5fa34a3ab0b3cb7cfd773b03c9faef52d34582fc124788df52abbbfbec1e093be22c85d5289239cd6e2a864b6a438cfe460ecd6d3aefb214b935d7ed56c37402acef3cb7c36154b4d17b9)
(br 189
(pk 8 16 0x2e8bc1277adcfe87fd6cbdc5e3769c11c91646f6f7772ff3889ab77f90cb95b0b863250d421d2e7a7ff43e7e5eb70cf4b1e7673bc9a395483a9f0fb0f473f8e5b214bd160961c1c2585c8fd969c4985a9dc88fb7549cd16df698c22e17de67f59d9a02e7a342f9a61f2da58ea0a3700a6afd393f0b9799e5b6384ae50b6e0c3eaee5cce914ddfc25cf12bd46eb91bf9efb7fade1d3adc33ebbf11b81737d3ee4b3)
(br 216
(br 99
(pk 8 16 0x24c1166f26db0a7d3bd3396e1eb8af4831379d6c169d8fd2b6c135e695b7b9139a7318e4b96a928dc73a120da7e75e95492252d2aadcca7b268bc9c4bb95bc287084593bcaa00cdc77fee9c7b86ff5b5b27d80a7ec294ea6d2e4fa30b649af7154da753eaf3256c9c375bb0a2f0704e106dce166a38d3bef0b36bb8fd29725b165a612d54390b8721b88529197b72556c90de6df0c294596cef8b16ebfc2dc829be9cb3)
(br 63
(pk 8 17 0x27379325015523b32969e4d6f2f16e6efd5b1b93b3db0c3572bb03ab97b61b4e4a20689b8a2f276e56c8bc212b6c6e459ee156863dce134e1baa5c4948d2d248fc3fc4549c1b4687defb96caddd05ccce751ef0b261f07b0ffbc55b2b7a736417d3aceb734e8a1bb3567e0c865984ba702a3584894adb21addb21baa55ddfa1b45849db257bdd0970cb9058bd530e9f36ccd2d055eed5019162ca4f9709a45b4e426ed90a2511a2a2159c156e21929bb656c9f07)
(br 72
(pk 8 17 0x6d6c89db624dadb61f2f61863936f915a73ca4119bb29935a15720f9ef7d9c8fb7b0fe9c4e3f5b56fb6fd549296b1c164ed9ba368d61f2f2283f0f9693dd8703725219782acd726e4a42e5db246f12703c6e8b0b83b7252e553a81f392f0170ab5f6bc8bc927b0dbef087f4e69cf6c3b92cc37dc472ba6d22d18fd29b26ca2dbf1e7d89f276e48b0f2504f3f5dea5a60f7ef7d9b84c5fb7cfb168fcbdb56e63185b25e2fd6e452d0b94517d9b4ebce43016e9d4da4a3769f722de4cd384c49fd098dedcc73fba3ef8b5d7ca657bdaa34efb2175f8bdb918b74b92a8bf977bc26981bb6cab85ec143e639fb8b6707275b)
(pk 8 17 0x3edb932b54aab73cc39d6ffb0e377b9382b3f79d492b6ce50db7ff5eedb756c39ded26b60bc2722fdac209d6c8b61b7577935a2df972d71255b3a8bd853393843fed4b7deedb757261a3c8f2c80f27df564f616cf8296ea5a6716c8b61f5e41bada1deceaf2914d195dd7730c790fceb57727a705b0f82abb973a7375b90cb312861d39b90d5dd6ed9073631bdbb4e69cda63a93bd178386134d2f15bb64ba6d1cc73bac28b1fb9d146b03774fb4ac33a9b77246e702fd667669a973a88c94b33690cbac28b396f8377dbdc7e0d92beeeb656c4a1b7dabbb4c2395e555eadcb5c436fbba0b8fd85f6aee95b2459b707274b))))
(br 225
(pk 9 19 0x7b2494d4387c14ea06e156ab277b35cec3860aa7bb1ee939fc21ff6a56eda69bd86193acee75d3f92a3c739034866efdddad887319785de71885858c7f615d371b5a761a9459df83822c5fb64d429de17b9d7ab60d58de764369c4e739064aadc5fb157a7d93ade161a1c2dc9a57e77ad895164186126a673921b4e4bed51392a6e8716c15de5f838df4ad307e6e09a6b0fa675ebecb4df4e59e786b3f0d9c1c2974e6d307f6ce86e9c8bcd145b88b301ce84aa94fe459a245619a78414c2a5cea59cbcb303390dbe2f486e2376c83ee7f1616c8fd8a755c6d104ad317e847ed9df274b0d9c3525a17269a7f0b3cea39adef8a95b60e0acd17e779be1c9beb5723a9fc9544e0e5ec334db41ab9eb636dded9c1cb4bc964517e6986e61119725ec7392cd6e4303d6a5ac3e7b43b3c9ac33448a1ef37350fb0daa0b39b3c2ae454b18c6371c97824d1228fe731643e390dee85c1c5db754b65a769a2c44d49de2f3a8bf0d3ab31531bc8d339c6df143f2d3072322d86dc9ad107d233712b4f845e14ad8422fc0a3dae367ada67c517ae44747b556ed3df2715)
(br 99
(pk 9 20 0x1aa436e5be0dc13efadc8b17e6ab79de14c57a89d6c57e120d72c3438fd3f03526995339c96da72183f4a2cb6c7ec39946e5ca35b69f2f050fa7ed95b270e61516c38386c81a1c1e763f91bdb323716a3a1705271cd1694b62cb4ce23768412bfb64122fd6e962c8dc5c8d0a58b3c4aad93921b7c7eb943ef57d8b25b172267154a1f2dbecdf4e5981397b656e2691614fa77a670867f5bb6457e21a6f179293a675b0356674a430c6977276739062fd8a7db4e2f2738b644e55dcade1438c63cff4fdf666b0a1cb66dbbdb24307e94593bdb67ec3abb9946e94ea779729f46b6cbc145bb0b649af703ffd44b09d714afdb2bcc95b27077979cdb2277a92bec292d1783826e29a74585c3941fb45be460a964e6145a52e4b62cb4cf30bb6425728556fb2bc0a4a3fb166e2534cb7bfa72584afd728c30debd1fbafde6f6b34ddb2b72590cb3067)
(pk 8 13 0xb46fdd10d6a1ee4d458bdb94fe13b0f8941fdd3e9ca1dbe07fd04869429661f37222c4e94dc916761f69c996a1f9268b1f8747a15a6779ad25cf867108e57fe8ad53b31b96eb52d58e7ed9270fe8c565fd6edc9ecacfa3d250dddfd048fdb417966435b3f53ef76cc8e2d1cda6364ff74e45e8b07e42d95d59c4bb8bd8e7e6d6cf2e30cfc55d9d763671d1b5b25b0fce83f0bb64540a2696e764c7d713a9b48b006b440c5d771bf0d29b575cb819f7c9f07)))))))))
(br 175
(br 198
(br 104
(br 123
(br 114
(pk 7 13 0x1ac2f455aecfd792711be248e36ce552b7d0897d7aa93f45b34c25b954ab6ab0ba4c4b4b660aaaeda109b5dcfd9a1150d0dec23f49669ac235dede6c3d05bdc360f2d81e7eed8296c1be5c9a07)
(pk 9 18 0xae0b03dee70b3624ffb60396c36edc280e8d1f81b123f01d9bbb84793dd4e16ee03b6cfecd2f156918a3c7bb2b9aab9116fd0989c07072177f7ea5a6c2688b571eccfb6222bb544e6aa6c768de7e1959b1d8c1e79039fd6fdc134db770f86f194d17f161f0787e0382c92cd5774dabc970152c9a5936c70955de97abb01c1e2973f577055bcc3e0f0980f159b734118337235112a41f1e4351100681f9fd2adeb2960dca5392e41ea9458895de6cb71283cff77a0e9014aea9d2caaf461395b9fc8ac73f32a61a9496d85ecd99c3f361311137b6070bc1edb0d55c459a23ad2dc07e5f77094ff846de9054587d2461b12cf2f943e25c97f77dc8ab587be2d8e1f0063b49b75771ac4e923b01f09346d8f5ec3eb6097e5f0582609b4c482c1e2a52496dbddedc5b038a936c35dd5d9a1219cf45f5dcbe8a48eda66cb6bd238d79a2705bf5282f075b60f0d9c583d6b1e6712a35cb57731ceadba9e5f0583777be5f01e8615f3b548e7480f84161f26894761f01c28af23854b5433776d9b63e5a54d2a473874af7728bfb))
(pk 8 15 0x3f8e528ce7f99dee1f05377e931e01e8b11e351ed6274a05407bbb34aee179f91a2b9b0984bb7ec7116b772eafbbb58131fefdc5a4bae3ea4b71387c8e038b71feee039e9fc5ef716ed5354d4957a4545a6c076b24e3c2845a54d8bc074684dd71bbed89857925a1b17bf5afeedc8039351d0d2968e9478dfbf60fcfb039b64a0a8b268d568bdcc79d8753549c951312a1389a37bcda473121bbccee52253643784f976544a2c59b3772580de0ce26cf6dc9eb4b77c3456ddfa140d3db76a8e3a91ab9e7dd7a4a1593da95e92bdc371e0f5845467915f73cb3606ab89638e3a9150d9e533ca344de3b94f2fb92eee7e7f097f62547f6a1cbf82a1cac23963bf73c86cffee13061cf24d158fe5dd6075b))
(br 122
(pk 8 15 0x721b3a924d75ba5bad5c7ddb92872d5fec447e156b92d486e6c25059ed0eb70db2a6345b889c269ba90fa3feca18d8bb3948eb76cc78d55213a5238381ff5bec3639254b0075e42e27eb26e3c88c2d657064966a2ecca0325eb07d4b4cb91acc650f72fbf4950e9bd7096f7350d863570b785eed264b328d829b83a4ff40e1a84c37b92210e5790d6e4452dee6afd08b874a13eb3b)
(br 116
(pk 7 15 0x75c3889f82bb717adeeb39498b2de951f914881c01ce56ea96d05752757d82b75fb83d0fae12e17c8a2f73ec7ec27538ad86ede1f6c67f75058d5273c81c6848eca81c94ebf02b93d77545a4b8b69d8dbb70472b6da2c4f52b90b85bc9ae2075b9bb5bcec942b2fa4703addb40ec2f35b89db31ddc5b2f721db23b35c966fd8b722c390bfbc6f3a873259bb7838b3)
(pk 9 20 0x1730702b588854fdf635777438cb083e851d263ddc458fcee82de3111587e458b61d84117a497fb7fa58459dbec4bbfe351c06890f1278916ddc237a2c262f357f2d9eefb4382b1f0d8ddd950ab1fbad8873b1901eae325b1ceeeb911249f5ee225c81ed66dc96d988dfb3099ee5c93c87cf6c6760339f6306c7bb9a8439d9ac7a22178edc558c362b889ac226536366adc5595ddc3f0703edb96d930702c1dd8cdb35b5ce51fa4958d2e3b669b5c7e1f6f590686de57b201e73260cab5f8db29ca475bbed6c636cd6e13c1c0e2d82c5983c27c1c94fc881cb84c0cc7ee07711b49239cad9124ee032e46e7653692133ca1340675054903fb95b49288b0363f03b72020a1d83a2d25b2e341158d720c105241f116e2d91c80f26d6625f07b16250ff484580ec1de50f88b99cb44597b1eec3cee3c21cec35fbafcebbb89c2c1504e3460f0e95726a23c5e2ece891d0ded0958c27ed99b3dc8bc8b35d903b459739503b1e9ad2af7745f98ad8463057876da2c4edacd2abcda41f660f9647f30a9541d4b5c0d1c656dbddedc8f15d839789524149c598222b6b82a4dd7e930e7563eee7e064af725571d90fa9))))
(br 170
(pk 8 15 0x376d7238fda73b1ebb369c8e11d25efb3088ef4ff63fc1cb932a654ac2fa3b349dcb4e3f5b0afad96a37b8f7c1ff5be0e8dbcdb08b37e9f87dfb7b8ca8f9ca92f703968fc4c5b0f82e5a396e6c583f2d61699b9115b1516b08b77c2e7a3b2b8f3d43f2bb663b356543f2bc2c2b7fbec6af36ccaf920ad1c2be8fe61522ad4fd16131c1b2a03d565a0f0c5ca8f56c3e9c5af30b5a77987a384c25e12b9fae5a25e6b61cb1da72ce4ee6a4223f04d94b773afd07c79ca5702d6bd9835fb17617f723ffd4dd4a4823879f82dd99ab4e44261f84da7a93b3663f0f5a975ab87c77a71c872134d3c922ab96ee4b30659569c27ea3b5c844b42c92c07110f4d81517c3f9b09952b7ee5a73569d77)
(br 114
(br 164
(pk 9 17 0x437bac723dd0ec78e9c586caa47069e12d8de292996c13c1d147b46db36284d8c1bad897d6f83d7f76079420960d8a44b145c5bd127dc1d8adda4c8a485522396b2446ec352417072e4068a029a655e2c5bfc67709af24771391a6b8cc24a915c56f7c029c94d0e5ce7b9126c8e3f375b37e11a3a927d43b0d0fe0f5f21c2b33a2b13db86dee118def83e441cb7c9a6eb608db9f191d12bc889c89cd57bed302644d56d34f28bc07eabb709b1814d220bd563a9ac6e3a69c89f07e0c54cab8357c1be59c28deae2d79565a6fb0b8883db59b76f8fb08b206d2b3b82b144d61b6eb90fc8e6eb63e509972951162231c4eddd10898f6e920ac625f44b6686f61bbf839e84d12ace42a1c2c841c9c82df7a9d6d7c2d300bee5c9f47ab72c87387d97dcf723a3227d86cdd6c0dd5de8616cd0f43d438e4e2cfa29a8723c1a4978dbe0a05a4b7d85147558165cb6cb6921f07e1b0bcebf55567eb6911f64b8fdb30b9be9a2285dbe2548a92c2df374bf8399)
(br 161
(pk 8 13 0x499c968d273b6c273814e4954a8d1cb3f37eeb37a90156f0f94d36d524aadd6affdd8ac935ae0a4d7d86db9059307a1cb707ad0b55f26b7675c3a4ec2ad771f86dbb3760a57a4cc5d3951d4b57f82ad01e595664edd52d30d3637d86cd34682b18fdea592506ab6b4ba47e12b3675238fc8a14e2db61f05dc9b80537fb63ab7d485bc3792e07abbbf46fbb1c8db1f4383c140b2e526c7c50dc1f3f5774bfa4ef07)
(pk 9 18 0xf772bf4fdbea1918d9deb485b6361195932d9588925caf2dfb1588b7e0b016e52e581972f5c51f60f9af6d8b3ae5d7a15ea1920d8e470704bb7eb54a22af55bd566f6e2b22c88adb082caedc2e9271a908a4cb584178d9dfb9289573a63b146856c4417950b9901644df8ac456c54140596f072d614a6e7e5ba4b9c34c77a6ad0d6e72542e94d37de10059920f2a7e35b7f846ab3743795ed3437fb34cc76f83d777fcd91c6ccaafd1fc3780f94d1ee4584955483b9fb09badd7c5430dbb9c7ee8abe5b86ab157adb8617adbc4898135e82b16dd84fdbe6eb65bb0b4cf58393876696545996f7d7a0ef7c2e1a693df139f78387b4d0986bd2275eb7cdd1cdffd710ec2e322738b4c59d77019377ee0fbe0a752d85baf938318ec3dfa193077596f2a6fbee2bce281ec4b07058ec2e6ee2276fb9)))
(br 184
(pk 9 19 0xb583faeee728edc4da01f49e0f72fe1d5bb89c46241343e57921d7771c91572223b35124b63ab356e5b8ce7ff69dc0fb6470d3b771fab8e4db7d8f7dd8e31f9d89e48e75bb3624fe63914647207128addca033f80766b54fe6eedbb715690a2276dcef3178fc3d58b6911dbed507e38c06f58925f15ddea5725b80e5b80c5eef12b75f452444b1f77179fd0ce3f8ff37803d2747a9c0351a38dea2afb693b8a9ac25f44fe0c73f9dddcfed3e84b52f2340a9b5fd564ed3b7c64a96ae39e81393755ad4ea5e2afb69d6661314657d13f8c2e53f9789dddd85a73fe85a4b712e8d6f9fc2bee5682d4f6df5591e71c9cd56c70537732455a9f8a825d1a5a38fef97d6c225aa925aa182ac5416c7ca82276c719fded72ef535038e24fe39db6548e2ae5debcbe33cc485f35826bec15ecd638cfee5deb3782c0ed20f4c89c2e750a97aa4c487cea2a794fc138e455cb91c0e2be2b9bbb8752f06549c542b42f5b73fee70737195d70e0c542ba53155ca4baea444eb0db4c9c6422171dbd46e0de0e15491e97207690b4eb6e2f00f955cd4bcdcfb53838b371691de1dcd77)
(br 177
(pk 8 17 0x2b6db43bbb7cfe466d71b731c8d1bc6e650ac363924996fd5f1bfe81c7f2aaa42481cffb64a47c755dd0de5b91c072b08b01d5cfe5bb77255b04d39054383945adc0afb03b7754ab8076ee9b5b4b0955cfd5b0feb72bbe790dab96e1bc7341af95dd28dd1cfe23addb5bb906d517a4b8b4e9bd276cd02f952e2d5c534b62f9bdbbdc8dbee22f69dfa473f9666ee69d1c94b61f7b80e7f08b3b01c643a9ac7327ae1faeed3)
(br 205
(br 100
(pk 8 15 0x307052334c920a968e337717a82c54e0f5de6cea491596c9c690e33a82e0ed71dbac0df07c34143cd3ddedcc51449682be38cdedc03a4d17e0e94c365b5de6c732ddc9a608ef6b6f36fd25d66993e13777b9cc11c8c774aa97be957cecd623bf5b6357b82a246b05835e5f1dabe1471784751af4f2f8ef726e0a96bd26323a51656e7b7abf6bbe0e8b1fa965b8c6b74971fd1badabb9a607)
(br 93
(pk 8 16 0x1569cf3840f1b99a39059fd2852f224c72e5026e12d9b1eb95255166e135abbba507e5770192f411bfc202af32645c79706f293d0269ca1ca69ec6ee6e6d49059315a95c815eac2e2dc8ddcfcfe95ee038072daeed32bb888d586bdd2437db71a94380dbf34c362206f5dc8e1d4a6d4924edd04d39a7cabccc602b6c6e0ce6efaece8b2ba46ee7e7f615bb6d240df1631d162f69cd4df833d07e732d3f81a9fabbd4b773fb18476da4eeec73fb89c83fa96efa7e0c0a6fa8f41e1bed9a73386efd4698c44da9326b7e5401b898ea41d0a93d37114ac35ee920dd26676ff6f48a87e73716e4051ba3eee7f18680d16179cf725beee7206e93bc6b7b1ddcb774def8923736d2d045bed88e9552aee2a16f8eabc7e24dbb0f060cfa52f07)
(pk 8 15 0xb61dabe32c637f0769abc9d46fe0fb32d0ec6c2e9d7f029a4d80e4c2b55724b116b9b33f612bde736473fa345d83f2d11da4af43709fc1a1c31336dc936073fb973cad87b0dc4a34f8c11899b7991cfc12f77befe0b0765c8545b37073737c2c8dd7217759be3d7076d1380e45262cc499deb9be731784e3772e2ccfcc6dc8707b9df57dfc94d2457cca1c76c7451258da36cce8dfc181d6ff401cec259debb7e01c8b0d4eda6925cd77)))
(pk 8 16 0xb72d01cdb256d0d89d5c23f39eefd635b2dcdabd0de0e10d12eddcdb6e2bbade6db9c22f0df9c49dbb9d9a5ac236d260a0b4903b0e0e116eeb70fb0a4aa46eb762c5c7f2a861f616e4b40f6691c73ad4a69aa5fbef00dc45774771b8cb4da1b9d1a1055bb8ad985a7d74132051d4bcfd34ee3848b12e5bbb96d248ab577717e9b6dc57ff4b62276d5dd8dc471dbb70503e0e5771122d6ee2ddcb603b4c892d17a5586cb31506f85ce253081d25b91385456d9f122cdaddc16fd9b77c1cb60a076136af51c7e95b777a855db3454dc2abb9950fb74b)))))))
(br 151
(br 185
(pk 9 17 0x394a12c49b85e4b6a6dc97fc0a31ce46ab58546f9e754a029a65cbcd8e7275a93f16fa442ff398bc35bafd8e0910bfcdc5e3ec5e5ce2a3caa19231babfff5dcccb759c5c9b2ff2a8f4971bc557b51a972fc371956b5cbdc1285c517f4bbfc8a3bed55a11a52ab5cf3fb015f66e1e66e46d6943725aef8a0febbb6fe5b39e1bbdccf210fdb3c4d73141d1c63dfef9d76399b3cc83bd4862848fe76bb91add54aee46df34bcc65f2b3e7a506e696fbcdcb7cd4b58374a2b197c8b28d0dea5b71ed95ce19b3f87e84f5c7f469257eb9cb09992b6c4a59cd763b667b57b97fa59c9295f75dd2c136ab0828b9aec27f479720a579f63faefb23712a24ea0a3441fae335972671e3675ff435482474c5b082a5396d8464a3f6dbf4e4f635d18954adbcf3a8b8394a2e44c8da585fa23529f9b9783475e746a6359db68d254785ba45e479727bc26f363fcdc343aa0a1c617639fa523eee43)
(br 170
(pk 9 16 0x20d2f0a972a972758263c308bc565b3a57aaa975a85b2fcd0b4b8e1eb2be048af0a1d735211c54d76f85c473dfeb57062558adf17e5a559cfad7d85f2a2a4f824f70ad5fe4e821b3f856a1e17d3522a8d48301f3ed775bec83a90980f0c5bf4afca8e5d0655048441e9d3b8f73c5dfeb5aefa7017ebc7cb2bc8e2e69fecb93f985a73feb8fb6792f08bc456eb652e5c8fcaa2b8f1ed69ccc5925a3cf333c727591ccc4d17221fc25a70061e5781e5351e2e12c247ed3ff8bf5c61d39f45f85f09784b7ad1e5cbec16977d617dfe5c9a855a75dc860f5e2c662ed6ecdc4f7170cfd3abeb4722ffb6108e1eb75598a69fc5fae09612cae139b4eb75b2971195b2a133efae3c57611c8bcb42a01e12b74e4ba912ca5c3d5257caf54fe9f6551651edd8f44c1fc5c5faefb548a84524eba93ac762602ffb56b422fd99a82bc279fa6820c679e4552b47ba7aefb9)
(br 176
(pk 9 16 0x137c7ad1ee378f63adadc012b66f8a69a3783ca6a12b9a93e5becaa57ab595405ce8adeeaee4a7a85422743aa94de3f0841b558a19d36246b7c9a9f384bc2be8df3a2b1daab7c6e0d733c2d34b4bf2b9924b14b4d98c885ed02ce9b89f2febba5ff16c2e9041345d85e8674e8c7e5c2e0a2d7fcf29f375776908339955be3836577c6edd7c1b2b538b8445ac0bfc2d343e656bffa709812eab397c66416916a92fe95c72c7173f4fa9d2ba34325cd773e5aa5ac510a5c21d58a096b8b4ea5f8b8419cf2a2fc2f874e30a569cb901e96b2d52bb3c9d47510a5f8946f7cfc6426faac0ec4a50452d77159a8b79111d2b5c765c9d7f4345726794692c76754b84e4fd253a828b845123772d1e1efcf1d86d29ef43cadb5ff72a5eb72183aa4e3a252add52190df0f5507214b4b69f3352498d34d4aad0b1ce4b4b697ff77)
(br 179
(br 166
(pk 8 17 0x4a4b493b5bbedea336fa331d6775f9a1d26288dab1fbe31f14437de9c7fbe8d2832d38b1eb1cc8a97227552f8ece21794f70cff886e5068a0dfe42d2c76bbcd5d8a2ced0e2b4d22ae5acd58f4a1254b5cb632fb0adb9b86e1b064aa46c59322e389612cc9bbad1e2cd043e4ee3c13e8c9a34f82cec6e92434a0437f8ccbf4b0dda521a3dee762cadda60ad48b7370dc6a09633cb9bf5e84253f94ea4ea5e6374ad3fdd77)
(pk 9 21 0x1f7761e769f25a51ddcb7b854262b1d4dd1db6aee1721763fd0429409254649248ca59afc345f453524ec2ffa0661264fe137d8d5f18093199099727f698af7c884c633d2af91096a3c9fced2d77e2b71fce5a347f5e465f51e130ca3ca6908d3d62589486e584dfe484ab7fb0484cfe05deb849f294875dc5b0e44ad16a8d354a499e2a8de3c8cd53bbc56b1189425ebf4637470cff63f7c1bbe44cc6463f75d543151f420ecae5547735777179a51f2c56abf7dcd6fe5fb937c6b084ec3c6b086762fcea92090bbed183b2abfd68ff0490bed4bdc3b75f8fb59c7697d52ca8c85d061db4e38d7f70d7672dff0b886121fe95beb382d5c0830bec75b09b3cb4542d638be4510a5ca81315106cf4a3b4afd87bdcb46b1456c64978b629a497d702a4bf62ce648bff528e2b818bb385c27aefe6e6b8b64338becb8c86968bfa9075fdc68e89fb0d88795157f9f6a91d7f638bec19d6d8e17e377d9f637f7eb9997264d72d8c34ecfa3237fb05e6e0f5bc5a419274d3195e7643cffd0132ba77df5cd7086c709827f6698f4cc13728b9ae1925218454ebfd1bd1c7bf6b39b82fc8363920bdf9e437b9d846f494771fba9aefa7))
(pk 8 15 0x21577fb09991ae677c4320cb4d61769dc862aab6ea47da7cc82b10dcb0a997dad8ed24df770ebf5b52e5bf7361c835f9112e532bf6ce1535b6ff48c4d01829a6920cc156b585b371a89ef8fd0724225aee43326b04cbd6bc772ff18e8deff219adbe10c8e8c172291d8e41aceff21a50cad5fe46b609b15726e6f8d0822b4bbb1d6c94b9326b35c2e190ba8643cffd09444f45a95f5c0a85cafae6e02fb921913234d2d130c88c7a2e43cfaefa77f)))))
(br 179
(br 119
(pk 9 19 0x1b2c310c831c826c3478215a1f4de3c836ccd86e4d929cc4dadcdd6abb88e45a3906faaf3f5486b606ae0eb7372351d2aed8cdfa2cbe4a32a2a062f6c7a7519af41369aa0be495b753c187411db8df54ae4a33366a77e70663b830ab344082253e863a28cd9bde88f0c59bb66a49d6795c26496a69ce5a9ecaee70ee1ea8cf3bf71633c9b8b2e2c3a5a1bf87fa9207bbb49d5087366f7a08a26e2ae58ee46c7d4e2ad815b7e476e03ab68d07b7e671edf0d1474a19e59a3ba3cf7d496a5a64e10cd6c35484d02765f21edb0dfa24a23257ab0daa1de0c8a0dd9faa5705fb4ed64da5528cc0f1475a68cc3ae5b5b6ea77e37f1e72ea495eed34599e1f2aedffb8868f3715c371641e13f747886766fc78c10f7f9e1b80390899d5ce21abbbc0d44d51d2321acf5dd2610cb42ac62ccecd03925dcbcce43478219b1c89bc574bcc5f4eb970790d1fbf3fea80c15837a0b3cfa99c8d5c8676946623dfa337a89ce4ae4a7c8e42a1cab8bb26c72251fb974dbcc867fd5371d48e3f0ea336d90c4ffa2b8bb09f54dddeb609b6583899d1e26f337256d83e5a506cd799bb58edb2db9b37e37e7eaee02af9e2dbb99cf677872d2ae34fcbb492be77e6ed68ba92f)
(br 127
(pk 8 16 0x355ad47f5dd1e2388e3543cfd5dd2d529425e191a25f21710c154c599e1b8b6f8b2dfbae3c9fa91eaaeeb23679286d1f5dd5403c2eb3e1bfdf6945be7cb6eb1fd4e9c14d1a9fd8397e268c5101bef470f3ecfa8cec4ce070c30e87b14fc07235e4132ee4adb87d86fe6c5bdc8c0f0189ab7a81a2ceec630d89a4b413b8f1fe55479640878a5a7e1b7dace7d886952cc503cc61bf758b47862ad6ab97cf626dbcff79486775dc62a7d1e7eeb0aea3b3e3157299ecdfabfdd77a9459ac830aae21e0e51adc8b2b0987d1d95ec86c0289d4534fa4ceeb8fdf1922c3c0288aad9e1547df713e8ec75fefc7bed1a5017b2b722ceb52129930d7c83c1213ca9fc077147fb790c590d75497612759fc266bb27592939d48baefb9)
(br 123
(pk 8 16 0x2c6db4fcbbec94caae678dd86b56a2b9dec713a1d5bc94ca041d512daad8cf4afb19b4e7f5a8ecdb2569cfeb5df895f2b8b4fb6cfed380efb2a5ec3507edbd55ddb2550392801de5f39a0a674adb21b4e76ae69cfe4a4a2e5c427c81c4eb50f56a95a73f9b9947ffd5b2f04de0c3b32a8eaf26b2a4941b00e504965a6ff66d90d52766b572f5aa2c46f706f317bf8b22ba3d2aa44a19e082a1bd52eab2bec3fbdf8b03b864589adfda82f5bcfa736f955d5fae2d901befeab8edaf42ed97f00d861b5e95d1aa95aa869345bd82f7f7ab8b0db28d54becdf4695c1ef37d86e0f2f4a2d39a3c95619f51677b9)
(br 111
(br 157
(pk 7 14 0xe6227490da6b174269319cdfaaaf7099f2137f04aad4176a9379b3d37f16574b860786dee5be97ec7ef9a56efd0d8847c6df39908d090ebb8252810abbb55286c56134921bff11061315df5d54ffb212a4c9a4ab7647be3548437bd77d27f0951ffae68b)
(pk 9 17 0x24ed895a76ccdb4872efeeb10724b76c2363bad063459ef8d5dc5d290c2569f42ff6c8cf133edfed947a0dc40e7f2d19f339f43fd6f437d69a69a5bd68312f8b52ad2d50e8ae43cb65c5fda72690d6c224dd5dd2bdcfbd38ef7d99423fd5772beb8f9377e9ae57f7711192fedb2238f5b0383aadb5cddb224c20cb72bef1598f4ffaaee15dae6506a7d576b91f2f9c8dd29bf4ab412391a7c1fb49b9953faf26f315dae3a9bb3c5d88ea4c3d01a2683ad7fd2399c0be2ab37328fc38bec9a7dcffd5b4adb21978fb7bcce12d0d52b70559deeb65f2280ab9776d88f24d6ec795b729b5fabe1cc070dc99ec373369d2a329d5c1b1d7d9ec4d58b15c4d4b57d9fabae1830269b98fe76ccaf55774682bfe881e46f3474fa538b11dcda700e2169e532dfdfb3ed52db498ddc9bef5dab1e1f2c7fa8915d8a0ae2f8c592aac80ce6d5e72bed515c8e6726a538b6a8d57174157f5581bfd1f95c6e66ddebb6c865e8b))
(pk 9 15 0xdc8dd445e77117e39f43365500946f779b7c7ea9315fef90b2f37f90c5e6eea18771baa4aa9208863f07a9dc310c7ef3374a4e549fa4aa92f5b812d2a37e93bdcfe128fd2d1e2c90d53aaca3bdb2ffa1a0dc4db9b57cfed51c7f4628b3d061ea555f1b61b7fd5372186abf95ce20cfef32a8aeefa181daa230316ca885d4dcaadb21979ce33e0c425725f55493a8aa5e1577bf7582add8f537ace1d753adffcfaad3959758f5d4d1a13a9b8abfa1d6ab7e3f56ed93ecaad923bd63d69c8f152a4e3a8bcaa46d918df6c356f4304ec338be742d92af58f48d2bb97b009744af9781c75b0c104eb250e8b3e286e945e59d6eaae73ad7c17b8afb333287178ad56653361e4338208ebce16407274dece8de77bd8bf25154948f545bdec8c95bbc50eba24e32233faa4c554ef8fd5b9fdf243c4737cbcc8d6e4fb9b5)))))
(br 183
(br 127
(pk 8 19 0x3acfc953f918877fd0c0feb3b00cf4d5e61c7cb5d76e046d999d6d0dd6d752e771e0156763af7e2694d2e5692a50c3f83d771bf4ceeb7535f2a749d1dd7702acdff594d5a6fc3667cb9df8ec1d5abc9982dd9a1e0f521867e9416cf99af239758896ea4238f57700f14d9f2e416a402db85c558686e3d69282fc3e22b392c7e1803b65cb8f255b03f0f4a5796dcb2312d777ba5ba20b9b71480fb0d75f801b6e17315339721f3d056831e9f08a7caee06451a9332507c33113d03e8204719e1d2d2bef0c10a97505ab6ea925ace4ab75f007333ea868923b35b2722a3d186df889f4adf6eb04dbace172500a566a6cbacaae5cf9282a4f829ecade61ebda907c440909f5d77f92708f2b67961af3e247efbd5a461a57f7b8764b54add17b9)
(br 123
(pk 8 15 0x3d5776fc314d42a637aacfeefe1323b642752f66d384c2f3a4a8852adf66d6c9febe36c4533a7c15de4b6c85cc81de3b3d9fc9bb62ed72fb18db7e40e6dabb8dc7e13a873fc34a6d3eb640e2076d254b57814fc5e555774a136c80e6ad97babba3dfac3251bae403b68afc9381d14bc6f59d6e4d4f897298e47a01379c7aac29c8e2da6a350e4d007269ffe50e42b647c0a1dc3a7d1a0558e3db2ef2f459c42e551395dcdb6d22f50561a374eb4ef9f70c74db44954f7a7177ce61ee9f0dfd5f0dcc6028dc7fe5a6884e6a1865a6e9d17b9)
(br 115
(br 157
(pk 6 15 0xc8b2131ebf419fd09f157df2d21b3df59d145e7faf539b4e3752ef96bfb8770f8b39d4b52c4a751be2efb4ef9c37f)
(pk 9 17 0x1d95ab246f5fd6db7dfc723769c7d36b4e2386ee3f2f3391e8c9c47c918dcac36fd1b2a5dfeb2316366fa482fe5cc6f69dde0706788e40e719925a5f26bbc725e2dc7eb97db64257dad959d6e2f36ed91fe86be0dc8d0ef76cf5a583f0159576e7792ba684aeaeab5ec7b64ccdb48473f92c071dbc78e5fa07bcb55a469bf65edbce6296e23c3628ab64236d10bac94adea315b33a21015d4c56d3e88495b27a1502bfadb0d8dc9776565b2226cc7e2c80e6a68be1c52e2ffd650fc8ed90ba683387e4a26cdc8c079d6c92087cfb251fd65b257cb9f61b01c3f251f49581a2ad9024e737256cabc3a9b9548db2a9259d30c9b370b93771b7250dc5c9549755fa7e055de2fd6e31e9762a37885cbe22f0387dfee9f64f5d1128b959db22a8a9280ce57928bf7d9d485949ce0fea84e3d86f73f3986eb703b64c701c148cca4510f936736cabc3f39b6419d2c17e7e9b2301caa3a26d3aa97b76c8afa8277a3f5ee6aeccac3601dee26317f552753f25906be38b4237fd4d861f17bb665f84caa258dcd34aaff0a6b225907558a7e579d67d7dec84ab291b6b76d10856b9ac8ddd6172eb7d887976dc8207f927))
(pk 7 18 0x1282d3754b6459356fc3eb46e4701d9a731fa976a8b737199b4078675af8e41fbaceabdc52df90a07f524a73af8fea5fe5a5b223c2732f8bf066a7661c3d52ed9c35a151641b9c0afe40aea76426b494a68db2c81c96fced9d8cca61bb646af523c6bb336b891efd5777384c329bd9a9332f))))
(br 187
(br 127
(pk 8 15 0x10b4e2cb1cdf0ba31a82e46c744d77024fafb554ce2c9f48dd61ef6a82e584c8f7f82beea405e3c2426ffaef6e05f335c92a133e889585dbefb7599a7d15c0f1a8af4f3eeb19a6a0f04ae6a44f8b2352e6a59e8f02f9af5d77d90e585254eac1dfe267c37d9998759b70b763236c8fc3c362b3b0c37d853eba9ac1cbf0fccf25b1c15a7029f8789a3fa33b0865503d2dea086c77c95df68773472bf774a6c86a1dc7d35d99f0ea47ff27cfc9f3e4a68ee2b0ada747028ec524ce7fb21f523ad1fb29f4e86c4fa4ffc5bf5b3d523b3f750ec9a128fea4fe2c8437c9da3f07aee8b)
(br 177
(pk 0 0 0x0)
(br 119
(br 161
(pk 8 16 0x733f98381577adf860126335e76921ab81db3fdd1ff2219780790d5d8ac31ac26fe441bcbcfeb390a75ac7f1f86a475ddb643571a72827e1f9fc8a1598d7e9b8f2d64aefcdcc561bd48ebd39c15d1e35ea5ed26e03ddd28cc3711e4da0f69ad63346a533f7c807b2db0fde6d91dbe5a5b6ae358ec468f5e6ddbe5adb637e7f1e42d20e467d5bfd92fa9364fe4a1787c87d4ec9fd1c690556328735d946723d4886c34785907a5735b07d947d4f2cfc3fed8cfdc69c32473f7cdc6d226c84d6629af4ed7e4a8c5451a722e28bcf72172dac3f7cc787ed22f21efc17854fda70be4a57a1e715ef0fc950f2f3216b05f9fb4be70cd76f904b4ed27f5b89c866a0d48a327e7be9c27f917979be41ed646c321779b85)
(pk 9 20 0x3bc05f354af50f70dee420ddee2ceee261eb770dc1e463b9372f835e2f6c86d93f419d5f723b0d6e89504ddcbdddc48d1e1b8fda686437218f5bcdb6423371f9410ab6c8ac592dc3d165d6cf37d57123c95b486b632a0a3f0c7131e77be48410e566b5246aefb2026d620ded644eff34dc6f85257abda0cbf5333bcc4cff773f8a925236b0db25d98ac66fe0ff96d1fa46d39b8951bace870a3b57733d1a4615f9d4bb48fcddbba56d90cbc3d024ee133eabb8ddc3dcd433f4b8e3d9e13df043478235ba577694c67fe825bba3707db1981eaeeeb7ea36a77ec32dc0923bd4951aa4c516fdbe2f370b9a34d1eed5679e9f597c8eacc467121d5583bf4d1ee542c9534cbef334d098879557e5ef061d0afebe1569a08a22af37b9babb8988c54d7bed92abb90d5f9c473dc8c1406136fc795d5dc2ba1d9bea4706b0e8f0b53b24e45))
(pk 8 15 0x21db6bed53595465a70f76d8f3a84c4511c895b487120edafcea137793a34d2385438ce25fb9a3abf843193fec8cf21bdcb6c330dbf2db96571abdc1709bda0d9a3fe912becbdd9a4b43870a9d392c9b3d0edf82cb66df752a9b6ddb2149cfb39fdb4d57769cfe3f6c84ce94dc73db19a3486ae9f6186dd0c66365a7a18cced5d870e03d1c3b1081e7543d4a3cfdb61a83df7ee1d4bc4e1911f14433f370a8b37de6c72b928248e8d54b771784599b54df0885c254b19df7f6ee45823b31edfd57730fee8299cb657d9a1c38a972db28f8ce6dfb815c27aa17df7f179166e1404dfc977df2176ee7369c04766ae6a137aa3586fb0d5f7a7d924d0e5736df4606fe2d62d26aee37199351677b9))))
(pk 7 15 0x4d2e95d92a9d4aee357988613693f91ce6f707d2b8f1f6a764cb771720a852588bec084ee7e0ac3d66bc88cdbcb85cc319459b1601c65165efeadcf2f3a0068a8b766b682bdc03a5666a95c95efbf98f0b915047e42a9d8faeecf0848c951aabb856456174690d1e4de905592be187abb9fa527)))))))

theorem close303 {c : ℕ → Bool} (hin : Inward c 3 false) (hc : Central c 3) (he : c 278 = false) (ha : Avoid c) (h128 : c 128 = false) (h130 : c 130 = false) : False := by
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
        cases e138 : c 138 with
        | false =>
          cases e137 : c 137 with
          | false =>
            have eA : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 148 1 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            have eA : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 148 1 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
        | true =>
          cases e137 : c 137 with
          | false =>
            have eA : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 148 1 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
          | true =>
            have eA : c 148 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eM : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false]
            apply ha true 148 1 (by decide) (by decide)
            intro t ht
            simp at ht
            interval_cases t <;> assumption
      | true =>
        simp [e130] at h130
    | true =>
      cases e130 : c 130 with
      | false =>
        cases e138 : c 138 with
        | false =>
          cases e137 : c 137 with
          | false =>
            apply close_prescribed (l := case_3_0_3_2_0) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_2_0, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_2_0_closed
          | true =>
            apply close_prescribed (l := case_3_0_3_2_1) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_2_1, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_2_1_closed
        | true =>
          cases e137 : c 137 with
          | false =>
            apply close_prescribed (l := case_3_0_3_2_2) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_2_2, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_2_2_closed
          | true =>
            apply close_prescribed (l := case_3_0_3_2_3) ?_ (not_goal ha) ?_
            · simp only [prescribed, case_3_0_3_2_3, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, ej1, ej2, er0, er1, er2, e128, e129, e130, e138, e137, Bool.not_true, Bool.not_false, and_self]
            · exact case_3_0_3_2_3_closed
      | true =>
        simp [e130] at h130
  | true =>
    simp [e128] at h128

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c h128 h130 hIn hCenter he ha
  exact close303 hIn hCenter he ha h128 h130
