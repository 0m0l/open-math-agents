import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H1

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


def case_4_1_0_0_1 : List (Nat × Bool) := [(128, true), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_1_0_0_1_closed :
    ClosedState 279 (0x40660100000000000000000000000000000000, 0x400000000000000000000000000000000099c000000000000000000000000000000000) :=
(br 104
(br 107
(br 151
(k 7 13 0x2f6ce9e22f6384c5a6e5f4648d918a3ad571790529522f2758cd18e30470af60b75e470ae2a696d052a9a5ac829950fa2f25f4bf9772d6584eb2da3842a40471c45b97b29a348a913abc8bd5c45ecdb322224628df20a348bd3321722a44e8971b67082f6a6af2714c959d51)
(k 8 21 0x53543276364a4850cc30a936ca885e4be9412cebd83f2bcaf6a696113b29a584bc96b2a46c98636d712942dc19d5e4b395d2fe9d87b7ec2892a16e54464816e518db0e23057b2ce5284f9511f5051772fa5ac9d9850c72ba1c5413425c4e129205395e6d97d2ee5ed5130e2c4710f65fc5f98f18a7580b963cc3152254bb9e27daae2ac6782f6788eb1c2ab869819ebaaeea1ac204a9e238571031d4b584d8975382315991722ee5d5795742e4528b71125dcb398d2e25acc08c918a0a96cc0a907e529053c4668fb18e314758cf5ec31e27c67af615636d6750d7953404aaf6a699e59cab8bf2de27c618d934e3ec6f8d30534528ded28fb0758df5346094b18e62817a2dc9f38c758df15630cd35ac54a929b89d85b4a597b5ac6d8cf0bcaba5345c5514ec699c62acab85ad5b2ae36ccd9d62a507))
(br 103
(br 151
(k 6 12 0x14f1d64dc0ce992b9b025845c97b17b5e454a9a1633ac608eb1765ed79166384548c75c45c81be3ac6293236d6d192a98708c92f2254528374568c52da4b8791926f8bf40d51)
(br 131
(k 6 17 0xa080b557d491ad9d0aa0a52dc53caf8db1464ec7f5e414a304568791823755f2a2498b112a65c5c8991fc264c503c96a2f25b44a96f306a485518a2646e816a3f8c93820fe3246f24c6da06a19be2ac5f8a9)
(br 155
(k 7 18 0x37c75af25eca18b31523855f01ad7e4690a2264950fb0f236cc53422d5791c22a55d29632e5ec5ec708a9534a597f2be644c28d92c6b8816aa59c22ee5ec0d24a8b7794bd8a313236c3c8bf1d61ca9a2cc6e8a95e42ba5ed971d67d875875af657c6ea86b0816f534c52e23645a8c1a8616eaf9be1435342d4a197957ceb1c62a549)
(k 8 18 0x498bb32ebc8d92a65045d9932de4ec6e9c5172172bb8991dc598be97927638c5c82d49312a1b4c9166264a704d8a9ba61249598d34e2c44a9ba384648bc8c91b21dc3f84b1c21cc5396a2945c96e30e3849597913e2822943e85917233a1f4e32d454ca486487924c958648b92922dd030a50fa71b1a0b5292a88b114e29427ce32865f4eb25c544c51221b4548b70d64c8c91726445d8b52c206eb1e58d6129a324628828c52c640d4150c6642beb6a92684a69872de5d4be99109718e15f524be8c9282d2991314b082da3596e5443145c89957426c5da560b525c5395130e63c63a06bc84b8b51727042ea5f5612de574b6aa60bc96a2943f8a724c5784740c6ca866f825c0df25d5f76426c618b918e3246d31e6fc037b1e64df508e2fa64cafb6661c392dcd2af27182da63d7740cb78584a931e5b5530295431761e42e89318a5b5532a21321e45798f172818a0951524df3ed4f))))
(br 131
(br 122
(k 8 23 0x1d604934c3c8a935268434c95aa26145f9492acbd8cb1430c6294be9791325d49f27605acc72ad6728663c4c93b53c579ba574a494d2062fcaf80d58d6bc932a792b16a65c9b85e54f5dc598a712e0fe25c648a90bdb4e524648ab3b6634538b5654e08b957c5f9a63144f96e2741522648318a0a488e2fc538970ee5c5792a260c9b95f12a26e2bc15228d79382314a8a9e3e82dad3a92174bda866981f5512c24dcad9572866e89f30c16e2a469a9a2acc396f19f11625c4e97b2da63c548d92de1fd570b718a9b86f89f02893e0a26f97b60c27c2e4699bea6a861520a933e5ed4d2ae364b6af266437d514ecdb)
(br 84
(k 0 0 0x0)
(br 117
(k 7 16 0x1713021711c45684f8b537263449b2aa496157cd482f6a88c55aca186546925c4e8b512a4f8bf2fe5046284b85e49f16624c3c8e23145f95634d5f324b6855c60c539570fea193e2ae544bf03254d2925b52b0b095d60ca68c514a2cc458770fe29d4337cdb)
(k 8 19 0x1050fc5e96a4f8a71b25f44489114e2945693e1765e89d2063f8c157c6d8c30d294d27c146388a7324b78af8c130c6daa212e2bc61c0e6afa06194b51ba29e2f25d4ae9048770caa494d57cb18db1714ec2f2524ae94d57cc59710a6af25c53b1b658c4759c2ced28b095d18212e6545d979524c594d57c518db14f15129e574a6af29d8d614f2764dc5c8a3664ad94d04f8a32d45c971122bc8a09373647d2dc1f417b2ba5c8fa63c6c8b557c238a7146698524b898d3825fc29c599672945fc4c9cb3926ccc998316a0fea49c127d5f01a57927c4c99f1b22c53b012a2958d16a54493172af8af9514ec958c73246983824ec5f8fecf8c516d0b932aa1b1a16750c628bf364ae9b66f8ab))))
(br 151
(br 168
(k 8 18 0x7080e2294b0af22f4f11d6384db016e6f9322a56d1c62ee69c368a32ae5ec4e8cb1523ac558c306f8cb2f6d59c132a6daf2b885ac32c5baf62acf11c23345789105ad7913a3259b192c0af2375ab2e2224db8c10b6d786482d6bc96e4146498ef383845b8c92e5d538671899044b320ab68c498552fe374c90c62f26d8c73ac324324294708c930203b9912dd9b306d488b7e42f25dcb70d5932828c979cc71b6064af26d9d66face2c25b4604be8b91926f97f2b60e1664499b92fa3246d9d6a982dc3597d1b136c830e796f18e519921b3204b5859d991322a49d8b92da5b9c22fc28c324e10f61c4538af0910324a70aa7143896d2a45c9615ecdb1827a8265f50de0bcace5b96b14a2ce53cc91ba2fcc737d03)
(k 7 17 0x16eb397b5e4448a91b656cab8eb0bd02dd6732e1f4a92f26d8a30e14ec63837d6d30e0abb2e5b8df59cbfaa638cadae217936cc19b32be31c57d9b2ea68cb59572c62a4bdacea795b0c754cb698b33ab08a98759a51be5d4b88e3206dc94f2ce6442e6a985495b1d6b883856f584718b9322d49950b3b2e57c152314669b63ad7b5e54d))
(br 155
(br 164
(k 7 18 0xa332aa69a618a2a45b97b0578b73d47197b182c785e56769c59c3b9791667b4718eb2f6b89b63ec28634cdb1323046294d32a70d672c258cff9a732e6f8b518e38cbd8bf1f6c18294df9672de7198b1663ac7d81936c47f30e364b70da34c0b5074b08c730e2ccb765c759beb587187196e1bcc59431660b52dc598c937c5582865b9be38c558ee0bd6345d8b113655c16a718c32f250c598eb2ae578bf16b0b38fe5b9b71d6324df6555f)
(k 8 21 0xe0a56af96f3241be5c9951922ac75880c9d99b6347d96f0617d478a862a41b65b8eb14ebd8bf0e31be3ac0b738c7587e4e357cbbc162a4950df1b66046f8c92662cc2c97b7e55f3265dcd58eb2aed98ab4ad791820bbb525fc991f638cd08db018e2e4df0b938c7d92a5b85fcdf31e5d45f8c7186684548fb4140536cd4d0d25d4719b62ac75af25ad5d0bcb625ec588e318237c6d96b05f9521dcbc85b9f63acafaae0fb1d62a4b9b5206f8e37e43896e30c548db382bc9915342ba5ac6c8ab34d4b5c45a8be8b71865ecaf9570bda9a3accc96b296f2816e5cabe37cd59850b25dcae83a2af9972fa574e341455812a3e85acb70e4d18592ba36c3897138c2ba5b95f2e26fa9a55c75af21be774a595f59c14f5acdf97717659cb89572dc53cc194b37429a5b9be2ac759f615633e66caf9be63c758a905b8c6a9a5c9d72fa6d8618db14e5bd7b0a68e118e3ec75b1e37d5d50d61))
(br 111
(br 167
(br 91
(k 8 17 0x1721322c43499119277c70ace136a48c11b22921dc254d995d1fc26cb38dd38c172b39af16a34ca195d136cb8bc97d2ba99abe4ec32e31cd096b31a534708b55846c94954c5f55132ed895326658cbb98d0999496354d15a1612a65a97512b4cc2b44bb5e4cc719c1654ae977382bc8d91f454d4317e2a6524e28610f6574499333ec7f7d43eca88d32765dddf0bbaf2698e31362fc7d88b2a6ae96b0bc8c557cb5a56365b31a91b260be635e3ec6281a4fb59c648d91611baa98b502a2cc8fe364bc943654eb9412c20896644c9491063255357c1a62d5791123246c98528254d3b2ec2645dd5115a534a098f30a0d8ada5acc297957ca68c7525a5)
(k 7 13 0x18a50c415611b25242fe648e12ee2ce5fca1be22a2634315491b24ccb094375d5f0b918a2ec5a8635412a252419cb557c1c89718e26495266648bc94934a31cbba0a3049f15118a59c1795358d16a5f4b59932de4cca89921671ec2cebc9517645e46d4153b))
(br 179
(k 8 21 0x6d8b75442d65b8c557c82af205b906324db0b88b70fe67d512ea315536a41fc6c833ac5b0e5acc096e2cc758828ee162714648971320b4758d931a16a3345684c8d91163346f2dd950b7302414b09e108219d1fc5bada075b02df98718d30e5b8c0a0a5b55f0cf8c917131cd39956041c56fcb88bb27c6db06a8aa6a483258d0fe2d4f88e11ea584324b09019614146093e3642c2c395131a3840e6a49513ae5f4ba8a53240c0a92c68caaa232c75975324be961029b3e6350527c6caa60de374b085c9953025258d1612d45e4d91951725b47d8d95dc384a695f14e364364638dd2a25d857d611970ee2e5950b532a7d8721871bab09516fd532dc29abc94930e5f4708c909f16d832ea644c097916e5f4bb96d1c2414e0995634524d9034a35b5e11c3b98760c2187f16629ca68e13acdb50c176b08db1b22c25fce09052ba5e46cabe325330336c6af2a69332ba2d53b)
(k 8 16 0xb961ca885caeecc96b1530bca82524d38a094915a5a92b1d64cc9714d2a261412645951524c59792564cca73246c84a99d18a304b889914a1742c25e5410588ee29d492bac38bc97d2922a6634b694d326d38990fe2fa5e46695116a324a6aee4f85ccb6b32364bca768299719750c82ac2534a89d319517227d791c25b40fa44a92039972655790950fa2942eb323846281f86332a27d496342865e4a88e1664286b09791ea2547097230e3ae655d317e34c33e2a93e295496c42c2448c92a2574d88ad2561432c6324df8c218f5b4a89032862a2bc88965475d535246096a28617130af484c8ad38a63c6b03a32e7ecc997104097ec6baea48b93643323b92b172314c28ae92b192e0a034ccb7)))
(k 7 16 0xb58254391aca196e29c4e8b597d286618c534c589531960992c2534c89412a6558c31432b6534649c11565acd33846c8bc815e5baf252c498c1029abcb5e5b8e12c252d670dab59c613263c6985e4c7b7a1a4a99f12dcfb)))))))
(br 94
(br 164
(br 117
(k 8 18 0x5796e36c62ad60d7ad65b9732f6544358b13cca1aae2a6624bd903b5e4c9b32aa67ca09951622d61bcb98bf1ad5042095116a648a08bf38c53814e599552ce5b8598a13cc29c5b8b10bf3ccb08931c4cd57c9585f83122dccd2fcf310e24c2dc4d93e12a1892d45f9532c2284cd15eafaae7b80cbba2b896e5cc2baa6b1e3dccf16a2ac0d30debd87195e11c6d87314e6acdf96e2ad6b13667c312da9970bdad66342ace496aca81cc5a97316267abaafa6e0af13e55cb1ad636c4144a9431563345ac9f0fe5746985b8ab2ce5ec4f95d1411a65344f95d185c10e32ce29a6687d15a2fc624b898515a6c85b9a6caabe28d07)
(br 121
(k 7 18 0x29a5099ec699932a6141af614c73825ccb79b25845fa9e07361c314a88bf55c724f29326842b438ba22058531a624668ab05691230e52cc69832de36c7329e418a78c50492be22c990c3abe18aab98f2c6c4a0a6c8a113e7f85555f2de5ecb08aa9862dc704c73dc152544ff2f62dca08342548c15bc6fd7314e2945b8ca85495130c5b8554d09525445b9f6b88b50b72e636d4118709f0655873563edcb14c62489614a88d78ff5cd6b55cd7)
(k 8 23 0x1bccf0ca91623c3d8c51420a8b3ead93718a5588046f30d6b0c731a16b22c598cb18628447aae7f809563414263cc3af631dc12a2664b799e5acb396130aa785b9730318713345688715530c5babe7b816a5b8931365bd5b19e18d32a5857b30a5bcd396b2cea78f49cf56ce29bb29a58cae98136a2dce68c330e5c58d2ba31ac0942e099931258414f3046c8ad2ba5b89f19ab39850538b526cd999f18616a22cd28c32ba6c4a696379424cd699334a664b399f36627dcf372aa830cc119267c27ccd17b3646980e8cd0e25aa62afa0e36c2de53c08b5bca79862b4518c11b236c2baa68a73062d4cf2357b16716a53c63ca7ad65b85acb534c31ada9e52d65c4568325b517b5acae8d959cc28c30c1075d8958ce28855acb394d33eaa8c086c9cf75c569ed35a16aca8bd8c1574dca62afa6e718548544ab0f6614bd8c507221c61ad6284fb)))
(br 108
(k 8 21 0xc22a469869794a18a993220e35c7119a6446a4a59951a65ec9984ccc3ace30d435d4608bd8c5186304132ccace52c0bdb5a4cb3259460aa62e5550db18732e26c5f9072569b8c708f31630ab3a960dd59d4305ad854dc7f92f12f2fe71b0e3acaf89918e3fcc2820e4bce34ec598eb26eb5825e57ce31bcc19a318e99ace3cc679435558929e56c27612f3366d97719e4ed371fe1fe35c678bf0e2234d0a9617b16e4bcff1d64ec4bcf3265871a6384ad84c5533125d49595b12b52c3846d8dd2aa38c838c12be2653730c1d63c451b0a2eaaa8c13da1551366358914e3047989915a57d3b1fe32ea984dc9898e57ca9a9656d6b02dcaf8e118635d3725e654638ff55c2be7184dce32e62fcd895f1323fd9906db12788c1555335c40f331cb18cf5c4bd95329e57d41)
(br 100
(br 160
(k 6 16 0xc51422ccad9510d2314bab0a184598b9a9a2d4a89c214d166d89e1392664a89d67b8db54c838e3050a9e0c68da1844e8b5146838b597b0c25454f38c142ad86d57553cf71b6818f1)
(k 8 21 0xa18a193b04dd5f59d331a65ecdcaaa03fa24bb2b589d18a2647597b37225699b9a554d4a9a30e1855ac3c4a74dcbf94b16a50c2a46983dd7338cb994b61cc195f18a3744c8eb30a2ee1ba36cab99f4ecba9375ac3ac2dc4bc9bb9e22cba8a50b268c639c62a53359ca180b508c5f89b4ece32c634c6e8991b650d0355408d38c678d700ada86b98b28631d332aaa6b121e20615875adb11323c4538cd55cc09430db0a750ca592b206ba95b046af631454833e7546398138c6e8991e22a5892ea3fd672a627681aaa9894f165167624608718d727650c07a57759d89132da96a56c6eb2a0da9c65cc3fd3132ab39cd2f61554bc7f8f72f6d689b025eb3b122b4cab6a136aab324ac56c312978ff15a3dca684bd89555670539c665c6ba064adc95ac34c788b397f286ca8e109519a4ad6553d51))
(br 92
(br 120
(k 7 15 0x2fc2dca08c313e4accb2d629c57853d775ece18a32961d4439331772dc14d5849896e9baba698a52a6014d896ccc38952c22dcbf18d15d55ccf95e2aa2ca15e6143f8bf186aa8bda9ac495302b4a715eb39555452f0772662fcc298714d2b4584568d32622fcc398523c2744588730e659fe504db)
(br 76
(k 0 0 0x0)
(br 113
(k 8 17 0x2ba15d205552cecc9b93525ac4eb8a234ca8418911462fc6995a25ea687b92f2be1062dc69a060e590731c6690657c3348d1eeb385452f2963dc828d3266c589b9972b65447b9072966bac218711a8386b8b72b6ae94f14236d4101a631cecaaa335991226e537034c83146cc98d2f6284469633728395b2ca54531039acbaba5ecd197f063aba6b87b19a59c988ae8c32c61ec668db555370aa9330af2356713661caf8bf0a894e8190531e30d2f06396e3346594b14626d070bf1961843e88b2825ac6b8c33dd89)
(k 7 20 0xab14263c3986346397b0e62cd6b14a0e47d8b112e428cb0544d8a76458b315630c65831d4b3fd5d09da9659cad8c340c15d55c8b12e284bb9371961894dca88ab029e3e9852dcd4a6e2d62fcd7574d318a24ca9812619910a24c7d20c698cb142a798916e638d740c458812a60748197b2a44b89b1262cc61823cbf2a62acb38c52d62cca318e0972d659c9598a2fcb71427b9c20574a0aee6bc5891e4bc958bf196638d336c488ad))))
(br 84
(br 220
(k 7 15 0x14e4cca09ae4bc7f8b72a233c698ad0aaa6e56c9995125e3fcdd0589d553c229a958412663d7b0d22a8452ae5b88b5049783eca08822dd5137430a7b9c2295530f711e41c678c514a95831ca885454f2b67b8d73266e8c325e2dc2a630c9331e57c978b71ae70a060c326650c30cff5846292b031645882c49611c23153720e554db)
(br 212
(k 8 19 0x708db1e20a4450aa2842e67b862cc736c498d33144c95b0f10989fe4bcb09872821714dca19312a2504f136c7b95a0822964ec79aba384448db4dca58991466cc678d31c2b88c536a664a98b293b0d71e22fcc38c5196334708991f6ab9074c4ad94f282c28258cf2b654cb099716e34e5ecc288a31408268cc78b72b6665653926b4655512d418e23c709a531eb38a118aa78a59510cb96f3fc7b8d715e2ac9b98359c1775854f40c0cb16e5dca8a6261cc29672c27f8f729e5d5533ec6d8655ed206684c78db20e2aec4961504dd)
(br 78
(k 0 0 0x0)
(br 80
(k 0 0 0x0)
(br 173
(k 0 0 0x0)
(br 196
(br 110
(k 8 16 0xd98b392b0daa89411b63a24dc6d94132a695990ff17e4bc62b0a16b18ec29312ca3fca89995c419e428fb2d6c294316a0b5bd2be3fce89ed2a22ce4ac2ce7f9370e22fc3788a0ecac2554798712825a8da36dd5874704b898503eb4a7149793132a50ca08aa2645ac7d941215750ba85c4776144dc5acafa96b085854b2aa83ace05aa9664cba9ee5447da0630e5aca89314ac6d898a82e489b93b2c6504a194b2be2d42e663c770b541ca1ace05acb5554a89413dc978fb40dad)
(k 8 21 0xaaaae5fccb8b737663ca894d5740e94136a314b79312e62ce18f574b59b32ee1b4ba8cd1f63165dcde8cd35a704a09bb36a2aa8196a15d2ce5a8c31565345f98ea58b59852ca5c4bd8a50c78de25c5598559cb9a762d625c7d8cf0e62accf8a518e30d373dcd70d72ce32c26c18f7256129a6942eeb094d6d4dd89bb9a6b8fa063a6eae8c32625841af2fe59c6f186ae95f1265ac65a961aea0b0a7085849baba2bcf10bf15e2343e92f0538822fcc29fe26e1f41576143e98e2dc3090335ce119e3140a72f65bcc79ae574b0aae4bc959e641cdb))
(k 8 18 0x1072862d654c0da985384c71f633467aa6a78f15d46d829e59d957b5149652aa36c3165fc997646b8e102052f36c7b8d71c2e28cd5444ccc389932641c4dc99aeab882ba788e10e1296baa6e1a65ec999432a27f9074c40639f635ca19ba3846dace5c4af9071ee1ba384af98325e5ac6da060a79fe3840b1714bbb0e2dc5195154c2825a8a32a28197137478832c5d8bf28615353c999415d453cb1374698e2f38a99ba3c4b78ff2ce7d8e12be62c6b8c5967326a580ff3da428d33754f1ae41d4325e3358f016ea99ba34cae8f153c54cc2a5e14b5fc2a66e8e153c6b95f3dc4cca894f3fdbb15525e5dc6d99715d50caf94f4dd61)))))))
(br 76
(br 110
(k 8 19 0x4c41d65782aa75a6e544659071ee4c4b7306063ad6a89854bca584bcb899661caf87d15e3dc62821cd29975446298126250cc73fd67167033d613ec78a9e3141712dc459512145844915a081c95114e2825162b09952d41465b85b91665cb89513c4ff0c50c55042dc62a9e7baa60cf31c49824c67aa23144d9ee4bd0313729654475c286c39513465a98515f584ab9973aca58f7262314b9907276b58544628b73fcfb59cb78459af18a64cb38b72a24c52b04993b3dd0362409d9513dc6393126e4bd670b2a9e4dd2b28207319721c6292b17e2ccf725e5d5532dc2561993b0330f719ebdb6609592aab8d69751661c47598f5ecd296e3143dc6392f0f71823ac97b66a892607d94f2eea897559cc296f18a6044c4cf9572de5cce792f2966040414c5b535a4bd5130a315533fda9)
(k 7 17 0x5dc5dcb72960bb96eae8af4dccf9b934c02dd434dd5d2a6678812d641c0af17e31c679772a2ae96e27cd30a6a5e1362fcb2aba3ec5a8a52569b92f33c838812d615f2d631ca19771965b89f34d890a99964dc1775353733c7992f6a4eb))
(br 78
(k 0 0 0x0)
(br 80
(k 0 0 0x0)
(br 204
(k 8 17 0x6254b2f6504f69d92c27b92f5445b8aa94b2a216e24c5d9830b73dc9785a90e2bca59a5544c783ecc70fb29e6542896a2c5432be7face3cc31c6e40e232c128b117eb096a7f981282282604b894b2a27baa60c605d96aaf9512f65acf71ae4bd033740b598eb8aaa544a195f1ab3ae4c4d397320e60c0b70fe31d6b32a2b52f544c7812aaf87f2dc528d71962c54359c2cc979732aa26c9894354ceb0aaad652c4d9411ee6545f85b8bf1d64ccb794f2a2136afaba0b54bc1ba978b529663c9b90717627d5f2760c25c416aaa897aa263d892dd6713b16e63caf8dd0a7aa24ed2f40ce304da0659c588ab1962dc3346194f4dc7985acc735c544206b0a9e4cd2f0d70cd1ae4b8e315d18635c0e9712fc2e6a093716753cdd3dce1)
(k 8 19 0x382c287d23c618ab316256599673dc658584c130225e52cd19870b72a27b85b8cb2c6695432e27f8bb2de7d8e159c3cca8a5650416a3ecb59ee4bd033745285046e9ed302e49512ba50caf8544c799530e6a52f0dd2be4cc638fb14e57470a6e41c27cc1a86b392b3ac3842dcaa899852d513dc70ad63fd5d36a2940ab254b79a53fc5d88f12e029c8327d571334bc3f98f28641ceb29a0b552c9b9ee4ec5ac5b9c2b385ac5ad3b2e6294f740cd70af8d718e734c18bf0b5abeaa94b14d08132aaea769b8334af17631e55457dbb2562aa9b96a2ba6cc9598f1c22dcbf14116e31c958f3374f70aa8a718f5753b2825cc5ad4b2de58c5745294109f40d5f41c1baaa838275d872d65b98b2fe16b16a374d4bd270d511c263ca6ace16a535034bce3))))))))))
(br 109
(br 171
(br 131
(k 7 17 0xb7ade24c538bb33e1835ed492ee594b693b23c26e6196b0830bb0c563437a6ec79730a198e2ec304b494941446b5e25c9f3a4a08bf0dfaee314c1862b1e25c29c649711ae5b4488e90e225c5893e31e5f9d632c14e30c3e9552a25487f18350c658c50bd9672a445895aa2a68116bc95d18625c31e61973324b88b127c5e44a9712923fc154c32bade9765bc1922a43f94352429d3708f0c6b0a2b4c797e9d9b230627c6495d3acf5)
(br 127
(k 8 21 0x304598fab5811ac3a92534eb9c320a5cc5ccc51061bd5d17e0b33345d9511ae17327cc398a2fd410a89432bc568126a099a3045acc38c121c999526e8cb87719623cbe8bb2da59c6f2f61855d1ba3246c88d2a214d2a4a18972f6544b08c71e637429a5c9491965ed5d2d6458364588433562ec63a924bcb794330c575333d43525c9712da25c588172c4973262ae9533923647d25e3866146b87714d2fcc330e2c26e4bc81fc9f12e2fc49843b5230ca92862ec2fca997d31650d51504024b12a09a72865496d4ccf1)
(br 151
(k 8 23 0x1532a43b8ad2d25cc374599971ae5cc60ae21ae3d46c9ff17231c5b98f2aa2fcc29872762ec748314eb18e2ed370578b737e24d3718e5456b2a64582ec2a4568c52a65ec6c9d225d3b17e5845b8c729a5445ecc75e4b995526e5acc293b15a54cb689516261cb097101522391a2b4e68614ec7987919254cd93d4668b888d34e0b92a45b8ea0fc28859d790ea754b8a9a54c5e4798bf2aa5844a9532d65c5513c4a70b92c2324a695530e3a4c283b8bf15a24cb78af1821ea2fc6e8e9176614668af5e42a4629512da7ec5daaa9d8c496912658431c5b8ad2c2bd81ae24ca916e789792d22ec6e8e15c53730c2da5a438661ce9614568bf4ecba94d0ad17e0ad12a2fd3b2aa5b9851553acb6835de70f670ae258533)
(br 107
(k 8 23 0x1af624bd9e23ac798b133e3149f1c22ec28227d8f057952384668de1bf356c793332ec39372f65bc18acf96f1c22ec75ae62982e4548dd16210c638429065a47f36e16d8f70ca699f0418bb1bc2385b0c20de952238cb2665b4af14d5bdaf30e0e92a4bb8c51765b470ae623c075b12374ba9695e4708c48b91e25d5315047496f0af1c27ac2d97b30e5b44b8dd1e63144f96f19a9d85c8cd18a3849da6ec28ca2d6524589ab32e15d3049715e2662e45d97b1c2b98ee33e2f21c25ecb89790b631c578cd1baa08c32d25242f6dfb0e5bcd585d9692f66ad3763c4b9731e6b0811a70949182314758f3574054b1eb0973384a487313ea09a71864ccbf)
(k 8 16 0x709650bb2665b97b166c798312e29c14e7a8e931a3a4568c511681ca1b1e67c83056b1e6342aa0a25c2e4568851625842e4e10f111a7a96e4f9732de15511ec484c5893c4608b306c9d63164cc9d9e223c6096e1bd1cc6189f3142347a9331923746298318669ce12fc4acb99a91ea3349d9711ba1a4172584619955944f8c11ba1cc6c9e213b594749af1ea08b63c5388e334cfb2e2c65ac9996e32e5845f4d487127c30cae9ea3c47582b55d3be67d6550caf)))))
(br 131
(br 149
(k 7 18 0xdf012e1fcb5ace2fcc51a616b34d372e26f8b71525ad9f2ba25cb987f2c63ac5d9971860fac7858cb397225c589be7aa9a61c748b78e934e2dcb695d29a30629c6695116e534c7ac62de27c5a4608cd2da364639be2dc31c6f89105bb5e29c599b27aad6a48dd)
(br 155
(k 8 21 0x54b86488850de274249bb2d61b4d89d23d4b48df0cf3825bc2a458c4f97532269d8907a569356b59776cce0b0a0bbc1e704b18c16255d1a713e3040c33343e9691d22dc8d18e364e309f2de7a88b1d6bdaaa02fbaa2dcd311638c758548795c45f8df07598a5ec1e8532e2aea9a0bb182488eb0c7182694c59953be61c1864789f3d4bc8eb5ed430cd1d65cc698a916214e5bcf518237c638cd1b23a8510c61e46488720a34cb797315669c758df5aca185bcbd863d7b2aa1bcd389f3d4668e330c678bf0b49a627c639bec185a5a91c61be31ccd16e2a46a44586f2865cc5f96f1be7a95d53549)
(k 8 16 0x33c6f8b1302314c48bf19f19e6e85acc098719e538df5dc17161d9f13e6044596959d7b05a1a4cb9773622445b8a91b12f67a86f0cf07d13e1fc458853042d2b69be1bce9574a08618bf0b49522dcbb12e04e93e649c633c694ae9bea685a4bd96d16e818bb2e6244cf8c12e2334558dd5442de34c60817d6f30cb39490c197b2c6678d33625940de4fb1e5bd5d3a4a08b385758363cd99a711665ceb13b0b10d330ebd8d930c06f63cb38ab2de5caba5dcf5063b0e1e4629632de12e03795a3d458ba62e84c4bcb36b28804b318e2ec2e5991624c4b2b2227672cdf9d718e25c635831764face18f2ecb785e5836fc3062ed672f25b4a093e29adea920c90fe11c4fb3e1bc4b8608c50fe0a73246d634053aee59c8312e574a494d654678c531d0337d43)))
(br 151
(br 166
(k 7 16 0x4dd972e6bd85a597176b38bf2060e89aebd9695bc7185c8b12d233431cc68b718a35a32deb2ce2dcf11e63157b19a19a81af25c4a702c27894e9b814e35d7b3c4709035bcaa8b0aa638cc3065cc55ccb095116e2d231c6485e4649724a8eb08a0e1204c58315971c2585d9164d286d59c18b162b498a334608e116e819710d99673145a551081754369711e4df0791612d2184aa9792a41795bc2f254ac22b4d79e2334639695ed33)
(k 8 20 0xb88cf2c66045c4c5861ca72d62ac748cf2a4c08c3624b783d4ab17e628b98468cf0ee704b496e6045f86cada1c32d262989186c28f28dd0f55dcc0a060c497129cb598561cb4ace9d89d8db9932d631d8906b8af71c5388f3025b45b8315630b72c2f496d1143d47d2ac5ccc39a53021dcf88e330a2dd3b625673666e4b785b9753026643f8b11ba2a4b496f5c53316d2f66545b85b4609b25ecce985186555710a71c20971662fc5b9c22b4ca96d2e26fad2a981e231c5d972335670b08c15b4639b130c649550e13ba5dc6b854870af65c475ace30c2e27a9772c2aa96d5ac1032e4b4ac25b4648639693463c464ace6f86685ac66b3658c5c5af5ec64866ccd1ba18e718b89ea5856717e1922e45b8a90da1fc4897b18a3746545c9d92c2704d89713d5035e551))
(br 127
(br 153
(k 7 18 0x1890df5e4c198f2e214eb08584f11ea6bc6283d55d5e4668c95dc1ae2357b10e574b896d17b2e2c3aaa5f404b3757132a6f4d299131e614b48c50549ba314a695d0a68ab2c6549051625e4b88ae9a678aeea083c54d2fa624a0991534c097d35a654ba8dd1922b46c9a93325b5770d757543)
(k 8 17 0x971a6d398f5eca498307897d352654a8a82bb835c6eb861dc668c73d658417b2e460983162788c718aae8588c929c052b1a4391a2cc538cd0348668c54159b3ae70ca68b618332a5c8cd1bc568c918e0ce8472ca538f399f38663b2e13e2cc3b95d18ad48f6ac2419beb386484b97b6745f9710c52b43287719e3749733e3346c9a317e5953129250cd788312e5c45f8c519a1922fc548cd174a765c2f66f4d9ae623c37ebd8bf19637c3595536605315a6f8f52f66ccc5525870a88fa054b2eca9712da1525b4f129c6290530650c29a635492625b4ba961169544634989512ea6046384397d6554337d670b998a6e4aa97b2e22ce6555105c9bea196d1b238a674608731966ec648678f32e26f8dd4c4c38568530ee1c44f8cb36613e0df315511e66f5732c250d415dd53))
(br 155
(br 161
(k 7 14 0x83c789651ae4ecc782e4c71ae29cd78c127cc58bbade58c67837d8914e6445684a8ab1dcdf995152d4aca61c9996305396f1babc860cccb1a5dc2e4c71d66f9d700faea9be31d834cd6159c6fcb289131633cc397b0fa92a35c3627497918abe8f507ab12724c09791d6a6b1e0f11aebda76ae8b38eb32e6ccd39793165bc2de2449f34e5ecbcb0658d49)
(br 164
(k 7 17 0x6b8cd15a2c4959be5ecc78e318230cb71a62a42f6d396f31e584699ea2f659cb196f30e314678bf0d39b227cb499f0e0ad2698c737c71b065740c92357b0569ff18ec18b734e334df059caab3623c5f98a654699d62a43246f8c53d54d0c716e0d59835ecc4b1e4f9cf0e35bccb8eb0f5952334b38eb16e38caf0c713e274c489511a3d4b48b118216953468c63a0a628d337d6b)
(br 166
(k 8 20 0xf9af64ac9d98a0df38435c3149f2de334608cf5ec1a9306644df1c63d58d2ca3840da708c512a165694ac0f174440af2594ba9951621612f2315771a61e2b787a8b7316bdb1212a14c6b9e91562fc4088d1c611a314314d738569574b90c498a1a62b4628cf5ec5dcc1ad25d4cb9896a45988d19a5ac2c8811c659c62a566497102ba5c56b2dc9db2e60cb78c11ea324b39d5066af2324b48cf18a3d57b35200deaeb665c4df16e59c558eb33a3146bad2324bd8cd384d28f20a75bcae82c25e4478b6134d712265c56af62de22c599972566bcc78ad17e24d3303e9722cc5f8bb161256704d48c335e5bc5f9b557466835c9f2de335333845c4b58c932a5d45746196f15e60cb98b78bf4ccb3b121865acbd84cd8f32e29ccf8c317e638d395e59d693d4a9)
(k 8 17 0x708bf3660bb9725bb6232e5ccfc9a91161bc538f52f20b71bcd18b13c57b0df6ccf50de68ce08bb2ce5dcb28af2f638c09f34cc38ab35238db32f6624e90595732ce30cbb04e91e2fc3a4b92e2624316b998a6f9c25e56905acb7b0a2ac678bf0b4ad65dc5f837d6b19e67cc093b2eec289daba698e36cc0ba9a62a462af218a2a531614b28294609b26e4b79795c474b4a27658c558b09775c41be3c4d399f5dcb893b05d49f3d2d78789be5956b614266575af33e61c13b2dcc1b0a574c39a32c26face2fd891830f52e2334608e916130a5dd9f27cb783ac7194e374cf5ed55))))
(br 161
(k 8 16 0x30e1bf196c18d929aa49330f3b46c79872a25e59b39e5bc30ee78c73be1bcb793375ccf8664c92623a46c860d812ba535492b41d253579262604302c197d2ca1d45c94d2c4ba85286598a364b2b123846565c624ca8e113a1496549d94d20a3c4a89811722925dcc397512a6495a2a6574c98cf8bb8b731e639a32ba25d9b18712e31cb786f266eb8eed48bc8f10998c63ac4b9533ae31a3ac8d60c334cc9c21d6574eb979415611d5151704c08a68b133ea4860d492f24b8534c19332e46c8810d272c4b8b13c4f5)
(k 8 18 0x384cd82d22547f0da16c6084f9a5169544b28e120cb934e3c4d4af210a759c33aa2c45399f0da5ac63992062ad267c64b2e17932a189d52baa89a51e54d30e0324e10b2255a316eb496b2e2102254b596f2e66a4ec971544674c38c3b5a5acf084116b5b4b08324d39956042b45d8c7182c1aa2a4829cb7856b2a4389317668c3f8b5ae23853154caa8675692625b4e29710c498a2e6648f112e5b555063573011a5cb82b4989384bcb462dcb596f32a2b54d05cdcf3122e4e11622b4b6aba9d80b6628c1624708772e61833d44a8c10a65c43b973554958ad32e58533)))))))
(br 99
(br 179
(br 127
(k 8 17 0x558a30b894a0fe2a4bc94316e4bcab05691629cc9364c08991f61f62c25ac3ec538cb41464b3630ed1832c598b62d42093108918d6b4b29993025b860b1a4c43a8fe5a4bf97518ab68c90c51923d4c097f2d666d5154cc48b095305296a2dc5d86690622cb48c95452f0ca98318a2dc649c32d429e41cb0926324c188b20c65c568c119a1623048b0c515a5844499520cfb50cdf03f89334a5454f2620ee1652d4b59523654b031b065dc628a30d61fc2b4a787f3ed430d39532aaa7989054b12262b6a96055ded65cb0b7a41c65d892da54c65c5dd4f66452c52c9799721cbb8c51be53c32abb9832e22fb52a882dac19f61fcbf8a32a6a19320893dc2186b3064c46f8a7a866486a4e185766ca997b2d62a6989a71f60bbb3632455b965a4a98429912ca5e424d07654d3a9e32e32a18cc78cbb4e5856519954d432dcdd)
(br 91
(br 151
(k 7 19 0x19b63d692d67097934a1ab6955512a624195172d78c63ead63244a88720a53ce1aa24dca69c622c668d289984b2d25b5552a631254cb0971182254bc9a55342cc2ec12abb9713ae644c598938ad4b365aca988b544df0ca92e2ac62501953044b325843496512a324bc95325ce18192b591255aa261c112c49992f2324b48e31c25eca6a6e0d5b4ac29614cceb)
(k 8 19 0x11661c3b98d16a6f8f715e1af38d5b1d63ec558d92ae374998c79e72c26fcd58a697b1c23246c93338c7d835ac3a9253470933302634df4dc3fe838e10df04a9df38c6f16a17c558bc94941d9b0534e32da6443f8cd1b2bc9491be0ba8d96ad79292418e16bc2f26e951182524fb53c1561d4648b49613dc608cb2f21022f2429a5182554fb53ccf93126e31e27c7d9333ac01a96b714ba85cac2a799f3dc9893328632c819c23643ec1996ac5c9060ad254609f6cd810d970cab365da863acc585c8ad0cd976a1a6e0439a520d4f17662cb59374ccdf5dc584b68319851067c45c8419a736e70c459d721c7c5710a893138a3046c949286418c924c9586e8b5126364102cc8c11b25a4a69491c21c8608e11b23757110e3f8524c08f51b262841a560d921cdd1925d9be23cab8a788f2a227c0b9584558c51425b4b2a9e4c4e13dd53))
(k 8 18 0xd794b29e4f8872fe37d6b0525a937c7aaa6065d4f374ab2a6264438d92a42f2a781496a4cdb2a11cd194f37d532ae4dc6ba864bc15134ae294d050992585a30d63149594b0b48a368cd594b40d4f26e2c205caa2d78ab29e3a4c49330649851567ba962563d4bd94d2c22ac6fa6e4fad6364332c78b4897156b096b192053d7d25c614a789f20c7a92613a27c8311625cb90fe10625cc51963d48737ca595719529a2d2a78ab34e29a63cca88327cf754c06320d4f2664dcab8570c38c290656cabad2584c493720419b5a54f2ae3781baa78df16ab48f52ea6042d4a7aa26486bcb889915253ccdaa24dcc39335ad2f3841d23ac2a54f25656c998eb26e748d72a23856b1b260cab012acb89f314609712c214aa898519216a2cce137c5595754c71829e5456d1fc668b1006927c2d53c5689537c5c9891b235cc519229e4cc1cf214479c6648cc9851ae55cb8ad6708a94bd05)))
(br 169
(br 151
(k 6 14 0x70986b095b05ace10de32ce90748b71e637c852c210cee97b0d6684e12aac396b0c39853847f8f314ee3ad2a785aceb02dcad8cf3066e8e118a4c8384f52a4b4ada29c3fc678a333a37cbe98158551)
(br 127
(k 8 17 0x549321acaa88b18628c668a70c515a6ec5ad6d282116cb9422e25b4a59653325a453a0a2d25246498332a674f517e50c1ea3656d18a33a5a46787d8892d25dd7b5046480fb5445d5413b6324d1952dc9810c92aa595991b2a182ca4d88b182cb8dd8cb16a1bd7718609965c594569c52ee325bb1776a57f0b898f3fa20868c35812215e50439922649555d3117b2ea13221cfa98766465da931a0fa09b16ed98c933c628875a42d2c39613723ecca9f50bdb1e324508c56cc2c2cc8d91926cccaa86a0a9e6e8132628ae9651925ad511b21bd311a92645c965192a898d2825d4c08cf15d282cba8620d50cb586c8c90c91b22abea0d91929894329ac68a685b4c1197715311ba5540a61b5612aa635432257729226204487e9894913131465b2ec382d27d8b908e6b4e08bb0bb30e574c565cba9551691ea364e095518ab6836ec79775854353cdf)
(br 171
(k 6 13 0x16e2c2c796d2e2544b72fe6e8bf1e627c6180a64f88f2a4e9030cb31d227d01ac25ac2f62dcb35046495108f16e3725b4c293230a5b4ae95121474a62534e1)
(br 167
(br 160
(k 7 15 0x17501765b90ac78ab0b705a5fc4c8c321cfb1b2021d975a46c8992fa6297f2ea23c1ba334bb9615d4628b132aa19be0a9284b59cd32a6646298516a1f46e8850d67cc628a129a68daf5dc534374beaea2c9611b50c78b96656150ce1)
(br 164
(k 6 12 0xb496d16e5ac168ab402798634d38c311eb69872d66f8f73665845ec2da61d6904b86b16cd08a15ec4e9526341695b4bd9e625c2d221d852da8298a324e9)
(k 8 15 0xcb85d4bb9722654305b98f2ea7d8f503ec871bc518c30df17b2dcb598f2247ab3231e30461b52634dd0cb9722ba334cf2f632c152574bd96531a684669261a139acc9028197d38419e5f44eada15d30e24c132685b3182bd8b133cb58bd9e6548dc8ab0930fa2644d85f48725c7d8ab33d4315228cdd20a2acbe8b117237c2596b1ee3cce13a42dc6f8d908515a614bb95d29a3ec19e74843a9a629611d92c219e3ccc3965172614e929a54b2e06499e6e86adb37cc79997342284b59522b6628c93a57b0f31c12aa6f9611f63dc1bc1bcfb1be2ac2ea429552dc619ba10e27c679a717624c6ec4e85099b63ca90931864d9d2b685d8ba94d1f45a9610df3a41525b9990ea4e8b510a32ca6942314c296106290512e32c7d10537cb59d2d588b0d78971be1725edbb30e748b729a2d412e4e8b95855d1850ccb820a4dc99530aba9d518a32a6354d2fa584f538569)))
(k 7 13 0x4fc1e32c4991e30e3ed871f621c5d8f31464c5c729665d8f1bb25617629a55b2e61c2acaa98f30e3a5c733c2e97d192708cd1ba3ec17e374e1584bb82d45c9410bf584e11d2324aaa96604126a599e6e8eb17e3cc7d8c315d32a324c396d2eeb895d2a265cc78814063254b38452a62bf949)))))
(br 129
(k 8 22 0x6789f172314b68f51c635c6496b32e26d4b00832dce127d5b09332e3ecc78ad10626c658f51aea5aee5245845857d1f652c6e8d196959465c10a708d315a23c7dad237d410be8cf34c6f834c5a97d5a4a596d2ca584e130c554a1828ccba865a4e11f62aa5045a8ad1325e431e698ab3ec628b08b49431563243b9ba5f4668c5384528df18267aee1a6264a58a915605d4c2ad22645f4b4985505af1564f9c23ec1a67a97d1ee334334c297d2a26fc379a72da708df30d6b53c0aa8932a43faeea79792e24accf18a26cc195b37461818750c9333c6189b37c698b7053cc92ac102a798f11e2fcb897f30629e524c334c5289f1be32c589ea29666c3f89b30671a0e06f986324548c52f60bd90a5d4caad27044c94d2ca584e153d2f)
(br 149
(br 155
(k 7 17 0x7096518a179534a78a71ba2d4648c52fabd8ab0734c2b12678324eb33e35e709335346c8dd179114b5e1c234c6297d1695ece9296679a553d7731619f1c6314bb9655ed832ae05c9c65ba9a3647495717527c6e8f71c2d786fcbc85b9926dd4d1622946e8b537c438ab2fe14e6fc4f9791be24c2f25b8b49c2718f753d6b)
(br 131
(k 4 10 0x30d571bea4ad6534bb8eb1ba33c33d4b)
(br 123
(k 7 17 0x4c8e93cd7d342324d39a313ea581c220c55abaa596b33e334758dd5dc5394904fad617d30a65cd0aba2254b2d2544e12d62bc2baa59d229cf31baab824d7f29a2ac07d1963145a8ad6bd692f216938421cbc8c5192679d2bb8e3070975132525af2f2534478cd18a19f5a4a49512f255ad629409910a5955129a5dcb09c215218a1bcba9652922a4ab2c2749e629d4f)
(k 8 20 0xd7ad25b4439a511e6fc9995b2c2362146694e918a29cab14d31ad98a33bee399718a5b4749612f23646e8382648a55a4a882659734e5b460afa24cb0afe2ac17b6bc559615a42faae8ea9bb1565f5691b3584e914e694b6aee6785e47481465ecb7186b49516bce311626c2d8ab1490d389f2ee36428875175534f5132415790b497b2a25b8b113230daf18a2ea0c68fee39a730ce934c49ad60d620c459650568c51323045ec54a92b58bcaca6c8bf16506bc830de24c60ad6594b729a334e30575792d22d25598a644b09653a43141567485088711e3146f9575aca68bf16a595692ee584e13cd4f))))
(br 164
(br 155
(k 7 13 0xa1262bd9c634c7d8f71d250cb4af652c698c91ee3a46f8d9286678ab0e31a60e31d234c379575ec578df07d8f51a6b08d92aaa19863158309f1164146f83a46c8f52a46988b1c637cc30fb0e31f6518ab0fe24c38c11cab94f694d69be364838d329e5845797165df50a68c33125c4df0df3ac30ab899538c892dd6b)
(k 8 18 0xc48c528232434eb88b69893cc448cb36423ccb83a4668f51b23ac64b06a199516e56cb48bf1831d63a4a097905794d1ee6199713e2fd5b2dac7a0e1521ae50c4d8fb19a34e5b4312e19871f626d833a4a89861923ecb717e05494224cb09893a45f85f8c303049519a584a916a3158f35c5b9e609f314458c319633407d254a92a21ee2c4cd18a799430c50c520c5085687d3d45f9b224cff55c0b738c4d8a91f63dc628f35ec588cd2ae5841427485b9970b71d222d691c61c60e328cd5ada65d4b614cf8df2a20ee19533e63cd2b8e3dca3112bd8ca8a897b66c558d3544ca95b19a364ab97b1563ec7b856cc315674b560325f5544df1a6364590ab0c921462838cc91bea69eabcad661c5ec628d30f75ac5e5571f633c6f86f830c4d9c6648f71b2b49615054f))
(br 100
(k 0 0 0x0)
(br 184
(br 155
(k 7 14 0xc799f1525e44c9861793346099e4bc3345485a5b333a584b28d7384bcaee062dcb3856937a6dcdf899182b58312bf89930eb58df25e136364d08d333c34a4ccc397b5accf8c58df3126fd772dd551c2364839051f63743858315e4cc5b98635e312384cb96932a5e58f5ac97aae1ba364718678a71c65dc4f8ab34c5886783d4448f71c6c79863126cd6b3854b)
(k 8 22 0xa09525e4ae87f262554a896e204588a51ae0cd1baa0afe2ac7a818f2dcdd20a2944f8b15044b8bf2aa2ad0702f2669551866b8b71323d4708ad1625a54d0798eb35c5b8142bc8833fcd90bb96e1325ec1f8872d632e5fc4d8b33925a4618871262fd313fcc19ba30a584bf97d05499a68c428dd2d67b8d93854155c678df0bc98629c6f8374798f55e453955346152384608ad5ac2647096b56d5130e3652f02c25757737c152ab8df3825a46ecb08bf322254668c12f6aa9ba7f8bc8c1075ada6f4c08d716237c54aaa5ed2f4cc17f5b4c78bf162334f302a4c363cbb96b3840f33844d8d72ee6696d15a33c4c8dd1ea7b8d315641c08919a2fc418871562c4f31a62b4679522642624c80dabf98726417ca89523359931e0a88d35fc559872ae63cb69323342d66fcc59772ae5945f2a2334a9624dd0528ad5b42da34c9915730cdd0e49915b4f531e504d93fd4b))
(br 116
(k 8 21 0x893dc4d8cb2d2378a12fa828c115a5e462999126a79565fcaa98328663cab81c2d9a9e52cc48a92d626cb69333060f5b02a194b1ee3ec5098329e2acad2aa1066245497d0d31264cc4da0a20455983254c3028c4998763c558b350cbf9552ee2fa24c378a13dc439791be1b363c49826495126bc8c38d332e5ec3158f182be8438df1261be09363c65cc390e37d9b2f6b488297d5e57753c24c132a19891c224c829872965ed8f01432c495854c48c563cbaafa55432e548cb8d318a5f4a597b53caaaee9b99e2c20be906ab97f3dcc896519e1461fcbc8c51bf1541576cca59a31c25ecc52c2be8176cb952b2a9e60cf3)
(br 122
(k 7 15 0x2ee378b509d1823a8b714e1fcb92fa618c50b20b950c559770bcaee50cbea6665c5b82e460a9a654ec8872faa79fe69866cb70c49125e58350ca79873fc53ca18a1b064dcb52d63cc50c63cb593730c336a798b30e5acff1e6418bf37c53431ea695130c2c9831e6718584baa9e06bd772dc55a9e7b8535771ee2ac63cbf8df302b59614dce1)
(k 8 16 0x5890a534ad9e62e4be80a68cf5e54f1964de0f154b58b93826f8d30cb99e37cab8f71ae1571a4839552662ad69069bb632c993ac0baa595b09930a04a8724c95129ed48c52da70418318abf98750cb58b5a6ec49be34c534679831e653ce330405c91e6188518a5f58f2ee14b2a4f329a09d3765fc5096532abb97d352664bdaee704c29b11860d31e66557715655d4d5a4ba96153cc1863c6bd7f1526145fa825340cf1e6264b517ebf88352c5f4bb96b0d499730a3158f30616e624f32d6a094d55c5586bd770bda9a68c5aad2594b0a9e7b8b49331c62d438d050c4aca5f4628a694329e5a4be89918ac799e2d2584c48ab2964c47598b1aebb830cb90a694b63cee975274cc8b518a2ad6b4dce1))))))))))
(br 149
(br 111
(br 167
(k 8 21 0x2cecbad22d222ce10a9ad232c669912a269c4dca88b48690b640c60ad62d2a99924f99b04d89f065d6916a61cc914a1f485376bc8635692ba69cc38dd1365d9a52a2d985e5ed2a25a45694d58ccd98a584039254c91b2b38169255791b2ec8c118a3dc0950fecb9b75e4609671ee439a55ac5a457ccbace5b45b4b5821c8515ab494d2ba5f4c554cb715f13303e8c557cb29612ba5d4a896b2546c83e8bb2663f8c12dcb788f1692f26f48189534a36667c629bb176af949169292a996f61c33ed997f34e79cc29753761691b4e49a73b269533116304a484597d1a55bc2b83a55f38d6b1769b9860d9afeaf98f0b726e69ca98528c90760c916e698bb136bc8bc985525972c25441fc5a45a8c114e154c917914e2e8bc8c118a5babe4a81924babe3dc53a06364cf054453b82478b70c698754cb595d2a25f47056929a6296102dc67b626f4b489f10a102a698a10266829c529166c8f15e4f3)
(br 164
(br 101
(k 0 0 0x0)
(br 155
(k 7 16 0xe31163055f16b2d269ce08d305a8c11b2648491bf16a3346cad6af98665c2644494d1a669cb89a51b22e234d69062dd32cc6982cdbf0fd8b0ee694a735e0bc718bb195376169574c6b1669de70ca9022cc2d2ebb1627dc303d8637ec3d2bc98169cc58df9a732e2c4c4ad6b1abe5b826d8316e12a2d44f9730de05bc164a8c13246cabe34ccf)
(k 8 18 0x15319e648b32e26943698d2da26c169204c53cc2a6364dd9162d56f0a538cbc98330c5d8619a716a2941cc448af65c8716627c3344f8c52f219e7e4e28eb0cf65c609924b8b4860bae5e42d43f8830ee654719695ac678cd06792a27c5888b1b261cc929c31432e6486e34c4f85999d30e62d8d0e627cc118a3f9b734e334312c686b1e61bc418b31921873ccc68a5204d903343587d225e913e758314448c119a324952da0850ee538c596b37ec383147a997262228fe2bc674648cd2548109930e29467a065a96eaf83065cc539a733ea8abe03355f10c319a70ae63d8316d2a216a364c696957d6f176619972c62de31eaf8d933d07)))
(br 166
(k 8 18 0x16b12e5745893e5e45a4b731218b067af2314a98b3316cb92e574b58bc89f1693166495d29cb086cc4f8cd5e4192314669035e4c499d704b086348d1ead99695e4a89532c66244ccb489f6b4ea92a3ae654b58c12666dd5d2dc17533e6493e3345898b2c23045aca996eb3abe17357c368af99e6340c5b0622d6931a314ae8cf2c2af9861fd071730df9690de69cc6b661692f23f8c91a715d2e2305971c29996e039324698e127cd2ad63accf860467569372624c93aa574c68b49b52ea574324ae8c537263466af2304b098930c3025d495306634ae8770de2cccf1693925d45d8b48bb2ea4a81972e5692ce315c136a5e4baaba584b757d37)
(k 8 20 0x2cc41c70ad63acb18b71e61072ce4085392a1c262c384871243845b0c919e30c5995d1820c5bae5b9792fe2e46485b19e4a8e12d45a419ed8b2e27ccf85bace41c7f0b532e2fc598e120e59c574b39791c912ac48b38d627cb73ad5f07594e25c5a98f2fe21c5d8cc9023850189534e674b897f615871662da544bfb6e1c51d6304c90952ba3043f8a71721763ac3f8771662e4538c1214b70dd16a7745298f1666786c8c13cd970eb196176708b32e25b4714b48a719269c5a85a55f1325d96eb384f8b330e5c41fc5a8b91921b4324e15fc5b85b8c9196b38bb3dd5326698937))))
(br 131
(k 8 21 0x1b22bce58c932a5f5a331a26cd399b30657cb4a923146595d2b6544c32965341512d44babe5f4bb8a305e456cb92ea604b5abe634518af53407f2d4bd8731765ad5f15e56d492dc1af5bcd58bb2b6a4816e6fd7b0baafa9a5f4c32fe52cd314b3dc4f8152334b091a314ae98603396f5ecc32ba1a713e5ecc19863dd6b036467936091334369690de2c4c68d9234c32ba0a12d66186f10e2acd357d492ee05dd8932e70caf85d2ca67abaa59d21791a661c534c297116a254c387a86c8c913e3357913233a56c4f871cc7b822257b05a99263416a4d98d365e9655492dc0b72c26685b8bf166334509921e70fe5b9b2a4864a9a8295d57ceb)
(br 123
(br 103
(k 7 17 0x1466eaa6081afa2ece12caa58a5054b1e24c5b97713e2e5531923ad31654799792923a401311fd9b5fcd797d2e64dc9317e5a84c98a70812698aa64dca49d22dd5d0ba9ba544b096529a704bc8b49a51465840ded081b2f2bb94905354c629d20c55a417b18adcad2324a49612ca7494d2a24a8175375af5dcb09c12ca5e4a6a062954f)
(k 8 21 0x31427d6b26252ca89a733660c758bf16b1720dd081126b489953cae9763ac5bcc398f17212653c9915b19d13e498a92d4bf54c71818ab4a9e5340de5a827c9916a598dd2fe53c57ad62a22cc4f96b09f3a4788a799733e5fcb789f296534c09511d62ccb59c2a999229c5ac156b4b6a5a4a696519a7096d12a59cc89612f215110e378a716a654e3040ad20b386eb49ba5e57753c5f8eb26252419563c142eba9e5d4c09612e26e89f0628c91ba59c5496110a26450a9e55c989812e27095154cb705446f2a4508a789f1665a89894f37453ca582dc8b17e2cc5a94b0992d23a4813845298a5e4a48578e112238c5585e54f2923acb51792a65ac559872fe52c524bc97b12238c55a9e4599a29cf3))
(br 155
(br 103
(k 8 14 0x1615f4b88e318ac7831e5fcc3585a32ea58cbb85dd892e234c71aba29c0c092abd94e30c34ca58cd384b997718a2f64c8a75e4d496115e674568b119a75a9a14e0b710a625791864a95d0362828a92f2af8d318a52cc32ba7485e4cb9bf0baaf9713ad4904babe1fc0b5324518af5e4950614698dd1fd69384628d917d1b31466957729269c5e4b496133269d5f1790be9a6b09cd1921bcd39490ddac2524bc8c11e935a52505176af92a1752d25dd8f12e2ee314a48c1684a93a54f)
(k 8 20 0x186634a132a29cc49b52c25f95d32e59d5f2f60b9192608bf2dc5a4192304b75acb08e91161af32e3a45dad2334648a717e0c32fc34e6498d2c230c3189f2dd79182afa9e015a4f9d2284c310a1c419236461af25fabe18d5e4578a515a3d4608a12c25ba9252c142c797915f0b22cce12923747182844c8a92acce83d1d229c5994b1e21023245ac204b596f53ca59d21025f4648c51427a9863747195e5dc3043026444f961274339c22bc574578b49892f66d461abe7a81c71f45db5e1c8ab12e38cb588718d12a2c46e9425e4b0a9e03055f634b59ea334b08b1524b734cab8385330c90b3179382674e497513314e574ca98b5a4c69025843c8366f4af275cae8f52546741266c8bf5c46298b2ba2ba63c359332cc11629c66af23ae624e798d2ea534b0a662d4ae9021793245f8cd3ae3d45395d255571b331e12cc48cd08b0b5334378bf1c63d4df98d6544a95d524b757ceb))
(k 7 15 0x6ead20b534c668a315ebc8c10cdaf26492e3743e88f18219daf2540c11925ec9757d0302d4a10ee23c6289f1772fa1743b84296e23c7f33e5bd692c2708d90dd19a314bc85242c9b32de77cd910e3146095227cf303244b97b1325749565c499912c2069abad898d07d0c90d89752546f34cc88a320f3656900de6995f19db31465ed615dce9)))))
(br 129
(br 112
(br 123
(k 8 17 0x6f18a5acb727d772de30cc38c095d136584b48cb8e30ab13638c50ae61ba30c668d9966b0a825b55f2fe1ad2ba6a4c50cf16e1ba284619850eeaf8df11ea096d2fe1be0df6c437cbfae6298ab1862dcb38ec9851762e62dced98d6c4668c31943b8894c5530b6965038b0e6fcbf98635c679bd3f2ae9411c6ea96b06b8c32621c44cb0e6b4a0835c61b0e27c308cf37a7e55d192f396a1653125cc388c92da5a8cd122d885dd41016599584be96d2d448b1aa58a59512ba6c444835d5d33e54c2dc588b911e24cdf59c574574b4a8267cce8b513616a6f8ae97b33eb78a9ace98a760a3352e28ca965264be83326288d265b11221c12845c88f3d467aea38c6f8b116a1762d47118a18a33c648e35356903346788539a50b825dcb585c96b0c31325aca11c637cc288f06f11e334df9771be33cafa76d7a825854f)
(k 8 18 0x30cc38b529a5b85d4c92fa644c284c8285412d2648c565cb098f1262ea5f45a825c3b90a5d56919a18f366499a12fa32d6118ac38c78931f4dd29a3345c8b51922a2534c50ae21c3b96117b5ecb78870ee61ce18b5172548c51221b4d699150d7753c32e14d4eca99ea14cb998a324658b98b098b1662dc66a825fcb68ae9412a29d864834c99172314b68c92825a98105a8c96246d50d5f0cb19e3344e8c918a5442825a4c90ee23cb096b2e4b3a9e05bace5b4c52c233c658cd3323245c8cc9a335a5c4b3aa22d45a4b096753d2f37c4ecd7))
(br 111
(br 103
(k 8 17 0x31e4a95a6e89f16e4c8b914a1a60d341c7b9920ec9914a2dc46989172704a486f2e63fb3e33460829e525433242c47f1820c1524989412764bc6e9790a498a24c989752ca648b6c686280871bcdd63cae89316e314529322e425453c3793b262aa97d2a65045b8ad324b6818aa7aa611a1fca516e1a6574b087f16ea0a925a853ca093b63c4b89315f2aa29c5285b2a62dc4686d0a72762dc588ad2626999215f524bc93b25e5548397315f20e1c8be98917229a2be9d97d3245331569)
(br 100
(br 180
(k 8 16 0x1894ec979530ad29aa899717957c1a74ec61a9e2f267446abe54ccb8da3145b80956b58f302654c489252434cc4867cb39635e45e54f2de2ce634bca92af87e32e0b75e4665492fe2f2a796357cc48c62de5ac8397f155624a094f0da34c54c629652deafa76ec80f72dd89554e095128234c0628e65b8c330aa493b2fe5dcbcabe2e6614b3a5ec580469796e9daaa59ccb97928241cb794929e29e6985688d12a08e13c3786916e5cc4689f2141672b4810b72ce794619532fa0b915a4b8d314ebb8dd2544914a25e53cc581bb2634c398a78ad29254cb3ade2daa23160472544d85914a5dcc198b1ba61d7942623419769cb70d660d6757c87)
(k 8 18 0xaf2ce292504c0967234bb97903888d2c64998708e32c37a8665c698d702e54329e205650c08924bcd683d31653cbcb624a8a5534cc8a990701854ec4fb325c92a064308c311a62d5f50454c116588a51c659d5f5244ece584a981162524164bf186af8c0829c5c8c36c4f092a698dac68b701fd6644da9e4aaf262416eaf9a31994ecc1812a164d186d1025dd874ecb9b124c4a9aaa5f453c2ee6555f32658d7915aa08c185cc4b93629420e25c9f16e65cb39c62b55f524b5))
(k 8 17 0x2d2628cd2ca5e4a699f31a30ea9ade25c13e544df8b95fca094d31a838d30fe046a9218cbf8c50c54ed870608c52344c89b1d30935246e95118a594a0b062e4314a8ade8387f0bc949314b082e89929a2b4589612921626344696d2c25258b0891325345698d162525af3d4a097f3dd5f057c932de315870c69412a22beb59265bc69a0e1fc17957cb59a334a2b4589513d44d84c98a7ba9e0314932a69d96f61d2f02cdc729a1f4a188357ccb9772ce12e1e44bcaf8704308b957cbb9ee3eca1b1627c08d57d49332d298a34c264a085b4b296154cbc9892aa11250c4ca76b38449950831361e4bc8a50fe24d432a62f2a08e18e30462940ba7a8c5126b6862af21791c452ad6a4abe1875552f2d41725455f2ce0328d2b39633121622d4c4abe32e01fb2ea494d126af8720dc9c5524c48b957c59cbb98d4ed8b3146b8d35a4b7)))
(br 113
(k 8 22 0x2762bea494d1721f4c10de5047b82f213e05f3d44996a65c5fa9217927c5b8a1172654468dd504a5abe29cbf94f05aaf259c308356b4a9e2d25055f10e684c089f262468af96e2f232aa78b73aa62c98aa29d9ee04e8b55ac9f29e4f98d0521142989b10a334608371a62ec09b27c1ccb75240fd4129634cb557c2d8a304daaa2bea094d2a229c0855e44697b2ce5555f2a2a7a765bd070bc98729cb58b505356728c57cb530a5ba5e64861cb994e2be1694ecc795f0fa5b48d0538ad16a7bcc79553242586f34d4f0fe35c3042d4234698871261fd4f07f122a0abe29c0a52fa3248d1a6af8a30fea582d2c38b4a9e1875ed31234bc96d1ba1fd3b41ccf)
(br 110
(k 8 16 0xafaaa4da7663cc329632cbb8a78c32d62c4a98b50fe2cccb97711e979430a91a66344787f3ae5ec1525e4a89f516a315773b6634931a563ccb9f635c332a794b02845915a1cc9357c674d49a72c229ebd9413122be5ec4894b16a2cc228bd8b350493047aa60f618d4f0488b32c23486315e3349314b3466e4b89612f21426645dd7953c5d63ca90bf152a88c518d0bb15e664248b35a43096b1325ec19e5588513254cb597b13b15e224c48ad2a65ac664c59813125fcad9465ec7154422c6b8cb0a0a76bd96b1321794ecb597f29e5195b2be5cc5997b2d64c5412aa0b5aeabc8baad22b45195153cad8da52ca9053d3b262458992966299226cf7)
(k 7 16 0xa79892a215ccb85a48733ebb897306132af82c25aabe0952d65aa925345396e5fc634568544c956cc896105f9a72f22b464abe11d491725fc31a5a4b09f731e56d6b04bab623d5f53cc3043ad61552ca584b696a5443f99e1d4b898a544bf8752e261c4397716a65cb68cd56cb382d461997314b385dd552ce5bca08bf29665c2ee59d550bf534c52a264a766b92f)))))
(br 164
(br 89
(br 111
(k 8 19 0x59c3f9b10da7f8cf19a1433fcb69512e229a5c4588991972da5a46c96e544254b8a0ab3aa650422c628cd1510c118a34c5a8cd65ca718633cc78333261712a26fc893a601bac619f5c4dfb96694f986c8cd1823b26958f0c6ae2605c116910a98943225e90608fe33c6c8cd1a6e9b2e1ea5a450c9f1d6704364668691891621e5812c63643e8971fcc117e448cf71cb70c102344b8fe608c52dc5d8cd16a1bf3045a8e9176b0825cb73d56708d13628611a2d56b38a66c52ade1d2364a889333cb385c44096b3344c86912a2c464cb39d2828669fe83861832e3f85b2b4b598d16a31e264bf314b882d2588812a62d47f132186b88bb3d4669eeaf830c3acb72d2b58d328659c50cc59c516a3a46099b2ce0b51b2618c531665c699675ac7a41121e45f9820cf912608cf1a62fc3cb96584b38fe26431a26de93a62b45f955364b757d37)
(k 8 22 0x31a418b517e29c0d92dc5aabe6989f1760c157c2389f2f2324379fe58ca595b16254c0a088b1851ac8d07e6ac2247f87717e608d955cd73cc6596726e033c5d2357b2a220e3fc678a92a26487f2da7b8fb0d796e3242a6184c79ab14e5ac558d798f11665c478bf3cccd0d7ad6504578bf15b32e429695acdc8b131a5e45f9530c516aa0abe649ee32c6999b20a31e0cbad21056b2c22fc828674c914e2fd952baafa6e05695d1623d41c766ca75ec5f8731ee27cb709916a24c2dccbb3a2d2505b312a64abe35c65a0e7582b4b099e2ba182634b38a111657440af62ec75830cc919e2ec9f41c7984684695d162714c68c530c1d8bb13229c649ee0af4dc1f629c4789f15635ccd1322c4649ee1572f666835c8d1363ac578d33242ac61a0a365075ac0bdb0a33cca98132e568932da58430d5f19659cf754ce9))
(br 84
(br 116
(k 8 20 0x1b25a47d99e34d3704698633c5d8cb3dce282ae668d919e61cb788549f1b269c3797b50c12a5a4ca91a24c6986ca862b53730d072ce19e17b33c5d90713e2c441c7b902d98838f72ba0e8b2619a4991a2c45d95d0961bc5e4a11a66796763d5f0d0b2e5ed069fb3767145389736624c1140ad1bda13661747d10e334489b9162264519bf32ec799e32c3889d18a7baa635c1ae53c5096d136414568c51f6334af8669611561b43f8a32d254cb68ad18a7b820c508ab334ad96d0da2bcb48b48a72f635c379a629e5ecad95f06261c6b9b2839860296c2b1e6bcb7aae56cd710a414568c53cd6b)
(k 8 24 0x192578b505a8a3214b096e104192124b08ad0fa304c30b51461bcb096e838315432d62f663c3b8870ea2dd5f16906b2de5ed4d34a1b4af8bb53cff063c7f8950ceac2614c310a29c624a8bb214cb799715e4688518a2956b1731122fd4d3043694116a31e534588b500dad62d4b09b356c5ac588b72b6584a686f16a5046b3355716b05aad62bc5f8cf05faae7f992584b883cc5589233c9b8c9334f728666cd712215e2dc08e1f42094330c5ba0e54c402c38d30c61712645e4629832d6c49696b41877b4b88b88d3286ec9c5265c93fc2d2568388af35c5585b505b0e1dc2d6c38c3b2e20ce08c51765b55301acad2e25a4bd9791ea624b70a10c50a161ccabaa104a757c1dc239791ae30c4c8f5136314c484101acb715e5bc62ba630c54cb9b7a41826cc316e82aae14e23cd18cf30a3142d63f8cd18a2ecad53cff3ccd9))
(br 116
(k 8 18 0x2aee19af2346296f1be18c7d8d330c588ab19e2d2584498698ab11631e34c4595550c629861c5372ce16d55ca795b1a63146f85eda71ae0de41868da72c228c6b86f68537046af6314ad8eb1ae17b4dcd332408d334b68c555cad94f3cd6b059d4f5b4649b32f655c0c95bcc787719e704c31d61c45d96d1be18cb09673dd530a70c919e60cc98cd31e19d3246696159c619be6cc6195a3143489d126304668b120a07d63cbc8c3132824cf14e10530c6782546d324669be9b8f32ae31e0865844d84699a314c698659c5389d16208d0b601c1f8592e63ac4999a264588a73cc0a75ccb58a619e569cd06d38c759927b80de69cd999a264c30608b119ac799e1c430c29c588bb15a3689b04d98624cb388512e37c4e99d1562d86f9793acc941d5f)
(br 122
(k 7 16 0xb70aa22c578bf05797913655cb5346838693243242b87f176578991826a43a8a707d11e5ba6e56cd30254569552d4538c33241a359cd98bf32461a6e32c4794f38c79825c698ad1fc588b51d63621b4b487f1ee21caa8f254c5b9793121824c8972d4c30b994e5342d441897306af9e632c2ce3f9691625c4b586d3fcdf)
(br 102
(k 7 18 0x11608b2a26a45f96116e56c314c4a82ab9e634ca19ae1792d458463cd994d3dcf319258447abe4dc0956246b95b2c25a85a8951e658447986bd91a2b4684488af19d12a5a8a51924d8b59a6718cb0ad19d2c2625d90e318a3cca98b11262dc6744a8d7545bf37c2a62dd673122ac798cf1360a717e56cc996e63c59c4b97337c2d45085bb82584558b10df14e5ec37c5a8a74159541d5f05f8692dc318d719650c83aae34ceb)
(br 98
(k 7 14 0xaf30aab8c28c319e29a5f95b3dcd70afae668cc98d3136194d494316d32625c9ba9e18f2b429abe5b4d096b26e19456ae61323049b8b753c6b96a16754c30ad399331ea7853c9b90a194674b52ec248af9517646bad20afae65e4c68c996b2e64154f312b387f89b3dc6945d97319e9b8d71fcdf)
(br 72
(k 0 0 0x0)
(br 100
(k 8 16 0x5ac7f95129621c6782dd5f13a0ccb38ceaa232c6b8cc859caf91a67458b6a20435c4d8d35a45b1730d32b4c488b19635c624c69551166c5431b429c388ad0d495326c5692a294c783269b9362b4c7b3a35cb537c186bd9892e6284458694dd8329659ca88b71731a61bf18c4d8a11462dc34d4d10e9b94b5ac105af24aace34c6796b0cf77c2b63989b15b1ee25c851861832d663cdf2e656c4b81f1cc618bb1be5cc5389b41c7b87e5a833e838f719e37c8d15a1ee0b430664d9d11a6f8e20b599337d9d3be6ccad98f34c6d57ce3057c3065ad9d38d6719635cdf1562fc5ac0deab96e05f93a2845a8952dc16a718af1122ac5f9411c55f3dc1575445bad6026d5b12a7185b2d4508bf02d4b763c5f89912e2ac635df504136ce9beafa0e33ceb)
(k 7 15 0x16e534b98bf2345388516a295572a6b794f26e59caf8b119e19e63c6b9672a629e7f91a3cc388d306118f2544e87116e1a150c588b72da5447915128634c4d8b25a89905755f1e42987313a54c4c850ca7a9a57c3fd53634326e59a331e53ca9b621ae41c9b95f15a33d9f1fcdf)))))))))
(br 169
(br 84
(br 127
(k 8 18 0xba8bb32e615412ca2845f88d06495a294b2a622f64bccb9c50e2264e999d18a2be6f40199733a68d410b8932674c396d2be1c45096e26c5184399e6ec6295a989e62ea5acb892f2867a9b21824bca18161282544b19b91fc64aae2e21fc5c5670a5b526e5571dc4c4629b929e52cf7264cb016a5890e9888f2da68ca894f18a3cc23c6c88b1712da989325f87b8b31963ec4c4f303245f9ee4c8930fe3040fe124fb0ae3dc648a32d2318f32143ecb5898a824bc6b079aca28259cd994310e2fd612e22864c4b3971545bd2dc06b1a464999504664c38b73ec1a93ec9716628c53c9896938a5dc3b8b09324283522e899585bd3465a85cca18d62d4b296d29e29e50dbd3466c81329896a5d4b8951050b3a3144c961262a094f3dccf3744f89d)
(br 123
(br 112
(k 8 14 0x14d1665f84694d13a3d4c32ee0e91426197719e498a689d0a7ad2508691ea021ccf674b52ba14261926d085c94d17ea794d33a2ccb39775a41862cce94c41fc4f8a31720ce96a2394b33c3a44489f29e284c324c2745f94d1666745a8ce96729ab08af88f2e628c3f86197ea08234e919a2fd311758f05094f1d26188f5ac3346acae97e59cbb8bb8891461fcb58bf29e17ed59ba2e45d4ce96129a30cb58991667a96e16923c508bf13230c5994b17317ece94f3746189d11a2d44c94d166a08a09854c4c9)
(k 8 19 0xbd99753cb5857c6d2a20e65f8991965ec59a8216d2d41665dc3e88f1f6b09ab0caa0955056aee1cca087f17e28d310b52f6334248a317e27621c559652b657cb399717eb487d93b2be23d4153cb703ce2e976568a305a4872c25d56d1666ccc394102b45090e2cd5f352e29260b50fe28c61d4f21c588b32dc2b4ba9610b119733a68d615045fccc96d28298b1e29e1695cc62931146a09552a26499e0a796e429a11162d45888717e3154f32a2cca89310cf17e53c62a82b496b19a18f2d4a789918a1cc598a78b32dda905ba8253c4c8c56e4f337433caf85d4aeb1e61c658ab067b864389d53c2be2c4cf19604a926162c78ab33c5c8cb53c3889d166314b5ad219a16907711e5eccb8dec781c89124ccf0da03347730c3e88b18a2658f102374f34c4e9))
(k 7 18 0xfb11e4293b142554dd1972da28c709d23242b4708b11723146496a29c12632e5eda114e748c91c26c89729a0de0550ff0789716a10aed9f628c10a6e89b3845c8c103758f2ecbd99f14629c4b8c117712e28c438c133e29c933a5610ba96e5a4cb94d2c23ec5c8c51921fb324b085858732ec79c2a08a50b48c318a334b097e534a88a516900b52ddab5a54f13230ce12a268c528a72e23cccf2d697967)))
(br 123
(k 8 13 0x6a4e115159c798f12aa33cb08332a89322e47482d62d57f0cd17eab9c257d612aa29464a96045ad2c286eae21922e57f1e217b1d3172bf8cd384658cf1be3c45a4bd8a71d62d22645c997199164b897f6cce8abeb0a8233a19d192b48e221418a3c5990aa0da1995fd516a4990eb196628df16a6e49911a334648618fb1be7495a2e437cb68e115d2da2b4659d244833c8d1ba59c17e334748e2af86e9695442646e9a10dd1322d4b392611a59c6687499d5f4d08ba274e11dd31)
(k 8 18 0x5f9266c86c96335e5bc7a94e63c2fa538b8ad23ac348991b258ca696d286eb8851725bb2e5fc32c5c8c51712c23ecb48c51721b2df96e0a550c7087b2d2314c29812763346c9714156737c2fc5b8a72d6066b02cc9691726f82d2b398137c678cd1e65546495b53416931e798e93026dc5bada5fcb385a45aace6fa769782e29892f05fc9521c4b9b32e2cc8c9061aae59d693742aa5b44c94e1692c44c8678cd2d2314a70b88fe5bb2e016c896645a996304628b70051765c85bad23356737cff)))
(br 112
(k 8 19 0xeb2d2624b702746f1ea2c4c2a7657d6737c2c25b4da8b92d4b58b755c0d363cbd8b517e6145b8c5136678618df3322ad6b0bf0c089b5a4c494316a1044495765cb398557c1763a45a99e2244b9050448a92fc3e96b35c4e8c516e1853023f8369673162345f8b118ab497137d3b4dc2be4c86a55b2bea69852da5840618b62eb66ad9a355c5c8932d62ac6799b33231e5ed5f312a086245c89b3321c44c96a07498930d8f2be13a314749e6aba961915a4c499b2c263cb39a901fd8f30c65d5f55c08930d8f1575ad4b4dcf7)
(br 116
(k 7 13 0x8d4ecca86f12e1b457c4dc838c52669d9be26465830c6fb1e35c7b8af98f2f6b2850abea196915f2fa5ed3b1bcaa8c50508b91a4559a113258cbd926678af96717d1366cc9518a18aaf96d624588ab2c2a193304d9be1ae3150715634d3b2b682818f1dd5735cf3)
(k 8 22 0x2c2ab95207f912264799a12d45b85c97104d9122e46183b29d96e53461b9e164d1961001f855937ed432aa68cc79fec4a666f8b103ac7986a26c5898903e33c20410a4d9722b5c11826f95731429a2f62dd973561acb7a865c4b49552d62de57d333fc5389f276698bc8c10b50d21d4a68b71623ad432e25ac7982c4799b757cb3a7602649765cff4ccdf2b652cab9ea04c85589921ca88b765c9b93b14e698af94d15f3acb79672c64ecbc8504a693b2b446979312414348a72ce1321365843e8d19fec49821fe59caf962999be55c16123412a7f94b14626e55cb72258913a1e40c316e6143bb12469722accc8254a1941584b135cf1)))))))))))

theorem close410 {c : ℕ → Bool} (hin : Inward c 0 true) (hc : Central c 4) (he : c 278 = false) (ha : Avoid c) : False := by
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
    have eA : c 128 = true := by simp only [hl, hr, he, hLast, hOther, e136, er0, er1, er2, er3, e137, e135, e138, Bool.not_true, Bool.not_false]
    have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, e136, er0, er1, er2, er3, e137, e135, e138, Bool.not_true, Bool.not_false]
    have eZ : c 150 = true := by simp only [hl, hr, he, hLast, hOther, e136, er0, er1, er2, er3, e137, e135, e138, Bool.not_true, Bool.not_false]
    apply ha true 128 11 (by decide) (by decide)
    intro t ht
    simp at ht
    interval_cases t <;> assumption
  | true =>
    apply close_prescribed (l := case_4_1_0_0_1) ?_ (not_goal ha) ?_
    · simp only [prescribed, case_4_1_0_0_1, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, er0, er1, er2, er3, e137, e135, e138, Bool.not_true, Bool.not_false, and_self]
    · exact case_4_1_0_0_1_closed

def case_4_1_1_0_1 : List (Nat × Bool) := [(128, false), (129, true), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_1_1_0_1_closed :
    ClosedState 279 (0x60660200000000000000000000000000000000, 0x400000000000000000000000000000000099c100000000000000000000000000000000) :=
(br 152
(k 8 52 0xf72f237c578d317e27c688a75bcad8e71ae6cc638bfad66b4658e317a2dc32a1ceb598e0c4ed8730c658c3387140e5cc3d87d11623c7186119641cf388d13a2845c8b314e2c4b49591da5ec518d72de34e5bace0e13ee5c4588a934641c728dd1ae679c70e620c448810e21b44d86b93e14c458d32ea56cc58ad15e2fc3b4ae853a0e2bd0396131634c5e86f2ea35c5f8ad15d352544b09753162fcc69a22dce73a6744f5841cbf61c1da5446987f33d6f11e2e25645f9b31ca65cba8d132a3158f1c633663d04a0b20e86c339cd2e6324a889d2ea25c639ab1362cc658a31ca6bcd396f59c61a9660c669795bc3986b41272505a193a686d10a2309a6d4f79e50da6b440a0541e76ce085f086694448df11e1c4459070de20c4f8bf2b225c5799313672cc59c336231cad8e73bc5d85b96b1c615d2d237cce99e6cc4d8b918652ce51ee554e19c119631cc58bb13e56d49)
(br 186
(k 0 0 0x0)
(br 112
(k 8 53 0xaf96318272c659a32ba6745189118e6845084f8c318e68437cb7ad631e27d772ba58d4f0da5f459c619c333e74ca5b525ccc186face53caf8091426885505285c3b88742a7943689f10a56cc89c943a81ce8a1f082814ed9f111e2344e8c11222f4718cb1ee52cb19d92e6594c69a15343bc3dc161674ab396264c88a31a62a4d597b172152315af2ca5fd773b658c1bc478d35ac6f8e30b5aee3bc6f93e30d4f31666cc18d72ce56c374628d316e5acb28c33065bc648b311e59c67abe2be53c534c52b6ae8e75a43d4d99a136268ca59972d6325890b3989584619b31da5bcaf99732a5ac6fae26fcd29a716715f2d2644469ce18c76875356594d18a32da2847b84f9912da6a451afe684dd8bb3262e46b96f0c71ee5bccb9c33562ecdc9a91de33d4f19660d510b11695dc4e8cb34631c508d72b65c4d4b021ee3145b8c31be2e41ba37c50aa23155f1962ecc68b533e614b698f30e5dd35)
(br 199
(k 0 0 0x0)
(br 187
(k 0 0 0x0)
(br 164
(br 104
(k 8 34 0x2c637c7395b60c829f336270ced9f110631c4a8af332324a88a31a62ccb994b3663d4b58c53162ec4d8e329a18d136294608a919a38ca897907e81ccb9872e269cb081fd8d2c2678711a615426cc6902738db99733258cae9812f22bccd8bc98d33a6f59519a5b4b084d9ce29402ccf39e2543f94b18234c5c96e1366496b1622cc2e47185b1622fc4d8c50d660c6499f1ca1044e85999e5ccdf2de07d24ca597116e2b44e8b910275cb586f1623541c44e95d1af284ef19a32416ef49b32d62e4679975e4dc8668d607d2dc618bb1ca7a8324699ca2dc6696637d0757c6585e4cf35268c659931aa5bd4f)
(k 7 28 0x5e56f1be7aad61ca35ccb9952e22b4bd9ce28c67a0e534c58c517627c5b8e303a9a638c609ea5c4588bb2dce488d1162445089317e334729611460c53945c99e0c1394e757c63835472ad639cf71960639ea3956b1ee6ece99c137263465ccf356584659a91362ec5f98753c53d050ca19c3f8ef))
(k 8 48 0x14b09a9ba37c33a2244c8c319e1ce5ac518ef5e46f9b334a52d4d2c65cc588b9166689592e2574469693446f94b2c65c4be96b39e2744288d3122bc4989f15a6dc488e3162374438ed2e65fccb8b92d27a89a982af9bb19664c5e85e9ee594538d73225b457c618df3525e4b48ef1ea60c66ade5540612fe62ce28ed2d65ecc99c91ae6ac539ce37cd13a27f4469972ca554b99633025646596d2de5a45cace2be104159c30766445f8c30972d25eccf182564219bb3565b465965352a78750ee23d51)))))))

def case_4_1_1_1_1 : List (Nat × Bool) := [(128, true), (129, true), (134, false), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, true), (143, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_4_1_1_1_1_closed :
    ClosedState 279 (0x20660300000000000000000000000000000000, 0x400000000000000000000000000000004099c000000000000000000000000000000000) :=
(br 165
(br 163
(k 8 19 0x1892da5a44d96a3746485a95113a2846e8c9162584c35fc2fe6184eaba5849f10e2ace10344e15fc578384448971923446e8d90fa2ccac9a75fcc310e2acf515913d29a63cbe85a4be89929a9e9990ab2bea896130c6480ba619855a4312bf97d5444c9652c2535a32ee06d37a544be9f30d61f4bb8c50b6b365f4a15fcafaba708a733c4fc4f97f038afa614479c23246a8dd05a5a32d56f2ac5395b2ee5fc6c9a61892c2d196529a614bb81f11fcb51a65dd7f2beae9f733caca0e0678ab5a4ad96f0549bab09672d4df8c529a514ac9511162cc314c88b3818e49afe1262cccf2d44589d384c3897574f7)
(k 8 27 0x70ad2564c28771466399112e27d4f19a3e4538d91ba594b39872de344cf94d27e07b5f4648a52b232c6a80a124d7734265ce115e25c5f9515741bb5b45c8e1574df88732e2946c98f3469f854838265d5d2da344b0afa324a69650dd94d2c62e55d5dce114a6cc538d941c1c27b8c698f18a6446c8dd32e6bd772de594e988f53ccf18655c126718e10e31c263cbb90e3643b88f0cf32e2bc5298f2b26fc4fa7e0c938461ca49ea3545745499e364ac8a51162fd072ce55d5f))
(br 110
(k 8 19 0x19d33c5a46795f20e68cab9870b505aad255caf9526059d385471be62c18631c3f89127e2fe21c5a4a799e4fc1fcb38c519a839c26bce997f2cea789733622c599ee2f54717e38c6f84c86f99255c061284ad16b384cd89715e2fc59cdf5a45e8578cb96737c708bf2aeafa5ea884bc4589315660cb58bd152a895b4c416f0de8392f1693846c98658cb98a91472d435ab48bd1523656b0978df19e2a258dc12d65fc384b78b115633cb89992c6d79321c23dc6fad24fcb302ae25d6919e2fc6f9872c2839864fc544aba5e3dd8b025d2f2aea89871ee56d314f459cbd96b1aa2d629e678b32ce2ce314438d39675452f37ca38ab037ce0ad262887126584b88678893765cc41aa22d44d9ee2a545)
(br 105
(br 175
(k 8 20 0x6486496b19a61c0fe598bf1c65b9be2a4558d90b28b531a618b316b2f61bcad96e2d621cdf142838bb837ebdb4e6f98f33e2bc5582cc568c933c13a5b8bd1625acad89b1523243586f8c333ce11762ba5ac0ee3f83b9fa234b496b2dc6f82182d2a26fc3789b30cf541d4d2fa2b2324be9510688de2d45088f2d65b8ae99b2d62b66e46f30c604c297f0a12de0b71bc42abacd95b15b1b2b59c20b69422ccc29812ba0a130c6bca8aba63d9b1b2708ad18a6798715ea382d41915744c88f1fc5a8d92b65b8558b51925e44a8a10ee3f86046f51c5888f2b65b98f30e839c25644b8af17e0c3b9632e69c2140b9592eee598f62c61c348b900606c259771a21a261c5a8fad996e718041c3b1fc4b34e23c31a2d5c117223dcb176c58b32ee3162ccc081fc8565cd39870ce9851bd472eecd825cd116a5dcac86314216aaeb665b9733d42dc4f89737d3f)
(k 8 18 0x74d5b2653d1be574ac8cf3365145ad4f2ee1925643f85fd5931ccf8f90b32a22ba5acad987302644b693d2c2638544b09323250738547059549053b365dcae8d515612c7c86f1b21dd3f12e5f4cf2d6b9831d6b19e19e5ac5389718a3d57711e61c2d423cab11e234618d5284379950b79c1172ae966708ad18a29a396654c91662dcbf82d64799767c1a52a59d16658464afe0b91aa6053d2a283c33c4f94d575af08f2fa544bf9852ca5854f3846298ea398b2e62fc2924f4c7ade13d30c558cf36666cbb95d29a16f33e63c7d05984216b2bab78de0ec5b96a5fc136478cf16e5fcc351ce114e25c0e15aca4a7a654b98c929a5dc33e63d950c9534bb87f16d3b656cc29c116e7097f51cf541d69))
(br 100
(k 8 17 0xcf16e2fcc3818e37a8e53cf52ae4c433cc316e33c598cb2cea399b0ab94730c7b8cf06f2844a98e3dc45a9e66d4d0839863dc638cf4c4c38b53842922fcb735405194267a9e2dcb3812a7098e67c5f88b3125bcc3a5e71829a8389730c538c71ee58c53ccf13659c5b865c5b9671c22ce3844690ea88b596751416eb39d5362a69874bcdf05fcdf27c5d8a88183544df65cbb8d94fc7b8f933cab8bf01c226d7b2d26f8d553407655969cb396b314379be354439571faa29314bd730cf16a53c6196b2d255ca3859c16f65cb39be2a5691f23d47ea5e55c30d4754409e5a41ba0e19a6788b27e0b998b10ec18cf41cb38b737c7a8f90b7182249be08159d691162945e85b19a2ec9f8bf33e71a9a38c5f88b1aa344b72f621cb48fd2ae51c618af20e03499e4b8c311661c6c8cd0e317e5b85f8cf41cdf5255f)
(k 8 24 0x13d60d071ee2dcab8c39574bc59c439872c65940b35844e8b70b307f2deae99e56cc39c2365471c604cb16654b69911125b9b328e038a5babac587717627c579a72b66cc6c92f38c2f2c596f36660cdf2aeac8a94fc0b688562d791a25b99f13e5bcc1a7e3345d9c6274558b116621cab8c308f41c12e7196b10e56408d11ccf13e32e718c31365b9bea482f2a4a7e53c0479792a23158341cc398608b74c5a99131e5b94f37c4f8bd1fa09f926c38cf05a8a12ba1bcd98b94fc6f96e718a92fd5f)))))

theorem close411 {c : ℕ → Bool} (hin : Inward c 1 true) (hc : Central c 4) (he : c 278 = false) (ha : Avoid c) : False := by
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
  cases e128 : c 128 with
  | false =>
    cases e138 : c 138 with
    | false =>
      have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, er3, e137, e135, e128, e138, Bool.not_true, Bool.not_false]
      have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, er3, e137, e135, e128, e138, Bool.not_true, Bool.not_false]
      have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, er3, e137, e135, e128, e138, Bool.not_true, Bool.not_false]
      apply ha true 129 10 (by decide) (by decide)
      intro t ht
      simp at ht
      interval_cases t <;> assumption
    | true =>
      apply close_prescribed (l := case_4_1_1_0_1) ?_ (not_goal ha) ?_
      · simp only [prescribed, case_4_1_1_0_1, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, er3, e137, e135, e128, e138, Bool.not_true, Bool.not_false, and_self]
      · exact case_4_1_1_0_1_closed
  | true =>
    cases e138 : c 138 with
    | false =>
      have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, er3, e137, e135, e128, e138, Bool.not_true, Bool.not_false]
      have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, er3, e137, e135, e128, e138, Bool.not_true, Bool.not_false]
      have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, er3, e137, e135, e128, e138, Bool.not_true, Bool.not_false]
      apply ha true 129 10 (by decide) (by decide)
      intro t ht
      simp at ht
      interval_cases t <;> assumption
    | true =>
      apply close_prescribed (l := case_4_1_1_1_1) ?_ (not_goal ha) ?_
      · simp only [prescribed, case_4_1_1_1_1, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, er3, e137, e135, e128, e138, Bool.not_true, Bool.not_false, and_self]
      · exact case_4_1_1_1_1_closed

def case_3_1_1_0_2 : List (Nat × Bool) := [(128, false), (129, true), (135, false), (136, false), (137, false), (138, true), (139, false), (140, true), (141, true), (142, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_1_1_0_2_closed :
    ClosedState 279 (0x60340200000000000000000000000000000000, 0x40000000000000000000000000000000004b8100000000000000000000000000000000) :=
(br 154
(br 112
(br 172
(k 6 16 0x62c0e7654b58c3166c59a11be56c6796157c6580e2c8ad630c679953461cd2d59136a3144195f5ac77ad232cb09a515f2e635d6347c19e2c4b28ab3dc5b9772be35a6447b9c32ca35d5d186a5981)
(br 163
(k 8 18 0x57c9b89f1722dc68cae8af2d667467b2216e37c638c117209d21a47cce86796a5b8dd18d146458f9644664b88af0d09b16ad5f1ae0b535c598c31ba6456967cb1032d8731e67caf97156c6e8af3425bccd039a6b8cf1f26dcb52b639466b62674f70359ba2cc5b8d719d2b660cc38b7172434d18d730c5fd5d52c09d11d6d0af33e35c61b2226427cbf8e71f2594c19912da674322b59832f65fd5d3dc67ccd60450cc285a4a595b65c6294d30e33a534a52d4738748b4b4661cc08d70b115e334679ce618a686ccd2aca0daa68c3644c089918a0518b135c5c85195e20c7490d645695ac738871422d43c89f2d6748b71ae5bcb88cf2da18e65d0289f0f2a598103889d3e2bf9e516e5c4b68d72de604f757577)
(k 8 21 0x47c6e8c531a6b4738bb9d228c18ebb8df3dc16267c6ba3e654b599a35c7b8f314639cae9a31865ec183655692ba3dc669a32e261d372e6c58cb045b160a36649cab6674b99a305798631caea6e33c6b401c4b527cf716e34d915acb88e72ba58cd70518d730cae8cf32c2ba334a31ee58cd18cf1ce77aeea696f0cd96337e63c5596a59467826cb719e3744c8e91723ce635870d88a566502997575771771c12fe0ceaee5fd6d654a696a3160ef2dc748d732ebb8ab574f70b704f8851f42c8b911e3a4c794d04d8a12dc35b0e5a8638cf2da61cc18c132eaeabe68c6185a80d7654b50ef35665cf3aba5baee68cd08574c731e594b18af1ae61a6ea5981033c5b96abb84989f3022dc679771462e4a595d57d43)))
(br 107
(k 8 20 0x61cef2dd4b29abb8fb1be2c4a48618e95aca1816b2c4df5b4a58dd1d2a3816a28c529426a8a732a5745c8dd2e2bba962860a596abb96b374f721a0911522b4ae8b13745086194b1653043dca12ba728fb51c718524cf8a12da7286f162564e18bf2e63bd1f33c2929b8648b702da27d9f322a4ad66695d0b13a547272564e705a86a8dd14e61cef16ea59693025acb095d14b1ee1eec08c51d2a38e70524c8ab2b58dd2ca584ae8f721a51c5f8e947cf3)
(br 172
(k 7 14 0x324669a737c37c7397334eaf8d32ee2c4c58b51863355f19e32cc882d4af1be63cd38cd47cd50728f33dc6a831a5b99f19a31cdf1632f662cb58ef1c673abe16e3dc2c65a85897f2b625cb937c618cd0b718e3ecd18c31e66aa3ea490d1d215f2ac67aee2e227cfb354e39a332a574538e91e615e33c729ee30d4b)
(k 8 18 0x30464b065d458a9263c6595b2965dc312524c1354b083e4728d5524a5818137cf960c498bb14e68cba94b2ba9b87c8e947c2fc739711825dc4a8a316230666c2c43758357c7d97518733e3946a86eabe28c678c747d492965746747d8598fb21a589811420f91e663c58a3e31c868fb60c0d5674cf16e31c5090d1f6a5a8eb69860bcabe778e932e6a8dd1f66147c8f752ca38e72d60ef3554d00b135437cf96c4e89611ba8f8e75acb78c38f93165bc1cec396f67d5f0284ef1ca304639aa374618729f2a58608e707b8e719e2ece51be7c82c45099161c728c11465bca59aaa3ada0e7524a683069b91f19638c7da9250d7b16e37ca58b558ccd))))
(br 124
(br 163
(br 172
(br 125
(k 5 12 0x29a5c44396711a6c46a8da544c08c12925c8cd37c16f524b933c528136bd9cd1066689f1d237ce7)
(br 167
(k 7 15 0x3ccd9b6aaf8d32aa5bcb318225c6585c8c92fe334304f51361b33ca32caa8e97ac9717f17f2ce67c26c60b02545ab2fa1e363ccf96d34ead95557cb785cafa5bc872ca2d4bf8b12aa5b42e5670bf8c3384b396f3a4599a66f82f4a68b31d24b9c33dc1be3a4973861c25347496757d1f)
(br 111
(br 216
(k 7 19 0x60cafb6a6b4d39ed13abf9513266ecd19a90afab615f604e9346f29891725f41eab884e87f322305812a22e4c481421f4af1ca2f4e68b91aa3cd7f0cb172354d69cd56ca6ad2e096d063458bb667d9b0ad8c49726ec738e976c172c69cf1ce5a4589913125b4ddb8e67de3306b38386b69810618cf17a57ad2bf8e399f3026ecc1ace56d1f)
(k 8 16 0xa10da47ce496d1892d41721c4491d2284588b51aa0b29c2605e114235461634a886a94d31260c60caf8d33a4538c88af8d5384aa9513025c8c18a12aa5b4b395b3d56907aafe56c5c9810609723d466aaa3020c32e4b88609ea3557f2a256d1f04f9862c45a8cd15e0578c16049f16939ce13a5a31e1302167172c08fe33e57c870becd9a31c26ccbf821d9b34617c6197f1fc5782c44a8c23546d634070afe5c5c32aac6823caa9a657d6f2d4a882b6709cb2e24397f29a6ccaf8b303716a1bc658e90a734c5b8e72bc2f811eebafe39cdd94d2aa618d55a5bf))
(k 7 15 0x708e51912fe2e5c11a62be684e716e16ab49813222bccf8cb2ee5fc23c5b5c352c669c21773820d59924b8af57cea8cb34e60d7f063c9f57ca5ab67494947c3a4359426788912a3343c8a517626caa8a719634c057254e71422e415e1fc678b938470cd395b29660ce929229d1f30da3))))
(br 167
(br 123
(k 6 16 0x534cd1325982ec67926688852ca04b8c9344508832bc5bd652e4a69a12da5f4c78cd21c708bf98f33cdf1520aa8ad2f44c90e33ce508319e798334af032d652bdb91c23cce9)
(k 8 25 0xa116a20c4d8bd67d692de34c68893172594358cd2c4599c22de0b51a22cc469c257d691cb544e905c962678a71e6394b386658d16a7c4609e13826c4c986d2920cb17a30c571ea2e40667a8e11725b4ad87a8b64384f94310e2e4568fb1b569032d87704534a4969166c68215692d6594b696a1cd704685d917221c7d9431fc2d25354315e744be96d2923ec6d644181162c997d2da3ecddbc61a75acc98f6b383846096a1c22bc4b85fd5f30c698d15a43025adb955457c4c8af544e9155334df0684df2fa2a4bdad23425ed6d0be836b0e2bcdf1b12f6674be96d0659be2bcb597d19ea69c2c88c905ac7b37c49ace30e2da5557b2a2244cd0910b62d405aab6708e51a225cc31f61c465ad23341e657c65afa5ed513a51f))
(br 122
(k 8 18 0xad1966741d89f0fa254668e90e919a52ca896f0f6d186d12222c538618e514e5b967050ad2644a49512e23340fb60c4696234caa86097159c66ada13e10e2d5672e2234568f316632c61811e2cc5710e619932de59ccb96b0612fe5f4a6982588509a10b105a9c26186d0710d62bcd35a4e90588c313e5bcfcae2644cd67cdf1761a12da7297b2d22d404e8fe2d4af95e6198717227c5d9812ce708a69511d22c45a425ca89626a45a4e930c368cd37d1f)
(k 8 20 0x1a2b88b51aa5acbe8344e7534186588a318732cb38f71ce15e39c39d691ee74839c5b8a3306b391f34661c6796f0588e939c5a8ce98d36a2d4f719e35459d375a4134b3ad228cdf9a32b630c2c8a12bc659ab16933ca18588cd30e33d1f534d116b1e51676745e98d344c4867ccd32cc38688a52d661c3ccbb9a3136294ce8bb1a27b8e95a46087b86099137cc38c31963a565604e112e0c1362658b515a3ec6887d9ce2843ecb89691be2845c96235409760d1f19e518b31e604ba3e2dce552c15f33252cbda3e3dc679ca03b3ec4889f15e57c5d88939c5a8b89be668312b39be5ac518f730e30c508ce8b11be294cb033ccda96334c31ee162334df2ce28c0d533c5299d794b38b3a3e3dd6b2cc5f414261dd32ce5a4bf97d1745a45a47116f1a668cfa8c31ce6945d372ce85a4be99e2ec6f967354d13856d))))
(br 166
(br 122
(k 7 15 0x11e708cd30c71857cc31c6334b71960b524a29c3687f2d25b816a58b060b11c25bab216e20c5bb1a58c7196a544c12ea3355f0a72be30cc39692ce5d466a9e0b557c60cc31a6335371966f86449514621cc497934e5b98222cd1806f2965aab6618b311e38cc396738453838c5899d3221dcb52a262425461d5b182619be3351f)
(k 8 21 0xb70539822c46487f1a6738d51661951be5a4679ce2cd5f1465dc6580e32dd67192b58cf0b757cd18cb2ee8f837cd10aa09f37c7996a0f714e6f8d526e5dc7d8cb1b43f89153c05896eac83f36e5f8c130e0d12fc608ad39cbb82fcc38cb34e6fa3e52c9b830e4096a1fc509372fcba9591826f97714e3ec658911a2a78a330c0bf11e6097719e3dc3ec5b2e227c9b8ac89b06e6e4d18b11ee5dc9b9227383ecb126e5e4cc95f1a227c649be28ccd1591ee1be2bc4f8c319e36e2bc5d8f70e23cc67a3ec8831a5b8f72965ccbdab258d5b0c32ce66ca58ab1a63dc1ba6e30e4dc4dd4f146658e7073ace5acaf805f3267396b59cbd97328652c51b2230cd18588932f628c7b8af32661ca59734dd8b19e0cd31a60ce705a96e67c6689d3dc678cb0b71ee57cb38cf47d770589672bcc698719e3dd4f3442d6ac8275913dcd18cb19e21c5193738ce1))
(br 175
(br 155
(k 7 17 0x37c306618b919ab19ad3a45a9652da5dcbf8d519a09130c334e92fc4b9ab32e027c64b3ee98fe65cd5830c7f2b66ac688c92a2748cd37d4f3125c42fc30c58cc919a6f8e71c633a684c48d51ca2e4509cd14a32a345631c617f37c719eac185fb5aa4967)
(k 8 19 0xb93845f8d11e625c344c08b49c26c46798b1ea3342d2be99717d1925c8c10a61dc418f519a1759717e4396b2b2186175634b58d117e2da5ab4e2bc12ab487f10e3a4dc8771062cc7ab2e4b8b5acea785a56b1c616238c668bf21cac82e47a98b13621c5f8c960cac8af25c16919ab183e9eac18aa8ad96f19a5f8b3060995162c68c696ae3ab25ba926f82d4e310e2c4cb8cd0b917e728991a20b69c2678e930e0e91eac383445c9c2394b730cb385b9872c63444588719e71a965dc38c678cd292a181ca385872d65d4748ab32e3b8cf03a4ba94b61c5793e62c678ab1ca2fc871a20e930c6792e59d4f47c304d68669ad17b2c6634c59a75644f97e38ce7))
(k 8 20 0x5cb06b78b31e67b82dc6a8491825fc5a8cf1862d633caf19a6f82e4b712e71a3e0e10d397960ce32dc0cf384b52ee394719253dccfa9659c0fb37c1726f9ee384cf07497919e559ee604cb172384c58f51aa34c7d89f0634ab1f6d68a51aa5bcbd97534e33caa98147d772ce02ac5cb6e539672d256c668e11866f8bb0b92ee6545d81b4df15eb38b347c01b45797547cdf1ca554b924a19a749561bcf75ac05a9a62c4f537c678bf12226c5282bce95dc06497e6f8a914e2946795e384f73cd4f))))
(br 121
(br 163
(br 112
(br 172
(k 8 16 0xd75bcc791f21a2cc6f94b1ce11f2d46f9065dc6181fc638a330c6f8e90e5304ca8910c32e23545c4b2b865dcb517c06fb823c8b130c528c91820af186ae8739be47c5a841aae9ce5ec518b52be52c833146987a8c51aa2d4c08f70578d3186304e70a13dd5d3a57f058a1a47c529771822ba37cb31ee39c654a596f2ba7346f9aeb68ca8e918a64c5b9b111e11e2cc6389b18a68c739862d2634358d50478996c4d19ce594699bead85fcad9ea3148f85fd5f156868e516635c57c698b68a30c720cb178c1ae228e51d215c61aee15634c6b96d18f2ccad8835940e970c6298e0b4afa3c9be5bc698d73554f)
(br 123
(k 7 15 0x17f312374ad84d8dd2f60ab3146399116eb497139c62474aca05a9695745e8a52d635caf2fe52d5d14a67cb58a316e2ac6b98f1fcc3aee062587296674b535d6d1691422f4644d718a5fc61c61cd71cabb81b1174a697a20ccc8c75a4b68628e933a654c88bd0e235cb68dd574b103245ebca598e913616d61cd75954f)
(k 8 16 0x1a116daf15620c4d8dd64418e314559ea3740e26f8b70bb8a311e5745f54f1ce389ae5fc11f5dcb695e35cdd0d396d574869eac8832a5e85aaee264e085097d3d56907d29e30c6f95f2b6a68285711ba35c39c6ba1a5a56d67cb1030d6d3d4a697718a186244c491e2cc359a910e5dc629eaae96505aada534ae9ae2654b0c296a284588624f530211e604c30c32ee314378b5302a798e1023151f0b139c1f46485a863a9e39c648b26045bcc386e89d30ec094b6142bc5fcb49bb53d0d59453c2c4a595e30c2caa7816a57aee5945f4ca86bb22a7b2e1bb30ea798323cb293a2bc488f531230c4c8c9142314c1b02638c09910de23ce7574e9)))
(br 122
(k 8 19 0x2e2644a896d11e11e5fc62989192ac805fd511f57d23cbb95b3125882fe3db5a6240a15fc1a8be234aa8b130c5a992748324a694e06b34ca589732a0613566989729664ab20b5324e91ba64431c4d95d326c89a32da5f46eb0e63c6289715e29cac8b798731e65c62a96589ae26472872860829e5b59f61c4b8af14e6b8b72c4628d306196d31e4b8192538975dc2d44796d3224a99518a69ab22b203689b15ad899f106578c12f635c558b5324729d28f830c608be85a87f15629c638dd654c68c117d16635c5a8533e678d4f64462831c3f8ab2de304c6afa644ad8c8a9a64d9f2c45f42d23d8692e212a394609864c847c59986634638b718a35cb1564df)
(br 107
(k 7 17 0xc499d182244cb9850c1162538108a50b61dc710f2654b12921bc73815e5aadaa585f0f5af652ce18e73265bc6f94f564d53020654755a42daa8b22314a49621952babba9660453c2e25757729e5e8c514f312614bb99f324f73740c91622bc638a353c1f416a58ab25acd4891302c88e229e3242c4d5374e9)
(k 8 19 0x1661513121d4599626e85995531219171c7937c8f96d2fe6c4c694b16231c519aa34c2d25bda33260b10b5324c8afeae9d2181314608ad94918a294b69a335410e6a8e512229c73a1a34c5883158f1926445fc3b88f0c891e5898e3540c0afe649911a65a49718a23d1f3a4c3564165374b11aa1aa0d557cc534628c538d3162ac84c881142354c89550ee2cc34c558b51fc589d206e47cc796f2ee33ca48c118eac82b6be96f564b315a6a8f70588d5644c08991923dcdd0bf8698ab68c438b33761972d2af8d356cc709d192574ad9930de57ca88564c91a667cb48c560434c618c95f51f3a4af02b6629492da20c4d9aa3955912a6047b94aa7985))))
(br 203
(k 0 0 0x0)
(br 194
(k 0 0 0x0)
(br 172
(br 167
(br 123
(k 6 12 0x2ee18e5b42bc832c475d773665acc50de35ce119e03249170cb498d594e5031c712aca58bf0bf2fe4342ccc91cab285f8c72c4e9)
(k 8 17 0x2c47a861830ccf1be728b502d49f34c729ead3809930ce531410ed69a6384418ab1ca29c74955304c095f19e2f4ef031460b5a2f46a8c9302578a719e2135a42d27a94e09f6b46795534e3b9a68faee06355b29633d9f366af99137668ce5814a6a99e30c2f6684d9afe0d533cc0b3eaf9a36dc53856d8d322294be98106b55f2ea60451ba652d8b3460d51c2314618f529406e6c45297933ef395b6b4c0afed387a84f98d2966f41b8a52aa498314d533cc0814b6ed7f14657cbd9256b4d18a556d7731c13a2135bc5e8711491465bc5ea3e6a90d2fc2cac980c2439ea704b494e19379c34664d9533e75da70860a7326314648c2bb9ff5bc2f6605773166ccc78554c08775dc218bf1c4a4a3e6983ca3a4a8b2234c529755bc31a1e4c5b521dc638a5402bb98f52cd7))
(k 8 19 0x6b8e91de37c678bd47c868f54944197315633c5f98315e5747286a97b1de5bc16e31cdf3d55f0619ae8f8f75247099f2ee0f556cb49ab19e3543162d4508df19e2ccaf18d2d262cae9d511617c389731421e73a639d8b2b6584ef3841622b65ccaa98e6f8a91927aabe3222c457c1862cccf95f5ac77ad270951192574538bf070955634589510322e3b1e5b879cda9cb38eb497531a5dcd75ac6495d2be7aa3ea680da96ae1b36579313a45e97735a294538e519ebf81c25fc5e8bf18a33dd52d4538e524ab7840a4945e98d112654d535c5b8e51d260c708c19891ca0a11522244c9aa0992d4c88e53d5791d20d7354748e5495773bc15d3847498e2fc67abe30d4b))
(k 8 14 0x5782fcd4b425dca11ad304043866ca9ae31c61c638b52d25dca52c54f30652c306af8c31be39c4d8c53463dc6d42f43dcc18a3664a593956c071146b5b226b85a89b32235cef5dc5985a4d71be1ae1ae61c45962c88c72d45296b13a75c5e8df1621060a4d09d73666fcb496b3146b9eea79c214916e5d4b99623842b65545b8d752c37c3a89357cba9de32407d3046b9c21ae61cad86b8a7106c88932c4648d31d32b664418e589be3bd7553c4ab0e17c4197314e5d46282c416e58b22b59ae3bc56c618c1384af8d347cf5)))))
(br 115
(br 163
(br 172
(k 8 19 0x5eca88df0e2669891ca2140f2619931925544f88b2ce2bc15e708e5574d71aa33e57c334c09c15fcd495129a5540fe33470afe56c57b465240830961cc588af18670afe35ca4aba354354728cd0c98cf30630c5e8b15fc12c5885b13e1fc638472fe0cccf8c356ce137cc5017cbb162bf8324698c118abf9910fa578951ae0d891e334548d763caa818e5d99f1222c57f2aa5ec628d7324c31b313234c4d8b119243403f91e4a962618cd0810b3906708b112a6b4c532a26459caf99236951186334608ab2bcdf3a41e408add9d25c45e97729a33c868459491363945d95535c6f967074991544bb80d65550d1d26948f1aabd967334fb)
(br 182
(k 7 22 0x214569a20912be2bc2f6fab3a144c795f1226898741e224a55c4608569aa234cd12a624729650bd99a3946e9891825942ce2d6cfae233c609626b82beb58c32c46684d99f59ce9866a1a63c67814a4289d116634369622446682e2665956344e8792fa0214b1664b499d6541ad711bc66ace0bf90a1b4b113a294669a12d2869a21652ce1a6274d12c44595d35ce1)
(k 8 19 0x1ba5e8b897d30e5545799a0ad63ce913e18a264cf97117d2e22f4d10b58d132a578d737419f306639a216cbd99a61c264145f13463b2b48f26e4c298734260cf28cd2d656cc52ca13233c5e8c5374f70639be374634bd9671ae2bd8533218a30cf797d342344c3ad20c7176b29b10ba5ec559fd11a18218a615b12f66483f9f337c6c4b39ab32a374638264dd1a2b497b4dd5d19a749c22542e25acaf05a4d11bac895d09b59cb10b11a26446a9d233c2bc057b4686ae2aa9a12fe59ccd0ca95e5744e8c12d65ec2bc6098318635cc39910e213a5c42655d30e6e8274061635712ba2ce265691b4af2f60fc9935a4af306274136578c7186bf8fe33cd12c459ccd0ae95e63c6784c8bf8c72f633d5d34a629710c7035b3a56c2e2ca96959caf19e689873dc5ecc386385f4ca8cb9aa688c32bc4f9871a6b4859caf1ae13a30c628fe15eb48ab0831566397b574e938577)))
(k 8 17 0xbb9672a2654bc96b24a31c718b117735c5c4544589493162ee26c5899aaf8fb1ae0cd6446285f8c895e35d2559d591951912e22c4cd2d214930c41a033823bcaa97557c1de32a3ecc72f2644b598f17a244cd0b3b7e79c3597519a3bc7d9ab35c67aee6885789f1062b6778cf0cf88b2142f9771beac89b312c5887068b16779af0be98a60ce99c156d5f1ae0bb5ac2bc3f8df9ab20c2745f3442d65798f30e654b195d38c39abb97b31a31cd58362c6ab25ecc395d31431ab58d138d5b59c574b385b8b4ace33469d7b344b28d73263bc2beb39913063341362746b9ab2c466983344438ef13ebb8e34dce1))
(br 172
(br 167
(k 8 19 0x32631cbd8b30df9655fcc797b16618c9f20c63c3866f8cf196c98c71666cc21a574cf1863dc639815dc5ecbb8cb1860be8f26a8bb302574bbb6a2bab6833cd51766047496518f47c7b8be97b1865b5c33ae5dda37d411a62871192594bb9a302cdc35ecbb98e32c1c331d7b2ee30cc7a3e5bdbf2ac30c498d996731e5f4e596d1262b613a63d7f2da47ca6986fa85f4d395d2ce604df0beb1a604c778c382bd98117a5a46297d5fccf94d166574da9a72ce63b7eaf8d70418ad8256fc5c9651aa3d41726a8c31d23d44f902e085ecc097721c668588658b9166605bf1765ddb5027d913465fc711062e4618fa354bd0c31322cc668d519e728186bd97f2ee6381f4c0aca30cdf17732630cd7574d3)
(br 111
(k 8 15 0xc99b3644b69562fe1fcfb8ab2ce56cd318e1a133e20cbe95b32ab496f57c0c8ad2e391f2acaf95b18937e594d595b23cbfbde66cc68af8d305b56957c3f9bb30c558b895f1820b91625b472b225c5691e47946096d18a64c6ac5a59b13620cc9afe2ac434e09713562c462ace31bb22ce5fcb290d2e4ea8e91ca5c4628d70748b118459cc10c51673948689f2e235db123cd1835ce5061092172284870ba3a50d16a26b1a0d62c4319671ae08d59c6296536a6a4d1823c62b820a127ce92cebf96a1062ac6b96731d5d04189b5fcc99671ae2cebf88b1667dcd096757c418b69651065591e68c624ae94d18938ac897134213647cd096615b30cf51ae3c811c5f1ae59c31c359a11d2af87484f967314831832ce354ab1356970c5a4e29932ca0cd9421d4458cd3425c49f0d32be334c35fc312c984537e5fcc1ace09657ccf9830e90f26c4668c503a1142dce517a304c356d81)
(k 8 21 0x3225fcda8ab05d94215e6b983156b8851baa3a45e85e83dee687d0b73d4813626d44d8e91ae0478b2d88d73462e4ad9dd3520c2f08da2edc12da1ae5b5716545ecd098f296594c08af1720479ea578b917b3025c4dd98e33d7f1710bb1ae2d4b89aab68279712da2ccc08b702054b70432d71066a965a50d47d5b0b914b4345e971176142678c531e2ee6b8b487f17c658bd2e21dc638d319e2e462afe56c559832ee8fb4608f56c704cb15634cd184c9a115e7a8d7032c6291e2ed1f1ae5e8bf8b73945b4bd97f2ee56c1ea2cc5c98e63c6b97752d0d6c4c30b79b1624c19e332a312af833c6b99b5bc5db222646281864e8f5192e08cb13207545f705b31a65dc2bc9308f17657c4d98130ce90034af1764f86486f176619774340c127464b822842e84c88f0de17465a1a678d99770c533c5d9eebf8698bf89931cc98f759d5d)))
(br 182
(br 196
(k 8 15 0x60b7a6ac2446088f356638d70c112235c3686b93a394cab6230659d6919130657c2ce5fdcd1df78c4195f574c791667c1bc33c0dea596b31a598639ea2dc7bb3a2e41a757cc71ee2dcbb85a4f5172529a931c5d8f7116ca96b59c68c2ba2c8cf98731e5745717629667cc78dae69ae5a860d0d1ae18d33e31d0d3325f4b10ca97f34268c6a8d76745b832c910b91fd1f52cc30ab2d211e18d2ac6389b2e46b8af21c13ecf8598e233c1d8f51962e4c8983057ace31d5d2c4d0874cd733a684b29673dcdf)
(br 106
(k 7 14 0x2de32259cbdb322ce67c58ad21d16ecbb95f33635c1a25acbfb3657d670d70d131c2d8d59772fe5aa9611f116a596b29e59cb797b6440d16c55f1ae644e6ad2ca96a37ca798740278caf9e12d618d2d65f48f9672bc728c694b1a728c37644bd97f5946c49b97b0f21be418c31a51a332a3466888b52caf30e0d8acec68bf98d52d5f5c46c45a5912be1a25c43459f1715f5008beb06588cd06a4cf9b128c33caf8b731cd152da1)
(br 96
(k 5 9 0x6046f98730ab5a1a114a7b22394afaca1ae2f6c28c71be2c44095f2d66197b29e5bc6fa1ad095d)
(br 216
(k 7 13 0x684b88571772ba4f8a58d1122284be9910b3334c30835e32be5dcb10df19f53ca58d1684c88bb96b1be274c089f30e17b664f38af1465fcb4962be8e2d095b15e5acaf8f51ae2ccf29ed36b0695f3226e4be9622fa244b48b52e234c578be891372574306f199d32a2bccbae258ba21a265cb595d2d257c60cc6b42604beb362e253cd08684d75ac4d9b709d06198e1b47b8d719e2d5dd16e68aee2e8b9)
(k 8 17 0x1425f4b167c1a153c4699917276cb4962734a5bc63dc1ae2bc73591396394b4b2a6e4d0b3630e1ae031b222c46132a5c9a16345280b1184cab1a5c89113a294a5b865ed650c0b06644ee8af0ee6e4ca9a115d66ccf8f705a4b7344ae8ae94f2d25f4b5bc65acd19873a2574cc88939252969030c1237c689873925a57d1c4678508574d18d778cb39a12fab8995174b115f2e25a4ae8d0971332a5800b4dc658d11aef39626dc218c699133261d4b2142d6d095f2ba17157cd0b2a6942c4b8afa2e9861832d6634a5b42694cc9710b4afa634d294b2e2575e35dd9d)))))
(br 167
(br 166
(k 7 15 0xb599e56cbd8bd98e2ee5ecd717d32631e57afa5ec198a539a33a734da98f664e0ad256c2b66f9772f62cc6b80748fab63d4ae8bd5f4c7832cdf15e2cc558711063d48b19ec89621993422f4c71be5acc98af19e6685ad8d2f60bd98e5ac8f9932acd139a3d46b9ab59c0c6aca5a8cd17a75c588499a23d46bb2217d10a6fcc78cd2c4b2a6e56cf7)
(br 102
(k 0 0 0x0)
(br 174
(k 7 12 0xbe74aee65cb797f2ce1b56c591038adf98e4289f1be16f3a43a9812ce578b4967265f917b19eaf8df8ca9f93a2589ed1863225dd7730e50cbd99131c6f8d73a4b38d18c714a10a644749626a4678bfaee7bafa0af17235d9132a33cb49990c0b8a7b82cd7f30e5a8b12ce2ad910e193ac086457f0dd604b78ccafa578b3abe09d604993a565)
(br 178
(k 7 14 0x31a86bb27341aecc8c137434e6f8d7634871266ac488c70d538a1f46082bcdd122274bd2c41371363e8cb166638cf18635ca36444c831adf9821676049d1aa5bcb4816f2bcc39811ae6e8b22059918718d2d242977192274c986e8af11e35cd497f16f1be2bd376ec28c488df75cb3a1a7482aca189318e30e35cd4b8a428324e52645a8453ae61c1888f10224c64b322646f8d73a4f7)
(k 8 19 0xc081bab59bb82e073321915bcc0a866cccb859c472eed19cb3666ecad99738667c3a96731e604af0c89aa1246f8f713226e23906fc859d771772d63dc74b2261cfa85ecbbace3dc1ba4c8b509a3d4488cb3a4c8ba22eec0b9a1bf2ce748cf57c3b2578612fe6750099908d1aa6743e81be4dcc51aae0902264cf86287d23e35c6f9a26047a9c904c88533250cbb99d352344a10c71ae6aa1a748cf0d11772ac6f8871ae2f4679ee59d7d0bd20117a3a2458993621d4cc8a12c4be85f43e99f1b46e9e5038a50b826386297d1be9b91f0e2374813926444c86b9a20bf8c311a2eca1132638df1ae869d218e19e2accc85edd72de68c628c7132df9620cf21d773dda1)))))
(br 122
(k 8 17 0x439be6742b97704fb3e1db654b5981614bb8618b3176869d218932a5acc08dd614d09771ca7b8b109b8ab132468572ee0cb1866844cb2a0fe2445a8d72ce18663b3e58831c18ee188f30d952ee61cd18cb1aea58374588b733eb58c38638c91aeca9772d46f9eeb88bf983052b9260c9f3220fa6186d57d29660cb398516a5ecb799d0b13da3a4b89d13625f4d49852de5ed895dc1922c441b622944289f036b62296c289136a4c8649813a415ec89d12e2604248d89ed265f901757f2d24dcc09b50b53a46e98e2ce6fabecaaba05a4af574d194a30cb5809bb125ed672d461b823065dcc495f5759501beb397b624d1983186e0856caf2ee0af5acad97b36230ca5bf21bec89a32d46486135634c6189929632de330e6857167d4d)
(br 192
(k 8 19 0x13702be6188767ccd1eead98906999d5dd6718333a5c4c48468d11262ec69ace61cd08344c51ba614e90e51912feb582f4628f26342f45c88313630a628920be21c3789b1ae729be2de3a4df8b733a2e4d13dd6901726f8b318224487146b39a32d261c61831cdf176244c296b0b261ccc9693a4bd859cadad631cc88c489d1d26f9eeb283625789b18635ce699d6445a4bd82bc478d73066394634c5acc197b3265dc6b90eb38b3846afe314af9866cc4d86b15621cf28bbace284c18b315e0af1a22ac598c52cedf98310e2842f31c2bcd7169322594644d48830da59c508c531cca9be7497115b2ce60cb88bf8cd9892ce5fc3e8d12743a46459b2e22ac56d3728cc98d197130656cc88df97f13668cc497764c7f6c42d97b30e0cf264bb8870ae20c68c4d88318a6f8bb9912bd693dd5d)
(br 174
(k 7 13 0x32a60cc3a965ec674f71ae1715fc29659dbf1425c4af13e0af19e688344c719e35cb78b7a6e5a98779cca8c52bcbe88303895e33cd1306394e69976c59916f1af37e7c426e5797f65db1624be9892e26757f1a6534438c316e35c2fa624b8afe2dc4fa6e5bd69)
(k 8 18 0x10d1426c54b23e6f4c68c738a634f199d0a596e7b8d735660c8f9a2b39a130e5bc0797bccb86e99714a2e474b2a5a9a11910e968cc39860d735e674cc8e921ac8ad61a12ac419870cf6541ae588e91ca30e7bb1e33a362bea2539a6d46742c59114a63cbfb423881fd952fe854fe98319565cb7a0f18a1ae2dcdfa276d5373456930a0cf16e1d22dc5c967296cb98714a5a8749866343dc59cd70f73a56b5943322d661c7132a30d9126e0b5664b5967314664b89962641ae3dcb7186274d18ab1951965ac6b8c306bd672dc5596b33e30c659a328c6449b967049b227bad257813a2fb226780d35a4af2c4668b533e30cc398d1ae33d1f3454d)))))))))))

def case_3_1_1_0_3 : List (Nat × Bool) := [(128, false), (129, true), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_1_1_0_3_closed :
    ClosedState 279 (0x60260200000000000000000000000000000000, 0x4000000000000000000000000000000000598100000000000000000000000000000000) :=
(br 130
(k 8 24 0x2e4b28314b08a1166558d314a21c5cad60c3564d79871625a44e86b18a65c34cbd8971265d42b85a4cf98d65cd386f2ee6fcab5ace91c60a91a635446959524324aca72025d6b6b47b13e354c79c631cb28ed02ac6998eb595f0314d1172b493918e21c3b9652b2bb9c267a9e068a9a709590c518f33e714be9632c22bc2bd593a539034d691ca294678a934431e16c4e8ed2f21823547095d564ca9d2a58bf057979132628c32c234c2fc3582fc7d1d24d8b8a961a65842dc588912c2ea8e35a452cb099e1611f4e53454917aaf93d39c29e199344b718e23c658791ae2d54d30e5fcae96f3726245c94f38561032abc99718a689610d1394116689352c2354354e33a55f1ae0579624d4b0abe31c03e9363a59557cf69a3344a59cea48a727a06a46197963d4b594bd99d3225ccb893d2c6584a494f4e537)
(br 154
(br 112
(k 8 18 0xad8ab32a5a94d2de0c59995755905189f2d4558cf4e54b5dca89de039c9f31450afe1ce074c02b5aeead8cf156654b28dd019b79c9f1ba5945b1ce2956b01927496127c5a4ab316b5ade2dd5106ad6d5dd5d34e63cb79951daac95130e4e54b29a7b8c30cb8b7574a68a89591d27699f038ad8ac2434b698d16a5b9be1690549d26186290d14a754df544a69ce61d5f068cbb9ab2bab0a9a17b2dc0dfafed89be5746e90d14aaf8ab2de3dc6b86fc18a3f90d57c3798627c6f8d72c669ce754537)
(br 156
(k 7 16 0x16a5c44c9a11d2564a69b13466a99514e2b633cb896117a394a69a332a564539ce02c55133cadad60df11e5e4498e31521f474ad652ce70a591633cb094d0e92b653455ad6374c3aee29cf71860b696a3945382c4ad1623e8c90c335c548c53744797929219530a594b0b1e5e418da718a74ab6738b916e60d07)
(br 116
(k 8 18 0x3bc638f716a2c46b9a332230d5915b0558c35bd6b1de18d1ded899d2f22c55f5241de3dc658c35640548cd1be5ad0760cc332e2ac778a3051b625ec0b592262db12de0c988c6e81b09e70cadaf66187f1be8399757d513b417f2c4488c105fcaeb6a5e5bf42e38cf5abe31cbaa9632a244b49631de19d2c45598515a254bc8dd0bc9612d6674beb622a491332684cb97d6d4c28df32a584bcad21a734c2a4c35ed5f18e14b654b188715612218637d692c613ebdabe9baa261c37c2c2b585a89111af685ecc39856c4d09632f2335950c17042d471ad2af8f70bd8419a15e4b0abe52d37524e7)
(k 7 24 0x33c9931237c51830c6b9ce2e45587b8e70e7186bd9d53622840debfb5237ced3740ba5ece889757cca9791861a70df1225ed5f1862be9b9823dce717213218a35c378370f621c508b717231cdf16a30c2d62d6b7a0e0bf2444d8bb16638c5b8a32244f8c55e44c8b92f6044ada735b133a5a85c8b52e261c5b9beaf8c301beafaf2718c31ae68c2f2449ce61d37304d5524c7977))))
(br 118
(k 7 15 0x41c5e9b757c16eaf9ea3dc6f82f2584b719d19e19e59ccaaf2494e70691522c5f51926fcc30cf186738ef41d5f0584c31cee09d74dcd154429e4dc3bd991622ee59c1325b8c31529b942b08f719262416e4f8ef1be0609be5b9771eeac9ea70955)
(br 112
(k 6 11 0xc6ad2af8d71ee324df1ae634c78b48df36e7353959c67859c6f9513425ad696444c85b8b50e08cf12c30ce56643325888b62cec8ef1ae5a889132b48bd584d1)
(k 8 21 0x162f69992d20bcb1a264ae8b6324b585f8ab244619820c1ad25ecb116a5e40dcaf2bd98d22458963027ab237c0f86915e2dcc5304d557c2f2608629491de6a87d4e4a88c185ec9b19d0911625ec718d516a3a252ad23341c5075f96546b19933a5e4d098d09b02bdc57e4b116aca8cf1f40fac2e5b98d74cf489136a674bd89b4945aad233412560466962324e53155f1ae18e7a4e28a538662cb58b487f38a31cb58c1b2a71cb1b5e0c91a452860ddf33a644bc8415a4669be5ec18b5e454899244ca8bc8324b5af2ca85e4c914a7a4b0b824957b12533a3bc684be97962cb09635a45eabe05a4df60cb898b34eb38bf2f61c12d25f4c5af2afa6ea897531e5dc17ac897902f458b1e2655b2d2839511ee5ac0c7b1a698c9704639a53561d113252b5258cbb99f1ca5a4bdace1951f4489812fa54417ebd8df15e52cb88b3aa25f5792ee9b9494e4d1)))))

def case_3_1_1_1_2 : List (Nat × Bool) := [(128, true), (129, true), (135, false), (136, false), (137, false), (138, true), (139, false), (140, true), (141, true), (142, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_1_1_1_2_closed :
    ClosedState 279 (0x20340300000000000000000000000000000000, 0x40000000000000000000000000000000404b8000000000000000000000000000000000) :=
(br 124
(br 163
(br 162
(k 8 17 0x5ad6734c6a9591670b395e16129a5f4b49652bcc330670a6e3ec7985649512623cd3296628b32da674469831222e42345a88f14633416c68b0616d30cd18992ca2354b0c3564e133c02dad65fca798a1bc508b582cdaf16c3794b33c5342489114a264428b5302274d1172709ee1862da2d6be9612fe70416974ca160cb12ca2fa32438414e699e6264b096260c6a85784e96d2fa56cd312e3ecc18508973548759c1aabe8be8fb346a698110a585590cd897196678b913a14d2bcc90b5172214d13dc2346785b4c2ad65fcc1937674ac8e787091a34c5c97f306b3823c4ead62e45a8872ce564b08b396e5ecfb334df)
(br 172
(k 8 19 0x2da2f4d51ea2144d8cb3123dc6696118a29230a25cbf98a2ae29a2d4b4989384539ad3028f89b30c0e11aa21c21c658c90d4349bb5f45a4a118a5dcf799134caf8971823347ba9a376b699e59c2d2274b29c2544c0a3ea78fb059c8f9a35ecc0847d7b16a669696140c11e668c6196f33660d8138a64d9f1aa0b7354c0891186b495104f99a28659cf5186bdafa2f61aa5a418667d7f306d195b1068f95f29e59cb096f026caf9aa60c4786310e359bb1625842d4bd8c1122669893ed6d0a19a519626c4f9711866682844a9622b6644b32ce708142d19917045986111a334b39ea0fe2fa3de32c699627087094f1866aad20cd2da3ecb3af6a893f534df)
(k 8 21 0x18ab4b4661bde5ac30c55c5196e095644cf0578be52c419871367b9a27083546f9e606191233c7d9a737ccd27e1662bc6189b2d24fc2c44e9a211e71cb38a108d5a4688b727e6f9c2b68668618fb64437c19311f644b395e33e32cb38d137cb10f317a7b9c23556953c1fcb694f30caf16e60cb396b14e244609571924fc658cd2f606196260cb38d3644d3899142254609890b116e60c56ad24fcdf3d42ce6f819e27c618af1a66f99a1b40fe5a4c19be7aada07d9432ce669be3ccb284dcdf3dd4f5440b11ca3ec598d11a6618f7033db92be34c7b9ca0cf5ec5a8b59872fe684b88b510e39467cd315f20d9d14f1362dcc38870b54fca897b3ec544bda3e6f99ab685342f626c2f8af1862d4b3334a798337c799ea59549)))
(br 166
(br 112
(br 111
(k 7 14 0x59cab30e19a344b398f2b258d5f10e0d559c8f9c72be6dcbd8f73cc0ee4896906e134d39450c661ccdafa9b95930c678c589b2da694c38af98314261c7b96758c1423dc9b8d32ce0be6892a3556916727e2846987f1863cc67a8a5b8cb)
(k 8 18 0x157344c1aee564b08264d314655d6b2be22c15b5dcc327e6acaf8e31672b657cd118a21c5898719abb983057d6913a694c38cd2b6c898328a6196e9b8f30871960358ceef8cb10e5e43baee0ddad25ed5919aa783145894b11a23ca329e3355733cb1811eac94b55c9f9631a21572d2af8ab30c598c5564dd86b30e5d99f19615730cbc94b30e23467883334b385a55f07f12253c498f30c597d13632cf7ad2ac9931323343444ca7ebb96729657a3e062c57ad65994f3342645dc8f9872c663c3288d08d3344281e56126445ad62bc0c68d2678bd2c65dcab1692ee64cf326e61d4f3147180952bdaf2863146689b3aebb9830d78de16c669833868f987016b2bc47b5e3797318a52c951622cc328bb0b66789d344f7))
(br 122
(k 7 16 0x146564b385e82e92a5b4c12ea32c5acd318a2c44586995f4dc7991f034e3c8fe618c58568752d62c63b99f24416e3cca887d15ae099f30e2acb58b66086d2925d4419830ae5585d0c212c3b98718313731a1b4d988731e5649f57c61847c538b12442ceb5983514b7334df)
(k 8 21 0x9f2be13f2c65ac912ea354b4ab203dc95344ac88d14e5944f8d55ac5fa8a4dcaf03e96d0833244594e60c2ea8f88f15e12cf713e61c17d26cc796b1665649f31658d5f13f47caf8b105e3dcc38a728656c59d6324460c3dc178a759c4fa8a4dcba96e2d650c514b711e5ec7b99e66869c970acaf658cb487f05b49f312c195b0fe5babe18758cba96947ca28b487f4dcc337c2eec69670aa2a43f96d32a1a637d6953c7b94b014e64ace6f8f711e25454a8a28caf18261cab89105faae0a15dcd316623c0de25caf9773de53ccf99117eab8af47cc38b716928a6f98679804baee4a9a2284b719e19e27e3dcb199f19616e519825a4a289d1672ee6aab22a4e3)))
(br 172
(br 159
(k 8 17 0xdf17e60c06b69cb394e6fcb78af37d6b17e63cc18972ac499770af8bf2d41c65a8bf1ca34c3947194ebc86a95f3d675cbb8c914e05e92a5b4c78b1634ba855a8a6988b5ac16f34a1844898937ab696a057c9538c8f99b11626c69b162e2584cd95f6ccc7b1a15b334c689131e2ced28a7336a297537cb707d12a2f42dc1f65e58d28a354ba8a35dcaf0ba0a72d41aa5d5a716e0a7316db95ec685d37c72855c61302584d19951be0b518a284d52c23e89103c9aa2c45c9615b4e101858d176608d52ea047d4f5ac4394e50c7d98b11e6f8e1334cf)
(k 8 22 0xdd9aa304d0b1a5b4929751755a54b6b4bd98112e29d772d614b70cb59490334c312a634d189752ca494f1425ace52a22da5145e9c618d514be96d2be30ca7853d6d31aa59c2ab8302334b796d16b2c226cfb2dce0abe29c17d19a5d4b757d432a20cd02fc8d19a58d8d60c539692dcbe860c7d13a79a8a6f8558b72925ac2cc79819e66ac249442a8a544be94f2866f8514a496e71808f2cd7929e2e45099e3cc718b088551417766ca799ea19c27b855d6d0b58f30c196b5bcba96e19ab59561bc3d98d29e144b88871e67b897524df31e5dc5e8f52a252c14f5f4cf1ee15f55d4b15e37cb59673851f))
(k 7 16 0xbe8cd0ab32e5954f2ce2dd3737c0cd16e1fcb39691729b9be7a8cf1e617e31a274df1aa294a582cccf1ca8f8df13e5f96b162b68d116b19e31a0b32d65bada5ecdf2961accd0a52d632a634b69c92d66f8f353c7186845b8634588b52865b99a6f8e32967aa925dc3d4b896d2c22fcab83154f0be986324559626b4c19671a238d3727e928e1))))
(br 121
(br 163
(br 123
(k 7 16 0xb586318a5f4c916717a2fa62a9e624b895e3865a45b4b90534ff9d720caf2ca2c4478cf53c0c092e2ac35ace648b313638662a8a6f98718e2940dd1665655d112674af16e5dc5c86b1bea294d3244789b1620af16626cbf94b5142546f855ab22d5890af5dc1165fcbb96f14a5aca595e26411eb096637cb13142d45fc418ab10eae86f0c385114647841aee5954f31ce1)
(br 111
(br 172
(k 8 15 0x167614c09713da304c48b11c3302102304c293a18a2cc538c91423686294f2fe604b486d32ab38b89812c233e75cbf95128a4e9690e118a5846a8da8fafa1692de5ec6094f59c5a51f2c2b68608b918618a59d890a713616c4b91f0f5142478ab0c13b2274792c45788316e26c648c5214508b30ba1c4619c232660cc496732a61432ad99ab2deaf8654b29891811222d4ca98347d7f16659c1816b4ca96564cafa9ee1932ae81ec7ab121e46086487d11e2cc12a5c5d90c657457cb096d70ce10ea304c304bad233c648c11222ac09665467af615f18660cc55a4792c4284578c51662c42fa2ccc896732a16d7b05c61353c599915a4793554d)
(k 8 14 0x29a5143aea2a3e29e2ca5a5451452ca574a79835345bc16b70c55a8acf89730608d0dd355452c2625c71970172e1acac0b266ed4f21c5746c97133e584594b09a931e60cb895116ea68f2b398a60cb38b32d6654d68a7312102254b89ea18a18a7aad22da42434c2cc8f8c769c47884a032fa11e324568c153dc164429c382bda9e5b4d3aceae830d6d18a0745b8a10d6425490871ba354c184c9611666445789b14e31cab0a70d621cd996b16e26cd3514b1))
(br 143
(k 8 17 0x678d90ae97b53cb08578b90bf95e2ccbd8cf355450619692c25754511ec194634c15f30e21c4789730633cc314eb4864cbea9e32a53cdd14226c5b9775746a85a8c31561ba1662145c96114e2dc7911ec8816a3a95e29d9f514a496212e5ace19811322ac5a95e34ccf8c51c2364f51690a310e2446c8a529c17d324af0588991ea2e45a8c90762543795e69abaa282ee5ad9333e5b46a9712fa579d72be6ed4f59c55ca297b18a16aca94f02fa3c981514a896917a6185397f2a25ec3c98165419570cc88c12d2bf98929a69cb38bb89b5ed5d0af31e69c539672f65854f34c15f2ce5b4369bb2feb48d51162d45f5452bcab97b38559)
(br 103
(k 7 16 0x514d54246e8af0619776bc4b88f2dac19462e4f595f1a612e2cc6e8b914229c67cd311e588ceada5a45a8b92c2364c4834cb15744c8bd30cb28a5020459b426a9512ba5dc628a131284a9614214d312578b917a0cc478a698f30cc52ca0a6ad25ec51a9e2d45c98517a14a2e4d48c330a264509492cc12622d4f13230ca498516652cc535559)
(k 8 15 0x564c30a598612c358b10c311e848b95fc3146485716257819135a2f4b9594ca9692f6c98bb8c311eac8c88b29fa524ac962a7821caf05097d2f6ac9af1622ce2c462828cc515a644832be17caf53cc38564a5987284d794509e57c599862e260c589492be15e5a4a495131420cb3424d50d18c9534c49872122f453c618b9306584bf94928c29a61a966c823c4a95b3825ed9f32a5dc314162f1ad25dcb2a9e55c5985956730652c57c2bcaf94f084106b39830fa284b889acb85dc57ace30c17d83604b10d26cc618d30de0c357d831323141625e82557b53c4086f59ca591eae8c18b32961d720c378d30b39a6b291ea28c088f15d32a684b38952123157f02855d30c5796733e4255f15f2ca20cae98108f2ce5dc6a8b13fe698bd97f2ce64cb28d570d4f564e1)))))
(br 203
(k 0 0 0x0)
(br 166
(br 112
(k 8 25 0x518a119156c59dbf03164a95d2dc6c8d51921566fc5b8b131d5f2e60cab5a704b895d56c558698ab1aca7ace6f804a8a1575831262bc1b8a52b6af82be49ab22c54f2ae6394b116778af99f2b65146b43697116961c5e9572c42d6186bb98335667cb9ad2346314a78ef55d590116c599353c6495e61c34c1a45896e67c438c937d6747c19231cb30ab0df9565798714f11a3e82badf98f2f25789f23e61c31e64cab316214bca9e45837e4095932a624ec93963c138c92ba5acaf16e2c4c387329eb389b0ac98930ed684d8b77051f13e6f98a1bcf7)
(br 122
(k 7 15 0x79cad9bf15a14f2f4ef0f23145b86086492a2a4629751771863ca3e1bf2b6519b30a552c499753066389f0ea2345b9de1e4166d68ab9750b71922b4628b32a427c5905396e30cb98b3204a30ba9863046488d3063bc9547cd916218608d1e4c50ea2dc438c114929e15eb397314e2fa2dcb595903e67cc68ab3046187f025abe53cc72c4df)
(br 162
(k 7 23 0xc9ace6385882fabb99b19262ace2fd1f07b816b2045b9ee5f44a91a17e58ace15c4f8cf05bace53d1f0ca902b99652ba63cadace53cbe9793aa26c5f992578c318e6f95714a3bc26c5dd833aa14aa584a8b359cd902ce3ca9e37c4486117717e5cc3bc6394f33e7bc7e8b155c6f82ee8f95e31c7eace40b8211f1de5788b1360c71bea787312e674598ef13630c59c61a3e22c816b4d5)
(k 8 17 0x37c3f8c919e3dc3543f89111637d1f02fcd555c588d30ab9771466a8a91b28f828cb58598bf33d5715f2ba5a46a9be29c69ab2618af9772ea09d27228c7796924a5f8cf17733e62c33cdfbbe61cad8c131cd51673647b807919e5d4508d21f57747cb58071424945f8c7272588bb97a21c14e589650c2649a60832041a6369621ec5596519257c4f9be2ce684d88bbae208131cf08a11671e4d8b8252431c6796d11637ce9ad23041422fd8d2d237c7799133e2b66389b4e4d52bc34caf8872b210e6a98b284af9d33765acc588f18a29ce19a317e095124608b10fe3645e8bf34ccf09d067c9d2fcc397555c5793903f4b12b26357737e63cd315714e70c6995f31661cc79b28f8d996b0fe33cdf30d4f))))
(k 8 16 0x53c4b8b706098627c7ab023bc7b96f2ae0528b3304b1047cc329e5fd5715e5bcd55b464850853c8f9a60cf2de3255f29e47cdf69c7b9575742cc3c9ef18a2e4c685dc4fada2f4619aa7edad38623c1e76b49311e56ce10649915745e9d92da1795b45e80ddc32fcd533d4f18d16214e55cbd05e9696b4ec8c711e6989285cb5a1e4ec9aa0b51d7574142ada9e639092ae709de2da18e23d5d0bd2c263c4e96d53cf752cb397d0f72ee29cb38b3a4a03bdc1354c0afa2e47d1cd0b5ace63c638ef2ee3dd8512a6042b655cbc8b12645e46f90935417f37d674957d10a5849d03b2c5ace6f8d319e34e5dd1f2ae3bc5dd2557545))))
(br 162
(br 178
(k 6 13 0x599092d2644429bd16d08496663cca94f13759c59ca5a3e6eb3253414a3dcd08b913252cac9026041622d4df132564bb98116753c6d704ce99123cc99972d65dccc97d302322674b329619d714c894d59d5d)
(br 166
(k 8 13 0x1930ab162bd9a327e08a44d56d9117d0a55dd6953c6acc987b8a318633659d595ecab977205c116117d36a5acb08be9671062bcbbb22f492a60c6198a21c658b3063ace3367bad2254a58caab211a33a59cc19ef15e4e8c927ec8aba5b43570c97d3f264cbd9951772fa5ec588c311e17706a114aeb3a15e428df2741462fa4a9951623497b3341772da578851be4e8b719e124d5644c71be32c679a10d21e4598c31aa18a294b68b32ce6449533a1166a88114a5588519d2da3dcb38d311e2cc931b41d91a44296d59cce8a51aa30c254a58a547c4d5a4d1)
(br 172
(k 6 11 0x584059b0acd977584bd8717348fb46604478b718e33412a72458932354df3221aa2ac698cf1b45099138ae0a12be8714629a32655d)
(br 208
(k 8 17 0xce8dd5a4ec8992ae1672fe7b8d31832ae5fccd9bf32a5f4bd9773025acc30e397b4063dc5bace30cce98137d851bf29e33a3756937a654ab9020a10f228c408a5354354c2afa2e8793b232c618b12962148d38a5842daa796b1663145298130a52cb393f0698ab59ce29611066f8a333415e28c7b91a31c42909102324dd66455c1816744c86a8b11ee6eace7357d29602fa558931b4d52c45c8a55a44283d2ce962214248b90d230c106638a5346214c794f1724fc6f8cb1862dcd55b4d1)
(k 8 15 0x735610d533a1db1be74487146b0b0a344cd18530258459c6698e5ac344c098519a678bb8b30d2234429ee6e82356730274c478ce8b391a2c459c678ad9ee70cc19bafc82dca32ce7b42c42697713e234299ee62aba19a59c1eead94f33e59c69932174ce9572da36e16e6dcc28cd174ec9cd15e0cd274589aac88764c298313e57419a508165c32d67748d0ea2545d6c45ac528b12da294c299a67cc186f8a511653d672d62c8cf1a26a8528c50a518a6a857306ceb3212a39a314314d538ac19c105edd7162638b70b71be2cc578f52fe23c559a6b38036942628b16c4c28ba2044a8dd14a344f75a57d)))))
(br 166
(br 167
(k 8 16 0x334c894312a1aa34d590478d52ee5b4a1b2275452850dc91aa5dc3096d322ac97131c186509d10d89c167c489592ce724b137c19e5897730e7b8bd864d7b08fb7e344a190634c65891146f18d55f4b698700cda9344b89c118722d912c40d12fa294932e26386a86337c46ace142314519772da0558fa6a85594a34c618bd9673264797731c31cb3a3e0c31e4314b395f2dafa89505799334c638c5106f19beac81a928d7733cb28bd18e6fcf75a45f45f45c4c38be98750cb12cec89770f1afa1bf5ecb399331cd48cf2e25dd5908f19e5dc24cd13dd5d)
(k 8 18 0x684b588317b37cc3ae21862c422c5b8f70f21ac698cd79437c638af19e2943585f15f1be33cfa91ece85793f34e60cc78a32d65eccface68831433d5d3224dcc791f1f4528cb0cf14a5ac9913737652cb6991136618c706114632c7b8c719e0f718ef08326b395e4fcc39570b747db12f633d8928613a5b957196654668bd32661c9f91f6c428c6793f0418faabbc250d9100d36bc9315666ccf98e35e66ca58bd3dc6195e32c19d6a4be8d632c6299e0d319e30caf47d6934577070ca168c6296106791e4fc4fd673462ce5ed435742cedf9952e268cb6858bb23c8c319117c629ef2da5c43187059f3de6ccca96d23cb3af62ce314d18bd8c736668d432e2ae93f37c52ab206195e9b8cb30e5ac458d901b2c8ad2264c395730d1f1220fa0de1b46288314250cb38af23cbb96d14a638628c72da63cf71670d92ce56c2696b67c23c3c96b1a6564658c52dab499527e2ce08330659cc56555d37cf5))
(br 174
(br 172
(k 8 18 0xc991e1a93465fc1362f99331c6796d134698c31665fc678c535657cd38b72fa64d433a62ccb3b026145dcc08d316e5b437d674fc6ac389572be5bcb69932ce0b2b86244a5bc2d491ec48314e18af2be2557f2ce614d4818566cca8ae624c988b356c09a335252c17d23d8932a57c459937bc37cc98b33a659c69a7e18a59c598a78cf2fe10e59ca78af37d4370c990419d513a2dc6a4b397f7bce691e52c7b99b15f2ce53cb29831892fe60c59cca89a284c72e2e198506996a55d3f215c5)
(br 123
(k 7 13 0x5b8bb96d2ca52c5999e32a33c31c678c511aa78992fa0bf8df1327ab2a33c2e2264b12caa7bde478c90284628ab30a679675dc6f857adab58e697d18a6744c82dcc3b12654b8aee688e49673223365dcb3ac26c46e8c72f64c85d33a2f466c4685313e62b2a1af30ef2ae259415eb38872e2754ab8559a917a19e6fc6f8992546645d794bf822c6f8cf27c728578ae55dc962581)
(k 8 18 0x5789b5fcad97b29e639c72da4fc2bc6199e22d5f0da734ea9bf3522bcc988d17a594be8be8ca8c3584d49bf2ca2154f0c4bea654469652fa2cc67a125886784799518a2f4c72fa2da31426d0937c31c30ccf28c16e6297d255830b12ee1892ca70cad88715657a6e53cbd84388489d05a2ac18a8497a264b6865e0d13a57cb6bd2578bb9e310e64c3756553cc198e1923158932a3145898304e0cc2984b0be3244686490ee38c70655d12ca58a9e6face0a1166d49673366ccb2860c6ed891a65dc72ada314b283a87d2ca2cc728d31428499e0bb8ba6ccf696113eee8bd15e57ce296531d4b)))
(br 190
(k 8 14 0x585812d223e26da30c32ca0d4bb85a5f52eedd96d0b29672eec08d52d26385945896f2644d9ee19f2642ee4c8d55ecb096947d4f058543254b8b3e59c9959d893065c46199b70cb2b023542e25898130259ccab3e594d183c89f38a2c46ab8e53cab186bd83158900da588a1704b38f2394d55a4df2ae1696ec23caf8c515f33eb38e2a9ee997f04e97f34a628b3142e08578812ca53c5099b06b14223c599912e22ddc133c1062ccb70b317b2de53cbf932169754188c7355c133e6f81423144c98e142324629be3357b2fe1a32ce5b5895a4b095747d09)
(k 7 16 0x30cbd8c294b30230cc72de4fc658f7029ea198e2cc214318a52c253d1f2deb293f03424d8b918a2498e32c618b10b515e2dcb08d527e8f8f7655cd0bb96a604584c98c51674fcdf1090c232cb78bd96f7342de59cb33da69465ac27759533419130ccda126549f8caa3e68c614394b393a30a5a8b1624a78a51421692ccb494b2fe3aa8f9671e4af9892aef7855c7917b29ee98b9072ad2b391f70cc28614b896a424e48a31969f9aab6899)))))))

def case_3_1_1_1_3 : List (Nat × Bool) := [(128, true), (129, true), (135, false), (136, false), (137, true), (138, true), (139, false), (140, false), (141, true), (142, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_3_1_1_1_3_closed :
    ClosedState 279 (0x20260300000000000000000000000000000000, 0x4000000000000000000000000000000040598000000000000000000000000000000000) :=
(br 151
(br 155
(br 124
(k 6 14 0x29a27579324468a10a794d3046895e384ab95f1426489911a654b093916a132344a68345a5192b3a8a5b9870388a95e45b82e266899514d932a15f534e530e5f897)
(br 112
(k 8 18 0x1a22d5570ce61c0ce55ca11926184f15605d87f34461ad226419353d692ae5ecc19732ce508c097330659cc99691692ae2ae379733062ccd12f61ac64cd19b7342264b89572f6a799206f14f21c59883324ca8cdace5fc618a1306fc8a7995106e69b751c1a2a699d1420a16750929e594a5061b3a119671661ac418a5037b1268909324ca8346ce992264da9610b30fe28d470a13666ac7a8466eb862ce6dcdd96934664ca78a6909284132ca8bd2d253cc29651866e8849b12d24c9691fa2144494761468866cc998b30621d670d6a694f2ca64b52a88b50b497b2e6ab97f1560c335230284ad2a3a7a2c230653d692ca5cc4c9b927a29e508b51ba9c98e0674f087f122234d29956b49d0c92c26696954414a628599862646683064d86b1062cc61ad20c318eb49514e4a105b86d14a31d830d664a9a2d40ded08b70a1544b08b54f4df)
(br 71
(k 0 0 0x0)
(br 176
(k 0 0 0x0)
(br 100
(k 8 21 0x5589b424be8a12ae594619ea53cc717e31414229c56a122e4674b29a9172274424e8afa19d07e29c28a122e56912404b26c9f16e30cc737c2eaa79cd15234419ab88c73966e4ba9832d26257938c598638c533a22c2f6248c737ce91b1014aab9522dd8930227466831cd896959cabaa2bc88d29e066b826acb9b0213630cc714a0705817648d3ae6acbc99314a5d4b39a918e3685ccbc8da21a5f4719891711c629c2d0bcb0629c71882c0967352b49be3f47aa9a3645a4b2aae51c4d8c52fa3446a9691ba25c578e91be5cd9718e2fc2e26c8b48b92c66dccf96711215c29e314b38f61812e25e45c9691122d47b7ed079d316e53843565186cb9be3a57b05698e1ed58c59cce969594e599b0da91a6bccb9a91420d6eb9795c42d223567534df1662ec0cd6a4c29792feb8878d67534e315617934e388c30aa5c4e95442646a8bea9e2fa594bf29a22c5b8a73f545)
(k 7 18 0x235690a52f2af96718a67c5097d5a4c6b066fcd48bc8409913f4d28df16e224d48bd1a25c4e304391a728ab0b50cbb4a0be936c1af653cb98c537c748ab06157914259cd68d138c638ab16e364fd51455ccb9471ca9e8688c186b2e65ece09b332e2f6b29be3a402f60c2ccb28d6294219be38c688ab53432e6f8e918e2ec7197753d39))))))
(br 110
(k 8 19 0xaf9be31ca78931525dc7281dc971562fca29891524f4b093f2be5894706389727a51d7d2be5e810e344fd19e2a5692f61444c8bd8e31d2068ace55cbd9a32ca53cc70d129e5f99b3f5710cd10686fbba345452ea674d684da121091be2cc35a8ab29895a47a8a79572c62c6ce9652d62131ccdc8813326ac68b9a2c6c88618df14266ccd066ca112a26c6898e234718cb3d432c3145a4af0d66fa12beaa21be5ac7188d0cb90e25c10ecb97b18e2f57d2ae59d5127e2a531324c38b4855cb38186649fabe8e95c4678c50314c72da75d4f2e65ecb187e97b59c0ab31cfd51d69514614cc8451a23562ec5f8cf53c7193d27e9c95f3541a55acd58da5194f18a6545aa8e4fcdb9a72725ccbb93113d2720c48a916aa397b2629e8d6851b2a05c5a929e648871bccd98b6ac628598c51362ac3f544bb9395a4b998e63ce1)
(br 100
(br 195
(k 0 0 0x0)
(br 175
(k 6 15 0xbd6143654f2d21c2618e32dc5f97306dc67b5e5b8bf5e4a796712e2bc2dcb3838ec18cf2dd690b667cdf534bf9970b71d259c37c7185697d65c5c82dcdf59cb7ad23f41a2718e955d51)
(k 8 24 0x2fa33c5f8851b25d47c8e353c2fa5282dcad2ca624ac9be6a45c8be9d22ac708618294b298e709752fa29c5f9faa88a90e92de5fcb19572ce564558e14c418331471859cdf23455afa0b89813066f97b1d228dad1563646295a2a459c559b936653c4d96328e2a4629591d286825cc30de22cfd51435ebc94f0d132227c0b398e4286b15632cd118627d7939a33cb181064289534a5c4cf97b30230cd098ea79c225c578d505b8c515a2bc538b129e78cc4ace67cdf53402944dad2688a131c08317e26c4faf6468c738e0a725c2b82d10a368bf3661ac4189b2d2bd98333e628e137cab8b39ea3e54d1d219a0a726c2b98b0a6ab25f4df9830a759c6a96b32e6286f37c5d8c71fa0df314638fd3a47a88751573)))
(k 7 19 0x678bb2de24c3be67b3655cd994f1872de5ecbc8d128a544564a697f2e65bc27a5ccc3ada3f44d96f18aab97b18e6a8cf1c6ab9511625a4b28bd21230c688fd1ca25ca78df0e313e3f45b8316b4b8e6f94f534c3abe5f997))))
(br 124
(br 163
(k 7 16 0xcd9b302745e94d18d4f1a21672be6896e36268cc18971af16e0cd54469afa314b09f9514e92bc6c986394c3a6e56465823459942a69652c25445c9a63343145c8b32be5a8d10186508a9166b69a60c3192a4abe08f146265a352c689b225c19f1622cd4d27e56429cac8b110e30c6aad252cd3394cf05b9aa52ca88e530e4dcf7)
(k 8 22 0x17e6b53f2f63d4748c307a9a62447180fe429a633a7188b1365b8bf4dcb5832e3249738c6c99f2f65841b13d41872ae478b6af25a8c91a27199b2dc16e5a8d91921a4668e510e264cf4fc20418d6c4b086f30ca787f14a5e4e91c6624182618bc9c65b87288d13e34c4c94f1c6344bf4dcb5a925dc06ecbf9aa304d095f5e49c97517a1ca62a96bb88f0608c55b4c7a9e73ce298934a594ba98b37e2f577016e2fd8d69cb089d2ae0bc98917a5b897306c69573325bd952d4baabe68c53a7e5cc53ca481bd4f0c79793845fc5897517263cb7a9e2f4cf2a222d4b3dd590565c15dcb59790bdaeeaf82841f4e119238cd35a45dc16e4c8c906996e2fcd11caaf8344cf52ca7a7e2be18f2fa6fcbc9e714660cc31a6142718d12fcd58931c229cbb8688344598a134c51983384d58a709500a2698a315e3e8c9254488d515a6899d13e31a539c622c5f96e9b85dca799233c728e10bb956a59373dd4d))
(br 158
(k 8 19 0x61cb79596043c6684478da2a45c8d516e16b30ed78b11aa1dccb8cf0ae0d5684c49592dabf98e0b8ad663cbfb3e574438b716b2b63f86f19b1865ac1666e45cb3668cb599e2fa5c4c48fe09b1562d4b698664c8f5bd075a49f85c49907918e61c488d31523dc5aad24241cf24c6f028d892c23556933c654df9873dc9f9666e8a5030c4f91e66ccbb3e0b49612da374c3684ae86e8a12657f1560cb9a11a168c84ad2369bd1320f2932c48b896133ad097d5fcdb85b4e89611b4b889937ab799e0c4b1e5a8d12da5bc3444f96616d5fcc398e7b8be80b32d5891ba28465afeae88f1322a44a8a134c6e8d919a2f4bf89313e574aba1256d0752c61c1366189f1a265cef9cf37e1fc4c95d0375cd624ca8c4ad25857f36e20cc72de0b13126ac6aade5fc306354c499731eb48b33fe73c4386f2ba169132e09a531258459ade618b741c344132684b89615fcc73dd37)
(br 195
(k 0 0 0x0)
(br 168
(k 8 20 0x9d16e2a4c30186469ab18e674a35f46454d05b8ab14a0fcc72de22c659fab4833d7f16e644c49673025bcb5818e4c9560ceb9a2ccc70a141d7f36e2dcb595f2debe9a90508fe6a40da6194f2125acc72de0fd29a5f4cb97f30cb6a0eb49a60b317a28c54899734be956284bf89334a28c5e9d335e59d4f36e31428cc48d319a33a26457d0d594508668d32be6199e2d655c5ad691a27b93f0ae99633c5a5650a319e31466986839ba0dd19ad48a5099152674688a519a2e46480c61fc4fb3630ca33157f2be0b934c548d117d2646596d18a1865a465942324c72ce050afeae9ee0d32cc518cd18a64432c5595f574458f71a93450752c05caba44ade5fc0d35a4668d227443eb794606cc31a2033986af96e53c5a44c8b29c513a344be86e8a12fa4c8c55fcdb8830374648a1264be8c55fd4f31c18eae94f3dd37)
(br 172
(k 8 17 0x34631c42463b126544585dd4f5345b81c4518b71066396f116868b78e09891817545b8832da639071670c92ba2cd7f06ccb30b96846d0826788316e059aba5fcb6ade79ca6a0eb493f34c2d45a49f98105b95d2d58315d2cc629c527e694b096a5346490d66ccf2b60b7ad25f44c9a627448a0e55d5f0b799b31e678c72ae023d4d63ccf37e10cab96f30c459c720e177332644cf3866ac7b8c72ae68c099734c70b48da354e086d2da355cd3ba644fc98e0dae69896acde89933268c459ee5a95f20e32233ce297710738a79c7ab825b4af942bfaba16f2feb483aa36999734b29f72ba382628575c5284cf4254b)
(k 8 18 0x18604f986215910ebaee5954f5a4ad89913a22c9f827e6058966cd996b2c2132161264644af992c0afa2a41fc2c4bb8851522cc5b95d2846485b8ab1a230c67833ad4ad659c5ac388c92cea78da15cc715f0c31a2cf86716b79d075a4d31892fa66c11a6256919a2546297d132678644cf68c1a6051b62d497d2be67956324639a222c7b837ab396919ec497d2be68cb8abaa58488bb95f34c518c901b4c327c64cc0bc623c13e21d9320c61995342b48c52ca584b8a9e59cc7060d6913a34cae97714661899296838a78d13dd37)))))))

theorem close311 {c : ℕ → Bool} (hin : Inward c 1 true) (hc : Central c 3) (he : c 278 = false) (ha : Avoid c) : False := by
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
  have hLast : c 135 = false := hRed
  have hOther : c 142 = false := hs.symm.trans hLast
  have hCentral := hThree hLast rfl
  have e136 := opposite hCentral
  cases e128 : c 128 with
  | false =>
    cases e138 : c 138 with
    | false =>
      cases e137 : c 137 with
      | false =>
        have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        apply ha true 129 10 (by decide) (by decide)
        intro t ht
        simp at ht
        interval_cases t <;> assumption
      | true =>
        have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        apply ha true 129 10 (by decide) (by decide)
        intro t ht
        simp at ht
        interval_cases t <;> assumption
    | true =>
      cases e137 : c 137 with
      | false =>
        apply close_prescribed (l := case_3_1_1_0_2) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_3_1_1_0_2, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false, and_self]
        · exact case_3_1_1_0_2_closed
      | true =>
        apply close_prescribed (l := case_3_1_1_0_3) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_3_1_1_0_3, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false, and_self]
        · exact case_3_1_1_0_3_closed
  | true =>
    cases e138 : c 138 with
    | false =>
      cases e137 : c 137 with
      | false =>
        have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        apply ha true 129 10 (by decide) (by decide)
        intro t ht
        simp at ht
        interval_cases t <;> assumption
      | true =>
        have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false]
        apply ha true 129 10 (by decide) (by decide)
        intro t ht
        simp at ht
        interval_cases t <;> assumption
    | true =>
      cases e137 : c 137 with
      | false =>
        apply close_prescribed (l := case_3_1_1_1_2) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_3_1_1_1_2, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false, and_self]
        · exact case_3_1_1_1_2_closed
      | true =>
        apply close_prescribed (l := case_3_1_1_1_3) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_3_1_1_1_3, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, e136, ej0, er0, er1, er2, e128, e138, e137, Bool.not_true, Bool.not_false, and_self]
        · exact case_3_1_1_1_3_closed

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro c i k hs hi hc he ha
  rcases hs with ⟨rfl, hk⟩ | ⟨rfl, rfl⟩
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact close410 hi hc he ha
    · exact close411 hi hc he ha
  · exact close311 hi hc he ha
