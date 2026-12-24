import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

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

private def cellTable : Nat := 0x1000bd800434003f20021700108403002027fe00205000f93fafe4003e2000527e9f93f6fc1fe7de000567d9f58003e1f47ce0019a7c9f1406f82047be00157000c83daf61ee7ae000c1000cc8001ac00380f3bcc7a1e53d2f24003260011f000e98000cc00060efbbd000f73baee1e076e001df0000b800009d875e00226759d580089400414e9ba4751d13b2e8400390e7b9c769cd800731cc72cf0b94789c9800581c871cf1b8c7a9c58006b4001b0e1b850007d8004e9c06fce0b7d0006837ade40033a000eb000e1372dc1ba6de00107000d436ada400242001d700097362d8400378d7b5c6c9ad366d61b66acddb550007080027c000da001b0699a534ed21a868e0017c689a1352d01c467e00151000c78004e19c66cceb35000c580052400264cbb2c66195332ca4001560017464991800264003ba0001f0000c31ac64000020020e62989316c418e61e00201000fa8000a18460cc2b0461981800729805fe001b65f97d8005517c5ee000e45e97931ebc1905dcc9aed0005a800519745ce001685c971800564001a600131000f38000e40000a0020d000122d2b416a59cb5acc5b1658001916458e00063000f68000f96057e000445795d2c2ae16256cb6ab5000482b2ac16e55cb7aac5c1552eaaa19e54e000c5000b52a2a840032e000690002e8008240005ca5a95000ed292a44003d0a3a8c5314529aa24001e4a1a8453941800621404fe0014e4f93d29e9e4001660008e4e939800379384de00143000c226a9a4002e499a65000c1262984002ca001a7000a525a9612e4ac97a544d929276944002fe000d70005024a9212648e00167000612429012247e0013f0004280071c00086001f6469198001411845c8da2d0004422a8a11c44c8ea25000ca2228840016c87a1d0005f8003bc0012885a14431098005bc002e083a0c4210521a8211e40c93a045490180029c0026c7f9fd000cf800618fc3ec7e9f5000df8001b8f83de000ca3d8f58002b0f43ce0015e3c8f11f2784001460015a3b8ed800318ec3ae0003d00109800818e839c749cd000271ca724003d600036388e18000d4000386f9bc380dd1c66e4003746d9b500030800738d835c6c9ad000921aa6a400148699a500054800218d033e000b8338cd1a2660ea32c77995000d080016c002160002700115800888c430e0010500009182600c22fe000110000717a5e400016000062e8b91765c0be2dc6296d0010116a5a0c62cc639650003b162584000fc5795c320ad800330ac2ae0008b0007e800784001d85394d000238000ec0043e0021c288a1800474000344f93c2809d800034000104d9350010d1324c09c25c5192c290958007889424c529242a0911524840036a001aa2388d11e460aa22e000e90006e112444001a84390c228858004f4003720004d00025102400821fc418fd000490fa3e4001cc3d8f5000570f23c4001ee001801d8758002c0741cc3b8e4210711923840038a001fd000fd8000b400028358d50010a0d23406c19c368cd000ec0ca3206e18e0007a188618004d06017e001a30003a8007505c16e00072168598001c05815c2e8ac178558002f4001c4298a4150518005dc001382789c1404d80020c001002589500087092244002b82388d0004b8001e04410e0014410841800338400fc2287c1303d8001f4003a2000660e83980048c000801b86d000ff8000a8340ce000210010c800088300bc1885c0c82d06a16400090158550002a8007902809c1484c0e025076124002c411845000c68002302007c1083d000a68006cc0035c0d835000d280017c000b00b82c060150320a400134098240701103a08400192001780380d800424001ea000ba02809016044002d80380c0300501e0203c00c3780440001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

def case_2_1_1_0_2 : List (Nat × Bool) := [(128, false), (129, true), (136, false), (137, false), (138, true), (139, false), (140, true), (141, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_2_1_1_0_2_closed :
    ClosedState 279 (0x60140200000000000000000000000000000000, 0x40000000000000000000000000000000002b0100000000000000000000000000000000) :=
(br 157
(br 183
(br 121
(br 163
(pk 8 13 0x166c8bf4948cb4adb3c4eeb0bc05f3672dccd6560aff4a1d6a71faa098e780389f25b3eb23154f279e5f396ab3d090eb62e7a0aaa8923f4826d99915092d873f0a014fdcd2e3ac62d90fcc75d7820aa3fee3b387cfb0bcdc719110e4a45e74705abea738abeadf363c873bb4fdf792f8b274718dda4e6d54e63d2e607051669c74f79c4ef8bb44312f9ef3491361d0787e60e31f79b21c7ad69c8a1e85a39fe0add5)
(pk 9 15 0xf3e70d41612f4c30af667f3f23153dd26b8582773ba70cae7aedfd0c374a72ba2c25553082d05d6282327e57b28d0abe91171cba2685870095f0ff44b9bffef35af535ee4a6b5e955ba16567de6a958aacb0db95c6195c79f217dcd0b79a7a122b92fea92ec20a4a4be9226b7692950e2e9e55e1848bf97705ee6bf3fd25780a33e9e0b7b1e23e5415d0245a9cab3865541616793ca199226bd574c3ad0d788b51552202186d69fc559afd02aa08f2572d3f30c7a570211c0e57b9c229cd76d68ab35c5c8e1efe99100baf3f61a911e4c33223d2295d9b350570d4128255010a152a941b1576aae8504abf522ab8270a4566974f9d58f1b330c5701617bdc58b680ade3b9dd211c7c5dad86b4f2cae23bcb2bbdd1e95eff32bf8b663022d96e00caf33cade5f018e5d66d99d))
(br 124
(br 107
(pk 9 19 0x4e45560e8522b345639163a43e58d5141563b6759a148b1c538b21f2c063c5c0200959dd1da8362aea6d6507153b19228095d4d859ad5367107eb5835279d4fc9455aaec77dc6f89c28aa99d5aa6dda571d15c4e858d7167115035771915f73f6ab4f96ba0deae26a0d57561755ec4077f9386754fa61229db54ae618ed75862df7b34d9c43eabbbea48a17aa57ee3486b2b9b013f16f7324e2ad23c8e457050af3a560fd5da4343a5b38a99095cad9be5c7888b27151d8a9be020de670834ed5b4abb54fa2c7ea8b0b93f7d1506a9a7669b38812bc65b3fdf4d475d8090b348e9dd5b8d2b12280d5cdf2282a8242cebc615ebbe9adab07978f54215bbb67467d0bc336cd8e3e9bed54d455fa61096fb55a5d8efbcbe002a93e14f94e04fc9e32bbe98e813e04a0d38e27018df6b06977f6806ea7eec15eecdf253b46264547933e8b537dd51da3a9915459da7505aa1d39f83477cb67)
(br 111
(br 155
(pk 7 13 0xf729e12f6a82eeb09a4f37ebefcc18602e9fa9b019c4eeb3474b60147a8f5b56f5041bd69e1fc049603a6331b1eb5e33e954fd57e7989c054dfa086ed6b0d01a823d3ac1ac2d54389f5b67)
(pk 9 15 0x26bcbd39dd2248fae6d7787f2ee12738e6d691ceb18e0f57cb9cece6c32173c7368b7b819b5eaef93b4587ee69abe2c31aeb958e1a11be113f02f30158ddf1deed30b0eab9fd72c200d3f7496c29d5f96185b5dfbd467cb7f55dd3b087cb0bc479c1e5e18cd4fda869ad4179657748af84a0e6b0696c363af911694682defb0fbd4619d4ba5b3a9d841b7965b7cf3803be8f14d4558661e12d8618beb1367125be5a57a9e8e7f2cda035eaee4e09f5e812df6180af57eba4a08866f8e682b3d41219f170af2125459905b95fcfbe4e056c0188914092bc9d7a630a39acd8f4cdf37d8486275e9c5cd7b573e2989f5e8fe0beb13d3e7f259ee8f4224bfa8d7bf2a78ea111547769ddbf9a0ac745bdd73f89fbbf98922fd1fc74d57353872c4f44e06a1d8429cd14193d63f83fbba3d43b573c4f9be3d470148a9713e1a3eb1c9e8203bbd6c3ba9d163672c578756a9153bdcf9d780d3aa70030a9fdce5a2eef76027cc5cba7eaff380d47ad53cfe2226a21b58de1a147686b55f29c25dd5aa9fdfcb67))
(pk 7 19 0x23f31f502cd5916f542a4face7cf3516636bd3871b9f54cd1c8276fbe5f5768737dce2273ebee71e63baa393ea6d269c47406cdc32dbe9dbcb3999a76fd37d2e05471553cf2e9fab2a617363b5de3a8fc8736a6bbfcb67127961b36bdf54ae8e3b6f7fd591223d05e5b0c8d3e82e05ca8369deef2cb6573b47d58769)))
(br 133
(pk 8 20 0x19d1c3ceab4273d86023420331f3c7f19c801b7b0db51d5c67954c6c105c8c2ab4bd8eb172133c044337c2f4e383f2f4f351c35ec876bfbac11ee7b380fe691eba444ea0d08d842434b43221e0c7a685a9e4a3d7b9c829c73a8fe6d9e50f01991349c42d8e670f0d0a60a3f9d50ecedf9fcc01b08c5b51d167cabab5040d0358b1395ceaeeacf9505ee0b5eebb53e7bdc8c1707ee6922b34ea60b9f2f756ce16acd3bdd16c32bb4f960c2b95ad71542ce450417018e5d61d99d0bd390f037defacd)
(br 112
(br 161
(pk 8 11 0x12564d6cdd9af671acad1eacf5563f50175cbaacc3f4544ded36a8f16faabd2b3a0c755af73cac4396ec9a9cb35e72ef429ae8732272e98e957dcf22baab6730ad559bb06a994d66b2d5363c4d4a8a9f9cb1d7d43c29d45baaf96737c54aa5c7e92ab9f7c245a56e72ace16f7895b49ae644565b76da45ab36f848aa0d59baca9bed0d7f758212ce1e0fca81f838c8b39fc9ba63499d4c46675356390379b735ace1bce5a5eac1bccef10652f56d27e183939b5ab355d58b)
(br 116
(pk 8 16 0x76aaefad67ceb738f27e55731e6ad71743b072cce739ecc7901de92d0c113e37dfd6f31debda22ad6baa82aad2b7ff37d671c9c4742b67d19f4561e1edf72d497a5f5eadfaf32cdd9b532d8e89449f82e724891541739c5c45beb5ee83b7f35a7622d356bdf52d9f99f7d2db303ce5a92f379d44388bb7980b9f458e95b7d56ce394ef18a445f16ce93cd6ba16cffde7de8b08753050839d5efef45f313e7c9661ac8a7de1ebfb49f2b79b5cd86b228d8ead3e59f1d2bd09f02f52207fe6cffde7cabc11cfc607987693e41ffde348ecbec1ecddc7)
(pk 9 18 0x59a1cb3671c9c4967e3b6248dd61fb0743d9c707bace1ede755a870938bc68e0fbe9089d50ece6dc100a3cf92580a3ad439d4d9ceed0f1cde93f2580dccc8f69d59ddb1d78d1c482ad987691da3327929c43f5b8ec7b376541f43fa71d07ed78092c3977ad61f80a33c472ef5929c75e30a18bebbb416af679a39662eaf92c1fc97a16051627c6bd4884fb250e8bc1a6ce5ba9808042a8201505922302f8beb397c172d497848a6ab93f2299c6df350ea0d30113e3f7af0638271ec27c8492cea6de301533886bdf4bd0a3d3dd15754e8b11627dee87d36737c5a3f8da1c3f246d2a6870d60827dee9f21fee3f31b42167e6c7a464b018d7966036bcaf733f258a7fe806df6bcfc963cb38578ce23a369af7b1d368aa7753077b16ec5c7e8591783a307ed2363b671ddab)))
(pk 9 19 0x563a3911517e585d7f6082d237b94f67110a6228d4f2ee0f30cc0267114b8c9474b9168e033fc19221ee2201e0f31f9619746747110b42ba85a15be01b7e09f8f222c32428cdbe08acfdc778e9b3416fad4f11deecfe7359bd50e11796ce5c6a7b0ecc49e27d4c2bdbdddace7161a39d4710ffdd4f69461a6fbdcde5710abe4e7501bdc0217ccd0195e3af429c6ae25768b1df5b19c76bc5887c5f974d5842060094e374a6ada0fc2f80dd276971f39cf828d671fc61beadb3c47ac157277b96df4e4023e423daff19f3623f3337b4ac23e67d1d36b4ac45f1cce6766c74da9c4b8b6f09a87253abcb67c57bfd6622762ce38964e39a4affe6f2ee3f70b8b38e6d57783a46478badc134b598df18b58618f1a5d3b6d52846692d0eddbce66d9c72bb6dabe169b73334da5d2bad3eb5bc6778214979d4fc1e3b33c78830d9ae6693e93b8b974ecd8e81e5cd6acced9f678b6f0978c7ccaa044bac26fe66d68e2e67f2353c9d9f31aeafa3a6903f3e8e76348e9f76a2dc9f3e76df67efaa5541)))))
(br 99
(br 121
(br 167
(br 116
(pk 9 14 0x8b722573d3177ba3950eb265b776c4e3a3317bdb6b618f07a4519522578b0ce75871efe7fadd86768ca5f22bb68719ccfe97d9587ce4887affaf87a16ed6776d1c7fac8ef6d864e5976cca3bee9da190f5e6b5b3f307b642fe38df7c58ff673ab3cc1eb9b078b22cee20e2cc7bdd57d6e9ef23c8ceedbb46411722b94f4caedcbe1e91c9ce9957a84e14e90f3e51cfcedbb738c13fde7a3a0f7f91564750b57fb63e7dd13a3a2d0b5fd9f990c61d91f53d8b5ba1c75fe07a8522fd793e2ddcc3e3ac8fc8a8b22fdb3b6c245c8beeb34df678559e8b5f347ef707b2fb28f7471bd416ad6ed86b8775825e63be6bb6522edf331a889d9a7a3c57438eb61b93ebd337ef5f348b3199d1476c79eebb66779ae4fb587ee64e3ba4e7a66b2d7c450999d7ad632af55f2197c651e915be42ae394ef7f6d)
(pk 8 16 0x435749e72febd24a4680aaf6606d4682e0e32ae8ec3651389c770a1f522b7d5c4566fdede31c568701df27310d5c8aaedabd7bafd3970c24777acbb87047e07bd6b30eb3a27934e53a47fdaae1ce66fde3f729ecf74d60b6e18c3333da5f09e85bac4d663045f1359abefbde39edd6307d24ab3739edd6e73ac36b0db1ceb3f7ba689594295026fb4e6d22c671b597ad727e02146708a749f98af7ea1d671f3c15b3d383da21e6d3f76dee150ec200b5594e1478247a6da2ae7319e14ac2d40adf2b19c7db9ff7b7889a134864d9eb7870ed99bff0ebd42c74af8f41))
(pk 8 15 0x30c138e042a31bfeed809380f1c8b9159a08baf4abfefc3c17589acd417bb3c2bd99ceaf02ff322e026d75e785bcf1996f56f8ae1e081ae784d063ab09b0c083a5d5795950ae3e786d3d117215a0e4ef748fcc3f921736d26139cb0a4566eab28396740c359343ce78a9b41e8ebd2d7414e127f270bc393d782e7250d7d64ab3cf33d6613410a219f87e09329febd0f2722bd9d5b3682fa1d82fd5066af8b49f42c27c9aa9c6c1fd8cb7fe71c35e791af722e11e79f93a0f2c23272bad286b5e4e594e3595121b5e6d038ef21a828da2e82bf2d6616f8e87c910ebb65fe64c35eedb5de9b41353d4e8b6b13a2d1fd2923ccff2713f33ef3180e2b35369de705e9fb594e34e8e8b368e839e835bcd3d43915414e43c7e6693eed9da26a087afeaff303c9fcb69dc1d567))
(br 115
(br 111
(pk 8 23 0xcdeaea067491a08fec3c9f65f3926b3ef5d5e15840f218c23f7d4cd5bd47aa5d44435d7b237587492f8d8d42447a91ae9c2f8996ba5ded470c4432079bbc29f9751f47411b85740794c621939678b6d3722fabdc61e4ab6ce9619b0b2f82b8f2a27d0a777acfcd5ededf13060ee93396e2cea0b736aea6126734fdee6a7ae4071c779725f56db7cce54f905da6654f0477bba444eee1808a36999deec33aaecbe12b9c2aa018a2bdfdc737974f7a212fba515ee3d4f71ea32ba6723c27c888aac26197ccfe1b6dd2ba7a8e91adae62972e3478983ae89e7090c293183bdc863de5e88ba3384f975d503c9f4284be11e6dad796cfa3bfb1d60f33b591856f22d1c9dec0cbd88a9e8c1799166d1bc153d10da9862da77d5cf)
(br 146
(pk 8 15 0x15f42ffc857d2a16fce1230f1d6d61ff31f7ea80d861e8a120a8f014f1c57dbcb68ec32345c250adf30c146a4a3d4246b73f74da9a2dc94da9aeade7f9bdbeaf93ead1184068dcc46e685ff92991431a722ea80c79be2dd0be6aa04f2bb789ec75976fa2fde4e08c997cd1915748bfab1c7de6f5c9cd45ce9cdee83d16b17ba4b4c6b2f1230396f01d35aa461fcd3815e8a0b53a79abd6d2abe897ca3edbd1df1096dc4afa1faa37c20e618c849d48be44c33afd405ed9b5863dbc42d6f1df50f76f55ac5510c30f6c251a61146f5fe8da6e6f6756f238795beadb1bdbe20e115062fa95639bc20e157c55d3aafc84be1c71f9d426ef9d51e29a97438d2e5465acbe15d0b278e2aafba43f55789b)
(br 156
(pk 8 15 0xe9bcab7b077e4412f16f954dc2c45d843cf9edb9106f4d4b956b439789b79a1b0f42dfe1e6b7b5d31bc37b5b69171b48b9d0d6da67f104aa155e26f0c8d9e07975be7cb0b3cd8c2ba6f61b6833e5d85beb3c457981b79a3cda7cbead647e909c6443a680f36f1bc639eb96f8f2141e11b9b6939d22e00f5f997d8f0bd8cbef6d22ed211b6b9beacf0f7591726bbc7cb910f27399f2736d6b5e4aa13e783bcca954da4be1c6209dd22ea655c2085d27edf6787be5f90e939b5789bd5)
(br 166
(pk 8 16 0x37fd855e4ea111c83cce22ea6f76191a9a26828863e82b9267441c1d6be7d7b4d617e408d372f9f5ec24060a9a10d9dad74a65de144d4bb3dd51b79eec6b7cb27c4e36782bd86b0a141cbad67e4ce9a463591e7b780bcd16a61ac2871b7cea6eef2a0f4966d0f6b2f519e25f5f33c4c2a0adebbe6a9cda8be607e3512fbb5f0f6742d86c2465d6f16ccf77d3035a7bd096f263e64d4c7bad6c2467f8af1612f9715054fcdbdf47bb3d84f565a44e3d2588bfc9e496dd4f3680a9ebe0c53be8859f74e30fdcd2dee83dcc4eface1bd5db5ac00e63beaf939f51fabe4e2ade2088ba9bfc9f3df915c2508988824cdf01d7401cda1493d16b27ce7b7d9d789bd5)
(br 116
(pk 9 20 0x3789a35e47a0537c2ce88b6f47696d22ebbc0f47ed9f49625cdebbfb6a2d58b52bc3504f9a417e6a9f2f8410f2bd5779dd85bfc0965fc31645cbfc73e4e69f1055de1f89cbe972583ba2fc70795bef96d6b01efae0e14540d5b44307e0f1c056325e113abe5789b09aa2e7a1391710516ce1ac867d3a4d77ad81d208719e6a736afeb742c4bc8a4a459b70bfdc4731fba20f352e96ce9593ea995c9d16faa1138da1159c245803974965fc274bc8fcf347482a70f02fb9095df548930d3164e31ff9138f37070887a744d4c78f60a3c450f7f98cba1edfe2d9c368f6130829d25d5b6460a2a632ec5fbb781f8f0f354f4f35672ba9121bbc33dd20a218e960e1eaf85f3ad3c82871313cbdd36a1d28e44e2ecdeab24bb7339b4cfaf888028f2f744c26fbc8b525e9c606a7a7d635db9220f29387ca1522a7187bb6dad627903e48ac9b55f4b43876d282a7977ab0de68620a175ac410893152bf77cbebc4c27cb3c2bc70942226c6882d78be7a3c1d2083d61217de79a4b2b9162cfbdee6798e6d1aaf61667929ac1aaf57f8d64b2fdfc4e6322bdc3d84bcb9112cae358b7d7e4df3)
(pk 7 11 0xbd6325e021e500b48243184f221ed66dbc35a392cbc4ddde3d9b11c6cd6224b867b82b3dd4a6f64f28838da5c444bed63cdb8c6425afd2c30a7e5bc6f86c9f79a151d86d67e4d91c0aeacf77f3))))))
(br 133
(pk 8 20 0x3696de5a3e15c8619d466bd477b86b9dbeb3c2b93a7cab51074f3a2555cbe8a60e888ca9efde60356d729d10aa880feee9cfdd09eee92b5df4268917027b3f963bb781f8e917f2dd6cf821d4777a81a0ff4dfa4b1dd69f63f1ce98fdaea23bb7abed0ce8e0127131eabe61fa3d5bd6620b39acd2eb0690f2aeb7e89a76f9b5f6883ab2104d656d71d2bf4d9d3f961d369dc28971f96f01563fc7ab78e5d62b440e5ed6f3f297396b94e2ab3e5bae79740ff2ba9ed71d0b6689d986b073da21a1f99b4eab3a2fa3b8499e59a392c25cc3ffea4c7b9e75a2f2caad341)
(br 112
(br 116
(br 156
(pk 6 11 0x2be8b5b87b5c736d0f3ab3592a89c8a27e64b36a9954dbd245917231848b161ede3687ab1bc4fcc966d2a9b69)
(br 166
(pk 8 16 0x6f53d9c79599a45787efaabe45cd8df1f96c3f22f5f8b1cc357d1ba61170f310116b16a67eda7a25897e489eaf2ed592f5bd25a99584d7dd2d871a2c3cf4f747a3fa1f9b3916870f4038719fc910a95f02b79d27e1e31072f10e33d3fd675ef23c9b1d27356b2066e9af8a9b691ede925ece7b1effca7880ee9097fa86caf91fbc1bf60a3317e4f398e72b3f7d4f565f201cd6334b9d2729d4222d7db9df94589866973a4ab7bea7)
(pk 8 16 0x16674a6ff2992cbd79a538c749cb22ab4e1fbb6458eceb26915914d24e1e6a55e87ad3e95345c24fbb61376cfc741c7ff5673690b0fc1cb65226f1bfea1bfa0e7cff0b6736a28dfbf96c8a2a85ff83c968b07a3ce57ba8b691f7996db943d1edd26f7d57fea6d1b516bd1e6cb67c86b72c153963c95a823c8a113d7a50ea0914451fae7f2b3cd1ab917d51bfc6f2d9ad0ecb6c9735118822657ce77ca5e07e355e4964137ff9a020f5f1dd6f39caaf91e5f59d381dbf9d2e7671b22c74360dc2dd2a66d1cfdebfa29f21e1b158dfdee73d8ac6fef01c41749f29e3f339832550af6bb2db739b0d95b9bff05794506f697383cab3ab23eb5f2dd5f8b0dfc8f2e51e6c72531f9bcaa07bfef23f2bc8a1d2288335674e2f4d882691d179bd0f4ded3e945fcb)))
(br 102
(pk 7 13 0x3388a4e7ccb9bd58bd2b7d0a9f4daed3626841cf91ebd2469c2444fffec35c6bb39b2326a7ed35d5b78e688673f2ca2ec1cf92dc747f9a3ec72395648c0feb34446b23d9dbce59ed6472555bbe5729fcb)
(br 88
(pk 8 18 0x3cbf170f46cfa4d138080d4cfa3a271381a2d9dbc3d48c069be5f1eafd3387c9e99d1c0612269136d096b57cc19bafb5ce46eb730e319bd9b5ce2a6dfa469a265609acd4c9736badf5fa7a36add5833bea12210736d7c0678fbb93e4db58be2e0f284833d31be613cb6ebeed25f130af7329c6231e59dfa565e8eb3f535eb5d9c4df53b7d10dbf47a561fa0d3f5e6c62c3bab2734d5f56736398f2fd06b489afd0e86aff1e98b9b590eeb7a9e4d67bd03ef58396c8c13420f5f1bdcc7b3d34fe580d1bd729dccda6cb672c06b20f9f2fb626add39cb59019b5a4368db480a5acc796ac60ed78f01366d23a677)
(pk 8 16 0x1a42bc0274d22dc3412d3cd594c54d73493b9aba223bd38211e5cd9f4ce2088e032767c1550d8c8e87e3afade338d9fc240d7ed33e8fa3bb4ca6759c23a2da53c55f11cda756e7d07f1b53cd77a2831c6da5381e43c869b639d3e9a47e6f45e6d7561eebe03b3b7dcce6d222f5cda45b49b015a68b67596f599ae149f6f9ab27d7337fe0fc963356db5cf75f566de3f174b7e9a5af013c6ba4fb9bdd7eace98eb775aeceac35cf353454ad727e1e7de56e6749a639b4f44b2732bb17597a2bd85eb3732b5b9a5387564b6b31bc6d9c1a8859b2b2bc59360ff8362ff8b1586cacfdce8d322fe5822e377ad201274af6bab289ba677ed))))
(pk 9 17 0xbbc755e08e4aa0d44b09a24f2c70139a9e3a4decfea6b7093cee043cb9a9e73c14b727c24d87a1f8f56d448e467505175ec6f9e5c1e6ce3abcb09690756d01acdee5996e38cb6c12441decba091e92d1b2fbae9ab591eccc7e3925773257e4daa79823202def6eb1e7b7c9d71fd20fca5ccfede3cf947758d6359369f778f214bbce559974277e4cfea79caeb0a73f77536359186cac8c06e65b11936885067d6f7735fdd5f6af04f3e90ae4f1d5f73367dc12390938364e670f750afce3be436b32b9b6c8dc12ef1e9079bbffcd1df04cd6b0a2791e2669a4faed9746413c71e8efcebbc208507dfc8ee5d363e5f70429f8af93b1a3f6db4bc743a6be3f634722e94e1b59a2d4ccee78a8b6db18e63cba27736bd9c66b9bee0b79440f2a51b0890b399b67c697447e77f1b58d08ed7cefe4c0fb8c618b4bc9c5d7960fcfb161e2d793b1b780f57f98ee6cd377fbea95)))))
(br 92
(br 124
(br 146
(pk 7 12 0x11761033fe073891638229eba40e7593e35e4c2e3917d7051536a1611645dbebf8415e9c8b1e9ab045396afaf964ba4b6ebe45574d53395638615dca14ec01edd0b2baaf22c7b308bae32705bb846886df8435acc8ae76fa9c2e3ab36027abd7c965b0965745768e9bd69eb616db0bd85177dfe31392d85660216698cc23860a56da5b7d)
(br 161
(pk 7 15 0x2bc59b515f22c5b3dbcb62deae9613e45e4e5abadecc4e456f15dcee9ab3af703a6af5dafb3c4d4abe245c148598b986e4db8e9173184f22e9ab0c8b5f6f8aabaed982704d5e13d5dcee63dafadd59b158a63d3b3a872d3a2ceabafa161db3670edd7ce9c56e318e9c539790897908d7d71a2e858632cdd98b9f87ff769)
(pk 9 16 0x13e3768ed45d98876e7e81fbe5719c44e399c72bad98e616096cda413b3bdd1ecfb4b3750df57b0c09f1c1e68f2eb7fefaaf57c9cde6ecd5c12b778c5de20f6a1c24ead278c247e7d37bdf0f9950516e5ea3b0b0e6cc1173f91f80adec698754dbdae72c6613c8ef19fbdee31778eb39a5f3da0f4cfe974b768e8ba6d612f1a657d859c8622e2bffb79322b33e54d6eea1cb0113d1618ed075d09dba5cf718df799d6272c4f0124f5d4bc2c2822813c978683d8d3ed57cece59143d532292df53822d8d31e93c5b3b0ce21a4fc743a776e37d9e3f9e50444bcc68b05b11f812de834e383145efadd84ceafa2eb61153c85ed7f0b69c4b3063c35f273e51db46f45ce8fc85adc7ed24749e1c610b4f21c77348b917b47fe32ddc9f22a98f52584bf43e6ee6d459d985e46b3e77662eeb7b10d69d7cc28b02f916af6f87ed2b17c84d46b773b36b3eb725c7859b573c63a0f4fa4eddfa672dcda7ca3bf4ce10b13ea09b53c15da66f19e336bb51c368b3ebe4474e3aced62f83ca19d3bc6470d4e2bd8588bb109ebd277d7e426984be75672a1f9c4ae2b915bf1c0d4d8ed2ece71a7c2c7e4250b228098b95d4ebeb7bbf9ab)))
(br 133
(pk 8 15 0x1cec2c34703d2a3c57c28e2b1d728591703189f85b55c277145f974cf95608ba3f6e13995cde55725b9b57245cefe31d615dbceac36fbdb34fcb6be8d27d10f4dfa4705536711724f4bf90a3aed33fb3ace6a13efbc04e97ec75b56074280aed1e39a69d17e58ef9e5d0cf8e8b2588c76988b42c74d758e7b7e99be1af7797ded679f1c435b561f29c8b8749bc8d2e2a1c6ad174fcb013ca76122f4f93e16da16acfacd1dc2e08fb52d4c7edf2b828799a8f41)
(br 112
(pk 9 17 0x1d3791d9122c9db33e8275b45d7f20f135dce4622ac671a425b37a5ae39132aec2f1a619d788af5cad8e685b5e98059d6e7c9d3f5a558b323091c9f25991ae4172aec273e579389d5e9a44d43c8a93c5f33cbef05c79fc2773b3aafbcad8d2f1a9bb56c98e3ebc6ef512c7cc722e8b04e3967d64eef5459576094e9a6cfcb29bf4957a7735dfa0dbe874be9377a91d163f592695b1dc0b89e6f462229a760e3f07d6b8ea76722eb61afdea7d3f1d53618b13af48ba2c67f07f3e2e92232c961b910b0f7e4cfe90713325ae178f718ced77e8064fa5b3a7458be3a6479bcb1ddf2afb40147366f230ce8e6d482692325126f768de33b3760c48e8b5e84daefdf76e33f907e3cb98e278469e57a439f897d3b4951ec7ea080c73960f562f1809dc9e16d8e5a9a2ee55f675b16c057a67f1b6d7e9c5167d2d9f23a3e583a996d16ce9cb97e9f31f9ab0afd8b39c4b624f55f62474c19fdfb4f56abcfc84ac845956709e5b349c5bf93f0a9cb06e4f55e6f1f4d3f960127459c4220e0497fcb389b46c1b1e5b45e0f4c3e49abd5fa0669bf4486d4d5898fbd3b85)
(br 122
(pk 0 0 0x0)
(br 106
(br 117
(pk 8 16 0xde051980be350b1dee750492d0b57cda09196bcc9e392cda7e13cdf4d5897cfdee06bc9597365b6f7edbfc759f797770e5ed09039fdca6f3e6eea7bad855c5de3cf93b853cbf719d9853eef35857b9bc670b31709e48960f4597a8947a63e41864f1f9bd5c2bde5fb3566c3f25e751983f25e333aab99ae51306f17c267ebd19abb688fdcb6fa03babe16f231997184b366d6f1e5b3e5ee17a773a6d1f90e4b7bcb2357d8dccb6e93e5392787136b19fbef1dc77dc2815d41c93313d5c7e02f0b0901327dde5ea8f9c769)
(pk 9 16 0x47ce16b37bb1c247a3da3029efb82497c244bb138c7a659f8c7262c39f26171d4ce907a74d3d9fc8e8b15cf54d9f4b03e4f73a389360fd3a2c023fa605378fcf79713fb2c54c3cd6f18084f37c9fcc532587d8a5cf95e8f44b941c6c2bb53bd83d4feeec0a0287c9e67f4eed7b3abdfcb676fe42462df6bb9e2dec4683f25bebd6d0104ebd3f38ba638cc6f73a38cc27bdc5336b5dbc8e75f75674369d1f86faf8fcb604ea0c976c8cb67ee92b8cc27c7f1832558ef5bdb9b9ccd2dbe9c83b6702b1009e33b8f17795f24ed9f33566678e0ae9b0de5ad9a40ef5b15615e6d76044f0be03e689e043c52e66c7df12fab3483bfde4b0136e1836ff09e9c97b99718e508ef10beb11e618eee7174dbc25d9f61f31dd2cd38dd4b323062e85b1dc6edbb5a43b586d23771af3cc22678fee17))
(pk 2 1 0x18255))))))
(br 85
(br 106
(br 163
(pk 8 17 0x27768ea9ac48c4149e0ba57d725e5aef53ceb24f11cd9d54fd22614465bcf4aaf6bac5e8fc6466ebf48b603550a75760c5afa4d7da7e3a1b7fd33af979ebbc482f9af66cd69c8e755de53299b3aaef58a789accf089740a6b6f5df2791d177a96c1f9b52fef727ae69acde146fd5cf2685d4eef53580babb650a6c9cf02be99e0b91a3333e9bb796298f0289f73abe750c95b053a814b8054b4eb167c6c74eafbd605013b198052458ba5eef2aab)
(pk 9 17 0x8ef2d862aaeecf16204ece22766956384b11178af4489741109669d4734698047b93ddb55fe0ac2a7669fe119cd277f80976de1e51ef4fe888425b1058dbe792935d95e5c5556052176daadf66c73aca05df1c45830be48af7bb3ebd0c33785d9f657a562c85c0fbd2b2f1cfa6bbc482441049d73c3a891f26f39e44d7bb3cea8839355e39f0a77a9a5d2bb54eaeffd3c402e48cfe1a6895d876bf845ecbc4ad2851d847dc155d850967ef676558f9f27b29b0ca0b8e8e52361dbd444139e14f3caef6bbcb71ced94e50a46055cd379ac8cbb86195f935b0ef64f046ec3d9e04507679dc6781363b68c6aadb934e3853c32b053f230b6245659abcb92b8d0ba3da16caa5da611a0bc9560ed38b54a6f5395b2ea3e7f188f1619d5ce9465cf1ff8633fd23b2f1d53a9749acb79724cf00baa6f2b0dfab9e5db9b85e28d94e3adde3540a576f2e9d595cebbfd2354decae7097697586bbcae489f898968e56b21376a6f6567816909c1e458992d5f5404ac26a2c3d395b34d86953d386f73deaee26cf34ff872a7259b2b06b4d2365679855d3a2717d))
(br 124
(pk 9 17 0x29bc66f235c97ea1d9e0de4e62eeaecdf17522139b1eaf1ba4f9d526832a2de0bb35945d6799427458ed90ebdb12b3dd220b2eab48234dbc6ae1d5f2774bb80abc2c9474234249cdbc6ca459d49412b7a9d25d356097abda11dee8b3352cd8eadea22c951a57589dd356ed86c3aea99a877592ecd1d6f6f882cf24899e20899ea8727d5441dd9ee9aa75be4b25f36d63dd3d458c9172408c9e65b66c6f513bf1a5ab657961dbab641b1d2dabe483b4b1eaac563a1b8e97c410e342cc2f3f36f4bc6b2ed88e649c8bcd5deab2b4db893cae030b15b02ed0f29698d64722e03bec31be21bb21620ae586cd3aca195faed8e57027b5fb443f221978b2ea93465325da4d61bf4e2cd2bf19c8749ca3dd21cdfaa9cc35925c5b34d8ff7bc5843eaa575bf4395d70cca392b4e618e54167b92fd2b32d3a2717d)
(br 133
(pk 7 14 0x1d0ac3e322ec116eaac13b5cfe334b3d6dee671f41e176e69391a682abf4d16037f9395b3b287e79c4a13daa656ebcf1fe45c84e2d267a0d11d4e516cf5de99a56e85bb637b3acf960e41767a2e678aef202747e378fd6ec2a0886c3693b86fa60f079d653ea82cd)
(br 115
(br 146
(pk 7 13 0xff1b8eb2f1db9f47fa6a0389dbac4ae0aaf96e9e2cd9187fa6a5c73169aa2e57c271eaf9b2991be805db7623957fc745bc67c7f9d3d9b2bb78e6f0b825caf8b3645cb714c87fc9ce801dd36e6e39e35224eafd1d5)
(br 156
(pk 7 14 0x1f287d519f42d6477ffbd41707f441719e8b9d33d449be33e4f50147ede3b620fa47faa02d20e857b3f24d6fa5cd8570525de89a6b45bc2e7adec2e78def48ff547954c335587e32abdce4552d80ce237957dc1722f7f)
(pk 9 17 0x459f2f73d852b92f82841039a6dc8e2a81dee722a84eb10f6722e5bc7cf017adee21833fa5ef2ea46928ea320221a2c2b787531bc6bbc9d2dee3b6e1d5bc0e856f1fbf73c4c96beecb70d21e50936de45c627cabab3d297192320a277d564d231fa8cfa27ec7204a680eb15c80aeadf0ea877b4d05392ce6c1f85b63f94d4fca5d0b441fc612ba0cbc67dadb0ee488f2974430144897496053abe886ceac6493b0d1b7d13dadc6b33dee9f56e6fe2c33789667260b7cfc7363a62e1b3785f67ceef7bd415df43c9d0bbddb3fe93f2ce32b0ac4e394d1cee89f27e517dbd33c33dfe39f4f92e89e7a85526422313096e6adf0bd488826f3d2ea4abd8e8b0f1c9bd8c3ac73e6ef76129bd2e553610c7f19f73e097f36e97c30fc4cc66f6f8e22fdebdc104d8bd3f2d90b3e47e37b99cafa2071683882eaf4a3a98cef66c16f27c9092d4d6486537bac9170cf241367cdb8311e5ec142099fd20560e43af8e43df787198cd92d4ce23a468b7b95c33e6cbcab634dece5ebe48e8bea712c7bb2ebd5976cc66f11d465cde432b9a875056fbdbd2208f0eb2fa4897a8c2f1e4639e319bd247a93e56eef2082df2b0a22f0bde90be566f27cf3f69d5)))
(pk 8 17 0x18675330ebe58ee563d1c2e393543f7e9c84a9c09918e53a5a2a78ebf5f5e58af9d472894ceffa55059f4af1ed22a2c04597ed12cbb64a3f6fa2fcb0126a771e77abcb47bf9b1fb7f7b0a66f19fa7b4135ed37ed41758fa2551dae7f4bf458d7cb6cf8f4fb75a829d16379f8f2a8a7177ff2d9c48b27d08ea8083b47da458f3b6fe8e24f67d473793690228d791bd416f916033e316dea78cc3f96d41bc8f22702ce1b78ca6a7a3b09d65ff4476790178c45a5a35e4cff6e3ac0928968d7900479116037ba1fc791d016f08b3f19b08f3aacefdaf802bb54d0e9d9f5b37b385c9bd2f7e9299fd3d138beabcf)))))
(br 106
(br 81
(br 91
(pk 8 17 0x11dee4f299a477b9c8483ffb759d90c737b0ceada0ee576d79615ecd0773cbcccdcb52bec127947e0290737b046bc9065b6961257adeab74d5b3eb203aecf782eb139ee4aef066648c9ef5045d6773c0193c66f6f7bbd5b559c134d55cdb64d66b3c15e782e2089a758b387339134ac33aaaf1bf3c378fce56ecfa41cc92599d9e75574411f77d11d9f627c99f6459b0c1db361cf2bae3810504aef6aac883e918c27acbb6da679d49acfbdc0456dafad219899bc26ae4b7dc6df07e9ac7c1199c83782fdb6c12b9d754145301ab0919c3ff7a80813cbbc40d33ad7c6674d39fe3)
(br 155
(pk 8 16 0x179538ceadc36a72bde9caf70afaa55679cd0c1573343ce56d7b9cb3e6a87ef7bf9a6dcfb6bd57f22646944e41b1f8e50f2680b243f3946f055c0dabb25ef44cd6dabc024471bcd00d9a3373a8bdce467cae5b2709e3f6353c337560ea82f862d83ce4d5ea78d5be555705c4e020bb34d80deea61caa7e194d910de93d9ec6a76f9ba3661fb046700c7ecfbd36a72bbdc6139053de7d3d9f06f3e392dbdc01bdc66e66f4fece2f52c724d59f75af4b635338f0ae396484bf6571faccb65786d4e3f2dfdef97e5585926427498c9a9dce354c71603f7010deae4d73958ac3d9e4da2da33e7f9617a7e609d5e753e4055c1e42d5613e689b69)
(br 135
(pk 7 14 0x988272d893cb6d934f911ec4acf926bdc0829cd540de107126d483a9ec2ebabfb7c91bc5356d273b5de262f51370dc9234df1fb3caa4cd8d5f63f49127f5dec3a364597637d9e15ddb0878ed16a6dee2b96203693ef72bbc6ee3812c81b630baadf3cb271dcf55b3)
(br 111
(pk 7 13 0x33422785f31af5b5ee14f7bf39e536954d81133378df825505f18051cae85954f94be3511a72759f2dd9f376600c151077259e11071cdde75954e835259ec44f66dc15cf244be357ba1fecdf92af12092a874a5395de2deade39055df7af1a369c91017ba2de59247ac6df655598dae65501ef51bc177be494ca73caeb3aaf453f6eb6d7b954e9cd667525f08bac092e8d53eef67)
(pk 9 18 0x1827226112b95565440639ce40b929d5cb4c1379dc939004aa761fe99d304cf050e5d6c3c16d69b3e578e085bcbb57bacaa36d9e13cbf79bde3c3679543acfed27ec9c91f928e802bd3b9ec3057bb0b2058d1d9abd7242f4cd87b75f7a875e90fe26bc5e59bc4911fc04e6740fe9d9f358083ac59f763ba257bafd38b5cf1bdd6171e973617b931ce495494fcdb671237d9eeddb590cff189f256736a1a96d9e1c8ee3845659fe32745977b3bdc57075d85c7ec31b6cf362ef6767c776195c3b8e7533b3fc61f8deae0ebb0bb0c1d13dee3f36d9e6e8b50df76cfb12b9d67e3ba0eff45acbdcbbd9e48811e33a392747eb2f19355e0ea9c755ef2de3067bc8fe3b9fce09e72407dc473bbecf36aa618489546d8294c2f126bc98ffe75bbd4849539d03f76374404a677c6cdb3)))))
(br 90
(br 184
(pk 8 15 0xc33a8085bbb025d5e99b4c7fbb389194d7b627176adcd9f2f4bdf7496e6edf8cb35fc47cda639f5163352e15b3cfccd47f1af21fb0c2fe5cda46f17fae497a70627ab2b1a6fb4411d7ce2972f584ecafa62f69bb7e35fd6446c36933e55e3961b34159efada0b10abbcfcda04ded3761afcf6fa21f9b61d6987a44acc29d73c96bbc6dd7c47369b77f0b3d783c404dee79e557d67)
(br 200
(pk 9 19 0xe2a6298db67db43b99ceceacf05df2fb9366110ac31b6f953365b38811c562c336a9ac9f432366561212959e95ef9fd62a6ce18f999c02c167866aef0ac397cce5d13b106a01bbc59855918e5a9d2672ee7cdc58da2b07b6695e90c65b0ad59a858acc2a9aee241135a9e5d2aa1c96bbceaacaf15b55f59c59ae4fbe6ab70aa7d0a6f5c9d70bc62c60ab96a1227d3342b562ca602d53a9ab9e9fcda713f8e418cd851af0b578e535aa12f2e88aaf589d2b8d1ade1c6c68e43c88f549a5ded53185db655eea5992f072cd4f96fe541c28e4024e68913e7add40af9a0e8c6b69188c91f29de334d9eae7d113f9d59e67d985ea57adce224436dcd779d6555646d50144f92d9b38a62442c24cf62cf67d586db559f666c7367ceef49671010a67626f4679719a0e33eece3fe4bd67ddb4d4ce0224446a8d8f8cc36ab3dd61d851d8d89e7d9b4c7)
(pk 9 15 0x15793f95412d3af280804ef57856182ed1275e543aa3116a74d2093e844553e80af28eede2f2a6031ecc283ef5a7477507f9674a2dd9af538fbd6e38efaa57c12e6b6010a16d5f8bd53aaf46700ffaf459cbe4639b18f39ff3c6aa55998c24162d7794477aac684a127db6c3186222cbb1de993810dbc67dc10224fe2246ac8295699f205445519b72027c8a6acce5075de394ff1f7cea2bf4c37d7cb7aa1fe2435a6750245a99b4b15ea12313ad1289f7a2d44b6b30a3b7508f3e76a25b57f553e7ef11f20eee6767533a596c7467619d59e366da604fbc63a63573efa5dd66728db614fa6f0163299da7f365b0e65bbbcde635632d42e78db04ff9e0ab337beeab3a71d8335d5866cfa9cb617558c6b12d9869fdf419edb0566d3a20db73e689ffbc2ba604564f9293f24469333a7f1c9135eb3e6cd2f9398eec4e67606fe392cf91e199d7236b9a161d348629fc0bfc67cfcbfbe58bb639d89396c6a6703e6dde4699d4ee404d55e9a4b6f91e3d55de6730cdbbf8526afbc5b7355e3942c8ec49abef4e039f1c4f)))
(br 117
(br 155
(pk 8 16 0x2fb2582ae144aeb7299441730a569ccd25e423948b2167d283c8585a75448391a71398c6607a713c0f2938509d343dbcfc25bd2309ab3481ab8468d3ab559ada1387a523030c78f6ce51ca5d523e7ee5b2c837b6a7e6d6bc3c44abb91b911667f352eb5e679631ca973f2331048f3c297732af4736484f275891abba50351ee458472ae98eb0acf1980de94b8e5d427365ea2646af5cc30aeeb2c67cc788f76d5365aedb22c8f3d28da85f42dca7e4415991b4ead1)
(pk 9 19 0x359199a950b25d9e0b1c73234a4713440d62d9e7b733363839ab1470f92247669d41688538cba8cdebd18b54a1e5d7248d95b5591dee55119d4119cf3758f21634e3bdd54032b8111806ae6f1b6eb29b99ddb5581ad5d0b46bdc1e14eada7b824aeae3b29d3ac0bc925533985fcd797771bccfa4299a5de027ab8fdffc90a4af76437fa40441335ee9891bc8e048cf9214eb45a897cdf84ba75104570238bb928e05bbcfc790e5470ac2aa0f5bceacdb3139cfddc9334cf61eb5deb32f4a718cfe7c73e4bac93a89d4dee8b0ae2fa559ae692d4f73afbdf0849351be8b51f9c5d7a5def6bd0953f489c4fd6b31e478eb1d6e953c27d2a2d5662f9b6ceb0974a8fde7325bfc711c042577ab804ae777c8821594d86f02f8fdbcf406b2daf2c2aab3784ade57cc25779d63d24e3d1e0303cad6e6dade7a6ef5cd4d057eb1e2e33232b0e90f6f10499e29aebf487a792de72a5c6d558c0d8da7e554ba5105942466479e1431aebac27bbd2e14a206cf7500bc9e6036debfc966c280c047e5b655dc6d0101f6fac15d5f589aa87e02f719d9c70944107bb7b1c78984e51052e55db675469e8df643a9f95441b3230794917a566efd569))
(br 135
(pk 9 25 0x1c4fd84e5018cecd3f84106f6b6d516d418db6c065f6f6f9b4a12c25bd2e9aca0afecc69a18fade90f34edcd7f4d2aed4d897c3c84e0f29f8f2ba2f984a6b78876daed84adc476f563f4a575acc65bcad2e10424b61b3686d7f36c580d44fc06dcf9b4aca5687bdcf5de1417003cf967e9a33319f42081b301bdcda9fc137bf32d85cab865108d3201b34b9753f86dbef2c2e6567ba837c664bcf0dd61767954124698c571beb2b3ab28dabb2b0aabba16275de72bdd1e5d8717f8dcd50ba27e3fcf9fd1a751883905feed8e84cbeecbbc9d7f5703671c1645b6e54a0e53f6791b645eb6a2df61cfc86b4a5d1f828e92af5b28fa67f234d6c3396cc3b6656347f707a6489049595ef3e5c7b0a235b6cbbeec3198479a8ccbbef6605ea64820aa7bd9288ce68e4e4aa79059462ec3a4820a6f3f6a0ec7e4bb16eb0ee5ff7ed8d61752ec6db72fbd8c877233f297cf6d03dade5ace1a50158d1e4fabcd9b7aefd5)
(br 180
(br 27
(pk 9 19 0xebccb17ba0f6d474a0f057e7874dbf319866cd8e6f1f2cc333c8e7f244cd3ad1560e4af9c639c73347f92bd5f5dc3db4aab7ad3154b703230f2354d4054f2d95cee383cfbd9ac80361a51d6069ad509e0275299cf55639e0793365c39fb56039f1c2de3cb959bfdd94e80b9d59f65ee3d02bd8c3eee56619be8b52a9d433fbf236cbcac58633011b655728f2355bdb6cea8ecdb308e8beb2aa9aefc681b65f46abbd84be94add386d56f3a9aa75bd95476e78d6ac7f73d9923cd43bad5f18ea9d73d94d9ccf2ecc0f10f09133f04aaac5546833f9bd3ec7351f72db3c179a99e36c06335dea20b95ec9032e7f37a7d85dfef8d60a5decf49adef3e6a19e956d4417104af97e38b304fb3cfd2ee63c809b5e97507ec92a898ea5d3ef9731b778114adeca33d56719ef719eabd85ef3368e92e9bc1779baa4ce6720e9d51c82ebc43aea82e6a8e5824d05d78f31bc66757bb5e18cd30c2e8cc6294d6c3d52be7d4f1307572ea8e5c91305de6d98cf4a671bd9eb2a2083aace6c0e52b799a09b2f864f9a6fd537cc0e5bce793695e6b285cbdb3bf2c353c676099ef91cbaab7d)
(br 36
(pk 8 16 0x1aaa6cd2a8081a9cbb5635c92a9d4236c87e7567a9bdd78af5c90c5ceb0ceae4d98936467240afc6b9bef7250e64c733dd44b38c69d4da9e1341711b9f5e201bdc17e66fc302e3972487c146fa239bcafb54de6c067deb5ca9a371acf11facba4646bdc2ec330dd5940fc476d8b31b11cf11977045d0fcda8d1a4b95433d97ac33b997c27ff7531f87f9ec98e06e3999752ecbf9378727dc1c314d3c9c9f1f81822a7e7baab)
(br 54
(br 155
(pk 7 13 0x368e88ac95456b2c16728974413e5948caabbab82e8d7b85606e79104a30ef4954737b2b9b52833d1cf80799b1348c754f7301722cd002cea26d0be225c69737e7ab650a05378de3282ec6390794be3c40290594720ba6b070c6b074e7cd6c65b3e5292e6b2318bde780b0e39c1d5)
(br 163
(pk 8 14 0x1bc965e8085105bc8dd6b36a91baf36825f9ef78ea629fcc8de5a9fa447535676dab3f67bbd8aaf79e304fd7a17c9e40955325e9cf03fc1471e6ef1af97c550915de5d7b0be22b31b6ec54f0e34be7b28506fcf43a3aef65d59a8b6550f7a42b2a9fa34da020111808dead679e0f37787e6d2584d3f36bb533d2635df459429ecb37b36d2ebbc0dfbf48fe8c70de46f620e7acd77b0754af)
(pk 8 17 0x7e1781e02cd67c73998d77a38de4d66d1072da2bd6e31b9b3e886db0a4fe7e1e0cbcfd80a1d679f1d59e5a3a99091daf21668086db636f678059ea6da192039ec38eac6318d4c78099e4d7c866cb9cded4c45aa764d59ecf1727dfe970a1f7a5da8e7ed58082f9f1cc347f7653a39167a99e84b35619359e1f8087ac9569bdc4adc4a5d724172b33e7941caa7aee568e357ba7e1e5c9bcaed561de4792e6ae4ad54e4826a54fede560bb36cc3dd2b19d072545addcd641f90dba5c74f357aa6cf7dfc8a68334dac6cf0ad57615cc6fbd6215ee3df3cf1584d7a0fccc64d3f35c93b20af4733cd1acbf6e43820db8095d286d0acf562b8fef4af8e1ee3b0df3fcd5aae492e6aacc9ba4fb92f9fc82b2bd1e917c014a4d6f7b89e58ea79e247b29b)))
(pk 8 15 0x8a6b9ff90f17a5566c723d115dccf6334bb9c71dde580452d636ecd4bd156473928e03668099eb3393f7af702b3dee8b62e0e7cb19e2f90b680a99eab02fcd54c056256104073c15f2e11f9fcf93b693e13cea1463013b6f26a6446b6af31df3db4e7eeca747305cc6a602bbc486d429d566ec1175acd4c0417bbd943f0083ca1d718cd45aacf3c5eb6b5ef2d4c7f821473f60cfe963bd6f6bbe6ab307eb6a257c700a5dcdd55b39fe0f459540798ff39e3f2f41d4459582ad5ca7871a2df3f8e49d40d166fff2cd6d2d87cfe159f3aab59b386530e5d08d6de6a93f8449a65668cf0ac3195d55d17d))))
(br 54
(br 207
(pk 9 15 0x1459a562b8e943284f593fbfcd2ea68a744537f897f3fb19825655578e129dc0d456bbd7c5c46389073b8e3bbc782278ade58363cee5b33831a6faee6b54ae89d6552561bc6a6d50d95aef0ac4888b2c73f0a1c8f71d2e870eecd651d6c3056527f17372d5f3f9923bab1c8ca39299f52454f1fb1a392f66a5039fdd26726cbae372465957793f8148e2793c47725e4feac4415bc6da72239b59cdbc1030971ab912edb18d654d09e05f630f3b0158632ca9a7e19272392c34d025f8d31d3389b4fd7f4aca279289fab030e406cf63c58d82ac08dc68452b0cd630c152c78b18b3c4226684a13e933428cd255c60be1a6b29ddbc511dcabd6b903cee9417015d895e7d6d2c59c0c516aad2e6fa2141fae34bb2a1cb7aa155d624535697727d7f2ab559ceb00c9a0bcbaf2b97b0fc0bed5b2c7cf)
(pk 9 15 0x1826782e8e39c745974de556370405c105caa0ca88082e20af1cf27f3624727ace53f200af20ad5679b1d15c720bbeb78754cde3f796360bb36cc634702814fbee9acf1791e4fa30d37dcaa0a6a8abd64dcf973dc12e60544c30533a68079e75823678d027d30bb78038e6f03cee4bd1cdb35941664aece818f49d12e6cf6ad973c63475cd07e8e3ce09ef04051dda41c22336ccdb3e8e4a9e8fe97b16caa04f031df6d85b673e4097789e3f2c9fcb53a449f8e22083c90e3b36536a6f0b627a5c7760a52b12e1c6f4f5c3e78531a18db415fe338aee1e67a6a25cc70312f1dc8b019d21127f5c605821752918cb8d1055dbc028e3b4839b67d0d9b4032596d8d443a7492c7650a8d25c009dd1d58821463016f13fa5c3285189752e278de774a0acdb10577853782e4becc1b6f19f4de46acaa39c1c3b1))
(pk 9 17 0xa3af4b9d4746c17e62b6eee0f5dfef26af12cf12c8db7b9bcaacf17aee9b9267954f6bf91aeb8e756712758fae4bf272827fe4c76ab0c74fa4c013b363a1b61beb7819b7d0a99d0663f8e76a6026d9b66392f65575ef91c9a4bf7134eb9e239d3eb7ceb2e91a7d25fb954193ef5a1ceb9f2e1d95fac37df9eb3667b3e25cc19441f0dbcc30ec7065bdbe7536cd65045662b105d6b3670ec23be20b046639efab3a1b6f19bc6d6be4f2e48ee8e5df8d65232ef2b106cc00d9de3471d3eabc100558820905f7356ceb337877018e85f51f1e785033669558c65aab81009547ecfc707b9138bcb45a8c78b1919f236810e8ca9701aeff1c7110e43a5df4d5ac849f7070c05e992f2b8a34c74770195caa676304fe57e33a045302712ac719c2bc343b1adfbd0656305db4626779674c335986555de6f2eab23f1888acaa36f051a1cf054cea4fe0b890e8fde580795ae8beb78499ecc423a0e8422a6e4bae395545643be6ce7d03b3f73a745bc00c279096c3d353b1d64facd65ffef5)))))))
(br 155
(br 146
(pk 9 16 0x4edf57c7e457de174962609174b7b543d862c0e2e26de0bd6df27d4f4ec23df780c216c5c46122d5612bdbcab16da3ea1e152ec2af84b81cc60a75003ff0b5594d4e0f7bac34cda2e6bd992c34c14642839192a6baae82ca687fe92c8d39b498637748c14ff1b4589896c37d596a3d406392585abddbd4e9a67f0a20edf446326a8250456c67e4395b98adaf3fc302b1ae737ea8fffa9644c96bb8c7af3f02fbc00e7e15ceabc0bee4fa5f6b59bf4e5c36108603b9d8401c86e7717d58b13814cf8e68ee1a16df53eee09a1d14634589d5edea08e4960626ae44c6f438470cca9ffc958bd031e87a04963b85b4298556abc723b4fc96a62ccc9f43fc5414788de8767cfc9ac22a0aaf0cfa73767c8b9401a9a1dbd411c855e394f866d13e62eb710ba767770b64a0350698d9b45e92db73f868a7f04d0f4e535d09d4e5c3d107651860aa6e54fe23a0986550bded42c8f0ce4c37babd3aa880caacadb6f5)
(br 166
(br 124
(pk 8 14 0x752dd2c6302f6783fcf25b0c979cd2eff7de157f3599ebff579172872d525f8433f9cf5624bdfecf1630dd4cab9504235d494ce50705b3186de265925b98e5f267ed1f27500f13f3a98b9e8ebcc96ceb7564396496bc8c6cf7499f25131cbbb772ccea871e6bef2ed9929d2df77768ea39f3deff79cede6bff2e51d50eeb09a1cea4b563a89d980767b1ab33a8c5959c0aff3f1138c3c92f3a875264a0ae7039f80705438cd6e6559e7be7553875e750557b3d84cab309f2d4e96fbb7f4ed1c8ffacac508c3dabb8788f4423f2be7a670e5ed4e27cb176b08c9db6633b2aeb78eeb0a1665588965b282b325b11967574c02fb7b09d55a1d9d771284f9d496bb95865df19be5092e438e4de206949662f62299f9bc49509e9770633aeae14b84fb78bef423ff76d)
(br 133
(pk 6 8 0x1fdef69195dd2bde6b33fc07128959d868cbdfde6464abaca134e3d45a532acf3c4b18f9af2cf7babd1b5ced341)
(pk 9 16 0x854c8bff2b15dbeffbd01050e6caf78862c614979d4e625b3eff67f74e7d4060ac27d4175497052bef62182843055074d3f4ad18c846a78e15d185f556537d414dbaa12a3af9b496f60a11b85ea0e21a68c89e38574c263053d9182a79aa20e2c85db17ff38b1b0f501d621e46da053eaba469c989c4e7c4076126d3218c6e64d3e24d2e8cc9e14a6731b7ba9dd400fbc49798cea9cdbaacede39c5a99aa46561a87de641e7f6f3f6fa910febfab164b2d8c41cfc0c5b5e86b4cf426a7e3e2f6a0ab031eb6e7c3ab79a40973ee67ea614eaabcf4f6b30c425a9b39f257837f31bcb51eef309e06cfe5c9bffcd0a1f246bd47cf5899e215727e5bdd5587b59a53dacc9bfc97790729566de19d2bfd6ea78fc41505d63954f13b33673258b9fbc64f9bd2f14f6b3dc83815bff17298dbf54153caf57da7b4b9bc11bd320e4f220a1e4f0cfce441c4dfe6b7853a8599bfbcca5991b7d919c7b4a56de0b7ff203a5f6ed74acc0ae683e5afb4b89566656f93ef209a51e6b3ea7b9bdbea973d329ce1d44dacff3ef9ab7ceaa7cf)))
(pk 9 17 0x5c80b0a2c1d6f696153a2c032745d3cf3e4cf00ef89a1c15f4d790d59fb30149a1dbf414fe22c6a0201446c52c00a5a755fee07f4dedbcb129a7556713a2c960522e9817ca71a753f6a0b3e78e40a027512f8e99fd970d411f171271af21769f93ba4ea1952f0fba984e3a02d63310d4cb8dbe0feb13280406f75f9a6dece9ff99b4c213f594f0b6ac5be610114f0809d5b5bd5c139b2bcf8e384ae5b1ee4237ccb71618d38277a099555c29d50b01dbeda211d57d166df23ff98cea784cacce8a6536af9c4da1f55dd7a4e3fbcfc5c7820a1ccbf78791b69af378de3656bd1e4d5f2ce1d26f4a6b7ba25692b0bc828bebc5c78aa263fcfb19ba4dff502f8f3a838d2e4ccaf75790ff6551ecd5f2ce71e61795620b07d935e74bada7cf0c6da65a8c6c325bbaf2394e2e4abdff237a1cad67f5179bb8c6f96d2c95896b2ca0eaebfbd64dd9b3a72af1f533aef7906d8d4119fdd43c53914734e3ee1ebfc5e93099bc952f9d5598d05654e167fc80a43329acdec3fbd394f2161957af2b77399d14656795a1c153c59b388271886a4496fc5c132513e3f901c8a4b523177919fcca319d18cbb16737df99fe39c9a5d3ada7fd5)))
(br 134
(br 121
(pk 8 18 0xed85aac33ddaa30ea886573d1d71daa57772e11f0cc2320367deac4f51b51daf038c375aab3c26af264719f1c08031ce5aad9825bbb3efff489a268b87026fe8545ae61c77b6c333e0521f0abd93b4ee8f46209e26576f810ff871ee119f0f1c25dbfa2b898af1e22b8af1f0755b33082e8b0da768722e337a8b93f0aaf3e55d9e228177bb15b9d66b2f7f7fc3dbb620eff25bff87de8e6f3025559ec21fcb0ed07024c21e7f59e7f327adf3e1565c2f89464bdc2148aaf1c03a5f618af7feab29b1f87e738e732d85cd6458b71daf036e7bc8f2263fe2d1c7ee755d5b32f5edee04f33dc98ff3f92e7f458fffd7be66e383d7f9de113d56567)
(pk 9 17 0x39075678804f49dabd36f1fe8e5ec483a05fa3fb31d4147ed222c459c51c20bb6bcb7791e47fb38ee3aad98717439b2ccde872336a2e05ea4123b373771da75445c38ffa65b349fa8b9f227cb01e7972074f500c748a02d2ff22f84b90f501dfe8587e1a60ba340df322e4784bc4f935bdc07861db6b91046aaf34b5a4f363c18cc465b4ba5b0fc21b40d5428319be2cd8fd8642f183d63617bb02b08c9dc5b19f8e426f1dfc6677b885ee45cf70f08aec3521f199d4e381c4f04e399c8b8776f0eceac30f525e71c8b9bc0a770382239679d86d370e1ddbe4fbd0634aeb6f06d73872a9b4b8c6de14ea310077172e82080e8a0ada5b02f9b4bc718cef84326c6297438454f717232d845761e718e4b9bc94628be7b491c0996cefdd599eaeb1c9d09a90422eb8e45cded23b67dcc41671ee7cf367820acdf9bc84b104cf1deeaa6fff5594368caa082e74ef6f5))
(br 113
(br 159
(pk 8 14 0x310ea1e3878777b4eb448e3a6d22faa29eee855735ba65e4dbaa770436f0deb41dbd1cb6e4d1192770395f7c3ab7ac59a0915c610c22e62c26f0389e0f6df4aeb61c73100f840f22edf9f7baaca1fb790cec49659f6b9e39b4251903b9c8ec2ca4b03a824317781dce57c32f2b704fe9f97312277571d342fb68853e72bbb529cf416161ab0a781d94acdf571f9ccda4bed0bc40ee70f566d656edc36694f599865df1c8b882cbaa9fc10ceac3a6ed39c2574b7b0d18deed14fb545d442f0e0ab0fd721351a16b773511ded30e1b3cef6f5)
(pk 8 14 0x62379d6e4ae5515436a389e23fedee0b9d67842575b7ddd02edf2346fa5738f622f4b6df4b7255efd3bb853f812bd8e7c427fb12ac7379bc5170380e6de96c725bfbd7fd864a618fd4fe6fb10fcb67340fbf442e5b4bda2d68d6f7b612ab9b0cee1b52b0c1dded139baaca308492ae416cae05cc49b5734d3f8c13d3093fae69dbd42d90bb71c773962d80cae7509fd5c248cb6e76793c70205d72c309e2cdf019bc175ca2e6f80685a6a1e25b13bfcc682fc94d4b7798e9fd9b660031c3c0e57df2337d1d6647aa026a35ac8db4eef73a9848f55bc3a9555daa11754ae7545c10cc437c0f72aa4d00c4bec3ff27bc9153fc766b29d))
(br 78
(br 197
(br 135
(pk 8 15 0x8bd9eaaf51dda599325bb6768edb323f39e51599fc7a16cfecc79460e607552b9040575cbe3988b7b3d5838b81c5d679da5c82eb2b717363a5b8b062df67191e7a2e26a5642afe420ecdea5b0209fbb7f87a2cae43f781cde657244aaf48bf1f55941ddb3439bc82ed92c2092d944bc731a92e38f475eeac67b8b97409417996cad9c627cf1b3eff9ab2c703bda95c765237df54028f3663d76c77cb4fe065e63a228776b924b56a0918ef6f5)
(pk 9 16 0x27f6a9d51ced5f29811ef1de5aa8505f561ff2ac7238f48bea9d59a13fc73a95cbad504197d353fccfe3d457a7f1b67e3ef3e44cdb55154e4ff80ea71c7ab2763a8b4feed669b1db9e0d5eeadea4ba243c71c95990bed2f12172791d86f6b9679669fd9fc6a7b8db117e4f9ea5342c7a22e8fcef776dbd4e8e4a7f6791a3d5336ac45b34059eff0cdbd09e761bd47e7bbff1ce58adcc736b23c9e7f9740e354592e88d537958d4ec37a8777ae607b35cd9e761bd40e06a4c2cd3f9566a1ecdff8e0db42dfff79bcac7524ffb9d3addb1b61f2224d1752d85db2597c28b35bd84aacf041e66bd50f779907bd41a8c3758d59f97d3c46dff8e62cdaafcd7376411b6bd1acbc47481496f5efaa36d9fced847591aa2cdfbe4ba23b2512cfc8e768b5e92f9ea88b2bdfe13c8b87e6ef9d64a20ea9d63b346dcbe0736ca0fe880a98eed51ce89174606acfe97c67f4bfdaad7a06bcd9f2e85d6f6a8d576cfb93f7a7a8821768876decd084ee3894961a8f586213bbd22f47540eca015ea6afbc59bb25739dae49955c7027c7faaa095a6a6c09e2bd7a3ae1a65992c4b6576354ad9466e48ed1e6ce3d14fe37d941d47e76799559548c77506debe3))
(pk 9 16 0x30c097685a09aa8e036615966563d6f85a0b54d81e52e157a873d407a0b086f559cdb3a9bc5cbb2ca3457045fac5d9f288ede802750a774e6a203bcd5e3a80b4ab186070281814ac5a0f86d727824bdbbd1a770ee8b55e03055e9e3a2ff12cdaabcff094680829449a7175e82c9e6d9a119842d7f23b32fe5f93cdbc92791a6d8143ddd8ea996f086ccf1c0e2788e746ffc453880d673f85211fa9122c70fd5fa37a07942a5cc2b31f9bc0e22dc5ce2bd2da5e754769d56530cdf7349e035e4c2a6bd045a558d7d366b28334e9a6ce836f519f36ce5b60b62ffbabd839a559ec4c8a6c8d41609b6077dd5eac23a2b319c7fa02b35c6467706a1b7d9beaf574cd2c91dd288966d1cf975d101476fb3891b6299d3e6cc60af3e30cf4d7a743ad189eabd9f5e94cf19157a3fb3bbaac1bcacf93fcfbd8ee4b69ed19f13c55eed6fab1e4244b896ffa43b527ab796ce7d4974e30975ab4bbd293d95bc1303222d68237a38b949e7e3cd98509557845e5ab097a5822f27cb040d1fd876aaf3481a8ab796deea1b6086dabf960ba44bc33904148fe25b05f72e2cf88562f80ee94b8b34aeb10415be88dedf396f480adf564620a1c8b69e677d5cf))
(br 112
(pk 9 16 0xb8d6cdabd144776512dfa1969d5eac1dbd6959850976bf9ab231b68b7c05d40b7cd3a2d9d4de3075675334a778d0b516dd50eaa6dabd38a884e03cd62edb7c07076d598e967e5b48de344b7e3004410fd724e03250396625abef50a5e875592cc892acfb45c9bc29f2ea3db7ceaca4578d668bd56776131f8ed13d693d2ed56f8561f99fe2e672c2a98afb6e43f5598bd213ff919c76bf9015e56f0f94faaea30bc999c0aa6d5593e876f8051de94ba6a3d1234113cf194c1ea2f98fc3afc5350f7db6b3abc13071be2fe943fe97a837a747733bbd458f567191011ebf50f660da9d164b013aa99e91d4d7a750eac054715d07f50ed50fdab66d22e7d8085cd7f34dbe7cb245e92ceeb73def875f7adc84cf16d1e2fec055850deadd425e60a92234b6eab29b)
(pk 8 16 0x751faac8d0e02d9ea91de907f66e667086672675dea3d7b56150e18ead04db6f9bc5cc582bae301d5e468447e99f4e3750a3adcab1a4f881bf9ef5c6a3534ad57bd8536770a7c98b56da6a5c886bcab12b0536cd3f4573ae178282b57c2f3cd619d5387aafb92da13428afe46a737c4c7637b4c2198c9a75057fb3d10757bc1c8a6681cffcddfcfde679bcac698c773c8626f37c07bca36e883d559d6e68e367f9a03b697aff271dd9bed66140e936d5137d8d1dfb3aacd9df3aaca39b38df3a4769bb6f73499dbc1a4268eface836f5)))))))))))
(br 154
(br 96
(br 115
(br 172
(pk 8 16 0x7d0b3b013a0f85675549fda413152c4a4ae4d3af7a80e562921155a742afd1350dd6712b27f69a23de7b54b28586e36cae55349aa6d4a4aa5ae5133bd407208452bace7d77358df5c8598621bdb996954db0eb9a95ffc3fcf2d50dee899b71d6f79e5a570f9ab32b6d4ea046bba0546cd9f2ab992fa8d0da419ff6578be9464050b3abea5526ab8dca8bc81c09f356b908ec6adeacbf34bc4d527fe7f8dc55d4b40987890f5b545dcbe680bdde8e69788624dd59e43a5e8beb25bb99dffb6a57690372a9dde55951348482a03e1955aa0a99a1ba9e92a94880debd82785b63f2acd543cfcf8f9b)
(pk 9 19 0x2711f53a00f8613d57e949d8a934348e84b98f8ef9f6433da7ea5b0bdcf691f36addc68914557dea182e3f1d8e874faa22b64761f42c0ba8fa0d36e64fa2a14154cb48e8e4faeac3b39b83b1e5b44fa1aa3cfe2ca41576e65b10c09159c0f021a849f4dafd2f5731f03e49f58b5cef9ec29b83ecf94aa8b19ba7f33c2fae68c4546927f291decdcc33cc9d23e2a02d7553f03c3efbcd60385d84b455449fc3b82102f66d8eeb9a55449fd340fa89f8aaf42a6dd9e184a059f30c2ee578dcd25a04a8788a029fd5c554cf10f5c8a29fcab667b08d09737bab7bd2bfc4a21f59b5ee6f7a88404ba556b8bca4e32dc7ea1e7b5c847c9bbef5225d1fb0daf440e562a30c156667d9109d358f8dc2a8f89d3b7b3f543cf188f9903c80d9956bb4ba965fe0e30622fe5cc7ad27f77aacc395683e370787caa1bd98b566f6977886db5cbd3a1b8f6621dc779a50cf23e6bb3038d7279271ad073fc74d7f518d53ef2b5dec0f17bfa9883cb70386e9fd85d40ffb58a2c770e95eb5c372d1f0fd4aae7ea9b))
(br 103
(br 167
(pk 8 20 0x1f7abb0c2f576a5f7bb361a489501cb32b2d30c0b76fb1dbed8657043b4b7ea26de21f02f1dd62041a2689f0de20b61b9d375e66011bdb0285bc4eaee8333194be5eb6656861434df887c1bbfe9a1f7b59d92838eab30245aacdf579a107612360ce480e507253a47cc4598f931da46d9008cecc19ed4b3ed283ac44e86542e0a37566bfbd8d76e833fa7dacdcf37a0cb74fc283e8776947d8fd4375068a41620c3e0ffe96fb50c3b3a05b0a8d997a2bcb23e5aa34fc7cf11ceaad66158dd5c07796c31ba0d15c1a42fdb31e1aeac0b0d618db19102d8636ece0c09e2ae8d3a86b0caa7f)
(pk 8 18 0x767f163b9bb0cc31da2ca474e4a0e175fc19d433f258efdb9e4180bb4996ecb33a151dc2cc8d732a3b9da1a160b290eaac3a8ed9afeed4302cc20b8866db381511da66c3588f66195750663713b30bb08343cb3b0d02d44693bae499666cd0e9fcb57f03e6e8ed3e0fdeceaec76892d432906ee72d15738b3f259d404a59c0b068ef9f64b327f0e5eccb0f94d3e2cfa586b32c68652219d143832b0cda565ec2cc6f432b7b3b15d669f2ac2035865073a50ed705da47395c2e9f4ff3715c39d086e260d2b9567d0c171c00af20d396e60b15a8737293a02c96cf06959d54367c1))
(br 121
(br 167
(pk 9 17 0x5fc65d671742c131f67ac686562a15c2a328317cd97f5c0ba18969f154134580b3c7c644d256795a184c9a4a32268ce1d3e7a8d21caa476095d599e5ea0bbb69ffd0332a92f6b5686bf95bf59c0e3d5395fabf9ed1f3ce72b678ae4252a7a3820feced248bde1a395c1183aacf470a798ea8ab3e5f0ab3fd80fd5cf19bf4ae8e7695a2dcd4f293167bdeaa3bf7057cded89833568b137680e6ebdd50c941953d73db9e8a02f82f3d4f132f5768c403c8c4cccf386ed278cbe3236fb2a9ab4189f95d86b702c742af61f27f195fd433746eea8164195d372d2df0c740bed1bd476cee0aa6b05abf50f8c31e8e059d95c42d1786a1898176e15ce87417dbed00274ec799c2166455354f99d20ebf87cf4a19d9549fc579bdb8647bd4576a9d09fcae7417db5eb88388ecf21e02caeed7b23bb5db0cc86d6683bda68b19be09543e0dd0650ccd864ff1ca83c84af7fc2f07c640b3540b837b472387ff586ed106543f371161f9e0c56ead0c5fb3)
(pk 8 14 0xab1c8af747ac103721025e7f6792dce399f820b29022e1ad278e0a8992cf16a6e558e476a8faa11e94a682c09148eaa41805631c0b9bd982a0aad8e32452a93004169ba8b56cc1f4722e7b0686741079e769b9ff685a369f9df682d8dd34a520e0b02d504a2afaa6e7fda0581fa95a834839d87eae0b3821a5bb49b87dab66a227fcf000f24cdcf662655fa46599ba9fc15b129a31e9f))
(br 133
(pk 7 12 0x4e6e5905cb59d827147042e3e5a3a6e3881f3b738f374592cfa171d8ed58ee89f51630ca3660bb8f969fda406997c7c9cdcce03e6f6ba9373ab88ce7502d7259356706a242698e543989acc79b9d4fa3b85d8343)
(br 124
(pk 8 18 0xcf28be9a4d505cd2a22a871f43734a3b20379c542a0d67d980db3e798592bad2e4b155110406fe8e5aaed592f5d7239d59eb300e75597268a3a7c2deb8f5c90acdd3f2e48866c3f5155cdc34e559b4bb0578ed5050decc10464af146cdab6f4f8572b11ecdd9b4dda40b0e51c49a97cdfa6d517d2607906a6e3d7242a1eed9b079474d4ec6e7db3348fad50882b3c369eb927de70aee66d06371c90d695620808a1aeb36029b9a7b6ad4586b27dd7082390dc0b00de9f2bb9a720a20b0dd2239c8c883c9466a8b26c78b397cac663254e6ff22be933a0ee6f66459169bd992d4fd93987e598f15760445ea8a87737250ddf56ad992c35d985577e722c6e0d229d5581b4f9b67)
(br 112
(br 163
(pk 7 19 0xea41af5821e02796732b2288be5817f3fa894808455a148fbb16528cacf2dfe48a13daf013b2b3a8162b2da34f0b5f4972552682e02c1ac1e722809d4d5599ab43ed3cb02d44056a508c3567dccb60d6579104dd0d56276bf80b3fda41aceac582d0aa7899b01527502c6e7e796b2de2e44e4564f8a0d54e5ea9140b01041b1a3f5)
(pk 9 15 0x977d56efd0dcb33f405d9bcd2b0ddccd9a402ee63e6d44d2fa17aea9a4ea5205a886c3702d68eb375432b6aadcd8ff1fa2fa6081f82df57f069a498715bd1a186e528d2c3665b9d82520fcd9eda5686d454fbf47702e8602c3e6a83ea46a82f0686697961ba9f46511ca37aaa7c3f2d5fce587a2ca5af1dfef053f2e3f251f368a4ec91c9e2d5130ff87260bd992cea33e7e0251751dc0d8793f2aaf51b79ea96236bae2bcd9971e9f76964723b8c2f3d3da859f8ee14f557bb2edba92cd92f9d265acc8fcb165fa5bd99b238ed2ec3635555792bf2c7bb1a2453b0d6353b36a0c83690dacbcb1cba915ccec412b0aac9e9b2341a59432fe55739d4dacea8f9492f9b43b4d8f568e4ad2c1cc5fa3621f0fd51fe27c1e25072a969af6f15e2ecb502a20b3b8b101229580d2a8998baf5fe0366ec5dc066a3e6c1cae4b227d8816534639d))
(pk 8 17 0x564605bb44135c8caf0c26671b595c802137263b94413b666088e7146729a582757606e5ea7553ee7edb04fa3b6ccfaa7dca39c378e2bc159a33a7219dd46c4daf14f6bfd534aa0af1ce96cce258e788fd77bca748e6856651b70fc726188e4a36cc36abb9cc933a3d3eb8c35862ce388e7cd0c918133ba8e30fcbd24a06f69dd2d739b3889a6b2b088347502852e56b134b9ce63ba89a5c46bfb4e71b9aed26c58d92b359ae69ed946ce3d3ce8059e9c45e959b38be836b4e21e87936cc0df6ab9d5f4e9667dbb83d08b516fda1e39a0f3af3fbec930960545165b5995b3cbe1cea2dac73e86e753a7343)))))))
(br 88
(br 112
(br 176
(pk 9 19 0x699d3efd6d48ccac52f58b659f3887412fb7d53ec5090f4fb7e9bad59a99c66eb551a2a12daaef357336d3eecd5093b4d45596cbac2ca5b756626aee9f71a235eb776c555e121dcd46a919356eb15dd3e3b67cb07ea7dd899c5f51d5e6399f1f967d8b51a9d83254b2dd124cf1378aca5378ac94bf2bd42b4d478fcaa03cc297fff9154062c73760db35f2fe2609106cd40f3b67df959d7a2c5dc98e8826509fa8d2c5297d5c8a16b7329a516bbff99e2e751bb66be12c99946567d5f1a9d8f2e5c54dd1225ac9d8da03d0712d659f629d6be3a94af5f95ea027aaa6be3f9a291e03cc4f593e33fec3a77e5834cf8f5ba3286e52f64b173f91a93dce7aac5501078b15ce5dd163a4b9e2e0252ca4c9f62996cd7cf62fe244175837cb328dab2a0ca812c376b64fa2bdaedd1c506afe7f64876dd67d16834be13d50a45f5ea5cdd1bc7fc37419498bb52dda75e8b027acdd283955aa7ff3f808777dbacb23ff2c0476cf94882dd32877af3d8fd513c0e12fad594b04abf8a3583eeecfaddcc7d47abe62a5b995e0f57dd8357365bd3b9b)
(br 156
(pk 7 12 0x7d5c46406632d1c474b596c5316dc06b55ed5ac8b296715ed3ec56d35c8cd72b3a2dcf88f3b7ac5f2c3a0b1e9bd6a8342f497351513dd9cc96e2b207a177a0592c355917bd6fd25cbe177330cc3d77f76f53535f16be045a2abd0ff34acd5dac85eb166aecf9fdfae2b23e89b)
(br 161
(pk 8 17 0x3ccb2b3a0aacf8a65983ab16027ffcda163d5b8e2f06695b96997ae1a816cf8491883b20f58968552ad58336cf163b0f8f59ba556a9b236706a93f16582367ec50b3fe5f8b9fb10762dc6154cb2b60afe7e540dd79a7cad8a368f1241c413746e9b67d51af1db2d40bff2e79b8caa1677a4674dd2f47e7613c3d9c7916eaa907e9baef56762d93487e6b8ad88c9b29761db9fa4ea05baced1af84671b2388fd16375aa56466b5bd3ec5767b2a81af4954d2b7bd0792ab5caf54e83c96bb6e6fd2698c9abd2e7c88dd12af7b65a4d0bd2a25aea7d8aeecb3a7)
(br 166
(pk 8 14 0x577afafd0eafa5ad749e321b2b2bd60d9fbea597538a386ca8cb740fcd95957e88c0ccdd38b57fcd365654b3e79a0faf3f456fa1b324ac1e2ef499020e9afdeb07d0f1631c51cc92e64956e86dce03eaa8383f7695be82bfa8ebd29723318f5b88d4f2b3b50e977d4dbef581e5684135beeafc403368d8f36dc57ecb156e657eeb8ca67239b55f36516aad2e54470901cd919fa9ab71f11b52291b6d655a5e92ceaf203a77d406059963d067f36936be9aa90f32d43c2780d3d901d59e61ea47aff3ad7cdbefb)
(pk 8 16 0x5f657692cd83c36c18b396305db374414a8353e6b2b4ece1e6997d8f4b9cfc89bcd5abb954239b653891a9f02efe0ccfcff909143b3e0915e87fb2ad7d4bea60b9c7e8b0f4efa0166d06e0435b91015a138265674712c0d025dce5348556ac9e5abd658e6ca8094b5dccaf6fa8dd6ac701361922cfdf50132bd8bd0f7e8dfbc16757cc0dd1b87ac57f3f7fc5af4328f24d4ec53ac1a1f9d5af6e87e3a1b874373ad7dfe5408b33f1d7b369d496599b5ed583c9594bd3ab822a8cb52ab17cfef8ae383054ad719f8992dab5f3880c9fadb123cc60d42d6267dceff162ce56be3a04318fe0d7f09eb7162a7efef7aa1feb13f8f145acc93ddab33a9a65f2b1cdbb)))))
(br 124
(pk 8 17 0x8bf2c48988b2b93836575d13e5d9842d742e8925d7cda3ab04a026d57a3abe7328362be830f36aee68eac574dd0b0f6badd0eabfcb1d6b3197d57c3dce15bb36a3fc68ba8affc58d37422b3a283458a2dd039b09d5e05e12c1c7d502bfae1eae6d3756b7138e3afe59f120e3ea96fea2deae743b57cb02cfa6d09d59966e15cdd6ea31c25b8937475bb9daa740d38adc1e0d3b4f945f6af0afabae92d06877326a031869d5d6bd5dbc5068baf8ae8b0f4764ab3e241f397754d8be15812ba8804ae3b0874406dccb9c39c0f2ec75d44cdab6aa3eb803ccabccab31add68b55f44f)
(br 133
(pk 5 9 0xdd2b2cbaa3aa9e5a38ee19c7fb36a6eb1834757824d16654aa517565)
(pk 9 18 0x363e0df2cce8e87184d8169b8069d3b96eaf33ae50e7500dabced8a83f61b32d9f4726f8aed1d7557827b07732f6bfaee6c79665aeeab33a5543b9ba88440ffb68d07d3c06c9e247a1b969b01ff24da8a3bb0959b485b020dad22ec402763adea7c16705ea3cd99183666b36d59f8e2cb38ee466eb3eda99f11abbee0ea9343ed90e48f6d45d0f836cacc2bc5a387d6434bbc959ddd9f3646691236a8b540d4bb9de92d752a81bb5238ebe49b73b48e2e4b16ba83a92ee6bb4d66da5b57283723acde5ab465fc8c04f76607ee6acb052e1a24ed5e543200ebc349c66e458e9daeee66c7c33cdca4da2af5736faad66b701276af593e99c9ab33a86e1cc0baa2eef17a9a2f40b73fae68f3ded4755cb5c12ee9789592ad1ed6624269cb27975d611599d43f2cc767195ce29bddf46af03ef51d5f1ac4a17f3eb30f3aab8dc3bb313557ae69d7d24723555a4d95067e3abe750d2bbcb5d43b1d5c8eec092a9b6af39b48f9b2a009e05ccda5534de95c9a54d9defe179fd19d152c57ad70dc2d611dc0e1d293184dea3c8e631d2076b86fb536239d3383b5ea2aa56340e2f1635cd69b262897a038826b2536fa5547b3d565))))
(br 80
(br 112
(br 165
(pk 8 19 0xe739e2c50f219d7a3d1b26ed9344f8bd7cad6d810b6beb75272c30c75a7d6299c5b9d16686003f746a7f2edabf5b627ebc1abf810589b13d69184c72a72c09bda9f1c04dd3672c062dcc8a8a4499348e4a556d0c53fde29b7cc23f3027dbac4db64cba1857fb49a630d54be80c9f64beb5d4ac5b9fd9e88a7cb0335b6ebaf83ab35fcb55b8e6b2b7a189e0e7635e47b433a85bf58a06a277)
(pk 9 20 0x7b6c2f2a26012294d904c972a3efa6c137d1f4d8a1933742413ed792f58fdf668815e2780c993f86ca84c546c8dd81ed7a18a93f9b67d4ec9782d5668b389cda122a3ad4fafeadd8eb37496ec0afa1bfd7aeb0f3fb255f2a133b09563e6df7920e208e47636262d09ed1c5f7abf744399d4e0af841d4f3f3ec33ab76dfff4723d8e4e29f9de85fec9f9fd1579be5ba815e0932d67368dd1f06bebe756872cf29e68e5d78821b5953e48f336ad09f376c7a65a0f5ecf83c5f472a4e58020e974189f397cd68e579369c4a2631fc83c4dafa9c4b6bc169359af8b35f01d2e89b4772cb96f2c7f9c1da79f93fc8f2ced8ec9cb675b876af9b1f064993f64a792f38ac9d8bf903efaa70f1a2ea0aff3d8d10dbcb57c2786db5739dc7c28627e88ec1e2ce6d4e5754292876e153695e1f3a7e8e4f3497b9b48bc98baca732ce21fa7c76a1b54a419f6358915d87d59ba266ba1c4c9fcdbfd02ab73a6943f3016b87cbf87c0f809d62eb726b43b291011f26536635cd2b36ea1c7428d887d9f13cc92a5887f56c9b8e2c8f968db20c3c7703e0277b24fe6c2cde8f8d7f37e8b71bf6d5759b612a7cb3e9ccfad71679ce587ea8d63237e58db67c5))
(br 124
(pk 8 13 0x1ba56123aeb4736cdacc1b66c1bbb4fabbcdd26f2c76ab8ddf2eccab5c7454d899cb0f277963ed999f545d472cd5dce137c3e68e47599c4ba598430d36aeac1584e19ba0b9b47599b61c55848e4175956d974572e82f67e5a298a0589c07e49a4095b85d8465ce73517d23816d5619a4a9b1b6d1d5add643e87a39bd526137b77e996a8e4fa15c0a89d97349c36d20e126ea8938e56cc4f)
(br 133
(pk 6 13 0x23b49c8023f915ea24d7df867504f34c7a1822d98f9ae9dd4a59cfa3ba6e4b3883712e298c561f698e170eb8a39bf8f6273aa3d98671e0768a8ed7ed860d5e28e543c1)
(br 121
(pk 9 16 0x36df39370bafe2a0095a0b3aed073c49a3dd782ced9ca85bd0d6afefd8e452607a0976b5e371e84fadb3a83059d87c2b87942cec3e58cdce8739d9baf437419974f93c72a6322d982d26de202adee8b5ae074c56fd50e1f2f36616accd6649d8fb08dd07ecc5d1887aa1cbeb4ecce2793d526ae4375edaca0e03bef0f85c09e36ccce12d9c1d5750d37b3ed1e804017744c24dd4297195a086be6482e9ba692f16acdda67022bc71b88d129ad6bb50b2387d98f80bcec848598b99c3205968ce4d666202cef49f02177b326122eda5f8e2795362cc3dae750e36670c3fbcc43f8621fecd0e268e8a1333852fdc561d98ce1efd4dd1c0465ffbcd85d2bc18964361bb57ab33a675a2647bfa28676b1da219d33ad471f79b07b3dfc4f57ed430876d99d66472733f387966670e6856a1c674ebbf5d5c1)
(br 106
(br 216
(pk 8 17 0x9cae27d7f2ef21ed9d87d45d4077fa8f82f3b0f2b83b25d647d37a440b1d57cd5213e9d515dd64da72d0d5d744f2fde1436acbb0ff9a083abbea1d0959aee76b23e27c3c369dea99efeea6c0eee6016576b15cb424ce57b9e24e860b82f8ba35db4305d8766391d99cb27d3699c121c77a1daf4d99cdaf342e391302c01606579ad20eb2858bd3ab26d1f0b26dbf9faabd0dd40824ac724e1c9db5902bfba8518587d6ebbaccd076db04a52708f249e50f8733bce045b9d53dbc49d281d46ae4e05d9d0c2fedae66c0312fcf289f010fd0cac9c7)
(pk 8 15 0x97f367751dde58aed5796de205e74135f5bd0c02e259dd4721b89acd0cfabbd5d9f02a209f312c26567688d55e9df2c0b7116f4342d372b2767c10af227deced18e090257784497985c4c5a7d25e714753e73599b6df5ca6eea8750ac4dd0b6d075f1dc15cf3fdcd0ba13eea15ecf81af857028347648efda025db48381e6418cb59e2e8cf17de1e755c6e239312e57d3c55c3944f9d41e2d7d13a3bb4d0cd83b95ce9a6ccfa97cea7267591309b86058ee07bccfa0b389b40821b2ba0e8c82c0ba944cf662b80b3ea24f1e86060d3ea1f55221e4c94dacea8a444fb9d2e1a1f5a1acc1b3704b5987aee578fe6860b9ce7cfff56f1c33b360451b209cf344ffd4083d3e9300f13d59fd4ea915dcece73bb2599f4b277aaa185a9b751648d9226ff504f941e91c6c71f))
(pk 6 11 0x973602eaac1ab23ef751bbed84a475759b5687c5159ce089a86358e5f787c06c0b4add7b0dbaa87aeb3b217))))))
(br 112
(br 165
(pk 8 18 0x16f430ce73954af4839362b0bb61e4ed31b169e2cc8d1e8ded417252d2a042d02ff32d6ea4a1849f44968e4a18e5ad6e0d5fc08fd62079a6c4f5a471c73965f4d6393cdaf87e69d5950d8b1f54e586abdc7374f6d55b89a936032316e8dfa2a1dd26837a4fc8a8fd13e50701b7f272c053c56d0c8e835b93f80e29b7cd1615f47e604f4b5886be5ffbc52634d3ad7ecd0c5ba91e84873f6fd6aa3b38a0fd359c03c5d6c67e08c7abd36a684bdaaf7da6e8e4ff6b0bc35475f31d952fab5df6881b7cc0959d95b94c59b23396a222d6272cdb0951c5f2c135902a204d6acc7a065bacc1a9cce29e42479cb3c10259bb625f6f668600d909c51ee966f76cd7c9616493f670b3677)
(br 172
(pk 9 18 0x1c87f9bbc52b0ecd65a39b369166b225dce54b339b176325a1f32c3b59a35ebf565c69f1489c7b9aeaa9f32d43b5e72d5f5b12a3214e5a8fbd94b53bea73cc0ed9a89e54b6c5b46559a8609f624efadb87ce831ff92a2d94ac9611abb93f97a92eba1d8a7f80bdb29b61205f5a328e89bd84fbfa0cbbd8bfc1af6bbdbaf4044bfec041b7f0be832a314b6dc41d8917d9fa55bf9ba6d83f34ea1cf34eab58a152565d5e629f837b5989813f4f827fa7c1e27f306f613c455888b16267b65bfab5b865557b1327f5992f0622bdbfccf2bc5d9f0cf32fbfcc965bf9b63b63abdace2ace0c1d59566c77fd5027fe046d7043dcbf3513d644bcbe6aaf2b373808340b6c35a6e69cf8396b62195836eff0cbd6d5598987881a2bcb25cdb1c2fa7cfcabb16e7e3cfe15375cc25cade525de8d54f17b1fac5d665c989e1bb488081ca19c5d35590b6cb249f151fee625feb7b9ab289f9f0eb1227e7d47ea19e7f03b3f6ed903c183fb25ab312c9a861b9fe6aca970cc5ab738bbbfc8e92f6a7bcf9b68a3e14336cfc3f5e5eddaa1eb9feb26eacc9a897d6735f76254038157bfbec6c8d20963ab3597e5866a7bb713ffd680f1eb6a948baaccd275b54dd194abde7c7e89b)
(br 123
(pk 9 18 0x182391ec3fcdae4b0fdab6404f4d5628ccbed436da2833e916a256b9439d49fdec1565e1d43b2592584beb563b0f9dc480ffb03ac4da5a02358094b0b5e4f1e7d0fab7fac95416a51046bc7ca562e9616bfb038c45aeea8bd56515f59bd915eea91dc97daab173359496c58087c5ab17f80ec2f611d9f5369dbf47ca7d985547308b5fdeab286b874fe6d9b1e907d1acec8e656fda245072eb0f2fda2e92922c7a4b9291b2d51764c65203ca922c1e0d3c2ac3bd9adcc4bb1687a2caa29ea4b742d96b161f067b43b9d160fdb98e9f0b62c775127f0f9b36fcb107af09f3174b83c5ec328dfb09e6d7049ecab31e52acf6b3088f6b47ed7476689544545b9acacca2b3758d9ce2d692ed7c1f96617b2a966972a80c593f9b627f7d50607f063d7325fce1f16483994b6c90e1fabf166d3e8737974f6ba76dbf675c1d567)
(br 116
(br 167
(pk 8 17 0xd7f33bf606f558f6b1070f2a73f92f0d42f826a19f45565bc44f82d4fa394fa4fe945a3767e73f4b8c1e6cf893ff58b13cb2f850f5d6639aca5eb4b28b1d7de707ac83ef35a65f77dd7d2ea4ea04cfd43af8afa91d5a2bea565f439a78ad1d24bc071e2d2b328f496d70f3754fb07efafc5d41e1d9ff3871a5cea56885a6d4b27cb4acb87a71776b3e1aa8bfd7a520f62ca564b22447773cd7c5a53fb573c9f415d7cfebf9cca2f5328caa7caf3e5a36b5cdd5e8da26fabe8ff61350c550e651ceee761049596917382665f8d1751f)
(pk 8 16 0x1662f9d85ec9c2ca31f5892f5e98c9cb69f3ef5b879d25ad7328abd8dec7c5840eca2ab3055f1972be154e591fe7a19d1777f93230f0fec210e4d2e2a65a715f3aa47b6e2550de937438dedcd38e8f796aa7ef06d53ec5596cbe8da31a163d0eaf63babe944b661f776e156b81f266eb3e46d777640f7d9d7ea6b9969c7620acc8cadce3ee34fd1419cdce46b5d795987a4ed3ce72cdaeec234a87599b76e12eedce9c97bea1f5eb890e3aabecd3fe58ac1ff99ceb3f2c56bd7d0fece3722bf96ac5cfcc9b3e135f489abe9e6f35ae723599515f02ab4fd5f4bd07cefac583cd7afa912a9f418e69e865208fd2d737566234f37cb4e6d2be1db5f5bcc3d4f6ce72359bb50eecf63afc44a11261bb2d967))
(br 102
(pk 8 13 0x14f81fc4f06fe2a2729f419837f560093871f595762fe75952abb3acc92c9f57c25acb4a9f2d50dba7589b9d43375ed2eac7cd9fe4547f9455915608aa2ab2b75e6f4e83d063746ea35eed91502bf72eeb5ccd50f82ce590fe1b3487f9a9646c3f846d90ff3532cfc741169e742566f47fcb1ac367117f23e878b5c3eaf9dab5bbb45a27f2b7a50ea7beb5883d63908e8b5374cb5b81e2fa55e5b96f68789b89b55f2d3eabbd3ea1c40d5f05e32898f79afbfd89c7e560c92638c3c95f584ee2091b753f431c9735b6c766e9f8a92f57d73543363c8d25a6550cfcd9c56e4e38c7cd16e6480e9d5f1647ccfb9ad1)
(pk 9 17 0x593a0998cdd2d4eff7d3b2ba2458094a8603faf437b3740d2abdaaf375a6c83ca51657c8a3b87cddb20527c49eea2d486ab26985ad04d64547d9f517d36057cf3fde2fce06b2584993f8360402327d9ad39504c2d5d60c12a4ff7a6eaf9aac8d318d91bb07b5dececaa2f4055898da86552a4fe6d962fa9d92f05a89adcfe64535b3459c375a450d6765f459a8bb6efcb0cfefa5575add85eed9e59e59147d44da0364b2eb7e89adc77ab2366ec73d9ae5fa6d9b0d88b364514ebd7f56550a75e00f5b5ebf957e9182ad9011b2a1baff66150a60f5e6587b5c1a15f0d02b931dfd5bb2575dc91844072695566e706596d773954993f8c882bf5eb327881272fe4dc12a6d8b413cc683b23f93ad67822b5fc36b359b8c245a56553749a241ab32d589b5fcac5b5e03febe9e8b53e587fcd4781254c8bdd1376fd50d663985a92bd2d71325a907368676b3b2fad1673f))))))
(br 176
(br 106
(pk 8 16 0xe577898b31b63903da169b0b4d8dc4c1b60d577cbe463cbb6ce3836c9188dd2719f57951cbae526fdea73c462271afe1106f779b5954459cdd44fa72ea738eec968dd5cd2c96ddec3025b9a766a26592c934dc3cadeaba125a04ac9b4de79686eb2e11d3e012db9c7104fbb4fa8d1d094baaf749432ca5fb49c73714fb8f962dc94c9a1875aebbc76eb3e9f8fa20a167697da06926e90b83d726ef1da1e1816daf29d8824e30f29775363242374d3e3a3240be34dc70d1286df4ca5a15ff2ffcb2d79cb70eeccd5e5acc2ea795f5433695ec68c9f5dc5d4f2beaccfe69dac994d8679a27d0c4eced1c6209b271ba8369450cddcd2d59c7d5)
(pk 9 15 0x4f961dbad9472dcb864ea47975c81ce9239ca86651678a976ba8665133edbd47969b9d419071cdaa5c8b55e0f79e496ed2617ab1aff8eabc138aca07366daa81d46c59b9f46cacb2268e1dcdd25473a9b3b4ea3dcdd166ec79708e5cea312e8d9d26b957aef489d7cb038901d3ec240ecaed36368038f5bd25a489b1b536471dda4c3a48f0c8d76a5eaf36c1a6292c271ba9c406e8d8abcc1899ed6f6639f6dea170ff923668e8350c771066242d7a8b42d03aea87162cdac45d0c3c907b32d2bcec99b1fe0c6ccb426daaef75b271a23b9cf2b32a8416db6ba38c40399f1f34748db2aa89f5afb54bec2577a89462b303ef12d5d0ba9e205e73c8e8dc3c31a209747f33c6f2b5c84d7db6070e55d7b6b8da620df9e42116d8ff5dfaa3d906ebbd0eda8458d73cafed70b5271ba9b65d5))
(br 72
(pk 9 19 0x6d1e0c2e555fc474ab33396afeabc05e0d7f1690b7de4bc3291012587e2ebd1c3b4a095979bb462643cb41e55b65dbf89e6cdb09feccd236b7a96637f786b85d086c4fe553a27ba8426d3702e325b678be586292cdb3606d84815b9b06aa9dc27b347048167723805a6e8eb9b3c150c8e59c1b3e74a16abc6d47bfaa9b606a2d511c9c61161899744775db65b2a9d3642d3135d743b949f7537aa0b8268e170bab41b3ac184f0b96c1abbd57f963ba889609af4708adc1e4d57827b6c4e306d2eba0cd7dfd54b5821178226b54f995862d74886555981d67aad52ce058655a26cfb6a6d57ae841ef15abf8b3bf9ae31b9a8fdeed916a262b76df3ea9b60db37554cad78051c6d85c775160dbd41d41b061e1cfe1709d1c1f666e89ccb47abdd42688126c0c5d5d93a2c13de2eba1b66e722eaff2c4189a5d6e85cdb07d47e76e882652af4718d983605eb99c425931732c6e8bebaeaa7f3f)
(br 64
(pk 9 17 0x11c9813dab3e6daa9358d2ca6e6502c00b671eb0c09b626d0c986d9378e2b81786af2a02d579f42b1d36be8482ea5f6b3a3aef2aa1e086369f6d3ea2caa4fe2ef2ef6816d7b3948155bd1a7ccaa181620d793495950d1430905938338d1acbba7d4334ae68a58e15c3c223c5c943c9b6695dfd621de5a0cba7dc30b9546d43fb4d28e170953c73bbcce57a1954a86887630ae34ac15f743d867d329ee8db155d265510f542a0af5f61ab0d6a86d9d95c36f6d871b541593d863d437c69ced51ea1b9a4cac94a47239dab02daf2b9946d8ed168e1e218aea934fe6c1da96f2cae8e54340f5564c6d8c88229f34f5919f5aa0d2a3905d0d2c95364e3934894fe65abcfc26abc12aa06b0b3b0455328e89b06381aabd8205d947d069da5c8d25f0865d0d574fe6c0353f92afe553607708397fc58aed7a6e744a7f2d7b5fcab57b07cb0abf041750cca71369b9dcd72aa0cb4940c6f48d7682e1b9b065bfb5c17369b99dda4cb557e101d5d419352e9bb0957abbfca39bc34fe79618662ebfbcd99f04db45)
(pk 8 17 0x1cb9d64ba551b607409f416768f6611ecc0932a04aaa38abc7d58b5f43a21927d15e8347a182c773395970fa36c7732d71c9d405a899477339544c13059b51cca8336c05994fa75abca8cac52b3e9d41cf136c0b3a3dff09578719064ebd76d771e958ee3a399b715ae4b6736c338178a8eabc058578a8725b3aaf36cfb849bba8391b60b5909024ad849435e05ccaf2682cdb3ab3a395c111f086702d1cdb5de3950d57871e08ce975b9c4a40b47550a0e558e55eea01605af2e9546db2941ce78ab6d2fb5e05954a26dd9e344dc0b2e99d45d41b937513902c6dd988e2792d5f0db2b469d6afc215ecc0596b3ac8723a6d2b33bee09526e2fe0be29a47271f2d1c0cdba505662d9a3adc100449f475e92cdbcbbfe105cdb1583aab1b66efe460bb2a2b549fc79))))))))
(br 133
(br 166
(br 122
(pk 9 17 0x2ba9b4dcd09873394ecc23be310c8b3898e8511c74c64b7693530913a4135bf69ba5362b7c28db765319e4f35e90a76a9d7f236d8aa73c7eb499c336999e1c6dadc0cb5b8f8ec5cf634bb43d729bd9b4aec52998d6762ba41e39b58821e45e3a9b14ed0209addd19f6bcb5226d39e75094d6ff2354cea8e8587e3d5953bd6723b7d37533a9be273fa69ac29d59a573a1961416a573a8afb34bacfa609aa77a14ae75f2da6cc04b1e8595c4adc38f7cea7d4fac71ee79d2cc8bb15fa219d59e86b41381cbb1a3f7bb7c34dcd37ccde7318039778dd5ed8b0e0a269195cea2901918cb2bbfd646759fd0e7f0f1373a7bd6e862e3afa92aca684d0fbd1e59a15be3748c63433c59ada89b7d3fd984c066d3f4148191bfa2695e94bde8295b530ab9afaef8ee7e84fe748f7d49a985aa7a87ee9b43f531ea7b416a5dcea7b47b8b9efa0128ee9374627e4376858ae347f1a30f29694c533afd7350de3bd127d03a96de2436bc29e4dea2f91a4afcd7a5f577452b7b4b3b711b887439e793dbe334c74d0b74747e33ea7fdf03a693eefa680e74fb03b8e75e33e86ae7be6e86fd314ad6939dec96fbda3dcf168790e3634dd7539)
(br 112
(br 172
(pk 8 16 0xca162ceacede3f66e8cae73922e7580bfec7ea1c9eca6eac84fecbb3045c6dd0deceaeb3a733a457fc9e4892f59589d59d69ceb3399aa9865f1acd644c652559166653b794b8f256f63e236d6494ad958be90a594252b650ecce28ca57e9f7cc2cacc4cafdd0e7feb562656791c9d4e813d6367c6c5a1db8f67e99d3fadcb4e9592606e8bed6b750ce99aa994d6ebc8034e74968bfed58663f6e7f6f82f92f6fa6ae3191663e68d697c11143b701dac20d9999e50919a8326eaf5cb6f9832cad74d5cb6dd665fe83acab2c53f56ebda7e9f6a47829c9ebc8eab17c5eb98e4279b4dd5999626ed79031f)
(pk 9 17 0xf187cdd5984dbd3f5ba4686e9949afd3db369194bdf183ffabd8bc9c8a80c3e4fe7a656975059bc6a77cdeca29690e7ec79b566ae9985e2d6f42c5c665edd87dfe0a77d946f562b104cffb438e79d35e543298a7e91d5bc72caeb59985e1e3fcad68f5f7ba9cab3a19d02220ac7d8f50e264a331c813ede314ca2ade393f19c911bc2aca45c7903f8a3da1f8c082dee70bc686ea9d1672220a1cca1f4c52063d6b3534c96a1bea75df629cd0b3cd7decf89f15be7704d0f2573527b1344d39a728782599922f7cc95dd6bb7ad738eb2d6f25c5117fe3b43ed7db7073686bd78cd231738495fff22d3748b95f22e4bffc84ef1065684879a9cd7b38787de336bf686766e9f89ad7c65bcb6f14e0307dd799b74296e84bf4095bbaf4e316f87df6cc1b778a680c3e339b6d7f61684b78671e73b48c5f109b33f16994252c2876ad6bbc66952121392d6e1eeef68aac79848fc99276dab2b7a1c12fdb3a61284896f6b7c3ea534b74375f50ef1995bced6fabe1bd41cda9a1f0191725c1d25edff35e972972122afbd245d9e86ea0f86f5a116b8188feb5e96b84d0fb56603db5f6d74a6de2d9))
(pk 9 17 0x6344e1f018eb34aecaa18fc9d99c3a5411a50aff0d48d08c45b5c37d50cb45a138ade1d57c3a5437539874c75f53f87fdb8c60322e1d4fae230e99e5c15688839ca39d31d5d12b3beb283c72918cd2376a6ad78c4e42460791a7b95cd1ca3227b34d7da1808393b6b66970cafa08df71a3e3a6d1b77c670f2699d0ca8b7075bdf4dd15b34feea0f17a3a1e4f6eea1906499d47d0c11b7a576bb4e35375259d27215d4ecde303ac36f34d995a5d944c19b9d6e47865baccca4d2375a19503f91e45cde749d9ba39561c85bbd3ab20fe4aa9bf48bb4d9a7f7107556b332099590d9bc6187ae0aadd479667200bc71e73b433b091b466e74266d0cec724fed2560e74364a0f431c8ad97c60178fdceacdd75b38666373959431cb35d64feea1b6f1ac813cac5e6e66918bed6b21d78d086b3a5b87ec9199cce864c76a180c15ce36cdfc9f7d0c4c58b8bfe6e26bee3fc2b7c664ae7b73fd666e63484b63ecd3a04fb28e5cf4c19613dcfbe0a1e426e79bcd54d9eccac7)))
(br 178
(br 163
(pk 9 13 0x1fcda30722f34aacfa0c8a0dae7d45cf1e5f33bc1158f2e6df3b13cf60e0e64f8ed9fb20af319fa4f8cf90be79ec11100379c45939ec1e44127c18eada34b6cd58831d11582ed579e460bac84b6d1a45722b2b7cba6535fca66327f1507f0613fc18167c8b8ed322a67c05792d0dbfe78830f533773d2ec1c1689ac435fb9f7fe6ac3187b2c65a1e0c32ecd839170cb19b322f063194dff3e1bb7fe66dc720ca653c10cf61c1d4e0c3cc2037fe783b3d1d82768fcaf11070dea4b6d3fb3d1c434f36260e3f4e2530f221101e5ac673d86ce5f13f8fc6b3086a861f9f3cab6ac65c71fac9760c3c972959bf845e0c3c05d8aacf0fe639b5b0722e1914ae6b47e60f7f3acbf9682d6ce5f18201cf2ed982e555fe7956cdb1fe4e68320cab2e1e8b9e678b3836f5fc3c5e4ba4655831865efeaf072ccac2dd99bd660f07cbc5)
(pk 9 19 0xfc733586229d3b04ff071d86d216c0b8658e86acf3cfe4deac4fecda6315bc26c2aa06fdf61a68ed234b2bb08b2e263e36fdc1436f31462da0ea5348c4d436f18a2d9b08e59ae6fa573682b135dc6da59d3882e6550cf358a18558e48cd2654b2b8b4dec20b8af57c457dc538b68ec74e3ee770cd2aa3579308a87d4c9fcdf862298c27712d60abb3c31b3f042abb6e5ae12571ae3758bb5cf9f8382f4d589fcaee838ebb60b89fc721f2d61452a96eed8b6ed4be1f96cdf5546d338e78aa5718934dd0e69d6bb61be76632ad9b912946a5f1d98ca5934f3f0769085e1c1adddb0fe1cd1be0c3f640aacfe64f8970f9fcd149de17c1a176ea607c4bf46dacece78187b5625d095313dfe5c3d5acb7906a60e61bdb6e5aa6b37e94ace1551885617f2635b9579a987cc21e53079f838ad9e065a9cdb9551b786cfb22c94aab3c0670b9e4c7dab167ab2d184b7b42220b3d546ddb997cc0db2b2bf0ac52e30dd25a0d32d85549a2a9bf3e0f0717cb))
(br 163
(br 161
(pk 8 17 0x3a837baee0fc9fe0c75775059e6f01dc97eb1a55505393f834a0cdef428630d7bbea32a0955d4533ae1236b82a9d35a0e98c6268af15291e2c92b5d7bda7e0c5f1bd1517272d5f15bd3cd6325d648bf57520c3ccb0fc74aafd63a69c8be783304dcf15334f7a46f736d681e5b59bda6a2f5d4b6b37b06a9a722f9e35e637b59a72f4db4dc8be082d5c6f61ae7f3623fa60578fe6f2737177e2f7a6bd31e5302a9dcafec79e554f83ab0adbd410b69c55c17b917379d6e4a0ac94173958455382c1d6c6f141f72d9961e1ab2bfb1e100d45b34fe2d16a29ad410564a9f356c352e7376a9e73975a25e633d23c3f732a915da0d1157af4ab5b02e4a31a6ab24a4fee7af2dcbc1a72c91517cfc5)
(br 121
(br 123
(pk 7 15 0x7b4bbac9fdce33e02d79d828180f86fe6b2293fd98b61ecf9dae48eed590a63fa4b8db7d86be0c8e7e3c86b0f7d56cec0d98876bc1aae78941ebf91abc1c255a1e2e4155acfdbac6b5c8068e12f3f49b7da1c1e4d781b3cfc1)
(pk 9 16 0x2c506d67e68d41bd5daec08b5b47eb3ec1ceecdcdae4bb2855cd4104f3dec54e7823ccab5384a4e036be7a0caa0064e679edf2a8167c01d99b5ccab41079b70548b4aa08ab94e6dcf16b7c05ce278267e0f4333d0e270ef937a65aef4167b58aa6e3dd0e3c8c9fd2d986d6d4a73c559413f9546204cf91e0d99b55853f2cc577aa1860d06cca5ae7b50dd72e3f07e65bc52e74baf7e0c12b2ecdd633fd9542565d9ab20d646e3687fc1aeecbb3c12a738e709ecb56537f017297df3519018035706359770cc9d9f19fcff66edc6d696db38c78dff66e955438313509fa1954071e083f3d589fb2a2f85a3213f3cab838fdcf06d2615136110d2fb2d7eab3748c4b937d9245545596ffcc196acb7d8563acb32d9897af175224e45233ad625519f561b89fb39c6491bbe0b66566a3ef56b2438e99663b3228fc6b59a1dccaaf64bc59ab1ce820ba94d66e2533e5b82cb17e0c1d50ca793ee618b8ebf4172b65b981567410ad97ec5f0ff73cf17df7887838f0bc948e89d999428ca4babc1c52fd3f42db4b92f041d683f2e7f52ca67ccb6babcfbfadc7))
(br 181
(pk 8 17 0x7383ac161738f26214f027495d42f409d7bd3b3014eb9e6f651659e0d27f010344fe9a550feff7a27f75b31cf669720d843e838aed6e80fc2d9a6ee69c0ee9adc8f58824a75cf652981bb9ef4ed9811329a0f05da54628fceb72323129a7f1381fc1a75329c53ae78c6df29b3e9bdcea0a5d631891739e53fd7c2f4cebc7ea63c3b73e9816ccaa547559b14066514c3585be5e575cfbf8103dacea0d2983c6e48cf60d22e83c21394a543b0ae45283f61f808aa9d9917cfc1006368fce95fcea9c8b80a8587febb406cf917a79f83ab)
(br 111
(br 191
(pk 9 18 0x4194d060624f8fca441e78e98c4cb454378f319683f98c1b9ee46982aea218eb16fe04fbdf51d32ca4064b8622a03cf8319fec7506e469874c66e93f954b4229d6f86813ef7060bc96d2db054e5bed063c2d4e630af67cf5329f52dfb9ae78be00c672e2a2e6e123154a25ccc74344c7e1da4e3f99695625a3d22449d71ac4b7f45401bea5b5cd58854b69fb453c4caf6179965afd32cbe75f6135eb73f8f52d7e813b3f99dc65ac3da5e5921b9f7f8e0077a527a50e5afda6019f95294187893e79a0e8194d317cbd00e9845520f0358c7f611dac668317ceb43cf2e9541a35e3d4c843dec9e5c9ecded6469e0c9b86e2e0875b9097612d75bfabe0a6b6501ede0d7b9551c28941ad27dc88eac14f387146d05a7faf7f9248ad896d8c5bc96d78bbf174d427de898f4e07f9f7718f0309d9c6831e6317c13019fcbfc866138ffda131289997ee5f13c4a27ee98eff1f3f07)
(pk 8 13 0xb327f2932b074dd8233e1f9e4fe7e148a17a0474374fef66319f64bb45886e3a5a1ab3039e21e4fb376bd245c66f53f9f676d077f7b7f93f91f9ae1b8122e1b9f8383f93def06990b5e53180d7f0f117299c8b5b308a86073cb90f2f5db847e7bcfc10fc06977b0f39e0dcf2d7cf10d7f0f60a722f83e2906bfb0b054d07838fc8ac105d8dec9fc543066a2fafe21c579e6d9afea1817b09a9175fc6f5d38c06a72d1171bc917b1aebf9cd1175ffea1e27f5fcce7d963da0c7f72265b3e45cfd598cb41bc6cf9686dfe9e785b2e0b93f89fd43010aa9ec366a7be0353f851ce0a5322ebf8688bd0c17cd6b2d59b08688bd0c6f5d38c5fc0a9f8f3cec7))
(pk 6 13 0xdce716815289a86de1be7a74dcda0036f5a65a6a18113a19180db510627cccaabfa5d4deccb1c254912f54bf689bbae72a9d56bc687c1)))))
(br 172
(br 168
(pk 3 3 0x12ec2505d8db)
(br 159
(br 111
(pk 9 18 0x5b286c132f3018c5dd83f2e3c51d0d725db3292f8398a65cfb73157f0b68d11a0ae4d361bf44f245c50d25d9e21e0e3d8acbe0e718337b0b83fb9a5513fa28286b0706ba3422f6134d8a1aa19bb9e16fd95457064f1317f3aba0eb167d9e11a7696f74bf8fe3b4c7b30bd86b0746f748dc5b73059ebf8e6a18fec30fe68e69d87f7ba46ba0e57db993e3d9d11aae757eb9b3e0960ecf33caad7725fac309973ad318425863cab7cf2abe2a7a9848448d5fc64bdb2d57370730c15af832f8b9c627da2864fe8c1d5c5ce7f4034c9f08b3d77b7c501aa1bf73c4c9e2c1cfddf11721135fd83d8885838eda3472ce37eef84706b12111b3dfbbe3b96a5782879ea48c559fb708d877d839c897c5bf89eb6317027cc63f7248c3f92edd7fa62dc34eb8a26ef9cc30eadc96cf60fdb3284fe3f31b3c7435874c6506a9bb06b2a1eb77b2af6c2acaaefd00aeac1d9eca6ea863e37)
(pk 9 17 0x1cf226f748a6ab10cffc85d82037b2a61706988288ca61a4a43b3cab0653128912d187e81d62ebcf65391d4b2f615e37530b87506898856793e121760cb8287595e9e5aea1aeeca6d530bb073c7f7cc6ed83a93fb3d29c58b805d2ac93fa3671b15bf0612e3fd91c9644dec96123946a78172ae2dfcc1ced844bc3d041a4fe11fe9c86e2622e4239a1ab82862606fdcf04cc52e172bb0ec8432f8a391f6e8adb76d6fc9f0e30d74375bd9ba372a8344c9fc76a537f32ea616d8c31d35ea00d2a3e70b75fccdeec930518601a33959c1e60e69928826e8bfa9e782e42eb1c89130e414068c24f535b8ffac32b74b80d7f6faa8e73ceacaec05c6d4068686f6555fec809edc10686e2c89cfa61282b4b0d793a877d6c302f16e5bebcf233aa863708b28f95))
(br 164
(pk 9 17 0x39fb97758fa82ed9cc3eedbbc51c8c25294ed660535d8435546183466b3561ce8b82ead6e8759b353f8553a4b566316682f41019a06b10a331fcfde3101fd87cb755c10335ad67be9a97068336ba5cc77d66942541069342ec32a83317cb3f74335b8b61f67ccb4bf66370076eb2b36695a1c182dbea45765a0dfe7397639a5527f32950a9693f906ec132a3e6d815189fc8b27d4fdb6320f929cd6b01f9a917ff2922adddb760b42d04a48a5527f3fddb2a1f36d9b66ed03e4cc65237d9e5cdbe687cdb35cca6305c4113141ed906a718527c3fda1dab4cb6fcc2acb8c654db66d0c2a0b962761ac10aac582765522e8d7305705682db09ff7c14175b1159a588fd999559d195660a617d5be563f3b1341ac2e706308ccafb63b2bb3733909ac866b13286766623e171863f562b00ecdcdcf069fc09390719147f6e1c8998cedba0521d432aac87586ce0c41bb6b5fa76c7e45b373390796347e4bb0ef8df23585e62e723f6b91ba41ace95d794c76616dd9b4169)
(pk 7 12 0x7557619f52f3f8fef4b0c7c317de0bb9e4e926b9d9a03e0b86acd5b0e9966c327f7b3282e08a62ff2e79531f561db0ff67065acd3a2cf3e4b31776c9fcee0dbab70cc7667c8a3f9e57034dd4feac07ccd8d313a41acd69))))
(br 175
(br 186
(pk 7 14 0x9fd141c8db0350f049a0a02da1eb33b9c40a9c4e43f821e19a3c2d0472450687cde1c9514f5053a7fb3014ab66599d2396f93fd05a7cb1144cca0f50c9fc063d4e200ca93fbcb69750a4e44c7750e83e3)
(pk 9 22 0x16f37157cb054b7cb069f4a6c91726e335375dc8b8cd987856e6b33ee1077b72a72a1e0857edc84cf60acc55653f966d3ebddd4cf329a49df785b06b35be5b71b3590325b660d66d04fa3b8a9943f370f0dc0d608668f0441aeb2ae7a6e0b6666e0d67aca7f2c954a4b4d690727975a6a4fe0aa729669b7660b435e9cf75954240795b9e13b35372ad9d05a7cb33c55d63d27f3e8ed97c61c9bd431db431b64cb4ca0aa685b22a7f56eb0f8194fe225a0d0cd45739487dd673e5d99da3b5e5e11e5a6eacd679766ed3dbe95393cb018784a861b9b7838607875e7828f59adb1f26b5e42c24fe079dd6db0935ce545a11bdb56c359078abea55b303d1a0b968fb0f96eb7a02ded0f9955e7a82c145c0110e1053293ae4ed010bf9ec6507dcb619ead68f564ca8b8861e770c12ded89ab504c3a19966e13389945602ed094ddd9f56458ab2cb4b0cfa653bf8d2c06e789619eb6041d6ca12073d8254019487f00dbf6ab76c305b0ff621aace7972c3c11ff1acccd7302b6ef6cd9e3c5596abf8d55f617b05646450b02f5919e75451e3e154ef3cb61e2cf08179159f41309357382a7cb09b410ffbd3))
(br 181
(br 159
(pk 9 17 0x553073a928982ec51d612209baaa1e333ae0dc8c12559ed002a6374b9c42e650e5a5d414a9fab70f2bacac566473e831e80eb638cd442ff564b224eb65bd0a18b51fff4ca3f5bab2557b692b7516c2dd22c1ff1703c07839140f85bb426f6c4e5d30415b04acf685b0d7eab3d80835353be2e78f92c0fe298b8f57f531859e776fd046e8030fe71ab1325c11852eae1f299940c3d32958fddaa79f8384689928f0cb7a0b55dc96c542c0cc50e6e31fb855d9c65d299087afe5776ab314decf1f80cee1d79d9e0a655ebb4d2558c0b68a0851da722ae089dc82e41959941731872616a7da71391309672e821b507412589b1959c4b77fc27e8468903e97092688232cbbe6343837574cf2cad4dd65359091ba555eaeb3299358531fd0e657b137f0a0c9b5063fa1cd78b9ea42f2a7f218280217235fab25526c5018019c82bea83c205c2472f2c153fd042b8337)
(pk 8 17 0x3719f83acc9fdeebd22b04c13a9095dee5c83eb3cf229095def83f96acdb4c0f9493f80b8f93fa9d9b3730bfa9739095d6785f52722f410035547ee48b934156f04b74198c8a5997a5bad9160d4c7c20edfb46d8f5fa8be78141bdfbdaf3965b6450f0620d54ac4186bea03a0e121c0d091b66ed94fe1f9b80d0f87a507c3c48cfa087c9be0f33be2808dedcf56476e05ba6faab7de4bcf50707078ffdc5402e7b6bdc433b8033180da09bcaccb7a141c88784bca26a8215da9fd5e6e533a84e1f755e542c0d379ba4615c42f2bbbf54beabb87ef5c441091dc29141e8fba8551fa79e532b9d45ea99cb49e748f8fc5b87c2a9a91df3f073dc53ed5988675c23a56e0d4fe1baa48be7d07cb69))
(pk 9 17 0x18e1773865706799ded9c52b19f8454e522808fcae46a0b0da408b8a4b13bb9cb9e76a1c8da08c3438addd411c8c33962a838705f4cf3f69bfc2bcf27f2bb4a2e0ed0296c559bef53166263aa995025515b73ca3359a41d4c41613adb80bd24a148b4166be958db38fb8258131bef1f9acaee7431b630e29c4ca27f6902a9eca0d848a4fefb6618c170a0c9fdce1f5833685628e543668dba087fe191bb4e4141fac19f53e2a878337314a089aaa86369501e6d0789e6e79548dba037751f95e861e94c6e3fcf1c8faa630ef45bc2fb4ea7382547c338c5f0a86a1327955c88fa6e2607dc9858f79e4621c1d37097fe41f1efae0db89928632b8f7ba1e6bebcd3722e57c39c7da25a0d4d838e46dc72a62a9bf3e7194a68323011f0b683cf27f45d371bab0712a5dd8a5671cf588fb0a82235059e1c99ea09098b82fae7845ee797b8aa0dddb4efe3)))))))
(br 124
(br 163
(br 155
(pk 9 16 0x23302d4c6c00ccae4ddcf6f834ba2189821f582a0adf135e5eb3773c06856f864554f3c0766046bc4e0dbd0a4380e9d0402cf0089cdb580436024c8c4b6e806a4402f71f92dac8dd682039a77648ba0ebd056f67f3c0280baac5f943d0698110d378ca33dadaf6f853609b93b58ccda985a08bfcd587d559f54a3f045b41d73fbdd152f20ab227dff9e03f304b6cda5504cb259156618966caee46563d5e4cbafff235f642faf23f3c39ece780b9e3a5d59a1e82b619ac415f8b8e9140a4519a1e826bd169a8c43613e9aa82f4de487067af4d51694cb673f9a704a9c962f29dffccdfbea89cda0343acd4c15e9cdaa635e06336f875132bc2bf2ac1ea503dd57ea9d0427a792d9fde651cd73562ed3d413cf37466769947357b6695bec8afaf427d887a4bcb35f8b3ab3e590dfceaf3c58ac22fd4588d7ba2a4beb504ea64564c51353cca4a7f98ea9fb6857bdd7f8e8780e5d5dcb32b3280e5d3f02792d99bacf152b7500add2b3a50e2a7e75003a52eb9dd6e52b056f0950e15d66e9dd591becccb9faa24f6f3746f636ccea2cffdcc7a159f8a9cdd1)
(br 106
(pk 9 17 0x4b330683fdf1714e48bd28bed02dbcea2404ebfceff23d5069ba7501d3f9e03cbdbb9fc33fb4fdaa9cea0302c36da5e7e6e8de279e75a23b4fc0737b319e9c7408a9f46bad674c263aab37804f12df4ceb9fccff7b84b0b885af4a0edac788349a3b6614df54595e6db178f3fb459dde132b57d4fbdfb457ceeaec332e898166d81065a1e6aac376a919be06906f18eac409e1a25f0d13e703beadaa1664cdb7384811034d3553e8d092353c02a7fac9e51381b3579eb63541b4f848c8e73ba85d3f795304627e9bdd5c6bca6a7bd3eace480f2deabb901b7a240777f31ceed6b7de2091bc61db33549c1f66e7bc827c3b73eb1279af5ab13709fb3bbe8c7254725af233069d80b99ba75cf147acdb03ca4b469f93b010973e24438c669e517c048d53046ef8e12c4dce2276bc975d55b544704fea8f20d0eba80a6e09f1bf4639bdf56a8bbfea3aea5367b929b9d4de9d3c40d67c051cec2e68f2958d2eeac9e0dd3337ea879d51d371bd99aa9b81ee79d2df3f354bb16ff4dc079d1ca29bbdc964d0680a3c9f4f9b)
(br 92
(pk 9 15 0x29b2f50f719f96f88e477199807f13c3772445c8a303785abe837e6988308a16131cbd25d1cfcd1882b9e54f11a08014bdab917a4227504bb108efa5cea7242ae37e4ddde2e59e1226971e4525dee9bc2e9f33c06227d98522b7c9605c96311f8dd768f2dfcf022c43e9815351f92c434e9b917a08df12007d2874a268bcf299d0eacc598fe27c4d596eb231d1b8fc87f25846ef8322cf35351963a04f8732c765f23a658a0dbc5be45b30f52588adf2599637bbc65d3f0b8eb60522e6f3aa1ddac5029d4258b661d5ce24a7c2e6f14fbad9b3f7c22f3d4f886a09d537457b91713745de51fbdc0cadc6838c4b11fc5d7c3dc4f1e5be3c098a13808522b7d8a66e73dc04ba8b0a753d421f393b16d070278fe42b164f36add89776c584f2d917314b6a7662306e45d37b316687099aa994c4f5f8b22f9f642d8159e17c7a742c8bbde8229ab314af050b27e11aac3f22d9efe698dc135cfff23afbebe9719ec5dfc8860ac505d732e7e4435c7350be3d38234c5d3ab0eb2e1759fb845c57de976fa2e6fcb)
(br 183
(pk 9 17 0x508b3775b3678473b228de78ed986c8ae68e46c27510f1577ea80fe4f7d51541b3076cdcccf59974dc5af43ef5ea292f59b39bf963571402fd768e81932462cfc746dfa8e37b336cbbd20e6f3b1920dbb30ee7a288ae6cfc72bcd54b974fd37e78b6033961bfbc6341e72f23f53019d8eea1c75bf1c72c7cfe14456fde7ef1cef3f8bcdef407f8b1d1b6a0a6e8a33dbe0a9a8eb65bbab63a36e38d8dd58754533e7e46dab43aef0ea7a19679b1c05583f56c5530167c6f54a126791c438e85a8db25e79d8f35e592ca7bb049b7415633cee1cc8e2de8b613c9ba4d3ad3dd824db3babbdd86a659bfe592894cb23196376ea98245625b3ba36ff4b11b65b9ba28085cb7fdd299963721777adc7b31634137974dd05c6d87e137df271ea14273f3f2bcbaaec77a851bbaa4a6d8150e36cdd1f5df2ebaf9766096ea3acff3c9754248767f960f5ba5cd997495d6126de28a7b146dbb0d44b1b62e4db57f29d627a29eec96eb088edf9bbd59b6b06f4386d84ab369404fea28d80a5dbe138aff3abd7b78db1d6d7879bcceae78e702be20ca5cdbe70f11aeb7ba37df7bab3cb5dc5b055debc8db99db6aac8e760a059b62682e9)
(br 78
(pk 8 15 0x8a7e04fa4963a5b1e91408bbdd40727892ddbee2cddb982bd162c9796d7ab267e3ea80c05a8ed98051daa95723b7b96c7bd6d875efaf2d8133e3a02e71fb42f22611452bc2f31f3e27804063ae77a7a81d62fb2d4e3ad80dcc6c6eac3eb66d5505d88ab91d37d155f0575fc5fe72f3c57d9f1b9b10e2d7be58370e159cb08dc8ac4f3dabd6c24d239beb95e8b31667e39f80c791db1d73fa02709b6fbb5ee3a8e06cc67c3bbec6b9c71583c80e1bd98506ecf56826d9af094b9fdd98b899966d3f2d86d6bd64fc49ef49fff8e8f4979b33d0e56a7c658ed9b563d1)
(pk 9 15 0x1214ea09ed79d1980c96a62553d62a7f9a71f809f49f9398b87f4c76886d9ba36af54d38fc6afc62c45b74754c06769d7f6cc3a4ecf4b8cc9a0353a0a28226bc9a9bf494b6df07562fb95ebd77857af5debd532316607257695ef8512c8d7b4fbb0b3090b411ba871376e79b604eb375aa0917ccf3ab934facc010a5173a606acfa717c274f866df12e984b7275a7c4f567a6ef0f49f9aac9ab6378e23a822f8f36ef3d287027fcef52e303fba9a2d63be0bbc527cf5b41c664e93d5bb057b6af291658af77f2a093b5e6ee7c42c77dd9e4eef5405dba1256871354f9b72c56bc06cc67e385675deac699101de90b410a0d992b7754db16637678a7dd4adb4be2a9a70ebfe064fcd5d5cd3a2fdfcb2c4ea67daf3d44a37ffd0b796564b25a609e317b17fb69f853f6226756d532f427ffc7097efe5cc43023559944f37852e497ac5fa5c8b6dcf3e6a9e89b))))))
(br 166
(br 155
(br 187
(pk 8 16 0x7361844cf1f8f26c2f5dc0586afd11673548a6e5b0193bf4f42acd46354dd7686f0dfbaeb30cd13f22e537445f6b54c6e784fd3684fbb93308ab543f59d04e91cea08ceaacd4dfb9e00e7536a9de2e0339c12937e9fb5eb73dcf6483d6441af30434ea09b5a5863b20e8fef0c3375292dc97eeb95783d49e4882ea87aae464228715c31cafd5decc987573e7ac45472805eba26ed3d5fb668dbc39dd212fe494797299fd9afdb372586754604d1d7c956223b33a6e8df8c01d735beea3a8962459e2308c9dd57586bdf885ddd495759f4dbc325dd720869e7f0aeb7cfd211d13619e327589ea8eccbd1fee5050f6fef10daea8b23138ca2eccfc324631cfd565)
(pk 8 14 0x984c65ab67fad79277f9964d8ab3328bca745b3eaf54265345b2a6a6580a1e9ceb78f41e42619bcfd4a11b693bf59fc7de659187af5b4e87f2661678bafd23756522c9c1ea8ce88b5d1d230e86f3d47fa6ca65dbd5e530193863f77bae6059b4035eb99a49dfe964c26abc356b89633f8f546d756131c9d5ee391261eac6689d9b19c9f1caccaef4ed047e9c9f7baf35cd383cd149f62e972c52b69161eff734b19f0f1e94ba4fbbffa2db5cc3aea9753b2805f0f1bbb5b9827d892c39a0ac7aee141edf62cfafa6e2ee351b9fc79ea9ce9b))
(br 113
(pk 8 18 0x71a7d9f02c415dce77b87e9c58af72d4fc49f217eb9bbf184305e95fbc4fc7abadcdd8ed3f4c6ee285defdadb62d77d9400fbe47770cdd52b9d0fdee630fe9f760583f650cd2bdf7b9d628e4add71a1c8dd8e87277c0e46fd01b2f8cda9195d3f1ecc961d39c25764b3f2dea8e74d41e2c63b4af6d566859aa13ddab33afd62bb0f8e0558d1874a332b788c59af3ab4f8d535ae332b9236511acdaf8aeedf3c0908ff7f25eef89bceab3943d34d665359c7123d5b9c69fabc668c5a9d7310c7a6d047f4efa36ba9f3a9eac03f6f1df376c4358836e3d19a989fc90b1715cd7687c443ff36c5cef4dbef8cd85d28c534a19d992c4f8c298164271b7df39c2576a16a68cafbe3d29f66ec19c6ed1a163ddf599d19c68c7390e9acc4d3f41)
(br 106
(pk 8 15 0x49f8ac7a4ededf3ac3fd53746dc70fcdedf03f63c36a816e27b83de683a3c356036f8db04d70fef6a9b7663930ec8c225d7ba3ab751d412eb119d299b561927577234ea5ea4c6d9e86efde756a974090f3b6dbec8325da75e6368e269d3e6db7a4d68f139e233374063a130cc725fbb4d5e11812321c66d3fa6ac3c957a3bbd562474f846b20b2b1ce248ced78d7bcc3c9b69b788e248e75a7dda2f54bbb5a5ba4d07588bd423d5e94ddb246a74f9383dd5eaede3b20e36ea98eaaf69d5cf0ed761aaeebdf1856ec25644e9f177da89aaf38b49be3c6e51076a755de6f177b94a7bb0d9b67e3c88d53c6d9da4c6dba1bce8d8635d078a3db877abb63ef93cd66e07ede21e5876d8cc65bc06df03643ffbe038ecdb3)
(br 85
(br 197
(pk 8 14 0x679746dc95de260eb7a5879c675192fbd25059b4d58ea13bb2375e7ac875c3678ea56218999bab1c597babdcb5752d8acdf9e7e66d3354de4b33cea8cafc617362574b0824b67977b931ed070f284afcd01dfe5f346dbc6e4b94db2986021f4887aa073f2b057bba86a91bb4ee8f2e72b3fcfc50dec31b6a089ab09fdcb6314b6439aaf23148dd442d8aec4d58db3fd5314b9379f882bc898cf3e9f)
(pk 9 15 0x6298dd8de56c3a67e3a5c9bd38df3755a1c871895b0b7f5638d53afd2b820a9f593f7eb89fa2344134b29b262f5084c5f10c7fd9f4b3e711040e23df3f7b8fdf8886537111a6f36ac1d598e007bdf19a4fd77a980b1ce536caea37403bd27e474469b2bbd38b9ca7498fba24f82f648b173f237fa4fc7e7f43addad549e076f9f8fcfe8bf9f88bdf7496df1d12c77e22633eff3f25e0332b8f5e1d8bd63713f27165dbf5d7e58c5f4a4887931737bcb04b4fd91b6124b6e9b9ae78ea6e9c91dd37e80ce3c2cf5275336ac56c689ce39f4f9654c6ffeac91e79b51e9fd530195e053f9560ea32db92c26eaceab4d04614d5ee92da456d53ab0d3e535e4858c6195c75743a630c9744fdd523aa6e839c62ef54fde5e799e231d132e9bad341b211a12208179f994ea357e2753f682f4850caf898d283fd9575ca56eade62a981973fbab118a2f54acdd4a3a374ebe9cf375f))
(br 78
(br 190
(pk 8 17 0x877881db6dee168389c6a0e7ea455f5cd7505f67a9125e19e7eeccb1d36a91b23a9be17dfe4fdc4717f803ee7f09157c9794c97fe4fcdfc442711f87103b6da5ef70bc89fbe17c1e95ba1d41f7dd9c4fcabfddd43acd8cfbfc4f37acbb5b92f389f8ee7862fbe1df72cff5d74fb7dda12e6b26978d664ce253e7159885e1b7d9eeb599d0ef8d599e079b3df2e5be6fe1accdb371e6a7f90192f16f66018d5e697b78281d843aa6bc83bbc5c46c1410a9ef17fd93892f7befae6ba81fd901bb25e3b363a0d5cdc73f5e0d9c4c50bd462eead0719deaafb30387a714bd1e21b07943abb8fc651b6266ecd5780d8bfe718ecd)
(pk 8 15 0x1d71d644d4335b5f1befb2279c6cc6abaddb9a5dcf9e1ee9b9d5757a330cea468f45b02d16d7a6e20d9b3ccdb31eb992ced648d5de6c943e3ceaccf6f985c8cdced66d9f8c5646cf17b37b3a7c987a0f57a8c4669d9db32585ebfcfc2f80ecc1b872b75bd39f8a1b1d6ab7d9e30d1cabdf1324fc79b3a7cdb029eecf1b7665d37aef3ac6fbb13cf2eaef3785deef3e6d64da98f5772d88cefc63af713c0e7106a61aee3d78f14963b75b3e3d250ef3e3dc5039ee9cde31d01c73573cf5bd19e1359e3cc03a988e3ca9073ad63dd3ac536ffc425b6f13a90b67c71778f4fd2ee666d30ea8b0a1ca03ae959dd616f07fd79e6eaf65))
(pk 9 16 0x39ebcb63f9138fe6a29b5e728db657961ea9d3eb333401541e6aa665ba8cd7199ac75787e0a283a17eb988486bbc53edaf184cb3f8a7948763424eaabc8684eb09e1accb8daaabcea4356bbf7f215e9f7ba691d43ab2937247590b7d955acce8e493628492a1d9eb37ef8d77cd405b97fb3ecd8e6fe4cd05c63e68525f9e976343f1bf3c57fa3d25bc79e7ed98f9a13d98f59b72abc36c8600b1f7d5b672a838861baa0e1e539fc438f12ef61acc21ab97dd66a1baa7c97bf90856f1cec36cc5cca9e6a0c7729d1dbecd195fe32d32b875cf767e4d4c659b346f5cb7c861913fccd70bc964bcc68f5fb4f31de37a37f203b0fe26e8ccdb6cd238f1c72b9d9f8adb651eef12187a768e7e8f595d499b03b21ea95cb6f7354bb8e99a43b108846d2bb92c07b8f7c0658ae30fd26477199e785336bbc8c488f5571b7c50753230236976dd1b6a7ee3cf14ffeae34f8b9f9aeb335be6e8dd259ea9ab025f11b67e497f41e9b79665b7474bd31a38fc6c360347537e6b36cc28f7764b091234f9a1e4bb8e8165f232f9a870910244dd8ebdef283c9180f4f841c7a4743c8507a46ec76f28f7d57e95d3ea0eeb41))))))
(br 172
(br 159
(br 116
(pk 8 15 0x5056e3902643572d9ba8d0ca46645439cda6654acca4c720dde48168c4cd3412da58b38315065ceb1193ac18e5ceedfbc5b19b9cabb461e2cca930edcc72117c43caccb2e78df6121a991730fa4541542ce3131daac3713156d5702c77ce66a8d66651376741d70d0e1b6ed92c92faf484fc437a59443d937d86219d1c9219ba65262a2b1573899173773d6cf4814c43c6e90c541da9e7d26eefba96e2a4d5c8f11cf24304fa6a5775b71c8a8233759c62b65c5ccaa69415374fc1f8dc746f51b0ca7e194fd4d28ee17e7bbd7)
(pk 9 17 0x1243dde3153e03f0176e7ae6cc433253e4ab30db701b434112cf53e43d9c1827df1094fc8636aca3ae4b5d4d0b1290fc65f048432da3e70af4f8ca4316ecaa60d97c6e3ba4b11ace9fed39166cc7219e12c5d743a820d19ace0c21b1485d3e7226edba738d82ebbc0d619333c17465de057adc4f265941804e8def80ecd5cb333d666e8eab2b32ce6b3e699ebbce49c872498f29d6cc08a7c8c34ea1bb735be3fb3507ed09579724e4dd1be3f67f686e07f9ea6b6b8da6cd92eca94fadd4c859d67c0286a32e5bf6ea7cdd050dd7157606a8237c35413624ca35c1a2a2780fc27df122eba9e1b9e74a7880a450d1532dcd93c4c465dc9626246bef828df450e5060a9496248c4c12a7adc4d8a45f3d6cb12296c0438c2c54b6b7132303716ee53c4db54cbc9fbae460a5b9d25b15b10877c54b66e8354faef83132bddf39664642115309f1e522e218e58607f3adcd22ab9d1841a3c8a8cfb9a45751c923b33934c5b86acf14795d806bb08a3a1a75476e6ea82a78489a5f6825831245c856626533a652dd79374852c74eafd097c9366d85842746cdded88bd99955c2df930b03519c9b32ddaecf8461362a44af36d332bb1bab))
(br 167
(br 106
(pk 8 14 0x36ccd15d5aef6a8adaa0ed586b549bae4699a15868cc480b869bac3092bbde7948404ec1377ab6a99b0be48841abbd9e35ffc2af13c04cd5e9f29ecf3748d619c955ec31dd569b204be1ad569d71cef797ceaff12eccda60ad27e19b613012838749e59f5de09efa8db1b9a77d5cbcb3d620f126b8df76f8cb9203ccbf3509f4e754f10eb9225f3b9f278cc33e5f26d2ec0fe4874077c7ecdb3)
(br 183
(pk 7 13 0x8708559bbfabbc6fddf660dd10c973faa66984ea45d5b3ccdfd25185ee756668dd3375715debb9876ac5041abbd665776e7be3b3592fd9a1cad9a244b30d7a88384d6ca34cf2b09c58f110b37d0ee7c2fb9ae72f86fd0586ac5712b37175cb309b7a9a92acc2714cf282c304d9cbe8f18592dac1229eb24b4153ed546bac0953f4126bad9ffa67e2ba4db)
(br 190
(pk 9 16 0x7ebcde87c710709c30dcdf6aeb827bef7f96a81731b549f5ced92c376b5bde9d621bf484dd3f68259bad6e648582e4b1bb718796b9a9b60d1b5db62bf40965bbc1e6b2b177f3aa6e98d26bb633375faa09b607aab6ab170caacb7504dbcf992dc37986db9abd374a098abbccaacdd1066a022d56e432ef9a8bd3abb9fcef864ccbb81aa7d779bb35451ba2610b59bb669df05566f82941dd66dcd466016a45edab671b54d2b308aacedbf584db9a9664b274117d5c0eb0ecc9b14b310d414395bad4c561448ca122b43994266a0db0b8ed8be1d4ed556e2e4d096b2f35cb6c37017f93d70266dd9a1c7f92d86caee4b97d7a27b107199d204f36c2fb8be7cdf198b343ff8cce2e93c651bb55578beae19861d9a9bad0e9e224fef8dfb3439586b5514c98a573749c32a1cddafe444243f15cc81d13549f566ebf35e90a258fc3721f93ee5b6166148a97ee4e905e6a190155ed505c99b6d6cd)
(pk 8 17 0x177c382ea7c03875372295cd32fd9875b36bb3e17dcdbac302ff245889f3171d3a94fef99fb8dd9be2d07df1683b0dcd0a279155d58abccd4c142bf259f7ea9ab09adf573b22b3f66cd004474ed5acf930b590351db3669303cd98abf0ced58572344fb3faa1acec76cdaacd653d25ddfec2f38b92c759a30ab915d6cd258e908be1e443b9a10e7f9f02cae2be1782be166bd22faf521c2b62a5e1a83ccdb0283d9cbe3b015dd9ab06bbba16b27645b366930d17a99466a7c61b28358a05785a587357a9bf6cc5f92651d6bb87fd0722ea61a65c576ac7630bc9d948632d5946f98f2d57a10c9b144143bb3fd5159d9add6c30779e27d65743b55940f39f2ba6ed5c536c12ce899943ad9498db06a98dd59ab8acdd7b7))))
(br 190
(pk 0 0 0x0)
(br 165
(pk 7 13 0x21daadc72053706be21bb545b82795f92663fedcae16edc060c28e404f6b237d4b739a84edaca16b703becd1ccdb3747239c18c83473cebc8b31727e07b336c3f92d641afac1b371426232ef59857a161d5dc973507880ca0e37572a04c5b95eedf309aba5a3598268d6677569f)
(pk 9 20 0xd065ce33375c074c6d846b3cf6f1620e5eadd9c6b3df019db610907fb35711bb79f5308dfaedacd791b6ad9b061db5698575301ab057bc567be037d5d85741d9834b645669d1be0337443774f9c80b9d50b73618db1beda85b636dd9641afa8ab1817917ff6f8b6e24d406337de634566ac6cdce5986513f980c2f56396a0d858b676e6728a31ac4b64516eaf6fb896e5b91776bc845056fbebf791766c1ab3a3b1d82e323912d7195c15643436ecceb078a5b8242e3a45c0e89e4541c2c7f66358ee0dcdbaabcca0e4c2c348358bac04b7a084f9175b3a07aa30dcc6d71fdb96706eccaada4390985c62799b7c2f9b55ca806899c42bf991776d184a5ab0370b23713c83df3a55c75cee654db02598a17ae0383611b6122612d19f798d0bd7090d16e3f09df063bee495868dbb306424eaad640ffbe1e476cca86f8f29c47aa375b141201cdfed38a362868579caa78ed99cbba7e6ef7)))))
(br 186
(pk 8 14 0x6f9153500363069d404a8e2cd6d46d89908396689eabc080ecc161e1af1e9a8db5908d1e04f0be1a66a31b62db4f218c712ce82631e14569e14ddb455e49ce269b31590966b21ede71abe2c505668a6f20d57b8aca2fe588b0dc8a33282024b46ab1b622ea88b22e76d0b59af291422c5917c20be3304515d2aebe1a1145f1d40c5dac28911b7355881a4d2cc259af4856349a75a08be9c78b361fd407ea76cb57de17c9a0d4e1e0106ef8b32534b0c99162cfea043c1a7625bca9b1bf7a15f562db2cd41c22cd58abb13ca09be724d55f1513106cd3b6e2ee457a274f3bb3fa80c0686efbc062be0cca59886a09ca2fe3)
(br 181
(pk 8 18 0xac6f6680b7cf75ae0df1a0cda3d01b67e586e504e29a8098e6e53ebc828029eaf55612b3a08a81165fdf2bb313364dcf88a86e6f9586f4fb36b8984edecb7aea78cd20e4366e0bdb334549a36c4dda1bbc7c900aed22808db56262a1d738e9f099bb3c374678c6f959bb733ebe049b0dc659fd639654b0d9b4060ea4fd8b5ca0bbbda6510cea16d5b7c281f1bdde5d32ccbcacf3c104eaca1acdecd57d4fd99b3687556b31b0dd1700fbceb90d4d6663358a83c5799b7dde3d5)
(br 146
(pk 8 16 0x1ca3b15e84ee696f2d59f42b9b91702cfa027974e19584994de97e302c0932c49ba2d15fe7d22e6f4e05e859c4774edb2719b80816aed38827cbf194f7d06afa09e3c09c5e5a0c370fad3e0d6f370b7a065adb797c9f2d85b7e37f917a629e8b22fe5bc67dd505b722279bc5b96fda93cc962ed2a2339fa8106f0d7d4549b666e0bb307a16a62176236c3c971645c6a817620f57d1502c09177ffd46f017451efa966122a0d533113591e35bba27822de8f7d56ed5f2dcd3874acec41a4d6122cdcd81189e39aad2c434c2290d66a66c0b2d824416a94c07e179149ea9b259b538026f507c9f0b663903167060d1188c2db564d611b4b2cc173182e6f41)
(pk 9 15 0x9ef5ee272cfa4070c4faa6c09b6426978655073708a9655e13328a0ef85bd114456fe11bfd68d2e6ebb8717d59e96a6bbf8c1146e8b9f49f549a0552e6ed504c082cdb0f5b30c37bea13371b67a5a98abcea036780d3ec30589c8ad78d5bf86336111cdc329eefa6cda5e531beb370dd2d4d5812b28f4de18166d85e58dd4144c96a0985efbc3efd432bef17c7ca4f8645412ffd6d074a3726136525bec58267e55792be9a44b651b7ee6c136305eaf30248b4c3f99683388635bd7d0671229fc829e6457ea6f0bed7d52cce5b5c1779047aa720d532ddc7983d59abdcc2ad7360459a8f41ebc278aba8d78fed98b8526b0c0db359bd17a630788ab38c8ab21ae74c231046deb8e5cc5567aa9caf96ca784b5cc5ddb59bd2f24d57959d7598e755171bc7228a634bacd5e55e2aea2b55e5995b5f0c59ac8f70a5cdeeb7a05cdfcb)))))))
(br 121
(br 163
(br 106
(br 172
(br 166
(pk 7 12 0x735a6507e27c1e26ccb1e973a83f59582f6f3e95889a6eac4bcdfb0d84f0192f399ccdb7917d66adfe6e9727f938be6fd98c789ccf633ef63457a6e30ba58d7d5376309e4c14cf134dd9edff4bef1336a6fed4359ab2ca5598e967fe4b73df271ed4facd2b9dd61409ffe4e39a77facbb4c96fdc8ad4fa86e9cf3735)
(pk 9 16 0x9bd8857664d25bcbd8168326e3703f5f366af783be32cb360b583702f6a6d4cacf27f93ac4dd4b86e3c297f53e5c9d219ff5d0e05930f1d6a7d2d58ad67827e2e45a5793418a1a7522f6ac9a0ed9a917b1ed3abc165e784a830d5966d0cbb3bc83f1145bb6e448d50cff28365a6e1e2df1f8aa67fb17c76b9c27b2c7f7f4a12a6ef6cbb3567fac8dc55439ba1068b2bfd2878361459548d43b5d292d5819c187a83a6a557a686b32c958970afd543ffa788283fff4592cf7664f3fd164b5935b546eca6c01fa53726fec67b7fd21e4da1fdfd37023fe43567b7fdab6a84a9baeef6cbb3c1cf9edbe3f50c5fdbf793580ff62fa8625c79ce57ea9ed7719f0a26fe6d4f83306fb42fb1fb7ce79a1ab4a6a98c057b194a41a1dceb4dd356866c67dac33f9e977438fb433f9dd32fb5bf2ffb0553eaf3c4e05bfc06f71689a8af6797d4f3538dd2afb8be1dd5eb93da6e934c9a7c074cb332afb7bab5dd840b376fe16dfc1708b9d8d25d526028c8f0e30c86d0a73c5623d2774d616a5b05cf6fab6a90eb7de0f3))
(pk 9 15 0x319d82f69f9f51fea81639ce70decc9765134a016d5e713a18aff39cfaa4b13a7f3c6d2a9af53e555fc99665b1964e6dcf3f01e51e55b9c159c9091b9dbd7bd9850c7af06675f3f82d427d1766e604d33a1ac9575e5b016dfd4b65903d7d98dc019d20b9775ebf875a1f5e5b6335e5b6f8dd34037037d4cc275e5b75b593058105ea9e66e51015ffea3180fbb7c6b975efdd3450e8bad5f2ae78637afd2d750cba7eb30dda2178892d73a9f4d14fbb52bacb4ac93dda6e96e7accfc7f9fb98efea5c85f26a4f4bbef7395f1fbef634e67bb44e3fe72ba37a1445878565a92f09e732afb8ff28b4eb1510c8d7c174ee68bfa8e6ed4a63527d9fbb1c788fc67c28984f25e3318d17efb6c31afe1c63119af962d7bcd5e8fdfe45f18dec3dafafa2c2f4cd692dfd38e61e57a72c9f374244da8b17c5077b45d7e8e7ea9b0cff696749744e8b01730a5fd8d12ee70be74e782a7d5046814d92fa5247ac0a05fb6f891ed389c0d3733cfc25b686d1109f5cdf5a8b50a46ab025ffda0eb1e4e7e9a856f8f20581e4e9382765f69f841ebf6aeb278b9e4160537b3c1))
(br 99
(br 122
(pk 9 17 0x17a13e2e66467a92e78bd1e6592c06e6ac24029abcb513741e7e0cc0c13c06c13ae77a3f1eac8c1e4dd3d2e73f062be2e12224f8278053a89980f7b9ed606ef88f199b27c73bf60d3b7f3c25342a1c35ac935be0796b5614c2560e33946432cff9e21bd99e12c1cb265bdafe2ff83e78f2c52f97c59b08f090ab637c17ef1ee158d6b12fb98acc6145f591e21917a31c9a883031f8037b4bc156c65acd1b30a44f0a8c39cd1cb60081dbeb30645c0326a0c742f56506068f5b7cdbf7f51cf0585e7fe601d824e3c7bf30357fb5e631b60e4f826e8f6b0a18d74829373826d63c8bd1228310ffbc3f3f7917520a79ada398c0718f38281ea33e68a6d086d760e0a3318fde45c9845528e37c21cee5964f8af0f4ea245c32f9a0de97484cd63d76c3722f7f0e90f038c8edfba331b4187d9051304d279f927f3375ac8ba9cfd5)
(br 116
(pk 9 17 0x36b306cda6382271b09c6a658e9b4c636d7e0b598a7336ca39fb9143d82265b06b15fcf1b8398226650942579a32e5977070268c6c27daf079acc36e72360f96162ce60ea0f99b5af245d6033afa28f4cbcc9917027cc962c8be0e18d9e10c11ecb0ea2e3f50c03bdded82fabbd48a321b0cdf50ccdbddad83898944d942832e74a028cc3c86e727879c71356f1a1915d6609cb1e898f22e2ca0c3d16eb32e7460fc8babfce4d4a19ba8b988ed92d64fd838535f2cdfd173324405e7328a1c5989350cb6d2e1b86affbfacc5928d9fac81676a0d1b0bc35ac8f10ecb6e2f7f21b59252291f41d4991cf1d838c48eb2f742666a70846b60e326362572236b2c2f2382fb60560e25c11b136b062bfcb88fe2caf3799cc1245166bcec6f6330e5abfce1e7a4dd041fda7022c91afff97e2e8bb07d79ce1e45097b76414273f2288e7962c197b73c1611d6f8b9a5f062c1548310e339465f5bc97add19a2fe5e79be29cf049fef9a91d2cf197b0a93ea198f9a99ac718c8f10a4bcde2679117f7516b2f79e10c65ec311343b5ac894279eca3cdd1)
(pk 9 17 0xf51ca407657e897814e7c55bb37961280a382d988e01d2221ae61c960502c757ed43c1511afeb5cb5ced934cb322256ba19f50dc950bb30e61c64ddb22999ace7ed7f19e7ad2c1e5cd45a8372edd0a26fad64dd364fd9919f8651e5e97b3ac047cd375fa4d3d8c9440c972b32b8bec9f1fa7a8f4644dd4b87a837a538e9b545ac1ee6016fe5d6de2e657afed99de8500f6538bfb3745f45ac9eccab22783916b2c2f3ba3a6513bf8b352bf97252b2bf91a9e2bd41acdfe6ea86536453d63c8ca1ae35997f1963ae63c8b8b99a80917186cdfb7f7367997cdd1596645e868d922b61ec2d5489396cc62fac845ee4b93a5edcffe16d9e56497a70d73caf6a66b4638028e9406392257cf2dfc987eb8babf7f7d4e580ec91ce5af47ab2031664882983bda3af91742d6c739ce143598e48bac8b930250cc60341917b3af12d105862b21b2d88bccd616d663cd7d2196e323d142db4650511747c10956c086c14628306d2f228b7eef38b6d782e09f86db7ac1ad6f041b72928fa9f5d93e97928a583244fc79065c9125e1efaad81b3c5cf)))
(br 134
(br 115
(pk 8 16 0x31a0a52de8c96cbb84bba4f2ccaa65ef3c283d6436ab290302ef66393c2508ab290c2cffd758f367f213ab0512e64437f82e112e433242e02e7803cffd5c8482f2fb1a462182cbfb31a01948fe65c264a1e7fcaaf333c3cb075a0e2c9ea67a71cfe290455c9eb71c6b08acbac04a758ae584074a6c01d549a4600e6cba3d4af0e0f8a023f30fbd01d2bff3f0b1a3ad293d5)
(pk 9 19 0x5978e23cb9311c972ed7b0e0e3074b1316516272e5b8e17026faae37384b7ce8116c3c6d9f01a960e679ea4a65b91319480955c97b8c9725ef410a7e04f6581f80b0e0990ea57e9facf9cecf8f2461583adc7012c598b92f73f11662dd19f8eaa14470a03e1191116bd2747053f1e42665b7432c97c58fcb68e4eab9faa2f4088db559037def705d9832fb5883b0bc353ea03810b9a0a03a57b47037d583b77080ac9635ee038f7b96bded84d81b1e4280ed7b0d9867f15ef74a6bdecde0eaa0252844d8fcf78385c05e756db0be2748660ad7360b71df1290f0af7b360eae285044c2ecf4b07e0433ea6f6cc965e87b3e4b45e785116a4c60af9726cf02b3d62b71c13cf61739480c6154d7f0bdc4c9cf7270fb3359b13d043f12b3c613331a7f24f98dc7d5a7c3f04f3c33cd930e7ef3c7f8297da1fb844f0ccb9fd06c1722039725cb961cf7bc58f695410cff495f164be219dd61738c1def2eaaa093e635ceb26f67e97226977beb2345cf5acdfb2459ff3c0fe65c8d4e32cfb0e0eb71c619719bd80bdd2daccc38391c1896ca583f68f5c23f45e0e2ab))
(br 183
(br 64
(pk 7 14 0x4b5b6bdbf851c152e31a080bc10db6bd8eb6f7404ebcb673efd0458d07042ab6a84d0573975d6b9094a7a47ee6eb2a89ca432d9fe3ade7894ad7213838a4704de7b267f1895b7e82556a9bf9f43)
(pk 9 16 0x11d0e071a386a11c23742a87663dc16380c598b33f1c04064580c051c2d9aaae49a1ee3ad80bdd23414030c8f6ae4067e438e9971c1b917059eea4f22fab667359470fd1c8b81716116cd72b2b7438e0272d72af80c6580f691cec6c04af590da48bb4e7ebff3d2b35c9dd617a1ef7173c01e7867b3fadc710c1bae76359201bbb30b410f78b9e120d48d0be7ee1055c9d83f3fa77841448048a45dbe05b540663661d1eaaf0437f3fac8d2310cba8750585da1be8b85f8eb8cba218fc3765d9faa396b60b32eddcfd7d0c196da504be94dfde09d95baf38c6ea1cf72f8553f97b2e8dd75eae7c4d05d9faf378bae472f4288a034dd3cb668731473b046616cf549a15af73e04a1dab166cb61703d6bab26e6aa3e34667e69ce5b251d2ec83d985a098a22faa0588e46d5f66e89c3f5e80997af1d02d1dab66150e11ecd43769fc816eb2cd0ebbbaf562c12f3f6b97584ae7ec8d08a1d580a866e93576915e5b15aa2e59743016a56fac704888e794a0e0305c13f01b35bcf6b))
(br 190
(br 71
(pk 8 17 0x2e325e38f4ab43e2875bf4ddb9199b0b6077b2e45f19c70b8d79727ead663742b377ad66f49f836c1014aeb768055de8543813d96ff5eb98094ad8cd9fc2dab459491acc2874cb0c6bd3a65d16b8a56d0e4c5ccd4b32b6bfb01439ec9a1425fdbacd96cc6c9658e49109d94316441b6518829da31e7e9008c9f71a5f3b4bb2b6fb5980a1f173c7b25d66fca886efb0334e32ff2bc8b9e219363638196e80efd1f88c043ce36cc96e484831724373a486ef57eacdec3cab0b410099fc873fb07dc719cbb9e4c6835e6f07199de2b75f15047d5bb66c176850dd3a4c4caeb236280e87118948dbaff76bacc895da5efa43111b28282593d9715dada6efbcfd5)
(pk 9 17 0x15ef990e6176b527d2e6e9b30d981eb75ed1d0f2e21e39bc1c75accfcdf2312b74291e404526560e03011dbdb30af6053be87f8e7c67f1947cd2d82f9d33ca5079a86ce64c7ed1736f8be16ab25b59b2fb018e093d94622fabeb26d2e8b12873f61bd27fdd114b63f599cb4bc9eca23a1a9d506cda324c44a46eb3966d7fb2fb1d647ec151687d50100d9e2e782e69bb353e46da89958acc90f2976a9ea09e3f7d5838dc28b6ef511417df17eff8561320e279ea1d1bc7a0806f151c0e132572f76617340ca7da2d437582a82df567685b8fec3f7eae4658e8080e3d991c624b6bd73430cfe6d01fb173246cf173cf60eefd9a5f570475bdc76bc25cfb5e6de582765290f2563f25809ba147b458fd4365173357b0dca56c14cf17269ba31c149bf78b9e3ad8b9ef78205d0e46a19f79ba5b30756f607f27a935917b795b7fd3f1e8208632e79228c407679fc88713cff744593608642448f3e86c207ab74d85e486f79fc1de967b0714237b9730a947196a1bb4986ebdbb10cc5d65da6e9fd5d7))
(pk 7 11 0x2c014a11268944c057ba5d58b12994768bd9b07de94792e98d3e0e6ae094333e4b2b0ac2191341fda1fdd098cd0d847fc59ce9e9fd5144982c5519a7295e406bb954cbf6872bc5cf))))))
(br 172
(br 175
(br 165
(pk 8 14 0x333233dbede2bd0f89224ca57b78b8d655f79344e5f504a59e4cc15637d7dc631858c0564ab35681bbc5f6a0476eb6a406042a5aa0aca0e6ef751084ae02156afd506663595c5701fa8a4ae2f85064ff2a4684aa858dbea83f726a426b608095c7d9b662cc635dddb73f759252aa080e3b7a7196827ac413d9ef73346aff67f3986609feecd97edcdf37d9eedad80ccd7bc18b3515b90b241333d8b84ad006557366d63f43)
(br 167
(br 115
(pk 7 14 0xcf29273910bb981767a86339c69ae71bef5baeee838250b895b80debb6e67339cf1717c8ade3db42c57d886c3727c45bfacc48095e393e17c7c846e3c2bae7f741cc242a21f3b5b896bcaddf9a55e4e12fad4f611397c4a25beacafda83e038c8320252accaf7faf53852a1db0dcda94291754975b8862ac217668f69a5559928635e4e6bff984bb713bfc64a82ecdf7)
(pk 9 21 0x964542feab176d6e25af2588976d6ebc473467d898dccc5c0702f84f7de2657856c2d5df26abd136f9342ab8bd62eb34462e58de4156e22c2d647c78a56e858c6b74518ddb6d5985b107693eff25914d52b7b4b8adfd5c126da25eadd44047ca08a81b92ef26dabd430afdb671bad6454b343f4808f097d8ba161bbea124c0be9e41a0edf4dca8bffd6cde2e2f6c4a08a930787d0ba194b3c9986615857fadd792585a9f52f23cc6c257dc0e45adae21bac2d0585584ceb4e2526bac1a0efbfdca88a3a41a0eb212221fd47d6161e2a1bbf37559ab4228d566808f3201017091431add64b3db0a45a0b559acf515a055ca6e3e308117aec3eab7f1b27d71878485679db2bff90783766808b11bde95d1074dcb1515e2ef70bd0a9d9a574de5f34e337d644b3d4f931cab236a25658b9fe37a195b3))
(pk 8 17 0x7fac984bdaaf611b5297fb2aca16c283555996825d5a302d9c18b32b66ada08ac055645ded57ace838216cdfed01acbb76659b0569ccca6fe5be03679b11d6c69a8c2f76d9b3583fe5436b29193948734eb4a452fbc1afa4ec8b87cdacaa7fd8643f66394b3ed2c407ad594bbd1997e8655ec31325f132561d0c5bd0d6242f764abc233766f5615e95deead43618159ac6b280fffb349b95909ca0ee999cbfe2dffc0bfdd9a3550c9a87cdf9b8299a254fd99519a520d7ed842931cd489e78738d43c8bb343f6616ac9539c8f3c4359d0cb32959a7f54b37311a86e495eb86dcf37dce36e79370a45d588ba6edf7d59f66b6834476d9c65a66c182e2e5fe110baaf59b0433338d660305dd0732d0dab9e3e37)))
(br 143
(pk 8 14 0x16656c28b67187e0cb72c8ed5776edacabbfccf2373b65e4eecdce0cacdc3ccb60e355d955dbf737cf759588a8f0f96ecf37cd7b9550565dd12cbb633228f6eb7d6609fcf2148adf5e2e835526824fd21cab665c5612b30b410268f1333a4143ec82dd2fdf0f19e1d9951fe6797afeadc4199d9128ab06bfe2ebacdd80b8a22bfd7a8327ccc39e428cf0ecca8fa8fc2acbb50b59ea8f8524e39a77660787ca42e28af6689b)
(br 167
(br 211
(br 115
(pk 8 16 0xfe72f84bf26689af2abd86b47e44cfd2a99b57ab3b02eb90933d6612b9b6261d5e0f7a4fa86d74dff40b8ce1acc0e7eaceaf7e69ec1586df25849ed858757abcf805e1d8dcf80464cfaddf9a072b99a057e89b0c4d73f7fabc55eb36e4b5a7340aa5add5c05772902e122afd024fe45412c69b5fe456f2dfd6f9f0e6cfb38fda86570cf2170b5014b7de05abef2bfe8f00eb7152d55e4d66de832d70f268aa5e0a2b9b5647c0ffeadc8d6a89baeb3cf814855cd9992d05d579359a37)
(pk 9 17 0x50cdd1202c386eed61565fcd0f6c27ad5e2a46a0dcee470efe686e09eb11fb9b070589b230dfd4125d82d75c82e18158460f63170e30453e1cee9ac16830655099546557b047c4188b8f126e7f0c26c9f0f7f126198613cae1f4205d9f83d0ff42b952b3985f76e0aaf1ccae027a0e9a4559831cdbc9b4d38c41de5db126d549f870261c7de2a1865534259f2f80bf8386cf097173b6576fb3c7ede2a6f306bd05f07ce7578ae184a595e26af2897f3daa2bccc216506032fbb4ddcf33daa0b5c1f9ec9f02616afbd839352f5e2ec6f64d156341384ee8af0109934fabcd1ab9e4e33ba6782d044ff302d5bc4bd5da12bcfe3e661aa7aa1c2d5dbf73d9675424c20b416682d681f5b1cf99abbdfcd6f9a0aea73eb25960ebbb957ab7e4f84be54673e0cf41d622b6448125584a41c5f559aed0fafe1bd424a405523dcacbf9f2bd85f07867de2630bddaf545b3e69c6e83915792f541b3e2f96ecf9ab7f63598720cedaee1f31a0d6eaef70504fc3f2fc1adc13659a0bb3))
(br 187
(br 115
(pk 8 13 0x26a6a87cd27cb5aadaed8f3b07c65aa2a155ac566890750c4b9bfc96c5251901dfec512df1fbed85be4d150bb527c1f9a157ca4f85c9d2f41dca3fc9efe338b6e0c34a87e8388d01d8dedbf58a9cdf7b3d955788e54a5224246e285f5f3e2bb15faedaaf7f9578a6dcc41dcefefdcf8536e45669cd0552f0f19e620e2a85edf5c2412573e2b9c9f5e73e5a67d6e3f1e3e0ae3ec245f64d59b559a37)
(br 165
(pk 6 10 0x4f4bd79fc27a5e837de76dbbea979993579fcbf8bfa5ebc5f0b549b8382ab8259f94bb6de28b7d6dc1e6f6849f8ccaf06cd)
(pk 9 17 0x19e55ff1f9a4a2bc1a3473472bb66e92af501e176eb3f147b05c9be95c83edd12ffb1f790c9df50fc33db2766a8eab3c3eb7678eb948a0cfd07e7cd1172eff79955f79fd6606f6e45cc1c27dfd06979838fcc1dbc47ff787e9a831e41b9aee330f22e1f6687dfbe3f334a90b0722e450bca3ffbc2a0ba6917cf91579457fb0bc10715051f82ecd83398fc05ee514ff2d55e8b8f8bcfe6619957acef28ae7efe1f8c1f3e6695fef2eec1d347b5fe6ad50f8fd147dfcd1ed6e0baff352960ed70aa831f34cd19ade41c282ed72d013c7f8366553748345affaa0b841c74b0422266f8799a331309b32bf79661efeb06bf898fd6e5534336cdda4ec1c171345f678e1862f356f14197f6b81737c7e1f7f87e1f5e2258a39b06b3cf979fc15fae7cae52df2911f1cc2a244f8ae9efe66307cf87d66a2e635f0722a73fc7e45510fa0d68f179836bb987cff794576d6eff16ec5dff8b79fc27830fb989c278c8a91a256e27135c160f7f6be2e7d66a93e41973fac48d0a848be6934a79a0c3eb4f6550c8443eb73b26f3620f8ab3d9e21f7b1707af171f9d87ddb73cffa7883f09e761f76ffc764d150976d069e4f0fdf7add627de834bddbe7c2f87)))
(br 217
(br 123
(pk 8 14 0x19e3f335cc78165515dcefe6a844dd07f6ee661bdc0b71797cae521f07827992e4d5725c7f078b22c05d63b7ae094dc7d5466b9b0c668f18d6e8fea87bd75cb0b9cb6dc242b8bef4bfc9c57a1de95c8becd0109e3f041e5ec4d5cddb907324ed56fe147b9693730e5a99f733b336f4b9612aaff35039ae611e5a16b0def98aaaf7f93d282bdff0b541f23425844b2bb9dfd5707308e605c7fd277ec0f26754b755cf65)
(pk 9 17 0xa80aff4f59095615050e555fc48a7eb848dfb71fa6acf2b430fbc6e4d7bb9ff81e5b8d4f6f122e12960c9fe83b93e2602c48cd0f95edca19af9b1707949c3c242a8b141130e327f99ed416aadc0b66f6d6862e12dcd27e8389be178d6df3958b8917a3d62632d2badc00146cbec5ca9fcd193e321239b9f1be18a796f41ddb138712f5ddbe6828ff5dd9e47c397fc24059a0bb3066a9c7fe33e6aa18df05c9f3e3fbb8210bdb842fcdbf9cd2de83b98cfe62f12b1575971917148fc0e973e577bfcfecf8fdd6b30073202a42db0052cdcaf1ef9934cd5984fae6b8543d3bea3213fa0e12dbeb579f00fe6fea7f170be2b9f3b336f65f3980be9df7ac478a6ff9f4dd77d38fb66f8b80e5a5e8cf2f75a562603f317f0f9bec6953f9a5fcc6268ca4f2b19e37345e2bd7b291ef533deec1e4f19fd73dadc7d7f0385d2c1f2695584b41ea18f7eb2d214a6f82d987ca84e93dff2e5a25e4f2d0ac37f122ddfe97b7cd0f35cb31ece300934a1a5f59ef8049f3cae7c7b6ab0d83e7c26963f01078bc5f49fcf8fc17d48ac4054e3bd5b867a590d88f63fff0bc7c0388b2595edc243c2966552595c7d9a3765))
(br 181
(pk 8 14 0xa08a8481f555040ae7bf8a782aff0fdb03ee78b50429e8b8783edabfd032268b97c8d0567d88397a98cfd55bff41e1ecc5ca5185f664d0987613f4dd3aded9e972badd7fd709fbc374af3ace2f2fb7cd0fc5e28e7f7b1ab921c017679eb6aa5bb6c50387350f27eb99e3de784bad66ff6af7a8f6553559e937aae77cd33f8b509ff81c7cc68da57739ab556e67b1a556aaccb3ff4f13aceb12d52c57aeddb87e0a1d61e2f79f6f9b9eb39ac9e54d501cb77f91506448d672adfa0f665e505c5793bf73f3e04d592d8a57ed442451f9a4b62ff9feb74fef7f65)
(br 199
(br 123
(pk 7 14 0x3999baac12a8c915d9517ae7b5cb54171ef3d83b5595163af3d0ec30ff65cf85dabae599fe16afbc8a7e5162fb9e78499f73c1323c1213517f3daa327d795cd0b518783c5860e034891ab70395c87ff651f02780f8425ce4d5cb3e3d2fd907324d64d5981e70b543f734d5191555dcff7827788525f050f95d6261c1e2ce65724f27cf93400fefccaecfe0ecb7f)
(pk 9 15 0x2ffbe69adab97f2048f5bb35d626b0e2ba2dcc78166f82e4ac3612b60b3c143a0e4512abc98aa1464f8f81f7321f3e05e24da05dfd8bfe90ec36aba0eed9861242ed8144d46dcc99e3e1357289e1825db3341654020affd50454058715504d7d0729c6d27f3e05bb65e454048a1f76cc23d5eff660dcaa25ebbb657335cfd8fdbe32bd59b084b0da2f98c9fa0f9f5b89a89af5624e16b473ced88acd33e79ac2f76f5c2e3c0a977304aaaaf1b4ffe6bdcf04dec0eef555e5eb3eef52b25b912a1cd607cbe4b735bbffde785c7ccf1356659825677a7e6ff95a78996abd50cf75ba53decc0bb98fc2473e4f03d299f7b09e1c6555befb3c6e0152fde3a44893c80517df782ffeedf5accab579500ee612d7248b5dee039ca94cf56129fc87caecf861e0ef7970f27f8c8289ef6615793ff47e929cae6ed8f7b92f4f204f5fcd15620f9f3fd9f1f1237f65))
(pk 8 14 0x2456eb61d70268d055109d3c19fe489505c32bc2a4d22e0b0900be55165785416aef7edad15b08d6565561986cf02cdd2359216a4d33ca4b1c1e2f1406e5a57bddfe1e248dbd0caafe05d84aa7e6afe39a6aad5e8fcbc47cb473545cc0e6b8147c64b46e4c26a6e1f2f5089ee2e6a6e3c5c287faca81feb0b83e18e5c16fe0baad5e67caed52f4177b8e6de40b8ab7f5383805432f6c4aa39a3b616afaf5bda872f855d7b8dcc8be7cbfb3e19e6c799be268b732b5fdec2e3e5c8eb3f7b50d4d1cf65))))))
(pk 8 16 0x8579098f0fa6ec160e09929501c5aff0b51773193e64bef76cff52978332a5501daa0bb36dc16858f4af59f1fd86ce31648edcb4d6330e935b5c17a09f94d0317336f958ff66566ef70b2da9505dfa570ae56cd41422a92d4116e94b9b35b166b71fc7c6ebd2a8733c9bad5232d0b57273bfeeeb255ab664b5059a06e8dccfd5992dcd9c6b257bc5ccdc105c1d0c291de7b0c268b070e7bbdbbfc1758968482c2d4a1106687d2ead14dc0fd176c1186b6b2649ac9a8704f1483fa560faa124d5a0b97703fcbe082ec1d9e3e01c21adb31aee5dd55ec0385d2a1c2cf387f877fe0dfc17cc3b2d73bdbef4a25e1caf045992feadc96bb8b3c20baca1005c240e57ddc0b664d6686eeaae4b3671de2e18d9a12e7ff820b0f83c5))))
(br 122
(pk 8 13 0x2bb5494136447a571d0f54d99b230f48e9f50c07493cf1d3948cdd0fb3431b6c628cafaf5435bd9a7f5c269184a6a0b0f16e10b5a488d59a574dc10d9f7a6303ef4c6e74dc2ab19e5d3942795d3be434b2cc17433a7d4b2317f7485ca57258c26153defea4d330fd3466c3fe5f539ac8fcdd36eae78faa6b09b42d7c1cbdae45f5f74cd052bcd46f9d679487ab213572712cda679d1f854d0f5aaed2b8fc96d63cdad)
(br 112
(pk 9 17 0x11afd3da7cadda058a4ec6273f96359352fbb422f4b3fec096b1da89eab28afeab37ab93f66058ce332a5979fc4c2972b7fddd5a19d04a7a62e0ff9db50fa862767aa0fa2cb9736176d7c5a7edc39a9d55981609a583ca427fbcca45ceeabf4722fd5ad725ad7fac4279d23d5e7f5dedc1743796762f59f764b7de4d1507ab9d6646ece718beb8afdfaa03a7c2de77c5da6300b4bfa521687ff46d5ea6aa40ffeacddfb0b79c59bb7a6be2beda05a9d5c5b23b2b16964eed0cd61175a59d66ea9f2b062f647b4f8a7f6a5632cbe5aa7f59fa6eb2d5f11329b33f1d9b43e3b1f34a5fa375faaf89aa478a4eb5a762713291db333bd0a12899b4f5ae22e394f68639f3879f7879ac8b8f52c6b6d0affde2bd8b9172bf9c7eead16917149f865baa1d987f997b325b54392d7cb712b0828bf279be0a7b1ec2a5975436b58cb5d6e7ee103de457cd22e6d7e92d684aca5225ad71d7ae00e3d97ddfd07cb8f98b32fb0ae33ef45e6be90783ced5f1f1ddb7da1c0c79d72644f15a169ebb7f6cc35c66be748f225739cf0eede60f0fb6eae29b)
(pk 9 16 0x3e321e466df07c294b087df0e7764d6656100774829b41e67195e6b9e530b29174b0ca963afafba620c4e9358f3e2db6edfa8978486e75a3287e0ab4978ca313d993140ae56fadb7127bb428c9d21f87e4e142bdd2076130b18f1aedd2d01e53942b6d9d207de287169ba368516ba4178fa507c77885321f2e8039950dbe1987759aa18edb87ad0f98d99b3dc394c87c0a051e45c5d05fa80179d33fae15a6c8c01c97993598ce9a7eaf0b76bccb6302c7e4bc4f6f80c3e0f84c1f64149a56da2d59934724f4b566c674cb578b31eb9ccc6a9bb27bb5661516afaee3d5c8e9da6ec65dc3d1637537fa858f10f21f157acd842a2c213a1f45ea8d52b8ba6689e662d39ecc2b189d2fdb6df0c374a6e662cfb4660e942573a8bc3df2af0beed19859ec9fcff38bc47a4bb52d078127e9d9a1534d95)))))
(br 115
(br 166
(br 116
(br 112
(br 174
(pk 8 16 0x1f347a568985598454f4bfc4df01db5134bb5e6aeb4f9a07d7c7e113b4d070fdb8d99c2be4ab5fe3e6ff925e338579f92f083ebd1c01c979f8ec97ebc3c43f2d87c97ac8cf433fcceb2fa0b7fcd7d168e37db55eab9a6f104fc10472dfe68e3d4bfe2358b624f8de7e16d7ffc87f1697f2239046b59a36b841e79425f2d56c5a0eede489f5e9039fcf9a27c3f39e2710f8b738a1cfd799f3401dff6e2f6be1f64976d5663cf2cd4c82d460f904ca5c4c1f2d6b01f324107c49f4b2f91c233231b7392dcb7104535a253899fc979cfba67e60ec757c3b6e710fcd7d24f2ac9c5fe396d1ca1e85bfd64da1f2bed78af01d7ab77f87c7f8be3d84dbefb)
(pk 8 16 0x14f0db35da89968ea1d535613eb8cbbb71d620bb137b1fe6438b99208983c9f4b42bba750fc9c1431055ace6cfab09b52c6ddfeec753e2158516057b3136246be2f48cb4c9ccdabc829f7d81eb71f54efbec01cfcf88f32190532d49d0e0a72dcd0e33195360e4399aa5dd96e4e76ac1905b713beb08963b9c5c8719bd50ca9bfbe4f097cfcd16a4aff3538057dcd776e67f388bc8d8be083a7d74b81d5f0979dd2e45c5ba99c473e90b70bd797a565f53abfec25c2c9e055a5401cfc3df557ceb42c17fc3a8b388bd37ffd6bcb0bd9282a4f0fb9a2f92787e45cda1e71eb591a80397a5a7e01e2d2bff9996f))
(br 167
(pk 8 17 0xc40537fb61104d6d7038038443e9752189bc15f7dc91e561584864915d5a3782bf9af49c1ef33ab20c77e488daaf9bc659aa6b47b7d0cd316db7c58c64334da46b1a56385e956310c649cb497f8b7c9e0ee147a321d33ad0fa85bc196f18b7f081ccf8f35b5eeb0897c28c58455d85e7ea6d0adf23af47ceb4a5062123be971557c34ac93c4b49ca19accfed203a165a4f2eda8a9b5b38d1396d7dca0719b479fd5f73ce36b6c7c39539d99c5a713b07a7fab7ba855f101c052a7e150f8834307ea49793beae797dec26f3a814aabecd1be622acf852fcd2eebc7fc758d4cf7a153aa77db3)
(pk 9 15 0xc698bef2937975845d0fc3e5262c2fa18dbc3e541d96e355f10c9cfc4e3236db273b26daaef04b05e764e3af8f89c16fafc9f4e3396a3c685b7f38d5223f2e349695617504350f5c1ea1b59fe7d47ed23ea975223ecf24e0387d7e2266242da43c98c7a80e26e556dcbe34b2f1b7ba86d4a8c4790be2652a1b0d9b881698a31079a863f37d0e0b8d37c4101d847ba5c2db0fb1afa9d0970adf9ab3ad2180fb5c9b5c8bb7f2f8bd8f9efdcc72e4b95c6eb968454f232b39a9fb88f7c7de754c1ea447e5d840721ba8b72735825fa7bb0a4254531d6690b0958bf27875972eee64e0e362b3c985e038b6dd99c168e37580e620a4f1a635ee3b3357783a6736ad19fbcac28ecac5a143c8fbd39a7dc5a56bbccfbe624316e623d8ca4ff485211ca2d0a7e0e4a6395a5783f9db4fba94a31aeca5430f22ac20a0a6f88be164f0669aca966d9c7)))
(br 112
(br 123
(pk 7 11 0x3f5ad6ed707bedc8c8dab172db0f83cfa4e6cf19ddbfb2c4146433c9efa12fa53ca0a69de93bedbb780f2b5cd4774d7726a53e373368cbf54ac4ec7b26a56fb25c8cb0968ce737ea9f603c54bf4e63a309d4c79f4b41f648c7277)
(br 172
(pk 8 14 0x2cdf5083848bf4d72682b9bf473f106a25f5c76262fd2da2f72268af1c80f17d34bc95e9e21935dd63c49197ce40e7c407cbf6ef77d8e43a67a1ad52139b7dacdbe6955e03d49dfb0a3d81ba8e518f606589a40e4af3a6959b3f2fed4270790e30916f992eedc8f4fb59a864d47e4bc7a4db63ed66a1fde3d9eee6acffc1c69de317e4f36545ca5e5f057e917067f492dfb351c6196f87d73f1192c21221f4ba9edf07c6587f4b40367d9c25b27cecfc87948d925a29e3553257e99e5ff48543e01854b4287d89c5b7dab)
(pk 9 19 0xe95725b832ff104da54440755e0adbf6e25fbd2d953f076ddf4e69beb91feb0a6dcce06fad72df104ab6af8918f25b37ff452fd7db32164b6b9487c25a95e8a4adf6dcce17bbea415afbb55f646fd831b900e5a3938ac87d4858bb275dcfc37893e7e6dbd2d951fab37a7d2d9dc1eafdb92d568d0332f89f2db275c81e677d38bf55918244338488f9a716b05b6e6cce35806644eaf820e3cebc2df4a83cbe112a7a5fa0f1d2dbe80fd3bb9d9b475c478d16567e12d6de31052fa1d9f7db72af3b01dbe49e5b0e2d12d2796951b41efaa6ae5f1dae69e6fac6f97a8c4fc6bfd3fc52fda61501d0edfbd7db3165befa03546a5f577727d624b2bb73b339b433a555edf2d9fa6d53646e98379a5296956fbf4ac0aabf62526c06b25ada0f37f3e1b136b07ab7dbdf614fd0ec1e7d2d1e2f7a06b4cda7609c79dd6d9b78e5f33b7b08f199ffc92f0fa4c0c3a76a61d1ebc764e2de8dbe16e45ee5d9c8a8f8dc964b25a45d3972fd69462b4375)))
(br 104
(br 167
(br 106
(pk 7 12 0x7583d4d2ae4cd3264f048ba32ae1e48d5302453b35b593cba1f9d773466af5c6145aff12fb5de9af33687869a250ecce7e4be992c9a16fe94ab37583d6974ac67d4c3d8c649754c3c82fabc2edb)
(pk 9 19 0xe122f694f66488768384bf44a2675db615f3bafe59adf00e3b8752befaaf1de678b6dde54d18cbc5e90cdbca6d7310d632fcb89a75075adb564d5c6b7abc2839415d52787289efa6ffb092f0c2f1e54d10cbb081cac0561ba80e775849b578a44d054b8493c52799bfec22f297c23bc584ea0755e3cc8b14b09afcd04ebbe5dd5be25a6af1729589632fd3a83ca3bae7fd7a13be21a4f276db13b353493c28bc44e668cd123f51580edf5de6313e5c78eade27e4772796342f82f1755d35a71905252b58d7f5c565d3199a0f751d409732731fc4073a8f18caceeb6d977ea133badf679710b6680e671dcba4a2e9cc9dfe3b8f0fa90f987954cfcd85bf205b6859dd5d30c8d092bef9fe5fefa8eb357884b6c46c2cce12bbf7ce66d3b897eddcc3d85b35ad3497335f7b6d8491db6ba0399afc95e15a55e5cd89cf101c5635b98772b1ab3f89673255d50dca0c616c59ce8abc077ffe8ae3f7283f5d6762a9174cd610b99a99ac73e6872ae99a2d42cac6a3587b099a2f8f2957a4f1dc5e542253f25e9cfedf3346fde50517d34f603e1b9ada7b07ab1dcba2bede2bab8c3acd734d0cfe353aff466bef7287753539fd0e752d5be2cb8cd2e9f1269d43f62b35789773a99dacac2a77d))
(pk 9 13 0x16e13877fcce9a5326e14952fedb2a0f28548d861ca14c97e80e945d87630a93ca1ccb5467e53be8271ef974147a89d6ef1af4f18eaef2305afeb93c5c4ba8745aa311abe730d4748d359ab41eaf1ab6dfee533cb966d72d7b4d5d5c8a79f1cd2d78d1896c373ff2bb91a70d474dacd7d7503aa7ffbe4e465e83bd07d75d064f558bfc9c8c6b1e4c54464ea1bc6b2df1624e3aa1b958654469cd9b8810d58526842ef5f7db9917aea21a1657594d5d2b6d855ad04d4b5e852a175ac3f91072b61268c661563b8f00edb6632e80f20621ae8783fb35342ea680e2561b370ad0742422078ba177346571854d2e31b43c3c853925d64edb2b4c251d72826c3f75fe532ef27cf504f7a9a0a7361786aba0da9699dd2e353c36694c157a56c8cd290507e8deb4d1a1cad61574ac1cbb6c29503abd38bff902ddd74ac3dd58df6af))
(pk 9 17 0x25ce95aef78cd20840c3ccedf9725d9a14c840dbecd236d70c14ec036f918296ddf646d7c6691d31ab101867ff27bbd8408c0df78561b9424b9df66d9b3169d95b93e05e4f225c7a4cd0bed43a7b0c7f2794f3b1c82b48976f941cc6116d4ec72bbe6a077fcdbbe298f2dfc3275de27a1b3415d4310fda53731a4f271344dd7276a7bfdea93c9eef6106faf9a33fe4e7449e1ec20d5a4287dbf4d9b671c4dc3f29eeb9acdd72eeaefb38ede2c68741dce6f865cb1b66ea2c43a9b375cb1ab4106cc3bd697deda41b50f53f489d9bee38bd1966aef1c966aef63b3178b999a1cc4f99a2fbef4ef6b3c6bef6bc2fa9974cdbd4d1dd4ba994cbc4ba35975d6cd4d5a7503c4beb4d3a872820e6b66baecda4280a7592c418f8d2d08b0c9c34b7dcab9751f367591c7cba1351c3e995cea0612c25d7d376b0f28ffbba6e8f9f36461f58d1d585cd0f4d3ef4de39b0db6961a87f6d4dd5fb048a4f4decc0fcaea75f1acbbe91d6973737778514d9ad7975ecae75166636bcbb9f073ff32b0a759668d57cea0bef86af))))
(br 116
(br 181
(pk 7 11 0x31191b4e45293195e45c3275188f39e6792cea1639f9f3170fc9c0736a78395ef1ebb685c1c74ea635991430722fb3aa729cf6b1e270c6020f5f37e7a7361b951e3cf163163acaae6b231cf4ef7377f)
(br 191
(pk 9 15 0x1feb8d8d2a933acb89614ac4179d139ffde5c78754a1ac29d45674b080f2ec693bf8ac70fa070287be12b3a4e318482565d6341efb2eb43581dee2288ac62a2d67fde5c9c8e0f4b8a93fb9d4a1395115bf1dd4d81f7c797bcadaa64e631644e7df1d4c7178b1f2eb707027350f17c25728781498c9195dfc0cad7fb0efe454320ade5539625ec5fe3dbfc5872f070449472d7f13c7a4c11cb8940e11b2c1dbc1ed3c222f8bb14555fc793d9bcd6fa942a358f474595429b0de72d7fdf1712fba1f7d82a1e4f569c0820a72cb6278fcc9388af69a0ebd25e36a18d992b5e82bcdaf7d98d64e5b08f023f48833ca26558f355a1907756e4f4adf22c4cc62084d7aaaf68a0a76c4ac687050f36fa2a8c828105699130525c144d5639ee84f973f91d9bfa9cf)
(pk 8 12 0xa83dbf878143965f2b646fae618b157ba9b191df4aa56c6378ab8ba797362f29c3613fbdfc37158e45dd42598dcf28b07e431fc750cd92f5d847e0e25528bc28e1e3135a861acda87cf36629b19170826f8b2913dfebd59079396293f50f5c3f58a8652f6a5433aa2ef2b58f0f35789ad0e754e6c1b17e39515a9ac5fe0d4ff2945abeda0af3d7faa9b0ea32de5366fe2c8f25ea605f6bca4d8de47649638bfe2eff359cae44db18df65fe6b439b2595917ea9df73c1d45152be39653c97bea91e97f45c3ea7117af954d7a9990c7d955f54a28ff3c13cd413c9caefe2a7e2ff9e456fa2f1c4b82af291745eb98c9608d3a995e7b08971d16b7075b)))
(br 111
(pk 9 15 0x2abdd32a94b57f8e4714df5fa07194c9c797e856282e044e1f94d7f032fb1415fb1fac23fed322e72c17de782debcf2a98424b5727ee7dfc7a27838555dedf75094ea5bedfabbc29972d09878ab3e4bee3fbfc73792e051bc79edf497bf9164f0bab4982e478a9fccb828de8eb95aea6c1fcc5064b4eac20699b5e51d53319480c8baf00dfdbc4525972275e538be32520b357e8969d9f5e52d056fbc62f8f3d2bca5ab139e226257ea5e5fbfc7f79e0d89af42d47a9f95de232ab7c144cbab44a13a51fa46264b1d48bacb8b70897c4e38fd23f49289bae7dff07e61d44c0c6c0a6f5c6c5cf0034daf27628cb0762a791f98c8a36eadec226055e56bc5eb58dfb0068b01a65e5d7b7e78f028af838cd614093bde79d4a8cf3d43aa73613bd974aac2eb83a4fbfbb)
(pk 8 13 0x21b08c972cf7535deca42813a6fbb7ca1cbe3dc71faef2587572975deb429b2c81b0ddea56f14c5f1727f4b7ad77a8504bbb968cfb8ea1e78bf9acd8bf8f25d010656a5c8fdc00fd2ba15bf77ba8cf22d3c5dea5bff2501875bfcaa6fcf6f811b893f926bbbc746353d163a373940845c9e7ea604f325ff2794c9637039e1c925b36325874a2d44a69726f438ce79b0a010189c041c08decdd5d95))))
(br 161
(br 166
(pk 8 14 0xb49c4e778aa62753135523ef43b22f35399fecf9fb787a1f85ad74a35ef59f12a7d383f13dccc74dbcd753eb8daa8762acc8c1ea57b23439bada95317775fb2167b449583fff25e39477b40b52567c0e02acb7cea2476a6cfabd70b331f742719f17b4d573daad5f395ae79a7553ec5ef50ad63c7284faa1ffb27ef58a3f0aa7bc40fdbdb9fc64fae53b9a6a45ec9662d68fa8f67c2f9384a24acb51616b74ecac2216ebdbfb5667e0f4d7fad38eba87a3fd643d38ead3b0ed3faa04fa5721e457c4109f4b7b55674ca9b)
(br 170
(pk 6 13 0x27b25fcecdeaf8dde838cb611d756728828710782b2455ead06bc915bbdf48ac7ba1fd5acc19bfadde91b77541a3cd5e9583f8affd66be92be830dc5)
(br 174
(pk 8 15 0x278468b7d20f9a1a550a3d3aade2c5a7b1985ce069569b14732a906bf9687a342af22b73d52161e4bc9b8b7ab66f98daf05aaa3f7385abe2beaadf34b56e981956bd5e51e251d735e52beb61f8793c5add512f0b4d4eb2db5e53cd67284c2d355a12f5e4347e9a8fc54509d5f0a1d7067eaffba314dd43b5fdd2f479fc2fcd578ba74e7f6fb54dfca6ad53f0a3c8a1550b76906450f1b9fb14f74322579bd1a35c76be8abf8790fcf562cd855a78c42a82ae568e6ff5b7f1fc254b8ec1b5fdd0c8abeff5a18e98c93bd52f4c78b067b065bfaaf64d050fdcce5a6b6feb63988b5f277fad1cdbe9780af4baa7e6e0c531b5b7f8bc1)
(br 178
(br 123
(pk 6 9 0x22b9c1e9363cff92dd7ce612946cb66b2309afad25daa5c6cf9abbf9f89cb1e05c6d82ff15e0e7ee6555b06b06b79cb3f9975912918af0de72dca2bd6817f0a5cdee9d583)
(pk 9 17 0xaffc57f7e85b5f588c5ee3738785b06b1df03dbd72bf95b213ff907aff718b437dfc1c507159549a57cae7dbeda9b08322a559967bc4794b4c1c8a41abeefacbfaf2de2b357c2b6424029fcab095959bfce0e454e35c55375d70654378f055be9787c1bb6e6b41e96fff22a0dd756b337da0b2aa548c6ee72c42adf367e5b1cfbe97c1c6db15050d7eaaabf93591845cc1a1fdfab5d6b31d87f07f3f736b86c55d61fd65544f69faeb0bf868dc127f3eaf9bc3f98b98c8a7fae1d32ecdfe2a97f06ef8ffc1d6d5f0ab64adccb6ff2a2592396d75fcdf12456ae5bfd6872b0b8d58f21626d64c7e92a456f24f0deccfcdf2c4c68a2a3637acc3771b7d062a5b3f141cdeb922968d9fc868c6229b25165065b2a243ba54748aafb7ecd551b4c378ec18de17d244dd2a20d2f0eeb95bc3cde7631d03b5f37a2b071b84bd4c748ce9af8e67e3abcb794f1d73596b9cf91bfe0838bec9f644754d0e0f23aa65572853379f9bbbf907884fafe3a5355d736b46e865ce6e8bca2aee6f5c22991e3a4d7e7599ba229d8df838d998337d6235ef26cdd31dfd581e2d3f453746e85f6f97a87947e2a8fde6d880839d26faf85597bf9153bfe9fd5))
(br 202
(pk 8 17 0x2d599da0a7e022d4cf2afad59ea906afaf58205378a0eac513eb6c76dd41fcb48d9fa633ce2cb86f5fcfd5f0c5cc8b943f1fe99d4a8053ff4acc2082b7472d5f55d5469aee71675c3fb911ead6285fc4e2d4b5aec516bdd231647f13e9468f75666c548d4ff7abcd0a7fbad559968dd1cad7722555a8717aa61e7f36be97c9a4bc27d355ff78892a6cb61fc5c8bfad629ffa56676fe8b38320d1aa7b5d4faae08c55b3b4dd05317adb106bd72caa74aff2e2d3a4dfab83f58069f8f4a915ee87f17253bffe8eaa63f37b543f0fdd5ab7ff4e083fed628078afe3e2f4d8a5309f31762adedb06fb9b8cb5af6aa5c287ed557d7f62d3f075612f0fe1e722b33776ae5aff41)
(pk 9 16 0x3789f95ec50a85415f16f0b4aab6c6327a820aad2bbfea9143fc7a6cfc1f9b3aacc18041dd5e6dfc8baf01e4c4143a8f2ed7b2a0583b92f5719e6d7c157b6e5aa977484bdd5eeff350de306bc96aff8387eb2a0afe1db4f17cb501f0698e77b26a78bc1e2ebcfd2ab9b38c49f59228aaf6afb9b9f543b3cd06c1e2983b1506452be645667f2ce3c1daf60acbb74efe68df354c1a45bd3b6211eab15ccc53b76d5fb27f973846b567aa16f22ce3594b8c9f7e2f8b838e9166ab6096cad758825605c1c5429e2aaef253d647a2a46848dad53e26af60f27c4752e8d096fdfc8e2f5f39616f54112e0af7ae0fe0a05365b229fcac82bc3fe0eb3ccc1c979142a49e14b564d87f2de0af3ad71b86d335c7a0de31a0f2febacef45a6bab59e178eddb49e749ae45104e5bca9fa406c79e83ad036e2f4f57cc0ab25fcdf7a1bd69aead6785eddd52c46d7905592d01e2fed7353c46f97250d14f0722ac8d8148a4d596ff4e28f))))))
(br 166
(br 167
(br 155
(pk 7 16 0x67c6aff9f9f58b731d0c7aa1ecf8f5bc51673c5022c6a26b7dd67f9bfc129ca15cd4f0b5131e7ea45973cfbac979912be374dee69a3d4b8a958af5dc46b5cacfc28b2b44d5ec7e95432b6f1d735b9750a89e2efaebc978fe9e46879bc5ee8fd175f593d857ec662facba4d799f34bbdb3e634582878f56549644107889828abdb7ea8cf85458c2f0a5a8bed1e95e2a7)
(br 106
(pk 8 14 0x29f2d76acc5ab31f366a64a860afd26d8ea7eee44392fadaa58fd596a8b29a71fee7122cb5278e7b3dbad43ed4583ba247fc9e3a9dc887533f65a92f09598f3fa910fff25ecb58e8b013c89c5caf3943d4dfe9e4f17c6bbd22440fd7a6a0f15e9d458d7d32c496b29a84aed4c4fb9a3d7cfe04acffd9f649f836a97c2cd4fcc925e1e25f104af7b59eaa9a76f2c4f34eacf9629d4c4edea7c9ab33b3f7b259674ec9e91e9feec754c9c13eb150c33aaf6bc5cc97487ef66327083ef10e83d4c5e9db10ebfd3ad67c36ea9d68639ec69ff75175f)
(pk 9 15 0xa2c56475fe244ba1f68e7b1628ea86ff7bd5162ed587e4bc7adf0afff9611d7d7fc7baf1dac9663fff25eeb291ecd44b5eb3e4bc7a4279d7fcb0d7c7afafb148e83f6f07e258aeecbea9c978fdbe93cdd293e2d7a82f6bc5f16a056ab154d2816d959ba7176f269fe5edd35fde23558b4353feeeb94f9ee9d69e126282f8fc1fcdc2f6f58ef104ded6f53c56a42d4283a768727563d7f8ddb31aa4bb127a7c9b58f07e33cd8829d47bcd4cf889849bdedaf7d4bca706d0b5277bad795e3de647c239934dd1fcae42f53f69badf794a3c0f1916292f25a93a8f4fc8bac876b17dd053aff87e0be3c97a9598e72237b527dccffed2b0756ef224a13e2db4f3539125b5cea8b12c36ffef153299b4c8fba6cf1b21d5925a994d67fe7c5c35ffde6b98ea745f683dcd4d16ace70f18917067790f347b691707e7a3af69f78a983a6ebebfe093ea5fe4e79bcfdd4581febd2bdd9d5afad)))
(br 122
(pk 8 13 0x2f85e601cfc1fab148fe380e06019280ebd748a40647658060a1e69ebac94cda03374e6ff374da65beac601996a6ff6f84be6a6a638e900dac41268f4cf20fd8c2fb9bfc5f59882e5b6a71d48f590ff275e95e208be29e27aa272089649ef6bde6d6a5666ab4295e5347fb3e2f8747a7987bfc3e2e7e29a51d7cfe9d4b1873c9e4b731317c3d735e40b53031be4eb353d8a9a5626359aa0a4cc9f3982b3e6d234754c0657a9bd7d)
(br 187
(pk 8 15 0x1300e357d223e759ae37b32d3b78c9378bfcd56d0fc949f2325faabd4ede54a41bd7884880d4ca673ea91a5139fdbd79377d27e0dde66d7ea931b9c65cfaab3537b5c61f99844ea4e4de6a1a30904a867525ed6f5a2cde92d091d2f1d0f9cdd7b178a2c06f1acc989c054ea7c64068b3f02c4d563aa13ef6a7db4734a0fdd8978d4fb38d6663a6de56be049d2b358bb2725e630fcb64e63b91e9cd4876fed3368a6bd4bfe7f522ff0cfabed7a57fbd2ecc5cda7e4ede3c4838dd26944f431fa975c9e98cf65992f43d350c6e7f31ebc1e24bc16a5347a5da266ead0b49d7bcd735da7a827dec063d3187a2c04fd36a8f4ea0b7367cfc3773e64426bcdea74a1916d1f8273fedb31ca749da652fab436f7d)
(pk 8 14 0xc631c913aff958b90556267bae931a705f03598f3d59e559bda9398af1fc80df50ff7932cb6755331ff8dd7b058a187e5bd5e6a6a6161adeea9e1d263aaeb5982fb3e4e1fb9b7d48bf9f88c98c05f749349e6794b9e327567f818eaad05e6b35335196e6748138dac6799b4cb56d70143faf25abde6d753ec78b35b270dcfe2f99e4488cd8c645acf280ca0e0b4fe5b44115e2715f79071992df1fdc97250ef2e92600d3a164d41f9f58b589f349e6a5e4e6cfaee3ab153f4899b7d95e01f8d595))))
(br 181
(br 116
(pk 8 16 0xde3cb14e58e5b68363f154ade91f8678ab2f52d88287628f35f23d7598319b1fd7cde60ee5c18de5408d266ed3c8e9f1896c751b505666e96cdeaefe6b98cd60542d9b5d4fb08911068587b071e5cb1fe65d215eb95f02f6b999141c27cab780decc182d427cd6e446c31e0ab3d2b232ffa7eff1631b04b63962e33f590fd14c8a09fb99cb31b58f0fc632db5f8272d660c20c6e3ac1b309ef4df31e0abbfa90368b2bd595f1baf4fd60cbc81d716a6ede75dd646269aabbf9b517)
(br 111
(pk 9 18 0x3f95418368b2bd6738d98f5e1e41b5c8b019905cc1a701db66ea9e261b838eb6bdeacc8c4c32c6ed78abea040189dc8ce0f7f0dd23069ae3a4f7899619c6057acfdfd06455b3ac1fa701bfb5e36552cde2338ca8781608d8cfc580cd6da8307914e575e6d0f13d3e1b5b92d84880e0c055f33eaf8fc1cfc6e9d766fd0aa34a4da0796df54180c7e6d154e06b9e43c087e5b0f5257de853adfa7e897380db9ada824621e55041a57eb8ea4f8122848916b10d0510b0f522048b80c8a06bda559a3033d6f60a3c04f8d8e8c4af7f9b8b57b2a35f16a477f13da11655fb8b5068191e8bc5a837fcd316b7f2f16d42bc8a15e451bb9d192780c7abb42be1b71a9f052bc23e45fa93c7aaf46efedaebb248b2e5af1e1afc13f1632f812a49e3afdb35042d812e3150b113e7f170b22e1637194fad8122e0dc8b175f36452db071918829bd725272d411e1a4bbd2330357255be52f1806154581189dd5046f7f46d300b9bc7a2bc63d00b4d838f5fd06052a06360fe72c4c7a8b8c1efe6f7b1881ee795ce0e14455fe9f152fe83038ca879eb6bae4d75fd06df829dd41ae956652f75f270d03c5af4f291735e971e60c1f808a64fa64ed78fc5)
(pk 9 18 0x3f41a4df503fbd3dab12f5644dae11b4f071b88ac1fd8fd60ef6144c8bd041a2409bfd3e053efe3cbf4257237358d92916458fed78d92997da7e45c458a46ef63c5b1f9968bbfd3b3183990eeb22d77a5ac29024f7f04dbe31de26599f5b4b2e68d37a8360de332c4c0d131fecc60e02254f8d907f549e1b941c95aebf97f29df120dc6c1bbf48cf3f9dd1dea658ddfa775344180c598eff6627a7cfc358341ecf8cefea49cb9afd3ba7e9dd4d5feccda36afed76fd3f7a140bceba9e9c7a1645c037f19a7dd5ba3b441fbb646cfc3ccb019e7ff5ebfa68c4fc3ced165667e1ede4b0a75122a8aa6daf84f82bfc8f3a179f049e3ca5105bddea6339c9d557f0a29bacdac84f646ecd7fed3f8b29b99d5488551fd31d630cf9fa98978c754fde9b40c6f104dd22c170184dff057a59d3775e1f96c2d8280c62330695f62ff21c74312d954eb069d0759daf3d8bfcbd7fac8debf4c648c4cb6faf41714c9602a3448e93e311fb7fb4eb7f12458e858bc65b3f93affa76615fa64b3aff9cf62079fd99ba274f812ac5)))
(br 116
(br 191
(br 174
(pk 9 20 0x5cfe2089715da0fa19b57f0cc410f0fa9c2789fa2882741cda6f2dac8978cd1441cdea7f344bfba3119ba419cbe110cd14417175a198625573c9101618954312af69bdcf8582079b1985518f69b2dacb9c7ac910ff7419914c705f4454f29ae82b5e303fd897df10886e66f6e96f82b9c239cb315043ccdce3d414da115aac2b19abe1eb6864cbfb7cb226b58aa18a1fa527bd98c0ebdb5acbd2b4bd58aa1fba9e218c411f4c7820ce089882979c8be26ea5dce261977ab9c83eead62bc72442be8a8ebfb199982b23dce7f259cbe5b6338e384b6e398f042bc7a6c5f041615056bc6577f1f4f0f34ac2611596fc75a594912b131982882fa129bab49aabea1d90f1984506c107a6a8b2d9357f913e020eb4ddbfc7322d133e815fe93ba3b1d823fd8b62cfe2e334683d6d87b19dfcb7d8639cb1e13536c91e72dac92859a7a9a2a0c7e5b5fe4f63a0a3)
(pk 9 16 0x25b7293e2fa6a72d7f64476ebf640834f1cb35b3faefce74afe6e8ac91165be68eb38c6d7ade17a3e2f4f593944efe5c61e893ecf9b17ce58ef51316c143fabf65c7413ae0e3dfe692f3646335057a9a966beb103c5f4d58297749145a3fcb948fda0c265a33169baa1d92360956f06226559706d7ab23cb3af33bffd44384fbfcc89941c8355151f10b124f93ad10737ab944e31be2e20a28aa1620c55650fce8c4f89b783d06208b4944d1565cb1a4fd886acf835927d85e57f5365b0644d6aee37ab1644d6aee31ab3fc1bfc58505696c27cbb95138949f1b4e67978d9f397d8f33e6792303deed3c155815ce2a875dc8f066a18cea1c7ba2a79ab43c99188c4c1345277b5adf564d4c62b82e917c09e52bf097aac49c3305a0930f37d23a659dd197f89e0ad37427083773cd6178c63059319a7c1d52d3d165a6e81fccb336178c9abbfc7))
(br 196
(pk 9 16 0x1b8a8a68b5f33c9be24fb962a8c2f658fd2f050fcabc8dfc16ff9c1c538d777b5e44c65a9ff9c1c5596a35fce317bc1af841c8a39d69cef61efa5cd324a94172e4f1793e957da5dd23b4d6b54f59232b506fe9c307d26ea8626c222b088a8d4d6d7cb237dae20bd22697bc91e0dfd17079a5541027939f997353d803cd7047815eb5dabd50d58a89ab2f0453f4bc620898568637748be1f9391733e835893ab0791057189a8f2b9a74991314d689cbe0dfe382589f64aa318785578e0c3d7f8e3d216a7f8799056bf04fc338ec93b06fe8b91405bf83e822c8f5d683460eb1acae333c92f53c1d7fa288b67fcc91d7bd8bc9d0fee451605b3e097eb957b4971c767b6fa2d31738c41af4c8785a553256df0f8e2731d04fc6b15e208aa09fdb6d7a82f61d67f18a2862556fa1c4139172e088b65f69a9)
(pk 9 15 0x78bc5f4644df6b22e7d3794d8df51c8ba1c527ca4104d6a48b8b6ecc961f8d6bc9556566ed830b337a1d38790a1fc8afb8a39e48b7a3a2caab30f138cea9441a18636e9777d441188aafe74a70fe094fa8783723ee8dedf189ce73efa1cfc311b6ec5865bd39c647a637be8feace76f894546f2922e74b7ec847d2378a955be24441a187abc67744122daddaa1941189d55e2eb80f2d6ed67f251170de7f16ade31165245fd34312d957ca4d7f8bb6d82964dea635a96321d85664a561bbaeb36f9d26b25a1c5c18c2f4385a9ca752be14989d52bea6fd73a45952a7c72e2cc8f09c3f8f663786e9736a39ae8fce75a1a1ca92e0c64f378f2c8c58c1b0ab22559bdd2cd431bb1a97d468b28a4bc7e59151b453b22b0e72c72e0d8c977bfaa717fb28b97f0c9ac28372b1cb235cfe0cda0e2ebbd99586ac26ec19b50e646f3a4ac5a3)))
(br 111
(br 191
(br 97
(pk 7 15 0x8a36d79ce0da1852631dc1033fab58e99212f1814b0c9f3e9b4025257bc6034791844fc2bcb6f429ec747d2d1edaefe2a9dd4c1ca182d9d78c5f32d4fb070d859720b80de32a0fe474438bec1caf4e1d43a978c780b4eb58d53ac4069d2f9a271b16b2f92f1f87f3aa75ea82b12bde3bfc7)
(pk 9 17 0x96879e2e291549173914371fcb60347f01820e5b066f7da0157d926f2a8307943e2e756287a4af1ded0b52d847f6d7956db2da9f4b327c08b9071abe81e9c7f78cda3b4c027a71fcac74b6c44052bca6dae7d20ec53cd3b496db38c0afa4af3f3475b4f35c5cb639f077d55f1f914278b68b1f82915383c1fedbbf8324c71f3e1b95ce304e8b2be9873c95eedab6c14eaf1958e7d4b6c7f4a04435e3739bdb50553c73a8f65520e017d0a8713ce2f221ac2bc15e9616a455e40515ee7228fe9626f5e8388e3f239d0b55eb0713948bd4e2bd92ed9147f6d72208aa454cf2038e0504e57bb63cb8d4c71922a664517c01a9151d0f3eac54faf065925a1eaf7b7839e915e361c6f603d38fe2aea2f59c63f8eac4b1ed84b8f2f6fb4be907722a08340d64fa4af8f7f7171492c041fd0f1fc74f02ac92d191fb14ebe93747220e2f1fd834afa476c7532df60d62fa4dd1fc14f4862d7f7b4dd1fe48de8ea1ce448e7562b5ea60a6ea41c7f1da09f29bd0dc9db51fe0c0a8f296fd2658e80cd9275c5ab17d287e4487054cd4f62bf4ea0ab7a9fdadf0dfd23f95e9437c58e92c7b057a73b1c150e752595374d89))
(br 123
(pk 7 14 0x7e6809e6eb91d31e85e4793911e99605ec7b6482e0e1b5f04a3f99665ae7a4648f24f1e722c054c4fa6a036bc07b58257982033054de827caf814d572f6d780ec4b32b6ec405ad9a1d72f614f7829e0c67cf34cb6be41d1602a63d1ecc91c8a02b31cbc1c347f12e1a338c354162ea1bebae3c7ba9c75d9b0bd9e89c04a60c9673a82b961d77d)
(br 172
(pk 8 15 0x6b89f5e582a197f3fc82f35293f0d70d61bf9481228df60e4b18b085ca47ba6485b60d293192f1fefe3ad2833279d33ca0b8a4c613f416f9beeb38cf359f7d41fd9f02f411b84fe0e13bbd4ee8fe2f422d27d9c657fa6fe7ef7062ccfa849f4d43586fe04e842fdd0ca9f2d50478be0b8c9278845be5a7bab32bc234945f07fb3079fe82f61ff071bc188d12e948b91ac1d7cf819e45f9a809522cc6f70614ff59adcf21eadd31dc809e8d5e44c9697d8b98d9f0d7bbfa76581fcc4168ff7f75bd829fc9413f4949c254115bf9f9160ea30754e71a41ccb1fcfb5c82ea091703af4a2dae8d3113b3ebd53e12b10b1645a87c9edaae5dbae56fe1a0632a1a1ec2171c8bacc5483f8d70d613118cadfc0d3)
(pk 9 14 0xf6c6ec167df54ed7a9178c2d08b9d38cb58b27893818304d4ed7d1776ccb5e92f3acadb153af9c638b5049ba45ee688be10200917eb50f052c418160ae472d72cf80383c1c83029c3c236360b5ea41d7c8e0a9f4e6e80c0f2e5b5e0353e052c0af5ddc9fe790272c0eb977767c7edcfeed9db1f8087ae4af4e04e7f03d612cff3c8fc3caf537a140ff7f152d35bd84a7d011fd0b07f67d2db25805838f61a0e8a45f38d182a057245d71be5afd02d7a8201b20f9f3f41be34606bf448522ed798c04223182e4e57ac9418ef914222a0a1aa084bed0167c8b94bdd12f07b4af182a7c225798b982a7f3e1559c914e59bdbf4ee82966047459edb451ba33ac483febd83402552e94eb6fa820d922259218b5ed1fc010f21bc9e65bf476cc960fe276f879f917228624a69c61215be068236d89f188a48a45e823961e1bafe97283bd2e7db69c8be0e7220892ac4f35875c140b0e3a53e2d53fa719e953f245623f810d46d3))))
(pk 8 18 0x5e8d7ac4ea7ebd5fdefea0dc4c0de17dcd5affa94d7a263ec80a244c3ef692aeea7ec25ed553ae08195dc492c4f5e134489dfc5a0e8910593ec5aa7d4c27648fc4aaa1c01aad43b969899b6be09a702df6c8189c6c7d3226359ed0cfa0d28959104228706d38b12c9c0dea4d7a4a0de64a44af3e98d0b037d4ccaa09006635ade8704ccd0e5f05859491276f5a0d3b464af80dbcbb8689a609be8962666b2f492918823ba330ade316f9d4aab41d4b09475bc37a675137f0e7037d4c60b0553609bb4f8100355a7c2af7a8ab776329f2f2037b0f324e02bef225398c0de7bb930c82e872d041c3c9e6a866c09a7cb54d770640627de0c7))))))))))))

def case_2_1_1_0_3 : List (Nat × Bool) := [(128, false), (129, true), (136, false), (137, true), (138, true), (139, false), (140, false), (141, false), (149, true), (150, true), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_2_1_1_0_3_closed :
    ClosedState 279 (0x60060200000000000000000000000000000000, 0x4000000000000000000000000000000000390100000000000000000000000000000000) :=
(br 142
(br 112
(pk 9 15 0x1d82daf824b56e9a0d175657c0fdb5d964aa0d0e997d8b45a653f766ca853419da93bc0fa0877d906ed8b68245dedd9b56072b26d17298e8dadc29a6567636b41de763bda467341a29c1facc3a36cbbe20e5c3a2781a1360f069cb455e649c134ea706196be25e1c771a5fda829d8568778392f29bb49cfc37983a1a1d13c30783f602f839170d4eabca6b56d587b5a563ade3995e2a863b41a3ee076caae980da7848329973d7d19d60d5674768319496774c465677dc6375e634b6e50f0683f7c06b9cf437466f9bc1ddf5dce63a8e9b29cc29462714165e8b3af9d5903b135ed99d4e6615d307652cb4c75b2bb476bab9d182559dafb7d135c16f5b79535dba32ab0b2bbbe43cccaa01ef234e6a3c329596a583dd732d95df5ede1945a769695d78bb893296d36f14caaad7e5c37d675e45d77550ab78d76f286652d530ca13d6aa541276ddaf8cc5a50cddb2bb85564dd12d65dd3e4a9ba6612d64aaa891bc1c7be6b654bf1a1cb76bbac9d6b26eaa9645dd6449db14b4a965ba669c26591d29ddc481eb20fa6254f50ca9ba00be3fd27c8eddc9624ec22e7a4d5869b1f)
(br 152
(pk 8 13 0x26a1e95d812e225c260fdde33dd372c8782d95578b2765905e1a86f1db8adb6f090682d7f5c258def34b6c337b277af06170ef1370d1220d6c7788812266bb7c1bc645e8600b323c590789059deb8b200e26382c1277871b277370d460132ededf611d8978b3bc3798129707ee96b978a184b76c5e612d944b54589a604f2f4b3b83f700d39a34b520d77c5126357739a9efb282c7ca607e981bc9bc8ada6ca1eaa64e8377ee41cdc0d1cd1ddfc612e115b15f76a69b9a0c09e4fccb4c307ee77ab)
(br 164
(br 104
(pk 9 13 0x7fa5ae346be0e867b8932a584bf432a35e24ff50dc450d1b6c2c6bc0d7c50c4c1d9087fc43ae118cffc6309e72a286eb4b5043da96a0b8612a185c2105f5fd704f634ff0b833ff73892baf2862290892cc341050acca182e6654a180625aa87063292d7e297f5e3ba588a87a27d925e82875e167409096a50c4c1e5e28642c4994af5eeb369609233280b855975e6c04951c5199826cd6f43b204967b4e443faf23dcbdca19812cbbeed3ac1fd0b75ebf2f4b52b1140650cca4b512d7affc25affd95b839d7ac4b30d2b3d46747c3b4b43e8ce3430e2095a57c4dff3feb1210ffd585952caf9af1fb26c1c616960e52b43b3e3159af5e48a05c8f9ddb4332a128665b7d708ebe231eed902e27f23621ca561385e65fc88b224c6654684a8430b116cc65bc8ca617914e94762722cc2597967b5ca30bffd6e8c7ced103e5a6bc195e5e6f854068fa339166ed9cab12d4175995e5e2f5cec67f8fb29d01fdf2d0871af65594acdbb)
(pk 9 13 0x1c968ed3bee1b1ec66378a3a1b55d01daea798ec99e2fd4a99436451144fee755bb04b5334272cb6b302e1d590ed179d2d41df75986d7c1dfbcbeb85d66567f9ae26128a5b04c5bed3a77ee96b065a04ccc4f0cfea572f0f63b6437fe4e55e78ce4cc4f084c532ff9bfa857d6d9017d708ccab3e7393a8b4408ecdafe72b3a017f800f3948be746d7a83627db299783eca0d83e2bfe24ec25dadae3e4b9565ef51af861b7b1276263ac7dec55940e35ec8984c3ecbce84ddf685c169ba20e8260e1f2f01a9a093b23e72d57410d883120a9d41933772f19475b283e6b1283cbc759d0eb5c1a260c5eebcae5e328ac2472747ec7bd41f9141c919d5b5609023356bca8f922c1e5e0e835d7355bb5e3fce10764c30d6338312772f3bed4b5df))
(pk 8 14 0x460eb98dffb29daa3ae32ad14e8883cbd44298dc5b292c7e5d2f1188c7c7632d308c7ced106f5cec6550c1496a13979ba67fc655b8d03bedd720ced6ebc093a831b0ea0edc3a831beb119fe5acb4c7e5ebe0488be63a77e5e1fbb03ce92cec7c34392245aca462376ac3d7f95b5e069fe1e0f2b85cb89e5b97824ac7c76005e635aff46cb4c97287ae2b0913ca31f16eaf98c8731edb465672768a109cd887a08b59567be735b9ca0ce8ec74da986d4d68842da356eaa9d57ab1950621766193bfcac2b618279396d08696f33bc321bc875e35e45fb52d44f41d712d46fa0869dcbc53023655a39a6159cadcea16f0ed068e1f7))))
(br 130
(br 116
(br 115
(br 167
(pk 8 12 0x7d308b0b19e56eefa87d104257055b0b38be422a133dccc63dd8cfb9f2235b9ddcbb8e9aef6735a77db16b68f33e22f91e6760867367cefda51ef3f9c79ca70158c22a58ae4585d11fefa229ca1674f62a31ad1377371fe6352f3c09fe71cf3facfc11537e73999eed4dca2295ccf6b320be58914c5cfdad858f8e34733b5a2bce25e4210b67c5f9ba2fb3903fe7f88862d14b7d2ff63e3897358511bd632a7b5f7f3c0074b4a5d73d0d9ede00e8e9450c620767a3f395164ecc4e545a39d9b65c8b4759259dfd73c8584b4a5de74310b5e9db684bec8d5f2b46b592ef0b22ceb8fc8835b937aec053b5a4db4468bab5aee739871f)
(pk 9 18 0x12e888e566e29211ef9c464cee42c5a8e6eda1337c4df90a96a3058e7af8afaee7f8d11f9c3d2b66a4d45a3edfa45db681fe701e5adcab4da8d8d378d64fec4be6d5af6870cd9d935c0760e8e4e5b96e85ad63edbb9b857fb6731ebb68c3d3b271e2beec849cab687395232dff3fcc6ec0f8712ee732b4579c73bc4b50c49dd99f0aa33b6d1092d41f296d12d4a5c49a87c728e7fd48bbe633f5c6d1f90956f8ec7642da11eb8dd687fb6a95e484ec7ecd169148bb0b1739ae34692573afc702da479b68ec3fc84ff9776e75bce39de5dc1601ae7a94e5b1bc295b43a5e7657ca73c7c292a6b96ef834cd5cebe12fe6a73c767390c7e3d1a639c723b2ada01c7591bb13cf0677d0c737c1e84108be73899bc0fbc5cc3173cf086afc71f05855be3b1d89f3cf0677d085e40ecf06faf212a33ef2739175e42729c859bf7a4504d7985fe78e19cfaf8e7397c8e725396f1fa2438da36c39bc7c39cc49c0e05632a1b6d662a3fce6f399b9d0862c46e7252f2ff1150829cf3e52fe63a1881aa9cf12b7df37b447c09b9c7df20f8faad87c0e3d898be8a633b377d))
(br 107
(br 157
(pk 6 9 0x1eedbb5769216d291d2c96506a4da3b0d7abf9eedb4ea7083530e6107e4e53f539e46d20335f779e1495f7c8a84ec7)
(pk 9 15 0x2c5ac7caf1cfa87cae20cae0b8e32e8f8c0fc583f45f46783e41cddf2fa1963e4838e0beda18c5c3e5b4f47682d0e190343f0e7a8f441f19e34703e1ea68b48f91a4825110c59eafa8ec96e1f2be1f6d1b42f56d437b7371b46db345d8b68e051f01f77b52909c84ab7d11bdf45b7f9da167f8456d33035a428df866e1cf798e0fcdc835e83907c781520f84421f41be79dce0d051e7d016e53e707b42d4390f53dd5e60c03fff37e72161397e441f3b59cd20c07f7c169b82e093720ccf189f242723e1beda3943479e174f393e4dc1fff831adb41b6eebcf69370c405d88fc2cec76106faffd9188f99de2e3b04306b6761a36a6e42549bbeef9a02cf9513ea8bc6b7e4f9b57a8339f7dac05962bda30b3b1e28c70848b7a15069ac156c73a16edbd7fbb9bfba4c10ad8db1c3d4de211e9bce4da3e0b072f056cb26f1047a1e9c9b47fc6115be84212a394e117e258c70e5d8fd11f52dc2aca90a4cd64de845945035db0ab63febeb70e79c6976c2dd8452d9ea2096e452d8c47a721eb68fcdd19d))
(br 119
(pk 8 13 0x1b0dbc635cdad1445b458a89c7f1a34b0e70e848d22ccf291039da671c41c7439dd46950783f9971c3bada8e8b215105cbe20f686d02e9111c168467be405c7a3cd6805af52d7b8e7c84decf51db05af2cfcbe20f684bfda0d2a6f8f967e0d1af609e8b7f25f9d7145a47a191bcedd70f4c907c6198b73c0ca95a2bdb059441a1f379ec21e79113d8cf68820891a4d68c6529b8f4ab6a3b20360fcde166b87a78858fa6e420fa6e8d1091a3dd19c70f3b51a56c93238da4b1f1383499449fd9bc07e382ccf0fd116c038347e6e5519d)
(br 135
(pk 9 14 0x1b410c5bed178c3123bcd1446e36edf683e1b4dcb71c0f3d48e37a2dd00d8ea2bc41b831eadd871b4a45b87ca7c61b56a1cdd16c06e4b513e1aafdb9bc7036de525e3ea4d74b533cda3f2f5218ee60fe6a9d68de8a3b211b9e727d8369bf6c37ecf4bd8a4e58f39eb4b2393371bed964b6530adf60fec5b9edd29ac843ed88d5920d69b0e6884915bdb9bc3872a1dffcd6e39d6f6c6d4d6c5cae291e63d3d3db3df3ad6d01cb0b451ca457a7910abfd5f8eb798e6370f81fa45b6cd106e6d2d96e644db64afa160a0286b744705f49657aadedcdd1bb0a4a8d9866e10be4d3ce4ed81179dbe84ec7c0d1d8fcdc5b9b6387c1be3470e740830b3683b3b9149db474a42a310b5e21d1094b6a330714ff96c751b64379dab815ce77271d939b07ecfe636f3885bb3612dd8da7a21ed6e7ab2ed48b62dbb1352197056bfcfcc45bb1094cb836fa51a9fcfdb3992d06ff210a9f9b8eb4ef)
(pk 9 14 0x5ea317332034c8287d49bd620ef1d5ea1ac7965cc7cf536f39ccda3d1d0e92c1d209b4970b22ca4f47875850e1a7698d734b1487f168e5bbb4e904e63723b695261ef0638a6881bc74dc29e095378f9d12d4de520eb9c729c13bce4478583e0fa231a9ba5f1eb0f1c1101a7ab9af176be44b20c0f059eaf3476c17da7221ea2ed9ea1b92d0605c720c3e4b7cb775ec88342d9120cdb0e216836308346acf6d380ff6cf3e60fb75dd906859d885bb6ed67b4234ee8f945c2d7889c7289c2c8d6b3d1dd1feeebb7da5780fe3c1bb53d0b11a08fdb83a7acf3115070b5e220cdb0b6b873bd684b7ca2c4dc3e54a79c81e7c8c4b1229b1f4dc99d04d9f52778a5370f81f0594c583e177423e962af7f8fd9a204c87fc8a107c63e292c82a28b207055b1fe54de3f373a29e76ebc5bff3a77a307d16398fd128a30833b4d8fbe41f21ef67a9b10636f9ed106f96eeb81aa90423f479a3b23fc835b235277ad7d)))))
(br 156
(pk 9 15 0x337cb7c7c095b43f8cfa458f88cc1a47f64c73335306bd890160182e3a2c981a1f7b3976472cefb3f185a04ebeb7771f0703303facd7c35dc71db68fb481a322b2a62d3e89bdd59f63c1512026cbe4edba2cbe4ec347cde78608f7c63054fc60ad32d36252c29957b12477b0f9fd9b819bdcdc8f83e1307396f79faed2ec7ff69ac2c62caeda72defc6779c8fa3f48e470ff254d2c1e1fb26c4d5e458120f8df1f06936bfe9bbb836efd9983e78c1c0b8863f1c0f9b1da66211f6d7c86839e61c7db4368f91f07cf5a4be6d2a33c1727fd08f8387f3c57b46f89fde78abf3ae60e1f0698c47df2ee0908d78347cd89034423ddf01f43be24130d2a459b4331f23e0f9e8ecd0c0d2ed1ce48e4ba9a3bb5bec1f0ba3f4c26fa531b25c7a5db6a88ee98764b42e6e6d69f7d837377ca2e8f950a0940736f97ca1dc7c1c0fb28e3b0069b451e99f41e3e45a9a06a13bc76da14737ef7c761d9ac25cc9c79b02c25d778b16bb6d1db76e63bb22ef5f3dd8d38f83be5cf65)
(br 166
(pk 8 14 0x3748ced377e211d908af9260eda5ba2584f5f43afcb9ce5a0ebb466e8edb3376c81a79992d46217fa5ab30d8ed9ed2600c9966ec6cac70b5fa4cf1a868c39d346ca2ddd47a8a9ba0ed9a87da3c68c4b1da775f4332cbd7c768f9770543e8ceb282a1f3b43167b45a3b0c9d7b2f5a995369dbc3a531d462bef3cd73e837ae7d0bacc5a05bf6a2b94ebed5e119f52c125aec4e5b211d8b385885f7b4e7468a74e4153a12d709be87f5b917b454454636f1822d9919d7d390ed3be311bea5a83d9cff8faff953623153aca3db28abb446d73b48d68ad912c1fb22be3046ea3e2a7686df37)
(br 106
(pk 9 15 0x195ec2d03bf1a5acbd6de1df66c39c7aca77e504cb4a473f8c6ccc0852ca5bf2c70f7645ad275b29b3685a32f59b59adcfc0e337b9dece7b33bf2859998d810b1eb3afdb9c73d89ddb33bf2c7761d003f1933b29969b8eb3e33ea86b33a7a395a7c67d267635a9ea1849b23290d0cb66eb018cc991b9ce8276d7adce1980eccebb29f9412f18d812e52311b9ced73f8ebe598da73a139d024b5d69cdbb6f1fcf0ba236f1f1746f0fd3363bc3da5811f82e9becc7a58d33a3fe31da3ea7918ef7d047e38e5a761d1da6c49e308fb4b3e73a3e07e8d0fa9969b76df9e0f8f65d126cfb57e08095d0684604461891d9ae834e4091c997ea0ce16ed7283d3932a36f3a00725c1738346676b9c95bce42d126c4201f60123319d657737)
(pk 9 14 0xc1da4470fc1d9400dcf8f6677e505b9f826c7d0906cfa96726f9bc252d435868b383eb9fa3337849c8599b89f3f5c6098d6f390ccde96a3debe7893dad36edba3e8242d0976de3f5dac833d75a23998344e79b049ba8760e6f2385c43c76504c24b3592ccb305967f2932c9ac1e8f6624ee080176707771e96b8ae3f92e0c4994268773d9c1e861656613e33b32c704acc59b963c7292d40b3ead81a7c6364c2f1c759b7c9d868f1996384bb9fad94256605c34efcb9fbe1944b51c84eb775c3b29d6f0df642d86a5d2d47278c653c696bbf1cef07059ddfc7160e8660d1239f1a5aaaf06ffa82db17120b1bfe53a01383c5d9164cd6677c743c1060d9898344f212de74160cb9d2e4c0183fe08903cc93330681a535dc4813dbc3dc1c0db3b3161b499822472c3476a5c1b5f60b79df19770718cc9865cf8260ba45f018340532fc5bce853fff04b6fbf2e7a31f)))))
(br 154
(br 112
(br 156
(pk 8 16 0x655a0d1ef9c7b19f376931ed68351d7c1fc19a34b9e8fb69aa0278f4ca5e09e6604f655396d78640d7c7ef69fa8edc16329ec3ace5b2fbd529e12aaec0b0230581f607ddaa80b473b0fead9c50ec79433144b5ba4f84b2a352effab202c6b89fd2b08239077fa7b4aac890aacebe282a779d8120b1ed95a00e547bbcc351e4327e86ad6b2324aa5e57d7717d97d811d9d6f71ced1698bebc2a6fadeb1947695c52df6055459b107b883deb996bf6639d8763dcbd509624ca62997ac5dc5f590d2ee5a2a25933b04dda6eebec9983d0f50eb4983db3ae072f35a2bf573b2ea8f9b027cfdce58083367edcbbadc1edbfb8fbd9cb760ec9650e16663b29e76b56413e617d97d8104f5e2cbf499d998f9b69)
(br 176
(pk 9 15 0x652ddaaec2d235b9fa4b3d76d21d234b9934b7d019b5d6856b4dd693e934b02ade5d783566b769770606d5a5da4ecc3424ca2cc9dd8275f3309966eca1a5a86a313813b36955e4e1aac2609aad981adf5612d518f6863993932b65d53bee0a51f32cc53e1ccbcdda8604ecbfe9ebb88ccbccadf4b24b39fbaf4b2b332ff83aff9af8afea9ce817a978fea5b44e1586e8e861309fb95f6d09fd6cce8ec6e84e32c6a35e89d7c6f6765cc2be96d7a33eb6675a4259312ec84b562675f4ce88652d2a04b7415c6997af5e3e968960eaee4d5bf424b4739309eb17c342612d6953eb642a01a6e9e80d697d4b2616951bac6ebeca5e1d06e9e9f52d777e930a826dd1432a6ecbebecd7ccc1963f583d32d222eeb38d4bcff8e32ac98dbd13af9516efdfc1da3d5a76d0eceb86b9ed0ce9ce7d08d3ba0d3d083e67efad706a0d736bbb6c9dad1675c740352c7564cdae7b432675968ffe6742639e71a0ab45adf216ea2a07fa965feeb1bb2ea9b)
(br 166
(pk 7 10 0x5256cb5f4762739fbbe616d9a18afd92cad6bf390ed700ee7652a7e6c32acca9d0e6735dcfdde28e765035b2a45ecd5cec60d46665ab7d286b328665e675385af6ecca1d594ad667419ab1fe74cb4b51384ca7999639a9d7fb7df7d5)
(pk 9 14 0x5241958adb539de02b9e1ca1994dc70fa3b50e6d06578a467786d97dc1d238fe27b5e19127f70d0650fe65d7c9c97fb8838e16c73607d8a780f3d64d658e6c0b49ccc991a58d24e74f6cbef7f0d2c532825495f2936b4ac279b65131b5b432b46c5330b49948c52df66d54080932899beb0b49db9f80f2eb5a56634072d2b65377f8e23090b4d9f6fe3fc12a2708702c9ad165695f474315e3455bee72b1c86b79a7ffd569b650a4ad9716388307e66557d5a460f568b49c5a567f91f938b7d3bc460af4b504f56fa742fe1e0702b1ab4d80ab41ebeebe9302ab65f7d5e61aa0d833f0100c0ff560c23af9773295b96753b686beabdc18b72dcaaa9b52ee4efed2195675f0cb6245bf8b334b7caec409d8e19432accfd4f06b4969baaa09daf567497736bc7e09f31fb740ddf69bf83929eb45213eb96897876bd3e6b078a156cc2fe396bcd53bfd94eeafb8450205a55be7eaa09fec83d510f64caed0344da4af865ebb15a06762cf9169e2667d955813e635a57ab7f8e07fbeaa0986b7efe328652d71713d78ff57dcdbb))))
(br 115
(br 116
(br 168
(pk 8 13 0x6b6b885f3c8d639a23bf984a5d391d75ce67ae6858f09dfc75d70ebae2781c39086fe6327fe2feecc600ff547055fdae4c5fc62ea8ead39d2d013e2c0aa41aa7e625a98c4ffce210b9ba8053d49ff8ea9c527fa5a88cff0ffa93039d7d2fe1e087b6d7a917d799d9d42dae3b3a8a44cef1f56bd5f31bdde60f9f499dff1d83ea351ec587adbccedbb3bc3d0295f33b85b5d69b)
(br 176
(pk 8 12 0xec32fe73b2b7385b69f47450ec965f426e71d44ca44566a6dff15b9d39d9b90e37c1478e53d57c6ae764ed683cac350c435cf8cff3bfeee760dc394f4ed6c2d1a2d3b0979cb564ef14721ea399f8599f42ec8df5c7d5793fc753d7d50b72cc442bb878e7753d17c7fb68e799d360aa9017add1dd9ccef2f09977bd7d39843ceffbb9d9b04dbe752f2b70f311d4df3a9cf3ff04cecaef539d054ea5ae5628e7cf93a10c5cd7a5ada12d597d3c6c6a1d4d968decd1)
(pk 9 14 0x6dc44c1d5dc7f954215e74538f675153b371686fd86ce6b5ae5906e751958e1b55c9d161b55ca4234adb5372729f8b189c3e8dc38394dd1a1b3bd6fc4761b8984cdc7c683bd79bba831516d459493ae88fcc4663ceb43ef38514efa636616b5e6eea738da528e77814a13bda92d51877472927e7a2592902c3bc576cdeb95039f8b76303ceb9b687564edcc01d74b2bbb9fc4fe886d388d73f762cd14ff11f472cd962740e1b49d68e874cfa77d639b815a3cc31d3dcdce2764b20f079fbb389b3b874c65b2cb5c2a766a04f929bbf81db7732d9a8438a96f367cddffea06c4effcc5f02acfd1e6cbcaf8a4a9b3f8e147b42368fcecd772c1d7d0382f1fe727d751ca1b83bcdad0ed68edcd2884ef5c4d6c42bd6276724979a13924aae74e638ec76c576d4736b46bb9fe28e7277df)))
(pk 8 13 0xf62285baf5615be9de5eaa2b00887979745d1eecd11ce042b13d39d174ac7d1df606547b763a1d1d90b360973c829d6b04bf437d71f3b607f1f51fd7d084eca0e072c8d80c6ee712f81c363707c362ff3810513677b50eab310d8e89f6545b90c72dec9626c427639443eea0f475d63e8b351d48ae58a1d11afc35b86fac7c61ffbefc52d77e6e0b31f32ba0debd583f0fa6eadce30cbb7f07df523aa8057537eb0080471a6efafb36541e2a175578f82e810ff5953617005d66cda817c240a6e6fd8e73d2b3b0543fd6f66d541f150bef800fd81084d80e6e54132b5a1ded4acaaa822bb603e6ec73036d38884160e32e9ec763c8355d45377fc277))
(br 118
(br 132
(pk 8 11 0x114b629eb28a5b5732f29164777c160aac9def94f458aab9b42048a89c1906da1d5f454133383122baf082d76bc183448a95c2ce86f89b7456c80dc5fdf229ae7d1c8a81a5ab86f893637caabe833375890254fbd56091e8d72706ddcbc09832b439aedd15c5773706d08cbd0c704d096c73a12dc726e5272c28be2b1af647416143a7d9159d9b962fa2781d0598a3a2ab26d08540da87af673f3735c722b1fea199d86d2c419f66e368d0ccea6ed93bc509e5ea1eb8368723c5055b4a72f016f5daacef3fd5)
(br 116
(pk 8 12 0xbd769647ff3778a082e71ae4c0e5413ff75cbc4b39af6cbe8cbffce84b3373b5c99eac84b1e935659c536217c90343e75067240f95464388d2647da1f87f9cad9a1857c3e742b65064caf2f1ac3b02d188cef2a016edb2832c9d87cdebe2c7106ac6d3ea0f2f0adf518bd41e5e2387d7baf8a1ce660f86956f9d6876407f934f20cbdd7c52314f26564797bb07ce26f87d587fa0fea1513ce71ebfc7c9e5e09edf0687a3f433b3720c37715d8744691d0c259063d3aa793cbd8a1ae7523a19ded2bc07f131fe62b02581c9e5fae393a1d4e8740efa278149d43d499d46fa0209d25a0c34d64f2ffff7)
(pk 9 15 0x61baf2f048ed97d3c39797ada10ccb64596c4c66098ebeb5c2450633d7e5e158f23376aa02707979ba8a65e2a063ad140ef5e5e57ee1a072cbe5f5b876c1e5fd68a0ed0ab0efaf2ff72183a8365f2f5113cb1a5418e5fdc59b8c3b72f754259155713c4f857c663876d27d5713c65eaea28a430e93b4ca28aebccc0fae38e0fba8a8976db078a28a3431db48d704938304ec4ae5f1d41c30c187c9ebc5b0b74f2b8be1f1d663350fbe167e453375e5e2169aadd1469093f767596d6e3ea0e216ecb63ef4d515083f6e2b2df5b961a65e466b89e5eb70fc706d93b00675c70682f1dfde1e21b72f2303f8e3ad122a1b2588ea4513d443e741cb4bb9a8b71f0e5db9638c7d7e8589cb09e74ecc7dd06c6e1795ec1e5e36ec6d5a5da7d3a4c06ea372f2706466909d0c369343959d1fc7616fae4786a1baa1c418debb745732f3fc84fab90c19af1f1367e3bf37)))
(br 106
(br 132
(pk 8 12 0xb22400331f6053706e5e749b87f81bbb3049b0ae741beaea509defa7220c0b3e8d84620bde5e743bd71de02c41ada97d5981075c8e9737524e8b4714a3ad3bc0bcbcfc0e04a7e77a6e3afa13b68163a0ed88753cdf2f03c35974fcef5a6c2ea87b123db54ba0b1cc49bb2368ecbb37238177f04f649b8dbbd71071c6cefd53f038461202c6d7409644e359fbb9b86c749d96e3dfc3baa7eb86c46937d73f761f9071c43d3cf4a56d0a75d0e6cefd50a02c10f06ba77a38177f00638a792909deda3fec82fd883b20bd5dd783773703c5)
(br 156
(pk 7 13 0x1aea28fce26368da123e1a1b4f4f602877cc329e46871ebb02c3308e87aa7626e165ece28068950c0b6b9433d469da06d5e5507daa217bdfa1d91d8ef16496d78f651c3c3e760726abcac3da1ad01409da3e1f87dd83c047e07dfdaa3f0a7783f767b198fc087c4e29b019bdd0ec9d9b69)
(br 116
(pk 9 13 0x26a4bc4f0879aee7f9797741e2b69f50778a378a17d3f0ff7d262153cefd40e3b03bf503cd5d6889a9da4ceb99cd64872f50dae3bc97e676b43bd7c53666278cbc9ac9662900e872f3a591d37f5029e73be0c73d1e6149df31fe4eee83cbc13b283a186ba1e8ad164ef5f14d9fc70e9bc50ac4763a1d4e136babba84dce12d5cecd8ec735c74b29c419ae6d2cff769d8e20d431bd71f538da0c3c4831b8e962ea1632f26424745af3a07fa88e364c3d06c0fae145ca6609e5b510393b220c9a9e1eb5dca363a8bdd703e2bb3f07693e296ebd9238d9b51b3f76233b599d0b3701ec1833bd7d261698baeb38304cb48dce7b43b21cfaf0610e5a27af0797bb25cd7a9153dda08397acffc9b9cecdc0eb4f87763b2307543ff77cbc5e8e6b169e17a4db687642f29625ff93118bd03d3ecbe8fa8a7cd5d53835fce311b90d98bde70c49e5ffe76883d4b768e8a2d70f4fad74b2676b45a1aef35ccf43db24c3d3b4333e739d4b6ce29b1f)
(pk 7 10 0x35e74b65904fed678aec56743e9c83d778a139d56662783a8c599d392c8d7b5cbb06ef140c0dc6c4a5f2b2cc1676baf87978e3098680903ceb17fd99d0acebe9c832f1e93830f424da5b9d63064628ed5092fbd83e24d85197ccc1f01512b8e3276433738847b0b00607d780d3d1f513b43df))))
(pk 8 12 0x38ec2dd7ab55164cc721d197fa5db0c5d7b020ec26764172fd716662721fdf9b9db14f336f9b6285933361b2b0d11dd8d78f803db7f361554e609ebd90621889f6ef86bd75d6551f7b2c92eb8536173b9370766f431c85af4974d8eab2fe010682ced1081a1899a297f2eef9caaf3784058277737291b56392ace48ee18ef9b3910843ae33641bb28e77a1857363b57fbc1)))))
(br 157
(br 118
(br 152
(pk 6 9 0xa59f4c23a448bcf0cd3cf06c77bf356731648fcd1f8cca0a50e3c5367c60d7cf0e0d6bc1e2ea85953b745c120953db027895b8263917ff3fc8b0f1d9865613161bcfdf2f)
(pk 9 14 0xb7692991756ec232609ebd047344208ca5622a0dff0e14479e20919561691d20e1cc50ab2ff853173cf1958772f0a835a5c5e3c43fc838a75b5dbecb2f80be3328039d1affd8dcbc98ec6d06530ed070f8b9e314dff9e341b2f2321c4169ed8546f8aa157027dbbfdd9d53ab1cff1bd94e491994830f3f4de0db726d25040de635e76aa2af6917c2ac39a83fefb4461db8ca0baf1f477af8d1ae3d39be931cc265c73ff1d7d0eebb2a11ffbe970d0e8342407ebc13b75532d706b480de62164c1a8b3bda1fa4edce489869cc45e2c75f7ff0e5e348eb76ab629d63aebb7d965f075cd9422c35ae743bcf2f3fce675f49a0c1f48283c534b2f0c86f7c691d87651a5daad4eafb817b8a62ebc0cc53f552a1634e1d063d678841a45ce8ed6d1562d1f98188be1593c7ac388a031ea5cb7c1b620a87fa685f69d57560abe30358d13db048ab0c150d2aa930cc32abe84a2ffe21049be0d57410112a7d037d51d5413cb70945eb9f5173b9788bbc61494e1c76f447daac7f807035aee74507b5e39d279780d9f952394e7904ac3d447fee787c5d5c1))
(br 115
(br 116
(br 172
(pk 8 14 0x7f8a95898313d9cd521cd0351fad453912da707afba1afff31ce642df388ce92916deb5aae98192d73a9ff094b6be4636b5fb77f909355bafec6ec97d8382184708aa1184bfabfdb870a8dbe4a76ceda5fd2b5d806b0f6e64e775ad57cda402294af0c5d179c63292169ed9ce2633f9cb70b0e732dffc9fd9ea0795fb615ca8fe57c73b1a16afb170ffcdb4277622f390b235e4af29e47fe7274426fbd8430b5a8a3eab55c9c0aebff015aee7cf2ff8427cf2a27078ac9fedbe3de7c0536c383c8a5757f0b7da41e76dcd1484faabad3987a774e5a83dfe01dcf7f0c3eecf4b3dce7cf97ccf03cc443f77f855a4c1e4b7f9ff44ff573db7c75e792bd9fe14ae7d49b)
(br 168
(pk 8 12 0x1cce6edb15d8ffcf9da9158d3db3a18b9d00e65cd7f0f4db60389f342d6b680fe695bc1ebcd6bba5fc8aec6f088fab519cc0d799b00e351bfb7cc039d460e8d81dcd838f3b6e63b67ab43d42dcddb3f116feec2c58532e459164239461e2d6d168e5df3a2015d627cc6e2c06ab55f1cf31b4e7599f1dd71bcf8f4750b0de9c74dbcc4e523a196d561478a4ea1b7987559499460b61fcc9ce86d3d1691f3118f68f9f6da48588b7f3aebe75968f1336ef3c36803a597c78ed9d6114be08b6f36903f99d9b5a1b390b79bfc12f4b1cf31b4e7f96cebee1)
(pk 9 14 0x17a3c218708becf6870a3c216f053d8f2a6d73dd9db0692dc3db216f05398de0bdb52316cf6d07222cf432e7a75f59cf45caf9cd14cf17c18a2b1a039163b450fcfa443b3f7305d39766c365ee790d3ffa21d0c8b9ff8e96d143aff2eb783936b786dccb67d119ca2e13ef07317fd8f61168e56e735bf50f9761ff038361b01f0ffb7d1378836ea0396dd212bfc740ede54369ff441e4676363a6d03ef10e8da37ed661dd71cdb417cdad1495b98d8ebea28faa6a27f9b368da758c286bbd3b35da4ac7fbe9a4ad4d4b984dcec6f359bc86457bfe2ba6a4ee892efa8e4e456439fa8d4d8e68b4606d689f31ec6b681e8f07bb6d3b9e9c76dd8b30f160b5ced256ef3ccf52203d5c9f083ca73c76e685c5ad1cb687a2dc23b077af6ea7d91d95d3cf45f07)))
(br 112
(pk 8 13 0x1a555ec1db78e0916b5da7071b5ec75b7bd9b0dade18d6f0f277e50eb6f367eec1ee6aaa7596dfcd8a4b73f7b16e77e50d2f345bd77f771ca8535ab607a9cb6b73bf2824732df3adc1cf70aa7011093636bd6112d6d4e3ad6fbf36f3071929ad150782f952d6d03ca9b4e07935f432d275adf7163838c8a8b12aafb7c0c7e67ba3a99483a02a69ca825bba97cd6239d296234d68523a9df56fdab05639ac698ff0f2a6f5e9dbc2ba6b70b55a745e8822eefd9bc60eec5ada8e0b7077645c7b5ada7a22f65a416fba8fb2af3398116f7b1556230fa22c7072c45b83ab8e15f12ec57fdab45e985327977a75e15d327048d7e6a0b9d2263782e3c088f5f1ace51717a4eb23dcbf609ad15553677)
(pk 9 15 0x8ad12fbdf37d56137fadf2f5510842b7692d1d6211ed2116969df44209a38c0d17d6b79ab09c879d11afc24218f0a2d46dc691dd7085fe4fcc75f72f6ff723bdc531b6681e6c1b53731c71efe0129b340c1569c751007aceb2ed3367e541c61ff2f1efe759d6bf88950b8723486d5877443c6d08f66d9a552a0bef80188b1a395500d1c6c6929c7175ecd813da12a1db6953730308b4c46973af9b4c729a2e11c0ff5229bbfe1298252d7251dfda40d17db1a4637615d3590f565a70811166d084498dd8b4da767ad2085d8f0335f5a392e52f7f0345f3f7008871a150465f758c6bb022540dff0825c225bb6e685950249e26bb6ff04812becff399c8cfbfddb9f6e1cbfbd80fb8f361369b984d0e443ec4d302a85d9bff7bd16f3b8c2c63d0f4ad68784bc6949b4553795b0fb8aac25fdb51cd7dfedbb003bfb69db76536401a6aaf8795ad1563830a2d6b78b95aaa7704f2deb55fbf311c59edbddbf5f2f1db7600ad561bf2f3b5265e462dd6f7d85170cbf5c2e2b558f4f07)))
(br 112
(br 156
(br 135
(pk 8 14 0xd0f364cf633068904add7ad90986c77ec276e64190943bbd705dc9db8d9cb04edd17766d0dfd2dc08f311c8b86933789e007dc1a4e8b267a068556eedea88be6ed8b7050d8e6dc1c6d0272cb28bbb46354de76ddac916f747b7322dd6517273688bc70d0ee3803356d2b663f48d2eed767a4afbb6d04bf48bf8a5e38a0b5919d8345bc59187289fba4b768b872bb45b69e819d042ae0ea09357dfaaeced08ab8e0f45a5c8b76b7959ca4b85bea1eafaddaf27ee2b739d8acef568f301ae6ed6d1da2f642a42ce642ddb76edb32f805aa0366a8bba4470117daf1daca2e4cdad)
(pk 9 14 0x151d77ab42d6d3dc5a8d6fd01434551c387a2bd7a471e75ad77402ff3b3b7b6008fb20bbde95effed1da2b353b6b157d8baf5dd310b3d768a8537ff695e3d97c9a8088bfde3b4af282d587a7885ebc05db640255d23eb64eeaf1216d67a760f5789deb86de6770e4d681e2a270f267a5353c4e1d59b0e68775690e43e0dddac6ba1ddb0449da7b32209e3f8f478a8340d1525d6e7ac3ab1bcda45ec80681a3cc7ef0080d72c05aa3cb4283ce2f64470f4bc57fd8cc3c095378a67d64198e4d6ee86f5d0f4c871b4f6cc10754e58ed2084b0a2e6f0543c08d74b0fa66bd9378a1b5cd6f0e0f5b98a4f18699b5dea0278fa6eef690e5bbba2d9eacdfbceac1f796f047b4c13dae0d2dd945c15a60cdce4b320d39936b89ec18e1e9dd4390e0f4e41b27a5c4f6d47e3))
(br 166
(pk 8 15 0x1f566c52eee68c3646b32a0cca8e7775fa5346faac2b58d3168c52d1254acdebdbc1ff4f5936fa2db48a6a46cef14765ddf5cc14ffbeb9b4a314ccc0ff4c6d684b4d2353c25d3730a26535b7d57411d9777f9b1da31f55a2e7f873bbaa789f35a0c8d3ffd6548a77ab276bbe28872dff2cddb48a6b44b8e91a8269779e6faac560d69eaf878fbc8f3087e6774fff5aa63ebff8ab26f553807896b45a9e9ab05b534fc61dddc13cd5695f36939857c4f98bbea85ad21daf8a7e6f540b529b9ad8246cd3ae1ffda12a79b11f8ce41d6eeaba62582fd7cedb102f9ffab9c662e85a99f9b5b4105aae9bc61314fafad1d9c9b45e381debe821dd7f556979348d5379a54fbc8bca737a2d5f37df7)
(br 116
(br 191
(pk 8 12 0x10f1cfa3a1bfea1e2da707a7d43c8c9dfe2c3ea4cbc9c5e2fdc1ab9138bb91fad3d65390b1ee458b09a7774f51c8b5e89c39b5a0f49adb5da308c6d382dcbb9dca57d0b774774dc722ccfe1ddfe5c6d1b015b5d9dadeee8332e6f47eeb5a4c1c7d5f4a7c18a7ad1d6d4e2773bb4738e9a4ca31d6ee84e45ed695b1c0ccd7ea8e1e0f36a0c234bc3cdab5cb168b51b7fbab)
(pk 9 14 0x14bc60654a30837d5253cda747691177ba396e78cdf83faa9b31f429e7a781907f3a9a78831b4e6bd7870fb4f149b51fc63588b291e7d774d90412d654f8d1e28348f6d0f4d89df44ee709eccfaf7ed0884ee75276b9d671deeee8e76143e28c29deefb4f835608f14ac0d571ebc2a5518bd8be2d231d2bed7d0ae9879bdb07fe40a835bfd75e53419f906a6e5a7520f6ca9d3c8c7abb820be8a6dec95977a69c745a1afeeef8a3c61eafbce563a8f051703ba467b2ed21edf5662d34b15ca1ea41cb31f6291ec2ae0c297d0eb7291b093b30fbf5611e91ab3bee1598276835ceaf160c2b14d9c1f8c0c6dfeaed852576e8ce811fbbbe29415212d1aba71d6ced13c394c06b6a31dd5aac165b51c3813cf76bea45b9ea2e1f98b9b47a69ed7ed9feed9b8e25f36ed94f6df714f831cb1b729b53ad690f4ff11736adddb41c72dc72daf6d4e743b5b518ed9772979a47f760d0b0d6da8df9062b28bf89be2f50d23dab95a6cc6ba1cad4f231ec8d91ed523b56d1720c6c419f8361e3853ffdae5b063df70e58797759af9b1e8a4a7fbbfc1f9cba7b5e1e0d3e2bb))
(br 111
(pk 9 16 0x1a2709df409137addd235a8b83f834a0c3c7a67ca283f5068e58f4e0b40fb04fd0460e7e02282297bbec083698fe2cc0a830e013e7e1b83a82d31c7b06be941610fcf53984396b70dc1cdf06ade8261047ea3df6d21fadcb769615bef0616ea61a5e8eb4e9afa3d9d7f506befba7a88dd66b12504c2e5808f4b72381308687bf2d9c19d0b44bc580f0701af62a8c46bbd306452db1e753b681d2d3d035a78ebea73609b0a701e1ad28c5b06a230692f3d5844f28201f60d6916ca7cbe1301a2cb706132da5a77d0f6eea9e07a81fbbd626eea9e6646c2fa04bd9dd0cc38cbd51f6845a56fb8777ac227584c39413a73887eb13cd20efb2a2be74d225c660b0ec26913c351883eb0885b84f6d0422d2b63f31efda3d2826f06c380c56834f5172be1fe096d49ce127a30db18f4c3f54c489c3969b02bb53f28c4c7bfec2c45c068aed51899e81285bf4dbdab46d01bfa7e44cf442fdd1e0ecda40356f1c065b5e848154fd67abd419157d0b0d156d462dc3413ebfe51f786b97065dc7a396d78aa742db6ccebb)
(pk 8 11 0x2391c8ef7875a2de0c2783427fe418363d982836245b7307838e3b7fa870a7fecbeb566037efc1c2df078ec20fc79143499065afd078b60cfd4bdffb620eccb4f56fdda4291b3f1b40c0ab067e16f8b07f2a91afb36d18ab27e6d3853daeaaf6b5db2757f9dbe3102c5cedc1d981bf6b7d7c50342313bf9db1d0366d31c004eb7b555a6d3825e302762ec26aad31f995)))))
(br 116
(pk 8 12 0x1e993f147b342d669481c46a63620c6f14b59b1cc53e8876b8f4e0b6e7e95a878f821b406c38e9b4e3b9e3f4b99ced2739d461114fc5348edb48dad878e0f1b4a46d29634e5fc170b59a7591a1748ff6978c67e1cd88cea98e6627874a48b51314ff7b5a6cee51129b0d9a56647fe599979a566c6753b78188f3b3b4b5fe8c76470ea41e7f8d2ee88bd57291a2da7722c7611a5ae90537c88ec8d770e95dc8dd436695dc0f47fc3e9a48376a5775b4e65e2665e224199790a0caf34bd306cbdcc27e305b07ced2b634b9b2f32f34ad89ffe34737a46797b5cd71834dcfd3e316b4a300573d3e0c6f15e311b4c3c73f)
(pk 9 13 0x220587007b7c61bc481e7aacd9da4618d43d3126c1b12a7859b795d3f673c38571cdea237dc68fc67219a05068cd0eae986681a2c4687421be6a0537ae812ee6b2526a3d206ba8e983fa7d96d1ed0d1034427e43b1af61416b18f5860409f4b0fdb79bc53b80776969167ba7f6d86418067bb34f8705ba0d6d9a1ddfcfc283f2166bfd0e477f5d1daab34ae5ba33b1365cd789a462f85f60630cf4a3ff1188c7b0fdb7a907b17d38fc284a10fa44fb6f0ae850f166c3f36906842dbfe0c6efe0894d1bd214c1bc6a607eca65bbfd4de9c68a62f94cfc0d5638087b7fd6d48f4d3336387aa608549ed86db078a11add9a1d237b43e33e8184703849f71a20f15be7d871e3528cfc1201b5fd84b4de3462b0074c49d6f39c1)))))
(br 115
(br 116
(br 168
(pk 8 16 0x7f897379756a912d47d0b0c2df1ca5ab481f694b710d2ff32390de578224b0ea7cb8e5774de563f8434f8589ad6d3fc318537c7c72d225fb725d8d2e9bd8b825db7d231b958bb4bfd6bb1852c325d12cecc56938464a4bb77f93877496a8c7694e47fbb0c614f79e23856780e4b3b9752b79984975a2d0f92d47f12d61605616783f5b1c36ad6376d20f8eb4b3b0d4217362edab55d312863ae42c7896abc8f831d7232539014d7bc8f109592d48a3e18896bbe2ee139692dcbc843263e5b87cc88cba73fe0f82bedcc5d7910af297ae1bd86f2729ce80e552b798fe11b0f30a79958b696b41faea7a612d41fd156e63e6264bff096b74b51156e63ff2dcad39d7d)
(br 176
(br 112
(pk 8 15 0x6bba864cbe75a9e1159a5c48be3ce1b7f86cec74b23b355eaf52f535e664591d72874c439b9577975b8ef39770e9b518e414f8b8bb48eaebbd2d8f113761dad7586b759cb7b1e20e3260e3a19b0b7e923598b626b2bd3aa1896b26c6f8d03536f3057cc6b4c7116b7e98fab943cda5864739a8f398db4347640af36926b4dda906d79bb86d77ff192038f2982595eb0513739b1a801e5f0886ca7e3ce5e46c4638dd5383b26478d0e53bbd60a64c68ed69195118ef3f36f)
(br 70
(pk 7 13 0xe73aa917d4fa9b50cb6bc86f1f7cdf2d9bff10a017b2422c39d6e68453a767d4b68d06f43df16d91c747d4e9311fc5ce2616dd882777ff0a6e673f14bd22ec5dc9694741516d0d2cff729be5a73f536291b2a18b3fe6c76460affa918e746f8d1ca8e1b875d84b5a67c96bca918e7628697f53737036faa356ffe2588c3ecd0cfaada9)
(pk 9 15 0x39c6363be25d14b1a075a739741a639923f38ed775db9b0e1391d0ced488a4543c69437298d04308cf9b7344e3470b05a8c8638dd4567fa861ea22ad0baee81e91e66353b79cc3c8a8ebb8e6bba8394c8ebbde4a437219f55dd756cbb81bb48770e6d1bfe078be2f5daf29dcc0dc5f3b175ce9d1a3b1bef36e7428743a528cdf5634bac4c50c4cb71ee690c05f6db9b376379cc53fc6a6d6347d3b1b36cdc455214f89cf38d29df8704ce676dcc6a166347195fe74335e9118dfa89c62fba8637fd6686038fa82991fe6c8c26179259eb97eb84dc94677e22f98d088d432635d413a440e0eec5fe8c4cf5e6de96a14337969973896a5a1be352f05bc6a838641b81ba3a196f1b736381c6e74bd7c4b50ebfdca4606e8c96a4e3c6ba8745def4ba4b539c96ab62d358454fffc68ba1a46e4b52ead8e63abade9b84b0d79a99cffd4a30395)))
(br 172
(br 112
(pk 8 12 0x36b7d845c2d45c7935fe22479c3fc15df339d90d2e6ecae99feb274cd7ca18e914229fa994edca67f93f39aad00ee7165cd6c9d2f0fcb167dfe4eec379a9539c070e9351e64a6b436e72a2fc9e08dd654b5d8e6766aa65dc75172986e3aa0fceb6361d0dc597fad374306d693c681ad316ec877ee86a12c4fd315f7d56b7c54d9f81e393a2beff7619151c9de61ce0a975a7396bac161dbfcc32ac2bc734ed39aa9)
(pk 8 14 0xa196e5c3abbac9d96c6da1c387566cc1ab99683a2f86d666e63ec10d6e12dc155b46b711b1b3513ffe67f9b184e47b4ad70119af34dd6e8ca9d16e5b5ab3076dc3c3a1c949b7331f6190fc28a14d6898d9885a362663ce2d8c68456f9c637fd37291cd77a6b68ca9f81c18b3513e637fe7fb5dcc5bb9b34a9d165694a6e8a731b39896ada119543dde6a263efa6bbad9f86d1b33e4e1f4c67ca69ad80ffce98dff81e65ae7f93953acd166741ed72d87f88da52cbc4ecf94abe574cd71486e54e9f537ec5f0a1d16d4c6d683aa47805f3abba9eb87519ca5a9370ffb73a4521e106e1d320af7fa91e2306e76e6d22d94d3148a870b36b4522db4948b1aff293639e5f2d948bcad8070dd4a5016b1e49d3931df))
(br 156
(pk 7 12 0x1ce7657f89154f7c76360708c0edf7d0f044766f1bffc0e540be9ba29677cff01ca44192d37fe8adf841bfa9f53b0f0983cdfc7789f51b4ec3cfd8c21d3be896f74dab514286db218d772b6d389f557dd89f3139ce2df4762b3bbda62ee1e0e55a390fe7d7c9e0aa73bfa8b1e71ce32daa6775f1ca1e6b96ebdbfd9bcf)
(pk 9 12 0x10e72e2389d600f4f3957ffc7292d68696188975ac673b1aafffbb16c36a33dd762ab7ffb2164a69ffe36fa0b703fffd42958fd472a2989fec682bcff73ebdf51461457fac4b1a45cec6b7b18a48458ff96c1cadffd62877c1518ccff8503ea30bfe45b991ce135c7296a8a2f9d0ef788785fde21e7deb7ec1d59de21eea11be87cb83f08b7ff03fea7435ceb9db84675770f7d451183fbbff82bf53ac614a671735dd69ac723bde2761eb5851a1f47377b70e55dcfc53eee37f52bfe0f0d7beb5c728d1453d18738d0a87addd7ea740e5dc3743152ee4b0db986c2807c2b4722bfe12de4637c42b081ecbc2eb8e42572b0953ade0aca6998d29b2b6096a577a61c815f55f0f362f9d9cc6cec3b5a2b64260a3ed9bbff8e7b10f18d2bf512c467654bc87acbe8bd3bb753d71cec6d89ccd4ee7a7)))))
(br 112
(pk 8 14 0x1d8191f3a3704cb61b8e8fef8e53b0dc71f41b9d9d4629ad2396c5b5f1f2757d62d9aec6bf4b71c3a1ba3391640c1715f2dac9db9e2770b6e44d4b74c566ebe531db78fed170a45aae98e8741cbbe6a6f6eb4d1d6b828171a2ee2fb24a874b55a73992f9af7b4c5a29938f13ad97367739959cc6d4ca7773b076a79a868c2a7d569cfc2cd0c8ca8ea472e1eaa1b9c977391b1a54fd1dd2397575f39ce750d18ebc698db8c6492f81f9caa71f6f)
(br 156
(pk 7 12 0x2b7df43c01c2d4d16dfe07bfec007f7be1f9d853623613bb3372a1687f5dd345a43845c935ccf51cd356857589b0796b08069baff653389dac87ec62d589df34748800e4dc689a62eea67e09786f4bd2685f41f773b25c0e4d02fc71a130e5dc384bcfa9842ece43fd9bff0ba76b47205a4bd0f24d7aea6d314d0befb8423c230fb2b5722b436f)
(br 104
(pk 9 13 0x3b2b81c9689760e5dabfb1083ef6429743044c68a96b3e4d5e27584bf21c872df9a9083f8d151743927159aabfeddff8da4615711c48cb4e688cf6632359950a9d48d663eb7ffb2047ed664b42f0ffdf4b17389a54eb1f1d9629a7202a2a916358c176beb7d73e9f5613b01c6d6cd34a85c46234b09a8f5c2596ffe8ceafa0edcac2071d91a6950077612d6e8d3584e539d1d95f21259d9904d52c23f8c23f92db45d76b42e91a6b09c80fffe03f2446972ead00bc97ff911a58b5d9ea30f3073cd1968e6a681cb4ba8d852c735aed29ae61391cd3584ed6891daaf2711b09356aba625c875e1ce5d0db82757d0bb7d783d72f97b72298c9d0eb89c274d1770ebc63136e32dc8bbe84e4424e213fd3ba8420705e3b35e85147ce83f92d660a79a5f4c2ee349cfc01d18c631a3970ae98ee1187fe1ea7498451fd4a17df7)
(pk 8 17 0x1d392d7b2e80a7b4501975f41e4e4b41d1bf63fec818f7646c7fadabe3da5a73a14a822bfe1cd9622dfad8617a9939ff3a1d0c33b6e43f58fb5c7f9091ac48a74e400ffdd5f47188d8d0db0fd61da1fc4217b6d1d446a1a1ff292dc7589fe9a2dac40f96dcffeb18e6212747b29317d1ad4303fff8fd66184b1d8fd6a18e307607729f57fa69f55222bace7c311d7fd8c7f66ca8a18d86d25a284b92d7ea26d7fe747c7fac438ce9fec6a866ca875edf42fbf37)))))
(br 116
(pk 9 12 0x62b2f37476efd0c3921def8acbc596900aeb87e78acbe9eece6acd23efba6e142ba67d6115058fe3774158f6234853cdb4574cff7d1f07b85439bf923fcf14d7cbc3287156976292876e6373fc66950f5c50f1a543ad0dfe33fe31b8635b4a9e9752be36e34b636a987691f01f5bf1852fa6d690666f2b439bd9461647ca829e6377f8fd95ddf4f7235635c73bfc7cde56cd0cc687d71b4f35ff8f1bbae49f5185dd647ce72a66d7a18fbef979332f50c5b130546faa1ff958df1e35f0b7ce5a426df1beac34a3873215f6950e1f5c46df11ab3916ecbfea563847da3e8572f2c4393effa3fa9f13a8237d27be15b2c2bfe145f15965af055beb8568ce5166e3a9eae726e49ff64b12be3721cb24ffc178411c86fe3055bf4c104e6da8e1da4635bdce7fb9dd72f010515bceb978edffb2378af98d338e752a8e861cebd1fdd5be739d5be8c24f0a6bccffcb7dce4d58f9d)
(pk 9 16 0xed003bf224a609cbceeb82da33afa19b5c69396686ed901e4151a580645b27d5b0c52b64d201be84ff8153effe355f046fbfe279d63357c76f5a82b614235beb8e514e84b04bb5d6123f96c7c72b73a8c6c2b091c88ab73882a39a1ffa33a0728c73a3a1a5962452d9df1c2c43943d7f183a87f183acd56e38c5ea46b733a19500375075db87f1d7adc7ec861a3b21d5acac39283ce8cebeefcdc2362d90c31fcbc6c26fbfe098da587698d5f332a3a8f827dab1b7b3433b4b12dfb518632146fa593fc451cb65ffda8e861046322e18543eed4607ae1debb40b63ae1647c87b49e5e17b672f230f8e45449d12ec31604d2f2f12e2717987f8fe8b4645908c2635850f6bfc9e5e7410e5e0c64d087d19d7df76f1f4743a3488df71a349f497e1a086e8275f33d71cac824445c4d4cdfa1b14a63a0319297091af89d70474f2dc2d4ce6831c3ea31598a3b0fd6266eac8b343768123f8ddb32e119a58d59265906fb4328c9d0e381c6c68d27d464ceb291f42474d24c47431fd66be6613231651837ae265c1d7c6a1a362850f5fb71a08e6a6178eebec9aeea230b2f5f6f1fcf)))))))

def case_2_1_1_1_2 : List (Nat × Bool) := [(128, true), (129, true), (136, false), (137, false), (138, true), (139, false), (140, true), (141, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_2_1_1_1_2_closed :
    ClosedState 279 (0x20140300000000000000000000000000000000, 0x40000000000000000000000000000000402b0000000000000000000000000000000000) :=
(br 124
(br 166
(br 113
(pk 8 15 0x1dbe33fc7a5630e396e977e892bbf086ed1958656fd8fe33eef94ddade08f14424f16430188923574c46fa558d074953925dd1adeac7676d30ab7f0fc611655bf8615a7a6fa778cd01dda7c431c51354beca47727e6e876638a0708fc7dbbe0469e47edf574d64ac74a5cd01cb3da3a3b5bced3bc74095dade9ca633f1d946fa4bae4b8c071736dc2576d9775e921b7e2964e23a04e940721b7a5c656d94ed04643f1a5139e613781294086754d1e15637bed5e1df687e11b5a13bdf14d7efdb9610867e92877f6a11db7aef7c74b925b87f67b51f8c5346fa1fa24bf464315d7e8d5741)
(br 106
(br 111
(pk 9 14 0x4bf5b39e33e8ff271ef5b7d9cef05da7278fbda8bc333b51793d33dca7a7678e6186fa68e4727c393c2bd329e7b179b0333789a67d079961ac7c5e0fa6ce92943889c2575a45dbf1ee4efabf0ceba33afcc810cd27b45bdf99c4f28efe266338f574d876bf33498bc76924c88d7e3fcd2c933d645eed0e9c4ed18f887a724b39be5715e9f35ac4eefcce38970795d095c9d1c06e68bf8ec9339e50bf2364a3c40ae87338b4bfd7f1c393cce2d2ed1b6fc081ee6da734b4933864cd77687432498913223768e3095bed7233135df1321312518e3113fcc5a91b48670880ffafc9cc4310ede97e5ae47f1df17ea6a7dd80147ff5f9269e7fafc92fcb38c93b4638fac1b6729a9ebf2fc9c25183993ebe9e468e47d24a2db020fd354e05e6d9d922329f08a3443b536a76fb8e3c2baea119997e4fd60cebfff78cc84ece197d78d2c19a50c91adc97ae9f687ff6927ac23442c087b2493e04c8ccfff14f2b25399c708c7188e3b53d9cc4495f99eb75cf)
(pk 7 11 0x324dbb48e571e9be19c3726fc9d3e198332edf9ed9fb42b87adeff7c2345da66c05bb4920124bb0c94e6d9d28900cd380b494a4df40c52edd4a46193a84d1dfd3e094d60b065da0b0c6c9278e664c0f5dd3c4c268dbad2298de420b97062c90c7b7d84a874e4702c31a493c702e79529f1ed649989cf))
(br 155
(pk 8 14 0xb34c0b00593a52608698de334ef1d90956e9c963d2defc9a3cf2827f925ee4c27467f9b0463dd682743aa1d3b7c09ffb3e14666c1f04c8c15d4de9d259c536f6185b01a2ffc0f42933275ea64b1eba9bd3b3885f218d746609297166d1125533ae13bd580d58d65185784c230d34ade177f4add400f2edec2469d70cef0cbf494465d39bfd656fda7e18c9384196b2776b7e18944b64165dce5230751b2585d49d5e2ef7e4e0ce5d6f7b4e9443851321c4edc4e2992d3afedd1e78bfc24e096990c8b270ace77894c2351089deec61775d72b78970d31858c4b8f03e1d5e53259579290e4a4e3fdb082721c384333b78430238621a1c2ac3389a5a9a34965)
(br 162
(br 112
(pk 9 17 0x1d38a94f62664667518aedb8c091ae9558c578c6abf46de434b94c5de99af777a0982fbf337372d465230eddb6ea14d5a5231291b5f14d2f1f6fb1afb6dd6e690c564ab8ccd2e1b66f439d441230be231a86962bc7b6c12fbc509b4bc7737b4c89e7684c8c5376b5d298a8dbc861323104c8c51d91b175beb98a47e975038ac8c6bf9a9b494cd9cd9c23672c91b48948d946a086990c562321bac388c35c2d325ab71029bbaacd646fd056f218732f4dbf4db4a18b5fdbec767333a375c54e7f9c43275a4425b17d9d58c753626a4310fb054e130daf6b16e32b6cc86b997698a9f6d90c4b2b6f140b97f624ff632193f6e3593e5c69c28ce3619e992d5867578aea278f85ba3f1afcc578d7e1903a133962198ea077b42283bdb1fe8244200e852b499c989cc60860721ce29ccc291675f93321090dd55c7)
(pk 9 15 0x6d7e2498a69d58a61a50c7a08c811324ab8c61db8eb3161a50d889b619c447332b725268d9429acf697789aca369044437184b86eb36cbf5346cb5789784be2f7b84f49e3c6289e02f25b154fdd0812c4f02258ff72fced8a62bf422bbc4a6c942386c5e6ca25f8d0990d3357b85ec5e97bdc798a25add4fdc098abc2014959d866b82e29b60f8969886fcb2a65921461652c9b74ed5fa9a5cbf59216e8969abcf18d841190cdf9314dac3db51af0fa63666af23864e5276bddc12f0b62279bd27760c5ae72d303e4eecdb58e61ec97e5286c2736671111efc4e6c986d1c7613deac4d99f143b7ea7913879b0cb2ccf4d29b611c47c65dd649643c91cd2b38e6ce47bf268d97d86713461ac3538b48dd5e318c3f702048fe844c9ee3c7ee848629ebb0cce261e3538fae33a330c9b171189db81c467f92d9dcca6c64d427631c25a7977735325add18f8e318a7178d8b8d7f8a99ad28d646ebb70aadd4536183c8619d1ba878d2d8a0e91296990c46ea844611c3850ee82d31b0169b390d3ab0297ac50d496564309c87ee61862bba95aefd21a10c50535dc694e499c35e2a51321a3656f))
(br 176
(pk 9 12 0x13fb6f8edbe678bd94ac0ed1b8b295c719c6945e7fc5e3d3671b9119179b0a4593ff1fdb28219ff1da48f17ab26a4404fd9aeb86ffeff891d131ad4f2342eebd32eea784e28f28189f939e835a3548a778c0a3b3877ee4ef1a38d2e28dd47246dacd3e0da57b86cc6c903536d6245ea99b697234722f298d82f07a918e6425d318d1ce97745e4e6dad94233ab2132339592232b10b4653c8d5b24413206d927a5dc494ce91b5bad5e1c43dd799118db0e2d23d2619dd5582f118ff78d5bb4cbdd224d4b71c58c179fe7b633fce2ee91f9fc33b74431958aedb91925bbb11eb8620ad6ea76366309f3b58b353a4314363563ff29ab245b65bf69c672ef6e09086ca1b0dde9978bfe11bb6e4234a59edf625fd9599f1862db6104ca87629646c79b91947a591bc5f63b328eccbae2087ac56b0a9c4fcf)
(br 190
(br 71
(pk 8 12 0xe63bed94acce7b0b933c3b2a7365c80bd0eca560297fed94ae383bbe04984de89be213091d9a88627670137a2667f88ce438e6b89a9ed7038c6f2826d7038f7d731a7cd7adc943d3a140ba8471b675669098da1c05533221ab652f48ece04f031f9bc5232b3aa601672f496a65b3d299d61c02763b53b71d5ed720a6f1538b7f60999d6e64085babbd533d0eb7bbd125eb3994b7478b7f9e0d214f5da534a14d5c9cd962a6d30e02f07ac9265737477409ff0ce1216ffe3be09c6a4a3d1924c2a1f3cbf7eb5c1d5fde890864c3a4aceeaae821c93653f77262317e4d59bce99e566d86c370b15d7a5ba63912bbdeef7e240cbe214964c12c295dee65bc575fa98ae4af797cb7ed96af)
(pk 9 14 0x572994ecb4d04311312d4c74fd5310c748d926f18afd36edd4316f8768dd682ac2b3aa662959c4ae6c1b7ed724d94a6569710c378a299b2f4ec566f1538a7d4c74d25b4608dd69f6e825e9c863111a98ebaab71cf07e7f594ac57363de39d2b91c04468f59e5c3199d97e573bdf565e95c3f25a2f37cac1797e7b694bdc45fbdf998777810179c5ee570762f01cd2351a4437fce3b29319c3bfe5753e0a2fc987e5ffb9d095d6046d9d9225758e243766f752f54c0dfb24f9bc5b3dd3c4fc506542c5d6e6f0dbf60bc4388fec4d94db769d6fd37874ceea769357fe0991818fc766bdf1561ecb927dc73c473aacb3d19da07a4c6f09b74f809eae3dc2088984f15cd7be105c39070113aeac937ab0cc854c2b23db6978660f4e29e2f719e181066a68cc319a99b6571c2fe3a30c919c736fd9d6fd0dafc8ea68d2fef3c210eafcfc96a65756decb5799))
(pk 9 14 0x258b0e025dbe338a31d90e6f173cff388dbc62712fc638a1642fc74fa31be5da0b087a9ee714b53e8d28275474c044d6963635886dabaddbab3f1559be56086dedf767c83f5ef8c629afdc72e37b5cbe2ecf94793cdf2b8bcb9039b4a37e39f237e39f26c983154fda543a70435b46239190d5e7b28461c57e8cf6766de2e78bf724985f931bc26dd5e0ee9fbf03d709325120ee92791eb86535f9b786afe48bf3d43df0b7cdba7c78deeabe995dda968d1eea65778d2cbf3d4763c74895d7f1ce2cfa7d18f181ceb6bbb1b78aac1b8e023781c2ef8c8ef19c4f19c4f5bd1bc0e4bbdc5e94039ee7a8062f00e5703fff2bb5c5e6c619f97773574711dca20a1bf262b80c715fa5ef88366b264266c7177df8063fa62b0db36bf4bc2ba60413460353a4ccd1b36cb9a291c3f7571f081375d6dafca6bf72ddce785beaf0d9caeb5f81175853ac3ca4b6b9db78473bfebf26acf189afd1e7b299)))))))
(br 172
(br 102
(br 106
(pk 7 11 0xdd17fd6248710b74bbc37eb690c9e7044e24c469199c4dbb4f86d4c0c48d03e3bbc870c29bb29f7f626726ef2ccf4f8a789b3a9e137e4667d06cec929bb1f074984646ddef2d9c44bf0749a3c32fc6b8f9cb01a618a30894f88ded3cb3f24622a7b386ab)
(pk 9 14 0x1e362d885fab672c8ac259fcb1e1a5e362f96216e82c7c7aeec18d8828929886fcef33ab493cb06e0dc7846d6d721836e874244c32420ee79013fb848c87ae6b8e918bf262164d1db84de58f322fd63e3086b704cd7cb0d56ae3b3399e1b81a649aeaf1254f9300b87fbbcaef67463c7ec67f2c2618c17a910f3f43733846c638d173e9f216e8320d35e28cde9cb0136b35fd3169e6b9d0d7e58629273afca6314926be58690ed73c63f84a62dabbfd10c489822d3e5f916ef72c0407f5e577f2d4d159f12a1e2f1ece5dea7de58985dff8b80841c22b960301310754d77a2b3e3d9d1ab1f048fd7626d2628227c44373c88cce12623e092333c1b58ce461a01658f8c7c1889629fa7c50add4da5d8248fcbd70b8231153d2ceb19c44433a2b8963a3e098c51db8961188bad867479911a2fce8efa79fa244c2ef72c7c3f3778f676b177bd231670c69e39e7f4954f121a065f14ddd9963bff40fcbe65d31de283b3778d1ebabdf))
(br 182
(br 106
(pk 9 15 0x1a4ff097bc2f9212fe6ce2b09bf2bc6fdfbdc95d894392308928eba799e9ed76b0eeb388abe7158e4277cef504bc64a2357ce3192919db484efccd9206e0c0df18f86d9a6d44de48f1ed79c230d26efdfa34738f1a567998904c977def4f8331226d2131924e95e335c8d5cd27331386abed0364266e1a682b64c18731156dab9233a9a51a8cea70e25f1f397799a78ca7dfab17e5756668bf572f875654d7ef199b86b27c3996d5afcef0aeef674e7c7dc364f067564d3bc1988d2befbac4811a677fbef7a7c4e75ef8dfbf272b99ab261e3564e660f80bc8f6a2b3491c3bc7cf9f5b630cc369234d19a94df78c34049b4e779e6fbdc9c5fa999e5f39e51a4ef70d679625333c1bdc9d2ab310227397a6f0fc65f8f73bcbff1a11cebff1db8f1f3af5febf7bd3563b1b09afc8f3cf195dee15efdee4ce678c93f9eae9f0479e2b933312e1b499)
(pk 8 13 0x6493f859f57b15e305c1a2453e1a396edf9ce30df816649cdb162b7e7314c60c5de63e35886a2f31433e30f24f83505c2ef0b06ce9d58dd2b268660d0b86d817615b835eeaccab8561c824cf06c945ead2864c902d7f57f381f231567fcf9e374347c26824ae827209db839714ca6dc381f3bf1994e43bc2bd0407106b6778d41d3bc111993e62348d4f0d5664248c343c78c49c8c8ac5bab32f336c5e9caddd8170343c6558e6fc278ef1017848b6df53b433bc6af9d280bdf81705931ff885336bbc2e2c5eeec3bc941f5ff8eef391ae39b10e99e0dee3b1d1d9622d9f8916e3e76bfb753b13be30491af7670d2999ca70653392fedcef5663be02f7e09edcfbc5796e0e98748305e0bdfab0c9be724eca02f7e25438e71416cd))
(br 94
(pk 9 15 0x37c1a5f92b9951147fe20d8fa0c1a43114ca1b61fb8c9abda2f2ac600599f9f986e542a2f27786e737e19f7c7dcb054992834bd1b650720bc56682a1fdf629941f1a41d4f6ecd653bdee1cb143fe59da1cf961f1cc93e57c6c66f9c835ef7e20f3c55a4cfa7c397978a3b1cb281a439947c4e832acf162fd8a62b5839bf53e5fe2f6c161c86fb34eb9b2832dbefb49de0f86ebbccacee589f117be1c8f1a9f4f163f2c33f14241bb2dba0cdb071b6d827e2dec5de1bb3bddcb2a7f80bb58a994d8871c84868720bc566fde05c1f650e4951cf337c1762df87c160e272ca195da46bf4e6fc5f91ad254156f8936cef0e41a46c50e410d2f9ca50e48e83be16e4ae7468a39dda73be3e06865df2339bf0e777909d927dbe57c76201766b28439b78a3a691b51b6b0d70e1a0389f2ce61f0a8579827cb0f9b5de37cdb1bb38f)
(br 190
(pk 9 14 0xe6bf0aefca801ac20b0e6dd338ab094c897dafd945622c3848bf65f78acd0db0f815126517dcc3e6c13e2664620ad65f97ff1df065d627ccfde47f924c889516e987cbf1516ffc7f93ad87c6af7a7d5839950ead87c355ddece0ad3348abc4d5c5769308afae07f7c3b6645f573a5f857edafcc93561ae6432ae6bf6c211432afed84db2b35c94324f7d94d87495be6103e65bfecdb2fc6b5b2821fa66fddead9c6e231ae11034225453c377d59d0270d56750e21c8c460d2aaf3d9c06e673c5405871503415be0cfb54386b7cafc40a0df7c54334370995603436661cc257578a6d817f77dafebb7d82e0da9eaccd157b0d0155e79643e2a55ef7f6df1eeadbec5590db159b6e273a621af7c15ec0a76957b0f9173c1d4698a3aac37e227cb)
(br 198
(pk 9 13 0x6b86bb8713055621c340d054936c12118dc7558adaf6e439ae46ae0c78c7449e32376068b71d12653befce77c725591a1c4512128359e243a44918994c45c536e1f9c14cf21c456536fd9166b9ca461a2b3286d2d0b5dda57e123a1727be3e049b348279918df56248fb9d30d9c92efed7be6130cd1a6d5bfdb7fdb1289918266621dcada8929a553e5f37c694bdaec0cc48e4726e6abed2fd1be32a1578fb28abd6c0d1f1201b9d091f4a07d285c1a30c27c6c51da518777803b2bb3bce77c1b12eb53e049b0defc07dbe258bed4fbb6e876945dfe30d0ec8d0824a6c4e79529f0a6b64ac5e71273e18a7e314d2f91a27c68a8bc7d71868a624ec1f30f5c46469c9d1f262a9e469af2f86c97db5483db89f1869c95335edcd7832fce4efdf0474fade794a6465ff6cdff188ddfc44929afcef72caab31)
(pk 8 12 0x49cf16ffe0586e43c181dffee5ab314afcb5b06ced94720690643562b1eeaedc735672e5ef81b899a4837fab9abd8ce33a9ab349decfff02deee58a6ac76d2925415329b606ab00d93d58b7f1bcb76194171a558a95e3a6c3909b0ab3d951bdcd194ac54268983455d8151b9355e0d570b0e45485bcb56653a32958374f9536c4f98a1b55e2a270b3b61ca3329d0cac53643c19db2a6da157))))))
(br 154
(br 182
(pk 9 14 0xe2069778484f3ea3e595dedc9df80d6f81abaac13374bbc34240913f06ba17128357e1d59692a6c6e88f3dbe5fb3dbe241bdf6537c35ef9df061f0b60757cae1aba7c449adb0eff47efc5279f92c7f9c495f834ae04f5dc21b11a3f6787241c07df32ac284c099905cfcaeac09679941b7d6e7795efc1f496906d836cfc2ea34655c9dfd3e0bdcf25762624cf01719bf2f494ff3bd7e79779de7e5ebfd0696ad9fb40db2babc0f8ab88e939b87156b26549049581a0b8caac09e13279557164a826172ba7cca3e53e194253e420369f214526c2c6f98ab6115a7c84f42ba16536cd8adaf5b83eb7bbc1913c2b323d2df7cef5b0649d2175d0ace8a8db324c069b2ef034caaeaf0fa85c7cfa9b4a935702654db175beca29f26329142aaedf36d5826176f89bdbfc31ae830fa50d787d584f3a49ce2499c67199b6461dab1b6661f3f14362c86c855da4ce5416e749b4b14365b93137e1089629b60b)
(br 190
(pk 8 14 0x3de29eefccf9e2c891b61f856f636d2f0352e8aaf7f578542b890d61b0ab0ae1ac26d90c13c0690c547e6a07c288a06ab9b62becd97a4b0875e97c549067cbe2b7c55866c55e0ba283605e7e0a1a3ff15da450db7ef147e0a27e78f8f7578971b622ababefc4510e8d0d01aac861141a6d8afb36ae17f877a2b1b69617a47ef3c7d41bf627e7cb8ad7fafc549320f82adfed3f0df05562a6cce966f87cd7845bd1fcf24e2fc4051bec305561a6c36c147e4babc6113c5ee1954931)
(pk 8 13 0xbd0ac51d26e962a108a9b18aad25d8369605892df67e29b637cfd3722b16fc10786acef150db1c9864b62ab021a2cb86846cbecbf3b2a926257b116c18677ab55e5b83451b43a0b08a744d8379610f078aecda10e82b0d21865069b7ec54dab8ec67315da2a484b2bcdc560f984ad5efcc3e5d5e20cb6459b9de3145ee2f96769159c7f3c2ce1de876be99ed23e966799fe5afc1f3b2136c67c3b0abc549d7990c6459b8125677cb076571706778770600e0b1f5062bccc576848322c590641edb20d3454af96e46a286ab9b096579b8fa2b8f88a1f07cfc194557bf15fcbabc039868a03f64954d8b213bf5e228a836cec54d816841a0963f36bf0482c362c2be15dde7e6ce2630d57b15d)))
(br 157
(br 162
(pk 8 13 0xe66932c5e334ed2c7b653ea2a155ebb574c6519472cd29b0d594ca98d886695d30cd1a9c7f17066927d34ad910db2be9a28adba68bd0812c3f398656ed15edec34c724652bcb530b3feb4d0ff9158ca6d861d356186ae9994db45fbcc830cce1650ce24cbaf014dec229e794f0d6dfd476a67367fbc33057d37de64ed618a68b2bd7949eb6f9f5eac4b0495d32a2fc025772bfebc9a6ac0cd3fa86212b0e999c2cacd025f8a83287a67d5f8ebfab394cce2f6999d7ff52c7fc8f261812264a6f1fe84708e230dded7f197b4cbdbf137602d37b93b3ebcc25fbb0459caab75)
(pk 9 14 0x1be6f83558a8ace77c77c08837606950a994dbb904ace547629bb6d0f40befc4535ee6fa2a0d6756ba3b20c56fcce24d3068b01252fdd80464ba4aceac56127697da174546d99c037e24021cbb1b6ca1d96e0bc2ac3af5d0c4bf72495740ab8bc2ee055805722b26832acfdddbf1945d2fca8cab36f0cdf7960961951d65dbf7e85febd1709fa2dc575f7eec5fddef2c321d39889530beebd9d5bafb8abdae878337efc5f843619bc0d61aefd5d21beba6f038558ac3eae9117dba9e156bab97d0fb7eca17e3bb243fd455e696ffe69d894c09b17e013780437eae90b1afadcd906b7bfbbab30c29eacd8e8ad14df62d7be89aaf9b56eb23ae6950e30d741b63f66fb16bdf472ca9d9a2b0ad9dfaede5857cc6d8fd0f2e9e396160d9d5811672aebf783ea0c6f0ceca8b122fd4ce13fd43ef75d7b3f30fdd7babb5609d598dd7cbbd16eca0eafb86673b2a271d7086fc1813b75ece00e133ad86bc56ef6732bb569737))
(br 145
(pk 7 10 0xbf15338161bcabdc541003b2853d96267866df5e36683b0bba994bf3b7115d7e07dfe18db07df9d95f7c6db29b1ba6183a8a8efc6dd5fee14f9951b15d8ca3745765abc7c2af032af5bbf7d027029b8602cae4c1d465fbc62fce931bc3752b37)
(br 175
(pk 8 13 0xec34eac762acd9623a8fabc562a058e66d9e2c0426391b616e57df1e2fceedcc657755631afc0fa298d58dbabc2b42cfc7c56ec6d8f1cd5b18099a951b6ae6c3a92d581e7f7e76e3ee0bd263dc415c4d07cb02c0357de677620202de95d863cd81cb0cfdc42722ab329b15f9605c5801ac3b12badd4dd2ac1b9d83726ca6c7d9a006af73561b36c5f87d9401fa907f798d58ac2ed5f7f877a19733987a3e15d5ea0a3b105d5b56760f88d855d5faf1c5e34187c1b75789e1814b3eac24d2fc546d8105962631def919067d0fd5e09e191951199c0122a31f00bb08b7e5fbb35ecf7a20ddb9ac7ef56eb37)
(pk 9 13 0x3b2b1cc09457305eac2b726e2c5f92dd54c2b09062f4fb2cdb25824164c6e928984a1c124a540f157fbb3b49c7c4535898fde501dfab750237c55cc3eeac503ed62454dd29e4aadd40dbcf9916b15f961b7ef14785d4e7df17c59bf70f7ed4b0e58f9f4541f0c5f784b5e988fab21d778242207f1f46ab2a05d42f48a3e2a04d8458500bac1d066e6286bd2e8b8b9e0c9fe5d73c7c09cf6e8752603ed6eaa68c531e19b9c09d449504aec7801113d4ec731100869b871281a3165daff7f1011d6f6941e1a5449fa26758fd33afc2053d7a2fde1f321329ebc3619457bcb928ff6ca6d84392c4d1414a61ffa9ee13099be5ca7af45fbcc98417d4f3ce4f813c2b0d31e40a18df8be05a78a188cfbcb82be15869bdccebc6bd4fb4299b61a3324f118bca8f013ccf590faf03fd6d7e280f1736bc4f39c7cf184fdcaa583f887250a3c4bcca092ebc2506f695a6040a658e58abb33c4525f690e130b32c7c4e7a4cf4eecf7bf3d2117fc8af392c7f5e2164b23428bbff942c960fe4b12febf8b8fd300f8688bac1146960fa346d7f4431377baab49)))))))
(br 121
(br 163
(br 162
(br 179
(br 115
(pk 8 11 0x11fd88bdef1ad84c512ecbd1b8c2ba0bfecda68eceb1b648294541cc473fb5e1e428c8778bd6293a5770873c505c225c162d1c3c97052a255415648a4372b0a0a8a68b2584a256153c8c61e61055631a387a9c505f0f229bf694438324325c3fa5e8c910d28649462afacfd1481e3729f48a371fea51af763187a96b09e4c8a43c1e4324f2790a9558a44c7443cdfbcf)
(br 111
(pk 8 13 0x3dd10c9ed28860dc212fb0cbf79e0aff4895978432fd865974a3ed283c370fde623f4cb3911dfc93595e43996ec4be6b12fba3cf746b50070f29709e1d5fad47a38617bfd35a5a3f785062ecfe112b5e3f3dd62effe459642c6c67f09852f4882997c8843054b0e1173ebb99f67ccb0dafb98159fe90514cb86c385d0dc53098b9fe91835d783c88ef049af2e8d7bb8bc22e7d5f6bd4e14a57c5877d60cb93fb4f490ee4fd5740bd7820e5e7dcf16a7a4d68d3ace76b8bc1529f78ec09c921dd8f39236bae396cfc3a35db5a8695)
(pk 8 13 0x552e9554ba2b52ee1147de79ef2f4a28bd2c3fe81fe14a17a156434cf92f160d59f0a961cf7a933eff08b9f4a6c22dd8a75f844a25eb1452896c8a2521e95d617de7867eb9b35c3e2944cf8f7b6d284556b862c4ba50a6b8710636baf62eb58f8975ef04d7369a76a2f75817da52a011b51017d205a1d16d645cf5a21ccb768e45c2a24d30a89356d9034944bec1e633b550a1486b5e2e8862e86e109a0df481a36c1fabde12e94fe43eab161af64a52680c54e3fbe4f007ac4e020fb1aeba7042ebdaf7b5ce0573c382be2ce5a57625419c8895daff2bfd225ced28ba1b0e6ca89)))
(br 98
(pk 8 14 0x1ce8944ef4e21d389c979d9b6bc6bd3afdcb1e1f39cacb5824615f5652cad71584b2f6a01fd736b2b4d615591332c481165abed1cc6ccbda8c89ead479f7be432d3d121a58a41979a9970cae5bef017f043793ce91e543e0431e1221dd2c64c057484c867f98fef561398e1c0fcf98d954d18e098fbf9a90a49ed564482c1452e7958e747ef3110e123c948ec8462232c6be694734a255ea7959766b8ac44e6b21ebd4aa44d6b8ed29b65159444d4ba88fd93e158883e1e32e8a507d44ded464452b276b8d95185c5)
(br 143
(pk 8 13 0x2894bdeb2052f7be465e7b0b3fa5c992bdc648a5526e10cb59a2f78c9190aa949865a57bab33eff3654597bcaa3e544c3f50ccb9303f5f2a97da33ebad7c59483f99963f6be2e41c8b4526e11587e2ef30f4a12b2c964d649a18ac89935efa203db5161f3922ea5659322c941e0f738b17597f783dfe8b6b56562f15a86b3ccf151559f5f649cc3e658a48cfce61f7a94294b8d8f0963f0f5744c8a5161f0cb67d5b3caa7e2b07aab3d2f6a459487c364a15649f9443cfd1c9af93889c926010f8793a5ad6f61c28e587c6125d54ff2bc93fe1f982b442aaac62281a8f0579555e630934549d1bc87e1284c23840a9755e49843195f2f0fcd4c7)
(br 89
(pk 7 11 0x45e7e10454a7a5af3c25014d09b5955a098ade88e4c36aef1708aa565077c58995462130a3b2925013596b28ed1f2732d1f9d8c7c4787c5dd78d60a07048bccb2be15d95120da838bdda5462be455298e18e7a2827ae30494a8cb27af7623829316e79ef0144494ab287fc5e544b931562eb8158a722bd13253f1772a3e57831cf2e894ab2b5ab)
(pk 9 12 0x565a1402a2d593098289550280f32e7a1815ceac999f137f56e7813e6cf5a0a4444f9b284826ba1d3da322225dce22135de63282217f55e110613126509665b99356ba0e4f6e93e393da0bcd58884dce1311a195145ef0f094983e2554089430d1e0f510ee865b1781716028344844b47ca8561445a6bde028264a175e2c977caa98327a8612ad4d12d17bb32ae84bf6ab02a5d2aa95a828267e32d1717d0ce6ca22575ff108b9773c38299426c586ef78e64b0f9e51da0c8bc147fc41f3b72c765145fcd74a92ee662bb1161e9462a2cba936a36017cc9d1cf01ed756141344c16f93b44e8bde02f992c64952e4cca2907990b9e2689928e726a34e7269339a5a183702ab3292888f4a4f25ed36a0b1ce2c3f17ae95d7867ffc3c283c1e7df0ec5a29c15a31ffc092bcc8a1ccf024af4395d7c19f80f528ffe6783d4c1b9602ebb414a9fffd10cbfe6786ca8fcfb68657388e4cd7853231cf0572f17b3ca20b158485a0917bde0b41b27928ac6d8214fc0349d5b044fc701aae2f2bcc5f6b)))))
(br 106
(br 172
(pk 9 14 0x1e58969f0ff1f4328893b7d828af5e4dfd3e4c872d1d6f74538a7cfdcfdc0941c392820d92974a25544e079d8cf727f67f93f962f7fe9f1e07f969d06944d54113e2667b93b3c7311fff7445f930692810f7ce1c2abdf326a3f0fa2351cc780c19e58660ff74422ed1324f8e5b24c8196b267b45e0a230ffe19bf13e2a8ab17853e77b5529bdd14e0fd35a21e67834f6e49387ff1540547dd8d5856a1f68ac02279c1e876fad050fb4179ce0d876483c077ffc7315f44aa2aae4b92ae7c5dc780f30224a1573461d384effe6ed1d22a8cfde76dce7fdcd883078640ab0140be27692dc89eb0b65c3d2164f5c897050319e64f25c16e56819089ad9e64f563fde081e7bd7363a20c4a320bcf2d4c6a3c3d39f4aaa02ac0f67cce8601e6c9f3e94da99f4b9eca37)
(pk 8 13 0xec250305677af3f35e0dc956bac16f92fc9dee5fd3e7b86e4e96358487c9299bdc9613c7af97bd0cdf2e89d782c98105befe789b506bdc33137dad50f5c5127459916b53e7e37c569e8850f60294ba4d4e2d33e94277fbb5586fbd3361d85dd79add7da7e1c9ff5f8e930334ac675a686462c35dc5e09539dd141d30f4ffe48225d358eb64f69fa98d7aebb47bb964e661e8ef598d44625d6b09717cf7ad283a3da2d43a63399d60ad67b1e2ed110f474e63f1e735375c586c5eac4e0d8bd11255744283bf70d7d67a940575ab118bd94ef1f135a98a6eebd26bf625ebed052fc01da82c4e839b8eb4b003af030584bd63fdd2c6188081d3f71201b7ef903ccbf74b00e98042abc1))
(br 176
(pk 8 15 0x1f2017b5230f0a0ab06c6561734d946e5f9141572021a2280bd79bf271ca22f50e16a0bc783c0cf6c6a4c528d347b2322a6f78b1726baad31494698b49f151fdb2815a90a3cf93de2c3412a7dee2903d4de85078ca2ba7c030ff6a5ee968e4cd8c88f68a963d5f8b9c58b3287b364306559c5377205d1062b6264a76650285793ad8f4c7af0579ac2abe2bfed4d94d81fda2d2b5329af4acf6c8e2ad85b5321864337297c565450655aa1a5879ec97143cd0f322969d952117720306bf032a563a622ac8d46f1f3c3591d6577138705a435b1375bdf721ee9175820e277216fb7e8646212bcd75dc84319114d6b4f48433157ed6ced02c9a9cfc1)
(br 183
(pk 9 14 0xd964ed36c15a5317aa7141e2e5ad498e391ec856a1a8e16a90175aefcb8b497085336b48c0dc525b98b0b4945b82a51c2c3852649714f3fae6d5435e294d8384df197cc5202f9035be36239910f070860d7d4808ed4a3d0892a97be080e131fbc3ef31b995ea473f60cfb2ad31e0a6637aa4658557b4a290da71f08617bc5c17cad8c57c91c53470d8f5486ef96cb80d0d8ef2bccba6f2f0c58bd1167a56a67d2c39b011ac943b7a019bc152608ef9b9faf6df3db7d926b8e1559da4b89a978e4682e086c4db20b413d2944714a3ad82e099f1892f164d05365ca39727bd6c5cf38baf7c5829ded63056495f9006b2a40452f95d308b92ee0bf21de175e7ebd91c4aa682470123b19d9de0129a93ae3e0adba4528e23c391782ac9f205598e3c45c7532e7b83bfdc043d27e6d654c59f2ba09f04042370406f56548f6eb35a98eb61a24011bc502c2c89d658c28c6b317af0c6143180c295e76b2278f78a1ac299f1829795e64698d78a947b60bacaf3da1dac219720a876b5a3da1c0572d78b7ab2b6a40f14c5cb8e719505487b9807ace7ec630f2a8097aa69adacc7cf)
(br 190
(br 99
(pk 8 12 0x4326b2360e933306b9702a5528ea7160a2b55294d94d4a38dd906ee62e820d7738a5cbdc705c1029ad1c9c39ccf88525e986e3dff9ef3e37c14cc8ea6f7f6e5358f49ac2b154d29b08bd34cdd61b75e10a31ccee49b292e0a0f429b17a1eb5cd85a080d32f65b1ac2a2f04051ae39910c9ab0fd8a01593147a6ffc05fd31564d89a721d823cbff5fcb8873626b259134ebfa22e7043a375b8e28b5e10d2c9b14caf908675bd95e3d29dead94ecb3f8b64b9f119f4b5850cc7eed9144be327421bba876b263d850de288a4b8506fde2b2205786abdf7469b2a9cf)
(br 71
(pk 8 12 0x470c13a0d583c90d582a4c14e2945e7a4d585a08ca22c8b329df1798236512653658e45b07161ee40926130b6271e5cc5513111d7aa5441b2760a901cf42ab39853452894054b471926cbe873629d17b81b4effa25b8e77b2fb1943bc6d94c8a7ed5a1c439bc5a28b18a6d828b21cf6a782b71c6089ad8c629fb563d29c3837ed0f8b45384a65873744a2f7ac6cc4145b0c42ab238d9281aaf63adb2fb003992ed4a7e22a59cd7b1c9a9cf)
(pk 9 16 0x99ee3b52974a1729ca6ca99eecb7fc38a6ff87cf0d8f8fb08c38947ba28b379f8a043b922fdf87a18534b1c871be9a514becd8f6944b0f9eca051923e3d62191ccf3c29470aaa4c0a47555cd0db04c77c5510d9ec1c2acdf04712a7d43ff7b916f71cd9f531e2f97093c491e9fff11ee53ad8a7e2fad61ced2514cbe79ec4721c9e31127bdc73e431f733c6c94c1315042643b06f4f4bf5da6fda99701b9e51352086a51d17c5cb9f3be3d819f9cffed175f0a6d4808c263ef5aab0d08bddbfa4c25d4c7239b4a4708f2eb952a364140a16e38362f270ecf17b2e870d8c4870b9f8a1f252514b47264787a188f2e03639afc1c267a88098af90af5eb3e60e16f95e65df86e35dd60dedff035da62cb82f8879e8b1d6c60808de28c11b534cc4ff6f985be1bc70bd876fc76090edf36a4281a04350f5ccbed4b1d7fe60a90a00fcdee455f857915fe1b872ffccbbf17e393561452ea6a4370e7795f9cd7ea43717c9c717effa2f71cd4d5c73bc00e13328d314bdc4d42fffd173f66c361bb9afc26fd3ac06b93ad4c87ff440236f90e7ee39cc6c97140a5eaff15912897ab74d4e7b299)))
(br 99
(pk 9 13 0x59ed3f0f7ebc1667c0653458bbcc53e5e10a514068b017c9b07de635d1945e1520996d17fe1770a97ce081d45ebc08b3ec4329bcb2cf32c9944f6bfe25b1acca5911571841d6c657c99539e29470145835a9562921bbaa191d5ad8876b1acea860d67698f55c585397d58a5174346f222d84531ae56c2356c16822d828d68dc152051f78578ea901a6b71ef406a97b87ecf897cf8ed30a785730e3bee3d8b19f2be3d39e099a9a90a6c6322b22eb06eb90172e978ee9943b5bad18963d36020635e9703cf335214a5cdc23eb37dccce387473c2ac8f0fee4e162e5ad6428d9252885f6118513d9f2c0202dcdfe4dae1c8ec2a20cc73e5456c511935d046bc10a0517415cfd605d793561ee4becd8d647eb26ca18c063833af239e933f5b6b96b0a7bb225fac4b8de2a3fb6552043eb0064e4a6fdb28144c261bb94e0db2a96ba39f35)
(pk 8 13 0xa70f5aae514a6eb3bc017da05f204e1ee406381e98ab51d567de031c56b0e1762f5717ee0916c052d8b71ff69f25c8b2f56e4f130e16ef50f9e02ae47a45f2f0e2d8b67e8f9f430a68be5e2d14a6b70e4722f99174f925c616c161daf2786e7e1f28b1b13e051bf67a471cc8b1cc68b53e44a77a36755a900c8b3e4fc0b008f961014a32a69b016652c91427804f95945ebc5331195b539e00517fe22cb74305be49c871ef67d0c5ebb1d26e96ad4e08a75a8ad48b0ba8a2e8f62cdabc27f92e32286b27c5315bcf521741d575a95ac5e1f71dacf4b0082df21b5f)))))))
(br 157
(br 115
(pk 9 13 0x8723831a770b7a518e6c01e8a391d450f7b4fd86c21f6870ac97da1ef69e781aff9cc3bbfff6f46b44da116388a8fee74a605ed88e5117d4ff7fc67e3fb9b1d630c5ffa6d3d0adb5db3dbb773558cc6c3689f4decc46d76f982f309ce2f19f42371fdefc7b9d5f8d91c618ff797c334e97e62b2e67adb9930c21df121b445580f3b9f8bd4d33402af0c25632b50f4d8bc00888d4ff3201df18666a74b1ce88757cc69c4ab7359f8bd6d09c33fc9d7f1cd83236abeb0bd5fb6e1b6ae49d63b1bdf129a0f49b120f57acd6d4e048f3ba5a654e61370d8430a1c3472621109fa3ab005cc862f47da82f16eebc22a421508708ae19fbd8ec863fb819a670c6a6197a5664763346abd4a876d1289709ef1ed852a1184e94bee861324a0bcc2cfafa1d583f23175a5c2511f9514a510f33ecc2cf87bdfd087f4ec07ba5c90aeb30bda6ed4f6175279fa2f08f7e9193d6552855ee1c4d349)
(br 111
(br 171
(pk 8 13 0x60bdc30fb9868ef98330d0620c8b867ea60af22c1c71e6445ea71645a3d894dee0f70c5e8e7c811f245ef66d3d60861ad62ff71e1a18976dce587908fd1dc92bd5a8314705c356a64613f034ab1fdc1e5d1ed9e53c2530a3cba5781f4d1dde0a4830716a3f94f3a11cf94699c38307af41e7e7b806c5e3cf6b514f759ebb61b69c901a03be3b4797704af3045ea75daec495)
(pk 9 14 0xbd1e45ebd613e4a8d40fc330c5eda7ba38848feebd6d03c29f2c20f9859522f1eda7bc923828f7f5831f786031eb8b478bd861a3df0c838e65180f3b89031461a2aff21e0e2c1e0f012a0343cf62c238b15a92ad895daeca9ddb406a1f0b0789ff0bd1a8f4e0ab0810f0261d8605462bcc025508b0e656e0e380a323c0ee25295a230d0e3056f864a874681fc15d27bd1c18c2e93d91bdee49160b862b5837fba57ae48501abb170ffa5e85485aee7e5de0d7b865dcec3d912b51fcb15dc7e8302bddec3b6876e08f7ed4314ac88c1252bc8a608a835ce5d6be487f0aac31612ee4a3434ba545ea161c4a4d3028830a8b22f0e16010187a0d16358fa87e7c630f5145b6add1a0160fd90a2ff70cf461a1c78140f07d8850d093c291b62ed2a25160f4582a0b871e0e99b))
(pk 7 10 0x1fab2a63f63b34a64753f6b910e79e287edfe8cda706d60291bdb5922c7747a61a24f4adf0cfb48f0e7fa0cc3419fd917ab130dbe3cee58895772bc3d5f4e18d168ecd83a65476c137c05ee8e1a00a3de47b4d421563fb83d1cbb82923d2f69a26e1a99d71f9cf60f22d876fd7db82134b89a975c8ce39d65d3a4ffdc4be9a1d00a699bd91786ef95bf)))
(br 154
(br 167
(br 123
(pk 8 13 0xf015dcec0203294b994a2d3db9dbe61d75607d3ef2d06aa41b044b5dcefdb7cd75531fbcb933cb50e12b997caa0aa926b2d4a4d5d15f4933d69cc252c5567969afdd53160da6274fb02eabefad0aeb7c37e8cf096e475101ad10a48ae00cd77b4476771fed34193588b5dfa13c4cb6a039ac7feb5fd833fb844d6badcf15d6eb10f8e7c66a47bf885d573db0b7cbaa6e6f22b45e8f9681c21c26d7da4a565)
(br 115
(pk 8 13 0x7ad4d0bb6e09934cd6e1174bf1756a6952a8f78e9f6df0b43d341fc2f5eae61be9ac2b4490cdf7b5890d139ad4ddf2a81bbfd34a938c012ae91244532dfc22d153d8ab250adc087f3e19feb9892da94250f7d804eb68743cbd43e3c1f3a03311b81feff4c8b5ae0f07a10c5fa12e605377ef41e17c2692b942463018dedc2a3b893cc26efae47b3e84fcc20abd8bee661634a61262d2dc3fd85d5a1f845eafdb437092a9aaf862128b7fd84219f79f0e7be9a670b37c2e3539f2ba5114ae5cef998a5be5743eb8f63730a6af7734dfe666dcb715d9ff63e190372d321ed5dfeb4fa80dfefa683b7735be137aae94ac7)
(br 99
(pk 9 13 0xcf11cc88a02c77b6a4baa3ec4bc743fcb21684330f7ba4b0660b0cce8687a0f731eadce88d4b97c2395c7ad7c8c3933b61e4d359db358f52c333a0e6667416216671f7889767987ec7897528e1f0b5125e78a24326bde9780df65d438437bc49ea5473ccfef0434b108852c060b61fbb4f066060f2ec2c3d6b9752c8712217ae87268ae741995e8746c70d6f6979741ac9857d0814dadb074964c3e3be05365f33058748ca17b35b985d3339474fb35a5288782e3e6840bdef8cfcbe1e35f33f4dc319f36bb6ae256fc197e3c6fe18d67fee95f1863cba9a61977061630cbb826b1ec7be2025d4d199afdb4bed2a086a461a9b9016575d0e857cfc2c7a026179f2e52f0863ede5f15ccf2b8af6c6ff6a383d5d14cf95c57151e9bf110e3de6570876186c2c06e79751a7a50e273ed6722735ba5e76c9a3fcb8b)
(pk 9 14 0x78f7b0c5842d586a582b616f9547fde8b1592e9ac1252b860582ad74a15d0676b9c165448242beb8b7570595a18ed0d04dbe66458ec984fb4cc78095c34ba5648857265d6bd73b48b06eed2aafe956196781f4a0c834946e014180d161fe7c32a02f97aa1068ccab3e8608331fbccfc583c6667e0cae180097434ab0c9eaeacf51a61a0c7bcaaae058c32b8ae0bbb9d887fc994f8021f41d3ef786059887b1eae2beb8f78770627cf122d060bed87e0182c61b7d0e7e05fba06864ab1c576f9bf4309f3c48f0e15e0cf79fc30082fef0870c8e57873cb05c5c2c26058ae05c58a7e160370c7867f0c0b85c1fde7bfa4715d1c984ff432115543386af1921332df0cb9dbe9a570c722bbc716e4c1a0b00b0070d34021e1a577c0349bbee7235da57047c5ecba1a177b419fc5477caab890998605a3950df7695ca8903eed9509276f430c25d0d0f486974668d2a26ae0362c7ba7bb4225638ae2608b2b9ea369f0f5070b5dcae1abbf))))
(br 171
(br 172
(pk 8 13 0x30cce11ec1aa5ceb7578a5beb98b1b5f6df26245e417819a21f274329e8bc5cf0ca0c45847ad878a12aa6f80d13df52a2e70664dbe0096c4e9f07ff2f09930c4c92df5528b7cb64187c521ac120c921f110cb0f996095eaf1fc4fdab1ed8572df19a90dc0dfd8f81ff6925cd733d9555c52138adfb76514f93195d8046e4194332de43709a8656650dcc82f004c9562b2dccc2bd2f2676ae1db33bc86e761c912eb7691a04377c7bb1190eb973a6e4044e095)
(pk 9 13 0x130ee9dbd39f4301a2a041fd256e114c883cc2934ffba679d6c2ac7f320bc13be3ad6ec224190695615782187b4541a645b914c92f96e45a7f0d5e159535e15a7f0a480cf31ecf80d15136f2fbaf0472558655515322d0681a7a8a4d2dd841fed94cd5e2b39b2a4819869241e030139add34a8903f18c195e309906a2abc1bdc30fab6a6184a5e57955b86585a0c131265b704e1325861a09b722c7d064b8265b97f62d768acce11e8b578f67c404ba5448667b1997435064b8f3b5865d2aaf055c00932a1db6e5bf1009480ccf3c37ca8124892a4b707f1602521a49008052f00ed4ae0890583ca7c1bfd6272c8a3f8e9655607e18a4523fdaa93584eb03cc8522208d3c22a93b65490ed1baedfd87e9fa486646b73299c214f651ee9eb74552b73cf2c6613c9cc4478ec3ce587f49f60fdf067083c291153ccfb0b71fe0c33a7adcfc1c5))
(pk 9 14 0x37c2e8c77f043f75e058204fe8aeb6382c6bd16b446f788e64943caa4855b72d3fc1156eb54f966d16eb4179e0a40f5523fa2e1d6f9605e09e5adce4b0cca949a044c4110c528fec3074d3c461c08ab3f46d5ad2bb65f625d4a39b5863b368169554e725cf2c0bfdc253d682225059fa36888fe6d4dacbef3d2429e3c8a621fd5916f7556ee761e1ffcb6bc7f1889e45c229633b6d7dd0f554a924d149b51c290f97496f88e9384615c92e6be15bdb62e4448d3cbbda7a2e1f0418c7ea69e2d8b07ce6d787f7e40f07d4fb43d3c5316920963f36bc056e0bcf83c53044c5a10ad8e546b82def0323d6b6b928436ba5f3305e7857abc20fcb57c10f46322836af062661f8386035182a9e44c8d6c7561ed86af22e181ab7ffc0d6dd495e3b29d3b47a1b41a7a47862a87c469505409560ced9310b2387150d8e05e8fe65c2ffd071c0fa3f96a38b9e19683fd079e5a37b607ade8bcb3dabc736d418271c13256d2dc960d1b17065a0e1e3b0c83159ef43b6a38583f90f0b0aa5d8b7b29e612ab2a83e8bcf83073fbc3fdab2a88f3db715269f)))
(br 145
(br 164
(pk 7 8 0x10ec24d14fc39437bedcc12feaf4d45dbbdc7004cf099f4df6271edbd136b48b7b513d956391f041bf6f8a38f4dd1f61447f72f578f84ee776805456b7d5f270213abafe8a69b0b4de095)
(br 156
(pk 6 9 0x7bcb62d44a6a7d43b7760139ebe628fb68f78a5b7e2ca5086cd0c179e2c82d44e751a7c257f410e58f0df7247de952c85adb9ebfc5c1)
(pk 9 14 0x157a907d062b820aff7c73da2d72d60505d570fd35fc58688ba65421d755f3df1603fa65223fb75d8bf767861abd9e060281aaec36f16a42102335ef722dec92d4c75a6c0cdd7b22dd659b07167dee7438b72a945cc18c2f592a95094c716c3e0b6deca9cf04df88359eb412cf4682d2aaecf0fa100d9e2bb98b6de3999ba1852b21fad7ff73e103f160fc7b9c18700799096e733ef35db87d2a9cfc50b912a429a78a15a7c74da80b53fd2fcbf31fe9d8bd316fc78ea98e197d8aa1dda9817b504beed30f7eea508c97df3c5536f9e33d8c26fb610e5f74254b0edc1e95ca7d8f0251207b1fefb61b0d3a7c14fb1e8fbfabc43d3029a76f4febd045bad0f8a79f3b54c495194545afd53e14f405235688ebd4aca3d1fb9e154b4e1c2d05096642596dc62e0f7db28f2391dd25332a68145a8ee913a6fde555c8750c7bc1f134c871ca4b19fed0edf1e64a64b1f6502b08cf8f5947bb77e8ca0a269a502815973d6a933e0509abdf6ca12df678f0bbab8b5d29a56fcdd1)))
(br 172
(br 166
(br 106
(pk 7 13 0x2c9b529b35345fab9febfed15d6815e9aabcdf7c6d44a736590b34c728519a73acd14f126d76ca2b93af5861b5249e9ab13543e7c65570b7d2ed198c92d768b2e9335737449b4d856b1a6374fa50bf65da90e4a2d4e6c3a3b7dd32d5fabcf0cc75cbe7432df76a9ee48e934eced724c919b7c4df8424ba189a3372448ed7e49a7ec93)
(br 112
(pk 8 13 0x13a7ca7e1c76fbc515967146553e7bc5bf02c2585b3a356550c3296fde2a9321d5332871b650b335378a29e2ac8e82585f3235f74c5953324a759548b959f65c8870e194e817d4d31aa7049f523ec33eca8417df8f3145614cc8d4b987653d86dfb738bfe3e0b34f99262999870a4c9346521e10941698a4196b3f529faae9b28ac4d7eb34f8856432f31943fd35952fbf17da4812c3fa1574c1ac7e96a4eafc4bc96cf8976e6c066d6b75274293aca350da4dfa329354e6d286d370e3f4d6a44af7cc65271af67f4de2ad)
(pk 9 12 0x12494b448d6d72d560b594ec86d7286eb53e64bf0863a4b360ca4336fd129bbe1692449680e64b7c7a795fbfd8a2ddf5727376e10d35fa4b28df08603b58f0f814fc52b293568fbd4d652ac43d4c9e9214bf15cd8b21498d2d3a7d8b0e735f816823243f97e3a8c6485abc4602f1ba6fc96c8c154fc54a0ea353e364d5ba7d8133ab5be1b5914cdaca50eec9387315be19bf1ae6b03a703532bf1cc35323c3e3586bb7335a4c62db94c74798a5a01c7a70ea9fba565b921c7697e4dfeac1ea948bd7e3d49b289612dffccff1ab287e374fd5e643fd8adf56017df935653f57c83934a63faf5497fbe1df7066754e2f65323c19ab06c7186caedfef268b7211b321ca6d3442a6945c8bea67fafc3977cddb99bad9568b34f8a6b34fc38a7c854c7f07f261910fef12bb560c937984329bf056670dd619af66529ecec85369b2a4e1)))
(br 162
(pk 9 14 0xb50ec2026ff04a89a15d350cab34f60d14f9d9962f2a7b068f76094393c5f194b4eb97158514d5afc362f2a3fe25353e09f0ee9acb96545345ff204f90e79413150e5041aa79cc9ab329fccb86083717e4f10ba7d96506bf13e73306fdcb2a0af0a2a4520e86c505e86a969956165668f3221d3cbce2159533236ac121e11161fc8b76535fb2ace1086ff3ee33d872c7efbc2532cb4f0b3442c149639165b91fd2581a24af8b3f496123f99ecb4c59c237887f32f35359f78a04e098465f78b7e5f834145f931149798e2f09f7fb59a7e5d484c4ba2c76148bcad3567eac841cbfeac9da0afd1c9c297534f9864914cbdefe9f399d84b84e6763963f8773712879154c5cb9fc82cdc6970828c93b2281ec922a997ff23df341872d2d31fc50ef98195757803a5cc317b197a3709763b8d4a5a6093984a93bbf6555)
(br 161
(pk 9 14 0x1eb757abd4908a8f6b96b0a64f0a64f5cc38681a53594a54b20970a9193a25c86a5738225fef321f9e0254c58286573661c3a478f727fde6092dc955a6c35dc87c16ee799724bb9f091a245cd9361a2516df963643dad42c23d83e6aa4cf301602d65697252321f0e6f3ceb0523cca555c50cb7ce71b0b7fa46a61c4391a921c76d291a9322c91c39575edc872a90e6410ec9f6550aae7c48bb92a83545ef71161cc8f7eeb15e8ab8a7f27b046b75eccaaabcb8c212995543a9035cf1bad8f07ae410c7ae73c7cff0ae1b8af652a347b86e94251bd9e4825d77e569f017ef3090c110cda6bf0d2a45e3b1d0ff6e5f87f1d2322c5698f916cf22f0a2fd4c3a437b62f9db0eafc342317951ff10a8db1474a794f056f9febf2a2f8df22deaaf29ff9db53156f8ddeff78f32029d3b77e610e81adf19bf0ce2ad8090d30d3fdb7301fcaf0d61bf8b0d76b75f6d8a726fc2db8337e035bebf5321c58cf097e794377efe9e2d19283c929fd70a0c876d2f5702f6f86df9c8af698fe30bcdf7b67f6e9e0b63fed87f4c6adf0a747a91db14f62cb82991e091f3dd4caaaab)
(br 153
(pk 8 14 0x2a3b654b28302521541aad3e651540a3e07f567b6526ad163da56fc2616adc187c41f6c06f6c9b7e54161567865be26fd0ce1df8d7190c855517e4d863b6b7b294aab805fb00948bd4ce11afec1eed2ca7c3cfa9ac8e986e94a618eb7cdf02329a0ccbe6b26542c828aebe7c3e15e3b839eb40a261f065dac3bf09d340b1d5a568642ccd0ab5c1797735f3e5b87c3d77a63a94fbc14544c1bbe2fc79aedf858b5863a4c61137bed83385ed6fde12fa4b57e555d58542ab75e73e1f2dd9f0cfc2c960bf6ea4c9cd02a9ab919a4cc88a155c98f3e318fa505e07d724c9bbe0cfb6104fedbe14338419648338633b9a4e552832dafb2a81e4fedbe32141fa2fcbe670931ed6edf1e5cd22b7cca6abb29b)
(pk 9 14 0x2d6b8838732fb06d58acf70fdb32851686cbf26c1ed994a85a0cd95377c576fe10575f9324f84c330cd2bacbf7fbac9fc77c56ebc12a04361d1b5665118ae5bf6df04bda1c57be5b0a2d8f6975f0c184c2bb77590c8303fa9eadd783ec7b46cf8cc3ad63e3beca1422d043a83eb19e15aa436c51282bcdbfcdf8367edf5c2fd07b531fb5b8f8393db4fab87269fdfbf057d3e33e8d834a555402a9f6210c99e12e4393e97ab84c1b0b723db35c3887e61fcf097d89db2fddb42044a2772545c95291b52a538215dbe4204b285afc5b8cf082ad522db917e255b720cdbe841a04a8f65554d89172df1f7815c929acaa102bd9367deb9669985b735fde8b62e4ab36ca1830f9db12eb94bec8b4521a09a90526efbddbe4d3b4d64d68343f72245933359652864d81ac9ad726e426059a5423498521f1aadcfb7a196e1f1061fb92e45bf352458af64d86c393473b9011cd636e5c8fa12fc3e6c3ef35dbf3539f8a0b)))))
(br 162
(br 171
(pk 7 12 0x1b06ca4870b28f62f8cf2430fd4e78367e4254521fc522a157702c563f5226bb935ef158bc2dcd94892361fd75bd974555d303fa7cad558841fcfd4d17b2e10fd4c3d17951087e4310a9cf320bc2dc9c5e7596b0c722bb9f937481365c6853f6ebb938bf0bdfb884a49a3ea33fa212ca9f626adcfc5)
(br 167
(pk 8 13 0x7685f33ca1293b4154c2965c2299b567ef2a7e61175edae4d0a58d4b0aca2b35fd9942b3ec24d634c5c4d3134e90b70cacc6bef2dc854b2e11f7ba4a9905e592716e6b0887b2b5c6515c3bd2c9ae61650a6341226d53e570cfcfd19fa7f0cbd0ba6542a58dc2328cacffe9669ff65b8af057fa4cfb282f134d287de56c83fb2047d96e7eca142d7ee17b0fd3942fb611ca125529ae10c67f73e9c390e028f651d2760f291d85654a10df7a68fbc5ba9654b8414e10870ffa5baf4a469b6a5eac549624e1e522f8ff734ff7fbcfc5)
(pk 9 14 0x3b2a1b4ab3d282654161c2689aed87da1c3da56ba1cb7dd23cf06476655d61ab2683b4ff7805654ac2a7d876016948d4853b50f2357ecf2c847605fb2d0870ffb9fcf14b22cfe94853da1d64fd7de27e6b39f8a5dc3177b06abd4a4ec8f6c2af15b69f076314a0852fb43ed42910c7e463ed2fee78335920becdae1087f461992190beff60cbde2fc22dc9e76af7b34c5769a6283cc652c9087149e534fd3d2cb290a18f5bf62f210845d63fdc687ef65c632854e119a12219277d717954a13a57582a941da94bef6a1cc95090c10fbbed4fee7b28c27baf789ad79740bee9f6c7fa097ddc203fdb0a5873091bdea69f3dbdd0e02bdf227bb71da7ea79f78a19708e92910fac7a7b48c469e7d993f61f3c46c210ce9f65d0c42187ff794e13f5da0ac2479e640c4bbe97bc3ef57852323b230a230ee4ff7e2886627e44e3b8574fb004c432ca141cc467f5ec3ea27bdfef1f5763f8bc1fbeb1787efaba4c452cabb843ba7eb29f7b2c21ba44ea7d9fb0f9e5dc77467f0d1b4f85d74892a955d3)))
(br 167
(br 176
(pk 6 8 0x1519564f57224a855926c6cf8707772ca2eecab39f8a0967bec3d259c892c17936280aa67aed3d8b59567173ffc055cb3dbe31d91e3154c5ac5cf0a26b3c8a9)
(br 190
(pk 8 13 0x5f32b0cfd4c26ad3b949feb1291facb7a13c30cf507dd5dd3867b2fbab2a69c3817cfc61b281803db8530a5b284aa09fd35952391a677169c8ae4a4065b9942992dc26e15c99153f39129a77e0bc21bd00ca4c696063fb7a67199e4c697bc564f47b0a2a18d0365594d308a8655eb28f5acb7d80657e26118dfa8be3281a6a5e05f29f62ac62d5f83aa6b5ae156682ae35aee762e66ac2bd2965169ff845f93807b99a803bca01ee6f7da690e0ce12d43fe89ca46b2d0ab23fcc9ac97d6b2fbcfc5)
(pk 9 15 0x21dda0ba255d289811ab55d7e4f081ea3413c998c9ebb70c984ea6252ba40f568b5864ddf501abbfd952ca6534a25769e5fde03576f89074f464aeed5f97e8da7d344b618049d1a272589a26af641355afb0a49edf2725c365065bf86679874f9f897abdf8c5f7496e4432a7cf8e44fafba3bfe5767d9112d9e33e9d34290195d2b3c9bc8874438f6f4aec54ff5f63153f967d49626b3cfdbe6182f43b17fc62ff97aa52fdd39125a5e26ac9864a21bfcbeacb9f42b66a2b30a8656cfe2b21f3d1a12e7a1f1426819cabf0964262b0c0f0a918a4bc2aeca61861574fb0e98574b21c4bed86e56504e574df6c2870a7db0e7e2eb8c312006af4f8cfab8253d94686d5be2534bd2ea5a602b949ba1c3f3d4e4b09625129aaeca046a6e1d3e37d344df9500bed7295413ef0514fdb2e784e747773cc5091d13fba4b654d14c4b14960521ca655294d8a0b9ee50aec5d712d8aee897869bc88258a0289619d03de7f4c77fc8762a7f7497f51344b7ba2b8f44aa58c10c492e824be9aba29212b8425731a94b3314aaf1945497c7a9cb735370f0adb7)))
(br 117
(pk 8 14 0x255816d7a169ab0169800ea429369dbb2fb299ed585ba626cb9e2fc9853c322f3365076fc267b4fe115ca413c2cf65b21284f0f08eb259d04ca4ea9bff084dc330e9affdb288c3aa6bf31241d1a65237fd35f8ee10f74d4aff3d5db9914c8db529f23533d3105b23574c01c169b28cb64029969a963f65353e046a407ee9b2e78f99e6166819e12674330291fb02e78ba3219c310f087491a660f6b0631e3d230bec4bef4dbe10a4cbf73e9ab0ae2442a65e9ebdcae3c26abdbdfad)
(pk 8 14 0x2d1dae9ccb48dda6407e2f5612624d0757eaccad71597eca3c0f4ae75956e108bcea9fb70c47def0761f66861f95efced3b57f874f9505302ccb16fc7a060e8ae995fbc0adb65b93fcfc28ca5b4c2e4c96fee28f3f44c7edca71edfb8aa6a47ec8140aeb1d60ffb524e974d7e0d6a46a5e97a4b4e12d38fd4855f8324a77ac1a92fda91489daf2faba6ca1ee93058e87e05dfd0c46275eafc288cc2230535fb574e9f2e4b5842fdded46d528b495dbcd485b74809f4d4bfd7e64a6775ad5fbc5b7cf10e7a2b093a0a7dab43d31590f4f83e30ecfb34310e7bcae9acd3f6fae268da7e89a0a26fc4d0ae8409df1edb90c14ed0d4c2181d6b01dbe3c284b3aa63de0aaef774ab5b41)))))))))
(br 154
(br 115
(br 123
(pk 8 14 0xb5be5616d11affe2ddecb7fe88457d048f1caf6b6ff7c02572d7f6d63cb2b95a7703d62ac095677031a95da20f8c61e6f81e44da775a6f83eac37dac79725dcecc77a5a3e7703a5360b28dcced745d736bc19fd10b9aed1569474a382abe63bb5d7e01c462303edb159748c2d10a47cba175d9b4e2d73b80382ab1ad6e5dda8ecb21fcef999d1d14a0851d10bda28438b58f3ba6fb1d847e7edae1edd9b76a1e955aaa487744dabf01eec3e0fdc7ed0e0f5a6c124ee73bf7499c2564424ac688dadbdff3528c730a19c9271eb2332125ae662421a249e67843601dfa88a4ffa23e07f5e217fd13913b1afe642457f8fea5246d3b07d14761f362f4197e5d3fae205198c87c64d1523fdabcf)
(br 172
(pk 8 12 0x33c6795ddb48ae2c435b707f735bad5276887119c20be29e61fcf1494524b43fec1f0bdf9ae67d6eff00dfad0571f361ccae6d6d14a1af47fcec727797e28a11f037d70e8f836e7fe0cce95d6d10b9679235a3bc7544823bddb0dccdfdb93df017bf37c053493c21492bb4a51a4f605f3efc2495da50ed44a02f7f9e370efbbc3ef1682f320f899aba5b1b9a25348f79e3db0cca6ff8ae3730c2bfb20dfb243dfc4aaae5133eae2bb486e017bbf4ddf3654388be512d0f944b7082edf15420a4c95e88cfff3895ca9fe571f3a33eaedf15ccf8dca8f7fe2aab9147cd945be571559e3e32c6432ff5cddb71491ef3cadfab)
(br 186
(pk 9 14 0xf5b80a35bdbb4bca8f6bca97d8851cfae8cf85df3e2c30b3f1128d2ab4df00c74a8c601bb8631e7558dc23574c3be51234007ef9854bc04ab49ec02fde505f88f07ecfbe886dcfa8fa219866b40ef825ecbf0d30ba2b46f9efa2faba009d3ea34b7cb46b445a2436de9bebbd736fc20b5d68746f8625e1e7d43c04bb7e3b99b9adf858eacafd6885b3f65be370fab9793eb7105a51a55341afdb6958cdc2cfb6f8fa21d8f3e87efc2cbb9b8da2b2eb7c16fc7d6ea204f6320a2d5f96ed2ba7d5844d7d5848622c79a49a02177cf89b6c556ffc59130a10781243192eb231e2f6115f132f65d17c7d37c7d8ab364c3a0f2885362d18df41b1f3b8d37eba4dc30ad3a5bbed1186ef05efd18e918c28640336ac61499686490c362d4bc0d8e9b444d7b6d71b185f63ebde25e450c3859b064bb77dfad028848a437dc2aeaf)
(br 95
(pk 9 12 0x248a4da369b57cc2be1eb122bfcef3a21b2bb98c94bbdde0ef3d420415effe600999087ab08562daff6b3a6cee1fe67d24d8103d426c05ccff13b2da07a9a6cc60276880f8c85efd44510fbe8b75de670d109bf490d65d19bf064024524aedfaa88c195dbf1ff457eaf0d5e368e8ac6115bbcaccb7c00ab2a7b7e7789a2687c92542abf026e6e7c77ae85b72190cdfe117e3ba6952bbbc0ce16f8923d6f95a25c8b49254ee61156f80ead085d189377c07ddd0b3bb7cac2e16b7d34949255acd9f8dfa20cd12887f7c4a54d86c3344269bdf06d113657984c5de2677513ae61cdb42412dfb9a2744cd9f0f6c9f06fae1d19263bcee6dac021e3bd7786e02e3c980ba68373dfe8083f77d5e01cd67ba3300cef324d7400a69bdf177a4804061c8837786e9a56fcfd125c4497fb6b981fdc89917406008f1ecca4d1261b4f4e357811fd1efab96e692e203229df7e078155e079dcef3a6b8ef00677fb1983a4d0b1deda00daf7703c7ce8dcdabbd)
(br 200
(pk 8 14 0x741faf56b7076fcaf09af5bafc277c1da273bf0cffe5432bf579e158c6a709779acac26fc77abca21720bc7a2c077e2697e1b83ed25205e3ea2072526ef822bf2b6e1a5b5df152f5158a88944ec236e0a98d7425ad910324316aee10c9695bbcd86c7744df5c94409e0bc79937df40eab3d39bad77996f95bf1d6bbc04a86cbbefc79dcef09867ac75995c6ac2ddd74574af097e03ec67f9de4c5fb3e65ed4944ab550ce2208a50aac883e57e2edcd9549)
(pk 8 12 0x386d1d1a99279e123e2fdc681ff118b240fa297d898d927c138713ce6abd49c41f4900e19105c45a7b7e093d6aaf65a775d0273e01ddb993404b10f0c93cb5cd6e26b9acb72ff5e3c0930fb44e587701c9a3cefdf15f1252b7c484135f310fe91049a4a110ca1c412683c4467c4824063bf9a5f89b0d6351b8010f369b77951ae2b2780e0672fc38e654afe1129c7d88a486b3d4da1f6b8777fac0f0faaebc08666b7b3675a5f6128fb49260ef58363e0f257df65a089f70d5e0da711d5f8895399fe7157d6206fa0d6bf645779b12f1d31ebc787d36b9b8a49de5157c3e758eb1e5732617a99bae1cc8d72f508998d60157ce3f1eb2a01d7183e1ac1f117ef3a25fa88736b4bd911ac22afebc7b2408c9e97de7ab))))))
(br 112
(br 123
(pk 9 14 0x2ffcf11b53d6453ae3b758d886fdc253cce36b2339debfb0ed7e2ccbe6b37ec43123f28739fd220ca48b84b30e29eb20b0e25d829e4a3fa94503fa2ac8fb38ee83f3e9b22445092c87f3956b3f6f967b5c80832e7457b5952167b404c8b71fd654a48213dd97667491e8e21dfb21b224b3a9a229e1fdd9e909a93fb64418f4e2ed62e64ae23d35f0765d220dda9078e68a8352cfe58a465e91d6eedc136c87ee602cf822ccbadd4ad22cec776e7a6c892c8edd21dd967398456e3b22d953eefd180be78814777e199b127b1b4141fb3e78819588575c3853c7febf6ecb28b5f88b056b6bbb132e2ffcf116e4175bdbb165dafc617991b26c4f6876640553dd9c68825734316e49763b6d388da7b10e843e65248bb1b259609ddfba519dc0da9e524e253ec75bf57ae74f39a30a799fdc22797583cef53ba9e4969fedd88c229acefac8cc80476e6a79d84520a1da9510f9169fed9c12c199f9c52297c69e0a6606dac2a9e53fd3ec4ab)
(br 165
(pk 8 15 0x2213da56906c04c8330e332edd93e2026b1201809091c04ccead3e8d7818264a642459251b9649ad02ce0ce65687d59d649d0c0b95448e7769af324ceb1b3f19add640954486e91a6b2636d2399ead2b7e034b24c931c96f33d890b27d2d432e2d0cc94a18fa674ac9e619d7e662543cb892654590d40c67093f2c9f5085bd9a1965a40d7b54925e7e0359671f7d925be93eda2084a4cce8218e835bad6907567b61b555110a913e58b2b7c1096245925810eacad426c5defc13e658df9d008ed3745508740d7b4099fde012bff15b85bf69ba04cfb766860cb9616a13a218b0dded0dd2dfb41b6498264bcc1a746e8dd420d7e8902d277)
(br 172
(pk 8 11 0x7791877c1968a5ed24835649461b5a1bc12a1556306490a60c92aca7c36a7ec8d2494655d8a7c848a6c0164952b231f0b7fca40923b211b8bba7c38bfcef0a51871390ca487ff5db48b415595a57622b712dc5a472e56a4ef965903ffad256159d0fd489b0dc3ad0e42132734353a1943ac9b5aa433118c89fe853e5a3e6b2d225acd3e9239d3e53ee65898cea32c6cb8d13b42b4f9a4b7ed732a041f936495287db4450d147ea40909d3f79293e215a252ac59a7ca4b2370ef56641783b433b2b711ed58a65c023e2dc0ae4a85c2c54ae7fc84558a99700449595c1bf)
(br 193
(pk 9 14 0x1332f61973b384c06a649a48b7323aa688761b996b81ae0d9c5519a4f38903e7a1279d7d82b4a86c69328c412d29f362d671f09236a7ccbb36a1a8d2527a2c8f6866bb4b8d16e8324a8f013da9034dd19802ced6640fece29388ce2665ac1b8db247c24a31e816aceec3d388ebff648b4522f874ce52711ab9991187a7193c291f3eb2407f745583d5f0f8e28b1196b687a3170c89e5a068d3e091e8fbcf5aeacb4d8d78f8d8768b49dc034f568481e1f3d092d6b0848ad20a49a2acb38d20352126923d2932148f4cada2077aca1a21b56499c69f3ba306d0ac43e2be2be93cc4f0d8f83d36771e0d99f9914e64513c670eb67451fc7d487d230ffb612d0a4c83ee3cc243a710f8d68ab21803e675e0d24a181ff3c4d77b4189b21675de78990ef82b4d85521076655a92c8fa481f1dec84c775a6c1b3b490da9a2d20ae0cd809918f64d5ebcca48f8493345f41e522a0276359d62459d7d0ceb6e9edd68cd78830236543fab1f002278d9d9903e4c6a0da65584ff9ae1fd654d167ed)
(br 200
(pk 9 15 0x6d4595a735fadc99914dc89203f9dab6719fcb521358704b90b80477898fe035939a06f4f5913c10779359adb337faf11642dd1af671deac8b19d4f977197e23096705ed3c65acaf499967116cef3c566ff5e45848ec3fac9b5b5a78671fced649b22b711624195a12cfe58f856fa2d339b0059cda0f01a3d7227cb2125b62026e0c1562cdbcc33f39f46c7d2476132876eeb0219c033bd66f213c178d79f15b816485c5a24f4d1233877f5abc1bf2a3396acbf4a4fd3ad9d241564bd2b716e4dadd77e055259c2ab9bf2dc27bfc13c0477ab29320bcb73984d9c6d24136719c77beff8d432dcdf4ce1b5fb646d3bc6bcd664eb2a4d67494b4435edb5c8ac670e8499fcb520491204178a4f46bc1bfd79e580d87565c8c865ade5b76e300832dd0f2b93c19035f09848647aec413581c7c40a4f03ced4604c8f2da555923e07dc82259016e9904c866e82337478b99d7ae316dc81c1d7f129237693374cb268803f12a8c82512aa5f9e9fe50c26fdd8d234b7402a2ff5f8928d0cd8043d1b0100b3ff8338ef020befd5b24566e893dd824640293d5df9f7af04a85)
(pk 8 13 0xe12fb19648209af3187b247c33ad35ca2944f6f961cc3efa76942f576d2595101872512a1cdb05924bd5f1d999af9d9d7e242cbbd709a197e1d07ebe6c0375e0ad2a1d2fc673d8fa213150953c4d9c77f317e55ecfb440c1dfcebe3f6ee5f9d0780b38fb24d7006be6be084c227ace00b5e3ce8a2b157c0cef0ef2d0ce3bc76893320100d107408ef07b7ea2c939e0819cc06bf5b6d60f50e278296bf78233b5c0406a9f887a6bdd6ce66be2effa0f1eb38fbb565f95485afc6c74321229f1d6d1b33af85b4f966fc766d2f0225e19164aa5e06885a2d5674922cb88353b44131de7a123b096bfe969b027930dc1356595a7a2b105c424565a2dfd59c1bf1e1d7e848d213645f9d208263c1e0275ac57d1afd763e77))))))
(br 145
(pk 9 14 0x2b95c3bf7685a0d0fae8ae2b9c70ca9b03d6e3695c037f86237b4997e1baae764cc32a6c3b0ba85abf24d81faf704df361b836b033025d3697726e4575d0797537045d06203b5eb2656fc4821832c66e174d89abe182b916575d262b95c3bf7d0b802e3c3f7ea22b8f406abb880d1f7edda7cbf517d1865aa7d745aed23057c37ff691bed10660dbb84a2358b689b00d8588fee0c3f0401290fc7975ac2e2e918265bf63cbbca416167b1f57bf1357b1415d475cb4df0d362305eaf23944ddc812eb56509da58e0f80b0117465cff7a125d45ae6676025081e73deede6a23926f8cd69ef2bc19c2cdf7d1e9da0fbbc66b6f55d340ff881eede4dde012b99869b2a593e969db0ead120b77c48ee6edc8643c6d768167706c8fb51dd9f42e0168ebd48c3eacab817da0666fb56952743)
(br 106
(br 111
(br 172
(pk 7 12 0x3fcef609d098572496c9a583685abac4e812274f82ee4caf57419b0b12a95eae833a8ded874779c9131e59ded9da0aa1bb2e69735ef7d8263620dc0842713b49a28c29f731b4b3fc330f91ab9d26c15a0060cef0e9beec1d466f891de043419b7e880890dd4f95e5dc55589ded9ec51df2bd3eec9846f6eb05ed847778119c1bf)
(br 95
(pk 7 10 0xda360defc2794c4736d3888a4b044bc3409b608d2e27a034db0471497d26960ccd8335f8349928109aff04e874363a470b00516216d419b005b50674f43a265b517d098da0e5cb36a35acbbd060ea35acfefcef)
(br 88
(pk 8 12 0x11ad7671278ec187a38bea5864f88cf3bb5ac85877ed739f100d2fbd0bf025fa5f279fb24ef17a02e73a760780c18fd9c670d6ce7e921d3e2ce49125f400c192444fcef4a57c771da1de3ad26ce2c90cc1d1df5fb8ced35c6ec90211dc63bd894f03702c95d124e21b553e04571e6c832fc09dec90780f25ae0f013a766ce20d48b3d5f9de7793c357e713b1d33868a784df99fac0d49e792dafb013d61f9b3386846ef93cd6046d32ced32cce961d2fced9ccb3f12f358c93bd5dad627c5fb24ef5f7a5f84467d79afd6043a6baf7b65f91bbb1f88976bb3927bb4ef0bf72d279de3a226411a06ce1224f5fb5ce97e4967da8e28c5881924ef5dc1)
(pk 8 15 0x5a690eaee1fbf2fd279744dc41b8978087425620903f12e86806977b63708b4b3d691734252d6933608fcbb12d0f1742e86d8969b0b1f88086844bb7f82017bf1e5c19b098341295241309bfc167106675f9b08d09bfc176004da6b62e6422cefe25d0dc13fcfa0681780c181b7ec919c837d4a77809bf098484efcd81e025dbfc176ae7f8cf7a0af9dc660d7b1e02afdb3fd9c15466978355df499b06bd9ebe4c11a3374b0a5c999490da6d06013b4186d3f49671160bc47060d36925f4ef0ce5a2bf2497c675dd7367dc14bed))))
(br 119
(br 97
(pk 8 15 0x3a1b9a40896b26e9d9b2fc3eadd77d957338b25ebeaba59446c5bd1bf3392c28dfbb6ed655c084b446484b442536c8693eed4db623592be8d749928b252d27b4e6575f859ed57735fdb8b1f895c9a84e6235a5c4e6d7afc2ca16d38d1490af348225d6497eed0d144af6474afb3998d61aecfb56bad5facb48e31f135fbae90f4ae0cb3acf300c66fd9219d67ea2d3b77e672bd5f33d78b47a76d95fdb875db0e9e866ed936ca1020b03e8b2b86afc57515fa68b246d2bf711ce74733a7aed08cee69017db64199d09bf0207df57e324734b5f91a0f90d174d949c315c925b09377731d4600be63673eda58e60b2b9d5a2dd5c11bdb6e0b2c44a8719a29364190e935b3453577032056277b658bb4643a120545ddfc7)
(pk 8 14 0x8cec1d23421b8e21ba0dd9646d5daec46c373877be240ae6fc3638418ccec7699f6eceb872f36b9d339f10afbe5a7be887be8ae8aebf0230c25927bc2d30cb75d5ebf77830efc787bfd2ed5d123b4baae77af6e0da81058904b2bc08733302755ceced5e9efa28534028e970ec255c571e029dcae07e2b91b5394487c4baafda2b878fd1ddeb87edc01607995f924687c57bf123b6ae717275ccf77869b2ee1c51d18046c026eee43b557c4f36b8593f259c51eef21a203ebe96428eec871c4087e766bc719dae0a76237b408d73bed1ff106ee73b3108dbbcecbb9c48d025de3eba1a0e3778bbc37e6968ca2d702c016bc7dae16ddf452d9c441b3887cce76cb18e6777ae3b35cce6e8a549))
(pk 9 13 0x4d5cc12bad0bf37821b388eafc34144ae6d78bb6c8af7e4f0c3a0c902517126d26719d8239813600f24ce1a0ae04cce9188a2eb02316493120b098bf263924b33afd1a049f6d3e2310fae47461a177a0c851c73bc96468eab8d6768d57bf15c0db2462e435d77f1c598e0204746ed91f5717d573b6469aefc164da4176fcd97f829774ae8ccd9d6333bc972e8bace2bdfe0f68014d25367580977041606d299826c1bfeb8e240ed46da049800930046eaf6416d2134483a4c779e8dd73768e6053453e07ea4bd1d5c123bf9fdf64d84b26461d174dab87df4b20ae4dc5828e742e931ac9b82242ef02b18e77dfe185caa0ef7cef39cae1a3b411b1cc7b7626189a1f9de77da3c2f4b6e49facf3846f25dbbe0704269de0d134e677a10bf321942ebc315d1e0be8213bb21d0091a315cdde761b1c8e1d8ec34427696ceb803ce7623f39d8691d65289496939)))
(br 117
(pk 8 14 0x137021ad36aeac4a57a20df6c5a46741f644686eca0c1a76aea50a463dbdaf962ef5bddc3615c9ea2432eab82d2bae936ef11bb6df06fc5dd647d4f82b8f859866b4651b20f235a740d1e0be59747703d5d441e030b0b0f81ffe0fddd07fa2e82ad0a5455d8202d75da0f6ed9360b7266d56eee22993655c0794850d02ad0aeba1e31296bc1bff62166c746ed92307d457f86177041610c2b0d0faeabbde2e9dbe58b3dac3471f1ba977964279618dfe34e436830ba0382377e1b41a58c32ef248c1e8b13bf3ad617)
(br 157
(pk 6 8 0x495d5f84776619df5c2e1def818ef9fa3e09c98420c93dace966b837041afd67d724bb419259c31bf2ff7dac288c6c740249034e6fe3ab)
(br 167
(pk 8 13 0x10c9808c402d341aba2d374b277e5aa894772e85d4d251ba5d009753496c9bef2e2c6e9da5d3b93d712f160f470bbe583efe2d345ca5c797476feafcba3e4dac2e3de01b732e77098342bdde3a4b44ccefd45740d04d1985dcfaeb942dd0c49a26135a3f21dd7e621a62846937a569c9392d7237e25d0db70984c9ab50efd0c41ab8282499e11af7cc41703ad65a141e8329472103fb0a7d85d770600a77778a67d06cfae20c8bbb9de29773f494a12f279747bcb62c1e6b8ef0b2ef53f1696430a48598fde006ff7cae53171c01c3a771e528e1f93fd83e8e57f897428681e25a484b3a7707abf24d71d5a35fb4e6ff2485671aefc9ab)
(pk 9 14 0xbf0a75cb4295cb75f82c0aacf797ed72d550eccfae3a47c2e15c1819b4a0c742e57ae5a76ac9badf25cac8cea0ce46ff960313aa4ef7efc5208d0ed89880ef8a5ed5efd5845df8bbdf98efd0c34a21af43dfb72b055577e3e4e383b144fd9d2ab10607feace965f82def0ecc5674a33afc9fb03ec652562b671af8aec293b0fb39dbbf26aa926298a02c1b14a1b3a3efbb0b7020b248b4eb14ee08d75adced2dd7a27863dac2ec5014eb596dc8340d17a75af7cb25b81a5b664889bcd175ce0b847f8b5ef8f216e0a3c4dac9211a5dbf860a1b77a196431c68571f8c47a68314784f89da9a0ec76de488d6199af913b4698ef9cdf8f6926f8ed260c3d859b9d0e45adfb7a265de8d0286fb5834c4ba8d02933a0bab6a783416f45d18a344926eefc294b1be6235fbc50c5be01924bd2553ec2b3abc1))))))))
(br 145
(br 106
(br 119
(br 112
(pk 6 10 0x108428f9fc60f4193b38847c02b1761df8c6c369ced254ada9689176bfdbedc6ce29cfc29feed13a52d8e03d4e712772ea1bc087ab48417446d1be88b2b41677)
(br 167
(pk 8 14 0x53c99ca1689834eae528a388c2c0d394b422274a329ca12af9f09bbe8c717ab99a25d1ed15f239d66eae2747668655727a2fc9370f15a87b1fb86638e24e36be25e92c4f89e5755e88be1da528beb925a470f1625b1c7d8b0f194fa5b442d416c74a75068f813e16d128d6b352ee18f49ca115aea3de5c94b59fa2754d289d84f998362f635e212c24e50255e8ad2887a5f06f242eab8b2c615d8d45ca9c334aec68b837dedb70efdcb25b1c4e8e36ab8f6895aa2c7396818e1e0b5be4e2fab986edf18f68a68b45b4564570fbe934218c3c7cecae78deecf95d7ab1272d8e15cb57a3d3881191ceed2d27029a39b396bacdc3deae71271e8b498575aeb46ef)
(pk 8 13 0xbbcec26bbdcec7370ffa2ceedac86db2ae1dc31687a75640f5d26f7fd167059ee139dbc77788cce5ac7371da13672d9bd175023ea88b2bd416230f8ebe6e05d907df62f07c31b69dc730f9e82c63f18683b45e3da231cdd189bbdd8df5d5c45bf307d8c4665765166839fdeb9b20b1f11d5cd932f8d09cebdf1bfc9cae717bdde761a09d179d4dd0618cef9fc68c66ad398f746ff2dbbd9dd42f5b4cb5a7110b16a3a2059d1c56205d91fe4fcc6f8663f87ff1fe7e65fb817459c9c7)))
(br 115
(br 112
(pk 6 8 0x78da2d866f6fc2893cdeeeae30f9724a49e5a6d2e2f59cee9a509408dad6f0b446497e4a3965bebbf58f8dd8e64a0bec1adcd14e3d904b6fcdc7)
(pk 9 15 0x61a2f459ee1e8f2e0c69d7e5a043c4849f8607f7b2790592005cefe6e6fdf3de1cd7716a586bec121a99ab8f62f2724f45e30d1798864c9e8bcfc825a2344b8d64df042c927a253c247fb17ec9275c7d71c14f6b477c8c53e89040f12b8d4feb8bc0cfee4b5ed79bc61dafe9e514dd1fc7d60f121fb6a0953fac821449e043b87afdfe8bcc8bf337d3be09e4f669070ceb2317e6c82139b97c26e8e646dac20d3c28bf426f17e4137178bfda8037e36c9e8bcc836c6f783274a13c6458178f7ecd14798c65c8386227784ecd3b78cce277b8ad6887ba327c76485726a3cb8625ae6ad58c2f592b9b2796866b9379353d1c32e4073fded115c48a2ae2789bbef6d54e8878e7ff69e4f0253ad0a0c3b974a5d62c68e2b5199558c255c2e58e2d1c24cfccec0be3db96df981a8e543bcd3bb71ecf76e979ee3f34e1b58b6b19f9a99e8410d41adb8e66bdacd55e8c5e6ca67b61844e5c728a39db88ee30dc477b1076168bdeb5022333676147d9b28a3d36489a63530791fd9458cdace187bafbfd99a29f36f2f13b93c2a703da34c459ea9b3858c74e7bbb005e73506a63b74f44dc5e77a5))
(br 114
(pk 8 13 0xc9768f74dc8dd425ed26fa6bc637486d67ea757d5af31b89395d7f370997e1f82770e94eed2fc786e2fdc5fe098c76afd6c095c752fc098cb7377b9622e5095fb45c8edde01c1106fe3f8f0c76bf0f118d928988b2df2416c30e88d8dd66e0dd05f248c3744f924623374944c0f68014587c9e1b52d4c45ba6e7b439772037f820f235fb8e19de9f016334ae6c8e474d25f188e4d3a9da1dc7b13bc97c68c01782773dd1c47ed4be30ee39de0efb7dc8ecd374c9bb380f3ba6e67811d7827602d0c7bd134bae4bb44d76974084bed7ae3930b919a18ebba2c3cd80798e0ac699d43a269d4cc4d4b878cc313b83eb8e77df89)
(pk 8 13 0x22f4bb1a2cda506d6b0c98bf021e4b1b4ed5a0f876ad9df7e2698215b00df8904ad05867bf73bb433f378c0be63393e73b3c68e9f060df97ece3c5f162ec84ed74f8e9fde00bc1bf18d9c73a5f04efc642e5891060f3977eceb638fa135cbb4de8c016f10e9cd836d6338da5ed0664dd56853973d9b09dfebf6483667dae917c0dfba63b4b4dba7ef12ec904b4d7f2e78cf18d6eedcd4ded19db54b837da49e959215bc4d1cf1dbc9057a26c9ba8baad0facdcbf1ba2ea24511df7e06b04599b95d45d7c65895c262d75a26f0eef))))
(br 112
(br 156
(pk 8 13 0x16475b43ab75b021ad9424781e8d329f4b6e49a5c191e1d195a7d6fa216995b4463d78cca7da2963ef06812c47c7d328b4fbf7b687838fba65182245a12cb7a3c027d0de5a474f80ad6e6ca3d95463820b891eb77e0f2d4b83cb509621eec78fb4433f20cad8516b2b7d1a65c95405646f0d60fa5b91880b18056db418804ad5b06cb85a9cc242372ec8bbfebaca68c5dfac8c416b71f63c2d42b10fa9a5e72c842096d3eb260acf330448ffadf8fd3b1adbc047968f6ec772e5a1c7dd2583c9c3da5ed658094ce24eb615bede8e28358d6b61a04fbced169d0343ab2a7aeb606be16c868943ed03a07ef1bc5a4c8688b54c424f8ab6d76e19e6dce23e0b)
(br 166
(pk 9 13 0xd70d6fd3d7116c8e66fe9f0a57ed6245c8cd0c3deb9a7ff4b929671f00ba7c3781296703d522543a70a6d685efb2f54dbd489c9802ce293614b386df52ad78c1a968523e5acebf0d70a3fe3122714bfc4eff0236ce2dccb4a1936de9392dfefa1092df5fbe3a18f6fa067da9210f884209ad4ad8e2d1296b7811ee9fee6a5f47fb7813620fc13d6ce689fffdd534c61eb09f1dbe2f687488603b5ce626631fb129bdecec51d531bd6c53f6fae1e85b53f6f4c7568713b21835a9f365b91f07ab7e63afa9c13c6fd73de04f3a9ef030b607218cb723e5bbef8c711e8b78a1c69f1d3213628f569f6fc3e8787e9b140cf8c29e34b3c612fb25b2d3027f75284ed7ce987a9afdbe3c5b703e4b4c1ff189e38ae22af01cc8a1b14cb62bc8294d7e3a6478cebf5b1d4a3)
(pk 8 10 0xea3ab9c08ca0a5bb1f1860908ff8c4c8309bdb98f5e59efcbf009c172c85723e0b05b21b1598307f2129f215b591ff1b75edceb27b031c8d8ade28e456eb6b34c656b0f7ac08d9f78a04cbbda5b91257b595b2793ebafdb9d8e9b387798fcf63e0dcded6f140fe63f1ac741e83f6b71c4bc72c8ff8c53457dbf286358d6b445057b1f672be2359835f9d642f63fe36ea9)))
(br 115
(br 176
(pk 7 12 0xf745e33380328d6a151c0a125b444567a63d96d145c5e8f72550a42917c588be2ef2917c716a2f47a3be6c35dc83c5344aa12826dcddc852fcfaa2672e4f6b7a24580ef9b8bc1b010aae5137d9e3932fc6c6d54c6d752e151c0f470a0c6c90f4e28e141ad8eee7329c30997a62587aef620f53032e851c65cdd1f67beaf)
(br 155
(pk 9 13 0x45842fdc325d73160a770fd578b02a2d7431ab8bd5bb9abefd11680e4e4bbde18523384155d9a1723d498443ce2c524e18c1e07524f866fabd10a2033f525cbda711635368cc2763f78616e1055766a50aeba2d0cfad570feff7e888bf72dcb5ecf7ab87e57bf42054f46b517f44a29c252db735c5b3534d8dfb96bc0fc3f70434efc9cbf1ff87ee31934153ae8a7fe30cfc434eff7e88a26eb50a7bf7e079b5fa70bd6b73a60314ded29ef43a70c2641787e26d3dfbfa2cd3bc527b948ae30fdfbb340c6f230d65d6f3de9a5f8bf29a6de7c4534d565e2c1658cb6a48bf7ad45201fbb370895862e85095ee524257218a4b8d2e071cc8d3afd4d370c296b0d4ae17d89af78c32514fdedcae2b9b4d29afdee574bca65323c363c346af)
(pk 9 15 0x1edc40b57df8a7ec4d04bee92d49bc2d3f757871f6b923ef93094259e95e5f53d0fec05e876f015352fa9e87df37443dad825bf7b451c0f68a38959becde1413df03d3342d347f63de35722c68ae77dbefc2f44d1f7efdee6cef08fbe778f677a391c6c3bc046c942efd1052f737eeb56706d4fdd3700277efc73dd1de4b1cd71fb1eea56fabd8a08cf53dd6a53378281ceff1821527b031a957ab6cc880e61822d7edca47292ba59ba22b56f855bf8e779cd1dbe6fb798aad43162b5918523d3779f74430ee416fc732a82df9de771e6415c4df94424bace04df8358087d1df670358f6a77c7b528ede9d14b1c086cd0504cb9878412df44027d82c7a37f578a49c2681df99a01a98334d09a07ecf7846c2d9f04d35d0330f6d26a61987a9a6efab818c35975719f6191ee10225d04b5db8d60d6167a4c03318e5089eeaf129b5db87a6fe7c7a55229bcd09a879789ac2a50f43cae1aa6e7d382084e7cdb7f44dad)))
(br 100
(pk 8 12 0x13733a8836ba275c6709bbf456819d4a889d73e841b15d8ce8cddd719a1a2322d9a9b8948e8bec3d0426f8bae09618eb45e289be968c37d2ddfbf3740fa6d28ce4d48ea3ef36b5163b5f426b58fdeb55525cba28abbde16470691c1653063345d374354409a27ba2c4b53215bd1ad45bd166ad36470f485fbd6a01cdcc3235c9045862fccbde16b71ee9a1918fde1608b3f6ebab68d3e41b0c2b9d1170d181d238b1647528cfe337bc363522d618af6ed7f69afc32d238bf7ad438e1857ed360b297b4c1c3032da92dd4c8c5bc1a983297b4ea0cffde63078607eecd0e87518c608f6b2c754dcc8c2bdc5d230df6aba50d89720dfa98edc6bdd34265775230c6c589ab877dced7352c78745f6af)
(br 103
(pk 9 15 0xef8b11cef4606d7f1676c70597e55f1605e3829decd0ba8e4757957ae5ef2a8f91c02edc4599b730f410976f91a631d161711cb60b7e5f8f71d9a0babc1fe168ba805bbc0b6eeb1c3605a60d85bf02bad5e3e0ffdf975cd10a63fbfc109b38d85ca23fdcc9b3d0c535fb3405bf3b94c0fc2e7cff577bdfd1abc7b5877057a1b74140ca1835dbb368205cec992954db0429334a677b7338cf0741971ba0d9ef05b347733a6c594d433c78a83374a18f8170d8e82d9b1c3d29a5d360ed3c5bf2e53237be820cfbe4c1bdf00ad7c923b7a0d0e8eb8a18ce609dc28f174334163b99d7f410099c6e864b8297e7786e812ea5c1757c586b059061c9576b059ba4757b7c04331df5c8f866a7d72dda1c70d057a2bf3609bbe74ce2b935d4668671ddf02bad18e1e922fb6dd9a09abd137431fa4d472ddf83aa6a2d9a0b0757f16770ea9afc3694bf1bf6036155d748dd68d5e5ca3aaad)
(br 94
(pk 8 14 0x83068838b05a9ecd0e6d63e88ef8a4a16ea647af448b3bd3e51035bdf311a23bd3c945328b5c5aca37d2881fa34f9456bde1f4b54a2c3e3147a398aecc11fdf0658f9f714b41f4b7b5cefc79dcdd550fb7e53e5044df4ee30cc33f6294df8277e0c70c4d3b159a097eff070c9461a9df806dfe1b8d3ec53b8f07b478b7e41b0d9b1c2e0ee016773b8b288fb861def435db82c99ee3140a3e46d67f99a2eae200b3bc58fd0cc983d26fb45d46f83e5e899a3b8277da2ea22d46dc170f4114f1e268b014de3c06a45bc39ba755de3e761da872d3b5d40c3de873f02e2edd9a13eb8c9870e7bc32277d2d75a26c668b75de3e076ef0fb58ce3a36b45bbb1b33446b16db87c3b459aea39d13b1db743b76e6d06cd878f43)
(pk 9 13 0x56adf4d28974cd2882bad5e5536b42d76b7ce3445705550d6479787067d70f523baad040fc5a38dd9b97a25c1716770ae7a1e8dfc8df8deb7323db74fd751f0d633755b46af0532e5d618685e9f0965c76d17bcaa0aeea5d06dd42d75f76697e140ce63a2bfb99abf238b3b46b1d0430914dc32d75129db86df46af05d2561ab9dc2efa07d9c77019b35d7dd37036b74dc7ccd7500bad4cd6f0a060ce375ac39ac3b99aed6347682eb56f0cd6f15c2e9a3b1dc369de1cdd0f816fc77d5ac396e7d0bab86b5976db82e5e2c3a8f9ba076dd9a6e82c75678e141475ea7602d1f98edcc2ef8331e19ad11bb4d627769b7d14f8ced63cbbd4f8219eb58f9f4c41d8bec5fe3d01a2f1f11bb43d67321accd68469df42ba87a1c5acfd339f8359e919d8bd7a3c3fdf15dece044e3d36b436bd7d6fa343)))))))
(br 157
(br 115
(br 172
(br 106
(pk 9 13 0x9e4f29c5e12562c3da8ccbe92a79992faab0d58c3f1a2f5b8cec43c0539be639f8c92049b6981ef7cc3fa6ceacc30c7718f8b3fec2806fbccd39ba2078fc2802747b93c2a7668eb58f8dee5bb485236ee7ef178a79d398a2a47d956dcda73c6e692ec1252cbc8fffcb62329efff7cd58e22712fabffe60c8d4170780a7669d28820e182d89cd27c605f0e5f0510517939860a20ffb242b1aadcb921c97efcfa7041b721c64affe2fa27b9ef27ac45bab21c35a29c42259fe41b7198bf99b07b01c3cfed799fe2c79fb3608417f32730c2ecd20801eb2356cf7e22213b082eb1d6ac6ccff8947b20929b3dab4e2887cb97a4e107fd7e6c4e463fc9fadec8e8afd580672c4ff7894415576c90c962495f97e9f6a9700afc3c3cd5f9ee8ed539b24f5c6f897a73ff5fb2403013ecebf53eb7b93d3ab0b9e36abd3ddbe0b9b5de0899f24ed4f736bbf984ea63513b3e95becd1e2778dee3b6904103085cf6a36bbd8617bf0230dce5cbd34b9bb33445f866c8bf7c3370d4cd26d4efc60e7fef1afedc4449ec945e4fecd9040c642934cce367348d2d14d)
(pk 9 11 0xdb990ca4864e40792798436fe3f67b2d99ce64f3c42762145e9239c344359b78cbd4be7b12ec106fc266ffc075fd132211b1737790a69fe4c48cdf8f003d8f8c189346b23b903df9c917a07f184613720790d36fd09e33ac26fc72ee62dff2e072fdfe9ab65fbfc04dc8c40f637aece77dbe17cf6f9892edf5501028dfa6f1aaad813be21d10355b0077fef813fdef457e6438e794ca6ceb629add319b7defcc5505bf3210c266237cc4e92995790ce997f60cc649a1ca25bf79ed63c551ed85559f7182855bd19f625baaf8c551c455f71fcc1e320be72d56fe5c10991f90c7de432794dce2f1b52ff785b74c8487ecf60a05fbc211fadc0e4e43cfa292ac1fa91324506aff6f8f2911f878637df443fda48b914c6a3ffc25b905d39d3d90edfb9289910eed90f9f12d5ff8f36041117bb71257203c5f53491cf3c2f66417814b73218779039cef82f7ecd))
(br 179
(br 156
(pk 8 13 0x2f5d918bf761461df8eabeb6043b161e87f1f8296c3f2d909be17453494a86f4b9af27b95b1d89b7f1601cf19e5e8f56295d9868c5ce19bd3689c876423b5e85cf0544955861348ced8b9872e3b21faed50e1d951db78856204bb21a44e682a85778d52c584a3f1867350895ceef4d02790f24ba8cb143bba2920728d297e420d57ecde6051551563a134af5f9b0ab0d4474df37846a57bb912ecfe4bd86559f620d9bd2e54321df5cbbf441cf550f476128d59a923a1eb7d6212eddf8af893616f40ab106404e5bd850caadf8ead8f)
(br 162
(pk 9 15 0x1544f5617a7601d5b1fbad44a564ebd669860a6bd299a17a95cbad457c87995857eb54ace0ec159a96f47e1055e45eeadcc5d2a1c189bcaa95d9f5bf057dda5096be170d6b16086c6a10fbc2a5d8db12126fd433429348d3885163f079719f918955c5e1750895de37085c632ac8ced282ebfdd91a1085628b2ea5facb86409e564264ba97087332b8fea4e5d014ce951a6b7984070f1f58faf32146127343f21b29af7d13c678c244f3867341f879930c8214f184d918ccd0bac61e841758f99cd9c3c8ce7e358b7d118c3d659a7e76339d97a672b3b1e76cf8a5ce4b239a7c42b3b1a790fc2eac415dd7c862d2950fa8fdbe88a21e840f3b4a46de0279da56f0a547bb10f04f30919f824f7a127a23b271dde9cc4f459c2abcf)
(pk 8 14 0x39959146c7a15850aa6df83d3630b7df456fc03036c614783c8c9a553b341580f48af7c6bf186eb4dff0cf2ed8af5d9628c9dffae7f9c43d1b6fc57feb2647f8d4fd6f848e23f7f8d6f4ce33ee56cf88940e1881407ecdf43dcb3ef46687bed6ec5ac795a9c43d8bc2c8f674e2dc0c5b19a6f3f8bc4b861bc07f13de06ff270209f0dbc4e07afb8c46ffb23e2668188cde9dbe2d80c3697c5e153420928df7188cdf6415b39dc9e173ca8ce2a4618d7a3ccf2a3500aaf3e1c4d30c9ac6421f96cc2c313c4d4265be87ff0fcb64273007c330ab18b99905e07ede5b214ddfbf7d094c34d612a1d90c1d87a5e027b17873412c3ff4d0784e34bbb03ef8e4a51bc32295e35b21b0d19cd1)))
(br 144
(pk 9 14 0x37993bdf86fbf49077be08d6bee097376c84ef723cb90f75adcfb818ad4ad6c7d26808e4bf1cc1780d6a563c38d6a393b63f70262dfdd5df8659a3d27081dd8cd8b1639b86bc3d8607ccec0fce9c798b93f154dbb63f70c7cc677692019ee731dcdb1924f7388eafd184bf1e263f724e11c49c74437e3c5b0e5b5e061b00bfdb5e3bcd8fdc92ce22020b8a4938e99dee3c0e7c925f7eec75aa6950572e66b7c7b083b99adedf1afbe125bcf79dccd029a0996eaccd1e6b8eb56fa39df3de6204526db88baf0d6a3386ccfae53d86726fab51147305f7eff66bedc95a81b76678f1b919fe2211887763f14906eb519c8ee45fb5e1572461e0f02ebce772cff1398ce4b56429222759f11d96c4f99a3d34ac5833e6f66fb08f1ef99506f4d5cb586b19669bfad34a8c3b9392ca48fd105241e070411e37aef494de6190af09ef491c8115b0ce64104dd6adbe7f951239b7bf07a4a9cff8b094649ade7e3789c4798563d2a1e9db598c0bc02fbf3f1e1d8f1916be2dec598b3f49671380676644e0193b386703c201a2c7b3d19f634e8b671107ab77f8198d16254e9a54dd1)
(br 95
(pk 8 14 0x5e9d096e2fa13be83fc3ee1b70a2d242a8c808889dfe9a1ffb84d7110c587a495e60047b6bb9363c4d0966c7953fcbea1f167705516c203270f6d0783a58ca87a7459b1743d259a0f00ff820950f4e1087b6916dfff399ee87b680fdc1e47ecde2a4d6d47749a946a73f74efa0e492e26103f6f7de93f503e3a26f8c5721bc41a26137853b99adf05fa23c06640ff700e37a6d17d01ecdb937d34e45de1e0426b446f5b01993ac829a5438c58c6e1150d69a7fe115236fa22a8f490a83c2e1c47a48196fb964b8c82f7226951e771c46f0073372df151e151e3421e71496fe10669520b1a0780e5c736f2d8780ca996fa6d1bdbf)
(br 88
(br 207
(pk 8 12 0x3cb6632a0f43be8031f53ab16c765bd789d8d62566e2c425fbd39515f56858f6bbebeec9c72c0bce4fb89be5476dcb337e3cee6b8560615a701f5cdafc4e7106ffce201df9903dbf033996e7a9ce6e2d63c12f569cda53c666f1bf3dd8351ac6dcf7643b7cda224aac32e4b7b38f286f11c22731879d8060fc9c824b27b34de9a54159bc559c2a208ce946a1f12a56a569798d9e1d39b4dfbf7da20e696f75583c9ac6e239afecb68e63dd83f61d5f57cce6668ad0f45f43dd6a3c56541ab9958edce1e8b3a749)
(pk 8 13 0x8b274a37df87136b1d6a5bbfc58b3e878b3883db7983d177eacf19febf323b2dcd9cdc46f6fb7ae5be12d77e3c5c8de35119761d3afdf4c239bc6ba1c538cab6f490ee4f19de314f93c6558ed37ac673ef01ab1924f7788894ec33df895259224f4a9dbcad10577cb915015fa71396e154e6c03f1801e137993e849e2f9bd34adfd1166fd259a026fddb0e9c43bd60eb7b5b2217e65beef056e37e3baf1e268dabe26f4d1ad2b2213a6dde54ee0faac56327fa6959b8ec013493b68d950f3b813e67f9b0053b7d9c781fb391ab19309e367111fe6de3270db4a6950f6acde9df688af9c7b61164e4c55ac137145ebd6fcce645813b222227cdc55be9ccde633b1b4ed5f2756ce38808713fa3e3494b))
(pk 6 10 0x1fee2e9262ce3844e8bcf308b1f1e7bb2dab09d6a24b3421ff0fc1aa1490856fee1f97acfa1f1bb0fdeeb11eb683ff1b88923dd259c6f33d5bddf53d1))))))
(br 106
(br 111
(br 163
(br 172
(pk 8 14 0x199ec6fdde044475c1095bfe58835b67fad54ff27a2324623ec5f1f89c05f5fffcb011affe5b0151a602e9d7e00ad9d60eef155ec661d293f98e849e7499f62f849faffe7b8ff2c44e6c1398b7062377fdf3ca29a70aac64d4aaf63ffc7b11010e8d5ec0bfef050e3d383c07dc3d888febbe0f983329f58f2decaf11ff02aef0350a4bd61cd289f013307fb4f441ef2c05ecbbdcb2efe77ec92996d9f418bbc4799cd48b3fce4900dff8c08b967367c355def6f2c6ffc428f8a795ec5fc11e73531278ff2dd413e07fc7ac07a5ee7f1117ba27f9396c757e3172739a51da641bdce69d7f77816b)
(br 144
(pk 8 13 0xe8866f7793e2f629edf6d5df5aa8632ebae2c2ebae2c06019da2e89e9445563759740fa22a87a8bb58fe29c3d25f35bdd6aa2c7719f11bd8d57dc379ad0fcced252804ed4294406244cc318780c2b5817add457c783c4691b5ee3f729bae2c341e7b81815ed388baf8f78b5dabdc943da3d7be8e7efc9ed1c9db63d07abf45bf369e6bdb6dc907b5edefc88345b1bb51b1e222cdec6a20c70697f739afe2c9c1f47e256a5d1ae2c348325e2d245f11)
(pk 8 13 0x1af5de0fbf024a532de5d00a4f2511a212ba7dc60a700333fe7b4ef1d13acec636bcece580e5c6f53fdfb8d7aa8d789ef720d5f7ba5e27630f71ff5e41dde044403c19ba588725897ef4e8b1c91e22f5fccfc734e7f938186a3d032778cda223fc0c53dc91a822d71ea543a7bd093c5f648c96f1bc277fb25e393c446b399b47af188a53fa26bcc6a22883d2bd8fe26bf05384e392049de3a22297370a21d39ecde724d6152bc65143b043b7307b9854af75f1c8a50de94bb44fd2698e583c6b534b5f3ac2205d28e819ebdd66b72c76171e35eeb4a07ee07a1539ffccd7979053313815adffd6ecd7804e58d7af1eaef766bf981cdc09e140a9c87138f528180c622f79e8107a07fc5e5af030f42b9a79bd175)))
(br 91
(pk 9 18 0x1374ecf8ad66ee22751304f60bc949a62dc666d5dbef9b489c9bb8804ed2f5109d41b870b1dbdcf7c63e8bbc861662fcda59fd2c45fee9ba39169b9377b45f1d6c3e21bda4dc490099c313afe3a2f1122f1930d4c0bd0a9aef06bae3813d8661a11ad6e3047c34933827c4739a63924cab50ae91d5179867545e92089d66ef78924a277ba2f013a9baec19865d074ae9bd083abae4bb69986e4bb7d875da8634f76b93d633b10ccde0091a66f65b5ea725dbd6c3b8c3e35a869d40d0cad832ed757ab0c28c6f662e4dc04f4e73de8bc1ea119a340f3d014742f0ceafcf71179d508cd292c4b00e2ff6fa22da198a7e5fc8623a5f10222f8b2dd6b71869da034712562ed3114d7fda493382726b9744a2ea35da75b11d4ba07f24eb7b312ed3c10cdb5724289)
(br 155
(pk 8 14 0x1467f0659fc2f587529cc7445d886844bf512485a7b0c76cbbd906a6940d30bc7f8325892a37bd60fcea8be0d2b3f9daa23b7040ae292f775bdfb517b7c165cf7f70b02a2f22ff73a3041a96519a944e2363b7a5bd739a2cf6da22f85986735167f4b748e933acc10d28bdfd89c0d539b689829214f71b68ba81f86817c59f16bc2255f71ad262fa78f26e495126ea3ec1fa4d322dfe45a8bf2215301a0c8b3b20e35f164951a795e26ef6221d4a068cc23ae7b9378345d3eb5044a6f6fcb7e1)
(br 171
(pk 8 12 0xbd57abd4d7dac375ef9a7599e75a79dae761a343b58b9f87a1efbc5e4f16a00746f47e25e2f1e22da097648fea7f591c066bc30d7d60cf0d1a325cf4f7501fc9ed074f2467868d392473b4f0d390342bc3f47bbce7c5a888068b2ef348e8f19fc3ad6771fac738e3f191ef537deed23dd9e46404ed3d863042b7cba0d02837b40d1d2143f3de2fc2108fd6e7638880fc149154063822d61be3c45bf0d1b063b40bc96b028170592057b962b66f8cc5eae4851f5b605b0de4d345eed09bd83415823dd26d5da6d5dad2bbc8bcea0275d897e9e3c61aeb034ea2667b576893c35d6e71d6b064f58aa260ddacb8d6da8999802769ebd40513332c414351a035ad62550502e0f26389)
(br 179
(pk 9 13 0x1b4e87fc73abd460ddfda0cd385786adabd4a1ec361623a71dc74473ada9792117c18e639ef2e91c1252dd9ff1e165bdde5f1d00158c76185aee390de4eb825f24c9e8bd2cb8091b12e9575cc43378cf1925ded44ba4fd7305630e3b0f06b1ceb59179278505882a78f2f9d2940ee3cda2c92127cbe94163e0f2460b597ac903ad64a58ed4ee3592e95b549763acab2e2f4bd1a9d6b1278286f2421dc91895f7a2c4e58fcaf78d063516c7f4b1d7a8901e771dc70d2e8eced6bba4b60a1a3c2f47a4a8e10657b86050d8e16ceea258a0c3fc7077b1419c47cb85a80de490ee90d19b9cba24052e89ed0e75d8b8cd1dcf1ac638130ef1a488f6346dc0eeda39c30eef1893a5ea0c5536b860d5b0136283bd2d9b45e8936bb1eead8c366a89ddec71e508bf0c490196d1e5f830ea8a1db7086ddabb4241d6d0997ce48cc8f719db8272e94a8d)
(pk 8 11 0x13e696010f01aa5c5a3fb9b05b4b2171096c3e440b7702013884362213fe71fc64753c8e728bc213b87bddb4e9847b87ba8da8b0f218bce944a28b4ddd8966d1e5e92e6ea2ecf71eea018e9b5160682f909d251e1b4ebb8be9e309b0858405b40f6d37861b1281f279175a8685a7f242592af4dadc25f8dd8ba131c9d0769e369376199d5863eb6c0f6d4192c36d88da83361dce92eb769c308b0d6bf788178746daf638bdd2097cebd9ba895afb9066d458068b363b2dfdd16762fc28d3d))))))
(br 135
(pk 6 8 0x17ee4d13b473e49081bbc4ec51bac984ddeda89e1dfc70b897c9aa8a788d1d7a853ad3d3beafcea0cdac8639193289ce7b766f46473adf89cf)
(br 103
(pk 9 14 0x14426a63a4370c53494dce606bf13b6a01972033ff1d17503ce580a2c280242768f360c706fe986bc1459bc0c4eb5f1eede303cfc1f90c5d33adfa48cebf588675f818507a4d90c9e01891edf63b5d2ff27675fa982ac819984a14f18cebff492e33f918564f6b7d1399d8a284bd774c58de9feecf744d9cef2d821d251034e833672d9c0e964a1f480277c61ec310febf4f6872fd2eb837f1f3c11fb793db0ee88ed90749637bcee71cbd1e94a75b1a23b4723f25269811bfc7a69d72f82b916c02b958c71c91cb7263aa8c7079c4764835ce470184d8f837aea068ea314bb960f012da8b7ae77efce48e9bbdc47468021e773a92ec83d628e2c8f3bd3363183375f7458671d9c268f03c849f05634cea5c91972662153396b77f872d6f823f9fe77ac4d3a5be33c38f7e17)
(pk 8 14 0x179f3c018e7a45ca6fce75b7dc61be8886fd37b23acc46707b4e45fb950623045da777b85fba7049a844604eeb61cb7f1c2e5505df6f4ca367b41da6d625e885236f0b305cf7705bbcb91b13b1efc2f11d3d5928843831efe9e28d3d71349b8ce0a339c3f1813a39e1d6f8d3fb54c74e48bd4c49cf1d42e6793092f741892f71e72f68a34c35fc9f8a98ce2f46513a8cc8b4dc97f78bc1cec642e549a7cce528336bdd246f74dc03578afcf48b4dc8f9c9b8e90a99ef7f825fa2d448b51422fc93823a4bd6cd39c37d))))
(br 156
(pk 7 12 0xa24cb23abf120f2887df892d7fd562b0723b4e68a3f1826136410dd2136b46d2962da1cf783bd721a2305241e2d87e082fe9bf00946dc55051e6c4892c11443c876219010f06ad97a7bcfdc158de9ef1fc588f06adbf21ceeeb5fb41a1be88790e2c3b5ddf66b9aee9125dd12627de45bb3ba04af507feb5ef48c0e81af90ed71db73f4c14389191eb6155d3)
(br 166
(pk 9 12 0x8e711efeb486f3f534586f392dc98de391aa7010c9d92682b7a4b382189ae949bf021a1043053f6f490bda7ae73e31202643cff5240fc864c3efc019292c9beb4f686f49109dd05bf096a677ae2ceb87e423f84305086df0e92591bc7abf5b1675c5234cc8bbbda73e31edd22fc449873bf1e932db58e63b25a12610c709f6ba525a43f53458753d14e1dbcb2e64b1e934e0067e4c79aa67b7efa8cbf19fc4effa7ae5f87ace2d9286447b7e4ec45fa98f40c1eb25bc29faa61b0a113bacea7fe1e82bf4df7e6419c17a9ff9c75c787de87e7fa09211d90fef8c46b1050288c7f77474af4f7bf75c02896bdec3d31d21938bc63f218eeb7df88b272182618fbed0517c531fc1e5c69c2b7b3a48434d165ebef25a2ceb053bad7a7fe088067e23a67e9edf8ce04c8d2c8612fd9bc29d4f453c8dd40564fb1182b78eaf6946a050de15d61d3beab)
(pk 8 13 0x1af3f320c898866ffaba847e335ece0c7ef0f02c387e85fa962317e82fde8bd7a633833f787d31b7eff6ce8b3ea581efa7de1e3fd3ed04dacde3df789e1cb32191e4bff7a2f5e14a64253017eace2780b4c57ccd0e3df7ebdd798608f4583d1614fc0fe4613f5458860b4c7175bf5610f687e750783c283cc47d55f1f98c5d356054587f7ed3e5842d2458296c48465b872fcce462a87ad9cc67ff5fcb89f2c1ec6b06df81a134cc6c48333a99829260df80a4318f963e5c4384edc0344d3036fcc6c4311907f249154d7f2e3c5b98baff93fc7b83b109d7f6e05e0c086121bdc9e3cb7b675bafd4cc40a455e41df6c2d7c1323d6d5c7)))))
(br 163
(br 112
(br 166
(br 106
(pk 8 14 0x1f9ee9813fd6769920bee380a7e1e537b3d8d50e9cd83f27ed3ac0f32d2529e32fc22c9471c333d80fe69cce3931240cf987a543a736e917c5fb244e02f523ed35291bcab1d8f1ab3b7bc7a17a97e37f8163d2513c084e3d276409e2fbd8661a9ecf539b031ac257765b5075329e8b4eaa64b0e9cddc89a1fa4827c60fc248d249d920cffafc9275990891a12da92c9e25011fa4b242db8c01a61193d2fcbf4cd6ca125646394d6b46a089291872badf1775e935ad3d4e141276a943d6b92ad058c96b85cd3f77424fa75d68b9be97c558ee897051256c91a82e689c69ab8cfc08c9e140ac94e6bc9a1fb2449e153a4a52caf46bd700ac80d93e3ed6f)
(br 91
(pk 8 11 0xb28e0fd1cc813c7adf8ab4266f62b7d3b2138e023c5cd91f0a6df65f53803ad80c0413c7b67c616856285b6b32832f61415e66f2358999568f8e1f08fcd4c79cdf47b65629ecc886ad7d31fb2a427a7ac898bca5acb989c3f5e4784f4ff35625bb218051604f6d5345d3e6b21934fcbc9d476acd33a8d4a78a874ede1ccfc3cc87e430963f8af6bc251ab153863e71fda949)
(br 111
(pk 8 14 0xeeb5994f4815bc367b8eca640a75098a6a75cde133bad6661609af63bb415e658ed7bc8071e8c901f5c538e642801e3995a5e80604c4b414fd0d6f27b338c6a2fa9c70f58a6ffcc5314094fc7bf3ac94ea4b130964e9f3d8a40e313a85017175cb538f3d9689826d7527b134f7a09991bc284e1e14966612c7a065ea7f66df4ed09e7bc9c7b0a1e9332a91f09c3c1e4ff529e0f939309c3fd948beb4d945b6430266be4f327e8b3d8fc3e39ec18fbc5439d29c5f017c7f335e1fdcc7c873de2a70f4f59290ca61e1ba07ff35ea7ccc9fa900a2ca6eb086ca01e2c14fc0fe62f4ce77a1eddd4a089ac2baf1421c3a76f49)
(pk 8 13 0x4d0510d682d1f1c1e3ea43f0f32ca49cb20b0dabc6d627d71f06fd89ade19d3251990c9ae90160ad6922461a79d60dfb6b148deb89c50992f37f92d1c05ac124c853aae47f948fab794a4995c93d782572249f52e02d29333a186c26d64d015dd7a5aede273dbd2a4121b597743785bf146b379ec336b590fca765bd4810c9ade6b3f0deee89b5c6607491ac9a6bb7a74ab7b43d21dae9c7bd723e0da8b3f095d53b7a483e4913eb892661e832a4de92291e8fb5d0c93c09af7b46af1b59da269ec9bda3dc9e152eb8925c14817c89e92e9e7e87ad7369a0f50e8d6f5add))))
(br 162
(br 171
(pk 7 11 0x55af6f293f03fd78a0df82540baf25dedaf451e0f39637807041ffac4fdd5e7b4fc60f68d793325a0b0c8e63f8fc3f1e02af1472cdec578dd7ea0f1d40bef20f6545f1f821165d4c7)
(pk 9 14 0xda9682a93155f1feca672fea7d51d16459f50272e98f207fa63db1a2d4dc63158c72e38c117ca68bfa8f9717a3c0f3185a673a907fce0b17af0d782b4fee984d8260fb8e3c3f53252d13c17398e3aa8be1551d8c6d4701261dbf5a64e0f8eadcb0aa3c774ca022981320529a555fa8d78f3b5b51908aa9fb7839413c7fa6047553630ea9c3aa52abdb68daa576832e94687a63ebe54af83ca515f12469635f43750751cb1e9df557d17af1af0f6f459cb013dfe4798c2872c0a3c4f7f93145d7c31b287a2d169ab154e5805af14887f021f4ca4495cbfa9af35e96322d7ba81e75398340ab0aa3c04159400857539d545539662269d7cabb0c4aa188276438d8dd46432768e3f44dd45aaac6e5815486bdefea6432630c8c926e708d1fd658dcb1f5fc5c1b9daca9ff921ba8d62ca9e27dac505f6a5184c72d160431b96190e375a9bd864628e235af6372ca6431fdd419717d80da6f662a55813ca45af7609e7bd4daf561ce1c6f784f2775015ce9d558d1dcb2983b72d644fba94f81604092d25a63961c6eac68baf951f))
(br 174
(br 161
(pk 8 11 0x1fc7c73ae69e07d598b1a2c735ab616d683d166c7d5f25e5050e3c0d6b87d8ccf878958d683cb626f42815c883c1f84cfc3a3457c62c68b0fd70c61423514aab9469cb82b622b5e1c890cab82b716b41f7a93c8d1adae620ab62d8fe057a356daf8b134c0f8c8897de8fc7f4512e14d8ec8337897b5e087ba4fab049f5bcc4ebf6444bc77f8bdea2ad8b45b451b8b03f84f0fa29fe97f9fc74969ce5a7a11568fe94e625644e63f83f8917a4aec8b4ff6c78a228631f914123ab6b6164384972320ab46bad16b74125a8c4ef6039795ea2ab5b15449f228ab160a12f1bd56e5c7c7)
(pk 9 15 0x29d60f16f3ff203f8f41fb09b91eb5b8e4188a0f72d0626ac8b5fce5c20d6d1dcc4567de2831ebc282292b22d6095cf588ab27a49565e6fbc51adaf20c2573d61969e6b09f6961148d21f056c8d073af048d63a63e0f4188d1ead1ec486bd8cfcd706de8576758b52cf1853ac163edd1351f4cbafe60f9e8d7c1cf81aed3273cebc0bd9d6d7863ef056cf64a35fccb6cf95ec6097f6d6c3e3c00ad83c7fac193cec68bd78adb0fa2fac6345ebc29f9ae0f8508abdf617c79ae3d9147c7f35e1f3987cc42b180ad62183f8c102a08524f0c70487d60fe0a22af487ed6d2c044651dd3ef61c94bd2513d6458ca4b92b5f31413964ad6b62f8e6fa3f044e727eb096137ada2cf8b1ebc7d2b6cc1315b03fc183f938f94f76beb18c61f22814daf47fbc50cf8fe62deb1350d0f168b41a8f17f9ff9216bd25e72c1e0a2299a085a6b12f19cbf63962572207ad6e381a5a4607852d650343dd83f8ca1fd8c7c22e7c0211a5793e08fe3adf414b52787d8207fc68de44eb07f35e4f60a791afda21874b5c4989941529fa056f06a3738c06968fe3a8724fd73050e1acc8535cc51a0c7aded96f56e9ab))
(pk 9 14 0x1ce054c3ce5873d3ee599271824a263f995e68439958c07fc0b1823d4d3ddc2a1695009f1ab045f2aa7d38f0354f81055380d07fa617831cb6098bb64502f3b783ec0298a722b58b48ac1a67b0d460ebffd3e3d6d58e772c73ba8b65300f9cae08040e0e5baae47f32a2b185446f613f7215552e62c060c0044e0950584567d7aca41ab1d48a1fecfc5c3e98dc7c396021f460a82f0a7cc950f81262d50c650b94332968b7ac08dce71903fadec488b731e02b40ccb9f63f8f00c0a3c101f05f4f82180cc807824bb14540bc0a988ccd41365fbc117c78e447c11130dd825472e9f02aefcff0aba82dad15ff1355a9ee44b8a93914d8746e138564f17cff053fc5ed3c62cf20bc4e5b29ecf2451a90cbc84fae6203423352a17563c5a7fc2c3e13b3e45112533e6c78b42494ff8587c3d562fcb))))
(br 162
(br 87
(pk 8 12 0x37bd8431314daf0af67f9cbb7c583f1ca61e1769b1818b1d32e98bafe7855815b5d8516550ac74eb50de7d1df5b1a388b0f396ec8b31849579c5e3b6b9b57a449cd5f192aa270f8e9a75ab1852a45e62bb7e8d88bd8c3c219988d92621cd4fc47e83cdb5cee9d6a35efab3e1195ecfa7e61eac283b5d2975e2b1a7b63429ec32cc55c5f8432977d57767c7e4f278c853c631517fc534c5f68c6483fb2760bfcc9765e2aeb787b372783fb8ce6659cd596f04fee4f0fc041963567cfd9249ea6bd07f3946a9dbc2a380d4fccba673598b39862637365ab1b07bb8bcad1)
(pk 8 13 0x2bf65b2e7bc6594e1a2513de11454a3196e65f92c3ee6ac6cac5e3789df53ea472e7b9cd1badbe8e2825d6a460cebd5e102793d112dcc9727d131ab236f29e362bbd1f5aafc3e1b523c54e1fa3ece62f68b5c966c22fe64f441f1faf49d8cda8dafbe64ef1a5ab2a1414851bbf9a5fb15461f1a25421e112e2bcccf8f9fe7eb2c7df9f3198a3ff318c97bea9673bda3ed5c7174c516e11f57bc861add627537badc56f16843054597349d71e2b7a3a228f58482a38190fd6d1f8bdc5e5427f63da5b0968504f2b23747d9ae55869d6a9a3dc1f1fbeaee80bc7ecba20d75aa5c787d7e1902f174ae1e8837d14607d5559f897c52f6c682fa21e9614a2760f3b0f86232fdd157179443e2a86d14f3a2511ff6ae393))
(pk 9 13 0x37c8c1581a9af8af81b7c7c6bf1a4e6f1e02a2f1540798a49c1b93ad8ab4c7ab07b35f30b417fd8d69a91e0fd38a7a9a78bcad1117ab0e99f0ff637c54c6aa1f4c6e3e2e6fceb0469721dde10faf7c21dcd10cb5e5091ddf17e64b42917cff1dbbf7e8876dcefe5c2abd891d5b30bdd1563c2bf6df5c88d725dfbf7e3e4e3845f17ae16c745e76543e8535a7e05ffaa38fdf0177cf7a2f2bfe16cd445e72ad2a9e894c8b270f0c71782f313d15b5a82ac6c3be15487974275ec72e62f2a2f88bd4ca87bb15a980efdfdb1a2f9c5f5a88bca879ac15aa9758ca479a3e9853630f470a0fb913bdc7a3a6e62f63472bec7c3309afa1f2b0a8fecde019aedac9fed4d92e63d3195e9ac5fcc446a6d73e5372811cf9af5cbd1fbb0a5538d631bd85e6b2fa7b1f5307f9f322a63d4d14a175ec3e76ac19f70b45f078f85031fb031f8beb507c6f95a38f3eff91785d5a0fd6a35aef038503f5e8fdf7b8ea43b35de95a2f474f4499b)))
(br 117
(br 112
(pk 7 11 0x7ba6537d2d0de15ac5a6b758fabf1243f772ddaf0da58de27b76bef478512407ffdf635892d1ec34c5f8d610cc999302664cf09290cc9052575dbafcc87c32ca69a4fb00bceb05368d7fca57eb63ab0f789b2453f8928226549fa0ea58757f1c994c7425ed495acb41d4b0351f9d5fc73d8353a4b4cca921a3)
(br 108
(pk 6 8 0x465dc01b251b59359f4b5f89a46c34c3629a6b58d461c5ec6ddc8c1fc5e9ad6e29261986648d44d577d)
(br 104
(pk 8 10 0x6cf62da69a1fdcdc34932eb30d24b2b65f75a6dc6ff5f89ef714e5f29490926529264f7c4c91f4e64e924303c09f164924c85567c4431dd298f299264a777492ee5b7d02a98f07e3571ab83d78bde16192dfdc268bd4eee4b66a6b5807268c636a6774d191e7b928c80e14d5dee774d5a3dcae4d633f4e5e6fa1b5906a714b45e0eef74d3924a52e5a6932e02f37c40714edc6cc623408575e24a9ab4358eb18862d0b51ac6252db34c5c6daab9923215f44d6d40a960925015acb5345a2d2b4687e170d3495d)
(br 100
(pk 9 14 0x5929d6a53298fc86ca32b096149723b25de3d291b4b8a55b8a5e0cd4cc353f68c49e6608a153571c465611c5e666344408117a5b5367f8754fd87ea5fe219b66977994d18972320df87bd33d43abba98d4712bbdc7b9c639d4b576e618ccc35d39a68265717810c85721b0d5c71495c7e4a402ae18e5fde16043f74b395ff6f4ca639b6adc255c028fee01475b99bf12c061e396dd4c5d0f2e37a4e5b7014865dbbd4d5cb8cfc975284b396e3044bafc90bbf2e308bd27e559936b421e60ca3b212fdbadc45d0fe1c61639fc104b4959a252d5de62d16886bafc825e6c3528c715dcfc85cd320bdee3f9718296a5aba60fe7bc70baad778cacae33f6341f99537e590ba7e427101132daaeab4b06d69ae9f8531a25fbc12ee33f25538619896e3097b556714bc5e6d245d25045d7b50c6ff0a58cfe3c41ffba6856c6886527e9386256d461ac90d9a254b8776af75230c3f92a48a58d5d301aab21810cdc2d652f31a9a16c7ebaf62ee353763577d)
(pk 9 13 0x7b9910cfa25f1efbc8ea48e389976317a48647d11c799c31623f1781c532731be805e1182ffa90cf88198c7c2321bef45e9212dc66b0787d589e51c76495b63ba70f3180eb52e86bd9bee8be4f11c4345e927d1ac25b5974dadb9a3f23e8cd5a430789cb6fa35adc314c6d6c5e0716524fa4a12d4d2436fb5a861937d465d648a653619acdd6b8d4d171e34212da68b6e52331a4bd5c297bad1c47c29a636929643192f72bafc322f51eab4d69a29634c6a683e52935b617efa5a6bc69dc31b7749241c6b2d4b774117a4d65a9a6f0c363d5866b3999626db8c626dbd313403fa9b5a7f918eee3e3925dd96534c71369317821d31ace91794c1aaf45795c5f53cc4930d69ac2df71b417d2d5d30c8b5aceff812c75acfd5635a67eb9dfa790031f2d0ca91a95cdc797006da8d4467a318ea38bbed51cd87a729af4b01896a698f8b249c278f12b503a900e25d321b1a3dac4d0f1dd72918e53591a50291ec68e74f49cb4cb8cd6f493571707b943587cbe4f2966d5d6865d3731961f772983e526d2c36258e66c96d7b51a8563bd319f0d6ee6d298d45e52e2925dc3c772309cd86bc694b1ab82fbef11a91abe85)))))
(br 112
(br 111
(br 172
(pk 8 11 0x2864cc194219f897a27fac0f2707f494a0bec15b114faffc9cf1a9a4fdf279ec09bd9bff78d7ec907add3516fb4e0675896660975cd66625845a06a74421e6d6e8c15fa2d0533e627c13eb2d9a9908dd60ede479939a98140e4e925bed49edae32425f9b443e309e7db084d34912c25d378d244b0074b1a99048991ebdb84c25ec7c3982f3ac6bfe2352bf5a43)
(pk 9 13 0x108eea701f6efbd63c67127adbd704de3490ebc76e8c19da83c1e6e5f0071e4622fd36b2780ef889f1881adb9c4862701e2fac38fb0912449f19f5dd4e717de1952276f1ec444cb7981f6e1f93a487e6c875b60cf58b4654874fa4d1a58979a41b01999a6ee08632de258eb2214b25f47a36bf13c64897a90c40d3db87407af1e0ccd6324dfaeb06ccdfaeb87777a143ae1c3b4afd236f6121875c9e3d4eb49870eea5758d6eb0ade642746047997e643e3c1adda5089770ffe9b04b620a3d961f2729047c6bf12cded427528d243ba6b3bda8ed28ec3facf183fdf9da3b7f78a22c289735856f00ccc290ac246fd0961cb7ac4bfd6b8dae5a07946d25f397dd615fade647589613103e071917180fe909264d77714bb4a0f610ffe8324ea5183e291e1da5362575dbb241da5f7ea4895ac576a17d89c961f1ec14796b09b16843eeee759297a7bfea75929c6eeee8f78cb5e9ef425227bc7ddb091a481294094bed848cb4764609232d4beb024f7bb2723d7b721d3))
(br 106
(pk 8 11 0xd28977743fd61b06d669102f03127bbbf7fb3ac3ba774ca5ef4cb49274ade105722d3325c974a8724f5bd6033734264f274a195ade8d2980c2703163b527fbdd8f67b17e4f05bf14e1ad289e06082dabb0944f0829dddb9360f2b98a67664648f48f08de809772fd393d2872bd2396e335a506ae6656b7850eb97194680624ed592b91cc9e1c65a5fda89ab9a7030ca1c944ef1ed7ef767b0825a87ff16dfae45e9ee6a3517a670e9cdc7)
(pk 8 13 0x19253677720f6f0ca58377224808e2b66b9ddeb7d30dbf4ec1e37723b049bba55ccbe3f24b3b1ddc77a0f38adb7e280de282ad93c0f322d39990b44a6e28942da68909baf16fbe74dbe5cb70f8e7af0c6352112a7f6a4f6bf14e1c5f9925f6a639bc2ca9388b2a42de64d24c89c3d270fb8adc25492d1d67cb695e31db2162953b986b6ea698b7e350c4d7e849cb15fa8626ec06a4c07f18eaffd990924f4e1c15e757eb54c7219ec5a4a0390c0a4e8d4f88966611e64cc850b12c75eef99d6f7e32fd2e1c487fa128074d10d719c8bfe6b5bd6c7b358864f4cb20874decd6959117e67c65c64bbf422642549590e4b43f6e4308e925abf2711f7cd4e2a3)))
(br 97
(br 172
(pk 8 13 0x658bee630cd6bb8bee76e6452922fc75d975cbada97b990c80ad6592f2bd3132a4781a991f3a0323597ff5f9381f4f15f80e45e65ac01d7e641e3eacd9ee08dcceaffdc978721856dcbe2342223d90a916af3ee8bc78bf462d1eabf576e643dd65b98fc84a6fd27083ba97c3e0732d7022075a03d65f61fb759900e32b65c0719b872d5f96e4b2dc9674ec5223f0f362dc6a77fcb7f75f996bb91343ae5fff45e03992e40e95ec99967f5d66497268c410e5d736245eb90ad63c10dd7fe3e0da38c66e49a2342bc5e9a4be46dc99baca1de7dd625257427f95c8eef0597c8d35919ca7fa6db9d3fc7ff311a7744db8aeff097ff2fdde6c3eb6ea189bf21addf)
(br 162
(pk 8 11 0x1a56798caea5ce26c32717babc20ded456e2f797738996b22b367bbefb0434ac68436361c52c6a582ea9634ff086432ba971752c8c46195d3f6f0a097e5d292e5d5e225dbcf7b58330b09e70a5ab3603e641787e1937fffb9652be862e67359710a58dc20a134cb79fdfe1808c7d67dbb690c9ef16e9731c2f77e2c9dfb1b54d135bc58bbf6d63ea7d5cbec9ac32e61566e2f)
(pk 9 13 0xc8518ef9a4df2870b4d5a03fbe62d626dde31df61320f3b89a7bd388bcdf0b573a2ef5e8c23b77c5e30b95cc41b7320d69b178dffa9be3c2adbf15a9f9f52d8fef435ad8fe2f0963f763b4dd72f261dde2bb946fc5e41bf15ab7ce95b0efdcc743a62bbdcefc283f45e573b791b43f05e1fa2f4bec990ae5bc5ebf6f1cd6d0e36ab92fdb58f09625a2ff67bda47dc4fa269f43cda082351f3b07b0a90c83d8417b885de5d0133842d0fdf0335dfbe97977086f5d0661eb4fbbe9a43570c24dad407322b8c92934077d0cdf67bc7c01d6ac20aebc6f32e6101d58fc30de2ba2f7d3426ae52fea10c4b0133c226a063f0edad9a2b9724d613fdf0eeb6c6b1af7d375c12d3c871a689fea2bc2b6dc2e5aeee7e89763407b119f6ec7e2f007adb1ac1fa5e03ad407326f8bbc2221d6a03991fe6dbb8b9039a65f6b1e5baef19a5d5def89ac07b9079daee00eb56352c7717fb1f00efa192e89a192ee1ff25b9bec235a69d0d6f8996fa5fd437c9caf7790c4b1dc9cae666f1eb429b)))
(br 162
(br 87
(br 104
(pk 8 14 0x6d537e2f63157acb7d78c1dd324d5c6547d50eeeb0ab0155b2c8cc23c64346a4c215bba1e2b111ab57698bd5882b8bbef19a1ecf82bec57acf93fde6de30b739aee9eee6fab3e2eaf50916632165dc618d5d10d17cbd88bdfa85a6ec62f31352e1fa5d9a31b2e98bda646459093bb0ac8edcfcec8b213b65d30cba6fa735dd185ccfd1781a9b38996e78a06abd3b0d57a7e713b39aee8fa81276697a39a764ecfb2e9dc65c60878d1dcfac5f2f620fe5f50dfe684ecd33e39799d953f55c9e0d4ec4be645cbccc85bb85898cc9192d5d0356495a6268ee99628f14b8c4d07e5379d367d745decfa682a31c4da369cb8645ecfa6953f076645d234d27186323588be1af64d362a1970fc29dc5c6469a2184da7b6c5dc3ceca9f17b46153d9)
(pk 8 13 0xacd629c304bdd91a3d8c5e471621f27e28b17e4b156471781c6b0f5911d8df5b8c772e84346c90ee2f08f172fc62f293b22f3149f71b34761e27fbc76534eb51d964ecda53389de2a9466d4d60da993ccbe6b76399b444a68bf6a3fab0a62a388cd643051388637f78d78d19717a69fa0ac3165cf1586ba011fa3ab108fc532e9f89e1f974f68ee6a91cf0c171a3ea75dc6ec1abf23b1dbf264330e277cfda301fa83d31b315717e10fad30f29f1c2ee1e6c0d6cb3538500b770f363ba36851ca6db2cd648da163174c15d8ed9a33f8600ace1ddcec774cdfdf27858a2f996ed7d9760918b9961ddafbd761faee76cda645a99c458fb19bb371795))
(br 82
(pk 8 13 0x1ee21986ebc68015bee4b998bc4b5335a5c4be19eefb7b4c6d088d354e4316d977591929aa1028f26b1c35e5f0c171a2f8ec6ccb036760aba9e4ffbc23a6b23717fb04f31cba1ecc9cd596489c3f0f2766853c610565d99a324772737f7c9e0cb0c8fbf03ffc7f4d9a1fbd9b8bca87178c425a3f3345abb4c865306b39a465b4ccb591a8548dc62f7bc535a71052fc4636b2c3715e20151e376a0fc8c86c305f18e57eae32e346233f5d6b8c5d47b6cb8d64865c0e1f97bbea4e5336bfdad9a972306c4436fcaeadc514eeefa9f5e6bbcf73dc97c5e3c843aee335b345ea8786618bc14a9f996f)
(pk 8 13 0xf80fd46fc2d703e4f10e3c8dbc327163709f805cc0cb795613f06ad7bdc3149779090c2932efdcfd805bf7393cac707948a65c4652147fb9fd4563c8c72cbb7e2823f78a1cb17bf42b1c14e1b96dc02e77a14f30f7f88c52bd976fc5bf0c9fee6bdc30a479bf15f43147e0a2dd1c7521fe665f8c7f148e2ee2236f1ef7b6358a0abdf320fd5dd1ec82c32d62b9452cf86a213697781117811a990823f724adc709b12f8d22c9dbc4bfb378da8bc246433d9bc28df8afa009e351fb5f850a906a04cb1af462bfaa3b8f8d2c5d10cb8c5461cf1519ce3b6897bd4723c3f67bc7b8bc3f1c62f1e0cb3577c72a230f7a58ce186690cc6816ddf919938e19b4fc52fbc7f1f0d9)))
(br 167
(br 87
(pk 9 16 0x162b76bc7097c3edd77b78cd5dfecbae51489c394e2ed75a336e2726beff915c7855729070fbe4f4dcab94df273ef4dd72575e3e7c5887cfa355e42d6be2a98b4f6332b1f3efc96e3ee10c63940572fb31dbad09dca1abe87ffc99f1e2716ef8223319f0f5733efbd3fb2b1f98394ac0dc51c84ae3595eb86f03984af5a8b10597d0ed63895c6b2b4fae3cdf0d6c68fec7c3b95c2e58c9abd2efb37a77d1860661b7872819bd922b6b9acfc91ec44d04d97fda8614025d26b7a793c198036bf614b95ea87875a8ae3d238f8632b9351fdcd4e65e9c43965f1aa914e57b78bcaddc5315e38d57916ee50a8bbbf29a239bc15869edcfa0fd30b5728d4dad60923bf245e5a1e8ee5148f4c60f6dcbbbea358bc9a9f43d5c3d9529591aaf31e5f0e2f20e5b8cd0f6b5e5cb87cc0cfb06a5e4f6c3198d53958e4715eb515e2f38e15674a44e28bc8bd5aab86f4e5604c5fbfae37bdb7ccf95cc8b1876b1e0900745f728e2c40c2fb1f1bcf18069b897c4b7aba346900d729e3801b58db2ffb0ae249dbd430a066265f0664bb789106f5438bcabb)
(br 106
(pk 8 14 0x5fcdf7c9c1217aa5f93c4b11209ecf6412c89a6c909c4e22df2097e4e02fefb691d376f80d2d5d6a340ef27afc9c2f507e9e2e4f4dd748203aae9dca208eeb4282e6b96ff2d40a973b8c926e77ad44b99af7279373b9390415efd173737ef8ae7307d94e3b85fcbee56befadc33982441bb841760060bffc7a0be11ccd2f238be27c16a5f1fdaba588b125a208b441f8a725e122cfb6a6b1399841f889f1684882cd1384e6241092c9ca3513b6bee811574bf76e12c35f617a8d6255ce3ae33e66e18c6a66b6f04b13eae662910306aafedca4be17aabfb20c2c1113b78de09c82d766888910b73a4b5ac36bb58412700cc64f5a8ae67dcd62f)
(pk 9 14 0x56a2bef847d8f49ac87d8244def7bf863d9efff273d9bc2b90def5d3fccfaf4e23359f53ff3f1ef5722f2bc5efeb9be7fb0cffb256a23ecdf25f0c076f3d862fffb66ae4f66f01cd3bfae628071ddf95c177cb939232df97c0beae110531a337b4ff6007df635c95ede5056f6b1e31446fc9cae5e20d5fec3df3fc9d9ae50bbfe57d70577171115e863c08b0cad65f7292f9775c12c5bbc62a3dfa113879bf1fdcd4570394fcc6737fcae3d6b30c72879e9395f99d07d62c076ee537d778f426fc00e18299531b4054f7cee3945d3de413fc9747e46919b977c6a0fc063cf67bdbe03336d57858d61131aef0d6f359f5e9ed9f3f2628f5ae6bfe18df7fe4f79743c4217cff2fac2d6e1e17784d23370f8fbeae42ca63cee96b43210c3ccfaf52fdfe7e79ef8575a421cab4ff21bfdf63709febf21277c44e5c6df6bde8b575adbcff30bea35aeabbde02a580c9c0378d7e4f867f8fc90413ffbf3fad700d2f1401938f2eee6b71ef4bda89c85f5cfabfb7d)))
(pk 8 15 0x1acd71935a3078c835eb87e283abd2bb74f2c918aac8c0e62270eb58d6ac5a01dca768c283cec2dde57a1e3f0fd86353a3986a743d38ec754ca60d4edbfb8f636b5d690c778a8ee47e48cacc54be8bc8d2f6e1d235b841c51a219c809b7d70f8e69e47629a7722938989cc5e14d378d65cc5320e3a086a51dc8c4472e720701fd4d31095cb952756ef85369bbac842717bb4968761539f84e1d53594276e51d8bd77179ca792c9cc3522f5718d79270d7dce8d3e3a795))))))))))))

def case_2_1_1_1_3 : List (Nat × Bool) := [(128, true), (129, true), (136, false), (137, true), (138, true), (139, false), (140, false), (141, false), (149, true), (150, false), (278, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem case_2_1_1_1_3_closed :
    ClosedState 279 (0x20060300000000000000000000000000000000, 0x4000000000000000000000000000000040390000000000000000000000000000000000) :=
(br 142
(br 115
(br 106
(br 91
(pk 9 15 0x7786d531a94a485292c942297ca678e0ef5333a4a3e126ea233d7e85ee6674f228a6f4fb3f17633a9afc75b3835a3cd48e92da41dae7ca539e735f90bcefe733d446e5fa98f8947ddf94477d3c5569c3b71368d742f0f7b180ca699b5241095d349293bc763fc9d0949d8df77cbc776485e3fd17cd49c6f2b275b3995a9a744277617317abb7819e78e71c67bc5fe61cb4ec8a9673f027e6a43ece07695912fd5a93bc2ea71380def138e95ca2fbf0fc3edad60780d399fca18c077e1db3a52b9b9e85fa93bc1119fca38cdc162ff8ea51793d11c43b7bc67fcda8ec3fcebd49e6e758cc330896c94bbce4dcb6dff2b9447f954447a2a49b8876f8cff93771f979cf95376f391d8bbfca9b9e83de7ff28abb689c75a7daafc1e4e3f3aded4f6aa430c5e95bc470fdf8da8887d4d38c896d4d4f3b397e212dd10868b183ea29c3dfaf138ae32df64f58037bc9ccfe51b9d)
(br 105
(pk 9 16 0x1cff17b1989bb1937514eee9e1103390772224a8bb6b04f445d497605d3f987399a5c484dd2f6dd87a5ba90583b1edddac97066ef9d2b6e5e0b64f979ac954f749f28fcf9c974756758cc7bd1c9ce5d81eb58d6124f97b9f38e76ea41615a7293bc616d41ec2d84cf2f0498c9c7c7ca63273936bb9b9b5073ff2e14998452ea791c849ddda0e13a13bc344e9cc3e0cc226b4e758f83e8e53db52535a71ef3e722f03fd8cd38bd4e92ec3a1d4e250eb58f4b23dcf8b98e35bde0f97e62f8f79ce1eb69b8667c476eef5857d14ec8a96704e7bf911dfcc4eae1d819389ce4a22213975d83c9d5dad911749c2ee2fc702271fbfcb2cec3441e9b93bb29e49111359284bf1e4477f3331ceb9f8832023d0f40477f3e70f6e5ace6e45849477b5c447bc924e241daf911de0f24939ced75cfc5d8b4f7ab85c9fde94d1334235df14e02c3c9c1e9076b6d401f223bc44763bd2f31ae334f47d9b)
(br 154
(pk 8 10 0x149d8520be61cb1d37edbb1af66dd482ce76d43d1490f34adb97806a843ecb38a4a178123bd6d37671916157d35ff2494a100cae089caf781f330d72e71f3d074949ef8ec3cc1603e52713bc2f1de8479b0afd64df5e53cffe71eb6195d082b9b428e9b8be7f9ef250ee395f1fe73b6ac8e37f94129ef42f0f9b26e42f0ff383ca4aeac48269755bdec200e29e73de6d08e7af8affce22b573ac66e7531f99d)
(br 112
(pk 6 10 0x192717886dd90bd6864cb80b1faf9fe7f45099270c93ad00b5f8afa76752f7f58070c96a13df726d4c94b813e02c94e14cb80b0ebaf94a767648f87bd6c9fe5e7)
(br 98
(pk 8 14 0x844203332d8afcb8bf3bd08f01fcc16158f15a9eecef1cd28edbcd1eafb3a703cedabe754837c0efdae3c42f3b3a6c27e65b0edb86e0e83a95f957c9ab943f9b5cd82e385fbde0639a98e04ac6ed2b0c224b0942f4230e5c42fd7098e15639aef781b2caf94ce276d4a11086e735fa98e3cc55e8d8a5b52bcbc00694b4d8d436ff7142f15f38ff8066c2b0309c5e69d24315beb72e1d9d4201c58a913a619ae13be0dca492959666148bfd96067fa964c704ab6de2dc5f8475a9e352d0a467217b98d8d4af4a12b243b8bc0f8a9e88bf3d30cac942ce1df9e864ac7694eb1825f49ca076f99233121b1d5b8ce363aecb7bf4f37)
(pk 9 13 0x1e0373d7c1eb606ee77cb2e7ca675b211f1bc843f4435d8ba9e02c6b1ba539513b2bb9a506eb9d70d9089332f2738ae662fadc870c42562c55ff946fd71cc375876663ef57c096d625fc7e7f9457ffc94e77113370bd47774f2f5ccba6d70ca784d8cbcecc5d7a00f30da179da5af83cb6e21d3f2a6e0e4448ba52b0ed5ae7bce39f0caff5bde252eb0c3bc3fa986fd6ad388fce13c7517387142febe4f8a68abe1e9d841b4e57298e0f4cbbf9b8be39c7d84bf33accdf5e1846c9cf66e27a28429eb25ce5c34dc3dbd1d8436e1ed4c89c7a3b88c94afce443d84ce7bce1cff293b58eda77ca85e298e854b09bcfc332394a1364b92ece389490c761e7e69473fca9b81e8ff2a8a583e5f5674bf398922c90f6f73992fc778e8850bdef0d7cca7df8632773e44a21f4b360f43cda17ad10bca2778746d2c1e4bc7c557fe12f32fc7559f283cc8a5d48b558cebf3883ae525c783e4ece7bced601127a507f9dbc19c0f39387a909a1e74eddfabeb0f4749544521e77a15b11))))))
(br 111
(br 162
(pk 8 13 0x426dcdeddafce2a63b733898a10fdefd4f5f851c5bfe844854c71188a79968e28e03bcbece65ade2be71f65b8dfbaacb81cb42f7353774531c10bc976f20e031ee85ee677ba7d86c7fb88fdb7f742f074a526fb2e96bf69e13d837ef6a6bc965d717bd38de38b9944d9fa1752935fbee7ea3a784a635ee3fef79f83de13b8fbbbe5e61131eebb7b5389c89de2fb031b721c26f07a390ba276c0fdfbdf8c222613def91b5bf28c7272393b8fb42f308fdc3ee2179d80cc2424f445c72ea2035893fe84fba6cb)
(pk 8 13 0x7bafdf28ba3bc4344fd1d371ee1ba68fcf9537e71fe1bd17ba6f848e534b4dd8a1bbba73418fb6f821d17be1b8cda986fd42f1b53bcf43fd7e4c8cf5259dbc8f718af27cb631cf90b63bd6d1ca40edfdb664811528e5faaf7f8dfbcbfb0ef3e57e3a4f9fd06d49f21df979f3c42c257077cb842f42c2abfddf2875f28dc7bc885f264787b4bf70aec2ba4d758467f4698733bdf6b211dfb678baed87842573d470f4b11361df6c9c1b8dedff947dfad3f4a22172e8e3c76531b9deb0b6974ddd825f59d8e4dd1df2d63e569374707837463b6e7bd3321d2c906dfa4684f965c787eba0e96d1a4674a6fce4b879431cdc7e1ee932de2d07f5f3ac3d0990af9bca562849cd8464337fcbcf9e1d5f92faf3ac18f5fcb6e367bd3551f))
(br 151
(br 190
(pk 8 14 0x497ba1277483a3bdd2b6da93f3968c9b6c9fd1cccc9adb027f13ccfb81aa12dbe48e49b11e406bce325a92c1c06a851cc96fbcbfb108920ff396a307ca45d7ee10c4265eff41f1edc7dc6b2ede1bd2b9c2b9257e22f63ad86b43697dcf622d2fb8d424a531975502b9b8e4908528e46436b7de5c49097f73274393bd1e1047f28d97e85abfef2e3fd7ff2804430cffaffdd3f8ff2df7c273bdcce5a7fb3e73afcb45f530b7fd7fecdc7df)
(br 180
(pk 7 12 0xe7553e5471b7bc119373b3a38b8cbbee6d68ed451dee5f9da8adb706d55843a36f783df946f9ce42ebde1df8412262e37bd851f6c262ebde095561ff221d7d7cc22eb0b9c4b8ff8846ce71bed8ec9625b9c86917118c062892d08da792d1afb144861bb8cba10fe899dbfc6fd9fe031355f74904cb43591932de7cf2e8ba53e7551f)
(pk 9 15 0x5a1ff94fd00d699e7f8bbf3e7a11f3615c06fce75c9547d16afb38e5618997efffd0c865bd86b96f9547dae1bd2b0c03be72096848bc3719acafef9bede522551988dbf8d2137f0930458624466f6e51c9cc3ece0e5c2fa6671a98d7bdf975bee2fc47217fb0fe91c9d13e426d1d7b72fd44a2bfb721531f185ce845530dce26f78870be4738870fe83e8eaf8de649ff94d44063767375e9afccb57142288c9082f1f2e206218fed25967b90a3b0c4761c31155f7b9312221b8cf77c871217c8ae3d73fcaf73e500edff7b7d708dfede3e51b7ba9aab9437957dc6ce53b73a586dfe7ca3b9c48f85bf951c4adf3de6c421ef7685a3fcaa2e2470aa95bec227fb9c9d2888e38a26d69793b1ea98d8f95f0f842f9360e4efca30ada2ae1bd846e8b074707c397bd5f37c3e771fe57101355f8476c2de66dc3d1b470c9bc076fb089e722af7f8e31bdbe9fc7c57f98c8bfd723d762eb78ae76ff21678437197444dadf708c65bc3315f11421b5d23c21c46c4401b19c4d71de03428def493f)))
(br 96
(br 176
(pk 8 12 0x4b8eac4ceb91303d0b35919d338dca4bb9fef73aec6751092be858f4ec5e98a1646373aff09fcffde987209e233925fca1cf303d3b393a0eaffe5bd17272a5f149625cf4a4ece79b58cb1ca746247cf791f20ef3b59e97ea437c30e9cd64d7359dbc965489b72f40586e74ce1e99d7ebbb0f0bcbd1a87a33afef46bbb8bd6f1ce37d73583c9bf39c9df94e7005dddeea27435dc996cf7913af)
(pk 9 14 0x8e0b1def94f94f7c2298e1ee67bc867520b9714d4c76b1e077dd4c0b3e53d8bca416c082d4c9753ce30c16f74729bdc48af96d1c16f94edb8f7532973cb917c71fae26e7a011fb98e3f29d0dc7cab7bc89fc06f91f2b114bddfe7cac7db58f2da901a38dbdc1bbd1cfd67baa9d5ea03472d8fd62394e2f7f94edb83a55591b973e51b4fe3f5c23fcbcc12a93be9801be591363df5ef74aa68e9b9377bac6dcc44a47cc037b87bc0cb6e74df5e38dbfca74e425b38d8f7b901f339fca734dce69bbe54a7a07bf299c6e5c7ad761ac4fe8eec8cea98711f914e990cd841b33610cd19fad07fbbe60631d4d31c5fe4787367e0cdcac2762db928ce7dea36a662913fa6eecc40e12af31c18b5ad8dce9cd1052e60b8ef701bd11df861798e457bb94e81bc70031df71c163cc8e509e344bb943bf49cb8d233d12fec7adbf))
(br 131
(br 162
(pk 8 11 0x2561b98fc3c3f462ee940f9773f3870432ecb00ca0f48b9f1a23a976bbddceebebca06f7c694c24a77742214a13ee977a2e71d962b6f5e5f9c40b10de597471e0efe7290cb644777ace53cec063bff73ddc4276019dffb9f9a7f61872e0365938ba97174633b2197f748827b60480f99cd7709af90b3b71ff1d8734f65de488cf509e6213b1db5dde1def094c693929c79d8c4a33e35bc00dafed28949bb55)
(pk 9 16 0xe7324a7ee22bdccb4729173a76700c9c5b73a9058b9a9452f715deec674c6b9c4b78e70fd9d483a13ce320b08633ef9e4b89f1a3e5f2f3aa80b7ca3e53d76a7b8a2de0b07bf2a889c63ee771a02ced8e7f66f3d47bfb73893b0e6352e36a66e631319da27b8ff284ea89de39c75105fb12fee39fbd7c0cce8fe89eef9439e067bdcfd92868b78e511944f92675fa0fdca4f2fdc3c266dc016535f1eb2419b3a9b9c1e7d9eede94670cce9bc090592e4e8ecfee1c2117f1c57c1642bff797f610cbb7809e5725cf41643ee7ce13257c4bf3930863202c4ebbb3f3c381984c392edb1efaf47648326702d483b7346213ef2fedac784bf5c38857947e0cf2212ad8f05823e763099b972bf0e96d8da65febd9dbc320cfca75b3f3972422eed7fa5eb98ef5c3874265ff5f36f0079cf743eb89cf2dc090580bb7f88677beb84d3551f))
(pk 8 13 0x6b6b968b50e338e5ae62b61d3dd3732275a14b1a9d27d83a8a3f5e54dc5ba7f6353716b1b7947ea0e3ad6e9b9924b25bc26c37e8ce36a6b467270cb67f7490ea1c5a66738428a2bf708b386593b3739ce7533275a9aa8f9376281136ae0dd97be44efd22609b5889e8c603514eb49b806673b65a4df8613bf0c59bcae33a19c77fb0a6c99378f078521ecef979ad1ce11192dc2044b75e030a444b65fd9cede920c5ce5b7213f590a986419f95d70e7427759d3f59c32e72777cf1245367e6c32fd37730e7ff8745eebf94eb78f8cff8b98e63ec2496733d84613252b7d30a6721df35349c20a6999d27da717199378c2b8ccb947b86eb17fb7938327e4f9e3e2512eb9379ea4f0e72768a3))))))
(br 165
(pk 9 15 0x2b5f1813d62dd2751c533d06c3cbec81ba3c2b1f9a90568f8c60e3ccf6f144b79e7bc4382fbb79e3ca0c7e6a72f08eae1f36270f8e6543e6f16ee0e68a6e1523d11cdce54ddc53fc9cb5ce01b6eaf82795cb63e1e8225f5c541a6bd7c13ce69cb63f3f2f5203c4bca8fccd4d5cdd91215039a227c6bf06172f5d5e30d042d9481ade7ae7c3887d73581f0ee7526f07caf8d7872d8f526fcf13979d0dd2b5c3579cce641d6a6e9aee435939efad4e7449d0421daef41cb0fc3bdc021f3dad60c8714b8b84ee73d54f199ae1d86b521c6654981f5a8ab979e783e2a0aa8e7a824c16e7d13f47ef20f8a85319a1f99551cf52241387d924a24010f1af4e1f8333d4165ebc38cb257303f9e3dc3f9faf0e419243f5787bf6b9f3c4b79cc59d703fce24e61f87cf55ea72f03eb57e32c094f060253a3f32a2dbf16c059e3e2fd6c3e7bce091afecc889e99521c0d39f3891686624ae7a9c567)
(br 110
(br 175
(pk 7 13 0x21633f3120b74c46a995393ac4def0c533df93ae14cda5739c8942f057c9f9c9b0c20a98fba5f29f2f1bdf1a974725c8bc07f720d4f7259d1c981f2ec68cd9d1e1c26c6fb8961eb8249727872b9787bebd6e478304586a7bde17486173f24974a24e44bbafe50daf5bddf8f189a71caab)
(br 185
(pk 7 12 0x18d9d7e4cc342f04d9c26576ea63ee90910bdeef184195c9d0bc3e244e78dba1241fb89f3f5e7bb22f64f2f39cef159f5c025396d4c7d1d9c39f153adfe578ca98a6bc5febf088e7797933e2b75300d1fda17842f25bdd4e5f25d1cf7fc4c28fec4ab49)
(pk 9 15 0x32f492b9b6fa9afcbf36a9a28ff366735eb77c8f857217b3e0e0c5ebf96fc10bdbc481a96ab27ee1ef9eed79675b0ce09c19d9c79fba9824eccea692191f7375f9710bc36ce0f94dfe6c83531b562465e66b72dc37418dab271c16931b8e37d9f070dbe422fb3e5241af2f8aec76bf6e92e41b5d864f2f12ede362685e099c9f7da4aafdf086bb0dba42f361b8f71b42f3db0cf7390892494ef5608767d7cbc36bf0f82375e5deda4885e21788ad564c06cefb7dc7636dd5a2d1af0eec8353dae217ad2797e7885e1f2d24a3833eb9272f0f90bc994c66f63dd912e31df4ded0bcd8b401abe71f6f736dc3a4ab12198d877ab0d842f1309491deafd872c01e7afb38e2e7f973c2609ddcc576923b3bd646312bb133db99b67872a9ccbc6de31ae1f6e8976b8ec3f73be5cb741f2ab59c56d75fb2f1f254ef1867287efc6797e4ec89164fcd6b38d84a399730f1a18d975ad71c85a4be8d5d578425fd25c697468ed2faeb73fdd0bc066557ece7b92f9e85eb4f9435e0c0475e0d0bd692fb87d7f97b0c3bed801e5f74fb8b43e6d5933d)))
(br 105
(br 175
(pk 9 14 0xb73dee7144b79e39f5c21f7f892e5266735aa3f18859c87c2967068cc7254491c0d73e1078f95e3970d46339ce39fe5274dd1ef2ced7064dcc847836b08d724ccbc845ad9c3499ce670ba971993831cece1a243f20c9f9c12613b839b83c3f19b5e274dd1ef273b2c6b7706ce132393a97bd1d704266418f436b504ff87bd18b6231ea7e720c7a46ec235b1ceb67be0dee198440d088cdad393f945e8f0f83ceb1fce68caf6bea47332cf5f71af6b0fccc043fd63f198fe6bc66cb1915e4af9ef27d7bb83671142db390b0eb8848a25cf7834f5b742ceb5b47e305b3d4275c5219a72d95138fd1cfcbc30bfc9ce7f9537d79841a84980f2af79710cdb6029076b3b6278320d2f8889ba3808905be747f94e79bc1b593cbd4f1db264761028376d808721fdb13c909bc184e5e5b8e422c241933d12adc223a4541a39f8f6d1a07dc93d410c344854e76f22c7eff2790d25d1c9f92df390f95ee8e1a1f3d427ad1ab)
(br 180
(pk 8 13 0x18e9e929b96277bb19eec58ad829deac2bbb8920fd111cb4b7b1a28ddf314f762dddd105689df640355a4917372883110cd6ad242b49831b48e92a24eee0260e6f64a08f783cf1b49233cf5e64a8c3b6929b80d5a89060fbf7e551cf26ef2f02e8ae2d112510fb3e1364a23967854bb8a10d3d5bb0aab53147aacef3629e19b9d2241ed4a2335209234470bf9f3bd73608874fc75e0be8ed67333e7c50272f1691b0d6a318632630eb8344e5f07411f160e29419984daeb51ac12bb9ac798d75b98f9aefd3f596658cd71eb94891ce26222eff130e0ffa3a7addd0eebea27790c8bbaedae0f2f3984aee733b0e910f9aef5a8f06bd7dddcc7d1852daf58777af9ceb0d149995cf67)
(pk 8 12 0x491d4f52df721692a7bb1b5ee248a4ef2a612112449af2114ad9deae0d642b87c485ac542ed6410c19ffee52acef3615a4867b69308ee2ac4cda937725c16c1e1159323f709b5d25dace5e03549d96c6c040952371c3e39d5ae5e2a0b7ad6d487ccbcdd2d00d32c2b6b5f7cf168b5ba2daf44bbacd61b1788b4516d4f3e5e16d4bdc234356d6b4167041a4ddc9ac93712406a48fead9e241ef9d3dd89bd91ae3fc189c5054490347f5627c60f809f7471e09fba3c181effdc1dee2347e0c516328ebf8f3f2f07cec7b8acecb)))
(br 100
(br 175
(pk 8 14 0x961eb84194f0cc1b5aafcc9d7df2f085ee2f1bdc1a273c11bd79784b9bfdd450bc42e737e5e6426af15051531bb9d1f8c78f9ceadf108de18f78c9cf4c664e8d0bce43c63bcf747b8ce519eef48ba3dee3e49c8914f2a218462217ac186f866419467212e7b9d371a33910e9e2d410cef53c4cc6660d5a86e6437324e22a79bca885abe9a887ee1de26b5aae310fddf21a1f3c906b0ce4739c92d307b9eafe0dc91ce184db8913dd372709737512a724e4111c95a844113d3defc3495082ea349db836ba0d0512c252d397c3de9ec3bf12f88e5e135f70de4876c97c965f4f531de7a4f18dd1a7909b9f2a2c67bf3324dca9ee7bbe437fc80f8e9b990bf72cb71c9c34c7dab)
(pk 9 17 0x338dad2497e65e65e5b06ce7306b936725e5f063612086b44c75af87e96eb8f4984c1a17fb8217fe9db156d1cf14d06922d12cb5279ca237abc73d319877b5f654a25136107fbee24bddd85bfa7a2998b3cda179c8cf5132f5f8eee2b221e97edbdfa376056fcda0cf74dc6c7acf51764b267b9eebf1b0624d2efb8452d1a01b07ef9e12ca94d2484a76f450bcf65c7ee2310bcb8e9fb9c9eeb4c5513925df72318af721fb49125f83d774bf11f705bc5c1c42726dc3d26b0c847fb8698ab70469e88bd91cdca847446c61c18db988d3d23f73915fa6c5493bd58fd26d70258685e9220cbfa79318d768c9dd6783261342f5178ff58a1eecea3ae273c1bd284b3d5e6b9d9505462fb7ba487df97f978334537418495e7b61bdf930f74c62fbe6922425bf456886424219713d1ad412abe13db42f9238978e43fa22df9382439a849e9fb4942f56cb))
(br 175
(pk 9 15 0x426bc856f3703dcf1d6af138cb7ce7e507bef31fc62391ca88fe34672abd2a1799e33cab7c7c13b935f25389b1c49fe51642a863f8d0bc48976fb58ce0d124607d9cd7b8884f947c8b7f2b59e8dab95db090eb1f830ca967af9378f3c57d9c53dd7e54deafcbc53471de469f94a08641d1d7a92fa34833bc44f88222da3a6fe3bf3acf90f2114bf97d3c089f28efcbdf294a6fdb0efcbccd7c20fe54dfb64dc77e5e14ad87d1d37bfdf3929407cb69b8db5a58f972f2360c7cacbdaccbe0e5f3d2675883eb3bc1ea77845f9234f957ef1d3c7ca4697a9e8f951a657e4f3c1f2721ee22dce7c63c61a5b08e4d5b39e4f6c0f9b002f621adc7f1d31bf373889c3e189ffe9df38fcb97890edfa4e42127472a323d42447f94e7e210939c848b73929f187e9bda3560f9d742f1356e6b39c18f2435ef1ac6b41e5e1e806643d74dfba8625fa9419067bdf99f61907c6e0d4613be51395f2f267cabf023f2afc987a77c1918eb46372aac1ce85fbe3e529ff21e217a34aae4f43c7ce3d1b42fb2738e77293c83d1bb9dac977393c9ce1bd91ef774cfc6279568ce41b5d4ac728c753791c84428e643f72393dc728d0bc26afc3)
(pk 6 10 0x21511b1074ff64677ed4022da3e709285ef78b2242b8a2c908f7f5ce3de2aad4da179c8e742f09abc2d5fa17815c57bdf9eefd079520ee285e8c217c192c5de0f2f23177577ba0efc9ab)))))))
(br 124
(br 115
(br 151
(br 104
(pk 8 14 0x11ffef93928e24fae09d1a5390e28aff011d3f47e67cf3230c635d7d021d15ceb83c8c3d6ccf44bafa01c5d4e729401e8826810f039cb5f7c01c043c64f592e72e1f307e1e9a0881d9e351927293472934fcff1ec667dc0ff60f0f93df8d780b2453759357572327e0f808c6c8b5e3fdc7b0880991389c3e9be83c8ce689dc0eb88189a9c4d6bb3c253919075c49f5fe3af1389d3425135719f9d3d4192eb18ba049beecf2893afd1db87d00b3ccb245d5c69fafe50658d44ffa4425111e0ee95ce8cc227f94eb253adfbfe4746e349)
(br 167
(pk 8 12 0x3e406f4ba15ee5ef1ee027cefe12880bb7dced63c079dd8c497b818067ba8a1bf0e20bde946fd3befb3ddce28be94405270893c923d441d20eb96b6f8f0c6a29ca206fbed28e77cb1af700ee7312e5ef1380dee49e3b68e7727e71e128f2749f7ae6f8ba089f23a3d7bdac1cae9d21f28e49b10e49205ef3325cba7b8ee4ea28a7b9380d34514b4bb7c97748f288793a4fbc307cdf25739c8ffa27b73b583eba9c3e7e22e9bff100a3f39c8947cfcf6b9739ee5c4a21bd062e77c7925121bd6b39f5f7c789)
(br 181
(pk 7 11 0x738f77ca8efc7e92fba382f37feffa72233af9dfa93859e3391ce49737e3eb9248e273887c971d3db70fb8fc4e7e5339251bde1a469d727f735df202f6bb4afc9dffee6b92cee3c270f717b9aefd0c603fd65879909ef432ee68f713cc41788a8e4eb8f9c53d73ba549f65c9bf1cce493591c9224a5e71c49cb70f8e6399c7bd27e23fd9fee67fca7fa4cb89)
(pk 9 14 0x2fc7b658ef338e8b73132c76fe381ee212bd9dc3277c703c9fd9ef239387cc4d54b994905d711259663495ce49a624a2f75f8ff5f93fb9775332e8be97e28d35fb58f7332e3c6bd2e3c9c9731129974432e3ebce5a910f715f8cb5234cca4fb0cbf94725cbe58e25d9692f7feb18fa878b6fa879cdf8033ac7def6783de3e6f91adce43efff7e52fc116f25b1fed9e07ef84f9a31b73384ff5f939ae3fdfefb9e87f9df1c5fbff7cdf6370b3c7ee167991be7439577fb3ee457192fc64787e996fdf93befba22fce4ff9a2326b5d41c9fdb3c2693be8e70824197d0ff6c2067084ff83eff7ff47de657226849ed8c7cbfb894a207a838cc9f6a13b8a8b6a6581f4ccb4a07a795cd33fa32c1e029402e231a39f2679fd8b8f6a01e7c23e362f7a4a1))))
(br 116
(br 98
(pk 8 13 0x649c4eba188e73a7cae94e8863763a4abff73bc3b1c761bd1336e3e41de39f262272c442d24ff118d117f1cce39fbafd7a595fbfdd9fe6e886d44ee641d5f885f35f9b8e1b06d3afe3b384b1336771a5629727e6bf7bb175faf4ebfdd898bf7f8be6e886cce7b96db475f2d63c2eb5fee09df84fdce81feece388ebe427da87a9ac94989c4a746e7f98d4e035f9ba2fa0187cf391dae97019d99c7fc4e6bbafc970781b39ce7deecef3202764a9bb211b21a535d2e1380cd9d8587086f29925dcce9f1a1db246c8447843ccd149)
(pk 9 12 0xe76b36aece81db1f8a89747cbdcb1513b3a626c7ca38ea89cfcc3e79c7c9d8ee88dcc528ffa27c88ea232746e26fc9e746510f96d47f3930f91cae9ce311e0dc947249a2044112efba5049693387c7044e84a3708d146670824be4cc24852509267f11e1ea348ea5c4d08d24a1c99d38df6b36a4a73cdd9be24b5c29ae6b266e88263b1c1dd74dcfa73497c8921b19636271c7ca39d239cc7a74ed9fe23f9c7c85b1de739cdc70671f1dc3a638fce338eeec6bcbee4af4ce6c786d1e338f8ffdf25390453bbe6b9f429ba2627f925daf4e93bcce0925732da76a32c7733f3c726e4dcda3af73a4ef1259f5e39c746e39d91c92ce3c494b94cce62892dac6251a4e249da87f8f2a325f8f3767f8a7de99dc90a4a25c26e89987))
(br 96
(br 176
(pk 8 13 0x16e1b88745ff7b8d864086e3eb6c53f7729feeb004fccbc68eb711affe1c7ff3f7763b1345e690dd1847441e7fbb0726dff0dd1fca1e97e3ce7463676049b879fe421bd1453a06fd61927912d365862e7077e2f7d78377b9169dcb383708af8b9ce876dc841d1b837b78f19e2e3dee70dc6c1b8da343b1b03b6ce734908d86ff1858761bfebe2b72165be402d7fce761b83a3721ff6988705a89f2843a02cf9421d1bf5c7)
(pk 9 13 0x4e26d008e4333223cd804cb197ca1b128db9d31e0043e164b5c9b398e0d81471ccd8f4e4ef04c8dfad2259d08af93e5338373384be5ac787c4cdf2f71f202658cc73dc699b87bf2db8b1f94f95f23f5c1f9b1ee6cda7b9e9de3fe986f1c18bfe6e188d64bcc25f2588374d0147f94e9cbb3e51d0f8c77bfb08c3bec4e3be57b991e1ee9b86231ce7e1f871c199b971fca0c66ef77cb8674e407fb81ba6fca75f6fc115ac8ce88e997e6b117a59d3230c373105c1b8621dc87e2d3ecc3119f203fa084793ade1d1b45e698706ec31886d4f18b9edb1a7e3ecc821ae5f11889067f8bb131b1f23b5321fec38d27c6fc9719f6a7ffc5daf40c8a7ff7a806fc58edb35fe2d26c36239ddb64a5e7e237f6d63c53421bafc12bbe67e9be986e2effac3bf06204ff2bc39fe310ddf26cfc5fb58f93643929f22546432f44a8def725f97e6c37311e0de8a23f8ff84684eefc7c638431eee6bbb1aeecc4766f46071ac6b461d98a51b9d39148a286f1bffef50cbf7530383d8c45f453a3714f3a262289ddc18bdad89a30628b84a78d9fe337772dfbed1))
(br 156
(pk 8 13 0x3b026c5f9d810d7ce5d12dcb0cf45d4e723dbb012753492994d2c4ea6e69cdaa6937709d25d8130a439985ca6d7dc9afbba75f9b7302762c5d96e9fb1e22df4ec29e7cd45b7bebc78f66f7d196ec37d33d9cdbefcff53763ddd075e7b7b0cc82dd31e537df6e59709fd9dae8c887626673c25764ea6591eeef9a98f12befb3e2299f52ae8a67d4bedbd1d10fc51f67b8ef9b5975a4f6510f9b51d939c721f17941ec8bb0f43c42c7fb2ee3d17c087dacdbe44e07ddd877e1d935cb48b913e0f0221625e85df8ff61ef5c9c8be6c5c9ef739fbd8b987277b1c9858f3610b1fec6f4c26a9f98eda43f277b0fbf01fec6f4d1c7)
(br 91
(pk 9 14 0x1e7ca1bb9ce403491ce32721bce7e50f7b58c8dc4ddf2b884cdfeefa740cb3c742ac8f6739c76b3ae7be78d2b959058b8f3bdf7f1d4c4e1727ad7d6a62e4f79e899bd4f9b38eb264b937e72e7ae1cb71d86ebab90ce9b9ea1f9def26eb9096ddd7f2b79d1f07abfcffeb763301321229ea64e9c90986e94534bae47210ccc905e3e69e109d733dc85a6f2647819e6ecdabf1369724e4dfa994dcd9c78eccea69d245f8eed40dd4f3aa6943aa60309a132fbec2f210db82fbf0665dcfce68b7bf3482fff08445d7ee6459733482f0f500da6f2a78f2fc0613f7217d33ec19884ec4ffcf52734c3e78377e8e885fa3d845a517933f46e3c1084f9bb36b484dc9bf00b9b3a9a49fae49c8370ea9a53dc5d1321337efb842481c3d44e3e27af3072d7f89d21c38270dce924ce7df8864ae3490ebefb2c5ae038434e2c486934d2b7d1)
(pk 8 13 0x3d89b0be8e4ef3ad9c0f89ac2fa393b370729c135f46498e4de74eb67f94763ba63b3a0f57bdf83a4ce5f65dc3aec3d4fdbca6bf0ecff98ee1320131bd6b707e0586ced3b5890e674b775a9d221ea7e65bc7c35bdd9c1f7c803f8817250dc6d149cbb9f2c7ecff7b84e8ace16c9fddddbc6d5faf70dd6c9f1a4a32c63dc22bf19864b1b9fb328b85f425760ddfb844a309dd3f704e95d89eee7ab79cd1))))))
(br 95
(br 151
(pk 8 12 0x67f85ac8f5c4e737a0efc5d5f9ba0f9e85c5407cef7e218ef7b4944bf24f386e9e849637bc8451425d39fd092f78ab794454a25d0792409980f3d02ff6b078afb369c1ef6ff2d9fa6ff94037f8721ccb8ab88d63dfd63e9213fb2137d107b1f2ede0b9be73ee1ef4e7b9ef15510e4f7be50854f79f25d331ae9c3d6af1512406f7fb36fa23bde5c8a9c8b2bf6f9c9ef085fca727b2e08ce421f1958fce6f8e24eff1e950173de393d7f8f7beb584e3c8ac23de42f9056cc7331c9abc54a24b277df66c258f06a888def6f8ab79d)
(pk 8 16 0x21b26b1cc2a77b20b119fa241f0ee2a421f3765a4398905e28846b09f58fbe807f9def690627b3de54dd36055a49f9d1d93c662918548c85d63e3bf380ac2ec82c3cee0f573303e0b42f66c48546e841be509523695f938e1fa84de0ba6c2e1081ce4dfaf646f109bfc635855fa3d950840b76ca736241d21fed2e9ac55a47bed2e8ff5d1efb7f6ee152ea5be93a21ef1ceb8d62410bdfe34607af5bd930e5181098c431c3e8be73937a3f1df80f57d261bdf0b810f7e5c6ce68862eff5e207cf409e737a3120e737fe30174e7178c483dfc19197e4672fa54e8b29c743afa7b87501f7df0924fec014ee74b9895bf02b7e26a5d2a6f14d21b02b774e5defc2e13afccce5f6880095378a2fcab49dcef))
(br 155
(br 105
(pk 8 13 0x1387f3e6c941b5953a27786c2a216844ee9cf9ad0b7337aa778ed3c1374ef783cfa8906747ca88f9515e3675c155e2e66b1770e87477c19447aced61d41849bc892eaa2cfcf552932894f1a40eac7fa7c5bfc631ff939eb46c822ac5ee264e75ffd11feb243c89e3277fde47cf50e27abfdce1c92722d1f8b79c9d09c92531f6f00fa4895393e63b791cfcc01b9f5529eb3a3)
(pk 9 14 0x3dee731b8508c3449201b910fe5b1e98fde98e93de6639cc44222cef1d38f3be4513bced73a17ef885e2179d6f4a5900393a56f053ed6f07fae311bf8ecd1067be0c64dd519cdf9c330c9296272515ffbf446e0968d31f2a53e5e4b9fe2de747bcc27bff4a65d13977e2c2de16c76ff9d0bd182585cf78f85fbdcce785d75bda58ff10dffeddc2f447bb3efc7b93e783fff53ddc2f44ef12d64a7b92bb9be19a177414cdfacd10f78b0ff367288a87c2293b3d7ce4aff7dee7518a21df923dd10feb85c7b8e83bcc3ef91cd9fe23cc2ba3a4ced708ccdeca85df78688a3ae19c7def9dd75529303269a2308cfb63973945f28dcea3037c26f0a237c3aa3a83e929b8768894f51b383d4bb9420c9beede8d1cea23dc0d4474de10e80321270f491c54cefece49db87ddbd2813ca8df8e8ff6a844933f3a342fabc212346c7a9869f7e251ba206be7d53d67c5))
(br 105
(pk 9 15 0x721ff8b79ef0031d4c7f9c3557abf5d83a4daf104bf9f36bc51a0effab2b95b9badffd597c83badd6ffed17629b594dd9dd70edac8377476155e3641deb8c9dd47f42a510c9eeaa34ef1d837fad601aeff48ddf03e3346952626e6d23f8ec8e63ff88c9db35bf6dd3716231eda48f7cf7c81f07d96d7ed17678df294462ece31f26ef7ed9ea3592e7573ea9041e3b2a1aa7aeb2171712fd63f9d8fb69d46d23c684ce2499c72ec217ef8c76ce3e3e3fa23330e876ce3dac1a7383cd9cef811bbd724b491c3b539729b92d63c03faf4c3eee769cd9dc3bd71265d4f0777cb1c9210cb89d13308d23e7f18660cdad4f73de4e745e4903ff8b9ccd4f4eed9c85b3e211ae261ebc48d337bb21ef5e24a0f9723a899d30575133254ece6ca891465c6c67cdaf1392058e49b8e7ed16e81eade43453778d18491b0c8ac9ba23c9c2dc1acaf473b34473a2cb1ce8a7a783d462f4493cce65dca79adb5e7453a37609ddb9d183b27f8eb8621a2481673c7332a24086e71f4e1ce9e3d97064ee9e46f383cdea8a7848d67bce13a34d80af2e3c4b5b6a33c04cdee9eecab3806ec75dd951d476374754efc5)
(br 135
(br 103
(pk 8 12 0x1fae78e2ebdbafdd2e5d6f7e9e94611a8fea118d67bdff476bb4c47d63e3dd0bc46423e11c77be7868df217fe85d263e7f4fd1613473e233422b883fd9b83e8bb6e8239bbb1fb1cf942f0ef7cee00edb533a8fbde0f803ee7ca17877eef19dc7e85ce21fa39fae0bcc2dc4630087a1a685e0869fed14911c920ce39279cde8c10be4161ef02d0c70baf72e37466f64e8d90a20dcf7b422b925d9be995)
(pk 9 14 0xf195dbe06f1cf92eaf103e361728eaf24a628d34a0631cd7bd8cdf21723bdffa47516f9077efda7bb08443e317237b2093aa94f780ae5dc704b76591bea83e15037751f6bcd44b6356f3e8a316c0431bac7cc6bb8f9d879dd077e483928f8bdffa2e407c6845c9dddc710772023923f54d70f19fcd71acf7aeb7fa7a0f00a9b594cbbfaec2fee05c2a15977ea1a2118e4fb2fc967146845ffb7b91bbd54942f06eb5875463e44675ac7c476e9f2efeb866470efca8cabde150f819bf234a91c70651affdc0587cb2761e6c36396192b7e778013357c5f1fbda19bf5197ed76f1cee6d4235f99991fabf11993ecc84691d97e8d41d32fd5ffb8f119adfa2759423f473cf707706d6740ff243a767cb59646dfa7ebbd7df03d24fd777fa6bd90f88f431dba1651af92a592c990eefdacb23e2b442e4c61d535842da3d23a8d90731f453742e73a8c358d646ddf701eb96e8eadc96650787dcc2921da21bbee0fa228fb499742109ba7549e70e80d0ff2483530fa37dc7719fc190fa7c923525bd0beaf))
(pk 8 13 0x450af26b91037e008f8b7b1bf8e016c3ec61f97bef3e346731d0bc0ab3bb1c42aff419c41ef2da1b116c540f8e3a1794c5d6fbac959d3704762031fc63e24760cdedba6c366f1babdae46fd5d0d989cfb8adb022e315366275491b5597ea10e4dd142f0ef0dd11d8674aa7fb124dad119cdad1bbb9a32a1de7b23e73d9bd5c51aa941f3faf78904e289b2c53f7510ebeea2e7463911c8e9e79ca2a637f1872a203e3f388dc96f42f1277082b9f2dd36e7046f39bdbace4728800be4af3e7426f1ce84c2dfe30a2661f724984ec8a887ef2ce079dc57c7e1e77b22b87c4cdcfcf143e85807ebfb3b82bed5ecc70aee654e9b120b))))))
(br 151
(br 115
(br 168
(br 190
(br 100
(pk 7 10 0x7f8aeaf274d062bf564a1b128cd5d5e8a119d72fcb9d8d98a4f06e5d5529449b5b6312af243b62e955a497e723552fec7291c9805a44757de44638fb35f5f1250be422ebc4942bfd795eb6c10ebd5d112ea88990663227be12c24cc114d56195ca3022aa60f7222b0747bc810edd1583a3ad8ccbad)
(pk 9 16 0xee5b736fa886a63423bedbf60b954557bd57c85528fb18d9160e7709263f69c1300ef9f6dfd53d9aa0f665bf45abff79266fbfdaa6c5b99571cc421807ec453185c323dada2925bc249d610d2e0eab1610af25bbed505f10c170e5957db96b990de4c85636e779409db996bde4c7d864257589dbab187edaa6d563cb8641dcca5c12c0d1e88ee972dabf6d51088477f60b8fff6dfd57c83b9bc091ce8711bf66fabc1ac2edf7b971dc77aad21be571dab35049bd6c4732d5116073b6d53d5f49ffde4510956212dcb92e765627be1dd2e5b6f5a9a1b37cccfd2fc94d968661699edb264616a110969bdf8e35ef6172d01cbf1301c26b4cc212675bf56c5b83ef9fa6f46770725c58f93e18f922293d78e3839838ef0c61169bc8b5bec1ccd084c85db08954b417c84b4d9ec4caa19ff55e421b5b798e0960ef63b60e8eaa1ddbb074731215b97b9))
(br 180
(pk 8 12 0xb6d50361c6d7ae81c76ed7fca068b4d00bb19307d58c96a98d038d6dbc0e36f5ac629bfd6ec6b1b3fec5b6853688312eaa8d7b5554bb168e21132ba224892ec93165b47550109242432e95d15a04f21a2550b74345340305b4c4f21a292fa268ba6c8c550128aee34e7087224d33b1a38118d266f2d26fca7e86a4b1c8c6a36b8b7f6fffdb8cff7367c4433a313558b64d68de25b9b38fd11bdd6199355cf)
(br 200
(pk 8 14 0xce1706555bf1cc409174985c473247a247f977c472656c6aa84c2475ab1249aab5447ff3bdf317c87a8d65b989363424636887476431df3be2bd537a69089fe89ad87cf93b3b86ffedb9be5a038c9cc707cb47183baea38497e72622d9d28ec6aa8ce63442edf23e56b2dc877e399dc8327ad72de121fed531c682e57c851cc9331a1d93d52e31f35f28c76a90990664ee41c6c6a6adcf1affbc565d7fbf57f44f9027d2112fcecbd5cc98cfb8c9a5d191719748e9d16f2397476f9459b5a31a322331bf11a5d7a423b8cbadeb4e45d2d8b633278514d8b5cad0bade36512eababc5cb5eb67f85f18d1bf7d04aba25b9aac586638278d175be8a4e1)
(br 155
(pk 9 13 0x2b37c9a68df4df94df7b10e7991aa5af69a7b975d0774d1b0b65d8c86e43e4bbf78061f158c697b3b7d3a233edfe5043bef67b33cbd17cb79541c3daeebccf01fca3ff7c422101a698d10e5fd865ef3c29b3cbb7d164884f9534f65d05d72534bdaac60309a14da23fce8b5fe06f90ad2ef956856977ea1f65c8c93cf331ecd85d09b4e8fb1f3beace6d50f9d52e56ce8ba0bb1acf5cc58bc95eff15b1adfbca064cc45ac3131bc4dcab916e79cc00d693cf08b03cbb1b72ce3de344baa6f932d831d556f95515c26576e2897558184dd6fd1993c1b2bc2a8cb97fc6bf9adcb773ff8b1bcae9ad09acf970aa5d8b0bae5a2de01806ba8b3633fa5f57578a25c975cb5b0189b1615ee4214d5af4da22f96e29adb962d9cb22b3c9b16637e1749a8c5540c5ba5ed7c5908b7738b29b3eff73032fc07ff735a6868a4e1)
(br 175
(pk 7 10 0x118aac79e616bc0c6322d11db26f91fe4c562672fba5f8af13edc706f32f95a4aa51678f915e07471da3a2c76c9be5a6df5c2642e44c35cb18975537a8b94b9513ac63765e5479e961dae65c2a9bdd6c675e7e348448f84d3bdf6119b098ee4bfa2236137efd9eec31dcb08b7be7b2e47459b35c8c8b26a8a56f39)
(br 195
(pk 8 13 0x1bc4c3bafb54aa2676c79e1cbc230fde55c2f3b031dbe48b11972ec76f969d7b71160229b1b5ef96be9645b915322c04637cb5f4b97cb71f281a68066fb55dbe4320196c052ec1d570b9418d540cec04459b733b01afb3ad0c6aa2296ee40bae5aa5c9d6b7039aac6aaf90c9017ca4cb431b91d6b4eb26b955cf1f015ede962cb918dc22deffe83b8b26b7b7d2b492e0638dc22e56f7ff42de1c3bf30b3c67a35bc53c2f07f25e10c68d7a4e5e445ea637ca723cddcbad39)
(pk 9 15 0x12e2d563b260cfb2b131f2a27b05d726bf3d8ccf2d42ddf8de427cb89162ebe43e4cee4b6ec4f87a569caecf9550ed6eb42a81a89af57c5db78b491cada9ce10924c2510be7b60b7324df2c88555cdb88e63b721ed9cd1f2c28e37df2b93b96e1f011c639ad63259684db9ae721fcf62eec25b91c225d8d2d4d476311cc8b6e508aa4d48b5d00bedc96b67346bd6d1cd7ae73d8bbba61098e39ecb7c2921f37ce6fc5e7988d91184cae50812c8b987c6132cf432e16ee464c65e5dfe8f66d70a4896c23192fd995616cbab96bbb230e70b7b8d2203361b735e9a9cdc8b97b7c8725b85741265d28996aa861b73908b852462e3e62ec6352ec36ed7872846f129cf3109be16e223154ede14937ce6fef2849e63ff996e25f5cd7fe9cbffb619f2fae1c84b5df93958bbb35c845b2eae42ecb998e5c2b43e1d785bceb56ab4c7f)))))))
(br 162
(br 177
(pk 8 15 0x2ea884708ba21110fb78acde1bdcaba541340ec5f28de035d7bc32e5c364701cbd109d1c4b2103110840d1ec53432c6ce5908192e3c4e8f4708f7a38f7f302267097a6581a84a721363ba52bec11c3e393b1b47d9443dbc97018ac6e8e1fd0fdf71cfdc225f9116845bbf4a2de7e12db62ebd4e1ec601a88783f0fbfc3078936e5085915ddee83e16630fcc61f629600c961914b6c4a777fe22c6fa200f08efeeab3eaa6c21cd77a3f54e6c1fc59840d0825795d85e996541574824de14ee0bc43978f02086f2fb004650951cb2104bbc21edf96bfe818fdfeb0fdd1f912acd732285a165884858f7ae4a6c61fbaacc3fa06fa21663bd2f4e5996c8b5e1d81e16a8357ea11ef9)
(br 204
(pk 8 10 0xaa5d7ca3093dfc5c7852eab162c49a0610b2c9e2c6310c587c2785ef743c0cd88ff8de08c5a3ad4d45ae8794cce1076ce644e8b01ae950dece07e1793bb0305588793d3ed83efe1f161f4726bde6f15378a9753bb5e207d34733fe8c04b7c580604938f01b7851718927c20ef01d33b338ac844e6c44a811dbd55b8caa8eefecb17f6599c423222165878977167f98c5bb190b2c7eb2dd8f80667c02034a13e7e761d90956112ea8f36f9)
(br 213
(pk 8 12 0xff16807ecfdffa604c268e2fb67c89e09b16722fd2d32a31fd8f7a3be5960de2e953df48a303df432e3990cf6d44031547a47dd314d967e977e78e16865fb26727f6399ff631ef511f2643b71c9ffcef1fa260ac733fe017c7f6e3fb39dfa5a1225fd526f96591603510e57eba4bfbde8c268aa8a52380d443c97d69911c3c0748ed7dd342289f23e2e3033185de8ac40c3ef900d4ffcfc8b018c6157b6062efcd794b68fb2898ffd39b)
(br 222
(pk 9 12 0xa38d319ec567fae822465437dbdc7841561f6ffd503008023dedf52a0fa2079b7c9dc1e7f81865e1a23ea22a6de5544a440f98034d0c90ff646558d0865b1bb63e5dbcf87642c96ab0d2230899f80613ed53b68451f62a5a26d56365ffc7077212a73d5610787761218b0ab0c7ed8ec514203289de9864b08931d22cb8fec23b57dd31b2c8e1ddaacb0f7667cdbe413c378190b242b0a3a4a2f9f605516f03cd8e901d59083ccb6f2a77021562c32cef54aaf90c63614a4406429a31a20da910321c38d4a11df202558d0f901b2c8e033f7bca6a28fec1e0f630ec3c84ef1ef0f79507c7f6c6b1f6c5dcfccb7ca00f08ee3ea7ef79881bf023f12ebde6f2880fda691c3b9f21f477bcc44b32c033110f3c2471ef612fc959242060440c48877616f1dbe4ad2228a10187a38066318d6f619ef134314bef5d963de3de672a512587b789784ff3fb5)
(pk 8 11 0x1cc3e22d33b0ae993854f9771e20423fd1a62f8f74cce771c76d4538363c736f3dd65908dd1021d84225963ef9bd06d3a38369c638e2747db03745146f61a6e66589e369c084531b2c6df2578a277613dd3b8e396420fbe4ff01fff7fd0d11d87fff45db522863e178efe50847ffe2ffed48c70cb1110a3fb232a1463fb7cb186c42630a89026318d19f99f5bbed3239aac24379447b753210ab094e2d1c49faa6f66348bb2917debfc751f60210b547c6b8ab48917b71df2379084225f21dd840c5b2d29cd)))))
(br 166
(br 188
(pk 8 14 0x67d773f36043f32cb6b1a615a6bf48ce49facbc689865ad0cc0bc331abe809013300f5de996577cb763f62632c178a8cb0a8f8d466473f496bd47d05e32c6b8447c2f5b85433157d5bb1806a64d639960bc01cd48e65dfd6e353f33fe18bb3f4cb8c317b8d34e84df626465ac683ebf8ab1bfe354e196bcfba5fd8dfd151c8bb87e0bffc1999e7e7358cc872c68e51960bc7ea37b5b07275ec5fb9bbe4f7e2ee8ecb3098efc07fc2bbd30fd6f7e0431de4bd4b0057ebd22e1bf811fa91a39517a3f97b79393a18d72c2378658d6fe14d7d2f2ae48e0386fe3d2cb11d0b7287f1a92d6832112726fb235c9beb9bd32caff82d85b2c12393af957)
(br 167
(pk 8 13 0xbcbfe30ffab8187c05dbe7761354e2776a87d1c4fff82a6f711c4affe221dcbf12d62e2978c2d5034717c26bd238e2779aff84b7f17e142e2168b84cfbfe381f637c0daa1737ae2577f9ddf23c7f86a458e0c58dff013b845c2013b9ff1ccccf987fcffc69fe71cfa61c4affe7fb3f09ff8d64403e4c23f5ff25d53f0e505caffe713a2ef9f02567112d01f6152dff5701e15639f02ff87c2e35fdb0875fe546bfb37b0fe9ae4d6133e6457a3c489586c272e233e5b35046fe26be8bfa6a2ae51de5a2d27fe0907c73fa0f932dcf1aa7)
(br 111
(pk 9 14 0x3d8f6238603c9a9caefa1dcc9337cdf5b61ff00bffa7bd08c9bed8698df462b82edf4d37f0dfbe89d84f6c34c7b0bb095efc27f60f26b781fde5f9c2e37f0bc81e10083dc54cee1f17f53c2df7b8e67f465a982e5f85c1ee2ffc302e4c8efe239fe1e77c330cfab7266426b41fff81ddc5f2bc8f1c41ebc9febc9fdfdfc11d226faddfbefefba0ef13ff2510b9071913fe164d963db0a9dfc4e08ffa9be8d2cf3e411ff33fa3515c7b267f92ec2ae0fe94e89cae4b4c269297587d230c2dd64afcb8dfc311f24e8e4d1347ff495120e808f2d82bfe378a88864ff2738f59c4b5fe27c5a430b9e388778cb6454d3fb33d8629dfc57dbfeee30ffc378aff88804a6029fd8f774717f815ed9e112f596155fd8cb538111e67bfc058d793b827bf9689f5b4d03dc4ae2b9c56c6d496fe328a25089b52a08dfc1a8055c4f2d4f845329beff9395c4e74e201874e2b6e4b3fa34b)
(pk 9 13 0x717ce34ff35b5c2e6373c494ce24e5fc4efa32d4c697107ff93a790b84efa2edfd281f1c25c7b2cee67d8317b6782e9caec38d194bb7d9605d84ae740c96a296dbecb16cd63219fdb7bf0043fbe02f0d4c81eb6013b87c9c2ffe470051d6ceb1a028eae359f77c976348ed67d0b8658ec733fe1f7fc5fc097f2d8ecb3b8575a00cc96b7c3b85df6fef215df47b57bf87c1dcc6dffda52fe5ffacbff61f0ee4e1ebae7f8ee4f7f5d3fcff5e4b6747ebeadefdac2e0f6783c2e692dc3cf5ff5fc70f742f7e77323fd7e97cf0ccbb72b58c982dcfff11bfc5b9e3a8a179ff1f009170de52997ae202e8b7e9780ba2b7c32fd8e9cd1a839be0385df286a117fa28f11894d70bd22df134176f9f8e30aebfbf9ecbf2bdfe9101738d3171e7936fe573fc68c6b6aae4a5fdc70ad94c2f52dfb772d658a68dfe4c684b7f1547773f065fb71531c40b4d6c32dc54ffc3da9fbab6190a32dcd4ca811e77005b8c072a0432d6d4dfe350b8c0e157127850fae31af9e542e31a8c72b8c22232bad35cb4298d31ab8c2e5b9e00475752bfc014ab4ab1a76f))))
(br 172
(br 167
(pk 8 12 0x17f05f8626dfbf7f876d5ffc44b167c2af9ae7d5ced8975cddcc617d720bfb7c89faed82f9fbf1bf351325dbe1709abfffb1620437c5f3167df9fa1126a1ffa83daa32154227ffcfc12fb07b7c48e4af04dca0f878bfa9f22bcbddaf95c4ff9d177e4476ca8ed953b63c6b95bffbcf8aa0d7335b9e112a25d5af81ed65fee330c14a85c67c44092bed5c5a1db523352beccf39c539aa52a39550443944c480fd9fa5b9f7f1aa7)
(br 163
(pk 5 7 0xfb3c067eb2c3dafef7b2cbc937eb2c3d9fbf0789968a9b5150096d2f3a763)
(br 158
(pk 8 11 0x25ca441fadcf52d33fe19bf17742dc493d6f7e3fdc478558392f7f659beff57c1cef8ab89de705fcfccb5bb8bde0cffafc995f0cb0e9fc8ee67fc5b99bf19e77118f8e53fdef32cab8f3b1872711fe4e57ac3e1f8e890ebdee25a3209e785efe1fbbeebbf0557e7bce93b8dbbb168cf7f90fb7edcc8e7231d311963b2e195f9c49f3c12c30bdfc0e9c7ac486a0fc9dd8237e2565f6caab)
(pk 9 14 0x1239e70995db9ce1ad36302e33d8bd7caaecdf0e8fc7eab131e643a457e5def649fe4c6d5323f44e5c2f7f0448ced9dbaf8ac2edf045efeb2bfe3183fbf8784d4a899f88479905e0e45f3b61e63be5fc542f7e5fb986577658779c418b8d7fc72ae5aee23c1a928672e1c435bffb65f3864f6cb3dafe85b89ecbfbdbdf7e7f8f7bd8c8337f976ab2c5b7e4c4a57ffc32f67b4acb2ff7e7fb3cb6f67b3dffdfdc79d8c08953fdec25fb0b76c08edea8f1ec22c385831089325fdf6efecb2fe3276f7c7bbf9ec785efc32fdd0d432c7f0b12e2058fb4b7f2d134d58bf87c1f135c817bfff9895f6a97ffd0557fed8f78aeb97f0f92dc9f93a30eb2a5ae582e1f00954b426645565d7d739e13b9676c72c48d7ed9684b2effedd9dc39bb666e7bca730a8e57fed9f8116bc2c55017b17c4a5baa318985ac34689ae72512aefecb15b5dfae2f9))))
(br 158
(pk 8 12 0x235bcf1f1ca7ba319344d7c0c4bb1825fe56f90f15f4d15472afb18181f72b6ae0c65e5365ebe0cdd64d7c9621ccd56eedef71054796c564a4d42a7a061e9a0cdd8b62df6c727a39cab8e7a7139fe46df3bbb625c2eb63fcee2287c74e5fa279464ddf05ddbbf87968e4eb55575bb91b53a009dc76c0a71e009db4677632a054729dbc7d0f51f26195a0e4b4f7a285a72658fb181cfd5db3d05d6f3efc1963d3de4df22a9733c02cf6f029db2a7d4b673a3cf3d07a8c4d43e7b9eed38542feae1f5b0fb916a5c54bc92ecb1fcfbf67)
(br 154
(pk 8 11 0x1964c7bc7aec32c7a7bc98f9722e4edeb8844de8f18ced9ea557c7a67f93e423c083517f21bb9e885ae6f47a3c7c1e18cf47e04bb87bea3e03dc23fd8f5c92d0fc3ec49fd40c1e8f740c849b940f87d7c49dff10ac4c67bf5c94d725391ef2f4f7d8fe818223def7ae3dec2f6f6e7d7252ae53d1aec337c5448f79c8187242d5f03be24c684e82a5ca1624ee5e92b9235cee422473be6f82105b9bd3bb0fe8f713b63227e3d0979e878fb08f61edfc3f920ff1af7f10337ded72011f7d81a9dadbfe1008115dbfae5ef451bfb6c54f7b09720f47e04c6b9bca5ce1b8d0ab9b)
(pk 9 15 0x60443dec7d7db1844608e17be2dec61f607fa7a7e85c030f7b7ff4b74b830c5dba5d3cbd371a33d3903dd85ab61f161727bd84fc7e9db978b012e5855cf6ff7e3df380a3f5c00d1e10448cf771e7dfc1ee79859e4ca7ceb53b39c427f6048e5c302271681110bb813d1dd2ef629fdb1815865c849728a6313e29ab6f986df7395023884b7f2102226db3a4072af2d971d22c4225a9ad71396ac52cd46fad2e52872dfee515ce3e9137a54bd7249c13ffe2b2d5327e44ed84827d32ee567185810bec786b968e58c3e0ffd4f41eb5c4cb6c4152d1cb1814f9e1be0425e62edcb897b97549b7ded2e630b3fc05db631bfdb3bc16ff519eddb0edfb74a3631881ead6ed8cfb0bdc8f00772c4b8de97c32310b5e40fbae503d024fd647db39ce58c42c23e458dca3910cb7c173bfac8fb6391e540e4f6c4025ab66bc05621af32fa5bee86411232bdb0e2328cb4e58f3c050f13e0c71bf51db1c88caa5dfa00a5ca87cc44f85a2f8ba552dc6fd4f42a3eb790f3f43ffdf4fd397104c3dac5c957fc3df40c4043fb7d6542f177e77)))))))
(br 112
(br 155
(br 168
(br 82
(pk 7 13 0x11f5882691086d2e8d3f4ad7addd00c9c1fb1d7c064faf1834fef748a6f8b180d465f2892faf6733020cb9e9bda43d318033193cd4b95b8325d9c9737aeb43afebb48ca64b9992f8569c831f65a51c25100cc45aedc2b618968066653cb5db84a2f9462b71e27b169d4cc51f60d3174ab)
(pk 9 16 0x25cd78f52bc98e4069eafd063d60d67f563ad549c4e66b45c89eb563459cc974456ac67fb9d1748acf7fa975b00c4b7ba24c5bd735e019c58c3a4f4400effb43241267de01833824ff7ebdf28634e4345d2668c564626209edd642a6964b84c9789e0660958557ee095e2d1356a4260dca5eb60446a42d7275da12e74adc119f7fadff5ef0bccab0ca5c8a4c0c3b6be72e5cc1552e6bb4fdc1b95bd79d62b1e92e21ea97231eb1aeb48caedce68b6d513451faac7b4e2c972d08632535bfea5e1fe66117b1d732097e4ffa3496a59317ffa46212e32d8b69790d35ade0354b465fa9adff55d1c20332e8c434f107dbfb8447ec199b20c8b019b0cf04af0066d2f5a7b03287d999da971fb06711dd79da25c66110db8c0d7e99ad403a38558aa0973384aa062ac5ff88d1ea235a46133fa0b75eed4b9995585aa57c18ac8c579d26f90c3828c3d0c7fb061d5391a593298e44c69c3d8b13e5362e00f09aeeb5519cb89c06538b04d2e4375bf75e00c8301b1ebccc0f2f69da4c9776f5aa95e31aed5375a34c128b55da4e4f0067a0ff0637b069fa451c233308ceb5298831ebbbd6ab2e97ad67))
(pk 8 15 0x87ef0e2845a9d8cfd2d87127ad41918bf3a127d7b18fd1c8825b5aae4aa137f48dc4178bbf030c587ff7fc0a469d588230b2c72384bb9d3fa7ea3330e427fb84e6a101813199fb0a13542d2dfdbf134203c20bc6a8f8d7fc06afbccd09dcc822cee4ffa4c459dc3ebda15d6269d585e8855031547c3de8430bf3faadc41ad1055265a3ecef91ceb5fa39d6897bf47feb08cb4f45a132d5bc14e27a27128813fd2d23c15b0774e9fd26552307ac14e67f5bf04f828d4f00cc14e5b5677e5))
(br 135
(br 166
(pk 7 12 0xfdc57ea64bb1ab66344dfca672531dcfff75a1fb980b7f4ce5ffe4ecb3dceafc98332a32fff32f75f83f27a6bf027c7d97fa5fc3e35ff78c8af70a8825a6610c65fa5a2d9a8325bfe635fbe3bfe19712c4c4e277f138f84e1ad31771d27e46fce76a845f94ff7086590df9fb4fd8994c7ca6462353f6542692fdd6ab)
(br 168
(pk 9 16 0x1d97c2a4435422dd357613833f0434884f976a8eceec62391b0fe833f96e13e4347cb0fe91ab0ee4dcb15f76a6831d43841dcd44ebe93c49f84b754fc330f6856f350eadc9e10304f1a1fb252e0e4b5d906ac4c847ea5f7b432f85f2634de3f064a11ddf266c7af321196e118ce59884223709196dc62784c62333b84d427cd65a7e3b4731633f44dcb5b22d4c478d1da8d067b7f48cb70ebee47ebb0ed86bb16ffa35e5f06069040320c06e58ec3f034edba0df20e998c47ec66498fdc209db990b784a676464d631089be435583d397e9fa317394bc0d2107f25b5c4693c20f75e8b5cb0bcc5dd85b3f5ba6c18c62b4d0fdd9af869adad41dab4ddc6bb5c882117da11022edd7a3708b45b4d72edbc16f97c1f683b01db9851d2f068d323b70a394f4b91aed6935516e06232d2622c3fa9f6b78262796ef6060cdb9687d18b6c208e4b419264b58e6a0c6e6413918d6ba44f910dd1e98d2626adaf8123dd72d0c5f5cb417db8237b6dcc1dba3b53569c8c5c7dd85a2099132ddccce381)
(pk 8 14 0x5e0c1a0c9fa178306930a45af4202c6054c577bca45809cb1c87e911905e23088983ffa230f897fd23264116ffa104ed1a727a77017212fe7eb2f23b70ca126056dc86c41583231902acef196a62be3073372cb632915c94881799066b712a626da96f38114c4c5af744edc0991ba76937396aad7dd9de381a3913f3faed10d3ce4bf1aeeda6248c5bdc69703fa914bd3122e57f19710feddfd35d4f03587f45226446350fedd12f7f39c089431c012100a69c918a46c4047ce71cefe3)))
(br 110
(pk 8 13 0x107ee1db226cc135fdc6bba4dd30d75fcdc7b27a4f49ce271ebed717f15ed7cb8220fb4edd7f7672397f0f8a826e7afb060de367658fc8579c41046f3c7b22bfcec14bbde99d0cb0432737caa782ff0c9fe73cfa9e09de388d07f838ee60ff299bf19c632dbef45e131ac6de3baa7b1bef45a9e7ed73622cfddfb8a6ce4719cec3fda6efb833edf970538031af83a707cfadf8b6c1d3af573670410d44df2d727365c6970cc64d845af7184f541acbe103fe349725f58c8ae4cd2ed5368d13191017b4b89cdebb38c5d6e1e9671acb83e0336f93d9f21c6b94bbbf73d5a0eef70ebdcd78fd3c984fee2a6b91b0635ff11e8fb746360c4e541bc4d3fb91cedf71df075c484b886b919b2f0464c2a613766b9f79f306767beeb72f)
(pk 8 14 0x5f86d6bf6232b94677962015cbde53c8d583fff21f231883e57d18113e316c2342b9791fde9c233b631f2fc152ddb87d1c7f944683d1f11c7f95f2008125b071641c7670fdf209ade56257e3ba12576e13082fd0982f0d7fd6d105ace7a710835fcb7040c70cdaefd2dd6ebc19871add545ba841a5fde047eab06b5cb8ce791bee326ebc0516b6b5f7165b5bf9c4b4085bdfb4d7ee6b75a1c8d35fadd09cfbd14e3c68df78aefe2bebff19381027c631a20ad93958db8d111aa2837c84d4f6b95788225882276e1be88c9ca3289d44846641123130f9a791d6a1aafdcee1))))
(br 106
(br 113
(pk 9 14 0x1db08dedacb174e41afcef00ac4a7a9ab2c5db5ba1f185e9b4e8e78c9d7e86885676e74e7bc72e3fca0c3bf571c15dfa0cee3b48f45fbb6ac2fe385ce26c7a9c5e8bd0b9c55a71877e483e1af37e39d2d3565fbb1b8e2b00c569c8d3d056bcc74b93e1dffca74c4a23d238e2af0c29dbbb6588e57bf9fc623b0aba25fc58c71e38ef7f3fca7438b9cde92a25ff6c33513afa8c2beacde30c8cf40ce83eab986a791dfa1031a69438c8c3a5291b0cccde9e892e0775bd28823311aa786b4b0d087d236180ee31f48ceef29553a48c31e53512e44dc311a41bf69094438646e261a9e477e2510d1a6fa3b66ce95130c477e7a28d35903d396fac6b26c6a2561b5c8dc539deb503b1c1d57376416fcf1c85c5187418b89b06f547c67c73a561b89b418c33610586e723714942faf9)
(br 116
(pk 7 12 0x5136a469d2877698cef9551ac24a8dffb0ed7e327724a8a369239ff4473aaa494449031b018f49475500d7a06830fa4be8ebe427671d13806923bbefb4a28bba39c418ea2744a3aff1e8077efa8c98325d49511246d4449475147fe00c77275551124775127d7f6248f432d243d6b9b4755124037f9b517d7cad)
(br 114
(pk 6 10 0x1e5e8ad8620fd53a8838f0dd63ac90e363737f80e19b1f586ad38c1025fb04ac6ce8eb0d77e4d8ceda63804c3105f4ee620759e817bc1a3e8e0fa8b487bc1a3efaf9)
(br 111
(br 155
(pk 8 13 0xf6ff199358c045c52c7897098458c8fb77e1622296162962226edff3e2907577c83c8c2b9c539df941f2cb7fc58c1428bbf06255bf0307ccb2736b1673fc5ece77748c447ced5c54d2c3bb4885331c138ff8ee9d205e71ad41897466060d0fbe65f1d6210187c47043b782a6710327f6ad401b88f7908fbe60d2432cf74cdf61ff1a832c74da846b5234e5e9dd29847705e11a9e9cf913bfc446a61075ef08cd08ee32d3aba5d1)
(pk 9 14 0x20c6c8c7abf1180698a71e41bb6a7899d74c32d2f88a348e388cedc70f4dbe427a2f184ff2bc67a07805f3f29f2dfc1e19d15f1f004f40feddfa730ccb531f2c1888c3bf531962204f18eb7f89a641811a789f6efce89c74cb3b683bf2df71c3d25bda9848f3622c11131fdbbf139db110c7fc97531689f71cee5315e7497f7a61932992e03ad43301a3888115bed9612bae99ed6a749124742fecb2b99c708d367a026becb1b475af955085d3cbd4a7b3f91f6ceda982518b783233bcedbe6388ce2ed87a0917182a7eda33a3964e1e57a79189f6c8f077ff294c76c9677034467cff9a5fa9938c0d00e749dcc76a0bc76dda9d7c75d3237149065ad1a88ce20b7d3ee9890714e428d0b071777ae9a5d1690d8b77b53833bc2d97c46a6974446a98986241f6896a683da9c5a41325c194fb6cb11a4629a5d7c4b29f6f04e29d248e710e9b517ce1))
(pk 6 7 0xf94a6716587a9d7d240cd2f365332b44d270825261bc66956a4a714d68981372e18656df82352f86334bdfdec98f3677)))))
(br 100
(br 113
(br 154
(pk 6 12 0x2b25d246ced88639c4970b6e46508b5bf72312e8cf6dd885c7dd45a43deaf46919d085c4434497019af711d064330b0f7130cea1f707e0f03330cae54509b7d)
(pk 9 15 0x3b68d37cef16e8579f19b51b37d105313d24bf53a2d23d06c7ae29c56763629eae89d3100c040bbe1dfacaba7057bf426fbc6d24eb61877e2fef2b7f193a1379da222c06d24e22fb64e9383e346f9168892a29c2dd0af3e316e45bf15d7e45564e5fb7d13a8c2da3586360d28ded6f09c751aac6bce5fedc8efb6e4bb16a2d22e84372b60ea1a2fa7346fbb4eff54401d3d46fcbf3a03ccf0c29faf5d56289d50febede402b90fe5d0f5d9af1740a8d301e6ee4017d34344ea19aebe85b01ae825d5453ad0ba6cdf00cc1e2d7558024946b7aa8ba72c3bc1d4126ebc092d97c4e3dc1c235a5fa4b84ada7163a837ad1ecbee2e0edcad808b5faba061d17efa722750d1c68abdc4d516c3d450df83db90b910e3c49286897698ac842b971993e956ba9c56179a2d7dc77e086eed5e751983adc11e0e0d8b3071f2e0f1d2042fdcb0f2ed3c8f54971d7e874f6981dda8920d1e89146806ba4ea3b7560f08d56fda653f54d8030f4e3a33f8257a96ea68d25d4cdadbfeb4bb31f7))
(br 117
(br 162
(pk 8 14 0x563886ac1c4ace063077270ce4a9a5971daac72c33188153c14685c68dad419d2dc621d1078b68a101fd692fdc514a4b7bd338ab06204015c68d552ee08cfbb6ff7b1e169c92da6357f818b689b4e38908ae1641878624a13e1d7afad5088a2aa5eafb5fef172e609085d4bb96f6b7235d6a88b2f3521f7155f22111a0d5f6c0c191a885b910d7ffdc947286bb51eeb4a695bc5a7367d29b2ba2fa1cae20f3a977322160351323e64fda8218c8f1ecca9d197427b8063b7795bfbdf92cf74c7244918e4c2c8d2dc55855c69ee1119047923c020155036f69)
(br 155
(pk 9 14 0x840bd4c534bc8ab7fbc09b736e4219d242d747141dcfdf823a4ed552eabd78da96dc875592ec690b5d3dd76c3541dce0b965b914ea5e43fade6a4d54120c6cceaa978f65d5642f04845641e082f1b72cda9d401792fc2f32552eab0948fd844fbd5b6aa7692db5d11bad864a3f3cc4bdb7383af0316918463bdb4bfc880bfb6e488247fe41882e2cf9dbe45f91a41ee0a31c47a945e56e06b42791b7fbba4b8dad1c89e88d0b711dc1e4b94031fc79c885d728684ae545141068feb50349bd62da6de0fca52dd54beac1d01a52d37162ba2c21a28ae391ff0d7dc9534255bb9435da8f710792c30e5c68c81e52ee50e5b7777dd68a63a7e7b9162d2b79597e4e3aff0c84e354ae5374412bf2018421ab8a5729b338e538a0c8b01834ad4b6d7a292f0b60c4d722452e46437fd0cb806075cb7976d9f4ac33607f83233dd3d81bf2ac5c976f288cb6e21ece5cb95c797402f8338bff5e06108ffef0f2e4bbaf3b83eef9)
(pk 8 13 0xe08f53b39d612015b87a7354d2c56fc8b776dda8d53338ffee0460615d5a5e3b4856c131733bee212ba2095865d1e99c0fdc15b48efbbe60c1d36530356426f22d10e8d99df2c1c975e422307c37b8310df8410f4ce60e96941ee0f86aa41935727991d826277dc799057fff9274ce2b9f79cb18ad86f2e65c447982129c25ee6396e2dfef8ee582eea88b062c12cb8cfe4a46e4ea8892e5bc11e77dc233d4184bfb6a8f2b5192e83d6e024dbf272c2f92211960e5fee74cef90d0dafc39ade5f04ace66fdc0fe33f221b4b12d4d060fd2c3fa9af50d51a2b56f1b6aa5dcbee7a023828e36ce2e808ba1752c06ab8212e9801848ffe908c1ab06a126fdc5d268f7a6ac5737453ad)))
(br 116
(br 111
(pk 8 13 0x724eafc7fb803bf7d22c1f7ea62bf16a67785e01a74907968b43c71974b72196c5be96e1e1a0f11dfcb41abddfefb4436711f4b7ddf222c34f74e3e462e1138a7d38d252c233e96d10f90d1c53a48bd47d5b04fb57d24837925bee56a393ee7ba7065967d497e4363e596bf6e8f74b0cdef16a2ffddba06fa69e2fd1c7429eef947db67f0d968ffa7be81e7a5a7245a8afa32c749c27457da25115abe96fbbe432c349c032122c349ce2fa92972f8221df1cf903e38717c8075aaf52295a8faf90d274914d39a408b488d29e26bd4e8683d03045b51e6426b456a01a4bf24d4ba5ba79684927da9296937df783)
(pk 8 13 0xf6777e3d9efdd0f24a21269a89459fd83b65a4be4510f54e5da4a29fdd29452ee728a746072b499692946906fb843a25b190184319690ff74222d9c32198f11543c670706fb9e88ece2549e723a889c935a8b8f5d28865d8b06632cee48863c063e87974232fee251e8030f3963f1eaa977ddf26d688367513924e13d6bae1d10437dc677b8f63a7b43451cd7f74e1d3c91380327ad474fb65b3806419ccbbeef97d494a3929233dfc0d7b9d3dc396fc9c96897e92fa8c60e477cef95a91d447af94a4b8067c9d5839e806d72df92a29c27a2553a975f7dd693))
(br 111
(br 168
(br 155
(pk 8 13 0xfd3f49606a21bd2bb47e7f44a218c8a7e9c6018ec1888ea53cfcbb4cfea1c5a82aadbf2a200f5e3b493af7c8741de48f1356eb50675e4d44c7ba8116bc434b1afbf53fda2843116d449bf6dc489f7954ba3a9175e6bc10f9396a5f9af83263c2e818962b9740f9e46bdc4ba2ec1cb8d78feb53af90fc9744c22966bd6ffb44cc0f01df89e4035351bf38fbafca9ffa3f202f7fbbaa7c18423ce20fe5b831db353a5c93b554973965b31030a7f6fd275459fc4a7e44e4c3bbb5c312483ad49c452fd90b67c5117d9f3b6f26db85bf21e96e74bc81b3e67c7a45bf6dcef830ef305743bd2906374f1a81a0ca4ab54a56a7b2ed3f6a217b6bc4551a787a6bd75dd1106514ffa24d2e5f)
(pk 8 13 0xcc9d6b55f8761b114689ad30c30effb55a992fddb4912cc383095a3c257e9e81e047f3073aadc057efdc31d41dee5872d6e7792c7a2eb50d003f4803831fdc9ed83c124b46c5c13d9f12d9f0feb7a28f4d24a78e4933326bb5fa7e934ea2e842b777da24963c83ad32e8925a300d449622b5386d4f5fa0602f3d814760e3c092e807fbdb3f698b7fd00fb77e3f6fc130b5371490edfbda115a1cb10be6b50b797d6d744bf2e191d3eeb52dcc478688d2d7e849165b550f19c1c0d56a843da72e008ce0e56a32856eff1b5190c465f9fdedb3f8aa025d3b44d6834470f01c2c96655c032dbf54c27dc1b48ff5e56f7e72460b0c7a8df89b5a8225ba9c769322e88eb732a6d24e25cc479d45e47a2caf90653e1685f35a869d))
(br 162
(pk 9 17 0x68e61807ef04e225e9a5003c151971281258c1c87f4fd8b01c1d5f472113e5fc2a977072bf7f8bed9279744bc732b5f21922e5c8b4b12e883d4514fd3f4a789f6d7a8a7fbda075a8fd76ceddfdb88e45ed946fefe01bfe998819a23f2e3faed80c5f9fd307b6067ed1bf3920560fe9dd01e1a6f3a792269fb65851b8c4f1fb4c975f0a6bfa27ca14701abe64085af56a02fcc2ff54c5dd6ffa8cfd5323120891d7dc5a416f06a694538bafa29fe1be5c975a9ec38c2c975a8f053324bfa4bad5ff44af845cbfe83d5ab5e85a5b8a0d45f2845fe08c41dc4bfbd90e0ff81565cbb883b8871fd216bd4b36a2f9037d06e89af5c65ded8a625fa69746b50ab4c12cafa744082594c0fb75a8088c04f3b03ed92eb54b5f1d94d2cff12e25c62e98b5e1881004c4019892efe5d46171f6c53fbd743c0d1fde0a7)
(pk 8 16 0x48f67ff26fe9c5fd3bfce84aaf8100906fd1e64970d3bc76cc811dfed4bf11ed9ce26fe83f197e46fd0354532c6fdb5e46bf530103211e1f9fe57a60459f5e7f6fc120925d308afd9611a5849d0b7fd5323570d4e22fff496229efe096ae15c992c4596462fd96a69d6810d140ef45ff32e9e35017ceab9ec19bdbf211ad48c6594f6a35026b2c45eef56eae9d2c0ca11f97ea6ae2ba9a7ad432d5c5e55dbf7eb6228ea3a88abb7ffc5727007fe6cdf2bdfd3c0456e0bcaf7ea68ff5f68815d19d32c32c96e23a423cb410deabbed10247a387a0be06affc9ed9d0454b12ceab8bd25a1710ff7e7f48584d5717d2c0df4dbe40f273bc3203068324f060d3beff07)))
(pk 8 14 0x98d8ec6e2cbf25c536f1b4ab4320cbe4f6c4ece94981802496bb783cd94c29b496e3d1604235af161e92de35f161f2eb41e832332bc7a2c085bd633753926bc7f1645a71feb75ff25863d249fb80336169bdb60793098d81a4be45a6bb92392ed7d252b5d7266e81e6622c3d5c456c0d751d161e3e9df6e08ae12dc6c6819db161ede07e3cccdadf70edf72631b4c4d286c53e605828e35daf1e55aae32efbad02e81e0a5cc44a48b44b936b8496b2c5aeb1ec2247ae5a063bdea341)))))
(br 135
(pk 9 15 0x144781b72037e51c54d168e93ce14dd3ee07b883e9a4b78a45db7c8236e69972b7dc920b525bef91d01cd8b55a63b51d541e48db95bee510f0df1fe9288b7dc74cee50cb8715318d8316d3f7b941adc3ce372c68e2f942134ba0cfb6a773eeeff4490e2ec847cfe96c7e73dc0ff72485bee7bb1a929b160774d57dee5bce41e571ef03076721ca106dcfb9247bcb41c989691f386211ba5effd3dc92012e4abef6e46ec1cdca18e1cd1a081de631c47636167b16f1b4ccb7fd117195e3906a72ec6b5c1fd30f31b06ff74fb8ff27a218c73dd1c7f93dfe8ba4fdd726137ddbcbf8b9fd0fa98a0fe839b174ce418cbb1a4bbe51f5fddd85c15c37b6037f4bff6cb423edbb53034b4743fc4f8c56ffa5b060758fbe7f616e3f288cef8e2e83d54df0681a631c6ffe9f10c7e52e869ec1ae918b89755835af9298f947ef9530d3f54ce475bb5ee0ced6a6fb80a337c9db76a63e4048dc42e8968b559706897558fee9207d7f461be757e7f4645facb1d859680a7a81f0b9d5be625a052d02df23fbe975ba45b4df74e8ab)
(pk 9 14 0x1ec28c70638cb3f58c0fb26e885c3d9bb35785febffe03558e4ef062012374afeacb25c9d28ce7c62af717c80fe481f6b475788e1aac47f1939cfca2f11ac6e41c7f9bb260a3288d9be8ce46f1041f825126609bc4c6f1347a3643a49b4403ffce2836bf942e98937df072f0be19d03e7cb38c6c58b5db257ca48a08cdec9831ff7bc17383b55dffdb53bf9687cf6cffbf96add4ded255c718d3de063bf70add70614def73cbeb8aefe15d8b9ce638720677f6b8e55ce26c01e5d8df77c9d0567713333046cafd9ae1f129c5242a706bda4960b071ea60e6731f71d158bfb5c6cee266602fece496fb8eb73dfcb7fc2bf7537b49978e12f831c7f95df2cb9d1ddec0afed3933b924badf7b909c778e490bcc1b38d9243656771598810ae399ce4a4fb3e53a14127dc3b38fbe0e5b0d9252f970b5d92419eb8660a9759bf99136777c8f55))))))
(br 154
(br 115
(br 111
(br 155
(pk 8 12 0x1163dc0cb1521f07ce60696dfb842a43f447f1910b6c8c5962a4ef314f73de2ecde2c424dcf7d7f24dc85ab8a6a9ef1a8fc2ffc0fa48fdcff72d8030fa49fa16fbaed81fb8f6c3f77e86b447f1fa3e35e43fac30f740fdb0d24c3abfde16cb0840745cc0873d498aff03e66a8ff2267e166c67f58930e1cf26b67f593711c51e531418b3ff591803f6c3fafc862fb6111619183e4dd6ff641dc42122bdf98d5b16130d5e7bd5c26c336da9e4df6e71fe179b8f7a79ee4c73e78ba330573b1c3ea8aef79ea15c9a9f2f9d)
(br 167
(pk 9 15 0x54770ee03006b7099944e450b5a738bdb1497f95e88094998779b70caa100cec088ce88aea562845dd0bfc572d76776440dacfbdd5e1622763b5dd0b1f18c87bb90f0b49d5241c611dc8416aba6ec6da7ec8388c2c2bdfc234eeda4c0345bdc771495c772a15dcc4400defcce4abcbe355a0d5ce7bc85fa7ec2c7f911de7a18c08063f4bb7f63571b508f6f99791f8a46ffd0702be1bffe9689f6cc8bb1de08968b79b3e53c23db147d8710c8f55f08ec7beefe1ffd0de16d21486e543ea221dc43785833260099ef9620b98c53cc5347dedb3b66d0dc13e03c9f0be42ca26457d857fd198c4575145bf8e2df37f9893450e10e30b5895c859db025733049352f7b6ed91024b4cc42c674427d9db134495bf83d5ef35dc3e3d8259e677aec85b8a13b876ff2b937b6f8e444569ce0a289d8eff6df4a7b11c50944dff773b42cae2110b6b03f6dbaa3c19a89bea284c8859eaf5fe1b848f825573bf6262387c9866ae7ffbb6b0c712bbdc4dfc14f32ba553c7bdb4f6149995e3a6e7bc48330f570f8dca9d)
(br 135
(pk 8 14 0x8e3f8338f771d63e2ff1cbfe1a26149025db358447943e65b6a3dfd09089fa49edc839be2315f0b7dd7db093fa25f985b88031a9ee47092a23b08949e6779fa35918ba4d10c4f30a791951eff4719a9fbeedfe88644ee8e18cbf98feb984e149bb8177d2b4cf2edffdd371e9f6337e9efcf2137e82b08949edbb39cf637fdd450991ef3ac846e123e613995fe50cdec9a5d2afbdfc1b6fac8e8a1610370976ccc137fcae7112ed86fd71ca9d)
(pk 9 13 0x1242c56c9345ee517b85ac2c79fe521f7b91928fff73d248299a909ab6345ee0190a48f760225d1fc4962e765895def0ba2297bb0e783ecf3d1245785842934406291af55873c7b6945ee527ba6dd53dca5be3dc868b9e13211d187ff8f4ae18d743285abee3e0f8ffeb8e4704ff9de05212661f7a841fa92b962370a519be3f33ff8f445887fff0af89ff761f9b9500c8706656be39cecab8c72b91cae15d0b5446338fff448e75898e6afaf28c63fb2a84c8f57ffdefe7412884ca4c71aa9202113fe5689fbb07c7b633d98a483e51493f1ff44923db4147affdd825243e07793d50dae1a12a1f6d04d86f67747490fb6b2c493b2c492da3f99ee2a1f0111fcf15044ef6d3d0a50bfcf7213202b9db4eb123e04ef1014757dce053d71c4d01e6e24dbfe572a772f))))
(br 116
(br 167
(br 99
(pk 8 11 0x28d938b91a53c7a110f565cb0b0ce7aff131a8fc3ca7b5d8ec9aef8d3c8d6bd96ba92e99e3d1a87a1ec7c8e7c0dc6a5d0587d90f8d3dae7f9f037d72e844f616bc43f1ca2639c66e5e44f4088f2e7c1f8f43d8ffdacf6f75915c42d5c3ef5fe7eec4a056ffc4256f84c28f1284472ae08b69c5c4ced74fe88e772b923ba78ba1e0ae76be791788445e2f7a798d73843637ea397db5e7f3)
(pk 9 12 0x174a5b51d617279c079dcef399d07c31739cef8ec1f9f0baf749e63dc258908f4701cda8dca83d2442570183a3bd0f37df6940c43abd5f9a253bbf207afcd3a5cd33a50ddac5d2681f9f3b31175ef00e67caf1d577c8e7bc1e0f573b03f7ae1cc94ed25746bf7a9283d2473034793c280f98c70d6620a175afffe3be1ae3cd763db68e1ad4f7d6bfc40300e8879da4fb021527791b9f00b20e979b5c4a3bbb1257f58878ba67f88622c574cff1bca1f8ec707a7684773daf9e1cbd07e1f0f57bb8e46c8fae487ffc1de85791f43ffe0ef427ad67346fbf3402ecbff9272463524ff7d6bc910fad7b2bd57881b99c779ebfc87bbb5bcd07358c94921e0774a876f95c7debb078ba15e3d5e8f6b2ee7f95dee74e715ebd1e3090a51b4ced67b7f095ec0d452476ce459c77a519c0b7fbb6bc5f7993))
(br 175
(pk 8 13 0xf7fdee3e0dc3f521f447b9f9cb1c5ef4887ac5d83e130ddce9a5fd0ee70fe78df421bb9e390b7b934521f8e63883884a5ee09a697f8eae2c76a58bdcaebd261bd117c0e5bf1d4872f723b3c72a4f6156f81cf6463db13de876a33c4a073de5758bfdf421b17f9efbf83d675bb3c6d7bb1c77b59300b428fcfcce72905d463de7c207abb5d050ba7a9efda93723b894f3c39ce297b86fae2911f3befb0db0e7bd17b98beaebd8f75d054a4d634f511fff9c1f1b8ae52f79363)
(pk 9 14 0xdc0cc61e9d98c3ccb1d86e0607bba2ce2d86257527388dce516d2ba9b23b15cafa9f8b9d9c0ddd8ae7614a3359d8f16b9c373d01e63774596ce7d4ac882da2ec07f635a16815ec7b3bbf8867c3f64cb65ea4da2c58c7777ce3881e1f83cf58c1f0f3176ce1f5486e263b33eb873956d3bc1fbb3eadccba397a507cda0a4f40c3c12f1f57d495c0fa92b9e87e3ddb3885ff9c5f5aef47610b5b210587df47a06dff3b8715d2d107b1ba5659ec0f4a4c2563876d3b49cbc07d5c924c3767bb85518b387b5acf9e1ca0723672a39175ec161c032d8fd6d121003fb671c8db60a03d13df3d69ef7d00e0ee711e3df619daf7c7fd133ad09e4928cf74f2533c380b0e3323d100b0edf015f56d7c0c3dad01d1e7a9f8829f65549077a53b292adf0859fa11e81e536249763ad082f146307be2cef3894a17dda81a8149a74a5492f4070f7818f8aef7bf8c63dcaebb4449efa90f3d683f6318f9e4779ef45259c4919dfe3e2e9db4a019dbff463187bfd7fdb7ee18dff20e0ceba7effa27ba1f3d4be931240b01fcf2922487d9d1d8c1b50879aa78f50879a86ca9058a59d1f3c06d7171e8524ce8e77f3f3)))
(br 131
(br 90
(pk 7 12 0x3fc8442776d33842f5e3e7d61027fcacdc090f048cebdcd08faed8e96ed73d19e3d0c584dcf44a84ab69cc877b0916c12d36fae06a12e7af678d5cc24e684eec23c1c60247b8b9877a5b426bc2412866e54082c426d002c919005f302332f9963ac0a1df10c9b4ef0974a12a1dd5524b26bce82a3a7dd7e786d0c8d7ec8eebcef03bc0bb70561fad6c71a9)
(br 97
(pk 8 13 0x148dfbbc73d95b63be7b483b8467b9e79fb0d1421db73697676ce53bee1a437df06f4638bd1ebdcf769763dc49d2c8df5edc297ba11dc5cb3dbe84776b0bda39ef70ddbe0c61ad1450f6ec75a7df08cf0277323c327f80f72634071cc77fca440e7eb499cf0ee7b86f6eaa3e2f7f4b13f7fe4f032854b7c32df25f703be832333b833fe0868b24678d472384b776d3bfb49)
(br 153
(pk 7 13 0x1774bae23ebdc91f0d548e591e82c19e875d1c176e1647a0b3b36a1033647a0b3b8f0ec65b6a3ddd27d845a26d016776f8419baf5cd606607b247bbe18eb2361b08aeff0f3954ff6c361b345087b372c996c3186cbbbc73202c6b998ce9ba3f5b58d2bda7805a3eb97703c3df30865dde38516583db6ee614dd9e9e3d0ce3d769e5295)
(pk 9 14 0x675b8d2541e96f9d1257fc3c2157d1fd83c19a14dd28ce0f130e55247583a0bb9635be6d87186733a0b399b4cb492a127e26368854921d5dcbb8d48b459201a380735da4e9b4cc5ddb4693a058ff67b6f8d7f68769017695dd5c39b2ce6edb4fb399a4aa4bbda87fb3fdb7c192a1ddf3f5c99e0af5a8e7e792593ed8664150f84fcfb96f8f0a7bffe24bc1fd24a9d619479e02edf8736adff612bbaf895db66684daa1dbe550665586556fd7c71833759509065722beebb6df3fddf308d8655af64c32a96fae15eff5e5f53dd1a457f6f6a54ec752192f4bd336492125094873421537bfe2f54d97d2dcf75f57a0e6e1af6c865ae35de9e8bdf6edb7c7a6184d9520b338df7b692ee6907bda984f7dda4cdb98484781975e7829ffbf0e63572247ced9776587a4bbfd))))
(br 156
(br 167
(br 71
(pk 8 12 0x216ae5dffe385b370d4bf9687f911097f87253173eb95020a89dfc7eee013bcf4ec077999eb187c3dd331cf330bd48ffc71727bcf77db9efe0c5ca39644fd3f7dd399cd22eda45e5a2035a273a17772a04319debb9772285485a2aefbc5d85ddc5d7a54c60b814242caeff15ddb227e5dc6f96debb16e7c1bffa3fc88ef3d0847c6fafe5ebfd9113e3f4d7c57bb7afff6ef0bc19e1ae5ce0adf1c487ea5fdc9f5700721fd1c793e3b38fbbec37858f)
(pk 9 14 0x1dabe02c7e7249330c4241a4cd5c96e6fe1db5cd7a37940138999e96417ec2d5515c8ab21e1fabe452bbb3900b99d8372c9dadaf91cec8582c7e7201322fa8f3313473db6fafc43b3bd442bbea7e3d0f85fe89b8657d45720084fedb7d6161e6684095a26b6da3ebfbdf0fce215cfc3dd81c5d6d15706444f8f7133e52365777fb98fe380b2167a1e097e42179f5e9cf773f21661b9eee4ae67a2f8107eae1eeccc73c70f808ff738e020b30cb5ce4a7392890940e0a391c4cd87cc78116b8f8bba5027b7f0790b3f39ad03e5fe7169641e3f76bb9e84878fc0cbe1ca13ce4a1eb9749ef3337c9a0125195c9984a74f39ae13beb9f89c8718583c0277e7c1138b9ca3bf9e1a1216af86604331c2525e7bd358e72c86ee0135eee619de7a760353db21caedde576d242d9f76c43cc24122174842265f767d5bee23fd95))
(pk 8 14 0xaf946f4fc7a3dc1f624977b50ae121f473f3d8f2ee6fd89bf7bfb648e1f07c85c7b203c9f32cc58b973ffc73bc02098145aef793b6b265808dc1e6d973028b420b1fa73bca737eb2c3e88123102a3371beb9edb9977fd3dd5f24999ee32e8fb427b17201f70fee9fa84153dee7b108f9aeefdf742b95edc70f8e6ed95ee41309e7efdefe2a975ae4bed72df32c7e1fa6a4226a879fc457dad1144cc5a495d9b831fbed95473eec8bb69))
(br 106
(br 181
(pk 8 15 0xa7a3a6e29148f1ef314508e252f742472afcd4a7fe3821f74255fff9b87be386bfe51884cddc4a79c3dd8ea4b1248bdee3b5238842e3dff28dce8242353c97b612a473b0bd8cd08d7edb990c749024ae35b9924cc6febb0929ca10f865a18f45a42be38c3d7bd49243d191a79ae67e8ae528e8dd9c58818f64b795096204c3a13a211e210fc42f6e78e9b9ef12175ced70e1f8487adff1ed08847a483f6f969ef12210b87ab9b)
(br 191
(pk 8 13 0x3de16a53d867bdca74163bc749ef4911ce875c45bc7058ce3a7a4711c04ef490ee84a9e6bcf07a4a32e907ad6f79d05a1e70ebcf3acfc1fd11d01b3ccc4bce7cf30d4fb239f5e7f80f353a3ab3f125e01dd79f44018fe92c9420ccb40c02edd456c7185b211989f0059e84b7cef78348fe0b32cbc9feed9db252be6aaf8fcaf896f257d6e2bfef723b510bb64bce763a90694b84ff290073de5a16a2d257282e38a3846915f3aa638be739284a5b84f7818253deae741acb4946a1db10b50b13a94b4f7b9dca0b8f7f2e42796b8715d6897e41c024bf20ef8bf23bd284a7bee4b42564f3888e553d7253c64b6d8ef4bf137c64f39ef6b39066a7dc9341e349d0c919a924f223bd2fb36a516d5b42477920e4f24d393970d09b)
(pk 8 13 0x473a1d692be0e35b074e68f508763a91a44769019ba387ad238d464a6e27e2109d109651f5c745f238d4e68b204338e1ef3361a10b9b1db35aee0b108f7fca75370eb3842e3e7c060c99b09d2167a1cab4946a173ae6621c30b879b1b83a3d38909279c675217bd675643ace370e23c1eb3f65483c1173ff972af7f363e1d0bd4ab23a32d64cf7f919d64a12dcb70af7fde4463f9d8ea41b55ce30b0754c72c66e33f7733f7a2163b7aae1f992c2bdff03f3e33e7ffe3a0fb2a509b0421fd70cd85691d90336185c8d8508cb0f908aea46ee5e486c639d085673eff2ee5eb3e847884ff8e74d937671bd1)))
(br 96
(pk 9 15 0x3a18b9b49ee1b837fa330df08f70dd0b58f1ee1ba10717b8976ce87eb886f3704fbb4db8045d2ae0ef88a4370a36a33ec173dbdd8d129b5fd70d74d57a9fe25eed2322f6611e6c398d8184d7ce6123d9d682b87a13623fc4210247ce6b8cdce4d237bc8e373a1352eebf6dcc5dfd15ce684d89a321344ae805f6e633769390eae41fc75770ce4c5be73d0059c6e1d73761fa91c60eb99e9dc2d1c8580e4547423de0f403761bcde1610be79b851efb9d7839dc5a477e50e87212fd69f7b71f3ac3f07e6c36b4396919c6e063fc6c37f89fe047c3b0dce41b8ecdadc37947d0dca56c3d8b7e3795341a426e407e26610c9ac90d8ff42cd85bed36e686d3fd9f39360f009c87da419ff96be8d433216772f9b4cd68467287fc5b5f63ffe273cc17db61963990ce7af3210ee5143999b0c1ffa640e1421c87c268091484e43e6c135cfb3ad5bb2c22adce41f1cff9d00337fefb370a79819d91b9777376d2095887c370d284a5fe2f29485f246e72740e8fc6e15e16b45f19f5ddfe527e2ee859c9d42f66e3d1)
(pk 9 13 0xa7fc3bce27908ad1fb7f36d8c57f5d5c87d0f4048a75ad7fe77bc3b29ff1499c779cd214b9f9ad0c9471cd771dafa39f879973930f94a5af9c1d6bb97bf3c33bb0cd48370cc38d4ad03e988781c257d1d42a4324ccf6d86912be8e8756535084ca4378ec9f600fdd62710e9b564779a90c93077d80f33ed48697f86e649b247d1d58e350853cc2ee649b482664eb1989c39d8f9e1d0ce92ec695933fe825e6b4f63f4c95efe5ad20cdedd9f4da253b6749262159338f664e8df08b75fc67726dbf60f8621acb58c073fb91fbec5fee43731c6ad87f8f9f49848335a313efb9b8944b7f1c8037636f75a2dcb5d839ff2d7d335fcd872b71ba28e636b4333902398dadd681b6d515ee66727d0ff3a5a659da2dfd8c011af69768a0fd9dcc6c0d270aed1)))))))
(br 112
(br 135
(br 166
(pk 9 15 0xe27b4508cbf93e7ee0f359ef7f1f1c4b246716bc4c7c2fe4f9fbe340589798fdc7df67b2a02c0ba939fb8521305bdcc9aefd0d465e7d27efed92294386a73319cf91f7971e3f446b2dd283be2521e25dc0849f7bdff6d990f7271fc4f7bfdc84c62ecbcfbfe058cb1df7c69f9771d1681c1dcbd923916bfdef0b00ccf90ef60bd952fa668442bf8b9194219245ff7bdfcfd488732d2303951688596a56161c5d8d98c3f1b45bf99c70d6b2d7d2232c02423f7d8b2fbd0b22eccb8599804c8c6a62e84c8461199cbdfa35f65ea6811eeb48c85d8f3b81d02d09943bdc42457b80619bf509fbee3fbf206ccbfd1d85b2f2d1ee06fb4f1fe2110c71b99439c6c91c3bee3ebf43f4fcdfcfa842359bfc7ff1f477dcc83ea102dee6465eb264037d64b6bec9e1)
(br 165
(pk 6 9 0x1ec4fb45926b4d62ceb832e765fa4cb6b50afa9065db5f5a6b96d7c1aa44d91ce24ee5e470edafad374322340132b6beb72764008e76340d7eca11277)
(pk 9 14 0x177af8cbeef6e0100ac6dec846bf40255ed2d291335f39acc3bb0eca8af2f418ecee2b07eacfd593e8833d3e9fb5f0f5a8428e641aed1ec43738ad7c1a24069d258f55e5ea4ef1fa5a3951bb398ee778ace8dd1ba0689cbc770860c6e8477f13db761faad55e13747f7e407ebe6ecb8ee5216eb8b449188c25baec614d57160bf89fd1087e5e259f7ab55fd09cd3073074bffdd84b65e1fff7d0f7fa5a6ebb15f6121775ac181f46035584e5e769e02de6ac735b5a86b33635af97c1a584664e75a916770c8358d0cf3cbcef03ead518ad50adc5b90cbb1a2780db71f1cd8d1998cc9af5f979d3f483072fba5fc3d2f9a30fcd6bfac5cda96e5bcc32196376b07978d73f6dcb52f1dbfa5a577f6d7b606a5daf0fed76a1a1f2d6340dbfde53f17036fe11e5fb5af83e771fab7f7406dfd2c3e979ebb27ee0f35c21fd26ec1f498eb582143ad8338bb1cea40b7f1f2a0bff6ff4f4bb56bb3dc0d1f234ec74984d4f3bd5812f5f830b591f7774f14f0d6109773d7d869f0e7784b5a210fd2197afc18edadf77611a5a85fa3e4eb50d6b401fd3bcd7134703c98fd91687813ad5728a8453d691ac8bb3b9b)))
(br 155
(pk 9 17 0x5a7882a5440a0ff3873534f35b9ca8e74590ee753abd6ce1efcf554407f54da881eea8f92e87a24ec9843b55f1f8300c73e700797551f52290ffcc968332e9e3987cbc5855523f27efaa0f733560ca7b5c967329ed787399ea94507b16d71cd483d064b374ff7ad46be7c6a9ef60f303003a9d53de3e559d6984831ac02cf5b20bbb5de60ceebc3aaf016b400d161f67831788ff3bc326c9974fbd7319e0c1aef4cbfc35c395e75480336bbcf6c1b9b38643f5a9620ccb1a039df727978fff72881cab4cdce35b2cfa90b50e19934587fdce203542660f760cbad1f9983315e4b920f673e7a83373cbd3e1d9d4f309ddc73a908bce43998e6b71387f73d4ad4f78afebf9c21cce8a11f84fdce69845382af987dc270ffe56ae275182b57174fb8330cf9fb9ff443e4c7121cf508bfe714b21dec1ae721caf1829687ff41bde9e291cd4fca1cccd87ffdc42c34499d06c0d1604c1f4fe6ad4dc18ff2625cc8361c768e990cc76b5c3ee33e3c7e0d07acfa1e70ee88fb7fd06419d335277ab)
(br 165
(pk 8 12 0x7699a1c1e2be39162848d2a06c9dc01e84a95f0fd527cc01af95f3239936bc39dcdd5a0994fb8270e541329031ccf4a7deb521def440cdef6081a889670a6c86b12e66e513cc29ee7e6cfaa05c36420dadb224ef8a14af460e3c1e90ad05d0f2460c7ebd811983fd9dc27fe811996f45085a0d426bc2799eb836dc7b423d489b21afe70cf05ee00ec69985c49d61e8b73d4d6a71b9db5d7873a106e78457ac7352836e83967473e0c1ebb9c380276b9c79d65704b20d52259f2f)
(br 110
(pk 8 13 0xee25e1ec8e8ec1dd91b23bf712ed5b30e35ec9ead0e7af9505245ad43f2e0d9d9ccec9fbea83237658dd3b6b8995a8dd3bd539d8dd54bab572f37741f31b5a83e2a8b137339754d9ead6707daa3bb985a0a064b824ed64564d9dcf7082779ee3b67dda6f5ce729ee7eb14a0d6b3ea8fc50a59c836d1dca7b5c76f3355db064fdc6d20cefdc3547e0deececb3dcf7833d0a79926738915f832925d151def0e772f)
(pk 9 14 0x53d5aa0c3bf7d51ba248308a6688ecce16bb4ca8833335a93f7cbc56a11a4cf40fc99d6a1b995fd1ab023ff0ceb5324c47578a79915afb86abcbc19c3f5f38952be20c3e3b0faf5267a10950fa3567ca1b5608c9300b044b3c180d0942a72fe73a0631f83095a15931489418e78367cbcb27fa0ca815973775c79a4cc89b57fce320dff6426fd04d962eed68a7feab1cea45ea9068cca9aa6e9d893d5a90c6e9aee4af834cfb95a8da1f976084373eaa95ace16cb8ec3bd933a329e460a23321be75653c8dae0a1de67e7d50ef5c918a79c29e705d5108ee6614b38773bc44ae2809ffdddb40844d9a256a41bf49fbbb07fcead473194bc1ac1086e7d55220eb5f767cbc782aa2ce418421f7bb68230636a34983d7f0f98b9feda10c55ce52251ab108da4c3693f942613a22409ffc708a3f198fe0cf5c196b01277936aed9e0ce71183483da9f91c12f76dd06af99815e8688f520d664331ac36b527ef979d87)))))
(br 103
(br 165
(pk 8 14 0x288effa3886efe87a16aee66c710cc3d5c21472bcd078a0ee720ba881a05ca8b9390785e8a9289450930e44dfe3da7bccdccff73392a10b393310b5cb40d4e2e84e409dcd9821a57aa4bdc1d700387eb8cd4b04ae5e0deb9978db9d5410e5fe9374e53da5e306ddaf3db0d08f0b477733615fe2a4ccae2d90e617b210d9a20f06697428ea40cf5ee6070a4bad7ff83979d148a5825417b06661f95c835b5945eb8ae08f7a90baaf67)
(br 175
(pk 8 12 0x7e46cd677afbe06ccc2f133c3b2672a156b8a21e865c6b9acccf75d1e98315f5c570f044ba11752e188ae1e083fd70fdfe563a9cbc1b29108f9def964a9c9186ba35780d93cfab9c05f9175bee73901b85cf57962570fcb8bdcfbc4d163de4cccd2c37f3ef459cabf27b60a4cca854e5cc3e07ffcc414343145dfc01cccedfa47113477b27acab48621995872ff8518739f97a69eeb0d39d06570c9afb7dce7a66e0d47afb07fc476957a7841d7c8e4d57648a79c760d87eb2a6f8badf7583516e722c278bdd7466e727ff0ed797ab)
(pk 9 15 0x1fe2a6c58bfddac97acf97872463677c54e40135d087733f886ca43652851b8a1efe2ecf6eb830537a8377978b10e3279257a21770bfd0cc1714dab06724e2897924d897951ee4983097b22bf9b5616a28ed069397cb83bed24b2f9712abc2049778bcd642a5a35ef44ccc1982f6826e499ab4bdfc17aeca82e296b92b2c89b3baa8ecaa5e842937711e1c9706ac135555ececb006bf28e16092fcab0b63924abe4f6c07ff58c15a20fa49d6c5a8617e68927f616edabbb81f5243642db2f5665e92098eef5ab11c0e473afdd5e5e96b306167fcaa0c197f5958e0a837adda477ba2d1f341ab3bca24dd44bd4833dd46164839bbdbfd25c0a3119fe8123fa5d4d2522fe397eb91c33a2540c60c4d7ba8834778580bb0b75bfdbfd1172e7ba9f72a2df5a291b70ee8ec2434537b27217fa249fd06bc864f87c2921de8fec2ca243a4e5e3b5ed1b2fe63dfb51d621e1eefcbb5e6c2c7a5da27ee9bad04ef2878fc269bbcd7a72f831ce0daf8f7fa7c4345d189c8a7f694ff489ad37c8c27eeffee09ad1ccdc3d4c20d7eb8876d3c4fdb0fba4f6d5bb69)))
(br 111
(pk 9 13 0x32f1b438afcb837c2cb1db1db33dab476ebea397b48ec0df0ab8c1420d7fa0c21ad57aaefa4706abec1239b46dafb07fc8eaf979d086160d066fcb3f83e307e2f6eb39c66eb9bb8be9b40cdeca4ba92a2d2ec349ef571e9488589639773751711ceed4475cd4f7ff8ffeb3fd87455f1b945480de1684dae6af1cea311c4749831ff0e3f0f4485963d6dcbc6c475507ada0f83871b0c8a48da0ddb491b973d8d818b597d169767d1546c05ec11af1f9b80325e42ae1f362b87e8be8af92eb7060ee0d05e3b6eebe9265e235691c732f32f767da22b87c332e9ad685773030fbe9b694b0a506ec0df0ab8570f36330420d57368d3d15c7a52758cd9fffddb2b86f1d18476d0f55f60b3fff8474b695739ce7312be9b80a3fcb07978ae2bffa0df4e9320c3dadc1e28b652363b86c3ba34f51d54087e24dc851ccce7fc4690c19d05b21528d062e3d67f4b4611ca7fd2f2f691446bc97d919b90c58eff8ad563371f84221a7f3363b0603fa891ff8ea118bfe3a3d03418c1ed35e3f10b3f8f369f06b6a5f4ef)
(br 123
(pk 8 13 0xb5623137ae20ca3669e36418debbb00616037c52e32335ae7523e2c15aae35cbd760692ce0854bfe9e1f9259c85849216b53ddc18e7469b3bc16d9c833bd48d73b87c1f67733610667d74a0debbba14debfc923bd3dd84b96dba394d78307cdb9ad6733e7661ad86cee779eaa86ca798836ee85c46b5dcc7396c2d456ce6bb8a5681b382c21cf8212d991a7a945ff99f83049d76b0e692a4e683e7a781f3d1af06395aecfab9b1ac837339b3e07aa1fe0897b056d4ad677d)
(br 113
(pk 6 10 0x1b1d19f3b370e8dd721c05af118bb4dfc41a3a1912136192390c3d1774fb20dc39f1a78e50b7064ba0f99de940d39949de53ce852833bc74cf0c4a38e09654a37d)
(pk 9 15 0x9bac134b978d2671b5ac34bc02c5a6cce978b4ce93843a671f1b6d2f01d6c264587c13766da4ee04e4f7683b061b60a58ae0fb9c1931df86fa0214dc6e660b20ca4da87e084752c1b15eb94e86bcebfd49df860ced620c6674eec75e1f2f0748eeb0ef6a47f886a375c33134623714a0cefc33741f3b35c38cc346d976c4b30cd685f49b485c59438f02c5724a0c4bb046651f8806923e1c7c492038f007731f019eaa8a2e71e35a0cc287e6060b67049d76739dcc8373493bc7320892ce8cff1e83193c3303b9c51421f0530677ad9cd0061f1b51bb845c1ad9dfda24a312ef5623c8c6607d9e0c0b025e6233a297675214a1118f9820693cd2931ac3683e6462b8aec1a799f76c19cdda083f899af1d73764730f9eb043f3981a0ccfab9b04be5dae463e5b1ef6081a9675afa41b04ec8c208b9a66944dd0653ce741ef393729515a20c3e921479b3a94afa124af4f14f6d47f9cb42b86ece0fa4a3a55526164741bce8e595a49831fe7518319b8a44633ffa212a5cd77749261068d6bf3919ae1f03e0ccb5dc27cc0d259e1f2fd5)))))))
(br 157
(br 112
(br 115
(br 156
(pk 7 11 0xda3819afb68b77e5c91d11fe6cee382b8b1188c22ac0b68d9e8ac3dbf1ff1cd94d1c8ea26d7f354e54bf1b1acfa9b3d39067b6eda41969e68eb2a6732e4b16fa744396232aadcee60b872cc5cc56173253dfae739bf04a1c08bf4f50fceb92f57e5942d5267394f1d2d6ac1735d644c566bfd33ecd8f)
(br 168
(pk 8 12 0x3e8c6a7e60f690d6f9442261fccc8de6b1f5dd1bee3c6df9cc75fa7edfbac10c9badfbb5189b49bec428e115f991e067adbc46521e01afc9d37d88c98a29c19fdbfc2faac0c4f57fecf6312613fb0ec9e375c289337e340f1894fb3f708664d5be95f2147611f6897ec28e1aefd69428f792a8f339788c08badae643e87f5852651abf615b6a8dd7841eafa19c3b5c31c693d5)
(br 174
(pk 8 12 0x4e16fac64e87ff59d34c71ce8fd6348ea3bf16c0f8e64bf299d9ce477f1ca88df55857f9f5cfa23738b9dab9d6ca8c83312327b4b8f0737ad721d46563e5e119917e65d7ce10c0747b5ed79c98563c67cd89cec7f61b233699d64ec3ab70faa098c5bf53f60788b6a1e4f4facbf19a32a050f13237d5602988bf8521ae42d8b6ce8e141c772547d2b34a3870261eadf45b89d710a3950b81e8a7b029183fda2ea8fa3f07e3d59134a32c8f421fafc1e6c36d31ccd1)
(pk 9 15 0xf74d5997b38f1c8e7ce18b9d76736a9b0d8bcadadc120b806bef61af31cfd9b2aa6ae39ce1af322bd5bf59d761ee5e1d07a4674a9f55fca1525fe60565fe7d626c69cc576a0e4d958ec6cacb64306c2919d95873d87614a9180aa6547b117d578a04eb811051efd26ab033566f0a542f44089b29e1d62a375bb065d8679c4c6c3f540f32210be5e5303d9f739a8999003d6ec8c220f5b06a13ccaab1d64d56127c13e1ae1235c9fa1398dc7323e824226f14232bc24e531b8e3e93a18703f76841ec20621c6a153b02abc50785d3de92e6f04fed84c30efaad6c32bf90e0bbe93a213a381719761ee5e2d82e323d567421c4d5bed1f97fc613f0e44d0846b67b1e2a08f08af540cfd05f0fbd07af32684c82f3f46f1d8114d7d1096c7fb61578a3f7dae457d62617098d22a1e15899f879905e043ec784fecaabc53d83bd6544c2f1c73bf95e0e0c9307bcc3d3a8c39cf56d1c8cda87a33d6d6a795099bc5b472aafe5bf))))
(br 135
(br 111
(pk 8 12 0x53d7efdf6872fc98f71ceb71ca7f4f705efc0106203efdefdae0c291d2625a35fbf4f7473dd1efe0c7b31233f25f9193119ee523b4f13bc91c770a3cc808fe36e5fa92fc0c7139cd1afe89988c7346bfa3eca8f7ad418afcb71c5ba7473bd89aab7215f9aa4256b7949613cc7a3b79f711a3825063df7c1c731b8e7edf9dc79978fd467a1e96c3efd486887734e3985efc237ef27c9611888d7fc3e28dbc0cd3d6ffa478433f937b7d8194b4625a0c793f77d)
(pk 8 12 0x3dc29461f4452f7077dc73a931bef5fd7cbc0cd1c73dd12a1e832ecaf8f6ce5e0a4cdba0efc358c91df8edaf8ce5f1c10c1a3c1e6473ed0345e65c7a399cbc230370f68c2060352f5f1e66b5f71cd188ec964b3ae03c27ba147327339dfb58f1096c9cbf2327332a1fb777fdf97e067f8ed19421fcfdc177da2008f08ede38f41e3bfd3611ffc3d0f77fa3ef044ec79906a3f72dc7a08c82edbf4799164783ec434f64692203dca7a32d656fcee4c0fe76b854774f288a413469ebc6c95ab985225c826e9e2745f43baec1ec2133baefdc7744768ea20f3677fd03b33aaa476521485d58e1ac646654f88cae63879dc193d1cc82fd3b8580d4bb0ada2c77b8fdc097ebb3fdcd624bd92e37d4219879f4daa68a387))
(br 155
(pk 8 13 0x1339d6a37951978b6ad3a0ce81d475a87ff69fe647a4cac8f2f52115484d383d4e051591a5c9e08f03cc5ce3d2b055af148d6efc62ab15857850d30990fcc87213f70ab8b041c521cfc858bfebda79fe6c3ea7e1ffe462dbdd356a430a326560b8412b29f848716fc8b0c8aee7a9fa1aab870962613775585c562b110d5cfc3876fb4398ab0b8a9e880a7fe9e4120e1f547a5effc977bbf3097e5f999343f30a56c00ccc9a2cb77ead4ea30bfa797e749e5e53c8c3dba4a5f903ce97506bdd3c00e963c99981f879cb75eb3b416e6a748f4df626620d7b240333fa46fc86642f64d110c930bf7fbf3fa8b00ce7172f81903d7a2c3e0fb70abf7)
(pk 9 14 0x8356098f6700716fc362bc13140c756a315ce9e3683093d95a86abf7167142c9bc5392ba2230907ab01e658dcbc2456a461a56a655fb8a424ac65f829cbf0903694999546bf571f9ce85428fa4ab3883fd03b96ec4a434569ab177b7177b71b3b8ea1ba3aa0b6eea9ed7ce0a0d83561dc71dcd72314f110b44ae28ff73cb8a7d92caf52a051e94e6b2ace7ea9e1ddeb237e91f047e892dd1d8d356418225dd1d10a79c141b06b636a2ac36b27b9ee6252b6761d948dd9a3aa0e93659b13d46f471b4e77c51e4723890d78f7bb684ef77cada198862518da17a95134d59d871aebd1e14f5c78334e106cfce380fa66cee54477bebe5e24831067be5e3beb8e43643bd8834f0ee3892a9c083aa33e413b9b16482149dea8ef0f4f037da2973e5fae3d8ccee8e525448fc555))))
(br 106
(br 115
(br 91
(pk 9 14 0x644de8c399f514a37efce85ff6d9fc3d596d6922f24938ff4f201c7969e258e4da1eb3f31f9a4a14ac639c95f4dd9cda74015d219af5edb3f9be57c7adff4a1db5a5d8d24b0b77e2df3348eb68646ff148bc9233d3c6d0f59f98eb4dd9cda745d0c947db3fb4bb1ec228b6a90f6c8bc9d6d2b0d9105f9385761cd251ede59ce8ed8f5b5a54ed40452f35f84afc8bbb52f535b491d373a0b74d2a9e2fedc979a6e4dcbc94ac639d3930d7f8a4dc9d4f08e9c929799374587a9c1e96d8c051d489d1efceb3f3867491619a79c289dd374ddf1744dd76c5718284e6d24f31dc4436ab8d3edb1dd34325094dccee9b8baf8a703a56f1d6517fbe8b8c735f9a6963df336a6d7dd30881e67fda9b5df1edf8f951ebe2bceb69b5089b53f3ec62d4fcfb199769e2ab)
(br 105
(pk 8 13 0x1269867c09dcd8e83b80cd9394d27994456938407bccefca0d95b0a7a21ce7ffb9a9b3b805a6e95ea48b62ba2a4785935a922c3cde7ccf8b21f9f2da9a2144da724f36719d4c743684b599f98f7897e7fe84a6671d527584a24db4c6b53cb66d3aac4e1e67ca56267d35ffa21ce049f3e0fa608ff9dc08ff81ab3e9415ed3f3371c0cf3e3a676299bd8e53c97475e97b93dfee7aa149b8e79c3b93a6ebbf1a788d2e6a5f6da4885e2ba1c84a929ecff1d70ff013d202a449b4e8a49c4f34f0967eb2e45ca79e76d5ae19199388d7c79c293380fe246ebdc6349fe744e5d7f9bbca0ee4eba6db33315b6ccffb517376dbe3af62d629e39fcb9f48775e924a4b8d72ce199ca790245ac3a4ccb9672e49ce53c867f8fa5678b5d2bb)
(br 98
(pk 9 14 0x359444f1c211e8f7f8628b49254f25d4f1343da7ac26cb984423b8f6f186fd1cdbb5c3321b089b511f6a64f5b5823989488cb91f6b86f781269d7758daeb8cfd6d613c8f3d25e26b4dc336a97a7ef801c9bbe4f4f2fc1e3ada0ee96629b6fc275fcbe6de64dca5f4769fb509be28cbe91f987a3a70f26e2ff92c4e7711c6bccd85235c723ff8f716fc740196d1d38a478eb6888920dbb54e510164a689b9e93bb3990b3abf8e7f939febf8e57d2435d35f9dc7f5ab0bab10114d581af33b371c630847f3338d9dd14e298ebb0f09e6e3b8bd9cb11d0ea78ea433e7d1c01e10c74d3a390d11d20f56616f2390d3f99db2100c78ce9d628eed245eabe4eb1248f03c9e91a2139b0093d10edb493ac4d8f1387ada681db4b68d24e6d8c58939b1ee91cd4d3c73ba5)
(pk 9 13 0x19b8034d0f1381f94763baf8b12d8cd7ffc291eb61efdfc707736b23b6c6f96fc6cee9b949cd9d84f42139c7bf1ce6cee3c2599f99cd647a0f426d3853f2a387a8fcc05fb601a3b3df9d2e5841d4aa4459b57e7a532e09f0c2e338e89c77e695bcbf30f6a338778e979c8e7d11db4e87ca7a0f0bb69ce97c5bf56b653c7437a5f170c367d03d8516fa3509a6c9bad8f4437f8aaffc4461a5d489477129ef38a2bf36f5ab1cd2a73b291225eb29e13733c33675b0d4ed412bfb0c12c3b70ecee4e9b88e7e4ea4bf294dcce7bd7ce0e93335a50c533c3da84a662211f9b483d3b9487749a636dff5ab026f84df9c0739a788b29e711097c51125fd38612fef8ccb94f49135a5f09e707a29c71acbe05c4abebff0eb673d03f277612b3adb1a90adcedf255b004f53fca6142c3d5b18cb6ff012f2a5dcdce6761da57585c0bff8bcbffdd58bb67fbb6ed48334f1db0bf5b0efe39d31))))
(br 110
(pk 9 13 0x3d818763f6d97e767bd78ec95db1e212abdb6c69c7c48d6929e2092e2ea8bfff073871fab17a2c33d6a7fe5e7633ee6fa6099828d5cf979edfe7687c51e20c1af37d106e64b0ecf169ca61a99cf78a733b14d589dfe1098cfa91387d52fc735ffb0edce5e1c7e0997b14e6a7eccbeb51f58aa70e9c0d242b3a234ad4876a43b5231f5adcb85f815b0e8f158989206663497eaccfd69fe505be1dfe284986b15f8994e5e3dd361a1d5830d4d2e5ebf56cbeee36b7419774194d5ad90eec7bc3bfc54e17eacc5a43b12c365e2343f297d291a243941df88593b684e5eacec70563de2ddefc08d22b15b484bb8b299a415817bc5082edb4df809bf81530492bdb0c0e320b358f10ae993de9aa4cd8f07b9a9bc53147b574c532c6feff9a899b1e698e77)
(br 155
(pk 9 13 0x522b14e3de643b159c119c9e8a7ad8c32b5b11c5bf1661c4a575a98a57fe8b018eb941c81a2d187df873cb9cef7aac615a5fb6c0f56462ebdea81d6d48e453bfc8c063195d3c4e2ca48c56772f3fd0615ffd882bb1313a158cec6ede752b608d862d5d6b370b64382ffe2da1c174e743ff14ad6d489c23560f30cac47156effe50ff0f521762f9c39cc21e2f9a5619c853fe304c4a7fbbf43e29d642c455a8644e62c3ec1925ff93438274dcc467fe25937912b5c27f948ffc560df8fa7916a65f9ca3569210e568698f60bd8a0c8ab9b98ab6438990ec5c2862c2d91aba7fe629184d3970d8453f15bfec8ffcdf0c7156cd51cb7c117bc503bf06684065b1f8ffc5729659cd5461596ee461d0bfc4bd6c7a90f885871fe0f614b7b29bda31aa1d586fad4e646570e721330c94ae1c2e088954f6194f57ec1bd753cae1f153d1)
(br 135
(pk 7 14 0x121cb7f871cc427a28f0e07516524c0f35b6c3a342c49ce69755f49e6523d4b17a9f9768907729f61d758da9dfd9e8b13b8edafa762eda8c8ea2024c63a2c320bd1ff1b413cd24473aa72f15a96dec317bdf1d71c2f0600bd82f05c7a317758e6bb8f76bed1b6dfab1d8bc4eec8da369dca40ad7106ca342136a90ee53ce368654b9c2a3d5)
(pk 9 14 0x1e9ff1c84b893692e6b2348f04337bb1a6acce470e7838e56b6490126b4bdaa5b525ea0cce92f95d8b1a6b23633ac4cf9b16eca9a22c4934c6cef8a6b8f4c11b42348defb49698fe3d562b2dc6604a795fb36a02b059d280ac14b7729ab478a1ff9785cf61117ecbc22051a46ac122b23332f2bff0086d5cf7f4f5b11035ed5b6ee51b23b4e5bbadcc1f4dfa332f11c8e04e936771068ebbed456daa3bf2fc6c37f680f668fbc5c306639b223436a50e51894474a8d3589a6ac33670d71c31cdc531f3e2de3a9ab11c3cdac9dca6b22e844cf99f5ddaf5cdd1118ba46d63051d62d62c5ac4eb8646caee3cd83a7bbc5874e1cf3729cbc9456a05ea5894a1bcf38e450bb15229ae1dfc7f19c822cb64d9b97e85bfe3e5f86173acf48e165b5f9484e463c35a69291adfca23118dac6ee6e251add62520e468fc93c948ecb67211462120d1a46f1dfc716c8e3df18465b3d09e5e9c234af5dc476093bf830068e660f48d6d1a73860f13774a34122d88d1ad6c4c7a626e19c5e18ba9d7c57a76d0c91a3353ce51c38832fd060638ecb61987ada8c6dcbe6f8559d)))))
(br 166
(br 190
(pk 9 17 0x11daa159f33f65494dcd2562159185185594dcf54c538fa62e85a9ac86c3923adccb7f08df4b1cea82f1f4bd11c2aba6351855b7d2e2b1b8e0887f4f14a3d5c52384d569c2ffe613af548e1705fdf069765fc9e130b7cfaa6ad18770ee8fbe2b0bb5436e611531149ece187035ab1aa7097afe62b9610ee5e50397761dc9c4b9dd624e97862b94b8be6c0bea71c4bcee4ec7ee910c9094ef7f1585c07ecbcacef91c848e1ddff7f6f80fd856dfdb60d4eede2b276f85d345fac97fccee32f37fb05d3850671cf346cbcbf2f2654d5e1021af31ff8c2717fdb767c315663727d82ec2df131cb237e6707e38be7d0b427605d8f9896cf809f6d3cdfe7f93bede41f991191cfdf99c67d8c8469bcf311f73082e59b900de4b910c03796f29bdc73df5e82f7e8459df37cde4305c470872e27ee45bdf89786abd01eca9fb520a6fd4fd8a65262f626b990f7cbf270352197ea7ed4beab5b)
(pk 9 15 0x636459f1172e7d401d22efd8047603a470f33dc5b0b873764237aa1d9dcb6428e47730e3b01214b8453b96d743b80c8426951fb21cba36bf51e1bf85ba611ffe9ac857fa2bc573bf3223108ee9a199308997e9bc035d0077e00ccdfa5da6af08ff8761d5493dc94768e3b470e1919c9bf42676bb844a5fbff9984767731abf5b5d6f14d661c4f56fe11b1ade0ed1fe3be6210e4a775d0a69a35f88736e612464bbf72730b3877ea7fa31b7e6f09c9f84ac69ccbb8447aa72097ed5b09bcf743bb134e662abc261870acc7fe16984b3f017367494e2fc0c63731b4e16f8b7eb60afd9bd738a6a9926e424e17ff0959119f4b1cf31fea6965fa9fe8dee67aab462b03694ac378a9d37f67b6297931a76fad81123422bb70e467efc56269ffcf3f704f7c63465bee6844e6fd8c69f93b78fdf6eb0061ea9fd9bc44323d5be4d5ffa69cc4e73f76f3980a9f3f0e2929acaf2e63618d6c6c286d353fb6710ec525057b5fd1c98dc5bf5b248e61143bf509bc4cc56fe197e6c0d52d8a06a23faaffc45f32dc07fe0924d57fe2512d5f34e1cd0d3ce78629f8a7fadff55dffbe17d))
(br 172
(pk 8 11 0xd22681276df5c72064efb317087e497bc3a0db9b58f30c8cc31e2c5794674e77efc5fcb8c5bf1d5b063cd7fbe17fbe7e3a316fc7990b7c20fa7ccf61fe2dfa4ab2e584fddf1cffc3b7ffe44e270af58939db7d717eacff34aff7c1d5b67f5c5fcb97e69df323cc33de0a4bfb49cbc19b9d8cc57255bf9be0a55298d94eff727e4e2fd8d79531be5fa16d7ec216e7edaefe4b58bb6bff68715ffd3363cee188fc6c742b9e1dec1de71a46f3f0ef614cfc38eafdecc9be7262a41dd7001a513c3eef692aa3ff08ec2173de5e6370e0ff8761edb498476430e27ccfc57ffd7e2bffec63b5fa93b7f087b61321e610adb9afce8b60d798e99f5bdfab0af7f8979c9dafed0effcf84efcd8fd5)
(br 100
(pk 8 11 0xcf7f1cb141cd2dfcc754ac4598d77fc9df40453f54e66e18d8ae67eb0dccf5186369f7e73839cc74bf1749cbefd691d636fe5ef6976a94f250cdeebe43792fc775eac42adbcbc4dd5111e3f44bdc6e4a305bc3977eefdf85da7ea9c89cc689538ce5e0c40d161540d171793ab35eba32d5118cab636db177f4baaa5d4f1da8061fbe175aac66514d787a6dfbefb8f6bf8cb1832c61e31c336a326d4658c84eef3067f5a430d7ae60bc0c3180f1beeba5ea1dfe7b934b0936896fa250da976a392261e9f3291010799108f5e5d78423e5d6fee2983c06df6b8b7eac76bf833eeaa4dc4e4ae7af21efe7baac58060ee9e64691fc2f5e2eb6a97328c770f7f023ee2519f6aac63dc9e0cfb1289fbaa8fd549)
(br 178
(pk 8 14 0x1eafaba3a4623c3b9585c2188c77f88561f76b3746ba24817bc1fff17d0f567b87e5e0f1c83cba4e92776f0c6ae918117e8c76a39465d3d05defbf39c94695f8f3bdc8c693a31d84eba555349359dc154ee924ddf559ae7d077276f49cbc178ffab251d63467cef5d7f39afe1f93b9aea4c3ea850a6c8d842ecd52af35fa497f7f1486976cbedcc306e1f54c3bf390c1c84b6f7a308defd5bf9e8aa24f3098a61caa21d25efcf540f78d7fd24e6fff7cbc37957defdf43b6c6f7817f70b6e6afbde14a2be30e55d53df2f175ce46452a93559d05b5505d59ee49cbc72d7e493b8946d0f52c35560a70724f3c3ea8f97)
(pk 9 13 0x1d3694825f4cdaad7e932e0a5f46bf9a4ab0055402ff4960f97a704b76a4da05f31fb439ed0e9d27547b76d7aec1585f93edf37c17ed8fd37b7ef47be44055e2df8cfbb272fcbfbd58afddef12bf62c5daffb61d817bfde257fe2bef35be535604d9dcbf65e21971a418ad6fff6f743bb36164c82fec0bff887defcee1f8e92e3c3fcefb9c87d1cbda30fa8a1ff2b071f48c3c25dace43f7fdefc6b8ff52fbf2e5e5fcdf6282e3c3d0fefeda3b10dffb9dd6ee4ff0d9b44b8f24bb2dab077e536a6e7b7fa4e5e0ed4eba6e0d24eee1c52e60f07f6dfeefda4ea83c7fbb63fc549bf0fc7494f729b725c7839df0f5bf8384639a44aa1fef7e7cb97dc81fee3dfb8eb7bd740ff7dfbf0f7f645eff5fef8f05df6dff74ddf413afd77d95f7bd25583efb37fb83fb125fd8a67ef7a4e5e0c8bf7d249356237bc24fde19d783293fddbec1c7fbd54d03)))))))
(br 115
(br 166
(br 175
(br 113
(pk 8 13 0x31ae96c8709bc23308961a72db88ba4618d1b7fb89b9380f622bce24e228dd1b7b54239b37f313a3bb1acb94ddd988070dd1954a07bb19169eba0dd1e111c85870d721487c6e8ca895bcc83b2a94258f722e5d8774fc2ba3b1aaa4cf7fcb885376f3d4c6857a9086e4b7a7470e10ac5d831595b1b89b988bd4628c1b8c421bc83737ade35343c4d508ee5086f5b2e443420708d08b78d6aa6ef11cd09871a9b8106e10df1973084dc8b6d51dcdcc514bf3fd7f2e3fd7f35762e55cd82bc0e727fd7ea417c4558bfcc44ae4a31bc7df)
(br 106
(br 172
(pk 8 13 0x5fc4dd7266a72f8aecb21ce657a519e1cae3f83fb38c574adf4b2bcb7588650fffeefd44a0e6a599d194f04a533bca902f7742ccb5e496aebf17f2f996ec4a0af4b7bbf50f763ee99fef096c4ce4bbca9da857ff38afc570c9730e0bffa13ea14fea632bcc47ffd5f7999791ea65c06717a5af2179338bce69a55c1cdbca939bef21e6bfe6c5231ff89663a445e58d5ca78faa915e52d7727369452589d7723fc5f58a93106773f2ef9ae16c7c0487ad86171b825f49f914c58fbaa6a5d8530e4a571ffac3fd62e2627fef95ca6330f53ec48b1576d0cc6ba791b0c29760f80908ffd6370a5282919be29e666b534a465fc4f4f23dafb6197f1389d5ce3ec5738e1231109cae719a8624e18d3d6c731fd3d4f5a5ab)
(pk 9 15 0x14f5ea8c62c40e0263e69401bd6799e9c02b6171ed0ef8849c36622f2b2466ae84da9bc149538104b794c58c36bd617cfbb8d78bc632ba10cc63370620726e077c526d539082931daa5d6c2e324521b96cc48bc9d63cd2fd42f416bf427333c1558cb5bd0ba70849dbcbf42c6e3f23108ab5b15dbe7bda885371280ebf4ede214dc9cd8ae4dc9d2d589d9e6a988dfea078fd09b537d09583c046eb600508df30dc2dbf2daab33db50afad8662174f774d13721fa9387153b509d373252b78b10e34e4253dff375618c624e21251ea4274dcc94adee536885aa0100aba71ba318d79417439189632c7e255c375f85d237116f17bef294a33c785d0e9c7591c5e5211c5e52950faa17bafff13bfd2c85db88c658e6eec6fb786e15c3ef57f2e02bef207998c64a33b3e2460098fded476de141ded7ac4a4d67845bc2e1b874e0f88bcae1bb1a50d8c6a61f544f376706c37c306e422dd3bb096674e15fdc5fcd2866c3088849fdab09d373b2fc372743b50624fed3724f4dc4f13a15615c1ba4f4a9c65bc088c22711864684f717991cc7e65adc8c3cee2f0b63f8bc843757119da74a3b4dc9d17c3b1e1))
(br 176
(pk 8 13 0x2feeb267b895d08e7ff321f582fbe31b0faa048799607318b7e612758785d15bcf726e11519d98efe33e361c0e3eb39445bf932feeb872fe13235ac4ae85c35959ddb8ec370d6da7f9146eafac10d17abd5df31031a79b8c9ff7f8716ffe9b857d717ef8e6632787196f0ad1edc260b1ffd6370d6ba3b01569c2e1476463186eb631a1049ff0f1ee47f9148499bc192610c65bd73ee2b0b7ae110672feb6f135c85c090f53591933bff16fffee08d9f1a3795b548c2a787cf)
(br 155
(pk 9 14 0xdf09c4ff5f6e5095ee099bca7db94976e8cce58b7caede561bad9fe1cb6f7e5eaba1118deae2b0ba70bca75222dbf71feb12fcae4f7ab284b75659271bfcfe9a2939ae508b9520c572b7be0f0bbdc0e2fcae1bad8bfdf2b82e84fff74dde20dcce05b6761bca77fc389a1b9487b2ee115a6a51342e9f2d41fad84c37a387397fc23bc885cb7e11a11b9cd18d4d5c8da8cfdb1b841bafd1837196ceb615dfcf66f4d4eae31baa0c92b1ae5338de8e5c477231bec270bab141c3c9dbd342b4e232babd7f87dd8c460dce5ff11a90b77a05230791b3a77fc380f569c2e75b5c4b113ddc62b04ccffd57afef2b91d62657843edfdf3c13c85770151fbac2393fbebd7ba7ba1289fb109917ce6b944625588bb5798b8ae4b7ae50947a930fdbd9c42371fc13618f0c84d72430e8cf66f109909fbb9437ff35425c23707347f7367659ee5eab9eec64e15e5e174b45)
(br 134
(pk 9 17 0x9a1ffc264ad2bfc2308af7aff263ff09348adeb600e1c64dec26f66f4d1da1c970a71d80a2164ed447332fec267bf713c3e7895b50176aec8715da42b818bcc6a1d393c27b86356d862f171a6a74a7f93c3b7a3186eb8e5d4b8224e088f5c3094d0e225a78e425b0ff2622b2cfaa92dc8a7d52cda0707f59291845ee9b58d931cb662319344d5b15c578bc0952579790446627d797fd7f1e5fd8842308ad896129d35bc3de3909388a9e0889c6d118e4c112286fb8c8e23ee8746259fedbd79e53db509cae711213b175ea5e9c6271cd12b0dc44881893a50c6031793ab9c52c07f5eb4abb688e1561342dc0e3d7ffdd5b1a570848c426945fcd2808abb68954f2315ce2322296af0811519dae8ec29ea17a76d2ae05872709193ff6d87d5)
(br 190
(pk 8 14 0x877637884486e09238ddf93bdf1bdbecf43a33db0cbd21276f0e4fa70fd72cf5257bd1ec67790f511051bc8c86578cf521eade0b87cbc7645e4cac46230a7f2595eafc63f7027af72f05a1118ae6a08acade91085ca02caeda37c5f211bc2c5221c31728c26c3cbc4652accc7ba4bff1ca4babc61ab6f8dfdde63821f68717c2f257915f55e88b2e6d73fd814948ccf0ea517ea990058465e1c219b6c03cbdc80a9c84bcc753ec5e7d886b91584329f6b9710c4424665730f9e67934147fdc88ebf43ec3d44cb89a3af3c9a84d7be5adb18808519935382f8fc121bc2cc3097bbcc7561716e8a4d016b15e405082bcc5d62ffbc812ac6c3711798a1c8c9c2e3ef81ea314d050da63beac4d188865e9915e54fb148a5be62cf87d56b)
(pk 8 11 0x1179cd235ea908c9ac205fa4639cdf722f61522bd714b11a398647b511bdc987b5ca34243ea83f898c3130a8a1193ff8fee9ea611cc179711b0f6bec4a9bb78465ee5e84457fcdc0a291bfcbdbf1c9b94bd26cf1cd29324ef7cbc7118ce6bb0c438b7bda7469630e5cde261d887b18ed67b37a3017f63b87016df97fba7a84e33c9d4ed40bcbfb3dc8c4e6185f2f6f729373b2709ddc388bd62bc4764521099fb5ef818934b8431eb9f0e01c9a116f65c2f9789d7)))))))
(br 182
(br 106
(br 104
(pk 7 11 0x1dc9dca9a1ca9c1e770a270c99d93d60e5c373bf0787e84d85b27e636ce220ee43cc3959224c3257319c44c36173dab2c32d40bd9284b609733b8f022ba07c532571b6a259b5bbab2ee0db2fbb99f6a15e325718bf4d2a7f6532b6197e672d8f038c7f0e37921e601c4ac5535d12b3ddd3a3)
(pk 9 13 0x21cbf3881a6e33f4c69738585767e9afc6fdf80eb7771257e252fcaf3503bfb4acb2eb4bbda8b4bcb7abcbb4a5d0174392ddc252d43f3674e21c22145e9959c339a51e30c2e5a4a276b12b0d08c25a665da67e4710f77594e2d05bf8bd3f0f3fe381a6ff133e76254b13b080d375d17fcf9c425fb2eb493cd40d5395d9f6a6cc3ec62c31c7710fde17f1d924234af46c6a062ce1cdc0fa4453c079785d4e6eee31878c49c8d9d28ce07fb36b47ca61310d8d40d37df065eb36e336d70c5fddcce69eb310b8dcc28e5b0db851cfc24f31b708f03efc213f36e2e230791fb03d1db7adf90851c461432575b4c7f13b096c4a16f6becba212713c70f23eb0cc9d6d31851cfc3b99f8ec23cda587bb7b4c3b8f14facb4eb311a61c8ccc32efe0932cffe6069bfb26ebaec0917e49db54a622505872302e6149f0e46ba30928284b87ef93c4629a74b7f1a5be32d7ec242c903f62ddec8fd38638824893f33c38c153d3032849e99c5a41c5c7b6827310b95dbe4637bfebbbab))
(br 112
(pk 8 12 0x291275a1317a26bf33ec79ed719fa6f6703fbf324c13bf388676f134fcc5b6345f9926d28cbc8310b851966bd4cee158443791e6431190ca31fe4e664dd609cd84c8f9b489ccbbf3f48e9fbbf86c7c7b03ae31e9690da9822f4e13f32b558f712bb8bd3f733d89b0c73215fb051ecc49a170142e4dd710b0884e6776f3ac053bb78eb7e9dd1fd85cc8f0ac242e3b2313c68c89dbc7f2f)
(br 100
(pk 8 13 0x1687dd7b91e5e15a11fd95df0c8efd4dccfdbbb9afd4c338bd19bc4384509fa216f08bf24797822108472f1bbcab1e08b1a1191a11266f17e22acc8ac46932ff5e73eb530373beb1380e9cd437d3b75d5a3361bdbf4c9794c47717813774cdfa75a998e34de3b228fc761b531ab9818763607794de1b4eba2f28068bfdadd4cc4360fd296d3125dd4c2da6de9c65938cb030c62f392112e8c90b7f356926d433fa53461b3b6d4da86e666d43737cbeba7213250d2c33f322519f612cd8b422644e113d211648a6bff489f6a6610b499f61cd2fef2bca29afd397f17b190ec52f2a6bf93c644f31577f)
(br 88
(pk 8 13 0x14dcd7f6e2ebad687729c73e2063c5a1de34ce925b82b33fbd8d494ebf8160ff5fddc93e061cdd807724d91899dcb77f1fec7e86f978571cc9bea63614ceeacc8255bd898da71cc96ac4eff5fb1c72fc85ebd4ceed63c15f58ad0f77cbcb7b2671b1f036bf1fec4efe170670beb98d07939dc9a92079dd37324dc5a9d742496a7324ec49bb8bf1b4e16d31ee92c35e7af3b8f565fc53492d4e3247a36f)
(pk 9 16 0x1f54e24413c5591dfc271dd5c9fb6d370cbd960591db917a4877271777748ca67f9b5fc7239dd5dfcb69b81c36daeebcaac12ab23db6c77f0bcaac6efe9c06230f18c6c1e65abbfc74dd9200b138e64759dc1bc70cf790982c0c787c47daa6e31a7e1e9b9b18d47335b8dce77cbb99ced1c8d01be5fae0cb56271ccdb9fa26471381c3f3ea9c65b0e399abbf812c3563254c8e64ab65fec136b09ebef8f0b8571d178566b6d6fe774dc5d0b42469e8bd5c9e07dfc358b5590dfed0716876428caeffb6cbca3e3909794f7f45e5b56244255b37039ae15990a6351e840d17a6e0231785ffebf2e779577f648b67604fa4892272fc694d7ee653590e60b8e063c04e372fb637e25626b431210bcf27e38d4dce77c0136ebfde56591a8386d8d7ca127e236f813fcfdc0febcb6838425ffdde612f956cee3c29ad1c9276d838c5c6942ddfc938dbba309623bbdfcf75aad3b794d6418ab322b6f86261899ea116b1e17e37861226aefe174d)))))
(br 168
(br 163
(pk 8 12 0x7b6feb96984fdd8d51272f658de5b31d30bc98d39d9f83d9f0789cf66292ed96291f4bfa5e612731a4b7d364528cf26fad277d0f0f8b49eff7909baefcc6bcbda309316bfae84eba2da63faf25e6fe8cf5169243d7929a2d8d2b7819267ab922396fd9bd283dbe6f7b8bc4bfbabc2610c1fed191ee48e630b917e38f975aa41fad24bbe60f865fb4918cb91f5fc39fb4e3bc292ba01c1fd725c4d6ef89)
(br 171
(pk 7 14 0xf6d6390c63e5c5e51979fd1369031659bd244632fddfc25efe03f6df378c8adf08f1b49d6ab17976319dcb85b32cc2e2e72a1309cade174c93c30b632caec2767e618d64d794b47b694f6186b3bbcbd6378423c6265fb2e88e281f9962320e10a696c423df4cbf6df08611248ce17e41eeff558763b26a6e504265de51ec20ff0a4fe843be72d30b)
(br 155
(pk 8 13 0xf75966454f3e7fa33fcc246de526a9aa4d84c2de0cd8568e5abc6f4997ff201798d69247f300d85fa331bdedbe265ab8c6462e692abcb708112df747b2c1f612da6ac5b0ba95bcc25a46ac01792f6fe60885b845a9ac5d5b2c08d6c4e4d9157fe9636a3fdac99bf984b1c84f2131ff84f2116f1325c923c49c2cbc3185255787bfdabc216aa682221228fce6b3e87c292cb0b61f461f94d13bca09b2c3e3c6281e1ff570b)
(pk 9 13 0xeb12acc64211a90c6ad8b99e5ec2f89f3194b889a585ab946299712e115aaccf17498baa4163f8265a66d516878e77cbfae5745c88beefe770bc87d8bbfc98ee9ac4e1c136b0e6bfdcab4c8d78fefe1e2e97f292ecb9ec9b94d7bd98ba58bfb170194b6a3766181ec292ff5607e16ac5dfe840598c0f2bcdf2eb082dbcac7f0deb431b174909d594b8a5972c24e61497f968ee272d4630c5e497f8ba9dbdde28dec3097d64223bdd3b3fb7109ed84debca5899d8f321bdb4ed272f30bd8cb9708cfccb520bb84fc634e65e2412708c7fe4ff9b795791d848d687b4a9a27465b7f11fd9bcba7e643f4f294b7091a487d58b430a1973fcb7f30c65c9bd2e635bcd186f61493d84dfc23f48cf33eb5a6f8fab1fc3f448cb1fae4fdc2d2843f1342d5dc225bc3f52708fd2d4d3f4b70b2ccf0de8d345afd2ee13f570b0ccc5c84ba9a839c25affd79fe3f863e64ba44cf8dec27357231ae585740bfad8e673d72a4cf8cf6139a27873572d27bbff353f0095b6e4b62ecf8d7122dcf92c691689027dba6a94fce6b2ddd3))))
(br 189
(br 193
(pk 8 13 0x71136459c60f04c847cc88c47563243d6572f0373f06a8fe719911b9b5a6c818a9eb0e69ad97bdd07bb12358de33fa93bdbf24f28cb46f150793fb0f614787c298e5b272a6213952d0fcfeb574c72708575a27489be2287f547719c7351aa0bcaef34ce353571c784d351ac3c3e370d639b1cbac698d4216a913d513e7e6c6f9304dbe3f7a5a0de9e0179313dee1802f2a5af6157b6f9883547d622c3d84179300ba7458d4ae2687e288ab07e1ec2615606cf9b7d)
(br 205
(pk 8 13 0x108bd4202f9a872263eeccb07e921e26a5492ef2f05226df8ed23923938f74731c8ea65cdf8a0fc9cbde2bdd34bbe62ef350dfd51369618dc191693f35760f8dcfc1cab472d234bb9bd90e443bde290e6f393d4527630bf3fad2156f968b8ddd37dcae4f3635be5d6172857ad0eec1de358aba2a0bb7df90768f0e572f1221cae8cbfac4143ec3fa5a2e323b24a9fb7f2d1224f5d37bd8f2f24d27ddebfa1bded19bec3fafc821a315fe92390f5e2aba611898d526f6e647773d421cbc72461bcbd1b90f58f9f523109f8cc3d4e1977459f5230f534f0ba4ded4f61984734ae2685ff45b5361211a88c3c33230f523729e5301a69aa3cfd53f0e2ab7d)
(br 181
(pk 8 12 0x135bf9b5303f4c6c4f5400d737a266f08543c5ecd5cf145e85a27d77ea31b3e1bd8574e66a6d383e4243bd89ae419c2fcdfc09ef95d68e7f54d486fe24bb8dc73212a08b48af2f32f2a1bf9fa3fdd1fa5d32df1384ddfbd2e585771a12eb95adff49bed6fd87396931aa63cd1f2d2fdcd4cc52bdcdfc570f29a1caf7f0e3184787c3bdfee6f4bf8f76fe57d527526a83385aa3d7f26017f313a90072ac37f17ebbab32fe6de2e3c372191bdaa9a1caff85738d1ee953915615cb2247615cd314fdf1513d5309d6d556277f310b9425fc06b98ed505e322322d6bfb55d6e21357727fae2e78b2c8a9862c2269ace7dee806f76f28bda6e7af1a5ee8e6ef0f353f)
(br 211
(pk 7 12 0x69118e7922b0ddacbb9f48473fa0ab2c7e91beab15b4888243739afd4d9632d8a1bbe8376901feff4841b9be86ee5329b7908903ffa1132cdb7e1f531e6288dbec24dfd7d5630a990fe8c3fa12ac1f1bb4d7f2fc8331c91be8c6be878bbaf5f50fe81e240f5bc36f03ed237728d61965ac80f3386125b55df816c7e9c6d6e8381eac6efa5fb493)
(pk 9 16 0x36b22a518233f270f6347c31b090fc3c8e1e254f0546e8df9174372e1b6f07feeaf4fd0e44bcd7e42916dbf0cd22c478fcddf87bdf19c30b43e1e376946e508a1fc71dc7adc3d42246b43cd377f1e6817c37d260dc383d574d6421f4f535ada315974b78665e562b871bf7e725fb2f97ff461321ffba0f9c5a41ba323f5bd94f039d7be55fa11b1ade7b75abbf8377d5b3acc21f37b7deff41ba35d03ffa7d65815cbcd67deb1bed20fb0be89a90fb6f9ed76fc0f9a71bbac38d3db099cbc49615fc3eaff41b87c1b9bd6c6f0faea3afe5f907e1e6c373f59e0ff72f97947e18654737e7d6f0dd6c1fbd31a6f9bf8d0cfd9b30bd91b7892b71baeb941be3b85efd978f06e1d24438cc3cddfc32c3e23679fa10f03fb70fbfc21257f3f065fb49a440fd221a8f8e640f9cd1af2f37d8d2f9a05c64f5bf0650edf6b0ce5e6fdf9181f5f9923635ca0c82e3f27427af27c4e377d2777)))))
(br 210
(br 112
(pk 9 15 0x5c8f2d767b2d36193b0f26012e6c9531b734bc2e3fda1c4c283997b5b2e29e64111900fcf99cdaf10ccdeef5d686493f32fcceec030f0f8dfac3b1db48dc706e39d879dee4a9ed8572135cb0e341bf98ec4f586b1e7df6171d67589a2cbb084c26d31c378f3b9903bd88ecde9fad844e1f2f16bac43f5bd8bf0ddcccad767b1f1d75a6cda84e66c68870e4f5438b80efc036717e277600ccb1a378f106ece2fcc83b0ffe99439ea4eee275899c32f64c5a13e2a1ce27ab7f3064fd877609f987ddcd4b65f93694604e6c3f5bdfa9dff081dc9e9e5fc67f41ee64e4b03f99f59623ecb53432cecee4e19bf260b7cd4dc4265b7e5fbe8774713501e98443efc8ecda5b470f90cbfe63c1aac4e21f2d088e6ed4e1d3f583ebf3e8e20f01b9df93cd4218fa2a075b2fcfa4d1ab)
(br 105
(br 100
(pk 8 12 0xed65c45b67735759354548d389f1a43676ae05cb854d20d5cd5c0b19cac36553edb4bca69b9a423b9158bce22cdb878dac91a9988ac6ca86d4d76fe9d8c35eec6d1b1eb75a0baeda46ce409f36959099cced74acddfd14363493958d9529992985785b3e6d6c711c9cda3f1b57627cda45d2b3191c972ead774c733b5d3ac0feeed346ce388da4c25e6bb806b5d9b49)
(pk 9 16 0xd28c283a5f76362d4f215c9a3218925d759d63b99158d88aeea5231dd33ccc61dd5a3d492bb3e6836ab9c58c673ea2fcade19118d8c6e6ed77544931a381fb6c4dd41c3fe224229259c1da83ad09781a487bbbcfd81f7115d8c0b1dc0fbba6745470b8770869b8ca4fdb626e3ba388e9317a78cb88e9265e5fd7432efe7d569d92079dc0fb4b8817be3e8e2a67d5609e3eb899b0e445271cbba1f77aa3f5ad2e759987eb5d3b252fec7bafadfc6dbbfbb13b3ae85cc45dd64ceba4a10b59cf85727cfaef358e11d5c59f8a7cfb3eb8d64a18c9b8905d5c8bdccee6bdecba932e0ee4eba093e4faa4d6399c0c97ccb33c5e9bfc4eb0d2ba8c67dfdabb29b9878c5711b36ddcbb9621fa63f94f049b7ac25b1369989c069baebb56546d32f73671b6d6c776f0453887e5d2f1a54e387e5896f30e43ce77f690babb929f8791d974ceeec5715f1a2bc709a386958aebb3b9bb9))
(br 98
(br 100
(pk 7 11 0x22855e356bc2fa28b9978e3c9b89d1789ced39a76a6c32de196ce1387e7cd8dd288c13a5a6bff48cb3489a9f6a5f88ab2a1395cd88a5b09514b753634eba2519461b569571a48a1171192bc8c64511bf08b2793436a6c94eaefe0638a1ab9b6979473659cd7602493ebcb777303c5794e60b4bc0c5fb2c629886ae607178071ca636e65dd4c6dc47646e495e2a749)
(br 70
(pk 8 13 0x6db648218f24a287105d3c48bc1703b7d6e5c2b4917f56cbc0e3882e092cbfbc56e6acbaeedfc8c0fb6c76265ba9854d66c9a8a6ad2efeee8578a3bbfb2d929c25efedf73c46d54c3c2e2fc039972e978cb4506dfbb6d3dfd923b139b3ea2b256fbb658b74e2f3b8640dd4c6d28c9519f234ea6229381be82702d2f030dff8818be3f540ef16dc9a9b4e325be318ddc80c36a61706d92df5c86c0e6a5933afc1b939b5317c78cbd775f958f32f6feb8ad4cbca39b97a494f128dcbf08a9ab2acb8e06f1453f3e61dfb2ca97efb37)
(br 106
(pk 8 13 0x5b12f37c075b971b4cb533197f0b6076fe6770dc74dcdf065e9258bc65bfb501d971c5f9f5973712b7c25bf8f4b9b6d2eae8e77331280e01e5c032b98cee6e4e32f4679b82317892d54dc0c2fd592dfc0d52f031e00c78c6125fab65c7648ec6c19c6c6eda99a4f079d8fa671b1b9bc0e3998d770f3b3636d81dbc907231bb25286cb23d2076f3bc503733575a1291b0c22531b1a8ee8488451f140e1281cba4d2308b255a7)
(pk 8 14 0x634c692f03141d6c5e51e0ac789dfd41cee634530584f8d437c0d17ea9b6cefcc569b9ae77330adaedfd54dc9c61258d4dc0c56031e5dc6cae3b2479418c6d2ea86b5aba316febca5aac4f2324ee35ff5c46358cdabbc53d432575aa1f52d5888662d2795fdb56281c4f2d75964a34e00f2f35a3a6e4dc633b99853db67aa704dfa37aebfb244825e69c68184befe7745e06d2f03075ef11f7f635179dd925fccc32f147d5fc3df904bcd917b1ab9d87722b88ec8f179a3c58d07edb136b2d2e8369798efe01daf12f0f4532359f342d8f1634bfb8b147e77c018868be3c4e23f3be6635c798d4907dfd9224537d0bf3ba5e03dfd1c34b94ee990bcb84bd1c179704f36e371c1d8d85dcdaf1e15c3dac8ce4cbdfca6fa7733b9))))
(pk 9 14 0x5daac24ce65f928632bcfac33a5bfb781ec2e207dfdf4c536dfab12f339aa9a4eb905d0bb7daa4c37310eb635d174e43f4c44e7edf95f6d941d8eff871a34b986e73535f92e26b5fa0f8dab4faaf7c6f8cab00e3234e356ea845018f0cebf260fda46e10c1132ad694ce43b1da9a713533bbbf4bc1fdf8aeb664fe871a98c538cb1832ec2b8cabbf45bf8c96343f5b84f9a9988957403322e8cad19c452708c88d23fbb9796c9375ccd4bfae5375d338679a8039f97f695dda8a67d4b2fced4f141f9dd1d371a57e03adb6ab17734991f5586dbb9f528dca98d077273d7989d9784d4e9bb39f528e2761759173bf3eab1738613456fcfaaface67376277d0573d799cc27576324a56700dcc3f5b96c1caba5bb74f8a6355efefe2707cb4c6bba4fcc0fd24e21dddf3192c62e8864d4e944ee483f3b93ae89cc6b6ae9b7a3))))
(br 196
(br 100
(pk 8 12 0xe64613df2b219cd4c29a75fb1cd44687b75d1a4119709b27ae3f6114ade0f2719fd8dc4be2209dc7984e8bd2d336b7fed59539885a421c6df887096f2fc8d0d339096f4b4bb8c6bb95d3570dc8a12ef445bbb9822ad38dfc304f6adf5655e576298d13dfbbdfbe85933a731b7eba19cd2ae08d2b3a726250b55c675953734ebf5d31a8dbcc525d8d5742389f47b5723277e96d339208ed577bf577f)
(br 70
(pk 8 14 0x1ed1c8c5ea75fb3833ddd3afdbe02c7c67d707a8ce469e1d7edf7d05d23674f7f263882bd3d307b2ab7f743c0d51b7db7988c940fe6cbc5ca5470edfa63f89cfadf10faadf027cd54bd7ff74bfb6cb8f16e0b1e686abc8f8f647b0392c9f552e95be1aad62a27c37caf3115b7d8f09698dafb1309c3b7f9be80602f67d7b4c876fea8f897f6cf0915bfb3a90f6cb368cb7d0270f2a7d65fb674a130da3fd8a85c269c97e6734aca305529877e69358a4cb7df7be370e26d2a32dd6bfb48a4bd55e69231f975add7f35ddc96e3cc2ee3c9c96d61fb9e1feefe38a6a5d13a39187fb2b4c2a171cbfb61dfc00d19519fed71dfeef7e532723077293f3148a9fea017b7efd4d0e1fc7beab)
(br 180
(pk 8 14 0x87099490c29edb5d6f01f979775c631f0b8a6296be2db8468a637d0ff618c37f619f5d35cd57fdb6c68637d6beafb3d46a93378e696ac44e65359bf9cd4c6bcd57fdb7ecf7aa8d3434a998abbec317db7a3118a61c68c22ac46374d36a15d3595fa3067dbd961c6c8af59d8cf60d43f92d58cb231bc72a1ef546bc2bd95521b9ae21bd8039344956f086f64c62ddce25fb48c55271e68c05c21e293698c538d34b1d654431357186b7fbbabcf)
(pk 9 14 0x569adeb92fc03937ea672a007d55d37d7f37a681bad135bee40e36f01cac01d7571871a92a8c5d2e30cec68e38ee431b48c77a161c4d0a84ee40f9e3d9cd0898d08d9232fc3ebf84257bf43beddc1f3e8af7f670de21f55beba5bafe170a04f1bbe635bd9e9a2e80729da9775613438c0746de54fd41c7bdf29afdbf35b92682e2fc0bd924ffb0388636a9a1351bdef867ab234d0a41beba3b9022ac14f3426b13e5cfb2a073d8ac3713e5ba9afea42c714c85eca884bf3886baf10fbb906e6f2ff725fcd6171bca61729fb5070a38908bfb786e35e1773437e1aff646de596f91a1a69a7709a4c45edf4d563db7c0e0ad41c290d4ea84c4d6f1bc4ee45a03928b9038ee8bca799509a03b7ae44c2e2d0eedf295ff980594e28a5c44845adb5fdae1727941713c5736fe45507f602e8a21298e3499cd57b450a82ef71d41e1c13df379be6f5fd3438f35cdf60d5f285abfb6a98fe16dcd5fbe51c4a79b8bdca306f7b092371565a2910c072c9484d1221b7adc50a64f10cdf0e1b5adbf65dd657e136b5324f56d887af7b5fc285fb595ed407eb0be7cb8f))))
(br 112
(br 224
(br 180
(pk 7 11 0x31a23bf878a94cbf9b5629ddc6ccfb50bf87ddd58db88260ad737aacbc5feeeacc452361133add6571a96d4acccac38076b8565ab246846d347b363eab31044876b08b6aa411566f0a0b73ea46f5c528cae286f1219aee311e066c91ed65dc3df4eb26dfcb12fc442b2937ebdf2852a17)
(pk 9 13 0xa97f7f658bfb2d1477148b2bd520febb82d0865953b819d5672352fa23bfa28527132f54458ec688a773113e2d39a6898a4e242268c296d14d31fc2caef6e84060b2ef7a05afc4d0885498d4381be8bb93508ce0645032848b6e168dca4e2bf2a292b5fdfe3b2ccc2d5932efc0b0cb5ba16b269320bc65e2df833ed7f05a10b4bfbfb2c0b8e5b83f5e908fb337efa1977f7f45c230948aca75493e3e532f6311ec6519ec62af084d0e320af5934a95ffbd545007127c03ea8377334b254827ccd20cd9cbc162e5faf765772caee0bc17bf421b00b8fe5781fd9c2b1fe98d43df367cfa91978fe1a82ce6bbac8a5a5c402f38ddc0a42d6b196ee79fbf1a46dbb8da2c71e0dc49f11866bf9918a2805afccbf1a45c20774cf5b0935597e5413bf2946c942611cbf434afc5419bf29cbee683622eb1303dc85664b9f88784fafe1306ebf1e2a5fdfd926614ae5181b7326c264b57f568b1c14a33219c217f56e233a987011bba66a436370da9afd5995a4393d53f))
(pk 8 14 0x32cce5f80bdf94be9968404eeefa854ce2659dc22b2e385a2914f321ea8bb82c266582f7e1f51a94206bb905e160cddcbda6fa84ee2112f7de2fcaafeb76365884171cd50690dd7e4563658171c7731cb50db99142122de9cd488ac8bb08a43bd98a2adf54854be9c41489f314a3af6c84c27af6ee841622968ec33cbe356e2a5baa3e979772feb7458e3558daf229dc7d14fb42212288b1cce66cb13e177a6b70598a1a58cb3cccdf8197d32efd145a02eff1f0846e21b98d1907346a40e5754615f852b584ceaa28b7231d95b917e544c2e0674ca825e67cd7f6ea4762633afd494c8aaeff1c4709f77592ef7a5eadccb0c866fec6e60bdf80bdf8dce6017d33ea6d2d4a13f))
(br 162
(pk 7 10 0x63574235dd149c1e292b3332142b8e2ee9d1c3d931ca48406c687cb83c364a277735452369d9c571c2fb0ba56469c4610bbaf63e5dbc474bab339770f3980d9cd8333252f4c67c78d54bb8b84ec94b8ffcd9d495)
(pk 9 13 0xf13b559c37b7daa64baf72e0ba3297bbbba4602a73d8f6731174da659c42b23312e99d3e12c4d52335a715c1ee2ac33e7d62588f2eeb10f266c0fa63241efd4764e6737d0f67523099d5ca61e32c3d48bbac9f9961ee3178bbabac4e2776308b36b1958710f859bc2593ea317f1c8cb89f45d5e9b17f190f366d2777098b49c7b3a2c78856e6cb2c8a7999d4c7873d50e34ba913079b5a535915c0f63719a94977658534c7f13690bb93bc80fe672bcd4855643093bf87ddcda78e1a51a391d1793af4160782c77270d21e0f5aa40af69e3d339a98019082fd51e451a5186ca6b467cda9b4c7858523627aa2f2348fea45e50f34de527d7cf8fcd86dccd24e38a4b145e4e1fc4f98dad28ec80321d53ea3f3b884b1196e277632716e27bf87b889cfa1e6cda8a02c15564226d215954f1eee04772df8e1ae62a754780981deeaa6e4eb97d33e4e67f5c23ea9f879cc3d653a92acff1)))))))))
(br 116
(br 112
(pk 7 10 0x31ad458168f64fe74e3ccf879aa798c636538a5f9d6370e5f5f3bf0071fecd70fc3c0f777af9ad5264738da70086eeade7d6a61e38332abdf58d75ac26c19f6c218dd9ae6c1e11611985519777af9ad970cd8d07955693f7)
(br 175
(pk 7 9 0x230f630d8ae4c3e2c4b91bdb9caa9138f4b627d78e7192aa66e4b81e4efb87dc15ca87d54635b4ef72bafefe7b95c2673e74ebf1e044af4395c2b7e0e68febf2bfc88bff32bfad4c7)
(br 168
(pk 7 10 0x7d19e6cfa4a512c061eb70934d849175cf2b709303d6876b493841daac59dd0893cad24e10cb774f644138e07ab5543e2c2508822aab4670f3007cd9f309e8bcf330e7cec79b97)
(pk 9 13 0x1380c8b273180c78538b9701a90a492bd4a24ddf5e134b86caab80f4927e718d64644780d1d488e6bd7379f22ca48b494722ca4194922f523f91ca49b18490f3ea909235363e9303e6248334f254dcae274b948da7492b89ccb9bb1950db5e291b2986acfa4aa86ef2873534f12f369c0c2732eeee615ebe6ca638630d819da498c06ae22b074e8b472767ced8c063b3293f782ac6031262f5e1f124c5a3eb83d2ba5cab186c2bf311f9e7cecfc0d4c3f2209aba1c5721c572606470f5fc0f878b97e67b03d249e1cf60182a3c3a915cbf65854067b1e8ea65c4e52bf1257e21c2a91e43c5887e71f9e9e4729044a81bc70284c92e7c2c720e19f3b1e14299b9547d71240a24a395523e87afe5ad7265dc6e061251c8ea4774e1c24889179261c1139c647a3ad472e94635e68a4870f7b0fc3c45241f1f990e0f474b26e8faf9f1387bb37db00c65d8eff1604406d74b955207eb916b70703e53d967d5d299b8c652e6bbc75b))))
(br 106
(br 172
(pk 8 13 0x4fcd7f13afd9f33076fc9d8c1cbed0e24f79e3a1ec4b5d39cc254b39a755cd9d64acf845e7343fbb6743d5cebbf16d5f019d79e1295eaf9d08e6aeb4e7b0663ef2e443f919d8bc3f0f095723fd9ceb92533322d8961d9795eafe78b57e3c7b122d5fe7a7057a5128fee44ef58be23117a5f61d05c8c7bcb73cdaa5cf7fbebbf9ec3b179ec74c8578f6cfe448d68e6f5d3e6a41f0755d7e6633eee2bafcef5853c973f773b6658d64a25a7ddcb23a6ba736ae011cb759dbff637)
(pk 9 12 0x63eb2e48e9104e7befec6051e747bc0701163b90f975b1340bc31276339875cd8c465be63a7bce362239894e8891b7c58635b097d8670ef6469475ce19bd83ff187634e25e1c16f9d8c3bf11119bdbdea421ddb1e550300c1f0f5f1d8a70e3d1653458d8cb76bf03c2012307e8dafb53d91d7c733601807cd49dc3bde730f095daee293be68c5eaee94bd29e375f62bb06d8a066289e7edcf9a567d7a3e3cdf5480304f23ccd86301b2201debb874e9201b9ccf0c7ce0f87afcb8110126f38a4e7eb73a92b89f2e554cf25e3e5d6c0fd48e7eb1f630e76d445ac048e81e7eb5b148f4e673f89d9f81bde17702cf1e67ad8962da37302cf3a7a0f33ddb4bdd8978070e3a5b16c090e5a2580ccdcf9ea46d73c04028c1e811ede9fe52fc2d63019f101fd8ee1d397e22f60cddc39e90f9f016301a70875203b9d3d3ef41915eabeec3e7a6b80c034bc52c625e37b9f3f7a9d28f6ae2ba90ae7a04d816abfb3e30e9c48eccbced38b631bb520b6e7020f53cb1a3bf3b37))
(br 131
(pk 9 16 0x379544e45e4ede558b13948f7771bc70378e3219f7cf0877b0ed77d794f3e7a722ca5ee7ca52f729e0eb64be5ccf8375e6ef1c1dfcaf74594d1652f717cf765cb8660b9afe76bdbd6d9f3b8715b6f8c3b9ebe0b854e2a84d382da5bb8de3ebb095f1d8eaff085f9367d8c4bb3f9a9a919f2bddc6f1cc8f00bb9c67e5cf4719fce2da398dc8c68ebb84fe518ee793e470f2907b783bae39f5c4aad302dfca3c280c31a97eb07aee43738cfcb9e2d918e8daf3e3411f3b5bdf73af1f0fdec4cde00aa863ed876bf04d7fb72e3c28121552f6f9725def8b10ef78a52fee3a49ec39e9e9ccf16c7ef52ccb22c055c98d9faf1fbb89c921f13bdbdc4bd6de22dee94983516cf7dc88c4dd6a7e7a9e625996233d439a930ab996c6730f51fcd765a29cd3e54dc2b930f37a72e54de9d7d)
(pk 8 14 0xe726b918cbc9179eb5974b9eb7bc03d5bb90f8bd8ccf5fd3b792e2ddca38baf784f9e2e7adef092148bdef72cf6fbf8b5727bc3f27290f6fa7cc0f65c57b97bc5fe9113b9c287a57b96f39f3eee5c9ee067b8d6bbb9f58f9ee2d37c584df73de063b73bf70dfc318c7cf0a4822b909e5de10c77f3dc7fb0e5fb239903d6b7bcde3e0affac63d37dfc01b187a4ddcb96101f05ec7f50dec652ae3af9119fc88f8ebe46fe5c8f7b5bf972bf8fb59e99ebf87d38b6cf8fe65e43deb0f49cf7c58f781b0a3f221ebdef37f0f3a8efc8e29358191cbb8754d3c5b2ee3b1dac789b95405351ee6b3d1f8a6be06b460ef73dc5bc1ee65cd7b07c23dd85b01550f2911d097fca522f54d308b2ec6ebd6c4bc7dc83775c71fdf)))))
(br 103
(pk 8 14 0x7ba703131bafee9d543dd97da2931a9755d709e1d18f876520eef5bb4f0e05b532e3bcc162fe3b060580b04cf69fb40f02e5c779c4e65816b554bb805cba9e3135f5c3f38e541ef8b8739c1e3cc6d6024cee0c1b0e9c1adae9c782c6080ce82a3f5dfa4ef21882e082a3c3e83770e9c870758beb706e7820bf94873183cedafa0c8a03c075bd73fc815ec075b83154aa7c18e6b834d70aa328247468681a331ef49e57ae1c2676fb550470eb7cea432c520bd716c14ad89ebf695e22cb7ae19c39af844f2e31556cd71983c3e00b5c1c3934fef97854b41e5aa476fbb1a2607ddc1f0b7ef0b0f65de4a6b2a75c0defd21a9fdab57fc20514f597a086055933d74e3c1e7ea7460b65d487367cec2652c91e9cccac3d1)
(br 123
(pk 8 13 0x111b1967d0fb9f3b769bd71ce6be635d39f47a6dca14b22e6c28ee5a2c3ca5441620fddf69faa41852306371d548329fcdae0b2a0d7837353c1614b9daced2773d3df72f03dd4a7fb1aeeac6bb4b55453cb55639841ea2fa2d3b1eaacb89c2905b5e3f3eaf5918ec16b9cf536f1e7c18f3b58ec76146b3b4bf589d1ceca79e9e3073e01f9f5e276b4d635f3cbeb835adb070fa2f9c9c1e45be529e7029ce41c5b5a70eef4cb593d75f2f1683e0fc73be7149dae49747e7a782df3c1b3e761b33eb5cf1c4f475ca83592fefcd6b9c1e52a2767caa377014861f53cd7cd3a387)
(br 131
(br 105
(pk 9 15 0x7ba3c18f1ce330fbc88e0379837b9d15abe529835ebf45136de9af3b833302fbf34079d3b587cbce9e2f709f07ad439f0765f8c522618e09822926b61770f9d81f979c29229d20c7b3e2905d6a2281f83bc906d7983772a1915de0c1ea77ab61afbcb3e6460e2d3b58b61bef4ec19de43fa91cb0f57c162d8aff73a2d8534daa3fe359148c58089dcec6277633e6589e76149d9bc356c3a9bef232db53b6462fdc3ac08c8533e4e1f0fe5b31f940d67e3c19ebae130ef070f94854e7953307d27c7f057e529645774e0146abba702eb53f44d726341a0d49a71d8efe529e76b304c6763dd961f285a89e4eed9101ab2a5ee93feac9eeaca937eb9de7c6098fe529029483638fe7ac183f89cf52903c4f277382cbb83f77ee65a3c19d196ad432d8ca79fc68d15ab9ce874f5052fa3b5afb83c7590f98747af41cc5d38c6a20252e7f1a3)
(pk 8 15 0x164a7a90a6be658ea0100c71bc18533f6ff1eb88d3dddbae2fe9e46ac91c1667085225d1a158d321e31bc713fbebaa88327c111dee73bb75e0c1a3df1bfad7768c91cedf77760d4f6583275f7513b840cefd5f320cdd207a5fdd1ccb9e0c76c72935fde9eaa16ce910d3863ed52419951063837501c641aef306a7f6fbbe9314f05b095405b08694f39f38f8c3d611ccd84cb760c4681b94f31ea8df6af))
(br 99
(br 167
(pk 7 11 0x43852458703e1c290f6bc3e7d3ea87c870fa871e4e43b5c7d43f33b260f5541e87aab0cbc5ea92e438f2707aaa733b87262e61e2eb5f70a514060ff543cc69dfc4d6d5a7b5c10f549866553c3d1)
(br 183
(pk 8 13 0x1bac23eaf119609acc21dc5aaab5377dc67d2c3fb9cd6220f7556e8fee73b3d4774533badd1fcd63dd9135bb873dc2af58f90e321487e7c555b8e2d8792f8276aa757c62fdf54f94a47667cefe5871fab64bc5fbd6a43a395d70ed5585ce3b87078ec54d67e9db761d83f284395e61f3075638eca443a91f49f07541fceca5bbef4f0b72e5fb98166b43c71d4556143c721d84c2d775127e101c768f31998b9b2447acbaafbea84e7a359dc380b43e0e023cc04cc5e2766b873b4655497c3ef5a93)
(pk 9 14 0x2a8cf8f56a466ec3a75f95aaffe509cec6a9f8cc9d4c3d13546b5f97f2e4ca42731aaa1ddfb8e732517d21c07bb87a24c2a99438769d7f838b2761916bdda787a34fbd354aae70652f0ee721ce755d5263dcccd50661efb2e25c7fb93c3a31449b9c05524b938a327a926c173be92e4bc58a89c1e32e719c9e97144164eda4e1dac10cc2649ccc7699a88799b0a1c86e7d508661ed21daeb504733d6aae743952884fdcf76aa38f515058642697f7c247e73dc13f7d5239395557292e4bfb9eea27d61d38a2f73373bea3774262893f70ddce04fdd8266fa09fbb07083700bc1d1cc9aa7dc125c9c4ba96e82f13327abeeaa199bad5098a8337388ea81e4e3352dd93c7605fd4318f39c8e3d4866e70cd838e7f359ba0b9787a7f3)))
(pk 6 8 0xe5fbd6aa21f30b9c515e23d4989729e9f98e85bad5cd7767cf54f44e7795367cf5398e8f6b5f7877d)))))))))))

theorem close_H1 {c : ℕ → Bool} (hin : Inward c 1 true) (hc : Central c 2) (he : c 278 = false) (ha : Avoid c) : False := by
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
  have hLast : c 136 = false := hRed
  have hOther : c 141 = false := hs.symm.trans hLast
  cases e128 : c 128 with
  | false =>
    cases e138 : c 138 with
    | false =>
      cases e137 : c 137 with
      | false =>
        have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        apply ha true 129 10 (by decide) (by decide)
        intro t ht
        simp at ht
        interval_cases t <;> assumption
      | true =>
        have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        apply ha true 129 10 (by decide) (by decide)
        intro t ht
        simp at ht
        interval_cases t <;> assumption
    | true =>
      cases e137 : c 137 with
      | false =>
        apply close_prescribed (l := case_2_1_1_0_2) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_2_1_1_0_2, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false, and_self]
        · exact case_2_1_1_0_2_closed
      | true =>
        apply close_prescribed (l := case_2_1_1_0_3) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_2_1_1_0_3, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false, and_self]
        · exact case_2_1_1_0_3_closed
  | true =>
    cases e138 : c 138 with
    | false =>
      cases e137 : c 137 with
      | false =>
        have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        apply ha true 129 10 (by decide) (by decide)
        intro t ht
        simp at ht
        interval_cases t <;> assumption
      | true =>
        have eA : c 129 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eM : c 139 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        have eZ : c 149 = true := by simp only [hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false]
        apply ha true 129 10 (by decide) (by decide)
        intro t ht
        simp at ht
        interval_cases t <;> assumption
    | true =>
      cases e137 : c 137 with
      | false =>
        apply close_prescribed (l := case_2_1_1_1_2) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_2_1_1_1_2, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false, and_self]
        · exact case_2_1_1_1_2_closed
      | true =>
        apply close_prescribed (l := case_2_1_1_1_3) ?_ (not_goal ha) ?_
        · simp only [prescribed, case_2_1_1_1_3, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Prod.fst, Prod.snd, hl, hr, he, hLast, hOther, ej0, er0, er1, e128, e138, e137, Bool.not_true, Bool.not_false, and_self]
        · exact case_2_1_1_1_3_closed

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro c hIn hCentral he ha
  exact close_H1 hIn hCentral he ha
